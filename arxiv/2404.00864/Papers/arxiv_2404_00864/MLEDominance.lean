module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Reinhard Hansen, Chen Tong,
   "Convolution-t Distributions", arXiv:2404.00864 (v1), https://arxiv.org/abs/2404.00864v1.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.StrongLaw
public import Papers.arxiv_2404_00864.FisherMoments
public import Papers.arxiv_2404_00864.Identification
public import Papers.arxiv_2404_00864.JacobianIdentified
public import Papers.arxiv_2404_00864.ScoreHessian

import Mathlib.Analysis.Matrix.Normed
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Topology.Compactness.Compact
import TauCeti.Analysis.SpecialFunctions.Gamma.Real

/-!
# Uniform SLLN, KL Identifiability, and Dominance Envelopes for Convolution-$t$ MLE

Formalizes the analytical ingredients for Theorem `thm:MLE-consistent-asN` (`Convolt.tex` lines
1119–1134, Appendix lines 2684–2974) of Hansen and Tong (2024, `arXiv:2404.00864v1`) under standard
Lean axioms:

* `continuousOn_integral_of_continuous_dominated`,
  `ae_uniform_tendsto_sampleAvg_of_continuous_dominated`: compact-parameter Uniform SLLN
  (Newey–McFadden Lemma 2.4).
* `continuousOn_convTLogLik`, `exists_logLik_envelope_of_isCompact`, `integrable_convTLogLik`,
  `integral_convTLogLik_lt_self`: log-likelihood dominance (`ν₀ > 0`) and strict KL identifiability.
* `hessMuNu`, `hessNuNuDiag`, `hessNuNuMatrix` (with `_def` lemmas), uniform Hessian dominance
  envelopes (`exists_hess*_envelope_of_isCompact`), and parameter continuity (`continuousOn_hess*`).
-/

public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter Topology
open scoped ENNReal RealInnerProductSpace Matrix Kronecker BigOperators

namespace Papers.arxiv_2404_00864

/-! ### 1. Compact-Parameter Uniform Strong Law of Large Numbers -/

section UniformSLLN

/-- Continuity of `p ↦ ∫ ω, q (X ω) p ∂μ` on `Θ` under continuity in `p` and an integrable
dominating envelope `d`. -/
theorem continuousOn_integral_of_continuous_dominated
    {Ω E P : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    {μ : Measure Ω} [PseudoMetricSpace P] {Θ : Set P}
    {X : Ω → E} (hX_meas : Measurable X) {q : E → P → ℝ} {d : E → ℝ}
    (hq_meas : ∀ p ∈ Θ, Measurable (fun x => q x p)) (hq_cont : ∀ x, ContinuousOn (q x) Θ)
    (hd_int : Integrable (fun ω => d (X ω)) μ) (hq_dom : ∀ x, ∀ p ∈ Θ, |q x p| ≤ d x) :
    ContinuousOn (fun p => ∫ ω, q (X ω) p ∂μ) Θ := by
  intro p₀ hp₀; rw [Metric.continuousWithinAt_iff]
  by_contra hnot; push Not at hnot; rcases hnot with ⟨ε, hε, hbad⟩
  choose u huΘ hudist hubad using fun n : ℕ => hbad ((n : ℝ) + 1)⁻¹ (by positivity)
  have hu_tend : Tendsto u atTop (𝓝 p₀) := Metric.tendsto_atTop.mpr fun δ hδ => by
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hδ
    exact ⟨N, fun n hn => (hudist n).trans_le <|
      (inv_anti₀ (by positivity)
        (show ((N : ℝ) + 1) ≤ (n : ℝ) + 1 by exact_mod_cast Nat.add_le_add_right hn 1)).trans
        (by simpa [one_div] using hN.le)⟩
  have htend : Tendsto (fun n => ∫ ω, q (X ω) (u n) ∂μ) atTop (𝓝 (∫ ω, q (X ω) p₀ ∂μ)) :=
    tendsto_integral_of_dominated_convergence (fun ω => d (X ω))
      (fun n => ((hq_meas (u n) (huΘ n)).comp hX_meas).aestronglyMeasurable) hd_int
      (fun n => Eventually.of_forall fun ω => by
        rw [Real.norm_eq_abs]; exact hq_dom (X ω) (u n) (huΘ n))
      (Eventually.of_forall fun ω => (hq_cont (X ω) p₀ hp₀).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within u hu_tend
          (Eventually.of_forall huΘ)))
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp htend ε hε
  exact not_lt_of_ge (hubad N) (hN N le_rfl)

/-- Compact-parameter Uniform Strong Law of Large Numbers (Newey–McFadden 1994, Lemma 2.4):
for pairwise independent identically distributed observations `Y t` and a continuous, dominated
criterion `q : E → P → ℝ` on a compact set `Θ`, sample averages converge uniformly almost surely
to the population expectation `∫ ω', q (Y 0 ω') p ∂μ`. -/
theorem ae_uniform_tendsto_sampleAvg_of_continuous_dominated
    {Ω E P : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    {μ : Measure Ω} [PseudoMetricSpace P] {Θ : Set P} (hΘ : IsCompact Θ)
    {Y : ℕ → Ω → E} (hY_meas : ∀ n, Measurable (Y n))
    (hindep : Pairwise fun i j => IndepFun (Y i) (Y j) μ)
    (hident : ∀ n, IdentDistrib (Y n) (Y 0) μ μ)
    {q : E → P → ℝ} {d : E → ℝ}
    (hq_meas : ∀ p ∈ Θ, Measurable (fun x => q x p)) (hq_cont : ∀ x, ContinuousOn (q x) Θ)
    (hd_int : Integrable (fun ω => d (Y 0 ω)) μ) (hq_dom : ∀ x, ∀ p ∈ Θ, |q x p| ≤ d x) :
    ∀ᵐ ω ∂μ, ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∀ p ∈ Θ,
      |(n : ℝ)⁻¹ * (∑ t ∈ Finset.range n, q (Y t ω) p) -
        ∫ ω', q (Y 0 ω') p ∂μ| < ε := by
  by_cases hΘne : Θ.Nonempty
  · obtain ⟨D, hD_sub, hD_count, hD_dense⟩ := hΘ.isSeparable.exists_countable_dense_subset
    have : Countable D := hD_count.to_subtype
    have hd_nn (x : E) : 0 ≤ d x := by
      rcases hΘne with ⟨p₁, hp₁⟩; exact (abs_nonneg _).trans (hq_dom x p₁ hp₁)
    let S (p₀ : P) (m : ℕ) := {p : P // p ∈ D ∧ dist p p₀ < ((m : ℝ) + 1)⁻¹}
    let osc (p₀ : P) (m : ℕ) (x : E) : ℝ :=
      (⨆ p : S p₀ m, ENNReal.ofReal |q x p.1 - q x p₀|).toReal
    have hosc_nn (p₀ : P) (m : ℕ) (x : E) : 0 ≤ osc p₀ m x := ENNReal.toReal_nonneg
    have hosc_meas (p₀ : P) (hp₀ : p₀ ∈ Θ) (m : ℕ) : Measurable (osc p₀ m) := by
      have : Countable (S p₀ m) := Function.Injective.countable (f := fun p : S p₀ m =>
        (⟨p.1, p.2.1⟩ : D)) fun _ _ h => Subtype.ext (congrArg (Subtype.val : D → P) h)
      exact Measurable.ennreal_toReal (Measurable.iSup fun p =>
        (continuous_abs.measurable.comp
          ((hq_meas p.1 (hD_sub p.2.1)).sub (hq_meas p₀ hp₀))).ennreal_ofReal)
    have hosc_dom (p₀ : P) (hp₀ : p₀ ∈ Θ) (m : ℕ) (x : E) : osc p₀ m x ≤ 2 * d x :=
      (ENNReal.toReal_mono ENNReal.ofReal_ne_top <| iSup_le fun p => ENNReal.ofReal_le_ofReal <|
        (abs_sub _ _).trans (by linarith [hq_dom x p.1 (hD_sub p.2.1), hq_dom x p₀ hp₀])).trans_eq
        (ENNReal.toReal_ofReal (by linarith [hd_nn x]))
    have hq_int (p : P) (hp : p ∈ Θ) : Integrable (fun ω => q (Y 0 ω) p) μ :=
      hd_int.mono' ((hq_meas p hp).comp (hY_meas 0)).aestronglyMeasurable
        (Eventually.of_forall fun ω => by rw [Real.norm_eq_abs]; exact hq_dom (Y 0 ω) p hp)
    have hosc_int (p₀ : P) (hp₀ : p₀ ∈ Θ) (m : ℕ) : Integrable (fun ω => osc p₀ m (Y 0 ω)) μ :=
      (hd_int.const_mul 2).mono' ((hosc_meas p₀ hp₀ m).comp (hY_meas 0)).aestronglyMeasurable
        (Eventually.of_forall fun ω => by
          rw [Real.norm_eq_abs, abs_of_nonneg (hosc_nn p₀ m _)]
          exact hosc_dom p₀ hp₀ m (Y 0 ω))
    have hosc_ge (p₀ : P) (hp₀ : p₀ ∈ Θ) (m : ℕ) (x : E) {p : P} (hp : p ∈ Θ)
        (hdist : dist p p₀ < ((m : ℝ) + 1)⁻¹) : |q x p - q x p₀| ≤ osc p₀ m x := by
      refine le_of_forall_pos_le_add fun δ hδ => ?_
      obtain ⟨r, hr, hball⟩ := Metric.continuousWithinAt_iff.mp (hq_cont x p hp) δ hδ
      obtain ⟨p', hp'D, hp'dist⟩ := Metric.mem_closure_iff.mp (hD_dense hp)
        (min r (((m : ℝ) + 1)⁻¹ - dist p p₀)) (lt_min hr (sub_pos.mpr hdist))
      have hp'ball : dist p' p₀ < ((m : ℝ) + 1)⁻¹ := by
        have htri := dist_triangle p' p p₀; rw [dist_comm p' p] at htri
        linarith [min_le_right r (((m : ℝ) + 1)⁻¹ - dist p p₀)]
      have hq_close : |q x p' - q x p| < δ := by
        simpa [Real.dist_eq] using hball (hD_sub hp'D)
          (by rw [dist_comm]; exact hp'dist.trans_le (min_le_left _ _))
      have hle_osc : |q x p' - q x p₀| ≤ osc p₀ m x := by
        have hne : (⨆ u : S p₀ m, ENNReal.ofReal |q x u.1 - q x p₀|) ≠ ⊤ :=
          ne_top_of_le_ne_top (ENNReal.ofReal_ne_top (r := 2 * d x))
            (iSup_le fun u => ENNReal.ofReal_le_ofReal <|
              (abs_sub _ _).trans (by linarith [hq_dom x u.1 (hD_sub u.2.1), hq_dom x p₀ hp₀]))
        have hle := ENNReal.toReal_mono hne (le_iSup
          (fun u : S p₀ m => ENNReal.ofReal |q x u.1 - q x p₀|) ⟨p', hp'D, hp'ball⟩)
        rwa [ENNReal.toReal_ofReal (abs_nonneg _)] at hle
      have htri := abs_sub_le (q x p) (q x p') (q x p₀)
      rw [abs_sub_comm (q x p') (q x p)] at hq_close; linarith
    have hosc_tend_int (p₀ : P) (hp₀ : p₀ ∈ Θ) :
        Tendsto (fun m => ∫ ω, osc p₀ m (Y 0 ω) ∂μ) atTop (𝓝 0) := by
      have hpt (x : E) : Tendsto (fun m => osc p₀ m x) atTop (𝓝 0) :=
        Metric.tendsto_atTop.mpr fun η hη => by
          obtain ⟨r, hr, hball⟩ :=
            Metric.continuousWithinAt_iff.mp (hq_cont x p₀ hp₀) (η / 2) (half_pos hη)
          obtain ⟨N, hN⟩ := exists_nat_one_div_lt hr
          refine ⟨N, fun m hm => ?_⟩
          rw [Real.dist_eq, sub_zero, abs_of_nonneg (hosc_nn p₀ m x)]
          have hsup : (⨆ u : S p₀ m, ENNReal.ofReal |q x u.1 - q x p₀|) ≤
              ENNReal.ofReal (η / 2) := iSup_le fun u => ENNReal.ofReal_le_ofReal <| by
            have hdu : dist u.1 p₀ < r := u.2.2.trans_le
              ((inv_anti₀ (by positivity)
                (show ((N : ℝ) + 1) ≤ (m : ℝ) + 1 by
                  exact_mod_cast Nat.add_le_add_right hm 1)).trans
                (by simpa [one_div] using hN.le))
            exact le_of_lt (by simpa [Real.dist_eq] using hball (hD_sub u.2.1) hdu)
          exact ((ENNReal.toReal_mono ENNReal.ofReal_ne_top hsup).trans_eq
            (ENNReal.toReal_ofReal (half_pos hη).le)).trans_lt (half_lt_self hη)
      simpa only [integral_zero, Function.comp_apply] using
        tendsto_integral_of_dominated_convergence (F := fun m => osc p₀ m ∘ Y 0)
          (fun ω => 2 * d (Y 0 ω))
          (fun m => ((hosc_meas p₀ hp₀ m).comp (hY_meas 0)).aestronglyMeasurable)
          (hd_int.const_mul 2) (fun m => Eventually.of_forall fun ω => by
            change |osc p₀ m (Y 0 ω)| ≤ 2 * d (Y 0 ω)
            rw [abs_of_nonneg (hosc_nn p₀ m _)]; exact hosc_dom p₀ hp₀ m (Y 0 ω))
          (Eventually.of_forall fun ω => hpt (Y 0 ω))
    have hfixed (k : ℕ) : ∀ᵐ ω ∂μ, ∀ᶠ n : ℕ in atTop, ∀ p ∈ Θ,
        |(n : ℝ)⁻¹ * (∑ t ∈ Finset.range n, q (Y t ω) p) -
          ∫ ω', q (Y 0 ω') p ∂μ| < ((k : ℝ) + 1)⁻¹ := by
      let ε : ℝ := ((k : ℝ) + 1)⁻¹; have hε : 0 < ε := by positivity
      have hm_ex (p₀ : P) : ∃ m : ℕ, p₀ ∈ Θ → ∫ ω, osc p₀ m (Y 0 ω) ∂μ < ε / 4 := by
        by_cases hp₀ : p₀ ∈ Θ
        · obtain ⟨m, hm⟩ := Metric.tendsto_atTop.mp (hosc_tend_int p₀ hp₀) (ε / 4) (by linarith)
          exact ⟨m, fun _ => (le_abs_self _).trans_lt (by simpa [Real.dist_eq] using hm m le_rfl)⟩
        · exact ⟨0, fun h => (hp₀ h).elim⟩
      choose mf hmf using hm_ex
      obtain ⟨F, hFsub, hFfin, hFcov⟩ := hΘ.elim_finite_subcover_image
        (c := fun p₀ => Metric.ball p₀ (((mf p₀ : ℝ) + 1)⁻¹)) (fun _ _ => Metric.isOpen_ball)
        (fun p hp => Set.mem_biUnion hp (Metric.mem_ball_self (by positivity)))
      have hae_q : ∀ᵐ ω ∂μ, ∀ p₀ ∈ F,
          Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * ∑ t ∈ Finset.range n, q (Y t ω) p₀)
            atTop (𝓝 (∫ ω', q (Y 0 ω') p₀ ∂μ)) := (ae_ball_iff hFfin.countable).mpr fun p₀ hp₀ => by
        have hm := hq_meas p₀ (hFsub hp₀)
        filter_upwards [ProbabilityTheory.strong_law_ae_real (μ := μ) (fun t ω => q (Y t ω) p₀)
          (hq_int p₀ (hFsub hp₀)) (fun _ _ hij => (hindep hij).comp hm hm)
          (fun i => (hident i).comp hm)] with ω hω
        simpa only [div_eq_inv_mul] using hω
      have hae_osc : ∀ᵐ ω ∂μ, ∀ p₀ ∈ F,
          Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * ∑ t ∈ Finset.range n, osc p₀ (mf p₀) (Y t ω))
            atTop (𝓝 (∫ ω', osc p₀ (mf p₀) (Y 0 ω') ∂μ)) :=
        (ae_ball_iff hFfin.countable).mpr fun p₀ hp₀ => by
          have hm := hosc_meas p₀ (hFsub hp₀) (mf p₀)
          filter_upwards [ProbabilityTheory.strong_law_ae_real (μ := μ)
            (fun t ω => osc p₀ (mf p₀) (Y t ω)) (hosc_int p₀ (hFsub hp₀) (mf p₀))
            (fun _ _ hij => (hindep hij).comp hm hm) (fun i => (hident i).comp hm)] with ω hω
          simpa only [div_eq_inv_mul] using hω
      filter_upwards [hae_q, hae_osc] with ω hωq hωosc
      have hev_all : ∀ p₀ ∈ hFfin.toFinset, ∀ᶠ n : ℕ in atTop,
          |(n : ℝ)⁻¹ * (∑ t ∈ Finset.range n, q (Y t ω) p₀) - ∫ ω', q (Y 0 ω') p₀ ∂μ| < ε / 4 ∧
          |(n : ℝ)⁻¹ * (∑ t ∈ Finset.range n, osc p₀ (mf p₀) (Y t ω)) -
            ∫ ω', osc p₀ (mf p₀) (Y 0 ω') ∂μ| < ε / 4 := fun p₀ hp₀ => by
        have hp₀F := hFfin.mem_toFinset.mp hp₀
        filter_upwards [eventually_atTop.mpr (Metric.tendsto_atTop.mp (hωq p₀ hp₀F) (ε / 4)
            (by linarith)), eventually_atTop.mpr (Metric.tendsto_atTop.mp (hωosc p₀ hp₀F) (ε / 4)
            (by linarith))] with n hn1 hn2
        exact ⟨by simpa [Real.dist_eq] using hn1, by simpa [Real.dist_eq] using hn2⟩
      filter_upwards [(eventually_all_finset hFfin.toFinset).mpr hev_all] with n hn p hp
      obtain ⟨p₀, hp₀F, hpball⟩ := Set.mem_iUnion₂.mp (hFcov hp)
      have hp₀Θ : p₀ ∈ Θ := hFsub hp₀F
      have hdist : dist p p₀ < ((mf p₀ : ℝ) + 1)⁻¹ := Metric.mem_ball.mp hpball
      obtain ⟨hqn, hoscn⟩ := hn p₀ (hFfin.mem_toFinset.mpr hp₀F)
      have havg_diff : |(n : ℝ)⁻¹ * (∑ t ∈ Finset.range n, q (Y t ω) p) -
          (n : ℝ)⁻¹ * (∑ t ∈ Finset.range n, q (Y t ω) p₀)| ≤
          (n : ℝ)⁻¹ * (∑ t ∈ Finset.range n, osc p₀ (mf p₀) (Y t ω)) := by
        rw [← mul_sub, ← Finset.sum_sub_distrib, abs_mul,
          abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n))]
        exact mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum fun t _ => hosc_ge p₀ hp₀Θ (mf p₀) (Y t ω) hp hdist))
          (inv_nonneg.mpr (Nat.cast_nonneg n))
      have hint_diff : |∫ ω', q (Y 0 ω') p ∂μ - ∫ ω', q (Y 0 ω') p₀ ∂μ| ≤
          ∫ ω', osc p₀ (mf p₀) (Y 0 ω') ∂μ := by
        rw [← integral_sub (hq_int p hp) (hq_int p₀ hp₀Θ)]
        exact abs_integral_le_integral_abs.trans
          (integral_mono ((hq_int p hp).sub (hq_int p₀ hp₀Θ)).abs (hosc_int p₀ hp₀Θ (mf p₀))
            fun ω' => hosc_ge p₀ hp₀Θ (mf p₀) (Y 0 ω') hp hdist)
      have hEosc := hmf p₀ hp₀Θ
      have hosc_avg : (n : ℝ)⁻¹ * (∑ t ∈ Finset.range n, osc p₀ (mf p₀) (Y t ω)) < ε / 2 := by
        linarith [(le_abs_self _).trans_lt hoscn]
      have h1 := abs_sub_le ((n : ℝ)⁻¹ * ∑ t ∈ Finset.range n, q (Y t ω) p)
        ((n : ℝ)⁻¹ * ∑ t ∈ Finset.range n, q (Y t ω) p₀) (∫ ω', q (Y 0 ω') p ∂μ)
      have h2 := abs_sub_le ((n : ℝ)⁻¹ * ∑ t ∈ Finset.range n, q (Y t ω) p₀)
        (∫ ω', q (Y 0 ω') p₀ ∂μ) (∫ ω', q (Y 0 ω') p ∂μ)
      rw [abs_sub_comm (∫ ω', q (Y 0 ω') p₀ ∂μ)] at h2; linarith
    filter_upwards [ae_all_iff.mpr hfixed] with ω hω ε hε
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
    filter_upwards [hω k] with n hn p hp
    exact (hn p hp).trans (by simpa [one_div] using hk)
  · rw [Set.not_nonempty_iff_eq_empty] at hΘne; subst hΘne
    exact Eventually.of_forall fun _ _ _ => Eventually.of_forall fun _ _ hp => hp.elim

end UniformSLLN

/-! ### 2. Shared Continuity, Entrywise, and Base-Moment Helpers -/

section ConvTAnalysis

variable {κ : Type*} [Fintype κ] [DecidableEq κ]
variable (ι : κ → Type*) [∀ k, Fintype (ι k)] [∀ k, DecidableEq (ι k)]
local notation "Σι" => (k : κ) × ι k
local notation "EucΞ" => EuclideanSpace ℝ ((k : κ) × ι k)
local notation "MatΞ" => Matrix ((k : κ) × ι k) ((k : κ) × ι k) ℝ

private lemma contOn_sum {P α : Type*} [TopologicalSpace P] {K : Set P} (s : Finset α)
    {f : α → P → ℝ} (hf : ∀ a ∈ s, ContinuousOn (f a) K) :
    ContinuousOn (fun p => ∑ a ∈ s, f a p) K := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuousOn_const
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]; exact (hf a (Finset.mem_insert_self _ _)).add
      (ih fun b hb => hf b (Finset.mem_insert_of_mem hb))

private lemma continuousOn_apply_comp {α P : Type*} [TopologicalSpace P] {K : Set P}
    {f : P → α → ℝ} (hf : ContinuousOn f K) (a : α) : ContinuousOn (fun p => f p a) K :=
  (continuous_apply a).comp_continuousOn hf

private lemma continuousOn_mat_entry {α β P : Type*} [TopologicalSpace P] {K : Set P}
    {f : P → Matrix α β ℝ} (hf : ContinuousOn f K) (i : α) (j : β) :
    ContinuousOn (fun p => f p i j) K :=
  (continuous_apply j).comp_continuousOn ((continuous_apply i).comp_continuousOn hf)

private lemma norm_le_sum_abs {α : Type*} [Fintype α] (x : EuclideanSpace ℝ α) :
    ‖x‖ ≤ ∑ i : α, |x i| := by
  have hnn : 0 ≤ ∑ i : α, |x i| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hsq : ‖x‖ ^ 2 ≤ (∑ i : α, |x i|) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, sq, Finset.sum_mul]
    exact Finset.sum_le_sum fun i _ => by
      rw [Real.norm_eq_abs, sq]; exact mul_le_mul_of_nonneg_left
        (Finset.single_le_sum (fun j _ => abs_nonneg (x j)) (Finset.mem_univ i)) (abs_nonneg _)
  nlinarith [norm_nonneg x]

private lemma continuousOn_matrix_inv {α P : Type*} [Fintype α] [DecidableEq α]
    [TopologicalSpace P] {K : Set P} {f : P → Matrix α α ℝ} (hf : ContinuousOn f K)
    (hdet : ∀ p ∈ K, (f p).det ≠ 0) : ContinuousOn (fun p => (f p)⁻¹) K := by
  rw [show (fun p => (f p)⁻¹) = fun p => (f p).det⁻¹ • (f p).adjugate from
    funext fun p => by rw [Matrix.inv_def, Ring.inverse_eq_inv']]
  have hadj_c : ContinuousOn (fun p => (f p).adjugate) K :=
    continuousOn_pi.mpr fun i => continuousOn_pi.mpr fun j =>
      let e : α → ℝ := Pi.single (M := fun _ => ℝ) i 1
      ((continuous_id.matrix_det).comp_continuousOn (f := fun p => (f p).updateRow j e)
        (continuousOn_pi.mpr fun r => continuousOn_pi.mpr fun c => by
          by_cases h : r = j
          · subst h; exact continuousOn_const.congr fun p _ => by
              change (f p).updateRow r e r c = e c; rw [Matrix.updateRow_self]
          · exact (continuousOn_mat_entry hf r c).congr fun p _ => by
              change (f p).updateRow j e r c = f p r c; rw [Matrix.updateRow_ne h])).congr
        fun p _ => Matrix.adjugate_apply (f p) i j
  exact (((continuous_id.matrix_det).comp_continuousOn hf).inv₀ hdet).smul hadj_c

private lemma transpose_mul_eBlock_apply (A : MatΞ) (k : κ) (a : Σι) (i : ι k) :
    (Aᵀ * eBlock (ι := ι) k) a i = A ⟨k, i⟩ a := by
  simp [Matrix.mul_apply, Matrix.transpose_apply, eBlock_apply]

private lemma eBlock_transpose_mul_apply (A : MatΞ) (k : κ) (i : ι k) (a : Σι) :
    ((eBlock (ι := ι) k)ᵀ * A) i a = A ⟨k, i⟩ a := by
  simp [Matrix.mul_apply, Matrix.transpose_apply, eBlock_apply]

private lemma eBlock_outer_apply (A : MatΞ) (k : κ) (Xk : EuclideanSpace ℝ (ι k)) (a b : Σι) :
    (Aᵀ * eBlock (ι := ι) k * Matrix.vecMulVec Xk.ofLp Xk.ofLp * (eBlock (ι := ι) k)ᵀ * A) a b =
    ((Aᵀ * eBlock (ι := ι) k).toEuclideanLin Xk a) *
      ((Aᵀ * eBlock (ι := ι) k).toEuclideanLin Xk b) := by
  rw [show Aᵀ * eBlock (ι := ι) k * Matrix.vecMulVec Xk.ofLp Xk.ofLp * (eBlock (ι := ι) k)ᵀ * A =
      ((Aᵀ * eBlock (ι := ι) k) * Matrix.vecMulVec Xk.ofLp Xk.ofLp) * ((eBlock (ι := ι) k)ᵀ * A) by
        simp only [Matrix.mul_assoc], Matrix.mul_apply]
  have hL (j : ι k) : ((Aᵀ * eBlock (ι := ι) k) * Matrix.vecMulVec Xk.ofLp Xk.ofLp) a j =
      ((Aᵀ * eBlock (ι := ι) k).toEuclideanLin Xk a) * Xk j := by
    rw [Matrix.mul_apply]; simp only [Matrix.vecMulVec_apply, Matrix.toLpLin_apply, Matrix.mulVec,
      dotProduct, Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ => by ring
  simp_rw [hL, eBlock_transpose_mul_apply, mul_assoc, ← Finset.mul_sum]
  congr 1; simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
  exact Finset.sum_congr rfl fun j _ => by rw [transpose_mul_eBlock_apply]; ring

private lemma replicateRow_eBlock_apply (A : MatΞ) (k : κ) (Xk : EuclideanSpace ℝ (ι k)) (s : Σι) :
    (Matrix.replicateRow Unit Xk.ofLp * ((eBlock (ι := ι) k)ᵀ * A)) () s =
      ((Aᵀ * eBlock (ι := ι) k).toEuclideanLin Xk) s := by
  rw [Matrix.mul_apply]; simp only [Matrix.replicateRow_apply, Matrix.toLpLin_apply, Matrix.mulVec,
    dotProduct]; exact Finset.sum_congr rfl fun i _ => by
      rw [eBlock_transpose_mul_apply, transpose_mul_eBlock_apply, mul_comm]

private lemma continuousOn_convTResponse {P : Type*} [TopologicalSpace P] {K : Set P}
    {μf : P → EucΞ} {Ξf : P → MatΞ} (hμ : ContinuousOn μf K) (hΞ : ContinuousOn Ξf K)
    (hdet : ∀ p ∈ K, (Ξf p).det ≠ 0) (y : EucΞ) :
    ContinuousOn (fun p => convTResponse ι (μf p) (Ξf p) y) K :=
  ((PiLp.continuous_toLp 2 (fun _ : Σι => ℝ)).comp_continuousOn
    (continuousOn_pi.mpr fun a => contOn_sum Finset.univ fun b _ =>
      (continuousOn_mat_entry (continuousOn_matrix_inv hΞ hdet) a b).mul
        ((continuousOn_const (c := y b)).sub
          ((EuclideanSpace.proj (𝕜 := ℝ) b).continuous.comp_continuousOn hμ)))).congr fun p _ => by
    ext a; simp [convTResponse_def, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]

private lemma continuousOn_convTClusterResponse {P : Type*} [TopologicalSpace P] {K : Set P}
    {μf : P → EucΞ} {Ξf : P → MatΞ} (hμ : ContinuousOn μf K) (hΞ : ContinuousOn Ξf K)
    (hdet : ∀ p ∈ K, (Ξf p).det ≠ 0) (k : κ) (y : EucΞ) :
    ContinuousOn (fun p => convTClusterResponse ι (μf p) (Ξf p) k y) K :=
  ((eBlock (ι := ι) k)ᵀ.toEuclideanLin.continuous_of_finiteDimensional.comp_continuousOn
    (continuousOn_convTResponse ι hμ hΞ hdet y)).congr fun p _ =>
      convTClusterResponse_def ι (μf p) (Ξf p) k y

private lemma continuousOn_convTWeight_comp {P : Type*} [TopologicalSpace P] {K : Set P}
    {μf : P → EucΞ} {Ξf : P → MatΞ} {νf : P → κ → ℝ} (hμ : ContinuousOn μf K)
    (hΞ : ContinuousOn Ξf K) (hν : ContinuousOn νf K) (hdet : ∀ p ∈ K, (Ξf p).det ≠ 0)
    (hν_pos : ∀ p ∈ K, ∀ k, 0 < νf p k) (k : κ) (y : EucΞ) :
    ContinuousOn (fun p => convTWeight ι (νf p k)
      (convTClusterResponse ι (μf p) (Ξf p) k y)) K := by
  rw [show (fun p => convTWeight ι (νf p k) (convTClusterResponse ι (μf p) (Ξf p) k y)) =
    fun p => (νf p k + Fintype.card (ι k)) /
      (νf p k + ‖convTClusterResponse ι (μf p) (Ξf p) k y‖ ^ 2) from
    funext fun p => convTWeight_def ι (νf p k) _]
  have hνk := continuousOn_apply_comp hν k
  exact (hνk.add continuousOn_const).div
    (hνk.add (((continuousOn_convTClusterResponse ι hμ hΞ hdet k y).norm).pow 2)) fun p hp => by
      have := hν_pos p hp k; positivity

private lemma exists_matrix_entry_bound {α β P : Type*} [Finite α] [Finite β]
    [TopologicalSpace P] {K : Set P} (hK : IsCompact K) {f : P → Matrix α β ℝ}
    (hf : ContinuousOn f K) : ∃ M : ℝ, 0 ≤ M ∧ ∀ p ∈ K, ∀ i j, |f p i j| ≤ M := by
  let _ := Fintype.ofFinite α; let _ := Fintype.ofFinite β
  have hbound (i : α) (j : β) : ∃ C : ℝ, ∀ p ∈ K, |f p i j| ≤ C := by
    obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn (continuousOn_mat_entry hf i j)
    exact ⟨C, fun p hp => by simpa [Real.norm_eq_abs] using hC p hp⟩
  choose C hC using hbound
  refine ⟨∑ i : α, ∑ j : β, max (C i j) 0,
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => le_max_right _ _,
    fun p hp i j => ((hC i j p hp).trans (le_max_left _ _)).trans <|
      (Finset.single_le_sum (fun b _ => le_max_right (C i b) 0) (Finset.mem_univ j)).trans <|
      Finset.single_le_sum (fun _ _ => Finset.sum_nonneg fun _ _ => le_max_right _ _)
        (Finset.mem_univ i)⟩

private lemma exists_nu_bounds {κ' P : Type*} [Finite κ'] [TopologicalSpace P] {K : Set P}
    (hK : IsCompact K) {νf : P → κ' → ℝ} (hν : ContinuousOn νf K)
    (hν_pos : ∀ p ∈ K, ∀ k, 0 < νf p k) :
    ∃ ν_min ν_max : ℝ, 0 < ν_min ∧ 0 < ν_max ∧
      ∀ p ∈ K, ∀ k : κ', ν_min ≤ νf p k ∧ νf p k ≤ ν_max := by
  let _ := Fintype.ofFinite κ'
  by_cases hKne : K.Nonempty
  · have hbounds (k : κ') : ∃ a b : ℝ, 0 < a ∧ ∀ p ∈ K, a ≤ νf p k ∧ νf p k ≤ b := by
      have hcont := continuousOn_apply_comp hν k
      obtain ⟨p_min, hp_min, hmin⟩ := hK.exists_isMinOn hKne hcont
      obtain ⟨p_max, _, hmax⟩ := hK.exists_isMaxOn hKne hcont
      exact ⟨νf p_min k, νf p_max k, hν_pos p_min hp_min k, fun p hp => ⟨hmin hp, hmax hp⟩⟩
    choose a b ha hab using hbounds
    by_cases hκ : Nonempty κ'
    · have huniv : (Finset.univ : Finset κ').Nonempty := Finset.univ_nonempty
      refine ⟨Finset.univ.inf' huniv a, max (Finset.univ.sup' huniv b) 1,
        (Finset.lt_inf'_iff huniv).mpr fun k _ => ha k,
        lt_of_lt_of_le zero_lt_one (le_max_right _ _), fun p hp k =>
        ⟨(Finset.inf'_le a (Finset.mem_univ k)).trans (hab k p hp).1,
          (hab k p hp).2.trans ((Finset.le_sup' b (Finset.mem_univ k)).trans (le_max_left _ _))⟩⟩
    · exact ⟨1, 1, zero_lt_one, zero_lt_one, fun _ _ k => (hκ ⟨k⟩).elim⟩
  · rw [Set.not_nonempty_iff_eq_empty] at hKne; subst hKne
    exact ⟨1, 1, zero_lt_one, zero_lt_one, fun _ hp => hp.elim⟩

private lemma norm_clusterResponse_le_norm_response (μ : EucΞ) (Ξ : MatΞ) (k : κ) (y : EucΞ) :
    ‖convTClusterResponse ι μ Ξ k y‖ ≤ ‖convTResponse ι μ Ξ y‖ := by
  have hsq : ‖convTClusterResponse ι μ Ξ k y‖ ^ 2 ≤ ‖convTResponse ι μ Ξ y‖ ^ 2 := by
    rw [convTClusterResponse_def, toEuclideanLin_transpose_eBlock,
      EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fintype.sum_sigma]
    exact Finset.single_le_sum
      (f := fun j : κ => ∑ i : ι j, ‖convTResponse ι μ Ξ y ⟨j, i⟩‖ ^ 2)
      (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ k)
  nlinarith [norm_nonneg (convTClusterResponse ι μ Ξ k y), norm_nonneg (convTResponse ι μ Ξ y)]

private lemma norm_sq_eq_sum_cluster_norm_sq (x : EucΞ) :
    ‖x‖ ^ 2 = ∑ k : κ, ‖(eBlock (ι := ι) k)ᵀ.toEuclideanLin x‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fintype.sum_sigma]
  exact Finset.sum_congr rfl fun k _ => by
    rw [toEuclideanLin_transpose_eBlock, EuclideanSpace.norm_sq_eq]

private lemma norm_toEuclideanLin_le {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    (M : Matrix α β ℝ) {B : ℝ} (hB : 0 ≤ B) (hM : ∀ i j, |M i j| ≤ B)
    (v : EuclideanSpace ℝ β) :
    ‖M.toEuclideanLin v‖ ≤ (Fintype.card α : ℝ) * (Fintype.card β : ℝ) * B * ‖v‖ := by
  refine (norm_le_sum_abs _).trans <| (Finset.sum_le_card_nsmul _ _
      ((Fintype.card β : ℝ) * B * ‖v‖) fun i _ => ?_).trans_eq
    (by rw [Finset.card_univ, nsmul_eq_mul]; ring)
  simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
  exact (Finset.abs_sum_le_sum_abs _ _).trans <|
    (Finset.sum_le_card_nsmul _ _ (B * ‖v‖) fun j _ => by
      rw [abs_mul]; exact mul_le_mul (hM i j) (PiLp.norm_apply_le v j) (abs_nonneg _) hB).trans_eq
      (by rw [Finset.card_univ, nsmul_eq_mul, mul_assoc])

private lemma exists_response_linear_bound {P : Type*} [TopologicalSpace P] {K : Set P}
    (hK : IsCompact K) {μf : P → EucΞ} {Ξf : P → MatΞ}
    (hμ : ContinuousOn μf K) (hΞ : ContinuousOn Ξf K) (hdet : ∀ p ∈ K, (Ξf p).det ≠ 0)
    (μ₀ : EucΞ) {Ξ₀ : MatΞ} (hΞ₀ : Ξ₀.det ≠ 0) :
    ∃ C₀ C₁ : ℝ, 0 ≤ C₀ ∧ 0 ≤ C₁ ∧ ∀ p ∈ K, ∀ y : EucΞ,
      ‖convTResponse ι (μf p) (Ξf p) y‖ ≤ C₀ + C₁ * ‖convTResponse ι μ₀ Ξ₀ y‖ := by
  obtain ⟨MA, hMA0, hMA⟩ := exists_matrix_entry_bound hK (continuousOn_matrix_inv hΞ hdet)
  let M0 : ℝ := ∑ i : Σι, ∑ j : Σι, |Ξ₀ i j|
  have hM0_0 : 0 ≤ M0 := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hM0 (i j : Σι) : |Ξ₀ i j| ≤ M0 :=
    (Finset.single_le_sum (f := fun b : Σι => |Ξ₀ i b|) (fun _ _ => abs_nonneg _)
      (Finset.mem_univ j)).trans (Finset.single_le_sum
        (f := fun a : Σι => ∑ b : Σι, |Ξ₀ a b|)
        (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ i))
  obtain ⟨Mμ, hMμ⟩ := hK.exists_bound_of_continuousOn
    (continuousOn_const.sub hμ : ContinuousOn (fun p => μ₀ - μf p) K)
  let cA : ℝ := (Fintype.card Σι : ℝ) * (Fintype.card Σι : ℝ) * MA
  let c0 : ℝ := (Fintype.card Σι : ℝ) * (Fintype.card Σι : ℝ) * M0
  refine ⟨cA * max Mμ 0, cA * c0, by positivity, by positivity, fun p hp y => ?_⟩
  have hsplit : y - μf p = Ξ₀.toEuclideanLin (convTResponse ι μ₀ Ξ₀ y) + (μ₀ - μf p) := by
    have hmul : Ξ₀.toEuclideanLin (convTResponse ι μ₀ Ξ₀ y) = y - μ₀ := by
      rw [convTResponse_def]; simp only [Matrix.toEuclideanLin, ← LinearMap.comp_apply,
        ← Matrix.toLpLin_mul_same, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hΞ₀),
        Matrix.toLpLin_one, LinearMap.id_apply]
    rw [hmul]; abel
  rw [convTResponse_def, hsplit, map_add]; have hcA : 0 ≤ cA := by positivity
  have h1 := (norm_toEuclideanLin_le (Ξf p)⁻¹ hMA0 (hMA p hp)
    (Ξ₀.toEuclideanLin (convTResponse ι μ₀ Ξ₀ y))).trans
    (mul_le_mul_of_nonneg_left (norm_toEuclideanLin_le Ξ₀ hM0_0 hM0 (convTResponse ι μ₀ Ξ₀ y)) hcA)
  have h2 := (norm_toEuclideanLin_le (Ξf p)⁻¹ hMA0 (hMA p hp) (μ₀ - μf p)).trans
    (mul_le_mul_of_nonneg_left ((hMμ p hp).trans (le_max_left Mμ 0)) hcA)
  exact (norm_add_le _ _).trans (by linarith)

omit [DecidableEq κ] in
private lemma integrable_norm_convTBaseMeasure {ν : κ → ℝ} (hν : ∀ k, 1 < ν k) :
    Integrable (fun x : EucΞ => ‖x‖) (convTBaseMeasure ι (fun k => (ν k : WithTop ℝ))) := by
  classical
  have hdom : Integrable (fun x : EucΞ => ∑ p : Σι, |x p|)
      (convTBaseMeasure ι (fun k => (ν k : WithTop ℝ))) :=
    integrable_finsetSum _ fun ⟨k, a⟩ _ => by
      simpa [toEuclideanLin_transpose_eBlock] using
        (integrable_coord_base ι (fun j => zero_lt_one.trans (hν j)) (hν k) a).abs
  exact hdom.mono' continuous_norm.measurable.aestronglyMeasurable (Eventually.of_forall fun x => by
    rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg x)]; exact norm_le_sum_abs x)

omit [DecidableEq κ] in
private lemma integrable_norm_sq_convTBaseMeasure {ν : κ → ℝ} (hν : ∀ k, 2 < ν k) :
    Integrable (fun x : EucΞ => ‖x‖ ^ 2) (convTBaseMeasure ι (fun k => (ν k : WithTop ℝ))) := by
  classical
  rw [show (fun x : EucΞ => ‖x‖ ^ 2) = fun x => ∑ k : κ, ∑ a : ι k,
      ((eBlock (ι := ι) k)ᵀ.toEuclideanLin x a * (eBlock (ι := ι) k)ᵀ.toEuclideanLin x a) from
    funext fun x => by
      rw [EuclideanSpace.norm_sq_eq, Fintype.sum_sigma]
      exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun a _ => by
        simp [toEuclideanLin_transpose_eBlock, sq]]
  exact integrable_finsetSum _ fun k _ => integrable_finsetSum _ fun a _ => by
    simpa only [zero_div, Real.rpow_zero, one_mul] using
      (moment_tWeight_rpow_two_coord ι (fun j => lt_trans (by norm_num) (hν j)) k (p := 0)
        (by linarith [hν k]) (by linarith [hν k]) a a).1

omit [Fintype κ] in
private lemma JBlock_eq_eBlock_mul (k : κ) :
    JBlock (ι := ι) k = eBlock (ι := ι) k * (eBlock (ι := ι) k)ᵀ := by
  ext ⟨j, i⟩ q; rw [JBlock_apply, Matrix.mul_apply]
  simp only [Matrix.transpose_apply, eBlock_apply]
  by_cases hp : j = k
  · subst j; rw [Finset.sum_eq_single i (fun a _ ha => by
      simp [show (⟨k, i⟩ : Σι) ≠ ⟨k, a⟩ from fun h => ha (eq_of_heq (Sigma.mk.inj h).2).symm])
      fun h => False.elim (h (Finset.mem_univ _))]
    by_cases hq : (⟨k, i⟩ : Σι) = q <;> [simp [hq]; simp [hq, Ne.symm hq]]
  · simp [hp, show ∀ a : ι k, (⟨j, i⟩ : Σι) ≠ ⟨k, a⟩ from
      fun a h => hp (congrArg Sigma.fst h)]

private lemma abs_JBlock_mul_le {A : MatΞ} {M : ℝ} (hM : 0 ≤ M) (hA : ∀ i j, |A i j| ≤ M)
    (k : κ) (a b : Σι) :
    |(Aᵀ * JBlock (ι := ι) k * A) a b| ≤ (Fintype.card (ι k) : ℝ) * M ^ 2 := by
  rw [show Aᵀ * JBlock (ι := ι) k * A = (Aᵀ * eBlock (ι := ι) k) * ((eBlock (ι := ι) k)ᵀ * A) by
    rw [JBlock_eq_eBlock_mul]; simp only [Matrix.mul_assoc], Matrix.mul_apply]
  exact (Finset.abs_sum_le_sum_abs _ _).trans <|
    (Finset.sum_le_card_nsmul _ _ (M ^ 2) fun i _ => by
      rw [transpose_mul_eBlock_apply, eBlock_transpose_mul_apply, abs_mul, sq]
      exact mul_le_mul (hA _ _) (hA _ _) (abs_nonneg _) hM).trans_eq
      (by rw [Finset.card_univ, nsmul_eq_mul])

private lemma abs_eBlock_mul_vec_le {A : MatΞ} {M : ℝ} (hM : 0 ≤ M) (hA : ∀ i j, |A i j| ≤ M)
    (k : κ) (Xk : EuclideanSpace ℝ (ι k)) (a : Σι) :
    |((Aᵀ * eBlock (ι := ι) k).toEuclideanLin Xk) a| ≤ (Fintype.card (ι k) : ℝ) * M * ‖Xk‖ := by
  simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
  exact (Finset.abs_sum_le_sum_abs _ _).trans <|
    (Finset.sum_le_card_nsmul _ _ (M * ‖Xk‖) fun i _ => by
      rw [abs_mul, transpose_mul_eBlock_apply]
      exact mul_le_mul (hA ⟨k, i⟩ a) (PiLp.norm_apply_le Xk i) (abs_nonneg _) hM).trans_eq
      (by rw [Finset.card_univ, nsmul_eq_mul, mul_assoc])

private lemma abs_Mk_entry_le {A : MatΞ} {M : ℝ} (hM : 0 ≤ M) (hA : ∀ i j, |A i j| ≤ M)
    (k : κ) (Xk : EuclideanSpace ℝ (ι k)) (X : EucΞ) (r c : Σι) :
    |((Aᵀ * eBlock (ι := ι) k) * Matrix.vecMulVec Xk.ofLp X.ofLp) r c| ≤
      (Fintype.card (ι k) : ℝ) * M * ‖Xk‖ * ‖X‖ := by
  rw [Matrix.mul_apply]
  exact (Finset.abs_sum_le_sum_abs _ _).trans <|
    (Finset.sum_le_card_nsmul _ _ (M * (‖Xk‖ * ‖X‖)) fun i _ => by
      rw [transpose_mul_eBlock_apply, Matrix.vecMulVec_apply, abs_mul, abs_mul]
      exact mul_le_mul (hA ⟨k, i⟩ r) (mul_le_mul (PiLp.norm_apply_le Xk i)
        (PiLp.norm_apply_le X c) (abs_nonneg _) (norm_nonneg _)) (by positivity) hM).trans_eq
      (by rw [Finset.card_univ, nsmul_eq_mul]; ring)

/-! ### 3. Log-Likelihood Continuity, Uniform Dominance, and Strict KL Identifiability -/

variable {P : Type*} [TopologicalSpace P] {K : Set P}

omit [Fintype κ] [DecidableEq κ] [∀ k, DecidableEq (ι k)] in
private lemma continuousOn_tLogConst {νf : P → κ → ℝ} (hν : ContinuousOn νf K)
    (hν_pos : ∀ p ∈ K, ∀ k, 0 < νf p k) (k : κ) :
    ContinuousOn (fun p => tLogConst (νf p k) (Fintype.card (ι k))) K := by
  have hlogG : ContinuousOn (fun x : ℝ => Real.log (Real.Gamma x)) (Set.Ioi 0) := fun x hx =>
    (Real.differentiableAt_log_Gamma fun m => by
      linarith [Nat.cast_nonneg (α := ℝ) m, hx.out]).continuousAt.continuousWithinAt
  have hνk := continuousOn_apply_comp hν k
  rw [show (fun p => tLogConst (νf p k) (Fintype.card (ι k))) = fun p =>
      Real.log (Real.Gamma ((νf p k + Fintype.card (ι k)) / 2)) - Real.log (Real.Gamma (νf p k / 2))
        - (Fintype.card (ι k) : ℝ) / 2 * Real.log (νf p k * π) from
    funext fun p => tLogConst_def (νf p k) (Fintype.card (ι k))]
  exact ((hlogG.comp ((hνk.add continuousOn_const).div_const 2) fun p hp =>
      show 0 < (νf p k + Fintype.card (ι k)) / 2 by have := hν_pos p hp k; positivity).sub
    (hlogG.comp (hνk.div_const 2) fun p hp =>
      show 0 < νf p k / 2 by have := hν_pos p hp k; positivity)).sub
    (continuousOn_const.mul ((hνk.mul continuousOn_const).log fun p hp => by
      dsimp only [Pi.mul_apply]; have := hν_pos p hp k; positivity))

private lemma continuousOn_log_det_mul_transpose {Ξf : P → MatΞ} (hΞ : ContinuousOn Ξf K)
    (hΞ_det : ∀ p ∈ K, (Ξf p).det ≠ 0) :
    ContinuousOn (fun p => Real.log (Ξf p * (Ξf p)ᵀ).det) K :=
  ((((continuous_id.matrix_det).comp_continuousOn hΞ).mul
      ((continuous_id.matrix_det).comp_continuousOn hΞ)).congr fun p _ => by
    rw [Matrix.det_mul, Matrix.det_transpose]; rfl).log fun p hp => by
      rw [Matrix.det_mul, Matrix.det_transpose]; exact mul_ne_zero (hΞ_det p hp) (hΞ_det p hp)

/-- Continuity of `p ↦ convTLogLik ι (μf p) (Ξf p) (νf p) y` on any set `K` where `Ξf p` is
invertible and `νf p k > 0`. -/
theorem continuousOn_convTLogLik {μf : P → EucΞ} {Ξf : P → MatΞ} {νf : P → κ → ℝ}
    (hμ_cont : ContinuousOn μf K) (hΞ_cont : ContinuousOn Ξf K) (hν_cont : ContinuousOn νf K)
    (hΞ_det : ∀ p ∈ K, (Ξf p).det ≠ 0) (hν_pos : ∀ p ∈ K, ∀ k, 0 < νf p k) (y : EucΞ) :
    ContinuousOn (fun p => convTLogLik ι (μf p) (Ξf p) (νf p) y) K := by
  rw [show (fun p => convTLogLik ι (μf p) (Ξf p) (νf p) y) = fun p =>
      -(1 / 2 : ℝ) * Real.log (Ξf p * (Ξf p)ᵀ).det +
        ∑ k : κ, (tLogConst (νf p k) (Fintype.card (ι k)) - ((νf p k + Fintype.card (ι k)) / 2) *
          Real.log (1 + ‖convTClusterResponse ι (μf p) (Ξf p) k y‖ ^ 2 / νf p k)) from
    funext fun p => convTLogLik_def ι (μf p) (Ξf p) (νf p) y]
  refine (continuousOn_const.mul (continuousOn_log_det_mul_transpose ι hΞ_cont hΞ_det)).add
    (contOn_sum Finset.univ fun k _ => ?_)
  have hνk := continuousOn_apply_comp hν_cont k
  have hq : ContinuousOn (fun p => 1 + ‖convTClusterResponse ι (μf p) (Ξf p) k y‖ ^ 2 / νf p k) K :=
    continuousOn_const.add
      ((((continuousOn_convTClusterResponse ι hμ_cont hΞ_cont hΞ_det k y).norm).pow 2).div hνk
        fun p hp => (hν_pos p hp k).ne')
  exact (continuousOn_tLogConst ι hν_cont hν_pos k).sub
    (((hνk.add continuousOn_const).div_const 2).mul (hq.log fun p hp => by
      have := hν_pos p hp k; positivity))

private lemma log_one_add_le_add {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Real.log (1 + a + b) ≤ Real.log (1 + a) + Real.log (1 + b) :=
  (Real.log_le_log (by positivity) (by nlinarith)).trans_eq
    (Real.log_mul (by positivity) (by positivity))

private lemma log_one_add_sum_le {α : Type*} (s : Finset α) {u : α → ℝ} (hu : ∀ i ∈ s, 0 ≤ u i) :
    Real.log (1 + ∑ i ∈ s, u i) ≤ ∑ i ∈ s, Real.log (1 + u i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, ← add_assoc]
    linarith [log_one_add_le_add (hu a (Finset.mem_insert_self _ _))
        (Finset.sum_nonneg fun i hi => hu i (Finset.mem_insert_of_mem hi)),
      ih fun i hi => hu i (Finset.mem_insert_of_mem hi)]

private lemma log_one_add_mul_le {c u : ℝ} (hc : 0 ≤ c) (hu : 0 ≤ u) :
    Real.log (1 + c * u) ≤ Real.log (1 + c) + Real.log (1 + u) :=
  (Real.log_le_log (by positivity) (by nlinarith)).trans_eq
    (Real.log_mul (by positivity) (by positivity))

/-- Uniform integrable log-likelihood dominance envelope on any compact parameter set `K`
(`Convolt.tex` Appendix lines 2697–2746), valid for all `ν₀ k > 0`. -/
theorem exists_logLik_envelope_of_isCompact (hK : IsCompact K)
    {μf : P → EucΞ} {Ξf : P → MatΞ} {νf : P → κ → ℝ}
    (hμ_cont : ContinuousOn μf K) (hΞ_cont : ContinuousOn Ξf K) (hν_cont : ContinuousOn νf K)
    (hΞ_det : ∀ p ∈ K, (Ξf p).det ≠ 0) (hν_pos : ∀ p ∈ K, ∀ k, 0 < νf p k)
    (μ₀ : EucΞ) {Ξ₀ : MatΞ} (hΞ₀ : Ξ₀.det ≠ 0) {ν₀ : κ → ℝ} (hν₀ : ∀ k, 0 < ν₀ k) :
    ∃ d : EucΞ → ℝ,
      Integrable d (convTMeasure ι μ₀ Ξ₀ (fun k => (ν₀ k : WithTop ℝ))) ∧
      ∀ y, ∀ p ∈ K, |convTLogLik ι (μf p) (Ξf p) (νf p) y| ≤ d y := by
  obtain ⟨ν_min, ν_max, hν_min, hν_max, hν_bnd⟩ := exists_nu_bounds hK hν_cont hν_pos
  obtain ⟨C₀, C₁, hC₀, hC₁, hX_bnd⟩ :=
    exists_response_linear_bound ι hK hμ_cont hΞ_cont hΞ_det μ₀ hΞ₀
  obtain ⟨B₀, hB₀⟩ := hK.exists_bound_of_continuousOn <|
    ((continuousOn_const (c := -(1 / 2 : ℝ))).mul
      (continuousOn_log_det_mul_transpose ι hΞ_cont hΞ_det)).add
      (contOn_sum Finset.univ fun k _ => continuousOn_tLogConst ι hν_cont hν_pos k)
  let B := max B₀ 0; let ν₀_sum : ℝ := ∑ l : κ, ν₀ l
  have hν₀_sum : 0 ≤ ν₀_sum := Finset.sum_nonneg fun l _ => (hν₀ l).le
  let c_add : ℝ := 2 * C₀ ^ 2 / ν_min; let c_mul : ℝ := 2 * C₁ ^ 2 * ν₀_sum / ν_min
  let n_sum : ℝ := ∑ k : κ, ((ν_max + Fintype.card (ι k)) / 2)
  have hc_add : 0 ≤ c_add := by positivity
  have hc_mul : 0 ≤ c_mul := by positivity
  let d : EucΞ → ℝ := fun y =>
    B + n_sum * (Real.log (1 + c_add) + (Fintype.card κ : ℝ) * Real.log (1 + c_mul) +
      ∑ l : κ, Real.log (1 + ‖convTClusterResponse ι μ₀ Ξ₀ l y‖ ^ 2 / ν₀ l))
  refine ⟨d, ?_, fun y p hp => ?_⟩
  · have hν₀' : ∀ k, (0 : WithTop ℝ) < (ν₀ k : WithTop ℝ) := fun k => WithTop.coe_pos.mpr (hν₀ k)
    have : IsProbabilityMeasure (convTBaseMeasure ι fun k => (ν₀ k : WithTop ℝ)) :=
      isProbabilityMeasure_convTBaseMeasure ι hν₀'
    rw [integrable_convTMeasure_iff ι μ₀ hΞ₀]; dsimp only [d]
    refine (integrable_const _).add
      (((integrable_const _).add (integrable_finsetSum _ fun l _ => ?_)).const_mul _)
    simp_rw [convTClusterResponse_affineEquiv ι μ₀ hΞ₀ l]
    exact (integral_log_one_add_cluster_norm_sq_div_convTBaseMeasure ι hν₀' l rfl).1
  · rw [convTLogLik_def, Finset.sum_sub_distrib, ← add_sub_assoc]
    have hconst_le : |-(1 / 2 : ℝ) * Real.log (Ξf p * (Ξf p)ᵀ).det +
        ∑ k : κ, tLogConst (νf p k) (Fintype.card (ι k))| ≤ B :=
      (by simpa [Real.norm_eq_abs] using hB₀ p hp : _ ≤ B₀).trans (le_max_left _ _)
    have hlog_k (k : κ) :
        Real.log (1 + ‖convTClusterResponse ι (μf p) (Ξf p) k y‖ ^ 2 / νf p k) ≤
          Real.log (1 + c_add) + (Fintype.card κ : ℝ) * Real.log (1 + c_mul) +
            ∑ l : κ, Real.log (1 + ‖convTClusterResponse ι μ₀ Ξ₀ l y‖ ^ 2 / ν₀ l) := by
      have hsq_le : ‖convTClusterResponse ι (μf p) (Ξf p) k y‖ ^ 2 ≤
          2 * C₀ ^ 2 + 2 * C₁ ^ 2 * ‖convTResponse ι μ₀ Ξ₀ y‖ ^ 2 := by
        have h1 := pow_le_pow_left₀ (norm_nonneg _)
          ((norm_clusterResponse_le_norm_response ι (μf p) (Ξf p) k y).trans (hX_bnd p hp y)) 2
        linarith [sq_nonneg (C₀ - C₁ * ‖convTResponse ι μ₀ Ξ₀ y‖)]
      have hsum_le : ‖convTResponse ι μ₀ Ξ₀ y‖ ^ 2 ≤
          ν₀_sum * ∑ l : κ, (‖convTClusterResponse ι μ₀ Ξ₀ l y‖ ^ 2 / ν₀ l) := by
        rw [norm_sq_eq_sum_cluster_norm_sq ι, Finset.mul_sum]
        refine Finset.sum_le_sum fun l _ => ?_
        rw [convTClusterResponse_def]
        have heq : ‖(eBlock (ι := ι) l)ᵀ.toEuclideanLin (convTResponse ι μ₀ Ξ₀ y)‖ ^ 2 =
            ν₀ l * (‖(eBlock (ι := ι) l)ᵀ.toEuclideanLin (convTResponse ι μ₀ Ξ₀ y)‖ ^ 2 / ν₀ l) :=
          by field_simp [(hν₀ l).ne']
        nth_rw 1 [heq]
        exact mul_le_mul_of_nonneg_right
          (Finset.single_le_sum (fun j _ => (hν₀ j).le) (Finset.mem_univ l))
          (div_nonneg (sq_nonneg _) (hν₀ l).le)
      have harg_le : 1 + ‖convTClusterResponse ι (μf p) (Ξf p) k y‖ ^ 2 / νf p k ≤
          1 + c_add + ∑ l : κ, c_mul * (‖convTClusterResponse ι μ₀ Ξ₀ l y‖ ^ 2 / ν₀ l) := by
        have hdiv := (div_le_div_of_nonneg_right hsq_le (hν_pos p hp k).le).trans
          (div_le_div_of_nonneg_left (by positivity) hν_min (hν_bnd p hp k).1)
        have hmul_sum : 2 * C₁ ^ 2 * ‖convTResponse ι μ₀ Ξ₀ y‖ ^ 2 / ν_min ≤
            ∑ l : κ, c_mul * (‖convTClusterResponse ι μ₀ Ξ₀ l y‖ ^ 2 / ν₀ l) := by
          rw [← Finset.mul_sum]
          exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsum_le (by positivity))
            hν_min.le).trans_eq (by dsimp only [c_mul]; ring)
        dsimp only [c_add]
        linarith [add_div (2 * C₀ ^ 2) (2 * C₁ ^ 2 * ‖convTResponse ι μ₀ Ξ₀ y‖ ^ 2) ν_min]
      have hterm_nn (l : κ) : 0 ≤ c_mul * (‖convTClusterResponse ι μ₀ Ξ₀ l y‖ ^ 2 / ν₀ l) :=
        mul_nonneg hc_mul (div_nonneg (sq_nonneg _) (hν₀ l).le)
      exact (Real.log_le_log (by have := hν_pos p hp k; positivity) harg_le).trans <|
        (log_one_add_le_add hc_add (Finset.sum_nonneg fun l _ => hterm_nn l)).trans <|
        (add_le_add le_rfl (log_one_add_sum_le _ fun l _ => hterm_nn l)).trans <|
        (add_le_add le_rfl (Finset.sum_le_sum fun l _ =>
          log_one_add_mul_le hc_mul (div_nonneg (sq_nonneg _) (hν₀ l).le))).trans_eq
          (by rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring)
    have hlog_sum_nn : 0 ≤ ∑ k : κ, ((νf p k + Fintype.card (ι k)) / 2) *
        Real.log (1 + ‖convTClusterResponse ι (μf p) (Ξf p) k y‖ ^ 2 / νf p k) :=
      Finset.sum_nonneg fun k _ => mul_nonneg (by have := hν_pos p hp k; positivity)
        (Real.log_nonneg (le_add_of_nonneg_right (div_nonneg (sq_nonneg _) (hν_pos p hp k).le)))
    have hlog_sum_le : ∑ k : κ, ((νf p k + Fintype.card (ι k)) / 2) *
        Real.log (1 + ‖convTClusterResponse ι (μf p) (Ξf p) k y‖ ^ 2 / νf p k) ≤
        n_sum * (Real.log (1 + c_add) + (Fintype.card κ : ℝ) * Real.log (1 + c_mul) +
          ∑ l : κ, Real.log (1 + ‖convTClusterResponse ι μ₀ Ξ₀ l y‖ ^ 2 / ν₀ l)) := by
      rw [Finset.sum_mul]
      exact Finset.sum_le_sum fun k _ => mul_le_mul (by linarith [(hν_bnd p hp k).2]) (hlog_k k)
        (Real.log_nonneg (le_add_of_nonneg_right (div_nonneg (sq_nonneg _) (hν_pos p hp k).le)))
        (by positivity)
    exact (abs_sub _ _).trans <| by
      rw [abs_of_nonneg hlog_sum_nn]; exact add_le_add hconst_le hlog_sum_le

private lemma continuous_convTLogLik_y (μ : EucΞ) (Ξ : MatΞ) {ν : κ → ℝ} (hν : ∀ k, 0 < ν k) :
    Continuous (convTLogLik ι μ Ξ ν) := by
  rw [show convTLogLik ι μ Ξ ν = fun y => -(1 / 2 : ℝ) * Real.log (Ξ * Ξᵀ).det +
      ∑ k : κ, (tLogConst (ν k) (Fintype.card (ι k)) - ((ν k + Fintype.card (ι k)) / 2) *
        Real.log (1 + ‖(eBlock (ι := ι) k)ᵀ.toEuclideanLin
          (Ξ⁻¹.toEuclideanLin (y - μ))‖ ^ 2 / ν k)) from funext fun y => by
      simp_rw [convTLogLik_def, convTClusterResponse_def, convTResponse_def]]
  refine continuous_const.add (continuousOn_univ.mp (contOn_sum Finset.univ fun k _ =>
    (continuous_const.sub (continuous_const.mul (Continuous.log ?_ fun y => by
      have := hν k; positivity))).continuousOn))
  exact continuous_const.add
    ((((eBlock (ι := ι) k)ᵀ.toEuclideanLin.continuous_of_finiteDimensional.comp
      (Ξ⁻¹.toEuclideanLin.continuous_of_finiteDimensional.comp
        (continuous_id.sub continuous_const))).norm.pow 2).div_const (ν k))

/-- Integrability of `convTLogLik ι μ Ξ ν` under `convTMeasure ι μ₀ Ξ₀ ν₀` for all `ν, ν₀ > 0`
and invertible `Ξ, Ξ₀`. -/
theorem integrable_convTLogLik {μ₀ μ : EucΞ} {Ξ₀ Ξ : MatΞ} {ν₀ ν : κ → ℝ}
    (hΞ₀ : Ξ₀.det ≠ 0) (hΞ : Ξ.det ≠ 0) (hν₀ : ∀ k, 0 < ν₀ k) (hν : ∀ k, 0 < ν k) :
    Integrable (convTLogLik ι μ Ξ ν) (convTMeasure ι μ₀ Ξ₀ (fun k => (ν₀ k : WithTop ℝ))) := by
  obtain ⟨d, hd_int, hd_dom⟩ := exists_logLik_envelope_of_isCompact ι (P := Unit) isCompact_univ
    (μf := fun _ => μ) (Ξf := fun _ => Ξ) (νf := fun _ => ν)
    continuousOn_const continuousOn_const continuousOn_const
    (fun _ _ => hΞ) (fun _ _ => hν) μ₀ hΞ₀ hν₀
  exact hd_int.mono' (continuous_convTLogLik_y ι μ Ξ hν).measurable.aestronglyMeasurable
    (Eventually.of_forall fun y => by rw [Real.norm_eq_abs]; exact hd_dom y () (Set.mem_univ ()))

/-- Strict Kullback–Leibler identifiability of `convTMeasure`: whenever two invertible finite-`ν`
convolution-$t$ laws are distinct, the cross-expected log-likelihood is strictly less than the
self-expected log-likelihood (`Convolt.tex` Appendix lines 2747–2762). -/
theorem integral_convTLogLik_lt_self {μ₀ μ : EucΞ} {Ξ₀ Ξ : MatΞ} {ν₀ ν : κ → ℝ}
    (hΞ₀ : Ξ₀.det ≠ 0) (hΞ : Ξ.det ≠ 0) (hν₀ : ∀ k, 0 < ν₀ k) (hν : ∀ k, 0 < ν k)
    (hne : convTMeasure ι μ Ξ (fun k => (ν k : WithTop ℝ)) ≠
           convTMeasure ι μ₀ Ξ₀ (fun k => (ν₀ k : WithTop ℝ))) :
    ∫ y, convTLogLik ι μ Ξ ν y ∂(convTMeasure ι μ₀ Ξ₀ (fun k => (ν₀ k : WithTop ℝ))) <
      ∫ y, convTLogLik ι μ₀ Ξ₀ ν₀ y ∂(convTMeasure ι μ₀ Ξ₀ (fun k => (ν₀ k : WithTop ℝ))) := by
  have hν₀' : ∀ k, (0 : WithTop ℝ) < (ν₀ k : WithTop ℝ) := fun k => WithTop.coe_pos.mpr (hν₀ k)
  have hν' : ∀ k, (0 : WithTop ℝ) < (ν k : WithTop ℝ) := fun k => WithTop.coe_pos.mpr (hν k)
  let P₀ := convTMeasure ι μ₀ Ξ₀ (fun k => (ν₀ k : WithTop ℝ))
  let P₁ := convTMeasure ι μ Ξ (fun k => (ν k : WithTop ℝ))
  let g := convTPDFReal ι μ₀ Ξ₀ (fun k => (ν₀ k : WithTop ℝ))
  let f := convTPDFReal ι μ Ξ (fun k => (ν k : WithTop ℝ))
  have : IsProbabilityMeasure P₀ := isProbabilityMeasure_convTMeasure ι μ₀ Ξ₀ hν₀'
  have : IsProbabilityMeasure P₁ := isProbabilityMeasure_convTMeasure ι μ Ξ hν'
  have hg_pos (y : EucΞ) : 0 < g y := convTPDFReal_pos ι μ₀ hΞ₀ hν₀' y
  have hf_pos (y : EucΞ) : 0 < f y := convTPDFReal_pos ι μ hΞ hν' y
  have hg_cont : Continuous g := (show g = fun y => Real.exp (convTLogLik ι μ₀ Ξ₀ ν₀ y) from
    funext fun y => (exp_convTLogLik_eq_convTPDFReal ι μ₀ hΞ₀ hν₀ y).symm) ▸
    Real.continuous_exp.comp (continuous_convTLogLik_y ι μ₀ Ξ₀ hν₀)
  have hf_cont : Continuous f := (show f = fun y => Real.exp (convTLogLik ι μ Ξ ν y) from
    funext fun y => (exp_convTLogLik_eq_convTPDFReal ι μ hΞ hν y).symm) ▸
    Real.continuous_exp.comp (continuous_convTLogLik_y ι μ Ξ hν)
  have hratio_cont : Continuous (fun y => f y / g y) := hf_cont.div hg_cont fun y => (hg_pos y).ne'
  have hlog_eq (y : EucΞ) :
      convTLogLik ι μ Ξ ν y - convTLogLik ι μ₀ Ξ₀ ν₀ y = Real.log (f y / g y) := by
    rw [Real.log_div (hf_pos y).ne' (hg_pos y).ne']; dsimp only [f, g]
    rw [← exp_convTLogLik_eq_convTPDFReal ι μ hΞ hν y,
      ← exp_convTLogLik_eq_convTPDFReal ι μ₀ hΞ₀ hν₀ y, Real.log_exp, Real.log_exp]
  have hP₀_wd : P₀ = volume.withDensity (fun y => ENNReal.ofReal (g y)) :=
    convTMeasure_eq_withDensity ι μ₀ hΞ₀ hν₀'
  have hP₁_wd : P₁ = volume.withDensity (fun y => ENNReal.ofReal (f y)) :=
    convTMeasure_eq_withDensity ι μ hΞ hν'
  have hlint_f : ∫⁻ y, ENNReal.ofReal (f y) ∂volume = 1 := by
    have h1 : P₁ Set.univ = 1 := measure_univ
    rwa [hP₁_wd, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at h1
  have hsmul : (fun y => (ENNReal.ofReal (g y)).toReal • (f y / g y)) = f := funext fun y => by
    rw [ENNReal.toReal_ofReal (hg_pos y).le, smul_eq_mul, mul_div_cancel₀ _ (hg_pos y).ne']
  have hratio_int : Integrable (fun y => f y / g y) P₀ := by
    rw [hP₀_wd, integrable_withDensity_iff_integrable_smul₀'
      (measurable_convTPDFReal ι μ₀ Ξ₀ _).ennreal_ofReal.aemeasurable
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top), hsmul]
    exact ⟨hf_cont.measurable.aestronglyMeasurable, by
      rw [HasFiniteIntegral, show (fun y => ‖f y‖ₑ) = fun y => ENNReal.ofReal (f y) from
        funext fun y => Real.eNorm_eq_ofReal (hf_pos y).le, hlint_f]; exact ENNReal.one_lt_top⟩
  have hratio_eq_one : ∫ y, f y / g y ∂P₀ = 1 := by
    rw [hP₀_wd, integral_withDensity_eq_integral_toReal_smul
      (measurable_convTPDFReal ι μ₀ Ξ₀ _).ennreal_ofReal
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top), hsmul,
      integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun y => (hf_pos y).le)
        hf_cont.measurable.aestronglyMeasurable, hlint_f, ENNReal.toReal_one]
  let φ : EucΞ → ℝ := fun y => (f y / g y - 1) - Real.log (f y / g y)
  have hφ_nn (y : EucΞ) : 0 ≤ φ y :=
    sub_nonneg.mpr (Real.log_le_sub_one_of_pos (div_pos (hf_pos y) (hg_pos y)))
  have hφ_cont : Continuous φ := (hratio_cont.sub continuous_const).sub
    (hratio_cont.log fun y => (div_pos (hf_pos y) (hg_pos y)).ne')
  have hL₁_int := integrable_convTLogLik ι (μ₀ := μ₀) (μ := μ) hΞ₀ hΞ hν₀ hν
  have hL₀_int := integrable_convTLogLik ι (μ₀ := μ₀) (μ := μ₀) hΞ₀ hΞ₀ hν₀ hν₀
  have hsub1 : Integrable (fun y => f y / g y - 1) P₀ := hratio_int.sub (integrable_const (1 : ℝ))
  have hsub2 : Integrable (fun y => convTLogLik ι μ Ξ ν y - convTLogLik ι μ₀ Ξ₀ ν₀ y) P₀ :=
    hL₁_int.sub hL₀_int
  have hφ_int : Integrable φ P₀ := (hsub1.sub hsub2).congr
    (Eventually.of_forall fun y => by simp only [Pi.sub_apply, φ, hlog_eq y])
  have hφ_integral : ∫ y, φ y ∂P₀ =
      ∫ y, convTLogLik ι μ₀ Ξ₀ ν₀ y ∂P₀ - ∫ y, convTLogLik ι μ Ξ ν y ∂P₀ := by
    rw [integral_congr_ae (Eventually.of_forall fun y =>
        show φ y = (f y / g y - 1) - (convTLogLik ι μ Ξ ν y - convTLogLik ι μ₀ Ξ₀ ν₀ y) by
          simp only [φ, hlog_eq y]),
      integral_sub hsub1 hsub2, integral_sub hratio_int (integrable_const 1),
      integral_sub hL₁_int hL₀_int, hratio_eq_one, integral_const, probReal_univ, one_smul]; ring
  obtain ⟨y₀, hy₀⟩ : ∃ y₀, f y₀ ≠ g y₀ := by
    by_contra hall; push Not at hall
    refine hne ?_
    change P₁ = P₀; rw [hP₁_wd, hP₀_wd]
    exact withDensity_congr_ae (Eventually.of_forall fun y => congrArg ENNReal.ofReal (hall y))
  have hφ_y₀ : 0 < φ y₀ := sub_pos.mpr (Real.log_lt_sub_one_of_pos
    (div_pos (hf_pos y₀) (hg_pos y₀)) fun h =>
      hy₀ (by rwa [div_eq_one_iff_eq (hg_pos y₀).ne'] at h))
  let U : Set EucΞ := {y | φ y₀ / 2 < φ y}
  have hU_open : IsOpen U := isOpen_lt continuous_const hφ_cont
  have hP₀U_pos : 0 < P₀ U := by
    rw [hP₀_wd, withDensity_apply _ hU_open.measurableSet]
    have hvol_pos : 0 < volume U := hU_open.measure_pos volume ⟨y₀, half_lt_self hφ_y₀⟩
    by_contra h0
    have hae := (lintegral_eq_zero_iff (measurable_convTPDFReal ι μ₀ Ξ₀ _).ennreal_ofReal).mp
      (nonpos_iff_eq_zero.mp (not_lt.mp h0))
    exact hvol_pos.ne' (by simpa [ae_iff] using hae.mono fun y h1 =>
      (ENNReal.ofReal_pos.mpr (hg_pos y)).ne' h1)
  have hlower : (φ y₀ / 2) * (P₀ U).toReal ≤ ∫ y, φ y ∂P₀ :=
    (show (φ y₀ / 2) * (P₀ U).toReal = ∫ _y in U, (φ y₀ / 2) ∂P₀ by
      rw [setIntegral_const, smul_eq_mul, Measure.real_def, mul_comm]).le.trans <|
      (setIntegral_mono_on (integrableOn_const (measure_ne_top P₀ U))
        hφ_int.integrableOn hU_open.measurableSet fun _ hy => le_of_lt hy).trans
        (setIntegral_le_integral hφ_int (Eventually.of_forall hφ_nn))
  linarith [hφ_integral, lt_of_lt_of_le
    (mul_pos (half_pos hφ_y₀) (ENNReal.toReal_pos hP₀U_pos.ne' (measure_ne_top P₀ U))) hlower]

/-! ### 4. Hessian Block Definitions, Dominance Envelopes, and Continuity -/

/-- Repaired cross-Hessian block $\nabla_{\mu \nu_k}$ matching `hasDerivAt_scoreMu_nu`
(`Convolt.tex` line 988). -/
def hessMuNu (μ : EucΞ) (Ξ : MatΞ) (ν : κ → ℝ) (k : κ) (y : EucΞ) : EucΞ :=
  let Xk := convTClusterResponse ι μ Ξ k y; let Wk := convTWeight ι (ν k) Xk
  ((1 / (ν k + Fintype.card (ι k))) * (Wk - Wk ^ 2)) •
    (Ξ⁻¹ᵀ * eBlock (ι := ι) k).toEuclideanLin Xk

theorem hessMuNu_def (μ : EucΞ) (Ξ : MatΞ) (ν : κ → ℝ) (k : κ) (y : EucΞ) :
    hessMuNu ι μ Ξ ν k y =
      let Xk := convTClusterResponse ι μ Ξ k y; let Wk := convTWeight ι (ν k) Xk
      ((1 / (ν k + Fintype.card (ι k))) * (Wk - Wk ^ 2)) •
        (Ξ⁻¹ᵀ * eBlock (ι := ι) k).toEuclideanLin Xk := by unfold hessMuNu; rfl

/-- Diagonal degree-of-freedom Hessian block $\nabla_{\nu_k \nu_k}$ matching
`hasDerivAt_scoreNu_nu_same` (`Convolt.tex` line 992). -/
def hessNuNuDiag (μ : EucΞ) (Ξ : MatΞ) (ν : κ → ℝ) (k : κ) (y : EucΞ) : ℝ :=
  let nk : ℝ := Fintype.card (ι k); let Wk := convTWeight ι (ν k) (convTClusterResponse ι μ Ξ k y)
  (1 / 4 : ℝ) * Real.polygamma 1 ((ν k + nk) / 2) - (1 / 4 : ℝ) * Real.polygamma 1 (ν k / 2) +
    1 / (2 * ν k) + (1 / (2 * (ν k + nk))) * (Wk ^ 2 - 2 * Wk)

theorem hessNuNuDiag_def (μ : EucΞ) (Ξ : MatΞ) (ν : κ → ℝ) (k : κ) (y : EucΞ) :
    hessNuNuDiag ι μ Ξ ν k y =
      let nk : ℝ := Fintype.card (ι k)
      let Wk := convTWeight ι (ν k) (convTClusterResponse ι μ Ξ k y)
      (1 / 4 : ℝ) * Real.polygamma 1 ((ν k + nk) / 2) - (1 / 4 : ℝ) * Real.polygamma 1 (ν k / 2) +
        1 / (2 * ν k) + (1 / (2 * (ν k + nk))) * (Wk ^ 2 - 2 * Wk) := by unfold hessNuNuDiag; rfl

/-- Full $K \times K$ diagonal degree-of-freedom Hessian matrix $\nabla_{\nu\nu'}$ matching
`hasDerivAt_scoreNu_nu_same` and `hasDerivAt_scoreNu_nu_ne` (`Convolt.tex` lines 992–993). -/
def hessNuNuMatrix (μ : EucΞ) (Ξ : MatΞ) (ν : κ → ℝ) (y : EucΞ) : Matrix κ κ ℝ :=
  Matrix.diagonal (fun k => hessNuNuDiag ι μ Ξ ν k y)

theorem hessNuNuMatrix_def (μ : EucΞ) (Ξ : MatΞ) (ν : κ → ℝ) (y : EucΞ) :
    hessNuNuMatrix ι μ Ξ ν y = Matrix.diagonal (fun k => hessNuNuDiag ι μ Ξ ν k y) := by
  unfold hessNuNuMatrix; rfl

private lemma isProb_convT (μ₀ : EucΞ) (Ξ₀ : MatΞ) {ν₀ : κ → ℝ} (hν₀ : ∀ k, 0 < ν₀ k) :
    IsProbabilityMeasure (convTMeasure ι μ₀ Ξ₀ fun k => (ν₀ k : WithTop ℝ)) :=
  isProbabilityMeasure_convTMeasure ι μ₀ Ξ₀ fun k => WithTop.coe_pos.mpr (hν₀ k)

omit [Fintype κ] [DecidableEq κ] [∀ k, DecidableEq (ι k)] in
private lemma weight_le_of_bounds {k : κ} {ν ν_min ν_max : ℝ} (hν_min : 0 < ν_min)
    (hlo : ν_min ≤ ν) (hhi : ν ≤ ν_max) (Xk : EuclideanSpace ℝ (ι k)) :
    convTWeight ι ν Xk ≤ (ν_max + Fintype.card (ι k)) / ν_min :=
  (convTWeight_le ι (lt_of_lt_of_le hν_min hlo) Xk).trans
    (div_le_div₀ (add_nonneg (by linarith) (Nat.cast_nonneg _)) (by linarith) hν_min hlo)

omit [Fintype κ] [DecidableEq κ] [∀ k, DecidableEq (ι k)] in
private lemma weight_mul_norm_le_of_bounds {k : κ} {ν ν_min ν_max : ℝ} (hν_min : 0 < ν_min)
    (hlo : ν_min ≤ ν) (hhi : ν ≤ ν_max) (Xk : EuclideanSpace ℝ (ι k)) :
    convTWeight ι ν Xk * ‖Xk‖ ≤ (ν_max + Fintype.card (ι k)) / (2 * √ν_min) :=
  (convTWeight_mul_norm_le ι (lt_of_lt_of_le hν_min hlo) Xk).trans
    (div_le_div₀ (add_nonneg (by linarith) (Nat.cast_nonneg _)) (by linarith) (by positivity)
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hlo) zero_le_two))

omit [Fintype κ] [DecidableEq κ] [∀ k, DecidableEq (ι k)] in
private lemma weight_sq_norm_sq_div_le {k : κ} {ν ν_min ν_max : ℝ} (hν_min : 0 < ν_min)
    (hlo : ν_min ≤ ν) (hhi : ν ≤ ν_max) (Xk : EuclideanSpace ℝ (ι k)) :
    convTWeight ι ν Xk ^ 2 * ‖Xk‖ ^ 2 / (ν + Fintype.card (ι k)) ≤
      (ν_max + Fintype.card (ι k)) / ν_min := by
  have hν : 0 < ν := lt_of_lt_of_le hν_min hlo; have hWk_pos := convTWeight_pos ι hν Xk
  have hfrac := (div_le_one (by positivity)).mpr (convTWeight_mul_norm_sq_le ι hν Xk)
  rw [show convTWeight ι ν Xk ^ 2 * ‖Xk‖ ^ 2 / (ν + Fintype.card (ι k)) =
      convTWeight ι ν Xk * (convTWeight ι ν Xk * ‖Xk‖ ^ 2 / (ν + Fintype.card (ι k))) by ring]
  exact (mul_le_mul (weight_le_of_bounds ι hν_min hlo hhi Xk) hfrac (by positivity)
    (div_nonneg (add_nonneg (by linarith) (Nat.cast_nonneg _)) hν_min.le)).trans_eq (mul_one _)

omit [Fintype κ] [DecidableEq κ] [∀ k, DecidableEq (ι k)] in
private lemma weight_mul_norm_div_le {k : κ} {ν ν_min : ℝ} (hν_min : 0 < ν_min)
    (hlo : ν_min ≤ ν) (Xk : EuclideanSpace ℝ (ι k)) :
    convTWeight ι ν Xk * ‖Xk‖ / (ν + Fintype.card (ι k)) ≤ 1 / (2 * √ν_min) := by
  have hν : 0 < ν := lt_of_lt_of_le hν_min hlo
  exact ((div_le_div_of_nonneg_right (convTWeight_mul_norm_le ι hν Xk) (by positivity)).trans_eq
    (show ((ν + Fintype.card (ι k)) / (2 * √ν)) / (ν + Fintype.card (ι k)) = 1 / (2 * √ν) by
      have hne : ν + Fintype.card (ι k) ≠ 0 := by positivity
      field_simp [hne])).trans (div_le_div_of_nonneg_left zero_le_one (by positivity)
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hlo) zero_le_two))

omit [Fintype κ] [DecidableEq κ] [∀ k, DecidableEq (ι k)] in
private lemma continuousOn_nuNuDetPart {νf : P → κ → ℝ} (hν_cont : ContinuousOn νf K)
    (hν_pos : ∀ p ∈ K, ∀ k, 0 < νf p k) (k : κ) :
    ContinuousOn (fun p => (1 / 4 : ℝ) * Real.polygamma 1 ((νf p k + Fintype.card (ι k)) / 2) -
      (1 / 4 : ℝ) * Real.polygamma 1 (νf p k / 2) + 1 / (2 * νf p k)) K := by
  have hpg := (Real.contDiffOn_polygamma_Ioi 1).continuousOn
  have hνk := continuousOn_apply_comp hν_cont k
  exact ((continuousOn_const.mul (hpg.comp ((hνk.add continuousOn_const).div_const 2) fun p hp =>
      show 0 < (νf p k + Fintype.card (ι k)) / 2 by have := hν_pos p hp k; positivity)).sub
    (continuousOn_const.mul (hpg.comp (hνk.div_const 2) fun p hp =>
      show 0 < νf p k / 2 by have := hν_pos p hp k; positivity))).add
    (continuousOn_const.div (continuousOn_const.mul hνk) fun p hp => by
      have := hν_pos p hp k; positivity)

private lemma integrable_norm_response (μ₀ : EucΞ) {Ξ₀ : MatΞ} (hΞ₀ : Ξ₀.det ≠ 0)
    {ν₀ : κ → ℝ} (hν₀ : ∀ k, 1 < ν₀ k) :
    Integrable (fun y => ‖convTResponse ι μ₀ Ξ₀ y‖)
      (convTMeasure ι μ₀ Ξ₀ (fun k => (ν₀ k : WithTop ℝ))) := by
  rw [integrable_convTMeasure_iff ι μ₀ hΞ₀]; simp_rw [convTResponse_affineEquiv ι μ₀ hΞ₀]
  exact integrable_norm_convTBaseMeasure ι hν₀

private lemma integrable_norm_sq_response (μ₀ : EucΞ) {Ξ₀ : MatΞ} (hΞ₀ : Ξ₀.det ≠ 0)
    {ν₀ : κ → ℝ} (hν₀ : ∀ k, 2 < ν₀ k) :
    Integrable (fun y => ‖convTResponse ι μ₀ Ξ₀ y‖ ^ 2)
      (convTMeasure ι μ₀ Ξ₀ (fun k => (ν₀ k : WithTop ℝ))) := by
  rw [integrable_convTMeasure_iff ι μ₀ hΞ₀]; simp_rw [convTResponse_affineEquiv ι μ₀ hΞ₀]
  exact integrable_norm_sq_convTBaseMeasure ι hν₀

variable {μf : P → EuclideanSpace ℝ ((k : κ) × ι k)}
variable {Ξf : P → Matrix ((k : κ) × ι k) ((k : κ) × ι k) ℝ} {νf : P → κ → ℝ}

/-- Uniform constant dominance envelope for `hessMuMu` on any compact parameter set `K`
(`Convolt.tex` Appendix lines 2860–2875), valid for all `ν₀ k > 0`. -/
theorem exists_hessMuMu_envelope_of_isCompact (hK : IsCompact K)
    (hΞ_cont : ContinuousOn Ξf K) (hν_cont : ContinuousOn νf K)
    (hΞ_det : ∀ p ∈ K, (Ξf p).det ≠ 0) (hν_pos : ∀ p ∈ K, ∀ k, 0 < νf p k)
    (μ₀ : EucΞ) (Ξ₀ : MatΞ) {ν₀ : κ → ℝ} (hν₀ : ∀ k, 0 < ν₀ k) :
    ∃ d : EucΞ → ℝ,
      Integrable d (convTMeasure ι μ₀ Ξ₀ (fun k => (ν₀ k : WithTop ℝ))) ∧
      ∀ y, ∀ p ∈ K, ∀ a b, |hessMuMu ι (μf p) (Ξf p) (νf p) y a b| ≤ d y := by
  have := isProb_convT ι μ₀ Ξ₀ hν₀
  obtain ⟨MA, hMA0, hMA⟩ := exists_matrix_entry_bound hK (continuousOn_matrix_inv hΞ_cont hΞ_det)
  obtain ⟨ν_min, ν_max, hν_min, _, hν_bnd⟩ := exists_nu_bounds hK hν_cont hν_pos
  let qk (k : κ) : ℝ := (ν_max + Fintype.card (ι k)) / ν_min
  let C : ℝ := ∑ k : κ, (2 * qk k * (Fintype.card (ι k) : ℝ) ^ 2 * MA ^ 2 +
    qk k * (Fintype.card (ι k) : ℝ) * MA ^ 2)
  refine ⟨fun _ => C, integrable_const C, fun y p hp a b => ?_⟩
  rw [hessMuMu_def]; simp only [Matrix.sum_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
  set A := (Ξf p)⁻¹; set Xk := convTClusterResponse ι (μf p) (Ξf p) k y
  set Wk := convTWeight ι (νf p k) Xk; set nk : ℝ := (Fintype.card (ι k) : ℝ)
  have hνk := hν_pos p hp k; have hWk_pos := convTWeight_pos ι hνk Xk
  have hM1 : |(Aᵀ * eBlock (ι := ι) k * Matrix.vecMulVec Xk.ofLp Xk.ofLp *
      (eBlock (ι := ι) k)ᵀ * A) a b| ≤ nk ^ 2 * MA ^ 2 * ‖Xk‖ ^ 2 := by
    rw [eBlock_outer_apply, abs_mul]
    exact (mul_le_mul (abs_eBlock_mul_vec_le ι hMA0 (hMA p hp) k Xk a)
      (abs_eBlock_mul_vec_le ι hMA0 (hMA p hp) k Xk b) (abs_nonneg _) (by positivity)).trans_eq
      (by ring)
  have ht1 : |2 * Wk ^ 2 / (νf p k + nk) * (Aᵀ * eBlock (ι := ι) k *
      Matrix.vecMulVec Xk.ofLp Xk.ofLp * (eBlock (ι := ι) k)ᵀ * A) a b| ≤
      2 * qk k * nk ^ 2 * MA ^ 2 := by
    rw [abs_mul, abs_of_nonneg (by positivity)]
    exact (mul_le_mul_of_nonneg_left hM1 (by positivity)).trans <|
      (show _ = 2 * (nk ^ 2 * MA ^ 2) * (Wk ^ 2 * ‖Xk‖ ^ 2 / (νf p k + nk)) by ring).le.trans <|
      (mul_le_mul_of_nonneg_left
        (weight_sq_norm_sq_div_le ι hν_min (hν_bnd p hp k).1 (hν_bnd p hp k).2 Xk)
        (by positivity)).trans_eq (by ring)
  have ht2 : |Wk * (Aᵀ * JBlock (ι := ι) k * A) a b| ≤ qk k * nk * MA ^ 2 := by
    rw [abs_mul, abs_of_pos hWk_pos]
    exact (mul_le_mul (weight_le_of_bounds ι hν_min (hν_bnd p hp k).1 (hν_bnd p hp k).2 Xk)
      (abs_JBlock_mul_le ι hMA0 (hMA p hp) k a b) (abs_nonneg _) (by positivity)).trans_eq (by ring)
  exact (abs_sub _ _).trans (add_le_add ht1 ht2)

/-- Uniform constant dominance envelope for `hessMuNu` on any compact parameter set `K`
(`Convolt.tex` Appendix lines 2876–2890), valid for all `ν₀ k > 0`. -/
theorem exists_hessMuNu_envelope_of_isCompact (hK : IsCompact K)
    (hΞ_cont : ContinuousOn Ξf K) (hν_cont : ContinuousOn νf K)
    (hΞ_det : ∀ p ∈ K, (Ξf p).det ≠ 0) (hν_pos : ∀ p ∈ K, ∀ k, 0 < νf p k)
    (μ₀ : EucΞ) (Ξ₀ : MatΞ) {ν₀ : κ → ℝ} (hν₀ : ∀ k, 0 < ν₀ k) (k : κ) :
    ∃ d : EucΞ → ℝ,
      Integrable d (convTMeasure ι μ₀ Ξ₀ (fun j => (ν₀ j : WithTop ℝ))) ∧
      ∀ y, ∀ p ∈ K, ‖hessMuNu ι (μf p) (Ξf p) (νf p) k y‖ ≤ d y := by
  have := isProb_convT ι μ₀ Ξ₀ hν₀
  obtain ⟨MA, hMA0, hMA⟩ := exists_matrix_entry_bound hK (continuousOn_matrix_inv hΞ_cont hΞ_det)
  obtain ⟨ν_min, ν_max, hν_min, _, hν_bnd⟩ := exists_nu_bounds hK hν_cont hν_pos
  let nk : ℝ := Fintype.card (ι k); let W_max := (ν_max + nk) / ν_min
  let C : ℝ := ((1 + W_max) / (2 * √ν_min)) * (Fintype.card Σι : ℝ) * nk * MA
  refine ⟨fun _ => C, integrable_const C, fun y p hp => ?_⟩
  rw [hessMuNu_def, norm_smul, Real.norm_eq_abs]
  set Xk := convTClusterResponse ι (μf p) (Ξf p) k y; set Wk := convTWeight ι (νf p k) Xk
  have hνk := hν_pos p hp k; have hWk_pos := convTWeight_pos ι hνk Xk
  have hWk_le := weight_le_of_bounds ι hν_min (hν_bnd p hp k).1 (hν_bnd p hp k).2 Xk
  have h1mW : |1 - Wk| ≤ 1 + W_max :=
    (abs_sub _ _).trans (by rw [abs_one, abs_of_pos hWk_pos]; linarith)
  have hlin := norm_toEuclideanLin_le ((Ξf p)⁻¹ᵀ * eBlock (ι := ι) k) hMA0
    (fun a i => by rw [transpose_mul_eBlock_apply]; exact hMA p hp ⟨k, i⟩ a) Xk
  rw [show Wk - Wk ^ 2 = (1 - Wk) * Wk by ring, abs_mul, abs_mul,
    abs_of_pos (by positivity : 0 < 1 / (νf p k + nk)), abs_of_pos hWk_pos]
  exact (mul_le_mul_of_nonneg_left hlin (by positivity)).trans <|
    (show _ = (|1 - Wk| * (Wk * ‖Xk‖ / (νf p k + nk))) * ((Fintype.card Σι : ℝ) * nk * MA) by
      ring).le.trans <| (mul_le_mul_of_nonneg_right
      (mul_le_mul h1mW (weight_mul_norm_div_le ι hν_min (hν_bnd p hp k).1 Xk)
        (by positivity) (by positivity)) (by positivity)).trans_eq (by dsimp only [C]; ring)

/-- Uniform integrable dominance envelope for `hessMuXiMatrix` on any compact parameter set `K`
(`Convolt.tex` Appendix lines 2891–2915), valid for all `ν₀ k > 1`. -/
theorem exists_hessMuXiMatrix_envelope_of_isCompact (hK : IsCompact K)
    (hμ_cont : ContinuousOn μf K) (hΞ_cont : ContinuousOn Ξf K) (hν_cont : ContinuousOn νf K)
    (hΞ_det : ∀ p ∈ K, (Ξf p).det ≠ 0) (hν_pos : ∀ p ∈ K, ∀ k, 0 < νf p k)
    (μ₀ : EucΞ) {Ξ₀ : MatΞ} (hΞ₀ : Ξ₀.det ≠ 0) {ν₀ : κ → ℝ} (hν₀ : ∀ k, 1 < ν₀ k) :
    ∃ d : EucΞ → ℝ,
      Integrable d (convTMeasure ι μ₀ Ξ₀ (fun k => (ν₀ k : WithTop ℝ))) ∧
      ∀ y, ∀ p ∈ K, ∀ a b, |hessMuXiMatrix ι (μf p) (Ξf p) (νf p) y a b| ≤ d y := by
  have := isProb_convT ι μ₀ Ξ₀ fun k => zero_lt_one.trans (hν₀ k)
  obtain ⟨MA, hMA0, hMA⟩ := exists_matrix_entry_bound hK (continuousOn_matrix_inv hΞ_cont hΞ_det)
  obtain ⟨ν_min, ν_max, hν_min, _, hν_bnd⟩ := exists_nu_bounds hK hν_cont hν_pos
  obtain ⟨C₀, C₁, _, _, hX_bnd⟩ := exists_response_linear_bound ι hK hμ_cont hΞ_cont hΞ_det μ₀ hΞ₀
  let qk (k : κ) : ℝ := (ν_max + Fintype.card (ι k)) / ν_min
  let rk (k : κ) : ℝ := (ν_max + Fintype.card (ι k)) / (2 * √ν_min)
  let b₀ (k : κ) : ℝ := rk k * (Fintype.card (ι k) : ℝ) * MA ^ 2
  let b₁ (k : κ) : ℝ :=
    2 * qk k * (Fintype.card (ι k) : ℝ) ^ 2 * MA ^ 2 + qk k * (Fintype.card (ι k) : ℝ) * MA ^ 2
  have hB₁ : 0 ≤ ∑ k : κ, b₁ k := Finset.sum_nonneg fun k _ => by dsimp only [b₁, qk]; positivity
  refine ⟨fun y => (∑ k : κ, b₀ k) + (∑ k : κ, b₁ k) * (C₀ + C₁ * ‖convTResponse ι μ₀ Ξ₀ y‖),
    (integrable_const _).add (((integrable_const _).add
      ((integrable_norm_response ι μ₀ hΞ₀ hν₀).const_mul _)).const_mul _),
    fun y p hp ⟨_, r⟩ ⟨q, s⟩ => ?_⟩
  rw [hessMuXiMatrix_def]; simp only [Matrix.sum_apply, Matrix.sub_apply, Matrix.add_apply]
  set A := (Ξf p)⁻¹; set X := convTResponse ι (μf p) (Ξf p) y
  refine ((Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum (g := fun k => b₀ k + b₁ k * ‖X‖) fun k _ => ?_)).trans ?_
  · set Xk := convTClusterResponse ι (μf p) (Ξf p) k y; set Wk := convTWeight ι (νf p k) Xk
    set uk := (Aᵀ * eBlock (ι := ι) k).toEuclideanLin Xk; set nk : ℝ := (Fintype.card (ι k) : ℝ)
    set Mk := (Aᵀ * eBlock (ι := ι) k) * Matrix.vecMulVec Xk.ofLp X.ofLp
    have hνk := hν_pos p hp k; have hWk_pos : 0 < Wk := convTWeight_pos ι hνk Xk
    have hlo := (hν_bnd p hp k).1; have hhi := (hν_bnd p hp k).2
    have ht1 : |((-Wk • ((Matrix.replicateRow Unit Xk.ofLp * (eBlock (ι := ι) k)ᵀ * A) ⊗ₖ Aᵀ)) *
        Matrix.kroneckerComm ℝ Σι Σι) ((), r) (q, s)| ≤ b₀ k := by
      rw [neg_smul, Matrix.neg_mul, Matrix.smul_mul, Matrix.neg_apply, Matrix.smul_apply,
        smul_eq_mul, abs_neg, Matrix.mul_kroneckerComm, Matrix.submatrix_apply, id_eq,
        Equiv.prodComm_apply, Prod.swap_prod_mk, Matrix.kroneckerMap_apply,
        Matrix.mul_assoc (Matrix.replicateRow _ _), replicateRow_eBlock_apply, abs_mul, abs_mul,
        abs_of_pos hWk_pos]
      exact (mul_le_mul_of_nonneg_left (mul_le_mul (abs_eBlock_mul_vec_le ι hMA0 (hMA p hp) k Xk s)
          (hMA p hp q r) (abs_nonneg _) (by positivity)) hWk_pos.le).trans <|
        (show _ = (Wk * ‖Xk‖) * (nk * MA ^ 2) by ring).le.trans <| by
          dsimp only [b₀, rk]; rw [mul_assoc _ nk]; exact mul_le_mul_of_nonneg_right
            (weight_mul_norm_le_of_bounds ι hν_min hlo hhi Xk) (by positivity)
    have ht2 : |((2 * Wk ^ 2 / (νf p k + nk)) •
        Matrix.vecMulVec (Matrix.replicateCol Unit uk.ofLp).vec Mk.vec) ((), r) (q, s)| ≤
        2 * qk k * nk ^ 2 * MA ^ 2 * ‖X‖ := by
      simp only [Matrix.smul_apply, smul_eq_mul, Matrix.vecMulVec_apply, Matrix.vec,
        Matrix.replicateCol_apply, abs_mul,
        abs_of_nonneg (by positivity : 0 ≤ 2 * Wk ^ 2 / (νf p k + nk))]
      exact (mul_le_mul_of_nonneg_left (mul_le_mul (abs_eBlock_mul_vec_le ι hMA0 (hMA p hp) k Xk r)
          (abs_Mk_entry_le ι hMA0 (hMA p hp) k Xk X s q) (abs_nonneg _) (by positivity))
          (by positivity)).trans <|
        (show _ = (Wk ^ 2 * ‖Xk‖ ^ 2 / (νf p k + nk)) * (2 * nk ^ 2 * MA ^ 2 * ‖X‖) by
          ring).le.trans <| (mul_le_mul_of_nonneg_right
          (weight_sq_norm_sq_div_le ι hν_min hlo hhi Xk) (by positivity)).trans_eq (by ring)
    have ht3 : |(Wk • (Matrix.replicateRow Unit X.ofLp ⊗ₖ (Aᵀ * JBlock (ι := ι) k * A)))
        ((), r) (q, s)| ≤ qk k * nk * MA ^ 2 * ‖X‖ := by
      simp only [Matrix.smul_apply, smul_eq_mul, Matrix.kroneckerMap_apply,
        Matrix.replicateRow_apply, abs_mul, abs_of_pos hWk_pos]
      exact (mul_le_mul (weight_le_of_bounds ι hν_min hlo hhi Xk)
          (mul_le_mul (PiLp.norm_apply_le X q) (abs_JBlock_mul_le ι hMA0 (hMA p hp) k r s)
            (abs_nonneg _) (norm_nonneg _)) (by positivity) (by positivity)).trans_eq
        (by dsimp only [qk, nk]; ring)
    exact (abs_sub _ _).trans <|
      (add_le_add (abs_add_le _ _) le_rfl).trans (by dsimp only [b₁]; linarith)
  · rw [Finset.sum_add_distrib, ← Finset.sum_mul _ b₁]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (hX_bnd p hp y) hB₁)

/-- Uniform integrable dominance envelope for `hessXiXiMatrix` on any compact parameter set `K`
(`Convolt.tex` Appendix lines 2916–2955), valid for all `ν₀ k > 2`. -/
theorem exists_hessXiXiMatrix_envelope_of_isCompact (hK : IsCompact K)
    (hμ_cont : ContinuousOn μf K) (hΞ_cont : ContinuousOn Ξf K) (hν_cont : ContinuousOn νf K)
    (hΞ_det : ∀ p ∈ K, (Ξf p).det ≠ 0) (hν_pos : ∀ p ∈ K, ∀ k, 0 < νf p k)
    (μ₀ : EucΞ) {Ξ₀ : MatΞ} (hΞ₀ : Ξ₀.det ≠ 0) {ν₀ : κ → ℝ} (hν₀ : ∀ k, 2 < ν₀ k) :
    ∃ d : EucΞ → ℝ,
      Integrable d (convTMeasure ι μ₀ Ξ₀ (fun k => (ν₀ k : WithTop ℝ))) ∧
      ∀ y, ∀ p ∈ K, ∀ a b, |hessXiXiMatrix ι (μf p) (Ξf p) (νf p) y a b| ≤ d y := by
  have := isProb_convT ι μ₀ Ξ₀ fun k => lt_trans (by norm_num) (hν₀ k)
  obtain ⟨MA, hMA0, hMA⟩ := exists_matrix_entry_bound hK (continuousOn_matrix_inv hΞ_cont hΞ_det)
  obtain ⟨ν_min, ν_max, hν_min, _, hν_bnd⟩ := exists_nu_bounds hK hν_cont hν_pos
  obtain ⟨C₀, C₁, _, _, hX_bnd⟩ := exists_response_linear_bound ι hK hμ_cont hΞ_cont hΞ_det μ₀ hΞ₀
  let qk (k : κ) : ℝ := (ν_max + Fintype.card (ι k)) / ν_min
  let rk (k : κ) : ℝ := (ν_max + Fintype.card (ι k)) / (2 * √ν_min)
  let b₁ (k : κ) : ℝ := 2 * rk k * (Fintype.card (ι k) : ℝ) * MA ^ 2
  let b₂ (k : κ) : ℝ :=
    2 * qk k * (Fintype.card (ι k) : ℝ) ^ 2 * MA ^ 2 + qk k * (Fintype.card (ι k) : ℝ) * MA ^ 2
  let B₁ : ℝ := ∑ k : κ, b₁ k; let B₂ : ℝ := ∑ k : κ, b₂ k
  have hB₁ : 0 ≤ B₁ := Finset.sum_nonneg fun k _ => by dsimp only [b₁, rk]; positivity
  have hB₂ : 0 ≤ B₂ := Finset.sum_nonneg fun k _ => by dsimp only [b₂, qk]; positivity
  let d : EucΞ → ℝ := fun y =>
    MA ^ 2 + B₁ + (B₁ + B₂) * (2 * C₀ ^ 2 + 2 * C₁ ^ 2 * ‖convTResponse ι μ₀ Ξ₀ y‖ ^ 2)
  refine ⟨d, (integrable_const _).add (((integrable_const _).add
    ((integrable_norm_sq_response ι μ₀ hΞ₀ hν₀).const_mul _)).const_mul _),
    fun y p hp ⟨a₁, a₂⟩ ⟨b₁', b₂'⟩ => ?_⟩
  rw [hessXiXiMatrix_def]; simp only [Matrix.add_apply, Matrix.sum_apply, Matrix.sub_apply]
  set A := (Ξf p)⁻¹; set X := convTResponse ι (μf p) (Ξf p) y
  have hlead : |((A ⊗ₖ Aᵀ) * Matrix.kroneckerComm ℝ Σι Σι) (a₁, a₂) (b₁', b₂')| ≤ MA ^ 2 := by
    rw [Matrix.mul_kroneckerComm, Matrix.submatrix_apply, id_eq, Equiv.prodComm_apply,
      Prod.swap_prod_mk, Matrix.kroneckerMap_apply, Matrix.transpose_apply, abs_mul, sq]
    exact mul_le_mul (hMA p hp a₁ b₂') (hMA p hp b₁' a₂) (abs_nonneg _) hMA0
  refine ((abs_add_le _ _).trans (add_le_add hlead ((Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum (g := fun k => b₁ k * ‖X‖ + b₂ k * ‖X‖ ^ 2) fun k _ => ?_)))).trans ?_
  · set Xk := convTClusterResponse ι (μf p) (Ξf p) k y; set Wk := convTWeight ι (νf p k) Xk
    set nk : ℝ := (Fintype.card (ι k) : ℝ)
    set Mk := (Aᵀ * eBlock (ι := ι) k) * Matrix.vecMulVec Xk.ofLp X.ofLp
    have hνk := hν_pos p hp k; have hWk_pos : 0 < Wk := convTWeight_pos ι hνk Xk
    have hlo := (hν_bnd p hp k).1; have hhi := (hν_bnd p hp k).2
    have hWX_le := weight_mul_norm_le_of_bounds ι hν_min hlo hhi Xk
    have ht1 : |((2 * Wk ^ 2 / (νf p k + nk)) • Matrix.vecMulVec Mk.vec Mk.vec)
        (a₁, a₂) (b₁', b₂')| ≤ 2 * qk k * nk ^ 2 * MA ^ 2 * ‖X‖ ^ 2 := by
      simp only [Matrix.smul_apply, smul_eq_mul, Matrix.vecMulVec_apply, Matrix.vec, abs_mul,
        abs_of_nonneg (by positivity : 0 ≤ 2 * Wk ^ 2 / (νf p k + nk))]
      exact (mul_le_mul_of_nonneg_left (mul_le_mul (abs_Mk_entry_le ι hMA0 (hMA p hp) k Xk X a₂ a₁)
          (abs_Mk_entry_le ι hMA0 (hMA p hp) k Xk X b₂' b₁') (abs_nonneg _) (by positivity))
          (by positivity)).trans <|
        (show _ = (Wk ^ 2 * ‖Xk‖ ^ 2 / (νf p k + nk)) * (2 * nk ^ 2 * MA ^ 2 * ‖X‖ ^ 2) by
          ring).le.trans <| (mul_le_mul_of_nonneg_right
          (weight_sq_norm_sq_div_le ι hν_min hlo hhi Xk) (by positivity)).trans_eq (by ring)
    have ht2a : |Wk * (((Mkᵀ ⊗ₖ Aᵀ) * Matrix.kroneckerComm ℝ Σι Σι) (a₁, a₂) (b₁', b₂'))| ≤
        rk k * nk * MA ^ 2 * ‖X‖ := by
      rw [Matrix.mul_kroneckerComm, Matrix.submatrix_apply, id_eq, Equiv.prodComm_apply,
        Prod.swap_prod_mk, Matrix.kroneckerMap_apply, Matrix.transpose_apply,
        Matrix.transpose_apply, abs_mul, abs_mul, abs_of_pos hWk_pos]
      exact (mul_le_mul_of_nonneg_left (mul_le_mul (abs_Mk_entry_le ι hMA0 (hMA p hp) k Xk X b₂' a₁)
          (hMA p hp b₁' a₂) (abs_nonneg _) (by positivity)) hWk_pos.le).trans <|
        (show _ = (Wk * ‖Xk‖) * (nk * MA ^ 2 * ‖X‖) by ring).le.trans <|
        (mul_le_mul_of_nonneg_right hWX_le (by positivity)).trans_eq (by ring)
    have ht2b : |Wk * ((Matrix.vecMulVec X.ofLp X.ofLp ⊗ₖ (Aᵀ * JBlock (ι := ι) k * A))
        (a₁, a₂) (b₁', b₂'))| ≤ qk k * nk * MA ^ 2 * ‖X‖ ^ 2 := by
      simp only [Matrix.kroneckerMap_apply, Matrix.vecMulVec_apply, abs_mul, abs_of_pos hWk_pos]
      exact (mul_le_mul (weight_le_of_bounds ι hν_min hlo hhi Xk)
          (mul_le_mul (mul_le_mul (PiLp.norm_apply_le X a₁) (PiLp.norm_apply_le X b₁')
            (abs_nonneg _) (norm_nonneg _)) (abs_JBlock_mul_le ι hMA0 (hMA p hp) k a₂ b₂')
            (abs_nonneg _) (by positivity)) (by positivity) (by positivity)).trans_eq
        (by dsimp only [qk, nk]; ring)
    have ht2c : |Wk * (((A ⊗ₖ Mk) * Matrix.kroneckerComm ℝ Σι Σι) (a₁, a₂) (b₁', b₂'))| ≤
        rk k * nk * MA ^ 2 * ‖X‖ := by
      rw [Matrix.mul_kroneckerComm, Matrix.submatrix_apply, id_eq, Equiv.prodComm_apply,
        Prod.swap_prod_mk, Matrix.kroneckerMap_apply, abs_mul, abs_mul, abs_of_pos hWk_pos]
      exact (mul_le_mul_of_nonneg_left (mul_le_mul (hMA p hp a₁ b₂')
          (abs_Mk_entry_le ι hMA0 (hMA p hp) k Xk X a₂ b₁') (abs_nonneg _) hMA0)
          hWk_pos.le).trans <| (show _ = (Wk * ‖Xk‖) * (nk * MA ^ 2 * ‖X‖) by ring).le.trans <|
        (mul_le_mul_of_nonneg_right hWX_le (by positivity)).trans_eq (by ring)
    have h2sum : |(Wk • ((Mkᵀ ⊗ₖ Aᵀ) * Matrix.kroneckerComm ℝ Σι Σι +
        Matrix.vecMulVec X.ofLp X.ofLp ⊗ₖ (Aᵀ * JBlock (ι := ι) k * A) +
        (A ⊗ₖ Mk) * Matrix.kroneckerComm ℝ Σι Σι)) (a₁, a₂) (b₁', b₂')| ≤
        b₁ k * ‖X‖ + qk k * nk * MA ^ 2 * ‖X‖ ^ 2 := by
      simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul, mul_add]
      exact (abs_add_le _ _).trans
        ((add_le_add (abs_add_le _ _) le_rfl).trans (by dsimp only [b₁]; linarith))
    exact (abs_sub _ _).trans (by dsimp only [b₂]; linarith)
  · rw [Finset.sum_add_distrib, ← Finset.sum_mul _ b₁, ← Finset.sum_mul _ b₂]
    have hX_le : ‖X‖ ≤ 1 + ‖X‖ ^ 2 := by nlinarith [sq_nonneg (‖X‖ - 1)]
    have hX_sq : ‖X‖ ^ 2 ≤ 2 * C₀ ^ 2 + 2 * C₁ ^ 2 * ‖convTResponse ι μ₀ Ξ₀ y‖ ^ 2 := by
      have h1 := pow_le_pow_left₀ (norm_nonneg _) (hX_bnd p hp y) 2
      linarith [sq_nonneg (C₀ - C₁ * ‖convTResponse ι μ₀ Ξ₀ y‖)]
    dsimp only [d, B₁, B₂]; nlinarith

private lemma hessXiNuMatrix_entry (μ : EucΞ) (Ξ : MatΞ) (ν : κ → ℝ) (y : EucΞ)
    (c r : Σι) (k : κ) :
    hessXiNuMatrix ι μ Ξ ν y (c, r) k =
      (1 / (ν k + Fintype.card (ι k)) *
        (convTWeight ι (ν k) (convTClusterResponse ι μ Ξ k y) -
          convTWeight ι (ν k) (convTClusterResponse ι μ Ξ k y) ^ 2)) *
        (((Ξ⁻¹ᵀ * eBlock (ι := ι) k) *
          Matrix.vecMulVec (convTClusterResponse ι μ Ξ k y).ofLp
            (convTResponse ι μ Ξ y).ofLp) r c) := by
  rw [hessXiNuMatrix_apply, hessXiNuVector_def, Matrix.vecLinearEquiv_apply]; rfl

/-- Uniform integrable dominance envelope for `hessXiNuMatrix` on any compact parameter set `K`
(`Convolt.tex` Appendix lines 2956–2966), valid for all `ν₀ k > 1`. -/
theorem exists_hessXiNuMatrix_envelope_of_isCompact (hK : IsCompact K)
    (hμ_cont : ContinuousOn μf K) (hΞ_cont : ContinuousOn Ξf K) (hν_cont : ContinuousOn νf K)
    (hΞ_det : ∀ p ∈ K, (Ξf p).det ≠ 0) (hν_pos : ∀ p ∈ K, ∀ k, 0 < νf p k)
    (μ₀ : EucΞ) {Ξ₀ : MatΞ} (hΞ₀ : Ξ₀.det ≠ 0) {ν₀ : κ → ℝ} (hν₀ : ∀ k, 1 < ν₀ k) :
    ∃ d : EucΞ → ℝ,
      Integrable d (convTMeasure ι μ₀ Ξ₀ (fun k => (ν₀ k : WithTop ℝ))) ∧
      ∀ y, ∀ p ∈ K, ∀ u k, |hessXiNuMatrix ι (μf p) (Ξf p) (νf p) y u k| ≤ d y := by
  have := isProb_convT ι μ₀ Ξ₀ fun k => zero_lt_one.trans (hν₀ k)
  obtain ⟨MA, hMA0, hMA⟩ := exists_matrix_entry_bound hK (continuousOn_matrix_inv hΞ_cont hΞ_det)
  obtain ⟨ν_min, ν_max, hν_min, _, hν_bnd⟩ := exists_nu_bounds hK hν_cont hν_pos
  obtain ⟨C₀, C₁, _, _, hX_bnd⟩ := exists_response_linear_bound ι hK hμ_cont hΞ_cont hΞ_det μ₀ hΞ₀
  let bfun (k : κ) : ℝ :=
    (1 + (ν_max + Fintype.card (ι k)) / ν_min) / (2 * √ν_min) * (Fintype.card (ι k) : ℝ) * MA
  have hB : 0 ≤ ∑ k : κ, bfun k := Finset.sum_nonneg fun k _ => by dsimp only [bfun]; positivity
  refine ⟨fun y => (∑ k : κ, bfun k) * (C₀ + C₁ * ‖convTResponse ι μ₀ Ξ₀ y‖),
    ((integrable_const _).add ((integrable_norm_response ι μ₀ hΞ₀ hν₀).const_mul _)).const_mul _,
    fun y p hp ⟨c, r⟩ k => ?_⟩
  set X := convTResponse ι (μf p) (Ξf p) y; set nk : ℝ := (Fintype.card (ι k) : ℝ)
  set Xk := convTClusterResponse ι (μf p) (Ξf p) k y; set Wk := convTWeight ι (νf p k) Xk
  have hνk := hν_pos p hp k; have hWk_pos := convTWeight_pos ι hνk Xk
  have h1mW : |1 - Wk| ≤ 1 + (ν_max + nk) / ν_min := (abs_sub _ _).trans (by
    rw [abs_one, abs_of_pos hWk_pos]
    linarith [weight_le_of_bounds ι hν_min (hν_bnd p hp k).1 (hν_bnd p hp k).2 Xk])
  rw [hessXiNuMatrix_entry, show Wk - Wk ^ 2 = (1 - Wk) * Wk by ring, abs_mul, abs_mul, abs_mul,
    abs_of_pos (by positivity : 0 < 1 / (νf p k + nk)), abs_of_pos hWk_pos]
  exact (mul_le_mul_of_nonneg_left (abs_Mk_entry_le ι hMA0 (hMA p hp) k Xk X r c)
      (by positivity)).trans <|
    (show _ = (|1 - Wk| * (Wk * ‖Xk‖ / (νf p k + nk))) * (nk * MA * ‖X‖) by ring).le.trans <|
    (mul_le_mul_of_nonneg_right (mul_le_mul h1mW (weight_mul_norm_div_le ι hν_min
      (hν_bnd p hp k).1 Xk) (by positivity) (by positivity)) (by positivity)).trans <|
    (show _ = bfun k * ‖X‖ by dsimp only [bfun]; ring).le.trans (mul_le_mul (Finset.single_le_sum
      (f := bfun) (fun _ _ => by dsimp only [bfun]; positivity) (Finset.mem_univ k))
      (hX_bnd p hp y) (norm_nonneg _) hB)

/-- Uniform constant dominance envelope for `hessNuNuDiag` on any compact parameter set `K`
(`Convolt.tex` Appendix lines 2967–2972), valid for all `ν₀ k > 0`. -/
theorem exists_hessNuNuDiag_envelope_of_isCompact (hK : IsCompact K)
    (hν_cont : ContinuousOn νf K) (hν_pos : ∀ p ∈ K, ∀ k, 0 < νf p k)
    (μ₀ : EucΞ) (Ξ₀ : MatΞ) {ν₀ : κ → ℝ} (hν₀ : ∀ k, 0 < ν₀ k) (k : κ) :
    ∃ d : EucΞ → ℝ,
      Integrable d (convTMeasure ι μ₀ Ξ₀ (fun j => (ν₀ j : WithTop ℝ))) ∧
      ∀ y, ∀ p ∈ K, |hessNuNuDiag ι (μf p) (Ξf p) (νf p) k y| ≤ d y := by
  have := isProb_convT ι μ₀ Ξ₀ hν₀
  obtain ⟨ν_min, ν_max, hν_min, _, hν_bnd⟩ := exists_nu_bounds hK hν_cont hν_pos
  obtain ⟨B₀, hB₀⟩ := hK.exists_bound_of_continuousOn (continuousOn_nuNuDetPart ι hν_cont hν_pos k)
  let nk : ℝ := Fintype.card (ι k); let W_max := (ν_max + nk) / ν_min
  let C : ℝ := max B₀ 0 + (1 / (2 * ν_min)) * (W_max ^ 2 + 2 * W_max)
  refine ⟨fun _ => C, integrable_const C, fun y p hp => ?_⟩
  rw [hessNuNuDiag_def]
  set Xk := convTClusterResponse ι (μf p) (Ξf p) k y; set Wk := convTWeight ι (νf p k) Xk
  have hνk_pos := hν_pos p hp k; have hWk_pos := convTWeight_pos ι hνk_pos Xk
  have hWk_le := weight_le_of_bounds ι hν_min (hν_bnd p hp k).1 (hν_bnd p hp k).2 Xk
  have h1 : |(1 / 4 : ℝ) * Real.polygamma 1 ((νf p k + nk) / 2) -
      (1 / 4 : ℝ) * Real.polygamma 1 (νf p k / 2) + 1 / (2 * νf p k)| ≤ max B₀ 0 :=
    (by simpa [Real.norm_eq_abs] using hB₀ p hp : _ ≤ B₀).trans (le_max_left _ _)
  have h2 : |1 / (2 * (νf p k + nk)) * (Wk ^ 2 - 2 * Wk)| ≤
      (1 / (2 * ν_min)) * (W_max ^ 2 + 2 * W_max) := by
    rw [abs_mul, abs_of_pos (by positivity : 0 < 1 / (2 * (νf p k + nk)))]
    exact mul_le_mul (div_le_div_of_nonneg_left zero_le_one (by positivity)
        (by linarith [(hν_bnd p hp k).1, Nat.cast_nonneg (α := ℝ) (Fintype.card (ι k))]))
      ((abs_sub _ _).trans (by
        rw [abs_of_nonneg (sq_nonneg _), abs_of_pos (mul_pos zero_lt_two hWk_pos)]; nlinarith))
      (abs_nonneg _) (by positivity)
  exact (abs_add_le _ _).trans (add_le_add h1 h2)

/-- Uniform constant dominance envelope for the full $K \times K$ matrix `hessNuNuMatrix` on any
compact parameter set `K`, valid for all `ν₀ k > 0`. -/
theorem exists_hessNuNuMatrix_envelope_of_isCompact (hK : IsCompact K)
    (hν_cont : ContinuousOn νf K) (hν_pos : ∀ p ∈ K, ∀ k, 0 < νf p k)
    (μ₀ : EucΞ) (Ξ₀ : MatΞ) {ν₀ : κ → ℝ} (hν₀ : ∀ k, 0 < ν₀ k) :
    ∃ d : EucΞ → ℝ,
      Integrable d (convTMeasure ι μ₀ Ξ₀ (fun j => (ν₀ j : WithTop ℝ))) ∧
      ∀ y, ∀ p ∈ K, ∀ k l, |hessNuNuMatrix ι (μf p) (Ξf p) (νf p) y k l| ≤ d y := by
  have := isProb_convT ι μ₀ Ξ₀ hν₀
  choose dk hdk_int hdk_dom using fun k : κ =>
    exists_hessNuNuDiag_envelope_of_isCompact ι hK (μf := μf) (Ξf := Ξf) hν_cont hν_pos μ₀ Ξ₀ hν₀ k
  refine ⟨fun y => ∑ k : κ, max (dk k y) 0,
    integrable_finsetSum _ fun k _ => (hdk_int k).sup (integrable_const 0),
    fun y p hp k l => ?_⟩
  rw [hessNuNuMatrix_def, Matrix.diagonal_apply]
  by_cases hkl : k = l
  · subst hkl; simp only [↓reduceIte]
    exact ((hdk_dom k y p hp).trans (le_max_left _ _)).trans
      (Finset.single_le_sum (fun j _ => le_max_right (dk j y) 0) (Finset.mem_univ k))
  · simp only [hkl, ↓reduceIte, abs_zero]
    exact Finset.sum_nonneg fun _ _ => le_max_right _ _

/-! ### 5. Parameter Continuity of All Hessian Blocks -/

omit [Fintype κ] [DecidableEq κ] [∀ k, DecidableEq (ι k)] in
private lemma continuousOn_nu_add_card (hν : ContinuousOn νf K) (k : κ) :
    ContinuousOn (fun p => νf p k + Fintype.card (ι k)) K :=
  (continuousOn_apply_comp hν k).add continuousOn_const

private lemma continuousOn_weight_sq_div_nu_add (hμ : ContinuousOn μf K) (hΞ : ContinuousOn Ξf K)
    (hν : ContinuousOn νf K) (hdet : ∀ p ∈ K, (Ξf p).det ≠ 0) (hν_pos : ∀ p ∈ K, ∀ k, 0 < νf p k)
    (k : κ) (y : EucΞ) :
    ContinuousOn (fun p => 2 * convTWeight ι (νf p k)
      (convTClusterResponse ι (μf p) (Ξf p) k y) ^ 2 / (νf p k + Fintype.card (ι k))) K :=
  (continuousOn_const.mul
    ((continuousOn_convTWeight_comp ι hμ hΞ hν hdet hν_pos k y).pow 2)).div
    (continuousOn_nu_add_card ι hν k) fun p hp => by have := hν_pos p hp k; positivity

private lemma continuousOn_inv_nu_add_mul_w (hμ : ContinuousOn μf K) (hΞ : ContinuousOn Ξf K)
    (hν : ContinuousOn νf K) (hdet : ∀ p ∈ K, (Ξf p).det ≠ 0) (hν_pos : ∀ p ∈ K, ∀ k, 0 < νf p k)
    (k : κ) (y : EucΞ) :
    ContinuousOn (fun p => 1 / (νf p k + Fintype.card (ι k)) *
      (convTWeight ι (νf p k) (convTClusterResponse ι (μf p) (Ξf p) k y) -
        convTWeight ι (νf p k) (convTClusterResponse ι (μf p) (Ξf p) k y) ^ 2)) K := by
  have hWk := continuousOn_convTWeight_comp ι hμ hΞ hν hdet hν_pos k y
  exact (continuousOn_const.div (continuousOn_nu_add_card ι hν k) fun p hp => by
    have := hν_pos p hp k; positivity).mul (hWk.sub (hWk.pow 2))

private lemma continuousOn_Mk_entry (hμ : ContinuousOn μf K) (hΞ : ContinuousOn Ξf K)
    (hdet : ∀ p ∈ K, (Ξf p).det ≠ 0) (k : κ) (y : EucΞ) (r c : Σι) :
    ContinuousOn (fun p => (((Ξf p)⁻¹ᵀ * eBlock (ι := ι) k) *
      Matrix.vecMulVec (convTClusterResponse ι (μf p) (Ξf p) k y).ofLp
        (convTResponse ι (μf p) (Ξf p) y).ofLp) r c) K := by
  rw [show (fun p => (((Ξf p)⁻¹ᵀ * eBlock (ι := ι) k) *
      Matrix.vecMulVec (convTClusterResponse ι (μf p) (Ξf p) k y).ofLp
        (convTResponse ι (μf p) (Ξf p) y).ofLp) r c) = fun p =>
      ∑ i : ι k, (Ξf p)⁻¹ ⟨k, i⟩ r *
        (convTClusterResponse ι (μf p) (Ξf p) k y i * convTResponse ι (μf p) (Ξf p) y c) from
    funext fun p => by
      rw [Matrix.mul_apply]
      exact Finset.sum_congr rfl fun i _ => by
        rw [transpose_mul_eBlock_apply, Matrix.vecMulVec_apply]]
  exact contOn_sum Finset.univ fun i _ =>
    (continuousOn_mat_entry (continuousOn_matrix_inv hΞ hdet) ⟨k, i⟩ r).mul
      (((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp_continuousOn
        (continuousOn_convTClusterResponse ι hμ hΞ hdet k y)).mul
        ((EuclideanSpace.proj (𝕜 := ℝ) c).continuous.comp_continuousOn
          (continuousOn_convTResponse ι hμ hΞ hdet y)))

private lemma continuousOn_uk_entry (hμ : ContinuousOn μf K) (hΞ : ContinuousOn Ξf K)
    (hdet : ∀ p ∈ K, (Ξf p).det ≠ 0) (k : κ) (y : EucΞ) (a : Σι) :
    ContinuousOn (fun p => (((Ξf p)⁻¹ᵀ * eBlock (ι := ι) k).toEuclideanLin
      (convTClusterResponse ι (μf p) (Ξf p) k y)) a) K := by
  rw [show (fun p => (((Ξf p)⁻¹ᵀ * eBlock (ι := ι) k).toEuclideanLin
      (convTClusterResponse ι (μf p) (Ξf p) k y)) a) = fun p =>
      ∑ i : ι k, (Ξf p)⁻¹ ⟨k, i⟩ a * convTClusterResponse ι (μf p) (Ξf p) k y i from
    funext fun p => by
      change (∑ i : ι k, ((Ξf p)⁻¹ᵀ * eBlock (ι := ι) k) a i *
        convTClusterResponse ι (μf p) (Ξf p) k y i) = _
      exact Finset.sum_congr rfl fun i _ => by rw [transpose_mul_eBlock_apply]]
  exact contOn_sum Finset.univ fun i _ =>
    (continuousOn_mat_entry (continuousOn_matrix_inv hΞ hdet) ⟨k, i⟩ a).mul
      ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp_continuousOn
        (continuousOn_convTClusterResponse ι hμ hΞ hdet k y))

private lemma continuousOn_AJA_entry (hΞ : ContinuousOn Ξf K) (hdet : ∀ p ∈ K, (Ξf p).det ≠ 0)
    (k : κ) (a b : Σι) :
    ContinuousOn (fun p => ((Ξf p)⁻¹ᵀ * JBlock (ι := ι) k * (Ξf p)⁻¹) a b) K := by
  have hinv := continuousOn_matrix_inv hΞ hdet
  rw [show (fun p => ((Ξf p)⁻¹ᵀ * JBlock (ι := ι) k * (Ξf p)⁻¹) a b) =
      fun p => ∑ i : ι k, (Ξf p)⁻¹ ⟨k, i⟩ a * (Ξf p)⁻¹ ⟨k, i⟩ b from funext fun p => by
    rw [show (Ξf p)⁻¹ᵀ * JBlock (ι := ι) k * (Ξf p)⁻¹ =
      ((Ξf p)⁻¹ᵀ * eBlock (ι := ι) k) * ((eBlock (ι := ι) k)ᵀ * (Ξf p)⁻¹) by
        rw [JBlock_eq_eBlock_mul]; simp only [Matrix.mul_assoc], Matrix.mul_apply]
    exact Finset.sum_congr rfl fun i _ => by
      rw [transpose_mul_eBlock_apply, eBlock_transpose_mul_apply]]
  exact contOn_sum Finset.univ fun i _ =>
    (continuousOn_mat_entry hinv ⟨k, i⟩ a).mul (continuousOn_mat_entry hinv ⟨k, i⟩ b)

/-- Continuity of `p ↦ hessMuMu ι (μf p) (Ξf p) (νf p) y a b` on `K`. -/
theorem continuousOn_hessMuMu (hμ_cont : ContinuousOn μf K) (hΞ_cont : ContinuousOn Ξf K)
    (hν_cont : ContinuousOn νf K) (hΞ_det : ∀ p ∈ K, (Ξf p).det ≠ 0)
    (hν_pos : ∀ p ∈ K, ∀ k, 0 < νf p k) (y : EucΞ) (a b : Σι) :
    ContinuousOn (fun p => hessMuMu ι (μf p) (Ξf p) (νf p) y a b) K := by
  rw [show (fun p => hessMuMu ι (μf p) (Ξf p) (νf p) y a b) = fun p => ∑ k : κ,
      let Xk := convTClusterResponse ι (μf p) (Ξf p) k y; let Wk := convTWeight ι (νf p k) Xk
      let uk := ((Ξf p)⁻¹ᵀ * eBlock (ι := ι) k).toEuclideanLin Xk
      ((2 * Wk ^ 2 / (νf p k + Fintype.card (ι k))) * (uk a * uk b) -
        Wk * ((Ξf p)⁻¹ᵀ * JBlock (ι := ι) k * (Ξf p)⁻¹) a b) from funext fun p => by
    rw [hessMuMu_def]; simp only [Matrix.sum_apply, Matrix.sub_apply, Matrix.smul_apply]
    exact Finset.sum_congr rfl fun k _ => by simp only [smul_eq_mul, eBlock_outer_apply]]
  exact contOn_sum Finset.univ fun k _ =>
    ((continuousOn_weight_sq_div_nu_add ι hμ_cont hΞ_cont hν_cont hΞ_det hν_pos k y).mul
      ((continuousOn_uk_entry ι hμ_cont hΞ_cont hΞ_det k y a).mul
        (continuousOn_uk_entry ι hμ_cont hΞ_cont hΞ_det k y b))).sub
      ((continuousOn_convTWeight_comp ι hμ_cont hΞ_cont hν_cont hΞ_det hν_pos k y).mul
        (continuousOn_AJA_entry ι hΞ_cont hΞ_det k a b))

/-- Continuity of `p ↦ hessMuNu ι (μf p) (Ξf p) (νf p) k y` on `K`. -/
theorem continuousOn_hessMuNu (hμ_cont : ContinuousOn μf K) (hΞ_cont : ContinuousOn Ξf K)
    (hν_cont : ContinuousOn νf K) (hΞ_det : ∀ p ∈ K, (Ξf p).det ≠ 0)
    (hν_pos : ∀ p ∈ K, ∀ k, 0 < νf p k) (k : κ) (y : EucΞ) :
    ContinuousOn (fun p => hessMuNu ι (μf p) (Ξf p) (νf p) k y) K := by
  rw [show (fun p => hessMuNu ι (μf p) (Ξf p) (νf p) k y) = fun p =>
      let Xk := convTClusterResponse ι (μf p) (Ξf p) k y; let Wk := convTWeight ι (νf p k) Xk
      (1 / (νf p k + Fintype.card (ι k)) * (Wk - Wk ^ 2)) •
        WithLp.toLp 2 (fun a : Σι => (((Ξf p)⁻¹ᵀ * eBlock (ι := ι) k).toEuclideanLin Xk) a) from
    funext fun p => by rw [hessMuNu_def]]
  exact (continuousOn_inv_nu_add_mul_w ι hμ_cont hΞ_cont hν_cont hΞ_det hν_pos k y).smul
    ((PiLp.continuous_toLp 2 (fun _ : Σι => ℝ)).comp_continuousOn
      (continuousOn_pi.mpr fun a => continuousOn_uk_entry ι hμ_cont hΞ_cont hΞ_det k y a))

/-- Continuity of `p ↦ hessNuNuDiag ι (μf p) (Ξf p) (νf p) k y` on `K`. -/
theorem continuousOn_hessNuNuDiag (hμ_cont : ContinuousOn μf K) (hΞ_cont : ContinuousOn Ξf K)
    (hν_cont : ContinuousOn νf K) (hΞ_det : ∀ p ∈ K, (Ξf p).det ≠ 0)
    (hν_pos : ∀ p ∈ K, ∀ k, 0 < νf p k) (k : κ) (y : EucΞ) :
    ContinuousOn (fun p => hessNuNuDiag ι (μf p) (Ξf p) (νf p) k y) K := by
  rw [show (fun p => hessNuNuDiag ι (μf p) (Ξf p) (νf p) k y) = fun p =>
      let Wk := convTWeight ι (νf p k) (convTClusterResponse ι (μf p) (Ξf p) k y)
      ((1 / 4 : ℝ) * Real.polygamma 1 ((νf p k + Fintype.card (ι k)) / 2) -
        (1 / 4 : ℝ) * Real.polygamma 1 (νf p k / 2) + 1 / (2 * νf p k)) +
        (1 / (2 * (νf p k + Fintype.card (ι k)))) * (Wk ^ 2 - 2 * Wk) from
    funext fun p => hessNuNuDiag_def ι (μf p) (Ξf p) (νf p) k y]
  have hWk := continuousOn_convTWeight_comp ι hμ_cont hΞ_cont hν_cont hΞ_det hν_pos k y
  exact (continuousOn_nuNuDetPart ι hν_cont hν_pos k).add
    ((continuousOn_const.div
      ((continuousOn_const (c := (2 : ℝ))).mul (continuousOn_nu_add_card ι hν_cont k))
      fun p hp => by
        change (2 : ℝ) * (νf p k + Fintype.card (ι k)) ≠ 0
        have := hν_pos p hp k; positivity).mul
      ((hWk.pow 2).sub (continuousOn_const.mul hWk)))

/-- Continuity of `p ↦ hessXiNuMatrix ι (μf p) (Ξf p) (νf p) y u k` on `K`. -/
theorem continuousOn_hessXiNuMatrix (hμ_cont : ContinuousOn μf K) (hΞ_cont : ContinuousOn Ξf K)
    (hν_cont : ContinuousOn νf K) (hΞ_det : ∀ p ∈ K, (Ξf p).det ≠ 0)
    (hν_pos : ∀ p ∈ K, ∀ k, 0 < νf p k) (y : EucΞ) (u : Σι × Σι) (k : κ) :
    ContinuousOn (fun p => hessXiNuMatrix ι (μf p) (Ξf p) (νf p) y u k) K := by
  rcases u with ⟨c, r⟩
  exact ((continuousOn_inv_nu_add_mul_w ι hμ_cont hΞ_cont hν_cont hΞ_det hν_pos k y).mul
    (continuousOn_Mk_entry ι hμ_cont hΞ_cont hΞ_det k y r c)).congr fun p _ =>
      hessXiNuMatrix_entry ι (μf p) (Ξf p) (νf p) y c r k

/-- Continuity of `p ↦ hessMuXiMatrix ι (μf p) (Ξf p) (νf p) y a b` on `K`. -/
theorem continuousOn_hessMuXiMatrix (hμ_cont : ContinuousOn μf K) (hΞ_cont : ContinuousOn Ξf K)
    (hν_cont : ContinuousOn νf K) (hΞ_det : ∀ p ∈ K, (Ξf p).det ≠ 0)
    (hν_pos : ∀ p ∈ K, ∀ k, 0 < νf p k) (y : EucΞ) (a : Unit × Σι) (b : Σι × Σι) :
    ContinuousOn (fun p => hessMuXiMatrix ι (μf p) (Ξf p) (νf p) y a b) K := by
  rcases a with ⟨_, r⟩; rcases b with ⟨q, s⟩
  have hinv := continuousOn_matrix_inv hΞ_cont hΞ_det
  have hX := continuousOn_convTResponse ι hμ_cont hΞ_cont hΞ_det y
  rw [show (fun p => hessMuXiMatrix ι (μf p) (Ξf p) (νf p) y ((), r) (q, s)) = fun p => ∑ k : κ,
      let Xk := convTClusterResponse ι (μf p) (Ξf p) k y; let Wk := convTWeight ι (νf p k) Xk
      let uk := ((Ξf p)⁻¹ᵀ * eBlock (ι := ι) k).toEuclideanLin Xk
      let Mk := ((Ξf p)⁻¹ᵀ * eBlock (ι := ι) k) *
        Matrix.vecMulVec Xk.ofLp (convTResponse ι (μf p) (Ξf p) y).ofLp
      (-Wk * (uk s * (Ξf p)⁻¹ q r) +
        (2 * Wk ^ 2 / (νf p k + Fintype.card (ι k))) * (uk r * Mk s q) -
        Wk * (convTResponse ι (μf p) (Ξf p) y q *
          ((Ξf p)⁻¹ᵀ * JBlock (ι := ι) k * (Ξf p)⁻¹) r s)) from funext fun p => by
    rw [hessMuXiMatrix_def]
    simp only [Matrix.sum_apply, Matrix.sub_apply, Matrix.add_apply, neg_smul, Matrix.neg_mul,
      Matrix.smul_mul, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_kroneckerComm,
      Matrix.submatrix_apply, id_eq, Equiv.prodComm_apply, Prod.swap_prod_mk,
      Matrix.kroneckerMap_apply, Matrix.mul_assoc (Matrix.replicateRow _ _),
      replicateRow_eBlock_apply, Matrix.transpose_apply, Matrix.vecMulVec_apply, Matrix.vec,
      Matrix.replicateCol_apply, Matrix.replicateRow_apply]
    exact Finset.sum_congr rfl fun k _ => by ring]
  refine contOn_sum Finset.univ fun k _ => ?_
  have hWk := continuousOn_convTWeight_comp ι hμ_cont hΞ_cont hν_cont hΞ_det hν_pos k y
  exact ((hWk.neg.mul ((continuousOn_uk_entry ι hμ_cont hΞ_cont hΞ_det k y s).mul
      (continuousOn_mat_entry hinv q r))).add
    ((continuousOn_weight_sq_div_nu_add ι hμ_cont hΞ_cont hν_cont hΞ_det hν_pos k y).mul
      ((continuousOn_uk_entry ι hμ_cont hΞ_cont hΞ_det k y r).mul
        (continuousOn_Mk_entry ι hμ_cont hΞ_cont hΞ_det k y s q)))).sub
    (hWk.mul (((EuclideanSpace.proj (𝕜 := ℝ) q).continuous.comp_continuousOn hX).mul
      (continuousOn_AJA_entry ι hΞ_cont hΞ_det k r s)))

/-- Continuity of `p ↦ hessXiXiMatrix ι (μf p) (Ξf p) (νf p) y a b` on `K`. -/
theorem continuousOn_hessXiXiMatrix (hμ_cont : ContinuousOn μf K) (hΞ_cont : ContinuousOn Ξf K)
    (hν_cont : ContinuousOn νf K) (hΞ_det : ∀ p ∈ K, (Ξf p).det ≠ 0)
    (hν_pos : ∀ p ∈ K, ∀ k, 0 < νf p k) (y : EucΞ) (a b : Σι × Σι) :
    ContinuousOn (fun p => hessXiXiMatrix ι (μf p) (Ξf p) (νf p) y a b) K := by
  rcases a with ⟨a₁, a₂⟩; rcases b with ⟨b₁, b₂⟩
  have hinv := continuousOn_matrix_inv hΞ_cont hΞ_det
  have hX := continuousOn_convTResponse ι hμ_cont hΞ_cont hΞ_det y
  rw [show (fun p => hessXiXiMatrix ι (μf p) (Ξf p) (νf p) y (a₁, a₂) (b₁, b₂)) = fun p =>
      (Ξf p)⁻¹ a₁ b₂ * (Ξf p)⁻¹ b₁ a₂ + ∑ k : κ,
        let Xk := convTClusterResponse ι (μf p) (Ξf p) k y; let Wk := convTWeight ι (νf p k) Xk
        let Mk := ((Ξf p)⁻¹ᵀ * eBlock (ι := ι) k) *
          Matrix.vecMulVec Xk.ofLp (convTResponse ι (μf p) (Ξf p) y).ofLp
        ((2 * Wk ^ 2 / (νf p k + Fintype.card (ι k))) * (Mk a₂ a₁ * Mk b₂ b₁) -
          Wk * (Mk b₂ a₁ * (Ξf p)⁻¹ b₁ a₂ +
            (convTResponse ι (μf p) (Ξf p) y a₁ * convTResponse ι (μf p) (Ξf p) y b₁) *
              ((Ξf p)⁻¹ᵀ * JBlock (ι := ι) k * (Ξf p)⁻¹) a₂ b₂ +
            (Ξf p)⁻¹ a₁ b₂ * Mk a₂ b₁)) from funext fun p => by
    rw [hessXiXiMatrix_def]
    simp only [Matrix.add_apply, Matrix.sum_apply, Matrix.sub_apply, Matrix.smul_apply,
      smul_eq_mul, Matrix.mul_kroneckerComm, Matrix.submatrix_apply, id_eq, Equiv.prodComm_apply,
      Prod.swap_prod_mk, Matrix.kroneckerMap_apply, Matrix.transpose_apply, Matrix.vecMulVec_apply,
      Matrix.vec]]
  refine ((continuousOn_mat_entry hinv a₁ b₂).mul (continuousOn_mat_entry hinv b₁ a₂)).add
    (contOn_sum Finset.univ fun k _ => ?_)
  have hWk := continuousOn_convTWeight_comp ι hμ_cont hΞ_cont hν_cont hΞ_det hν_pos k y
  have h1 := (continuousOn_weight_sq_div_nu_add ι hμ_cont hΞ_cont hν_cont hΞ_det hν_pos k y).mul
    ((continuousOn_Mk_entry ι hμ_cont hΞ_cont hΞ_det k y a₂ a₁).mul
      (continuousOn_Mk_entry ι hμ_cont hΞ_cont hΞ_det k y b₂ b₁))
  have h2 := hWk.mul ((((continuousOn_Mk_entry ι hμ_cont hΞ_cont hΞ_det k y b₂ a₁).mul
      (continuousOn_mat_entry hinv b₁ a₂)).add
    ((((EuclideanSpace.proj (𝕜 := ℝ) a₁).continuous.comp_continuousOn hX).mul
      ((EuclideanSpace.proj (𝕜 := ℝ) b₁).continuous.comp_continuousOn hX)).mul
      (continuousOn_AJA_entry ι hΞ_cont hΞ_det k a₂ b₂))).add
    ((continuousOn_mat_entry hinv a₁ b₂).mul
      (continuousOn_Mk_entry ι hμ_cont hΞ_cont hΞ_det k y a₂ b₁)))
  exact h1.sub h2

end ConvTAnalysis

end Papers.arxiv_2404_00864
