module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yichen Zhou, Yanglei Song, Serdar Yüksel,
   "Robustness to Model Approximation, Model Learning From Data, and Sample Complexity in
   Wasserstein Regular MDPs", arXiv:2410.14116 (v6), https://arxiv.org/abs/2410.14116v6. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_2410_14116.Defs
public import Papers.arxiv_2410_14116.DisturbanceKernels
public import TauCeti.Probability.Process.EmpiricalMeasure

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric
import Mathlib.Topology.MetricSpace.Polish
import Papers.arxiv_2410_14116.EmpiricalProcess
import Papers.arxiv_2410_14116.ModelRobustness
import Papers.arxiv_2410_14116.VanishingDiscount

/-!
# Sample Complexity for Empirical Disturbance and Joint Dynamics–Noise Learning

Formalization of the discounted-cost parametric sample-complexity rate for empirical disturbance
learning on compact Euclidean state-action spaces, the joint drift-and-noise learning bound for
projected additive dynamics, and the parametric linear and finite-action nonparametric examples
from Sections 4.2.2 and 4.3 of `arXiv:2410.14116v6`.

## Main declarations

- `Papers.arxiv_2410_14116.continuous_of_dist_le_mul_add`,
  `Papers.arxiv_2410_14116.measurable_of_dist_le_mul_add`: continuity and Borel measurability
  of jointly $\ell_1$-Lipschitz maps on product pseudometric spaces.
- `Papers.arxiv_2410_14116.thrm_empirical_noise_parametric_rate`: $O(n^{-1/2})$ discounted-cost
  robustness bound under empirical disturbance learning (Theorem 4.4).
- `Papers.arxiv_2410_14116.thrm_model_noise_both_learned`: joint drift-and-noise learning
  bound for Euclidean convex-projected additive dynamics (Theorem 4.5).
- `Papers.arxiv_2410_14116.linearDrift`, `Papers.arxiv_2410_14116.linearDrift_def`,
  `Papers.arxiv_2410_14116.linearDrift_apply`,
  `Papers.arxiv_2410_14116.lipschitzWith_linearDrift_x`,
  `Papers.arxiv_2410_14116.dist_linearDrift_xu_le`,
  `Papers.arxiv_2410_14116.continuous_linearDrift`,
  `Papers.arxiv_2410_14116.supNorm_linearDrift_sub_le`,
  `Papers.arxiv_2410_14116.example_linear_drift_supNorm_le`,
  `Papers.arxiv_2410_14116.example_linear_drift_rate`: linear drift dynamics and parametric
  $O(n^{-1/2})$ joint learning rate (Example 4.1).
- `Papers.arxiv_2410_14116.integral_supNorm_le_sum_of_finite_actions`,
  `Papers.arxiv_2410_14116.rpow_neg_half_le_two_mul_log_div_rpow`,
  `Papers.arxiv_2410_14116.rpow_neg_half_le_log_div_rpow_of_three_le`,
  `Papers.arxiv_2410_14116.example_finite_action_nonparametric_rate`: finite-action sup-norm
  decomposition and $(\log n / n)^{s/(1 + 2s)}$ nonparametric joint learning rate (Example 4.2).

## Source correspondence

Corresponds to `ZSYModelApproximation.tex` (`arXiv:2410.14116v6`),
under standard Lean axioms:
- Section 4.2.2 (`\label{cor:mu_n_result}`, L1885–1927): `thrm_empirical_noise_parametric_rate`.
- Section 4.3 (`\label{cor:model_noise_both_learned}`, L2043–2121):
  `thrm_model_noise_both_learned`.
- Section 4.3, Example 4.1 (L2124–2129): `linearDrift`, `supNorm_linearDrift_sub_le`,
  `example_linear_drift_supNorm_le`, `example_linear_drift_rate`.
- Section 4.3, Example 4.2 (L2131–2136): `integral_supNorm_le_sum_of_finite_actions`,
  `rpow_neg_half_le_two_mul_log_div_rpow`, `example_finite_action_nonparametric_rate`.

## Formalization Notes

None.
-/

public section
noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal InnerProductSpace NNReal Topology

namespace Papers.arxiv_2410_14116

/-! ### 1. Jointly Lipschitz Continuity and Empirical Discrepancy Bound -/

section Helpers

/-- Any map `g : X × U → Y` satisfying `dist (g (x, u)) (g (y, u')) ≤ L * (dist x y + dist u u')`
is continuous on the product pseudometric space `X × U`. -/
theorem continuous_of_dist_le_mul_add {X U Y : Type*}
    [PseudoMetricSpace X] [PseudoMetricSpace U] [PseudoMetricSpace Y] {g : X × U → Y} {L : ℝ≥0}
    (hg : ∀ (x y : X) (u u' : U),
      dist (g (x, u)) (g (y, u')) ≤ (L : ℝ) * (dist x y + dist u u')) : Continuous g := by
  have hlip : LipschitzWith (2 * L) g := LipschitzWith.of_dist_le_mul fun p q ↦ by
    calc dist (g p) (g q)
        ≤ (L : ℝ) * (dist p.1 q.1 + dist p.2 q.2) := hg p.1 q.1 p.2 q.2
      _ ≤ (L : ℝ) * (dist p q + dist p q) :=
          mul_le_mul_of_nonneg_left (add_le_add (le_max_left _ _) (le_max_right _ _)) L.coe_nonneg
      _ = ((2 * L : ℝ≥0) : ℝ) * dist p q := by push_cast; ring
  exact hlip.continuous

/-- Any map `g : X × U → Y` satisfying a joint $\ell_1$-Lipschitz inequality is Borel measurable. -/
theorem measurable_of_dist_le_mul_add {X U Y : Type*}
    [PseudoMetricSpace X] [PseudoMetricSpace U] [PseudoMetricSpace Y]
    [MeasurableSpace X] [MeasurableSpace U] [OpensMeasurableSpace (X × U)]
    [MeasurableSpace Y] [BorelSpace Y] {g : X × U → Y} {L : ℝ≥0}
    (hg : ∀ (x y : X) (u u' : U),
      dist (g (x, u)) (g (y, u')) ≤ (L : ℝ) * (dist x y + dist u u')) : Measurable g :=
  (continuous_of_dist_le_mul_add hg).measurable

private lemma bdd_of_continuous_compact {α : Type*} [TopologicalSpace α] [CompactSpace α]
    {g : α → ℝ} (hg : Continuous g) : ∃ M : ℝ, ∀ a : α, |g a| ≤ M := by
  obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn hg.continuousOn
  exact ⟨M, fun a ↦ by simpa only [Real.norm_eq_abs] using hM a (Set.mem_univ a)⟩

private lemma four_le_two_mul_empiricalProcConst {K L : ℝ} (hK : 1 ≤ K) (hL : 1 ≤ L) :
    4 ≤ 2 * empiricalProcConst K L := by
  rw [empiricalProcConst_def]
  have hsqL : 1 ≤ Real.sqrt L := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hL
  have hsq4 : 0 ≤ Real.sqrt (Real.log 4) := Real.sqrt_nonneg _
  nlinarith

private lemma optDiscountedValue_congr_kernel {X U : Type*} [MeasurableSpace X] [MeasurableSpace U]
    {c : X × U → ℝ} {T₁ T₂ : Kernel (X × U) X} [IsMarkovKernel T₁] [IsMarkovKernel T₂]
    (h : T₁ = T₂) (β : ℝ) : optDiscountedValue c T₁ β = optDiscountedValue c T₂ β := by
  subst h; rfl

private lemma lemma_empirical_proc_nonneg
    {X U W Ω : Type*} [PseudoMetricSpace X] [PseudoMetricSpace U] [Nonempty X] [Nonempty U]
    [MeasurableSpace W] {μ : Measure W} [IsProbabilityMeasure μ] [MeasurableSpace Ω] {P : Measure Ω}
    {Wseq : ℕ → Ω → W} (hW_meas : ∀ i, Measurable (Wseq i)) (hIndep : iIndepFun Wseq P)
    (hDist : ∀ i, P.map (Wseq i) = μ) {B M K L : ℝ} (hB : 0 ≤ B) (hM : 0 ≤ M)
    (hcov : HasPolyCovering X U K L) {g : X × U → W → ℝ} (hg_meas : ∀ p, Measurable (g p))
    (hg_bdd : ∀ p w, |g p w| ≤ B)
    (hg_lip : ∀ᵐ w ∂μ, ∀ p q : X × U, |g p w - g q w| ≤ M * (dist p.1 q.1 + dist p.2 q.2))
    {n : ℕ} (hn : 1 ≤ n) :
    Integrable (fun ω ↦ sSup (Set.range fun p : X × U ↦
      |((n + 1 : ℝ)⁻¹ * ∑ i ∈ Finset.range (n + 1), g p (Wseq i ω)) - ∫ w, g p w ∂μ|)) P ∧
    ∫ ω, sSup (Set.range fun p : X × U ↦
        |((n + 1 : ℝ)⁻¹ * ∑ i ∈ Finset.range (n + 1), g p (Wseq i ω)) - ∫ w, g p w ∂μ|) ∂P ≤
      empiricalProcConst K L * (B + M) * (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
  have hC_pos : 0 < empiricalProcConst K L :=
    empiricalProcConst_pos (hasPolyCovering_iff.mp hcov).1 (hasPolyCovering_iff.mp hcov).2.1
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  rcases hB.eq_or_lt with rfl | hB_pos
  · have hg0 : ∀ p w, g p w = 0 := fun p w ↦ abs_nonpos_iff.mp (hg_bdd p w)
    have hfun0 : (fun ω ↦ sSup (Set.range fun p : X × U ↦
        |((n + 1 : ℝ)⁻¹ * ∑ i ∈ Finset.range (n + 1), g p (Wseq i ω)) - ∫ w, g p w ∂μ|)) =
        fun _ ↦ (0 : ℝ) := by
      ext ω; simp only [hg0, Finset.sum_const_zero, mul_zero, integral_zero, sub_self, abs_zero]
      exact le_antisymm (Real.sSup_le (forall_mem_range.2 fun _ ↦ le_rfl) le_rfl)
        (Real.sSup_nonneg fun _ ⟨_, hr⟩ ↦ hr ▸ le_rfl)
    rw [hfun0, integral_zero]
    exact ⟨integrable_zero _ _ _,
      mul_nonneg (mul_nonneg hC_pos.le (by linarith)) (Real.rpow_nonneg hn_pos.le _)⟩
  · rcases hM.eq_or_lt with rfl | hM_pos
    · have hlip_pos : ∀ δ : ℝ, 0 < δ → ∀ᵐ w ∂μ, ∀ p q : X × U,
          |g p w - g q w| ≤ δ * (dist p.1 q.1 + dist p.2 q.2) := fun δ hδ ↦
        hg_lip.mono fun w hw p q ↦ (hw p q).trans (by
          rw [zero_mul]; exact mul_nonneg hδ.le (add_nonneg dist_nonneg dist_nonneg))
      refine ⟨(lemma_empirical_proc hW_meas hIndep hDist hB_pos zero_lt_one hcov hg_meas hg_bdd
        (hlip_pos 1 zero_lt_one) hn).1, le_of_forall_pos_le_add fun ε hε ↦ ?_⟩
      set C₀ : ℝ := empiricalProcConst K L * (n : ℝ) ^ (-(1 / 2 : ℝ))
      have hC₀_pos : 0 < C₀ := mul_pos hC_pos (Real.rpow_pos_of_pos hn_pos _)
      set δ : ℝ := ε / C₀
      have hbd := (lemma_empirical_proc hW_meas hIndep hDist hB_pos (div_pos hε hC₀_pos) hcov
        hg_meas hg_bdd (hlip_pos δ (div_pos hε hC₀_pos)) hn).2
      have hmul : C₀ * δ = ε := mul_div_cancel₀ ε hC₀_pos.ne'
      simp only [C₀] at hmul
      exact hbd.trans_eq (by
        simp only [add_zero]
        linarith [show empiricalProcConst K L * (B + δ) * (n : ℝ) ^ (-(1 / 2 : ℝ)) =
          empiricalProcConst K L * B * (n : ℝ) ^ (-(1 / 2 : ℝ)) +
            empiricalProcConst K L * (n : ℝ) ^ (-(1 / 2 : ℝ)) * δ by ring])
    · exact lemma_empirical_proc hW_meas hIndep hDist hB_pos hM_pos hcov hg_meas hg_bdd hg_lip hn

/-- Core empirical-process discrepancy bound (`\eqref{aux:driving_noise_step}` in Section 4.2.2),
shared by Theorems 4.4 and 4.5. -/
private lemma empirical_noise_discrepancy_le
    {d1 d2 : ℕ} {S1 : Set (EuclideanSpace ℝ (Fin d1))} {S2 : Set (EuclideanSpace ℝ (Fin d2))}
    (hS1 : IsCompact S1) (hS1ne : S1.Nonempty) (hS2 : IsCompact S2) (hS2ne : S2.Nonempty)
    {W Ω : Type*} [MeasurableSpace W] [MeasurableSpace Ω] {μ : Measure W} [IsProbabilityMeasure μ]
    {P : Measure Ω} {Wseq : ℕ → Ω → W} (hW_meas : ∀ i, Measurable (Wseq i))
    (hW_indep : iIndepFun Wseq P) (hW_law : ∀ i, P.map (Wseq i) = μ)
    {f : S1 × S2 × W → S1} (hf_meas : Measurable f) {Lfx Lfxu : ℝ≥0}
    (hf_lip_x : ∀ (u : S2) (w : W), LipschitzWith Lfx (fun x : S1 ↦ f (x, u, w)))
    (hf_lip_xu : ∀ (w : W) (x y : S1) (u u' : S2),
      dist (f (x, u, w)) (f (y, u', w)) ≤ (Lfxu : ℝ) * (dist x y + dist u u'))
    {c : S1 × S2 → ℝ} (hc_nonneg : ∀ p, 0 ≤ c p) (hc_cont : Continuous c) {Lc : ℝ≥0}
    (hc_lip_x : ∀ u : S2, LipschitzWith Lc (fun x : S1 ↦ c (x, u)))
    {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hcontr : β * (Lfx : ℝ) < 1) {n : ℕ} (hn : 1 ≤ n) :
    Integrable (fun ω ↦ kernelFunDist (optDiscountedValue c (disturbanceKernel f hf_meas μ) β)
      (disturbanceKernel f hf_meas μ) (disturbanceKernel f hf_meas
        (TauCeti.Probability.empiricalMeasure (fun i ↦ Wseq i ω) n : Measure W))) P ∧
    ∫ ω, kernelFunDist (optDiscountedValue c (disturbanceKernel f hf_meas μ) β)
      (disturbanceKernel f hf_meas μ) (disturbanceKernel f hf_meas
        (TauCeti.Probability.empiricalMeasure (fun i ↦ Wseq i ω) n : Measure W)) ∂P ≤
      empiricalProcConst (euclideanPolyCoverK (Metric.diam S1) (Metric.diam S2))
        (euclideanPolyCoverL d1 d2) *
        (supNorm c / (1 - β) + ((Lfxu : ℝ) * (Lc : ℝ)) / (1 - β * (Lfx : ℝ))) *
        (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
  have : CompactSpace S1 := isCompact_iff_compactSpace.mp hS1
  have : CompactSpace S2 := isCompact_iff_compactSpace.mp hS2
  have : Nonempty S1 := hS1ne.to_subtype
  have : Nonempty S2 := hS2ne.to_subtype
  have : PolishSpace S2 := hS2.isClosed.polishSpace
  have hc_bdd := bdd_of_continuous_compact hc_cont
  let Tμ : Kernel (S1 × S2) S1 := disturbanceKernel f hf_meas μ
  let J : S1 → ℝ := optDiscountedValue c Tμ β
  have hW : WassersteinRegular c Tμ β Lc Lfx :=
    wassersteinRegular_disturbanceKernel hc_nonneg hc_bdd hc_cont hc_lip_x hβ0 hβ1 hcontr
      hf_meas (fun w ↦ continuous_of_dist_le_mul_add (hf_lip_xu w)) hf_lip_x μ
  have hJ_lip := lipschitzWith_optDiscountedValue hW
  have hJ_meas : Measurable J := hJ_lip.continuous.measurable
  have h1βL_pos : 0 < 1 - β * (Lfx : ℝ) := sub_pos.mpr hcontr
  set Bβ : ℝ := supNorm c / (1 - β)
  set Mβ : ℝ := ((Lfxu : ℝ) * (Lc : ℝ)) / (1 - β * (Lfx : ℝ))
  let g : S1 × S2 → W → ℝ := fun p w ↦ J (f (p.1, p.2, w))
  have hg_meas : ∀ p : S1 × S2, Measurable (g p) := fun p ↦
    hJ_meas.comp (hf_meas.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id)))
  have hg_bdd : ∀ (p : S1 × S2) (w : W), |g p w| ≤ Bβ := fun p w ↦ by
    rw [abs_of_nonneg (optDiscountedValue_nonneg Tμ hβ0.le _ hc_nonneg)]
    exact optDiscountedValue_le_div Tμ hβ0.le hβ1 _ hc_nonneg
      fun q ↦ (le_abs_self (c q)).trans (abs_le_supNorm_of_bdd hc_bdd q)
  have hg_lip : ∀ᵐ w ∂μ, ∀ p q : S1 × S2,
      |g p w - g q w| ≤ Mβ * (dist p.1 q.1 + dist p.2 q.2) :=
    Eventually.of_forall fun w p q ↦ by
      calc |J (f (p.1, p.2, w)) - J (f (q.1, q.2, w))|
          = dist (J (f (p.1, p.2, w))) (J (f (q.1, q.2, w))) := (Real.dist_eq _ _).symm
        _ ≤ ((Lc : ℝ) / (1 - β * (Lfx : ℝ))) * dist (f (p.1, p.2, w)) (f (q.1, q.2, w)) :=
            hJ_lip.dist_le_mul _ _
        _ ≤ ((Lc : ℝ) / (1 - β * (Lfx : ℝ))) * ((Lfxu : ℝ) * (dist p.1 q.1 + dist p.2 q.2)) :=
            mul_le_mul_of_nonneg_left (hf_lip_xu w p.1 q.1 p.2 q.2)
              (div_nonneg Lc.coe_nonneg h1βL_pos.le)
        _ = Mβ * (dist p.1 q.1 + dist p.2 q.2) := by simp only [Mβ]; ring
  have hEq : (fun ω ↦ kernelFunDist J Tμ (disturbanceKernel f hf_meas
        (TauCeti.Probability.empiricalMeasure (fun i ↦ Wseq i ω) n : Measure W))) =
      fun ω ↦ sSup (Set.range fun p : S1 × S2 ↦
        |((n + 1 : ℝ)⁻¹ * ∑ i ∈ Finset.range (n + 1), g p (Wseq i ω)) - ∫ w, g p w ∂μ|) :=
    funext fun ω ↦
      kernelFunDist_disturbanceKernel_empiricalMeasure f hf_meas μ (fun i ↦ Wseq i ω) n hJ_meas
  rw [hEq]
  exact lemma_empirical_proc_nonneg hW_meas hW_indep hW_law
    (div_nonneg (supNorm_nonneg c) (sub_pos.mpr hβ1).le)
    (div_nonneg (mul_nonneg Lfxu.coe_nonneg Lc.coe_nonneg) h1βL_pos.le)
    (hasPolyCovering_of_compact_euclidean hS1 hS1ne hS2 hS2ne) hg_meas hg_bdd hg_lip hn

end Helpers

/-! ### 2. Parametric Rate for Empirical Disturbance Learning (Theorem 4.4) -/

section EmpiricalNoiseParametricRate

/-- **Theorem 4.4**: for compact nonempty Euclidean state and action
spaces $S_1 \subseteq \mathbb{R}^{d_1}$ and $S_2 \subseteq \mathbb{R}^{d_2}$, there exists a
positive constant $C$ depending only on $d_1, d_2, \mathrm{diam}(S_1), \mathrm{diam}(S_2)$ such
that for every i.i.d. disturbance sequence $(W_i)_{i \ge 0}$ with law $\mu$, jointly Lipschitz
dynamics $f$, continuous $L_c$-Lipschitz nonnegative cost $c$, discount factor $\beta \in (0, 1)$
with $\beta L_{f,x} < 1$, and sample size $n \ge 1$, the expected discounted robustness loss of
any optimal empirical-model stationary policy is integrable and decays at rate $O(n^{-1/2})$. -/
theorem thrm_empirical_noise_parametric_rate.{u, v}
    {d1 d2 : ℕ} {S1 : Set (EuclideanSpace ℝ (Fin d1))} {S2 : Set (EuclideanSpace ℝ (Fin d2))}
    (hS1 : IsCompact S1) (hS1ne : S1.Nonempty) (hS2 : IsCompact S2) (hS2ne : S2.Nonempty) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {W : Type u} {Ω : Type v} [MeasurableSpace W] [MeasurableSpace Ω]
        {μ : Measure W} [IsProbabilityMeasure μ] {P : Measure Ω} [IsProbabilityMeasure P]
        {Wseq : ℕ → Ω → W},
        (∀ i, Measurable (Wseq i)) → iIndepFun Wseq P → (∀ i, P.map (Wseq i) = μ) →
        ∀ {f : S1 × S2 × W → S1} (hf_meas : Measurable f) {Lfx Lfxu : ℝ≥0},
          (∀ (u : S2) (w : W), LipschitzWith Lfx (fun x : S1 ↦ f (x, u, w))) →
          (∀ (w : W) (x y : S1) (u u' : S2),
            dist (f (x, u, w)) (f (y, u', w)) ≤ (Lfxu : ℝ) * (dist x y + dist u u')) →
          ∀ {c : S1 × S2 → ℝ}, (∀ p, 0 ≤ c p) → Continuous c → ∀ {Lc : ℝ≥0},
            (∀ u : S2, LipschitzWith Lc (fun x : S1 ↦ c (x, u))) →
            ∀ {β : ℝ}, 0 < β → β < 1 → β * (Lfx : ℝ) < 1 → ∀ {n : ℕ}, 1 ≤ n →
              ∀ {γn : Ω → S1 → S2} (hγ_meas : ∀ ω, Measurable (γn ω)),
                (∀ᵐ ω ∂P, ∀ x : S1,
                  discountedValue c (disturbanceKernel f hf_meas
                    (TauCeti.Probability.empiricalMeasure (fun i ↦ Wseq i ω) n : Measure W))
                    β (stationaryPolicy (γn ω) (hγ_meas ω)) x =
                  optDiscountedValue c (disturbanceKernel f hf_meas
                    (TauCeti.Probability.empiricalMeasure (fun i ↦ Wseq i ω) n : Measure W))
                    β x) →
                AEStronglyMeasurable (fun ω ↦ supNorm (fun x : S1 ↦
                  discountedValue c (disturbanceKernel f hf_meas μ) β
                    (stationaryPolicy (γn ω) (hγ_meas ω)) x -
                  optDiscountedValue c (disturbanceKernel f hf_meas μ) β x)) P →
                Integrable (fun ω ↦ supNorm (fun x : S1 ↦
                  discountedValue c (disturbanceKernel f hf_meas μ) β
                    (stationaryPolicy (γn ω) (hγ_meas ω)) x -
                  optDiscountedValue c (disturbanceKernel f hf_meas μ) β x)) P ∧
                ∫ ω, supNorm (fun x : S1 ↦
                  discountedValue c (disturbanceKernel f hf_meas μ) β
                    (stationaryPolicy (γn ω) (hγ_meas ω)) x -
                  optDiscountedValue c (disturbanceKernel f hf_meas μ) β x) ∂P ≤
                  C * (β / (1 - β) ^ 2) *
                    (supNorm c / (1 - β) + ((Lfxu : ℝ) * (Lc : ℝ)) / (1 - β * (Lfx : ℝ))) *
                    (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
  set K_emp : ℝ := empiricalProcConst
    (euclideanPolyCoverK (Metric.diam S1) (Metric.diam S2)) (euclideanPolyCoverL d1 d2)
  refine ⟨2 * K_emp, mul_pos two_pos (empiricalProcConst_pos
    (one_le_euclideanPolyCoverK _ _) (one_le_euclideanPolyCoverL _ _)), ?_⟩
  intro W Ω _ _ μ _ P _ Wseq hW_meas hW_indep hW_law f hf_meas Lfx Lfxu hf_lip_x hf_lip_xu
    c hc_nonneg hc_cont Lc hc_lip_x β hβ0 hβ1 hcontr n hn γn hγ_meas hγ_opt hloss_meas
  have : CompactSpace S1 := isCompact_iff_compactSpace.mp hS1
  have : CompactSpace S2 := isCompact_iff_compactSpace.mp hS2
  have : Nonempty S2 := hS2ne.to_subtype
  have : PolishSpace S2 := hS2.isClosed.polishSpace
  have hc_bdd := bdd_of_continuous_compact hc_cont
  have hf_cont : ∀ w : W, Continuous (fun p : S1 × S2 ↦ f (p.1, p.2, w)) :=
    fun w ↦ continuous_of_dist_le_mul_add (hf_lip_xu w)
  let Tμ : Kernel (S1 × S2) S1 := disturbanceKernel f hf_meas μ
  let μn : Ω → Measure W :=
    fun ω ↦ (TauCeti.Probability.empiricalMeasure (fun i ↦ Wseq i ω) n : Measure W)
  let loss : Ω → ℝ := fun ω ↦ supNorm (fun x : S1 ↦
    discountedValue c Tμ β (stationaryPolicy (γn ω) (hγ_meas ω)) x - optDiscountedValue c Tμ β x)
  let Δ₁ : Ω → ℝ :=
    fun ω ↦ kernelFunDist (optDiscountedValue c Tμ β) Tμ (disturbanceKernel f hf_meas (μn ω))
  obtain ⟨hΔ_int, hΔ_le⟩ := empirical_noise_discrepancy_le hS1 hS1ne hS2 hS2ne hW_meas hW_indep
    hW_law hf_meas hf_lip_x hf_lip_xu hc_nonneg hc_cont hc_lip_x hβ0 hβ1 hcontr hn
  have hreg₁ : BasicRegularity c Tμ :=
    basicRegularity_disturbanceKernel hc_nonneg hc_bdd hc_cont hf_meas hf_cont μ
  have hpt : ∀ᵐ ω ∂P, loss ω ≤ (2 * β / (1 - β) ^ 2) * Δ₁ ω := by
    filter_upwards [hγ_opt] with ω hopt
    have hreg₂ := basicRegularity_disturbanceKernel hc_nonneg hc_bdd hc_cont hf_meas hf_cont (μn ω)
    have hrob := (thrm_discounted_robust hreg₁ hreg₂ hβ0.le hβ1 (hγ_meas ω) hopt).1
    have hsub0 : supNorm (fun p : S1 × S2 ↦ c p - c p) = 0 := by simp only [sub_self, supNorm_zero]
    rwa [hsub0, mul_zero, zero_add] at hrob
  have hloss_int : Integrable loss P :=
    (hΔ_int.const_mul (2 * β / (1 - β) ^ 2)).mono' hloss_meas
      (hpt.mono fun ω hω ↦ (Real.norm_of_nonneg (supNorm_nonneg _)).trans_le hω)
  refine ⟨hloss_int, ?_⟩
  calc ∫ ω, loss ω ∂P
      ≤ ∫ ω, (2 * β / (1 - β) ^ 2) * Δ₁ ω ∂P := integral_mono_ae hloss_int (hΔ_int.const_mul _) hpt
    _ = (2 * β / (1 - β) ^ 2) * ∫ ω, Δ₁ ω ∂P := integral_const_mul _ _
    _ ≤ (2 * β / (1 - β) ^ 2) * (K_emp *
          (supNorm c / (1 - β) + ((Lfxu : ℝ) * (Lc : ℝ)) / (1 - β * (Lfx : ℝ))) *
          (n : ℝ) ^ (-(1 / 2 : ℝ))) := mul_le_mul_of_nonneg_left hΔ_le (by positivity)
    _ = (2 * K_emp) * (β / (1 - β) ^ 2) *
          (supNorm c / (1 - β) + ((Lfxu : ℝ) * (Lc : ℝ)) / (1 - β * (Lfx : ℝ))) *
          (n : ℝ) ^ (-(1 / 2 : ℝ)) := by ring

end EmpiricalNoiseParametricRate

/-! ### 3. Joint Learning of Dynamics and Noise (Theorem 4.5) -/

section JointDynamicsNoiseLearning

private lemma model_noise_both_learned_aux
    {d1 d2 : ℕ} {S1 : Set (EuclideanSpace ℝ (Fin d1))} {S2 : Set (EuclideanSpace ℝ (Fin d2))}
    (hS1 : IsCompact S1) (hS1conv : Convex ℝ S1) (hS1ne : S1.Nonempty)
    (hS2 : IsCompact S2) (hS2ne : S2.Nonempty)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {μ : Measure (EuclideanSpace ℝ (Fin d1))} [IsProbabilityMeasure μ]
    {Wtilde : ℕ → Ω → EuclideanSpace ℝ (Fin d1)}
    (hW_meas : ∀ i, Measurable (Wtilde i)) (hW_indep : iIndepFun Wtilde P)
    (hW_law : ∀ i, P.map (Wtilde i) = μ) (Xtilde : ℕ → Ω → S1) (Utilde : ℕ → Ω → S2)
    {r : S1 × S2 → EuclideanSpace ℝ (Fin d1)} (hr_meas : Measurable r) {Lrx Lrxu : ℝ≥0}
    (hr_lip_x : ∀ u : S2, LipschitzWith Lrx (fun x : S1 ↦ r (x, u)))
    (hr_lip_xu : ∀ (x y : S1) (u u' : S2),
      dist (r (x, u)) (r (y, u')) ≤ (Lrxu : ℝ) * (dist x y + dist u u'))
    {rHat : Ω → S1 × S2 → EuclideanSpace ℝ (Fin d1)} (hrHat_cont : ∀ᵐ ω ∂P, Continuous (rHat ω))
    (herr_int : Integrable (fun ω ↦ supNorm (fun p : S1 × S2 ↦ ‖rHat ω p - r p‖)) P)
    {c : S1 × S2 → ℝ} (hc_nonneg : ∀ p, 0 ≤ c p) (hc_cont : Continuous c) {Lc : ℝ≥0}
    (hc_lip_x : ∀ u : S2, LipschitzWith Lc (fun x : S1 ↦ c (x, u)))
    {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hcontr : β * (Lrx : ℝ) < 1) {n : ℕ} (hn : 1 ≤ n)
    {γn : Ω → S1 → S2} (hγ_meas : ∀ ω, Measurable (γn ω))
    (hγ_opt : ∀ᵐ ω ∂P, ∀ (hrc : Continuous (rHat ω)) (x : S1),
      discountedValue c (projAdditiveKernel hS1ne hS1.isClosed hS1conv (rHat ω) hrc.measurable
        (TauCeti.Probability.empiricalMeasure (projResidualSample r (rHat ω)
          (fun i ↦ Xtilde i ω) (fun i ↦ Utilde i ω) (fun i ↦ Wtilde i ω)) n :
          Measure (EuclideanSpace ℝ (Fin d1))))
        β (stationaryPolicy (γn ω) (hγ_meas ω)) x =
      optDiscountedValue c (projAdditiveKernel hS1ne hS1.isClosed hS1conv (rHat ω) hrc.measurable
        (TauCeti.Probability.empiricalMeasure (projResidualSample r (rHat ω)
          (fun i ↦ Xtilde i ω) (fun i ↦ Utilde i ω) (fun i ↦ Wtilde i ω)) n :
          Measure (EuclideanSpace ℝ (Fin d1)))) β x)
    (hloss_meas : AEStronglyMeasurable (fun ω ↦ supNorm (fun x : S1 ↦
      discountedValue c (projAdditiveKernel hS1ne hS1.isClosed hS1conv r hr_meas μ)
        β (stationaryPolicy (γn ω) (hγ_meas ω)) x -
      optDiscountedValue c (projAdditiveKernel hS1ne hS1.isClosed hS1conv r hr_meas μ) β x)) P) :
    Integrable (fun ω ↦ supNorm (fun x : S1 ↦
      discountedValue c (projAdditiveKernel hS1ne hS1.isClosed hS1conv r hr_meas μ)
        β (stationaryPolicy (γn ω) (hγ_meas ω)) x -
      optDiscountedValue c (projAdditiveKernel hS1ne hS1.isClosed hS1conv r hr_meas μ) β x)) P ∧
    ∫ ω, supNorm (fun x : S1 ↦
      discountedValue c (projAdditiveKernel hS1ne hS1.isClosed hS1conv r hr_meas μ)
        β (stationaryPolicy (γn ω) (hγ_meas ω)) x -
      optDiscountedValue c (projAdditiveKernel hS1ne hS1.isClosed hS1conv r hr_meas μ) β x) ∂P ≤
      (2 * empiricalProcConst (euclideanPolyCoverK (Metric.diam S1) (Metric.diam S2))
        (euclideanPolyCoverL d1 d2)) * (β / (1 - β) ^ 2) *
        ((supNorm c / (1 - β) + ((Lrxu : ℝ) * (Lc : ℝ)) / (1 - β * (Lrx : ℝ))) *
            (n : ℝ) ^ (-(1 / 2 : ℝ)) +
          ((Lc : ℝ) / (1 - β * (Lrx : ℝ))) *
            ∫ ω, supNorm (fun p : S1 × S2 ↦ ‖rHat ω p - r p‖) ∂P) := by
  have : CompactSpace S1 := isCompact_iff_compactSpace.mp hS1
  have : CompactSpace S2 := isCompact_iff_compactSpace.mp hS2
  have : Nonempty S2 := hS2ne.to_subtype
  have : PolishSpace S2 := hS2.isClosed.polishSpace
  have hc_bdd := bdd_of_continuous_compact hc_cont
  have hr_cont : Continuous r := continuous_of_dist_le_mul_add hr_lip_xu
  let f : S1 × S2 × EuclideanSpace ℝ (Fin d1) → S1 := projAdditiveMap hS1ne hS1.isClosed hS1conv r
  have hf_meas : Measurable f := measurable_projAdditiveMap hS1ne hS1.isClosed hS1conv hr_meas
  let Tμ : Kernel (S1 × S2) S1 := projAdditiveKernel hS1ne hS1.isClosed hS1conv r hr_meas μ
  let μn : Ω → Measure (EuclideanSpace ℝ (Fin d1)) := fun ω ↦
    (TauCeti.Probability.empiricalMeasure (fun i ↦ Wtilde i ω) n :
      Measure (EuclideanSpace ℝ (Fin d1)))
  let J : S1 → ℝ := optDiscountedValue c Tμ β
  let loss : Ω → ℝ := fun ω ↦ supNorm (fun x : S1 ↦
    discountedValue c Tμ β (stationaryPolicy (γn ω) (hγ_meas ω)) x - J x)
  let Δ₁ : Ω → ℝ := fun ω ↦
    kernelFunDist J Tμ (projAdditiveKernel hS1ne hS1.isClosed hS1conv r hr_meas (μn ω))
  let err : Ω → ℝ := fun ω ↦ supNorm (fun p : S1 × S2 ↦ ‖rHat ω p - r p‖)
  have hTμ_eq : Tμ = disturbanceKernel f hf_meas μ :=
    projAdditiveKernel_def hS1ne hS1.isClosed hS1conv r hr_meas μ
  have hW : WassersteinRegular c Tμ β Lc Lrx := by
    rw [hTμ_eq]
    exact wassersteinRegular_disturbanceKernel hc_nonneg hc_bdd hc_cont hc_lip_x hβ0 hβ1 hcontr
      hf_meas (continuous_projAdditiveMap_xu hS1ne hS1.isClosed hS1conv hr_cont)
      (lipschitzWith_projAdditiveMap_x hS1ne hS1.isClosed hS1conv hr_lip_x) μ
  have hJ_lip := lipschitzWith_optDiscountedValue hW
  obtain ⟨hΔ_int, hΔ_le⟩ := empirical_noise_discrepancy_le hS1 hS1ne hS2 hS2ne hW_meas hW_indep
    hW_law hf_meas (lipschitzWith_projAdditiveMap_x hS1ne hS1.isClosed hS1conv hr_lip_x)
    (dist_projAdditiveMap_xu_le hS1ne hS1.isClosed hS1conv hr_lip_xu)
    hc_nonneg hc_cont hc_lip_x hβ0 hβ1 hcontr hn
  have hΔ₁_eq : Δ₁ = fun ω ↦ kernelFunDist (optDiscountedValue c (disturbanceKernel f hf_meas μ) β)
      (disturbanceKernel f hf_meas μ) (disturbanceKernel f hf_meas (μn ω)) := by
    ext ω; dsimp only [Δ₁, J]
    rw [optDiscountedValue_congr_kernel hTμ_eq β, hTμ_eq, projAdditiveKernel_def]
  rw [← hΔ₁_eq] at hΔ_int hΔ_le
  set mβ : ℝ := (Lc : ℝ) / (1 - β * (Lrx : ℝ))
  have hmβ_nn : 0 ≤ mβ := div_nonneg Lc.coe_nonneg (sub_pos.mpr hcontr).le
  have hcoeff_nn : 0 ≤ 2 * β / (1 - β) ^ 2 := by positivity
  have hpt : ∀ᵐ ω ∂P, loss ω ≤ (2 * β / (1 - β) ^ 2) * (Δ₁ ω + 2 * mβ * err ω) := by
    filter_upwards [hrHat_cont, hγ_opt] with ω hrc hopt
    let μtilde : Measure (EuclideanSpace ℝ (Fin d1)) :=
      (TauCeti.Probability.empiricalMeasure (projResidualSample r (rHat ω)
        (fun i ↦ Xtilde i ω) (fun i ↦ Utilde i ω) (fun i ↦ Wtilde i ω)) n :
        Measure (EuclideanSpace ℝ (Fin d1)))
    let That : Kernel (S1 × S2) S1 :=
      projAdditiveKernel hS1ne hS1.isClosed hS1conv (rHat ω) hrc.measurable μtilde
    have hreg₂ : BasicRegularity c That := (basicRegularity_iff c That).mpr
      ⟨hc_nonneg, hc_bdd, hc_cont,
        projAdditiveKernel_weaklyContinuous hS1ne hS1.isClosed hS1conv hrc.measurable hrc μtilde⟩
    have hrob := (thrm_discounted_robust hW.toBasicRegularity hreg₂ hβ0.le hβ1
      (hγ_meas ω) (hopt hrc)).1
    have hsub0 : supNorm (fun p : S1 × S2 ↦ c p - c p) = 0 := by simp only [sub_self, supNorm_zero]
    rw [hsub0, mul_zero, zero_add] at hrob
    exact hrob.trans (mul_le_mul_of_nonneg_left
      (kernelFunDist_projAdditive_le_three_terms_of_isCompact hS1ne hS1 hS1conv hr_cont hrc μ
        (fun i ↦ Xtilde i ω) (fun i ↦ Utilde i ω) (fun i ↦ Wtilde i ω) n hJ_lip) hcoeff_nn)
  have hdom_int : Integrable (fun ω ↦ (2 * β / (1 - β) ^ 2) * (Δ₁ ω + 2 * mβ * err ω)) P :=
    (hΔ_int.add (herr_int.const_mul (2 * mβ))).const_mul (2 * β / (1 - β) ^ 2)
  have hloss_int : Integrable loss P :=
    hdom_int.mono' hloss_meas
      (hpt.mono fun ω hω ↦ (Real.norm_of_nonneg (supNorm_nonneg _)).trans_le hω)
  refine ⟨hloss_int, ?_⟩
  set K_emp : ℝ := empiricalProcConst
    (euclideanPolyCoverK (Metric.diam S1) (Metric.diam S2)) (euclideanPolyCoverL d1 d2)
  have h4_le : 4 ≤ 2 * K_emp := four_le_two_mul_empiricalProcConst
    (one_le_euclideanPolyCoverK _ _) (one_le_euclideanPolyCoverL _ _)
  have herr_int_nn : 0 ≤ ∫ ω, err ω ∂P := integral_nonneg fun _ ↦ supNorm_nonneg _
  set BM : ℝ := supNorm c / (1 - β) + ((Lrxu : ℝ) * (Lc : ℝ)) / (1 - β * (Lrx : ℝ))
  calc ∫ ω, loss ω ∂P
      ≤ ∫ ω, (2 * β / (1 - β) ^ 2) * (Δ₁ ω + 2 * mβ * err ω) ∂P :=
        integral_mono_ae hloss_int hdom_int hpt
    _ = (2 * β / (1 - β) ^ 2) * (∫ ω, Δ₁ ω ∂P + 2 * mβ * ∫ ω, err ω ∂P) := by
        rw [integral_const_mul, integral_add hΔ_int (herr_int.const_mul (2 * mβ)),
          integral_const_mul]
    _ ≤ (2 * β / (1 - β) ^ 2) * (K_emp * BM * (n : ℝ) ^ (-(1 / 2 : ℝ)) + 2 * mβ * ∫ ω, err ω ∂P) :=
        mul_le_mul_of_nonneg_left (add_le_add hΔ_le le_rfl) hcoeff_nn
    _ = (2 * K_emp) * (β / (1 - β) ^ 2) * (BM * (n : ℝ) ^ (-(1 / 2 : ℝ))) +
          4 * ((β / (1 - β) ^ 2) * (mβ * ∫ ω, err ω ∂P)) := by ring
    _ ≤ (2 * K_emp) * (β / (1 - β) ^ 2) * (BM * (n : ℝ) ^ (-(1 / 2 : ℝ))) +
          (2 * K_emp) * ((β / (1 - β) ^ 2) * (mβ * ∫ ω, err ω ∂P)) :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_right h4_le
          (mul_nonneg (by positivity) (mul_nonneg hmβ_nn herr_int_nn)))
    _ = (2 * K_emp) * (β / (1 - β) ^ 2) * (BM * (n : ℝ) ^ (-(1 / 2 : ℝ)) + mβ * ∫ ω, err ω ∂P) :=
        by ring

/-- **Theorem 4.5**: for compact convex nonempty
$S_1 \subseteq \mathbb{R}^{d_1}$ and compact nonempty $S_2 \subseteq \mathbb{R}^{d_2}$, there
exists a positive constant $C$ depending only on $d_1, d_2, \mathrm{diam}(S_1), \mathrm{diam}(S_2)$
such that for any projected additive dynamics $X_{t+1} = \Pi_{S_1}(r(X_t, U_t) + W_t)$ with
jointly Lipschitz drift $r$, continuous $L_c$-Lipschitz nonnegative cost $c$, discount factor
$\beta \in (0, 1)$ with $\beta L_{r,x} < 1$, almost surely continuous drift estimator $\tilde{r}_n$
with integrable sup-norm error, and residual empirical measure $\tilde{\mu}_n$, the expected
discounted robustness loss is bounded by the sum of the $O(n^{-1/2})$ empirical-process term and
the drift error $\frac{L_c}{1 - \beta L_{r,x}} \mathbb{E}[\|\tilde{r}_n - r\|_\infty]$. -/
theorem thrm_model_noise_both_learned.{u}
    {d1 d2 : ℕ} {S1 : Set (EuclideanSpace ℝ (Fin d1))} {S2 : Set (EuclideanSpace ℝ (Fin d2))}
    (hS1 : IsCompact S1) (hS1conv : Convex ℝ S1) (hS1ne : S1.Nonempty)
    (hS2 : IsCompact S2) (hS2ne : S2.Nonempty) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
        {μ : Measure (EuclideanSpace ℝ (Fin d1))} [IsProbabilityMeasure μ]
        {Wtilde : ℕ → Ω → EuclideanSpace ℝ (Fin d1)},
        (∀ i, Measurable (Wtilde i)) → iIndepFun Wtilde P → (∀ i, P.map (Wtilde i) = μ) →
        ∀ (Xtilde : ℕ → Ω → S1) (Utilde : ℕ → Ω → S2)
          {r : S1 × S2 → EuclideanSpace ℝ (Fin d1)} {Lrx Lrxu : ℝ≥0},
          (∀ u : S2, LipschitzWith Lrx (fun x : S1 ↦ r (x, u))) →
          ∀ (hr_lip_xu : ∀ (x y : S1) (u u' : S2),
            dist (r (x, u)) (r (y, u')) ≤ (Lrxu : ℝ) * (dist x y + dist u u'))
            {rHat : Ω → S1 × S2 → EuclideanSpace ℝ (Fin d1)},
            (∀ᵐ ω ∂P, Continuous (rHat ω)) →
            Integrable (fun ω ↦ supNorm (fun p : S1 × S2 ↦ ‖rHat ω p - r p‖)) P →
            ∀ {c : S1 × S2 → ℝ}, (∀ p, 0 ≤ c p) → Continuous c → ∀ {Lc : ℝ≥0},
              (∀ u : S2, LipschitzWith Lc (fun x : S1 ↦ c (x, u))) →
              ∀ {β : ℝ}, 0 < β → β < 1 → β * (Lrx : ℝ) < 1 → ∀ {n : ℕ}, 1 ≤ n →
                ∀ {γn : Ω → S1 → S2} (hγ_meas : ∀ ω, Measurable (γn ω)),
                  (∀ᵐ ω ∂P, ∀ (hrc : Continuous (rHat ω)) (x : S1),
                    discountedValue c (projAdditiveKernel hS1ne hS1.isClosed hS1conv (rHat ω)
                      hrc.measurable (TauCeti.Probability.empiricalMeasure (projResidualSample r
                        (rHat ω) (fun i ↦ Xtilde i ω) (fun i ↦ Utilde i ω) (fun i ↦ Wtilde i ω)) n :
                        Measure (EuclideanSpace ℝ (Fin d1))))
                      β (stationaryPolicy (γn ω) (hγ_meas ω)) x =
                    optDiscountedValue c (projAdditiveKernel hS1ne hS1.isClosed hS1conv (rHat ω)
                      hrc.measurable (TauCeti.Probability.empiricalMeasure (projResidualSample r
                        (rHat ω) (fun i ↦ Xtilde i ω) (fun i ↦ Utilde i ω) (fun i ↦ Wtilde i ω)) n :
                        Measure (EuclideanSpace ℝ (Fin d1)))) β x) →
                  AEStronglyMeasurable (fun ω ↦ supNorm (fun x : S1 ↦
                    discountedValue c (projAdditiveKernel hS1ne hS1.isClosed hS1conv r
                      (measurable_of_dist_le_mul_add hr_lip_xu) μ)
                      β (stationaryPolicy (γn ω) (hγ_meas ω)) x -
                    optDiscountedValue c (projAdditiveKernel hS1ne hS1.isClosed hS1conv r
                      (measurable_of_dist_le_mul_add hr_lip_xu) μ) β x)) P →
                  Integrable (fun ω ↦ supNorm (fun x : S1 ↦
                    discountedValue c (projAdditiveKernel hS1ne hS1.isClosed hS1conv r
                      (measurable_of_dist_le_mul_add hr_lip_xu) μ)
                      β (stationaryPolicy (γn ω) (hγ_meas ω)) x -
                    optDiscountedValue c (projAdditiveKernel hS1ne hS1.isClosed hS1conv r
                      (measurable_of_dist_le_mul_add hr_lip_xu) μ) β x)) P ∧
                  ∫ ω, supNorm (fun x : S1 ↦
                    discountedValue c (projAdditiveKernel hS1ne hS1.isClosed hS1conv r
                      (measurable_of_dist_le_mul_add hr_lip_xu) μ)
                      β (stationaryPolicy (γn ω) (hγ_meas ω)) x -
                    optDiscountedValue c (projAdditiveKernel hS1ne hS1.isClosed hS1conv r
                      (measurable_of_dist_le_mul_add hr_lip_xu) μ) β x) ∂P ≤
                    C * (β / (1 - β) ^ 2) *
                      ((supNorm c / (1 - β) + ((Lrxu : ℝ) * (Lc : ℝ)) / (1 - β * (Lrx : ℝ))) *
                          (n : ℝ) ^ (-(1 / 2 : ℝ)) +
                        ((Lc : ℝ) / (1 - β * (Lrx : ℝ))) *
                          ∫ ω, supNorm (fun p : S1 × S2 ↦ ‖rHat ω p - r p‖) ∂P) := by
  refine ⟨2 * empiricalProcConst (euclideanPolyCoverK (Metric.diam S1) (Metric.diam S2))
      (euclideanPolyCoverL d1 d2),
    mul_pos two_pos (empiricalProcConst_pos
      (one_le_euclideanPolyCoverK _ _) (one_le_euclideanPolyCoverL _ _)), ?_⟩
  intro Ω _ P _ μ _ Wtilde hW_meas hW_indep hW_law Xtilde Utilde r Lrx Lrxu hr_lip_x hr_lip_xu
    rHat hrHat_cont herr_int c hc_nonneg hc_cont Lc hc_lip_x β hβ0 hβ1 hcontr n hn γn hγ_meas
    hγ_opt hloss_meas
  exact model_noise_both_learned_aux hS1 hS1conv hS1ne hS2 hS2ne hW_meas hW_indep hW_law Xtilde
    Utilde (measurable_of_dist_le_mul_add hr_lip_xu) hr_lip_x hr_lip_xu hrHat_cont herr_int
    hc_nonneg hc_cont hc_lip_x hβ0 hβ1 hcontr hn hγ_meas hγ_opt hloss_meas

end JointDynamicsNoiseLearning

/-! ### 4. Example 4.1: Linear Drift Dynamics -/

section ExampleLinearDrift

private lemma euclideanSpace_fin1_norm_eq (z : EuclideanSpace ℝ (Fin 1)) : ‖z‖ = |z 0| := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.norm_eq_abs, sq_abs, Real.sqrt_sq_eq_abs]

/-- Linear state-action drift $r(x, u) = \alpha x + \langle \theta, u \rangle$ mapping
$S_1 \times S_2 \subseteq \mathbb{R}^1 \times \mathbb{R}^{d_2}$ into $\mathbb{R}^1$. -/
def linearDrift {d2 : ℕ} {S1 : Set (EuclideanSpace ℝ (Fin 1))}
    {S2 : Set (EuclideanSpace ℝ (Fin d2))}
    (α : ℝ) (θ : EuclideanSpace ℝ (Fin d2)) (p : S1 × S2) : EuclideanSpace ℝ (Fin 1) :=
  WithLp.toLp 2 (fun _ ↦ α * p.1.1 0 + inner ℝ θ p.2.1)

/-- Definitional expansion of `linearDrift`. -/
theorem linearDrift_def {d2 : ℕ} {S1 : Set (EuclideanSpace ℝ (Fin 1))}
    {S2 : Set (EuclideanSpace ℝ (Fin d2))} (α : ℝ) (θ : EuclideanSpace ℝ (Fin d2)) :
    linearDrift (S1 := S1) (S2 := S2) α θ =
      fun p ↦ WithLp.toLp 2 (fun _ ↦ α * p.1.1 0 + inner ℝ θ p.2.1) := by
  funext p; rw [linearDrift]

/-- Pointwise evaluation of `linearDrift`. -/
@[simp]
theorem linearDrift_apply {d2 : ℕ} {S1 : Set (EuclideanSpace ℝ (Fin 1))}
    {S2 : Set (EuclideanSpace ℝ (Fin d2))}
    (α : ℝ) (θ : EuclideanSpace ℝ (Fin d2)) (x : S1) (u : S2) :
    linearDrift α θ (x, u) = WithLp.toLp 2 (fun _ ↦ α * x.1 0 + inner ℝ θ u.1) := by
  rw [linearDrift_def]

/-- Statewise Lipschitz continuity of `linearDrift α θ` with Lipschitz constant `|α|`. -/
theorem lipschitzWith_linearDrift_x {d2 : ℕ} {S1 : Set (EuclideanSpace ℝ (Fin 1))}
    {S2 : Set (EuclideanSpace ℝ (Fin d2))}
    (α : ℝ) (θ : EuclideanSpace ℝ (Fin d2)) (u : S2) :
    LipschitzWith ⟨|α|, abs_nonneg α⟩ (fun x : S1 ↦ linearDrift α θ (x, u)) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [dist_eq_norm, euclideanSpace_fin1_norm_eq]
  simp only [linearDrift_apply, PiLp.sub_apply]
  rw [show α * x.1 0 + inner ℝ θ u.1 - (α * y.1 0 + inner ℝ θ u.1) = α * (x.1 0 - y.1 0) by ring,
    abs_mul, Subtype.dist_eq, dist_eq_norm, euclideanSpace_fin1_norm_eq, PiLp.sub_apply]
  exact le_rfl

/-- Joint $\ell_1$-Lipschitz bound for `linearDrift α θ` with constant `|α| + ‖θ‖`. -/
theorem dist_linearDrift_xu_le {d2 : ℕ} {S1 : Set (EuclideanSpace ℝ (Fin 1))}
    {S2 : Set (EuclideanSpace ℝ (Fin d2))}
    (α : ℝ) (θ : EuclideanSpace ℝ (Fin d2)) (x y : S1) (u u' : S2) :
    dist (linearDrift α θ (x, u)) (linearDrift α θ (y, u')) ≤
      ((⟨|α| + ‖θ‖, add_nonneg (abs_nonneg α) (norm_nonneg θ)⟩ : ℝ≥0) : ℝ) *
        (dist x y + dist u u') := by
  rw [dist_eq_norm, euclideanSpace_fin1_norm_eq]
  simp only [linearDrift_apply, PiLp.sub_apply]
  rw [show α * x.1 0 + inner ℝ θ u.1 - (α * y.1 0 + inner ℝ θ u'.1) =
    α * (x.1 0 - y.1 0) + inner ℝ θ (u.1 - u'.1) by rw [inner_sub_right]; ring]
  have h1 : |α * (x.1 0 - y.1 0)| = |α| * dist x y := by
    rw [abs_mul, Subtype.dist_eq, dist_eq_norm, euclideanSpace_fin1_norm_eq, PiLp.sub_apply]
  have h2 : |inner ℝ θ (u.1 - u'.1)| ≤ ‖θ‖ * dist u u' := by
    rw [Subtype.dist_eq, dist_eq_norm]; exact abs_real_inner_le_norm θ (u.1 - u'.1)
  change |α * (x.1 0 - y.1 0) + inner ℝ θ (u.1 - u'.1)| ≤ (|α| + ‖θ‖) * (dist x y + dist u u')
  calc |α * (x.1 0 - y.1 0) + inner ℝ θ (u.1 - u'.1)|
      ≤ |α * (x.1 0 - y.1 0)| + |inner ℝ θ (u.1 - u'.1)| := abs_add_le _ _
    _ ≤ |α| * dist x y + ‖θ‖ * dist u u' := add_le_add h1.le h2
    _ ≤ (|α| + ‖θ‖) * (dist x y + dist u u') := by
        nlinarith [abs_nonneg α, norm_nonneg θ, dist_nonneg (x := x) (y := y),
          dist_nonneg (x := u) (y := u')]

/-- Continuity of `linearDrift α θ` on `S1 × S2`. -/
theorem continuous_linearDrift {d2 : ℕ} {S1 : Set (EuclideanSpace ℝ (Fin 1))}
    {S2 : Set (EuclideanSpace ℝ (Fin d2))} (α : ℝ) (θ : EuclideanSpace ℝ (Fin d2)) :
    Continuous (linearDrift (S1 := S1) (S2 := S2) α θ) :=
  continuous_of_dist_le_mul_add (dist_linearDrift_xu_le α θ)

/-- Explicit sup-norm perturbation bound for linear drifts on compact subsets $S_1 \subseteq
\mathbb{R}$ and $S_2 \subseteq \mathbb{R}^{d_2}$:
$\|\tilde{r} - r\|_\infty \le (\sup_{x \in S_1} \|x\|) |\tilde{\alpha} - \alpha_0| +
(\sup_{u \in S_2} \|u\|) \|\tilde{\theta} - \theta_0\|$. -/
theorem supNorm_linearDrift_sub_le {d2 : ℕ}
    {S1 : Set (EuclideanSpace ℝ (Fin 1))} {S2 : Set (EuclideanSpace ℝ (Fin d2))}
    (hS1 : IsCompact S1) (hS2 : IsCompact S2)
    (αHat α0 : ℝ) (θHat θ0 : EuclideanSpace ℝ (Fin d2)) :
    supNorm (fun p : S1 × S2 ↦ ‖linearDrift αHat θHat p - linearDrift α0 θ0 p‖) ≤
      supNorm (fun x : S1 ↦ ‖x.1‖) * |αHat - α0| +
        supNorm (fun u : S2 ↦ ‖u.1‖) * ‖θHat - θ0‖ := by
  have : CompactSpace S1 := isCompact_iff_compactSpace.mp hS1
  have : CompactSpace S2 := isCompact_iff_compactSpace.mp hS2
  have hbdd1 : ∃ M : ℝ, ∀ x : S1, |‖x.1‖| ≤ M :=
    bdd_of_continuous_compact (continuous_norm.comp continuous_subtype_val)
  have hbdd2 : ∃ M : ℝ, ∀ u : S2, |‖u.1‖| ≤ M :=
    bdd_of_continuous_compact (continuous_norm.comp continuous_subtype_val)
  refine supNorm_le (add_nonneg (mul_nonneg (supNorm_nonneg _) (abs_nonneg _))
    (mul_nonneg (supNorm_nonneg _) (norm_nonneg _))) fun ⟨x, u⟩ ↦ ?_
  rw [abs_norm, euclideanSpace_fin1_norm_eq]
  simp only [linearDrift_apply, PiLp.sub_apply]
  rw [show αHat * x.1 0 + inner ℝ θHat u.1 - (α0 * x.1 0 + inner ℝ θ0 u.1) =
    (αHat - α0) * x.1 0 + inner ℝ (θHat - θ0) u.1 by rw [inner_sub_left]; ring]
  have hx_le : |x.1 0| ≤ supNorm (fun y : S1 ↦ ‖y.1‖) := by
    rw [← euclideanSpace_fin1_norm_eq x.1, ← abs_norm x.1]; exact abs_le_supNorm_of_bdd hbdd1 x
  have hu_le : ‖u.1‖ ≤ supNorm (fun v : S2 ↦ ‖v.1‖) := by
    rw [← abs_norm u.1]; exact abs_le_supNorm_of_bdd hbdd2 u
  calc |(αHat - α0) * x.1 0 + inner ℝ (θHat - θ0) u.1|
      ≤ |(αHat - α0) * x.1 0| + |inner ℝ (θHat - θ0) u.1| := abs_add_le _ _
    _ ≤ |αHat - α0| * |x.1 0| + ‖θHat - θ0‖ * ‖u.1‖ := by
        rw [abs_mul]; exact add_le_add le_rfl (abs_real_inner_le_norm (θHat - θ0) u.1)
    _ ≤ supNorm (fun y : S1 ↦ ‖y.1‖) * |αHat - α0| +
          supNorm (fun v : S2 ↦ ‖v.1‖) * ‖θHat - θ0‖ := by
        nlinarith [abs_nonneg (αHat - α0), norm_nonneg (θHat - θ0)]

/-- Combined max-radius sup-norm perturbation bound for Example 4.1:
$\|\tilde{r} - r\|_\infty \le \max(\sup_{S_1} \|x\|, \sup_{S_2} \|u\|)
(|\tilde{\alpha} - \alpha_0| + \|\tilde{\theta} - \theta_0\|)$. -/
theorem example_linear_drift_supNorm_le {d2 : ℕ}
    {S1 : Set (EuclideanSpace ℝ (Fin 1))} {S2 : Set (EuclideanSpace ℝ (Fin d2))}
    (hS1 : IsCompact S1) (hS2 : IsCompact S2)
    (αHat α0 : ℝ) (θHat θ0 : EuclideanSpace ℝ (Fin d2)) :
    supNorm (fun p : S1 × S2 ↦ ‖linearDrift αHat θHat p - linearDrift α0 θ0 p‖) ≤
      max (supNorm (fun x : S1 ↦ ‖x.1‖)) (supNorm (fun u : S2 ↦ ‖u.1‖)) *
        (|αHat - α0| + ‖θHat - θ0‖) := by
  refine (supNorm_linearDrift_sub_le hS1 hS2 αHat α0 θHat θ0).trans ?_
  have h1 := le_max_left (supNorm (fun x : S1 ↦ ‖x.1‖)) (supNorm (fun u : S2 ↦ ‖u.1‖))
  have h2 := le_max_right (supNorm (fun x : S1 ↦ ‖x.1‖)) (supNorm (fun u : S2 ↦ ‖u.1‖))
  nlinarith [abs_nonneg (αHat - α0), norm_nonneg (θHat - θ0)]

private lemma continuous_supNorm_linearDrift_sub {d2 : ℕ}
    {S1 : Set (EuclideanSpace ℝ (Fin 1))} {S2 : Set (EuclideanSpace ℝ (Fin d2))}
    (hS1 : IsCompact S1) (hS2 : IsCompact S2) (α0 : ℝ) (θ0 : EuclideanSpace ℝ (Fin d2)) :
    Continuous (fun q : ℝ × EuclideanSpace ℝ (Fin d2) ↦
      supNorm (fun p : S1 × S2 ↦ ‖linearDrift q.1 q.2 p - linearDrift α0 θ0 p‖)) := by
  have : CompactSpace S1 := isCompact_iff_compactSpace.mp hS1
  have : CompactSpace S2 := isCompact_iff_compactSpace.mp hS2
  set R : ℝ := max (supNorm (fun x : S1 ↦ ‖x.1‖)) (supNorm (fun u : S2 ↦ ‖u.1‖))
  let Rnn : ℝ≥0 := ⟨R, le_trans (supNorm_nonneg _) (le_max_left _ _)⟩
  refine continuous_of_dist_le_mul_add (L := Rnn) fun a b θ₁ θ₂ ↦ ?_
  change |supNorm (fun p : S1 × S2 ↦ ‖linearDrift a θ₁ p - linearDrift α0 θ0 p‖) -
      supNorm (fun p : S1 × S2 ↦ ‖linearDrift b θ₂ p - linearDrift α0 θ0 p‖)| ≤
    R * (dist a b + dist θ₁ θ₂)
  have hstep : ∀ (a₁ a₂ : ℝ) (t₁ t₂ : EuclideanSpace ℝ (Fin d2)),
      supNorm (fun p : S1 × S2 ↦ ‖linearDrift a₁ t₁ p - linearDrift α0 θ0 p‖) -
        supNorm (fun p : S1 × S2 ↦ ‖linearDrift a₂ t₂ p - linearDrift α0 θ0 p‖) ≤
      R * (|a₁ - a₂| + ‖t₁ - t₂‖) := fun a₁ a₂ t₁ t₂ ↦ by
    have htri : supNorm (fun p : S1 × S2 ↦ ‖linearDrift a₁ t₁ p - linearDrift α0 θ0 p‖) ≤
        supNorm (fun p : S1 × S2 ↦ ‖linearDrift a₁ t₁ p - linearDrift a₂ t₂ p‖) +
          supNorm (fun p : S1 × S2 ↦ ‖linearDrift a₂ t₂ p - linearDrift α0 θ0 p‖) := by
      refine supNorm_le (add_nonneg (supNorm_nonneg _) (supNorm_nonneg _)) fun p ↦ ?_
      rw [abs_norm]
      have h1 := norm_sub_le_norm_sub_add_norm_sub (linearDrift a₁ t₁ p) (linearDrift a₂ t₂ p)
        (linearDrift α0 θ0 p)
      have h2 := abs_le_supNorm_of_bdd (bdd_of_continuous_compact
        ((continuous_linearDrift a₁ t₁).sub (continuous_linearDrift a₂ t₂)).norm) p
      have h3 := abs_le_supNorm_of_bdd (bdd_of_continuous_compact
        ((continuous_linearDrift a₂ t₂).sub (continuous_linearDrift α0 θ0)).norm) p
      simp only [Pi.sub_apply, abs_norm] at h2 h3; linarith
    linarith [example_linear_drift_supNorm_le hS1 hS2 a₁ a₂ t₁ t₂]
  rw [abs_le, Real.dist_eq, dist_eq_norm]
  refine ⟨?_, hstep a b θ₁ θ₂⟩
  have h := hstep b a θ₂ θ₁; rw [abs_sub_comm b a, norm_sub_rev θ₂ θ₁] at h; linarith

/-- **Example 4.1 (Parametric rate for linear drift dynamics)**: for compact convex nonempty
$S_1 \subseteq \mathbb{R}$ and compact nonempty $S_2 \subseteq \mathbb{R}^{d_2}$ with true linear
drift $r(x, u) = \alpha_0 x + \langle \theta_0, u \rangle$ satisfying $\beta |\alpha_0| < 1$,
if the parameter estimators $(\tilde{\alpha}_n, \tilde{\theta}_n)$ achieve
$\mathbb{E}[|\tilde{\alpha}_n - \alpha_0| + \|\tilde{\theta}_n - \theta_0\|_2] \le C_{\mathrm{est}}
n^{-1/2}$, then the expected discounted robustness error of the joint plug-in optimal policy decays
at the parametric rate $O(n^{-1/2})$ with a constant independent of $n$. -/
theorem example_linear_drift_rate.{u}
    {d2 : ℕ} {S1 : Set (EuclideanSpace ℝ (Fin 1))} {S2 : Set (EuclideanSpace ℝ (Fin d2))}
    (hS1 : IsCompact S1) (hS1conv : Convex ℝ S1) (hS1ne : S1.Nonempty)
    (hS2 : IsCompact S2) (hS2ne : S2.Nonempty)
    (α0 : ℝ) (θ0 : EuclideanSpace ℝ (Fin d2))
    {c : S1 × S2 → ℝ} (hc_nonneg : ∀ p, 0 ≤ c p) (hc_cont : Continuous c) {Lc : ℝ≥0}
    (hc_lip_x : ∀ u : S2, LipschitzWith Lc (fun x : S1 ↦ c (x, u)))
    {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hcontr : β * |α0| < 1)
    {C_est : ℝ} (hC_est : 0 ≤ C_est) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
        {μ : Measure (EuclideanSpace ℝ (Fin 1))} [IsProbabilityMeasure μ]
        {Wtilde : ℕ → Ω → EuclideanSpace ℝ (Fin 1)},
        (∀ i, Measurable (Wtilde i)) → iIndepFun Wtilde P → (∀ i, P.map (Wtilde i) = μ) →
        ∀ (Xtilde : ℕ → Ω → S1) (Utilde : ℕ → Ω → S2)
          {αHat : Ω → ℝ} {θHat : Ω → EuclideanSpace ℝ (Fin d2)},
          AEStronglyMeasurable αHat P → AEStronglyMeasurable θHat P →
          Integrable (fun ω ↦ |αHat ω - α0| + ‖θHat ω - θ0‖) P →
          ∀ {n : ℕ}, 1 ≤ n →
            ∫ ω, (|αHat ω - α0| + ‖θHat ω - θ0‖) ∂P ≤ C_est * (n : ℝ) ^ (-(1 / 2 : ℝ)) →
            ∀ {γn : Ω → S1 → S2} (hγ_meas : ∀ ω, Measurable (γn ω)),
              (∀ᵐ ω ∂P, ∀ x : S1,
                discountedValue c (projAdditiveKernel hS1ne hS1.isClosed hS1conv
                  (linearDrift (αHat ω) (θHat ω))
                  (continuous_linearDrift (αHat ω) (θHat ω)).measurable
                  (TauCeti.Probability.empiricalMeasure (projResidualSample (linearDrift α0 θ0)
                    (linearDrift (αHat ω) (θHat ω)) (fun i ↦ Xtilde i ω) (fun i ↦ Utilde i ω)
                    (fun i ↦ Wtilde i ω)) n : Measure (EuclideanSpace ℝ (Fin 1))))
                  β (stationaryPolicy (γn ω) (hγ_meas ω)) x =
                optDiscountedValue c (projAdditiveKernel hS1ne hS1.isClosed hS1conv
                  (linearDrift (αHat ω) (θHat ω))
                  (continuous_linearDrift (αHat ω) (θHat ω)).measurable
                  (TauCeti.Probability.empiricalMeasure (projResidualSample (linearDrift α0 θ0)
                    (linearDrift (αHat ω) (θHat ω)) (fun i ↦ Xtilde i ω) (fun i ↦ Utilde i ω)
                    (fun i ↦ Wtilde i ω)) n : Measure (EuclideanSpace ℝ (Fin 1)))) β x) →
              AEStronglyMeasurable (fun ω ↦ supNorm (fun x : S1 ↦
                discountedValue c (projAdditiveKernel hS1ne hS1.isClosed hS1conv
                  (linearDrift α0 θ0) (continuous_linearDrift α0 θ0).measurable μ)
                  β (stationaryPolicy (γn ω) (hγ_meas ω)) x -
                optDiscountedValue c (projAdditiveKernel hS1ne hS1.isClosed hS1conv
                  (linearDrift α0 θ0) (continuous_linearDrift α0 θ0).measurable μ) β x)) P →
              Integrable (fun ω ↦ supNorm (fun x : S1 ↦
                discountedValue c (projAdditiveKernel hS1ne hS1.isClosed hS1conv
                  (linearDrift α0 θ0) (continuous_linearDrift α0 θ0).measurable μ)
                  β (stationaryPolicy (γn ω) (hγ_meas ω)) x -
                optDiscountedValue c (projAdditiveKernel hS1ne hS1.isClosed hS1conv
                  (linearDrift α0 θ0) (continuous_linearDrift α0 θ0).measurable μ) β x)) P ∧
              ∫ ω, supNorm (fun x : S1 ↦
                discountedValue c (projAdditiveKernel hS1ne hS1.isClosed hS1conv
                  (linearDrift α0 θ0) (continuous_linearDrift α0 θ0).measurable μ)
                  β (stationaryPolicy (γn ω) (hγ_meas ω)) x -
                optDiscountedValue c (projAdditiveKernel hS1ne hS1.isClosed hS1conv
                  (linearDrift α0 θ0) (continuous_linearDrift α0 θ0).measurable μ) β x) ∂P ≤
                C * (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
  set K_emp : ℝ := 2 * empiricalProcConst
    (euclideanPolyCoverK (Metric.diam S1) (Metric.diam S2)) (euclideanPolyCoverL 1 d2)
  set R : ℝ := max (supNorm (fun x : S1 ↦ ‖x.1‖)) (supNorm (fun u : S2 ↦ ‖u.1‖))
  have hK_pos : 0 < K_emp := mul_pos two_pos
    (empiricalProcConst_pos (one_le_euclideanPolyCoverK _ _) (one_le_euclideanPolyCoverL _ _))
  have hR_nn : 0 ≤ R := le_trans (supNorm_nonneg _) (le_max_left _ _)
  have h1βα_pos : 0 < 1 - β * |α0| := sub_pos.mpr hcontr
  set B_lin : ℝ := K_emp * (β / (1 - β) ^ 2) *
    (supNorm c / (1 - β) + ((|α0| + ‖θ0‖) * (Lc : ℝ)) / (1 - β * |α0|) +
      ((Lc : ℝ) / (1 - β * |α0|)) * (R * C_est))
  have hB_lin_nn : 0 ≤ B_lin := mul_nonneg (mul_nonneg hK_pos.le (by positivity))
    (add_nonneg (add_nonneg (div_nonneg (supNorm_nonneg c) (sub_pos.mpr hβ1).le)
      (div_nonneg (mul_nonneg (add_nonneg (abs_nonneg α0) (norm_nonneg θ0)) Lc.coe_nonneg)
        h1βα_pos.le))
      (mul_nonneg (div_nonneg Lc.coe_nonneg h1βα_pos.le) (mul_nonneg hR_nn hC_est)))
  refine ⟨1 + B_lin, by linarith, ?_⟩
  intro Ω _ P _ μ _ Wtilde hW_meas hW_indep hW_law Xtilde Utilde αHat θHat
    hα_meas hθ_meas hparam_int n hn hparam_rate γn hγ_meas hγ_opt hloss_meas
  let Lrx : ℝ≥0 := ⟨|α0|, abs_nonneg α0⟩
  let Lrxu : ℝ≥0 := ⟨|α0| + ‖θ0‖, add_nonneg (abs_nonneg α0) (norm_nonneg θ0)⟩
  have herr_meas : AEStronglyMeasurable
      (fun ω ↦ supNorm (fun p : S1 × S2 ↦ ‖linearDrift (αHat ω) (θHat ω) p - linearDrift α0 θ0 p‖))
      P := by
    simpa only using (continuous_supNorm_linearDrift_sub hS1 hS2 α0 θ0).comp_aestronglyMeasurable
      (hα_meas.prodMk hθ_meas)
  have herr_pt := fun ω ↦ example_linear_drift_supNorm_le hS1 hS2 (αHat ω) α0 (θHat ω) θ0
  have herr_int : Integrable (fun ω ↦
      supNorm (fun p : S1 × S2 ↦ ‖linearDrift (αHat ω) (θHat ω) p - linearDrift α0 θ0 p‖)) P :=
    (hparam_int.const_mul R).mono' herr_meas (Eventually.of_forall fun ω ↦
      (Real.norm_of_nonneg (supNorm_nonneg _)).trans_le (herr_pt ω))
  have herr_le : ∫ ω, supNorm (fun p : S1 × S2 ↦
      ‖linearDrift (αHat ω) (θHat ω) p - linearDrift α0 θ0 p‖) ∂P ≤
      R * C_est * (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
    calc ∫ ω, supNorm (fun p : S1 × S2 ↦
            ‖linearDrift (αHat ω) (θHat ω) p - linearDrift α0 θ0 p‖) ∂P
        ≤ ∫ ω, R * (|αHat ω - α0| + ‖θHat ω - θ0‖) ∂P :=
          integral_mono herr_int (hparam_int.const_mul R) herr_pt
      _ = R * ∫ ω, (|αHat ω - α0| + ‖θHat ω - θ0‖) ∂P := integral_const_mul _ _
      _ ≤ R * (C_est * (n : ℝ) ^ (-(1 / 2 : ℝ))) := mul_le_mul_of_nonneg_left hparam_rate hR_nn
      _ = R * C_est * (n : ℝ) ^ (-(1 / 2 : ℝ)) := by ring
  obtain ⟨hint, hbd⟩ := model_noise_both_learned_aux hS1 hS1conv hS1ne hS2 hS2ne hW_meas hW_indep
    hW_law Xtilde Utilde (continuous_linearDrift α0 θ0).measurable (Lrx := Lrx) (Lrxu := Lrxu)
    (lipschitzWith_linearDrift_x α0 θ0) (dist_linearDrift_xu_le α0 θ0)
    (Eventually.of_forall fun ω ↦ continuous_linearDrift (αHat ω) (θHat ω)) herr_int
    hc_nonneg hc_cont hc_lip_x hβ0 hβ1 hcontr hn hγ_meas
    (hγ_opt.mono fun ω hω _ x ↦ hω x) hloss_meas
  refine ⟨hint, ?_⟩
  calc _ ≤ _ := hbd
    _ ≤ B_lin * (n : ℝ) ^ (-(1 / 2 : ℝ)) :=
        (mul_le_mul_of_nonneg_left (add_le_add le_rfl (mul_le_mul_of_nonneg_left herr_le
          (div_nonneg Lc.coe_nonneg h1βα_pos.le)))
          (mul_nonneg hK_pos.le (by positivity))).trans_eq (by
            have h1 : (Lrx : ℝ) = |α0| := rfl
            have h2 : (Lrxu : ℝ) = |α0| + ‖θ0‖ := rfl
            rw [h1, h2]; simp only [B_lin]; ring)
    _ ≤ (1 + B_lin) * (n : ℝ) ^ (-(1 / 2 : ℝ)) :=
        mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg (Nat.cast_nonneg n) _)

end ExampleLinearDrift

/-! ### 5. Example 4.2: Finite-Action Nonparametric Drift -/

section ExampleFiniteActionNonparametric

/-- For compact $S_1 \subseteq \mathbb{R}^{d_1}$ and finite nonempty
$S_2 \subseteq \mathbb{R}^{d_2}$, the joint sup-norm drift error $\|\tilde{r}_n - r\|_\infty$ is
integrable whenever each action-slice sup-norm error $\sup_{x \in S_1}
\|\tilde{r}_n(x, u) - r(x, u)\|$ is integrable, and its expectation is bounded by the sum over
$u \in S_2$ of the expected slice sup-norm errors. -/
theorem integral_supNorm_le_sum_of_finite_actions
    {d1 d2 : ℕ} {S1 : Set (EuclideanSpace ℝ (Fin d1))} {S2 : Set (EuclideanSpace ℝ (Fin d2))}
    (hS1 : IsCompact S1) (hS2_fin : S2.Finite) (hS2ne : S2.Nonempty)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {r : S1 × S2 → EuclideanSpace ℝ (Fin d1)} (hr_cont : Continuous r)
    {rHat : Ω → S1 × S2 → EuclideanSpace ℝ (Fin d1)} (hrHat_cont : ∀ᵐ ω ∂P, Continuous (rHat ω))
    (hslice_int : ∀ u : S2,
      Integrable (fun ω ↦ supNorm (fun x : S1 ↦ ‖rHat ω (x, u) - r (x, u)‖)) P) :
    Integrable (fun ω ↦ supNorm (fun p : S1 × S2 ↦ ‖rHat ω p - r p‖)) P ∧
    ∫ ω, supNorm (fun p : S1 × S2 ↦ ‖rHat ω p - r p‖) ∂P ≤
      ∑ u ∈ hS2_fin.toFinset.attach,
        ∫ ω, supNorm (fun x : S1 ↦
          ‖rHat ω (x, ⟨u.1, hS2_fin.mem_toFinset.mp u.2⟩) -
            r (x, ⟨u.1, hS2_fin.mem_toFinset.mp u.2⟩)‖) ∂P := by
  have : CompactSpace S1 := isCompact_iff_compactSpace.mp hS1
  have : CompactSpace S2 := isCompact_iff_compactSpace.mp hS2_fin.isCompact
  let F : Finset {x // x ∈ hS2_fin.toFinset} := hS2_fin.toFinset.attach
  have hFne : F.Nonempty := by
    obtain ⟨u₀, hu₀⟩ := hS2ne
    exact ⟨⟨u₀, hS2_fin.mem_toFinset.mpr hu₀⟩, Finset.mem_attach _ _⟩
  let toS2 : {x // x ∈ hS2_fin.toFinset} → S2 := fun u ↦ ⟨u.1, hS2_fin.mem_toFinset.mp u.2⟩
  let slice : {x // x ∈ hS2_fin.toFinset} → Ω → ℝ :=
    fun u ω ↦ supNorm (fun x : S1 ↦ ‖rHat ω (x, toS2 u) - r (x, toS2 u)‖)
  let maxSlice : Ω → ℝ := fun ω ↦ F.sup' hFne (fun u ↦ slice u ω)
  have hmax_nn : ∀ ω, 0 ≤ maxSlice ω := fun ω ↦ by
    obtain ⟨u₀, hu₀⟩ := hFne
    exact (supNorm_nonneg _).trans (Finset.le_sup' (fun u ↦ slice u ω) hu₀)
  have hmax_ae : (fun ω ↦ supNorm (fun p : S1 × S2 ↦ ‖rHat ω p - r p‖)) =ᵐ[P] maxSlice := by
    filter_upwards [hrHat_cont] with ω hrc
    have hbdd_all := bdd_of_continuous_compact (hrc.sub hr_cont).norm
    refine le_antisymm ?_ ?_
    · refine supNorm_le (hmax_nn ω) fun p ↦ ?_
      let u' : {x // x ∈ hS2_fin.toFinset} := ⟨p.2.1, hS2_fin.mem_toFinset.mpr p.2.2⟩
      have hbdd_u : ∃ M : ℝ, ∀ x : S1, |‖rHat ω (x, toS2 u') - r (x, toS2 u')‖| ≤ M :=
        let ⟨M, hM⟩ := hbdd_all; ⟨M, fun x ↦ hM (x, toS2 u')⟩
      exact (abs_le_supNorm_of_bdd hbdd_u p.1).trans
        (Finset.le_sup' (fun u ↦ slice u ω) (Finset.mem_attach _ _))
    · refine Finset.sup'_le hFne _ fun u _ ↦
        supNorm_le (supNorm_nonneg _) fun x ↦ abs_le_supNorm_of_bdd hbdd_all (x, toS2 u)
  have hmax_aestr : AEStronglyMeasurable maxSlice P := by
    have hrec : ∀ (s : Finset {x // x ∈ hS2_fin.toFinset}) (hs : s.Nonempty),
        AEStronglyMeasurable (fun ω ↦ s.sup' hs (fun u ↦ slice u ω)) P := fun s ↦ by
      induction s using Finset.cons_induction with
      | empty => intro hs; exact absurd hs Finset.not_nonempty_empty
      | cons a t hat ih =>
        intro hs
        rcases t.eq_empty_or_nonempty with rfl | ht
        · simpa [Finset.sup'_singleton] using (hslice_int (toS2 a)).aestronglyMeasurable
        · have heq : (fun ω ↦ (Finset.cons a t hat).sup' hs (fun u ↦ slice u ω)) =
              fun ω ↦ max (slice a ω) (t.sup' ht (fun u ↦ slice u ω)) :=
            funext fun ω ↦ Finset.sup'_cons ht (fun u ↦ slice u ω)
          rw [heq]; exact (hslice_int (toS2 a)).aestronglyMeasurable.sup (ih ht)
    exact hrec F hFne
  have hsum_int : Integrable (fun ω ↦ ∑ u ∈ F, slice u ω) P :=
    integrable_finsetSum F fun u _ ↦ hslice_int (toS2 u)
  have hmax_le_sum : ∀ ω, maxSlice ω ≤ ∑ u ∈ F, slice u ω := fun ω ↦
    Finset.sup'_le hFne _ fun u hu ↦
      Finset.single_le_sum (f := fun v ↦ slice v ω) (fun v _ ↦ supNorm_nonneg _) hu
  have hmax_int : Integrable maxSlice P :=
    hsum_int.mono' hmax_aestr (Eventually.of_forall fun ω ↦
      (Real.norm_of_nonneg (hmax_nn ω)).trans_le (hmax_le_sum ω))
  refine ⟨hmax_int.congr hmax_ae.symm, ?_⟩
  calc ∫ ω, supNorm (fun p : S1 × S2 ↦ ‖rHat ω p - r p‖) ∂P
      = ∫ ω, maxSlice ω ∂P := integral_congr_ae hmax_ae
    _ ≤ ∫ ω, (∑ u ∈ F, slice u ω) ∂P := integral_mono hmax_int hsum_int hmax_le_sum
    _ = ∑ u ∈ F, ∫ ω, slice u ω ∂P := integral_finsetSum F fun u _ ↦ hslice_int (toS2 u)

/-- Rate dominance for nonparametric Hölder estimation: for all $s > 0$ and all integers $n \ge 2$,
$n^{-1/2} \le 2 (\log n / n)^{s/(1 + 2s)}$. -/
theorem rpow_neg_half_le_two_mul_log_div_rpow {s : ℝ} (hs : 0 < s) {n : ℕ} (hn : 2 ≤ n) :
    (n : ℝ) ^ (-(1 / 2 : ℝ)) ≤ 2 * (Real.log (n : ℝ) / (n : ℝ)) ^ (s / (1 + 2 * s)) := by
  set α : ℝ := s / (1 + 2 * s)
  have hα_pos : 0 < α := div_pos hs (by linarith)
  have hα_lt_half : α < 1 / 2 := by
    rw [div_lt_div_iff₀ (by linarith : (0 : ℝ) < 1 + 2 * s) two_pos]; linarith
  have hn_ge2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hlog_ge : (1 / 2 : ℝ) ≤ Real.log (n : ℝ) :=
    (by linarith [Real.log_two_gt_d9] : (1 / 2 : ℝ) ≤ Real.log 2).trans
      (Real.log_le_log two_pos hn_ge2)
  have h1 : (n : ℝ) ^ (-(1 / 2 : ℝ)) ≤ (n : ℝ) ^ (-α) :=
    Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
  have hinv_le : (n : ℝ)⁻¹ ≤ 2 * (Real.log (n : ℝ) / (n : ℝ)) := by
    rw [show 2 * (Real.log (n : ℝ) / (n : ℝ)) = (2 * Real.log (n : ℝ)) * (n : ℝ)⁻¹ by ring]
    exact le_mul_of_one_le_left (inv_nonneg.mpr hn_pos.le) (by linarith)
  have h2 : (n : ℝ) ^ (-α) ≤ 2 ^ α * (Real.log (n : ℝ) / (n : ℝ)) ^ α := by
    rw [Real.rpow_neg hn_pos.le, ← Real.inv_rpow hn_pos.le,
      ← Real.mul_rpow zero_le_two (div_nonneg (by linarith) hn_pos.le)]
    exact Real.rpow_le_rpow (inv_nonneg.mpr hn_pos.le) hinv_le hα_pos.le
  have h3 : (2 : ℝ) ^ α ≤ 2 :=
    (Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith : α ≤ 1)).trans_eq (Real.rpow_one 2)
  exact h1.trans (h2.trans (mul_le_mul_of_nonneg_right h3
    (Real.rpow_nonneg (div_nonneg (by linarith) hn_pos.le) _)))

/-- Sharp constant-free rate dominance for $n \ge 3$: for all $s > 0$ and integers $n \ge 3$,
$n^{-1/2} \le (\log n / n)^{s/(1 + 2s)}$. -/
theorem rpow_neg_half_le_log_div_rpow_of_three_le {s : ℝ} (hs : 0 < s) {n : ℕ} (hn : 3 ≤ n) :
    (n : ℝ) ^ (-(1 / 2 : ℝ)) ≤ (Real.log (n : ℝ) / (n : ℝ)) ^ (s / (1 + 2 * s)) := by
  set α : ℝ := s / (1 + 2 * s)
  have hα_pos : 0 < α := div_pos hs (by linarith)
  have hα_lt_half : α < 1 / 2 := by
    rw [div_lt_div_iff₀ (by linarith : (0 : ℝ) < 1 + 2 * s) two_pos]; linarith
  have hn_ge3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hlog_ge1 : (1 : ℝ) ≤ Real.log (n : ℝ) := by
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos 1)
      ((by linarith [Real.exp_one_lt_d9] : Real.exp 1 ≤ (3 : ℝ)).trans hn_ge3)
  have hinv_le : (n : ℝ)⁻¹ ≤ Real.log (n : ℝ) / (n : ℝ) := by
    rw [div_eq_mul_inv]; exact le_mul_of_one_le_left (inv_nonneg.mpr hn_pos.le) hlog_ge1
  refine (Real.rpow_le_rpow_of_exponent_le (by linarith : (1 : ℝ) ≤ n)
    (by linarith : -(1 / 2 : ℝ) ≤ -α)).trans ?_
  rw [Real.rpow_neg hn_pos.le, ← Real.inv_rpow hn_pos.le]
  exact Real.rpow_le_rpow (inv_nonneg.mpr hn_pos.le) hinv_le hα_pos.le

/-- **Example 4.2 (Finite-action nonparametric Hölder drift rate)**: for compact convex nonempty
$S_1 \subseteq \mathbb{R}^{d_1}$ (in particular $S_1 = [0, 1] \subseteq \mathbb{R}$) and finite
nonempty $S_2 \subseteq \mathbb{R}^{d_2}$, suppose $n + 1 = (m + 1) |S_2|$ with $m \ge 2$ and each
action-slice drift estimator $\tilde{r}_n(\cdot, u)$ satisfies the nonparametric sup-norm rate
$\mathbb{E}[\sup_{x \in S_1} \|\tilde{r}_n(x, u) - r(x, u)\|] \le C_u (\log m / m)^{s/(1 + 2s)}$
for $s > 0$. Then the expected discounted robustness error of the joint plug-in optimal policy
decays at the nonparametric rate $O((\log n / n)^{s/(1 + 2s)})$ with a constant independent of
$m$ and $n$. -/
theorem example_finite_action_nonparametric_rate.{u}
    {d1 d2 : ℕ} {S1 : Set (EuclideanSpace ℝ (Fin d1))} {S2 : Set (EuclideanSpace ℝ (Fin d2))}
    (hS1 : IsCompact S1) (hS1conv : Convex ℝ S1) (hS1ne : S1.Nonempty)
    (hS2_fin : S2.Finite) (hS2ne : S2.Nonempty)
    {r : S1 × S2 → EuclideanSpace ℝ (Fin d1)} {Lrx Lrxu : ℝ≥0}
    (hr_lip_x : ∀ u : S2, LipschitzWith Lrx (fun x : S1 ↦ r (x, u)))
    (hr_lip_xu : ∀ (x y : S1) (u u' : S2),
      dist (r (x, u)) (r (y, u')) ≤ (Lrxu : ℝ) * (dist x y + dist u u'))
    {c : S1 × S2 → ℝ} (hc_nonneg : ∀ p, 0 ≤ c p) (hc_cont : Continuous c) {Lc : ℝ≥0}
    (hc_lip_x : ∀ u : S2, LipschitzWith Lc (fun x : S1 ↦ c (x, u)))
    {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hcontr : β * (Lrx : ℝ) < 1)
    {s : ℝ} (hs : 0 < s) {C_u : S2 → ℝ} (hC_u : ∀ u : S2, 0 ≤ C_u u) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
        {μ : Measure (EuclideanSpace ℝ (Fin d1))} [IsProbabilityMeasure μ]
        {Wtilde : ℕ → Ω → EuclideanSpace ℝ (Fin d1)},
        (∀ i, Measurable (Wtilde i)) → iIndepFun Wtilde P → (∀ i, P.map (Wtilde i) = μ) →
        ∀ (Xtilde : ℕ → Ω → S1) (Utilde : ℕ → Ω → S2)
          {rHat : Ω → S1 × S2 → EuclideanSpace ℝ (Fin d1)},
          (∀ᵐ ω ∂P, Continuous (rHat ω)) →
          (∀ u : S2, Integrable (fun ω ↦ supNorm (fun x : S1 ↦ ‖rHat ω (x, u) - r (x, u)‖)) P) →
          ∀ {m n : ℕ}, 2 ≤ m → n + 1 = (m + 1) * hS2_fin.toFinset.card →
            (∀ u : S2, ∫ ω, supNorm (fun x : S1 ↦ ‖rHat ω (x, u) - r (x, u)‖) ∂P ≤
              C_u u * (Real.log (m : ℝ) / (m : ℝ)) ^ (s / (1 + 2 * s))) →
            ∀ {γn : Ω → S1 → S2} (hγ_meas : ∀ ω, Measurable (γn ω)),
              (∀ᵐ ω ∂P, ∀ (hrc : Continuous (rHat ω)) (x : S1),
                discountedValue c (projAdditiveKernel hS1ne hS1.isClosed hS1conv (rHat ω)
                  hrc.measurable (TauCeti.Probability.empiricalMeasure (projResidualSample r
                    (rHat ω) (fun i ↦ Xtilde i ω) (fun i ↦ Utilde i ω) (fun i ↦ Wtilde i ω)) n :
                    Measure (EuclideanSpace ℝ (Fin d1))))
                  β (stationaryPolicy (γn ω) (hγ_meas ω)) x =
                optDiscountedValue c (projAdditiveKernel hS1ne hS1.isClosed hS1conv (rHat ω)
                  hrc.measurable (TauCeti.Probability.empiricalMeasure (projResidualSample r
                    (rHat ω) (fun i ↦ Xtilde i ω) (fun i ↦ Utilde i ω) (fun i ↦ Wtilde i ω)) n :
                    Measure (EuclideanSpace ℝ (Fin d1)))) β x) →
              AEStronglyMeasurable (fun ω ↦ supNorm (fun x : S1 ↦
                discountedValue c (projAdditiveKernel hS1ne hS1.isClosed hS1conv r
                  (measurable_of_dist_le_mul_add hr_lip_xu) μ)
                  β (stationaryPolicy (γn ω) (hγ_meas ω)) x -
                optDiscountedValue c (projAdditiveKernel hS1ne hS1.isClosed hS1conv r
                  (measurable_of_dist_le_mul_add hr_lip_xu) μ) β x)) P →
              Integrable (fun ω ↦ supNorm (fun x : S1 ↦
                discountedValue c (projAdditiveKernel hS1ne hS1.isClosed hS1conv r
                  (measurable_of_dist_le_mul_add hr_lip_xu) μ)
                  β (stationaryPolicy (γn ω) (hγ_meas ω)) x -
                optDiscountedValue c (projAdditiveKernel hS1ne hS1.isClosed hS1conv r
                  (measurable_of_dist_le_mul_add hr_lip_xu) μ) β x)) P ∧
              ∫ ω, supNorm (fun x : S1 ↦
                discountedValue c (projAdditiveKernel hS1ne hS1.isClosed hS1conv r
                  (measurable_of_dist_le_mul_add hr_lip_xu) μ)
                  β (stationaryPolicy (γn ω) (hγ_meas ω)) x -
                optDiscountedValue c (projAdditiveKernel hS1ne hS1.isClosed hS1conv r
                  (measurable_of_dist_le_mul_add hr_lip_xu) μ) β x) ∂P ≤
                C * (Real.log (n : ℝ) / (n : ℝ)) ^ (s / (1 + 2 * s)) := by
  set α : ℝ := s / (1 + 2 * s)
  have hα_pos : 0 < α := div_pos hs (by linarith)
  set k : ℕ := hS2_fin.toFinset.card
  have hk_pos : 1 ≤ k := by
    obtain ⟨u₀, hu₀⟩ := hS2ne; exact Finset.one_le_card.mpr ⟨u₀, hS2_fin.mem_toFinset.mpr hu₀⟩
  set K_emp : ℝ := 2 * empiricalProcConst
    (euclideanPolyCoverK (Metric.diam S1) (Metric.diam S2)) (euclideanPolyCoverL d1 d2)
  have hK_pos : 0 < K_emp := mul_pos two_pos
    (empiricalProcConst_pos (one_le_euclideanPolyCoverK _ _) (one_le_euclideanPolyCoverL _ _))
  set Csum : ℝ := ∑ u ∈ hS2_fin.toFinset.attach, C_u ⟨u.1, hS2_fin.mem_toFinset.mp u.2⟩
  have hCsum_nn : 0 ≤ Csum := Finset.sum_nonneg fun u _ ↦ hC_u _
  have h1β_pos : 0 < 1 - β := sub_pos.mpr hβ1
  have h1βL_pos : 0 < 1 - β * (Lrx : ℝ) := sub_pos.mpr hcontr
  set B_np : ℝ := K_emp * (β / (1 - β) ^ 2) *
    ((supNorm c / (1 - β) + ((Lrxu : ℝ) * (Lc : ℝ)) / (1 - β * (Lrx : ℝ))) * 2 +
      ((Lc : ℝ) / (1 - β * (Lrx : ℝ))) * (Csum * (2 * (k : ℝ)) ^ α))
  have hB_np_nn : 0 ≤ B_np := mul_nonneg (mul_nonneg hK_pos.le (by positivity))
    (add_nonneg (mul_nonneg (add_nonneg (div_nonneg (supNorm_nonneg c) h1β_pos.le)
      (div_nonneg (mul_nonneg Lrxu.coe_nonneg Lc.coe_nonneg) h1βL_pos.le)) zero_le_two)
      (mul_nonneg (div_nonneg Lc.coe_nonneg h1βL_pos.le)
        (mul_nonneg hCsum_nn (Real.rpow_nonneg (by positivity) _))))
  refine ⟨1 + B_np, by linarith, ?_⟩
  intro Ω _ P _ μ _ Wtilde hW_meas hW_indep hW_law Xtilde Utilde rHat hrHat_cont hslice_int
    m n hm hnm hslice_rate γn hγ_meas hγ_opt hloss_meas
  have hmn : m ≤ n := by
    have h1 : m + 1 ≤ (m + 1) * k := Nat.le_mul_of_pos_right (m + 1) (by omega); omega
  have hn2 : 2 ≤ n := le_trans hm hmn
  obtain ⟨herr_int, herr_sum⟩ := integral_supNorm_le_sum_of_finite_actions hS1 hS2_fin hS2ne
    (continuous_of_dist_le_mul_add hr_lip_xu) hrHat_cont hslice_int
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlogm_nn : 0 ≤ Real.log (m : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ m))
  have hlogn_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
  have hn_le_2km : (n : ℝ) ≤ 2 * (k : ℝ) * (m : ℝ) := by
    have hnat : n + 1 ≤ 2 * m * k := by rw [hnm]; exact Nat.mul_le_mul_right k (by omega)
    have hcast : (n : ℝ) + 1 ≤ 2 * (m : ℝ) * (k : ℝ) := by exact_mod_cast hnat
    linarith
  have hratio_le : Real.log (m : ℝ) / (m : ℝ) ≤ (2 * (k : ℝ)) * (Real.log (n : ℝ) / (n : ℝ)) := by
    rw [div_le_iff₀ hm_pos, show (2 * (k : ℝ)) * (Real.log (n : ℝ) / (n : ℝ)) * (m : ℝ) =
      Real.log (n : ℝ) * (2 * (k : ℝ) * (m : ℝ)) / (n : ℝ) by ring, le_div_iff₀ hn_pos]
    exact mul_le_mul (Real.log_le_log hm_pos (by exact_mod_cast hmn)) hn_le_2km hn_pos.le hlogn_nn
  have hrpow_m_le : (Real.log (m : ℝ) / (m : ℝ)) ^ α ≤
      (2 * (k : ℝ)) ^ α * (Real.log (n : ℝ) / (n : ℝ)) ^ α := by
    rw [← Real.mul_rpow (by positivity) (div_nonneg hlogn_nn hn_pos.le)]
    exact Real.rpow_le_rpow (div_nonneg hlogm_nn hm_pos.le) hratio_le hα_pos.le
  have herr_le : ∫ ω, supNorm (fun p : S1 × S2 ↦ ‖rHat ω p - r p‖) ∂P ≤
      Csum * (2 * (k : ℝ)) ^ α * (Real.log (n : ℝ) / (n : ℝ)) ^ α := by
    calc ∫ ω, supNorm (fun p : S1 × S2 ↦ ‖rHat ω p - r p‖) ∂P
        ≤ ∑ u ∈ hS2_fin.toFinset.attach, ∫ ω, supNorm (fun x : S1 ↦
            ‖rHat ω (x, ⟨u.1, hS2_fin.mem_toFinset.mp u.2⟩) -
              r (x, ⟨u.1, hS2_fin.mem_toFinset.mp u.2⟩)‖) ∂P := herr_sum
      _ ≤ ∑ u ∈ hS2_fin.toFinset.attach,
            C_u ⟨u.1, hS2_fin.mem_toFinset.mp u.2⟩ * (Real.log (m : ℝ) / (m : ℝ)) ^ α :=
          Finset.sum_le_sum fun u _ ↦ hslice_rate ⟨u.1, hS2_fin.mem_toFinset.mp u.2⟩
      _ = Csum * (Real.log (m : ℝ) / (m : ℝ)) ^ α := (Finset.sum_mul _ _ _).symm
      _ ≤ Csum * ((2 * (k : ℝ)) ^ α * (Real.log (n : ℝ) / (n : ℝ)) ^ α) :=
          mul_le_mul_of_nonneg_left hrpow_m_le hCsum_nn
      _ = Csum * (2 * (k : ℝ)) ^ α * (Real.log (n : ℝ) / (n : ℝ)) ^ α := by ring
  obtain ⟨hint, hbd⟩ := model_noise_both_learned_aux hS1 hS1conv hS1ne hS2_fin.isCompact hS2ne
    hW_meas hW_indep hW_law Xtilde Utilde (measurable_of_dist_le_mul_add hr_lip_xu) hr_lip_x
    hr_lip_xu hrHat_cont herr_int hc_nonneg hc_cont hc_lip_x hβ0 hβ1 hcontr (by omega) hγ_meas
    hγ_opt hloss_meas
  have hterm1 := mul_le_mul_of_nonneg_left (rpow_neg_half_le_two_mul_log_div_rpow hs hn2)
    (add_nonneg (div_nonneg (supNorm_nonneg c) h1β_pos.le)
      (div_nonneg (mul_nonneg Lrxu.coe_nonneg Lc.coe_nonneg) h1βL_pos.le))
  have hterm2 := mul_le_mul_of_nonneg_left herr_le (div_nonneg Lc.coe_nonneg h1βL_pos.le)
  refine ⟨hint, ?_⟩
  calc _ ≤ _ := hbd
    _ ≤ B_np * (Real.log (n : ℝ) / (n : ℝ)) ^ α :=
        (mul_le_mul_of_nonneg_left (add_le_add hterm1 hterm2)
          (mul_nonneg hK_pos.le (by positivity))).trans_eq (by simp only [B_np, α]; ring)
    _ ≤ (1 + B_np) * (Real.log (n : ℝ) / (n : ℝ)) ^ α :=
        mul_le_mul_of_nonneg_right (by linarith)
          (Real.rpow_nonneg (div_nonneg hlogn_nn hn_pos.le) _)

end ExampleFiniteActionNonparametric

end Papers.arxiv_2410_14116
