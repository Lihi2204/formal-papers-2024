module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Haojie Hou, Xicheng Zhang, "Heat kernel
   estimates for nonlocal kinetic operators", arXiv:2410.18614,
   https://arxiv.org/abs/2410.18614. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2410_18614/README.md.
-/

public import Papers.arxiv_2410_18614.SmallJumpBands

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Probability.BorelCantelli
import TauCeti.Probability.Distributions.CompoundPoisson.Transforms
import TauCeti.Probability.PointProcess.Poisson.Independence

/-!
# Pathwise Uniform Convergence and Canonical Small-Jump Lévy Process

Canonical pathwise construction of the $\mathbb{R}^d$-valued compensated pure-jump Lévy process
$L_t^{(0)}$ on `Measure (ℝ × EuclideanSpace ℝ (Fin d))`, proving càdlàg regularity, joint
measurability, independent increments, exact `kineticLevyExponent` characteristic function, $L^2$
Itô isometry, and real exponential MGF upper bounds for Haojie Hou and Xicheng Zhang, *"Heat kernel
estimates for nonlocal kinetic operators"* (`arXiv:2410.18614`), proved in Lean with standard Lean
axioms.

## Main declarations

* **Good configuration set and pathwise càdlàg limit**: `smallJumpGoodSet`,
  `measurableSet_smallJumpGoodSet`, `ae_mem_smallJumpGoodSet`, `smallJumpLevyPath`,
  `tendstoUniformlyOn_prmVecCompTrunc`, `isCadlag_smallJumpLevyPath`,
  `measurable_smallJumpLevyPath`, `measurable_uncurry_smallJumpLevyPath`.
* **Independent increments and Lévy–Khintchine exponent**:
  `iIndepFun_smallJumpLevyPath_increments`, `hasCharExponent_smallJumpLevyPath`.
* **$L^2$ Itô isometry and real exponential MGF bound**:
  `integral_norm_sq_smallJumpLevyPath`, `integral_norm_sq_kineticPath_smallJumpLevyPath_le`,
  `integral_exp_inner_smallJumpLevyPath_le`.

## Source correspondence

* `Heat-Kernel-Estimate-11.18.tex`:
  * Section 1.3 & Section 2: small-jump velocity Lévy process $L_t^{(0)}$ and kinetic trajectory
    $Z_t^{(0)} = (\int_0^t L_s^{(0)}\,\mathrm{d}s, L_t^{(0)})$.
  * Proof of Lemma 2.5: exponential Laplace / MGF bound for
    compensated small jumps supported in the unit ball.
  * Proof of Lemma 2.6: compensated PRM Itô $L^2$ isometry
    $\mathbb{E}[\|L_t^{(0,1)}\|^2] = t \int \|x\|^2\,\nu_{0,1}(\mathrm{d}x)$ and second-moment
    bounds `\label{eq24}`–`\label{eq25}`.
-/

public section
noncomputable section

open Filter Function MeasureTheory Metric ProbabilityTheory Set
open TauCeti.Probability (IsPoissonRandomMeasure compoundPoissonMeasure)
open scoped ENNReal NNReal ProbabilityTheory RealInnerProductSpace Topology

namespace Papers.arxiv_2410_18614

open scoped Papers.arxiv_2410_18614

section SmallJumpLevyProcess

variable {d : ℕ}
local notation "Ed" => EuclideanSpace ℝ (Fin d)

/-- Good PRM configuration set where every dyadic shell has locally finite jump-norm sum and the
truncated small-jump partial sums are uniformly Cauchy across rational times on every $[0, N]$. -/
@[expose] def smallJumpGoodSet (ν : Measure Ed) : Set (Measure (ℝ × Ed)) :=
  {ω | (∀ k N : ℕ,
      ∫⁻ p in Ioc (0 : ℝ) N ×ˢ dyadicJumpShell k, ENNReal.ofReal ‖p.2‖ ∂ω < ∞) ∧
    (∀ N m : ℕ, ∃ K : ℕ, ∀ n₁ ≥ K, ∀ n₂ ≥ K, ∀ q : ℚ, (q : ℝ) ∈ Icc (0 : ℝ) N →
      ‖prmVecCompTrunc ν n₁ (q : ℝ) ω - prmVecCompTrunc ν n₂ (q : ℝ) ω‖ ≤ ((m : ℝ) + 1)⁻¹)}

theorem measurableSet_smallJumpGoodSet (ν : Measure Ed) :
    MeasurableSet (smallJumpGoodSet ν) := by
  have h1 : MeasurableSet {ω : Measure (ℝ × Ed) | ∀ k N : ℕ,
      ∫⁻ p in Ioc (0 : ℝ) N ×ˢ dyadicJumpShell k, ENNReal.ofReal ‖p.2‖ ∂ω < ∞} := by
    simp only [ofPred_forall]
    exact .iInter fun k ↦ .iInter fun N ↦ measurableSet_lt
      (measurable_prmLintegFun
        (ENNReal.measurable_ofReal.comp (continuous_norm.measurable.comp measurable_snd))
        ((measurableSet_Ioc : MeasurableSet (Ioc (0 : ℝ) N)).prod
          (measurableSet_dyadicJumpShell k))) measurable_const
  have h2 : MeasurableSet {ω : Measure (ℝ × Ed) | ∀ N m : ℕ, ∃ K : ℕ, ∀ n₁ ≥ K, ∀ n₂ ≥ K,
      ∀ q : ℚ, (q : ℝ) ∈ Icc (0 : ℝ) N →
        ‖prmVecCompTrunc ν n₁ (q : ℝ) ω - prmVecCompTrunc ν n₂ (q : ℝ) ω‖ ≤ ((m : ℝ) + 1)⁻¹} := by
    simp only [ofPred_forall, ofPred_exists]
    exact .iInter fun N ↦ .iInter fun m ↦ .iUnion fun K ↦ .iInter fun n₁ ↦ .iInter fun _ ↦
      .iInter fun n₂ ↦ .iInter fun _ ↦ .iInter fun q ↦ .iInter fun _ ↦
        measurableSet_le
          (continuous_norm.measurable.comp
            ((measurable_prmVecCompTrunc ν n₁ (q : ℝ)).sub
              (measurable_prmVecCompTrunc ν n₂ (q : ℝ))))
          measurable_const
  exact h1.inter h2

/-- Canonical càdlàg compensated pure-jump Lévy path $L_t^{(0)}$ on `Measure (ℝ × Ed)`, defined as
the uniform limit of `prmVecCompTrunc ν n t ω` on `smallJumpGoodSet ν` for $t \ge 0$ and `0`
otherwise. -/
@[expose] def smallJumpLevyPath (ν : Measure Ed) (t : ℝ) (ω : Measure (ℝ × Ed)) : Ed :=
  @ite _ (ω ∈ smallJumpGoodSet ν ∧ 0 ≤ t) (Classical.propDecidable _)
    (limUnder atTop fun n : ℕ ↦ prmVecCompTrunc ν n t ω) 0

theorem smallJumpLevyPath_def (ν : Measure Ed) (t : ℝ) (ω : Measure (ℝ × Ed)) :
    smallJumpLevyPath ν t ω =
      @ite _ (ω ∈ smallJumpGoodSet ν ∧ 0 ≤ t) (Classical.propDecidable _)
        (limUnder atTop fun n : ℕ ↦ prmVecCompTrunc ν n t ω) 0 := rfl

@[simp] theorem smallJumpLevyPath_zero (ν : Measure Ed) (ω : Measure (ℝ × Ed)) :
    smallJumpLevyPath ν 0 ω = 0 := by
  classical
  by_cases h : ω ∈ smallJumpGoodSet ν
  · simp [smallJumpLevyPath, h, tendsto_const_nhds.limUnder_eq]
  · simp [smallJumpLevyPath, h]

theorem smallJumpLevyPath_of_neg (ν : Measure Ed) {t : ℝ} (ht : t < 0)
    (ω : Measure (ℝ × Ed)) :
    smallJumpLevyPath ν t ω = 0 := by
  classical simp [smallJumpLevyPath, not_le.2 ht]

private lemma lintegral_trunc_lt_top_of_shells {ω : Measure (ℝ × Ed)}
    (hω1 : ∀ k N : ℕ, ∫⁻ p in Ioc (0 : ℝ) N ×ˢ dyadicJumpShell k, ENNReal.ofReal ‖p.2‖ ∂ω < ∞)
    (n N : ℕ) :
    ∫⁻ p in Ioc (0 : ℝ) N ×ˢ dyadicJumpTruncSet n, ENNReal.ofReal ‖p.2‖ ∂ω < ∞ := by
  induction n with
  | zero => simp [dyadicJumpTruncSet_zero]
  | succ n ih =>
    rw [dyadicJumpTruncSet_succ, prod_union,
      lintegral_union
        ((measurableSet_Ioc : MeasurableSet (Ioc (0 : ℝ) N)).prod
          (measurableSet_dyadicJumpShell n))
        (Set.disjoint_prod.2 (Or.inr (disjoint_dyadicJumpTruncSet_shell n)))]
    exact ENNReal.add_lt_top.2 ⟨ih, hω1 n N⟩

/-- Uniform convergence on `[0, N]` of `prmVecCompTrunc ν n · ω` to `smallJumpLevyPath ν · ω` for
every `ω ∈ smallJumpGoodSet ν`. -/
theorem tendstoUniformlyOn_prmVecCompTrunc {ν : Measure Ed} {ω : Measure (ℝ × Ed)}
    (hω : ω ∈ smallJumpGoodSet ν) (N : ℕ) :
    TendstoUniformlyOn (fun n t ↦ prmVecCompTrunc ν n t ω)
      (fun t ↦ smallJumpLevyPath ν t ω) atTop (Icc (0 : ℝ) N) := by
  have hunif_cauchy : ∀ m : ℕ, ∃ K : ℕ, ∀ n₁ ≥ K, ∀ n₂ ≥ K, ∀ t ∈ Icc (0 : ℝ) N,
      ‖prmVecCompTrunc ν n₁ t ω - prmVecCompTrunc ν n₂ t ω‖ ≤ ((m : ℝ) + 1)⁻¹ := by
    intro m
    obtain ⟨K, hK⟩ := hω.2 N m
    refine ⟨K, fun n₁ hn₁ n₂ hn₂ t ht ↦ ?_⟩
    rcases eq_or_lt_of_le ht.2 with rfl | htlt
    · exact hK n₁ hn₁ n₂ hn₂ (N : ℚ) ⟨by positivity, by simp⟩
    · by_contra hgt; push Not at hgt
      let tt : ℝ≥0 := ⟨t, ht.1⟩
      have hcad1 := isCadlag_prmVecCompBand_of_finite ν (measurableSet_dyadicJumpTruncSet n₁)
        (lintegral_trunc_lt_top_of_shells hω.1 n₁)
      have hcad2 := isCadlag_prmVecCompBand_of_finite ν (measurableSet_dyadicJumpTruncSet n₂)
        (lintegral_trunc_lt_top_of_shells hω.1 n₂)
      have hrc := (hcad1.sub hcad2).1 tt
      obtain ⟨δ, hδ, hδ_lt⟩ := Metric.tendsto_nhdsWithin_nhds.1 hrc
        (‖prmVecCompTrunc ν n₁ t ω - prmVecCompTrunc ν n₂ t ω‖ - ((m : ℝ) + 1)⁻¹)
        (sub_pos.2 hgt)
      obtain ⟨q, hqt, hqlt⟩ := exists_rat_btwn (lt_min (lt_add_of_pos_right t hδ) htlt)
      have hqN : (q : ℝ) ∈ Icc (0 : ℝ) N :=
        ⟨ht.1.trans hqt.le, (hqlt.trans_le (min_le_right _ _)).le⟩
      let qt : ℝ≥0 := ⟨(q : ℝ), hqN.1⟩
      have hqle := hK n₁ hn₁ n₂ hn₂ q hqN
      have hval := hδ_lt (NNReal.coe_lt_coe.1 (show (tt : ℝ) < (qt : ℝ) from hqt))
        (by rw [NNReal.dist_eq, show (qt : ℝ) = (q : ℝ) from rfl, show (tt : ℝ) = t from rfl,
              abs_of_pos (sub_pos.2 hqt)]
            linarith [hqlt.trans_le (min_le_left _ _)])
      rw [dist_eq_norm, norm_sub_rev] at hval
      dsimp only [Pi.sub_apply, tt, qt] at hval
      simp only [prmVecCompTrunc_def] at hval hqle hgt
      change ‖(prmVecCompBand ν (dyadicJumpTruncSet n₁) t ω -
            prmVecCompBand ν (dyadicJumpTruncSet n₂) t ω) -
          (prmVecCompBand ν (dyadicJumpTruncSet n₁) (q : ℝ) ω -
            prmVecCompBand ν (dyadicJumpTruncSet n₂) (q : ℝ) ω)‖ <
        ‖prmVecCompBand ν (dyadicJumpTruncSet n₁) t ω -
            prmVecCompBand ν (dyadicJumpTruncSet n₂) t ω‖ - ((m : ℝ) + 1)⁻¹ at hval
      have htri := norm_sub_norm_le
        (prmVecCompBand ν (dyadicJumpTruncSet n₁) t ω -
          prmVecCompBand ν (dyadicJumpTruncSet n₂) t ω)
        (prmVecCompBand ν (dyadicJumpTruncSet n₁) (q : ℝ) ω -
          prmVecCompBand ν (dyadicJumpTruncSet n₂) (q : ℝ) ω)
      linarith
  have hpt_tendsto : ∀ t ∈ Icc (0 : ℝ) N,
      Tendsto (fun n ↦ prmVecCompTrunc ν n t ω) atTop (𝓝 (smallJumpLevyPath ν t ω)) := by
    intro t ht
    have hcauchy : CauchySeq (fun n ↦ prmVecCompTrunc ν n t ω) := by
      rw [Metric.cauchySeq_iff]; intro ε hε
      obtain ⟨m, hm⟩ := exists_nat_one_div_lt hε
      obtain ⟨K, hK⟩ := hunif_cauchy m
      refine ⟨K, fun n₁ hn₁ n₂ hn₂ ↦ ?_⟩
      rw [dist_eq_norm]
      exact (hK n₁ hn₁ n₂ hn₂ t ht).trans_lt (by simpa [one_div] using hm)
    obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete hcauchy
    have heq : smallJumpLevyPath ν t ω = L := by
      classical simp [smallJumpLevyPath, hω, ht.1, hL.limUnder_eq]
    rwa [heq]
  rw [Metric.tendstoUniformlyOn_iff]; intro ε hε
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt (half_pos hε)
  obtain ⟨K, hK⟩ := hunif_cauchy m
  filter_upwards [eventually_ge_atTop K] with n hn t ht
  have hlim : dist (smallJumpLevyPath ν t ω) (prmVecCompTrunc ν n t ω) ≤ ((m : ℝ) + 1)⁻¹ :=
    le_of_tendsto ((hpt_tendsto t ht).dist tendsto_const_nhds)
      (eventually_atTop.2 ⟨K, fun n₁ hn₁ ↦ by
        rw [dist_eq_norm]; exact hK n₁ hn₁ n hn t ht⟩)
  exact hlim.trans_lt (lt_trans (by simpa [one_div] using hm) (half_lt_self hε))

/-- Every sample path of `smallJumpLevyPath ν` is càdlàg on `ℝ≥0`. -/
theorem isCadlag_smallJumpLevyPath (ν : Measure Ed) (ω : Measure (ℝ × Ed)) :
    IsCadlag (fun t : ℝ≥0 ↦ smallJumpLevyPath ν (t : ℝ) ω) := by
  by_cases hω : ω ∈ smallJumpGoodSet ν
  · have hf : ∀ n : ℕ, IsCadlag (fun t : ℝ≥0 ↦ prmVecCompTrunc ν n (t : ℝ) ω) := fun n ↦
      isCadlag_prmVecCompBand_of_finite ν (measurableSet_dyadicJumpTruncSet n)
        (lintegral_trunc_lt_top_of_shells hω.1 n)
    have hunif := tendstoUniformlyOn_prmVecCompTrunc hω
    refine ⟨fun t ↦ ?_, fun t ↦ ?_⟩
    · obtain ⟨N, hN⟩ := exists_nat_gt (t : ℝ)
      rw [ContinuousWithinAt, Metric.tendsto_nhdsWithin_nhds]; intro ε hε
      obtain ⟨n, hn⟩ := (Metric.tendstoUniformlyOn_iff.1 (hunif N) (ε / 3) (by linarith)).exists
      obtain ⟨δ, hδ, hδ_lt⟩ := Metric.tendsto_nhdsWithin_nhds.1 ((hf n).1 t) (ε / 3) (by linarith)
      refine ⟨min δ ((N : ℝ) - t), lt_min hδ (sub_pos.2 hN), fun s (hs : t < s) hdist ↦ ?_⟩
      have hsN : (s : ℝ) ≤ N := by
        rw [NNReal.dist_eq, abs_of_pos (sub_pos.2 (NNReal.coe_lt_coe.2 hs))] at hdist
        linarith [lt_of_lt_of_le hdist (min_le_right _ _)]
      linarith [hn s ⟨s.2, hsN⟩, hn t ⟨t.2, hN.le⟩, hδ_lt hs (hdist.trans_le (min_le_left _ _)),
        dist_triangle (smallJumpLevyPath ν (s : ℝ) ω) (prmVecCompTrunc ν n (s : ℝ) ω)
          (smallJumpLevyPath ν (t : ℝ) ω),
        dist_triangle (prmVecCompTrunc ν n (s : ℝ) ω) (prmVecCompTrunc ν n (t : ℝ) ω)
          (smallJumpLevyPath ν (t : ℝ) ω),
        dist_comm (smallJumpLevyPath ν (s : ℝ) ω) (prmVecCompTrunc ν n (s : ℝ) ω),
        dist_comm (prmVecCompTrunc ν n (t : ℝ) ω) (smallJumpLevyPath ν (t : ℝ) ω)]
    · rcases eq_or_lt_of_le (zero_le (a := t)) with rfl | ht_pos
      · exact ⟨0, by rw [nhdsWithin, show Iio (0 : ℝ≥0) = ∅ by ext s; simp]; simp⟩
      · obtain ⟨N, hN⟩ := exists_nat_ge (t : ℝ)
        let l_seq : ℕ → Ed := fun n ↦ Classical.choose ((hf n).2 t)
        have hl_seq : ∀ n : ℕ, Tendsto (fun s : ℝ≥0 ↦ prmVecCompTrunc ν n (s : ℝ) ω)
            (𝓝[<] t) (𝓝 (l_seq n)) := fun n ↦ Classical.choose_spec ((hf n).2 t)
        have hcauchy : CauchySeq l_seq := by
          rw [Metric.cauchySeq_iff]; intro ε hε
          obtain ⟨M, hM⟩ := eventually_atTop.1
            (Metric.tendstoUniformlyOn_iff.1 (hunif N) (ε / 4) (by linarith))
          refine ⟨M, fun m hm n hn ↦ ?_⟩
          have hne_nhds : (𝓝[<] t).NeBot := by
            rw [nhdsWithin_neBot]
            intro U hU
            obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 hU
            let s : ℝ≥0 := ⟨(t : ℝ) - min (δ / 2) ((t : ℝ) / 2), by
              have ht_real : (0 : ℝ) < (t : ℝ) := NNReal.coe_pos.2 ht_pos
              linarith [min_le_right (δ / 2) ((t : ℝ) / 2)]⟩
            have hst : s < t := NNReal.coe_lt_coe.1 (by
              have ht_real : (0 : ℝ) < (t : ℝ) := NNReal.coe_pos.2 ht_pos
              change (t : ℝ) - min (δ / 2) ((t : ℝ) / 2) < (t : ℝ)
              linarith [lt_min (half_pos hδ) (half_pos ht_real)])
            refine ⟨s, hball ?_, hst⟩
            rw [Metric.mem_ball, NNReal.dist_eq,
              abs_of_neg (sub_neg.2 (NNReal.coe_lt_coe.2 hst))]
            change -((t : ℝ) - min (δ / 2) ((t : ℝ) / 2) - (t : ℝ)) < δ
            linarith [min_le_left (δ / 2) ((t : ℝ) / 2)]
          obtain ⟨s, hs_lt, hsm, hsn⟩ := Filter.nonempty_of_mem (Filter.inter_mem
            (self_mem_nhdsWithin : Iio t ∈ 𝓝[<] t)
            (Filter.inter_mem
              ((hl_seq m).eventually (Metric.ball_mem_nhds _ (by linarith : 0 < ε / 4)))
              ((hl_seq n).eventually (Metric.ball_mem_nhds _ (by linarith : 0 < ε / 4)))))
          have hsN : (s : ℝ) ∈ Icc (0 : ℝ) N :=
            ⟨s.2, (NNReal.coe_lt_coe.2 hs_lt).le.trans hN⟩
          have hsm' : dist (prmVecCompTrunc ν m (s : ℝ) ω) (l_seq m) < ε / 4 := hsm
          have hsn' : dist (prmVecCompTrunc ν n (s : ℝ) ω) (l_seq n) < ε / 4 := hsn
          linarith [hM m hm (s : ℝ) hsN, hM n hn (s : ℝ) hsN, hsm', hsn',
            dist_triangle (l_seq m) (prmVecCompTrunc ν m (s : ℝ) ω) (l_seq n),
            dist_triangle (prmVecCompTrunc ν m (s : ℝ) ω)
              (smallJumpLevyPath ν (s : ℝ) ω) (l_seq n),
            dist_triangle (smallJumpLevyPath ν (s : ℝ) ω)
              (prmVecCompTrunc ν n (s : ℝ) ω) (l_seq n),
            dist_comm (l_seq m) (prmVecCompTrunc ν m (s : ℝ) ω),
            dist_comm (prmVecCompTrunc ν m (s : ℝ) ω) (smallJumpLevyPath ν (s : ℝ) ω)]
        obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete hcauchy
        refine ⟨L, Metric.tendsto_nhdsWithin_nhds.2 fun ε hε ↦ ?_⟩
        obtain ⟨n, hn1, hn2⟩ := ((Metric.tendstoUniformlyOn_iff.1 (hunif N)
            (ε / 3) (by linarith)).and
          (hL.eventually (Metric.ball_mem_nhds L (by linarith : 0 < ε / 3)))).exists
        obtain ⟨δ, hδ, hδ_lt⟩ := Metric.tendsto_nhdsWithin_nhds.1 (hl_seq n) (ε / 3) (by linarith)
        refine ⟨δ, hδ, fun s (hs : s < t) hdist ↦ ?_⟩
        have hsN : (s : ℝ) ∈ Icc (0 : ℝ) N := ⟨s.2, (NNReal.coe_lt_coe.2 hs).le.trans hN⟩
        linarith [hn1 (s : ℝ) hsN, hδ_lt hs hdist,
          dist_triangle (smallJumpLevyPath ν (s : ℝ) ω) (prmVecCompTrunc ν n (s : ℝ) ω) L,
          dist_triangle (prmVecCompTrunc ν n (s : ℝ) ω) (l_seq n) L]
  · rw [show (fun t : ℝ≥0 ↦ smallJumpLevyPath ν (t : ℝ) ω) = fun _ ↦ 0 from
      funext fun t ↦ by classical simp [smallJumpLevyPath, hω]]
    exact IsCadlag.const

/-- Pointwise Giry measurability of `smallJumpLevyPath ν t`. -/
theorem measurable_smallJumpLevyPath (ν : Measure Ed) (t : ℝ) :
    Measurable (smallJumpLevyPath ν t) := by
  by_cases ht : 0 ≤ t
  · rw [show smallJumpLevyPath ν t = (smallJumpGoodSet ν).indicator
        (fun ω ↦ limUnder atTop fun n : ℕ ↦ prmVecCompTrunc ν n t ω) from
      funext fun ω ↦ by
        classical
        by_cases hω : ω ∈ smallJumpGoodSet ν <;> simp [smallJumpLevyPath, hω, ht]]
    exact (StronglyMeasurable.limUnder fun n ↦
      (measurable_prmVecCompTrunc ν n t).stronglyMeasurable).measurable.indicator
      (measurableSet_smallJumpGoodSet ν)
  · rw [show smallJumpLevyPath ν t = fun _ ↦ 0 from
      funext fun ω ↦ smallJumpLevyPath_of_neg ν (not_le.1 ht) ω]
    exact measurable_const

/-- Joint measurability of `(t, ω) ↦ smallJumpLevyPath ν t ω` on `ℝ≥0 × Measure (ℝ × Ed)` via
right-continuous dyadic time approximation. -/
theorem measurable_uncurry_smallJumpLevyPath (ν : Measure Ed) :
    Measurable fun p : ℝ≥0 × Measure (ℝ × Ed) ↦ smallJumpLevyPath ν (p.1 : ℝ) p.2 := by
  let approx : ℕ → ℝ≥0 × Measure (ℝ × Ed) → Ed := fun k p ↦
    smallJumpLevyPath ν (((⌊(2 : ℝ) ^ k * (p.1 : ℝ)⌋₊ : ℝ) + 1) / (2 : ℝ) ^ k) p.2
  have hmeas_k : ∀ k : ℕ, Measurable (approx k) := by
    intro k
    let idx : ℝ≥0 × Measure (ℝ × Ed) → ℕ := fun p ↦ ⌊(2 : ℝ) ^ k * (p.1 : ℝ)⌋₊
    have hidx : Measurable idx :=
      (Nat.measurable_floor.comp
        (measurable_const.mul (NNReal.continuous_coe.measurable.comp measurable_fst)))
    let g_step : ℕ × Measure (ℝ × Ed) → Ed :=
      fun q ↦ smallJumpLevyPath ν (((q.1 : ℝ) + 1) / (2 : ℝ) ^ k) q.2
    have hg_meas : Measurable g_step :=
      measurable_from_prod_countable_right fun m : ℕ ↦
        measurable_smallJumpLevyPath ν (((m : ℝ) + 1) / (2 : ℝ) ^ k)
    exact hg_meas.comp (hidx.prodMk measurable_snd)
  have htend : ∀ p : ℝ≥0 × Measure (ℝ × Ed),
      Tendsto (fun k ↦ approx k p) atTop (𝓝 (smallJumpLevyPath ν (p.1 : ℝ) p.2)) := by
    rintro ⟨t, ω⟩
    have hcad := (isCadlag_smallJumpLevyPath ν ω).1 t
    let tk : ℕ → ℝ≥0 := fun k ↦
      ⟨((⌊(2 : ℝ) ^ k * (t : ℝ)⌋₊ : ℝ) + 1) / (2 : ℝ) ^ k, by positivity⟩
    have hgt : ∀ k : ℕ, t < tk k := by
      intro k
      rw [← NNReal.coe_lt_coe]
      change (t : ℝ) < ((⌊(2 : ℝ) ^ k * (t : ℝ)⌋₊ : ℝ) + 1) / (2 : ℝ) ^ k
      have hpos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
      rw [lt_div_iff₀ hpos, mul_comm (t : ℝ)]
      exact Nat.lt_floor_add_one _
    have hlim_t : Tendsto tk atTop (𝓝 t) := by
      rw [Metric.tendsto_atTop]; intro ε hε
      have htend0 : Tendsto (fun k : ℕ ↦ (2 : ℝ)⁻¹ ^ k) atTop (𝓝 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
      obtain ⟨K, hK⟩ := eventually_atTop.1 (htend0.eventually (Iio_mem_nhds hε))
      refine ⟨K, fun k hk ↦ ?_⟩
      rw [NNReal.dist_eq, abs_of_pos (sub_pos.2 (NNReal.coe_lt_coe.2 (hgt k)))]
      change ((⌊(2 : ℝ) ^ k * (t : ℝ)⌋₊ : ℝ) + 1) / (2 : ℝ) ^ k - (t : ℝ) < ε
      have hpos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
      have hfl : (⌊(2 : ℝ) ^ k * (t : ℝ)⌋₊ : ℝ) ≤ (2 : ℝ) ^ k * (t : ℝ) :=
        Nat.floor_le (by positivity)
      have hle : ((⌊(2 : ℝ) ^ k * (t : ℝ)⌋₊ : ℝ) + 1) / (2 : ℝ) ^ k - (t : ℝ) ≤
          (2 : ℝ)⁻¹ ^ k := by
        rw [inv_pow]
        field_simp [hpos.ne']
        linarith
      exact hle.trans_lt (by simpa using hK k hk)
    exact hcad.tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within (s := Ioi t) tk
        hlim_t (Eventually.of_forall hgt))
  exact measurable_of_tendsto_metrizable hmeas_k (tendsto_pi_nhds.2 htend)

private lemma integrableOn_shell_aux {ν : Measure Ed} (hν : IsLevyMeasure ν)
    (hsupp : ν (closedBall (0 : Ed) 1)ᶜ = 0) {B : Set Ed} (hB : MeasurableSet B)
    (hBsub : B ⊆ closedBall (0 : Ed) 1) (hBfin : ν B < ∞) :
    IntegrableOn (fun x : Ed ↦ ‖x‖) B ν ∧
      IntegrableOn (fun x : Ed ↦ x) B ν ∧
      IntegrableOn (fun x : Ed ↦ ‖x‖ ^ 2) B ν := by
  have : IsFiniteMeasure (ν.restrict B) := isFiniteMeasure_restrict.2 hBfin.ne
  have hnorm : IntegrableOn (fun x : Ed ↦ ‖x‖) B ν :=
    Integrable.of_bound continuous_norm.measurable.aestronglyMeasurable 1
      ((ae_restrict_iff' hB).2 (ae_of_all _ fun x hx ↦ by
        rw [Real.norm_of_nonneg (norm_nonneg x)]
        simpa [Metric.mem_closedBall, dist_zero_right] using hBsub hx))
  have hid : IntegrableOn (fun x : Ed ↦ x) B ν :=
    Integrable.of_bound measurable_id.aestronglyMeasurable 1
      ((ae_restrict_iff' hB).2 (ae_of_all _ fun x hx ↦ by
        simpa [Metric.mem_closedBall, dist_zero_right] using hBsub hx))
  exact ⟨hnorm, hid, (integrable_norm_sq_of_isLevyMeasure_closedBall hν hsupp).integrableOn⟩

private lemma prmVecCompTrunc_eq_sum_shells {ν : Measure Ed} (hν : IsLevyMeasure ν)
    (hsupp : ν (closedBall (0 : Ed) 1)ᶜ = 0) {ω : Measure (ℝ × Ed)}
    (hω1 : ∀ k N : ℕ, ∫⁻ p in Ioc (0 : ℝ) N ×ˢ dyadicJumpShell k, ENNReal.ofReal ‖p.2‖ ∂ω < ∞)
    {t : ℝ} (ht : 0 ≤ t) (n : ℕ) :
    prmVecCompTrunc ν n t ω =
      ∑ k ∈ Finset.range n, prmVecCompBand ν (dyadicJumpShell k) t ω := by
  obtain ⟨N, hN⟩ := exists_nat_ge t
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ← ih]
    ext i
    have hfin_tr := prmNormLinteg_ne_top_of_le hN (lintegral_trunc_lt_top_of_shells hω1 n N)
    have hfin_sh := prmNormLinteg_ne_top_of_le hN (hω1 n N)
    have hpart_tr := prmPartLinteg_ne_top_of_norm hfin_tr i
    have hpart_sh := prmPartLinteg_ne_top_of_norm hfin_sh i
    have hdisj : Disjoint (Ioc 0 t ×ˢ dyadicJumpTruncSet (d := d) n)
        (Ioc 0 t ×ˢ dyadicJumpShell n) :=
      Set.disjoint_prod.2 (Or.inr (disjoint_dyadicJumpTruncSet_shell n))
    have hunion : Ioc 0 t ×ˢ dyadicJumpTruncSet (d := d) (n + 1) =
        (Ioc 0 t ×ˢ dyadicJumpTruncSet n) ∪ (Ioc 0 t ×ˢ dyadicJumpShell n) := by
      rw [dyadicJumpTruncSet_succ, prod_union]
    have hpos_add : prmCoordPos (Ioc 0 t ×ˢ dyadicJumpTruncSet (n + 1)) i ω =
        prmCoordPos (Ioc 0 t ×ˢ dyadicJumpTruncSet n) i ω +
          prmCoordPos (Ioc 0 t ×ˢ dyadicJumpShell n) i ω := by
      simp only [prmCoordPos_def]
      rw [hunion, lintegral_union
          ((measurableSet_Ioc : MeasurableSet (Ioc 0 t)).prod (measurableSet_dyadicJumpShell n))
          hdisj,
        ENNReal.toReal_add hpart_tr.1 hpart_sh.1]
    have hneg_add : prmCoordNeg (Ioc 0 t ×ˢ dyadicJumpTruncSet (n + 1)) i ω =
        prmCoordNeg (Ioc 0 t ×ˢ dyadicJumpTruncSet n) i ω +
          prmCoordNeg (Ioc 0 t ×ˢ dyadicJumpShell n) i ω := by
      simp only [prmCoordNeg_def]
      rw [hunion, lintegral_union
          ((measurableSet_Ioc : MeasurableSet (Ioc 0 t)).prod (measurableSet_dyadicJumpShell n))
          hdisj,
        ENNReal.toReal_add hpart_tr.2 hpart_sh.2]
    have hint_union : ∫ x in dyadicJumpTruncSet (n + 1), x ∂ν =
        (∫ x in dyadicJumpTruncSet n, x ∂ν) + ∫ x in dyadicJumpShell n, x ∂ν := by
      rw [dyadicJumpTruncSet_succ]
      exact setIntegral_union (disjoint_dyadicJumpTruncSet_shell n)
        (measurableSet_dyadicJumpShell n)
        (integrableOn_shell_aux hν hsupp (measurableSet_dyadicJumpTruncSet n)
          (dyadicJumpTruncSet_subset_closedBall n) (measure_dyadicJumpTruncSet_lt_top hν n)).2.1
        (integrableOn_shell_aux hν hsupp (measurableSet_dyadicJumpShell n)
          (dyadicJumpShell_subset_closedBall n) (measure_dyadicJumpShell_lt_top hν n)).2.1
    simp only [prmVecCompTrunc_def, prmVecCompBand_def, ht, ↓reduceIte, PiLp.add_apply,
      PiLp.sub_apply, PiLp.smul_apply, prmVecSum_apply, prmCoordSum_def, hpos_add, hneg_add,
      hint_union, smul_eq_mul]
    ring

/-- **Doob + Borel–Cantelli almost-sure uniform convergence**: under geometric dyadic-shell
second-moment decay, `smallJumpGoodSet ν` has full probability under `smallJumpPrmLaw ν`. -/
theorem ae_mem_smallJumpGoodSet {ν : Measure Ed} [SigmaFinite ν]
    (hν : IsLevyMeasure ν) (hsupp : ν (closedBall (0 : Ed) 1)ᶜ = 0)
    {C_ν δ : ℝ} (hC_ν : 0 ≤ C_ν) (hδ : 0 < δ)
    (hshell : ∀ k : ℕ, ∫ x in dyadicJumpShell k, ‖x‖ ^ 2 ∂ν ≤ C_ν * ((2 : ℝ)⁻¹ ^ k) ^ δ) :
    ∀ᵐ ω ∂smallJumpPrmLaw ν, ω ∈ smallJumpGoodSet ν := by
  let P := smallJumpPrmLaw ν
  have h1 : ∀ᵐ ω ∂P, ∀ k N : ℕ,
      ∫⁻ p in Ioc (0 : ℝ) N ×ˢ dyadicJumpShell k, ENNReal.ofReal ‖p.2‖ ∂ω < ∞ :=
    ae_all_iff.2 fun k ↦ ae_finite_prmNormBand (measurableSet_dyadicJumpShell k)
      (integrableOn_shell_aux hν hsupp (measurableSet_dyadicJumpShell k)
        (dyadicJumpShell_subset_closedBall k) (measure_dyadicJumpShell_lt_top hν k)).1
  let η : ℕ → ℝ := fun k ↦ ((2 : ℝ)⁻¹ ^ (δ / 4)) ^ k
  have hη_pos : ∀ k : ℕ, 0 < η k := fun k ↦ by dsimp [η]; positivity
  have hr_lt1 : (2 : ℝ)⁻¹ ^ (δ / 4) < 1 :=
    Real.rpow_lt_one (by norm_num) (by norm_num) (by linarith)
  have hη_sum : Summable η := summable_geometric_of_lt_one (by positivity) hr_lt1
  have hshell_ae : ∀ᵐ ω ∂P, ∀ N : ℕ, ∃ K : ℕ, ∀ k ≥ K, ∀ q : ℚ, (q : ℝ) ∈ Icc (0 : ℝ) N →
      ‖prmVecCompBand ν (dyadicJumpShell k) (q : ℝ) ω‖ ≤ Real.sqrt d * η k := by
    rw [ae_all_iff]; intro N
    by_cases hd0 : d = 0
    · refine ae_of_all _ fun ω ↦ ⟨0, fun k _ q _ ↦ ?_⟩
      have hv0 : prmVecCompBand ν (dyadicJumpShell k) (q : ℝ) ω = 0 := by
        ext i; exact Fin.elim0 (hd0 ▸ i)
      simp [hv0, hd0]
    · have hd_pos : 0 < (d : ℝ) := Nat.cast_pos.2 (Nat.pos_of_ne_zero hd0)
      let E (k : ℕ) : Set (Measure (ℝ × Ed)) := {ω | ∃ q : ℚ, (q : ℝ) ∈ Icc (0 : ℝ) N ∧
        Real.sqrt d * η k < ‖prmVecCompBand ν (dyadicJumpShell k) (q : ℝ) ω‖}
      have hEk_le : ∀ k : ℕ, P (E k) ≤
          ENNReal.ofReal (((N : ℝ) * C_ν) * (((2 : ℝ)⁻¹ ^ (δ / 2)) ^ k)) := by
        intro k
        have hsub : E k ⊆ ⋃ i : Fin d, {ω | ∃ t : ℝ≥0, t ≤ (N : ℝ≥0) ∧
            η k < |prmVecCompBand ν (dyadicJumpShell k) (t : ℝ) ω i|} := by
          intro ω ⟨q, hq, hgt⟩
          have hnorm_sq : (Real.sqrt d * η k) ^ 2 <
              ∑ i : Fin d, (prmVecCompBand ν (dyadicJumpShell k) (q : ℝ) ω i) ^ 2 := by
            have h1' : (Real.sqrt d * η k) ^ 2 <
                ‖prmVecCompBand ν (dyadicJumpShell k) (q : ℝ) ω‖ ^ 2 :=
              pow_lt_pow_left₀ hgt (by positivity) two_ne_zero
            rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply] at h1'
            simpa only [RCLike.inner_apply, conj_trivial, ← sq] using h1'
          rw [mul_pow, Real.sq_sqrt hd_pos.le] at hnorm_sq
          have hex : ∃ i ∈ (Finset.univ : Finset (Fin d)),
              (η k) ^ 2 < (prmVecCompBand ν (dyadicJumpShell k) (q : ℝ) ω i) ^ 2 := by
            by_contra hall; push Not at hall
            have hsum_le : ∑ i : Fin d,
                (prmVecCompBand ν (dyadicJumpShell k) (q : ℝ) ω i) ^ 2 ≤ d * (η k) ^ 2 := by
              simpa using Finset.sum_le_sum hall
            linarith
          obtain ⟨i, _, hi⟩ := hex
          refine mem_iUnion.2 ⟨i, ⟨(q : ℝ), hq.1⟩, hq.2, ?_⟩
          by_contra hle; push Not at hle
          change |prmVecCompBand ν (dyadicJumpShell k) (q : ℝ) ω i| ≤ η k at hle
          nlinarith [(abs_le.1 hle).1, (abs_le.1 hle).2, hη_pos k]
        have haux := integrableOn_shell_aux hν hsupp (measurableSet_dyadicJumpShell k)
          (dyadicJumpShell_subset_closedBall k) (measure_dyadicJumpShell_lt_top hν k)
        calc P (E k)
            ≤ ∑ i : Fin d, P {ω | ∃ t : ℝ≥0, t ≤ (N : ℝ≥0) ∧
                η k < |prmVecCompBand ν (dyadicJumpShell k) (t : ℝ) ω i|} :=
              (measure_mono hsub).trans (measure_iUnion_fintype_le P _)
          _ ≤ ∑ i : Fin d, ENNReal.ofReal
                (((N : ℝ) * ∫ x in dyadicJumpShell k, (x i) ^ 2 ∂ν) / (η k) ^ 2) :=
              Finset.sum_le_sum fun i _ ↦ doob_prmCoordCompBand (measurableSet_dyadicJumpShell k)
                (measure_dyadicJumpShell_lt_top hν k) haux.1 haux.2.1 haux.2.2 i (N : ℝ≥0)
                (hη_pos k)
          _ = ENNReal.ofReal
                (((N : ℝ) * ∑ i : Fin d, ∫ x in dyadicJumpShell k, (x i) ^ 2 ∂ν) / (η k) ^ 2) := by
              rw [← ENNReal.ofReal_sum_of_nonneg fun i _ ↦
                div_nonneg (mul_nonneg (Nat.cast_nonneg N)
                  (integral_nonneg fun _ ↦ sq_nonneg _)) (sq_nonneg _)]
              congr 1
              rw [Finset.mul_sum, Finset.sum_div]
          _ ≤ ENNReal.ofReal (((N : ℝ) * C_ν) * (((2 : ℝ)⁻¹ ^ (δ / 2)) ^ k)) := by
              refine ENNReal.ofReal_le_ofReal ?_
              have hsum_int : (∑ i : Fin d, ∫ x in dyadicJumpShell k, (x i) ^ 2 ∂ν) =
                  ∫ x in dyadicJumpShell k, ‖x‖ ^ 2 ∂ν := by
                have : IsFiniteMeasure (ν.restrict (dyadicJumpShell k)) :=
                  isFiniteMeasure_restrict.2 (measure_dyadicJumpShell_lt_top hν k).ne
                rw [← integral_finsetSum Finset.univ fun i _ ↦ by
                  let Li : Ed →L[ℝ] ℝ := EuclideanSpace.proj i
                  exact (show MemLp (fun x : Ed ↦ x i) 2 _ from Li.comp_memLp'
                    ((memLp_two_iff_integrable_sq_norm aestronglyMeasurable_id).2
                      haux.2.2)).integrable_sq]
                refine setIntegral_congr_fun (measurableSet_dyadicJumpShell k) fun x _ ↦ ?_
                rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply]
                exact Finset.sum_congr rfl fun i _ ↦ by simp [sq]
              rw [hsum_int]
              have hden : (η k) ^ 2 = ((2 : ℝ)⁻¹ ^ k) ^ (δ / 2) := by
                dsimp [η]
                rw [← Real.rpow_natCast ((2 : ℝ)⁻¹ ^ (δ / 4)) k, ← Real.rpow_two,
                  ← Real.rpow_mul (by positivity), ← Real.rpow_mul (by norm_num),
                  ← Real.rpow_natCast (2 : ℝ)⁻¹ k, ← Real.rpow_mul (by norm_num)]
                congr 1; ring
              have hratio : ((2 : ℝ)⁻¹ ^ k) ^ δ / ((2 : ℝ)⁻¹ ^ k) ^ (δ / 2) =
                  ((2 : ℝ)⁻¹ ^ (δ / 2)) ^ k := by
                rw [← Real.rpow_sub (by positivity), show δ - δ / 2 = δ / 2 by ring,
                  ← Real.rpow_natCast (2 : ℝ)⁻¹ k, ← Real.rpow_mul (by norm_num),
                  ← Real.rpow_natCast ((2 : ℝ)⁻¹ ^ (δ / 2)) k, ← Real.rpow_mul (by norm_num)]
                congr 1; ring
              calc ((N : ℝ) * ∫ x in dyadicJumpShell k, ‖x‖ ^ 2 ∂ν) / (η k) ^ 2
                  ≤ ((N : ℝ) * (C_ν * ((2 : ℝ)⁻¹ ^ k) ^ δ)) / (η k) ^ 2 :=
                    div_le_div_of_nonneg_right
                      (mul_le_mul_of_nonneg_left (hshell k) (Nat.cast_nonneg N)) (sq_nonneg _)
                _ = ((N : ℝ) * C_ν) * (((2 : ℝ)⁻¹ ^ k) ^ δ / ((2 : ℝ)⁻¹ ^ k) ^ (δ / 2)) := by
                    rw [hden]; ring
                _ = ((N : ℝ) * C_ν) * (((2 : ℝ)⁻¹ ^ (δ / 2)) ^ k) := by rw [hratio]
      have hsum_ne : ∑' k : ℕ, P (E k) ≠ ∞ := by
        have hgeom : Summable fun k : ℕ ↦ ((N : ℝ) * C_ν) * (((2 : ℝ)⁻¹ ^ (δ / 2)) ^ k) :=
          (summable_geometric_of_lt_one (by positivity)
            (Real.rpow_lt_one (by norm_num) (by norm_num) (by linarith))).mul_left _
        refine ne_of_lt ((tsum_le_tsum hEk_le).trans_lt ?_)
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun k ↦ by positivity) hgeom]
        exact ENNReal.ofReal_lt_top
      filter_upwards [show ∀ᵐ ω ∂P, ω ∉ limsup E atTop by
        rw [ae_iff]; simpa only [Classical.not_not, Set.ofPred_mem_eq] using
          measure_limsup_atTop_eq_zero hsum_ne] with ω hω
      rw [mem_limsup_iff_frequently_mem, Filter.not_frequently, Filter.eventually_atTop] at hω
      obtain ⟨K, hK⟩ := hω
      exact ⟨K, fun k hk q hq ↦ not_lt.1 fun hgt ↦ hK k hk ⟨q, hq, hgt⟩⟩
  filter_upwards [h1, hshell_ae] with ω hω1 hω_sh
  refine ⟨hω1, fun N m ↦ ?_⟩
  have hsum_sc : Summable fun k : ℕ ↦ Real.sqrt d * η k := hη_sum.mul_left _
  have htail : Tendsto (fun K : ℕ ↦ ∑' j : ℕ, Real.sqrt d * η (K + j)) atTop (𝓝 0) := by
    have heq (K : ℕ) : (∑' j : ℕ, Real.sqrt d * η (K + j)) =
        (∑' k : ℕ, Real.sqrt d * η k) - ∑ k ∈ Finset.range K, Real.sqrt d * η k := by
      have := hsum_sc.sum_add_tsum_nat_add K
      have hc : (∑' j : ℕ, Real.sqrt d * η (K + j)) = ∑' j : ℕ, Real.sqrt d * η (j + K) :=
        tsum_congr fun j ↦ by rw [add_comm]
      linarith
    simpa [heq, sub_self] using
      (tendsto_const_nhds (x := ∑' k : ℕ, Real.sqrt d * η k)).sub hsum_sc.hasSum.tendsto_sum_nat
  obtain ⟨K₁, hK₁⟩ := hω_sh N
  obtain ⟨K₂, hK₂⟩ := eventually_atTop.1
    (htail.eventually (Iio_mem_nhds (by positivity : (0 : ℝ) < ((m : ℝ) + 1)⁻¹)))
  have hpair : ∀ a b : ℕ, max K₁ K₂ ≤ a → a ≤ b → ∀ q : ℚ, (q : ℝ) ∈ Icc (0 : ℝ) N →
      ‖prmVecCompTrunc ν b (q : ℝ) ω - prmVecCompTrunc ν a (q : ℝ) ω‖ ≤ ((m : ℝ) + 1)⁻¹ := by
    intro a b ha hab q hq
    have hb_eq : b = a + (b - a) := (Nat.add_sub_of_le hab).symm
    have hdiff : prmVecCompTrunc ν b (q : ℝ) ω - prmVecCompTrunc ν a (q : ℝ) ω =
        ∑ j ∈ Finset.range (b - a), prmVecCompBand ν (dyadicJumpShell (a + j)) (q : ℝ) ω := by
      conv_lhs =>
        rw [prmVecCompTrunc_eq_sum_shells hν hsupp hω1 hq.1 b,
          prmVecCompTrunc_eq_sum_shells hν hsupp hω1 hq.1 a, hb_eq, Finset.sum_range_add,
          add_sub_cancel_left]
    have hsum_shift : Summable fun j : ℕ ↦ Real.sqrt d * η (a + j) :=
      hsum_sc.comp_injective (add_right_injective a)
    calc ‖prmVecCompTrunc ν b (q : ℝ) ω - prmVecCompTrunc ν a (q : ℝ) ω‖
        ≤ ∑ j ∈ Finset.range (b - a),
            ‖prmVecCompBand ν (dyadicJumpShell (a + j)) (q : ℝ) ω‖ := by
          rw [hdiff]; exact norm_sum_le _ _
      _ ≤ ∑ j ∈ Finset.range (b - a), Real.sqrt d * η (a + j) :=
          Finset.sum_le_sum fun j _ ↦
            hK₁ (a + j) ((le_max_left K₁ K₂).trans ha |>.trans (Nat.le_add_right a j)) q hq
      _ ≤ ∑' j : ℕ, Real.sqrt d * η (a + j) :=
          hsum_shift.sum_le_tsum (Finset.range (b - a)) fun j _ ↦ by positivity
      _ ≤ ((m : ℝ) + 1)⁻¹ := (hK₂ a ((le_max_right K₁ K₂).trans ha)).le
  refine ⟨max K₁ K₂, fun n₁ hn₁ n₂ hn₂ q hq ↦ ?_⟩
  rcases le_total n₂ n₁ with hle | hle
  · exact hpair n₂ n₁ hn₂ hle q hq
  · rw [norm_sub_rev]; exact hpair n₁ n₂ hn₁ hle q hq

private lemma prmVecCompTrunc_sub_of_good {ν : Measure Ed} {ω : Measure (ℝ × Ed)}
    (hω : ω ∈ smallJumpGoodSet ν) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (n : ℕ) :
    prmVecCompTrunc ν n t ω - prmVecCompTrunc ν n s ω =
      prmVecSum (Ioc s t ×ˢ dyadicJumpTruncSet n) ω -
        (t - s) • ∫ x in dyadicJumpTruncSet n, x ∂ν := by
  obtain ⟨N, hN⟩ := exists_nat_ge t
  have hsub := prmVecSum_Ioc_sub (measurableSet_dyadicJumpTruncSet n) hs hst
    (prmNormLinteg_ne_top_of_le hN (lintegral_trunc_lt_top_of_shells hω.1 n N))
  simp only [prmVecCompTrunc_def, prmVecCompBand_def, hs, hs.trans hst, ↓reduceIte, sub_smul]
  rw [← hsub]
  abel

/-- **Independent increments** of `smallJumpLevyPath ν` along any finite monotone nonnegative grid
under `smallJumpPrmLaw ν`. -/
theorem iIndepFun_smallJumpLevyPath_increments {ν : Measure Ed} [SigmaFinite ν]
    (hν : IsLevyMeasure ν) (hsupp : ν (closedBall (0 : Ed) 1)ᶜ = 0)
    {C_ν δ : ℝ} (hC_ν : 0 ≤ C_ν) (hδ : 0 < δ)
    (hshell : ∀ k : ℕ, ∫ x in dyadicJumpShell k, ‖x‖ ^ 2 ∂ν ≤ C_ν * ((2 : ℝ)⁻¹ ^ k) ^ δ)
    (n : ℕ) (t : Fin (n + 1) → ℝ) (ht : Monotone t) (ht0 : 0 ≤ t 0) :
    ProbabilityTheory.iIndepFun
      (fun j : Fin n ↦ fun ω ↦ smallJumpLevyPath ν (t j.succ) ω -
        smallJumpLevyPath ν (t j.castSucc) ω)
      (smallJumpPrmLaw ν) := by
  have hdisj : Pairwise (Disjoint on fun j : Fin n ↦
      Ioc (t j.castSucc) (t j.succ) ×ˢ (univ : Set Ed)) := by
    intro i j hij
    wlog hlt : i < j generalizing i j
    · exact (this hij.symm (lt_of_le_of_ne (not_lt.1 hlt) hij.symm)).symm
    exact Set.disjoint_prod.2 (Or.inl (disjoint_left.2 fun _ h1 h2 ↦
      not_lt_of_ge (h1.2.trans (ht (Fin.succ_le_castSucc_iff.2 hlt))) h2.1))
  have hres := (isPRM_smallJumpPrmLaw ν).iIndepFun_restrict
    (fun j : Fin n ↦
      (measurableSet_Ioc : MeasurableSet (Ioc (t j.castSucc) (t j.succ))).prod .univ) hdisj
  let φ : Fin n → Measure (ℝ × Ed) → Ed := fun j μ ↦
    limUnder atTop fun m : ℕ ↦
      prmVecSum (univ ×ˢ dyadicJumpTruncSet m) μ -
        (t j.succ - t j.castSucc) • ∫ x in dyadicJumpTruncSet m, x ∂ν
  have hφm : ∀ j : Fin n, Measurable (φ j) := fun j ↦
    (StronglyMeasurable.limUnder fun m ↦
      ((measurable_prmVecSum (MeasurableSet.univ.prod (measurableSet_dyadicJumpTruncSet m))).sub
        measurable_const).stronglyMeasurable).measurable
  refine (hres.comp φ hφm).congr fun j ↦ ?_
  filter_upwards [ae_mem_smallJumpGoodSet hν hsupp hC_ν hδ hshell] with ω hω
  obtain ⟨N, hN⟩ := exists_nat_ge (t j.succ)
  have hs0 : 0 ≤ t j.castSucc := ht0.trans (ht (Fin.zero_le _))
  have hst : t j.castSucc ≤ t j.succ := ht (Fin.castSucc_le_succ j)
  have hlim := tendstoUniformlyOn_prmVecCompTrunc hω N
  refine (((hlim.tendsto_at ⟨hs0.trans hst, hN⟩).sub
      (hlim.tendsto_at ⟨hs0, hst.trans hN⟩)).congr fun m ↦ ?_).limUnder_eq
  rw [prmVecCompTrunc_sub_of_good hω hs0 hst m,
    ← prmVecSum_restrict_Ioc_prod (measurableSet_dyadicJumpTruncSet m)]
  rfl

/-- **Lévy–Khintchine characteristic exponent** (`HasCharExponent`) of `smallJumpLevyPath ν` with
respect to `kineticLevyExponent ν`. -/
theorem hasCharExponent_smallJumpLevyPath {ν : Measure Ed} [SigmaFinite ν]
    (hν : IsLevyMeasure ν) (hsupp : ν (closedBall (0 : Ed) 1)ᶜ = 0)
    {C_ν δ : ℝ} (hC_ν : 0 ≤ C_ν) (hδ : 0 < δ)
    (hshell : ∀ k : ℕ, ∫ x in dyadicJumpShell k, ‖x‖ ^ 2 ∂ν ≤ C_ν * ((2 : ℝ)⁻¹ ^ k) ^ δ) :
    HasCharExponent (smallJumpPrmLaw ν) (smallJumpLevyPath ν) (kineticLevyExponent ν) := by
  let P := smallJumpPrmLaw ν
  refine ⟨inferInstance, fun {t} ht ξ ↦ ?_⟩
  have hcf_n : ∀ n : ℕ,
      ∫ ω, Complex.exp (Complex.I * (⟪ξ, prmVecCompTrunc ν n t ω⟫ : ℂ)) ∂P =
        Complex.exp (-(t : ℂ) * ∫ x in dyadicJumpTruncSet n,
          (1 - Complex.exp (Complex.I * (⟪ξ, x⟫ : ℂ)) + Complex.I * (⟪ξ, x⟫ : ℂ)) ∂ν) := by
    intro n
    let B := dyadicJumpTruncSet (d := d) n
    have hB : MeasurableSet B := measurableSet_dyadicJumpTruncSet n
    have hBfin : ν B < ∞ := measure_dyadicJumpTruncSet_lt_top hν n
    have : IsFiniteMeasure (ν.restrict B) := isFiniteMeasure_restrict.2 hBfin.ne
    have hBint := (integrableOn_shell_aux hν hsupp hB
      (dyadicJumpTruncSet_subset_closedBall n) hBfin).2.1
    let c : Ed := t • ∫ x in B, x ∂ν
    have heq_int : ∫ ω, Complex.exp (Complex.I * (⟪ξ, prmVecCompTrunc ν n t ω⟫ : ℂ)) ∂P =
        Complex.exp (-Complex.I * (⟪ξ, c⟫ : ℂ)) *
          charFun (P.map (prmVecSum (Ioc 0 t ×ˢ B))) ξ := by
      rw [charFun_apply, integral_map (measurable_prmVecSum
        ((measurableSet_Ioc : MeasurableSet (Ioc 0 t)).prod hB)).aemeasurable (by fun_prop),
        ← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
      simp only [prmVecCompTrunc_def, B, prmVecCompBand_def, ht, ↓reduceIte, c]
      rw [inner_sub_right, Complex.ofReal_sub, mul_sub, ← Complex.exp_add, real_inner_comm _ ξ,
        mul_comm _ Complex.I]
      congr 1; ring
    rw [heq_int, charFun_map_prmVecSum_Ioc hB hBfin le_rfl ht ξ, sub_zero, ← Complex.exp_add]
    congr 1
    have hi_exp : IntegrableOn (fun x : Ed ↦ Complex.exp ((⟪x, ξ⟫ : ℂ) * Complex.I) - 1) B ν :=
      Integrable.mono' (integrable_const (2 : ℝ)) (by fun_prop) (ae_of_all _ fun x ↦
        (norm_sub_le _ _).trans (by rw [Complex.norm_exp_ofReal_mul_I, norm_one]; norm_num))
    let Lξ : Ed →L[ℝ] ℂ := Complex.ofRealCLM.comp (innerSL ℝ ξ)
    have hLξ_int : IntegrableOn (fun x : Ed ↦ Complex.I * Lξ x) B ν :=
      (Lξ.integrable_comp hBint).const_mul Complex.I
    have hLξ_comm : ∫ x in B, Lξ x ∂ν = (⟪ξ, ∫ x in B, x ∂ν⟫ : ℂ) := by
      simpa [Lξ] using Lξ.integral_comp_comm hBint
    have hinner_c : (⟪ξ, c⟫ : ℂ) = (t : ℂ) * ∫ x in B, Lξ x ∂ν := by
      dsimp [c]
      rw [real_inner_smul_right, Complex.ofReal_mul, hLξ_comm]
    have hcomb : ∫ x in B, (1 - Complex.exp (Complex.I * (⟪ξ, x⟫ : ℂ)) +
          Complex.I * (⟪ξ, x⟫ : ℂ)) ∂ν =
        -(∫ x in B, (Complex.exp ((⟪x, ξ⟫ : ℂ) * Complex.I) - 1) ∂ν) +
          Complex.I * ∫ x in B, Lξ x ∂ν := by
      have hi_neg : IntegrableOn
          (fun x : Ed ↦ -(Complex.exp ((⟪x, ξ⟫ : ℂ) * Complex.I) - 1)) B ν := hi_exp.neg
      have hrew : (fun x : Ed ↦ 1 - Complex.exp (Complex.I * (⟪ξ, x⟫ : ℂ)) +
            Complex.I * (⟪ξ, x⟫ : ℂ)) =
          fun x ↦ -(Complex.exp ((⟪x, ξ⟫ : ℂ) * Complex.I) - 1) + Complex.I * Lξ x := by
        ext x; dsimp [Lξ]; rw [real_inner_comm ξ x, mul_comm Complex.I]; ring
      rw [hrew, integral_add hi_neg hLξ_int, integral_neg, integral_const_mul]
    rw [hinner_c, hcomb]
    ring
  have htend_lhs : Tendsto
      (fun n : ℕ ↦ ∫ ω, Complex.exp (Complex.I * (⟪ξ, prmVecCompTrunc ν n t ω⟫ : ℂ)) ∂P)
      atTop (𝓝 (∫ ω, Complex.exp (Complex.I * (⟪ξ, smallJumpLevyPath ν t ω⟫ : ℂ)) ∂P)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
      (fun n ↦ ((Complex.continuous_exp.comp (continuous_const.mul
        (Complex.continuous_ofReal.comp (continuous_const.inner continuous_id)))).measurable.comp
        (measurable_prmVecCompTrunc ν n t)).aestronglyMeasurable)
      (integrable_const 1)
      (fun n ↦ ae_of_all _ fun ω ↦ by rw [mul_comm, Complex.norm_exp_ofReal_mul_I]) ?_
    filter_upwards [ae_mem_smallJumpGoodSet hν hsupp hC_ν hδ hshell] with ω hω
    obtain ⟨N, hN⟩ := exists_nat_ge t
    exact ((Complex.continuous_exp.comp (continuous_const.mul
      (Complex.continuous_ofReal.comp (continuous_const.inner continuous_id)))).tendsto _).comp
      ((tendstoUniformlyOn_prmVecCompTrunc hω N).tendsto_at ⟨ht, hN⟩)
  let g : Ed → ℂ := fun x ↦ 1 - Complex.exp (Complex.I * (⟪ξ, x⟫ : ℂ)) +
    (closedBall (0 : Ed) 1).indicator (fun y ↦ Complex.I * (⟪ξ, y⟫ : ℂ)) x
  have hg_int : Integrable g ν := by
    have hball : Integrable (ballLevyIntegrand ξ) ν := hν.integrable_ballLevyIntegrand ξ
    have hsph : Integrable (fun x : Ed ↦
        (sphere (0 : Ed) 1).indicator (fun y ↦ Complex.I * (⟪ξ, y⟫ : ℂ)) x) ν := by
      refine (hν.integrable_min_one_norm_sq.const_mul ‖ξ‖).mono'
        ((by fun_prop : Measurable fun y : Ed ↦ Complex.I * (⟪ξ, y⟫ : ℂ)).indicator
          isClosed_sphere.measurableSet).aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
      by_cases hx : x ∈ sphere (0 : Ed) 1
      · have hx1 : ‖x‖ = 1 := by simpa using hx
        rw [Set.indicator_of_mem hx, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
          Real.norm_eq_abs, hx1, one_pow, min_self, mul_one]
        simpa [hx1] using abs_real_inner_le_norm ξ x
      · simp only [Set.indicator_of_notMem hx, norm_zero]
        exact mul_nonneg (norm_nonneg ξ) (le_min zero_le_one (sq_nonneg _))
    refine (hball.add hsph).congr (ae_of_all _ fun x ↦ ?_)
    by_cases hx : ‖x‖ < 1
    · have hb : x ∈ ball (0 : Ed) 1 := by simpa using hx
      have hc : x ∈ closedBall (0 : Ed) 1 := by simpa using hx.le
      have hs : x ∉ sphere (0 : Ed) 1 := by simpa using hx.ne
      dsimp [g]
      rw [ballLevyIntegrand_def, Set.indicator_of_mem hb, Set.indicator_of_mem hc,
        Set.indicator_of_notMem hs]; ring
    · by_cases hx1 : ‖x‖ = 1
      · have hb : x ∉ ball (0 : Ed) 1 := by simpa using hx
        have hc : x ∈ closedBall (0 : Ed) 1 := by simpa using hx1.le
        have hs : x ∈ sphere (0 : Ed) 1 := by simpa using hx1
        dsimp [g]
        rw [ballLevyIntegrand_def, Set.indicator_of_notMem hb, Set.indicator_of_mem hc,
          Set.indicator_of_mem hs]; ring
      · have hb : x ∉ ball (0 : Ed) 1 := by simpa using hx
        have hc : x ∉ closedBall (0 : Ed) 1 := by
          simp only [Metric.mem_closedBall, dist_zero_right, not_le]
          exact lt_of_le_of_ne (not_lt.1 hx) (Ne.symm hx1)
        have hs : x ∉ sphere (0 : Ed) 1 := by simpa using hx1
        dsimp [g]
        rw [ballLevyIntegrand_def, Set.indicator_of_notMem hb, Set.indicator_of_notMem hc,
          Set.indicator_of_notMem hs]; ring
  have htend_g : Tendsto (fun n : ℕ ↦ ∫ x, (dyadicJumpTruncSet n).indicator g x ∂ν)
      atTop (𝓝 (kineticLevyExponent ν ξ)) := by
    rw [kineticLevyExponent_def]
    refine tendsto_integral_of_dominated_convergence (fun x ↦ ‖g x‖)
      (fun n ↦ hg_int.aestronglyMeasurable.indicator (measurableSet_dyadicJumpTruncSet n))
      hg_int.norm (fun n ↦ ae_of_all _ fun x ↦ norm_indicator_le_norm_self g x) ?_
    have hae_pos : ∀ᵐ x ∂ν, 0 < ‖x‖ ∧ ‖x‖ ≤ 1 := by
      have hae0 : ∀ᵐ x ∂ν, x ≠ 0 := by rw [ae_iff]; simpa using hν.1
      have hae1 : ∀ᵐ x ∂ν, x ∈ closedBall (0 : Ed) 1 := by rw [ae_iff]; exact hsupp
      filter_upwards [hae0, hae1] with x hx0 hx1
      exact ⟨norm_pos_iff.2 hx0, by simpa [Metric.mem_closedBall, dist_zero_right] using hx1⟩
    filter_upwards [hae_pos] with x ⟨hx0, hx1⟩
    have ht0 : Tendsto (fun n : ℕ ↦ (2 : ℝ)⁻¹ ^ n) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    exact tendsto_const_nhds.congr' ((ht0.eventually (Iio_mem_nhds hx0)).mono fun n hn ↦
      (Set.indicator_of_mem (by rw [dyadicJumpTruncSet_def]; exact ⟨hn, hx1⟩) g).symm)
  have htend_rhs : Tendsto (fun n : ℕ ↦
      Complex.exp (-(t : ℂ) * ∫ x, (dyadicJumpTruncSet n).indicator g x ∂ν))
      atTop (𝓝 (Complex.exp (-(t : ℂ) * kineticLevyExponent ν ξ))) :=
    Complex.continuous_exp.continuousAt.tendsto.comp
      ((tendsto_const_nhds (x := -(t : ℂ))).mul htend_g)
  refine tendsto_nhds_unique htend_lhs (htend_rhs.congr fun n ↦ ?_)
  rw [hcf_n n]
  congr 2
  rw [← integral_indicator (measurableSet_dyadicJumpTruncSet n)]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  by_cases hx : x ∈ dyadicJumpTruncSet n
  · have hcb : x ∈ closedBall (0 : Ed) 1 := dyadicJumpTruncSet_subset_closedBall n hx
    simp [g, hx, hcb]
  · simp [hx]

/-- **Compensated PRM $L^2$ Itô isometry**: for every $t \ge 0$, `smallJumpLevyPath ν t` belongs to
$L^2(P_0)$ with $\mathbb{E}[\|L_t^{(0)}\|^2] = t \int_{\mathbb{R}^d} \|x\|^2\,\nu(\mathrm{d}x)$. -/
theorem integral_norm_sq_smallJumpLevyPath {ν : Measure Ed} [SigmaFinite ν]
    (hν : IsLevyMeasure ν) (hsupp : ν (closedBall (0 : Ed) 1)ᶜ = 0)
    {C_ν δ : ℝ} (hC_ν : 0 ≤ C_ν) (hδ : 0 < δ)
    (hshell : ∀ k : ℕ, ∫ x in dyadicJumpShell k, ‖x‖ ^ 2 ∂ν ≤ C_ν * ((2 : ℝ)⁻¹ ^ k) ^ δ)
    {t : ℝ} (ht : 0 ≤ t) :
    MemLp (smallJumpLevyPath ν t) 2 (smallJumpPrmLaw ν) ∧
      ∫ ω, ‖smallJumpLevyPath ν t ω‖ ^ 2 ∂smallJumpPrmLaw ν = t * ∫ x, ‖x‖ ^ 2 ∂ν := by
  let P := smallJumpPrmLaw ν
  have hsq_nu : Integrable (fun x : Ed ↦ ‖x‖ ^ 2) ν :=
    integrable_norm_sq_of_isLevyMeasure_closedBall hν hsupp
  -- Step 1: Fatou's lemma gives `MemLp 2` and the upper bound `≤ t * ∫ ‖x‖^2 dν`.
  have hfatou : ∫⁻ ω, ENNReal.ofReal (‖smallJumpLevyPath ν t ω‖ ^ 2) ∂P ≤
      ENNReal.ofReal (t * ∫ x, ‖x‖ ^ 2 ∂ν) := by
    let fn : ℕ → Measure (ℝ × Ed) → ℝ≥0∞ :=
      fun n ω ↦ ENNReal.ofReal (‖prmVecCompTrunc ν n t ω‖ ^ 2)
    have hfn_meas : ∀ n : ℕ, AEMeasurable (fn n) P := fun n ↦
      (ENNReal.measurable_ofReal.comp
        ((continuous_norm.measurable.comp
          (measurable_prmVecCompTrunc ν n t)).pow_const 2)).aemeasurable
    have hae_lim : ∀ᵐ ω ∂P, ENNReal.ofReal (‖smallJumpLevyPath ν t ω‖ ^ 2) ≤
        liminf (fun n ↦ fn n ω) atTop := by
      filter_upwards [ae_mem_smallJumpGoodSet hν hsupp hC_ν hδ hshell] with ω hω
      obtain ⟨N, hN⟩ := exists_nat_ge t
      have htend : Tendsto (fun n ↦ fn n ω) atTop
          (𝓝 (ENNReal.ofReal (‖smallJumpLevyPath ν t ω‖ ^ 2))) :=
        (ENNReal.continuous_ofReal.comp (continuous_norm.pow 2)).continuousAt.tendsto.comp
          ((tendstoUniformlyOn_prmVecCompTrunc hω N).tendsto_at ⟨ht, hN⟩)
      exact htend.liminf_eq.ge
    have hfn_le : ∀ n : ℕ, ∫⁻ ω, fn n ω ∂P ≤ ENNReal.ofReal (t * ∫ x, ‖x‖ ^ 2 ∂ν) := by
      intro n
      have hB := measurableSet_dyadicJumpTruncSet (d := d) n
      have hBfin := measure_dyadicJumpTruncSet_lt_top hν n
      have haux := integrableOn_shell_aux hν hsupp hB (dyadicJumpTruncSet_subset_closedBall n) hBfin
      have hmom := prmVecCompBand_moments hB hBfin haux.2.1 haux.2.2 ht
      have hsq_int : Integrable (fun ω ↦ ‖prmVecCompTrunc ν n t ω‖ ^ 2) P :=
        hmom.2.2.1.integrable_norm_pow'
      rw [← ofReal_integral_eq_lintegral_ofReal hsq_int (ae_of_all _ fun _ ↦ sq_nonneg _)]
      change ENNReal.ofReal (∫ ω, ‖prmVecCompBand ν (dyadicJumpTruncSet n) t ω‖ ^ 2 ∂P) ≤ _
      rw [hmom.2.2.2.2]
      refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ ht)
      exact setIntegral_le_integral hsq_nu (ae_of_all _ fun _ ↦ sq_nonneg _)
    calc ∫⁻ ω, ENNReal.ofReal (‖smallJumpLevyPath ν t ω‖ ^ 2) ∂P
        ≤ ∫⁻ ω, liminf (fun n ↦ fn n ω) atTop ∂P := lintegral_mono_ae hae_lim
      _ ≤ liminf (fun n ↦ ∫⁻ ω, fn n ω ∂P) atTop := lintegral_liminf_le' hfn_meas
      _ ≤ ENNReal.ofReal (t * ∫ x, ‖x‖ ^ 2 ∂ν) :=
          liminf_le_of_frequently_le' (Frequently.of_forall hfn_le)
  have hsq_P : Integrable (fun ω ↦ ‖smallJumpLevyPath ν t ω‖ ^ 2) P := by
    refine ⟨((continuous_norm.measurable.comp
      (measurable_smallJumpLevyPath ν t)).pow_const 2).aestronglyMeasurable, ?_⟩
    simpa only [HasFiniteIntegral, ← ofReal_norm, Real.norm_of_nonneg (sq_nonneg _)] using
      hfatou.trans_lt ENNReal.ofReal_lt_top
  have hmem2 : MemLp (smallJumpLevyPath ν t) 2 P :=
    (memLp_two_iff_integrable_sq_norm
      (measurable_smallJumpLevyPath ν t).aestronglyMeasurable).2 hsq_P
  have hle_top : ∫ ω, ‖smallJumpLevyPath ν t ω‖ ^ 2 ∂P ≤ t * ∫ x, ‖x‖ ^ 2 ∂ν := by
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ ↦ sq_nonneg _)
      hsq_P.aestronglyMeasurable]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hfatou).trans_eq
      (ENNReal.toReal_ofReal (mul_nonneg ht (integral_nonneg fun _ ↦ sq_nonneg _)))
  -- Step 2: Lower bound via orthogonality of `Y_n = prmVecCompTrunc ν n t` and independent tail.
  have hge_n : ∀ n : ℕ, t * ∫ x in dyadicJumpTruncSet n, ‖x‖ ^ 2 ∂ν ≤
      ∫ ω, ‖smallJumpLevyPath ν t ω‖ ^ 2 ∂P := by
    intro n
    let B := dyadicJumpTruncSet (d := d) n
    have hB : MeasurableSet B := measurableSet_dyadicJumpTruncSet n
    have hBfin : ν B < ∞ := measure_dyadicJumpTruncSet_lt_top hν n
    have haux := integrableOn_shell_aux hν hsupp hB (dyadicJumpTruncSet_subset_closedBall n) hBfin
    have hmom := prmVecCompBand_moments hB hBfin haux.2.1 haux.2.2 ht
    let Y : Measure (ℝ × Ed) → Ed := prmVecCompTrunc ν n t
    let R : Measure (ℝ × Ed) → Ed := fun ω ↦ smallJumpLevyPath ν t ω - Y ω
    have hY_L2 : MemLp Y 2 P := hmom.2.2.1
    have hR_L2 : MemLp R 2 P := hmem2.sub hY_L2
    -- `Y` depends on `univ ×ˢ B`, while `R` a.e. depends on `univ ×ˢ Bᶜ`:
    let tailMap : Measure (ℝ × Ed) → Ed := fun μ ↦
      limUnder atTop fun m : ℕ ↦
        prmVecSum (Ioc 0 t ×ˢ (dyadicJumpTruncSet (n + m) \ B)) μ -
          t • ∫ x in dyadicJumpTruncSet (n + m) \ B, x ∂ν
    have htail_meas : Measurable tailMap :=
      (StronglyMeasurable.limUnder fun m ↦
        ((measurable_prmVecSum
          ((measurableSet_Ioc : MeasurableSet (Ioc 0 t)).prod
            ((measurableSet_dyadicJumpTruncSet (n + m)).diff hB))).sub
          measurable_const).stronglyMeasurable).measurable
    have hY_eq_res : Y = (fun μ ↦ prmVecSum (Ioc 0 t ×ˢ B) μ - t • ∫ x in B, x ∂ν) ∘
        fun ω : Measure (ℝ × Ed) ↦ ω.restrict (univ ×ˢ B) := by
      ext ω i
      have hres : (ω.restrict (univ ×ˢ B)).restrict (Ioc 0 t ×ˢ B) = ω.restrict (Ioc 0 t ×ˢ B) := by
        rw [Measure.restrict_restrict
          ((measurableSet_Ioc : MeasurableSet (Ioc 0 t)).prod hB),
          Set.prod_inter_prod, inter_univ, inter_self]
      simp [Y, prmVecCompTrunc_def, B, prmVecCompBand_def, ht, prmCoordSum_def, prmCoordPos_def,
        prmCoordNeg_def, hres]
    have hR_ae_res : R =ᵐ[P] tailMap ∘ fun ω : Measure (ℝ × Ed) ↦ ω.restrict (univ ×ˢ Bᶜ) := by
      filter_upwards [ae_mem_smallJumpGoodSet hν hsupp hC_ν hδ hshell] with ω hω
      obtain ⟨N, hN⟩ := exists_nat_ge t
      have hlim := (tendstoUniformlyOn_prmVecCompTrunc hω N).tendsto_at ⟨ht, hN⟩
      have hadd_top : Tendsto (fun m : ℕ ↦ n + m) atTop atTop :=
        tendsto_atTop_atTop.2 fun b ↦ ⟨b, fun m hm ↦ by omega⟩
      have hlim_shift : Tendsto (fun m : ℕ ↦ prmVecCompTrunc ν (n + m) t ω - Y ω) atTop
          (𝓝 (R ω)) :=
        (hlim.comp hadd_top).sub tendsto_const_nhds
      refine (hlim_shift.congr fun m ↦ ?_).limUnder_eq.symm
      have hsub_set : B ⊆ dyadicJumpTruncSet (n + m) := by
        intro x hx
        simp only [B, dyadicJumpTruncSet_def, mem_ofPred_eq] at hx ⊢
        refine ⟨lt_of_le_of_lt ?_ hx.1, hx.2⟩
        exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_add_right n m)
      have hunion_m : dyadicJumpTruncSet (n + m) = B ∪ (dyadicJumpTruncSet (n + m) \ B) :=
        (Set.union_sdiff_cancel hsub_set).symm
      have hdisj_m : Disjoint B (dyadicJumpTruncSet (n + m) \ B) := disjoint_sdiff_self_right
      have hfin_nm := prmNormLinteg_ne_top_of_le hN
        (lintegral_trunc_lt_top_of_shells hω.1 (n + m) N)
      have hfin_B := prmNormLinteg_ne_top_of_le hN (lintegral_trunc_lt_top_of_shells hω.1 n N)
      have hfin_diff : ∫⁻ p in Ioc 0 t ×ˢ (dyadicJumpTruncSet (n + m) \ B),
          ENNReal.ofReal ‖p.2‖ ∂ω ≠ ∞ :=
        ne_top_of_le_ne_top hfin_nm
          (lintegral_mono_set (Set.prod_mono Subset.rfl Set.sdiff_subset))
      have hres_c : ∀ m' : ℕ, (ω.restrict (univ ×ˢ Bᶜ)).restrict
          (Ioc 0 t ×ˢ (dyadicJumpTruncSet (n + m') \ B)) =
          ω.restrict (Ioc 0 t ×ˢ (dyadicJumpTruncSet (n + m') \ B)) := fun m' ↦ by
        rw [Measure.restrict_restrict ((measurableSet_Ioc : MeasurableSet (Ioc 0 t)).prod
          ((measurableSet_dyadicJumpTruncSet (n + m')).diff hB)),
          Set.prod_inter_prod, inter_univ,
          inter_eq_left.2 fun x hx ↦ ((Set.mem_sdiff (x := x)).1 hx).2]
      ext i
      have hp_B := prmPartLinteg_ne_top_of_norm hfin_B i
      have hp_d := prmPartLinteg_ne_top_of_norm hfin_diff i
      have hpos_m : prmCoordPos (Ioc 0 t ×ˢ dyadicJumpTruncSet (n + m)) i ω =
          prmCoordPos (Ioc 0 t ×ˢ B) i ω +
            prmCoordPos (Ioc 0 t ×ˢ (dyadicJumpTruncSet (n + m) \ B)) i ω := by
        simp only [prmCoordPos_def]
        conv_lhs =>
          rw [hunion_m, prod_union,
            lintegral_union ((measurableSet_Ioc : MeasurableSet (Ioc 0 t)).prod
              ((measurableSet_dyadicJumpTruncSet (n + m)).diff hB))
              (Set.disjoint_prod.2 (Or.inr hdisj_m)),
            ENNReal.toReal_add hp_B.1 hp_d.1]
      have hneg_m : prmCoordNeg (Ioc 0 t ×ˢ dyadicJumpTruncSet (n + m)) i ω =
          prmCoordNeg (Ioc 0 t ×ˢ B) i ω +
            prmCoordNeg (Ioc 0 t ×ˢ (dyadicJumpTruncSet (n + m) \ B)) i ω := by
        simp only [prmCoordNeg_def]
        conv_lhs =>
          rw [hunion_m, prod_union,
            lintegral_union ((measurableSet_Ioc : MeasurableSet (Ioc 0 t)).prod
              ((measurableSet_dyadicJumpTruncSet (n + m)).diff hB))
              (Set.disjoint_prod.2 (Or.inr hdisj_m)),
            ENNReal.toReal_add hp_B.2 hp_d.2]
      have hint_m : ∫ x in dyadicJumpTruncSet (n + m), x ∂ν =
          (∫ x in B, x ∂ν) + ∫ x in dyadicJumpTruncSet (n + m) \ B, x ∂ν := by
        conv_lhs => rw [hunion_m]
        exact setIntegral_union hdisj_m ((measurableSet_dyadicJumpTruncSet (n + m)).diff hB)
          haux.2.1 ((integrableOn_shell_aux hν hsupp (measurableSet_dyadicJumpTruncSet (n + m))
            (dyadicJumpTruncSet_subset_closedBall (n + m))
            (measure_dyadicJumpTruncSet_lt_top hν (n + m))).2.1.mono_set Set.sdiff_subset)
      have hrc_pos : prmCoordPos (Ioc 0 t ×ˢ (dyadicJumpTruncSet (n + m) \ B)) i
          (ω.restrict (univ ×ˢ Bᶜ)) =
          prmCoordPos (Ioc 0 t ×ˢ (dyadicJumpTruncSet (n + m) \ B)) i ω := by
        simp [prmCoordPos_def, hres_c m]
      have hrc_neg : prmCoordNeg (Ioc 0 t ×ˢ (dyadicJumpTruncSet (n + m) \ B)) i
          (ω.restrict (univ ×ˢ Bᶜ)) =
          prmCoordNeg (Ioc 0 t ×ˢ (dyadicJumpTruncSet (n + m) \ B)) i ω := by
        simp [prmCoordNeg_def, hres_c m]
      simp only [Y, prmVecCompTrunc_def, B, prmVecCompBand_def, ht, ↓reduceIte, PiLp.sub_apply,
        PiLp.add_apply, PiLp.smul_apply, prmVecSum_apply, prmCoordSum_def, hpos_m, hneg_m, hint_m,
        hrc_pos, hrc_neg, smul_eq_mul]
      ring
    have hind_YR : IndepFun Y R P := by
      let headMap : Measure (ℝ × Ed) → Ed :=
        fun μ ↦ prmVecSum (Ioc 0 t ×ˢ B) μ - t • ∫ x in B, x ∂ν
      have hhead_meas : Measurable headMap :=
        (measurable_prmVecSum ((measurableSet_Ioc : MeasurableSet (Ioc 0 t)).prod hB)).sub
          measurable_const
      have hind_res := ((isPRM_smallJumpPrmLaw ν).indepFun_restrict
        (MeasurableSet.univ.prod hB) (MeasurableSet.univ.prod hB.compl)
        (Set.disjoint_prod.2 (Or.inr disjoint_compl_right))).comp hhead_meas htail_meas
      have hY_id : headMap ∘ (fun ω : Measure (ℝ × Ed) ↦ ω.restrict (univ ×ˢ B)) = Y :=
        hY_eq_res.symm
      rw [show (headMap ∘ fun ω : Measure (ℝ × Ed) ↦ (id ω).restrict (univ ×ˢ B)) = Y from hY_id]
        at hind_res
      exact hind_res.congr EventuallyEq.rfl hR_ae_res.symm
    have hcoord_ge : ∀ i : Fin d,
        ∫ ω, (Y ω i) ^ 2 ∂P ≤ ∫ ω, (smallJumpLevyPath ν t ω i) ^ 2 ∂P := by
      intro i
      let Li : Ed →L[ℝ] ℝ := EuclideanSpace.proj i
      have hYi_L2 : MemLp (fun ω ↦ Y ω i) 2 P := Li.comp_memLp' hY_L2
      have hRi_L2 : MemLp (fun ω ↦ R ω i) 2 P := Li.comp_memLp' hR_L2
      have hind_i : IndepFun (fun ω ↦ Y ω i) (fun ω ↦ R ω i) P :=
        hind_YR.comp Li.continuous.measurable Li.continuous.measurable
      have hYi_mean : ∫ ω, Y ω i ∂P = 0 := by
        have hc := Li.integral_comp_comm hmom.1
        dsimp [Li] at hc
        change ∫ ω, prmVecCompBand ν B t ω i ∂P = 0
        rw [hc, hmom.2.1]; rfl
      have hcross : ∫ ω, Y ω i * R ω i ∂P = 0 := by
        have hm := hind_i.integral_mul_eq_mul_integral
          (hYi_L2.integrable one_le_two).aestronglyMeasurable
          (hRi_L2.integrable one_le_two).aestronglyMeasurable
        change ∫ ω, ((fun u ↦ Y u i) * (fun u ↦ R u i)) ω ∂P = 0
        rw [hm, hYi_mean, zero_mul]
      have hsplit : (fun ω ↦ (smallJumpLevyPath ν t ω i) ^ 2) =
          fun ω ↦ ((Y ω i) ^ 2 + 2 * (Y ω i * R ω i)) + (R ω i) ^ 2 := by
        ext ω; dsimp [R]; ring
      have hi1 : Integrable (fun ω ↦ (Y ω i) ^ 2) P := hYi_L2.integrable_sq
      have hi2 : Integrable (fun ω ↦ 2 * (Y ω i * R ω i)) P :=
        (hYi_L2.integrable_mul hRi_L2).const_mul 2
      have hi12 : Integrable (fun ω ↦ (Y ω i) ^ 2 + 2 * (Y ω i * R ω i)) P := hi1.add hi2
      have hi3 : Integrable (fun ω ↦ (R ω i) ^ 2) P := hRi_L2.integrable_sq
      rw [hsplit, integral_add hi12 hi3, integral_add hi1 hi2, integral_const_mul, hcross,
        mul_zero, add_zero]
      linarith [integral_nonneg (μ := P) fun ω ↦ sq_nonneg (R ω i)]
    have hnorm_eq : ∀ y : Ed, ‖y‖ ^ 2 = ∑ i : Fin d, (y i) ^ 2 := fun y ↦ by
      rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply]
      exact Finset.sum_congr rfl fun i _ ↦ by simp [sq]
    calc t * ∫ x in B, ‖x‖ ^ 2 ∂ν
        = ∫ ω, ‖Y ω‖ ^ 2 ∂P := hmom.2.2.2.2.symm
      _ = ∑ i : Fin d, ∫ ω, (Y ω i) ^ 2 ∂P := by
          simp_rw [hnorm_eq]
          exact integral_finsetSum Finset.univ fun i _ ↦ by
            let Li : Ed →L[ℝ] ℝ := EuclideanSpace.proj i
            exact (show MemLp (fun ω ↦ Y ω i) 2 P from Li.comp_memLp' hY_L2).integrable_sq
      _ ≤ ∑ i : Fin d, ∫ ω, (smallJumpLevyPath ν t ω i) ^ 2 ∂P :=
          Finset.sum_le_sum fun i _ ↦ hcoord_ge i
      _ = ∫ ω, ‖smallJumpLevyPath ν t ω‖ ^ 2 ∂P := by
          simp_rw [hnorm_eq]
          exact (integral_finsetSum Finset.univ fun i _ ↦ by
            let Li : Ed →L[ℝ] ℝ := EuclideanSpace.proj i
            exact (show MemLp (fun ω ↦ smallJumpLevyPath ν t ω i) 2 P from
              Li.comp_memLp' hmem2).integrable_sq).symm
  have htend_low : Tendsto (fun n : ℕ ↦ t * ∫ x, (dyadicJumpTruncSet n).indicator
      (fun y ↦ ‖y‖ ^ 2) x ∂ν) atTop (𝓝 (t * ∫ x, ‖x‖ ^ 2 ∂ν)) := by
    refine (tendsto_const_nhds (x := t)).mul ?_
    refine tendsto_integral_of_dominated_convergence (fun x ↦ ‖x‖ ^ 2)
      (fun n ↦ hsq_nu.aestronglyMeasurable.indicator (measurableSet_dyadicJumpTruncSet n))
      hsq_nu (fun n ↦ ae_of_all _ fun x ↦ ?_) ?_
    · rw [Real.norm_of_nonneg (Set.indicator_nonneg (fun _ _ ↦ sq_nonneg _) x)]
      exact Set.indicator_apply_le' (fun _ ↦ le_rfl) (fun _ ↦ sq_nonneg _)
    · have hae_pos : ∀ᵐ x ∂ν, 0 < ‖x‖ ∧ ‖x‖ ≤ 1 := by
        have hae0 : ∀ᵐ x ∂ν, x ≠ 0 := by rw [ae_iff]; simpa using hν.1
        have hae1 : ∀ᵐ x ∂ν, x ∈ closedBall (0 : Ed) 1 := by rw [ae_iff]; exact hsupp
        filter_upwards [hae0, hae1] with x hx0 hx1
        exact ⟨norm_pos_iff.2 hx0, by simpa [Metric.mem_closedBall, dist_zero_right] using hx1⟩
      filter_upwards [hae_pos] with x ⟨hx0, hx1⟩
      have ht0 : Tendsto (fun n : ℕ ↦ (2 : ℝ)⁻¹ ^ n) atTop (𝓝 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
      exact tendsto_const_nhds.congr' ((ht0.eventually (Iio_mem_nhds hx0)).mono fun n hn ↦
        (Set.indicator_of_mem (by rw [dyadicJumpTruncSet_def]; exact ⟨hn, hx1⟩)
          (fun y : Ed ↦ ‖y‖ ^ 2)).symm)
  have hge_top : t * ∫ x, ‖x‖ ^ 2 ∂ν ≤ ∫ ω, ‖smallJumpLevyPath ν t ω‖ ^ 2 ∂P :=
    le_of_tendsto htend_low (Eventually.of_forall fun n ↦ by
      rw [integral_indicator (measurableSet_dyadicJumpTruncSet n)]; exact hge_n n)
  exact ⟨hmem2, le_antisymm hle_top hge_top⟩

/-- Second-moment upper bounds for the position integral $\int_0^1 L_s^{(0)}\,\mathrm{d}s$ and full
kinetic trajectory $Z_1^{(0)} = (\int_0^1 L_s^{(0)}\,\mathrm{d}s, L_1^{(0)})$ on $[0, 1]$. -/
theorem integral_norm_sq_kineticPath_smallJumpLevyPath_le {ν : Measure Ed} [SigmaFinite ν]
    (hν : IsLevyMeasure ν) (hsupp : ν (closedBall (0 : Ed) 1)ᶜ = 0)
    {C_ν δ : ℝ} (hC_ν : 0 ≤ C_ν) (hδ : 0 < δ)
    (hshell : ∀ k : ℕ, ∫ x in dyadicJumpShell k, ‖x‖ ^ 2 ∂ν ≤ C_ν * ((2 : ℝ)⁻¹ ^ k) ^ δ) :
    Integrable (fun ω ↦ ‖∫ s in (0 : ℝ)..1, smallJumpLevyPath ν s ω‖ ^ 2) (smallJumpPrmLaw ν) ∧
      (∫ ω, ‖∫ s in (0 : ℝ)..1, smallJumpLevyPath ν s ω‖ ^ 2 ∂smallJumpPrmLaw ν ≤
        ∫ x, ‖x‖ ^ 2 ∂ν) ∧
      Integrable (fun ω ↦ ‖kineticPath (fun s ↦ smallJumpLevyPath ν s ω) 1‖ ^ 2)
        (smallJumpPrmLaw ν) ∧
      ∫ ω, ‖kineticPath (fun s ↦ smallJumpLevyPath ν s ω) 1‖ ^ 2 ∂smallJumpPrmLaw ν ≤
        2 * ∫ x, ‖x‖ ^ 2 ∂ν := by
  let P := smallJumpPrmLaw ν
  have hjoint_real : Measurable fun q : ℝ × Measure (ℝ × Ed) ↦
      if 0 ≤ q.1 then smallJumpLevyPath ν q.1 q.2 else 0 := by
    have heq : (fun q : ℝ × Measure (ℝ × Ed) ↦
        if 0 ≤ q.1 then smallJumpLevyPath ν q.1 q.2 else 0) =
      fun q ↦ if 0 ≤ q.1 then
        (fun p : ℝ≥0 × Measure (ℝ × Ed) ↦ smallJumpLevyPath ν (p.1 : ℝ) p.2)
          (Real.toNNReal q.1, q.2)
      else 0 := by
      funext q
      by_cases hq : 0 ≤ q.1
      · simp [hq, Real.coe_toNNReal _ hq]
      · simp [hq]
    rw [heq]
    exact Measurable.ite (measurableSet_le measurable_const measurable_fst)
      ((measurable_uncurry_smallJumpLevyPath ν).comp
        ((continuous_real_toNNReal.measurable.comp measurable_fst).prodMk measurable_snd))
      measurable_const
  have hpos_meas : Measurable fun ω : Measure (ℝ × Ed) ↦
      ∫ s in (0 : ℝ)..1, smallJumpLevyPath ν s ω := by
    have heq : (fun ω : Measure (ℝ × Ed) ↦ ∫ s in (0 : ℝ)..1, smallJumpLevyPath ν s ω) =
        fun ω ↦ ∫ s in Ioc (0 : ℝ) 1,
          (if 0 ≤ s then smallJumpLevyPath ν s ω else 0) := by
      funext ω
      rw [intervalIntegral.integral_of_le zero_le_one]
      refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
      simp [hs.1.le]
    rw [heq]
    exact hjoint_real.stronglyMeasurable.integral_prod_left'.measurable
  -- Cauchy-Schwarz on `[0, 1]`: `‖∫_0^1 f(s) ds‖^2 ≤ ∫_0^1 ‖f(s)‖^2 ds`:
  have hcs_pt : ∀ ω : Measure (ℝ × Ed),
      ENNReal.ofReal (‖∫ s in (0 : ℝ)..1, smallJumpLevyPath ν s ω‖ ^ 2) ≤
        ∫⁻ s in Ioc (0 : ℝ) 1,
          ENNReal.ofReal (‖if 0 ≤ s then smallJumpLevyPath ν s ω else 0‖ ^ 2) := by
    intro ω
    have hbdd : ∃ M : ℝ, 0 ≤ M ∧ ∀ s ∈ Icc (0 : ℝ) 1, ‖smallJumpLevyPath ν s ω‖ ≤ M := by
      by_cases hω : ω ∈ smallJumpGoodSet ν
      · obtain ⟨n, hn⟩ := (Metric.tendstoUniformlyOn_iff.1
          (tendstoUniformlyOn_prmVecCompTrunc hω 1) 1 zero_lt_one).exists
        let B := dyadicJumpTruncSet (d := d) n
        let C₁ : ℝ := ∑ i : Fin d,
          (prmCoordPos (Ioc 0 1 ×ˢ B) i ω + prmCoordNeg (Ioc 0 1 ×ˢ B) i ω)
        have hC₁ : 0 ≤ C₁ := Finset.sum_nonneg fun i _ ↦
          add_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
        refine ⟨1 + Real.sqrt d * C₁ + ‖∫ x in B, x ∂ν‖, by positivity, fun s hs ↦ ?_⟩
        have hdist := hn s ⟨hs.1, by exact_mod_cast hs.2⟩
        rw [dist_eq_norm] at hdist
        have h1 : ‖smallJumpLevyPath ν s ω‖ ≤ 1 + ‖prmVecCompTrunc ν n s ω‖ := by
          linarith [norm_sub_norm_le (smallJumpLevyPath ν s ω) (prmVecCompTrunc ν n s ω)]
        have hfin1 := lintegral_trunc_lt_top_of_shells hω.1 n 1
        have hsum_le : ‖prmVecSum (Ioc 0 s ×ˢ B) ω‖ ≤ Real.sqrt d * C₁ := by
          have hcoord_le : ∀ i : Fin d, |prmVecSum (Ioc 0 s ×ˢ B) ω i| ≤ C₁ := by
            intro i
            rw [prmVecSum_apply, prmCoordSum_def]
            have hp1 := prmPartLinteg_ne_top_of_norm (Nat.cast_one (R := ℝ) ▸ hfin1.ne) i
            have hp_le : prmCoordPos (Ioc 0 s ×ˢ B) i ω ≤ prmCoordPos (Ioc 0 1 ×ˢ B) i ω :=
              ENNReal.toReal_mono hp1.1 (lintegral_mono_set
                (Set.prod_mono (Ioc_subset_Ioc_right hs.2) Subset.rfl))
            have hn_le : prmCoordNeg (Ioc 0 s ×ˢ B) i ω ≤ prmCoordNeg (Ioc 0 1 ×ˢ B) i ω :=
              ENNReal.toReal_mono hp1.2 (lintegral_mono_set
                (Set.prod_mono (Ioc_subset_Ioc_right hs.2) Subset.rfl))
            have hterm : |prmCoordPos (Ioc 0 s ×ˢ B) i ω - prmCoordNeg (Ioc 0 s ×ˢ B) i ω| ≤
                prmCoordPos (Ioc 0 1 ×ˢ B) i ω + prmCoordNeg (Ioc 0 1 ×ˢ B) i ω := by
              have hp0 : 0 ≤ prmCoordPos (Ioc 0 s ×ˢ B) i ω := ENNReal.toReal_nonneg
              have hn0 : 0 ≤ prmCoordNeg (Ioc 0 s ×ˢ B) i ω := ENNReal.toReal_nonneg
              exact abs_le.2 ⟨by linarith, by linarith⟩
            exact hterm.trans (Finset.single_le_sum
              (f := fun j : Fin d ↦ prmCoordPos (Ioc 0 1 ×ˢ B) j ω +
                prmCoordNeg (Ioc 0 1 ×ˢ B) j ω)
              (fun _ _ ↦ add_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
              (Finset.mem_univ i))
          have hsq : ‖prmVecSum (Ioc 0 s ×ˢ B) ω‖ ^ 2 ≤ (Real.sqrt d * C₁) ^ 2 := by
            rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, mul_pow,
              Real.sq_sqrt (Nat.cast_nonneg d)]
            calc ∑ i : Fin d, prmVecSum (Ioc 0 s ×ˢ B) ω i * prmVecSum (Ioc 0 s ×ˢ B) ω i
                ≤ ∑ _i : Fin d, C₁ ^ 2 := Finset.sum_le_sum fun i _ ↦ by
                  have hci := mul_self_le_mul_self (abs_nonneg _) (hcoord_le i)
                  rwa [abs_mul_abs_self, ← sq C₁] at hci
              _ = (d : ℝ) * C₁ ^ 2 := by simp
          nlinarith [norm_nonneg (prmVecSum (Ioc 0 s ×ˢ B) ω),
            mul_nonneg (Real.sqrt_nonneg d) hC₁]
        have h2 : ‖prmVecCompTrunc ν n s ω‖ ≤ Real.sqrt d * C₁ + ‖∫ x in B, x ∂ν‖ := by
          simp only [prmVecCompTrunc_def, prmVecCompBand_def, hs.1, ↓reduceIte]
          refine (norm_sub_le _ _).trans (add_le_add hsum_le ?_)
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hs.1]
          exact mul_le_of_le_one_left (norm_nonneg _) hs.2
        linarith
      · refine ⟨0, le_rfl, fun s _ ↦ ?_⟩
        classical simp [smallJumpLevyPath, hω]
    obtain ⟨M, hM0, hM⟩ := hbdd
    let f : ℝ → Ed := fun s ↦ if 0 ≤ s then smallJumpLevyPath ν s ω else 0
    have hf_meas : Measurable f := hjoint_real.comp (measurable_id.prodMk measurable_const)
    let g : ℝ → ℝ := fun s ↦ ‖f s‖
    have hg_meas : Measurable g := continuous_norm.measurable.comp hf_meas
    have hg_int : IntegrableOn g (Ioc 0 1) :=
      Integrable.of_bound hg_meas.aestronglyMeasurable M
        ((ae_restrict_iff' measurableSet_Ioc).2 (ae_of_all _ fun s hs ↦ by
          dsimp [g, f]
          rw [ite_eq_left_iff.2 fun h ↦ absurd hs.1.le h, abs_of_nonneg (norm_nonneg _)]
          exact hM s ⟨hs.1.le, hs.2⟩))
    have hg2_int : IntegrableOn (fun s ↦ (g s) ^ 2) (Ioc 0 1) :=
      Integrable.of_bound (hg_meas.pow_const 2).aestronglyMeasurable (M ^ 2)
        ((ae_restrict_iff' measurableSet_Ioc).2 (ae_of_all _ fun s hs ↦ by
          dsimp [g, f]
          rw [ite_eq_left_iff.2 fun h ↦ absurd hs.1.le h, abs_of_nonneg (sq_nonneg _)]
          exact pow_le_pow_left₀ (norm_nonneg _) (hM s ⟨hs.1.le, hs.2⟩) 2))
    let c : ℝ := ∫ s in Ioc (0 : ℝ) 1, g s
    have hc_nn : 0 ≤ c := setIntegral_nonneg measurableSet_Ioc fun _ _ ↦ norm_nonneg _
    have hnorm_le_c : ‖∫ s in (0 : ℝ)..1, smallJumpLevyPath ν s ω‖ ≤ c := by
      rw [intervalIntegral.integral_of_le zero_le_one,
        show (∫ s in Ioc (0 : ℝ) 1, smallJumpLevyPath ν s ω) = ∫ s in Ioc (0 : ℝ) 1, f s from
          setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ by simp [f, hs.1.le]]
      exact norm_integral_le_integral_norm f
    have hc2_le : c ^ 2 ≤ ∫ s in Ioc (0 : ℝ) 1, (g s) ^ 2 := by
      have hnn : 0 ≤ ∫ s in Ioc (0 : ℝ) 1, (g s - c) ^ 2 :=
        setIntegral_nonneg measurableSet_Ioc fun s _ ↦ sq_nonneg (g s - c)
      have h2cg : IntegrableOn (fun s ↦ (2 * c) * g s) (Ioc 0 1) := hg_int.const_mul (2 * c)
      have h12 : IntegrableOn (fun s ↦ (g s) ^ 2 - (2 * c) * g s) (Ioc 0 1) := hg2_int.sub h2cg
      have hc2i : IntegrableOn (fun _ : ℝ ↦ c ^ 2) (Ioc 0 1) :=
        integrableOn_const measure_Ioc_lt_top.ne
      have hexp : ∫ s in Ioc (0 : ℝ) 1, (g s - c) ^ 2 =
          ((∫ s in Ioc (0 : ℝ) 1, (g s) ^ 2) - (2 * c) * c) + c ^ 2 := by
        rw [show (fun s : ℝ ↦ (g s - c) ^ 2) =
            fun s ↦ ((g s) ^ 2 - (2 * c) * g s) + c ^ 2 from funext fun s ↦ by ring,
          integral_add h12 hc2i, integral_sub hg2_int h2cg, integral_const_mul,
          setIntegral_const, Real.volume_real_Ioc_of_le zero_le_one, sub_zero, one_smul]
      rw [hexp] at hnn
      nlinarith
    rw [← ofReal_integral_eq_lintegral_ofReal hg2_int (ae_of_all _ fun _ ↦ sq_nonneg _)]
    exact ENNReal.ofReal_le_ofReal ((pow_le_pow_left₀ (norm_nonneg _) hnorm_le_c 2).trans hc2_le)
  have hsq_nu : Integrable (fun x : Ed ↦ ‖x‖ ^ 2) ν :=
    integrable_norm_sq_of_isLevyMeasure_closedBall hν hsupp
  have hnu_nn : 0 ≤ ∫ x, ‖x‖ ^ 2 ∂ν := integral_nonneg fun _ ↦ sq_nonneg _
  have hlin_le : ∫⁻ ω, ENNReal.ofReal (‖∫ s in (0 : ℝ)..1, smallJumpLevyPath ν s ω‖ ^ 2) ∂P ≤
      ENNReal.ofReal (∫ x, ‖x‖ ^ 2 ∂ν) := by
    let F_sw : Measure (ℝ × Ed) → ℝ → ℝ≥0∞ :=
      fun ω s ↦ ENNReal.ofReal (‖if 0 ≤ s then smallJumpLevyPath ν s ω else 0‖ ^ 2)
    have hF_meas : Measurable (Function.uncurry F_sw) :=
      ENNReal.measurable_ofReal.comp
        ((continuous_norm.measurable.comp
          (hjoint_real.comp MeasurableEquiv.prodComm.measurable)).pow_const 2)
    calc ∫⁻ ω, ENNReal.ofReal (‖∫ s in (0 : ℝ)..1, smallJumpLevyPath ν s ω‖ ^ 2) ∂P
        ≤ ∫⁻ ω, (∫⁻ s in Ioc (0 : ℝ) 1, F_sw ω s ∂volume) ∂P :=
          lintegral_mono hcs_pt
      _ = ∫⁻ s in Ioc (0 : ℝ) 1, (∫⁻ ω, F_sw ω s ∂P) ∂volume :=
          lintegral_lintegral_swap hF_meas.aemeasurable
      _ ≤ ∫⁻ _s in Ioc (0 : ℝ) 1, ENNReal.ofReal (∫ x, ‖x‖ ^ 2 ∂ν) := by
          refine setLIntegral_mono_ae aemeasurable_const (ae_of_all _ fun s hs ↦ ?_)
          dsimp only [F_sw]
          simp only [hs.1.le, ↓reduceIte]
          have hiso := integral_norm_sq_smallJumpLevyPath hν hsupp hC_ν hδ hshell hs.1.le
          have hsqP : Integrable (fun ω ↦ ‖smallJumpLevyPath ν s ω‖ ^ 2) P :=
            hiso.1.integrable_norm_pow'
          rw [← ofReal_integral_eq_lintegral_ofReal hsqP (ae_of_all _ fun _ ↦ sq_nonneg _),
            hiso.2]
          exact ENNReal.ofReal_le_ofReal (mul_le_of_le_one_left hnu_nn hs.2)
      _ = ENNReal.ofReal (∫ x, ‖x‖ ^ 2 ∂ν) := by
          rw [setLIntegral_const, Real.volume_Ioc, sub_zero, ENNReal.ofReal_one, mul_one]
  have hint_pos : Integrable (fun ω ↦ ‖∫ s in (0 : ℝ)..1, smallJumpLevyPath ν s ω‖ ^ 2) P := by
    refine ⟨((continuous_norm.measurable.comp hpos_meas).pow_const 2).aestronglyMeasurable, ?_⟩
    simpa only [HasFiniteIntegral, ← ofReal_norm, Real.norm_of_nonneg (sq_nonneg _)] using
      hlin_le.trans_lt ENNReal.ofReal_lt_top
  have hle_pos : ∫ ω, ‖∫ s in (0 : ℝ)..1, smallJumpLevyPath ν s ω‖ ^ 2 ∂P ≤ ∫ x, ‖x‖ ^ 2 ∂ν := by
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ ↦ sq_nonneg _)
      hint_pos.aestronglyMeasurable]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hlin_le).trans_eq
      (ENNReal.toReal_ofReal hnu_nn)
  have hiso1 := integral_norm_sq_smallJumpLevyPath hν hsupp hC_ν hδ hshell zero_le_one
  have hint_vel : Integrable (fun ω ↦ ‖smallJumpLevyPath ν 1 ω‖ ^ 2) P :=
    hiso1.1.integrable_norm_pow'
  have hkin_eq : (fun ω ↦ ‖kineticPath (fun s ↦ smallJumpLevyPath ν s ω) 1‖ ^ 2) =
      fun ω ↦ ‖∫ s in (0 : ℝ)..1, smallJumpLevyPath ν s ω‖ ^ 2 +
        ‖smallJumpLevyPath ν 1 ω‖ ^ 2 := by
    ext ω
    simpa [kineticPath_def, phaseVec_def] using
      WithLp.prod_norm_sq_eq_of_L2 (kineticPath (fun s ↦ smallJumpLevyPath ν s ω) 1)
  refine ⟨hint_pos, hle_pos, hkin_eq ▸ hint_pos.add hint_vel, ?_⟩
  rw [hkin_eq, integral_add hint_pos hint_vel, hiso1.2, one_mul]
  linarith

private lemma exp_sub_one_sub_le_sq_mul_exp (u : ℝ) :
    0 ≤ Real.exp u - 1 - u ∧ Real.exp u - 1 - u ≤ u ^ 2 * Real.exp |u| := by
  have hnn : 0 ≤ Real.exp u - 1 - u := by linarith [Real.add_one_le_exp u]
  refine ⟨hnn, ?_⟩
  rcases le_or_gt 0 u with hu | hu
  · rw [abs_of_nonneg hu]
    let f : ℝ → ℝ := fun y ↦ y ^ 2 * Real.exp y - Real.exp y + 1 + y
    let f' : ℝ → ℝ := fun y ↦ (y ^ 2 + 2 * y - 1) * Real.exp y + 1
    let f'' : ℝ → ℝ := fun y ↦ (y ^ 2 + 4 * y + 1) * Real.exp y
    have hdf' : ∀ y : ℝ, HasDerivAt f' (f'' y) y := fun y ↦ by
      have h1 : HasDerivAt (fun z : ℝ ↦ z ^ 2 + 2 * z - 1) (2 * y + 2) y := by
        simpa using (((hasDerivAt_pow 2 y).add ((hasDerivAt_id y).const_mul 2)).sub_const 1)
      have h2 := (h1.mul (Real.hasDerivAt_exp y)).add_const 1
      convert h2 using 1; dsimp [f'']; ring
    have hf'_mono : MonotoneOn f' (Ici 0) :=
      monotoneOn_of_deriv_nonneg (convex_Ici 0) (fun y _ ↦ (hdf' y).continuousAt.continuousWithinAt)
        (fun y _ ↦ (hdf' y).differentiableAt.differentiableWithinAt) fun y hy ↦ by
          rw [interior_Ici] at hy; have hy0 : 0 < y := hy; rw [(hdf' y).deriv]; dsimp [f'']
          positivity
    have hdf : ∀ y : ℝ, HasDerivAt f (f' y) y := fun y ↦ by
      have h1 : HasDerivAt (fun z : ℝ ↦ z ^ 2 * Real.exp z)
          ((2 : ℝ) * y ^ (2 - 1) * Real.exp y + y ^ 2 * Real.exp y) y :=
        (hasDerivAt_pow 2 y).mul (Real.hasDerivAt_exp y)
      have h2 := ((h1.sub (Real.hasDerivAt_exp y)).add_const 1).add (hasDerivAt_id y)
      rw [show f' y = ((2 : ℝ) * y ^ (2 - 1) * Real.exp y + y ^ 2 * Real.exp y -
          Real.exp y + 1) by dsimp [f']; norm_num; ring]
      exact h2.congr_of_eventuallyEq (Eventually.of_forall fun x ↦ by simp [f])
    have hf_mono : MonotoneOn f (Ici 0) :=
      monotoneOn_of_deriv_nonneg (convex_Ici 0) (fun y _ ↦ (hdf y).continuousAt.continuousWithinAt)
        (fun y _ ↦ (hdf y).differentiableAt.differentiableWithinAt) fun y hy ↦ by
          rw [interior_Ici] at hy; have hy0 : 0 < y := hy; rw [(hdf y).deriv]
          exact (show f' 0 = 0 by simp [f']) ▸ hf'_mono (le_rfl : (0 : ℝ) ≤ 0) hy0.le hy0.le
    have hfu : 0 ≤ f u := (show f 0 = 0 by simp [f]) ▸ hf_mono (le_rfl : (0 : ℝ) ≤ 0) hu hu
    dsimp [f] at hfu; linarith
  · have hv : 0 < -u := neg_pos.2 hu
    rw [abs_of_neg hu]
    let g : ℝ → ℝ := fun y ↦ y ^ 2 - (Real.exp (-y) - 1 + y)
    let g' : ℝ → ℝ := fun y ↦ 2 * y + Real.exp (-y) - 1
    have hdg : ∀ y : ℝ, HasDerivAt g (g' y) y := fun y ↦ by
      have h1 := ((Real.hasDerivAt_exp (-y)).comp y (hasDerivAt_id y).neg).sub_const 1
      have h2 := (hasDerivAt_pow 2 y).sub (h1.add (hasDerivAt_id y))
      rw [show g' y = (2 : ℝ) * y ^ (2 - 1) - (Real.exp (-y) * -1 + 1) by
        dsimp [g']; norm_num; ring]
      exact h2.congr_of_eventuallyEq (Eventually.of_forall fun x ↦ by simp [g])
    have hg_mono : MonotoneOn g (Ici 0) :=
      monotoneOn_of_deriv_nonneg (convex_Ici 0) (fun y _ ↦ (hdg y).continuousAt.continuousWithinAt)
        (fun y _ ↦ (hdg y).differentiableAt.differentiableWithinAt) fun y hy ↦ by
          rw [interior_Ici] at hy; have hy0 : 0 < y := hy; rw [(hdg y).deriv]; dsimp [g']
          linarith [Real.add_one_le_exp (-y)]
    have hgu : 0 ≤ g (-u) := (show g 0 = 0 by simp [g]) ▸ hg_mono (le_rfl : (0 : ℝ) ≤ 0) hv.le hv.le
    dsimp [g] at hgu
    exact (show Real.exp u - 1 - u ≤ u ^ 2 by simpa using hgu).trans
      (le_mul_of_one_le_right (sq_nonneg u) (Real.one_le_exp hv.le))

/-- Exponential Laplace / MGF bound for the compensated small-jump Lévy process supported in the
unit ball (`\label{Claim}`, Sato Theorem 26.1 input): for all $t \ge 0$ and $w \in \mathbb{R}^d$,
$\mathbb{E}[\exp\langle w, L_t^{(0)}\rangle] \le
  \exp(t \|w\|^2 e^{\|w\|} \int \|x\|^2\,\mathrm{d}\nu)$. -/
theorem integral_exp_inner_smallJumpLevyPath_le {ν : Measure Ed} [SigmaFinite ν]
    (hν : IsLevyMeasure ν) (hsupp : ν (closedBall (0 : Ed) 1)ᶜ = 0)
    {C_ν δ : ℝ} (hC_ν : 0 ≤ C_ν) (hδ : 0 < δ)
    (hshell : ∀ k : ℕ, ∫ x in dyadicJumpShell k, ‖x‖ ^ 2 ∂ν ≤ C_ν * ((2 : ℝ)⁻¹ ^ k) ^ δ)
    {t : ℝ} (ht : 0 ≤ t) (w : Ed) :
    Integrable (fun ω ↦ Real.exp ⟪w, smallJumpLevyPath ν t ω⟫) (smallJumpPrmLaw ν) ∧
      ∫ ω, Real.exp ⟪w, smallJumpLevyPath ν t ω⟫ ∂smallJumpPrmLaw ν ≤
        Real.exp (t * ‖w‖ ^ 2 * Real.exp ‖w‖ * ∫ x, ‖x‖ ^ 2 ∂ν) := by
  let P := smallJumpPrmLaw ν
  have hsq_nu : Integrable (fun x : Ed ↦ ‖x‖ ^ 2) ν :=
    integrable_norm_sq_of_isLevyMeasure_closedBall hν hsupp
  let fw : Ed →+ ℝ := (innerSL ℝ w).toLinearMap.toAddMonoidHom
  have hfw_apply : ∀ x : Ed, fw x = ⟪w, x⟫ := fun _ ↦ rfl
  have hfw_meas : Measurable fw := (innerSL ℝ w).continuous.measurable
  have hmgf_n : ∀ n : ℕ,
      ∫⁻ ω, ENNReal.ofReal (Real.exp ⟪w, prmVecCompTrunc ν n t ω⟫) ∂P ≤
        ENNReal.ofReal (Real.exp (t * ‖w‖ ^ 2 * Real.exp ‖w‖ * ∫ x, ‖x‖ ^ 2 ∂ν)) := by
    intro n
    let B := dyadicJumpTruncSet (d := d) n
    have hB : MeasurableSet B := measurableSet_dyadicJumpTruncSet n
    have hBfin : ν B < ∞ := measure_dyadicJumpTruncSet_lt_top hν n
    have hBsub : B ⊆ closedBall (0 : Ed) 1 := dyadicJumpTruncSet_subset_closedBall n
    have haux := integrableOn_shell_aux hν hsupp hB hBsub hBfin
    let μ : Measure Ed := ENNReal.ofReal t • ν.restrict B
    have hμfin : μ univ < ∞ := by simpa [μ] using ENNReal.mul_lt_top ENNReal.ofReal_lt_top hBfin
    have : IsFiniteMeasure μ := ⟨hμfin⟩
    have hlaw := hasLaw_prmVecSum_Ioc hB hBfin (le_rfl : (0 : ℝ) ≤ 0) (t := t)
    rw [sub_zero] at hlaw
    by_cases hμ0 : μ univ = 0
    · have hlaw0 : HasLaw (prmVecSum (Ioc 0 t ×ˢ B)) (Measure.dirac 0) P := by
        simpa [μ, hμ0] using hlaw
      have hae0 : prmVecSum (Ioc 0 t ×ˢ B) =ᵐ[P] fun _ ↦ (0 : Ed) :=
        (ae_map_iff hlaw0.aemeasurable (measurableSet_singleton 0)).1 (by rw [hlaw0.map_eq]; simp)
      have hμ_zero : μ = 0 := Measure.measure_univ_eq_zero.1 hμ0
      have hdrift0 : t • ∫ x in B, x ∂ν = 0 := by
        have h1 : ∫ x, x ∂μ = t • ∫ x in B, x ∂ν := by
          simp [μ, integral_smul_measure, ENNReal.toReal_ofReal ht]
        rw [← h1, hμ_zero, integral_zero_measure]
      have hae_one : (fun ω ↦ ENNReal.ofReal (Real.exp ⟪w, prmVecCompTrunc ν n t ω⟫)) =ᵐ[P]
          fun _ ↦ 1 := by
        filter_upwards [hae0] with ω hω
        simp [prmVecCompTrunc_def, B, prmVecCompBand_def, ht, hω, hdrift0]
      rw [lintegral_congr_ae hae_one, lintegral_const, measure_univ, one_mul, ← ENNReal.ofReal_one]
      refine ENNReal.ofReal_le_ofReal (Real.one_le_exp ?_)
      exact mul_nonneg (mul_nonneg (mul_nonneg ht (sq_nonneg ‖w‖)) (Real.exp_pos ‖w‖).le)
        (integral_nonneg fun _ ↦ sq_nonneg _)
    · have hae_B : ∀ᵐ x ∂μ, x ∈ B := by
        rw [ae_iff]
        change μ Bᶜ = 0
        simp [μ, Measure.restrict_apply hB.compl]
      have hexp_μ : Integrable (fun x : Ed ↦ Real.exp (1 * fw x)) μ :=
        Integrable.of_bound (Real.continuous_exp.measurable.comp
          (measurable_const.mul hfw_meas)).aestronglyMeasurable (Real.exp ‖w‖)
          (hae_B.mono fun x hx ↦ by
            rw [one_mul, hfw_apply, Real.norm_of_nonneg (Real.exp_pos _).le]
            have hx1 : ‖x‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hBsub hx
            exact Real.exp_le_exp.2 ((le_abs_self _).trans
              ((abs_real_inner_le_norm w x).trans (mul_le_of_le_one_right (norm_nonneg w) hx1))))
      have hmgf_cond := TauCeti.Probability.mgf_compoundPoissonMeasure_cond (μ := μ)
        hfw_meas (s := univ) hμfin.ne (t := 1) hexp_μ.integrableOn
      have hcond_int : Integrable (fun x : Ed ↦ Real.exp (1 * fw x)) (μ[|univ]) := by
        rw [ProbabilityTheory.cond, Measure.restrict_univ]
        exact hexp_μ.smul_measure (ENNReal.inv_ne_top.2 hμ0)
      have hcp_int := TauCeti.Probability.integrable_exp_mul_compoundPoissonMeasure
        (μ univ).toNNReal hfw_meas hcond_int
      have hsum_int : Integrable (fun ω ↦ Real.exp ⟪w, prmVecSum (Ioc 0 t ×ˢ B) ω⟫) P := by
        have hm := hlaw.map_eq ▸ hcp_int
        simpa only [Function.comp_def, one_mul, hfw_apply] using
          (integrable_map_measure hm.aestronglyMeasurable hlaw.aemeasurable).1 hm
      have hsum_mgf : ∫ ω, Real.exp ⟪w, prmVecSum (Ioc 0 t ×ˢ B) ω⟫ ∂P =
          Real.exp (∫ x, Real.exp ⟪w, x⟫ ∂μ - μ.real univ) := by
        have hm : ∫ y, Real.exp (1 * fw y) ∂(P.map (prmVecSum (Ioc 0 t ×ˢ B))) =
            Real.exp (∫ x in univ, Real.exp (1 * fw x) ∂μ - μ.real univ) := by
          rw [hlaw.map_eq]; exact hmgf_cond
        rw [integral_map hlaw.aemeasurable (hlaw.map_eq ▸ hcp_int).aestronglyMeasurable] at hm
        simpa only [one_mul, hfw_apply, Measure.restrict_univ] using hm
      let c : Ed := t • ∫ x in B, x ∂ν
      have htr_int : Integrable (fun ω ↦ Real.exp ⟪w, prmVecCompTrunc ν n t ω⟫) P := by
        refine (hsum_int.const_mul (Real.exp (-⟪w, c⟫))).congr (ae_of_all _ fun ω ↦ ?_)
        simp only [prmVecCompTrunc_def, B, prmVecCompBand_def, ht, ↓reduceIte, c, inner_sub_right]
        rw [sub_eq_add_neg, Real.exp_add, mul_comm]
      rw [← ofReal_integral_eq_lintegral_ofReal htr_int (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)]
      have hexp_B : IntegrableOn (fun x : Ed ↦ Real.exp ⟪w, x⟫) B ν := by
        have : IsFiniteMeasure (ν.restrict B) := isFiniteMeasure_restrict.2 hBfin.ne
        exact Integrable.of_bound (Real.continuous_exp.measurable.comp
          (innerSL ℝ w).continuous.measurable).aestronglyMeasurable (Real.exp ‖w‖)
          ((ae_restrict_iff' hB).2 (ae_of_all _ fun x hx ↦ by
            rw [Real.norm_of_nonneg (Real.exp_pos _).le]
            have hx1 : ‖x‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hBsub hx
            exact Real.exp_le_exp.2 ((le_abs_self _).trans ((abs_real_inner_le_norm w x).trans
              (mul_le_of_le_one_right (norm_nonneg w) hx1)))))
      have htr_val : ∫ ω, Real.exp ⟪w, prmVecCompTrunc ν n t ω⟫ ∂P =
          Real.exp (t * ∫ x in B, (Real.exp ⟪w, x⟫ - 1 - ⟪w, x⟫) ∂ν) := by
        have h1 : (fun ω ↦ Real.exp ⟪w, prmVecCompTrunc ν n t ω⟫) =
            fun ω ↦ Real.exp (-⟪w, c⟫) * Real.exp ⟪w, prmVecSum (Ioc 0 t ×ˢ B) ω⟫ := by
          ext ω
          simp only [prmVecCompTrunc_def, B, prmVecCompBand_def, ht, ↓reduceIte, c, inner_sub_right]
          rw [sub_eq_add_neg, Real.exp_add, mul_comm]
        rw [h1, integral_const_mul, hsum_mgf, ← Real.exp_add]
        congr 1
        have h1_B : IntegrableOn (fun _ : Ed ↦ (1 : ℝ)) B ν := integrableOn_const hBfin.ne
        have hw_B : IntegrableOn (fun x : Ed ↦ ⟪w, x⟫) B ν := (innerSL ℝ w).integrable_comp haux.2.1
        have hμ_exp : ∫ x, Real.exp ⟪w, x⟫ ∂μ = t * ∫ x in B, Real.exp ⟪w, x⟫ ∂ν := by
          simp [μ, integral_smul_measure, ENNReal.toReal_ofReal ht]
        have hμ_univ : μ.real univ = t * ∫ _x in B, (1 : ℝ) ∂ν := by
          simp [μ, measureReal_def, ENNReal.toReal_ofReal ht]
        have hc_eq : ⟪w, c⟫ = t * ∫ x in B, ⟪w, x⟫ ∂ν := by
          dsimp [c]
          rw [real_inner_smul_right]
          congr 1
          exact ((innerSL ℝ w).integral_comp_comm haux.2.1).symm
        have hexp_1 : IntegrableOn (fun x : Ed ↦ Real.exp ⟪w, x⟫ - 1) B ν := hexp_B.sub h1_B
        have hint_rhs_eq : ∫ x in B, (Real.exp ⟪w, x⟫ - 1 - ⟪w, x⟫) ∂ν =
            (∫ x in B, Real.exp ⟪w, x⟫ ∂ν - ∫ _x in B, (1 : ℝ) ∂ν) - ∫ x in B, ⟪w, x⟫ ∂ν := by
          rw [show (fun x : Ed ↦ Real.exp ⟪w, x⟫ - 1 - ⟪w, x⟫) =
              fun x ↦ (Real.exp ⟪w, x⟫ - 1) - ⟪w, x⟫ from rfl,
            integral_sub hexp_1 hw_B, integral_sub hexp_B h1_B]
        rw [hμ_exp, hμ_univ, hc_eq, hint_rhs_eq]
        ring
      rw [htr_val]
      refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
      have hint_lhs : IntegrableOn (fun x : Ed ↦ Real.exp ⟪w, x⟫ - 1 - ⟪w, x⟫) B ν :=
        (hexp_B.sub (integrableOn_const hBfin.ne)).sub ((innerSL ℝ w).integrable_comp haux.2.1)
      have hint_rhs : IntegrableOn (fun x : Ed ↦ ‖w‖ ^ 2 * Real.exp ‖w‖ * ‖x‖ ^ 2) B ν :=
        haux.2.2.const_mul _
      have hle_B : ∫ x in B, (Real.exp ⟪w, x⟫ - 1 - ⟪w, x⟫) ∂ν ≤
          ‖w‖ ^ 2 * Real.exp ‖w‖ * ∫ x, ‖x‖ ^ 2 ∂ν := by
        calc ∫ x in B, (Real.exp ⟪w, x⟫ - 1 - ⟪w, x⟫) ∂ν
            ≤ ∫ x in B, (‖w‖ ^ 2 * Real.exp ‖w‖ * ‖x‖ ^ 2) ∂ν := by
              refine setIntegral_mono_on hint_lhs hint_rhs hB fun x hx ↦ ?_
              have hx1 : ‖x‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hBsub hx
              have habs : |⟪w, x⟫| ≤ ‖w‖ * ‖x‖ := abs_real_inner_le_norm w x
              have habs1 : |⟪w, x⟫| ≤ ‖w‖ :=
                habs.trans (mul_le_of_le_one_right (norm_nonneg w) hx1)
              have hsq_in : ⟪w, x⟫ ^ 2 ≤ ‖w‖ ^ 2 * ‖x‖ ^ 2 := by
                rw [← sq_abs ⟪w, x⟫, ← mul_pow]
                exact pow_le_pow_left₀ (abs_nonneg _) habs 2
              refine (exp_sub_one_sub_le_sq_mul_exp ⟪w, x⟫).2.trans ?_
              calc ⟪w, x⟫ ^ 2 * Real.exp |⟪w, x⟫|
                  ≤ (‖w‖ ^ 2 * ‖x‖ ^ 2) * Real.exp ‖w‖ :=
                    mul_le_mul hsq_in (Real.exp_le_exp.2 habs1) (Real.exp_pos _).le
                      (mul_nonneg (sq_nonneg _) (sq_nonneg _))
                _ = ‖w‖ ^ 2 * Real.exp ‖w‖ * ‖x‖ ^ 2 := by ring
          _ = ‖w‖ ^ 2 * Real.exp ‖w‖ * ∫ x in B, ‖x‖ ^ 2 ∂ν := integral_const_mul _ _
          _ ≤ ‖w‖ ^ 2 * Real.exp ‖w‖ * ∫ x, ‖x‖ ^ 2 ∂ν :=
              mul_le_mul_of_nonneg_left
                (setIntegral_le_integral hsq_nu (ae_of_all _ fun _ ↦ sq_nonneg _))
                (mul_nonneg (sq_nonneg _) (Real.exp_pos _).le)
      calc t * ∫ x in B, (Real.exp ⟪w, x⟫ - 1 - ⟪w, x⟫) ∂ν
          ≤ t * (‖w‖ ^ 2 * Real.exp ‖w‖ * ∫ x, ‖x‖ ^ 2 ∂ν) :=
            mul_le_mul_of_nonneg_left hle_B ht
        _ = t * ‖w‖ ^ 2 * Real.exp ‖w‖ * ∫ x, ‖x‖ ^ 2 ∂ν := by ring
  let fn : ℕ → Measure (ℝ × Ed) → ℝ≥0∞ :=
    fun n ω ↦ ENNReal.ofReal (Real.exp ⟪w, prmVecCompTrunc ν n t ω⟫)
  have hfn_meas : ∀ n : ℕ, AEMeasurable (fn n) P := fun n ↦
    (ENNReal.measurable_ofReal.comp
      (Real.continuous_exp.measurable.comp
        ((innerSL ℝ w).continuous.measurable.comp (measurable_prmVecCompTrunc ν n t)))).aemeasurable
  have hae_lim : ∀ᵐ ω ∂P, ENNReal.ofReal (Real.exp ⟪w, smallJumpLevyPath ν t ω⟫) ≤
      liminf (fun n ↦ fn n ω) atTop := by
    filter_upwards [ae_mem_smallJumpGoodSet hν hsupp hC_ν hδ hshell] with ω hω
    obtain ⟨N, hN⟩ := exists_nat_ge t
    have htend : Tendsto (fun n ↦ fn n ω) atTop
        (𝓝 (ENNReal.ofReal (Real.exp ⟪w, smallJumpLevyPath ν t ω⟫))) :=
      (ENNReal.continuous_ofReal.comp
        (Real.continuous_exp.comp (innerSL ℝ w).continuous)).continuousAt.tendsto.comp
        ((tendstoUniformlyOn_prmVecCompTrunc hω N).tendsto_at ⟨ht, hN⟩)
    exact htend.liminf_eq.ge
  have hfatou : ∫⁻ ω, ENNReal.ofReal (Real.exp ⟪w, smallJumpLevyPath ν t ω⟫) ∂P ≤
      ENNReal.ofReal (Real.exp (t * ‖w‖ ^ 2 * Real.exp ‖w‖ * ∫ x, ‖x‖ ^ 2 ∂ν)) :=
    (lintegral_mono_ae hae_lim).trans
      ((lintegral_liminf_le' hfn_meas).trans
        (liminf_le_of_frequently_le' (Frequently.of_forall hmgf_n)))
  have hint : Integrable (fun ω ↦ Real.exp ⟪w, smallJumpLevyPath ν t ω⟫) P := by
    refine ⟨(Real.continuous_exp.measurable.comp
      ((innerSL ℝ w).continuous.measurable.comp
        (measurable_smallJumpLevyPath ν t))).aestronglyMeasurable, ?_⟩
    simpa only [HasFiniteIntegral, ← ofReal_norm, Real.norm_of_nonneg (Real.exp_pos _).le] using
      hfatou.trans_lt ENNReal.ofReal_lt_top
  refine ⟨hint, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)
    hint.aestronglyMeasurable]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hfatou).trans_eq
    (ENNReal.toReal_ofReal (Real.exp_pos _).le)

end SmallJumpLevyProcess

end Papers.arxiv_2410_18614

