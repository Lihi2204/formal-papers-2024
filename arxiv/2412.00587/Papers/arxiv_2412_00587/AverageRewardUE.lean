module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lukasz Stettner, "Stability of long run
   functionals with respect to stationary Markov controls", arXiv:2412.00587,
   https://arxiv.org/abs/2412.00587. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Measure.Tight
public import Mathlib.Topology.ContinuousMap.Bounded.Basic
public import Papers.arxiv_2412_00587.Defs
public import Papers.arxiv_2412_00587.TotalVariation

import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.Probability.Kernel.MeasurableIntegral
import Mathlib.Topology.Order.LiminfLimsup
import PaperLib.Probability.Diffusion.PropagationOfChaos.Basic
import TauCeti.MeasureTheory.Integral.Bind
import TauCeti.MeasureTheory.Measure.TotalVariation.Basic
import TauCeti.Probability.Process.MarkovChain
import TauCeti.Topology.UniformSpace.UniformConvergence.Comp

/-!
# Feller Weak Continuity and Uniformly Ergodic Average Reward

Formalizes Lemma 1 (weak continuity of unique invariant measures of Feller controlled Markov
kernels under uniform convergence on compact sets and tightness), the average-reward ergodic limit
`J_x(u) = ∫ c(y, u(y)) π^u(dy)` under `(UE)` (and more generally under geometric total-variation
convergence), and Theorem 1 (total-variation convergence of invariant measures and continuity of
average-reward functionals under `(UE)` and `(m1)`) from Sections 1–2 of Lukasz Stettner,
*Stability of long run functionals with respect to stationary Markov controls*
(`arXiv:2412.00587`), proven under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`). Remark 1 (weighted total-variation ergodicity) is formalized separately in
`Papers.arxiv_2412_00587.WeightedAverageReward`.

## Main declarations

* `Papers.arxiv_2412_00587.tendsto_integral_invariant_of_feller_tight`: Lemma 1 (`main.tex`
  lines 141–159) via Prokhorov compactness and uniform convergence on compact sets.
* `Papers.arxiv_2412_00587.averageRewardFunctional_eq_integral_of_tvDist_tendsto`: ergodic
  identification `J_x(u) = ∫ c(y, u(y)) π(dy)` under pointwise total-variation convergence.
* `Papers.arxiv_2412_00587.averageRewardFunctional_eq_integral_invariantMeasureUE`: ergodic
  identification `J_x(u) = ∫ c(y, u(y)) π^u(dy)` under `(UE)` (`main.tex` lines 112, 229).
* `Papers.arxiv_2412_00587.tendsto_invariantMeasure_tvDist_of_rate`: total-variation convergence
  of invariant measures admitting a uniform geometric ergodicity rate.
* `Papers.arxiv_2412_00587.tendsto_invariantMeasureUE_tvDist`,
  `Papers.arxiv_2412_00587.tendsto_invariantMeasureUE_iSup_abs`,
  `Papers.arxiv_2412_00587.tendsto_averageRewardFunctional_of_UE`: Theorem 1 (`main.tex` lines
  223–246).

## Source correspondence

`main.tex` (`arXiv:2412.00587`):
* Section 1, Lemma 1 (lines 141–159): `tendsto_integral_invariant_of_feller_tight`.
* Section 2, Theorem 1 (lines 223–246):
  `averageRewardFunctional_eq_integral_of_tvDist_tendsto`,
  `averageRewardFunctional_eq_integral_invariantMeasureUE`,
  `tendsto_invariantMeasure_tvDist_of_rate`, `tendsto_invariantMeasureUE_tvDist`,
  `tendsto_invariantMeasureUE_iSup_abs`, `tendsto_averageRewardFunctional_of_UE`.

## Formalization Notes

In Lemma 1 (`main.tex` lines 141–159), pointwise convergence `u_n(x) → u(x)` alone does not
suffice for `sup_{x ∈ K} |∫ f(y) P^{u_n(x)}(x, dy) - ∫ f(y) P^{u(x)}(x, dy)| → 0` on compact sets
`K` (see `README.md#formalization-notes` and `ErrataExamples.lean`). Accordingly, Lemma 1 is
formalized with uniform convergence of `u_n` to `u` on compact subsets of `E`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set TauCeti BoundedContinuousFunction
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2412_00587

/-! ### Lemma 1: Feller Controlled Kernels and Tightness -/

section FellerLemma1

private lemma abs_integral_kernel_le_norm {E U : Type*} [TopologicalSpace E] [MeasurableSpace E]
    [BorelSpace E] [MeasurableSpace U] (P : Kernel (E × U) E) [IsMarkovKernel P]
    (f : E →ᵇ ℝ) (p : E × U) :
    |∫ y, f y ∂(P p)| ≤ ‖f‖ := by
  have h1 : |∫ y, f y ∂(P p)| ≤ ∫ y, |f y| ∂(P p) := abs_integral_le_integral_abs
  have h2 : ∫ y, |f y| ∂(P p) ≤ ∫ _, ‖f‖ ∂(P p) := by
    refine integral_mono (f.integrable (P p)).abs (integrable_const ‖f‖) fun y ↦ ?_
    rw [← Real.norm_eq_abs]
    exact f.norm_coe_le_norm y
  have h3 : ∫ _, ‖f‖ ∂(P p) = ‖f‖ := by simp
  linarith

private lemma integral_eq_integral_kernel_of_invariant {E U : Type*} [TopologicalSpace E]
    [MeasurableSpace E] [BorelSpace E] [MeasurableSpace U]
    (P : Kernel (E × U) E)
    (v : E → U) (hv : Measurable v) (μ : Measure E) [IsProbabilityMeasure μ]
    (hinv : (controlledKernel P v hv).Invariant μ) (f : E →ᵇ ℝ) :
    ∫ y, f y ∂μ = ∫ x, (∫ y, f y ∂(P (x, v x))) ∂μ := by
  have hbind : μ.bind (controlledKernel P v hv) = μ := hinv.def
  conv_lhs => rw [← hbind]
  rw [Measure.integral_bind (Kernel.aemeasurable _) (by rw [hbind]; exact f.integrable μ)]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  simp only [controlledKernel_apply]

/-- **Lemma 1** (`main.tex` lines 141–159): for a Feller controlled Markov kernel on a metric
Borel state space `E` and compact uniform control space `U`, if continuous controls `u_n` converge
to a continuous control `u` uniformly on every compact set `K ⊆ E` and the unique invariant
probability measures `π (u_n n)` form a tight set, then `∫ f dπ^{u_n} → ∫ f dπ^u` for every
bounded continuous `f : E →ᵇ ℝ`. -/
theorem tendsto_integral_invariant_of_feller_tight
    {E U : Type*} [MetricSpace E] [MeasurableSpace E] [BorelSpace E]
    [UniformSpace U] [CompactSpace U] [MeasurableSpace U] [BorelSpace U]
    (P : Kernel (E × U) E) [IsMarkovKernel P]
    (hFeller : ∀ f : E →ᵇ ℝ, Continuous (fun p : E × U ↦ ∫ y, f y ∂(P p)))
    (π : (E → U) → Measure E)
    (hπ_prob : ∀ v : E → U, Continuous v → IsProbabilityMeasure (π v))
    (hπ_inv : ∀ v : E → U, (hv : Continuous v) →
      (controlledKernel P v hv.measurable).Invariant (π v))
    (hπ_uniq : ∀ v : E → U, (hv : Continuous v) → ∀ μ : Measure E, [IsProbabilityMeasure μ] →
      (controlledKernel P v hv.measurable).Invariant μ → μ = π v)
    (u_n : ℕ → E → U) (hu_n : ∀ n, Continuous (u_n n)) (u : E → U) (hu : Continuous u)
    (hu_unif : ∀ K : Set E, IsCompact K → TendstoUniformlyOn u_n u atTop K)
    (hTight : IsTightMeasureSet (Set.range (fun n ↦ π (u_n n)))) :
    ∀ f : E →ᵇ ℝ, Tendsto (fun n ↦ ∫ y, f y ∂(π (u_n n))) atTop (𝓝 (∫ y, f y ∂(π u))) := by
  have : ∀ n, IsProbabilityMeasure (π (u_n n)) := fun n ↦ hπ_prob (u_n n) (hu_n n)
  have : IsProbabilityMeasure (π u) := hπ_prob u hu
  let μs : ℕ → ProbabilityMeasure E := fun n ↦ (π (u_n n)).toProbabilityMeasure
  let μu : ProbabilityMeasure E := (π u).toProbabilityMeasure
  have hTight_pm : IsTightMeasureSet (Set.range fun n ↦ (μs n : Measure E)) := hTight
  have hTendsto_pm : Tendsto μs atTop (𝓝 μu) := by
    refine
      PaperLib.ProbabilityTheory.tendsto_probabilityMeasure_of_isTightMeasureSet_of_ultrafilter
        hTight_pm ?_
    intro Uf Λ hUf_le hΛ_tend
    let ν : Measure E := (Λ : Measure E)
    have : IsProbabilityMeasure ν := Λ.2
    have hinv_ν : (controlledKernel P u hu.measurable).Invariant ν := by
      have hint_eq : ∀ f : E →ᵇ ℝ,
          ∫ y, f y ∂((controlledKernel P u hu.measurable) ∘ₘ ν) = ∫ y, f y ∂ν := by
        intro f
        let M : ℝ := ‖f‖
        have hM_nonneg : 0 ≤ M := norm_nonneg f
        let F_op : E × U → ℝ := fun p ↦ ∫ y, f y ∂(P p)
        have hF_cont : Continuous F_op := hFeller f
        let g : E →ᵇ ℝ :=
          { toFun := fun x ↦ F_op (x, u x)
            continuous_toFun := hF_cont.comp (continuous_id.prodMk hu)
            map_bounded' := ⟨2 * M, fun x x' ↦ by
              rw [Real.dist_eq]
              have h1 := abs_integral_kernel_le_norm P f (x, u x)
              have h2 := abs_integral_kernel_le_norm P f (x', u x')
              rw [abs_le]
              constructor <;> linarith [abs_le.mp h1, abs_le.mp h2]⟩ }
        have hbind_eq : ∫ y, f y ∂((controlledKernel P u hu.measurable) ∘ₘ ν) = ∫ x, g x ∂ν := by
          rw [Measure.integral_bind (Kernel.aemeasurable _) (f.integrable _)]
          refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
          simp only [controlledKernel_apply]
          rfl
        rw [hbind_eq]
        suffices hdiff : |∫ x, g x ∂ν - ∫ y, f y ∂ν| = 0 by
          exact sub_eq_zero.mp (abs_eq_zero.mp hdiff)
        refine le_antisymm ?_ (abs_nonneg _)
        refine le_of_forall_pos_le_add fun ε hε ↦ ?_
        rw [zero_add]
        let δ : ℝ≥0∞ := ENNReal.ofReal (ε / (4 * (M + 1)))
        have hδ_pos : 0 < δ := ENNReal.ofReal_pos.mpr (by positivity)
        obtain ⟨K, hK_comp, hK_meas⟩ :=
          isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp hTight δ hδ_pos
        have hK_real : ∀ n, (π (u_n n)).real Kᶜ ≤ ε / (4 * (M + 1)) := by
          intro n
          have hle : (π (u_n n)) Kᶜ ≤ δ := hK_meas (π (u_n n)) ⟨n, rfl⟩
          rw [Measure.real, ← ENNReal.toReal_ofReal (by positivity : 0 ≤ ε / (4 * (M + 1)))]
          exact ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
        have hF_unif : TendstoUniformlyOn (fun n x ↦ F_op (x, u_n n x))
            (fun x ↦ F_op (x, u x)) atTop K :=
          hK_comp.tendstoUniformlyOn_comp_prodMk isCompact_univ hF_cont.continuousOn
            (.of_forall fun _ _ _ ↦ mem_univ _) (fun _ _ ↦ mem_univ _) (hu_unif K hK_comp)
        have hev_K : ∀ᶠ n in atTop, ∀ x ∈ K, |F_op (x, u_n n x) - g x| ≤ ε / 4 := by
          rw [Metric.tendstoUniformlyOn_iff] at hF_unif
          filter_upwards [hF_unif (ε / 4) (by positivity)] with n hn x hx
          have hd := hn x hx
          rw [Real.dist_eq, abs_sub_comm] at hd
          exact hd.le
        have hbound_n : ∀ᶠ n in (Uf : Filter ℕ),
            |∫ x, g x ∂(π (u_n n)) - ∫ y, f y ∂(π (u_n n))| ≤ 3 * ε / 4 := by
          filter_upwards [hUf_le hev_K] with n hn
          rw [integral_eq_integral_kernel_of_invariant P (u_n n) (hu_n n).measurable
            (π (u_n n)) (hπ_inv (u_n n) (hu_n n)) f]
          have hint_diff : Integrable (fun x ↦ g x - F_op (x, u_n n x)) (π (u_n n)) := by
            refine Integrable.sub (g.integrable _) ?_
            refine Integrable.of_bound
              ((hF_cont.comp (continuous_id.prodMk (hu_n n))).aestronglyMeasurable) M ?_
            filter_upwards with x
            rw [Real.norm_eq_abs]
            exact abs_integral_kernel_le_norm P f (x, u_n n x)
          rw [← integral_sub (g.integrable _) (by
            refine Integrable.of_bound
              ((hF_cont.comp (continuous_id.prodMk (hu_n n))).aestronglyMeasurable) M ?_
            filter_upwards with x
            rw [Real.norm_eq_abs]
            exact abs_integral_kernel_le_norm P f (x, u_n n x))]
          have hsplit := integral_add_compl hK_comp.measurableSet hint_diff
          rw [← hsplit]
          have hK_int : |∫ x in K, (g x - F_op (x, u_n n x)) ∂(π (u_n n))| ≤ ε / 4 := by
            calc
              |∫ x in K, (g x - F_op (x, u_n n x)) ∂(π (u_n n))|
                ≤ ∫ x in K, |g x - F_op (x, u_n n x)| ∂(π (u_n n)) :=
                  abs_integral_le_integral_abs
              _ ≤ ∫ _ in K, (ε / 4) ∂(π (u_n n)) := by
                  refine setIntegral_mono_on hint_diff.norm.integrableOn integrableOn_const
                    hK_comp.measurableSet fun x hx ↦ ?_
                  rw [abs_sub_comm]
                  exact hn x hx
              _ = (ε / 4) * (π (u_n n)).real K := by
                  rw [setIntegral_const, smul_eq_mul, mul_comm]
              _ ≤ (ε / 4) * 1 :=
                  mul_le_mul_of_nonneg_left measureReal_le_one (by positivity)
              _ = ε / 4 := mul_one _
          have hKc_int : |∫ x in Kᶜ, (g x - F_op (x, u_n n x)) ∂(π (u_n n))| ≤ ε / 2 := by
            calc
              |∫ x in Kᶜ, (g x - F_op (x, u_n n x)) ∂(π (u_n n))|
                ≤ ∫ x in Kᶜ, |g x - F_op (x, u_n n x)| ∂(π (u_n n)) :=
                  abs_integral_le_integral_abs
              _ ≤ ∫ _ in Kᶜ, (2 * M) ∂(π (u_n n)) := by
                  refine setIntegral_mono_on hint_diff.norm.integrableOn integrableOn_const
                    hK_comp.measurableSet.compl fun x _ ↦ ?_
                  have h1 : |g x| ≤ M := abs_integral_kernel_le_norm P f (x, u x)
                  have h2 : |F_op (x, u_n n x)| ≤ M := abs_integral_kernel_le_norm P f (x, u_n n x)
                  rw [abs_le]
                  constructor <;> linarith [abs_le.mp h1, abs_le.mp h2]
              _ = (2 * M) * (π (u_n n)).real Kᶜ := by
                  rw [setIntegral_const, smul_eq_mul, mul_comm]
              _ ≤ (2 * M) * (ε / (4 * (M + 1))) :=
                  mul_le_mul_of_nonneg_left (hK_real n) (by positivity)
              _ ≤ ε / 2 := by
                  have hM1 : 0 < M + 1 := by linarith
                  rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) zero_lt_two]
                  nlinarith
          have habs_add := abs_add_le
            (∫ x in K, (g x - F_op (x, u_n n x)) ∂(π (u_n n)))
            (∫ x in Kᶜ, (g x - F_op (x, u_n n x)) ∂(π (u_n n)))
          linarith
        have hlim_g := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hΛ_tend) g
        have hlim_f := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hΛ_tend) f
        have hlim_diff := (hlim_g.sub hlim_f).abs
        have hle_34 : |∫ x, g x ∂ν - ∫ y, f y ∂ν| ≤ 3 * ε / 4 :=
          le_of_tendsto hlim_diff hbound_n
        linarith
      have hpm_eq : (((controlledKernel P u hu.measurable) ∘ₘ ν).toProbabilityMeasure) = Λ := by
        refine tendsto_nhds_unique
          (tendsto_const_nhds
            (x := ((controlledKernel P u hu.measurable) ∘ₘ ν).toProbabilityMeasure)
            (f := (Uf : Filter ℕ))) ?_
        rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
        intro f
        rw [← hint_eq f]
        exact tendsto_const_nhds
      exact congrArg Subtype.val hpm_eq
    have hν_eq : ν = π u := hπ_uniq u hu ν hinv_ν
    exact Subtype.ext hν_eq
  intro f
  exact (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hTendsto_pm) f

end FellerLemma1

/-! ### Average-Reward Ergodic Limit and Theorem 1 -/

section AverageRewardUE

variable {E U : Type*} [MeasurableSpace E] [MeasurableSpace U]

/-- If `(P^u)^k(x, ·)` converges to a probability measure `π` in total variation for every
`x : E`, then the long-run average reward `J_x(u)` equals `∫ y, c y (u y) ∂π`. -/
theorem averageRewardFunctional_eq_integral_of_tvDist_tendsto [Nonempty E]
    (P : Kernel (E × U) E) [IsMarkovKernel P]
    (c : E → U → ℝ) (hc_meas : Measurable (Function.uncurry c))
    (M_c : ℝ) (hc_bdd : ∀ y a, |c y a| ≤ M_c)
    (u : E → U) (hu : Measurable u)
    (π : Measure E) [IsProbabilityMeasure π]
    (hconv : ∀ x : E,
      Tendsto (fun k : ℕ ↦ tvDist ((controlledKernel P u hu ^ k : Kernel E E) x) π / 2)
        atTop (𝓝 0))
    (x : E) :
    averageRewardFunctional P c u hu x = ∫ y, c y (u y) ∂π := by
  let g : E → ℝ := fun y ↦ c y (u y)
  have hg_meas : Measurable g := hc_meas.comp (measurable_id.prodMk hu)
  have hg_bdd : ∀ y, |g y| ≤ M_c := fun y ↦ hc_bdd y (u y)
  have hM_nonneg : 0 ≤ M_c := (abs_nonneg (g (Classical.arbitrary E))).trans
    (hg_bdd (Classical.arbitrary E))
  have hterm_eq : ∀ i : ℕ,
      ∫ ω, c (ω i) (u (ω i)) ∂(controlledChainLaw P u hu x) =
        ∫ y, g y ∂((controlledKernel P u hu ^ i : Kernel E E) x) := by
    intro i
    have hmap : (controlledChainLaw P u hu x).map (fun ω : ℕ → E ↦ ω i) =
        (controlledKernel P u hu ^ i : Kernel E E) x := by
      rw [controlledChainLaw_def,
        Measure.markovChainLaw_map_eval (ν := Measure.dirac x) (κ := controlledKernel P u hu) i,
        Measure.dirac_bind (controlledKernel P u hu ^ i : Kernel E E).measurable x]
    rw [← hmap, integral_map (measurable_pi_apply i).aemeasurable hg_meas.aestronglyMeasurable]
  have hsum_eq : ∀ n : ℕ,
      (1 / (n : ℝ)) *
          ∫ ω, ∑ i ∈ Finset.range n, c (ω i) (u (ω i)) ∂(controlledChainLaw P u hu x) =
        (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n,
          ∫ y, g y ∂((controlledKernel P u hu ^ i : Kernel E E) x) := by
    intro n
    have hint : ∀ i : ℕ,
        Integrable (fun ω : ℕ → E ↦ c (ω i) (u (ω i))) (controlledChainLaw P u hu x) :=
      fun i ↦ Integrable.of_bound
        (hg_meas.comp (measurable_pi_apply i)).aestronglyMeasurable M_c
        (Eventually.of_forall fun ω ↦ by rw [Real.norm_eq_abs]; exact hg_bdd (ω i))
    have hlin : Integrable (fun ω : ℕ → E ↦ ∑ i ∈ Finset.range n, c (ω i) (u (ω i)))
          (controlledChainLaw P u hu x) ∧
        ∫ ω, ∑ i ∈ Finset.range n, c (ω i) (u (ω i)) ∂(controlledChainLaw P u hu x) =
          ∑ i ∈ Finset.range n, ∫ ω, c (ω i) (u (ω i)) ∂(controlledChainLaw P u hu x) := by
      classical
      induction Finset.range n using Finset.induction_on with
      | empty => exact ⟨by simp, by simp⟩
      | @insert k s hk ih =>
        simp_rw [Finset.sum_insert hk]
        exact ⟨(hint k).add ih.1, by rw [integral_add (hint k) ih.1, ih.2]⟩
    rw [hlin.2, one_div]
    simp_rw [hterm_eq]
  have ha_tendsto : Tendsto
      (fun i : ℕ ↦ ∫ y, g y ∂((controlledKernel P u hu ^ i : Kernel E E) x))
      atTop (𝓝 (∫ y, g y ∂π)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun i ↦ ?_)
      (by simpa using (hconv x).const_mul (2 * M_c))
    rw [Real.norm_eq_abs]
    exact abs_integral_sub_integral_le ((controlledKernel P u hu ^ i : Kernel E E) x) π
      hg_meas hg_bdd
  have hcesaro := ha_tendsto.cesaro
  have hlim_eq : (fun n : ℕ ↦
        (1 / (n : ℝ)) *
          ∫ ω, ∑ i ∈ Finset.range n, c (ω i) (u (ω i)) ∂(controlledChainLaw P u hu x)) =
      fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n,
        ∫ y, g y ∂((controlledKernel P u hu ^ i : Kernel E E) x) :=
    funext hsum_eq
  rw [averageRewardFunctional_def, hlim_eq]
  exact hcesaro.liminf_eq

/-- Under `(UE)`, the long-run average reward `J_x(u)` is independent of the initial state `x` and
equals `∫ c(y, u(y)) π^u(dy)` (`main.tex` lines 112 and 229). -/
theorem averageRewardFunctional_eq_integral_invariantMeasureUE [Nonempty E]
    (P : Kernel (E × U) E) [IsMarkovKernel P]
    (c : E → U → ℝ) (hc_meas : Measurable (Function.uncurry c))
    (M_c : ℝ) (hc_bdd : ∀ y a, |c y a| ≤ M_c)
    (u : E → U) (hu : Measurable u)
    {Δ : ℝ} (hUE : UniformErgodicKernel P Δ) (x : E) :
    averageRewardFunctional P c u hu x =
      ∫ y, c y (u y) ∂(invariantMeasureUE P u hu hUE) := by
  obtain ⟨hΔ0, hΔ1, _⟩ := uniformErgodicKernel_iff.mp hUE
  refine averageRewardFunctional_eq_integral_of_tvDist_tendsto P c hc_meas M_c hc_bdd u hu
    (invariantMeasureUE P u hu hUE) (fun z ↦ ?_) x
  refine squeeze_zero (fun _ ↦ div_nonneg tvDist_nonneg zero_le_two) (fun k ↦ ?_)
    (tendsto_pow_atTop_nhds_zero_of_lt_one hΔ0 hΔ1)
  have hle := tvDist_iter_controlledKernel_invariantMeasureUE_le P u hu hUE z k
  linarith

/-- If each invariant probability measure `π_u v hv` admits a uniform geometric ergodicity rate
`|(P^v)^k(x₀, B) - (π_u v hv)(B)| ≤ Δ^k * R` (`0 ≤ Δ < 1`, `0 ≤ R`) and `P^{u_n}` converges to
`P^u` pointwise in total variation (`ControlKernelConverges`), then `π_u (u_n n) → π_u u` in
total variation. -/
theorem tendsto_invariantMeasure_tvDist_of_rate [MeasurableSpace.CountablyGenerated E]
    [Nonempty E] (P : Kernel (E × U) E) [IsMarkovKernel P]
    {Δ R : ℝ} (hΔ0 : 0 ≤ Δ) (hΔ1 : Δ < 1) (hR : 0 ≤ R)
    (π_u : ∀ v : E → U, Measurable v → Measure E)
    (hπ_prob : ∀ v (hv : Measurable v), IsProbabilityMeasure (π_u v hv))
    (hπ_rate : ∀ v (hv : Measurable v) (k : ℕ) ⦃B : Set E⦄, MeasurableSet B →
      |((controlledKernel P v hv ^ k : Kernel E E) (Classical.arbitrary E)).real B -
        (π_u v hv).real B| ≤ Δ ^ k * R)
    (u_n : ℕ → E → U) (hu_n : ∀ n, Measurable (u_n n)) (u : E → U) (hu : Measurable u)
    (hconv : ControlKernelConverges P u_n hu_n u hu) :
    Tendsto (fun n ↦ tvDist (π_u (u_n n) (hu_n n)) (π_u u hu) / 2) atTop (𝓝 0) := by
  have : ∀ n, IsProbabilityMeasure (π_u (u_n n) (hu_n n)) := fun n ↦ hπ_prob (u_n n) (hu_n n)
  have : IsProbabilityMeasure (π_u u hu) := hπ_prob u hu
  let x₀ : E := Classical.arbitrary E
  have hrate_tv : ∀ v (hv : Measurable v) (k : ℕ),
      tvDist ((controlledKernel P v hv ^ k : Kernel E E) x₀) (π_u v hv) / 2 ≤ Δ ^ k * R := by
    intro v hv k
    have : IsProbabilityMeasure (π_u v hv) := hπ_prob v hv
    rw [tvDist_eq_two_mul_iSup_abs_probReal, mul_div_cancel_left₀ _ two_ne_zero]
    refine ciSup_le fun B ↦ ?_
    exact hπ_rate v hv k B.2
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hlim_k : Tendsto (fun k : ℕ ↦ 2 * (Δ ^ k * R)) atTop (𝓝 0) := by
    simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one hΔ0 hΔ1).mul_const R).const_mul 2
  obtain ⟨k, hk⟩ := (Metric.tendsto_atTop.mp hlim_k) (ε / 2) (div_pos hε zero_lt_two)
  have hk_lt : 2 * (Δ ^ k * R) < ε / 2 := by
    have h1 := hk k (le_refl k)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h1
    exact h1
  have hgm := tendsto_iter_controlledKernel_tvDist P u_n hu_n u hu hconv k x₀
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hgm) (ε / 2) (div_pos hε zero_lt_two)
  refine ⟨N, fun n hn ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg tvDist_nonneg zero_le_two)]
  have hgm_lt :
      tvDist ((controlledKernel P (u_n n) (hu_n n) ^ k : Kernel E E) x₀)
        ((controlledKernel P u hu ^ k : Kernel E E) x₀) / 2 < ε / 2 := by
    have h1 := hN n hn
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg tvDist_nonneg zero_le_two)] at h1
    exact h1
  have htri₁ := tvDist_triangle
    (π_u (u_n n) (hu_n n))
    ((controlledKernel P (u_n n) (hu_n n) ^ k : Kernel E E) x₀)
    (π_u u hu)
  have htri₂ := tvDist_triangle
    ((controlledKernel P (u_n n) (hu_n n) ^ k : Kernel E E) x₀)
    ((controlledKernel P u hu ^ k : Kernel E E) x₀)
    (π_u u hu)
  have hb1 := hrate_tv (u_n n) (hu_n n) k
  rw [tvDist_comm] at hb1
  have hb2 := hrate_tv u hu k
  linarith

/-- **Theorem 1, part 1 (`\label{prob1}`, `main.tex` lines 223–226)**: under `(UE)` and `(m1)`,
the invariant probability measures `π^{u_n}` converge to `π^u` in total variation. -/
theorem tendsto_invariantMeasureUE_tvDist
    [TopologicalSpace E] [SecondCountableTopology E] [BorelSpace E] [Nonempty E]
    (P : Kernel (E × U) E) [IsMarkovKernel P]
    {Δ : ℝ} (hUE : UniformErgodicKernel P Δ)
    (u_n : ℕ → E → U) (hu_n : ∀ n, Measurable (u_n n)) (u : E → U) (hu : Measurable u)
    (hconv : ControlKernelConverges P u_n hu_n u hu) :
    Tendsto (fun n ↦ tvDist (invariantMeasureUE P (u_n n) (hu_n n) hUE)
      (invariantMeasureUE P u hu hUE) / 2) atTop (𝓝 0) := by
  obtain ⟨hΔ0, hΔ1, _⟩ := uniformErgodicKernel_iff.mp hUE
  refine tendsto_invariantMeasure_tvDist_of_rate P hΔ0 hΔ1 zero_le_one
    (fun v hv ↦ invariantMeasureUE P v hv hUE)
    (fun v hv ↦ isProbabilityMeasure_invariantMeasureUE P v hv hUE)
    (fun v hv k B hB ↦ ?_)
    u_n hu_n u hu hconv
  simpa using abs_iter_controlledKernel_sub_invariantMeasureUE_le P v hv hUE
    (Classical.arbitrary E) k hB

/-- Supremum-over-events form (`\label{prob1}`, `main.tex` line 225) of Theorem 1, part 1:
`sup_{B ∈ ℰ} |π^{u_n}(B) - π^u(B)| → 0`. -/
theorem tendsto_invariantMeasureUE_iSup_abs
    [TopologicalSpace E] [SecondCountableTopology E] [BorelSpace E] [Nonempty E]
    (P : Kernel (E × U) E) [IsMarkovKernel P]
    {Δ : ℝ} (hUE : UniformErgodicKernel P Δ)
    (u_n : ℕ → E → U) (hu_n : ∀ n, Measurable (u_n n)) (u : E → U) (hu : Measurable u)
    (hconv : ControlKernelConverges P u_n hu_n u hu) :
    Tendsto
      (fun n ↦ ⨆ (B : Set E) (_ : MeasurableSet B),
        |(invariantMeasureUE P (u_n n) (hu_n n) hUE).real B -
          (invariantMeasureUE P u hu hUE).real B|)
      atTop (𝓝 0) := by
  have heq : (fun n ↦ ⨆ (B : Set E) (_ : MeasurableSet B),
        |(invariantMeasureUE P (u_n n) (hu_n n) hUE).real B -
          (invariantMeasureUE P u hu hUE).real B|) =
      fun n ↦ tvDist (invariantMeasureUE P (u_n n) (hu_n n) hUE)
        (invariantMeasureUE P u hu hUE) / 2 := by
    ext n
    rw [tvDist_eq_two_mul_iSup_abs_probReal, mul_div_cancel_left₀ _ two_ne_zero]
    let μ₁ := invariantMeasureUE P (u_n n) (hu_n n) hUE
    let μ₂ := invariantMeasureUE P u hu hUE
    have hpt : ∀ B : Set E, |μ₁.real B - μ₂.real B| ≤ 1 := fun B ↦ abs_sub_le_iff.mpr
      ⟨by linarith [measureReal_le_one (μ := μ₁) (s := B), measureReal_nonneg (μ := μ₂) (s := B)],
       by linarith [measureReal_le_one (μ := μ₂) (s := B), measureReal_nonneg (μ := μ₁) (s := B)]⟩
    have hbdd₁ : BddAbove (Set.range fun A : {A : Set E // MeasurableSet A} ↦
        |μ₁.real A.1 - μ₂.real A.1|) := ⟨1, fun _ ⟨A, hA⟩ ↦ hA ▸ hpt A.1⟩
    have hbdd₂ : ∀ B : Set E, BddAbove (Set.range fun (_ : MeasurableSet B) ↦
        |μ₁.real B - μ₂.real B|) := fun B ↦ ⟨1, fun _ ⟨_, h⟩ ↦ h ▸ hpt B⟩
    have hbdd₃ : BddAbove (Set.range fun B : Set E ↦
        ⨆ (_ : MeasurableSet B), |μ₁.real B - μ₂.real B|) := by
      refine ⟨1, fun _ ⟨B, hB⟩ ↦ hB ▸ ?_⟩
      dsimp only
      by_cases hBm : MeasurableSet B
      · have : Nonempty (MeasurableSet B) := ⟨hBm⟩
        exact ciSup_le fun _ ↦ hpt B
      · have : IsEmpty (MeasurableSet B) := ⟨hBm⟩
        rw [Real.iSup_of_isEmpty]
        exact zero_le_one
    exact le_antisymm
      (ciSup_le fun B ↦ by
        by_cases hB : MeasurableSet B
        · have : Nonempty (MeasurableSet B) := ⟨hB⟩
          exact ciSup_le fun _ ↦ le_ciSup (f := fun A : {A : Set E // MeasurableSet A} ↦
            |μ₁.real A.1 - μ₂.real A.1|) hbdd₁ ⟨B, hB⟩
        · have : IsEmpty (MeasurableSet B) := ⟨hB⟩
          rw [Real.iSup_of_isEmpty]
          exact Real.iSup_nonneg fun A ↦ abs_nonneg _)
      (ciSup_le fun A ↦ by
        have : Nonempty (MeasurableSet A.1) := ⟨A.2⟩
        exact (le_ciSup (f := fun _ : MeasurableSet A.1 ↦
          |μ₁.real A.1 - μ₂.real A.1|) (hbdd₂ A.1) A.2).trans
          (le_ciSup (f := fun B : Set E ↦
            ⨆ (_ : MeasurableSet B), |μ₁.real B - μ₂.real B|) hbdd₃ A.1))
  rw [heq]
  exact tendsto_invariantMeasureUE_tvDist P hUE u_n hu_n u hu hconv

/-- **Theorem 1, part 2 (`\label{prob2}`, `main.tex` lines 228–231)**: under `(UE)`, `(m1)`, and
pointwise convergence `u_n(x) → u(x)` for a bounded measurable cost `c` continuous in the control
argument, `J_x(u_n) → J_x(u)` for every `x ∈ E`. -/
theorem tendsto_averageRewardFunctional_of_UE
    [TopologicalSpace E] [SecondCountableTopology E] [BorelSpace E] [Nonempty E]
    [TopologicalSpace U]
    (P : Kernel (E × U) E) [IsMarkovKernel P]
    (c : E → U → ℝ) (hc_meas : Measurable (Function.uncurry c))
    (hc_cont : ∀ y, Continuous (fun a ↦ c y a))
    (M_c : ℝ) (hc_bdd : ∀ y a, |c y a| ≤ M_c)
    {Δ : ℝ} (hUE : UniformErgodicKernel P Δ)
    (u_n : ℕ → E → U) (hu_n : ∀ n, Measurable (u_n n)) (u : E → U) (hu : Measurable u)
    (hconv : ControlKernelConverges P u_n hu_n u hu)
    (hu_tendsto : ∀ y, Tendsto (fun n ↦ u_n n y) atTop (𝓝 (u y)))
    (x : E) :
    Tendsto (fun n ↦ averageRewardFunctional P c (u_n n) (hu_n n) x)
      atTop (𝓝 (averageRewardFunctional P c u hu x)) := by
  have heq_n : (fun n ↦ averageRewardFunctional P c (u_n n) (hu_n n) x) =
      fun n ↦ ∫ y, c y (u_n n y) ∂(invariantMeasureUE P (u_n n) (hu_n n) hUE) :=
    funext fun n ↦ averageRewardFunctional_eq_integral_invariantMeasureUE P c hc_meas M_c hc_bdd
      (u_n n) (hu_n n) hUE x
  rw [heq_n,
    averageRewardFunctional_eq_integral_invariantMeasureUE P c hc_meas M_c hc_bdd u hu hUE x]
  exact tendsto_integral_of_tendsto_tvDist
    (fun n ↦ invariantMeasureUE P (u_n n) (hu_n n) hUE)
    (invariantMeasureUE P u hu hUE)
    (tendsto_invariantMeasureUE_tvDist P hUE u_n hu_n u hu hconv)
    (fun n y ↦ c y (u_n n y)) (fun y ↦ c y (u y)) M_c
    (fun n ↦ hc_meas.comp (measurable_id.prodMk (hu_n n)))
    (fun n y ↦ hc_bdd y (u_n n y))
    (fun y ↦ (hc_cont y).continuousAt.tendsto.comp (hu_tendsto y))

end AverageRewardUE

end Papers.arxiv_2412_00587
