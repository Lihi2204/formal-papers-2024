module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Karol Bołbotowski, Guy Bouchitté,
   "Kantorovich-Rubinstein duality theory for the Hessian", arXiv:2412.00516 (v3),
   https://arxiv.org/abs/2412.00516. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.ConvexOrder.Basic
public import PaperLib.Probability.ConvexOrder.Coupling
public import PaperLib.Probability.ConvexOrder.Dilation
public import PaperLib.Probability.ConvexOrder.MultidimStrassen
public import TauCeti.Probability.Distributions.Gaussian.Sum
public import Papers.arxiv_2412_00516.Defs

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Distributions.Gaussian.Multivariate

/-!
# Convex Order, Strassen Martingale Couplings, and Gaussian Dominance

Convex stochastic order preliminaries in Subsection 2.2 of *Kantorovich-Rubinstein duality theory
for the Hessian* (`arXiv:2412.00516v3`) by Karol Bołbotowski and Guy Bouchitté, proved under
standard Lean axioms:

1. **Lipschitz test characterization, equal means, and Strassen's theorem**:
   `convexOrder_iff_forall_convexOn_lipschitz`, `measureMean_eq_of_convexOrder`,
   `convexOrder_dirac_measureMean_of_integrable`, `convexOrder_iff_exists_martingaleCoupling`,
   and `convexOrder_iff_exists_dilationKernel` (Eqs. (2.6)–(2.7)).
2. **Variance monotonicity `(p1)` and quadratic martingale-transport cost**:
   `integral_norm_sub_sq_of_isMartingaleCouplingMeasure`,
   `measureVariance_le_of_convexOrder_euclidean`, `measureVariance_eq_iff_eq_of_convexOrder`,
   and `measureVariance_lt_of_convexOrder_of_ne`.
3. **Zero-mean convolution dominance `(p2)` and centred Gaussian Loewner order**:
   `convexOrder_conv_of_measureMean_zero`,
   `convexOrder_multivariateGaussian_zero_of_sub_posSemidef`, and
   `convexOrder_multivariateGaussian_zero_iff`.

## Source correspondence (`grillage_arxivV3.tex`)

* Subsection 2.2 `\label{convexorder}` (lines 845–908), Eqs. `(2.6)`–`(2.7)`, Properties `(p1)`
  and `(p2)`: `convexOrder_iff_forall_convexOn_lipschitz`, `measureMean_eq_of_convexOrder`,
  `convexOrder_dirac_measureMean_of_integrable`, `convexOrder_iff_exists_martingaleCoupling`,
  `convexOrder_iff_exists_dilationKernel`, `integral_norm_sub_sq_of_isMartingaleCouplingMeasure`,
  `measureVariance_le_of_convexOrder_euclidean`, `measureVariance_eq_iff_eq_of_convexOrder`,
  `measureVariance_lt_of_convexOrder_of_ne`, `convexOrder_conv_of_measureMean_zero`,
  `convexOrder_multivariateGaussian_zero_of_sub_posSemidef`,
  `convexOrder_multivariateGaussian_zero_iff`.
-/

public section

open Filter InnerProductSpace MeasureTheory ProbabilityTheory Set
open scoped ENNReal Matrix NNReal RealInnerProductSpace

namespace Papers.arxiv_2412_00516

/-! ### 1. Lipschitz Test Characterization, Equal Means, and Strassen's Theorem -/

section StrassenAndMoments

/-- On $\mathbb{R}^d$, `ConvexOrder μ ν` holds if and only if $\mu$ and $\nu$ have finite first
moments and $\int f \, d\mu \le \int f \, d\nu$ for every convex Lipschitz function
$f : \mathbb{R}^d \to \mathbb{R}$. -/
theorem convexOrder_iff_forall_convexOn_lipschitz {d : ℕ}
    {μ ν : Measure (EuclideanSpace ℝ (Fin d))} :
    ConvexOrder μ ν ↔
      HasFiniteFirstMoment μ ∧ HasFiniteFirstMoment ν ∧
        ∀ (K : ℝ≥0) (f : EuclideanSpace ℝ (Fin d) → ℝ),
          ConvexOn ℝ Set.univ f → LipschitzWith K f → ∫ x, f x ∂μ ≤ ∫ y, f y ∂ν :=
  ProbabilityTheory.convexOrder_iff_forall_lipschitz

/-- Convexly ordered probability measures $\mu \preceq_c \nu$ on $\mathbb{R}^d$ have equal means
`measureMean μ = measureMean ν`. -/
theorem measureMean_eq_of_convexOrder {d : ℕ} {μ ν : Measure (EuclideanSpace ℝ (Fin d))}
    (h : ConvexOrder μ ν) :
    measureMean μ = measureMean ν := by
  rw [measureMean_def, measureMean_def]
  exact h.integral_id_eq

/-- Jensen's inequality: any probability measure $\nu$ on $\mathbb{R}^d$ with integrable identity
dominates the Dirac mass at its mean $\delta_{\mathrm{mean}(\nu)} \preceq_c \nu$. -/
theorem convexOrder_dirac_measureMean_of_integrable {d : ℕ}
    {ν : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure ν]
    (hν : Integrable (id : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) ν) :
    ConvexOrder (Measure.dirac (measureMean ν)) ν :=
  convexOrder_dirac_measureMean (hasFiniteFirstMoment_iff.mpr ⟨inferInstance, hν⟩)

/-- **Strassen's martingale coupling theorem (Eq. 2.7)**: for a probability measure $\mu$ and any
measure $\nu$ on $\mathbb{R}^d$, $\mu \preceq_c \nu$ holds if and only if there exists a
one-step martingale transport plan $\pi$ on $\mathbb{R}^d \times \mathbb{R}^d$ with marginals
$\mu$ and $\nu$. -/
theorem convexOrder_iff_exists_martingaleCoupling {d : ℕ}
    {μ ν : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure μ] :
    ConvexOrder μ ν ↔
      ∃ π : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)),
        IsMartingaleCouplingMeasure π μ ν :=
  exists_isMartingaleCouplingMeasure_iff_convexOrder.symm

/-- **Strassen's dilation kernel characterization**: for a probability measure $\mu$ and a
probability measure $\nu$ on $\mathbb{R}^d$ with integrable identity, $\mu \preceq_c \nu$ holds
if and only if $\mu$ has finite first moment and $\nu = \kappa \circ_m \mu$ for a Markov dilation
kernel $\kappa$. -/
theorem convexOrder_iff_exists_dilationKernel {d : ℕ}
    {μ ν : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure μ]
    (hν : Integrable (id : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) ν) :
    ConvexOrder μ ν ↔
      HasFiniteFirstMoment μ ∧
        ∃ κ : Kernel (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)),
          IsDilationKernel κ ∧ κ ∘ₘ μ = ν := by
  refine ⟨fun hcx ↦ ?_, fun ⟨hμ, κ, hκ, hcomp⟩ ↦ ?_⟩
  · refine ⟨hcx.hasFiniteFirstMoment_left, ?_⟩
    obtain ⟨π, hπ⟩ := exists_isMartingaleCouplingMeasure_of_convexOrder hcx
    have : IsProbabilityMeasure π := hπ.isCoupling.isProbabilityMeasure
    have hcond_int_ae : ∀ᵐ x ∂μ,
        Integrable (id : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (π.condKernel x) :=
      Measure.ae_integrable_of_integrable_comp (by rw [hπ.isCoupling.condKernel_comp]; exact hν)
    let N : Set (EuclideanSpace ℝ (Fin d)) :=
      { x | ¬ (Integrable (id : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
        (π.condKernel x) ∧ ∫ y, y ∂(π.condKernel x) = x) }
    have hN_null : μ N = 0 := by
      have hae : ∀ᵐ x ∂μ, x ∉ N := by
        filter_upwards [hcond_int_ae, hπ.ae_integral_condKernel_eq] with x hx1 hx2
        exact fun hN ↦ hN ⟨hx1, hx2⟩
      rw [ae_iff, show {a : EuclideanSpace ℝ (Fin d) | ¬a ∉ N} = N from Set.ext fun _ ↦ not_not]
        at hae
      exact hae
    let S : Set (EuclideanSpace ℝ (Fin d)) := toMeasurable μ N
    have hS_meas : MeasurableSet S := measurableSet_toMeasurable μ N
    have hS_null : μ S = 0 := (measure_toMeasurable N).trans hN_null
    classical
    let κ : Kernel (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)) :=
      Kernel.piecewise hS_meas Kernel.id π.condKernel
    have : IsMarkovKernel κ := inferInstance
    refine ⟨κ, isDilationKernel_iff.mpr ⟨inferInstance, fun x ↦ ?_⟩, ?_⟩
    · by_cases hxS : x ∈ S
      · dsimp [κ]
        rw [Kernel.piecewise_apply, ite_eq_left_iff.mpr (fun h ↦ absurd hxS h), Kernel.id_apply]
        exact ⟨integrable_dirac (by simp), integral_dirac id x⟩
      · have hxN : x ∉ N := fun hxN ↦ hxS (subset_toMeasurable μ N hxN)
        dsimp [N] at hxN
        push Not at hxN
        dsimp [κ]
        rw [Kernel.piecewise_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h hxS)]
        exact hxN
    · have hS_ae : ∀ᵐ x ∂μ, x ∉ S := by
        rw [ae_iff, show {a : EuclideanSpace ℝ (Fin d) | ¬a ∉ S} = S from Set.ext fun _ ↦ not_not]
        exact hS_null
      have hae_eq : κ =ᵐ[μ] π.condKernel := by
        filter_upwards [hS_ae] with x hxS
        dsimp [κ]
        rw [Kernel.piecewise_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h hxS)]
      exact (Measure.comp_congr hae_eq).trans hπ.isCoupling.condKernel_comp
  · rw [← hcomp]
    exact hκ.convexOrder_comp hμ (hcomp ▸ hν)

end StrassenAndMoments

/-! ### 2. Quadratic Martingale-Transport Cost and Property `(p1)` -/

section VarianceAndQuadraticCost

private lemma integral_inner_fst_sub_eq_zero {d : ℕ}
    {π : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))}
    {μ ν : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure π]
    (hπ : IsMartingaleCouplingMeasure π μ ν)
    (hfst2 : MemLp (Prod.fst : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin d)) 2 π)
    (hsnd2 : MemLp (Prod.snd : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin d)) 2 π) :
    Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      ⟪p.1, p.2 - p.1⟫) π ∧
    ∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d), ⟪p.1, p.2 - p.1⟫ ∂π = 0 := by
  have hinner_sum : ∀ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
      ⟪p.1, p.2 - p.1⟫ = ∑ i : Fin d, p.1 i * (p.2 i - p.1 i) := fun p ↦ by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp [dotProduct, PiLp.sub_apply, mul_comm]
  have hint_i : ∀ i : Fin d,
      Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        p.1 i * (p.2 i - p.1 i)) π := fun i ↦ by
    have hi1 : MemLp (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦ p.1 i) 2 π :=
      hfst2.norm.mono'
        ((PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin d ↦ ℝ) i).continuous.comp_aestronglyMeasurable
          hfst2.aestronglyMeasurable) (ae_of_all _ fun p ↦ PiLp.norm_apply_le p.1 i)
    have hi2 : MemLp (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        p.2 i - p.1 i) 2 π :=
      (hsnd2.sub hfst2).norm.mono'
        ((PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin d ↦ ℝ) i).continuous.comp_aestronglyMeasurable
          (hsnd2.sub hfst2).aestronglyMeasurable)
        (ae_of_all _ fun p ↦ PiLp.norm_apply_le (p.2 - p.1) i)
    exact hi1.integrable_mul hi2
  have hint_cross : Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      ⟪p.1, p.2 - p.1⟫) π := by
    simp_rw [hinner_sum]
    exact integrable_finsetSum Finset.univ fun i _ ↦ hint_i i
  have hcond := hπ.isMartingaleCoupling.condExp_ae_eq
  have horth_i : ∀ i : Fin d, ∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
      p.1 i * (p.2 i - p.1 i) ∂π = 0 := fun i ↦ by
    let mX : MeasurableSpace (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :=
      MeasurableSpace.comap (Prod.fst : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) →
        EuclideanSpace ℝ (Fin d)) (inferInstance : MeasurableSpace (EuclideanSpace ℝ (Fin d)))
    have hmX : mX ≤ Prod.instMeasurableSpace := measurable_fst.comap_le
    have hfst_m : Measurable[mX] (Prod.fst : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) →
        EuclideanSpace ℝ (Fin d)) := fun s hs ↦ ⟨s, hs, rfl⟩
    have hsm_i : StronglyMeasurable[mX]
        (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦ p.1 i) :=
      ((PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin d ↦ ℝ) i).continuous.measurable.comp
        hfst_m).stronglyMeasurable
    rw [← integral_condExp hmX]
    change ∫ x, π[(fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦ p.1 i) *
      (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦ p.2 i - p.1 i) | mX] x ∂π = 0
    rw [integral_congr_ae (condExp_mul_of_stronglyMeasurable_left hsm_i (hint_i i)
      (((PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin d ↦ ℝ) i).integrable_comp
        (hπ.integrable_snd.sub hπ.integrable_fst))))]
    have hce_zero : π[(fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        p.2 i - p.1 i) | mX] =ᵐ[π] 0 := by
      let L : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ :=
        PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin d ↦ ℝ) i
      have hcomm := L.comp_condExp_comm (hπ.integrable_snd.sub hπ.integrable_fst) (m := mX)
      have hdiff : π[Prod.snd - Prod.fst | mX] =ᵐ[π] 0 := by
        have hsub := condExp_sub hπ.integrable_snd hπ.integrable_fst mX
        have hfst_ce : π[Prod.fst | mX] = Prod.fst :=
          condExp_of_stronglyMeasurable hmX hfst_m.stronglyMeasurable hπ.integrable_fst
        dsimp only [mX] at hsub hfst_ce ⊢
        filter_upwards [hsub, hcond] with p hp1 hp2
        simp [hp1, hp2, hfst_ce]
      filter_upwards [hcomm, hdiff] with p hp1 hp2
      change L (π[Prod.snd - Prod.fst | mX] p) = π[fun q ↦ q.2 i - q.1 i | mX] p at hp1
      simp [← hp1, hp2]
    have hmul_zero : (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        p.1 i * π[(fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          q.2 i - q.1 i) | mX] p) =ᵐ[π] 0 := by
      filter_upwards [hce_zero] with p hp
      simp [hp]
    exact integral_eq_zero_of_ae hmul_zero
  refine ⟨hint_cross, ?_⟩
  simp_rw [hinner_sum]
  have hsum_zero : ∀ s : Finset (Fin d),
      ∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
        ∑ i ∈ s, p.1 i * (p.2 i - p.1 i) ∂π = 0 := fun s ↦ by
    induction s using Finset.induction_on with
    | empty => simp [integral_zero]
    | @insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      rw [integral_add (hint_i a) (integrable_finsetSum s fun i _ ↦ hint_i i), horth_i a, ih,
        add_zero]
  exact hsum_zero Finset.univ

/-- **Quadratic martingale-transport cost constancy**: for any transport-plan one-step martingale
coupling $\pi$ between probability measures $\mu$ and $\nu$ on $\mathbb{R}^d$ with finite second
moments,
$$\int_{\mathbb{R}^d \times \mathbb{R}^d} \|y - x\|^2 \, d\pi(x, y)
  = \mathrm{Var}(\nu) - \mathrm{Var}(\mu).$$ -/
theorem integral_norm_sub_sq_of_isMartingaleCouplingMeasure {d : ℕ}
    {π : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))}
    {μ ν : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure μ]
    (hπ : IsMartingaleCouplingMeasure π μ ν)
    (hμ2 : MemLp (id : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) 2 μ)
    (hν2 : MemLp (id : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) 2 ν) :
    ∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d), ‖p.2 - p.1‖ ^ 2 ∂π =
      measureVariance ν - measureVariance μ := by
  have : IsProbabilityMeasure π := hπ.isCoupling.isProbabilityMeasure
  have : IsProbabilityMeasure ν := by
    rw [← hπ.isCoupling.measurePreserving_snd.map_eq]
    exact (Measure.isProbabilityMeasure_map_iff measurable_snd.aemeasurable).mpr inferInstance
  have hfst2 : MemLp (Prod.fst : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin d)) 2 π :=
    hμ2.comp_measurePreserving hπ.isCoupling.measurePreserving_fst
  have hsnd2 : MemLp (Prod.snd : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin d)) 2 π :=
    hν2.comp_measurePreserving hπ.isCoupling.measurePreserving_snd
  have hint_fst : Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      ‖p.1‖ ^ 2) π :=
    hfst2.integrable_norm_pow two_ne_zero
  have hint_snd : Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      ‖p.2‖ ^ 2) π :=
    hsnd2.integrable_norm_pow two_ne_zero
  obtain ⟨hint_cross, horth⟩ := integral_inner_fst_sub_eq_zero hπ hfst2 hsnd2
  have hsq_id : ∀ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
      ‖p.2 - p.1‖ ^ 2 = ‖p.2‖ ^ 2 - ‖p.1‖ ^ 2 - 2 * ⟪p.1, p.2 - p.1⟫ := fun p ↦ by
    rw [norm_sub_sq_real, inner_sub_right, real_inner_self_eq_norm_sq, real_inner_comm p.1 p.2]
    ring
  have hsub1 : ∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
      (‖p.2‖ ^ 2 - ‖p.1‖ ^ 2 - 2 * ⟪p.1, p.2 - p.1⟫) ∂π =
      (∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
        (‖p.2‖ ^ 2 - ‖p.1‖ ^ 2) ∂π) -
      ∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d), 2 * ⟪p.1, p.2 - p.1⟫ ∂π :=
    integral_sub (hint_snd.sub hint_fst) (hint_cross.const_mul 2)
  simp_rw [hsq_id]
  rw [hsub1, integral_sub hint_snd hint_fst, integral_const_mul, horth, mul_zero, sub_zero]
  have hcont_sq : Continuous (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖ ^ 2) := by continuity
  have hfst_int_eq : ∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d), ‖p.1‖ ^ 2 ∂π =
      ∫ x : EuclideanSpace ℝ (Fin d), ‖x‖ ^ 2 ∂μ := by
    rw [← hπ.isCoupling.measurePreserving_fst.map_eq,
      integral_map measurable_fst.aemeasurable hcont_sq.aestronglyMeasurable]
  have hsnd_int_eq : ∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d), ‖p.2‖ ^ 2 ∂π =
      ∫ y : EuclideanSpace ℝ (Fin d), ‖y‖ ^ 2 ∂ν := by
    rw [← hπ.isCoupling.measurePreserving_snd.map_eq,
      integral_map measurable_snd.aemeasurable hcont_sq.aestronglyMeasurable]
  rw [hfst_int_eq, hsnd_int_eq,
    measureVariance_eq_integral_norm_sq_sub μ hμ2,
    measureVariance_eq_integral_norm_sq_sub ν hν2,
    measureMean_eq_of_convexOrder hπ.convexOrder]
  exact (sub_sub_sub_cancel_right _ _ _).symm

/-- **Property `(p1)` (variance monotonicity)**: if $\mu \preceq_c \nu$ on $\mathbb{R}^d$ with
finite second moments, then $\mathrm{Var}(\mu) \le \mathrm{Var}(\nu)$. -/
theorem measureVariance_le_of_convexOrder_euclidean {d : ℕ}
    {μ ν : Measure (EuclideanSpace ℝ (Fin d))}
    (h : ConvexOrder μ ν)
    (hμ2 : MemLp (id : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) 2 μ)
    (hν2 : MemLp (id : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) 2 ν) :
    measureVariance μ ≤ measureVariance ν :=
  measureVariance_le_of_convexOrder h hμ2 hν2

/-- **Property `(p1)` (strict variance gap)**: if $\mu \preceq_c \nu$ on $\mathbb{R}^d$ with
finite second moments, then $\mathrm{Var}(\mu) = \mathrm{Var}(\nu)$ if and only if $\mu = \nu$. -/
theorem measureVariance_eq_iff_eq_of_convexOrder {d : ℕ}
    {μ ν : Measure (EuclideanSpace ℝ (Fin d))}
    (h : ConvexOrder μ ν)
    (hμ2 : MemLp (id : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) 2 μ)
    (hν2 : MemLp (id : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) 2 ν) :
    measureVariance μ = measureVariance ν ↔ μ = ν := by
  refine ⟨fun hvar ↦ ?_, fun heq ↦ by rw [heq]⟩
  have : IsProbabilityMeasure μ := h.hasFiniteFirstMoment_left.isProbabilityMeasure
  obtain ⟨π, hπ⟩ := exists_isMartingaleCouplingMeasure_of_convexOrder h
  have : IsProbabilityMeasure π := hπ.isCoupling.isProbabilityMeasure
  have hcost := integral_norm_sub_sq_of_isMartingaleCouplingMeasure hπ hμ2 hν2
  rw [hvar, sub_self] at hcost
  have hfst2 : MemLp (Prod.fst : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin d)) 2 π :=
    hμ2.comp_measurePreserving hπ.isCoupling.measurePreserving_fst
  have hsnd2 : MemLp (Prod.snd : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin d)) 2 π :=
    hν2.comp_measurePreserving hπ.isCoupling.measurePreserving_snd
  have hint_diff : Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      ‖p.2 - p.1‖ ^ 2) π :=
    (hsnd2.sub hfst2).integrable_norm_pow two_ne_zero
  have hae : ∀ᵐ p ∂π, p.2 = p.1 :=
    ((integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _) hint_diff).mp hcost).mono fun p hp ↦
      sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (hp : ‖p.2 - p.1‖ ^ 2 = 0)))
  rw [← hπ.isCoupling.measurePreserving_snd.map_eq, ← hπ.isCoupling.measurePreserving_fst.map_eq]
  exact Measure.map_congr (hae.mono fun _ hp ↦ hp.symm)

/-- **Property `(p1)` (strict inequality form)**: if $\mu \preceq_c \nu$ on $\mathbb{R}^d$ with
finite second moments and $\mu \ne \nu$, then $\mathrm{Var}(\mu) < \mathrm{Var}(\nu)$. -/
theorem measureVariance_lt_of_convexOrder_of_ne {d : ℕ}
    {μ ν : Measure (EuclideanSpace ℝ (Fin d))}
    (h : ConvexOrder μ ν)
    (hμ2 : MemLp (id : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) 2 μ)
    (hν2 : MemLp (id : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) 2 ν)
    (hne : μ ≠ ν) :
    measureVariance μ < measureVariance ν :=
  lt_of_le_of_ne (measureVariance_le_of_convexOrder_euclidean h hμ2 hν2)
    (fun heq ↦ hne ((measureVariance_eq_iff_eq_of_convexOrder h hμ2 hν2).mp heq))

end VarianceAndQuadraticCost

/-! ### 3. Zero-Mean Convolution Dominance `(p2)` and Gaussian Loewner Order -/

section ConvolutionAndGaussian

/-- **Property `(p2)` (zero-mean convolution dominance)**: for any probability measure $\mu$ on
$\mathbb{R}^d$ with finite first moment and any centred probability measure $\eta$
($\mathrm{mean}(\eta) = 0$) with integrable identity, $\mu \preceq_c \mu * \eta$. -/
theorem convexOrder_conv_of_measureMean_zero {d : ℕ}
    {μ η : Measure (EuclideanSpace ℝ (Fin d))}
    (hμ : HasFiniteFirstMoment μ) [IsProbabilityMeasure η]
    (hη_int : Integrable (id : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) η)
    (hη_mean : measureMean η = 0) :
    ConvexOrder μ (μ ∗ η) := by
  have : IsProbabilityMeasure μ := hμ.isProbabilityMeasure
  have hmean0 : ∫ z, z ∂η = 0 := by rwa [← measureMean_def]
  have hκ := isDilationKernel_incrementKernel hη_int hmean0
  have hint := integrable_id_comp_incrementKernel hμ.integrable_id hη_int
  have hcx := hκ.convexOrder_comp hμ hint
  rwa [comp_incrementKernel_eq] at hcx

/-- **Centred Gaussian Loewner dominance (sufficiency)**: if $A, B \in \mathcal{S}^{d \times d}_+$
satisfy $B - A \succeq 0$, then $\mathcal{N}(0, A) \preceq_c \mathcal{N}(0, B)$. -/
theorem convexOrder_multivariateGaussian_zero_of_sub_posSemidef {d : ℕ}
    {A B : Matrix (Fin d) (Fin d) ℝ} (hA : A.PosSemidef) (hAB : (B - A).PosSemidef) :
    ConvexOrder (multivariateGaussian 0 A) (multivariateGaussian 0 B) := by
  have hconv : (multivariateGaussian 0 A) ∗ (multivariateGaussian 0 (B - A)) =
      multivariateGaussian 0 B := by
    rw [TauCeti.Probability.multivariateGaussian_conv_multivariateGaussian 0 0 hA hAB]
    simp
  rw [← hconv]
  have hμ : HasFiniteFirstMoment (multivariateGaussian 0 A) :=
    hasFiniteFirstMoment_iff.mpr ⟨inferInstance, IsGaussian.integrable_id⟩
  have hη_mean : measureMean (multivariateGaussian 0 (B - A)) = 0 := by
    rw [measureMean_def, integral_id_multivariateGaussian]
  exact convexOrder_conv_of_measureMean_zero hμ IsGaussian.integrable_id hη_mean

/-- **Centred Gaussian Loewner order equivalence**: for $A, B \in \mathcal{S}^{d \times d}_+$,
$\mathcal{N}(0, A) \preceq_c \mathcal{N}(0, B)$ holds if and only if $B - A \succeq 0$. -/
theorem convexOrder_multivariateGaussian_zero_iff {d : ℕ}
    {A B : Matrix (Fin d) (Fin d) ℝ} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    ConvexOrder (multivariateGaussian 0 A) (multivariateGaussian 0 B) ↔ (B - A).PosSemidef := by
  have hBA_herm : (B - A).IsHermitian := hB.1.sub hA.1
  refine ⟨fun hcx ↦ ⟨hBA_herm, fun x ↦ ?_⟩,
    convexOrder_multivariateGaussian_zero_of_sub_posSemidef hA⟩
  let v : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (⇑x)
  let f : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦ ⟪v, y⟫ ^ 2
  have hf_conv : ConvexOn ℝ Set.univ f := by
    refine ⟨convex_univ, fun y₁ _ y₂ _ a b ha hb hab ↦ ?_⟩
    dsimp [f]
    rw [inner_add_right, inner_smul_right, inner_smul_right]
    have hdiff : a * ⟪v, y₁⟫ ^ 2 + b * ⟪v, y₂⟫ ^ 2 - (a * ⟪v, y₁⟫ + b * ⟪v, y₂⟫) ^ 2 =
        a * b * (⟪v, y₁⟫ - ⟪v, y₂⟫) ^ 2 := by
      calc a * ⟪v, y₁⟫ ^ 2 + b * ⟪v, y₂⟫ ^ 2 - (a * ⟪v, y₁⟫ + b * ⟪v, y₂⟫) ^ 2
          = (a + b) * (a * ⟪v, y₁⟫ ^ 2 + b * ⟪v, y₂⟫ ^ 2) - (a * ⟪v, y₁⟫ + b * ⟪v, y₂⟫) ^ 2 := by
              rw [hab, one_mul]
        _ = a * b * (⟪v, y₁⟫ - ⟪v, y₂⟫) ^ 2 := by ring
    linarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (⟪v, y₁⟫ - ⟪v, y₂⟫))]
  have hf_cont : Continuous f := (continuous_const.inner continuous_id).pow 2
  have hf_int : ∀ {S : Matrix (Fin d) (Fin d) ℝ},
      Integrable f (multivariateGaussian 0 S) := fun {S} ↦ by
    have h2 : MemLp (id : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) 2
        (multivariateGaussian 0 S) := IsGaussian.memLp_two_id
    have hlin : MemLp (fun y : EuclideanSpace ℝ (Fin d) ↦ ⟪v, y⟫) 2
        (multivariateGaussian 0 S) :=
      (h2.norm.const_mul ‖v‖).mono' (continuous_const.inner continuous_id).aestronglyMeasurable
        (ae_of_all _ fun y ↦ by rw [Real.norm_eq_abs]; exact abs_real_inner_le_norm v y)
    exact (hlin.integrable_mul hlin).congr (ae_of_all _ fun y ↦ (sq (⟪v, y⟫)).symm)
  have hle := hcx.integral_le hf_conv hf_cont hf_int hf_int
  have hcov_eq : ∀ {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosSemidef),
      ∫ y : EuclideanSpace ℝ (Fin d), ⟪v, y⟫ ^ 2 ∂(multivariateGaussian 0 S) =
        (⇑x) ⬝ᵥ (S *ᵥ ⇑x) := fun {S} hS ↦ by
    have h1 := covarianceBilin_multivariateGaussian (μ := 0) hS v v
    have haemeas : AEMeasurable (fun y : EuclideanSpace ℝ (Fin d) ↦ ⟪v, y⟫)
        (multivariateGaussian 0 S) :=
      ((continuous_const.inner continuous_id :
        Continuous fun y : EuclideanSpace ℝ (Fin d) ↦ ⟪v, y⟫)).measurable.aemeasurable
    rw [covarianceBilin_apply_eq_cov IsGaussian.memLp_two_id v v,
      covariance_self haemeas, variance_eq_integral haemeas] at h1
    have hmean0 : ∫ y : EuclideanSpace ℝ (Fin d), ⟪v, y⟫ ∂(multivariateGaussian 0 S) = 0 := by
      have hc := (innerSL ℝ v).integral_comp_comm IsGaussian.integrable_id
        (μ := multivariateGaussian 0 S)
      simp only [innerSL_apply_apply, id_eq, integral_id_multivariateGaussian,
        inner_zero_right] at hc
      exact hc
    simp only [hmean0, sub_zero] at h1
    simpa [v, WithLp.ofLp_toLp] using h1
  rw [hcov_eq hA, hcov_eq hB] at hle
  have hquad_eq : ∀ M : Matrix (Fin d) (Fin d) ℝ,
      (x.sum fun i xi ↦ x.sum fun j xj ↦ star xi * M i j * xj) = (⇑x) ⬝ᵥ (M *ᵥ ⇑x) := fun M ↦ by
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ by simp)]
    conv_lhs =>
      arg 2; ext i
      rw [Finsupp.sum_fintype _ _ (fun _ ↦ by simp)]
    rw [dotProduct]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Matrix.mulVec, dotProduct, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [star_trivial]
    ring
  rw [hquad_eq (B - A)]
  simp only [Matrix.sub_mulVec, dotProduct_sub, sub_nonneg]
  exact hle

end ConvolutionAndGaussian

end Papers.arxiv_2412_00516
