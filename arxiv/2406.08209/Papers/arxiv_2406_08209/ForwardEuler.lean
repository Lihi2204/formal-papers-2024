module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yewei Xu, Qin Li, "Forward-Euler
   time-discretization for Wasserstein gradient flows can be wrong", arXiv:2406.08209 (v1),
   https://arxiv.org/abs/2406.08209v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import TauCeti.Analysis.Sobolev.WeakDeriv.Basic
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Subdifferential

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Measure.LogLikelihoodRatio
import TauCeti.Analysis.Sobolev.WeakDeriv.Interval
import TauCeti.InformationTheory.KullbackLeibler.Tilted
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.InternalEnergy.Basic
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Pushforward

/-!
# Forward-Euler Discretization and Regularity Bridge for KL Wasserstein Gradient Flows

This module formalizes the foundational definitions and regularity criteria from Section 2
(`sec:prelim`) and Section 3 (`sec:counterexamples`) of Xu and Li (`arXiv:2406.08209v1`):

1. **KL energy functional and Forward-Euler updates**: defines the Gibbs reference measure
   `gibbsMeasure U = volume.tilted (-U)` and the relative entropy functional
   `klEnergy U : TauCeti.WassersteinSpace 2 E → EReal`, together with the smooth-density
   Wasserstein velocity field `klVelocity U V = ∇U - ∇V` and the Forward-Euler transport map
   `forwardEulerStepMap h U V x = x - h • (∇U x - ∇V x)`.
2. **Change-of-variables pushforward formulas**: packages single-diffeomorphism and multi-branch
   piecewise-injective 1D density pushforward formulas for `volume.withDensity`.
3. **Wasserstein subdifferential and descending slope regularity bridge**: proves that if
   `ρ ∈ TauCeti.WassersteinSpace 2 ℝ` has Lebesgue density `p` and finite descending slope
   `TauCeti.descendingSlope (klEnergy U) ρ < ⊤` (in particular, if
   `TauCeti.wassersteinSubdifferential (klEnergy U) ρ` is nonempty), then `p` admits a locally
   integrable weak derivative on `ℝ` (`TauCeti.HasWeakLineDerivOn volume ⊤ p g 1`), and rules
   out weak differentiability whenever `p` exhibits an interior blow-up or jump discontinuity.

## Main declarations

* `Papers.arxiv_2406_08209.gibbsMeasure`, `Papers.arxiv_2406_08209.klEnergy`: Gibbs
  reference measure `e^{-U} dx` and KL divergence energy on `TauCeti.WassersteinSpace 2 E`.
* `Papers.arxiv_2406_08209.klVelocity`, `Papers.arxiv_2406_08209.forwardEulerStepMap`,
  `Papers.arxiv_2406_08209.forwardEulerPushforward`: Wasserstein first-variation gradient and
  Forward-Euler transport step.
* `Papers.arxiv_2406_08209.map_withDensity_of_measurableEquiv`,
  `Papers.arxiv_2406_08209.map_withDensity_of_measurableEquiv_1d`,
  `Papers.arxiv_2406_08209.map_withDensity_eq_of_branches_1d`: change-of-variables density
  pushforward lemmas.
* `Papers.arxiv_2406_08209.hasWeakLineDerivOn_of_descendingSlope_klEnergy_lt_top`,
  `Papers.arxiv_2406_08209.descendingSlope_klEnergy_eq_top_of_not_hasWeakLineDerivOn`,
  `Papers.arxiv_2406_08209.wassersteinSubdifferential_klEnergy_eq_empty_of_not_hasWeakLineDerivOn`
  — necessity of `W^{1,1}_{loc}(ℝ)` density regularity for finite Wasserstein slope and nonempty
  subdifferential.
* `Papers.arxiv_2406_08209.not_hasWeakLineDerivOn_of_tendsto_atTop_nhdsLT`,
  `Papers.arxiv_2406_08209.not_hasWeakLineDerivOn_of_jump_discontinuity`: obstructions to
  `W^{1,1}_{loc}(ℝ)` membership from interior blow-up or jump discontinuities.

## Source correspondence

* `main.tex` (`arXiv:2406.08209v1`):
  * `\label{eqn:forwardEuler_rho}`, `\label{eqn:subgradient}` in
    Section 2.
  * Section 3, invoking Ambrosio–Gigli–Savaré (2008),
    Lemma 10.1.5 and Theorem 10.4.9 (`\rho \in D(|\partial F|) \implies p \in W^{1,1}_{loc}`).

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Set Topology TopologicalSpace
open scoped ENNReal NNReal ContDiff Distributions RealInnerProductSpace Function

namespace Papers.arxiv_2406_08209

/-! ### KL Energy Functional and Forward-Euler Step -/

section Definitions

/-- The Gibbs measure `Z⁻¹ exp(-U) dx` with respect to Lebesgue measure on `E`. -/
def gibbsMeasure {E : Type*} [MeasureSpace E] (U : E → ℝ) : Measure E :=
  volume.tilted (fun x ↦ -U x)

/-- Definitional unfolding of `gibbsMeasure`. -/
theorem gibbsMeasure_def {E : Type*} [MeasureSpace E] (U : E → ℝ) :
    gibbsMeasure U = volume.tilted (fun x ↦ -U x) := rfl

/-- The Kullback–Leibler energy functional `F(μ) = KL(μ ‖ e^{-U})` on the quadratic Wasserstein
space `TauCeti.WassersteinSpace 2 E`. -/
def klEnergy {E : Type*} [MeasureSpace E] [PseudoEMetricSpace E]
    (U : E → ℝ) (μ : TauCeti.WassersteinSpace 2 E) : EReal :=
  (InformationTheory.klDiv ((μ : ProbabilityMeasure E) : Measure E) (gibbsMeasure U) : EReal)

/-- Definitional unfolding of `klEnergy`. -/
theorem klEnergy_def {E : Type*} [MeasureSpace E] [PseudoEMetricSpace E]
    (U : E → ℝ) (μ : TauCeti.WassersteinSpace 2 E) :
    klEnergy U μ =
      (InformationTheory.klDiv ((μ : ProbabilityMeasure E) : Measure E)
        (gibbsMeasure U) : EReal) := rfl

/-- The Wasserstein first-variation gradient `∇(δF/δμ) = ∇U - ∇V` for smooth potentials
`U, V : E → ℝ`. -/
def klVelocity {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (U V : E → ℝ) (x : E) : E :=
  gradient U x - gradient V x

/-- Definitional unfolding of `klVelocity`. -/
theorem klVelocity_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (U V : E → ℝ) (x : E) :
    klVelocity U V x = gradient U x - gradient V x := rfl

/-- The Forward-Euler transport map `T(x) = x - h (∇U(x) - ∇V(x))` with step size `h`. -/
def forwardEulerStepMap {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (h : ℝ) (U V : E → ℝ) (x : E) : E :=
  x - h • klVelocity U V x

/-- Definitional unfolding of `forwardEulerStepMap`. -/
theorem forwardEulerStepMap_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (h : ℝ) (U V : E → ℝ) (x : E) :
    forwardEulerStepMap h U V x = x - h • klVelocity U V x := rfl

/-- On `ℝ`, the Forward-Euler transport map simplifies to `x - h * (deriv U x - deriv V x)`. -/
theorem forwardEulerStepMap_real (h : ℝ) (U V : ℝ → ℝ) (x : ℝ) :
    forwardEulerStepMap h U V x = x - h * (deriv U x - deriv V x) := by
  simp [forwardEulerStepMap_def, klVelocity_def, gradient_eq_deriv, smul_eq_mul]

/-- The pushforward measure `T_♯ ρ` generated by one Forward-Euler step from potentials `U, V`. -/
def forwardEulerPushforward {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] [MeasurableSpace E] (h : ℝ) (U V : E → ℝ) (ρ : Measure E) : Measure E :=
  ρ.map (forwardEulerStepMap h U V)

/-- Definitional unfolding of `forwardEulerPushforward`. -/
theorem forwardEulerPushforward_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] [MeasurableSpace E] (h : ℝ) (U V : E → ℝ) (ρ : Measure E) :
    forwardEulerPushforward h U V ρ = ρ.map (forwardEulerStepMap h U V) := rfl

end Definitions

/-! ### Change-of-Variables Density Formulas -/

section ChangeOfVariables

/-- Pushforward of a Lebesgue density `p : E → ℝ` along a measurable equivalence `e : E ≃ᵐ E`
whose inverse `e.symm` is everywhere differentiable on a finite-dimensional real normed space
`E`. -/
theorem map_withDensity_of_measurableEquiv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E]
    [Measure.IsAddHaarMeasure (volume : Measure E)]
    (e : E ≃ᵐ E) {f' : E → E →L[ℝ] E} (hf' : ∀ y, HasFDerivAt e.symm (f' y) y)
    (p : E → ℝ) :
    (volume.withDensity (fun x ↦ ENNReal.ofReal (p x))).map e =
      volume.withDensity (fun y ↦ ENNReal.ofReal (p (e.symm y) * |(f' y).det|)) := by
  ext s hs
  have hpre : e ⁻¹' s = e.symm '' s := by
    ext x
    simp only [mem_preimage, mem_image]
    exact ⟨fun hx ↦ ⟨e x, hx, e.symm_apply_apply x⟩, fun ⟨y, hy, hxy⟩ ↦ hxy ▸ by simpa using hy⟩
  rw [Measure.map_apply e.measurable hs, hpre,
    withDensity_apply _ (e.symm.measurableEmbedding.measurableSet_image.2 hs),
    withDensity_apply _ hs,
    lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hs
      (fun y _ ↦ (hf' y).hasFDerivWithinAt) e.symm.injective.injOn]
  refine setLIntegral_congr_fun hs fun y _ ↦ ?_
  rw [← ENNReal.ofReal_mul (abs_nonneg _), mul_comm]

/-- One-dimensional pushforward of a Lebesgue density `p : ℝ → ℝ` along a measurable equivalence
`e : ℝ ≃ᵐ ℝ` whose inverse `e.symm` has derivative `f' y` everywhere. -/
theorem map_withDensity_of_measurableEquiv_1d
    (e : ℝ ≃ᵐ ℝ) {f' : ℝ → ℝ} (hf' : ∀ y, HasDerivAt e.symm (f' y) y)
    (p : ℝ → ℝ) :
    (volume.withDensity (fun x ↦ ENNReal.ofReal (p x))).map e =
      volume.withDensity (fun y ↦ ENNReal.ofReal (p (e.symm y) * |f' y|)) := by
  ext s hs
  have hpre : e ⁻¹' s = e.symm '' s := by
    ext x
    simp only [mem_preimage, mem_image]
    exact ⟨fun hx ↦ ⟨e x, hx, e.symm_apply_apply x⟩, fun ⟨y, hy, hxy⟩ ↦ hxy ▸ by simpa using hy⟩
  rw [Measure.map_apply e.measurable hs, hpre,
    withDensity_apply _ (e.symm.measurableEmbedding.measurableSet_image.2 hs),
    withDensity_apply _ hs,
    lintegral_image_eq_lintegral_abs_deriv_mul hs
      (fun y _ ↦ (hf' y).hasDerivWithinAt) e.symm.injective.injOn]
  refine setLIntegral_congr_fun hs fun y _ ↦ ?_
  rw [← ENNReal.ofReal_mul (abs_nonneg _), mul_comm]

/-- Multi-branch 1D pushforward density formula: if `T : ℝ → ℝ` is measurable and injective with
nonzero derivative `T' i` on each of `n` pairwise disjoint measurable domains `s i` whose union
covers `ℝ` up to a Lebesgue null set, with branch inverses `inv i`, then
`(volume.withDensity p).map T` has density
`q(y) = ∑ i, (T '' s i).indicator (fun y ↦ p (inv i y) / |T' i (inv i y)|) y`. -/
theorem map_withDensity_eq_of_branches_1d {n : ℕ}
    {T : ℝ → ℝ} (hTm : Measurable T)
    {s : Fin n → Set ℝ} (hs_meas : ∀ i, MeasurableSet (s i))
    (hs_disj : Pairwise (Disjoint on s))
    (hs_cover : volume (⋃ i, s i)ᶜ = 0)
    {T' : Fin n → ℝ → ℝ} (hT'_meas : ∀ i, Measurable (T' i))
    (hT_deriv : ∀ i, ∀ x ∈ s i, HasDerivWithinAt T (T' i x) (s i) x)
    (hT'_ne : ∀ i, ∀ x ∈ s i, T' i x ≠ 0)
    (hT_inj : ∀ i, InjOn T (s i))
    {inv : Fin n → ℝ → ℝ} (hinv_meas : ∀ i, Measurable (inv i))
    (hinv_left : ∀ i, ∀ x ∈ s i, inv i (T x) = x)
    {p : ℝ → ℝ} (hp0 : ∀ x, 0 ≤ p x) (hp_meas : Measurable p) :
    (volume.withDensity (fun x ↦ ENNReal.ofReal (p x))).map T =
      volume.withDensity (fun y ↦ ENNReal.ofReal
        (∑ i : Fin n, (T '' s i).indicator (fun z ↦ p (inv i z) / |T' i (inv i z)|) y)) := by
  ext A hA
  rw [Measure.map_apply hTm hA, withDensity_apply _ hA]
  set μ := volume.withDensity (fun x ↦ ENNReal.ofReal (p x))
  have hμ_null : μ (⋃ i, s i)ᶜ = 0 :=
    withDensity_absolutelyContinuous volume _ hs_cover
  have hpart : μ (T ⁻¹' A) = ∑ i : Fin n, μ (s i ∩ T ⁻¹' A) := by
    have huniv : T ⁻¹' A = ((⋃ i, s i) ∩ T ⁻¹' A) ∪ ((⋃ i, s i)ᶜ ∩ T ⁻¹' A) := by
      rw [← union_inter_distrib_right, union_compl_self, univ_inter]
    have hnull_part : μ ((⋃ i, s i)ᶜ ∩ T ⁻¹' A) = 0 :=
      measure_mono_null inter_subset_left hμ_null
    conv_lhs => rw [huniv]
    rw [measure_union (Disjoint.mono inter_subset_left inter_subset_left disjoint_compl_right)
      ((MeasurableSet.iUnion hs_meas).compl.inter (hTm hA)),
      hnull_part, add_zero, iUnion_inter]
    simpa using measure_biUnion_finset (μ := μ) (s := (Finset.univ : Finset (Fin n)))
      (fun i _ j _ hij ↦ Disjoint.mono inter_subset_left inter_subset_left (hs_disj hij))
      (fun i _ ↦ (hs_meas i).inter (hTm hA))
  have hsum_ofReal : (fun y ↦ ENNReal.ofReal
      (∑ i : Fin n, (T '' s i).indicator (fun z ↦ p (inv i z) / |T' i (inv i z)|) y)) =
      fun y ↦ ∑ i : Fin n, ENNReal.ofReal
        ((T '' s i).indicator (fun z ↦ p (inv i z) / |T' i (inv i z)|) y) := by
    ext y
    refine ENNReal.ofReal_sum_of_nonneg fun i _ ↦ ?_
    exact indicator_nonneg (fun z _ ↦ div_nonneg (hp0 _) (abs_nonneg _)) y
  have hterm_meas : ∀ i : Fin n, Measurable fun y ↦
      ENNReal.ofReal ((T '' s i).indicator (fun z ↦ p (inv i z) / |T' i (inv i z)|) y) := by
    intro i
    have himg_m : MeasurableSet (T '' s i) :=
      measurable_image_of_fderivWithin (hs_meas i)
        (fun x hx ↦ (hT_deriv i x hx).hasFDerivWithinAt) (hT_inj i)
    exact ((hp_meas.comp (hinv_meas i)).div
      (continuous_abs.measurable.comp ((hT'_meas i).comp (hinv_meas i)))).indicator
      himg_m |>.ennreal_ofReal
  have hlint_sum : ∫⁻ y in A, ∑ i : Fin n,
      ENNReal.ofReal ((T '' s i).indicator (fun z ↦ p (inv i z) / |T' i (inv i z)|) y) =
      ∑ i : Fin n, ∫⁻ y in A,
        ENNReal.ofReal ((T '' s i).indicator (fun z ↦ p (inv i z) / |T' i (inv i z)|) y) := by
    induction (Finset.univ : Finset (Fin n)) using Finset.induction_on with
    | empty => simp
    | @insert a S ha ih =>
      simp_rw [Finset.sum_insert ha]
      rw [lintegral_add_left (hterm_meas a), ih]
  rw [hpart, hsum_ofReal, hlint_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hbranch_meas : MeasurableSet (s i ∩ T ⁻¹' A) := (hs_meas i).inter (hTm hA)
  have himg_eq : T '' (s i ∩ T ⁻¹' A) = A ∩ T '' s i := by
    ext y
    simp only [mem_image, mem_inter_iff, mem_preimage]
    constructor
    · rintro ⟨x, ⟨hxs, hxA⟩, rfl⟩
      exact ⟨hxA, x, hxs, rfl⟩
    · rintro ⟨hyA, x, hxs, rfl⟩
      exact ⟨x, ⟨hxs, hyA⟩, rfl⟩
  have himg_meas : MeasurableSet (A ∩ T '' s i) := by
    rw [← himg_eq]
    exact measurable_image_of_fderivWithin hbranch_meas
      (fun x hx ↦ ((hT_deriv i x hx.1).mono inter_subset_left).hasFDerivWithinAt)
      ((hT_inj i).mono inter_subset_left)
  have hrhs : ∫⁻ y in A,
      ENNReal.ofReal ((T '' s i).indicator (fun z ↦ p (inv i z) / |T' i (inv i z)|) y) =
      ∫⁻ y in A ∩ T '' s i, ENNReal.ofReal (p (inv i y) / |T' i (inv i y)|) := by
    rw [← lintegral_indicator hA, ← lintegral_indicator himg_meas]
    refine lintegral_congr fun y ↦ ?_
    by_cases hyA : y ∈ A <;> by_cases hyI : y ∈ T '' s i <;>
      simp [hyA, hyI]
  rw [hrhs, ← himg_eq,
    lintegral_image_eq_lintegral_abs_deriv_mul hbranch_meas
      (fun x hx ↦ (hT_deriv i x hx.1).mono inter_subset_left) ((hT_inj i).mono inter_subset_left),
    withDensity_apply _ hbranch_meas]
  refine setLIntegral_congr_fun hbranch_meas fun x hx ↦ ?_
  have hne : |T' i x| ≠ 0 := abs_ne_zero.2 (hT'_ne i x hx.1)
  rw [hinv_left i x hx.1, ← ENNReal.ofReal_mul (abs_nonneg _), mul_div_cancel₀ _ hne]

end ChangeOfVariables

/-! ### Obstructions to `W^{1,1}_{loc}(ℝ)` Regularity -/

section NonSobolev

/-- A function `p : ℝ → ℝ` that diverges to `+∞` as `x → c⁻` on `(a, c)` (`a < c`) cannot admit
a weak derivative on `ℝ` (`p ∉ W^{1,1}_{loc}(ℝ)`). -/
theorem not_hasWeakLineDerivOn_of_tendsto_atTop_nhdsLT {p : ℝ → ℝ} {a c : ℝ} (hac : a < c)
    (hblow : Tendsto p (𝓝[<] c) atTop) :
    ¬ ∃ g : ℝ → ℝ, TauCeti.HasWeakLineDerivOn volume ⊤ p g 1 := by
  rintro ⟨g, hg⟩
  obtain ⟨k, hpk⟩ := hg.exists_ae_eq_add_intervalIntegral_top 0
  set F : ℝ → ℝ := fun t ↦ k + ∫ s in (0 : ℝ)..t, g s
  have hF_cont : Continuous F := by
    have hloc : LocallyIntegrable g volume :=
      locallyIntegrableOn_univ.1 hg.locallyIntegrableOn_deriv
    exact continuous_const.add
      (intervalIntegral.continuous_primitive (fun a' b' ↦
        (hloc.integrableOn_isCompact isCompact_uIcc).intervalIntegrable) 0)
  have hF_ev : ∀ᶠ t in 𝓝[<] c, F t < |F c| + 1 := by
    have hlt : F c < |F c| + 1 := by linarith [le_abs_self (F c)]
    have hnhds : ∀ᶠ t in 𝓝 c, F t < |F c| + 1 :=
      (hF_cont.continuousAt.tendsto).eventually (gt_mem_nhds hlt)
    exact nhdsWithin_le_nhds hnhds
  have hp_ev : ∀ᶠ t in 𝓝[<] c, |F c| + 1 < p t :=
    hblow.eventually (eventually_gt_atTop (|F c| + 1))
  obtain ⟨δ, hδ0, hδ_sub⟩ := Metric.mem_nhdsWithin_iff.1 (hF_ev.and hp_ev)
  set d : ℝ := min δ (c - a)
  have hd0 : 0 < d := lt_min hδ0 (sub_pos.2 hac)
  have hsub : Ioo (c - d) c ⊆ Ioo a c ∩ (Metric.ball c δ ∩ Iio c) := by
    intro t ht
    refine ⟨⟨by linarith [min_le_right δ (c - a), ht.1], ht.2⟩, ?_, ht.2⟩
    rw [Metric.mem_ball, Real.dist_eq, abs_of_neg (sub_neg.2 ht.2)]
    linarith [min_le_left δ (c - a), ht.1]
  have hvol_pos : 0 < volume (Ioo (c - d) c) := by
    rw [Real.volume_Ioo]
    exact ENNReal.ofReal_pos.2 (by linarith)
  obtain ⟨t, ht_eq, ht_mem⟩ := Filter.NeBot.nonempty_of_mem (ae_restrict_neBot.2 hvol_pos.ne')
    ((hpk.filter_mono (ae_mono Measure.restrict_le_self)).and
      (ae_restrict_mem measurableSet_Ioo))
  obtain ⟨hFt, hpt⟩ := hδ_sub (hsub ht_mem).2
  dsimp [F] at hFt
  linarith

/-- A function `p : ℝ → ℝ` with distinct left and right limits at an interior point `c` cannot
admit a weak derivative on `ℝ` (`p ∉ W^{1,1}_{loc}(ℝ)`). -/
theorem not_hasWeakLineDerivOn_of_jump_discontinuity {p : ℝ → ℝ} {a c b L₁ L₂ : ℝ}
    (hac : a < c) (hcb : c < b)
    (hcontL : ContinuousOn p (Ioo a c)) (hcontR : ContinuousOn p (Ioo c b))
    (hlimL : Tendsto p (𝓝[<] c) (𝓝 L₁)) (hlimR : Tendsto p (𝓝[>] c) (𝓝 L₂))
    (hne : L₁ ≠ L₂) :
    ¬ ∃ g : ℝ → ℝ, TauCeti.HasWeakLineDerivOn volume ⊤ p g 1 := by
  rintro ⟨g, hg⟩
  obtain ⟨k, hpk⟩ := hg.exists_ae_eq_add_intervalIntegral_top 0
  set F : ℝ → ℝ := fun t ↦ k + ∫ s in (0 : ℝ)..t, g s
  have hF_cont : Continuous F := by
    have hloc : LocallyIntegrable g volume :=
      locallyIntegrableOn_univ.1 hg.locallyIntegrableOn_deriv
    exact continuous_const.add
      (intervalIntegral.continuous_primitive (fun a' b' ↦
        (hloc.integrableOn_isCompact isCompact_uIcc).intervalIntegrable) 0)
  have heqL : EqOn p F (Ioo a c) :=
    Measure.eqOn_open_of_ae_eq (hpk.filter_mono (ae_mono Measure.restrict_le_self))
      isOpen_Ioo hcontL hF_cont.continuousOn
  have heqR : EqOn p F (Ioo c b) :=
    Measure.eqOn_open_of_ae_eq (hpk.filter_mono (ae_mono Measure.restrict_le_self))
      isOpen_Ioo hcontR hF_cont.continuousOn
  have hFL : Tendsto F (𝓝[<] c) (𝓝 L₁) := by
    refine hlimL.congr' ?_
    filter_upwards [Ioo_mem_nhdsLT hac] with t ht using heqL ht
  have hFR : Tendsto F (𝓝[>] c) (𝓝 L₂) := by
    refine hlimR.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT hcb] with t ht using heqR ht
  have hFc1 : F c = L₁ :=
    tendsto_nhds_unique (hF_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) hFL
  have hFc2 : F c = L₂ :=
    tendsto_nhds_unique (hF_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) hFR
  exact hne (hFc1.symm.trans hFc2)

end NonSobolev

/-! ### Wasserstein Subdifferential and Slope Regularity Bridge -/

section SubdifferentialRegularity

private lemma exists_homeomorph_id_add_smul_testFunction (φ : 𝓓((⊤ : Opens ℝ), ℝ)) {t : ℝ}
    (ht : |t| * (⨆ x : ℝ, |deriv (φ : ℝ → ℝ) x|) < 1 / 2) :
    ∃ e : ℝ ≃ₜ ℝ, (∀ x, e x = x + t * (φ : ℝ → ℝ) x) ∧
      (∀ x ∉ tsupport (φ : ℝ → ℝ), e x = x ∧ e.symm x = x) ∧
      (∀ x, HasDerivAt e (1 + t * deriv (φ : ℝ → ℝ) x) x) ∧
      (∀ x, 1 / 2 ≤ 1 + t * deriv (φ : ℝ → ℝ) x) ∧
      (∀ y, HasDerivAt e.symm (1 + t * deriv (φ : ℝ → ℝ) (e.symm y))⁻¹ y) := by
  set M₁ : ℝ := ⨆ x : ℝ, |deriv (φ : ℝ → ℝ) x|
  have hφ_c1 : ContDiff ℝ 1 (φ : ℝ → ℝ) := φ.contDiff.of_le (by simp)
  have hd_cont : Continuous (deriv (φ : ℝ → ℝ)) := hφ_c1.continuous_deriv le_rfl
  have hd_supp : HasCompactSupport (deriv (φ : ℝ → ℝ)) :=
    HasCompactSupport.of_support_subset_isCompact φ.hasCompactSupport support_deriv_subset
  have hd_bdd : BddAbove (range fun x : ℝ ↦ |deriv (φ : ℝ → ℝ) x|) := by
    obtain ⟨B, hB⟩ := hd_supp.exists_bound_of_continuous hd_cont
    exact ⟨B, by rintro _ ⟨x, rfl⟩; exact hB x⟩
  have hd_le : ∀ x, |deriv (φ : ℝ → ℝ) x| ≤ M₁ := fun x ↦ le_ciSup hd_bdd x
  have hderiv_ge : ∀ x, 1 / 2 ≤ 1 + t * deriv (φ : ℝ → ℝ) x := by
    intro x
    have hmul : |t * deriv (φ : ℝ → ℝ) x| ≤ |t| * M₁ := by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (hd_le x) (abs_nonneg t)
    linarith [(abs_le.1 hmul).1]
  let f : ℝ → ℝ := fun x ↦ x + t * (φ : ℝ → ℝ) x
  have hf_deriv : ∀ x, HasDerivAt f (1 + t * deriv (φ : ℝ → ℝ) x) x := fun x ↦
    (hasDerivAt_id x).add (((hφ_c1.differentiable one_ne_zero x).hasDerivAt).const_mul t)
  have hf_mono : StrictMono f :=
    strictMono_of_hasDerivAt_pos hf_deriv fun x ↦ by linarith [hderiv_ge x]
  have hf_outside : ∀ x ∉ tsupport (φ : ℝ → ℝ), f x = x := by
    intro x hx
    simp [f, image_eq_zero_of_notMem_tsupport hx]
  have hf_surj : Function.Surjective f := by
    obtain ⟨R₀, hR₀⟩ := φ.hasCompactSupport.isBounded.subset_closedBall (0 : ℝ)
    set R : ℝ := max R₀ 0
    have hR_nonneg : 0 ≤ R := le_max_right R₀ 0
    have hR : tsupport (φ : ℝ → ℝ) ⊆ Metric.closedBall 0 R :=
      hR₀.trans (Metric.closedBall_subset_closedBall (le_max_left R₀ 0))
    have hR' : ∀ x, R < |x| → f x = x := by
      intro x hx
      refine hf_outside x fun hmem ↦ ?_
      have hxb := hR hmem
      simp only [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at hxb
      linarith
    have hbot : Tendsto f atBot atBot := by
      refine tendsto_id.congr' ((eventually_lt_atBot (-R)).mono fun x hx ↦ ?_)
      symm
      exact hR' x (by rw [abs_of_neg (by linarith)]; linarith)
    have htop : Tendsto f atTop atTop := by
      refine tendsto_id.congr' ((eventually_gt_atTop R).mono fun x hx ↦ ?_)
      symm
      exact hR' x (by rw [abs_of_pos (by linarith)]; linarith)
    have hf_cont : Continuous f := continuous_id.add (φ.continuous.const_mul t)
    exact hf_cont.surjective htop hbot
  let e : ℝ ≃ₜ ℝ := (StrictMono.orderIsoOfSurjective f hf_mono hf_surj).toHomeomorph
  have he_apply : ∀ x, e x = f x := fun _ ↦ rfl
  refine ⟨e, he_apply, ?_, hf_deriv, hderiv_ge, ?_⟩
  · intro x hx
    refine ⟨hf_outside x hx, ?_⟩
    conv_lhs => rw [← hf_outside x hx, ← he_apply x]
    exact e.symm_apply_apply x
  · intro y
    have hne : 1 + t * deriv (φ : ℝ → ℝ) (e.symm y) ≠ 0 := by linarith [hderiv_ge (e.symm y)]
    refine HasDerivAt.of_local_left_inverse e.symm.continuous.continuousAt
      (by simpa [he_apply] using hf_deriv (e.symm y)) hne ?_
    exact Eventually.of_forall fun z ↦ e.apply_symm_apply z

private lemma abs_log_one_add_le_two_mul {u : ℝ} (hu : -(1 / 2) ≤ u) :
    |Real.log (1 + u)| ≤ 2 * |u| := by
  have hpos : 0 < 1 + u := by linarith
  rw [abs_le]
  constructor
  · have h1 := Real.one_sub_inv_le_log_of_pos hpos
    have h2 : -(2 * |u|) ≤ 1 - (1 + u)⁻¹ := by
      have hid : 1 - (1 + u)⁻¹ = u / (1 + u) := by field_simp [hpos.ne']; ring
      rw [hid]
      rcases le_or_gt 0 u with hu0 | hu0
      · rw [abs_of_nonneg hu0]
        have : 0 ≤ u / (1 + u) := div_nonneg hu0 hpos.le
        linarith
      · rw [abs_of_neg hu0, le_div_iff₀ hpos]
        nlinarith
    linarith
  · exact (Real.log_le_sub_one_of_pos hpos).trans (by linarith [le_abs_self u, abs_nonneg u])

/-- If `U : ℝ → ℝ` is `C²` with `exp (-U)` Lebesgue integrable and
`ρ ∈ TauCeti.WassersteinSpace 2 ℝ` has density `p` (`0 ≤ p`) and finite KL energy
`klEnergy U ρ ≠ ⊤`, then finiteness of the descending slope
integrable weak derivative on `ℝ` (`p ∈ W^{1,1}_{loc}(ℝ)`), following Ambrosio–Gigli–Savaré
(2008), Theorem 10.4.9. -/
theorem hasWeakLineDerivOn_of_descendingSlope_klEnergy_lt_top
    {U : ℝ → ℝ} (hU_diff : ContDiff ℝ 2 U)
    (hU_int : Integrable (fun x : ℝ ↦ Real.exp (-U x)) volume)
    {ρ : TauCeti.WassersteinSpace 2 ℝ} {p : ℝ → ℝ}
    (hp0 : ∀ x, 0 ≤ p x) (hpm : Measurable p)
    (hρ_dens : (ρ : Measure ℝ) = volume.withDensity (fun x ↦ ENNReal.ofReal (p x)))
    (hfin : klEnergy U ρ ≠ ⊤)
    (hslope : TauCeti.descendingSlope (klEnergy U) ρ < ⊤) :
    ∃ g : ℝ → ℝ, TauCeti.HasWeakLineDerivOn volume ⊤ p g 1 := by
  set μ : Measure ℝ := ((ρ : ProbabilityMeasure ℝ) : Measure ℝ)
  have hμ_prob : IsProbabilityMeasure μ := inferInstance
  set γ : Measure ℝ := gibbsMeasure U
  have hγ_prob : IsProbabilityMeasure γ := isProbabilityMeasure_tilted hU_int
  set Z : ℝ := ∫ x : ℝ, Real.exp (-U x)
  have hZ_pos : 0 < Z := integral_exp_pos hU_int
  have hp_int : Integrable p volume := by
    have hlint : ∫⁻ x, ENNReal.ofReal (p x) ≠ (∞ : ℝ≥0∞) := by
      have h1 : μ univ = 1 := measure_univ
      rw [hρ_dens, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at h1
      simp [h1]
    exact (lintegral_ofReal_ne_top_iff_integrable hpm.aestronglyMeasurable
      (Eventually.of_forall hp0)).1 hlint
  have hkl_ne_top : InformationTheory.klDiv μ γ ≠ (∞ : ℝ≥0∞) := by
    intro htop
    apply hfin
    simp [klEnergy_def, μ, γ, htop]
  obtain ⟨hμγ_ac, hllr_int⟩ := InformationTheory.klDiv_ne_top_iff.1 hkl_ne_top
  set C : ℝ := (TauCeti.descendingSlope (klEnergy U) ρ).toReal + 1
  have hC_pos : 0 < C := by
    linarith [ENNReal.toReal_nonneg (a := TauCeti.descendingSlope (klEnergy U) ρ)]
  have hslope_lt : TauCeti.descendingSlope (klEnergy U) ρ < ENNReal.ofReal C := by
    rw [← ENNReal.ofReal_toReal hslope.ne]
    exact (ENNReal.ofReal_lt_ofReal_iff hC_pos).2 (by linarith)
  rw [TauCeti.descendingSlope_def] at hslope_lt
  have hev_slope : ∀ᶠ ν : TauCeti.WassersteinSpace 2 ℝ in 𝓝[≠] ρ,
      (klEnergy U ρ - klEnergy U ν).toENNReal / edist ρ ν < ENNReal.ofReal C :=
    eventually_lt_of_limsup_lt hslope_lt
  obtain ⟨δ₀, hδ₀_pos, hδ₀_ball⟩ := Metric.mem_nhdsWithin_iff.1 hev_slope
  have hφ_memLp : ∀ φ : 𝓓((⊤ : Opens ℝ), ℝ), MemLp (φ : ℝ → ℝ) 2 μ := by
    intro φ
    obtain ⟨B, hB⟩ := φ.hasCompactSupport.exists_bound_of_continuous φ.continuous
    exact MemLp.of_bound φ.continuous.aestronglyMeasurable B (Eventually.of_forall hB)
  have hone_side : ∀ φ : 𝓓((⊤ : Opens ℝ), ℝ),
      ∫ x : ℝ, (deriv (φ : ℝ → ℝ) x - deriv U x * (φ : ℝ → ℝ) x) * p x ≤
        C * (eLpNorm (φ : ℝ → ℝ) 2 μ).toReal := by
    intro φ
    set K : Set ℝ := tsupport (φ : ℝ → ℝ)
    have hK_comp : IsCompact K := φ.hasCompactSupport
    have hφ_c1 : ContDiff ℝ 1 (φ : ℝ → ℝ) := φ.contDiff.of_le (by simp)
    have hd_cont : Continuous (deriv (φ : ℝ → ℝ)) := hφ_c1.continuous_deriv le_rfl
    set Nφ : ℝ := (eLpNorm (φ : ℝ → ℝ) 2 μ).toReal
    have hNφ_nonneg : 0 ≤ Nφ := ENNReal.toReal_nonneg
    set M₀ : ℝ := ⨆ x : ℝ, |(φ : ℝ → ℝ) x|
    have hM₀_bdd : BddAbove (range fun x : ℝ ↦ |(φ : ℝ → ℝ) x|) := by
      obtain ⟨B, hB⟩ := φ.hasCompactSupport.exists_bound_of_continuous φ.continuous
      exact ⟨B, by rintro _ ⟨x, rfl⟩; exact hB x⟩
    have hM₀_nonneg : 0 ≤ M₀ := Real.iSup_nonneg fun _ ↦ abs_nonneg _
    have hφ_le : ∀ x, |(φ : ℝ → ℝ) x| ≤ M₀ := fun x ↦ le_ciSup hM₀_bdd x
    set M₁ : ℝ := ⨆ x : ℝ, |deriv (φ : ℝ → ℝ) x|
    have hd_bdd : BddAbove (range fun x : ℝ ↦ |deriv (φ : ℝ → ℝ) x|) := by
      obtain ⟨B, hB⟩ := (HasCompactSupport.of_support_subset_isCompact hK_comp
        support_deriv_subset).exists_bound_of_continuous hd_cont
      exact ⟨B, by rintro _ ⟨x, rfl⟩; exact hB x⟩
    have hM₁_nonneg : 0 ≤ M₁ := Real.iSup_nonneg fun _ ↦ abs_nonneg _
    have hd_le : ∀ x, |deriv (φ : ℝ → ℝ) x| ≤ M₁ := fun x ↦ le_ciSup hd_bdd x
    set t_max : ℝ := min (1 / (4 * (M₁ + 1))) (δ₀ / (2 * (Nφ + 1)))
    have ht_max_pos : 0 < t_max := lt_min (by positivity) (by positivity)
    have hdiff_bound : ∀ t : ℝ, 0 < t → t < t_max →
        ∫ x : ℝ, (Real.log (1 + t * deriv (φ : ℝ → ℝ) x) -
          (U (x + t * (φ : ℝ → ℝ) x) - U x)) * p x ≤ C * t * Nφ := by
      intro t ht0 htt
      have ht_M₁ : |t| * M₁ < 1 / 2 := by
        rw [abs_of_pos ht0]
        have h1 : t < 1 / (4 * (M₁ + 1)) := lt_of_lt_of_le htt (min_le_left _ _)
        have h2 : t * (4 * (M₁ + 1)) < 1 := (lt_div_iff₀ (by positivity)).1 h1
        nlinarith
      obtain ⟨e, he_app, _, _, he_ge, he_symm_deriv⟩ :=
        exists_homeomorph_id_add_smul_testFunction φ ht_M₁
      have hT_memLp : MemLp (e : ℝ → ℝ) 2 μ := by
        have hid : MemLp (id : ℝ → ℝ) 2 μ := by
          have hm := (TauCeti.hasFiniteMoment_iff_memLp_edist (x := (0 : ℝ))
            measurable_edist_right.aestronglyMeasurable).1 ρ.hasFiniteMoment
          exact (memLp_congr_eNorm (measurable_edist_right.comp_aemeasurable
            aemeasurable_id).aestronglyMeasurable aestronglyMeasurable_id
            (Eventually.of_forall fun x ↦ by simp [eDist_eq_eNorm_sub])).1 hm
        have heq : (e : ℝ → ℝ) = fun x ↦ id x + t • (φ : ℝ → ℝ) x :=
          funext fun x ↦ by simp [he_app x, smul_eq_mul]
        rw [heq]
        exact hid.add ((hφ_memLp φ).const_smul t)
      obtain ⟨ν, hν_eq⟩ := TauCeti.exists_coe_eq_map_of_memLp hT_memLp
      have hdist_le : dist ν ρ ≤ t * Nφ := by
        have hdiag : TauCeti.IsCoupling (μ.map fun x ↦ (x, x)) μ μ :=
          ⟨by rw [Measure.fst, Measure.map_map (g := Prod.fst) (f := fun x : ℝ ↦ (x, x))
                measurable_fst (measurable_id.prodMk measurable_id)]; exact Measure.map_id,
           by rw [Measure.snd, Measure.map_map (g := Prod.snd) (f := fun x : ℝ ↦ (x, x))
                measurable_snd (measurable_id.prodMk measurable_id)]; exact Measure.map_id⟩
        have hw := TauCeti.wassersteinEDist_map_le_eLpNorm (p := 2) hdiag
          aestronglyMeasurable_id e.continuous.aestronglyMeasurable
        rw [Measure.map_id, ← hν_eq] at hw
        have hel : eLpNorm (fun q : ℝ × ℝ ↦ edist (id q.1) (e q.2)) 2 (μ.map fun x ↦ (x, x)) =
            ENNReal.ofReal (t * Nφ) := by
          rw [eLpNorm_map_measure (g := fun q : ℝ × ℝ ↦ edist (id q.1) (e q.2))
            (f := fun x : ℝ ↦ (x, x))
            (continuous_edist.comp
              (continuous_fst.prodMk (e.continuous.comp continuous_snd))).aestronglyMeasurable
            (measurable_id.prodMk measurable_id).aemeasurable]
          have hfn : ((fun q : ℝ × ℝ ↦ edist (id q.1) (e q.2)) ∘ fun x ↦ (x, x)) =
              fun x ↦ ‖(t • (φ : ℝ → ℝ)) x‖ₑ := by
            ext x
            simp [he_app x, edist_dist, Real.dist_eq, abs_mul, abs_of_pos ht0,
              Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_mul ht0.le]
          rw [hfn, eLpNorm_eNorm, eLpNorm_const_smul t (φ : ℝ → ℝ) 2 μ,
            Real.eNorm_eq_ofReal_abs, abs_of_pos ht0,
            ← ENNReal.ofReal_toReal (hφ_memLp φ).eLpNorm_ne_top,
            ← ENNReal.ofReal_mul ht0.le]
          exact (φ.continuous.const_smul t).aestronglyMeasurable
        rw [hel] at hw
        rw [dist_edist, edist_comm, TauCeti.WassersteinSpace.edist_def]
        exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hw).trans_eq
          (ENNReal.toReal_ofReal (mul_nonneg ht0.le hNφ_nonneg))
      set p_ν : ℝ → ℝ := fun y ↦ p (e.symm y) * |(1 + t * deriv (φ : ℝ → ℝ) (e.symm y))⁻¹|
      have hν_dens : (ν : Measure ℝ) = volume.withDensity (fun y ↦ ENNReal.ofReal (p_ν y)) :=
        hν_eq.trans ((congrArg (Measure.map e) hρ_dens).trans
          (map_withDensity_of_measurableEquiv_1d e.toMeasurableEquiv he_symm_deriv p))
      have hν_ac_vol : (ν : Measure ℝ) ≪ volume := by
        rw [hν_dens]; exact withDensity_absolutelyContinuous _ _
      have hν_ac_γ : (ν : Measure ℝ) ≪ γ :=
        hν_ac_vol.trans (absolutelyContinuous_tilted hU_int)
      have hllr_μ_vol : llr μ volume =ᵐ[μ] fun x ↦ Real.log (p x) := by
        have hrn : μ.rnDeriv volume =ᵐ[volume] fun x ↦ ENNReal.ofReal (p x) := by
          rw [show μ = volume.withDensity (fun x ↦ ENNReal.ofReal (p x)) from hρ_dens]
          exact Measure.rnDeriv_withDensity volume hpm.ennreal_ofReal
        filter_upwards [(hρ_dens ▸ withDensity_absolutelyContinuous volume _) hrn] with x hx
        rw [llr, hx, ENNReal.toReal_ofReal (hp0 x)]
      have hllr_ν_vol :
          llr (ν : Measure ℝ) volume =ᵐ[(ν : Measure ℝ)] fun y ↦ Real.log (p_ν y) := by
        have hrn : (ν : Measure ℝ).rnDeriv volume =ᵐ[volume] fun y ↦ ENNReal.ofReal (p_ν y) := by
          rw [hν_dens]
          refine Measure.rnDeriv_withDensity volume ?_
          have hinv_cont : Continuous fun y : ℝ ↦ (1 + t * deriv (φ : ℝ → ℝ) (e.symm y))⁻¹ :=
            (continuous_const.add (continuous_const.mul (hd_cont.comp e.symm.continuous))).inv₀
              (fun y ↦ by
                dsimp only [Pi.add_apply, Pi.mul_apply, Function.comp_apply]
                linarith [he_ge (e.symm y)])
          exact ((hpm.comp e.symm.measurable).mul hinv_cont.abs.measurable).ennreal_ofReal
        filter_upwards [hν_ac_vol hrn] with y hy
        rw [llr, hy, ENNReal.toReal_ofReal (mul_nonneg (hp0 _) (abs_nonneg _))]
      have hμ_ac_vol : μ ≪ volume := hμγ_ac.trans (tilted_absolutelyContinuous volume _)
      have hllr_μ_γ : llr μ γ =ᵐ[μ] fun x ↦ Real.log (p x) + U x + Real.log Z := by
        filter_upwards [llr_tilted_right hμ_ac_vol hU_int, hllr_μ_vol] with x hx1 hx2
        dsimp only [γ, gibbsMeasure_def]
        rw [hx1, hx2]
        simp [Z]
        ring
      have hllr_ν_γ : llr (ν : Measure ℝ) γ =ᵐ[(ν : Measure ℝ)]
          fun y ↦ Real.log (p_ν y) + U y + Real.log Z := by
        filter_upwards [llr_tilted_right hν_ac_vol hU_int, hllr_ν_vol] with y hy1 hy2
        dsimp only [γ, gibbsMeasure_def]
        rw [hy1, hy2]
        simp [Z]
        ring
      set Δ : ℝ → ℝ := fun x ↦ -Real.log (1 + t * deriv (φ : ℝ → ℝ) x) + (U (e x) - U x)
      have hΔ_supp : ∀ x ∉ K, Δ x = 0 := by
        intro x hx
        have hφ0 : (φ : ℝ → ℝ) x = 0 := image_eq_zero_of_notMem_tsupport hx
        have hd0 : deriv (φ : ℝ → ℝ) x = 0 :=
          Function.notMem_support.1 fun h ↦ hx (support_deriv_subset h)
        simp [Δ, he_app x, hφ0, hd0]
      have hΔ_cont : Continuous Δ :=
        (continuous_iff_continuousAt.2 fun x ↦
          (Real.continuousAt_log (by linarith [he_ge x])).comp (by fun_prop)).neg.add
          ((hU_diff.continuous.comp e.continuous).sub hU_diff.continuous)
      have hΔ_int : Integrable Δ μ := by
        obtain ⟨B, hB⟩ := (HasCompactSupport.of_support_subset_isCompact hK_comp
          fun x hx ↦ not_not.1 fun hxK ↦ hx (hΔ_supp x hxK)).exists_bound_of_continuous hΔ_cont
        exact (integrable_const B).mono' hΔ_cont.measurable.aestronglyMeasurable
          (Eventually.of_forall hB)
      have hp_pos_ae : ∀ᵐ x ∂μ, 0 < p x := by
        rw [show μ = volume.withDensity (fun x ↦ ENNReal.ofReal (p x)) from hρ_dens,
          ae_withDensity_iff hpm.ennreal_ofReal]
        filter_upwards with x hx
        exact ENNReal.ofReal_pos.1 (pos_iff_ne_zero.2 hx)
      have hpull : (fun x ↦ llr (ν : Measure ℝ) γ (e x)) =ᵐ[μ]
          fun x ↦ llr μ γ x + Δ x := by
        have hmp : MeasurePreserving e μ (ν : Measure ℝ) := ⟨e.measurable, hν_eq.symm⟩
        filter_upwards [hmp.quasiMeasurePreserving.ae_eq_comp hllr_ν_γ, hllr_μ_γ,
          hp_pos_ae] with x hy hμx hpx
        dsimp only [Function.comp_apply] at hy
        rw [hy, hμx]
        have hden : 0 < 1 + t * deriv (φ : ℝ → ℝ) x := by linarith [he_ge x]
        simp only [p_ν, e.symm_apply_apply, abs_of_pos (inv_pos.2 hden), Δ]
        rw [Real.log_mul hpx.ne' (inv_pos.2 hden).ne', Real.log_inv]
        ring
      have hint_comp : Integrable (fun x ↦ llr (ν : Measure ℝ) γ (e x)) μ :=
        (hllr_int.add hΔ_int).congr hpull.symm
      have hllr_ν_int : Integrable (llr (ν : Measure ℝ) γ) (ν : Measure ℝ) := by
        have hmap : Integrable (llr (ν : Measure ℝ) γ) (Measure.map e (ρ : Measure ℝ)) :=
          (integrable_map_measure (measurable_llr (ν : Measure ℝ) γ).aestronglyMeasurable
            e.measurable.aemeasurable).2 hint_comp
        exact hν_eq.symm ▸ hmap
      have hkl_ν_ne_top : InformationTheory.klDiv (ν : Measure ℝ) γ ≠ (∞ : ℝ≥0∞) :=
        InformationTheory.klDiv_ne_top_iff.2 ⟨hν_ac_γ, hllr_ν_int⟩
      have hnonneg1 : 0 ≤ ∫ x, llr μ γ x ∂μ := by
        have hP := InformationTheory.integral_llr_add_sub_measure_univ_nonneg hμγ_ac hllr_int
        simpa using hP
      have hnonneg2 : 0 ≤ ∫ x, llr (ν : Measure ℝ) γ x ∂(ν : Measure ℝ) := by
        have hP := InformationTheory.integral_llr_add_sub_measure_univ_nonneg hν_ac_γ hllr_ν_int
        simpa using hP
      have hkl_diff : (InformationTheory.klDiv μ γ).toReal -
          (InformationTheory.klDiv (ν : Measure ℝ) γ).toReal =
          ∫ x : ℝ, (Real.log (1 + t * deriv (φ : ℝ → ℝ) x) -
            (U (x + t * (φ : ℝ → ℝ) x) - U x)) * p x := by
        rw [InformationTheory.klDiv_of_ac_of_integrable hμγ_ac hllr_int,
          InformationTheory.klDiv_of_ac_of_integrable hν_ac_γ hllr_ν_int]
        simp only [probReal_univ, add_sub_cancel_right]
        rw [ENNReal.toReal_ofReal hnonneg1, ENNReal.toReal_ofReal hnonneg2]
        have hint_ν_eq : ∫ x, llr (ν : Measure ℝ) γ x ∂(ν : Measure ℝ) =
            ∫ x, llr μ γ x ∂μ + ∫ x, Δ x ∂μ := by
          calc ∫ x, llr (ν : Measure ℝ) γ x ∂(ν : Measure ℝ)
              = ∫ x, llr (ν : Measure ℝ) γ x ∂(Measure.map e μ) := by congr 1
            _ = ∫ x, llr (ν : Measure ℝ) γ (e x) ∂μ :=
                  integral_map e.measurable.aemeasurable
                    (measurable_llr (ν : Measure ℝ) γ).aestronglyMeasurable
            _ = ∫ x, (llr μ γ x + Δ x) ∂μ := integral_congr_ae hpull
            _ = ∫ x, llr μ γ x ∂μ + ∫ x, Δ x ∂μ := integral_add hllr_int hΔ_int
        rw [hint_ν_eq]
        have hsub : ∫ x, llr μ γ x ∂μ - (∫ x, llr μ γ x ∂μ + ∫ x, Δ x ∂μ) =
            ∫ x, (-Δ x) ∂μ := by
          rw [integral_neg]; ring
        rw [hsub, show μ = volume.withDensity (fun x ↦ ENNReal.ofReal (p x)) from hρ_dens,
          integral_withDensity_eq_integral_toReal_smul hpm.ennreal_ofReal
            (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
        refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
        simp only [ENNReal.toReal_ofReal (hp0 x), Δ, he_app x, smul_eq_mul, mul_comm,
          sub_eq_add_neg, mul_neg]
        ring
      have hkl_le : (klEnergy U ρ - klEnergy U ν).toENNReal ≤ ENNReal.ofReal (C * (t * Nφ)) := by
        by_cases hνρ : ν = ρ
        · subst hνρ
          have hne_bot : klEnergy U ν ≠ ⊥ := by simp [klEnergy_def]
          rw [EReal.sub_self hfin hne_bot]
          simp
        · have hdist_lt : dist ν ρ < δ₀ := by
            have h1 : t < δ₀ / (2 * (Nφ + 1)) := lt_of_lt_of_le htt (min_le_right _ _)
            have h2 : t * (2 * (Nφ + 1)) < δ₀ := (lt_div_iff₀ (by positivity)).1 h1
            nlinarith
          have hlt' : (klEnergy U ρ - klEnergy U ν).toENNReal / edist ρ ν < ENNReal.ofReal C :=
            hδ₀_ball ⟨hdist_lt, hνρ⟩
          have hed_ne : edist ρ ν ≠ ⊤ := edist_ne_top ρ ν
          have h1 : (klEnergy U ρ - klEnergy U ν).toENNReal ≤ ENNReal.ofReal C * edist ρ ν :=
            ((ENNReal.div_le_iff_le_mul (a := (klEnergy U ρ - klEnergy U ν).toENNReal)
              (b := edist ρ ν) (c := ENNReal.ofReal C)
              (Or.inl fun h0 ↦ hνρ (edist_eq_zero.1 h0).symm) (Or.inl hed_ne)).1 hlt'.le)
          refine h1.trans ?_
          rw [ENNReal.ofReal_mul hC_pos.le]
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          rw [← ENNReal.ofReal_toReal hed_ne, ← dist_edist, dist_comm]
          exact ENNReal.ofReal_le_ofReal hdist_le
      have hsub_eq : (klEnergy U ρ - klEnergy U ν).toENNReal =
          ENNReal.ofReal ((InformationTheory.klDiv μ γ).toReal -
            (InformationTheory.klDiv (ν : Measure ℝ) γ).toReal) := by
        simp only [klEnergy_def, μ, γ]
        have h1 : ENNReal.ofReal (InformationTheory.klDiv (ρ : Measure ℝ) (gibbsMeasure U)).toReal =
            InformationTheory.klDiv (ρ : Measure ℝ) (gibbsMeasure U) :=
          ENNReal.ofReal_toReal hkl_ne_top
        have h2 : ENNReal.ofReal (InformationTheory.klDiv (ν : Measure ℝ) (gibbsMeasure U)).toReal =
            InformationTheory.klDiv (ν : Measure ℝ) (gibbsMeasure U) :=
          ENNReal.ofReal_toReal hkl_ν_ne_top
        rw [← h1, ← h2, EReal.coe_ennreal_ofReal, EReal.coe_ennreal_ofReal,
          max_eq_left ENNReal.toReal_nonneg, max_eq_left ENNReal.toReal_nonneg,
          ← EReal.coe_sub, EReal.real_coe_toENNReal,
          ENNReal.toReal_ofReal ENNReal.toReal_nonneg,
          ENNReal.toReal_ofReal ENNReal.toReal_nonneg]
      rw [hsub_eq] at hkl_le
      have hreal := (ENNReal.ofReal_le_ofReal_iff
        (mul_nonneg (mul_nonneg hC_pos.le ht0.le) hNφ_nonneg)).1
        (by simpa [mul_assoc] using hkl_le)
      linarith
    -- Pass to `t_n = t_max / (n + 2) → 0` via Dominated Convergence.
    let seq : ℕ → ℝ := fun n ↦ t_max / (n + 2 : ℝ)
    have hseq_pos : ∀ n, 0 < seq n := fun n ↦ by dsimp [seq]; positivity
    have hseq_lt : ∀ n, seq n < t_max := fun n ↦ by
      dsimp [seq]
      exact div_lt_self ht_max_pos (by linarith [Nat.cast_nonneg (α := ℝ) n])
    have hseq_tendsto : Tendsto seq atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    obtain ⟨R, hR⟩ := hK_comp.isBounded.subset_closedBall (0 : ℝ)
    let box : Set ℝ := Icc (-(|R| + t_max * M₀)) (|R| + t_max * M₀)
    have hbox_conv : Convex ℝ box := convex_Icc _ _
    have hdU_cont : Continuous (deriv U) := (hU_diff.of_le (by simp)).continuous_deriv le_rfl
    obtain ⟨M_U, hM_U⟩ := isCompact_Icc.exists_bound_of_continuousOn hdU_cont.continuousOn
    let fn : ℕ → ℝ → ℝ := fun n x ↦
      ((Real.log (1 + seq n * deriv (φ : ℝ → ℝ) x) -
        (U (x + seq n * (φ : ℝ → ℝ) x) - U x)) * p x) / seq n
    let bound : ℝ → ℝ := fun x ↦ (2 * M₁ + (|M_U| + 1) * M₀) * p x
    have hbound_int : Integrable bound volume := hp_int.const_mul _
    have hfn_meas : ∀ n, AEStronglyMeasurable (fn n) volume := by
      intro n
      refine (((Real.measurable_log.comp (measurable_const.add
        (measurable_const.mul hd_cont.measurable))).sub
        ((hU_diff.continuous.measurable.comp (measurable_id.add
          (measurable_const.mul φ.continuous.measurable))).sub
          hU_diff.continuous.measurable)).mul hpm |>.div_const _).aestronglyMeasurable
    have hfn_bound : ∀ n, ∀ᵐ x ∂volume, ‖fn n x‖ ≤ bound x := by
      intro n
      refine Eventually.of_forall fun x ↦ ?_
      rw [Real.norm_eq_abs]
      by_cases hxK : x ∈ K
      · have hxR : |x| ≤ |R| := by
          have hxb := hR hxK
          simp only [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at hxb
          exact hxb.trans (le_abs_self R)
        have harg_ge : -(1 / 2) ≤ seq n * deriv (φ : ℝ → ℝ) x := by
          have h1 : |seq n * deriv (φ : ℝ → ℝ) x| ≤ seq n * M₁ := by
            rw [abs_mul, abs_of_pos (hseq_pos n)]
            exact mul_le_mul_of_nonneg_left (hd_le x) (hseq_pos n).le
          have h2 : seq n * M₁ < 1 / 2 := by
            have := (lt_div_iff₀ (by positivity)).1 ((hseq_lt n).trans_le (min_le_left _ _))
            nlinarith
          linarith [(abs_le.1 h1).1]
        have hlog_b : |Real.log (1 + seq n * deriv (φ : ℝ → ℝ) x)| ≤ 2 * M₁ * seq n := by
          refine (abs_log_one_add_le_two_mul harg_ge).trans ?_
          rw [abs_mul, abs_of_pos (hseq_pos n)]
          nlinarith [hd_le x, hseq_pos n]
        have hx_box : x ∈ box :=
          ⟨by linarith [neg_abs_le x, mul_nonneg ht_max_pos.le hM₀_nonneg],
           by linarith [le_abs_self x, mul_nonneg ht_max_pos.le hM₀_nonneg]⟩
        have hy_box : x + seq n * (φ : ℝ → ℝ) x ∈ box := by
          have hstep : |seq n * (φ : ℝ → ℝ) x| ≤ t_max * M₀ := by
            rw [abs_mul, abs_of_pos (hseq_pos n)]
            exact mul_le_mul (hseq_lt n).le (hφ_le x) (abs_nonneg _) ht_max_pos.le
          exact ⟨by linarith [neg_abs_le x, (abs_le.1 hstep).1],
                 by linarith [le_abs_self x, (abs_le.1 hstep).2]⟩
        have hU_b : |U (x + seq n * (φ : ℝ → ℝ) x) - U x| ≤ (|M_U| + 1) * M₀ * seq n := by
          have hmvt := hbox_conv.norm_image_sub_le_of_norm_hasDerivWithin_le (C := |M_U| + 1)
            (fun z _ ↦ ((hU_diff.differentiable (by decide) z).hasDerivAt).hasDerivWithinAt)
            (fun z hz ↦ (hM_U z hz).trans (by linarith [le_abs_self M_U])) hx_box hy_box
          simp only [Real.norm_eq_abs, add_sub_cancel_left, abs_mul,
            abs_of_pos (hseq_pos n)] at hmvt
          have hstep : seq n * |(φ : ℝ → ℝ) x| ≤ seq n * M₀ :=
            mul_le_mul_of_nonneg_left (hφ_le x) (hseq_pos n).le
          refine hmvt.trans ?_
          nlinarith [show (0 : ℝ) ≤ |M_U| + 1 by positivity]
        have hnum : |Real.log (1 + seq n * deriv (φ : ℝ → ℝ) x) -
            (U (x + seq n * (φ : ℝ → ℝ) x) - U x)| ≤
            (2 * M₁ + (|M_U| + 1) * M₀) * seq n := by
          linarith [abs_sub (Real.log (1 + seq n * deriv (φ : ℝ → ℝ) x))
            (U (x + seq n * (φ : ℝ → ℝ) x) - U x)]
        dsimp [fn, bound]
        rw [abs_div, abs_of_pos (hseq_pos n), abs_mul, abs_of_nonneg (hp0 x),
          div_le_iff₀ (hseq_pos n)]
        nlinarith [hp0 x]
      · have hφ0 : (φ : ℝ → ℝ) x = 0 := image_eq_zero_of_notMem_tsupport hxK
        have hd0 : deriv (φ : ℝ → ℝ) x = 0 :=
          Function.notMem_support.1 fun h ↦ hxK (support_deriv_subset h)
        simp only [fn, bound, hφ0, hd0, mul_zero, add_zero, Real.log_one, sub_self, zero_mul,
          zero_div, abs_zero]
        exact mul_nonneg (by positivity) (hp0 x)
    have hfn_lim : ∀ᵐ x ∂volume, Tendsto (fun n ↦ fn n x) atTop
        (𝓝 ((deriv (φ : ℝ → ℝ) x - deriv U x * (φ : ℝ → ℝ) x) * p x)) := by
      refine Eventually.of_forall fun x ↦ ?_
      have hd1 : HasDerivAt (fun s : ℝ ↦ Real.log (1 + s * deriv (φ : ℝ → ℝ) x))
          (deriv (φ : ℝ → ℝ) x) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (deriv (φ : ℝ → ℝ) x)).const_add 1
          |>.log (by norm_num)
      have hd2 : HasDerivAt (fun s : ℝ ↦ U (x + s * (φ : ℝ → ℝ) x))
          (deriv U x * (φ : ℝ → ℝ) x) 0 := by
        have hcomp :=
          (hU_diff.differentiable (by decide) (x + (0 : ℝ) * (φ : ℝ → ℝ) x)).hasDerivAt.comp
            (0 : ℝ) (((hasDerivAt_id (0 : ℝ)).mul_const ((φ : ℝ → ℝ) x)).const_add x)
        simpa [Function.comp_def, mul_comm] using hcomp
      have hlim1 : Tendsto (fun n ↦ Real.log (1 + seq n * deriv (φ : ℝ → ℝ) x) / seq n) atTop
          (𝓝 (deriv (φ : ℝ → ℝ) x)) := by
        simpa [Function.comp_def, div_eq_inv_mul] using (hd1.tendsto_slope_zero).comp
          (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hseq_tendsto
            (Eventually.of_forall fun n ↦ (hseq_pos n).ne'))
      have hlim2 : Tendsto (fun n ↦ (U (x + seq n * (φ : ℝ → ℝ) x) - U x) / seq n) atTop
          (𝓝 (deriv U x * (φ : ℝ → ℝ) x)) := by
        simpa [Function.comp_def, div_eq_inv_mul] using (hd2.tendsto_slope_zero).comp
          (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hseq_tendsto
            (Eventually.of_forall fun n ↦ (hseq_pos n).ne'))
      have hlim3 := (hlim1.sub hlim2).mul_const (p x)
      refine hlim3.congr fun n ↦ ?_
      dsimp [fn]
      ring
    have hint_tendsto := tendsto_integral_filter_of_dominated_convergence bound
      (Eventually.of_forall hfn_meas) (Eventually.of_forall hfn_bound) hbound_int hfn_lim
    refine le_of_tendsto' hint_tendsto fun n ↦ ?_
    dsimp [fn]
    rw [integral_div, div_le_iff₀ (hseq_pos n)]
    calc ∫ x : ℝ, (Real.log (1 + seq n * deriv (φ : ℝ → ℝ) x) -
          (U (x + seq n * (φ : ℝ → ℝ) x) - U x)) * p x
        ≤ C * seq n * Nφ := hdiff_bound (seq n) (hseq_pos n) (hseq_lt n)
      _ = C * Nφ * seq n := by ring
  -- Apply `hone_side` to both `φ` and `-φ` to get absolute-value control.
  have habs_bound : ∀ φ : 𝓓((⊤ : Opens ℝ), ℝ),
      |∫ x : ℝ, (deriv (φ : ℝ → ℝ) x - deriv U x * (φ : ℝ → ℝ) x) * p x| ≤
        C * (eLpNorm (φ : ℝ → ℝ) 2 μ).toReal := by
    intro φ
    rw [abs_le]
    refine ⟨?_, hone_side φ⟩
    have hneg := hone_side (-φ)
    have hnorm_neg : eLpNorm ((-φ : 𝓓((⊤ : Opens ℝ), ℝ)) : ℝ → ℝ) 2 μ =
        eLpNorm (φ : ℝ → ℝ) 2 μ := by
      have heq : ((-φ : 𝓓((⊤ : Opens ℝ), ℝ)) : ℝ → ℝ) = -(φ : ℝ → ℝ) := rfl
      rw [heq, eLpNorm_neg]
    have hderiv_neg : deriv ((-φ : 𝓓((⊤ : Opens ℝ), ℝ)) : ℝ → ℝ) = -deriv (φ : ℝ → ℝ) := by
      ext x
      have heq : ((-φ : 𝓓((⊤ : Opens ℝ), ℝ)) : ℝ → ℝ) = -(φ : ℝ → ℝ) := rfl
      rw [heq, Pi.neg_apply, deriv.neg]
    rw [hnorm_neg] at hneg
    have hint_neg : ∫ x : ℝ, (deriv ((-φ : 𝓓((⊤ : Opens ℝ), ℝ)) : ℝ → ℝ) x -
        deriv U x * ((-φ : 𝓓((⊤ : Opens ℝ), ℝ)) : ℝ → ℝ) x) * p x =
        -(∫ x : ℝ, (deriv (φ : ℝ → ℝ) x - deriv U x * (φ : ℝ → ℝ) x) * p x) := by
      rw [← integral_neg]
      refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      dsimp only
      rw [hderiv_neg]
      simp only [Pi.neg_apply, FunLike.coe_neg]
      ring
    linarith
  -- Extend via Hahn–Banach and Riesz representation on `Lp ℝ 2 μ`.
  set H := Lp ℝ 2 μ
  let ι : 𝓓((⊤ : Opens ℝ), ℝ) →ₗ[ℝ] H :=
    { toFun := fun φ ↦ (hφ_memLp φ).toLp (φ : ℝ → ℝ)
      map_add' := fun φ ψ ↦ by
        ext1
        filter_upwards [(hφ_memLp (φ + ψ)).coeFn_toLp, (hφ_memLp φ).coeFn_toLp,
          (hφ_memLp ψ).coeFn_toLp, Lp.coeFn_add ((hφ_memLp φ).toLp _) ((hφ_memLp ψ).toLp _)]
          with x h1 h2 h3 h4
        rw [h1, h4, FunLike.coe_add, Pi.add_apply, Pi.add_apply, h2, h3]
      map_smul' := fun c φ ↦ by
        ext1
        filter_upwards [(hφ_memLp (c • φ)).coeFn_toLp, (hφ_memLp φ).coeFn_toLp,
          Lp.coeFn_smul c ((hφ_memLp φ).toLp _)] with x h1 h2 h3
        rw [RingHom.id_apply, h1, h3, FunLike.coe_smul, Pi.smul_apply, Pi.smul_apply,
          smul_eq_mul, smul_eq_mul, h2] }
  have hL_int : ∀ φ : 𝓓((⊤ : Opens ℝ), ℝ),
      Integrable (fun x ↦ (deriv (φ : ℝ → ℝ) x - deriv U x * (φ : ℝ → ℝ) x) * p x) volume := by
    intro φ
    have hφ_c1 : ContDiff ℝ 1 (φ : ℝ → ℝ) := φ.contDiff.of_le (by simp)
    have hd_cont : Continuous (deriv (φ : ℝ → ℝ)) := hφ_c1.continuous_deriv le_rfl
    have hdU_cont : Continuous (deriv U) := (hU_diff.of_le (by simp)).continuous_deriv le_rfl
    have hq_cont : Continuous (fun x ↦ deriv (φ : ℝ → ℝ) x - deriv U x * (φ : ℝ → ℝ) x) :=
      hd_cont.sub (hdU_cont.mul φ.continuous)
    have hq_supp : HasCompactSupport (fun x ↦ deriv (φ : ℝ → ℝ) x - deriv U x * (φ : ℝ → ℝ) x) :=
      HasCompactSupport.of_support_subset_isCompact φ.hasCompactSupport fun x hx ↦
        not_not.1 fun hxK ↦ hx <| by
          have h0 : (φ : ℝ → ℝ) x = 0 := image_eq_zero_of_notMem_tsupport hxK
          have hd0 : deriv (φ : ℝ → ℝ) x = 0 :=
            Function.notMem_support.1 fun h ↦ hxK (support_deriv_subset h)
          simp [h0, hd0]
    obtain ⟨B, hB⟩ := hq_supp.exists_bound_of_continuous hq_cont
    refine (hp_int.const_mul B).mono' (hq_cont.measurable.mul hpm).aestronglyMeasurable
      (Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hp0 x)]
    exact mul_le_mul_of_nonneg_right (hB x) (hp0 x)
  let L : 𝓓((⊤ : Opens ℝ), ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun φ ↦ ∫ x : ℝ, (deriv (φ : ℝ → ℝ) x - deriv U x * (φ : ℝ → ℝ) x) * p x
      map_add' := fun φ ψ ↦ by
        rw [← integral_add (hL_int φ) (hL_int ψ)]
        refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
        dsimp only
        have hd : deriv ((φ + ψ : 𝓓((⊤ : Opens ℝ), ℝ)) : ℝ → ℝ) x =
            deriv (φ : ℝ → ℝ) x + deriv (ψ : ℝ → ℝ) x := by
          have heq : ((φ + ψ : 𝓓((⊤ : Opens ℝ), ℝ)) : ℝ → ℝ) = (φ : ℝ → ℝ) + (ψ : ℝ → ℝ) := rfl
          rw [heq, deriv_add ((φ.contDiff.of_le (by simp)).differentiable one_ne_zero x)
            ((ψ.contDiff.of_le (by simp)).differentiable one_ne_zero x)]
        rw [hd]
        simp only [FunLike.coe_add, Pi.add_apply]
        ring
      map_smul' := fun c φ ↦ by
        rw [RingHom.id_apply, smul_eq_mul, ← integral_const_mul]
        refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
        dsimp only
        have hd : deriv ((c • φ : 𝓓((⊤ : Opens ℝ), ℝ)) : ℝ → ℝ) x =
            c * deriv (φ : ℝ → ℝ) x := by
          have heq : ((c • φ : 𝓓((⊤ : Opens ℝ), ℝ)) : ℝ → ℝ) =
              fun y ↦ c * (φ : ℝ → ℝ) y := rfl
          rw [heq, deriv_const_mul c ((φ.contDiff.of_le (by simp)).differentiable one_ne_zero x)]
        rw [hd]
        simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
        ring }
  have hker : LinearMap.ker ι ≤ LinearMap.ker L := by
    intro φ hφ
    rw [LinearMap.mem_ker] at hφ ⊢
    have hnorm0 : (eLpNorm (φ : ℝ → ℝ) 2 μ).toReal = 0 := by
      have hn : ‖ι φ‖ = 0 := by simp [hφ]
      rw [Lp.norm_def, ENNReal.toReal_eq_zero_iff] at hn
      rcases hn with h0 | htop
      · have h0' : eLpNorm ((hφ_memLp φ).toLp (φ : ℝ → ℝ)) 2 μ = 0 := h0
        rw [eLpNorm_congr_ae (hφ_memLp φ).coeFn_toLp] at h0'
        simp [h0']
      · exact absurd htop (Lp.eLpNorm_ne_top (ι φ))
    have hb := habs_bound φ
    rw [hnorm0, mul_zero] at hb
    exact abs_nonpos_iff.1 hb
  have hL_well : ∀ {φ₁ φ₂ : 𝓓((⊤ : Opens ℝ), ℝ)}, ι φ₁ = ι φ₂ → L φ₁ = L φ₂ := by
    intro φ₁ φ₂ h12
    have hsub : φ₁ - φ₂ ∈ LinearMap.ker ι := by
      rw [LinearMap.mem_ker, map_sub, h12, sub_self]
    have hsubL : φ₁ - φ₂ ∈ LinearMap.ker L := hker hsub
    rw [LinearMap.mem_ker, map_sub, sub_eq_zero] at hsubL
    exact hsubL
  let Λ₀ : LinearMap.range ι →ₗ[ℝ] ℝ :=
    { toFun := fun y ↦ L y.2.choose
      map_add' := fun y₁ y₂ ↦ by
        refine (hL_well ?_).trans (map_add L y₁.2.choose y₂.2.choose)
        rw [map_add, (y₁ + y₂).2.choose_spec, y₁.2.choose_spec, y₂.2.choose_spec, Submodule.coe_add]
      map_smul' := fun c y ↦ by
        rw [RingHom.id_apply]
        refine (hL_well ?_).trans (map_smul L c y.2.choose)
        rw [map_smul, (c • y).2.choose_spec, y.2.choose_spec, Submodule.coe_smul_of_tower] }
  have hΛ₀_app : ∀ (φ : 𝓓((⊤ : Opens ℝ), ℝ)) (hmem : ι φ ∈ LinearMap.range ι),
      Λ₀ ⟨ι φ, hmem⟩ = L φ := by
    intro φ hmem
    exact hL_well (⟨ι φ, hmem⟩ : LinearMap.range ι).2.choose_spec
  let Λ₀' : LinearMap.range ι →L[ℝ] ℝ :=
    Λ₀.mkContinuous C fun ⟨y, φ, hφy⟩ ↦ by
      subst hφy
      rw [hΛ₀_app φ ⟨φ, rfl⟩, Real.norm_eq_abs]
      refine (habs_bound φ).trans ?_
      have hn : ‖(⟨ι φ, ⟨φ, rfl⟩⟩ : LinearMap.range ι)‖ = (eLpNorm (φ : ℝ → ℝ) 2 μ).toReal :=
        Lp.norm_toLp (φ : ℝ → ℝ) (hφ_memLp φ)
      rw [hn]
  obtain ⟨Λ, hΛ_ext, _⟩ := exists_extension_norm_eq (LinearMap.range ι) Λ₀'
  set w : H := (InnerProductSpace.toDual ℝ H).symm Λ
  refine ⟨fun x ↦ -((deriv U x + w x) * p x), ?_⟩
  rw [TauCeti.hasWeakLineDerivOn_iff_testFunction]
  refine ⟨inferInstance,
    hp_int.locallyIntegrable.locallyIntegrableOn (s := ((⊤ : Opens ℝ) : Set ℝ)), ?_, ?_⟩
  · -- Local integrability of `g(x) = -((deriv U x + w x) * p x)`:
    have hdU_cont : Continuous (deriv U) := (hU_diff.of_le (by simp)).continuous_deriv le_rfl
    have h1 : LocallyIntegrable (fun x ↦ deriv U x * p x) volume :=
      hp_int.locallyIntegrable.continuous_mul hdU_cont
    have hw_int_μ : Integrable (w : ℝ → ℝ) μ := (Lp.memLp w).integrable one_le_two
    have h2 : Integrable (fun x ↦ w x * p x) volume := by
      have hw_int_dens :
          Integrable (fun x ↦ (ENNReal.ofReal (p x)).toReal • (w : ℝ → ℝ) x) volume := by
        rw [← integrable_withDensity_iff_integrable_smul' hpm.ennreal_ofReal
          (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
        rwa [← hρ_dens]
      refine hw_int_dens.congr (Eventually.of_forall fun x ↦ ?_)
      simp [ENNReal.toReal_ofReal (hp0 x), smul_eq_mul, mul_comm]
    have hsum_loc : LocallyIntegrable (fun x ↦ -((deriv U x + w x) * p x)) volume :=
      ((h1.add h2.locallyIntegrable).neg).congr
        (Eventually.of_forall fun x ↦ by simp [add_mul])
    exact hsum_loc.locallyIntegrableOn (s := ((⊤ : Opens ℝ) : Set ℝ))
  · intro φ
    have hmem : ι φ ∈ LinearMap.range ι := ⟨φ, rfl⟩
    have hRiesz : L φ = inner ℝ w (ι φ) := by
      have h0 : Λ₀ ⟨ι φ, hmem⟩ = Λ₀' ⟨ι φ, hmem⟩ := rfl
      rw [← hΛ₀_app φ hmem, h0, ← hΛ_ext ⟨ι φ, hmem⟩, InnerProductSpace.toDual_symm_apply]
    have hinner_eq : inner ℝ w (ι φ) = ∫ x : ℝ, (w x * (φ : ℝ → ℝ) x) * p x := by
      rw [L2.inner_def]
      have hae : (fun x ↦ inner ℝ (w x) ((ι φ : ℝ → ℝ) x)) =ᵐ[μ]
          fun x ↦ (w : ℝ → ℝ) x * (φ : ℝ → ℝ) x := by
        filter_upwards [(hφ_memLp φ).coeFn_toLp] with x hx
        simp [ι, hx, RCLike.inner_apply, mul_comm]
      rw [integral_congr_ae hae]
      calc ∫ a : ℝ, (w : ℝ → ℝ) a * (φ : ℝ → ℝ) a ∂μ
          = ∫ a : ℝ, (w : ℝ → ℝ) a * (φ : ℝ → ℝ) a ∂
              (volume.withDensity (fun x ↦ ENNReal.ofReal (p x))) := by congr 1
        _ = ∫ x : ℝ, (ENNReal.ofReal (p x)).toReal • ((w : ℝ → ℝ) x * (φ : ℝ → ℝ) x) :=
              integral_withDensity_eq_integral_toReal_smul hpm.ennreal_ofReal
                (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)
                (fun x ↦ (w : ℝ → ℝ) x * (φ : ℝ → ℝ) x)
        _ = ∫ x : ℝ, (w x * (φ : ℝ → ℝ) x) * p x := by
              refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
              simp [ENNReal.toReal_ofReal (hp0 x), smul_eq_mul, mul_comm]
    have heq_int : ∫ x : ℝ, (deriv (φ : ℝ → ℝ) x - deriv U x * (φ : ℝ → ℝ) x) * p x =
        ∫ x : ℝ, (w x * (φ : ℝ → ℝ) x) * p x := hRiesz.trans hinner_eq
    have hd_int : Integrable (fun x ↦ deriv (φ : ℝ → ℝ) x * p x) volume := by
      have hd_cont : Continuous (deriv (φ : ℝ → ℝ)) :=
        (φ.contDiff.of_le (by simp)).continuous_deriv le_rfl
      have hd_supp : HasCompactSupport (deriv (φ : ℝ → ℝ)) :=
        HasCompactSupport.of_support_subset_isCompact φ.hasCompactSupport support_deriv_subset
      obtain ⟨B, hB⟩ := hd_supp.exists_bound_of_continuous hd_cont
      refine (hp_int.const_mul B).mono' (hd_cont.measurable.mul hpm).aestronglyMeasurable
        (Eventually.of_forall fun x ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hp0 x)]
      exact mul_le_mul_of_nonneg_right (hB x) (hp0 x)
    have hU_int_part : Integrable (fun x ↦ (deriv U x * (φ : ℝ → ℝ) x) * p x) volume :=
      (hd_int.sub (hL_int φ)).congr
        (Eventually.of_forall fun x ↦ by dsimp only [Pi.sub_apply]; ring)
    have hsplit : ∫ x : ℝ, (deriv (φ : ℝ → ℝ) x - deriv U x * (φ : ℝ → ℝ) x) * p x =
        (∫ x : ℝ, deriv (φ : ℝ → ℝ) x * p x) -
          ∫ x : ℝ, (deriv U x * (φ : ℝ → ℝ) x) * p x := by
      rw [← integral_sub hd_int hU_int_part]
      refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      ring
    rw [hsplit] at heq_int
    have hline : (fun x ↦ lineDeriv ℝ (φ : ℝ → ℝ) x 1 • p x) =
        fun x ↦ deriv (φ : ℝ → ℝ) x * p x := by
      ext x
      rw [((φ.contDiff.of_le (by simp)).differentiable one_ne_zero x).lineDeriv_eq_fderiv,
        fderiv_eq_smul_deriv]
      simp [smul_eq_mul]
    rw [hline]
    have hw_int_part : Integrable (fun x ↦ (w x * (φ : ℝ → ℝ) x) * p x) volume := by
      have hw_μ : Integrable (fun x ↦ (w : ℝ → ℝ) x * (φ : ℝ → ℝ) x) μ :=
        (Lp.memLp w).integrable_mul (hφ_memLp φ)
      have hw_d : Integrable (fun x ↦ (ENNReal.ofReal (p x)).toReal •
          ((w : ℝ → ℝ) x * (φ : ℝ → ℝ) x)) volume := by
        rw [← integrable_withDensity_iff_integrable_smul' hpm.ennreal_ofReal
          (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
        rwa [← hρ_dens]
      refine hw_d.congr (Eventually.of_forall fun x ↦ ?_)
      simp [ENNReal.toReal_ofReal (hp0 x), smul_eq_mul, mul_comm]
    rw [← integral_neg]
    have hsum := integral_add hU_int_part hw_int_part
    have hcongr : ∫ x : ℝ, ((deriv U x * (φ : ℝ → ℝ) x) * p x + (w x * (φ : ℝ → ℝ) x) * p x) =
        ∫ x : ℝ, -((φ : ℝ → ℝ) x • -((deriv U x + w x) * p x)) := by
      refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      simp only [smul_eq_mul]
      ring
    linarith

/-- Contrapositive of `hasWeakLineDerivOn_of_descendingSlope_klEnergy_lt_top`: if `p` has no
weak derivative on `ℝ` (`p ∉ W^{1,1}_{loc}(ℝ)`), then `ρ` has infinite Wasserstein descending
slope (`ρ ∉ D(|∂F|)`). -/
theorem descendingSlope_klEnergy_eq_top_of_not_hasWeakLineDerivOn
    {U : ℝ → ℝ} (hU_diff : ContDiff ℝ 2 U)
    (hU_int : Integrable (fun x : ℝ ↦ Real.exp (-U x)) volume)
    {ρ : TauCeti.WassersteinSpace 2 ℝ} {p : ℝ → ℝ}
    (hp0 : ∀ x, 0 ≤ p x) (hpm : Measurable p)
    (hρ_dens : (ρ : Measure ℝ) = volume.withDensity (fun x ↦ ENNReal.ofReal (p x)))
    (hfin : klEnergy U ρ ≠ ⊤)
    (hnot_w11 : ¬ ∃ g : ℝ → ℝ, TauCeti.HasWeakLineDerivOn volume ⊤ p g 1) :
    TauCeti.descendingSlope (klEnergy U) ρ = ⊤ := by
  by_contra hne
  exact hnot_w11 (hasWeakLineDerivOn_of_descendingSlope_klEnergy_lt_top hU_diff hU_int hp0 hpm
    hρ_dens hfin (lt_top_iff_ne_top.2 hne))

/-- If `p` has no weak derivative on `ℝ` (`p ∉ W^{1,1}_{loc}(ℝ)`), then the Wasserstein
subdifferential `∂F(ρ)` is empty (`ρ ∉ D(|∂F|)`). -/
theorem wassersteinSubdifferential_klEnergy_eq_empty_of_not_hasWeakLineDerivOn
    {U : ℝ → ℝ} (hU_diff : ContDiff ℝ 2 U)
    (hU_int : Integrable (fun x : ℝ ↦ Real.exp (-U x)) volume)
    {ρ : TauCeti.WassersteinSpace 2 ℝ} {p : ℝ → ℝ}
    (hp0 : ∀ x, 0 ≤ p x) (hpm : Measurable p)
    (hρ_dens : (ρ : Measure ℝ) = volume.withDensity (fun x ↦ ENNReal.ofReal (p x)))
    (hnot_w11 : ¬ ∃ g : ℝ → ℝ, TauCeti.HasWeakLineDerivOn volume ⊤ p g 1) :
    TauCeti.wassersteinSubdifferential (klEnergy U) ρ = ∅ := by
  ext ξ
  simp only [mem_empty_iff_false, iff_false]
  intro hξ
  have hfin : klEnergy U ρ ≠ ⊤ := TauCeti.ne_top_of_mem_wassersteinSubdifferential hξ
  have hslope : TauCeti.descendingSlope (klEnergy U) ρ < ⊤ :=
    lt_of_le_of_lt (TauCeti.descendingSlope_le_of_mem_wassersteinSubdifferential hξ)
      ENNReal.coe_lt_top
  exact hnot_w11 (hasWeakLineDerivOn_of_descendingSlope_klEnergy_lt_top hU_diff hU_int hp0 hpm
    hρ_dens hfin hslope)

end SubdifferentialRegularity

end Papers.arxiv_2406_08209
