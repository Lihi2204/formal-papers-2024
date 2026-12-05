module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Harley Wiltzer, Marc G. Bellemare, David
   Meger, Patrick Shafto, Yash Jhaveri, "Action Gaps and Advantages in Continuous-Time
   Distributional Reinforcement Learning", arXiv:2410.11022 (v1),
   https://arxiv.org/abs/2410.11022. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.HypoellipticDiffusion.WienerSpace
public import PaperLib.Probability.ParabolicSPDE.MartingaleBDG
public import PaperLib.Probability.StochasticCalculus.MultiIto
public import Papers.arxiv_2410_11022.Setting

import PaperLib.Probability.StochasticCalculus.ItoIntegral.Elementary
import PaperLib.Probability.StochasticCalculus.LocalIntegral.Localization
import PaperLib.Probability.StochasticCalculus.LocalIntegral.Stopping
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.MeasureTheory.Measure.NNReal
import TauCeti.Probability.Process.Filtration.AmbientNullAugmentation
import TauCeti.Probability.Process.Predictable.Basic

/-!
# Strong Itô SDE Solutions, Raw-Filtration BDG Bound, and Canonical Wiener-Space Solutions

This module formalizes the foundational strong Itô SDE framework for Section 2.1 and Appendix B.1
of Wiltzer, Bellemare, Meger, Shafto, and Jhaveri, *Action Gaps and Advantages in Continuous-Time
Distributional Reinforcement Learning* (`arXiv:2410.11022v1`), under standard Lean axioms:

1. **Strong Itô SDE solutions**: `itoDiffIntegrand`, `IsStrongItoSDESolution` via
   `multiLocalItoIntegral`, projections, coefficient congruence, coordinate interval-integrability
   and space-time joint measurability utilities, and simultaneous pathwise SDE satisfaction
   (`IsStrongItoSDESolution.ae_forall_ge_sde`).
2. **Multidimensional Burkholder–Davis–Gundy `L^p` inequality on raw filtrations**:
   `lintegral_enorm_indepMultiIto_rpow_le` for all `p > 0` via ambient null augmentation.
3. **Canonical Wiener-space Brownian motion and piecewise-constant strong SDE solutions**:
   `isFilteredIndepPreBrownian_multiWienerCoord`, `piecewiseConstWienerProcess`,
   `isStrongItoSDESolution_piecewiseConstWienerProcess`, `constCoeffWienerProcess`, and
   `isStrongItoSDESolution_constCoeffWienerProcess`.

## Main declarations

* `Papers.«arxiv-2410.11022».itoDiffIntegrand`,
  `Papers.«arxiv-2410.11022».IsStrongItoSDESolution`,
  `Papers.«arxiv-2410.11022».intervalIntegrable_coord_of_euclidean`,
  `Papers.«arxiv-2410.11022».IsStrongItoSDESolution.measurable_uncurry_max`,
  `Papers.«arxiv-2410.11022».IsStrongItoSDESolution.ae_forall_ge_sde`.
* `Papers.«arxiv-2410.11022».lintegral_enorm_indepMultiIto_rpow_le`.
* `Papers.«arxiv-2410.11022».isFilteredIndepPreBrownian_multiWienerCoord`,
  `Papers.«arxiv-2410.11022».piecewiseConstWienerProcess`,
  `Papers.«arxiv-2410.11022».isStrongItoSDESolution_piecewiseConstWienerProcess`,
  `Papers.«arxiv-2410.11022».constCoeffWienerProcess`,
  `Papers.«arxiv-2410.11022».isStrongItoSDESolution_constCoeffWienerProcess`.

## Source correspondence

* `sections/background.tex`: `\label{eq:ito:action}`,
  `\label{eq:ito:policy:averaged}`.
* `sections/appendix/proofs.tex`: `\label{lem:action:gronwall}`,
  `\label{lem:shorttimeGronwall}`, `\label{lem:longtimeGronwall}`, and
  `\label{thm:witnesslargegap}`.

-/

public section

open MeasureTheory ProbabilityTheory Matrix WithLp Filter Set TauCeti TauCeti.Finance
  TauCeti.Probability
open scoped ENNReal NNReal Topology InnerProductSpace

namespace Papers.arxiv_2410_11022

/-! ### 1. Strong Itô SDE Solution Carrier and Simultaneous Pathwise Identity -/

section StrongItoSDESolution

/-- Diffusion integrand `(u, ω) ↦ 1_{(t, ∞)}(u) σ(u, X_u(ω))_{i, j}` on `ℝ≥0 × Ω` for an Itô SDE
starting at time `t`. -/
noncomputable def itoDiffIntegrand {n : ℕ} {Ω : Type*} (t : ℝ)
    (σ : ℝ → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (X : ℝ → Ω → EuclideanSpace ℝ (Fin n)) (i j : Fin n) (u : ℝ≥0) (ω : Ω) : ℝ :=
  if t < (u : ℝ) then σ (u : ℝ) (X (u : ℝ) ω) i j else 0

/-- Function-level unfolding of `itoDiffIntegrand`. -/
theorem itoDiffIntegrand_def {n : ℕ} {Ω : Type*} (t : ℝ)
    (σ : ℝ → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (X : ℝ → Ω → EuclideanSpace ℝ (Fin n)) (i j : Fin n) :
    itoDiffIntegrand t σ X i j =
      fun (u : ℝ≥0) ω ↦ if t < (u : ℝ) then σ (u : ℝ) (X (u : ℝ) ω) i j else 0 := by rfl

/-- Pointwise evaluation of `itoDiffIntegrand`. -/
@[simp, grind =] theorem itoDiffIntegrand_apply {n : ℕ} {Ω : Type*} (t : ℝ)
    (σ : ℝ → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (X : ℝ → Ω → EuclideanSpace ℝ (Fin n)) (i j : Fin n) (u : ℝ≥0) (ω : Ω) :
    itoDiffIntegrand t σ X i j u ω =
      if t < (u : ℝ) then σ (u : ℝ) (X (u : ℝ) ω) i j else 0 := by rfl

/-- Strong solution on `[t, ∞)` to the `n`-dimensional Itô SDE
`dX_s = b(s, X_s) ds + σ(s, X_s) dB_s` with initial condition `X_t = x` `P`-almost surely. -/
def IsStrongItoSDESolution {n : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {B : Fin n → ℝ≥0 → Ω → ℝ}
    (hB : IsFilteredIndepPreBrownian ℱ B P) (t : ℝ) (x : EuclideanSpace ℝ (Fin n))
    (b : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (σ : ℝ → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (X : ℝ → Ω → EuclideanSpace ℝ (Fin n)) : Prop :=
  0 ≤ t ∧
    (∀ u : ℝ≥0, t ≤ (u : ℝ) → Measurable[ℱ u] (X (u : ℝ))) ∧
    (∀ ω, ContinuousOn (fun s : ℝ ↦ X s ω) (Set.Ici t)) ∧
    (X t =ᵐ[P] fun _ ↦ x) ∧
    (∀ s ≥ t, ∀ᵐ ω ∂P, IntervalIntegrable (fun u ↦ b u (X u ω)) volume t s) ∧
    (∀ i j : Fin n, LocallyBrownianIntegrable ℱ P (itoDiffIntegrand t σ X i j)) ∧
    ∀ s ≥ t, ∀ᵐ ω ∂P, ∀ i : Fin n,
      X s ω i = x i + (∫ u in t..s, b u (X u ω) i) +
        multiLocalItoIntegral hB (itoDiffIntegrand t σ X i) s.toNNReal ω

/-- Definitional expansion of `IsStrongItoSDESolution`. -/
theorem isStrongItoSDESolution_def {n : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {B : Fin n → ℝ≥0 → Ω → ℝ}
    (hB : IsFilteredIndepPreBrownian ℱ B P) (t : ℝ) (x : EuclideanSpace ℝ (Fin n))
    (b : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (σ : ℝ → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (X : ℝ → Ω → EuclideanSpace ℝ (Fin n)) :
    IsStrongItoSDESolution hB t x b σ X =
      (0 ≤ t ∧
        (∀ u : ℝ≥0, t ≤ (u : ℝ) → Measurable[ℱ u] (X (u : ℝ))) ∧
        (∀ ω, ContinuousOn (fun s : ℝ ↦ X s ω) (Set.Ici t)) ∧
        (X t =ᵐ[P] fun _ ↦ x) ∧
        (∀ s ≥ t, ∀ᵐ ω ∂P, IntervalIntegrable (fun u ↦ b u (X u ω)) volume t s) ∧
        (∀ i j : Fin n, LocallyBrownianIntegrable ℱ P (itoDiffIntegrand t σ X i j)) ∧
        ∀ s ≥ t, ∀ᵐ ω ∂P, ∀ i : Fin n,
          X s ω i = x i + (∫ u in t..s, b u (X u ω) i) +
            multiLocalItoIntegral hB (itoDiffIntegrand t σ X i) s.toNNReal ω) := by rfl

/-- Logical equivalence unfolding `IsStrongItoSDESolution`. -/
@[simp, grind =] theorem isStrongItoSDESolution_iff {n : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {B : Fin n → ℝ≥0 → Ω → ℝ}
    {hB : IsFilteredIndepPreBrownian ℱ B P} {t : ℝ} {x : EuclideanSpace ℝ (Fin n)}
    {b : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {σ : ℝ → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {X : ℝ → Ω → EuclideanSpace ℝ (Fin n)} :
    IsStrongItoSDESolution hB t x b σ X ↔
      0 ≤ t ∧
        (∀ u : ℝ≥0, t ≤ (u : ℝ) → Measurable[ℱ u] (X (u : ℝ))) ∧
        (∀ ω, ContinuousOn (fun s : ℝ ↦ X s ω) (Set.Ici t)) ∧
        (X t =ᵐ[P] fun _ ↦ x) ∧
        (∀ s ≥ t, ∀ᵐ ω ∂P, IntervalIntegrable (fun u ↦ b u (X u ω)) volume t s) ∧
        (∀ i j : Fin n, LocallyBrownianIntegrable ℱ P (itoDiffIntegrand t σ X i j)) ∧
        ∀ s ≥ t, ∀ᵐ ω ∂P, ∀ i : Fin n,
          X s ω i = x i + (∫ u in t..s, b u (X u ω) i) +
            multiLocalItoIntegral hB (itoDiffIntegrand t σ X i) s.toNNReal ω := Iff.rfl

section Projections

variable {n : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
  {B : Fin n → ℝ≥0 → Ω → ℝ} {hB : IsFilteredIndepPreBrownian ℱ B P} {t : ℝ}
  {x : EuclideanSpace ℝ (Fin n)}
  {b : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
  {σ : ℝ → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
  {X : ℝ → Ω → EuclideanSpace ℝ (Fin n)}

/-- Initial time `t` of `IsStrongItoSDESolution` is nonnegative. -/
theorem IsStrongItoSDESolution.nonneg_init (hX : IsStrongItoSDESolution hB t x b σ X) :
    0 ≤ t := hX.1

/-- Filtration-measurability of `X (u : ℝ)` for `(u : ℝ) ≥ t`. -/
theorem IsStrongItoSDESolution.measurable_eval (hX : IsStrongItoSDESolution hB t x b σ X)
    (u : ℝ≥0) (hu : t ≤ (u : ℝ)) : Measurable[ℱ u] (X (u : ℝ)) := hX.2.1 u hu

/-- Ambient measurability of `X s` for all `s ≥ t`. -/
theorem IsStrongItoSDESolution.measurable_of_ge (hX : IsStrongItoSDESolution hB t x b σ X)
    {s : ℝ} (hs : t ≤ s) : Measurable (X s) := by
  have hs0 : 0 ≤ s := hX.nonneg_init.trans hs
  have hu : t ≤ (s.toNNReal : ℝ) := by simpa [Real.coe_toNNReal s hs0] using hs
  have hm := (hX.measurable_eval s.toNNReal hu).mono (ℱ.le s.toNNReal) le_rfl
  simpa [Real.coe_toNNReal s hs0] using hm

/-- Sample-path continuity of `X` on `[t, ∞)`. -/
theorem IsStrongItoSDESolution.continuousOn (hX : IsStrongItoSDESolution hB t x b σ X)
    (ω : Ω) : ContinuousOn (fun s : ℝ ↦ X s ω) (Set.Ici t) := hX.2.2.1 ω

/-- Almost-sure initial condition `X t =ᵐ[P] fun _ ↦ x`. -/
theorem IsStrongItoSDESolution.init_ae_eq (hX : IsStrongItoSDESolution hB t x b σ X) :
    X t =ᵐ[P] fun _ ↦ x := hX.2.2.2.1

/-- Pathwise Bochner interval integrability of the drift on `[t, s]`. -/
theorem IsStrongItoSDESolution.ae_intervalIntegrable (hX : IsStrongItoSDESolution hB t x b σ X)
    {s : ℝ} (hs : t ≤ s) :
    ∀ᵐ ω ∂P, IntervalIntegrable (fun u ↦ b u (X u ω)) volume t s := hX.2.2.2.2.1 s hs

/-- Local Brownian integrability of each coordinate diffusion entry. -/
theorem IsStrongItoSDESolution.locallyBrownianIntegrable
    (hX : IsStrongItoSDESolution hB t x b σ X) (i j : Fin n) :
    LocallyBrownianIntegrable ℱ P (itoDiffIntegrand t σ X i j) := hX.2.2.2.2.2.1 i j

/-- Fixed-time integral SDE identity for `s ≥ t`. -/
theorem IsStrongItoSDESolution.ae_sde_at (hX : IsStrongItoSDESolution hB t x b σ X)
    {s : ℝ} (hs : t ≤ s) :
    ∀ᵐ ω ∂P, ∀ i : Fin n,
      X s ω i = x i + (∫ u in t..s, b u (X u ω) i) +
        multiLocalItoIntegral hB (itoDiffIntegrand t σ X i) s.toNNReal ω :=
  hX.2.2.2.2.2.2 s hs

/-- Congruence of `IsStrongItoSDESolution` under drift and diffusion coefficients that agree on
`(t, ∞)`. -/
theorem IsStrongItoSDESolution.congr_coeff (hX : IsStrongItoSDESolution hB t x b σ X)
    {b' : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {σ' : ℝ → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    (hb' : ∀ u > t, ∀ y, b' u y = b u y) (hσ' : ∀ u > t, ∀ y, σ' u y = σ u y) :
    IsStrongItoSDESolution hB t x b' σ' X := by
  have hito : itoDiffIntegrand t σ' X = itoDiffIntegrand t σ X := by
    ext i j u ω
    simp only [itoDiffIntegrand_apply]
    split_ifs with htu
    · rw [hσ' (u : ℝ) htu]
    · rfl
  refine ⟨hX.nonneg_init, hX.2.1, hX.2.2.1, hX.init_ae_eq, fun s hs ↦ ?_,
    fun i j ↦ hito ▸ hX.locallyBrownianIntegrable i j, fun s hs ↦ ?_⟩
  · filter_upwards [hX.ae_intervalIntegrable hs] with ω hω
    refine hω.congr ?_
    rw [uIoc_of_le hs]
    exact fun u hu ↦ (hb' u hu.1 (X u ω)).symm
  · filter_upwards [hX.ae_sde_at hs] with ω hω i
    rw [hito, hω i]
    congr 2
    exact intervalIntegral.integral_congr_ae
      (by rw [uIoc_of_le hs]; exact Filter.Eventually.of_forall fun u hu ↦ by rw [hb' u hu.1])

private lemma eq_on_Ici_of_continuousOn_of_rat {t : ℝ} {f g : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Ici t)) (hg : ContinuousOn g (Set.Ici t))
    (ht : f t = g t) (hq : ∀ q : ℚ, t < (q : ℝ) → f q = g q) :
    ∀ s ≥ t, f s = g s := by
  intro s hs
  rcases hs.eq_or_lt with rfl | hts
  · exact ht
  · have hseq : ∀ k : ℕ, ∃ q : ℚ, max t (s - 1 / ((k : ℝ) + 1)) < (q : ℝ) ∧ (q : ℝ) < s :=
      fun k ↦ exists_rat_btwn (max_lt hts (sub_lt_self s (by positivity)))
    choose q hq_bounds using hseq
    have hq_mem : ∀ k, (q k : ℝ) ∈ Set.Ici t :=
      fun k ↦ le_of_lt ((le_max_left _ _).trans_lt (hq_bounds k).1)
    have hq_tendsto : Tendsto (fun k ↦ (q k : ℝ)) atTop (𝓝 s) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le ?_ tendsto_const_nhds
        (fun k ↦ le_of_lt ((le_max_right _ _).trans_lt (hq_bounds k).1))
        (fun k ↦ le_of_lt (hq_bounds k).2)
      simpa using tendsto_const_nhds.sub (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    have hq_nhds : Tendsto (fun k ↦ (q k : ℝ)) atTop (𝓝[Set.Ici t] s) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hq_tendsto
        (Filter.Eventually.of_forall hq_mem)
    have hfeq : f ∘ (fun k ↦ (q k : ℝ)) = g ∘ (fun k ↦ (q k : ℝ)) :=
      funext fun k ↦ hq (q k) ((le_max_left _ _).trans_lt (hq_bounds k).1)
    have h1 := (hf s hs).tendsto.comp hq_nhds
    have h2 := (hg s hs).tendsto.comp hq_nhds
    rw [← hfeq] at h2
    exact tendsto_nhds_unique h1 h2

/-- Projection of an interval-integrable `EuclideanSpace ℝ (Fin n)`-valued function onto a
coordinate `i : Fin n` is interval-integrable. -/
theorem intervalIntegrable_coord_of_euclidean {a b : ℝ}
    {v : ℝ → EuclideanSpace ℝ (Fin n)} (hv : IntervalIntegrable v volume a b) (i : Fin n) :
    IntervalIntegrable (fun u ↦ v u i) volume a b :=
  let L : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ := EuclideanSpace.proj i
  ⟨L.integrable_comp hv.1, L.integrable_comp hv.2⟩

private lemma measurable_uncurry_of_adapted_continuous {Ω E : Type*} {mΩ : MeasurableSpace Ω}
    [TopologicalSpace E] [TopologicalSpace.PseudoMetrizableSpace E]
    [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
    {ℱ : Filtration ℝ≥0 mΩ} {Y : ℝ≥0 → Ω → E}
    (hY : Adapted ℱ Y) (hc : ∀ ω, Continuous (fun u ↦ Y u ω)) :
    Measurable (Function.uncurry Y) :=
  ((hY.stronglyAdapted.isStronglyPredictable_of_continuous hc).measurable.mono
    ℱ.predictable_le_prod le_rfl)

/-- Joint space-time measurability of `p ↦ X (max t p.1) p.2` for any strong Itô SDE
solution `X` starting at time `t`. -/
theorem IsStrongItoSDESolution.measurable_uncurry_max
    (hX : IsStrongItoSDESolution hB t x b σ X) :
    Measurable (fun p : ℝ × Ω ↦ X (max t p.1) p.2) := by
  let 𝒢 : Filtration ℝ≥0 mΩ := ⟨fun _ ↦ mΩ, fun _ _ _ ↦ le_rfl, fun _ ↦ le_rfl⟩
  let V : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n) := fun v ω ↦ X (t + (v : ℝ)) ω
  have hV : Measurable (Function.uncurry V) :=
    measurable_uncurry_of_adapted_continuous (ℱ := 𝒢)
      (fun v ↦ hX.measurable_of_ge (le_add_of_nonneg_right (NNReal.coe_nonneg v)))
      (fun ω ↦ (hX.continuousOn ω).comp_continuous
        (continuous_const.add NNReal.continuous_coe)
        fun v ↦ le_add_of_nonneg_right (NNReal.coe_nonneg v))
  have heq : (fun p : ℝ × Ω ↦ X (max t p.1) p.2) =
      fun p : ℝ × Ω ↦ V (p.1 - t).toNNReal p.2 := by
    ext ⟨r, ω⟩; dsimp only [V]
    rw [Real.coe_toNNReal', add_max, add_sub_cancel, add_zero, max_comm]
  rw [heq]
  exact hV.comp (((measurable_fst.sub_const t).real_toNNReal).prodMk measurable_snd)

private lemma continuousOn_Ici_integral_of_forall_nat {t : ℝ} {f : ℝ → ℝ}
    (hf : ∀ N : ℕ, IntervalIntegrable f volume t (t + (N : ℝ))) :
    ContinuousOn (fun s ↦ ∫ u in t..s, f u) (Set.Ici t) := by
  intro s hs
  obtain ⟨N, hN⟩ := exists_nat_gt (s - t)
  have hsN : s < t + (N : ℝ) := by linarith
  have htN : t ≤ t + (N : ℝ) := by linarith
  have hintN : IntegrableOn f (Set.uIcc t (t + (N : ℝ))) volume := by
    rw [Set.uIcc_of_le htN]
    exact (hf N).1.congr_set_ae Ioc_ae_eq_Icc.symm
  have hcontN : ContinuousOn (fun r ↦ ∫ u in t..r, f u) (Set.Icc t (t + (N : ℝ))) := by
    simpa [Set.uIcc_of_le htN] using intervalIntegral.continuousOn_primitive_interval hintN
  have hnhds : Set.Icc t (t + (N : ℝ)) ∈ 𝓝[Set.Ici t] s := by
    rw [mem_nhdsWithin_iff_exists_mem_nhds_inter]
    exact ⟨Set.Iio (t + (N : ℝ)), Iio_mem_nhds hsN, fun r hr ↦ ⟨hr.2, hr.1.le⟩⟩
  exact (hcontN s ⟨hs, hsN.le⟩).mono_of_mem_nhdsWithin hnhds

/-- Simultaneous pathwise SDE identity: for `P`-almost every `ω`, the integral equation holds at
all times `s ≥ t` and all coordinates `i : Fin n` simultaneously. -/
theorem IsStrongItoSDESolution.ae_forall_ge_sde (hX : IsStrongItoSDESolution hB t x b σ X)
    (hc : ∀ j : Fin n, ∀ᵐ ω ∂P, Continuous (fun u ↦ B j u ω)) :
    ∀ᵐ ω ∂P, ∀ s ≥ t, ∀ i : Fin n,
      X s ω i = x i + (∫ u in t..s, b u (X u ω) i) +
        multiLocalItoIntegral hB (itoDiffIntegrand t σ X i) s.toNNReal ω := by
  have hintN : ∀ᵐ ω ∂P, ∀ N : ℕ,
      IntervalIntegrable (fun u ↦ b u (X u ω)) volume t (t + (N : ℝ)) :=
    ae_all_iff.mpr fun N ↦ hX.ae_intervalIntegrable (by linarith [Nat.cast_nonneg (α := ℝ) N])
  have hcontM : ∀ᵐ ω ∂P, ∀ i : Fin n,
      Continuous (fun u ↦ multiLocalItoIntegral hB (itoDiffIntegrand t σ X i) u ω) :=
    ae_all_iff.mpr fun i ↦
      hB.ae_continuous_multiLocalItoIntegral hc (hX.locallyBrownianIntegrable i)
  have hrat : ∀ᵐ ω ∂P, ∀ q : ℚ, t < (q : ℝ) → ∀ i : Fin n,
      X (q : ℝ) ω i = x i + (∫ u in t..(q : ℝ), b u (X u ω) i) +
        multiLocalItoIntegral hB (itoDiffIntegrand t σ X i) (q : ℝ).toNNReal ω :=
    ae_all_iff.mpr fun q ↦ by
      by_cases hq : t < (q : ℝ)
      · exact (hX.ae_sde_at hq.le).mono fun ω hω _ ↦ hω
      · exact Filter.Eventually.of_forall fun _ hlt ↦ (hq hlt).elim
  filter_upwards [hintN, hcontM, hX.ae_sde_at le_rfl, hrat] with ω hint hM ht0 hq s hs i
  have hLHS : ContinuousOn (fun r ↦ X r ω i) (Set.Ici t) :=
    (EuclideanSpace.proj i).continuous.comp_continuousOn (hX.continuousOn ω)
  have hRHS : ContinuousOn (fun r : ℝ ↦ x i + (∫ u in t..r, b u (X u ω) i) +
      multiLocalItoIntegral hB (itoDiffIntegrand t σ X i) r.toNNReal ω) (Set.Ici t) := by
    refine (continuousOn_const.add ?_).add
      ((hM i).comp continuous_real_toNNReal).continuousOn
    exact continuousOn_Ici_integral_of_forall_nat fun N ↦
      intervalIntegrable_coord_of_euclidean (hint N) i
  exact eq_on_Ici_of_continuousOn_of_rat hLHS hRHS (ht0 i) (fun q hqt ↦ hq q hqt i) s hs

end Projections

end StrongItoSDESolution

/-! ### 2. Burkholder–Davis–Gundy `L^p` Upper Bound on Raw Filtrations (`p > 0`) -/

section RawFiltrationBDG

private lemma martingale_ambientNullAugmentation_of_ae_eq {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {X Y : ℝ≥0 → Ω → ℝ} (hX : Martingale X ℱ P)
    (hY_meas : ∀ u, Measurable (Y u)) (hXY : ∀ u, X u =ᵐ[P] Y u) :
    Martingale Y (ℱ.ambientNullAugmentation P) P := by
  let 𝒢 := ℱ.ambientNullAugmentation P
  have hY_adap : Adapted 𝒢 Y :=
    hX.stronglyAdapted.adapted.ambientNullAugmentation_of_ae_eq hY_meas hXY
  have hY_sa : StronglyAdapted 𝒢 Y := fun u ↦ (hY_adap u).stronglyMeasurable
  have hY_int : ∀ u, Integrable (Y u) P := fun u ↦ (hX.integrable u).congr (hXY u)
  refine ⟨hY_sa, fun s t hst ↦ ?_⟩
  refine (ae_eq_condExp_of_forall_setIntegral_eq (𝒢.le s) (hY_int t)
    (fun A _ _ ↦ (hY_int s).integrableOn) (fun A hA _ ↦ ?_)
    (hY_sa s).aestronglyMeasurable).symm
  obtain ⟨_, B, hB_meas, hAB⟩ :=
    (Filtration.measurableSet_ambientNullAugmentation_iff ℱ P s A).mp hA
  calc
    ∫ ω in A, Y s ω ∂P = ∫ ω in B, Y s ω ∂P := setIntegral_congr_set hAB
    _ = ∫ ω in B, X s ω ∂P := setIntegral_congr_ae (ℱ.le s B hB_meas)
        ((hXY s).symm.mono fun _ h _ ↦ h)
    _ = ∫ ω in B, P[X t | ℱ s] ω ∂P := setIntegral_congr_ae (ℱ.le s B hB_meas)
        ((hX.2 s t hst).symm.mono fun _ h _ ↦ h)
    _ = ∫ ω in B, X t ω ∂P := setIntegral_condExp (ℱ.le s) (hX.integrable t) hB_meas
    _ = ∫ ω in B, Y t ω ∂P := setIntegral_congr_ae (ℱ.le s B hB_meas)
        ((hXY t).mono fun _ h _ ↦ h)
    _ = ∫ ω in A, Y t ω ∂P := setIntegral_congr_set hAB.symm

/-- **Multidimensional Burkholder–Davis–Gundy `L^p` upper bound (`p > 0`) on a raw filtration**:
for any finite family of independent filtered Brownian motions `B` and `BrownianIntegrable`
integrands `H`,
`∫⁻ ω, ‖indepMultiIto hB H T ω‖ₑ ^ p ∂P ≤ bdgConst p * ∫⁻ ω, (multiItoQuadVar H T ω) ^ (p / 2)`. -/
theorem lintegral_enorm_indepMultiIto_rpow_le
    {ι Ω : Type*} [Fintype ι] {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {B : ι → ℝ≥0 → Ω → ℝ}
    (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hc : ∀ j : ι, ∀ᵐ ω ∂P, Continuous (fun u ↦ B j u ω))
    {H : ι → ℝ≥0 → Ω → ℝ} (hH : ∀ j : ι, BrownianIntegrable ℱ P (H j))
    (T : ℝ≥0) {p : ℝ} (hp : 0 < p) :
    ∫⁻ ω, ‖indepMultiIto hB H T ω‖ₑ ^ p ∂P ≤
      ENNReal.ofReal (bdgConst p) *
        ∫⁻ ω, ENNReal.ofReal (multiItoQuadVar H T ω) ^ (p / 2) ∂P := by
  classical
  have : IsProbabilityMeasure P := hB.isProbabilityMeasure
  have hH_loc : ∀ j : ι, LocallyBrownianIntegrable ℱ P (H j) :=
    fun j ↦ (hH j).locallyBrownianIntegrable
  let S_good : Set Ω :=
    {ω | Continuous (fun u ↦ indepMultiIto hB H u ω) ∧ indepMultiIto hB H 0 ω = 0 ∧
      Continuous (fun u ↦ multiItoQuadVar H u ω) ∧ Monotone (fun u ↦ multiItoQuadVar H u ω)}
  have hgood_ae : ∀ᵐ ω ∂P, ω ∈ S_good := by
    filter_upwards [hB.ae_continuous_indepMultiIto hc hH, hB.indepMultiIto_zero_time_ae_eq hc hH,
      ae_continuous_multiItoQuadVar hH_loc, ae_monotone_multiItoQuadVar hH_loc]
      with ω h1 h2 h3 h4
    exact ⟨h1, h2, h3, h4⟩
  let E_bad : Set Ω := toMeasurable P S_goodᶜ
  have hE_meas : MeasurableSet E_bad := measurableSet_toMeasurable P S_goodᶜ
  have hE_null : P E_bad = 0 := by
    rw [measure_toMeasurable]; exact ae_iff.mp hgood_ae
  have hnot_bad : ∀ {ω : Ω}, ω ∉ E_bad → ω ∈ S_good := fun hω ↦
    Classical.not_not.mp fun hnc ↦ hω (subset_toMeasurable P S_goodᶜ hnc)
  let M' : ℝ≥0 → Ω → ℝ := fun u ω ↦ if ω ∈ E_bad then 0 else indepMultiIto hB H u ω
  let A' : ℝ≥0 → Ω → ℝ := fun u ω ↦ if ω ∈ E_bad then 0 else multiItoQuadVar H u ω
  have hM'_ae : ∀ u, indepMultiIto hB H u =ᵐ[P] M' u := fun u ↦ by
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp hE_null] with ω hω
    dsimp only [M']; rw [ite_eq_right_iff.mpr fun h ↦ (hω h).elim]
  have hA'_ae : ∀ u, multiItoQuadVar H u =ᵐ[P] A' u := fun u ↦ by
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp hE_null] with ω hω
    dsimp only [A']; rw [ite_eq_right_iff.mpr fun h ↦ (hω h).elim]
  have hM_mg := hB.martingale_indepMultiIto hc hH
  have hM'_meas : ∀ u, Measurable (M' u) := fun u ↦
    Measurable.ite hE_meas measurable_const
      ((hM_mg.stronglyAdapted.adapted u).mono (ℱ.le u) le_rfl)
  have hA_adap : Adapted ℱ (multiItoQuadVar H) :=
    (isStronglyPredictable_multiItoQuadVar fun j ↦ (hH j).isStronglyPredictable).stronglyAdapted
      |>.adapted
  have hA'_meas : ∀ u, Measurable (A' u) := fun u ↦
    Measurable.ite hE_meas measurable_const ((hA_adap u).mono (ℱ.le u) le_rfl)
  let 𝒢 := ℱ.ambientNullAugmentation P
  have hM'_mg : Martingale M' 𝒢 P :=
    martingale_ambientNullAugmentation_of_ae_eq hM_mg hM'_meas hM'_ae
  have hA'_sa : StronglyAdapted 𝒢 A' := fun u ↦
    (hA_adap.ambientNullAugmentation_of_ae_eq hA'_meas hA'_ae u).stronglyMeasurable
  have hQV'_mg : Martingale (fun u ω ↦ M' u ω ^ 2 - A' u ω) 𝒢 P := by
    refine martingale_ambientNullAugmentation_of_ae_eq
      (hB.martingale_sq_indepMultiIto_sub_quadVar hc hH)
      (fun u ↦ ((hM'_meas u).pow_const 2).sub (hA'_meas u)) fun u ↦ ?_
    filter_upwards [hM'_ae u, hA'_ae u] with ω h1 h2
    rw [h1, h2]
  have hM'_cont : ∀ ω, Continuous (fun u ↦ M' u ω) := fun ω ↦ by
    by_cases h : ω ∈ E_bad
    · simpa only [M', h, ↓reduceIte] using continuous_const
    · simpa only [M', h, ↓reduceIte] using (hnot_bad h).1
  have hM'0 : ∀ ω, M' 0 ω = 0 := fun ω ↦ by
    by_cases h : ω ∈ E_bad
    · simp only [M', h, ↓reduceIte]
    · simpa only [M', h, ↓reduceIte] using (hnot_bad h).2.1
  have hA'_cont : ∀ ω, Continuous (fun u ↦ A' u ω) := fun ω ↦ by
    by_cases h : ω ∈ E_bad
    · simpa only [A', h, ↓reduceIte] using continuous_const
    · simpa only [A', h, ↓reduceIte] using (hnot_bad h).2.2.1
  have hA'_mono : ∀ ω, Monotone (fun u ↦ A' u ω) := fun ω ↦ by
    by_cases h : ω ∈ E_bad
    · simpa only [A', h, ↓reduceIte] using monotone_const
    · simpa only [A', h, ↓reduceIte] using (hnot_bad h).2.2.2
  have hA'0 : ∀ ω, A' 0 ω = 0 := fun ω ↦ by
    by_cases h : ω ∈ E_bad
    · simp only [A', h, ↓reduceIte]
    · simpa only [A', h, ↓reduceIte] using multiItoQuadVar_zero_time H ω
  have hbdg := lintegral_enorm_rpow_le_of_martingale_quadVar hM'_mg hM'_cont hM'0 hA'_sa
    hA'_cont hA'_mono hA'0 hQV'_mg T hp
  have hLHS : ∫⁻ ω, ‖indepMultiIto hB H T ω‖ₑ ^ p ∂P = ∫⁻ ω, ‖M' T ω‖ₑ ^ p ∂P :=
    lintegral_congr_ae ((hM'_ae T).mono fun ω hω ↦ by dsimp only; rw [hω])
  have hRHS : ∫⁻ ω, ENNReal.ofReal (multiItoQuadVar H T ω) ^ (p / 2) ∂P =
      ∫⁻ ω, ENNReal.ofReal (A' T ω) ^ (p / 2) ∂P :=
    lintegral_congr_ae ((hA'_ae T).mono fun ω hω ↦ by dsimp only; rw [hω])
  rw [hLHS, hRHS]
  exact hbdg

end RawFiltrationBDG

/-! ### 3. Canonical Wiener-Space Brownian Motion and Piecewise-Constant SDE Solutions -/

section WienerSpaceSolutions

/-- The canonical coordinate Brownian motion on `MultiWienerSpace κ` is a filtered independent
pre-Brownian family relative to `multiWienerFiltration κ` and `multiWienerMeasure κ`. -/
theorem isFilteredIndepPreBrownian_multiWienerCoord (κ : Type*) [Fintype κ] :
    IsFilteredIndepPreBrownian (multiWienerFiltration κ) multiWienerCoord
      (multiWienerMeasure κ) := by
  refine isFilteredIndepPreBrownian_iff.mpr
    ⟨inferInstance, fun k ↦ (isFilteredPreBrownianReal_multiWienerCoord k).toIsPreBrownianReal,
      adapted_multiWienerCoord, fun s t hst ↦ ⟨iIndepFun_sub_multiWienerCoord, ?_⟩⟩
  refine indep_of_indep_of_le_left (indep_iSup_comap_sub_multiWienerFiltration hst) ?_
  let m0 : MeasurableSpace (MultiWienerSpace κ) :=
    ⨆ k : κ, MeasurableSpace.comap (fun ω ↦ multiWienerCoord k t ω - multiWienerCoord k s ω)
      inferInstance
  have hm : @Measurable (MultiWienerSpace κ) (κ → ℝ) m0 MeasurableSpace.pi
      (fun ω k ↦ multiWienerCoord k t ω - multiWienerCoord k s ω) :=
    @Measurable.of_eval _ _ _ m0 _ _ fun k ↦
      @Measurable.of_comap_le _ _ m0 _ _
        (le_iSup (fun j : κ ↦ MeasurableSpace.comap
          (fun ω ↦ multiWienerCoord j t ω - multiWienerCoord j s ω) inferInstance) k)
  exact measurable_iff_comap_le.mp hm

/-- Explicit strong solution path on `MultiWienerSpace (Fin n)` with initial state `x` at time
`t`, constant coefficients `(b₁, σ₁)` on `[t, t + max h 0)`, and `(b₂, σ₂)` on
`[t + max h 0, ∞)`. -/
noncomputable def piecewiseConstWienerProcess {n : ℕ} (t h : ℝ)
    (x b₁ : EuclideanSpace ℝ (Fin n)) (σ₁ : Matrix (Fin n) (Fin n) ℝ)
    (b₂ : EuclideanSpace ℝ (Fin n)) (σ₂ : Matrix (Fin n) (Fin n) ℝ)
    (s : ℝ) (ω : MultiWienerSpace (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  let s₁ : ℝ := min (max s t) (t + max h 0)
  let s₂ : ℝ := max s (t + max h 0)
  x + (s₁ - t) • b₁ + (s₂ - (t + max h 0)) • b₂ +
    (EuclideanSpace.equiv (Fin n) ℝ).symm fun i ↦
      (∑ j : Fin n, σ₁ i j *
        (multiWienerCoord j s₁.toNNReal ω - multiWienerCoord j t.toNNReal ω)) +
      (∑ j : Fin n, σ₂ i j *
        (multiWienerCoord j s₂.toNNReal ω - multiWienerCoord j (t + max h 0).toNNReal ω))

/-- Definitional expansion of `piecewiseConstWienerProcess`. -/
theorem piecewiseConstWienerProcess_def {n : ℕ} (t h : ℝ)
    (x b₁ : EuclideanSpace ℝ (Fin n)) (σ₁ : Matrix (Fin n) (Fin n) ℝ)
    (b₂ : EuclideanSpace ℝ (Fin n)) (σ₂ : Matrix (Fin n) (Fin n) ℝ) :
    piecewiseConstWienerProcess t h x b₁ σ₁ b₂ σ₂ =
      fun s ω ↦
        let s₁ : ℝ := min (max s t) (t + max h 0)
        let s₂ : ℝ := max s (t + max h 0)
        x + (s₁ - t) • b₁ + (s₂ - (t + max h 0)) • b₂ +
          (EuclideanSpace.equiv (Fin n) ℝ).symm fun i ↦
            (∑ j : Fin n, σ₁ i j *
              (multiWienerCoord j s₁.toNNReal ω - multiWienerCoord j t.toNNReal ω)) +
            (∑ j : Fin n, σ₂ i j *
              (multiWienerCoord j s₂.toNNReal ω -
                multiWienerCoord j (t + max h 0).toNNReal ω)) := by
  ext s ω i; simp [piecewiseConstWienerProcess]

/-- Pointwise evaluation of `piecewiseConstWienerProcess`. -/
@[simp, grind =] theorem piecewiseConstWienerProcess_apply {n : ℕ} (t h : ℝ)
    (x b₁ : EuclideanSpace ℝ (Fin n)) (σ₁ : Matrix (Fin n) (Fin n) ℝ)
    (b₂ : EuclideanSpace ℝ (Fin n)) (σ₂ : Matrix (Fin n) (Fin n) ℝ)
    (s : ℝ) (ω : MultiWienerSpace (Fin n)) :
    piecewiseConstWienerProcess t h x b₁ σ₁ b₂ σ₂ s ω =
      x + (min (max s t) (t + max h 0) - t) • b₁ +
        (max s (t + max h 0) - (t + max h 0)) • b₂ +
        (EuclideanSpace.equiv (Fin n) ℝ).symm fun i ↦
          (∑ j : Fin n, σ₁ i j *
            (multiWienerCoord j (min (max s t) (t + max h 0)).toNNReal ω -
              multiWienerCoord j t.toNNReal ω)) +
          (∑ j : Fin n, σ₂ i j *
            (multiWienerCoord j (max s (t + max h 0)).toNNReal ω -
              multiWienerCoord j (t + max h 0).toNNReal ω)) := by
  rw [piecewiseConstWienerProcess_def]

/-- Evaluation of `piecewiseConstWienerProcess` for `s ≤ t` equals the initial state `x`. -/
theorem piecewiseConstWienerProcess_of_le {n : ℕ} {t h : ℝ}
    (x b₁ : EuclideanSpace ℝ (Fin n)) (σ₁ : Matrix (Fin n) (Fin n) ℝ)
    (b₂ : EuclideanSpace ℝ (Fin n)) (σ₂ : Matrix (Fin n) (Fin n) ℝ)
    {s : ℝ} (hst : s ≤ t) (ω : MultiWienerSpace (Fin n)) :
    piecewiseConstWienerProcess t h x b₁ σ₁ b₂ σ₂ s ω = x := by
  have ht : t ≤ t + max h 0 := le_add_of_nonneg_right (le_max_right h 0)
  have hs : s ≤ t + max h 0 := hst.trans ht
  rw [piecewiseConstWienerProcess_apply, max_eq_right hst, min_eq_left ht, max_eq_right hs]
  simp only [sub_self, zero_smul, add_zero, mul_zero, Finset.sum_const_zero]
  ext i; simp

/-- Coordinate evaluation of `piecewiseConstWienerProcess` on `[t, t + h]` when `0 ≤ h`. -/
theorem piecewiseConstWienerProcess_mem_Icc {n : ℕ} {t h : ℝ} (hh : 0 ≤ h)
    (x b₁ : EuclideanSpace ℝ (Fin n)) (σ₁ : Matrix (Fin n) (Fin n) ℝ)
    (b₂ : EuclideanSpace ℝ (Fin n)) (σ₂ : Matrix (Fin n) (Fin n) ℝ)
    {s : ℝ} (hs : s ∈ Set.Icc t (t + h)) (ω : MultiWienerSpace (Fin n)) :
    piecewiseConstWienerProcess t h x b₁ σ₁ b₂ σ₂ s ω =
      x + (s - t) • b₁ +
        (EuclideanSpace.equiv (Fin n) ℝ).symm fun i ↦
          ∑ j : Fin n, σ₁ i j *
            (multiWienerCoord j s.toNNReal ω - multiWienerCoord j t.toNNReal ω) := by
  rw [piecewiseConstWienerProcess_apply, max_eq_left hh, max_eq_left hs.1,
    min_eq_left hs.2, max_eq_right hs.2, sub_self, zero_smul, add_zero]
  simp only [sub_self, mul_zero, Finset.sum_const_zero, add_zero]

/-- Coordinate evaluation of `piecewiseConstWienerProcess` on `[t + h, ∞)` when `0 ≤ h`. -/
theorem piecewiseConstWienerProcess_of_add_le {n : ℕ} {t h : ℝ} (hh : 0 ≤ h)
    (x b₁ : EuclideanSpace ℝ (Fin n)) (σ₁ : Matrix (Fin n) (Fin n) ℝ)
    (b₂ : EuclideanSpace ℝ (Fin n)) (σ₂ : Matrix (Fin n) (Fin n) ℝ)
    {s : ℝ} (hs : t + h ≤ s) (ω : MultiWienerSpace (Fin n)) :
    piecewiseConstWienerProcess t h x b₁ σ₁ b₂ σ₂ s ω =
      x + h • b₁ + (s - (t + h)) • b₂ +
        (EuclideanSpace.equiv (Fin n) ℝ).symm fun i ↦
          (∑ j : Fin n, σ₁ i j *
            (multiWienerCoord j (t + h).toNNReal ω - multiWienerCoord j t.toNNReal ω)) +
          (∑ j : Fin n, σ₂ i j *
            (multiWienerCoord j s.toNNReal ω - multiWienerCoord j (t + h).toNNReal ω)) := by
  have hts : t ≤ s := (le_add_of_nonneg_right hh).trans hs
  rw [piecewiseConstWienerProcess_apply, max_eq_left hh, max_eq_left hts,
    min_eq_right hs, max_eq_left hs, add_sub_cancel_left]

private lemma brownianIntegrable_ite_gt {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsFiniteMeasure P] (S : ℝ≥0) (c : ℝ) :
    BrownianIntegrable ℱ P (fun u _ ↦ if S < u then c else 0) := by
  have hm : Measurable[ℱ.predictable] (fun _ : ℝ≥0 × Ω ↦ c) := measurable_const
  have hpred : IsStronglyPredictable ℱ (fun u (_ : Ω) ↦ if S < u then c else 0) :=
    hm.isStronglyPredictable_ite_zero measurableSet_Ioi
  exact brownianIntegrable_of_bound hpred (K := |c|) fun u _ ↦ by
    split_ifs <;> simp

private lemma brownianIntegrable_ite_Ioc {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsFiniteMeasure P] (S T : ℝ≥0) (c : ℝ) :
    BrownianIntegrable ℱ P (fun u _ ↦ if S < u ∧ u ≤ T then c else 0) := by
  have hm : Measurable[ℱ.predictable] (fun _ : ℝ≥0 × Ω ↦ c) := measurable_const
  have hpred : IsStronglyPredictable ℱ (fun u (_ : Ω) ↦ if S < u ∧ u ≤ T then c else 0) :=
    hm.isStronglyPredictable_ite_zero (measurableSet_Ioi.inter measurableSet_Iic)
  exact brownianIntegrable_of_bound hpred (K := |c|) fun u _ ↦ by
    split_ifs <;> simp

private lemma itoIntegral_ite_gt_indist {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredPreBrownianReal ℱ W P) (hc : ∀ᵐ ω ∂P, Continuous (fun u ↦ W u ω))
    (S : ℝ≥0) (c : ℝ) :
    hW.itoIntegral (fun u _ ↦ if S < u then c else 0) ≡ᵐ[P]
      fun u ω ↦ c * (W (max u S) ω - W S ω) := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  let Hconst : ℝ≥0 → Ω → ℝ := fun _ _ ↦ c
  let Hle : ℝ≥0 → Ω → ℝ := fun u _ ↦ if u ≤ S then c else 0
  let Hgt : ℝ≥0 → Ω → ℝ := fun u _ ↦ if S < u then c else 0
  have hHconst : BrownianIntegrable ℱ P Hconst :=
    (brownianIntegrable_const_iff (P := P)).mpr ⟨stronglyMeasurable_const, memLp_const c⟩
  have hHle : BrownianIntegrable ℱ P Hle := hHconst.ite_le_const S
  have hHgt : BrownianIntegrable ℱ P Hgt := brownianIntegrable_ite_gt S c
  have hsum : Hconst = Hle + Hgt := by
    ext u ω
    dsimp only [Hconst, Hle, Hgt, Pi.add_apply]
    by_cases hu : u ≤ S
    · simp [hu, not_lt.mpr hu]
    · simp [hu, lt_of_not_ge hu]
  have h1 := hW.itoIntegral_const_indist hc stronglyMeasurable_const (memLp_const c)
  have h2 := hW.itoIntegral_indicator_Iic_indist hc hHconst S
  have hadd := hW.itoIntegral_add_indist hc hHle hHgt
  filter_upwards [h1, h2, hadd, hW.eval_zero_ae_eq_zero] with ω hω1 hω2 hωadd hω0 u
  have hs := hωadd u
  rw [← hsum] at hs
  have ha : hW.itoIntegral Hconst u ω = c * W u ω := by simpa [Hconst, hω0] using hω1 u
  have hb : hW.itoIntegral Hle u ω = c * W (min u S) ω := by
    simpa [Hle, Hconst, hω0] using (hω2 u).trans (hω1 (min u S))
  have hc_sub : hW.itoIntegral Hgt u ω = c * (W u ω - W (min u S) ω) := by
    have hadd_u : hW.itoIntegral Hconst u ω = hW.itoIntegral Hle u ω + hW.itoIntegral Hgt u ω :=
      hs
    linarith
  rw [hc_sub]
  rcases le_total u S with huS | hSu
  · simp [min_eq_left huS, max_eq_right huS]
  · simp [min_eq_right hSu, max_eq_left hSu]

private lemma itoIntegral_ite_Ioc_indist {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredPreBrownianReal ℱ W P) (hc : ∀ᵐ ω ∂P, Continuous (fun u ↦ W u ω))
    (S T : ℝ≥0) (hST : S ≤ T) (c : ℝ) :
    hW.itoIntegral (fun u _ ↦ if S < u ∧ u ≤ T then c else 0) ≡ᵐ[P]
      fun u ω ↦ c * (W (min (max u S) T) ω - W S ω) := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  let Hgt : ℝ≥0 → Ω → ℝ := fun u _ ↦ if S < u then c else 0
  let HIoc : ℝ≥0 → Ω → ℝ := fun u _ ↦ if S < u ∧ u ≤ T then c else 0
  have hHgt : BrownianIntegrable ℱ P Hgt := brownianIntegrable_ite_gt S c
  have hite_eq : HIoc = fun u ω ↦ if u ≤ T then Hgt u ω else 0 := by
    ext u ω
    dsimp only [HIoc, Hgt]
    by_cases h1 : S < u <;> by_cases h2 : u ≤ T <;> simp [h1, h2]
  change hW.itoIntegral HIoc ≡ᵐ[P] _
  rw [hite_eq]
  refine (hW.itoIntegral_indicator_Iic_indist hc hHgt T).trans ?_
  filter_upwards [itoIntegral_ite_gt_indist hW hc S c] with ω hω u
  have hu := hω (min u T)
  have hminmax : max (min u T) S = min (max u S) T := by
    rcases le_total u S with huS | hSu
    · simp [min_eq_left (huS.trans hST), max_eq_right huS, min_eq_left hST]
    · rcases le_total u T with huT | hTu
      · simp [min_eq_left huT, max_eq_left hSu]
      · simp [min_eq_right hTu, max_eq_left hST, max_eq_left hSu]
  simpa [Hgt, hminmax] using hu

private lemma measurable_multiWienerCoord_of_le {n : ℕ} {u v : ℝ≥0} (hvu : v ≤ u) (j : Fin n) :
    Measurable[multiWienerFiltration (Fin n) u] (fun ω ↦ multiWienerCoord j v ω) :=
  (adapted_multiWienerCoord j v).mono ((multiWienerFiltration (Fin n)).mono hvu) le_rfl

private lemma piecewiseConstWienerProcess_adapted {n : ℕ} {t h : ℝ} (ht : 0 ≤ t) (hh : 0 ≤ h)
    (x b₁ : EuclideanSpace ℝ (Fin n)) (σ₁ : Matrix (Fin n) (Fin n) ℝ)
    (b₂ : EuclideanSpace ℝ (Fin n)) (σ₂ : Matrix (Fin n) (Fin n) ℝ) :
    ∀ u : ℝ≥0, t ≤ (u : ℝ) → Measurable[multiWienerFiltration (Fin n) u]
      (piecewiseConstWienerProcess t h x b₁ σ₁ b₂ σ₂ (u : ℝ)) := by
  intro u htu
  let S : ℝ≥0 := t.toNNReal
  let T : ℝ≥0 := (t + h).toNNReal
  let s₁ : ℝ := min (max (u : ℝ) t) (t + max h 0)
  let s₂ : ℝ := max (u : ℝ) (t + max h 0)
  have hs₁_le : s₁.toNNReal ≤ u :=
    Real.toNNReal_le_iff_le_coe.mpr ((min_le_left _ _).trans (by rw [max_eq_left htu]))
  have hSu : S ≤ u := Real.toNNReal_le_iff_le_coe.mpr htu
  have hs₂_eq : s₂.toNNReal = max u T := by
    apply NNReal.eq
    simp only [s₂, T, max_eq_left hh, NNReal.coe_max,
      Real.coe_toNNReal (t + h) (add_nonneg ht hh),
      Real.coe_toNNReal (max (u : ℝ) (t + h)) (le_max_of_le_left u.2)]
  have hmeas_s₁ : ∀ j : Fin n, Measurable[multiWienerFiltration (Fin n) u]
      (fun ω ↦ multiWienerCoord j s₁.toNNReal ω - multiWienerCoord j S ω) := fun j ↦
    (measurable_multiWienerCoord_of_le hs₁_le j).sub (measurable_multiWienerCoord_of_le hSu j)
  have hmeas_s₂ : ∀ j : Fin n, Measurable[multiWienerFiltration (Fin n) u]
      (fun ω ↦ multiWienerCoord j s₂.toNNReal ω - multiWienerCoord j T ω) := by
    intro j
    by_cases huT : T ≤ u
    · rw [hs₂_eq, max_eq_left huT]
      exact (measurable_multiWienerCoord_of_le le_rfl j).sub
        (measurable_multiWienerCoord_of_le huT j)
    · push Not at huT
      rw [hs₂_eq, max_eq_right huT.le]
      simp only [sub_self]
      exact measurable_const
  have hmeas_vec : @Measurable (MultiWienerSpace (Fin n)) (Fin n → ℝ)
      (multiWienerFiltration (Fin n) u) MeasurableSpace.pi
      (fun ω (i : Fin n) ↦
        (∑ j : Fin n, σ₁ i j * (multiWienerCoord j s₁.toNNReal ω - multiWienerCoord j S ω)) +
        (∑ j : Fin n, σ₂ i j * (multiWienerCoord j s₂.toNNReal ω - multiWienerCoord j T ω))) := by
    refine @Measurable.of_eval _ _ _ (multiWienerFiltration (Fin n) u) _ _ fun i ↦
      Measurable.add ?_ ?_
    · exact Finset.measurable_sum _ fun j _ ↦ (hmeas_s₁ j).const_mul (σ₁ i j)
    · exact Finset.measurable_sum _ fun j _ ↦ (hmeas_s₂ j).const_mul (σ₂ i j)
  have hmeas_eucl : Measurable[multiWienerFiltration (Fin n) u]
      (fun ω ↦ (EuclideanSpace.equiv (Fin n) ℝ).symm (fun i : Fin n ↦
        (∑ j : Fin n, σ₁ i j * (multiWienerCoord j s₁.toNNReal ω - multiWienerCoord j S ω)) +
        (∑ j : Fin n, σ₂ i j * (multiWienerCoord j s₂.toNNReal ω - multiWienerCoord j T ω)))) :=
    (EuclideanSpace.equiv (Fin n) ℝ).symm.continuous.measurable.comp hmeas_vec
  have hX_eq : piecewiseConstWienerProcess t h x b₁ σ₁ b₂ σ₂ (u : ℝ) =
      fun ω ↦ x + (s₁ - t) • b₁ + (s₂ - (t + max h 0)) • b₂ +
        (EuclideanSpace.equiv (Fin n) ℝ).symm (fun i : Fin n ↦
          (∑ j : Fin n, σ₁ i j * (multiWienerCoord j s₁.toNNReal ω - multiWienerCoord j S ω)) +
          (∑ j : Fin n, σ₂ i j *
            (multiWienerCoord j s₂.toNNReal ω - multiWienerCoord j T ω))) := by
    funext ω
    rw [piecewiseConstWienerProcess_apply]
    simp only [s₁, s₂, S, T, max_eq_left hh]
  rw [hX_eq]
  exact hmeas_eucl.const_add (x + (s₁ - t) • b₁ + (s₂ - (t + max h 0)) • b₂)

private lemma piecewiseConstWienerProcess_continuous {n : ℕ} (t h : ℝ)
    (x b₁ : EuclideanSpace ℝ (Fin n)) (σ₁ : Matrix (Fin n) (Fin n) ℝ)
    (b₂ : EuclideanSpace ℝ (Fin n)) (σ₂ : Matrix (Fin n) (Fin n) ℝ)
    (ω : MultiWienerSpace (Fin n)) :
    Continuous (fun s : ℝ ↦ piecewiseConstWienerProcess t h x b₁ σ₁ b₂ σ₂ s ω) := by
  let W := multiWienerCoord (κ := Fin n)
  let S : ℝ≥0 := t.toNNReal
  have hs₁ : Continuous (fun s : ℝ ↦ min (max s t) (t + max h 0)) :=
    (continuous_id.max continuous_const).min continuous_const
  have hs₂ : Continuous (fun s : ℝ ↦ max s (t + max h 0)) :=
    continuous_id.max continuous_const
  have hvec : Continuous (fun s : ℝ ↦ fun i : Fin n ↦
      (∑ j : Fin n, σ₁ i j * (W j (min (max s t) (t + max h 0)).toNNReal ω - W j S ω)) +
      (∑ j : Fin n, σ₂ i j *
        (W j (max s (t + max h 0)).toNNReal ω - W j (t + max h 0).toNNReal ω))) := by
    refine continuous_pi fun i ↦ Continuous.add ?_ ?_
    · have hcoord : ∀ j : Fin n, Continuous (fun s : ℝ ↦
          σ₁ i j * (W j (min (max s t) (t + max h 0)).toNNReal ω - W j S ω)) := fun j ↦
        continuous_const.mul (((continuous_multiWienerCoord j ω).comp
          (continuous_real_toNNReal.comp hs₁)).sub continuous_const)
      fun_prop
    · have hcoord : ∀ j : Fin n, Continuous (fun s : ℝ ↦
          σ₂ i j * (W j (max s (t + max h 0)).toNNReal ω - W j (t + max h 0).toNNReal ω)) :=
        fun j ↦ continuous_const.mul (((continuous_multiWienerCoord j ω).comp
          (continuous_real_toNNReal.comp hs₂)).sub continuous_const)
      fun_prop
  have hX_fn : (fun s : ℝ ↦ piecewiseConstWienerProcess t h x b₁ σ₁ b₂ σ₂ s ω) = fun s : ℝ ↦
      x + (min (max s t) (t + max h 0) - t) • b₁ +
        (max s (t + max h 0) - (t + max h 0)) • b₂ +
        (EuclideanSpace.equiv (Fin n) ℝ).symm (fun i ↦
          (∑ j : Fin n, σ₁ i j * (W j (min (max s t) (t + max h 0)).toNNReal ω - W j S ω)) +
          (∑ j : Fin n, σ₂ i j *
            (W j (max s (t + max h 0)).toNNReal ω - W j (t + max h 0).toNNReal ω))) := by
    ext s i; simp [piecewiseConstWienerProcess_apply, S, W]
  rw [hX_fn]
  exact ((continuous_const.add ((hs₁.sub continuous_const).smul continuous_const)).add
    ((hs₂.sub continuous_const).smul continuous_const)).add
    ((EuclideanSpace.equiv (Fin n) ℝ).symm.continuous.comp hvec)

private lemma piecewiseConstWienerProcess_drift_props {n : ℕ} {t h : ℝ} (hh : 0 ≤ h)
    {x b₁ : EuclideanSpace ℝ (Fin n)} {σ₁ : Matrix (Fin n) (Fin n) ℝ}
    {b₂ : EuclideanSpace ℝ (Fin n)} {σ₂ : Matrix (Fin n) (Fin n) ℝ}
    {b : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hb₁ : ∀ u ∈ Set.Ioo t (t + h), ∀ y, b u y = b₁)
    (hb₂ : ∀ u > t + h, ∀ y, b u y = b₂) {s : ℝ} (hs : t ≤ s) (ω : MultiWienerSpace (Fin n)) :
    let X := piecewiseConstWienerProcess t h x b₁ σ₁ b₂ σ₂
    IntervalIntegrable (fun u ↦ b u (X u ω)) volume t s ∧
      ∀ i : Fin n, (∫ u in t..s, b u (X u ω) i) =
        (min (max s t) (t + h) - t) * b₁ i + (max s (t + h) - (t + h)) * b₂ i := by
  intro X
  have h1_int : ∀ r, t ≤ r → r ≤ t + h →
      IntervalIntegrable (fun u ↦ b u (X u ω)) volume t r ∧
        ∀ i : Fin n, (∫ u in t..r, b u (X u ω) i) = (r - t) * b₁ i := by
    intro r htr hrth
    have hpt : ∀ᵐ u ∂volume, u ∈ Set.uIoc t r → b u (X u ω) = b₁ := by
      rw [uIoc_of_le htr]
      have hne : ∀ᵐ u ∂volume, u ≠ r := ae_iff.mpr (by simp)
      filter_upwards [hne] with u hune hu_mem
      exact hb₁ u ⟨hu_mem.1, (lt_of_le_of_ne hu_mem.2 hune).trans_le hrth⟩ (X u ω)
    have hae : (fun u ↦ b u (X u ω)) =ᵐ[volume.restrict (Set.uIoc t r)] fun _ ↦ b₁ :=
      (ae_restrict_iff' measurableSet_uIoc).mpr hpt
    refine ⟨(intervalIntegrable_const (c := b₁)).congr_ae hae.symm, fun i ↦ ?_⟩
    have hpt_i : ∀ᵐ u ∂volume, u ∈ Set.uIoc t r → b u (X u ω) i = b₁ i :=
      hpt.mono fun u hu hmem ↦ by simp [hu hmem]
    rw [intervalIntegral.integral_congr_ae hpt_i, intervalIntegral.integral_const, smul_eq_mul]
  by_cases hst : s ≤ t + h
  · obtain ⟨hint, heq⟩ := h1_int s hs hst
    refine ⟨hint, fun i ↦ ?_⟩
    rw [heq i, max_eq_left hs, min_eq_left hst, max_eq_right hst, sub_self, zero_mul, add_zero]
  · push Not at hst
    have ht_le : t ≤ t + h := le_add_of_nonneg_right hh
    obtain ⟨hint1, heq1⟩ := h1_int (t + h) ht_le le_rfl
    have hpt2 : ∀ᵐ u ∂volume, u ∈ Set.uIoc (t + h) s → b u (X u ω) = b₂ := by
      rw [uIoc_of_le hst.le]
      exact .of_forall fun u hu ↦ hb₂ u hu.1 (X u ω)
    have hae2 : (fun u ↦ b u (X u ω)) =ᵐ[volume.restrict (Set.uIoc (t + h) s)] fun _ ↦ b₂ :=
      (ae_restrict_iff' measurableSet_uIoc).mpr hpt2
    have hint2 : IntervalIntegrable (fun u ↦ b u (X u ω)) volume (t + h) s :=
      (intervalIntegrable_const (c := b₂)).congr_ae hae2.symm
    refine ⟨hint1.trans hint2, fun i ↦ ?_⟩
    have hpt2_i : ∀ᵐ u ∂volume, u ∈ Set.uIoc (t + h) s → b u (X u ω) i = b₂ i :=
      hpt2.mono fun u hu hmem ↦ by simp [hu hmem]
    have hsplit := intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_coord_of_euclidean hint1 i)
      (intervalIntegrable_coord_of_euclidean hint2 i)
    rw [← hsplit, heq1 i, intervalIntegral.integral_congr_ae hpt2_i,
      intervalIntegral.integral_const, smul_eq_mul, max_eq_left hs, min_eq_right hst.le,
      max_eq_left hst.le, add_sub_cancel_left]

private lemma itoDiffIntegrand_piecewiseConst_eq_piece {n : ℕ} {t h : ℝ} (ht : 0 ≤ t) (hh : 0 ≤ h)
    {x b₁ : EuclideanSpace ℝ (Fin n)} {σ₁ : Matrix (Fin n) (Fin n) ℝ}
    {b₂ : EuclideanSpace ℝ (Fin n)} {σ₂ : Matrix (Fin n) (Fin n) ℝ}
    {σ : ℝ → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    (hσ₁ : ∀ u ∈ Set.Ioo t (t + h), ∀ y, σ u y = σ₁)
    (hσ₂ : ∀ u > t + h, ∀ y, σ u y = σ₂) (i j : Fin n) (u : ℝ≥0) (huT : u ≠ (t + h).toNNReal)
    (ω : MultiWienerSpace (Fin n)) :
    itoDiffIntegrand t σ (piecewiseConstWienerProcess t h x b₁ σ₁ b₂ σ₂) i j u ω =
      (if t.toNNReal < u ∧ u ≤ (t + h).toNNReal then σ₁ i j else 0) +
        (if (t + h).toNNReal < u then σ₂ i j else 0) := by
  let S : ℝ≥0 := t.toNNReal
  let T : ℝ≥0 := (t + h).toNNReal
  have hS_coe : (S : ℝ) = t := Real.coe_toNNReal t ht
  have hT_coe : (T : ℝ) = t + h := Real.coe_toNNReal (t + h) (add_nonneg ht hh)
  have hST : S ≤ T := Real.toNNReal_mono (le_add_of_nonneg_right hh)
  dsimp only [itoDiffIntegrand]
  by_cases hSu : S < u
  · have htu : t < (u : ℝ) := by simpa [hS_coe] using NNReal.coe_lt_coe.mpr hSu
    simp only [htu, ↓reduceIte]
    by_cases huT_lt : u < T
    · have hu_Ioo : (u : ℝ) ∈ Set.Ioo t (t + h) :=
        ⟨htu, by simpa [hT_coe] using NNReal.coe_lt_coe.mpr huT_lt⟩
      rw [hσ₁ (u : ℝ) hu_Ioo _]
      simp [S, T, hSu, huT_lt.le, not_lt.mpr huT_lt.le]
    · push Not at huT_lt
      have hTu : T < u := lt_of_le_of_ne huT_lt huT.symm
      have hthu : t + h < (u : ℝ) := by simpa [hT_coe] using NNReal.coe_lt_coe.mpr hTu
      rw [hσ₂ (u : ℝ) hthu _]
      simp [T, not_le.mpr hTu, hTu]
  · push Not at hSu
    have htu : ¬ (t < (u : ℝ)) := by
      simpa [hS_coe] using not_lt.mpr (NNReal.coe_le_coe.mpr hSu)
    have hTu : ¬ (T < u) := not_lt.mpr (hSu.trans hST)
    simp [S, T, htu, not_lt.mpr hSu, hTu]

private lemma itoDiffIntegrand_piecewiseConst_isStronglyPredictable {n : ℕ} {t h : ℝ}
    (ht : 0 ≤ t) (hh : 0 ≤ h) (x b₁ : EuclideanSpace ℝ (Fin n))
    (σ₁ : Matrix (Fin n) (Fin n) ℝ) (b₂ : EuclideanSpace ℝ (Fin n))
    (σ₂ : Matrix (Fin n) (Fin n) ℝ)
    {σ : ℝ → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    (hσ₁ : ∀ u ∈ Set.Ioo t (t + h), ∀ y, σ u y = σ₁)
    (hσ₂ : ∀ u > t + h, ∀ y, σ u y = σ₂)
    (hσT : 0 < h → Measurable (σ (t + h))) (i j : Fin n) :
    IsStronglyPredictable (multiWienerFiltration (Fin n))
      (itoDiffIntegrand t σ (piecewiseConstWienerProcess t h x b₁ σ₁ b₂ σ₂) i j) := by
  let ℱ := multiWienerFiltration (Fin n)
  let P := multiWienerMeasure (Fin n)
  let X := piecewiseConstWienerProcess t h x b₁ σ₁ b₂ σ₂
  let S : ℝ≥0 := t.toNNReal
  let T : ℝ≥0 := (t + h).toNNReal
  let H_piece : ℝ≥0 → MultiWienerSpace (Fin n) → ℝ :=
    fun u _ ↦ (if S < u ∧ u ≤ T then σ₁ i j else 0) + (if T < u then σ₂ i j else 0)
  have hH_piece_bi : BrownianIntegrable ℱ P H_piece :=
    (brownianIntegrable_ite_Ioc S T (σ₁ i j)).add (brownianIntegrable_ite_gt T (σ₂ i j))
  rcases eq_or_lt_of_le hh with rfl | hh_pos
  · have hTS : T = S := by simp [S, T]
    have heq : itoDiffIntegrand t σ X i j = fun u _ ↦ if S < u then σ₂ i j else 0 := by
      ext u ω
      by_cases hu : u = S
      · subst hu
        have hle : ¬ (t < (S : ℝ)) := by simp [S, Real.coe_toNNReal t ht]
        simp [itoDiffIntegrand_apply, hle]
      · have huT : u ≠ (t + 0).toNNReal := by simpa [S] using hu
        rw [itoDiffIntegrand_piecewiseConst_eq_piece ht le_rfl hσ₁ hσ₂ i j u huT ω]
        have hnot : ¬ (S < u ∧ u ≤ S) := fun h ↦ lt_irrefl S (h.1.trans_le h.2)
        simp [S, hnot]
    rw [heq]
    exact (brownianIntegrable_ite_gt (P := P) S (σ₂ i j)).isStronglyPredictable
  · have hσT_meas : Measurable (σ (t + h)) := hσT hh_pos
    let X_nn : ℝ≥0 → MultiWienerSpace (Fin n) → EuclideanSpace ℝ (Fin n) :=
      fun u ω ↦ X (max t (u : ℝ)) ω
    have hX_nn_adap : Adapted ℱ X_nn := fun u ↦ by
      by_cases htu : t ≤ (u : ℝ)
      · have hfn : X_nn u = X (u : ℝ) := by ext ω; simp [X_nn, max_eq_right htu]
        rw [hfn]
        exact piecewiseConstWienerProcess_adapted ht hh x b₁ σ₁ b₂ σ₂ u htu
      · push Not at htu
        have hfn : X_nn u = fun _ ↦ x := by
          ext ω; simp [X, X_nn, max_eq_left htu.le]
        rw [hfn]; exact measurable_const
    have hX_nn_cont : ∀ ω, Continuous (fun u ↦ X_nn u ω) := fun ω ↦
      (piecewiseConstWienerProcess_continuous t h x b₁ σ₁ b₂ σ₂ ω).comp
        (continuous_const.max NNReal.continuous_coe)
    have hX_nn_pred : IsStronglyPredictable ℱ X_nn :=
      hX_nn_adap.stronglyAdapted.isStronglyPredictable_of_continuous hX_nn_cont
    have hEntry : Measurable (fun y : EuclideanSpace ℝ (Fin n) ↦ σ (t + h) y i j) :=
      (measurable_pi_apply j).comp ((measurable_pi_apply i).comp hσT_meas)
    have hSpike_meas :
        Measurable[ℱ.predictable] (fun p : ℝ≥0 × MultiWienerSpace (Fin n) ↦
          σ (t + h) (X_nn p.1 p.2) i j) := hEntry.comp hX_nn_pred.measurable
    have hSpike : IsStronglyPredictable ℱ
        (fun u ω ↦ if u = T then σ (t + h) (X_nn u ω) i j else 0) :=
      hSpike_meas.isStronglyPredictable_ite_zero (measurableSet_singleton T)
    have hRest : IsStronglyPredictable ℱ (fun u ω ↦ if u ≠ T then H_piece u ω else 0) :=
      hH_piece_bi.isStronglyPredictable.measurable.isStronglyPredictable_ite_zero
        (measurableSet_singleton T).compl
    have heq : itoDiffIntegrand t σ X i j =
        (fun u ω ↦ if u = T then σ (t + h) (X_nn u ω) i j else 0) +
          (fun u ω ↦ if u ≠ T then H_piece u ω else 0) := by
      ext u ω
      dsimp only [Pi.add_apply]
      by_cases hu : u = T
      · subst hu
        have hT_coe : (T : ℝ) = t + h := Real.coe_toNNReal (t + h) (add_nonneg ht hh)
        have hlt : t < t + h := lt_add_of_pos_right t hh_pos
        have hmax : max t (t + h) = t + h := max_eq_right hlt.le
        simp only [itoDiffIntegrand_apply, X_nn, hT_coe, hlt, ↓reduceIte, ne_eq,
          not_true_eq_false, add_zero, hmax]
      · rw [itoDiffIntegrand_piecewiseConst_eq_piece ht hh hσ₁ hσ₂ i j u hu ω]
        simp only [hu, ↓reduceIte, ne_eq, not_false_eq_true, zero_add, H_piece, S, T]
    rw [heq]
    exact hSpike.add hRest

private lemma itoDiffIntegrand_piecewiseConst_loc_and_indist {n : ℕ} {t h : ℝ}
    (ht : 0 ≤ t) (hh : 0 ≤ h) (x b₁ : EuclideanSpace ℝ (Fin n))
    (σ₁ : Matrix (Fin n) (Fin n) ℝ) (b₂ : EuclideanSpace ℝ (Fin n))
    (σ₂ : Matrix (Fin n) (Fin n) ℝ)
    {σ : ℝ → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    (hσ₁ : ∀ u ∈ Set.Ioo t (t + h), ∀ y, σ u y = σ₁)
    (hσ₂ : ∀ u > t + h, ∀ y, σ u y = σ₂)
    (hσT : 0 < h → Measurable (σ (t + h))) (i j : Fin n) :
    let ℱ := multiWienerFiltration (Fin n)
    let P := multiWienerMeasure (Fin n)
    let W := multiWienerCoord (κ := Fin n)
    let hB := isFilteredIndepPreBrownian_multiWienerCoord (Fin n)
    let X := piecewiseConstWienerProcess t h x b₁ σ₁ b₂ σ₂
    LocallyBrownianIntegrable ℱ P (itoDiffIntegrand t σ X i j) ∧
      ((hB.coord_isFilteredPreBrownianReal j).localItoIntegral (itoDiffIntegrand t σ X i j) ≡ᵐ[P]
        fun u ω ↦ σ₁ i j * (W j (min (max u t.toNNReal) (t + h).toNNReal) ω -
          W j t.toNNReal ω) +
          σ₂ i j * (W j (max u (t + h).toNNReal) ω - W j (t + h).toNNReal ω)) := by
  intro ℱ P W hB X
  have hc : ∀ᵐ ω ∂P, Continuous (fun u ↦ W j u ω) := .of_forall (continuous_multiWienerCoord j)
  let S : ℝ≥0 := t.toNNReal
  let T : ℝ≥0 := (t + h).toNNReal
  have hST : S ≤ T := Real.toNNReal_mono (le_add_of_nonneg_right hh)
  let H₁ : ℝ≥0 → MultiWienerSpace (Fin n) → ℝ := fun u _ ↦ if S < u ∧ u ≤ T then σ₁ i j else 0
  let H₂ : ℝ≥0 → MultiWienerSpace (Fin n) → ℝ := fun u _ ↦ if T < u then σ₂ i j else 0
  have hH₁ : BrownianIntegrable ℱ P H₁ := brownianIntegrable_ite_Ioc S T (σ₁ i j)
  have hH₂ : BrownianIntegrable ℱ P H₂ := brownianIntegrable_ite_gt T (σ₂ i j)
  have hH_piece : BrownianIntegrable ℱ P (H₁ + H₂) := hH₁.add hH₂
  have hpred := itoDiffIntegrand_piecewiseConst_isStronglyPredictable
    ht hh x b₁ σ₁ b₂ σ₂ hσ₁ hσ₂ hσT i j
  have hae_nn : ∀ U : ℝ≥0, ∀ᵐ u ∂(nnvolume.restrict (Set.Ioc 0 U)), u ≠ T := fun U ↦
    ae_restrict_of_ae (ae_iff.mpr (by simp))
  have hae_congr : ∀ U : ℝ≥0, ∀ᵐ ω ∂P, ∀ᵐ u ∂(nnvolume.restrict (Set.Ioc 0 U)),
      (H₁ + H₂) u ω = itoDiffIntegrand t σ X i j u ω := fun U ↦ .of_forall fun ω ↦ by
    filter_upwards [hae_nn U] with u huT
    exact (itoDiffIntegrand_piecewiseConst_eq_piece ht hh hσ₁ hσ₂ i j u huT ω).symm
  have hloc : LocallyBrownianIntegrable ℱ P (itoDiffIntegrand t σ X i j) := by
    refine hH_piece.locallyBrownianIntegrable.congr hpred (.of_forall fun ω U ↦ ?_)
    rw [NNReal.comap_volume_restrict_Ioc, ← nnvolume_def]
    filter_upwards [hae_nn U] with u huT
    exact (itoDiffIntegrand_piecewiseConst_eq_piece ht hh hσ₁ hσ₂ i j u huT ω).symm
  refine ⟨hloc, ?_⟩
  let hWj := hB.coord_isFilteredPreBrownianReal j
  have h1 := (hWj.localItoIntegral_congr_indist hc hH_piece.locallyBrownianIntegrable
    hpred hae_congr).symm
  have h2 := hWj.localItoIntegral_eq_itoIntegral_indist hc hH_piece
  have h3 := hWj.itoIntegral_add_indist hc hH₁ hH₂
  have h4 := itoIntegral_ite_Ioc_indist hWj hc S T hST (σ₁ i j)
  have h5 := itoIntegral_ite_gt_indist hWj hc T (σ₂ i j)
  filter_upwards [h1, h2, h3, h4, h5] with ω hω1 hω2 hω3 hω4 hω5 u
  exact (hω1 u).trans ((hω2 u).trans ((hω3 u).trans (congrArg₂ (· + ·) (hω4 u) (hω5 u))))

/-- **Canonical piecewise-constant strong Itô SDE solution**: on `MultiWienerSpace (Fin n)`, if
`0 ≤ t`, `0 ≤ h`, `(b, σ)` take constant values `(b₁, σ₁)` on `(t, t + h)` and `(b₂, σ₂)` on
`(t + h, ∞)` (with `σ (t + h)` measurable when `0 < h`), then
`piecewiseConstWienerProcess t h x b₁ σ₁ b₂ σ₂` is a strong Itô SDE solution starting at
`(t, x)`. -/
theorem isStrongItoSDESolution_piecewiseConstWienerProcess {n : ℕ} {t h : ℝ}
    (ht : 0 ≤ t) (hh : 0 ≤ h) (x b₁ : EuclideanSpace ℝ (Fin n)) (σ₁ : Matrix (Fin n) (Fin n) ℝ)
    (b₂ : EuclideanSpace ℝ (Fin n)) (σ₂ : Matrix (Fin n) (Fin n) ℝ)
    {b : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {σ : ℝ → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    (hb₁ : ∀ u ∈ Set.Ioo t (t + h), ∀ y, b u y = b₁)
    (hσ₁ : ∀ u ∈ Set.Ioo t (t + h), ∀ y, σ u y = σ₁)
    (hb₂ : ∀ u > t + h, ∀ y, b u y = b₂)
    (hσ₂ : ∀ u > t + h, ∀ y, σ u y = σ₂)
    (hσT : 0 < h → Measurable (σ (t + h))) :
    IsStrongItoSDESolution (isFilteredIndepPreBrownian_multiWienerCoord (Fin n)) t x b σ
      (piecewiseConstWienerProcess t h x b₁ σ₁ b₂ σ₂) := by
  let X := piecewiseConstWienerProcess t h x b₁ σ₁ b₂ σ₂
  let P := multiWienerMeasure (Fin n)
  let W := multiWienerCoord (κ := Fin n)
  let hB := isFilteredIndepPreBrownian_multiWienerCoord (Fin n)
  have hloc_ind : ∀ i j : Fin n, LocallyBrownianIntegrable (multiWienerFiltration (Fin n)) P
      (itoDiffIntegrand t σ X i j) ∧ _ := fun i j ↦
    itoDiffIntegrand_piecewiseConst_loc_and_indist ht hh x b₁ σ₁ b₂ σ₂ hσ₁ hσ₂ hσT i j
  refine ⟨ht,
    piecewiseConstWienerProcess_adapted ht hh x b₁ σ₁ b₂ σ₂,
    fun ω ↦ (piecewiseConstWienerProcess_continuous t h x b₁ σ₁ b₂ σ₂ ω).continuousOn,
    .of_forall fun ω ↦ piecewiseConstWienerProcess_of_le x b₁ σ₁ b₂ σ₂ le_rfl ω,
    fun s hs ↦ .of_forall fun ω ↦
      (piecewiseConstWienerProcess_drift_props (x := x) (σ₁ := σ₁) (σ₂ := σ₂)
        hh hb₁ hb₂ hs ω).1,
    fun i j ↦ (hloc_ind i j).1, fun s hs ↦ ?_⟩
  have hind : ∀ᵐ ω ∂P, ∀ i j : Fin n,
      (hB.coord_isFilteredPreBrownianReal j).localItoIntegral
        (itoDiffIntegrand t σ X i j) s.toNNReal ω =
      σ₁ i j * (W j (min (max s.toNNReal t.toNNReal) (t + h).toNNReal) ω -
          W j t.toNNReal ω) +
        σ₂ i j * (W j (max s.toNNReal (t + h).toNNReal) ω - W j (t + h).toNNReal ω) :=
    ae_all_iff.mpr fun i ↦ ae_all_iff.mpr fun j ↦
      (hloc_ind i j).2.ae_eq_eval s.toNNReal
  have hs0 : 0 ≤ s := ht.trans hs
  have hs1 : (min (max s t) (t + h)).toNNReal =
      min (max s.toNNReal t.toNNReal) (t + h).toNNReal := by
    apply NNReal.eq
    simp only [NNReal.coe_min, NNReal.coe_max, Real.coe_toNNReal t ht,
      Real.coe_toNNReal s hs0, Real.coe_toNNReal (t + h) (add_nonneg ht hh),
      Real.coe_toNNReal (min (max s t) (t + h)) (le_min (le_max_of_le_right ht)
        (add_nonneg ht hh))]
  have hs2 : (max s (t + h)).toNNReal = max s.toNNReal (t + h).toNNReal := by
    apply NNReal.eq
    simp only [NNReal.coe_max, Real.coe_toNNReal s hs0,
      Real.coe_toNNReal (t + h) (add_nonneg ht hh),
      Real.coe_toNNReal (max s (t + h)) (le_max_of_le_left hs0)]
  filter_upwards [hind] with ω hω i
  have hdrift := (piecewiseConstWienerProcess_drift_props (x := x) (σ₁ := σ₁) (σ₂ := σ₂)
    hh hb₁ hb₂ hs ω).2 i
  have hmulti : multiLocalItoIntegral hB (itoDiffIntegrand t σ X i) s.toNNReal ω =
      (∑ j : Fin n, σ₁ i j * (W j (min (max s t) (t + h)).toNNReal ω - W j t.toNNReal ω)) +
        (∑ j : Fin n, σ₂ i j * (W j (max s (t + h)).toNNReal ω - W j (t + h).toNNReal ω)) := by
    rw [multiLocalItoIntegral_apply]
    simp_rw [hω i, Finset.sum_add_distrib, hs1, hs2]
  rw [hmulti, hdrift]
  change (piecewiseConstWienerProcess t h x b₁ σ₁ b₂ σ₂ s ω) i = _
  simp only [piecewiseConstWienerProcess_apply, max_eq_left hh, PiLp.add_apply, PiLp.smul_apply,
    smul_eq_mul, PiLp.continuousLinearEquiv_symm_apply, W]
  ring

/-- Explicit strong solution path on `MultiWienerSpace (Fin n)` for constant drift `b₀` and
constant diffusion matrix `σ₀` starting from `x` at time `t`. -/
noncomputable def constCoeffWienerProcess {n : ℕ} (t : ℝ) (x b₀ : EuclideanSpace ℝ (Fin n))
    (σ₀ : Matrix (Fin n) (Fin n) ℝ) (s : ℝ) (ω : MultiWienerSpace (Fin n)) :
    EuclideanSpace ℝ (Fin n) :=
  piecewiseConstWienerProcess t 0 x b₀ σ₀ b₀ σ₀ s ω

/-- Definitional expansion of `constCoeffWienerProcess`. -/
theorem constCoeffWienerProcess_def {n : ℕ} (t : ℝ) (x b₀ : EuclideanSpace ℝ (Fin n))
    (σ₀ : Matrix (Fin n) (Fin n) ℝ) :
    constCoeffWienerProcess t x b₀ σ₀ = piecewiseConstWienerProcess t 0 x b₀ σ₀ b₀ σ₀ := by rfl

/-- Pointwise evaluation of `constCoeffWienerProcess`. -/
@[simp, grind =] theorem constCoeffWienerProcess_apply {n : ℕ} (t : ℝ)
    (x b₀ : EuclideanSpace ℝ (Fin n)) (σ₀ : Matrix (Fin n) (Fin n) ℝ) (s : ℝ)
    (ω : MultiWienerSpace (Fin n)) :
    constCoeffWienerProcess t x b₀ σ₀ s ω =
      x + (max s t - t) • b₀ +
        (EuclideanSpace.equiv (Fin n) ℝ).symm fun i ↦
          ∑ j : Fin n, σ₀ i j *
            (multiWienerCoord j (max s t).toNNReal ω - multiWienerCoord j t.toNNReal ω) := by
  rw [constCoeffWienerProcess_def, piecewiseConstWienerProcess_apply, max_self]
  have hmin : min (max s t) (t + 0) = t := by
    rw [add_zero]; exact min_eq_right (le_max_right s t)
  rw [hmin, add_zero, sub_self, zero_smul, add_zero]
  simp only [sub_self, mul_zero, Finset.sum_const_zero, zero_add]

/-- **Canonical constant-coefficient strong Itô SDE solution**: on `MultiWienerSpace (Fin n)`, if
`0 ≤ t` and `(b, σ)` take constant values `(b₀, σ₀)` on `(t, ∞)` (regardless of state), then
`constCoeffWienerProcess t x b₀ σ₀` is a strong Itô SDE solution starting at `(t, x)`. -/
theorem isStrongItoSDESolution_constCoeffWienerProcess {n : ℕ} {t : ℝ} (ht : 0 ≤ t)
    (x b₀ : EuclideanSpace ℝ (Fin n)) (σ₀ : Matrix (Fin n) (Fin n) ℝ)
    {b : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {σ : ℝ → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    (hb : ∀ u > t, ∀ y, b u y = b₀) (hσ : ∀ u > t, ∀ y, σ u y = σ₀) :
    IsStrongItoSDESolution (isFilteredIndepPreBrownian_multiWienerCoord (Fin n)) t x b σ
      (constCoeffWienerProcess t x b₀ σ₀) :=
  isStrongItoSDESolution_piecewiseConstWienerProcess ht le_rfl x b₀ σ₀ b₀ σ₀
    (fun _ hmem ↦ (not_lt.mpr hmem.2.le (by linarith [hmem.1])).elim)
    (fun _ hmem ↦ (not_lt.mpr hmem.2.le (by linarith [hmem.1])).elim)
    (fun u hu y ↦ hb u (by linarith) y)
    (fun u hu y ↦ hσ u (by linarith) y)
    (fun h0 ↦ (lt_irrefl 0 h0).elim)

end WienerSpaceSolutions

end Papers.arxiv_2410_11022
