module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Boris Pittel, "On Constrained Matchings,
   Stable Under Random Preferences", arXiv:2406.10319, https://arxiv.org/abs/2406.10319, DOI:
   https://doi.org/10.1002/rsa.70036. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Basic.Real.Basic
public import TauCeti.Probability.Distributions.Dirichlet.Basic
public import TauCeti.Probability.Distributions.Dirichlet.Spacing
public import TauCeti.Probability.Distributions.Exponential.Basic

import PaperLib.Probability.Concentration.ExponentialMoment
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Independence.InfinitePi
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.Probability.Distributions.Beta.Cdf
import TauCeti.Probability.Distributions.Dirichlet.Density
import TauCeti.Probability.Distributions.Dirichlet.Factorization
import TauCeti.Probability.Distributions.Dirichlet.Marginal

/-!
# Uniform Spacings, Feller Simplex Integral Formulas, and Tail Asymptotics

Law of uniform spacings `(L_1, ..., L_ℓ)` via the flat Dirichlet distribution, equivalence with
sorted unit-uniform spacings and normalized i.i.d. unit exponentials, Feller's simplex integral
identities/upper bounds, exact marginal tails, and asymptotic concentration for `L_ℓ^+`.

## Main declarations

- `uniformSpacingsLaw`, `isProbabilityMeasure_uniformSpacingsLaw`,
  `hasLaw_uniformSpacings_of_iid_uniform`, `hasLaw_normalized_exp_eq_uniformSpacingsLaw`.
- `maxSpacing`, `sumSqSpacing`, `measurable_maxSpacing`, `measurable_sumSqSpacing`,
  `ae_pos_uniformSpacingsLaw`, `ae_sum_eq_one_uniformSpacingsLaw`,
  `ae_inv_le_maxSpacing_uniformSpacingsLaw`, `ae_one_le_mul_sumSqSpacing_uniformSpacingsLaw`.
- `lintegral_cube_comp_sum_normalize_eq`, `integral_cube_comp_sum_normalize_eq`,
  `integral_cube_comp_sum_normalize_le`, `lintegral_cube_comp_sum_eq`,
  `integral_cube_comp_sum_eq`, `integral_cube_comp_sum_le`.
- `prob_coord_ge_uniformSpacingsLaw`, `prob_maxSpacing_ge_le`,
  `maxSpacing_lowerTail_isBigO`, `maxSpacing_sublinear_log_tail`,
  `maxSpacing_upperTail_tendsto_one`, `tendstoInProb_maxSpacing_div`.

## Source correspondence

Formalizes the uniform-spacings prerequisites in `main.tex`
(`arXiv:2406.10319`):
- Eqs. `(A)`, `(B)`, `(C)` (lines 302–316): Feller simplex integral identities and upper bound.
- Note (line 345): normalized i.i.d. `Exp(1)` representation of uniform spacings.
- Lemma `\label{lem2}` (lines 330–343): `L_ℓ^+` convergence in probability, lower tail, and
  upper tail asymptotics.
- Theorem `\label{thm3.5}` helper (lines 673–686): uniform sublinear-log tail of `L_ℓ^+`.
-/

public section

noncomputable section

open Asymptotics Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal Nat

namespace Papers.arxiv_2406_10319

/-! ### Canonical uniform spacings law and summary statistics -/

/-- The law of the `ℓ` uniform spacings `(L_1, ..., L_ℓ)` on `Fin ℓ → ℝ`, obtained from the flat
Dirichlet distribution `dirichletMeasure (fun _ : Fin ℓ ↦ 1)` on `EuclideanSpace ℝ (Fin ℓ)`. -/
def uniformSpacingsLaw (ℓ : ℕ) : Measure (Fin ℓ → ℝ) :=
  (TauCeti.Probability.dirichletMeasure (fun _ : Fin ℓ ↦ 1)).map
    (EuclideanSpace.equiv (Fin ℓ) ℝ)

/-- Definitional expansion of `uniformSpacingsLaw`. -/
theorem uniformSpacingsLaw_def (ℓ : ℕ) :
    uniformSpacingsLaw ℓ =
      (TauCeti.Probability.dirichletMeasure (fun _ : Fin ℓ ↦ 1)).map
        (EuclideanSpace.equiv (Fin ℓ) ℝ) := by rfl

/-- For `ℓ ≥ 1`, `uniformSpacingsLaw ℓ` is a probability measure. -/
theorem isProbabilityMeasure_uniformSpacingsLaw {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    IsProbabilityMeasure (uniformSpacingsLaw ℓ) := by
  have : Nonempty (Fin ℓ) := ⟨⟨0, hℓ⟩⟩
  have _ : IsProbabilityMeasure (TauCeti.Probability.dirichletMeasure (fun _ : Fin ℓ ↦ 1)) :=
    TauCeti.Probability.isProbabilityMeasure_dirichletMeasure fun _ ↦ zero_lt_one
  refine ⟨?_⟩
  rw [uniformSpacingsLaw_def,
    Measure.map_apply (EuclideanSpace.equiv (Fin ℓ) ℝ).continuous.measurable MeasurableSet.univ,
    Set.preimage_univ, measure_univ]

/-- Spacings of `n` i.i.d. `Uniform(0, 1)` random variables have law
`uniformSpacingsLaw (n + 1)`. -/
theorem hasLaw_uniformSpacings_of_iid_uniform_succ {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {n : ℕ} {U : Fin n → Ω → ℝ} (hindep : iIndepFun U P)
    (hlaw : ∀ j, HasLaw (U j) (TauCeti.Probability.uniformMeasure 0 1) P) :
    HasLaw (fun ω ↦ TauCeti.tupleSpacings 0 1
      (fun i ↦ TauCeti.orderStatistic i (fun j ↦ U j ω))) (uniformSpacingsLaw (n + 1)) P := by
  have hdir := TauCeti.Probability.hasLaw_tupleSpacings_orderStatistics_iid_uniformMeasure
    hindep hlaw
  have hmeas : AEMeasurable (EuclideanSpace.equiv (Fin (n + 1)) ℝ)
      (TauCeti.Probability.dirichletMeasure (fun _ : Fin (n + 1) ↦ 1)) :=
    (EuclideanSpace.equiv (Fin (n + 1)) ℝ).continuous.measurable.aemeasurable
  have heq : HasLaw ((EuclideanSpace.equiv (Fin (n + 1)) ℝ) ∘ fun ω ↦
      (EuclideanSpace.equiv (Fin (n + 1)) ℝ).symm
        (TauCeti.tupleSpacings 0 1 (fun i ↦ TauCeti.orderStatistic i (fun j ↦ U j ω))))
      (uniformSpacingsLaw (n + 1)) P := by
    rw [uniformSpacingsLaw_def]
    exact (hasLaw_map hmeas).comp hdir
  simpa only [Function.comp_def, ContinuousLinearEquiv.apply_symm_apply] using heq

/-- Spacings of `ℓ - 1` i.i.d. `Uniform(0, 1)` random variables have law `uniformSpacingsLaw ℓ`
for every `ℓ ≥ 1`. -/
theorem hasLaw_uniformSpacings_of_iid_uniform {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {ℓ : ℕ} (hℓ : 1 ≤ ℓ) {U : Fin (ℓ - 1) → Ω → ℝ} (hindep : iIndepFun U P)
    (hlaw : ∀ j, HasLaw (U j) (TauCeti.Probability.uniformMeasure 0 1) P) :
    HasLaw (fun ω (i : Fin ℓ) ↦ TauCeti.tupleSpacings 0 1
      (fun k ↦ TauCeti.orderStatistic k (fun j ↦ U j ω))
      (i.cast (Nat.sub_add_cancel hℓ).symm)) (uniformSpacingsLaw ℓ) P := by
  cases ℓ with
  | zero => exact absurd hℓ (by omega)
  | succ n =>
    exact (hasLaw_uniformSpacings_of_iid_uniform_succ hindep hlaw).congr
      (.of_forall fun ω ↦ by ext i; simp)

/-- Normalizing `ℓ ≥ 1` i.i.d. `Exp(1)` random variables by their sum produces a vector with law
`uniformSpacingsLaw ℓ`. -/
theorem hasLaw_normalized_exp_eq_uniformSpacingsLaw {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {ℓ : ℕ} (hℓ : 1 ≤ ℓ) {W : Fin ℓ → Ω → ℝ} (hindep : iIndepFun W P)
    (hlaw : ∀ j, HasLaw (W j) (expMeasure 1) P) :
    HasLaw (fun ω j ↦ W j ω / ∑ i, W i ω) (uniformSpacingsLaw ℓ) P := by
  have : Nonempty (Fin ℓ) := ⟨⟨0, hℓ⟩⟩
  have hgamma : ∀ j, HasLaw (W j) (gammaMeasure 1 1) P := fun j ↦ hlaw j
  have hdir := TauCeti.Probability.hasLaw_dirichletNormalize_gammaMeasure_of_iIndepFun
    (fun _ ↦ zero_lt_one) one_pos hindep hgamma
  have heq : HasLaw ((EuclideanSpace.equiv (Fin ℓ) ℝ) ∘ fun ω ↦
      TauCeti.Probability.dirichletNormalize (fun i ↦ W i ω)) (uniformSpacingsLaw ℓ) P := by
    rw [uniformSpacingsLaw_def]
    exact (hasLaw_map
      (EuclideanSpace.equiv (Fin ℓ) ℝ).continuous.measurable.aemeasurable).comp hdir
  refine heq.congr (.of_forall fun ω ↦ ?_)
  ext j
  exact (TauCeti.Probability.dirichletNormalize_apply (fun i ↦ W i ω) j).symm

/-- Maximum spacing `L_ℓ^+ = max_j v_j` (totalized to `0` when `ℓ = 0`). -/
def maxSpacing {ℓ : ℕ} (v : Fin ℓ → ℝ) : ℝ :=
  if h : 0 < ℓ then Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, h⟩⟩) v else 0

/-- Definitional expansion of `maxSpacing`. -/
theorem maxSpacing_def {ℓ : ℕ} (v : Fin ℓ → ℝ) :
    maxSpacing v =
      if h : 0 < ℓ then Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, h⟩⟩) v else 0 := by
  rfl

/-- Evaluation of `maxSpacing` for `0 < ℓ`. -/
@[simp]
theorem maxSpacing_of_pos {ℓ : ℕ} (hℓ : 0 < ℓ) (v : Fin ℓ → ℝ) :
    maxSpacing v = Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hℓ⟩⟩) v := by
  rw [maxSpacing_def]
  split_ifs
  rfl

/-- At `ℓ = 0`, `maxSpacing` is `0`. -/
@[simp]
theorem maxSpacing_zero (v : Fin 0 → ℝ) : maxSpacing v = 0 := by
  rw [maxSpacing_def]
  split_ifs with h
  · exact absurd h (lt_irrefl 0)
  · rfl

/-- Upper-bound characterization of `maxSpacing` for `0 < ℓ`. -/
theorem maxSpacing_le_iff {ℓ : ℕ} (hℓ : 0 < ℓ) {v : Fin ℓ → ℝ} {t : ℝ} :
    maxSpacing v ≤ t ↔ ∀ j, v j ≤ t := by
  rw [maxSpacing_of_pos hℓ, Finset.sup'_le_iff]
  simp only [Finset.mem_univ, forall_true_left]

/-- Lower-bound characterization of `maxSpacing` for `0 < ℓ`. -/
theorem le_maxSpacing_iff {ℓ : ℕ} (hℓ : 0 < ℓ) {v : Fin ℓ → ℝ} {t : ℝ} :
    t ≤ maxSpacing v ↔ ∃ j, t ≤ v j := by
  rw [maxSpacing_of_pos hℓ, Finset.le_sup'_iff]
  simp only [Finset.mem_univ, true_and]

/-- Every coordinate is bounded above by `maxSpacing`. -/
theorem le_maxSpacing {ℓ : ℕ} (v : Fin ℓ → ℝ) (j : Fin ℓ) : v j ≤ maxSpacing v := by
  rw [maxSpacing_of_pos j.pos]
  exact Finset.le_sup' v (Finset.mem_univ j)

/-- Sum of squared spacings `U_ℓ = ∑_j v_j ^ 2`. -/
def sumSqSpacing {ℓ : ℕ} (v : Fin ℓ → ℝ) : ℝ := ∑ j : Fin ℓ, (v j) ^ 2

/-- Definitional expansion of `sumSqSpacing`. -/
theorem sumSqSpacing_def {ℓ : ℕ} (v : Fin ℓ → ℝ) :
    sumSqSpacing v = ∑ j : Fin ℓ, (v j) ^ 2 := by rfl

/-- `sumSqSpacing` is nonnegative. -/
theorem sumSqSpacing_nonneg {ℓ : ℕ} (v : Fin ℓ → ℝ) : 0 ≤ sumSqSpacing v := by
  rw [sumSqSpacing_def]
  exact Finset.sum_nonneg fun j _ ↦ sq_nonneg (v j)

/-- `maxSpacing` is measurable. -/
@[fun_prop]
theorem measurable_maxSpacing {ℓ : ℕ} : Measurable (maxSpacing (ℓ := ℓ)) := by
  by_cases hℓ : 0 < ℓ
  · have hne : (Finset.univ : Finset (Fin ℓ)).Nonempty := ⟨⟨0, hℓ⟩, Finset.mem_univ _⟩
    have hfun : (maxSpacing (ℓ := ℓ)) = Finset.univ.sup' hne fun j (v : Fin ℓ → ℝ) ↦ v j := by
      ext v; rw [maxSpacing_of_pos hℓ v, Finset.sup'_apply]
    rw [hfun]
    exact Finset.measurable_sup' hne fun j _ ↦ measurable_pi_apply j
  · have hℓ0 : ℓ = 0 := Nat.eq_zero_of_not_pos hℓ
    subst hℓ0
    have hfun : (maxSpacing (ℓ := 0)) = fun _ ↦ 0 := by ext v; exact maxSpacing_zero v
    rw [hfun]
    exact measurable_const

/-- `sumSqSpacing` is measurable. -/
@[fun_prop]
theorem measurable_sumSqSpacing {ℓ : ℕ} : Measurable (sumSqSpacing (ℓ := ℓ)) := by
  have hfun : (sumSqSpacing (ℓ := ℓ)) = fun v ↦ ∑ j : Fin ℓ, (v j) ^ 2 :=
    funext sumSqSpacing_def
  rw [hfun]
  exact Finset.measurable_sum _ fun j _ ↦ (measurable_pi_apply j).pow_const 2

/-- Every spacing coordinate is almost surely strictly positive under `uniformSpacingsLaw ℓ`. -/
theorem ae_pos_uniformSpacingsLaw {ℓ : ℕ} :
    ∀ᵐ v ∂uniformSpacingsLaw ℓ, ∀ j, 0 < v j := by
  rw [uniformSpacingsLaw_def]
  refine (ae_map_iff (EuclideanSpace.equiv (Fin ℓ) ℝ).continuous.measurable.aemeasurable
    ?_).2 TauCeti.Probability.ae_pos_dirichletMeasure
  have hset : {v : Fin ℓ → ℝ | ∀ j, 0 < v j} = ⋂ j : Fin ℓ, {v : Fin ℓ → ℝ | 0 < v j} := by
    ext v; simp
  rw [hset]
  exact MeasurableSet.iInter fun j ↦ measurableSet_lt measurable_const (measurable_pi_apply j)

/-- The spacings sum to `1` almost surely under `uniformSpacingsLaw ℓ`. -/
theorem ae_sum_eq_one_uniformSpacingsLaw {ℓ : ℕ} :
    ∀ᵐ v ∂uniformSpacingsLaw ℓ, ∑ j, v j = 1 := by
  rw [uniformSpacingsLaw_def]
  refine (ae_map_iff (EuclideanSpace.equiv (Fin ℓ) ℝ).continuous.measurable.aemeasurable
    ?_).2 TauCeti.Probability.ae_sum_eq_one_dirichletMeasure
  exact measurableSet_eq_fun (Finset.measurable_sum _ fun j _ ↦ measurable_pi_apply j)
    measurable_const

/-- If `ℓ ≥ 1` and `∑ j, v j = 1`, then `(ℓ : ℝ)⁻¹ ≤ maxSpacing v`. -/
theorem inv_le_maxSpacing_of_sum_eq_one {ℓ : ℕ} (hℓ : 1 ≤ ℓ) {v : Fin ℓ → ℝ}
    (hv : ∑ j, v j = 1) : (ℓ : ℝ)⁻¹ ≤ maxSpacing v := by
  have hℓ_pos : (0 : ℝ) < ℓ := by exact_mod_cast hℓ
  have hsum : 1 ≤ maxSpacing v * (ℓ : ℝ) := by
    calc (1 : ℝ) = ∑ j : Fin ℓ, v j := hv.symm
      _ ≤ ∑ _j : Fin ℓ, maxSpacing v := Finset.sum_le_sum fun j _ ↦ le_maxSpacing v j
      _ = maxSpacing v * (ℓ : ℝ) := by simp [Finset.sum_const, mul_comm]
  exact (inv_le_iff_one_le_mul₀ hℓ_pos).mpr hsum

/-- Under `uniformSpacingsLaw ℓ` (`ℓ ≥ 1`), `maxSpacing v ≥ ℓ⁻¹` almost surely. -/
theorem ae_inv_le_maxSpacing_uniformSpacingsLaw {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    ∀ᵐ v ∂uniformSpacingsLaw ℓ, (ℓ : ℝ)⁻¹ ≤ maxSpacing v :=
  ae_sum_eq_one_uniformSpacingsLaw.mono fun _ hv ↦ inv_le_maxSpacing_of_sum_eq_one hℓ hv

/-- Under `uniformSpacingsLaw ℓ`, `1 ≤ ℓ * sumSqSpacing v` almost surely. -/
theorem ae_one_le_mul_sumSqSpacing_uniformSpacingsLaw {ℓ : ℕ} :
    ∀ᵐ v ∂uniformSpacingsLaw ℓ, 1 ≤ (ℓ : ℝ) * sumSqSpacing v := by
  filter_upwards [ae_sum_eq_one_uniformSpacingsLaw (ℓ := ℓ)] with v hv
  have hcs := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin ℓ))) (f := v)
  rw [hv, one_pow, Finset.card_univ, Fintype.card_fin] at hcs
  simpa only [sumSqSpacing_def] using hcs

/-! ### Feller simplex integral formulas (Eqs. `(A)`, `(B)`, `(C)`) -/

private lemma restrict_pi_Icc_eq_Ioc {ℓ : ℕ} :
    (volume : Measure (Fin ℓ → ℝ)).restrict (Set.univ.pi fun _ : Fin ℓ ↦ Set.Icc (0 : ℝ) 1) =
      (volume : Measure (Fin ℓ → ℝ)).restrict (Set.univ.pi fun _ : Fin ℓ ↦ Set.Ioc (0 : ℝ) 1) := by
  refine Measure.restrict_congr_set ?_
  have hsub : (Set.univ.pi fun _ : Fin ℓ ↦ Set.Ioc (0 : ℝ) 1) ⊆
      (Set.univ.pi fun _ : Fin ℓ ↦ Set.Icc (0 : ℝ) 1) :=
    Set.pi_mono fun _ _ ↦ Set.Ioc_subset_Icc_self
  have hdiff : ((Set.univ.pi fun _ : Fin ℓ ↦ Set.Icc (0 : ℝ) 1) \
      (Set.univ.pi fun _ : Fin ℓ ↦ Set.Ioc (0 : ℝ) 1)) ⊆
      ⋃ i : Fin ℓ, (Function.eval i ⁻¹' ({0} : Set ℝ)) := by
    intro x hx
    simp only [Set.mem_sdiff, Set.mem_pi, Set.mem_univ, true_implies, Set.mem_Icc, Set.mem_Ioc,
      not_forall, not_and] at hx
    obtain ⟨i, hi⟩ := hx.2
    exact Set.mem_iUnion.mpr ⟨i, Set.mem_singleton_iff.mpr
      (le_antisymm (not_lt.mp fun hpos ↦ hi hpos (hx.1 i).2) (hx.1 i).1)⟩
  have hnull : (volume : Measure (Fin ℓ → ℝ))
      ((Set.univ.pi fun _ : Fin ℓ ↦ Set.Icc (0 : ℝ) 1) \
        (Set.univ.pi fun _ : Fin ℓ ↦ Set.Ioc (0 : ℝ) 1)) = 0 := by
    refine measure_mono_null hdiff (measure_iUnion_null fun i ↦ ?_)
    have hsplit := TauCeti.measurePreserving_piSplitAt (fun _ : Fin ℓ ↦ (volume : Measure ℝ)) i
    have hpre : Function.eval i ⁻¹' ({0} : Set ℝ) =
        (Equiv.piSplitAt i fun _ : Fin ℓ ↦ ℝ) ⁻¹' (({0} : Set ℝ) ×ˢ Set.univ) := by
      ext x; simp [Equiv.piSplitAt_apply]
    rw [volume_pi, hpre, hsplit.measure_preimage
      ((MeasurableSet.singleton 0).prod MeasurableSet.univ).nullMeasurableSet,
      Measure.prod_prod, Real.volume_singleton, zero_mul]
  have hemp : (Set.univ.pi fun _ : Fin ℓ ↦ Set.Ioc (0 : ℝ) 1) \
      (Set.univ.pi fun _ : Fin ℓ ↦ Set.Icc (0 : ℝ) 1) = ∅ := Set.sdiff_eq_empty.mpr hsub
  exact (ae_eq_set.mpr ⟨by rw [hemp, measure_empty], hnull⟩).symm

private lemma dirichletChartPDF_ones_of_mem {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (i₀ : Fin ℓ)
    {y : {i : Fin ℓ // i ≠ i₀} → ℝ} (hy : y ∈ TauCeti.Probability.dirichletChartRegion i₀) :
    TauCeti.Probability.dirichletChartPDF (fun _ : Fin ℓ ↦ 1) i₀ y =
      ((ℓ - 1).factorial : ℝ≥0∞) := by
  have hsum : (∑ _i : Fin ℓ, (1 : ℝ)) = ℓ := by simp
  have hprodΓ : (∏ _i : Fin ℓ, Real.Gamma (1 : ℝ)) = 1 := by simp
  have hΓ : Real.Gamma (ℓ : ℝ) = ((ℓ - 1).factorial : ℝ) := by
    have hℓeq : (ℓ : ℝ) = ((ℓ - 1 : ℕ) : ℝ) + 1 := by
      rw [← Nat.cast_add_one, Nat.sub_add_cancel hℓ]
    rw [hℓeq, Real.Gamma_nat_eq_factorial]
  rw [TauCeti.Probability.dirichletChartPDF_of_mem _ hy, hsum, hprodΓ, div_one, hΓ]
  simp

/-- **Feller simplex integral formula (Eq. `(A)`)**, in `ℝ≥0∞`: integrating a measurable function
of `(∑ x_j, x / ∑ x)` over the unit cube `[0, 1]^ℓ` reduces to integrating against the total
sum `s ∈ (0, ℓ)` with weight `s ^ (ℓ - 1) / (ℓ - 1)!` and the uniform spacings law truncated to
`maxSpacing v ≤ s⁻¹`. -/
theorem lintegral_cube_comp_sum_normalize_eq {ℓ : ℕ} (hℓ : 1 ≤ ℓ)
    {h : ℝ → (Fin ℓ → ℝ) → ℝ≥0∞} (hh : Measurable (fun p : ℝ × (Fin ℓ → ℝ) ↦ h p.1 p.2)) :
    ∫⁻ x in Set.univ.pi (fun _ : Fin ℓ ↦ Set.Icc (0 : ℝ) 1),
      h (∑ j, x j) (fun j ↦ x j / ∑ i, x i) =
    ((ℓ - 1).factorial : ℝ≥0∞)⁻¹ *
      ∫⁻ s in Set.Ioo (0 : ℝ) (ℓ : ℝ), ENNReal.ofReal (s ^ (ℓ - 1)) *
        ∫⁻ v, (if maxSpacing v ≤ s⁻¹ then h s v else 0) ∂(uniformSpacingsLaw ℓ) := by
  classical
  let i₀ : Fin ℓ := ⟨0, hℓ⟩
  have hcard : Fintype.card {i : Fin ℓ // i ≠ i₀} = ℓ - 1 := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]
  let splitME : (Fin ℓ → ℝ) ≃ᵐ (ℝ × ({i : Fin ℓ // i ≠ i₀} → ℝ)) :=
    { toEquiv := Equiv.piSplitAt i₀ (fun _ : Fin ℓ ↦ ℝ)
      measurable_toFun := (measurable_pi_apply i₀).prodMk
        (measurable_pi_iff.mpr fun j ↦ measurable_pi_apply j.1)
      measurable_invFun := measurable_pi_iff.mpr fun i ↦ by
        by_cases hi : i = i₀
        · subst hi
          convert measurable_fst using 1; ext z; simp [Equiv.piSplitAt_symm_apply]
        · convert (measurable_pi_apply (⟨i, hi⟩ : {k : Fin ℓ // k ≠ i₀})).comp measurable_snd
            using 1
          ext z; simp [Equiv.piSplitAt_symm_apply, hi] }
  have hsplit_symm_eq (z : ℝ × ({i : Fin ℓ // i ≠ i₀} → ℝ)) (i : Fin ℓ) :
      (splitME.symm z) i = (Equiv.piSplitAt i₀ fun _ : Fin ℓ ↦ ℝ).symm z i := rfl
  have hsplit_mp : MeasurePreserving splitME (volume : Measure (Fin ℓ → ℝ))
      (volume : Measure (ℝ × ({i : Fin ℓ // i ≠ i₀} → ℝ))) := by
    have h := TauCeti.measurePreserving_piSplitAt (fun _ : Fin ℓ ↦ (volume : Measure ℝ)) i₀
    refine ⟨splitME.measurable, ?_⟩
    calc (volume : Measure (Fin ℓ → ℝ)).map splitME
        = (Measure.pi fun _ : Fin ℓ ↦ (volume : Measure ℝ)).map
            (Equiv.piSplitAt i₀ fun _ : Fin ℓ ↦ ℝ) := rfl
      _ = (volume : Measure ℝ).prod
            (Measure.pi fun _ : {i : Fin ℓ // i ≠ i₀} ↦ volume) := h.map_eq
      _ = volume := by rw [← volume_pi, ← Measure.volume_eq_prod]
  have hsplit_symm : MeasurePreserving splitME.symm
      (volume : Measure (ℝ × ({i : Fin ℓ // i ≠ i₀} → ℝ))) (volume : Measure (Fin ℓ → ℝ)) :=
    hsplit_mp.symm splitME
  let F : (ℝ × ({i : Fin ℓ // i ≠ i₀} → ℝ)) → ℝ≥0∞ := fun z ↦
    if z.1 ≤ 1 ∧ ∀ j, z.2 j ≤ 1 then
      h (z.1 + ∑ j, z.2 j) (fun i ↦ TauCeti.Probability.dirichletChart i₀
        (TauCeti.Probability.dirichletChartCoords i₀ z).2 i)
    else 0
  have hF_meas : Measurable F := by
    have h1 : MeasurableSet {z : ℝ × ({i : Fin ℓ // i ≠ i₀} → ℝ) | z.1 ≤ 1} :=
      measurableSet_le measurable_fst measurable_const
    have h2 : MeasurableSet {z : ℝ × ({i : Fin ℓ // i ≠ i₀} → ℝ) | ∀ j, z.2 j ≤ 1} := by
      have hc : {z : ℝ × ({i : Fin ℓ // i ≠ i₀} → ℝ) | ∀ j, z.2 j ≤ 1} =
          ⋂ j, {z : ℝ × ({i : Fin ℓ // i ≠ i₀} → ℝ) | z.2 j ≤ 1} := by ext z; simp
      rw [hc]
      exact MeasurableSet.iInter fun j ↦
        measurableSet_le ((measurable_pi_apply j).comp measurable_snd) measurable_const
    have hsum_m : Measurable fun z : ℝ × ({i : Fin ℓ // i ≠ i₀} → ℝ) ↦ z.1 + ∑ j, z.2 j :=
      measurable_fst.add (Finset.measurable_sum _ fun j _ ↦
        (measurable_pi_apply j).comp measurable_snd)
    have hchart_m : Measurable fun z : ℝ × ({i : Fin ℓ // i ≠ i₀} → ℝ) ↦ fun i : Fin ℓ ↦
        TauCeti.Probability.dirichletChart i₀
          (TauCeti.Probability.dirichletChartCoords i₀ z).2 i :=
      (EuclideanSpace.equiv (Fin ℓ) ℝ).continuous.measurable.comp
        (TauCeti.Probability.measurable_dirichletChart.comp
          (measurable_snd.comp (TauCeti.Probability.measurable_dirichletChartCoords i₀)))
    exact Measurable.ite (h1.inter h2) (hh.comp (hsum_m.prodMk hchart_m)) measurable_const
  have hQ₁ : (∫⁻ x in Set.univ.pi (fun _ : Fin ℓ ↦ Set.Icc (0 : ℝ) 1),
      h (∑ j, x j) (fun j ↦ x j / ∑ i, x i)) =
      ∫⁻ z in TauCeti.Probability.dirichletUnchartTarget i₀, F z := by
    rw [restrict_pi_Icc_eq_Ioc]
    have hmeas_lhs : Measurable fun x : Fin ℓ → ℝ ↦
        h (∑ j, x j) (fun j ↦ x j / ∑ i, x i) := by
      have hs : Measurable fun x : Fin ℓ → ℝ ↦ ∑ j, x j :=
        Finset.measurable_sum _ fun j _ ↦ measurable_pi_apply j
      exact hh.comp (hs.prodMk (measurable_pi_iff.mpr fun j ↦ (measurable_pi_apply j).div hs))
    let Q₁ : Set (Fin ℓ → ℝ) := Set.univ.pi fun _ : Fin ℓ ↦ Set.Ioc (0 : ℝ) 1
    have hQ₁_meas : MeasurableSet Q₁ := MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioc
    rw [← lintegral_indicator hQ₁_meas, ← hsplit_symm.lintegral_comp
      (hmeas_lhs.indicator hQ₁_meas),
      ← lintegral_indicator (TauCeti.Probability.measurableSet_dirichletUnchartTarget i₀)]
    refine lintegral_congr fun z ↦ ?_
    by_cases hz : z ∈ TauCeti.Probability.dirichletUnchartTarget i₀
    · rw [Set.indicator_of_mem hz]
      have hz' := TauCeti.Probability.mem_dirichletUnchartTarget_iff.mp hz
      have hz_mem : splitME.symm z ∈ Q₁ ↔ z.1 ≤ 1 ∧ ∀ j, z.2 j ≤ 1 := by
        simp only [Q₁, Set.mem_pi, Set.mem_univ, true_implies, Set.mem_Ioc, hsplit_symm_eq]
        constructor
        · exact fun hm ↦ ⟨by simpa [Equiv.piSplitAt_symm_apply] using (hm i₀).2,
            fun j ↦ by simpa [Equiv.piSplitAt_symm_apply, j.2] using (hm j.1).2⟩
        · intro hle i
          by_cases hi : i = i₀
          · subst hi; simpa [Equiv.piSplitAt_symm_apply] using ⟨hz'.1, hle.1⟩
          · simpa [Equiv.piSplitAt_symm_apply, hi] using ⟨hz'.2 ⟨i, hi⟩, hle.2 ⟨i, hi⟩⟩
      by_cases hle : z.1 ≤ 1 ∧ ∀ j, z.2 j ≤ 1
      · rw [Set.indicator_of_mem (hz_mem.mpr hle)]
        dsimp only [F]
        rw [ite_eq_left_iff.mpr fun hnot ↦ absurd hle hnot]
        have hsum_eq : (∑ j, (splitME.symm z) j) = z.1 + ∑ j, z.2 j := by
          rw [Fintype.sum_eq_add_sum_subtype_ne (fun i ↦ (splitME.symm z) i) i₀]
          have h0 : (splitME.symm z) i₀ = z.1 := by
            simp [hsplit_symm_eq, Equiv.piSplitAt_symm_apply]
          have h1 : (∑ j : {i : Fin ℓ // i ≠ i₀}, (splitME.symm z) j.1) = ∑ j, z.2 j :=
            Finset.sum_congr rfl fun j _ ↦ by
              simp [hsplit_symm_eq, Equiv.piSplitAt_symm_apply, j.2]
          rw [h0, h1]
        have hsum_pos : 0 < ∑ i, (splitME.symm z) i :=
          hsum_eq ▸ add_pos_of_pos_of_nonneg hz'.1 (Finset.sum_nonneg fun j _ ↦ (hz'.2 j).le)
        have hnorm : (fun j ↦ (splitME.symm z) j / ∑ i, (splitME.symm z) i) =
            fun i ↦ TauCeti.Probability.dirichletChart i₀
              (TauCeti.Probability.dirichletChartCoords i₀ z).2 i := by
          have hdn := TauCeti.Probability.dirichletNormalize_eq_dirichletChart i₀ hsum_pos.ne'
          ext i
          have hdi := congrArg (fun p : EuclideanSpace ℝ (Fin ℓ) ↦ p i) hdn
          simp only [TauCeti.Probability.dirichletNormalize_apply] at hdi
          have hz_eq : ((splitME.symm z) i₀,
              fun j : {k : Fin ℓ // k ≠ i₀} ↦ (splitME.symm z) j.1) = z :=
            Prod.ext (by simp [hsplit_symm_eq, Equiv.piSplitAt_symm_apply])
              (funext fun j ↦ by simp [hsplit_symm_eq, Equiv.piSplitAt_symm_apply, j.2])
          rw [hz_eq] at hdi
          exact hdi
        rw [hnorm, hsum_eq]
      · rw [Set.indicator_of_notMem (mt hz_mem.mp hle)]
        dsimp only [F]
        rw [ite_eq_right_iff.mpr fun hpos ↦ absurd hpos hle]
    · rw [Set.indicator_of_notMem hz, Set.indicator_of_notMem]
      intro hmem
      apply hz
      rw [TauCeti.Probability.mem_dirichletUnchartTarget_iff]
      refine ⟨?_, fun j ↦ ?_⟩
      · simpa [hsplit_symm_eq, Equiv.piSplitAt_symm_apply] using (hmem i₀ (Set.mem_univ _)).1
      · simpa [hsplit_symm_eq, Equiv.piSplitAt_symm_apply, j.2] using
          (hmem j.1 (Set.mem_univ _)).1
  rw [hQ₁, ← TauCeti.Probability.map_dirichletUnchart_withDensity i₀,
    lintegral_map hF_meas (TauCeti.Probability.measurable_dirichletUnchart i₀)]
  have hjac_meas : Measurable fun z : ℝ × ({i : Fin ℓ // i ≠ i₀} → ℝ) ↦
      ENNReal.ofReal (z.1 ^ Fintype.card {i : Fin ℓ // i ≠ i₀}) :=
    ENNReal.measurable_ofReal.comp (measurable_fst.pow_const _)
  have hw_eq := lintegral_withDensity_eq_lintegral_mul
    (volume.restrict (TauCeti.Probability.dirichletUnchartSource i₀)) hjac_meas
    (hF_meas.comp (TauCeti.Probability.measurable_dirichletUnchart i₀))
  dsimp only [Function.comp_def, Pi.mul_apply] at hw_eq
  rw [hw_eq]
  have hsrc_eq :
      (∫⁻ w in TauCeti.Probability.dirichletUnchartSource i₀,
        ENNReal.ofReal (w.1 ^ Fintype.card {i : Fin ℓ // i ≠ i₀}) *
          F (TauCeti.Probability.dirichletUnchart i₀ w)) =
      ∫⁻ s in Set.Ioi (0 : ℝ), ENNReal.ofReal (s ^ (ℓ - 1)) *
        ∫⁻ y in TauCeti.Probability.dirichletChartRegion i₀,
          (if maxSpacing (fun i ↦ TauCeti.Probability.dirichletChart i₀ y i) ≤ s⁻¹ then
            h s (fun i ↦ TauCeti.Probability.dirichletChart i₀ y i) else 0) := by
    have hsrc_set : TauCeti.Probability.dirichletUnchartSource i₀ =
        Set.Ioi (0 : ℝ) ×ˢ TauCeti.Probability.dirichletChartRegion i₀ := by
      ext w
      rw [TauCeti.Probability.mem_dirichletUnchartSource_iff, Set.mem_prod, Set.mem_Ioi,
        TauCeti.Probability.mem_dirichletChartRegion_iff]
    have hprod_eq : (volume.restrict (TauCeti.Probability.dirichletUnchartSource i₀)) =
        (volume.restrict (Set.Ioi (0 : ℝ))).prod
          (volume.restrict (TauCeti.Probability.dirichletChartRegion i₀)) := by
      rw [hsrc_set, Measure.volume_eq_prod, Measure.prod_restrict]
    rw [hprod_eq, lintegral_prod]
    · refine setLIntegral_congr_fun measurableSet_Ioi fun s hs ↦ ?_
      rw [← lintegral_const_mul]
      · refine setLIntegral_congr_fun
          (TauCeti.Probability.measurableSet_dirichletChartRegion i₀) fun y hy ↦ ?_
        have hws : (s, y) ∈ TauCeti.Probability.dirichletUnchartSource i₀ := by
          rw [hsrc_set]; exact ⟨hs, hy⟩
        have hsum_sy : (TauCeti.Probability.dirichletUnchart i₀ (s, y)).1 +
            ∑ j, (TauCeti.Probability.dirichletUnchart i₀ (s, y)).2 j = s := by
          simp only [TauCeti.Probability.dirichletUnchart_fst,
            TauCeti.Probability.dirichletUnchart_snd_apply, ← Finset.mul_sum]
          ring
        have hle_inv (c : ℝ) : s * c ≤ 1 ↔ c ≤ s⁻¹ := by
          rw [← le_div_iff₀' hs, one_div]
        have hcond_eq : ((TauCeti.Probability.dirichletUnchart i₀ (s, y)).1 ≤ 1 ∧
            ∀ j, (TauCeti.Probability.dirichletUnchart i₀ (s, y)).2 j ≤ 1) ↔
            maxSpacing (fun i ↦ TauCeti.Probability.dirichletChart i₀ y i) ≤ s⁻¹ := by
          rw [maxSpacing_le_iff hℓ]
          simp only [TauCeti.Probability.dirichletUnchart_fst,
            TauCeti.Probability.dirichletUnchart_snd_apply]
          constructor
          · rintro ⟨hi₀, hj⟩ i
            by_cases hi : i = i₀
            · subst hi
              rw [TauCeti.Probability.dirichletChart_apply_self]
              exact (hle_inv _).mp hi₀
            · rw [TauCeti.Probability.dirichletChart_apply_of_ne i₀ y hi]
              exact (hle_inv _).mp (hj ⟨i, hi⟩)
          · intro hall
            refine ⟨(hle_inv _).mpr ?_, fun j ↦ (hle_inv _).mpr ?_⟩
            · have h0 := hall i₀
              rwa [TauCeti.Probability.dirichletChart_apply_self] at h0
            · have hj := hall j.1
              rwa [TauCeti.Probability.dirichletChart_apply_of_ne i₀ y j.2] at hj
        rw [hcard]
        congr 1
        dsimp only [F]
        simp only [hcond_eq, hsum_sy,
          TauCeti.Probability.dirichletChartCoords_dirichletUnchart hws]
      · refine Measurable.ite (measurableSet_le (measurable_maxSpacing.comp
          ((EuclideanSpace.equiv (Fin ℓ) ℝ).continuous.measurable.comp
            TauCeti.Probability.measurable_dirichletChart)) measurable_const)
          (hh.comp (measurable_const.prodMk
            ((EuclideanSpace.equiv (Fin ℓ) ℝ).continuous.measurable.comp
              TauCeti.Probability.measurable_dirichletChart))) measurable_const
    · exact (hjac_meas.mul (hF_meas.comp
        (TauCeti.Probability.measurable_dirichletUnchart i₀))).aemeasurable
  rw [hsrc_eq]
  have hinner (s : ℝ) :
      (∫⁻ y in TauCeti.Probability.dirichletChartRegion i₀,
        (if maxSpacing (fun i ↦ TauCeti.Probability.dirichletChart i₀ y i) ≤ s⁻¹ then
          h s (fun i ↦ TauCeti.Probability.dirichletChart i₀ y i) else 0)) =
      ((ℓ - 1).factorial : ℝ≥0∞)⁻¹ *
        ∫⁻ v, (if maxSpacing v ≤ s⁻¹ then h s v else 0) ∂(uniformSpacingsLaw ℓ) := by
    have hfac_ne_zero : ((ℓ - 1).factorial : ℝ≥0∞) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (ℓ - 1))
    have hm_inner : Measurable fun v : Fin ℓ → ℝ ↦ if maxSpacing v ≤ s⁻¹ then h s v else 0 :=
      Measurable.ite (measurableSet_le measurable_maxSpacing measurable_const)
        (hh.comp (measurable_const.prodMk measurable_id)) measurable_const
    let chartMap : ({i : Fin ℓ // i ≠ i₀} → ℝ) → (Fin ℓ → ℝ) :=
      fun y i ↦ TauCeti.Probability.dirichletChart i₀ y i
    have hm_chartMap : Measurable chartMap :=
      (EuclideanSpace.equiv (Fin ℓ) ℝ).continuous.measurable.comp
        TauCeti.Probability.measurable_dirichletChart
    have hchart_law : (uniformSpacingsLaw ℓ) =
        ((volume : Measure ({i : Fin ℓ // i ≠ i₀} → ℝ)).withDensity
          (TauCeti.Probability.dirichletChartPDF (fun _ : Fin ℓ ↦ 1) i₀)).map chartMap := by
      rw [uniformSpacingsLaw_def,
        TauCeti.Probability.dirichletMeasure_eq_map_withDensity_dirichletChartPDF
          (fun _ ↦ zero_lt_one) i₀,
        Measure.map_map (EuclideanSpace.equiv (Fin ℓ) ℝ).continuous.measurable
          TauCeti.Probability.measurable_dirichletChart]
      rfl
    have hwd := lintegral_withDensity_eq_lintegral_mul
      (volume : Measure ({i : Fin ℓ // i ≠ i₀} → ℝ))
      (TauCeti.Probability.measurable_dirichletChartPDF (fun _ : Fin ℓ ↦ 1) i₀)
      (hm_inner.comp hm_chartMap)
    dsimp only [Function.comp_def, Pi.mul_apply, chartMap] at hwd
    rw [hchart_law, lintegral_map hm_inner hm_chartMap]
    dsimp only [chartMap]
    rw [hwd, ← lintegral_indicator (TauCeti.Probability.measurableSet_dirichletChartRegion i₀)]
    have hcongr : (fun y : {i : Fin ℓ // i ≠ i₀} → ℝ ↦
        TauCeti.Probability.dirichletChartPDF (fun _ : Fin ℓ ↦ 1) i₀ y *
          (if maxSpacing (fun i ↦ TauCeti.Probability.dirichletChart i₀ y i) ≤ s⁻¹ then
            h s (fun i ↦ TauCeti.Probability.dirichletChart i₀ y i) else 0)) =
        fun y ↦ ((ℓ - 1).factorial : ℝ≥0∞) *
          (TauCeti.Probability.dirichletChartRegion i₀).indicator
            (fun y ↦ if maxSpacing (fun i ↦ TauCeti.Probability.dirichletChart i₀ y i) ≤ s⁻¹
              then h s (fun i ↦ TauCeti.Probability.dirichletChart i₀ y i) else 0) y := by
      ext y
      by_cases hy : y ∈ TauCeti.Probability.dirichletChartRegion i₀
      · rw [dirichletChartPDF_ones_of_mem hℓ i₀ hy, Set.indicator_of_mem hy]
      · rw [TauCeti.Probability.dirichletChartPDF_of_notMem _ hy, Set.indicator_of_notMem hy,
          zero_mul, mul_zero]
    have hm_ind : Measurable ((TauCeti.Probability.dirichletChartRegion i₀).indicator
        (fun y ↦ if maxSpacing (fun i ↦ TauCeti.Probability.dirichletChart i₀ y i) ≤ s⁻¹
          then h s (fun i ↦ TauCeti.Probability.dirichletChart i₀ y i) else 0)) :=
      (hm_inner.comp hm_chartMap).indicator
        (TauCeti.Probability.measurableSet_dirichletChartRegion i₀)
    rw [hcongr, lintegral_const_mul _ hm_ind,
      ← mul_assoc, ENNReal.inv_mul_cancel hfac_ne_zero (ENNReal.natCast_ne_top _), one_mul]
  simp_rw [hinner]
  have hm_outer : Measurable fun s : ℝ ↦ ENNReal.ofReal (s ^ (ℓ - 1)) *
      ∫⁻ v, (if maxSpacing v ≤ s⁻¹ then h s v else 0) ∂(uniformSpacingsLaw ℓ) := by
    have _ := isProbabilityMeasure_uniformSpacingsLaw hℓ
    exact (ENNReal.measurable_ofReal.comp (measurable_id.pow_const _)).mul
      (Measurable.lintegral_prod_right' (f := fun p : ℝ × (Fin ℓ → ℝ) ↦
        if maxSpacing p.2 ≤ p.1⁻¹ then h p.1 p.2 else 0)
        (Measurable.ite (measurableSet_le (measurable_maxSpacing.comp measurable_snd)
          measurable_fst.inv) hh measurable_const))
  have hpull : (∫⁻ s in Set.Ioi (0 : ℝ), ENNReal.ofReal (s ^ (ℓ - 1)) *
      (((ℓ - 1).factorial : ℝ≥0∞)⁻¹ *
        ∫⁻ v, (if maxSpacing v ≤ s⁻¹ then h s v else 0) ∂(uniformSpacingsLaw ℓ))) =
      ((ℓ - 1).factorial : ℝ≥0∞)⁻¹ * ∫⁻ s in Set.Ioi (0 : ℝ), ENNReal.ofReal (s ^ (ℓ - 1)) *
        ∫⁻ v, (if maxSpacing v ≤ s⁻¹ then h s v else 0) ∂(uniformSpacingsLaw ℓ) := by
    rw [← lintegral_const_mul _ hm_outer]
    exact setLIntegral_congr_fun measurableSet_Ioi fun s _ ↦ by ring
  rw [hpull]
  congr 1
  have hsplit_set : Set.Ioi (0 : ℝ) = Set.Ioo (0 : ℝ) (ℓ : ℝ) ∪ Set.Ici (ℓ : ℝ) := by
    ext s
    have hℓ_pos : (0 : ℝ) < ℓ := by exact_mod_cast hℓ
    exact ⟨fun hs ↦ (lt_or_ge s ℓ).imp (fun h ↦ ⟨hs, h⟩) id,
      fun h ↦ h.elim (fun hs ↦ hs.1) fun hs ↦ hℓ_pos.trans_le hs⟩
  have hdisj : Disjoint (Set.Ioo (0 : ℝ) (ℓ : ℝ)) (Set.Ici (ℓ : ℝ)) :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦ not_le_of_gt h1.2 h2
  rw [hsplit_set, lintegral_union measurableSet_Ici hdisj]
  have htail_zero : ∫⁻ s in Set.Ici (ℓ : ℝ), ENNReal.ofReal (s ^ (ℓ - 1)) *
      ∫⁻ v, (if maxSpacing v ≤ s⁻¹ then h s v else 0) ∂(uniformSpacingsLaw ℓ) = 0 := by
    rw [← setLIntegral_congr Ioi_ae_eq_Ici]
    refine setLIntegral_eq_zero measurableSet_Ioi fun s hs ↦ ?_
    have hs_lt : s⁻¹ < (ℓ : ℝ)⁻¹ := inv_strictAnti₀ (by exact_mod_cast hℓ) hs
    have hae_zero : (fun v ↦ if maxSpacing v ≤ s⁻¹ then h s v else 0) =ᵐ[uniformSpacingsLaw ℓ]
        fun _ ↦ 0 := by
      filter_upwards [ae_inv_le_maxSpacing_uniformSpacingsLaw hℓ] with v hv
      simp [not_le_of_gt (hs_lt.trans_le hv)]
    change ENNReal.ofReal (s ^ (ℓ - 1)) *
        ∫⁻ v, (if maxSpacing v ≤ s⁻¹ then h s v else 0) ∂(uniformSpacingsLaw ℓ) = 0
    rw [lintegral_congr_ae hae_zero, lintegral_zero, mul_zero]
  rw [htail_zero, add_zero]

private lemma ennreal_lt_top_of_mul_lt_top_right {a b : ℝ≥0∞} (hab : a * b < ⊤) (ha : a ≠ 0) :
    b < ⊤ := by
  by_contra h
  rw [not_lt_top_iff.mp h, ENNReal.mul_top ha] at hab
  exact lt_irrefl ⊤ hab

/-- **Feller simplex integral identity (Bochner `ℝ`-valued form of Eq. `(A)`)**. -/
theorem integral_cube_comp_sum_normalize_eq {ℓ : ℕ} (hℓ : 1 ≤ ℓ)
    {h : ℝ → (Fin ℓ → ℝ) → ℝ} (hh : Measurable (fun p : ℝ × (Fin ℓ → ℝ) ↦ h p.1 p.2))
    (hh0 : ∀ s v, 0 ≤ h s v)
    (hint : IntegrableOn (fun x : Fin ℓ → ℝ ↦ h (∑ j, x j) (fun j ↦ x j / ∑ i, x i))
      (Set.univ.pi (fun _ : Fin ℓ ↦ Set.Icc (0 : ℝ) 1))) :
    ∫ x in Set.univ.pi (fun _ : Fin ℓ ↦ Set.Icc (0 : ℝ) 1),
      h (∑ j, x j) (fun j ↦ x j / ∑ i, x i) =
    ((ℓ - 1).factorial : ℝ)⁻¹ *
      ∫ s in Set.Ioo (0 : ℝ) (ℓ : ℝ), s ^ (ℓ - 1) *
        ∫ v, (if maxSpacing v ≤ s⁻¹ then h s v else 0) ∂(uniformSpacingsLaw ℓ) := by
  let Q : Set (Fin ℓ → ℝ) := Set.univ.pi fun _ : Fin ℓ ↦ Set.Icc (0 : ℝ) 1
  let Φ : (Fin ℓ → ℝ) → ℝ := fun x ↦ h (∑ j, x j) (fun j ↦ x j / ∑ i, x i)
  have hΦ_nn : 0 ≤ᵐ[volume.restrict Q] Φ := .of_forall fun x ↦ hh0 _ _
  have hl := lintegral_cube_comp_sum_normalize_eq hℓ
    (h := fun s v ↦ ENNReal.ofReal (h s v)) (ENNReal.measurable_ofReal.comp hh)
  have hl_lt : (∫⁻ s in Set.Ioo (0 : ℝ) (ℓ : ℝ), ENNReal.ofReal (s ^ (ℓ - 1)) *
      ∫⁻ v, (if maxSpacing v ≤ s⁻¹ then ENNReal.ofReal (h s v) else 0)
        ∂(uniformSpacingsLaw ℓ)) < ⊤ := by
    have hlhs_lt : (∫⁻ x in Q, ENNReal.ofReal (Φ x)) < ⊤ :=
      (hasFiniteIntegral_iff_ofReal hΦ_nn).mp hint.hasFiniteIntegral
    rw [hl] at hlhs_lt
    exact ennreal_lt_top_of_mul_lt_top_right hlhs_lt
      (ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top _))
  have hae_lt_top : ∀ᵐ s ∂volume.restrict (Set.Ioo (0 : ℝ) (ℓ : ℝ)),
      ENNReal.ofReal (s ^ (ℓ - 1)) *
        ∫⁻ v, (if maxSpacing v ≤ s⁻¹ then ENNReal.ofReal (h s v) else 0)
          ∂(uniformSpacingsLaw ℓ) < ⊤ := by
    have _ := isProbabilityMeasure_uniformSpacingsLaw hℓ
    refine ae_lt_top ((ENNReal.measurable_ofReal.comp (measurable_id.pow_const _)).mul
      (Measurable.lintegral_prod_right' (f := fun p : ℝ × (Fin ℓ → ℝ) ↦
        if maxSpacing p.2 ≤ p.1⁻¹ then ENNReal.ofReal (h p.1 p.2) else 0)
        (Measurable.ite (measurableSet_le (measurable_maxSpacing.comp measurable_snd)
          measurable_fst.inv) (ENNReal.measurable_ofReal.comp hh) measurable_const))) hl_lt.ne
  have hae_inner : ∀ᵐ s ∂volume.restrict (Set.Ioo (0 : ℝ) (ℓ : ℝ)),
      ENNReal.ofReal (s ^ (ℓ - 1)) *
        ∫⁻ v, (if maxSpacing v ≤ s⁻¹ then ENNReal.ofReal (h s v) else 0)
          ∂(uniformSpacingsLaw ℓ) =
      ENNReal.ofReal (s ^ (ℓ - 1) *
        ∫ v, (if maxSpacing v ≤ s⁻¹ then h s v else 0) ∂(uniformSpacingsLaw ℓ)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo, hae_lt_top] with s hs htop
    have hs_pos : 0 < s ^ (ℓ - 1) := pow_pos hs.1 _
    have hlt_inner : ∫⁻ v, (if maxSpacing v ≤ s⁻¹ then ENNReal.ofReal (h s v) else 0)
        ∂(uniformSpacingsLaw ℓ) < ⊤ :=
      ennreal_lt_top_of_mul_lt_top_right htop (ENNReal.ofReal_pos.mpr hs_pos).ne'
    have hnn_v : ∀ v, 0 ≤ if maxSpacing v ≤ s⁻¹ then h s v else 0 := fun v ↦ by
      split_ifs
      · exact hh0 s v
      · exact le_rfl
    have hofReal_ite : (fun v ↦ if maxSpacing v ≤ s⁻¹ then ENNReal.ofReal (h s v) else 0) =
        fun v ↦ ENNReal.ofReal (if maxSpacing v ≤ s⁻¹ then h s v else 0) := by
      ext v; split_ifs <;> simp
    have hv_int : Integrable (fun v ↦ if maxSpacing v ≤ s⁻¹ then h s v else 0)
        (uniformSpacingsLaw ℓ) :=
      ⟨(Measurable.ite (measurableSet_le measurable_maxSpacing measurable_const)
        (hh.comp (measurable_const.prodMk measurable_id)) measurable_const).aestronglyMeasurable,
        (hasFiniteIntegral_iff_ofReal (.of_forall hnn_v)).mpr
          (by simpa only [hofReal_ite] using hlt_inner)⟩
    rw [hofReal_ite, ← ofReal_integral_eq_lintegral_ofReal hv_int (.of_forall hnn_v),
      ← ENNReal.ofReal_mul hs_pos.le]
  have hrhs_nn : 0 ≤ᵐ[volume.restrict (Set.Ioo (0 : ℝ) (ℓ : ℝ))]
      fun s ↦ s ^ (ℓ - 1) *
        ∫ v, (if maxSpacing v ≤ s⁻¹ then h s v else 0) ∂(uniformSpacingsLaw ℓ) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    refine mul_nonneg (pow_nonneg hs.1.le _) (integral_nonneg fun v ↦ ?_)
    split_ifs
    · exact hh0 s v
    · exact le_rfl
  have hrhs_meas : AEStronglyMeasurable
      (fun s ↦ s ^ (ℓ - 1) *
        ∫ v, (if maxSpacing v ≤ s⁻¹ then h s v else 0) ∂(uniformSpacingsLaw ℓ))
      (volume.restrict (Set.Ioo (0 : ℝ) (ℓ : ℝ))) := by
    have _ := isProbabilityMeasure_uniformSpacingsLaw hℓ
    refine ((measurable_id.pow_const _).mul (StronglyMeasurable.measurable
      (StronglyMeasurable.integral_prod_right
        (f := fun s v ↦ if maxSpacing v ≤ s⁻¹ then h s v else 0) ?_))).aestronglyMeasurable
    exact (Measurable.ite (measurableSet_le (measurable_maxSpacing.comp measurable_snd)
      measurable_fst.inv) hh measurable_const).stronglyMeasurable
  have hrhs_eq := lintegral_congr_ae hae_inner
  rw [integral_eq_lintegral_of_nonneg_ae hΦ_nn hint.aestronglyMeasurable, hl, ENNReal.toReal_mul,
    ENNReal.toReal_inv, ENNReal.toReal_natCast, hrhs_eq,
    ← integral_eq_lintegral_of_nonneg_ae hrhs_nn hrhs_meas]

/-- **Feller simplex integral upper bound (Eq. `(C)`)**: dropping the truncation
`maxSpacing v ≤ s⁻¹` bounds the `[0, 1]^ℓ` integral above by the integral over `s ∈ (0, ℓ)`
and the unconstrained `uniformSpacingsLaw ℓ`. -/
theorem integral_cube_comp_sum_normalize_le {ℓ : ℕ} (hℓ : 1 ≤ ℓ)
    {h : ℝ → (Fin ℓ → ℝ) → ℝ} (hh : Measurable (fun p : ℝ × (Fin ℓ → ℝ) ↦ h p.1 p.2))
    (hh0 : ∀ s v, 0 ≤ h s v)
    (hv_int : ∀ᵐ s ∂volume.restrict (Set.Ioo (0 : ℝ) (ℓ : ℝ)),
      Integrable (h s) (uniformSpacingsLaw ℓ))
    (hs_int : IntegrableOn
      (fun s ↦ s ^ (ℓ - 1) * ∫ v, h s v ∂(uniformSpacingsLaw ℓ))
      (Set.Ioo (0 : ℝ) (ℓ : ℝ))) :
    ∫ x in Set.univ.pi (fun _ : Fin ℓ ↦ Set.Icc (0 : ℝ) 1),
      h (∑ j, x j) (fun j ↦ x j / ∑ i, x i) ≤
    ((ℓ - 1).factorial : ℝ)⁻¹ *
      ∫ s in Set.Ioo (0 : ℝ) (ℓ : ℝ), s ^ (ℓ - 1) * ∫ v, h s v ∂(uniformSpacingsLaw ℓ) := by
  let Q : Set (Fin ℓ → ℝ) := Set.univ.pi fun _ : Fin ℓ ↦ Set.Icc (0 : ℝ) 1
  let Φ : (Fin ℓ → ℝ) → ℝ := fun x ↦ h (∑ j, x j) (fun j ↦ x j / ∑ i, x i)
  have hΦ_meas : Measurable Φ := by
    have hs : Measurable fun x : Fin ℓ → ℝ ↦ ∑ j, x j :=
      Finset.measurable_sum _ fun j _ ↦ measurable_pi_apply j
    exact hh.comp (hs.prodMk (measurable_pi_iff.mpr fun j ↦ (measurable_pi_apply j).div hs))
  have hΦ_nn : 0 ≤ᵐ[volume.restrict Q] Φ := .of_forall fun x ↦ hh0 _ _
  have hl := lintegral_cube_comp_sum_normalize_eq hℓ
    (h := fun s v ↦ ENNReal.ofReal (h s v)) (ENNReal.measurable_ofReal.comp hh)
  have hle_rhs : (∫⁻ s in Set.Ioo (0 : ℝ) (ℓ : ℝ), ENNReal.ofReal (s ^ (ℓ - 1)) *
      ∫⁻ v, (if maxSpacing v ≤ s⁻¹ then ENNReal.ofReal (h s v) else 0)
        ∂(uniformSpacingsLaw ℓ)) ≤
      ∫⁻ s in Set.Ioo (0 : ℝ) (ℓ : ℝ), ENNReal.ofReal
        (s ^ (ℓ - 1) * ∫ v, h s v ∂(uniformSpacingsLaw ℓ)) := by
    refine lintegral_mono_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo, hv_int] with s hs hs_int_v
    calc ENNReal.ofReal (s ^ (ℓ - 1)) *
          ∫⁻ v, (if maxSpacing v ≤ s⁻¹ then ENNReal.ofReal (h s v) else 0)
            ∂(uniformSpacingsLaw ℓ)
        ≤ ENNReal.ofReal (s ^ (ℓ - 1)) *
            ∫⁻ v, ENNReal.ofReal (h s v) ∂(uniformSpacingsLaw ℓ) := by
          gcongr with v; split_ifs <;> simp
      _ = ENNReal.ofReal (s ^ (ℓ - 1) * ∫ v, h s v ∂(uniformSpacingsLaw ℓ)) := by
          rw [← ofReal_integral_eq_lintegral_ofReal hs_int_v (.of_forall fun v ↦ hh0 s v),
            ← ENNReal.ofReal_mul (pow_nonneg hs.1.le _)]
  have hrhs_nn : 0 ≤ᵐ[volume.restrict (Set.Ioo (0 : ℝ) (ℓ : ℝ))]
      fun s ↦ s ^ (ℓ - 1) * ∫ v, h s v ∂(uniformSpacingsLaw ℓ) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    exact mul_nonneg (pow_nonneg hs.1.le _) (integral_nonneg fun v ↦ hh0 s v)
  have hlt_top : (∫⁻ s in Set.Ioo (0 : ℝ) (ℓ : ℝ),
      ENNReal.ofReal (s ^ (ℓ - 1) * ∫ v, h s v ∂(uniformSpacingsLaw ℓ))) < ⊤ :=
    (hasFiniteIntegral_iff_ofReal hrhs_nn).mp hs_int.hasFiniteIntegral
  have hle_enn : (∫⁻ x in Q, ENNReal.ofReal (Φ x)) ≤
      ((ℓ - 1).factorial : ℝ≥0∞)⁻¹ *
        ∫⁻ s in Set.Ioo (0 : ℝ) (ℓ : ℝ),
          ENNReal.ofReal (s ^ (ℓ - 1) * ∫ v, h s v ∂(uniformSpacingsLaw ℓ)) := by
    rw [hl]; gcongr
  have hle_real := ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr
    (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))) hlt_top.ne) hle_enn
  rw [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    ← integral_eq_lintegral_of_nonneg_ae hΦ_nn hΦ_meas.aestronglyMeasurable,
    ← integral_eq_lintegral_of_nonneg_ae hrhs_nn hs_int.aestronglyMeasurable] at hle_real
  exact hle_real

/-- **Feller simplex integral formula for functions of the sum alone (Eq. `(B)`)**, in `ℝ≥0∞`. -/
theorem lintegral_cube_comp_sum_eq {ℓ : ℕ} (hℓ : 1 ≤ ℓ)
    {f : ℝ → ℝ} (hf : Measurable f) (_hf0 : ∀ s, 0 ≤ f s) :
    ∫⁻ x in Set.univ.pi (fun _ : Fin ℓ ↦ Set.Icc (0 : ℝ) 1), ENNReal.ofReal (f (∑ j, x j)) =
      ((ℓ - 1).factorial : ℝ≥0∞)⁻¹ *
        ∫⁻ s in Set.Ioo (0 : ℝ) (ℓ : ℝ), ENNReal.ofReal (s ^ (ℓ - 1) * f s) *
          uniformSpacingsLaw ℓ {v | maxSpacing v ≤ s⁻¹} := by
  have hl := lintegral_cube_comp_sum_normalize_eq hℓ
    (h := fun s (_ : Fin ℓ → ℝ) ↦ ENNReal.ofReal (f s))
    (ENNReal.measurable_ofReal.comp (hf.comp measurable_fst))
  refine hl.trans ?_
  congr 1
  refine setLIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
  have hset : MeasurableSet {v : Fin ℓ → ℝ | maxSpacing v ≤ s⁻¹} :=
    measurableSet_le measurable_maxSpacing measurable_const
  have hind : (fun v : Fin ℓ → ℝ ↦ if maxSpacing v ≤ s⁻¹ then ENNReal.ofReal (f s) else 0) =
      {v : Fin ℓ → ℝ | maxSpacing v ≤ s⁻¹}.indicator (fun _ ↦ ENNReal.ofReal (f s)) := by
    ext v; by_cases hv : maxSpacing v ≤ s⁻¹ <;> simp [hv]
  rw [hind, lintegral_indicator hset, setLIntegral_const, ← mul_assoc,
    ENNReal.ofReal_mul (pow_nonneg hs.1.le _)]

/-- **Feller simplex integral formula for functions of the sum alone (Eq. `(B)`)**, in `ℝ`. -/
theorem integral_cube_comp_sum_eq {ℓ : ℕ} (hℓ : 1 ≤ ℓ)
    {f : ℝ → ℝ} (hf : Measurable f) (hf0 : ∀ s, 0 ≤ f s)
    (hint : IntegrableOn
      (fun s ↦ s ^ (ℓ - 1) * f s * (uniformSpacingsLaw ℓ).real {v | maxSpacing v ≤ s⁻¹})
      (Set.Ioo (0 : ℝ) (ℓ : ℝ))) :
    ∫ x in Set.univ.pi (fun _ : Fin ℓ ↦ Set.Icc (0 : ℝ) 1), f (∑ j, x j) =
      ((ℓ - 1).factorial : ℝ)⁻¹ *
        ∫ s in Set.Ioo (0 : ℝ) (ℓ : ℝ),
          s ^ (ℓ - 1) * f s * (uniformSpacingsLaw ℓ).real {v | maxSpacing v ≤ s⁻¹} := by
  have _ := isProbabilityMeasure_uniformSpacingsLaw hℓ
  let Q : Set (Fin ℓ → ℝ) := Set.univ.pi fun _ : Fin ℓ ↦ Set.Icc (0 : ℝ) 1
  have hl := lintegral_cube_comp_sum_eq hℓ hf hf0
  have hΦ_meas : Measurable fun x : Fin ℓ → ℝ ↦ f (∑ j, x j) :=
    hf.comp (Finset.measurable_sum _ fun j _ ↦ measurable_pi_apply j)
  have hΦ_nn : 0 ≤ᵐ[volume.restrict Q] fun x ↦ f (∑ j, x j) := .of_forall fun _ ↦ hf0 _
  have hrhs_nn : 0 ≤ᵐ[volume.restrict (Set.Ioo (0 : ℝ) (ℓ : ℝ))]
      fun s ↦ s ^ (ℓ - 1) * f s * (uniformSpacingsLaw ℓ).real {v | maxSpacing v ≤ s⁻¹} := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    exact mul_nonneg (mul_nonneg (pow_nonneg hs.1.le _) (hf0 s)) measureReal_nonneg
  have hrhs_eq : (∫⁻ s in Set.Ioo (0 : ℝ) (ℓ : ℝ), ENNReal.ofReal (s ^ (ℓ - 1) * f s) *
      uniformSpacingsLaw ℓ {v | maxSpacing v ≤ s⁻¹}) =
      ∫⁻ s in Set.Ioo (0 : ℝ) (ℓ : ℝ), ENNReal.ofReal
        (s ^ (ℓ - 1) * f s * (uniformSpacingsLaw ℓ).real {v | maxSpacing v ≤ s⁻¹}) := by
    refine setLIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
    rw [← ENNReal.ofReal_toReal (measure_ne_top (uniformSpacingsLaw ℓ) _),
      ← measureReal_def, ← ENNReal.ofReal_mul (mul_nonneg (pow_nonneg hs.1.le _) (hf0 s))]
  have hreal := congrArg ENNReal.toReal hl
  rw [hrhs_eq, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    ← integral_eq_lintegral_of_nonneg_ae hΦ_nn hΦ_meas.aestronglyMeasurable,
    ← integral_eq_lintegral_of_nonneg_ae hrhs_nn hint.aestronglyMeasurable] at hreal
  exact hreal

/-- **Feller simplex integral upper bound for functions of the sum alone (Eq. `(B)` upper
bound)**, in `ℝ`. -/
theorem integral_cube_comp_sum_le {ℓ : ℕ} (hℓ : 1 ≤ ℓ)
    {f : ℝ → ℝ} (hf : Measurable f) (hf0 : ∀ s, 0 ≤ f s)
    (hint : IntegrableOn (fun s ↦ s ^ (ℓ - 1) * f s) (Set.Ioo (0 : ℝ) (ℓ : ℝ))) :
    ∫ x in Set.univ.pi (fun _ : Fin ℓ ↦ Set.Icc (0 : ℝ) 1), f (∑ j, x j) ≤
      ((ℓ - 1).factorial : ℝ)⁻¹ * ∫ s in Set.Ioo (0 : ℝ) (ℓ : ℝ), s ^ (ℓ - 1) * f s := by
  have _ := isProbabilityMeasure_uniformSpacingsLaw hℓ
  have hmul_int : IntegrableOn
      (fun s ↦ s ^ (ℓ - 1) * f s * (uniformSpacingsLaw ℓ).real {v | maxSpacing v ≤ s⁻¹})
      (Set.Ioo (0 : ℝ) (ℓ : ℝ)) := by
    have hm_set : Measurable fun s : ℝ ↦ uniformSpacingsLaw ℓ {v | maxSpacing v ≤ s⁻¹} := by
      have h1 : Measurable fun s : ℝ ↦
          ∫⁻ v, (if maxSpacing v ≤ s⁻¹ then (1 : ℝ≥0∞) else 0) ∂(uniformSpacingsLaw ℓ) :=
        Measurable.lintegral_prod_right' (f := fun p : ℝ × (Fin ℓ → ℝ) ↦
          if maxSpacing p.2 ≤ p.1⁻¹ then (1 : ℝ≥0∞) else 0)
          (Measurable.ite (measurableSet_le (measurable_maxSpacing.comp measurable_snd)
            measurable_fst.inv) measurable_const measurable_const)
      convert h1 using 1
      ext s
      have hs : MeasurableSet {v : Fin ℓ → ℝ | maxSpacing v ≤ s⁻¹} :=
        measurableSet_le measurable_maxSpacing measurable_const
      have hind : (fun v : Fin ℓ → ℝ ↦ if maxSpacing v ≤ s⁻¹ then (1 : ℝ≥0∞) else 0) =
          {v : Fin ℓ → ℝ | maxSpacing v ≤ s⁻¹}.indicator (fun _ ↦ 1) := by
        ext v; by_cases hv : maxSpacing v ≤ s⁻¹ <;> simp [hv]
      rw [hind, lintegral_indicator hs, setLIntegral_const, one_mul]
    have hm_prob : AEStronglyMeasurable
        (fun s ↦ (uniformSpacingsLaw ℓ).real {v | maxSpacing v ≤ s⁻¹})
        (volume.restrict (Set.Ioo (0 : ℝ) (ℓ : ℝ))) :=
      (ENNReal.measurable_toReal.comp hm_set).aestronglyMeasurable
    refine (hint.bdd_mul hm_prob (c := 1) (.of_forall fun _ ↦ ?_)).congr
      (.of_forall fun _ ↦ mul_comm _ _)
    rw [Real.norm_of_nonneg measureReal_nonneg]
    exact measureReal_le_one
  rw [integral_cube_comp_sum_eq hℓ hf hf0 hmul_int]
  refine mul_le_mul_of_nonneg_left (setIntegral_mono_on hmul_int hint measurableSet_Ioo
    fun s hs ↦ ?_) (by positivity)
  simpa using mul_le_mul_of_nonneg_left (measureReal_le_one (μ := uniformSpacingsLaw ℓ)
    (s := {v | maxSpacing v ≤ s⁻¹})) (mul_nonneg (pow_nonneg hs.1.le _) (hf0 s))

/-! ### Exact marginal tail and `L_ℓ^+` asymptotics (Lemma 2 & Thm 3.5 helper) -/

/-- **Exact marginal tail of a uniform spacing**: for `ℓ ≥ 1`, `j : Fin ℓ`, and `t ∈ [0, 1]`,
`P(L_j ≥ t) = (1 - t) ^ (ℓ - 1)`. -/
theorem prob_coord_ge_uniformSpacingsLaw {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (j : Fin ℓ)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    (uniformSpacingsLaw ℓ).real {v | t ≤ v j} = (1 - t) ^ (ℓ - 1) := by
  rcases eq_or_lt_of_le hℓ with rfl | hℓ_gt
  · have hcard : Fintype.card (Fin 1) = 1 := Fintype.card_fin 1
    have hmeas : MeasurableSet {v : Fin 1 → ℝ | t ≤ v j} :=
      measurableSet_le measurable_const (measurable_pi_apply j)
    rw [uniformSpacingsLaw_def, TauCeti.Probability.dirichletMeasure_eq_dirac_of_card_eq_one
        (fun _ ↦ zero_lt_one) hcard,
      measureReal_def,
      Measure.map_apply (EuclideanSpace.equiv (Fin 1) ℝ).continuous.measurable hmeas,
      Measure.dirac_apply' _ (hmeas.preimage
        (EuclideanSpace.equiv (Fin 1) ℝ).continuous.measurable)]
    have hmem : (EuclideanSpace.equiv (Fin 1) ℝ)
        ((EuclideanSpace.equiv (Fin 1) ℝ).symm fun _ ↦ (1 : ℝ)) ∈
        {v : Fin 1 → ℝ | t ≤ v j} := by simpa using ht.2
    rw [Set.indicator_of_mem (Set.mem_preimage.mpr hmem)]
    simp
  · have _ : Nontrivial (Fin ℓ) := Fin.nontrivial_iff_two_le.mpr hℓ_gt
    have hmap_eval : (uniformSpacingsLaw ℓ).map (fun v : Fin ℓ → ℝ ↦ v j) =
        betaMeasure 1 ((ℓ - 1 : ℕ) : ℝ) := by
      rw [uniformSpacingsLaw_def, Measure.map_map (measurable_pi_apply j)
        (EuclideanSpace.equiv (Fin ℓ) ℝ).continuous.measurable]
      have hm := TauCeti.Probability.map_eval_dirichletMeasure
        (a := fun _ : Fin ℓ ↦ 1) (fun _ ↦ zero_lt_one) j
      have heval : ((fun v : Fin ℓ → ℝ ↦ v j) ∘ (EuclideanSpace.equiv (Fin ℓ) ℝ)) =
          fun x : EuclideanSpace ℝ (Fin ℓ) ↦ x j := rfl
      have hsum : (∑ k : Fin ℓ with k ≠ j, (1 : ℝ)) = ((ℓ - 1 : ℕ) : ℝ) := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_one,
          show (Finset.univ.filter fun k : Fin ℓ ↦ k ≠ j) = Finset.univ.erase j by
            ext k; simp [ne_comm],
          Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ, Fintype.card_fin,
          Nat.cast_sub hℓ, Nat.cast_one]
      rw [heval, hm, hsum]
    have hpre : {v : Fin ℓ → ℝ | t ≤ v j} = (fun v : Fin ℓ → ℝ ↦ v j) ⁻¹' Set.Ici t := rfl
    rw [hpre, ← map_measureReal_apply (measurable_pi_apply j) measurableSet_Ici, hmap_eval]
    have hac : betaMeasure 1 ((ℓ - 1 : ℕ) : ℝ) ≪ volume := by
      rw [betaMeasure]; exact withDensity_absolutelyContinuous _ _
    have hb_pos : (0 : ℝ) < ((ℓ - 1 : ℕ) : ℝ) := by exact_mod_cast Nat.sub_pos_of_lt hℓ_gt
    have hunion : Set.Ici t = Set.Ioi t ∪ {t} := by
      ext x; simp [le_iff_lt_or_eq]
    have hsing : (betaMeasure 1 ((ℓ - 1 : ℕ) : ℝ)) {t} = 0 := hac (measure_singleton t)
    have hmeas_eq : (betaMeasure 1 ((ℓ - 1 : ℕ) : ℝ)).real (Set.Ici t) =
        (betaMeasure 1 ((ℓ - 1 : ℕ) : ℝ)).real (Set.Ioi t) := by
      rw [measureReal_def, measureReal_def, hunion,
        measure_union (Set.disjoint_singleton_right.mpr (by simp)) (measurableSet_singleton t),
        hsing, add_zero]
    rw [hmeas_eq,
      TauCeti.Probability.measureReal_Ioi_betaMeasure one_pos hb_pos t,
      TauCeti.regularizedIncompleteBeta_one_left hb_pos ht.1 ht.2,
      sub_sub_cancel, Real.rpow_natCast]

/-- **Union upper bound for `maxSpacing`**: for `ℓ ≥ 1` and `t ∈ [0, 1]`,
`P(L_ℓ^+ ≥ t) ≤ ℓ * (1 - t) ^ (ℓ - 1)`. -/
theorem prob_maxSpacing_ge_le {ℓ : ℕ} (hℓ : 1 ≤ ℓ) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    (uniformSpacingsLaw ℓ).real {v | t ≤ maxSpacing v} ≤ (ℓ : ℝ) * (1 - t) ^ (ℓ - 1) := by
  have hset : {v : Fin ℓ → ℝ | t ≤ maxSpacing v} = ⋃ j ∈ (Finset.univ : Finset (Fin ℓ)),
      {v : Fin ℓ → ℝ | t ≤ v j} := by
    ext v
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_univ, exists_true_left]
    exact le_maxSpacing_iff hℓ
  rw [hset]
  refine (measureReal_biUnion_finset_le Finset.univ _).trans_eq ?_
  simp_rw [prob_coord_ge_uniformSpacingsLaw hℓ _ ht, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]

private def unitExpPi : Measure (ℕ → ℝ) :=
  Measure.infinitePi fun _ : ℕ ↦ expMeasure 1

private lemma isProbabilityMeasure_unitExpPi : IsProbabilityMeasure unitExpPi := by
  have _ := isProbabilityMeasure_expMeasure one_pos
  unfold unitExpPi
  infer_instance

private lemma iIndepFun_unitExpPi : iIndepFun (fun k (ω : ℕ → ℝ) ↦ ω k) unitExpPi := by
  have _ := isProbabilityMeasure_expMeasure one_pos
  exact iIndepFun_infinitePi (X := fun _ x ↦ x) fun _ ↦ measurable_id

private lemma hasLaw_unitExpPi (k : ℕ) :
    HasLaw (fun ω : ℕ → ℝ ↦ ω k) (expMeasure 1) unitExpPi := by
  have _ := isProbabilityMeasure_expMeasure one_pos
  exact ⟨(measurable_pi_apply k).aemeasurable, Measure.infinitePi_map_eval _ k⟩

private lemma prob_maxSpacing_le_eq_unitExpPi {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (u : ℝ) :
    (uniformSpacingsLaw ℓ).real {v | maxSpacing v ≤ u} =
      unitExpPi.real {ω | ∀ k ∈ Finset.range ℓ, ω k ≤ u * ∑ i ∈ Finset.range ℓ, ω i} := by
  have _ := isProbabilityMeasure_unitExpPi
  have hfin_law : HasLaw (fun (ω : ℕ → ℝ) (j : Fin ℓ) ↦ ω j.val / ∑ i : Fin ℓ, ω i.val)
      (uniformSpacingsLaw ℓ) unitExpPi :=
    hasLaw_normalized_exp_eq_uniformSpacingsLaw hℓ (iIndepFun_unitExpPi.precomp Fin.val_injective)
      fun j ↦ hasLaw_unitExpPi j.val
  rw [← hfin_law.measureReal_eq (measurableSet_le measurable_maxSpacing measurable_const)]
  have hae_pos : ∀ᵐ ω ∂unitExpPi, 0 < ∑ i ∈ Finset.range ℓ, ω i := by
    have hae_all : ∀ᵐ ω ∂unitExpPi, ∀ k ∈ Finset.range ℓ, 0 < ω k :=
      (ae_ball_iff (Finset.range ℓ).countable_toSet).mpr fun k _ ↦
        TauCeti.Probability.ae_pos_of_hasLaw_expMeasure (hasLaw_unitExpPi k)
    exact hae_all.mono fun ω hω ↦ Finset.sum_pos hω ⟨0, Finset.mem_range.mpr hℓ⟩
  refine measureReal_congr ?_
  filter_upwards [hae_pos] with ω hsum_pos
  have hsum_eq : ∑ i : Fin ℓ, ω i.val = ∑ i ∈ Finset.range ℓ, ω i :=
    Fin.sum_univ_eq_sum_range ω ℓ
  change ((maxSpacing fun j : Fin ℓ ↦ ω j.val / ∑ i : Fin ℓ, ω i.val) ≤ u) ↔
    (∀ k ∈ Finset.range ℓ, ω k ≤ u * ∑ i ∈ Finset.range ℓ, ω i)
  rw [maxSpacing_le_iff hℓ]
  simp_rw [hsum_eq]
  exact ⟨fun h k hk ↦ (div_le_iff₀ hsum_pos).mp (h ⟨k, Finset.mem_range.mp hk⟩),
    fun h j ↦ (div_le_iff₀ hsum_pos).mpr (h j.val (Finset.mem_range.mpr j.isLt))⟩

private lemma prob_forall_exp_le (ℓ : ℕ) {b : ℝ} (hb : 0 ≤ b) :
    unitExpPi.real {ω | ∀ k ∈ Finset.range ℓ, ω k ≤ b} = (1 - Real.exp (-b)) ^ ℓ := by
  have _ := isProbabilityMeasure_unitExpPi
  have _ := isProbabilityMeasure_expMeasure one_pos
  have hset : {ω : ℕ → ℝ | ∀ k ∈ Finset.range ℓ, ω k ≤ b} =
      ⋂ k ∈ Finset.range ℓ, (fun ω : ℕ → ℝ ↦ ω k) ⁻¹' Set.Iic b := by ext ω; simp
  rw [hset, measureReal_def,
    iIndepFun_unitExpPi.measure_inter_preimage_eq_mul (Finset.range ℓ)
      (fun _ _ ↦ measurableSet_Iic), ENNReal.toReal_prod]
  have hterm (k : ℕ) : (unitExpPi ((fun ω : ℕ → ℝ ↦ ω k) ⁻¹' Set.Iic b)).toReal =
      1 - Real.exp (-b) := by
    rw [← measureReal_def, ← map_measureReal_apply (measurable_pi_apply k) measurableSet_Iic,
      (hasLaw_unitExpPi k).map_eq, ← compl_Ioi, measureReal_compl measurableSet_Ioi, probReal_univ,
      TauCeti.Probability.measureReal_Ioi_expMeasure one_pos b,
      ite_eq_left_iff.mpr (fun hnot ↦ absurd hb hnot), one_mul]
  rw [Finset.prod_congr rfl fun k _ ↦ hterm k, Finset.prod_const, Finset.card_range]

private lemma prob_maxSpacing_le_upper {ℓ : ℕ} (hℓ : 1 ≤ ℓ) {u ε : ℝ} (hu : 0 ≤ u)
    (hε : 0 < ε) :
    (uniformSpacingsLaw ℓ).real {v | maxSpacing v ≤ u} ≤
      Real.exp (-(ℓ : ℝ) * Real.exp (-(u * (1 + ε) * (ℓ : ℝ)))) +
        Real.exp (-ProbabilityTheory.expSumRate ε * (ℓ : ℝ)) := by
  have _ := isProbabilityMeasure_unitExpPi
  rw [prob_maxSpacing_le_eq_unitExpPi hℓ u]
  let A : Set (ℕ → ℝ) := {ω | ∀ k ∈ Finset.range ℓ, ω k ≤ u * (1 + ε) * (ℓ : ℝ)}
  let B : Set (ℕ → ℝ) := {ω | (1 + ε) * (ℓ : ℝ) ≤ ∑ k ∈ Finset.range ℓ, ω k}
  have hsub : {ω : ℕ → ℝ | ∀ k ∈ Finset.range ℓ, ω k ≤ u * ∑ i ∈ Finset.range ℓ, ω i} ⊆
      A ∪ B := by
    intro ω hω
    by_cases hsum : (1 + ε) * (ℓ : ℝ) ≤ ∑ k ∈ Finset.range ℓ, ω k
    · exact Or.inr hsum
    · exact Or.inl fun k hk ↦ (hω k hk).trans
        (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (not_le.mp hsum).le hu)
  have hb_nn : 0 ≤ u * (1 + ε) * (ℓ : ℝ) := by positivity
  have hA : unitExpPi.real A ≤
      Real.exp (-(ℓ : ℝ) * Real.exp (-(u * (1 + ε) * (ℓ : ℝ)))) := by
    rw [prob_forall_exp_le ℓ hb_nn]
    have hbase_nn : 0 ≤ 1 - Real.exp (-(u * (1 + ε) * (ℓ : ℝ))) :=
      sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hb_nn))
    calc (1 - Real.exp (-(u * (1 + ε) * (ℓ : ℝ)))) ^ ℓ
        ≤ (Real.exp (-Real.exp (-(u * (1 + ε) * (ℓ : ℝ))))) ^ ℓ :=
          pow_le_pow_left₀ hbase_nn (Real.one_sub_le_exp_neg _) ℓ
      _ = Real.exp (-(ℓ : ℝ) * Real.exp (-(u * (1 + ε) * (ℓ : ℝ)))) := by
          rw [← Real.exp_nat_mul]; congr 1; ring
  exact (measureReal_mono hsub).trans ((measureReal_union_le A B).trans (add_le_add hA
    (iIndepFun_unitExpPi.measureReal_sum_expMeasure_ge_le hasLaw_unitExpPi hε ℓ)))

private lemma expSumRate_ge_sq_div_four {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    ε ^ 2 / 4 ≤ ProbabilityTheory.expSumRate ε := by
  let g : ℝ → ℝ := fun t ↦ t - Real.log (1 + t) - t ^ 2 / 4
  have hg_cont : ContinuousOn g (Set.Icc 0 1) := by
    refine ContinuousOn.sub (continuousOn_id.sub (ContinuousOn.log (by fun_prop) fun t ht ↦ ?_))
      (by fun_prop)
    linarith [ht.1]
  have hderiv : ∀ t ∈ interior (Set.Icc (0 : ℝ) 1),
      HasDerivAt g (1 - (1 + t)⁻¹ * 1 - 2 * t / 4) t := fun t ht ↦ by
    rw [interior_Icc] at ht
    have h1t : 0 < 1 + t := by linarith [ht.1]
    have hd : HasDerivAt (fun x : ℝ ↦ x - Real.log (1 + x) - x ^ 2 / 4)
        (1 - 1 / (1 + t) - (2 : ℕ) * t ^ (2 - 1) / 4) t :=
      ((hasDerivAt_id t).sub (((hasDerivAt_id t).const_add 1).log h1t.ne')).sub
        ((hasDerivAt_pow 2 t).div_const 4)
    convert hd using 1
    simp [one_div]
  have hmono : MonotoneOn g (Set.Icc 0 1) :=
    monotoneOn_of_deriv_nonneg (convex_Icc 0 1) hg_cont
      (fun t ht ↦ (hderiv t ht).differentiableAt.differentiableWithinAt)
      (fun t ht ↦ by
        rw [(hderiv t ht).deriv]
        rw [interior_Icc] at ht
        have h1t : 0 < 1 + t := by linarith [ht.1]
        have heq : 1 - (1 + t)⁻¹ * 1 - 2 * t / 4 = t * (1 - t) / (2 * (1 + t)) := by
          field_simp [h1t.ne']; ring
        rw [heq]
        exact div_nonneg (mul_nonneg ht.1.le (sub_nonneg.mpr ht.2.le)) (by positivity))
  have hg0 : g 0 = 0 := by simp [g]
  have hle := hmono ⟨le_rfl, zero_le_one⟩ ⟨hε0, hε1⟩ hε0
  rw [hg0] at hle
  dsimp only [g] at hle
  rw [ProbabilityTheory.expSumRate_def]
  linarith

private lemma log_le_rpow_div {x a : ℝ} (hx : 0 < x) (ha : 0 < a) :
    Real.log x ≤ x ^ a / a := by
  have h1 : Real.log (x ^ a) ≤ x ^ a - 1 :=
    Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx a)
  rw [Real.log_rpow hx] at h1
  exact (le_div_iff₀' ha).mpr (by linarith)

private lemma tendsto_rpow_neg_half :
    Tendsto (fun x : ℝ ↦ x ^ (-(1 / 2 : ℝ))) atTop (𝓝 0) := by
  have h := tendsto_inv_atTop_zero.comp (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2))
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
  exact (Real.rpow_neg (by linarith) (1 / 2)).symm

private lemma tendsto_log_div_id :
    Tendsto (fun x : ℝ ↦ Real.log x / x) atTop (𝓝 0) := by
  have hle : ∀ᶠ x : ℝ in atTop, 0 ≤ Real.log x / x ∧ Real.log x / x ≤ 2 * x ^ (-(1 / 2 : ℝ)) := by
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
    have hx_pos : 0 < x := by linarith
    refine ⟨div_nonneg (Real.log_nonneg hx) hx_pos.le, ?_⟩
    have h1 := log_le_rpow_div hx_pos (by norm_num : (0 : ℝ) < 1 / 2)
    have h2 : Real.log x ≤ 2 * x ^ (1 / 2 : ℝ) := by
      simpa [div_eq_mul_inv, mul_comm] using h1
    calc Real.log x / x
        ≤ 2 * x ^ (1 / 2 : ℝ) / x := div_le_div_of_nonneg_right h2 hx_pos.le
      _ = 2 * (x ^ (1 / 2 : ℝ) * x ^ (-1 : ℝ)) := by
          rw [Real.rpow_neg_one, div_eq_mul_inv, mul_assoc]
      _ = 2 * x ^ (-(1 / 2 : ℝ)) := by
          rw [← Real.rpow_add hx_pos]; norm_num
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa using tendsto_rpow_neg_half.const_mul 2)
    (hle.mono fun _ h ↦ h.1) (hle.mono fun _ h ↦ h.2)

/-- **Lower tail of `L_ℓ^+`** (Lemma `\label{lem2}`): for `ρ > 0` and `d < exp ρ - 1`,
`P(L_ℓ^+ ≤ ℓ⁻¹ (log (ℓ / log ℓ) - ρ)) = O(ℓ^{-d})`. -/
theorem maxSpacing_lowerTail_isBigO {ρ d : ℝ} (_hρ : 0 < ρ) (hd : d < Real.exp ρ - 1) :
    (fun ℓ : ℕ ↦ (uniformSpacingsLaw ℓ).real
      {v | maxSpacing v ≤ (ℓ : ℝ)⁻¹ * (Real.log ((ℓ : ℝ) / Real.log ℓ) - ρ)}) =O[atTop]
      (fun ℓ : ℕ ↦ (ℓ : ℝ) ^ (-d)) := by
  rcases le_or_gt d 0 with hd0 | hd_pos
  · refine IsBigO.of_bound 1 ?_
    filter_upwards [eventually_ge_atTop 1] with ℓ hℓ
    have _ := isProbabilityMeasure_uniformSpacingsLaw hℓ
    have hrpow : (1 : ℝ) ≤ (ℓ : ℝ) ^ (-d) :=
      Real.one_le_rpow (by exact_mod_cast hℓ) (neg_nonneg.mpr hd0)
    rw [Real.norm_of_nonneg measureReal_nonneg,
      Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _), one_mul]
    exact measureReal_le_one.trans hrpow
  · have hd_lt : d < Real.exp ρ := by linarith
    let ε : ℕ → ℝ := fun ℓ ↦ (Real.log ℓ * Real.log (Real.log ℓ))⁻¹
    have hlog_top : Tendsto (fun ℓ : ℕ ↦ Real.log ℓ) atTop atTop :=
      Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
    have hloglog_top : Tendsto (fun ℓ : ℕ ↦ Real.log (Real.log ℓ)) atTop atTop :=
      Real.tendsto_log_atTop.comp hlog_top
    have hprod_top : Tendsto (fun ℓ : ℕ ↦ Real.log ℓ * Real.log (Real.log ℓ)) atTop atTop :=
      tendsto_atTop.mpr fun M ↦ by
        filter_upwards [hlog_top.eventually_ge_atTop (max M 1),
          hloglog_top.eventually_ge_atTop 1] with ℓ h1 h2
        calc M ≤ max M 1 := le_max_left _ _
          _ ≤ Real.log ℓ := h1
          _ = Real.log ℓ * 1 := (mul_one _).symm
          _ ≤ Real.log ℓ * Real.log (Real.log ℓ) :=
              mul_le_mul_of_nonneg_left h2 (le_trans (by norm_num) (h1.trans' (le_max_right _ _)))
    have heps_tend : Tendsto ε atTop (𝓝 0) := tendsto_inv_atTop_zero.comp hprod_top
    have hratio_tend : Tendsto (fun ℓ : ℕ ↦
        Real.exp (-(Real.log (Real.log ℓ))⁻¹ + (Real.log ℓ)⁻¹ + ε ℓ * ρ)) atTop (𝓝 1) := by
      have h1 : Tendsto (fun ℓ : ℕ ↦ -(Real.log (Real.log ℓ))⁻¹) atTop (𝓝 0) := by
        simpa using (tendsto_inv_atTop_zero.comp hloglog_top).neg
      have h2 := tendsto_inv_atTop_zero.comp hlog_top
      have h3 : Tendsto (fun ℓ : ℕ ↦ ε ℓ * ρ) atTop (𝓝 0) := by simpa using heps_tend.mul_const ρ
      have hsum : Tendsto (fun ℓ : ℕ ↦
          -(Real.log (Real.log ℓ))⁻¹ + (Real.log ℓ)⁻¹ + ε ℓ * ρ) atTop (𝓝 0) := by
        simpa using (h1.add h2).add h3
      simpa [Function.comp_def] using (Real.continuous_exp.tendsto 0).comp hsum
    have hratio_ev : ∀ᶠ ℓ : ℕ in atTop,
        d / Real.exp ρ ≤ Real.exp (-(Real.log (Real.log ℓ))⁻¹ + (Real.log ℓ)⁻¹ + ε ℓ * ρ) :=
      hratio_tend.eventually (Ici_mem_nhds ((div_lt_one (Real.exp_pos ρ)).mpr hd_lt))
    have hdom_ev : ∀ᶠ ℓ : ℕ in atTop,
        4 * d * (Real.log ℓ) ^ 3 * (Real.log (Real.log ℓ)) ^ 2 ≤ (ℓ : ℝ) := by
      have hrpow_top : Tendsto (fun ℓ : ℕ ↦ (ℓ : ℝ) ^ (3 / 8 : ℝ)) atTop atTop :=
        (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 3 / 8)).comp tendsto_natCast_atTop_atTop
      filter_upwards [eventually_ge_atTop 3,
        hrpow_top.eventually_ge_atTop (4 * d * 8 ^ 5)] with ℓ hℓ hℓ_big
      have hℓ_pos : (0 : ℝ) < ℓ := by positivity
      have hlog_ge : 1 ≤ Real.log ℓ := by
        rw [← Real.log_exp 1]
        exact Real.log_le_log (Real.exp_pos 1) (Real.exp_one_lt_d9.le.trans
          ((by norm_num : (2.7182818286 : ℝ) ≤ 3).trans (by exact_mod_cast (by omega : 3 ≤ ℓ))))
      have hll_pos : 0 < Real.log ℓ := by positivity
      have hlog1 : Real.log ℓ ≤ 8 * (ℓ : ℝ) ^ (1 / 8 : ℝ) := by
        simpa [one_div, mul_comm] using log_le_rpow_div hℓ_pos (by norm_num : (0 : ℝ) < 1 / 8)
      have hpow5 : (Real.log ℓ) ^ 3 * (Real.log (Real.log ℓ)) ^ 2 ≤ (Real.log ℓ) ^ 5 := by
        have h2 := pow_le_pow_left₀ (Real.log_nonneg hlog_ge) (Real.log_le_self hll_pos.le) 2
        nlinarith [pow_nonneg hll_pos.le 3]
      have hrpow5 : (8 * (ℓ : ℝ) ^ (1 / 8 : ℝ)) ^ 5 = 8 ^ 5 * (ℓ : ℝ) ^ (5 / 8 : ℝ) := by
        rw [mul_pow, ← Real.rpow_natCast ((ℓ : ℝ) ^ (1 / 8 : ℝ)) 5, ← Real.rpow_mul hℓ_pos.le]
        norm_num
      have hmul_pow : (ℓ : ℝ) ^ (3 / 8 : ℝ) * (ℓ : ℝ) ^ (5 / 8 : ℝ) = (ℓ : ℝ) := by
        rw [← Real.rpow_add hℓ_pos]; norm_num
      calc 4 * d * (Real.log ℓ) ^ 3 * (Real.log (Real.log ℓ)) ^ 2
          = 4 * d * ((Real.log ℓ) ^ 3 * (Real.log (Real.log ℓ)) ^ 2) := by ring
        _ ≤ 4 * d * (8 ^ 5 * (ℓ : ℝ) ^ (5 / 8 : ℝ)) := mul_le_mul_of_nonneg_left
            (hpow5.trans ((pow_le_pow_left₀ hll_pos.le hlog1 5).trans_eq hrpow5)) (by positivity)
        _ ≤ (ℓ : ℝ) ^ (3 / 8 : ℝ) * (ℓ : ℝ) ^ (5 / 8 : ℝ) := by
            have hr := mul_le_mul_of_nonneg_right hℓ_big (Real.rpow_nonneg hℓ_pos.le (5 / 8))
            simpa only [mul_assoc] using hr
        _ = (ℓ : ℝ) := hmul_pow
    refine IsBigO.of_bound 2 ?_
    filter_upwards [eventually_ge_atTop 3, hloglog_top.eventually_ge_atTop 2,
      heps_tend.eventually_le_const (by norm_num : (0 : ℝ) < 1),
      (tendsto_log_div_id.comp hlog_top).eventually_lt_const (by norm_num : (0 : ℝ) < 1 / 2),
      hlog_top.eventually_ge_atTop (2 * ρ + 2), hratio_ev, hdom_ev]
      with ℓ hℓ3 hll2 heps1 hdiv hlog_big hratio hdom
    have hℓ_pos : (0 : ℝ) < ℓ := by positivity
    have hlog_pos : 0 < Real.log ℓ := Real.log_pos (by exact_mod_cast (by omega : 1 < ℓ))
    have hloglog_pos : 0 < Real.log (Real.log ℓ) := by linarith
    have heps_pos : 0 < ε ℓ := inv_pos.mpr (mul_pos hlog_pos hloglog_pos)
    have hdiv_lt : Real.log (Real.log ℓ) < Real.log ℓ / 2 := by
      dsimp only [Function.comp_def] at hdiv; rw [div_lt_iff₀ hlog_pos] at hdiv; linarith
    have hu_nn : 0 ≤ (ℓ : ℝ)⁻¹ * (Real.log ((ℓ : ℝ) / Real.log ℓ) - ρ) := by
      rw [Real.log_div hℓ_pos.ne' hlog_pos.ne']
      exact mul_nonneg (inv_nonneg.mpr hℓ_pos.le) (by linarith)
    have hub := prob_maxSpacing_le_upper (by omega : 1 ≤ ℓ) hu_nn heps_pos
    let b : ℝ := (ℓ : ℝ)⁻¹ * (Real.log ((ℓ : ℝ) / Real.log ℓ) - ρ) * (1 + ε ℓ) * (ℓ : ℝ)
    have hb_eq : b = (1 + ε ℓ) * (Real.log ℓ - Real.log (Real.log ℓ) - ρ) := by
      dsimp only [b]; rw [Real.log_div hℓ_pos.ne' hlog_pos.ne']; field_simp [hℓ_pos.ne']
    have hterm1_arg : d * Real.log ℓ ≤ (ℓ : ℝ) * Real.exp (-b) := by
      have hexp_eq : (ℓ : ℝ) * Real.exp (-b) = Real.log ℓ * Real.exp ρ *
          Real.exp (-(Real.log (Real.log ℓ))⁻¹ + (Real.log ℓ)⁻¹ + ε ℓ * ρ) := by
        have h1 : ε ℓ * Real.log ℓ = (Real.log (Real.log ℓ))⁻¹ := by
          dsimp only [ε]; field_simp [hlog_pos.ne', hloglog_pos.ne']
        have h2 : ε ℓ * Real.log (Real.log ℓ) = (Real.log ℓ)⁻¹ := by
          dsimp only [ε]; field_simp [hlog_pos.ne', hloglog_pos.ne']
        calc (ℓ : ℝ) * Real.exp (-b) = Real.exp (Real.log ℓ + -b) := by
              rw [Real.exp_add, Real.exp_log hℓ_pos]
          _ = Real.exp ((Real.log (Real.log ℓ) + ρ) +
              (-(Real.log (Real.log ℓ))⁻¹ + (Real.log ℓ)⁻¹ + ε ℓ * ρ)) := by
              congr 1; rw [hb_eq]; linarith
          _ = Real.log ℓ * Real.exp ρ *
              Real.exp (-(Real.log (Real.log ℓ))⁻¹ + (Real.log ℓ)⁻¹ + ε ℓ * ρ) := by
              rw [Real.exp_add, Real.exp_add, Real.exp_log hlog_pos]
      rw [hexp_eq]
      have hmul := mul_le_mul_of_nonneg_left hratio (mul_nonneg hlog_pos.le (Real.exp_pos ρ).le)
      rw [mul_assoc, mul_div_cancel₀ _ (Real.exp_pos ρ).ne'] at hmul; linarith
    have hterm1 : Real.exp (-(ℓ : ℝ) * Real.exp (-b)) ≤ (ℓ : ℝ) ^ (-d) := by
      rw [Real.rpow_def_of_pos hℓ_pos, show -(ℓ : ℝ) * Real.exp (-b) = -((ℓ : ℝ) * Real.exp (-b))
        by ring, show Real.log ℓ * -d = -(d * Real.log ℓ) by ring]
      exact Real.exp_le_exp.mpr (neg_le_neg hterm1_arg)
    have hterm2_arg : d * Real.log ℓ ≤ ProbabilityTheory.expSumRate (ε ℓ) * (ℓ : ℝ) := by
      have hrate := expSumRate_ge_sq_div_four heps_pos.le heps1
      have hden_pos : 0 < 4 * (Real.log ℓ) ^ 2 * (Real.log (Real.log ℓ)) ^ 2 := by positivity
      have hdiv_le : d * Real.log ℓ ≤ (ε ℓ) ^ 2 / 4 * (ℓ : ℝ) := by
        have hsq : (ε ℓ) ^ 2 / 4 * (ℓ : ℝ) =
            (ℓ : ℝ) / (4 * (Real.log ℓ) ^ 2 * (Real.log (Real.log ℓ)) ^ 2) := by
          dsimp only [ε]; ring
        rw [hsq, le_div_iff₀ hden_pos]; linarith
      exact hdiv_le.trans (mul_le_mul_of_nonneg_right hrate hℓ_pos.le)
    have hterm2 : Real.exp (-ProbabilityTheory.expSumRate (ε ℓ) * (ℓ : ℝ)) ≤ (ℓ : ℝ) ^ (-d) := by
      calc Real.exp (-ProbabilityTheory.expSumRate (ε ℓ) * (ℓ : ℝ))
          = Real.exp (-(ProbabilityTheory.expSumRate (ε ℓ) * (ℓ : ℝ))) := by congr 1; ring
        _ ≤ Real.exp (-(d * Real.log ℓ)) := Real.exp_le_exp.mpr (neg_le_neg hterm2_arg)
        _ = (ℓ : ℝ) ^ (-d) := by rw [Real.rpow_def_of_pos hℓ_pos]; congr 1; ring
    rw [Real.norm_of_nonneg measureReal_nonneg,
      Real.norm_of_nonneg (Real.rpow_nonneg hℓ_pos.le _)]
    exact hub.trans (by linarith)

/-- **Uniform sublinear-log lower tail of `L_ℓ^+`** (Theorem `\label{thm3.5}` helper): for
`0 < τ₀ < 1`, there exist constants `c > 0`, `C > 0`, and `L₀` such that for all `ℓ ≥ L₀` and
all `τ ∈ (0, τ₀]`, `P(L_ℓ^+ ≤ τ * log ℓ / ℓ) ≤ C * exp (-c * ℓ ^ (1 - τ))`. -/
theorem maxSpacing_sublinear_log_tail {τ₀ : ℝ} (_hτ₀ : 0 < τ₀) (_hτ₁ : τ₀ < 1) :
    ∃ c > 0, ∃ C > 0, ∃ L₀ : ℕ, ∀ ℓ ≥ L₀, ∀ τ ∈ Set.Ioc 0 τ₀,
      (uniformSpacingsLaw ℓ).real {v | maxSpacing v ≤ τ * Real.log ℓ / ℓ} ≤
        C * Real.exp (-c * (ℓ : ℝ) ^ (1 - τ)) := by
  refine ⟨1 / 8, by norm_num, 2, by norm_num, 2, fun ℓ hℓ τ hτ ↦ ?_⟩
  have hℓ1 : 1 ≤ ℓ := by omega
  have hℓ_pos : (0 : ℝ) < ℓ := by positivity
  have hlog_pos : 0 < Real.log ℓ := Real.log_pos (by exact_mod_cast (by omega : 1 < ℓ))
  by_cases hy : τ * Real.log ℓ < 1
  · have hlt : τ * Real.log ℓ / (ℓ : ℝ) < (ℓ : ℝ)⁻¹ := by
      rw [div_eq_mul_inv]
      exact mul_lt_of_lt_one_left (inv_pos.mpr hℓ_pos) hy
    have hzero : uniformSpacingsLaw ℓ {v | maxSpacing v ≤ τ * Real.log ℓ / ℓ} = 0 :=
      measure_mono_null (fun _ hv ↦ not_le_of_gt (lt_of_le_of_lt hv hlt))
        (ae_iff.mp (ae_inv_le_maxSpacing_uniformSpacingsLaw hℓ1))
    rw [measureReal_def, hzero, ENNReal.toReal_zero]
    positivity
  · have hy1 : 1 ≤ τ * Real.log ℓ := not_lt.mp hy
    let y : ℝ := τ * Real.log ℓ
    let ε : ℝ := y⁻¹
    have heps_pos : 0 < ε := inv_pos.mpr (by linarith)
    have heps_le : ε ≤ 1 := inv_le_one_of_one_le₀ hy1
    have hu_nn : 0 ≤ τ * Real.log ℓ / (ℓ : ℝ) := div_nonneg (by linarith) hℓ_pos.le
    have hub := prob_maxSpacing_le_upper hℓ1 hu_nn heps_pos
    have hb_eq : (τ * Real.log ℓ / (ℓ : ℝ)) * (1 + ε) * (ℓ : ℝ) = y + 1 := by
      dsimp only [ε, y]
      field_simp [hℓ_pos.ne', hτ.1.ne', hlog_pos.ne']
    have hrpow_eq : (ℓ : ℝ) * Real.exp (-y) = (ℓ : ℝ) ^ (1 - τ) := by
      rw [Real.rpow_def_of_pos hℓ_pos]
      calc (ℓ : ℝ) * Real.exp (-y)
          = Real.exp (Real.log ℓ) * Real.exp (-y) := by rw [Real.exp_log hℓ_pos]
        _ = Real.exp (Real.log ℓ - y) := by rw [← Real.exp_add, sub_eq_add_neg]
        _ = Real.exp ((1 - τ) * Real.log ℓ) := by dsimp only [y]; congr 1; ring
        _ = Real.exp (Real.log ℓ * (1 - τ)) := by rw [mul_comm]
    have hexp_inv_ge : (1 / 8 : ℝ) ≤ Real.exp (-1) := by
      rw [Real.exp_neg]
      have hexp8 : Real.exp 1 ≤ 8 := Real.exp_one_lt_d9.le.trans (by norm_num)
      exact (one_div_le_one_div_of_le (Real.exp_pos 1) hexp8).trans_eq (one_div (Real.exp 1))
    have hterm1 : Real.exp (-(ℓ : ℝ) * Real.exp (-((τ * Real.log ℓ / (ℓ : ℝ)) * (1 + ε) *
        (ℓ : ℝ)))) ≤ Real.exp (-(1 / 8 : ℝ) * (ℓ : ℝ) ^ (1 - τ)) := by
      rw [hb_eq]
      refine Real.exp_le_exp.mpr ?_
      have heq1 : -(ℓ : ℝ) * Real.exp (-(y + 1)) = -Real.exp (-1) * (ℓ : ℝ) ^ (1 - τ) := by
        rw [← hrpow_eq, neg_add, Real.exp_add]; ring
      rw [heq1]
      exact mul_le_mul_of_nonneg_right (neg_le_neg hexp_inv_ge) (Real.rpow_nonneg hℓ_pos.le _)
    have hterm2 : Real.exp (-ProbabilityTheory.expSumRate ε * (ℓ : ℝ)) ≤
        Real.exp (-(1 / 8 : ℝ) * (ℓ : ℝ) ^ (1 - τ)) := by
      refine Real.exp_le_exp.mpr ?_
      have hquad : y ^ 2 / 2 ≤ Real.exp y := by
        simpa [Nat.factorial] using Real.pow_div_factorial_le_exp y (by linarith) 2
      have hrate_ge : (1 / 8 : ℝ) * Real.exp (-y) ≤ ProbabilityTheory.expSumRate ε := by
        have h1 : (1 / 8 : ℝ) * Real.exp (-y) ≤ ε ^ 2 / 4 := by
          dsimp only [ε]
          rw [Real.exp_neg, inv_pow, div_eq_mul_inv _ (4 : ℝ),
            show (1 / 8 : ℝ) * (Real.exp y)⁻¹ = (8 * Real.exp y)⁻¹ by ring,
            show (y ^ 2)⁻¹ * (4 : ℝ)⁻¹ = (4 * y ^ 2)⁻¹ by ring]
          exact inv_anti₀ (by positivity) (by linarith)
        exact h1.trans (expSumRate_ge_sq_div_four heps_pos.le heps_le)
      have hlhs : (1 / 8 : ℝ) * (ℓ : ℝ) ^ (1 - τ) ≤ ProbabilityTheory.expSumRate ε * (ℓ : ℝ) :=
        calc (1 / 8 : ℝ) * (ℓ : ℝ) ^ (1 - τ)
            = (1 / 8 : ℝ) * Real.exp (-y) * (ℓ : ℝ) := by rw [← hrpow_eq]; ring
          _ ≤ ProbabilityTheory.expSumRate ε * (ℓ : ℝ) :=
              mul_le_mul_of_nonneg_right hrate_ge hℓ_pos.le
      linarith
    exact hub.trans (by linarith)

/-- **Upper tail of `L_ℓ^+`** (Lemma `\label{lem2}`): for any `ω : ℕ → ℝ` with
`ω ℓ → ∞`, `P(L_ℓ^+ ≤ ℓ⁻¹ log (ℓ * ω ℓ)) → 1` and equals `(1 + o₁ ℓ) * exp (-(1 + o₂ ℓ) / ω ℓ)`
for some `o₁, o₂ → 0`. -/
theorem maxSpacing_upperTail_tendsto_one {ω : ℕ → ℝ} (hω : Tendsto ω atTop atTop) :
    Tendsto (fun ℓ ↦ (uniformSpacingsLaw ℓ).real
        {v | maxSpacing v ≤ (ℓ : ℝ)⁻¹ * Real.log ((ℓ : ℝ) * ω ℓ)}) atTop (𝓝 1) ∧
      (∃ o₁ o₂ : ℕ → ℝ, Tendsto o₁ atTop (𝓝 0) ∧ Tendsto o₂ atTop (𝓝 0) ∧
        ∀ᶠ ℓ in atTop, (uniformSpacingsLaw ℓ).real
            {v | maxSpacing v ≤ (ℓ : ℝ)⁻¹ * Real.log ((ℓ : ℝ) * ω ℓ)} =
          (1 + o₁ ℓ) * Real.exp (-(1 + o₂ ℓ) / ω ℓ)) := by
  let p : ℕ → ℝ := fun ℓ ↦ (uniformSpacingsLaw ℓ).real
    {v | maxSpacing v ≤ (ℓ : ℝ)⁻¹ * Real.log ((ℓ : ℝ) * ω ℓ)}
  have h1_sub_le : ∀ᶠ ℓ : ℕ in atTop,
      0 ≤ 1 - p ℓ ∧ 1 - p ℓ ≤ (ℓ : ℝ) ^ (ℓ : ℝ)⁻¹ * (ω ℓ) ^ (-(1 / 2 : ℝ)) := by
    filter_upwards [eventually_ge_atTop 2, hω.eventually_ge_atTop 1] with ℓ hℓ hω1
    have hℓ1 : 1 ≤ ℓ := by omega
    have _ := isProbabilityMeasure_uniformSpacingsLaw hℓ1
    have hℓ_pos : (0 : ℝ) < ℓ := by positivity
    refine ⟨sub_nonneg.mpr measureReal_le_one, ?_⟩
    let u : ℝ := (ℓ : ℝ)⁻¹ * Real.log ((ℓ : ℝ) * ω ℓ)
    have hprod_ge : 2 ≤ (ℓ : ℝ) * ω ℓ := by
      have : (2 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ
      nlinarith
    have hu_nn : 0 ≤ u := mul_nonneg (inv_nonneg.mpr hℓ_pos.le)
      (Real.log_pos (by linarith)).le
    by_cases hu1 : 1 ≤ u
    · have hae_le : ∀ᵐ v ∂uniformSpacingsLaw ℓ, maxSpacing v ≤ u := by
        filter_upwards [ae_pos_uniformSpacingsLaw, ae_sum_eq_one_uniformSpacingsLaw]
          with v hv_pos hv_sum
        exact (maxSpacing_le_iff hℓ1).mpr fun j ↦
          (Finset.single_le_sum (fun i _ ↦ (hv_pos i).le) (Finset.mem_univ j)).trans
            (hv_sum.le.trans hu1)
      have hzero : uniformSpacingsLaw ℓ {v | maxSpacing v ≤ u}ᶜ = 0 :=
        measure_mono_null (fun v hv ↦ by simpa using hv) (ae_iff.mp hae_le)
      have hcompl := measureReal_compl (μ := uniformSpacingsLaw ℓ)
        (measurableSet_le measurable_maxSpacing (measurable_const (a := u)))
      rw [probReal_univ, measureReal_def, hzero, ENNReal.toReal_zero] at hcompl
      have hp_one : p ℓ = 1 := by linarith
      rw [hp_one, sub_self]
      exact mul_nonneg (Real.rpow_nonneg hℓ_pos.le _) (Real.rpow_nonneg (by linarith) _)
    · have hu_mem : u ∈ Set.Icc (0 : ℝ) 1 := ⟨hu_nn, (not_le.mp hu1).le⟩
      have hcompl : 1 - p ℓ ≤ (uniformSpacingsLaw ℓ).real {v | u ≤ maxSpacing v} := by
        rw [show (1 - p ℓ) = (uniformSpacingsLaw ℓ).real {v : Fin ℓ → ℝ | maxSpacing v ≤ u}ᶜ by
          rw [measureReal_compl (measurableSet_le measurable_maxSpacing measurable_const),
            probReal_univ]]
        exact measureReal_mono fun v (hv : ¬ maxSpacing v ≤ u) ↦ (not_le.mp hv).le
      have hpow_le : (1 - u) ^ (ℓ - 1) ≤ Real.exp (-((ℓ - 1 : ℕ) : ℝ) * u) :=
        (pow_le_pow_left₀ (sub_nonneg.mpr hu_mem.2) (Real.one_sub_le_exp_neg u) _).trans_eq
          (by rw [← Real.exp_nat_mul]; congr 1; ring)
      let q : ℝ := ((ℓ : ℝ) - 1) / (ℓ : ℝ)
      have hq_ge : 1 / 2 ≤ q := by
        rw [show q = ((ℓ : ℝ) - 1) / (ℓ : ℝ) from rfl, le_div_iff₀ hℓ_pos]
        linarith [show (2 : ℝ) ≤ (ℓ : ℝ) by exact_mod_cast hℓ]
      have hexp_eq : Real.exp (-((ℓ - 1 : ℕ) : ℝ) * u) = (ℓ : ℝ) ^ (-q) * (ω ℓ) ^ (-q) := by
        rw [Nat.cast_sub hℓ1, Nat.cast_one, ← Real.mul_rpow hℓ_pos.le (by linarith),
          Real.rpow_def_of_pos (by linarith : 0 < (ℓ : ℝ) * ω ℓ)]
        congr 1; dsimp only [u, q]; ring
      have hℓ_pow : (ℓ : ℝ) * (ℓ : ℝ) ^ (-q) = (ℓ : ℝ) ^ (ℓ : ℝ)⁻¹ := by
        rw [Real.rpow_def_of_pos hℓ_pos, Real.rpow_def_of_pos hℓ_pos,
          ← Real.exp_log hℓ_pos, ← Real.exp_add, Real.exp_log hℓ_pos]
        congr 1; dsimp only [q]; field_simp [hℓ_pos.ne']; ring
      have hω_pow : (ω ℓ) ^ (-q) ≤ (ω ℓ) ^ (-(1 / 2 : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le hω1 (by linarith)
      calc 1 - p ℓ
          ≤ (ℓ : ℝ) * (1 - u) ^ (ℓ - 1) := hcompl.trans (prob_maxSpacing_ge_le hℓ1 hu_mem)
        _ ≤ (ℓ : ℝ) * Real.exp (-((ℓ - 1 : ℕ) : ℝ) * u) :=
            mul_le_mul_of_nonneg_left hpow_le hℓ_pos.le
        _ = (ℓ : ℝ) ^ (ℓ : ℝ)⁻¹ * (ω ℓ) ^ (-q) := by rw [hexp_eq, ← mul_assoc, hℓ_pow]
        _ ≤ (ℓ : ℝ) ^ (ℓ : ℝ)⁻¹ * (ω ℓ) ^ (-(1 / 2 : ℝ)) :=
            mul_le_mul_of_nonneg_left hω_pow (Real.rpow_nonneg hℓ_pos.le _)
  have hℓ_inv_tend : Tendsto (fun ℓ : ℕ ↦ (ℓ : ℝ) ^ (ℓ : ℝ)⁻¹) atTop (𝓝 1) := by
    have hlog_div : Tendsto (fun ℓ : ℕ ↦ Real.log ℓ / (ℓ : ℝ)) atTop (𝓝 0) :=
      tendsto_log_div_id.comp tendsto_natCast_atTop_atTop
    have hexp_eq : ∀ᶠ ℓ : ℕ in atTop, (ℓ : ℝ) ^ (ℓ : ℝ)⁻¹ = Real.exp (Real.log ℓ / (ℓ : ℝ)) := by
      filter_upwards [eventually_ge_atTop 1] with ℓ hℓ
      rw [Real.rpow_def_of_pos (by positivity : (0 : ℝ) < ℓ), ← div_eq_mul_inv]
    exact Tendsto.congr' (EventuallyEq.symm hexp_eq)
      (by simpa [Function.comp_def] using (Real.continuous_exp.tendsto 0).comp hlog_div)
  have hbound_tend : Tendsto (fun ℓ : ℕ ↦ (ℓ : ℝ) ^ (ℓ : ℝ)⁻¹ * (ω ℓ) ^ (-(1 / 2 : ℝ)))
      atTop (𝓝 0) := by simpa using hℓ_inv_tend.mul (tendsto_rpow_neg_half.comp hω)
  have h1_sub_tend : Tendsto (fun ℓ ↦ 1 - p ℓ) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hbound_tend
      (h1_sub_le.mono fun _ h ↦ h.1) (h1_sub_le.mono fun _ h ↦ h.2)
  have hp_tend : Tendsto p atTop (𝓝 1) := by
    simpa only [sub_sub_cancel, sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub h1_sub_tend
  refine ⟨hp_tend, fun ℓ ↦ p ℓ * Real.exp (1 / ω ℓ) - 1, fun _ ↦ 0, ?_, tendsto_const_nhds, ?_⟩
  · have hinv : Tendsto (fun ℓ ↦ 1 / ω ℓ) atTop (𝓝 0) := tendsto_const_nhds.div_atTop hω
    simpa using (hp_tend.mul ((Real.continuous_exp.tendsto 0).comp hinv)).sub_const 1
  · refine .of_forall fun ℓ ↦ ?_
    simp only [add_sub_cancel, add_zero, neg_div]
    rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]

/-- **Convergence in probability `L_ℓ^+ / (ℓ⁻¹ log ℓ) →_p 1`** (Lemma `\label{lem2}` part 1). -/
theorem tendstoInProb_maxSpacing_div {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun ℓ ↦ (uniformSpacingsLaw ℓ).real
        {v | ε ≤ |maxSpacing v / ((ℓ : ℝ)⁻¹ * Real.log ℓ) - 1|}) atTop (𝓝 0) := by
  let a : ℕ → ℝ := fun ℓ ↦ (ℓ : ℝ)⁻¹ * Real.log ℓ
  let ω : ℕ → ℝ := fun ℓ ↦ (ℓ : ℝ) ^ (ε / 2)
  have hω_top : Tendsto ω atTop atTop :=
    (tendsto_rpow_atTop (half_pos hε)).comp tendsto_natCast_atTop_atTop
  have hupper_tend : Tendsto (fun ℓ ↦
      1 - (uniformSpacingsLaw ℓ).real {v | maxSpacing v ≤ (ℓ : ℝ)⁻¹ * Real.log ((ℓ : ℝ) * ω ℓ)})
      atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub (maxSpacing_upperTail_tendsto_one hω_top).1
  have hlog_top : Tendsto (fun ℓ : ℕ ↦ Real.log ℓ) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  let loProb : ℕ → ℝ := fun ℓ ↦
    (uniformSpacingsLaw ℓ).real {v | maxSpacing v ≤ (1 - ε) * a ℓ}
  have hlo_tend : Tendsto loProb atTop (𝓝 0) := by
    by_cases h1ε : 1 - ε ≤ 0
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop 2] with ℓ hℓ
      have hℓ1 : 1 ≤ ℓ := by omega
      have hℓ_pos : (0 : ℝ) < ℓ := by positivity
      have ha_pos : 0 < a ℓ := mul_pos (inv_pos.mpr hℓ_pos)
        (Real.log_pos (by exact_mod_cast (by omega : 1 < ℓ)))
      have hlt : (1 - ε) * a ℓ < (ℓ : ℝ)⁻¹ :=
        (mul_nonpos_of_nonpos_of_nonneg h1ε ha_pos.le).trans_lt (inv_pos.mpr hℓ_pos)
      have hzero : uniformSpacingsLaw ℓ {v | maxSpacing v ≤ (1 - ε) * a ℓ} = 0 :=
        measure_mono_null (fun _ hv ↦ not_le_of_gt (lt_of_le_of_lt hv hlt))
          (ae_iff.mp (ae_inv_le_maxSpacing_uniformSpacingsLaw hℓ1))
      symm
      dsimp only [loProb]
      rw [measureReal_def, hzero, ENNReal.toReal_zero]
    · have hbigO := maxSpacing_lowerTail_isBigO (ρ := 1) (d := 1 / 2) one_pos
        (by linarith [Real.exp_one_gt_d9])
      have hrpow_tend : Tendsto (fun ℓ : ℕ ↦ (ℓ : ℝ) ^ (-(1 / 2 : ℝ))) atTop (𝓝 0) :=
        tendsto_rpow_neg_half.comp tendsto_natCast_atTop_atTop
      have htail_tend := hbigO.trans_tendsto hrpow_tend
      have hmono_ev : ∀ᶠ ℓ : ℕ in atTop,
          loProb ℓ ≤ (uniformSpacingsLaw ℓ).real
            {v | maxSpacing v ≤ (ℓ : ℝ)⁻¹ * (Real.log ((ℓ : ℝ) / Real.log ℓ) - 1)} := by
        filter_upwards [eventually_ge_atTop 2,
          (tendsto_log_div_id.comp hlog_top).eventually_lt_const (half_pos hε),
          hlog_top.eventually_ge_atTop (2 / ε)] with ℓ hℓ hdiv hlog_ge
        have _ := isProbabilityMeasure_uniformSpacingsLaw (by omega : 1 ≤ ℓ)
        have hℓ_pos : (0 : ℝ) < ℓ := by positivity
        have hlog_pos : 0 < Real.log ℓ := Real.log_pos (by exact_mod_cast (by omega : 1 < ℓ))
        have hdiv_lt : Real.log (Real.log ℓ) < (ε / 2) * Real.log ℓ := by
          dsimp only [Function.comp_def] at hdiv
          rwa [div_lt_iff₀ hlog_pos] at hdiv
        have h1 : 1 ≤ (ε / 2) * Real.log ℓ := (div_le_iff₀' (half_pos hε)).mp (by linarith)
        have hcmp : (1 - ε) * a ℓ ≤ (ℓ : ℝ)⁻¹ * (Real.log ((ℓ : ℝ) / Real.log ℓ) - 1) := by
          dsimp only [a]
          rw [Real.log_div hℓ_pos.ne' hlog_pos.ne', mul_comm (1 - ε) _, mul_assoc]
          exact mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.mpr hℓ_pos.le)
        exact measureReal_mono fun _ hv ↦ hv.trans hcmp
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htail_tend
        (.of_forall fun _ ↦ measureReal_nonneg) hmono_ev
  have hsum_tend : Tendsto (fun ℓ ↦
      loProb ℓ + (1 - (uniformSpacingsLaw ℓ).real
        {v | maxSpacing v ≤ (ℓ : ℝ)⁻¹ * Real.log ((ℓ : ℝ) * ω ℓ)})) atTop (𝓝 0) := by
    simpa using hlo_tend.add hupper_tend
  have hle_ev : ∀ᶠ ℓ : ℕ in atTop,
      (uniformSpacingsLaw ℓ).real {v | ε ≤ |maxSpacing v / a ℓ - 1|} ≤
        loProb ℓ + (1 - (uniformSpacingsLaw ℓ).real
          {v | maxSpacing v ≤ (ℓ : ℝ)⁻¹ * Real.log ((ℓ : ℝ) * ω ℓ)}) := by
    filter_upwards [eventually_ge_atTop 2] with ℓ hℓ
    have _ := isProbabilityMeasure_uniformSpacingsLaw (by omega : 1 ≤ ℓ)
    have hℓ_pos : (0 : ℝ) < ℓ := by positivity
    have hlog_pos : 0 < Real.log ℓ := Real.log_pos (by exact_mod_cast (by omega : 1 < ℓ))
    have ha_pos : 0 < a ℓ := mul_pos (inv_pos.mpr hℓ_pos) hlog_pos
    have hthresh : (ℓ : ℝ)⁻¹ * Real.log ((ℓ : ℝ) * ω ℓ) < (1 + ε) * a ℓ := by
      have hlog_eq : Real.log ((ℓ : ℝ) * ω ℓ) = (1 + ε / 2) * Real.log ℓ := by
        dsimp only [ω]
        rw [Real.log_mul hℓ_pos.ne' (Real.rpow_pos_of_pos hℓ_pos _).ne', Real.log_rpow hℓ_pos]
        ring
      have heq : (ℓ : ℝ)⁻¹ * Real.log ((ℓ : ℝ) * ω ℓ) = (1 + ε / 2) * a ℓ := by
        dsimp only [a]; rw [hlog_eq]; ring
      rw [heq]
      exact mul_lt_mul_of_pos_right (by linarith) ha_pos
    have hsub : {v : Fin ℓ → ℝ | ε ≤ |maxSpacing v / a ℓ - 1|} ⊆
        {v | maxSpacing v ≤ (1 - ε) * a ℓ} ∪
          {v | maxSpacing v ≤ (ℓ : ℝ)⁻¹ * Real.log ((ℓ : ℝ) * ω ℓ)}ᶜ := by
      intro v (hv : ε ≤ |maxSpacing v / a ℓ - 1|)
      rcases le_abs.mp hv with h1 | h2
      · right
        simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le]
        have hv_ge : (1 + ε) * a ℓ ≤ maxSpacing v := by
          have := (le_div_iff₀ ha_pos).mp (by linarith : 1 + ε ≤ maxSpacing v / a ℓ)
          linarith
        exact hthresh.trans_le hv_ge
      · left
        exact (div_le_iff₀ ha_pos).mp (by linarith)
    have hcompl_eq : 1 - (uniformSpacingsLaw ℓ).real
        {v | maxSpacing v ≤ (ℓ : ℝ)⁻¹ * Real.log ((ℓ : ℝ) * ω ℓ)} =
        (uniformSpacingsLaw ℓ).real
          {v | maxSpacing v ≤ (ℓ : ℝ)⁻¹ * Real.log ((ℓ : ℝ) * ω ℓ)}ᶜ := by
      rw [measureReal_compl (measurableSet_le measurable_maxSpacing measurable_const),
        probReal_univ]
    rw [hcompl_eq]
    exact (measureReal_mono hsub).trans (measureReal_union_le _ _)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum_tend
    (.of_forall fun _ ↦ measureReal_nonneg) hle_ev

end Papers.arxiv_2406_10319

end
