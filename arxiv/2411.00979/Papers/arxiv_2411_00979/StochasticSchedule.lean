module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jelena Diakonikolas, "A Block Coordinate
   and Variance-Reduced Method for Generalized Variational Inequalities of Minty Type",
   arXiv:2411.00979v1, https://arxiv.org/abs/2411.00979. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Process.Filtration
public import Papers.arxiv_2411_00979.Algorithm

import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.Probability.ConditionalExpectation
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.ProbabilityMassFunction.Constructions
import Mathlib.Probability.ProductMeasure

/-!
# Stochastic Sampling Schedule and Filtration Structure for REM (`arXiv:2411.00979`)

Formalizes the filtered sampling schedule `IsRemSampling` for Algorithm 1 (`alg:main`), a canonical
product probability realization `remCanonMeasure` with filtrations `remCanonFiltration` and
`remCanonFiltrationPlus` on `ℕ → Fin m`, stochastic REM iterates (`remX`, `remZ`, `remFhat`,
`remFtildeEntry`, `remFtilde`, `remAvgX`), adaptedness and `L^p` integrability via finite-history
factorization, and conditional expectation / expectation identities for independent finite draws.

## Main declarations

- `IsRemSampling`, `isRemSampling_iff`: two-stage filtration and independent sampling laws `p`, `q`.
- `remCanonMeasure`, `remCanonFiltration`, `remCanonFiltrationPlus`, `isRemSampling_canon`:
  canonical `Measure.infinitePi` realization of `IsRemSampling`.
- `remX`, `remZ`, `remFhat`, `remFtildeEntry`, `remFtilde`, `remAvgX`: stochastic Algorithm 1
  processes.
- `stronglyMeasurable_remX`, `stronglyMeasurable_remX_pre`, `stronglyMeasurable_remFhat`,
  `stronglyMeasurable_remFtildeEntry`, `stronglyMeasurable_remFtilde`,
  `stronglyMeasurable_remAvgX`, `memLp_remX`, `memLp_remFtildeEntry`, `memLp_remFtilde`,
  `memLp_remFhat`: adaptedness and `L^p` regularity.
- `condExp_comp_indep_fin`, `integral_comp_indep_fin`, `integral_real_comp_indep_fin`:
  conditional expectation and expectation formulas for independent `Fin m`-valued choices.

## Source correspondence

Read against `main.tex` (`sec:algo`, `sec:gap-est-conv-analysis`,
`arXiv:2411.00979v1`):

- `Algorithm 1`, lines 5 and 9: `IsRemSampling`, `isRemSampling_canon`,
  `remX`, `remZ`, `remFhat`, `remFtildeEntry`, `remFtilde`, `remAvgX`.
- `\cF_i`, `\cF_{i+}` in Lemma~\ref{claim:rec-var} and Lemma~\ref{lemma:error-bnd}:
  `stronglyMeasurable_remX`, `stronglyMeasurable_remFtilde`, `condExp_comp_indep_fin`,
  `integral_comp_indep_fin`.

## Formalization notes

None.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal InnerProductSpace Topology

namespace Papers.arxiv_2411_00979

section SamplingModel

/-- Filtered sampling schedule for Algorithm 1 (`alg:main`): at each iteration `k`, `J k` is drawn
independently of `ℱ k` with distribution `p` and is `ℱp k`-measurable, while `J' k` is drawn
independently of `ℱp k` with distribution `q` and is `ℱ (k + 1)`-measurable. -/
def IsRemSampling {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (μ : Measure Ω) (ℱ ℱp : Filtration ℕ mΩ) {m : ℕ}
    (p q : Fin m → ℝ) (J J' : ℕ → Ω → Fin m) : Prop :=
  IsProbabilityMeasure μ ∧
    (∀ k, ℱ k ≤ ℱp k) ∧
    (∀ k, ℱp k ≤ ℱ (k + 1)) ∧
    (∀ k, Measurable[ℱp k] (J k)) ∧
    (∀ k, Measurable[ℱ (k + 1)] (J' k)) ∧
    (∀ k, Indep (MeasurableSpace.comap (J k) inferInstance) (ℱ k) μ) ∧
    (∀ k, Indep (MeasurableSpace.comap (J' k) inferInstance) (ℱp k) μ) ∧
    (∀ k j, μ.real (J k ⁻¹' {j}) = p j) ∧
    (∀ k j, μ.real (J' k ⁻¹' {j}) = q j)

@[grind =]
theorem isRemSampling_iff {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} {ℱ ℱp : Filtration ℕ mΩ} {m : ℕ}
    {p q : Fin m → ℝ} {J J' : ℕ → Ω → Fin m} :
    IsRemSampling μ ℱ ℱp p q J J' ↔
      IsProbabilityMeasure μ ∧
        (∀ k, ℱ k ≤ ℱp k) ∧
        (∀ k, ℱp k ≤ ℱ (k + 1)) ∧
        (∀ k, Measurable[ℱp k] (J k)) ∧
        (∀ k, Measurable[ℱ (k + 1)] (J' k)) ∧
        (∀ k, Indep (MeasurableSpace.comap (J k) inferInstance) (ℱ k) μ) ∧
        (∀ k, Indep (MeasurableSpace.comap (J' k) inferInstance) (ℱp k) μ) ∧
        (∀ k j, μ.real (J k ⁻¹' {j}) = p j) ∧
        (∀ k j, μ.real (J' k ⁻¹' {j}) = q j) :=
  Iff.rfl

theorem IsRemSampling.isProbabilityMeasure {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} {ℱ ℱp : Filtration ℕ mΩ} {m : ℕ}
    {p q : Fin m → ℝ} {J J' : ℕ → Ω → Fin m}
    (hs : IsRemSampling μ ℱ ℱp p q J J') : IsProbabilityMeasure μ :=
  hs.1

theorem IsRemSampling.le_plus {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} {ℱ ℱp : Filtration ℕ mΩ} {m : ℕ}
    {p q : Fin m → ℝ} {J J' : ℕ → Ω → Fin m}
    (hs : IsRemSampling μ ℱ ℱp p q J J') (k : ℕ) : ℱ k ≤ ℱp k :=
  hs.2.1 k

theorem IsRemSampling.plus_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} {ℱ ℱp : Filtration ℕ mΩ} {m : ℕ}
    {p q : Fin m → ℝ} {J J' : ℕ → Ω → Fin m}
    (hs : IsRemSampling μ ℱ ℱp p q J J') (k : ℕ) : ℱp k ≤ ℱ (k + 1) :=
  hs.2.2.1 k

theorem IsRemSampling.measurable_J {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} {ℱ ℱp : Filtration ℕ mΩ} {m : ℕ}
    {p q : Fin m → ℝ} {J J' : ℕ → Ω → Fin m}
    (hs : IsRemSampling μ ℱ ℱp p q J J') (k : ℕ) : Measurable[ℱp k] (J k) :=
  hs.2.2.2.1 k

theorem IsRemSampling.measurable_J' {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} {ℱ ℱp : Filtration ℕ mΩ} {m : ℕ}
    {p q : Fin m → ℝ} {J J' : ℕ → Ω → Fin m}
    (hs : IsRemSampling μ ℱ ℱp p q J J') (k : ℕ) : Measurable[ℱ (k + 1)] (J' k) :=
  hs.2.2.2.2.1 k

theorem IsRemSampling.indep_J {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} {ℱ ℱp : Filtration ℕ mΩ} {m : ℕ}
    {p q : Fin m → ℝ} {J J' : ℕ → Ω → Fin m}
    (hs : IsRemSampling μ ℱ ℱp p q J J') (k : ℕ) :
    Indep (MeasurableSpace.comap (J k) inferInstance) (ℱ k) μ :=
  hs.2.2.2.2.2.1 k

theorem IsRemSampling.indep_J' {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} {ℱ ℱp : Filtration ℕ mΩ} {m : ℕ}
    {p q : Fin m → ℝ} {J J' : ℕ → Ω → Fin m}
    (hs : IsRemSampling μ ℱ ℱp p q J J') (k : ℕ) :
    Indep (MeasurableSpace.comap (J' k) inferInstance) (ℱp k) μ :=
  hs.2.2.2.2.2.2.1 k

theorem IsRemSampling.law_J {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} {ℱ ℱp : Filtration ℕ mΩ} {m : ℕ}
    {p q : Fin m → ℝ} {J J' : ℕ → Ω → Fin m}
    (hs : IsRemSampling μ ℱ ℱp p q J J') (k : ℕ) (j : Fin m) :
    μ.real (J k ⁻¹' {j}) = p j :=
  hs.2.2.2.2.2.2.2.1 k j

theorem IsRemSampling.law_J' {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} {ℱ ℱp : Filtration ℕ mΩ} {m : ℕ}
    {p q : Fin m → ℝ} {J J' : ℕ → Ω → Fin m}
    (hs : IsRemSampling μ ℱ ℱp p q J J') (k : ℕ) (j : Fin m) :
    μ.real (J' k ⁻¹' {j}) = q j :=
  hs.2.2.2.2.2.2.2.2 k j

private noncomputable def finMeasureOfProbs {m : ℕ} (w : Fin m → ℝ) : Measure (Fin m) := by
  classical
  exact if hw : (∀ j, 0 ≤ w j) ∧ ∑ j, w j = 1 then
    (PMF.ofFintype (fun j ↦ ENNReal.ofReal (w j))
      (by rw [← ENNReal.ofReal_sum_of_nonneg (fun j _ ↦ hw.1 j), hw.2,
        ENNReal.ofReal_one])).toMeasure
  else 0

private lemma isProbabilityMeasure_finMeasureOfProbs {m : ℕ} {w : Fin m → ℝ}
    (hw_nn : ∀ j, 0 ≤ w j) (hw_sum : ∑ j, w j = 1) :
    IsProbabilityMeasure (finMeasureOfProbs w) := by
  classical
  rw [finMeasureOfProbs, dite_eq_left_of_eq_true (eq_true ⟨hw_nn, hw_sum⟩)]
  exact PMF.toMeasure.isProbabilityMeasure _

private lemma finMeasureOfProbs_real_singleton {m : ℕ} {w : Fin m → ℝ}
    (hw_nn : ∀ j, 0 ≤ w j) (hw_sum : ∑ j, w j = 1) (j : Fin m) :
    (finMeasureOfProbs w).real {j} = w j := by
  classical
  rw [finMeasureOfProbs, dite_eq_left_of_eq_true (eq_true ⟨hw_nn, hw_sum⟩),
    Measure.real, PMF.toMeasure_ofFintype_apply _ _ (measurableSet_singleton j),
    tsum_fintype, Finset.sum_eq_single j]
  · simp [ENNReal.toReal_ofReal (hw_nn j)]
  · intro j' _ hne
    exact Set.indicator_of_notMem (by simpa using hne) _
  · intro hj
    exact absurd (Finset.mem_univ j) hj

/-- Canonical product probability measure on `ℕ → Fin m` realizing independent `(J_k, J'_k)` with
laws `p` on even coordinates `2k` and `q` on odd coordinates `2k + 1`. -/
noncomputable def remCanonMeasure {m : ℕ} (p q : Fin m → ℝ) : Measure (ℕ → Fin m) :=
  Measure.infinitePi fun n ↦ if Even n then finMeasureOfProbs p else finMeasureOfProbs q

/-- Pre-choice filtration `ℱ_k` on `ℕ → Fin m` generated by coordinates `< 2k`. -/
def remCanonFiltration (m : ℕ) :
    Filtration ℕ (MeasurableSpace.pi : MeasurableSpace (ℕ → Fin m)) where
  seq k := Filtration.piFinset (Finset.range (2 * k))
  mono' _ _ h := Filtration.piFinset.mono (Finset.range_mono (Nat.mul_le_mul_left 2 h))
  le' k := Filtration.piFinset.le (Finset.range (2 * k))

/-- Mid-iteration filtration `ℱp_k` on `ℕ → Fin m` generated by coordinates `< 2k + 1`. -/
def remCanonFiltrationPlus (m : ℕ) :
    Filtration ℕ (MeasurableSpace.pi : MeasurableSpace (ℕ → Fin m)) where
  seq k := Filtration.piFinset (Finset.range (2 * k + 1))
  mono' _ _ h := Filtration.piFinset.mono (Finset.range_mono (by omega))
  le' k := Filtration.piFinset.le (Finset.range (2 * k + 1))

/-- Canonical `(J, J')` coordinate processes satisfy `IsRemSampling` on `ℕ → Fin m`. -/
theorem isRemSampling_canon {m : ℕ} {p q : Fin m → ℝ}
    (hp_nn : ∀ j, 0 ≤ p j) (hp_sum : ∑ j, p j = 1)
    (hq_nn : ∀ j, 0 ≤ q j) (hq_sum : ∑ j, q j = 1) :
    IsRemSampling (remCanonMeasure p q) (remCanonFiltration m) (remCanonFiltrationPlus m)
      p q (fun k ω ↦ ω (2 * k)) (fun k ω ↦ ω (2 * k + 1)) := by
  have : ∀ n : ℕ, IsProbabilityMeasure
      (if Even n then finMeasureOfProbs p else finMeasureOfProbs q) := fun n ↦ by
    split_ifs
    · exact isProbabilityMeasure_finMeasureOfProbs hp_nn hp_sum
    · exact isProbabilityMeasure_finMeasureOfProbs hq_nn hq_sum
  have hprob : IsProbabilityMeasure (remCanonMeasure p q) := by
    dsimp only [remCanonMeasure]
    infer_instance
  have h_iindep : iIndepFun (fun n (ω : ℕ → Fin m) ↦ ω n) (remCanonMeasure p q) :=
    iIndepFun_infinitePi (fun _ ↦ measurable_id)
  have hcoord_meas : ∀ {n : ℕ} {s : Finset ℕ}, n ∈ s →
      Measurable[Filtration.piFinset (X := fun _ : ℕ ↦ Fin m) s] (fun ω ↦ ω n) := by
    intro n s hn
    change Measurable[MeasurableSpace.pi.comap (s.restrict (π := fun _ : ℕ ↦ Fin m))]
      ((fun f : ↥s → Fin m ↦ f ⟨n, hn⟩) ∘ (s.restrict (π := fun _ : ℕ ↦ Fin m)))
    exact (measurable_pi_apply ⟨n, hn⟩).comp
      (comap_measurable (s.restrict (π := fun _ : ℕ ↦ Fin m)))
  have hcoord_indep : ∀ {n : ℕ} {s : Finset ℕ}, n ∉ s →
      Indep (MeasurableSpace.comap (fun ω : ℕ → Fin m ↦ ω n) inferInstance)
        (Filtration.piFinset (X := fun _ : ℕ ↦ Fin m) s) (remCanonMeasure p q) := by
    intro n s hns
    have hind : Indep
        (⨆ i ∈ ({n} : Set ℕ), MeasurableSpace.comap (fun ω : ℕ → Fin m ↦ ω i) inferInstance)
        (⨆ i ∈ (s : Set ℕ), MeasurableSpace.comap (fun ω : ℕ → Fin m ↦ ω i) inferInstance)
        (remCanonMeasure p q) :=
      indep_iSup_of_disjoint (fun k ↦ (measurable_pi_apply k).comap_le) h_iindep (by simpa)
    rw [iSup_singleton] at hind
    refine indep_of_indep_of_le_right hind ?_
    change MeasurableSpace.comap (s.restrict (π := fun _ : ℕ ↦ Fin m)) MeasurableSpace.pi ≤ _
    rw [MeasurableSpace.pi, MeasurableSpace.comap_iSup, iSup_le_iff]
    intro i
    rw [MeasurableSpace.comap_comp]
    exact le_biSup (fun j ↦ MeasurableSpace.comap
      (fun ω : ℕ → Fin m ↦ ω j) inferInstance) i.2
  refine ⟨hprob, fun k ↦ ?_, fun k ↦ ?_, fun k ↦ ?_, fun k ↦ ?_, fun k ↦ ?_, fun k ↦ ?_,
      fun k j ↦ ?_, fun k j ↦ ?_⟩
  · exact Filtration.piFinset.mono (Finset.range_mono (by omega))
  · exact Filtration.piFinset.mono (Finset.range_mono (by omega))
  · exact hcoord_meas (Finset.mem_range.mpr (by omega))
  · exact hcoord_meas (Finset.mem_range.mpr (by omega))
  · exact hcoord_indep (by simp)
  · exact hcoord_indep (by simp)
  · have hmap : (remCanonMeasure p q).map (fun ω ↦ ω (2 * k)) = finMeasureOfProbs p := by
      rw [remCanonMeasure, Measure.infinitePi_map_eval]
      simp
    rw [Measure.real, ← Measure.map_apply (measurable_pi_apply (2 * k))
      (measurableSet_singleton j), hmap]
    exact finMeasureOfProbs_real_singleton hp_nn hp_sum j
  · have hmap : (remCanonMeasure p q).map (fun ω ↦ ω (2 * k + 1)) = finMeasureOfProbs q := by
      rw [remCanonMeasure, Measure.infinitePi_map_eval]
      simp [Nat.not_even_bit1]
    rw [Measure.real, ← Measure.map_apply (measurable_pi_apply (2 * k + 1))
      (measurableSet_singleton j), hmap]
    exact finMeasureOfProbs_real_singleton hq_nn hq_sum j

end SamplingModel

section StochasticIterates

variable {Ω E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Stochastic iterate `x_k(ω)` of Algorithm 1. -/
noncomputable def remX (domG : Set E) {m : ℕ} (Fcomp : Fin m → E → E)
    (g ψ : E → ℝ) (x₀ : E) (p : Fin m → ℝ) (a : ℕ → ℝ)
    (J J' : ℕ → Ω → Fin m) (k : ℕ) (ω : Ω) : E :=
  remXDet domG Fcomp g ψ x₀ p a (fun i ↦ J i ω) (fun i ↦ J' i ω) k

/-- Stochastic dual vector `z_k(ω)` of Algorithm 1. -/
noncomputable def remZ (domG : Set E) {m : ℕ} (Fcomp : Fin m → E → E)
    (g ψ : E → ℝ) (x₀ : E) (p : Fin m → ℝ) (a : ℕ → ℝ)
    (J J' : ℕ → Ω → Fin m) (k : ℕ) (ω : Ω) : E :=
  remZDet domG Fcomp g ψ x₀ p a (fun i ↦ J i ω) (fun i ↦ J' i ω) k

/-- Stochastic extrapolated operator `\widehat{F}_k(ω)` of Algorithm 1. -/
noncomputable def remFhat (domG : Set E) {m : ℕ} (Fcomp : Fin m → E → E)
    (g ψ : E → ℝ) (x₀ : E) (p : Fin m → ℝ) (a : ℕ → ℝ)
    (J J' : ℕ → Ω → Fin m) (k : ℕ) (ω : Ω) : E :=
  remFhatDet domG Fcomp g ψ x₀ p a (fun i ↦ J i ω) (fun i ↦ J' i ω) k

/-- Stochastic estimator entry `\widetilde{F}_{k, j}(ω)` of Algorithm 1. -/
noncomputable def remFtildeEntry (domG : Set E) {m : ℕ} (Fcomp : Fin m → E → E)
    (g ψ : E → ℝ) (x₀ : E) (p : Fin m → ℝ) (a : ℕ → ℝ)
    (J J' : ℕ → Ω → Fin m) (k : ℕ) (j : Fin m) (ω : Ω) : E :=
  remFtildeEntryDet domG Fcomp g ψ x₀ p a (fun i ↦ J i ω) (fun i ↦ J' i ω) k j

/-- Stochastic full estimator `\widetilde{F}_k(ω)` of Algorithm 1. -/
noncomputable def remFtilde (domG : Set E) {m : ℕ} (Fcomp : Fin m → E → E)
    (g ψ : E → ℝ) (x₀ : E) (p : Fin m → ℝ) (a : ℕ → ℝ)
    (J J' : ℕ → Ω → Fin m) (k : ℕ) (ω : Ω) : E :=
  remFtildeDet domG Fcomp g ψ x₀ p a (fun i ↦ J i ω) (fun i ↦ J' i ω) k

/-- Stochastic weighted ergodic average `\bar{x}_k(ω)` of Algorithm 1. -/
noncomputable def remAvgX (domG : Set E) {m : ℕ} (Fcomp : Fin m → E → E)
    (g ψ : E → ℝ) (x₀ : E) (p : Fin m → ℝ) (a : ℕ → ℝ)
    (J J' : ℕ → Ω → Fin m) (k : ℕ) (ω : Ω) : E :=
  remAvgXDet domG Fcomp g ψ x₀ p a (fun i ↦ J i ω) (fun i ↦ J' i ω) k

@[grind =]
theorem remX_apply (domG : Set E) {m : ℕ} (Fcomp : Fin m → E → E)
    (g ψ : E → ℝ) (x₀ : E) (p : Fin m → ℝ) (a : ℕ → ℝ)
    (J J' : ℕ → Ω → Fin m) (k : ℕ) (ω : Ω) :
    remX domG Fcomp g ψ x₀ p a J J' k ω =
      remXDet domG Fcomp g ψ x₀ p a (fun i ↦ J i ω) (fun i ↦ J' i ω) k := by
  rfl

@[grind =]
theorem remZ_apply (domG : Set E) {m : ℕ} (Fcomp : Fin m → E → E)
    (g ψ : E → ℝ) (x₀ : E) (p : Fin m → ℝ) (a : ℕ → ℝ)
    (J J' : ℕ → Ω → Fin m) (k : ℕ) (ω : Ω) :
    remZ domG Fcomp g ψ x₀ p a J J' k ω =
      remZDet domG Fcomp g ψ x₀ p a (fun i ↦ J i ω) (fun i ↦ J' i ω) k := by
  rfl

@[grind =]
theorem remFhat_apply (domG : Set E) {m : ℕ} (Fcomp : Fin m → E → E)
    (g ψ : E → ℝ) (x₀ : E) (p : Fin m → ℝ) (a : ℕ → ℝ)
    (J J' : ℕ → Ω → Fin m) (k : ℕ) (ω : Ω) :
    remFhat domG Fcomp g ψ x₀ p a J J' k ω =
      remFhatDet domG Fcomp g ψ x₀ p a (fun i ↦ J i ω) (fun i ↦ J' i ω) k := by
  rfl

@[grind =]
theorem remFtildeEntry_apply (domG : Set E) {m : ℕ} (Fcomp : Fin m → E → E)
    (g ψ : E → ℝ) (x₀ : E) (p : Fin m → ℝ) (a : ℕ → ℝ)
    (J J' : ℕ → Ω → Fin m) (k : ℕ) (j : Fin m) (ω : Ω) :
    remFtildeEntry domG Fcomp g ψ x₀ p a J J' k j ω =
      remFtildeEntryDet domG Fcomp g ψ x₀ p a (fun i ↦ J i ω) (fun i ↦ J' i ω) k j := by
  rfl

@[grind =]
theorem remFtilde_apply (domG : Set E) {m : ℕ} (Fcomp : Fin m → E → E)
    (g ψ : E → ℝ) (x₀ : E) (p : Fin m → ℝ) (a : ℕ → ℝ)
    (J J' : ℕ → Ω → Fin m) (k : ℕ) (ω : Ω) :
    remFtilde domG Fcomp g ψ x₀ p a J J' k ω =
      remFtildeDet domG Fcomp g ψ x₀ p a (fun i ↦ J i ω) (fun i ↦ J' i ω) k := by
  rfl

@[grind =]
theorem remAvgX_apply (domG : Set E) {m : ℕ} (Fcomp : Fin m → E → E)
    (g ψ : E → ℝ) (x₀ : E) (p : Fin m → ℝ) (a : ℕ → ℝ)
    (J J' : ℕ → Ω → Fin m) (k : ℕ) (ω : Ω) :
    remAvgX domG Fcomp g ψ x₀ p a J J' k ω =
      remAvgXDet domG Fcomp g ψ x₀ p a (fun i ↦ J i ω) (fun i ↦ J' i ω) k := by
  rfl

/-- Any map factoring through a `Finite` measurable map `φ : Ω → α` is strongly measurable. -/
theorem stronglyMeasurable_of_comp_finite {α G : Type*} [Finite α] [MeasurableSpace α]
    [MeasurableSingletonClass α] [NormedAddCommGroup G]
    (m' : MeasurableSpace Ω) {φ : Ω → α} (hφ : Measurable[m'] φ) (f : α → G) :
    StronglyMeasurable[m'] (fun ω ↦ f (φ ω)) := by
  classical
  have : Fintype α := Fintype.ofFinite α
  have hsum : (fun ω ↦ f (φ ω)) = ∑ a : α, (φ ⁻¹' {a}).indicator (fun _ ↦ f a) := by
    ext ω
    rw [Finset.sum_apply, Finset.sum_eq_single (φ ω)]
    · simp
    · intro a _ hne
      by_cases hω : φ ω = a
      · exact absurd hω.symm hne
      · simp [hω]
    · intro h
      exact absurd (Finset.mem_univ (φ ω)) h
  rw [hsum]
  exact Finset.stronglyMeasurable_sum Finset.univ fun a _ ↦
    stronglyMeasurable_const.indicator (hφ (measurableSet_singleton a))

/-- Any map factoring through a `Finite` measurable map `φ : Ω → α` lies in `L^p(μ)` for any
`p : ℝ≥0∞` under a probability measure `μ`. -/
theorem memLp_of_comp_finite {α G : Type*} [Finite α] [MeasurableSpace α]
    [MeasurableSingletonClass α] [NormedAddCommGroup G]
    [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {φ : Ω → α} (hφ : Measurable φ) (f : α → G) (p : ℝ≥0∞) :
    MemLp (fun ω ↦ f (φ ω)) p μ := by
  classical
  have : Fintype α := Fintype.ofFinite α
  have hsm : StronglyMeasurable (fun ω ↦ f (φ ω)) :=
    stronglyMeasurable_of_comp_finite mΩ hφ f
  rcases isEmpty_or_nonempty α with h_empty | _
  · by_cases hΩ : Nonempty Ω
    · exact False.elim (h_empty.false (φ hΩ.some))
    · have hzero : (fun ω ↦ f (φ ω)) = 0 := funext fun ω ↦ absurd ⟨ω⟩ hΩ
      rw [hzero]
      exact MemLp.zero
  · let C : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun a ↦ ‖f a‖)
    refine MemLp.of_bound hsm.aestronglyMeasurable C (Eventually.of_forall fun ω ↦ ?_)
    exact Finset.le_sup' (fun a ↦ ‖f a‖) (Finset.mem_univ (φ ω))

/-- Any map factoring through a `Finite` measurable map `φ : Ω → α` is `μ`-integrable under a
probability measure `μ`. -/
theorem integrable_of_comp_finite {α G : Type*} [Finite α] [MeasurableSpace α]
    [MeasurableSingletonClass α] [NormedAddCommGroup G]
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {φ : Ω → α} (hφ : Measurable φ) (f : α → G) :
    Integrable (fun ω ↦ f (φ ω)) μ :=
  memLp_one_iff_integrable.mp (memLp_of_comp_finite hφ f 1)

private lemma remDet_prefix_agree {m : ℕ} (domG : Set E) (Fcomp : Fin m → E → E)
    (g ψ : E → ℝ) (x₀ : E) (p : Fin m → ℝ) (a : ℕ → ℝ)
    {jSeq₁ j'Seq₁ jSeq₂ j'Seq₂ : ℕ → Fin m} (n : ℕ) :
    ((∀ i, 1 ≤ i → i ≤ n → jSeq₁ i = jSeq₂ i) →
      (∀ i, 1 ≤ i → i < n → j'Seq₁ i = j'Seq₂ i) →
      remXDet domG Fcomp g ψ x₀ p a jSeq₁ j'Seq₁ n =
          remXDet domG Fcomp g ψ x₀ p a jSeq₂ j'Seq₂ n ∧
        remZDet domG Fcomp g ψ x₀ p a jSeq₁ j'Seq₁ n =
          remZDet domG Fcomp g ψ x₀ p a jSeq₂ j'Seq₂ n ∧
        remFhatDet domG Fcomp g ψ x₀ p a jSeq₁ j'Seq₁ n =
          remFhatDet domG Fcomp g ψ x₀ p a jSeq₂ j'Seq₂ n) ∧
    ((∀ i, 1 ≤ i → i ≤ n → jSeq₁ i = jSeq₂ i) →
      (∀ i, 1 ≤ i → i ≤ n → j'Seq₁ i = j'Seq₂ i) →
      (∀ j, remFtildeEntryDet domG Fcomp g ψ x₀ p a jSeq₁ j'Seq₁ n j =
          remFtildeEntryDet domG Fcomp g ψ x₀ p a jSeq₂ j'Seq₂ n j) ∧
        (∀ j, remFtildeEntryDet domG Fcomp g ψ x₀ p a jSeq₁ j'Seq₁ (n - 1) j =
          remFtildeEntryDet domG Fcomp g ψ x₀ p a jSeq₂ j'Seq₂ (n - 1) j)) := by
  induction n with
  | zero =>
    refine ⟨fun _ _ ↦ ⟨?_, ?_, ?_⟩, fun _ _ ↦ ⟨fun j ↦ ?_, fun j ↦ ?_⟩⟩
    · simp only [remXDet_zero]
    · simp only [remZDet_zero]
    · simp only [remFhatDet_zero]
    · simp only [remFtildeEntryDet_zero]
    · simp only [Nat.zero_sub, remFtildeEntryDet_zero]
  | succ n ih =>
    have ihP := ih.1
    have ihQ := ih.2
    refine ⟨fun hj hj' ↦ ?_, fun hj hj' ↦ ?_⟩
    · have ih_x_z := ihP (fun i h1 h2 ↦ hj i h1 (by omega))
        (fun i h1 h2 ↦ hj' i h1 (by omega))
      have ih_ft := ihQ (fun i h1 h2 ↦ hj i h1 (by omega))
        (fun i h1 h2 ↦ hj' i h1 (by omega))
      have hft : remFtildeDet domG Fcomp g ψ x₀ p a jSeq₁ j'Seq₁ n =
          remFtildeDet domG Fcomp g ψ x₀ p a jSeq₂ j'Seq₂ n := by
        simp only [remFtildeDet_apply]
        exact Finset.sum_congr rfl fun j _ ↦ ih_ft.1 j
      have hfhat : remFhatDet domG Fcomp g ψ x₀ p a jSeq₁ j'Seq₁ (n + 1) =
          remFhatDet domG Fcomp g ψ x₀ p a jSeq₂ j'Seq₂ (n + 1) := by
        simp only [remFhatDet_succ, hft, hj (n + 1) (by omega) le_rfl, ih_x_z.1, ih_ft.2]
      have hz : remZDet domG Fcomp g ψ x₀ p a jSeq₁ j'Seq₁ (n + 1) =
          remZDet domG Fcomp g ψ x₀ p a jSeq₂ j'Seq₂ (n + 1) := by
        simp only [remZDet_succ, ih_x_z.2.1, hfhat]
      have hx : remXDet domG Fcomp g ψ x₀ p a jSeq₁ j'Seq₁ (n + 1) =
          remXDet domG Fcomp g ψ x₀ p a jSeq₂ j'Seq₂ (n + 1) := by
        simp only [remXDet_succ, hz]
      exact ⟨hx, hz, hfhat⟩
    · have hP : remXDet domG Fcomp g ψ x₀ p a jSeq₁ j'Seq₁ (n + 1) =
          remXDet domG Fcomp g ψ x₀ p a jSeq₂ j'Seq₂ (n + 1) := by
        have ih_x_z := ihP (fun i h1 h2 ↦ hj i h1 (by omega))
          (fun i h1 h2 ↦ hj' i h1 (by omega))
        have ih_ft := ihQ (fun i h1 h2 ↦ hj i h1 (by omega))
          (fun i h1 h2 ↦ hj' i h1 (by omega))
        have hft : remFtildeDet domG Fcomp g ψ x₀ p a jSeq₁ j'Seq₁ n =
            remFtildeDet domG Fcomp g ψ x₀ p a jSeq₂ j'Seq₂ n := by
          simp only [remFtildeDet_apply]
          exact Finset.sum_congr rfl fun j _ ↦ ih_ft.1 j
        have hfhat : remFhatDet domG Fcomp g ψ x₀ p a jSeq₁ j'Seq₁ (n + 1) =
            remFhatDet domG Fcomp g ψ x₀ p a jSeq₂ j'Seq₂ (n + 1) := by
          simp only [remFhatDet_succ, hft, hj (n + 1) (by omega) le_rfl, ih_x_z.1, ih_ft.2]
        simp only [remXDet_succ, remZDet_succ, ih_x_z.2.1, hfhat]
      have ih_ft := ihQ (fun i h1 h2 ↦ hj i h1 (by omega))
        (fun i h1 h2 ↦ hj' i h1 (by omega))
      refine ⟨fun j ↦ ?_, fun j ↦ ?_⟩
      · simp only [remFtildeEntryDet_succ, hj' (n + 1) (by omega) le_rfl, hP, ih_ft.1 j]
      · simpa only [Nat.add_sub_cancel] using ih_ft.1 j

private def remHistMid {m : ℕ} [NeZero m] (k : ℕ) (J J' : ℕ → Ω → Fin m) (ω : Ω) :
    (Fin (k + 1) → Fin m) × (Fin (k + 1) → Fin m) :=
  (fun i ↦ J i.1 ω, fun i ↦ if i.1 < k then J' i.1 ω else 0)

private def remHistPost {m : ℕ} (k : ℕ) (J J' : ℕ → Ω → Fin m) (ω : Ω) :
    (Fin (k + 1) → Fin m) × (Fin (k + 1) → Fin m) :=
  (fun i ↦ J i.1 ω, fun i ↦ J' i.1 ω)

private def padSeq {m : ℕ} [NeZero m] (k : ℕ) (v : Fin (k + 1) → Fin m) (i : ℕ) : Fin m :=
  if h : i < k + 1 then v ⟨i, h⟩ else 0

private lemma remX_eq_comp_mid {m : ℕ} [NeZero m] (domG : Set E) (Fcomp : Fin m → E → E)
    (g ψ : E → ℝ) (x₀ : E) (p : Fin m → ℝ) (a : ℕ → ℝ)
    (J J' : ℕ → Ω → Fin m) (k : ℕ) :
    remX domG Fcomp g ψ x₀ p a J J' k = fun ω ↦
      remXDet domG Fcomp g ψ x₀ p a
        (padSeq k (remHistMid k J J' ω).1) (padSeq k (remHistMid k J J' ω).2) k := by
  ext ω
  refine (remDet_prefix_agree domG Fcomp g ψ x₀ p a k).1 ?_ ?_ |>.1
  · intro i _ hik
    simp [padSeq, remHistMid, Nat.lt_succ_of_le hik]
  · intro i _ hik
    simp [padSeq, remHistMid, Nat.lt_succ_of_lt hik, hik]

private lemma remZ_eq_comp_mid {m : ℕ} [NeZero m] (domG : Set E) (Fcomp : Fin m → E → E)
    (g ψ : E → ℝ) (x₀ : E) (p : Fin m → ℝ) (a : ℕ → ℝ)
    (J J' : ℕ → Ω → Fin m) (k : ℕ) :
    remZ domG Fcomp g ψ x₀ p a J J' k = fun ω ↦
      remZDet domG Fcomp g ψ x₀ p a
        (padSeq k (remHistMid k J J' ω).1) (padSeq k (remHistMid k J J' ω).2) k := by
  ext ω
  refine (remDet_prefix_agree domG Fcomp g ψ x₀ p a k).1 ?_ ?_ |>.2.1
  · intro i _ hik
    simp [padSeq, remHistMid, Nat.lt_succ_of_le hik]
  · intro i _ hik
    simp [padSeq, remHistMid, Nat.lt_succ_of_lt hik, hik]

private lemma remFhat_eq_comp_mid {m : ℕ} [NeZero m] (domG : Set E) (Fcomp : Fin m → E → E)
    (g ψ : E → ℝ) (x₀ : E) (p : Fin m → ℝ) (a : ℕ → ℝ)
    (J J' : ℕ → Ω → Fin m) (k : ℕ) :
    remFhat domG Fcomp g ψ x₀ p a J J' k = fun ω ↦
      remFhatDet domG Fcomp g ψ x₀ p a
        (padSeq k (remHistMid k J J' ω).1) (padSeq k (remHistMid k J J' ω).2) k := by
  ext ω
  refine (remDet_prefix_agree domG Fcomp g ψ x₀ p a k).1 ?_ ?_ |>.2.2
  · intro i _ hik
    simp [padSeq, remHistMid, Nat.lt_succ_of_le hik]
  · intro i _ hik
    simp [padSeq, remHistMid, Nat.lt_succ_of_lt hik, hik]

private lemma remFtildeEntry_eq_comp_post {m : ℕ} [NeZero m] (domG : Set E)
    (Fcomp : Fin m → E → E) (g ψ : E → ℝ) (x₀ : E) (p : Fin m → ℝ) (a : ℕ → ℝ)
    (J J' : ℕ → Ω → Fin m) (k : ℕ) (j : Fin m) :
    remFtildeEntry domG Fcomp g ψ x₀ p a J J' k j = fun ω ↦
      remFtildeEntryDet domG Fcomp g ψ x₀ p a
        (padSeq k (remHistPost k J J' ω).1) (padSeq k (remHistPost k J J' ω).2) k j := by
  ext ω
  refine ((remDet_prefix_agree domG Fcomp g ψ x₀ p a k).2 ?_ ?_).1 j
  · intro i _ hik
    simp [padSeq, remHistPost, Nat.lt_succ_of_le hik]
  · intro i _ hik
    simp [padSeq, remHistPost, Nat.lt_succ_of_le hik]

section FiltrationAndMeasurability

variable [mΩ : MeasurableSpace Ω]

private lemma measurable_remHistMid {μ : Measure Ω} {ℱ ℱp : Filtration ℕ mΩ} {m : ℕ} [NeZero m]
    {p q : Fin m → ℝ} {J J' : ℕ → Ω → Fin m}
    (hs : IsRemSampling μ ℱ ℱp p q J J') (k : ℕ) :
    Measurable[ℱp k] (remHistMid k J J') := by
  refine Measurable.prodMk
    ((@measurable_pi_iff _ _ _ (ℱp k) _ _).mpr fun i ↦ ?_)
    ((@measurable_pi_iff _ _ _ (ℱp k) _ _).mpr fun i ↦ ?_)
  · exact (hs.measurable_J i.1).mono (ℱp.mono (Nat.le_of_lt_succ i.2)) le_rfl
  · split_ifs with hik
    · exact ((hs.measurable_J' i.1).mono (ℱ.mono hik) le_rfl).mono (hs.le_plus k) le_rfl
    · exact measurable_const

private lemma measurable_remHistPost {μ : Measure Ω} {ℱ ℱp : Filtration ℕ mΩ} {m : ℕ}
    {p q : Fin m → ℝ} {J J' : ℕ → Ω → Fin m}
    (hs : IsRemSampling μ ℱ ℱp p q J J') (k : ℕ) :
    Measurable[ℱ (k + 1)] (remHistPost k J J') := by
  refine Measurable.prodMk
    ((@measurable_pi_iff _ _ _ (ℱ (k + 1)) _ _).mpr fun i ↦ ?_)
    ((@measurable_pi_iff _ _ _ (ℱ (k + 1)) _ _).mpr fun i ↦ ?_)
  · exact ((hs.measurable_J i.1).mono (hs.plus_le i.1) le_rfl).mono (ℱ.mono i.2) le_rfl
  · exact (hs.measurable_J' i.1).mono (ℱ.mono i.2) le_rfl

/-- Stochastic iterate `remX ... k` is strongly `ℱp k`-measurable. -/
theorem stronglyMeasurable_remX {μ : Measure Ω} {ℱ ℱp : Filtration ℕ mΩ} {m : ℕ} [NeZero m]
    {p q : Fin m → ℝ} {J J' : ℕ → Ω → Fin m} (hs : IsRemSampling μ ℱ ℱp p q J J')
    (domG : Set E) (Fcomp : Fin m → E → E) (g ψ : E → ℝ) (x₀ : E) (a : ℕ → ℝ) (k : ℕ) :
    StronglyMeasurable[ℱp k] (remX domG Fcomp g ψ x₀ p a J J' k) := by
  rw [remX_eq_comp_mid domG Fcomp g ψ x₀ p a J J' k]
  exact stronglyMeasurable_of_comp_finite (ℱp k) (measurable_remHistMid hs k)
    (fun u ↦ remXDet domG Fcomp g ψ x₀ p a (padSeq k u.1) (padSeq k u.2) k)

/-- For `k ≥ 1`, previous iterate `remX ... (k - 1)` is strongly `ℱ k`-measurable. -/
theorem stronglyMeasurable_remX_pre {μ : Measure Ω} {ℱ ℱp : Filtration ℕ mΩ} {m : ℕ} [NeZero m]
    {p q : Fin m → ℝ} {J J' : ℕ → Ω → Fin m} (hs : IsRemSampling μ ℱ ℱp p q J J')
    (domG : Set E) (Fcomp : Fin m → E → E) (g ψ : E → ℝ) (x₀ : E) (a : ℕ → ℝ) :
    ∀ k, 1 ≤ k → StronglyMeasurable[ℱ k] (remX domG Fcomp g ψ x₀ p a J J' (k - 1)) := by
  intro k hk
  rcases k with _ | n
  · omega
  · exact (stronglyMeasurable_remX hs domG Fcomp g ψ x₀ a n).mono (hs.plus_le n)

/-- Stochastic dual vector `remZ ... k` is strongly `ℱp k`-measurable. -/
theorem stronglyMeasurable_remZ {μ : Measure Ω} {ℱ ℱp : Filtration ℕ mΩ} {m : ℕ} [NeZero m]
    {p q : Fin m → ℝ} {J J' : ℕ → Ω → Fin m} (hs : IsRemSampling μ ℱ ℱp p q J J')
    (domG : Set E) (Fcomp : Fin m → E → E) (g ψ : E → ℝ) (x₀ : E) (a : ℕ → ℝ) (k : ℕ) :
    StronglyMeasurable[ℱp k] (remZ domG Fcomp g ψ x₀ p a J J' k) := by
  rw [remZ_eq_comp_mid domG Fcomp g ψ x₀ p a J J' k]
  exact stronglyMeasurable_of_comp_finite (ℱp k) (measurable_remHistMid hs k)
    (fun u ↦ remZDet domG Fcomp g ψ x₀ p a (padSeq k u.1) (padSeq k u.2) k)

/-- Stochastic extrapolated operator `remFhat ... k` is strongly `ℱp k`-measurable. -/
theorem stronglyMeasurable_remFhat {μ : Measure Ω} {ℱ ℱp : Filtration ℕ mΩ} {m : ℕ} [NeZero m]
    {p q : Fin m → ℝ} {J J' : ℕ → Ω → Fin m} (hs : IsRemSampling μ ℱ ℱp p q J J')
    (domG : Set E) (Fcomp : Fin m → E → E) (g ψ : E → ℝ) (x₀ : E) (a : ℕ → ℝ) (k : ℕ) :
    StronglyMeasurable[ℱp k] (remFhat domG Fcomp g ψ x₀ p a J J' k) := by
  rw [remFhat_eq_comp_mid domG Fcomp g ψ x₀ p a J J' k]
  exact stronglyMeasurable_of_comp_finite (ℱp k) (measurable_remHistMid hs k)
    (fun u ↦ remFhatDet domG Fcomp g ψ x₀ p a (padSeq k u.1) (padSeq k u.2) k)

/-- Stochastic estimator entry `remFtildeEntry ... k j` is strongly `ℱ (k + 1)`-measurable. -/
theorem stronglyMeasurable_remFtildeEntry {μ : Measure Ω} {ℱ ℱp : Filtration ℕ mΩ} {m : ℕ}
    [NeZero m] {p q : Fin m → ℝ} {J J' : ℕ → Ω → Fin m} (hs : IsRemSampling μ ℱ ℱp p q J J')
    (domG : Set E) (Fcomp : Fin m → E → E) (g ψ : E → ℝ) (x₀ : E) (a : ℕ → ℝ)
    (k : ℕ) (j : Fin m) :
    StronglyMeasurable[ℱ (k + 1)] (remFtildeEntry domG Fcomp g ψ x₀ p a J J' k j) := by
  rw [remFtildeEntry_eq_comp_post domG Fcomp g ψ x₀ p a J J' k j]
  exact stronglyMeasurable_of_comp_finite (ℱ (k + 1)) (measurable_remHistPost hs k)
    (fun u ↦ remFtildeEntryDet domG Fcomp g ψ x₀ p a (padSeq k u.1) (padSeq k u.2) k j)

/-- Stochastic full estimator `remFtilde ... k` is strongly `ℱ (k + 1)`-measurable. -/
theorem stronglyMeasurable_remFtilde {μ : Measure Ω} {ℱ ℱp : Filtration ℕ mΩ} {m : ℕ} [NeZero m]
    {p q : Fin m → ℝ} {J J' : ℕ → Ω → Fin m} (hs : IsRemSampling μ ℱ ℱp p q J J')
    (domG : Set E) (Fcomp : Fin m → E → E) (g ψ : E → ℝ) (x₀ : E) (a : ℕ → ℝ) (k : ℕ) :
    StronglyMeasurable[ℱ (k + 1)] (remFtilde domG Fcomp g ψ x₀ p a J J' k) := by
  have hsum : remFtilde domG Fcomp g ψ x₀ p a J J' k =
      ∑ j : Fin m, remFtildeEntry domG Fcomp g ψ x₀ p a J J' k j := by
    ext ω
    simp [remFtilde, remFtildeDet_apply, remFtildeEntry]
  rw [hsum]
  exact Finset.stronglyMeasurable_sum Finset.univ fun j _ ↦
    stronglyMeasurable_remFtildeEntry hs domG Fcomp g ψ x₀ a k j

/-- Stochastic weighted ergodic average `remAvgX ... k` is strongly `ℱp k`-measurable. -/
theorem stronglyMeasurable_remAvgX {μ : Measure Ω} {ℱ ℱp : Filtration ℕ mΩ} {m : ℕ} [NeZero m]
    {p q : Fin m → ℝ} {J J' : ℕ → Ω → Fin m} (hs : IsRemSampling μ ℱ ℱp p q J J')
    (domG : Set E) (Fcomp : Fin m → E → E) (g ψ : E → ℝ) (x₀ : E) (a : ℕ → ℝ) (k : ℕ) :
    StronglyMeasurable[ℱp k] (remAvgX domG Fcomp g ψ x₀ p a J J' k) := by
  have hsum : remAvgX domG Fcomp g ψ x₀ p a J J' k =
      (remA a k)⁻¹ • ∑ i ∈ Finset.Icc 1 k, a i • remX domG Fcomp g ψ x₀ p a J J' i := by
    ext ω
    simp [remAvgX_apply, remAvgXDet_apply, remX_apply, Finset.sum_apply]
  rw [hsum]
  refine (Finset.stronglyMeasurable_sum (Finset.Icc 1 k) fun i hi ↦ ?_).const_smul (remA a k)⁻¹
  have hik : i ≤ k := (Finset.mem_Icc.mp hi).2
  exact ((stronglyMeasurable_remX hs domG Fcomp g ψ x₀ a i).mono (ℱp.mono hik)).const_smul (a i)

/-- Stochastic iterate `remX ... k` lies in `L^r(μ)` for all `r : ℝ≥0∞`. -/
theorem memLp_remX {μ : Measure Ω} {ℱ ℱp : Filtration ℕ mΩ} {m : ℕ} [NeZero m]
    {p q : Fin m → ℝ} {J J' : ℕ → Ω → Fin m} (hs : IsRemSampling μ ℱ ℱp p q J J')
    (domG : Set E) (Fcomp : Fin m → E → E) (g ψ : E → ℝ) (x₀ : E) (a : ℕ → ℝ)
    (k : ℕ) (r : ℝ≥0∞) :
    MemLp (remX domG Fcomp g ψ x₀ p a J J' k) r μ := by
  have := hs.isProbabilityMeasure
  rw [remX_eq_comp_mid domG Fcomp g ψ x₀ p a J J' k]
  exact memLp_of_comp_finite ((measurable_remHistMid hs k).mono (ℱp.le k) le_rfl)
    (fun u ↦ remXDet domG Fcomp g ψ x₀ p a (padSeq k u.1) (padSeq k u.2) k) r

/-- Stochastic estimator entry `remFtildeEntry ... k j` lies in `L^r(μ)` for all `r : ℝ≥0∞`. -/
theorem memLp_remFtildeEntry {μ : Measure Ω} {ℱ ℱp : Filtration ℕ mΩ} {m : ℕ} [NeZero m]
    {p q : Fin m → ℝ} {J J' : ℕ → Ω → Fin m} (hs : IsRemSampling μ ℱ ℱp p q J J')
    (domG : Set E) (Fcomp : Fin m → E → E) (g ψ : E → ℝ) (x₀ : E) (a : ℕ → ℝ)
    (k : ℕ) (j : Fin m) (r : ℝ≥0∞) :
    MemLp (remFtildeEntry domG Fcomp g ψ x₀ p a J J' k j) r μ := by
  have := hs.isProbabilityMeasure
  rw [remFtildeEntry_eq_comp_post domG Fcomp g ψ x₀ p a J J' k j]
  exact memLp_of_comp_finite ((measurable_remHistPost hs k).mono (ℱ.le (k + 1)) le_rfl)
    (fun u ↦ remFtildeEntryDet domG Fcomp g ψ x₀ p a (padSeq k u.1) (padSeq k u.2) k j) r

/-- Stochastic full estimator `remFtilde ... k` lies in `L^r(μ)` for all `r : ℝ≥0∞`. -/
theorem memLp_remFtilde {μ : Measure Ω} {ℱ ℱp : Filtration ℕ mΩ} {m : ℕ} [NeZero m]
    {p q : Fin m → ℝ} {J J' : ℕ → Ω → Fin m} (hs : IsRemSampling μ ℱ ℱp p q J J')
    (domG : Set E) (Fcomp : Fin m → E → E) (g ψ : E → ℝ) (x₀ : E) (a : ℕ → ℝ)
    (k : ℕ) (r : ℝ≥0∞) :
    MemLp (remFtilde domG Fcomp g ψ x₀ p a J J' k) r μ := by
  have := hs.isProbabilityMeasure
  have hsum : remFtilde domG Fcomp g ψ x₀ p a J J' k =
      ∑ j : Fin m, remFtildeEntry domG Fcomp g ψ x₀ p a J J' k j := by
    ext ω
    simp [remFtilde, remFtildeDet_apply, remFtildeEntry]
  rw [hsum]
  exact memLp_finsetSum' Finset.univ fun j _ ↦
    memLp_remFtildeEntry hs domG Fcomp g ψ x₀ a k j r

/-- Stochastic extrapolated operator `remFhat ... k` lies in `L^r(μ)` for all `r : ℝ≥0∞`. -/
theorem memLp_remFhat {μ : Measure Ω} {ℱ ℱp : Filtration ℕ mΩ} {m : ℕ} [NeZero m]
    {p q : Fin m → ℝ} {J J' : ℕ → Ω → Fin m} (hs : IsRemSampling μ ℱ ℱp p q J J')
    (domG : Set E) (Fcomp : Fin m → E → E) (g ψ : E → ℝ) (x₀ : E) (a : ℕ → ℝ)
    (k : ℕ) (r : ℝ≥0∞) :
    MemLp (remFhat domG Fcomp g ψ x₀ p a J J' k) r μ := by
  have := hs.isProbabilityMeasure
  rw [remFhat_eq_comp_mid domG Fcomp g ψ x₀ p a J J' k]
  exact memLp_of_comp_finite ((measurable_remHistMid hs k).mono (ℱp.le k) le_rfl)
    (fun u ↦ remFhatDet domG Fcomp g ψ x₀ p a (padSeq k u.1) (padSeq k u.2) k) r

end FiltrationAndMeasurability

/-- Discrete conditional expectation identity for an independent `Fin m`-valued choice `J` wrt `m'`:
`μ[fun ω ↦ g (J ω) ω | m'] =ᵐ[μ] fun ω ↦ ∑ j : Fin m, p j • g j ω`. -/
theorem condExp_comp_indep_fin {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    [CompleteSpace G] {m' m₀ : MeasurableSpace Ω} (hm' : m' ≤ m₀)
    {μ : Measure Ω} [@IsProbabilityMeasure Ω m₀ μ] {m : ℕ}
    {J : Ω → Fin m} (hJ_meas : Measurable[m₀] J)
    (hJ_indep : Indep (MeasurableSpace.comap J inferInstance) m' μ)
    {p : Fin m → ℝ} (hJ_law : ∀ j, μ.real (J ⁻¹' {j}) = p j)
    {g : Fin m → Ω → G} (hg_meas : ∀ j, StronglyMeasurable[m'] (g j))
    (hg_int : ∀ j, Integrable (g j) μ) :
    μ[fun ω ↦ g (J ω) ω | m'] =ᵐ[μ] fun ω ↦ ∑ j : Fin m, p j • g j ω := by
  have hdecomp : (fun ω ↦ g (J ω) ω) =
      ∑ j : Fin m, (((J ⁻¹' {j}).indicator (fun _ ↦ (1 : ℝ))) • g j) := by
    ext ω
    rw [Finset.sum_apply, Finset.sum_eq_single (J ω)]
    · simp
    · intro j _ hne
      by_cases hω : J ω = j
      · exact absurd hω.symm hne
      · simp [hω]
    · intro h
      exact absurd (Finset.mem_univ (J ω)) h
  have hterm_int : ∀ j : Fin m,
      Integrable (((J ⁻¹' {j}).indicator (fun _ ↦ (1 : ℝ))) • g j) μ := by
    intro j
    have heq : (((J ⁻¹' {j}).indicator (fun _ ↦ (1 : ℝ))) • g j) =
        (J ⁻¹' {j}).indicator (g j) := by
      ext ω
      by_cases hω : J ω = j <;> simp [hω]
    rw [heq]
    exact (hg_int j).indicator (hJ_meas (measurableSet_singleton j))
  have hcond_ind : ∀ j : Fin m,
      μ[(J ⁻¹' {j}).indicator (fun _ ↦ (1 : ℝ)) | m'] =ᵐ[μ] fun _ ↦ p j := by
    intro j
    have hms : MeasurableSet[MeasurableSpace.comap J inferInstance] (J ⁻¹' {j}) :=
      ⟨{j}, measurableSet_singleton j, rfl⟩
    have hsm : StronglyMeasurable[MeasurableSpace.comap J inferInstance]
        ((J ⁻¹' {j}).indicator (fun _ ↦ (1 : ℝ))) :=
      StronglyMeasurable.indicator stronglyMeasurable_const hms
    have hce := condExp_indep_eq hJ_meas.comap_le hm' hsm hJ_indep
    refine hce.trans (Eventually.of_forall fun _ ↦ ?_)
    rw [integral_indicator_const _ (hJ_meas (measurableSet_singleton j)), smul_eq_mul, mul_one,
      hJ_law j]
  have hterm_ce : ∀ j : Fin m,
      μ[((J ⁻¹' {j}).indicator (fun _ ↦ (1 : ℝ))) • g j | m'] =ᵐ[μ]
        fun ω ↦ p j • g j ω := by
    intro j
    have hind_int : Integrable ((J ⁻¹' {j}).indicator (fun _ ↦ (1 : ℝ))) μ :=
      (integrable_const (1 : ℝ)).indicator (hJ_meas (measurableSet_singleton j))
    have hpull := condExp_smul_of_aestronglyMeasurable_right hind_int (hterm_int j)
      (hg_meas j).aestronglyMeasurable
    filter_upwards [hpull, hcond_ind j] with ω hp hc
    change μ[((J ⁻¹' {j}).indicator (fun _ ↦ (1 : ℝ))) • g j | m'] ω =
      (μ[(J ⁻¹' {j}).indicator (fun _ ↦ (1 : ℝ)) | m'] ω) • g j ω at hp
    rw [hp, hc]
  rw [hdecomp]
  have hsum := condExp_finsetSum (μ := μ)
    (f := fun j ↦ ((J ⁻¹' {j}).indicator (fun _ ↦ (1 : ℝ))) • g j)
    (s := Finset.univ) (fun j _ ↦ hterm_int j) m'
  refine hsum.trans ?_
  have hfin : ∀ᵐ ω ∂μ, ∀ j : Fin m,
      μ[((J ⁻¹' {j}).indicator (fun _ ↦ (1 : ℝ))) • g j | m'] ω = p j • g j ω :=
    ae_all_iff.mpr hterm_ce
  filter_upwards [hfin] with ω hω
  simp only [Finset.sum_apply]
  exact Finset.sum_congr rfl fun j _ ↦ hω j

/-- Expectation formula for an independent `Fin m`-valued choice `J` wrt `m'`:
`∫ ω, g (J ω) ω ∂μ = ∑ j : Fin m, p j • ∫ ω, g j ω ∂μ`. -/
theorem integral_comp_indep_fin {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    [CompleteSpace G] {m' m₀ : MeasurableSpace Ω} (hm' : m' ≤ m₀)
    {μ : Measure Ω} [@IsProbabilityMeasure Ω m₀ μ] {m : ℕ}
    {J : Ω → Fin m} (hJ_meas : Measurable[m₀] J)
    (hJ_indep : Indep (MeasurableSpace.comap J inferInstance) m' μ)
    {p : Fin m → ℝ} (hJ_law : ∀ j, μ.real (J ⁻¹' {j}) = p j)
    {g : Fin m → Ω → G} (hg_meas : ∀ j, StronglyMeasurable[m'] (g j))
    (hg_int : ∀ j, Integrable (g j) μ) :
    ∫ ω, g (J ω) ω ∂μ = ∑ j : Fin m, p j • ∫ ω, g j ω ∂μ := by
  have hleft : ∫ ω, g (J ω) ω ∂μ = ∫ ω, μ[fun ω' ↦ g (J ω') ω' | m'] ω ∂μ :=
    (integral_condExp hm').symm
  rw [hleft, integral_congr_ae (condExp_comp_indep_fin hm' hJ_meas hJ_indep hJ_law hg_meas
    hg_int), MeasureTheory.integral_finsetSum Finset.univ
    (f := fun j ω ↦ p j • g j ω) (fun j _ ↦ (hg_int j).smul (p j))]
  refine Finset.sum_congr rfl fun j _ ↦ integral_smul (p j) (g j)

/-- Real-valued expectation formula for an independent `Fin m`-valued choice `J` wrt `m'`:
`∫ ω, g (J ω) ω ∂μ = ∑ j : Fin m, p j * ∫ ω, g j ω ∂μ`. -/
theorem integral_real_comp_indep_fin {m' m₀ : MeasurableSpace Ω} (hm' : m' ≤ m₀)
    {μ : Measure Ω} [@IsProbabilityMeasure Ω m₀ μ] {m : ℕ}
    {J : Ω → Fin m} (hJ_meas : Measurable[m₀] J)
    (hJ_indep : Indep (MeasurableSpace.comap J inferInstance) m' μ)
    {p : Fin m → ℝ} (hJ_law : ∀ j, μ.real (J ⁻¹' {j}) = p j)
    {g : Fin m → Ω → ℝ} (hg_meas : ∀ j, StronglyMeasurable[m'] (g j))
    (hg_int : ∀ j, Integrable (g j) μ) :
    ∫ ω, g (J ω) ω ∂μ = ∑ j : Fin m, p j * ∫ ω, g j ω ∂μ := by
  simpa only [smul_eq_mul] using
    integral_comp_indep_fin hm' hJ_meas hJ_indep hJ_law hg_meas hg_int

end StochasticIterates

end Papers.arxiv_2411_00979
