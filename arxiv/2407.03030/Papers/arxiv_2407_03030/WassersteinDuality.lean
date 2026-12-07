module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yoshito Ishiki, "An isometric extensor of
   metrics", arXiv:2407.03030, https://arxiv.org/abs/2407.03030. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2407_03030.RadonKantorovich

import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.Topology.MetricSpace.ThickenedIndicator
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.KantorovichRubinstein

/-!
# $1$-Wasserstein Spaces, Kantorovich–Rubinstein Duality, and Completion Invariance

This module develops the $1$-Wasserstein space `WassersteinSpace1 Z ℭ` on an arbitrary
(possibly non-separable, possibly incomplete) metrizable space `Z` equipped with a finite-distance
class `ℭ` of compatible metrics:

1. **Wasserstein-$1$ distance and space**: `wasserstein1EDist`, `MemWasserstein1`,
   `WassersteinSpace1`, `wasserstein1Dist`, `wasserstein1Emb`, and evaluations against Dirac
   measures.
2. **Kantorovich–Rubinstein duality (`thm:krdual`)**: `wasserstein1EDist_eq_iSup_lipschitz` and
   `wasserstein1Dist_eq_sSup_lipschitz` for arbitrary metrizable spaces, proved by passing to a
   $\sigma$-compact support union `S`, taking its closure `Y` in the metric completion, and lifting
   `TauCeti.wassersteinEDist_one_eq_iSup` from the Polish space `Y`.
3. **Metric axioms and isometric embedding (`cor:oswasext`)**: `wasserstein1Dist_self`,
   `wasserstein1Dist_comm`, `wasserstein1Dist_triangle`, `eq_of_wasserstein1Dist_eq_zero`,
   `wasserstein1MetricSpace`, `wasserstein1Dist_emb_eq`, and `wasserstein1Dist_finiteDistClass`.
4. **Finite convex combinations and isometric/completion invariance (`lem:wasfinfin`, `lem:wasfin1`,
   `prop:wawasamesame`)**: `wasserstein1Dist_convexComb_le`, `wasserstein1Dist_convexComb_dirac`,
   `MetricCompletion`, `wasserstein1Dist_extRadonProb_eq`, and `wasserstein1Dist_completion_eq`.

## Main declarations

- `Papers.arxiv_2407_03030.wasserstein1EDist`, `Papers.arxiv_2407_03030.MemWasserstein1`,
  `Papers.arxiv_2407_03030.WassersteinSpace1`, `Papers.arxiv_2407_03030.wasserstein1Dist`,
  `Papers.arxiv_2407_03030.wasserstein1Emb`
- `Papers.arxiv_2407_03030.wasserstein1EDist_eq_iSup_lipschitz`,
  `Papers.arxiv_2407_03030.wasserstein1Dist_eq_sSup_lipschitz`
- `Papers.arxiv_2407_03030.wasserstein1MetricSpace`,
  `Papers.arxiv_2407_03030.wasserstein1Dist_emb_eq`,
  `Papers.arxiv_2407_03030.wasserstein1Dist_finiteDistClass`
- `Papers.arxiv_2407_03030.wasserstein1Dist_convexComb_le`,
  `Papers.arxiv_2407_03030.wasserstein1Dist_convexComb_dirac`
- `Papers.arxiv_2407_03030.MetricCompletion`,
  `Papers.arxiv_2407_03030.wasserstein1Dist_extRadonProb_eq`,
  `Papers.arxiv_2407_03030.wasserstein1Dist_completion_eq`

## Source correspondence

- Source preprint: Yoshito Ishiki, *An isometric extensor of metrics*, `arXiv:2407.03030v4`.
- Subsection 2.4.2:
  `wasserstein1EDist_eq_iSup_lipschitz`, `wasserstein1Dist_eq_sSup_lipschitz`,
  `wasserstein1Dist_convexComb_le`, `wasserstein1Dist_convexComb_dirac`,
  `wasserstein1Dist_emb_eq`, `wasserstein1Dist_completion_eq`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Function MeasureTheory PaperLib.TopologicalSpace Set Topology TopologicalSpace
open scoped ENNReal NNReal

namespace Papers.arxiv_2407_03030

universe u v

/-! ### 1. $1$-Wasserstein Distance and Space `WassersteinSpace1` -/

section WassersteinDefs

/-- A `FiniteDistClass Z` implies `Z` is Hausdorff (`T2Space Z`). -/
lemma t2Space_of_finiteDistClass {Z : Type*} [TopologicalSpace Z]
    (ℭ : CompatibleMetric.FiniteDistClass Z) : T2Space Z := by
  obtain ⟨d, _⟩ := ℭ.nonempty
  let _ : MetricSpace Z := d.toMetricSpace
  infer_instance

/-- A `FiniteDistClass Z` implies `Z` is metrizable (`MetrizableSpace Z`). -/
lemma metrizableSpace_of_finiteDistClass {Z : Type*} [TopologicalSpace Z]
    (ℭ : CompatibleMetric.FiniteDistClass Z) : MetrizableSpace Z := by
  obtain ⟨d, _⟩ := ℭ.nonempty
  let _ : MetricSpace Z := d.toMetricSpace
  infer_instance

/-- The extended $1$-Wasserstein distance `W_d(α, β)` between two Radon probability measures on
`(Z, borel Z)`, defined as the infimum of `∫_{Z × Z} d(x, y) dπ(x, y)` over all Radon couplings
`π` of `α` and `β`. -/
noncomputable def wasserstein1EDist {Z : Type u} [TopologicalSpace Z] (d : Z → Z → ℝ)
    (α β : RadonProbMeasure Z) : ℝ≥0∞ :=
  ⨅ (π : RadonProbMeasure (Z × Z)) (_ : IsRadonCoupling π α β),
    π.lintegral (fun q ↦ ENNReal.ofReal (d q.1 q.2))

/-- Definitional unfolding of `wasserstein1EDist`. -/
lemma wasserstein1EDist_def {Z : Type u} [TopologicalSpace Z] (d : Z → Z → ℝ)
    (α β : RadonProbMeasure Z) :
    wasserstein1EDist d α β =
      ⨅ (π : RadonProbMeasure (Z × Z)) (_ : IsRadonCoupling π α β),
        π.lintegral (fun q ↦ ENNReal.ofReal (d q.1 q.2)) :=
  rfl

/-- Upper bound on `wasserstein1EDist` from any Radon coupling. -/
lemma wasserstein1EDist_le_of_isRadonCoupling {Z : Type u} [TopologicalSpace Z]
    {d : Z → Z → ℝ} {α β : RadonProbMeasure Z} {π : RadonProbMeasure (Z × Z)}
    (hπ : IsRadonCoupling π α β) :
    wasserstein1EDist d α β ≤ π.lintegral (fun q ↦ ENNReal.ofReal (d q.1 q.2)) :=
  iInf₂_le π hπ

/-- Membership predicate for the $1$-Wasserstein space `W₁(Z, ℭ)`: `α` has finite first moment
with respect to every `d ∈ ℭ` and every basepoint `p : Z`. -/
def MemWasserstein1 {Z : Type u} [TopologicalSpace Z]
    (ℭ : CompatibleMetric.FiniteDistClass Z) (α : RadonProbMeasure Z) : Prop :=
  ∀ d ∈ ℭ, ∀ p : Z,
    wasserstein1EDist d α (@diracRadonProb Z _ (t2Space_of_finiteDistClass ℭ).t1Space p) < ⊤

/-- Definitional unfolding of `MemWasserstein1`. -/
lemma memWasserstein1_def {Z : Type u} [TopologicalSpace Z]
    (ℭ : CompatibleMetric.FiniteDistClass Z) (α : RadonProbMeasure Z) :
    MemWasserstein1 ℭ α =
      (∀ d ∈ ℭ, ∀ p : Z,
        wasserstein1EDist d α (@diracRadonProb Z _ (t2Space_of_finiteDistClass ℭ).t1Space p) < ⊤) :=
  rfl

/-- The $1$-Wasserstein space `WassersteinSpace1 Z ℭ` of Radon probability measures on `Z` with
finite first moment for all metrics in `ℭ`. -/
@[ext]
structure WassersteinSpace1 (Z : Type u) [TopologicalSpace Z]
    (ℭ : CompatibleMetric.FiniteDistClass Z) : Type u where
  /-- Underlying Radon probability measure on `(Z, borel Z)`. -/
  toRadon : RadonProbMeasure Z
  /-- Finite first moment property for every `d ∈ ℭ`. -/
  mem : MemWasserstein1 ℭ toRadon

/-- `wasserstein1EDist d α (diracRadonProb p)` equals `∫⁻ x, ENNReal.ofReal (d x p) ∂α`. -/
theorem wasserstein1EDist_dirac_right {Z : Type u} [TopologicalSpace Z] [T2Space Z]
    (d : CompatibleMetric Z) (α : RadonProbMeasure Z) (p : Z) :
    wasserstein1EDist d α (diracRadonProb p) = α.lintegral (fun x ↦ ENNReal.ofReal (d x p)) := by
  let mZ : MetricSpace Z := d.toMetricSpace
  let _ : MeasurableSpace Z := borel Z
  let _ : MeasurableSpace (Z × Z) := borel (Z × Z)
  have _ : BorelSpace Z := ⟨rfl⟩
  have _ : BorelSpace (Z × Z) := ⟨rfl⟩
  have hg1 : @Measurable (Z × Z) _ (borel (Z × Z)) _
      (fun q : Z × Z ↦ ENNReal.ofReal (d q.1 q.2)) :=
    (ENNReal.continuous_ofReal.comp continuous_dist).measurable
  have hg2 : @Measurable Z _ (borel Z) _ (fun x : Z ↦ ENNReal.ofReal (d x p)) :=
    (ENNReal.continuous_ofReal.comp (continuous_dist.comp
      (continuous_id.prodMk continuous_const))).measurable
  refine le_antisymm ?_ (le_iInf₂ fun π hπ ↦ ?_)
  · refine (wasserstein1EDist_le_of_isRadonCoupling
      (isRadonCoupling_diracCouplingRight α p)).trans_eq ?_
    rw [diracCouplingRight_def, RadonProbMeasure.mapContinuous_lintegral _ α hg1]
  · have hzero : π.toMeasure {q : Z × Z | q.2 ≠ p} = 0 :=
      hπ.measure_compl_snd_singleton_eq_zero
    have hae : (fun q : Z × Z ↦ ENNReal.ofReal (d q.1 q.2)) =ᵐ[π.toMeasure]
        (fun q : Z × Z ↦ ENNReal.ofReal (d q.1 p)) := by
      refine ae_iff.mpr (le_antisymm ((measure_mono ?_).trans_eq hzero) zero_le)
      intro q hq hqp
      exact hq (congrArg (fun z ↦ ENNReal.ofReal (d q.1 z)) hqp)
    calc
      α.lintegral (fun x ↦ ENNReal.ofReal (d x p))
          = (π.mapContinuous Prod.fst continuous_fst).lintegral
              (fun x ↦ ENNReal.ofReal (d x p)) := by
            rw [hπ.mapContinuous_fst]
      _ = π.lintegral (fun q ↦ ENNReal.ofReal (d q.1 p)) :=
            RadonProbMeasure.mapContinuous_lintegral continuous_fst π hg2
      _ ≤ π.lintegral (fun q ↦ ENNReal.ofReal (d q.1 q.2)) := by
            rw [RadonProbMeasure.lintegral_def, RadonProbMeasure.lintegral_def,
              MeasureTheory.lintegral_congr_ae hae.symm]

/-- Symmetry helper: swapping a coupling preserves the Wasserstein cost integral. -/
private lemma lintegral_swap_dist_eq {Z : Type u} [TopologicalSpace Z] [T2Space Z]
    (d : CompatibleMetric Z) (π : RadonProbMeasure (Z × Z)) :
    (π.mapContinuous Prod.swap continuous_swap).lintegral (fun q ↦ ENNReal.ofReal (d q.1 q.2)) =
      π.lintegral (fun q ↦ ENNReal.ofReal (d q.1 q.2)) := by
  let _ : MetricSpace Z := d.toMetricSpace
  let _ : MeasurableSpace (Z × Z) := borel (Z × Z)
  have _ : BorelSpace (Z × Z) := ⟨rfl⟩
  have hg : @Measurable (Z × Z) _ (borel (Z × Z)) _
      (fun q : Z × Z ↦ ENNReal.ofReal (d q.1 q.2)) :=
    (ENNReal.continuous_ofReal.comp continuous_dist).measurable
  rw [RadonProbMeasure.mapContinuous_lintegral continuous_swap π hg,
    RadonProbMeasure.lintegral_def, RadonProbMeasure.lintegral_def]
  refine MeasureTheory.lintegral_congr_ae (.of_forall fun q ↦ ?_)
  simp [d.dist_comm]

/-- Symmetry of `wasserstein1EDist`. -/
theorem wasserstein1EDist_comm {Z : Type u} [TopologicalSpace Z] [T2Space Z]
    (d : CompatibleMetric Z) (α β : RadonProbMeasure Z) :
    wasserstein1EDist d α β = wasserstein1EDist d β α :=
  le_antisymm
    (le_iInf₂ fun _ hπ ↦
      (wasserstein1EDist_le_of_isRadonCoupling hπ.swap).trans_eq (lintegral_swap_dist_eq d _))
    (le_iInf₂ fun _ hπ ↦
      (wasserstein1EDist_le_of_isRadonCoupling hπ.swap).trans_eq (lintegral_swap_dist_eq d _))

/-- `wasserstein1EDist d (diracRadonProb p) β` equals `∫⁻ y, ENNReal.ofReal (d p y) ∂β`. -/
theorem wasserstein1EDist_dirac_left {Z : Type u} [TopologicalSpace Z] [T2Space Z]
    (d : CompatibleMetric Z) (p : Z) (β : RadonProbMeasure Z) :
    wasserstein1EDist d (diracRadonProb p) β = β.lintegral (fun y ↦ ENNReal.ofReal (d p y)) := by
  rw [wasserstein1EDist_comm, wasserstein1EDist_dirac_right,
    RadonProbMeasure.lintegral_def, RadonProbMeasure.lintegral_def]
  refine MeasureTheory.lintegral_congr_ae (.of_forall fun y ↦ ?_)
  simp [d.dist_comm]

/-- `wasserstein1EDist d (diracRadonProb x) (diracRadonProb y) = ENNReal.ofReal (d x y)`. -/
@[simp]
theorem wasserstein1EDist_dirac_dirac {Z : Type u} [TopologicalSpace Z] [T2Space Z]
    (d : CompatibleMetric Z) (x y : Z) :
    wasserstein1EDist d (diracRadonProb x) (diracRadonProb y) = ENNReal.ofReal (d x y) := by
  rw [wasserstein1EDist_dirac_right, diracRadonProb_lintegral]

/-- Membership in `WassersteinSpace1 Z ℭ` can be checked at a single metric `d₀ ∈ ℭ` and a
single basepoint `p₀ : Z`. -/
theorem memWasserstein1_iff_of_mem {Z : Type u} [TopologicalSpace Z]
    {ℭ : CompatibleMetric.FiniteDistClass Z} {d₀ : CompatibleMetric Z} (hd₀ : d₀ ∈ ℭ)
    (p₀ : Z) (α : RadonProbMeasure Z) :
    MemWasserstein1 ℭ α ↔
      wasserstein1EDist d₀ α
        (@diracRadonProb Z _ (t2Space_of_finiteDistClass ℭ).t1Space p₀) < ⊤ := by
  have _ : T2Space Z := t2Space_of_finiteDistClass ℭ
  refine ⟨fun h ↦ h d₀ hd₀ p₀, fun h d hd p ↦ ?_⟩
  rw [wasserstein1EDist_dirac_right] at h ⊢
  have hed : edist d d₀ < ⊤ := CompatibleMetric.FiniteDistClass.edist_lt_top hd hd₀
  have hC : ∀ x y : Z, |d x y - d₀ x y| ≤ (edist d d₀).toReal := by
    intro x y
    have hle : ENNReal.ofReal |d x y - d₀ x y| ≤ edist d d₀ := by
      rw [CompatibleMetric.edist_eq_supEDist, CompatibleMetric.supEDist_def]
      exact le_iSup (fun p : Z × Z ↦ ENNReal.ofReal |d p.1 p.2 - d₀ p.1 p.2|) (x, y)
    rw [← ENNReal.ofReal_toReal hed.ne] at hle
    exact (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).mp hle
  have hle : ∀ x : Z, ENNReal.ofReal (d x p) ≤
      ENNReal.ofReal (d₀ x p₀) + ENNReal.ofReal ((edist d d₀).toReal + d p₀ p) := by
    intro x
    have htri : d x p ≤ d x p₀ + d p₀ p := d.dist_triangle x p₀ p
    have hdiff : d x p₀ - d₀ x p₀ ≤ (edist d d₀).toReal := (le_abs_self _).trans (hC x p₀)
    rw [← ENNReal.ofReal_add (d₀.dist_nonneg x p₀)
      (add_nonneg ENNReal.toReal_nonneg (d.dist_nonneg p₀ p))]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  have hmono : α.lintegral (fun x ↦ ENNReal.ofReal (d x p)) ≤
      α.lintegral (fun x ↦ ENNReal.ofReal (d₀ x p₀)) +
        ENNReal.ofReal ((edist d d₀).toReal + d p₀ p) := by
    calc
      α.lintegral (fun x ↦ ENNReal.ofReal (d x p))
          ≤ α.lintegral (fun x ↦
              ENNReal.ofReal (d₀ x p₀) + ENNReal.ofReal ((edist d d₀).toReal + d p₀ p)) :=
            MeasureTheory.lintegral_mono hle
      _ = α.lintegral (fun x ↦ ENNReal.ofReal (d₀ x p₀)) +
            ENNReal.ofReal ((edist d d₀).toReal + d p₀ p) := by
            let _ : MeasurableSpace Z := borel Z
            rw [RadonProbMeasure.lintegral_def, RadonProbMeasure.lintegral_def,
              MeasureTheory.lintegral_add_right _ measurable_const,
              MeasureTheory.lintegral_const, α.measure_univ, mul_one]
  exact hmono.trans_lt (ENNReal.add_lt_top.mpr ⟨h, ENNReal.ofReal_lt_top⟩)

/-- Every Dirac measure `diracRadonProb x` belongs to `WassersteinSpace1 Z ℭ`. -/
lemma memWasserstein1_diracRadonProb {Z : Type u} [TopologicalSpace Z]
    (ℭ : CompatibleMetric.FiniteDistClass Z) (x : Z) :
    MemWasserstein1 ℭ (@diracRadonProb Z _ (t2Space_of_finiteDistClass ℭ).t1Space x) := by
  have _ : T2Space Z := t2Space_of_finiteDistClass ℭ
  intro d _ p
  rw [wasserstein1EDist_dirac_dirac]
  exact ENNReal.ofReal_lt_top

/-- Every finite convex combination of Dirac measures belongs to `WassersteinSpace1 Z ℭ`. -/
lemma memWasserstein1_convexCombRadonProb {Z : Type u} [TopologicalSpace Z]
    (ℭ : CompatibleMetric.FiniteDistClass Z) {ι : Type*} (s : Finset ι) (c : ι → ℝ)
    (hc0 : ∀ i ∈ s, 0 ≤ c i) (hc1 : ∑ i ∈ s, c i = 1) (x : ι → Z) :
    MemWasserstein1 ℭ
      (@convexCombRadonProb Z _ (t2Space_of_finiteDistClass ℭ).t1Space _ s c hc0 hc1 x) := by
  have _ : T2Space Z := t2Space_of_finiteDistClass ℭ
  intro d _ p
  rw [wasserstein1EDist_dirac_right, convexCombRadonProb_lintegral]
  exact ENNReal.sum_lt_top.mpr fun _ _ ↦ ENNReal.mul_lt_top ENNReal.ofReal_lt_top
    ENNReal.ofReal_lt_top

/-- Every `Fin n` convex combination of Dirac measures belongs to `WassersteinSpace1 Z ℭ`. -/
lemma memWasserstein1_convexCombFinRadonProb {Z : Type u} [TopologicalSpace Z]
    (ℭ : CompatibleMetric.FiniteDistClass Z) {n : ℕ} (c : Fin n → ℝ)
    (hc0 : ∀ i, 0 ≤ c i) (hc1 : ∑ i, c i = 1) (x : Fin n → Z) :
    MemWasserstein1 ℭ
      (@convexCombFinRadonProb Z _ (t2Space_of_finiteDistClass ℭ).t1Space n c hc0 hc1 x) :=
  memWasserstein1_convexCombRadonProb ℭ Finset.univ c (fun i _ ↦ hc0 i) hc1 x

/-- Any space admitting a `RadonProbMeasure Z` is nonempty. -/
private lemma nonempty_of_radonProbMeasure {Z : Type u} [TopologicalSpace Z]
    (α : RadonProbMeasure Z) : Nonempty Z := by
  by_contra hempty
  rw [not_nonempty_iff] at hempty
  have h0 : α.toMeasure Set.univ = 0 := by
    rw [Set.univ_eq_empty_iff.mpr hempty]
    exact MeasureTheory.measure_empty
  have h1 := α.measure_univ
  rw [h0] at h1
  exact zero_ne_one h1

/-- Extended $1$-Wasserstein distance between elements of `WassersteinSpace1 Z ℭ` is finite. -/
theorem wasserstein1EDist_lt_top {Z : Type u} [TopologicalSpace Z]
    {ℭ : CompatibleMetric.FiniteDistClass Z} {d : CompatibleMetric Z} (hd : d ∈ ℭ)
    (α β : WassersteinSpace1 Z ℭ) :
    wasserstein1EDist d α.1 β.1 < ⊤ := by
  have _ : MetrizableSpace Z := metrizableSpace_of_finiteDistClass ℭ
  obtain ⟨p⟩ := nonempty_of_radonProbMeasure α.1
  let π := α.1.prod β.1
  have hπ := prod_isRadonCoupling α.1 β.1
  refine (wasserstein1EDist_le_of_isRadonCoupling hπ).trans_lt ?_
  have hle : ∀ q : Z × Z, ENNReal.ofReal (d q.1 q.2) ≤
      ENNReal.ofReal (d q.1 p) + ENNReal.ofReal (d q.2 p) := by
    intro q
    rw [← ENNReal.ofReal_add (d.dist_nonneg q.1 p) (d.dist_nonneg q.2 p)]
    exact ENNReal.ofReal_le_ofReal (by
      linarith [d.dist_triangle q.1 p q.2, d.dist_comm p q.2])
  let _ : MeasurableSpace Z := borel Z
  let _ : MeasurableSpace (Z × Z) := borel (Z × Z)
  have _ : BorelSpace Z := ⟨rfl⟩
  have _ : BorelSpace (Z × Z) := ⟨rfl⟩
  let mZ : MetricSpace Z := d.toMetricSpace
  have hg : @Measurable Z _ (borel Z) _ (fun x : Z ↦ ENNReal.ofReal (d x p)) :=
    (ENNReal.continuous_ofReal.comp (continuous_dist.comp
      (continuous_id.prodMk continuous_const))).measurable
  have hm1 : Measurable (fun q : Z × Z ↦ ENNReal.ofReal (d q.1 p)) :=
    (ENNReal.continuous_ofReal.comp (continuous_dist.comp
      (continuous_fst.prodMk continuous_const))).measurable
  have hmono : π.lintegral (fun q ↦ ENNReal.ofReal (d q.1 q.2)) ≤
      α.1.lintegral (fun x ↦ ENNReal.ofReal (d x p)) +
        β.1.lintegral (fun y ↦ ENNReal.ofReal (d y p)) := by
    calc
      π.lintegral (fun q ↦ ENNReal.ofReal (d q.1 q.2))
          ≤ π.lintegral (fun q ↦ ENNReal.ofReal (d q.1 p) + ENNReal.ofReal (d q.2 p)) :=
            MeasureTheory.lintegral_mono hle
      _ = π.lintegral (fun q ↦ ENNReal.ofReal (d q.1 p)) +
            π.lintegral (fun q ↦ ENNReal.ofReal (d q.2 p)) :=
            MeasureTheory.lintegral_add_left hm1 _
      _ = (π.mapContinuous Prod.fst continuous_fst).lintegral (fun x ↦ ENNReal.ofReal (d x p)) +
            (π.mapContinuous Prod.snd continuous_snd).lintegral
              (fun y ↦ ENNReal.ofReal (d y p)) := by
            rw [RadonProbMeasure.mapContinuous_lintegral continuous_fst π hg,
              RadonProbMeasure.mapContinuous_lintegral continuous_snd π hg]
      _ = α.1.lintegral (fun x ↦ ENNReal.ofReal (d x p)) +
            β.1.lintegral (fun y ↦ ENNReal.ofReal (d y p)) := by
            rw [hπ.mapContinuous_fst, hπ.mapContinuous_snd]
  have hαp : α.1.lintegral (fun x ↦ ENNReal.ofReal (d x p)) < ⊤ := by
    simpa [wasserstein1EDist_dirac_right] using α.2 d hd p
  have hβp : β.1.lintegral (fun y ↦ ENNReal.ofReal (d y p)) < ⊤ := by
    simpa [wasserstein1EDist_dirac_right] using β.2 d hd p
  exact hmono.trans_lt (ENNReal.add_lt_top.mpr ⟨hαp, hβp⟩)

/-- The real-valued $1$-Wasserstein distance `W_d(α, β)` on `WassersteinSpace1 Z ℭ`. -/
noncomputable def wasserstein1Dist {Z : Type u} [TopologicalSpace Z]
    {ℭ : CompatibleMetric.FiniteDistClass Z} {d : CompatibleMetric Z} (_hd : d ∈ ℭ)
    (α β : WassersteinSpace1 Z ℭ) : ℝ :=
  (wasserstein1EDist d α.1 β.1).toReal

/-- Nonnegativity of `wasserstein1Dist`. -/
lemma wasserstein1Dist_nonneg {Z : Type u} [TopologicalSpace Z]
    {ℭ : CompatibleMetric.FiniteDistClass Z} {d : CompatibleMetric Z} (hd : d ∈ ℭ)
    (α β : WassersteinSpace1 Z ℭ) :
    0 ≤ wasserstein1Dist hd α β :=
  ENNReal.toReal_nonneg

/-- Conversion between `wasserstein1Dist` and `wasserstein1EDist`. -/
lemma ofReal_wasserstein1Dist {Z : Type u} [TopologicalSpace Z]
    {ℭ : CompatibleMetric.FiniteDistClass Z} {d : CompatibleMetric Z} (hd : d ∈ ℭ)
    (α β : WassersteinSpace1 Z ℭ) :
    ENNReal.ofReal (wasserstein1Dist hd α β) = wasserstein1EDist d α.1 β.1 :=
  ENNReal.ofReal_toReal (wasserstein1EDist_lt_top hd α β).ne

/-- Canonical Dirac embedding `x ↦ δ_x` of `Z` into `WassersteinSpace1 Z ℭ`. -/
noncomputable def wasserstein1Emb (Z : Type u) [TopologicalSpace Z]
    (ℭ : CompatibleMetric.FiniteDistClass Z) (x : Z) : WassersteinSpace1 Z ℭ :=
  ⟨@diracRadonProb Z _ (t2Space_of_finiteDistClass ℭ).t1Space x,
    memWasserstein1_diracRadonProb ℭ x⟩

end WassersteinDefs

/-! ### 2. Kantorovich–Rubinstein Duality (`thm:krdual`) -/

section KantorovichRubinstein

/-- Every Lipschitz function with respect to `d ∈ ℭ` is integrable against any
`α : WassersteinSpace1 Z ℭ`. -/
theorem integrable_of_lipschitzWith {Z : Type u} [TopologicalSpace Z]
    {ℭ : CompatibleMetric.FiniteDistClass Z} {d : CompatibleMetric Z} (hd : d ∈ ℭ)
    (α : WassersteinSpace1 Z ℭ) {K : ℝ≥0} {f : Z → ℝ}
    (hf : @LipschitzWith Z ℝ d.toMetricSpace.toPseudoEMetricSpace _ K f) :
    α.1.Integrable f := by
  let _ : MetricSpace Z := d.toMetricSpace
  let _ : MeasurableSpace Z := borel Z
  have _ : BorelSpace Z := ⟨rfl⟩
  rw [RadonProbMeasure.integrable_def]
  obtain ⟨p⟩ := nonempty_of_radonProbMeasure α.1
  have hcont : Continuous f := hf.continuous
  refine ⟨hcont.aestronglyMeasurable, ?_⟩
  have hbound : ∀ x : Z, ‖f x‖ₑ ≤ ENNReal.ofReal |f p| + (K : ℝ≥0∞) * ENNReal.ofReal (d x p) := by
    intro x
    have hlip := hf.dist_le_mul x p
    rw [Real.dist_eq, d.toMetricSpace_dist] at hlip
    have habs : |f x| ≤ |f p| + (K : ℝ) * d x p := by
      have := abs_sub_abs_le_abs_sub (f x) (f p)
      linarith
    rw [Real.eNorm_eq_ofReal_abs]
    calc
      ENNReal.ofReal |f x| ≤ ENNReal.ofReal (|f p| + (K : ℝ) * d x p) :=
        ENNReal.ofReal_le_ofReal habs
      _ = ENNReal.ofReal |f p| + ENNReal.ofReal ((K : ℝ) * d x p) :=
        ENNReal.ofReal_add (abs_nonneg _) (mul_nonneg K.coe_nonneg (d.dist_nonneg x p))
      _ = ENNReal.ofReal |f p| + (K : ℝ≥0∞) * ENNReal.ofReal (d x p) := by
        rw [ENNReal.ofReal_mul K.coe_nonneg, ENNReal.ofReal_coe_nnreal]
  have hfin : α.1.lintegral (fun x ↦ ENNReal.ofReal (d x p)) < ⊤ := by
    simpa [wasserstein1EDist_dirac_right] using α.2 d hd p
  have hlint : (∫⁻ x, ‖f x‖ₑ ∂α.1.toMeasure) ≤
      ENNReal.ofReal |f p| + (K : ℝ≥0∞) * α.1.lintegral (fun x ↦ ENNReal.ofReal (d x p)) := by
    calc
      (∫⁻ x, ‖f x‖ₑ ∂α.1.toMeasure)
          ≤ ∫⁻ x, (ENNReal.ofReal |f p| + (K : ℝ≥0∞) * ENNReal.ofReal (d x p)) ∂α.1.toMeasure :=
            MeasureTheory.lintegral_mono hbound
      _ = ENNReal.ofReal |f p| + (K : ℝ≥0∞) * α.1.lintegral (fun x ↦ ENNReal.ofReal (d x p)) := by
            rw [MeasureTheory.lintegral_add_left measurable_const, MeasureTheory.lintegral_const,
              α.1.measure_univ, mul_one, MeasureTheory.lintegral_const_mul]
            · rw [RadonProbMeasure.lintegral_def]
            · exact (ENNReal.continuous_ofReal.comp
                (continuous_dist.comp (continuous_id.prodMk continuous_const))).measurable
  exact hlint.trans_lt (ENNReal.add_lt_top.mpr ⟨ENNReal.ofReal_lt_top,
    ENNReal.mul_lt_top ENNReal.coe_ne_top.lt_top hfin⟩)

/-- Weak Kantorovich–Rubinstein duality on arbitrary metrizable spaces: for any `1`-Lipschitz
function `f`, `ENNReal.ofReal (α.integral f - β.integral f) ≤ wasserstein1EDist d α β`. -/
theorem ofReal_integral_sub_integral_le_wasserstein1EDist {Z : Type u} [TopologicalSpace Z]
    {ℭ : CompatibleMetric.FiniteDistClass Z} {d : CompatibleMetric Z} (hd : d ∈ ℭ)
    (α β : WassersteinSpace1 Z ℭ) {f : Z → ℝ}
    (hf : @LipschitzWith Z ℝ d.toMetricSpace.toPseudoEMetricSpace _ 1 f) :
    ENNReal.ofReal (α.1.integral f - β.1.integral f) ≤ wasserstein1EDist d α.1 β.1 := by
  have _ : T2Space Z := t2Space_of_finiteDistClass ℭ
  let _ : MetricSpace Z := d.toMetricSpace
  let _ : MeasurableSpace (Z × Z) := borel (Z × Z)
  have _ : BorelSpace (Z × Z) := ⟨rfl⟩
  refine le_iInf₂ fun π hπ ↦ ?_
  by_cases htop : π.lintegral (fun q ↦ ENNReal.ofReal (d q.1 q.2)) = ⊤
  · rw [htop]
    exact le_top
  have hα : α.1.Integrable f := integrable_of_lipschitzWith hd α hf
  have hβ : β.1.Integrable f := integrable_of_lipschitzWith hd β hf
  rw [← hπ.integral_sub_eq hf.continuous hα hβ]
  have hdiff_int : π.Integrable (fun q ↦ f q.1 - f q.2) := by
    have h1 : π.Integrable (fun q ↦ f q.1) := by
      rw [← hπ.mapContinuous_fst] at hα
      exact (RadonProbMeasure.mapContinuous_integrable_iff_of_continuous continuous_fst π
        hf.continuous).mp hα
    have h2 : π.Integrable (fun q ↦ f q.2) := by
      rw [← hπ.mapContinuous_snd] at hβ
      exact (RadonProbMeasure.mapContinuous_integrable_iff_of_continuous continuous_snd π
        hf.continuous).mp hβ
    rw [RadonProbMeasure.integrable_def] at h1 h2 ⊢
    exact h1.sub h2
  have hd_int : π.Integrable (fun q ↦ d q.1 q.2) := by
    rw [RadonProbMeasure.integrable_def]
    refine ⟨continuous_dist.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]
    have hEq : (∫⁻ q, ‖d q.1 q.2‖ₑ ∂π.toMeasure) =
        π.lintegral (fun q ↦ ENNReal.ofReal (d q.1 q.2)) := by
      rw [RadonProbMeasure.lintegral_def]
      refine MeasureTheory.lintegral_congr_ae (.of_forall fun q ↦ ?_)
      simp only [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (d.dist_nonneg q.1 q.2)]
    rw [hEq]
    exact lt_top_iff_ne_top.mpr htop
  have hle : π.integral (fun q ↦ f q.1 - f q.2) ≤ π.integral (fun q ↦ d q.1 q.2) := by
    rw [RadonProbMeasure.integral_def, RadonProbMeasure.integral_def]
    refine MeasureTheory.integral_mono hdiff_int hd_int fun q ↦ ?_
    have hlip := hf.dist_le_mul q.1 q.2
    rw [NNReal.coe_one, one_mul, Real.dist_eq] at hlip
    exact (le_abs_self _).trans hlip
  calc
    ENNReal.ofReal (π.integral (fun q ↦ f q.1 - f q.2))
        ≤ ENNReal.ofReal (π.integral (fun q ↦ d q.1 q.2)) := ENNReal.ofReal_le_ofReal hle
    _ = π.lintegral (fun q ↦ ENNReal.ofReal (d q.1 q.2)) := by
        rw [RadonProbMeasure.integral_def, RadonProbMeasure.lintegral_def]
        exact MeasureTheory.ofReal_integral_eq_lintegral_ofReal hd_int
          (.of_forall fun q ↦ d.dist_nonneg q.1 q.2)

/-- Strong Kantorovich–Rubinstein duality in `MetricSpace Z` form: for `α, β` with finite first
moments, `wasserstein1EDist dist α β` is at most the supremum over `1`-Lipschitz `f : Z → ℝ` of
`ENNReal.ofReal (α.integral f - β.integral f)`. -/
private theorem krDuality_edist_of_metricSpace {Z : Type u} [MetricSpace Z]
    (α β : RadonProbMeasure Z)
    (hα_fin : ∀ p : Z, wasserstein1EDist dist α (diracRadonProb p) < ⊤)
    (hβ_fin : ∀ p : Z, wasserstein1EDist dist β (diracRadonProb p) < ⊤) :
    wasserstein1EDist dist α β ≤
      ⨆ (f : Z → ℝ) (_ : LipschitzWith 1 f), ENNReal.ofReal (α.integral f - β.integral f) := by
  classical
  -- Step 1: Extract σ-compact full-measure supports S_α, S_β and set S = S_α ∪ S_β.
  obtain ⟨Sα, hSα_sc, hSα_one⟩ := α.exists_isSigmaCompact_measure_eq_one
  obtain ⟨Sβ, hSβ_sc, hSβ_one⟩ := β.exists_isSigmaCompact_measure_eq_one
  let S : Set Z := Sα ∪ Sβ
  have hS_sc : IsSigmaCompact S := by
    have hunion : S = ⋃ b : Bool, if b then Sα else Sβ := by
      ext z; simp [S, Bool.exists_bool, or_comm]
    rw [hunion]
    exact isSigmaCompact_iUnion _ fun b ↦ by cases b <;> assumption
  have hS_measZ : @MeasurableSet Z (borel Z) S := borel_measurableSet_of_isSigmaCompact hS_sc
  have hαS : α.toMeasure S = 1 :=
    le_antisymm (by rw [← α.measure_univ]; exact measure_mono (Set.subset_univ S))
      (hSα_one ▸ measure_mono Set.subset_union_left)
  have hβS : β.toMeasure S = 1 :=
    le_antisymm (by rw [← β.measure_univ]; exact measure_mono (Set.subset_univ S))
      (hSβ_one ▸ measure_mono Set.subset_union_right)
  -- Step 2: S is σ-compact metrizable, hence separable; its closure Y in Completion Z is Polish.
  let Ztilde := UniformSpace.Completion Z
  let coeZ : Z → Ztilde := ((↑) : Z → Ztilde)
  have hcoe_iso : Isometry coeZ := UniformSpace.Completion.coe_isometry
  have hS_sep : TopologicalSpace.IsSeparable S := by
    let _ : SigmaCompactSpace S := isSigmaCompact_iff_sigmaCompactSpace.mp hS_sc
    let _ : SecondCountableTopology S := inferInstance
    simpa [Subtype.range_coe] using
      TopologicalSpace.isSeparable_range (continuous_subtype_val : Continuous (Subtype.val : S → Z))
  let Yset : Set Ztilde := closure (coeZ '' S)
  have hY_sep : TopologicalSpace.IsSeparable Yset :=
    (hS_sep.image hcoe_iso.continuous).closure
  let Y := ↥Yset
  have hY_closed : IsClosed Yset := isClosed_closure
  have _ : CompleteSpace Y := hY_closed.completeSpace_coe
  have _ : SeparableSpace Y := hY_sep.separableSpace
  have _ : SecondCountableTopology Y := UniformSpace.secondCountable_of_separable Y
  have _ : PolishSpace Y := ⟨⟩
  let _ : MeasurableSpace Z := borel Z
  have _ : BorelSpace Z := ⟨rfl⟩
  let _ : MeasurableSpace Ztilde := borel Ztilde
  have _ : BorelSpace Ztilde := ⟨rfl⟩
  let _ : MeasurableSpace Y := borel Y
  have _ : BorelSpace Y := ⟨rfl⟩
  -- Step 3: Push α, β to Ztilde, restrict to Y via comap Subtype.val.
  let αtilde : RadonProbMeasure Ztilde := α.mapContinuous coeZ hcoe_iso.continuous
  let βtilde : RadonProbMeasure Ztilde := β.mapContinuous coeZ hcoe_iso.continuous
  have hcoe_Y : ∀ x ∈ S, coeZ x ∈ Yset := fun x hx ↦ subset_closure ⟨x, hx, rfl⟩
  have hαtilde_Y : αtilde.toMeasure Yset = 1 := by
    refine le_antisymm (by rw [← αtilde.measure_univ]; exact measure_mono (Set.subset_univ _)) ?_
    rw [RadonProbMeasure.mapContinuous_apply hcoe_iso.continuous α hY_closed.measurableSet]
    exact hαS ▸ measure_mono (fun x hx ↦ hcoe_Y x hx)
  have hβtilde_Y : βtilde.toMeasure Yset = 1 := by
    refine le_antisymm (by rw [← βtilde.measure_univ]; exact measure_mono (Set.subset_univ _)) ?_
    rw [RadonProbMeasure.mapContinuous_apply hcoe_iso.continuous β hY_closed.measurableSet]
    exact hβS ▸ measure_mono (fun x hx ↦ hcoe_Y x hx)
  let embY : MeasurableEmbedding (Subtype.val : Y → Ztilde) :=
    hY_closed.isClosedEmbedding_subtypeVal.measurableEmbedding
  let αY : Measure Y := αtilde.toMeasure.comap Subtype.val
  let βY : Measure Y := βtilde.toMeasure.comap Subtype.val
  have hαY_prob : IsProbabilityMeasure αY := ⟨by
    rw [embY.comap_apply, Set.image_univ, Subtype.range_coe]
    exact hαtilde_Y⟩
  have hβY_prob : IsProbabilityMeasure βY := ⟨by
    rw [embY.comap_apply, Set.image_univ, Subtype.range_coe]
    exact hβtilde_Y⟩
  have hαY_map : αY.map Subtype.val = αtilde.toMeasure := by
    rw [embY.map_comap, Subtype.range_coe]
    have hYc : αtilde.toMeasure Ysetᶜ = 0 := by
      have hc := measure_compl hY_closed.measurableSet (measure_ne_top αtilde.toMeasure _)
      rw [αtilde.measure_univ, hαtilde_Y, tsub_self] at hc
      exact hc
    exact Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr hYc)
  have hβY_map : βY.map Subtype.val = βtilde.toMeasure := by
    rw [embY.map_comap, Subtype.range_coe]
    have hYc : βtilde.toMeasure Ysetᶜ = 0 := by
      have hc := measure_compl hY_closed.measurableSet (measure_ne_top βtilde.toMeasure _)
      rw [βtilde.measure_univ, hβtilde_Y, tsub_self] at hc
      exact hc
    exact Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr hYc)
  -- Step 4: Verify HasFiniteMoment 1 αY and βY.
  obtain ⟨p⟩ := nonempty_of_radonProbMeasure α
  have hα_mom : TauCeti.HasFiniteMoment 1 αY := by
    have hαp : α.lintegral (fun x ↦ ENNReal.ofReal (dist x p)) < ⊤ := by
      have h1 : wasserstein1EDist (CompatibleMetric.ofSelf Z) α (diracRadonProb p) < ⊤ := hα_fin p
      rw [wasserstein1EDist_dirac_right (CompatibleMetric.ofSelf Z) α p] at h1
      simpa using h1
    obtain ⟨q₀, hq₀⟩ : S.Nonempty := by
      by_contra hne
      rw [Set.not_nonempty_iff_eq_empty] at hne
      rw [hne, measure_empty] at hαS
      exact zero_ne_one hαS
    let y₀ : Y := ⟨coeZ q₀, hcoe_Y q₀ hq₀⟩
    refine (TauCeti.hasFiniteMoment_iff_lintegral_edist_rpow_ne_top
      one_ne_zero ENNReal.one_ne_top y₀ αY).mpr ?_
    simp only [ENNReal.toReal_one, ENNReal.rpow_one]
    have heq : (∫⁻ y : Y, edist y₀ y ∂αY) = α.lintegral (fun x ↦ edist q₀ x) := by
      have h1 : (∫⁻ y : Y, edist y₀ y ∂αY) =
          ∫⁻ z : Ztilde, edist (coeZ q₀) z ∂αtilde.toMeasure := by
        rw [← hαY_map, MeasureTheory.lintegral_map (by fun_prop) embY.measurable]
        rfl
      rw [h1, ← RadonProbMeasure.lintegral_def,
        RadonProbMeasure.mapContinuous_lintegral hcoe_iso.continuous α (by fun_prop)]
      rw [RadonProbMeasure.lintegral_def]
      refine MeasureTheory.lintegral_congr_ae (.of_forall fun x ↦ ?_)
      exact hcoe_iso.edist_eq q₀ x
    rw [heq]
    have hle : ∀ x : Z, edist q₀ x ≤ ENNReal.ofReal (dist x p) + ENNReal.ofReal (dist q₀ p) := by
      intro x
      rw [edist_dist, ← ENNReal.ofReal_add dist_nonneg dist_nonneg]
      exact ENNReal.ofReal_le_ofReal (by linarith [dist_triangle q₀ p x, dist_comm x p])
    have hlt : α.lintegral (fun x ↦ edist q₀ x) < ⊤ := by
      calc
        α.lintegral (fun x ↦ edist q₀ x)
            ≤ α.lintegral (fun x ↦ ENNReal.ofReal (dist x p) + ENNReal.ofReal (dist q₀ p)) :=
              MeasureTheory.lintegral_mono hle
        _ = α.lintegral (fun x ↦ ENNReal.ofReal (dist x p)) + ENNReal.ofReal (dist q₀ p) := by
              rw [RadonProbMeasure.lintegral_def, RadonProbMeasure.lintegral_def,
                MeasureTheory.lintegral_add_right _ measurable_const,
                MeasureTheory.lintegral_const, α.measure_univ, mul_one]
        _ < ⊤ := ENNReal.add_lt_top.mpr ⟨hαp, ENNReal.ofReal_lt_top⟩
    exact hlt.ne
  have hβ_mom : TauCeti.HasFiniteMoment 1 βY := by
    have hβp : β.lintegral (fun x ↦ ENNReal.ofReal (dist x p)) < ⊤ := by
      have h1 : wasserstein1EDist (CompatibleMetric.ofSelf Z) β (diracRadonProb p) < ⊤ := hβ_fin p
      rw [wasserstein1EDist_dirac_right (CompatibleMetric.ofSelf Z) β p] at h1
      simpa using h1
    obtain ⟨q₀, hq₀⟩ : S.Nonempty := by
      by_contra hne
      rw [Set.not_nonempty_iff_eq_empty] at hne
      rw [hne, measure_empty] at hβS
      exact zero_ne_one hβS
    let y₀ : Y := ⟨coeZ q₀, hcoe_Y q₀ hq₀⟩
    refine (TauCeti.hasFiniteMoment_iff_lintegral_edist_rpow_ne_top
      one_ne_zero ENNReal.one_ne_top y₀ βY).mpr ?_
    simp only [ENNReal.toReal_one, ENNReal.rpow_one]
    have heq : (∫⁻ y : Y, edist y₀ y ∂βY) = β.lintegral (fun x ↦ edist q₀ x) := by
      have h1 : (∫⁻ y : Y, edist y₀ y ∂βY) =
          ∫⁻ z : Ztilde, edist (coeZ q₀) z ∂βtilde.toMeasure := by
        rw [← hβY_map, MeasureTheory.lintegral_map (by fun_prop) embY.measurable]
        rfl
      rw [h1, ← RadonProbMeasure.lintegral_def,
        RadonProbMeasure.mapContinuous_lintegral hcoe_iso.continuous β (by fun_prop)]
      rw [RadonProbMeasure.lintegral_def]
      refine MeasureTheory.lintegral_congr_ae (.of_forall fun x ↦ ?_)
      exact hcoe_iso.edist_eq q₀ x
    rw [heq]
    have hle : ∀ x : Z, edist q₀ x ≤ ENNReal.ofReal (dist x p) + ENNReal.ofReal (dist q₀ p) := by
      intro x
      rw [edist_dist, ← ENNReal.ofReal_add dist_nonneg dist_nonneg]
      exact ENNReal.ofReal_le_ofReal (by linarith [dist_triangle q₀ p x, dist_comm x p])
    have hlt : β.lintegral (fun x ↦ edist q₀ x) < ⊤ := by
      calc
        β.lintegral (fun x ↦ edist q₀ x)
            ≤ β.lintegral (fun x ↦ ENNReal.ofReal (dist x p) + ENNReal.ofReal (dist q₀ p)) :=
              MeasureTheory.lintegral_mono hle
        _ = β.lintegral (fun x ↦ ENNReal.ofReal (dist x p)) + ENNReal.ofReal (dist q₀ p) := by
              rw [RadonProbMeasure.lintegral_def, RadonProbMeasure.lintegral_def,
                MeasureTheory.lintegral_add_right _ measurable_const,
                MeasureTheory.lintegral_const, β.measure_univ, mul_one]
        _ < ⊤ := ENNReal.add_lt_top.mpr ⟨hβp, ENNReal.ofReal_lt_top⟩
    exact hlt.ne
  -- Step 5: Pull couplings of (αY, βY) back through S × S to Radon couplings of (α, β).
  have hle_tau : wasserstein1EDist dist α β ≤ TauCeti.wassersteinEDist 1 αY βY := by
    refine TauCeti.le_wassersteinEDist fun πY hπY ↦ ?_
    have _ : IsProbabilityMeasure πY := ⟨by
      have hfst : πY (Prod.fst ⁻¹' (Set.univ : Set Y)) = αY Set.univ := by
        rw [← Measure.fst_apply .univ, hπY.fst_eq]
      rw [Set.preimage_univ] at hfst
      rw [hfst]
      exact @MeasureTheory.measure_univ Y (borel Y) αY hαY_prob⟩
    rw [MeasureTheory.eLpNorm_one_eq_lintegral_eNorm]
    swap
    · exact continuous_edist.aestronglyMeasurable
    let coeSY : S → Y := fun x ↦ ⟨coeZ x.1, hcoe_Y x.1 x.2⟩
    have hcoeSY_iso : Isometry coeSY := fun a b ↦ hcoe_iso.edist_eq a.1 b.1
    have hcoeSY_emb : Topology.IsEmbedding coeSY := hcoeSY_iso.isEmbedding
    have hS_range_sc : IsSigmaCompact (Set.range coeSY) := by
      let _ : SigmaCompactSpace S := isSigmaCompact_iff_sigmaCompactSpace.mp hS_sc
      exact isSigmaCompact_range hcoeSY_iso.continuous
    have hS_range_meas : MeasurableSet (Set.range coeSY) :=
      borel_measurableSet_of_isSigmaCompact hS_range_sc
    let _ : SigmaCompactSpace S := isSigmaCompact_iff_sigmaCompactSpace.mp hS_sc
    let _ : SecondCountableTopology S := inferInstance
    let _ : MeasurableSpace S := borel S
    have _ : BorelSpace S := ⟨rfl⟩
    have hembSY : MeasurableEmbedding coeSY := hcoeSY_emb.measurableEmbedding hS_range_meas
    let _ : MeasurableSpace (S × S) := Prod.instMeasurableSpace
    have _ : BorelSpace (S × S) := Prod.borelSpace
    let _ : MeasurableSpace (Y × Y) := Prod.instMeasurableSpace
    have _ : BorelSpace (Y × Y) := Prod.borelSpace
    have hprod_emb : Topology.IsEmbedding (Prod.map coeSY coeSY) := hcoeSY_emb.prodMap hcoeSY_emb
    have hprod_range : Set.range (Prod.map coeSY coeSY) = Set.range coeSY ×ˢ Set.range coeSY := by
      ext p; simp
    have hemb_prod : MeasurableEmbedding (Prod.map coeSY coeSY) :=
      hprod_emb.measurableEmbedding (hprod_range ▸ hS_range_meas.prod hS_range_meas)
    have hαY_range : αY (Set.range coeSY) = 1 := by
      rw [embY.comap_apply]
      have himg : Subtype.val '' Set.range coeSY = coeZ '' S := by
        ext z
        simp only [Set.mem_image, Set.mem_range, Subtype.exists, coeSY]
        constructor
        · rintro ⟨w, hw, ⟨x, hx, hwx⟩, rfl⟩; exact ⟨x, hx, congrArg Subtype.val hwx⟩
        · rintro ⟨x, hx, rfl⟩; exact ⟨coeZ x, hcoe_Y x hx, ⟨x, hx, rfl⟩, rfl⟩
      rw [himg, RadonProbMeasure.mapContinuous_apply hcoe_iso.continuous α
        (borel_measurableSet_of_isSigmaCompact (hS_sc.image hcoe_iso.continuous))]
      exact le_antisymm (by rw [← α.measure_univ]; exact measure_mono (Set.subset_univ _))
        (hαS ▸ measure_mono (Set.subset_preimage_image coeZ S))
    have hβY_range : βY (Set.range coeSY) = 1 := by
      rw [embY.comap_apply]
      have himg : Subtype.val '' Set.range coeSY = coeZ '' S := by
        ext z
        simp only [Set.mem_image, Set.mem_range, Subtype.exists, coeSY]
        constructor
        · rintro ⟨w, hw, ⟨x, hx, hwx⟩, rfl⟩; exact ⟨x, hx, congrArg Subtype.val hwx⟩
        · rintro ⟨x, hx, rfl⟩; exact ⟨coeZ x, hcoe_Y x hx, ⟨x, hx, rfl⟩, rfl⟩
      rw [himg, RadonProbMeasure.mapContinuous_apply hcoe_iso.continuous β
        (borel_measurableSet_of_isSigmaCompact (hS_sc.image hcoe_iso.continuous))]
      exact le_antisymm (by rw [← β.measure_univ]; exact measure_mono (Set.subset_univ _))
        (hβS ▸ measure_mono (Set.subset_preimage_image coeZ S))
    let πS : Measure (S × S) := πY.comap (Prod.map coeSY coeSY)
    have hπS_prob : IsProbabilityMeasure πS := ⟨by
      rw [hemb_prod.comap_apply, Set.image_univ, hprod_range]
      have hc1 : πY ((Set.range coeSY)ᶜ ×ˢ Set.univ) = 0 := by
        rw [Set.prod_univ, ← Measure.fst_apply hS_range_meas.compl, hπY.fst_eq]
        have hc := measure_compl hS_range_meas (measure_ne_top αY _)
        rw [measure_univ, hαY_range, tsub_self] at hc
        exact hc
      have hc2 : πY (Set.univ ×ˢ (Set.range coeSY)ᶜ) = 0 := by
        rw [Set.univ_prod, ← Measure.snd_apply hS_range_meas.compl, hπY.snd_eq]
        have hc := measure_compl hS_range_meas (measure_ne_top βY _)
        rw [measure_univ, hβY_range, tsub_self] at hc
        exact hc
      have hcompl_sub : (Set.range coeSY ×ˢ Set.range coeSY)ᶜ ⊆
          ((Set.range coeSY)ᶜ ×ˢ Set.univ) ∪ (Set.univ ×ˢ (Set.range coeSY)ᶜ) := by
        intro p hp
        simp only [Set.mem_compl_iff, Set.mem_prod, not_and] at hp
        by_cases h1 : p.1 ∈ Set.range coeSY
        · exact Or.inr ⟨trivial, hp h1⟩
        · exact Or.inl ⟨h1, trivial⟩
      have hcompl0 : πY (Set.range coeSY ×ˢ Set.range coeSY)ᶜ = 0 :=
        le_antisymm ((measure_mono hcompl_sub).trans
          ((measure_union_le _ _).trans (by rw [hc1, hc2, zero_add]))) zero_le
      have hc := measure_compl (hS_range_meas.prod hS_range_meas) (measure_ne_top πY _)
      have hπY_univ : πY Set.univ = 1 := @MeasureTheory.measure_univ _ _ πY inferInstance
      have hle1 : πY (Set.range coeSY ×ˢ Set.range coeSY) ≤ 1 := by
        simpa [hπY_univ] using
          measure_mono (μ := πY) (Set.subset_univ (Set.range coeSY ×ˢ Set.range coeSY))
      rw [hπY_univ, hcompl0] at hc
      exact le_antisymm hle1 (tsub_eq_zero_iff_le.mp hc.symm)⟩
    have hπS_reg : Measure.InnerRegular πS := by
      let _ := hπS_prob
      infer_instance
    let _ : MeasurableSpace (Z × Z) := borel (Z × Z)
    have _ : BorelSpace (Z × Z) := ⟨rfl⟩
    let j : S × S → Z × Z := Prod.map Subtype.val Subtype.val
    have hj : Continuous j := continuous_subtype_val.prodMap continuous_subtype_val
    let π : RadonProbMeasure (Z × Z) :=
      { toMeasure := πS.map j
        isProbability := (Measure.isProbabilityMeasure_map_iff hj.measurable.aemeasurable).mpr
          hπS_prob
        innerRegular := by
          intro A hA ε hε
          have hpre : MeasurableSet (j ⁻¹' A) := hj.measurable hA
          obtain ⟨K, hKA, hKc, hKlt⟩ :=
            hpre.exists_isCompact_sdiff_lt (measure_ne_top πS (j ⁻¹' A)) hε.ne'
          refine ⟨j '' K, Set.image_subset_iff.mpr hKA, hKc.image hj, ?_⟩
          have himg_meas : MeasurableSet (j '' K) := (hKc.image hj).isClosed.measurableSet
          rw [Measure.map_apply hj.measurable (hA.diff himg_meas)]
          have hsub : j ⁻¹' (A \ j '' K) ⊆ j ⁻¹' A \ K := by
            rintro x ⟨hxA, hxn⟩
            exact ⟨hxA, fun hxK ↦ hxn ⟨x, hxK, rfl⟩⟩
          exact (measure_mono hsub).trans_lt hKlt }
    have hπS_map : πS.map (Prod.map coeSY coeSY) = πY := by
      rw [hemb_prod.map_comap, hprod_range]
      have hcompl0 : πY (Set.range coeSY ×ˢ Set.range coeSY)ᶜ = 0 := by
        have hc := measure_compl (hS_range_meas.prod hS_range_meas) (measure_ne_top πY _)
        have hfull : πY (Set.range coeSY ×ˢ Set.range coeSY) = 1 := by
          have := @measure_univ _ _ πS hπS_prob
          rwa [hemb_prod.comap_apply, Set.image_univ, hprod_range] at this
        rw [hfull, measure_univ, tsub_self] at hc
        exact hc
      exact Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr hcompl0)
    have hπ_coup : IsRadonCoupling π α β := by
      have hembS : MeasurableEmbedding (Subtype.val : S → Z) :=
        Topology.IsEmbedding.subtypeVal.measurableEmbedding
          (by rw [Subtype.range_coe]; exact hS_measZ)
      refine ⟨fun A hA ↦ ?_, fun A hA ↦ ?_⟩
      · rw [Set.prod_univ]
        have hpm : MeasurableSet (Prod.fst ⁻¹' A : Set (Z × Z)) := continuous_fst.measurable hA
        change (πS.map j) (Prod.fst ⁻¹' A) = α.toMeasure A
        rw [Measure.map_apply hj.measurable hpm]
        have hpre1 : j ⁻¹' (Prod.fst ⁻¹' A) = (Subtype.val ⁻¹' A) ×ˢ Set.univ := by ext p; simp [j]
        rw [hpre1]
        have hB : MeasurableSet (coeSY '' (Subtype.val ⁻¹' A)) :=
          hembSY.measurableSet_image.mpr (hembS.measurable hA)
        have hpre2 : (Prod.map coeSY coeSY) ⁻¹' (Prod.fst ⁻¹' (coeSY '' (Subtype.val ⁻¹' A))) =
            (Subtype.val ⁻¹' A) ×ˢ Set.univ := by
          ext p
          simp [hembSY.injective.eq_iff]
        rw [← hpre2, ← Measure.map_apply hemb_prod.measurable (measurable_fst hB), hπS_map,
          ← Measure.fst_apply hB, hπY.fst_eq, embY.comap_apply]
        have himgA : Subtype.val '' (coeSY '' (Subtype.val ⁻¹' A)) = coeZ '' (A ∩ S) := by
          ext z
          simp only [Set.mem_image, Subtype.exists, Set.mem_preimage, Set.mem_inter_iff, coeSY]
          constructor
          · rintro ⟨w, hw, ⟨x, hxS, hxA, hwx⟩, rfl⟩
            exact ⟨x, ⟨hxA, hxS⟩, congrArg Subtype.val hwx⟩
          · rintro ⟨x, ⟨hxA, hxS⟩, rfl⟩; exact ⟨coeZ x, hcoe_Y x hxS, ⟨x, hxS, hxA, rfl⟩, rfl⟩
        have himg_meas : MeasurableSet (coeZ '' (A ∩ S)) :=
          himgA ▸ embY.measurableSet_image.mpr hB
        rw [himgA, RadonProbMeasure.mapContinuous_apply hcoe_iso.continuous α himg_meas,
          Set.preimage_image_eq _ hcoe_iso.injective]
        have hSc : α.toMeasure Sᶜ = 0 := by
          have huniv := measure_compl hS_measZ (measure_ne_top α.toMeasure _)
          rw [α.measure_univ, hαS, tsub_self] at huniv
          exact huniv
        have hdisj : Disjoint (A ∩ S) (A \ S) :=
          disjoint_sdiff_self_right.mono_left Set.inter_subset_right
        have hunion : A = (A ∩ S) ∪ (A \ S) := (Set.inter_union_sdiff _ _).symm
        have hdiff0 : α.toMeasure (A \ S) = 0 :=
          le_antisymm ((measure_mono (Set.sdiff_subset_compl A S)).trans_eq hSc) zero_le
        conv_rhs => rw [hunion, measure_union hdisj (hA.diff hS_measZ), hdiff0, add_zero]
      · rw [Set.univ_prod]
        have hpm : MeasurableSet (Prod.snd ⁻¹' A : Set (Z × Z)) := continuous_snd.measurable hA
        change (πS.map j) (Prod.snd ⁻¹' A) = β.toMeasure A
        rw [Measure.map_apply hj.measurable hpm]
        have hpre1 : j ⁻¹' (Prod.snd ⁻¹' A) = Set.univ ×ˢ (Subtype.val ⁻¹' A) := by ext p; simp [j]
        rw [hpre1]
        have hB : MeasurableSet (coeSY '' (Subtype.val ⁻¹' A)) :=
          hembSY.measurableSet_image.mpr (hembS.measurable hA)
        have hpre2 : (Prod.map coeSY coeSY) ⁻¹' (Prod.snd ⁻¹' (coeSY '' (Subtype.val ⁻¹' A))) =
            Set.univ ×ˢ (Subtype.val ⁻¹' A) := by
          ext p
          simp [hembSY.injective.eq_iff]
        rw [← hpre2, ← Measure.map_apply hemb_prod.measurable (measurable_snd hB), hπS_map,
          ← Measure.snd_apply hB, hπY.snd_eq, embY.comap_apply]
        have himgA : Subtype.val '' (coeSY '' (Subtype.val ⁻¹' A)) = coeZ '' (A ∩ S) := by
          ext z
          simp only [Set.mem_image, Subtype.exists, Set.mem_preimage, Set.mem_inter_iff, coeSY]
          constructor
          · rintro ⟨w, hw, ⟨x, hxS, hxA, hwx⟩, rfl⟩
            exact ⟨x, ⟨hxA, hxS⟩, congrArg Subtype.val hwx⟩
          · rintro ⟨x, ⟨hxA, hxS⟩, rfl⟩; exact ⟨coeZ x, hcoe_Y x hxS, ⟨x, hxS, hxA, rfl⟩, rfl⟩
        have himg_meas : MeasurableSet (coeZ '' (A ∩ S)) :=
          himgA ▸ embY.measurableSet_image.mpr hB
        rw [himgA, RadonProbMeasure.mapContinuous_apply hcoe_iso.continuous β himg_meas,
          Set.preimage_image_eq _ hcoe_iso.injective]
        have hSc : β.toMeasure Sᶜ = 0 := by
          have huniv := measure_compl hS_measZ (measure_ne_top β.toMeasure _)
          rw [β.measure_univ, hβS, tsub_self] at huniv
          exact huniv
        have hdisj : Disjoint (A ∩ S) (A \ S) :=
          disjoint_sdiff_self_right.mono_left Set.inter_subset_right
        have hunion : A = (A ∩ S) ∪ (A \ S) := (Set.inter_union_sdiff _ _).symm
        have hdiff0 : β.toMeasure (A \ S) = 0 :=
          le_antisymm ((measure_mono (Set.sdiff_subset_compl A S)).trans_eq hSc) zero_le
        conv_rhs => rw [hunion, measure_union hdisj (hA.diff hS_measZ), hdiff0, add_zero]
    refine (wasserstein1EDist_le_of_isRadonCoupling hπ_coup).trans_eq ?_
    rw [RadonProbMeasure.lintegral_def]
    change (∫⁻ q : Z × Z, ENNReal.ofReal (dist q.1 q.2) ∂(πS.map j)) =
      ∫⁻ p : Y × Y, ‖edist p.1 p.2‖ₑ ∂πY
    rw [MeasureTheory.lintegral_map (f := fun q : Z × Z ↦ ENNReal.ofReal (dist q.1 q.2))
      (by fun_prop) hj.measurable]
    have hcost : (fun q : S × S ↦ ENNReal.ofReal (dist (j q).1 (j q).2)) =
        fun q : S × S ↦ edist (coeSY q.1) (coeSY q.2) := by
      ext q
      rw [← edist_dist]
      exact (hcoeSY_iso.edist_eq q.1 q.2).symm
    simp_rw [eNorm_eq_self]
    rw [hcost, ← hπS_map, MeasureTheory.lintegral_map (f := fun p : Y × Y ↦ edist p.1 p.2)
      (by fun_prop) hemb_prod.measurable]
    rfl
  -- Step 6: Combine with TauCeti KR duality on Y and extend 1-Lipschitz functions to Z.
  refine hle_tau.trans ?_
  rw [TauCeti.wassersteinEDist_one_eq_iSup hα_mom hβ_mom]
  refine iSup₂_le fun g hg ↦ ?_
  have hrestrict : Yset.domRestrict (fun z : Ztilde ↦ if h : z ∈ Yset then g ⟨z, h⟩ else 0) = g :=
    funext fun y ↦ dite_eq_left y.2
  obtain ⟨G, hG, hGg⟩ :=
    LipschitzOnWith.extend_real (lipschitzOnWith_iff_restrict.2 (hrestrict ▸ hg))
  have hGY : ∀ y : Y, G y = g y := fun y ↦ by simpa [y.2] using (hGg y.2).symm
  let f : Z → ℝ := G ∘ coeZ
  have hf : LipschitzWith 1 f := by simpa using hG.comp hcoe_iso.lipschitzWith
  have hint_eq (ρY : Measure Y) (ρ : RadonProbMeasure Z) (hmap : ρY.map Subtype.val =
      (ρ.mapContinuous coeZ hcoe_iso.continuous).toMeasure) :
      ∫ y, g y ∂ρY = ρ.integral f := by
    have h1 : ∫ y, g y ∂ρY = ∫ z, G z ∂(ρY.map Subtype.val) := by
      rw [MeasureTheory.integral_map embY.measurable.aemeasurable
        hG.continuous.aestronglyMeasurable]
      simp only [hGY]
      rfl
    rw [h1, hmap, ← RadonProbMeasure.integral_def]
    exact RadonProbMeasure.mapContinuous_integral_of_continuous hcoe_iso.continuous ρ
      hG.continuous
  refine le_iSup₂_of_le f hf (le_of_eq ?_)
  rw [hint_eq αY α hαY_map, hint_eq βY β hβY_map]

/-- Kantorovich–Rubinstein duality in `ℝ≥0∞` on an arbitrary metrizable space `Z` with compatible
metric `d ∈ ℭ`. -/
theorem wasserstein1EDist_eq_iSup_lipschitz {Z : Type u} [TopologicalSpace Z]
    {ℭ : CompatibleMetric.FiniteDistClass Z} {d : CompatibleMetric Z} (hd : d ∈ ℭ)
    (α β : WassersteinSpace1 Z ℭ) :
    wasserstein1EDist d α.1 β.1 =
      ⨆ (f : Z → ℝ) (_ : @LipschitzWith Z ℝ d.toMetricSpace.toPseudoEMetricSpace _ 1 f),
        ENNReal.ofReal (α.1.integral f - β.1.integral f) := by
  refine le_antisymm ?_ (iSup₂_le fun _ hf ↦
    ofReal_integral_sub_integral_le_wasserstein1EDist hd α β hf)
  let mZ : MetricSpace Z := d.toMetricSpace
  have hα : ∀ p : Z, wasserstein1EDist dist α.1 (diracRadonProb p) < ⊤ := fun p ↦ α.2 d hd p
  have hβ : ∀ p : Z, wasserstein1EDist dist β.1 (diracRadonProb p) < ⊤ := fun p ↦ β.2 d hd p
  exact krDuality_edist_of_metricSpace α.1 β.1 hα hβ

/-- Boundedness of the set of integral differences over `1`-Lipschitz functions. -/
lemma bddAbove_integral_sub_integral_lipschitz {Z : Type u} [TopologicalSpace Z]
    {ℭ : CompatibleMetric.FiniteDistClass Z} {d : CompatibleMetric Z} (hd : d ∈ ℭ)
    (α β : WassersteinSpace1 Z ℭ) :
    BddAbove {r : ℝ | ∃ f : Z → ℝ,
      @LipschitzWith Z ℝ d.toMetricSpace.toPseudoEMetricSpace _ 1 f ∧
      r = α.1.integral f - β.1.integral f} := by
  refine ⟨wasserstein1Dist hd α β, ?_⟩
  rintro r ⟨f, hf, rfl⟩
  have hle := ofReal_integral_sub_integral_le_wasserstein1EDist hd α β hf
  rw [← ofReal_wasserstein1Dist hd α β] at hle
  exact (ENNReal.ofReal_le_ofReal_iff (wasserstein1Dist_nonneg hd α β)).mp hle

/-- Real-valued Kantorovich–Rubinstein duality: `wasserstein1Dist hd α β` equals the supremum of
`α.integral f - β.integral f` over all `1`-Lipschitz functions `f : Z → ℝ`. -/
theorem wasserstein1Dist_eq_sSup_lipschitz {Z : Type u} [TopologicalSpace Z]
    {ℭ : CompatibleMetric.FiniteDistClass Z} {d : CompatibleMetric Z} (hd : d ∈ ℭ)
    (α β : WassersteinSpace1 Z ℭ) :
    wasserstein1Dist hd α β =
      sSup {r : ℝ | ∃ f : Z → ℝ,
        @LipschitzWith Z ℝ d.toMetricSpace.toPseudoEMetricSpace _ 1 f ∧
        r = α.1.integral f - β.1.integral f} := by
  let S := {r : ℝ | ∃ f : Z → ℝ,
    @LipschitzWith Z ℝ d.toMetricSpace.toPseudoEMetricSpace _ 1 f ∧
    r = α.1.integral f - β.1.integral f}
  have hne : S.Nonempty := by
    let _ : MetricSpace Z := d.toMetricSpace
    refine ⟨0, fun _ ↦ 0, (LipschitzWith.const 0).weaken (by simp), ?_⟩
    rw [RadonProbMeasure.integral_def, RadonProbMeasure.integral_def]
    simp
  have h0S : 0 ≤ sSup S := le_csSup (bddAbove_integral_sub_integral_lipschitz hd α β) (by
    let _ : MetricSpace Z := d.toMetricSpace
    refine ⟨fun _ ↦ 0, (LipschitzWith.const 0).weaken (by simp), ?_⟩
    rw [RadonProbMeasure.integral_def, RadonProbMeasure.integral_def]
    simp)
  refine le_antisymm ?_ (csSup_le hne ?_)
  · have hE : ENNReal.ofReal (wasserstein1Dist hd α β) ≤ ENNReal.ofReal (sSup S) := by
      rw [ofReal_wasserstein1Dist, wasserstein1EDist_eq_iSup_lipschitz hd α β]
      refine iSup₂_le fun f hf ↦ ENNReal.ofReal_le_ofReal ?_
      exact le_csSup (bddAbove_integral_sub_integral_lipschitz hd α β) ⟨f, hf, rfl⟩
    exact (ENNReal.ofReal_le_ofReal_iff h0S).mp hE
  · rintro r ⟨f, hf, rfl⟩
    have hE := ofReal_integral_sub_integral_le_wasserstein1EDist hd α β hf
    rw [← ofReal_wasserstein1Dist hd α β] at hE
    exact (ENNReal.ofReal_le_ofReal_iff (wasserstein1Dist_nonneg hd α β)).mp hE

end KantorovichRubinstein

/-! ### 3. Metric Space Structure, Isometric Embedding, and Metric Class -/

section MetricStructure

/-- Symmetry of `wasserstein1Dist`. -/
theorem wasserstein1Dist_comm {Z : Type u} [TopologicalSpace Z]
    {ℭ : CompatibleMetric.FiniteDistClass Z} {d : CompatibleMetric Z} (hd : d ∈ ℭ)
    (α β : WassersteinSpace1 Z ℭ) :
    wasserstein1Dist hd α β = wasserstein1Dist hd β α := by
  have _ : T2Space Z := t2Space_of_finiteDistClass ℭ
  simp [wasserstein1Dist, wasserstein1EDist_comm]

/-- Self-distance vanishes in `wasserstein1EDist`. -/
@[simp]
theorem wasserstein1EDist_self {Z : Type u} [TopologicalSpace Z] [T2Space Z]
    (d : CompatibleMetric Z) (α : RadonProbMeasure Z) :
    wasserstein1EDist d α α = 0 := by
  let _ : MetricSpace Z := d.toMetricSpace
  let _ : MeasurableSpace (Z × Z) := borel (Z × Z)
  have _ : BorelSpace (Z × Z) := ⟨rfl⟩
  have hg : @Measurable (Z × Z) _ (borel (Z × Z)) _
      (fun q : Z × Z ↦ ENNReal.ofReal (d q.1 q.2)) :=
    (ENNReal.continuous_ofReal.comp continuous_dist).measurable
  refine le_antisymm ?_ zero_le
  refine (wasserstein1EDist_le_of_isRadonCoupling
    (isRadonCoupling_diagRadonCoupling α)).trans_eq ?_
  rw [diagRadonCoupling_def, RadonProbMeasure.mapContinuous_lintegral _ α hg]
  simp [RadonProbMeasure.lintegral_def]

/-- Self-distance vanishes in `wasserstein1Dist`. -/
@[simp]
theorem wasserstein1Dist_self {Z : Type u} [TopologicalSpace Z]
    {ℭ : CompatibleMetric.FiniteDistClass Z} {d : CompatibleMetric Z} (hd : d ∈ ℭ)
    (α : WassersteinSpace1 Z ℭ) :
    wasserstein1Dist hd α α = 0 := by
  have _ : T2Space Z := t2Space_of_finiteDistClass ℭ
  simp [wasserstein1Dist]

/-- Triangle inequality for `wasserstein1EDist` on `WassersteinSpace1 Z ℭ`. -/
theorem wasserstein1EDist_triangle {Z : Type u} [TopologicalSpace Z]
    {ℭ : CompatibleMetric.FiniteDistClass Z} {d : CompatibleMetric Z} (hd : d ∈ ℭ)
    (α β γ : WassersteinSpace1 Z ℭ) :
    wasserstein1EDist d α.1 γ.1 ≤ wasserstein1EDist d α.1 β.1 + wasserstein1EDist d β.1 γ.1 := by
  rw [wasserstein1EDist_eq_iSup_lipschitz hd α γ]
  refine iSup₂_le fun f hf ↦ ?_
  have h1 := ofReal_integral_sub_integral_le_wasserstein1EDist hd α β hf
  have h2 := ofReal_integral_sub_integral_le_wasserstein1EDist hd β γ hf
  have hadd : α.1.integral f - γ.1.integral f =
      (α.1.integral f - β.1.integral f) + (β.1.integral f - γ.1.integral f) := by ring
  rw [hadd]
  exact (ENNReal.ofReal_add_le).trans (add_le_add h1 h2)

/-- Triangle inequality for `wasserstein1Dist` on `WassersteinSpace1 Z ℭ`. -/
theorem wasserstein1Dist_triangle {Z : Type u} [TopologicalSpace Z]
    {ℭ : CompatibleMetric.FiniteDistClass Z} {d : CompatibleMetric Z} (hd : d ∈ ℭ)
    (α β γ : WassersteinSpace1 Z ℭ) :
    wasserstein1Dist hd α γ ≤ wasserstein1Dist hd α β + wasserstein1Dist hd β γ := by
  have h := wasserstein1EDist_triangle hd α β γ
  rw [← ofReal_wasserstein1Dist hd α γ, ← ofReal_wasserstein1Dist hd α β,
    ← ofReal_wasserstein1Dist hd β γ,
    ← ENNReal.ofReal_add (wasserstein1Dist_nonneg hd α β) (wasserstein1Dist_nonneg hd β γ)] at h
  exact (ENNReal.ofReal_le_ofReal_iff
    (add_nonneg (wasserstein1Dist_nonneg hd α β) (wasserstein1Dist_nonneg hd β γ))).mp h

/-- Separation of measures by `wasserstein1Dist` on arbitrary metrizable spaces: if
`wasserstein1Dist hd α β = 0`, then `α = β`. -/
theorem eq_of_wasserstein1Dist_eq_zero {Z : Type u} [TopologicalSpace Z]
    {ℭ : CompatibleMetric.FiniteDistClass Z} {d : CompatibleMetric Z} (hd : d ∈ ℭ)
    {α β : WassersteinSpace1 Z ℭ} (h : wasserstein1Dist hd α β = 0) :
    α = β := by
  have hed0 : wasserstein1EDist d α.1 β.1 = 0 := by
    rw [← ofReal_wasserstein1Dist hd α β, h, ENNReal.ofReal_zero]
  let mZ : MetricSpace Z := d.toMetricSpace
  let _ : MeasurableSpace Z := borel Z
  have _ : BorelSpace Z := ⟨rfl⟩
  have hlip_eq : ∀ f : Z → ℝ, LipschitzWith 1 f → α.1.integral f = β.1.integral f := by
    intro f hf
    have hpos : ENNReal.ofReal (α.1.integral f - β.1.integral f) ≤ 0 := by
      rw [← hed0]
      exact ofReal_integral_sub_integral_le_wasserstein1EDist hd α β hf
    have hneg : ENNReal.ofReal (β.1.integral f - α.1.integral f) ≤ 0 := by
      rw [← hed0, wasserstein1EDist_comm]
      exact ofReal_integral_sub_integral_le_wasserstein1EDist hd β α hf
    have h1 : α.1.integral f - β.1.integral f ≤ 0 :=
      ENNReal.ofReal_eq_zero.mp (le_antisymm hpos zero_le)
    have h2 : β.1.integral f - α.1.integral f ≤ 0 :=
      ENNReal.ofReal_eq_zero.mp (le_antisymm hneg zero_le)
    linarith
  have hclosed : ∀ F : Set Z, IsClosed F → α.1.toMeasure F = β.1.toMeasure F := by
    intro F hF
    have hlim_α : Tendsto (fun n : ℕ ↦
        ∫ x, (thickenedIndicator (δ := (1 : ℝ) / (n + 1)) (by positivity) F x : ℝ) ∂α.1.toMeasure)
        atTop (𝓝 (α.1.toMeasure.real F)) :=
      tendsto_integral_thickenedIndicator_of_isClosed α.1.toMeasure hF
        (δs := fun n ↦ (1 : ℝ) / (n + 1)) (fun _ ↦ by positivity)
        tendsto_one_div_add_atTop_nhds_zero_nat
    have hlim_β : Tendsto (fun n : ℕ ↦
        ∫ x, (thickenedIndicator (δ := (1 : ℝ) / (n + 1)) (by positivity) F x : ℝ) ∂β.1.toMeasure)
        atTop (𝓝 (β.1.toMeasure.real F)) :=
      tendsto_integral_thickenedIndicator_of_isClosed β.1.toMeasure hF
        (δs := fun n ↦ (1 : ℝ) / (n + 1)) (fun _ ↦ by positivity)
        tendsto_one_div_add_atTop_nhds_zero_nat
    have hseq : ∀ n : ℕ,
        ∫ x, (thickenedIndicator (δ := (1 : ℝ) / (n + 1)) (by positivity) F x : ℝ) ∂α.1.toMeasure =
        ∫ x, (thickenedIndicator (δ := (1 : ℝ) / (n + 1)) (by positivity) F x : ℝ)
          ∂β.1.toMeasure := by
      intro n
      have hlip_raw := lipschitzWith_thickenedIndicator (δ := (1 : ℝ) / (n + 1)) (by positivity) F
      let g : Z → ℝ := fun x ↦ (1 / ((n : ℝ) + 1)) *
        (thickenedIndicator (δ := (1 : ℝ) / (n + 1)) (by positivity) F x : ℝ)
      have hg_lip : LipschitzWith 1 g := by
        refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
        have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
        have hd_raw := hlip_raw.dist_le_mul x y
        have hd_coe : (↑((1 / ((n : ℝ) + 1)).toNNReal⁻¹) : ℝ) = (n : ℝ) + 1 := by
          rw [NNReal.coe_inv, Real.coe_toNNReal _ (by positivity), one_div, inv_inv]
        rw [hd_coe] at hd_raw
        rw [Real.dist_eq, show g x - g y = (1 / ((n : ℝ) + 1)) *
          ((thickenedIndicator (δ := (1 : ℝ) / (n + 1)) (by positivity) F x : ℝ) -
           (thickenedIndicator (δ := (1 : ℝ) / (n + 1)) (by positivity) F y : ℝ)) by ring,
          abs_mul, abs_of_nonneg (by positivity), ← NNReal.dist_eq]
        calc
          1 / ((n : ℝ) + 1) * dist
              (thickenedIndicator (δ := (1 : ℝ) / (n + 1)) (by positivity) F x)
              (thickenedIndicator (δ := (1 : ℝ) / (n + 1)) (by positivity) F y)
              ≤ 1 / ((n : ℝ) + 1) * (((n : ℝ) + 1) * dist x y) :=
                mul_le_mul_of_nonneg_left hd_raw (by positivity)
          _ = ↑(1 : ℝ≥0) * dist x y := by
                rw [one_div, inv_mul_cancel_left₀ hpos.ne', NNReal.coe_one, one_mul]
      have hgeq := hlip_eq g hg_lip
      rw [RadonProbMeasure.integral_def, RadonProbMeasure.integral_def] at hgeq
      simp only [g] at hgeq
      rw [MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul] at hgeq
      have hc0 : (1 / ((n : ℝ) + 1)) ≠ 0 := by positivity
      exact mul_left_cancel₀ hc0 hgeq
    have hreal : α.1.toMeasure.real F = β.1.toMeasure.real F :=
      tendsto_nhds_unique hlim_α (by simp_rw [hseq]; exact hlim_β)
    rw [measureReal_def, measureReal_def] at hreal
    exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top α.1.toMeasure F)
      (measure_ne_top β.1.toMeasure F)).mp hreal
  have hm : α.1.toMeasure = β.1.toMeasure := by
    refine ext_of_generate_finite {s : Set Z | IsClosed s} borel_eq_generateFrom_isClosed
      isPiSystem_isClosed (fun s hs ↦ hclosed s hs) (hclosed Set.univ isClosed_univ)
  exact WassersteinSpace1.ext (RadonProbMeasure.ext hm)

/-- The `MetricSpace (WassersteinSpace1 Z ℭ)` induced by any `d ∈ ℭ`. -/
@[instance_reducible]
noncomputable def wasserstein1MetricSpace {Z : Type u} [TopologicalSpace Z]
    {ℭ : CompatibleMetric.FiniteDistClass Z} {d : CompatibleMetric Z} (hd : d ∈ ℭ) :
    MetricSpace (WassersteinSpace1 Z ℭ) where
  dist := wasserstein1Dist hd
  dist_self := wasserstein1Dist_self hd
  dist_comm := wasserstein1Dist_comm hd
  dist_triangle := wasserstein1Dist_triangle hd
  eq_of_dist_eq_zero := eq_of_wasserstein1Dist_eq_zero hd

/-- The Dirac map `wasserstein1Emb Z ℭ` is an isometric embedding from `(Z, d)` into
`(WassersteinSpace1 Z ℭ, wasserstein1Dist hd)`. -/
@[simp]
theorem wasserstein1Dist_emb_eq {Z : Type u} [TopologicalSpace Z]
    {ℭ : CompatibleMetric.FiniteDistClass Z} {d : CompatibleMetric Z} (hd : d ∈ ℭ)
    (x y : Z) :
    wasserstein1Dist hd (wasserstein1Emb Z ℭ x) (wasserstein1Emb Z ℭ y) = d x y := by
  have _ : T2Space Z := t2Space_of_finiteDistClass ℭ
  simp only [wasserstein1Dist, wasserstein1Emb, wasserstein1EDist_dirac_dirac,
    ENNReal.toReal_ofReal (d.dist_nonneg x y)]

/-- Changing `d, e ∈ ℭ` perturbs `wasserstein1Dist` by at most `(edist d e).toReal`. -/
theorem wasserstein1Dist_finiteDistClass {Z : Type u} [TopologicalSpace Z]
    {ℭ : CompatibleMetric.FiniteDistClass Z} {d e : CompatibleMetric Z}
    (hd : d ∈ ℭ) (he : e ∈ ℭ) (α β : WassersteinSpace1 Z ℭ) :
    |wasserstein1Dist hd α β - wasserstein1Dist he α β| ≤ (edist d e).toReal := by
  have hde : edist d e < ⊤ := CompatibleMetric.FiniteDistClass.edist_lt_top hd he
  have hbound : ∀ x y : Z, |d x y - e x y| ≤ (edist d e).toReal := by
    intro x y
    have hle : ENNReal.ofReal |d x y - e x y| ≤ edist d e := by
      rw [CompatibleMetric.edist_eq_supEDist, CompatibleMetric.supEDist_def]
      exact le_iSup (fun p : Z × Z ↦ ENNReal.ofReal |d p.1 p.2 - e p.1 p.2|) (x, y)
    rw [← ENNReal.ofReal_toReal hde.ne] at hle
    exact (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).mp hle
  have hone (a b : CompatibleMetric Z) (ha : a ∈ ℭ) (hb : b ∈ ℭ)
      (hab : ∀ x y : Z, a x y ≤ b x y + (edist d e).toReal) :
      wasserstein1Dist ha α β ≤ wasserstein1Dist hb α β + (edist d e).toReal := by
    have hE : wasserstein1EDist a α.1 β.1 ≤
        wasserstein1EDist b α.1 β.1 + ENNReal.ofReal (edist d e).toReal := by
      rw [← tsub_le_iff_right]
      refine le_iInf₂ fun π hπ ↦ tsub_le_iff_right.mpr ?_
      refine (wasserstein1EDist_le_of_isRadonCoupling hπ).trans ?_
      have hpt : ∀ q : Z × Z, ENNReal.ofReal (a q.1 q.2) ≤
          ENNReal.ofReal (b q.1 q.2) + ENNReal.ofReal (edist d e).toReal := by
        intro q
        rw [← ENNReal.ofReal_add (b.dist_nonneg q.1 q.2) ENNReal.toReal_nonneg]
        exact ENNReal.ofReal_le_ofReal (hab q.1 q.2)
      calc
        π.lintegral (fun q ↦ ENNReal.ofReal (a q.1 q.2))
            ≤ π.lintegral (fun q ↦
                ENNReal.ofReal (b q.1 q.2) + ENNReal.ofReal (edist d e).toReal) :=
              MeasureTheory.lintegral_mono hpt
        _ = π.lintegral (fun q ↦ ENNReal.ofReal (b q.1 q.2)) +
              ENNReal.ofReal (edist d e).toReal := by
              let _ : MeasurableSpace (Z × Z) := borel (Z × Z)
              rw [RadonProbMeasure.lintegral_def, RadonProbMeasure.lintegral_def,
                MeasureTheory.lintegral_add_right _ measurable_const,
                MeasureTheory.lintegral_const, π.measure_univ, mul_one]
    rw [← ofReal_wasserstein1Dist ha α β, ← ofReal_wasserstein1Dist hb α β,
      ← ENNReal.ofReal_add (wasserstein1Dist_nonneg hb α β) ENNReal.toReal_nonneg] at hE
    exact (ENNReal.ofReal_le_ofReal_iff
      (add_nonneg (wasserstein1Dist_nonneg hb α β) ENNReal.toReal_nonneg)).mp hE
  have h1 : wasserstein1Dist hd α β ≤ wasserstein1Dist he α β + (edist d e).toReal :=
    hone d e hd he fun x y ↦ by linarith [(le_abs_self (d x y - e x y)).trans (hbound x y)]
  have h2 : wasserstein1Dist he α β ≤ wasserstein1Dist hd α β + (edist d e).toReal :=
    hone e d he hd fun x y ↦ by linarith [(neg_le_abs (d x y - e x y)).trans (hbound x y)]
  exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩

end MetricStructure

/-! ### 4. Finite Convex Combinations and Isometric/Completion Invariance -/

section ConvexCombinationsAndCompletion

/-- $1$-Wasserstein distance between two finite convex combinations with the same weights `w` is
bounded by `∑ i ∈ s, w i * d (x i) (y i)`. -/
theorem wasserstein1Dist_convexComb_le {Z : Type u} [TopologicalSpace Z]
    {ℭ : CompatibleMetric.FiniteDistClass Z} {d : CompatibleMetric Z} (hd : d ∈ ℭ)
    {ι : Type*} (s : Finset ι) (w : ι → ℝ) (hw0 : ∀ i ∈ s, 0 ≤ w i)
    (hw1 : ∑ i ∈ s, w i = 1) (x y : ι → Z) :
    let _ : T1Space Z := (t2Space_of_finiteDistClass ℭ).t1Space
    wasserstein1Dist hd
      ⟨convexCombRadonProb s w hw0 hw1 x, memWasserstein1_convexCombRadonProb ℭ s w hw0 hw1 x⟩
      ⟨convexCombRadonProb s w hw0 hw1 y, memWasserstein1_convexCombRadonProb ℭ s w hw0 hw1 y⟩ ≤
      ∑ i ∈ s, w i * d (x i) (y i) := by
  have _ : T2Space Z := t2Space_of_finiteDistClass ℭ
  let α : WassersteinSpace1 Z ℭ :=
    ⟨convexCombRadonProb s w hw0 hw1 x, memWasserstein1_convexCombRadonProb ℭ s w hw0 hw1 x⟩
  let β : WassersteinSpace1 Z ℭ :=
    ⟨convexCombRadonProb s w hw0 hw1 y, memWasserstein1_convexCombRadonProb ℭ s w hw0 hw1 y⟩
  change wasserstein1Dist hd α β ≤ ∑ i ∈ s, w i * d (x i) (y i)
  let _ : MetricSpace Z := d.toMetricSpace
  rw [wasserstein1Dist_eq_sSup_lipschitz hd α β]
  refine csSup_le ?_ ?_
  · refine ⟨0, fun _ ↦ 0, (LipschitzWith.const 0).weaken (by simp), ?_⟩
    rw [RadonProbMeasure.integral_def, RadonProbMeasure.integral_def]
    simp
  · rintro r ⟨f, hf, rfl⟩
    rw [convexCombRadonProb_integral, convexCombRadonProb_integral, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun i hi ↦ ?_
    rw [← mul_sub]
    have hlip := hf.dist_le_mul (x i) (y i)
    rw [NNReal.coe_one, one_mul, Real.dist_eq, d.toMetricSpace_dist] at hlip
    exact mul_le_mul_of_nonneg_left ((le_abs_self _).trans hlip) (hw0 i hi)

/-- `Fin n` specialization of `wasserstein1Dist_convexComb_le`. -/
theorem wasserstein1Dist_convexCombFin_le {Z : Type u} [TopologicalSpace Z]
    {ℭ : CompatibleMetric.FiniteDistClass Z} {d : CompatibleMetric Z} (hd : d ∈ ℭ)
    {n : ℕ} (w : Fin n → ℝ) (hw0 : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1) (x y : Fin n → Z) :
    let _ : T1Space Z := (t2Space_of_finiteDistClass ℭ).t1Space
    wasserstein1Dist hd
      ⟨convexCombFinRadonProb w hw0 hw1 x, memWasserstein1_convexCombFinRadonProb ℭ w hw0 hw1 x⟩
      ⟨convexCombFinRadonProb w hw0 hw1 y, memWasserstein1_convexCombFinRadonProb ℭ w hw0 hw1 y⟩ ≤
      ∑ i, w i * d (x i) (y i) :=
  wasserstein1Dist_convexComb_le hd Finset.univ w (fun i _ ↦ hw0 i) hw1 x y

/-- $1$-Wasserstein distance between a finite convex combination of Dirac masses and a Dirac
measure `δ_b` equals `∑ i ∈ s, w i * d (x i) b`. -/
theorem wasserstein1Dist_convexComb_dirac {Z : Type u} [TopologicalSpace Z]
    {ℭ : CompatibleMetric.FiniteDistClass Z} {d : CompatibleMetric Z} (hd : d ∈ ℭ)
    {ι : Type*} (s : Finset ι) (w : ι → ℝ) (hw0 : ∀ i ∈ s, 0 ≤ w i)
    (hw1 : ∑ i ∈ s, w i = 1) (x : ι → Z) (b : Z) :
    let _ : T1Space Z := (t2Space_of_finiteDistClass ℭ).t1Space
    wasserstein1Dist hd
      ⟨convexCombRadonProb s w hw0 hw1 x, memWasserstein1_convexCombRadonProb ℭ s w hw0 hw1 x⟩
      (wasserstein1Emb Z ℭ b) =
      ∑ i ∈ s, w i * d (x i) b := by
  have _ : T2Space Z := t2Space_of_finiteDistClass ℭ
  dsimp [wasserstein1Dist, wasserstein1Emb]
  rw [wasserstein1EDist_dirac_right, convexCombRadonProb_lintegral]
  have hsum : (∑ i ∈ s, ENNReal.ofReal (w i) * ENNReal.ofReal (d (x i) b)) =
      ENNReal.ofReal (∑ i ∈ s, w i * d (x i) b) := by
    rw [ENNReal.ofReal_sum_of_nonneg (fun i hi ↦ mul_nonneg (hw0 i hi) (d.dist_nonneg (x i) b))]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [ENNReal.ofReal_mul (hw0 i hi)]
  rw [hsum, ENNReal.toReal_ofReal (Finset.sum_nonneg fun i hi ↦
    mul_nonneg (hw0 i hi) (d.dist_nonneg (x i) b))]

/-- `Fin n` specialization of `wasserstein1Dist_convexComb_dirac`. -/
theorem wasserstein1Dist_convexCombFin_dirac {Z : Type u} [TopologicalSpace Z]
    {ℭ : CompatibleMetric.FiniteDistClass Z} {d : CompatibleMetric Z} (hd : d ∈ ℭ)
    {n : ℕ} (w : Fin n → ℝ) (hw0 : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1) (x : Fin n → Z) (b : Z) :
    let _ : T1Space Z := (t2Space_of_finiteDistClass ℭ).t1Space
    wasserstein1Dist hd
      ⟨convexCombFinRadonProb w hw0 hw1 x, memWasserstein1_convexCombFinRadonProb ℭ w hw0 hw1 x⟩
      (wasserstein1Emb Z ℭ b) =
      ∑ i, w i * d (x i) b :=
  wasserstein1Dist_convexComb_dirac hd Finset.univ w (fun i _ ↦ hw0 i) hw1 x b

/-- Isometric-embedding invariance of `wasserstein1EDist` under `extRadonProb`: for any
topological embedding `f : Z → Ω` that is isometric from `(Z, d)` to `(Ω, d')`,
`wasserstein1EDist d' (extRadonProb hf α) (extRadonProb hf β) = wasserstein1EDist d α β`. -/
theorem wasserstein1EDist_extRadonProb_eq {Z : Type u} {Ω : Type v}
    [TopologicalSpace Z] [TopologicalSpace Ω] [T2Space Ω]
    {ℭ : CompatibleMetric.FiniteDistClass Z} {d : CompatibleMetric Z} (hd : d ∈ ℭ)
    {ℭ' : CompatibleMetric.FiniteDistClass Ω} {d' : CompatibleMetric Ω} (hd' : d' ∈ ℭ')
    {f : Z → Ω} (hf : Topology.IsEmbedding f) (hf_iso : ∀ x y : Z, d' (f x) (f y) = d x y)
    (α β : WassersteinSpace1 Z ℭ) :
    wasserstein1EDist d' (extRadonProb hf α.1) (extRadonProb hf β.1) =
      wasserstein1EDist d α.1 β.1 := by
  have _ : T2Space Z := t2Space_of_finiteDistClass ℭ
  have hmem (μ : WassersteinSpace1 Z ℭ) : MemWasserstein1 ℭ' (extRadonProb hf μ.1) := by
    obtain ⟨p⟩ := nonempty_of_radonProbMeasure μ.1
    refine (memWasserstein1_iff_of_mem hd' (f p) (extRadonProb hf μ.1)).mpr ?_
    rw [wasserstein1EDist_dirac_right, extRadonProb_lintegral]
    · have hmu : μ.1.lintegral (fun x ↦ ENNReal.ofReal (d' (f x) (f p))) =
          μ.1.lintegral (fun x ↦ ENNReal.ofReal (d x p)) := by
        simp_rw [hf_iso]
      rw [hmu, ← wasserstein1EDist_dirac_right]
      exact μ.2 d hd p
    · let _ : MetricSpace Ω := d'.toMetricSpace
      let _ : MeasurableSpace Ω := borel Ω
      have _ : BorelSpace Ω := ⟨rfl⟩
      exact (ENNReal.continuous_ofReal.comp (continuous_dist.comp
        (continuous_id.prodMk continuous_const))).measurable
  let α' : WassersteinSpace1 Ω ℭ' := ⟨extRadonProb hf α.1, hmem α⟩
  let β' : WassersteinSpace1 Ω ℭ' := ⟨extRadonProb hf β.1, hmem β⟩
  change wasserstein1EDist d' α'.1 β'.1 = wasserstein1EDist d α.1 β.1
  rw [wasserstein1EDist_eq_iSup_lipschitz hd' α' β', wasserstein1EDist_eq_iSup_lipschitz hd α β]
  let mZ : MetricSpace Z := d.toMetricSpace
  let mΩ : MetricSpace Ω := d'.toMetricSpace
  refine le_antisymm (iSup₂_le fun g hg ↦ ?_) (iSup₂_le fun h hh ↦ ?_)
  · have hgf : @LipschitzWith Z ℝ d.toMetricSpace.toPseudoEMetricSpace _ 1 (g ∘ f) := by
      refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
      have hlip := hg.dist_le_mul (f x) (f y)
      rwa [d.toMetricSpace_dist, ← hf_iso x y, ← d'.toMetricSpace_dist]
    refine le_iSup₂_of_le (g ∘ f) hgf (le_of_eq ?_)
    rw [extRadonProb_integral_of_continuous hf α.1 hg.continuous,
      extRadonProb_integral_of_continuous hf β.1 hg.continuous]
    rfl
  · classical
    have hOn : @LipschitzOnWith Ω ℝ d'.toMetricSpace.toPseudoEMetricSpace _ 1
        (fun w : Ω ↦ if hw : w ∈ Set.range f then h (Classical.choose hw) else 0)
        (Set.range f) := by
      rintro u ⟨x, rfl⟩ v ⟨y, rfl⟩
      have hx : Classical.choose (⟨x, rfl⟩ : f x ∈ Set.range f) = x :=
        hf.injective (Classical.choose_spec (⟨x, rfl⟩ : f x ∈ Set.range f))
      have hy : Classical.choose (⟨y, rfl⟩ : f y ∈ Set.range f) = y :=
        hf.injective (Classical.choose_spec (⟨y, rfl⟩ : f y ∈ Set.range f))
      simp only [dite_eq_ite, Set.mem_range_self, ↓reduceIte, hx, hy]
      have hlip := hh.edist_le_mul x y
      simpa only [edist_dist, d'.toMetricSpace_dist, d.toMetricSpace_dist, hf_iso] using hlip
    obtain ⟨g, hg, hgf⟩ := LipschitzOnWith.extend_real hOn
    have hg_eq : ∀ x : Z, g (f x) = h x := fun x ↦ by
      have hmemx : f x ∈ Set.range f := ⟨x, rfl⟩
      have hx : Classical.choose hmemx = x := hf.injective (Classical.choose_spec hmemx)
      have heq := (hgf hmemx).symm
      simpa only [dite_eq_ite, hmemx, ↓reduceIte, hx] using heq
    refine le_iSup₂_of_le g hg (le_of_eq ?_)
    rw [extRadonProb_integral_of_continuous hf α.1 hg.continuous,
      extRadonProb_integral_of_continuous hf β.1 hg.continuous]
    simp_rw [hg_eq]

/-- Real-valued isometric-embedding invariance of `wasserstein1Dist` under `extRadonProb`. -/
theorem wasserstein1Dist_extRadonProb_eq {Z : Type u} {Ω : Type v}
    [TopologicalSpace Z] [TopologicalSpace Ω] [T2Space Ω]
    {ℭ : CompatibleMetric.FiniteDistClass Z} {d : CompatibleMetric Z} (hd : d ∈ ℭ)
    {ℭ' : CompatibleMetric.FiniteDistClass Ω} {d' : CompatibleMetric Ω} (hd' : d' ∈ ℭ')
    {f : Z → Ω} (hf : Topology.IsEmbedding f) (hf_iso : ∀ x y : Z, d' (f x) (f y) = d x y)
    (α β : WassersteinSpace1 Z ℭ) :
    (wasserstein1EDist d' (extRadonProb hf α.1) (extRadonProb hf β.1)).toReal =
      wasserstein1Dist hd α β := by
  rw [wasserstein1EDist_extRadonProb_eq hd hd' hf hf_iso α β, wasserstein1Dist]

/-- Metric completion `(Z̃, d^◇)` of a topological space `Z` equipped with a compatible metric
`d : CompatibleMetric Z`. -/
def MetricCompletion {Z : Type u} [TopologicalSpace Z] (d : CompatibleMetric Z) : Type u :=
  @UniformSpace.Completion Z d.toMetricSpace.toUniformSpace

namespace MetricCompletion

variable {Z : Type u} [TopologicalSpace Z] (d : CompatibleMetric Z)

/-- The canonical `MetricSpace` instance on `MetricCompletion d`, sharing the uniform space
structure of `UniformSpace.Completion`. -/
@[instance_reducible]
noncomputable instance instMetricSpace : MetricSpace (MetricCompletion d) :=
  let _ : MetricSpace Z := d.toMetricSpace
  let m := @UniformSpace.Completion.instMetricSpace Z d.toMetricSpace.toPseudoMetricSpace
  { m with
    toUniformSpace := @UniformSpace.Completion.uniformSpace Z d.toMetricSpace.toUniformSpace
    uniformity_dist :=
      @UniformSpace.Completion.uniformity_dist Z d.toMetricSpace.toPseudoMetricSpace }

/-- The canonical `CompleteSpace` instance on `MetricCompletion d`. -/
instance instCompleteSpace : CompleteSpace (MetricCompletion d) :=
  @UniformSpace.Completion.completeSpace Z d.toMetricSpace.toUniformSpace

/-- The canonical isometric embedding `Z → MetricCompletion d`. -/
noncomputable def coe (x : Z) : MetricCompletion d :=
  @UniformSpace.Completion.coe' Z d.toMetricSpace.toUniformSpace x

/-- `MetricCompletion.coe d` preserves distances. -/
@[simp]
lemma dist_coe (x y : Z) : dist (coe d x) (coe d y) = d x y := by
  let _ : MetricSpace Z := d.toMetricSpace
  exact @UniformSpace.Completion.dist_eq Z d.toMetricSpace.toPseudoMetricSpace x y

/-- `MetricCompletion.coe d` is an isometry from `(Z, d.toMetricSpace)` to `MetricCompletion d`. -/
theorem isometry_coe :
    @Isometry Z (MetricCompletion d) d.toMetricSpace.toPseudoEMetricSpace _ (coe d) := by
  let _ : MetricSpace Z := d.toMetricSpace
  exact Isometry.of_dist_eq (dist_coe d)

/-- `MetricCompletion.coe d` is a topological embedding. -/
theorem isEmbedding_coe : Topology.IsEmbedding (coe d) := by
  let _ : MetricSpace Z := d.toMetricSpace
  exact (isometry_coe d).isEmbedding

/-- The range of `MetricCompletion.coe d` is dense in `MetricCompletion d`. -/
theorem denseRange_coe : DenseRange (coe d) :=
  @UniformSpace.Completion.denseRange_coe Z d.toMetricSpace.toUniformSpace

/-- The compatible metric `d^◇` on `MetricCompletion d`. -/
noncomputable def compatibleMetric : CompatibleMetric (MetricCompletion d) :=
  CompatibleMetric.ofSelf (MetricCompletion d)

/-- The finite-distance class of `d^◇` on `MetricCompletion d`. -/
noncomputable def finiteDistClass : CompatibleMetric.FiniteDistClass (MetricCompletion d) :=
  CompatibleMetric.FiniteDistClass.mk (compatibleMetric d)

end MetricCompletion

/-- Extending Radon probability measures from `Z` to its metric completion `MetricCompletion d`
preserves $1$-Wasserstein distances. -/
theorem wasserstein1Dist_completion_eq {Z : Type u} [TopologicalSpace Z]
    {ℭ : CompatibleMetric.FiniteDistClass Z} {d : CompatibleMetric Z} (hd : d ∈ ℭ)
    (α β : WassersteinSpace1 Z ℭ) :
    (wasserstein1EDist (MetricCompletion.compatibleMetric d)
      (extRadonProb (MetricCompletion.isEmbedding_coe d) α.1)
      (extRadonProb (MetricCompletion.isEmbedding_coe d) β.1)).toReal =
      wasserstein1Dist hd α β :=
  wasserstein1Dist_extRadonProb_eq hd
    (CompatibleMetric.FiniteDistClass.self_mem_mk (MetricCompletion.compatibleMetric d))
    (MetricCompletion.isEmbedding_coe d) (MetricCompletion.dist_coe d) α β

end ConvexCombinationsAndCompletion

end Papers.arxiv_2407_03030
