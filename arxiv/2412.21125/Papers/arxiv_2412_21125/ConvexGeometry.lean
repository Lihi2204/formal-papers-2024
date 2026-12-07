module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eugenio Clerico, "Optimal e-value testing
   for properly constrained hypotheses", arXiv:2412.21125, https://arxiv.org/abs/2412.21125.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Set.Card
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
public import Papers.arxiv_2412_21125.Defs

import PaperLib.Optimization.Conic.Duality
import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.Algebra.Module.FiniteDimension
import TauCeti.Analysis.Convex.Intrinsic

/-!
# Linear Algebraic and Convex-Analytic Technical Results

This module formalizes Appendix B of Eugenio Clerico, *Optimal e-value testing for properly
constrained hypotheses* (`arXiv:2412.21125`), under standard Lean axioms:

- Finite-witness characterization of linear independence (`lemma_ludovic`,
  `linearIndependent_iff_exists_finite_subset`) and boundedness of polyhedral slab intersections
  (`lemma_boundedL`).
- Carathéodory's theorem in subset and finite-support measure forms (`lemma_car`) and existence
  of finite-support measures charging a given point with prescribed relative-interior mean
  (`cor_Yfinsupp`).
- Equality of `dim(aff Φ(X))` and `dim(spanPhi Φ)` when `0 ∈ conv Φ(X)`
  (`finiteDimensional_spanPhi`, `lemma_dimaff`).
- Zero-mean convex-hull membership (`lemma_convP_zero_mem`), supporting hyperplane separation at
  `0 ∈ relBoundary C` (`exists_supportingHyperplaneZero_disjoint_relint`), Borel a.e. and
  continuous support boundary concentration (`lemma_convP_ae`, `lemma_convP`), and a 1D Borel
  counterexample (`lemma_convP_borel_counterexample`).
- Euclidean simplex relative interior (`stdSimplexEuc`, `lemma_relintsupp`), finite-domain
  probability-simplex correspondence (`probToSimplex`, `probToSimplex_mem_intrinsicInterior_iff`),
  and subspace generation from simplex intersection (`lemma_span`).

## Main declarations

- `Papers.«arxiv-2412.21125».lemma_ludovic`,
  `Papers.«arxiv-2412.21125».linearIndependent_iff_exists_finite_subset`,
  `Papers.«arxiv-2412.21125».lemma_boundedL`
- `Papers.«arxiv-2412.21125».lemma_car`, `Papers.«arxiv-2412.21125».cor_Yfinsupp`
- `Papers.«arxiv-2412.21125».finiteDimensional_spanPhi`, `Papers.«arxiv-2412.21125».lemma_dimaff`
- `Papers.«arxiv-2412.21125».lemma_convP_zero_mem`,
  `Papers.«arxiv-2412.21125».exists_supportingHyperplaneZero_disjoint_relint`,
  `Papers.«arxiv-2412.21125».lemma_convP_ae`, `Papers.«arxiv-2412.21125».lemma_convP`,
  `Papers.«arxiv-2412.21125».lemma_convP_borel_counterexample`
- `Papers.«arxiv-2412.21125».stdSimplexEuc`, `Papers.«arxiv-2412.21125».lemma_relintsupp`,
  `Papers.«arxiv-2412.21125».probToSimplex`, `Papers.«arxiv-2412.21125».lemma_span`

## Source correspondence

- Subsection B.1 (`app:linalg`, `main.tex:770–787`): `lemma_ludovic` (`lemma:ludovic`),
  `lemma_boundedL` (`lemma:boundedL`).
- Subsection B.2 (`app:convex`, `main.tex:790–849`): `lemma_car` (`lemma:car`), `cor_Yfinsupp`
  (`cor:Yfinsupp`), `lemma_dimaff` (`lemma:dimaff`), `lemma_convP_zero_mem` / `lemma_convP_ae` /
  `lemma_convP` (`lemma:convP`), `lemma_relintsupp` (`lemma:relintsupp`), `lemma_span`
  (`lemma:span`).

## Formalization Notes

- In `lemma:convP` (`main.tex:825–832`, `arXiv:2412.21125v3`), the first claim holds for all Borel
  `Φ` (`lemma_convP_zero_mem`). In the second claim, discontinuous Borel `Φ` need not have closed
  hyperplane preimages, so `P`-null points in `supp P` can map into `relint(conv Φ(X))`
  (`lemma_convP_borel_counterexample`, `README.md#formalization-notes`). Both the Borel a.e. repair
  (`lemma_convP_ae`)
  and the continuous topological-support repair (`lemma_convP`) are proved here.
-/

public section

namespace Papers.arxiv_2412_21125

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

/-! ### Subsection B.1: Linear algebraic results -/

private lemma exists_fin_comb_of_mem_span_range {M : Type*} [AddCommGroup M] [Module ℝ M]
    {r : ℕ} {v : Fin r → M} {w : M} (hw : w ∈ Submodule.span ℝ (Set.range v)) :
    ∃ α : Fin r → ℝ, ∑ i : Fin r, α i • v i = w := by
  classical
  refine Submodule.span_induction (p := fun y _ ↦ ∃ α : Fin r → ℝ, ∑ i : Fin r, α i • v i = y)
    (fun y hy ↦ by obtain ⟨i, rfl⟩ := hy; exact ⟨Pi.single i 1, by simp [Pi.single_apply]⟩)
    ⟨0, by simp⟩
    (fun _ _ _ _ ⟨α, hα⟩ ⟨β, hβ⟩ ↦ ⟨α + β, by simp [add_smul, Finset.sum_add_distrib, hα, hβ]⟩)
    (fun c _ _ ⟨α, hα⟩ ↦ ⟨c • α, by simp [mul_smul, ← Finset.smul_sum, hα]⟩) hw

private lemma linearIndependent_of_restrict {α : Type*} {m : ℕ} {f : Fin m → α → ℝ}
    {S : Set α} (h : LinearIndependent ℝ (fun i (x : S) ↦ f i x.1)) :
    LinearIndependent ℝ f :=
  LinearIndependent.of_comp (LinearMap.funLeft ℝ ℝ (Subtype.val : S → α)) h

/-- A family of `m ≥ 1` real-valued functions on `X ⊆ ℝⁿ` is linearly independent over `ℝ` if and
only if its restriction to some finite subset `S ⊆ X` of cardinality `m` is linearly independent. -/
theorem lemma_ludovic {n m : ℕ} {X : Set (EuclideanSpace ℝ (Fin n))} (hm : 1 ≤ m)
    (f : Fin m → X → ℝ) :
    LinearIndependent ℝ f ↔
      ∃ S : Set X, S.Finite ∧ S.ncard = m ∧ LinearIndependent ℝ (fun i (x : S) ↦ f i x.1) := by
  revert f; refine Nat.le_induction ?_ ?_ m hm
  · intro f
    refine ⟨fun hf ↦ ?_, fun ⟨_, _, _, hS⟩ ↦ linearIndependent_of_restrict hS⟩
    obtain ⟨x, hx⟩ := Function.ne_iff.mp (hf.ne_zero 0)
    refine ⟨{x}, finite_singleton x, ncard_singleton x, Fintype.linearIndependent_iff.mpr ?_⟩
    intro g hg i; fin_cases i
    have heval := congr_fun hg ⟨x, mem_singleton x⟩
    simp only [Fin.sum_univ_one, Fin.isValue, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
      mul_eq_zero] at heval
    exact heval.resolve_right hx
  · intro k hk ih f
    refine ⟨fun hf ↦ ?_, fun ⟨_, _, _, hS⟩ ↦ linearIndependent_of_restrict hS⟩
    obtain ⟨S', hS'fin, hS'card, hli'⟩ :=
      (ih (f ∘ Fin.castSucc)).mp (hf.comp _ (Fin.castSucc_injective k))
    let _ : Fintype S' := hS'fin.fintype
    have _ : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
    let g' : Fin k → (S' → ℝ) := fun i y ↦ f (Fin.castSucc i) y.1
    have hg'span : Submodule.span ℝ (range g') = ⊤ :=
      LinearIndependent.span_eq_top_of_card_eq_finrank hli'
        (by rw [Fintype.card_fin, Module.finrank_pi, Set.fintypeCard_eq_ncard, hS'card])
    obtain ⟨lam, hlam⟩ := exists_fin_comb_of_mem_span_range
      (v := g') (w := fun y : S' ↦ f (Fin.last k) y.1) (by rw [hg'span]; trivial)
    have hne_all : ¬ ∀ x : X, f (Fin.last k) x = ∑ i : Fin k, lam i * f (Fin.castSucc i) x := by
      intro hall
      let c : Fin (k + 1) → ℝ := Fin.lastCases (motive := fun _ ↦ ℝ) (1 : ℝ) (-lam)
      have hrel : ∑ j : Fin (k + 1), c j • f j = 0 := by
        ext x; rw [Finset.sum_apply, Fin.sum_univ_castSucc]
        simp only [c, Fin.lastCases_castSucc, Pi.neg_apply, Fin.lastCases_last,
          Pi.zero_apply, Pi.smul_apply, smul_eq_mul, neg_mul, Finset.sum_neg_distrib]
        linarith [hall x]
      have hlast := Fintype.linearIndependent_iff.mp hf c hrel (Fin.last k)
      simp [c] at hlast
    push Not at hne_all; obtain ⟨xm, hxm_ne⟩ := hne_all
    have hxm_notMem : xm ∉ S' := fun hxmS' ↦ hxm_ne <| by
      simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, g'] using
        (congr_fun hlam ⟨xm, hxmS'⟩).symm
    refine ⟨insert xm S', hS'fin.insert xm,
      by rw [ncard_insert_of_notMem hxm_notMem hS'fin, hS'card],
      Fintype.linearIndependent_iff.mpr fun α hα ↦ ?_⟩
    have hα_S' : ∑ i : Fin k, (α (Fin.castSucc i) + α (Fin.last k) * lam i) • g' i = 0 := by
      ext y
      have hy := congr_fun hα ⟨y.1, mem_insert_of_mem xm y.2⟩
      have hly := congr_fun hlam y
      rw [Finset.sum_apply, Fin.sum_univ_castSucc] at hy; rw [Finset.sum_apply] at hly ⊢
      simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply, g'] at hy hly ⊢
      simp only [add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum]
      rw [hly]; linarith
    have hα_rel := Fintype.linearIndependent_iff.mp hli' _ hα_S'
    have hα_xm := congr_fun hα ⟨xm, mem_insert xm S'⟩
    rw [Finset.sum_apply, Fin.sum_univ_castSucc] at hα_xm
    simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hα_xm
    have hsum_xm : ∑ i : Fin k, α (Fin.castSucc i) * f (Fin.castSucc i) xm =
        (-α (Fin.last k)) * ∑ i : Fin k, lam i * f (Fin.castSucc i) xm := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [eq_neg_of_add_eq_zero_left (hα_rel i)]; ring
    have hα_last : α (Fin.last k) = 0 :=
      (mul_eq_zero.mp (show α (Fin.last k) *
        (f (Fin.last k) xm - ∑ i : Fin k, lam i * f (Fin.castSucc i) xm) = 0 by linarith))
        |>.resolve_right (sub_ne_zero.mpr hxm_ne)
    exact Fin.lastCases hα_last fun i ↦ by simpa [hα_last] using hα_rel i

/-- General `m : ℕ` version of `lemma_ludovic`: a finite family `f : Fin m → X → ℝ` is linearly
independent over `ℝ` if and only if its restriction to some finite subset `S ⊆ X` of cardinality
`m` is linearly independent. -/
theorem linearIndependent_iff_exists_finite_subset {n m : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin n))} (f : Fin m → X → ℝ) :
    LinearIndependent ℝ f ↔
      ∃ S : Set X, S.Finite ∧ S.ncard = m ∧ LinearIndependent ℝ (fun i (x : S) ↦ f i x.1) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · exact ⟨fun _ ↦ ⟨∅, finite_empty, ncard_empty _, linearIndependent_empty_type⟩,
      fun _ ↦ linearIndependent_empty_type⟩
  · exact lemma_ludovic hm f

/-- If `v₁, …, v_r` span `ℝᵐ`, then for any real bounds `A, B : Fin r → ℝ` the polyhedral set
`{w ∈ ℝᵐ | ∀ i, ⟪w, v_i⟫ ∈ [A_i, B_i]}` is bounded. -/
theorem lemma_boundedL {m r : ℕ} (v : Fin r → EuclideanSpace ℝ (Fin m))
    (hspan : Submodule.span ℝ (Set.range v) = ⊤) (A B : Fin r → ℝ) :
    Bornology.IsBounded
      {w : EuclideanSpace ℝ (Fin m) | ∀ i, inner ℝ w (v i) ∈ Set.Icc (A i) (B i)} := by
  choose α hα using fun j : Fin m ↦ exists_fin_comb_of_mem_span_range
    (v := v) (w := EuclideanSpace.single j (1 : ℝ)) (by rw [hspan]; trivial)
  refine Metric.isBounded_closedBall (x := (0 : EuclideanSpace ℝ (Fin m)))
    (r := ∑ j : Fin m, ∑ i : Fin r, |α j i| * max |A i| |B i|) |>.subset fun w hw ↦ ?_
  rw [Metric.mem_closedBall, dist_zero_right]
  refine (norm_le_l1Norm w).trans ((l1Norm_apply w).le.trans (Finset.sum_le_sum fun j _ ↦ ?_))
  rw [show w j = inner ℝ w (EuclideanSpace.single j (1 : ℝ)) by
    simp [EuclideanSpace.inner_single_right], ← hα j, inner_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  rw [real_inner_smul_right, abs_mul]
  exact mul_le_mul_of_nonneg_left (abs_le.mpr
    ⟨(neg_le_neg (le_max_left _ _)).trans ((neg_abs_le (A i)).trans (hw i).1),
      (hw i).2.trans ((le_abs_self (B i)).trans (le_max_right _ _))⟩) (abs_nonneg _)

/-! ### Subsection B.2: Convex analysis and finite-support barycenters -/

private lemma support_smul_measure {α : Type*} [TopologicalSpace α] [MeasurableSpace α]
    {μ : Measure α} {c : ℝ≥0∞} (hc0 : c ≠ 0) :
    (c • μ).support = μ.support := by
  ext x; simp only [Measure.mem_support_iff_forall, smul_apply, smul_eq_mul]
  refine ⟨fun h U hU ↦ pos_iff_ne_zero.mpr fun h0 ↦ by simpa [h0] using h U hU,
    fun h U hU ↦ ENNReal.mul_pos hc0 (h U hU).ne'⟩

private lemma support_finset_sum_measure {ι α : Type*} [TopologicalSpace α] [MeasurableSpace α]
    (s : Finset ι) (ν : ι → Measure α) :
    (∑ i ∈ s, ν i).support = ⋃ i ∈ s, (ν i).support := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Measure.support_add, ih, Finset.set_biUnion_insert]

private lemma finset_sum_measure_apply {ι α : Type*} [MeasurableSpace α] (s : Finset ι)
    (ν : ι → Measure α) (t : Set α) : (∑ i ∈ s, ν i) t = ∑ i ∈ s, ν i t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, add_apply, ih, Finset.sum_insert ha]

private lemma integrable_id_dirac {n : ℕ} (z : EuclideanSpace ℝ (Fin n)) :
    Integrable (id : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (Measure.dirac z) :=
  (integrable_const z).congr (ae_eq_dirac id).symm

/-- Carathéodory's theorem in subset and probability-measure forms: if `y ∈ conv Y` in `ℝⁿ` and
`m = dim(aff Y)`, then `y ∈ conv S` for some finite subset `S ⊆ Y` of cardinality `m + 1`, and
`y` is the Bochner mean of a Borel probability measure `P ∈ 𝒫_Y` whose support is finite of
cardinality at most `m + 1`. -/
theorem lemma_car {n : ℕ} (Y : Set (EuclideanSpace ℝ (Fin n)))
    {y : EuclideanSpace ℝ (Fin n)} (hy : y ∈ convexHull ℝ Y) :
    let m := Module.finrank ℝ (affineSpan ℝ Y).direction
    (∃ S ⊆ Y, S.Finite ∧ S.ncard = m + 1 ∧ y ∈ convexHull ℝ S) ∧
    (∃ P ∈ probSpace Y,
      ((P : Measure (EuclideanSpace ℝ (Fin n)))).support.Finite ∧
      ((P : Measure (EuclideanSpace ℝ (Fin n)))).support.ncard ≤ m + 1 ∧
      Integrable id (P : Measure (EuclideanSpace ℝ (Fin n))) ∧
      ∫ z, z ∂(P : Measure (EuclideanSpace ℝ (Fin n))) = y) := by
  classical
  intro m
  obtain ⟨ι, hι, z, w, hzY, hz_aff, hw_pos, hw_sum, hw_eq⟩ :=
    eq_pos_convex_span_of_mem_convexHull hy
  have _ : Nonempty ι := by by_contra h; rw [not_nonempty_iff] at h; simp at hw_sum
  have hcard_ι : Fintype.card ι ≤ m + 1 := by
    rw [← hz_aff.finrank_vectorSpan_add_one]
    refine Nat.add_le_add_right ?_ 1
    change Module.finrank ℝ (vectorSpan ℝ (range z)) ≤ Module.finrank ℝ (affineSpan ℝ Y).direction
    rw [direction_affineSpan]; exact Submodule.finrank_mono (vectorSpan_mono ℝ hzY)
  have hrcard : (range z).ncard ≤ m + 1 := by
    rw [← image_univ]
    exact le_trans ncard_image_le (by rw [ncard_univ, Nat.card_eq_fintype_card]; exact hcard_ι)
  have hy_rz : y ∈ convexHull ℝ (range z) := by
    rw [← hw_eq, show ∑ i : ι, w i • z i = (Finset.univ : Finset ι).centerMass w z by
      simp [Finset.centerMass, hw_sum]]
    exact Finset.centerMass_mem_convexHull _ (fun i _ ↦ (hw_pos i).le) (by simp [hw_sum])
      fun i _ ↦ mem_range_self i
  constructor
  · rcases Y.finite_or_infinite with hYfin | hYinf
    · have hYpos : 1 ≤ Y.ncard := (ncard_pos hYfin).mpr (convexHull_nonempty_iff.mp ⟨y, hy⟩)
      have hmY : m + 1 ≤ Y.ncard := by
        have hfc : hYfin.toFinset.card = (Y.ncard - 1) + 1 := by
          rw [← ncard_eq_toFinset_card Y hYfin]; omega
        have hle := finrank_vectorSpan_image_finset_le ℝ
          (id : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) hYfin.toFinset hfc
        rw [show ((hYfin.toFinset.image id : Finset _) : Set _) = Y by simp,
          ← direction_affineSpan] at hle
        change m ≤ Y.ncard - 1 at hle; omega
      obtain ⟨S, htS, hSY, hScard⟩ := exists_subsuperset_card_eq hzY hrcard hmY
      exact ⟨S, hSY, hYfin.subset hSY, hScard, convexHull_mono htS hy_rz⟩
    · obtain ⟨S, hSfin, htS, hSY, hScard⟩ :=
        hYinf.exists_superset_ncard_eq hzY (finite_range z) hrcard
      exact ⟨S, hSY, hSfin, hScard, convexHull_mono htS hy_rz⟩
  · let μ : Measure (EuclideanSpace ℝ (Fin n)) :=
      ∑ i : ι, ENNReal.ofReal (w i) • Measure.dirac (z i)
    have hμ_prob : IsProbabilityMeasure μ := ⟨by
      rw [finset_sum_measure_apply]
      simp only [smul_apply, Measure.dirac_apply' _ MeasurableSet.univ, indicator_univ,
        Pi.one_apply, smul_eq_mul, mul_one]
      rw [← ENNReal.ofReal_sum_of_nonneg fun i _ ↦ (hw_pos i).le, hw_sum, ENNReal.ofReal_one]⟩
    let P : ProbabilityMeasure (EuclideanSpace ℝ (Fin n)) := ⟨μ, hμ_prob⟩
    have hsupp : (P : Measure (EuclideanSpace ℝ (Fin n))).support = range z := by
      change μ.support = range z; rw [support_finset_sum_measure]; ext x
      simp only [mem_iUnion, Finset.mem_univ, exists_const, mem_range]
      exact exists_congr fun i ↦ by
        rw [support_smul_measure (ENNReal.ofReal_pos.mpr (hw_pos i)).ne', ← coe_diracProb,
          support_diracProb, Set.mem_singleton_iff, eq_comm]
    have hint_each : ∀ i ∈ (Finset.univ : Finset ι),
        Integrable (id : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
          (ENNReal.ofReal (w i) • Measure.dirac (z i)) := fun i _ ↦
      (integrable_id_dirac (z i)).smul_measure ENNReal.ofReal_ne_top
    refine ⟨P, mem_probSpace_iff.mpr (hsupp.trans_subset hzY), hsupp ▸ finite_range z,
      hsupp ▸ hrcard, integrable_finsetSum_measure.mpr hint_each, ?_⟩
    change ∫ x, id x ∂μ = y; rw [integral_finsetSum_measure hint_each]
    simp only [integral_smul_measure, id_eq, integral_dirac]
    exact (Finset.sum_congr rfl fun i _ ↦ by rw [ENNReal.toReal_ofReal (hw_pos i).le]).trans hw_eq

/-- For every `y₀ ∈ relint(conv Y)` and `y ∈ Y`, there exists a finitely supported Borel
probability measure `P ∈ 𝒫_Y` with Bochner mean `y₀` such that `P({y}) > 0` (and hence
`y ∈ supp P`). -/
theorem cor_Yfinsupp {n : ℕ} (Y : Set (EuclideanSpace ℝ (Fin n)))
    {y₀ y : EuclideanSpace ℝ (Fin n)}
    (hy₀ : y₀ ∈ intrinsicInterior ℝ (convexHull ℝ Y)) (hy : y ∈ Y) :
    ∃ P ∈ probSpace Y,
      ((P : Measure (EuclideanSpace ℝ (Fin n)))).support.Finite ∧
      y ∈ ((P : Measure (EuclideanSpace ℝ (Fin n)))).support ∧
      0 < (P : Measure (EuclideanSpace ℝ (Fin n))) {y} ∧
      Integrable id (P : Measure (EuclideanSpace ℝ (Fin n))) ∧
      ∫ z, z ∂(P : Measure (EuclideanSpace ℝ (Fin n))) = y₀ := by
  have hv : y₀ - y ∈ (affineSpan ℝ (convexHull ℝ Y)).direction := by
    rw [direction_affineSpan]
    exact vsub_mem_vectorSpan ℝ (intrinsicInterior_subset hy₀) (subset_convexHull ℝ Y hy)
  obtain ⟨α, hα_mem, hα_pos⟩ :=
    (((TauCeti.eventually_add_smul_mem_of_mem_intrinsicInterior hy₀ hv).filter_mono
      nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))).exists
  replace hα_pos : 0 < α := mem_Ioi.mp hα_pos
  obtain ⟨P', hP'Y, hP'fin, _, hP'int, hP'mean⟩ := (lemma_car Y hα_mem).2
  let a : ℝ := α / (1 + α)
  let b : ℝ := 1 / (1 + α)
  have ha_pos : 0 < a := by positivity
  have hb_pos : 0 < b := by positivity
  let μ : Measure (EuclideanSpace ℝ (Fin n)) :=
    ENNReal.ofReal a • Measure.dirac y + ENNReal.ofReal b • (P' : Measure _)
  have hμ_prob : IsProbabilityMeasure μ := ⟨by
    simp only [μ, add_apply, smul_apply, Measure.dirac_apply' _ MeasurableSet.univ, indicator_univ,
      Pi.one_apply, measure_univ, smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_add ha_pos.le hb_pos.le,
      show a + b = 1 by dsimp [a, b]; field_simp; ring, ENNReal.ofReal_one]⟩
  let P : ProbabilityMeasure (EuclideanSpace ℝ (Fin n)) := ⟨μ, hμ_prob⟩
  have hsupp : (P : Measure (EuclideanSpace ℝ (Fin n))).support =
      {y} ∪ (P' : Measure (EuclideanSpace ℝ (Fin n))).support := by
    change μ.support = _
    rw [Measure.support_add, support_smul_measure (ENNReal.ofReal_pos.mpr ha_pos).ne',
      support_smul_measure (ENNReal.ofReal_pos.mpr hb_pos).ne', ← coe_diracProb, support_diracProb]
  have hint_a := (integrable_id_dirac y).smul_measure (c := ENNReal.ofReal a) ENNReal.ofReal_ne_top
  have hint_b := hP'int.smul_measure (c := ENNReal.ofReal b) ENNReal.ofReal_ne_top
  refine ⟨P, mem_probSpace_iff.mpr (hsupp ▸ union_subset (singleton_subset_iff.mpr hy)
      (mem_probSpace_iff.mp hP'Y)), hsupp ▸ (finite_singleton y).union hP'fin,
    hsupp ▸ mem_union_left _ (Set.mem_singleton y), ?_, hint_a.add_measure hint_b, ?_⟩
  · change 0 < μ {y}
    simp only [μ, add_apply, smul_apply,
      show Measure.dirac y ({y} : Set (EuclideanSpace ℝ (Fin n))) = 1 by simp, smul_eq_mul, mul_one]
    exact (ENNReal.ofReal_pos.mpr ha_pos).trans_le le_self_add
  · change ∫ z, id z ∂μ = y₀
    rw [integral_add_measure hint_a hint_b, integral_smul_measure, integral_smul_measure]
    simp only [id_eq, integral_dirac]
    rw [hP'mean, ENNReal.toReal_ofReal ha_pos.le, ENNReal.toReal_ofReal hb_pos.le]
    dsimp [a, b]; match_scalars <;> field_simp; ring

/-! ### Dimension of `aff Φ(X)` and `spanPhi Φ` -/

/-- The subspace `spanPhi Φ ⊆ (X → ℝ)` is finite-dimensional for any `Φ : X → ℝᵐ`. -/
theorem finiteDimensional_spanPhi {n m : ℕ} {X : Set (EuclideanSpace ℝ (Fin n))}
    (Φ : X → EuclideanSpace ℝ (Fin m)) :
    FiniteDimensional ℝ (spanPhi Φ) := by
  rw [spanPhi_def]; infer_instance

private lemma direction_affineSpan_eq_span_of_zero_mem {m : ℕ}
    {s : Set (EuclideanSpace ℝ (Fin m))} (h0 : (0 : EuclideanSpace ℝ (Fin m)) ∈ affineSpan ℝ s) :
    (affineSpan ℝ s).direction = Submodule.span ℝ s := by
  refine le_antisymm ?_ (Submodule.span_le.mpr fun x hx ↦ by
    simpa using AffineSubspace.vsub_mem_direction (subset_affineSpan ℝ s hx) h0)
  rw [direction_affineSpan, vectorSpan_def, Submodule.span_le]
  rintro _ ⟨x, hx, y, hy, rfl⟩
  exact (Submodule.span ℝ s).sub_mem (Submodule.subset_span hx) (Submodule.subset_span hy)

/-- If `0 ∈ conv Φ(X)`, then the dimension of the affine hull `aff Φ(X)` equals `dim(Span Φ)`. -/
theorem lemma_dimaff {n m : ℕ} {X : Set (EuclideanSpace ℝ (Fin n))}
    (Φ : X → EuclideanSpace ℝ (Fin m))
    (h0 : (0 : EuclideanSpace ℝ (Fin m)) ∈ convexHull ℝ (Set.range Φ)) :
    Module.finrank ℝ (affineSpan ℝ (Set.range Φ)).direction =
      Module.finrank ℝ (spanPhi Φ) := by
  rw [direction_affineSpan_eq_span_of_zero_mem (convexHull_subset_affineSpan _ h0), spanPhi_def]
  have hker : LinearMap.ker (evalPhiLin Φ) = (Submodule.span ℝ (Set.range Φ))ᗮ := by
    ext v; rw [LinearMap.mem_ker, Submodule.mem_orthogonal]
    refine ⟨fun hv u hu ↦ Submodule.span_induction (p := fun u _ ↦ inner ℝ u v = 0)
      (fun y hy ↦ ?_) (by simp)
      (fun _ _ _ _ hx hy ↦ by rw [inner_add_left, hx, hy, add_zero])
      (fun _ _ _ hx ↦ by rw [real_inner_smul_left, hx, mul_zero]) hu, fun hv ↦ ?_⟩
    · obtain ⟨x, rfl⟩ := hy
      have hx := congr_fun hv x; rw [evalPhiLin_apply, Pi.zero_apply] at hx; rwa [real_inner_comm]
    · ext x; rw [evalPhiLin_apply, Pi.zero_apply, real_inner_comm]
      exact hv (Φ x) (Submodule.subset_span (mem_range_self x))
  have h1 := LinearMap.finrank_range_add_finrank_ker (evalPhiLin Φ)
  have h2 := Submodule.finrank_add_finrank_orthogonal (Submodule.span ℝ (Set.range Φ))
  rw [hker] at h1; omega

/-! ### Zero-mean measures, supporting hyperplanes, and `lemma:convP` -/

private lemma measure_eq_one_of_ae_mem {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {s : Set Ω} (hs : MeasurableSet s) (hae : ∀ᵐ ω ∂μ, ω ∈ s) :
    μ s = 1 := by
  have hcompl : μ sᶜ = 0 := mem_ae_iff.mp hae
  have hpart := measure_add_measure_compl (μ := μ) hs
  rwa [hcompl, add_zero, measure_univ] at hpart

private lemma ae_mem_of_measure_eq_one {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {s : Set Ω} (hs : MeasurableSet s) (hone : μ s = 1) :
    ∀ᵐ ω ∂μ, ω ∈ s := by
  change s ∈ ae μ; rw [mem_ae_iff]
  have hpart := measure_add_measure_compl (μ := μ) hs
  rw [hone, measure_univ] at hpart
  exact ENNReal.add_right_inj ENNReal.one_ne_top |>.mp (by simpa using hpart)

private lemma nonempty_of_isProbabilityMeasure {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] : Nonempty Ω := by
  by_contra h; rw [not_nonempty_iff] at h
  have h0 : μ Set.univ = 0 := by simp [Set.univ_eq_empty_iff.mpr h]
  simp at h0

private lemma zero_mem_convexHull_range_of_integral_eq_zero :
    ∀ {m : ℕ} {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      {Ψ : Ω → EuclideanSpace ℝ (Fin m)},
      Measurable Ψ → Integrable Ψ μ → ∫ ω, Ψ ω ∂μ = 0 →
      (0 : EuclideanSpace ℝ (Fin m)) ∈ convexHull ℝ (Set.range Ψ)
  | 0, _, _, μ, _, _, _, _, _ => by
    obtain ⟨ω₀⟩ := nonempty_of_isProbabilityMeasure μ
    exact subset_convexHull ℝ _ ⟨ω₀, Subsingleton.elim _ _⟩
  | m + 1, Ω, _, μ, _, Ψ, hΨm, hΨi, hΨ0 => by
    classical
    by_contra hnot
    obtain ⟨ω₀⟩ := nonempty_of_isProbabilityMeasure μ
    obtain ⟨v, hv0, hvC⟩ := Convex.exists_ne_zero_forall_inner_nonneg
      (convex_convexHull ℝ (Set.range Ψ)) ⟨Ψ ω₀, subset_convexHull ℝ _ (mem_range_self ω₀)⟩ hnot
    let Ω₀ : Set Ω := {ω | inner ℝ v (Ψ ω) = 0}
    have hΩ₀_meas : MeasurableSet Ω₀ :=
      ((innerSL ℝ v).continuous.measurable.comp hΨm) (measurableSet_singleton 0)
    have hΩ₀_ae : ∀ᵐ ω ∂μ, ω ∈ Ω₀ :=
      (integral_eq_zero_iff_of_nonneg
        (fun ω ↦ hvC (Ψ ω) (subset_convexHull ℝ _ (mem_range_self ω)))
        ((innerSL ℝ v).integrable_comp hΨi)).mp <| by
        change ∫ ω, innerSL ℝ v (Ψ ω) ∂μ = 0
        rw [(innerSL ℝ v).integral_comp_comm hΨi, hΨ0, map_zero]
    have hΩ₀_ne : Ω₀.Nonempty := nonempty_iff_ne_empty.mpr fun he ↦ by
      have h1 := measure_eq_one_of_ae_mem hΩ₀_meas hΩ₀_ae; simp [he] at h1
    obtain ⟨ω₁, hω₁⟩ := hΩ₀_ne
    let Ψ₁ : Ω → EuclideanSpace ℝ (Fin (m + 1)) := fun ω ↦ if ω ∈ Ω₀ then Ψ ω else Ψ ω₁
    have hΨ₁_ae : Ψ₁ =ᵐ[μ] Ψ := by filter_upwards [hΩ₀_ae] with ω hω; simp [Ψ₁, hω]
    have hΨ₁_int : Integrable Ψ₁ μ := hΨi.congr hΨ₁_ae.symm
    let K : Submodule ℝ (EuclideanSpace ℝ (Fin (m + 1))) := (ℝ ∙ v)ᗮ
    have hK_dim : Module.finrank ℝ K = Module.finrank ℝ (EuclideanSpace ℝ (Fin m)) := by
      have horth := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ v)
      rw [finrank_span_singleton hv0, finrank_euclideanSpace, Fintype.card_fin] at horth
      rw [finrank_euclideanSpace, Fintype.card_fin]
      change Module.finrank ℝ (ℝ ∙ v)ᗮ = m; omega
    let e : K ≃L[ℝ] EuclideanSpace ℝ (Fin m) := ContinuousLinearEquiv.ofFinrankEq hK_dim
    let L : EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] EuclideanSpace ℝ (Fin m) :=
      e.toContinuousLinearMap.comp K.orthogonalProjectionOnto
    have h0_mem' : (0 : EuclideanSpace ℝ (Fin m)) ∈
        convexHull ℝ (Set.range fun ω ↦ L (Ψ₁ ω)) :=
      zero_mem_convexHull_range_of_integral_eq_zero μ
        (L.continuous.measurable.comp (Measurable.ite hΩ₀_meas hΨm measurable_const))
        (L.integrable_comp hΨ₁_int) <| by
        rw [L.integral_comp_comm hΨ₁_int, integral_congr_ae hΨ₁_ae, hΨ0, map_zero]
    rw [show Set.range (fun ω ↦ L (Ψ₁ ω)) = L.toLinearMap '' Set.range Ψ₁ by ext; simp,
      ← LinearMap.image_convexHull] at h0_mem'
    obtain ⟨y, hy_conv, hyL⟩ := h0_mem'
    have hsub : Set.range Ψ₁ ⊆ Set.range Ψ ∩ (K : Set (EuclideanSpace ℝ (Fin (m + 1)))) := by
      rintro _ ⟨ω, rfl⟩
      by_cases hω : ω ∈ Ω₀ <;>
        simp only [Ψ₁, K, hω, ↓reduceIte, mem_inter_iff, SetLike.mem_coe,
          Submodule.mem_orthogonal_singleton_iff_inner_left, real_inner_comm]
      · exact ⟨mem_range_self ω, hω⟩
      · exact ⟨mem_range_self ω₁, hω₁⟩
    have hyK : y ∈ K := convexHull_min (hsub.trans inter_subset_right) K.convex hy_conv
    have hp0 : K.orthogonalProjectionOnto y = 0 := e.injective (hyL.trans e.map_zero.symm)
    have hs0 : (K.starProjection y : EuclideanSpace ℝ (Fin (m + 1))) = 0 := by
      rw [← Submodule.coe_orthogonalProjectionOnto_apply, hp0, ZeroMemClass.coe_zero]
    have hy0 : y = 0 := (Submodule.eq_starProjection_of_mem_orthogonal hyK (by simp)).symm.trans hs0
    exact hnot (convexHull_mono (hsub.trans inter_subset_left) (hy0 ▸ hy_conv))

/-- First statement of `lemma:convP`: if `X ⊆ ℝⁿ` is closed, `Φ : X → ℝᵐ` is Borel measurable,
and some `P ∈ 𝒫_Φ` has zero expectation `⟨P, Φ⟩ = 0`, then `0 ∈ conv Φ(X)`. -/
theorem lemma_convP_zero_mem {n m : ℕ} {X : Set (EuclideanSpace ℝ (Fin n))}
    (hX : IsClosed X) {Φ : X → EuclideanSpace ℝ (Fin m)} (hΦ : Measurable Φ)
    (hP : ∃ P ∈ probPhi X Φ, expectVec X P Φ = 0) :
    (0 : EuclideanSpace ℝ (Fin m)) ∈ convexHull ℝ (Set.range Φ) := by
  obtain ⟨P, hPΦ, hP0⟩ := hP
  obtain ⟨hPX, hint⟩ := (mem_probPhi_iff_integrable hΦ).mp hPΦ
  have _ : IsProbabilityMeasure (subMeasure X P) := isProbabilityMeasure_subMeasure hX hPX
  rw [expectVec_apply] at hP0
  exact zero_mem_convexHull_range_of_integral_eq_zero (subMeasure X P) hΦ hint hP0

private lemma convex_intrinsicInterior {m : ℕ} {C : Set (EuclideanSpace ℝ (Fin m))}
    (hC : Convex ℝ C) : Convex ℝ (intrinsicInterior ℝ C) := by
  intro x hx y hy a b ha hb hab
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · simp [show b = 1 by linarith, hy]
  · rcases eq_or_lt_of_le hb with rfl | hb_pos
    · simp [show a = 1 by linarith, hx]
    · exact hC.openSegment_intrinsicInterior_intrinsicClosure_subset_intrinsicInterior hx
        (subset_intrinsicClosure (intrinsicInterior_subset hy)) ⟨a, b, ha_pos, hb_pos, hab, rfl⟩

/-- If `C ⊆ ℝᵐ` is convex and `0` lies on its relative boundary `relBoundary C`, then the family
`supportingHyperplanesZero C` is non-empty, contains a supporting hyperplane `π₀` disjoint from
`intrinsicInterior ℝ C`, and satisfies `C ∩ ⋂ π ∈ supportingHyperplanesZero C, π ⊆ relBoundary C`.
-/
theorem exists_supportingHyperplaneZero_disjoint_relint {m : ℕ}
    {C : Set (EuclideanSpace ℝ (Fin m))} (hC : Convex ℝ C) (h0 : 0 ∈ relBoundary C) :
    (supportingHyperplanesZero C).Nonempty ∧
      (∃ π₀ ∈ supportingHyperplanesZero C, Disjoint π₀ (intrinsicInterior ℝ C)) ∧
      C ∩ (⋂ π ∈ supportingHyperplanesZero C, π) ⊆ relBoundary C := by
  obtain ⟨h0C, h0_nint⟩ := mem_relBoundary_iff.mp h0
  let V : Submodule ℝ (EuclideanSpace ℝ (Fin m)) := (affineSpan ℝ C).direction
  have hV_eq : V = Submodule.span ℝ C :=
    direction_affineSpan_eq_span_of_zero_mem (subset_affineSpan ℝ C h0C)
  have hC_sub_V : C ⊆ (V : Set (EuclideanSpace ℝ (Fin m))) := hV_eq ▸ Submodule.subset_span
  obtain ⟨z₀, hz₀⟩ := (intrinsicInterior_nonempty hC).mpr ⟨0, h0C⟩
  obtain ⟨u, hu0, huW⟩ := Convex.exists_ne_zero_forall_inner_nonneg
    ((convex_intrinsicInterior hC).linear_preimage V.subtype)
    ⟨⟨z₀, hC_sub_V (intrinsicInterior_subset hz₀)⟩, hz₀⟩ h0_nint
  let v : EuclideanSpace ℝ (Fin m) := (u : EuclideanSpace ℝ (Fin m))
  have hv0 : v ≠ 0 := Submodule.coe_eq_zero.not.mpr hu0
  have hv_int : ∀ z ∈ intrinsicInterior ℝ C, 0 ≤ inner ℝ v z := fun z hz ↦ by
    simpa [v] using huW ⟨z, hC_sub_V (intrinsicInterior_subset hz)⟩ hz
  have hvC : ∀ y ∈ C, 0 ≤ inner ℝ v y := fun y hy ↦ by
    by_contra hy_neg; push Not at hy_neg
    let a : ℝ := inner ℝ v z₀
    let b : ℝ := -inner ℝ v y
    have ha : 0 ≤ a := hv_int z₀ hz₀
    have hb : 0 < b := by dsimp [b]; linarith
    let t : ℝ := b / (3 * (a + b + 1))
    have ht0 : 0 < t := by positivity
    have hden_pos : 0 < 3 * (a + b + 1) := by positivity
    have ht1 : 0 < 1 - t := by rw [sub_pos, div_lt_one hden_pos]; linarith
    have hge := hv_int _
      (hC.openSegment_intrinsicInterior_intrinsicClosure_subset_intrinsicInterior hz₀
        (subset_intrinsicClosure hy) ⟨t, 1 - t, ht0, ht1, by ring, rfl⟩)
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right] at hge
    have hcalc : (3 * (a + b + 1)) * (t * a + (1 - t) * inner ℝ v y) =
        -(2 * a * b + 2 * b ^ 2 + 3 * b) := by
      rw [show inner ℝ v y = -b by simp [b]]; dsimp only [t]; field_simp [hden_pos.ne']; ring
    have hprod_neg : (3 * (a + b + 1)) * (t * a + (1 - t) * inner ℝ v y) < 0 := by
      rw [hcalc]; nlinarith
    nlinarith
  let π₀ : Set (EuclideanSpace ℝ (Fin m)) := {y | inner ℝ v y = 0}
  have hπ₀_mem : π₀ ∈ supportingHyperplanesZero C :=
    mem_supportingHyperplanesZero_iff.mpr ⟨v, hv0, rfl, hvC⟩
  have hπ₀_disj : Disjoint π₀ (intrinsicInterior ℝ C) := by
    rw [Set.disjoint_left]; intro z hzπ hz_int
    let g : EuclideanSpace ℝ (Fin m) →ᵃ[ℝ] ℝ := (innerSL ℝ v).toLinearMap.toAffineMap
    have hg_zero : ∀ y ∈ C, g y = 0 := fun y hy ↦
      TauCeti.eq_zero_of_nonneg_of_mem_intrinsicInterior (g := g) hvC hz_int hzπ hy
    have hv_orth : ∀ w ∈ V, inner ℝ v w = 0 := by
      rw [hV_eq]; intro w hw
      exact Submodule.span_induction (p := fun w _ ↦ inner ℝ v w = 0) (fun y hy ↦ hg_zero y hy)
        (by simp) (fun _ _ _ _ hx hy ↦ by rw [inner_add_right, hx, hy, add_zero])
        (fun _ _ _ hx ↦ by rw [real_inner_smul_right, hx, mul_zero]) hw
    exact hv0 (inner_self_eq_zero.mp (hv_orth v u.2))
  exact ⟨⟨π₀, hπ₀_mem⟩, ⟨π₀, hπ₀_mem, hπ₀_disj⟩, fun y ⟨hyC, hy_inter⟩ ↦ mem_relBoundary_iff.mpr
    ⟨hyC, fun hy_int ↦ Set.disjoint_left.mp hπ₀_disj (mem_iInter₂.mp hy_inter π₀ hπ₀_mem) hy_int⟩⟩

private lemma exists_finset_subset_span_eq {E : Type*} [AddCommGroup E] [Module ℝ E]
    [FiniteDimensional ℝ E] (S : Set E) :
    ∃ F : Finset E, (F : Set E) ⊆ S ∧ Submodule.span ℝ (F : Set E) = Submodule.span ℝ S := by
  classical
  suffices ∀ k : ℕ, ∀ F : Finset E, (F : Set E) ⊆ S →
      Module.finrank ℝ (Submodule.span ℝ S) - Module.finrank ℝ (Submodule.span ℝ (F : Set E)) ≤ k →
      ∃ F' : Finset E, (F' : Set E) ⊆ S ∧ Submodule.span ℝ (F' : Set E) = Submodule.span ℝ S by
    exact this (Module.finrank ℝ (Submodule.span ℝ S)) ∅ (by simp) (by simp)
  intro k; induction k with
  | zero =>
    intro F hFS hle
    refine ⟨F, hFS, Submodule.eq_of_le_of_finrank_eq (Submodule.span_mono hFS) ?_⟩
    have hmono := Submodule.finrank_mono (R := ℝ) (Submodule.span_mono hFS); omega
  | succ k ih =>
    intro F hFS hle
    by_cases heq : Submodule.span ℝ (F : Set E) = Submodule.span ℝ S
    · exact ⟨F, hFS, heq⟩
    · have hnot : ¬ S ⊆ (Submodule.span ℝ (F : Set E) : Set E) := fun hsub ↦
        heq (le_antisymm (Submodule.span_mono hFS) (Submodule.span_le.mpr hsub))
      obtain ⟨v, hvS, hvF⟩ := not_subset.mp hnot
      have hlt : Module.finrank ℝ (Submodule.span ℝ (F : Set E)) <
          Module.finrank ℝ (Submodule.span ℝ ((insert v F : Finset E) : Set E)) := by
        refine Submodule.finrank_lt_finrank_of_lt ?_
        rw [Finset.coe_insert]
        exact lt_of_le_of_ne (Submodule.span_mono (subset_insert v _)) fun h ↦
          hvF (h ▸ Submodule.subset_span (mem_insert v _))
      exact ih (insert v F) (by rw [Finset.coe_insert]; exact insert_subset hvS hFS) (by omega)

/-- Borel almost-everywhere form of the second claim of `lemma:convP`: if `X ⊆ ℝⁿ` is closed,
`Φ : X → ℝᵐ` is Borel measurable, `0 ∈ relBoundary(conv Φ(X))`, and `P ∈ 𝒫_Φ` satisfies
`⟨P, Φ⟩ = 0`, then `Φ(x)` lies in `⋂ π ∈ supportingHyperplanesZero (conv Φ(X)), π` and in
`relBoundary(conv Φ(X))` for `(subMeasure X P)`-almost every `x ∈ X`, and ambient `P`-almost every
`y ∈ ℝⁿ` belongs to `Subtype.val '' (Φ ⁻¹' ⋂ π ∈ supportingHyperplanesZero (conv Φ(X)), π)`. -/
theorem lemma_convP_ae {n m : ℕ} {X : Set (EuclideanSpace ℝ (Fin n))}
    (hX : IsClosed X) {Φ : X → EuclideanSpace ℝ (Fin m)} (hΦ : Measurable Φ)
    (h0 : (0 : EuclideanSpace ℝ (Fin m)) ∈ relBoundary (convexHull ℝ (Set.range Φ)))
    {P : ProbabilityMeasure (EuclideanSpace ℝ (Fin n))} (hP : P ∈ probPhi X Φ)
    (hexp : expectVec X P Φ = 0) :
    (∀ᵐ x ∂(subMeasure X P),
      Φ x ∈ ⋂ π ∈ supportingHyperplanesZero (convexHull ℝ (Set.range Φ)), π) ∧
    (∀ᵐ x ∂(subMeasure X P),
      Φ x ∈ relBoundary (convexHull ℝ (Set.range Φ))) ∧
    (∀ᵐ y ∂(P : Measure (EuclideanSpace ℝ (Fin n))),
      y ∈ Subtype.val ''
        (Φ ⁻¹' ⋂ π ∈ supportingHyperplanesZero (convexHull ℝ (Set.range Φ)), π)) := by
  let C : Set (EuclideanSpace ℝ (Fin m)) := convexHull ℝ (Set.range Φ)
  obtain ⟨hPX, hint⟩ := (mem_probPhi_iff_integrable hΦ).mp hP
  have _ : IsProbabilityMeasure (subMeasure X P) := isProbabilityMeasure_subMeasure hX hPX
  rw [expectVec_apply] at hexp
  let Sv : Set (EuclideanSpace ℝ (Fin m)) := {v | v ≠ 0 ∧ ∀ y ∈ C, 0 ≤ inner ℝ v y}
  obtain ⟨F, hFSv, hFspan⟩ := exists_finset_subset_span_eq Sv
  have hae_v : ∀ v : F, ∀ᵐ x ∂(subMeasure X P), inner ℝ v.1 (Φ x) = 0 := fun v ↦
    (integral_eq_zero_iff_of_nonneg
      (fun x ↦ (hFSv v.2).2 (Φ x) (subset_convexHull ℝ _ (mem_range_self x)))
      ((innerSL ℝ v.1).integrable_comp hint)).mp <| by
      change ∫ x, innerSL ℝ v.1 (Φ x) ∂(subMeasure X P) = 0
      rw [(innerSL ℝ v.1).integral_comp_comm hint, hexp, map_zero]
  have hae_F : ∀ᵐ x ∂(subMeasure X P), ∀ v ∈ F, inner ℝ v (Φ x) = 0 := by
    filter_upwards [eventually_all.mpr hae_v] with x hx v hvF using hx ⟨v, hvF⟩
  have hinter_eq : (⋂ π ∈ supportingHyperplanesZero C, π) =
      {y : EuclideanSpace ℝ (Fin m) | ∀ v ∈ F, inner ℝ v y = 0} := by
    ext y; simp only [mem_iInter, mem_supportingHyperplanesZero_iff, forall_exists_index, and_imp,
      mem_ofPred_eq]
    refine ⟨fun hy v hvF ↦ hy {z | inner ℝ v z = 0} v (hFSv hvF).1 rfl (hFSv hvF).2,
      fun hy _ v hv0 hπ hvC ↦ ?_⟩
    subst hπ
    exact Submodule.span_induction (p := fun u _ ↦ inner ℝ u y = 0) (fun u hu ↦ hy u hu) (by simp)
      (fun _ _ _ _ h₁ h₂ ↦ by rw [inner_add_left, h₁, h₂, add_zero])
      (fun _ _ _ hu ↦ by rw [real_inner_smul_left, hu, mul_zero])
      (hFspan ▸ Submodule.subset_span (s := Sv) ⟨hv0, hvC⟩)
  have hae_inter : ∀ᵐ x ∂(subMeasure X P), Φ x ∈ ⋂ π ∈ supportingHyperplanesZero C, π := by
    filter_upwards [hae_F] with x hx; rwa [hinter_eq]
  obtain ⟨_, _, hsub_bdry⟩ :=
    exists_supportingHyperplaneZero_disjoint_relint (convex_convexHull ℝ (Set.range Φ)) h0
  have hae_bdry : ∀ᵐ x ∂(subMeasure X P), Φ x ∈ relBoundary C := by
    filter_upwards [hae_inter] with x hx
    exact hsub_bdry ⟨subset_convexHull ℝ _ (mem_range_self x), hx⟩
  let S₁ : Set X := Φ ⁻¹' ⋂ π ∈ supportingHyperplanesZero C, π
  have hS₁_meas : MeasurableSet S₁ := by
    change MeasurableSet (Φ ⁻¹' _); rw [hinter_eq]
    refine hΦ (IsClosed.measurableSet ?_)
    rw [show {y : EuclideanSpace ℝ (Fin m) | ∀ v ∈ F, inner ℝ v y = 0} =
      ⋂ v ∈ F, {y | inner ℝ v y = 0} by ext y; simp]
    exact isClosed_biInter fun _ _ ↦
      isClosed_eq (continuous_const.inner continuous_id) continuous_const
  have himg_meas : MeasurableSet (Subtype.val '' S₁) :=
    (MeasurableEmbedding.subtype_coe hX.measurableSet).measurableSet_image.mpr hS₁_meas
  refine ⟨hae_inter, hae_bdry, ae_mem_of_measure_eq_one himg_meas ?_⟩
  rw [← subMeasure_apply hX P hS₁_meas]; exact measure_eq_one_of_ae_mem hS₁_meas hae_inter

/-- Continuous-constraint form of the second claim of `lemma:convP`: if `X ⊆ ℝⁿ` is closed,
`Φ : X → ℝᵐ` is continuous, `0 ∈ relBoundary(conv Φ(X))`, and `P ∈ 𝒫_Φ` satisfies `⟨P, Φ⟩ = 0`,
then the topological support `supp P` is contained in
`Subtype.val '' (Φ ⁻¹' ⋂ π ∈ supportingHyperplanesZero (conv Φ(X)), π)` and hence in
`Subtype.val '' (Φ ⁻¹' relBoundary(conv Φ(X)))`. -/
theorem lemma_convP {n m : ℕ} {X : Set (EuclideanSpace ℝ (Fin n))}
    (hX : IsClosed X) {Φ : X → EuclideanSpace ℝ (Fin m)} (hΦ : Continuous Φ)
    (h0 : (0 : EuclideanSpace ℝ (Fin m)) ∈ relBoundary (convexHull ℝ (Set.range Φ)))
    {P : ProbabilityMeasure (EuclideanSpace ℝ (Fin n))} (hP : P ∈ probPhi X Φ)
    (hexp : expectVec X P Φ = 0) :
    ((P : Measure (EuclideanSpace ℝ (Fin n)))).support ⊆
        Subtype.val '' (Φ ⁻¹' ⋂ π ∈ supportingHyperplanesZero (convexHull ℝ (Set.range Φ)), π) ∧
      ((P : Measure (EuclideanSpace ℝ (Fin n)))).support ⊆
        Subtype.val '' (Φ ⁻¹' relBoundary (convexHull ℝ (Set.range Φ))) := by
  let C : Set (EuclideanSpace ℝ (Fin m)) := convexHull ℝ (Set.range Φ)
  have hinter_closed : IsClosed (⋂ π ∈ supportingHyperplanesZero C, π) :=
    isClosed_biInter fun _ hπ ↦ by
      obtain ⟨v, _, rfl, _⟩ := mem_supportingHyperplanesZero_iff.mp hπ
      exact isClosed_eq (continuous_const.inner continuous_id) continuous_const
  have himg_closed : IsClosed (Subtype.val '' (Φ ⁻¹' ⋂ π ∈ supportingHyperplanesZero C, π)) :=
    Topology.IsClosedEmbedding.subtypeVal hX |>.isClosedMap _ (hinter_closed.preimage hΦ)
  have hsupp₁ := Measure.support_subset_of_isClosed himg_closed
    (lemma_convP_ae hX hΦ.measurable h0 hP hexp).2.2
  obtain ⟨_, _, hsub_bdry⟩ :=
    exists_supportingHyperplaneZero_disjoint_relint (convex_convexHull ℝ (Set.range Φ)) h0
  refine ⟨hsupp₁, hsupp₁.trans ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  exact ⟨x, hsub_bdry ⟨subset_convexHull ℝ _ (mem_range_self x), hx⟩, rfl⟩

/-! ### One-dimensional Borel counterexample to topological-support concentration -/

private def toEuc1 (r : ℝ) : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ ↦ r

private lemma continuous_toEuc1 : Continuous toEuc1 :=
  (PiLp.continuous_toLp 2 _).comp (continuous_pi fun _ ↦ continuous_id)

private lemma injective_toEuc1 : Function.Injective toEuc1 := fun _ _ h ↦
  congr_arg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) h

/-- One-dimensional counterexample showing that when `Φ : X → ℝᵐ` is discontinuous Borel
measurable rather than continuous, `supp P` need not be contained in
`Subtype.val '' (Φ ⁻¹' ⋂ π ∈ supportingHyperplanesZero (conv Φ(X)), π)` or in
`Subtype.val '' (Φ ⁻¹' relBoundary(conv Φ(X)))`, even when `X` is closed,
`0 ∈ relBoundary(conv Φ(X))`, `P ∈ 𝒫_Φ`, and `⟨P, Φ⟩ = 0`. -/
theorem lemma_convP_borel_counterexample :
    ∃ (X : Set (EuclideanSpace ℝ (Fin 1)))
      (Φ : X → EuclideanSpace ℝ (Fin 1))
      (P : ProbabilityMeasure (EuclideanSpace ℝ (Fin 1))),
      IsClosed X ∧
      Measurable Φ ∧
      (0 : EuclideanSpace ℝ (Fin 1)) ∈ relBoundary (convexHull ℝ (Set.range Φ)) ∧
      P ∈ probPhi X Φ ∧
      expectVec X P Φ = 0 ∧
      ¬ ((P : Measure (EuclideanSpace ℝ (Fin 1))).support ⊆
          Subtype.val '' (Φ ⁻¹' ⋂ π ∈ supportingHyperplanesZero (convexHull ℝ (Set.range Φ)), π)) ∧
      ¬ ((P : Measure (EuclideanSpace ℝ (Fin 1))).support ⊆
          Subtype.val '' (Φ ⁻¹' relBoundary (convexHull ℝ (Set.range Φ)))) := by
  classical
  let X : Set (EuclideanSpace ℝ (Fin 1)) :=
    {v : EuclideanSpace ℝ (Fin 1) | v 0 ∈ Set.Icc (0 : ℝ) 1}
  have hX_closed : IsClosed X := isClosed_Icc.preimage (PiLp.continuous_apply 2 _ 0)
  let x0 : X := ⟨toEuc1 0, by simp [X, toEuc1]⟩
  let xhalf : X := ⟨toEuc1 (1 / 2 : ℝ), by simp [X, toEuc1]; norm_num⟩
  let x1 : X := ⟨toEuc1 1, by simp [X, toEuc1]⟩
  let Φ : X → EuclideanSpace ℝ (Fin 1) := fun x ↦
    if x = xhalf then toEuc1 (1 / 2 : ℝ) else if x = x1 then toEuc1 1 else 0
  have hΦ_meas : Measurable Φ :=
    Measurable.ite (measurableSet_singleton xhalf) measurable_const
      (Measurable.ite (measurableSet_singleton x1) measurable_const measurable_const)
  have hx0_ne_half : x0 ≠ xhalf := fun h ↦ by
    have := congr_arg (fun z : X ↦ z.1 0) h; norm_num [x0, xhalf, toEuc1] at this
  have hx0_ne_one : x0 ≠ x1 := fun h ↦ by
    have := congr_arg (fun z : X ↦ z.1 0) h; norm_num [x0, x1, toEuc1] at this
  have hxhalf_ne_one : xhalf ≠ x1 := fun h ↦ by
    have := congr_arg (fun z : X ↦ z.1 0) h; norm_num [xhalf, x1, toEuc1] at this
  let C : Set (EuclideanSpace ℝ (Fin 1)) := convexHull ℝ (Set.range Φ)
  have h0_mem_C : (0 : EuclideanSpace ℝ (Fin 1)) ∈ C :=
    subset_convexHull ℝ _ ⟨x0, by simp [Φ, hx0_ne_half, hx0_ne_one]⟩
  have h1_mem_C : toEuc1 1 ∈ C := subset_convexHull ℝ _ ⟨x1, by simp [Φ, hxhalf_ne_one.symm]⟩
  have hC_nonneg : ∀ y ∈ C, 0 ≤ y 0 := by
    refine convexHull_min (t := {y : EuclideanSpace ℝ (Fin 1) | 0 ≤ y 0}) ?_
      (fun _ ha _ hb _ _ hu hv _ ↦ add_nonneg (mul_nonneg hu ha) (mul_nonneg hv hb))
    rintro _ ⟨x, rfl⟩
    by_cases h1 : x = xhalf
    · norm_num [Φ, h1, toEuc1]
    · by_cases h2 : x = x1
      · subst h2; simp [Φ, hxhalf_ne_one.symm, toEuc1]
      · simp [Φ, h1, h2]
  have h0_not_int : (0 : EuclideanSpace ℝ (Fin 1)) ∉ intrinsicInterior ℝ C := fun h0_int ↦ by
    have hv : toEuc1 1 ∈ (affineSpan ℝ C).direction := by
      rw [direction_affineSpan]; simpa using vsub_mem_vectorSpan ℝ h1_mem_C h0_mem_C
    obtain ⟨ε, hε_mem, hε_neg⟩ :=
      (((TauCeti.eventually_add_smul_mem_of_mem_intrinsicInterior h0_int hv).filter_mono
        nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := Iio (0 : ℝ)))).exists
    have hnonneg : 0 ≤ (0 + ε • toEuc1 1) 0 := hC_nonneg _ hε_mem
    change 0 ≤ 0 + ε * 1 at hnonneg; linarith [mem_Iio.mp hε_neg]
  have h0_bdry : (0 : EuclideanSpace ℝ (Fin 1)) ∈ relBoundary C :=
    mem_relBoundary_iff.mpr ⟨h0_mem_C, h0_not_int⟩
  have hhalf_int : toEuc1 (1 / 2 : ℝ) ∈ intrinsicInterior ℝ C := by
    refine interior_subset_intrinsicInterior (mem_interior.mpr
      ⟨{v | v 0 ∈ Set.Ioo (0 : ℝ) 1}, fun v ⟨hv0, hv1⟩ ↦ ?_,
        isOpen_Ioo.preimage (PiLp.continuous_apply 2 _ 0), by norm_num [toEuc1]⟩)
    rw [show v = (1 - v 0) • (0 : EuclideanSpace ℝ (Fin 1)) + (v 0) • toEuc1 1 by
      ext i; fin_cases i; simp [toEuc1]]
    exact (convex_convexHull ℝ (Set.range Φ)) h0_mem_C h1_mem_C (by linarith) hv0.le (by ring)
  let μ₀ : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)
  let μ : Measure (EuclideanSpace ℝ (Fin 1)) := μ₀.map toEuc1
  have hμ_prob : IsProbabilityMeasure μ :=
    ⟨by rw [Measure.map_apply continuous_toEuc1.measurable MeasurableSet.univ]; simp [μ₀]⟩
  let P : ProbabilityMeasure (EuclideanSpace ℝ (Fin 1)) := ⟨μ, hμ_prob⟩
  have hPX : P ∈ probSpace X := by
    rw [mem_probSpace_iff]; refine Measure.support_subset_of_isClosed hX_closed ?_
    rw [mem_ae_iff]; change μ Xᶜ = 0
    rw [Measure.map_apply continuous_toEuc1.measurable hX_closed.isOpen_compl.measurableSet,
      show toEuc1 ⁻¹' Xᶜ = (Set.Icc (0 : ℝ) 1)ᶜ by ext r; simp [X, toEuc1]]
    simp [μ₀]
  have hhalf_supp : toEuc1 (1 / 2 : ℝ) ∈ (P : Measure (EuclideanSpace ℝ (Fin 1))).support := by
    change toEuc1 (1 / 2 : ℝ) ∈ μ.support; rw [Measure.support_eq_forall_isOpen]
    intro U hU_mem hU_open
    rw [Measure.map_apply continuous_toEuc1.measurable hU_open.measurableSet,
      Measure.restrict_apply' measurableSet_Icc]
    exact (Filter.Eventually.volume_pos_of_nhds_real
      (((hU_open.preimage continuous_toEuc1).inter isOpen_Ioo).mem_nhds
        ⟨hU_mem, by norm_num⟩)).trans_le (measure_mono fun _ hr ↦ ⟨hr.1, Ioo_subset_Icc_self hr.2⟩)
  have hμ_single : ∀ r : ℝ, μ {toEuc1 r} = 0 := fun r ↦ by
    rw [Measure.map_apply continuous_toEuc1.measurable (measurableSet_singleton _),
      show toEuc1 ⁻¹' {toEuc1 r} = {r} by ext s; simp [injective_toEuc1.eq_iff]]
    exact nonpos_iff_eq_zero.mp ((Measure.restrict_apply_le _ {r}).trans_eq Real.volume_singleton)
  have hΦ_ae_zero : Φ =ᵐ[subMeasure X P] 0 := by
    rw [Filter.EventuallyEq, ae_iff]
    refine measure_mono_null (s := {x : X | ¬ Φ x = 0}) (t := ({xhalf} : Set X) ∪ {x1})
      (fun x hx ↦ ?_) (measure_union_null ?_ ?_)
    · by_cases h1 : x = xhalf
      · exact Or.inl h1
      · by_cases h2 : x = x1
        · exact Or.inr h2
        · exact False.elim (hx (by simp [Φ, h1, h2]))
    · rw [subMeasure_singleton hX_closed]; exact hμ_single (1 / 2 : ℝ)
    · rw [subMeasure_singleton hX_closed]; exact hμ_single 1
  have hP_phi : P ∈ probPhi X Φ := (mem_probPhi_iff_integrable hΦ_meas).mpr
    ⟨hPX, (integrable_zero X (EuclideanSpace ℝ (Fin 1)) (subMeasure X P)).congr hΦ_ae_zero.symm⟩
  have hexp : expectVec X P Φ = 0 := by
    rw [expectVec_apply, integral_congr_ae hΦ_ae_zero]; simp only [Pi.zero_apply, integral_zero]
  have hnot_bdry : ¬ ((P : Measure (EuclideanSpace ℝ (Fin 1))).support ⊆
      Subtype.val '' (Φ ⁻¹' relBoundary C)) := fun hsub ↦ by
    obtain ⟨x, hx_bdry, hx_eq⟩ := hsub hhalf_supp
    have hxx : x = xhalf := Subtype.ext hx_eq; subst hxx
    rw [mem_preimage, show Φ xhalf = toEuc1 (1 / 2 : ℝ) by simp [Φ], mem_relBoundary_iff] at hx_bdry
    exact hx_bdry.2 hhalf_int
  obtain ⟨_, _, hsub_bdry⟩ :=
    exists_supportingHyperplaneZero_disjoint_relint (convex_convexHull ℝ (Set.range Φ)) h0_bdry
  refine ⟨X, Φ, P, hX_closed, hΦ_meas, h0_bdry, hP_phi, hexp, fun hsub ↦ hnot_bdry
    (hsub.trans ?_), hnot_bdry⟩
  rintro _ ⟨x, hx, hxe⟩
  exact ⟨x, hsub_bdry ⟨subset_convexHull ℝ _ (mem_range_self x), hx⟩, hxe⟩

/-! ### Standard simplex relative interior, finite-domain measures, and subspace span -/

/-- The standard probability simplex `{v ∈ ℝᵈ | (∀ i, 0 ≤ v i) ∧ ∑ i, v i = 1}` in Euclidean
`d`-space. -/
def stdSimplexEuc (d : ℕ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {v | (∀ i, 0 ≤ v i) ∧ ∑ i, v i = 1}

theorem stdSimplexEuc_def (d : ℕ) :
    stdSimplexEuc d = {v : EuclideanSpace ℝ (Fin d) | (∀ i, 0 ≤ v i) ∧ ∑ i, v i = 1} := by
  rfl

@[simp, grind =]
theorem mem_stdSimplexEuc_iff {d : ℕ} {v : EuclideanSpace ℝ (Fin d)} :
    v ∈ stdSimplexEuc d ↔ (∀ i, 0 ≤ v i) ∧ ∑ i, v i = 1 := by
  rfl

/-- The relative interior of the standard simplex `stdSimplexEuc d` in `ℝᵈ` consists precisely of
those simplex vectors all of whose coordinates are strictly positive. -/
theorem lemma_relintsupp (d : ℕ) :
    intrinsicInterior ℝ (stdSimplexEuc d) =
      {v ∈ stdSimplexEuc d | ∀ i : Fin d, 0 < v i} := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · rw [show stdSimplexEuc 0 = ∅ by ext; simp, intrinsicInterior_empty]; ext; simp
  · let K : Set (EuclideanSpace ℝ (Fin d)) := {v | ∀ i : Fin d, 0 ≤ v i}
    let H : Set (EuclideanSpace ℝ (Fin d)) := {v | ∑ i : Fin d, v i = 1}
    have hK_conv : Convex ℝ K := fun _ hx _ hy _ _ ha hb _ i ↦
      add_nonneg (mul_nonneg ha (hx i)) (mul_nonneg hb (hy i))
    have hH_conv : Convex ℝ H := fun _ hx _ hy _ _ _ _ hab ↦ by
      simp only [H, mem_ofPred_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        Finset.sum_add_distrib, ← Finset.mul_sum]; rw [hx, hy, mul_one, mul_one, hab]
    have hK_aff : affineSpan ℝ K = ⊤ := by
      have h0K : (0 : EuclideanSpace ℝ (Fin d)) ∈ affineSpan ℝ K :=
        subset_affineSpan ℝ K fun _ ↦ le_rfl
      have hdir : (affineSpan ℝ K).direction = ⊤ := by
        rw [direction_affineSpan_eq_span_of_zero_mem h0K, eq_top_iff]; intro w _
        rw [show w = ∑ i : Fin d, w i • EuclideanSpace.single i (1 : ℝ) by
          ext j; simp [Pi.single_apply]]
        refine Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ?_)
        intro j; by_cases hji : j = i <;> simp [hji]
      ext w; simp only [AffineSubspace.mem_top, iff_true]
      simpa using AffineSubspace.vadd_mem_of_mem_direction
        (v := w -ᵥ (0 : EuclideanSpace ℝ (Fin d))) (by rw [hdir]; trivial) h0K
    have hK_int : intrinsicInterior ℝ K = {v | ∀ i : Fin d, 0 < v i} := by
      ext v; rw [TauCeti.mem_intrinsicInterior_iff_eventually, hK_aff]
      simp only [AffineSubspace.mem_top, true_and, forall_const, mem_ofPred_eq]
      refine ⟨fun hv i ↦ ?_, fun hv ↦ ?_⟩
      · have hcont : Continuous fun t : ℝ ↦ v - t • EuclideanSpace.single i (1 : ℝ) := by fun_prop
        have hev : ∀ᶠ t in 𝓝 (0 : ℝ), v - t • EuclideanSpace.single i (1 : ℝ) ∈ K := by
          simpa using (hcont.tendsto' 0 v (by simp)).eventually hv
        obtain ⟨t, htK, htpos⟩ :=
          ((hev.filter_mono nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))).exists
        have hti : 0 ≤ (v - t • EuclideanSpace.single i (1 : ℝ)) i := htK i
        rw [PiLp.sub_apply, PiLp.smul_apply,
          show (EuclideanSpace.single i (1 : ℝ) : EuclideanSpace ℝ (Fin d)) i = 1 by simp,
          smul_eq_mul, mul_one, sub_nonneg] at hti
        exact (mem_Ioi.mp htpos).trans_le hti
      · have hopen : IsOpen {y : EuclideanSpace ℝ (Fin d) | ∀ i : Fin d, 0 < y i} := by
          rw [show {y : EuclideanSpace ℝ (Fin d) | ∀ i : Fin d, 0 < y i} =
            ⋂ i : Fin d, {y | 0 < y i} by ext; simp]
          exact isOpen_iInter_of_finite fun i ↦ isOpen_Ioi.preimage (PiLp.continuous_apply 2 _ i)
        exact Filter.mem_of_superset (hopen.mem_nhds hv) fun _ hy i ↦ (hy i).le
    let u : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 fun _ : Fin d ↦ (d : ℝ)⁻¹
    have huH_mem : u ∈ H := by simp [H, u, (Nat.cast_ne_zero.mpr hd.ne' : (d : ℝ) ≠ 0)]
    have hH_aff : (affineSpan ℝ H : Set (EuclideanSpace ℝ (Fin d))) = H := by
      refine Subset.antisymm (fun v hv ↦ ?_) (subset_affineSpan ℝ H)
      have hdir : v - u ∈ vectorSpan ℝ H := by
        rw [← direction_affineSpan]
        exact AffineSubspace.vsub_mem_direction hv (subset_affineSpan ℝ H huH_mem)
      rw [vectorSpan_def] at hdir
      have hzero : ∑ i : Fin d, (v - u) i = 0 :=
        Submodule.span_induction (p := fun w _ ↦ ∑ i : Fin d, w i = 0)
          (by rintro _ ⟨x, hx, y, hy, rfl⟩; change ∑ i, (x i - y i) = 0
              rw [Finset.sum_sub_distrib, hx, hy, sub_self])
          (by simp) (fun _ _ _ _ hx hy ↦ by simp [Finset.sum_add_distrib, hx, hy])
          (fun _ _ _ hx ↦ by simp [← Finset.mul_sum, hx]) hdir
      change ∑ i : Fin d, v i = 1
      rw [show ∑ i : Fin d, v i = ∑ i : Fin d, (v - u) i + ∑ i : Fin d, u i by simp, hzero,
        zero_add]
      exact huH_mem
    have hH_int : intrinsicInterior ℝ H = H := by
      ext v; rw [TauCeti.mem_intrinsicInterior_iff_eventually]
      change (v ∈ (affineSpan ℝ H : Set _) ∧
        ∀ᶠ y in 𝓝 v, y ∈ (affineSpan ℝ H : Set _) → y ∈ H) ↔ v ∈ H
      rw [hH_aff]; exact ⟨fun h ↦ h.1, fun hv ↦ ⟨hv, Eventually.of_forall fun _ hy ↦ hy⟩⟩
    have huK : u ∈ intrinsicInterior ℝ K := by rw [hK_int]; intro _; simp [u, Nat.cast_pos.mpr hd]
    rw [show stdSimplexEuc d = K ∩ H by ext v; simp [K, H],
      TauCeti.intrinsicInterior_inter hK_conv hH_conv ⟨u, huK, hH_int.symm ▸ huH_mem⟩,
      hK_int, hH_int]
    ext v; simp only [mem_inter_iff, mem_ofPred_eq, K, H]
    exact ⟨fun ⟨hpos, hsum⟩ ↦ ⟨⟨fun i ↦ (hpos i).le, hsum⟩, hpos⟩,
      fun ⟨⟨_, hsum⟩, hpos⟩ ↦ ⟨hpos, hsum⟩⟩

/-- Probability-weight vector in `ℝᵈ` associated with a Borel probability measure `P` along an
enumeration `e : X ≃ Fin d` of a finite domain `X ⊆ ℝⁿ`. -/
noncomputable def probToSimplex {n d : ℕ} {X : Set (EuclideanSpace ℝ (Fin n))}
    (e : X ≃ Fin d) (P : ProbabilityMeasure (EuclideanSpace ℝ (Fin n))) :
    EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun i ↦ ((P : Measure (EuclideanSpace ℝ (Fin n))) {(e.symm i).1}).toReal

theorem probToSimplex_def {n d : ℕ} {X : Set (EuclideanSpace ℝ (Fin n))}
    (e : X ≃ Fin d) (P : ProbabilityMeasure (EuclideanSpace ℝ (Fin n))) :
    probToSimplex e P =
      WithLp.toLp 2 fun i ↦
        ((P : Measure (EuclideanSpace ℝ (Fin n))) {(e.symm i).1}).toReal := by
  rfl

@[simp, grind =]
theorem probToSimplex_apply {n d : ℕ} {X : Set (EuclideanSpace ℝ (Fin n))}
    (e : X ≃ Fin d) (P : ProbabilityMeasure (EuclideanSpace ℝ (Fin n))) (i : Fin d) :
    probToSimplex e P i =
      ((P : Measure (EuclideanSpace ℝ (Fin n))) {(e.symm i).1}).toReal := by
  rfl

/-- For a finite subset `X ⊆ ℝⁿ` enumerated by `e : X ≃ Fin d` and any `P ∈ 𝒫_X`,
`probToSimplex e P` belongs to `stdSimplexEuc d`, and lies in
`intrinsicInterior ℝ (stdSimplexEuc d)` if and only if `X` is non-empty (`1 ≤ d`) and
`supp P = X`. -/
theorem probToSimplex_mem_intrinsicInterior_iff {n d : ℕ} {X : Set (EuclideanSpace ℝ (Fin n))}
    (e : X ≃ Fin d) {P : ProbabilityMeasure (EuclideanSpace ℝ (Fin n))} (hP : P ∈ probSpace X) :
    probToSimplex e P ∈ stdSimplexEuc d ∧
      (probToSimplex e P ∈ intrinsicInterior ℝ (stdSimplexEuc d) ↔
        1 ≤ d ∧ (P : Measure (EuclideanSpace ℝ (Fin n))).support = X) := by
  classical
  let μP : Measure (EuclideanSpace ℝ (Fin n)) := P
  let s : Finset (EuclideanSpace ℝ (Fin n)) := Finset.univ.image fun i : Fin d ↦ (e.symm i).1
  have hs_coe : (s : Set (EuclideanSpace ℝ (Fin n))) = X := by
    ext z; simp only [s, Finset.coe_image, Finset.coe_univ, image_univ, mem_range]
    exact ⟨fun ⟨i, hi⟩ ↦ hi ▸ (e.symm i).2, fun hz ↦ ⟨e ⟨z, hz⟩, by simp⟩⟩
  have hae_s : ∀ᵐ z ∂μP, z ∈ s := by
    rw [ae_iff, show {z | z ∉ s} = Xᶜ by ext z; simp [← hs_coe]]
    exact measure_compl_eq_zero_of_mem_probSpace hP
  have hP_decomp : μP = ∑ i : Fin d, (μP {(e.symm i).1}) • Measure.dirac (e.symm i).1 := by
    have h1 := Measure.ae_mem_finset_iff.mp hae_s
    have hinj : Function.Injective fun i : Fin d ↦ (e.symm i).1 :=
      Subtype.val_injective.comp e.symm.injective
    dsimp only [s] at h1; rwa [Finset.sum_image fun _ _ _ _ h ↦ hinj h] at h1
  have hsum_one : ∑ i : Fin d, probToSimplex e P i = 1 := by
    have huniv : μP Set.univ = 1 := measure_univ
    conv_lhs at huniv => rw [hP_decomp]
    rw [finset_sum_measure_apply] at huniv
    simp only [smul_apply, Measure.dirac_apply' _ MeasurableSet.univ, indicator_univ, Pi.one_apply,
      smul_eq_mul, mul_one] at huniv
    have htoReal := congr_arg ENNReal.toReal huniv
    rwa [ENNReal.toReal_sum fun _ _ ↦ measure_ne_top _ _, ENNReal.toReal_one] at htoReal
  have hmem_simp : probToSimplex e P ∈ stdSimplexEuc d :=
    ⟨fun _ ↦ ENNReal.toReal_nonneg, hsum_one⟩
  refine ⟨hmem_simp, ?_⟩
  rw [lemma_relintsupp]; simp only [mem_ofPred_eq, hmem_simp, true_and]
  refine ⟨fun hpos ↦ ?_, fun ⟨_, hsupp_eq⟩ i ↦ ?_⟩
  · have hd : 1 ≤ d := by
      by_contra hd0; have hd_eq : d = 0 := by omega
      subst hd_eq; simp at hsum_one
    refine ⟨hd, Subset.antisymm (mem_probSpace_iff.mp hP) fun z hz ↦ ?_⟩
    have hi_pos : 0 < (μP {z}).toReal := by simpa [probToSimplex_apply, μP] using hpos (e ⟨z, hz⟩)
    have hmeas_pos : 0 < μP {z} := pos_iff_ne_zero.mpr fun h0 ↦ by simp [h0] at hi_pos
    exact (Measure.mem_support_iff_forall _).mpr fun U hU ↦
      hmeas_pos.trans_le (measure_mono (singleton_subset_iff.mpr (mem_of_mem_nhds hU)))
  · have hopen : IsOpen ({(e.symm i).1} ∪ Xᶜ) := by
      rw [show ({(e.symm i).1} ∪ Xᶜ) = (X \ {(e.symm i).1})ᶜ by
        ext z; simp only [mem_union, Set.mem_singleton_iff, mem_compl_iff, Set.mem_sdiff]; tauto]
      exact (hs_coe ▸ s.finite_toSet).sdiff.isClosed.isOpen_compl
    have hpos_open : 0 < μP ({(e.symm i).1} ∪ Xᶜ) :=
      (Measure.mem_support_iff_forall _).mp (hsupp_eq ▸ (e.symm i).2) _
        (hopen.mem_nhds (Or.inl rfl))
    have hle := measure_union_le (μ := μP) {(e.symm i).1} Xᶜ
    rw [measure_compl_eq_zero_of_mem_probSpace hP, add_zero] at hle
    exact ENNReal.toReal_pos (hpos_open.trans_le hle).ne' (measure_ne_top _ _)

/-- If a linear subspace `V ⊆ ℝᵈ` meets the relative interior of the standard simplex
`stdSimplexEuc d`, then the linear span of `V ∩ stdSimplexEuc d` equals `V`. -/
theorem lemma_span {d : ℕ} (V : Submodule ℝ (EuclideanSpace ℝ (Fin d)))
    (hV : ((V : Set (EuclideanSpace ℝ (Fin d))) ∩
      intrinsicInterior ℝ (stdSimplexEuc d)).Nonempty) :
    Submodule.span ℝ ((V : Set (EuclideanSpace ℝ (Fin d))) ∩ stdSimplexEuc d) = V := by
  apply le_antisymm (Submodule.span_le.mpr inter_subset_left)
  obtain ⟨v, hvV, hv_int⟩ := hV; rw [lemma_relintsupp] at hv_int
  rcases hv_int with ⟨⟨_, hv_sum⟩, hv_pos⟩
  have hv_mem : v ∈ Submodule.span ℝ ((V : Set (EuclideanSpace ℝ (Fin d))) ∩ stdSimplexEuc d) :=
    Submodule.subset_span ⟨hvV, fun i ↦ (hv_pos i).le, hv_sum⟩
  intro w hwV
  let s : ℝ := ∑ i : Fin d, w i
  let u : EuclideanSpace ℝ (Fin d) := w - s • v
  have huV : u ∈ V := V.sub_mem hwV (V.smul_mem s hvV)
  have hu_sum : ∑ i : Fin d, u i = 0 := by
    simp only [u, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, Finset.sum_sub_distrib,
      ← Finset.mul_sum, hv_sum, mul_one]; exact sub_self s
  have hev : ∀ᶠ ε in 𝓝 (0 : ℝ), ∀ i : Fin d, 0 ≤ v i + ε * u i := eventually_all.mpr fun i ↦ by
    have hcont : Continuous fun ε : ℝ ↦ v i + ε * u i := by fun_prop
    exact Filter.mem_of_superset (hcont.continuousAt.preimage_mem_nhds
      (isOpen_Ioi.mem_nhds (by simpa using hv_pos i))) fun _ hε ↦ (mem_Ioi.mp hε).le
  obtain ⟨ε, hε_nonneg, hε_pos⟩ :=
    ((hev.filter_mono nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))).exists
  replace hε_pos : 0 < ε := mem_Ioi.mp hε_pos
  have hvε_mem : v + ε • u ∈
      Submodule.span ℝ ((V : Set (EuclideanSpace ℝ (Fin d))) ∩ stdSimplexEuc d) :=
    Submodule.subset_span ⟨V.add_mem hvV (V.smul_mem ε huV), fun i ↦ by simpa using hε_nonneg i, by
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
        ← Finset.mul_sum, hv_sum, hu_sum, mul_zero, add_zero]⟩
  have hεu_mem : ε • u ∈
      Submodule.span ℝ ((V : Set (EuclideanSpace ℝ (Fin d))) ∩ stdSimplexEuc d) := by
    rw [show ε • u = (v + ε • u) - v by abel]; exact Submodule.sub_mem _ hvε_mem hv_mem
  have hu_mem : u ∈ Submodule.span ℝ ((V : Set (EuclideanSpace ℝ (Fin d))) ∩ stdSimplexEuc d) := by
    rw [show u = ε⁻¹ • (ε • u) by rw [inv_smul_smul₀ hε_pos.ne']]
    exact Submodule.smul_mem _ _ hεu_mem
  rw [show w = u + s • v by simp [u]]
  exact Submodule.add_mem _ hu_mem (Submodule.smul_mem _ s hv_mem)

end Papers.arxiv_2412_21125
