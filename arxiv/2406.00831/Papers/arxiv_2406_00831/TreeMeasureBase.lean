module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sayar Karmakar, Moumanti Podder, Souvik
   Roy, Soumyarup Sadhukhan, "Percolation games on rooted, edge-weighted random trees",
   arXiv:2406.00831, https://arxiv.org/abs/2406.00831v2. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.BranchingProcess.TreeMeasure

/-!
# Edge-Weighted Galton–Watson Tree Measures and Root-Weight Erasure

This module constructs the `{-1, 0, 1}`-valued edge-weight distribution, the homogeneous
edge-weighted Galton–Watson tree measure on `(List ℕ → ℕ) × (List ℕ → ℤ)`, subtree shifts,
root-weight erasure, and the `RootWeightInvariant` invariance API corresponding to Sections 3.2
and 6.2 of `arXiv:2406.00831v2`.

Because the root word `[]` carries no parent edge in a rooted tree, `shiftSubtree [k] t` places the
parent edge weight `t.2 [k]` at the unused dummy root coordinate `[]`. Defining `eraseRootWeight`
and `RootWeightInvariant` isolates genuine independence in downstream disintegration and one-step
recurrences.

## Main declarations

- `Papers.arxiv_2406_00831.edgeWeightMeasure`: `{-1, 0, 1}`-supported edge-weight measure.
- `Papers.arxiv_2406_00831.isProbabilityMeasure_edgeWeightMeasure`,
  `Papers.arxiv_2406_00831.ae_edgeWeightMeasure_mem_neg_one_zero_one`: probability-measure
  lemma and `{-1, 0, 1}` support characterization.
- `Papers.arxiv_2406_00831.gwEdgeWeightedMeasure`,
  `Papers.arxiv_2406_00831.isProbabilityMeasure_gwEdgeWeightedMeasure`,
  `Papers.arxiv_2406_00831.ae_gwEdgeWeightedMeasure_weights`: product Galton–Watson tree and
  i.i.d. edge-weight measure on `(List ℕ → ℕ) × (List ℕ → ℤ)`.
- `Papers.arxiv_2406_00831.shiftSubtree`, `Papers.arxiv_2406_00831.eraseRootWeight`,
  `Papers.arxiv_2406_00831.RootWeightInvariant`,
  `Papers.arxiv_2406_00831.gwEdgeWeightedMeasure_map_eraseRootWeight`: subtree shift,
  root-weight erasure, and pushforward invariance.

## Source correspondence

- `arXiv:2406.00831v2`, Section 3.2: `edgeWeightMeasure`, `gwEdgeWeightedMeasure`,
  `isProbabilityMeasure_gwEdgeWeightedMeasure`.
- `arXiv:2406.00831v2`, Section 6.2: `shiftSubtree`, `eraseRootWeight`, `RootWeightInvariant`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal MeasureTheory Topology

namespace Papers.arxiv_2406_00831

/-! ### 1. Edge-weight measure and edge-weighted Galton–Watson measure -/

section EdgeWeightedMeasure

/-- Probability measure on `ℤ` assigning weights `pm1`, `p0`, and `p1` to `-1`, `0`, and `1`
respectively. -/
def edgeWeightMeasure (pm1 p0 p1 : ℝ) : Measure ℤ :=
  ENNReal.ofReal pm1 • Measure.dirac (-1) +
    ENNReal.ofReal p0 • Measure.dirac 0 +
    ENNReal.ofReal p1 • Measure.dirac 1

/-- Definitional unfolding of `edgeWeightMeasure`. -/
theorem edgeWeightMeasure_def (pm1 p0 p1 : ℝ) :
    edgeWeightMeasure pm1 p0 p1 =
      ENNReal.ofReal pm1 • Measure.dirac (-1) +
        ENNReal.ofReal p0 • Measure.dirac 0 +
        ENNReal.ofReal p1 • Measure.dirac 1 := by rfl

/-- Evaluation of `edgeWeightMeasure` on an arbitrary set `s : Set ℤ`. -/
theorem edgeWeightMeasure_apply (pm1 p0 p1 : ℝ) (s : Set ℤ) :
    edgeWeightMeasure pm1 p0 p1 s =
      ENNReal.ofReal pm1 * s.indicator 1 (-1) +
        ENNReal.ofReal p0 * s.indicator 1 0 +
        ENNReal.ofReal p1 * s.indicator 1 1 := by
  simp [edgeWeightMeasure_def]

/-- When `pm1, p0, p1 ≥ 0` sum to `1`, `edgeWeightMeasure pm1 p0 p1` is a probability measure. -/
theorem isProbabilityMeasure_edgeWeightMeasure {pm1 p0 p1 : ℝ}
    (hpm1 : 0 ≤ pm1) (hp0 : 0 ≤ p0) (hp1 : 0 ≤ p1) (hsum : pm1 + p0 + p1 = 1) :
    IsProbabilityMeasure (edgeWeightMeasure pm1 p0 p1) := by
  refine ⟨?_⟩
  simp only [edgeWeightMeasure_apply, Set.indicator_univ, Pi.one_apply, mul_one]
  rw [← ENNReal.ofReal_add hpm1 hp0, ← ENNReal.ofReal_add (add_nonneg hpm1 hp0) hp1, hsum,
    ENNReal.ofReal_one]

/-- Measure of `{-1}` under `edgeWeightMeasure`. -/
@[simp, grind =]
theorem edgeWeightMeasure_singleton_neg_one (pm1 p0 p1 : ℝ) :
    edgeWeightMeasure pm1 p0 p1 {-1} = ENNReal.ofReal pm1 := by
  simp [edgeWeightMeasure_apply]

/-- Measure of `{0}` under `edgeWeightMeasure`. -/
@[simp, grind =]
theorem edgeWeightMeasure_singleton_zero (pm1 p0 p1 : ℝ) :
    edgeWeightMeasure pm1 p0 p1 {0} = ENNReal.ofReal p0 := by
  simp [edgeWeightMeasure_apply]

/-- Measure of `{1}` under `edgeWeightMeasure`. -/
@[simp, grind =]
theorem edgeWeightMeasure_singleton_pos_one (pm1 p0 p1 : ℝ) :
    edgeWeightMeasure pm1 p0 p1 {1} = ENNReal.ofReal p1 := by
  simp [edgeWeightMeasure_apply]

/-- Real measure of `{-1}` under `edgeWeightMeasure` for `0 ≤ pm1`. -/
@[simp, grind =]
theorem edgeWeightMeasure_real_neg_one {pm1 p0 p1 : ℝ} (hpm1 : 0 ≤ pm1) :
    (edgeWeightMeasure pm1 p0 p1).real {-1} = pm1 := by
  simp [Measure.real, ENNReal.toReal_ofReal hpm1]

/-- Real measure of `{0}` under `edgeWeightMeasure` for `0 ≤ p0`. -/
@[simp, grind =]
theorem edgeWeightMeasure_real_zero {pm1 p0 p1 : ℝ} (hp0 : 0 ≤ p0) :
    (edgeWeightMeasure pm1 p0 p1).real {0} = p0 := by
  simp [Measure.real, ENNReal.toReal_ofReal hp0]

/-- Real measure of `{1}` under `edgeWeightMeasure` for `0 ≤ p1`. -/
@[simp, grind =]
theorem edgeWeightMeasure_real_pos_one {pm1 p0 p1 : ℝ} (hp1 : 0 ≤ p1) :
    (edgeWeightMeasure pm1 p0 p1).real {1} = p1 := by
  simp [Measure.real, ENNReal.toReal_ofReal hp1]

/-- Real measure of `{-1, 0}` under `edgeWeightMeasure`. -/
theorem edgeWeightMeasure_real_neg_one_zero {pm1 p0 p1 : ℝ} (hpm1 : 0 ≤ pm1) (hp0 : 0 ≤ p0) :
    (edgeWeightMeasure pm1 p0 p1).real {-1, 0} = pm1 + p0 := by
  rw [← Set.singleton_union,
    measureReal_union (Set.disjoint_singleton.mpr (by decide)) (measurableSet_singleton 0)
      (by simp) (by simp),
    edgeWeightMeasure_real_neg_one hpm1, edgeWeightMeasure_real_zero hp0]

/-- Real measure of `{0, 1}` under `edgeWeightMeasure`. -/
theorem edgeWeightMeasure_real_zero_pos_one {pm1 p0 p1 : ℝ} (hp0 : 0 ≤ p0) (hp1 : 0 ≤ p1) :
    (edgeWeightMeasure pm1 p0 p1).real {0, 1} = p0 + p1 := by
  rw [← Set.singleton_union,
    measureReal_union (Set.disjoint_singleton.mpr (by decide)) (measurableSet_singleton 1)
      (by simp) (by simp),
    edgeWeightMeasure_real_zero hp0, edgeWeightMeasure_real_pos_one hp1]

/-- Every weight drawn from `edgeWeightMeasure pm1 p0 p1` lies in `{-1, 0, 1}` almost surely. -/
theorem ae_edgeWeightMeasure_mem_neg_one_zero_one (pm1 p0 p1 : ℝ) :
    ∀ᵐ w ∂edgeWeightMeasure pm1 p0 p1, w ∈ ({-1, 0, 1} : Set ℤ) := by
  rw [ae_iff]
  simp [edgeWeightMeasure_apply]

/-- Edge-weighted Galton–Watson product probability measure on `(List ℕ → ℕ) × (List ℕ → ℤ)` with
offspring distribution `χ` and i.i.d. edge weights distributed as `edgeWeightMeasure pm1 p0 p1`. -/
def gwEdgeWeightedMeasure (χ : Measure ℕ) (pm1 p0 p1 : ℝ) :
    Measure ((List ℕ → ℕ) × (List ℕ → ℤ)) :=
  (ProbabilityTheory.gwTreeMeasure χ).prod
    (Measure.infinitePi (fun _ : List ℕ ↦ edgeWeightMeasure pm1 p0 p1))

/-- Definitional unfolding of `gwEdgeWeightedMeasure`. -/
theorem gwEdgeWeightedMeasure_def (χ : Measure ℕ) (pm1 p0 p1 : ℝ) :
    gwEdgeWeightedMeasure χ pm1 p0 p1 =
      (ProbabilityTheory.gwTreeMeasure χ).prod
        (Measure.infinitePi (fun _ : List ℕ ↦ edgeWeightMeasure pm1 p0 p1)) := by rfl

/-- When `χ` is a probability measure and `pm1, p0, p1 ≥ 0` sum to `1`,
`gwEdgeWeightedMeasure χ pm1 p0 p1` is a probability measure. -/
theorem isProbabilityMeasure_gwEdgeWeightedMeasure (χ : Measure ℕ) [IsProbabilityMeasure χ]
    {pm1 p0 p1 : ℝ} (hpm1 : 0 ≤ pm1) (hp0 : 0 ≤ p0) (hp1 : 0 ≤ p1) (hsum : pm1 + p0 + p1 = 1) :
    IsProbabilityMeasure (gwEdgeWeightedMeasure χ pm1 p0 p1) := by
  have := isProbabilityMeasure_edgeWeightMeasure hpm1 hp0 hp1 hsum
  rw [gwEdgeWeightedMeasure_def]
  infer_instance

/-- Under `gwEdgeWeightedMeasure`, almost every tree assigns weights in `{-1, 0, 1}` to all
Ulam–Harris words. -/
theorem ae_gwEdgeWeightedMeasure_weights (χ : Measure ℕ) [IsProbabilityMeasure χ]
    {pm1 p0 p1 : ℝ} (hpm1 : 0 ≤ pm1) (hp0 : 0 ≤ p0) (hp1 : 0 ≤ p1) (hsum : pm1 + p0 + p1 = 1) :
    ∀ᵐ t ∂gwEdgeWeightedMeasure χ pm1 p0 p1, ∀ u : List ℕ, t.2 u ∈ ({-1, 0, 1} : Set ℤ) := by
  have := isProbabilityMeasure_edgeWeightMeasure hpm1 hp0 hp1 hsum
  rw [ae_all_iff]
  intro u
  have hmap : MeasurePreserving (fun t : (List ℕ → ℕ) × (List ℕ → ℤ) ↦ t.2 u)
      (gwEdgeWeightedMeasure χ pm1 p0 p1) (edgeWeightMeasure pm1 p0 p1) := by
    rw [gwEdgeWeightedMeasure_def]
    exact (measurePreserving_eval_infinitePi
      (fun _ : List ℕ ↦ edgeWeightMeasure pm1 p0 p1) u).comp measurePreserving_snd
  exact hmap.quasiMeasurePreserving.ae (ae_edgeWeightMeasure_mem_neg_one_zero_one pm1 p0 p1)

end EdgeWeightedMeasure

/-! ### 2. Subtree shifts, root-weight erasure, and root-weight invariance -/

section SubtreeShiftsAndErasure

/-- Subtree shift of an edge-weighted Ulam–Harris tree `t = (ω, w)` at vertex `v : List ℕ`,
shifting both the offspring configuration and the weight assignment by left-concatenation with
`v`. -/
def shiftSubtree (v : List ℕ) (t : (List ℕ → ℕ) × (List ℕ → ℤ)) :
    (List ℕ → ℕ) × (List ℕ → ℤ) :=
  (ProbabilityTheory.ulamHarrisShift v t.1, fun u ↦ t.2 (v ++ u))

/-- Definitional unfolding of `shiftSubtree`. -/
theorem shiftSubtree_def (v : List ℕ) (t : (List ℕ → ℕ) × (List ℕ → ℤ)) :
    shiftSubtree v t = (ProbabilityTheory.ulamHarrisShift v t.1, fun u ↦ t.2 (v ++ u)) := by rfl

/-- First coordinate of `shiftSubtree v t`. -/
@[simp, grind =]
theorem shiftSubtree_apply_fst (v : List ℕ) (t : (List ℕ → ℕ) × (List ℕ → ℤ)) :
    (shiftSubtree v t).1 = ProbabilityTheory.ulamHarrisShift v t.1 := by rfl

/-- Second coordinate of `shiftSubtree v t`. -/
@[simp, grind =]
theorem shiftSubtree_apply_snd (v : List ℕ) (t : (List ℕ → ℕ) × (List ℕ → ℤ)) (u : List ℕ) :
    (shiftSubtree v t).2 u = t.2 (v ++ u) := by rfl

/-- Shifting at the root `[]` is the identity. -/
@[simp, grind =]
theorem shiftSubtree_nil (t : (List ℕ → ℕ) × (List ℕ → ℤ)) :
    shiftSubtree [] t = t := by
  ext <;> simp [shiftSubtree_def]

/-- Composition law for `shiftSubtree`. -/
@[simp, grind =]
theorem shiftSubtree_append (v w : List ℕ) (t : (List ℕ → ℕ) × (List ℕ → ℤ)) :
    shiftSubtree (v ++ w) t = shiftSubtree w (shiftSubtree v t) := by
  ext <;> simp [shiftSubtree_def, List.append_assoc]

/-- Measurability of `shiftSubtree v`. -/
@[fun_prop]
theorem measurable_shiftSubtree (v : List ℕ) : Measurable (shiftSubtree v) :=
  ((measurable_ulamHarrisShift v).comp measurable_fst).prodMk
    (measurable_pi_iff.mpr fun u ↦ (measurable_pi_apply (v ++ u)).comp measurable_snd)

/-- Sets the unused root weight coordinate `t.2 []` to `0`, leaving all non-root coordinates
`t.2 u` (`u ≠ []`) and the offspring tree `t.1` unchanged. -/
def eraseRootWeight (t : (List ℕ → ℕ) × (List ℕ → ℤ)) : (List ℕ → ℕ) × (List ℕ → ℤ) :=
  (t.1, fun u ↦ if u = [] then 0 else t.2 u)

/-- Definitional unfolding of `eraseRootWeight`. -/
theorem eraseRootWeight_def (t : (List ℕ → ℕ) × (List ℕ → ℤ)) :
    eraseRootWeight t = (t.1, fun u ↦ if u = [] then 0 else t.2 u) := by rfl

/-- `eraseRootWeight` preserves the offspring configuration `t.1`. -/
@[simp, grind =]
theorem eraseRootWeight_fst (t : (List ℕ → ℕ) × (List ℕ → ℤ)) :
    (eraseRootWeight t).1 = t.1 := by rfl

/-- `eraseRootWeight` sets the root weight coordinate `[]` to `0`. -/
@[simp, grind =]
theorem eraseRootWeight_snd_nil (t : (List ℕ → ℕ) × (List ℕ → ℤ)) :
    (eraseRootWeight t).2 [] = 0 := by rfl

/-- `eraseRootWeight` preserves the weight coordinate at every non-root word `u ≠ []`. -/
@[simp, grind =]
theorem eraseRootWeight_snd_of_ne_nil (t : (List ℕ → ℕ) × (List ℕ → ℤ)) {u : List ℕ}
    (hu : u ≠ []) : (eraseRootWeight t).2 u = t.2 u :=
  ite_eq_right_iff.mpr fun h ↦ False.elim (hu h)

/-- `eraseRootWeight` is idempotent. -/
@[simp, grind =]
theorem eraseRootWeight_idem (t : (List ℕ → ℕ) × (List ℕ → ℤ)) :
    eraseRootWeight (eraseRootWeight t) = eraseRootWeight t := by
  ext u
  · rfl
  · simp only [eraseRootWeight_def]
    by_cases hu : u = [] <;> simp [hu]

/-- Measurability of `eraseRootWeight`. -/
@[fun_prop]
theorem measurable_eraseRootWeight : Measurable eraseRootWeight :=
  measurable_fst.prodMk (measurable_pi_iff.mpr fun u ↦ by
    by_cases hu : u = []
    · simp only [hu, ↓reduceIte]; exact measurable_const
    · simp only [hu, ↓reduceIte]; exact (measurable_pi_apply u).comp measurable_snd)

/-- Predicate stating that a set of edge-weighted trees does not depend on the unused root
weight coordinate `t.2 []`. -/
@[expose] def RootWeightInvariant (S : Set ((List ℕ → ℕ) × (List ℕ → ℤ))) : Prop :=
  ∀ t : (List ℕ → ℕ) × (List ℕ → ℤ), t ∈ S ↔ eraseRootWeight t ∈ S

/-- Definitional unfolding of `RootWeightInvariant`. -/
theorem rootWeightInvariant_def (S : Set ((List ℕ → ℕ) × (List ℕ → ℤ))) :
    RootWeightInvariant S ↔
      ∀ t : (List ℕ → ℕ) × (List ℕ → ℤ), t ∈ S ↔ eraseRootWeight t ∈ S := by exact Iff.rfl

/-- Characterization of `RootWeightInvariant` by agreement off `[]`. -/
theorem rootWeightInvariant_iff {S : Set ((List ℕ → ℕ) × (List ℕ → ℤ))} :
    RootWeightInvariant S ↔
      ∀ ⦃t₁ t₂ : (List ℕ → ℕ) × (List ℕ → ℤ)⦄,
        t₁.1 = t₂.1 → (∀ u : List ℕ, u ≠ [] → t₁.2 u = t₂.2 u) → (t₁ ∈ S ↔ t₂ ∈ S) := by
  refine ⟨fun hS t₁ t₂ h1 h2 ↦ ?_,
    fun h t ↦ h rfl fun _ hu ↦ (ite_eq_right_iff.mpr fun h0 ↦ False.elim (hu h0)).symm⟩
  have heq : eraseRootWeight t₁ = eraseRootWeight t₂ := by
    ext u
    · exact congrFun h1 u
    · simp only [eraseRootWeight_def]
      split_ifs with hu
      · rfl
      · exact h2 u hu
  rw [hS t₁, hS t₂, heq]

/-- The empty set is `RootWeightInvariant`. -/
theorem rootWeightInvariant_empty :
    RootWeightInvariant (∅ : Set ((List ℕ → ℕ) × (List ℕ → ℤ))) :=
  fun _ ↦ Iff.rfl

/-- The universal set is `RootWeightInvariant`. -/
theorem rootWeightInvariant_univ :
    RootWeightInvariant (Set.univ : Set ((List ℕ → ℕ) × (List ℕ → ℤ))) :=
  fun _ ↦ Iff.rfl

/-- `RootWeightInvariant` is closed under complements. -/
theorem RootWeightInvariant.compl {S : Set ((List ℕ → ℕ) × (List ℕ → ℤ))}
    (hS : RootWeightInvariant S) : RootWeightInvariant Sᶜ :=
  fun t ↦ not_congr (hS t)

/-- `RootWeightInvariant` is closed under intersections. -/
theorem RootWeightInvariant.inter {S₁ S₂ : Set ((List ℕ → ℕ) × (List ℕ → ℤ))}
    (h₁ : RootWeightInvariant S₁) (h₂ : RootWeightInvariant S₂) :
    RootWeightInvariant (S₁ ∩ S₂) :=
  fun t ↦ and_congr (h₁ t) (h₂ t)

/-- `RootWeightInvariant` is closed under unions. -/
theorem RootWeightInvariant.union {S₁ S₂ : Set ((List ℕ → ℕ) × (List ℕ → ℤ))}
    (h₁ : RootWeightInvariant S₁) (h₂ : RootWeightInvariant S₂) :
    RootWeightInvariant (S₁ ∪ S₂) :=
  fun t ↦ or_congr (h₁ t) (h₂ t)

/-- `RootWeightInvariant` is closed under set differences. -/
theorem RootWeightInvariant.sdiff {S₁ S₂ : Set ((List ℕ → ℕ) × (List ℕ → ℤ))}
    (h₁ : RootWeightInvariant S₁) (h₂ : RootWeightInvariant S₂) :
    RootWeightInvariant (S₁ \ S₂) :=
  h₁.inter h₂.compl

/-- `RootWeightInvariant` is closed under indexed intersections. -/
theorem RootWeightInvariant.iInter {ι : Type*}
    {S : ι → Set ((List ℕ → ℕ) × (List ℕ → ℤ))} (hS : ∀ i, RootWeightInvariant (S i)) :
    RootWeightInvariant (⋂ i, S i) :=
  fun t ↦ by simp only [Set.mem_iInter]; exact forall_congr' fun i ↦ hS i t

/-- `RootWeightInvariant` is closed under indexed unions. -/
theorem RootWeightInvariant.iUnion {ι : Type*}
    {S : ι → Set ((List ℕ → ℕ) × (List ℕ → ℤ))} (hS : ∀ i, RootWeightInvariant (S i)) :
    RootWeightInvariant (⋃ i, S i) :=
  fun t ↦ by simp only [Set.mem_iUnion]; exact exists_congr fun i ↦ hS i t

/-- Shifting at any non-empty word `v ≠ []` annihilates `eraseRootWeight`. -/
@[simp, grind =]
theorem shiftSubtree_eraseRootWeight_of_ne_nil {v : List ℕ} (hv : v ≠ [])
    (t : (List ℕ → ℕ) × (List ℕ → ℤ)) :
    shiftSubtree v (eraseRootWeight t) = shiftSubtree v t := by
  ext u
  · rfl
  · have hne : v ++ u ≠ [] := List.append_ne_nil_of_left_ne_nil hv u
    simp [shiftSubtree_def, hne]

/-- The pushforward of `gwEdgeWeightedMeasure` under `eraseRootWeight` replaces the edge-weight
law at `[]` by `Measure.dirac 0` while preserving all non-root coordinates. -/
theorem gwEdgeWeightedMeasure_map_eraseRootWeight (χ : Measure ℕ)
    {pm1 p0 p1 : ℝ} (hpm1 : 0 ≤ pm1) (hp0 : 0 ≤ p0) (hp1 : 0 ≤ p1) (hsum : pm1 + p0 + p1 = 1) :
    (gwEdgeWeightedMeasure χ pm1 p0 p1).map eraseRootWeight =
      (ProbabilityTheory.gwTreeMeasure χ).prod
        (Measure.infinitePi (fun u : List ℕ ↦
          if u = [] then Measure.dirac 0 else edgeWeightMeasure pm1 p0 p1)) := by
  have := isProbabilityMeasure_edgeWeightMeasure hpm1 hp0 hp1 hsum
  let f : (List ℕ → ℤ) → (List ℕ → ℤ) := fun w u ↦ if u = [] then 0 else w u
  have hf : Measurable f := measurable_pi_iff.mpr fun u ↦ by
    by_cases hu : u = []
    · simp only [f, hu, ↓reduceIte]; exact measurable_const
    · simp only [f, hu, ↓reduceIte]; exact measurable_pi_apply u
  have herase : eraseRootWeight = Prod.map id f := rfl
  rw [gwEdgeWeightedMeasure_def, herase, ← Measure.map_prod_map _ _ measurable_id hf,
    Measure.map_id]
  congr 1
  rw [show f = fun (w : List ℕ → ℤ) u ↦ (if u = [] then (0 : ℤ) else w u) from rfl,
    Measure.infinitePi_map_pi (fun _ : List ℕ ↦ edgeWeightMeasure pm1 p0 p1)
      (f := fun u z ↦ if u = [] then (0 : ℤ) else z) (fun u ↦ measurable_of_countable _)]
  refine congrArg Measure.infinitePi (funext fun u ↦ ?_)
  by_cases hu : u = []
  · subst hu; simp [Measure.map_const]
  · simp [hu]

/-- On any measurable `RootWeightInvariant` event, `(gwEdgeWeightedMeasure ...).map eraseRootWeight`
agrees with `gwEdgeWeightedMeasure ...`. -/
theorem gwEdgeWeightedMeasure_map_eraseRootWeight_apply (χ : Measure ℕ)
    {pm1 p0 p1 : ℝ} {S : Set ((List ℕ → ℕ) × (List ℕ → ℤ))}
    (hSm : MeasurableSet S) (hS : RootWeightInvariant S) :
    ((gwEdgeWeightedMeasure χ pm1 p0 p1).map eraseRootWeight) S =
      gwEdgeWeightedMeasure χ pm1 p0 p1 S := by
  rw [Measure.map_apply measurable_eraseRootWeight hSm]
  congr 1
  ext t
  exact (hS t).symm

/-- Real-measure version of `gwEdgeWeightedMeasure_map_eraseRootWeight_apply`. -/
theorem gwEdgeWeightedMeasure_map_eraseRootWeight_real (χ : Measure ℕ)
    {pm1 p0 p1 : ℝ} {S : Set ((List ℕ → ℕ) × (List ℕ → ℤ))}
    (hSm : MeasurableSet S) (hS : RootWeightInvariant S) :
    ((gwEdgeWeightedMeasure χ pm1 p0 p1).map eraseRootWeight).real S =
      (gwEdgeWeightedMeasure χ pm1 p0 p1).real S := by
  simp [Measure.real, gwEdgeWeightedMeasure_map_eraseRootWeight_apply χ hSm hS]

end SubtreeShiftsAndErasure

end Papers.arxiv_2406_00831
