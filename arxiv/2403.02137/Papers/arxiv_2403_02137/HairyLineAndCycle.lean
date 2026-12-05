module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Remco van der Hofstad, Manish Pandey, "Are
   giants in random digraphs `almost' local?", arXiv:2403.02137,
   https://arxiv.org/abs/2403.02137, DOI: https://doi.org/10.1214/25-ECP694. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_02137.GiantLocalLimit
public import Papers.arxiv_2403_02137.ComponentCount

/-!
# Hairy-Line Local Limit and Finite Hairy-Cycle Invariants

This module defines the infinite acyclic limit digraph `hairyLine` on `ℤ × Bool`, the symmetric
50/50 mixture measure `hairyMixMeasure`, and the finite hairy-cycle digraph `hairyCycleDigraph n`:

1. **Infinite acyclic limit**: `hairyLine`, `spineRoot`, `leafRoot`, `hairyMixMeasure`, with
   `survivalProb hairyMixMeasure = 1 / 2`, `sccInfProb hairyMixMeasure = 0`, `IsAcyclicSpace` a.s.,
   and exact values of the degree and out-giant limit functionals.
2. **Finite hairy-cycle invariants**: `hairyCycleDigraph n`, degree bounds (`inDegree ≤ 1`,
   `outDegree ≤ 2`), exact SCC decomposition (`maxSCCSize = n / 2`, `secondSCCSize = 1`),
   `largePairCount = 0` for `k ≥ 2`, `induce (maxSCCFinset D).arcCount = n / 2`, and
   `giantHalfDegSum = (3 / 2) * (n / 2)`.

## Main declarations

- `Papers.«arxiv-2403.02137».hairyLine`, `Papers.«arxiv-2403.02137».spineRoot`,
  `Papers.«arxiv-2403.02137».leafRoot`, `Papers.«arxiv-2403.02137».hairyMixMeasure`
- `Papers.«arxiv-2403.02137».hairyCycleDigraph`,
  `Papers.«arxiv-2403.02137».hairyCycle_maxSCC_and_secondSCC`,
  `Papers.«arxiv-2403.02137».hairyCycle_induce_arcCount`,
  `Papers.«arxiv-2403.02137».hairyCycle_giantHalfDegSum`,
  `Papers.«arxiv-2403.02137».hairyCycle_largePairCount_zero`

## Source correspondence

- Grounded joint non-vacuity and refutation model for `arXiv:2403.02137v1` Theorems 1.2, 1.3,
  1.4, 1.5, and 1.6.
-/

public section

namespace Papers.arxiv_2403_02137

open Filter Finset Function MeasureTheory Topology
open scoped BoundedContinuousFunction ENNReal NNReal

section HairyLineLimit

/-- Infinite hairy line digraph on `ℤ × Bool`: `(i, false) → (i + 1, false)` along the spine and
`(i, false) → (i, true)` to a pendant out-leaf at each site. -/
def hairyLine : Digraph (ℤ × Bool) where
  Adj u v := u.2 = false ∧ ((v.2 = false ∧ v.1 = u.1 + 1) ∨ (v.2 = true ∧ v.1 = u.1))

lemma hairyLine_adj_iff (u v : ℤ × Bool) :
    hairyLine.Adj u v ↔
      u.2 = false ∧ ((v.2 = false ∧ v.1 = u.1 + 1) ∨ (v.2 = true ∧ v.1 = u.1)) := by rfl

theorem hairyLine_isLocallyFinite : hairyLine.IsLocallyFinite := by
  intro v
  refine ⟨?_, ?_⟩
  · have hsub : hairyLine.outNeighborSet v ⊆ {(v.1 + 1, false), (v.1, true)} := by
      rintro ⟨j, b⟩ ⟨_, ⟨hb, hj⟩ | ⟨hb, hj⟩⟩ <;> dsimp only at hb hj <;> simp [hb, hj]
    exact (Set.toFinite _).subset hsub
  · have hsub : hairyLine.inNeighborSet v ⊆ {(v.1 - 1, false), (v.1, false)} := by
      rintro ⟨i, b⟩ ⟨hb, ⟨_, hi⟩ | ⟨_, hi⟩⟩ <;> dsimp only at hb hi
      · simp [hb, show i = v.1 - 1 by omega]
      · simp [hb, hi]
    exact (Set.toFinite _).subset hsub

theorem hairyLine_isBallFinite (v : ℤ × Bool) : IsBallFinite hairyLine v :=
  isBallFinite_of_isLocallyFinite hairyLine_isLocallyFinite v

lemma hairyLine_walk_inv :
    ∀ {u v : ℤ × Bool} (p : TauCeti.ArrowWalk hairyLine.AdjHom u v),
      (u.2 = true → v = u ∧ p.length = 0) ∧
      (u.2 = false → u.1 ≤ v.1 ∧ (v.1 - u.1).toNat + (if v.2 then 1 else 0) = p.length)
  | u, _, .nil _ => ⟨fun _ ↦ ⟨rfl, rfl⟩, fun h ↦ by simp [h]⟩
  | u, w, .cons (t := m) q e => by
    have ih := hairyLine_walk_inv q
    have hadj : hairyLine.Adj m w := e.down
    rw [hairyLine_adj_iff] at hadj
    rcases hadj with ⟨hm2, ⟨hw2, hw1⟩ | ⟨hw2, hw1⟩⟩
    · refine ⟨fun hu2 ↦ by
          have hm_eq := (ih.1 hu2).1; rw [hm_eq, hu2] at hm2; exact absurd hm2 (by decide),
        fun hu2 ↦ ?_⟩
      obtain ⟨h1, hlen⟩ := ih.2 hu2
      change u.1 ≤ w.1 ∧ (w.1 - u.1).toNat + (if w.2 then 1 else 0) = q.length + 1
      have hlen' : (m.1 - u.1).toNat = q.length := by simpa [hm2] using hlen
      rw [hw1, hw2]; refine ⟨by omega, ?_⟩
      simp only [Bool.false_eq_true, ↓reduceIte, add_zero]; omega
    · refine ⟨fun hu2 ↦ by
          have hm_eq := (ih.1 hu2).1; rw [hm_eq, hu2] at hm2; exact absurd hm2 (by decide),
        fun hu2 ↦ ?_⟩
      obtain ⟨h1, hlen⟩ := ih.2 hu2
      change u.1 ≤ w.1 ∧ (w.1 - u.1).toNat + (if w.2 then 1 else 0) = q.length + 1
      have hlen' : (m.1 - u.1).toNat = q.length := by simpa [hm2] using hlen
      rw [hw1, hw2]; refine ⟨h1, ?_⟩; simp only [↓reduceIte]; omega

theorem hairyLine_isAcyclic : hairyLine.IsAcyclic := by
  rw [Digraph.isAcyclic_iff_forall_arrowWalk_length_eq_zero]
  intro v p
  have hinv := hairyLine_walk_inv p
  cases hv : v.2
  · have h := (hinv.2 hv).2; simp [hv] at h; exact h.symm
  · exact (hinv.1 hv).2

private lemma hairyLine_exists_spineWalk (i : ℤ) :
    ∀ k : ℕ, ∃ p : TauCeti.ArrowWalk hairyLine.AdjHom (i, false) (i + k, false), p.length = k
  | 0 => by
    have heq : (i + ((0 : ℕ) : ℤ), false) = (i, false) := by simp
    exact heq ▸ (⟨TauCeti.ArrowWalk.nil (i, false), rfl⟩ :
      ∃ p : TauCeti.ArrowWalk hairyLine.AdjHom (i, false) (i, false), p.length = 0)
  | k + 1 => by
    obtain ⟨q, hq⟩ := hairyLine_exists_spineWalk i k
    refine ⟨q.cons ⟨by simp [hairyLine_adj_iff, Nat.cast_add]; ring⟩, ?_⟩
    change q.length + 1 = k + 1; omega

theorem hairyLine_edist_spine_spine (i j : ℤ) :
    hairyLine.edist (i, false) (j, false) = if i ≤ j then ((j - i).toNat : ℕ∞) else ⊤ := by
  split_ifs with hij
  · set k : ℕ := (j - i).toNat
    have hjk : i + k = j := by omega
    obtain ⟨p₀, hp₀⟩ := hairyLine_exists_spineWalk i k
    have hle : hairyLine.edist (i, false) (j, false) ≤ (k : ℕ∞) := by
      rw [← hjk]; simpa [hp₀] using hairyLine.edist_le_length p₀
    have hne : hairyLine.edist (i, false) (j, false) ≠ ⊤ :=
      ne_top_of_le_ne_top (ENat.natCast_ne_top k) hle
    obtain ⟨p, hp⟩ := hairyLine.exists_arrowWalk_length_eq_edist_of_ne_top hne
    have hlen := (hairyLine_walk_inv p).2 rfl
    simp only [Bool.false_eq_true, ↓reduceIte, add_zero] at hlen
    exact le_antisymm hle (by rw [← hp]; exact_mod_cast hlen.2.le)
  · rw [Digraph.edist_eq_top_iff_not_reflTransGen, ← Digraph.nonempty_arrowWalk_iff_reflTransGen]
    rintro ⟨p⟩; exact hij ((hairyLine_walk_inv p).2 rfl).1

theorem hairyLine_edist_spine_leaf (i j : ℤ) :
    hairyLine.edist (i, false) (j, true) =
      if i ≤ j then (((j - i).toNat + 1 : ℕ) : ℕ∞) else ⊤ := by
  split_ifs with hij
  · set k : ℕ := (j - i).toNat
    have hjk : i + k = j := by omega
    obtain ⟨p₀, hp₀⟩ := hairyLine_exists_spineWalk i k
    let p : TauCeti.ArrowWalk hairyLine.AdjHom (i, false) (j, true) :=
      p₀.cons ⟨by simp [hairyLine_adj_iff, hjk]⟩
    have hle : hairyLine.edist (i, false) (j, true) ≤ ((k + 1 : ℕ) : ℕ∞) := by
      have hp : p.length = k + 1 := by change p₀.length + 1 = k + 1; omega
      simpa [hp] using hairyLine.edist_le_length p
    have hne : hairyLine.edist (i, false) (j, true) ≠ ⊤ :=
      ne_top_of_le_ne_top (ENat.natCast_ne_top (k + 1)) hle
    obtain ⟨q, hq⟩ := hairyLine.exists_arrowWalk_length_eq_edist_of_ne_top hne
    have hlen := (hairyLine_walk_inv q).2 rfl
    simp only [↓reduceIte] at hlen
    exact le_antisymm hle (by rw [← hq]; exact_mod_cast hlen.2.le)
  · rw [Digraph.edist_eq_top_iff_not_reflTransGen, ← Digraph.nonempty_arrowWalk_iff_reflTransGen]
    rintro ⟨p⟩; exact hij ((hairyLine_walk_inv p).2 rfl).1

theorem hairyLine_edist_leaf (i : ℤ) (v : ℤ × Bool) :
    hairyLine.edist (i, true) v = if v = (i, true) then 0 else ⊤ := by
  split_ifs with hv
  · subst hv; simp
  · rw [Digraph.edist_eq_top_iff_not_reflTransGen, ← Digraph.nonempty_arrowWalk_iff_reflTransGen]
    rintro ⟨p⟩; exact hv ((hairyLine_walk_inv p).1 rfl).1

/-- `hairyLine` rooted at `(0, false)` as a concrete `RootedDigraph`. -/
@[expose] def hairyLineSpineRooted : RootedDigraph :=
  RootedDigraph.of hairyLine (0, false)

/-- `hairyLine` rooted at `(0, true)` as a concrete `RootedDigraph`. -/
@[expose] def hairyLineLeafRooted : RootedDigraph :=
  RootedDigraph.of hairyLine (0, true)

/-- Rooted isomorphism class of a spine vertex in `hairyLine`. -/
noncomputable def spineRoot : RootedDigraphSpace :=
  hairyLineSpineRooted.toRootedDigraphSpace
    ((RootedDigraph.isBallFinite_iff _).mpr (hairyLine_isBallFinite (0, false)))

lemma spineRoot_def :
    spineRoot = toRootedDigraphSpace hairyLine (0, false) (hairyLine_isBallFinite (0, false)) :=
  RootedDigraph.toRootedDigraphSpace_def hairyLineSpineRooted _

/-- Rooted isomorphism class of a pendant leaf vertex in `hairyLine`. -/
noncomputable def leafRoot : RootedDigraphSpace :=
  hairyLineLeafRooted.toRootedDigraphSpace
    ((RootedDigraph.isBallFinite_iff _).mpr (hairyLine_isBallFinite (0, true)))

lemma leafRoot_def :
    leafRoot = toRootedDigraphSpace hairyLine (0, true) (hairyLine_isBallFinite (0, true)) :=
  RootedDigraph.toRootedDigraphSpace_def hairyLineLeafRooted _

theorem spineRoot_inComp : inCompENatCardSpace spineRoot = ⊤ := by
  rw [spineRoot_def, inCompENatCardSpace_toRootedDigraphSpace, inCompENatCard_def,
    Set.encard_eq_top_iff]
  refine Set.infinite_of_injective_forall_mem (f := fun k : ℕ ↦ (-(k : ℤ), false))
    (fun _ _ h ↦ by simp only [Prod.mk.injEq, neg_inj, Nat.cast_inj] at h; exact h.1)
    fun k ↦ by simp [mem_inCompSet_iff, hairyLine_edist_spine_spine]

theorem spineRoot_outComp : outCompENatCardSpace spineRoot = ⊤ := by
  rw [spineRoot_def, outCompENatCardSpace_toRootedDigraphSpace, outCompENatCard_def,
    Set.encard_eq_top_iff]
  refine Set.infinite_of_injective_forall_mem (f := fun k : ℕ ↦ ((k : ℤ), false))
    (fun _ _ h ↦ by simp only [Prod.mk.injEq, Nat.cast_inj] at h; exact h.1)
    fun k ↦ by simp [mem_outCompSet_iff, hairyLine_edist_spine_spine]

theorem leafRoot_inComp : inCompENatCardSpace leafRoot = ⊤ := by
  rw [leafRoot_def, inCompENatCardSpace_toRootedDigraphSpace, inCompENatCard_def,
    Set.encard_eq_top_iff]
  refine Set.infinite_of_injective_forall_mem (f := fun k : ℕ ↦ (-(k : ℤ), false))
    (fun _ _ h ↦ by simp only [Prod.mk.injEq, neg_inj, Nat.cast_inj] at h; exact h.1)
    fun k ↦ by simp [mem_inCompSet_iff, hairyLine_edist_spine_leaf]

theorem leafRoot_outComp : outCompENatCardSpace leafRoot = 1 := by
  rw [leafRoot_def, outCompENatCardSpace_toRootedDigraphSpace, outCompENatCard_def]
  have hs : outCompSet hairyLine (0, true) = {(0, true)} := by
    ext v; rw [mem_outCompSet_iff, hairyLine_edist_leaf, Set.mem_singleton_iff]
    by_cases hv : v = (0, true) <;> simp [hv]
  simp [hs]

theorem spineRoot_mem_infInOutSet : spineRoot ∈ infInOutSet := by
  simp [mem_infInOutSet_iff, spineRoot_inComp, spineRoot_outComp]

theorem leafRoot_notMem_infInOutSet : leafRoot ∉ infInOutSet := by
  simp [mem_infInOutSet_iff, leafRoot_outComp]

theorem spineRoot_ne_leafRoot : spineRoot ≠ leafRoot := fun h ↦
  leafRoot_notMem_infInOutSet (h ▸ spineRoot_mem_infInOutSet)

theorem spineRoot_degrees_and_giantOut :
    inDegreeSpace spineRoot = 1 ∧ outDegreeSpace spineRoot = 2 ∧
      giantOutDegSpace spineRoot = 1 := by
  have hin : hairyLine.inNeighborSet (0, false) = {(-1, false)} := by
    ext ⟨i, b⟩
    simp only [Digraph.mem_inNeighborSet_iff, Set.mem_singleton_iff, Prod.mk.injEq,
      hairyLine_adj_iff]
    constructor
    · rintro ⟨hb, ⟨_, hi⟩ | ⟨hbad, _⟩⟩
      · exact ⟨by omega, hb⟩
      · exact absurd hbad Bool.false_ne_true
    · rintro ⟨rfl, rfl⟩; simp
  have hout : hairyLine.outNeighborSet (0, false) = {(1, false), (0, true)} := by
    ext ⟨i, b⟩
    simp only [Digraph.mem_outNeighborSet_iff, Set.mem_insert_iff,
      Set.mem_singleton_iff, Prod.mk.injEq, hairyLine_adj_iff]
    constructor
    · rintro ⟨_, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ <;> simp
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> simp
  have hgout : {w : ℤ × Bool | hairyLine.Adj (0, false) w ∧ outCompENatCard hairyLine w = ⊤} =
      {(1, false)} := by
    ext ⟨i, b⟩
    have hout1 : outCompENatCard hairyLine (1, false) = ⊤ := by
      rw [outCompENatCard_def, Set.encard_eq_top_iff]
      refine Set.infinite_of_injective_forall_mem (f := fun k : ℕ ↦ (1 + (k : ℤ), false))
        (fun _ _ h ↦ by simp only [Prod.mk.injEq, add_right_inj, Nat.cast_inj] at h; exact h.1)
        fun k ↦ by simp [mem_outCompSet_iff, hairyLine_edist_spine_spine]
    have hout0t : outCompENatCard hairyLine (0, true) = 1 := by
      have heq := leafRoot_outComp
      simpa [leafRoot_def, outCompENatCardSpace_toRootedDigraphSpace] using heq
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, Prod.mk.injEq, hairyLine_adj_iff]
    constructor
    · rintro ⟨⟨_, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩, hinf⟩
      · exact ⟨rfl, rfl⟩
      · simp [hout0t] at hinf
    · rintro ⟨rfl, rfl⟩; simp [hout1]
  refine ⟨?_, ?_, ?_⟩
  · rw [spineRoot_def, inDegreeSpace_toRootedDigraphSpace, hin, Set.ncard_singleton]
  · rw [spineRoot_def, outDegreeSpace_toRootedDigraphSpace, hout,
      Set.ncard_pair (by simp : ((1 : ℤ), false) ≠ (0, true))]
  · rw [spineRoot_def, giantOutDegSpace_toRootedDigraphSpace, hgout, Set.ncard_singleton]

theorem spineRoot_isAcyclic : IsAcyclicSpace spineRoot := by
  rw [spineRoot_def, isAcyclicSpace_toRootedDigraphSpace_iff]
  exact hairyLine_isAcyclic.induce _

theorem leafRoot_isAcyclic : IsAcyclicSpace leafRoot := by
  rw [leafRoot_def, isAcyclicSpace_toRootedDigraphSpace_iff]
  exact hairyLine_isAcyclic.induce _

/-- Symmetric 50/50 local limit measure `(1/2) δ_{spineRoot} + (1/2) δ_{leafRoot}`. -/
noncomputable def hairyMixMeasure : ProbabilityMeasure RootedDigraphSpace :=
  ⟨(1 / 2 : ℝ≥0∞) • Measure.dirac spineRoot + (1 / 2 : ℝ≥0∞) • Measure.dirac leafRoot,
    ⟨by simp [ENNReal.inv_two_add_inv_two]⟩⟩

theorem hairyMixMeasure_integral (f : RootedDigraphSpace → ℝ)
    (hf : Measurable f) :
    ∫ x, f x ∂(hairyMixMeasure : Measure RootedDigraphSpace) =
      (1 / 2 : ℝ) * f spineRoot + (1 / 2 : ℝ) * f leafRoot := by
  have hm : (hairyMixMeasure : Measure RootedDigraphSpace) =
      (1 / 2 : ℝ≥0∞) • Measure.dirac spineRoot + (1 / 2 : ℝ≥0∞) • Measure.dirac leafRoot := rfl
  have hInt : ∀ a : RootedDigraphSpace,
      Integrable f ((1 / 2 : ℝ≥0∞) • Measure.dirac a) := fun a ↦
    (integrable_dirac (by simp)).smul_measure (by simp)
  rw [hm, integral_add_measure (hInt spineRoot) (hInt leafRoot),
    integral_smul_measure, integral_smul_measure,
    integral_dirac' f spineRoot hf.stronglyMeasurable,
    integral_dirac' f leafRoot hf.stronglyMeasurable]
  norm_num

theorem hairyMixMeasure_real {s : Set RootedDigraphSpace} (hs : MeasurableSet s) :
    (hairyMixMeasure : Measure RootedDigraphSpace).real s = by
      classical
      exact (if spineRoot ∈ s then (1 / 2 : ℝ) else 0) + (if leafRoot ∈ s then (1 / 2 : ℝ) else 0)
    := by
  classical
  have hm : (hairyMixMeasure : Measure RootedDigraphSpace) =
      (1 / 2 : ℝ≥0∞) • Measure.dirac spineRoot + (1 / 2 : ℝ≥0∞) • Measure.dirac leafRoot := rfl
  rw [Measure.real_def, hm]
  simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    Measure.dirac_apply' _ hs]
  by_cases h1 : spineRoot ∈ s <;> by_cases h2 : leafRoot ∈ s <;>
    simp [h1, h2, ENNReal.toReal_add]

theorem hairyMixMeasure_survivalProb : survivalProb hairyMixMeasure = 1 / 2 := by
  classical
  rw [survivalProb_def, hairyMixMeasure_real measurableSet_infInOutSet]
  simp only [spineRoot_mem_infInOutSet, leafRoot_notMem_infInOutSet, ↓reduceIte]
  norm_num

theorem hairyMixMeasure_acyclic_univ :
    (hairyMixMeasure : Measure RootedDigraphSpace) {x : RootedDigraphSpace | IsAcyclicSpace x} =
      1 := by
  have hsub : ({spineRoot, leafRoot} : Set RootedDigraphSpace) ⊆
      {x : RootedDigraphSpace | IsAcyclicSpace x} := by
    rintro x (rfl | rfl)
    · exact spineRoot_isAcyclic
    · exact leafRoot_isAcyclic
  have hcompl_sub : {x : RootedDigraphSpace | IsAcyclicSpace x}ᶜ ⊆
      ({spineRoot, leafRoot} : Set _)ᶜ :=
    Set.compl_subset_compl.mpr hsub
  have hm0 : (hairyMixMeasure : Measure RootedDigraphSpace) ({spineRoot, leafRoot} : Set _)ᶜ =
      0 := by
    have hm : (hairyMixMeasure : Measure RootedDigraphSpace) =
        (1 / 2 : ℝ≥0∞) • Measure.dirac spineRoot + (1 / 2 : ℝ≥0∞) • Measure.dirac leafRoot := rfl
    rw [hm]; simp
  exact (prob_compl_eq_zero_iff measurableSet_isAcyclicSpace).mp (measure_mono_null hcompl_sub hm0)

theorem hairyMixMeasure_sccInfProb : sccInfProb hairyMixMeasure = 0 :=
  sccInfProb_eq_zero_of_isAcyclic hairyMixMeasure_acyclic_univ

theorem hairyMixMeasure_halfDeg_integral :
    (1 / 2 : ℝ) * ∫ x in infInOutSet, ((inDegreeSpace x : ℝ) + (outDegreeSpace x : ℝ))
      ∂(hairyMixMeasure : Measure RootedDigraphSpace) = 3 / 4 := by
  have hm : Measurable (infInOutSet.indicator
      (fun x ↦ (inDegreeSpace x : ℝ) + (outDegreeSpace x : ℝ))) :=
    (measurable_inDegreeSpace.add measurable_outDegreeSpace).indicator measurableSet_infInOutSet
  rw [← integral_indicator measurableSet_infInOutSet, hairyMixMeasure_integral _ hm]
  rw [Set.indicator_of_mem spineRoot_mem_infInOutSet,
    Set.indicator_of_notMem leafRoot_notMem_infInOutSet,
    spineRoot_degrees_and_giantOut.1, spineRoot_degrees_and_giantOut.2.1]
  norm_num

theorem hairyMixMeasure_giantOutDeg_integral :
    ∫ x in infInOutSet, (giantOutDegSpace x : ℝ)
      ∂(hairyMixMeasure : Measure RootedDigraphSpace) = 1 / 2 := by
  rw [← integral_indicator measurableSet_infInOutSet,
    hairyMixMeasure_integral _ (measurable_giantOutDegSpace.indicator measurableSet_infInOutSet)]
  rw [Set.indicator_of_mem spineRoot_mem_infInOutSet,
    Set.indicator_of_notMem leafRoot_notMem_infInOutSet,
    spineRoot_degrees_and_giantOut.2.2]
  norm_num

end HairyLineLimit

section HairyCycleFinite

/-- Finite hairy-cycle digraph on `Fin n` (`⊥` for `n < 4`): for `n ≥ 4`, a directed cycle on
`0, ..., n/2 - 1` with one pendant out-leaf `i ↦ i + n/2` at each cycle vertex. -/
def hairyCycleDigraph (n : ℕ) : Digraph (Fin n) where
  Adj u v := 4 ≤ n ∧ u.1 < n / 2 ∧ (v.1 = (u.1 + 1) % (n / 2) ∨ v.1 = u.1 + n / 2)

/-- Finite hairy-cycle digraph rooted at `v` as a `RootedDigraph`. -/
@[expose] def hairyCycleRooted (n : ℕ) (v : Fin n) : RootedDigraph :=
  RootedDigraph.of (hairyCycleDigraph n) v

theorem finToRootedDigraphSpace_hairyCycle (n : ℕ) (v : Fin n) :
    finToRootedDigraphSpace (hairyCycleDigraph n) v =
      (hairyCycleRooted n v).toRootedDigraphSpace
        ((RootedDigraph.isBallFinite_iff _).mpr
          (isBallFinite_of_finite (hairyCycleDigraph n) v)) := by
  rw [RootedDigraph.toRootedDigraphSpace_def, finToRootedDigraphSpace_def]
  rfl

lemma hairyCycle_adj_iff (n : ℕ) (u v : Fin n) :
    (hairyCycleDigraph n).Adj u v ↔
      4 ≤ n ∧ u.1 < n / 2 ∧ (v.1 = (u.1 + 1) % (n / 2) ∨ v.1 = u.1 + n / 2) := by rfl

theorem hairyCycle_inDegree_le_one (n : ℕ) (v : Fin n) : (hairyCycleDigraph n).inDegree v ≤ 1 := by
  classical
  rw [Digraph.inDegree_eq_card_filter, Finset.card_le_one]
  intro u₁ hu₁ u₂ hu₂
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, hairyCycle_adj_iff] at hu₁ hu₂
  rcases hu₁ with ⟨hn, hu1, h1⟩; rcases hu₂ with ⟨_, hu2, h2⟩
  refine Fin.ext ?_
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
  · have hmod1 := Nat.mod_lt (u₁.1 + 1) (by omega : 0 < n / 2)
    have hmod2 := Nat.mod_lt (u₂.1 + 1) (by omega : 0 < n / 2)
    by_cases ha1 : u₁.1 + 1 < n / 2 <;> by_cases ha2 : u₂.1 + 1 < n / 2
    · rw [Nat.mod_eq_of_lt ha1] at h1; rw [Nat.mod_eq_of_lt ha2] at h2; omega
    · have hu2e : u₂.1 + 1 = n / 2 := by omega
      rw [Nat.mod_eq_of_lt ha1] at h1; rw [hu2e, Nat.mod_self] at h2; omega
    · have hu1e : u₁.1 + 1 = n / 2 := by omega
      rw [hu1e, Nat.mod_self] at h1; rw [Nat.mod_eq_of_lt ha2] at h2; omega
    · omega
  · have hmod1 := Nat.mod_lt (u₁.1 + 1) (by omega : 0 < n / 2); omega
  · have hmod2 := Nat.mod_lt (u₂.1 + 1) (by omega : 0 < n / 2); omega
  · omega

theorem hairyCycle_outDegree_le_two (n : ℕ) (u : Fin n) :
    (hairyCycleDigraph n).outDegree u ≤ 2 := by
  classical
  rw [Digraph.outDegree_eq_card_filter]
  by_cases h : 4 ≤ n ∧ u.1 < n / 2
  · have hsub : Finset.univ.filter (fun v ↦ (hairyCycleDigraph n).Adj u v) ⊆
        {⟨(u.1 + 1) % (n / 2), by have := Nat.mod_lt (u.1 + 1) (by omega : 0 < n / 2); omega⟩,
         ⟨u.1 + n / 2, by omega⟩} := by
      intro v hv; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hairyCycle_adj_iff] at hv
      simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]
      exact hv.2.2
    exact (Finset.card_le_card hsub).trans (Finset.card_le_two)
  · rw [Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun v _ ↦ by
      rw [hairyCycle_adj_iff]; tauto)]
    omega

theorem hairyCycle_spine_deg {n : ℕ} (hn : 4 ≤ n) {u : Fin n} (hu : u.1 < n / 2) :
    (hairyCycleDigraph n).inDegree u = 1 ∧ (hairyCycleDigraph n).outDegree u = 2 := by
  classical
  have hm0 : 0 < n / 2 := by omega
  let prev : Fin n := ⟨(u.1 + (n / 2 - 1)) % (n / 2),
    by have := Nat.mod_lt (u.1 + (n / 2 - 1)) hm0; omega⟩
  have hprev_adj : (hairyCycleDigraph n).Adj prev u := by
    refine ⟨hn, Nat.mod_lt _ hm0, .inl ?_⟩
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
      show u.1 + (n / 2 - 1) + 1 = u.1 + n / 2 by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hu]
  have hin_pos : 0 < (hairyCycleDigraph n).inDegree u := by
    rw [Digraph.inDegree_eq_card_filter, Finset.card_pos]
    exact ⟨prev, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hprev_adj⟩⟩
  let s1 : Fin n := ⟨(u.1 + 1) % (n / 2), by have := Nat.mod_lt (u.1 + 1) hm0; omega⟩
  let s2 : Fin n := ⟨u.1 + n / 2, by omega⟩
  have hs_ne : s1 ≠ s2 := fun h ↦ by
    have hlt := Nat.mod_lt (u.1 + 1) hm0
    have hval := congrArg Fin.val h; dsimp [s1, s2] at hval; omega
  have hs1 : s1 ∈ Finset.univ.filter (fun v ↦ (hairyCycleDigraph n).Adj u v) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hn, hu, .inl rfl⟩
  have hs2 : s2 ∈ Finset.univ.filter (fun v ↦ (hairyCycleDigraph n).Adj u v) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hn, hu, .inr rfl⟩
  have hout2 : 2 ≤ (hairyCycleDigraph n).outDegree u := by
    rw [Digraph.outDegree_eq_card_filter]
    have hsub : ({s1, s2} : Finset (Fin n)) ⊆
        Finset.univ.filter (fun v ↦ (hairyCycleDigraph n).Adj u v) := by
      intro x hx; rcases Finset.mem_insert.mp hx with rfl | hx
      · exact hs1
      · rwa [Finset.mem_singleton.mp hx]
    simpa [hs_ne] using Finset.card_le_card hsub
  exact ⟨le_antisymm (hairyCycle_inDegree_le_one n u) hin_pos,
    le_antisymm (hairyCycle_outDegree_le_two n u) hout2⟩

lemma hairyCycle_walk_inv {n : ℕ} :
    ∀ {u v : Fin n} (p : TauCeti.ArrowWalk (hairyCycleDigraph n).AdjHom u v),
      (p.length = 0 → v = u) ∧
      (1 ≤ p.length → 4 ≤ n ∧ u.1 < n / 2 ∧
        ((v.1 < n / 2 ∧ (u.1 + p.length) % (n / 2) = v.1) ∨
         (n / 2 ≤ v.1 ∧ v.1 < 2 * (n / 2) ∧ (u.1 + (p.length - 1)) % (n / 2) = v.1 - n / 2)))
  | u, _, .nil _ => ⟨fun _ ↦ rfl, fun h ↦ by simp at h⟩
  | u, w, .cons (t := m) q e => by
    have ih := hairyCycle_walk_inv q
    have hadj : (hairyCycleDigraph n).Adj m w := e.down
    rw [hairyCycle_adj_iff] at hadj
    rcases hadj with ⟨hn, hm, hv_adj⟩
    have hm0 : 0 < n / 2 := by omega
    refine ⟨fun h ↦ by simp at h, fun _ ↦ ⟨hn, ?_, ?_⟩⟩
    · by_cases hq0 : q.length = 0
      · obtain rfl := ih.1 hq0; exact hm
      · exact (ih.2 (Nat.pos_of_ne_zero hq0)).2.1
    · have hwu : (u.1 + q.length) % (n / 2) = m.1 := by
        by_cases hq0 : q.length = 0
        · obtain rfl := ih.1 hq0; simp [hq0, Nat.mod_eq_of_lt hm]
        · rcases (ih.2 (Nat.pos_of_ne_zero hq0)).2.2 with ⟨_, hmod⟩ | ⟨hge, _⟩
          · exact hmod
          · omega
      rcases hv_adj with hv1 | hv1
      · left; refine ⟨by rw [hv1]; exact Nat.mod_lt _ hm0, ?_⟩
        change (u.1 + (q.length + 1)) % (n / 2) = w.1
        rw [← add_assoc, Nat.add_mod, hwu, Nat.mod_eq_of_lt (by omega : 1 < n / 2), hv1]
      · right; refine ⟨by omega, by omega, ?_⟩
        change (u.1 + ((q.length + 1) - 1)) % (n / 2) = w.1 - n / 2
        rw [Nat.add_sub_cancel, hwu]; omega

private lemma hairyCycle_exists_spineWalk {n : ℕ} (hn : 4 ≤ n) (u : Fin n) (hu : u.1 < n / 2) :
    ∀ k : ℕ, ∃ (v : Fin n), v.1 = (u.1 + k) % (n / 2) ∧
      ∃ p : TauCeti.ArrowWalk (hairyCycleDigraph n).AdjHom u v, p.length = k
  | 0 => ⟨u, (Nat.mod_eq_of_lt hu).symm, .nil u, rfl⟩
  | k + 1 => by
    obtain ⟨w, hw, q, hq⟩ := hairyCycle_exists_spineWalk hn u hu k
    have hm0 : 0 < n / 2 := by omega
    have hw_lt : w.1 < n / 2 := hw ▸ Nat.mod_lt _ hm0
    let v : Fin n := ⟨(w.1 + 1) % (n / 2), by have := Nat.mod_lt (w.1 + 1) hm0; omega⟩
    have hv_eq : v.1 = (u.1 + (k + 1)) % (n / 2) := by
      dsimp [v]
      have h1 := Nat.add_mod (u.1 + k) 1 (n / 2)
      rw [Nat.mod_eq_of_lt (by omega : 1 < n / 2)] at h1
      rw [hw, ← h1, add_assoc]
    exact ⟨v, hv_eq, q.cons ⟨hn, hw_lt, .inl rfl⟩, by change q.length + 1 = k + 1; omega⟩

theorem hairyCycle_spine_reflTransGen {n : ℕ} (hn : 4 ≤ n) {u v : Fin n}
    (hu : u.1 < n / 2) (hv : v.1 < n / 2) :
    Relation.ReflTransGen (hairyCycleDigraph n).Adj u v := by
  let k : ℕ := (v.1 + n / 2 - u.1) % (n / 2)
  obtain ⟨w, hw, p, _⟩ := hairyCycle_exists_spineWalk hn u hu k
  have hm0 : 0 < n / 2 := by omega
  have hwv : w = v := Fin.ext (by
    rw [hw, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    have hsum : u.1 + (v.1 + n / 2 - u.1) = v.1 + n / 2 := by omega
    rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt hv])
  exact hwv ▸ Digraph.nonempty_arrowWalk_iff_reflTransGen.mp ⟨p⟩

theorem hairyCycle_sccVertexSet {n : ℕ} (hn : 4 ≤ n) (v : Fin n) :
    sccVertexSet (hairyCycleDigraph n) v =
      if v.1 < n / 2 then {u : Fin n | u.1 < n / 2} else {v} := by
  ext u; split_ifs with hv
  · simp only [mem_sccVertexSet_iff, lt_top_iff_ne_top, Digraph.edist_ne_top_iff_reflTransGen,
      Set.mem_ofPred_eq]
    constructor
    · rintro ⟨huv, _⟩
      by_cases hu : u.1 < n / 2
      · exact hu
      · obtain ⟨p⟩ := Digraph.nonempty_arrowWalk_iff_reflTransGen.mpr huv
        by_cases hp0 : p.length = 0
        · rw [← (hairyCycle_walk_inv p).1 hp0] at hu; exact absurd hv hu
        · exact absurd ((hairyCycle_walk_inv p).2 (Nat.pos_of_ne_zero hp0)).2.1 hu
    · intro hu
      exact ⟨hairyCycle_spine_reflTransGen hn hu hv, hairyCycle_spine_reflTransGen hn hv hu⟩
  · simp only [mem_sccVertexSet_iff, lt_top_iff_ne_top, Digraph.edist_ne_top_iff_reflTransGen,
      Set.mem_singleton_iff]
    constructor
    · rintro ⟨_, hvu⟩
      obtain ⟨p⟩ := Digraph.nonempty_arrowWalk_iff_reflTransGen.mpr hvu
      by_cases hp0 : p.length = 0
      · exact (hairyCycle_walk_inv p).1 hp0
      · exact absurd ((hairyCycle_walk_inv p).2 (Nat.pos_of_ne_zero hp0)).2.1 hv
    · rintro rfl; exact ⟨.refl, .refl⟩

private lemma card_filter_lt_half (n : ℕ) :
    (Finset.univ.filter fun v : Fin n ↦ v.1 < n / 2).card = n / 2 :=
  (Finset.card_bij (fun v _ ↦ v.1)
    (fun v hv ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hv).2)
    (fun _ _ _ _ h ↦ Fin.ext h)
    (fun a ha ↦ ⟨⟨a, by have := Finset.mem_range.mp ha; omega⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp ha⟩, rfl⟩)).trans
    (Finset.card_range (n / 2))

theorem hairyCycle_maxSCC_and_secondSCC {n : ℕ} (hn : 4 ≤ n) :
    maxSCCSize (hairyCycleDigraph n) = n / 2 ∧ secondSCCSize (hairyCycleDigraph n) = 1 ∧
      maxSCCFinset (hairyCycleDigraph n) = Finset.univ.filter (fun v : Fin n ↦ v.1 < n / 2) := by
  classical
  let D := hairyCycleDigraph n
  let S : Finset (Fin n) := Finset.univ.filter fun v : Fin n ↦ v.1 < n / 2
  have hS_card : S.card = n / 2 := card_filter_lt_half n
  let v0 : Fin n := ⟨0, by omega⟩
  have hv0_scc : (D.toSCC v0).finset = S := by
    ext u
    rw [Digraph.SCC.mem_finset, ← Digraph.SCC.mem_carrier, ← sccVertexSet_eq_carrier]
    have hmem : u ∈ sccVertexSet D v0 ↔ u ∈ S := by
      rw [hairyCycle_sccVertexSet hn v0]; simp [S, v0, show 0 < n / 2 by omega]
    exact hmem
  have hC_le : ∀ C : D.SCC, C.finset.card ≤ n / 2 := fun C ↦ by
    obtain ⟨v, rfl⟩ := D.toSCC_surjective C
    have hsub : (D.toSCC v).finset = if v.1 < n / 2 then S else {v} := by
      ext u
      rw [Digraph.SCC.mem_finset, ← Digraph.SCC.mem_carrier, ← sccVertexSet_eq_carrier]
      rw [hairyCycle_sccVertexSet hn v]
      by_cases hlt : v.1 < n / 2
      · simp [S, hlt]
      · simp [hlt]
    rw [hsub]; split_ifs
    · exact hS_card.le
    · simp; omega
  have hmax : maxSCCSize D = n / 2 :=
    le_antisymm ((maxSCCSize_le_iff).mpr hC_le) (hS_card ▸ hv0_scc ▸ card_finset_le_maxSCCSize _)
  let vl : Fin n := ⟨n / 2, by omega⟩
  have hvl_ne : D.toSCC v0 ≠ D.toSCC vl := fun h ↦ by
    have hmem : vl ∈ (D.toSCC v0).finset := by rw [h]; exact Digraph.SCC.mem_finset.mpr rfl
    rw [hv0_scc, Finset.mem_filter] at hmem; simp [vl] at hmem
  have hsec_ge : 1 ≤ secondSCCSize D := by
    have h := min_card_le_secondSCCSize hvl_ne
    have hpos := (D.toSCC vl).card_finset_pos
    rw [hv0_scc, hS_card] at h
    exact le_trans (le_min (by omega) hpos) h
  have hsec_le : secondSCCSize D ≤ 1 := by
    by_contra hlt; push Not at hlt
    obtain ⟨C₁, C₂, hne, hc1, hc2⟩ :=
      exists_ne_scc_of_le_secondSCCSize (by omega : 1 ≤ 2) (by omega : 2 ≤ secondSCCSize D)
    obtain ⟨u₁, rfl⟩ := D.toSCC_surjective C₁
    obtain ⟨u₂, rfl⟩ := D.toSCC_surjective C₂
    have hu1 : u₁.1 < n / 2 := by
      by_contra hnot
      have hs : (D.toSCC u₁).finset = {u₁} := by
        ext x
        rw [Digraph.SCC.mem_finset, ← Digraph.SCC.mem_carrier, ← sccVertexSet_eq_carrier]
        rw [hairyCycle_sccVertexSet hn u₁]; simp [hnot]
      rw [hs, Finset.card_singleton] at hc1; omega
    have hu2 : u₂.1 < n / 2 := by
      by_contra hnot
      have hs : (D.toSCC u₂).finset = {u₂} := by
        ext x
        rw [Digraph.SCC.mem_finset, ← Digraph.SCC.mem_carrier, ← sccVertexSet_eq_carrier]
        rw [hairyCycle_sccVertexSet hn u₂]; simp [hnot]
      rw [hs, Finset.card_singleton] at hc2; omega
    exact hne (Digraph.toSCC_eq_iff.mpr
      ⟨hairyCycle_spine_reflTransGen hn hu1 hu2, hairyCycle_spine_reflTransGen hn hu2 hu1⟩)
  have hsec : secondSCCSize D = 1 := le_antisymm hsec_le hsec_ge
  have _ : Nonempty (Fin n) := ⟨v0⟩
  have hS_max : IsMaxSCCFinset D S :=
    (isMaxSCCFinset_def D S).mpr ⟨D.toSCC v0, hv0_scc, by rw [hv0_scc, hS_card, hmax]⟩
  have hfin : maxSCCFinset D = S :=
    (isMaxSCCFinset_maxSCCFinset D).eq_of_secondSCCSize_lt hS_max (by omega)
  exact ⟨hmax, hsec, hfin⟩

theorem hairyCycle_induce_arcCount {n : ℕ} (hn : 4 ≤ n) :
    ((hairyCycleDigraph n).induce (maxSCCFinset (hairyCycleDigraph n) : Set (Fin n))).arcCount =
      n / 2 := by
  classical
  have ⟨_, _, hfin⟩ := hairyCycle_maxSCC_and_secondSCC hn
  rw [hfin, Digraph.arcCount_eq_card_filter]
  set S : Finset (Fin n) := Finset.univ.filter fun v : Fin n ↦ v.1 < n / 2
  have hbij : Finset.card (Finset.univ.filter fun p : S × S ↦
      ((hairyCycleDigraph n).induce (S : Set (Fin n))).Adj p.1 p.2) = S.card := by
    refine Finset.card_bij (fun p _ ↦ p.1) (fun p _ ↦ p.1.2) ?_ ?_
    · rintro ⟨u₁, v₁⟩ hp1 ⟨u₂, v₂⟩ hp2 heq
      dsimp only at heq
      obtain rfl := Subtype.ext heq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Digraph.induce_adj,
        hairyCycle_adj_iff] at hp1 hp2
      have hv1 : v₁.1.1 < n / 2 := (Finset.mem_filter.mp v₁.2).2
      have hv2 : v₂.1.1 < n / 2 := (Finset.mem_filter.mp v₂.2).2
      rcases hp1.2.2 with h1 | h1
      · rcases hp2.2.2 with h2 | h2
        · exact Prod.ext rfl (Subtype.ext (Fin.ext (h1.trans h2.symm)))
        · omega
      · omega
    · intro u hu
      have hm0 : 0 < n / 2 := by omega
      have hu_lt : u.1 < n / 2 := (Finset.mem_filter.mp hu).2
      let v : S := ⟨⟨(u.1 + 1) % (n / 2), by have := Nat.mod_lt (u.1 + 1) hm0; omega⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.mod_lt (u.1 + 1) hm0⟩⟩
      exact ⟨(⟨u, hu⟩, v), Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        Digraph.induce_adj.mpr ⟨hn, hu_lt, .inl rfl⟩⟩, rfl⟩
  exact Eq.trans (by convert hbij) (card_filter_lt_half n)

theorem hairyCycle_giantHalfDegSum {n : ℕ} (hn : 4 ≤ n) :
    giantHalfDegSum (hairyCycleDigraph n) = (3 / 2 : ℝ) * ((n / 2 : ℕ) : ℝ) := by
  have ⟨_, _, hfin⟩ := hairyCycle_maxSCC_and_secondSCC hn
  rw [giantHalfDegSum_def, hfin]
  have hsum : (∑ v ∈ Finset.univ.filter fun v : Fin n ↦ v.1 < n / 2,
      (((hairyCycleDigraph n).inDegree v : ℝ) + ((hairyCycleDigraph n).outDegree v : ℝ))) =
      ∑ _v ∈ Finset.univ.filter fun v : Fin n ↦ v.1 < n / 2, (3 : ℝ) :=
    Finset.sum_congr rfl fun v hv ↦ by
      have hd := hairyCycle_spine_deg hn (Finset.mem_filter.mp hv).2
      rw [hd.1, hd.2]; norm_num
  have hcard : (Finset.univ.filter fun v : Fin n ↦ v.1 < n / 2).card = n / 2 :=
    card_filter_lt_half n
  rw [hsum, Finset.sum_const, nsmul_eq_mul, hcard]; ring

theorem hairyCycle_largePairCount_zero (n : ℕ) {k : ℕ} (hk : 2 ≤ k) :
    largePairCount (hairyCycleDigraph n) k = 0 := by
  classical
  have hout_lt : ∀ w : Fin n, (n < 4 ∨ n / 2 ≤ w.1) →
      outCompCard (hairyCycleDigraph n) w = 1 := fun w hw ↦ by
    have hs : outCompSet (hairyCycleDigraph n) w = {w} := by
      ext z
      simp only [mem_outCompSet_iff, lt_top_iff_ne_top,
        Digraph.edist_ne_top_iff_reflTransGen, Set.mem_singleton_iff]
      refine ⟨fun hz ↦ ?_, fun h ↦ h ▸ .refl⟩
      obtain ⟨p⟩ := Digraph.nonempty_arrowWalk_iff_reflTransGen.mpr hz
      by_cases hp0 : p.length = 0
      · exact (hairyCycle_walk_inv p).1 hp0
      · have hinv := (hairyCycle_walk_inv p).2 (Nat.pos_of_ne_zero hp0)
        rcases hw with hn4 | hw
        · exact absurd hinv.1 (by omega)
        · exact absurd hinv.2.1 (by omega)
    rw [outCompCard_def, hs, Set.ncard_singleton]
  have hsq := largeInOutCount_sq_eq (hairyCycleDigraph n) k
  by_cases hk_big : n < 4 ∨ n / 2 < k
  · have hZ0 : (largeInOutCount (hairyCycleDigraph n) k : ℝ) = 0 := by
      rw [largeInOutCount_eq_sum_ite]
      refine Finset.sum_eq_zero fun v _ ↦ ?_
      split_ifs with hv
      · exfalso
        rcases hk_big with hn4 | hnk
        · have := hout_lt v (.inl hn4); omega
        · by_cases hv_lt : v.1 < n / 2
          · have hsub : inCompSet (hairyCycleDigraph n) v ⊆ {z : Fin n | z.1 < n / 2} := by
              intro z hz
              obtain ⟨p⟩ := Digraph.nonempty_arrowWalk_iff_reflTransGen.mpr
                (Digraph.edist_ne_top_iff_reflTransGen.mp (mem_inCompSet_iff.mp hz).ne_top)
              by_cases hp0 : p.length = 0
              · rwa [(hairyCycle_walk_inv p).1 hp0] at hv_lt
              · exact ((hairyCycle_walk_inv p).2 (Nat.pos_of_ne_zero hp0)).2.1
            have hcard : inCompCard (hairyCycleDigraph n) v ≤ n / 2 := by
              rw [inCompCard_def, ← card_filter_lt_half n, ← Set.ncard_coe_finset]
              exact Set.ncard_le_ncard (fun z hz ↦ by simpa using hsub hz) (Set.toFinite _)
            omega
          · have := hout_lt v (.inr (not_lt.mp hv_lt)); omega
      · rfl
    have hZ : largeInOutCount (hairyCycleDigraph n) k = 0 := by exact_mod_cast hZ0
    rw [hZ] at hsq; omega
  · push Not at hk_big
    rcases hk_big with ⟨hn4, hkn⟩
    have ⟨hmax, _, _⟩ := hairyCycle_maxSCC_and_secondSCC hn4
    have hZ_le_r : (largeInOutCount (hairyCycleDigraph n) k : ℝ) ≤
        ∑ v : Fin n, if v.1 < n / 2 then (1 : ℝ) else 0 := by
      rw [largeInOutCount_eq_sum_ite]
      refine Finset.sum_le_sum fun v _ ↦ ?_
      split_ifs with hv1 hv2
      · exact le_rfl
      · exfalso; have := hout_lt v (.inr (not_lt.mp hv2)); omega
      · exact zero_le_one
      · exact le_rfl
    have hsum_eq : (∑ v : Fin n, if v.1 < n / 2 then (1 : ℝ) else 0) = ((n / 2 : ℕ) : ℝ) := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one, card_filter_lt_half n]
    have hZ_le : largeInOutCount (hairyCycleDigraph n) k ≤ maxSCCSize (hairyCycleDigraph n) := by
      rw [hmax]; exact_mod_cast hZ_le_r.trans_eq hsum_eq
    have hcs := maxSCCSize_sq_le_largeClusterSqSum (D := hairyCycleDigraph n)
      (by omega : 1 ≤ k) (hmax ▸ hkn)
    have hZ_sq : (largeInOutCount (hairyCycleDigraph n) k) ^ 2 ≤
        (maxSCCSize (hairyCycleDigraph n)) ^ 2 := Nat.pow_le_pow_left hZ_le 2
    omega

end HairyCycleFinite

end Papers.arxiv_2403_02137
