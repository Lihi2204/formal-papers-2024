module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: P. Jameson Graber, Brady Zimmerman, "A
   Model Problem for First Order Mean Field Games with Discrete Initial Data", arXiv:2405.01424,
   https://arxiv.org/abs/2405.01424, DOI: https://doi.org/10.2140/involve.2026.19.121. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_01424.Defs

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Finite-Dimensional Reformulation of First-Order Mean Field Game Equilibria

Finite-dimensional reformulation of Nash equilibria for the static density-penalized first-order
mean field game with discrete initial data of P. Jameson Graber and Brady Zimmerman (*A Model
Problem for First Order Mean Field Games with Discrete Initial Data*, `arXiv:2405.01424v2`,
Involve 19 (2026), 121–143), proved under standard Lean axioms.

1. **Equilibrium minimum-cost vector and support characterization**:
   `equilibriumMinCost` (`C_j = min_y ((x_j - y)^2 + f(y))`), coupling-to-marginal support
   correspondence, inclusion `tsupport f ⊆ ⋃ j, minimizerSet (x j) f`, and parabolic expression
   `f y = C_j - (x_j - y)^2` on `minimizerSet (x j) f`.
2. **Paraboloid envelope and active-set identification**:
   characterization of `minimizerSet (x j) f` as the pairwise positive-part upper-envelope locus
   and identification of `(f, minimizerSet (x j) f)` with
   `(bubbleDensity x C, bubbleSet x C j)` at `C = equilibriumMinCost x f`.
3. **Bubble mass conservation and fiber support identity**:
   `∫ y in minimizerSet (x j) f, f y = a j`, `bubbleMassMap x (equilibriumMinCost x f) = a` for
   arbitrary weight vectors `a`, and equality
   `minimizerSet (x j) f = {y | (x j, y) ∈ π.support}` whenever `0 < a j`.
4. **Converse pushforward construction and coupling uniqueness**:
   interior transport map `bubbleTransportMap`, equilibrium coupling `bubbleEquilibriumMeasure`,
   pushforward equivalence, converse Nash equilibrium synthesis from `bubbleMassMap x C = a`, and
   uniqueness `π = bubbleEquilibriumMeasure x (equilibriumMinCost x f)` of the equilibrium
   coupling associated with a given equilibrium density `f`.

## Main declarations

- `Papers.«arxiv-2405.01424».equilibriumMinCost`,
  `Papers.«arxiv-2405.01424».equilibriumMinCost_def`,
  `Papers.«arxiv-2405.01424».equilibriumMinCost_apply`.
- `Papers.«arxiv-2405.01424».IsEquilibriumPair.exists_eq_and_mem_tsupport_of_mem_support`,
  `Papers.«arxiv-2405.01424».IsEquilibriumPair.exists_mem_support_of_mem_tsupport`,
  `Papers.«arxiv-2405.01424».IsEquilibriumPair.tsupport_subset_iUnion_minimizerSet`,
  `Papers.«arxiv-2405.01424».IsEquilibriumPair.eq_equilibriumMinCost_sub_sq`.
- `Papers.«arxiv-2405.01424».IsEquilibriumPair.minimizerSet_eq_paraboloidSet`,
  `Papers.«arxiv-2405.01424».IsEquilibriumPair.eq_bubbleDensity_apply`,
  `Papers.«arxiv-2405.01424».IsEquilibriumPair.eq_bubbleDensity`,
  `Papers.«arxiv-2405.01424».IsEquilibriumPair.minimizerSet_eq_bubbleSet`.
- `Papers.«arxiv-2405.01424».IsEquilibriumPair.support_fiber_subset_minimizerSet`,
  `Papers.«arxiv-2405.01424».IsEquilibriumPair.setIntegral_minimizerSet_eq_weight`,
  `Papers.«arxiv-2405.01424».IsEquilibriumPair.setIntegral_parabola_eq_weight`,
  `Papers.«arxiv-2405.01424».IsEquilibriumPair.bubbleMassMap_equilibriumMinCost_eq`,
  `Papers.«arxiv-2405.01424».IsEquilibriumPair.minimizerSet_eq_support_fiber`.
- `Papers.«arxiv-2405.01424».bubbleTransportMap`,
  `Papers.«arxiv-2405.01424».bubbleTransportMap_def`,
  `Papers.«arxiv-2405.01424».bubbleTransportMap_eq_of_mem_interior`,
  `Papers.«arxiv-2405.01424».measurable_bubbleTransportMap`,
  `Papers.«arxiv-2405.01424».bubbleEquilibriumMeasure`,
  `Papers.«arxiv-2405.01424».bubbleEquilibriumMeasure_def`,
  `Papers.«arxiv-2405.01424».map_bubbleTransportMap_eq_finiteProbMeasure`,
  `Papers.«arxiv-2405.01424».bubbleEquilibriumMeasure_eq_map_transport`,
  `Papers.«arxiv-2405.01424».bubbleSet_subset_minimizerSet_bubbleDensity`,
  `Papers.«arxiv-2405.01424».isEquilibriumPair_bubbleEquilibriumMeasure`,
  `Papers.«arxiv-2405.01424».isNashEquilibrium_bubbleEquilibriumMeasure`,
  `Papers.«arxiv-2405.01424».IsEquilibriumPair.eq_bubbleEquilibriumMeasure`.
- `Papers.«arxiv-2405.01424».exists_isEquilibriumPair_minimizerSet_ne_support_fiber`.

## Source correspondence

- `GraberZimmerman7-24-2024.tex` (`arXiv:2405.01424v2`, Section 2):
  - Lemma 2.2 (`\label{lem:support}`, lines 188–200) and lines 202–211:
    `equilibriumMinCost`,
    `IsEquilibriumPair.exists_eq_and_mem_tsupport_of_mem_support`,
    `IsEquilibriumPair.exists_mem_support_of_mem_tsupport`,
    `IsEquilibriumPair.tsupport_subset_iUnion_minimizerSet`,
    `IsEquilibriumPair.eq_equilibriumMinCost_sub_sq`.
  - Proposition 2.3 (`\label{pr:Ej paraboloid}`, lines 215–227):
    `IsEquilibriumPair.minimizerSet_eq_paraboloidSet`.
  - Corollary 2.4 (`\label{cor:f max fj}`, lines 229–232):
    `IsEquilibriumPair.eq_bubbleDensity`, `IsEquilibriumPair.minimizerSet_eq_bubbleSet`.
  - Proposition 2.5 (`\label{pr:Ej}`, lines 237–257):
    `IsEquilibriumPair.support_fiber_subset_minimizerSet`,
    `IsEquilibriumPair.setIntegral_minimizerSet_eq_weight`,
    `IsEquilibriumPair.setIntegral_parabola_eq_weight`,
    `IsEquilibriumPair.bubbleMassMap_equilibriumMinCost_eq`,
    `IsEquilibriumPair.minimizerSet_eq_support_fiber`,
    `exists_isEquilibriumPair_minimizerSet_ne_support_fiber`.
  - Converse pushforward construction and coupling uniqueness (lines 286–293, 298):
    `bubbleTransportMap`, `bubbleEquilibriumMeasure`,
    `map_bubbleTransportMap_eq_finiteProbMeasure`, `bubbleEquilibriumMeasure_eq_map_transport`,
    `isEquilibriumPair_bubbleEquilibriumMeasure`, `isNashEquilibrium_bubbleEquilibriumMeasure`,
    `IsEquilibriumPair.eq_bubbleEquilibriumMeasure`.
-/

public section

noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace Papers.arxiv_2405_01424

variable {n : ℕ}

/-! ### 1. Equilibrium minimum-cost vector and support characterization -/

/-- Minimum-cost vector `C = (C_1, ..., C_n)` in `EuclideanSpace ℝ (Fin n)` associated with
initial positions `x` and density `f`, with coordinates `C_j = minCost (x j) f`. -/
def equilibriumMinCost (x : Fin n → ℝ) (f : ℝ → ℝ) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun j ↦ minCost (x j) f

theorem equilibriumMinCost_def (x : Fin n → ℝ) (f : ℝ → ℝ) :
    equilibriumMinCost x f = WithLp.toLp 2 fun j ↦ minCost (x j) f := by rfl

@[simp, grind =]
theorem equilibriumMinCost_apply (x : Fin n → ℝ) (f : ℝ → ℝ) (j : Fin n) :
    equilibriumMinCost x f j = minCost (x j) f := by rfl

/-- Outside `Set.range x ×ˢ Set.univ`, any measure with first marginal `finiteProbMeasure x w`
assigns mass `0`. -/
private theorem measure_compl_range_prod_univ_eq_zero {x : Fin n → ℝ} {w : Fin n → ℝ}
    {π : Measure (ℝ × ℝ)} {ν : Measure ℝ}
    (hπ : TauCeti.IsCoupling π (MeasureTheory.finiteProbMeasure x w) ν) :
    π ((Set.range x)ᶜ ×ˢ Set.univ) = 0 := by
  have hclosed : IsClosed (Set.range x) := (Set.finite_range x).isClosed
  rw [hπ.measure_prod_univ hclosed.isOpen_compl.measurableSet,
    MeasureTheory.finiteProbMeasure_apply_of_measurableSingletonClass]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  have hnot : x j ∉ (Set.range x)ᶜ := fun h ↦ h ⟨j, rfl⟩
  rw [Set.indicator_of_notMem hnot, mul_zero]

/-- Every point `p ∈ π.support` of an equilibrium coupling `(π, f)` has first coordinate `x j` for
some `j` and second coordinate in `tsupport f`. -/
theorem IsEquilibriumPair.exists_eq_and_mem_tsupport_of_mem_support {x : Fin n → ℝ}
    {a : EuclideanSpace ℝ (Fin n)} {π : Measure (ℝ × ℝ)} {f : ℝ → ℝ}
    (h : IsEquilibriumPair x a π f) {p : ℝ × ℝ} (hp : p ∈ π.support) :
    (∃ j, p.1 = x j) ∧ p.2 ∈ tsupport f := by
  refine ⟨?_, ?_⟩
  · by_contra hnot
    have hp_mem : p ∈ (Set.range x)ᶜ ×ˢ (Set.univ : Set ℝ) :=
      ⟨fun ⟨j, hj⟩ ↦ hnot ⟨j, hj.symm⟩, trivial⟩
    have hopen : IsOpen ((Set.range x)ᶜ ×ˢ (Set.univ : Set ℝ)) :=
      (Set.finite_range x).isClosed.isOpen_compl.prod isOpen_univ
    exact Measure.subset_compl_support_of_isOpen hopen
      (measure_compl_range_prod_univ_eq_zero h.isCoupling) hp_mem hp
  · rw [← h.isContinuousPdf.support_withDensity]
    set ν : Measure ℝ := volume.withDensity fun y ↦ ENNReal.ofReal (f y)
    by_contra hnot
    have hp_mem : p ∈ (Set.univ : Set ℝ) ×ˢ ν.supportᶜ := ⟨trivial, hnot⟩
    have hopen : IsOpen ((Set.univ : Set ℝ) ×ˢ ν.supportᶜ) :=
      isOpen_univ.prod Measure.isOpen_compl_support
    have hzero : π ((Set.univ : Set ℝ) ×ˢ ν.supportᶜ) = 0 := by
      rw [h.isCoupling.measure_univ_prod Measure.isOpen_compl_support.measurableSet]
      exact Measure.measure_compl_support
    exact Measure.subset_compl_support_of_isOpen hopen hzero hp_mem hp

/-- Every point `y ∈ tsupport f` of an equilibrium density belongs to `{y | (x j, y) ∈ π.support}`
for at least one index `j`. -/
theorem IsEquilibriumPair.exists_mem_support_of_mem_tsupport {x : Fin n → ℝ}
    {a : EuclideanSpace ℝ (Fin n)} {π : Measure (ℝ × ℝ)} {f : ℝ → ℝ}
    (h : IsEquilibriumPair x a π f) {y : ℝ} (hy : y ∈ tsupport f) :
    ∃ j, (x j, y) ∈ π.support := by
  by_contra hnot
  push Not at hnot
  set ν : Measure ℝ := volume.withDensity fun z ↦ ENNReal.ofReal (f z)
  have hy_supp : y ∈ ν.support := by rwa [h.isContinuousPdf.support_withDensity]
  let V : Set ℝ := ⋂ j : Fin n, {z : ℝ | (x j, z) ∉ π.support}
  have hV_open : IsOpen V := isOpen_iInter_of_finite fun j ↦
    Measure.isOpen_compl_support.preimage (Continuous.prodMk_right (x j))
  have hyV : y ∈ V := Set.mem_iInter.mpr hnot
  have hslice_zero : ∀ j : Fin n, π ({x j} ×ˢ V) = 0 := fun j ↦ by
    refine measure_mono_null (fun p hp ↦ ?_) Measure.measure_compl_support
    rcases hp with ⟨hp1, hp2⟩
    rw [Set.mem_singleton_iff] at hp1
    have hjz : (x j, p.2) ∉ π.support := Set.mem_iInter.mp hp2 j
    rwa [← hp1] at hjz
  have hcov : (Set.univ : Set ℝ) ×ˢ V ⊆
      ((Set.range x)ᶜ ×ˢ Set.univ) ∪ ⋃ j : Fin n, ({x j} ×ˢ V) := by
    rintro ⟨u, z⟩ ⟨-, hz⟩
    by_cases hu : u ∈ Set.range x
    · rcases hu with ⟨j, rfl⟩
      exact Or.inr (Set.mem_iUnion.mpr ⟨j, rfl, hz⟩)
    · exact Or.inl ⟨hu, trivial⟩
  have hπV : π (Set.univ ×ˢ V) = 0 := by
    refine nonpos_iff_eq_zero.mp ((measure_mono hcov).trans ?_)
    refine (measure_union_le _ _).trans ?_
    rw [measure_compl_range_prod_univ_eq_zero h.isCoupling, zero_add]
    exact (measure_iUnion_fintype_le π _).trans (by simp [hslice_zero])
  have hνV : ν V = 0 := by
    rw [← h.isCoupling.measure_univ_prod hV_open.measurableSet]
    exact hπV
  exact Measure.subset_compl_support_of_isOpen hV_open hνV hyV hy_supp

/-- The topological support of an equilibrium density `f` is covered by the minimizer sets
`minimizerSet (x j) f`. -/
theorem IsEquilibriumPair.tsupport_subset_iUnion_minimizerSet {x : Fin n → ℝ}
    {a : EuclideanSpace ℝ (Fin n)} {π : Measure (ℝ × ℝ)} {f : ℝ → ℝ}
    (h : IsEquilibriumPair x a π f) :
    tsupport f ⊆ ⋃ j, minimizerSet (x j) f := by
  intro y hy
  obtain ⟨j, hj⟩ := h.exists_mem_support_of_mem_tsupport hy
  exact Set.mem_iUnion.mpr ⟨j, h.support_subset_minimizerSet hj⟩

/-- On `minimizerSet (x j) f`, an equilibrium density `f` equals the inverted parabola
`equilibriumMinCost x f j - (x j - y) ^ 2`. -/
theorem IsEquilibriumPair.eq_equilibriumMinCost_sub_sq {x : Fin n → ℝ}
    {a : EuclideanSpace ℝ (Fin n)} {π : Measure (ℝ × ℝ)} {f : ℝ → ℝ}
    (h : IsEquilibriumPair x a π f) {j : Fin n} {y : ℝ} (hy : y ∈ minimizerSet (x j) f) :
    f y = equilibriumMinCost x f j - (x j - y) ^ 2 := by
  have hcost := costJ_eq_minCost_of_mem_minimizerSet h.isContinuousPdf.nonneg hy
  rw [costJ_apply, ← equilibriumMinCost_apply] at hcost
  linarith

/-! ### 2. Paraboloid envelope and active-set identification -/

/-- Paraboloid upper-envelope characterization of `minimizerSet (x j) f` for an equilibrium pair.
-/
theorem IsEquilibriumPair.minimizerSet_eq_paraboloidSet {x : Fin n → ℝ}
    {a : EuclideanSpace ℝ (Fin n)} {π : Measure (ℝ × ℝ)} {f : ℝ → ℝ}
    (h : IsEquilibriumPair x a π f) (j : Fin n) :
    minimizerSet (x j) f =
      {y | ∀ k, max (equilibriumMinCost x f k - (x k - y) ^ 2) 0 ≤
        equilibriumMinCost x f j - (x j - y) ^ 2} := by
  ext y
  simp only [Set.mem_ofPred_eq]
  refine ⟨fun hy k ↦ ?_, fun hy ↦ ?_⟩
  · rw [← h.eq_equilibriumMinCost_sub_sq hy]
    refine max_le ?_ (h.isContinuousPdf.nonneg y)
    have hle := minCost_le_costJ (x k) y h.isContinuousPdf.nonneg
    rw [costJ_apply, ← equilibriumMinCost_apply] at hle
    linarith
  · by_contra hnot
    have hlt_cost : equilibriumMinCost x f j < (x j - y) ^ 2 + f y := by
      have hle := minCost_le_costJ (x j) y h.isContinuousPdf.nonneg
      have hne : costJ (x j) y f ≠ minCost (x j) f := fun heq ↦
        hnot ((mem_minimizerSet_iff_costJ_eq_minCost h.isContinuousPdf.nonneg).mpr heq)
      rw [costJ_apply] at hle hne
      rw [equilibriumMinCost_apply]
      exact lt_of_le_of_ne hle hne.symm
    by_cases hmem : y ∈ ⋃ k, minimizerSet (x k) f
    · obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hmem
      have hfk := h.eq_equilibriumMinCost_sub_sq hk
      have hk_le := (le_max_left _ 0).trans (hy k)
      linarith
    · have hy_not_supp : y ∉ tsupport f := fun hts ↦
        hmem (h.tsupport_subset_iUnion_minimizerSet hts)
      have hfy : f y = 0 := image_eq_zero_of_notMem_tsupport hy_not_supp
      have hj_le := (le_max_right _ 0).trans (hy j)
      linarith

/-- Pointwise evaluation of an equilibrium density `f` as
`bubbleDensity x (equilibriumMinCost x f)`. -/
theorem IsEquilibriumPair.eq_bubbleDensity_apply {x : Fin n → ℝ}
    {a : EuclideanSpace ℝ (Fin n)} {π : Measure (ℝ × ℝ)} {f : ℝ → ℝ}
    (h : IsEquilibriumPair x a π f) (y : ℝ) :
    f y = bubbleDensity x (equilibriumMinCost x f) y := by
  refine le_antisymm ?_ ?_
  · by_cases hy : y ∈ tsupport f
    · obtain ⟨j, hj⟩ := Set.mem_iUnion.mp (h.tsupport_subset_iUnion_minimizerSet hy)
      have hfj := h.eq_equilibriumMinCost_sub_sq hj
      have hpar : bubbleParabola x (equilibriumMinCost x f) j y = f y := by
        rw [bubbleParabola_apply, hfj]
        ring
      rw [← hpar]
      exact bubbleParabola_le_bubbleDensity x (equilibriumMinCost x f) j y
    · rw [image_eq_zero_of_notMem_tsupport hy]
      exact zero_le_bubbleDensity x (equilibriumMinCost x f) y
  · rw [bubbleDensity_le_iff]
    refine ⟨h.isContinuousPdf.nonneg y, fun k ↦ ?_⟩
    have hle := minCost_le_costJ (x k) y h.isContinuousPdf.nonneg
    rw [costJ_apply, ← equilibriumMinCost_apply] at hle
    rw [bubbleParabola_apply]
    linarith [show (y - x k) ^ 2 = (x k - y) ^ 2 by ring]

/-- Every equilibrium density `f` coincides with the parabola envelope
`bubbleDensity x (equilibriumMinCost x f)`. -/
theorem IsEquilibriumPair.eq_bubbleDensity {x : Fin n → ℝ}
    {a : EuclideanSpace ℝ (Fin n)} {π : Measure (ℝ × ℝ)} {f : ℝ → ℝ}
    (h : IsEquilibriumPair x a π f) :
    f = bubbleDensity x (equilibriumMinCost x f) :=
  funext h.eq_bubbleDensity_apply

/-- For an equilibrium pair `(π, f)`, the minimizer set `minimizerSet (x j) f` coincides with the
active bubble set `bubbleSet x (equilibriumMinCost x f) j`. -/
theorem IsEquilibriumPair.minimizerSet_eq_bubbleSet {x : Fin n → ℝ}
    {a : EuclideanSpace ℝ (Fin n)} {π : Measure (ℝ × ℝ)} {f : ℝ → ℝ}
    (h : IsEquilibriumPair x a π f) (j : Fin n) :
    minimizerSet (x j) f = bubbleSet x (equilibriumMinCost x f) j := by
  ext y
  rw [mem_minimizerSet_iff_costJ_eq_minCost h.isContinuousPdf.nonneg, costJ_apply,
    ← equilibriumMinCost_apply, h.eq_bubbleDensity_apply y, mem_bubbleSet_iff,
    bubbleParabola_apply]
  have hsq : (x j - y) ^ 2 = (y - x j) ^ 2 := by ring
  rw [hsq]
  constructor <;> intro heq <;> linarith

/-! ### 3. Bubble mass conservation and fiber support identity -/

/-- Unconditional inclusion `{y | (x j, y) ∈ π.support} ⊆ minimizerSet (x j) f` for any
equilibrium pair. -/
theorem IsEquilibriumPair.support_fiber_subset_minimizerSet {x : Fin n → ℝ}
    {a : EuclideanSpace ℝ (Fin n)} {π : Measure (ℝ × ℝ)} {f : ℝ → ℝ}
    (h : IsEquilibriumPair x a π f) (j : Fin n) :
    {y | (x j, y) ∈ π.support} ⊆ minimizerSet (x j) f :=
  fun _ hy ↦ h.support_subset_minimizerSet hy

/-- Restriction of a vertical fiber `{x j} ×ˢ B` to `{x j} ×ˢ (B ∩ minimizerSet (x j) f)` leaves
equilibrium coupling mass unchanged. -/
private theorem measure_singleton_prod_eq_inter_minimizerSet {x : Fin n → ℝ}
    {a : EuclideanSpace ℝ (Fin n)} {π : Measure (ℝ × ℝ)} {f : ℝ → ℝ}
    (h : IsEquilibriumPair x a π f) (j : Fin n) (B : Set ℝ) :
    π ({x j} ×ˢ B) = π ({x j} ×ˢ (B ∩ minimizerSet (x j) f)) := by
  refine le_antisymm ?_ (measure_mono (Set.prod_mono Subset.rfl Set.inter_subset_left))
  have hcov : {x j} ×ˢ B ⊆
      ({x j} ×ˢ (B ∩ minimizerSet (x j) f)) ∪ {p : ℝ × ℝ | p.2 ∉ minimizerSet p.1 f} := by
    rintro ⟨u, y⟩ ⟨hu, hyB⟩
    rw [Set.mem_singleton_iff] at hu
    subst hu
    by_cases hyE : y ∈ minimizerSet (x j) f
    · exact Or.inl ⟨rfl, hyB, hyE⟩
    · exact Or.inr hyE
  have hnull : π {p : ℝ × ℝ | p.2 ∉ minimizerSet p.1 f} = 0 := h.ae_mem_minimizerSet
  calc
    π ({x j} ×ˢ B) ≤
        π ({x j} ×ˢ (B ∩ minimizerSet (x j) f)) + π {p : ℝ × ℝ | p.2 ∉ minimizerSet p.1 f} :=
      (measure_mono hcov).trans (measure_union_le _ _)
    _ = π ({x j} ×ˢ (B ∩ minimizerSet (x j) f)) := by rw [hnull, add_zero]

/-- Core bubble-mass identity `bubbleMass x (equilibriumMinCost x f) j = a j` for injective
initial positions and any weight vector `a`. -/
private theorem bubbleMass_equilibriumMinCost_eq {x : Fin n → ℝ}
    {a : EuclideanSpace ℝ (Fin n)} {π : Measure (ℝ × ℝ)} {f : ℝ → ℝ}
    (hx : Function.Injective x) (ha : MeasureTheory.IsWeightVec a.ofLp)
    (h : IsEquilibriumPair x a π f) (j : Fin n) :
    bubbleMass x (equilibriumMinCost x f) j = a j := by
  set C := equilibriumMinCost x f
  have hle : ∀ i : Fin n, a i ≤ bubbleMass x C i := fun i ↦ by
    have hmeasE : MeasurableSet (minimizerSet (x i) f) := by
      rw [h.minimizerSet_eq_bubbleSet i]
      exact measurableSet_bubbleSet x C i
    have hm_atom : MeasureTheory.finiteProbMeasure x a.ofLp {x i} = ENNReal.ofReal (a i) := by
      rw [MeasureTheory.finiteProbMeasure_apply_of_measurableSingletonClass]
      rw [Finset.sum_eq_single i]
      · simp
      · intro k _ hk
        have hnot : x k ∉ ({x i} : Set ℝ) := by simp [hx.ne hk]
        rw [Set.indicator_of_notMem hnot, mul_zero]
      · simp
    have hint_eq : ∫ y in minimizerSet (x i) f, f y = bubbleMass x C i := by
      rw [h.minimizerSet_eq_bubbleSet i, bubbleMass_def]
      exact setIntegral_congr_fun (measurableSet_bubbleSet x C i) fun y _ ↦
        h.eq_bubbleDensity_apply y
    have hπ_le : ENNReal.ofReal (a i) ≤ ENNReal.ofReal (bubbleMass x C i) := by
      calc
        ENNReal.ofReal (a i) = MeasureTheory.finiteProbMeasure x a.ofLp {x i} := hm_atom.symm
        _ = π ({x i} ×ˢ Set.univ) :=
          (h.isCoupling.measure_prod_univ (measurableSet_singleton (x i))).symm
        _ = π ({x i} ×ˢ (Set.univ ∩ minimizerSet (x i) f)) :=
          measure_singleton_prod_eq_inter_minimizerSet h i Set.univ
        _ = π ({x i} ×ˢ minimizerSet (x i) f) := by rw [Set.univ_inter]
        _ ≤ π (Set.univ ×ˢ minimizerSet (x i) f) :=
          measure_mono (Set.prod_mono (Set.subset_univ _) Subset.rfl)
        _ = (volume.withDensity fun y ↦ ENNReal.ofReal (f y)) (minimizerSet (x i) f) :=
          h.isCoupling.measure_univ_prod hmeasE
        _ = ENNReal.ofReal (∫ y in minimizerSet (x i) f, f y) :=
          h.isContinuousPdf.withDensity_apply hmeasE
        _ = ENNReal.ofReal (bubbleMass x C i) := by rw [hint_eq]
    exact (ENNReal.ofReal_le_ofReal_iff (bubbleMass_nonneg x C i)).mp hπ_le
  have hsum_eq : ∑ i : Fin n, a i = ∑ i : Fin n, bubbleMass x C i := by
    have ha1 : ∑ i : Fin n, a i = 1 := ha.sum_eq_one
    have hF1 : ∑ i : Fin n, bubbleMass x C i = 1 := by
      rw [← integral_bubbleDensity_eq_sum_bubbleMass hx C, ← h.eq_bubbleDensity,
        h.isContinuousPdf.integral_eq_one]
    exact ha1.trans hF1.symm
  exact ((Finset.sum_eq_sum_iff_of_le fun i _ ↦ hle i).mp hsum_eq j (Finset.mem_univ j)).symm

/-- For injective initial positions `x` and weight vector `a`, the equilibrium density `f`
integrates to `a j` over `minimizerSet (x j) f`. -/
theorem IsEquilibriumPair.setIntegral_minimizerSet_eq_weight {x : Fin n → ℝ}
    {a : EuclideanSpace ℝ (Fin n)} {π : Measure (ℝ × ℝ)} {f : ℝ → ℝ}
    (hx : Function.Injective x) (ha : MeasureTheory.IsWeightVec a.ofLp)
    (h : IsEquilibriumPair x a π f) (j : Fin n) :
    ∫ y in minimizerSet (x j) f, f y = a j := by
  have hint_eq : ∫ y in minimizerSet (x j) f, f y =
      bubbleMass x (equilibriumMinCost x f) j := by
    rw [h.minimizerSet_eq_bubbleSet j, bubbleMass_def]
    exact setIntegral_congr_fun (measurableSet_bubbleSet x (equilibriumMinCost x f) j)
      fun y _ ↦ h.eq_bubbleDensity_apply y
  rw [hint_eq]
  exact bubbleMass_equilibriumMinCost_eq hx ha h j

/-- For injective initial positions `x` and weight vector `a`, the `j`-th parabola integrates to
`a j` over `minimizerSet (x j) f`. -/
theorem IsEquilibriumPair.setIntegral_parabola_eq_weight {x : Fin n → ℝ}
    {a : EuclideanSpace ℝ (Fin n)} {π : Measure (ℝ × ℝ)} {f : ℝ → ℝ}
    (hx : Function.Injective x) (ha : MeasureTheory.IsWeightVec a.ofLp)
    (h : IsEquilibriumPair x a π f) (j : Fin n) :
    ∫ y in minimizerSet (x j) f, bubbleParabola x (equilibriumMinCost x f) j y = a j := by
  rw [h.minimizerSet_eq_bubbleSet j, ← bubbleMass_eq_integral_parabola]
  exact bubbleMass_equilibriumMinCost_eq hx ha h j

/-- For injective initial positions `x` and weight vector `a`, the minimum-cost vector
`equilibriumMinCost x f` of any equilibrium pair solves `bubbleMassMap x C = a`. -/
theorem IsEquilibriumPair.bubbleMassMap_equilibriumMinCost_eq {x : Fin n → ℝ}
    {a : EuclideanSpace ℝ (Fin n)} {π : Measure (ℝ × ℝ)} {f : ℝ → ℝ}
    (hx : Function.Injective x) (ha : MeasureTheory.IsWeightVec a.ofLp)
    (h : IsEquilibriumPair x a π f) :
    bubbleMassMap x (equilibriumMinCost x f) = a := by
  ext j
  rw [bubbleMassMap_apply]
  exact bubbleMass_equilibriumMinCost_eq hx ha h j

/-- When `x` is injective, `a` is a weight vector, and `0 < a j`, the minimizer set
`minimizerSet (x j) f` coincides with the support fiber `{y | (x j, y) ∈ π.support}`. -/
theorem IsEquilibriumPair.minimizerSet_eq_support_fiber {x : Fin n → ℝ}
    {a : EuclideanSpace ℝ (Fin n)} {π : Measure (ℝ × ℝ)} {f : ℝ → ℝ}
    (hx : Function.Injective x) (ha : MeasureTheory.IsWeightVec a.ofLp)
    (h : IsEquilibriumPair x a π f) {j : Fin n} (haj : 0 < a j) :
    minimizerSet (x j) f = {y | (x j, y) ∈ π.support} := by
  refine Set.Subset.antisymm ?_ (h.support_fiber_subset_minimizerSet j)
  set C := equilibriumMinCost x f
  have hmass : 0 < bubbleMass x C j := by
    rwa [bubbleMass_equilibriumMinCost_eq hx ha h j]
  have hne : (bubbleSet x C j).Nonempty := nonempty_bubbleSet_of_bubbleMass_pos hmass
  have hlt : bubbleLeft x C j < bubbleRight x C j :=
    bubbleLeft_lt_bubbleRight_of_bubbleMass_pos hmass
  have hIoo_sub :
      Set.Ioo (bubbleLeft x C j) (bubbleRight x C j) ⊆ {y | (x j, y) ∈ π.support} := by
    intro y hy
    have hy_int : y ∈ interior (bubbleSet x C j) := by
      rwa [bubbleSet_eq_Icc hne, interior_Icc]
    have hy_bub : y ∈ bubbleSet x C j := interior_subset hy_int
    have hf_pos : 0 < f y := by
      rw [h.eq_bubbleDensity_apply y, ← mem_bubbleSet_iff.mp hy_bub]
      exact bubbleParabola_pos_of_mem_interior_bubbleSet hy_int
    have hy_tsupp : y ∈ tsupport f := subset_tsupport f (ne_of_gt hf_pos)
    obtain ⟨k, hk⟩ := h.exists_mem_support_of_mem_tsupport hy_tsupp
    have hk_bub : y ∈ bubbleSet x C k := by
      rw [← h.minimizerSet_eq_bubbleSet k]
      exact h.support_subset_minimizerSet hk
    have hkj : k = j := by
      by_contra hne_kj
      exact notMem_bubbleSet_of_mem_interior_bubbleSet (hx.ne hne_kj) hy_int hk_bub
    rwa [hkj] at hk
  have hclosed : IsClosed {y | (x j, y) ∈ π.support} :=
    Measure.isClosed_support.preimage (Continuous.prodMk_right (x j))
  rw [h.minimizerSet_eq_bubbleSet j, bubbleSet_eq_Icc hne, ← closure_Ioo hlt.ne]
  exact closure_minimal hIoo_sub hclosed

/-! ### 4. Converse pushforward construction and coupling uniqueness -/

/-- Transport map sending every `y ∈ interior (bubbleSet x C j)` to `x j` (defaulting to `x 0`
outside the interiors). -/
def bubbleTransportMap (x : Fin n → ℝ) [NeZero n] (C : EuclideanSpace ℝ (Fin n)) (y : ℝ) : ℝ :=
  have := Classical.propDecidable (∃ j, y ∈ interior (bubbleSet x C j))
  if h : ∃ j, y ∈ interior (bubbleSet x C j) then x h.choose else x 0

theorem bubbleTransportMap_def (x : Fin n → ℝ) [NeZero n] (C : EuclideanSpace ℝ (Fin n))
    (y : ℝ) :
    bubbleTransportMap x C y =
      have := Classical.propDecidable (∃ j, y ∈ interior (bubbleSet x C j))
      if h : ∃ j, y ∈ interior (bubbleSet x C j) then x h.choose else x 0 := by rfl

/-- When `x` is injective, `bubbleTransportMap x C` maps every `y ∈ interior (bubbleSet x C j)` to
`x j`. -/
theorem bubbleTransportMap_eq_of_mem_interior {x : Fin n → ℝ} [NeZero n]
    (hx : Function.Injective x) {C : EuclideanSpace ℝ (Fin n)} {j : Fin n} {y : ℝ}
    (hy : y ∈ interior (bubbleSet x C j)) :
    bubbleTransportMap x C y = x j := by
  rw [bubbleTransportMap_def]
  split_ifs with hex
  · have hk : y ∈ bubbleSet x C hex.choose := interior_subset hex.choose_spec
    have heq : hex.choose = j := by
      by_contra hne
      exact notMem_bubbleSet_of_mem_interior_bubbleSet (hx.ne hne) hy hk
    rw [heq]
  · exact (hex ⟨j, hy⟩).elim

/-- When `x` is injective, `bubbleTransportMap x C` is Borel measurable on `ℝ`. -/
theorem measurable_bubbleTransportMap {x : Fin n → ℝ} [NeZero n]
    (hx : Function.Injective x) (C : EuclideanSpace ℝ (Fin n)) :
    Measurable (bubbleTransportMap x C) := by
  intro S _
  have hpre : bubbleTransportMap x C ⁻¹' S =
      (⋃ j : Fin n, {y : ℝ | x j ∈ S} ∩ interior (bubbleSet x C j)) ∪
        ({y : ℝ | x 0 ∈ S} ∩ ⋂ j : Fin n, (interior (bubbleSet x C j))ᶜ) := by
    ext y
    by_cases hex : ∃ j, y ∈ interior (bubbleSet x C j)
    · rcases hex with ⟨j, hyj⟩
      have hTy : bubbleTransportMap x C y = x j :=
        bubbleTransportMap_eq_of_mem_interior hx hyj
      constructor
      · intro hyS
        rw [Set.mem_preimage, hTy] at hyS
        exact Or.inl (Set.mem_iUnion.mpr ⟨j, hyS, hyj⟩)
      · rintro (h1 | ⟨_, h2⟩)
        · obtain ⟨k, hxk, hyk⟩ := Set.mem_iUnion.mp h1
          have hkj : k = j := by
            by_contra hne
            exact notMem_bubbleSet_of_mem_interior_bubbleSet (hx.ne hne) hyj (interior_subset hyk)
          rw [Set.mem_preimage, hTy, ← hkj]
          exact hxk
        · exact (Set.mem_iInter.mp h2 j hyj).elim
    · have hTy : bubbleTransportMap x C y = x 0 := by
        simp [bubbleTransportMap_def, hex]
      push Not at hex
      constructor
      · intro hyS
        rw [Set.mem_preimage, hTy] at hyS
        exact Or.inr ⟨hyS, Set.mem_iInter.mpr hex⟩
      · rintro (h1 | ⟨hx0, _⟩)
        · obtain ⟨k, _, hyk⟩ := Set.mem_iUnion.mp h1
          exact (hex k hyk).elim
        · rw [Set.mem_preimage, hTy]
          exact hx0
  rw [hpre]
  exact MeasurableSet.union
    (MeasurableSet.iUnion fun j ↦
      (MeasurableSet.const (x j ∈ S)).inter isOpen_interior.measurableSet)
    ((MeasurableSet.const (x 0 ∈ S)).inter
      (MeasurableSet.iInter fun j ↦ isOpen_interior.measurableSet.compl))

/-- Equilibrium coupling measure `∑ j, ((volume.withDensity f^(C)).restrict E_j^(C)).map (x_j, ·)`
constructed from parameter vector `C`. -/
def bubbleEquilibriumMeasure (x : Fin n → ℝ) (C : EuclideanSpace ℝ (Fin n)) : Measure (ℝ × ℝ) :=
  ∑ j, ((volume.withDensity fun y ↦ ENNReal.ofReal (bubbleDensity x C y)).restrict
    (bubbleSet x C j)).map (Prod.mk (x j))

theorem bubbleEquilibriumMeasure_def (x : Fin n → ℝ) (C : EuclideanSpace ℝ (Fin n)) :
    bubbleEquilibriumMeasure x C =
      ∑ j, ((volume.withDensity fun y ↦ ENNReal.ofReal (bubbleDensity x C y)).restrict
        (bubbleSet x C j)).map (Prod.mk (x j)) := by rfl

/-- Evaluation of a `Fin n`-indexed sum of measures on any set. -/
private theorem finset_sum_measure_apply {α : Type*} [MeasurableSpace α]
    (μ : Fin n → Measure α) (S : Set α) :
    (∑ j, μ j) S = ∑ j, μ j S := by
  simp only [sum_apply]

/-- Mass of `bubbleSet x C j` under `volume.withDensity (ENNReal.ofReal ∘ bubbleDensity x C)`
equals `ENNReal.ofReal (bubbleMass x C j)`. -/
private theorem withDensity_bubbleDensity_bubbleSet_eq (x : Fin n → ℝ)
    (C : EuclideanSpace ℝ (Fin n)) (j : Fin n) :
    (volume.withDensity fun y ↦ ENNReal.ofReal (bubbleDensity x C y)) (bubbleSet x C j) =
      ENNReal.ofReal (bubbleMass x C j) := by
  rw [withDensity_apply _ (measurableSet_bubbleSet x C j),
    ← ofReal_integral_eq_lintegral_ofReal (integrableOn_bubbleDensity_bubbleSet x C j)
      (Filter.Eventually.of_forall (zero_le_bubbleDensity x C)),
    bubbleMass_def]

/-- Boundary `bubbleSet x C j \ interior (bubbleSet x C j)` has Lebesgue measure zero. -/
private theorem volume_bubbleSet_diff_interior_eq_zero (x : Fin n → ℝ)
    (C : EuclideanSpace ℝ (Fin n)) (j : Fin n) :
    volume (bubbleSet x C j \ interior (bubbleSet x C j)) = 0 := by
  rcases bubbleSet_eq_empty_or_singleton_or_Icc x C j with hemp | ⟨p, hp⟩ | ⟨α, β, _, hIcc⟩
  · simp [hemp]
  · rw [hp]
    exact measure_mono_null Set.sdiff_subset Real.volume_singleton
  · rw [hIcc, interior_Icc]
    have hsub : Set.Icc α β \ Set.Ioo α β ⊆ ({α, β} : Set ℝ) := by
      rintro y ⟨⟨h1, h2⟩, hnot⟩
      rw [Set.mem_Ioo, not_and_or, not_lt, not_lt] at hnot
      rcases hnot with hle | hge
      · exact Set.mem_insert_iff.mpr (Or.inl (le_antisymm hle h1))
      · exact Set.mem_insert_iff.mpr (Or.inr (Set.mem_singleton_iff.mpr (le_antisymm h2 hge)))
    exact measure_mono_null hsub ((Set.toFinite ({α, β} : Set ℝ)).countable.measure_zero volume)

/-- Restricting `volume.withDensity (ENNReal.ofReal ∘ bubbleDensity x C)` to `bubbleSet x C j`
agrees with restricting to `interior (bubbleSet x C j)`. -/
private theorem restrict_bubbleSet_eq_restrict_interior (x : Fin n → ℝ)
    (C : EuclideanSpace ℝ (Fin n)) (j : Fin n) :
    (volume.withDensity fun y ↦ ENNReal.ofReal (bubbleDensity x C y)).restrict (bubbleSet x C j) =
      (volume.withDensity fun y ↦ ENNReal.ofReal (bubbleDensity x C y)).restrict
        (interior (bubbleSet x C j)) := by
  refine Measure.ext fun S hS ↦ ?_
  rw [Measure.restrict_apply hS, Measure.restrict_apply hS]
  refine le_antisymm ?_ (measure_mono (Set.inter_subset_inter_right S interior_subset))
  have hcov : S ∩ bubbleSet x C j ⊆
      (S ∩ interior (bubbleSet x C j)) ∪ (bubbleSet x C j \ interior (bubbleSet x C j)) := by
    rintro y ⟨hyS, hyE⟩
    by_cases hyI : y ∈ interior (bubbleSet x C j)
    · exact Or.inl ⟨hyS, hyI⟩
    · exact Or.inr ⟨hyE, hyI⟩
  have hnull : (volume.withDensity fun y ↦ ENNReal.ofReal (bubbleDensity x C y))
      (bubbleSet x C j \ interior (bubbleSet x C j)) = 0 :=
    withDensity_absolutelyContinuous volume _ (volume_bubbleSet_diff_interior_eq_zero x C j)
  calc
    (volume.withDensity fun y ↦ ENNReal.ofReal (bubbleDensity x C y)) (S ∩ bubbleSet x C j) ≤
        (volume.withDensity fun y ↦ ENNReal.ofReal (bubbleDensity x C y))
          (S ∩ interior (bubbleSet x C j)) +
        (volume.withDensity fun y ↦ ENNReal.ofReal (bubbleDensity x C y))
          (bubbleSet x C j \ interior (bubbleSet x C j)) :=
      (measure_mono hcov).trans (measure_union_le _ _)
    _ = (volume.withDensity fun y ↦ ENNReal.ofReal (bubbleDensity x C y))
          (S ∩ interior (bubbleSet x C j)) := by rw [hnull, add_zero]

/-- For injective `x`, `volume.withDensity (ENNReal.ofReal ∘ bubbleDensity x C)` decomposes into
its restrictions to the pairwise-disjoint interiors `interior (bubbleSet x C j)`. -/
private theorem withDensity_bubbleDensity_eq_sum_restrict_interior {x : Fin n → ℝ}
    (hx : Function.Injective x) (C : EuclideanSpace ℝ (Fin n)) :
    (volume.withDensity fun y ↦ ENNReal.ofReal (bubbleDensity x C y)) =
      ∑ j, (volume.withDensity fun y ↦ ENNReal.ofReal (bubbleDensity x C y)).restrict
        (interior (bubbleSet x C j)) := by
  set μ : Measure ℝ := volume.withDensity fun y ↦ ENNReal.ofReal (bubbleDensity x C y)
  refine Measure.ext fun S hS ↦ ?_
  rw [finset_sum_measure_apply]
  simp only [Measure.restrict_apply hS]
  have hdisj : Pairwise fun i j : Fin n ↦ Disjoint (S ∩ interior (bubbleSet x C i))
      (S ∩ interior (bubbleSet x C j)) := fun i j hij ↦
    Set.disjoint_left.mpr fun y ⟨_, hyi⟩ ⟨_, hyj⟩ ↦
      notMem_bubbleSet_of_mem_interior_bubbleSet (hx.ne hij.symm) hyi (interior_subset hyj)
  have hbiUnion : ∑ j : Fin n, μ (S ∩ interior (bubbleSet x C j)) =
      μ (⋃ j : Fin n, S ∩ interior (bubbleSet x C j)) := by
    rw [measure_iUnion hdisj fun j ↦ hS.inter isOpen_interior.measurableSet, tsum_fintype]
  rw [hbiUnion]
  refine le_antisymm ?_ (measure_mono (Set.iUnion_subset fun _ ↦ Set.inter_subset_left))
  have hcompl_out : μ (⋃ j : Fin n, bubbleSet x C j)ᶜ = 0 := by
    have hmeas : MeasurableSet (⋃ j : Fin n, bubbleSet x C j)ᶜ :=
      (MeasurableSet.iUnion fun j ↦ measurableSet_bubbleSet x C j).compl
    rw [withDensity_apply _ hmeas]
    have hzero : ∀ y ∈ (⋃ j : Fin n, bubbleSet x C j)ᶜ,
        ENNReal.ofReal (bubbleDensity x C y) = 0 := fun y hy ↦ by
      simp [bubbleDensity_eq_zero_of_notMem_iUnion_bubbleSet hy]
    rw [setLIntegral_congr_fun hmeas hzero, lintegral_zero]
  have hbd_zero : μ (⋃ j : Fin n, bubbleSet x C j \ interior (bubbleSet x C j)) = 0 := by
    refine nonpos_iff_eq_zero.mp ((measure_iUnion_fintype_le μ _).trans ?_)
    have hj0 : ∀ j : Fin n, μ (bubbleSet x C j \ interior (bubbleSet x C j)) = 0 := fun j ↦
      withDensity_absolutelyContinuous volume _ (volume_bubbleSet_diff_interior_eq_zero x C j)
    simp [hj0]
  have hcov : S ⊆
      (⋃ j : Fin n, S ∩ interior (bubbleSet x C j)) ∪
        ((⋃ j : Fin n, bubbleSet x C j)ᶜ ∪
          ⋃ j : Fin n, (bubbleSet x C j \ interior (bubbleSet x C j))) := by
    intro y hyS
    by_cases hyU : y ∈ ⋃ j : Fin n, bubbleSet x C j
    · obtain ⟨j, hyj⟩ := Set.mem_iUnion.mp hyU
      by_cases hyI : y ∈ interior (bubbleSet x C j)
      · exact Or.inl (Set.mem_iUnion.mpr ⟨j, hyS, hyI⟩)
      · exact Or.inr (Or.inr (Set.mem_iUnion.mpr ⟨j, hyj, hyI⟩))
    · exact Or.inr (Or.inl hyU)
  calc
    μ S ≤ μ (⋃ j : Fin n, S ∩ interior (bubbleSet x C j)) +
        (μ (⋃ j : Fin n, bubbleSet x C j)ᶜ +
          μ (⋃ j : Fin n, bubbleSet x C j \ interior (bubbleSet x C j))) := by
      refine (measure_mono hcov).trans ((measure_union_le _ _).trans ?_)
      gcongr
      exact measure_union_le _ _
    _ = μ (⋃ j : Fin n, S ∩ interior (bubbleSet x C j)) := by
      rw [hcompl_out, hbd_zero, add_zero, add_zero]

/-- For injective `x`, `volume.withDensity (ENNReal.ofReal ∘ bubbleDensity x C)` equals the sum of
its restrictions to `bubbleSet x C j`. -/
private theorem withDensity_bubbleDensity_eq_sum_restrict {x : Fin n → ℝ}
    (hx : Function.Injective x) (C : EuclideanSpace ℝ (Fin n)) :
    (volume.withDensity fun y ↦ ENNReal.ofReal (bubbleDensity x C y)) =
      ∑ j, (volume.withDensity fun y ↦ ENNReal.ofReal (bubbleDensity x C y)).restrict
        (bubbleSet x C j) := by
  conv_lhs => rw [withDensity_bubbleDensity_eq_sum_restrict_interior hx C]
  exact Finset.sum_congr rfl fun j _ ↦ (restrict_bubbleSet_eq_restrict_interior x C j).symm

/-- Pushing `volume.withDensity (ENNReal.ofReal ∘ bubbleDensity x C)` forward through
`bubbleTransportMap x C` yields `MeasureTheory.finiteProbMeasure x (bubbleMassMap x C).ofLp`. -/
theorem map_bubbleTransportMap_eq_finiteProbMeasure {x : Fin n → ℝ} [NeZero n]
    (hx : Function.Injective x) (C : EuclideanSpace ℝ (Fin n)) :
    (volume.withDensity fun y ↦ ENNReal.ofReal (bubbleDensity x C y)).map
        (bubbleTransportMap x C) =
      MeasureTheory.finiteProbMeasure x (bubbleMassMap x C).ofLp := by
  set μ : Measure ℝ := volume.withDensity fun y ↦ ENNReal.ofReal (bubbleDensity x C y)
  refine Measure.ext fun S hS ↦ ?_
  rw [Measure.map_apply (measurable_bubbleTransportMap hx C) hS,
    MeasureTheory.finiteProbMeasure_apply x _ hS]
  have hμ_sum : μ (bubbleTransportMap x C ⁻¹' S) =
      ∑ j : Fin n, (μ.restrict (interior (bubbleSet x C j)))
        (bubbleTransportMap x C ⁻¹' S) := by
    have h1 := congr_arg (fun ν : Measure ℝ ↦ ν (bubbleTransportMap x C ⁻¹' S))
      (withDensity_bubbleDensity_eq_sum_restrict_interior hx C)
    exact h1.trans (finset_sum_measure_apply _ _)
  rw [hμ_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Measure.restrict_apply ((measurable_bubbleTransportMap hx C) hS)]
  by_cases hxj : x j ∈ S
  · have heq : bubbleTransportMap x C ⁻¹' S ∩ interior (bubbleSet x C j) =
        interior (bubbleSet x C j) := by
      ext y
      simp only [Set.mem_inter_iff, Set.mem_preimage, and_iff_right_iff_imp]
      intro hy
      rwa [bubbleTransportMap_eq_of_mem_interior hx hy]
    rw [heq, ← Measure.restrict_apply_univ, ← restrict_bubbleSet_eq_restrict_interior,
      Measure.restrict_apply_univ, withDensity_bubbleDensity_bubbleSet_eq,
      Set.indicator_of_mem hxj, Pi.one_apply, mul_one, ← bubbleMassMap_apply]
  · have heq : bubbleTransportMap x C ⁻¹' S ∩ interior (bubbleSet x C j) = ∅ := by
      ext y
      simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_empty_iff_false, iff_false, not_and]
      intro hmem hy
      rw [bubbleTransportMap_eq_of_mem_interior hx hy] at hmem
      exact hxj hmem
    rw [heq, measure_empty, Set.indicator_of_notMem hxj, mul_zero]

/-- For injective `x` with `[NeZero n]`, `bubbleEquilibriumMeasure x C` equals the pushforward of
`volume.withDensity (ENNReal.ofReal ∘ bubbleDensity x C)` under
`y ↦ (bubbleTransportMap x C y, y)`. -/
theorem bubbleEquilibriumMeasure_eq_map_transport {x : Fin n → ℝ} [NeZero n]
    (hx : Function.Injective x) (C : EuclideanSpace ℝ (Fin n)) :
    bubbleEquilibriumMeasure x C =
      (volume.withDensity fun y ↦ ENNReal.ofReal (bubbleDensity x C y)).map
        (fun y ↦ (bubbleTransportMap x C y, y)) := by
  set μ : Measure ℝ := volume.withDensity fun y ↦ ENNReal.ofReal (bubbleDensity x C y)
  have hg : Measurable fun y ↦ (bubbleTransportMap x C y, y) :=
    (measurable_bubbleTransportMap hx C).prodMk measurable_id
  refine Measure.ext fun P hP ↦ ?_
  rw [bubbleEquilibriumMeasure_def, finset_sum_measure_apply, Measure.map_apply hg hP]
  have hμ_sum : μ ((fun y ↦ (bubbleTransportMap x C y, y)) ⁻¹' P) =
      ∑ j : Fin n, (μ.restrict (interior (bubbleSet x C j)))
        ((fun y ↦ (bubbleTransportMap x C y, y)) ⁻¹' P) := by
    have h1 := congr_arg
      (fun ν : Measure ℝ ↦ ν ((fun y ↦ (bubbleTransportMap x C y, y)) ⁻¹' P))
      (withDensity_bubbleDensity_eq_sum_restrict_interior hx C)
    exact h1.trans (finset_sum_measure_apply _ _)
  rw [hμ_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [restrict_bubbleSet_eq_restrict_interior x C j,
    Measure.map_apply (Continuous.prodMk_right (x j)).measurable hP,
    Measure.restrict_apply ((Continuous.prodMk_right (x j)).measurable hP),
    Measure.restrict_apply (hg hP)]
  congr 1
  ext y
  simp only [Set.mem_inter_iff, Set.mem_preimage]
  refine ⟨fun ⟨hp, hy⟩ ↦ ⟨?_, hy⟩, fun ⟨hp, hy⟩ ↦ ⟨?_, hy⟩⟩
  · rwa [bubbleTransportMap_eq_of_mem_interior hx hy]
  · rwa [bubbleTransportMap_eq_of_mem_interior hx hy] at hp

/-- Every point of `bubbleSet x C j` is a global minimizer of `costJ (x j) · (bubbleDensity x C)`.
-/
theorem bubbleSet_subset_minimizerSet_bubbleDensity (x : Fin n → ℝ)
    (C : EuclideanSpace ℝ (Fin n)) (j : Fin n) :
    bubbleSet x C j ⊆ minimizerSet (x j) (bubbleDensity x C) := by
  intro y hy
  rw [mem_minimizerSet_iff]
  intro z
  have hy_eq : C j - (y - x j) ^ 2 = bubbleDensity x C y := by
    simpa [bubbleParabola_apply] using mem_bubbleSet_iff.mp hy
  have hz_le : C j - (z - x j) ^ 2 ≤ bubbleDensity x C z := by
    simpa [bubbleParabola_apply] using bubbleParabola_le_bubbleDensity x C j z
  rw [costJ_apply, costJ_apply]
  linarith [show (x j - y) ^ 2 = (y - x j) ^ 2 by ring,
    show (x j - z) ^ 2 = (z - x j) ^ 2 by ring]

/-- Evaluation of `((μ.restrict E).map (Prod.mk z))` on a measurable rectangle `A ×ˢ B`. -/
private theorem map_prodMk_restrict_apply_prod {μ : Measure ℝ} (z : ℝ) (E : Set ℝ)
    {A B : Set ℝ} (hA : MeasurableSet A) (hB : MeasurableSet B) :
    ((μ.restrict E).map (Prod.mk z)) (A ×ˢ B) = μ (B ∩ E) * A.indicator 1 z := by
  rw [Measure.map_apply (Continuous.prodMk_right z).measurable (hA.prod hB),
    Measure.restrict_apply ((Continuous.prodMk_right z).measurable (hA.prod hB))]
  by_cases hz : z ∈ A
  · have hpre : Prod.mk z ⁻¹' (A ×ˢ B) = B := by ext y; simp [hz]
    rw [hpre, Set.indicator_of_mem hz, Pi.one_apply, mul_one]
  · have hpre : Prod.mk z ⁻¹' (A ×ˢ B) = ∅ := by ext y; simp [hz]
    rw [hpre, Set.empty_inter, measure_empty, Set.indicator_of_notMem hz, mul_zero]

/-- Converse equilibrium synthesis: if `x` is injective, `a` is a weight vector, and
`bubbleMassMap x C = a`, then `(bubbleEquilibriumMeasure x C, bubbleDensity x C)` is an
equilibrium pair. -/
theorem isEquilibriumPair_bubbleEquilibriumMeasure {x : Fin n → ℝ}
    {a C : EuclideanSpace ℝ (Fin n)} (hx : Function.Injective x)
    (ha : MeasureTheory.IsWeightVec a.ofLp) (hC : bubbleMassMap x C = a) :
    IsEquilibriumPair x a (bubbleEquilibriumMeasure x C) (bubbleDensity x C) := by
  have hCj : ∀ j : Fin n, bubbleMass x C j = a j := fun j ↦ by
    rw [← bubbleMassMap_apply, hC]
  have hsum : ∑ j : Fin n, bubbleMass x C j = 1 := by
    simp_rw [hCj]
    exact ha.sum_eq_one
  rw [isEquilibriumPair_iff]
  refine ⟨isContinuousPdf_bubbleDensity hx hsum, ?_, ?_⟩
  · refine TauCeti.isCoupling_of_measure_prod_univ_of_measure_univ_prod
      (fun s hs ↦ ?_) (fun t ht ↦ ?_)
    · rw [bubbleEquilibriumMeasure_def, finset_sum_measure_apply,
        MeasureTheory.finiteProbMeasure_apply x a.ofLp hs]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [map_prodMk_restrict_apply_prod (x j) _ hs MeasurableSet.univ, Set.univ_inter,
        withDensity_bubbleDensity_bubbleSet_eq, hCj j]
    · rw [bubbleEquilibriumMeasure_def, finset_sum_measure_apply]
      have h1 := congr_arg (fun ν : Measure ℝ ↦ ν t)
        (withDensity_bubbleDensity_eq_sum_restrict hx C)
      rw [h1, finset_sum_measure_apply]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [map_prodMk_restrict_apply_prod (x j) _ MeasurableSet.univ ht,
        Set.indicator_univ, Pi.one_apply, mul_one, Measure.restrict_apply ht]
  · have hclosed_min : IsClosed {p : ℝ × ℝ | p.2 ∈ minimizerSet p.1 (bubbleDensity x C)} := by
      have heq : {p : ℝ × ℝ | p.2 ∈ minimizerSet p.1 (bubbleDensity x C)} =
          ⋂ z : ℝ, {p : ℝ × ℝ | (p.1 - p.2) ^ 2 + bubbleDensity x C p.2 ≤
            (p.1 - z) ^ 2 + bubbleDensity x C z} := by ext p; simp
      rw [heq]
      have hcont := continuous_bubbleDensity x C
      exact isClosed_iInter fun z ↦ isClosed_le (by fun_prop) (by fun_prop)
    have hmeas_bad : MeasurableSet {p : ℝ × ℝ | p.2 ∉ minimizerSet p.1 (bubbleDensity x C)} :=
      hclosed_min.isOpen_compl.measurableSet
    change (bubbleEquilibriumMeasure x C)
      {p : ℝ × ℝ | p.2 ∉ minimizerSet p.1 (bubbleDensity x C)} = 0
    rw [bubbleEquilibriumMeasure_def, finset_sum_measure_apply]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [Measure.map_apply (Continuous.prodMk_right (x j)).measurable hmeas_bad,
      Measure.restrict_apply ((Continuous.prodMk_right (x j)).measurable hmeas_bad)]
    have hemp : Prod.mk (x j) ⁻¹' {p : ℝ × ℝ | p.2 ∉ minimizerSet p.1 (bubbleDensity x C)} ∩
        bubbleSet x C j = ∅ := by
      ext y
      simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_empty_iff_false,
        iff_false, not_and]
      intro hnot hy
      exact (hnot (bubbleSet_subset_minimizerSet_bubbleDensity x C j hy)).elim
    rw [hemp, measure_empty]

/-- If `x` is injective, `a` is a weight vector, and `bubbleMassMap x C = a`, then
`bubbleEquilibriumMeasure x C` is a Nash equilibrium. -/
theorem isNashEquilibrium_bubbleEquilibriumMeasure {x : Fin n → ℝ}
    {a C : EuclideanSpace ℝ (Fin n)} (hx : Function.Injective x)
    (ha : MeasureTheory.IsWeightVec a.ofLp) (hC : bubbleMassMap x C = a) :
    IsNashEquilibrium x a (bubbleEquilibriumMeasure x C) := by
  rw [isNashEquilibrium_iff]
  exact ⟨bubbleDensity x C, isEquilibriumPair_bubbleEquilibriumMeasure hx ha hC⟩

/-- Decomposition of `π (A ×ˢ B)` along the discrete initial support `Set.range x` when `x` is
injective. -/
private theorem measure_prod_eq_sum_singleton_prod {x : Fin n → ℝ} {w : Fin n → ℝ}
    {π : Measure (ℝ × ℝ)} {ν : Measure ℝ} (hx : Function.Injective x)
    (hπ : TauCeti.IsCoupling π (MeasureTheory.finiteProbMeasure x w) ν)
    {A B : Set ℝ} (hB : MeasurableSet B) :
    π (A ×ˢ B) = ∑ j : Fin n, π ({x j} ×ˢ B) * A.indicator 1 (x j) := by
  have hpart : A ×ˢ B =
      ((A ∩ (Set.range x)ᶜ) ×ˢ B) ∪ ⋃ j : Fin n, ((A ∩ {x j}) ×ˢ B) := by
    ext ⟨u, y⟩
    simp only [Set.mem_prod, Set.mem_union, Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_iUnion,
      Set.mem_singleton_iff]
    refine ⟨fun ⟨hu, hy⟩ ↦ ?_, fun h ↦ ?_⟩
    · by_cases hmem : u ∈ Set.range x
      · rcases hmem with ⟨j, rfl⟩
        exact Or.inr ⟨j, ⟨hu, rfl⟩, hy⟩
      · exact Or.inl ⟨⟨hu, hmem⟩, hy⟩
    · rcases h with ⟨⟨hu, _⟩, hy⟩ | ⟨j, ⟨hu, _⟩, hy⟩ <;> exact ⟨hu, hy⟩
  have hout : π ((A ∩ (Set.range x)ᶜ) ×ˢ B) = 0 :=
    measure_mono_null
      (Set.prod_mono Set.inter_subset_right (Set.subset_univ B))
      (measure_compl_range_prod_univ_eq_zero hπ)
  have hdisj : Pairwise fun i j : Fin n ↦
      Disjoint ((A ∩ {x i}) ×ˢ B) ((A ∩ {x j}) ×ˢ B) := fun i j hij ↦
    Set.disjoint_left.mpr fun ⟨u, _⟩ ⟨⟨_, hui⟩, _⟩ ⟨⟨_, huj⟩, _⟩ ↦ by
      rw [Set.mem_singleton_iff] at hui huj
      exact hx.ne hij (hui.symm.trans huj)
  have hinter_empty : ∀ j : Fin n, x j ∉ A → A ∩ {x j} = ∅ := fun j hxj ↦ by
    ext u
    simp only [Set.mem_inter_iff, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false,
      not_and]
    rintro hu rfl
    exact hxj hu
  have hmeas_piece : ∀ j : Fin n, MeasurableSet ((A ∩ {x j}) ×ˢ B) := fun j ↦ by
    by_cases hxj : x j ∈ A
    · rw [Set.inter_eq_right.mpr (Set.singleton_subset_iff.mpr hxj)]
      exact (measurableSet_singleton (x j)).prod hB
    · rw [hinter_empty j hxj, Set.empty_prod]
      exact MeasurableSet.empty
  have hunion : π (A ×ˢ B) = π (⋃ j : Fin n, ((A ∩ {x j}) ×ˢ B)) := by
    rw [hpart]
    refine le_antisymm ?_ (measure_mono Set.subset_union_right)
    calc
      π (((A ∩ (Set.range x)ᶜ) ×ˢ B) ∪ ⋃ j : Fin n, ((A ∩ {x j}) ×ˢ B)) ≤
          π ((A ∩ (Set.range x)ᶜ) ×ˢ B) + π (⋃ j : Fin n, ((A ∩ {x j}) ×ˢ B)) :=
        measure_union_le _ _
      _ = π (⋃ j : Fin n, ((A ∩ {x j}) ×ˢ B)) := by rw [hout, zero_add]
  rw [hunion, measure_iUnion hdisj hmeas_piece, tsum_fintype]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hxj : x j ∈ A
  · rw [Set.inter_eq_right.mpr (Set.singleton_subset_iff.mpr hxj),
      Set.indicator_of_mem hxj, Pi.one_apply, mul_one]
  · rw [hinter_empty j hxj, Set.empty_prod, measure_empty, Set.indicator_of_notMem hxj, mul_zero]

/-- For injective initial positions `x` and weight vector `a`, an equilibrium density `f` uniquely
determines its equilibrium coupling `π = bubbleEquilibriumMeasure x (equilibriumMinCost x f)`. -/
theorem IsEquilibriumPair.eq_bubbleEquilibriumMeasure {x : Fin n → ℝ}
    {a : EuclideanSpace ℝ (Fin n)} {π : Measure (ℝ × ℝ)} {f : ℝ → ℝ}
    (hx : Function.Injective x) (ha : MeasureTheory.IsWeightVec a.ofLp)
    (h : IsEquilibriumPair x a π f) :
    π = bubbleEquilibriumMeasure x (equilibriumMinCost x f) := by
  set C := equilibriumMinCost x f
  set ν : Measure ℝ := volume.withDensity fun y ↦ ENNReal.ofReal (bubbleDensity x C y)
  have hprob_m : IsProbabilityMeasure (MeasureTheory.finiteProbMeasure x a.ofLp) :=
    MeasureTheory.isProbabilityMeasure_finiteProbMeasure x ha
  have hprob_π : IsProbabilityMeasure π := h.isCoupling.isProbabilityMeasure
  have hν_eq : (volume.withDensity fun y ↦ ENNReal.ofReal (f y)) = ν := by
    rw [h.eq_bubbleDensity]
  refine Measure.ext_prod fun {A B} hA hB ↦ ?_
  rw [measure_prod_eq_sum_singleton_prod hx h.isCoupling hB,
    bubbleEquilibriumMeasure_def, finset_sum_measure_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_prodMk_restrict_apply_prod (x j) _ hA hB]
  congr 1
  have h1 : π ({x j} ×ˢ B) = π ({x j} ×ˢ (B ∩ bubbleSet x C j)) := by
    rw [← h.minimizerSet_eq_bubbleSet j]
    exact measure_singleton_prod_eq_inter_minimizerSet h j B
  have hmeasBE : MeasurableSet (B ∩ bubbleSet x C j) :=
    hB.inter (measurableSet_bubbleSet x C j)
  have h2 : ν (B ∩ bubbleSet x C j) =
      ∑ k : Fin n, π ({x k} ×ˢ (B ∩ bubbleSet x C j)) := by
    rw [← hν_eq, ← h.isCoupling.measure_univ_prod hmeasBE,
      measure_prod_eq_sum_singleton_prod hx h.isCoupling hmeasBE]
    simp
  have hk0 : ∀ k : Fin n, k ≠ j → π ({x k} ×ˢ (B ∩ bubbleSet x C j)) = 0 := fun k hk ↦ by
    rw [measure_singleton_prod_eq_inter_minimizerSet h k (B ∩ bubbleSet x C j),
      h.minimizerSet_eq_bubbleSet k]
    have hsub : {x k} ×ˢ (B ∩ bubbleSet x C j ∩ bubbleSet x C k) ⊆
        Set.univ ×ˢ (bubbleSet x C j ∩ bubbleSet x C k) :=
      Set.prod_mono (Set.subset_univ _) fun _ ⟨⟨_, hyj⟩, hyk⟩ ↦ ⟨hyj, hyk⟩
    have hmeas_inter : MeasurableSet (bubbleSet x C j ∩ bubbleSet x C k) :=
      (measurableSet_bubbleSet x C j).inter (measurableSet_bubbleSet x C k)
    have hnull : π (Set.univ ×ˢ (bubbleSet x C j ∩ bubbleSet x C k)) = 0 := by
      rw [h.isCoupling.measure_univ_prod hmeas_inter, hν_eq]
      exact withDensity_absolutelyContinuous volume _
        (volume_bubbleSet_inter_eq_zero C (hx.ne hk.symm))
    exact measure_mono_null hsub hnull
  rw [h1, h2, Finset.sum_eq_single j (fun k _ hk ↦ hk0 k hk) (by simp)]

/-! ### 5. Counterexample to fiber support equality at a zero-weight atom -/

/-- Two-point equilibrium witness with `StrictMono x`, `IsWeightVec a.ofLp`, and `a 1 = 0` for
which `minimizerSet (x 1) f` is nonempty while `{y | (x 1, y) ∈ π.support}` is empty, showing that
`0 < a j` cannot be omitted in `IsEquilibriumPair.minimizerSet_eq_support_fiber`. -/
theorem exists_isEquilibriumPair_minimizerSet_ne_support_fiber :
    ∃ (x : Fin 2 → ℝ) (a : EuclideanSpace ℝ (Fin 2)) (π : Measure (ℝ × ℝ))
      (f : ℝ → ℝ) (j : Fin 2),
      StrictMono x ∧ MeasureTheory.IsWeightVec a.ofLp ∧ IsEquilibriumPair x a π f ∧
        minimizerSet (x j) f ≠ {y | (x j, y) ∈ π.support} := by
  let r : ℝ := (3 / 4 : ℝ) ^ ((1 : ℝ) / 3)
  have hr_pos : 0 < r := Real.rpow_pos_of_pos (by norm_num) _
  have hr_cube : r ^ 3 = 3 / 4 := by
    have h1 : r ^ (3 : ℕ) = (3 / 4 : ℝ) ^ (((1 : ℝ) / 3) * (3 : ℝ)) := by
      rw [← Real.rpow_natCast r 3, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3 / 4)]
      norm_num
    norm_num at h1
    exact h1
  let x : Fin 2 → ℝ := ![0, 1]
  let a : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  let C : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![r ^ 2, 0]
  let f : ℝ → ℝ := bubbleDensity x C
  let π : Measure (ℝ × ℝ) := bubbleEquilibriumMeasure x C
  have hx : StrictMono x := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp [x] at hij ⊢
  have ha : MeasureTheory.IsWeightVec a.ofLp := by
    rw [MeasureTheory.isWeightVec_iff]
    refine ⟨fun i ↦ ?_, ?_⟩
    · fin_cases i <;> norm_num [a]
    · simp [Fin.sum_univ_two, a]
  have hE0 : bubbleSet x C 0 = Set.Icc (-r) r := by
    ext y
    rw [mem_bubbleSet_iff_le]
    have hpar0 : bubbleParabola x C 0 y = r ^ 2 - y ^ 2 := by
      simp [bubbleParabola_apply, x, C]
    have hpar1 : bubbleParabola x C 1 y = -(y - 1) ^ 2 := by
      simp [bubbleParabola_apply, x, C]
    constructor
    · rintro ⟨h0, -⟩
      rw [hpar0] at h0
      have hsq : y ^ 2 ≤ r ^ 2 := by linarith
      have habs : |y| ≤ r := by
        have h1 := Real.sqrt_le_sqrt hsq
        rwa [Real.sqrt_sq_eq_abs, Real.sqrt_sq hr_pos.le] at h1
      exact abs_le.mp habs
    · rintro ⟨h1, h2⟩
      have habs : |y| ≤ r := abs_le.mpr ⟨h1, h2⟩
      have hsq : y ^ 2 ≤ r ^ 2 := by nlinarith [sq_abs y]
      have hnn : 0 ≤ bubbleParabola x C 0 y := by rw [hpar0]; linarith
      refine ⟨hnn, fun i ↦ ?_⟩
      fin_cases i
      · exact le_rfl
      · have hle0 : bubbleParabola x C 1 y ≤ 0 := by
          rw [hpar1]; nlinarith [sq_nonneg (y - 1)]
        exact hle0.trans hnn
  have hmass0 : bubbleMass x C 0 = 1 := by
    rw [bubbleMass_eq_integral_parabola, hE0]
    have hcongr : ∫ y in Set.Icc (-r) r, bubbleParabola x C 0 y =
        ∫ y in Set.Icc (-r) r, (r ^ 2 - y ^ 2) := by
      refine setIntegral_congr_fun measurableSet_Icc fun y _ ↦ ?_
      simp [bubbleParabola_apply, x, C]
    rw [hcongr, MeasureTheory.integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by linarith)]
    let F : ℝ → ℝ := fun y ↦ r ^ 2 * y - y ^ 3 / 3
    have hderiv : ∀ y ∈ Set.uIcc (-r) r, HasDerivAt F (r ^ 2 - y ^ 2) y := fun y _ ↦ by
      have hd1 : HasDerivAt (fun t : ℝ ↦ r ^ 2 * t) (r ^ 2 * 1) y :=
        (hasDerivAt_id y).const_mul (r ^ 2)
      have hd2 : HasDerivAt (fun t : ℝ ↦ t ^ 3 / 3) (3 * y ^ 2 / 3) y := by
        simpa using (hasDerivAt_pow 3 y).div_const (3 : ℝ)
      convert hd1.sub hd2 using 1
      ring
    have hint : IntervalIntegrable (fun y ↦ r ^ 2 - y ^ 2) volume (-r) r :=
      (Continuous.intervalIntegrable (by fun_prop) (-r) r)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    dsimp [F]
    calc
      (r ^ 2 * r - r ^ 3 / 3) - (r ^ 2 * (-r) - (-r) ^ 3 / 3) = (4 / 3 : ℝ) * r ^ 3 := by ring
      _ = 1 := by rw [hr_cube]; norm_num
  have hmass1 : bubbleMass x C 1 = 0 :=
    bubbleMass_eq_zero_of_nonpos x (by simp [C])
  have hFC : bubbleMassMap x C = a := by
    ext i
    fin_cases i
    · simp [bubbleMassMap_apply, hmass0, a]
    · simp [bubbleMassMap_apply, hmass1, a]
  have heq_pair : IsEquilibriumPair x a π f :=
    isEquilibriumPair_bubbleEquilibriumMeasure hx.injective ha hFC
  refine ⟨x, a, π, f, 1, hx, ha, heq_pair, ?_⟩
  obtain ⟨y₀, hy₀⟩ := minimizerSet_nonempty (x 1) (continuous_bubbleDensity x C)
    (zero_le_bubbleDensity x C)
  intro hset_eq
  have hy₀_supp : (x 1, y₀) ∈ π.support := by
    have hmem : y₀ ∈ {y | (x 1, y) ∈ π.support} := hset_eq ▸ hy₀
    exact hmem
  let U : Set (ℝ × ℝ) := ({0} : Set ℝ)ᶜ ×ˢ Set.univ
  have hU_open : IsOpen U := isClosed_singleton.isOpen_compl.prod isOpen_univ
  have hy₀U : (x 1, y₀) ∈ U := ⟨by simp [x], trivial⟩
  have hπU : π U = 0 := by
    rw [heq_pair.isCoupling.measure_prod_univ isClosed_singleton.isOpen_compl.measurableSet,
      MeasureTheory.finiteProbMeasure_apply_of_measurableSingletonClass]
    simp [Fin.sum_univ_two, x, a]
  exact Measure.subset_compl_support_of_isOpen hU_open hπU hy₀U hy₀_supp

end Papers.arxiv_2405_01424
