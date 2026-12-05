module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Boris Alexeev, Dustin G. Mixon, "Compact
   majority-minority districts almost never exist", arXiv:2408.05832,
   https://arxiv.org/abs/2408.05832. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Set.Card
public import Mathlib.Topology.EMetricSpace.BoundedVariation
public import Papers.arxiv_2408_05832.PlanarDomains

import Mathlib.Analysis.Convex.Basic
import Mathlib.Data.Int.Interval
import Mathlib.Order.Interval.Finset.Defs

/-!
# Precinct and Census-Block Grid Geometry

Planar grid partitions, majority-minority voting district predicates, the squares-per-unit-length
lemma, and the large-set diameter lower bound for Alexeev-Mixon (`arXiv:2408.05832v1`) under
standard Lean axioms:

* The infinite axis-aligned grid partition of `R2` into half-open unit squares `unitPrecinct p`,
  their open interiors `unitPrecinctInterior p = interior (unitPrecinct p)`, and the `k × k`
  sub-grid of `1 / k`-side `censusBlock k q`s.
* The majority-minority district predicate `IsMajorityMinority` on finite populations.
* Squares-per-unit-length bound: every continuous curve of length at most `1` intersects at most
  `4` unit squares (and at most `4` open square interiors).
* Large-set diameter bound: if at most `c > 0` points (or individuals) lie in each unit square,
  every finite subset `B` satisfies `√(|B| / c) - 2 ≤ diam(B)`.

## Main declarations

* `Papers.«arxiv-2408.05832».unitPrecinct`, `Papers.«arxiv-2408.05832».unitPrecinctInterior`,
  `Papers.«arxiv-2408.05832».censusBlock`, `Papers.«arxiv-2408.05832».precinctCensusBlocks`.
* `Papers.«arxiv-2408.05832».IsMajorityMinority`,
  `Papers.«arxiv-2408.05832».isMajorityMinority_iff`.
* `Papers.«arxiv-2408.05832».card_unitPrecincts_inter_curve_le_four`,
  `Papers.«arxiv-2408.05832».squares_per_unit_length`.
* `Papers.«arxiv-2408.05832».large_set_has_large_diameter`,
  `Papers.«arxiv-2408.05832».diam_ge_sqrt_ncard_div_sub_two`,
  `Papers.«arxiv-2408.05832».diam_ge_censusBlock`.

## Source correspondence

* `main.tex` (`arXiv:2408.05832v1`):
  - Section 1 (majority-minority definition, line 50): `IsMajorityMinority`.
  - Section 2 (`\label{lem.squares per unit length}`, lines 132-141):
    `squares_per_unit_length`, `card_unitPrecincts_inter_curve_le_four`.
  - Section 2 (`\label{lem.large set has large diameter}`, lines 153-170):
    `large_set_has_large_diameter`, `diam_ge_sqrt_ncard_div_sub_two`, `diam_ge_censusBlock`.
-/

public section

namespace Papers.arxiv_2408_05832

open Bornology Function MeasureTheory Metric Set
open scoped ENNReal Pointwise

/-! ### 1. Precinct and Census-Block Grid Partition -/

/-- The half-open unit square precinct indexed by `p : ℤ × ℤ`:
`[p.1, p.1 + 1) × [p.2, p.2 + 1)`. -/
def unitPrecinct (p : ℤ × ℤ) : Set R2 :=
  {x : R2 | x 0 ∈ Ico (p.1 : ℝ) (p.1 + 1 : ℝ) ∧ x 1 ∈ Ico (p.2 : ℝ) (p.2 + 1 : ℝ)}

/-- The open interior of `unitPrecinct p`: `(p.1, p.1 + 1) × (p.2, p.2 + 1)`. -/
def unitPrecinctInterior (p : ℤ × ℤ) : Set R2 :=
  {x : R2 | x 0 ∈ Ioo (p.1 : ℝ) (p.1 + 1 : ℝ) ∧ x 1 ∈ Ioo (p.2 : ℝ) (p.2 + 1 : ℝ)}

/-- The half-open `1 / k`-side census block indexed by `b : ℤ × ℤ`:
`[b.1 / k, (b.1 + 1) / k) × [b.2 / k, (b.2 + 1) / k)`. -/
def censusBlock (k : ℕ) (b : ℤ × ℤ) : Set R2 :=
  {x : R2 | x 0 ∈ Ico ((b.1 : ℝ) / k) (((b.1 : ℝ) + 1) / k) ∧
    x 1 ∈ Ico ((b.2 : ℝ) / k) (((b.2 : ℝ) + 1) / k)}

@[simp]
theorem mem_unitPrecinct_iff (p : ℤ × ℤ) (x : R2) :
    x ∈ unitPrecinct p ↔
      ((p.1 : ℝ) ≤ x 0 ∧ x 0 < (p.1 : ℝ) + 1) ∧ ((p.2 : ℝ) ≤ x 1 ∧ x 1 < (p.2 : ℝ) + 1) := by
  rfl

@[simp]
theorem mem_unitPrecinctInterior_iff (p : ℤ × ℤ) (x : R2) :
    x ∈ unitPrecinctInterior p ↔
      ((p.1 : ℝ) < x 0 ∧ x 0 < (p.1 : ℝ) + 1) ∧ ((p.2 : ℝ) < x 1 ∧ x 1 < (p.2 : ℝ) + 1) := by
  rfl

@[simp]
theorem mem_censusBlock_iff (k : ℕ) (b : ℤ × ℤ) (x : R2) :
    x ∈ censusBlock k b ↔
      ((b.1 : ℝ) / k ≤ x 0 ∧ x 0 < ((b.1 : ℝ) + 1) / k) ∧
      ((b.2 : ℝ) / k ≤ x 1 ∧ x 1 < ((b.2 : ℝ) + 1) / k) := by
  rfl

/-- Every open precinct interior is contained in its half-open unit precinct. -/
theorem unitPrecinctInterior_subset_unitPrecinct (p : ℤ × ℤ) :
    unitPrecinctInterior p ⊆ unitPrecinct p :=
  fun _ hx ↦ ⟨Ioo_subset_Ico_self hx.1, Ioo_subset_Ico_self hx.2⟩

/-- The open precinct interior `unitPrecinctInterior p` is open in `R2`. -/
theorem isOpen_unitPrecinctInterior (p : ℤ × ℤ) : IsOpen (unitPrecinctInterior p) := by
  have h0 : Continuous fun x : R2 ↦ x 0 := (EuclideanSpace.proj (𝕜 := ℝ) 0).continuous
  have h1 : Continuous fun x : R2 ↦ x 1 := (EuclideanSpace.proj (𝕜 := ℝ) 1).continuous
  exact (isOpen_Ioo.preimage h0).inter (isOpen_Ioo.preimage h1)

/-- The topological interior of `unitPrecinct p` is `unitPrecinctInterior p`. -/
theorem interior_unitPrecinct_eq (p : ℤ × ℤ) :
    interior (unitPrecinct p) = unitPrecinctInterior p := by
  refine subset_antisymm ?_
    (interior_maximal (unitPrecinctInterior_subset_unitPrecinct p) (isOpen_unitPrecinctInterior p))
  intro x hx
  rcases Metric.isOpen_iff.1 isOpen_interior x hx with ⟨ε, hε, hball⟩
  have hxmem : x ∈ unitPrecinct p := interior_subset hx
  rw [mem_unitPrecinct_iff] at hxmem
  rw [mem_unitPrecinctInterior_iff]
  refine ⟨⟨?_, hxmem.1.2⟩, ⟨?_, hxmem.2.2⟩⟩
  · by_contra hle
    have hx0 : x 0 = p.1 := le_antisymm (not_lt.1 hle) hxmem.1.1
    let y : R2 := x - (ε / 2) • EuclideanSpace.single 0 (1 : ℝ)
    have hydist : dist y x < ε := by
      rw [dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul, Real.norm_eq_abs,
        abs_of_pos (half_pos hε), PiLp.norm_single, Real.norm_eq_abs, abs_one, mul_one]
      linarith
    have hy : y ∈ unitPrecinct p := interior_subset (hball hydist)
    rw [mem_unitPrecinct_iff] at hy
    have hy0 : y 0 = (p.1 : ℝ) - ε / 2 := by
      change x 0 - (ε / 2) * (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) 0 = (p.1 : ℝ) - ε / 2
      have hs0 : (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) 0 = 1 := by simp
      rw [hx0, hs0, mul_one]
    linarith [hy.1.1]
  · by_contra hle
    have hx1 : x 1 = p.2 := le_antisymm (not_lt.1 hle) hxmem.2.1
    let y : R2 := x - (ε / 2) • EuclideanSpace.single 1 (1 : ℝ)
    have hydist : dist y x < ε := by
      rw [dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul, Real.norm_eq_abs,
        abs_of_pos (half_pos hε), PiLp.norm_single, Real.norm_eq_abs, abs_one, mul_one]
      linarith
    have hy : y ∈ unitPrecinct p := interior_subset (hball hydist)
    rw [mem_unitPrecinct_iff] at hy
    have hy1 : y 1 = (p.2 : ℝ) - ε / 2 := by
      change x 1 - (ε / 2) * (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) 1 = (p.2 : ℝ) - ε / 2
      have hs1 : (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) 1 = 1 := by simp
      rw [hx1, hs1, mul_one]
    linarith [hy.2.1]

/-- Each half-open unit square `unitPrecinct p` is convex. -/
theorem convex_unitPrecinct (p : ℤ × ℤ) : Convex ℝ (unitPrecinct p) := by
  intro x hx y hy a b ha hb hab
  rw [mem_unitPrecinct_iff] at hx hy ⊢
  have h1d (lo hi u v : ℝ) (hu : lo ≤ u ∧ u < hi) (hv : lo ≤ v ∧ v < hi) :
      lo ≤ a * u + b * v ∧ a * u + b * v < hi := by
    have hlo : a * lo + b * lo = lo := by linear_combination lo * hab
    have hhi : a * hi + b * hi = hi := by linear_combination hi * hab
    refine ⟨?_, ?_⟩
    · linarith [mul_le_mul_of_nonneg_left hu.1 ha, mul_le_mul_of_nonneg_left hv.1 hb]
    · rcases eq_or_lt_of_le ha with rfl | ha_pos
      · have hb1 : b = 1 := by linarith
        simpa [hb1] using hv.2
      · linarith [mul_lt_mul_of_pos_left hu.2 ha_pos, mul_le_mul_of_nonneg_left hv.2.le hb]
  exact ⟨h1d p.1 (p.1 + 1) (x 0) (y 0) hx.1 hy.1, h1d p.2 (p.2 + 1) (x 1) (y 1) hx.2 hy.2⟩

/-- Each half-open unit square `unitPrecinct p` is preconnected. -/
theorem isPreconnected_unitPrecinct (p : ℤ × ℤ) : IsPreconnected (unitPrecinct p) :=
  (convex_unitPrecinct p).isPreconnected

/-- Each open precinct interior `unitPrecinctInterior p` is convex. -/
theorem convex_unitPrecinctInterior (p : ℤ × ℤ) : Convex ℝ (unitPrecinctInterior p) := by
  rw [← interior_unitPrecinct_eq]
  exact (convex_unitPrecinct p).interior

/-- Each open precinct interior `unitPrecinctInterior p` is preconnected. -/
theorem isPreconnected_unitPrecinctInterior (p : ℤ × ℤ) :
    IsPreconnected (unitPrecinctInterior p) :=
  (convex_unitPrecinctInterior p).isPreconnected

/-- Each `unitPrecinct p` is Borel measurable. -/
theorem measurableSet_unitPrecinct (p : ℤ × ℤ) : MeasurableSet (unitPrecinct p) := by
  have h0 : Measurable fun x : R2 ↦ x 0 := (EuclideanSpace.proj (𝕜 := ℝ) 0).continuous.measurable
  have h1 : Measurable fun x : R2 ↦ x 1 := (EuclideanSpace.proj (𝕜 := ℝ) 1).continuous.measurable
  exact (measurableSet_Ico.preimage h0).inter (measurableSet_Ico.preimage h1)

/-- Each `censusBlock k b` is Borel measurable. -/
theorem measurableSet_censusBlock (k : ℕ) (b : ℤ × ℤ) : MeasurableSet (censusBlock k b) := by
  have h0 : Measurable fun x : R2 ↦ x 0 := (EuclideanSpace.proj (𝕜 := ℝ) 0).continuous.measurable
  have h1 : Measurable fun x : R2 ↦ x 1 := (EuclideanSpace.proj (𝕜 := ℝ) 1).continuous.measurable
  exact (measurableSet_Ico.preimage h0).inter (measurableSet_Ico.preimage h1)

/-- The index `(⌊x 0⌋, ⌊x 1⌋)` of the unique unit precinct containing `x : R2`. -/
noncomputable def precinctIndex (x : R2) : ℤ × ℤ :=
  (⌊x 0⌋, ⌊x 1⌋)

/-- Definitional formula for `precinctIndex`. -/
theorem precinctIndex_def (x : R2) : precinctIndex x = (⌊x 0⌋, ⌊x 1⌋) := by
  rfl

/-- Every point `x : R2` lies in `unitPrecinct (precinctIndex x)`. -/
theorem mem_unitPrecinct_precinctIndex (x : R2) : x ∈ unitPrecinct (precinctIndex x) :=
  ⟨⟨Int.floor_le (x 0), Int.lt_floor_add_one (x 0)⟩,
   ⟨Int.floor_le (x 1), Int.lt_floor_add_one (x 1)⟩⟩

/-- If `x ∈ unitPrecinct p`, then `p = precinctIndex x`. -/
theorem eq_precinctIndex_of_mem_unitPrecinct {p : ℤ × ℤ} {x : R2} (hx : x ∈ unitPrecinct p) :
    p = precinctIndex x := by
  rw [mem_unitPrecinct_iff] at hx
  rw [precinctIndex_def]
  ext
  · exact (Int.floor_eq_iff.2 hx.1).symm
  · exact (Int.floor_eq_iff.2 hx.2).symm

/-- Distinct half-open unit precincts are pairwise disjoint. -/
theorem pairwise_disjoint_unitPrecinct : Pairwise (Disjoint on unitPrecinct) := by
  intro p q hpq
  rw [Function.onFun, Set.disjoint_left]
  intro x hxp hxq
  exact hpq ((eq_precinctIndex_of_mem_unitPrecinct hxp).trans
    (eq_precinctIndex_of_mem_unitPrecinct hxq).symm)

/-- The half-open unit precincts partition `R2`. -/
theorem iUnion_unitPrecinct : (⋃ p : ℤ × ℤ, unitPrecinct p) = univ :=
  eq_univ_of_forall fun x ↦ mem_iUnion.2 ⟨precinctIndex x, mem_unitPrecinct_precinctIndex x⟩

/-- The index `(⌊k * x 0⌋, ⌊k * x 1⌋)` of the unique `1 / k`-side census block containing `x`. -/
noncomputable def censusBlockIndex (k : ℕ) (x : R2) : ℤ × ℤ :=
  (⌊(k : ℝ) * x 0⌋, ⌊(k : ℝ) * x 1⌋)

/-- Definitional formula for `censusBlockIndex`. -/
theorem censusBlockIndex_def (k : ℕ) (x : R2) :
    censusBlockIndex k x = (⌊(k : ℝ) * x 0⌋, ⌊(k : ℝ) * x 1⌋) := by
  rfl

/-- For `k > 0`, every point `x : R2` lies in `censusBlock k (censusBlockIndex k x)`. -/
theorem mem_censusBlock_censusBlockIndex {k : ℕ} (hk : 0 < k) (x : R2) :
    x ∈ censusBlock k (censusBlockIndex k x) := by
  have hk0 : (0 : ℝ) < k := Nat.cast_pos.2 hk
  rw [mem_censusBlock_iff, censusBlockIndex_def]
  dsimp only
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rw [div_le_iff₀ hk0]; linarith [Int.floor_le ((k : ℝ) * x 0)]
  · rw [lt_div_iff₀ hk0]; linarith [Int.lt_floor_add_one ((k : ℝ) * x 0)]
  · rw [div_le_iff₀ hk0]; linarith [Int.floor_le ((k : ℝ) * x 1)]
  · rw [lt_div_iff₀ hk0]; linarith [Int.lt_floor_add_one ((k : ℝ) * x 1)]

/-- If `x ∈ censusBlock k b` for `k > 0`, then `b = censusBlockIndex k x`. -/
theorem eq_censusBlockIndex_of_mem_censusBlock {k : ℕ} (hk : 0 < k) {b : ℤ × ℤ} {x : R2}
    (hx : x ∈ censusBlock k b) : b = censusBlockIndex k x := by
  have hk0 : (0 : ℝ) < k := Nat.cast_pos.2 hk
  rw [mem_censusBlock_iff] at hx
  rw [censusBlockIndex_def]
  ext
  · refine (Int.floor_eq_iff.2 ⟨?_, ?_⟩).symm
    · rw [mul_comm]; exact (div_le_iff₀ hk0).1 hx.1.1
    · rw [mul_comm]; exact (lt_div_iff₀ hk0).1 hx.1.2
  · refine (Int.floor_eq_iff.2 ⟨?_, ?_⟩).symm
    · rw [mul_comm]; exact (div_le_iff₀ hk0).1 hx.2.1
    · rw [mul_comm]; exact (lt_div_iff₀ hk0).1 hx.2.2

/-- Distinct census blocks at resolution `k > 0` are pairwise disjoint. -/
theorem pairwise_disjoint_censusBlock {k : ℕ} (hk : 0 < k) :
    Pairwise (Disjoint on censusBlock k) := by
  intro b₁ b₂ hne
  rw [Function.onFun, Set.disjoint_left]
  intro x hx₁ hx₂
  exact hne ((eq_censusBlockIndex_of_mem_censusBlock hk hx₁).trans
    (eq_censusBlockIndex_of_mem_censusBlock hk hx₂).symm)

/-- The `k × k` finite set of census-block indices subdividing `unitPrecinct p`. -/
def precinctCensusBlocks (k : ℕ) (p : ℤ × ℤ) : Finset (ℤ × ℤ) :=
  Finset.Ico ((k : ℤ) * p.1) ((k : ℤ) * (p.1 + 1)) ×ˢ
    Finset.Ico ((k : ℤ) * p.2) ((k : ℤ) * (p.2 + 1))

/-- Each unit precinct contains exactly `k ^ 2` census blocks at subdivision `k`. -/
@[simp]
theorem card_precinctCensusBlocks (k : ℕ) (p : ℤ × ℤ) :
    (precinctCensusBlocks k p).card = k ^ 2 := by
  dsimp [precinctCensusBlocks]
  rw [Finset.card_product, Int.card_Ico, Int.card_Ico]
  have h1 : (k : ℤ) * (p.1 + 1) - (k : ℤ) * p.1 = k := by ring
  have h2 : (k : ℤ) * (p.2 + 1) - (k : ℤ) * p.2 = k := by ring
  rw [h1, h2, Int.toNat_natCast, sq]

/-- Every point `x ∈ unitPrecinct p` has `censusBlockIndex k x ∈ precinctCensusBlocks k p`. -/
theorem mem_precinctCensusBlocks_of_mem_unitPrecinct {k : ℕ} (hk : 0 < k) {p : ℤ × ℤ} {x : R2}
    (hx : x ∈ unitPrecinct p) : censusBlockIndex k x ∈ precinctCensusBlocks k p := by
  have hk0 : (0 : ℝ) < k := Nat.cast_pos.2 hk
  rw [mem_unitPrecinct_iff] at hx
  dsimp [precinctCensusBlocks]
  rw [Finset.mem_product, Finset.mem_Ico, Finset.mem_Ico, censusBlockIndex_def]
  have hcoord (z : ℤ) (r : ℝ) (hr : (z : ℝ) ≤ r ∧ r < (z : ℝ) + 1) :
      (k : ℤ) * z ≤ ⌊(k : ℝ) * r⌋ ∧ ⌊(k : ℝ) * r⌋ < (k : ℤ) * (z + 1) := by
    refine ⟨Int.le_floor.2 ?_, Int.floor_lt.2 ?_⟩
    · push_cast; exact mul_le_mul_of_nonneg_left hr.1 hk0.le
    · push_cast; exact mul_lt_mul_of_pos_left hr.2 hk0
  exact ⟨hcoord p.1 (x 0) hx.1, hcoord p.2 (x 1) hx.2⟩

/-- Each unit square `unitPrecinct p` has Lebesgue area `1`. -/
theorem volume_unitPrecinct (p : ℤ × ℤ) : volume (unitPrecinct p) = 1 := by
  have hpre : unitPrecinct p = (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm ⁻¹'
      Set.pi univ (Fin.cons (Ico (p.1 : ℝ) (p.1 + 1)) (Fin.cons (Ico (p.2 : ℝ) (p.2 + 1))
        finZeroElim)) := by
    ext x
    simp [unitPrecinct, Fin.forall_fin_two]
  rw [hpre, (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2)).measure_preimage]
  · rw [volume_pi_pi, Fin.prod_univ_two]
    simp [Real.volume_Ico]
  · exact (MeasurableSet.univ_pi fun i ↦
      by fin_cases i <;> exact measurableSet_Ico).nullMeasurableSet

/-- Each open square `unitPrecinctInterior p` has Lebesgue area `1`. -/
theorem volume_unitPrecinctInterior (p : ℤ × ℤ) : volume (unitPrecinctInterior p) = 1 := by
  have hpre : unitPrecinctInterior p = (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm ⁻¹'
      Set.pi univ (Fin.cons (Ioo (p.1 : ℝ) (p.1 + 1)) (Fin.cons (Ioo (p.2 : ℝ) (p.2 + 1))
        finZeroElim)) := by
    ext x
    simp [unitPrecinctInterior, Fin.forall_fin_two]
  rw [hpre, (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2)).measure_preimage]
  · rw [volume_pi_pi, Fin.prod_univ_two]
    simp [Real.volume_Ioo]
  · exact (MeasurableSet.univ_pi fun i ↦
      by fin_cases i <;> exact measurableSet_Ioo).nullMeasurableSet

/-- Each `1 / k`-side `censusBlock k b` (`k > 0`) has Lebesgue area `(1 / k) ^ 2`. -/
theorem volume_censusBlock {k : ℕ} (hk : 0 < k) (b : ℤ × ℤ) :
    volume (censusBlock k b) = ENNReal.ofReal ((k : ℝ)⁻¹ ^ 2) := by
  have hk0 : (0 : ℝ) < k := Nat.cast_pos.2 hk
  have hpre : censusBlock k b = (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm ⁻¹'
      Set.pi univ (Fin.cons (Ico ((b.1 : ℝ) / k) (((b.1 : ℝ) + 1) / k))
        (Fin.cons (Ico ((b.2 : ℝ) / k) (((b.2 : ℝ) + 1) / k)) finZeroElim)) := by
    ext x
    simp [censusBlock, Fin.forall_fin_two]
  rw [hpre, (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2)).measure_preimage]
  · rw [volume_pi_pi, Fin.prod_univ_two]
    have hdiff (z : ℤ) : (((z : ℝ) + 1) / k - (z : ℝ) / k) = (k : ℝ)⁻¹ := by
      field_simp [hk0.ne']; ring
    simp [Real.volume_Ico, hdiff, sq, ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ (k : ℝ)⁻¹)]
  · exact (MeasurableSet.univ_pi fun i ↦
      by fin_cases i <;> exact measurableSet_Ico).nullMeasurableSet

/-- Every bounded subset `D : Set R2` meets only finitely many unit precincts. -/
theorem finite_unitPrecinct_inter_nonempty {D : Set R2} (hbdd : IsBounded D) :
    {p : ℤ × ℤ | (unitPrecinct p ∩ D).Nonempty}.Finite := by
  obtain ⟨R, hR⟩ := hbdd.subset_closedBall (0 : R2)
  have hsub : {p : ℤ × ℤ | (unitPrecinct p ∩ D).Nonempty} ⊆
      (Icc (⌊-R⌋ : ℤ) (⌈R⌉ : ℤ)) ×ˢ (Icc (⌊-R⌋ : ℤ) (⌈R⌉ : ℤ)) := by
    rintro p ⟨x, hxp, hxD⟩
    rw [mem_unitPrecinct_iff] at hxp
    have hxnorm : ‖x‖ ≤ R := by simpa [mem_closedBall_zero_iff] using hR hxD
    have hcoord (i : Fin 2) : -R ≤ x i ∧ x i ≤ R := by
      have habs : |x i| ≤ ‖x‖ := PiLp.norm_apply_le x i
      exact abs_le.1 (habs.trans hxnorm)
    have hbound (z : ℤ) (r : ℝ) (hr : -R ≤ r ∧ r ≤ R) (hz : (z : ℝ) ≤ r ∧ r < (z : ℝ) + 1) :
        ⌊-R⌋ ≤ z ∧ z ≤ ⌈R⌉ :=
      ⟨Int.floor_le_iff.2 (by linarith), Int.le_ceil_iff.2 (by linarith)⟩
    exact ⟨hbound p.1 (x 0) (hcoord 0) hxp.1, hbound p.2 (x 1) (hcoord 1) hxp.2⟩
  exact ((Set.finite_Icc _ _).prod (Set.finite_Icc _ _)).subset hsub

/-- Every subset `D : Set R2` covered by a finite set `P` of unit precincts has
`volume.real D ≤ P.card`. -/
theorem volume_real_le_card_unitPrecincts {D : Set R2}
    {P : Finset (ℤ × ℤ)} (hP : ∀ p : ℤ × ℤ, (unitPrecinct p ∩ D).Nonempty → p ∈ P) :
    volume.real D ≤ P.card := by
  have hsub : D ⊆ ⋃ p ∈ P, unitPrecinct p := by
    intro x hx
    exact mem_biUnion (hP (precinctIndex x) ⟨x, mem_unitPrecinct_precinctIndex x, hx⟩)
      (mem_unitPrecinct_precinctIndex x)
  have hmeas : volume D ≤ ∑ p ∈ P, volume (unitPrecinct p) :=
    (measure_mono hsub).trans (measure_biUnion_finset_le P unitPrecinct)
  have hsum : (∑ p ∈ P, volume (unitPrecinct p)) = (P.card : ℝ≥0∞) := by
    simp [volume_unitPrecinct]
  rw [hsum] at hmeas
  rw [measureReal_def]
  have hto := ENNReal.toReal_mono (ENNReal.natCast_ne_top P.card) hmeas
  simpa using hto

/-- Every finite set `P` of inner unit precincts (`unitPrecinctInterior p ⊆ S`) satisfies
`(P.card : ℝ) ≤ volume.real S`. -/
theorem card_inner_unitPrecincts_le_volume_real {S : Set R2} (hS : volume S ≠ ∞)
    {P : Finset (ℤ × ℤ)} (hP : ∀ p ∈ P, unitPrecinctInterior p ⊆ S) :
    (P.card : ℝ) ≤ volume.real S := by
  have hsub : (⋃ p ∈ P, unitPrecinctInterior p) ⊆ S := iUnion₂_subset hP
  have hdisj : (P : Set (ℤ × ℤ)).PairwiseDisjoint unitPrecinctInterior := by
    intro p _ q _ hpq
    exact (pairwise_disjoint_unitPrecinct hpq).mono
      (unitPrecinctInterior_subset_unitPrecinct p) (unitPrecinctInterior_subset_unitPrecinct q)
  have hvol : ∑ p ∈ P, volume (unitPrecinctInterior p) ≤ volume S := by
    rw [← measure_biUnion_finset hdisj fun p _ ↦ (isOpen_unitPrecinctInterior p).measurableSet]
    exact measure_mono hsub
  have hsum : (∑ p ∈ P, volume (unitPrecinctInterior p)) = (P.card : ℝ≥0∞) := by
    simp [volume_unitPrecinctInterior]
  rw [hsum] at hvol
  rw [measureReal_def]
  have hto := ENNReal.toReal_mono hS hvol
  simpa using hto

/-! ### 2. Majority-Minority District Predicate -/

/-- A planar voting district `D : Set R2` is **majority-minority** for population locations
`loc : ι → R2` and prescribed minority subset `M : Set ι` if strictly more individuals in `D`
belong to `M` than to `Mᶜ`. -/
def IsMajorityMinority {ι : Type*} (loc : ι → R2) (M : Set ι) (D : Set R2) : Prop :=
  {i : ι | i ∉ M ∧ loc i ∈ D}.ncard < {i : ι | i ∈ M ∧ loc i ∈ D}.ncard

@[simp]
theorem isMajorityMinority_iff {ι : Type*} (loc : ι → R2) (M : Set ι) (D : Set R2) :
    IsMajorityMinority loc M D ↔
      {i : ι | i ∉ M ∧ loc i ∈ D}.ncard < {i : ι | i ∈ M ∧ loc i ∈ D}.ncard := by
  rfl

/-- For a finite population `ι`, the total population in `A` equals the sum of its minority and
majority populations in `A`. -/
theorem ncard_loc_mem_eq_add {ι : Type*} [Finite ι] (loc : ι → R2) (M : Set ι) (A : Set R2) :
    {i : ι | loc i ∈ A}.ncard =
      {i : ι | i ∈ M ∧ loc i ∈ A}.ncard + {i : ι | i ∉ M ∧ loc i ∈ A}.ncard := by
  have hunion : {i : ι | loc i ∈ A} =
      {i : ι | i ∈ M ∧ loc i ∈ A} ∪ {i : ι | i ∉ M ∧ loc i ∈ A} := by
    ext i
    simp only [Set.mem_ofPred_eq, mem_union]
    exact ⟨fun hi ↦ by by_cases h : i ∈ M <;> [exact Or.inl ⟨h, hi⟩; exact Or.inr ⟨h, hi⟩],
      fun h ↦ h.elim And.right And.right⟩
  have hdisj : Disjoint {i : ι | i ∈ M ∧ loc i ∈ A} {i : ι | i ∉ M ∧ loc i ∈ A} := by
    rw [Set.disjoint_left]
    exact fun _ h1 h2 ↦ h2.1 h1.1
  rw [hunion, Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _)]

/-! ### 3. Squares Per Unit Length and Large-Set Diameter -/

private lemma card_int_Ico_inter_Icc_le_two {a b : ℝ} (hab : b - a ≤ 1) :
    Set.ncard {i : ℤ | (Ico (i : ℝ) (i + 1) ∩ Icc a b).Nonempty} ≤ 2 := by
  let S : Set ℤ := {i : ℤ | (Ico (i : ℝ) (i + 1) ∩ Icc a b).Nonempty}
  have hsub : S ⊆ Set.Icc ⌊a⌋ ⌈b⌉ := by
    rintro i ⟨x, hxi, hxa, hxb⟩
    exact ⟨Int.floor_le_iff.2 (by linarith [hxi.2]), Int.le_ceil_iff.2 (by linarith [hxi.1])⟩
  have hfin : S.Finite := (Set.finite_Icc ⌊a⌋ ⌈b⌉).subset hsub
  rw [Set.ncard_eq_toFinset_card S hfin]
  set t : Finset ℤ := hfin.toFinset
  by_contra hgt
  rw [not_le] at hgt
  have htne : t.Nonempty := Finset.card_pos.1 (by omega)
  let i₀ : ℤ := t.min' htne
  let i₂ : ℤ := t.max' htne
  have hi₀_mem : i₀ ∈ S := (Set.Finite.mem_toFinset hfin).1 (Finset.min'_mem t htne)
  have hi₂_mem : i₂ ∈ S := (Set.Finite.mem_toFinset hfin).1 (Finset.max'_mem t htne)
  have hgap : (2 : ℤ) ≤ i₂ - i₀ := by
    by_contra hlt2
    have ht_sub : t ⊆ {i₀, i₀ + 1} := by
      intro u hu
      have h1 : i₀ ≤ u := Finset.min'_le t u hu
      have h2 : u ≤ i₂ := Finset.le_max' t u hu
      rw [Finset.mem_insert, Finset.mem_singleton]
      omega
    have hc2 : t.card ≤ 2 := (Finset.card_le_card ht_sub).trans Finset.card_le_two
    omega
  obtain ⟨x₀, hx₀i, hx₀ab⟩ := hi₀_mem
  obtain ⟨x₂, hx₂i, hx₂ab⟩ := hi₂_mem
  have hreal : (2 : ℝ) ≤ (i₂ : ℝ) - (i₀ : ℝ) := by exact_mod_cast hgap
  linarith [hx₀i.2, hx₀ab.1, hx₂i.1, hx₂ab.2]

/-- Any bounded planar set `K : Set R2` of diameter at most `1` intersects at most `4` half-open
unit precincts `unitPrecinct p`. -/
theorem card_unitPrecincts_inter_le_four_of_diam_le_one {K : Set R2}
    (hbdd : IsBounded K) (hdiam : Metric.diam K ≤ 1) :
    Set.ncard {p : ℤ × ℤ | (unitPrecinct p ∩ K).Nonempty} ≤ 4 := by
  rcases K.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · simp
  · have hcoord_bnd (i : Fin 2) : ∃ a b : ℝ, b - a ≤ 1 ∧ ∀ x ∈ K, x i ∈ Icc a b := by
      let S_i : Set ℝ := (fun x : R2 ↦ x i) '' K
      have hne : S_i.Nonempty := ⟨x₀ i, ⟨x₀, hx₀, rfl⟩⟩
      obtain ⟨R, hR⟩ := hbdd.subset_closedBall (0 : R2)
      have hSbdd_below : BddBelow S_i := ⟨-R, by
        rintro _ ⟨x, hx, rfl⟩
        have hnx : ‖x‖ ≤ R := by simpa [mem_closedBall_zero_iff] using hR hx
        exact (abs_le.1 ((PiLp.norm_apply_le x i).trans hnx)).1⟩
      have hSbdd_above : BddAbove S_i := ⟨R, by
        rintro _ ⟨x, hx, rfl⟩
        have hnx : ‖x‖ ≤ R := by simpa [mem_closedBall_zero_iff] using hR hx
        exact (abs_le.1 ((PiLp.norm_apply_le x i).trans hnx)).2⟩
      refine ⟨sInf S_i, sSup S_i, ?_, fun x hx ↦
        ⟨csInf_le hSbdd_below ⟨x, hx, rfl⟩, le_csSup hSbdd_above ⟨x, hx, rfl⟩⟩⟩
      rw [sub_le_iff_le_add]
      refine csSup_le hne ?_
      rintro _ ⟨y, hy, rfl⟩
      rw [← sub_le_iff_le_add']
      refine le_csInf hne ?_
      rintro _ ⟨z, hz, rfl⟩
      have hdiff : y i - z i ≤ dist y z := by
        have h1 : |y i - z i| ≤ dist y z := by
          have := PiLp.norm_apply_le (y - z) i
          simpa [dist_eq_norm, Real.norm_eq_abs] using this
        exact (le_abs_self _).trans h1
      have hle1 : y i - z i ≤ 1 := hdiff.trans ((dist_le_diam_of_mem hbdd hy hz).trans hdiam)
      change y i - 1 ≤ z i
      linarith
    obtain ⟨a₀, b₀, hba₀, hK₀⟩ := hcoord_bnd 0
    obtain ⟨a₁, b₁, hba₁, hK₁⟩ := hcoord_bnd 1
    let I₀ : Set ℤ := {i : ℤ | (Ico (i : ℝ) (i + 1) ∩ Icc a₀ b₀).Nonempty}
    let I₁ : Set ℤ := {j : ℤ | (Ico (j : ℝ) (j + 1) ∩ Icc a₁ b₁).Nonempty}
    have hsub : {p : ℤ × ℤ | (unitPrecinct p ∩ K).Nonempty} ⊆ I₀ ×ˢ I₁ := by
      rintro ⟨i, j⟩ ⟨x, hxp, hxK⟩
      rw [mem_unitPrecinct_iff] at hxp
      exact ⟨⟨x 0, hxp.1, hK₀ x hxK⟩, ⟨x 1, hxp.2, hK₁ x hxK⟩⟩
    have hc₀ : I₀.ncard ≤ 2 := card_int_Ico_inter_Icc_le_two hba₀
    have hc₁ : I₁.ncard ≤ 2 := card_int_Ico_inter_Icc_le_two hba₁
    have hfin₀ : I₀.Finite := (Set.finite_Icc ⌊a₀⌋ ⌈b₀⌉).subset fun i ⟨x, hxi, hxa, hxb⟩ ↦
      ⟨Int.floor_le_iff.2 (by linarith [hxi.2]), Int.le_ceil_iff.2 (by linarith [hxi.1])⟩
    have hfin₁ : I₁.Finite := (Set.finite_Icc ⌊a₁⌋ ⌈b₁⌉).subset fun j ⟨y, hyj, hya, hyb⟩ ↦
      ⟨Int.floor_le_iff.2 (by linarith [hyj.2]), Int.le_ceil_iff.2 (by linarith [hyj.1])⟩
    calc Set.ncard {p : ℤ × ℤ | (unitPrecinct p ∩ K).Nonempty}
        ≤ Set.ncard (I₀ ×ˢ I₁) := Set.ncard_le_ncard hsub (hfin₀.prod hfin₁)
      _ = I₀.ncard * I₁.ncard := Set.ncard_prod
      _ ≤ 2 * 2 := Nat.mul_le_mul hc₀ hc₁
      _ = 4 := by norm_num

/-- Every continuous curve of length at most `1` intersects at most `4` half-open unit squares
`unitPrecinct p`. -/
theorem card_unitPrecincts_inter_curve_le_four {γ : ℝ → R2} {a b : ℝ}
    (hcont : ContinuousOn γ (Icc a b)) (hlen : eVariationOn γ (Icc a b) ≤ 1) :
    Set.ncard {p : ℤ × ℤ | (unitPrecinct p ∩ (γ '' Icc a b)).Nonempty} ≤ 4 := by
  have hcomp : IsCompact (γ '' Icc a b) := isCompact_Icc.image_of_continuousOn hcont
  refine card_unitPrecincts_inter_le_four_of_diam_le_one hcomp.isBounded ?_
  refine Metric.diam_le_of_forall_dist_le zero_le_one ?_
  rintro _ ⟨s, hs, rfl⟩ _ ⟨t, ht, rfl⟩
  have hed : edist (γ s) (γ t) ≤ 1 :=
    (eVariationOn.edist_le γ hs ht).trans hlen
  have hto := ENNReal.toReal_mono (by simp) hed
  rwa [← dist_edist, show (1 : ℝ≥0∞).toReal = 1 by norm_num] at hto

/-- **Squares per unit length**: every continuous curve of length at most `1` intersects the open
interior `unitPrecinctInterior p` of at most `4` unit squares. -/
theorem squares_per_unit_length {γ : ℝ → R2} {a b : ℝ}
    (hcont : ContinuousOn γ (Icc a b)) (hlen : eVariationOn γ (Icc a b) ≤ 1) :
    Set.ncard {p : ℤ × ℤ | (unitPrecinctInterior p ∩ (γ '' Icc a b)).Nonempty} ≤ 4 := by
  have hsub : {p : ℤ × ℤ | (unitPrecinctInterior p ∩ (γ '' Icc a b)).Nonempty} ⊆
      {p : ℤ × ℤ | (unitPrecinct p ∩ (γ '' Icc a b)).Nonempty} := by
    rintro p ⟨x, hxp, hx⟩
    exact ⟨x, unitPrecinctInterior_subset_unitPrecinct p hxp, hx⟩
  have hfin : {p : ℤ × ℤ | (unitPrecinct p ∩ (γ '' Icc a b)).Nonempty}.Finite :=
    finite_unitPrecinct_inter_nonempty
      (isCompact_Icc.image_of_continuousOn hcont).isBounded
  exact (Set.ncard_le_ncard hsub hfin).trans (card_unitPrecincts_inter_curve_le_four hcont hlen)

/-- Indexed-population diameter lower bound: if a finite family `loc : ι → R2` places at most
`c > 0` individuals in each unit precinct, then every subset `B : Set ι` satisfies
`√(|B| / c) - 2 ≤ diam(loc '' B)`. -/
theorem diam_ge_sqrt_ncard_div_sub_two {ι : Type*} [Finite ι] (loc : ι → R2) {c : ℝ} (hc : 0 < c)
    (hcap : ∀ p : ℤ × ℤ, ({i : ι | loc i ∈ unitPrecinct p}.ncard : ℝ) ≤ c)
    (B : Set ι) :
    Real.sqrt ((B.ncard : ℝ) / c) - 2 ≤ Metric.diam (loc '' B) := by
  classical
  have _ : Fintype ι := Fintype.ofFinite ι
  rcases B.eq_empty_or_nonempty with rfl | hBne
  · simp only [Set.ncard_empty, Nat.cast_zero, zero_div, Real.sqrt_zero, image_empty, diam_empty]
    norm_num
  · let Bfin : Finset ι := B.toFinite.toFinset
    have hBcard : B.ncard = Bfin.card := Set.ncard_eq_toFinset_card B B.toFinite
    have hBfin_ne : Bfin.Nonempty := (Set.Finite.toFinset_nonempty B.toFinite).2 hBne
    let Q : Finset (ℤ × ℤ) := Bfin.image (fun i ↦ precinctIndex (loc i))
    have hQne : Q.Nonempty := hBfin_ne.image _
    have hcard_le : (B.ncard : ℝ) ≤ (Q.card : ℝ) * c := by
      have hpart : Bfin.card =
          ∑ p ∈ Q, (Bfin.filter (fun i ↦ precinctIndex (loc i) = p)).card := by
        rw [← Finset.card_biUnion]
        · congr 1
          ext i
          simp only [Finset.mem_biUnion, Finset.mem_filter, Q, Finset.mem_image]
          exact ⟨fun hi ↦ ⟨precinctIndex (loc i), ⟨i, hi, rfl⟩, hi, rfl⟩,
            fun ⟨_, _, hi, _⟩ ↦ hi⟩
        · intro p _ q _ hpq
          exact Finset.disjoint_left.2 fun i hi₁ hi₂ ↦ hpq (by
            rw [Finset.mem_filter] at hi₁ hi₂
            exact hi₁.2.symm.trans hi₂.2)
      rw [hBcard, show (Bfin.card : ℝ) =
          ∑ p ∈ Q, ((Bfin.filter (fun i ↦ precinctIndex (loc i) = p)).card : ℝ) by
        exact_mod_cast hpart]
      calc ∑ p ∈ Q, ((Bfin.filter (fun i ↦ precinctIndex (loc i) = p)).card : ℝ)
          ≤ ∑ _p ∈ Q, c := Finset.sum_le_sum fun p _ ↦ by
            refine le_trans ?_ (hcap p)
            norm_cast
            rw [← Set.ncard_coe_finset]
            refine Set.ncard_le_ncard (fun i hi ↦ ?_) (Set.toFinite _)
            simp only [Finset.mem_coe, Finset.mem_filter] at hi
            rw [Set.mem_ofPred_eq, ← hi.2]
            exact mem_unitPrecinct_precinctIndex (loc i)
        _ = (Q.card : ℝ) * c := by simp
    let i_min : ℤ := (Q.image Prod.fst).min' (hQne.image _)
    let i_max : ℤ := (Q.image Prod.fst).max' (hQne.image _)
    let j_min : ℤ := (Q.image Prod.snd).min' (hQne.image _)
    let j_max : ℤ := (Q.image Prod.snd).max' (hQne.image _)
    have hQ_sub : Q ⊆ (Finset.Icc i_min i_max) ×ˢ (Finset.Icc j_min j_max) := by
      intro ⟨i, j⟩ hij
      rw [Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc]
      exact ⟨⟨Finset.min'_le _ _ (Finset.mem_image.2 ⟨(i, j), hij, rfl⟩),
          Finset.le_max' _ _ (Finset.mem_image.2 ⟨(i, j), hij, rfl⟩)⟩,
        ⟨Finset.min'_le _ _ (Finset.mem_image.2 ⟨(i, j), hij, rfl⟩),
          Finset.le_max' _ _ (Finset.mem_image.2 ⟨(i, j), hij, rfl⟩)⟩⟩
    have hQ_card_le : Q.card ≤ ((i_max + 1 - i_min).toNat) * ((j_max + 1 - j_min).toNat) := by
      refine (Finset.card_le_card hQ_sub).trans ?_
      rw [Finset.card_product, Int.card_Icc, Int.card_Icc]
    have hi_le : i_min ≤ i_max := by
      obtain ⟨p, hp⟩ := hQne
      exact (Finset.min'_le _ _ (Finset.mem_image.2 ⟨p, hp, rfl⟩)).trans
        (Finset.le_max' _ _ (Finset.mem_image.2 ⟨p, hp, rfl⟩))
    have hj_le : j_min ≤ j_max := by
      obtain ⟨p, hp⟩ := hQne
      exact (Finset.min'_le _ _ (Finset.mem_image.2 ⟨p, hp, rfl⟩)).trans
        (Finset.le_max' _ _ (Finset.mem_image.2 ⟨p, hp, rfl⟩))
    let ℓ : ℝ := (i_max : ℝ) - i_min + 1
    let w : ℝ := (j_max : ℝ) - j_min + 1
    have hQ_real : (Q.card : ℝ) ≤ ℓ * w := by
      have h1 : (Q.card : ℝ) ≤ ((i_max + 1 - i_min).toNat : ℝ) *
          ((j_max + 1 - j_min).toNat : ℝ) := by exact_mod_cast hQ_card_le
      have h2_int : ((i_max + 1 - i_min).toNat : ℤ) = i_max + 1 - i_min :=
        Int.toNat_of_nonneg (by omega)
      have h2 : ((i_max + 1 - i_min).toNat : ℝ) = ℓ := by
        rw [← Int.cast_natCast, h2_int]
        push_cast
        ring
      have h3_int : ((j_max + 1 - j_min).toNat : ℤ) = j_max + 1 - j_min :=
        Int.toNat_of_nonneg (by omega)
      have h3 : ((j_max + 1 - j_min).toNat : ℝ) = w := by
        rw [← Int.cast_natCast, h3_int]
        push_cast
        ring
      rwa [h2, h3] at h1
    have hdiam_ell : ℓ ≤ Metric.diam (loc '' B) + 2 := by
      obtain ⟨p₁, hp₁, hp₁_eq⟩ := Finset.mem_image.1 (Finset.min'_mem _ (hQne.image Prod.fst))
      obtain ⟨p₂, hp₂, hp₂_eq⟩ := Finset.mem_image.1 (Finset.max'_mem _ (hQne.image Prod.fst))
      obtain ⟨b₁, hb₁, hb₁_eq⟩ := Finset.mem_image.1 hp₁
      obtain ⟨b₂, hb₂, hb₂_eq⟩ := Finset.mem_image.1 hp₂
      have hb₁B : b₁ ∈ B := (Set.Finite.mem_toFinset B.toFinite).1 hb₁
      have hb₂B : b₂ ∈ B := (Set.Finite.mem_toFinset B.toFinite).1 hb₂
      have hmem₁ := (mem_unitPrecinct_iff _ _).1 (mem_unitPrecinct_precinctIndex (loc b₁))
      have hmem₂ := (mem_unitPrecinct_iff _ _).1 (mem_unitPrecinct_precinctIndex (loc b₂))
      have h0₁ : loc b₁ 0 < (i_min : ℝ) + 1 := by
        have hf : (precinctIndex (loc b₁)).1 = i_min := by rw [hb₁_eq, hp₁_eq]
        simpa [hf] using hmem₁.1.2
      have h0₂ : (i_max : ℝ) ≤ loc b₂ 0 := by
        have hf : (precinctIndex (loc b₂)).1 = i_max := by rw [hb₂_eq, hp₂_eq]
        simpa [hf] using hmem₂.1.1
      have hdist : loc b₂ 0 - loc b₁ 0 ≤ Metric.diam (loc '' B) := by
        have h1 : |loc b₂ 0 - loc b₁ 0| ≤ dist (loc b₂) (loc b₁) := by
          have := PiLp.norm_apply_le (loc b₂ - loc b₁) 0
          simpa [dist_eq_norm, Real.norm_eq_abs] using this
        have h2 : dist (loc b₂) (loc b₁) ≤ Metric.diam (loc '' B) :=
          dist_le_diam_of_mem (B.toFinite.image loc).isBounded
            (mem_image_of_mem _ hb₂B) (mem_image_of_mem _ hb₁B)
        exact (le_abs_self _).trans (h1.trans h2)
      dsimp only [ℓ]
      linarith
    have hdiam_w : w ≤ Metric.diam (loc '' B) + 2 := by
      obtain ⟨p₁, hp₁, hp₁_eq⟩ := Finset.mem_image.1 (Finset.min'_mem _ (hQne.image Prod.snd))
      obtain ⟨p₂, hp₂, hp₂_eq⟩ := Finset.mem_image.1 (Finset.max'_mem _ (hQne.image Prod.snd))
      obtain ⟨b₁, hb₁, hb₁_eq⟩ := Finset.mem_image.1 hp₁
      obtain ⟨b₂, hb₂, hb₂_eq⟩ := Finset.mem_image.1 hp₂
      have hb₁B : b₁ ∈ B := (Set.Finite.mem_toFinset B.toFinite).1 hb₁
      have hb₂B : b₂ ∈ B := (Set.Finite.mem_toFinset B.toFinite).1 hb₂
      have hmem₁ := (mem_unitPrecinct_iff _ _).1 (mem_unitPrecinct_precinctIndex (loc b₁))
      have hmem₂ := (mem_unitPrecinct_iff _ _).1 (mem_unitPrecinct_precinctIndex (loc b₂))
      have h1₁ : loc b₁ 1 < (j_min : ℝ) + 1 := by
        have hf : (precinctIndex (loc b₁)).2 = j_min := by rw [hb₁_eq, hp₁_eq]
        simpa [hf] using hmem₁.2.2
      have h1₂ : (j_max : ℝ) ≤ loc b₂ 1 := by
        have hf : (precinctIndex (loc b₂)).2 = j_max := by rw [hb₂_eq, hp₂_eq]
        simpa [hf] using hmem₂.2.1
      have hdist : loc b₂ 1 - loc b₁ 1 ≤ Metric.diam (loc '' B) := by
        have h1 : |loc b₂ 1 - loc b₁ 1| ≤ dist (loc b₂) (loc b₁) := by
          have := PiLp.norm_apply_le (loc b₂ - loc b₁) 1
          simpa [dist_eq_norm, Real.norm_eq_abs] using this
        have h2 : dist (loc b₂) (loc b₁) ≤ Metric.diam (loc '' B) :=
          dist_le_diam_of_mem (B.toFinite.image loc).isBounded
            (mem_image_of_mem _ hb₂B) (mem_image_of_mem _ hb₁B)
        exact (le_abs_self _).trans (h1.trans h2)
      dsimp only [w]
      linarith
    have hi_real : (i_min : ℝ) ≤ i_max := by exact_mod_cast hi_le
    have hj_real : (j_min : ℝ) ≤ j_max := by exact_mod_cast hj_le
    have hℓ_nn : 0 ≤ ℓ := by dsimp [ℓ]; linarith
    have hw_nn : 0 ≤ w := by dsimp [w]; linarith
    have hsq : (B.ncard : ℝ) / c ≤ (Metric.diam (loc '' B) + 2) ^ 2 := by
      rw [div_le_iff₀ hc]
      have hmul : ℓ * w ≤ (Metric.diam (loc '' B) + 2) ^ 2 := by
        rw [sq]
        exact mul_le_mul hdiam_ell hdiam_w hw_nn (add_nonneg diam_nonneg (by norm_num))
      exact hcard_le.trans (mul_le_mul_of_nonneg_right (hQ_real.trans hmul) hc.le)
    have hrt : Real.sqrt ((B.ncard : ℝ) / c) ≤ Metric.diam (loc '' B) + 2 :=
      Real.sqrt_le_iff.2 ⟨add_nonneg diam_nonneg (by norm_num), hsq⟩
    linarith

/-- **Large set has large diameter**: if a planar point set `A : Set R2` contains at most `c > 0`
points in each unit square `unitPrecinct p`, then every finite subset `B ⊆ A` satisfies
`√(|B| / c) - 2 ≤ diam(B)`. -/
theorem large_set_has_large_diameter {A : Set R2} {c : ℝ} (hc : 0 < c)
    (hfin : ∀ p : ℤ × ℤ, (A ∩ unitPrecinct p).Finite)
    (hcap : ∀ p : ℤ × ℤ, ((A ∩ unitPrecinct p).ncard : ℝ) ≤ c)
    {B : Set R2} (hBA : B ⊆ A) (hB : B.Finite) :
    Real.sqrt ((B.ncard : ℝ) / c) - 2 ≤ Metric.diam B := by
  have _ : Finite B := hB.to_subtype
  have hcap' : ∀ p : ℤ × ℤ, ({x : B | (x : R2) ∈ unitPrecinct p}.ncard : ℝ) ≤ c := by
    intro p
    refine le_trans ?_ (hcap p)
    norm_cast
    have hinj : Function.Injective (Subtype.val : B → R2) := Subtype.val_injective
    rw [← Set.ncard_image_of_injective _ hinj]
    refine Set.ncard_le_ncard ?_ (hfin p)
    rintro _ ⟨⟨x, hxB⟩, hxp, rfl⟩
    exact ⟨hBA hxB, hxp⟩
  have hdiam := diam_ge_sqrt_ncard_div_sub_two (Subtype.val : B → R2) hc hcap' univ
  have huniv_card : (univ : Set B).ncard = B.ncard := by
    rw [← Set.ncard_image_of_injective univ Subtype.val_injective, Subtype.coe_image_univ]
  rwa [huniv_card, Subtype.coe_image_univ] at hdiam

/-- Scaled census-block version of `diam_ge_sqrt_ncard_div_sub_two`: for `1 / k`-side squares
(`k > 0`) containing at most `c > 0` individuals each, `(√(|B| / c) - 2) / k ≤ diam(loc '' B)`. -/
theorem diam_ge_censusBlock {ι : Type*} [Finite ι] {k : ℕ} (hk : 0 < k) (loc : ι → R2)
    {c : ℝ} (hc : 0 < c)
    (hcap : ∀ b : ℤ × ℤ, ({i : ι | loc i ∈ censusBlock k b}.ncard : ℝ) ≤ c)
    (B : Set ι) :
    (Real.sqrt ((B.ncard : ℝ) / c) - 2) / k ≤ Metric.diam (loc '' B) := by
  have hk0 : (0 : ℝ) < k := Nat.cast_pos.2 hk
  let loc' : ι → R2 := fun i ↦ (k : ℝ) • loc i
  have hcap' : ∀ p : ℤ × ℤ, ({i : ι | loc' i ∈ unitPrecinct p}.ncard : ℝ) ≤ c := by
    intro p
    refine le_trans ?_ (hcap p)
    norm_cast
    refine Set.ncard_le_ncard (fun i hi ↦ ?_) (Set.toFinite _)
    rw [Set.mem_ofPred_eq, mem_unitPrecinct_iff] at hi
    rw [Set.mem_ofPred_eq, mem_censusBlock_iff]
    have h0 : loc' i 0 = (k : ℝ) * loc i 0 := rfl
    have h1 : loc' i 1 = (k : ℝ) * loc i 1 := rfl
    rw [h0] at hi
    rw [h1] at hi
    exact ⟨⟨(div_le_iff₀ hk0).2 (by linarith [hi.1.1]),
        (lt_div_iff₀ hk0).2 (by linarith [hi.1.2])⟩,
      ⟨(div_le_iff₀ hk0).2 (by linarith [hi.2.1]),
        (lt_div_iff₀ hk0).2 (by linarith [hi.2.2])⟩⟩
  have hdiam' := diam_ge_sqrt_ncard_div_sub_two loc' hc hcap' B
  have hscale : Metric.diam (loc' '' B) ≤ (k : ℝ) * Metric.diam (loc '' B) := by
    refine Metric.diam_le_of_forall_dist_le (mul_nonneg hk0.le diam_nonneg) ?_
    rintro _ ⟨i, hi, rfl⟩ _ ⟨j, hj, rfl⟩
    calc dist ((k : ℝ) • loc i) ((k : ℝ) • loc j)
        = (k : ℝ) * dist (loc i) (loc j) := by
          rw [dist_smul₀, Real.norm_eq_abs, abs_of_pos hk0]
      _ ≤ (k : ℝ) * Metric.diam (loc '' B) :=
          mul_le_mul_of_nonneg_left
            (dist_le_diam_of_mem (B.toFinite.image loc).isBounded
              (mem_image_of_mem _ hi) (mem_image_of_mem _ hj)) hk0.le
  exact (div_le_iff₀ hk0).2 (by linarith)

end Papers.arxiv_2408_05832
