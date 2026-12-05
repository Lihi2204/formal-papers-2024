module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Laurence Boxer, "Remarks on Fixed Point
   Assertions in Digital Topology, 9", arXiv:2410.23459 (v1), https://arxiv.org/abs/2410.23459.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import PaperLib.Topology.FixedPoint.ClassicalContraction
public import Papers.arxiv_2410_23459.HanContractions

/-!
# Kannan and Reich Contractions on Digital Metric Spaces

Formalization of Section 5 ("Park et al., Okwegye–Akyenyi's contraction mappings") of Laurence
Boxer, *Remarks on Fixed Point Assertions in Digital Topology, 9*, arXiv:2410.23459v1
(`10-30-24.tex`, lines 1124–1525), reusing `IsKannanContraction`,
`IsCiricReichRusContraction`, `Metric.IsUniformlyDiscreteSpace`, `SimpleGraph.digitalGridGraph`,
`SimpleGraph.IsDigitalConnected`, `SimpleGraph.DigitalContinuous`, and `hanCounterexampleSet`.

## Main declarations

- **Kannan contractions on uniformly discrete and Euclidean digital metric spaces
  (`Papers.arxiv_2410_23459`)**: `exists_pos_kannan_iff_exists_isKannanContraction`,
  `kannanDiscontX0`, `kannanDiscontX1`, `kannanDiscontX2`, `kannanDiscontSet`,
  `isDigitalConnected_kannanDiscontSet`, `kannanDiscontMap`,
  `isKannanContraction_kannanDiscontMap`, `pos_kannan_kannanDiscontMap`,
  `not_isDigitallyContinuousMap_kannanDiscontMap`,
  `exists_euclidean_kannan_not_isDigitallyContinuousMap`,
  `isEventuallyConstant_iterate_of_isKannanContraction`,
  `eventually_iterate_eq_fixedPt_of_isKannanContraction`,
  `existsUnique_fixedPt_of_isUniformlyDiscreteSpace_of_isKannanContraction`,
  `existsUnique_fixedPt_of_isUniformlyDiscreteSpace_kannan_pos`,
  `existsUnique_fixedPt_euclidean_of_isKannanContraction`, `existsUnique_fixedPt_kannanDiscontMap`.
- **Reich contractions, digital Reich contractions, and Okwegye–Akyenyi inequalities**:
  `IsReichContraction`, `isReichContraction_iff_exists_isCiricReichRusContraction`,
  `isReichContraction_of_isKannanContraction`, `IsReichContraction.existsUnique_fixedPt`,
  `IsDigitalReichContraction`, `isDigitalReichContraction_iff_const`,
  `isDigitalReichContraction_euclidean_iff_const`, `isReichContraction_hanCounterexampleMap`,
  `exists_ne_hanCounterexampleMap`, `not_isDigitalReichContraction_hanCounterexampleMap`,
  `IsOkAkMap1`, `IsOkAkMap2`, `eq_of_isOkAkMap1`, `eq_of_isOkAkMap2`, `isOkAkMap1_iff_const`,
  `isOkAkMap2_iff_const`, `eq_of_isOkAkMap1_or_isOkAkMap2`.

## Source correspondence

- Section 5 preamble, lines 1125–1129:
  `exists_pos_kannan_iff_exists_isKannanContraction`.
- Subsection 5.1, lines 1143–1150 (`\label{ParkEtAl3.1}`):
  `existsUnique_fixedPt_euclidean_of_isKannanContraction`, `existsUnique_fixedPt_kannanDiscontMap`.
- Subsection 5.1, lines 1158–1166 (`\label{KannanRemark}`): `kannanDiscontX0`, `kannanDiscontX1`,
  `kannanDiscontX2`, `kannanDiscontSet`, `isDigitalConnected_kannanDiscontSet`, `kannanDiscontMap`,
  `isKannanContraction_kannanDiscontMap`, `pos_kannan_kannanDiscontMap`,
  `not_isDigitallyContinuousMap_kannanDiscontMap`,
  `exists_euclidean_kannan_not_isDigitallyContinuousMap`.
- Subsection 5.1, lines 1172–1228 (`\label{ParkEtAl3.1Corrected}`):
  `isEventuallyConstant_iterate_of_isKannanContraction`,
  `eventually_iterate_eq_fixedPt_of_isKannanContraction`,
  `existsUnique_fixedPt_of_isUniformlyDiscreteSpace_of_isKannanContraction`,
  `existsUnique_fixedPt_of_isUniformlyDiscreteSpace_kannan_pos`.
- Subsections 5.2–5.3, lines 1230–1319 (`\label{OkAk3.1}`): bibliographic commentary and critique
  of an unproved literature assertion with ill-typed notation $\Psi(u) \subset \phi(u)$.
- Subsection 5.4, lines 1325–1361 (`\label{realReich}`, `\label{ReichDef}`): `IsReichContraction`,
  `isReichContraction_iff_exists_isCiricReichRusContraction`,
  `isReichContraction_of_isKannanContraction`, `IsReichContraction.existsUnique_fixedPt`,
  `IsDigitalReichContraction`.
- Subsection 5.4, lines 1384–1423 (`\label{ReichTriv}`, non-constant Reich witness reusing
  Example `\ref{counterHan5.1}`): `isDigitalReichContraction_iff_const`,
  `isDigitalReichContraction_euclidean_iff_const`, `isReichContraction_hanCounterexampleMap`,
  `exists_ne_hanCounterexampleMap`, `not_isDigitalReichContraction_hanCounterexampleMap`.
- Subsection 5.4, lines 1428–1524 (`\label{OkAk3.2}`, `\label{nonReichTriv}`): `IsOkAkMap1`,
  `IsOkAkMap2`, `eq_of_isOkAkMap1`, `eq_of_isOkAkMap2`, `isOkAkMap1_iff_const`,
  `isOkAkMap2_iff_const`, `eq_of_isOkAkMap1_or_isOkAkMap2`.

## Formalization notes

- Standing nonemptiness of digital metric spaces is made explicit via `[Nonempty X]` /
  `X.Nonempty`, and both the intended and literal `[sic]` readings of equation
  `(\ref{OK3.2ineq2})` are formalized via `IsOkAkMap1` and `IsOkAkMap2`.
-/

public section

namespace Papers.arxiv_2410_23459

open Finset Function Filter
open scoped Topology

/-! ### 1. Shared Three-Point Lattice Geometry in `Fin (n + 1) → ℤ` -/

section LatticeHelpers

private abbrev threePtSet (n : ℕ) : Set (Fin (n + 1) → ℤ) := {0, Pi.single 0 2, fun _ ↦ 1}

private lemma threePt_zero_ne_ones (n : ℕ) : (0 : Fin (n + 1) → ℤ) ≠ fun _ ↦ 1 :=
  fun h ↦ by have h0 := congrFun h 0; norm_num at h0

private lemma threePt_single_ne_ones (n : ℕ) : (Pi.single 0 2 : Fin (n + 1) → ℤ) ≠ fun _ ↦ 1 :=
  fun h ↦ by have h0 := congrFun h 0; simp at h0

private lemma dist_threePt_single_zero (n : ℕ) :
    @Dist.dist (threePtSet n) (euclideanMetricSpace (threePtSet n)).toDist
      ⟨Pi.single 0 2, Or.inr (Or.inl rfl)⟩ ⟨0, Or.inl rfl⟩ = 2 := by
  rw [euclideanMetricSpace_dist_eq]
  have hsum : ∑ i : Fin (n + 1),
      (((Pi.single 0 2 : Fin (n + 1) → ℤ) i : ℝ) - ((0 : Fin (n + 1) → ℤ) i : ℝ)) ^ 2 = 2 ^ 2 := by
    rw [Finset.sum_eq_single 0]
    · rw [Pi.single_eq_same]; norm_num
    · intro j _ hj; rw [Pi.single_eq_of_ne hj]; norm_num
    · intro h; exact (h (mem_univ 0)).elim
  change Real.sqrt (∑ i : Fin (n + 1),
    (((Pi.single 0 2 : Fin (n + 1) → ℤ) i : ℝ) - ((0 : Fin (n + 1) → ℤ) i : ℝ)) ^ 2) = 2
  rw [hsum, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]

private lemma dist_threePt_ones_of_ne {n : ℕ} {y : threePtSet n} (hy : y.1 ≠ fun _ ↦ 1) :
    @Dist.dist (threePtSet n) (euclideanMetricSpace (threePtSet n)).toDist
      ⟨fun _ ↦ 1, Or.inr (Or.inr rfl)⟩ y = Real.sqrt (n + 1) := by
  rcases y with ⟨yv, rfl | rfl | hy1⟩
  · rw [euclideanMetricSpace_dist_eq]
    change Real.sqrt (∑ i : Fin (n + 1),
      ((((fun _ : Fin (n + 1) ↦ (1 : ℤ)) i : ℝ) - ((0 : Fin (n + 1) → ℤ) i : ℝ)) ^ 2)) =
        Real.sqrt (n + 1)
    simp
  · rw [euclideanMetricSpace_dist_eq]
    have hcongr : ∑ i : Fin (n + 1),
        ((((fun _ : Fin (n + 1) ↦ (1 : ℤ)) i : ℝ) -
          ((Pi.single 0 2 : Fin (n + 1) → ℤ) i : ℝ)) ^ 2) = ∑ _ : Fin (n + 1), (1 : ℝ) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rcases eq_or_ne i 0 with rfl | hi <;>
        [rw [Pi.single_eq_same]; rw [Pi.single_eq_of_ne hi]] <;> norm_num
    change Real.sqrt (∑ i : Fin (n + 1),
      ((((fun _ : Fin (n + 1) ↦ (1 : ℤ)) i : ℝ) -
        ((Pi.single 0 2 : Fin (n + 1) → ℤ) i : ℝ)) ^ 2)) = Real.sqrt (n + 1)
    rw [hcongr]; simp
  · exact (hy hy1).elim

private lemma digitalGridGraph_zero_ones (n : ℕ) :
    (SimpleGraph.digitalGridGraph (n + 1) (n + 1)).Adj 0 (fun _ ↦ 1) :=
  digitalGridGraph_self_adj_iff.mpr ⟨threePt_zero_ne_ones n, fun _ ↦ by norm_num⟩

private lemma digitalGridGraph_single_two_ones (n : ℕ) :
    (SimpleGraph.digitalGridGraph (n + 1) (n + 1)).Adj (Pi.single 0 2) (fun _ ↦ 1) := by
  refine digitalGridGraph_self_adj_iff.mpr ⟨threePt_single_ne_ones n, fun j ↦ ?_⟩
  rcases eq_or_ne j 0 with rfl | hj <;>
    [rw [Pi.single_eq_same]; rw [Pi.single_eq_of_ne hj]] <;> norm_num

private lemma isDigitalConnected_threePtSet (n : ℕ) :
    ((SimpleGraph.digitalGridGraph (n + 1) (n + 1)).induce (threePtSet n)).IsDigitalConnected := by
  let mid : threePtSet n := ⟨fun _ ↦ 1, Or.inr (Or.inr rfl)⟩
  have hreach : ∀ u : threePtSet n,
      ((SimpleGraph.digitalGridGraph (n + 1) (n + 1)).induce (threePtSet n)).Reachable u mid := by
    rintro ⟨v, rfl | rfl | rfl⟩
    · exact SimpleGraph.Adj.reachable (digitalGridGraph_zero_ones n)
    · exact SimpleGraph.Adj.reachable (digitalGridGraph_single_two_ones n)
    · exact SimpleGraph.Reachable.refl mid
  rw [SimpleGraph.isDigitalConnected_iff_preconnected]
  exact fun u v ↦ (hreach u).trans (hreach v).symm

end LatticeHelpers

/-! ### 2. Kannan Contractions on Digital and Uniformly Discrete Metric Spaces -/

section KannanDigital

/-- Existence of a Kannan parameter `k ∈ (0, 1/2)` is equivalent to existence of `a ∈ [0, 1/2)`
satisfying `IsKannanContraction a S`. -/
theorem exists_pos_kannan_iff_exists_isKannanContraction {X : Type*} [PseudoMetricSpace X]
    {S : X → X} :
    (∃ k : ℝ, 0 < k ∧ k < 1 / 2 ∧
        ∀ x y : X, dist (S x) (S y) ≤ k * (dist x (S x) + dist y (S y))) ↔
      ∃ a : ℝ, IsKannanContraction a S := by
  refine ⟨fun ⟨k, hk0, hk1, hS⟩ ↦ ⟨k, isKannanContraction_iff.mpr ⟨hk0.le, hk1, hS⟩⟩, ?_⟩
  rintro ⟨a, ha⟩; rw [isKannanContraction_iff] at ha
  refine ⟨max a (1 / 4), lt_max_of_lt_right (by norm_num), max_lt ha.2.1 (by norm_num),
    fun x y ↦ (ha.2.2 x y).trans ?_⟩
  exact mul_le_mul_of_nonneg_right (le_max_left _ _) (add_nonneg dist_nonneg dist_nonneg)

/-- Origin `0` in `ℤ¹⁷` for the digitally discontinuous Euclidean Kannan contraction witness. -/
@[expose] def kannanDiscontX0 : Fin 17 → ℤ := 0
theorem kannanDiscontX0_def : kannanDiscontX0 = (0 : Fin 17 → ℤ) := rfl
@[simp, grind =] theorem kannanDiscontX0_apply (i : Fin 17) : kannanDiscontX0 i = 0 := rfl

/-- Point `(2, 0, …, 0)` in `ℤ¹⁷` for the digitally discontinuous Euclidean Kannan witness. -/
@[expose] def kannanDiscontX1 : Fin 17 → ℤ := Pi.single 0 2
theorem kannanDiscontX1_def : kannanDiscontX1 = (Pi.single 0 2 : Fin 17 → ℤ) := rfl
@[simp, grind =] theorem kannanDiscontX1_zero : kannanDiscontX1 0 = 2 := rfl
theorem kannanDiscontX1_of_ne_zero {i : Fin 17} (hi : i ≠ 0) : kannanDiscontX1 i = 0 := by
  rw [kannanDiscontX1_def, Pi.single_eq_of_ne hi]

/-- All-ones point `(1, 1, …, 1)` in `ℤ¹⁷` for the digitally discontinuous Kannan witness. -/
@[expose] def kannanDiscontX2 : Fin 17 → ℤ := fun _ ↦ 1
theorem kannanDiscontX2_def : kannanDiscontX2 = fun _ : Fin 17 ↦ (1 : ℤ) := rfl
@[simp, grind =] theorem kannanDiscontX2_apply (i : Fin 17) : kannanDiscontX2 i = 1 := rfl

/-- Three-point digital image `{x₀, x₁, x₂} ⊆ ℤ¹⁷` supporting a Euclidean Kannan contraction
that fails $(c_{17}, c_{17})$-continuity. -/
@[expose] def kannanDiscontSet : Set (Fin 17 → ℤ) :=
  {kannanDiscontX0, kannanDiscontX1, kannanDiscontX2}
theorem kannanDiscontSet_def :
    kannanDiscontSet = {kannanDiscontX0, kannanDiscontX1, kannanDiscontX2} := rfl
@[simp, grind =] theorem mem_kannanDiscontSet_iff {x : Fin 17 → ℤ} :
    x ∈ kannanDiscontSet ↔
      x = kannanDiscontX0 ∨ x = kannanDiscontX1 ∨ x = kannanDiscontX2 := Iff.rfl

/-- The digital image `kannanDiscontSet` is finite. -/
theorem finite_kannanDiscontSet : kannanDiscontSet.Finite :=
  ((Set.finite_singleton kannanDiscontX2).insert kannanDiscontX1).insert kannanDiscontX0

/-- The digital image `kannanDiscontSet` is nonempty. -/
theorem kannanDiscontSet_nonempty : kannanDiscontSet.Nonempty := ⟨kannanDiscontX0, Or.inl rfl⟩

/-- The three-point digital image `kannanDiscontSet` is $c_{17}$-connected. -/
theorem isDigitalConnected_kannanDiscontSet :
    ((SimpleGraph.digitalGridGraph 17 17).induce kannanDiscontSet).IsDigitalConnected :=
  isDigitalConnected_threePtSet 16

/-- Self-map on `kannanDiscontSet` sending `kannanDiscontX0 ↦ kannanDiscontX0`,
`kannanDiscontX1 ↦ kannanDiscontX0`, and `kannanDiscontX2 ↦ kannanDiscontX1`. -/
@[expose] def kannanDiscontMap (x : kannanDiscontSet) : kannanDiscontSet :=
  if x.1 = kannanDiscontX2 then ⟨kannanDiscontX1, Or.inr (Or.inl rfl)⟩
  else ⟨kannanDiscontX0, Or.inl rfl⟩
theorem kannanDiscontMap_def (x : kannanDiscontSet) :
    kannanDiscontMap x =
      if x.1 = kannanDiscontX2 then ⟨kannanDiscontX1, Or.inr (Or.inl rfl)⟩
      else ⟨kannanDiscontX0, Or.inl rfl⟩ := rfl
@[simp, grind =] theorem coe_kannanDiscontMap (x : kannanDiscontSet) :
    (kannanDiscontMap x : Fin 17 → ℤ) =
      if x.1 = kannanDiscontX2 then kannanDiscontX1 else kannanDiscontX0 := by
  rw [kannanDiscontMap_def]; split_ifs <;> rfl

/-- `kannanDiscontMap` fixes `kannanDiscontX0`. -/
theorem kannanDiscontMap_x0 :
    kannanDiscontMap ⟨kannanDiscontX0, Or.inl rfl⟩ = ⟨kannanDiscontX0, Or.inl rfl⟩ :=
  Subtype.ext (by simp [threePt_zero_ne_ones 16, kannanDiscontX0_def, kannanDiscontX2_def])

/-- `kannanDiscontMap` maps `kannanDiscontX1` to `kannanDiscontX0`. -/
theorem kannanDiscontMap_x1 :
    kannanDiscontMap ⟨kannanDiscontX1, Or.inr (Or.inl rfl)⟩ = ⟨kannanDiscontX0, Or.inl rfl⟩ :=
  Subtype.ext (by simp [threePt_single_ne_ones 16, kannanDiscontX1_def, kannanDiscontX2_def])

/-- `kannanDiscontMap` maps `kannanDiscontX2` to `kannanDiscontX1`. -/
theorem kannanDiscontMap_x2 :
    kannanDiscontMap ⟨kannanDiscontX2, Or.inr (Or.inr rfl)⟩ =
      ⟨kannanDiscontX1, Or.inr (Or.inl rfl)⟩ := Subtype.ext (by simp)

private lemma two_div_sqrt_seventeen_bounds :
    0 < 2 / Real.sqrt 17 ∧ 2 / Real.sqrt 17 < 1 / 2 := by
  have hpos : (0 : ℝ) < Real.sqrt 17 := by positivity
  have hgt4 : (4 : ℝ) < Real.sqrt 17 := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  exact ⟨by positivity, (div_lt_iff₀ hpos).mpr (by linarith)⟩

/-- `kannanDiscontMap` is a Euclidean Kannan contraction on `kannanDiscontSet` with parameter
`2 / Real.sqrt 17 < 1 / 2`. -/
theorem isKannanContraction_kannanDiscontMap :
    @IsKannanContraction kannanDiscontSet
      (euclideanMetricSpace kannanDiscontSet).toPseudoMetricSpace
      (2 / Real.sqrt 17) kannanDiscontMap := by
  let m := euclideanMetricSpace kannanDiscontSet
  let p0 : kannanDiscontSet := ⟨kannanDiscontX0, Or.inl rfl⟩
  let p1 : kannanDiscontSet := ⟨kannanDiscontX1, Or.inr (Or.inl rfl)⟩
  let p2 : kannanDiscontSet := ⟨kannanDiscontX2, Or.inr (Or.inr rfl)⟩
  have hb := two_div_sqrt_seventeen_bounds
  have hd10 : @Dist.dist _ m.toDist p1 p0 = 2 := dist_threePt_single_zero 16
  have hd21 : @Dist.dist _ m.toDist p2 p1 = Real.sqrt 17 :=
    (dist_threePt_ones_of_ne (n := 16) (y := p1) (threePt_single_ne_ones 16)).trans (by norm_num)
  have hmul : 2 / Real.sqrt 17 * Real.sqrt 17 = 2 :=
    div_mul_cancel₀ 2 (Real.sqrt_ne_zero'.mpr (by norm_num))
  have hbranch : ∀ u v : kannanDiscontSet, u.1 = kannanDiscontX2 → v.1 ≠ kannanDiscontX2 →
      @Dist.dist _ m.toDist (kannanDiscontMap u) (kannanDiscontMap v) ≤
        2 / Real.sqrt 17 * (@Dist.dist _ m.toDist u (kannanDiscontMap u) +
          @Dist.dist _ m.toDist v (kannanDiscontMap v)) := by
    intro u v hu hv
    have hu_eq : u = p2 := Subtype.ext hu
    have hmu : kannanDiscontMap u = p1 := Subtype.ext (by simp [hu, p1])
    have hmv : kannanDiscontMap v = p0 := Subtype.ext (by simp [hv, p0])
    rw [hmu, hmv, hu_eq, hd10, hd21]
    have hdv : 0 ≤ @Dist.dist _ m.toDist v p0 := @dist_nonneg _ m.toPseudoMetricSpace v p0
    nlinarith [hb.1.le]
  rw [@isKannanContraction_iff kannanDiscontSet m.toPseudoMetricSpace]
  refine ⟨hb.1.le, hb.2, fun x y ↦ ?_⟩
  by_cases hx : x.1 = kannanDiscontX2 <;> by_cases hy : y.1 = kannanDiscontX2
  · have hmx : kannanDiscontMap x = p1 := Subtype.ext (by simp [hx, p1])
    have hmy : kannanDiscontMap y = p1 := Subtype.ext (by simp [hy, p1])
    rw [hmx, hmy, @dist_self _ m.toPseudoMetricSpace]
    exact mul_nonneg hb.1.le (add_nonneg (@dist_nonneg _ m.toPseudoMetricSpace _ _)
      (@dist_nonneg _ m.toPseudoMetricSpace _ _))
  · exact hbranch x y hx hy
  · rw [@dist_comm _ m.toPseudoMetricSpace (kannanDiscontMap x) (kannanDiscontMap y),
      add_comm (@Dist.dist _ m.toDist x (kannanDiscontMap x))]
    exact hbranch y x hy hx
  · have hmx : kannanDiscontMap x = p0 := Subtype.ext (by simp [hx, p0])
    have hmy : kannanDiscontMap y = p0 := Subtype.ext (by simp [hy, p0])
    rw [hmx, hmy, @dist_self _ m.toPseudoMetricSpace]
    exact mul_nonneg hb.1.le (add_nonneg (@dist_nonneg _ m.toPseudoMetricSpace _ _)
      (@dist_nonneg _ m.toPseudoMetricSpace _ _))

/-- Strictly positive Kannan parameter bounds `0 < 2 / Real.sqrt 17 < 1 / 2` together with the
Euclidean Kannan contraction property of `kannanDiscontMap`. -/
theorem pos_kannan_kannanDiscontMap :
    0 < 2 / Real.sqrt 17 ∧ 2 / Real.sqrt 17 < 1 / 2 ∧
      @IsKannanContraction kannanDiscontSet
        (euclideanMetricSpace kannanDiscontSet).toPseudoMetricSpace
        (2 / Real.sqrt 17) kannanDiscontMap :=
  ⟨two_div_sqrt_seventeen_bounds.1, two_div_sqrt_seventeen_bounds.2,
    isKannanContraction_kannanDiscontMap⟩

/-- `kannanDiscontMap` is not $(c_{17}, c_{17})$-continuous on `kannanDiscontSet`. -/
theorem not_isDigitallyContinuousMap_kannanDiscontMap :
    ¬ ((SimpleGraph.digitalGridGraph 17 17).induce kannanDiscontSet).DigitalContinuous
        ((SimpleGraph.digitalGridGraph 17 17).induce kannanDiscontSet) kannanDiscontMap := by
  rw [digitalContinuous_induce_iff_adjOrEq]
  intro hcont
  have himg := hcont ⟨kannanDiscontX0, Or.inl rfl⟩ ⟨kannanDiscontX2, Or.inr (Or.inr rfl)⟩
    (digitalGridGraph_zero_ones 16)
  rw [kannanDiscontMap_x0, kannanDiscontMap_x2] at himg
  have hle := (digitalGridGraph_adjOrEq_iff_le_one.mp himg).2 0
  simp [kannanDiscontX0_apply, kannanDiscontX1_zero] at hle

/-- There exists a finite nonempty $c_{17}$-connected digital image `X ⊆ ℤ¹⁷`, a constant
`k ∈ (0, 1/2)`, and a Euclidean Kannan contraction `S : X → X` with parameter `k` that is not
$(c_{17}, c_{17})$-continuous. -/
theorem exists_euclidean_kannan_not_isDigitallyContinuousMap :
    ∃ (X : Set (Fin 17 → ℤ)) (k : ℝ) (S : X → X),
      X.Finite ∧ X.Nonempty ∧ ((SimpleGraph.digitalGridGraph 17 17).induce X).IsDigitalConnected ∧
        0 < k ∧ k < 1 / 2 ∧
        @IsKannanContraction X (euclideanMetricSpace X).toPseudoMetricSpace k S ∧
        ¬ ((SimpleGraph.digitalGridGraph 17 17).induce X).DigitalContinuous
            ((SimpleGraph.digitalGridGraph 17 17).induce X) S :=
  ⟨kannanDiscontSet, 2 / Real.sqrt 17, kannanDiscontMap, finite_kannanDiscontSet,
    kannanDiscontSet_nonempty, isDigitalConnected_kannanDiscontSet,
    two_div_sqrt_seventeen_bounds.1, two_div_sqrt_seventeen_bounds.2,
    isKannanContraction_kannanDiscontMap, not_isDigitallyContinuousMap_kannanDiscontMap⟩

/-- On a uniformly discrete metric space, every Picard orbit `fun n ↦ S^[n] x₀` of a Kannan
contraction `S` is eventually constant. -/
theorem isEventuallyConstant_iterate_of_isKannanContraction {X : Type*} [MetricSpace X]
    {α : ℝ} {S : X → X} (hX : Metric.IsUniformlyDiscreteSpace X)
    (hS : IsKannanContraction α S) (x₀ : X) : IsEventuallyConstant (fun n ↦ S^[n] x₀) :=
  isEventuallyConstant_of_cauchySeq hX (hS.cauchySeq_iterate x₀)

/-- On a uniformly discrete metric space, every Picard orbit of a Kannan contraction stabilizes
in finitely many steps at a fixed point of `S`. -/
theorem eventually_iterate_eq_fixedPt_of_isKannanContraction {X : Type*} [MetricSpace X]
    {α : ℝ} {S : X → X} (hX : Metric.IsUniformlyDiscreteSpace X)
    (hS : IsKannanContraction α S) (x₀ : X) :
    ∃ p : X, IsFixedPt S p ∧ ∀ᶠ n in atTop, S^[n] x₀ = p := by
  obtain ⟨m, hm⟩ := isEventuallyConstant_iff_exists_ge.mp
    (isEventuallyConstant_iterate_of_isKannanContraction hX hS x₀)
  refine ⟨S^[m] x₀, ?_, eventually_atTop.mpr ⟨m, hm⟩⟩
  change S (S^[m] x₀) = S^[m] x₀
  rw [← iterate_succ_apply' S m x₀]; exact hm (m + 1) (Nat.le_succ m)

/-- On a nonempty uniformly discrete metric space, every Kannan contraction admits a unique
fixed point. -/
theorem existsUnique_fixedPt_of_isUniformlyDiscreteSpace_of_isKannanContraction
    {X : Type*} [MetricSpace X] [Nonempty X] {α : ℝ} {S : X → X}
    (hX : Metric.IsUniformlyDiscreteSpace X) (hS : IsKannanContraction α S) :
    ∃! x : X, IsFixedPt S x :=
  let _ : CompleteSpace X := completeSpace_of_isUniformlyDiscreteSpace hX
  hS.existsUnique_fixedPt

/-- On a nonempty uniformly discrete metric space, every self-map `S : X → X` satisfying
`dist (S x) (S y) ≤ α * (dist x (S x) + dist y (S y))` for some `α ∈ (0, 1/2)` admits a unique
fixed point. -/
theorem existsUnique_fixedPt_of_isUniformlyDiscreteSpace_kannan_pos
    {X : Type*} [MetricSpace X] [Nonempty X] {α : ℝ} {S : X → X}
    (hX : Metric.IsUniformlyDiscreteSpace X) (hα0 : 0 < α) (hα1 : α < 1 / 2)
    (hS : ∀ x y : X, dist (S x) (S y) ≤ α * (dist x (S x) + dist y (S y))) :
    ∃! x : X, IsFixedPt S x :=
  existsUnique_fixedPt_of_isUniformlyDiscreteSpace_of_isKannanContraction hX
    (isKannanContraction_iff.mpr ⟨hα0.le, hα1, hS⟩)

/-- Every Kannan contraction on a nonempty digital image `X ⊆ ℤⁿ` equipped with the Euclidean
metric admits a unique fixed point. -/
theorem existsUnique_fixedPt_euclidean_of_isKannanContraction {n : ℕ}
    {X : Set (Fin n → ℤ)} (hX : X.Nonempty) {α : ℝ} {S : X → X}
    (hS : @IsKannanContraction X (euclideanMetricSpace X).toPseudoMetricSpace α S) :
    ∃! x : X, IsFixedPt S x :=
  @existsUnique_fixedPt_of_isUniformlyDiscreteSpace_of_isKannanContraction X
    (euclideanMetricSpace X) hX.to_subtype α S
    (isUniformlyDiscreteSpace_euclideanMetricSpace X) hS

/-- Non-vacuity specialization: the digitally discontinuous Euclidean Kannan contraction
`kannanDiscontMap` admits a unique fixed point in `kannanDiscontSet`. -/
theorem existsUnique_fixedPt_kannanDiscontMap :
    ∃! x : kannanDiscontSet, IsFixedPt kannanDiscontMap x :=
  existsUnique_fixedPt_euclidean_of_isKannanContraction kannanDiscontSet_nonempty
    isKannanContraction_kannanDiscontMap

end KannanDigital

/-! ### 3. Reich Contractions, Digital Reich Contractions, and Okwegye–Akyenyi Inequalities -/

section ReichAndOkAk

/-- A self-map `T : X → X` on a pseudometric space is a *Reich contraction* if there exist
nonnegative constants `a, b, c : ℝ` with `a + b + c < 1` such that
`dist (T x) (T y) ≤ a * dist x (T x) + b * dist y (T y) + c * dist x y` for all `x, y : X`. -/
@[expose] def IsReichContraction {X : Type*} [PseudoMetricSpace X] (T : X → X) : Prop :=
  ∃ a b c : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧ a + b + c < 1 ∧
    ∀ x y : X, dist (T x) (T y) ≤ a * dist x (T x) + b * dist y (T y) + c * dist x y
theorem isReichContraction_def {X : Type*} [PseudoMetricSpace X] (T : X → X) :
    IsReichContraction T =
      (∃ a b c : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧ a + b + c < 1 ∧
        ∀ x y : X, dist (T x) (T y) ≤ a * dist x (T x) + b * dist y (T y) + c * dist x y) := rfl
@[simp, grind =] theorem isReichContraction_iff {X : Type*} [PseudoMetricSpace X] {T : X → X} :
    IsReichContraction T ↔
      ∃ a b c : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧ a + b + c < 1 ∧
        ∀ x y : X, dist (T x) (T y) ≤ a * dist x (T x) + b * dist y (T y) + c * dist x y :=
  Iff.rfl

/-- Every Reich contraction symmetrizes to a Ćirić–Reich–Rus contraction with parameters
`(c, (a + b) / 2)`. -/
theorem IsReichContraction.exists_isCiricReichRusContraction {X : Type*} [PseudoMetricSpace X]
    {T : X → X} (hT : IsReichContraction T) : ∃ α β : ℝ, IsCiricReichRusContraction α β T := by
  rcases hT with ⟨a, b, c, ha, hb, hc, habc, hle⟩
  refine ⟨c, (a + b) / 2, isCiricReichRusContraction_iff.mpr
    ⟨hc, by linarith, by linarith, fun x y ↦ ?_⟩⟩
  have hxy := hle x y; have hyx := hle y x
  rw [dist_comm (T y) (T x), dist_comm y x] at hyx; linarith

/-- Symmetrization equivalence between `IsReichContraction` and existence of parameters for
`IsCiricReichRusContraction`. -/
theorem isReichContraction_iff_exists_isCiricReichRusContraction {X : Type*}
    [PseudoMetricSpace X] {T : X → X} :
    IsReichContraction T ↔ ∃ α β : ℝ, IsCiricReichRusContraction α β T := by
  refine ⟨IsReichContraction.exists_isCiricReichRusContraction, ?_⟩
  rintro ⟨α, β, h⟩; rw [isCiricReichRusContraction_iff] at h
  rcases h with ⟨hα, hβ, hsum, hle⟩
  exact ⟨β, β, α, hβ, hβ, hα, by linarith, fun x y ↦ by linarith [hle x y]⟩

/-- Every Kannan contraction is a Reich contraction. -/
theorem isReichContraction_of_isKannanContraction {X : Type*} [PseudoMetricSpace X] {a : ℝ}
    {T : X → X} (hT : IsKannanContraction a T) : IsReichContraction T :=
  isReichContraction_iff_exists_isCiricReichRusContraction.mpr ⟨0, a, hT.isCiricReichRusContraction⟩

namespace IsReichContraction

/-- Every Picard orbit of a Reich contraction on a pseudometric space is Cauchy. -/
theorem cauchySeq_iterate {X : Type*} [PseudoMetricSpace X] {T : X → X}
    (hT : IsReichContraction T) (x₀ : X) : CauchySeq (fun n ↦ T^[n] x₀) :=
  let ⟨_, _, h⟩ := hT.exists_isCiricReichRusContraction; h.cauchySeq_iterate x₀

/-- A Reich contraction on a metric space has at most one fixed point. -/
theorem eq_of_isFixedPt {X : Type*} [MetricSpace X] {T : X → X} (hT : IsReichContraction T)
    {p q : X} (hp : IsFixedPt T p) (hq : IsFixedPt T q) : p = q :=
  let ⟨_, _, h⟩ := hT.exists_isCiricReichRusContraction; h.eq_of_isFixedPt hp hq

/-- Reich's fixed-point theorem: every Reich contraction on a nonempty complete metric space
admits a unique fixed point. -/
theorem existsUnique_fixedPt {X : Type*} [MetricSpace X] [CompleteSpace X] [Nonempty X]
    {T : X → X} (hT : IsReichContraction T) : ∃! p : X, IsFixedPt T p :=
  let ⟨_, _, h⟩ := hT.exists_isCiricReichRusContraction; h.existsUnique_fixedPt

/-- Every Reich contraction on a nonempty uniformly discrete metric space admits a unique fixed
point. -/
theorem existsUnique_fixedPt_of_isUniformlyDiscreteSpace {X : Type*} [MetricSpace X]
    [Nonempty X] {T : X → X} (hX : Metric.IsUniformlyDiscreteSpace X)
    (hT : IsReichContraction T) : ∃! p : X, IsFixedPt T p :=
  let _ : CompleteSpace X := completeSpace_of_isUniformlyDiscreteSpace hX
  hT.existsUnique_fixedPt

end IsReichContraction

/-- A self-map `f : X → X` on a pseudometric space is a *digital Reich contraction* if
`dist (f x) (f y) ≤ a * dist x (f x) + b * dist y (f y) + c * dist x y` holds for all nonnegative
`a, b, c : ℝ` with `a + b + c < 1` and all `x, y : X`. -/
@[expose] def IsDigitalReichContraction {X : Type*} [PseudoMetricSpace X] (f : X → X) : Prop :=
  ∀ a b c : ℝ, 0 ≤ a → 0 ≤ b → 0 ≤ c → a + b + c < 1 →
    ∀ x y : X, dist (f x) (f y) ≤ a * dist x (f x) + b * dist y (f y) + c * dist x y
theorem isDigitalReichContraction_def {X : Type*} [PseudoMetricSpace X] (f : X → X) :
    IsDigitalReichContraction f =
      (∀ a b c : ℝ, 0 ≤ a → 0 ≤ b → 0 ≤ c → a + b + c < 1 →
        ∀ x y : X, dist (f x) (f y) ≤ a * dist x (f x) + b * dist y (f y) + c * dist x y) := rfl
@[simp, grind =] theorem isDigitalReichContraction_iff {X : Type*} [PseudoMetricSpace X]
    {f : X → X} :
    IsDigitalReichContraction f ↔
      ∀ a b c : ℝ, 0 ≤ a → 0 ≤ b → 0 ≤ c → a + b + c < 1 →
        ∀ x y : X, dist (f x) (f y) ≤ a * dist x (f x) + b * dist y (f y) + c * dist x y :=
  Iff.rfl

/-- On any metric space, `f` is a digital Reich contraction if and only if `f` is constant. -/
theorem isDigitalReichContraction_iff_const {X : Type*} [MetricSpace X] {f : X → X} :
    IsDigitalReichContraction f ↔ ∀ x y : X, f x = f y := by
  refine ⟨fun hf x y ↦ dist_le_zero.mp ?_, fun hconst a b c ha hb hc _ x y ↦ ?_⟩
  · simpa using hf 0 0 0 le_rfl le_rfl le_rfl (by norm_num) x y
  · rw [hconst x y, dist_self]; positivity

/-- On any digital image `X ⊆ ℤⁿ` equipped with the Euclidean metric, `f : X → X` is a digital
Reich contraction if and only if `f` is constant. -/
theorem isDigitalReichContraction_euclidean_iff_const {n : ℕ}
    {X : Set (Fin n → ℤ)} {f : X → X} :
    @IsDigitalReichContraction X (euclideanMetricSpace X).toPseudoMetricSpace f ↔
      ∀ x y : X, f x = f y :=
  @isDigitalReichContraction_iff_const X (euclideanMetricSpace X) f

/-- `hanCounterexampleMap` from Example `\ref{counterHan5.1}` is a Euclidean Reich contraction on
`hanCounterexampleSet`, witnessed by `a = 0`, `b = 0`, and `c = 2 / Real.sqrt 5`. -/
theorem isReichContraction_hanCounterexampleMap :
    @IsReichContraction hanCounterexampleSet
      (euclideanMetricSpace hanCounterexampleSet).toPseudoMetricSpace hanCounterexampleMap := by
  have hc1 : 2 / Real.sqrt 5 < 1 := (div_lt_one (by positivity)).mpr two_lt_sqrt_five
  refine ⟨0, 0, 2 / Real.sqrt 5, le_rfl, le_rfl, by positivity, by linarith, fun x y ↦ ?_⟩
  simpa using dist_hanCounterexampleMap_le x y

/-- `hanCounterexampleMap` is non-constant on `hanCounterexampleSet`. -/
theorem exists_ne_hanCounterexampleMap :
    ∃ x y : hanCounterexampleSet, hanCounterexampleMap x ≠ hanCounterexampleMap y := by
  refine ⟨hanPt0, hanPt2, ?_⟩
  rw [hanCounterexampleMap_pt0, hanCounterexampleMap_pt2]
  exact Subtype.coe_ne_coe.mp hanCounterexampleX0_ne_X1

/-- `hanCounterexampleMap` is not a digital Reich contraction under the Euclidean metric. -/
theorem not_isDigitalReichContraction_hanCounterexampleMap :
    ¬ @IsDigitalReichContraction hanCounterexampleSet
        (euclideanMetricSpace hanCounterexampleSet).toPseudoMetricSpace hanCounterexampleMap := by
  rw [isDigitalReichContraction_euclidean_iff_const]
  obtain ⟨x, y, hne⟩ := exists_ne_hanCounterexampleMap
  exact fun hall ↦ hne (hall x y)

/-- First Okwegye–Akyenyi universal-coefficient inequality: for all nonnegative `a, b, c : ℝ`
with `a + b + c < 1` and all `u, v : X`,
`dist (F u) (F v) ≤ a * dist (F u) (F (F u)) + b * dist (F v) (F (F v)) + c * dist (F u) (F v)`. -/
@[expose] def IsOkAkMap1 {X : Type*} [PseudoMetricSpace X] (F : X → X) : Prop :=
  ∀ a b c : ℝ, 0 ≤ a → 0 ≤ b → 0 ≤ c → a + b + c < 1 →
    ∀ u v : X,
      dist (F u) (F v) ≤
        a * dist (F u) (F (F u)) + b * dist (F v) (F (F v)) + c * dist (F u) (F v)
theorem isOkAkMap1_def {X : Type*} [PseudoMetricSpace X] (F : X → X) :
    IsOkAkMap1 F =
      (∀ a b c : ℝ, 0 ≤ a → 0 ≤ b → 0 ≤ c → a + b + c < 1 →
        ∀ u v : X,
          dist (F u) (F v) ≤
            a * dist (F u) (F (F u)) + b * dist (F v) (F (F v)) + c * dist (F u) (F v)) := rfl
@[simp, grind =] theorem isOkAkMap1_iff {X : Type*} [PseudoMetricSpace X] {F : X → X} :
    IsOkAkMap1 F ↔
      ∀ a b c : ℝ, 0 ≤ a → 0 ≤ b → 0 ≤ c → a + b + c < 1 →
        ∀ u v : X,
          dist (F u) (F v) ≤
            a * dist (F u) (F (F u)) + b * dist (F v) (F (F v)) + c * dist (F u) (F v) :=
  Iff.rfl

/-- Second (literal `[sic]`) Okwegye–Akyenyi universal-coefficient inequality: for all nonnegative
`a, b, c : ℝ` with `a + b + c < 1` and all `u, v : X`,
`dist (F u) (F v) ≤ a * dist (F u) (F (F v)) + b * dist (F v) (F (F v)) + c * dist (F u) (F v)`. -/
@[expose] def IsOkAkMap2 {X : Type*} [PseudoMetricSpace X] (F : X → X) : Prop :=
  ∀ a b c : ℝ, 0 ≤ a → 0 ≤ b → 0 ≤ c → a + b + c < 1 →
    ∀ u v : X,
      dist (F u) (F v) ≤
        a * dist (F u) (F (F v)) + b * dist (F v) (F (F v)) + c * dist (F u) (F v)
theorem isOkAkMap2_def {X : Type*} [PseudoMetricSpace X] (F : X → X) :
    IsOkAkMap2 F =
      (∀ a b c : ℝ, 0 ≤ a → 0 ≤ b → 0 ≤ c → a + b + c < 1 →
        ∀ u v : X,
          dist (F u) (F v) ≤
            a * dist (F u) (F (F v)) + b * dist (F v) (F (F v)) + c * dist (F u) (F v)) := rfl
@[simp, grind =] theorem isOkAkMap2_iff {X : Type*} [PseudoMetricSpace X] {F : X → X} :
    IsOkAkMap2 F ↔
      ∀ a b c : ℝ, 0 ≤ a → 0 ≤ b → 0 ≤ c → a + b + c < 1 →
        ∀ u v : X,
          dist (F u) (F v) ≤
            a * dist (F u) (F (F v)) + b * dist (F v) (F (F v)) + c * dist (F u) (F v) :=
  Iff.rfl

/-- Every self-map on a metric space satisfying `IsOkAkMap1` is constant. -/
theorem eq_of_isOkAkMap1 {X : Type*} [MetricSpace X] {F : X → X} (hF : IsOkAkMap1 F)
    (u v : X) : F u = F v :=
  dist_le_zero.mp (by linarith [hF 0 0 (1 / 2) le_rfl le_rfl (by norm_num) (by norm_num) u v])

/-- Every self-map on a metric space satisfying `IsOkAkMap2` is constant. -/
theorem eq_of_isOkAkMap2 {X : Type*} [MetricSpace X] {F : X → X} (hF : IsOkAkMap2 F)
    (u v : X) : F u = F v :=
  dist_le_zero.mp (by linarith [hF 0 0 (1 / 2) le_rfl le_rfl (by norm_num) (by norm_num) u v])

/-- On any metric space, `F` satisfies `IsOkAkMap1` if and only if `F` is constant. -/
theorem isOkAkMap1_iff_const {X : Type*} [MetricSpace X] {F : X → X} :
    IsOkAkMap1 F ↔ ∀ u v : X, F u = F v := by
  refine ⟨fun hF u v ↦ eq_of_isOkAkMap1 hF u v, fun hconst a b c ha hb hc _ u v ↦ ?_⟩
  rw [hconst u v, dist_self]; positivity

/-- On any metric space, `F` satisfies `IsOkAkMap2` if and only if `F` is constant. -/
theorem isOkAkMap2_iff_const {X : Type*} [MetricSpace X] {F : X → X} :
    IsOkAkMap2 F ↔ ∀ u v : X, F u = F v := by
  refine ⟨fun hF u v ↦ eq_of_isOkAkMap2 hF u v, fun hconst a b c ha hb hc _ u v ↦ ?_⟩
  rw [hconst u v, dist_self]; positivity

/-- Every self-map on a metric space satisfying either `IsOkAkMap1` or `IsOkAkMap2` is constant. -/
theorem eq_of_isOkAkMap1_or_isOkAkMap2 {X : Type*} [MetricSpace X] {F : X → X}
    (hF : IsOkAkMap1 F ∨ IsOkAkMap2 F) (u v : X) : F u = F v :=
  hF.elim (fun h1 ↦ eq_of_isOkAkMap1 h1 u v) (fun h2 ↦ eq_of_isOkAkMap2 h2 u v)

end ReichAndOkAk

end Papers.arxiv_2410_23459
