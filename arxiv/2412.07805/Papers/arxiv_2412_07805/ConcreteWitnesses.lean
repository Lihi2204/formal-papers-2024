module
/- Lean 4 formalization code license: Apache-2.0 (see `formalization.yaml`).
   Source paper attribution (adapted work): "The distilled Vietoris-Rips filtration for
   persistent homology and a new memory-efficient algorithm" by Musashi Ayrton Koyama, Vanessa
   Robins, Katharine Turner (2024), https://arxiv.org/abs/2412.07805v1 (arXiv:2412.07805v1).
   Source paper copyright (c) 2024 The Authors, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/).
   Modifications: adapted into Lean 4 formal statements and proofs; provided without
   warranties, and no endorsement by the original authors is implied. See `README.md`. -/

import Mathlib.Tactic.FinCases
public import Papers.arxiv_2412_07805.AlgorithmAndRNC

/-!
# Concrete Finite Metric Space Witnesses and Unconditional Predicate Producers

This module constructs concrete finite planar `L¹` metric spaces (`Tri235`, `Square4`,
`TailedSquare5`) and explicit partial matchings (`cyclicTriangleMatching`, `singleEdgeMatching`)
providing:
- End-to-end simultaneous non-vacuity witness `main_theorems_end_to_end_nonvacuous` on `Square4`
  (with nontrivial `H_1 ≅ ZMod 2`, positive `b(Square4)`, and strict simplex reduction
  `|𝒟_2^1(Square4)| < |𝒱_2(Square4)|`),
- Non-vacuous simultaneous witnesses `sq4_lune_apparent_pair_nonvacuous` (symmetric `Square4`
  with `NoEqualDiamCofaceTie` and `¬ HasDistinctEdgeDiameters`) and
  `tri235_lune_apparent_pair_nonvacuous` for Lemma 3.2 together with concrete unconditional
  producers for every persistence, homology, and Morse predicate,
- Strict clipping witness `tailedSquare5_crng_ssubset_rng` (`CRNG(TailedSquare5) ⊂
  RNG(TailedSquare5)`),
- Explicit gradient 3-cycle `isGradientCycle_cyclicTriangle` and Morse digraph edge
  `morseEdge_singleEdgeMatching`.
-/

public section

namespace Papers.arxiv_2412_07805

open Finset

/-! ## Planar `L¹` Point Cloud Framework -/

/-- Typeclass asserting injectivity of a coordinate map `Fin n → ℝ × ℝ`. -/
class InjectiveCoords {n : ℕ} (coords : Fin n → ℝ × ℝ) : Prop where
  /-- Coordinate injectivity proof. -/
  injective : Function.Injective coords

/-- Finite point cloud on `n` labeled points equipped with planar `L¹` metric. -/
structure PlanarL1Cloud {n : ℕ} (coords : Fin n → ℝ × ℝ) where
  /-- Point index in `Fin n`. -/
  idx : Fin n

instance {n : ℕ} (coords : Fin n → ℝ × ℝ) : DecidableEq (PlanarL1Cloud coords)
  | ⟨a⟩, ⟨b⟩ =>
    if h : a = b then isTrue (congrArg PlanarL1Cloud.mk h)
    else isFalse fun heq => h (congrArg PlanarL1Cloud.idx heq)

/-- Canonical bijection between `PlanarL1Cloud coords` and `Fin n`. -/
@[expose] def planarL1EquivFin {n : ℕ} (coords : Fin n → ℝ × ℝ) : PlanarL1Cloud coords ≃ Fin n where
  toFun := PlanarL1Cloud.idx
  invFun := PlanarL1Cloud.mk
  left_inv := fun ⟨_⟩ => rfl
  right_inv := fun _ => rfl

instance {n : ℕ} (coords : Fin n → ℝ × ℝ) : Fintype (PlanarL1Cloud coords) :=
  Fintype.ofEquiv (Fin n) (planarL1EquivFin coords).symm

@[simp]
theorem card_planarL1Cloud {n : ℕ} (coords : Fin n → ℝ × ℝ) :
    Fintype.card (PlanarL1Cloud coords) = n :=
  (Fintype.card_congr (planarL1EquivFin coords)).trans (Fintype.card_fin n)

/-- Canonical vertex labeling `ψ` preserving `idx : Fin n`. -/
@[expose] def planarLabelEquiv {n : ℕ} (coords : Fin n → ℝ × ℝ) :
    PlanarL1Cloud coords ≃ Fin (Fintype.card (PlanarL1Cloud coords)) :=
  (planarL1EquivFin coords).trans (finCongr (card_planarL1Cloud coords).symm)

@[simp]
theorem planarLabelEquiv_val {n : ℕ} (coords : Fin n → ℝ × ℝ) (u : PlanarL1Cloud coords) :
    (planarLabelEquiv coords u).val = u.idx.val :=
  rfl

@[simp]
theorem planarLabelEquiv_lt_iff {n : ℕ} (coords : Fin n → ℝ × ℝ)
    (u v : PlanarL1Cloud coords) :
    planarLabelEquiv coords u < planarLabelEquiv coords v ↔ u.idx < v.idx :=
  Iff.rfl

instance {n : ℕ} (coords : Fin n → ℝ × ℝ) [InjectiveCoords coords] :
    MetricSpace (PlanarL1Cloud coords) where
  dist u v := |(coords u.idx).1 - (coords v.idx).1| + |(coords u.idx).2 - (coords v.idx).2|
  dist_self u := by simp
  dist_comm u v := by
    rw [abs_sub_comm (coords u.idx).1, abs_sub_comm (coords u.idx).2]
  dist_triangle u v w := by
    have h1 := abs_sub_le (coords u.idx).1 (coords v.idx).1 (coords w.idx).1
    have h2 := abs_sub_le (coords u.idx).2 (coords v.idx).2 (coords w.idx).2
    linarith
  eq_of_dist_eq_zero {u v} huv := by
    have h1 : 0 ≤ |(coords u.idx).1 - (coords v.idx).1| := abs_nonneg _
    have h2 : 0 ≤ |(coords u.idx).2 - (coords v.idx).2| := abs_nonneg _
    have hsum :
        |(coords u.idx).1 - (coords v.idx).1| + |(coords u.idx).2 - (coords v.idx).2| = 0 :=
      huv
    have hz1 : |(coords u.idx).1 - (coords v.idx).1| = 0 := by linarith
    have hz2 : |(coords u.idx).2 - (coords v.idx).2| = 0 := by linarith
    have hc : coords u.idx = coords v.idx :=
      Prod.ext (sub_eq_zero.mp (abs_eq_zero.mp hz1)) (sub_eq_zero.mp (abs_eq_zero.mp hz2))
    cases u
    cases v
    simpa using InjectiveCoords.injective (coords := coords) hc

/-! ## Witness 1: Explicit Gradient Cycle and Morse Edge Producers on `Fin 3` -/

/-- Explicit cyclic partial matching on `{0, 1, 2}`: `{0} ↔ {0,1}`, `{1} ↔ {1,2}`, `{2} ↔ {0,2}`. -/
def cyclicTrianglePairFn (s : Finset (Fin 3)) : Finset (Fin 3) :=
  if s = {0} then {0, 1}
  else if s = {0, 1} then {0}
  else if s = {1} then {1, 2}
  else if s = {1, 2} then {1}
  else if s = {2} then {0, 2}
  else if s = {0, 2} then {2}
  else s

/-- Cyclic partial matching on `{0, 1, 2}` realizing a gradient 3-cycle. -/
def cyclicTriangleMatching : PartialMatching (⊤ : PreAbstractSimplicialComplex (Fin 3)) where
  matched := {{0}, {0, 1}, {1}, {1, 2}, {2}, {0, 2}}
  pair := cyclicTrianglePairFn
  matched_mem σ hσ := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hσ
    rcases hσ with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨0, by decide⟩
    · exact ⟨0, by decide⟩
    · exact ⟨1, by decide⟩
    · exact ⟨1, by decide⟩
    · exact ⟨2, by decide⟩
    · exact ⟨0, by decide⟩
  pair_mem := by
    decide +revert
  pair_involutive := by
    decide +revert
  pair_covers σ hσ := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hσ
    rcases hσ with rfl | rfl | rfl | rfl | rfl | rfl
    · left
      exact ⟨by decide, by decide⟩
    · right
      exact ⟨by decide, by decide⟩
    · left
      exact ⟨by decide, by decide⟩
    · right
      exact ⟨by decide, by decide⟩
    · left
      exact ⟨by decide, by decide⟩
    · right
      exact ⟨by decide, by decide⟩

/-- Concrete unconditional producer for `IsGradientCycle`. -/
theorem isGradientCycle_cyclicTriangle :
    IsGradientCycle cyclicTriangleMatching [{0, 1}, {0, 2}, {1, 2}] := by
  refine ⟨by decide, by decide, ?_, ?_⟩
  · intro σ hσ
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hσ
    rcases hσ with rfl | rfl | rfl
    · exact ⟨by simp [cyclicTriangleMatching], by decide, by decide⟩
    · exact ⟨by simp [cyclicTriangleMatching], by decide, by decide⟩
    · exact ⟨by simp [cyclicTriangleMatching], by decide, by decide⟩
  · intro i
    fin_cases i
    · exact ⟨by decide, by decide⟩
    · exact ⟨by decide, by decide⟩
    · exact ⟨by decide, by decide⟩

/-- Single-pair matching `{0} ↔ {0, 1}` on `Fin 3`, producing a concrete `MorseEdge` from `{0, 2}`
to `{0, 1}`. -/
def singleEdgePairFn (s : Finset (Fin 3)) : Finset (Fin 3) :=
  if s = {0} then {0, 1}
  else if s = {0, 1} then {0}
  else s

/-- Single-pair partial matching `{0} ↔ {0, 1}` on `Fin 3`. -/
def singleEdgeMatching : PartialMatching (⊤ : PreAbstractSimplicialComplex (Fin 3)) where
  matched := {{0}, {0, 1}}
  pair := singleEdgePairFn
  matched_mem σ hσ := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hσ
    rcases hσ with rfl | rfl
    · exact ⟨0, by decide⟩
    · exact ⟨0, by decide⟩
  pair_mem := by
    decide +revert
  pair_involutive := by
    decide +revert
  pair_covers σ hσ := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hσ
    rcases hσ with rfl | rfl
    · left
      exact ⟨by decide, by decide⟩
    · right
      exact ⟨by decide, by decide⟩

/-- Concrete unconditional producer for `MorseEdge`. -/
theorem morseEdge_singleEdgeMatching :
    MorseEdge (⊤ : PreAbstractSimplicialComplex (Fin 3)) singleEdgeMatching 1
      ⟨{0, 2}, by decide⟩ ⟨{0, 1}, by decide⟩ :=
  ⟨⟨0, by decide⟩, ⟨0, by decide⟩, by simp [singleEdgeMatching], by decide,
    ⟨by decide, by decide⟩⟩

/-- Concrete unconditional producers for simplicial face/coface/covering predicates on `Fin 2`. -/
theorem concrete_simplicial_predicates_fin2 :
    IsPowersetSimplicialComplex ({0, 1} : Finset (Fin 2))
      {σ : Finset (Fin 2) | σ ⊆ ({0, 1} : Finset (Fin 2))} ∧
    IsQSimplex (⊤ : PreAbstractSimplicialComplex (Fin 2)) 1 ({0, 1} : Finset (Fin 2)) ∧
    IsProperFace (⊤ : PreAbstractSimplicialComplex (Fin 2)) {0} {0, 1} ∧
    IsProperCoface (⊤ : PreAbstractSimplicialComplex (Fin 2)) {0, 1} {0} ∧
    IsFace (⊤ : PreAbstractSimplicialComplex (Fin 2)) {0} {0, 1} ∧
    IsCoface (⊤ : PreAbstractSimplicialComplex (Fin 2)) {0, 1} {0} ∧
    SimplicialCovers ({0} : Finset (Fin 2)) {0, 1} ∧
    CoversInPoset ({0, 1} : Finset (Fin 2)) {0} := by
  refine ⟨isPowersetSimplicialComplex_powerset _, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨⟨0, by decide⟩, by decide⟩
  · exact ⟨⟨0, by decide⟩, ⟨0, by decide⟩, by decide⟩
  · exact ⟨⟨0, by decide⟩, ⟨0, by decide⟩, by decide⟩
  · exact ⟨⟨0, by decide⟩, ⟨0, by decide⟩, by decide⟩
  · exact ⟨⟨0, by decide⟩, ⟨0, by decide⟩, by decide⟩
  · exact ⟨by decide, by decide⟩
  · rw [coversInPoset_iff]
    refine ⟨by decide, fun ⟨c, hc1, hc2⟩ => ?_⟩
    have hcard1 : (1 : ℕ) < c.card := by
      simpa using Finset.card_lt_card hc1
    have hcard2 : c.card < 2 := by
      simpa using Finset.card_lt_card hc2
    omega

/-! ## Witness 2: Asymmetric 3-Point Space `Tri235` (Lemma 3.2 & Persistence Producers) -/

/-- Planar `L¹` coordinates of the 3-point space `Tri235` with edge lengths `2, 3, 5`. -/
def tri235Coords : Fin 3 → ℝ × ℝ
  | 0 => (0, 3)
  | 1 => (2, 3)
  | 2 => (2, 0)

instance : InjectiveCoords tri235Coords where
  injective u v huv := by
    fin_cases u
    · fin_cases v
      · rfl
      · norm_num [tri235Coords] at huv
      · norm_num [tri235Coords] at huv
    · fin_cases v
      · norm_num [tri235Coords] at huv
      · rfl
      · norm_num [tri235Coords] at huv
    · fin_cases v
      · norm_num [tri235Coords] at huv
      · norm_num [tri235Coords] at huv
      · rfl

/-- Asymmetric 3-point planar `L¹` metric space with pairwise distances `2, 3, 5`. -/
abbrev Tri235 := PlanarL1Cloud tri235Coords

/-- Canonical vertex labeling `ψ` on `Tri235`. -/
abbrev ψTri235 : Tri235 ≃ Fin (Fintype.card Tri235) := planarLabelEquiv tri235Coords

theorem tri235_dist_01 : dist (⟨0⟩ : Tri235) ⟨1⟩ = 2 := by
  change |(0 : ℝ) - 2| + |(3 : ℝ) - 3| = 2
  norm_num

theorem tri235_dist_12 : dist (⟨1⟩ : Tri235) ⟨2⟩ = 3 := by
  change |(2 : ℝ) - 2| + |(3 : ℝ) - 0| = 3
  norm_num

theorem tri235_dist_02 : dist (⟨0⟩ : Tri235) ⟨2⟩ = 5 := by
  change |(0 : ℝ) - 2| + |(3 : ℝ) - 0| = 5
  norm_num

theorem tri235_edge_cases (e : Finset Tri235) (he : e.card = 2) :
    e = {⟨0⟩, ⟨1⟩} ∨ e = {⟨1⟩, ⟨2⟩} ∨ e = {⟨0⟩, ⟨2⟩} := by
  have hsub : e ∈ (Finset.univ : Finset Tri235).powersetCard 2 :=
    Finset.mem_powersetCard.mpr ⟨Finset.subset_univ e, he⟩
  clear he
  revert e
  decide

/-- Concrete unconditional producer for `HasDistinctEdgeDiameters`. -/
theorem tri235_hasDistinctEdgeDiameters : HasDistinctEdgeDiameters Tri235 := by
  intro e₁ e₂ h₁ h₂ hd
  have hd01 : simplexDiam ({(⟨0⟩ : Tri235), ⟨1⟩} : Finset Tri235) = 2 := by
    rw [simplexDiam_pair, tri235_dist_01]
  have hd12 : simplexDiam ({(⟨1⟩ : Tri235), ⟨2⟩} : Finset Tri235) = 3 := by
    rw [simplexDiam_pair, tri235_dist_12]
  have hd02 : simplexDiam ({(⟨0⟩ : Tri235), ⟨2⟩} : Finset Tri235) = 5 := by
    rw [simplexDiam_pair, tri235_dist_02]
  rcases tri235_edge_cases e₁ h₁ with rfl | rfl | rfl
  · rcases tri235_edge_cases e₂ h₂ with rfl | rfl | rfl
    · rfl
    · rw [hd01, hd12] at hd
      norm_num at hd
    · rw [hd01, hd02] at hd
      norm_num at hd
  · rcases tri235_edge_cases e₂ h₂ with rfl | rfl | rfl
    · rw [hd12, hd01] at hd
      norm_num at hd
    · rfl
    · rw [hd12, hd02] at hd
      norm_num at hd
  · rcases tri235_edge_cases e₂ h₂ with rfl | rfl | rfl
    · rw [hd02, hd01] at hd
      norm_num at hd
    · rw [hd02, hd12] at hd
      norm_num at hd
    · rfl

/-- Non-vacuous simultaneous instantiation of all hypotheses of **Lemma 3.2** (`lune_apparent_pair`)
producing an explicit degree-`1` apparent pair on `Tri235`. -/
theorem tri235_lune_apparent_pair_nonvacuous :
    ∃ (τ : Simplex Tri235 1) (hlune : (lune ψTri235 τ.1).Nonempty),
      HasDistinctEdgeDiameters Tri235 ∧
      IsApparentPair
        (simplexWiseVietorisRipsFiltration Tri235 ψTri235) 1
        (vrIndexOf ψTri235 τ.1 τ.nonempty)
        (vrIndexOf ψTri235
          (insert (earliestPoint ψTri235 (lune ψTri235 τ.1) hlune) τ.1)
          (Finset.insert_nonempty _ τ.1)) := by
  let τ : Simplex Tri235 1 := ⟨{⟨0⟩, ⟨2⟩}, by decide⟩
  have h1_lune : (⟨1⟩ : Tri235) ∈ lune ψTri235 τ.1 := by
    rw [mem_lune_iff]
    intro y hy
    have hd02 : simplexDiam τ.1 = 5 := by
      change simplexDiam ({(⟨0⟩ : Tri235), ⟨2⟩} : Finset Tri235) = 5
      rw [simplexDiam_pair, tri235_dist_02]
    rcases Finset.mem_insert.mp hy with rfl | hy2
    · left
      have her : insert (⟨1⟩ : Tri235) (τ.1.erase ⟨0⟩) = {⟨1⟩, ⟨2⟩} := by decide
      rw [her, simplexDiam_pair, tri235_dist_12, hd02]
      norm_num
    · have hy_eq : y = ⟨2⟩ := Finset.mem_singleton.mp hy2
      subst hy_eq
      left
      have her : insert (⟨1⟩ : Tri235) (τ.1.erase ⟨2⟩) = {⟨1⟩, ⟨0⟩} := by decide
      rw [her, simplexDiam_pair, dist_comm, tri235_dist_01, hd02]
      norm_num
  have hlune : (lune ψTri235 τ.1).Nonempty := ⟨⟨1⟩, h1_lune⟩
  exact ⟨τ, hlune, tri235_hasDistinctEdgeDiameters,
    lune_apparent_pair_of_hasDistinctEdgeDiameters ψTri235
      tri235_hasDistinctEdgeDiameters le_rfl τ hlune⟩

/-- Concrete unconditional witness simultaneously instantiating `IsCombinatorialApparentPair`,
`IsLatestProperFace`, `IsEarliestProperCoface`, `IsPersistencePair`, `SimplexGivesBirth`,
`SimplexKills`, `IsBornAt`, `DiesAt`, `MergesWithOlder`, `HasTrivialPersistence` (on `i ≠ j`), and
`simplexLT` on `Tri235`. -/
theorem tri235_all_persistence_predicates_nonvacuous :
    let F := simplexWiseVietorisRipsFiltration Tri235 ψTri235
    ∃ (i j : Fin (vrSimplexCount Tri235)) (γ : homology (F.complex i.succ) 1),
      i ≠ j ∧
      simplexLT ψTri235 (F.simplex i) (F.simplex j) ∧
      IsCombinatorialApparentPair F i j ∧
      IsLatestProperFace F i j ∧
      IsEarliestProperCoface F i j ∧
      IsApparentPair F 1 i j ∧
      IsPersistencePair F 1 i j ∧
      SimplexGivesBirth F 1 i ∧
      SimplexKills F 1 j ∧
      IsBornAt F 1 i.succ γ ∧
      DiesAt F 1 i.succ j.succ γ ∧
      MergesWithOlder F 1 i.succ j.succ γ ∧
      HasTrivialPersistence ψTri235 i j := by
  intro F
  obtain ⟨τ, hlune, _, hap⟩ := tri235_lune_apparent_pair_nonvacuous
  let x := earliestPoint ψTri235 (lune ψTri235 τ.1) hlune
  let i := vrIndexOf ψTri235 τ.1 τ.nonempty
  let j := vrIndexOf ψTri235 (insert x τ.1) (Finset.insert_nonempty x τ.1)
  have hcard_i : (F.simplex i).card = 2 := by
    change ((simplexWiseVietorisRipsFiltration Tri235 ψTri235).simplex
      (vrIndexOf ψTri235 τ.1 τ.nonempty)).card = 2
    rw [simplex_vrIndexOf]
    exact τ.2
  have hcomb : IsCombinatorialApparentPair F i j :=
    (isApparentPair_iff_latestFace_earliestCoface F hcard_i).mp hap
  have ⟨⟨γ, hborn, hdies⟩, _, _⟩ := hap
  have hbirth : SimplexGivesBirth F 1 i := ⟨γ, hborn⟩
  have hkills : SimplexKills F 1 j := ⟨i.succ, γ, hdies⟩
  have hij_lt : i < j := F.lt_of_ssubset hcomb.1.1
  have hlt_s : simplexLT ψTri235 (F.simplex i) (F.simplex j) :=
    (vrSortedSimplex_lt_iff ψTri235 i j).mp hij_lt
  have hx_lune : x ∈ lune ψTri235 τ.1 := earliestPoint_mem ψTri235 (lune ψTri235 τ.1) hlune
  have hdiam_eq : simplexDiam (insert x τ.1) = simplexDiam τ.1 :=
    simplexDiam_insert_eq_of_mem_lune ψTri235 (by rw [τ.2]) hx_lune
  have htriv : HasTrivialPersistence ψTri235 i j := by
    rw [hasTrivialPersistence_iff]
    dsimp only [i, j]
    rw [simplex_vrIndexOf, simplex_vrIndexOf, hdiam_eq, sub_self]
  exact ⟨i, j, γ, ne_of_lt hij_lt, hlt_s, hcomb, hcomb.1, hcomb.2, hap,
    ⟨γ, hborn, hdies⟩, hbirth, hkills, hborn, hdies, hdies.2.1, htriv⟩

/-! ## Witness 3: Unit `L¹` Square `Square4` (Nontrivial `H_1`, Strict Distillation) -/

/-- Planar `L¹` coordinates of the 4-point unit square `Square4`. -/
def square4Coords : Fin 4 → ℝ × ℝ
  | 0 => (0, 0)
  | 1 => (1, 0)
  | 2 => (1, 1)
  | 3 => (0, 1)

instance : InjectiveCoords square4Coords where
  injective u v huv := by
    fin_cases u
    · fin_cases v
      · rfl
      · norm_num [square4Coords] at huv
      · norm_num [square4Coords] at huv
      · norm_num [square4Coords] at huv
    · fin_cases v
      · norm_num [square4Coords] at huv
      · rfl
      · norm_num [square4Coords] at huv
      · norm_num [square4Coords] at huv
    · fin_cases v
      · norm_num [square4Coords] at huv
      · norm_num [square4Coords] at huv
      · rfl
      · norm_num [square4Coords] at huv
    · fin_cases v
      · norm_num [square4Coords] at huv
      · norm_num [square4Coords] at huv
      · norm_num [square4Coords] at huv
      · rfl

/-- 4-point unit `L¹` square metric space witnessing nontrivial `H_1` and strict distillation. -/
abbrev Square4 := PlanarL1Cloud square4Coords

/-- Canonical vertex labeling `ψ` on `Square4`. -/
abbrev ψSq4 : Square4 ≃ Fin (Fintype.card Square4) := planarLabelEquiv square4Coords

/-- Concrete unconditional producers for `IsSemiMetric`, `IsFiltration`, `IsLuneFunction`,
`IsAcyclicMatching`, `IsEntranceScale`, and `RespectsFiltration` on `Square4`. -/
theorem sq4_morse_and_filtration_producers :
    IsSemiMetric (dist : Square4 → Square4 → ℝ) ∧
    IsFiltration (vietorisRipsFiltration Square4) ∧
    IsLuneFunction ψSq4 1 (luneFunction ψSq4 1) ∧
    IsAcyclicMatching
      (reducedMatching ψSq4 1 (luneFunction ψSq4 1) (luneFunction_isLuneFunction ψSq4 1)) ∧
    IsEntranceScale (vietorisRipsFiltration Square4)
      ({(⟨0⟩ : Square4), ⟨1⟩} : Finset Square4)
      (simplexDiam ({(⟨0⟩ : Square4), ⟨1⟩} : Finset Square4)) ∧
    RespectsFiltration (reducedVietorisRipsFiltration 1 (luneFunction ψSq4 1))
      (reducedMatching ψSq4 1 (luneFunction ψSq4 1) (luneFunction_isLuneFunction ψSq4 1)) :=
  ⟨⟨dist_self, fun _ _ => dist_nonneg, dist_comm⟩,
    fun _ _ hr => vietorisRipsComplex_mono hr,
    luneFunction_isLuneFunction ψSq4 1,
    reducedMatching_isAcyclic ψSq4 1 (luneFunction ψSq4 1) (luneFunction_isLuneFunction ψSq4 1),
    isEntranceScale_vietorisRips ⟨⟨0⟩, by decide⟩,
    reducedMatching_respectsFiltration ψSq4 Nat.one_pos
      (luneFunction ψSq4 1) (luneFunction_isLuneFunction ψSq4 1)⟩

theorem sq4_dist_01 : dist (⟨0⟩ : Square4) ⟨1⟩ = 1 := by
  change |(0 : ℝ) - 1| + |(0 : ℝ) - 0| = 1
  norm_num

theorem sq4_dist_12 : dist (⟨1⟩ : Square4) ⟨2⟩ = 1 := by
  change |(1 : ℝ) - 1| + |(0 : ℝ) - 1| = 1
  norm_num

theorem sq4_dist_23 : dist (⟨2⟩ : Square4) ⟨3⟩ = 1 := by
  change |(1 : ℝ) - 0| + |(1 : ℝ) - 1| = 1
  norm_num

theorem sq4_dist_03 : dist (⟨0⟩ : Square4) ⟨3⟩ = 1 := by
  change |(0 : ℝ) - 0| + |(0 : ℝ) - 1| = 1
  norm_num

theorem sq4_dist_02 : dist (⟨0⟩ : Square4) ⟨2⟩ = 2 := by
  change |(0 : ℝ) - 1| + |(0 : ℝ) - 1| = 2
  norm_num

theorem sq4_dist_13 : dist (⟨1⟩ : Square4) ⟨3⟩ = 2 := by
  change |(1 : ℝ) - 0| + |(0 : ℝ) - 1| = 2
  norm_num

/-- Every `3`-element subset of `Square4` contains either `{0, 2}` or `{1, 3}` and therefore has
diameter `≥ 2`, so `𝒱_1(Square4)` contains NO `2`-simplices. -/
theorem sq4_no_two_simplex_at_scale_one (τ : Simplex Square4 2) :
    τ.1 ∉ vietorisRipsComplex Square4 1 := by
  intro hmem
  have hsub : τ.1 ∈ (Finset.univ : Finset Square4).powersetCard 3 :=
    Finset.mem_powersetCard.mpr ⟨Finset.subset_univ τ.1, τ.2⟩
  have hdiag :
      ∀ s ∈ (Finset.univ : Finset Square4).powersetCard 3,
        ({(⟨0⟩ : Square4), ⟨2⟩} : Finset Square4) ⊆ s ∨
          ({(⟨1⟩ : Square4), ⟨3⟩} : Finset Square4) ⊆ s := by
    decide
  rcases hdiag τ.1 hsub with h02 | h13
  · have hle : (2 : ℝ) ≤ simplexDiam τ.1 := by
      rw [← sq4_dist_02]
      exact dist_le_simplexDiam_of_mem
        (h02 (Finset.mem_insert_self _ _))
        (h02 (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
    linarith [hmem.2]
  · have hle : (2 : ℝ) ≤ simplexDiam τ.1 := by
      rw [← sq4_dist_13]
      exact dist_le_simplexDiam_of_mem
        (h13 (Finset.mem_insert_self _ _))
        (h13 (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
    linarith [hmem.2]

/-- At scale `r = 1`, `H_1(𝒱_1(Square4))` is nontrivial (the 4-edge perimeter cycle is a non-zero
cycle and `B_1(𝒱_1(Square4)) = ⊥`). -/
theorem nontrivial_homology_vr_square4_at_one :
    Nontrivial (homology (vietorisRipsComplex Square4 1) 1) := by
  let e01 : Simplex Square4 1 := ⟨{⟨0⟩, ⟨1⟩}, by decide⟩
  let e12 : Simplex Square4 1 := ⟨{⟨1⟩, ⟨2⟩}, by decide⟩
  let e23 : Simplex Square4 1 := ⟨{⟨2⟩, ⟨3⟩}, by decide⟩
  let e03 : Simplex Square4 1 := ⟨{⟨0⟩, ⟨3⟩}, by decide⟩
  let cyc : Chain Square4 1 :=
    simplexChain e01 + simplexChain e12 + simplexChain e23 + simplexChain e03
  have he01_mem : e01.1 ∈ vietorisRipsComplex Square4 1 :=
    ⟨e01.nonempty, by rw [show e01.1 = {⟨0⟩, ⟨1⟩} from rfl, simplexDiam_pair, sq4_dist_01]⟩
  have he12_mem : e12.1 ∈ vietorisRipsComplex Square4 1 :=
    ⟨e12.nonempty, by rw [show e12.1 = {⟨1⟩, ⟨2⟩} from rfl, simplexDiam_pair, sq4_dist_12]⟩
  have he23_mem : e23.1 ∈ vietorisRipsComplex Square4 1 :=
    ⟨e23.nonempty, by rw [show e23.1 = {⟨2⟩, ⟨3⟩} from rfl, simplexDiam_pair, sq4_dist_23]⟩
  have he03_mem : e03.1 ∈ vietorisRipsComplex Square4 1 :=
    ⟨e03.nonempty, by rw [show e03.1 = {⟨0⟩, ⟨3⟩} from rfl, simplexDiam_pair, sq4_dist_03]⟩
  have hcyc_chain : cyc ∈ chainGroup (vietorisRipsComplex Square4 1) 1 :=
    Submodule.add_mem _
      (Submodule.add_mem _
        (Submodule.add_mem _
          (simplexChain_mem_chainGroup e01 he01_mem)
          (simplexChain_mem_chainGroup e12 he12_mem))
        (simplexChain_mem_chainGroup e23 he23_mem))
      (simplexChain_mem_chainGroup e03 he03_mem)
  have hcyc_ker : boundarySucc Square4 0 cyc = 0 := by
    ext v
    dsimp only [cyc]
    rw [map_add, map_add, map_add, Finsupp.add_apply, Finsupp.add_apply, Finsupp.add_apply,
      boundarySucc_simplexChain_apply, boundarySucc_simplexChain_apply,
      boundarySucc_simplexChain_apply, boundarySucc_simplexChain_apply]
    have hv_cases :
        v = ⟨{⟨0⟩}, by decide⟩ ∨ v = ⟨{⟨1⟩}, by decide⟩ ∨
          v = ⟨{⟨2⟩}, by decide⟩ ∨ v = ⟨{⟨3⟩}, by decide⟩ := by
      obtain ⟨u, hu⟩ := Finset.card_eq_one.mp v.2
      fin_cases u
      · exact Or.inl (Subtype.ext hu)
      · exact Or.inr (Or.inl (Subtype.ext hu))
      · exact Or.inr (Or.inr (Or.inl (Subtype.ext hu)))
      · exact Or.inr (Or.inr (Or.inr (Subtype.ext hu)))
    rcases hv_cases with rfl | rfl | rfl | rfl
    · have h1 : ({(⟨0⟩ : Square4)} : Finset Square4) ⊆ e01.1 := by decide
      have h2 : ¬ ({(⟨0⟩ : Square4)} : Finset Square4) ⊆ e12.1 := by decide
      have h3 : ¬ ({(⟨0⟩ : Square4)} : Finset Square4) ⊆ e23.1 := by decide
      have h4 : ({(⟨0⟩ : Square4)} : Finset Square4) ⊆ e03.1 := by decide
      change (if ({⟨0⟩} : Finset Square4) ⊆ e01.1 then (1 : ZMod 2) else 0) +
        (if ({⟨0⟩} : Finset Square4) ⊆ e12.1 then 1 else 0) +
        (if ({⟨0⟩} : Finset Square4) ⊆ e23.1 then 1 else 0) +
        (if ({⟨0⟩} : Finset Square4) ⊆ e03.1 then 1 else 0) = 0
      simp only [h1, h2, h3, h4, ↓reduceIte, add_zero]
      exact zmod2_add_self 1
    · have h1 : ({(⟨1⟩ : Square4)} : Finset Square4) ⊆ e01.1 := by decide
      have h2 : ({(⟨1⟩ : Square4)} : Finset Square4) ⊆ e12.1 := by decide
      have h3 : ¬ ({(⟨1⟩ : Square4)} : Finset Square4) ⊆ e23.1 := by decide
      have h4 : ¬ ({(⟨1⟩ : Square4)} : Finset Square4) ⊆ e03.1 := by decide
      change (if ({⟨1⟩} : Finset Square4) ⊆ e01.1 then (1 : ZMod 2) else 0) +
        (if ({⟨1⟩} : Finset Square4) ⊆ e12.1 then 1 else 0) +
        (if ({⟨1⟩} : Finset Square4) ⊆ e23.1 then 1 else 0) +
        (if ({⟨1⟩} : Finset Square4) ⊆ e03.1 then 1 else 0) = 0
      simp only [h1, h2, h3, h4, ↓reduceIte, add_zero]
      exact zmod2_add_self 1
    · have h1 : ¬ ({(⟨2⟩ : Square4)} : Finset Square4) ⊆ e01.1 := by decide
      have h2 : ({(⟨2⟩ : Square4)} : Finset Square4) ⊆ e12.1 := by decide
      have h3 : ({(⟨2⟩ : Square4)} : Finset Square4) ⊆ e23.1 := by decide
      have h4 : ¬ ({(⟨2⟩ : Square4)} : Finset Square4) ⊆ e03.1 := by decide
      change (if ({⟨2⟩} : Finset Square4) ⊆ e01.1 then (1 : ZMod 2) else 0) +
        (if ({⟨2⟩} : Finset Square4) ⊆ e12.1 then 1 else 0) +
        (if ({⟨2⟩} : Finset Square4) ⊆ e23.1 then 1 else 0) +
        (if ({⟨2⟩} : Finset Square4) ⊆ e03.1 then 1 else 0) = 0
      simp only [h1, h2, h3, h4, ↓reduceIte, zero_add, add_zero]
      exact zmod2_add_self 1
    · have h1 : ¬ ({(⟨3⟩ : Square4)} : Finset Square4) ⊆ e01.1 := by decide
      have h2 : ¬ ({(⟨3⟩ : Square4)} : Finset Square4) ⊆ e12.1 := by decide
      have h3 : ({(⟨3⟩ : Square4)} : Finset Square4) ⊆ e23.1 := by decide
      have h4 : ({(⟨3⟩ : Square4)} : Finset Square4) ⊆ e03.1 := by decide
      change (if ({⟨3⟩} : Finset Square4) ⊆ e01.1 then (1 : ZMod 2) else 0) +
        (if ({⟨3⟩} : Finset Square4) ⊆ e12.1 then 1 else 0) +
        (if ({⟨3⟩} : Finset Square4) ⊆ e23.1 then 1 else 0) +
        (if ({⟨3⟩} : Finset Square4) ⊆ e03.1 then 1 else 0) = 0
      simp only [h1, h2, h3, h4, ↓reduceIte, zero_add]
      exact zmod2_add_self 1
  have hcyc_ne : cyc ≠ 0 := by
    intro h0
    have heval : cyc e01 = 0 := by
      rw [h0]
      rfl
    dsimp only [cyc] at heval
    have hne12 : e12 ≠ e01 := by decide
    have hne23 : e23 ≠ e01 := by decide
    have hne03 : e03 ≠ e01 := by decide
    simp [simplexChain_def, hne12, hne23, hne03] at heval
  refine ⟨⟨homologyMk cyc ⟨hcyc_chain, hcyc_ker⟩, 0, fun heq => ?_⟩⟩
  obtain ⟨d, hd, hd_eq⟩ := (homologyMk_eq_zero_iff cyc ⟨hcyc_chain, hcyc_ker⟩).mp heq
  have hd0 : d = 0 := by
    ext τ
    by_contra hne
    exact sq4_no_two_simplex_at_scale_one τ (hd τ (Finsupp.mem_support_iff.mpr hne))
  rw [hd0, map_zero] at hd_eq
  exact hcyc_ne hd_eq.symm

theorem sq4_lune_02 : lune ψSq4 ({(⟨0⟩ : Square4), ⟨2⟩} : Finset Square4) = {⟨1⟩, ⟨3⟩} := by
  have hd02 : simplexDiam ({(⟨0⟩ : Square4), ⟨2⟩} : Finset Square4) = 2 := by
    rw [simplexDiam_pair, sq4_dist_02]
  ext z
  rw [mem_lune_iff]
  have hz_cases : z = ⟨0⟩ ∨ z = ⟨1⟩ ∨ z = ⟨2⟩ ∨ z = ⟨3⟩ := by
    obtain ⟨i⟩ := z
    fin_cases i
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr rfl))
  rcases hz_cases with rfl | rfl | rfl | rfl
  · simp only [show (⟨0⟩ : Square4) ∉ ({⟨1⟩, ⟨3⟩} : Finset Square4) by decide, iff_false]
    intro hall
    have hself := hall ⟨0⟩ (by decide)
    have her0 :
        insert (⟨0⟩ : Square4) (({⟨0⟩, ⟨2⟩} : Finset Square4).erase ⟨0⟩) = {⟨0⟩, ⟨2⟩} := by
      decide
    rw [her0] at hself
    exact simplexLT_irrefl ψSq4 ⟨⟨0⟩, by decide⟩ hself
  · simp only [show (⟨1⟩ : Square4) ∈ ({⟨1⟩, ⟨3⟩} : Finset Square4) by decide, iff_true]
    intro y hy
    rcases Finset.mem_insert.mp hy with rfl | hy2
    · left
      have her :
          insert (⟨1⟩ : Square4) (({⟨0⟩, ⟨2⟩} : Finset Square4).erase ⟨0⟩) = {⟨1⟩, ⟨2⟩} := by
        decide
      rw [her, simplexDiam_pair, sq4_dist_12, hd02]
      norm_num
    · have hy_eq : y = ⟨2⟩ := Finset.mem_singleton.mp hy2
      subst hy_eq
      left
      have her :
          insert (⟨1⟩ : Square4) (({⟨0⟩, ⟨2⟩} : Finset Square4).erase ⟨2⟩) = {⟨1⟩, ⟨0⟩} := by
        decide
      rw [her, simplexDiam_pair, dist_comm, sq4_dist_01, hd02]
      norm_num
  · simp only [show (⟨2⟩ : Square4) ∉ ({⟨1⟩, ⟨3⟩} : Finset Square4) by decide, iff_false]
    intro hall
    have hself := hall ⟨2⟩ (by decide)
    have her2 :
        insert (⟨2⟩ : Square4) (({⟨0⟩, ⟨2⟩} : Finset Square4).erase ⟨2⟩) = {⟨0⟩, ⟨2⟩} := by
      decide
    rw [her2] at hself
    exact simplexLT_irrefl ψSq4 ⟨⟨0⟩, by decide⟩ hself
  · simp only [show (⟨3⟩ : Square4) ∈ ({⟨1⟩, ⟨3⟩} : Finset Square4) by decide, iff_true]
    intro y hy
    rcases Finset.mem_insert.mp hy with rfl | hy2
    · left
      have her :
          insert (⟨3⟩ : Square4) (({⟨0⟩, ⟨2⟩} : Finset Square4).erase ⟨0⟩) = {⟨3⟩, ⟨2⟩} := by
        decide
      rw [her, simplexDiam_pair, dist_comm, sq4_dist_23, hd02]
      norm_num
    · have hy_eq : y = ⟨2⟩ := Finset.mem_singleton.mp hy2
      subst hy_eq
      left
      have her :
          insert (⟨3⟩ : Square4) (({⟨0⟩, ⟨2⟩} : Finset Square4).erase ⟨2⟩) = {⟨3⟩, ⟨0⟩} := by
        decide
      rw [her, simplexDiam_pair, dist_comm, sq4_dist_03, hd02]
      norm_num

/-- Non-vacuous witness of **Lemma 3.2** (`lune_apparent_pair`) on the symmetric metric space
`Square4`, where global `HasDistinctEdgeDiameters Square4` fails (`d(0, 1) = d(1, 2) = 1`) yet the
sharp local condition `NoEqualDiamCofaceTie τ.1` holds for the diagonal `τ = {⟨0⟩, ⟨2⟩}`. -/
theorem sq4_lune_apparent_pair_nonvacuous :
    ¬ HasDistinctEdgeDiameters Square4 ∧
    ∃ (τ : Simplex Square4 1) (hlune : (lune ψSq4 τ.1).Nonempty),
      NoEqualDiamCofaceTie τ.1 ∧
      IsApparentPair
        (simplexWiseVietorisRipsFiltration Square4 ψSq4) 1
        (vrIndexOf ψSq4 τ.1 τ.nonempty)
        (vrIndexOf ψSq4
          (insert (earliestPoint ψSq4 (lune ψSq4 τ.1) hlune) τ.1)
          (Finset.insert_nonempty _ τ.1)) := by
  have hnot_dist : ¬ HasDistinctEdgeDiameters Square4 := by
    intro hdist
    have h01 : ({(⟨0⟩ : Square4), ⟨1⟩} : Finset Square4).card = 2 := by decide
    have h12 : ({(⟨1⟩ : Square4), ⟨2⟩} : Finset Square4).card = 2 := by decide
    have hdiam : simplexDiam ({(⟨0⟩ : Square4), ⟨1⟩} : Finset Square4) =
        simplexDiam ({(⟨1⟩ : Square4), ⟨2⟩} : Finset Square4) := by
      rw [simplexDiam_pair, simplexDiam_pair, sq4_dist_01, sq4_dist_12]
    have heq : ({(⟨0⟩ : Square4), ⟨1⟩} : Finset Square4) = {⟨1⟩, ⟨2⟩} := hdist h01 h12 hdiam
    have hmem : (⟨0⟩ : Square4) ∈ ({(⟨1⟩ : Square4), ⟨2⟩} : Finset Square4) :=
      heq ▸ Finset.mem_insert_self _ _
    exact (by decide : (⟨0⟩ : Square4) ∉ ({(⟨1⟩ : Square4), ⟨2⟩} : Finset Square4)) hmem
  let τ : Simplex Square4 1 := ⟨{⟨0⟩, ⟨2⟩}, by decide⟩
  have hτ_eq : τ.1 = ({(⟨0⟩ : Square4), ⟨2⟩} : Finset Square4) := rfl
  have hlune : (lune ψSq4 τ.1).Nonempty := ⟨⟨1⟩, by
    rw [hτ_eq, sq4_lune_02]
    decide⟩
  have htie : NoEqualDiamCofaceTie τ.1 := by
    intro z hz _ w hw
    have hd02 : simplexDiam τ.1 = 2 := by
      rw [hτ_eq, simplexDiam_pair, sq4_dist_02]
    rw [hd02]
    have hz_cases : z = ⟨1⟩ ∨ z = ⟨3⟩ := by
      obtain ⟨i⟩ := z
      fin_cases i
      · exact False.elim (hz (by decide))
      · exact Or.inl rfl
      · exact False.elim (hz (by decide))
      · exact Or.inr rfl
    have hw_cases : w = ⟨0⟩ ∨ w = ⟨2⟩ := by
      rcases Finset.mem_insert.mp hw with rfl | hw2
      · exact Or.inl rfl
      · exact Or.inr (Finset.mem_singleton.mp hw2)
    rcases hz_cases with rfl | rfl <;> rcases hw_cases with rfl | rfl
    · rw [dist_comm, sq4_dist_01]; norm_num
    · rw [sq4_dist_12]; norm_num
    · rw [dist_comm, sq4_dist_03]; norm_num
    · rw [dist_comm, sq4_dist_23]; norm_num
  exact ⟨hnot_dist, τ, hlune, htie, lune_apparent_pair ψSq4 le_rfl τ htie hlune⟩

/-- General criterion: if `lune ψ s = {x₁, x₂}` consists of two distinct vertices violating the
lune-graph edge condition, then `luneGraph ψ s` has strictly more than `1` connected component. -/
theorem one_lt_luneComponentCount_of_pair {X : Type*} [Fintype X] [DecidableEq X]
    [PseudoMetricSpace X] (ψ : X ≃ Fin (Fintype.card X)) {s : Finset X} {x₁ x₂ : X}
    (hlune : lune ψ s = {x₁, x₂}) (hne : x₁ ≠ x₂)
    (hnadj : ¬ ∀ y₁ ∈ s, ∀ y₂ ∈ s, y₁ ≠ y₂ →
      simplexLT ψ (insert x₁ (insert x₂ ((s.erase y₁).erase y₂))) s) :
    1 < luneComponentCount ψ s := by
  rw [luneComponentCount_def]
  have hx₁ : x₁ ∈ lune ψ s := hlune ▸ Finset.mem_insert_self x₁ {x₂}
  have hx₂ : x₂ ∈ lune ψ s := hlune ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self x₂)
  let v₁ : ↥(lune ψ s) := ⟨x₁, hx₁⟩
  let v₂ : ↥(lune ψ s) := ⟨x₂, hx₂⟩
  refine Fintype.one_lt_card_iff.mpr
    ⟨(luneGraph ψ s).connectedComponentMk v₁,
     (luneGraph ψ s).connectedComponentMk v₂, fun heq => ?_⟩
  obtain ⟨w⟩ := SimpleGraph.ConnectedComponent.exact heq
  have hno :
      ∀ (a b : ↥(lune ψ s)) (_ : (luneGraph ψ s).Walk a b),
        a = v₁ → b = v₂ → False := by
    intro a b wk ha hb
    cases wk with
    | nil =>
      exact hne (congrArg Subtype.val (ha.symm.trans hb))
    | @cons _ u _ hadj _ =>
      subst ha hb
      have hu_mem : u.1 ∈ ({x₁, x₂} : Finset X) := hlune ▸ u.2
      rcases Finset.mem_insert.mp hu_mem with hu1 | hu2
      · exact hadj.1 (Subtype.ext hu1.symm)
      · have hu_eq : u = v₂ := Subtype.ext (Finset.mem_singleton.mp hu2)
        subst hu_eq
        exact hnadj hadj.2
  exact hno v₁ v₂ w rfl rfl

theorem sq4_multiComponentEdgeCount_pos : 0 < multiComponentEdgeCount ψSq4 := by
  let e02 : Simplex Square4 1 := ⟨{⟨0⟩, ⟨2⟩}, by decide⟩
  have he02_mem : e02 ∈ multiComponentEdges ψSq4 := by
    rw [multiComponentEdges_def, Finset.mem_filter]
    refine ⟨Finset.mem_univ e02,
      one_lt_luneComponentCount_of_pair ψSq4 sq4_lune_02 (by decide) fun hadj => ?_⟩
    have hlt := hadj ⟨0⟩ (by decide) ⟨2⟩ (by decide) (by decide)
    have her :
        insert (⟨1⟩ : Square4)
            (insert ⟨3⟩ ((({⟨0⟩, ⟨2⟩} : Finset Square4).erase ⟨0⟩).erase ⟨2⟩)) =
          {⟨1⟩, ⟨3⟩} := by decide
    rw [her] at hlt
    have hd13 : simplexDiam ({(⟨1⟩ : Square4), ⟨3⟩} : Finset Square4) = 2 := by
      rw [simplexDiam_pair, sq4_dist_13]
    have hd02 : simplexDiam ({(⟨0⟩ : Square4), ⟨2⟩} : Finset Square4) = 2 := by
      rw [simplexDiam_pair, sq4_dist_02]
    rcases hlt with hdlt | ⟨_, hdim | ⟨_, hlex⟩⟩
    · rw [hd13, hd02] at hdlt
      exact lt_irrefl _ hdlt
    · have hdim13 : simplexDim ({(⟨1⟩ : Square4), ⟨3⟩} : Finset Square4) = 1 := by
        rw [simplexDim_def]
        decide
      have hdim02 : simplexDim ({(⟨0⟩ : Square4), ⟨2⟩} : Finset Square4) = 1 := by
        rw [simplexDim_def]
        decide
      rw [hdim13, hdim02] at hdim
      exact lt_irrefl _ hdim
    · have hlex1 :
          List.Lex (· < ·) (sortSimplex ψSq4 {⟨0⟩, ⟨2⟩}) (sortSimplex ψSq4 {⟨0⟩, ⟨3⟩}) := by
        have hp1 : ({(⟨0⟩ : Square4), ⟨2⟩} : Finset Square4) = insert ⟨2⟩ {⟨0⟩} := by decide
        have hp2 : ({(⟨0⟩ : Square4), ⟨3⟩} : Finset Square4) = insert ⟨3⟩ {⟨0⟩} := by decide
        rw [hp1, hp2, sortSimplex_insert_lex_iff ψSq4 (by decide) (by decide)]
        decide
      have hlex2 :
          List.Lex (· < ·) (sortSimplex ψSq4 {⟨0⟩, ⟨3⟩}) (sortSimplex ψSq4 {⟨1⟩, ⟨3⟩}) :=
        (sortSimplex_insert_lex_iff ψSq4 (by decide) (by decide)).mpr (by decide)
      exact lt_asymm (lt_trans (α := List (Fin (Fintype.card Square4))) hlex1 hlex2) hlex
  exact Finset.card_pos.mpr ⟨e02, he02_mem⟩

theorem nontrivial_of_injective {A B : Type*} {f : A → B} (hf : Function.Injective f)
    (h : Nontrivial A) : Nontrivial B := by
  obtain ⟨x, y, hxy⟩ := h
  exact ⟨⟨f x, f y, fun heq => hxy (hf heq)⟩⟩

/-- **End-to-End Simultaneous Non-Vacuity Theorem**:
On the 4-point metric space `Square4`:
- `H_1(𝒱_1(Square4))`, `H_1(ℛ_1^1(Square4))`, `H_1(𝒟_1^1(Square4))`, and
  `H_1(algorithmDistilledFiltration ψSq4 1)` are ALL non-trivial (`Nontrivial`),
- Theorem 2.42, Theorem 2.64, Lemma 3.8, Theorem 3.9, and Algorithm 1 all instantiate
  simultaneously,
- `b(Square4) = multiComponentEdgeCount ψSq4 > 0`, and `{0,1,2,3} ∈ 𝒱_2(Square4) \ 𝒟_2^1(Square4)`
  witnesses strict simplex count reduction at scale `r = 2`. -/
theorem main_theorems_end_to_end_nonvacuous :
    Nontrivial (homology (vietorisRipsComplex Square4 1) 1) ∧
    Nontrivial (homology (reducedVietorisRipsComplex 1 (luneFunction ψSq4 1) 1) 1) ∧
    Nontrivial (homology (canonicalDistilledVRComplex Square4 ψSq4 1 1) 1) ∧
    Nontrivial (homology (algorithmDistilledFiltration ψSq4 1) 1) ∧
    0 < multiComponentEdgeCount ψSq4 ∧
    (allSimplices (canonicalDistilledVRComplex Square4 ψSq4 1 2)).card <
      (allSimplices (vietorisRipsComplex Square4 2)).card := by
  have hnt_vr := nontrivial_homology_vr_square4_at_one
  obtain ⟨θ, _⟩ :=
    reducedVietorisRips_persistentHomology_iso ψSq4 le_rfl (luneFunction_isLuneFunction ψSq4 1)
  obtain ⟨ψIso, _⟩ :=
    distilled_reduced_persistentHomology_iso ψSq4 Nat.one_pos
      (luneFunction ψSq4 1) (luneFunction_isLuneFunction ψSq4 1)
  obtain ⟨_, Φalg, _⟩ := algorithm_computes_persistentHomology_deg1 ψSq4
  have hnt_rvr : Nontrivial (homology (reducedVietorisRipsComplex 1 (luneFunction ψSq4 1) 1) 1) :=
    nontrivial_of_injective (θ 1).symm.injective hnt_vr
  have hnt_dvr : Nontrivial (homology (canonicalDistilledVRComplex Square4 ψSq4 1 1) 1) :=
    nontrivial_of_injective (ψIso 1).injective hnt_rvr
  have hnt_alg : Nontrivial (homology (algorithmDistilledFiltration ψSq4 1) 1) :=
    nontrivial_of_injective (Φalg 1).injective hnt_vr
  refine ⟨hnt_vr, hnt_rvr, hnt_dvr, hnt_alg, sq4_multiComponentEdgeCount_pos, ?_⟩
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_subset_ne]
  refine ⟨?_, ?_⟩
  · intro η hη
    rw [mem_allSimplices_iff] at hη ⊢
    exact reducedVietorisRipsComplex_le_vietorisRips 1 (luneFunction ψSq4 1) 2
      (distilledVietorisRipsComplex_le_reducedVR ψSq4 1 (luneFunction ψSq4 1)
        (luneFunction_isLuneFunction ψSq4 1) 2 hη)
  · intro heq
    let full : Finset Square4 := Finset.univ
    have hfull_vr : full ∈ allSimplices (vietorisRipsComplex Square4 2) := by
      rw [mem_allSimplices_iff]
      refine ⟨⟨⟨0⟩, Finset.mem_univ _⟩, ?_⟩
      rw [simplexDiam_le_iff (by norm_num)]
      intro a _ b _
      obtain ⟨ia⟩ := a
      obtain ⟨ib⟩ := b
      fin_cases ia
      · fin_cases ib
        · simp
        · change |(0 : ℝ) - 1| + |(0 : ℝ) - 0| ≤ 2
          norm_num
        · change |(0 : ℝ) - 1| + |(0 : ℝ) - 1| ≤ 2
          norm_num
        · change |(0 : ℝ) - 0| + |(0 : ℝ) - 1| ≤ 2
          norm_num
      · fin_cases ib
        · change |(1 : ℝ) - 0| + |(0 : ℝ) - 0| ≤ 2
          norm_num
        · simp
        · change |(1 : ℝ) - 1| + |(0 : ℝ) - 1| ≤ 2
          norm_num
        · change |(1 : ℝ) - 0| + |(0 : ℝ) - 1| ≤ 2
          norm_num
      · fin_cases ib
        · change |(1 : ℝ) - 0| + |(1 : ℝ) - 0| ≤ 2
          norm_num
        · change |(1 : ℝ) - 1| + |(1 : ℝ) - 0| ≤ 2
          norm_num
        · simp
        · change |(1 : ℝ) - 0| + |(1 : ℝ) - 1| ≤ 2
          norm_num
      · fin_cases ib
        · change |(0 : ℝ) - 0| + |(1 : ℝ) - 0| ≤ 2
          norm_num
        · change |(0 : ℝ) - 1| + |(1 : ℝ) - 0| ≤ 2
          norm_num
        · change |(0 : ℝ) - 1| + |(1 : ℝ) - 1| ≤ 2
          norm_num
        · simp
    have hfull_dvr : full ∈ allSimplices (canonicalDistilledVRComplex Square4 ψSq4 1 2) :=
      heq ▸ hfull_vr
    obtain ⟨_, _, ν, _, hsub_ν⟩ := mem_allSimplices_iff.mp hfull_dvr
    have hcard4 : full.card = 4 := card_planarL1Cloud square4Coords
    have hle3 : full.card ≤ ν.1.card := Finset.card_le_card hsub_ν
    rw [hcard4, ν.2] at hle3
    omega

/-! ## Witness 4: 5-Point Far-Tailed Square `TailedSquare5` (`CRNG(X) ⊂ RNG(X)`) -/

/-- Planar `L¹` coordinates of the 5-point far-tailed square `TailedSquare5`. -/
def tailedSquare5Coords : Fin 5 → ℝ × ℝ
  | 0 => (0, 0)
  | 1 => (1, 0)
  | 2 => (1, 1)
  | 3 => (0, 1)
  | 4 => (0, -10)

instance : InjectiveCoords tailedSquare5Coords where
  injective u v huv := by
    fin_cases u
    · fin_cases v
      · rfl
      · norm_num [tailedSquare5Coords] at huv
      · norm_num [tailedSquare5Coords] at huv
      · norm_num [tailedSquare5Coords] at huv
      · norm_num [tailedSquare5Coords] at huv
    · fin_cases v
      · norm_num [tailedSquare5Coords] at huv
      · rfl
      · norm_num [tailedSquare5Coords] at huv
      · norm_num [tailedSquare5Coords] at huv
      · norm_num [tailedSquare5Coords] at huv
    · fin_cases v
      · norm_num [tailedSquare5Coords] at huv
      · norm_num [tailedSquare5Coords] at huv
      · rfl
      · norm_num [tailedSquare5Coords] at huv
      · norm_num [tailedSquare5Coords] at huv
    · fin_cases v
      · norm_num [tailedSquare5Coords] at huv
      · norm_num [tailedSquare5Coords] at huv
      · norm_num [tailedSquare5Coords] at huv
      · rfl
      · norm_num [tailedSquare5Coords] at huv
    · fin_cases v
      · norm_num [tailedSquare5Coords] at huv
      · norm_num [tailedSquare5Coords] at huv
      · norm_num [tailedSquare5Coords] at huv
      · norm_num [tailedSquare5Coords] at huv
      · rfl

/-- 5-point far-tailed square metric space witnessing `CRNG ⊂ RNG`. -/
abbrev TailedSquare5 := PlanarL1Cloud tailedSquare5Coords

/-- Canonical vertex labeling `ψ` on `TailedSquare5`. -/
abbrev ψTail5 : TailedSquare5 ≃ Fin (Fintype.card TailedSquare5) :=
  planarLabelEquiv tailedSquare5Coords

theorem tail5_dist_le_two_of_ne_four {a b : TailedSquare5} (ha : a ≠ ⟨4⟩) (hb : b ≠ ⟨4⟩) :
    dist a b ≤ 2 := by
  obtain ⟨ia⟩ := a
  obtain ⟨ib⟩ := b
  fin_cases ia
  · fin_cases ib
    · simp
    · change |(0 : ℝ) - 1| + |(0 : ℝ) - 0| ≤ 2
      norm_num
    · change |(0 : ℝ) - 1| + |(0 : ℝ) - 1| ≤ 2
      norm_num
    · change |(0 : ℝ) - 0| + |(0 : ℝ) - 1| ≤ 2
      norm_num
    · exact False.elim (hb rfl)
  · fin_cases ib
    · change |(1 : ℝ) - 0| + |(0 : ℝ) - 0| ≤ 2
      norm_num
    · simp
    · change |(1 : ℝ) - 1| + |(0 : ℝ) - 1| ≤ 2
      norm_num
    · change |(1 : ℝ) - 0| + |(0 : ℝ) - 1| ≤ 2
      norm_num
    · exact False.elim (hb rfl)
  · fin_cases ib
    · change |(1 : ℝ) - 0| + |(1 : ℝ) - 0| ≤ 2
      norm_num
    · change |(1 : ℝ) - 1| + |(1 : ℝ) - 0| ≤ 2
      norm_num
    · simp
    · change |(1 : ℝ) - 0| + |(1 : ℝ) - 1| ≤ 2
      norm_num
    · exact False.elim (hb rfl)
  · fin_cases ib
    · change |(0 : ℝ) - 0| + |(1 : ℝ) - 0| ≤ 2
      norm_num
    · change |(0 : ℝ) - 1| + |(1 : ℝ) - 0| ≤ 2
      norm_num
    · change |(0 : ℝ) - 1| + |(1 : ℝ) - 1| ≤ 2
      norm_num
    · simp
    · exact False.elim (hb rfl)
  · exact False.elim (ha rfl)

theorem tail5_ten_le_dist_four {u : TailedSquare5} (hu : u ≠ ⟨4⟩) :
    (10 : ℝ) ≤ dist ⟨4⟩ u := by
  obtain ⟨iu⟩ := u
  fin_cases iu
  · change (10 : ℝ) ≤ |(0 : ℝ) - 0| + |(-10 : ℝ) - 0|
    norm_num
  · change (10 : ℝ) ≤ |(0 : ℝ) - 1| + |(-10 : ℝ) - 0|
    norm_num
  · change (10 : ℝ) ≤ |(0 : ℝ) - 1| + |(-10 : ℝ) - 1|
    norm_num
  · change (10 : ℝ) ≤ |(0 : ℝ) - 0| + |(-10 : ℝ) - 1|
    norm_num
  · exact False.elim (hu rfl)

theorem tail5_dist_04 : dist (⟨0⟩ : TailedSquare5) ⟨4⟩ = 10 := by
  change |(0 : ℝ) - 0| + |(0 : ℝ) - -10| = 10
  norm_num

theorem tail5_eleven_le_dist_four_of_ne_zero {u : TailedSquare5} (hu0 : u ≠ ⟨0⟩) (hu4 : u ≠ ⟨4⟩) :
    (11 : ℝ) ≤ dist u ⟨4⟩ := by
  obtain ⟨iu⟩ := u
  fin_cases iu
  · exact False.elim (hu0 rfl)
  · change (11 : ℝ) ≤ |(1 : ℝ) - 0| + |(0 : ℝ) - -10|
    norm_num
  · change (11 : ℝ) ≤ |(1 : ℝ) - 0| + |(1 : ℝ) - -10|
    norm_num
  · change (11 : ℝ) ≤ |(0 : ℝ) - 0| + |(1 : ℝ) - -10|
    norm_num
  · exact False.elim (hu4 rfl)

/-- If an edge `e` of `TailedSquare5` does not contain `⟨4⟩`, then `⟨4⟩ ∉ lune ψTail5 e.1`. -/
theorem tail5_four_notMem_lune_of_notMem {e : Simplex TailedSquare5 1}
    (he4 : (⟨4⟩ : TailedSquare5) ∉ e.1) :
    (⟨4⟩ : TailedSquare5) ∉ lune ψTail5 e.1 := by
  intro h4_lune
  have hdiam_le : simplexDiam e.1 ≤ 2 := by
    rw [simplexDiam_le_iff (by norm_num)]
    intro a ha b hb
    exact tail5_dist_le_two_of_ne_four (fun h => he4 (h ▸ ha)) (fun h => he4 (h ▸ hb))
  obtain ⟨y, hy⟩ := e.nonempty
  have hcard_er : (e.1.erase y).card = 1 := by
    rw [Finset.card_erase_of_mem hy, e.2]
  obtain ⟨u, hu_eq⟩ := Finset.card_eq_one.mp hcard_er
  have hu_er : u ∈ e.1.erase y := hu_eq ▸ Finset.mem_singleton_self u
  have hu_e : u ∈ e.1 := Finset.mem_of_mem_erase hu_er
  have hu_ne4 : u ≠ ⟨4⟩ := fun h => he4 (h ▸ hu_e)
  have hlt := (mem_lune_iff ψTail5).mp h4_lune y hy
  have hdiam_ins_le : simplexDiam (insert (⟨4⟩ : TailedSquare5) (e.1.erase y)) ≤ simplexDiam e.1 :=
    simplexDiam_le_of_simplexLT ψTail5 hlt
  have h10_le : (10 : ℝ) ≤ simplexDiam (insert (⟨4⟩ : TailedSquare5) (e.1.erase y)) :=
    le_trans (tail5_ten_le_dist_four hu_ne4)
      (dist_le_simplexDiam_of_mem (Finset.mem_insert_self _ _) (Finset.mem_insert_of_mem hu_er))
  linarith

/-- On `TailedSquare5`, the pendant edge `{⟨0⟩, ⟨4⟩}` has empty lune (`∈ RNG`). -/
theorem tail5_lune_e04_eq_empty :
    lune ψTail5 ({(⟨0⟩ : TailedSquare5), ⟨4⟩} : Finset TailedSquare5) = ∅ := by
  have hd04 : simplexDiam ({(⟨0⟩ : TailedSquare5), ⟨4⟩} : Finset TailedSquare5) = 10 := by
    rw [simplexDiam_pair, tail5_dist_04]
  refine Finset.eq_empty_iff_forall_notMem.mpr fun z hz => ?_
  rw [mem_lune_iff] at hz
  by_cases hz0 : z = ⟨0⟩
  · subst hz0
    have h := hz ⟨0⟩ (by decide)
    have her :
        insert (⟨0⟩ : TailedSquare5)
          (({⟨0⟩, ⟨4⟩} : Finset TailedSquare5).erase ⟨0⟩) = {⟨0⟩, ⟨4⟩} := by decide
    rw [her] at h
    exact simplexLT_irrefl ψTail5 ⟨⟨0⟩, by decide⟩ h
  · by_cases hz4 : z = ⟨4⟩
    · subst hz4
      have h := hz ⟨4⟩ (by decide)
      have her :
          insert (⟨4⟩ : TailedSquare5)
            (({⟨0⟩, ⟨4⟩} : Finset TailedSquare5).erase ⟨4⟩) = {⟨0⟩, ⟨4⟩} := by decide
      rw [her] at h
      exact simplexLT_irrefl ψTail5 ⟨⟨0⟩, by decide⟩ h
    · have h := hz ⟨0⟩ (by decide)
      have her :
          insert z (({⟨0⟩, ⟨4⟩} : Finset TailedSquare5).erase ⟨0⟩) = {z, ⟨4⟩} := by
        ext w
        simp only [Finset.mem_insert, Finset.mem_erase, Finset.mem_singleton]
        constructor
        · rintro (rfl | ⟨_, rfl | rfl⟩)
          · exact Or.inl rfl
          · exact False.elim (‹(⟨0⟩ : TailedSquare5) ≠ ⟨0⟩› rfl)
          · exact Or.inr rfl
        · rintro (rfl | rfl)
          · exact Or.inl rfl
          · exact Or.inr ⟨by decide, Or.inr rfl⟩
      have hle := simplexDiam_le_of_simplexLT ψTail5 h
      rw [her, simplexDiam_pair, hd04] at hle
      linarith [tail5_eleven_le_dist_four_of_ne_zero hz0 hz4]

/-- Any edge `e` of `TailedSquare5` containing `⟨4⟩` has `luneComponentCount ψTail5 e.1 ≤ 1`
(either `e = {⟨0⟩, ⟨4⟩}` with empty lune, or `e = {u, ⟨4⟩}` for `u ∈ {1,2,3}`, where `⟨0⟩` lies in
`lune(e)` and is adjacent in `luneGraph` to every other vertex of `lune(e)`). -/
theorem tail5_luneComponentCount_le_one_of_four_mem {e : Simplex TailedSquare5 1}
    (he4 : (⟨4⟩ : TailedSquare5) ∈ e.1) :
    luneComponentCount ψTail5 e.1 ≤ 1 := by
  have hcard_er : (e.1.erase ⟨4⟩).card = 1 := by
    rw [Finset.card_erase_of_mem he4, e.2]
  obtain ⟨u, hu_eq⟩ := Finset.card_eq_one.mp hcard_er
  have hu_er : u ∈ e.1.erase ⟨4⟩ := hu_eq ▸ Finset.mem_singleton_self u
  have hu_ne4 : u ≠ ⟨4⟩ := (Finset.mem_erase.mp hu_er).1
  have he_eq : e.1 = {u, ⟨4⟩} := by
    rw [← Finset.insert_erase he4, hu_eq, Finset.pair_comm]
  by_cases hu0 : u = ⟨0⟩
  · subst hu0
    rw [luneComponentCount_def]
    have hemp : lune ψTail5 e.1 = ∅ := he_eq ▸ tail5_lune_e04_eq_empty
    refine Fintype.card_le_one_iff.mpr fun C₁ _ => ?_
    refine SimpleGraph.ConnectedComponent.ind (fun v => ?_) C₁
    exact False.elim (Finset.notMem_empty v.1 (hemp ▸ v.2))
  · have hdiam_ge : (11 : ℝ) ≤ simplexDiam e.1 := by
      rw [he_eq, simplexDiam_pair]
      exact tail5_eleven_le_dist_four_of_ne_zero hu0 hu_ne4
    have h0_lune : (⟨0⟩ : TailedSquare5) ∈ lune ψTail5 e.1 := by
      rw [mem_lune_iff]
      intro y hy
      rw [he_eq] at hy
      rcases Finset.mem_insert.mp hy with rfl | hy4
      · left
        have her : insert (⟨0⟩ : TailedSquare5) (e.1.erase y) = {⟨0⟩, ⟨4⟩} := by
          rw [he_eq, Finset.erase_insert (by simpa using hu_ne4)]
        rw [her, simplexDiam_pair, tail5_dist_04]
        linarith
      · have hy_eq : y = ⟨4⟩ := Finset.mem_singleton.mp hy4
        subst hy_eq
        left
        have her : insert (⟨0⟩ : TailedSquare5) (e.1.erase ⟨4⟩) = {⟨0⟩, u} := by
          rw [hu_eq]
        rw [her, simplexDiam_pair]
        linarith [tail5_dist_le_two_of_ne_four (by decide : (⟨0⟩ : TailedSquare5) ≠ ⟨4⟩) hu_ne4]
    let v0 : ↥(lune ψTail5 e.1) := ⟨⟨0⟩, h0_lune⟩
    rw [luneComponentCount_def]
    refine Fintype.card_le_one_iff.mpr fun C₁ C₂ => ?_
    have hconn_v0 :
        ∀ C : (luneGraph ψTail5 e.1).ConnectedComponent,
          C = (luneGraph ψTail5 e.1).connectedComponentMk v0 := by
      refine SimpleGraph.ConnectedComponent.ind fun w => ?_
      rcases eq_or_ne w v0 with rfl | hw_ne
      · rfl
      · apply SimpleGraph.ConnectedComponent.sound
        refine SimpleGraph.Adj.reachable ⟨hw_ne, fun y₁ hy₁ y₂ hy₂ hne_y => ?_⟩
        have hy₂_er : y₂ ∈ e.1.erase y₁ := Finset.mem_erase.mpr ⟨hne_y.symm, hy₂⟩
        have hcard2 : ((e.1.erase y₁).erase y₂).card = 0 := by
          rw [Finset.card_erase_of_mem hy₂_er, Finset.card_erase_of_mem hy₁, e.2]
        have hemp2 : (e.1.erase y₁).erase y₂ = ∅ := Finset.card_eq_zero.mp hcard2
        rw [hemp2]
        left
        have hw_not_e : w.1 ∉ e.1 := notMem_of_mem_lune ψTail5 w.2
        have hw_ne4 : w.1 ≠ ⟨4⟩ := fun h => hw_not_e (h ▸ he4)
        have hpair : (insert w.1 (insert v0.1 ∅) : Finset TailedSquare5) = {w.1, ⟨0⟩} := rfl
        rw [hpair, simplexDiam_pair]
        linarith [tail5_dist_le_two_of_ne_four hw_ne4 (by decide : (⟨0⟩ : TailedSquare5) ≠ ⟨4⟩)]
    rw [hconn_v0 C₁, hconn_v0 C₂]

/-- **Strict Clipping Witness (`Section 5`, `arxiv_copy.tex` lines 974–981)**:
On the 5-point planar `L¹` metric space `TailedSquare5`, `CRNG(TailedSquare5)` is a STRICT subset
of `RNG(TailedSquare5)` (`{⟨0⟩, ⟨4⟩} ∈ RNG \ CRNG`). -/
theorem tailedSquare5_crng_ssubset_rng :
    clippedRelativeNeighborhoodGraph ψTail5 ⊂ relativeNeighborhoodGraph ψTail5 := by
  rw [← crnc_one_eq_crng, ← rnc_one_eq_rng, Finset.ssubset_iff_subset_ne]
  refine ⟨crnc_subset_rnc ψTail5 1, fun heq => ?_⟩
  let e04 : Simplex TailedSquare5 1 := ⟨{⟨0⟩, ⟨4⟩}, by decide⟩
  have he04_rng : e04 ∈ relativeNeighborhoodComplex ψTail5 1 := by
    rw [mem_relativeNeighborhoodComplex_iff]
    exact tail5_lune_e04_eq_empty
  have he04_crnc : e04 ∈ clippedRelativeNeighborhoodComplex ψTail5 1 := heq ▸ he04_rng
  let L := luneFunction ψTail5 1
  let hL := luneFunction_isLuneFunction ψTail5 1
  let μ := reducedMatching ψTail5 1 L hL
  obtain ⟨_, _, ν, hνA, hsub_ν⟩ :=
    mem_qSimplices_iff.mp (Finset.mem_inter.mp he04_crnc).2
  obtain ⟨σ₀, hσ₀_crit, hν_reach⟩ := (mem_distilledSeedSet_iff ψTail5 1 L hL).mp hνA
  have h4_not_σ₀ : (⟨4⟩ : TailedSquare5) ∉ σ₀.1 := by
    obtain ⟨e, hne, x, hx_er, hσ₀_eq⟩ :=
      (mem_critical_succ_reducedMatching_iff ψTail5 1 L hL).mp hσ₀_crit
    obtain ⟨hx_ne, hxL⟩ := Finset.mem_erase.mp hx_er
    have hgt : 1 < luneComponentCount ψTail5 e.1 := by
      rw [← card_luneFunction_eq_luneComponentCount ψTail5 1 e]
      exact Finset.one_lt_card.mpr
        ⟨x, hxL, earliestPoint ψTail5 (L e) hne, earliestPoint_mem ψTail5 (L e) hne, hx_ne⟩
    have he4_not : (⟨4⟩ : TailedSquare5) ∉ e.1 := fun he4 =>
      not_lt_of_ge (tail5_luneComponentCount_le_one_of_four_mem he4) hgt
    have hx_ne4 : x ≠ ⟨4⟩ := fun hx4 =>
      tail5_four_notMem_lune_of_notMem he4_not (hx4 ▸ hL.subset_lune e hxL)
    rw [hσ₀_eq]
    intro hmem
    rcases Finset.mem_insert.mp hmem with h_eq | h_in
    · exact hx_ne4 h_eq.symm
    · exact he4_not h_in
  have hstep_not4 :
      ∀ {α β : Simplex TailedSquare5 2},
        MorseEdge (reducedVRTop 1 L) μ 2 α β →
        (⟨4⟩ : TailedSquare5) ∉ α.1 → (⟨4⟩ : TailedSquare5) ∉ β.1 := by
    intro α β hedge h4_not_α
    have hβ_up : β.1 ∈ mUp μ := (Finset.mem_filter.mp (morseEdge_mem_mUpQ hedge)).2
    obtain ⟨e, hne, hβ_eq⟩ := (reducedMatching_mem_mUp_iff ψTail5 1 L hL).mp hβ_up
    have hpair_eq : μ.pair β.1 = e.1 := by
      rw [hβ_eq]
      exact reducedPairFn_insert ψTail5 1 L hL e hne
    have he_sub_α : e.1 ⊆ α.1 := by
      have hcov := hedge.2.2.2.2
      rw [hpair_eq] at hcov
      exact le_of_lt hcov.1
    have he4_not : (⟨4⟩ : TailedSquare5) ∉ e.1 := fun he4 => h4_not_α (he_sub_α he4)
    have hear_lune : earliestPoint ψTail5 (L e) hne ∈ lune ψTail5 e.1 :=
      hL.subset_lune e (earliestPoint_mem ψTail5 (L e) hne)
    have hear_ne4 : earliestPoint ψTail5 (L e) hne ≠ ⟨4⟩ := fun h =>
      tail5_four_notMem_lune_of_notMem he4_not (h ▸ hear_lune)
    rw [hβ_eq]
    intro hmem
    rcases Finset.mem_insert.mp hmem with h_eq | h_in
    · exact hear_ne4 h_eq.symm
    · exact he4_not h_in
  have hpath_not4 :
      ∀ {a b : Simplex TailedSquare5 2},
        Relation.ReflTransGen (MorseEdge (reducedVRTop 1 L) μ 2) a b →
        (⟨4⟩ : TailedSquare5) ∉ a.1 → (⟨4⟩ : TailedSquare5) ∉ b.1 := by
    intro a b hr ha
    induction hr with
    | refl => exact ha
    | tail _ hedge ih => exact hstep_not4 hedge ih
  have h4_not_ν : (⟨4⟩ : TailedSquare5) ∉ ν.1 :=
    hpath_not4 (mem_morseReach_iff.mp hν_reach).2 h4_not_σ₀
  have h4_in_e04 : (⟨4⟩ : TailedSquare5) ∈ e04.1 := by decide
  exact h4_not_ν (hsub_ν h4_in_e04)

end Papers.arxiv_2412_07805
