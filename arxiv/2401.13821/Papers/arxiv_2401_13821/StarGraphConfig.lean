module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicholas Wawrykow, "Homology generators and
   relations for the ordered configuration space of a star graph", arXiv:2401.13821,
   https://arxiv.org/abs/2401.13821, DOI: https://doi.org/10.1090/btran/241. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.AlgebraicTopology.FundamentalGroup.Graph
public import PaperLib.AlgebraicTopology.Operad.Configuration
public import PaperLib.AlgebraicTopology.ConfigurationSpace.Unordered
public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Coordinates

import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Perm
import Mathlib.Topology.Order.Basic
import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Finite

/-!
# Configuration Spaces of Star Graphs and Lütgehetmann's Cube Complex

This module develops the star graph $\Gamma_k$, its ordered configuration spaces
$F_n(\Gamma_k)$, the insertion maps $\iota_{n,j} : F_n(\Gamma_k) \to F_{n+1}(\Gamma_k)$
giving the commuting and unordered relations for $\mathrm{FI}_{k,o}$-spaces, and
Lütgehetmann's $1$-dimensional cube complex $K_n(\Gamma_k)$ modeled as a finite simple graph,
together with its $S_n$-action, connectedness for $k \ge 3$, exact vertex and edge counts, and
Ghrist's rank formula $Q = 1 + (nk - 2n - k + 1)\frac{(n+k-2)!}{(k-1)!}$.

The explicit $S_n$-equivariant strong deformation retraction $F_n(\Gamma_k) \simeq |K_n(\Gamma_k)|$
and its homology and fundamental-group corollaries are developed in
`Papers.arxiv_2401_13821.StarGraphRetract`, `StarGraphRetractMap`, and `StarGraphHomotopy`.

## Main declarations

- `StarGraphConfig.starSimpleGraph`, `StarGraphConfig.StarGraphSpace`,
  `StarGraphConfig.starCenter`, `StarGraphConfig.starLeaf`, `StarGraphConfig.starRadius`,
  `StarGraphConfig.starPoint`, `StarGraphConfig.starScaleRay`: the star graph $\Gamma_k$
  realized as a $1$-dimensional simplicial complex, coordinate API, and ray scaling maps.
- `StarGraphConfig.extendPermLast`, `StarGraphConfig.starConfigInsert`,
  `StarGraphConfig.starConfigInsert_smul`, `StarGraphConfig.starConfigInsert_swap_comm`:
  the insertion maps $\iota_{n,j} : F_n(\Gamma_k) \to F_{n+1}(\Gamma_k)$ and their
  permutation-commutativity and unorderedness laws.
- `StarGraphConfig.StarConfigVertex`, `StarGraphConfig.StarConfigMove`,
  `StarGraphConfig.starConfigGraph`, `StarGraphConfig.StarConfigComplexSpace`,
  `StarGraphConfig.starConfigGraph_connected`, `StarGraphConfig.card_starConfigVertex`,
  `StarGraphConfig.card_starConfigGraph_edgeSet`, `StarGraphConfig.starConfigBettiOne`,
  `StarGraphConfig.starConfigGraph_bettiOne_eq`: Lütgehetmann's $1$-dimensional combinatorial
  complex $K_n(\Gamma_k)$, connectedness for $k \ge 3$, and exact vertex, edge, and Betti counts.

## Source correspondence

References are to `RepStabStarGraphspostsubmissionfixes.tex`:

- `\label{Fstar is an FIOk space}`: `StarGraphConfig.starScaleRay`,
  `StarGraphConfig.starConfigInsert`, `StarGraphConfig.starConfigInsert_smul`,
  `StarGraphConfig.starConfigInsert_swap_comm`
- `\label{cube complex}`: `StarGraphConfig.StarConfigVertex`, `StarGraphConfig.StarConfigMove`,
  `StarGraphConfig.starConfigGraph`, `StarGraphConfig.StarConfigComplexSpace`,
  `StarGraphConfig.starConfigGraph_connected`
- `\label{pi1 of conf}` (combinatorial rank calculation):
  `StarGraphConfig.card_starConfigVertex`, `StarGraphConfig.card_starConfigGraph_edgeSet`,
  `StarGraphConfig.starConfigBettiOne`, `StarGraphConfig.starConfigBettiOne_int_eq`,
  `StarGraphConfig.starConfigGraph_bettiOne_eq`

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2401_13821

open AbstractSimplicialComplex Set Topology
open PaperLib.Topology
open scoped ContinuousMap unitInterval

namespace StarGraphConfig

/-! ### 1. The star graph `Γ_k` and ray scaling maps -/

section StarGraph

/-- The star graph `Γ_k` on `Option (Fin k)`: `none` is the central vertex and `some j` is the
`j`-th leaf, with an edge between `none` and every leaf `some j`. -/
def starSimpleGraph (k : ℕ) : SimpleGraph (Option (Fin k)) where
  Adj u v := (u = none ∧ v ≠ none) ∨ (v = none ∧ u ≠ none)
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun u h ↦ by rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact h2 h1⟩

/-- Definitional characterization of adjacency in `starSimpleGraph k`. -/
@[simp]
lemma starSimpleGraph_adj {k : ℕ} {u v : Option (Fin k)} :
    (starSimpleGraph k).Adj u v ↔ (u = none ∧ v ≠ none) ∨ (v = none ∧ u ≠ none) := Iff.rfl

/-- Decidable adjacency on `starSimpleGraph k`. -/
instance instDecidableRelStarSimpleGraphAdj (k : ℕ) : DecidableRel (starSimpleGraph k).Adj :=
  fun u v ↦ by rw [starSimpleGraph_adj]; infer_instance

/-- The geometric realization `|Γ_k|` of the star graph `starSimpleGraph k`. -/
abbrev StarGraphSpace (k : ℕ) : Type := Realization (starSimpleGraph k).toSimplicialComplex

/-- The central vertex `none` inside `StarGraphSpace k`. -/
def starCenter (k : ℕ) : StarGraphSpace k := (starSimpleGraph k).vertexRealization none

/-- The `j`-th leaf vertex `some j` inside `StarGraphSpace k`. -/
def starLeaf (k : ℕ) (j : Fin k) : StarGraphSpace k :=
  (starSimpleGraph k).vertexRealization (some j)

/-- Radius of a point `x : StarGraphSpace k` measured from the center `none`: `0` at the center
and `t ∈ (0, 1]` at distance `t` along any ray. -/
def starRadius {k : ℕ} (x : StarGraphSpace k) : ℝ := 1 - x.1 none

/-- Definitional formula for `starRadius`. -/
lemma starRadius_def {k : ℕ} (x : StarGraphSpace k) : starRadius x = 1 - x.1 none := rfl

/-- Construct a point of `StarGraphSpace k` from a valid barycentric coordinate function. -/
def mkStarGraphPoint {k : ℕ} (z : Option (Fin k) → ℝ) (hnn : ∀ u, 0 ≤ z u)
    (hsum : z none + ∑ j : Fin k, z (some j) = 1)
    (hsupp : (Finsupp.equivFunOnFinite.symm z).support ∈ (starSimpleGraph k).toSimplicialComplex) :
    StarGraphSpace k :=
  ⟨Finsupp.equivFunOnFinite.symm z, TauCeti.mem_standardGeometricComplex_space_iff.mpr
    ⟨hnn, by rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)]; simpa [Fintype.sum_option] using hsum,
      hsupp⟩⟩

@[simp]
lemma mkStarGraphPoint_val {k : ℕ} (z : Option (Fin k) → ℝ) (hnn : ∀ u, 0 ≤ z u)
    (hsum : z none + ∑ j : Fin k, z (some j) = 1)
    (hsupp : (Finsupp.equivFunOnFinite.symm z).support ∈ (starSimpleGraph k).toSimplicialComplex)
    (u : Option (Fin k)) : (mkStarGraphPoint z hnn hsum hsupp).1 u = z u :=
  Finsupp.equivFunOnFinite_symm_apply_apply z u

/-- Continuity into `Realization K` on a finite vertex type is coordinatewise continuity. -/
lemma continuous_realization_iff {V X : Type*} [Finite V] [TopologicalSpace X]
    {K : AbstractSimplicialComplex V} {f : X → Realization K} :
    Continuous f ↔ ∀ v : V, Continuous (fun x ↦ (f x).1 v) := by
  let := Fintype.ofFinite V
  have hemb := (K.isClosedEmbedding_realization_coe (Set.toFinite K.faces)).isEmbedding
  rw [hemb.isInducing.continuous_iff, continuous_pi_iff]; rfl

/-- Any nonempty subset of `{none, some j}` is a face of
`(starSimpleGraph k).toSimplicialComplex`. -/
lemma subset_pair_mem_starComplex {k : ℕ} (j : Fin k) {s : Finset (Option (Fin k))}
    (hne : s.Nonempty) (hsub : s ⊆ {none, some j}) :
    s ∈ (starSimpleGraph k).toSimplicialComplex := by
  rw [SimpleGraph.mem_toSimplicialComplex_iff]
  refine ⟨hne, (Finset.card_le_card hsub).trans Finset.card_le_two, fun u hu v hv huv ↦ ?_⟩
  have hu' := hsub hu; have hv' := hsub hv
  simp only [Finset.mem_insert, Finset.mem_singleton] at hu' hv'
  rcases hu' with rfl | rfl <;> rcases hv' with rfl | rfl <;> simp_all

/-- Every barycentric coordinate of a point in `StarGraphSpace k` is nonnegative. -/
lemma starGraph_coord_nonneg {k : ℕ} (x : StarGraphSpace k) (u : Option (Fin k)) : 0 ≤ x.1 u :=
  (TauCeti.mem_standardGeometricComplex_space_iff.mp x.2).1 u

/-- The barycentric coordinates of a point in `StarGraphSpace k` sum to `1`. -/
lemma starGraph_sum_coords {k : ℕ} (x : StarGraphSpace k) :
    x.1 none + ∑ j : Fin k, x.1 (some j) = 1 := by
  have hsum := (TauCeti.mem_standardGeometricComplex_space_iff.mp x.2).2.1
  rwa [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fintype.sum_option] at hsum

/-- Every barycentric coordinate of a point in `StarGraphSpace k` is at most `1`. -/
lemma starGraph_coord_le_one {k : ℕ} (x : StarGraphSpace k) (u : Option (Fin k)) : x.1 u ≤ 1 := by
  have hsum := starGraph_sum_coords x; have hnn := starGraph_coord_nonneg x
  cases u with
  | none => linarith [Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) ↦ hnn (some j)]
  | some j =>
    have hle : x.1 (some j) ≤ ∑ l : Fin k, x.1 (some l) :=
      Finset.single_le_sum (f := fun l ↦ x.1 (some l)) (fun l _ ↦ hnn (some l)) (Finset.mem_univ j)
    linarith [hnn none]

/-- A point of `StarGraphSpace k` can have positive weight on at most one leaf `some j`. -/
lemma starGraph_coord_eq_zero_of_ne {k : ℕ} {x : StarGraphSpace k} {j l : Fin k}
    (hjl : l ≠ j) (hj : 0 < x.1 (some j)) : x.1 (some l) = 0 := by
  by_contra hl
  have hsupp := (TauCeti.mem_standardGeometricComplex_space_iff.mp x.2).2.2
  rw [SimpleGraph.mem_toSimplicialComplex_iff] at hsupp
  have hadj := hsupp.2.2 (some j) (Finsupp.mem_support_iff.mpr hj.ne')
    (some l) (Finsupp.mem_support_iff.mpr hl) (by simp [hjl.symm])
  simp at hadj

/-- If `x : StarGraphSpace k` has positive coordinate on ray `j`, then
`x.1 none + x.1 (some j) = 1`. -/
lemma starGraph_none_add_some_eq_one {k : ℕ} {x : StarGraphSpace k} {j : Fin k}
    (hj : 0 < x.1 (some j)) : x.1 none + x.1 (some j) = 1 := by
  have hsum := starGraph_sum_coords x
  rwa [Finset.sum_eq_single j (fun l _ hlj ↦ starGraph_coord_eq_zero_of_ne hlj hj)
    (fun h ↦ (h (Finset.mem_univ j)).elim)] at hsum

@[simp] lemma starCenter_val_none (k : ℕ) : (starCenter k).1 none = 1 := by simp [starCenter]
@[simp] lemma starCenter_val_some (k : ℕ) (j : Fin k) : (starCenter k).1 (some j) = 0 := by
  simp [starCenter]
@[simp] lemma starLeaf_val_none (k : ℕ) (j : Fin k) : (starLeaf k j).1 none = 0 := by
  simp [starLeaf]
@[simp] lemma starLeaf_val_some (k : ℕ) (j l : Fin k) :
    (starLeaf k j).1 (some l) = if l = j then 1 else 0 := by
  simp [starLeaf, Finsupp.single_apply, eq_comm]

/-- `starRadius x` is nonnegative. -/
lemma starRadius_nonneg {k : ℕ} (x : StarGraphSpace k) : 0 ≤ starRadius x := by
  unfold starRadius; linarith [starGraph_coord_le_one x none]

/-- `starRadius x` is at most `1`. -/
lemma starRadius_le_one {k : ℕ} (x : StarGraphSpace k) : starRadius x ≤ 1 := by
  unfold starRadius; linarith [starGraph_coord_nonneg x none]

@[simp] lemma starRadius_starCenter (k : ℕ) : starRadius (starCenter k) = 0 := by simp [starRadius]
@[simp] lemma starRadius_starLeaf (k : ℕ) (j : Fin k) : starRadius (starLeaf k j) = 1 := by
  simp [starRadius]

/-- A point of `StarGraphSpace k` has radius `0` if and only if it is the central vertex. -/
lemma starRadius_eq_zero_iff {k : ℕ} {x : StarGraphSpace k} :
    starRadius x = 0 ↔ x = starCenter k := by
  constructor
  · intro h
    have hnone : x.1 none = 1 := by unfold starRadius at h; linarith
    have hzero : ∑ j : Fin k, x.1 (some j) = 0 := by linarith [starGraph_sum_coords x]
    have hsome : ∀ j : Fin k, x.1 (some j) = 0 := fun j ↦
      (Finset.sum_eq_zero_iff_of_nonneg fun l _ ↦ starGraph_coord_nonneg x (some l)).mp hzero j
        (Finset.mem_univ j)
    apply Subtype.ext; ext u; cases u <;> simp [hnone, hsome]
  · rintro rfl; exact starRadius_starCenter k

/-- On ray `j`, `starRadius x` equals the `j`-th leaf coordinate `x.1 (some j)`. -/
lemma starRadius_eq_coord {k : ℕ} {x : StarGraphSpace k} {j : Fin k}
    (hj : 0 < x.1 (some j)) : starRadius x = x.1 (some j) := by
  unfold starRadius; linarith [starGraph_none_add_some_eq_one hj]

/-- Every non-central point of `StarGraphSpace k` lies on a unique ray `j : Fin k`. -/
lemma existsUnique_ray_of_ne_center {k : ℕ} {x : StarGraphSpace k} (hx : x ≠ starCenter k) :
    ∃! j : Fin k, 0 < x.1 (some j) := by
  have hpos : 0 < starRadius x :=
    lt_of_le_of_ne (starRadius_nonneg x) (Ne.symm (mt starRadius_eq_zero_iff.mp hx))
  have hsum : 0 < ∑ j : Fin k, x.1 (some j) := by
    have := starGraph_sum_coords x; unfold starRadius at hpos; linarith
  have hex : ∃ j : Fin k, 0 < x.1 (some j) := by
    by_contra hall; push Not at hall
    linarith [Finset.sum_nonpos fun j (_ : j ∈ Finset.univ) ↦ hall j]
  obtain ⟨j, hj⟩ := hex
  exact ⟨j, hj, fun l hl ↦ by
    by_contra hlj; exact hl.ne' (starGraph_coord_eq_zero_of_ne hlj hj)⟩

/-- `starRadius` is continuous on `StarGraphSpace k`. -/
@[continuity, fun_prop]
lemma continuous_starRadius (k : ℕ) : Continuous (starRadius (k := k)) :=
  continuous_const.sub ((continuous_apply (none : Option (Fin k))).comp
    (continuous_realization_coe (starSimpleGraph k).toSimplicialComplex))

/-- The point at parameter `t ∈ [0, 1]` along the `j`-th ray of `StarGraphSpace k`. -/
def starPoint (k : ℕ) (j : Fin k) (t : I) : StarGraphSpace k :=
  mkStarGraphPoint
    (fun u ↦ match u with | none => 1 - (t : ℝ) | some l => if l = j then (t : ℝ) else 0)
    (fun u ↦ by
      cases u with
      | none => linarith [t.2.2]
      | some l => dsimp; split_ifs <;> [exact t.2.1; exact le_rfl])
    (by simp)
    (subset_pair_mem_starComplex j
      (by by_cases ht : (t : ℝ) = 0
          · exact ⟨none, by simp [ht]⟩
          · exact ⟨some j, by simp [ht]⟩)
      (fun u hu ↦ by
        simp only [Finsupp.mem_support_iff, Finsupp.equivFunOnFinite_symm_apply_apply] at hu
        cases u with
        | none => simp
        | some l =>
          simp only [Finset.mem_insert, Finset.mem_singleton, Option.some.injEq,
            reduceCtorEq, false_or]
          by_contra hlj; exact hu (by simp [hlj])))

@[simp] lemma starPoint_val_none (k : ℕ) (j : Fin k) (t : I) :
    (starPoint k j t).1 none = 1 - (t : ℝ) := by simp [starPoint]
@[simp] lemma starPoint_val_some (k : ℕ) (j l : Fin k) (t : I) :
    (starPoint k j t).1 (some l) = if l = j then (t : ℝ) else 0 := by simp [starPoint]
@[simp] lemma starPoint_zero (k : ℕ) (j : Fin k) : starPoint k j 0 = starCenter k := by
  apply Subtype.ext; ext u; cases u <;> simp
@[simp] lemma starPoint_one (k : ℕ) (j : Fin k) : starPoint k j 1 = starLeaf k j := by
  apply Subtype.ext; ext u; cases u <;> simp
@[simp] lemma starRadius_starPoint (k : ℕ) (j : Fin k) (t : I) :
    starRadius (starPoint k j t) = (t : ℝ) := by simp [starRadius]

/-- Continuity of `starPoint k j : I → StarGraphSpace k`. -/
@[continuity, fun_prop]
lemma continuous_starPoint (k : ℕ) (j : Fin k) : Continuous (starPoint k j) := by
  rw [continuous_realization_iff]; intro u
  cases u with
  | none => simp only [starPoint_val_none]; exact continuous_const.sub continuous_subtype_val
  | some l =>
    simp only [starPoint_val_some]
    split_ifs <;> [exact continuous_subtype_val; exact continuous_const]

/-- Equality criterion for points `starPoint k j t`. -/
lemma starPoint_eq_iff {k : ℕ} {j l : Fin k} {t s : I} :
    starPoint k j t = starPoint k l s ↔ (t = 0 ∧ s = 0) ∨ (j = l ∧ t = s) := by
  constructor
  · intro h
    have hnone := congrArg (fun x : StarGraphSpace k ↦ x.1 none) h
    simp only [starPoint_val_none] at hnone
    have hts : t = s := Subtype.ext (by linarith)
    subst hts
    by_cases ht : t = 0
    · exact Or.inl ⟨ht, ht⟩
    · refine Or.inr ⟨?_, rfl⟩
      have hj := congrArg (fun x : StarGraphSpace k ↦ x.1 (some j)) h
      simp only [starPoint_val_some, ↓reduceIte] at hj
      by_contra hjl
      rw [ite_eq_right_iff.mpr fun heq ↦ (hjl heq).elim] at hj
      exact ht (Subtype.ext hj)
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> simp

/-- Any point `x : StarGraphSpace k` on ray `j` equals `starPoint k j ⟨starRadius x, ...⟩`. -/
lemma eq_starPoint_of_coord_pos {k : ℕ} {x : StarGraphSpace k} {j : Fin k}
    (hj : 0 < x.1 (some j)) :
    x = starPoint k j ⟨starRadius x, starRadius_nonneg x, starRadius_le_one x⟩ := by
  apply Subtype.ext; ext u
  cases u with
  | none => simp [starRadius]
  | some l =>
    simp only [starPoint_val_some]
    split_ifs with hlj
    · subst hlj; exact (starRadius_eq_coord hj).symm
    · exact starGraph_coord_eq_zero_of_ne hlj hj

/-- The continuous map `s_j : Γ_k → Γ_k` scaling the `j`-th ray by `4 / 5` and fixing all other
rays pointwise. -/
def starScaleRay (k : ℕ) (j : Fin k) : C(StarGraphSpace k, StarGraphSpace k) where
  toFun x := mkStarGraphPoint
    (fun u ↦ match u with
      | none => x.1 none + (1 / 5 : ℝ) * x.1 (some j)
      | some l => if l = j then (4 / 5 : ℝ) * x.1 (some j) else x.1 (some l))
    (fun u ↦ by
      cases u with
      | none => linarith [starGraph_coord_nonneg x none, starGraph_coord_nonneg x (some j)]
      | some l =>
        dsimp; split_ifs
        · linarith [starGraph_coord_nonneg x (some j)]
        · exact starGraph_coord_nonneg x (some l))
    (by
      have hsum := starGraph_sum_coords x
      have hsplit : (∑ l : Fin k, if l = j then (4 / 5 : ℝ) * x.1 (some j) else x.1 (some l)) =
          (∑ l : Fin k, x.1 (some l)) - (1 / 5 : ℝ) * x.1 (some j) := by
        rw [← Finset.sum_erase_add _ _ (Finset.mem_univ j),
          ← Finset.sum_erase_add _ (fun l ↦ x.1 (some l)) (Finset.mem_univ j)]
        have heq : ∑ l ∈ Finset.univ.erase j,
            (if l = j then (4 / 5 : ℝ) * x.1 (some j) else x.1 (some l)) =
            ∑ l ∈ Finset.univ.erase j, x.1 (some l) :=
          Finset.sum_congr rfl fun l hl ↦ by simp [Finset.ne_of_mem_erase hl]
        rw [heq]; simp; ring
      linarith)
    (by
      let z : Option (Fin k) → ℝ := fun u ↦ match u with
        | none => x.1 none + (1 / 5 : ℝ) * x.1 (some j)
        | some l => if l = j then (4 / 5 : ℝ) * x.1 (some j) else x.1 (some l)
      change (Finsupp.equivFunOnFinite.symm z).support ∈ (starSimpleGraph k).toSimplicialComplex
      by_cases hj : x.1 (some j) = 0
      · have hzeq : Finsupp.equivFunOnFinite.symm z = x.1 := by
          ext u; cases u with
          | none => simp [z, hj]
          | some l =>
            simp only [Finsupp.equivFunOnFinite_symm_apply_apply, z]
            split_ifs with hlj
            · subst hlj; simp [hj]
            · rfl
        rw [hzeq]; exact (TauCeti.mem_standardGeometricComplex_space_iff.mp x.2).2.2
      · have hjpos : 0 < x.1 (some j) :=
          lt_of_le_of_ne (starGraph_coord_nonneg x (some j)) (Ne.symm hj)
        refine subset_pair_mem_starComplex j ⟨some j, by simp [z, hj]⟩ fun u hu ↦ ?_
        simp only [Finsupp.mem_support_iff, Finsupp.equivFunOnFinite_symm_apply_apply] at hu
        cases u with
        | none => simp
        | some l =>
          simp only [Finset.mem_insert, Finset.mem_singleton, Option.some.injEq,
            reduceCtorEq, false_or]
          by_contra hlj; exact hu (by simp [z, hlj, starGraph_coord_eq_zero_of_ne hlj hjpos]))
  continuous_toFun := by
    rw [continuous_realization_iff]; intro u
    have hcoord : ∀ w : Option (Fin k), Continuous (fun x : StarGraphSpace k ↦ x.1 w) :=
      fun w ↦ (continuous_apply w).comp
        (continuous_realization_coe (starSimpleGraph k).toSimplicialComplex)
    cases u with
    | none =>
      simp only [mkStarGraphPoint_val]
      exact (hcoord none).add (continuous_const.mul (hcoord (some j)))
    | some l =>
      simp only [mkStarGraphPoint_val]; split_ifs
      · exact continuous_const.mul (hcoord (some j))
      · exact hcoord (some l)

@[simp] lemma starScaleRay_val_none (k : ℕ) (j : Fin k) (x : StarGraphSpace k) :
    (starScaleRay k j x).1 none = x.1 none + (1 / 5 : ℝ) * x.1 (some j) := by simp [starScaleRay]
@[simp] lemma starScaleRay_val_some_self (k : ℕ) (j : Fin k) (x : StarGraphSpace k) :
    (starScaleRay k j x).1 (some j) = (4 / 5 : ℝ) * x.1 (some j) := by simp [starScaleRay]
@[simp] lemma starScaleRay_val_some_of_ne {k : ℕ} {j l : Fin k} (hlj : l ≠ j)
    (x : StarGraphSpace k) : (starScaleRay k j x).1 (some l) = x.1 (some l) := by
  simp [starScaleRay, hlj]

@[simp] lemma starScaleRay_starCenter (k : ℕ) (j : Fin k) :
    starScaleRay k j (starCenter k) = starCenter k := by
  apply Subtype.ext; ext u; cases u with
  | none => simp
  | some l =>
    by_cases hlj : l = j
    · subst hlj; simp
    · simp [hlj]

@[simp] lemma starScaleRay_starLeaf_of_ne {k : ℕ} {j l : Fin k} (hlj : l ≠ j) :
    starScaleRay k j (starLeaf k l) = starLeaf k l := by
  apply Subtype.ext; ext u; cases u with
  | none => simp [hlj.symm]
  | some m =>
    by_cases hmj : m = j
    · subst hmj; simp [hlj.symm]
    · simp [hmj]

/-- `starScaleRay k j` is injective. -/
theorem starScaleRay_injective (k : ℕ) (j : Fin k) : Function.Injective (starScaleRay k j) := by
  intro x y h
  have hj : x.1 (some j) = y.1 (some j) := by
    have := congrArg (fun z : StarGraphSpace k ↦ z.1 (some j)) h
    simp only [starScaleRay_val_some_self] at this; linarith
  have hnone : x.1 none = y.1 none := by
    have := congrArg (fun z : StarGraphSpace k ↦ z.1 none) h
    simp only [starScaleRay_val_none] at this; linarith
  apply Subtype.ext; ext u; cases u with
  | none => exact hnone
  | some l =>
    by_cases hlj : l = j
    · subst hlj; exact hj
    · have := congrArg (fun z : StarGraphSpace k ↦ z.1 (some l)) h
      simpa only [starScaleRay_val_some_of_ne hlj] using this

/-- The `j`-th leaf does not lie in the range of `starScaleRay k j`. -/
theorem starLeaf_notMem_range_starScaleRay (k : ℕ) (j : Fin k) :
    starLeaf k j ∉ Set.range (starScaleRay k j) := by
  rintro ⟨x, hx⟩
  have := congrArg (fun z : StarGraphSpace k ↦ z.1 (some j)) hx
  simp only [starScaleRay_val_some_self, starLeaf_val_some, ↓reduceIte] at this
  linarith [starGraph_coord_le_one x (some j)]

/-- Ray scaling maps along distinct rays commute. -/
theorem starScaleRay_comm {k : ℕ} {j l : Fin k} (hjl : j ≠ l) (x : StarGraphSpace k) :
    starScaleRay k j (starScaleRay k l x) = starScaleRay k l (starScaleRay k j x) := by
  apply Subtype.ext; ext u; cases u with
  | none =>
    simp only [starScaleRay_val_none, starScaleRay_val_some_of_ne hjl,
      starScaleRay_val_some_of_ne hjl.symm]; ring
  | some m =>
    by_cases hmj : m = j
    · subst hmj; simp [hjl]
    · by_cases hml : m = l
      · subst hml; simp [hjl.symm]
      · simp [hmj, hml]

end StarGraph

/-! ### 2. Ordered configuration spaces `F_n(Γ_k)` and insertion maps -/

section ConfigInsertion

/-- Extend a permutation `g : Equiv.Perm (Fin n)` to `Equiv.Perm (Fin (n + 1))` by fixing
`Fin.last n`. -/
def extendPermLast {n : ℕ} (g : Equiv.Perm (Fin n)) : Equiv.Perm (Fin (n + 1)) where
  toFun := Fin.lastCases (Fin.last n) (fun i ↦ (g i).castSucc)
  invFun := Fin.lastCases (Fin.last n) (fun i ↦ (g⁻¹ i).castSucc)
  left_inv i := Fin.lastCases (by simp) (fun _ ↦ by simp) i
  right_inv i := Fin.lastCases (by simp) (fun _ ↦ by simp) i

@[simp] lemma extendPermLast_castSucc {n : ℕ} (g : Equiv.Perm (Fin n)) (i : Fin n) :
    extendPermLast g i.castSucc = (g i).castSucc := by simp [extendPermLast]
@[simp] lemma extendPermLast_last {n : ℕ} (g : Equiv.Perm (Fin n)) :
    extendPermLast g (Fin.last n) = Fin.last n := by simp [extendPermLast]
@[simp] lemma extendPermLast_inv {n : ℕ} (g : Equiv.Perm (Fin n)) :
    (extendPermLast g)⁻¹ = extendPermLast g⁻¹ := by
  apply Equiv.ext; intro i
  rw [Equiv.Perm.inv_def, Equiv.symm_apply_eq]
  refine Fin.lastCases (by simp) (fun _ ↦ by simp) i

/-- Underlying configuration map of `starConfigInsert k n j`. -/
def starConfigInsertFun (k n : ℕ) (j : Fin k)
    (x : OrderedConfigurationSpace (StarGraphSpace k) (Fin n)) :
    OrderedConfigurationSpace (StarGraphSpace k) (Fin (n + 1)) :=
  ⟨Fin.lastCases (starLeaf k j) (fun i ↦ starScaleRay k j (x i)), by
    intro a
    refine Fin.lastCases (fun b ↦ ?_) (fun a' b ↦ ?_) a
    · refine Fin.lastCases (fun _ ↦ rfl) (fun b' hab ↦ ?_) b
      simp only [Fin.lastCases_last, Fin.lastCases_castSucc] at hab
      exact (starLeaf_notMem_range_starScaleRay k j ⟨x b', hab.symm⟩).elim
    · refine Fin.lastCases (fun hab ↦ ?_) (fun b' hab ↦ ?_) b
      · simp only [Fin.lastCases_last, Fin.lastCases_castSucc] at hab
        exact (starLeaf_notMem_range_starScaleRay k j ⟨x a', hab⟩).elim
      · simp only [Fin.lastCases_castSucc] at hab
        exact congrArg Fin.castSucc (x.injective (starScaleRay_injective k j hab))⟩

/-- The insertion map `ι_{n,j} : F_n(Γ_k) → F_{n+1}(Γ_k)` scaling ray `j` by `4 / 5` on the
existing `n` particles and placing the new particle `Fin.last n` at `starLeaf k j`. -/
def starConfigInsert (k n : ℕ) (j : Fin k) :
    C(OrderedConfigurationSpace (StarGraphSpace k) (Fin n),
      OrderedConfigurationSpace (StarGraphSpace k) (Fin (n + 1))) where
  toFun := starConfigInsertFun k n j
  continuous_toFun := by
    rw [OrderedConfigurationSpace.continuous_iff]
    intro a
    refine Fin.lastCases ?_ (fun i ↦ ?_) a
    · have hfn : (fun x ↦ starConfigInsertFun k n j x (Fin.last n)) = fun _ ↦ starLeaf k j :=
        funext fun _ ↦ Fin.lastCases_last (motive := fun _ ↦ StarGraphSpace k)
      rw [hfn]; exact continuous_const
    · have hfn : (fun x ↦ starConfigInsertFun k n j x i.castSucc) =
          fun x ↦ starScaleRay k j (x i) :=
        funext fun _ ↦ Fin.lastCases_castSucc (motive := fun _ ↦ StarGraphSpace k) i
      rw [hfn]
      exact (starScaleRay k j).continuous.comp (OrderedConfigurationSpace.continuous_eval i)

@[simp] lemma starConfigInsert_castSucc (k n : ℕ) (j : Fin k)
    (x : OrderedConfigurationSpace (StarGraphSpace k) (Fin n)) (i : Fin n) :
    starConfigInsert k n j x i.castSucc = starScaleRay k j (x i) :=
  Fin.lastCases_castSucc (motive := fun _ ↦ StarGraphSpace k) i
@[simp] lemma starConfigInsert_last (k n : ℕ) (j : Fin k)
    (x : OrderedConfigurationSpace (StarGraphSpace k) (Fin n)) :
    starConfigInsert k n j x (Fin.last n) = starLeaf k j :=
  Fin.lastCases_last (motive := fun _ ↦ StarGraphSpace k)

/-- The insertion maps `ι_{n,j}` commute with permutations. -/
theorem starConfigInsert_smul (k n : ℕ) (j : Fin k) (g : Equiv.Perm (Fin n))
    (x : OrderedConfigurationSpace (StarGraphSpace k) (Fin n)) :
    starConfigInsert k n j (g • x) = extendPermLast g • starConfigInsert k n j x :=
  OrderedConfigurationSpace.ext fun a ↦ Fin.lastCases (by simp) (fun _ ↦ by simp) a

/-- Distinct insertion maps `ι_{n,j}` and `ι_{n+1,l}` (`j ≠ l`) commute up to swapping the two
newly inserted particles. -/
theorem starConfigInsert_swap_comm {k n : ℕ} {j l : Fin k} (hjl : j ≠ l)
    (x : OrderedConfigurationSpace (StarGraphSpace k) (Fin n)) :
    Equiv.swap (Fin.castSucc (Fin.last n)) (Fin.last (n + 1)) •
        starConfigInsert k (n + 1) l (starConfigInsert k n j x) =
      starConfigInsert k (n + 1) j (starConfigInsert k n l x) := by
  refine OrderedConfigurationSpace.ext fun a ↦ Fin.lastCases ?_ (fun a' ↦ ?_) a
  · simp [Equiv.swap_apply_right, hjl]
  · refine Fin.lastCases ?_ (fun i ↦ ?_) a'
    · simp [Equiv.swap_apply_left, hjl.symm]
    · have h1 : i.castSucc.castSucc ≠ (Fin.last n).castSucc := fun h ↦
        Fin.castSucc_ne_last i (Fin.castSucc_injective _ h)
      have h2 : i.castSucc.castSucc ≠ Fin.last (n + 1) := Fin.castSucc_ne_last _
      rw [OrderedConfigurationSpace.perm_smul_apply, Equiv.Perm.inv_def, Equiv.symm_swap,
        Equiv.swap_apply_of_ne_of_ne h1 h2, starConfigInsert_castSucc, starConfigInsert_castSucc,
        starConfigInsert_castSucc, starConfigInsert_castSucc]
      exact starScaleRay_comm hjl.symm (x i)

end ConfigInsertion

/-! ### 3. Lütgehetmann's `1`-dimensional cube complex `K_n(Γ_k)` -/

section CombinatorialComplex

/-- A `0`-cell (vertex) of Lütgehetmann's `1`-dimensional cube complex `K_n(Γ_k)` for `Γ_k`:
at most one particle at the central vertex and an ordered list of particles along each ray from
innermost to outermost, partitioning all `n` labeled particles without repetition. -/
@[ext]
structure StarConfigVertex (k n : ℕ) where
  /-- Optional particle occupying the central vertex of `Γ_k`. -/
  center : Option (Fin n)
  /-- Ordered list of particles on each ray `j : Fin k`, from innermost to outermost. -/
  rays : Fin k → List (Fin n)
  /-- The combined list of all placed particles has no duplicates. -/
  nodup_all : (center.toList ++ (List.finRange k).flatMap rays).Nodup
  /-- Every particle `p : Fin n` appears in the configuration. -/
  mem_all : ∀ p : Fin n, p ∈ center.toList ++ (List.finRange k).flatMap rays

namespace StarConfigVertex

/-- The combined list of all particles in a vertex configuration. -/
def allList {k n : ℕ} (v : StarConfigVertex k n) : List (Fin n) :=
  v.center.toList ++ (List.finRange k).flatMap v.rays

/-- Decidable equality on `StarConfigVertex k n`. -/
instance instDecidableEq (k n : ℕ) : DecidableEq (StarConfigVertex k n) :=
  fun u v ↦ decidable_of_iff (u.center = v.center ∧ u.rays = v.rays)
    ⟨fun ⟨hc, hr⟩ ↦ StarConfigVertex.ext hc hr, fun h ↦ h ▸ ⟨rfl, rfl⟩⟩

/-- Each ray list of a vertex configuration is duplicate-free. -/
lemma nodup_rays {k n : ℕ} (v : StarConfigVertex k n) (j : Fin k) : (v.rays j).Nodup :=
  (List.nodup_flatMap.mp (List.nodup_append.mp v.nodup_all).2.1).1 j (List.mem_finRange j)

/-- Distinct ray lists of a vertex configuration are disjoint. -/
lemma disjoint_rays {k n : ℕ} (v : StarConfigVertex k n) {j l : Fin k} (hjl : j ≠ l) :
    List.Disjoint (v.rays j) (v.rays l) := by
  have hpw := (List.nodup_flatMap.mp (List.nodup_append.mp v.nodup_all).2.1).2
  rcases lt_or_gt_of_ne hjl with hlt | hgt
  · have hp := List.pairwise_iff_getElem.mp hpw j.1 l.1 (by simp) (by simp) hlt
    simpa only [Function.onFun, List.getElem_finRange, Fin.cast_mk, Fin.eta] using hp
  · have hp := List.pairwise_iff_getElem.mp hpw l.1 j.1 (by simp) (by simp) hgt
    exact (by simpa only [Function.onFun, List.getElem_finRange, Fin.cast_mk, Fin.eta] using hp :
      List.Disjoint (v.rays l) (v.rays j)).symm

/-- A particle at the center does not appear on any ray. -/
lemma notMem_rays_of_center {k n : ℕ} (v : StarConfigVertex k n) {p : Fin n}
    (hp : v.center = some p) (j : Fin k) : p ∉ v.rays j := fun hj ↦
  (List.nodup_append.mp v.nodup_all).2.2 p (by simp [hp]) p
    (List.mem_flatMap.mpr ⟨j, List.mem_finRange j, hj⟩) rfl

/-- Every particle not at the center appears on a unique ray. -/
lemma existsUnique_ray_of_ne_center {k n : ℕ} (v : StarConfigVertex k n) {p : Fin n}
    (hp : v.center ≠ some p) : ∃! j : Fin k, p ∈ v.rays j := by
  rcases List.mem_append.mp (v.mem_all p) with hc | hr
  · cases h : v.center with
    | none => simp [h] at hc
    | some q =>
      simp only [h, Option.toList_some, List.mem_singleton] at hc
      exact (hp (h ▸ hc ▸ rfl)).elim
  · obtain ⟨j, _, hj⟩ := List.mem_flatMap.mp hr
    exact ⟨j, hj, fun l hl ↦ by by_contra hlj; exact v.disjoint_rays hlj hl hj⟩

/-- `v.allList` is a permutation of `List.finRange n`. -/
lemma allList_perm_finRange {k n : ℕ} (v : StarConfigVertex k n) :
    v.allList.Perm (List.finRange n) :=
  (List.perm_ext_iff_of_nodup v.nodup_all (List.nodup_finRange n)).mpr fun p ↦
    ⟨fun _ ↦ List.mem_finRange p, fun _ ↦ v.mem_all p⟩

/-- Each ray list has length at most `n`. -/
lemma length_rays_le {k n : ℕ} (v : StarConfigVertex k n) (j : Fin k) :
    (v.rays j).length ≤ n := by
  have hle : (v.rays j).length ≤ ((List.finRange k).flatMap v.rays).length := by
    rw [List.length_flatMap]
    exact List.le_sum_of_mem (List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩)
  have htot : v.allList.length = n := by
    rw [v.allList_perm_finRange.length_eq, List.length_finRange]
  simp only [allList, List.length_append] at htot; omega

/-- `StarConfigVertex k n` is finite for all `k, n`. -/
instance instFintype (k n : ℕ) : Fintype (StarConfigVertex k n) :=
  Fintype.ofInjective
    (fun v : StarConfigVertex k n ↦
      (v.center, fun j : Fin k ↦
        (⟨⟨(v.rays j).length, Nat.lt_succ_of_le (v.length_rays_le j)⟩,
          fun i : Fin (v.rays j).length ↦ (v.rays j)[i]⟩ :
          Σ m : Fin (n + 1), Fin m.1 → Fin n)))
    (fun u v h ↦ StarConfigVertex.ext (congrArg Prod.fst h) <| funext fun j ↦ by
      have hj := congrFun (congrArg Prod.snd h) j
      have hlen : (u.rays j).length = (v.rays j).length := congrArg (fun p ↦ p.1.1) hj
      refine List.ext_getElem hlen fun i hi1 hi2 ↦ ?_
      have hfn : ∀ {m₁ m₂ : Fin (n + 1)} (f₁ : Fin m₁.1 → Fin n) (f₂ : Fin m₂.1 → Fin n),
          (⟨m₁, f₁⟩ : Σ m : Fin (n + 1), Fin m.1 → Fin n) = ⟨m₂, f₂⟩ →
          ∀ (a₁ : Fin m₁.1) (a₂ : Fin m₂.1), a₁.1 = a₂.1 → f₁ a₁ = f₂ a₂ := by
        intro m₁ m₂ f₁ f₂ heq a₁ a₂ ha
        cases heq
        exact congrArg f₁ (Fin.ext ha)
      exact hfn _ _ hj ⟨i, hi1⟩ ⟨i, hi2⟩ rfl)

/-- Left `S_n`-action on `StarConfigVertex k n` by relabeling every particle `p` to `g p`. -/
instance instSMulPerm (k n : ℕ) : SMul (Equiv.Perm (Fin n)) (StarConfigVertex k n) where
  smul g v :=
    { center := v.center.map g
      rays := fun j ↦ (v.rays j).map g
      nodup_all := by
        rw [Option.toList_map, ← List.map_flatMap, ← List.map_append]
        exact v.nodup_all.map g.injective
      mem_all := fun p ↦ by
        rw [Option.toList_map, ← List.map_flatMap, ← List.map_append]
        exact List.mem_map.mpr ⟨g⁻¹ p, v.mem_all (g⁻¹ p), g.apply_symm_apply p⟩ }

@[simp] lemma smul_center {k n : ℕ} (g : Equiv.Perm (Fin n)) (v : StarConfigVertex k n) :
    (g • v).center = v.center.map g := rfl
@[simp] lemma smul_rays {k n : ℕ} (g : Equiv.Perm (Fin n)) (v : StarConfigVertex k n) (j : Fin k) :
    (g • v).rays j = (v.rays j).map g := rfl

/-- `MulAction` instance for `Equiv.Perm (Fin n)` on `StarConfigVertex k n`. -/
instance instMulActionPerm (k n : ℕ) : MulAction (Equiv.Perm (Fin n)) (StarConfigVertex k n) where
  one_smul _ := StarConfigVertex.ext (by simp) (funext fun _ ↦ by simp)
  mul_smul _ _ _ := StarConfigVertex.ext (by simp [Option.map_map])
    (funext fun _ ↦ by simp [List.map_map])

private lemma flatMap_cons_update_perm {α β : Type*} [DecidableEq α] (xs : List α)
    (hnd : xs.Nodup) {j : α} (hj : j ∈ xs) (L : α → List β) (p : β) :
    (xs.flatMap (fun l ↦ if l = j then p :: L j else L l)).Perm (p :: xs.flatMap L) := by
  induction xs with
  | nil => simp at hj
  | cons a tl ih =>
    rw [List.nodup_cons] at hnd
    by_cases haj : a = j
    · subst haj
      have htl : tl.flatMap (fun l ↦ if l = a then p :: L a else L l) = tl.flatMap L :=
        List.flatMap_congr fun l hl ↦ by simp [show l ≠ a from fun h ↦ hnd.1 (h ▸ hl)]
      simp [htl]
    · have hjtl : j ∈ tl := (List.mem_cons.mp hj).resolve_left (Ne.symm haj)
      simp only [List.flatMap_cons, ite_eq_right_iff.mpr fun h ↦ (haj h).elim]
      exact ((ih hnd.2 hjtl).append_left (L a)).trans List.perm_middle

/-- Push the particle `p` from the center of `u` onto the innermost position (head) of ray `j`. -/
def pushCenter {k n : ℕ} (u : StarConfigVertex k n) (p : Fin n) (hp : u.center = some p)
    (j : Fin k) : StarConfigVertex k n :=
  have hperm : ((none : Option (Fin n)).toList ++
      (List.finRange k).flatMap (fun l ↦ if l = j then p :: u.rays j else u.rays l)).Perm
      (u.center.toList ++ (List.finRange k).flatMap u.rays) := by
    simp only [Option.toList_none, List.nil_append, hp, Option.toList_some, List.singleton_append]
    exact flatMap_cons_update_perm (List.finRange k) (List.nodup_finRange k)
      (List.mem_finRange j) u.rays p
  ⟨none, fun l ↦ if l = j then p :: u.rays j else u.rays l,
    hperm.nodup_iff.mpr u.nodup_all, fun q ↦ hperm.mem_iff.mpr (u.mem_all q)⟩

@[simp] lemma pushCenter_center {k n : ℕ} (u : StarConfigVertex k n) (p : Fin n)
    (hp : u.center = some p) (j : Fin k) : (pushCenter u p hp j).center = none := rfl
@[simp] lemma pushCenter_rays {k n : ℕ} (u : StarConfigVertex k n) (p : Fin n)
    (hp : u.center = some p) (j l : Fin k) :
    (pushCenter u p hp j).rays l = if l = j then p :: u.rays j else u.rays l := rfl

/-- `pushCenter` is `Equiv.Perm (Fin n)`-equivariant. -/
lemma pushCenter_smul {k n : ℕ} (g : Equiv.Perm (Fin n)) (u : StarConfigVertex k n)
    (p : Fin n) (hp : u.center = some p) (j : Fin k) :
    pushCenter (g • u) (g p) (by simp [hp]) j = g • pushCenter u p hp j :=
  StarConfigVertex.ext rfl <| funext fun l ↦ by
    simp only [pushCenter_rays, smul_rays]; split_ifs <;> simp

/-- Permutation identity underlying `popRay`. -/
lemma popRay_perm {k n : ℕ} (v : StarConfigVertex k n) (hv : v.center = none) (j : Fin k)
    (p : Fin n) (rest : List (Fin n)) (hj : v.rays j = p :: rest) :
    (v.center.toList ++ (List.finRange k).flatMap v.rays).Perm
      ((some p).toList ++
        (List.finRange k).flatMap (fun l ↦ if l = j then rest else v.rays l)) := by
  have hfm : (List.finRange k).flatMap
      (fun l ↦ if l = j then p :: (if j = j then rest else v.rays j)
        else (if l = j then rest else v.rays l)) = (List.finRange k).flatMap v.rays :=
    List.flatMap_congr fun l _ ↦ by
      by_cases hlj : l = j
      · subst hlj; simp [hj]
      · simp [hlj]
  simp only [hv, Option.toList_none, List.nil_append, Option.toList_some, List.singleton_append]
  rw [← hfm]
  exact flatMap_cons_update_perm (List.finRange k) (List.nodup_finRange k)
    (List.mem_finRange j) (fun l ↦ if l = j then rest else v.rays l) p

/-- Pop the innermost particle `p` from ray `j` of a centerless configuration `v` to the center. -/
def popRay {k n : ℕ} (v : StarConfigVertex k n) (hv : v.center = none) (j : Fin k)
    (p : Fin n) (rest : List (Fin n)) (hj : v.rays j = p :: rest) : StarConfigVertex k n where
  center := some p
  rays l := if l = j then rest else v.rays l
  nodup_all := (popRay_perm v hv j p rest hj).nodup_iff.mp v.nodup_all
  mem_all q := (popRay_perm v hv j p rest hj).mem_iff.mp (v.mem_all q)

@[simp] lemma popRay_center {k n : ℕ} (v : StarConfigVertex k n) (hv : v.center = none)
    (j : Fin k) (p : Fin n) (rest : List (Fin n)) (hj : v.rays j = p :: rest) :
    (popRay v hv j p rest hj).center = some p := rfl
@[simp] lemma popRay_rays {k n : ℕ} (v : StarConfigVertex k n) (hv : v.center = none)
    (j : Fin k) (p : Fin n) (rest : List (Fin n)) (hj : v.rays j = p :: rest) (l : Fin k) :
    (popRay v hv j p rest hj).rays l = if l = j then rest else v.rays l := rfl

/-- Pushing after popping recovers the original vertex. -/
lemma pushCenter_popRay {k n : ℕ} (v : StarConfigVertex k n) (hv : v.center = none)
    (j : Fin k) (p : Fin n) (rest : List (Fin n)) (hj : v.rays j = p :: rest) :
    pushCenter (popRay v hv j p rest hj) p (popRay_center v hv j p rest hj) j = v :=
  StarConfigVertex.ext hv.symm <| funext fun l ↦ by
    rw [pushCenter_rays]
    by_cases hlj : l = j
    · subst hlj; simp [popRay_rays, hj]
    · simp [popRay_rays, hlj]

end StarConfigVertex

/-- Directed elementary move in `K_n(Γ_k)`: pushing the center particle of `u` onto ray `j`. -/
def StarConfigMove {k n : ℕ} (u v : StarConfigVertex k n) : Prop :=
  ∃ (p : Fin n) (hp : u.center = some p) (j : Fin k), v = u.pushCenter p hp j

/-- Lütgehetmann's `1`-dimensional cube complex `K_n(Γ_k)` as a finite simple graph on
`StarConfigVertex k n`. -/
def starConfigGraph (k n : ℕ) : SimpleGraph (StarConfigVertex k n) where
  Adj u v := StarConfigMove u v ∨ StarConfigMove v u
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun u h ↦ by
    rcases h with ⟨p, hp, j, heq⟩ | ⟨p, hp, j, heq⟩ <;>
    · have hc := congrArg StarConfigVertex.center heq; simp [hp] at hc⟩

/-- Definitional characterization of adjacency in `starConfigGraph k n`. -/
lemma starConfigGraph_adj {k n : ℕ} {u v : StarConfigVertex k n} :
    (starConfigGraph k n).Adj u v ↔ StarConfigMove u v ∨ StarConfigMove v u := Iff.rfl

/-- The geometric realization `|K_n(Γ_k)|` of Lütgehetmann's complex `starConfigGraph k n`. -/
abbrev StarConfigComplexSpace (k n : ℕ) : Type :=
  Realization (starConfigGraph k n).toSimplicialComplex

/-- Adjacency in `starConfigGraph k n` is invariant under the `Equiv.Perm (Fin n)`-action. -/
lemma starConfigGraph_adj_smul {k n : ℕ} (g : Equiv.Perm (Fin n)) {u v : StarConfigVertex k n} :
    (starConfigGraph k n).Adj (g • u) (g • v) ↔ (starConfigGraph k n).Adj u v := by
  have hmove : ∀ (h : Equiv.Perm (Fin n)) (a b : StarConfigVertex k n),
      StarConfigMove a b → StarConfigMove (h • a) (h • b) := by
    rintro h a b ⟨p, hp, j, rfl⟩; exact ⟨h p, by simp [hp], j, (a.pushCenter_smul h p hp j).symm⟩
  refine ⟨fun h ↦ ?_, fun h ↦ h.imp (hmove g u v) (hmove g v u)⟩
  rw [starConfigGraph_adj]
  simpa only [inv_smul_smul] using h.imp (hmove g⁻¹ (g • u) (g • v)) (hmove g⁻¹ (g • v) (g • u))

/-- Left `Equiv.Perm (Fin n)`-action on `StarConfigComplexSpace k n`. -/
scoped instance instSMulPermStarConfigComplex (k n : ℕ) :
    SMul (Equiv.Perm (Fin n)) (StarConfigComplexSpace k n) where
  smul g y :=
    ⟨Finsupp.equivFunOnFinite.symm (fun w ↦ y.1 (g⁻¹ • w)),
      TauCeti.mem_standardGeometricComplex_space_iff.mpr
        ⟨fun w ↦ (TauCeti.mem_standardGeometricComplex_space_iff.mp y.2).1 (g⁻¹ • w), by
          rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)]
          simp only [Finsupp.equivFunOnFinite_symm_apply_apply]
          have hsum := (TauCeti.mem_standardGeometricComplex_space_iff.mp y.2).2.1
          rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)] at hsum
          exact (Fintype.sum_equiv (MulAction.toPerm g⁻¹) _ _ fun _ ↦ rfl).trans hsum, by
          have hsupp := (TauCeti.mem_standardGeometricComplex_space_iff.mp y.2).2.2
          rw [SimpleGraph.mem_toSimplicialComplex_iff] at hsupp ⊢
          have himg : (Finsupp.equivFunOnFinite.symm (fun w ↦ y.1 (g⁻¹ • w))).support =
              y.1.support.image (fun w ↦ g • w) := by
            ext w
            simp only [Finsupp.mem_support_iff, Finsupp.equivFunOnFinite_symm_apply_apply,
              Finset.mem_image]
            exact ⟨fun hw ↦ ⟨g⁻¹ • w, hw, smul_inv_smul g w⟩,
              fun ⟨w', hw', h⟩ ↦ h ▸ by simpa only [inv_smul_smul] using hw'⟩
          rw [himg]
          refine ⟨hsupp.1.image _, Finset.card_image_le.trans hsupp.2.1, fun a ha b hb hab ↦ ?_⟩
          rcases Finset.mem_image.mp ha with ⟨a', ha', rfl⟩
          rcases Finset.mem_image.mp hb with ⟨b', hb', rfl⟩
          exact (starConfigGraph_adj_smul g).mpr
            (hsupp.2.2 a' ha' b' hb' fun h ↦ hab (congrArg (g • ·) h))⟩⟩

@[simp] lemma smul_starConfigComplex_val {k n : ℕ} (g : Equiv.Perm (Fin n))
    (y : StarConfigComplexSpace k n) (w : StarConfigVertex k n) :
    (g • y).1 w = y.1 (g⁻¹ • w) := Finsupp.equivFunOnFinite_symm_apply_apply _ w

/-- `MulAction` instance for `Equiv.Perm (Fin n)` on `StarConfigComplexSpace k n`. -/
scoped instance instMulActionPermStarConfigComplex (k n : ℕ) :
    MulAction (Equiv.Perm (Fin n)) (StarConfigComplexSpace k n) where
  one_smul _ := Subtype.ext <| Finsupp.ext fun _ ↦ by simp
  mul_smul _ _ _ := Subtype.ext <| Finsupp.ext fun _ ↦ by simp [mul_inv_rev, mul_smul]

/-- `Equiv.Perm (Fin n)` acts continuously on `StarConfigComplexSpace k n`. -/
scoped instance instContinuousConstSMulPermStarConfigComplex (k n : ℕ) :
    ContinuousConstSMul (Equiv.Perm (Fin n)) (StarConfigComplexSpace k n) where
  continuous_const_smul g := continuous_realization_iff.mpr fun w ↦ by
    simp only [smul_starConfigComplex_val]
    exact (continuous_apply (g⁻¹ • w)).comp
      (continuous_realization_coe (starConfigGraph k n).toSimplicialComplex)

/-! #### Connectedness of `starConfigGraph k n` for `k ≥ 3` -/

private lemma flatMap_single_ite {α β : Type*} [DecidableEq α] (xs : List α) (hxs : xs.Nodup)
    {r0 : α} (hr0 : r0 ∈ xs) (L : List β) :
    xs.flatMap (fun j ↦ if j = r0 then L else []) = L := by
  induction xs with
  | nil => simp at hr0
  | cons a tl ih =>
    rw [List.nodup_cons] at hxs
    by_cases ha : a = r0
    · subst ha
      have htl : tl.flatMap (fun j ↦ if j = a then L else []) = [] :=
        List.flatMap_eq_nil_iff.mpr fun j hj ↦ by simp [show j ≠ a from fun h ↦ hxs.1 (h ▸ hj)]
      simp [htl]
    · simp [ha, ih hxs.2 ((List.mem_cons.mp hr0).resolve_left (Ne.symm ha))]

private def mkSingleRayVertex {k n : ℕ} (r0 : Fin k) (L : List (Fin n))
    (hnd : L.Nodup) (hmem : ∀ p : Fin n, p ∈ L) : StarConfigVertex k n where
  center := none
  rays j := if j = r0 then L else []
  nodup_all := by
    simp only [Option.toList_none, List.nil_append,
      flatMap_single_ite (List.finRange k) (List.nodup_finRange k) (List.mem_finRange r0) L]
    exact hnd
  mem_all p := by
    simp only [Option.toList_none, List.nil_append, List.mem_flatMap]
    exact ⟨r0, List.mem_finRange r0, by simp [hmem p]⟩

private lemma reachable_transferHead {k n : ℕ} (v : StarConfigVertex k n) (hv : v.center = none)
    {j l : Fin k} (hjl : j ≠ l) (p : Fin n) (rest : List (Fin n)) (hj : v.rays j = p :: rest) :
    ∃ w : StarConfigVertex k n, (starConfigGraph k n).Reachable v w ∧ w.center = none ∧
      w.rays j = rest ∧ w.rays l = p :: v.rays l ∧
      ∀ m : Fin k, m ≠ j → m ≠ l → w.rays m = v.rays m := by
  let u := v.popRay hv j p rest hj
  have huc : u.center = some p := StarConfigVertex.popRay_center v hv j p rest hj
  let w := u.pushCenter p huc l
  have huv : (starConfigGraph k n).Adj v u :=
    Or.inr ⟨p, huc, j, (v.pushCenter_popRay hv j p rest hj).symm⟩
  have huw : (starConfigGraph k n).Adj u w := Or.inl ⟨p, huc, l, rfl⟩
  refine ⟨w, huv.reachable.trans huw.reachable, rfl, ?_, ?_, fun m hmj hml ↦ ?_⟩
  · simp [w, u, hjl]
  · simp [w, u, hjl.symm]
  · simp [w, u, hmj, hml]

private lemma reachable_transferPrefix {k n : ℕ} {j l : Fin k} (hjl : j ≠ l) (P Q : List (Fin n)) :
    ∀ (v : StarConfigVertex k n), v.center = none → v.rays j = P ++ Q →
      ∃ w : StarConfigVertex k n, (starConfigGraph k n).Reachable v w ∧ w.center = none ∧
        w.rays j = Q ∧ w.rays l = P.reverse ++ v.rays l ∧
        ∀ m : Fin k, m ≠ j → m ≠ l → w.rays m = v.rays m := by
  induction P with
  | nil => intro v hv hj; exact ⟨v, .refl v, hv, by simpa using hj, by simp, fun _ _ _ ↦ rfl⟩
  | cons a tl ih =>
    intro v hv hj
    obtain ⟨v₁, hrv₁, hv₁c, hv₁j, hv₁l, hv₁o⟩ :=
      reachable_transferHead v hv hjl a (tl ++ Q) (by simpa using hj)
    obtain ⟨w, hrw, hwc, hwj, hwl, hwo⟩ := ih v₁ hv₁c hv₁j
    exact ⟨w, hrv₁.trans hrw, hwc, hwj, by rw [hwl, hv₁l]; simp,
      fun m hmj hml ↦ (hwo m hmj hml).trans (hv₁o m hmj hml)⟩

private lemma reachable_swap_adjacent {k n : ℕ} {r0 r1 r2 : Fin k}
    (h01 : r0 ≠ r1) (h02 : r0 ≠ r2) (h12 : r1 ≠ r2) (P Q : List (Fin n)) (a b : Fin n)
    (v : StarConfigVertex k n) (hv : v.center = none) (hr0 : v.rays r0 = P ++ a :: b :: Q) :
    ∃ w : StarConfigVertex k n, (starConfigGraph k n).Reachable v w ∧ w.center = none ∧
      w.rays r0 = P ++ b :: a :: Q ∧ ∀ m : Fin k, m ≠ r0 → w.rays m = v.rays m := by
  obtain ⟨v1, h1, h1c, h1r0, h1r1, h1o⟩ := reachable_transferPrefix h01 P (a :: b :: Q) v hv hr0
  obtain ⟨v2, h2, h2c, h2r0, h2r2, h2o⟩ := reachable_transferHead v1 h1c h02 a (b :: Q) h1r0
  obtain ⟨v3, h3, h3c, h3r0, h3r1, h3o⟩ := reachable_transferHead v2 h2c h01 b Q h2r0
  have h3r2 : v3.rays r2 = a :: v1.rays r2 := by rw [h3o r2 h02.symm h12.symm, h2r2]
  obtain ⟨v4, h4, h4c, h4r2, h4r0, h4o⟩ :=
    reachable_transferHead v3 h3c h02.symm a (v1.rays r2) h3r2
  have h4r1 : v4.rays r1 = b :: v2.rays r1 := by rw [h4o r1 h12 h01.symm, h3r1]
  obtain ⟨v5, h5, h5c, h5r1, h5r0, h5o⟩ :=
    reachable_transferHead v4 h4c h01.symm b (v2.rays r1) h4r1
  have h5r1' : v5.rays r1 = P.reverse ++ v.rays r1 := by rw [h5r1, h2o r1 h01.symm h12, h1r1]
  obtain ⟨w, h6, hwc, hwr1, hwr0, hwo⟩ :=
    reachable_transferPrefix h01.symm P.reverse (v.rays r1) v5 h5c h5r1'
  refine ⟨w, (((((h1.trans h2).trans h3).trans h4).trans h5).trans h6), hwc,
    by rw [hwr0, List.reverse_reverse, h5r0, h4r0, h3r0], fun m hm0 ↦ ?_⟩
  by_cases hm1 : m = r1
  · rw [hm1]; exact hwr1
  · by_cases hm2 : m = r2
    · rw [hm2, hwo r2 h12.symm h02.symm, h5o r2 h12.symm h02.symm, h4r2, h1o r2 h02.symm h12.symm]
    · rw [hwo m hm1 hm0, h5o m hm1 hm0, h4o m hm2 hm0, h3o m hm0 hm1, h2o m hm0 hm2, h1o m hm0 hm1]

private lemma reachable_singleRay_of_perm {k n : ℕ} (hk : 3 ≤ k)
    {L₁ L₂ : List (Fin n)} (hperm : L₁.Perm L₂) :
    ∀ (P : List (Fin n)) (hnd₁ : (P ++ L₁).Nodup) (hmem₁ : ∀ p, p ∈ P ++ L₁)
      (hnd₂ : (P ++ L₂).Nodup) (hmem₂ : ∀ p, p ∈ P ++ L₂),
      (starConfigGraph k n).Reachable
        (mkSingleRayVertex ⟨0, by omega⟩ (P ++ L₁) hnd₁ hmem₁)
        (mkSingleRayVertex ⟨0, by omega⟩ (P ++ L₂) hnd₂ hmem₂) := by
  let r0 : Fin k := ⟨0, by omega⟩; let r1 : Fin k := ⟨1, by omega⟩; let r2 : Fin k := ⟨2, by omega⟩
  have h01 : r0 ≠ r1 := by simp [r0, r1]
  have h02 : r0 ≠ r2 := by simp [r0, r2]
  have h12 : r1 ≠ r2 := by simp [r1, r2]
  induction hperm with
  | nil => intro _ _ _ _ _; exact .refl _
  | @cons x l₁ l₂ _ ih =>
    intro P hnd₁ hmem₁ hnd₂ hmem₂
    have heq₁ : P ++ x :: l₁ = (P ++ [x]) ++ l₁ := by simp
    have heq₂ : P ++ x :: l₂ = (P ++ [x]) ++ l₂ := by simp
    have h := ih (P ++ [x]) (heq₁ ▸ hnd₁) (heq₁ ▸ hmem₁) (heq₂ ▸ hnd₂) (heq₂ ▸ hmem₂)
    convert h using 1 <;>
      exact StarConfigVertex.ext rfl (funext fun j ↦ by simp [mkSingleRayVertex])
  | swap x y l =>
    intro P hnd₁ hmem₁ hnd₂ hmem₂
    let v := mkSingleRayVertex r0 (P ++ y :: x :: l) hnd₁ hmem₁
    obtain ⟨w, hr, hwc, hwr0, hwo⟩ :=
      reachable_swap_adjacent h01 h02 h12 P l y x v rfl (by simp [v, mkSingleRayVertex])
    have hwEq : w = mkSingleRayVertex r0 (P ++ x :: y :: l) hnd₂ hmem₂ :=
      StarConfigVertex.ext hwc <| funext fun j ↦ by
        by_cases hj : j = r0
        · subst hj; simpa [mkSingleRayVertex] using hwr0
        · rw [hwo j hj]; simp [v, mkSingleRayVertex, hj]
    exact hwEq ▸ hr
  | @trans l₁ l₂ l₃ h₁₂ _ ih₁ ih₂ =>
    intro P hnd₁ hmem₁ hnd₃ hmem₃
    have hP : (P ++ l₁).Perm (P ++ l₂) := h₁₂.append_left P
    exact (ih₁ P hnd₁ hmem₁ (hP.nodup_iff.mp hnd₁) (fun p ↦ hP.mem_iff.mp (hmem₁ p))).trans
      (ih₂ P (hP.nodup_iff.mp hnd₁) (fun p ↦ hP.mem_iff.mp (hmem₁ p)) hnd₃ hmem₃)

/-- Lütgehetmann's graph `starConfigGraph k n` is connected whenever `k ≥ 3` (for every `n : ℕ`). -/
theorem starConfigGraph_connected {k : ℕ} (hk : 3 ≤ k) (n : ℕ) :
    (starConfigGraph k n).Connected := by
  let r0 : Fin k := ⟨0, by omega⟩
  let base : StarConfigVertex k n :=
    mkSingleRayVertex r0 (List.finRange n) (List.nodup_finRange n) List.mem_finRange
  have htoBase : ∀ v : StarConfigVertex k n, (starConfigGraph k n).Reachable v base := by
    intro v
    have hstep1 : ∃ v₀ : StarConfigVertex k n,
        (starConfigGraph k n).Reachable v v₀ ∧ v₀.center = none := by
      cases hc : v.center with
      | none => exact ⟨v, .refl v, hc⟩
      | some p =>
        have hadj : (starConfigGraph k n).Adj v (v.pushCenter p hc r0) := Or.inl ⟨p, hc, r0, rfl⟩
        exact ⟨v.pushCenter p hc r0, hadj.reachable, rfl⟩
    obtain ⟨v₀, hr₀, hv₀c⟩ := hstep1
    have hclear : ∀ (js : List (Fin k)), r0 ∉ js → ∀ (u : StarConfigVertex k n), u.center = none →
        ∃ w : StarConfigVertex k n, (starConfigGraph k n).Reachable u w ∧ w.center = none ∧
          (∀ j ∈ js, w.rays j = []) ∧ (∀ j ∉ js, j ≠ r0 → w.rays j = u.rays j) := by
      intro js hjs
      induction js with
      | nil => intro u hu; exact ⟨u, .refl u, hu, by simp, fun _ _ _ ↦ rfl⟩
      | cons a tl ih =>
        intro u hu
        have ha0 : a ≠ r0 := fun h ↦ hjs (by simp [h])
        obtain ⟨u₁, hr₁, hu₁c, hu₁a, _, hu₁o⟩ :=
          reachable_transferPrefix ha0 (u.rays a) [] u hu (by simp)
        obtain ⟨w, hr₂, hwc, hwtl, hwo⟩ := ih (fun h ↦ hjs (List.mem_cons_of_mem a h)) u₁ hu₁c
        refine ⟨w, hr₁.trans hr₂, hwc, fun j hj ↦ ?_, fun j hj hj0 ↦ ?_⟩
        · rcases List.mem_cons.mp hj with hja | hjtl
          · rw [hja]; by_cases ha_tl : a ∈ tl
            · exact hwtl a ha_tl
            · rw [hwo a ha_tl ha0, hu₁a]
          · exact hwtl j hjtl
        · rw [hwo j (fun h ↦ hj (List.mem_cons_of_mem a h)) hj0,
            hu₁o j (fun h ↦ hj (by simp [h])) hj0]
    obtain ⟨v₁, hr₁, hv₁c, hv₁empty, _⟩ :=
      hclear ((List.finRange k).filter (· ≠ r0)) (by simp) v₀ hv₀c
    have hall_empty : ∀ j : Fin k, j ≠ r0 → v₁.rays j = [] := fun j hj ↦
      hv₁empty j (by simp [hj])
    have hv₁mem : ∀ p : Fin n, p ∈ v₁.rays r0 := fun p ↦ by
      have h := v₁.mem_all p
      simp only [hv₁c, Option.toList_none, List.nil_append, List.mem_flatMap] at h
      obtain ⟨j, _, hj⟩ := h
      by_cases hj0 : j = r0
      · exact hj0 ▸ hj
      · rw [hall_empty j hj0] at hj; simp at hj
    have hv₁eq : v₁ = mkSingleRayVertex r0 (v₁.rays r0) (v₁.nodup_rays r0) hv₁mem :=
      StarConfigVertex.ext hv₁c <| funext fun j ↦ by
        by_cases hj : j = r0
        · subst hj; simp [mkSingleRayVertex]
        · simp [mkSingleRayVertex, hj, hall_empty j hj]
    have hperm : (v₁.rays r0).Perm (List.finRange n) :=
      (List.perm_ext_iff_of_nodup (v₁.nodup_rays r0) (List.nodup_finRange n)).mpr fun p ↦
        ⟨fun _ ↦ List.mem_finRange p, fun _ ↦ hv₁mem p⟩
    have hr₂ : (starConfigGraph k n).Reachable v₁ base := by
      have h := reachable_singleRay_of_perm hk hperm [] (v₁.nodup_rays r0) hv₁mem
        (List.nodup_finRange n) List.mem_finRange
      rw [hv₁eq]
      exact h
    exact (hr₀.trans hr₁).trans hr₂
  have : Nonempty (StarConfigVertex k n) := ⟨base⟩
  exact ⟨fun u v ↦ (htoBase u).trans (htoBase v).symm⟩

/-! #### Exact vertex and edge counts of `starConfigGraph k n` -/

private abbrev StarRayConfig (k n : ℕ) : Type := { v : StarConfigVertex k n // v.center = none }

private def splitSumList {α β : Type*} : List (α ⊕ β) → List α × List (β × List α)
  | [] => ([], [])
  | Sum.inl a :: t => let r := splitSumList t; (a :: r.1, r.2)
  | Sum.inr b :: t => let r := splitSumList t; ([], (b, r.1) :: r.2)

private def unsplitSumList {α β : Type*} (hd : List α) (pairs : List (β × List α)) :
    List (α ⊕ β) :=
  hd.map Sum.inl ++ pairs.flatMap (fun p ↦ Sum.inr p.1 :: p.2.map Sum.inl)

private lemma splitSumList_map_inl_append {α β : Type*} (xs : List α) (t : List (α ⊕ β)) :
    splitSumList (xs.map Sum.inl ++ t) = (xs ++ (splitSumList t).1, (splitSumList t).2) := by
  induction xs with | nil => simp | cons a tl ih => simp [splitSumList, ih]

private lemma splitSumList_unsplitSumList {α β : Type*} (hd : List α) (pairs : List (β × List α)) :
    splitSumList (unsplitSumList hd pairs) = (hd, pairs) := by
  unfold unsplitSumList; rw [splitSumList_map_inl_append]
  suffices h : splitSumList (pairs.flatMap fun p ↦ Sum.inr p.1 :: p.2.map Sum.inl) = ([], pairs) by
    simp [h]
  induction pairs with
  | nil => rfl
  | cons p tl ih => simp [splitSumList, splitSumList_map_inl_append, ih]

private lemma unsplitSumList_splitSumList {α β : Type*} (L : List (α ⊕ β)) :
    unsplitSumList (splitSumList L).1 (splitSumList L).2 = L := by
  induction L with
  | nil => rfl
  | cons x t ih =>
    cases x with
    | inl a => exact congrArg (Sum.inl a :: ·) ih
    | inr b => exact congrArg (Sum.inr b :: ·) ih

private lemma unsplitSumList_perm {α β : Type*} (hd : List α) (pairs : List (β × List α)) :
    (unsplitSumList hd pairs).Perm
      ((hd ++ pairs.flatMap Prod.snd).map Sum.inl ++ (pairs.map Prod.fst).map Sum.inr) := by
  unfold unsplitSumList; rw [List.map_append, List.append_assoc]
  refine List.Perm.append_left _ ?_
  induction pairs with
  | nil => simp
  | cons p tl ih =>
    simp only [List.flatMap_cons, List.cons_append, List.map_cons, List.map_append]
    have h := (ih.append_left (p.2.map Sum.inl)).cons (Sum.inr p.1)
    exact h.trans (by rw [← List.append_assoc]; exact List.perm_middle.symm)

private lemma card_starRayConfig (m n : ℕ) :
    Fintype.card (StarRayConfig (m + 1) n) = (n + m).factorial / m.factorial := by
  let toList : StarRayConfig (m + 1) n × Equiv.Perm (Fin m) → List (Fin n ⊕ Fin m) :=
    fun ⟨v, g⟩ ↦ unsplitSumList (v.1.rays 0) ((List.finRange m).map fun j ↦ (g j, v.1.rays j.succ))
  have hbase_nd : ((List.finRange n).map (Sum.inl (β := Fin m)) ++
      (List.finRange m).map Sum.inr).Nodup := by
    rw [List.nodup_append]
    refine ⟨(List.nodup_finRange n).map Sum.inl_injective,
      (List.nodup_finRange m).map Sum.inr_injective, fun x hx y hy ↦ ?_⟩
    rcases List.mem_map.mp hx with ⟨_, _, rfl⟩; rcases List.mem_map.mp hy with ⟨_, _, rfl⟩; simp
  have hbase_mem : ∀ z : Fin n ⊕ Fin m,
      z ∈ (List.finRange n).map Sum.inl ++ (List.finRange m).map Sum.inr := fun z ↦ by
    cases z with
    | inl a => exact List.mem_append_left _ (List.mem_map.mpr ⟨a, List.mem_finRange a, rfl⟩)
    | inr b => exact List.mem_append_right _ (List.mem_map.mpr ⟨b, List.mem_finRange b, rfl⟩)
  have htoList_perm : ∀ x, (toList x).Perm
      ((List.finRange n).map Sum.inl ++ (List.finRange m).map Sum.inr) := by
    rintro ⟨v, g⟩
    have hflat : v.1.rays 0 ++
        ((List.finRange m).map fun j ↦ (g j, v.1.rays j.succ)).flatMap Prod.snd =
        (List.finRange (m + 1)).flatMap v.1.rays := by
      rw [List.finRange_succ, List.flatMap_cons, List.flatMap_map, List.flatMap_map]
    have hfst : (((List.finRange m).map fun j ↦ (g j, v.1.rays j.succ)).map Prod.fst).Perm
        (List.finRange m) := by
      rw [List.map_map]
      exact (List.perm_ext_iff_of_nodup ((List.nodup_finRange m).map g.injective)
        (List.nodup_finRange m)).mpr fun j ↦
        ⟨fun _ ↦ List.mem_finRange j, fun _ ↦
          List.mem_map.mpr ⟨g⁻¹ j, List.mem_finRange _, g.apply_symm_apply j⟩⟩
    have hall : ((List.finRange (m + 1)).flatMap v.1.rays).Perm (List.finRange n) := by
      simpa only [StarConfigVertex.allList, v.2, Option.toList_none, List.nil_append] using
        v.1.allList_perm_finRange
    have hp := unsplitSumList_perm (v.1.rays 0)
      ((List.finRange m).map fun j ↦ (g j, v.1.rays j.succ))
    rw [hflat] at hp
    exact hp.trans ((hall.map Sum.inl).append (hfst.map Sum.inr))
  have htoList_len : ∀ x, (toList x).length = n + m := fun x ↦ by
    rw [(htoList_perm x).length_eq]; simp
  let f : StarRayConfig (m + 1) n × Equiv.Perm (Fin m) → (Fin (n + m) ≃ Fin n ⊕ Fin m) := fun x ↦
    Equiv.ofBijective (fun i : Fin (n + m) ↦ (toList x)[i.1]'(by rw [htoList_len]; exact i.2))
      ⟨fun i j hij ↦ by
        have hnd := (htoList_perm x).nodup_iff.mpr hbase_nd
        have hi : i.1 < (toList x).length := by rw [htoList_len]; exact i.2
        have hj : j.1 < (toList x).length := by rw [htoList_len]; exact j.2
        exact Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp hij),
       fun z ↦ by
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ((htoList_perm x).mem_iff.mpr (hbase_mem z))
        exact ⟨⟨i, by rw [← htoList_len x]; exact hi⟩, rfl⟩⟩
  have hbij : Function.Bijective f := by
    refine ⟨fun ⟨v₁, g₁⟩ ⟨v₂, g₂⟩ h ↦ ?_, fun e ↦ ?_⟩
    · have hL : toList (v₁, g₁) = toList (v₂, g₂) :=
        List.ext_getElem ((htoList_len (v₁, g₁)).trans (htoList_len (v₂, g₂)).symm)
          fun i hi1 _ ↦
            DFunLike.congr_fun h ⟨i, by rw [← htoList_len (v₁, g₁)]; exact hi1⟩
      have hsp := congrArg splitSumList hL
      simp only [toList, splitSumList_unsplitSumList] at hsp
      have hhd : v₁.1.rays 0 = v₂.1.rays 0 := congrArg Prod.fst hsp
      have hpairs := congrArg Prod.snd hsp
      have hpair_eq : ∀ j : Fin m, (g₁ j, v₁.1.rays j.succ) = (g₂ j, v₂.1.rays j.succ) := fun j ↦ by
        have := congrArg (fun l : List (Fin m × List (Fin n)) ↦ l[j.1]?) hpairs
        simpa using this
      refine Prod.ext (Subtype.ext <| StarConfigVertex.ext (v₁.2.trans v₂.2.symm) <|
        funext fun j ↦ Fin.cases hhd (fun i ↦ congrArg Prod.snd (hpair_eq i)) j)
        (Equiv.ext fun j ↦ congrArg Prod.fst (hpair_eq j))
    · let sp := splitSumList (List.ofFn e)
      have hLperm : (List.ofFn e).Perm
          ((List.finRange n).map Sum.inl ++ (List.finRange m).map Sum.inr) :=
        (List.perm_ext_iff_of_nodup (List.nodup_ofFn.mpr e.injective) hbase_nd).mpr fun z ↦
          ⟨fun _ ↦ hbase_mem z, fun _ ↦ List.mem_ofFn.mpr ⟨e.symm z, e.apply_symm_apply z⟩⟩
      have hsp_perm : ((sp.1 ++ sp.2.flatMap Prod.snd).map Sum.inl ++
          (sp.2.map Prod.fst).map Sum.inr).Perm
          ((List.finRange n).map Sum.inl ++ (List.finRange m).map Sum.inr) := by
        have h := unsplitSumList_perm sp.1 sp.2; rw [unsplitSumList_splitSumList] at h
        exact h.symm.trans hLperm
      have hsp_nd := hsp_perm.nodup_iff.mpr hbase_nd
      have hnd_a : (sp.1 ++ sp.2.flatMap Prod.snd).Nodup :=
        (List.nodup_append.mp hsp_nd).1.of_map Sum.inl
      have hnd_b : (sp.2.map Prod.fst).Nodup :=
        (List.nodup_append.mp hsp_nd).2.1.of_map Sum.inr
      have hmem_a : ∀ a : Fin n, a ∈ sp.1 ++ sp.2.flatMap Prod.snd := fun a ↦ by
        rcases List.mem_append.mp (hsp_perm.mem_iff.mpr (hbase_mem (Sum.inl a))) with h1 | h2
        · obtain ⟨a', ha', heq⟩ := List.mem_map.mp h1; exact Sum.inl.inj heq ▸ ha'
        · obtain ⟨_, _, heq⟩ := List.mem_map.mp h2; simp at heq
      have hmem_b : ∀ b : Fin m, b ∈ sp.2.map Prod.fst := fun b ↦ by
        rcases List.mem_append.mp (hsp_perm.mem_iff.mpr (hbase_mem (Sum.inr b))) with h1 | h2
        · obtain ⟨_, _, heq⟩ := List.mem_map.mp h1; simp at heq
        · obtain ⟨b', hb', heq⟩ := List.mem_map.mp h2; exact Sum.inr.inj heq ▸ hb'
      have hlen_b : sp.2.length = m := by
        have hp := (List.perm_ext_iff_of_nodup hnd_b (List.nodup_finRange m)).mpr fun b ↦
          ⟨fun _ ↦ List.mem_finRange b, fun _ ↦ hmem_b b⟩
        simpa using hp.length_eq
      let rays : Fin (m + 1) → List (Fin n) :=
        Fin.cases sp.1 (fun j : Fin m ↦ (sp.2[j.1]'(by omega)).2)
      have hflat : (List.finRange (m + 1)).flatMap rays = sp.1 ++ sp.2.flatMap Prod.snd := by
        rw [List.finRange_succ, List.flatMap_cons, List.flatMap_map]
        have hmap : sp.2 = (List.finRange m).map (fun j : Fin m ↦ sp.2[j.1]'(by omega)) :=
          List.ext_getElem (by simp [hlen_b]) fun i _ _ ↦ by simp
        congr 1
        conv_rhs => rw [hmap]
        rw [List.flatMap_map]; rfl
      let v : StarRayConfig (m + 1) n :=
        ⟨⟨none, rays, by simpa only [Option.toList_none, List.nil_append, hflat] using hnd_a,
          fun a ↦ by simpa only [Option.toList_none, List.nil_append, hflat] using hmem_a a⟩, rfl⟩
      let g : Equiv.Perm (Fin m) :=
        Equiv.ofBijective (fun j : Fin m ↦ (sp.2[j.1]'(by omega)).1)
          ⟨fun i j hij ↦ by
            have hget : (sp.2.map Prod.fst)[i.1]'(by simp [hlen_b]) =
                (sp.2.map Prod.fst)[j.1]'(by simp [hlen_b]) := by simpa using hij
            exact Fin.ext ((List.Nodup.getElem_inj_iff hnd_b).mp hget),
           fun b ↦ by
            obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem (hmem_b b)
            simp only [List.length_map] at hi; exact ⟨⟨i, by omega⟩, by simp⟩⟩
      refine ⟨(v, g), Equiv.ext fun i ↦ ?_⟩
      have hpairs : ((List.finRange m).map fun j ↦ (g j, v.1.rays j.succ)) = sp.2 :=
        List.ext_getElem (by simp [hlen_b]) fun a ha1 ha2 ↦ by
          rw [List.getElem_map, List.getElem_finRange]
          refine Prod.ext rfl ?_
          change (Fin.cases sp.1 (fun j : Fin m ↦ (sp.2[j.1]'(by omega)).2)
            (Fin.succ (⟨a, by omega⟩ : Fin m))) = (sp.2[a]'ha2).2
          rw [Fin.cases_succ]
      have htoList_eq : toList (v, g) = List.ofFn e := by
        change unsplitSumList sp.1 _ = _; rw [hpairs]; exact unsplitSumList_splitSumList _
      change (toList (v, g))[i.1]'_ = e i; simp [htoList_eq]
  have hcard := Fintype.card_congr (Equiv.ofBijective f hbij)
  rw [Fintype.card_prod, Fintype.card_perm, Fintype.card_fin] at hcard
  have hrhs : Fintype.card (Fin (n + m) ≃ Fin n ⊕ Fin m) = (n + m).factorial := by
    rw [Fintype.card_congr (Equiv.equivCongr (Equiv.refl _) finSumFinEquiv),
      Fintype.card_perm, Fintype.card_fin]
  rw [hrhs] at hcard
  exact Nat.eq_div_of_mul_eq_left (Nat.factorial_pos m).ne' hcard

private def starCenteredConfigEquiv (k n : ℕ) :
    Fin (n + 1) × StarRayConfig k n ≃ { v : StarConfigVertex k (n + 1) // v.center.isSome } := by
  let f : Fin (n + 1) × StarRayConfig k n → { v : StarConfigVertex k (n + 1) // v.center.isSome } :=
    fun ⟨p, w⟩ ↦
      ⟨⟨some p, fun j ↦ (w.1.rays j).map p.succAbove, by
        have hfm : (List.finRange k).flatMap (fun j ↦ (w.1.rays j).map p.succAbove) =
            ((List.finRange k).flatMap w.1.rays).map p.succAbove := by rw [List.map_flatMap]
        simp only [Option.toList_some, List.singleton_append, hfm, List.nodup_cons]
        refine ⟨fun hmem ↦ ?_, ?_⟩
        · obtain ⟨i, _, hi⟩ := List.mem_map.mp hmem; exact Fin.succAbove_ne p i hi
        · have hnd : ((List.finRange k).flatMap w.1.rays).Nodup := by
            simpa only [w.2, Option.toList_none, List.nil_append] using w.1.nodup_all
          exact hnd.map Fin.succAbove_right_injective,
        fun q ↦ by
          have hfm : (List.finRange k).flatMap (fun j ↦ (w.1.rays j).map p.succAbove) =
              ((List.finRange k).flatMap w.1.rays).map p.succAbove := by rw [List.map_flatMap]
          simp only [Option.toList_some, List.singleton_append, hfm, List.mem_cons]
          by_cases hqp : q = p
          · exact Or.inl hqp
          · obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hqp
            exact Or.inr (List.mem_map.mpr ⟨i, by
              simpa only [w.2, Option.toList_none, List.nil_append] using w.1.mem_all i,
              rfl⟩)⟩, rfl⟩
  refine Equiv.ofBijective f ⟨fun ⟨p₁, w₁⟩ ⟨p₂, w₂⟩ h ↦ ?_, fun ⟨v, hv⟩ ↦ ?_⟩
  · have hp : p₁ = p₂ := Option.some.inj (congrArg (fun x ↦ x.1.center) h)
    subst hp
    refine Prod.ext rfl (Subtype.ext <| StarConfigVertex.ext (w₁.2.trans w₂.2.symm) <|
      funext fun j ↦ List.map_injective_iff.mpr Fin.succAbove_right_injective
        (congrFun (congrArg (fun x ↦ x.1.rays) h) j))
  · let p := v.center.get hv
    have hp : v.center = some p := (Option.some_get hv).symm
    let rays : Fin k → List (Fin n) := fun j ↦
      (v.rays j).pmap (fun (q : Fin (n + 1)) (hq : q ≠ p) ↦
          Classical.choose (Fin.exists_succAbove_eq hq))
        (fun q hq hEq ↦ v.notMem_rays_of_center hp j (hEq ▸ hq))
    have hmap : ∀ j, (rays j).map p.succAbove = v.rays j := fun j ↦ by
      simp only [rays, List.map_pmap]
      have h1 : (fun q (hq : q ≠ p) ↦ p.succAbove (Classical.choose (Fin.exists_succAbove_eq hq))) =
          fun q _ ↦ q := funext fun q ↦ funext fun hq ↦
        Classical.choose_spec (Fin.exists_succAbove_eq hq)
      simp [h1]
    have hfm : ((List.finRange k).flatMap rays).map p.succAbove =
        (List.finRange k).flatMap v.rays := by
      rw [List.map_flatMap]; exact List.flatMap_congr fun j _ ↦ hmap j
    let w : StarRayConfig k n :=
      ⟨⟨none, rays, by
        have hnd : ((List.finRange k).flatMap v.rays).Nodup :=
          (List.nodup_append.mp v.nodup_all).2.1
        rw [← hfm] at hnd
        simpa only [Option.toList_none, List.nil_append] using hnd.of_map p.succAbove,
        fun i ↦ by
          have hmem := v.mem_all (p.succAbove i)
          simp only [hp, Option.toList_some, List.singleton_append, List.mem_cons,
            Fin.succAbove_ne p i, false_or, ← hfm, List.mem_map] at hmem
          obtain ⟨i', hi', heq⟩ := hmem
          simpa only [Option.toList_none, List.nil_append] using
            (Fin.succAbove_right_injective heq ▸ hi')⟩, rfl⟩
    exact ⟨(p, w), Subtype.ext <| StarConfigVertex.ext hp.symm (funext hmap)⟩

private def starConfigEdgeEquiv (k n : ℕ) :
    { u : StarConfigVertex k n // u.center.isSome } × Fin k ≃ (starConfigGraph k n).edgeSet := by
  let f : { u : StarConfigVertex k n // u.center.isSome } × Fin k → (starConfigGraph k n).edgeSet :=
    fun ⟨⟨u, hu⟩, j⟩ ↦
      ⟨s(u, u.pushCenter (u.center.get hu) (Option.some_get hu).symm j),
        Or.inl ⟨u.center.get hu, (Option.some_get hu).symm, j, rfl⟩⟩
  refine Equiv.ofBijective f ⟨fun ⟨⟨u₁, hu₁⟩, j₁⟩ ⟨⟨u₂, hu₂⟩, j₂⟩ h ↦ ?_, fun ⟨e, he⟩ ↦ ?_⟩
  · have hEq := congrArg Subtype.val h
    rw [Sym2.eq_iff] at hEq
    rcases hEq with ⟨rfl, hv⟩ | ⟨hbad, _⟩
    · have hj : j₁ = j₂ := by
        by_contra hne
        have hlen := congrArg (fun w : StarConfigVertex k n ↦ (w.rays j₁).length) hv
        simp [hne] at hlen
      subst hj; rfl
    · exfalso; have hc := congrArg StarConfigVertex.center hbad
      rcases Option.isSome_iff_exists.mp hu₁ with ⟨p₁, hp₁⟩; simp [hp₁] at hc
  · refine Sym2.inductionOn e (fun a b hab ↦ ?_) he
    have hadj : (starConfigGraph k n).Adj a b := hab
    rcases hadj with ⟨p, hp, j, rfl⟩ | ⟨p, hp, j, rfl⟩
    · have ha : a.center.isSome := by simp [hp]
      refine ⟨(⟨a, ha⟩, j), Subtype.ext <| congrArg (fun w ↦ s(a, w)) ?_⟩
      have hget : a.center.get ha = p := by simp [hp]
      exact StarConfigVertex.ext rfl (funext fun l ↦ by simp [hget])
    · have hb : b.center.isSome := by simp [hp]
      refine ⟨(⟨b, hb⟩, j), Subtype.ext ?_⟩
      change s(b, b.pushCenter (b.center.get hb) (Option.some_get hb).symm j) =
        s(b.pushCenter p hp j, b)
      rw [Sym2.eq_swap]
      refine congrArg (fun w ↦ s(w, b)) ?_
      have hget : b.center.get hb = p := by simp [hp]
      exact StarConfigVertex.ext rfl (funext fun l ↦ by simp [hget])

/-- Exact vertex count of `starConfigGraph k n` for `k ≥ 1` and `n ≥ 1`:
`|V(K_n(Γ_k))| = (2n + k - 1) * (n + k - 2)! / (k - 1)!`. -/
theorem card_starConfigVertex {k n : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n) :
    Fintype.card (StarConfigVertex k n) =
      (2 * n + k - 1) * ((n + k - 2).factorial / (k - 1).factorial) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  obtain ⟨n', rfl⟩ := Nat.exists_eq_add_of_le' hn
  let g : StarRayConfig (m + 1) (n' + 1) ⊕
      { v : StarConfigVertex (m + 1) (n' + 1) // v.center.isSome } →
      StarConfigVertex (m + 1) (n' + 1) := Sum.elim Subtype.val Subtype.val
  have hbij : Function.Bijective g :=
    ⟨fun x y h ↦ by
      rcases x with ⟨v₁, hv₁⟩ | ⟨v₁, hv₁⟩ <;> rcases y with ⟨v₂, hv₂⟩ | ⟨v₂, hv₂⟩
      · exact congrArg Sum.inl (Subtype.ext h)
      · exfalso; dsimp [g] at h; subst h; simp [hv₁] at hv₂
      · exfalso; dsimp [g] at h; subst h; simp [hv₂] at hv₁
      · exact congrArg Sum.inr (Subtype.ext h),
     fun v ↦ by
      cases hc : v.center with
      | none => exact ⟨Sum.inl ⟨v, hc⟩, rfl⟩
      | some p => exact ⟨Sum.inr ⟨v, by simp [hc]⟩, rfl⟩⟩
  rw [← Fintype.card_congr (Equiv.ofBijective g hbij), Fintype.card_sum,
    ← Fintype.card_congr (starCenteredConfigEquiv (m + 1) n'), Fintype.card_prod, Fintype.card_fin,
    card_starRayConfig m (n' + 1), card_starRayConfig m n']
  have hdvd : m.factorial ∣ (n' + m).factorial := Nat.factorial_dvd_factorial (Nat.le_add_left m n')
  have hfac : (n' + 1 + m).factorial / m.factorial =
      (n' + m + 1) * ((n' + m).factorial / m.factorial) := by
    rw [show n' + 1 + m = (n' + m) + 1 by omega, Nat.factorial_succ, Nat.mul_div_assoc _ hdvd]
  rw [hfac, show n' + 1 + (m + 1) - 2 = n' + m by omega, show m + 1 - 1 = m by omega,
    show 2 * (n' + 1) + (m + 1) - 1 = (n' + m + 1) + (n' + 1) by omega]; ring

/-- Exact edge count of `starConfigGraph k n` for `k ≥ 1` and `n ≥ 1`:
`|E(K_n(Γ_k))| = k * n * (n + k - 2)! / (k - 1)!`. -/
theorem card_starConfigGraph_edgeSet {k n : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n) :
    (starConfigGraph k n).edgeSet.ncard =
      k * n * ((n + k - 2).factorial / (k - 1).factorial) := by
  classical
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  obtain ⟨n', rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [Set.ncard_eq_toFinset_card', Set.toFinset_card,
    ← Fintype.card_congr (starConfigEdgeEquiv (m + 1) (n' + 1)), Fintype.card_prod,
    ← Fintype.card_congr (starCenteredConfigEquiv (m + 1) n'), Fintype.card_prod,
    Fintype.card_fin, Fintype.card_fin, card_starRayConfig m n',
    show n' + 1 + (m + 1) - 2 = n' + m by omega, show m + 1 - 1 = m by omega]; ring

/-- Ghrist's rank formula `Q = 1 + (nk - 2n - k + 1) * (n + k - 2)! / (k - 1)!` for the free
fundamental group `π₁(F_n(Γ_k))` and first Betti number `rk H₁(F_n(Γ_k); ℤ)` (with `0` at
`n = 0`). -/
def starConfigBettiOne (k n : ℕ) : ℕ :=
  if n = 0 then 0
  else ((1 : ℤ) + ((n : ℤ) * k - 2 * n - k + 1) *
    (((n + k - 2).factorial / (k - 1).factorial : ℕ) : ℤ)).toNat

/-- Integer identity matching Ghrist's exact formula for `starConfigBettiOne k n` when `k ≥ 3` and
`n ≥ 1`. -/
theorem starConfigBettiOne_int_eq {k n : ℕ} (hk : 3 ≤ k) (hn : 1 ≤ n) :
    (starConfigBettiOne k n : ℤ) =
      1 + ((n : ℤ) * k - 2 * n - k + 1) *
        (((n + k - 2).factorial / (k - 1).factorial : ℕ) : ℤ) := by
  unfold starConfigBettiOne
  rw [ite_eq_right_iff.mpr fun h ↦ (by omega : False).elim]
  refine Int.toNat_of_nonneg ?_
  by_cases hn1 : n = 1
  · subst hn1; rw [show 1 + k - 2 = k - 1 by omega, Nat.div_self (Nat.factorial_pos _)]
    push_cast; ring_nf; linarith
  · have hn2 : (2 : ℤ) ≤ n := by omega
    have hk3 : (3 : ℤ) ≤ k := by omega
    have hcoeff : 0 ≤ (n : ℤ) * k - 2 * n - k + 1 := by nlinarith
    have hfac : (0 : ℤ) ≤ (((n + k - 2).factorial / (k - 1).factorial : ℕ) : ℤ) := by positivity
    nlinarith

/-- For `k ≥ 3` and all `n : ℕ`, the graph Betti number `|E| + 1 - |V|` of `starConfigGraph k n`
equals `starConfigBettiOne k n`. -/
theorem starConfigGraph_bettiOne_eq {k : ℕ} (hk : 3 ≤ k) (n : ℕ) :
    (starConfigGraph k n).edgeSet.ncard + 1 - Nat.card (StarConfigVertex k n) =
      starConfigBettiOne k n := by
  by_cases hn : n = 0
  · subst hn
    have hflat0 : (List.finRange k).flatMap (fun _ : Fin k ↦ ([] : List (Fin 0))) = [] :=
      List.flatMap_eq_nil_iff.mpr fun _ _ ↦ rfl
    have huniq : Unique (StarConfigVertex k 0) :=
      { default := ⟨none, fun _ ↦ [], by simp [hflat0], fun p ↦ Fin.elim0 p⟩
        uniq := fun v ↦ StarConfigVertex.ext
          (by cases h : v.center with | none => rfl | some p => exact Fin.elim0 p)
          (funext fun j ↦ by cases h : v.rays j with | nil => rfl | cons p _ => exact Fin.elim0 p) }
    have hcardV : Nat.card (StarConfigVertex k 0) = 1 := Nat.card_unique
    have hcardE : (starConfigGraph k 0).edgeSet.ncard = 0 := by
      have hempty : (starConfigGraph k 0).edgeSet = ∅ := by
        ext e; simp only [Set.mem_empty_iff_false, iff_false]
        refine Sym2.inductionOn e fun a b hab ↦ ?_
        have hadj : (starConfigGraph k 0).Adj a b := hab
        exact hadj.ne (Subsingleton.elim a b)
      rw [hempty, Set.ncard_empty]
    rw [hcardE, hcardV]; simp [starConfigBettiOne]
  · have hn1 : 1 ≤ n := by omega
    have hk1 : 1 ≤ k := by omega
    rw [Nat.card_eq_fintype_card, card_starConfigVertex hk1 hn1,
      card_starConfigGraph_edgeSet hk1 hn1]
    set D := (n + k - 2).factorial / (k - 1).factorial
    have hge : (2 * n + k - 1) * D ≤ k * n * D + 1 := by
      have hcast : ((2 * n + k - 1 : ℕ) : ℤ) * (D : ℤ) ≤ (k : ℤ) * (n : ℤ) * (D : ℤ) + 1 := by
        have h1 : (starConfigBettiOne k n : ℤ) =
            1 + ((n : ℤ) * k - 2 * n - k + 1) * (D : ℤ) := starConfigBettiOne_int_eq hk hn1
        have hnn : (0 : ℤ) ≤ (starConfigBettiOne k n : ℤ) := Int.natCast_nonneg _
        have hsub : ((2 * n + k - 1 : ℕ) : ℤ) = 2 * (n : ℤ) + k - 1 := by omega
        rw [hsub]; nlinarith
      exact_mod_cast hcast
    zify [hge]; rw [starConfigBettiOne_int_eq hk hn1]
    have hsub : ((2 * n + k - 1 : ℕ) : ℤ) = 2 * (n : ℤ) + k - 1 := by omega
    rw [hsub]; ring

end CombinatorialComplex

end StarGraphConfig

end Papers.arxiv_2401_13821
