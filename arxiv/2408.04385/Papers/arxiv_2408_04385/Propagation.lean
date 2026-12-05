module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Simon Dima, Simon Fischer, Jobst Heitzig,
   Joss Oliver, "Non-maximizing policies that fulfill multi-criterion aspirations in
   expectation", arXiv:2408.04385 (v1), https://arxiv.org/abs/2408.04385, DOI:
   https://doi.org/10.1007/978-3-031-73903-3_8. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.PolyhedralBanach.Polytope
public import PaperLib.LinearAlgebra.AffineSpace.SimplexFace
public import Mathlib.LinearAlgebra.AffineSpace.Basis
public import Papers.arxiv_2408_04385.Bellman

import Mathlib.Analysis.Convex.Extreme
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.Topology.Order.Compact

/-!
# Vertex Centers, Nondegenerate Reference Simplices, Tracing Maps, and State Shrinking

Polytope vertex centers $C(\mathcal{E})$, homothety-translation closure for compact convex
polyhedra, nondegenerate reference simplices, affine tracing maps $\rho_{s,a,s'}$, and
action-to-state shifting and shrinking aspiration propagation (Equations 8–9), formalizing
Section 4.1 (lines 335–387, excluding Proposition 1) of Dima, Fischer, Heitzig, and Oliver
(`arXiv:2408.04385v1`) under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2408_04385.polytopeVertexCenter`, `polytopeVertexCenter_mem`,
  `polytopeVertexCenter_closedSimplex`, `isCompactPolyhedron_smul_sub_add`: extreme-point average
  $C(\mathcal{E})$, simplex centroid identity, and homothety preservation.
- `Papers.arxiv_2408_04385.IsNondegenerateRefTuple`, `refStateAffineSimplex`,
  `refActionAffineSimplex`, `refActionAffineBasis`, `tracingMap`,
  `pmfExpect_add_tracingMap_eq_self`: nondegenerate reference simplices and tracing maps
  $\rho_{s,a,s'}$.
- `Papers.arxiv_2408_04385.shiftedActionAspiration`, `pmfSetExpect_shiftedActionAspiration_eq`,
  `stateShrinkFactor`, `shrinkStateAspiration`, `pmfSetExpect_shrinkStateAspiration_subset`:
  action-to-state shifting and shrinking propagation.

## Source correspondence

`MAIN.tex` (`arXiv:2408.04385v1`, Section 4.1, lines 335–387):
- Vertex center $C(\mathcal{E})$ (line 372): `polytopeVertexCenter`, `polytopeVertexCenter_mem`,
  `closedSimplex_extremePoints`, `polytopeVertexCenter_closedSimplex`.
- Nondegenerate reference simplices & tracing maps $\rho_{s,a,s'}$ (lines 342–369):
  `IsNondegenerateRefTuple`, `refStateAffineSimplex`, `refActionAffineSimplex`,
  `refActionAffineBasis`, `tracingMap`, `tracingMap_unique`, `tracingMap_image_refActionSimplex`,
  `pmfExpect_add_tracingMap_eq_self`, `subset_pmfSetExpect_tracingMap_image`.
- Action-to-state shifting & shrinking, Equations (8)–(9) (lines 371–387):
  `shiftedActionAspiration`, `pmfSetExpect_shiftedActionAspiration_eq`, `stateShrinkFactor`,
  `isGreatest_stateShrinkFactor`, `shrinkStateAspiration`,
  `pmfSetExpect_shrinkStateAspiration_subset`.

## Formalization Notes

None in compiled theorems. On transitions `(s, a)` whose positive-probability successors all lie in
`E.termStates`, `markovActionVal (R i) f s a` is constant in `i`
(`markovActionVal_eq_of_forall_mem_termStates`), so `IsNondegenerateRefTuple` scopes
`markovActionVal` affine independence to non-terminating transitions
`∃ s', E.trans s a s' ≠ 0 ∧ s'.1 ∉ E.termStates` (where action-to-state propagation to
non-terminal successors occurs; purely terminating transitions have singleton `refActionSimplex`).
-/

public section

namespace Papers.arxiv_2408_04385

open Set
open scoped Pointwise

/-! ### Polytope Vertex Center and Homothety Closure -/

/-- Average $C(\mathcal{P})$ of the extreme points of a subset $\mathcal{P} \subseteq \mathbb{R}^d$
when its extreme-point set is finite, and $0$ otherwise. -/
noncomputable def polytopeVertexCenter {d : ℕ}
    (P : Set (EuclideanSpace ℝ (Fin d))) : EuclideanSpace ℝ (Fin d) := by
  classical
  exact if hfin : (P.extremePoints ℝ).Finite then hfin.toFinset.centroid ℝ id else 0

theorem polytopeVertexCenter_of_finite {d : ℕ} {P : Set (EuclideanSpace ℝ (Fin d))}
    (hfin : (P.extremePoints ℝ).Finite) :
    polytopeVertexCenter P = hfin.toFinset.centroid ℝ id := by
  simp [polytopeVertexCenter, hfin]

/-- For every compact convex polyhedron $\mathcal{P} \subseteq \mathbb{R}^d$, $C(\mathcal{P}) \in
\mathcal{P}$. -/
theorem polytopeVertexCenter_mem {d : ℕ} {P : Set (EuclideanSpace ℝ (Fin d))}
    (hP : Convex.IsCompactPolyhedron P) : polytopeVertexCenter P ∈ P := by
  obtain ⟨hne, hpoly⟩ := Convex.isCompactPolyhedron_iff_nonempty_and_isPolytope.mp hP
  have hfin : (P.extremePoints ℝ).Finite := hpoly.extremePoints_finite
  have hconv : P = convexHull ℝ (P.extremePoints ℝ) := hpoly.convexHull_extremePoints
  have hext_ne : (P.extremePoints ℝ).Nonempty := by
    by_contra hemp
    rw [not_nonempty_iff_eq_empty] at hemp
    have hce : convexHull ℝ (∅ : Set (EuclideanSpace ℝ (Fin d))) = ∅ := convexHull_empty (𝕜 := ℝ)
    rw [hemp, hce] at hconv
    exact hne.ne_empty hconv
  rw [polytopeVertexCenter_of_finite hfin]
  have hmem := Finset.centroid_mem_convexHull (R := ℝ) hfin.toFinset
    (hfin.toFinset_nonempty.mpr hext_ne)
  rw [hfin.coe_toFinset, ← hconv] at hmem
  exact hmem

/-- The extreme points of the closed simplex of a real $d$-simplex in $\mathbb{R}^d$ are its
vertices. -/
theorem closedSimplex_extremePoints {d : ℕ} (s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) :
    s.closedSimplex.extremePoints ℝ = Set.range s.points := by
  refine Subset.antisymm (s.closedSimplex_def ▸ extremePoints_convexHull_subset) ?_
  rintro _ ⟨i, rfl⟩
  rw [mem_extremePoints_iff_left]
  refine ⟨s.point_mem_closedSimplex i, fun x₁ hx₁ x₂ hx₂ ⟨a, b, ha, hb, hab, heq⟩ ↦ ?_⟩
  obtain ⟨α₁, hα₁0, hα₁1, rfl⟩ := s.mem_closedSimplex_iff.mp hx₁
  obtain ⟨α₂, hα₂0, hα₂1, rfl⟩ := s.mem_closedSimplex_iff.mp hx₂
  classical
  have hcomb : ∑ j : Fin (d + 1), (a * α₁ j + b * α₂ j) • s.points j =
      ∑ j : Fin (d + 1), (if j = i then (1 : ℝ) else 0) • s.points j := by
    simp only [add_smul, Finset.sum_add_distrib, mul_smul, ← Finset.smul_sum, heq]; simp
  have hsum_ab : ∑ j : Fin (d + 1), (a * α₁ j + b * α₂ j) = 1 := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hα₁1, hα₂1, mul_one, mul_one,
      hab]
  have hcoord := funext_iff.mp (s.barycentric_coords_injective hsum_ab (by simp) hcomb)
  have hzero : ∀ j : Fin (d + 1), j ≠ i → α₁ j = 0 := fun j hj ↦ by
    have hj0 := hcoord j; simp only [hj, ↓reduceIte] at hj0; nlinarith [hα₁0 j, hα₂0 j]
  have hi1 : α₁ i = 1 := by
    rw [Finset.sum_eq_single i (fun j _ hj ↦ hzero j hj) (by simp)] at hα₁1
    exact hα₁1
  rw [Finset.sum_eq_single i (fun j _ hj ↦ by simp [hzero j hj]) (by simp), hi1, one_smul]

/-- For every $d$-simplex $s$ in $\mathbb{R}^d$,
$C(s.\mathrm{closedSimplex}) = s.\mathrm{centroid}$. -/
theorem polytopeVertexCenter_closedSimplex {d : ℕ}
    (s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) :
    polytopeVertexCenter s.closedSimplex = s.centroid := by
  have hext := closedSimplex_extremePoints s
  have hfin : (s.closedSimplex.extremePoints ℝ).Finite := hext ▸ Set.finite_range s.points
  have htf : hfin.toFinset = Finset.univ.map ⟨s.points, s.independent.injective⟩ := by
    rw [← Finset.coe_inj, hfin.coe_toFinset, hext, Finset.coe_map, Finset.coe_univ]
    exact (Set.image_univ).symm
  rw [polytopeVertexCenter_of_finite hfin, htf, Finset.centroid_map]
  change Finset.univ.centroid ℝ s.points = s.centroid
  exact s.univ_centroid_eq

private lemma mem_smul_sub_add_iff {V : Type*} [AddCommGroup V] [Module ℝ V]
    {P : Set V} {r : ℝ} {e w y : V} :
    y ∈ r • (P - {e}) + {w} ↔ ∃ u ∈ P, r • (u - e) + w = y := by
  constructor
  · rintro ⟨_, ⟨_, ⟨u, hu, _, rfl, rfl⟩, rfl⟩, _, rfl, rfl⟩
    exact ⟨u, hu, rfl⟩
  · rintro ⟨u, hu, rfl⟩
    exact ⟨r • (u - e), ⟨u - e, ⟨u, hu, e, rfl, rfl⟩, rfl⟩, w, rfl, rfl⟩

private def homothetyTranslate {V : Type*} [AddCommGroup V] [Module ℝ V]
    (r : ℝ) (e w : V) : V →ᵃ[ℝ] V where
  toFun z := r • (z - e) + w
  linear := r • LinearMap.id
  map_vadd' p v := by
    simp only [vadd_eq_add, LinearMap.smul_apply, LinearMap.id_apply]
    rw [add_sub_assoc, smul_add]; abel

private lemma homothetyTranslate_image {V : Type*} [AddCommGroup V] [Module ℝ V]
    (P : Set V) (r : ℝ) (e w : V) :
    homothetyTranslate r e w '' P = r • (P - {e}) + {w} := by
  ext y; rw [mem_smul_sub_add_iff]; rfl

/-- Homothety and translation $r \cdot (\mathcal{P} - \{e\}) + \{w\}$ preserve compact convex
polyhedra for every $r \in \mathbb{R}$. -/
theorem isCompactPolyhedron_smul_sub_add {d : ℕ} {P : Set (EuclideanSpace ℝ (Fin d))}
    (hP : Convex.IsCompactPolyhedron P) (r : ℝ) (e w : EuclideanSpace ℝ (Fin d)) :
    Convex.IsCompactPolyhedron (r • (P - {e}) + {w}) := by
  classical
  obtain ⟨hne, S, rfl⟩ := Convex.isCompactPolyhedron_iff_nonempty_and_isPolytope.mp hP
  let φ := homothetyTranslate r e w
  rw [← homothetyTranslate_image]
  refine Convex.isCompactPolyhedron_iff_nonempty_and_isPolytope.mpr ⟨hne.image φ, S.image φ, ?_⟩
  rw [Finset.coe_image, ← φ.image_convexHull]

/-! ### Nondegenerate Reference Simplices and Tracing Maps -/

section TracingMaps

variable {S A : Type*} {E : Environment S A} {d : ℕ} [Finite S]

private lemma pmfExpect_finset_sum {α ι V : Type*} [Finite α] [NormedAddCommGroup V]
    [NormedSpace ℝ V] (p : PMF α) (t : Finset ι) (h : ι → α → V) :
    pmfExpect p (fun x ↦ ∑ i ∈ t, h i x) = ∑ i ∈ t, pmfExpect p (h i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | insert a t hat ih => simp_rw [Finset.sum_insert hat]; rw [pmfExpect_add, ih]

/-- On any `(s, a)` whose positive-probability successors all lie in `E.termStates`,
`markovActionVal π f s a` equals $\mathbb{E}_{s' \sim \mathcal{T}(s, a)}[f(s, a, s')]$. -/
theorem markovActionVal_eq_of_forall_mem_termStates (π : MarkovPolicy E) (f : EvalFn E d)
    (s : E.NonTerminal) (a : A)
    (hterm : ∀ s' : E.NonInitial, E.trans s a s' ≠ 0 → s'.1 ∈ E.termStates) :
    markovActionVal π f s a = pmfExpect (E.trans s a) (f s a) := by
  rw [markovActionVal_eq_expect]
  exact pmfExpect_congr_support fun s' hs' ↦ by
    rw [markovStateVal_of_mem_termStates π f (hterm s' hs'), add_zero]

/-- A tuple `R : Fin (d + 1) → MarkovPolicy E` of $d + 1$ memoryless reference policies is
nondegenerate if $V^{\pi_i}(s)$ are affinely independent at every non-terminal state $s$ and
$Q^{\pi_i}(s, a)$ are affinely independent at every $(s, a)$ admitting a non-terminal successor. -/
def IsNondegenerateRefTuple (R : Fin (d + 1) → MarkovPolicy E) (f : EvalFn E d) : Prop :=
  (∀ s : E.NonTerminal, AffineIndependent ℝ (fun i ↦ markovStateVal (R i) f s.1)) ∧
    ∀ (s : E.NonTerminal) (a : A),
      (∃ s' : E.NonInitial, E.trans s a s' ≠ 0 ∧ s'.1 ∉ E.termStates) →
        AffineIndependent ℝ (fun i ↦ markovActionVal (R i) f s a)

theorem isNondegenerateRefTuple_def (R : Fin (d + 1) → MarkovPolicy E) (f : EvalFn E d) :
    IsNondegenerateRefTuple R f =
      ((∀ s : E.NonTerminal, AffineIndependent ℝ (fun i ↦ markovStateVal (R i) f s.1)) ∧
        ∀ (s : E.NonTerminal) (a : A),
          (∃ s' : E.NonInitial, E.trans s a s' ≠ 0 ∧ s'.1 ∉ E.termStates) →
            AffineIndependent ℝ (fun i ↦ markovActionVal (R i) f s a)) := by
  rfl

@[simp]
theorem isNondegenerateRefTuple_iff {R : Fin (d + 1) → MarkovPolicy E} {f : EvalFn E d} :
    IsNondegenerateRefTuple R f ↔
      (∀ s : E.NonTerminal, AffineIndependent ℝ (fun i ↦ markovStateVal (R i) f s.1)) ∧
        ∀ (s : E.NonTerminal) (a : A),
          (∃ s' : E.NonInitial, E.trans s a s' ≠ 0 ∧ s'.1 ∉ E.termStates) →
            AffineIndependent ℝ (fun i ↦ markovActionVal (R i) f s a) := by
  rfl

/-- Affine $d$-simplex in $\mathbb{R}^d$ formed by affinely independent $V^{\pi_i}(s)$. -/
noncomputable def refStateAffineSimplex {R : Fin (d + 1) → MarkovPolicy E} {f : EvalFn E d}
    {s : S} (hV : AffineIndependent ℝ (fun i ↦ markovStateVal (R i) f s)) :
    Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d :=
  ⟨fun i ↦ markovStateVal (R i) f s, hV⟩

@[simp]
theorem refStateAffineSimplex_points {R : Fin (d + 1) → MarkovPolicy E} {f : EvalFn E d}
    {s : S} (hV : AffineIndependent ℝ (fun i ↦ markovStateVal (R i) f s)) (i : Fin (d + 1)) :
    (refStateAffineSimplex hV).points i = markovStateVal (R i) f s := by
  rfl

@[simp]
theorem refStateAffineSimplex_closedSimplex {R : Fin (d + 1) → MarkovPolicy E} {f : EvalFn E d}
    {s : S} (hV : AffineIndependent ℝ (fun i ↦ markovStateVal (R i) f s)) :
    (refStateAffineSimplex hV).closedSimplex = refStateSimplex R f s := by
  rw [Affine.Simplex.closedSimplex_def, refStateSimplex_def]; rfl

/-- Affine $d$-simplex in $\mathbb{R}^d$ formed by affinely independent $Q^{\pi_i}(s, a)$. -/
noncomputable def refActionAffineSimplex {R : Fin (d + 1) → MarkovPolicy E} {f : EvalFn E d}
    {s : E.NonTerminal} {a : A} (hQ : AffineIndependent ℝ (fun i ↦ markovActionVal (R i) f s a)) :
    Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d :=
  ⟨fun i ↦ markovActionVal (R i) f s a, hQ⟩

@[simp]
theorem refActionAffineSimplex_points {R : Fin (d + 1) → MarkovPolicy E} {f : EvalFn E d}
    {s : E.NonTerminal} {a : A} (hQ : AffineIndependent ℝ (fun i ↦ markovActionVal (R i) f s a))
    (i : Fin (d + 1)) : (refActionAffineSimplex hQ).points i = markovActionVal (R i) f s a := by
  rfl

@[simp]
theorem refActionAffineSimplex_closedSimplex {R : Fin (d + 1) → MarkovPolicy E} {f : EvalFn E d}
    {s : E.NonTerminal} {a : A} (hQ : AffineIndependent ℝ (fun i ↦ markovActionVal (R i) f s a)) :
    (refActionAffineSimplex hQ).closedSimplex = refActionSimplex R f s a := by
  rw [Affine.Simplex.closedSimplex_def, refActionSimplex_def]; rfl

/-- Affine basis of $\mathbb{R}^d$ formed by affinely independent action vertices
$Q^{\pi_i}(s, a)$. -/
noncomputable def refActionAffineBasis {R : Fin (d + 1) → MarkovPolicy E} {f : EvalFn E d}
    {s : E.NonTerminal} {a : A} (hQ : AffineIndependent ℝ (fun i ↦ markovActionVal (R i) f s a)) :
    AffineBasis (Fin (d + 1)) ℝ (EuclideanSpace ℝ (Fin d)) :=
  ⟨fun i ↦ markovActionVal (R i) f s a, hQ,
    hQ.affineSpan_eq_top_iff_card_eq_finrank_add_one.mpr (by simp [finrank_euclideanSpace])⟩

@[simp]
theorem refActionAffineBasis_apply {R : Fin (d + 1) → MarkovPolicy E} {f : EvalFn E d}
    {s : E.NonTerminal} {a : A} (hQ : AffineIndependent ℝ (fun i ↦ markovActionVal (R i) f s a))
    (i : Fin (d + 1)) : refActionAffineBasis hQ i = markovActionVal (R i) f s a := by
  rfl

/-- Affine tracing map $\rho_{s,a,s'} : \mathbb{R}^d \to^{\mathrm{aff}} \mathbb{R}^d$ sending
$Q^{\pi_i}(s, a) \mapsto V^{\pi_i}(s')$ for any state $s' \in \mathcal{S}$. -/
noncomputable def tracingMap {R : Fin (d + 1) → MarkovPolicy E} {f : EvalFn E d}
    {s : E.NonTerminal} {a : A} (hQ : AffineIndependent ℝ (fun i ↦ markovActionVal (R i) f s a))
    (s' : S) : EuclideanSpace ℝ (Fin d) →ᵃ[ℝ] EuclideanSpace ℝ (Fin d) :=
  (Fintype.linearCombination ℝ (fun i ↦ markovStateVal (R i) f s')).toAffineMap.comp
    (refActionAffineBasis hQ).coords

theorem tracingMap_def {R : Fin (d + 1) → MarkovPolicy E} {f : EvalFn E d} {s : E.NonTerminal}
    {a : A} (hQ : AffineIndependent ℝ (fun i ↦ markovActionVal (R i) f s a)) (s' : S) :
    tracingMap hQ s' =
      (Fintype.linearCombination ℝ (fun i ↦ markovStateVal (R i) f s')).toAffineMap.comp
        (refActionAffineBasis hQ).coords := by
  rfl

/-- Barycentric expansion of `tracingMap` with respect to `refActionAffineBasis`. -/
theorem tracingMap_eq_sum_coord {R : Fin (d + 1) → MarkovPolicy E} {f : EvalFn E d}
    {s : E.NonTerminal} {a : A} (hQ : AffineIndependent ℝ (fun i ↦ markovActionVal (R i) f s a))
    (s' : S) (e : EuclideanSpace ℝ (Fin d)) :
    tracingMap hQ s' e =
      ∑ i : Fin (d + 1), (refActionAffineBasis hQ).coord i e • markovStateVal (R i) f s' := by
  simp [tracingMap, Fintype.linearCombination_apply]

theorem tracingMap_markovActionVal {R : Fin (d + 1) → MarkovPolicy E} {f : EvalFn E d}
    {s : E.NonTerminal} {a : A} (hQ : AffineIndependent ℝ (fun i ↦ markovActionVal (R i) f s a))
    (s' : S) (i : Fin (d + 1)) :
    tracingMap hQ s' (markovActionVal (R i) f s a) = markovStateVal (R i) f s' := by
  rw [tracingMap_eq_sum_coord, ← refActionAffineBasis_apply hQ i]
  simp_rw [(refActionAffineBasis hQ).coord_apply, ite_smul, one_smul, zero_smul]
  simp

/-- Uniqueness of `tracingMap hQ s'` among affine maps sending
$Q^{\pi_i}(s, a) \mapsto V^{\pi_i}(s')$. -/
theorem tracingMap_unique {R : Fin (d + 1) → MarkovPolicy E} {f : EvalFn E d} {s : E.NonTerminal}
    {a : A} (hQ : AffineIndependent ℝ (fun i ↦ markovActionVal (R i) f s a)) (s' : S)
    (ρ : EuclideanSpace ℝ (Fin d) →ᵃ[ℝ] EuclideanSpace ℝ (Fin d))
    (hρ : ∀ i : Fin (d + 1), ρ (markovActionVal (R i) f s a) = markovStateVal (R i) f s') :
    ρ = tracingMap hQ s' := by
  set b := refActionAffineBasis hQ
  refine AffineMap.ext fun e ↦ ?_
  have hw : ∑ i : Fin (d + 1), b.coord i e = 1 := b.sum_coord_apply_eq_one e
  conv_lhs => rw [← b.affineCombination_coord_eq_self e]
  conv_rhs => rw [← b.affineCombination_coord_eq_self e]
  rw [Finset.univ.map_affineCombination b _ hw, Finset.univ.map_affineCombination b _ hw,
    Finset.affineCombination_eq_linear_combination _ _ _ hw,
    Finset.affineCombination_eq_linear_combination _ _ _ hw]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [Function.comp_def, b, refActionAffineBasis_apply, hρ, tracingMap_markovActionVal]

/-- Image identity $\rho_{s,a,s'}(\mathcal{Q}^{\mathcal{R}}(s, a)) =
\mathcal{V}^{\mathcal{R}}(s')$. -/
theorem tracingMap_image_refActionSimplex {R : Fin (d + 1) → MarkovPolicy E} {f : EvalFn E d}
    {s : E.NonTerminal} {a : A} (hQ : AffineIndependent ℝ (fun i ↦ markovActionVal (R i) f s a))
    (s' : S) : tracingMap hQ s' '' refActionSimplex R f s a = refStateSimplex R f s' := by
  rw [refActionSimplex_def, refStateSimplex_def, (tracingMap hQ s').image_convexHull]
  congr 1; ext y
  simp only [mem_image, mem_range, exists_exists_eq_and, tracingMap_markovActionVal]

theorem tracingMap_mem_refStateSimplex {R : Fin (d + 1) → MarkovPolicy E} {f : EvalFn E d}
    {s : E.NonTerminal} {a : A} (hQ : AffineIndependent ℝ (fun i ↦ markovActionVal (R i) f s a))
    (s' : S) {e : EuclideanSpace ℝ (Fin d)} (he : e ∈ refActionSimplex R f s a) :
    tracingMap hQ s' e ∈ refStateSimplex R f s' :=
  tracingMap_image_refActionSimplex hQ s' ▸ mem_image_of_mem _ he

/-- Bellman consistency: $\mathbb{E}_{s' \sim \mathcal{T}(s, a)}[f(s, a, s') +
\rho_{s,a,s'}(e)] = e$ for every $e \in \mathbb{R}^d$. -/
theorem pmfExpect_add_tracingMap_eq_self {R : Fin (d + 1) → MarkovPolicy E} {f : EvalFn E d}
    {s : E.NonTerminal} {a : A} (hQ : AffineIndependent ℝ (fun i ↦ markovActionVal (R i) f s a))
    (e : EuclideanSpace ℝ (Fin d)) :
    pmfExpect (E.trans s a) (fun s' ↦ f s a s' + tracingMap hQ s'.1 e) = e := by
  set b := refActionAffineBasis hQ
  have hsum1 : ∑ i : Fin (d + 1), (refActionAffineBasis hQ).coord i e = 1 :=
    b.sum_coord_apply_eq_one e
  have hpt : ∀ s' : E.NonInitial, f s a s' + tracingMap hQ s'.1 e =
      ∑ i : Fin (d + 1), (refActionAffineBasis hQ).coord i e •
        (f s a s' + markovStateVal (R i) f s'.1) := fun s' ↦ by
    rw [tracingMap_eq_sum_coord]
    simp_rw [smul_add, Finset.sum_add_distrib, ← Finset.sum_smul, hsum1, one_smul]
  simp_rw [hpt]
  rw [pmfExpect_finset_sum]
  simp_rw [pmfExpect_smul, ← markovActionVal_eq_expect]
  exact b.linear_combination_coord_eq_self e

/-- Direct tracing-image inclusion $\mathcal{E}_a \subseteq
\mathbb{E}_{s' \sim \mathcal{T}(s, a)}[\{f(s, a, s')\} + \rho_{s,a,s'}(\mathcal{E}_a)]$. -/
theorem subset_pmfSetExpect_tracingMap_image {R : Fin (d + 1) → MarkovPolicy E} {f : EvalFn E d}
    {s : E.NonTerminal} {a : A} (hQ : AffineIndependent ℝ (fun i ↦ markovActionVal (R i) f s a))
    (E_a : Set (EuclideanSpace ℝ (Fin d))) :
    E_a ⊆ pmfSetExpect (E.trans s a) (fun s' ↦ {f s a s'} + tracingMap hQ s'.1 '' E_a) := by
  intro e he
  rw [mem_pmfSetExpect_iff]
  exact ⟨fun s' ↦ f s a s' + tracingMap hQ s'.1 e,
    fun s' _ ↦ add_mem_add (mem_singleton _) (mem_image_of_mem _ he),
    pmfExpect_add_tracingMap_eq_self hQ e⟩

end TracingMaps

/-! ### Action-to-State Shifting and Shrinking Propagation -/

section ActionToState

variable {S A : Type*} {E : Environment S A} {d : ℕ} [Finite S]

private lemma pmfSetExpect_singleton_add {α V : Type*} [Finite α] [NormedAddCommGroup V]
    [NormedSpace ℝ V] (p : PMF α) (c : α → V) (Y : α → Set V) :
    pmfSetExpect p (fun x ↦ {c x} + Y x) = {pmfExpect p c} + pmfSetExpect p Y := by
  ext v
  simp only [mem_pmfSetExpect_iff, mem_add, mem_singleton_iff]
  constructor
  · rintro ⟨g, hg, rfl⟩
    refine ⟨pmfExpect p c, rfl, pmfExpect p (fun x ↦ g x - c x),
      ⟨fun x ↦ g x - c x, fun x hx ↦ ?_, rfl⟩, ?_⟩
    · obtain ⟨_, hc, y, hy, heq⟩ := hg x hx
      dsimp only; rw [← heq, hc]; simpa using hy
    · rw [← pmfExpect_add]; exact pmfExpect_congr_support fun x _ ↦ by abel
  · rintro ⟨_, rfl, _, ⟨h, hh, rfl⟩, rfl⟩
    exact ⟨fun x ↦ c x + h x, fun x hx ↦ add_mem_add (mem_singleton _) (hh x hx),
      pmfExpect_add p c h⟩

/-- Shifted copy $\mathcal{X}_{s'} = \mathcal{E}_a - \{e\} + \{\rho_{s,a,s'}(e)\}$ of an action
aspiration $\mathcal{E}_a$ anchored at $e \in \mathbb{R}^d$. -/
noncomputable def shiftedActionAspiration {R : Fin (d + 1) → MarkovPolicy E} {f : EvalFn E d}
    {s : E.NonTerminal} {a : A} (hQ : AffineIndependent ℝ (fun i ↦ markovActionVal (R i) f s a))
    (E_a : Set (EuclideanSpace ℝ (Fin d))) (e : EuclideanSpace ℝ (Fin d)) (s' : S) :
    Set (EuclideanSpace ℝ (Fin d)) :=
  E_a - {e} + {tracingMap hQ s' e}

theorem shiftedActionAspiration_def {R : Fin (d + 1) → MarkovPolicy E} {f : EvalFn E d}
    {s : E.NonTerminal} {a : A} (hQ : AffineIndependent ℝ (fun i ↦ markovActionVal (R i) f s a))
    (E_a : Set (EuclideanSpace ℝ (Fin d))) (e : EuclideanSpace ℝ (Fin d)) (s' : S) :
    shiftedActionAspiration hQ E_a e s' = E_a - {e} + {tracingMap hQ s' e} := by
  rfl

/-- For any nonempty convex set $\mathcal{E}_a \subseteq \mathbb{R}^d$ and $e \in \mathbb{R}^d$,
$\mathbb{E}_{s' \sim \mathcal{T}(s, a)}[\{f(s, a, s')\} + \mathcal{X}_{s'}] = \mathcal{E}_a$. -/
theorem pmfSetExpect_shiftedActionAspiration_eq {R : Fin (d + 1) → MarkovPolicy E}
    {f : EvalFn E d} {s : E.NonTerminal} {a : A}
    (hQ : AffineIndependent ℝ (fun i ↦ markovActionVal (R i) f s a))
    {E_a : Set (EuclideanSpace ℝ (Fin d))} (hconv : Convex ℝ E_a) (hne : E_a.Nonempty)
    (e : EuclideanSpace ℝ (Fin d)) :
    pmfSetExpect (E.trans s a)
      (fun s' ↦ {f s a s'} + shiftedActionAspiration hQ E_a e s'.1) = E_a := by
  have hset : ∀ s' : E.NonInitial,
      {f s a s'} + shiftedActionAspiration hQ E_a e s'.1 =
        {f s a s' + tracingMap hQ s'.1 e - e} + E_a := fun s' ↦ by
    ext v
    simp only [shiftedActionAspiration, mem_add, mem_sub, mem_singleton_iff]
    refine ⟨?_, ?_⟩
    · rintro ⟨_, rfl, _, ⟨_, ⟨u, hu, e', he', rfl⟩, w', hw', rfl⟩, rfl⟩
      exact ⟨f s a s' + tracingMap hQ s'.1 e - e, rfl, u, hu, by rw [he', hw']; abel⟩
    · rintro ⟨_, rfl, u, hu, rfl⟩
      exact ⟨f s a s', rfl, u - e + tracingMap hQ s'.1 e,
        ⟨u - e, ⟨u, hu, e, rfl, rfl⟩, tracingMap hQ s'.1 e, rfl, rfl⟩, by abel⟩
  simp_rw [hset]
  rw [pmfSetExpect_singleton_add, pmfSetExpect_const_of_convex (E.trans s a) hconv hne]
  have hexp : pmfExpect (E.trans s a) (fun s' ↦ f s a s' + tracingMap hQ s'.1 e - e) = 0 := by
    simp_rw [sub_eq_add_neg]
    rw [pmfExpect_add, pmfExpect_add_tracingMap_eq_self, pmfExpect_const, add_neg_cancel]
  rw [hexp, singleton_zero, zero_add]

/-- Maximal shrinking factor $r_{s'} \in [0, 1]$ fitting
$r_{s'} \cdot (\mathcal{E}_a - \{e\}) + \{\rho_{s,a,s'}(e)\}$ into
$\mathcal{V}^{\mathcal{R}}(s')$. -/
noncomputable def stateShrinkFactor {R : Fin (d + 1) → MarkovPolicy E} {f : EvalFn E d}
    {s : E.NonTerminal} {a : A} (hQ : AffineIndependent ℝ (fun i ↦ markovActionVal (R i) f s a))
    (E_a : Set (EuclideanSpace ℝ (Fin d))) (e : EuclideanSpace ℝ (Fin d)) (s' : S) : ℝ :=
  sSup {r ∈ Set.Icc (0 : ℝ) 1 |
    r • (E_a - {e}) + {tracingMap hQ s' e} ⊆ refStateSimplex R f s'}

theorem stateShrinkFactor_def {R : Fin (d + 1) → MarkovPolicy E} {f : EvalFn E d}
    {s : E.NonTerminal} {a : A} (hQ : AffineIndependent ℝ (fun i ↦ markovActionVal (R i) f s a))
    (E_a : Set (EuclideanSpace ℝ (Fin d))) (e : EuclideanSpace ℝ (Fin d)) (s' : S) :
    stateShrinkFactor hQ E_a e s' =
      sSup {r ∈ Set.Icc (0 : ℝ) 1 |
        r • (E_a - {e}) + {tracingMap hQ s' e} ⊆ refStateSimplex R f s'} := by
  rfl

/-- Propagated successor state aspiration
$\mathcal{E}_{s'} = r_{s'} \cdot (\mathcal{E}_a - \{e\}) + \{\rho_{s,a,s'}(e)\}$. -/
noncomputable def shrinkStateAspiration {R : Fin (d + 1) → MarkovPolicy E} {f : EvalFn E d}
    {s : E.NonTerminal} {a : A} (hQ : AffineIndependent ℝ (fun i ↦ markovActionVal (R i) f s a))
    (E_a : Set (EuclideanSpace ℝ (Fin d))) (e : EuclideanSpace ℝ (Fin d)) (s' : S) :
    Set (EuclideanSpace ℝ (Fin d)) :=
  stateShrinkFactor hQ E_a e s' • (E_a - {e}) + {tracingMap hQ s' e}

theorem shrinkStateAspiration_def {R : Fin (d + 1) → MarkovPolicy E} {f : EvalFn E d}
    {s : E.NonTerminal} {a : A} (hQ : AffineIndependent ℝ (fun i ↦ markovActionVal (R i) f s a))
    (E_a : Set (EuclideanSpace ℝ (Fin d))) (e : EuclideanSpace ℝ (Fin d)) (s' : S) :
    shrinkStateAspiration hQ E_a e s' =
      stateShrinkFactor hQ E_a e s' • (E_a - {e}) + {tracingMap hQ s' e} := by
  rfl

/-- When $e \in \mathcal{E}_a \subseteq \mathcal{Q}^{\mathcal{R}}(s, a)$, `stateShrinkFactor`
attains the maximum of the feasible shrinking set in $[0, 1]$. -/
theorem isGreatest_stateShrinkFactor {R : Fin (d + 1) → MarkovPolicy E} {f : EvalFn E d}
    {s : E.NonTerminal} {a : A} (hQ : AffineIndependent ℝ (fun i ↦ markovActionVal (R i) f s a))
    {E_a : Set (EuclideanSpace ℝ (Fin d))} {e : EuclideanSpace ℝ (Fin d)}
    (he : e ∈ E_a) (hsub : E_a ⊆ refActionSimplex R f s a) (s' : S) :
    IsGreatest {r ∈ Set.Icc (0 : ℝ) 1 |
      r • (E_a - {e}) + {tracingMap hQ s' e} ⊆ refStateSimplex R f s'}
      (stateShrinkFactor hQ E_a e s') := by
  let K := {r ∈ Set.Icc (0 : ℝ) 1 |
    r • (E_a - {e}) + {tracingMap hQ s' e} ⊆ refStateSimplex R f s'}
  have hKne : K.Nonempty := by
    refine ⟨0, ⟨le_rfl, zero_le_one⟩, fun y hy ↦ ?_⟩
    obtain ⟨u, _, rfl⟩ := mem_smul_sub_add_iff.mp hy
    simpa using tracingMap_mem_refStateSimplex hQ s' (hsub he)
  have hKeq : K = Set.Icc (0 : ℝ) 1 ∩
      ⋂ u ∈ E_a, (fun r : ℝ ↦ r • (u - e) + tracingMap hQ s' e) ⁻¹' refStateSimplex R f s' := by
    ext r; simp only [K, mem_ofPred_eq, mem_inter_iff, mem_iInter, mem_preimage]
    refine and_congr_right fun _ ↦ ⟨fun h u hu ↦ h (mem_smul_sub_add_iff.mpr ⟨u, hu, rfl⟩),
      fun h y hy ↦ ?_⟩
    obtain ⟨u, hu, rfl⟩ := mem_smul_sub_add_iff.mp hy; exact h u hu
  have hKcomp : IsCompact K := hKeq ▸ isCompact_Icc.inter_right (isClosed_biInter fun u _ ↦
    (isCompact_refStateSimplex R f s').isClosed.preimage (by fun_prop))
  exact hKcomp.isGreatest_sSup hKne

theorem stateShrinkFactor_mem_Icc {R : Fin (d + 1) → MarkovPolicy E} {f : EvalFn E d}
    {s : E.NonTerminal} {a : A} (hQ : AffineIndependent ℝ (fun i ↦ markovActionVal (R i) f s a))
    {E_a : Set (EuclideanSpace ℝ (Fin d))} {e : EuclideanSpace ℝ (Fin d)}
    (he : e ∈ E_a) (hsub : E_a ⊆ refActionSimplex R f s a) (s' : S) :
    stateShrinkFactor hQ E_a e s' ∈ Set.Icc (0 : ℝ) 1 :=
  (isGreatest_stateShrinkFactor hQ he hsub s').1.1

theorem tracingMap_mem_shrinkStateAspiration {R : Fin (d + 1) → MarkovPolicy E} {f : EvalFn E d}
    {s : E.NonTerminal} {a : A} (hQ : AffineIndependent ℝ (fun i ↦ markovActionVal (R i) f s a))
    {E_a : Set (EuclideanSpace ℝ (Fin d))} {e : EuclideanSpace ℝ (Fin d)}
    (he : e ∈ E_a) (s' : S) : tracingMap hQ s' e ∈ shrinkStateAspiration hQ E_a e s' :=
  mem_smul_sub_add_iff.mpr ⟨e, he, by simp⟩

theorem shrinkStateAspiration_nonempty {R : Fin (d + 1) → MarkovPolicy E} {f : EvalFn E d}
    {s : E.NonTerminal} {a : A} (hQ : AffineIndependent ℝ (fun i ↦ markovActionVal (R i) f s a))
    {E_a : Set (EuclideanSpace ℝ (Fin d))} {e : EuclideanSpace ℝ (Fin d)}
    (he : e ∈ E_a) (s' : S) : (shrinkStateAspiration hQ E_a e s').Nonempty :=
  ⟨tracingMap hQ s' e, tracingMap_mem_shrinkStateAspiration hQ he s'⟩

theorem convex_shrinkStateAspiration {R : Fin (d + 1) → MarkovPolicy E} {f : EvalFn E d}
    {s : E.NonTerminal} {a : A} (hQ : AffineIndependent ℝ (fun i ↦ markovActionVal (R i) f s a))
    {E_a : Set (EuclideanSpace ℝ (Fin d))} (hconv : Convex ℝ E_a)
    (e : EuclideanSpace ℝ (Fin d)) (s' : S) : Convex ℝ (shrinkStateAspiration hQ E_a e s') :=
  ((hconv.sub (convex_singleton e)).smul _).add (convex_singleton _)

theorem isCompact_shrinkStateAspiration {R : Fin (d + 1) → MarkovPolicy E} {f : EvalFn E d}
    {s : E.NonTerminal} {a : A} (hQ : AffineIndependent ℝ (fun i ↦ markovActionVal (R i) f s a))
    {E_a : Set (EuclideanSpace ℝ (Fin d))} (hcomp : IsCompact E_a)
    (e : EuclideanSpace ℝ (Fin d)) (s' : S) : IsCompact (shrinkStateAspiration hQ E_a e s') := by
  rw [shrinkStateAspiration_def, ← homothetyTranslate_image]
  exact hcomp.image (by unfold homothetyTranslate; dsimp; fun_prop)

theorem isCompactPolyhedron_shrinkStateAspiration {R : Fin (d + 1) → MarkovPolicy E}
    {f : EvalFn E d} {s : E.NonTerminal} {a : A}
    (hQ : AffineIndependent ℝ (fun i ↦ markovActionVal (R i) f s a))
    {E_a : Set (EuclideanSpace ℝ (Fin d))} (hP : Convex.IsCompactPolyhedron E_a)
    (e : EuclideanSpace ℝ (Fin d)) (s' : S) :
    Convex.IsCompactPolyhedron (shrinkStateAspiration hQ E_a e s') :=
  isCompactPolyhedron_smul_sub_add hP _ e (tracingMap hQ s' e)

theorem shrinkStateAspiration_subset_refStateSimplex {R : Fin (d + 1) → MarkovPolicy E}
    {f : EvalFn E d} {s : E.NonTerminal} {a : A}
    (hQ : AffineIndependent ℝ (fun i ↦ markovActionVal (R i) f s a))
    {E_a : Set (EuclideanSpace ℝ (Fin d))} {e : EuclideanSpace ℝ (Fin d)}
    (he : e ∈ E_a) (hsub : E_a ⊆ refActionSimplex R f s a) (s' : S) :
    shrinkStateAspiration hQ E_a e s' ⊆ refStateSimplex R f s' :=
  (isGreatest_stateShrinkFactor hQ he hsub s').1.2

/-- Shrunk action-to-state propagation satisfies
$\mathbb{E}_{s' \sim \mathcal{T}(s, a)}[\{f(s, a, s')\} + \mathcal{E}_{s'}] \subseteq
\mathcal{E}_a$. -/
theorem pmfSetExpect_shrinkStateAspiration_subset {R : Fin (d + 1) → MarkovPolicy E}
    {f : EvalFn E d} {s : E.NonTerminal} {a : A}
    (hQ : AffineIndependent ℝ (fun i ↦ markovActionVal (R i) f s a))
    {E_a : Set (EuclideanSpace ℝ (Fin d))} {e : EuclideanSpace ℝ (Fin d)}
    (hconv : Convex ℝ E_a) (he : e ∈ E_a) (hsub : E_a ⊆ refActionSimplex R f s a) :
    pmfSetExpect (E.trans s a)
      (fun s' ↦ {f s a s'} + shrinkStateAspiration hQ E_a e s'.1) ⊆ E_a := by
  refine Subset.trans ?_ (pmfSetExpect_shiftedActionAspiration_eq hQ hconv ⟨e, he⟩ e).subset
  refine pmfSetExpect_mono fun s' _ ↦ add_subset_add_left fun y hy ↦ ?_
  obtain ⟨u, hu, rfl⟩ := mem_smul_sub_add_iff.mp hy
  obtain ⟨hr0, hr1⟩ := stateShrinkFactor_mem_Icc hQ he hsub s'.1
  set r := stateShrinkFactor hQ E_a e s'.1
  have hmem : (1 - r) • e + r • u ∈ E_a := hconv he hu (sub_nonneg.mpr hr1) hr0 (sub_add_cancel 1 r)
  refine ⟨(1 - r) • e + r • u - e, ⟨(1 - r) • e + r • u, hmem, e, rfl, rfl⟩, _, rfl, ?_⟩
  simp only [sub_smul, one_smul, smul_sub]; abel

end ActionToState

end Papers.arxiv_2408_04385
