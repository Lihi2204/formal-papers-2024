module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vadim Gorin, Richard Kenyon, "Six-vertex
   model with rare corners and random restricted permutations", arXiv:2408.14446,
   https://arxiv.org/abs/2408.14446. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_14446.HeightFun

/-!
# Six-Vertex Model with Rare Corners and Restricted Permutation Setup

This module formalizes in Lean with standard axioms Sections 2.1–2.2 (`Problem setup`) of
Gorin–Kenyon (`arXiv:2408.14446`):

1. **Convex array examples, four-corner Young complements, and unrestricted Mallows partition
   function**: `IsFourCornerYoungComplement`, `perm312Array` (counterexample to Remark 2.2),
   `exampleConvexArray3x3`, `exampleNonConvexArray3x3` (Example 2.3), and
   `mallowsPartitionFun_all_true` (Remark 2.10).
2. **Six-vertex model on `Ω^{X,Y,I}` and rare-corner (`c → 0⁺`) degeneration**:
   `SixVertexType` with Figure 1 edge occupancies and ice-rule conservation law,
   `SixVertexConfig`, general and symmetric Boltzmann weights (`eq_6v_weight_general`), minimum
   corner bound `N ≤ typeCount .type5 + typeCount .type6` on convex arrays,
   `DegenerateSixVertexConfig` with unique `.type5` per row and column, and convergence of
   symmetric six-vertex probabilities to degenerate weights as `c → 0⁺`
   (`tendsto_sixVertexProb_degenerate`).

Section 2.3 (`Theorem_correspondence` and `Proposition_Height_to_Permuton`) is proved in
`Papers.arxiv_2408_14446.Correspondence`.

## Main declarations

* `Papers.arxiv_2408_14446.IsFourCornerYoungComplement`,
  `Papers.arxiv_2408_14446.not_isFourCornerYoungComplement_perm312Array`,
  `Papers.arxiv_2408_14446.exampleConvexArray3x3`,
  `Papers.arxiv_2408_14446.exampleNonConvexArray3x3`,
  `Papers.arxiv_2408_14446.mallowsPartitionFun_all_true`: Section 2.1–2.2 remarks and examples.
* `Papers.arxiv_2408_14446.SixVertexType`, `Papers.arxiv_2408_14446.SixVertexConfig`,
  `Papers.arxiv_2408_14446.sixVertexWeight`, `Papers.arxiv_2408_14446.sixVertexProb`,
  `Papers.arxiv_2408_14446.DegenerateSixVertexConfig`,
  `Papers.arxiv_2408_14446.tendsto_sixVertexProb_degenerate`: six-vertex configurations,
  measures, and rare-corner limit.

## Source correspondence

Corresponds to `6v_perm4.tex` (`arXiv:2408.14446v2`):
* `\label{Sections_setup_six}`, `\label{eq_6v_weight_general}`:
  `SixVertexType`, `SixVertexConfig`, `sixVertexWeight`, `sixVertexProb`,
  `DegenerateSixVertexConfig`, `tendsto_sixVertexProb_degenerate`.
* `\label{Sections_setup_perm}`, Remark 2.10: `mallowsPartitionFun_all_true`.

## Formalization Notes

Remark 2.2 (`6v_perm4.tex:210-212`) states that every convex `0/1` array can be obtained from the
all-`1` array by zeroing out four corner-adjacent Young diagrams. On `3 × 3` arrays, the
permutation matrix `perm312Array` (`1` at `(0, 1), (1, 2), (2, 0)` in Cartesian coordinates) is
convex and non-degenerate on the uniform grid, yet its `0` at `(1, 1)` cannot belong to any corner
Young diagram without zeroing one of `(0, 1), (1, 2), (2, 0)`
(`not_isFourCornerYoungComplement_perm312Array`). Nevertheless, in `Correspondence.lean` every
vertex outside `Ω^{X,Y,I}` still receives a deterministic `σ`-independent type determined by
`colMin`/`colMax` and `rowMin`/`rowMax`, so Theorem 2.11 holds verbatim for all `IsConvexArray I`.
-/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal

namespace Papers.arxiv_2408_14446

/-! ### 1. Corner Young Complements, Examples, and Unrestricted Mallows Partition Function -/

/-- Predicate expressing Remark 2.2 (`6v_perm4.tex:210-212`): `I` is obtained from the `k × l`
array of `true`s by removing four Young diagrams `Y_BL, Y_TL, Y_BR, Y_TR` monotone-closed toward the
four corners `(0, 0)`, `(0, l - 1)`, `(k - 1, 0)`, and `(k - 1, l - 1)`. -/
def IsFourCornerYoungComplement {k l : ℕ} (I : Matrix (Fin k) (Fin l) Bool) : Prop :=
  ∃ (Y_BL Y_TL Y_BR Y_TR : Set (Fin k × Fin l)),
    (∀ p ∈ Y_BL, ∀ u' ≤ p.1, ∀ v' ≤ p.2, (u', v') ∈ Y_BL) ∧
    (∀ p ∈ Y_TL, ∀ u' ≤ p.1, ∀ v' ≥ p.2, (u', v') ∈ Y_TL) ∧
    (∀ p ∈ Y_BR, ∀ u' ≥ p.1, ∀ v' ≤ p.2, (u', v') ∈ Y_BR) ∧
    (∀ p ∈ Y_TR, ∀ u' ≥ p.1, ∀ v' ≥ p.2, (u', v') ∈ Y_TR) ∧
    ∀ u v, I u v = true ↔ (u, v) ∉ Y_BL ∪ Y_TL ∪ Y_BR ∪ Y_TR

/-- Definitional unfolding of `IsFourCornerYoungComplement`. -/
theorem isFourCornerYoungComplement_def {k l : ℕ} (I : Matrix (Fin k) (Fin l) Bool) :
    IsFourCornerYoungComplement I ↔
      ∃ (Y_BL Y_TL Y_BR Y_TR : Set (Fin k × Fin l)),
        (∀ p ∈ Y_BL, ∀ u' ≤ p.1, ∀ v' ≤ p.2, (u', v') ∈ Y_BL) ∧
        (∀ p ∈ Y_TL, ∀ u' ≤ p.1, ∀ v' ≥ p.2, (u', v') ∈ Y_TL) ∧
        (∀ p ∈ Y_BR, ∀ u' ≥ p.1, ∀ v' ≤ p.2, (u', v') ∈ Y_BR) ∧
        (∀ p ∈ Y_TR, ∀ u' ≥ p.1, ∀ v' ≥ p.2, (u', v') ∈ Y_TR) ∧
        ∀ u v, I u v = true ↔ (u, v) ∉ Y_BL ∪ Y_TL ∪ Y_BR ∪ Y_TR := Iff.rfl

/-- The `3 × 3` permutation array with active Cartesian entries `(0, 1)`, `(1, 2)`, `(2, 0)`. -/
def perm312Array : Matrix (Fin 3) (Fin 3) Bool :=
  Matrix.of fun u v ↦
    decide ((u.val = 0 ∧ v.val = 1) ∨ (u.val = 1 ∧ v.val = 2) ∨ (u.val = 2 ∧ v.val = 0))

/-- Definitional unfolding of `perm312Array`. -/
theorem perm312Array_def :
    perm312Array = Matrix.of fun u v ↦
      decide ((u.val = 0 ∧ v.val = 1) ∨ (u.val = 1 ∧ v.val = 2) ∨ (u.val = 2 ∧ v.val = 0)) := rfl

/-- `perm312Array` is horizontally and vertically convex (`IsConvexArray`). -/
theorem isConvexArray_perm312Array : IsConvexArray perm312Array := by decide

/-- Counterexample to Remark 2.2 (`6v_perm4.tex:210-212`): `perm312Array` is convex, yet its `false`
center `(1, 1)` cannot lie in any of the four corner-monotone Young diagrams without also excluding
one of the `true` entries `(0, 1)`, `(1, 2)`, or `(2, 0)`. -/
theorem not_isFourCornerYoungComplement_perm312Array :
    ¬ IsFourCornerYoungComplement perm312Array := by
  rintro ⟨Y_BL, Y_TL, Y_BR, Y_TR, hBL, hTL, hBR, hTR, hiff⟩
  have h11_false : perm312Array 1 1 = false := by decide
  have h01_true : perm312Array 0 1 = true := by decide
  have h12_true : perm312Array 1 2 = true := by decide
  have h20_true : perm312Array 2 0 = true := by decide
  have h11_mem : ((1 : Fin 3), (1 : Fin 3)) ∈ Y_BL ∪ Y_TL ∪ Y_BR ∪ Y_TR := by
    by_contra hnot
    exact Bool.false_ne_true (h11_false ▸ (hiff 1 1).mpr hnot)
  rcases h11_mem with ((h | h) | h) | h
  · exact (hiff 0 1).mp h01_true (Or.inl (Or.inl (Or.inl (hBL (1, 1) h 0 (by decide) 1 le_rfl))))
  · exact (hiff 1 2).mp h12_true (Or.inl (Or.inl (Or.inr (hTL (1, 1) h 1 le_rfl 2 (by decide)))))
  · exact (hiff 2 0).mp h20_true (Or.inl (Or.inr (hBR (1, 1) h 2 (by decide) 0 (by decide))))
  · exact (hiff 1 2).mp h12_true (Or.inr (hTR (1, 1) h 1 le_rfl 2 (by decide)))

/-- First `3 × 3` array of Example 2.3 (`6v_perm4.tex:214`), written in Cartesian coordinates
(`u` left-to-right, `v` bottom-to-top, so `v = 0` is bottom row `(0, 1, 0)`, `v = 1` is middle row
`(1, 1, 1)`, and `v = 2` is top row `(1, 1, 0)`). -/
def exampleConvexArray3x3 : Matrix (Fin 3) (Fin 3) Bool :=
  Matrix.of fun u v ↦
    decide ((v.val = 0 ∧ u.val = 1) ∨ v.val = 1 ∨ (v.val = 2 ∧ u.val ≤ 1))

/-- Definitional unfolding of `exampleConvexArray3x3`. -/
theorem exampleConvexArray3x3_def :
    exampleConvexArray3x3 = Matrix.of fun u v ↦
      decide ((v.val = 0 ∧ u.val = 1) ∨ v.val = 1 ∨ (v.val = 2 ∧ u.val ≤ 1)) := rfl

/-- Second `3 × 3` array of Example 2.3 (`6v_perm4.tex:214`), written in Cartesian coordinates
(`v = 0` is bottom row `(0, 1, 1)`, `v = 1` is middle row `(1, 1, 0)`, and `v = 2` is top row
`(1, 1, 1)`). -/
def exampleNonConvexArray3x3 : Matrix (Fin 3) (Fin 3) Bool :=
  Matrix.of fun u v ↦
    decide ((v.val = 0 ∧ 1 ≤ u.val) ∨ (v.val = 1 ∧ u.val ≤ 1) ∨ v.val = 2)

/-- Definitional unfolding of `exampleNonConvexArray3x3`. -/
theorem exampleNonConvexArray3x3_def :
    exampleNonConvexArray3x3 = Matrix.of fun u v ↦
      decide ((v.val = 0 ∧ 1 ≤ u.val) ∨ (v.val = 1 ∧ u.val ≤ 1) ∨ v.val = 2) := rfl

/-- Example 2.3 (`6v_perm4.tex:214`), part 1: `exampleConvexArray3x3` is convex. -/
theorem isConvexArray_exampleConvexArray3x3 : IsConvexArray exampleConvexArray3x3 := by decide

/-- `exampleConvexArray3x3` is also a four-corner Young diagram complement (`Y_BL = {(0, 0)}`,
`Y_BR = {(2, 0)}`, `Y_TR = {(2, 2)}`, `Y_TL = ∅`). -/
theorem isFourCornerYoungComplement_exampleConvexArray3x3 :
    IsFourCornerYoungComplement exampleConvexArray3x3 := by
  refine ⟨{(0, 0)}, ∅, {(2, 0)}, {(2, 2)}, ?_, ?_, ?_, ?_, ?_⟩
  · rintro ⟨u, v⟩ hp u' hu' v' hv'
    rcases Set.mem_singleton_iff.mp hp with ⟨rfl, rfl⟩
    exact Set.mem_singleton_iff.mpr (Prod.ext (Fin.le_zero_iff.mp hu') (Fin.le_zero_iff.mp hv'))
  · rintro _ ⟨⟩
  · rintro ⟨u, v⟩ hp u' hu' v' hv'
    rcases Set.mem_singleton_iff.mp hp with ⟨rfl, rfl⟩
    have hu2 : u' = 2 := le_antisymm (Fin.le_last u') hu'
    exact Set.mem_singleton_iff.mpr (Prod.ext hu2 (Fin.le_zero_iff.mp hv'))
  · rintro ⟨u, v⟩ hp u' hu' v' hv'
    rcases Set.mem_singleton_iff.mp hp with ⟨rfl, rfl⟩
    exact Set.mem_singleton_iff.mpr
      (Prod.ext (le_antisymm (Fin.le_last u') hu') (le_antisymm (Fin.le_last v') hv'))
  · intro u v
    fin_cases u <;> fin_cases v <;> decide

/-- Example 2.3 (`6v_perm4.tex:214`), part 2: `exampleNonConvexArray3x3` is not convex (column
`u = 2` has active rows `{0, 2}`). -/
theorem not_isConvexArray_exampleNonConvexArray3x3 :
    ¬ IsConvexArray exampleNonConvexArray3x3 := by decide

/-- When every entry of `I` is `true`, `restrictedPermFinset X Y I` is the entire symmetric group
`Finset.univ`. -/
theorem restrictedPermFinset_all_true {k l N : ℕ} (X : DiscreteGrid k N) (Y : DiscreteGrid l N)
    {I : Matrix (Fin k) (Fin l) Bool} (hI : ∀ u v, I u v = true) :
    restrictedPermFinset X Y I = Finset.univ := by
  ext σ
  simp [hI]

/-- Mahonian `q`-factorial identity over `Equiv.Perm (Fin N)`:
`∑ σ, q^{inv(σ)} = ∏_{m=0}^{N-1} (1 + q + ⋯ + q^m)`. -/
theorem sum_mallowsWeight_univ (N : ℕ) (q : ℝ) :
    (∑ σ : Equiv.Perm (Fin N), mallowsWeight q σ) =
      ∏ m ∈ Finset.range N, ∑ j ∈ Finset.range (m + 1), q ^ j := by
  induction N with
  | zero =>
    have huniv : (Finset.univ : Finset (Equiv.Perm (Fin 0))) = {1} := by
      ext σ; simp [Subsingleton.elim σ 1]
    rw [huniv]; simp
  | succ n ih =>
    cases n with
    | zero =>
      have huniv : (Finset.univ : Finset (Equiv.Perm (Fin 1))) = {1} := by
        ext σ; simp [Subsingleton.elim σ 1]
      rw [huniv]; simp
    | succ m =>
      rw [← Equiv.Perm.decomposeFin'.symm.sum_comp (mallowsWeight q), Fintype.sum_prod_type]
      have hinv : ∀ (i : Fin (m + 2)) (σ : Equiv.Perm (Fin (m + 1))),
          mallowsWeight q (Equiv.Perm.decomposeFin'.symm (i, σ)) =
            q ^ i.val * mallowsWeight q σ := fun i σ ↦ by
        rw [Equiv.Perm.decomposeFin'_symm, mallowsWeight_def, mallowsWeight_def,
          permInversions_def, permInversions_def, Finset.inversions_univ, Finset.inversions_univ,
          Equiv.Perm.card_inversion_decomposeFin'Symm, pow_add]
      simp_rw [hinv, ← Finset.mul_sum, ← Finset.sum_mul,
        Fin.sum_univ_eq_sum_range (fun j ↦ q ^ j)]
      rw [ih, mul_comm (∑ j ∈ Finset.range (m + 2), q ^ j), ← Finset.prod_range_succ]

/-- Remark 2.10 (`6v_perm4.tex:304-306`): when `I` is the array of all ones (`true`), the Mallows
partition function equals `∏_{m=0}^{N-1} (1 + q + ⋯ + q^m)`. -/
theorem mallowsPartitionFun_all_true {k l N : ℕ} (X : DiscreteGrid k N) (Y : DiscreteGrid l N)
    {I : Matrix (Fin k) (Fin l) Bool} (hI : ∀ u v, I u v = true) (q : ℝ) :
    mallowsPartitionFun X Y I q =
      ∏ m ∈ Finset.range N, ∑ j ∈ Finset.range (m + 1), q ^ j := by
  rw [mallowsPartitionFun_def, restrictedPermFinset_all_true X Y hI, sum_mallowsWeight_univ]

/-! ### 2. Six-Vertex Model on `Ω^{X,Y,I}` and Rare-Corner (`c → 0`) Degeneration -/

/-- The six local vertex types of the six-vertex model (`Figure 1` of `6v_perm4.tex`). -/
inductive SixVertexType : Type
  | type1
  | type2
  | type3
  | type4
  | type5
  | type6
  deriving DecidableEq, Repr

/-- Explicit enumeration of `SixVertexType`. -/
instance instFintypeSixVertexType : Fintype SixVertexType where
  elems := {.type1, .type2, .type3, .type4, .type5, .type6}
  complete t := by cases t <;> decide

/-- Incident edge occupancies `(left, right, bottom, top)` of each six-vertex type (`Figure 1`). -/
def SixVertexType.edges : SixVertexType → Bool × Bool × Bool × Bool
  | .type1 => (false, false, false, false)
  | .type2 => (true, true, true, true)
  | .type3 => (true, true, false, false)
  | .type4 => (false, false, true, true)
  | .type5 => (true, false, false, true)
  | .type6 => (false, true, true, false)

/-- Definitional unfolding of `SixVertexType.edges`. -/
theorem SixVertexType.edges_def (t : SixVertexType) :
    t.edges = match t with
      | .type1 => (false, false, false, false)
      | .type2 => (true, true, true, true)
      | .type3 => (true, true, false, false)
      | .type4 => (false, false, true, true)
      | .type5 => (true, false, false, true)
      | .type6 => (false, true, true, false) := rfl

/-- Left horizontal edge occupancy of a vertex type. -/
def SixVertexType.leftEdge (t : SixVertexType) : Bool := t.edges.1

/-- Definitional unfolding of `SixVertexType.leftEdge`. -/
theorem SixVertexType.leftEdge_def (t : SixVertexType) : t.leftEdge = t.edges.1 := rfl

/-- Right horizontal edge occupancy of a vertex type. -/
def SixVertexType.rightEdge (t : SixVertexType) : Bool := t.edges.2.1

/-- Definitional unfolding of `SixVertexType.rightEdge`. -/
theorem SixVertexType.rightEdge_def (t : SixVertexType) : t.rightEdge = t.edges.2.1 := rfl

/-- Bottom vertical edge occupancy of a vertex type. -/
def SixVertexType.bottomEdge (t : SixVertexType) : Bool := t.edges.2.2.1

/-- Definitional unfolding of `SixVertexType.bottomEdge`. -/
theorem SixVertexType.bottomEdge_def (t : SixVertexType) : t.bottomEdge = t.edges.2.2.1 := rfl

/-- Top vertical edge occupancy of a vertex type. -/
def SixVertexType.topEdge (t : SixVertexType) : Bool := t.edges.2.2.2

/-- Definitional unfolding of `SixVertexType.topEdge`. -/
theorem SixVertexType.topEdge_def (t : SixVertexType) : t.topEdge = t.edges.2.2.2 := rfl

/-- A six-vertex type is uniquely determined by its four incident edge occupancies. -/
theorem SixVertexType.edges_injective : Function.Injective SixVertexType.edges := by
  intro a b h
  cases a <;> cases b <;> cases h <;> rfl

/-- Ice-rule path conservation law at every six-vertex type: incoming paths from left and bottom
equal outgoing paths to right and top. -/
theorem SixVertexType.ice_rule (t : SixVertexType) :
    (if t.leftEdge then (1 : ℕ) else 0) + (if t.bottomEdge then 1 else 0) =
      (if t.rightEdge then 1 else 0) + (if t.topEdge then 1 else 0) := by
  cases t <;> decide

/-- Finite subtype of grid vertices belonging to `Ω^{X,Y,I} ⊆ Fin N × Fin N`. -/
abbrev DiscreteDomain {k l N : ℕ} (X : DiscreteGrid k N) (Y : DiscreteGrid l N)
    (I : Matrix (Fin k) (Fin l) Bool) : Type :=
  {p : Fin N × Fin N // inDiscreteDomain X Y I p}

/-- Definitional unfolding of `DiscreteDomain`. -/
theorem discreteDomain_def {k l N : ℕ} (X : DiscreteGrid k N) (Y : DiscreteGrid l N)
    (I : Matrix (Fin k) (Fin l) Bool) :
    DiscreteDomain X Y I = {p : Fin N × Fin N // inDiscreteDomain X Y I p} := rfl

/-- A valid six-vertex configuration on `Ω^{X,Y,I}` satisfying the boundary conditions of
Definition 2.4 (`6v_perm4.tex:177, 224-230`): adjacent vertices in `Ω^{X,Y,I}` agree on shared
edges, horizontal paths enter the leftmost vertex of `Ω^{X,Y,I}` in each row (and exit nowhere
horizontally), and vertical paths exit the uppermost vertex of `Ω^{X,Y,I}` in each column (and enter
nowhere from below). -/
@[ext]
structure SixVertexConfig {k l N : ℕ} (X : DiscreteGrid k N) (Y : DiscreteGrid l N)
    (I : Matrix (Fin k) (Fin l) Bool) where
  /-- Assignment of one of the six vertex types to each vertex of `Ω^{X,Y,I}`. -/
  vtype : DiscreteDomain X Y I → SixVertexType
  /-- Horizontal edge compatibility between `(x, y)` and `(x + 1, y)` inside `Ω^{X,Y,I}`. -/
  horiz_compat : ∀ (p q : DiscreteDomain X Y I),
    p.1.1.val + 1 = q.1.1.val → p.1.2 = q.1.2 →
    (vtype p).rightEdge = (vtype q).leftEdge
  /-- Vertical edge compatibility between `(x, y)` and `(x, y + 1)` inside `Ω^{X,Y,I}`. -/
  vert_compat : ∀ (p q : DiscreteDomain X Y I),
    p.1.1 = q.1.1 → p.1.2.val + 1 = q.1.2.val →
    (vtype p).topEdge = (vtype q).bottomEdge
  /-- Left boundary condition: if the left neighbor of `p = (x, y)` is outside `Ω^{X,Y,I}`, its left
  edge is occupied iff `x` is the leftmost vertex of `Ω^{X,Y,I}` in row `y`. -/
  left_bdry : ∀ (p : DiscreteDomain X Y I),
    (∀ x' : Fin N, x'.val + 1 = p.1.1.val → ¬ inDiscreteDomain X Y I (x', p.1.2)) →
    ((vtype p).leftEdge = true ↔
      ∀ x' : Fin N, inDiscreteDomain X Y I (x', p.1.2) → p.1.1 ≤ x')
  /-- Right boundary condition: if the right neighbor of `p = (x, y)` is outside `Ω^{X,Y,I}`, its
  right edge is unoccupied. -/
  right_bdry : ∀ (p : DiscreteDomain X Y I),
    (∀ x' : Fin N, p.1.1.val + 1 = x'.val → ¬ inDiscreteDomain X Y I (x', p.1.2)) →
    (vtype p).rightEdge = false
  /-- Bottom boundary condition: if the bottom neighbor of `p = (x, y)` is outside `Ω^{X,Y,I}`, its
  bottom edge is unoccupied. -/
  bottom_bdry : ∀ (p : DiscreteDomain X Y I),
    (∀ y' : Fin N, y'.val + 1 = p.1.2.val → ¬ inDiscreteDomain X Y I (p.1.1, y')) →
    (vtype p).bottomEdge = false
  /-- Top boundary condition: if the top neighbor of `p = (x, y)` is outside `Ω^{X,Y,I}`, its top
  edge is occupied iff `y` is the uppermost vertex of `Ω^{X,Y,I}` in column `x`. -/
  top_bdry : ∀ (p : DiscreteDomain X Y I),
    (∀ y' : Fin N, p.1.2.val + 1 = y'.val → ¬ inDiscreteDomain X Y I (p.1.1, y')) →
    ((vtype p).topEdge = true ↔
      ∀ y' : Fin N, inDiscreteDomain X Y I (p.1.1, y') → y' ≤ p.1.2)

/-- Decidable equality on `SixVertexConfig X Y I`. -/
instance instDecidableEqSixVertexConfig {k l N : ℕ} (X : DiscreteGrid k N) (Y : DiscreteGrid l N)
    (I : Matrix (Fin k) (Fin l) Bool) : DecidableEq (SixVertexConfig X Y I) :=
  fun a b ↦ decidable_of_iff (a.vtype = b.vtype) SixVertexConfig.ext_iff.symm

/-- Predicate characterizing valid vertex-type assignments on `DiscreteDomain X Y I`. -/
def SixVertexConfig.IsValidVTypeAssign {k l N : ℕ} (X : DiscreteGrid k N) (Y : DiscreteGrid l N)
    (I : Matrix (Fin k) (Fin l) Bool) (f : DiscreteDomain X Y I → SixVertexType) : Prop :=
  (∀ p q : DiscreteDomain X Y I,
    p.1.1.val + 1 = q.1.1.val → p.1.2 = q.1.2 → (f p).rightEdge = (f q).leftEdge) ∧
  (∀ p q : DiscreteDomain X Y I,
    p.1.1 = q.1.1 → p.1.2.val + 1 = q.1.2.val → (f p).topEdge = (f q).bottomEdge) ∧
  (∀ p : DiscreteDomain X Y I,
    (∀ x' : Fin N, x'.val + 1 = p.1.1.val → ¬ inDiscreteDomain X Y I (x', p.1.2)) →
    ((f p).leftEdge = true ↔ ∀ x' : Fin N, inDiscreteDomain X Y I (x', p.1.2) → p.1.1 ≤ x')) ∧
  (∀ p : DiscreteDomain X Y I,
    (∀ x' : Fin N, p.1.1.val + 1 = x'.val → ¬ inDiscreteDomain X Y I (x', p.1.2)) →
    (f p).rightEdge = false) ∧
  (∀ p : DiscreteDomain X Y I,
    (∀ y' : Fin N, y'.val + 1 = p.1.2.val → ¬ inDiscreteDomain X Y I (p.1.1, y')) →
    (f p).bottomEdge = false) ∧
  (∀ p : DiscreteDomain X Y I,
    (∀ y' : Fin N, p.1.2.val + 1 = y'.val → ¬ inDiscreteDomain X Y I (p.1.1, y')) →
    ((f p).topEdge = true ↔ ∀ y' : Fin N, inDiscreteDomain X Y I (p.1.1, y') → y' ≤ p.1.2))

/-- Definitional unfolding of `SixVertexConfig.IsValidVTypeAssign`. -/
theorem SixVertexConfig.isValidVTypeAssign_def {k l N : ℕ} (X : DiscreteGrid k N)
    (Y : DiscreteGrid l N) (I : Matrix (Fin k) (Fin l) Bool)
    (f : DiscreteDomain X Y I → SixVertexType) :
    SixVertexConfig.IsValidVTypeAssign X Y I f ↔
      (∀ p q : DiscreteDomain X Y I,
        p.1.1.val + 1 = q.1.1.val → p.1.2 = q.1.2 → (f p).rightEdge = (f q).leftEdge) ∧
      (∀ p q : DiscreteDomain X Y I,
        p.1.1 = q.1.1 → p.1.2.val + 1 = q.1.2.val → (f p).topEdge = (f q).bottomEdge) ∧
      (∀ p : DiscreteDomain X Y I,
        (∀ x' : Fin N, x'.val + 1 = p.1.1.val → ¬ inDiscreteDomain X Y I (x', p.1.2)) →
        ((f p).leftEdge = true ↔ ∀ x' : Fin N, inDiscreteDomain X Y I (x', p.1.2) → p.1.1 ≤ x')) ∧
      (∀ p : DiscreteDomain X Y I,
        (∀ x' : Fin N, p.1.1.val + 1 = x'.val → ¬ inDiscreteDomain X Y I (x', p.1.2)) →
        (f p).rightEdge = false) ∧
      (∀ p : DiscreteDomain X Y I,
        (∀ y' : Fin N, y'.val + 1 = p.1.2.val → ¬ inDiscreteDomain X Y I (p.1.1, y')) →
        (f p).bottomEdge = false) ∧
      (∀ p : DiscreteDomain X Y I,
        (∀ y' : Fin N, p.1.2.val + 1 = y'.val → ¬ inDiscreteDomain X Y I (p.1.1, y')) →
        ((f p).topEdge = true ↔
          ∀ y' : Fin N, inDiscreteDomain X Y I (p.1.1, y') → y' ≤ p.1.2)) := Iff.rfl

/-- Finite enumeration of `SixVertexConfig X Y I`. -/
instance instFintypeSixVertexConfig {k l N : ℕ} (X : DiscreteGrid k N) (Y : DiscreteGrid l N)
    (I : Matrix (Fin k) (Fin l) Bool) : Fintype (SixVertexConfig X Y I) :=
  let _ : DecidablePred (SixVertexConfig.IsValidVTypeAssign X Y I) :=
    Classical.decPred (SixVertexConfig.IsValidVTypeAssign X Y I)
  Fintype.ofEquiv
    {f : DiscreteDomain X Y I → SixVertexType // SixVertexConfig.IsValidVTypeAssign X Y I f}
    { toFun := fun ⟨f, h1, h2, h3, h4, h5, h6⟩ ↦ ⟨f, h1, h2, h3, h4, h5, h6⟩
      invFun := fun c ↦ ⟨c.vtype, c.horiz_compat, c.vert_compat, c.left_bdry, c.right_bdry,
        c.bottom_bdry, c.top_bdry⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

/-- Number `N_i(σ)` of vertices of type `t` in a six-vertex configuration `cfg`. -/
def SixVertexConfig.typeCount {k l N : ℕ} {X : DiscreteGrid k N} {Y : DiscreteGrid l N}
    {I : Matrix (Fin k) (Fin l) Bool} (cfg : SixVertexConfig X Y I) (t : SixVertexType) : ℕ :=
  (Finset.univ.filter fun p : DiscreteDomain X Y I ↦ cfg.vtype p = t).card

/-- Definitional unfolding of `SixVertexConfig.typeCount`. -/
theorem SixVertexConfig.typeCount_def {k l N : ℕ} {X : DiscreteGrid k N} {Y : DiscreteGrid l N}
    {I : Matrix (Fin k) (Fin l) Bool} (cfg : SixVertexConfig X Y I) (t : SixVertexType) :
    cfg.typeCount t =
      (Finset.univ.filter fun p : DiscreteDomain X Y I ↦ cfg.vtype p = t).card := rfl

/-- General six-vertex Boltzmann weight `∏_{i=1}^6 w_i^{N_i(σ)}` (`eq_6v_weight_general`). -/
def sixVertexWeight {k l N : ℕ} {X : DiscreteGrid k N} {Y : DiscreteGrid l N}
    {I : Matrix (Fin k) (Fin l) Bool} (w : SixVertexType → ℝ) (cfg : SixVertexConfig X Y I) : ℝ :=
  ∏ t : SixVertexType, w t ^ cfg.typeCount t

/-- Definitional unfolding of `sixVertexWeight`. -/
theorem sixVertexWeight_def {k l N : ℕ} {X : DiscreteGrid k N} {Y : DiscreteGrid l N}
    {I : Matrix (Fin k) (Fin l) Bool} (w : SixVertexType → ℝ) (cfg : SixVertexConfig X Y I) :
    sixVertexWeight w cfg = ∏ t : SixVertexType, w t ^ cfg.typeCount t := rfl

/-- Vertex-wise product representation `sixVertexWeight w cfg = ∏ p ∈ Ω, w (cfg.vtype p)`. -/
theorem sixVertexWeight_eq_prod_domain {k l N : ℕ} {X : DiscreteGrid k N} {Y : DiscreteGrid l N}
    {I : Matrix (Fin k) (Fin l) Bool} (w : SixVertexType → ℝ) (cfg : SixVertexConfig X Y I) :
    sixVertexWeight w cfg = ∏ p : DiscreteDomain X Y I, w (cfg.vtype p) := by
  rw [sixVertexWeight_def]
  symm
  rw [← Finset.prod_fiberwise_of_maps_to
    (g := cfg.vtype) (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)]
  refine Finset.prod_congr rfl fun t _ ↦ ?_
  rw [Finset.prod_congr rfl (fun p hp ↦ congrArg w (Finset.mem_filter.mp hp).2),
    Finset.prod_const, cfg.typeCount_def]

/-- Partition function `Z` of the general six-vertex model on `Ω^{X,Y,I}`. -/
def sixVertexPartitionFun {k l N : ℕ} (X : DiscreteGrid k N) (Y : DiscreteGrid l N)
    (I : Matrix (Fin k) (Fin l) Bool) (w : SixVertexType → ℝ) : ℝ :=
  ∑ cfg : SixVertexConfig X Y I, sixVertexWeight w cfg

/-- Definitional unfolding of `sixVertexPartitionFun`. -/
theorem sixVertexPartitionFun_def {k l N : ℕ} (X : DiscreteGrid k N) (Y : DiscreteGrid l N)
    (I : Matrix (Fin k) (Fin l) Bool) (w : SixVertexType → ℝ) :
    sixVertexPartitionFun X Y I w = ∑ cfg : SixVertexConfig X Y I, sixVertexWeight w cfg := rfl

/-- Probability measure `Prob(S)` of the general six-vertex model (`eq_6v_weight_general`). -/
def sixVertexProb {k l N : ℕ} (X : DiscreteGrid k N) (Y : DiscreteGrid l N)
    (I : Matrix (Fin k) (Fin l) Bool) (w : SixVertexType → ℝ)
    (S : Set (SixVertexConfig X Y I)) : ℝ :=
  (∑ cfg : SixVertexConfig X Y I, S.indicator (sixVertexWeight w) cfg) /
    sixVertexPartitionFun X Y I w

/-- Definitional unfolding of `sixVertexProb`. -/
theorem sixVertexProb_def {k l N : ℕ} (X : DiscreteGrid k N) (Y : DiscreteGrid l N)
    (I : Matrix (Fin k) (Fin l) Bool) (w : SixVertexType → ℝ)
    (S : Set (SixVertexConfig X Y I)) :
    sixVertexProb X Y I w S =
      (∑ cfg : SixVertexConfig X Y I, S.indicator (sixVertexWeight w) cfg) /
        sixVertexPartitionFun X Y I w := rfl

/-- Symmetric six-vertex weight assignment `(a, a, b, b, c, c)` (`Figure 1`, middle row). -/
def symmetricVertexWeight (a b c : ℝ) : SixVertexType → ℝ
  | .type1 | .type2 => a
  | .type3 | .type4 => b
  | .type5 | .type6 => c

/-- Definitional unfolding of `symmetricVertexWeight`. -/
theorem symmetricVertexWeight_def (a b c : ℝ) (t : SixVertexType) :
    symmetricVertexWeight a b c t = match t with
      | .type1 | .type2 => a
      | .type3 | .type4 => b
      | .type5 | .type6 => c := rfl

/-- Degenerate (`c → 0`) vertex weight assignment `(a, a, b, b, 1, 0)` (`Figure 1`, bottom row). -/
def degenerateVertexWeight (a b : ℝ) : SixVertexType → ℝ
  | .type1 | .type2 => a
  | .type3 | .type4 => b
  | .type5 => 1
  | .type6 => 0

/-- Definitional unfolding of `degenerateVertexWeight`. -/
theorem degenerateVertexWeight_def (a b : ℝ) (t : SixVertexType) :
    degenerateVertexWeight a b t = match t with
      | .type1 | .type2 => a
      | .type3 | .type4 => b
      | .type5 => 1
      | .type6 => 0 := rfl

/-! #### Active row/column intervals in `Ω^{X,Y,I}` for convex `I` -/

/-- Active horizontal interval in row `y` of `Ω^{X,Y,I}` when `I` is convex. -/
theorem inDiscreteDomain_row_iff {k l N : ℕ} (X : DiscreteGrid k N) (Y : DiscreteGrid l N)
    {I : Matrix (Fin k) (Fin l) Bool} (hI : IsConvexArray I) (x y : Fin N) :
    inDiscreteDomain X Y I (x, y) ↔
      X (rowMin I hI (Y.blockOf y)).castSucc ≤ x.val ∧
        x.val < X (rowMax I hI (Y.blockOf y)).succ := by
  rw [inDiscreteDomain_iff_blockOf, apply_eq_true_iff_rowMin_le_and_le_rowMax I hI]
  obtain ⟨hx1, hx2⟩ := X.mem_blockOf x
  refine ⟨fun ⟨h1, h2⟩ ↦ ⟨(X.monotone (Fin.castSucc_le_castSucc_iff.mpr h1)).trans hx1,
    hx2.trans_le (X.monotone (Fin.succ_le_succ_iff.mpr h2))⟩, fun ⟨h1, h2⟩ ↦ ⟨?_, ?_⟩⟩
  · by_contra hlt
    have hle : X (X.blockOf x).succ ≤ X (rowMin I hI (Y.blockOf y)).castSucc :=
      X.monotone (Fin.succ_le_castSucc_iff.mpr (lt_of_not_ge hlt))
    omega
  · by_contra hgt
    have hle : X (rowMax I hI (Y.blockOf y)).succ ≤ X (X.blockOf x).castSucc :=
      X.monotone (Fin.succ_le_castSucc_iff.mpr (lt_of_not_ge hgt))
    omega

/-- Active vertical interval in column `x` of `Ω^{X,Y,I}` when `I` is convex. -/
theorem inDiscreteDomain_col_iff {k l N : ℕ} (X : DiscreteGrid k N) (Y : DiscreteGrid l N)
    {I : Matrix (Fin k) (Fin l) Bool} (hI : IsConvexArray I) (x y : Fin N) :
    inDiscreteDomain X Y I (x, y) ↔
      Y (colMin I hI (X.blockOf x)).castSucc ≤ y.val ∧
        y.val < Y (colMax I hI (X.blockOf x)).succ := by
  rw [inDiscreteDomain_iff_blockOf, apply_eq_true_iff_colMin_le_and_le_colMax I hI]
  obtain ⟨hy1, hy2⟩ := Y.mem_blockOf y
  refine ⟨fun ⟨h1, h2⟩ ↦ ⟨(Y.monotone (Fin.castSucc_le_castSucc_iff.mpr h1)).trans hy1,
    hy2.trans_le (Y.monotone (Fin.succ_le_succ_iff.mpr h2))⟩, fun ⟨h1, h2⟩ ↦ ⟨?_, ?_⟩⟩
  · by_contra hlt
    have hle : Y (Y.blockOf y).succ ≤ Y (colMin I hI (X.blockOf x)).castSucc :=
      Y.monotone (Fin.succ_le_castSucc_iff.mpr (lt_of_not_ge hlt))
    omega
  · by_contra hgt
    have hle : Y (colMax I hI (X.blockOf x)).succ ≤ Y (Y.blockOf y).castSucc :=
      Y.monotone (Fin.succ_le_castSucc_iff.mpr (lt_of_not_ge hgt))
    omega

/-- Strict positivity and upper bound `≤ N` of the active interval in row `y` for convex `I`. -/
theorem row_interval_bounds {k l N : ℕ} (X : DiscreteGrid k N) (Y : DiscreteGrid l N)
    {I : Matrix (Fin k) (Fin l) Bool} (hI : IsConvexArray I) (y : Fin N) :
    X (rowMin I hI (Y.blockOf y)).castSucc < X (rowMax I hI (Y.blockOf y)).succ ∧
      X (rowMax I hI (Y.blockOf y)).succ ≤ N :=
  ⟨lt_of_lt_of_le (X.strictMono (rowMin I hI (Y.blockOf y)).castSucc_lt_succ)
    (X.monotone (Fin.succ_le_succ_iff.mpr (rowMin_le_rowMax I hI (Y.blockOf y)))),
   (X.monotone (Fin.le_last _)).trans_eq X.apply_last⟩

/-- Strict positivity and upper bound `≤ N` of the active interval in column `x` for convex `I`. -/
theorem col_interval_bounds {k l N : ℕ} (X : DiscreteGrid k N) (Y : DiscreteGrid l N)
    {I : Matrix (Fin k) (Fin l) Bool} (hI : IsConvexArray I) (x : Fin N) :
    Y (colMin I hI (X.blockOf x)).castSucc < Y (colMax I hI (X.blockOf x)).succ ∧
      Y (colMax I hI (X.blockOf x)).succ ≤ N :=
  ⟨lt_of_lt_of_le (Y.strictMono (colMin I hI (X.blockOf x)).castSucc_lt_succ)
    (Y.monotone (Fin.succ_le_succ_iff.mpr (colMin_le_colMax I hI (X.blockOf x)))),
   (Y.monotone (Fin.le_last _)).trans_eq Y.apply_last⟩

/-- Every row `y : Fin N` in a six-vertex configuration on a convex domain `Ω^{X,Y,I}` contains at
least one vertex of `.type5` (`6v_perm4.tex:336`). -/
theorem SixVertexConfig.exists_type5_in_row {k l N : ℕ} {X : DiscreteGrid k N}
    {Y : DiscreteGrid l N} {I : Matrix (Fin k) (Fin l) Bool} (hI : IsConvexArray I)
    (cfg : SixVertexConfig X Y I) (y : Fin N) :
    ∃ p : DiscreteDomain X Y I, p.1.2 = y ∧ cfg.vtype p = .type5 := by
  by_contra hno
  push Not at hno
  obtain ⟨hlt, hleN⟩ := row_interval_bounds X Y hI y
  set a := X (rowMin I hI (Y.blockOf y)).castSucc
  set b := X (rowMax I hI (Y.blockOf y)).succ
  have hprop : ∀ d : ℕ, (hd : a + d < b) →
      ∃ p : DiscreteDomain X Y I, p.1 = (⟨a + d, Nat.lt_of_lt_of_le hd hleN⟩, y) ∧
        (cfg.vtype p).rightEdge = true := by
    intro d hd
    induction d with
    | zero =>
      have hmem : inDiscreteDomain X Y I (⟨a + 0, Nat.lt_of_lt_of_le hd hleN⟩, y) :=
        (inDiscreteDomain_row_iff X Y hI _ y).mpr ⟨by dsimp; omega, by dsimp; omega⟩
      let p0 : DiscreteDomain X Y I := ⟨(⟨a + 0, Nat.lt_of_lt_of_le hd hleN⟩, y), hmem⟩
      have hleft_out : ∀ x' : Fin N, x'.val + 1 = a + 0 → ¬ inDiscreteDomain X Y I (x', y) := by
        intro x' hx' hmem'
        have ha_le := ((inDiscreteDomain_row_iff X Y hI x' y).mp hmem').1
        change a ≤ x'.val at ha_le; omega
      have hl_true : (cfg.vtype p0).leftEdge = true :=
        (cfg.left_bdry p0 hleft_out).mpr fun x' hx' ↦ Fin.le_def.mpr (by
          have ha_le := ((inDiscreteDomain_row_iff X Y hI x' y).mp hx').1
          change a ≤ x'.val at ha_le; dsimp [p0]; omega)
      have hne5 : cfg.vtype p0 ≠ .type5 := hno p0 rfl
      have hr_true : (cfg.vtype p0).rightEdge = true := by
        revert hl_true hne5; cases cfg.vtype p0 <;> decide
      exact ⟨p0, rfl, hr_true⟩
    | succ d ih =>
      obtain ⟨pd, hpd_eq, hpd_r⟩ := ih (by omega)
      have hmem : inDiscreteDomain X Y I (⟨a + (d + 1), Nat.lt_of_lt_of_le hd hleN⟩, y) :=
        (inDiscreteDomain_row_iff X Y hI _ y).mpr ⟨by dsimp; omega, by dsimp; omega⟩
      let p1 : DiscreteDomain X Y I := ⟨(⟨a + (d + 1), Nat.lt_of_lt_of_le hd hleN⟩, y), hmem⟩
      have hcomp := cfg.horiz_compat pd p1
        (by have := congrArg (fun z : Fin N × Fin N ↦ z.1.val) hpd_eq; dsimp [p1] at this ⊢; omega)
        (by have := congrArg Prod.snd hpd_eq; dsimp [p1] at this ⊢; exact this)
      have hl1 : (cfg.vtype p1).leftEdge = true := hcomp.symm.trans hpd_r
      have hne5 : cfg.vtype p1 ≠ .type5 := hno p1 rfl
      have hr1 : (cfg.vtype p1).rightEdge = true := by
        revert hl1 hne5; cases cfg.vtype p1 <;> decide
      exact ⟨p1, rfl, hr1⟩
  obtain ⟨plast, hplast_eq, hplast_r⟩ := hprop (b - 1 - a) (by omega)
  have hright_out : ∀ x' : Fin N, plast.1.1.val + 1 = x'.val →
      ¬ inDiscreteDomain X Y I (x', plast.1.2) := by
    intro x' hx' hmem'
    have h1 : plast.1.1.val = b - 1 := by
      have := congrArg (fun z : Fin N × Fin N ↦ z.1.val) hplast_eq
      dsimp at this; omega
    have h2 : plast.1.2 = y := congrArg Prod.snd hplast_eq
    rw [h2] at hmem'
    have hlt_b := ((inDiscreteDomain_row_iff X Y hI x' y).mp hmem').2
    change x'.val < b at hlt_b; omega
  exact Bool.false_ne_true ((cfg.right_bdry plast hright_out).symm.trans hplast_r)

/-- Every six-vertex configuration on a convex domain `Ω^{X,Y,I}` has at least `N` vertices of
`.type5` (`6v_perm4.tex:264, 336`). -/
theorem SixVertexConfig.card_le_type5 {k l N : ℕ} {X : DiscreteGrid k N} {Y : DiscreteGrid l N}
    {I : Matrix (Fin k) (Fin l) Bool} (hI : IsConvexArray I) (cfg : SixVertexConfig X Y I) :
    N ≤ cfg.typeCount .type5 := by
  classical
  choose f hf_row hf_t5 using cfg.exists_type5_in_row hI
  have hinj : Function.Injective f := fun y₁ y₂ h ↦ by
    rw [← hf_row y₁, h, hf_row y₂]
  have hsub : Finset.univ.image f ⊆
      Finset.univ.filter fun p : DiscreteDomain X Y I ↦ cfg.vtype p = .type5 := by
    intro p hp
    obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf_t5 y⟩
  calc N = (Finset.univ : Finset (Fin N)).card := (Fintype.card_fin N).symm
    _ = (Finset.univ.image f).card := (Finset.card_image_of_injective _ hinj).symm
    _ ≤ cfg.typeCount .type5 := Finset.card_le_card hsub

/-- Minimum corner bound (`6v_perm4.tex:264, 336`): every valid six-vertex configuration on a convex
domain `Ω^{X,Y,I}` has at least `N` corner (`c`-type) vertices `typeCount .type5 + typeCount .type6
≥ N`, with equality if and only if `typeCount .type5 = N` and `typeCount .type6 = 0`. -/
theorem SixVertexConfig.corner_count_ge_and_eq_iff {k l N : ℕ} {X : DiscreteGrid k N}
    {Y : DiscreteGrid l N} {I : Matrix (Fin k) (Fin l) Bool} (hI : IsConvexArray I)
    (cfg : SixVertexConfig X Y I) :
    N ≤ cfg.typeCount .type5 + cfg.typeCount .type6 ∧
      (cfg.typeCount .type5 + cfg.typeCount .type6 = N ↔
        cfg.typeCount .type5 = N ∧ cfg.typeCount .type6 = 0) := by
  have h5 := cfg.card_le_type5 hI
  exact ⟨by omega, ⟨fun h ↦ ⟨by omega, by omega⟩, fun ⟨h1, h2⟩ ↦ by omega⟩⟩

/-! ### 3. Degenerate Six-Vertex Configurations and `Theorem_correspondence` -/

/-- A degenerate (`c → 0` surviving) six-vertex configuration on `Ω^{X,Y,I}`, having no `.type6`
vertices (`Figure 1`, right column, `6v_perm4.tex:264, 330`). -/
@[ext]
structure DegenerateSixVertexConfig {k l N : ℕ} (X : DiscreteGrid k N) (Y : DiscreteGrid l N)
    (I : Matrix (Fin k) (Fin l) Bool) where
  /-- Underlying valid six-vertex configuration on `Ω^{X,Y,I}`. -/
  toSixVertexConfig : SixVertexConfig X Y I
  /-- Absence of `.type6` vertices. -/
  no_type6 : ∀ p : DiscreteDomain X Y I, toSixVertexConfig.vtype p ≠ .type6

/-- Decidable equality on `DegenerateSixVertexConfig X Y I`. -/
instance instDecidableEqDegenerateSixVertexConfig {k l N : ℕ} (X : DiscreteGrid k N)
    (Y : DiscreteGrid l N) (I : Matrix (Fin k) (Fin l) Bool) :
    DecidableEq (DegenerateSixVertexConfig X Y I) :=
  fun a b ↦ decidable_of_iff (a.toSixVertexConfig = b.toSixVertexConfig)
    DegenerateSixVertexConfig.ext_iff.symm

/-- Finite enumeration of `DegenerateSixVertexConfig X Y I`. -/
instance instFintypeDegenerateSixVertexConfig {k l N : ℕ} (X : DiscreteGrid k N)
    (Y : DiscreteGrid l N) (I : Matrix (Fin k) (Fin l) Bool) :
    Fintype (DegenerateSixVertexConfig X Y I) :=
  Fintype.ofEquiv
    {c : SixVertexConfig X Y I // ∀ p : DiscreteDomain X Y I, c.vtype p ≠ .type6}
    { toFun := fun ⟨c, h⟩ ↦ ⟨c, h⟩
      invFun := fun d ↦ ⟨d.toSixVertexConfig, d.no_type6⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

/-- Degenerate Boltzmann weight `∏ p ∈ Ω, w_{deg}(cfg(p))` using `(a, a, b, b, 1, 0)`. -/
def degenerateSixVertexWeight {k l N : ℕ} {X : DiscreteGrid k N} {Y : DiscreteGrid l N}
    {I : Matrix (Fin k) (Fin l) Bool} (a b : ℝ) (cfg : DegenerateSixVertexConfig X Y I) : ℝ :=
  sixVertexWeight (degenerateVertexWeight a b) cfg.toSixVertexConfig

/-- Definitional unfolding of `degenerateSixVertexWeight`. -/
theorem degenerateSixVertexWeight_def {k l N : ℕ} {X : DiscreteGrid k N} {Y : DiscreteGrid l N}
    {I : Matrix (Fin k) (Fin l) Bool} (a b : ℝ) (cfg : DegenerateSixVertexConfig X Y I) :
    degenerateSixVertexWeight a b cfg =
      sixVertexWeight (degenerateVertexWeight a b) cfg.toSixVertexConfig := rfl

/-- Partition function `Z` of the degenerate six-vertex model on `Ω^{X,Y,I}`. -/
def degenerateSixVertexPartitionFun {k l N : ℕ} (X : DiscreteGrid k N) (Y : DiscreteGrid l N)
    (I : Matrix (Fin k) (Fin l) Bool) (a b : ℝ) : ℝ :=
  ∑ cfg : DegenerateSixVertexConfig X Y I, degenerateSixVertexWeight a b cfg

/-- Definitional unfolding of `degenerateSixVertexPartitionFun`. -/
theorem degenerateSixVertexPartitionFun_def {k l N : ℕ} (X : DiscreteGrid k N)
    (Y : DiscreteGrid l N) (I : Matrix (Fin k) (Fin l) Bool) (a b : ℝ) :
    degenerateSixVertexPartitionFun X Y I a b =
      ∑ cfg : DegenerateSixVertexConfig X Y I, degenerateSixVertexWeight a b cfg := rfl

/-- Probability measure `Prob(S)` of the degenerate six-vertex model on `Ω^{X,Y,I}`. -/
def degenerateSixVertexProb {k l N : ℕ} (X : DiscreteGrid k N) (Y : DiscreteGrid l N)
    (I : Matrix (Fin k) (Fin l) Bool) (a b : ℝ)
    (S : Set (DegenerateSixVertexConfig X Y I)) : ℝ :=
  (∑ cfg : DegenerateSixVertexConfig X Y I, S.indicator (degenerateSixVertexWeight a b) cfg) /
    degenerateSixVertexPartitionFun X Y I a b

/-- Definitional unfolding of `degenerateSixVertexProb`. -/
theorem degenerateSixVertexProb_def {k l N : ℕ} (X : DiscreteGrid k N) (Y : DiscreteGrid l N)
    (I : Matrix (Fin k) (Fin l) Bool) (a b : ℝ)
    (S : Set (DegenerateSixVertexConfig X Y I)) :
    degenerateSixVertexProb X Y I a b S =
      (∑ cfg : DegenerateSixVertexConfig X Y I, S.indicator (degenerateSixVertexWeight a b) cfg) /
        degenerateSixVertexPartitionFun X Y I a b := rfl

/-! #### Rare-corner limit `c → 0⁺` (`6v_perm4.tex:264`) -/

private lemma degenerate_iff_type6_zero {k l N : ℕ} {X : DiscreteGrid k N} {Y : DiscreteGrid l N}
    {I : Matrix (Fin k) (Fin l) Bool} (cfg : SixVertexConfig X Y I) :
    cfg.typeCount .type6 = 0 ↔ ∀ p : DiscreteDomain X Y I, cfg.vtype p ≠ .type6 := by
  rw [SixVertexConfig.typeCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  simp

/-- In a degenerate six-vertex configuration on a convex domain `Ω^{X,Y,I}`, each row `y : Fin N`
contains a unique `.type5` vertex. -/
theorem DegenerateSixVertexConfig.existsUnique_type5_in_row {k l N : ℕ} {X : DiscreteGrid k N}
    {Y : DiscreteGrid l N} {I : Matrix (Fin k) (Fin l) Bool} (hI : IsConvexArray I)
    (cfg : DegenerateSixVertexConfig X Y I) (y : Fin N) :
    ∃! x : Fin N, ∃ hmem : inDiscreteDomain X Y I (x, y),
      cfg.toSixVertexConfig.vtype ⟨(x, y), hmem⟩ = .type5 := by
  obtain ⟨⟨⟨px, py⟩, hp_mem⟩, hpy, hp5⟩ := cfg.toSixVertexConfig.exists_type5_in_row hI y
  dsimp at hpy; subst py
  refine ⟨px, ⟨hp_mem, hp5⟩, ?_⟩
  intro x' ⟨hx'mem, hx'5⟩
  by_contra hne
  wlog hlt : px < x' generalizing px x'
  · exact this x' hx'mem hx'5 px hp_mem hp5 (fun h ↦ hne h.symm)
      (lt_of_le_of_ne (le_of_not_gt hlt) hne)
  have hx'_lt : x'.val < N := x'.isLt
  obtain ⟨ha, hb⟩ := (inDiscreteDomain_row_iff X Y hI px y).mp hp_mem
  obtain ⟨ha', hb'⟩ := (inDiscreteDomain_row_iff X Y hI x' y).mp hx'mem
  have hprop : ∀ d : ℕ, (hd : px.val + d ≤ x'.val) →
      ∀ hmem : inDiscreteDomain X Y I (⟨px.val + d, Nat.lt_of_le_of_lt hd hx'_lt⟩, y),
        (d = 0 → (cfg.toSixVertexConfig.vtype
          ⟨(⟨px.val + d, Nat.lt_of_le_of_lt hd hx'_lt⟩, y), hmem⟩).rightEdge = false) ∧
        (0 < d → (cfg.toSixVertexConfig.vtype
          ⟨(⟨px.val + d, Nat.lt_of_le_of_lt hd hx'_lt⟩, y), hmem⟩).leftEdge = false ∧
          (cfg.toSixVertexConfig.vtype
            ⟨(⟨px.val + d, Nat.lt_of_le_of_lt hd hx'_lt⟩, y), hmem⟩).rightEdge = false) := by
    intro d hd
    induction d with
    | zero =>
      intro hmem
      refine ⟨fun _ ↦ ?_, fun h0 ↦ absurd h0 (lt_irrefl 0)⟩
      have heq : (⟨(⟨px.val + 0, Nat.lt_of_le_of_lt hd hx'_lt⟩, y), hmem⟩ :
          DiscreteDomain X Y I) = ⟨(px, y), hp_mem⟩ := by
        ext <;> simp
      rw [heq, hp5]; rfl
    | succ d ih =>
      intro hmem
      have hd_prev : px.val + d ≤ x'.val := by omega
      have hmem_prev : inDiscreteDomain X Y I
          (⟨px.val + d, Nat.lt_of_le_of_lt hd_prev hx'_lt⟩, y) :=
        (inDiscreteDomain_row_iff X Y hI _ y).mpr ⟨by dsimp; omega, by dsimp; omega⟩
      have hr_prev : (cfg.toSixVertexConfig.vtype
          ⟨(⟨px.val + d, Nat.lt_of_le_of_lt hd_prev hx'_lt⟩, y), hmem_prev⟩).rightEdge = false :=
        if hd0 : d = 0 then (ih hd_prev hmem_prev).1 hd0
        else ((ih hd_prev hmem_prev).2 (Nat.pos_of_ne_zero hd0)).2
      have hcomp := cfg.toSixVertexConfig.horiz_compat
        ⟨(⟨px.val + d, Nat.lt_of_le_of_lt hd_prev hx'_lt⟩, y), hmem_prev⟩
        ⟨(⟨px.val + (d + 1), Nat.lt_of_le_of_lt hd hx'_lt⟩, y), hmem⟩ (by dsimp; omega) rfl
      have hl : (cfg.toSixVertexConfig.vtype
          ⟨(⟨px.val + (d + 1), Nat.lt_of_le_of_lt hd hx'_lt⟩, y), hmem⟩).leftEdge = false :=
        hcomp.symm.trans hr_prev
      have hno6 := cfg.no_type6 ⟨(⟨px.val + (d + 1), Nat.lt_of_le_of_lt hd hx'_lt⟩, y), hmem⟩
      have hr : (cfg.toSixVertexConfig.vtype
          ⟨(⟨px.val + (d + 1), Nat.lt_of_le_of_lt hd hx'_lt⟩, y), hmem⟩).rightEdge = false := by
        revert hl hno6
        cases cfg.toSixVertexConfig.vtype
          ⟨(⟨px.val + (d + 1), Nat.lt_of_le_of_lt hd hx'_lt⟩, y), hmem⟩ <;> decide
      exact ⟨fun h0 ↦ absurd h0 (Nat.succ_ne_zero d), fun _ ↦ ⟨hl, hr⟩⟩
  have hd_pos : 0 < x'.val - px.val := Nat.sub_pos_of_lt hlt
  have hsum : px.val + (x'.val - px.val) = x'.val := Nat.add_sub_of_le hlt.le
  have hmem_x' : inDiscreteDomain X Y I
      (⟨px.val + (x'.val - px.val), hsum.symm ▸ hx'_lt⟩, y) := by
    convert hx'mem using 2; ext; simp [hsum]
  have hl_false := ((hprop (x'.val - px.val) hsum.le hmem_x').2 hd_pos).1
  have heq_dom : (⟨(⟨px.val + (x'.val - px.val), hsum.symm ▸ hx'_lt⟩, y), hmem_x'⟩ :
      DiscreteDomain X Y I) = ⟨(x', y), hx'mem⟩ := by
    ext <;> simp [hsum]
  rw [heq_dom, hx'5] at hl_false
  exact Bool.false_ne_true hl_false.symm

/-- In a degenerate six-vertex configuration on a convex domain `Ω^{X,Y,I}`, each column `x : Fin N`
contains a unique `.type5` vertex. -/
theorem DegenerateSixVertexConfig.existsUnique_type5_in_col {k l N : ℕ} {X : DiscreteGrid k N}
    {Y : DiscreteGrid l N} {I : Matrix (Fin k) (Fin l) Bool} (hI : IsConvexArray I)
    (cfg : DegenerateSixVertexConfig X Y I) (x : Fin N) :
    ∃! y : Fin N, ∃ hmem : inDiscreteDomain X Y I (x, y),
      cfg.toSixVertexConfig.vtype ⟨(x, y), hmem⟩ = .type5 := by
  obtain ⟨hlt, hleN⟩ := col_interval_bounds X Y hI x
  set a := Y (colMin I hI (X.blockOf x)).castSucc
  set b := Y (colMax I hI (X.blockOf x)).succ
  have hex : ∃ y : Fin N, ∃ hmem : inDiscreteDomain X Y I (x, y),
      cfg.toSixVertexConfig.vtype ⟨(x, y), hmem⟩ = .type5 := by
    by_contra hno
    push Not at hno
    have hprop : ∀ d : ℕ, (hd : a + d < b) →
        ∃ p : DiscreteDomain X Y I, p.1 = (x, ⟨a + d, Nat.lt_of_lt_of_le hd hleN⟩) ∧
          (cfg.toSixVertexConfig.vtype p).topEdge = false := by
      intro d hd
      induction d with
      | zero =>
        have hmem : inDiscreteDomain X Y I (x, ⟨a + 0, Nat.lt_of_lt_of_le hd hleN⟩) :=
          (inDiscreteDomain_col_iff X Y hI x _).mpr ⟨by dsimp; omega, by dsimp; omega⟩
        let p0 : DiscreteDomain X Y I := ⟨(x, ⟨a + 0, Nat.lt_of_lt_of_le hd hleN⟩), hmem⟩
        have hbot_out : ∀ y' : Fin N, y'.val + 1 = a + 0 → ¬ inDiscreteDomain X Y I (x, y') := by
          intro y' hy' hmem'
          have ha_le := ((inDiscreteDomain_col_iff X Y hI x y').mp hmem').1
          change a ≤ y'.val at ha_le; omega
        have hb_false : (cfg.toSixVertexConfig.vtype p0).bottomEdge = false :=
          cfg.toSixVertexConfig.bottom_bdry p0 hbot_out
        have hne5 : cfg.toSixVertexConfig.vtype p0 ≠ .type5 := hno _ hmem
        have ht_false : (cfg.toSixVertexConfig.vtype p0).topEdge = false := by
          revert hb_false hne5; cases cfg.toSixVertexConfig.vtype p0 <;> decide
        exact ⟨p0, rfl, ht_false⟩
      | succ d ih =>
        obtain ⟨pd, hpd_eq, hpd_t⟩ := ih (by omega)
        have hmem : inDiscreteDomain X Y I (x, ⟨a + (d + 1), Nat.lt_of_lt_of_le hd hleN⟩) :=
          (inDiscreteDomain_col_iff X Y hI x _).mpr ⟨by dsimp; omega, by dsimp; omega⟩
        let p1 : DiscreteDomain X Y I := ⟨(x, ⟨a + (d + 1), Nat.lt_of_lt_of_le hd hleN⟩), hmem⟩
        have hcomp := cfg.toSixVertexConfig.vert_compat pd p1
          (by have := congrArg Prod.fst hpd_eq; dsimp [p1] at this ⊢; exact this)
          (by
            have := congrArg (fun z : Fin N × Fin N ↦ z.2.val) hpd_eq
            dsimp [p1] at this ⊢; omega)
        have hb1 : (cfg.toSixVertexConfig.vtype p1).bottomEdge = false := hcomp.symm.trans hpd_t
        have hne5 : cfg.toSixVertexConfig.vtype p1 ≠ .type5 := hno _ hmem
        have ht1 : (cfg.toSixVertexConfig.vtype p1).topEdge = false := by
          revert hb1 hne5; cases cfg.toSixVertexConfig.vtype p1 <;> decide
        exact ⟨p1, rfl, ht1⟩
    obtain ⟨plast, hplast_eq, hplast_t⟩ := hprop (b - 1 - a) (by omega)
    have htop_out : ∀ y' : Fin N, plast.1.2.val + 1 = y'.val →
        ¬ inDiscreteDomain X Y I (plast.1.1, y') := by
      intro y' hy' hmem'
      have h1 : plast.1.1 = x := congrArg Prod.fst hplast_eq
      have h2 : plast.1.2.val = b - 1 := by
        have := congrArg (fun z : Fin N × Fin N ↦ z.2.val) hplast_eq
        dsimp at this; omega
      rw [h1] at hmem'
      have hlt_b := ((inDiscreteDomain_col_iff X Y hI x y').mp hmem').2
      change y'.val < b at hlt_b; omega
    have ht_true : (cfg.toSixVertexConfig.vtype plast).topEdge = true := by
      refine (cfg.toSixVertexConfig.top_bdry plast htop_out).mpr fun y' hy' ↦ ?_
      have h1 : plast.1.1 = x := congrArg Prod.fst hplast_eq
      have h2 : plast.1.2.val = b - 1 := by
        have := congrArg (fun z : Fin N × Fin N ↦ z.2.val) hplast_eq
        dsimp at this; omega
      rw [h1] at hy'
      have hlt_b := ((inDiscreteDomain_col_iff X Y hI x y').mp hy').2
      change y'.val < b at hlt_b
      exact Fin.le_def.mpr (by omega)
    exact Bool.false_ne_true (hplast_t.symm.trans ht_true)
  obtain ⟨y₀, hy₀⟩ := hex
  refine ⟨y₀, hy₀, fun y' hy' ↦ ?_⟩
  by_contra hne
  wlog hlt_y : y₀ < y' generalizing y₀ y'
  · exact this y' hy' y₀ hy₀ (fun h ↦ hne h.symm)
      (lt_of_le_of_ne (le_of_not_gt hlt_y) hne)
  have hy'_lt : y'.val < N := y'.isLt
  obtain ⟨hy0_mem, hy0_5⟩ := hy₀
  obtain ⟨hy'_mem, hy'_5⟩ := hy'
  obtain ⟨ha0, hb0⟩ := (inDiscreteDomain_col_iff X Y hI x y₀).mp hy0_mem
  obtain ⟨ha1, hb1⟩ := (inDiscreteDomain_col_iff X Y hI x y').mp hy'_mem
  have hprop : ∀ d : ℕ, (hd : y₀.val + d ≤ y'.val) →
      ∀ hmem : inDiscreteDomain X Y I (x, ⟨y₀.val + d, Nat.lt_of_le_of_lt hd hy'_lt⟩),
        (d = 0 → (cfg.toSixVertexConfig.vtype
          ⟨(x, ⟨y₀.val + d, Nat.lt_of_le_of_lt hd hy'_lt⟩), hmem⟩).topEdge = true) ∧
        (0 < d → (cfg.toSixVertexConfig.vtype
          ⟨(x, ⟨y₀.val + d, Nat.lt_of_le_of_lt hd hy'_lt⟩), hmem⟩).bottomEdge = true ∧
          (cfg.toSixVertexConfig.vtype
            ⟨(x, ⟨y₀.val + d, Nat.lt_of_le_of_lt hd hy'_lt⟩), hmem⟩).topEdge = true) := by
    intro d hd
    induction d with
    | zero =>
      intro hmem
      refine ⟨fun _ ↦ ?_, fun h0 ↦ absurd h0 (lt_irrefl 0)⟩
      have heq : (⟨(x, ⟨y₀.val + 0, Nat.lt_of_le_of_lt hd hy'_lt⟩), hmem⟩ :
          DiscreteDomain X Y I) = ⟨(x, y₀), hy0_mem⟩ := by ext <;> simp
      rw [heq, hy0_5]; rfl
    | succ d ih =>
      intro hmem
      have hd_prev : y₀.val + d ≤ y'.val := by omega
      have hmem_prev : inDiscreteDomain X Y I
          (x, ⟨y₀.val + d, Nat.lt_of_le_of_lt hd_prev hy'_lt⟩) :=
        (inDiscreteDomain_col_iff X Y hI x _).mpr ⟨by dsimp; omega, by dsimp; omega⟩
      have ht_prev : (cfg.toSixVertexConfig.vtype
          ⟨(x, ⟨y₀.val + d, Nat.lt_of_le_of_lt hd_prev hy'_lt⟩), hmem_prev⟩).topEdge = true :=
        if hd0 : d = 0 then (ih hd_prev hmem_prev).1 hd0
        else ((ih hd_prev hmem_prev).2 (Nat.pos_of_ne_zero hd0)).2
      have hcomp := cfg.toSixVertexConfig.vert_compat
        ⟨(x, ⟨y₀.val + d, Nat.lt_of_le_of_lt hd_prev hy'_lt⟩), hmem_prev⟩
        ⟨(x, ⟨y₀.val + (d + 1), Nat.lt_of_le_of_lt hd hy'_lt⟩), hmem⟩ rfl (by dsimp; omega)
      have hb : (cfg.toSixVertexConfig.vtype
          ⟨(x, ⟨y₀.val + (d + 1), Nat.lt_of_le_of_lt hd hy'_lt⟩), hmem⟩).bottomEdge = true :=
        hcomp.symm.trans ht_prev
      have hno6 := cfg.no_type6 ⟨(x, ⟨y₀.val + (d + 1), Nat.lt_of_le_of_lt hd hy'_lt⟩), hmem⟩
      have ht : (cfg.toSixVertexConfig.vtype
          ⟨(x, ⟨y₀.val + (d + 1), Nat.lt_of_le_of_lt hd hy'_lt⟩), hmem⟩).topEdge = true := by
        revert hb hno6
        cases cfg.toSixVertexConfig.vtype
          ⟨(x, ⟨y₀.val + (d + 1), Nat.lt_of_le_of_lt hd hy'_lt⟩), hmem⟩ <;> decide
      exact ⟨fun h0 ↦ absurd h0 (Nat.succ_ne_zero d), fun _ ↦ ⟨hb, ht⟩⟩
  have hd_pos : 0 < y'.val - y₀.val := Nat.sub_pos_of_lt hlt_y
  have hsum : y₀.val + (y'.val - y₀.val) = y'.val := Nat.add_sub_of_le hlt_y.le
  have hmem_y' : inDiscreteDomain X Y I
      (x, ⟨y₀.val + (y'.val - y₀.val), hsum.symm ▸ hy'_lt⟩) := by
    convert hy'_mem using 2; ext; simp [hsum]
  have hb_true := ((hprop (y'.val - y₀.val) hsum.le hmem_y').2 hd_pos).1
  have heq_dom : (⟨(x, ⟨y₀.val + (y'.val - y₀.val), hsum.symm ▸ hy'_lt⟩), hmem_y'⟩ :
      DiscreteDomain X Y I) = ⟨(x, y'), hy'_mem⟩ := by
    ext <;> simp [hsum]
  rw [heq_dom, hy'_5] at hb_true
  exact Bool.false_ne_true hb_true

/-- Every degenerate six-vertex configuration on a convex domain `Ω^{X,Y,I}` has `typeCount .type5 =
N` and `typeCount .type6 = 0`. -/
theorem DegenerateSixVertexConfig.typeCount_type5_and_type6 {k l N : ℕ} {X : DiscreteGrid k N}
    {Y : DiscreteGrid l N} {I : Matrix (Fin k) (Fin l) Bool} (hI : IsConvexArray I)
    (cfg : DegenerateSixVertexConfig X Y I) :
    cfg.toSixVertexConfig.typeCount .type5 = N ∧ cfg.toSixVertexConfig.typeCount .type6 = 0 := by
  have h6 : cfg.toSixVertexConfig.typeCount .type6 = 0 :=
    (degenerate_iff_type6_zero cfg.toSixVertexConfig).mpr cfg.no_type6
  refine ⟨?_, h6⟩
  have hge := cfg.toSixVertexConfig.card_le_type5 hI
  have hle : cfg.toSixVertexConfig.typeCount .type5 ≤ N := by
    have hinj : Set.InjOn (fun p : DiscreteDomain X Y I ↦ p.1.2)
        (↑(Finset.univ.filter fun p : DiscreteDomain X Y I ↦
          cfg.toSixVertexConfig.vtype p = .type5)) := by
      rintro ⟨⟨x₁, y₁⟩, hm₁⟩ hp₁ ⟨⟨x₂, y₂⟩, hm₂⟩ hp₂ hy
      dsimp at hy; subst hy
      have h1 := (Finset.mem_filter.mp hp₁).2
      have h2 := (Finset.mem_filter.mp hp₂).2
      have hx : x₁ = x₂ :=
        (cfg.existsUnique_type5_in_row hI y₁).unique ⟨hm₁, h1⟩ ⟨hm₂, h2⟩
      exact Subtype.ext (Prod.ext hx rfl)
    calc cfg.toSixVertexConfig.typeCount .type5
        = ((Finset.univ.filter fun p : DiscreteDomain X Y I ↦
            cfg.toSixVertexConfig.vtype p = .type5).image (fun p ↦ p.1.2)).card :=
          (Finset.card_image_of_injOn hinj).symm
      _ ≤ (Finset.univ : Finset (Fin N)).card := Finset.card_le_card (Finset.subset_univ _)
      _ = N := Fintype.card_fin N
  omega

/-- Every degenerate six-vertex weight is strictly positive when `a > 0` and `b > 0`. -/
theorem degenerateSixVertexWeight_pos {k l N : ℕ} {X : DiscreteGrid k N} {Y : DiscreteGrid l N}
    {I : Matrix (Fin k) (Fin l) Bool} {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (cfg : DegenerateSixVertexConfig X Y I) :
    0 < degenerateSixVertexWeight a b cfg := by
  rw [degenerateSixVertexWeight_def, sixVertexWeight_eq_prod_domain]
  refine Finset.prod_pos fun p _ ↦ ?_
  have hno6 := cfg.no_type6 p
  revert hno6; cases cfg.toSixVertexConfig.vtype p <;> simp [degenerateVertexWeight, ha, hb]

/-- `degenerateSixVertexPartitionFun` is strictly positive when `a > 0`, `b > 0`, and at least one
degenerate configuration exists. -/
theorem degenerateSixVertexPartitionFun_pos {k l N : ℕ} {X : DiscreteGrid k N}
    {Y : DiscreteGrid l N} {I : Matrix (Fin k) (Fin l) Bool} {a b : ℝ}
    (hne : Nonempty (DegenerateSixVertexConfig X Y I)) (ha : 0 < a) (hb : 0 < b) :
    0 < degenerateSixVertexPartitionFun X Y I a b :=
  Finset.sum_pos (fun cfg _ ↦ degenerateSixVertexWeight_pos ha hb cfg) Finset.univ_nonempty

/-- **Rare-corner degeneration limit (`6v_perm4.tex:264`)**: on any convex domain `Ω^{X,Y,I}` with
`a > 0`, `b > 0`, and at least one degenerate configuration, as `c → 0⁺` the symmetric six-vertex
probability measure `(a, a, b, b, c, c)` converges to `degenerateSixVertexProb` `(a, a, b, b, 1,
0)`. -/
theorem tendsto_sixVertexProb_degenerate {k l N : ℕ} (X : DiscreteGrid k N) (Y : DiscreteGrid l N)
    {I : Matrix (Fin k) (Fin l) Bool} (hI : IsConvexArray I)
    (hne : Nonempty (DegenerateSixVertexConfig X Y I)) {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (S : Set (SixVertexConfig X Y I)) :
    Tendsto (fun c : ℝ ↦ sixVertexProb X Y I (symmetricVertexWeight a b c) S)
      (𝓝[>] 0) (𝓝 (degenerateSixVertexProb X Y I a b
        (DegenerateSixVertexConfig.toSixVertexConfig ⁻¹' S))) := by
  -- Factor `c ^ N` out of every configuration's weight.
  let baseWt : SixVertexConfig X Y I → ℝ := fun cfg ↦
    a ^ (cfg.typeCount .type1 + cfg.typeCount .type2) *
      b ^ (cfg.typeCount .type3 + cfg.typeCount .type4)
  have hsym_wt : ∀ (c : ℝ) (cfg : SixVertexConfig X Y I),
      sixVertexWeight (symmetricVertexWeight a b c) cfg =
        c ^ N * (c ^ (cfg.typeCount .type5 + cfg.typeCount .type6 - N) * baseWt cfg) := by
    intro c cfg
    have hge := (cfg.corner_count_ge_and_eq_iff hI).1
    have hexp : N + (cfg.typeCount .type5 + cfg.typeCount .type6 - N) =
        cfg.typeCount .type5 + cfg.typeCount .type6 := Nat.add_sub_of_le hge
    have huniv : (Finset.univ : Finset SixVertexType) =
        {.type1, .type2, .type3, .type4, .type5, .type6} := rfl
    rw [sixVertexWeight_def, huniv]
    simp only [Finset.mem_insert, Finset.mem_singleton, reduceCtorEq, or_self, not_false_eq_true,
      Finset.prod_insert, Finset.prod_singleton, symmetricVertexWeight]
    have hc_eq : c ^ cfg.typeCount .type5 * c ^ cfg.typeCount .type6 =
        c ^ N * c ^ (cfg.typeCount .type5 + cfg.typeCount .type6 - N) := by
      rw [← pow_add, ← pow_add, hexp]
    dsimp [baseWt]; simp only [pow_add]
    linear_combination (a ^ cfg.typeCount .type1 * a ^ cfg.typeCount .type2 *
      b ^ cfg.typeCount .type3 * b ^ cfg.typeCount .type4) * hc_eq
  have hdeg_wt : ∀ d : DegenerateSixVertexConfig X Y I,
      degenerateSixVertexWeight a b d = baseWt d.toSixVertexConfig := fun d ↦ by
    obtain ⟨h5, h6⟩ := d.typeCount_type5_and_type6 hI
    have huniv : (Finset.univ : Finset SixVertexType) =
        {.type1, .type2, .type3, .type4, .type5, .type6} := rfl
    rw [degenerateSixVertexWeight_def, sixVertexWeight_def, huniv]
    simp only [Finset.mem_insert, Finset.mem_singleton, reduceCtorEq, or_self, not_false_eq_true,
      Finset.prod_insert, Finset.prod_singleton, degenerateVertexWeight, h6, pow_zero, one_pow,
      mul_one]
    dsimp [baseWt]; simp only [pow_add]; ring
  let scaledWt : ℝ → SixVertexConfig X Y I → ℝ := fun c cfg ↦
    c ^ (cfg.typeCount .type5 + cfg.typeCount .type6 - N) * baseWt cfg
  have htend_cfg : ∀ cfg : SixVertexConfig X Y I,
      Tendsto (fun c : ℝ ↦ scaledWt c cfg) (𝓝 0)
        (𝓝 (if cfg.typeCount .type6 = 0 then baseWt cfg else 0)) := fun cfg ↦ by
    by_cases h6 : cfg.typeCount .type6 = 0
    · let hd : DegenerateSixVertexConfig X Y I :=
        ⟨cfg, (degenerate_iff_type6_zero cfg).mp h6⟩
      have h5 : cfg.typeCount .type5 = N := (hd.typeCount_type5_and_type6 hI).1
      simp only [scaledWt, h5, h6, add_zero, Nat.sub_self, pow_zero, one_mul, ↓reduceIte]
      exact tendsto_const_nhds
    · have hge := cfg.card_le_type5 hI
      have hsub_ne : cfg.typeCount .type5 + cfg.typeCount .type6 - N ≠ 0 := by omega
      simp only [scaledWt, h6, ↓reduceIte]
      have hpow :=
        (continuous_pow (cfg.typeCount .type5 + cfg.typeCount .type6 - N)).tendsto (0 : ℝ)
      rw [zero_pow hsub_ne] at hpow
      simpa only [zero_mul] using hpow.mul_const (baseWt cfg)
  have htend_sum : ∀ (u : Finset (SixVertexConfig X Y I))
      (F : ℝ → SixVertexConfig X Y I → ℝ) (L : SixVertexConfig X Y I → ℝ),
      (∀ cfg ∈ u, Tendsto (fun c ↦ F c cfg) (𝓝 0) (𝓝 (L cfg))) →
      Tendsto (fun c ↦ ∑ cfg ∈ u, F c cfg) (𝓝 0) (𝓝 (∑ cfg ∈ u, L cfg)) := by
    intro u F L hFL
    induction u using Finset.induction with
    | empty => simp
    | insert a u hau ih =>
      simp_rw [Finset.sum_insert hau]
      exact (hFL a (Finset.mem_insert_self a u)).add
        (ih fun b hb ↦ hFL b (Finset.mem_insert_of_mem hb))
  have hsum_deg : ∀ f : SixVertexConfig X Y I → ℝ,
      (∑ cfg : SixVertexConfig X Y I, if cfg.typeCount .type6 = 0 then f cfg else 0) =
        ∑ d : DegenerateSixVertexConfig X Y I, f d.toSixVertexConfig := fun f ↦ by
    rw [← Finset.sum_filter]
    refine Finset.sum_bij (fun cfg hcfg ↦ ⟨cfg, (degenerate_iff_type6_zero cfg).mp
        (Finset.mem_filter.mp hcfg).2⟩)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ h ↦ congrArg DegenerateSixVertexConfig.toSixVertexConfig h)
      (fun d _ ↦ ⟨d.toSixVertexConfig, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (degenerate_iff_type6_zero d.toSixVertexConfig).mpr d.no_type6⟩, rfl⟩)
      (fun _ _ ↦ rfl)
  have hnum_tend : Tendsto (fun c : ℝ ↦ ∑ cfg : SixVertexConfig X Y I,
      S.indicator (scaledWt c) cfg) (𝓝 0)
      (𝓝 (∑ d : DegenerateSixVertexConfig X Y I,
        (DegenerateSixVertexConfig.toSixVertexConfig ⁻¹' S).indicator
          (degenerateSixVertexWeight a b) d)) := by
    have h1 : Tendsto (fun c : ℝ ↦ ∑ cfg : SixVertexConfig X Y I, S.indicator (scaledWt c) cfg)
        (𝓝 0) (𝓝 (∑ cfg : SixVertexConfig X Y I,
          if cfg.typeCount .type6 = 0 then S.indicator baseWt cfg else 0)) := by
      refine htend_sum Finset.univ _ _ fun cfg _ ↦ ?_
      by_cases hS : cfg ∈ S
      · simp only [Set.indicator_of_mem hS]
        simpa [hS] using htend_cfg cfg
      · simp [Set.indicator_of_notMem hS]
    rw [hsum_deg (S.indicator baseWt)] at h1
    convert h1 using 2
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    by_cases hd : d.toSixVertexConfig ∈ S <;> simp [hd, hdeg_wt d]
  have hden_tend : Tendsto (fun c : ℝ ↦ ∑ cfg : SixVertexConfig X Y I, scaledWt c cfg) (𝓝 0)
      (𝓝 (degenerateSixVertexPartitionFun X Y I a b)) := by
    have h1 := htend_sum Finset.univ scaledWt
      (fun cfg ↦ if cfg.typeCount .type6 = 0 then baseWt cfg else 0)
      fun cfg _ ↦ htend_cfg cfg
    rw [hsum_deg baseWt] at h1
    convert h1 using 2
    rw [degenerateSixVertexPartitionFun_def]
    exact Finset.sum_congr rfl fun d _ ↦ hdeg_wt d
  have hZ_ne : degenerateSixVertexPartitionFun X Y I a b ≠ 0 :=
    (degenerateSixVertexPartitionFun_pos hne ha hb).ne'
  have hquot : Tendsto (fun c : ℝ ↦ (∑ cfg : SixVertexConfig X Y I, S.indicator (scaledWt c) cfg) /
      ∑ cfg : SixVertexConfig X Y I, scaledWt c cfg) (𝓝[>] 0)
      (𝓝 (degenerateSixVertexProb X Y I a b
        (DegenerateSixVertexConfig.toSixVertexConfig ⁻¹' S))) := by
    rw [degenerateSixVertexProb_def]
    exact (hnum_tend.div hden_tend hZ_ne).mono_left nhdsWithin_le_nhds
  refine hquot.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with c (hc : 0 < c)
  have hcN : c ^ N ≠ 0 := (pow_pos hc N).ne'
  have hind : ∀ cfg : SixVertexConfig X Y I,
      S.indicator (sixVertexWeight (symmetricVertexWeight a b c)) cfg =
        c ^ N * S.indicator (scaledWt c) cfg := fun cfg ↦ by
    by_cases hS : cfg ∈ S <;> simp [hS, hsym_wt c cfg, scaledWt]
  rw [sixVertexProb_def, sixVertexPartitionFun_def]
  simp_rw [hind, hsym_wt c, ← Finset.mul_sum]
  exact (mul_div_mul_left _ _ hcN).symm

end Papers.arxiv_2408_14446
end

