module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hiroyasu Matsushima, Yusuke Tajima,
   Xiao-Nan Lu, Masakazu Jimbo, "Efficient pooling designs and screening performance in group
   testing for two type defectives", arXiv:2405.09455 (v1), https://arxiv.org/abs/2405.09455v1.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Configuration.LeviGraph
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic
public import Papers.arxiv_2405_09455.PoolingDesign

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Affine Geometry AG(3, q) Pooling Designs and Unique Collinearity

This module formalizes Section V and the `q = 7` design parameters of
Section VI of Matsushima, Tajima, Lu, and Jimbo (`arXiv:2405.09455v1`):

1. **Unique collinearity condition and `C_4`-free bipartite graphs**: any two pools (rows) share
   at most one item (column), characterized via `Configuration.PartialLinear` and shown equivalent
   to the absence of cycles of length `4` (the shortest cycle length `4 ≤ w.length`) in the
   bipartite Levi incidence graph `Configuration.leviGraph`.
2. **3-dimensional finite affine geometry `AG(3, q)` construction**: over any finite field `F` of
   order `q`, points `(y_0, y_1, y_2) ∈ F^3` (`q^3` pools) are partitioned into `q` parallel
   affine planes `P_f` (`y_0 = f`, realized as canonical `AffineSubspace F (AG3Point F)` of
   `q^2` points each), and items are the `q^4` affine lines `L` (`ag3TransversalLineSubspace`)
   intersecting every plane `P_f` in a unique point.
3. **Combinatorial parameters of `M_f` and `M_K`**:
   - Each plane submatrix `M_f` (`q^2 × q^4`) has `q^2` ones per row and `1` one per column.
   - Stacking `k = |K|` plane submatrices yields a `k q^2 × q^4` matrix `M_K` with column weight
     `k`, pairwise column overlap `≤ 1`, `(k - 1)`-disjunctness, unique collinearity, and no
     `4`-cycles.
4. **Two-type `AG(3, q)` pooling designs**: setting `M_A = M_B = M_K` and `M_{AB} = M_{F \ K}`
   (`1 ≤ |K| ≤ q - 1`) yields a `(2, \bar{k})`-separable design uniquely identifying all defectives
   whenever `|D_A ∪ D_B| ≤ k` (and in particular `|D_A| + |D_B| < k`), while `M_A = M_B`
   introduces `4`-cycles in the combined bipartite graph (`COMPSAC_eng_202407.tex:379`).
5. **Concrete `q = 7` (`ZMod 7`) instantiation**: `343` points, `2401` lines, all six designs
   `k ∈ {1, ..., 6}` (`m_A = m_B = 49k`, `m_{AB} = 49(7 - k)`), and `(2, \bar{3})`-separability
   for Design (3) (`m_A = m_B = 147`, `m_{AB} = 196`).

## Main declarations

- `Papers.arxiv_2405_09455.UniqueCollinearity`, `Papers.arxiv_2405_09455.MatrixPool`,
  `Papers.arxiv_2405_09455.MatrixItem`,
  `Papers.arxiv_2405_09455.four_le_cycle_length_matrixLeviGraph`,
  `Papers.arxiv_2405_09455.uniqueCollinearity_iff_partialLinear`,
  `Papers.arxiv_2405_09455.uniqueCollinearity_iff_no_fourCycle`: unique collinearity, shortest
  bipartite cycle length `4`, and `C_4` avoidance in the bipartite incidence graph.
- `Papers.arxiv_2405_09455.AG3Point`, `Papers.arxiv_2405_09455.AG3TransversalLine`,
  `Papers.arxiv_2405_09455.ag3PlanePoint`, `Papers.arxiv_2405_09455.ag3PlaneSubspace`,
  `Papers.arxiv_2405_09455.ag3TransversalLineSubspace`,
  `Papers.arxiv_2405_09455.ag3PlaneSubspace_parallel`,
  `Papers.arxiv_2405_09455.ag3LinePassesThrough`,
  `Papers.arxiv_2405_09455.card_ag3Point`, `Papers.arxiv_2405_09455.card_ag3PlaneSubspace`,
  `Papers.arxiv_2405_09455.card_ag3TransversalLine`,
  `Papers.arxiv_2405_09455.existsUnique_inter_ag3Plane`,
  `Papers.arxiv_2405_09455.existsUnique_ag3Line_of_ne_plane`: points, parallel `AffineSubspace`
  planes, and transversal `AffineSubspace` lines in `AG(3, q)`.
- `Papers.arxiv_2405_09455.ag3PlaneMatrix`, `Papers.arxiv_2405_09455.ag3StackedMatrix`,
  `Papers.arxiv_2405_09455.card_row_ag3PlaneMatrix`,
  `Papers.arxiv_2405_09455.card_col_ag3PlaneMatrix`,
  `Papers.arxiv_2405_09455.card_col_ag3StackedMatrix`,
  `Papers.arxiv_2405_09455.card_inter_col_ag3StackedMatrix_le_one`,
  `Papers.arxiv_2405_09455.isDisjunct_ag3StackedMatrix`,
  `Papers.arxiv_2405_09455.uniqueCollinearity_ag3StackedMatrix`,
  `Papers.arxiv_2405_09455.no_fourCycle_ag3StackedMatrix`: incidence matrices `M_f` and `M_K`,
  row/column weights, disjunctness, and `C_4`-freeness.
- `Papers.arxiv_2405_09455.isTwoTypeSeparable_ag3Design`,
  `Papers.arxiv_2405_09455.unique_twoType_identification_ag3Design_union_le`,
  `Papers.arxiv_2405_09455.unique_twoType_identification_ag3Design`,
  `Papers.arxiv_2405_09455.exists_fourCycle_combined_ag3Design`: two-type `AG(3, q)` pooling
  design theorems and combined-graph `4`-cycle obstruction when `M_A = M_B`.
- `Papers.arxiv_2405_09455.ag3Design_zmodSeven_instantiation`,
  `Papers.arxiv_2405_09455.ag3Design_zmodSeven_allSixDesigns`: non-vacuity witnesses on `ZMod 7`.

## Source correspondence

- `COMPSAC_eng_202407.tex` Section V (`\label{sec:design}`, `lines 305-348`) and Section VI
  (`lines 355-360`, `379`).

## Formalization Notes

- None.
-/

public section

namespace Papers.arxiv_2405_09455

/-- Unique collinearity condition: any two distinct pools (rows) in `M` share at most one item
(column) with `1`s in common (`COMPSAC_eng_202407.tex:315-316`). -/
def UniqueCollinearity {κ ι : Type*} [Fintype ι] (M : Matrix κ ι Bool) : Prop :=
  ∀ i₁ i₂ : κ, i₁ ≠ i₂ →
    (Finset.univ.filter fun j : ι ↦ M i₁ j = true ∧ M i₂ j = true).card ≤ 1

/-- Pool vertex wrapper for viewing `M : Matrix κ ι Bool` as a point-line configuration. -/
@[ext]
structure MatrixPool {κ ι : Type*} (M : Matrix κ ι Bool) where
  /-- Row index in `κ`. -/
  row : κ

/-- Decidable equality on `MatrixPool M` inherited from `κ`. -/
instance instDecidableEqMatrixPool {κ ι : Type*} [DecidableEq κ] (M : Matrix κ ι Bool) :
    DecidableEq (MatrixPool M) :=
  fun a b ↦ decidable_of_iff (a.row = b.row) MatrixPool.ext_iff.symm

/-- Item vertex wrapper for viewing `M : Matrix κ ι Bool` as a point-line configuration. -/
@[ext]
structure MatrixItem {κ ι : Type*} (M : Matrix κ ι Bool) where
  /-- Column index in `ι`. -/
  col : ι

/-- Decidable equality on `MatrixItem M` inherited from `ι`. -/
instance instDecidableEqMatrixItem {κ ι : Type*} [DecidableEq ι] (M : Matrix κ ι Bool) :
    DecidableEq (MatrixItem M) :=
  fun a b ↦ decidable_of_iff (a.col = b.col) MatrixItem.ext_iff.symm

/-- Incidence membership of `MatrixPool M` in `MatrixItem M` given by `M i.row j.col = true`. -/
instance instMembershipMatrixPoolItem {κ ι : Type*} (M : Matrix κ ι Bool) :
    Membership (MatrixPool M) (MatrixItem M) where
  mem j i := M i.row j.col = true

/-- Unique collinearity of `M` is equivalent to `Configuration.PartialLinear` on its pool-item
incidence configuration. -/
theorem uniqueCollinearity_iff_partialLinear {κ ι : Type*} [Fintype ι]
    (M : Matrix κ ι Bool) :
    UniqueCollinearity M ↔ Configuration.PartialLinear (MatrixPool M) (MatrixItem M) := by
  rw [Configuration.partialLinear_iff]
  unfold UniqueCollinearity
  constructor
  · intro huc p₁ p₂ l₁ l₂ h₁₁ h₂₁ h₁₂ h₂₂
    by_cases hp : p₁ = p₂
    · exact Or.inl hp
    · right
      have hrow : p₁.row ≠ p₂.row := fun h ↦ hp (MatrixPool.ext h)
      have hcard := huc p₁.row p₂.row hrow
      rw [Finset.card_le_one] at hcard
      have hm₁ : l₁.col ∈ Finset.univ.filter fun j : ι ↦ M p₁.row j = true ∧ M p₂.row j = true :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, h₁₁, h₂₁⟩
      have hm₂ : l₂.col ∈ Finset.univ.filter fun j : ι ↦ M p₁.row j = true ∧ M p₂.row j = true :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, h₁₂, h₂₂⟩
      exact MatrixItem.ext (hcard l₁.col hm₁ l₂.col hm₂)
  · intro hpl i₁ i₂ hne
    rw [Finset.card_le_one]
    intro j₁ hj₁ j₂ hj₂
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj₁ hj₂
    rcases hpl (p₁ := ⟨i₁⟩) (p₂ := ⟨i₂⟩) (l₁ := ⟨j₁⟩) (l₂ := ⟨j₂⟩)
      hj₁.1 hj₁.2 hj₂.1 hj₂.2 with hp | hl
    · exact False.elim (hne (congrArg MatrixPool.row hp))
    · exact congrArg MatrixItem.col hl

/-- Every cycle in the bipartite Levi incidence graph of `M` has length at least `4`
(`COMPSAC_eng_202407.tex:312`). -/
theorem four_le_cycle_length_matrixLeviGraph {κ ι : Type*} (M : Matrix κ ι Bool)
    {u : MatrixPool M ⊕ MatrixItem M}
    {w : (Configuration.leviGraph (MatrixPool M) (MatrixItem M)).Walk u u}
    (hw : w.IsCycle) :
    4 ≤ w.length :=
  Configuration.four_le_length_of_isCycle_leviGraph hw

/-- Unique collinearity of `M` holds if and only if its bipartite Levi incidence graph
`Configuration.leviGraph` contains no cycle of length `4`. -/
theorem uniqueCollinearity_iff_no_fourCycle {κ ι : Type*} [Fintype ι]
    (M : Matrix κ ι Bool) :
    UniqueCollinearity M ↔
      ∀ (u : MatrixPool M ⊕ MatrixItem M)
        (w : (Configuration.leviGraph (MatrixPool M) (MatrixItem M)).Walk u u),
        w.IsCycle → w.length ≠ 4 :=
  (uniqueCollinearity_iff_partialLinear M).trans
    Configuration.forall_isCycle_length_ne_four_leviGraph_iff_partialLinear.symm

/-- A point `(y_0, y_1, y_2)` in the 3-dimensional affine geometry `AG(3, q)` over `F`. -/
abbrev AG3Point (F : Type*) := F × F × F

/-- A transversal line `((a_1, b_1), (a_2, b_2))` in `AG(3, q)` parameterized by
`y_0 ↦ (y_0, a_1 * y_0 + b_1, a_2 * y_0 + b_2)`, intersecting each parallel plane `y_0 = f` in a
unique point. -/
abbrev AG3TransversalLine (F : Type*) := (F × F) × (F × F)

/-- Embed `(y_1, y_2) ∈ F × F` into the parallel plane `P_f = {(f, y_1, y_2)}` of `AG(3, q)`. -/
def ag3PlanePoint {F : Type*} (f : F) (p : F × F) : AG3Point F :=
  (f, p.1, p.2)

/-- The canonical 2-dimensional `AffineSubspace F (AG3Point F)` representing the parallel plane
`P_f = {(y_0, y_1, y_2) ∈ F^3 | y_0 = f}` (`COMPSAC_eng_202407.tex:325`). -/
def ag3PlaneSubspace {F : Type*} [CommRing F] (f : F) : AffineSubspace F (AG3Point F) :=
  AffineSubspace.mk' (f, 0, 0) (LinearMap.ker (LinearMap.fst F F (F × F)))

@[simp]
lemma mem_ag3PlaneSubspace_iff {F : Type*} [CommRing F] (f : F) (pt : AG3Point F) :
    pt ∈ ag3PlaneSubspace f ↔ pt.1 = f := by
  rw [ag3PlaneSubspace, AffineSubspace.mem_mk', vsub_eq_sub, LinearMap.mem_ker]
  dsimp [LinearMap.fst]
  exact sub_eq_zero

/-- Any two planes `P_{f₁}` and `P_{f₂}` in `AG(3, q)` are parallel `AffineSubspace`s
(`COMPSAC_eng_202407.tex:325`). -/
theorem ag3PlaneSubspace_parallel {F : Type*} [CommRing F] (f₁ f₂ : F) :
    (ag3PlaneSubspace f₁).Parallel (ag3PlaneSubspace f₂) := by
  rw [AffineSubspace.parallel_iff_direction_eq_and_eq_bot_iff_eq_bot]
  refine ⟨by simp [ag3PlaneSubspace], ?_⟩
  have h1 : ag3PlaneSubspace f₁ ≠ ⊥ := by
    intro h
    have hm : (f₁, (0 : F), (0 : F)) ∈ ag3PlaneSubspace f₁ := by simp
    rw [h] at hm
    exact AffineSubspace.notMem_bot F (AG3Point F) _ hm
  have h2 : ag3PlaneSubspace f₂ ≠ ⊥ := by
    intro h
    have hm : (f₂, (0 : F), (0 : F)) ∈ ag3PlaneSubspace f₂ := by simp
    rw [h] at hm
    exact AffineSubspace.notMem_bot F (AG3Point F) _ hm
  simp [h1, h2]

/-- Incidence predicate stating that transversal line `ℓ` passes through point `pt` in
`AG(3, q)`. -/
def ag3LinePassesThrough {F : Type*} [Ring F]
    (ℓ : AG3TransversalLine F) (pt : AG3Point F) : Prop :=
  ℓ.1.1 * pt.1 + ℓ.1.2 = pt.2.1 ∧ ℓ.2.1 * pt.1 + ℓ.2.2 = pt.2.2

/-- The canonical 1-dimensional `AffineSubspace F (AG3Point F)` traced by transversal line `ℓ`. -/
def ag3TransversalLineSubspace {F : Type*} [CommRing F]
    (ℓ : AG3TransversalLine F) : AffineSubspace F (AG3Point F) :=
  AffineSubspace.mk' (0, ℓ.1.2, ℓ.2.2) (Submodule.span F {(1, ℓ.1.1, ℓ.2.1)})

/-- Membership in `ag3TransversalLineSubspace ℓ` coincides with `ag3LinePassesThrough ℓ`. -/
lemma mem_ag3TransversalLineSubspace_iff {F : Type*} [CommRing F]
    (ℓ : AG3TransversalLine F) (pt : AG3Point F) :
    pt ∈ ag3TransversalLineSubspace ℓ ↔ ag3LinePassesThrough ℓ pt := by
  rcases pt with ⟨y₀, y₁, y₂⟩
  rw [ag3TransversalLineSubspace, AffineSubspace.mem_mk', vsub_eq_sub,
    Submodule.mem_span_singleton]
  simp only [Prod.smul_mk, smul_eq_mul, mul_one, Prod.ext_iff, Prod.fst_sub, Prod.snd_sub,
    sub_zero, ag3LinePassesThrough]
  constructor
  · rintro ⟨t, ⟨ht, h1, h2⟩⟩
    exact ⟨by linear_combination -ht * ℓ.1.1 + h1, by linear_combination -ht * ℓ.2.1 + h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨y₀, ⟨rfl, by linear_combination h1, by linear_combination h2⟩⟩

instance instDecidableAg3LinePassesThrough {F : Type*} [Ring F] [DecidableEq F]
    (ℓ : AG3TransversalLine F) (pt : AG3Point F) : Decidable (ag3LinePassesThrough ℓ pt) :=
  inferInstanceAs
    (Decidable (ℓ.1.1 * pt.1 + ℓ.1.2 = pt.2.1 ∧ ℓ.2.1 * pt.1 + ℓ.2.2 = pt.2.2))

/-- `AG(3, q)` has `q^3` points. -/
theorem card_ag3Point (F : Type*) [Fintype F] :
    Fintype.card (AG3Point F) = Fintype.card F ^ 3 := by
  simp [AG3Point, pow_succ, mul_assoc]

/-- Each parallel plane `P_f` (`ag3PlaneSubspace f`) in `AG(3, q)` consists of `q^2` points
(`COMPSAC_eng_202407.tex:325`). -/
theorem card_ag3PlaneSubspace (F : Type*) [CommRing F] [Fintype F] [DecidableEq F] (f : F) :
    (Finset.univ.filter fun pt : AG3Point F ↦ pt.1 = f).card = Fintype.card F ^ 2 ∧
    ∀ pt : AG3Point F, pt ∈ ag3PlaneSubspace f ↔ pt.1 = f := by
  refine ⟨?_, mem_ag3PlaneSubspace_iff f⟩
  let e : {pt : AG3Point F // pt.1 = f} ≃ (F × F) :=
    { toFun := fun pt ↦ pt.1.2
      invFun := fun p ↦ ⟨ag3PlanePoint f p, rfl⟩
      left_inv := by
        rintro ⟨⟨y₀, y₁, y₂⟩, hy₀⟩
        dsimp at hy₀
        subst hy₀
        rfl
      right_inv := fun _ ↦ rfl }
  rw [← Fintype.card_subtype, Fintype.card_congr e, Fintype.card_prod, sq]

/-- The set `L` of transversal lines in `AG(3, q)` has cardinality `q^4`. -/
theorem card_ag3TransversalLine (F : Type*) [Fintype F] :
    Fintype.card (AG3TransversalLine F) = Fintype.card F ^ 4 := by
  simp [AG3TransversalLine, pow_succ, mul_assoc]

/-- Every transversal line `ℓ ∈ L` intersects each parallel plane `P_f` at a unique point. -/
theorem existsUnique_inter_ag3Plane {F : Type*} [Ring F]
    (ℓ : AG3TransversalLine F) (f : F) :
    ∃! p : F × F, ag3LinePassesThrough ℓ (ag3PlanePoint f p) := by
  refine ⟨(ℓ.1.1 * f + ℓ.1.2, ℓ.2.1 * f + ℓ.2.2), ⟨rfl, rfl⟩, ?_⟩
  rintro ⟨y₁, y₂⟩ ⟨hy₁, hy₂⟩
  dsimp [ag3LinePassesThrough, ag3PlanePoint] at hy₁ hy₂
  ext
  · exact hy₁.symm
  · exact hy₂.symm

/-- Two points on distinct parallel planes `f₁ ≠ f₂` determine a unique transversal line in `L`. -/
theorem existsUnique_ag3Line_of_ne_plane {F : Type*} [Field F]
    {f₁ f₂ : F} (hf : f₁ ≠ f₂) (p₁ p₂ : F × F) :
    ∃! ℓ : AG3TransversalLine F,
      ag3LinePassesThrough ℓ (ag3PlanePoint f₁ p₁) ∧
      ag3LinePassesThrough ℓ (ag3PlanePoint f₂ p₂) := by
  have hdiff : f₂ - f₁ ≠ 0 := sub_ne_zero.mpr hf.symm
  let a₁ : F := (p₂.1 - p₁.1) * (f₂ - f₁)⁻¹
  let b₁ : F := p₁.1 - a₁ * f₁
  let a₂ : F := (p₂.2 - p₁.2) * (f₂ - f₁)⁻¹
  let b₂ : F := p₁.2 - a₂ * f₁
  refine ⟨((a₁, b₁), (a₂, b₂)), ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, ?_⟩
  · dsimp [ag3LinePassesThrough, ag3PlanePoint, a₁, b₁]
    ring
  · dsimp [ag3LinePassesThrough, ag3PlanePoint, a₂, b₂]
    ring
  · dsimp [ag3LinePassesThrough, ag3PlanePoint, a₁, b₁]
    have h1 : (p₂.1 - p₁.1) * (f₂ - f₁)⁻¹ * f₂ + (p₁.1 - (p₂.1 - p₁.1) * (f₂ - f₁)⁻¹ * f₁) =
        (p₂.1 - p₁.1) * ((f₂ - f₁)⁻¹ * (f₂ - f₁)) + p₁.1 := by ring
    rw [h1, inv_mul_cancel₀ hdiff, mul_one, sub_add_cancel]
  · dsimp [ag3LinePassesThrough, ag3PlanePoint, a₂, b₂]
    have h2 : (p₂.2 - p₁.2) * (f₂ - f₁)⁻¹ * f₂ + (p₁.2 - (p₂.2 - p₁.2) * (f₂ - f₁)⁻¹ * f₁) =
        (p₂.2 - p₁.2) * ((f₂ - f₁)⁻¹ * (f₂ - f₁)) + p₁.2 := by ring
    rw [h2, inv_mul_cancel₀ hdiff, mul_one, sub_add_cancel]
  · rintro ⟨⟨a₁', b₁'⟩, ⟨a₂', b₂'⟩⟩ ⟨⟨h11, h12⟩, ⟨h21, h22⟩⟩
    dsimp [ag3LinePassesThrough, ag3PlanePoint] at h11 h12 h21 h22
    have ha₁ : a₁' = a₁ := by
      have hsub : a₁' * (f₂ - f₁) = p₂.1 - p₁.1 := by linear_combination h21 - h11
      calc
        a₁' = a₁' * (f₂ - f₁) * (f₂ - f₁)⁻¹ := (mul_inv_cancel_right₀ hdiff a₁').symm
        _ = (p₂.1 - p₁.1) * (f₂ - f₁)⁻¹ := by rw [hsub]
    have hb₁ : b₁' = b₁ := by
      dsimp [b₁]
      linear_combination h11 - f₁ * ha₁
    have ha₂ : a₂' = a₂ := by
      have hsub : a₂' * (f₂ - f₁) = p₂.2 - p₁.2 := by linear_combination h22 - h12
      calc
        a₂' = a₂' * (f₂ - f₁) * (f₂ - f₁)⁻¹ := (mul_inv_cancel_right₀ hdiff a₂').symm
        _ = (p₂.2 - p₁.2) * (f₂ - f₁)⁻¹ := by rw [hsub]
    have hb₂ : b₂' = b₂ := by
      dsimp [b₂]
      linear_combination h12 - f₁ * ha₂
    ext <;> simp [ha₁, hb₁, ha₂, hb₂]

/-- The `q^2 × q^4` point-line incidence submatrix `M_f` on parallel plane `P_f`. -/
def ag3PlaneMatrix (F : Type*) [Ring F] [DecidableEq F] (f : F) :
    Matrix (F × F) (AG3TransversalLine F) Bool :=
  Matrix.of fun p ℓ ↦ decide (ag3LinePassesThrough ℓ (ag3PlanePoint f p))

@[simp]
lemma ag3PlaneMatrix_apply {F : Type*} [Ring F] [DecidableEq F]
    (f : F) (p : F × F) (ℓ : AG3TransversalLine F) :
    ag3PlaneMatrix F f p ℓ = decide (ag3LinePassesThrough ℓ (ag3PlanePoint f p)) := by
  simp [ag3PlaneMatrix]

/-- The `|K| q^2 × q^4` incidence matrix `M_K` obtained by stacking `M_f` for `f ∈ K`. -/
def ag3StackedMatrix (F : Type*) [Ring F] [DecidableEq F] (K : Finset F) :
    Matrix (K × (F × F)) (AG3TransversalLine F) Bool :=
  Matrix.of fun r ℓ ↦ ag3PlaneMatrix F r.1.1 r.2 ℓ

@[simp]
lemma ag3StackedMatrix_apply {F : Type*} [Ring F] [DecidableEq F]
    (K : Finset F) (r : K × (F × F)) (ℓ : AG3TransversalLine F) :
    ag3StackedMatrix F K r ℓ = ag3PlaneMatrix F r.1.1 r.2 ℓ := by
  simp [ag3StackedMatrix]

/-- Every row of `M_f` contains `q^2` ones (`COMPSAC_eng_202407.tex:337`). -/
theorem card_row_ag3PlaneMatrix (F : Type*) [Ring F] [Fintype F] [DecidableEq F]
    (f : F) (p : F × F) :
    (Finset.univ.filter fun ℓ : AG3TransversalLine F ↦ ag3PlaneMatrix F f p ℓ = true).card =
      Fintype.card F ^ 2 := by
  let e : {ℓ : AG3TransversalLine F // ag3PlaneMatrix F f p ℓ = true} ≃ (F × F) :=
    { toFun := fun ℓ ↦ (ℓ.1.1.1, ℓ.1.2.1)
      invFun := fun a ↦
        ⟨((a.1, p.1 - a.1 * f), (a.2, p.2 - a.2 * f)), by
          simp [ag3LinePassesThrough, ag3PlanePoint]⟩
      left_inv := by
        rintro ⟨⟨⟨a₁, b₁⟩, ⟨a₂, b₂⟩⟩, hℓ⟩
        simp only [ag3PlaneMatrix_apply] at hℓ
        have hℓ' := of_decide_eq_true hℓ
        dsimp [ag3LinePassesThrough, ag3PlanePoint] at hℓ'
        ext
        · rfl
        · dsimp
          rw [← hℓ'.1, add_sub_cancel_left]
        · rfl
        · dsimp
          rw [← hℓ'.2, add_sub_cancel_left]
      right_inv := fun _ ↦ rfl }
  have hsub :
      (Finset.univ.filter fun ℓ : AG3TransversalLine F ↦ ag3PlaneMatrix F f p ℓ = true).card =
        Fintype.card {ℓ : AG3TransversalLine F // ag3PlaneMatrix F f p ℓ = true} := by
    rw [Fintype.card_subtype]
  rw [hsub, Fintype.card_congr e, Fintype.card_prod, sq]

/-- Every column of `M_f` contains exactly `1` one (`COMPSAC_eng_202407.tex:337`). -/
theorem card_col_ag3PlaneMatrix (F : Type*) [Ring F] [Fintype F] [DecidableEq F]
    (f : F) (ℓ : AG3TransversalLine F) :
    (itemSupport (ag3PlaneMatrix F f) ℓ).card = 1 := by
  have heq : itemSupport (ag3PlaneMatrix F f) ℓ =
      {(ℓ.1.1 * f + ℓ.1.2, ℓ.2.1 * f + ℓ.2.2)} := by
    ext ⟨y₁, y₂⟩
    simp only [mem_itemSupport_iff, ag3PlaneMatrix_apply, decide_eq_true_iff,
      Finset.mem_singleton, Prod.mk.injEq]
    dsimp [ag3LinePassesThrough, ag3PlanePoint]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1.symm, h2.symm⟩, fun ⟨h1, h2⟩ ↦ ⟨h1.symm, h2.symm⟩⟩
  rw [heq, Finset.card_singleton]

/-- Every column of `M_K` contains `|K|` ones (`COMPSAC_eng_202407.tex:340`). -/
theorem card_col_ag3StackedMatrix (F : Type*) [Ring F] [Fintype F] [DecidableEq F]
    (K : Finset F) (ℓ : AG3TransversalLine F) :
    (itemSupport (ag3StackedMatrix F K) ℓ).card = K.card := by
  let e : {r : K × (F × F) // ag3StackedMatrix F K r ℓ = true} ≃ K :=
    { toFun := fun r ↦ r.1.1
      invFun := fun f ↦
        ⟨(f, (ℓ.1.1 * f.1 + ℓ.1.2, ℓ.2.1 * f.1 + ℓ.2.2)), by
          simp [ag3LinePassesThrough, ag3PlanePoint]⟩
      left_inv := by
        rintro ⟨⟨f, ⟨y₁, y₂⟩⟩, hr⟩
        simp only [ag3StackedMatrix_apply, ag3PlaneMatrix_apply] at hr
        have hr' := of_decide_eq_true hr
        dsimp [ag3LinePassesThrough, ag3PlanePoint] at hr'
        ext
        · rfl
        · exact hr'.1
        · exact hr'.2
      right_inv := fun _ ↦ rfl }
  have hsub :
      (itemSupport (ag3StackedMatrix F K) ℓ).card =
        Fintype.card {r : K × (F × F) // ag3StackedMatrix F K r ℓ = true} := by
    rw [Fintype.card_subtype]
    congr 1
    ext r
    simp
  rw [hsub, Fintype.card_congr e, Fintype.card_coe]

/-- Any two distinct transversal lines `ℓ₁ ≠ ℓ₂` share at most `1` positive entry in `M_K`. -/
theorem card_inter_col_ag3StackedMatrix_le_one (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    (K : Finset F) {ℓ₁ ℓ₂ : AG3TransversalLine F} (hne : ℓ₁ ≠ ℓ₂) :
    (itemSupport (ag3StackedMatrix F K) ℓ₁ ∩ itemSupport (ag3StackedMatrix F K) ℓ₂).card ≤ 1 := by
  rw [Finset.card_le_one]
  rintro ⟨f₁, p₁⟩ h₁ ⟨f₂, p₂⟩ h₂
  simp only [Finset.mem_inter, mem_itemSupport_iff, ag3StackedMatrix_apply,
    ag3PlaneMatrix_apply, decide_eq_true_eq] at h₁ h₂
  by_cases hf : f₁.1 = f₂.1
  · have hfsub : f₁ = f₂ := Subtype.ext hf
    subst hfsub
    have hp : p₁ = p₂ :=
      (existsUnique_inter_ag3Plane ℓ₁ f₁.1).unique h₁.1 h₂.1
    exact Prod.ext rfl hp
  · exfalso
    have huniq := (existsUnique_ag3Line_of_ne_plane hf p₁ p₂).unique
      ⟨h₁.1, h₂.1⟩ ⟨h₁.2, h₂.2⟩
    exact hne huniq

/-- For any `K : Finset F` with `1 ≤ K.card`, the stacked `AG(3, q)` pooling design `M_K` is
`(|K| - 1)`-disjunct (`COMPSAC_eng_202407.tex:340`). -/
theorem isDisjunct_ag3StackedMatrix (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    {K : Finset F} (hK : 1 ≤ K.card) :
    IsDisjunct (ag3StackedMatrix F K) (K.card - 1) := by
  refine isDisjunct_of_card_gt_and_inter_le_one (ag3StackedMatrix F K) (K.card - 1) ?_ ?_
  · intro ℓ
    rw [card_col_ag3StackedMatrix]
    omega
  · intro ℓ₁ ℓ₂ hne
    exact card_inter_col_ag3StackedMatrix_le_one F K hne

/-- Every stacked `AG(3, q)` matrix `M_K` satisfies the unique collinearity condition
(`COMPSAC_eng_202407.tex:320-321`). -/
theorem uniqueCollinearity_ag3StackedMatrix (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    (K : Finset F) :
    UniqueCollinearity (ag3StackedMatrix F K) := by
  intro ⟨f₁, p₁⟩ ⟨f₂, p₂⟩ hne
  rw [Finset.card_le_one]
  intro ℓ₁ h₁ ℓ₂ h₂
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, ag3StackedMatrix_apply,
    ag3PlaneMatrix_apply, decide_eq_true_eq] at h₁ h₂
  by_cases hf : f₁.1 = f₂.1
  · exfalso
    have hfsub : f₁ = f₂ := Subtype.ext hf
    subst hfsub
    have hp : p₁ = p₂ :=
      (existsUnique_inter_ag3Plane ℓ₁ f₁.1).unique h₁.1 h₁.2
    exact hne (Prod.ext rfl hp)
  · exact (existsUnique_ag3Line_of_ne_plane hf p₁ p₂).unique
      ⟨h₁.1, h₁.2⟩ ⟨h₂.1, h₂.2⟩

/-- The bipartite Levi incidence graph of `M_K` contains no cycle of length `4`
(`COMPSAC_eng_202407.tex:314-316`). -/
theorem no_fourCycle_ag3StackedMatrix (F : Type*) [Field F] [Finite F] [DecidableEq F]
    (K : Finset F) :
    ∀ (u : MatrixPool (ag3StackedMatrix F K) ⊕ MatrixItem (ag3StackedMatrix F K))
      (w : (Configuration.leviGraph
        (MatrixPool (ag3StackedMatrix F K)) (MatrixItem (ag3StackedMatrix F K))).Walk u u),
      w.IsCycle → w.length ≠ 4 := by
  cases nonempty_fintype F
  exact (uniqueCollinearity_iff_no_fourCycle (ag3StackedMatrix F K)).mp
    (uniqueCollinearity_ag3StackedMatrix F K)

/-- Two-type `AG(3, q)` pooling design theorem (`COMPSAC_eng_202407.tex:343-345` & `297-298`):
for `K : Finset F` with `1 ≤ K.card` and `K.card ≤ Fintype.card F - 1`, setting
`M_A = M_B = M_K` and `M_{AB} = M_{F \ K}` produces a `(2, \bar{k})`-separable design
(`k = |K|`). -/
theorem isTwoTypeSeparable_ag3Design (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    {K : Finset F} (hK1 : 1 ≤ K.card) (hK2 : K.card ≤ Fintype.card F - 1) :
    IsTwoTypeSeparable
      (ag3StackedMatrix F K)
      (ag3StackedMatrix F K)
      (ag3StackedMatrix F (Finset.univ \ K))
      K.card := by
  have hdisjK : IsDisjunct (ag3StackedMatrix F K) (K.card - 1) :=
    isDisjunct_ag3StackedMatrix F hK1
  have hstack_disj :
      IsDisjunct
        (stackMatrices (ag3StackedMatrix F K) (ag3StackedMatrix F (Finset.univ \ K)))
        K.card := by
    refine isDisjunct_of_card_gt_and_inter_le_one _ K.card ?_ ?_
    · intro ℓ
      have hcard_supp :
          (itemSupport
            (stackMatrices (ag3StackedMatrix F K) (ag3StackedMatrix F (Finset.univ \ K)))
            ℓ).card =
          (itemSupport (ag3StackedMatrix F K) ℓ).card +
          (itemSupport (ag3StackedMatrix F (Finset.univ \ K)) ℓ).card := by
        have hdisj_union :
            itemSupport
              (stackMatrices (ag3StackedMatrix F K) (ag3StackedMatrix F (Finset.univ \ K))) ℓ =
            (itemSupport (ag3StackedMatrix F K) ℓ).map Function.Embedding.inl ∪
            (itemSupport (ag3StackedMatrix F (Finset.univ \ K)) ℓ).map Function.Embedding.inr := by
          ext r
          rcases r with r | r <;> simp
        rw [hdisj_union, Finset.card_union_of_disjoint, Finset.card_map, Finset.card_map]
        rw [Finset.disjoint_left]
        intro r hr1 hr2
        rcases Finset.mem_map.mp hr1 with ⟨a, _, rfl⟩
        rcases Finset.mem_map.mp hr2 with ⟨b, _, h⟩
        cases h
      rw [hcard_supp, card_col_ag3StackedMatrix, card_col_ag3StackedMatrix,
        Finset.card_sdiff, Finset.inter_univ, Finset.card_univ]
      omega
    · intro ℓ₁ ℓ₂ hne
      rw [Finset.card_le_one]
      intro r₁ h₁ r₂ h₂
      simp only [Finset.mem_inter, mem_itemSupport_iff] at h₁ h₂
      let proj :
          (K × (F × F)) ⊕ ((Finset.univ \ K : Finset F) × (F × F)) → F × (F × F)
        | Sum.inl r => (r.1.1, r.2)
        | Sum.inr r => (r.1.1, r.2)
      have hp1 : ag3LinePassesThrough ℓ₁ (ag3PlanePoint (proj r₁).1 (proj r₁).2) ∧
          ag3LinePassesThrough ℓ₂ (ag3PlanePoint (proj r₁).1 (proj r₁).2) := by
        rcases r₁ with ⟨⟨f, hf⟩, p⟩ | ⟨⟨f, hf⟩, p⟩ <;>
          simpa [proj] using h₁
      have hp2 : ag3LinePassesThrough ℓ₁ (ag3PlanePoint (proj r₂).1 (proj r₂).2) ∧
          ag3LinePassesThrough ℓ₂ (ag3PlanePoint (proj r₂).1 (proj r₂).2) := by
        rcases r₂ with ⟨⟨f, hf⟩, p⟩ | ⟨⟨f, hf⟩, p⟩ <;>
          simpa [proj] using h₂
      have hproj_eq : proj r₁ = proj r₂ := by
        by_cases hf : (proj r₁).1 = (proj r₂).1
        · ext
          · exact hf
          · have hq : (proj r₁).2 = (proj r₂).2 :=
              (existsUnique_inter_ag3Plane ℓ₁ (proj r₁).1).unique
                hp1.1 (hf ▸ hp2.1)
            exact congrArg Prod.fst hq
          · have hq : (proj r₁).2 = (proj r₂).2 :=
              (existsUnique_inter_ag3Plane ℓ₁ (proj r₁).1).unique
                hp1.1 (hf ▸ hp2.1)
            exact congrArg Prod.snd hq
        · exfalso
          exact hne ((existsUnique_ag3Line_of_ne_plane hf (proj r₁).2 (proj r₂).2).unique
            ⟨hp1.1, hp2.1⟩ ⟨hp1.2, hp2.2⟩)
      rcases r₁ with ⟨⟨f₁, hf₁⟩, p₁⟩ | ⟨⟨f₁, hf₁⟩, p₁⟩ <;>
        rcases r₂ with ⟨⟨f₂, hf₂⟩, p₂⟩ | ⟨⟨f₂, hf₂⟩, p₂⟩
      · simp only [proj, Prod.mk.injEq] at hproj_eq
        rcases hproj_eq with ⟨rfl, rfl⟩
        rfl
      · simp only [proj, Prod.mk.injEq] at hproj_eq
        rcases hproj_eq with ⟨rfl, _⟩
        exact False.elim ((Finset.mem_sdiff.mp hf₂).2 hf₁)
      · simp only [proj, Prod.mk.injEq] at hproj_eq
        rcases hproj_eq with ⟨rfl, _⟩
        exact False.elim ((Finset.mem_sdiff.mp hf₁).2 hf₂)
      · simp only [proj, Prod.mk.injEq] at hproj_eq
        rcases hproj_eq with ⟨rfl, rfl⟩
        rfl
  exact isTwoTypeSeparable_of hdisjK hdisjK hstack_disj.isBarSeparable hstack_disj.isBarSeparable

/-- Exact two-type noiseless defective identification for the `AG(3, q)` pooling design under
`|D_A ∪ D_B| ≤ |K|` (`COMPSAC_eng_202407.tex:297-298`, `343-345`). -/
theorem unique_twoType_identification_ag3Design_union_le (F : Type*) [Field F] [Fintype F]
    [DecidableEq F] {K : Finset F} (hK1 : 1 ≤ K.card) (hK2 : K.card ≤ Fintype.card F - 1)
    {D_A D_B D'_A D'_B : Finset (AG3TransversalLine F)}
    (htot : (D_A ∪ D_B).card ≤ K.card) (htot' : (D'_A ∪ D'_B).card ≤ K.card)
    (houtA : noiselessOutcome (ag3StackedMatrix F K) D_A =
      noiselessOutcome (ag3StackedMatrix F K) D'_A)
    (houtB : noiselessOutcome (ag3StackedMatrix F K) D_B =
      noiselessOutcome (ag3StackedMatrix F K) D'_B)
    (houtAB : noiselessOutcome (ag3StackedMatrix F (Finset.univ \ K)) (D_A ∪ D_B) =
      noiselessOutcome (ag3StackedMatrix F (Finset.univ \ K)) (D'_A ∪ D'_B)) :
    D_A = D'_A ∧ D_B = D'_B :=
  unique_twoType_identification_of_isTwoTypeSeparable_union_le hK1
    (isTwoTypeSeparable_ag3Design F hK1 hK2) htot htot' houtA houtB houtAB

/-- Exact two-type noiseless defective identification for the `AG(3, q)` pooling design:
whenever `|D_A| + |D_B| < |K|`, both defective sets `D_A` and `D_B` are uniquely recovered. -/
theorem unique_twoType_identification_ag3Design (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    {K : Finset F} (hK1 : 1 ≤ K.card) (hK2 : K.card ≤ Fintype.card F - 1)
    {D_A D_B D'_A D'_B : Finset (AG3TransversalLine F)}
    (htot : D_A.card + D_B.card < K.card) (htot' : D'_A.card + D'_B.card < K.card)
    (houtA : noiselessOutcome (ag3StackedMatrix F K) D_A =
      noiselessOutcome (ag3StackedMatrix F K) D'_A)
    (houtB : noiselessOutcome (ag3StackedMatrix F K) D_B =
      noiselessOutcome (ag3StackedMatrix F K) D'_B)
    (houtAB : noiselessOutcome (ag3StackedMatrix F (Finset.univ \ K)) (D_A ∪ D_B) =
      noiselessOutcome (ag3StackedMatrix F (Finset.univ \ K)) (D'_A ∪ D'_B)) :
    D_A = D'_A ∧ D_B = D'_B :=
  unique_twoType_identification_of_isTwoTypeSeparable
    (isTwoTypeSeparable_ag3Design F hK1 hK2) htot htot' houtA houtB houtAB

/-- When `M_A = M_B = M_K` (`K.Nonempty`), the combined bipartite graph of `(M_A; M_B)` fails
unique collinearity and contains a cycle of length `4` (`COMPSAC_eng_202407.tex:379`). -/
theorem exists_fourCycle_combined_ag3Design (F : Type*) [Field F] [Finite F] [DecidableEq F]
    {K : Finset F} (hK : K.Nonempty) :
    ∃ (u : MatrixPool (stackMatrices (ag3StackedMatrix F K) (ag3StackedMatrix F K)) ⊕
        MatrixItem (stackMatrices (ag3StackedMatrix F K) (ag3StackedMatrix F K)))
      (w : (Configuration.leviGraph
        (MatrixPool (stackMatrices (ag3StackedMatrix F K) (ag3StackedMatrix F K)))
        (MatrixItem (stackMatrices (ag3StackedMatrix F K) (ag3StackedMatrix F K)))).Walk u u),
      w.IsCycle ∧ w.length = 4 := by
  cases nonempty_fintype F
  let Mcomb := stackMatrices (ag3StackedMatrix F K) (ag3StackedMatrix F K)
  have hnot_uc : ¬ UniqueCollinearity Mcomb := by
    intro huc
    rcases hK with ⟨f₀, hf₀⟩
    let r₁ : (K × (F × F)) ⊕ (K × (F × F)) := Sum.inl (⟨f₀, hf₀⟩, (0, 0))
    let r₂ : (K × (F × F)) ⊕ (K × (F × F)) := Sum.inr (⟨f₀, hf₀⟩, (0, 0))
    let ℓ₁ : AG3TransversalLine F := ((0, 0), (0, 0))
    let ℓ₂ : AG3TransversalLine F := ((1, -f₀), (0, 0))
    have hr : r₁ ≠ r₂ := Sum.inl_ne_inr
    have hℓ : ℓ₁ ≠ ℓ₂ := by
      intro h
      have h01 : (0 : F) = 1 := congrArg (fun x : AG3TransversalLine F ↦ x.1.1) h
      exact zero_ne_one h01
    have hcard := huc r₁ r₂ hr
    rw [Finset.card_le_one] at hcard
    have hmem₁ : ℓ₁ ∈ Finset.univ.filter fun j ↦ Mcomb r₁ j = true ∧ Mcomb r₂ j = true := by
      simp [Mcomb, r₁, r₂, ℓ₁, ag3LinePassesThrough, ag3PlanePoint]
    have hmem₂ : ℓ₂ ∈ Finset.univ.filter fun j ↦ Mcomb r₁ j = true ∧ Mcomb r₂ j = true := by
      simp [Mcomb, r₁, r₂, ℓ₂, ag3LinePassesThrough, ag3PlanePoint]
    exact hℓ (hcard ℓ₁ hmem₁ ℓ₂ hmem₂)
  rw [uniqueCollinearity_iff_no_fourCycle] at hnot_uc
  push Not at hnot_uc
  exact hnot_uc

/-- Concrete non-vacuity instantiation on `F = ZMod 7` (`q = 7`, `343` points, `2401` lines, and
`(2, \bar{3})`-separability for Design (3) `K = {0, 1, 2}` with `m_A = m_B = 147`, `m_{AB} = 196`,
as used in Section VI `COMPSAC_eng_202407.tex:355-357`, `394-395`). -/
theorem ag3Design_zmodSeven_instantiation :
    let K : Finset (ZMod 7) := {0, 1, 2}
    Fintype.card (AG3Point (ZMod 7)) = 343 ∧
    Fintype.card (AG3TransversalLine (ZMod 7)) = 2401 ∧
    Fintype.card (K × (ZMod 7 × ZMod 7)) = 147 ∧
    Fintype.card ((Finset.univ \ K : Finset (ZMod 7)) × (ZMod 7 × ZMod 7)) = 196 ∧
    IsTwoTypeSeparable
      (ag3StackedMatrix (ZMod 7) K)
      (ag3StackedMatrix (ZMod 7) K)
      (ag3StackedMatrix (ZMod 7) (Finset.univ \ K))
      3 := by
  dsimp only
  have hKcard : ({0, 1, 2} : Finset (ZMod 7)).card = 3 := by decide
  have hsdiff : ((Finset.univ \ ({0, 1, 2} : Finset (ZMod 7))) : Finset (ZMod 7)).card = 4 := by
    decide
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [card_ag3Point, ZMod.card]
    norm_num
  · rw [card_ag3TransversalLine, ZMod.card]
    norm_num
  · rw [Fintype.card_prod, Fintype.card_coe, hKcard, Fintype.card_prod, ZMod.card]
  · rw [Fintype.card_prod, Fintype.card_coe, hsdiff, Fintype.card_prod, ZMod.card]
  · have hprime : Fact (Nat.Prime 7) := ⟨by decide⟩
    have hsep := @isTwoTypeSeparable_ag3Design (ZMod 7) (@ZMod.instField 7 hprime) _ _
      ({0, 1, 2} : Finset (ZMod 7)) (by omega) (by rw [hKcard, ZMod.card]; norm_num)
    rwa [hKcard] at hsep

/-- Parametric instantiation for all six `AG(3, 7)` pooling designs `k ∈ {1, ..., 6}` evaluated in
Section VI (`COMPSAC_eng_202407.tex:355-360`, `Table I` rows `(1)`–`(6)` with
`m_A = m_B = 49 * k` and `m_{AB} = 49 * (7 - k)`). -/
theorem ag3Design_zmodSeven_allSixDesigns {K : Finset (ZMod 7)}
    (hK1 : 1 ≤ K.card) (hK6 : K.card ≤ 6) :
    Fintype.card (K × (ZMod 7 × ZMod 7)) = 49 * K.card ∧
    Fintype.card ((Finset.univ \ K : Finset (ZMod 7)) × (ZMod 7 × ZMod 7)) =
      49 * (7 - K.card) ∧
    (∀ ℓ : AG3TransversalLine (ZMod 7),
      (itemSupport (ag3StackedMatrix (ZMod 7) K) ℓ).card = K.card ∧
      (itemSupport (ag3StackedMatrix (ZMod 7) (Finset.univ \ K)) ℓ).card = 7 - K.card) ∧
    IsTwoTypeSeparable
      (ag3StackedMatrix (ZMod 7) K)
      (ag3StackedMatrix (ZMod 7) K)
      (ag3StackedMatrix (ZMod 7) (Finset.univ \ K))
      K.card := by
  have hsdiff : (Finset.univ \ K : Finset (ZMod 7)).card = 7 - K.card := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, ZMod.card]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [Fintype.card_prod, Fintype.card_coe, Fintype.card_prod, ZMod.card]
    ring
  · rw [Fintype.card_prod, Fintype.card_coe, hsdiff, Fintype.card_prod, ZMod.card]
    ring
  · intro ℓ
    rw [card_col_ag3StackedMatrix, card_col_ag3StackedMatrix, hsdiff]
    exact ⟨rfl, rfl⟩
  · have hprime : Fact (Nat.Prime 7) := ⟨by decide⟩
    exact @isTwoTypeSeparable_ag3Design (ZMod 7) (@ZMod.instField 7 hprime) _ _
      K hK1 (by rw [ZMod.card]; omega)

end Papers.arxiv_2405_09455

end
