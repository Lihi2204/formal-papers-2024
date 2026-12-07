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

public import TauCeti.Data.Matrix.Scaling.Support
public import TauCeti.GroupTheory.Perm.Inversion
public import PaperLib.Probability.Permuton.Empirical

/-!
# Arrays, Grids, Restricted Permutations, and the Mallows Law

This module develops in Lean with standard axioms the combinatorial, geometric, and discrete
probabilistic foundations for restricted random permutations under the Mallows measure:

1. **Convex `0/1` arrays**: real `0/1` indicator matrices `indicatorMatrix`, horizontally and
   vertically convex arrays `IsConvexArray`, decidability, transpose symmetry, and unique active
   column/row interval endpoints `colMin`, `colMax`, `rowMin`, `rowMax`.
2. **Discrete, real, unit, and rational grids & non-degeneracy**: `DiscreteGrid`, `RealGrid`,
   `UnitGrid`, `RationalUnitGrid`, rescaled discrete grids `RationalUnitGrid.toDiscreteGrid`, closed
   and open grid cells `cellIcc`, `cellIoo`, `openCellDomain`, and Sinkhorn non-degeneracy
   `IsNonDegenerate` with its diagonal-scaling equivalence via `Matrix.exists_sinkhorn_scaling_iff`.
3. **Restricted permutations, Mallows law, and empirical permutons**: inversion count
   `permInversions`, discrete grid domain `inDiscreteDomain` with unique block lookup,
   `IsRestrictedPerm`, `restrictedPermFinset`, `mallowsWeight`, `mallowsPartitionFun`,
   `mallowsProb`, and the empirical permuton `permPermuton σ = (empiricalPermuton σ).swap`
   (`= empiricalPermuton σ.symm`).

## Main declarations

* `Papers.arxiv_2408_14446.indicatorMatrix`, `Papers.arxiv_2408_14446.IsConvexArray`,
  `Papers.arxiv_2408_14446.colMin`, `Papers.arxiv_2408_14446.colMax`,
  `Papers.arxiv_2408_14446.rowMin`, `Papers.arxiv_2408_14446.rowMax`: `0/1` arrays, convexity,
  and active interval endpoints.
* `Papers.arxiv_2408_14446.DiscreteGrid`, `Papers.arxiv_2408_14446.RealGrid`,
  `Papers.arxiv_2408_14446.UnitGrid`, `Papers.arxiv_2408_14446.RationalUnitGrid`,
  `Papers.arxiv_2408_14446.IsNonDegenerate`,
  `Papers.arxiv_2408_14446.isNonDegenerate_iff_exists_sinkhorn_scaling`: grid hierarchies, cell
  domains, and Sinkhorn non-degeneracy.
* `Papers.arxiv_2408_14446.permInversions`, `Papers.arxiv_2408_14446.inDiscreteDomain`,
  `Papers.arxiv_2408_14446.IsRestrictedPerm`, `Papers.arxiv_2408_14446.restrictedPermFinset`,
  `Papers.arxiv_2408_14446.mallowsWeight`, `Papers.arxiv_2408_14446.mallowsPartitionFun`,
  `Papers.arxiv_2408_14446.mallowsProb`, `Papers.arxiv_2408_14446.permPermuton`: restricted
  Mallows law and empirical permutons.

## Source correspondence

Corresponds to `6v_perm4.tex` (`arXiv:2408.14446v2`):
* `\label{Definition_convex_array}`: `indicatorMatrix`, `IsConvexArray`, `colMin`, `colMax`,
  `rowMin`, `rowMax`.
* `\label{Def_restrictions_6v}`, `\label{eq_def_permuton}`: `DiscreteGrid`, `inDiscreteDomain`,
  `permInversions`, `IsRestrictedPerm`, `restrictedPermFinset`, `mallowsWeight`,
  `mallowsPartitionFun`, `mallowsProb`, `permPermuton`.
* `\label{Section_asymptotic_regime}`, `\label{eq_XY_rescaling}`: `RealGrid`, `UnitGrid`,
  `RationalUnitGrid`, `RationalUnitGrid.toDiscreteGrid`, `cellIcc`, `cellIoo`, `openCellDomain`.
* `\label{Definition_non_degenerate}`: `IsNonDegenerate`,
  `isNonDegenerate_iff_exists_sinkhorn_scaling`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set Topology

namespace Papers.arxiv_2408_14446

/-! ### 1. `0/1` Arrays, Convexity, and Active Column/Row Intervals -/

/-- Real `0/1` indicator matrix associated with a Boolean array `I : Matrix (Fin k) (Fin l) Bool`,
where `u : Fin k` indexes horizontal columns left-to-right and `v : Fin l` indexes vertical rows
bottom-to-top. -/
def indicatorMatrix {k l : ℕ} (I : Matrix (Fin k) (Fin l) Bool) : Matrix (Fin k) (Fin l) ℝ :=
  Matrix.of fun u v ↦ if I u v then 1 else 0

/-- Definitional unfolding of `indicatorMatrix`. -/
theorem indicatorMatrix_def {k l : ℕ} (I : Matrix (Fin k) (Fin l) Bool) :
    indicatorMatrix I = Matrix.of fun u v ↦ if I u v then 1 else 0 := rfl

@[simp, grind =]
theorem indicatorMatrix_apply {k l : ℕ} (I : Matrix (Fin k) (Fin l) Bool) (u : Fin k) (v : Fin l) :
    indicatorMatrix I u v = if I u v then 1 else 0 := rfl

/-- Every entry of `indicatorMatrix I` is nonnegative. -/
theorem indicatorMatrix_nonneg {k l : ℕ} (I : Matrix (Fin k) (Fin l) Bool) (u : Fin k) (v : Fin l) :
    0 ≤ indicatorMatrix I u v := by
  rw [indicatorMatrix_apply]; split_ifs <;> norm_num

@[grind =]
theorem indicatorMatrix_eq_zero_iff {k l : ℕ} (I : Matrix (Fin k) (Fin l) Bool)
    (u : Fin k) (v : Fin l) :
    indicatorMatrix I u v = 0 ↔ I u v = false := by
  rw [indicatorMatrix_apply]; cases I u v <;> simp

@[grind =]
theorem indicatorMatrix_pos_iff {k l : ℕ} (I : Matrix (Fin k) (Fin l) Bool)
    (u : Fin k) (v : Fin l) :
    0 < indicatorMatrix I u v ↔ I u v = true := by
  rw [indicatorMatrix_apply]; cases I u v <;> simp

@[simp]
theorem indicatorMatrix_transpose {k l : ℕ} (I : Matrix (Fin k) (Fin l) Bool) :
    (indicatorMatrix I).transpose = indicatorMatrix I.transpose := by
  ext v u
  simp only [Matrix.transpose_apply, indicatorMatrix_apply]
  rfl

/-- A `k × l` `0/1` array `I` is **convex** if every column `u : Fin k` and every row `v : Fin l`
has a nonempty order-convex set of active (`true`) entries. -/
def IsConvexArray {k l : ℕ} (I : Matrix (Fin k) (Fin l) Bool) : Prop :=
  (∀ u : Fin k, (∃ v : Fin l, I u v = true) ∧
    ∀ ⦃v₁ v v₂ : Fin l⦄, v₁ ≤ v → v ≤ v₂ → I u v₁ = true → I u v₂ = true → I u v = true) ∧
  (∀ v : Fin l, (∃ u : Fin k, I u v = true) ∧
    ∀ ⦃u₁ u u₂ : Fin k⦄, u₁ ≤ u → u ≤ u₂ → I u₁ v = true → I u₂ v = true → I u v = true)

/-- Definitional unfolding of `IsConvexArray`. -/
theorem isConvexArray_def {k l : ℕ} {I : Matrix (Fin k) (Fin l) Bool} :
    IsConvexArray I ↔
      (∀ u : Fin k, (∃ v : Fin l, I u v = true) ∧
        ∀ ⦃v₁ v v₂ : Fin l⦄, v₁ ≤ v → v ≤ v₂ → I u v₁ = true → I u v₂ = true → I u v = true) ∧
      (∀ v : Fin l, (∃ u : Fin k, I u v = true) ∧
        ∀ ⦃u₁ u u₂ : Fin k⦄, u₁ ≤ u → u ≤ u₂ → I u₁ v = true → I u₂ v = true → I u v = true) :=
  Iff.rfl

@[simp, grind =]
theorem isConvexArray_iff {k l : ℕ} {I : Matrix (Fin k) (Fin l) Bool} :
    IsConvexArray I ↔
      (∀ u : Fin k, (∃ v : Fin l, I u v = true) ∧
        ∀ ⦃v₁ v v₂ : Fin l⦄, v₁ ≤ v → v ≤ v₂ → I u v₁ = true → I u v₂ = true → I u v = true) ∧
      (∀ v : Fin l, (∃ u : Fin k, I u v = true) ∧
        ∀ ⦃u₁ u u₂ : Fin k⦄, u₁ ≤ u → u ≤ u₂ → I u₁ v = true → I u₂ v = true → I u v = true) :=
  Iff.rfl

/-- Decidability of `IsConvexArray I` on finite Boolean matrices. -/
instance instDecidableIsConvexArray {k l : ℕ} (I : Matrix (Fin k) (Fin l) Bool) :
    Decidable (IsConvexArray I) :=
  let d1 : DecidablePred fun u : Fin k ↦ (∃ v : Fin l, I u v = true) ∧
      ∀ v₁ : Fin l, ∀ v : Fin l, ∀ v₂ : Fin l,
        v₁ ≤ v → v ≤ v₂ → I u v₁ = true → I u v₂ = true → I u v = true :=
    fun u ↦ inferInstanceAs (Decidable ((∃ v : Fin l, I u v = true) ∧ _))
  let d2 : DecidablePred fun v : Fin l ↦ (∃ u : Fin k, I u v = true) ∧
      ∀ u₁ : Fin k, ∀ u : Fin k, ∀ u₂ : Fin k,
        u₁ ≤ u → u ≤ u₂ → I u₁ v = true → I u₂ v = true → I u v = true :=
    fun v ↦ inferInstanceAs (Decidable ((∃ u : Fin k, I u v = true) ∧ _))
  decidable_of_iff
    ((∀ u : Fin k, (∃ v : Fin l, I u v = true) ∧
        ∀ v₁ : Fin l, ∀ v : Fin l, ∀ v₂ : Fin l,
          v₁ ≤ v → v ≤ v₂ → I u v₁ = true → I u v₂ = true → I u v = true) ∧
      (∀ v : Fin l, (∃ u : Fin k, I u v = true) ∧
        ∀ u₁ : Fin k, ∀ u : Fin k, ∀ u₂ : Fin k,
          u₁ ≤ u → u ≤ u₂ → I u₁ v = true → I u₂ v = true → I u v = true))
    (by
      constructor <;> rintro ⟨h1, h2⟩ <;> refine ⟨fun u ↦ ⟨(h1 u).1, ?_⟩, fun v ↦ ⟨(h2 v).1, ?_⟩⟩
      · intro v₁ v v₂ hv1 hv2 h1' h2'; exact (h1 u).2 v₁ v v₂ hv1 hv2 h1' h2'
      · intro u₁ u u₂ hu1 hu2 h1' h2'; exact (h2 v).2 u₁ u u₂ hu1 hu2 h1' h2'
      · intro v₁ v v₂ hv1 hv2 h1' h2'; exact (h1 u).2 hv1 hv2 h1' h2'
      · intro u₁ u u₂ hu1 hu2 h1' h2'; exact (h2 v).2 hu1 hu2 h1' h2')

/-- Every column of a convex `0/1` array contains at least one `true` entry. -/
theorem IsConvexArray.exists_col {k l : ℕ} {I : Matrix (Fin k) (Fin l) Bool}
    (hI : IsConvexArray I) (u : Fin k) : ∃ v : Fin l, I u v = true := (hI.1 u).1

/-- Vertical order-convexity within each column of a convex `0/1` array. -/
theorem IsConvexArray.col_mem_of_le {k l : ℕ} {I : Matrix (Fin k) (Fin l) Bool}
    (hI : IsConvexArray I) {u : Fin k} {v₁ v v₂ : Fin l}
    (h1 : v₁ ≤ v) (h2 : v ≤ v₂) (hv₁ : I u v₁ = true) (hv₂ : I u v₂ = true) :
    I u v = true := (hI.1 u).2 h1 h2 hv₁ hv₂

/-- Every row of a convex `0/1` array contains at least one `true` entry. -/
theorem IsConvexArray.exists_row {k l : ℕ} {I : Matrix (Fin k) (Fin l) Bool}
    (hI : IsConvexArray I) (v : Fin l) : ∃ u : Fin k, I u v = true := (hI.2 v).1

/-- Horizontal order-convexity within each row of a convex `0/1` array. -/
theorem IsConvexArray.row_mem_of_le {k l : ℕ} {I : Matrix (Fin k) (Fin l) Bool}
    (hI : IsConvexArray I) {v : Fin l} {u₁ u u₂ : Fin k}
    (h1 : u₁ ≤ u) (h2 : u ≤ u₂) (hu₁ : I u₁ v = true) (hu₂ : I u₂ v = true) :
    I u v = true := (hI.2 v).2 h1 h2 hu₁ hu₂

/-- Transposing a convex `0/1` array exchanges horizontal and vertical convexity. -/
theorem IsConvexArray.transpose {k l : ℕ} {I : Matrix (Fin k) (Fin l) Bool}
    (hI : IsConvexArray I) : IsConvexArray I.transpose :=
  ⟨hI.2, hI.1⟩

private lemma colActiveFinset_nonempty {k l : ℕ} (I : Matrix (Fin k) (Fin l) Bool)
    (hI : IsConvexArray I) (u : Fin k) :
    (Finset.univ.filter fun v : Fin l ↦ I u v = true).Nonempty := by
  obtain ⟨v, hv⟩ := hI.exists_col u
  exact ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv⟩⟩

private lemma rowActiveFinset_nonempty {k l : ℕ} (I : Matrix (Fin k) (Fin l) Bool)
    (hI : IsConvexArray I) (v : Fin l) :
    (Finset.univ.filter fun u : Fin k ↦ I u v = true).Nonempty := by
  obtain ⟨u, hu⟩ := hI.exists_row v
  exact ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, hu⟩⟩

/-- Minimum active row index in column `u` of a convex `0/1` array `I`. -/
def colMin {k l : ℕ} (I : Matrix (Fin k) (Fin l) Bool) (hI : IsConvexArray I) (u : Fin k) :
    Fin l :=
  (Finset.univ.filter fun v : Fin l ↦ I u v = true).min' (by
    obtain ⟨v, hv⟩ := hI.exists_col u
    exact ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv⟩⟩)

/-- Maximum active row index in column `u` of a convex `0/1` array `I`. -/
def colMax {k l : ℕ} (I : Matrix (Fin k) (Fin l) Bool) (hI : IsConvexArray I) (u : Fin k) :
    Fin l :=
  (Finset.univ.filter fun v : Fin l ↦ I u v = true).max' (by
    obtain ⟨v, hv⟩ := hI.exists_col u
    exact ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv⟩⟩)

/-- Minimum active column index in row `v` of a convex `0/1` array `I`. -/
def rowMin {k l : ℕ} (I : Matrix (Fin k) (Fin l) Bool) (hI : IsConvexArray I) (v : Fin l) :
    Fin k :=
  (Finset.univ.filter fun u : Fin k ↦ I u v = true).min' (by
    obtain ⟨u, hu⟩ := hI.exists_row v
    exact ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, hu⟩⟩)

/-- Maximum active column index in row `v` of a convex `0/1` array `I`. -/
def rowMax {k l : ℕ} (I : Matrix (Fin k) (Fin l) Bool) (hI : IsConvexArray I) (v : Fin l) :
    Fin k :=
  (Finset.univ.filter fun u : Fin k ↦ I u v = true).max' (by
    obtain ⟨u, hu⟩ := hI.exists_row v
    exact ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, hu⟩⟩)

/-- In each column `u` of a convex array, `colMin I hI u ≤ colMax I hI u`. -/
theorem colMin_le_colMax {k l : ℕ} (I : Matrix (Fin k) (Fin l) Bool) (hI : IsConvexArray I)
    (u : Fin k) : colMin I hI u ≤ colMax I hI u :=
  Finset.min'_le _ _ (Finset.max'_mem _ _)

/-- `colMin I hI u` is an active row index in column `u`. -/
theorem apply_colMin {k l : ℕ} (I : Matrix (Fin k) (Fin l) Bool) (hI : IsConvexArray I)
    (u : Fin k) : I u (colMin I hI u) = true :=
  (Finset.mem_filter.mp (Finset.min'_mem _ (colActiveFinset_nonempty I hI u))).2

/-- `colMax I hI u` is an active row index in column `u`. -/
theorem apply_colMax {k l : ℕ} (I : Matrix (Fin k) (Fin l) Bool) (hI : IsConvexArray I)
    (u : Fin k) : I u (colMax I hI u) = true :=
  (Finset.mem_filter.mp (Finset.max'_mem _ (colActiveFinset_nonempty I hI u))).2

/-- Active entries in column `u` of a convex array form the exact interval
`[colMin I hI u, colMax I hI u]`. -/
theorem apply_eq_true_iff_colMin_le_and_le_colMax {k l : ℕ} (I : Matrix (Fin k) (Fin l) Bool)
    (hI : IsConvexArray I) (u : Fin k) (v : Fin l) :
    I u v = true ↔ colMin I hI u ≤ v ∧ v ≤ colMax I hI u := by
  refine ⟨fun hv ↦ ⟨Finset.min'_le _ v (Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv⟩),
    Finset.le_max' _ v (Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv⟩)⟩, fun ⟨h1, h2⟩ ↦
    hI.col_mem_of_le h1 h2 (apply_colMin I hI u) (apply_colMax I hI u)⟩

/-- Uniqueness of the active interval `[colMin I hI u, colMax I hI u]` in column `u`. -/
theorem existsUnique_col_interval {k l : ℕ} (I : Matrix (Fin k) (Fin l) Bool)
    (hI : IsConvexArray I) (u : Fin k) :
    ∃! p : Fin l × Fin l, p.1 ≤ p.2 ∧ ∀ v : Fin l, I u v = true ↔ p.1 ≤ v ∧ v ≤ p.2 := by
  refine ⟨(colMin I hI u, colMax I hI u),
    ⟨colMin_le_colMax I hI u, apply_eq_true_iff_colMin_le_and_le_colMax I hI u⟩, ?_⟩
  rintro ⟨a, b⟩ ⟨hab, hiff⟩
  have ha1 : a ≤ colMin I hI u := ((hiff _).mp (apply_colMin I hI u)).1
  have ha2 : colMin I hI u ≤ a :=
    ((apply_eq_true_iff_colMin_le_and_le_colMax I hI u a).mp ((hiff a).mpr ⟨le_rfl, hab⟩)).1
  have hb1 : colMax I hI u ≤ b := ((hiff _).mp (apply_colMax I hI u)).2
  have hb2 : b ≤ colMax I hI u :=
    ((apply_eq_true_iff_colMin_le_and_le_colMax I hI u b).mp ((hiff b).mpr ⟨hab, le_rfl⟩)).2
  exact Prod.ext (le_antisymm ha1 ha2) (le_antisymm hb2 hb1)

/-- In each row `v` of a convex array, `rowMin I hI v ≤ rowMax I hI v`. -/
theorem rowMin_le_rowMax {k l : ℕ} (I : Matrix (Fin k) (Fin l) Bool) (hI : IsConvexArray I)
    (v : Fin l) : rowMin I hI v ≤ rowMax I hI v :=
  Finset.min'_le _ _ (Finset.max'_mem _ _)

/-- `rowMin I hI v` is an active column index in row `v`. -/
theorem apply_rowMin {k l : ℕ} (I : Matrix (Fin k) (Fin l) Bool) (hI : IsConvexArray I)
    (v : Fin l) : I (rowMin I hI v) v = true :=
  (Finset.mem_filter.mp (Finset.min'_mem _ (rowActiveFinset_nonempty I hI v))).2

/-- `rowMax I hI v` is an active column index in row `v`. -/
theorem apply_rowMax {k l : ℕ} (I : Matrix (Fin k) (Fin l) Bool) (hI : IsConvexArray I)
    (v : Fin l) : I (rowMax I hI v) v = true :=
  (Finset.mem_filter.mp (Finset.max'_mem _ (rowActiveFinset_nonempty I hI v))).2

/-- Active entries in row `v` of a convex array form the exact interval
`[rowMin I hI v, rowMax I hI v]`. -/
theorem apply_eq_true_iff_rowMin_le_and_le_rowMax {k l : ℕ} (I : Matrix (Fin k) (Fin l) Bool)
    (hI : IsConvexArray I) (u : Fin k) (v : Fin l) :
    I u v = true ↔ rowMin I hI v ≤ u ∧ u ≤ rowMax I hI v := by
  refine ⟨fun hu ↦ ⟨Finset.min'_le _ u (Finset.mem_filter.mpr ⟨Finset.mem_univ u, hu⟩),
    Finset.le_max' _ u (Finset.mem_filter.mpr ⟨Finset.mem_univ u, hu⟩)⟩, fun ⟨h1, h2⟩ ↦
    hI.row_mem_of_le h1 h2 (apply_rowMin I hI v) (apply_rowMax I hI v)⟩

/-- Uniqueness of the active interval `[rowMin I hI v, rowMax I hI v]` in row `v`. -/
theorem existsUnique_row_interval {k l : ℕ} (I : Matrix (Fin k) (Fin l) Bool)
    (hI : IsConvexArray I) (v : Fin l) :
    ∃! p : Fin k × Fin k, p.1 ≤ p.2 ∧ ∀ u : Fin k, I u v = true ↔ p.1 ≤ u ∧ u ≤ p.2 := by
  have h := existsUnique_col_interval I.transpose hI.transpose v
  simpa only [Matrix.transpose_apply] using h

/-! ### 2. Discrete, Real, Unit, and Rational Grids & Sinkhorn Non-Degeneracy -/

private lemma fin_sum_sub {G : Type*} [AddCommGroup G] :
    ∀ (k : ℕ) (f : Fin (k + 1) → G),
      (∑ u : Fin k, (f u.succ - f u.castSucc)) = f (Fin.last k) - f 0
  | 0, f => by simp
  | k + 1, f => by
    rw [Fin.sum_univ_castSucc]
    have ih := fin_sum_sub k (fun i ↦ f i.castSucc)
    simp only [Fin.castSucc_zero] at ih
    have hsucc : ∀ u : Fin k, u.castSucc.succ = u.succ.castSucc := fun _ ↦ rfl
    simp_rw [hsucc]
    rw [ih]
    have h2 : (Fin.last k).succ = Fin.last (k + 1) := rfl
    rw [h2]
    abel

/-- A strictly increasing integer partition `0 = X₀ < X₁ < ⋯ < X_k = N` of `{0, …, N}` into `k`
blocks. -/
@[ext]
structure DiscreteGrid (k N : ℕ) where
  /-- Underlying sequence of `k + 1` integer grid endpoints. -/
  pts : Fin (k + 1) → ℕ
  /-- Left endpoint condition `X₀ = 0`. -/
  pts_zero : pts 0 = 0
  /-- Right endpoint condition `X_k = N`. -/
  pts_last : pts (Fin.last k) = N
  /-- Strict monotonicity `X₀ < X₁ < ⋯ < X_k`. -/
  strictMono : StrictMono pts

namespace DiscreteGrid

/-- Function coercion of a `DiscreteGrid` to `Fin (k + 1) → ℕ`. -/
instance instCoeFun {k N : ℕ} : CoeFun (DiscreteGrid k N) (fun _ ↦ Fin (k + 1) → ℕ) :=
  ⟨DiscreteGrid.pts⟩

@[simp, grind =]
theorem apply_zero {k N : ℕ} (X : DiscreteGrid k N) : X 0 = 0 := X.pts_zero

@[simp, grind =]
theorem apply_last {k N : ℕ} (X : DiscreteGrid k N) : X (Fin.last k) = N := X.pts_last

/-- Monotonicity of a discrete grid. -/
theorem monotone {k N : ℕ} (X : DiscreteGrid k N) : Monotone X := X.strictMono.monotone

/-- Every endpoint of `X : DiscreteGrid k N` is bounded above by `N`. -/
theorem apply_le {k N : ℕ} (X : DiscreteGrid k N) (u : Fin (k + 1)) : X u ≤ N := by
  calc X u ≤ X (Fin.last k) := X.monotone (Fin.le_last u)
    _ = N := X.apply_last

/-- Length `X_{u+1} - X_u` of the `u`-th discrete block. -/
def step {k N : ℕ} (X : DiscreteGrid k N) (u : Fin k) : ℕ :=
  X u.succ - X u.castSucc

/-- Definitional unfolding of `DiscreteGrid.step`. -/
theorem step_def {k N : ℕ} (X : DiscreteGrid k N) (u : Fin k) :
    X.step u = X u.succ - X u.castSucc := rfl

/-- Every discrete grid block has strictly positive integer length. -/
theorem step_pos {k N : ℕ} (X : DiscreteGrid k N) (u : Fin k) : 0 < X.step u :=
  Nat.sub_pos_of_lt (X.strictMono u.castSucc_lt_succ)

/-- Telescoping sum of discrete block lengths equals `N`. -/
theorem sum_step {k N : ℕ} (X : DiscreteGrid k N) : ∑ u : Fin k, X.step u = N := by
  have hcast : ((∑ u : Fin k, X.step u : ℕ) : ℤ) = (N : ℤ) := by
    rw [Nat.cast_sum]
    have hterm : ∀ u : Fin k, ((X.step u : ℕ) : ℤ) = (X u.succ : ℤ) - (X u.castSucc : ℤ) :=
      fun u ↦ Nat.cast_sub (X.strictMono u.castSucc_lt_succ).le
    simp_rw [hterm]
    rw [fin_sum_sub k (fun u ↦ (X u : ℤ)), X.apply_last, X.apply_zero, Nat.cast_zero, sub_zero]
  exact Int.ofNat.inj hcast

end DiscreteGrid

/-- A general strictly increasing real grid `x₀ < x₁ < ⋯ < x_k`. -/
@[ext]
structure RealGrid (k : ℕ) where
  /-- Underlying sequence of `k + 1` real grid points. -/
  pts : Fin (k + 1) → ℝ
  /-- Strict monotonicity `x₀ < x₁ < ⋯ < x_k`. -/
  strictMono : StrictMono pts

namespace RealGrid

/-- Function coercion of a `RealGrid` to `Fin (k + 1) → ℝ`. -/
instance instCoeFun {k : ℕ} : CoeFun (RealGrid k) (fun _ ↦ Fin (k + 1) → ℝ) :=
  ⟨RealGrid.pts⟩

/-- Monotonicity of a real grid. -/
theorem monotone {k : ℕ} (x : RealGrid k) : Monotone x := x.strictMono.monotone

/-- Width `x_{u+1} - x_u` of the `u`-th interval of a `RealGrid`. -/
def step {k : ℕ} (x : RealGrid k) (u : Fin k) : ℝ :=
  x u.succ - x u.castSucc

/-- Definitional unfolding of `RealGrid.step`. -/
theorem step_def {k : ℕ} (x : RealGrid k) (u : Fin k) :
    x.step u = x u.succ - x u.castSucc := rfl

/-- Every interval of a `RealGrid` has strictly positive width. -/
theorem step_pos {k : ℕ} (x : RealGrid k) (u : Fin k) : 0 < x.step u :=
  sub_pos.mpr (x.strictMono u.castSucc_lt_succ)

/-- Every interval width of a `RealGrid` is nonzero. -/
theorem step_ne_zero {k : ℕ} (x : RealGrid k) (u : Fin k) : x.step u ≠ 0 :=
  (x.step_pos u).ne'

/-- Telescoping sum of interval widths of a `RealGrid`: `∑ u, (x_{u+1} - x_u) = x_k - x₀`. -/
theorem sum_step {k : ℕ} (x : RealGrid k) :
    ∑ u : Fin k, x.step u = x (Fin.last k) - x 0 :=
  fin_sum_sub k x

end RealGrid

/-- A strictly increasing real partition `0 = x₀ < x₁ < ⋯ < x_k = 1` of `[0, 1]`. -/
@[ext]
structure UnitGrid (k : ℕ) where
  /-- Underlying strictly increasing `RealGrid k`. -/
  toRealGrid : RealGrid k
  /-- Left endpoint condition `x₀ = 0`. -/
  pts_zero : toRealGrid 0 = 0
  /-- Right endpoint condition `x_k = 1`. -/
  pts_last : toRealGrid (Fin.last k) = 1

namespace UnitGrid

/-- Function coercion of a `UnitGrid` to `Fin (k + 1) → ℝ`. -/
instance instCoeFun {k : ℕ} : CoeFun (UnitGrid k) (fun _ ↦ Fin (k + 1) → ℝ) :=
  ⟨fun x ↦ x.toRealGrid⟩

/-- Coercion from `UnitGrid k` to `RealGrid k`. -/
instance instCoeRealGrid {k : ℕ} : Coe (UnitGrid k) (RealGrid k) :=
  ⟨UnitGrid.toRealGrid⟩

/-- Pointwise extensionality for `UnitGrid`. -/
theorem ext_pts {k : ℕ} {x₁ x₂ : UnitGrid k} (h : ∀ u, x₁ u = x₂ u) : x₁ = x₂ :=
  UnitGrid.ext (RealGrid.ext (funext h))

/-- Strict monotonicity of a `UnitGrid`. -/
theorem strictMono {k : ℕ} (x : UnitGrid k) : StrictMono x := x.toRealGrid.strictMono

/-- Monotonicity of a `UnitGrid`. -/
theorem monotone {k : ℕ} (x : UnitGrid k) : Monotone x := x.toRealGrid.monotone

@[simp, grind =]
theorem apply_zero {k : ℕ} (x : UnitGrid k) : x 0 = 0 := x.pts_zero

@[simp, grind =]
theorem apply_last {k : ℕ} (x : UnitGrid k) : x (Fin.last k) = 1 := x.pts_last

/-- Every `UnitGrid k` has `k ≥ 1` (`0 < 1` forces `0 ≠ Fin.last k`). -/
theorem pos_len {k : ℕ} (x : UnitGrid k) : 0 < k := by
  by_contra hk
  have hk0 : k = 0 := Nat.eq_zero_of_not_pos hk
  subst hk0
  have h01 : (0 : ℝ) = 1 := by
    calc (0 : ℝ) = x 0 := x.apply_zero.symm
      _ = x (Fin.last 0) := rfl
      _ = 1 := x.apply_last
  exact zero_ne_one h01

/-- Every endpoint of a `UnitGrid` lies in `[0, 1]`. -/
theorem mem_Icc_zero_one {k : ℕ} (x : UnitGrid k) (u : Fin (k + 1)) :
    x u ∈ Set.Icc (0 : ℝ) 1 := by
  refine ⟨?_, ?_⟩
  · rw [← x.apply_zero]; exact x.monotone (Fin.zero_le u)
  · rw [← x.apply_last]; exact x.monotone (Fin.le_last u)

/-- Width `x_{u+1} - x_u` of the `u`-th subinterval of a `UnitGrid`. -/
def step {k : ℕ} (x : UnitGrid k) (u : Fin k) : ℝ :=
  x.toRealGrid.step u

/-- Definitional unfolding of `UnitGrid.step`. -/
theorem step_def {k : ℕ} (x : UnitGrid k) (u : Fin k) :
    x.step u = x u.succ - x u.castSucc := rfl

theorem toRealGrid_step {k : ℕ} (x : UnitGrid k) (u : Fin k) :
    x.toRealGrid.step u = x.step u := rfl

/-- Every subinterval of a `UnitGrid` has strictly positive width. -/
theorem step_pos {k : ℕ} (x : UnitGrid k) (u : Fin k) : 0 < x.step u :=
  x.toRealGrid.step_pos u

/-- Subinterval widths of a `UnitGrid` sum to `1`. -/
@[simp]
theorem sum_step_eq_one {k : ℕ} (x : UnitGrid k) : ∑ u : Fin k, x.step u = 1 := by
  rw [show (∑ u : Fin k, x.step u) = ∑ u : Fin k, x.toRealGrid.step u from rfl,
    x.toRealGrid.sum_step, x.apply_last, x.apply_zero,
    sub_zero]

/-- The uniform `k`-piece `UnitGrid` with points `u / k` (`k ≥ 1`). -/
def uniform (k : ℕ) [NeZero k] : UnitGrid k where
  toRealGrid :=
    { pts := fun u ↦ (u : ℝ) / k
      strictMono := fun u v huv ↦ div_lt_div_of_pos_right (Nat.cast_lt.mpr huv)
        (Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne k))) }
  pts_zero := by simp
  pts_last := by
    have hk : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne k)
    simp [hk]

@[simp]
theorem uniform_apply (k : ℕ) [NeZero k] (u : Fin (k + 1)) :
    uniform k u = (u : ℝ) / k := rfl

end UnitGrid

/-- Closed `(u, v)` grid rectangle `[x_u, x_{u+1}] × [y_v, y_{v+1}]`. -/
def cellIcc {k l : ℕ} (x : UnitGrid k) (y : UnitGrid l) (u : Fin k) (v : Fin l) : Set (ℝ × ℝ) :=
  Set.Icc (x u.castSucc) (x u.succ) ×ˢ Set.Icc (y v.castSucc) (y v.succ)

/-- Definitional unfolding of `cellIcc`. -/
theorem cellIcc_def {k l : ℕ} (x : UnitGrid k) (y : UnitGrid l) (u : Fin k) (v : Fin l) :
    cellIcc x y u v = Set.Icc (x u.castSucc) (x u.succ) ×ˢ Set.Icc (y v.castSucc) (y v.succ) := rfl

@[simp, grind =]
theorem mem_cellIcc {k l : ℕ} {x : UnitGrid k} {y : UnitGrid l} {u : Fin k} {v : Fin l}
    {p : ℝ × ℝ} :
    p ∈ cellIcc x y u v ↔
      p.1 ∈ Set.Icc (x u.castSucc) (x u.succ) ∧ p.2 ∈ Set.Icc (y v.castSucc) (y v.succ) :=
  Iff.rfl

/-- Open `(u, v)` grid rectangle `(x_u, x_{u+1}) × (y_v, y_{v+1})`. -/
def cellIoo {k l : ℕ} (x : UnitGrid k) (y : UnitGrid l) (u : Fin k) (v : Fin l) : Set (ℝ × ℝ) :=
  Set.Ioo (x u.castSucc) (x u.succ) ×ˢ Set.Ioo (y v.castSucc) (y v.succ)

/-- Definitional unfolding of `cellIoo`. -/
theorem cellIoo_def {k l : ℕ} (x : UnitGrid k) (y : UnitGrid l) (u : Fin k) (v : Fin l) :
    cellIoo x y u v = Set.Ioo (x u.castSucc) (x u.succ) ×ˢ Set.Ioo (y v.castSucc) (y v.succ) := rfl

@[simp, grind =]
theorem mem_cellIoo {k l : ℕ} {x : UnitGrid k} {y : UnitGrid l} {u : Fin k} {v : Fin l}
    {p : ℝ × ℝ} :
    p ∈ cellIoo x y u v ↔
      p.1 ∈ Set.Ioo (x u.castSucc) (x u.succ) ∧ p.2 ∈ Set.Ioo (y v.castSucc) (y v.succ) :=
  Iff.rfl

/-- Every open cell `cellIoo x y u v` is open. -/
theorem isOpen_cellIoo {k l : ℕ} (x : UnitGrid k) (y : UnitGrid l) (u : Fin k) (v : Fin l) :
    IsOpen (cellIoo x y u v) := isOpen_Ioo.prod isOpen_Ioo

/-- Every closed cell `cellIcc x y u v` is compact. -/
theorem isCompact_cellIcc {k l : ℕ} (x : UnitGrid k) (y : UnitGrid l) (u : Fin k) (v : Fin l) :
    IsCompact (cellIcc x y u v) := isCompact_Icc.prod isCompact_Icc

/-- Every open cell lies inside its closed cell. -/
theorem cellIoo_subset_cellIcc {k l : ℕ} (x : UnitGrid k) (y : UnitGrid l) (u : Fin k) (v : Fin l) :
    cellIoo x y u v ⊆ cellIcc x y u v :=
  Set.prod_mono Set.Ioo_subset_Icc_self Set.Ioo_subset_Icc_self

/-- The closure of `cellIoo x y u v` is `cellIcc x y u v`. -/
theorem closure_cellIoo {k l : ℕ} (x : UnitGrid k) (y : UnitGrid l) (u : Fin k) (v : Fin l) :
    closure (cellIoo x y u v) = cellIcc x y u v := by
  rw [cellIoo_def, cellIcc_def, closure_prod_eq,
    closure_Ioo (x.strictMono u.castSucc_lt_succ).ne,
    closure_Ioo (y.strictMono v.castSucc_lt_succ).ne]

/-- Distinct open grid cells are disjoint. -/
theorem disjoint_cellIoo {k l : ℕ} (x : UnitGrid k) (y : UnitGrid l)
    {u₁ u₂ : Fin k} {v₁ v₂ : Fin l} (h : (u₁, v₁) ≠ (u₂, v₂)) :
    Disjoint (cellIoo x y u₁ v₁) (cellIoo x y u₂ v₂) := by
  rw [Set.disjoint_left]
  rintro ⟨a, b⟩ ⟨⟨ha1, ha2⟩, ⟨hb1, hb2⟩⟩ ⟨⟨ha1', ha2'⟩, ⟨hb1', hb2'⟩⟩
  apply h
  have hu : u₁ = u₂ := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have hle : x u₁.succ ≤ x u₂.castSucc := x.monotone (Fin.succ_le_castSucc_iff.mpr hlt)
      linarith
    · have hle : x u₂.succ ≤ x u₁.castSucc := x.monotone (Fin.succ_le_castSucc_iff.mpr hlt)
      linarith
  have hv : v₁ = v₂ := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have hle : y v₁.succ ≤ y v₂.castSucc := y.monotone (Fin.succ_le_castSucc_iff.mpr hlt)
      linarith
    · have hle : y v₂.succ ≤ y v₁.castSucc := y.monotone (Fin.succ_le_castSucc_iff.mpr hlt)
      linarith
  exact Prod.ext hu hv

/-- Open cell union `Ω^{x,y,I}_∘ = ⋃_{u, v : I_{uv}=1} (x_u, x_{u+1}) × (y_v, y_{v+1})`. -/
def openCellDomain {k l : ℕ} (x : UnitGrid k) (y : UnitGrid l)
    (I : Matrix (Fin k) (Fin l) Bool) : Set (ℝ × ℝ) :=
  ⋃ u : Fin k, ⋃ v : Fin l, if I u v then cellIoo x y u v else ∅

/-- Definitional unfolding of `openCellDomain`. -/
theorem openCellDomain_def {k l : ℕ} (x : UnitGrid k) (y : UnitGrid l)
    (I : Matrix (Fin k) (Fin l) Bool) :
    openCellDomain x y I = ⋃ u : Fin k, ⋃ v : Fin l, if I u v then cellIoo x y u v else ∅ := rfl

@[simp, grind =]
theorem mem_openCellDomain {k l : ℕ} {x : UnitGrid k} {y : UnitGrid l}
    {I : Matrix (Fin k) (Fin l) Bool} {p : ℝ × ℝ} :
    p ∈ openCellDomain x y I ↔ ∃ u v, I u v = true ∧ p ∈ cellIoo x y u v := by
  simp only [openCellDomain, Set.mem_iUnion]
  refine ⟨?_, ?_⟩
  · rintro ⟨u, v, hp⟩
    cases hI : I u v
    · simp [hI] at hp
    · simp only [hI, ↓reduceIte] at hp; exact ⟨u, v, hI, hp⟩
  · rintro ⟨u, v, hI, hp⟩
    exact ⟨u, v, by simpa [hI] using hp⟩

/-- `openCellDomain x y I` is an open subset of `(0, 1) × (0, 1)`. -/
theorem isOpen_openCellDomain {k l : ℕ} (x : UnitGrid k) (y : UnitGrid l)
    (I : Matrix (Fin k) (Fin l) Bool) : IsOpen (openCellDomain x y I) :=
  isOpen_iUnion fun u ↦ isOpen_iUnion fun v ↦ by
    split_ifs
    · exact isOpen_cellIoo x y u v
    · exact isOpen_empty

/-- A strictly increasing rational partition `0 = x₀ < x₁ < ⋯ < x_k = 1` of `[0, 1]`. -/
@[ext]
structure RationalUnitGrid (k : ℕ) where
  /-- Underlying sequence of `k + 1` rational grid points. -/
  pts : Fin (k + 1) → ℚ
  /-- Left endpoint condition `x₀ = 0`. -/
  pts_zero : pts 0 = 0
  /-- Right endpoint condition `x_k = 1`. -/
  pts_last : pts (Fin.last k) = 1
  /-- Strict monotonicity `x₀ < x₁ < ⋯ < x_k`. -/
  strictMono : StrictMono pts

namespace RationalUnitGrid

/-- Function coercion of a `RationalUnitGrid` to `Fin (k + 1) → ℚ`. -/
instance instCoeFun {k : ℕ} : CoeFun (RationalUnitGrid k) (fun _ ↦ Fin (k + 1) → ℚ) :=
  ⟨RationalUnitGrid.pts⟩

@[simp, grind =]
theorem apply_zero {k : ℕ} (x : RationalUnitGrid k) : x 0 = 0 := x.pts_zero

@[simp, grind =]
theorem apply_last {k : ℕ} (x : RationalUnitGrid k) : x (Fin.last k) = 1 := x.pts_last

/-- Monotonicity of a `RationalUnitGrid`. -/
theorem monotone {k : ℕ} (x : RationalUnitGrid k) : Monotone x := x.strictMono.monotone

/-- Every endpoint of a `RationalUnitGrid` is nonnegative. -/
theorem nonneg {k : ℕ} (x : RationalUnitGrid k) (u : Fin (k + 1)) : 0 ≤ x u := by
  rw [← x.apply_zero]; exact x.monotone (Fin.zero_le u)

/-- Canonical coercion of a `RationalUnitGrid k` to `UnitGrid k`. -/
def toUnitGrid {k : ℕ} (x : RationalUnitGrid k) : UnitGrid k where
  toRealGrid :=
    { pts := fun u ↦ (x u : ℝ)
      strictMono := fun _ _ h ↦ Rat.cast_lt.mpr (x.strictMono h) }
  pts_zero := by simp
  pts_last := by simp

@[simp, grind =]
theorem toUnitGrid_apply {k : ℕ} (x : RationalUnitGrid k) (u : Fin (k + 1)) :
    x.toUnitGrid u = (x u : ℝ) := rfl

/-- Product of denominators of all rational grid points, serving as a positive common
denominator. -/
def commonDenom {k : ℕ} (x : RationalUnitGrid k) : ℕ :=
  ∏ u : Fin (k + 1), (x u).den

/-- `commonDenom x` is strictly positive. -/
theorem commonDenom_pos {k : ℕ} (x : RationalUnitGrid k) : 0 < x.commonDenom :=
  Finset.prod_pos fun u _ ↦ (x u).den_pos

/-- Scaling any `x u` by `commonDenom x` produces a natural number. -/
theorem exists_nat_mul_commonDenom {k : ℕ} (x : RationalUnitGrid k) (u : Fin (k + 1)) :
    ∃ m : ℕ, (x.commonDenom : ℚ) * x u = m := by
  have hdvd : (x u).den ∣ x.commonDenom := Finset.dvd_prod_of_mem _ (Finset.mem_univ u)
  obtain ⟨c, hc⟩ := hdvd
  have hnum_nonneg : 0 ≤ (x u).num := Rat.num_nonneg.mpr (x.nonneg u)
  refine ⟨(x u).num.toNat * c, ?_⟩
  have hden_ne : ((x u).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (x u).den_nz
  have hcoe : ((x u).num.toNat : ℚ) = (x u).num := by
    exact_mod_cast Int.toNat_of_nonneg hnum_nonneg
  have hrat : (x u : ℚ) = ((x u).num : ℚ) / ((x u).den : ℚ) := (Rat.num_div_den (x u)).symm
  calc (x.commonDenom : ℚ) * x u
      = ((x u).den : ℚ) * (c : ℚ) * (((x u).num : ℚ) / ((x u).den : ℚ)) := by
          rw [hc, Nat.cast_mul]; nth_rw 2 [hrat]
    _ = ((x u).num : ℚ) * (c : ℚ) := by field_simp [hden_ne]
    _ = (((x u).num.toNat * c : ℕ) : ℚ) := by rw [Nat.cast_mul, hcoe]

/-- Rescaled discrete grid `X_u = (M n) x_u` on `{0, …, M n}` when `M` clears all denominators of
`x` and `M n > 0`. -/
def toDiscreteGrid {k : ℕ} (x : RationalUnitGrid k) (M n : ℕ) (hMn : 0 < M * n)
    (hdiv : ∀ u, ∃ m : ℕ, (M : ℚ) * x.pts u = m) : DiscreteGrid k (M * n) where
  pts u := ((M * n : ℚ) * x u).num.toNat
  pts_zero := by simp
  pts_last := by
    have h1 : x (Fin.last k) = 1 := x.apply_last
    rw [h1, mul_one]
    have hq : ((M * n : ℚ)) = ((M * n : ℕ) : ℚ) := by push_cast; rfl
    rw [hq, Rat.num_natCast, Int.toNat_natCast]
  strictMono u v huv := by
    obtain ⟨mu, hmu⟩ := hdiv u
    obtain ⟨mv, hmv⟩ := hdiv v
    have hqu : (M * n : ℚ) * x u = ((mu * n : ℕ) : ℚ) := by
      calc (M * n : ℚ) * x u = (n : ℚ) * ((M : ℚ) * x u) := by ring
        _ = (n : ℚ) * (mu : ℚ) := by rw [hmu]
        _ = ((mu * n : ℕ) : ℚ) := by push_cast; ring
    have hqv : (M * n : ℚ) * x v = ((mv * n : ℕ) : ℚ) := by
      calc (M * n : ℚ) * x v = (n : ℚ) * ((M : ℚ) * x v) := by ring
        _ = (n : ℚ) * (mv : ℚ) := by rw [hmv]
        _ = ((mv * n : ℕ) : ℚ) := by push_cast; ring
    have hlt_q : (M * n : ℚ) * x u < (M * n : ℚ) * x v := by
      have hpos : (0 : ℚ) < (M : ℚ) * n := by exact_mod_cast hMn
      exact mul_lt_mul_of_pos_left (x.strictMono huv) hpos
    change ((M * n : ℚ) * x u).num.toNat < ((M * n : ℚ) * x v).num.toNat
    rw [hqu, hqv] at hlt_q ⊢
    simp only [Rat.num_natCast, Int.toNat_natCast]
    exact_mod_cast hlt_q

/-- Exact rescaling identity `(X_u : ℝ) = (M * n : ℝ) * x_u` for `toDiscreteGrid`. -/
@[simp, grind =]
theorem coe_toDiscreteGrid_apply {k : ℕ} (x : RationalUnitGrid k) (M n : ℕ) (hMn : 0 < M * n)
    (hdiv : ∀ u, ∃ m : ℕ, (M : ℚ) * x.pts u = m) (u : Fin (k + 1)) :
    ((x.toDiscreteGrid M n hMn hdiv u : ℕ) : ℝ) = (M * n : ℝ) * x.toUnitGrid u := by
  obtain ⟨mu, hmu⟩ := hdiv u
  have hqu : (M * n : ℚ) * x u = ((mu * n : ℕ) : ℚ) := by
    calc (M * n : ℚ) * x u = (n : ℚ) * ((M : ℚ) * x u) := by ring
      _ = (n : ℚ) * (mu : ℚ) := by rw [hmu]
      _ = ((mu * n : ℕ) : ℚ) := by push_cast; ring
  change ((((M * n : ℚ) * x u).num.toNat : ℕ) : ℝ) = (M * n : ℝ) * (x u : ℝ)
  rw [hqu, Rat.num_natCast, Int.toNat_natCast]
  have hmu_r : (M : ℝ) * (x u : ℝ) = (mu : ℝ) := by exact_mod_cast hmu
  calc ((mu * n : ℕ) : ℝ) = (mu : ℝ) * n := by push_cast; ring
    _ = ((M : ℝ) * (x u : ℝ)) * n := by rw [hmu_r]
    _ = (M * n : ℝ) * (x u : ℝ) := by ring

end RationalUnitGrid

/-- **Non-degeneracy** of grid data `(x, y, I)`: there exists a nonnegative `k × l` matrix `B`
whose support equals `{ (u, v) | I u v = true }` with row sums `x_{u+1} - x_u` and column sums
`y_{v+1} - y_v`. -/
def IsNonDegenerate {k l : ℕ} (x : RealGrid k) (y : RealGrid l)
    (I : Matrix (Fin k) (Fin l) Bool) : Prop :=
  ∃ B : Matrix (Fin k) (Fin l) ℝ,
    (∀ u v, 0 ≤ B u v) ∧ (∀ u v, 0 < B u v ↔ I u v = true) ∧
    (∀ u, ∑ v, B u v = x.step u) ∧ (∀ v, ∑ u, B u v = y.step v)

/-- Definitional unfolding of `IsNonDegenerate`. -/
theorem isNonDegenerate_def {k l : ℕ} {x : RealGrid k} {y : RealGrid l}
    {I : Matrix (Fin k) (Fin l) Bool} :
    IsNonDegenerate x y I ↔
      ∃ B : Matrix (Fin k) (Fin l) ℝ,
        (∀ u v, 0 ≤ B u v) ∧ (∀ u v, 0 < B u v ↔ I u v = true) ∧
        (∀ u, ∑ v, B u v = x.step u) ∧ (∀ v, ∑ u, B u v = y.step v) := Iff.rfl

@[simp, grind =]
theorem isNonDegenerate_iff {k l : ℕ} {x : RealGrid k} {y : RealGrid l}
    {I : Matrix (Fin k) (Fin l) Bool} :
    IsNonDegenerate x y I ↔
      ∃ B : Matrix (Fin k) (Fin l) ℝ,
        (∀ u v, 0 ≤ B u v) ∧ (∀ u v, 0 < B u v ↔ I u v = true) ∧
        (∀ u, ∑ v, B u v = x.step u) ∧ (∀ v, ∑ u, B u v = y.step v) := Iff.rfl

/-- Non-degeneracy forces the total spans `x_k - x₀` and `y_l - y₀` to coincide. -/
theorem IsNonDegenerate.total_length_eq {k l : ℕ} {x : RealGrid k} {y : RealGrid l}
    {I : Matrix (Fin k) (Fin l) Bool} (hnd : IsNonDegenerate x y I) :
    x (Fin.last k) - x 0 = y (Fin.last l) - y 0 := by
  obtain ⟨B, _, _, hrow, hcol⟩ := hnd
  rw [← x.sum_step, ← y.sum_step]
  exact (Matrix.hasMarginals_def B x.step y.step |>.mpr ⟨hrow, hcol⟩).sum_eq

/-- Under `IsNonDegenerate x y I`, every column `u` has at least one `true` entry. -/
theorem IsNonDegenerate.exists_col_true {k l : ℕ} {x : RealGrid k} {y : RealGrid l}
    {I : Matrix (Fin k) (Fin l) Bool} (hnd : IsNonDegenerate x y I) (u : Fin k) :
    ∃ v : Fin l, I u v = true := by
  obtain ⟨B, hB0, hBpos, hrow, _⟩ := hnd
  by_contra hall
  push Not at hall
  have hzero : ∀ v : Fin l, B u v = 0 := fun v ↦
    le_antisymm (le_of_not_gt fun hp ↦ hall v ((hBpos u v).mp hp)) (hB0 u v)
  have hsum := hrow u
  simp only [hzero, Finset.sum_const_zero] at hsum
  exact (x.step_pos u).ne hsum

/-- Under `IsNonDegenerate x y I`, every row `v` has at least one `true` entry. -/
theorem IsNonDegenerate.exists_row_true {k l : ℕ} {x : RealGrid k} {y : RealGrid l}
    {I : Matrix (Fin k) (Fin l) Bool} (hnd : IsNonDegenerate x y I) (v : Fin l) :
    ∃ u : Fin k, I u v = true := by
  obtain ⟨B, hB0, hBpos, _, hcol⟩ := hnd
  by_contra hall
  push Not at hall
  have hzero : ∀ u : Fin k, B u v = 0 := fun u ↦
    le_antisymm (le_of_not_gt fun hp ↦ hall u ((hBpos u v).mp hp)) (hB0 u v)
  have hsum := hcol v
  simp only [hzero, Finset.sum_const_zero] at hsum
  exact (y.step_pos v).ne hsum

/-- Transposing `(x, y, I)` preserves `IsNonDegenerate`. -/
theorem IsNonDegenerate.transpose {k l : ℕ} {x : RealGrid k} {y : RealGrid l}
    {I : Matrix (Fin k) (Fin l) Bool} (hnd : IsNonDegenerate x y I) :
    IsNonDegenerate y x I.transpose := by
  obtain ⟨B, hB0, hBpos, hrow, hcol⟩ := hnd
  exact ⟨B.transpose, fun v u ↦ hB0 u v, fun v u ↦ hBpos u v, hcol, hrow⟩

/-- **Sinkhorn–Menon scaling characterization of non-degeneracy**: `(x, y, I)` is non-degenerate if
and only if `indicatorMatrix I` admits positive row/column factors `λ_u, μ_v > 0` with row sums
`x.step u` and column sums `y.step v`. -/
theorem isNonDegenerate_iff_exists_sinkhorn_scaling {k l : ℕ} (x : RealGrid k) (y : RealGrid l)
    (I : Matrix (Fin k) (Fin l) Bool) :
    IsNonDegenerate x y I ↔
      ∃ (lam : Fin k → ℝ) (mu : Fin l → ℝ),
        (∀ u, 0 < lam u) ∧ (∀ v, 0 < mu v) ∧
        (∀ u, ∑ v, lam u * indicatorMatrix I u v * mu v = x.step u) ∧
        (∀ v, ∑ u, lam u * indicatorMatrix I u v * mu v = y.step v) := by
  rw [Matrix.exists_sinkhorn_scaling_iff (indicatorMatrix_nonneg I), isNonDegenerate_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨B, hB0, hBpos, hrow, hcol⟩
    refine ⟨B, hB0, fun u v ↦ ?_, Matrix.hasMarginals_def B x.step y.step |>.mpr ⟨hrow, hcol⟩⟩
    rw [indicatorMatrix_eq_zero_iff]
    exact ⟨fun h0 ↦ Bool.eq_false_iff.mpr fun ht ↦ ((hBpos u v).mpr ht).ne' h0,
      fun hf ↦ le_antisymm (le_of_not_gt fun hp ↦ Bool.false_ne_true (hf ▸ (hBpos u v).mp hp))
        (hB0 u v)⟩
  · rintro ⟨B, hB0, hBzero, hmarg⟩
    rw [Matrix.hasMarginals_def] at hmarg
    refine ⟨B, hB0, fun u v ↦ ?_, hmarg.1, hmarg.2⟩
    rw [lt_iff_le_and_ne]
    refine ⟨fun hlt ↦ ?_, fun hI ↦ ⟨hB0 u v, ?_⟩⟩
    · have hne : B u v ≠ 0 := hlt.2.symm
      have hind : indicatorMatrix I u v ≠ 0 := fun h0 ↦ hne ((hBzero u v).mpr h0)
      simpa [indicatorMatrix_eq_zero_iff] using hind
    · intro h0
      have hind : indicatorMatrix I u v = 0 := (hBzero u v).mp h0.symm
      rw [indicatorMatrix_eq_zero_iff, hI] at hind
      exact Bool.false_ne_true hind.symm

/-! ### 3. Permutations, Restricted Mallows Law, and Empirical Permutons -/

/-- Number of inversions `#{(i, j) | i < j ∧ σ j < σ i}` of a finite permutation
`σ : Equiv.Perm (Fin N)`. -/
def permInversions {N : ℕ} (σ : Equiv.Perm (Fin N)) : ℕ :=
  (Finset.univ.inversions σ).card

/-- Definitional unfolding of `permInversions`. -/
theorem permInversions_def {N : ℕ} (σ : Equiv.Perm (Fin N)) :
    permInversions σ = (Finset.univ.inversions σ).card := rfl

/-- The identity permutation has `0` inversions. -/
@[simp, grind =]
theorem permInversions_one (N : ℕ) : permInversions (1 : Equiv.Perm (Fin N)) = 0 := by
  rw [permInversions_def, Equiv.Perm.coe_one, Finset.inversions_id, Finset.card_empty]

/-- Inversion count is invariant under inverting the permutation: `inv(σ⁻¹) = inv(σ)`. -/
@[simp]
theorem permInversions_symm {N : ℕ} (σ : Equiv.Perm (Fin N)) :
    permInversions σ.symm = permInversions σ := by
  rw [permInversions_def, permInversions_def]
  let f : Fin N × Fin N ≃ Fin N × Fin N := (Equiv.prodCongr σ σ).trans (Equiv.prodComm _ _)
  refine Finset.card_bij (fun p _ ↦ f.symm p) ?_ ?_ ?_
  · rintro ⟨a, b⟩ hp
    rw [Finset.mem_inversions] at hp ⊢
    refine ⟨Finset.mem_univ _, Finset.mem_univ _, hp.2.2.2, ?_⟩
    simpa [f] using hp.2.2.1
  · rintro p₁ _ p₂ _ h
    exact f.symm.injective h
  · rintro ⟨i, j⟩ hp
    rw [Finset.mem_inversions] at hp
    refine ⟨(σ j, σ i), Finset.mem_inversions.mpr ⟨Finset.mem_univ _, Finset.mem_univ _,
      hp.2.2.2, by simpa using hp.2.2.1⟩, ?_⟩
    simp [f]

/-- Every permutation of `Fin N` has at most `N.choose 2` inversions. -/
theorem permInversions_le_choose_two {N : ℕ} (σ : Equiv.Perm (Fin N)) :
    permInversions σ ≤ N.choose 2 := by
  rw [permInversions_def, Finset.inversions_univ]
  have hsub : (Finset.univ.filter fun p : Fin N × Fin N ↦ p.1 < p.2 ∧ σ p.2 < σ p.1) ⊆
      Finset.univ.filter fun p : Fin N × Fin N ↦ p.1 < p.2 :=
    fun _ hp ↦ Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2.1⟩
  calc (Finset.univ.filter fun p : Fin N × Fin N ↦ p.1 < p.2 ∧ σ p.2 < σ p.1).card
      ≤ (Finset.univ.filter fun p : Fin N × Fin N ↦ p.1 < p.2).card := Finset.card_le_card hsub
    _ = N.choose 2 := by rw [Fintype.card_product_filter_lt, Fintype.card_fin]

/-- Unique grid block index `u : Fin k` containing `i : Fin N` (`X u.castSucc ≤ i < X u.succ`). -/
def DiscreteGrid.blockOf {k N : ℕ} (X : DiscreteGrid k N) (i : Fin N) : Fin k :=
  (Finset.univ.filter fun u : Fin k ↦ X u.castSucc ≤ i.val).max' (by
    have hk : k ≠ 0 := by
      rintro rfl
      have hN : N = 0 := X.apply_last.symm.trans X.apply_zero
      exact Nat.not_lt_zero i.val (hN ▸ i.isLt)
    have : NeZero k := ⟨hk⟩
    exact ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ 0, by simp⟩⟩)

/-- `DiscreteGrid.blockOf X i` is the unique block containing `i : Fin N`. -/
theorem DiscreteGrid.mem_blockOf {k N : ℕ} (X : DiscreteGrid k N) (i : Fin N) :
    X (X.blockOf i).castSucc ≤ i.val ∧ i.val < X (X.blockOf i).succ := by
  let S := Finset.univ.filter fun u : Fin k ↦ X u.castSucc ≤ i.val
  have hne : S.Nonempty := by
    have hk : k ≠ 0 := by
      rintro rfl
      have hN : N = 0 := X.apply_last.symm.trans X.apply_zero
      exact Nat.not_lt_zero i.val (hN ▸ i.isLt)
    have : NeZero k := ⟨hk⟩
    exact ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ 0, by simp⟩⟩
  have hmem : X.blockOf i ∈ S := Finset.max'_mem S hne
  refine ⟨(Finset.mem_filter.mp hmem).2, ?_⟩
  by_contra hge
  have hle : X (X.blockOf i).succ ≤ i.val := Nat.le_of_not_lt hge
  by_cases hlast : (X.blockOf i).val + 1 = k
  · have hsucc_last : (X.blockOf i).succ = Fin.last k := Fin.ext hlast
    rw [hsucc_last, X.apply_last] at hle
    exact i.isLt.not_ge hle
  · have hlt : (X.blockOf i).val + 1 < k :=
      lt_of_le_of_ne (Nat.succ_le_of_lt (X.blockOf i).isLt) hlast
    let u' : Fin k := ⟨(X.blockOf i).val + 1, hlt⟩
    have hcast : u'.castSucc = (X.blockOf i).succ := Fin.ext rfl
    have hu'_mem : u' ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ u', hcast ▸ hle⟩
    have hmax : u' ≤ X.blockOf i := Finset.le_max' S u' hu'_mem
    change (X.blockOf i).val + 1 ≤ (X.blockOf i).val at hmax
    omega

/-- Uniqueness of the grid block index `u : Fin k` containing `i : Fin N`. -/
theorem DiscreteGrid.eq_blockOf_iff {k N : ℕ} (X : DiscreteGrid k N) (i : Fin N) (u : Fin k) :
    (X u.castSucc ≤ i.val ∧ i.val < X u.succ) ↔ u = X.blockOf i := by
  refine ⟨fun ⟨h1, h2⟩ ↦ ?_, fun h ↦ h ▸ X.mem_blockOf i⟩
  obtain ⟨hb1, hb2⟩ := X.mem_blockOf i
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · have hle : X u.succ ≤ X (X.blockOf i).castSucc :=
      X.monotone (Fin.succ_le_castSucc_iff.mpr hlt)
    omega
  · have hle : X (X.blockOf i).succ ≤ X u.castSucc :=
      X.monotone (Fin.succ_le_castSucc_iff.mpr hlt)
    omega

/-- Every point `p : Fin N × Fin N` belongs to a unique grid rectangle `(u, v) : Fin k × Fin l`. -/
theorem existsUnique_discrete_grid_block {k l N : ℕ} (X : DiscreteGrid k N) (Y : DiscreteGrid l N)
    (p : Fin N × Fin N) :
    ∃! uv : Fin k × Fin l,
      X uv.1.castSucc ≤ p.1.val ∧ p.1.val < X uv.1.succ ∧
      Y uv.2.castSucc ≤ p.2.val ∧ p.2.val < Y uv.2.succ := by
  refine ⟨(X.blockOf p.1, Y.blockOf p.2), ?_, ?_⟩
  · exact ⟨(X.mem_blockOf p.1).1, (X.mem_blockOf p.1).2,
      (Y.mem_blockOf p.2).1, (Y.mem_blockOf p.2).2⟩
  · rintro ⟨u, v⟩ ⟨hu1, hu2, hv1, hv2⟩
    exact Prod.ext ((X.eq_blockOf_iff p.1 u).mp ⟨hu1, hu2⟩)
      ((Y.eq_blockOf_iff p.2 v).mp ⟨hv1, hv2⟩)

/-- Membership in the discrete domain `Ω^{X,Y,I} ⊆ Fin N × Fin N` (`0`-indexed counterpart of
`{1, …, N}²`, where `X_{u-1} < x ≤ X_u` is `X u.castSucc ≤ i.val ∧ i.val < X u.succ`). -/
def inDiscreteDomain {k l N : ℕ} (X : DiscreteGrid k N) (Y : DiscreteGrid l N)
    (I : Matrix (Fin k) (Fin l) Bool) (p : Fin N × Fin N) : Prop :=
  ∃ u : Fin k, ∃ v : Fin l,
    X u.castSucc ≤ p.1.val ∧ p.1.val < X u.succ ∧
    Y v.castSucc ≤ p.2.val ∧ p.2.val < Y v.succ ∧ I u v = true

/-- Definitional unfolding of `inDiscreteDomain`. -/
theorem inDiscreteDomain_def {k l N : ℕ} (X : DiscreteGrid k N) (Y : DiscreteGrid l N)
    (I : Matrix (Fin k) (Fin l) Bool) (p : Fin N × Fin N) :
    inDiscreteDomain X Y I p ↔
      ∃ u : Fin k, ∃ v : Fin l,
        X u.castSucc ≤ p.1.val ∧ p.1.val < X u.succ ∧
        Y v.castSucc ≤ p.2.val ∧ p.2.val < Y v.succ ∧ I u v = true := Iff.rfl

/-- Exact evaluation of `inDiscreteDomain` via unique grid block lookup. -/
@[simp, grind =]
theorem inDiscreteDomain_iff_blockOf {k l N : ℕ} (X : DiscreteGrid k N) (Y : DiscreteGrid l N)
    (I : Matrix (Fin k) (Fin l) Bool) (p : Fin N × Fin N) :
    inDiscreteDomain X Y I p ↔ I (X.blockOf p.1) (Y.blockOf p.2) = true := by
  rw [inDiscreteDomain_def]
  refine ⟨?_, fun h ↦ ⟨X.blockOf p.1, Y.blockOf p.2, (X.mem_blockOf p.1).1,
      (X.mem_blockOf p.1).2, (Y.mem_blockOf p.2).1, (Y.mem_blockOf p.2).2, h⟩⟩
  rintro ⟨u, v, hu1, hu2, hv1, hv2, hI⟩
  rwa [← (X.eq_blockOf_iff p.1 u).mp ⟨hu1, hu2⟩, ← (Y.eq_blockOf_iff p.2 v).mp ⟨hv1, hv2⟩]

/-- Decidability of `inDiscreteDomain X Y I p`. -/
instance instDecidableInDiscreteDomain {k l N : ℕ} (X : DiscreteGrid k N) (Y : DiscreteGrid l N)
    (I : Matrix (Fin k) (Fin l) Bool) (p : Fin N × Fin N) :
    Decidable (inDiscreteDomain X Y I p) :=
  decidable_of_iff (I (X.blockOf p.1) (Y.blockOf p.2) = true)
    (inDiscreteDomain_iff_blockOf X Y I p).symm

/-- A permutation `σ : Equiv.Perm (Fin N)` is **restricted by `Ω^{X,Y,I}`** if `(σ m, m)` lies in
`Ω^{X,Y,I}` for every `m : Fin N`. -/
def IsRestrictedPerm {k l N : ℕ} (X : DiscreteGrid k N) (Y : DiscreteGrid l N)
    (I : Matrix (Fin k) (Fin l) Bool) (σ : Equiv.Perm (Fin N)) : Prop :=
  ∀ m : Fin N, inDiscreteDomain X Y I (σ m, m)

/-- Definitional unfolding of `IsRestrictedPerm`. -/
theorem isRestrictedPerm_def {k l N : ℕ} (X : DiscreteGrid k N) (Y : DiscreteGrid l N)
    (I : Matrix (Fin k) (Fin l) Bool) (σ : Equiv.Perm (Fin N)) :
    IsRestrictedPerm X Y I σ ↔ ∀ m : Fin N, inDiscreteDomain X Y I (σ m, m) := Iff.rfl

@[simp, grind =]
theorem isRestrictedPerm_iff {k l N : ℕ} {X : DiscreteGrid k N} {Y : DiscreteGrid l N}
    {I : Matrix (Fin k) (Fin l) Bool} {σ : Equiv.Perm (Fin N)} :
    IsRestrictedPerm X Y I σ ↔ ∀ m : Fin N, I (X.blockOf (σ m)) (Y.blockOf m) = true := by
  simp [IsRestrictedPerm]

/-- Decidability of `IsRestrictedPerm X Y I`. -/
instance instDecidablePredIsRestrictedPerm {k l N : ℕ} (X : DiscreteGrid k N)
    (Y : DiscreteGrid l N) (I : Matrix (Fin k) (Fin l) Bool) :
    DecidablePred (IsRestrictedPerm X Y I) :=
  fun σ ↦ decidable_of_iff (∀ m : Fin N, inDiscreteDomain X Y I (σ m, m)) Iff.rfl

/-- Finite set of all permutations of `Fin N` restricted by `Ω^{X,Y,I}`. -/
def restrictedPermFinset {k l N : ℕ} (X : DiscreteGrid k N) (Y : DiscreteGrid l N)
    (I : Matrix (Fin k) (Fin l) Bool) : Finset (Equiv.Perm (Fin N)) :=
  Finset.univ.filter (IsRestrictedPerm X Y I)

/-- Definitional unfolding of `restrictedPermFinset`. -/
theorem restrictedPermFinset_def {k l N : ℕ} (X : DiscreteGrid k N) (Y : DiscreteGrid l N)
    (I : Matrix (Fin k) (Fin l) Bool) :
    restrictedPermFinset X Y I = Finset.univ.filter (IsRestrictedPerm X Y I) := rfl

@[simp, grind =]
theorem mem_restrictedPermFinset {k l N : ℕ} {X : DiscreteGrid k N} {Y : DiscreteGrid l N}
    {I : Matrix (Fin k) (Fin l) Bool} {σ : Equiv.Perm (Fin N)} :
    σ ∈ restrictedPermFinset X Y I ↔ IsRestrictedPerm X Y I σ := by
  simp [restrictedPermFinset]

/-- Unnormalized Mallows weight `q ^ permInversions σ` of a permutation `σ`. -/
def mallowsWeight {N : ℕ} (q : ℝ) (σ : Equiv.Perm (Fin N)) : ℝ :=
  q ^ permInversions σ

/-- Definitional unfolding of `mallowsWeight`. -/
theorem mallowsWeight_def {N : ℕ} (q : ℝ) (σ : Equiv.Perm (Fin N)) :
    mallowsWeight q σ = q ^ permInversions σ := rfl

@[simp, grind =]
theorem mallowsWeight_one {N : ℕ} (q : ℝ) : mallowsWeight q (1 : Equiv.Perm (Fin N)) = 1 := by
  simp [mallowsWeight]

/-- For `q > 0`, every Mallows weight is strictly positive. -/
theorem mallowsWeight_pos {N : ℕ} {q : ℝ} (hq : 0 < q) (σ : Equiv.Perm (Fin N)) :
    0 < mallowsWeight q σ := pow_pos hq _

/-- Partition function `Z = ∑_{σ ∈ Ω^{X,Y,I}} q^{inv(σ)}` of the restricted Mallows measure. -/
def mallowsPartitionFun {k l N : ℕ} (X : DiscreteGrid k N) (Y : DiscreteGrid l N)
    (I : Matrix (Fin k) (Fin l) Bool) (q : ℝ) : ℝ :=
  ∑ σ ∈ restrictedPermFinset X Y I, mallowsWeight q σ

/-- Definitional unfolding of `mallowsPartitionFun`. -/
theorem mallowsPartitionFun_def {k l N : ℕ} (X : DiscreteGrid k N) (Y : DiscreteGrid l N)
    (I : Matrix (Fin k) (Fin l) Bool) (q : ℝ) :
    mallowsPartitionFun X Y I q = ∑ σ ∈ restrictedPermFinset X Y I, mallowsWeight q σ := rfl

/-- The restricted Mallows partition function is strictly positive whenever `0 < q` and at least one
restricted permutation exists. -/
theorem mallowsPartitionFun_pos {k l N : ℕ} {X : DiscreteGrid k N} {Y : DiscreteGrid l N}
    {I : Matrix (Fin k) (Fin l) Bool} {q : ℝ}
    (hne : (restrictedPermFinset X Y I).Nonempty) (hq : 0 < q) :
    0 < mallowsPartitionFun X Y I q :=
  Finset.sum_pos (fun σ _ ↦ mallowsWeight_pos hq σ) hne

/-- Probability `Prob(S)` of an event `S ⊆ Equiv.Perm (Fin N)` under the Mallows measure restricted
to `Ω^{X,Y,I}`. -/
def mallowsProb {k l N : ℕ} (X : DiscreteGrid k N) (Y : DiscreteGrid l N)
    (I : Matrix (Fin k) (Fin l) Bool) (q : ℝ) (S : Set (Equiv.Perm (Fin N))) : ℝ :=
  (∑ σ ∈ restrictedPermFinset X Y I, S.indicator (mallowsWeight q) σ) /
    mallowsPartitionFun X Y I q

/-- Definitional unfolding of `mallowsProb`. -/
theorem mallowsProb_def {k l N : ℕ} (X : DiscreteGrid k N) (Y : DiscreteGrid l N)
    (I : Matrix (Fin k) (Fin l) Bool) (q : ℝ) (S : Set (Equiv.Perm (Fin N))) :
    mallowsProb X Y I q S =
      (∑ σ ∈ restrictedPermFinset X Y I, S.indicator (mallowsWeight q) σ) /
        mallowsPartitionFun X Y I q := rfl

/-- Filter-sum expression for `mallowsProb` when membership in `S` is decidable. -/
theorem mallowsProb_eq_sum_filter {k l N : ℕ} (X : DiscreteGrid k N) (Y : DiscreteGrid l N)
    (I : Matrix (Fin k) (Fin l) Bool) (q : ℝ) (S : Set (Equiv.Perm (Fin N)))
    [DecidablePred (· ∈ S)] :
    mallowsProb X Y I q S =
      (∑ σ ∈ (restrictedPermFinset X Y I).filter (· ∈ S), mallowsWeight q σ) /
        mallowsPartitionFun X Y I q := by
  rw [mallowsProb_def, Finset.sum_indicator_eq_sum_filter]

@[simp]
theorem mallowsProb_empty {k l N : ℕ} (X : DiscreteGrid k N) (Y : DiscreteGrid l N)
    (I : Matrix (Fin k) (Fin l) Bool) (q : ℝ) :
    mallowsProb X Y I q ∅ = 0 := by simp [mallowsProb]

/-- Total probability `mallowsProb X Y I q Set.univ = 1` when `0 < q` and a restricted permutation
exists. -/
theorem mallowsProb_univ_eq_one {k l N : ℕ} {X : DiscreteGrid k N} {Y : DiscreteGrid l N}
    {I : Matrix (Fin k) (Fin l) Bool} {q : ℝ}
    (hne : (restrictedPermFinset X Y I).Nonempty) (hq : 0 < q) :
    mallowsProb X Y I q Set.univ = 1 := by
  simp only [mallowsProb_def, Set.indicator_univ]
  exact div_self (mallowsPartitionFun_pos hne hq).ne'

/-- Complement rule `mallowsProb X Y I q Sᶜ = 1 - mallowsProb X Y I q S`. -/
theorem mallowsProb_compl {k l N : ℕ} {X : DiscreteGrid k N} {Y : DiscreteGrid l N}
    {I : Matrix (Fin k) (Fin l) Bool} {q : ℝ}
    (hne : (restrictedPermFinset X Y I).Nonempty) (hq : 0 < q) (S : Set (Equiv.Perm (Fin N))) :
    mallowsProb X Y I q Sᶜ = 1 - mallowsProb X Y I q S := by
  have hZ : mallowsPartitionFun X Y I q ≠ 0 := (mallowsPartitionFun_pos hne hq).ne'
  have hadd : ∀ σ : Equiv.Perm (Fin N),
      Sᶜ.indicator (mallowsWeight q) σ + S.indicator (mallowsWeight q) σ = mallowsWeight q σ :=
    fun σ ↦ by
      rw [add_comm]
      exact congrFun (Set.indicator_self_add_compl S (mallowsWeight q)) σ
  have hsum : (∑ σ ∈ restrictedPermFinset X Y I, Sᶜ.indicator (mallowsWeight q) σ) =
      mallowsPartitionFun X Y I q -
        ∑ σ ∈ restrictedPermFinset X Y I, S.indicator (mallowsWeight q) σ := by
    rw [mallowsPartitionFun_def, eq_sub_iff_add_eq, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun σ _ ↦ hadd σ
  rw [mallowsProb_def, mallowsProb_def, hsum, sub_div, div_self hZ]

/-- Gorin–Kenyon empirical permuton `μ_σ` placing Lebesgue density `N` on each square
`[σ(m)/N, (σ(m)+1)/N] × [m/N, (m+1)/N]` (`m : Fin N`), defined as `(empiricalPermuton σ).swap`. -/
def permPermuton {N : ℕ} [NeZero N] (σ : Equiv.Perm (Fin N)) : Permuton :=
  (empiricalPermuton σ).swap

/-- Definitional unfolding of `permPermuton`. -/
theorem permPermuton_def {N : ℕ} [NeZero N] (σ : Equiv.Perm (Fin N)) :
    permPermuton σ = (empiricalPermuton σ).swap := rfl

/-- Exact identification `permPermuton σ = empiricalPermuton σ.symm`. -/
@[simp, grind =]
theorem permPermuton_eq_empiricalPermuton_symm {N : ℕ} [NeZero N] (σ : Equiv.Perm (Fin N)) :
    permPermuton σ = empiricalPermuton σ.symm :=
  swap_empiricalPermuton σ

/-- Cell mass of `permPermuton σ` on `empiricalCell N i j`: `(N : ℝ)⁻¹` iff `i = σ j`, else `0`. -/
theorem permPermuton_measureReal_cell {N : ℕ} [NeZero N] (σ : Equiv.Perm (Fin N)) (i j : Fin N) :
    (permPermuton σ).toMeasure.real (empiricalCell N i j) =
      if σ j = i then (N : ℝ)⁻¹ else 0 := by
  rw [permPermuton_eq_empiricalPermuton_symm, empiricalPermuton_measureReal_cell]
  have heq : (σ.symm i = j) ↔ (σ j = i) :=
    ⟨fun h ↦ by subst h; simp, fun h ↦ by subst h; simp⟩
  exact if_congr heq rfl rfl

end Papers.arxiv_2408_14446
