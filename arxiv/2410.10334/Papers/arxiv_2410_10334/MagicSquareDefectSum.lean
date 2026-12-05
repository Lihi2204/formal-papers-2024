module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Souvik Ray, "Component Spectrum of Large
   Sparse Uniformly Random Magical Squares", arXiv:2410.10334, https://arxiv.org/abs/2410.10334v1.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_10334.BipartiteConfig

import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Perm

/-!
# Isolated-`2` Matching vs. Defect-Core Decomposition and Bipartite Component Bound

Formalizes the isolated-`2` matching vs. defect-core decomposition of `DerangMatrix n r` and the
bipartite connected-component inequality supporting Equation `\label{asymp}` of Souvik Ray,
*Component Spectrum of Large Sparse Uniformly Random Magical Squares* (`arXiv:2410.10334v1`),
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Isolated-`2` matching vs. defect-core decomposition**: decomposes `DerangMatrix n r` into a
   partial matching of `k` isolated-`2` entries and a complementary core
   `E : DefectDerangMatrix (n - k) r` (`DefectDerangMatrix m 2` collapses to `0`), factoring
   `derangWeight` into `matchingSum n r + defectWeightSum n r`.
2. **Falling-factorial ratio & bipartite component inequality**: bounds
   $(n)_k^2 r^{2k} / (nr)_{2k} \le 2^k$ (`descFactorial_ratio_le_two_pow`) and establishes
   `6 * (u' + v') ≤ 5 * K'` for any defect derangement matrix (`defect_component_ineq`) via its
   bipartite support `SimpleGraph`.

## Source correspondence

Source file: `main.tex` (`arXiv:2410.10334v1`, Section 1).

## Formalization Notes

None.
-/

public section

open scoped BigOperators Nat

namespace Papers.arxiv_2410_10334.MagicSquare

/-! ### 1. Isolated-`2` Matching vs. Defect-Core Decomposition -/

section DefectDecomposition

private lemma matRowSum_eq {n : ℕ} (D : Matrix (Fin n) (Fin n) ℕ) (i : Fin n) :
    matRowSum D i = ∑ j : Fin n, D i j := by rfl

private lemma matColSum_eq {n : ℕ} (D : Matrix (Fin n) (Fin n) ℕ) (j : Fin n) :
    matColSum D j = ∑ i : Fin n, D i j := by rfl

/-- Entry `(i, j)` is an isolated `2` in `D` if `D i j = 2` and both row `i` and column `j`
have sum `2`. -/
def IsIsolatedTwo {n : ℕ} (D : Matrix (Fin n) (Fin n) ℕ) (i j : Fin n) : Prop :=
  D i j = 2 ∧ matRowSum D i = 2 ∧ matColSum D j = 2

/-- Definitional unfolding of `IsIsolatedTwo`. -/
theorem isIsolatedTwo_def {n : ℕ} (D : Matrix (Fin n) (Fin n) ℕ) (i j : Fin n) :
    IsIsolatedTwo D i j ↔ D i j = 2 ∧ matRowSum D i = 2 ∧ matColSum D j = 2 :=
  Iff.rfl

/-- Characterization of `IsIsolatedTwo`. -/
@[simp, grind =]
theorem isIsolatedTwo_iff {n : ℕ} (D : Matrix (Fin n) (Fin n) ℕ) (i j : Fin n) :
    IsIsolatedTwo D i j ↔ D i j = 2 ∧ matRowSum D i = 2 ∧ matColSum D j = 2 :=
  Iff.rfl

instance instDecidableIsIsolatedTwo {n : ℕ} (D : Matrix (Fin n) (Fin n) ℕ) (i j : Fin n) :
    Decidable (IsIsolatedTwo D i j) :=
  inferInstanceAs (Decidable (D i j = 2 ∧ matRowSum D i = 2 ∧ matColSum D j = 2))

/-- If `(i, j)` is an isolated `2` in `D`, every other entry in row `i` is `0`. -/
theorem IsIsolatedTwo.eq_zero_of_ne_col {n : ℕ} {D : Matrix (Fin n) (Fin n) ℕ} {i j j' : Fin n}
    (h : IsIsolatedTwo D i j) (hne : j' ≠ j) : D i j' = 0 := by
  have hsum := Finset.sum_le_sum_of_subset (f := fun k ↦ D i k)
    (Finset.subset_univ ({j, j'} : Finset (Fin n)))
  rw [Finset.sum_pair hne.symm] at hsum
  have hrow : ∑ k : Fin n, D i k = 2 := h.2.1
  have hij : D i j = 2 := h.1
  omega

/-- If `(i, j)` is an isolated `2` in `D`, every other entry in column `j` is `0`. -/
theorem IsIsolatedTwo.eq_zero_of_ne_row {n : ℕ} {D : Matrix (Fin n) (Fin n) ℕ} {i i' j : Fin n}
    (h : IsIsolatedTwo D i j) (hne : i' ≠ i) : D i' j = 0 := by
  have hsum := Finset.sum_le_sum_of_subset (f := fun k ↦ D k j)
    (Finset.subset_univ ({i, i'} : Finset (Fin n)))
  rw [Finset.sum_pair hne.symm] at hsum
  have hcol : ∑ k : Fin n, D k j = 2 := h.2.2
  have hij : D i j = 2 := h.1
  omega

/-- Predicate for defect derangement matrices: `IsDerangMatrix n r D` with no isolated `2`s. -/
def IsDefectDerangMatrix (n r : ℕ) (D : Matrix (Fin n) (Fin n) ℕ) : Prop :=
  IsDerangMatrix n r D ∧ ∀ i j : Fin n, ¬ IsIsolatedTwo D i j

/-- Definitional unfolding of `IsDefectDerangMatrix`. -/
theorem isDefectDerangMatrix_def (n r : ℕ) (D : Matrix (Fin n) (Fin n) ℕ) :
    IsDefectDerangMatrix n r D ↔ IsDerangMatrix n r D ∧ ∀ i j : Fin n, ¬ IsIsolatedTwo D i j :=
  Iff.rfl

/-- Characterization of `IsDefectDerangMatrix`. -/
@[simp, grind =]
theorem isDefectDerangMatrix_iff (n r : ℕ) (D : Matrix (Fin n) (Fin n) ℕ) :
    IsDefectDerangMatrix n r D ↔ IsDerangMatrix n r D ∧ ∀ i j : Fin n, ¬ IsIsolatedTwo D i j :=
  Iff.rfl

instance instDecidableIsDefectDerangMatrix (n r : ℕ) (D : Matrix (Fin n) (Fin n) ℕ) :
    Decidable (IsDefectDerangMatrix n r D) :=
  inferInstanceAs (Decidable (IsDerangMatrix n r D ∧ ∀ i j : Fin n, ¬ IsIsolatedTwo D i j))

/-- The finite type of `n × n` defect derangement matrices for line sum `r`. -/
@[ext]
structure DefectDerangMatrix (n r : ℕ) : Type where
  /-- Underlying nonnegative integer matrix. -/
  toMatrix : Matrix (Fin n) (Fin n) ℕ
  /-- Proof that `toMatrix` is a defect derangement matrix. -/
  isDefect : IsDefectDerangMatrix n r toMatrix

namespace DefectDerangMatrix

/-- Underlying `IsDerangMatrix` property of a `DefectDerangMatrix`. -/
theorem isDerangMatrix {n r : ℕ} (E : DefectDerangMatrix n r) :
    IsDerangMatrix n r E.toMatrix :=
  (isDefectDerangMatrix_iff n r E.toMatrix).mp E.isDefect |>.1

/-- No entry pair `(i, j)` of `E : DefectDerangMatrix n r` is an isolated `2`. -/
theorem not_isIsolatedTwo {n r : ℕ} (E : DefectDerangMatrix n r) (i j : Fin n) :
    ¬ IsIsolatedTwo E.toMatrix i j :=
  ((isDefectDerangMatrix_iff n r E.toMatrix).mp E.isDefect).2 i j

/-- Coercion to `DerangMatrix n r`. -/
def toDerangMatrix {n r : ℕ} (E : DefectDerangMatrix n r) : DerangMatrix n r :=
  ⟨E.toMatrix, E.isDerangMatrix⟩

/-- Definitional unfolding of `DefectDerangMatrix.toDerangMatrix`. -/
theorem toDerangMatrix_def {n r : ℕ} (E : DefectDerangMatrix n r) :
    E.toDerangMatrix = ⟨E.toMatrix, E.isDerangMatrix⟩ := by rfl

@[simp, grind =]
theorem toDerangMatrix_val {n r : ℕ} (E : DefectDerangMatrix n r) :
    E.toDerangMatrix.1 = E.toMatrix := by rfl

instance instDecidableEq (n r : ℕ) : DecidableEq (DefectDerangMatrix n r) :=
  fun D E ↦ decidable_of_iff (D.toMatrix = E.toMatrix) DefectDerangMatrix.ext_iff.symm

instance instFintype (n r : ℕ) : Fintype (DefectDerangMatrix n r) :=
  Fintype.ofEquiv { D : DerangMatrix n r // ∀ i j : Fin n, ¬ IsIsolatedTwo D.1 i j }
    { toFun := fun ⟨D, hD⟩ ↦ ⟨D.1, (isDefectDerangMatrix_iff n r D.1).mpr ⟨D.2, hD⟩⟩
      invFun := fun E ↦ ⟨⟨E.toMatrix, E.isDerangMatrix⟩, E.not_isIsolatedTwo⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl }

/-- The zero matrix is a defect derangement matrix for all `n, r`. -/
theorem isDefectDerangMatrix_zero (n r : ℕ) :
    IsDefectDerangMatrix n r (0 : Matrix (Fin n) (Fin n) ℕ) := by
  rw [isDefectDerangMatrix_iff]
  refine ⟨⟨fun _ _ ↦ by simp, fun _ ↦ by simp [matRowSum_eq], fun _ ↦ by simp [matColSum_eq]⟩,
    fun _ _ h ↦ ?_⟩
  have h0 : ((0 : Matrix (Fin n) (Fin n) ℕ) _ _) = 2 := h.1
  simp at h0

instance instZero (n r : ℕ) : Zero (DefectDerangMatrix n r) :=
  ⟨⟨0, isDefectDerangMatrix_zero n r⟩⟩

/-- The zero `DefectDerangMatrix n r` has underlying matrix `0`. -/
@[simp, grind =]
theorem toMatrix_zero (n r : ℕ) : (0 : DefectDerangMatrix n r).toMatrix = 0 := by rfl

/-- Every entry of `E : DefectDerangMatrix n r` differs from `1`. -/
theorem entry_ne_one {n r : ℕ} (E : DefectDerangMatrix n r) (i j : Fin n) :
    E.toMatrix i j ≠ 1 := E.isDerangMatrix.1 i j

/-- Every row sum of `E : DefectDerangMatrix n r` is at most `r`. -/
theorem rowSum_le {n r : ℕ} (E : DefectDerangMatrix n r) (i : Fin n) :
    matRowSum E.toMatrix i ≤ r := E.isDerangMatrix.2.1 i

/-- Every column sum of `E : DefectDerangMatrix n r` is at most `r`. -/
theorem colSum_le {n r : ℕ} (E : DefectDerangMatrix n r) (j : Fin n) :
    matColSum E.toMatrix j ≤ r := E.isDerangMatrix.2.2 j

/-- Every entry of `E : DefectDerangMatrix n r` is at most `r`. -/
theorem entry_le {n r : ℕ} (E : DefectDerangMatrix n r) (i j : Fin n) :
    E.toMatrix i j ≤ r := E.toDerangMatrix.entry_le i j

/-- Total sum of `E : DefectDerangMatrix n r` is at most `n * r`. -/
theorem totalSum_le {n r : ℕ} (E : DefectDerangMatrix n r) :
    matTotalSum E.toMatrix ≤ n * r := E.toDerangMatrix.totalSum_le

/-- For `r = 2`, every defect derangement matrix vanishes identically. -/
theorem eq_zero_of_two {m : ℕ} (E : DefectDerangMatrix m 2) : E = 0 := by
  ext i j
  by_contra hne
  have hnz : E.toMatrix i j ≠ 0 := by simpa using hne
  have hne1 : E.toMatrix i j ≠ 1 := E.entry_ne_one i j
  have hle : E.toMatrix i j ≤ 2 := E.entry_le i j
  have h2 : E.toMatrix i j = 2 := by omega
  have hr_ge : 2 ≤ matRowSum E.toMatrix i :=
    h2.symm.trans_le (Finset.single_le_sum (f := fun k ↦ E.toMatrix i k)
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j))
  have hc_ge : 2 ≤ matColSum E.toMatrix j :=
    h2.symm.trans_le (Finset.single_le_sum (f := fun k ↦ E.toMatrix k j)
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i))
  have hr_le := E.rowSum_le i
  have hc_le := E.colSum_le j
  exact E.not_isIsolatedTwo i j ⟨h2, by omega, by omega⟩

instance instSubsingletonTwo (m : ℕ) : Subsingleton (DefectDerangMatrix m 2) :=
  ⟨fun A B ↦ (eq_zero_of_two A).trans (eq_zero_of_two B).symm⟩

end DefectDerangMatrix

/-- Relative weight $w_{\mathrm{rel}}(n, r, k, E)$ of a defect core `E` after extracting `k`
isolated-`2` entries. -/
noncomputable def derangWeightRel (n r k : ℕ) (E : DefectDerangMatrix (n - k) r) : ℝ :=
  (((n * r - 2 * k - matTotalSum E.toMatrix)! : ℕ) : ℝ) / (((n * r - 2 * k)! : ℕ) : ℝ) *
    (∏ i : Fin (n - k), ((r ! : ℕ) : ℝ) / (((r - matRowSum E.toMatrix i)! : ℕ) : ℝ)) *
    (∏ j : Fin (n - k), ((r ! : ℕ) : ℝ) / (((r - matColSum E.toMatrix j)! : ℕ) : ℝ)) *
    ∏ i : Fin (n - k), ∏ j : Fin (n - k),
      ((numDerangements (E.toMatrix i j) : ℕ) : ℝ) / (((E.toMatrix i j)! : ℕ) : ℝ)

/-- Definitional unfolding of `derangWeightRel`. -/
theorem derangWeightRel_def (n r k : ℕ) (E : DefectDerangMatrix (n - k) r) :
    derangWeightRel n r k E =
      (((n * r - 2 * k - matTotalSum E.toMatrix)! : ℕ) : ℝ) / (((n * r - 2 * k)! : ℕ) : ℝ) *
        (∏ i : Fin (n - k), ((r ! : ℕ) : ℝ) / (((r - matRowSum E.toMatrix i)! : ℕ) : ℝ)) *
        (∏ j : Fin (n - k), ((r ! : ℕ) : ℝ) / (((r - matColSum E.toMatrix j)! : ℕ) : ℝ)) *
        ∏ i : Fin (n - k), ∏ j : Fin (n - k),
          ((numDerangements (E.toMatrix i j) : ℕ) : ℝ) / (((E.toMatrix i j)! : ℕ) : ℝ) := by
  rfl

/-- At `E = 0`, the relative defect weight equals `1`. -/
@[simp]
theorem derangWeightRel_zero (n r k : ℕ) : derangWeightRel n r k 0 = 1 := by
  have hsum : matTotalSum (0 : DefectDerangMatrix (n - k) r).toMatrix = 0 := by
    rw [matTotalSum_eq_sum_rowSum]; simp [matRowSum_eq]
  have hrow : ∀ i : Fin (n - k),
      matRowSum (0 : DefectDerangMatrix (n - k) r).toMatrix i = 0 := fun i ↦ by
    simp [matRowSum_eq]
  have hcol : ∀ j : Fin (n - k),
      matColSum (0 : DefectDerangMatrix (n - k) r).toMatrix j = 0 := fun j ↦ by
    simp [matColSum_eq]
  rw [derangWeightRel_def, hsum, Nat.sub_zero, div_self (by positivity)]
  simp_rw [hrow, hcol]
  simp [div_self (by positivity : ((r ! : ℕ) : ℝ) ≠ 0)]

/-- Nonnegativity of `derangWeightRel`. -/
theorem derangWeightRel_nonneg (n r k : ℕ) (E : DefectDerangMatrix (n - k) r) :
    0 ≤ derangWeightRel n r k E := by
  rw [derangWeightRel_def]
  have h1 : 0 ≤ ∏ i : Fin (n - k),
      ((r ! : ℕ) : ℝ) / (((r - matRowSum E.toMatrix i)! : ℕ) : ℝ) :=
    Finset.prod_nonneg fun _ _ ↦ by positivity
  have h2 : 0 ≤ ∏ j : Fin (n - k),
      ((r ! : ℕ) : ℝ) / (((r - matColSum E.toMatrix j)! : ℕ) : ℝ) :=
    Finset.prod_nonneg fun _ _ ↦ by positivity
  have h3 : 0 ≤ ∏ i : Fin (n - k), ∏ j : Fin (n - k),
      ((numDerangements (E.toMatrix i j) : ℕ) : ℝ) / (((E.toMatrix i j)! : ℕ) : ℝ) :=
    Finset.prod_nonneg fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦ by positivity
  positivity

private def isoRows {n : ℕ} (D : Matrix (Fin n) (Fin n) ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun i ↦ ∃ j : Fin n, IsIsolatedTwo D i j

private def isoCols {n : ℕ} (D : Matrix (Fin n) (Fin n) ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun j ↦ ∃ i : Fin n, IsIsolatedTwo D i j

private def complEquiv {n k : ℕ} (S : Finset (Fin n)) (hS : S.card = k) :
    Fin (n - k) ≃ {i : Fin n // i ∉ S} :=
  let hc : Sᶜ.card = n - k := by rw [Finset.card_compl, Fintype.card_fin, hS]
  (Sᶜ.orderIsoOfFin hc).toEquiv.trans (Equiv.subtypeEquivRight fun _ ↦ Finset.mem_compl)

private lemma isoPair_unique {n : ℕ} {D : Matrix (Fin n) (Fin n) ℕ} {i₁ i₂ j₁ j₂ : Fin n}
    (h₁ : IsIsolatedTwo D i₁ j₁) (h₂ : IsIsolatedTwo D i₂ j₂) : i₁ = i₂ ↔ j₁ = j₂ := by
  constructor
  · rintro rfl
    by_contra hne
    have h0 := h₁.eq_zero_of_ne_col (Ne.symm hne)
    have h2 := h₂.1
    omega
  · rintro rfl
    by_contra hne
    have h0 := h₁.eq_zero_of_ne_row (Ne.symm hne)
    have h2 := h₂.1
    omega

private lemma isIsolatedTwo_row_col_card {n : ℕ} (D : Matrix (Fin n) (Fin n) ℕ) :
    (isoRows D).card = (isoCols D).card := by
  classical
  have hcard1 : (isoRows D).card =
      (Finset.univ.filter fun p : Fin n × Fin n ↦ IsIsolatedTwo D p.1 p.2).card := by
    refine Finset.card_bij (fun i hi ↦ (i, (Finset.mem_filter.mp hi).2.choose)) ?_ ?_ ?_
    · intro i hi
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2.choose_spec⟩
    · intro i₁ _ i₂ _ h
      exact congrArg Prod.fst h
    · intro ⟨i, j⟩ hp
      have hij : IsIsolatedTwo D i j := (Finset.mem_filter.mp hp).2
      have hi : i ∈ isoRows D := Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨j, hij⟩⟩
      refine ⟨i, hi, Prod.ext rfl ?_⟩
      exact (isoPair_unique hij (Finset.mem_filter.mp hi).2.choose_spec).mp rfl |>.symm
  have hcard2 : (isoCols D).card =
      (Finset.univ.filter fun p : Fin n × Fin n ↦ IsIsolatedTwo D p.1 p.2).card := by
    refine Finset.card_bij (fun j hj ↦ ((Finset.mem_filter.mp hj).2.choose, j)) ?_ ?_ ?_
    · intro j hj
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2.choose_spec⟩
    · intro j₁ _ j₂ _ h
      exact congrArg Prod.snd h
    · intro ⟨i, j⟩ hp
      have hij : IsIsolatedTwo D i j := (Finset.mem_filter.mp hp).2
      have hj : j ∈ isoCols D := Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨i, hij⟩⟩
      refine ⟨j, hj, Prod.ext ?_ rfl⟩
      exact (isoPair_unique hij (Finset.mem_filter.mp hj).2.choose_spec).mpr rfl |>.symm
  exact hcard1.trans hcard2.symm

private noncomputable def isoEquiv {n : ℕ} (D : Matrix (Fin n) (Fin n) ℕ) :
    (isoRows D : Type) ≃ (isoCols D : Type) := by
  classical
  refine
    { toFun := fun ⟨i, hi⟩ ↦
        ⟨(Finset.mem_filter.mp hi).2.choose,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨i, (Finset.mem_filter.mp hi).2.choose_spec⟩⟩⟩
      invFun := fun ⟨j, hj⟩ ↦
        ⟨(Finset.mem_filter.mp hj).2.choose,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨j, (Finset.mem_filter.mp hj).2.choose_spec⟩⟩⟩
      left_inv := fun ⟨i, hi⟩ ↦ by
        apply Subtype.ext
        dsimp only
        have h1 := (Finset.mem_filter.mp hi).2.choose_spec
        have hj : (Finset.mem_filter.mp hi).2.choose ∈ isoCols D :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨i, h1⟩⟩
        have h2 := (Finset.mem_filter.mp hj).2.choose_spec
        exact (isoPair_unique h2 h1).mpr rfl
      right_inv := fun ⟨j, hj⟩ ↦ by
        apply Subtype.ext
        dsimp only
        have h1 := (Finset.mem_filter.mp hj).2.choose_spec
        have hi : (Finset.mem_filter.mp hj).2.choose ∈ isoRows D :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨j, h1⟩⟩
        have h2 := (Finset.mem_filter.mp hi).2.choose_spec
        exact (isoPair_unique h2 h1).mp rfl }

private lemma isoEquiv_spec {n : ℕ} (D : Matrix (Fin n) (Fin n) ℕ) (i : isoRows D) :
    IsIsolatedTwo D i.1 (isoEquiv D i).1 :=
  (Finset.mem_filter.mp i.2).2.choose_spec

private abbrev IsoCore (n r : ℕ) : Type :=
  Σ (S : Finset (Fin n)) (T : {T : Finset (Fin n) // T.card = S.card}),
    (S ≃ T.1) × DefectDerangMatrix (n - S.card) r

private lemma isoCore_ext {n r : ℕ} {x y : IsoCore n r}
    (hS : x.1 = y.1) (hT : x.2.1.1 = y.2.1.1)
    (hφ : ∀ (i : Fin n) (hx : i ∈ x.1) (hy : i ∈ y.1),
      (x.2.2.1 ⟨i, hx⟩).1 = (y.2.2.1 ⟨i, hy⟩).1)
    (hE : ∀ (i j : Fin n) (hix : i ∉ x.1) (hiy : i ∉ y.1)
        (hjx : j ∉ x.2.1.1) (hjy : j ∉ y.2.1.1),
      x.2.2.2.toMatrix ((complEquiv x.1 rfl).symm ⟨i, hix⟩)
          ((complEquiv x.2.1.1 x.2.1.2).symm ⟨j, hjx⟩) =
        y.2.2.2.toMatrix ((complEquiv y.1 rfl).symm ⟨i, hiy⟩)
          ((complEquiv y.2.1.1 y.2.1.2).symm ⟨j, hjy⟩)) :
    x = y := by
  rcases x with ⟨S₁, ⟨T₁, hT₁⟩, ⟨φ₁, E₁⟩⟩
  rcases y with ⟨S₂, ⟨T₂, hT₂⟩, ⟨φ₂, E₂⟩⟩
  dsimp only at hS hT
  subst hS
  subst hT
  refine congrArg (fun p ↦ (⟨S₁, ⟨T₁, hT₁⟩, p⟩ : IsoCore n r)) (Prod.ext ?_ ?_)
  · exact Equiv.ext fun ⟨i, hi⟩ ↦ Subtype.ext (hφ i hi hi)
  · refine DefectDerangMatrix.ext (Matrix.ext fun i' j' ↦ ?_)
    have hi := (complEquiv S₁ rfl i').2
    have hj := (complEquiv T₁ hT₁ j').2
    simpa using hE (complEquiv S₁ rfl i').1 (complEquiv T₁ hT₁ j').1 hi hi hj hj

private noncomputable def toIsoCore {n r : ℕ} (D : DerangMatrix n r) : IsoCore n r := by
  classical
  let S := isoRows D.1
  let T := isoCols D.1
  have hT : T.card = S.card := (isIsolatedTwo_row_col_card D.1).symm
  let eS := complEquiv S rfl
  let eT := complEquiv T hT
  let E : Matrix (Fin (n - S.card)) (Fin (n - S.card)) ℕ :=
    Matrix.of fun i' j' ↦ D.1 (eS i').1 (eT j').1
  have hE_row : ∀ i' : Fin (n - S.card), matRowSum E i' = matRowSum D.1 (eS i').1 := fun i' ↦ by
    have hi : (eS i').1 ∉ S := (eS i').2
    have hsplit : ∑ j ∈ T, D.1 (eS i').1 j + ∑ j ∈ Tᶜ, D.1 (eS i').1 j =
        matRowSum D.1 (eS i').1 :=
      Finset.sum_add_sum_compl T (fun j ↦ D.1 (eS i').1 j)
    have hT0 : ∑ j ∈ T, D.1 (eS i').1 j = 0 := Finset.sum_eq_zero fun j hj ↦ by
      have hspec := isoEquiv_spec D.1 ((isoEquiv D.1).symm ⟨j, hj⟩)
      have hj' : (isoEquiv D.1 ((isoEquiv D.1).symm ⟨j, hj⟩)).1 = j := by
        rw [Equiv.apply_symm_apply]
      rw [hj'] at hspec
      exact hspec.eq_zero_of_ne_row fun heq ↦ hi (heq ▸ ((isoEquiv D.1).symm ⟨j, hj⟩).2)
    have hTc : ∑ j ∈ Tᶜ, D.1 (eS i').1 j = matRowSum E i' := by
      rw [matRowSum_eq]
      refine Finset.sum_bij (fun j hj ↦ eT.symm ⟨j, Finset.mem_compl.mp hj⟩)
        (fun _ _ ↦ Finset.mem_univ _) ?_ ?_ ?_
      · intro j₁ hj₁ j₂ hj₂ h
        have := congrArg (fun x ↦ (eT x).1) h
        simpa using this
      · intro j' _
        exact ⟨(eT j').1, Finset.mem_compl.mpr (eT j').2, by simp⟩
      · intro j hj
        simp [E]
    rw [← hsplit, hT0, zero_add, hTc]
  have hE_col : ∀ j' : Fin (n - S.card), matColSum E j' = matColSum D.1 (eT j').1 := fun j' ↦ by
    have hj : (eT j').1 ∉ T := (eT j').2
    have hsplit : ∑ i ∈ S, D.1 i (eT j').1 + ∑ i ∈ Sᶜ, D.1 i (eT j').1 =
        matColSum D.1 (eT j').1 :=
      Finset.sum_add_sum_compl S (fun i ↦ D.1 i (eT j').1)
    have hS0 : ∑ i ∈ S, D.1 i (eT j').1 = 0 := Finset.sum_eq_zero fun i hi ↦ by
      have hspec := isoEquiv_spec D.1 ⟨i, hi⟩
      exact hspec.eq_zero_of_ne_col fun heq ↦ hj (heq ▸ (isoEquiv D.1 ⟨i, hi⟩).2)
    have hSc : ∑ i ∈ Sᶜ, D.1 i (eT j').1 = matColSum E j' := by
      rw [matColSum_eq]
      refine Finset.sum_bij (fun i hi ↦ eS.symm ⟨i, Finset.mem_compl.mp hi⟩)
        (fun _ _ ↦ Finset.mem_univ _) ?_ ?_ ?_
      · intro i₁ hi₁ i₂ hi₂ h
        have := congrArg (fun x ↦ (eS x).1) h
        simpa using this
      · intro i' _
        exact ⟨(eS i').1, Finset.mem_compl.mpr (eS i').2, by simp⟩
      · intro i hi
        simp [E]
    rw [← hsplit, hS0, zero_add, hSc]
  have hE_prop : IsDefectDerangMatrix (n - S.card) r E := by
    rw [isDefectDerangMatrix_iff]
    refine ⟨⟨fun i' j' ↦ D.entry_ne_one _ _, fun i' ↦ ?_, fun j' ↦ ?_⟩, fun i' j' h ↦ ?_⟩
    · rw [hE_row i']; exact D.rowSum_le _
    · rw [hE_col j']; exact D.colSum_le _
    · have hiso : IsIsolatedTwo D.1 (eS i').1 (eT j').1 :=
        ⟨h.1, (hE_row i').symm.trans h.2.1, (hE_col j').symm.trans h.2.2⟩
      exact (eS i').2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨(eT j').1, hiso⟩⟩)
  exact ⟨S, ⟨T, hT⟩, isoEquiv D.1, ⟨E, hE_prop⟩⟩

private noncomputable def ofIsoCore {n r : ℕ} (hr : 2 ≤ r) (x : IsoCore n r) :
    DerangMatrix n r := by
  classical
  rcases x with ⟨S, T_pair, p⟩
  obtain ⟨T, hT⟩ := T_pair
  obtain ⟨psi, E⟩ := p
  let eS := complEquiv S rfl
  let eT := complEquiv T hT
  let D : Matrix (Fin n) (Fin n) ℕ := Matrix.of fun i j ↦
    if hi : i ∈ S then if (psi ⟨i, hi⟩).1 = j then 2 else 0
    else if hj : j ∉ T then E.toMatrix (eS.symm ⟨i, hi⟩) (eT.symm ⟨j, hj⟩) else 0
  have hD_row : ∀ i : Fin n, matRowSum D i =
      if hi : i ∈ S then 2 else matRowSum E.toMatrix (eS.symm ⟨i, hi⟩) := fun i ↦ by
    rw [matRowSum_eq]
    by_cases hi : i ∈ S
    · rw [dite_eq_left hi]
      have hsub : ∀ j : Fin n, D i j = if j = (psi ⟨i, hi⟩).1 then 2 else 0 := fun j ↦ by
        simp only [D, Matrix.of_apply, dite_eq_left hi]
        split_ifs with h1 h2 <;> simp_all [eq_comm]
      simp only [hsub, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    · rw [dite_eq_right hi, ← Finset.sum_add_sum_compl T (fun j ↦ D i j)]
      have hT0 : ∑ j ∈ T, D i j = 0 := Finset.sum_eq_zero fun j hj ↦ by
        simp [D, hi, hj]
      rw [hT0, zero_add, matRowSum_eq]
      refine Finset.sum_bij (fun j hj ↦ eT.symm ⟨j, Finset.mem_compl.mp hj⟩)
        (fun _ _ ↦ Finset.mem_univ _) ?_ ?_ ?_
      · intro j₁ hj₁ j₂ hj₂ h
        have := congrArg (fun u ↦ (eT u).1) h
        simpa using this
      · intro j' _
        exact ⟨(eT j').1, Finset.mem_compl.mpr (eT j').2, by simp⟩
      · intro j hj
        simp [D, hi, Finset.mem_compl.mp hj]
  have hD_col : ∀ j : Fin n, matColSum D j =
      if hj : j ∈ T then 2 else matColSum E.toMatrix (eT.symm ⟨j, hj⟩) := fun j ↦ by
    rw [matColSum_eq]
    by_cases hj : j ∈ T
    · rw [dite_eq_left hj]
      have hsub : ∀ i : Fin n, D i j = if i = (psi.symm ⟨j, hj⟩).1 then 2 else 0 := fun i ↦ by
        simp only [D, Matrix.of_apply]
        by_cases hi : i ∈ S
        · rw [dite_eq_left hi]
          have heq : (psi ⟨i, hi⟩).1 = j ↔ i = (psi.symm ⟨j, hj⟩).1 := by
            constructor
            · intro h
              have hsub' : (⟨j, hj⟩ : T) = psi ⟨i, hi⟩ := Subtype.ext h.symm
              exact congrArg Subtype.val (psi.symm_apply_eq.mpr hsub').symm
            · intro h
              have hsub' : (⟨i, hi⟩ : S) = psi.symm ⟨j, hj⟩ := Subtype.ext h
              exact congrArg Subtype.val ((Equiv.eq_symm_apply psi).mp hsub')
          split_ifs with h1 h2 <;> simp_all
        · rw [dite_eq_right hi, dite_eq_right (not_not.mpr hj)]
          exact (ite_eq_right_iff.mpr fun h ↦ absurd (h ▸ (psi.symm ⟨j, hj⟩).2) hi).symm
      simp only [hsub, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    · rw [dite_eq_right hj, ← Finset.sum_add_sum_compl S (fun i ↦ D i j)]
      have hS0 : ∑ i ∈ S, D i j = 0 := Finset.sum_eq_zero fun i hi ↦ by
        simp only [D, Matrix.of_apply, dite_eq_left hi, ite_eq_right_iff]
        intro h; exact absurd (h ▸ (psi ⟨i, hi⟩).2) hj
      rw [hS0, zero_add, matColSum_eq]
      refine Finset.sum_bij (fun i hi ↦ eS.symm ⟨i, Finset.mem_compl.mp hi⟩)
        (fun _ _ ↦ Finset.mem_univ _) ?_ ?_ ?_
      · intro i₁ hi₁ i₂ hi₂ h
        have := congrArg (fun u ↦ (eS u).1) h
        simpa using this
      · intro i' _
        exact ⟨(eS i').1, Finset.mem_compl.mpr (eS i').2, by simp⟩
      · intro i hi
        simp [D, Finset.mem_compl.mp hi, hj]
  refine ⟨D, ⟨fun i j ↦ ?_, fun i ↦ ?_, fun j ↦ ?_⟩⟩
  · simp only [D, Matrix.of_apply]
    by_cases hi : i ∈ S
    · rw [dite_eq_left hi]
      split_ifs <;> decide
    · rw [dite_eq_right hi]
      by_cases hj : j ∉ T
      · rw [dite_eq_left hj]; exact E.entry_ne_one _ _
      · rw [dite_eq_right hj]; decide
  · rw [hD_row i]; split_ifs with hi
    · exact hr
    · exact E.rowSum_le _
  · rw [hD_col j]; split_ifs with hj
    · exact hr
    · exact E.colSum_le _

private lemma ofIsoCore_entry_mem {n r : ℕ} (hr : 2 ≤ r) (x : IsoCore n r)
    {i j : Fin n} (hi : i ∈ x.1) :
    (ofIsoCore hr x).1 i j = if (x.2.2.1 ⟨i, hi⟩).1 = j then 2 else 0 := by
  classical
  rcases x with ⟨S, T_pair, p⟩
  obtain ⟨T, hT⟩ := T_pair
  obtain ⟨psi, E⟩ := p
  change (if hi' : i ∈ S then if (psi ⟨i, hi'⟩).1 = j then 2 else 0 else _) = _
  rw [dite_eq_left hi]

private lemma ofIsoCore_entry_notMem {n r : ℕ} (hr : 2 ≤ r) (x : IsoCore n r)
    {i j : Fin n} (hi : i ∉ x.1) :
    (ofIsoCore hr x).1 i j =
      if hj : j ∉ x.2.1.1 then
        x.2.2.2.toMatrix ((complEquiv x.1 rfl).symm ⟨i, hi⟩)
          ((complEquiv x.2.1.1 x.2.1.2).symm ⟨j, hj⟩)
      else 0 := by
  classical
  rcases x with ⟨S, T_pair, p⟩
  obtain ⟨T, hT⟩ := T_pair
  obtain ⟨psi, E⟩ := p
  change (if hi' : i ∈ S then _ else _) = _
  rw [dite_eq_right hi]

private lemma ofIsoCore_rowSum {n r : ℕ} (hr : 2 ≤ r) (x : IsoCore n r) (i : Fin n) :
    matRowSum (ofIsoCore hr x).1 i =
      if hi : i ∈ x.1 then 2
      else matRowSum x.2.2.2.toMatrix ((complEquiv x.1 rfl).symm ⟨i, hi⟩) := by
  classical
  rw [matRowSum_eq]
  by_cases hi : i ∈ x.1
  · rw [dite_eq_left hi]
    have hsub : ∀ j : Fin n, (ofIsoCore hr x).1 i j =
        if j = (x.2.2.1 ⟨i, hi⟩).1 then 2 else 0 := fun j ↦ by
      rw [ofIsoCore_entry_mem hr x hi]; split_ifs with h1 h2 <;> simp_all [eq_comm]
    simp only [hsub, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  · rw [dite_eq_right hi, ← Finset.sum_add_sum_compl x.2.1.1 (fun j ↦ (ofIsoCore hr x).1 i j)]
    have hT0 : ∑ j ∈ x.2.1.1, (ofIsoCore hr x).1 i j = 0 := Finset.sum_eq_zero fun j hj ↦ by
      rw [ofIsoCore_entry_notMem hr x hi, dite_eq_right (not_not.mpr hj)]
    rw [hT0, zero_add, matRowSum_eq]
    let eT := complEquiv x.2.1.1 x.2.1.2
    refine Finset.sum_bij (fun j hj ↦ eT.symm ⟨j, Finset.mem_compl.mp hj⟩)
      (fun _ _ ↦ Finset.mem_univ _) ?_ ?_ ?_
    · intro j₁ hj₁ j₂ hj₂ h
      have := congrArg (fun u ↦ (eT u).1) h
      simpa using this
    · intro j' _
      exact ⟨(eT j').1, Finset.mem_compl.mpr (eT j').2, by simp⟩
    · intro j hj
      rw [ofIsoCore_entry_notMem hr x hi, dite_eq_left (Finset.mem_compl.mp hj)]

private lemma ofIsoCore_colSum {n r : ℕ} (hr : 2 ≤ r) (x : IsoCore n r) (j : Fin n) :
    matColSum (ofIsoCore hr x).1 j =
      if hj : j ∈ x.2.1.1 then 2
      else matColSum x.2.2.2.toMatrix ((complEquiv x.2.1.1 x.2.1.2).symm ⟨j, hj⟩) := by
  classical
  rw [matColSum_eq]
  by_cases hj : j ∈ x.2.1.1
  · rw [dite_eq_left hj]
    have hsub : ∀ i : Fin n, (ofIsoCore hr x).1 i j =
        if i = (x.2.2.1.symm ⟨j, hj⟩).1 then 2 else 0 := fun i ↦ by
      by_cases hi : i ∈ x.1
      · rw [ofIsoCore_entry_mem hr x hi]
        have heq : (x.2.2.1 ⟨i, hi⟩).1 = j ↔ i = (x.2.2.1.symm ⟨j, hj⟩).1 := by
          constructor
          · intro h
            have hsub' : (⟨j, hj⟩ : x.2.1.1) = x.2.2.1 ⟨i, hi⟩ := Subtype.ext h.symm
            exact congrArg Subtype.val (x.2.2.1.symm_apply_eq.mpr hsub').symm
          · intro h
            have hsub' : (⟨i, hi⟩ : x.1) = x.2.2.1.symm ⟨j, hj⟩ := Subtype.ext h
            exact congrArg Subtype.val ((Equiv.eq_symm_apply x.2.2.1).mp hsub')
        split_ifs with h1 h2 <;> simp_all
      · rw [ofIsoCore_entry_notMem hr x hi, dite_eq_right (not_not.mpr hj)]
        exact (ite_eq_right_iff.mpr fun h ↦ absurd (h ▸ (x.2.2.1.symm ⟨j, hj⟩).2) hi).symm
    simp only [hsub, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  · rw [dite_eq_right hj, ← Finset.sum_add_sum_compl x.1 (fun i ↦ (ofIsoCore hr x).1 i j)]
    have hS0 : ∑ i ∈ x.1, (ofIsoCore hr x).1 i j = 0 := Finset.sum_eq_zero fun i hi ↦ by
      rw [ofIsoCore_entry_mem hr x hi, ite_eq_right_iff]
      intro h; exact absurd (h ▸ (x.2.2.1 ⟨i, hi⟩).2) hj
    rw [hS0, zero_add, matColSum_eq]
    let eS := complEquiv x.1 rfl
    refine Finset.sum_bij (fun i hi ↦ eS.symm ⟨i, Finset.mem_compl.mp hi⟩)
      (fun _ _ ↦ Finset.mem_univ _) ?_ ?_ ?_
    · intro i₁ hi₁ i₂ hi₂ h
      have := congrArg (fun u ↦ (eS u).1) h
      simpa using this
    · intro i' _
      exact ⟨(eS i').1, Finset.mem_compl.mpr (eS i').2, by simp⟩
    · intro i hi
      rw [ofIsoCore_entry_notMem hr x (Finset.mem_compl.mp hi), dite_eq_left hj]

private lemma isoRows_ofIsoCore {n r : ℕ} (hr : 2 ≤ r) (x : IsoCore n r) :
    isoRows (ofIsoCore hr x).1 = x.1 := by
  ext i
  simp only [isoRows, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨j, hj⟩
    by_contra hi
    have h2 : (ofIsoCore hr x).1 i j = 2 := hj.1
    have hjT : j ∉ x.2.1.1 := fun hjT ↦ by
      rw [ofIsoCore_entry_notMem hr x hi, dite_eq_right (not_not.mpr hjT)] at h2
      omega
    have hE2 : x.2.2.2.toMatrix ((complEquiv x.1 rfl).symm ⟨i, hi⟩)
        ((complEquiv x.2.1.1 x.2.1.2).symm ⟨j, hjT⟩) = 2 := by
      rw [ofIsoCore_entry_notMem hr x hi, dite_eq_left hjT] at h2
      exact h2
    have hrE := (ofIsoCore_rowSum hr x i).symm.trans hj.2.1
    rw [dite_eq_right hi] at hrE
    have hcE := (ofIsoCore_colSum hr x j).symm.trans hj.2.2
    rw [dite_eq_right hjT] at hcE
    exact x.2.2.2.not_isIsolatedTwo _ _ ⟨hE2, hrE, hcE⟩
  · intro hi
    refine ⟨(x.2.2.1 ⟨i, hi⟩).1, ?_⟩
    rw [isIsolatedTwo_iff, ofIsoCore_entry_mem hr x hi, ofIsoCore_rowSum hr x i,
      ofIsoCore_colSum hr x _, dite_eq_left hi, dite_eq_left (x.2.2.1 ⟨i, hi⟩).2,
      ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
    exact ⟨rfl, rfl, rfl⟩

private lemma isoCols_ofIsoCore {n r : ℕ} (hr : 2 ≤ r) (x : IsoCore n r) :
    isoCols (ofIsoCore hr x).1 = x.2.1.1 := by
  ext j
  simp only [isoCols, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨i, hi⟩
    by_contra hj
    have h2 : (ofIsoCore hr x).1 i j = 2 := hi.1
    have hiS : i ∉ x.1 := fun hiS ↦ by
      rw [ofIsoCore_entry_mem hr x hiS] at h2
      split_ifs at h2 with hpsi
      exact hj (hpsi ▸ (x.2.2.1 ⟨i, hiS⟩).2)
    have hE2 : x.2.2.2.toMatrix ((complEquiv x.1 rfl).symm ⟨i, hiS⟩)
        ((complEquiv x.2.1.1 x.2.1.2).symm ⟨j, hj⟩) = 2 := by
      rw [ofIsoCore_entry_notMem hr x hiS, dite_eq_left hj] at h2
      exact h2
    have hrE := (ofIsoCore_rowSum hr x i).symm.trans hi.2.1
    rw [dite_eq_right hiS] at hrE
    have hcE := (ofIsoCore_colSum hr x j).symm.trans hi.2.2
    rw [dite_eq_right hj] at hcE
    exact x.2.2.2.not_isIsolatedTwo _ _ ⟨hE2, hrE, hcE⟩
  · intro hj
    refine ⟨(x.2.2.1.symm ⟨j, hj⟩).1, ?_⟩
    have hi := (x.2.2.1.symm ⟨j, hj⟩).2
    rw [isIsolatedTwo_iff, ofIsoCore_entry_mem hr x hi, ofIsoCore_rowSum hr x _,
      ofIsoCore_colSum hr x j, dite_eq_left hi, dite_eq_left hj]
    have heq : (x.2.2.1 ⟨(x.2.2.1.symm ⟨j, hj⟩).1, hi⟩).1 = j :=
      congrArg Subtype.val (x.2.2.1.apply_symm_apply ⟨j, hj⟩)
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd heq h)]
    exact ⟨rfl, rfl, rfl⟩

private lemma toIsoCore_ofIsoCore {n r : ℕ} (hr : 2 ≤ r) (x : IsoCore n r) :
    toIsoCore (ofIsoCore hr x) = x := by
  have hS : (toIsoCore (ofIsoCore hr x)).1 = x.1 := isoRows_ofIsoCore hr x
  have hT : (toIsoCore (ofIsoCore hr x)).2.1.1 = x.2.1.1 := isoCols_ofIsoCore hr x
  refine isoCore_ext hS hT ?_ ?_
  · intro i hx hy
    have hspec := isoEquiv_spec (ofIsoCore hr x).1 ⟨i, hx⟩
    have hiso : IsIsolatedTwo (ofIsoCore hr x).1 i (x.2.2.1 ⟨i, hy⟩).1 := by
      rw [isIsolatedTwo_iff, ofIsoCore_entry_mem hr x hy, ofIsoCore_rowSum hr x i,
        ofIsoCore_colSum hr x _, dite_eq_left hy, dite_eq_left (x.2.2.1 ⟨i, hy⟩).2,
        ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
      exact ⟨rfl, rfl, rfl⟩
    exact (isoPair_unique hspec hiso).mp rfl
  · intro i j hix hiy hjx hjy
    change (ofIsoCore hr x).1 ((complEquiv (toIsoCore (ofIsoCore hr x)).1 rfl)
        ((complEquiv (toIsoCore (ofIsoCore hr x)).1 rfl).symm ⟨i, hix⟩)).1
      ((complEquiv (toIsoCore (ofIsoCore hr x)).2.1.1 (toIsoCore (ofIsoCore hr x)).2.1.2)
        ((complEquiv (toIsoCore (ofIsoCore hr x)).2.1.1
          (toIsoCore (ofIsoCore hr x)).2.1.2).symm ⟨j, hjx⟩)).1 = _
    simp only [Equiv.apply_symm_apply]
    rw [ofIsoCore_entry_notMem hr x hiy, dite_eq_left hjy]

private lemma ofIsoCore_toIsoCore {n r : ℕ} (hr : 2 ≤ r) (D : DerangMatrix n r) :
    ofIsoCore hr (toIsoCore D) = D := by
  ext i j
  have hS : (toIsoCore D).1 = isoRows D.1 := rfl
  have hT : (toIsoCore D).2.1.1 = isoCols D.1 := rfl
  by_cases hi : i ∈ isoRows D.1
  · rw [ofIsoCore_entry_mem hr (toIsoCore D) (hS ▸ hi)]
    have hspec := isoEquiv_spec D.1 ⟨i, hi⟩
    change (if (isoEquiv D.1 ⟨i, hi⟩).1 = j then 2 else 0) = D.1 i j
    split_ifs with h
    · rw [← h, hspec.1]
    · exact (hspec.eq_zero_of_ne_col (Ne.symm h)).symm
  · have hi' : i ∉ (toIsoCore D).1 := hS ▸ hi
    rw [ofIsoCore_entry_notMem hr (toIsoCore D) hi']
    by_cases hj : j ∈ isoCols D.1
    · have hj' : ¬ j ∉ (toIsoCore D).2.1.1 := not_not.mpr (hT ▸ hj)
      rw [dite_eq_right hj']
      have hspec := isoEquiv_spec D.1 ((isoEquiv D.1).symm ⟨j, hj⟩)
      have hj_eq : (isoEquiv D.1 ((isoEquiv D.1).symm ⟨j, hj⟩)).1 = j :=
        congrArg Subtype.val (Equiv.apply_symm_apply (isoEquiv D.1) ⟨j, hj⟩)
      rw [hj_eq] at hspec
      have hmem : ((isoEquiv D.1).symm ⟨j, hj⟩).1 ∈ isoRows D.1 :=
        ((isoEquiv D.1).symm ⟨j, hj⟩).2
      exact (hspec.eq_zero_of_ne_row (i' := i) fun h ↦ by rw [← h] at hmem; exact hi hmem).symm
    · have hj' : j ∉ (toIsoCore D).2.1.1 := hT ▸ hj
      rw [dite_eq_left hj']
      change D.1 ((complEquiv (isoRows D.1) rfl)
          ((complEquiv (isoRows D.1) rfl).symm ⟨i, hi⟩)).1
        ((complEquiv (isoCols D.1) (isIsolatedTwo_row_col_card D.1).symm)
          ((complEquiv (isoCols D.1) (isIsolatedTwo_row_col_card D.1).symm).symm ⟨j, hj⟩)).1 =
        D.1 i j
      simp only [Equiv.apply_symm_apply]

private noncomputable def derangMatrixEquivIsoCore {n r : ℕ} (hr : 2 ≤ r) :
    DerangMatrix n r ≃ IsoCore n r where
  toFun := toIsoCore
  invFun := ofIsoCore hr
  left_inv := ofIsoCore_toIsoCore hr
  right_inv := toIsoCore_ofIsoCore hr

private lemma derangWeight_ofIsoCore {n r : ℕ} (hr : 2 ≤ r) (x : IsoCore n r) :
    derangWeight n r (ofIsoCore hr x).1 =
      ((r : ℝ) ^ 2 * ((r : ℝ) - 1) ^ 2 / 2) ^ x.1.card *
        ((((n * r - 2 * x.1.card)! : ℕ) : ℝ) / (((n * r)! : ℕ) : ℝ)) *
        derangWeightRel n r x.1.card x.2.2.2 := by
  classical
  let k := x.1.card
  let S := x.1
  let T := x.2.1.1
  let hT : T.card = k := x.2.1.2
  let psi := x.2.2.1
  let E := x.2.2.2
  let eS := complEquiv S rfl
  let eT := complEquiv T hT
  have hk_le : k ≤ n := by simpa [k] using S.card_le_univ
  have h2k_le : 2 * k ≤ n * r := by
    calc 2 * k ≤ r * k := Nat.mul_le_mul_right k hr
      _ = k * r := Nat.mul_comm r k
      _ ≤ n * r := Nat.mul_le_mul_right r hk_le
  have htot : matTotalSum (ofIsoCore hr x).1 = 2 * k + matTotalSum E.toMatrix := by
    rw [matTotalSum_eq_sum_rowSum, ← Finset.sum_add_sum_compl S
      (fun i ↦ matRowSum (ofIsoCore hr x).1 i)]
    have h1 : ∑ i ∈ S, matRowSum (ofIsoCore hr x).1 i = 2 * k := by
      have hcon : ∀ i ∈ S, matRowSum (ofIsoCore hr x).1 i = 2 := fun i hi ↦ by
        rw [ofIsoCore_rowSum hr x i, dite_eq_left hi]
      rw [Finset.sum_congr rfl hcon, Finset.sum_const, smul_eq_mul, mul_comm]
    have h2 : ∑ i ∈ Sᶜ, matRowSum (ofIsoCore hr x).1 i = matTotalSum E.toMatrix := by
      rw [matTotalSum_eq_sum_rowSum]
      refine Finset.sum_bij (fun i hi ↦ eS.symm ⟨i, Finset.mem_compl.mp hi⟩)
        (fun _ _ ↦ Finset.mem_univ _) ?_ ?_ ?_
      · intro i₁ hi₁ i₂ hi₂ h
        have := congrArg (fun u ↦ (eS u).1) h
        simpa using this
      · intro i' _
        exact ⟨(eS i').1, Finset.mem_compl.mpr (eS i').2, by simp⟩
      · intro i hi
        rw [ofIsoCore_rowSum hr x i, dite_eq_right (Finset.mem_compl.mp hi)]
    rw [h1, h2]
  have hr2 : ((r ! : ℕ) : ℝ) / (((r - 2)! : ℕ) : ℝ) = (r : ℝ) * ((r : ℝ) - 1) := by
    have hfac : r ! = r * (r - 1) * (r - 2)! := by
      have h1 : r ! = r * (r - 1)! := Nat.mul_factorial_pred (by omega) |>.symm
      have h2 : (r - 1)! = (r - 1) * (r - 2)! := by
        rw [show r - 2 = (r - 1) - 1 by omega]
        exact (Nat.mul_factorial_pred (by omega)).symm
      rw [h1, h2, mul_assoc]
    have hne : (((r - 2)! : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hcast : ((r - 1 : ℕ) : ℝ) = (r : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; norm_num
    rw [hfac]; push_cast; rw [hcast]; field_simp [hne]
  have hrow_prod : (∏ i : Fin n,
      ((r ! : ℕ) : ℝ) / (((r - matRowSum (ofIsoCore hr x).1 i)! : ℕ) : ℝ)) =
      ((r : ℝ) * ((r : ℝ) - 1)) ^ k *
        ∏ i' : Fin (n - k), ((r ! : ℕ) : ℝ) / (((r - matRowSum E.toMatrix i')! : ℕ) : ℝ) := by
    rw [← Finset.prod_mul_prod_compl S (fun i ↦
      ((r ! : ℕ) : ℝ) / (((r - matRowSum (ofIsoCore hr x).1 i)! : ℕ) : ℝ))]
    congr 1
    · have hc : ∀ i ∈ S, ((r ! : ℕ) : ℝ) /
          (((r - matRowSum (ofIsoCore hr x).1 i)! : ℕ) : ℝ) = (r : ℝ) * ((r : ℝ) - 1) :=
        fun i hi ↦ by rw [ofIsoCore_rowSum hr x i, dite_eq_left hi, hr2]
      rw [Finset.prod_congr rfl hc, Finset.prod_const]
    · refine Finset.prod_bij (fun i hi ↦ eS.symm ⟨i, Finset.mem_compl.mp hi⟩)
        (fun _ _ ↦ Finset.mem_univ _) ?_ ?_ ?_
      · intro i₁ hi₁ i₂ hi₂ h
        have := congrArg (fun u ↦ (eS u).1) h
        simpa using this
      · intro i' _
        exact ⟨(eS i').1, Finset.mem_compl.mpr (eS i').2, by simp⟩
      · intro i hi
        rw [ofIsoCore_rowSum hr x i, dite_eq_right (Finset.mem_compl.mp hi)]
  have hcol_prod : (∏ j : Fin n,
      ((r ! : ℕ) : ℝ) / (((r - matColSum (ofIsoCore hr x).1 j)! : ℕ) : ℝ)) =
      ((r : ℝ) * ((r : ℝ) - 1)) ^ k *
        ∏ j' : Fin (n - k), ((r ! : ℕ) : ℝ) / (((r - matColSum E.toMatrix j')! : ℕ) : ℝ) := by
    rw [← Finset.prod_mul_prod_compl T (fun j ↦
      ((r ! : ℕ) : ℝ) / (((r - matColSum (ofIsoCore hr x).1 j)! : ℕ) : ℝ))]
    congr 1
    · have hc : ∀ j ∈ T, ((r ! : ℕ) : ℝ) /
          (((r - matColSum (ofIsoCore hr x).1 j)! : ℕ) : ℝ) = (r : ℝ) * ((r : ℝ) - 1) :=
        fun j hj ↦ by rw [ofIsoCore_colSum hr x j, dite_eq_left hj, hr2]
      rw [Finset.prod_congr rfl hc, Finset.prod_const, hT]
    · refine Finset.prod_bij (fun j hj ↦ eT.symm ⟨j, Finset.mem_compl.mp hj⟩)
        (fun _ _ ↦ Finset.mem_univ _) ?_ ?_ ?_
      · intro j₁ hj₁ j₂ hj₂ h
        have := congrArg (fun u ↦ (eT u).1) h
        simpa using this
      · intro j' _
        exact ⟨(eT j').1, Finset.mem_compl.mpr (eT j').2, by simp⟩
      · intro j hj
        rw [ofIsoCore_colSum hr x j, dite_eq_right (Finset.mem_compl.mp hj)]
  have hcell_prod : (∏ i : Fin n, ∏ j : Fin n,
      ((numDerangements ((ofIsoCore hr x).1 i j) : ℕ) : ℝ) /
        ((((ofIsoCore hr x).1 i j)! : ℕ) : ℝ)) =
      (1 / 2 : ℝ) ^ k * ∏ i' : Fin (n - k), ∏ j' : Fin (n - k),
        ((numDerangements (E.toMatrix i' j') : ℕ) : ℝ) / (((E.toMatrix i' j')! : ℕ) : ℝ) := by
    rw [← Finset.prod_mul_prod_compl S (fun i ↦ ∏ j : Fin n,
      ((numDerangements ((ofIsoCore hr x).1 i j) : ℕ) : ℝ) /
        ((((ofIsoCore hr x).1 i j)! : ℕ) : ℝ))]
    congr 1
    · have hi_prod : ∀ i ∈ S, (∏ j : Fin n,
          ((numDerangements ((ofIsoCore hr x).1 i j) : ℕ) : ℝ) /
            ((((ofIsoCore hr x).1 i j)! : ℕ) : ℝ)) = (1 / 2 : ℝ) := fun i hi ↦ by
        rw [Finset.prod_eq_single (psi ⟨i, hi⟩).1]
        · rw [ofIsoCore_entry_mem hr x hi, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h),
            numDerangements_add_two 0, numDerangements_zero, numDerangements_one]
          norm_num
        · intro j _ hj_ne
          rw [ofIsoCore_entry_mem hr x hi, ite_eq_right_iff.mpr (fun h ↦ absurd h hj_ne.symm)]
          simp
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [Finset.prod_congr rfl hi_prod, Finset.prod_const]
    · refine Finset.prod_bij (fun i hi ↦ eS.symm ⟨i, Finset.mem_compl.mp hi⟩)
        (fun _ _ ↦ Finset.mem_univ _) ?_ ?_ ?_
      · intro i₁ hi₁ i₂ hi₂ h
        have := congrArg (fun u ↦ (eS u).1) h
        simpa using this
      · intro i' _
        exact ⟨(eS i').1, Finset.mem_compl.mpr (eS i').2, by simp⟩
      · intro i hi
        rw [← Finset.prod_mul_prod_compl T (fun j ↦
          ((numDerangements ((ofIsoCore hr x).1 i j) : ℕ) : ℝ) /
            ((((ofIsoCore hr x).1 i j)! : ℕ) : ℝ))]
        have hT1 : (∏ j ∈ T,
            ((numDerangements ((ofIsoCore hr x).1 i j) : ℕ) : ℝ) /
              ((((ofIsoCore hr x).1 i j)! : ℕ) : ℝ)) = 1 :=
          Finset.prod_eq_one fun j hj ↦ by
            rw [ofIsoCore_entry_notMem hr x (Finset.mem_compl.mp hi),
              dite_eq_right (not_not.mpr hj)]
            simp
        rw [hT1, one_mul]
        refine Finset.prod_bij (fun j hj ↦ eT.symm ⟨j, Finset.mem_compl.mp hj⟩)
          (fun _ _ ↦ Finset.mem_univ _) ?_ ?_ ?_
        · intro j₁ hj₁ j₂ hj₂ h
          have := congrArg (fun u ↦ (eT u).1) h
          simpa using this
        · intro j' _
          exact ⟨(eT j').1, Finset.mem_compl.mpr (eT j').2, by simp⟩
        · intro j hj
          rw [ofIsoCore_entry_notMem hr x (Finset.mem_compl.mp hi),
            dite_eq_left (Finset.mem_compl.mp hj)]
  have hfac_ne : (((n * r - 2 * k)! : ℕ) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hnr_ne : (((n * r)! : ℕ) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  rw [derangWeight_def, derangWeightRel_def, htot, Nat.sub_add_eq, hrow_prod, hcol_prod,
    hcell_prod]
  let P1 : ℝ := ∏ i' : Fin (n - k), ((r ! : ℕ) : ℝ) / (((r - matRowSum E.toMatrix i')! : ℕ) : ℝ)
  let P2 : ℝ := ∏ j' : Fin (n - k), ((r ! : ℕ) : ℝ) / (((r - matColSum E.toMatrix j')! : ℕ) : ℝ)
  let P3 : ℝ := ∏ i' : Fin (n - k), ∏ j' : Fin (n - k),
    ((numDerangements (E.toMatrix i' j') : ℕ) : ℝ) / (((E.toMatrix i' j')! : ℕ) : ℝ)
  change ((((n * r - 2 * k - matTotalSum E.toMatrix)! : ℕ) : ℝ) / (((n * r)! : ℕ) : ℝ)) *
      (((r : ℝ) * ((r : ℝ) - 1)) ^ k * P1) * (((r : ℝ) * ((r : ℝ) - 1)) ^ k * P2) *
      ((1 / 2 : ℝ) ^ k * P3) =
    ((r : ℝ) ^ 2 * ((r : ℝ) - 1) ^ 2 / 2) ^ k *
      ((((n * r - 2 * k)! : ℕ) : ℝ) / (((n * r)! : ℕ) : ℝ)) *
      (((((n * r - 2 * k - matTotalSum E.toMatrix)! : ℕ) : ℝ) /
        (((n * r - 2 * k)! : ℕ) : ℝ)) * P1 * P2 * P3)
  have hpow : ((r : ℝ) * ((r : ℝ) - 1)) ^ k * ((r : ℝ) * ((r : ℝ) - 1)) ^ k * (1 / 2 : ℝ) ^ k =
      ((r : ℝ) ^ 2 * ((r : ℝ) - 1) ^ 2 / 2) ^ k := by
    rw [← mul_pow, ← mul_pow]
    congr 1; ring
  calc ((((n * r - 2 * k - matTotalSum E.toMatrix)! : ℕ) : ℝ) / (((n * r)! : ℕ) : ℝ)) *
        (((r : ℝ) * ((r : ℝ) - 1)) ^ k * P1) * (((r : ℝ) * ((r : ℝ) - 1)) ^ k * P2) *
        ((1 / 2 : ℝ) ^ k * P3)
    _ = (((r : ℝ) * ((r : ℝ) - 1)) ^ k * ((r : ℝ) * ((r : ℝ) - 1)) ^ k * (1 / 2 : ℝ) ^ k) *
          ((((n * r - 2 * k)! : ℕ) : ℝ) / (((n * r)! : ℕ) : ℝ)) *
          (((((n * r - 2 * k - matTotalSum E.toMatrix)! : ℕ) : ℝ) /
            (((n * r - 2 * k)! : ℕ) : ℝ)) * P1 * P2 * P3) := by
        field_simp [hfac_ne, hnr_ne]
    _ = _ := by rw [hpow]

/-- Exact isolated-`2` matching vs. defect-core decomposition of the derangement-weight sum
(`2 ≤ r`). -/
theorem sum_derangWeight_eq_sum_defect (n : ℕ) {r : ℕ} (hr : 2 ≤ r) :
    ∑ D : DerangMatrix n r, derangWeight n r D.1 =
      ∑ k ∈ Finset.range (n + 1),
        (((n.descFactorial k : ℝ) ^ 2 / (k ! : ℝ)) *
          ((r : ℝ) ^ 2 * ((r : ℝ) - 1) ^ 2 / 2) ^ k *
          ((((n * r - 2 * k)! : ℕ) : ℝ) / (((n * r)! : ℕ) : ℝ))) *
          ∑ E : DefectDerangMatrix (n - k) r, derangWeightRel n r k E := by
  classical
  rw [Fintype.sum_equiv (derangMatrixEquivIsoCore hr) _
    (fun x ↦ ((r : ℝ) ^ 2 * ((r : ℝ) - 1) ^ 2 / 2) ^ x.1.card *
      ((((n * r - 2 * x.1.card)! : ℕ) : ℝ) / (((n * r)! : ℕ) : ℝ)) *
      derangWeightRel n r x.1.card x.2.2.2)
    (fun D ↦ by
      have := derangWeight_ofIsoCore hr (derangMatrixEquivIsoCore hr D)
      rwa [show (ofIsoCore hr (derangMatrixEquivIsoCore hr D)) = D from
        ofIsoCore_toIsoCore hr D] at this)]
  rw [Fintype.sum_sigma]
  rw [← Finset.sum_fiberwise_of_maps_to (s := (Finset.univ : Finset (Finset (Fin n))))
    (t := Finset.range (n + 1)) (g := Finset.card)
    (fun S _ ↦ Finset.mem_range_succ_iff.mpr (by simpa using S.card_le_univ))]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk_le : k ≤ n := Finset.mem_range_succ_iff.mp hk
  have hS_congr : ∀ S ∈ Finset.univ.filter (fun S : Finset (Fin n) ↦ S.card = k),
      (∑ x : Σ (T : {T : Finset (Fin n) // T.card = S.card}),
          (S ≃ T.1) × DefectDerangMatrix (n - S.card) r,
        ((r : ℝ) ^ 2 * ((r : ℝ) - 1) ^ 2 / 2) ^ S.card *
          ((((n * r - 2 * S.card)! : ℕ) : ℝ) / (((n * r)! : ℕ) : ℝ)) *
          derangWeightRel n r S.card x.2.2) =
      (n.choose k : ℝ) * (k ! : ℝ) *
        ((r : ℝ) ^ 2 * ((r : ℝ) - 1) ^ 2 / 2) ^ k *
        ((((n * r - 2 * k)! : ℕ) : ℝ) / (((n * r)! : ℕ) : ℝ)) *
        ∑ E : DefectDerangMatrix (n - k) r, derangWeightRel n r k E := by
    intro S hS
    have hSk : S.card = k := (Finset.mem_filter.mp hS).2
    subst hSk
    rw [Fintype.sum_sigma]
    have hT_inner : ∀ T : {T : Finset (Fin n) // T.card = S.card},
        (∑ p : (S ≃ T.1) × DefectDerangMatrix (n - S.card) r,
          ((r : ℝ) ^ 2 * ((r : ℝ) - 1) ^ 2 / 2) ^ S.card *
            ((((n * r - 2 * S.card)! : ℕ) : ℝ) / (((n * r)! : ℕ) : ℝ)) *
            derangWeightRel n r S.card p.2) =
        ((S.card ! : ℕ) : ℝ) * ((r : ℝ) ^ 2 * ((r : ℝ) - 1) ^ 2 / 2) ^ S.card *
          ((((n * r - 2 * S.card)! : ℕ) : ℝ) / (((n * r)! : ℕ) : ℝ)) *
          ∑ E : DefectDerangMatrix (n - S.card) r, derangWeightRel n r S.card E := by
      intro T
      rw [Fintype.sum_prod_type]
      dsimp only
      have hcardS' : Fintype.card (S : Type) = S.card := by convert Fintype.card_coe S
      have hcardT' : Fintype.card (T.1 : Type) = T.1.card := by convert Fintype.card_coe T.1
      have he : (S : Type) ≃ (T.1 : Type) :=
        Fintype.equivOfCardEq (by rw [hcardS', hcardT', T.2])
      have hcard_eq : Fintype.card ((S : Type) ≃ (T.1 : Type)) = S.card ! := by
        rw [Fintype.card_congr (Equiv.equivCongr (Equiv.refl (S : Type)) he.symm),
          Fintype.card_perm, hcardS']
      rw [Finset.sum_const, Finset.card_univ, hcard_eq, nsmul_eq_mul, ← Finset.mul_sum]
      ring
    simp_rw [hT_inner]
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hcardT : Fintype.card {T : Finset (Fin n) // T.card = S.card} = n.choose S.card := by
      rw [Fintype.card_subtype, show (Finset.univ.filter fun T : Finset (Fin n) ↦
        T.card = S.card) = Finset.powersetCard S.card Finset.univ by
          ext T; simp [Finset.mem_powersetCard], Finset.card_powersetCard, Finset.card_univ,
        Fintype.card_fin]
    rw [hcardT]; ring
  rw [Finset.sum_congr rfl hS_congr, Finset.sum_const, nsmul_eq_mul]
  have hcardS : (Finset.univ.filter fun S : Finset (Fin n) ↦ S.card = k).card = n.choose k := by
    rw [show (Finset.univ.filter fun S : Finset (Fin n) ↦ S.card = k) =
      Finset.powersetCard k Finset.univ by ext S; simp [Finset.mem_powersetCard],
      Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  have hdesc : (n.choose k : ℝ) * (k ! : ℝ) = (n.descFactorial k : ℝ) := by
    exact_mod_cast (mul_comm (n.choose k) (k !)).trans
      (Nat.descFactorial_eq_factorial_mul_choose n k).symm
  have hkne : (k ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  let W : ℝ := ∑ E : DefectDerangMatrix (n - k) r, derangWeightRel n r k E
  change (Finset.univ.filter fun S : Finset (Fin n) ↦ S.card = k).card *
      ((n.choose k : ℝ) * (k ! : ℝ) * ((r : ℝ) ^ 2 * ((r : ℝ) - 1) ^ 2 / 2) ^ k *
        ((((n * r - 2 * k)! : ℕ) : ℝ) / (((n * r)! : ℕ) : ℝ)) * W) =
    (((n.descFactorial k : ℝ) ^ 2 / (k ! : ℝ)) * ((r : ℝ) ^ 2 * ((r : ℝ) - 1) ^ 2 / 2) ^ k *
      ((((n * r - 2 * k)! : ℕ) : ℝ) / (((n * r)! : ℕ) : ℝ))) * W
  rw [hcardS]
  calc (n.choose k : ℝ) * ((n.choose k : ℝ) * (k ! : ℝ) *
        ((r : ℝ) ^ 2 * ((r : ℝ) - 1) ^ 2 / 2) ^ k *
        ((((n * r - 2 * k)! : ℕ) : ℝ) / (((n * r)! : ℕ) : ℝ)) * W)
    _ = ((n.choose k : ℝ) * (k ! : ℝ)) ^ 2 / (k ! : ℝ) *
          ((r : ℝ) ^ 2 * ((r : ℝ) - 1) ^ 2 / 2) ^ k *
          ((((n * r - 2 * k)! : ℕ) : ℝ) / (((n * r)! : ℕ) : ℝ)) * W := by
        field_simp [hkne]
    _ = _ := by rw [hdesc]

/-- Pure isolated-`2` matching sum corresponding to `E = 0`. -/
noncomputable def matchingSum (n r : ℕ) : ℝ :=
  ∑ k ∈ Finset.range (n + 1),
    (((r : ℝ) - 1) ^ 2 / 2) ^ k / (k ! : ℝ) *
      (((n.descFactorial k : ℝ) ^ 2 * (r : ℝ) ^ (2 * k)) /
        (((n * r).descFactorial (2 * k) : ℝ)))

/-- Definitional unfolding of `matchingSum`. -/
theorem matchingSum_def (n r : ℕ) :
    matchingSum n r =
      ∑ k ∈ Finset.range (n + 1),
        (((r : ℝ) - 1) ^ 2 / 2) ^ k / (k ! : ℝ) *
          (((n.descFactorial k : ℝ) ^ 2 * (r : ℝ) ^ (2 * k)) /
            (((n * r).descFactorial (2 * k) : ℝ))) := by
  rfl

/-- Defect-core remainder sum over nonzero `DefectDerangMatrix (n - k) r`. -/
noncomputable def defectWeightSum (n r : ℕ) : ℝ :=
  ∑ k ∈ Finset.range (n + 1),
    (((r : ℝ) - 1) ^ 2 / 2) ^ k / (k ! : ℝ) *
      (((n.descFactorial k : ℝ) ^ 2 * (r : ℝ) ^ (2 * k)) /
        (((n * r).descFactorial (2 * k) : ℝ))) *
      ∑ E ∈ Finset.univ.filter (fun E : DefectDerangMatrix (n - k) r ↦ E ≠ 0),
        derangWeightRel n r k E

/-- Definitional unfolding of `defectWeightSum`. -/
theorem defectWeightSum_def (n r : ℕ) :
    defectWeightSum n r =
      ∑ k ∈ Finset.range (n + 1),
        (((r : ℝ) - 1) ^ 2 / 2) ^ k / (k ! : ℝ) *
          (((n.descFactorial k : ℝ) ^ 2 * (r : ℝ) ^ (2 * k)) /
            (((n * r).descFactorial (2 * k) : ℝ))) *
          ∑ E ∈ Finset.univ.filter (fun E : DefectDerangMatrix (n - k) r ↦ E ≠ 0),
            derangWeightRel n r k E := by
  rfl

/-- Nonnegativity of `defectWeightSum`. -/
theorem defectWeightSum_nonneg (n r : ℕ) : 0 ≤ defectWeightSum n r := by
  rw [defectWeightSum_def]
  exact Finset.sum_nonneg fun k _ ↦ mul_nonneg (mul_nonneg (div_nonneg (pow_nonneg
    (div_nonneg (sq_nonneg _) (by norm_num)) _) (Nat.cast_nonneg _)) (by positivity))
    (Finset.sum_nonneg fun E _ ↦ derangWeightRel_nonneg _ _ _ E)

/-- For `r = 2`, the defect-core remainder sum vanishes identically. -/
@[simp]
theorem defectWeightSum_two (n : ℕ) : defectWeightSum n 2 = 0 := by
  rw [defectWeightSum_def]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  have hemp : (Finset.univ.filter fun E : DefectDerangMatrix (n - k) 2 ↦ E ≠ 0) = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro E hE
    exact (Finset.mem_filter.mp hE).2 (DefectDerangMatrix.eq_zero_of_two E)
  rw [hemp, Finset.sum_empty, mul_zero]

/-- Exact split of the derangement-weight sum into `matchingSum n r + defectWeightSum n r`
for `2 ≤ r`. -/
theorem sum_derangWeight_eq_matchingSum_add_defectWeightSum (n : ℕ) {r : ℕ} (hr : 2 ≤ r) :
    ∑ D : DerangMatrix n r, derangWeight n r D.1 = matchingSum n r + defectWeightSum n r := by
  rw [sum_derangWeight_eq_sum_defect n hr, matchingSum_def, defectWeightSum_def,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk_le : k ≤ n := Finset.mem_range_succ_iff.mp hk
  have h2k_le : 2 * k ≤ n * r := by
    calc 2 * k ≤ r * k := Nat.mul_le_mul_right k hr
      _ = k * r := Nat.mul_comm r k
      _ ≤ n * r := Nat.mul_le_mul_right r hk_le
  have hfac_eq : (((n * r - 2 * k)! : ℕ) : ℝ) / (((n * r)! : ℕ) : ℝ) =
      1 / (((n * r).descFactorial (2 * k) : ℕ) : ℝ) := by
    have hnat := Nat.factorial_mul_descFactorial h2k_le
    have hne1 : (((n * r)! : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hne2 : (((n * r).descFactorial (2 * k) : ℕ) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.descFactorial_pos.mpr h2k_le))
    rw [div_eq_div_iff hne1 hne2, one_mul]
    exact_mod_cast hnat
  have hcoeff : ((n.descFactorial k : ℝ) ^ 2 / (k ! : ℝ)) *
        ((r : ℝ) ^ 2 * ((r : ℝ) - 1) ^ 2 / 2) ^ k *
        ((((n * r - 2 * k)! : ℕ) : ℝ) / (((n * r)! : ℕ) : ℝ)) =
      (((r : ℝ) - 1) ^ 2 / 2) ^ k / (k ! : ℝ) *
        (((n.descFactorial k : ℝ) ^ 2 * (r : ℝ) ^ (2 * k)) /
          (((n * r).descFactorial (2 * k) : ℝ))) := by
    rw [hfac_eq, div_pow, div_pow, mul_pow, pow_mul ((r : ℝ)) 2 k]
    ring
  have hsplit_E : (∑ E : DefectDerangMatrix (n - k) r, derangWeightRel n r k E) =
      1 + ∑ E ∈ Finset.univ.filter (fun E : DefectDerangMatrix (n - k) r ↦ E ≠ 0),
        derangWeightRel n r k E := by
    rw [← Finset.add_sum_erase Finset.univ (fun E : DefectDerangMatrix (n - k) r ↦
      derangWeightRel n r k E) (Finset.mem_univ (0 : DefectDerangMatrix (n - k) r)),
      derangWeightRel_zero]
    have hsum_eq : ∑ E ∈ Finset.univ.erase (0 : DefectDerangMatrix (n - k) r),
          derangWeightRel n r k E =
        ∑ E ∈ Finset.univ.filter (fun E : DefectDerangMatrix (n - k) r ↦ E ≠ 0),
          derangWeightRel n r k E :=
      Finset.sum_congr (by ext E; simp [Finset.mem_erase, Finset.mem_filter]) fun _ _ ↦ rfl
    rw [hsum_eq]
  rw [hcoeff, hsplit_E]
  ring

end DefectDecomposition

/-! ### 2. Falling-Factorial Ratio Bound and Bipartite Component Inequality -/

section ComponentInequality

/-- For `2 ≤ r` and `k ≤ n`, $(n)_k^2 r^{2k} / (nr)_{2k} \le 2^k$. -/
theorem descFactorial_ratio_le_two_pow {n r k : ℕ} (hr : 2 ≤ r) (hk : k ≤ n) :
    ((n.descFactorial k : ℝ) ^ 2 * (r : ℝ) ^ (2 * k)) /
      (((n * r).descFactorial (2 * k) : ℕ) : ℝ) ≤ (2 : ℝ) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hk_le : k ≤ n := Nat.le_of_succ_le hk
    have ihk := ih hk_le
    have h2k_le : 2 * (k + 1) ≤ n * r := by nlinarith
    have hstep_nat : ((n - k) * r) ^ 2 ≤ 2 * (n * r - 2 * k) * (n * r - 2 * k - 1) := by
      have hu : 1 ≤ n - k := Nat.sub_pos_of_lt hk
      have hur : 2 ≤ (n - k) * r := by nlinarith
      have h1 : (n - k) * r ≤ n * r - 2 * k := by
        zify [hk_le, show 2 * k ≤ n * r by omega]; nlinarith
      have h2 : (n - k) * r - 1 ≤ n * r - 2 * k - 1 := Nat.sub_le_sub_right h1 1
      have h3 : (n - k) * r ≤ 2 * ((n - k) * r - 1) := by omega
      calc ((n - k) * r) ^ 2 = ((n - k) * r) * ((n - k) * r) := sq _
        _ ≤ (n - k) * r * (2 * ((n - k) * r - 1)) := Nat.mul_le_mul_left _ h3
        _ = 2 * ((n - k) * r) * ((n - k) * r - 1) := by ring
        _ ≤ 2 * (n * r - 2 * k) * (n * r - 2 * k - 1) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left 2 h1) h2
    have hpos_den : (0 : ℝ) <
        (((n * r - 2 * k : ℕ) : ℝ)) * (((n * r - 2 * k - 1 : ℕ) : ℝ)) := by
      have h1 : 0 < n * r - 2 * k := by omega
      have h2 : 0 < n * r - 2 * k - 1 := by omega
      exact mul_pos (Nat.cast_pos.mpr h1) (Nat.cast_pos.mpr h2)
    have hstep : (((n - k : ℕ) : ℝ) ^ 2 * (r : ℝ) ^ 2) /
        ((((n * r - 2 * k : ℕ) : ℝ)) * (((n * r - 2 * k - 1 : ℕ) : ℝ))) ≤ 2 := by
      rw [div_le_iff₀ hpos_den]
      have hr_cast : (((n - k : ℕ) : ℝ) ^ 2 * (r : ℝ) ^ 2) ≤
          2 * (((n * r - 2 * k : ℕ) : ℝ) * ((n * r - 2 * k - 1 : ℕ) : ℝ)) := by
        exact_mod_cast (by simpa [mul_pow, mul_assoc] using hstep_nat)
      linarith
    have hnum : ((n.descFactorial (k + 1) : ℝ) ^ 2 * (r : ℝ) ^ (2 * (k + 1))) =
        ((n.descFactorial k : ℝ) ^ 2 * (r : ℝ) ^ (2 * k)) *
          (((n - k : ℕ) : ℝ) ^ 2 * (r : ℝ) ^ 2) := by
      rw [Nat.descFactorial_succ, mul_comm (n - k) _, Nat.cast_mul, mul_pow,
        show 2 * (k + 1) = 2 * k + 2 by omega, pow_add]; ring
    have hden : (((n * r).descFactorial (2 * (k + 1)) : ℕ) : ℝ) =
        (((n * r).descFactorial (2 * k) : ℕ) : ℝ) *
          ((((n * r - 2 * k : ℕ) : ℝ)) * (((n * r - 2 * k - 1 : ℕ) : ℝ))) := by
      rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega, Nat.descFactorial_succ,
        Nat.descFactorial_succ, show n * r - (2 * k + 1) = n * r - 2 * k - 1 by omega]
      push_cast; ring
    rw [hnum, hden, ← div_mul_div_comm, pow_succ]
    exact mul_le_mul ihk hstep (div_nonneg (by positivity) hpos_den.le) (pow_nonneg (by norm_num) k)

private def supportGraph {m : ℕ} (M : Matrix (Fin m) (Fin m) ℕ) :
    SimpleGraph (Fin m ⊕ Fin m) where
  Adj u v := match u, v with
    | Sum.inl i, Sum.inr j => M i j ≠ 0
    | Sum.inr j, Sum.inl i => M i j ≠ 0
    | _, _ => False
  symm := ⟨fun u v h ↦ by rcases u with i | j <;> rcases v with i' | j' <;> exact h⟩
  loopless := ⟨fun u h ↦ by rcases u with i | j <;> simp at h⟩

/-- Bipartite connected-component inequality (`6 * (u' + v') ≤ 5 * K'`) for any defect
derangement matrix `E : DefectDerangMatrix m r`, where `u'` and `v'` count its nonzero rows
and columns and `K' = matTotalSum E.toMatrix`. -/
theorem defect_component_ineq {m r : ℕ} (E : DefectDerangMatrix m r) :
    6 * ((Finset.univ.filter fun i : Fin m ↦ 0 < matRowSum E.toMatrix i).card +
         (Finset.univ.filter fun j : Fin m ↦ 0 < matColSum E.toMatrix j).card) ≤
      5 * matTotalSum E.toMatrix := by
  classical
  let G := supportGraph E.toMatrix
  let U := Finset.univ.filter fun i : Fin m ↦ 0 < matRowSum E.toMatrix i
  let V := Finset.univ.filter fun j : Fin m ↦ 0 < matColSum E.toMatrix j
  let W : Finset (Fin m ⊕ Fin m) := Finset.univ.filter fun u ↦
    match u with
    | Sum.inl i => 0 < matRowSum E.toMatrix i
    | Sum.inr j => 0 < matColSum E.toMatrix j
  have hW_card : W.card = U.card + V.card := by
    have hW_eq : W = U.map Function.Embedding.inl ∪ V.map Function.Embedding.inr := by
      ext (i | j) <;> simp [W, U, V]
    have hdisj : Disjoint (U.map Function.Embedding.inl) (V.map Function.Embedding.inr) :=
      Finset.disjoint_left.mpr fun u hu hv ↦ by
        rcases Finset.mem_map.mp hu with ⟨_, _, rfl⟩
        rcases Finset.mem_map.mp hv with ⟨_, _, h⟩; cases h
    rw [hW_eq, Finset.card_union_of_disjoint hdisj, Finset.card_map, Finset.card_map]
  have hW_adj : ∀ u v : Fin m ⊕ Fin m, G.Adj u v → u ∈ W ∧ v ∈ W := fun u v hadj ↦ by
    rcases u with i | j <;> rcases v with i' | j'
    · simp [G, supportGraph] at hadj
    · exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_of_lt_of_le (Nat.pos_of_ne_zero hadj)
          (Finset.single_le_sum (f := fun k ↦ E.toMatrix i k) (fun _ _ ↦ Nat.zero_le _)
            (Finset.mem_univ j'))⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_of_lt_of_le (Nat.pos_of_ne_zero hadj)
          (Finset.single_le_sum (f := fun k ↦ E.toMatrix k j') (fun _ _ ↦ Nat.zero_le _)
            (Finset.mem_univ i))⟩⟩
    · exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_of_lt_of_le (Nat.pos_of_ne_zero hadj)
          (Finset.single_le_sum (f := fun k ↦ E.toMatrix k j) (fun _ _ ↦ Nat.zero_le _)
            (Finset.mem_univ i'))⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_of_lt_of_le (Nat.pos_of_ne_zero hadj)
          (Finset.single_le_sum (f := fun k ↦ E.toMatrix i' k) (fun _ _ ↦ Nat.zero_le _)
            (Finset.mem_univ j))⟩⟩
    · simp [G, supportGraph] at hadj
  have hW_supp : ∀ {C : G.ConnectedComponent} {u v : Fin m ⊕ Fin m},
      u ∈ W → u ∈ C → v ∈ C → v ∈ W := by
    intro C u v hu huC hvC; by_contra hv
    obtain ⟨p⟩ := C.reachable_of_mem_supp hvC huC
    cases p with
    | nil => exact hv hu
    | cons h _ => exact hv (hW_adj _ _ h).1
  let comps : Finset G.ConnectedComponent := W.image G.connectedComponentMk
  have hW_sum : W.card = ∑ C ∈ comps, (Finset.univ.filter fun u : Fin m ⊕ Fin m ↦ u ∈ C).card := by
    rw [Finset.card_eq_sum_card_fiberwise (f := G.connectedComponentMk)
      (fun u hu ↦ Finset.mem_image_of_mem _ hu)]
    refine Finset.sum_congr rfl fun C hC ↦ congrArg Finset.card ?_
    rcases Finset.mem_image.mp hC with ⟨w, hwW, rfl⟩
    ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨hW_supp hwW rfl h, h⟩⟩
  have hK_sum : matTotalSum E.toMatrix =
      ∑ C ∈ comps, ∑ p ∈ (Finset.univ : Finset (Fin m × Fin m)).filter
        (fun p ↦ G.connectedComponentMk (Sum.inl p.1) = C), E.toMatrix p.1 p.2 := by
    have hcomp_p : ∀ p : Fin m × Fin m,
        (∑ C ∈ comps, if G.connectedComponentMk (Sum.inl p.1) = C then E.toMatrix p.1 p.2 else 0) =
          E.toMatrix p.1 p.2 := fun p ↦ by
      by_cases hp : E.toMatrix p.1 p.2 = 0
      · simp [hp]
      · have hC_in : G.connectedComponentMk (Sum.inl p.1) ∈ comps := Finset.mem_image_of_mem _
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_of_lt_of_le (Nat.pos_of_ne_zero hp)
            (Finset.single_le_sum (f := fun k ↦ E.toMatrix p.1 k)
              (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ p.2))⟩)
        rw [Finset.sum_eq_single (G.connectedComponentMk (Sum.inl p.1))]
        · simp
        · intro C _ hne; simp [hne.symm]
        · intro h; exact absurd hC_in h
    rw [matTotalSum_eq_sum_rowSum]
    simp_rw [matRowSum_eq]
    rw [← Fintype.sum_prod_type' (fun i j ↦ E.toMatrix i j)]
    trans ∑ p : Fin m × Fin m, ∑ C ∈ comps,
        if G.connectedComponentMk (Sum.inl p.1) = C then E.toMatrix p.1 p.2 else 0
    · exact Finset.sum_congr rfl fun p _ ↦ (hcomp_p p).symm
    · rw [Finset.sum_comm]; simp_rw [Finset.sum_filter]
  have hcomp_ineq : ∀ C ∈ comps,
      6 * (Finset.univ.filter fun u : Fin m ⊕ Fin m ↦ u ∈ C).card ≤
        5 * ∑ p ∈ (Finset.univ : Finset (Fin m × Fin m)).filter
          (fun p ↦ G.connectedComponentMk (Sum.inl p.1) = C), E.toMatrix p.1 p.2 := by
    intro C hC
    let VC := Finset.univ.filter fun u : Fin m ⊕ Fin m ↦ u ∈ C
    let EC := (Finset.univ : Finset (Fin m × Fin m)).filter
      fun p ↦ E.toMatrix p.1 p.2 ≠ 0 ∧ G.connectedComponentMk (Sum.inl p.1) = C
    let KC := ∑ p ∈ (Finset.univ : Finset (Fin m × Fin m)).filter
      (fun p ↦ G.connectedComponentMk (Sum.inl p.1) = C), E.toMatrix p.1 p.2
    change 6 * VC.card ≤ 5 * KC
    have he_pos : 1 ≤ EC.card := by
      rcases Finset.mem_image.mp hC with ⟨w, hwW, rfl⟩
      rcases w with i | j
      · have hi : 0 < matRowSum E.toMatrix i := by simpa [W] using hwW
        rw [matRowSum_eq] at hi
        obtain ⟨j, _, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero (Nat.ne_of_gt hi)
        exact Finset.card_pos.mpr ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj, rfl⟩⟩
      · have hj : 0 < matColSum E.toMatrix j := by simpa [W] using hwW
        rw [matColSum_eq] at hj
        obtain ⟨i, _, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero (Nat.ne_of_gt hj)
        exact Finset.card_pos.mpr ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi,
          SimpleGraph.ConnectedComponent.sound (SimpleGraph.Adj.reachable hi)⟩⟩
    have hv_le : VC.card ≤ EC.card + 1 := by
      have hconn := C.connected_toSimpleGraph.card_vert_le_card_edgeSet_add_one
      have hV_eq : Nat.card C = VC.card := by
        rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
      have hE_eq : Nat.card C.toSimpleGraph.edgeSet = EC.card := by
        rw [Nat.card_eq_fintype_card, ← SimpleGraph.edgeFinset_card]; symm
        refine Finset.card_bij
          (fun p hp ↦
            let hp' := Finset.mem_filter.mp hp
            let hi : Sum.inl p.1 ∈ C := hp'.2.2
            let hj : Sum.inr p.2 ∈ C := C.mem_supp_of_adj_mem_supp hi hp'.2.1
            s((⟨Sum.inl p.1, hi⟩ : C), (⟨Sum.inr p.2, hj⟩ : C))) ?_ ?_ ?_
        · intro p hp
          have hp' := Finset.mem_filter.mp hp
          rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
          exact hp'.2.1
        · intro p₁ _ p₂ _ heq
          rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, _⟩
          · exact Prod.ext (Sum.inl.inj (congrArg Subtype.val h1))
              (Sum.inr.inj (congrArg Subtype.val h2))
          · exact absurd (congrArg Subtype.val h1) Sum.inl_ne_inr
        · intro e he
          induction e using Sym2.ind with | _ u v =>
          rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at he
          change G.Adj u.1 v.1 at he
          rcases u with ⟨u, hu⟩; rcases v with ⟨v, hv⟩
          rcases u with i | j <;> rcases v with i' | j'
          · exact False.elim (by simp [G, supportGraph] at he)
          · exact ⟨(i, j'), Finset.mem_filter.mpr ⟨Finset.mem_univ _, he, hu⟩, rfl⟩
          · exact ⟨(i', j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, he, hv⟩, Sym2.eq_swap⟩
          · exact False.elim (by simp [G, supportGraph] at he)
      omega
    have hK_ge : 2 * EC.card ≤ KC := by
      have hsub : EC ⊆ (Finset.univ : Finset (Fin m × Fin m)).filter
          (fun p ↦ G.connectedComponentMk (Sum.inl p.1) = C) :=
        fun p hp ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2.2⟩
      have hterm : ∀ p ∈ EC, 2 ≤ E.toMatrix p.1 p.2 := fun p hp ↦ by
        have hnz := (Finset.mem_filter.mp hp).2.1
        have hne1 := E.entry_ne_one p.1 p.2; omega
      calc 2 * EC.card = ∑ _ ∈ EC, 2 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
        _ ≤ ∑ p ∈ EC, E.toMatrix p.1 p.2 := Finset.sum_le_sum hterm
        _ ≤ KC := Finset.sum_le_sum_of_subset hsub
    by_cases he1 : EC.card = 1
    · obtain ⟨⟨i, j⟩, hEC_eq⟩ := Finset.card_eq_one.mp he1
      have hij_mem : (i, j) ∈ EC := hEC_eq ▸ Finset.mem_singleton_self _
      have hij_nz : E.toMatrix i j ≠ 0 := (Finset.mem_filter.mp hij_mem).2.1
      have hij_C : G.connectedComponentMk (Sum.inl i) = C := (Finset.mem_filter.mp hij_mem).2.2
      have hrow_eq : matRowSum E.toMatrix i = E.toMatrix i j := by
        rw [matRowSum_eq]
        refine Finset.sum_eq_single j (fun j' _ hj' ↦ ?_) (fun h ↦ absurd (Finset.mem_univ _) h)
        by_contra hnz
        have hmem : (i, j') ∈ EC := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnz, hij_C⟩
        rw [hEC_eq, Finset.mem_singleton] at hmem; exact hj' (congrArg Prod.snd hmem)
      have hcol_eq : matColSum E.toMatrix j = E.toMatrix i j := by
        rw [matColSum_eq]
        refine Finset.sum_eq_single i (fun i' _ hi' ↦ ?_) (fun h ↦ absurd (Finset.mem_univ _) h)
        by_contra hnz
        have hreach : G.Reachable (Sum.inl i') (Sum.inl i) :=
          (SimpleGraph.Adj.reachable (by simpa [G, supportGraph] using hnz :
            G.Adj (Sum.inl i') (Sum.inr j))).trans
            (SimpleGraph.Adj.reachable (by simpa [G, supportGraph] using hij_nz :
              G.Adj (Sum.inr j) (Sum.inl i)))
        have hC' : G.connectedComponentMk (Sum.inl i') = C :=
          (SimpleGraph.ConnectedComponent.sound hreach).trans hij_C
        have hmem : (i', j) ∈ EC := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnz, hC'⟩
        rw [hEC_eq, Finset.mem_singleton] at hmem; exact hi' (congrArg Prod.fst hmem)
      have hge3 : 3 ≤ E.toMatrix i j := by
        have hne1 := E.entry_ne_one i j; have hnot := E.not_isIsolatedTwo i j
        rw [isIsolatedTwo_iff, hrow_eq, hcol_eq] at hnot; omega
      have hK_ge3 : 3 ≤ KC := hge3.trans (Finset.single_le_sum
        (f := fun p : Fin m × Fin m ↦ E.toMatrix p.1 p.2) (fun _ _ ↦ Nat.zero_le _)
        (Finset.mem_filter.mpr ⟨Finset.mem_univ (i, j), hij_C⟩))
      omega
    · have he2 : 2 ≤ EC.card := by omega
      by_cases heq2 : EC.card = 2 <;> omega
  rw [← hW_card, hW_sum, hK_sum, Finset.mul_sum, Finset.mul_sum]
  exact Finset.sum_le_sum hcomp_ineq

end ComponentInequality

end Papers.arxiv_2410_10334.MagicSquare
