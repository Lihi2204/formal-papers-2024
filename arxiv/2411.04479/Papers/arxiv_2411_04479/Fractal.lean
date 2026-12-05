module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuriy Tarannikov, "On the number of
   partitions of the hypercube ${\bf Z}_q^n$ into large subcubes", arXiv:2411.04479,
   https://arxiv.org/abs/2411.04479, DOI: https://doi.org/10.33048/semi.2024.21.096. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_04479.StarMatrix
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Logic.Equiv.Defs
public import Mathlib.Logic.Equiv.Fin.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Fractal Star Matrices and Partition Enumeration

This module formalizes the first part of Section 4 of Yuriy Tarannikov's preprint
`arXiv:2411.04479`, developing the recursive family of fractal star matrices $M_{q,m}$ and
enumerating the distinct partitions they induce:

1. **Geometric column sums (`geomSum`)**: $\sum_{i < m} q^i$, equal to $(q^m - 1)/(q - 1)$ for
   $q \ge 2$, with recursive step $\mathrm{geomSum}\ q\ (m+1) = 1 + q \cdot \mathrm{geomSum}\ q\ m$.
2. **Fractal star matrices (`fractalMatrix`, `IsFractalMatrix`)**: recursive construction of
   $M_{q,m}$ of size $q^m \times \mathrm{geomSum}\ q\ m$, concrete benchmark checks
   ($M_{2,2}, M_{3,2}, M_{2,3}$), and closure under row/column permutations as well as arbitrary
   symbol permutations on any single column.
3. **Partition properties & exact count**: `fractalMatrix q m` defines an A-primitive equidimension
   partition of $\mathbf{Z}_q^{\mathrm{geomSum}\ q\ m}$ into $q^m$ subcubes of codimension $m$,
   embedding into larger ambient hypercubes via star-column insertion, and producing exactly
   $(\mathrm{geomSum}\ q\ m)!$ distinct unordered partitions for $q \ge 2$.

## Main declarations

- `Papers.arxiv_2411_04479.geomSum`, `Papers.arxiv_2411_04479.fractalMatrix`,
  `Papers.arxiv_2411_04479.IsFractalMatrix`.
- `Papers.arxiv_2411_04479.fractalMatrix_isEquidimPartitionMatrix`,
  `Papers.arxiv_2411_04479.fractalMatrix_isAPrimitiveMatrix`,
  `Papers.arxiv_2411_04479.insertStarCols_isEquidimPartitionMatrix`,
  `Papers.arxiv_2411_04479.number_of_different_partitions_for_fractal`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2411.04479`, Section 4):
- Recursive construction (Fig. 2, Fig. 3): `geomSum`, `fractalMatrix`, concrete `M_{2,2}`,
  `M_{3,2}`, `M_{2,3}` checks, `IsFractalMatrix`.
- Remark 1 & Remark 2: `remark_on_permut_of_rows`, `isFractalMatrix_comp_rowPerm`,
  `isFractalMatrix_relabelCols`, `isFractalMatrix_map_col`.
- Properties 1–3, Observation 1, Property 4: `fractalMatrix_rows`, `fractalMatrix_cols`,
  `fractalMatrix_isEquidimPartitionMatrix`, `fractalMatrix_isAPrimitiveMatrix`,
  `insertStarCols_isEquidimPartitionMatrix`, `number_of_different_partitions_for_fractal`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2411_04479

/-! ### Geometric Sums and Recursive Fractal Matrices -/

section GeomSum

/-- Geometric sum $\sum_{i < m} q^i = (q^m - 1)/(q - 1)$ (for $q \ge 2$), giving the number of
columns of the fractal matrix $M_{q, m}$. -/
def geomSum (q m : ℕ) : ℕ := ∑ i ∈ Finset.range m, q ^ i

lemma geomSum_def (q m : ℕ) : geomSum q m = ∑ i ∈ Finset.range m, q ^ i := rfl

@[simp]
lemma geomSum_zero (q : ℕ) : geomSum q 0 = 0 := by simp [geomSum_def]

lemma geomSum_succ (q m : ℕ) : geomSum q (m + 1) = geomSum q m + q ^ m := by
  simp [geomSum_def, Finset.sum_range_succ]

lemma geomSum_succ' (q m : ℕ) : geomSum q (m + 1) = 1 + q * geomSum q m := by
  induction m with
  | zero => simp [geomSum_def]
  | succ m _ =>
    rw [geomSum_def, Finset.sum_range_succ', pow_zero, Finset.sum_congr rfl fun i _ ↦ pow_succ' q i,
      ← Finset.mul_sum, ← geomSum_def, Nat.add_comm]

lemma geomSum_one (q : ℕ) : geomSum q 1 = 1 := by simp [geomSum_succ']

lemma geomSum_pos {q m : ℕ} (hm : 1 ≤ m) : 0 < geomSum q m := by
  rcases Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0) with ⟨k, rfl⟩
  rw [geomSum_succ']
  omega

lemma geomSum_lt_pow {q m : ℕ} (hq : 2 ≤ q) : geomSum q m < q ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [geomSum_succ']
    have hpow : 1 ≤ q ^ m := Nat.one_le_pow m q (by omega)
    rw [pow_succ']
    nlinarith

lemma mul_sub_one_mul_geomSum (q m : ℕ) (hq : 1 ≤ q) :
    (q - 1) * geomSum q m = q ^ m - 1 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [geomSum_succ', mul_add, mul_one, mul_left_comm, ih]
    have hpow : 1 ≤ q ^ m := Nat.one_le_pow m q hq
    have hpow1 : 1 ≤ q ^ (m + 1) := Nat.one_le_pow (m + 1) q hq
    zify [hq, hpow, hpow1]
    rw [pow_succ']
    ring

lemma geomSum_eq_div {q m : ℕ} (hq : 2 ≤ q) : geomSum q m = (q ^ m - 1) / (q - 1) := by
  rw [← mul_sub_one_mul_geomSum q m (by omega), Nat.mul_div_cancel_left _ (by omega)]

lemma geomSum_strictMono {q : ℕ} (hq : 1 ≤ q) : StrictMono (geomSum q) := by
  refine strictMono_nat_of_lt_succ fun m ↦ ?_
  rw [geomSum_succ]
  exact Nat.lt_add_of_pos_right (pow_pos hq m)

lemma geomSum_lt_of_lt {q m₁ m₂ : ℕ} (hq : 1 ≤ q) (h : m₁ < m₂) :
    geomSum q m₁ < geomSum q m₂ := geomSum_strictMono hq h

end GeomSum

section FractalMatrixDef

/-- Canonical equivalence decomposing a row index of $M_{q, m+1}$ into stripe index
$a \in \mathbf{Z}_q$ and inner row index $i' \in \mathrm{Fin}\,(q^m)$. -/
def fractalRowEquiv (q m : ℕ) : Fin q × Fin (q ^ m) ≃ Fin (q ^ (m + 1)) :=
  finProdFinEquiv.trans (finCongr (pow_succ' q m).symm)

lemma fractalRowEquiv_apply {q m : ℕ} (a : Fin q) (i : Fin (q ^ m)) :
    (fractalRowEquiv q m (a, i)).1 = i.1 + q ^ m * a.1 := by
  simp [fractalRowEquiv]

/-- Canonical equivalence identifying `Unit` with `Fin 1`. -/
def unitEquivFinOne : Unit ≃ Fin 1 where
  toFun _ := 0
  invFun _ := ()
  left_inv _ := rfl
  right_inv i := Fin.ext (by omega)

/-- Canonical equivalence decomposing a column index of $M_{q, m+1}$ into the leading column
(`inl ()`) or a vertical stripe and inner column (`inr (b, j')`). -/
def fractalColEquiv (q m : ℕ) :
    Unit ⊕ (Fin q × Fin (geomSum q m)) ≃ Fin (geomSum q (m + 1)) :=
  (Equiv.sumCongr unitEquivFinOne finProdFinEquiv).trans
    (finSumFinEquiv.trans (finCongr (geomSum_succ' q m).symm))

lemma fractalColEquiv_inl {q m : ℕ} (u : Unit) :
    (fractalColEquiv q m (Sum.inl u)).1 = 0 := by
  simp [fractalColEquiv, unitEquivFinOne]

lemma fractalColEquiv_inr {q m : ℕ} (b : Fin q) (j : Fin (geomSum q m)) :
    (fractalColEquiv q m (Sum.inr (b, j))).1 = 1 + (j.1 + geomSum q m * b.1) := by
  simp [fractalColEquiv]

/-- Recursive fractal star matrix $M_{q,m}$ of dimensions $q^m \times \mathrm{geomSum}\ q\ m$
over $\mathbf{Z}_q$. -/
def fractalMatrix (q : ℕ) : ∀ m : ℕ, StarMatrix q (q ^ m) (geomSum q m)
  | 0 => fun _ j ↦ Fin.elim0 (Fin.cast (geomSum_zero q) j)
  | m + 1 => fun i j ↦
    let pR := (fractalRowEquiv q m).symm i
    match (fractalColEquiv q m).symm j with
    | Sum.inl _ => some pR.1
    | Sum.inr pC => if pC.1 = pR.1 then fractalMatrix q m pR.2 pC.2 else none

lemma fractalMatrix_zero (q : ℕ) (i : Fin (q ^ 0)) (j : Fin (geomSum q 0)) :
    fractalMatrix q 0 i j = Fin.elim0 (Fin.cast (geomSum_zero q) j) := rfl

lemma fractalMatrix_succ_apply (q m : ℕ) (i : Fin (q ^ (m + 1)))
    (j : Fin (geomSum q (m + 1))) :
    fractalMatrix q (m + 1) i j =
      let pR := (fractalRowEquiv q m).symm i
      match (fractalColEquiv q m).symm j with
      | Sum.inl _ => some pR.1
      | Sum.inr pC => if pC.1 = pR.1 then fractalMatrix q m pR.2 pC.2 else none := rfl

@[simp]
lemma fractalMatrix_succ_inl (q m : ℕ) (a : Fin q) (i : Fin (q ^ m)) (u : Unit) :
    fractalMatrix q (m + 1) (fractalRowEquiv q m (a, i)) (fractalColEquiv q m (Sum.inl u)) =
      some a := by
  simp [fractalMatrix_succ_apply]

@[simp]
lemma fractalMatrix_succ_inr (q m : ℕ) (a b : Fin q) (i : Fin (q ^ m))
    (j : Fin (geomSum q m)) :
    fractalMatrix q (m + 1) (fractalRowEquiv q m (a, i))
        (fractalColEquiv q m (Sum.inr (b, j))) =
      if b = a then fractalMatrix q m i j else none := by
  simp [fractalMatrix_succ_apply]

lemma fractalMatrix_succ_inr_same (q m : ℕ) (a : Fin q) (i : Fin (q ^ m))
    (j : Fin (geomSum q m)) :
    fractalMatrix q (m + 1) (fractalRowEquiv q m (a, i))
        (fractalColEquiv q m (Sum.inr (a, j))) =
      fractalMatrix q m i j := by
  simp

lemma fractalMatrix_succ_inr_ne (q m : ℕ) {a b : Fin q} (hab : b ≠ a) (i : Fin (q ^ m))
    (j : Fin (geomSum q m)) :
    fractalMatrix q (m + 1) (fractalRowEquiv q m (a, i))
        (fractalColEquiv q m (Sum.inr (b, j))) = none := by
  simp [hab]

@[simp]
lemma fractalMatrix_col_zero (q m : ℕ) (i : Fin (q ^ (m + 1))) :
    fractalMatrix q (m + 1) i ⟨0, geomSum_pos (Nat.succ_pos m)⟩ =
      some ((fractalRowEquiv q m).symm i).1 := by
  have h0 : (⟨0, geomSum_pos (Nat.succ_pos m)⟩ : Fin (geomSum q (m + 1))) =
      fractalColEquiv q m (Sum.inl ()) := Fin.ext (fractalColEquiv_inl ()).symm
  rw [h0, fractalMatrix_succ_apply, Equiv.symm_apply_apply]

/-- Explicit matrix check for $M_{2,2}$. -/
lemma fractalMatrix_two_two (i : Fin (2 ^ 2)) (j : Fin (geomSum 2 2)) :
    fractalMatrix 2 2 i j =
      (![ ![some 0, some 0, none],
          ![some 0, some 1, none],
          ![some 1, none, some 0],
          ![some 1, none, some 1] ] : StarMatrix 2 4 3)
        (Fin.cast (by decide) i) (Fin.cast (by decide) j) := by
  fin_cases i <;> fin_cases j <;> decide

/-- Explicit matrix check for $M_{3,2}$. -/
lemma fractalMatrix_three_two (i : Fin (3 ^ 2)) (j : Fin (geomSum 3 2)) :
    fractalMatrix 3 2 i j =
      (![ ![some 0, some 0, none, none],
          ![some 0, some 1, none, none],
          ![some 0, some 2, none, none],
          ![some 1, none, some 0, none],
          ![some 1, none, some 1, none],
          ![some 1, none, some 2, none],
          ![some 2, none, none, some 0],
          ![some 2, none, none, some 1],
          ![some 2, none, none, some 2] ] : StarMatrix 3 9 4)
        (Fin.cast (by decide) i) (Fin.cast (by decide) j) := by
  fin_cases i <;> fin_cases j <;> decide

/-- Explicit matrix check for $M_{2,3}$. -/
lemma fractalMatrix_two_three (i : Fin (2 ^ 3)) (j : Fin (geomSum 2 3)) :
    fractalMatrix 2 3 i j =
      (![ ![some 0, some 0, some 0, none, none, none, none],
          ![some 0, some 0, some 1, none, none, none, none],
          ![some 0, some 1, none, some 0, none, none, none],
          ![some 0, some 1, none, some 1, none, none, none],
          ![some 1, none, none, none, some 0, some 0, none],
          ![some 1, none, none, none, some 0, some 1, none],
          ![some 1, none, none, none, some 1, none, some 0],
          ![some 1, none, none, none, some 1, none, some 1] ] : StarMatrix 2 8 7)
        (Fin.cast (by decide) i) (Fin.cast (by decide) j) := by
  fin_cases i <;> fin_cases j <;> decide

end FractalMatrixDef

/-! ### Basic Properties of `fractalMatrix` (Properties 1–3, Observation 1) -/

section FractalProperties

/-- The number of rows of `fractalMatrix q m` is $q^m$. -/
lemma fractalMatrix_rows (q m : ℕ) : Fintype.card (Fin (q ^ m)) = q ^ m := by simp

/-- The number of columns of `fractalMatrix q m` is $\mathrm{geomSum}\ q\ m$, which
for $q \ge 2$ equals $(q^m - 1)/(q - 1)$. -/
lemma fractalMatrix_cols {q : ℕ} (hq : 2 ≤ q) (m : ℕ) :
    Fintype.card (Fin (geomSum q m)) = (q ^ m - 1) / (q - 1) := by
  simp [geomSum_eq_div hq]

lemma fixedCount_fractalMatrix (q m : ℕ) (i : Fin (q ^ m)) :
    fixedCount (fractalMatrix q m i) = m := by
  induction m with
  | zero => simp [fixedCount_def]
  | succ m ih =>
    rcases (fractalRowEquiv q m).surjective i with ⟨⟨a, i'⟩, rfl⟩
    rw [fixedCount_def]
    let f₀ : Unit ↪ Fin (geomSum q (m + 1)) :=
      ⟨fun u ↦ fractalColEquiv q m (Sum.inl u), fun _ _ _ ↦ rfl⟩
    let f₁ : Fin (geomSum q m) ↪ Fin (geomSum q (m + 1)) :=
      ⟨fun j ↦ fractalColEquiv q m (Sum.inr (a, j)), fun _ _ h ↦ by
        have := (fractalColEquiv q m).injective h
        simp only [Sum.inr.injEq, Prod.mk.injEq, true_and] at this; exact this⟩
    have himg : (Finset.univ.filter fun j ↦
          (fractalMatrix q (m + 1) (fractalRowEquiv q m (a, i')) j).isSome) =
        ((Finset.univ : Finset Unit).map f₀) ∪
        ((Finset.univ.filter fun j : Fin (geomSum q m) ↦
          (fractalMatrix q m i' j).isSome).map f₁) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, Finset.mem_map,
        f₀, f₁]
      rcases (fractalColEquiv q m).surjective j with ⟨x, rfl⟩
      cases x with
      | inl u =>
        simp only [fractalMatrix_succ_inl, Option.isSome_some, true_iff]
        left; exact ⟨u, rfl⟩
      | inr pC =>
        rcases pC with ⟨b, j'⟩
        by_cases hba : b = a
        · subst hba
          rw [fractalMatrix_succ_inr_same]
          constructor
          · intro h; right; exact ⟨j', h, rfl⟩
          · rintro (⟨u, h⟩ | ⟨j'', hj'', h⟩)
            · have := (fractalColEquiv q m).injective h; simp at this
            · have := (fractalColEquiv q m).injective h
              simp only [Sum.inr.injEq, Prod.mk.injEq, true_and] at this; rwa [← this]
        · rw [fractalMatrix_succ_inr_ne q m hba]
          simp only [Option.isSome_none, Bool.false_eq_true, false_iff]
          rintro (⟨u, h⟩ | ⟨j'', _, h⟩)
          · have := (fractalColEquiv q m).injective h; simp at this
          · have := (fractalColEquiv q m).injective h
            simp only [Sum.inr.injEq, Prod.mk.injEq] at this; exact hba this.1.symm
    have hdisj : Disjoint ((Finset.univ : Finset Unit).map f₀)
        ((Finset.univ.filter fun j : Fin (geomSum q m) ↦
          (fractalMatrix q m i' j).isSome).map f₁) := by
      rw [Finset.disjoint_left]
      rintro j hj₁ hj₂
      simp only [Finset.mem_map, Finset.mem_univ, true_and, Finset.mem_filter, f₀, f₁] at hj₁ hj₂
      rcases hj₁ with ⟨u, rfl⟩
      rcases hj₂ with ⟨j', _, hj'⟩
      have := (fractalColEquiv q m).injective hj'
      simp at this
    rw [himg, Finset.card_union_of_disjoint hdisj, Finset.card_map, Finset.card_map,
      Finset.card_univ, Fintype.card_unit, ← fixedCount_def, ih i', add_comm]

lemma mem_subcubeFinset_fractalMatrix_succ_iff {q m : ℕ} (a : Fin q) (i : Fin (q ^ m))
    (v : Fin (geomSum q (m + 1)) → Fin q) :
    v ∈ subcubeFinset (fractalMatrix q (m + 1) (fractalRowEquiv q m (a, i))) ↔
      v (fractalColEquiv q m (Sum.inl ())) = a ∧
      (fun j' ↦ v (fractalColEquiv q m (Sum.inr (a, j')))) ∈
        subcubeFinset (fractalMatrix q m i) := by
  simp only [mem_subcubeFinset_iff]
  constructor
  · intro hv
    refine ⟨hv (fractalColEquiv q m (Sum.inl ())) a (fractalMatrix_succ_inl q m a i ()),
      fun j' c hc ↦ hv _ c (by rw [fractalMatrix_succ_inr_same]; exact hc)⟩
  · rintro ⟨hv0, hv1⟩ j c hjc
    rcases (fractalColEquiv q m).surjective j with ⟨x, rfl⟩
    cases x with
    | inl u =>
      have hu : u = () := Subsingleton.elim u (); subst hu
      rw [fractalMatrix_succ_inl] at hjc; exact Option.some.inj hjc ▸ hv0
    | inr pC =>
      rcases pC with ⟨b, j'⟩
      by_cases hba : b = a
      · subst hba; rw [fractalMatrix_succ_inr_same] at hjc; exact hv1 j' c hjc
      · rw [fractalMatrix_succ_inr_ne q m hba] at hjc; cases hjc

/-- For any `q` and `m`, `fractalMatrix q m` is an equidimension partition matrix of
$\mathbf{Z}_q^{\mathrm{geomSum}\ q\ m}$ of codimension `m`
(dimension $\mathrm{geomSum}\ q\ m - m$). -/
theorem fractalMatrix_isEquidimPartitionMatrix (q m : ℕ) :
    IsEquidimPartitionMatrix (fractalMatrix q m) m := by
  rw [isEquidimPartitionMatrix_iff]
  refine ⟨?_, fixedCount_fractalMatrix q m⟩
  induction m with
  | zero =>
    intro v
    have h0 : 0 < q ^ 0 := by simp
    refine ⟨⟨0, h0⟩, mem_subcubeFinset_iff.mpr fun j _ _ ↦
      Fin.elim0 (Fin.cast (geomSum_zero q) j), fun i _ ↦ Fin.ext (by
        have hi : i.1 < q ^ 0 := i.isLt
        simp only [pow_zero] at hi
        change i.1 = 0; omega)⟩
  | succ m ih =>
    intro v
    let a : Fin q := v (fractalColEquiv q m (Sum.inl ()))
    obtain ⟨i', hi', huniq⟩ := ih (fun j' ↦ v (fractalColEquiv q m (Sum.inr (a, j'))))
    refine ⟨fractalRowEquiv q m (a, i'),
      (mem_subcubeFinset_fractalMatrix_succ_iff a i' v).mpr ⟨rfl, hi'⟩, fun i hi ↦ ?_⟩
    rcases (fractalRowEquiv q m).surjective i with ⟨⟨b, i''⟩, rfl⟩
    obtain ⟨hb, hi''⟩ := (mem_subcubeFinset_fractalMatrix_succ_iff b i'' v).mp hi
    have hba : b = a := hb.symm; subst hba
    exact congrArg (fun x ↦ fractalRowEquiv q m (a, x)) (huniq i'' hi'')

/-- For any `q ≥ 1` and `m`, `fractalMatrix q m` is A-primitive (no column consists solely of
`*`). -/
theorem fractalMatrix_isAPrimitiveMatrix {q : ℕ} (hq : 1 ≤ q) (m : ℕ) :
    IsAPrimitiveMatrix (fractalMatrix q m) := by
  induction m with
  | zero => rw [isAPrimitiveMatrix_iff]; intro j; exact Fin.elim0 (Fin.cast (geomSum_zero q) j)
  | succ m ih =>
    rw [isAPrimitiveMatrix_iff]; intro j
    rcases (fractalColEquiv q m).surjective j with ⟨x, rfl⟩
    cases x with
    | inl u =>
      refine ⟨fractalRowEquiv q m (⟨0, hq⟩, ⟨0, pow_pos hq m⟩), ?_⟩
      rw [mem_colSupp_iff, fractalMatrix_succ_inl]; simp
    | inr pC =>
      rcases pC with ⟨b, j'⟩
      obtain ⟨i', hi'⟩ := (isAPrimitiveMatrix_iff _).mp ih j'; rw [mem_colSupp_iff] at hi'
      refine ⟨fractalRowEquiv q m (b, i'), ?_⟩
      rw [mem_colSupp_iff, fractalMatrix_succ_inr_same]; exact hi'

/-- Inserting columns of only `*` into any equidimension partition matrix (in particular into
`fractalMatrix q m`) produces an equidimension partition matrix of the same codimension in a
larger ambient hypercube. -/
theorem insertStarCols_isEquidimPartitionMatrix {q r n N m : ℕ} (M : StarMatrix q r n)
    (hM : IsEquidimPartitionMatrix M m) (e : Fin n ↪ Fin N) :
    let M' : StarMatrix q r N := fun i j ↦
      if h : ∃ k : Fin n, e k = j then M i (Classical.choose h) else none
    IsEquidimPartitionMatrix M' m := by
  classical
  intro M'
  have hM'_apply : ∀ i k, M' i (e k) = M i k := fun i k ↦ by
    have hex : ∃ k' : Fin n, e k' = e k := ⟨k, rfl⟩
    dsimp only [M']; split_ifs
    exact congrArg (M i) (e.injective (Classical.choose_spec hex))
  have hM'_none : ∀ i j, (∀ k, e k ≠ j) → M' i j = none := fun i j hj ↦ by
    have hnex : ¬ ∃ k : Fin n, e k = j := fun ⟨k, hk⟩ ↦ hj k hk
    simp [M', hnex]
  rw [isEquidimPartitionMatrix_iff] at hM ⊢
  constructor
  · intro v; obtain ⟨i, hi, huniq⟩ := hM.1 (fun k ↦ v (e k))
    refine ⟨i, mem_subcubeFinset_iff.mpr fun j a hja ↦ ?_, fun i' hi' ↦ huniq i' ?_⟩
    · by_cases hj : ∃ k, e k = j
      · rcases hj with ⟨k, rfl⟩; rw [hM'_apply] at hja
        exact eq_of_mem_subcubeFinset_of_eq_some hi hja
      · push Not at hj; rw [hM'_none i j hj] at hja; cases hja
    · change (fun k ↦ v (e k)) ∈ subcubeFinset (M i')
      rw [mem_subcubeFinset_iff]; intro k a hka
      exact eq_of_mem_subcubeFinset_of_eq_some hi' (by rw [hM'_apply]; exact hka)
  · intro i; rw [← hM.2 i, fixedCount_def, fixedCount_def]
    refine (Finset.card_bij (s := Finset.univ.filter fun k : Fin n ↦ (M i k).isSome)
      (t := Finset.univ.filter fun j : Fin N ↦ (M' i j).isSome)
      (fun k _ ↦ e k) ?_ ?_ ?_).symm
    · intro k hk; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢; rwa [hM'_apply]
    · intro k₁ _ k₂ _ h; exact e.injective h
    · intro j hj; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      by_cases hex : ∃ k : Fin n, e k = j
      · rcases hex with ⟨k, rfl⟩; rw [hM'_apply] at hj; exact ⟨k, by simp [hj], rfl⟩
      · push Not at hex; rw [hM'_none i j hex] at hj; simp at hj

end FractalProperties

/-! ### General Fractal Matrices and Symmetries (Remarks 1 & 2) -/

section IsFractalMatrix

/-- A star matrix `M` of size `r × n` over $\mathbf{Z}_q$ is *fractal* if it is obtained from
`fractalMatrix q m` (for some `m`) by a permutation of rows and columns (equivalently, via
bijections `Fin r ≃ Fin (q ^ m)` and `Fin n ≃ Fin (geomSum q m)`). -/
def IsFractalMatrix {q r n : ℕ} (M : StarMatrix q r n) : Prop :=
  ∃ m : ℕ, ∃ (eR : Fin r ≃ Fin (q ^ m)) (eC : Fin n ≃ Fin (geomSum q m)),
    ∀ i j, M i j = fractalMatrix q m (eR i) (eC j)

lemma isFractalMatrix_def {q r n : ℕ} (M : StarMatrix q r n) :
    IsFractalMatrix M = (∃ m : ℕ, ∃ (eR : Fin r ≃ Fin (q ^ m)) (eC : Fin n ≃ Fin (geomSum q m)),
      ∀ i j, M i j = fractalMatrix q m (eR i) (eC j)) := rfl

lemma isFractalMatrix_iff {q r n : ℕ} (M : StarMatrix q r n) :
    IsFractalMatrix M ↔ ∃ m : ℕ, ∃ (eR : Fin r ≃ Fin (q ^ m)) (eC : Fin n ≃ Fin (geomSum q m)),
      ∀ i j, M i j = fractalMatrix q m (eR i) (eC j) := Iff.rfl

lemma fractalMatrix_isFractalMatrix (q m : ℕ) : IsFractalMatrix (fractalMatrix q m) :=
  ⟨m, Equiv.refl _, Equiv.refl _, fun _ _ ↦ rfl⟩

/-- Permuting the rows of a star matrix preserves the unordered set of subcubes `rowSet M` and
preserves fractality. -/
theorem remark_on_permut_of_rows {q r n : ℕ} (M : StarMatrix q r n) (σ : Equiv.Perm (Fin r)) :
    rowSet (M ∘ σ) = rowSet M :=
  rowSet_comp_perm M σ

/-- Permuting the rows of a fractal star matrix yields another fractal star matrix. -/
lemma isFractalMatrix_comp_rowPerm {q r n : ℕ} {M : StarMatrix q r n} (hM : IsFractalMatrix M)
    (σ : Equiv.Perm (Fin r)) : IsFractalMatrix (M ∘ σ) := by
  rcases hM with ⟨m, eR, eC, h⟩; exact ⟨m, σ.trans eR, eC, fun i j ↦ h (σ i) j⟩

/-- Permuting the columns of a fractal star matrix yields another fractal star matrix. -/
lemma isFractalMatrix_relabelCols {q r n : ℕ} {M : StarMatrix q r n} (hM : IsFractalMatrix M)
    (τ : Equiv.Perm (Fin n)) : IsFractalMatrix (fun i j ↦ M i (τ j)) := by
  rcases hM with ⟨m, eR, eC, h⟩; exact ⟨m, eR, τ.trans eC, fun i j ↦ h i (τ j)⟩

lemma IsFractalMatrix.isEquidimPartitionMatrix {q r n : ℕ} {M : StarMatrix q r n}
    (hM : IsFractalMatrix M) : ∃ m : ℕ, r = q ^ m ∧ n = geomSum q m ∧
      IsEquidimPartitionMatrix M m := by
  rcases hM with ⟨m, eR, eC, h⟩
  refine ⟨m, by simpa using Fintype.card_congr eR, by simpa using Fintype.card_congr eC, ?_⟩
  have hMEq : M = fun i j ↦ fractalMatrix q m (eR i) (eC j) := funext fun i ↦ funext fun j ↦ h i j
  rw [hMEq]
  have hBase := fractalMatrix_isEquidimPartitionMatrix q m
  rw [isEquidimPartitionMatrix_iff] at hBase ⊢
  constructor
  · intro v; obtain ⟨i', hi', huniq⟩ := hBase.1 (v ∘ eC.symm)
    refine ⟨eR.symm i', ?_, fun i hi ↦ ?_⟩
    · change v ∈ subcubeFinset (fun j ↦ fractalMatrix q m (eR (eR.symm i')) (eC j))
      rw [mem_subcubeFinset_iff]; intro j a hja; simp only [Equiv.apply_symm_apply] at hja
      have h1 := eq_of_mem_subcubeFinset_of_eq_some hi' hja
      simpa using h1
    · have hi'' : (v ∘ eC.symm) ∈ subcubeFinset (fractalMatrix q m (eR i)) := by
        rw [mem_subcubeFinset_iff]; intro j a hja
        exact eq_of_mem_subcubeFinset_of_eq_some hi (by simp [hja])
      exact (eR.eq_symm_apply).mpr (huniq (eR i) hi'')
  · intro i
    change fixedCount (fractalMatrix q m (eR i) ∘ eC) = m
    rw [fixedCount_comp_equiv (fractalMatrix q m (eR i)) eC, hBase.2 (eR i)]

lemma IsFractalMatrix.isAPrimitiveMatrix {q r n : ℕ} (hq : 1 ≤ q) {M : StarMatrix q r n}
    (hM : IsFractalMatrix M) : IsAPrimitiveMatrix M := by
  rcases hM with ⟨m, eR, eC, h⟩; rw [isAPrimitiveMatrix_iff]; intro j
  obtain ⟨i', hi'⟩ := (isAPrimitiveMatrix_iff _).mp (fractalMatrix_isAPrimitiveMatrix hq m) (eC j)
  rw [mem_colSupp_iff] at hi'; refine ⟨eR.symm i', ?_⟩
  rw [mem_colSupp_iff, h, Equiv.apply_symm_apply]; exact hi'

private lemma fractalMatrix_map_col0 (q m : ℕ) (π : Equiv.Perm (Fin q)) :
    ∃ (σ : Equiv.Perm (Fin (q ^ (m + 1)))) (τ : Equiv.Perm (Fin (geomSum q (m + 1)))),
      ∀ i j,
        (if (fractalColEquiv q m).symm j = Sum.inl () then (fractalMatrix q (m + 1) i j).map π
          else fractalMatrix q (m + 1) i j) =
          fractalMatrix q (m + 1) (σ i) (τ j) := by
  let σ : Equiv.Perm (Fin (q ^ (m + 1))) := (fractalRowEquiv q m).symm.trans
    ((Equiv.prodCongr π (Equiv.refl (Fin (q ^ m)))).trans (fractalRowEquiv q m))
  let τ : Equiv.Perm (Fin (geomSum q (m + 1))) := (fractalColEquiv q m).symm.trans
    ((Equiv.sumCongr (Equiv.refl Unit)
      (Equiv.prodCongr π (Equiv.refl (Fin (geomSum q m))))).trans (fractalColEquiv q m))
  refine ⟨σ, τ, fun i j ↦ ?_⟩
  rcases (fractalRowEquiv q m).surjective i with ⟨⟨a, i'⟩, rfl⟩
  rcases (fractalColEquiv q m).surjective j with ⟨x, rfl⟩
  cases x with
  | inl u => have hu : u = () := Subsingleton.elim u (); subst hu; simp [σ, τ]
  | inr pC =>
    rcases pC with ⟨b, j'⟩
    have hne : Sum.inr (b, j') ≠ (Sum.inl () : Unit ⊕ (Fin q × Fin (geomSum q m))) := by simp
    simp only [Equiv.symm_apply_apply, hne, ↓reduceIte]
    have hσ : σ (fractalRowEquiv q m (a, i')) = fractalRowEquiv q m (π a, i') := by simp [σ]
    have hτ : τ (fractalColEquiv q m (Sum.inr (b, j'))) =
        fractalColEquiv q m (Sum.inr (π b, j')) := by simp [τ]
    rw [hσ, hτ, fractalMatrix_succ_inr, fractalMatrix_succ_inr]
    by_cases hba : b = a
    · subst hba; simp
    · have hpba : π b ≠ π a := fun h ↦ hba (π.injective h)
      simp [hba, hpba]

private lemma fractalMatrix_map_col (q m : ℕ) (j : Fin (geomSum q m))
    (π : Equiv.Perm (Fin q)) :
    IsFractalMatrix (fun i k ↦ if k = j then (fractalMatrix q m i k).map π
      else fractalMatrix q m i k) := by
  induction m with
  | zero => exact Fin.elim0 (Fin.cast (geomSum_zero q) j)
  | succ m ih =>
    rcases (fractalColEquiv q m).surjective j with ⟨x, rfl⟩
    cases x with
    | inl u =>
      have hu : u = () := Subsingleton.elim u (); subst hu
      obtain ⟨σ, τ, hEq⟩ := fractalMatrix_map_col0 q m π
      refine ⟨m + 1, σ, τ, fun i k ↦ ?_⟩; rw [← hEq i k]
      by_cases hk : k = fractalColEquiv q m (Sum.inl ())
      · subst hk; simp
      · have hne : (fractalColEquiv q m).symm k ≠ Sum.inl () := fun h ↦ hk (by
          rw [← h, Equiv.apply_symm_apply])
        simp [hk, hne]
    | inr pC =>
      rcases pC with ⟨c, j'⟩
      obtain ⟨m', eR', eC', hSub⟩ := ih j'
      have hm' : m' = m := by
        have hcard : q ^ m' = q ^ m := by simpa using Fintype.card_congr eR'.symm
        by_cases hq : q ≤ 1
        · interval_cases q
          · exact Fin.elim0 c
          · simpa [geomSum_def] using (by simpa using Fintype.card_congr eC'.symm :
              geomSum 1 m' = geomSum 1 m)
        · exact Nat.pow_right_injective (by omega) hcard
      let eRm : Fin (q ^ m) ≃ Fin (q ^ m) := eR'.trans (finCongr (congrArg (q ^ ·) hm'))
      let eCm : Fin (geomSum q m) ≃ Fin (geomSum q m) :=
        eC'.trans (finCongr (congrArg (geomSum q) hm'))
      have hSubm : ∀ i' k', (if k' = j' then (fractalMatrix q m i' k').map π
          else fractalMatrix q m i' k') = fractalMatrix q m (eRm i') (eCm k') := fun i' k' ↦ by
        have h := hSub i' k'
        change (if k' = j' then (fractalMatrix q m i' k').map π
          else fractalMatrix q m i' k') = _ at h
        rw [h]; subst hm'; rfl
      let σ0 : Equiv.Perm (Fin q × Fin (q ^ m)) :=
        { toFun := fun ⟨a, i'⟩ ↦ if a = c then (c, eRm i') else (a, i')
          invFun := fun ⟨a, i'⟩ ↦ if a = c then (c, eRm.symm i') else (a, i')
          left_inv := fun ⟨a, _⟩ ↦ by by_cases ha : a = c <;> simp [ha]
          right_inv := fun ⟨a, _⟩ ↦ by by_cases ha : a = c <;> simp [ha] }
      let τ0 : Equiv.Perm (Unit ⊕ (Fin q × Fin (geomSum q m))) :=
        { toFun := fun y ↦ match y with
            | Sum.inl u => Sum.inl u
            | Sum.inr (b, k') => Sum.inr (if b = c then (c, eCm k') else (b, k'))
          invFun := fun y ↦ match y with
            | Sum.inl u => Sum.inl u
            | Sum.inr (b, k') => Sum.inr (if b = c then (c, eCm.symm k') else (b, k'))
          left_inv := fun y ↦ by cases y with
            | inl _ => rfl | inr p => rcases p with ⟨b, k'⟩; by_cases hb : b = c <;> simp [hb]
          right_inv := fun y ↦ by cases y with
            | inl _ => rfl | inr p => rcases p with ⟨b, k'⟩; by_cases hb : b = c <;> simp [hb] }
      let σ := (fractalRowEquiv q m).symm.trans (σ0.trans (fractalRowEquiv q m))
      let τ := (fractalColEquiv q m).symm.trans (τ0.trans (fractalColEquiv q m))
      refine ⟨m + 1, σ, τ, fun i k ↦ ?_⟩
      rcases (fractalRowEquiv q m).surjective i with ⟨⟨a, i'⟩, rfl⟩
      rcases (fractalColEquiv q m).surjective k with ⟨y, rfl⟩
      have hσ_c : a = c → σ (fractalRowEquiv q m (a, i')) = fractalRowEquiv q m (c, eRm i') := by
        intro ha; subst ha; simp [σ, σ0]
      have hσ_ne : a ≠ c → σ (fractalRowEquiv q m (a, i')) = fractalRowEquiv q m (a, i') := by
        intro ha; simp [σ, σ0, ha]
      cases y with
      | inl u =>
        have hne : fractalColEquiv q m (Sum.inl u) ≠ fractalColEquiv q m (Sum.inr (c, j')) := by
          intro h; have := (fractalColEquiv q m).injective h; simp at this
        have hτ : τ (fractalColEquiv q m (Sum.inl u)) = fractalColEquiv q m (Sum.inl u) := by
          simp [τ, τ0]
        dsimp only; rw [ite_eq_right hne, hτ]
        by_cases ha : a = c
        · subst ha; rw [hσ_c rfl]; simp
        · rw [hσ_ne ha]
      | inr pK =>
        rcases pK with ⟨b, k'⟩
        by_cases hb : b = c
        · subst hb
          have hτ : τ (fractalColEquiv q m (Sum.inr (b, k'))) =
              fractalColEquiv q m (Sum.inr (b, eCm k')) := by simp [τ, τ0]
          dsimp only; rw [hτ]
          by_cases ha : a = b
          · subst ha; rw [hσ_c rfl, fractalMatrix_succ_inr_same]
            by_cases hk : k' = j'
            · subst hk; rw [ite_eq_left rfl, fractalMatrix_succ_inr_same]
              have h1 := hSubm i' k'; rwa [ite_eq_left rfl] at h1
            · have hne : fractalColEquiv q m (Sum.inr (a, k')) ≠
                  fractalColEquiv q m (Sum.inr (a, j')) := fun h ↦ by
                have := (fractalColEquiv q m).injective h
                simp only [Sum.inr.injEq, Prod.mk.injEq, true_and] at this; exact hk this
              rw [ite_eq_right hne, fractalMatrix_succ_inr_same]
              have h1 := hSubm i' k'; rwa [ite_eq_right hk] at h1
          · rw [hσ_ne ha]
            have hba : b ≠ a := fun h ↦ ha h.symm
            by_cases hk : fractalColEquiv q m (Sum.inr (b, k')) =
                fractalColEquiv q m (Sum.inr (b, j'))
            · rw [ite_eq_left hk, fractalMatrix_succ_inr_ne q m hba,
                fractalMatrix_succ_inr_ne q m hba]; rfl
            · rw [ite_eq_right hk, fractalMatrix_succ_inr_ne q m hba,
                fractalMatrix_succ_inr_ne q m hba]
        · have hne : fractalColEquiv q m (Sum.inr (b, k')) ≠
              fractalColEquiv q m (Sum.inr (c, j')) := fun h ↦ by
            have := (fractalColEquiv q m).injective h
            simp only [Sum.inr.injEq, Prod.mk.injEq] at this; exact hb this.1
          have hτ : τ (fractalColEquiv q m (Sum.inr (b, k'))) =
              fractalColEquiv q m (Sum.inr (b, k')) := by simp [τ, τ0, hb]
          dsimp only; rw [ite_eq_right hne, hτ]
          by_cases ha : a = c
          · subst ha; rw [hσ_c rfl, fractalMatrix_succ_inr_ne q m hb,
              fractalMatrix_succ_inr_ne q m hb]
          · rw [hσ_ne ha]

/-- Replacing all numerical entries in any column `j` of a fractal star matrix `M` by a
permutation `π : Equiv.Perm (Fin q)` yields another fractal matrix (hence requires no change to the
permutation-based definition `IsFractalMatrix`). -/
theorem isFractalMatrix_map_col {q r n : ℕ} {M : StarMatrix q r n} (hM : IsFractalMatrix M)
    (j : Fin n) (π : Equiv.Perm (Fin q)) :
    IsFractalMatrix (fun i k ↦ if k = j then (M i k).map π else M i k) := by
  rcases hM with ⟨m, eR, eC, h⟩
  obtain ⟨m', eR', eC', hSub⟩ := fractalMatrix_map_col q m (eC j) π
  refine ⟨m', eR.trans eR', eC.trans eC', fun i k ↦ ?_⟩
  by_cases hk : k = j
  · subst hk; dsimp only; rw [ite_eq_left rfl, h i k]
    have h1 := hSub (eR i) (eC k)
    change (if eC k = eC k then (fractalMatrix q m (eR i) (eC k)).map π else _) = _ at h1
    rwa [ite_eq_left rfl] at h1
  · dsimp only; rw [ite_eq_right hk, h i k]
    have hne : eC k ≠ eC j := fun heq ↦ hk (eC.injective heq)
    have h1 := hSub (eR i) (eC k)
    change (if eC k = eC j then (fractalMatrix q m (eR i) (eC k)).map π else _) = _ at h1
    rwa [ite_eq_right hne] at h1

end IsFractalMatrix

/-! ### Exact Count of Fractal Partitions (Property 4) -/

section FractalPartitionCount

lemma colSize_fractalMatrix_succ_inl {q m : ℕ} :
    colSize (fractalMatrix q (m + 1)) (fractalColEquiv q m (Sum.inl ())) = q ^ (m + 1) := by
  rw [colSize_def]
  have hall :
      colSupp (fractalMatrix q (m + 1)) (fractalColEquiv q m (Sum.inl ())) = Finset.univ := by
    ext i; simp only [mem_colSupp_iff, Finset.mem_univ, iff_true]
    rcases (fractalRowEquiv q m).surjective i with ⟨⟨a, i'⟩, rfl⟩; simp
  rw [hall, Finset.card_univ, Fintype.card_fin]

lemma colSize_fractalMatrix_succ_inr_le {q m : ℕ} (b : Fin q) (j' : Fin (geomSum q m)) :
    colSize (fractalMatrix q (m + 1)) (fractalColEquiv q m (Sum.inr (b, j'))) ≤ q ^ m := by
  rw [colSize_def]
  have hsub : colSupp (fractalMatrix q (m + 1)) (fractalColEquiv q m (Sum.inr (b, j'))) ⊆
      Finset.univ.image (fun i' : Fin (q ^ m) ↦ fractalRowEquiv q m (b, i')) := by
    intro i hi; rw [mem_colSupp_iff] at hi
    rcases (fractalRowEquiv q m).surjective i with ⟨⟨a, i'⟩, rfl⟩
    by_cases hba : b = a
    · subst hba; exact Finset.mem_image.mpr ⟨i', Finset.mem_univ _, rfl⟩
    · rw [fractalMatrix_succ_inr_ne q m hba] at hi; simp at hi
  calc (colSupp (fractalMatrix q (m + 1)) (fractalColEquiv q m (Sum.inr (b, j')))).card
        ≤ (Finset.univ.image (fun i' : Fin (q ^ m) ↦ fractalRowEquiv q m (b, i'))).card :=
      Finset.card_le_card hsub
    _ ≤ (Finset.univ : Finset (Fin (q ^ m))).card := Finset.card_image_le
    _ = q ^ m := by simp

private lemma exists_forall_mem_rowSet_eq_iff {q r n : ℕ} (hq : 2 ≤ q)
    {M : StarMatrix q r n} (j : Fin n) :
    (∀ S ∈ rowSet M, ∃ a : Fin q, ∀ v ∈ S, v j = a) ↔ colSize M j = r := by
  constructor
  · intro hall; rw [colSize_def]
    have hEq : colSupp M j = Finset.univ := by
      ext i; simp only [mem_colSupp_iff, Finset.mem_univ, iff_true]
      obtain ⟨a, ha⟩ := hall (subcubeFinset (M i)) (mem_rowSet_iff.mpr ⟨i, rfl⟩)
      exact (exists_forall_mem_subcubeFinset_eq_iff hq (M i) j).mp ⟨a, ha⟩
    rw [hEq, Finset.card_univ, Fintype.card_fin]
  · intro hcard S hS; rw [mem_rowSet_iff] at hS; rcases hS with ⟨i, rfl⟩
    have hsupp : colSupp M j = Finset.univ := Finset.eq_univ_of_card (colSupp M j) <| by
      rw [colSize_def] at hcard; simpa [Fintype.card_fin] using hcard
    have hi : i ∈ colSupp M j := hsupp ▸ Finset.mem_univ i; rw [mem_colSupp_iff] at hi
    exact (exists_forall_mem_subcubeFinset_eq_iff hq (M i) j).mpr hi

private lemma colSize_relabelCols {q r n : ℕ} (M : StarMatrix q r n) (τ : Equiv.Perm (Fin n))
    (j : Fin n) : colSize (fun i k ↦ M i (τ k)) j = colSize M (τ j) := by
  rw [colSize_def, colSize_def]; congr 1

private lemma rowSet_stripe_iff {q m : ℕ} (hq : 2 ≤ q) (τ : Equiv.Perm (Fin (geomSum q (m + 1))))
    (j₀ : Fin (geomSum q (m + 1))) (hj₀ : τ j₀ = fractalColEquiv q m (Sum.inl ()))
    (a : Fin q) (k : Fin (geomSum q (m + 1))) :
    (∃ S ∈ rowSet (fun i j ↦ fractalMatrix q (m + 1) i (τ j)),
      (∀ v ∈ S, v j₀ = a) ∧ ∃ x : Fin q, ∀ v ∈ S, v k = x) ↔
    (τ k = fractalColEquiv q m (Sum.inl ()) ∨
      ∃ j' : Fin (geomSum q m), τ k = fractalColEquiv q m (Sum.inr (a, j'))) := by
  constructor
  · rintro ⟨S, hS, hSa, x, hSx⟩; rw [mem_rowSet_iff] at hS; rcases hS with ⟨i, rfl⟩
    rcases (fractalRowEquiv q m).surjective i with ⟨⟨b, i'⟩, rfl⟩
    have hba : b = a := by
      obtain ⟨v, hv⟩ := nonempty_subcubeFinset (by omega : 1 ≤ q)
        (fun j ↦ fractalMatrix q (m + 1) (fractalRowEquiv q m (b, i')) (τ j))
      have h1 := eq_of_mem_subcubeFinset_of_eq_some hv (by simp [hj₀] :
        fractalMatrix q (m + 1) (fractalRowEquiv q m (b, i')) (τ j₀) = some b)
      exact h1.symm.trans (hSa v hv)
    subst hba
    have hsome := (exists_forall_mem_subcubeFinset_eq_iff hq
      (fun j ↦ fractalMatrix q (m + 1) (fractalRowEquiv q m (b, i')) (τ j)) k).mp ⟨x, hSx⟩
    rcases (fractalColEquiv q m).surjective (τ k) with ⟨y, hy⟩
    cases y with
    | inl u => have hu : u = () := Subsingleton.elim u (); subst hu; left; exact hy.symm
    | inr pC =>
      rcases pC with ⟨c, j'⟩; by_cases hcb : c = b
      · subst hcb; right; exact ⟨j', hy.symm⟩
      · rw [← hy, fractalMatrix_succ_inr_ne q m hcb] at hsome; simp at hsome
  · rintro (h | ⟨j', hj'⟩)
    · let r0 : Fin (q ^ (m + 1)) := fractalRowEquiv q m (a, ⟨0, pow_pos (by omega) m⟩)
      refine ⟨subcubeFinset (fun j ↦ fractalMatrix q (m + 1) r0 (τ j)),
        mem_rowSet_iff.mpr ⟨r0, rfl⟩, ?_, a, ?_⟩
      · intro v hv; exact eq_of_mem_subcubeFinset_of_eq_some hv (by
          rw [hj₀]; exact fractalMatrix_succ_inl q m a _ ())
      · intro v hv; exact eq_of_mem_subcubeFinset_of_eq_some hv (by
          rw [h]; exact fractalMatrix_succ_inl q m a _ ())
    · obtain ⟨i', hi'⟩ := (isAPrimitiveMatrix_iff _).mp
        (fractalMatrix_isAPrimitiveMatrix (by omega : 1 ≤ q) m) j'
      rw [mem_colSupp_iff] at hi'
      cases hval : fractalMatrix q m i' j' with
      | none => simp [hval] at hi'
      | some x =>
        let r0 : Fin (q ^ (m + 1)) := fractalRowEquiv q m (a, i')
        refine ⟨subcubeFinset (fun j ↦ fractalMatrix q (m + 1) r0 (τ j)),
          mem_rowSet_iff.mpr ⟨r0, rfl⟩, ?_, x, ?_⟩
        · intro v hv; exact eq_of_mem_subcubeFinset_of_eq_some hv (by
            rw [hj₀]; exact fractalMatrix_succ_inl q m a i' ())
        · intro v hv; exact eq_of_mem_subcubeFinset_of_eq_some hv (by
            rw [hj', fractalMatrix_succ_inr_same, hval])

private lemma rowSet_relabelCols_injective_aux {q : ℕ} (hq : 2 ≤ q) :
    ∀ (m : ℕ) (τ₁ τ₂ : Equiv.Perm (Fin (geomSum q m))),
      rowSet (fun i j ↦ fractalMatrix q m i (τ₁ j)) =
        rowSet (fun i j ↦ fractalMatrix q m i (τ₂ j)) → τ₁ = τ₂ := by
  intro m; induction m with
  | zero => intro τ₁ τ₂ _; ext j; exact Fin.elim0 (Fin.cast (geomSum_zero q) j)
  | succ m ih =>
    intro τ₁ τ₂ hrow
    let col0 := fractalColEquiv q m (Sum.inl ())
    let j₀₁ : Fin (geomSum q (m + 1)) := τ₁.symm col0
    have hτ₁_j₀₁ : τ₁ j₀₁ = col0 := Equiv.apply_symm_apply τ₁ col0
    have hcol₁ : colSize (fun i j ↦ fractalMatrix q (m + 1) i (τ₁ j)) j₀₁ = q ^ (m + 1) := by
      rw [colSize_relabelCols, hτ₁_j₀₁]; exact colSize_fractalMatrix_succ_inl
    have hcol₂ : colSize (fun i j ↦ fractalMatrix q (m + 1) i (τ₂ j)) j₀₁ = q ^ (m + 1) := by
      rw [← exists_forall_mem_rowSet_eq_iff hq j₀₁, ← hrow,
        exists_forall_mem_rowSet_eq_iff hq j₀₁]; exact hcol₁
    have hτ₂_j₀₁ : τ₂ j₀₁ = col0 := by
      rcases (fractalColEquiv q m).surjective (τ₂ j₀₁) with ⟨x, hx⟩
      cases x with
      | inl u => have hu : u = () := Subsingleton.elim u (); subst hu; exact hx.symm
      | inr pC =>
        rcases pC with ⟨b, j'⟩; rw [colSize_relabelCols, ← hx] at hcol₂
        have hle := colSize_fractalMatrix_succ_inr_le b j'
        have hpow : q ^ m < q ^ (m + 1) := by
          rw [pow_succ']; have := pow_pos (by omega : 0 < q) m; nlinarith
        omega
    have hstripe_bij : ∀ (a : Fin q) (j' : Fin (geomSum q m)),
        ∃ j'' : Fin (geomSum q m),
          τ₂ (τ₁.symm (fractalColEquiv q m (Sum.inr (a, j')))) =
            fractalColEquiv q m (Sum.inr (a, j'')) := fun a j' ↦ by
      let k := τ₁.symm (fractalColEquiv q m (Sum.inr (a, j')))
      have h1 := (rowSet_stripe_iff hq τ₁ j₀₁ hτ₁_j₀₁ a k).mpr (Or.inr ⟨j', by simp [k]⟩)
      rw [hrow] at h1
      rcases (rowSet_stripe_iff hq τ₂ j₀₁ hτ₂_j₀₁ a k).mp h1 with hcol | hsub
      · exfalso; have hk0 : k = j₀₁ := τ₂.injective (by rw [hcol, hτ₂_j₀₁])
        have hτ1k := congrArg τ₁ hk0; simp only [k, hτ₁_j₀₁, Equiv.apply_symm_apply] at hτ1k
        have := (fractalColEquiv q m).injective hτ1k; simp at this
      · exact hsub
    have hperm_a : ∀ a : Fin q, ∃ πa : Equiv.Perm (Fin (geomSum q m)),
        ∀ j', τ₂ (τ₁.symm (fractalColEquiv q m (Sum.inr (a, j')))) =
          fractalColEquiv q m (Sum.inr (a, πa j')) := fun a ↦ by
      choose f hf using hstripe_bij a
      have hf_inj : Function.Injective f := fun j₁ j₂ heq ↦ by
        have h1 : τ₂ (τ₁.symm (fractalColEquiv q m (Sum.inr (a, j₁)))) =
            τ₂ (τ₁.symm (fractalColEquiv q m (Sum.inr (a, j₂)))) := by rw [hf j₁, hf j₂, heq]
        simpa using (fractalColEquiv q m).injective (τ₁.symm.injective (τ₂.injective h1))
      exact ⟨Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hf_inj, rfl⟩),
        hf⟩
    choose πa hπa using hperm_a
    have hsub_mem : ∀ (a : Fin q) (i' : Fin (q ^ m)) (w : Fin (geomSum q m) → Fin q),
        let v : Fin (geomSum q (m + 1)) → Fin q := fun k ↦
          match (fractalColEquiv q m).symm (τ₁ k) with
          | Sum.inl _ => a | Sum.inr pC => if pC.1 = a then w pC.2 else a
        (v ∈ subcubeFinset (fun j ↦ fractalMatrix q (m + 1) (fractalRowEquiv q m (a, i')) (τ₁ j)) ↔
          w ∈ subcubeFinset (fractalMatrix q m i')) ∧
        (∀ i'' : Fin (q ^ m),
          v ∈ subcubeFinset (fun j ↦
            fractalMatrix q (m + 1) (fractalRowEquiv q m (a, i'')) (τ₂ j)) ↔
          w ∈ subcubeFinset (fun j' ↦ fractalMatrix q m i'' (πa a j'))) := by
      intro a i' w v
      refine ⟨?_, fun i'' ↦ ?_⟩
      · simp only [mem_subcubeFinset_iff]
        refine ⟨fun hv j' c hc ↦ ?_, fun hw k c hc ↦ ?_⟩
        · simpa [v] using hv (τ₁.symm (fractalColEquiv q m (Sum.inr (a, j')))) c (by simp [hc])
        · rcases (fractalColEquiv q m).surjective (τ₁ k) with ⟨y, hy⟩; rw [← hy] at hc
          cases y with
          | inl u =>
            have hu : u = () := Subsingleton.elim u (); subst hu
            rw [fractalMatrix_succ_inl] at hc; cases hc; simp [v, ← hy]
          | inr pC =>
            rcases pC with ⟨c', j'⟩; by_cases hcb : c' = a
            · subst hcb; rw [fractalMatrix_succ_inr_same] at hc; simpa [v, ← hy] using hw j' c hc
            · rw [fractalMatrix_succ_inr_ne q m hcb] at hc; cases hc
      · simp only [mem_subcubeFinset_iff]
        refine ⟨fun hv j' c hc ↦ ?_, fun hw k c hc ↦ ?_⟩
        · simpa [v] using hv (τ₁.symm (fractalColEquiv q m (Sum.inr (a, j')))) c (by
            rw [hπa a j', fractalMatrix_succ_inr_same]; exact hc)
        · have h2 := (rowSet_stripe_iff hq τ₂ j₀₁ hτ₂_j₀₁ a k).mp
            ⟨_, mem_rowSet_iff.mpr ⟨_, rfl⟩, fun u hu ↦ eq_of_mem_subcubeFinset_of_eq_some hu (by
              simp [hτ₂_j₀₁, col0]), c, fun u hu ↦ eq_of_mem_subcubeFinset_of_eq_some hu hc⟩
          rcases h2 with hcol | ⟨j'', hj''⟩
          · have hk0 : k = j₀₁ := τ₂.injective (by rw [hcol, hτ₂_j₀₁]); subst hk0
            have hc' : fractalMatrix q (m + 1) (fractalRowEquiv q m (a, i'')) col0 = some c := by
              rw [← hτ₂_j₀₁]; exact hc
            rw [show col0 = fractalColEquiv q m (Sum.inl ()) from rfl,
              fractalMatrix_succ_inl] at hc'
            cases hc'; simp [v, j₀₁, hτ₁_j₀₁, col0]
          · have hk_eq : k = τ₁.symm (fractalColEquiv q m (Sum.inr (a, (πa a).symm j''))) :=
              τ₂.injective (by rw [hj'', hπa a ((πa a).symm j''), Equiv.apply_symm_apply])
            have hc' : fractalMatrix q m i'' ((πa a) ((πa a).symm j'')) = some c := by
              have h1 : fractalMatrix q (m + 1) (fractalRowEquiv q m (a, i''))
                  (τ₂ (τ₁.symm (fractalColEquiv q m (Sum.inr (a, (πa a).symm j''))))) = some c := by
                rw [← hk_eq]; exact hc
              rwa [hπa a ((πa a).symm j''), Equiv.apply_symm_apply, fractalMatrix_succ_inr_same,
                ← Equiv.apply_symm_apply (πa a) j''] at h1
            have h1 := hw ((πa a).symm j'') c
            rw [Equiv.apply_symm_apply] at hc' h1
            simpa [v, hk_eq] using h1 hc'
    have hmatch : ∀ {σA σB : Equiv.Perm (Fin (geomSum q (m + 1)))}
        (hσA : σA j₀₁ = col0) (hσB : σB j₀₁ = col0)
        (hR_eq : rowSet (fun i j ↦ fractalMatrix q (m + 1) i (σA j)) =
          rowSet (fun i j ↦ fractalMatrix q (m + 1) i (σB j)))
        (a : Fin q) (iA : Fin (q ^ m)),
        ∃ iB : Fin (q ^ m),
          subcubeFinset (fun j ↦ fractalMatrix q (m + 1) (fractalRowEquiv q m (a, iA)) (σA j)) =
          subcubeFinset (fun j ↦ fractalMatrix q (m + 1) (fractalRowEquiv q m (a, iB)) (σB j)) := by
      intro σA σB hσA hσB hR_eq a iA
      have hS : subcubeFinset (fun j ↦ fractalMatrix q (m + 1) (fractalRowEquiv q m (a, iA))
          (σA j)) ∈ rowSet (fun i j ↦ fractalMatrix q (m + 1) i (σB j)) := by
        rw [← hR_eq]; exact mem_rowSet_iff.mpr ⟨fractalRowEquiv q m (a, iA), rfl⟩
      rcases mem_rowSet_iff.mp hS with ⟨i₂, hi₂⟩
      rcases (fractalRowEquiv q m).surjective i₂ with ⟨⟨b, iB⟩, rfl⟩
      have hba : b = a := by
        obtain ⟨v, hv⟩ := nonempty_subcubeFinset (by omega : 1 ≤ q)
          (fun j ↦ fractalMatrix q (m + 1) (fractalRowEquiv q m (b, iB)) (σB j))
        have h1 := eq_of_mem_subcubeFinset_of_eq_some hv (by rw [hσB, fractalMatrix_succ_inl])
        rw [hi₂] at hv
        have h2 := eq_of_mem_subcubeFinset_of_eq_some hv (by rw [hσA, fractalMatrix_succ_inl])
        exact h1.symm.trans h2
      subst hba; exact ⟨iB, hi₂.symm⟩
    have hπa_eq : ∀ a : Fin q, πa a = Equiv.refl (Fin (geomSum q m)) := fun a ↦ by
      refine (ih (Equiv.refl _) (πa a) ?_).symm
      ext S'; simp only [mem_rowSet_iff, Equiv.refl_apply]
      constructor
      · rintro ⟨i', rfl⟩
        obtain ⟨i'', hi''⟩ := hmatch hτ₁_j₀₁ hτ₂_j₀₁ hrow a i'
        refine ⟨i'', ?_⟩; ext w; obtain ⟨hL, hR⟩ := hsub_mem a i' w; rw [← hR i'', ← hi'', hL]
      · rintro ⟨i'', rfl⟩
        obtain ⟨i', hi'⟩ := hmatch hτ₂_j₀₁ hτ₁_j₀₁ hrow.symm a i''
        refine ⟨i', ?_⟩; ext w; obtain ⟨hL, hR⟩ := hsub_mem a i' w; rw [← hR i'', hi', hL]
    ext k
    rcases (fractalColEquiv q m).surjective (τ₁ k) with ⟨y, hy⟩
    have hk : k = τ₁.symm (fractalColEquiv q m y) := by rw [hy, Equiv.symm_apply_apply]
    cases y with
    | inl u =>
      have hu : u = () := Subsingleton.elim u (); subst hu
      have hk0 : k = j₀₁ := hk; rw [hk0, hτ₁_j₀₁, hτ₂_j₀₁]
    | inr pC => rcases pC with ⟨a, j'⟩; rw [hk, Equiv.apply_symm_apply, hπa a j', hπa_eq a]; rfl

/-- For $q \ge 2$, the number of distinct unordered partitions of
$\mathbf{Z}_q^{\mathrm{geomSum}\ q\ m}$ defined by fractal matrices with parameters `q` and `m`
is exactly $(\mathrm{geomSum}\ q\ m)! = \left(\frac{q^m - 1}{q - 1}\right)!$. -/
theorem number_of_different_partitions_for_fractal {q : ℕ} (hq : 2 ≤ q) (m : ℕ) :
    (by
      classical
      exact (Finset.univ.filter fun P : Finset (Finset (Fin (geomSum q m) → Fin q)) ↦
        ∃ M : StarMatrix q (q ^ m) (geomSum q m), IsFractalMatrix M ∧ rowSet M = P).card) =
      Nat.factorial (geomSum q m) := by
  classical
  let f : Equiv.Perm (Fin (geomSum q m)) → Finset (Finset (Fin (geomSum q m) → Fin q)) :=
    fun τ ↦ rowSet (fun i j ↦ fractalMatrix q m i (τ j))
  have hf_inj : Function.Injective f := rowSet_relabelCols_injective_aux hq m
  have himg : (Finset.univ.filter fun P : Finset (Finset (Fin (geomSum q m) → Fin q)) ↦
        ∃ M : StarMatrix q (q ^ m) (geomSum q m), IsFractalMatrix M ∧ rowSet M = P) =
      Finset.univ.image f := by
    ext P; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · rintro ⟨M, hM, rfl⟩
      rcases hM with ⟨m', eR, eC, hEq⟩
      have hm' : m' = m :=
        (Nat.pow_right_injective hq (by simpa using Fintype.card_congr eR)).symm
      subst hm'; refine ⟨eC, ?_⟩
      ext S; simp only [f, mem_rowSet_iff]
      constructor
      · rintro ⟨i', rfl⟩; refine ⟨eR.symm i', ?_⟩
        exact congrArg subcubeFinset (funext fun j ↦ by rw [hEq, Equiv.apply_symm_apply])
      · rintro ⟨i, rfl⟩; refine ⟨eR i, ?_⟩
        exact congrArg subcubeFinset (funext fun j ↦ (hEq i j).symm)
    · rintro ⟨τ, rfl⟩
      exact ⟨fun i j ↦ fractalMatrix q m i (τ j),
        isFractalMatrix_relabelCols (fractalMatrix_isFractalMatrix q m) τ, rfl⟩
  rw [himg, Finset.card_image_of_injective _ hf_inj, Finset.card_univ,
    Fintype.card_perm, Fintype.card_fin]

end FractalPartitionCount

end Papers.arxiv_2411_04479
