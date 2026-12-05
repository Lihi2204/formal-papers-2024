module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan Kristian Haugland, "A generalization of
   the hexastix arrangement to higher dimensions", arXiv:2408.07112 (v1),
   https://arxiv.org/abs/2408.07112. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.IsPrimePow
public import Papers.arxiv_2408_07112.DiscreteLogMatrix
public import Papers.arxiv_2408_07112.LineArrangement

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.GroupTheory.SpecificGroups.Cyclic

/-!
# Prime-Power Optimal Anchor Family for Generalized Hexastix Arrangements

Formalization of the explicit prime-power construction of optimal anchor vectors
$u^{(1)}, \dots, u^{(n+1)} \in H_n$ from Section 3 ("A family of optimal solutions") of
Jan Kristian Haugland, *"A generalization of the hexastix arrangement to higher dimensions"*,
`arXiv:2408.07112v1`, verified under standard Lean axioms:

1. **Shifted discrete-logarithm anchors**: `primePowerAnchorFun` and `primePowerAnchor` in $H_n$
   for a finite field $F$ of order $n$ and primitive element $\alpha \in F^{\times}$, satisfying
   zero coordinate sum (`sum_primePowerAnchorFun_eq_zero`), vanishing diagonal entries
   (`primePowerAnchor_diag_eq_zero`), and vanishing last row and column
   (`primePowerAnchor_last_eq_zero`, `coe_primePowerAnchor_last_right`).
2. **Uniformity modulo $1$ and maximal skew-line distance**: for every pair of distinct indices
   $i \neq j$, the off-$\{i, j\}$ differences of $u^{(i)} - u^{(j)}$ are uniformly distributed
   modulo $1$ (`primePowerAnchor_sub_isUniformModOne`,
   `primePowerAnchor_doubleDelete_isUniformModOne`) and achieve the maximal minimal skew-line
   distance $\sqrt{\frac{n(n - 2)}{12(n - 1)}}$ (`primePowerAnchor_permutohedralLatticeDist_eq`,
   `primePowerAnchor_skewLineMinDist_eq`).
3. **Existence for arbitrary prime powers**: `exists_primePowerAnchor_of_isPrimePow` and
   `exists_primePowerAnchor_skewLineMinDist_eq`.

## Main declarations

* `Papers.arxiv_2408_07112.primePowerAnchorFun`,
  `Papers.arxiv_2408_07112.sum_primePowerAnchorFun_eq_zero`,
  `Papers.arxiv_2408_07112.primePowerAnchor`,
  `Papers.arxiv_2408_07112.primePowerAnchor_diag_eq_zero`,
  `Papers.arxiv_2408_07112.primePowerAnchor_last_eq_zero`,
  `Papers.arxiv_2408_07112.coe_primePowerAnchor_last_right`
* `Papers.arxiv_2408_07112.primePowerAnchor_sub_isUniformModOne`,
  `Papers.arxiv_2408_07112.primePowerAnchor_doubleDelete_isUniformModOne`,
  `Papers.arxiv_2408_07112.primePowerAnchor_permutohedralLatticeDist_eq`,
  `Papers.arxiv_2408_07112.primePowerAnchor_skewLineMinDist_eq`
* `Papers.arxiv_2408_07112.exists_primePowerAnchor_of_isPrimePow`,
  `Papers.arxiv_2408_07112.exists_primePowerAnchor_skewLineMinDist_eq`

## Source correspondence

* `main.tex` (`arXiv:2408.07112v1`), Section 3 ("A family of
  optimal solutions"):
  - Explicit anchor formula for $u^{(i)}_j$: `primePowerAnchorFun`,
    `sum_primePowerAnchorFun_eq_zero`, `primePowerAnchor`.
  - Verification of Corollary 2.1.1 for every prime power $n$:
    `primePowerAnchor_sub_isUniformModOne`, `primePowerAnchor_skewLineMinDist_eq`,
    `exists_primePowerAnchor_of_isPrimePow`, `exists_primePowerAnchor_skewLineMinDist_eq`.
-/

public section

namespace Papers.arxiv_2408_07112

open Finset
open scoped EuclideanSpace

/-! ### 1. Explicit optimal anchor vectors in $H_n$ -/

/-- Coordinate function of the `i`-th anchor vector `u^{(i)}` in `ℝ^{n+1}` for a finite field
`F` of order `n`, enumeration `a : Fin n ≃ F`, and primitive element `α : Fˣ`. -/
noncomputable def primePowerAnchorFun {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (a : Fin (Fintype.card F) ≃ F) (α : Fˣ) (hα : Subgroup.zpowers α = ⊤)
    (i j : Fin (Fintype.card F + 1)) : ℝ :=
  if i = j ∨ i = Fin.last (Fintype.card F) ∨ j = Fin.last (Fintype.card F) then 0
  else ((discreteLogMatrix a α hα i j : ℝ) + 1 / 2) / ((Fintype.card F : ℝ) - 1) - 1 / 2

/-- Definitional unfolding of `primePowerAnchorFun`. -/
theorem primePowerAnchorFun_def {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (a : Fin (Fintype.card F) ≃ F) (α : Fˣ) (hα : Subgroup.zpowers α = ⊤)
    (i j : Fin (Fintype.card F + 1)) :
    primePowerAnchorFun a α hα i j =
      if i = j ∨ i = Fin.last (Fintype.card F) ∨ j = Fin.last (Fintype.card F) then 0
      else ((discreteLogMatrix a α hα i j : ℝ) + 1 / 2) / ((Fintype.card F : ℝ) - 1) - 1 / 2 := by
  rfl

/-- Diagonal entries of `primePowerAnchorFun` vanish. -/
@[simp, grind =]
theorem primePowerAnchorFun_diag {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (a : Fin (Fintype.card F) ≃ F) (α : Fˣ) (hα : Subgroup.zpowers α = ⊤)
    (i : Fin (Fintype.card F + 1)) :
    primePowerAnchorFun a α hα i i = 0 := by
  simp [primePowerAnchorFun_def]

/-- Last-row entries of `primePowerAnchorFun` vanish. -/
@[simp, grind =]
theorem primePowerAnchorFun_last_left {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (a : Fin (Fintype.card F) ≃ F) (α : Fˣ) (hα : Subgroup.zpowers α = ⊤)
    (j : Fin (Fintype.card F + 1)) :
    primePowerAnchorFun a α hα (Fin.last (Fintype.card F)) j = 0 := by
  simp [primePowerAnchorFun_def]

/-- Last-column entries of `primePowerAnchorFun` vanish. -/
@[simp, grind =]
theorem primePowerAnchorFun_last_right {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (a : Fin (Fintype.card F) ≃ F) (α : Fˣ) (hα : Subgroup.zpowers α = ⊤)
    (i : Fin (Fintype.card F + 1)) :
    primePowerAnchorFun a α hα i (Fin.last (Fintype.card F)) = 0 := by
  simp [primePowerAnchorFun_def]

/-- Off-diagonal evaluation of `primePowerAnchorFun` on indices below `Fin.last`. -/
theorem primePowerAnchorFun_castSucc {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (a : Fin (Fintype.card F) ≃ F) (α : Fˣ) (hα : Subgroup.zpowers α = ⊤)
    {i j : Fin (Fintype.card F)} (hij : i ≠ j) :
    primePowerAnchorFun a α hα i.castSucc j.castSucc =
      ((discreteLog α hα (a i - a j) (sub_ne_zero.mpr (a.injective.ne hij)) : ℝ) + 1 / 2) /
        ((Fintype.card F : ℝ) - 1) - 1 / 2 := by
  have h1 : i.castSucc ≠ j.castSucc := fun h ↦ hij (Fin.castSucc_injective _ h)
  have hcond : ¬ (i.castSucc = j.castSucc ∨ i.castSucc = Fin.last (Fintype.card F) ∨
      j.castSucc = Fin.last (Fintype.card F)) := by
    simp [h1, Fin.castSucc_ne_last]
  rw [primePowerAnchorFun_def, ite_eq_right_iff.mpr fun h ↦ absurd h hcond,
    discreteLogMatrix_castSucc a α hα hij]

private theorem sum_two_mul_add_one_sub_eq_zero (m : ℕ) :
    ∑ k : Fin m, (2 * (k : ℝ) + 1 - (m : ℝ)) = 0 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Fin.sum_univ_castSucc]
    have hsum :
        (∑ k : Fin m, (2 * ((k.castSucc : Fin (m + 1)) : ℝ) + 1 - ((m + 1 : ℕ) : ℝ))) =
          ∑ k : Fin m, ((2 * (k : ℝ) + 1 - (m : ℝ)) - 1) := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Fin.val_castSucc, Nat.cast_add, Nat.cast_one]
      ring
    rw [hsum, Finset.sum_sub_distrib, ih, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one, Fin.val_last, Nat.cast_add, Nat.cast_one]
    ring

private theorem sum_shifted_fin_eq_zero (m : ℕ) (hm : 0 < m) :
    ∑ k : Fin m, (((k : ℝ) + 1 / 2) / (m : ℝ) - 1 / 2) = 0 := by
  have hmR : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hterm : ∀ k : Fin m,
      (((k : ℝ) + 1 / 2) / (m : ℝ) - 1 / 2) = (2 * (k : ℝ) + 1 - (m : ℝ)) / (2 * (m : ℝ)) := by
    intro k
    field_simp
  simp_rw [hterm, ← Finset.sum_div, sum_two_mul_add_one_sub_eq_zero, zero_div]

private theorem card_subtype_ne_single {m : ℕ} (i : Fin m) :
    Fintype.card {j : Fin m // j ≠ i} = m - 1 := by
  have hset : (Finset.univ.filter fun j : Fin m ↦ j ≠ i) =
      Finset.univ \ ({i} : Finset (Fin m)) := by
    ext j
    simp
  rw [Fintype.card_subtype, hset, Finset.card_sdiff,
    Finset.inter_eq_left.2 (Finset.subset_univ _), Finset.card_singleton,
    Finset.card_univ, Fintype.card_fin]

/-- Each row of `primePowerAnchorFun` has coordinate sum zero, so each `u^{(i)}` lies in
`Euclidean.zeroSumHyperplane (Fintype.card F)`. -/
theorem sum_primePowerAnchorFun_eq_zero {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (a : Fin (Fintype.card F) ≃ F) (α : Fˣ) (hα : Subgroup.zpowers α = ⊤)
    (i : Fin (Fintype.card F + 1)) :
    ∑ j : Fin (Fintype.card F + 1), primePowerAnchorFun a α hα i j = 0 := by
  have hn2 : 2 ≤ Fintype.card F := Fintype.one_lt_card
  by_cases hi : i = Fin.last (Fintype.card F)
  · subst hi
    simp
  · obtain ⟨i₀, rfl⟩ := Fin.exists_castSucc_eq.2 hi
    rw [Fin.sum_univ_castSucc, primePowerAnchorFun_last_right, add_zero]
    let f : {j₀ : Fin (Fintype.card F) // j₀ ≠ i₀} → Fin (Fintype.card F - 1) := fun j₀ ↦
      ⟨discreteLog α hα (a i₀ - a j₀.1) (sub_ne_zero.mpr (a.injective.ne j₀.2.symm)),
        discreteLog_lt _ _ _ _⟩
    have hf_inj : Function.Injective f := by
      rintro ⟨j₁, hj₁⟩ ⟨j₂, hj₂⟩ h
      have hval : discreteLog α hα (a i₀ - a j₁) _ = discreteLog α hα (a i₀ - a j₂) _ :=
        Fin.mk.inj h
      have heq_F := discreteLog_inj α hα _ _ hval
      exact Subtype.ext (a.injective (by linear_combination -heq_F))
    have hcard : Fintype.card {j₀ : Fin (Fintype.card F) // j₀ ≠ i₀} =
        Fintype.card (Fin (Fintype.card F - 1)) := by
      rw [card_subtype_ne_single i₀, Fintype.card_fin]
    let e : {j₀ : Fin (Fintype.card F) // j₀ ≠ i₀} ≃ Fin (Fintype.card F - 1) :=
      Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).2 ⟨hf_inj, hcard⟩)
    have hsplit :
        (∑ j₀ : Fin (Fintype.card F), primePowerAnchorFun a α hα i₀.castSucc j₀.castSucc) =
          ∑ j₀ : {j₀ : Fin (Fintype.card F) // j₀ ≠ i₀},
            primePowerAnchorFun a α hα i₀.castSucc j₀.1.castSucc := by
      rw [← Finset.sum_subtype (Finset.univ.filter fun j₀ : Fin (Fintype.card F) ↦ j₀ ≠ i₀)
        (fun j₀ ↦ by simp) (fun j₀ ↦ primePowerAnchorFun a α hα i₀.castSucc j₀.castSucc)]
      refine (Finset.sum_subset (Finset.filter_subset _ _) fun j₀ _ hj₀ ↦ ?_).symm
      have hj₀' : j₀ = i₀ := by
        by_contra hne
        exact hj₀ (Finset.mem_filter.2 ⟨Finset.mem_univ _, hne⟩)
      rw [hj₀']
      exact primePowerAnchorFun_diag a α hα i₀.castSucc
    rw [hsplit]
    have hterm : ∀ j₀ : {j₀ : Fin (Fintype.card F) // j₀ ≠ i₀},
        primePowerAnchorFun a α hα i₀.castSucc j₀.1.castSucc =
          (((e j₀ : ℕ) : ℝ) + 1 / 2) / ((Fintype.card F : ℝ) - 1) - 1 / 2 := by
      rintro ⟨j₀, hj₀⟩
      exact primePowerAnchorFun_castSucc a α hα hj₀.symm
    simp_rw [hterm]
    rw [Equiv.sum_comp e fun k : Fin (Fintype.card F - 1) ↦
      (((k : ℕ) : ℝ) + 1 / 2) / ((Fintype.card F : ℝ) - 1) - 1 / 2]
    have hn1 : ((Fintype.card F - 1 : ℕ) : ℝ) = (Fintype.card F : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_one]
    simp_rw [← hn1]
    exact sum_shifted_fin_eq_zero (Fintype.card F - 1) (by omega)

/-- The `i`-th anchor vector `u^{(i)} ∈ Euclidean.zeroSumHyperplane (Fintype.card F)` of the
prime-power family. -/
noncomputable def primePowerAnchor {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (a : Fin (Fintype.card F) ≃ F) (α : Fˣ) (hα : Subgroup.zpowers α = ⊤)
    (i : Fin (Fintype.card F + 1)) : Euclidean.zeroSumHyperplane (Fintype.card F) :=
  ⟨WithLp.toLp 2 (primePowerAnchorFun a α hα i),
    (Euclidean.mem_zeroSumHyperplane_iff).2 (sum_primePowerAnchorFun_eq_zero a α hα i)⟩

/-- Definitional unfolding of `primePowerAnchor`. -/
theorem primePowerAnchor_def {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (a : Fin (Fintype.card F) ≃ F) (α : Fˣ) (hα : Subgroup.zpowers α = ⊤)
    (i : Fin (Fintype.card F + 1)) :
    (primePowerAnchor a α hα i : EuclideanSpace ℝ (Fin (Fintype.card F + 1))) =
      WithLp.toLp 2 (primePowerAnchorFun a α hα i) := by rfl

/-- Coordinate formula for `primePowerAnchor a α hα i`. -/
@[grind =]
theorem coe_primePowerAnchor_apply {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (a : Fin (Fintype.card F) ≃ F) (α : Fˣ) (hα : Subgroup.zpowers α = ⊤)
    (i j : Fin (Fintype.card F + 1)) :
    (primePowerAnchor a α hα i : EuclideanSpace ℝ (Fin (Fintype.card F + 1))) j =
      primePowerAnchorFun a α hα i j := by rfl

/-- The `i`-th coordinate of `primePowerAnchor a α hα i` is zero (`u^{(i)}_i = 0`). -/
@[simp, grind =]
theorem primePowerAnchor_diag_eq_zero {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (a : Fin (Fintype.card F) ≃ F) (α : Fˣ) (hα : Subgroup.zpowers α = ⊤)
    (i : Fin (Fintype.card F + 1)) :
    (primePowerAnchor a α hα i : EuclideanSpace ℝ (Fin (Fintype.card F + 1))) i = 0 := by
  rw [coe_primePowerAnchor_apply, primePowerAnchorFun_diag]

/-- The `(n + 1)`-th anchor vector `primePowerAnchor a α hα (Fin.last n)` is zero. -/
@[simp, grind =]
theorem primePowerAnchor_last_eq_zero {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (a : Fin (Fintype.card F) ≃ F) (α : Fˣ) (hα : Subgroup.zpowers α = ⊤) :
    primePowerAnchor a α hα (Fin.last (Fintype.card F)) = 0 := by
  ext j
  simp [coe_primePowerAnchor_apply]

/-- The `(n + 1)`-th coordinate of every anchor vector `primePowerAnchor a α hα i` is zero. -/
@[simp, grind =]
theorem coe_primePowerAnchor_last_right {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (a : Fin (Fintype.card F) ≃ F) (α : Fˣ) (hα : Subgroup.zpowers α = ⊤)
    (i : Fin (Fintype.card F + 1)) :
    (primePowerAnchor a α hα i : EuclideanSpace ℝ (Fin (Fintype.card F + 1)))
      (Fin.last (Fintype.card F)) = 0 := by
  rw [coe_primePowerAnchor_apply, primePowerAnchorFun_last_right]

/-! ### 2. Uniformity modulo $1$ and optimal minimal skew-line distance -/

/-- For any distinct `i ≠ j`, the coordinates of
`primePowerAnchor a α hα i - primePowerAnchor a α hα j` away from `i` and `j` are uniformly
distributed modulo `1`. -/
theorem primePowerAnchor_sub_isUniformModOne {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (a : Fin (Fintype.card F) ≃ F) (α : Fˣ) (hα : Subgroup.zpowers α = ⊤)
    {i j : Fin (Fintype.card F + 1)} (hij : i ≠ j) :
    Euclidean.IsUniformModOne
      (fun r : {r : Fin (Fintype.card F + 1) // r ≠ i ∧ r ≠ j} ↦
        (primePowerAnchor a α hα i : EuclideanSpace ℝ (Fin (Fintype.card F + 1))) r.1 -
        (primePowerAnchor a α hα j : EuclideanSpace ℝ (Fin (Fintype.card F + 1))) r.1) := by
  have hn2 : 2 ≤ Fintype.card F := Fintype.one_lt_card
  have hne0 : NeZero (Fintype.card F - 1) := ⟨by omega⟩
  have hbij : Function.Bijective
      (fun r : {r : Fin (Fintype.card F + 1) // r ≠ i ∧ r ≠ j} ↦
        (((discreteLogMatrix a α hα i r.1 : ℤ) -
          (discreteLogMatrix a α hα j r.1 : ℤ) : ℤ) : ZMod (Fintype.card F - 1))) := by
    simpa using discreteLogMatrix_row_sub_bijective a α hα hij
  have hunif0 := isUniformModOne_sub_of_zmod_bijective (Fintype.card F - 1)
    (fun r : {r : Fin (Fintype.card F + 1) // r ≠ i ∧ r ≠ j} ↦
      (discreteLogMatrix a α hα i r.1 : ℤ))
    (fun r : {r : Fin (Fintype.card F + 1) // r ≠ i ∧ r ≠ j} ↦
      (discreteLogMatrix a α hα j r.1 : ℤ))
    hbij
  let A : Fin (Fintype.card F + 1) → Fin (Fintype.card F + 1) → ℝ := fun u v ↦
    (discreteLogMatrix a α hα u v : ℝ) / ((Fintype.card F : ℝ) - 1)
  have hA : Euclidean.IsUniformModOne
      (fun r : {r : Fin (Fintype.card F + 1) // r ≠ i ∧ r ≠ j} ↦ A i r.1 - A j r.1) := by
    have hn1 : ((Fintype.card F - 1 : ℕ) : ℝ) = (Fintype.card F : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_one]
    have hfun0 :
        (fun r : {r : Fin (Fintype.card F + 1) // r ≠ i ∧ r ≠ j} ↦ A i r.1 - A j r.1) =
        fun r : {r : Fin (Fintype.card F + 1) // r ≠ i ∧ r ≠ j} ↦
          (((discreteLogMatrix a α hα i r.1 : ℤ) : ℝ) -
            ((discreteLogMatrix a α hα j r.1 : ℤ) : ℝ)) /
            ((Fintype.card F - 1 : ℕ) : ℝ) := by
      ext r
      simp only [A, Int.cast_natCast, hn1]
      ring
    rw [hfun0]
    exact hunif0
  let c : ℝ := 1 / (2 * ((Fintype.card F : ℝ) - 1)) - 1 / 2
  let rowShift : Fin (Fintype.card F + 1) → ℝ := fun u ↦
    if u = Fin.last (Fintype.card F) then 0 else c
  let colShift : Fin (Fintype.card F + 1) → ℝ := fun v ↦
    if v = Fin.last (Fintype.card F) then -c else 0
  have hshift := isUniformModOne_row_col_shift A rowShift colShift i j Subtype.val hA
  have hentry : ∀ u : Fin (Fintype.card F + 1), ∀ r : Fin (Fintype.card F + 1), u ≠ r →
      primePowerAnchorFun a α hα u r = A u r + rowShift u + colShift r := by
    intro u r hur
    by_cases hu : u = Fin.last (Fintype.card F)
    · subst hu
      rw [primePowerAnchorFun_last_left]
      by_cases hr : r = Fin.last (Fintype.card F)
      · exact False.elim (hur hr.symm)
      · simp [A, rowShift, colShift, hr]
    · by_cases hr : r = Fin.last (Fintype.card F)
      · subst hr
        simp [A, rowShift, colShift, hu]
      · have hcond : ¬ (u = r ∨ u = Fin.last (Fintype.card F) ∨ r = Fin.last (Fintype.card F)) :=
          by tauto
        rw [primePowerAnchorFun_def, ite_eq_right_iff.mpr fun h ↦ absurd h hcond]
        simp only [A, rowShift, colShift, hu, ↓reduceIte, hr, add_zero, c]
        have hn1 : (Fintype.card F : ℝ) - 1 ≠ 0 := by
          have : (2 : ℝ) ≤ Fintype.card F := by exact_mod_cast hn2
          linarith
        field_simp
        ring
  have hcongr :
      (fun r : {r : Fin (Fintype.card F + 1) // r ≠ i ∧ r ≠ j} ↦
        (primePowerAnchor a α hα i : EuclideanSpace ℝ (Fin (Fintype.card F + 1))) r.1 -
        (primePowerAnchor a α hα j : EuclideanSpace ℝ (Fin (Fintype.card F + 1))) r.1) =
      fun r : {r : Fin (Fintype.card F + 1) // r ≠ i ∧ r ≠ j} ↦
        (A i r.1 + rowShift i + colShift r.1) - (A j r.1 + rowShift j + colShift r.1) := by
    ext r
    simp only [coe_primePowerAnchor_apply]
    rw [hentry i r.1 r.2.1.symm, hentry j r.1 r.2.2.symm]
  rw [hcongr]
  exact hshift

/-- The `(Fin (n - 2 + 1))`-indexed difference vector obtained by deleting coordinates `i` and `j`
from `primePowerAnchor a α hα i - primePowerAnchor a α hα j` is uniformly distributed
modulo `1`. -/
theorem primePowerAnchor_doubleDelete_isUniformModOne
    {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (a : Fin (Fintype.card F) ≃ F) (α : Fˣ) (hα : Subgroup.zpowers α = ⊤)
    {i j : Fin (Fintype.card F + 1)} (hij : i ≠ j) :
    Euclidean.IsUniformModOne
      (doubleDelete Fintype.one_lt_card hij
        ((primePowerAnchor a α hα i : EuclideanSpace ℝ (Fin (Fintype.card F + 1))) -
         (primePowerAnchor a α hα j : EuclideanSpace ℝ (Fin (Fintype.card F + 1))))) := by
  have hunif := primePowerAnchor_sub_isUniformModOne a α hα hij
  have heq :
      (doubleDelete Fintype.one_lt_card hij
        ((primePowerAnchor a α hα i : EuclideanSpace ℝ (Fin (Fintype.card F + 1))) -
         (primePowerAnchor a α hα j : EuclideanSpace ℝ (Fin (Fintype.card F + 1)))) :
        Fin (Fintype.card F - 2 + 1) → ℝ) =
      (fun r : {r : Fin (Fintype.card F + 1) // r ≠ i ∧ r ≠ j} ↦
        (primePowerAnchor a α hα i : EuclideanSpace ℝ (Fin (Fintype.card F + 1))) r.1 -
        (primePowerAnchor a α hα j : EuclideanSpace ℝ (Fin (Fintype.card F + 1))) r.1) ∘
        doubleDeleteEquiv Fintype.one_lt_card hij := by
    ext k
    simp [coe_doubleDeleteEquiv_apply]
  rw [heq]
  exact hunif.comp_equiv (doubleDeleteEquiv Fintype.one_lt_card hij)

/-- For any distinct `i ≠ j`, `primePowerAnchor a α hα` attains the maximal minimal skew-line
distance `√(n(n - 2) / (12(n - 1)))` between `L_i` and `L_j`. -/
theorem primePowerAnchor_skewLineMinDist_eq
    {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (a : Fin (Fintype.card F) ≃ F) (α : Fˣ) (hα : Subgroup.zpowers α = ⊤)
    (i j : Fin (Fintype.card F + 1)) (hij : i ≠ j) :
    skewLineMinDist (Fintype.card F) Fintype.one_lt_card (primePowerAnchor a α hα) i j hij =
      Real.sqrt ((Fintype.card F : ℝ) * ((Fintype.card F : ℝ) - 2) /
        (12 * ((Fintype.card F : ℝ) - 1))) :=
  (skewLineMinDist_eq_iff (Fintype.card F) Fintype.one_lt_card
    (primePowerAnchor a α hα) i j hij).2 (primePowerAnchor_sub_isUniformModOne a α hα hij)

/-- For any distinct `i ≠ j`, the mean-centered double-deleted difference vector
`w = (T_{n-1} ∘ S^{\min\{i, j\}}_n ∘ S^{\max\{i, j\}}_{n+1})(u^{(i)} - u^{(j)})` in
`Euclidean.zeroSumHyperplane (n - 2)` attains the maximal nearest-point distance
`√(n(n - 2) / (12(n - 1)))` to `Euclidean.permutohedralLattice (n - 2)`. -/
theorem primePowerAnchor_permutohedralLatticeDist_eq
    {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (a : Fin (Fintype.card F) ≃ F) (α : Fˣ) (hα : Subgroup.zpowers α = ⊤)
    {i j : Fin (Fintype.card F + 1)} (hij : i ≠ j) :
    Euclidean.permutohedralLatticeDist (Fintype.card F - 2)
      (Euclidean.meanCenterProj (Fintype.card F - 2)
        (doubleDelete Fintype.one_lt_card hij
          ((primePowerAnchor a α hα i : EuclideanSpace ℝ (Fin (Fintype.card F + 1))) -
           (primePowerAnchor a α hα j : EuclideanSpace ℝ (Fin (Fintype.card F + 1)))))) =
      Real.sqrt ((Fintype.card F : ℝ) * ((Fintype.card F : ℝ) - 2) /
        (12 * ((Fintype.card F : ℝ) - 1))) := by
  have h := primePowerAnchor_skewLineMinDist_eq a α hα i j hij
  rwa [skewLineMinDist_def, doubleDeleteProj_eq_meanCenterProj_doubleDelete] at h

/-! ### 3. Existence of optimal anchor families for arbitrary prime powers -/

private theorem doubleDelete_transport_isUniformModOne
    {n m : ℕ} (hn : 2 ≤ n) (hm : 2 ≤ m) (hnm : n = m)
    (y : Fin (m + 1) → EuclideanSpace ℝ (Fin (m + 1)))
    (hy : ∀ {i' j' : Fin (m + 1)} (hij' : i' ≠ j'),
      Euclidean.IsUniformModOne (doubleDelete hm hij' (y i' - y j')))
    {i j : Fin (n + 1)} (hij : i ≠ j) :
    let e : Fin (n + 1) ≃ Fin (m + 1) := finCongr (by omega)
    let x : Fin (n + 1) → EuclideanSpace ℝ (Fin (n + 1)) :=
      fun a ↦ WithLp.toLp 2 (fun b ↦ y (e a) (e b))
    Euclidean.IsUniformModOne (doubleDelete hn hij (x i - x j)) := by
  intro e x
  have heij : e i ≠ e j := e.injective.ne hij
  let φ : {r : Fin (n + 1) // r ≠ i ∧ r ≠ j} ≃ {r : Fin (m + 1) // r ≠ e i ∧ r ≠ e j} :=
    { toFun := fun r ↦ ⟨e r.1, e.injective.ne r.2.1, e.injective.ne r.2.2⟩
      invFun := fun r ↦ ⟨e.symm r.1,
        fun h ↦ r.2.1 (by simpa using congrArg e h),
        fun h ↦ r.2.2 (by simpa using congrArg e h)⟩
      left_inv := fun r ↦ Subtype.ext (e.symm_apply_apply r.1)
      right_inv := fun r ↦ Subtype.ext (e.apply_symm_apply r.1) }
  let ψ : Fin (n - 2 + 1) ≃ Fin (m - 2 + 1) :=
    (doubleDeleteEquiv hn hij).trans (φ.trans (doubleDeleteEquiv hm heij).symm)
  have hcomp :
      (doubleDelete hn hij (x i - x j) : Fin (n - 2 + 1) → ℝ) =
        (doubleDelete hm heij (y (e i) - y (e j)) : Fin (m - 2 + 1) → ℝ) ∘ ψ := by
    ext k
    simp only [doubleDelete_apply, Function.comp_apply, ψ, Equiv.trans_apply]
    have h1 : doubleDeleteEmb n hn i j hij k = (doubleDeleteEquiv hn hij k).1 :=
      (coe_doubleDeleteEquiv_apply hn hij k).symm
    have h2 : doubleDeleteEmb m hm (e i) (e j) heij
        ((doubleDeleteEquiv hm heij).symm (φ (doubleDeleteEquiv hn hij k))) =
        (doubleDeleteEquiv hm heij
          ((doubleDeleteEquiv hm heij).symm (φ (doubleDeleteEquiv hn hij k)))).1 :=
      (coe_doubleDeleteEquiv_apply hm heij _).symm
    rw [h1, h2, Equiv.apply_symm_apply]
    rfl
  rw [hcomp]
  exact (hy heij).comp_equiv ψ

/-- For every prime power `n`, there exists a family
`u : Fin (n + 1) → Euclidean.zeroSumHyperplane n` of anchor vectors with `u^{(i)}_i = 0`,
`u^{(n+1)} = 0`, and uniformly distributed off-`{i, j}` differences attaining the maximal
permutohedral distance `√(n(n - 2) / (12(n - 1)))` for every pair of distinct directions
`i ≠ j`. -/
theorem exists_primePowerAnchor_of_isPrimePow {n : ℕ} (hn : IsPrimePow n) :
    ∃ u : Fin (n + 1) → Euclidean.zeroSumHyperplane n,
      (∀ i : Fin (n + 1), (u i : EuclideanSpace ℝ (Fin (n + 1))) i = 0) ∧
      u (Fin.last n) = 0 ∧
      (∀ {i j : Fin (n + 1)} (hij : i ≠ j),
        Euclidean.IsUniformModOne
          (fun r : {r : Fin (n + 1) // r ≠ i ∧ r ≠ j} ↦
            (u i : EuclideanSpace ℝ (Fin (n + 1))) r.1 -
            (u j : EuclideanSpace ℝ (Fin (n + 1))) r.1) ∧
        Euclidean.IsUniformModOne
          (doubleDelete hn.two_le hij
            ((u i : EuclideanSpace ℝ (Fin (n + 1))) -
             (u j : EuclideanSpace ℝ (Fin (n + 1))))) ∧
        Euclidean.permutohedralLatticeDist (n - 2)
          (Euclidean.meanCenterProj (n - 2)
            (doubleDelete hn.two_le hij
              ((u i : EuclideanSpace ℝ (Fin (n + 1))) -
               (u j : EuclideanSpace ℝ (Fin (n + 1)))))) =
          Real.sqrt ((n : ℝ) * ((n : ℝ) - 2) / (12 * ((n : ℝ) - 1)))) := by
  classical
  rw [isPrimePow_def] at hn
  obtain ⟨p, k, hp, hk_pos, hpk⟩ := hn
  have hfact : Fact p.Prime := ⟨Nat.prime_iff.mpr hp⟩
  have : Fintype (GaloisField p k) := Fintype.ofFinite (GaloisField p k)
  have hcard : Fintype.card (GaloisField p k) = n := by
    rw [← Nat.card_eq_fintype_card]
    exact (GaloisField.card p k hk_pos.ne').trans hpk
  have hn2 : 2 ≤ n := hcard ▸ Fintype.one_lt_card
  let a : Fin (Fintype.card (GaloisField p k)) ≃ GaloisField p k :=
    (Fintype.equivFin (GaloisField p k)).symm
  obtain ⟨α, hα'⟩ := IsCyclic.exists_generator (α := (GaloisField p k)ˣ)
  have hα : Subgroup.zpowers α = ⊤ := eq_top_iff.2 fun x _ ↦ hα' x
  let e : Fin (n + 1) ≃ Fin (Fintype.card (GaloisField p k) + 1) := finCongr (by omega)
  let u : Fin (n + 1) → Euclidean.zeroSumHyperplane n := fun i ↦
    ⟨WithLp.toLp 2 (fun j ↦
      (primePowerAnchor a α hα (e i) :
        EuclideanSpace ℝ (Fin (Fintype.card (GaloisField p k) + 1))) (e j)), by
      rw [Euclidean.mem_zeroSumHyperplane_iff]
      change ∑ j : Fin (n + 1),
        (primePowerAnchor a α hα (e i) :
          EuclideanSpace ℝ (Fin (Fintype.card (GaloisField p k) + 1))) (e j) = 0
      rw [Equiv.sum_comp e fun r : Fin (Fintype.card (GaloisField p k) + 1) ↦
        (primePowerAnchor a α hα (e i) :
          EuclideanSpace ℝ (Fin (Fintype.card (GaloisField p k) + 1))) r]
      exact Euclidean.sum_coe_zeroSumHyperplane (primePowerAnchor a α hα (e i))⟩
  refine ⟨u, ?_, ?_, ?_⟩
  · intro i
    exact primePowerAnchor_diag_eq_zero a α hα (e i)
  · ext j
    have he_last : e (Fin.last n) = Fin.last (Fintype.card (GaloisField p k)) := by
      ext; simp [e, hcard]
    change (primePowerAnchor a α hα (e (Fin.last n)) :
      EuclideanSpace ℝ (Fin (Fintype.card (GaloisField p k) + 1))) (e j) = 0
    rw [he_last, primePowerAnchor_last_eq_zero]
    simp
  · intro i j hij
    have heij : e i ≠ e j := e.injective.ne hij
    let φ : {r : Fin (n + 1) // r ≠ i ∧ r ≠ j} ≃
        {r : Fin (Fintype.card (GaloisField p k) + 1) // r ≠ e i ∧ r ≠ e j} :=
      { toFun := fun r ↦ ⟨e r.1, e.injective.ne r.2.1, e.injective.ne r.2.2⟩
        invFun := fun r ↦ ⟨e.symm r.1,
          fun h ↦ r.2.1 (by simpa using congrArg e h),
          fun h ↦ r.2.2 (by simpa using congrArg e h)⟩
        left_inv := fun r ↦ Subtype.ext (e.symm_apply_apply r.1)
        right_inv := fun r ↦ Subtype.ext (e.apply_symm_apply r.1) }
    have hunif_sub : Euclidean.IsUniformModOne
        (fun r : {r : Fin (n + 1) // r ≠ i ∧ r ≠ j} ↦
          (u i : EuclideanSpace ℝ (Fin (n + 1))) r.1 -
          (u j : EuclideanSpace ℝ (Fin (n + 1))) r.1) := by
      have hcomp :
          (fun r : {r : Fin (n + 1) // r ≠ i ∧ r ≠ j} ↦
            (u i : EuclideanSpace ℝ (Fin (n + 1))) r.1 -
            (u j : EuclideanSpace ℝ (Fin (n + 1))) r.1) =
          (fun r : {r : Fin (Fintype.card (GaloisField p k) + 1) // r ≠ e i ∧ r ≠ e j} ↦
            (primePowerAnchor a α hα (e i) :
              EuclideanSpace ℝ (Fin (Fintype.card (GaloisField p k) + 1))) r.1 -
            (primePowerAnchor a α hα (e j) :
              EuclideanSpace ℝ (Fin (Fintype.card (GaloisField p k) + 1))) r.1) ∘
            φ := by
        ext r; rfl
      rw [hcomp]
      exact (primePowerAnchor_sub_isUniformModOne a α hα heij).comp_equiv φ
    have hunif_dd :
        Euclidean.IsUniformModOne
          (doubleDelete hn2 hij
            ((u i : EuclideanSpace ℝ (Fin (n + 1))) -
             (u j : EuclideanSpace ℝ (Fin (n + 1))))) :=
      doubleDelete_transport_isUniformModOne hn2 Fintype.one_lt_card hcard.symm
        (fun r ↦ (primePowerAnchor a α hα r :
          EuclideanSpace ℝ (Fin (Fintype.card (GaloisField p k) + 1))))
        (fun hij' ↦ primePowerAnchor_doubleDelete_isUniformModOne a α hα hij') hij
    have hskew : skewLineMinDist n hn2 u i j hij =
        Real.sqrt ((n : ℝ) * ((n : ℝ) - 2) / (12 * ((n : ℝ) - 1))) :=
      (skewLineMinDist_eq_iff n hn2 u i j hij).2 hunif_sub
    rw [skewLineMinDist_def, doubleDeleteProj_eq_meanCenterProj_doubleDelete] at hskew
    exact ⟨hunif_sub, hunif_dd, hskew⟩

/-- For every prime power `n`, there exists a family
`u : Fin (n + 1) → Euclidean.zeroSumHyperplane n` of anchor vectors with `u^{(i)}_i = 0` and
`u^{(n+1)} = 0` achieving the maximal minimal skew-line distance
`skewLineMinDist n hn.two_le u i j hij = √(n(n - 2) / (12(n - 1)))` for all `i ≠ j`. -/
theorem exists_primePowerAnchor_skewLineMinDist_eq {n : ℕ} (hn : IsPrimePow n) :
    ∃ u : Fin (n + 1) → Euclidean.zeroSumHyperplane n,
      (∀ i : Fin (n + 1), (u i : EuclideanSpace ℝ (Fin (n + 1))) i = 0) ∧
      u (Fin.last n) = 0 ∧
      ∀ (i j : Fin (n + 1)) (hij : i ≠ j),
        skewLineMinDist n hn.two_le u i j hij =
          Real.sqrt ((n : ℝ) * ((n : ℝ) - 2) / (12 * ((n : ℝ) - 1))) := by
  obtain ⟨u, hdiag, hlast, hopt⟩ := exists_primePowerAnchor_of_isPrimePow hn
  exact ⟨u, hdiag, hlast, fun i j hij ↦
    (skewLineMinDist_eq_iff n hn.two_le u i j hij).2 (hopt hij).1⟩

end Papers.arxiv_2408_07112

end
