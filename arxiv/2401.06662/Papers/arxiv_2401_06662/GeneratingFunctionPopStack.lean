module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Toufik Mansour, Howard Skogman, Rebecca
   Smith, "Sorting inversion sequences", arXiv:2401.06662 (v2), https://arxiv.org/abs/2401.06662v2,
   DOI: https://doi.org/10.46298/dmtcs.14010. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2401_06662.GeneratingTreePopStack
public import Mathlib.RingTheory.PowerSeries.Derivative
public import Mathlib.RingTheory.PowerSeries.Inverse

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Catalytic Power-Series Equations and Initial Enumerations for Pop-Stack Inversion Sequences

Translates the generating-tree succession rules from `GeneratingTreePopStack` into formal
power-series recurrences, catalytic functional equations, and verified initial enumerations under
standard Lean axioms:
1. Subsection 4.2: subtree generating functions `A_m(x)`, `B_{m,j}(x)`,
   `C_{m,j}(x)`, catalytic series `A(v)`, `B(v, 1)`, `B(v, u)`, `C(v, u)`, derivative evaluation
   `A'(0) = A_2(x)`, cleared-denominator catalytic system, kernel specialization
   `A(0) = x / (1 - x) + x B(x, 1)`, and all 20 printed initial counts `1, 2, …, 42100271440339`
   for `|𝐈_n(120, 201, 1010)|` and canonical `Combinatorics.InversionSequence n` (`1 ≤ n ≤ 20`).
2. Subsection 4.3 & Section 3.1: subtree generating functions for depth-`2`
   pop-stack sortable inversion sequences `𝐈_n(120, 201, 210, 1010)` and initial counts
   `1, 1, 2, 6, 23, 100, 471, 2349` (`0 ≤ n ≤ 7`) on both list-based and canonical
   `Combinatorics.InversionSequence n` carriers.

## Main declarations

- **Subsection 4.2 catalytic equations & enumeration**: `gfAPop`, `gfBPop`, `gfCPop`, `gfAPop_rec`,
  `gfBPop_rec`, `gfCPop_rec`, `seriesAPop`, `constantCoeff_derivative_seriesAPop`,
  `seriesBOnePop`, `seriesBPop`, `seriesCPop`, `evalDiagX`, `substUV`, `coeff_coeff_substUV`,
  `catalytic_pop_seriesAPop`, `gfAPop_one_eq_evalDiagX`, `catalytic_pop_seriesBPop`,
  `catalytic_pop_seriesCPop`, `catalytic_pop_seriesCPop_deriv`, `coeff_gfAPop_one_initial`,
  `coeff_gfAPop_one_canonical`, `card_invSeqsAvoiding_patPop_initial`,
  `card_canonicalInvSeqsAvoiding_patPop_initial`.
- **Subsection 4.3 & Section 3.1 depth-`2` enumeration**: `gfAPopD2`, `gfBPopD2`, `gfCPopD2`,
  `coeff_gfAPopD2_one_canonical`, `gfAPopD2_rec`, `gfBPopD2_rec`, `gfCPopD2_rec`,
  `card_invSeqsAvoiding_patPopD2_initial`, `card_canonicalInvSeqsAvoiding_patPopD2_initial`.

## Source correspondence

Corresponds to `InvSeqFinal.tex` (arXiv:2401.06662v2):
- Section 4.2, lines 850–869: `gfAPop`, `gfBPop`, `gfCPop`, `gfAPop_rec`,
  `gfBPop_rec`, `gfCPop_rec`, `seriesAPop`, `constantCoeff_derivative_seriesAPop`,
  `seriesBOnePop`, `seriesBPop`, `seriesCPop`, `catalytic_pop_seriesAPop`,
  `gfAPop_one_eq_evalDiagX`, `catalytic_pop_seriesBPop`, `catalytic_pop_seriesCPop`,
  `catalytic_pop_seriesCPop_deriv`, `coeff_gfAPop_one_initial`, `coeff_gfAPop_one_canonical`,
  `card_invSeqsAvoiding_patPop_initial`, `card_canonicalInvSeqsAvoiding_patPop_initial`.
- Section 3.1, line 472 & Section 4.3, lines 875–889: `gfAPopD2`, `gfBPopD2`,
  `gfCPopD2`, `coeff_gfAPopD2_one_canonical`, `gfAPopD2_rec`, `gfBPopD2_rec`, `gfCPopD2_rec`,
  `card_invSeqsAvoiding_patPopD2_initial`, `card_canonicalInvSeqsAvoiding_patPopD2_initial`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2401_06662

open scoped List

/-! ### 1. Subsection 4.2 subtree generating functions and catalytic equations -/

/-- Subtree generating function `A_m(x)` for `a_m = 0^m` in `𝐈(120, 201, 1010)`. -/
noncomputable def gfAPop (m : ℕ) : PowerSeries ℚ := subtreeGF patPop (gtA m)

theorem gfAPop_def (m : ℕ) : gfAPop m = subtreeGF patPop (gtA m) := rfl

@[simp, grind =] theorem constantCoeff_gfAPop (m : ℕ) :
    PowerSeries.constantCoeff (gfAPop m) = 0 := constantCoeff_subtreeGF patPop (gtA m)

/-- For `n ≥ 1`, the `x^n` coefficient of `gfAPop 1` equals `|𝐈_n(120, 201, 1010)|`. -/
theorem coeff_gfAPop_one {n : ℕ} (hn : 1 ≤ n) :
    PowerSeries.coeff n (gfAPop 1) = ((invSeqsAvoiding n patPop).card : ℚ) := by
  rw [gfAPop, show gtA 1 = [0] from rfl]
  exact subtreeGF_zero_root patPop (gtA_avoids_patPop 1) hn

/-- For `n ≥ 1`, the `x^n` coefficient of `gfAPop 1` equals the canonical
`Combinatorics.InversionSequence n` count avoiding `{120, 201, 1010}`. -/
theorem coeff_gfAPop_one_canonical {n : ℕ} (hn : 1 ≤ n) :
    PowerSeries.coeff n (gfAPop 1) = ((canonicalInvSeqsAvoiding n patPop).card : ℚ) := by
  rw [coeff_gfAPop_one hn, card_canonicalInvSeqsAvoiding]

/-- Subtree generating function `B_{m, j}(x)` for `b_{m, j} = 0^m j` in `𝐈(120, 201, 1010)`. -/
noncomputable def gfBPop (m j : ℕ) : PowerSeries ℚ := subtreeGF patPop (gtB m j)

theorem gfBPop_def (m j : ℕ) : gfBPop m j = subtreeGF patPop (gtB m j) := rfl

@[simp, grind =] theorem constantCoeff_gfBPop (m j : ℕ) :
    PowerSeries.constantCoeff (gfBPop m j) = 0 := constantCoeff_subtreeGF patPop (gtB m j)

/-- Subtree generating function `C_{m, j}(x)` for `c_{m, j} = 0^m j(j-1)` in `𝐈(120, 201, 1010)`. -/
noncomputable def gfCPop (m j : ℕ) : PowerSeries ℚ := subtreeGF patPop (gtC m j)

theorem gfCPop_def (m j : ℕ) : gfCPop m j = subtreeGF patPop (gtC m j) := rfl

@[simp, grind =] theorem constantCoeff_gfCPop (m j : ℕ) :
    PowerSeries.constantCoeff (gfCPop m j) = 0 := constantCoeff_subtreeGF patPop (gtC m j)

private lemma sum_Ico_one_eq_Icc_ring {R : Type*} [AddCommMonoid R] (n : ℕ) (f : ℕ → R) :
    ((List.Ico 1 (n + 1)).map f).sum = ∑ j ∈ Finset.Icc 1 n, f j := by
  rw [← List.sum_toFinset _ (List.Ico.nodup 1 (n + 1))]
  exact Finset.sum_congr
    (by ext j; simp only [List.mem_toFinset, List.Ico.mem, Finset.mem_Icc]; omega) fun _ _ ↦ rfl

private lemma sum_range_map_eq_finset {R : Type*} [AddCommMonoid R] (n : ℕ) (f : ℕ → R) :
    ((List.range n).map f).sum = ∑ k ∈ Finset.range n, f k := by
  rw [← List.sum_toFinset _ List.nodup_range]
  exact Finset.sum_congr (by ext k; simp) fun _ _ ↦ rfl

/-- Recurrence `A_m(x) = x + x A_{m+1}(x) + x ∑_{i=1}^m B_{m, i}(x)` in `𝐈(120, 201, 1010)`. -/
theorem gfAPop_rec (m : ℕ) :
    gfAPop m = PowerSeries.X + PowerSeries.X * gfAPop (m + 1) +
      PowerSeries.X * ∑ i ∈ Finset.Icc 1 m, gfBPop m i := by
  have h := (succession_rule_pop_gtA m).subtreeGF_eq
  simp only [List.map_cons, List.sum_cons, List.map_map] at h
  have hsum : ((List.Ico 1 (m + 1)).map (subtreeGF patPop ∘ gtB m)).sum =
      ∑ i ∈ Finset.Icc 1 m, gfBPop m i := sum_Ico_one_eq_Icc_ring m (gfBPop m)
  rw [gfAPop, h, hsum, mul_add]; change PowerSeries.X + (PowerSeries.X * gfAPop (m + 1) + _) = _
  ring

/-- Recurrence for `B_{m, j}(x)` (`j ≤ m`) in `𝐈(120, 201, 1010)`. -/
theorem gfBPop_rec {m j : ℕ} (hjm : j ≤ m) :
    gfBPop m j = PowerSeries.X +
      PowerSeries.X * (∑ k ∈ Finset.range j, gfCPop (m + 1 - j + k) (k + 1)) +
      PowerSeries.X * gfBPop (m + 1) j +
      PowerSeries.X * ∑ i ∈ Finset.Icc 1 (m + 1 - j), gfBPop (m + 1 - j) i := by
  have h := (succession_rule_pop_gtB hjm).subtreeGF_eq
  simp only [List.map_append, List.map_singleton, List.sum_append, List.sum_singleton,
    List.map_map] at h
  have hsum1 : ((List.range j).map (subtreeGF patPop ∘ fun k ↦ gtC (m + 1 - j + k) (k + 1))).sum =
      ∑ k ∈ Finset.range j, gfCPop (m + 1 - j + k) (k + 1) :=
    sum_range_map_eq_finset j fun k ↦ gfCPop (m + 1 - j + k) (k + 1)
  have hsum2 : ((List.Ico 1 (m + 2 - j)).map (subtreeGF patPop ∘ gtB (m + 1 - j))).sum =
      ∑ i ∈ Finset.Icc 1 (m + 1 - j), gfBPop (m + 1 - j) i := by
    rw [show m + 2 - j = m + 1 - j + 1 by omega]; exact sum_Ico_one_eq_Icc_ring _ _
  rw [gfBPop, h, hsum1, hsum2]; simp only [← gfBPop_def, mul_add]; ring

/-- Recurrence for `C_{m, j}(x)` (`1 ≤ j ≤ m`) in `𝐈(120, 201, 1010)`. -/
theorem gfCPop_rec {m j : ℕ} (hj : 1 ≤ j) (hjm : j ≤ m) :
    gfCPop m j = PowerSeries.X +
      PowerSeries.X * (∑ k ∈ Finset.range j, gfCPop (m + 2 - j + k) (k + 1)) +
      PowerSeries.X * gfAPop (m + 3 - j) +
      PowerSeries.X * ∑ i ∈ Finset.Icc 1 (m + 2 - j), gfBPop (m + 2 - j) i := by
  have h := (succession_rule_pop_gtC hj hjm).subtreeGF_eq
  simp only [List.map_append, List.map_singleton, List.sum_append, List.sum_singleton,
    List.map_map] at h
  have hsum1 : ((List.range j).map (subtreeGF patPop ∘ fun k ↦ gtC (m + 2 - j + k) (k + 1))).sum =
      ∑ k ∈ Finset.range j, gfCPop (m + 2 - j + k) (k + 1) :=
    sum_range_map_eq_finset j fun k ↦ gfCPop (m + 2 - j + k) (k + 1)
  have hsum2 : ((List.Ico 1 (m + 3 - j)).map (subtreeGF patPop ∘ gtB (m + 2 - j))).sum =
      ∑ i ∈ Finset.Icc 1 (m + 2 - j), gfBPop (m + 2 - j) i := by
    rw [show m + 3 - j = m + 2 - j + 1 by omega]; exact sum_Ico_one_eq_Icc_ring _ _
  rw [gfCPop, h, hsum1, hsum2]; simp only [← gfAPop_def, mul_add]; ring

/-- Catalytic series `A(v) = ∑_{m ≥ 1} A_m(x) v^{m-1}` in `(ℚ⟦x⟧)⟦v⟧`. -/
noncomputable def seriesAPop : PowerSeries (PowerSeries ℚ) :=
  PowerSeries.mk fun m ↦ gfAPop (m + 1)

@[simp, grind =] theorem coeff_seriesAPop (m : ℕ) :
    PowerSeries.coeff m seriesAPop = gfAPop (m + 1) := PowerSeries.coeff_mk m _

@[simp, grind =] theorem constantCoeff_seriesAPop :
    PowerSeries.constantCoeff seriesAPop = gfAPop 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_seriesAPop]

/-- Formal derivative evaluation `A'(0) = A_2(x)` matching
`\frac{\partial}{\partial v} A(v)\mid_{v=0}`. -/
@[simp, grind =] theorem constantCoeff_derivative_seriesAPop :
    PowerSeries.constantCoeff (PowerSeries.derivative seriesAPop) = gfAPop 2 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_derivative]
  simp

/-- Catalytic series `B(v, 1) = ∑_{m ≥ 1} (∑_{i=1}^m B_{m, i}(x)) v^{m-1}` in `(ℚ⟦x⟧)⟦v⟧`. -/
noncomputable def seriesBOnePop : PowerSeries (PowerSeries ℚ) :=
  PowerSeries.mk fun m ↦ ∑ i ∈ Finset.Icc 1 (m + 1), gfBPop (m + 1) i

@[simp, grind =] theorem coeff_seriesBOnePop (m : ℕ) :
    PowerSeries.coeff m seriesBOnePop = ∑ i ∈ Finset.Icc 1 (m + 1), gfBPop (m + 1) i :=
  PowerSeries.coeff_mk m _

@[simp, grind =] theorem constantCoeff_seriesBOnePop :
    PowerSeries.constantCoeff seriesBOnePop = gfBPop 1 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_seriesBOnePop]; simp

/-- Bivariate catalytic series `B(v, u) = ∑_{m ≥ 1} ∑_{i=1}^m B_{m, i}(x) u^{m-i} v^{m-1}` in
`(ℚ⟦x⟧⟦u⟧)⟦v⟧`. -/
noncomputable def seriesBPop : PowerSeries (PowerSeries (PowerSeries ℚ)) :=
  PowerSeries.mk fun k ↦ PowerSeries.mk fun r ↦ if r ≤ k then gfBPop (k + 1) (k + 1 - r) else 0

@[simp, grind =] theorem coeff_coeff_seriesBPop (k r : ℕ) :
    PowerSeries.coeff r (PowerSeries.coeff k seriesBPop) =
      if r ≤ k then gfBPop (k + 1) (k + 1 - r) else 0 := by
  rw [seriesBPop, PowerSeries.coeff_mk, PowerSeries.coeff_mk]

@[simp, grind =] theorem coeff_constantCoeff_seriesBPop (r : ℕ) :
    PowerSeries.coeff r (PowerSeries.constantCoeff seriesBPop) =
      if r = 0 then gfBPop 1 1 else 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_coeff_seriesBPop]
  cases r <;> simp

/-- Bivariate catalytic series `C(v, u) = ∑_{m ≥ 1} ∑_{i=1}^m C_{m, i}(x) u^{m-i} v^{m-1}` in
`(ℚ⟦x⟧⟦u⟧)⟦v⟧`. -/
noncomputable def seriesCPop : PowerSeries (PowerSeries (PowerSeries ℚ)) :=
  PowerSeries.mk fun k ↦ PowerSeries.mk fun r ↦ if r ≤ k then gfCPop (k + 1) (k + 1 - r) else 0

@[simp, grind =] theorem coeff_coeff_seriesCPop (k r : ℕ) :
    PowerSeries.coeff r (PowerSeries.coeff k seriesCPop) =
      if r ≤ k then gfCPop (k + 1) (k + 1 - r) else 0 := by
  rw [seriesCPop, PowerSeries.coeff_mk, PowerSeries.coeff_mk]

@[simp, grind =] theorem coeff_constantCoeff_seriesCPop (r : ℕ) :
    PowerSeries.coeff r (PowerSeries.constantCoeff seriesCPop) =
      if r = 0 then gfCPop 1 1 else 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_coeff_seriesCPop]
  cases r <;> simp

/-- Diagonal evaluation `F(x) = ∑_{m ≥ 0} F_m(x) x^m ∈ ℚ⟦x⟧` at `v = x` of a formal power series
`F(v) = ∑_{m ≥ 0} F_m(x) v^m ∈ (ℚ⟦x⟧)⟦v⟧`. -/
noncomputable def evalDiagX (F : PowerSeries (PowerSeries ℚ)) : PowerSeries ℚ :=
  PowerSeries.mk fun n ↦
    ∑ m ∈ Finset.range (n + 1), PowerSeries.coeff (n - m) (PowerSeries.coeff m F)

@[simp, grind =] theorem coeff_evalDiagX (F : PowerSeries (PowerSeries ℚ)) (n : ℕ) :
    PowerSeries.coeff n (evalDiagX F) =
      ∑ m ∈ Finset.range (n + 1), PowerSeries.coeff (n - m) (PowerSeries.coeff m F) :=
  PowerSeries.coeff_mk n _

/-- Product substitution `F(u v) = ∑_{k ≥ 0} F_k(x) u^k v^k ∈ (ℚ⟦x⟧⟦u⟧)⟦v⟧` of a formal power
series `F(w) = ∑_{k ≥ 0} F_k(x) w^k ∈ (ℚ⟦x⟧)⟦w⟧`. -/
noncomputable def substUV (F : PowerSeries (PowerSeries ℚ)) :
    PowerSeries (PowerSeries (PowerSeries ℚ)) :=
  PowerSeries.mk fun k ↦ PowerSeries.monomial k (PowerSeries.coeff k F)

@[simp, grind =] theorem coeff_substUV (F : PowerSeries (PowerSeries ℚ)) (k : ℕ) :
    PowerSeries.coeff k (substUV F) = PowerSeries.monomial k (PowerSeries.coeff k F) :=
  PowerSeries.coeff_mk k _

private lemma coeff_mul_range_pop {R : Type*} [Semiring R] (n : ℕ) (f g : PowerSeries R) :
    PowerSeries.coeff n (f * g) =
      ∑ i ∈ Finset.range (n + 1), PowerSeries.coeff i f * PowerSeries.coeff (n - i) g := by
  rw [PowerSeries.coeff_mul, Finset.Nat.antidiagonal_eq_map, Finset.sum_map]; rfl

/-- Bivariate coefficient extraction for `substUV F`: `coeff r (coeff k (substUV F))` equals
`coeff k F` when `r = k` and `0` otherwise. -/
theorem coeff_coeff_substUV (F : PowerSeries (PowerSeries ℚ)) (k r : ℕ) :
    PowerSeries.coeff r (PowerSeries.coeff k (substUV F)) =
      if r = k then PowerSeries.coeff k F else 0 := by
  rw [coeff_substUV, PowerSeries.coeff_monomial]

private lemma one_sub_X_mul_ones {R : Type*} [Ring R] :
    (1 - PowerSeries.X) * (PowerSeries.mk fun _ ↦ (1 : R)) = 1 :=
  PowerSeries.ext fun k ↦ by
    rw [sub_mul, one_mul, map_sub]; cases k <;> simp [PowerSeries.coeff_succ_X_mul]

/-- Cleared-denominator catalytic equation for `A(v)` in `𝐈(120, 201, 1010)`:
`v(1 - v) A(v) = x v + x(1 - v)(A(v) - A(0)) + x v(1 - v) B(v, 1)`. -/
theorem catalytic_pop_seriesAPop :
    PowerSeries.X * (1 - PowerSeries.X) * seriesAPop =
      PowerSeries.C PowerSeries.X * PowerSeries.X +
        PowerSeries.C PowerSeries.X * (1 - PowerSeries.X) *
          (seriesAPop - PowerSeries.C (gfAPop 1)) +
        PowerSeries.C PowerSeries.X * PowerSeries.X * (1 - PowerSeries.X) * seriesBOnePop := by
  have hun : PowerSeries.X * seriesAPop =
      PowerSeries.C PowerSeries.X * PowerSeries.X * (PowerSeries.mk fun _ ↦ 1) +
        PowerSeries.C PowerSeries.X * (seriesAPop - PowerSeries.C (gfAPop 1)) +
        PowerSeries.C PowerSeries.X * PowerSeries.X * seriesBOnePop := by
    apply PowerSeries.ext; intro k; cases k with
    | zero => simp
    | succ k =>
      simp only [map_add, PowerSeries.coeff_succ_X_mul, coeff_seriesAPop, PowerSeries.coeff_C_mul,
        mul_assoc, PowerSeries.coeff_mk, coeff_seriesBOnePop, map_sub, PowerSeries.coeff_succ_C,
        sub_zero, gfAPop_rec (k + 1), mul_one, add_assoc]
  calc PowerSeries.X * (1 - PowerSeries.X) * seriesAPop
      = (1 - PowerSeries.X) * (PowerSeries.X * seriesAPop) := by ring
    _ = _ := by rw [hun]; linear_combination (PowerSeries.C PowerSeries.X * PowerSeries.X) *
        one_sub_X_mul_ones (R := PowerSeries ℚ)

/-- Kernel specialization `A(0) = x / (1 - x) + x B(x, 1)` in `ℚ⟦x⟧` for the generating function
`gfAPop 1` of pop-stack sortable inversion sequences `𝐈_n(120, 201, 1010)`. -/
theorem gfAPop_one_eq_evalDiagX :
    gfAPop 1 = PowerSeries.X * (1 - PowerSeries.X)⁻¹ +
      PowerSeries.X * evalDiagX seriesBOnePop := by
  have h1x_ne : PowerSeries.constantCoeff (1 - PowerSeries.X : PowerSeries ℚ) ≠ 0 := by simp
  have hinv : (1 - PowerSeries.X : PowerSeries ℚ) * (1 - PowerSeries.X)⁻¹ = 1 :=
    PowerSeries.mul_inv_cancel (1 - PowerSeries.X) h1x_ne
  have htel : ∀ n : ℕ, PowerSeries.coeff n (gfAPop 1) =
      PowerSeries.coeff n (PowerSeries.X * (PowerSeries.mk fun _ ↦ (1 : ℚ)) +
        PowerSeries.X * evalDiagX seriesBOnePop) := by
    have hexp : ∀ d : ℕ, gfAPop 1 =
        (∑ m ∈ Finset.range d, PowerSeries.X ^ (m + 1)) +
          PowerSeries.X ^ d * gfAPop (d + 1) +
          ∑ m ∈ Finset.range d, PowerSeries.X ^ (m + 1) * PowerSeries.coeff m seriesBOnePop := by
      intro d; induction d with
      | zero => simp
      | succ d ih =>
        rw [ih, gfAPop_rec (d + 1), Finset.sum_range_succ, Finset.sum_range_succ,
          coeff_seriesBOnePop]
        ring
    intro n
    rcases n with _ | n
    · simp
    · rw [hexp (n + 1)]
      have hvan : PowerSeries.coeff (n + 1) (PowerSeries.X ^ (n + 1) * gfAPop (n + 2)) = 0 := by
        rw [coeff_mul_range_pop]
        refine Finset.sum_eq_zero fun i hi ↦ ?_
        rw [Finset.mem_range] at hi
        by_cases hi_eq : i = n + 1
        · subst hi_eq; simp
        · rw [PowerSeries.coeff_X_pow, ite_eq_right_iff.mpr fun h ↦ absurd h hi_eq, zero_mul]
      simp only [map_add, hvan, add_zero, map_sum, PowerSeries.coeff_succ_X_mul,
        PowerSeries.coeff_mk, coeff_evalDiagX]
      have h1_sum :
          ∑ x ∈ Finset.range (n + 1), PowerSeries.coeff (n + 1) (PowerSeries.X ^ (x + 1)) =
            (1 : ℚ) := by
        rw [Finset.sum_eq_single n]
        · simp
        · intro m hm _; rw [Finset.mem_range] at hm
          rw [PowerSeries.coeff_X_pow, ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)]
        · intro hm; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self n)) hm
      rw [h1_sum]
      congr 1
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      rw [Finset.mem_range] at hm
      rw [coeff_mul_range_pop, Finset.sum_eq_single (m + 1)]
      · rw [PowerSeries.coeff_X_pow_self, one_mul, show n + 1 - (m + 1) = n - m by omega]
      · intro i _ hne
        rw [PowerSeries.coeff_X_pow, ite_eq_right_iff.mpr fun h ↦ absurd h hne, zero_mul]
      · intro hm'; exact absurd (Finset.mem_range.mpr (by omega)) hm'
  have heq_ps : gfAPop 1 = PowerSeries.X * (PowerSeries.mk fun _ ↦ (1 : ℚ)) +
      PowerSeries.X * evalDiagX seriesBOnePop := PowerSeries.ext htel
  have hgeom_eq : (PowerSeries.mk fun _ ↦ (1 : ℚ)) = (1 - PowerSeries.X)⁻¹ := by
    calc (PowerSeries.mk fun _ ↦ (1 : ℚ))
        = (PowerSeries.mk fun _ ↦ (1 : ℚ)) * ((1 - PowerSeries.X) * (1 - PowerSeries.X)⁻¹) := by
            rw [hinv, mul_one]
      _ = ((1 - PowerSeries.X) * (PowerSeries.mk fun _ ↦ (1 : ℚ))) * (1 - PowerSeries.X)⁻¹ := by
            ring
      _ = (1 - PowerSeries.X)⁻¹ := by rw [one_sub_X_mul_ones, one_mul]
  rw [heq_ps, hgeom_eq]

private lemma coeff_map_C_constantCoeff (G : PowerSeries (PowerSeries (PowerSeries ℚ)))
    (a r : ℕ) :
    PowerSeries.coeff r
        (PowerSeries.coeff a (G.map (PowerSeries.C.comp PowerSeries.constantCoeff))) =
      if r = 0 then PowerSeries.coeff 0 (PowerSeries.coeff a G) else 0 := by
  rw [PowerSeries.coeff_map, RingHom.comp_apply, PowerSeries.coeff_C,
    PowerSeries.coeff_zero_eq_constantCoeff_apply]

/-- Cleared-denominator bivariate catalytic equation for `B(v, u)` in `𝐈(120, 201, 1010)`:
`u v (1 - v) (1 - u v) B(v, u) = x u v + x (1 - v) (1 - u v) (B(v, u) - B(v, 0)) +
x u v (1 - u v) C(v, u) + x u v (1 - u v) B(v u, 1)`. -/
theorem catalytic_pop_seriesBPop :
    let V : PowerSeries (PowerSeries (PowerSeries ℚ)) := PowerSeries.X
    let U : PowerSeries (PowerSeries (PowerSeries ℚ)) := PowerSeries.C PowerSeries.X
    let x : PowerSeries (PowerSeries (PowerSeries ℚ)) :=
      PowerSeries.C (PowerSeries.C PowerSeries.X)
    let Bv0 := seriesBPop.map (PowerSeries.C.comp PowerSeries.constantCoeff)
    U * V * (1 - V) * (1 - U * V) * seriesBPop =
      x * U * V +
        x * (1 - V) * (1 - U * V) * (seriesBPop - Bv0) +
        x * U * V * (1 - U * V) * seriesCPop +
        x * U * V * (1 - U * V) * substUV seriesBOnePop := by
  intro V U x Bv0
  let geomV : PowerSeries (PowerSeries (PowerSeries ℚ)) := PowerSeries.mk fun _ ↦ 1
  let geomUV : PowerSeries (PowerSeries (PowerSeries ℚ)) :=
    PowerSeries.mk fun k ↦ PowerSeries.monomial k 1
  let triOnes : PowerSeries (PowerSeries (PowerSeries ℚ)) :=
    PowerSeries.mk fun k ↦ PowerSeries.mk fun r ↦ if r ≤ k then 1 else 0
  have hV1 : (1 - V) * geomV = 1 := one_sub_X_mul_ones
  have hUV1 : (1 - U * V) * geomUV = 1 := by
    apply PowerSeries.ext; intro k; rw [sub_mul, one_mul, map_sub,
      show U * V * geomUV = PowerSeries.X * (U * geomUV) by simp [U, V]; ring]
    cases k with
    | zero => simp [geomUV]
    | succ k =>
      apply PowerSeries.ext; intro r
      rw [map_sub, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_C_mul]
      cases r <;>
        simp [geomUV, PowerSeries.coeff_monomial, PowerSeries.coeff_zero_eq_constantCoeff_apply]
  have hUmul (f : PowerSeries (PowerSeries (PowerSeries ℚ))) (a b : ℕ) :
      PowerSeries.coeff b (PowerSeries.coeff a (U * V * f)) =
        if a = 0 ∨ b = 0 then 0 else PowerSeries.coeff (b - 1) (PowerSeries.coeff (a - 1) f) := by
    rw [show U * V * f = V * (U * f) by simp [U, V]; ring]; cases a with
    | zero =>
      rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul,
        show PowerSeries.constantCoeff V = 0 by simp [V], zero_mul]; simp
    | succ a => rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_C_mul]; cases b <;> simp
  have hgeomV_UV : geomV * geomUV = triOnes := by
    have htri : (1 - V) * triOnes = geomUV := by
      apply PowerSeries.ext; intro k; rw [sub_mul, one_mul, map_sub]
      apply PowerSeries.ext; intro r
      cases k with
      | zero => cases r <;> simp [V, triOnes, geomUV]
      | succ k =>
        rw [map_sub, PowerSeries.coeff_succ_X_mul]
        simp only [triOnes, geomUV, PowerSeries.coeff_mk, PowerSeries.coeff_monomial]
        split_ifs <;> first | (norm_num; done) | omega
    calc geomV * geomUV = ((1 - V) * geomV) * triOnes := by rw [← htri]; ring
      _ = triOnes := by rw [hV1, one_mul]
  have hun : U * V * seriesBPop =
      U * V * (x * triOnes) + x * (seriesBPop - Bv0) +
        U * V * (x * (geomV * seriesCPop)) +
        U * V * (x * (geomV * substUV seriesBOnePop)) := by
    apply PowerSeries.ext; intro k; apply PowerSeries.ext; intro r
    rcases k with _ | k
    · simp only [map_add, hUmul, true_or, ↓reduceIte, zero_add, add_zero]
      dsimp only [x, Bv0]
      rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul, map_sub, map_sub,
        coeff_map_C_constantCoeff]
      rcases r with _ | r <;> simp
    · rcases r with _ | r
      · simp only [map_add, hUmul, or_true, ↓reduceIte, zero_add, add_zero]
        dsimp only [x, Bv0]
        rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul, map_sub, map_sub,
          coeff_map_C_constantCoeff]
        simp
      · simp only [map_add, hUmul, Nat.add_eq_zero_iff, one_ne_zero, and_false, or_self,
          ↓reduceIte, Nat.add_sub_cancel, coeff_coeff_seriesBPop]
        by_cases hrk : r ≤ k
        · have ht1 : PowerSeries.coeff r (PowerSeries.coeff k (x * triOnes)) = PowerSeries.X := by
            simp [x, triOnes, hrk]
          have ht2 : PowerSeries.coeff (r + 1) (PowerSeries.coeff (k + 1) (x * (seriesBPop - Bv0)))
              = PowerSeries.X * gfBPop (k + 2) (k + 1 - r) := by
            simp [x, Bv0, show r + 1 ≤ k + 1 by omega,
              show k + 1 + 1 - (r + 1) = k + 1 - r by omega]
          have ht3 : PowerSeries.coeff r (PowerSeries.coeff k (x * (geomV * seriesCPop))) =
              PowerSeries.X * ∑ s ∈ Finset.range (k + 1 - r), gfCPop (r + 1 + s) (s + 1) := by
            dsimp only [x]
            rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul, coeff_mul_range_pop, map_sum]
            congr 1
            have hsplit_sum : ∑ i ∈ Finset.range (k + 1),
                PowerSeries.coeff r
                  (PowerSeries.coeff i geomV * PowerSeries.coeff (k - i) seriesCPop) =
                ∑ i ∈ Finset.range (k + 1 - r), gfCPop (k + 1 - i) (k + 1 - i - r) := by
              have hsub_rg : Finset.range (k + 1 - r) ⊆ Finset.range (k + 1) :=
                Finset.range_mono (by omega)
              rw [← Finset.sum_subset hsub_rg]
              · refine Finset.sum_congr rfl fun i hi ↦ ?_
                rw [Finset.mem_range] at hi
                simp [geomV, show r ≤ k - i by omega, show k - i + 1 = k + 1 - i by omega]
              · intro i hi hnot
                rw [Finset.mem_range] at hi hnot
                simp [geomV, show ¬ r ≤ k - i by omega]
            rw [hsplit_sum]
            refine Finset.sum_nbij' (fun i ↦ k - r - i) (fun s ↦ k - r - s)
              (fun i hi ↦ by rw [Finset.mem_range] at hi ⊢; omega)
              (fun s hs ↦ by rw [Finset.mem_range] at hs ⊢; omega)
              (fun i hi ↦ by rw [Finset.mem_range] at hi; omega)
              (fun s hs ↦ by rw [Finset.mem_range] at hs; omega)
              (fun i hi ↦ by
                rw [Finset.mem_range] at hi
                exact congrArg₂ gfCPop (by omega) (by omega))
          have ht4 : PowerSeries.coeff r
              (PowerSeries.coeff k (x * (geomV * substUV seriesBOnePop))) =
              PowerSeries.X * ∑ i ∈ Finset.Icc 1 (r + 1), gfBPop (r + 1) i := by
            dsimp only [x]
            rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul, coeff_mul_range_pop, map_sum,
              Finset.sum_eq_single (k - r)]
            · simp [geomV, show k - (k - r) = r by omega]
            · intro i hi hne; rw [Finset.mem_range] at hi
              simp [geomV, PowerSeries.coeff_monomial, show r ≠ k - i by omega]
            · intro hm; exact absurd (Finset.mem_range.mpr (by omega)) hm
          rw [ite_eq_left_iff.mpr fun h ↦ absurd hrk h, ht1, ht2, ht3, ht4]
          have hrec := gfBPop_rec (m := k + 1) (j := k + 1 - r) (by omega)
          rw [show k + 1 + 1 - (k + 1 - r) = r + 1 by omega,
            show k + 1 + 1 = k + 2 by omega] at hrec
          rw [hrec]; ring
        · have ht3 : PowerSeries.coeff r (PowerSeries.coeff k (x * (geomV * seriesCPop))) = 0 := by
            dsimp only [x]
            rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul, coeff_mul_range_pop, map_sum,
              Finset.sum_eq_zero, mul_zero]
            intro i hi; rw [Finset.mem_range] at hi; simp [geomV, show ¬ r ≤ k - i by omega]
          have ht4 : PowerSeries.coeff r
              (PowerSeries.coeff k (x * (geomV * substUV seriesBOnePop))) = 0 := by
            dsimp only [x]
            rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul, coeff_mul_range_pop, map_sum,
              Finset.sum_eq_zero, mul_zero]
            intro i hi; rw [Finset.mem_range] at hi
            simp [geomV, PowerSeries.coeff_monomial, show r ≠ k - i by omega]
          rw [ht3, ht4]; simp [x, triOnes, Bv0, hrk, show ¬ r + 1 ≤ k + 1 by omega]
  calc U * V * (1 - V) * (1 - U * V) * seriesBPop
      = (1 - V) * (1 - U * V) * (U * V * seriesBPop) := by ring
    _ = x * U * V * (((1 - V) * geomV) * ((1 - U * V) * geomUV)) +
          x * (1 - V) * (1 - U * V) * (seriesBPop - Bv0) +
          x * U * V * (1 - U * V) * (((1 - V) * geomV) * seriesCPop) +
          x * U * V * (1 - U * V) * (((1 - V) * geomV) * substUV seriesBOnePop) := by
          rw [hun, ← hgeomV_UV]; ring
    _ = _ := by rw [hV1, hUV1]; ring

/-- Cleared-denominator bivariate catalytic equation for `C(v, u)` in `𝐈(120, 201, 1010)`:
`u^2 v^2 (1 - v) (1 - u v) C(v, u) = x u^2 v^2 + x u v (1 - u v) (C(v, u) - C(v, 0)) +
x (1 - u v) (A(u v) - A(0) - u v A'(0)) + x u v (1 - u v) (B(v u, 1) - B(0, 0))`, where
`A'(0) = gfAPop 2` and `B(0, 0) = gfBPop 1 1`. -/
theorem catalytic_pop_seriesCPop :
    let V : PowerSeries (PowerSeries (PowerSeries ℚ)) := PowerSeries.X
    let U : PowerSeries (PowerSeries (PowerSeries ℚ)) := PowerSeries.C PowerSeries.X
    let x : PowerSeries (PowerSeries (PowerSeries ℚ)) :=
      PowerSeries.C (PowerSeries.C PowerSeries.X)
    let Cv0 := seriesCPop.map (PowerSeries.C.comp PowerSeries.constantCoeff)
    U ^ 2 * V ^ 2 * (1 - V) * (1 - U * V) * seriesCPop =
      x * U ^ 2 * V ^ 2 +
        x * U * V * (1 - U * V) * (seriesCPop - Cv0) +
        x * (1 - U * V) *
          (substUV seriesAPop - PowerSeries.C (PowerSeries.C (gfAPop 1)) -
            U * V * PowerSeries.C (PowerSeries.C (gfAPop 2))) +
        x * U * V * (1 - U * V) *
          (substUV seriesBOnePop - PowerSeries.C (PowerSeries.C (gfBPop 1 1))) := by
  intro V U x Cv0
  let geomV : PowerSeries (PowerSeries (PowerSeries ℚ)) := PowerSeries.mk fun _ ↦ 1
  let geomUV : PowerSeries (PowerSeries (PowerSeries ℚ)) :=
    PowerSeries.mk fun k ↦ PowerSeries.monomial k 1
  let triOnes : PowerSeries (PowerSeries (PowerSeries ℚ)) :=
    PowerSeries.mk fun k ↦ PowerSeries.mk fun r ↦ if r ≤ k then 1 else 0
  have hV1 : (1 - V) * geomV = 1 := one_sub_X_mul_ones
  have hUV1 : (1 - U * V) * geomUV = 1 := by
    apply PowerSeries.ext; intro k; rw [sub_mul, one_mul, map_sub,
      show U * V * geomUV = PowerSeries.X * (U * geomUV) by simp [U, V]; ring]
    cases k with
    | zero => simp [geomUV]
    | succ k =>
      apply PowerSeries.ext; intro r
      rw [map_sub, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_C_mul]
      cases r <;>
        simp [geomUV, PowerSeries.coeff_monomial, PowerSeries.coeff_zero_eq_constantCoeff_apply]
  have hgeomV_UV : geomV * geomUV = triOnes := by
    have htri : (1 - V) * triOnes = geomUV := by
      apply PowerSeries.ext; intro k; rw [sub_mul, one_mul, map_sub]
      apply PowerSeries.ext; intro r
      cases k with
      | zero => cases r <;> simp [V, triOnes, geomUV]
      | succ k =>
        rw [map_sub, PowerSeries.coeff_succ_X_mul]
        simp only [triOnes, geomUV, PowerSeries.coeff_mk, PowerSeries.coeff_monomial]
        split_ifs <;> first | (norm_num; done) | omega
    calc geomV * geomUV = ((1 - V) * geomV) * triOnes := by rw [← htri]; ring
      _ = triOnes := by rw [hV1, one_mul]
  have hUmul (f : PowerSeries (PowerSeries (PowerSeries ℚ))) (a b : ℕ) :
      PowerSeries.coeff b (PowerSeries.coeff a (U * V * f)) =
        if a = 0 ∨ b = 0 then 0 else PowerSeries.coeff (b - 1) (PowerSeries.coeff (a - 1) f) := by
    rw [show U * V * f = V * (U * f) by simp [U, V]; ring]; cases a with
    | zero =>
      rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul,
        show PowerSeries.constantCoeff V = 0 by simp [V], zero_mul]; simp
    | succ a => rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_C_mul]; cases b <;> simp
  let Ashifted : PowerSeries (PowerSeries ℚ) := PowerSeries.mk fun r ↦ gfAPop (r + 3)
  let Bshifted : PowerSeries (PowerSeries ℚ) :=
    PowerSeries.mk fun r ↦ ∑ i ∈ Finset.Icc 1 (r + 2), gfBPop (r + 2) i
  have hconst_mon (d : ℕ) (c : PowerSeries ℚ) :
      PowerSeries.constantCoeff (PowerSeries.monomial d c) = if d = 0 then c else 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_monomial]
    by_cases h : d = 0 <;> simp [h, eq_comm]
  have hA_eq : substUV seriesAPop - PowerSeries.C (PowerSeries.C (gfAPop 1)) -
      U * V * PowerSeries.C (PowerSeries.C (gfAPop 2)) =
      U ^ 2 * V ^ 2 * substUV Ashifted := by
    apply PowerSeries.ext; intro k; apply PowerSeries.ext; intro r
    rw [show U ^ 2 * V ^ 2 * substUV Ashifted = U * V * (U * V * substUV Ashifted) by ring]
    rcases k with _ | ⟨_ | k⟩
    · simp only [map_sub, hUmul, true_or, ↓reduceIte, coeff_substUV,
        PowerSeries.coeff_zero_C, coeff_seriesAPop, Nat.zero_add,
        PowerSeries.monomial_zero_eq_C_apply, sub_self, map_zero]
    · rcases r with _ | r
      · simp only [map_sub, hUmul, or_true, ↓reduceIte, sub_zero, coeff_substUV,
          PowerSeries.coeff_succ_C, coeff_seriesAPop]
        simp [hconst_mon]
      · simp only [map_sub, hUmul, Nat.add_eq_zero_iff, one_ne_zero, and_false, or_self,
          ↓reduceIte, Nat.add_sub_cancel, true_or]
        rcases r with _ | r
        · simp
        · simp [PowerSeries.coeff_monomial]
    · rcases r with _ | ⟨_ | r⟩
      · simp only [map_sub, hUmul, or_true, ↓reduceIte, sub_zero, coeff_substUV,
          PowerSeries.coeff_succ_C]
        simp [hconst_mon]
      · simp only [map_sub, hUmul, Nat.add_eq_zero_iff, one_ne_zero, and_false, or_self,
          ↓reduceIte, Nat.add_sub_cancel, or_true]
        simp [PowerSeries.coeff_monomial]
      · simp only [map_sub, hUmul, Nat.add_eq_zero_iff, one_ne_zero, and_false, or_self,
          ↓reduceIte, Nat.add_sub_cancel]
        simp [Ashifted, PowerSeries.coeff_monomial]
  have hB_eq : substUV seriesBOnePop - PowerSeries.C (PowerSeries.C (gfBPop 1 1)) =
      U * V * substUV Bshifted := by
    apply PowerSeries.ext; intro k; apply PowerSeries.ext; intro r
    rcases k with _ | k
    · simp only [map_sub, hUmul, true_or, ↓reduceIte, coeff_substUV, PowerSeries.coeff_zero_C,
        coeff_seriesBOnePop, PowerSeries.monomial_zero_eq_C_apply]
      simp
    · rcases r with _ | r
      · simp only [map_sub, hUmul, or_true, ↓reduceIte, coeff_substUV, PowerSeries.coeff_succ_C,
          sub_zero]
        simp [hconst_mon]
      · simp only [map_sub, hUmul, Nat.add_eq_zero_iff, one_ne_zero, and_false, or_self,
          ↓reduceIte, Nat.add_sub_cancel]
        simp [Bshifted, PowerSeries.coeff_monomial]
  have hun : U * V * seriesCPop =
      U * V * (x * triOnes) + x * (geomV * (seriesCPop - Cv0)) +
        U * V * (x * (geomV * substUV Ashifted)) +
        U * V * (x * (geomV * substUV Bshifted)) := by
    apply PowerSeries.ext; intro k; apply PowerSeries.ext; intro r
    rcases k with _ | k
    · simp only [map_add, hUmul, true_or, ↓reduceIte, zero_add, add_zero]
      dsimp only [x, Cv0]
      rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul, coeff_mul_range_pop,
        Finset.sum_range_one, show (0 - 0 : ℕ) = 0 from rfl,
        show PowerSeries.coeff 0 geomV = 1 by simp [geomV], one_mul, map_sub, map_sub,
        coeff_map_C_constantCoeff]
      rcases r with _ | r <;> simp
    · rcases r with _ | r
      · simp only [map_add, hUmul, or_true, ↓reduceIte, zero_add, add_zero]
        dsimp only [x, Cv0]
        rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul, coeff_mul_range_pop, map_sum,
          Finset.sum_eq_zero, mul_zero]
        intro i _
        rw [show PowerSeries.coeff i geomV = 1 by simp [geomV], one_mul, map_sub, map_sub,
          coeff_map_C_constantCoeff]
        simp
      · simp only [map_add, hUmul, Nat.add_eq_zero_iff, one_ne_zero, and_false, or_self,
          ↓reduceIte, Nat.add_sub_cancel, coeff_coeff_seriesCPop]
        by_cases hrk : r ≤ k
        · have ht1 : PowerSeries.coeff r (PowerSeries.coeff k (x * triOnes)) = PowerSeries.X := by
            simp [x, triOnes, hrk]
          have ht2 : PowerSeries.coeff (r + 1) (PowerSeries.coeff (k + 1)
              (x * (geomV * (seriesCPop - Cv0)))) =
              PowerSeries.X * ∑ s ∈ Finset.range (k + 1 - r), gfCPop (r + 2 + s) (s + 1) := by
            dsimp only [x]
            rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul, coeff_mul_range_pop, map_sum]
            congr 1
            have hsub_rg : Finset.range (k + 1 - r) ⊆ Finset.range (k + 2) :=
              Finset.range_mono (by omega)
            rw [← Finset.sum_subset hsub_rg]
            · refine Finset.sum_nbij' (fun i ↦ k - r - i) (fun s ↦ k - r - s)
                (fun i hi ↦ by rw [Finset.mem_range] at hi ⊢; omega)
                (fun s hs ↦ by rw [Finset.mem_range] at hs ⊢; omega)
                (fun i hi ↦ by rw [Finset.mem_range] at hi; omega)
                (fun s hs ↦ by rw [Finset.mem_range] at hs; omega)
                (fun i hi ↦ ?_)
              rw [Finset.mem_range] at hi; dsimp only [Cv0]
              rw [show PowerSeries.coeff i geomV = 1 by simp [geomV], one_mul, map_sub, map_sub,
                coeff_map_C_constantCoeff, ite_eq_right_iff.mpr (by omega), sub_zero,
                coeff_coeff_seriesCPop, ite_eq_left_iff.mpr (by omega)]
              exact congrArg₂ gfCPop (by omega) (by omega)
            · intro i hi hnot
              rw [Finset.mem_range] at hi hnot
              simp [geomV, Cv0, show ¬ r + 1 ≤ k + 1 - i by omega]
          have ht3 : PowerSeries.coeff r (PowerSeries.coeff k
              (x * (geomV * substUV Ashifted))) =
              PowerSeries.X * gfAPop (r + 3) := by
            dsimp only [x]
            rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul, coeff_mul_range_pop, map_sum,
              Finset.sum_eq_single (k - r)]
            · simp [geomV, Ashifted, show k - (k - r) = r by omega]
            · intro i hi hne; rw [Finset.mem_range] at hi
              simp [geomV, PowerSeries.coeff_monomial, show r ≠ k - i by omega]
            · intro hm; exact absurd (Finset.mem_range.mpr (by omega)) hm
          have ht4 : PowerSeries.coeff r (PowerSeries.coeff k
              (x * (geomV * substUV Bshifted))) =
              PowerSeries.X * ∑ i ∈ Finset.Icc 1 (r + 2), gfBPop (r + 2) i := by
            dsimp only [x]
            rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul, coeff_mul_range_pop, map_sum,
              Finset.sum_eq_single (k - r)]
            · simp [geomV, Bshifted, show k - (k - r) = r by omega]
            · intro i hi hne; rw [Finset.mem_range] at hi
              simp [geomV, PowerSeries.coeff_monomial, show r ≠ k - i by omega]
            · intro hm; exact absurd (Finset.mem_range.mpr (by omega)) hm
          rw [ite_eq_left_iff.mpr fun h ↦ absurd hrk h, ht1, ht2, ht3, ht4]
          have hrec := gfCPop_rec (m := k + 1) (j := k + 1 - r) (by omega) (by omega)
          rw [show k + 1 + 2 - (k + 1 - r) = r + 2 by omega,
            show k + 1 + 3 - (k + 1 - r) = r + 3 by omega] at hrec
          rw [hrec]
        · have ht2 : PowerSeries.coeff (r + 1) (PowerSeries.coeff (k + 1)
              (x * (geomV * (seriesCPop - Cv0)))) = 0 := by
            dsimp only [x]
            rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul, coeff_mul_range_pop, map_sum,
              Finset.sum_eq_zero, mul_zero]
            intro i hi; rw [Finset.mem_range] at hi
            simp [geomV, Cv0, show ¬ r + 1 ≤ k + 1 - i by omega]
          have ht3 : PowerSeries.coeff r (PowerSeries.coeff k
              (x * (geomV * substUV Ashifted))) = 0 := by
            dsimp only [x]
            rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul, coeff_mul_range_pop, map_sum,
              Finset.sum_eq_zero, mul_zero]
            intro i hi; rw [Finset.mem_range] at hi
            simp [geomV, PowerSeries.coeff_monomial, show r ≠ k - i by omega]
          have ht4 : PowerSeries.coeff r (PowerSeries.coeff k
              (x * (geomV * substUV Bshifted))) = 0 := by
            dsimp only [x]
            rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul, coeff_mul_range_pop, map_sum,
              Finset.sum_eq_zero, mul_zero]
            intro i hi; rw [Finset.mem_range] at hi
            simp [geomV, PowerSeries.coeff_monomial, show r ≠ k - i by omega]
          rw [ht2, ht3, ht4]; simp [x, triOnes, hrk]
  rw [hA_eq, hB_eq]
  calc U ^ 2 * V ^ 2 * (1 - V) * (1 - U * V) * seriesCPop
      = U * V * (1 - V) * (1 - U * V) * (U * V * seriesCPop) := by ring
    _ = x * U ^ 2 * V ^ 2 * (((1 - V) * geomV) * ((1 - U * V) * geomUV)) +
          x * U * V * (1 - U * V) * (((1 - V) * geomV) * (seriesCPop - Cv0)) +
          x * (1 - U * V) * (((1 - V) * geomV) *
            (U ^ 2 * V ^ 2 * substUV Ashifted)) +
          x * U * V * (1 - U * V) * (((1 - V) * geomV) *
            (U * V * substUV Bshifted)) := by
          rw [hun, ← hgeomV_UV]; ring
    _ = _ := by rw [hV1, hUV1]; ring

/-- Form of `catalytic_pop_seriesCPop` writing `A(0)`, `A'(0)`, and `B(0, 0)` explicitly via
`PowerSeries.constantCoeff` and `PowerSeries.derivative`. -/
theorem catalytic_pop_seriesCPop_deriv :
    let V : PowerSeries (PowerSeries (PowerSeries ℚ)) := PowerSeries.X
    let U : PowerSeries (PowerSeries (PowerSeries ℚ)) := PowerSeries.C PowerSeries.X
    let x : PowerSeries (PowerSeries (PowerSeries ℚ)) :=
      PowerSeries.C (PowerSeries.C PowerSeries.X)
    let Cv0 := seriesCPop.map (PowerSeries.C.comp PowerSeries.constantCoeff)
    U ^ 2 * V ^ 2 * (1 - V) * (1 - U * V) * seriesCPop =
      x * U ^ 2 * V ^ 2 +
        x * U * V * (1 - U * V) * (seriesCPop - Cv0) +
        x * (1 - U * V) *
          (substUV seriesAPop -
            PowerSeries.C (PowerSeries.C (PowerSeries.constantCoeff seriesAPop)) -
            U * V * PowerSeries.C (PowerSeries.C
              (PowerSeries.constantCoeff (PowerSeries.derivative seriesAPop)))) +
        x * U * V * (1 - U * V) *
          (substUV seriesBOnePop -
            PowerSeries.C (PowerSeries.C (PowerSeries.constantCoeff seriesBOnePop))) := by
  simpa only [constantCoeff_seriesAPop, constantCoeff_derivative_seriesAPop,
    constantCoeff_seriesBOnePop] using catalytic_pop_seriesCPop

/-! ### 2. Verified initial terms for `𝐈_n(120, 201, 1010)` (`1 ≤ n ≤ 20`) -/

private def listTabulateAux {α : Type*} (f : ℕ → α) : ℕ → ℕ → List α
  | _, 0 => []
  | i, n + 1 => f i :: listTabulateAux f (i + 1) n

private def listTabulate {α : Type*} (n : ℕ) (f : ℕ → α) : List α :=
  listTabulateAux f 0 n

private lemma getD_listTabulateAux {α : Type*} (f : ℕ → α) (start len k : ℕ) (d : α)
    (hk : k < len) : (listTabulateAux f start len).getD k d = f (start + k) := by
  induction len generalizing start k with
  | zero => omega
  | succ len ih =>
    cases k with
    | zero => simp [listTabulateAux]
    | succ k =>
      simp only [listTabulateAux, List.getD_cons_succ]
      rw [ih (start + 1) k (by omega), show start + 1 + k = start + (k + 1) by omega]

private lemma getD_listTabulate {α : Type*} (n : ℕ) (f : ℕ → α) (k : ℕ) (d : α) (hk : k < n) :
    (listTabulate n f).getD k d = f k := by
  simpa [listTabulate] using getD_listTabulateAux f 0 n k d hk

private def prefixSumsAux (acc : ℕ) : List ℕ → List ℕ
  | [] => [acc]
  | x :: xs => acc :: prefixSumsAux (acc + x) xs

private lemma getD_prefixSumsAux (acc : ℕ) (l : List ℕ) {j : ℕ} (hj : j ≤ l.length) :
    (prefixSumsAux acc l).getD j 0 = acc + (l.take j).sum := by
  induction l generalizing acc j with
  | nil =>
    have hj0 : j = 0 := by simp at hj; omega
    subst hj0; simp [prefixSumsAux]
  | cons x xs ih =>
    cases j with
    | zero => simp [prefixSumsAux]
    | succ j =>
      simp only [prefixSumsAux, List.getD_cons_succ, List.take_succ_cons, List.sum_cons]
      rw [ih (acc + x) (by simp at hj; omega)]
      omega

private lemma length_listTabulateAux {α : Type*} (f : ℕ → α) (start len : ℕ) :
    (listTabulateAux f start len).length = len := by
  induction len generalizing start with
  | zero => rfl
  | succ len ih => simp [listTabulateAux, ih]

private lemma take_listTabulate_sum (n : ℕ) (g : ℕ → ℕ) {j : ℕ} (hj : j ≤ n) :
    ((listTabulate n g).take j).sum = ((List.range j).map g).sum := by
  have heq : (listTabulate n g).take j = (List.range j).map g := by
    refine List.ext_getElem (by simp [listTabulate, length_listTabulateAux]; omega)
      fun k hk₁ hk₂ ↦ ?_
    simp only [List.length_take, listTabulate, length_listTabulateAux, lt_min_iff] at hk₁
    rw [List.getElem_take, List.getElem_map, List.getElem_range]
    have h1 := getD_listTabulate n g k 0 (by omega)
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by
      simp [listTabulate, length_listTabulateAux]; omega)] at h1
    exact h1
  rw [heq]

private def rowSumIco1Aux : ℕ → List ℕ → ℕ
  | 0, _ => 0
  | _, [] => 0
  | n + 1, x :: xs => x + rowSumIco1Aux n xs

private def rowSumIco1 (r : ℕ) (row : List ℕ) : ℕ :=
  rowSumIco1Aux r (row.drop 1)

private lemma rowSumIco1Aux_eq (n : ℕ) (l : List ℕ) :
    rowSumIco1Aux n l = ((List.range n).map fun k ↦ l.getD k 0).sum := by
  induction n generalizing l with
  | zero => simp [rowSumIco1Aux]
  | succ n ih =>
    cases l with
    | nil =>
      simp only [rowSumIco1Aux]
      exact (List.sum_eq_zero fun x hx ↦ by
        simp only [List.mem_map, List.mem_range] at hx
        rcases hx with ⟨k, _, rfl⟩; simp).symm
    | cons x xs =>
      simp only [rowSumIco1Aux, List.range_succ_eq_map, List.map_cons, List.sum_cons,
        List.getD_cons_zero, List.map_map]
      rw [ih xs]; rfl

private lemma rowSumIco1_eq (r : ℕ) (row : List ℕ) :
    rowSumIco1 r row = ((List.Ico 1 (r + 1)).map fun i ↦ row.getD i 0).sum := by
  rw [rowSumIco1, rowSumIco1Aux_eq]
  have hico : List.Ico 1 (r + 1) = (List.range r).map (1 + ·) := by
    rw [← List.Ico.zero_bot, List.Ico.map_add, Nat.zero_add]
  rw [hico, List.map_map]; congr 1; ext k
  simp [List.getD_eq_getElem?_getD, Nat.add_comm]

private def dpStepABC (st : List ℕ × List (List ℕ) × List (List ℕ)) :
    List ℕ × List (List ℕ) × List (List ℕ) :=
  let a := st.1; let b := st.2.1; let c := st.2.2
  let rowSums : List ℕ := listTabulate 22 fun r ↦ rowSumIco1 r (b.getD r [])
  let diagSums : List (List ℕ) := listTabulate 22 fun r ↦
    prefixSumsAux 0
      (listTabulate (21 - r) fun k ↦ (c.getD (r + k) []).getD (k + 1) 0)
  let a' : List ℕ := listTabulate 22 fun m ↦ a.getD (m + 1) 0 + rowSums.getD m 0
  let b' : List (List ℕ) := listTabulate 22 fun m ↦
    let bNext := b.getD (m + 1) []
    listTabulate (m + 1) fun j ↦
      if 1 ≤ j then
        (diagSums.getD (m + 1 - j) []).getD j 0 + bNext.getD j 0 +
          rowSums.getD (m + 1 - j) 0
      else 0
  let c' : List (List ℕ) := listTabulate 22 fun m ↦
    listTabulate (m + 1) fun j ↦
      if 1 ≤ j then
        (diagSums.getD (m + 2 - j) []).getD j 0 + a.getD (m + 3 - j) 0 +
          rowSums.getD (m + 2 - j) 0
      else 0
  (a', b', c')

private def dpInitABC : List ℕ × List (List ℕ) × List (List ℕ) :=
  (List.replicate 22 1, List.replicate 22 (List.replicate 22 1),
    List.replicate 22 (List.replicate 22 1))

private lemma getD_ofFn_eq {α : Type*} {n : ℕ} (f : Fin n → α) (k : ℕ) (d : α) (hk : k < n) :
    (List.ofFn f).getD k d = f ⟨k, hk⟩ := by simp [List.getD_eq_getElem?_getD, hk]

private lemma getD_rep_eq {α : Type*} (n : ℕ) (x d : α) {k : ℕ} (hk : k < n) :
    (List.replicate n x).getD k d = x := by simp [List.getD_eq_getElem?_getD, hk]

private lemma dpStepABC_correct (d : ℕ) :
    (∀ m : ℕ, 1 ≤ m → d + m ≤ 20 →
      PowerSeries.coeff (d + 1) (gfAPop m) = (((dpStepABC^[d] dpInitABC).1.getD m 0) : ℚ)) ∧
    (∀ m j : ℕ, 1 ≤ j → j ≤ m → d + m ≤ 20 →
      PowerSeries.coeff (d + 1) (gfBPop m j) =
        ((((dpStepABC^[d] dpInitABC).2.1.getD m []).getD j 0) : ℚ)) ∧
    (∀ m j : ℕ, 1 ≤ j → j ≤ m → d + m ≤ 19 →
      PowerSeries.coeff (d + 1) (gfCPop m j) =
        ((((dpStepABC^[d] dpInitABC).2.2.getD m []).getD j 0) : ℚ)) := by
  induction d with
  | zero =>
    refine ⟨fun m _ _ ↦ ?_, fun m j _ hjm _ ↦ ?_, fun m j hj hjm _ ↦ ?_⟩
    · rw [Function.iterate_zero_apply, gfAPop_rec m, dpInitABC, getD_rep_eq 22 1 0 (by omega)]
      simp
    · rw [Function.iterate_zero_apply, gfBPop_rec hjm, dpInitABC]
      rw [getD_rep_eq 22 _ [] (by omega), getD_rep_eq 22 1 0 (by omega)]; simp
    · rw [Function.iterate_zero_apply, gfCPop_rec hj hjm, dpInitABC]
      rw [getD_rep_eq 22 _ [] (by omega), getD_rep_eq 22 1 0 (by omega)]; simp
  | succ d ih =>
    rcases ih with ⟨ihA, ihB, ihC⟩
    refine ⟨fun m _ _ ↦ ?_, fun m j hj hjm _ ↦ ?_, fun m j hj hjm _ ↦ ?_⟩
    · rw [Function.iterate_succ_apply', dpStepABC, getD_listTabulate 22 _ m 0 (by omega),
        getD_listTabulate 22 _ m 0 (by omega), rowSumIco1_eq, gfAPop_rec m]
      simp only [map_add, PowerSeries.coeff_X, show (if d + 1 + 1 = 1 then (1 : ℚ) else 0) = 0 by
        simp, zero_add, PowerSeries.coeff_succ_X_mul, map_sum, Nat.cast_add]
      rw [ihA (m + 1) (by omega) (by omega), sum_Ico_one_eq_Icc_ring, Nat.cast_sum]
      congr 1; exact Finset.sum_congr rfl fun i hi ↦
        ihB m i (Finset.mem_Icc.mp hi).1 (Finset.mem_Icc.mp hi).2 (by omega)
    · rw [Function.iterate_succ_apply', dpStepABC, getD_listTabulate 22 _ m [] (by omega),
        getD_listTabulate (m + 1) _ j 0 (by omega), ite_eq_left_iff.mpr fun h ↦ absurd hj h,
        getD_listTabulate 22 _ (m + 1 - j) [] (by omega),
        getD_prefixSumsAux 0 _ (by simp [listTabulate, length_listTabulateAux]; omega),
        zero_add, take_listTabulate_sum (21 - (m + 1 - j))
          (fun k ↦ ((dpStepABC^[d] dpInitABC).2.2.getD (m + 1 - j + k) []).getD (k + 1) 0)
          (by omega),
        getD_listTabulate 22 _ (m + 1 - j) 0 (by omega), rowSumIco1_eq, gfBPop_rec hjm]
      simp only [map_add, PowerSeries.coeff_X, show (if d + 1 + 1 = 1 then (1 : ℚ) else 0) = 0 by
        simp, zero_add, PowerSeries.coeff_succ_X_mul, map_sum, Nat.cast_add]
      rw [sum_range_map_eq_finset, Nat.cast_sum, ihB (m + 1) j hj (by omega) (by omega),
        sum_Ico_one_eq_Icc_ring, Nat.cast_sum]
      refine congrArg₂ (· + ·) (congrArg₂ (· + ·) (Finset.sum_congr rfl fun k hk ↦ ?_) rfl)
        (Finset.sum_congr rfl fun i hi ↦ ?_)
      · rw [Finset.mem_range] at hk
        exact ihC (m + 1 - j + k) (k + 1) (by omega) (by omega) (by omega)
      · exact ihB (m + 1 - j) i (Finset.mem_Icc.mp hi).1 (Finset.mem_Icc.mp hi).2 (by omega)
    · rw [Function.iterate_succ_apply', dpStepABC, getD_listTabulate 22 _ m [] (by omega),
        getD_listTabulate (m + 1) _ j 0 (by omega), ite_eq_left_iff.mpr fun h ↦ absurd hj h,
        getD_listTabulate 22 _ (m + 2 - j) [] (by omega),
        getD_prefixSumsAux 0 _ (by simp [listTabulate, length_listTabulateAux]; omega),
        zero_add, take_listTabulate_sum (21 - (m + 2 - j))
          (fun k ↦ ((dpStepABC^[d] dpInitABC).2.2.getD (m + 2 - j + k) []).getD (k + 1) 0)
          (by omega),
        getD_listTabulate 22 _ (m + 2 - j) 0 (by omega), rowSumIco1_eq, gfCPop_rec hj hjm]
      simp only [map_add, PowerSeries.coeff_X, show (if d + 1 + 1 = 1 then (1 : ℚ) else 0) = 0 by
        simp, zero_add, PowerSeries.coeff_succ_X_mul, map_sum, Nat.cast_add]
      rw [sum_range_map_eq_finset, Nat.cast_sum, ihA (m + 3 - j) (by omega) (by omega),
        sum_Ico_one_eq_Icc_ring, Nat.cast_sum]
      refine congrArg₂ (· + ·) (congrArg₂ (· + ·) (Finset.sum_congr rfl fun k hk ↦ ?_) rfl)
        (Finset.sum_congr rfl fun i hi ↦ ?_)
      · rw [Finset.mem_range] at hk
        exact ihC (m + 2 - j + k) (k + 1) (by omega) (by omega) (by omega)
      · exact ihB (m + 2 - j) i (Finset.mem_Icc.mp hi).1 (Finset.mem_Icc.mp hi).2 (by omega)

private def dpCoeffListAuxABC : ℕ → List ℕ × List (List ℕ) × List (List ℕ) → List ℕ
  | 0, _ => []
  | n + 1, st => st.1.getD 1 0 :: dpCoeffListAuxABC n (dpStepABC st)

private lemma getD_dpCoeffListAuxABC (n : ℕ)
    (st : List ℕ × List (List ℕ) × List (List ℕ)) {k : ℕ} (hk : k < n) :
    (dpCoeffListAuxABC n st).getD k 0 = (dpStepABC^[k] st).1.getD 1 0 := by
  induction n generalizing st k with
  | zero => omega
  | succ n ih =>
    cases k with
    | zero => simp [dpCoeffListAuxABC]
    | succ k =>
      simp only [dpCoeffListAuxABC, List.getD_cons_succ, Function.iterate_succ_apply]
      exact ih (dpStepABC st) (Nat.lt_of_succ_lt_succ hk)

private lemma dpCoeffListABC_eq :
    dpCoeffListAuxABC 20 dpInitABC =
      [1, 2, 6, 23, 101, 485, 2488, 13414, 75126, 433546, 2563335, 15461646, 94835817,
        589997530, 3715451178, 23645541066, 151874732111, 983428159871, 6413887925931,
        42100271440339] := by decide

/-- All 20 printed coefficients (`1 ≤ n ≤ 20`) of `A(0) = gfAPop 1` in Subsection 4.2. -/
theorem coeff_gfAPop_one_initial :
    PowerSeries.coeff 1 (gfAPop 1) = 1 ∧ PowerSeries.coeff 2 (gfAPop 1) = 2 ∧
    PowerSeries.coeff 3 (gfAPop 1) = 6 ∧ PowerSeries.coeff 4 (gfAPop 1) = 23 ∧
    PowerSeries.coeff 5 (gfAPop 1) = 101 ∧ PowerSeries.coeff 6 (gfAPop 1) = 485 ∧
    PowerSeries.coeff 7 (gfAPop 1) = 2488 ∧ PowerSeries.coeff 8 (gfAPop 1) = 13414 ∧
    PowerSeries.coeff 9 (gfAPop 1) = 75126 ∧ PowerSeries.coeff 10 (gfAPop 1) = 433546 ∧
    PowerSeries.coeff 11 (gfAPop 1) = 2563335 ∧ PowerSeries.coeff 12 (gfAPop 1) = 15461646 ∧
    PowerSeries.coeff 13 (gfAPop 1) = 94835817 ∧ PowerSeries.coeff 14 (gfAPop 1) = 589997530 ∧
    PowerSeries.coeff 15 (gfAPop 1) = 3715451178 ∧
    PowerSeries.coeff 16 (gfAPop 1) = 23645541066 ∧
    PowerSeries.coeff 17 (gfAPop 1) = 151874732111 ∧
    PowerSeries.coeff 18 (gfAPop 1) = 983428159871 ∧
    PowerSeries.coeff 19 (gfAPop 1) = 6413887925931 ∧
    PowerSeries.coeff 20 (gfAPop 1) = 42100271440339 := by
  have hc (k v : ℕ) (hk : k < 20)
      (hv : ([1, 2, 6, 23, 101, 485, 2488, 13414, 75126, 433546, 2563335, 15461646, 94835817,
        589997530, 3715451178, 23645541066, 151874732111, 983428159871, 6413887925931,
        42100271440339] : List ℕ).getD k 0 = v) :
      PowerSeries.coeff (k + 1) (gfAPop 1) = v := by
    rw [(dpStepABC_correct k).1 1 le_rfl (by omega), ← getD_dpCoeffListAuxABC 20 dpInitABC hk,
      dpCoeffListABC_eq, hv]
  exact ⟨hc 0 1 (by omega) rfl, hc 1 2 (by omega) rfl, hc 2 6 (by omega) rfl,
    hc 3 23 (by omega) rfl, hc 4 101 (by omega) rfl, hc 5 485 (by omega) rfl,
    hc 6 2488 (by omega) rfl, hc 7 13414 (by omega) rfl, hc 8 75126 (by omega) rfl,
    hc 9 433546 (by omega) rfl, hc 10 2563335 (by omega) rfl, hc 11 15461646 (by omega) rfl,
    hc 12 94835817 (by omega) rfl, hc 13 589997530 (by omega) rfl,
    hc 14 3715451178 (by omega) rfl, hc 15 23645541066 (by omega) rfl,
    hc 16 151874732111 (by omega) rfl, hc 17 983428159871 (by omega) rfl,
    hc 18 6413887925931 (by omega) rfl, hc 19 42100271440339 (by omega) rfl⟩

/-- Initial cardinalities `1, 2, …, 42100271440339` of pop-stack sortable inversion sequences
`|𝐈_n(120, 201, 1010)|` for all 20 printed degrees `1 ≤ n ≤ 20`. -/
theorem card_invSeqsAvoiding_patPop_initial :
    (invSeqsAvoiding 1 patPop).card = 1 ∧ (invSeqsAvoiding 2 patPop).card = 2 ∧
    (invSeqsAvoiding 3 patPop).card = 6 ∧ (invSeqsAvoiding 4 patPop).card = 23 ∧
    (invSeqsAvoiding 5 patPop).card = 101 ∧ (invSeqsAvoiding 6 patPop).card = 485 ∧
    (invSeqsAvoiding 7 patPop).card = 2488 ∧ (invSeqsAvoiding 8 patPop).card = 13414 ∧
    (invSeqsAvoiding 9 patPop).card = 75126 ∧ (invSeqsAvoiding 10 patPop).card = 433546 ∧
    (invSeqsAvoiding 11 patPop).card = 2563335 ∧
    (invSeqsAvoiding 12 patPop).card = 15461646 ∧
    (invSeqsAvoiding 13 patPop).card = 94835817 ∧
    (invSeqsAvoiding 14 patPop).card = 589997530 ∧
    (invSeqsAvoiding 15 patPop).card = 3715451178 ∧
    (invSeqsAvoiding 16 patPop).card = 23645541066 ∧
    (invSeqsAvoiding 17 patPop).card = 151874732111 ∧
    (invSeqsAvoiding 18 patPop).card = 983428159871 ∧
    (invSeqsAvoiding 19 patPop).card = 6413887925931 ∧
    (invSeqsAvoiding 20 patPop).card = 42100271440339 := by
  rcases coeff_gfAPop_one_initial with
    ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20⟩
  have s {n m : ℕ} (hn : 1 ≤ n) (hc : PowerSeries.coeff n (gfAPop 1) = (m : ℚ)) :
      (invSeqsAvoiding n patPop).card = m := by
    rw [coeff_gfAPop_one hn] at hc; exact_mod_cast hc
  exact ⟨s (by omega) h1, s (by omega) h2, s (by omega) h3, s (by omega) h4,
    s (by omega) h5, s (by omega) h6, s (by omega) h7, s (by omega) h8, s (by omega) h9,
    s (by omega) h10, s (by omega) h11, s (by omega) h12, s (by omega) h13, s (by omega) h14,
    s (by omega) h15, s (by omega) h16, s (by omega) h17, s (by omega) h18, s (by omega) h19,
    s (by omega) h20⟩

/-- Initial cardinalities of canonical `Combinatorics.InversionSequence n` avoiding
`{120, 201, 1010}` for all 20 printed degrees `1 ≤ n ≤ 20`. -/
theorem card_canonicalInvSeqsAvoiding_patPop_initial :
    (canonicalInvSeqsAvoiding 1 patPop).card = 1 ∧
    (canonicalInvSeqsAvoiding 2 patPop).card = 2 ∧
    (canonicalInvSeqsAvoiding 3 patPop).card = 6 ∧
    (canonicalInvSeqsAvoiding 4 patPop).card = 23 ∧
    (canonicalInvSeqsAvoiding 5 patPop).card = 101 ∧
    (canonicalInvSeqsAvoiding 6 patPop).card = 485 ∧
    (canonicalInvSeqsAvoiding 7 patPop).card = 2488 ∧
    (canonicalInvSeqsAvoiding 8 patPop).card = 13414 ∧
    (canonicalInvSeqsAvoiding 9 patPop).card = 75126 ∧
    (canonicalInvSeqsAvoiding 10 patPop).card = 433546 ∧
    (canonicalInvSeqsAvoiding 11 patPop).card = 2563335 ∧
    (canonicalInvSeqsAvoiding 12 patPop).card = 15461646 ∧
    (canonicalInvSeqsAvoiding 13 patPop).card = 94835817 ∧
    (canonicalInvSeqsAvoiding 14 patPop).card = 589997530 ∧
    (canonicalInvSeqsAvoiding 15 patPop).card = 3715451178 ∧
    (canonicalInvSeqsAvoiding 16 patPop).card = 23645541066 ∧
    (canonicalInvSeqsAvoiding 17 patPop).card = 151874732111 ∧
    (canonicalInvSeqsAvoiding 18 patPop).card = 983428159871 ∧
    (canonicalInvSeqsAvoiding 19 patPop).card = 6413887925931 ∧
    (canonicalInvSeqsAvoiding 20 patPop).card = 42100271440339 := by
  simpa only [card_canonicalInvSeqsAvoiding] using card_invSeqsAvoiding_patPop_initial

/-! ### 3. Subsection 4.3 subtree generating functions and initial terms for depth `2` -/

/-- Subtree generating function `A_m(x)` for `a_m = 0^m` in `𝐈(120, 201, 210, 1010)`. -/
noncomputable def gfAPopD2 (m : ℕ) : PowerSeries ℚ := subtreeGF patPopD2 (gtA m)

@[simp, grind =] theorem constantCoeff_gfAPopD2 (m : ℕ) :
    PowerSeries.constantCoeff (gfAPopD2 m) = 0 := constantCoeff_subtreeGF patPopD2 (gtA m)

/-- For `n ≥ 1`, the `x^n` coefficient of `gfAPopD2 1` equals `|𝐈_n(120, 201, 210, 1010)|`. -/
theorem coeff_gfAPopD2_one {n : ℕ} (hn : 1 ≤ n) :
    PowerSeries.coeff n (gfAPopD2 1) = ((invSeqsAvoiding n patPopD2).card : ℚ) := by
  rw [gfAPopD2, show gtA 1 = [0] from rfl]
  exact subtreeGF_zero_root patPopD2 (gtA_avoids_patPopD2 1) hn

/-- For `n ≥ 1`, the `x^n` coefficient of `gfAPopD2 1` equals the canonical
`Combinatorics.InversionSequence n` count avoiding `{120, 201, 210, 1010}`. -/
theorem coeff_gfAPopD2_one_canonical {n : ℕ} (hn : 1 ≤ n) :
    PowerSeries.coeff n (gfAPopD2 1) = ((canonicalInvSeqsAvoiding n patPopD2).card : ℚ) := by
  rw [coeff_gfAPopD2_one hn, card_canonicalInvSeqsAvoiding]

/-- Subtree generating function `B_{m, j}(x)` for `b_{m, j} = 0^m j` in
`𝐈(120, 201, 210, 1010)`. -/
noncomputable def gfBPopD2 (m j : ℕ) : PowerSeries ℚ := subtreeGF patPopD2 (gtB m j)

theorem gfBPopD2_def (m j : ℕ) : gfBPopD2 m j = subtreeGF patPopD2 (gtB m j) := rfl

@[simp, grind =] theorem constantCoeff_gfBPopD2 (m j : ℕ) :
    PowerSeries.constantCoeff (gfBPopD2 m j) = 0 := constantCoeff_subtreeGF patPopD2 (gtB m j)

/-- Subtree generating function `C_m(x)` for `c_m = 0^m 1 0` in `𝐈(120, 201, 210, 1010)`. -/
noncomputable def gfCPopD2 (m : ℕ) : PowerSeries ℚ := subtreeGF patPopD2 (gtCD2 m)

theorem gfCPopD2_def (m : ℕ) : gfCPopD2 m = subtreeGF patPopD2 (gtCD2 m) := rfl

@[simp, grind =] theorem constantCoeff_gfCPopD2 (m : ℕ) :
    PowerSeries.constantCoeff (gfCPopD2 m) = 0 := constantCoeff_subtreeGF patPopD2 (gtCD2 m)

/-- Recurrence `A_m(x) = x + x A_{m+1}(x) + x ∑_{i=1}^m B_{m, i}(x)` in
`𝐈(120, 201, 210, 1010)`. -/
theorem gfAPopD2_rec (m : ℕ) :
    gfAPopD2 m = PowerSeries.X + PowerSeries.X * gfAPopD2 (m + 1) +
      PowerSeries.X * ∑ i ∈ Finset.Icc 1 m, gfBPopD2 m i := by
  have h := (succession_rule_popD2_gtA m).subtreeGF_eq
  simp only [List.map_cons, List.sum_cons, List.map_map] at h
  have hsum : ((List.Ico 1 (m + 1)).map (subtreeGF patPopD2 ∘ gtB m)).sum =
      ∑ i ∈ Finset.Icc 1 m, gfBPopD2 m i := sum_Ico_one_eq_Icc_ring m (gfBPopD2 m)
  rw [gfAPopD2, h, hsum, mul_add]
  change PowerSeries.X + (PowerSeries.X * gfAPopD2 (m + 1) + _) = _
  ring

/-- Recurrence for `B_{m, j}(x)` (`j ≤ m`) in `𝐈(120, 201, 210, 1010)`. -/
theorem gfBPopD2_rec {m j : ℕ} (hjm : j ≤ m) :
    gfBPopD2 m j = PowerSeries.X +
      PowerSeries.X * ((j : PowerSeries ℚ) * gfCPopD2 (m + 1 - j)) +
      PowerSeries.X * gfBPopD2 (m + 1) j +
      PowerSeries.X * ∑ i ∈ Finset.Icc 1 (m + 1 - j), gfBPopD2 (m + 1 - j) i := by
  have h := (succession_rule_popD2_gtB hjm).subtreeGF_eq
  simp only [List.map_append, List.map_replicate, List.sum_append, List.sum_replicate,
    List.map_singleton, List.sum_singleton, List.map_map, nsmul_eq_mul] at h
  have hsum2 : ((List.Ico 1 (m + 2 - j)).map (subtreeGF patPopD2 ∘ gtB (m + 1 - j))).sum =
      ∑ i ∈ Finset.Icc 1 (m + 1 - j), gfBPopD2 (m + 1 - j) i := by
    rw [show m + 2 - j = m + 1 - j + 1 by omega]; exact sum_Ico_one_eq_Icc_ring _ _
  rw [gfBPopD2, h, hsum2, ← gfCPopD2_def, ← gfBPopD2_def]; simp only [mul_add]; ring

/-- Recurrence for `C_m(x)` (`1 ≤ m`) in `𝐈(120, 201, 210, 1010)`. -/
theorem gfCPopD2_rec {m : ℕ} (hm : 1 ≤ m) :
    gfCPopD2 m = PowerSeries.X + PowerSeries.X * gfCPopD2 (m + 1) +
      PowerSeries.X * gfAPopD2 (m + 2) +
      PowerSeries.X * ∑ i ∈ Finset.Icc 1 (m + 1), gfBPopD2 (m + 1) i := by
  have h := (succession_rule_popD2_gtCD2 hm).subtreeGF_eq
  simp only [List.map_cons, List.sum_cons, List.map_map] at h
  have hsum : ((List.Ico 1 (m + 2)).map (subtreeGF patPopD2 ∘ gtB (m + 1))).sum =
      ∑ i ∈ Finset.Icc 1 (m + 1), gfBPopD2 (m + 1) i :=
    sum_Ico_one_eq_Icc_ring (m + 1) (gfBPopD2 (m + 1))
  rw [gfCPopD2, h, hsum, ← gfCPopD2_def]; change _ = _
  simp only [show subtreeGF patPopD2 (gtA (m + 2)) = gfAPopD2 (m + 2) from rfl, mul_add]; ring

private def dpStepPopD2 (st : List ℕ × List (List ℕ) × List ℕ) :
    List ℕ × List (List ℕ) × List ℕ :=
  let a := st.1; let b := st.2.1; let c := st.2.2
  let a' : List ℕ := List.ofFn fun m : Fin 12 ↦
    a.getD (m.1 + 1) 0 + ((List.Ico 1 (m.1 + 1)).map fun i ↦ (b.getD m.1 []).getD i 0).sum
  let b' : List (List ℕ) := List.ofFn fun m : Fin 12 ↦ List.ofFn fun j : Fin 12 ↦
    if 1 ≤ j.1 ∧ j.1 ≤ m.1 then
      j.1 * c.getD (m.1 + 1 - j.1) 0 + (b.getD (m.1 + 1) []).getD j.1 0 +
        ((List.Ico 1 (m.1 + 2 - j.1)).map fun i ↦ (b.getD (m.1 + 1 - j.1) []).getD i 0).sum
    else 0
  let c' : List ℕ := List.ofFn fun m : Fin 12 ↦
    if 1 ≤ m.1 then
      c.getD (m.1 + 1) 0 + a.getD (m.1 + 2) 0 +
        ((List.Ico 1 (m.1 + 2)).map fun i ↦ (b.getD (m.1 + 1) []).getD i 0).sum
    else 0
  (a', b', c')

private def dpInitPopD2 : List ℕ × List (List ℕ) × List ℕ :=
  (List.replicate 12 1, List.replicate 12 (List.replicate 12 1), List.replicate 12 1)

private lemma dpStepPopD2_correct (d : ℕ) :
    (∀ m : ℕ, 1 ≤ m → d + m ≤ 10 →
      PowerSeries.coeff (d + 1) (gfAPopD2 m) = (((dpStepPopD2^[d] dpInitPopD2).1.getD m 0) : ℚ)) ∧
    (∀ m j : ℕ, 1 ≤ j → j ≤ m → d + m ≤ 10 →
      PowerSeries.coeff (d + 1) (gfBPopD2 m j) =
        ((((dpStepPopD2^[d] dpInitPopD2).2.1.getD m []).getD j 0) : ℚ)) ∧
    (∀ m : ℕ, 1 ≤ m → d + m ≤ 9 →
      PowerSeries.coeff (d + 1) (gfCPopD2 m) =
        (((dpStepPopD2^[d] dpInitPopD2).2.2.getD m 0) : ℚ)) := by
  induction d with
  | zero =>
    refine ⟨fun m _ _ ↦ ?_, fun m j _ hjm _ ↦ ?_, fun m hm _ ↦ ?_⟩
    · rw [Function.iterate_zero_apply, gfAPopD2_rec m, dpInitPopD2, getD_rep_eq 12 1 0 (by omega)]
      simp
    · rw [Function.iterate_zero_apply, gfBPopD2_rec hjm, dpInitPopD2]
      rw [getD_rep_eq 12 _ [] (by omega), getD_rep_eq 12 1 0 (by omega)]; simp
    · rw [Function.iterate_zero_apply, gfCPopD2_rec hm, dpInitPopD2]
      rw [getD_rep_eq 12 1 0 (by omega)]; simp
  | succ d ih =>
    rcases ih with ⟨ihA, ihB, ihC⟩
    refine ⟨fun m _ _ ↦ ?_, fun m j hj hjm _ ↦ ?_, fun m hm _ ↦ ?_⟩
    · rw [Function.iterate_succ_apply', dpStepPopD2, getD_ofFn_eq _ m 0 (by omega), gfAPopD2_rec m]
      simp only [map_add, PowerSeries.coeff_X, show (if d + 1 + 1 = 1 then (1 : ℚ) else 0) = 0 by
        simp, zero_add, PowerSeries.coeff_succ_X_mul, map_sum, Nat.cast_add]
      rw [ihA (m + 1) (by omega) (by omega), sum_Ico_one_eq_Icc_ring, Nat.cast_sum]
      congr 1; exact Finset.sum_congr rfl fun i hi ↦
        ihB m i (Finset.mem_Icc.mp hi).1 (Finset.mem_Icc.mp hi).2 (by omega)
    · rw [Function.iterate_succ_apply', dpStepPopD2, getD_ofFn_eq _ m [] (by omega),
        getD_ofFn_eq _ j 0 (by omega), ite_eq_left_iff.mpr fun h ↦ absurd ⟨hj, hjm⟩ h,
        gfBPopD2_rec hjm]
      simp only [map_add, PowerSeries.coeff_X, show (if d + 1 + 1 = 1 then (1 : ℚ) else 0) = 0 by
        simp, zero_add, PowerSeries.coeff_succ_X_mul, ← map_natCast PowerSeries.C,
        PowerSeries.coeff_C_mul, map_sum, Nat.cast_add, Nat.cast_mul]
      rw [ihC (m + 1 - j) (by omega) (by omega), ihB (m + 1) j hj (by omega) (by omega),
        show List.Ico 1 (m + 2 - j) = List.Ico 1 (m + 1 - j + 1) by
          rw [show m + 1 - j + 1 = m + 2 - j by omega], sum_Ico_one_eq_Icc_ring, Nat.cast_sum]
      refine congrArg₂ (· + ·) rfl (Finset.sum_congr rfl fun i hi ↦
        ihB (m + 1 - j) i (Finset.mem_Icc.mp hi).1 (Finset.mem_Icc.mp hi).2 (by omega))
    · rw [Function.iterate_succ_apply', dpStepPopD2, getD_ofFn_eq _ m 0 (by omega),
        ite_eq_left_iff.mpr fun h ↦ absurd hm h, gfCPopD2_rec hm]
      simp only [map_add, PowerSeries.coeff_X, show (if d + 1 + 1 = 1 then (1 : ℚ) else 0) = 0 by
        simp, zero_add, PowerSeries.coeff_succ_X_mul, map_sum, Nat.cast_add]
      rw [ihC (m + 1) (by omega) (by omega), ihA (m + 2) (by omega) (by omega),
        sum_Ico_one_eq_Icc_ring, Nat.cast_sum]
      refine congrArg₂ (· + ·) rfl (Finset.sum_congr rfl fun i hi ↦
        ihB (m + 1) i (Finset.mem_Icc.mp hi).1 (Finset.mem_Icc.mp hi).2 (by omega))

private lemma dpStepPopD2_initial_values :
    (dpInitPopD2.1.getD 1 0 = 1) ∧ ((dpStepPopD2^[1] dpInitPopD2).1.getD 1 0 = 2) ∧
    ((dpStepPopD2^[2] dpInitPopD2).1.getD 1 0 = 6) ∧
    ((dpStepPopD2^[3] dpInitPopD2).1.getD 1 0 = 23) ∧
    ((dpStepPopD2^[4] dpInitPopD2).1.getD 1 0 = 100) ∧
    ((dpStepPopD2^[5] dpInitPopD2).1.getD 1 0 = 471) ∧
    ((dpStepPopD2^[6] dpInitPopD2).1.getD 1 0 = 2349) := by decide

/-- Initial cardinalities `1, 1, 2, 6, 23, 100, 471, 2349` of depth-`2` pop-stack sortable
inversion sequences `|𝐈_n(120, 201, 210, 1010)|` for `0 ≤ n ≤ 7`. -/
theorem card_invSeqsAvoiding_patPopD2_initial :
    (invSeqsAvoiding 0 patPopD2).card = 1 ∧ (invSeqsAvoiding 1 patPopD2).card = 1 ∧
    (invSeqsAvoiding 2 patPopD2).card = 2 ∧ (invSeqsAvoiding 3 patPopD2).card = 6 ∧
    (invSeqsAvoiding 4 patPopD2).card = 23 ∧ (invSeqsAvoiding 5 patPopD2).card = 100 ∧
    (invSeqsAvoiding 6 patPopD2).card = 471 ∧ (invSeqsAvoiding 7 patPopD2).card = 2349 := by
  have hc {d v : ℕ} (hd : d ≤ 6) (hv : (dpStepPopD2^[d] dpInitPopD2).1.getD 1 0 = v) :
      (invSeqsAvoiding (d + 1) patPopD2).card = v := by
    have hq : (((invSeqsAvoiding (d + 1) patPopD2).card : ℕ) : ℚ) = (v : ℚ) := by
      rw [← coeff_gfAPopD2_one (by omega), (dpStepPopD2_correct d).1 1 le_rfl (by omega), hv]
    exact_mod_cast hq
  rcases dpStepPopD2_initial_values with ⟨h0, h1, h2, h3, h4, h5, h6⟩
  exact ⟨by decide, hc (by omega) h0, hc (by omega) h1, hc (by omega) h2,
    hc (by omega) h3, hc (by omega) h4, hc (by omega) h5, hc (by omega) h6⟩

/-- Initial cardinalities of canonical `Combinatorics.InversionSequence n` avoiding
`{120, 201, 210, 1010}` for `0 ≤ n ≤ 7`. -/
theorem card_canonicalInvSeqsAvoiding_patPopD2_initial :
    (canonicalInvSeqsAvoiding 0 patPopD2).card = 1 ∧
    (canonicalInvSeqsAvoiding 1 patPopD2).card = 1 ∧
    (canonicalInvSeqsAvoiding 2 patPopD2).card = 2 ∧
    (canonicalInvSeqsAvoiding 3 patPopD2).card = 6 ∧
    (canonicalInvSeqsAvoiding 4 patPopD2).card = 23 ∧
    (canonicalInvSeqsAvoiding 5 patPopD2).card = 100 ∧
    (canonicalInvSeqsAvoiding 6 patPopD2).card = 471 ∧
    (canonicalInvSeqsAvoiding 7 patPopD2).card = 2349 := by
  simpa only [card_canonicalInvSeqsAvoiding] using card_invSeqsAvoiding_patPopD2_initial

end Papers.arxiv_2401_06662
