module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dean Crnković, Keita Ishizuka, Hadi
   Kharaghani, Sho Suda, Andrea Švob, "Constructions of self-orthogonal and LCD subspace codes",
   arXiv:2407.05695v1, https://arxiv.org/abs/2407.05695v1, DOI:
   https://doi.org/10.1016/j.disc.2026.115066. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2407_05695.Defs
public import Papers.arxiv_2407_05695.MatrixConstructions
public import PaperLib.LinearAlgebra.Matrix.EquitablePartition
public import Mathlib.Algebra.Group.Action.Defs
public import Mathlib.Data.Rat.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Group.Action.Basic
import Mathlib.Data.Rat.Cast.CharZero
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Equitable Partitions, Quotient Matrices, and Subspace Codes

This module formalizes the equitable-partition and quotient-matrix constructions of
self-orthogonal and LCD subspace codes from Section 3 of Dean Crnković, Keita Ishizuka,
Hadi Kharaghani, Sho Suda, and Andrea Švob, *Constructions of self-orthogonal and LCD subspace
codes* (`arXiv:2407.05695`), covering Theorem 2 and Examples 7–9.

## Main Definitions

- `charMat`: the `n × t` `(0, 1)`-characteristic matrix `C` of a partition `π : n → t`.

## Main Results

- **Characteristic-matrix algebra**:
  `isEquitablePartition_iff_mul_charMat`, `charMat_transpose_mul_charMat`,
  `mul_quotient_eq_charMat_transpose_mul`, `quotient_map_rat_eq`,
  `transpose_mul_charMat_of_commute`, `mul_transpose_mul_charMat`,
  `quotient_mul_transpose_dvd`, and the three sufficient commutation criteria
  (`charMat_mul_transpose_comm_of_isSymm`,
  `charMat_mul_transpose_comm_of_isEquitablePartition_transpose`,
  `charMat_mul_transpose_comm_of_exists_equitable_transpose`,
  `charMat_mul_transpose_comm_of_orbit_action`).
- **Theorem 2 — Counterexample and Sharp Repair**:
  - `theorem_2_literal_counterexample`: a `4 × 4` integer matrix over `ZMod 3` with an
    equal-cell-size equitable partition whose quotient fails both the self-orthogonal and LCD
    conclusions when the commutation hypothesis `C Cᵀ Mᵀ = Mᵀ C Cᵀ` is omitted.
  - `theorem_2_quotient_mul_transpose_dvd`, `theorem_2_selfOrthogonal`, `theorem_2_lcd`,
    and `theorem_2_nonvacuous_witness`.
- **Examples 7–9**:
  - `example_7_sgdd_quotient_gram`, `example_7_sgdd_quotient_gram_param`,
    `example_7_lsgdd_quotient_selfOrthogonal`, `example_7_lsgdd_quotient_lcd`,
    `example_7_lsgdd2_quotient_selfOrthogonal`, `example_7_lsgdd2_quotient_lcd`.
  - `example_8_symmDesign_orbit_row_sum`, `example_8_symmDesign_orbit_gram`,
    `example_8_symmDesign_orbit_gram_rows`, `example_8_lsd_orbit_selfOrthogonal`,
    `example_8_lsd_orbit_lcd`.
  - `example_9_mquwm_quotient_selfOrthogonal`, `example_9_mquwm_quotient_lcd`.
-/

namespace Papers.arxiv_2407_05695

open scoped Matrix

public section

/-! ### Section 1: Characteristic Matrix and Equitable Partition Algebra -/

/-- The integer characteristic matrix `C` of a partition `π : n → t`, with `C x r = 1` if
`π x = r` and `0` otherwise. -/
def charMat {n t : Type*} [DecidableEq t] (π : n → t) : Matrix n t ℤ :=
  Matrix.of fun x r ↦ if π x = r then 1 else 0

/-- Definitional unfolding of `charMat`. -/
lemma charMat_def {n t : Type*} [DecidableEq t] (π : n → t) :
    charMat π = Matrix.of fun x r ↦ if π x = r then 1 else 0 := by
  rfl

/-- Entry evaluation of `charMat`. -/
@[simp]
lemma charMat_apply {n t : Type*} [DecidableEq t] (π : n → t) (x : n) (r : t) :
    charMat π x r = if π x = r then 1 else 0 := by
  rfl

/-- A partition `π : n → t` is equitable for `M` with quotient matrix `M'` iff
`M * charMat π = charMat π * M'`. -/
theorem isEquitablePartition_iff_mul_charMat {n t : Type*} [Fintype n] [Fintype t]
    [DecidableEq t] {π : n → t} {M' : Matrix t t ℤ} {M : Matrix n n ℤ} :
    Matrix.IsEquitablePartition π M' M ↔ M * charMat π = charMat π * M' := by
  rw [Matrix.isEquitablePartition_iff]
  constructor
  · intro h
    ext x s
    simp only [Matrix.mul_apply, charMat_apply, mul_ite, mul_one, mul_zero, ite_mul, one_mul,
      zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    rw [← Finset.sum_filter]
    exact h x s
  · intro h x s
    have hxs := congr_fun (congr_fun h x) s
    simp only [Matrix.mul_apply, charMat_apply, mul_ite, mul_one, mul_zero, ite_mul, one_mul,
      zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte] at hxs
    rw [← Finset.sum_filter] at hxs
    exact hxs

/-- If every cell of `π : n → t` has cardinality `d`, then
`(charMat π)ᵀ * charMat π = d • I`. -/
theorem charMat_transpose_mul_charMat {n t : Type*} [Fintype n] [DecidableEq t]
    {π : n → t} {d : ℕ}
    (hcell : ∀ r : t, (Finset.univ.filter fun x : n ↦ π x = r).card = d) :
    (charMat π)ᵀ * charMat π = (d : ℤ) • (1 : Matrix t t ℤ) := by
  ext r s
  simp only [Matrix.mul_apply, Matrix.transpose_apply, charMat_apply, Matrix.smul_apply,
    Matrix.one_apply, smul_eq_mul]
  by_cases hrs : r = s
  · subst hrs
    simp only [↓reduceIte, mul_one]
    have hsum :
        ∑ x : n, (if π x = r then (1 : ℤ) else 0) * (if π x = r then 1 else 0) =
          ∑ x : n, if π x = r then (1 : ℤ) else 0 := by
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      split_ifs <;> simp
    rw [hsum, Finset.sum_boole, hcell r]
  · simp only [hrs, ↓reduceIte, mul_zero]
    refine Finset.sum_eq_zero fun x _ ↦ ?_
    by_cases hxr : π x = r
    · simp [hxr, hrs]
    · simp [hxr]

/-- Integral quotient-matrix formula: for an equitable partition `π` with equal cell size `d`,
`d • M' = (charMat π)ᵀ * M * charMat π`. -/
theorem mul_quotient_eq_charMat_transpose_mul {n t : Type*} [Fintype n]
    [DecidableEq t] {π : n → t} {M' : Matrix t t ℤ} {M : Matrix n n ℤ} {d : ℕ}
    (heq : Matrix.IsEquitablePartition π M' M)
    (hcell : ∀ r : t, (Finset.univ.filter fun x : n ↦ π x = r).card = d) :
    (d : ℤ) • M' = (charMat π)ᵀ * M * charMat π := by
  rw [Matrix.isEquitablePartition_iff] at heq
  ext r s
  simp only [Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Matrix.transpose_apply,
    charMat_apply, mul_ite, mul_one, mul_zero, ite_mul, one_mul, zero_mul]
  have hL :
      (d : ℤ) * M' r s =
        ∑ x : n, ∑ y : n, if π x = r then if π y = s then M x y else 0 else 0 := by
    have h1 :
        (d : ℤ) * M' r s =
          ∑ x ∈ Finset.univ.filter (fun x : n ↦ π x = r), M' r s := by
      rw [Finset.sum_const, hcell r, nsmul_eq_mul]
    rw [h1]
    have h2 :
        (∑ x ∈ Finset.univ.filter (fun x : n ↦ π x = r), M' r s) =
          ∑ x ∈ Finset.univ.filter (fun x : n ↦ π x = r),
            ∑ y ∈ Finset.univ.filter (fun y : n ↦ π y = s), M x y := by
      refine Finset.sum_congr rfl fun x hx ↦ ?_
      rw [heq x s, (Finset.mem_filter.mp hx).2]
    rw [h2, Finset.sum_filter]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    by_cases hxr : π x = r
    · simp [hxr, Finset.sum_filter]
    · simp [hxr]
  rw [hL, Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  by_cases hys : π y = s
  · simp [hys]
  · simp [hys]

/-- Rational quotient-matrix formula `M' = (Cᵀ C)⁻¹ Cᵀ M C` for an equitable partition with equal
positive cell size `d`. -/
theorem quotient_map_rat_eq {n t : Type*} [Fintype n] [Fintype t] [DecidableEq t]
    {π : n → t} {M' : Matrix t t ℤ} {M : Matrix n n ℤ} {d : ℕ}
    (heq : Matrix.IsEquitablePartition π M' M)
    (hcell : ∀ r : t, (Finset.univ.filter fun x : n ↦ π x = r).card = d) (hd : 0 < d) :
    M'.map (Int.cast : ℤ → ℚ) =
      ((d : ℚ)⁻¹ • (1 : Matrix t t ℚ)) *
        ((charMat π)ᵀ * M * charMat π).map (Int.cast : ℤ → ℚ) := by
  have hint := mul_quotient_eq_charMat_transpose_mul heq hcell
  have hrat :
      ((charMat π)ᵀ * M * charMat π).map (Int.cast : ℤ → ℚ) =
        (d : ℚ) • M'.map (Int.cast : ℤ → ℚ) := by
    rw [← hint]
    ext r s
    simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, Int.cast_mul, Int.cast_natCast]
  have hdQ : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hd)
  rw [hrat, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul, inv_mul_cancel₀ hdQ,
    one_smul]

/-- Under an equitable partition with equal positive cell size `d`, commutation of
`charMat π * (charMat π)ᵀ` with `Mᵀ` implies `Mᵀ * charMat π = charMat π * M'ᵀ`. -/
theorem transpose_mul_charMat_of_commute {n t : Type*} [Fintype n] [Fintype t] [DecidableEq t]
    {π : n → t} {M' : Matrix t t ℤ} {M : Matrix n n ℤ} {d : ℕ}
    (heq : Matrix.IsEquitablePartition π M' M)
    (hcell : ∀ r : t, (Finset.univ.filter fun x : n ↦ π x = r).card = d) (hd : 0 < d)
    (hcomm :
      charMat π * (charMat π)ᵀ * Mᵀ = Mᵀ * (charMat π * (charMat π)ᵀ)) :
    Mᵀ * charMat π = charMat π * M'ᵀ := by
  have hMC : M * charMat π = charMat π * M' := isEquitablePartition_iff_mul_charMat.mp heq
  have hCMt : (charMat π)ᵀ * Mᵀ = M'ᵀ * (charMat π)ᵀ := by
    calc
      (charMat π)ᵀ * Mᵀ = (M * charMat π)ᵀ := (Matrix.transpose_mul M (charMat π)).symm
      _ = (charMat π * M')ᵀ := by rw [hMC]
      _ = M'ᵀ * (charMat π)ᵀ := Matrix.transpose_mul (charMat π) M'
  have hCC : (charMat π)ᵀ * charMat π = (d : ℤ) • (1 : Matrix t t ℤ) :=
    charMat_transpose_mul_charMat hcell
  have hscaled : (d : ℤ) • (Mᵀ * charMat π) = (d : ℤ) • (charMat π * M'ᵀ) := by
    calc
      (d : ℤ) • (Mᵀ * charMat π) = (Mᵀ * charMat π) * ((d : ℤ) • (1 : Matrix t t ℤ)) := by
        rw [Matrix.mul_smul, Matrix.mul_one]
      _ = (Mᵀ * charMat π) * ((charMat π)ᵀ * charMat π) := by rw [hCC]
      _ = (Mᵀ * (charMat π * (charMat π)ᵀ)) * charMat π := by
        simp only [Matrix.mul_assoc]
      _ = (charMat π * (charMat π)ᵀ * Mᵀ) * charMat π := by rw [← hcomm]
      _ = charMat π * ((charMat π)ᵀ * Mᵀ) * charMat π := by
        simp only [Matrix.mul_assoc]
      _ = charMat π * (M'ᵀ * (charMat π)ᵀ) * charMat π := by rw [hCMt]
      _ = (charMat π * M'ᵀ) * ((charMat π)ᵀ * charMat π) := by
        simp only [Matrix.mul_assoc]
      _ = (charMat π * M'ᵀ) * ((d : ℤ) • (1 : Matrix t t ℤ)) := by rw [hCC]
      _ = (d : ℤ) • (charMat π * M'ᵀ) := by rw [Matrix.mul_smul, Matrix.mul_one]
  have hdZ : (d : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr (Nat.ne_of_gt hd)
  ext x s
  have hxs := congr_fun (congr_fun hscaled x) s
  simp only [Matrix.smul_apply, smul_eq_mul] at hxs
  exact mul_left_cancel₀ hdZ hxs

/-- Quotient Gram identity: if `π` is an equitable partition of `M₁` and `M₂` with equal positive
cell size `d` and `charMat π * (charMat π)ᵀ` commutes with `M₂ᵀ`, then `π` is equitable for
`M₁ * M₂ᵀ` with quotient `M₁' * M₂'ᵀ`, and
`d • (M₁' * M₂'ᵀ) = (charMat π)ᵀ * (M₁ * M₂ᵀ) * charMat π`. -/
theorem mul_transpose_mul_charMat {n t : Type*} [Fintype n] [Fintype t] [DecidableEq t]
    {π : n → t} {M₁' M₂' : Matrix t t ℤ} {M₁ M₂ : Matrix n n ℤ} {d : ℕ}
    (heq₁ : Matrix.IsEquitablePartition π M₁' M₁)
    (heq₂ : Matrix.IsEquitablePartition π M₂' M₂)
    (hcell : ∀ r : t, (Finset.univ.filter fun x : n ↦ π x = r).card = d) (hd : 0 < d)
    (hcomm₂ :
      charMat π * (charMat π)ᵀ * M₂ᵀ = M₂ᵀ * (charMat π * (charMat π)ᵀ)) :
    (M₁ * M₂ᵀ) * charMat π = charMat π * (M₁' * M₂'ᵀ) ∧
      Matrix.IsEquitablePartition π (M₁' * M₂'ᵀ) (M₁ * M₂ᵀ) ∧
      (d : ℤ) • (M₁' * M₂'ᵀ) = (charMat π)ᵀ * (M₁ * M₂ᵀ) * charMat π := by
  have hM₁C : M₁ * charMat π = charMat π * M₁' := isEquitablePartition_iff_mul_charMat.mp heq₁
  have hM₂tC : M₂ᵀ * charMat π = charMat π * M₂'ᵀ :=
    transpose_mul_charMat_of_commute heq₂ hcell hd hcomm₂
  have hprod : (M₁ * M₂ᵀ) * charMat π = charMat π * (M₁' * M₂'ᵀ) := by
    calc
      (M₁ * M₂ᵀ) * charMat π = M₁ * (M₂ᵀ * charMat π) := Matrix.mul_assoc _ _ _
      _ = M₁ * (charMat π * M₂'ᵀ) := by rw [hM₂tC]
      _ = (M₁ * charMat π) * M₂'ᵀ := (Matrix.mul_assoc _ _ _).symm
      _ = (charMat π * M₁') * M₂'ᵀ := by rw [hM₁C]
      _ = charMat π * (M₁' * M₂'ᵀ) := Matrix.mul_assoc _ _ _
  have heqProd : Matrix.IsEquitablePartition π (M₁' * M₂'ᵀ) (M₁ * M₂ᵀ) :=
    isEquitablePartition_iff_mul_charMat.mpr hprod
  exact ⟨hprod, heqProd, mul_quotient_eq_charMat_transpose_mul heqProd hcell⟩

/-- Divisibility transfer to quotient Gram matrices without requiring coprimality between `p`
and the cell size `d`: if `p` divides every entry of `M₁ * M₂ᵀ`, then `p` divides every entry
of `M₁' * M₂'ᵀ`. -/
theorem quotient_mul_transpose_dvd {n t : Type*} [Fintype n] [Fintype t] [DecidableEq t]
    {π : n → t} {M₁' M₂' : Matrix t t ℤ} {M₁ M₂ : Matrix n n ℤ} {d p : ℕ}
    (heq₁ : Matrix.IsEquitablePartition π M₁' M₁)
    (heq₂ : Matrix.IsEquitablePartition π M₂' M₂)
    (hcell : ∀ r : t, (Finset.univ.filter fun x : n ↦ π x = r).card = d) (hd : 0 < d)
    (hcomm₂ :
      charMat π * (charMat π)ᵀ * M₂ᵀ = M₂ᵀ * (charMat π * (charMat π)ᵀ))
    (hdvd : ∀ x y, (p : ℤ) ∣ (M₁ * M₂ᵀ) x y) :
    ∀ r s, (p : ℤ) ∣ (M₁' * M₂'ᵀ) r s := by
  have heqProd := (mul_transpose_mul_charMat heq₁ heq₂ hcell hd hcomm₂).2.1
  rw [Matrix.isEquitablePartition_iff] at heqProd
  intro r s
  have hnonempty : (Finset.univ.filter fun x : n ↦ π x = r).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    have hc := hcell r
    rw [hemp, Finset.card_empty] at hc
    omega
  rcases hnonempty with ⟨x, hx⟩
  have hπx : π x = r := (Finset.mem_filter.mp hx).2
  rw [← hπx, ← heqProd x s]
  exact Finset.dvd_sum fun y _ ↦ hdvd x y

/-! #### Sufficient Conditions for the Commutation Hypothesis `C Cᵀ Mᵀ = Mᵀ C Cᵀ` -/

/-- Sufficient condition (b): if `π` is equitable for both `M` (with quotient `M'`) and `Mᵀ`
(with quotient `M'ᵀ`), then `charMat π * (charMat π)ᵀ` commutes with `Mᵀ`. -/
theorem charMat_mul_transpose_comm_of_isEquitablePartition_transpose {n t : Type*} [Fintype n]
    [Fintype t] [DecidableEq t] {π : n → t} {M' : Matrix t t ℤ} {M : Matrix n n ℤ}
    (heq : Matrix.IsEquitablePartition π M' M)
    (heqT : Matrix.IsEquitablePartition π M'ᵀ Mᵀ) :
    charMat π * (charMat π)ᵀ * Mᵀ = Mᵀ * (charMat π * (charMat π)ᵀ) := by
  have hMC : M * charMat π = charMat π * M' := isEquitablePartition_iff_mul_charMat.mp heq
  have hMtC : Mᵀ * charMat π = charMat π * M'ᵀ := isEquitablePartition_iff_mul_charMat.mp heqT
  have hCMt : (charMat π)ᵀ * Mᵀ = M'ᵀ * (charMat π)ᵀ := by
    calc
      (charMat π)ᵀ * Mᵀ = (M * charMat π)ᵀ := (Matrix.transpose_mul M (charMat π)).symm
      _ = (charMat π * M')ᵀ := by rw [hMC]
      _ = M'ᵀ * (charMat π)ᵀ := Matrix.transpose_mul (charMat π) M'
  calc
    charMat π * (charMat π)ᵀ * Mᵀ = charMat π * ((charMat π)ᵀ * Mᵀ) := Matrix.mul_assoc _ _ _
    _ = charMat π * (M'ᵀ * (charMat π)ᵀ) := by rw [hCMt]
    _ = (charMat π * M'ᵀ) * (charMat π)ᵀ := (Matrix.mul_assoc _ _ _).symm
    _ = (Mᵀ * charMat π) * (charMat π)ᵀ := by rw [← hMtC]
    _ = Mᵀ * (charMat π * (charMat π)ᵀ) := Matrix.mul_assoc _ _ _

/-- If `π` has equal positive cell size `d` and is equitable for both `M` (quotient `M'`) and
`Mᵀ` (some quotient `Q`), then `Q = M'ᵀ` and `charMat π * (charMat π)ᵀ` commutes with `Mᵀ`. -/
theorem charMat_mul_transpose_comm_of_exists_equitable_transpose {n t : Type*} [Fintype n]
    [Fintype t] [DecidableEq t] {π : n → t} {M' Q : Matrix t t ℤ} {M : Matrix n n ℤ} {d : ℕ}
    (heq : Matrix.IsEquitablePartition π M' M)
    (heqT : Matrix.IsEquitablePartition π Q Mᵀ)
    (hcell : ∀ r : t, (Finset.univ.filter fun x : n ↦ π x = r).card = d) (hd : 0 < d) :
    Q = M'ᵀ ∧ charMat π * (charMat π)ᵀ * Mᵀ = Mᵀ * (charMat π * (charMat π)ᵀ) := by
  have h1 := mul_quotient_eq_charMat_transpose_mul heq hcell
  have h2 := mul_quotient_eq_charMat_transpose_mul heqT hcell
  have hscaled : (d : ℤ) • Q = (d : ℤ) • M'ᵀ := by
    calc
      (d : ℤ) • Q = (charMat π)ᵀ * Mᵀ * charMat π := h2
      _ = ((charMat π)ᵀ * M * charMat π)ᵀ := by
        simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
      _ = ((d : ℤ) • M')ᵀ := by rw [h1]
      _ = (d : ℤ) • M'ᵀ := Matrix.transpose_smul _ _
  have hdZ : (d : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr (Nat.ne_of_gt hd)
  have hQ : Q = M'ᵀ := by
    ext r s
    have hrs := congr_fun (congr_fun hscaled r) s
    simp only [Matrix.smul_apply, smul_eq_mul] at hrs
    exact mul_left_cancel₀ hdZ hrs
  refine ⟨hQ, ?_⟩
  rw [hQ] at heqT
  exact charMat_mul_transpose_comm_of_isEquitablePartition_transpose heq heqT

/-- Sufficient condition (a): for a symmetric matrix `M` with an equal-cell-size equitable
partition `π` of positive cell size `d`, the quotient `M'` is symmetric and
`charMat π * (charMat π)ᵀ` commutes with `Mᵀ`. -/
theorem charMat_mul_transpose_comm_of_isSymm {n t : Type*} [Fintype n] [Fintype t]
    [DecidableEq t] {π : n → t} {M' : Matrix t t ℤ} {M : Matrix n n ℤ} {d : ℕ}
    (heq : Matrix.IsEquitablePartition π M' M) (hM : M.IsSymm)
    (hcell : ∀ r : t, (Finset.univ.filter fun x : n ↦ π x = r).card = d) (hd : 0 < d) :
    M'.IsSymm ∧ charMat π * (charMat π)ᵀ * Mᵀ = Mᵀ * (charMat π * (charMat π)ᵀ) := by
  have heqT : Matrix.IsEquitablePartition π M' Mᵀ := by
    simpa [hM.eq] using heq
  have hres := charMat_mul_transpose_comm_of_exists_equitable_transpose heq heqT hcell hd
  exact ⟨hres.1.symm, hres.2⟩

/-- An orbit partition of a group action preserving `M` is automatically equitable for `M`,
and when all orbits have equal positive size `d`, `charMat π * (charMat π)ᵀ` commutes with
`Mᵀ`. -/
theorem exists_equitablePartition_of_orbit_action {G n t : Type*} [Group G] [MulAction G n]
    [Fintype n] [DecidableEq t] {π : n → t} {M : Matrix n n ℤ} {d : ℕ}
    (horb : ∀ x y : n, π x = π y ↔ ∃ g : G, g • x = y)
    (hcell : ∀ r : t, (Finset.univ.filter fun x : n ↦ π x = r).card = d) (hd : 0 < d)
    (hinv : ∀ (g : G) (x y : n), M (g • x) (g • y) = M x y) :
    ∃ M' : Matrix t t ℤ, Matrix.IsEquitablePartition π M' M := by
  classical
  have hsurj : ∀ r : t, ∃ x : n, π x = r := by
    intro r
    have hne : (Finset.univ.filter fun x : n ↦ π x = r).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hemp
      have hc := hcell r
      rw [hemp, Finset.card_empty] at hc
      omega
    rcases hne with ⟨x, hx⟩
    exact ⟨x, (Finset.mem_filter.mp hx).2⟩
  let rep : t → n := fun r ↦ Classical.choose (hsurj r)
  have hrep : ∀ r : t, π (rep r) = r := fun r ↦ Classical.choose_spec (hsurj r)
  refine ⟨Matrix.of fun r s ↦ ∑ y ∈ Finset.univ.filter (fun y : n ↦ π y = s), M (rep r) y, ?_⟩
  rw [Matrix.isEquitablePartition_iff]
  intro x s
  simp only [Matrix.of_apply]
  have hπeq : π (rep (π x)) = π x := hrep (π x)
  rcases (horb (rep (π x)) x).mp hπeq with ⟨g, hg⟩
  refine Finset.sum_bij (fun y _ ↦ g⁻¹ • y) ?_ ?_ ?_ ?_
  · intro y hy
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
    have hsame : π y = π (g⁻¹ • y) := (horb y (g⁻¹ • y)).mpr ⟨g⁻¹, rfl⟩
    exact hsame.symm.trans hy
  · intro y₁ _ y₂ _ heq
    exact MulAction.injective g⁻¹ heq
  · intro z hz
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz
    refine ⟨g • z, ?_, by simp⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have hsame : π z = π (g • z) := (horb z (g • z)).mpr ⟨g, rfl⟩
    exact hsame.symm.trans hz
  · intro y _
    calc
      M x y = M (g • rep (π x)) (g • (g⁻¹ • y)) := by rw [hg, smul_inv_smul]
      _ = M (rep (π x)) (g⁻¹ • y) := hinv g (rep (π x)) (g⁻¹ • y)

/-- Sufficient condition (c): for any group action preserving `M` whose orbit partition `π` has
equal positive cell size `d`, `charMat π * (charMat π)ᵀ` commutes with `Mᵀ`. -/
theorem charMat_mul_transpose_comm_of_orbit_action {G n t : Type*} [Group G] [MulAction G n]
    [Fintype n] [Fintype t] [DecidableEq t] {π : n → t} {M' : Matrix t t ℤ} {M : Matrix n n ℤ}
    {d : ℕ}
    (horb : ∀ x y : n, π x = π y ↔ ∃ g : G, g • x = y)
    (hcell : ∀ r : t, (Finset.univ.filter fun x : n ↦ π x = r).card = d) (hd : 0 < d)
    (hinv : ∀ (g : G) (x y : n), M (g • x) (g • y) = M x y)
    (heq : Matrix.IsEquitablePartition π M' M) :
    charMat π * (charMat π)ᵀ * Mᵀ = Mᵀ * (charMat π * (charMat π)ᵀ) := by
  have hinvT : ∀ (g : G) (x y : n), Mᵀ (g • x) (g • y) = Mᵀ x y :=
    fun g x y ↦ hinv g y x
  rcases exists_equitablePartition_of_orbit_action horb hcell hd hinvT with ⟨Q, hQ⟩
  exact (charMat_mul_transpose_comm_of_exists_equitable_transpose heq hQ hcell hd).2

/-! ### Section 2: Theorem 2 — Counterexample and Sharp Repair -/

/-- Counterexample showing that without the commutation hypothesis `C Cᵀ Mᵀ = Mᵀ C Cᵀ`
(equivalently, column-equitability `IsEquitablePartition π M'ᵀ Mᵀ`), an equal-cell-size
equitable partition of an integer matrix `M` with `3 ∣ (M * Mᵀ)` can produce a nonzero quotient
`M'` over `ZMod 3` that fails both the self-orthogonal and LCD subspace-code conclusions. -/
theorem theorem_2_literal_counterexample :
    ∃ (M : Matrix (Fin 4) (Fin 4) ℤ) (π : Fin 4 → Fin 2) (M' : Matrix (Fin 2) (Fin 2) ℤ),
      (∀ x y, ((3 : ℕ) : ℤ) ∣ (M * Mᵀ) x y) ∧
      Matrix.IsEquitablePartition π M' M ∧
      (∀ r : Fin 2, (Finset.univ.filter fun x : Fin 4 ↦ π x = r).card = 2) ∧
      modMat (ZMod 3) M' ≠ 0 ∧
      ¬ IsSelfOrthogonalSubspaceCode (rowSpaceCode (ZMod 3) (fun _ : Fin 1 ↦ M')) ∧
      ¬ IsLCDSubspaceCode (augmentedRowSpaceCode (ZMod 3) (fun _ : Fin 1 ↦ M')) := by
  have h2ne : (2 : ZMod 3) ≠ 0 := by decide
  have h12 : (1 : ZMod 3) + 2 = 0 := by decide
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let M : Matrix (Fin 4) (Fin 4) ℤ :=
    !![1, 0, 1, -1;
       1, 0, 1, -1;
       0, 0, 0, 0;
       0, 0, 0, 0]
  let π : Fin 4 → Fin 2 := fun i ↦ if i.val < 2 then 0 else 1
  let M' : Matrix (Fin 2) (Fin 2) ℤ := !![1, 0; 0, 0]
  refine ⟨M, π, M', ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x y
    fin_cases x <;> fin_cases y <;>
      simp [M, Matrix.mul_apply, Fin.sum_univ_four]
  · rw [Matrix.isEquitablePartition_iff]
    intro i b
    fin_cases i <;> fin_cases b <;> decide
  · intro r
    fin_cases r <;> decide
  · intro h0
    have h00 := congr_fun (congr_fun h0 0) 0
    simp [M', modMat_apply] at h00
  · intro hso
    have hXne : modMat (ZMod 3) M' ≠ 0 := by
      intro h0
      have h00 := congr_fun (congr_fun h0 0) 0
      simp [M', modMat_apply] at h00
    have hmem : (modMat (ZMod 3) M').generatedBy ∈
        rowSpaceCode (ZMod 3) (fun _ : Fin 1 ↦ M') := by
      rw [mem_rowSpaceCode_iff]
      exact ⟨modMat (ZMod 3) M', modMat_mem_matSpan (ZMod 3) (fun _ : Fin 1 ↦ M') 0, hXne, rfl⟩
    rw [isSelfOrthogonalSubspaceCode_iff] at hso
    have horth := (generatedBy_le_euclideanDual_generatedBy_iff
      (modMat (ZMod 3) M') (modMat (ZMod 3) M')).mp (hso _ hmem _ hmem)
    have h00 := congr_fun (congr_fun horth 0) 0
    simp [M', Matrix.mul_apply, Fin.sum_univ_two, modMat_apply] at h00
  · intro hlcd
    let X : Matrix (Fin 2) (Fin 2) (ZMod 3) := modMat (ZMod 3) M'
    have hXne : X ≠ 0 := by
      intro h0
      have h00 := congr_fun (congr_fun h0 0) 0
      simp [X, M', modMat_apply] at h00
    let G₁ : Matrix (Fin 2) (Fin 2 ⊕ Fin 2) (ZMod 3) :=
      Matrix.fromCols X ((1 : ZMod 3) • (1 : Matrix (Fin 2) (Fin 2) (ZMod 3)))
    let G₂ : Matrix (Fin 2) (Fin 2 ⊕ Fin 2) (ZMod 3) :=
      Matrix.fromCols X ((2 : ZMod 3) • (1 : Matrix (Fin 2) (Fin 2) (ZMod 3)))
    have h1ne : (1 : ZMod 3) ≠ 0 := one_ne_zero
    have hmem₁ : G₁.generatedBy ∈ augmentedRowSpaceCode (ZMod 3) (fun _ : Fin 1 ↦ M') := by
      rw [mem_augmentedRowSpaceCode_iff]
      exact ⟨X, modMat_mem_matSpan (ZMod 3) (fun _ : Fin 1 ↦ M') 0, hXne, 1, h1ne, rfl⟩
    have hmem₂ : G₂.generatedBy ∈ augmentedRowSpaceCode (ZMod 3) (fun _ : Fin 1 ↦ M') := by
      rw [mem_augmentedRowSpaceCode_iff]
      exact ⟨X, modMat_mem_matSpan (ZMod 3) (fun _ : Fin 1 ↦ M') 0, hXne, 2, h2ne, rfl⟩
    rw [isLCDSubspaceCode_iff] at hlcd
    have hbot : G₁.generatedBy ⊓ G₂.generatedBy.euclideanDual = ⊥ := hlcd _ hmem₁ _ hmem₂
    let v : Fin 2 ⊕ Fin 2 → ZMod 3 := G₁.row 0
    have hv₁ : v ∈ G₁.generatedBy := Matrix.row_mem_generatedBy G₁ 0
    have hv₂ : v ∈ G₂.generatedBy.euclideanDual := by
      rw [Submodule.mem_euclideanDual']
      intro y hy
      rw [Matrix.generatedBy_eq_span_rows] at hy
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hy
      · rintro _ ⟨s, rfl⟩
        fin_cases s <;>
          simp [v, G₁, G₂, X, M', dotProduct, Fintype.sum_sum_type, Fin.sum_univ_two,
            Matrix.row, Matrix.fromCols, modMat_apply, h12]
      · simp
      · intro a b _ _ ha hb
        simp [dotProduct_add, ha, hb]
      · intro c a _ ha
        simp [dotProduct_smul, ha]
    have hv0 : v = 0 := by
      have hmemInf : v ∈ G₁.generatedBy ⊓ G₂.generatedBy.euclideanDual := ⟨hv₁, hv₂⟩
      rw [hbot] at hmemInf
      exact hmemInf
    have h00 := congr_fun hv0 (Sum.inl 0)
    simp [v, G₁, X, M', Matrix.row, Matrix.fromCols, modMat_apply] at h00

/-- Divisibility of quotient Gram products under an equal-cell-size equitable partition
satisfying the commutation condition `charMat π * (charMat π)ᵀ * (M j)ᵀ =
(M j)ᵀ * (charMat π * (charMat π)ᵀ)`. -/
theorem theorem_2_quotient_mul_transpose_dvd {I n t : Type*} [Fintype n] [Fintype t]
    [DecidableEq t] {π : n → t} {M : I → Matrix n n ℤ} {M' : I → Matrix t t ℤ} {d p : ℕ}
    (hdvd : ∀ i j x y, (p : ℤ) ∣ (M i * (M j)ᵀ) x y)
    (heq : ∀ i, Matrix.IsEquitablePartition π (M' i) (M i))
    (hcell : ∀ r : t, (Finset.univ.filter fun x : n ↦ π x = r).card = d) (hd : 0 < d)
    (hcomm : ∀ i,
      charMat π * (charMat π)ᵀ * (M i)ᵀ = (M i)ᵀ * (charMat π * (charMat π)ᵀ)) :
    ∀ i j r s, (p : ℤ) ∣ (M' i * (M' j)ᵀ) r s :=
  fun i j ↦ quotient_mul_transpose_dvd (heq i) (heq j) hcell hd (hcomm j) (hdvd i j)

/-- Self-orthogonal subspace code from quotient matrices of an equal-cell-size equitable
partition satisfying the commutation condition `C Cᵀ Mᵢᵀ = Mᵢᵀ C Cᵀ`. -/
theorem theorem_2_selfOrthogonal {F I n t : Type*} [Field F] {p : ℕ} [CharP F p]
    [Fintype n] [Fintype t] [DecidableEq t]
    {π : n → t} (M : I → Matrix n n ℤ) (M' : I → Matrix t t ℤ) {d : ℕ}
    (hdvd : ∀ i j x y, (p : ℤ) ∣ (M i * (M j)ᵀ) x y)
    (heq : ∀ i, Matrix.IsEquitablePartition π (M' i) (M i))
    (hcell : ∀ r : t, (Finset.univ.filter fun x : n ↦ π x = r).card = d) (hd : 0 < d)
    (hcomm : ∀ i,
      charMat π * (charMat π)ᵀ * (M i)ᵀ = (M i)ᵀ * (charMat π * (charMat π)ᵀ)) :
    IsSelfOrthogonalSubspaceCode (rowSpaceCode F M') :=
  theorem_1_selfOrthogonal M' (theorem_2_quotient_mul_transpose_dvd hdvd heq hcell hd hcomm)

/-- LCD subspace code from augmented quotient matrices of an equal-cell-size equitable
partition satisfying the commutation condition `C Cᵀ Mᵢᵀ = Mᵢᵀ C Cᵀ`. -/
theorem theorem_2_lcd {F I n t : Type*} [Field F] {p : ℕ} [CharP F p]
    [Fintype n] [Fintype t] [DecidableEq t]
    {π : n → t} (M : I → Matrix n n ℤ) (M' : I → Matrix t t ℤ) {d : ℕ}
    (hdvd : ∀ i j x y, (p : ℤ) ∣ (M i * (M j)ᵀ) x y)
    (heq : ∀ i, Matrix.IsEquitablePartition π (M' i) (M i))
    (hcell : ∀ r : t, (Finset.univ.filter fun x : n ↦ π x = r).card = d) (hd : 0 < d)
    (hcomm : ∀ i,
      charMat π * (charMat π)ᵀ * (M i)ᵀ = (M i)ᵀ * (charMat π * (charMat π)ᵀ)) :
    IsLCDSubspaceCode (augmentedRowSpaceCode F M') :=
  theorem_1_lcd M' (theorem_2_quotient_mul_transpose_dvd hdvd heq hcell hd hcomm)

/-- Concrete non-vacuity witness for the quotient-matrix subspace code construction over
`ZMod 2`, using a symmetric `4 × 4` block matrix with `2 × 2` equitable quotient
`[[1, 1], [1, 1]]` of equal cell size `2`. -/
theorem theorem_2_nonvacuous_witness :
    ∃ (M : Fin 1 → Matrix (Fin 4) (Fin 4) ℤ) (π : Fin 4 → Fin 2)
      (M' : Fin 1 → Matrix (Fin 2) (Fin 2) ℤ),
      (∀ i j x y, ((2 : ℕ) : ℤ) ∣ (M i * (M j)ᵀ) x y) ∧
      (∀ i, Matrix.IsEquitablePartition π (M' i) (M i)) ∧
      (∀ r : Fin 2, (Finset.univ.filter fun x : Fin 4 ↦ π x = r).card = 2) ∧
      (∀ i, charMat π * (charMat π)ᵀ * (M i)ᵀ = (M i)ᵀ * (charMat π * (charMat π)ᵀ)) ∧
      ((rowSpaceCode (ZMod 2) M').Nonempty ∧
        IsSelfOrthogonalSubspaceCode (rowSpaceCode (ZMod 2) M')) ∧
      ((augmentedRowSpaceCode (ZMod 2) M').Nonempty ∧
        IsLCDSubspaceCode (augmentedRowSpaceCode (ZMod 2) M')) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let A : Matrix (Fin 4) (Fin 4) ℤ :=
    !![1, 0, 1, 0;
       0, 1, 0, 1;
       1, 0, 1, 0;
       0, 1, 0, 1]
  let π : Fin 4 → Fin 2 := fun i ↦ if i.val < 2 then 0 else 1
  let Q : Matrix (Fin 2) (Fin 2) ℤ := !![1, 1; 1, 1]
  have hdvd : ∀ (i j : Fin 1) (x y : Fin 4), ((2 : ℕ) : ℤ) ∣ (A * Aᵀ) x y := by
    intro _ _ x y
    fin_cases x <;> fin_cases y <;> simp [A, Matrix.mul_apply, Fin.sum_univ_four]
  have heq : Matrix.IsEquitablePartition π Q A := by
    rw [Matrix.isEquitablePartition_iff]
    intro x b
    fin_cases x <;> fin_cases b <;> decide
  have hcell : ∀ r : Fin 2, (Finset.univ.filter fun x : Fin 4 ↦ π x = r).card = 2 := by
    intro r
    fin_cases r <;> decide
  have hsymm : A.IsSymm := by
    ext x y
    fin_cases x <;> fin_cases y <;> decide
  have hcomm : charMat π * (charMat π)ᵀ * Aᵀ = Aᵀ * (charMat π * (charMat π)ᵀ) :=
    (charMat_mul_transpose_comm_of_isSymm heq hsymm hcell (by decide)).2
  have hne : modMat (ZMod 2) Q ≠ 0 := by
    intro h0
    have h00 := congr_fun (congr_fun h0 0) 0
    simp [Q, modMat_apply] at h00
  refine ⟨fun _ ↦ A, π, fun _ ↦ Q, hdvd, fun _ ↦ heq, hcell, fun _ ↦ hcomm, ?_, ?_⟩
  · exact ⟨rowSpaceCode_nonempty (ZMod 2) ⟨0, hne⟩,
      theorem_2_selfOrthogonal (fun _ ↦ A) (fun _ ↦ Q) hdvd (fun _ ↦ heq) hcell (by decide)
        (fun _ ↦ hcomm)⟩
  · exact ⟨augmentedRowSpaceCode_nonempty (ZMod 2) ⟨0, hne⟩,
      theorem_2_lcd (fun _ ↦ A) (fun _ ↦ Q) hdvd (fun _ ↦ heq) hcell (by decide)
        (fun _ ↦ hcomm)⟩

/-! ### Section 3: Examples 7, 8, and 9 -/

/-! #### Example 7: Canonical Partition Quotients of SGDDs and Linked Systems of SGDDs -/

private lemma card_filter_prod_fst {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m]
    (r : m) :
    (Finset.univ.filter fun x : m × n ↦ x.1 = r).card = Fintype.card n := by
  rw [← Finset.card_univ (α := n)]
  refine Finset.card_bij (fun x _ ↦ x.2) ?_ ?_ ?_
  · intro _ _
    exact Finset.mem_univ _
  · intro ⟨a₁, b₁⟩ h₁ ⟨a₂, b₂⟩ h₂ h
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h₁ h₂
    exact Prod.ext (h₁.trans h₂.symm) h
  · intro y _
    exact ⟨(r, y), by simp, rfl⟩

/-- Gram identity for the canonical-partition quotient matrix `R` of a symmetric group divisible
design incidence matrix `A` satisfying `A * Aᵀ = k I + λ₁ (Iₘ ⊗ Jₙ - I) + λ₂ (Jₘₙ - Iₘ ⊗ Jₙ)`. -/
theorem example_7_sgdd_quotient_gram {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] [Nonempty n]
    {A : Matrix (m × n) (m × n) ℤ} {R : Matrix m m ℤ} {k lam₁ lam₂ : ℤ}
    (hgram :
      A * Aᵀ =
        k • (1 : Matrix (m × n) (m × n) ℤ) +
          lam₁ • (Matrix.kronecker (1 : Matrix m m ℤ) (allOnesMat n) - 1) +
          lam₂ • (allOnesMat (m × n) -
            Matrix.kronecker (1 : Matrix m m ℤ) (allOnesMat n)))
    (heq : Matrix.IsEquitablePartition Prod.fst R A)
    (hcomm :
      charMat (Prod.fst : m × n → m) * (charMat (Prod.fst : m × n → m))ᵀ * Aᵀ =
        Aᵀ * (charMat (Prod.fst : m × n → m) * (charMat (Prod.fst : m × n → m))ᵀ)) :
    R * Rᵀ =
      (k - lam₁ + (Fintype.card n : ℤ) * (lam₁ - lam₂)) • (1 : Matrix m m ℤ) +
        (lam₂ * (Fintype.card n : ℤ)) • allOnesMat m := by
  have heqProd :=
    (mul_transpose_mul_charMat heq heq card_filter_prod_fst Fintype.card_pos hcomm).2.1
  rw [Matrix.isEquitablePartition_iff] at heqProd
  obtain ⟨y₀⟩ := ‹Nonempty n›
  ext r s
  have hrs := heqProd (r, y₀) s
  rw [hgram, Finset.sum_filter, Fintype.sum_prod_type] at hrs
  have hcollapse :
      (∑ a : m, ∑ b : n,
          if a = s then
            (k • (1 : Matrix (m × n) (m × n) ℤ) +
              lam₁ • (Matrix.kronecker (1 : Matrix m m ℤ) (allOnesMat n) - 1) +
              lam₂ • (allOnesMat (m × n) -
                Matrix.kronecker (1 : Matrix m m ℤ) (allOnesMat n))) (r, y₀) (a, b)
          else 0) =
        ∑ b : n,
          (k • (1 : Matrix (m × n) (m × n) ℤ) +
            lam₁ • (Matrix.kronecker (1 : Matrix m m ℤ) (allOnesMat n) - 1) +
            lam₂ • (allOnesMat (m × n) -
              Matrix.kronecker (1 : Matrix m m ℤ) (allOnesMat n))) (r, y₀) (s, b) := by
    rw [Finset.sum_eq_single s]
    · simp
    · intro a _ has
      simp [has]
    · intro hnot
      exact False.elim (hnot (Finset.mem_univ s))
  rw [hcollapse] at hrs
  rw [← hrs]
  by_cases h : r = s
  · subst h
    have hterm : ∀ x : n,
        (k • (1 : Matrix (m × n) (m × n) ℤ) +
          lam₁ • (Matrix.kronecker (1 : Matrix m m ℤ) (allOnesMat n) - 1) +
          lam₂ • (allOnesMat (m × n) -
            Matrix.kronecker (1 : Matrix m m ℤ) (allOnesMat n))) (r, y₀) (r, x) =
          (k * if y₀ = x then (1 : ℤ) else 0) +
            lam₁ * (1 - if y₀ = x then (1 : ℤ) else 0) := by
      intro x
      have hkron : Matrix.kronecker (1 : Matrix m m ℤ) (allOnesMat n) (r, y₀) (r, x) = 1 := by
        change (1 : Matrix m m ℤ) r r * allOnesMat n y₀ x = 1
        simp [Matrix.one_apply_eq]
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
        Matrix.one_apply, allOnesMat_apply, Prod.mk.injEq, true_and, hkron, sub_self, mul_zero,
        add_zero]
    simp_rw [hterm]
    rw [Finset.sum_add_distrib]
    have h1 : (∑ x : n, k * if y₀ = x then (1 : ℤ) else 0) = k := by
      simp [Finset.sum_ite_eq]
    have h2 : (∑ x : n, lam₁ * (1 - if y₀ = x then (1 : ℤ) else 0)) =
        lam₁ * ((Fintype.card n : ℤ) - 1) := by
      rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ]
      simp [Finset.sum_ite_eq]
    rw [h1, h2]
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_eq, allOnesMat_apply,
      smul_eq_mul, mul_one]
    ring
  · have hterm : ∀ x : n,
        (k • (1 : Matrix (m × n) (m × n) ℤ) +
          lam₁ • (Matrix.kronecker (1 : Matrix m m ℤ) (allOnesMat n) - 1) +
          lam₂ • (allOnesMat (m × n) -
            Matrix.kronecker (1 : Matrix m m ℤ) (allOnesMat n))) (r, y₀) (s, x) = lam₂ := by
      intro x
      have hkron : Matrix.kronecker (1 : Matrix m m ℤ) (allOnesMat n) (r, y₀) (s, x) = 0 := by
        change (1 : Matrix m m ℤ) r s * allOnesMat n y₀ x = 0
        simp [Matrix.one_apply_ne h]
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
        Matrix.one_apply, allOnesMat_apply, Prod.mk.injEq, h, false_and, ↓reduceIte, hkron,
        sub_self, mul_zero, zero_add, sub_zero, mul_one]
    simp_rw [hterm]
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_ne h, allOnesMat_apply,
      smul_eq_mul, mul_zero, zero_add, mul_one]
    ring

/-- Under the SGDD parameter relation `k (k - 1) = (n - 1) λ₁ + (m n - n) λ₂`, the canonical
quotient matrix `R` satisfies `R Rᵀ = (k² - λ₂ m n) Iₘ + λ₂ n Jₘ`. -/
theorem example_7_sgdd_quotient_gram_param {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] [Nonempty n]
    {A : Matrix (m × n) (m × n) ℤ} {R : Matrix m m ℤ} {k lam₁ lam₂ : ℤ}
    (hgram :
      A * Aᵀ =
        k • (1 : Matrix (m × n) (m × n) ℤ) +
          lam₁ • (Matrix.kronecker (1 : Matrix m m ℤ) (allOnesMat n) - 1) +
          lam₂ • (allOnesMat (m × n) -
            Matrix.kronecker (1 : Matrix m m ℤ) (allOnesMat n)))
    (hparam :
      k * (k - 1) =
        ((Fintype.card n : ℤ) - 1) * lam₁ +
          ((Fintype.card m : ℤ) * (Fintype.card n : ℤ) - (Fintype.card n : ℤ)) * lam₂)
    (heq : Matrix.IsEquitablePartition Prod.fst R A)
    (hcomm :
      charMat (Prod.fst : m × n → m) * (charMat (Prod.fst : m × n → m))ᵀ * Aᵀ =
        Aᵀ * (charMat (Prod.fst : m × n → m) * (charMat (Prod.fst : m × n → m))ᵀ)) :
    R * Rᵀ =
      (k ^ 2 - lam₂ * ((Fintype.card m : ℤ) * (Fintype.card n : ℤ))) • (1 : Matrix m m ℤ) +
        (lam₂ * (Fintype.card n : ℤ)) • allOnesMat m := by
  rw [example_7_sgdd_quotient_gram hgram heq hcomm]
  congr 2
  linarith

private lemma prod_fst_comm_of_linked {I m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [Nonempty n] {A : I → I → Matrix (m × n) (m × n) ℤ} {M : I → I → Matrix m m ℤ}
    (hsymm : ∀ i j, i ≠ j → (A i j)ᵀ = A j i)
    (heq : ∀ i j, i ≠ j → Matrix.IsEquitablePartition Prod.fst (M i j) (A i j))
    (j₀ : I) (a : {i : I // i ≠ j₀}) :
    charMat (Prod.fst : m × n → m) * (charMat (Prod.fst : m × n → m))ᵀ * (A a.1 j₀)ᵀ =
      (A a.1 j₀)ᵀ * (charMat (Prod.fst : m × n → m) * (charMat (Prod.fst : m × n → m))ᵀ) := by
  have heqT : Matrix.IsEquitablePartition Prod.fst (M j₀ a.1) (A a.1 j₀)ᵀ := by
    rw [hsymm a.1 j₀ a.2]
    exact heq j₀ a.1 (Ne.symm a.2)
  exact (charMat_mul_transpose_comm_of_exists_equitable_transpose
    (heq a.1 j₀ a.2) heqT card_filter_prod_fst Fintype.card_pos).2

/-- Self-orthogonal subspace code from canonical-partition quotient matrices of a linked system
of SGDDs. -/
theorem example_7_lsgdd_quotient_selfOrthogonal {F I m n : Type*} [Field F] {p : ℕ} [CharP F p]
    [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n] [Nonempty n]
    (A : I → I → Matrix (m × n) (m × n) ℤ) (M : I → I → Matrix m m ℤ) {k lam₁ lam₂ σ τ : ℤ}
    (hA : IsLinkedSystemSGDD A k lam₁ lam₂ σ τ)
    (heq : ∀ i j, i ≠ j → Matrix.IsEquitablePartition Prod.fst (M i j) (A i j))
    (hk : (p : ℤ) ∣ k) (hl₁ : (p : ℤ) ∣ lam₁) (hl₂ : (p : ℤ) ∣ lam₂)
    (hσ : (p : ℤ) ∣ σ) (hτ : (p : ℤ) ∣ τ) (j₀ : I) :
    IsSelfOrthogonalSubspaceCode
      (rowSpaceCode F fun i : {i : I // i ≠ j₀} ↦ M i.1 j₀) :=
  theorem_2_selfOrthogonal (fun i : {i : I // i ≠ j₀} ↦ A i.1 j₀)
    (fun i : {i : I // i ≠ j₀} ↦ M i.1 j₀)
    (example_4_lsgdd_mul_transpose_dvd hA hk hl₁ hl₂ hσ hτ j₀)
    (fun i ↦ heq i.1 j₀ i.2) card_filter_prod_fst Fintype.card_pos
    (prod_fst_comm_of_linked (isLinkedSystemSGDD_iff.mp hA).2.1 heq j₀)

/-- LCD subspace code from augmented canonical-partition quotient matrices of a linked system
of SGDDs. -/
theorem example_7_lsgdd_quotient_lcd {F I m n : Type*} [Field F] {p : ℕ} [CharP F p]
    [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n] [Nonempty n]
    (A : I → I → Matrix (m × n) (m × n) ℤ) (M : I → I → Matrix m m ℤ) {k lam₁ lam₂ σ τ : ℤ}
    (hA : IsLinkedSystemSGDD A k lam₁ lam₂ σ τ)
    (heq : ∀ i j, i ≠ j → Matrix.IsEquitablePartition Prod.fst (M i j) (A i j))
    (hk : (p : ℤ) ∣ k) (hl₁ : (p : ℤ) ∣ lam₁) (hl₂ : (p : ℤ) ∣ lam₂)
    (hσ : (p : ℤ) ∣ σ) (hτ : (p : ℤ) ∣ τ) (j₀ : I) :
    IsLCDSubspaceCode
      (augmentedRowSpaceCode F fun i : {i : I // i ≠ j₀} ↦ M i.1 j₀) :=
  theorem_2_lcd (fun i : {i : I // i ≠ j₀} ↦ A i.1 j₀)
    (fun i : {i : I // i ≠ j₀} ↦ M i.1 j₀)
    (example_4_lsgdd_mul_transpose_dvd hA hk hl₁ hl₂ hσ hτ j₀)
    (fun i ↦ heq i.1 j₀ i.2) card_filter_prod_fst Fintype.card_pos
    (prod_fst_comm_of_linked (isLinkedSystemSGDD_iff.mp hA).2.1 heq j₀)

/-- Self-orthogonal subspace code from canonical-partition quotient matrices of a linked system
of SGDDs of type II. -/
theorem example_7_lsgdd2_quotient_selfOrthogonal {F I m n : Type*} [Field F] {p : ℕ} [CharP F p]
    [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n] [Nonempty n]
    (A : I → I → Matrix (m × n) (m × n) ℤ) (M : I → I → Matrix m m ℤ) {k lam₁ lam₂ σ τ ρ : ℤ}
    (hA : IsLinkedSystemSGDDTypeII A k lam₁ lam₂ σ τ ρ)
    (heq : ∀ i j, i ≠ j → Matrix.IsEquitablePartition Prod.fst (M i j) (A i j))
    (hk : (p : ℤ) ∣ k) (hl₁ : (p : ℤ) ∣ lam₁) (hl₂ : (p : ℤ) ∣ lam₂)
    (hσ : (p : ℤ) ∣ σ) (hτ : (p : ℤ) ∣ τ) (hρ : (p : ℤ) ∣ ρ) (j₀ : I) :
    IsSelfOrthogonalSubspaceCode
      (rowSpaceCode F fun i : {i : I // i ≠ j₀} ↦ M i.1 j₀) :=
  theorem_2_selfOrthogonal (fun i : {i : I // i ≠ j₀} ↦ A i.1 j₀)
    (fun i : {i : I // i ≠ j₀} ↦ M i.1 j₀)
    (example_5_lsgdd2_mul_transpose_dvd hA hk hl₁ hl₂ hσ hτ hρ j₀)
    (fun i ↦ heq i.1 j₀ i.2) card_filter_prod_fst Fintype.card_pos
    (prod_fst_comm_of_linked (isLinkedSystemSGDDTypeII_iff.mp hA).2.1 heq j₀)

/-- LCD subspace code from augmented canonical-partition quotient matrices of a linked system
of SGDDs of type II. -/
theorem example_7_lsgdd2_quotient_lcd {F I m n : Type*} [Field F] {p : ℕ} [CharP F p]
    [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n] [Nonempty n]
    (A : I → I → Matrix (m × n) (m × n) ℤ) (M : I → I → Matrix m m ℤ) {k lam₁ lam₂ σ τ ρ : ℤ}
    (hA : IsLinkedSystemSGDDTypeII A k lam₁ lam₂ σ τ ρ)
    (heq : ∀ i j, i ≠ j → Matrix.IsEquitablePartition Prod.fst (M i j) (A i j))
    (hk : (p : ℤ) ∣ k) (hl₁ : (p : ℤ) ∣ lam₁) (hl₂ : (p : ℤ) ∣ lam₂)
    (hσ : (p : ℤ) ∣ σ) (hτ : (p : ℤ) ∣ τ) (hρ : (p : ℤ) ∣ ρ) (j₀ : I) :
    IsLCDSubspaceCode
      (augmentedRowSpaceCode F fun i : {i : I // i ≠ j₀} ↦ M i.1 j₀) :=
  theorem_2_lcd (fun i : {i : I // i ≠ j₀} ↦ A i.1 j₀)
    (fun i : {i : I // i ≠ j₀} ↦ M i.1 j₀)
    (example_5_lsgdd2_mul_transpose_dvd hA hk hl₁ hl₂ hσ hτ hρ j₀)
    (fun i ↦ heq i.1 j₀ i.2) card_filter_prod_fst Fintype.card_pos
    (prod_fst_comm_of_linked (isLinkedSystemSGDDTypeII_iff.mp hA).2.1 heq j₀)

/-! #### Example 8: Orbit Matrices of Symmetric Designs and Linked Systems -/

/-- Row-sum identity for the orbit matrix `M` of a symmetric `(v, k, λ)` design with constant
row sum `k` under an equal-length orbit partition of size `ω > 0`. -/
theorem example_8_symmDesign_orbit_row_sum {v t : Type*} [Fintype v] [Fintype t] [DecidableEq t]
    {π : v → t} {A : Matrix v v ℤ} {M : Matrix t t ℤ} {ω : ℕ} {k : ℤ}
    (hrow : ∀ x : v, ∑ y : v, A x y = k)
    (heq : Matrix.IsEquitablePartition π M A)
    (hcell : ∀ r : t, (Finset.univ.filter fun x : v ↦ π x = r).card = ω) (hω : 0 < ω) :
    ∀ i : t, ∑ j : t, M i j = k := by
  rw [Matrix.isEquitablePartition_iff] at heq
  intro i
  have hne : (Finset.univ.filter fun x : v ↦ π x = i).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    have hc := hcell i
    rw [hemp, Finset.card_empty] at hc
    omega
  rcases hne with ⟨x, hx⟩
  have hπx : π x = i := (Finset.mem_filter.mp hx).2
  calc
    ∑ j : t, M i j = ∑ j : t, ∑ y ∈ Finset.univ.filter (fun y : v ↦ π y = j), A x y := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← hπx, heq x j]
    _ = ∑ y : v, A x y := by
      simpa using (Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
        (g := π) (fun _ _ ↦ Finset.mem_univ _) (fun y ↦ A x y))
    _ = k := hrow x

private lemma quotient_of_linear_comb_one_allOnes {v t : Type*} [Fintype v] [DecidableEq v]
    [DecidableEq t] {π : v → t} {Q : Matrix t t ℤ} {ω : ℕ} {k lam : ℤ}
    (heqProd :
      Matrix.IsEquitablePartition π Q
        ((k - lam) • (1 : Matrix v v ℤ) + lam • allOnesMat v))
    (hcell : ∀ r : t, (Finset.univ.filter fun x : v ↦ π x = r).card = ω) (hω : 0 < ω) :
    ∀ r s : t, Q r s = lam * (ω : ℤ) + if r = s then k - lam else 0 := by
  rw [Matrix.isEquitablePartition_iff] at heqProd
  intro r s
  have hne : (Finset.univ.filter fun x : v ↦ π x = r).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    have hc := hcell r
    rw [hemp, Finset.card_empty] at hc
    omega
  rcases hne with ⟨x, hx⟩
  have hπx : π x = r := (Finset.mem_filter.mp hx).2
  have hrs := heqProd x s
  rw [hπx] at hrs
  rw [← hrs]
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, allOnesMat_apply, smul_eq_mul,
    mul_one]
  rw [Finset.sum_add_distrib, Finset.sum_const, hcell s, nsmul_eq_mul]
  have hdelta :
      (∑ y ∈ Finset.univ.filter (fun y : v ↦ π y = s),
        (k - lam) * if x = y then (1 : ℤ) else 0) =
        if r = s then k - lam else 0 := by
    by_cases h : r = s
    · subst h
      simp only [↓reduceIte]
      rw [Finset.sum_eq_single x]
      · simp
      · intro y _ hyx
        simp [Ne.symm hyx]
      · intro hnot
        exact False.elim (hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hπx⟩))
    · simp only [h, ↓reduceIte]
      refine Finset.sum_eq_zero fun y hy ↦ ?_
      have hπy : π y = s := (Finset.mem_filter.mp hy).2
      have hxy : x ≠ y := fun heqxy ↦ h (hπx.symm.trans (heqxy ▸ hπy))
      simp [hxy]
  rw [hdelta]
  ring

/-- Column-Gram identity `∑ i, M i j * M i s = λ * ω + δ_{js} * (k - λ)` for the orbit matrix
`M` of a symmetric `(v, k, λ)` design under a group action with orbits of equal length `ω > 0`. -/
theorem example_8_symmDesign_orbit_gram {G v t : Type*} [Group G] [MulAction G v]
    [Fintype v] [DecidableEq v] [Fintype t] [DecidableEq t]
    {π : v → t} {A : Matrix v v ℤ} {M : Matrix t t ℤ} {ω : ℕ} {k lam : ℤ}
    (hgramT : Aᵀ * A = (k - lam) • (1 : Matrix v v ℤ) + lam • allOnesMat v)
    (horb : ∀ x y : v, π x = π y ↔ ∃ g : G, g • x = y)
    (hcell : ∀ r : t, (Finset.univ.filter fun x : v ↦ π x = r).card = ω) (hω : 0 < ω)
    (hinv : ∀ (g : G) (x y : v), A (g • x) (g • y) = A x y)
    (heq : Matrix.IsEquitablePartition π M A) :
    ∀ j s : t, ∑ i : t, M i j * M i s = lam * (ω : ℤ) + if j = s then k - lam else 0 := by
  have hcomm : charMat π * (charMat π)ᵀ * Aᵀ = Aᵀ * (charMat π * (charMat π)ᵀ) :=
    charMat_mul_transpose_comm_of_orbit_action horb hcell hω hinv heq
  have heqT : Matrix.IsEquitablePartition π Mᵀ Aᵀ :=
    isEquitablePartition_iff_mul_charMat.mpr (transpose_mul_charMat_of_commute heq hcell hω hcomm)
  have heqTT : Matrix.IsEquitablePartition π (Mᵀ)ᵀ (Aᵀ)ᵀ := by
    rw [Matrix.transpose_transpose, Matrix.transpose_transpose]
    exact heq
  have hcommT : charMat π * (charMat π)ᵀ * (Aᵀ)ᵀ = (Aᵀ)ᵀ * (charMat π * (charMat π)ᵀ) :=
    charMat_mul_transpose_comm_of_isEquitablePartition_transpose heqT heqTT
  have heqProd := (mul_transpose_mul_charMat heqT heqT hcell hω hcommT).2.1
  rw [Matrix.transpose_transpose, Matrix.transpose_transpose, hgramT] at heqProd
  intro j s
  have h := quotient_of_linear_comb_one_allOnes heqProd hcell hω j s
  simpa [Matrix.mul_apply, Matrix.transpose_apply] using h

/-- Row-Gram identity `∑ j, M i j * M s j = λ * ω + δ_{is} * (k - λ)` for the orbit matrix
`M` of a symmetric `(v, k, λ)` design under an equal-length orbit partition of size `ω > 0`. -/
theorem example_8_symmDesign_orbit_gram_rows {G v t : Type*} [Group G] [MulAction G v]
    [Fintype v] [DecidableEq v] [Fintype t] [DecidableEq t]
    {π : v → t} {A : Matrix v v ℤ} {M : Matrix t t ℤ} {ω : ℕ} {k lam : ℤ}
    (hgram : A * Aᵀ = (k - lam) • (1 : Matrix v v ℤ) + lam • allOnesMat v)
    (horb : ∀ x y : v, π x = π y ↔ ∃ g : G, g • x = y)
    (hcell : ∀ r : t, (Finset.univ.filter fun x : v ↦ π x = r).card = ω) (hω : 0 < ω)
    (hinv : ∀ (g : G) (x y : v), A (g • x) (g • y) = A x y)
    (heq : Matrix.IsEquitablePartition π M A) :
    ∀ i s : t, ∑ j : t, M i j * M s j = lam * (ω : ℤ) + if i = s then k - lam else 0 := by
  have hcomm : charMat π * (charMat π)ᵀ * Aᵀ = Aᵀ * (charMat π * (charMat π)ᵀ) :=
    charMat_mul_transpose_comm_of_orbit_action horb hcell hω hinv heq
  have heqProd := (mul_transpose_mul_charMat heq heq hcell hω hcomm).2.1
  rw [hgram] at heqProd
  intro i s
  have h := quotient_of_linear_comb_one_allOnes heqProd hcell hω i s
  simpa [Matrix.mul_apply, Matrix.transpose_apply] using h

/-- Self-orthogonal subspace code from orbit matrices of a linked system of symmetric designs
with parameters `(k, lam, σ, τ)` (noting that the source text writes `λ₁, λ₂` for `λ`). -/
theorem example_8_lsd_orbit_selfOrthogonal {F G I v t : Type*} [Field F] {p : ℕ} [CharP F p]
    [Group G] [MulAction G v] [Fintype v] [DecidableEq v] [Fintype t] [DecidableEq t]
    {π : v → t} (A : I → I → Matrix v v ℤ) (M : I → I → Matrix t t ℤ) {ω : ℕ}
    {k lam σ τ : ℤ}
    (hA : IsLinkedSystemSymmetricDesigns A k lam σ τ)
    (horb : ∀ x y : v, π x = π y ↔ ∃ g : G, g • x = y)
    (hcell : ∀ r : t, (Finset.univ.filter fun x : v ↦ π x = r).card = ω) (hω : 0 < ω)
    (hinv : ∀ i j, i ≠ j → ∀ (g : G) (x y : v), A i j (g • x) (g • y) = A i j x y)
    (heq : ∀ i j, i ≠ j → Matrix.IsEquitablePartition π (M i j) (A i j))
    (hk : (p : ℤ) ∣ k) (hlam : (p : ℤ) ∣ lam) (hσ : (p : ℤ) ∣ σ) (hτ : (p : ℤ) ∣ τ)
    (j₀ : I) :
    IsSelfOrthogonalSubspaceCode
      (rowSpaceCode F fun i : {i : I // i ≠ j₀} ↦ M i.1 j₀) := by
  have hdvd := example_3_lsd_mul_transpose_dvd hA hk hlam hσ hτ j₀
  have hcomm : ∀ a : {i : I // i ≠ j₀},
      charMat π * (charMat π)ᵀ * (A a.1 j₀)ᵀ = (A a.1 j₀)ᵀ * (charMat π * (charMat π)ᵀ) :=
    fun a ↦ charMat_mul_transpose_comm_of_orbit_action horb hcell hω (hinv a.1 j₀ a.2)
      (heq a.1 j₀ a.2)
  exact theorem_2_selfOrthogonal (fun i : {i : I // i ≠ j₀} ↦ A i.1 j₀)
    (fun i : {i : I // i ≠ j₀} ↦ M i.1 j₀) hdvd (fun i ↦ heq i.1 j₀ i.2) hcell hω hcomm

/-- LCD subspace code from augmented orbit matrices of a linked system of symmetric designs
with parameters `(k, lam, σ, τ)` (noting that the source text writes `λ₁, λ₂` for `λ`). -/
theorem example_8_lsd_orbit_lcd {F G I v t : Type*} [Field F] {p : ℕ} [CharP F p]
    [Group G] [MulAction G v] [Fintype v] [DecidableEq v] [Fintype t] [DecidableEq t]
    {π : v → t} (A : I → I → Matrix v v ℤ) (M : I → I → Matrix t t ℤ) {ω : ℕ}
    {k lam σ τ : ℤ}
    (hA : IsLinkedSystemSymmetricDesigns A k lam σ τ)
    (horb : ∀ x y : v, π x = π y ↔ ∃ g : G, g • x = y)
    (hcell : ∀ r : t, (Finset.univ.filter fun x : v ↦ π x = r).card = ω) (hω : 0 < ω)
    (hinv : ∀ i j, i ≠ j → ∀ (g : G) (x y : v), A i j (g • x) (g • y) = A i j x y)
    (heq : ∀ i j, i ≠ j → Matrix.IsEquitablePartition π (M i j) (A i j))
    (hk : (p : ℤ) ∣ k) (hlam : (p : ℤ) ∣ lam) (hσ : (p : ℤ) ∣ σ) (hτ : (p : ℤ) ∣ τ)
    (j₀ : I) :
    IsLCDSubspaceCode
      (augmentedRowSpaceCode F fun i : {i : I // i ≠ j₀} ↦ M i.1 j₀) := by
  have hdvd := example_3_lsd_mul_transpose_dvd hA hk hlam hσ hτ j₀
  have hcomm : ∀ a : {i : I // i ≠ j₀},
      charMat π * (charMat π)ᵀ * (A a.1 j₀)ᵀ = (A a.1 j₀)ᵀ * (charMat π * (charMat π)ᵀ) :=
    fun a ↦ charMat_mul_transpose_comm_of_orbit_action horb hcell hω (hinv a.1 j₀ a.2)
      (heq a.1 j₀ a.2)
  exact theorem_2_lcd (fun i : {i : I // i ≠ j₀} ↦ A i.1 j₀)
    (fun i : {i : I // i ≠ j₀} ↦ M i.1 j₀) hdvd (fun i ↦ heq i.1 j₀ i.2) hcell hω hcomm

/-! #### Example 9: Quotient Matrices of Mutually Quasi-Unbiased Weighing Matrices -/

/-- Self-orthogonal subspace code from quotient matrices of mutually quasi-unbiased weighing
matrices under an equal-cell-size equitable partition satisfying `C Cᵀ Wᵢᵀ = Wᵢᵀ C Cᵀ`. -/
theorem example_9_mquwm_quotient_selfOrthogonal {F I n t : Type*} [Field F] {p : ℕ} [CharP F p]
    [Fintype n] [DecidableEq n] [Fintype t] [DecidableEq t]
    {π : n → t} (W : I → Matrix n n ℤ) (M : I → Matrix t t ℤ) {k l a d : ℕ}
    (hW : IsMutuallyQuasiUnbiasedWeighing W k l a)
    (hpk : p ∣ k) (hpa : p ^ 2 ∣ a)
    (heq : ∀ i, Matrix.IsEquitablePartition π (M i) (W i))
    (hcell : ∀ r : t, (Finset.univ.filter fun x : n ↦ π x = r).card = d) (hd : 0 < d)
    (hcomm : ∀ i,
      charMat π * (charMat π)ᵀ * (W i)ᵀ = (W i)ᵀ * (charMat π * (charMat π)ᵀ)) :
    IsSelfOrthogonalSubspaceCode (rowSpaceCode F M) :=
  theorem_2_selfOrthogonal W M (mquwm_mul_transpose_dvd hW hpk hpa) heq hcell hd hcomm

/-- LCD subspace code from augmented quotient matrices of mutually quasi-unbiased weighing
matrices under an equal-cell-size equitable partition satisfying `C Cᵀ Wᵢᵀ = Wᵢᵀ C Cᵀ`. -/
theorem example_9_mquwm_quotient_lcd {F I n t : Type*} [Field F] {p : ℕ} [CharP F p]
    [Fintype n] [DecidableEq n] [Fintype t] [DecidableEq t]
    {π : n → t} (W : I → Matrix n n ℤ) (M : I → Matrix t t ℤ) {k l a d : ℕ}
    (hW : IsMutuallyQuasiUnbiasedWeighing W k l a)
    (hpk : p ∣ k) (hpa : p ^ 2 ∣ a)
    (heq : ∀ i, Matrix.IsEquitablePartition π (M i) (W i))
    (hcell : ∀ r : t, (Finset.univ.filter fun x : n ↦ π x = r).card = d) (hd : 0 < d)
    (hcomm : ∀ i,
      charMat π * (charMat π)ᵀ * (W i)ᵀ = (W i)ᵀ * (charMat π * (charMat π)ᵀ)) :
    IsLCDSubspaceCode (augmentedRowSpaceCode F M) :=
  theorem_2_lcd W M (mquwm_mul_transpose_dvd hW hpk hpa) heq hcell hd hcomm

end

end Papers.arxiv_2407_05695
