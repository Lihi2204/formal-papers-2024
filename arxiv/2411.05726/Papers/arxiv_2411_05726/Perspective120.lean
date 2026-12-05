module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benjamin Testart, "Generating trees growing
   on the left for pattern-avoiding inversion sequences", arXiv:2411.05726,
   https://arxiv.org/abs/2411.05726, DOI: https://doi.org/10.46298/dmtcs.14716. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_05726.LeftTree
public import Papers.arxiv_2411_05726.SeriesKernel

import Mathlib.Tactic.Ring

/-!
# Section 5 Perspective: Rules `Ω'_120`, `Ω''_120` and Radical Generating Functions

Formalization of the commitment and jumping rules $\Omega'_{120}$ and $\Omega''_{120}$ and their
bivariate radical generating functions from Section 5 of Benjamin Testart, *Generating trees
growing on the left for pattern-avoiding inversion sequences* (`arXiv:2411.05726`, DMTCS 27:1,
2025), verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Commitment rule `Ω'_120` and radical generating function `gfA120`**:
   Computable recurrence `aCoeff120Nat`, quadratic equation `gfA120_quadratic`, exact radical
   closed form `gfA120_closed_form` via `PowerSeries.posSqrt`, definition of `omega120Prime`,
   and level-`0..4` count agreement with $\mathcal{I}(120)$.
2. **Jumping rule `Ω''_120` and radical generating function `gfB120`**:
   Computable integer recurrence `bCoeff120Int` / `bCoeff120Nat`, exact radical closed form
   `gfB120_from_coeff_eq` and `two_mul_X_sub_one_mul_gfB120` via `eq_of_sq_eq_of_constantCoeff`,
   truncated jumping productions `omega120DoublePrimeNext`, recursive level multisets
   `omega120DoublePrimeLevel`, and level-`0..4` count agreement with $\mathcal{I}(120)$.

## Main declarations

- `Papers.arxiv_2411_05726.aCoeff120Nat`, `Papers.arxiv_2411_05726.discA120`,
  `Papers.arxiv_2411_05726.gfA120`, `Papers.arxiv_2411_05726.gfA120_quadratic`,
  `Papers.arxiv_2411_05726.gfA120_closed_form`, `Papers.arxiv_2411_05726.omega120Prime`,
  `Papers.arxiv_2411_05726.omega120Prime_card_eq_avoidsFinset_le_four`.
- `Papers.arxiv_2411_05726.bCoeff120Int`, `Papers.arxiv_2411_05726.bCoeff120Int_nonneg`,
  `Papers.arxiv_2411_05726.bCoeff120Nat`, `Papers.arxiv_2411_05726.bCoeff120Nat_cast_int`,
  `Papers.arxiv_2411_05726.bCoeff120Nat_eq`, `Papers.arxiv_2411_05726.discB120`,
  `Papers.arxiv_2411_05726.radB120`, `Papers.arxiv_2411_05726.gfB120`,
  `Papers.arxiv_2411_05726.bCoeff120`, `Papers.arxiv_2411_05726.bCoeff120_eq`,
  `Papers.arxiv_2411_05726.omega120DoublePrimeNext`,
  `Papers.arxiv_2411_05726.omega120DoublePrimeLevel`,
  `Papers.arxiv_2411_05726.omega120DoublePrimeLevel_succ`,
  `Papers.arxiv_2411_05726.gfB120_from_coeff_eq`,
  `Papers.arxiv_2411_05726.two_mul_X_sub_one_mul_gfB120`,
  `Papers.arxiv_2411_05726.omega120DoublePrime_card_eq_avoidsFinset_le_four`.

## Source correspondence

Corresponds to `main.tex` (Section 5, lines 598–615):
- Rule `\Omega'_{120}` and generating function for `a_{\ell,k}` (`main.tex:598-606`):
  `aCoeff120Nat`, `gfA120`, `gfA120_quadratic`, `gfA120_closed_form`, `omega120Prime`.
- Rule `\Omega''_{120}` and generating function for `b_{\ell,k}` (`main.tex:607-615`):
  `bCoeff120Int`, `bCoeff120Int_nonneg`, `bCoeff120Nat`, `bCoeff120Nat_eq`, `gfB120`,
  `omega120DoublePrimeNext`, `omega120DoublePrimeLevel`, `gfB120_from_coeff_eq`,
  `two_mul_X_sub_one_mul_gfB120`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2411_05726

open Finset
open scoped Polynomial PowerSeries
open PowerSeries

private theorem avoidsFinset_eq_filter (n : ℕ) (P : Finset (Σ k : ℕ, Fin k → ℕ)) :
    avoidsFinset n P = Finset.univ.filter fun σ : InversionSeq n ↦ ∀ p ∈ P, Avoids σ p.2 := by
  ext σ; simp

private theorem poly_sum_coeff {S ι : Type*} [Semiring S] (s : Finset ι)
    (f : ι → S[X]) (k : ℕ) :
    (∑ i ∈ s, f i).coeff k = ∑ i ∈ s, (f i).coeff k := by
  simp

/-! ### 1. Rule `Ω'_120` and radical generating function `gfA120` -/

section Omega120Prime

private def cCoeff120Nat (l k : ℕ) : ℕ :=
  match l with
  | 0 => 0
  | 1 => if k = 0 then 1 else 0
  | 2 => if k = 0 then 1 else if k = 1 then 1 else 0
  | m + 3 =>
    2 * cCoeff120Nat (m + 2) k +
      if 0 < k then
        ∑ i ∈ (Finset.Ico 1 (m + 3)).attach, ∑ j ∈ Finset.range k,
          cCoeff120Nat i.1 j * cCoeff120Nat (m + 3 - i.1) (k - 1 - j)
      else 0
termination_by l
decreasing_by
  · omega
  · exact (Finset.mem_Ico.mp i.2).2
  · have hi := Finset.mem_Ico.mp i.2; omega

private theorem cCoeff120Nat_eq_zero_of_le (l k : ℕ) (hk : l ≤ k) : cCoeff120Nat l k = 0 := by
  induction l using Nat.strong_induction_on generalizing k with | _ l ih =>
  rcases l with _ | _ | _ | m
  · rw [cCoeff120Nat]
  · rw [cCoeff120Nat]; split_ifs <;> omega
  · rw [cCoeff120Nat]; split_ifs <;> omega
  · rw [cCoeff120Nat]
    have h1 : cCoeff120Nat (m + 2) k = 0 := ih (m + 2) (by omega) k (by omega)
    rw [h1, mul_zero, zero_add]
    split_ifs with hk0
    · refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j hj ↦ ?_
      have hi := Finset.mem_Ico.mp i.2
      have hj' := Finset.mem_range.mp hj
      by_cases hij : i.1 ≤ j
      · rw [ih i.1 hi.2 j hij, zero_mul]
      · rw [ih (m + 3 - i.1) (by omega) (k - 1 - j) (by omega), mul_zero]
    · rfl

/-- Computable coefficients `a_{l, k}` of the commitment succession rule `Ω'_120`. -/
def aCoeff120Nat (l k : ℕ) : ℕ :=
  ∑ m ∈ Finset.range (l + 1), cCoeff120Nat m k

/-- `aCoeff120Nat l k = 0` whenever `l ≤ k`. -/
theorem aCoeff120Nat_eq_zero_of_le (l k : ℕ) (hk : l ≤ k) : aCoeff120Nat l k = 0 := by
  rw [aCoeff120Nat]
  exact Finset.sum_eq_zero fun m hm ↦ cCoeff120Nat_eq_zero_of_le m k (by
    have := Finset.mem_range.mp hm; omega)

private theorem aCoeff120Nat_succ (l k : ℕ) :
    aCoeff120Nat (l + 1) k = aCoeff120Nat l k + cCoeff120Nat (l + 1) k := by
  simp [aCoeff120Nat, Finset.sum_range_succ]

/-- Local invertibility of `2` in `Polynomial ℚ` for `PowerSeries.posSqrt`. -/
noncomputable local instance instInvertibleTwoPolyPerspective : Invertible (2 : Polynomial ℚ) :=
  ⟨Polynomial.C (1 / 2),
    by rw [← map_ofNat Polynomial.C 2, ← Polynomial.C_mul]; norm_num,
    by rw [← map_ofNat Polynomial.C 2, ← Polynomial.C_mul]; norm_num⟩

/-- Discriminant `1 - (4u + 4)t + (4u + 4)t^2` of the radical generating function for `a_{l,k}`. -/
noncomputable def discA120 : (Polynomial ℚ)⟦X⟧ :=
  1 - C (4 * Polynomial.X + 4) * X + C (4 * Polynomial.X + 4) * X ^ 2

/-- Definitional unfolding of `discA120`. -/
theorem discA120_def :
    discA120 = 1 - C (4 * Polynomial.X + 4) * X + C (4 * Polynomial.X + 4) * X ^ 2 := by rfl

/-- The constant coefficient of `discA120` is `1`. -/
@[simp]
theorem constantCoeff_discA120 : constantCoeff discA120 = 1 := by
  rw [discA120_def]; simp

/-- Bivariate generating function `∑_{l,k ≥ 0} a_{l, k} t^l u^k` in `(Polynomial ℚ)⟦X⟧`. -/
noncomputable def gfA120 : (Polynomial ℚ)⟦X⟧ :=
  mk fun l ↦ ∑ k ∈ Finset.range (l + 1), Polynomial.C (aCoeff120Nat l k : ℚ) * Polynomial.X ^ k

/-- Definitional unfolding of `gfA120`. -/
theorem gfA120_def :
    gfA120 =
      mk fun l ↦
        ∑ k ∈ Finset.range (l + 1), Polynomial.C (aCoeff120Nat l k : ℚ) * Polynomial.X ^ k := by
  rfl

private noncomputable def gfC120 : (Polynomial ℚ)⟦X⟧ :=
  mk fun l ↦ ∑ k ∈ Finset.range (l + 1), Polynomial.C (cCoeff120Nat l k : ℚ) * Polynomial.X ^ k

private theorem coeff_coeff_gfC120 (l k : ℕ) :
    (coeff l gfC120).coeff k = (cCoeff120Nat l k : ℚ) := by
  rw [gfC120, coeff_mk, poly_sum_coeff]
  simp only [Polynomial.coeff_C_mul_X_pow]
  by_cases h : k < l + 1
  · rw [Finset.sum_eq_single k]
    · simp
    · intro j _ hjk; simp [hjk.symm]
    · intro hk; exact absurd (Finset.mem_range.mpr h) hk
  · rw [Finset.sum_eq_zero, cCoeff120Nat_eq_zero_of_le l k (by omega), Nat.cast_zero]
    intro j hj
    have hj' := Finset.mem_range.mp hj
    simp [show k ≠ j by omega]

private theorem coeff_coeff_gfA120 (l k : ℕ) :
    (coeff l gfA120).coeff k = (aCoeff120Nat l k : ℚ) := by
  rw [gfA120_def, coeff_mk, poly_sum_coeff]
  simp only [Polynomial.coeff_C_mul_X_pow]
  by_cases h : k < l + 1
  · rw [Finset.sum_eq_single k]
    · simp
    · intro j _ hjk; simp [hjk.symm]
    · intro hk; exact absurd (Finset.mem_range.mpr h) hk
  · rw [Finset.sum_eq_zero, aCoeff120Nat_eq_zero_of_le l k (by omega), Nat.cast_zero]
    intro j hj
    have hj' := Finset.mem_range.mp hj
    simp [show k ≠ j by omega]

private theorem one_sub_X_mul_gfA120 : (1 - X) * gfA120 = gfC120 := by
  ext l k
  cases l with
  | zero =>
    rw [coeff_zero_eq_constantCoeff, map_mul, map_sub,
      constantCoeff_one, constantCoeff_X, sub_zero, one_mul,
      ← coeff_zero_eq_constantCoeff, coeff_coeff_gfA120, coeff_coeff_gfC120,
      aCoeff120Nat]
    simp [cCoeff120Nat]
  | succ l =>
    rw [sub_mul, one_mul, LinearMap.map_sub, coeff_succ_X_mul, Polynomial.coeff_sub,
      coeff_coeff_gfA120, coeff_coeff_gfA120, coeff_coeff_gfC120, aCoeff120Nat_succ]
    push_cast; ring

private theorem gfC120_rec_eq :
    gfC120 = X - X ^ 2 + 2 * X * gfC120 + C Polynomial.X * gfC120 ^ 2 := by
  have h0 : coeff 0 gfC120 = 0 := by
    ext j; rw [coeff_coeff_gfC120, cCoeff120Nat]; simp
  have h0c : constantCoeff gfC120 = 0 := by
    rw [← coeff_zero_eq_constantCoeff, h0]
  ext l k
  rcases l with _ | _ | _ | m
  · rw [h0, coeff_zero_eq_constantCoeff]
    simp [h0c]
  · have h1 : coeff 1 (X ^ 2 : (Polynomial ℚ)⟦X⟧) = 0 := by simp [coeff_X_pow]
    have h2 : coeff 1 (2 * X * gfC120) = 0 := by
      rw [show (2 : (Polynomial ℚ)⟦X⟧) = C 2 from rfl, mul_assoc, coeff_C_mul,
        coeff_succ_X_mul, h0, mul_zero]
    have h3 : coeff 1 (C Polynomial.X * gfC120 ^ 2) = 0 := by
      rw [coeff_C_mul, sq, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
      have hs : ∑ x ∈ Finset.range 2, coeff x gfC120 * coeff (1 - x) gfC120 = 0 := by
        rw [Finset.sum_range_succ, Finset.sum_range_one]; simp [h0]
      rw [hs, mul_zero]
    rw [LinearMap.map_add, LinearMap.map_add, LinearMap.map_sub, coeff_X, h1, h2, h3]
    simp only [ite_true, sub_zero, add_zero]
    rw [coeff_coeff_gfC120, cCoeff120Nat]
    simp only [Polynomial.coeff_one]
    split_ifs <;> simp
  · have h1 : coeff 1 gfC120 = 1 := by
      ext j; rw [coeff_coeff_gfC120, cCoeff120Nat]; simp [Polynomial.coeff_one]
    have h2 : coeff 2 (2 * X * gfC120) = 2 := by
      rw [show (2 : (Polynomial ℚ)⟦X⟧) = C 2 from rfl, mul_assoc, coeff_C_mul, coeff_succ_X_mul,
        h1, mul_one]
    have h3 : coeff 2 (C Polynomial.X * gfC120 ^ 2) = Polynomial.X := by
      rw [coeff_C_mul, sq, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
      have hs : ∑ i ∈ Finset.range 3, coeff i gfC120 * coeff (2 - i) gfC120 = 1 := by
        rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
        simp [h0, h1]
      rw [hs, mul_one]
    have hx : coeff 2 (X - X ^ 2 : (Polynomial ℚ)⟦X⟧) = -1 := by
      simp [coeff_X, coeff_X_pow]
    rw [LinearMap.map_add, LinearMap.map_add, hx, h2, h3, coeff_coeff_gfC120, cCoeff120Nat]
    simp only [Polynomial.coeff_add, Polynomial.coeff_neg, Polynomial.coeff_one,
      Polynomial.coeff_X]
    rcases k with _ | _ | k <;> simp
    norm_num
  · have hx : coeff (m + 3) (X - X ^ 2 : (Polynomial ℚ)⟦X⟧) = 0 := by
      simp [coeff_X, coeff_X_pow]
    have h2 : coeff (m + 3) (2 * X * gfC120) = 2 * coeff (m + 2) gfC120 := by
      rw [show (2 : (Polynomial ℚ)⟦X⟧) = C 2 from rfl, mul_assoc, coeff_C_mul,
        coeff_succ_X_mul]
    have h3 : coeff (m + 3) (C Polynomial.X * gfC120 ^ 2) =
        Polynomial.X * ∑ i ∈ Finset.Ico 1 (m + 3),
          coeff i gfC120 * coeff (m + 3 - i) gfC120 := by
      rw [coeff_C_mul, sq, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
      congr 1
      rw [Finset.sum_range_succ, Nat.sub_self, h0, mul_zero, add_zero, ← Nat.Ico_zero_eq_range,
        Finset.sum_eq_sum_Ico_succ_bot (by omega), h0, zero_mul, zero_add]
    rw [LinearMap.map_add, LinearMap.map_add, hx, zero_add, h2, h3, Polynomial.coeff_add,
      show (2 * coeff (m + 2) gfC120).coeff k = 2 * (coeff (m + 2) gfC120).coeff k by
        rw [← Polynomial.C_ofNat, Polynomial.coeff_C_mul],
      coeff_coeff_gfC120, coeff_coeff_gfC120, cCoeff120Nat]
    push_cast
    congr 1
    cases k with
    | zero => simp
    | succ k' =>
      simp only [Nat.succ_pos, ↓reduceIte, Nat.add_sub_cancel, Polynomial.coeff_X_mul,
        poly_sum_coeff]
      have hpoly : ∀ i ∈ Finset.Ico 1 (m + 3),
          (coeff i gfC120 * coeff (m + 3 - i) gfC120).coeff k' =
            ∑ j ∈ Finset.range (k' + 1),
              (cCoeff120Nat i j : ℚ) * (cCoeff120Nat (m + 3 - i) (k' - j) : ℚ) := by
        intro i _
        rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [coeff_coeff_gfC120, coeff_coeff_gfC120]
      rw [Finset.sum_congr rfl hpoly]
      rw [Finset.sum_attach (Finset.Ico 1 (m + 3)) fun i ↦
        ∑ j ∈ Finset.range (k' + 1),
          (cCoeff120Nat i j : ℚ) * (cCoeff120Nat (m + 3 - i) (k' - j) : ℚ)]

/-- Quadratic functional equation `(1 - 2t) A = t + u(1 - t) A^2` satisfied by `gfA120`. -/
theorem gfA120_quadratic :
    (1 - 2 * X) * gfA120 = X + C Polynomial.X * (1 - X) * gfA120 ^ 2 := by
  have hmul : (1 - X) * ((1 - 2 * X) * gfA120 - (X + C Polynomial.X * (1 - X) * gfA120 ^ 2)) =
      0 := by
    have hrec := gfC120_rec_eq
    have hCA : (1 - X) * gfA120 = gfC120 := one_sub_X_mul_gfA120
    calc
      (1 - X) * ((1 - 2 * X) * gfA120 - (X + C Polynomial.X * (1 - X) * gfA120 ^ 2))
          = (1 - 2 * X) * ((1 - X) * gfA120) - (X - X ^ 2) -
              C Polynomial.X * ((1 - X) * gfA120) ^ 2 := by ring
      _ = (1 - 2 * X) * gfC120 - (X - X ^ 2) - C Polynomial.X * gfC120 ^ 2 := by rw [hCA]
      _ = 0 := by linear_combination hrec
  have hu : IsUnit (1 - X : (Polynomial ℚ)⟦X⟧) := isUnit_iff_constantCoeff.mpr (by simp)
  exact sub_eq_zero.mp (hu.mul_right_eq_zero.mp hmul)

/-- Closed-form radical relation for `gfA120` matching `main.tex:606`:
`2 * u * (t - 1) * A = 2 * t - 1 + sqrt(discA120)`. -/
theorem gfA120_closed_form :
    2 * C Polynomial.X * (X - 1) * gfA120 = 2 * X - 1 + posSqrt discA120 := by
  set D : (Polynomial ℚ)⟦X⟧ := 2 * C Polynomial.X * (X - 1) * gfA120 - (2 * X - 1)
  have hq := gfA120_quadratic
  have hD2 : D ^ 2 = discA120 := by
    have hC4 : C (4 * Polynomial.X + 4 : Polynomial ℚ) = 4 * C Polynomial.X + 4 := by
      simp [map_add, map_mul, map_ofNat]
    rw [discA120_def, hC4]
    dsimp only [D]
    linear_combination (4 * C Polynomial.X * (X - 1)) * hq
  have hgf0 : constantCoeff gfA120 = 0 := by
    ext k; rw [← coeff_zero_eq_constantCoeff, coeff_coeff_gfA120, aCoeff120Nat]
    simp [cCoeff120Nat]
  have hD0 : constantCoeff D = 1 := by
    dsimp only [D]; simp [hgf0]
  have hEq : D = posSqrt discA120 := eq_posSqrt_of_sq_eq hD0 hD2
  dsimp only [D] at hEq
  linear_combination hEq

/-- Commitment-based succession rule `Ω'_120` (`main.tex:599-604`). -/
def omega120Prime : SuccessionRule (ℕ × ℕ) where
  axiomLabel := (0, 0)
  children
    | (p, c) =>
      (p + 1, c) ::ₘ
        ((if 0 < c then {(p + 1, c - 1)} else 0) +
          if c = 0 then
            (Finset.Icc 1 p).val.bind fun l ↦
              (Finset.range l).val.bind fun k ↦
                Multiset.replicate (aCoeff120Nat l k) (p + 1 - l, k)
          else 0)

/-- Definitional unfolding of `omega120Prime`. -/
theorem omega120Prime_def :
    omega120Prime =
      { axiomLabel := (0, 0)
        children := fun (p, c) ↦
          (p + 1, c) ::ₘ
            ((if 0 < c then {(p + 1, c - 1)} else 0) +
              if c = 0 then
                (Finset.Icc 1 p).val.bind fun l ↦
                  (Finset.range l).val.bind fun k ↦
                    Multiset.replicate (aCoeff120Nat l k) (p + 1 - l, k)
              else 0) } := by rfl

private theorem cCoeff120Nat_zero (k : ℕ) : cCoeff120Nat 0 k = 0 := by rw [cCoeff120Nat]

private theorem cCoeff120Nat_one (k : ℕ) :
    cCoeff120Nat 1 k = if k = 0 then 1 else 0 := by rw [cCoeff120Nat]

private theorem cCoeff120Nat_two (k : ℕ) :
    cCoeff120Nat 2 k = if k = 0 then 1 else if k = 1 then 1 else 0 := by rw [cCoeff120Nat]

private theorem cCoeff120Nat_three (k : ℕ) :
    cCoeff120Nat 3 k = if k = 0 then 2 else if k = 1 then 4 else if k = 2 then 2 else 0 := by
  rcases k with _ | _ | _ | k
  · rw [cCoeff120Nat]; simp [cCoeff120Nat_two]
  · rw [cCoeff120Nat]
    simp only [Nat.succ_pos, ↓reduceIte, Nat.add_sub_cancel,
      Finset.sum_attach (Finset.Ico 1 3) (fun i ↦ ∑ j ∈ Finset.range 1,
        cCoeff120Nat i j * cCoeff120Nat (3 - i) (0 - j))]
    rw [show Finset.Ico 1 3 = ({1, 2} : Finset ℕ) by decide]
    simp [Finset.sum_pair (by decide : (1 : ℕ) ≠ 2), cCoeff120Nat_one, cCoeff120Nat_two]
  · rw [cCoeff120Nat]
    simp only [Nat.succ_pos, ↓reduceIte, Nat.add_sub_cancel,
      Finset.sum_attach (Finset.Ico 1 3) (fun i ↦ ∑ j ∈ Finset.range 2,
        cCoeff120Nat i j * cCoeff120Nat (3 - i) (1 - j))]
    rw [show Finset.Ico 1 3 = ({1, 2} : Finset ℕ) by decide]
    simp [Finset.sum_pair (by decide : (1 : ℕ) ≠ 2), Finset.sum_range_succ,
      cCoeff120Nat_one, cCoeff120Nat_two]
  · rw [cCoeff120Nat_eq_zero_of_le 3 (k + 3) (by omega)]; simp

private theorem aCoeff120Nat_le_three :
    aCoeff120Nat 1 0 = 1 ∧ aCoeff120Nat 2 0 = 2 ∧ aCoeff120Nat 2 1 = 1 ∧
    aCoeff120Nat 3 0 = 4 ∧ aCoeff120Nat 3 1 = 5 ∧ aCoeff120Nat 3 2 = 2 := by
  simp [aCoeff120Nat, Finset.sum_range_succ, cCoeff120Nat_zero, cCoeff120Nat_one,
    cCoeff120Nat_two, cCoeff120Nat_three]

/-- Filtered (`c = 0`) level counts `n = 0..4` of `omega120Prime` agree with `I_n(120)`. -/
theorem omega120Prime_card_eq_avoidsFinset_le_four :
    ∀ n ∈ ({0, 1, 2, 3, 4} : Finset ℕ),
      ((levelMultiset omega120Prime n).filter fun x ↦ x.2 = 0).card =
        (avoidsFinset n {⟨3, pat120⟩}).card := by
  have h10 := aCoeff120Nat_le_three.1
  have h20 := aCoeff120Nat_le_three.2.1
  have h21 := aCoeff120Nat_le_three.2.2.1
  have h30 := aCoeff120Nat_le_three.2.2.2.1
  have h31 := aCoeff120Nat_le_three.2.2.2.2.1
  have h32 := aCoeff120Nat_le_three.2.2.2.2.2
  have hc0 : omega120Prime.children (0, 0) = {(1, 0)} := by
    rw [omega120Prime_def]; simp
  have hc10 : omega120Prime.children (1, 0) = {(2, 0), (1, 0)} := by
    rw [omega120Prime_def]
    simp only [lt_irrefl, ↓reduceIte, zero_add]
    rw [show (Finset.Icc 1 1).val = ({1} : Multiset ℕ) by decide, Multiset.singleton_bind,
      show (Finset.range 1).val = ({0} : Multiset ℕ) by decide, Multiset.singleton_bind, h10]
    decide
  have hc20 : omega120Prime.children (2, 0) = {(3, 0), (2, 0), (1, 0), (1, 0), (1, 1)} := by
    rw [omega120Prime_def]
    simp only [lt_irrefl, ↓reduceIte, zero_add]
    rw [show (Finset.Icc 1 2).val = ({1, 2} : Multiset ℕ) by decide]
    simp only [Multiset.insert_eq_cons, Multiset.cons_bind, Multiset.singleton_bind]
    rw [show (Finset.range 1).val = ({0} : Multiset ℕ) by decide,
      show (Finset.range 2).val = ({0, 1} : Multiset ℕ) by decide]
    simp only [Multiset.insert_eq_cons, Multiset.cons_bind, Multiset.singleton_bind,
      h10, h20, h21]
    decide
  have hc11 : omega120Prime.children (1, 1) = {(2, 1), (2, 0)} := by
    rw [omega120Prime_def]; simp
  have hc30 : (omega120Prime.children (3, 0)).filter (fun x ↦ x.2 = 0) =
      {(4, 0), (3, 0), (2, 0), (2, 0), (1, 0), (1, 0), (1, 0), (1, 0)} := by
    rw [omega120Prime_def]
    simp only [lt_irrefl, ↓reduceIte, zero_add]
    rw [show (Finset.Icc 1 3).val = ({1, 2, 3} : Multiset ℕ) by decide]
    simp only [Multiset.insert_eq_cons, Multiset.cons_bind, Multiset.singleton_bind]
    rw [show (Finset.range 1).val = ({0} : Multiset ℕ) by decide,
      show (Finset.range 2).val = ({0, 1} : Multiset ℕ) by decide,
      show (Finset.range 3).val = ({0, 1, 2} : Multiset ℕ) by decide]
    simp only [Multiset.insert_eq_cons, Multiset.cons_bind, Multiset.singleton_bind,
      h10, h20, h21, h30, h31, h32]
    decide
  have hc21 : omega120Prime.children (2, 1) = {(3, 1), (3, 0)} := by
    rw [omega120Prime_def]; simp
  have hL0 : levelMultiset omega120Prime 0 = {(0, 0)} := by simp [omega120Prime_def]
  have hL1 : levelMultiset omega120Prime 1 = {(1, 0)} := by
    rw [levelMultiset_succ, hL0, Multiset.singleton_bind, hc0]
  have hL2 : levelMultiset omega120Prime 2 = {(2, 0), (1, 0)} := by
    rw [levelMultiset_succ, hL1, Multiset.singleton_bind, hc10]
  have hL3 : levelMultiset omega120Prime 3 =
      {(3, 0), (2, 0), (1, 0), (1, 0), (1, 1), (2, 0), (1, 0)} := by
    rw [levelMultiset_succ, hL2, Multiset.insert_eq_cons, Multiset.cons_bind,
      Multiset.singleton_bind, hc20, hc10]; decide
  have hL4_card : ((levelMultiset omega120Prime 4).filter fun x ↦ x.2 = 0).card = 23 := by
    rw [levelMultiset_succ, hL3]
    simp only [Multiset.insert_eq_cons, Multiset.cons_bind, Multiset.singleton_bind,
      Multiset.filter_add, Multiset.card_add, hc30, hc20, hc10, hc11]
    decide
  simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [hL0]; simp only [avoidsFinset_eq_filter]; decide
  · rw [hL1]; simp only [avoidsFinset_eq_filter]; decide
  · rw [hL2]; simp only [avoidsFinset_eq_filter]; decide
  · rw [hL3]; simp only [avoidsFinset_eq_filter]; decide
  · rw [hL4_card, avoidsFinset_eq_filter]; decide

end Omega120Prime

/-! ### 2. Rule `Ω''_120` and radical generating function `gfB120` -/

section Omega120DoublePrime

private def bRowRHS (b : ℕ → ℕ → ℤ) (m j : ℕ) : ℤ :=
  (if m = 0 then (if j = 1 then 1 else if j = 2 then -1 else 0) else 0) +
    (2 * b m j - (if 0 < j then 2 * b m (j - 1) else 0)) +
    ∑ a ∈ Finset.Ico 1 (m + 1), ∑ c ∈ Finset.range (j + 1),
      b a c * b (m + 1 - a) (j - c) -
    ∑ a ∈ Finset.Ico 1 m, ∑ c ∈ Finset.range (j + 1),
      b a c * b (m - a) (j - c)

/-- Computable integer coefficients `b_{l, k}` satisfying
`(1 - u) B = t u (1 - u) + 2t (1 - u) B + (1 - t) B^2`. -/
def bCoeff120Int (l k : ℕ) : ℤ :=
  match l with
  | 0 => 0
  | m + 1 =>
    ∑ j ∈ Finset.range (k + 1),
      ((if m = 0 then (if j = 1 then (1 : ℤ) else if j = 2 then -1 else 0) else 0) +
        (2 * bCoeff120Int m j - (if 0 < j then 2 * bCoeff120Int m (j - 1) else 0)) +
        ∑ a ∈ (Finset.Ico 1 (m + 1)).attach, ∑ c ∈ Finset.range (j + 1),
          bCoeff120Int a.1 c * bCoeff120Int (m + 1 - a.1) (j - c) -
        ∑ a ∈ (Finset.Ico 1 m).attach, ∑ c ∈ Finset.range (j + 1),
          bCoeff120Int a.1 c * bCoeff120Int (m - a.1) (j - c))
termination_by l
decreasing_by
  · omega
  · omega
  · exact (Finset.mem_Ico.mp a.2).2
  · have ha := Finset.mem_Ico.mp a.2; omega
  · have ha := Finset.mem_Ico.mp a.2; omega
  · have ha := Finset.mem_Ico.mp a.2; omega

private theorem bCoeff120Int_succ (m k : ℕ) :
    bCoeff120Int (m + 1) k = ∑ j ∈ Finset.range (k + 1), bRowRHS bCoeff120Int m j := by
  rw [bCoeff120Int]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  dsimp only [bRowRHS]
  rw [Finset.sum_attach (Finset.Ico 1 (m + 1)) fun a ↦
      ∑ c ∈ Finset.range (j + 1), bCoeff120Int a c * bCoeff120Int (m + 1 - a) (j - c),
    Finset.sum_attach (Finset.Ico 1 m) fun a ↦
      ∑ c ∈ Finset.range (j + 1), bCoeff120Int a c * bCoeff120Int (m - a) (j - c)]

/-- Local invertibility of `2` in `ℚ⟦X⟧` for `PowerSeries.posSqrt`. -/
noncomputable local instance instInvertibleTwoPowerSeriesPerspective : Invertible (2 : ℚ⟦X⟧) :=
  ⟨C (1 / 2 : ℚ),
    by rw [← map_ofNat (C : ℚ →+* ℚ⟦X⟧) 2, ← map_mul]; norm_num,
    by rw [← map_ofNat (C : ℚ →+* ℚ⟦X⟧) 2, ← map_mul]; norm_num⟩

/-- Discriminant `-4 t^2 u + 4 t^2 + 4 t u + u^2 - 4 t - 2 u + 1` in `(ℚ⟦X⟧)⟦X⟧`. -/
noncomputable def discB120 : (ℚ⟦X⟧)⟦X⟧ :=
  -4 * X ^ 2 * C PowerSeries.X + 4 * X ^ 2 + 4 * X * C PowerSeries.X + (C PowerSeries.X) ^ 2 -
    4 * X - 2 * C PowerSeries.X + 1

/-- Definitional unfolding of `discB120`. -/
theorem discB120_def :
    discB120 =
      -4 * X ^ 2 * C PowerSeries.X + 4 * X ^ 2 + 4 * X * C PowerSeries.X +
        (C PowerSeries.X) ^ 2 - 4 * X - 2 * C PowerSeries.X + 1 := by rfl

/-- Reduced discriminant `discB120 / (1 - u)^2 = 1 - 4 (1 - u)⁻¹ (t - t^2)` in `(ℚ⟦X⟧)⟦X⟧`. -/
noncomputable def radB120 : (ℚ⟦X⟧)⟦X⟧ :=
  1 - 4 * C ((1 - PowerSeries.X : ℚ⟦X⟧)⁻¹) * (X - X ^ 2)

/-- Definitional unfolding of `radB120`. -/
theorem radB120_def :
    radB120 = 1 - 4 * C ((1 - PowerSeries.X : ℚ⟦X⟧)⁻¹) * (X - X ^ 2) := by rfl

/-- Radical generating function `(-2 t u + 2 t + u - 1 + (1 - u) √(radB120)) / (2 (t - 1))`
from `main.tex:614`. -/
noncomputable def gfB120 : (ℚ⟦X⟧)⟦X⟧ :=
  (-2 * X * C PowerSeries.X + 2 * X + C PowerSeries.X - 1 +
    C (1 - PowerSeries.X) * posSqrt radB120) * C (C (-1 / 2 : ℚ)) * invOfUnit (1 - X) 1

/-- Definitional unfolding of `gfB120`. -/
theorem gfB120_def :
    gfB120 =
      (-2 * X * C PowerSeries.X + 2 * X + C PowerSeries.X - 1 +
        C (1 - PowerSeries.X) * posSqrt radB120) *
        C (C (-1 / 2 : ℚ)) * invOfUnit (1 - X) 1 := by rfl

private noncomputable def gfB120FromCoeff : (ℚ⟦X⟧)⟦X⟧ :=
  mk fun l ↦ mk fun k ↦ (bCoeff120Int l k : ℚ)

private theorem coeff_coeff_gfB120FromCoeff (l k : ℕ) :
    coeff k (coeff l gfB120FromCoeff) = (bCoeff120Int l k : ℚ) := by
  rw [gfB120FromCoeff, coeff_mk, coeff_mk]

private theorem gfB120FromCoeff_rec_eq :
    C (1 - PowerSeries.X) * gfB120FromCoeff =
      X * C PowerSeries.X * C (1 - PowerSeries.X) +
        2 * X * C (1 - PowerSeries.X) * gfB120FromCoeff +
        (1 - X) * gfB120FromCoeff ^ 2 := by
  have h0 : coeff 0 gfB120FromCoeff = 0 := by
    ext j; rw [coeff_coeff_gfB120FromCoeff, bCoeff120Int]; simp
  have honeSub : ∀ k : ℕ, ∀ f : ℚ⟦X⟧, coeff k ((1 - PowerSeries.X) * f) =
      coeff k f - if 0 < k then coeff (k - 1) f else 0 := fun k f ↦ by
    rw [sub_mul, one_mul, LinearMap.map_sub]
    by_cases hk : 0 < k
    · obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk)
      simp [coeff_succ_X_mul]
    · have hk0 : k = 0 := by omega
      subst hk0; simp [coeff_zero_eq_constantCoeff]
  ext l k
  cases l with
  | zero =>
    rw [coeff_C_mul, h0, mul_zero, map_zero, LinearMap.map_add, LinearMap.map_add]
    have ht1 : coeff 0 ((X * C PowerSeries.X * C (1 - PowerSeries.X : ℚ⟦X⟧)) :
        (ℚ⟦X⟧)⟦X⟧) = 0 := by
      rw [mul_assoc, coeff_zero_eq_constantCoeff, map_mul, constantCoeff_X, zero_mul]
    have ht2 : coeff 0 ((2 * X * C (1 - PowerSeries.X : ℚ⟦X⟧) * gfB120FromCoeff) :
        (ℚ⟦X⟧)⟦X⟧) = 0 := by
      rw [coeff_zero_eq_constantCoeff, map_mul, map_mul, map_mul, constantCoeff_X, mul_zero,
        zero_mul, zero_mul]
    have ht3 : coeff 0 (((1 - X) * gfB120FromCoeff ^ 2) : (ℚ⟦X⟧)⟦X⟧) = 0 := by
      rw [coeff_zero_eq_constantCoeff, map_mul, map_pow, ← coeff_zero_eq_constantCoeff, h0,
        zero_pow (by decide), mul_zero]
    simp only [LinearMap.map_add, ht1, ht2, ht3]; simp
  | succ m =>
    rw [coeff_C_mul, honeSub]
    have hL : coeff k (coeff (m + 1) gfB120FromCoeff) -
        (if 0 < k then coeff (k - 1) (coeff (m + 1) gfB120FromCoeff) else 0) =
        (bRowRHS bCoeff120Int m k : ℚ) := by
      simp only [coeff_coeff_gfB120FromCoeff, bCoeff120Int_succ]
      by_cases hk : 0 < k
      · obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk)
        simp only [Nat.succ_pos, ↓reduceIte, Finset.sum_range_succ]
        push_cast; ring
      · have hk0 : k = 0 := by omega
        subst hk0; simp
    rw [hL]
    have ht1 : coeff k (coeff (m + 1) (X * C PowerSeries.X * C (1 - PowerSeries.X))) =
        if m = 0 then (if k = 1 then (1 : ℚ) else if k = 2 then -1 else 0) else 0 := by
      rw [mul_assoc, ← map_mul, coeff_succ_X_mul, coeff_C]
      cases m with
      | zero =>
        simp only [↓reduceIte, mul_sub, mul_one, ← sq, LinearMap.map_sub, coeff_X, coeff_X_pow]
        rcases k with _ | _ | _ | k <;> norm_num
      | succ m =>
        simp
    have ht2 : coeff k (coeff (m + 1) (2 * X * C (1 - PowerSeries.X) * gfB120FromCoeff)) =
        2 * (bCoeff120Int m k : ℚ) -
          if 0 < k then 2 * (bCoeff120Int m (k - 1) : ℚ) else 0 := by
      rw [show (2 : (ℚ⟦X⟧)⟦X⟧) * X * C (1 - PowerSeries.X) * gfB120FromCoeff =
          C (2 * (1 - PowerSeries.X)) * (X * gfB120FromCoeff) by
        simp only [map_mul, map_ofNat]; ring,
        coeff_C_mul, coeff_succ_X_mul, mul_assoc, show (2 : ℚ⟦X⟧) = C 2 from rfl,
        coeff_C_mul, honeSub, coeff_coeff_gfB120FromCoeff]
      by_cases hk : 0 < k
      · simp [hk, coeff_coeff_gfB120FromCoeff]; ring
      · simp [hk]
    have ht3 : coeff k (coeff (m + 1) ((1 - X) * gfB120FromCoeff ^ 2)) =
        (∑ a ∈ Finset.Ico 1 (m + 1), ∑ c ∈ Finset.range (k + 1),
          (bCoeff120Int a c : ℚ) * (bCoeff120Int (m + 1 - a) (k - c) : ℚ)) -
        (∑ a ∈ Finset.Ico 1 m, ∑ c ∈ Finset.range (k + 1),
          (bCoeff120Int a c : ℚ) * (bCoeff120Int (m - a) (k - c) : ℚ)) := by
      rw [sub_mul, one_mul, LinearMap.map_sub, coeff_succ_X_mul, LinearMap.map_sub]
      have hsq : ∀ n : ℕ, coeff k (coeff n (gfB120FromCoeff ^ 2)) =
          ∑ a ∈ Finset.Ico 1 n, ∑ c ∈ Finset.range (k + 1),
            (bCoeff120Int a c : ℚ) * (bCoeff120Int (n - a) (k - c) : ℚ) := fun n ↦ by
        rw [sq, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
        have hIco : ∑ x ∈ Finset.range (n + 1), coeff x gfB120FromCoeff *
            coeff (n - x) gfB120FromCoeff =
            ∑ a ∈ Finset.Ico 1 n, coeff a gfB120FromCoeff * coeff (n - a) gfB120FromCoeff := by
          cases n with
          | zero => simp [h0]
          | succ n =>
            rw [Finset.sum_range_succ, Nat.sub_self, h0, mul_zero, add_zero,
              ← Nat.Ico_zero_eq_range, Finset.sum_eq_sum_Ico_succ_bot (Nat.succ_pos n),
              h0, zero_mul, zero_add]
        rw [hIco, map_sum]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
        refine Finset.sum_congr rfl fun c _ ↦ ?_
        rw [coeff_coeff_gfB120FromCoeff, coeff_coeff_gfB120FromCoeff]
      rw [hsq (m + 1), hsq m]
    simp only [LinearMap.map_add]
    rw [ht1, ht2, ht3, bRowRHS]
    push_cast
    split_ifs <;> simp_all <;> ring

private theorem discB120_eq_mul_radB120 :
    discB120 = C (1 - PowerSeries.X) ^ 2 * radB120 := by
  have hinv : (1 - PowerSeries.X : ℚ⟦X⟧) * (1 - PowerSeries.X : ℚ⟦X⟧)⁻¹ = 1 :=
    PowerSeries.mul_inv_cancel _ (by simp)
  have h1 : C (1 - PowerSeries.X : ℚ⟦X⟧) * C ((1 - PowerSeries.X : ℚ⟦X⟧)⁻¹) = 1 := by
    rw [← map_mul, hinv, map_one]
  set u : (ℚ⟦X⟧)⟦X⟧ := C PowerSeries.X
  set v : (ℚ⟦X⟧)⟦X⟧ := C (1 - PowerSeries.X : ℚ⟦X⟧)
  set w : (ℚ⟦X⟧)⟦X⟧ := C ((1 - PowerSeries.X : ℚ⟦X⟧)⁻¹)
  have hv : v = 1 - u := by simp [v, u, map_sub, map_one]
  have hvw : v * w = 1 := h1
  rw [discB120_def, radB120_def]
  change -4 * X ^ 2 * u + 4 * X ^ 2 + 4 * X * u + u ^ 2 - 4 * X - 2 * u + 1 =
    v ^ 2 * (1 - 4 * w * (X - X ^ 2))
  calc
    -4 * X ^ 2 * u + 4 * X ^ 2 + 4 * X * u + u ^ 2 - 4 * X - 2 * u + 1
        = (1 - u) ^ 2 - 4 * (1 - u) * (X - X ^ 2) := by ring
    _ = v ^ 2 - 4 * v * (X - X ^ 2) := by rw [hv]
    _ = v ^ 2 * (1 - 4 * w * (X - X ^ 2)) := by
          linear_combination 4 * v * (X - X ^ 2) * hvw

/-- Exact equality between the generating series of `bCoeff120Int` and `gfB120`. -/
theorem gfB120_from_coeff_eq :
    mk (fun l ↦ mk fun k ↦ (bCoeff120Int l k : ℚ)) = gfB120 := by
  change gfB120FromCoeff = gfB120
  have hrec := gfB120FromCoeff_rec_eq
  have hquad : (1 - X) * gfB120FromCoeff ^ 2 +
      (2 * X - 1) * C (1 - PowerSeries.X) * gfB120FromCoeff +
      X * C PowerSeries.X * C (1 - PowerSeries.X) = 0 := by
    linear_combination -hrec
  set D : (ℚ⟦X⟧)⟦X⟧ :=
    2 * (1 - X) * gfB120FromCoeff + (2 * X - 1) * C (1 - PowerSeries.X)
  set E : (ℚ⟦X⟧)⟦X⟧ := -(C (1 - PowerSeries.X) * posSqrt radB120)
  have hrad0 : constantCoeff radB120 = 1 := by simp [radB120_def]
  have hD2 : D ^ 2 = discB120 := by
    have hdisceq : ((2 * X - 1) * C (1 - PowerSeries.X)) ^ 2 -
        4 * (1 - X) * (X * C PowerSeries.X * C (1 - PowerSeries.X)) = discB120 := by
      rw [discB120_def, map_sub, map_one]
      ring
    calc
      D ^ 2 = ((2 * X - 1) * C (1 - PowerSeries.X)) ^ 2 -
          4 * (1 - X) * (X * C PowerSeries.X * C (1 - PowerSeries.X)) +
          4 * (1 - X) * ((1 - X) * gfB120FromCoeff ^ 2 +
            (2 * X - 1) * C (1 - PowerSeries.X) * gfB120FromCoeff +
            X * C PowerSeries.X * C (1 - PowerSeries.X)) := by
          dsimp only [D]; ring
      _ = discB120 := by rw [hquad, mul_zero, add_zero, hdisceq]
  have hE2 : E ^ 2 = discB120 := by
    dsimp only [E]
    rw [neg_sq, mul_pow, posSqrt_sq hrad0, ← discB120_eq_mul_radB120]
  have hB0 : constantCoeff gfB120FromCoeff = 0 := by
    ext j; rw [← coeff_zero_eq_constantCoeff, coeff_coeff_gfB120FromCoeff, bCoeff120Int]; simp
  have hDE0 : constantCoeff D = constantCoeff E := by
    dsimp only [D, E]; simp [hB0]
  have hu : IsUnit (2 * constantCoeff D) := by
    have hD_cc : constantCoeff D = -(1 - PowerSeries.X : ℚ⟦X⟧) := by dsimp only [D]; simp [hB0]
    have hcd : 2 * constantCoeff D = -(C (2 : ℚ) * (1 - PowerSeries.X : ℚ⟦X⟧)) := by
      rw [hD_cc, show (2 : ℚ⟦X⟧) = C 2 from rfl]; ring
    rw [hcd]
    exact (isUnit_iff_constantCoeff.mpr (by simp)).neg
  have hDE : D = E := eq_of_sq_eq_of_constantCoeff hDE0 hu hD2 hE2
  have hmul : 2 * (X - 1) * gfB120FromCoeff =
      -2 * X * C PowerSeries.X + 2 * X + C PowerSeries.X - 1 +
        C (1 - PowerSeries.X) * posSqrt radB120 := by
    have hD_neg : -D = -E := congrArg Neg.neg hDE
    dsimp only [D, E] at hD_neg
    calc
      2 * (X - 1) * gfB120FromCoeff
          = (2 * X - 1) * C (1 - PowerSeries.X) + C (1 - PowerSeries.X) * posSqrt radB120 := by
              linear_combination hD_neg
      _ = -2 * X * C PowerSeries.X + 2 * X + C PowerSeries.X - 1 +
            C (1 - PowerSeries.X) * posSqrt radB120 := by
              rw [map_sub, map_one]; ring
  have hinv1 : C (C (-1 / 2 : ℚ)) * (2 : (ℚ⟦X⟧)⟦X⟧) = -1 := by
    rw [show (2 : (ℚ⟦X⟧)⟦X⟧) = C (C (2 : ℚ)) from rfl, ← map_mul, ← map_mul]
    norm_num
  have hinv2 : invOfUnit (1 - X : (ℚ⟦X⟧)⟦X⟧) 1 * (1 - X) = 1 :=
    invOfUnit_mul _ 1 (by simp)
  rw [gfB120_def, ← hmul]
  calc
    gfB120FromCoeff = 1 * 1 * gfB120FromCoeff := by ring
    _ = (-(C (C (-1 / 2 : ℚ)) * 2)) * (invOfUnit (1 - X) 1 * (1 - X)) * gfB120FromCoeff := by
          rw [hinv1, hinv2, neg_neg]
    _ = 2 * (X - 1) * gfB120FromCoeff * C (C (-1 / 2 : ℚ)) * invOfUnit (1 - X) 1 := by ring

/-- Closed-form identity `2 * (t - 1) * gfB120 = -2 t u + 2 t + u - 1 + (1 - u) √(radB120)`
matching `main.tex:614`. -/
theorem two_mul_X_sub_one_mul_gfB120 :
    2 * (X - 1) * gfB120 =
      -2 * X * C PowerSeries.X + 2 * X + C PowerSeries.X - 1 +
        C (1 - PowerSeries.X) * posSqrt radB120 := by
  rw [gfB120_def]
  have hinv1 : (2 : (ℚ⟦X⟧)⟦X⟧) * C (C (-1 / 2 : ℚ)) = -1 := by
    rw [show (2 : (ℚ⟦X⟧)⟦X⟧) = C (C (2 : ℚ)) from rfl, ← map_mul, ← map_mul]
    norm_num
  have hinv2 : (1 - X : (ℚ⟦X⟧)⟦X⟧) * invOfUnit (1 - X : (ℚ⟦X⟧)⟦X⟧) 1 = 1 :=
    mul_invOfUnit _ 1 (by simp)
  calc
    2 * (X - 1) *
        ((-2 * X * C PowerSeries.X + 2 * X + C PowerSeries.X - 1 +
          C (1 - PowerSeries.X) * posSqrt radB120) *
            C (C (-1 / 2 : ℚ)) * invOfUnit (1 - X) 1)
        = (-2 * X * C PowerSeries.X + 2 * X + C PowerSeries.X - 1 +
            C (1 - PowerSeries.X) * posSqrt radB120) *
            (-(2 * C (C (-1 / 2 : ℚ)))) * ((1 - X) * invOfUnit (1 - X) 1) := by ring
    _ = -2 * X * C PowerSeries.X + 2 * X + C PowerSeries.X - 1 +
          C (1 - PowerSeries.X) * posSqrt radB120 := by rw [hinv1, hinv2]; ring

/-- Rational coefficient `b_{l, k}` extracted from `gfB120`. -/
noncomputable def bCoeff120 (l k : ℕ) : ℚ :=
  coeff k (coeff l gfB120)

/-- Definitional unfolding of `bCoeff120`. -/
theorem bCoeff120_def (l k : ℕ) : bCoeff120 l k = coeff k (coeff l gfB120) := by rfl

/-- `bCoeff120 l k` equals `(bCoeff120Int l k : ℚ)`. -/
theorem bCoeff120_eq (l k : ℕ) : bCoeff120 l k = (bCoeff120Int l k : ℚ) := by
  rw [bCoeff120, ← gfB120_from_coeff_eq, coeff_mk, coeff_mk]

private def HasNonnegCoeff (f : ℚ⟦X⟧) : Prop :=
  ∀ j : ℕ, 0 ≤ coeff j f

private theorem hasNonnegCoeff_C_nat (c : ℕ) : HasNonnegCoeff (C (c : ℚ)) := fun j ↦ by
  rw [coeff_C]
  split_ifs
  · exact Nat.cast_nonneg c
  · exact le_rfl

private theorem hasNonnegCoeff_add {f g : ℚ⟦X⟧} (hf : HasNonnegCoeff f)
    (hg : HasNonnegCoeff g) : HasNonnegCoeff (f + g) := fun j ↦ by
  rw [LinearMap.map_add]
  exact add_nonneg (hf j) (hg j)

private theorem hasNonnegCoeff_mul {f g : ℚ⟦X⟧} (hf : HasNonnegCoeff f)
    (hg : HasNonnegCoeff g) : HasNonnegCoeff (f * g) := fun j ↦ by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (hf i) (hg (j - i))

private theorem hasNonnegCoeff_pow {f : ℚ⟦X⟧} (hf : HasNonnegCoeff f) (k : ℕ) :
    HasNonnegCoeff (f ^ k) := by
  induction k with
  | zero => simpa using hasNonnegCoeff_C_nat 1
  | succ k ih => rw [pow_succ]; exact hasNonnegCoeff_mul ih hf

private theorem hasNonnegCoeff_sum {ι : Type*} (s : Finset ι) (f : ι → ℚ⟦X⟧)
    (hf : ∀ i ∈ s, HasNonnegCoeff (f i)) : HasNonnegCoeff (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => intro j; simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact hasNonnegCoeff_add (hf a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Every coefficient `b_{l, k}` of the generating function `gfB120` is nonnegative
(`0 ≤ b_{l, k}`), proved by realizing `B(t, u) = u * A(t, u / (1 - u))` from the
nonnegative-coefficient series `gfA120`. -/
theorem bCoeff120Int_nonneg (l k : ℕ) : 0 ≤ bCoeff120Int l k := by
  let inv1u : ℚ⟦X⟧ := mk fun _ ↦ (1 : ℚ)
  let v : ℚ⟦X⟧ := PowerSeries.X * inv1u
  have hinv : (1 - PowerSeries.X : ℚ⟦X⟧) * inv1u = 1 := by
    ext j
    cases j with
    | zero => simp [inv1u]
    | succ j =>
      rw [sub_mul, one_mul, LinearMap.map_sub, coeff_succ_X_mul, coeff_one]
      simp [inv1u]
  have hv_rel : (1 - PowerSeries.X : ℚ⟦X⟧) * v = PowerSeries.X := by
    dsimp only [v]
    rw [mul_left_comm, hinv, mul_one]
  let φ : Polynomial ℚ →+* ℚ⟦X⟧ := Polynomial.eval₂RingHom C v
  let B' : (ℚ⟦X⟧)⟦X⟧ := C PowerSeries.X * PowerSeries.map φ gfA120
  have hmap := congrArg (PowerSeries.map φ) gfA120_quadratic
  simp only [map_sub, map_add, map_mul, map_pow, map_one, map_ofNat, PowerSeries.map_X,
    PowerSeries.map_C] at hmap
  have hφX : φ Polynomial.X = v := Polynomial.eval₂_X C v
  rw [hφX] at hmap
  have hquadB' : (1 - X) * B' ^ 2 + (2 * X - 1) * C (1 - PowerSeries.X) * B' +
      X * C PowerSeries.X * C (1 - PowerSeries.X) = 0 := by
    have hmul := congrArg (fun z : (ℚ⟦X⟧)⟦X⟧ ↦ C PowerSeries.X * C (1 - PowerSeries.X) * z) hmap
    have hCv : C (1 - PowerSeries.X) * C v = C PowerSeries.X := by
      rw [← map_mul, hv_rel]
    have hB'2 : C PowerSeries.X * C (1 - PowerSeries.X) *
        (C v * (1 - X) * (PowerSeries.map φ gfA120) ^ 2) = (1 - X) * B' ^ 2 := by
      calc
        C PowerSeries.X * C (1 - PowerSeries.X) *
            (C v * (1 - X) * (PowerSeries.map φ gfA120) ^ 2)
            = (1 - X) * (C PowerSeries.X * (C (1 - PowerSeries.X) * C v) *
                (PowerSeries.map φ gfA120) ^ 2) := by ring
        _ = (1 - X) * (C PowerSeries.X * PowerSeries.map φ gfA120) ^ 2 := by
              rw [hCv]; ring
        _ = (1 - X) * B' ^ 2 := rfl
    calc
      (1 - X) * B' ^ 2 + (2 * X - 1) * C (1 - PowerSeries.X) * B' +
          X * C PowerSeries.X * C (1 - PowerSeries.X)
          = C PowerSeries.X * C (1 - PowerSeries.X) *
              (X + C v * (1 - X) * (PowerSeries.map φ gfA120) ^ 2) -
              C PowerSeries.X * C (1 - PowerSeries.X) *
              ((1 - 2 * X) * PowerSeries.map φ gfA120) := by
            rw [mul_add, hB'2]; dsimp only [B']; ring
      _ = 0 := by rw [← hmul, sub_self]
  set D' : (ℚ⟦X⟧)⟦X⟧ := 2 * (1 - X) * B' + (2 * X - 1) * C (1 - PowerSeries.X)
  set E : (ℚ⟦X⟧)⟦X⟧ := -(C (1 - PowerSeries.X) * posSqrt radB120)
  have hrad0 : constantCoeff radB120 = 1 := by simp [radB120_def]
  have hdisceq : ((2 * X - 1) * C (1 - PowerSeries.X)) ^ 2 -
      4 * (1 - X) * (X * C PowerSeries.X * C (1 - PowerSeries.X)) = discB120 := by
    rw [discB120_def, map_sub, map_one]; ring
  have hD'2 : D' ^ 2 = discB120 := by
    calc
      D' ^ 2 = ((2 * X - 1) * C (1 - PowerSeries.X)) ^ 2 -
          4 * (1 - X) * (X * C PowerSeries.X * C (1 - PowerSeries.X)) +
          4 * (1 - X) * ((1 - X) * B' ^ 2 + (2 * X - 1) * C (1 - PowerSeries.X) * B' +
            X * C PowerSeries.X * C (1 - PowerSeries.X)) := by
        dsimp only [D']; ring
      _ = discB120 := by rw [hquadB', mul_zero, add_zero, hdisceq]
  have hE2 : E ^ 2 = discB120 := by
    dsimp only [E]
    rw [neg_sq, mul_pow, posSqrt_sq hrad0, ← discB120_eq_mul_radB120]
  have hA0 : coeff 0 gfA120 = 0 := by
    ext j
    rw [coeff_coeff_gfA120, aCoeff120Nat]
    simp [cCoeff120Nat]
  have hB'0 : constantCoeff B' = 0 := by
    dsimp only [B']
    rw [map_mul, constantCoeff_C, ← coeff_zero_eq_constantCoeff, coeff_map, hA0, map_zero,
      mul_zero]
  have hD'E0 : constantCoeff D' = constantCoeff E := by
    dsimp only [D', E]; simp [hB'0]
  have hu : IsUnit (2 * constantCoeff D') := by
    have hD'_cc : constantCoeff D' = -(1 - PowerSeries.X : ℚ⟦X⟧) := by
      dsimp only [D']; simp [hB'0]
    have hcd : 2 * constantCoeff D' = -(C (2 : ℚ) * (1 - PowerSeries.X : ℚ⟦X⟧)) := by
      rw [hD'_cc, show (2 : ℚ⟦X⟧) = C 2 from rfl]; ring
    rw [hcd]
    exact (isUnit_iff_constantCoeff.mpr (by simp)).neg
  have hD'E : D' = E := eq_of_sq_eq_of_constantCoeff hD'E0 hu hD'2 hE2
  have hmul : 2 * (X - 1) * B' = 2 * (X - 1) * gfB120 := by
    have hD'_neg : -D' = -E := congrArg Neg.neg hD'E
    dsimp only [D', E] at hD'_neg
    calc
      2 * (X - 1) * B'
          = (2 * X - 1) * C (1 - PowerSeries.X) + C (1 - PowerSeries.X) * posSqrt radB120 := by
              linear_combination hD'_neg
      _ = -2 * X * C PowerSeries.X + 2 * X + C PowerSeries.X - 1 +
            C (1 - PowerSeries.X) * posSqrt radB120 := by
              rw [map_sub, map_one]; ring
      _ = 2 * (X - 1) * gfB120 := two_mul_X_sub_one_mul_gfB120.symm
  have hu2X : IsUnit (2 * (X - 1) : (ℚ⟦X⟧)⟦X⟧) := by
    rw [isUnit_iff_constantCoeff]
    have hcc : constantCoeff (2 * (X - 1) : (ℚ⟦X⟧)⟦X⟧) = -(C (2 : ℚ) : ℚ⟦X⟧) := by
      simp only [map_mul, map_ofNat, map_sub, constantCoeff_X, map_one, zero_sub, mul_neg,
        mul_one]
    rw [hcc]
    exact (isUnit_iff_constantCoeff.mpr (by simp)).neg
  have hB'eq : B' = gfB120 :=
    sub_eq_zero.mp (hu2X.mul_right_eq_zero.mp (by rw [mul_sub, hmul, sub_self]))
  have hcoeff : coeff k (coeff l B') = (bCoeff120Int l k : ℚ) := by
    rw [hB'eq, ← bCoeff120_def, bCoeff120_eq]
  have hX : HasNonnegCoeff (PowerSeries.X : ℚ⟦X⟧) := fun j ↦ by
    rw [coeff_X]; split_ifs <;> norm_num
  have hinv1u : HasNonnegCoeff inv1u := fun j ↦ by
    dsimp only [inv1u]; rw [coeff_mk]; norm_num
  have hv_nn : HasNonnegCoeff v := hasNonnegCoeff_mul hX hinv1u
  have hB'l : coeff l B' = PowerSeries.X *
      ∑ j ∈ Finset.range (l + 1), C (aCoeff120Nat l j : ℚ) * v ^ j := by
    dsimp only [B']
    rw [coeff_C_mul, coeff_map, gfA120_def, coeff_mk, map_sum]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_mul, map_pow]
    dsimp only [φ]
    rw [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C, Polynomial.eval₂_X]
  have hnn : HasNonnegCoeff (coeff l B') := by
    rw [hB'l]
    refine hasNonnegCoeff_mul hX (hasNonnegCoeff_sum _ _ fun j _ ↦ ?_)
    exact hasNonnegCoeff_mul (hasNonnegCoeff_C_nat _) (hasNonnegCoeff_pow hv_nn j)
  have hq : (0 : ℚ) ≤ (bCoeff120Int l k : ℚ) := by
    rw [← hcoeff]
    exact hnn k
  exact_mod_cast hq

/-- Natural-number multiplicity `b_{l, k}` for `Ω''_120`. -/
def bCoeff120Nat (l k : ℕ) : ℕ :=
  (bCoeff120Int l k).toNat

/-- Definitional unfolding of `bCoeff120Nat`. -/
theorem bCoeff120Nat_def (l k : ℕ) : bCoeff120Nat l k = (bCoeff120Int l k).toNat := by rfl

/-- Integer cast of `bCoeff120Nat l k` recovers `bCoeff120Int l k`. -/
@[simp]
theorem bCoeff120Nat_cast_int (l k : ℕ) : (bCoeff120Nat l k : ℤ) = bCoeff120Int l k := by
  rw [bCoeff120Nat_def, Int.toNat_of_nonneg (bCoeff120Int_nonneg l k)]

/-- Rational cast of `bCoeff120Nat l k` equals `bCoeff120 l k`. -/
theorem bCoeff120Nat_eq (l k : ℕ) : (bCoeff120Nat l k : ℚ) = bCoeff120 l k := by
  rw [bCoeff120_eq, ← Int.cast_natCast, bCoeff120Nat_cast_int]

/-- Truncated jumping children `(jumpLength, targetLabel)` for `Ω''_120` up to step length `K`. -/
def omega120DoublePrimeNext (K p : ℕ) : Multiset (ℕ × ℕ) :=
  (1, p + 1) ::ₘ
    (Finset.Icc 1 p).val.bind fun l ↦
      (Finset.Icc 1 K).val.bind fun k ↦
        Multiset.replicate (bCoeff120Nat l k) (k, p + k - l)

/-- Definitional unfolding of `omega120DoublePrimeNext`. -/
theorem omega120DoublePrimeNext_def (K p : ℕ) :
    omega120DoublePrimeNext K p =
      (1, p + 1) ::ₘ
        (Finset.Icc 1 p).val.bind fun l ↦
          (Finset.Icc 1 K).val.bind fun k ↦
            Multiset.replicate (bCoeff120Nat l k) (k, p + k - l) := by rfl

/-- Level-`n` label multiset of the jumping generating tree `Ω''_120`. -/
def omega120DoublePrimeLevel : ℕ → Multiset ℕ
  | 0 => {0}
  | n + 1 =>
    (omega120DoublePrimeLevel n).map (· + 1) +
      (Finset.Icc 1 (n + 1)).attach.val.bind fun k ↦
        (omega120DoublePrimeLevel (n + 1 - k.1)).bind fun p ↦
          (Finset.Icc 1 p).val.bind fun l ↦
            Multiset.replicate (bCoeff120Nat l k.1) (p + k.1 - l)
termination_by n => n
decreasing_by
  all_goals first
    | omega
    | (have hk := Finset.mem_Icc.mp k.2; omega)

/-- Level `n + 1` of `Ω''_120` collects all `(k, q)` jumps from earlier levels `n + 1 - k`. -/
theorem omega120DoublePrimeLevel_succ (n : ℕ) :
    omega120DoublePrimeLevel (n + 1) =
      (Finset.Icc 1 (n + 1)).val.bind fun k ↦
        (omega120DoublePrimeLevel (n + 1 - k)).bind fun p ↦
          ((omega120DoublePrimeNext (n + 1) p).filter fun e ↦ e.1 = k).map Prod.snd := by
  have hattach : ((Finset.Icc 1 (n + 1)).attach.val.bind fun k ↦
      (omega120DoublePrimeLevel (n + 1 - k.1)).bind fun p ↦
        (Finset.Icc 1 p).val.bind fun l ↦ Multiset.replicate (bCoeff120Nat l k.1) (p + k.1 - l)) =
      (Finset.Icc 1 (n + 1)).val.bind fun k ↦
        (omega120DoublePrimeLevel (n + 1 - k)).bind fun p ↦
          (Finset.Icc 1 p).val.bind fun l ↦ Multiset.replicate (bCoeff120Nat l k) (p + k - l) := by
    let f : ℕ → Multiset ℕ := fun k ↦
      (omega120DoublePrimeLevel (n + 1 - k)).bind fun p ↦
        (Finset.Icc 1 p).val.bind fun l ↦ Multiset.replicate (bCoeff120Nat l k) (p + k - l)
    change (Finset.Icc 1 (n + 1)).attach.val.bind (fun k ↦ f k.1) =
      (Finset.Icc 1 (n + 1)).val.bind f
    rw [← congrArg Finset.val (Finset.attach_map_val (s := Finset.Icc 1 (n + 1))),
      Finset.map_val, Multiset.bind_map]
    rfl
  rw [omega120DoublePrimeLevel, hattach]
  have hIcc : Finset.Icc 1 (n + 1) = insert 1 (Finset.Icc 2 (n + 1)) := by
    ext x; simp [Finset.mem_Icc]; omega
  have hfilt : ∀ p : ℕ, ∀ k ∈ Finset.Icc 1 (n + 1),
      ((omega120DoublePrimeNext (n + 1) p).filter fun e ↦ e.1 = k).map Prod.snd =
        (if k = 1 then {p + 1} else 0) +
          (Finset.Icc 1 p).val.bind fun l ↦
            Multiset.replicate (bCoeff120Nat l k) (p + k - l) := fun p k hk ↦ by
    rw [omega120DoublePrimeNext_def, Multiset.filter_cons]
    have hbind : (((Finset.Icc 1 p).val.bind fun l ↦
        (Finset.Icc 1 (n + 1)).val.bind fun j ↦
          Multiset.replicate (bCoeff120Nat l j) (j, p + j - l)).filter
            fun e : ℕ × ℕ ↦ e.1 = k).map Prod.snd =
        (Finset.Icc 1 p).val.bind fun l ↦
          Multiset.replicate (bCoeff120Nat l k) (p + k - l) := by
      rw [Multiset.filter_bind, Multiset.map_bind]
      refine Multiset.bind_congr fun l _ ↦ ?_
      rw [Multiset.filter_bind, Multiset.map_bind]
      have hsub : ∀ j ∈ (Finset.Icc 1 (n + 1)).val,
          ((Multiset.replicate (bCoeff120Nat l j) (j, p + j - l)).filter
              fun e : ℕ × ℕ ↦ e.1 = k).map Prod.snd =
            if j = k then Multiset.replicate (bCoeff120Nat l k) (p + k - l) else 0 := by
        intro j _
        by_cases hjk : j = k
        · subst hjk
          rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), Multiset.filter_eq_self.mpr (fun x hx ↦ by
            rw [(Multiset.mem_replicate.mp hx).2]), Multiset.map_replicate]
        · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hjk), Multiset.filter_eq_nil.mpr (fun x hx ↦ by
            rw [(Multiset.mem_replicate.mp hx).2]; exact hjk), Multiset.map_zero]
      rw [Multiset.bind_congr hsub]
      clear hsub
      ext x
      rw [Multiset.count_bind]
      have hcount : ((Finset.Icc 1 (n + 1)).val.map fun j ↦
          (if j = k then Multiset.replicate (bCoeff120Nat l k) (p + k - l) else 0).count x).sum =
          (Multiset.replicate (bCoeff120Nat l k) (p + k - l)).count x := by
        rw [← Finset.sum_eq_multiset_sum]
        have heq := Finset.sum_eq_single k (s := Finset.Icc 1 (n + 1))
          (f := fun j ↦
            (if j = k then Multiset.replicate (bCoeff120Nat l k) (p + k - l) else 0).count x)
          (fun j _ hjk ↦ by simp [hjk]) (fun hk_not ↦ absurd hk hk_not)
        simpa using heq
      exact hcount
    by_cases hk1 : k = 1
    · subst hk1; simp [Multiset.map_cons, hbind]
    · have hk1' : ¬ (1, p + 1).1 = k := Ne.symm hk1
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hk1'),
        ite_eq_right_iff.mpr (fun h ↦ absurd h hk1), zero_add, zero_add]
      exact hbind
  have hRHS : ((Finset.Icc 1 (n + 1)).val.bind fun k ↦
      (omega120DoublePrimeLevel (n + 1 - k)).bind fun p ↦
        ((omega120DoublePrimeNext (n + 1) p).filter fun e ↦ e.1 = k).map Prod.snd) =
      (Finset.Icc 1 (n + 1)).val.bind (fun k ↦
        (omega120DoublePrimeLevel (n + 1 - k)).bind fun p ↦
          if k = 1 then {p + 1} else 0) +
      (Finset.Icc 1 (n + 1)).val.bind (fun k ↦
        (omega120DoublePrimeLevel (n + 1 - k)).bind fun p ↦
          (Finset.Icc 1 p).val.bind fun l ↦
            Multiset.replicate (bCoeff120Nat l k) (p + k - l)) := by
    have hsplit : ∀ k ∈ (Finset.Icc 1 (n + 1)).val,
        (omega120DoublePrimeLevel (n + 1 - k)).bind (fun p ↦
          ((omega120DoublePrimeNext (n + 1) p).filter fun e ↦ e.1 = k).map Prod.snd) =
        (omega120DoublePrimeLevel (n + 1 - k)).bind (fun p ↦ if k = 1 then {p + 1} else 0) +
        (omega120DoublePrimeLevel (n + 1 - k)).bind (fun p ↦
          (Finset.Icc 1 p).val.bind fun l ↦
            Multiset.replicate (bCoeff120Nat l k) (p + k - l)) := by
      intro k hk
      rw [Multiset.bind_congr (fun p _ ↦ hfilt p k hk)]
      clear hfilt
      induction omega120DoublePrimeLevel (n + 1 - k) using Multiset.induction_on with
      | empty => simp
      | cons _ _ _ => simp
    rw [Multiset.bind_congr hsplit]
    clear hsplit
    induction (Finset.Icc 1 (n + 1)).val using Multiset.induction_on with
    | empty => simp
    | cons _ _ _ => simp
  rw [hRHS]
  congr 1
  have h1 : ((Finset.Icc 1 (n + 1)).val.bind fun k ↦
      (omega120DoublePrimeLevel (n + 1 - k)).bind fun p ↦
        if k = 1 then ({p + 1} : Multiset ℕ) else 0) =
      (omega120DoublePrimeLevel n).map (· + 1) := by
    have hnot : (1 : ℕ) ∉ Finset.Icc 2 (n + 1) := by simp
    rw [hIcc, Finset.insert_val, Multiset.ndinsert_of_notMem hnot, Multiset.cons_bind]
    simp only [↓reduceIte, Nat.add_sub_cancel]
    have hrest : ((Finset.Icc 2 (n + 1)).val.bind fun k ↦
        (omega120DoublePrimeLevel (n + 1 - k)).bind fun p ↦
          if k = 1 then ({p + 1} : Multiset ℕ) else 0) = 0 := by
      rw [Multiset.eq_zero_iff_forall_notMem]
      intro x hx
      rw [Multiset.mem_bind] at hx
      rcases hx with ⟨k, hk, hx'⟩
      have hk2 := (Finset.mem_Icc.mp (Finset.mem_val.mp hk)).1
      have hne : k ≠ 1 := by omega
      simp [hne] at hx'
    rw [hrest, add_zero]
    clear hrest
    induction omega120DoublePrimeLevel n using Multiset.induction_on with
    | empty => simp
    | cons _ _ _ => simp
  exact h1.symm

private theorem bCoeff120Int_zero (k : ℕ) : bCoeff120Int 0 k = 0 := by rw [bCoeff120Int]

private theorem bCoeff120Int_one (k : ℕ) :
    bCoeff120Int 1 k = if k = 1 then 1 else 0 := by
  rw [bCoeff120Int_succ]
  have h0 : bRowRHS bCoeff120Int 0 0 = 0 := by simp [bRowRHS, bCoeff120Int_zero]
  have h1 : bRowRHS bCoeff120Int 0 1 = 1 := by simp [bRowRHS, bCoeff120Int_zero]
  have h2 : bRowRHS bCoeff120Int 0 2 = -1 := by simp [bRowRHS, bCoeff120Int_zero]
  have hge : ∀ j, bRowRHS bCoeff120Int 0 (j + 3) = 0 := by
    intro j
    simp [bRowRHS, bCoeff120Int_zero, show j + 3 ≠ 1 by omega, show j + 3 ≠ 2 by omega]
  rcases k with _ | _ | k
  · simp [h0]
  · simp [Finset.sum_range_succ, h0, h1]
  · induction k with
    | zero => simp [Finset.sum_range_succ, h0, h1, h2]
    | succ k ih =>
      rw [Finset.sum_range_succ, ih, hge k, add_zero]
      simp

private theorem bCoeff120Int_two (k : ℕ) :
    bCoeff120Int 2 k = if k = 0 then 0 else if k = 1 then 2 else 1 := by
  rw [bCoeff120Int_succ]
  rcases k with _ | _ | _ | k
  · simp [bRowRHS, bCoeff120Int_one]
  · simp [bRowRHS, Finset.sum_range_succ, bCoeff120Int_one]
  · simp [bRowRHS, Finset.sum_range_succ, bCoeff120Int_one]
  · have hb : ∀ j, bRowRHS bCoeff120Int 1 (j + 3) = 0 := by
      intro j
      simp only [bRowRHS, show (1 : ℕ) ≠ 0 by omega, ↓reduceIte, Nat.add_pos_iff_pos_or_pos,
        zero_lt_three, or_true, bCoeff120Int_one, Finset.Ico_self, Finset.sum_empty, sub_zero,
        show j + 3 ≠ 1 by omega, show j + 3 - 1 ≠ 1 by omega, mul_zero, sub_self, zero_add]
      have hIco : Finset.Ico 1 (1 + 1) = ({1} : Finset ℕ) := by decide
      rw [hIco, Finset.sum_singleton]
      refine Finset.sum_eq_zero fun c _ ↦ ?_
      simp only [show 1 + 1 - 1 = 1 by omega, bCoeff120Int_one]
      split_ifs <;> omega
    induction k with
    | zero => simp [bRowRHS, Finset.sum_range_succ, bCoeff120Int_one]
    | succ k ih => rw [Finset.sum_range_succ, ih, hb (k + 1)]; simp

private theorem bCoeff120Int_three_one : bCoeff120Int 3 1 = 4 := by
  rw [bCoeff120Int_succ, Finset.sum_range_succ, Finset.sum_range_one]
  have h0 : bRowRHS bCoeff120Int 2 0 = 0 := by
    simp only [bRowRHS, OfNat.ofNat_ne_zero, ↓reduceIte, lt_irrefl, bCoeff120Int_two, mul_zero,
      sub_self, zero_add]
    rw [show Finset.Ico 1 3 = {1, 2} by decide, show Finset.Ico 1 2 = {1} by decide]
    simp [bCoeff120Int_one, bCoeff120Int_two]
  have h1 : bRowRHS bCoeff120Int 2 1 = 4 := by
    simp only [bRowRHS, OfNat.ofNat_ne_zero, ↓reduceIte, Nat.zero_lt_one, Nat.sub_self,
      bCoeff120Int_two, mul_zero, sub_zero, zero_add]
    rw [show Finset.Ico 1 3 = {1, 2} by decide, show Finset.Ico 1 2 = {1} by decide]
    simp [Finset.sum_range_succ, bCoeff120Int_one, bCoeff120Int_two]
  rw [h0, h1]; rfl

private theorem bCoeff120Nat_one (k : ℕ) :
    bCoeff120Nat 1 k = if k = 1 then 1 else 0 := by
  simp [bCoeff120Nat, bCoeff120Int_one]; split_ifs <;> rfl

private theorem bCoeff120Nat_two (k : ℕ) :
    bCoeff120Nat 2 k = if k = 0 then 0 else if k = 1 then 2 else 1 := by
  simp [bCoeff120Nat, bCoeff120Int_two]; split_ifs <;> rfl

private theorem bCoeff120Nat_three_one : bCoeff120Nat 3 1 = 4 := by
  simp [bCoeff120Nat, bCoeff120Int_three_one]

private theorem omega120DoublePrimeLevel_succ_direct (n : ℕ) :
    omega120DoublePrimeLevel (n + 1) =
      (omega120DoublePrimeLevel n).map (· + 1) +
        (Finset.Icc 1 (n + 1)).val.bind fun k ↦
          (omega120DoublePrimeLevel (n + 1 - k)).bind fun p ↦
            (Finset.Icc 1 p).val.bind fun l ↦
              Multiset.replicate (bCoeff120Nat l k) (p + k - l) := by
  rw [omega120DoublePrimeLevel]
  congr 1
  let f : ℕ → Multiset ℕ := fun k ↦
    (omega120DoublePrimeLevel (n + 1 - k)).bind fun p ↦
      (Finset.Icc 1 p).val.bind fun l ↦ Multiset.replicate (bCoeff120Nat l k) (p + k - l)
  change (Finset.Icc 1 (n + 1)).attach.val.bind (fun k ↦ f k.1) =
    (Finset.Icc 1 (n + 1)).val.bind f
  rw [← congrArg Finset.val (Finset.attach_map_val (s := Finset.Icc 1 (n + 1))),
    Finset.map_val, Multiset.bind_map]
  rfl

/-- Level counts `n = 0..4` of `omega120DoublePrimeLevel` agree with `I_n(120)`. -/
theorem omega120DoublePrime_card_eq_avoidsFinset_le_four :
    ∀ n ∈ ({0, 1, 2, 3, 4} : Finset ℕ),
      (omega120DoublePrimeLevel n).card = (avoidsFinset n {⟨3, pat120⟩}).card := by
  have hIcc0 : (Finset.Icc 1 0).val = (0 : Multiset ℕ) := by decide
  have hIcc1 : (Finset.Icc 1 1).val = ({1} : Multiset ℕ) := by decide
  have hIcc2 : (Finset.Icc 1 2).val = ({1, 2} : Multiset ℕ) := by decide
  have hIcc3 : (Finset.Icc 1 3).val = ({1, 2, 3} : Multiset ℕ) := by decide
  have hIcc4 : (Finset.Icc 1 4).val = ({1, 2, 3, 4} : Multiset ℕ) := by decide
  have hL0 : omega120DoublePrimeLevel 0 = {0} := by rw [omega120DoublePrimeLevel]
  have hL1 : omega120DoublePrimeLevel 1 = {1} := by
    rw [omega120DoublePrimeLevel_succ_direct]
    simp only [Nat.zero_add, hL0, hIcc1, Multiset.map_singleton, Multiset.singleton_bind,
      Nat.sub_self, hIcc0, Multiset.zero_bind, add_zero]
  have hL2 : omega120DoublePrimeLevel 2 = {2, 1} := by
    rw [omega120DoublePrimeLevel_succ_direct]
    simp only [Nat.reduceAdd, hL1, hIcc2, Multiset.insert_eq_cons, Multiset.cons_bind,
      Multiset.singleton_bind, Multiset.map_singleton, Nat.add_one_sub_one, Nat.sub_self, hL0,
      hIcc1, hIcc0, Multiset.zero_bind, add_zero, bCoeff120Nat_one]
    decide
  have hL3 : omega120DoublePrimeLevel 3 = {3, 2, 2, 1, 1, 1} := by
    rw [omega120DoublePrimeLevel_succ_direct]
    simp only [Nat.reduceAdd, hL2, hIcc3, Multiset.insert_eq_cons, Multiset.cons_bind,
      Multiset.singleton_bind, Multiset.map_cons, Multiset.map_singleton, Nat.add_one_sub_one,
      Nat.reduceSub, Nat.sub_self, hL1, hL0, hIcc2, hIcc1, hIcc0, Multiset.zero_bind, add_zero,
      bCoeff120Nat_one, bCoeff120Nat_two]
    decide
  have hL4_card : (omega120DoublePrimeLevel 4).card = 23 := by
    rw [omega120DoublePrimeLevel_succ_direct]
    simp only [Nat.reduceAdd, hL3, hIcc4, Multiset.insert_eq_cons, Multiset.cons_bind,
      Multiset.singleton_bind, Multiset.map_cons, Multiset.map_singleton, Nat.add_one_sub_one,
      Nat.reduceSub, Nat.sub_self, hL2, hL1, hL0, hIcc3, hIcc2, hIcc1, hIcc0, Multiset.zero_bind,
      add_zero, bCoeff120Nat_one, bCoeff120Nat_two, bCoeff120Nat_three_one]
    decide
  simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [hL0]; simp only [avoidsFinset_eq_filter]; decide
  · rw [hL1]; simp only [avoidsFinset_eq_filter]; decide
  · rw [hL2]; simp only [avoidsFinset_eq_filter]; decide
  · rw [hL3]; simp only [avoidsFinset_eq_filter]; decide
  · rw [hL4_card, avoidsFinset_eq_filter]; decide

end Omega120DoublePrime

end Papers.arxiv_2411_05726
