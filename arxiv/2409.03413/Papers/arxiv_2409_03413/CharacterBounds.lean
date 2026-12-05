module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ádám Markó, "New bound on small range sum
   polynomials of degree (p-1)/2", arXiv:2409.03413, https://arxiv.org/abs/2409.03413.
   Original paper copyright (c) 2024 Ádám Markó, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/, legalcode:
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties (Section 5).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original author is implied. See README.md. -/

public import Papers.arxiv_2409_03413.Basic

import Mathlib.Algebra.Order.Chebyshev

/-!
# Elementary Quadratic Character-Sum Bounds and Two-Point Estimates

Formalization of Section 3 (`\label{thme1}`, `\eqref{eq:3}`, Table 1
`\label{tqr}`, and the multiset bound) of Ádám Markó, *New bound on small range sum polynomials of
degree $\frac{p-1}{2}$* (`arXiv:2409.03413`, `main.tex`,
lines 182–330), together with the sharp two-point and half-sum Legendre estimates needed for the
leading-coefficient and uniqueness arguments in Section 3.1.

## Main declarations

- `ZMod.sum_sq_sum_legendreSym_sub`: exact second-moment identity
  `∑ γ, (∑ α ∈ A, (α - γ | p)) ^ 2 = |A| * (p - |A|)` for odd primes `p ≠ 2`.
- `ZMod.sum_abs_sum_legendreSym_le`, `ZMod.sqrt_mul_card_mul_sub_le`,
  `ZMod.sum_abs_sum_legendreSym_le_rpow`: Cauchy–Schwarz bound
  `∑ γ, |∑ α ∈ A, (α - γ | p)| ≤ √p * √|A| * √(p - |A|) ≤ (1 / 2) * p ^ (3 / 2)`.
- `ZMod.abs_sum_sum_legendreSym_le`, `ZMod.abs_sum_sum_legendreSym_le_rpow`,
  `ZMod.abs_sum_sum_legendreSym_le_of_card_eq_half`: subset-pair double-sum bounds
  `|∑ γ ∈ Γ, ∑ α ∈ A, (α - γ | p)| ≤ (1 / 2) * √p * √|A| * √(p - |A|) ≤ (1 / 4) * p ^ (3 / 2)`,
  and specialization `≤ √(p * (p ^ 2 - 1)) / 4` when `|A| = (p - 1) / 2`.
- `ZMod.sum_sq_sum_multiset_legendreSym_le`, `ZMod.sum_abs_sum_multiset_legendreSym_le`,
  `ZMod.sum_abs_sum_excessMultiset_legendreSym_le`: multiset second-moment and Cauchy–Schwarz
  bounds in terms of squared multiplicities `∑ b ∈ B.toFinset, (B.count b) ^ 2`, specialized to
  `ZMod.excessMultiset f`.
- `ZMod.quadResTranslatePairs`, `ZMod.quadResTranslatePairs_def`, `ZMod.mem_quadResTranslatePairs`,
  `ZMod.four_mul_card_quadResTranslatePairs`,
  `ZMod.four_mul_card_quadResTranslatePairs_mod_four_eq_one`,
  `ZMod.four_mul_card_quadResTranslatePairs_mod_four_eq_three`: exact intersection cardinalities
  of translated quadratic residue / nonresidue pairs (`p ≡ 1, 3 (mod 4)`).
- `ZMod.two_mul_abs_sum_legendreSym_add_le`, `ZMod.two_mul_abs_sum_legendreSym_sub_le`,
  `ZMod.two_mul_abs_sum_gamma_legendreSym_add_le`,
  `ZMod.two_mul_abs_sum_gamma_legendreSym_sub_le`,
  `ZMod.eq_of_four_mul_sum_legendreSym_gt`, `ZMod.eq_of_four_mul_sum_legendreSym_lt_neg`:
  sharp two-point bounds and uniqueness of elements attaining
  `|∑ α ∈ A, (α - γ | p)| > (p - 1) / 4`.
- `ZMod.card_filter_legendreSym_sub_eq_neg_one`, `ZMod.card_filter_legendreSym_sub_eq_one`,
  `ZMod.two_mul_sum_filter_neg_one_legendreSym_sub`,
  `ZMod.abs_sum_filter_neg_one_legendreSym_sub_le_one`: half-sum cardinality and `|∑| ≤ 1`
  estimate over `{γ : (β - γ | p) = -1}`.

## Source correspondence

- `main.tex` (Section 3, lines 182–266): `\label{thme1}` and
  `\eqref{eq:3}` correspond to `ZMod.sum_sq_sum_legendreSym_sub`,
  `ZMod.sum_abs_sum_legendreSym_le`, `ZMod.sqrt_mul_card_mul_sub_le`, and
  `ZMod.sum_abs_sum_legendreSym_le_rpow`.
- `main.tex` (Section 3, lines 210–252): Table 1
  corresponds to `ZMod.quadResTranslatePairs`, `ZMod.four_mul_card_quadResTranslatePairs`,
  `ZMod.four_mul_card_quadResTranslatePairs_mod_four_eq_one`, and
  `ZMod.four_mul_card_quadResTranslatePairs_mod_four_eq_three`.
- `main.tex` (Section 3, lines 268–296): `\label{prope2}`
  corresponds to `ZMod.abs_sum_sum_legendreSym_le`, `ZMod.abs_sum_sum_legendreSym_le_rpow`, and
  `ZMod.abs_sum_sum_legendreSym_le_of_card_eq_half`.
- `main.tex` (Section 3, lines 306–330): multiset estimate
  corresponds to `ZMod.sum_sq_sum_multiset_legendreSym_le`,
  `ZMod.sum_abs_sum_multiset_legendreSym_le`, and
  `ZMod.sum_abs_sum_excessMultiset_legendreSym_le`.
- `main.tex` (Section 3.1, lines 352, 406–409, 455–459, 483–486):
  two-point uniqueness and half-sum bounds correspond to
  `ZMod.two_mul_abs_sum_legendreSym_add_le`, `ZMod.two_mul_abs_sum_legendreSym_sub_le`,
  `ZMod.two_mul_abs_sum_gamma_legendreSym_add_le`,
  `ZMod.two_mul_abs_sum_gamma_legendreSym_sub_le`,
  `ZMod.eq_of_four_mul_sum_legendreSym_gt`, `ZMod.eq_of_four_mul_sum_legendreSym_lt_neg`,
  `ZMod.card_filter_legendreSym_sub_eq_neg_one`, `ZMod.card_filter_legendreSym_sub_eq_one`,
  `ZMod.two_mul_sum_filter_neg_one_legendreSym_sub`, and
  `ZMod.abs_sum_filter_neg_one_legendreSym_sub_le_one`.

## Formalization Notes

- In `main.tex` (Table 1, lines 215–252), in the
  `p ≡ 3 (mod 4)` column of both subtables, the rows for `|A_{1, -1}|` and `|A_{-1, 1}|` are
  swapped: when `(α₁ - α₂ | p) = 1` and `p ≡ 3 (mod 4)`, `|A_{1, -1}| = (p - 3) / 4` and
  `|A_{-1, 1}| = (p + 1) / 4`; when `(α₁ - α₂ | p) = -1` and `p ≡ 3 (mod 4)`,
  `|A_{1, -1}| = (p + 1) / 4` and `|A_{-1, 1}| = (p - 3) / 4`. This is captured in
  `ZMod.four_mul_card_quadResTranslatePairs_mod_four_eq_three` and verified concretely on `ZMod 7`.
- In `main.tex` (lines 456–459), `|∑_{γ ∈ Γ⁻} (α - γ | p)| ≤ 1`
  requires `α ≠ β'` (for `α = β'`, the sum equals `-(p - 1) / 2`).
-/

@[expose] public section

open Finset ZMod

namespace Papers.arxiv_2409_03413

section SecondMomentAndL1

variable {p : ℕ} [Fact p.Prime]

/-- Exact second-moment identity for shifted Legendre sums over `ZMod p` (`p ≠ 2`):
`∑ γ, (∑ α ∈ A, (α - γ | p)) ^ 2 = |A| * (p - |A|)`. -/
theorem sum_sq_sum_legendreSym_sub (hp : p ≠ 2) (A : Finset (ZMod p)) :
    ∑ γ : ZMod p, (∑ α ∈ A, legendreSym p ((α - γ : ZMod p).val : ℤ)) ^ 2 =
      (A.card : ℤ) * ((p : ℤ) - (A.card : ℤ)) := by
  have hexp : ∀ γ : ZMod p,
      (∑ α ∈ A, legendreSym p ((α - γ : ZMod p).val : ℤ)) ^ 2 =
        ∑ α₁ ∈ A, ∑ α₂ ∈ A,
          legendreSym p ((α₁ - γ : ZMod p).val : ℤ) *
            legendreSym p ((α₂ - γ : ZMod p).val : ℤ) := fun γ ↦ by
    rw [sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun α₁ _ ↦ ?_
    rw [Finset.mul_sum]
  simp_rw [hexp]
  rw [Finset.sum_comm]
  have hswap : (∑ α₁ ∈ A, ∑ γ : ZMod p, ∑ α₂ ∈ A,
      legendreSym p ((α₁ - γ : ZMod p).val : ℤ) *
        legendreSym p ((α₂ - γ : ZMod p).val : ℤ)) =
      ∑ α₁ ∈ A, ∑ α₂ ∈ A, ∑ γ : ZMod p,
        legendreSym p ((α₁ - γ : ZMod p).val : ℤ) *
          legendreSym p ((α₂ - γ : ZMod p).val : ℤ) := by
    refine Finset.sum_congr rfl fun α₁ _ ↦ Finset.sum_comm
  rw [hswap]
  have hinner : ∀ α₁ ∈ A, (∑ α₂ ∈ A, ∑ γ : ZMod p,
      legendreSym p ((α₁ - γ : ZMod p).val : ℤ) *
        legendreSym p ((α₂ - γ : ZMod p).val : ℤ)) = (p : ℤ) - (A.card : ℤ) := by
    intro α₁ hα₁
    have hsplit : ∀ α₂ ∈ A, (∑ γ : ZMod p,
        legendreSym p ((α₁ - γ : ZMod p).val : ℤ) *
          legendreSym p ((α₂ - γ : ZMod p).val : ℤ)) =
        if α₂ = α₁ then (p : ℤ) - 1 else -1 := fun α₂ _ ↦ by
      split_ifs with hEq
      · subst hEq
        simp_rw [← sq]
        exact sum_legendreSym_sub_sq α₂
      · exact sum_legendreSym_sub_mul_sub hp (Ne.symm hEq)
    rw [Finset.sum_congr rfl hsplit]
    have hterm : ∀ α₂ ∈ A, (if α₂ = α₁ then (p : ℤ) - 1 else (-1 : ℤ)) =
        (-1 : ℤ) + if α₂ = α₁ then (p : ℤ) else 0 := fun α₂ _ ↦ by
      split_ifs <;> ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
      mul_neg_one, Finset.sum_ite_eq', ite_eq_left_iff.mpr (fun h ↦ (h hα₁).elim)]
    ring
  rw [Finset.sum_congr rfl hinner, Finset.sum_const, nsmul_eq_mul]

/-- Auxiliary real-cast second-moment identity for shifted Legendre sums (`p ≠ 2`). -/
private lemma sum_sq_sum_legendreSym_sub_real (hp : p ≠ 2) (A : Finset (ZMod p)) :
    ∑ γ : ZMod p, (∑ α ∈ A, (legendreSym p ((α - γ : ZMod p).val : ℤ) : ℝ)) ^ 2 =
      (A.card : ℝ) * ((p : ℝ) - (A.card : ℝ)) := by
  have hint := sum_sq_sum_legendreSym_sub hp A
  exact_mod_cast hint

/-- Cauchy–Schwarz `L¹` bound for shifted Legendre sums over `ZMod p` (`p ≠ 2`):
`∑ γ, |∑ α ∈ A, (α - γ | p)| ≤ √p * √|A| * √(p - |A|)`. -/
theorem sum_abs_sum_legendreSym_le (hp : p ≠ 2) (A : Finset (ZMod p)) :
    ∑ γ : ZMod p, |∑ α ∈ A, (legendreSym p ((α - γ : ZMod p).val : ℤ) : ℝ)| ≤
      Real.sqrt p * Real.sqrt A.card * Real.sqrt ((p : ℝ) - A.card) := by
  have hcs := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (ZMod p)))
    (f := fun γ ↦ |∑ α ∈ A, (legendreSym p ((α - γ : ZMod p).val : ℤ) : ℝ)|)
  simp_rw [sq_abs, Finset.card_univ, ZMod.card, sum_sq_sum_legendreSym_sub_real hp A] at hcs
  have hle_sub : (A.card : ℝ) ≤ (p : ℝ) := by
    exact_mod_cast (Finset.card_le_univ A).trans_eq (ZMod.card p)
  have hnonneg_sub : 0 ≤ (p : ℝ) - (A.card : ℝ) := sub_nonneg.mpr hle_sub
  have hsqrt := Real.sqrt_le_sqrt hcs
  rw [Real.sqrt_sq (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _),
    Real.sqrt_mul (Nat.cast_nonneg p),
    Real.sqrt_mul (Nat.cast_nonneg A.card), ← mul_assoc] at hsqrt
  exact hsqrt

/-- AM-GM upper bound `√p * √|A| * √(p - |A|) ≤ (1 / 2) * p ^ (3 / 2)`. -/
theorem sqrt_mul_card_mul_sub_le (A : Finset (ZMod p)) :
    Real.sqrt p * Real.sqrt A.card * Real.sqrt ((p : ℝ) - A.card) ≤
      (1 / 2 : ℝ) * (p : ℝ) ^ ((3 : ℝ) / 2) := by
  have hp_nonneg : (0 : ℝ) ≤ p := Nat.cast_nonneg p
  have hA_nonneg : (0 : ℝ) ≤ A.card := Nat.cast_nonneg A.card
  have hle_sub : (A.card : ℝ) ≤ (p : ℝ) := by
    exact_mod_cast (Finset.card_le_univ A).trans_eq (ZMod.card p)
  have hsub_nonneg : 0 ≤ (p : ℝ) - (A.card : ℝ) := sub_nonneg.mpr hle_sub
  have hamgm : 4 * ((A.card : ℝ) * ((p : ℝ) - (A.card : ℝ))) ≤ (p : ℝ) ^ 2 := by
    nlinarith [sq_nonneg (2 * (A.card : ℝ) - (p : ℝ))]
  have hprod_le : Real.sqrt A.card * Real.sqrt ((p : ℝ) - A.card) ≤ (p : ℝ) / 2 := by
    rw [← Real.sqrt_mul hA_nonneg]
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    nlinarith
  have hrpow : (p : ℝ) ^ ((3 : ℝ) / 2) = (p : ℝ) * Real.sqrt p := by
    rw [show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num, Real.rpow_add_of_nonneg hp_nonneg zero_le_one
      (by norm_num), Real.rpow_one, ← Real.sqrt_eq_rpow]
  calc
    Real.sqrt p * Real.sqrt A.card * Real.sqrt ((p : ℝ) - A.card)
      = Real.sqrt p * (Real.sqrt A.card * Real.sqrt ((p : ℝ) - A.card)) := by ring
    _ ≤ Real.sqrt p * ((p : ℝ) / 2) :=
        mul_le_mul_of_nonneg_left hprod_le (Real.sqrt_nonneg _)
    _ = (1 / 2 : ℝ) * ((p : ℝ) * Real.sqrt p) := by ring
    _ = (1 / 2 : ℝ) * (p : ℝ) ^ ((3 : ℝ) / 2) := by rw [← hrpow]

/-- Uniform `p ^ (3 / 2)` `L¹` bound for shifted Legendre sums (`p ≠ 2`):
`∑ γ, |∑ α ∈ A, (α - γ | p)| ≤ (1 / 2) * p ^ (3 / 2)`. -/
theorem sum_abs_sum_legendreSym_le_rpow (hp : p ≠ 2) (A : Finset (ZMod p)) :
    ∑ γ : ZMod p, |∑ α ∈ A, (legendreSym p ((α - γ : ZMod p).val : ℤ) : ℝ)| ≤
      (1 / 2 : ℝ) * (p : ℝ) ^ ((3 : ℝ) / 2) :=
  (sum_abs_sum_legendreSym_le hp A).trans (sqrt_mul_card_mul_sub_le A)

end SecondMomentAndL1

section SubsetPairBounds

variable {p : ℕ} [Fact p.Prime]

/-- Complement-pairing double-sum bound (`p ≠ 2`):
`|∑ γ ∈ Γ, ∑ α ∈ A, (α - γ | p)| ≤ (1 / 2) * √p * √|A| * √(p - |A|)`. -/
theorem abs_sum_sum_legendreSym_le (hp : p ≠ 2) (A Γ : Finset (ZMod p)) :
    |∑ γ ∈ Γ, ∑ α ∈ A, (legendreSym p ((α - γ : ZMod p).val : ℤ) : ℝ)| ≤
      (1 / 2 : ℝ) * Real.sqrt p * Real.sqrt A.card * Real.sqrt ((p : ℝ) - A.card) := by
  let S : ZMod p → ℝ := fun γ ↦ ∑ α ∈ A, (legendreSym p ((α - γ : ZMod p).val : ℤ) : ℝ)
  have hzero : ∑ γ : ZMod p, S γ = 0 := by
    simp only [S]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun α _ ↦ ?_
    have hz := sum_legendreSym_sub_eq_zero hp α
    exact_mod_cast hz
  have hsplit : ∑ γ ∈ Γ, S γ + ∑ γ ∈ Γᶜ, S γ = 0 := by
    rw [Finset.sum_add_sum_compl, hzero]
  have hcomp_eq : |∑ γ ∈ Γ, S γ| = |∑ γ ∈ Γᶜ, S γ| := by
    have hneg : ∑ γ ∈ Γ, S γ = -(∑ γ ∈ Γᶜ, S γ) := eq_neg_of_add_eq_zero_left hsplit
    rw [hneg, abs_neg]
  have htri : 2 * |∑ γ ∈ Γ, S γ| ≤ ∑ γ : ZMod p, |S γ| := by
    calc
      2 * |∑ γ ∈ Γ, S γ| = |∑ γ ∈ Γ, S γ| + |∑ γ ∈ Γᶜ, S γ| := by rw [hcomp_eq, two_mul]
      _ ≤ ∑ γ ∈ Γ, |S γ| + ∑ γ ∈ Γᶜ, |S γ| := add_le_add (abs_sum_le_sum_abs _ _)
          (abs_sum_le_sum_abs _ _)
      _ = ∑ γ : ZMod p, |S γ| := Finset.sum_add_sum_compl _ _
  have hle : |∑ γ ∈ Γ, S γ| ≤ (1 / 2 : ℝ) * ∑ γ : ZMod p, |S γ| := by linarith
  calc
    |∑ γ ∈ Γ, S γ|
      ≤ (1 / 2 : ℝ) * ∑ γ : ZMod p, |S γ| := hle
    _ ≤ (1 / 2 : ℝ) * (Real.sqrt p * Real.sqrt A.card * Real.sqrt ((p : ℝ) - A.card)) :=
        mul_le_mul_of_nonneg_left (sum_abs_sum_legendreSym_le hp A) (by norm_num)
    _ = (1 / 2 : ℝ) * Real.sqrt p * Real.sqrt A.card * Real.sqrt ((p : ℝ) - A.card) := by ring

/-- Uniform `p ^ (3 / 2)` double-sum bound (`p ≠ 2`):
`|∑ γ ∈ Γ, ∑ α ∈ A, (α - γ | p)| ≤ (1 / 4) * p ^ (3 / 2)`. -/
theorem abs_sum_sum_legendreSym_le_rpow (hp : p ≠ 2) (A Γ : Finset (ZMod p)) :
    |∑ γ ∈ Γ, ∑ α ∈ A, (legendreSym p ((α - γ : ZMod p).val : ℤ) : ℝ)| ≤
      (1 / 4 : ℝ) * (p : ℝ) ^ ((3 : ℝ) / 2) := by
  calc
    |∑ γ ∈ Γ, ∑ α ∈ A, (legendreSym p ((α - γ : ZMod p).val : ℤ) : ℝ)|
      ≤ (1 / 2 : ℝ) * (Real.sqrt p * Real.sqrt A.card * Real.sqrt ((p : ℝ) - A.card)) := by
          simpa only [mul_assoc] using abs_sum_sum_legendreSym_le hp A Γ
    _ ≤ (1 / 2 : ℝ) * ((1 / 2 : ℝ) * (p : ℝ) ^ ((3 : ℝ) / 2)) :=
        mul_le_mul_of_nonneg_left (sqrt_mul_card_mul_sub_le A) (by norm_num)
    _ = (1 / 4 : ℝ) * (p : ℝ) ^ ((3 : ℝ) / 2) := by ring

/-- Specialization of `abs_sum_sum_legendreSym_le` when `|A| = (p - 1) / 2` (`p ≠ 2`):
`|∑ γ ∈ Γ, ∑ α ∈ A, (α - γ | p)| ≤ √(p * (p ^ 2 - 1)) / 4`. -/
theorem abs_sum_sum_legendreSym_le_of_card_eq_half (hp : p ≠ 2) {A : Finset (ZMod p)}
    (hA : A.card = (p - 1) / 2) (Γ : Finset (ZMod p)) :
    |∑ γ ∈ Γ, ∑ α ∈ A, (legendreSym p ((α - γ : ZMod p).val : ℤ) : ℝ)| ≤
      Real.sqrt ((p : ℝ) * ((p : ℝ) ^ 2 - 1)) / 4 := by
  have hodd : p % 2 = 1 := (Nat.Prime.eq_two_or_odd Fact.out).resolve_left hp
  have hp_pos : 1 ≤ p := (Fact.out : p.Prime).pos
  have hA_real : (A.card : ℝ) = ((p : ℝ) - 1) / 2 := by
    have h2 : 2 * A.card = p - 1 := by omega
    have h2r : (2 : ℝ) * (A.card : ℝ) = (p : ℝ) - 1 := by
      rw [← Nat.cast_ofNat, ← Nat.cast_mul, h2, Nat.cast_sub hp_pos, Nat.cast_one]
    linarith
  have hsub_real : (p : ℝ) - (A.card : ℝ) = ((p : ℝ) + 1) / 2 := by linarith
  have hp_nonneg : (0 : ℝ) ≤ p := Nat.cast_nonneg p
  have hA_nonneg : (0 : ℝ) ≤ A.card := Nat.cast_nonneg A.card
  have hsub_nonneg : 0 ≤ (p : ℝ) - (A.card : ℝ) := by rw [hsub_real]; positivity
  have hrad : Real.sqrt p * Real.sqrt A.card * Real.sqrt ((p : ℝ) - A.card) =
      Real.sqrt ((p : ℝ) * ((p : ℝ) ^ 2 - 1)) / 2 := by
    rw [← Real.sqrt_mul hp_nonneg, ← Real.sqrt_mul (mul_nonneg hp_nonneg hA_nonneg)]
    have hmul : (p : ℝ) * (A.card : ℝ) * ((p : ℝ) - (A.card : ℝ)) =
        ((p : ℝ) * ((p : ℝ) ^ 2 - 1)) / 4 := by
      calc
        (p : ℝ) * (A.card : ℝ) * ((p : ℝ) - (A.card : ℝ))
          = (p : ℝ) * (((p : ℝ) - 1) / 2) * ((p : ℝ) - (A.card : ℝ)) := by rw [hA_real]
        _ = (p : ℝ) * (((p : ℝ) - 1) / 2) * (((p : ℝ) + 1) / 2) := by rw [hsub_real]
        _ = ((p : ℝ) * ((p : ℝ) ^ 2 - 1)) / 4 := by ring
    have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp_pos
    have hnum_nonneg : 0 ≤ (p : ℝ) * ((p : ℝ) ^ 2 - 1) := by
      have hsq1 : 0 ≤ (p : ℝ) ^ 2 - 1 := by nlinarith
      exact mul_nonneg hp_nonneg hsq1
    rw [hmul, Real.sqrt_div hnum_nonneg, show (4 : ℝ) = 2 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  calc
    |∑ γ ∈ Γ, ∑ α ∈ A, (legendreSym p ((α - γ : ZMod p).val : ℤ) : ℝ)|
      ≤ (1 / 2 : ℝ) * (Real.sqrt p * Real.sqrt A.card * Real.sqrt ((p : ℝ) - A.card)) := by
          simpa only [mul_assoc] using abs_sum_sum_legendreSym_le hp A Γ
    _ = Real.sqrt ((p : ℝ) * ((p : ℝ) ^ 2 - 1)) / 4 := by rw [hrad]; ring

end SubsetPairBounds

section MultisetBounds

variable {p : ℕ} [Fact p.Prime]

/-- Second-moment upper bound for multiset Legendre sums (`p ≠ 2`):
`∑ γ, (∑ β ∈ B, (β - γ | p)) ^ 2 ≤ p * ∑ b ∈ B.toFinset, (B.count b) ^ 2`. -/
theorem sum_sq_sum_multiset_legendreSym_le (hp : p ≠ 2) (B : Multiset (ZMod p)) :
    ∑ γ : ZMod p,
        ((B.map fun β ↦ (legendreSym p ((β - γ : ZMod p).val : ℤ) : ℝ)).sum) ^ 2 ≤
      (p : ℝ) * ∑ b ∈ B.toFinset, (B.count b : ℝ) ^ 2 := by
  have hcount : ∀ γ : ZMod p,
      (B.map fun β ↦ (legendreSym p ((β - γ : ZMod p).val : ℤ) : ℝ)).sum =
        ∑ b ∈ B.toFinset, (B.count b : ℝ) *
          (legendreSym p ((b - γ : ZMod p).val : ℤ) : ℝ) := fun γ ↦ by
    simpa [nsmul_eq_mul] using
      (Finset.sum_multiset_map_count B
        (fun b ↦ (legendreSym p ((b - γ : ZMod p).val : ℤ) : ℝ)))
  simp_rw [hcount]
  have hexp : ∀ γ : ZMod p,
      (∑ b ∈ B.toFinset, (B.count b : ℝ) *
          (legendreSym p ((b - γ : ZMod p).val : ℤ) : ℝ)) ^ 2 =
        ∑ b₁ ∈ B.toFinset, ∑ b₂ ∈ B.toFinset,
          ((B.count b₁ : ℝ) * (B.count b₂ : ℝ)) *
            ((legendreSym p ((b₁ - γ : ZMod p).val : ℤ) : ℝ) *
              (legendreSym p ((b₂ - γ : ZMod p).val : ℤ) : ℝ)) := fun γ ↦ by
    rw [sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun b₁ _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b₂ _ ↦ by ring
  simp_rw [hexp]
  rw [Finset.sum_comm]
  have hswap : (∑ b₁ ∈ B.toFinset, ∑ γ : ZMod p, ∑ b₂ ∈ B.toFinset,
      ((B.count b₁ : ℝ) * (B.count b₂ : ℝ)) *
        ((legendreSym p ((b₁ - γ : ZMod p).val : ℤ) : ℝ) *
          (legendreSym p ((b₂ - γ : ZMod p).val : ℤ) : ℝ))) =
      ∑ b₁ ∈ B.toFinset, ∑ b₂ ∈ B.toFinset,
        ((B.count b₁ : ℝ) * (B.count b₂ : ℝ)) *
          ∑ γ : ZMod p,
            (legendreSym p ((b₁ - γ : ZMod p).val : ℤ) : ℝ) *
              (legendreSym p ((b₂ - γ : ZMod p).val : ℤ) : ℝ) := by
    refine Finset.sum_congr rfl fun b₁ _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b₂ _ ↦ ?_
    rw [← Finset.mul_sum]
  rw [hswap]
  have hdiag : ∀ b₁ ∈ B.toFinset, (∑ b₂ ∈ B.toFinset,
      ((B.count b₁ : ℝ) * (B.count b₂ : ℝ)) *
        ∑ γ : ZMod p,
          (legendreSym p ((b₁ - γ : ZMod p).val : ℤ) : ℝ) *
            (legendreSym p ((b₂ - γ : ZMod p).val : ℤ) : ℝ)) ≤
      (p : ℝ) * (B.count b₁ : ℝ) ^ 2 := fun b₁ hb₁ ↦ by
    have hterm : ∀ b₂ ∈ B.toFinset,
        ((B.count b₁ : ℝ) * (B.count b₂ : ℝ)) *
          (∑ γ : ZMod p,
            (legendreSym p ((b₁ - γ : ZMod p).val : ℤ) : ℝ) *
              (legendreSym p ((b₂ - γ : ZMod p).val : ℤ) : ℝ)) ≤
          if b₂ = b₁ then (p : ℝ) * (B.count b₁ : ℝ) ^ 2 else 0 := fun b₂ _ ↦ by
      by_cases hEq : b₂ = b₁
      · subst hEq
        rw [ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim)]
        have hsq : ∑ γ : ZMod p,
            (legendreSym p ((b₂ - γ : ZMod p).val : ℤ) : ℝ) *
              (legendreSym p ((b₂ - γ : ZMod p).val : ℤ) : ℝ) = (p : ℝ) - 1 := by
          simp_rw [← sq]
          exact_mod_cast sum_legendreSym_sub_sq b₂
        rw [hsq, ← sq]
        nlinarith [sq_nonneg (B.count b₂ : ℝ)]
      · rw [ite_eq_right_iff.mpr (fun h ↦ (hEq h).elim)]
        have hcorr : ∑ γ : ZMod p,
            (legendreSym p ((b₁ - γ : ZMod p).val : ℤ) : ℝ) *
              (legendreSym p ((b₂ - γ : ZMod p).val : ℤ) : ℝ) = -1 := by
          exact_mod_cast sum_legendreSym_sub_mul_sub hp (Ne.symm hEq)
        rw [hcorr]
        nlinarith [Nat.cast_nonneg (α := ℝ) (B.count b₁),
          Nat.cast_nonneg (α := ℝ) (B.count b₂)]
    calc
      ∑ b₂ ∈ B.toFinset,
          ((B.count b₁ : ℝ) * (B.count b₂ : ℝ)) *
            ∑ γ : ZMod p,
              (legendreSym p ((b₁ - γ : ZMod p).val : ℤ) : ℝ) *
                (legendreSym p ((b₂ - γ : ZMod p).val : ℤ) : ℝ)
        ≤ ∑ b₂ ∈ B.toFinset, if b₂ = b₁ then (p : ℝ) * (B.count b₁ : ℝ) ^ 2 else 0 :=
            Finset.sum_le_sum hterm
      _ = (p : ℝ) * (B.count b₁ : ℝ) ^ 2 := by simp [hb₁]
  calc
    ∑ b₁ ∈ B.toFinset, ∑ b₂ ∈ B.toFinset,
        ((B.count b₁ : ℝ) * (B.count b₂ : ℝ)) *
          ∑ γ : ZMod p,
            (legendreSym p ((b₁ - γ : ZMod p).val : ℤ) : ℝ) *
              (legendreSym p ((b₂ - γ : ZMod p).val : ℤ) : ℝ)
      ≤ ∑ b₁ ∈ B.toFinset, (p : ℝ) * (B.count b₁ : ℝ) ^ 2 := Finset.sum_le_sum hdiag
    _ = (p : ℝ) * ∑ b ∈ B.toFinset, (B.count b : ℝ) ^ 2 := by rw [← Finset.mul_sum]

/-- Cauchy–Schwarz `L¹` bound for multiset Legendre sums (`p ≠ 2`):
`∑ γ, |∑ β ∈ B, (β - γ | p)| ≤ p * √(∑ b ∈ B.toFinset, (B.count b) ^ 2)`. -/
theorem sum_abs_sum_multiset_legendreSym_le (hp : p ≠ 2) (B : Multiset (ZMod p)) :
    ∑ γ : ZMod p,
        |(B.map fun β ↦ (legendreSym p ((β - γ : ZMod p).val : ℤ) : ℝ)).sum| ≤
      (p : ℝ) * Real.sqrt (∑ b ∈ B.toFinset, (B.count b : ℝ) ^ 2) := by
  have hcs := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (ZMod p)))
    (f := fun γ ↦ |(B.map fun β ↦ (legendreSym p ((β - γ : ZMod p).val : ℤ) : ℝ)).sum|)
  simp_rw [sq_abs, Finset.card_univ, ZMod.card] at hcs
  have hbound : (∑ γ : ZMod p,
      |(B.map fun β ↦ (legendreSym p ((β - γ : ZMod p).val : ℤ) : ℝ)).sum|) ^ 2 ≤
      ((p : ℝ) ^ 2) * ∑ b ∈ B.toFinset, (B.count b : ℝ) ^ 2 := by
    calc
      (∑ γ : ZMod p,
          |(B.map fun β ↦ (legendreSym p ((β - γ : ZMod p).val : ℤ) : ℝ)).sum|) ^ 2
        ≤ (p : ℝ) * ∑ γ : ZMod p,
            ((B.map fun β ↦ (legendreSym p ((β - γ : ZMod p).val : ℤ) : ℝ)).sum) ^ 2 := hcs
      _ ≤ (p : ℝ) * ((p : ℝ) * ∑ b ∈ B.toFinset, (B.count b : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_left (sum_sq_sum_multiset_legendreSym_le hp B) (Nat.cast_nonneg p)
      _ = ((p : ℝ) ^ 2) * ∑ b ∈ B.toFinset, (B.count b : ℝ) ^ 2 := by ring
  have hsqrt := Real.sqrt_le_sqrt hbound
  rw [Real.sqrt_sq (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _),
    Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (Nat.cast_nonneg p)] at hsqrt
  exact hsqrt

/-- Specialization of `sum_abs_sum_multiset_legendreSym_le` to the excess-value multiset
`excessMultiset f` of a polynomial `f : Polynomial (ZMod p)` (`p ≠ 2`). -/
theorem sum_abs_sum_excessMultiset_legendreSym_le (hp : p ≠ 2) (f : Polynomial (ZMod p)) :
    ∑ γ : ZMod p,
        |((excessMultiset f).map fun β ↦
          (legendreSym p ((β - γ : ZMod p).val : ℤ) : ℝ)).sum| ≤
      (p : ℝ) * Real.sqrt (∑ b ∈ (excessMultiset f).toFinset, ((f.eval b).val - 1 : ℝ) ^ 2) := by
  have hle := sum_abs_sum_multiset_legendreSym_le hp (excessMultiset f)
  have hsum : ∑ b ∈ (excessMultiset f).toFinset, ((excessMultiset f).count b : ℝ) ^ 2 =
      ∑ b ∈ (excessMultiset f).toFinset, ((f.eval b).val - 1 : ℝ) ^ 2 := by
    refine Finset.sum_congr rfl fun b hb ↦ ?_
    have hgt : 1 ≤ (f.eval b).val :=
      Nat.le_of_lt (mem_excessMultiset.mp (Multiset.mem_toFinset.mp hb))
    rw [count_excessMultiset, Nat.cast_sub hgt, Nat.cast_one]
  simpa only [hsum] using hle

end MultisetBounds

section TranslatePairsTable

/-- The set `A_{e₁, e₂}` of shifts `γ : ZMod p` where `(α₁ - γ | p) = e₁` and
`(α₂ - γ | p) = e₂`. -/
def quadResTranslatePairs (p : ℕ) [Fact p.Prime] (α₁ α₂ : ZMod p) (e₁ e₂ : ℤ) :
    Finset (ZMod p) :=
  Finset.univ.filter fun γ ↦
    legendreSym p ((α₁ - γ : ZMod p).val : ℤ) = e₁ ∧
      legendreSym p ((α₂ - γ : ZMod p).val : ℤ) = e₂

variable {p : ℕ} [Fact p.Prime]

/-- Definitional unfolding of `ZMod.quadResTranslatePairs`. -/
theorem quadResTranslatePairs_def (α₁ α₂ : ZMod p) (e₁ e₂ : ℤ) :
    quadResTranslatePairs p α₁ α₂ e₁ e₂ =
      Finset.univ.filter fun γ ↦
        legendreSym p ((α₁ - γ : ZMod p).val : ℤ) = e₁ ∧
          legendreSym p ((α₂ - γ : ZMod p).val : ℤ) = e₂ :=
  rfl

/-- Membership characterization for `ZMod.quadResTranslatePairs`. -/
@[simp, grind =]
theorem mem_quadResTranslatePairs {α₁ α₂ : ZMod p} {e₁ e₂ : ℤ} {γ : ZMod p} :
    γ ∈ quadResTranslatePairs p α₁ α₂ e₁ e₂ ↔
      legendreSym p ((α₁ - γ : ZMod p).val : ℤ) = e₁ ∧
        legendreSym p ((α₂ - γ : ZMod p).val : ℤ) = e₂ := by
  simp [quadResTranslatePairs_def]

/-- Exact formula for `4 * |A_{e₁, e₂}|` (`p ≠ 2`, `α₁ ≠ α₂`, `e₁, e₂ ∈ {1, -1}`):
`4 * |A_{e₁, e₂}| = p - 2 - e₁ * (α₁ - α₂ | p) - e₂ * (α₂ - α₁ | p) - e₁ * e₂`. -/
theorem four_mul_card_quadResTranslatePairs (hp : p ≠ 2) {α₁ α₂ : ZMod p} (hα : α₁ ≠ α₂)
    {e₁ e₂ : ℤ} (he₁ : e₁ = 1 ∨ e₁ = -1) (he₂ : e₂ = 1 ∨ e₂ = -1) :
    4 * ((quadResTranslatePairs p α₁ α₂ e₁ e₂).card : ℤ) =
      (p : ℤ) - 2 - e₁ * legendreSym p ((α₁ - α₂ : ZMod p).val : ℤ) -
        e₂ * legendreSym p ((α₂ - α₁ : ZMod p).val : ℤ) - e₁ * e₂ := by
  let L : ZMod p → ZMod p → ℤ := fun α γ ↦ legendreSym p ((α - γ : ZMod p).val : ℤ)
  have hdich : ∀ α γ : ZMod p, γ ≠ α → L α γ = 1 ∨ L α γ = -1 := fun α γ hne ↦ by
    have hnz : (((α - γ : ZMod p).val : ℤ) : ZMod p) ≠ 0 := by
      simpa [sub_eq_zero] using Ne.symm hne
    exact legendreSym.eq_one_or_neg_one p hnz
  have hdiag : ∀ α : ZMod p, L α α = 0 := fun α ↦ by
    simp [L]
  have hind : ∀ γ : ZMod p,
      (if γ ∈ quadResTranslatePairs p α₁ α₂ e₁ e₂ then (4 : ℤ) else 0) =
        (if γ = α₁ ∨ γ = α₂ then (0 : ℤ)
         else (1 + e₁ * L α₁ γ) * (1 + e₂ * L α₂ γ)) := fun γ ↦ by
    by_cases h1 : γ = α₁
    · subst h1
      have hL0 : L γ γ = 0 := hdiag γ
      have hm : γ ∉ quadResTranslatePairs p γ α₂ e₁ e₂ := by
        rw [mem_quadResTranslatePairs]
        rintro ⟨hEq, _⟩
        change L γ γ = e₁ at hEq
        rw [hL0] at hEq
        rcases he₁ with rfl | rfl <;> norm_num at hEq
      simp [hm]
    · by_cases h2 : γ = α₂
      · subst h2
        have hL0 : L γ γ = 0 := hdiag γ
        have hm : γ ∉ quadResTranslatePairs p α₁ γ e₁ e₂ := by
          rw [mem_quadResTranslatePairs]
          rintro ⟨_, hEq⟩
          change L γ γ = e₂ at hEq
          rw [hL0] at hEq
          rcases he₂ with rfl | rfl <;> norm_num at hEq
        simp [hm]
      · have hne : ¬ (γ = α₁ ∨ γ = α₂) := fun h ↦ h.elim h1 h2
        rw [ite_eq_right_iff.mpr (fun h ↦ (hne h).elim)]
        have hmem_iff : γ ∈ quadResTranslatePairs p α₁ α₂ e₁ e₂ ↔
            L α₁ γ = e₁ ∧ L α₂ γ = e₂ := mem_quadResTranslatePairs
        rcases hdich α₁ γ h1 with hL1 | hL1 <;> rcases hdich α₂ γ h2 with hL2 | hL2 <;>
          rcases he₁ with rfl | rfl <;> rcases he₂ with rfl | rfl <;>
          simp [hmem_iff, hL1, hL2]
  have hcard : 4 * ((quadResTranslatePairs p α₁ α₂ e₁ e₂).card : ℤ) =
      ∑ γ : ZMod p, if γ = α₁ ∨ γ = α₂ then (0 : ℤ)
        else (1 + e₁ * L α₁ γ) * (1 + e₂ * L α₂ γ) := by
    have hsum4 : 4 * ((quadResTranslatePairs p α₁ α₂ e₁ e₂).card : ℤ) =
        ∑ γ : ZMod p, if γ ∈ quadResTranslatePairs p α₁ α₂ e₁ e₂ then (4 : ℤ) else 0 := by
      rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
      ring
    rw [hsum4]
    exact Finset.sum_congr rfl fun γ _ ↦ hind γ
  have hdiff : ∀ γ : ZMod p,
      (if γ = α₁ ∨ γ = α₂ then (0 : ℤ) else (1 + e₁ * L α₁ γ) * (1 + e₂ * L α₂ γ)) =
        (1 + e₁ * L α₁ γ) * (1 + e₂ * L α₂ γ) -
          (if γ = α₁ then 1 + e₂ * L α₂ α₁ else 0) -
          (if γ = α₂ then 1 + e₁ * L α₁ α₂ else 0) := fun γ ↦ by
    by_cases h1 : γ = α₁
    · subst h1
      rw [ite_eq_left_iff.mpr (fun h ↦ (h (Or.inl rfl)).elim),
        ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim),
        ite_eq_right_iff.mpr (fun h ↦ (hα h).elim), hdiag γ]
      ring
    · by_cases h2 : γ = α₂
      · subst h2
        rw [ite_eq_left_iff.mpr (fun h ↦ (h (Or.inr rfl)).elim),
          ite_eq_right_iff.mpr (fun h ↦ (h1 h).elim),
          ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim), hdiag γ]
        ring
      · rw [ite_eq_right_iff.mpr (fun h ↦ (h.elim h1 h2).elim),
          ite_eq_right_iff.mpr (fun h ↦ (h1 h).elim),
          ite_eq_right_iff.mpr (fun h ↦ (h2 h).elim)]
        ring
  rw [hcard, Finset.sum_congr rfl (fun γ _ ↦ hdiff γ), Finset.sum_sub_distrib,
    Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq']
  simp only [Finset.mem_univ, ↓reduceIte]
  have hexp : ∑ γ : ZMod p, (1 + e₁ * L α₁ γ) * (1 + e₂ * L α₂ γ) =
      (p : ℤ) + e₁ * (∑ γ : ZMod p, L α₁ γ) + e₂ * (∑ γ : ZMod p, L α₂ γ) +
        (e₁ * e₂) * (∑ γ : ZMod p, L α₁ γ * L α₂ γ) := by
    have hpt : ∀ γ : ZMod p, (1 + e₁ * L α₁ γ) * (1 + e₂ * L α₂ γ) =
        1 + e₁ * L α₁ γ + e₂ * L α₂ γ + (e₁ * e₂) * (L α₁ γ * L α₂ γ) := fun γ ↦ by ring
    simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, ZMod.card,
      nsmul_eq_mul, mul_one, ← Finset.mul_sum]
  rw [hexp]
  have hz1 : ∑ γ : ZMod p, L α₁ γ = 0 := sum_legendreSym_sub_eq_zero hp α₁
  have hz2 : ∑ γ : ZMod p, L α₂ γ = 0 := sum_legendreSym_sub_eq_zero hp α₂
  have hcorr : ∑ γ : ZMod p, L α₁ γ * L α₂ γ = -1 := sum_legendreSym_sub_mul_sub hp hα
  rw [hz1, hz2, hcorr]
  change (p : ℤ) + e₁ * 0 + e₂ * 0 + e₁ * e₂ * (-1) - (1 + e₂ * L α₂ α₁) -
      (1 + e₁ * L α₁ α₂) =
    (p : ℤ) - 2 - e₁ * L α₁ α₂ - e₂ * L α₂ α₁ - e₁ * e₂
  ring

private lemma legendreSym_neg_sub_of_mod_four (hp : p ≠ 2) (a b : ZMod p) :
    legendreSym p ((b - a : ZMod p).val : ℤ) =
      χ₄ p * legendreSym p ((a - b : ZMod p).val : ℤ) := by
  rw [legendreSym_sub_val_eq_quadraticChar, legendreSym_sub_val_eq_quadraticChar,
    show b - a = (-1 : ZMod p) * (a - b) by ring, map_mul]
  have hchar : ringChar (ZMod p) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; exact hp
  rw [_root_.quadraticChar_neg_one hchar, ZMod.card]

/-- Table 1 (`p ≡ 1 (mod 4)`): exact intersection sizes `4 * |A_{e₁, e₂}|` for `α₁ ≠ α₂` and
`e₁, e₂ ∈ {1, -1}`. -/
theorem four_mul_card_quadResTranslatePairs_mod_four_eq_one (hp4 : p % 4 = 1)
    {α₁ α₂ : ZMod p} (hα : α₁ ≠ α₂) {e₁ e₂ : ℤ} (he₁ : e₁ = 1 ∨ e₁ = -1)
    (he₂ : e₂ = 1 ∨ e₂ = -1) :
    4 * ((quadResTranslatePairs p α₁ α₂ e₁ e₂).card : ℤ) =
      if legendreSym p ((α₁ - α₂ : ZMod p).val : ℤ) = 1 ∧ e₁ = 1 ∧ e₂ = 1 then (p : ℤ) - 5
      else if legendreSym p ((α₁ - α₂ : ZMod p).val : ℤ) = -1 ∧ e₁ = -1 ∧ e₂ = -1 then
        (p : ℤ) - 5
      else (p : ℤ) - 1 := by
  have hp2 : p ≠ 2 := by omega
  have hχ : χ₄ p = 1 := χ₄_nat_one_mod_four hp4
  have hsym : legendreSym p ((α₂ - α₁ : ZMod p).val : ℤ) =
      legendreSym p ((α₁ - α₂ : ZMod p).val : ℤ) := by
    rw [legendreSym_neg_sub_of_mod_four hp2 α₁ α₂, hχ, one_mul]
  have hnz : (((α₁ - α₂ : ZMod p).val : ℤ) : ZMod p) ≠ 0 := by
    simpa [sub_eq_zero] using hα
  rw [four_mul_card_quadResTranslatePairs hp2 hα he₁ he₂, hsym]
  rcases legendreSym.eq_one_or_neg_one p hnz with hL | hL <;>
    rcases he₁ with rfl | rfl <;> rcases he₂ with rfl | rfl <;>
    rw [hL] <;> simp <;> ring

/-- Table 1 (`p ≡ 3 (mod 4)`, repaired from the swapped `|A_{1, -1}|` / `|A_{-1, 1}|` rows):
exact intersection sizes `4 * |A_{e₁, e₂}|` for `α₁ ≠ α₂` and `e₁, e₂ ∈ {1, -1}`. -/
theorem four_mul_card_quadResTranslatePairs_mod_four_eq_three (hp4 : p % 4 = 3)
    {α₁ α₂ : ZMod p} (hα : α₁ ≠ α₂) {e₁ e₂ : ℤ} (he₁ : e₁ = 1 ∨ e₁ = -1)
    (he₂ : e₂ = 1 ∨ e₂ = -1) :
    4 * ((quadResTranslatePairs p α₁ α₂ e₁ e₂).card : ℤ) =
      if legendreSym p ((α₁ - α₂ : ZMod p).val : ℤ) = 1 ∧ e₁ = -1 ∧ e₂ = 1 then (p : ℤ) + 1
      else if legendreSym p ((α₁ - α₂ : ZMod p).val : ℤ) = -1 ∧ e₁ = 1 ∧ e₂ = -1 then
        (p : ℤ) + 1
      else (p : ℤ) - 3 := by
  have hp2 : p ≠ 2 := by omega
  have hχ : χ₄ p = -1 := χ₄_nat_three_mod_four hp4
  have hsym : legendreSym p ((α₂ - α₁ : ZMod p).val : ℤ) =
      -legendreSym p ((α₁ - α₂ : ZMod p).val : ℤ) := by
    rw [legendreSym_neg_sub_of_mod_four hp2 α₁ α₂, hχ, neg_one_mul]
  have hnz : (((α₁ - α₂ : ZMod p).val : ℤ) : ZMod p) ≠ 0 := by
    simpa [sub_eq_zero] using hα
  rw [four_mul_card_quadResTranslatePairs hp2 hα he₁ he₂, hsym]
  rcases legendreSym.eq_one_or_neg_one p hnz with hL | hL <;>
    rcases he₁ with rfl | rfl <;> rcases he₂ with rfl | rfl <;>
    rw [hL] <;> simp <;> ring

end TranslatePairsTable

section TwoPointAndHalfSum

variable {p : ℕ} [Fact p.Prime]

private lemma two_mul_abs_add_eq_sq_add_ite {x y : ℤ} (hx : x = 1 ∨ x = -1 ∨ x = 0)
    (hy : y = 1 ∨ y = -1 ∨ y = 0) :
    2 * |x + y| = (x + y) ^ 2 + (if x = 0 ∨ y = 0 then 1 else 0) -
      (if x = 0 ∧ y = 0 then 1 else 0) := by
  rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;> norm_num

private lemma two_mul_abs_sub_eq_sq_add_ite {x y : ℤ} (hx : x = 1 ∨ x = -1 ∨ x = 0)
    (hy : y = 1 ∨ y = -1 ∨ y = 0) :
    2 * |x - y| = (x - y) ^ 2 + (if x = 0 ∨ y = 0 then 1 else 0) -
      (if x = 0 ∧ y = 0 then 1 else 0) := by
  rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;> norm_num

private lemma legendreSym_trichotomy (a : ZMod p) :
    legendreSym p (a.val : ℤ) = 1 ∨ legendreSym p (a.val : ℤ) = -1 ∨
      legendreSym p (a.val : ℤ) = 0 := by
  by_cases ha : ((a.val : ℤ) : ZMod p) = 0
  · right; right; exact (legendreSym.eq_zero_iff p _).mpr ha
  · rcases legendreSym.eq_one_or_neg_one p ha with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)

private lemma two_mul_abs_sum_pair_le {f g : ZMod p → ℤ}
    (hf0 : ∑ α : ZMod p, f α = 0) (hg0 : ∑ α : ZMod p, g α = 0) {B : ℤ}
    (habs : ∑ α : ZMod p, |f α + g α| ≤ B) (A : Finset (ZMod p)) :
    2 * |∑ α ∈ A, f α + ∑ α ∈ A, g α| ≤ B := by
  have hsum : ∑ α ∈ A, (f α + g α) + ∑ α ∈ Aᶜ, (f α + g α) = 0 := by
    rw [Finset.sum_add_sum_compl]
    simp_rw [Finset.sum_add_distrib, hf0, hg0, add_zero]
  have hcomp : |∑ α ∈ A, (f α + g α)| = |∑ α ∈ Aᶜ, (f α + g α)| := by
    rw [eq_neg_of_add_eq_zero_left hsum, abs_neg]
  calc
    2 * |∑ α ∈ A, f α + ∑ α ∈ A, g α|
      = 2 * |∑ α ∈ A, (f α + g α)| := by rw [Finset.sum_add_distrib]
    _ = |∑ α ∈ A, (f α + g α)| + |∑ α ∈ Aᶜ, (f α + g α)| := by rw [hcomp, two_mul]
    _ ≤ ∑ α ∈ A, |f α + g α| + ∑ α ∈ Aᶜ, |f α + g α| :=
        add_le_add (Finset.abs_sum_le_sum_abs _ _) (Finset.abs_sum_le_sum_abs _ _)
    _ = ∑ α : ZMod p, |f α + g α| := Finset.sum_add_sum_compl _ _
    _ ≤ B := habs

private lemma sum_legendreSym_sub_left_eq_zero (hp : p ≠ 2) (γ : ZMod p) :
    ∑ α : ZMod p, legendreSym p ((α - γ : ZMod p).val : ℤ) = 0 := by
  have hchar : ringChar (ZMod p) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; exact hp
  simp_rw [legendreSym_sub_val_eq_quadraticChar]
  have hcomp : ∑ α : ZMod p, quadraticChar (ZMod p) (α - γ) =
      ∑ u : ZMod p, quadraticChar (ZMod p) u :=
    Equiv.sum_comp (Equiv.subRight γ) (fun u : ZMod p ↦ quadraticChar (ZMod p) u)
  rw [hcomp]
  exact quadraticChar_sum_zero hchar

private lemma sum_legendreSym_sub_left_sq (γ : ZMod p) :
    ∑ α : ZMod p, legendreSym p ((α - γ : ZMod p).val : ℤ) ^ 2 = (p : ℤ) - 1 := by
  have hcomp : ∑ α : ZMod p, legendreSym p ((α - γ : ZMod p).val : ℤ) ^ 2 =
      ∑ u : ZMod p, legendreSym p ((0 - u : ZMod p).val : ℤ) ^ 2 := by
    rw [← Equiv.sum_comp (Equiv.subRight γ)
      (fun u : ZMod p ↦ legendreSym p ((0 - u : ZMod p).val : ℤ) ^ 2)]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    simp_rw [Equiv.subRight_apply, legendreSym_sub_val_eq_quadraticChar, zero_sub,
      show -(α - γ) = (-1 : ZMod p) * (α - γ) by ring, map_mul, mul_pow,
      quadraticChar_sq_one (neg_ne_zero.mpr (one_ne_zero : (1 : ZMod p) ≠ 0)), one_mul]
  rw [hcomp]
  exact sum_legendreSym_sub_sq (0 : ZMod p)

private lemma sum_legendreSym_sub_left_mul (hp : p ≠ 2) {γ₁ γ₂ : ZMod p} (hγ : γ₁ ≠ γ₂) :
    ∑ α : ZMod p,
        legendreSym p ((α - γ₁ : ZMod p).val : ℤ) * legendreSym p ((α - γ₂ : ZMod p).val : ℤ) =
      -1 := by
  have hχsq : χ₄ p * χ₄ p = 1 := by
    have hodd : p % 2 = 1 := (Nat.Prime.eq_two_or_odd Fact.out).resolve_left hp
    rw [χ₄_nat_eq_if_mod_four, ite_eq_right_iff.mpr (by omega)]
    split_ifs <;> norm_num
  have hterm : ∀ α : ZMod p,
      legendreSym p ((α - γ₁ : ZMod p).val : ℤ) * legendreSym p ((α - γ₂ : ZMod p).val : ℤ) =
        legendreSym p ((γ₁ - α : ZMod p).val : ℤ) *
          legendreSym p ((γ₂ - α : ZMod p).val : ℤ) := fun α ↦ by
    rw [legendreSym_neg_sub_of_mod_four hp γ₁ α, legendreSym_neg_sub_of_mod_four hp γ₂ α]
    calc
      (χ₄ p * legendreSym p ((γ₁ - α : ZMod p).val : ℤ)) *
          (χ₄ p * legendreSym p ((γ₂ - α : ZMod p).val : ℤ))
        = (χ₄ p * χ₄ p) * (legendreSym p ((γ₁ - α : ZMod p).val : ℤ) *
            legendreSym p ((γ₂ - α : ZMod p).val : ℤ)) := by ring
      _ = legendreSym p ((γ₁ - α : ZMod p).val : ℤ) *
            legendreSym p ((γ₂ - α : ZMod p).val : ℤ) := by rw [hχsq, one_mul]
  simp_rw [hterm]
  exact sum_legendreSym_sub_mul_sub hp hγ

private lemma sum_ite_two_points (γ₁ γ₂ : ZMod p) :
    ∑ α : ZMod p, (if α = γ₁ ∨ α = γ₂ then (1 : ℤ) else 0) =
      if γ₁ = γ₂ then 1 else 2 := by
  classical
  have _ := γ₁
  split_ifs with hEq
  · subst hEq
    simp only [or_self, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  · have hpt : ∀ α : ZMod p, (if α = γ₁ ∨ α = γ₂ then (1 : ℤ) else 0) =
        (if α = γ₁ then 1 else 0) + (if α = γ₂ then 1 else 0) := fun α ↦ by
      by_cases h1 : α = γ₁
      · subst h1; simp [hEq]
      · by_cases h2 : α = γ₂
        · subst h2; simp [h1]
        · simp [h1, h2]
    simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    norm_num

/-- Sharp two-point additive bound (`p ≠ 2`, `γ₁ ≠ γ₂`):
`2 * |∑ α ∈ A, (α - γ₁ | p) + ∑ α ∈ A, (α - γ₂ | p)| ≤ p - 1`. -/
theorem two_mul_abs_sum_legendreSym_add_le (hp : p ≠ 2) (A : Finset (ZMod p))
    {γ₁ γ₂ : ZMod p} (hγ : γ₁ ≠ γ₂) :
    2 * |∑ α ∈ A, legendreSym p ((α - γ₁ : ZMod p).val : ℤ) +
        ∑ α ∈ A, legendreSym p ((α - γ₂ : ZMod p).val : ℤ)| ≤ (p : ℤ) - 1 := by
  let f : ZMod p → ℤ := fun α ↦ legendreSym p ((α - γ₁ : ZMod p).val : ℤ)
  let g : ZMod p → ℤ := fun α ↦ legendreSym p ((α - γ₂ : ZMod p).val : ℤ)
  have h2abs : ∑ α : ZMod p, 2 * |f α + g α| ≤ 2 * ((p : ℤ) - 1) := by
    have hpt : ∀ α : ZMod p, 2 * |f α + g α| ≤
        (f α + g α) ^ 2 + (if α = γ₁ ∨ α = γ₂ then (1 : ℤ) else 0) := fun α ↦ by
      rw [two_mul_abs_add_eq_sq_add_ite (legendreSym_trichotomy _) (legendreSym_trichotomy _)]
      have h01 : f α = 0 ↔ α = γ₁ := by
        change legendreSym p ((α - γ₁ : ZMod p).val : ℤ) = 0 ↔ α = γ₁
        rw [legendreSym_sub_val_eq_quadraticChar, quadraticChar_eq_zero_iff, sub_eq_zero]
      have h02 : g α = 0 ↔ α = γ₂ := by
        change legendreSym p ((α - γ₂ : ZMod p).val : ℤ) = 0 ↔ α = γ₂
        rw [legendreSym_sub_val_eq_quadraticChar, quadraticChar_eq_zero_iff, sub_eq_zero]
      simp only [f, g] at h01 h02 ⊢
      simp only [h01, h02]
      split_ifs <;> linarith
    have hsq : ∑ α : ZMod p, (f α + g α) ^ 2 = 2 * (p : ℤ) - 4 := by
      have hexp : ∀ α : ZMod p, (f α + g α) ^ 2 = f α ^ 2 + 2 * (f α * g α) + g α ^ 2 :=
        fun α ↦ by ring
      simp_rw [hexp, Finset.sum_add_distrib, ← Finset.mul_sum]
      rw [sum_legendreSym_sub_left_sq γ₁, sum_legendreSym_sub_left_sq γ₂,
        sum_legendreSym_sub_left_mul hp hγ]
      ring
    calc
      ∑ α : ZMod p, 2 * |f α + g α|
        ≤ ∑ α : ZMod p, ((f α + g α) ^ 2 + if α = γ₁ ∨ α = γ₂ then (1 : ℤ) else 0) :=
            Finset.sum_le_sum fun α _ ↦ hpt α
      _ = ∑ α : ZMod p, (f α + g α) ^ 2 +
            ∑ α : ZMod p, (if α = γ₁ ∨ α = γ₂ then (1 : ℤ) else 0) :=
            Finset.sum_add_distrib
      _ = 2 * (p : ℤ) - 4 + 2 := by
            rw [hsq, sum_ite_two_points γ₁ γ₂, ite_eq_right_iff.mpr (fun h ↦ (hγ h).elim)]
      _ = 2 * ((p : ℤ) - 1) := by ring
  rw [← Finset.mul_sum] at h2abs
  have habs : ∑ α : ZMod p, |f α + g α| ≤ (p : ℤ) - 1 := by linarith
  exact two_mul_abs_sum_pair_le (sum_legendreSym_sub_left_eq_zero hp γ₁)
    (sum_legendreSym_sub_left_eq_zero hp γ₂) habs A

/-- Sharp two-point difference bound (`p ≠ 2`, `γ₁ ≠ γ₂`):
`2 * |∑ α ∈ A, (α - γ₁ | p) - ∑ α ∈ A, (α - γ₂ | p)| ≤ p + 1`. -/
theorem two_mul_abs_sum_legendreSym_sub_le (hp : p ≠ 2) (A : Finset (ZMod p))
    {γ₁ γ₂ : ZMod p} (hγ : γ₁ ≠ γ₂) :
    2 * |∑ α ∈ A, legendreSym p ((α - γ₁ : ZMod p).val : ℤ) -
        ∑ α ∈ A, legendreSym p ((α - γ₂ : ZMod p).val : ℤ)| ≤ (p : ℤ) + 1 := by
  let f : ZMod p → ℤ := fun α ↦ legendreSym p ((α - γ₁ : ZMod p).val : ℤ)
  let g : ZMod p → ℤ := fun α ↦ legendreSym p ((α - γ₂ : ZMod p).val : ℤ)
  have h2abs : ∑ α : ZMod p, 2 * |f α + -g α| ≤ 2 * ((p : ℤ) + 1) := by
    have hpt : ∀ α : ZMod p, 2 * |f α + -g α| ≤
        (f α - g α) ^ 2 + (if α = γ₁ ∨ α = γ₂ then (1 : ℤ) else 0) := fun α ↦ by
      rw [← sub_eq_add_neg,
        two_mul_abs_sub_eq_sq_add_ite (legendreSym_trichotomy _) (legendreSym_trichotomy _)]
      have h01 : f α = 0 ↔ α = γ₁ := by
        change legendreSym p ((α - γ₁ : ZMod p).val : ℤ) = 0 ↔ α = γ₁
        rw [legendreSym_sub_val_eq_quadraticChar, quadraticChar_eq_zero_iff, sub_eq_zero]
      have h02 : g α = 0 ↔ α = γ₂ := by
        change legendreSym p ((α - γ₂ : ZMod p).val : ℤ) = 0 ↔ α = γ₂
        rw [legendreSym_sub_val_eq_quadraticChar, quadraticChar_eq_zero_iff, sub_eq_zero]
      simp only [f, g] at h01 h02 ⊢
      simp only [h01, h02]
      split_ifs <;> linarith
    have hsq : ∑ α : ZMod p, (f α - g α) ^ 2 = 2 * (p : ℤ) := by
      have hexp : ∀ α : ZMod p, (f α - g α) ^ 2 = f α ^ 2 - 2 * (f α * g α) + g α ^ 2 :=
        fun α ↦ by ring
      simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
      rw [sum_legendreSym_sub_left_sq γ₁, sum_legendreSym_sub_left_sq γ₂,
        sum_legendreSym_sub_left_mul hp hγ]
      ring
    calc
      ∑ α : ZMod p, 2 * |f α + -g α|
        ≤ ∑ α : ZMod p, ((f α - g α) ^ 2 + if α = γ₁ ∨ α = γ₂ then (1 : ℤ) else 0) :=
            Finset.sum_le_sum fun α _ ↦ hpt α
      _ = ∑ α : ZMod p, (f α - g α) ^ 2 +
            ∑ α : ZMod p, (if α = γ₁ ∨ α = γ₂ then (1 : ℤ) else 0) :=
            Finset.sum_add_distrib
      _ = 2 * (p : ℤ) + 2 := by
            rw [hsq, sum_ite_two_points γ₁ γ₂, ite_eq_right_iff.mpr (fun h ↦ (hγ h).elim)]
      _ = 2 * ((p : ℤ) + 1) := by ring
  rw [← Finset.mul_sum] at h2abs
  have habs : ∑ α : ZMod p, |f α + -g α| ≤ (p : ℤ) + 1 := by linarith
  have hg0 : ∑ α : ZMod p, (-g α) = 0 := by
    rw [Finset.sum_neg_distrib, sum_legendreSym_sub_left_eq_zero hp γ₂, neg_zero]
  have hres := two_mul_abs_sum_pair_le (sum_legendreSym_sub_left_eq_zero hp γ₁) hg0 habs A
  simpa only [Finset.sum_neg_distrib, ← sub_eq_add_neg] using hres

private lemma abs_chi4_eq_one (hp : p ≠ 2) : |χ₄ p| = 1 := by
  have hodd : p % 2 = 1 := (Nat.Prime.eq_two_or_odd Fact.out).resolve_left hp
  rw [χ₄_nat_eq_if_mod_four, ite_eq_right_iff.mpr (by omega)]
  split_ifs <;> norm_num

/-- Dual two-point additive bound (`p ≠ 2`, `β₁ ≠ β₂`):
`2 * |∑ γ ∈ Γ, (β₁ - γ | p) + ∑ γ ∈ Γ, (β₂ - γ | p)| ≤ p - 1`. -/
theorem two_mul_abs_sum_gamma_legendreSym_add_le (hp : p ≠ 2) (Γ : Finset (ZMod p))
    {β₁ β₂ : ZMod p} (hβ : β₁ ≠ β₂) :
    2 * |∑ γ ∈ Γ, legendreSym p ((β₁ - γ : ZMod p).val : ℤ) +
        ∑ γ ∈ Γ, legendreSym p ((β₂ - γ : ZMod p).val : ℤ)| ≤ (p : ℤ) - 1 := by
  have hfac : ∑ γ ∈ Γ, legendreSym p ((β₁ - γ : ZMod p).val : ℤ) +
      ∑ γ ∈ Γ, legendreSym p ((β₂ - γ : ZMod p).val : ℤ) =
      χ₄ p * (∑ γ ∈ Γ, legendreSym p ((γ - β₁ : ZMod p).val : ℤ) +
        ∑ γ ∈ Γ, legendreSym p ((γ - β₂ : ZMod p).val : ℤ)) := by
    have h1 : ∑ γ ∈ Γ, legendreSym p ((β₁ - γ : ZMod p).val : ℤ) =
        χ₄ p * ∑ γ ∈ Γ, legendreSym p ((γ - β₁ : ZMod p).val : ℤ) := by
      simp_rw [legendreSym_neg_sub_of_mod_four hp _ β₁, ← Finset.mul_sum]
    have h2 : ∑ γ ∈ Γ, legendreSym p ((β₂ - γ : ZMod p).val : ℤ) =
        χ₄ p * ∑ γ ∈ Γ, legendreSym p ((γ - β₂ : ZMod p).val : ℤ) := by
      simp_rw [legendreSym_neg_sub_of_mod_four hp _ β₂, ← Finset.mul_sum]
    rw [h1, h2, ← mul_add]
  rw [hfac, abs_mul, abs_chi4_eq_one hp, one_mul]
  exact two_mul_abs_sum_legendreSym_add_le hp Γ hβ

/-- Dual two-point difference bound (`p ≠ 2`, `β₁ ≠ β₂`):
`2 * |∑ γ ∈ Γ, (β₁ - γ | p) - ∑ γ ∈ Γ, (β₂ - γ | p)| ≤ p + 1`. -/
theorem two_mul_abs_sum_gamma_legendreSym_sub_le (hp : p ≠ 2) (Γ : Finset (ZMod p))
    {β₁ β₂ : ZMod p} (hβ : β₁ ≠ β₂) :
    2 * |∑ γ ∈ Γ, legendreSym p ((β₁ - γ : ZMod p).val : ℤ) -
        ∑ γ ∈ Γ, legendreSym p ((β₂ - γ : ZMod p).val : ℤ)| ≤ (p : ℤ) + 1 := by
  have hfac : ∑ γ ∈ Γ, legendreSym p ((β₁ - γ : ZMod p).val : ℤ) -
      ∑ γ ∈ Γ, legendreSym p ((β₂ - γ : ZMod p).val : ℤ) =
      χ₄ p * (∑ γ ∈ Γ, legendreSym p ((γ - β₁ : ZMod p).val : ℤ) -
        ∑ γ ∈ Γ, legendreSym p ((γ - β₂ : ZMod p).val : ℤ)) := by
    have h1 : ∑ γ ∈ Γ, legendreSym p ((β₁ - γ : ZMod p).val : ℤ) =
        χ₄ p * ∑ γ ∈ Γ, legendreSym p ((γ - β₁ : ZMod p).val : ℤ) := by
      simp_rw [legendreSym_neg_sub_of_mod_four hp _ β₁, ← Finset.mul_sum]
    have h2 : ∑ γ ∈ Γ, legendreSym p ((β₂ - γ : ZMod p).val : ℤ) =
        χ₄ p * ∑ γ ∈ Γ, legendreSym p ((γ - β₂ : ZMod p).val : ℤ) := by
      simp_rw [legendreSym_neg_sub_of_mod_four hp _ β₂, ← Finset.mul_sum]
    rw [h1, h2, ← mul_sub]
  rw [hfac, abs_mul, abs_chi4_eq_one hp, one_mul]
  exact two_mul_abs_sum_legendreSym_sub_le hp Γ hβ

/-- Uniqueness of an element attaining `4 * ∑ α ∈ A, (α - γ | p) > p - 1` (`p ≠ 2`). -/
theorem eq_of_four_mul_sum_legendreSym_gt (hp : p ≠ 2) (A : Finset (ZMod p))
    {γ₁ γ₂ : ZMod p}
    (h₁ : (p : ℤ) - 1 < 4 * ∑ α ∈ A, legendreSym p ((α - γ₁ : ZMod p).val : ℤ))
    (h₂ : (p : ℤ) - 1 < 4 * ∑ α ∈ A, legendreSym p ((α - γ₂ : ZMod p).val : ℤ)) :
    γ₁ = γ₂ := by
  by_contra hne
  have hbound := two_mul_abs_sum_legendreSym_add_le hp A hne
  have hle := le_abs_self (∑ α ∈ A, legendreSym p ((α - γ₁ : ZMod p).val : ℤ) +
    ∑ α ∈ A, legendreSym p ((α - γ₂ : ZMod p).val : ℤ))
  linarith

/-- Uniqueness of an element attaining `4 * ∑ α ∈ A, (α - γ | p) < -(p - 1)` (`p ≠ 2`). -/
theorem eq_of_four_mul_sum_legendreSym_lt_neg (hp : p ≠ 2) (A : Finset (ZMod p))
    {γ₁ γ₂ : ZMod p}
    (h₁ : 4 * ∑ α ∈ A, legendreSym p ((α - γ₁ : ZMod p).val : ℤ) < -((p : ℤ) - 1))
    (h₂ : 4 * ∑ α ∈ A, legendreSym p ((α - γ₂ : ZMod p).val : ℤ) < -((p : ℤ) - 1)) :
    γ₁ = γ₂ := by
  by_contra hne
  have hbound := two_mul_abs_sum_legendreSym_add_le hp A hne
  have hle := neg_le_abs (∑ α ∈ A, legendreSym p ((α - γ₁ : ZMod p).val : ℤ) +
    ∑ α ∈ A, legendreSym p ((α - γ₂ : ZMod p).val : ℤ))
  linarith

private lemma card_filter_legendreSym_sub_eq_aux (hp : p ≠ 2) (β : ZMod p) :
    (Finset.univ.filter fun γ : ZMod p ↦
        legendreSym p ((β - γ : ZMod p).val : ℤ) = 1).card = (p - 1) / 2 ∧
      (Finset.univ.filter fun γ : ZMod p ↦
        legendreSym p ((β - γ : ZMod p).val : ℤ) = -1).card = (p - 1) / 2 := by
  have hodd : p % 2 = 1 := (Nat.Prime.eq_two_or_odd Fact.out).resolve_left hp
  let S₁ := Finset.univ.filter fun γ : ZMod p ↦ legendreSym p ((β - γ : ZMod p).val : ℤ) = 1
  let S₂ := Finset.univ.filter fun γ : ZMod p ↦ legendreSym p ((β - γ : ZMod p).val : ℤ) = -1
  have hdisj : Disjoint S₁ S₂ := by
    rw [Finset.disjoint_left]
    intro γ hγ1 hγ2
    have e1 := (Finset.mem_filter.mp hγ1).2
    have e2 := (Finset.mem_filter.mp hγ2).2
    omega
  have hunion : S₁ ∪ S₂ = Finset.univ.erase β := by
    ext γ
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_erase, ne_eq, S₁, S₂]
    constructor
    · rintro (h | h) <;> refine ⟨?_, trivial⟩ <;> rintro rfl <;> simp at h
    · rintro ⟨hγ, _⟩
      have hnz : (((β - γ : ZMod p).val : ℤ) : ZMod p) ≠ 0 := by
        simpa [sub_eq_zero] using Ne.symm hγ
      exact legendreSym.eq_one_or_neg_one p hnz
  have hsum_card : S₁.card + S₂.card = p - 1 := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion,
      Finset.card_erase_of_mem (Finset.mem_univ β), Finset.card_univ, ZMod.card]
  have hzero : ∑ γ : ZMod p, legendreSym p ((β - γ : ZMod p).val : ℤ) = 0 :=
    sum_legendreSym_sub_eq_zero hp β
  have hsplit : ∑ γ : ZMod p, legendreSym p ((β - γ : ZMod p).val : ℤ) =
      (S₁.card : ℤ) - (S₂.card : ℤ) := by
    have hpt : ∀ γ : ZMod p, legendreSym p ((β - γ : ZMod p).val : ℤ) =
        (if γ ∈ S₁ then (1 : ℤ) else 0) + (if γ ∈ S₂ then (-1 : ℤ) else 0) := fun γ ↦ by
      by_cases h1 : γ ∈ S₁
      · have h2 : γ ∉ S₂ := Finset.disjoint_left.mp hdisj h1
        rw [ite_eq_left_iff.mpr (fun h ↦ (h h1).elim), ite_eq_right_iff.mpr (fun h ↦ (h2 h).elim),
          add_zero]
        exact (Finset.mem_filter.mp h1).2
      · by_cases h2 : γ ∈ S₂
        · rw [ite_eq_right_iff.mpr (fun h ↦ (h1 h).elim),
            ite_eq_left_iff.mpr (fun h ↦ (h h2).elim), zero_add]
          exact (Finset.mem_filter.mp h2).2
        · rw [ite_eq_right_iff.mpr (fun h ↦ (h1 h).elim),
            ite_eq_right_iff.mpr (fun h ↦ (h2 h).elim), add_zero]
          have hmem : γ ∉ S₁ ∪ S₂ := by simp [h1, h2]
          rw [hunion, Finset.mem_erase] at hmem
          push Not at hmem
          have hγβ : γ = β := by
            by_contra hne
            exact absurd (Finset.mem_univ γ) (hmem hne)
          subst hγβ
          simp
    simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.univ_inter,
      Finset.sum_const, nsmul_eq_mul, mul_one, mul_neg_one]
    ring
  rw [hsplit] at hzero
  have hEq : S₁.card = S₂.card := by omega
  have hp1 : 1 ≤ p := (Fact.out : p.Prime).pos
  have h2sum : 2 * S₁.card = p - 1 := by omega
  have h2div : S₁.card = (p - 1) / 2 := by omega
  exact ⟨h2div, hEq.symm.trans h2div⟩

/-- Half-sum cardinality (`p ≠ 2`): `{γ | (β - γ | p) = -1}` has cardinality `(p - 1) / 2`. -/
theorem card_filter_legendreSym_sub_eq_neg_one (hp : p ≠ 2) (β : ZMod p) :
    (Finset.univ.filter fun γ : ZMod p ↦
        legendreSym p ((β - γ : ZMod p).val : ℤ) = -1).card = (p - 1) / 2 :=
  (card_filter_legendreSym_sub_eq_aux hp β).2

/-- Half-sum cardinality (`p ≠ 2`): `{γ | (β - γ | p) = 1}` has cardinality `(p - 1) / 2`. -/
theorem card_filter_legendreSym_sub_eq_one (hp : p ≠ 2) (β : ZMod p) :
    (Finset.univ.filter fun γ : ZMod p ↦
        legendreSym p ((β - γ : ZMod p).val : ℤ) = 1).card = (p - 1) / 2 :=
  (card_filter_legendreSym_sub_eq_aux hp β).1

/-- Exact identity for the half-sum over `Γ⁻ = {γ | (β - γ | p) = -1}` (`p ≠ 2`, `α ≠ β`):
`2 * ∑ γ ∈ Γ⁻, (α - γ | p) = 1 - (α - β | p)`. -/
theorem two_mul_sum_filter_neg_one_legendreSym_sub (hp : p ≠ 2) {α β : ZMod p}
    (hαβ : α ≠ β) :
    2 * ∑ γ ∈ Finset.univ.filter (fun γ : ZMod p ↦
          legendreSym p ((β - γ : ZMod p).val : ℤ) = -1),
        legendreSym p ((α - γ : ZMod p).val : ℤ) =
      1 - legendreSym p ((α - β : ZMod p).val : ℤ) := by
  let Γ := Finset.univ.filter fun γ : ZMod p ↦
    legendreSym p ((β - γ : ZMod p).val : ℤ) = -1
  have hpt : ∀ γ : ZMod p,
      (if γ ∈ Γ then (2 : ℤ) * legendreSym p ((α - γ : ZMod p).val : ℤ) else 0) =
        (1 - legendreSym p ((β - γ : ZMod p).val : ℤ)) *
          legendreSym p ((α - γ : ZMod p).val : ℤ) -
          (if γ = β then legendreSym p ((α - β : ZMod p).val : ℤ) else 0) := fun γ ↦ by
    by_cases hγ : γ = β
    · subst hγ
      have hnotin : γ ∉ Γ := by simp [Γ]
      simp [hnotin]
    · have hnz : (((β - γ : ZMod p).val : ℤ) : ZMod p) ≠ 0 := by
        simpa [sub_eq_zero] using Ne.symm hγ
      rcases legendreSym.eq_one_or_neg_one p hnz with hL | hL
      · have hnotin : γ ∉ Γ := by
          simp only [Γ, Finset.mem_filter, Finset.mem_univ, true_and]
          rw [hL]
          norm_num
        rw [ite_eq_right_iff.mpr (fun h ↦ (hnotin h).elim),
          ite_eq_right_iff.mpr (fun h ↦ (hγ h).elim), hL]
        ring
      · have hin : γ ∈ Γ := by
          simp only [Γ, Finset.mem_filter, Finset.mem_univ, true_and]
          exact hL
        rw [ite_eq_left_iff.mpr (fun h ↦ (h hin).elim),
          ite_eq_right_iff.mpr (fun h ↦ (hγ h).elim), hL]
        ring
  have hsum : 2 * ∑ γ ∈ Γ, legendreSym p ((α - γ : ZMod p).val : ℤ) =
      ∑ γ : ZMod p,
        ((1 - legendreSym p ((β - γ : ZMod p).val : ℤ)) *
          legendreSym p ((α - γ : ZMod p).val : ℤ) -
          (if γ = β then legendreSym p ((α - β : ZMod p).val : ℤ) else 0)) := by
    have hite : 2 * ∑ γ ∈ Γ, legendreSym p ((α - γ : ZMod p).val : ℤ) =
        ∑ γ : ZMod p, if γ ∈ Γ then (2 : ℤ) * legendreSym p ((α - γ : ZMod p).val : ℤ) else 0 := by
      rw [Finset.mul_sum, Finset.sum_ite_mem, Finset.univ_inter]
    rw [hite]
    exact Finset.sum_congr rfl fun γ _ ↦ hpt γ
  rw [hsum, Finset.sum_sub_distrib, Finset.sum_ite_eq']
  simp only [Finset.mem_univ, ↓reduceIte]
  have hmain : ∑ γ : ZMod p, (1 - legendreSym p ((β - γ : ZMod p).val : ℤ)) *
        legendreSym p ((α - γ : ZMod p).val : ℤ) = 1 := by
    have hmul : ∀ γ : ZMod p,
        (1 - legendreSym p ((β - γ : ZMod p).val : ℤ)) *
          legendreSym p ((α - γ : ZMod p).val : ℤ) =
          legendreSym p ((α - γ : ZMod p).val : ℤ) -
            legendreSym p ((β - γ : ZMod p).val : ℤ) *
              legendreSym p ((α - γ : ZMod p).val : ℤ) := fun γ ↦ by ring
    simp_rw [hmul, Finset.sum_sub_distrib, sum_legendreSym_sub_eq_zero hp α,
      sum_legendreSym_sub_mul_sub hp hαβ.symm]
    ring
  rw [hmain]

/-- Half-sum bound (`p ≠ 2`, `α ≠ β`):
`|∑ γ ∈ {γ | (β - γ | p) = -1}, (α - γ | p)| ≤ 1`. -/
theorem abs_sum_filter_neg_one_legendreSym_sub_le_one (hp : p ≠ 2) {α β : ZMod p}
    (hαβ : α ≠ β) :
    |∑ γ ∈ Finset.univ.filter (fun γ : ZMod p ↦
          legendreSym p ((β - γ : ZMod p).val : ℤ) = -1),
        legendreSym p ((α - γ : ZMod p).val : ℤ)| ≤ 1 := by
  have h2 := two_mul_sum_filter_neg_one_legendreSym_sub hp hαβ
  have htrich := legendreSym_trichotomy (α - β : ZMod p)
  have hle : 2 * ∑ γ ∈ Finset.univ.filter (fun γ : ZMod p ↦
        legendreSym p ((β - γ : ZMod p).val : ℤ) = -1),
      legendreSym p ((α - γ : ZMod p).val : ℤ) ≤ 2 ∧
    -2 ≤ 2 * ∑ γ ∈ Finset.univ.filter (fun γ : ZMod p ↦
        legendreSym p ((β - γ : ZMod p).val : ℤ) = -1),
      legendreSym p ((α - γ : ZMod p).val : ℤ) := by
    rcases htrich with h | h | h <;> rw [h] at h2 <;> constructor <;> omega
  rw [abs_le]
  constructor <;> omega

end TwoPointAndHalfSum

section Benchmarks

private lemma quadResTranslatePairs_zmod7_check1 :
    have : Fact (Nat.Prime 7) := ⟨by decide⟩
    (quadResTranslatePairs 7 1 0 1 1).card = 1 ∧
      (quadResTranslatePairs 7 1 0 1 (-1)).card = 1 ∧
      (quadResTranslatePairs 7 1 0 (-1) 1).card = 2 ∧
      (quadResTranslatePairs 7 1 0 (-1) (-1)).card = 1 := by
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  decide

private lemma quadResTranslatePairs_zmod7_check2 :
    have : Fact (Nat.Prime 7) := ⟨by decide⟩
    (quadResTranslatePairs 7 3 0 1 1).card = 1 ∧
      (quadResTranslatePairs 7 3 0 1 (-1)).card = 2 ∧
      (quadResTranslatePairs 7 3 0 (-1) 1).card = 1 ∧
      (quadResTranslatePairs 7 3 0 (-1) (-1)).card = 1 := by
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  decide

private lemma two_point_and_half_sum_zmod7_check1 :
    have : Fact (Nat.Prime 7) := ⟨by decide⟩
    ∑ γ ∈ Finset.univ.filter (fun γ : ZMod 7 ↦
        legendreSym 7 ((0 - γ : ZMod 7).val : ℤ) = -1),
      legendreSym 7 ((1 - γ : ZMod 7).val : ℤ) = 0 := by
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  decide

private lemma two_point_and_half_sum_zmod7_check2 :
    have : Fact (Nat.Prime 7) := ⟨by decide⟩
    ∑ γ ∈ Finset.univ.filter (fun γ : ZMod 7 ↦
        legendreSym 7 ((0 - γ : ZMod 7).val : ℤ) = -1),
      legendreSym 7 ((3 - γ : ZMod 7).val : ℤ) = 1 := by
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  decide

/-- Concrete benchmark on `ZMod 7` (`7 ≡ 3 (mod 4)`): verifies all four cells of repaired Table 1
for `(1 - 0 | 7) = 1` and `(3 - 0 | 7) = -1`, showing `|A_{1,-1}|` and `|A_{-1,1}|` have sizes `1`
and `2` (for `(1, 0)`) and `2` and `1` (for `(3, 0)`). -/
example :
    have : Fact (Nat.Prime 7) := ⟨by decide⟩
    (quadResTranslatePairs 7 1 0 1 1).card = 1 ∧
      (quadResTranslatePairs 7 1 0 1 (-1)).card = 1 ∧
      (quadResTranslatePairs 7 1 0 (-1) 1).card = 2 ∧
      (quadResTranslatePairs 7 1 0 (-1) (-1)).card = 1 ∧
      (quadResTranslatePairs 7 3 0 1 1).card = 1 ∧
      (quadResTranslatePairs 7 3 0 1 (-1)).card = 2 ∧
      (quadResTranslatePairs 7 3 0 (-1) 1).card = 1 ∧
      (quadResTranslatePairs 7 3 0 (-1) (-1)).card = 1 := by
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  exact ⟨quadResTranslatePairs_zmod7_check1.1, quadResTranslatePairs_zmod7_check1.2.1,
    quadResTranslatePairs_zmod7_check1.2.2.1, quadResTranslatePairs_zmod7_check1.2.2.2,
    quadResTranslatePairs_zmod7_check2.1, quadResTranslatePairs_zmod7_check2.2.1,
    quadResTranslatePairs_zmod7_check2.2.2.1, quadResTranslatePairs_zmod7_check2.2.2.2⟩

/-- Concrete half-sum benchmark on `ZMod 7`: confirms the `|∑| ≤ 1` estimate for `α = 1, 3` and
`β = 0`. -/
example :
    have : Fact (Nat.Prime 7) := ⟨by decide⟩
    |∑ γ ∈ Finset.univ.filter (fun γ : ZMod 7 ↦
        legendreSym 7 ((0 - γ : ZMod 7).val : ℤ) = -1),
      legendreSym 7 ((1 - γ : ZMod 7).val : ℤ)| ≤ 1 ∧
    |∑ γ ∈ Finset.univ.filter (fun γ : ZMod 7 ↦
        legendreSym 7 ((0 - γ : ZMod 7).val : ℤ) = -1),
      legendreSym 7 ((3 - γ : ZMod 7).val : ℤ)| ≤ 1 := by
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  dsimp only
  have h1 := two_point_and_half_sum_zmod7_check1
  have h2 := two_point_and_half_sum_zmod7_check2
  dsimp only at h1 h2
  rw [h1, h2]
  norm_num

end Benchmarks

end Papers.arxiv_2409_03413
