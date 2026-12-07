module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: P. G. Walsh, "A question of Erd\"{o}s on
   $3$-powerful numbers and an elliptic curve analogue of the Ankeny-Artin-Chowla conjecture",
   arXiv:2404.03970, https://arxiv.org/abs/2404.03970. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2404_03970.WeierstrassDenominators

import Mathlib.Data.Nat.Squarefree
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# $2$-Adic Kernel of Reduction and Reduction Order for Even Squarefree $m$

This module extends the $p$-adic kernel-of-reduction and reduction-order theory from
`Papers.arxiv_2404_03970.WeierstrassDenominators` to the prime $p = 2$:

1. **Subgroup closure at $p = 2$ (`inKernelOfReduction_add_of_prime`,
   `inKernelOfReduction_zsmul_of_prime`)**: proves that $E_1(\mathbb{Q}, p) = \{\mathcal{O}\} \cup
   \{Q \mid v_p(X(Q)) < 0\}$ on $Y^2 = X^3 + B$ ($B \in \mathbb{Z}$) is closed under addition
   and $\mathbb{Z}$-scalar multiplication for every prime $p$ including $p = 2$.
2. **$2$-adic reduction order for even squarefree $m$
   (`two_smul_inKernel_of_two_dvd_squarefree`)**: when $m$ is squarefree and $2 \mid m$, every
   rational point $P$ on $E_{m,2} : Y^2 = X^3 - 432 m^2$ satisfies $2 P \in E_1(\mathbb{Q}, 2)$
   (and hence $(3 \cdot 2) P \in E_1(\mathbb{Q}, 2)$).

## Main declarations

- `Papers.arxiv_2404_03970.inKernelOfReduction_add_of_prime`: closure of `E₁(ℚ, p)` under
  addition for every prime `p`.
- `Papers.arxiv_2404_03970.inKernelOfReduction_zsmul_of_prime`: closure of `E₁(ℚ, p)` under
  `ℤ`-scalar multiplication for every prime `p`.
- `Papers.arxiv_2404_03970.two_smul_inKernel_of_two_dvd_squarefree`: for squarefree `m` with
  `2 ∣ m`, `2 • P ∈ E₁(ℚ, 2)` on `Y ^ 2 = X ^ 3 - 432 * m ^ 2`.
-/

public section

namespace Papers.arxiv_2404_03970

open WeierstrassCurve WeierstrassCurve.Affine WeierstrassCurve.Affine.Point

section TwoAdicHelpers

private lemma padicValRat_two_self : padicValRat 2 (2 : ℚ) = 1 := by
  have inst : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rw [show (2 : ℚ) = ((2 : ℕ) : ℚ) by rfl, padicValRat.of_nat,
    Nat.multiplicity_self Nat.prime_two.one_lt, Nat.cast_one]

private lemma padicValRat_int_nonneg_2 (n : ℤ) : 0 ≤ padicValRat 2 (n : ℚ) := by
  rw [padicValRat.of_int]
  exact Nat.cast_nonneg _

private lemma padicValRat_le_add_2 {a b : ℚ} (hab : a + b ≠ 0)
    {k : ℤ} (ha : k ≤ padicValRat 2 a) (hb : k ≤ padicValRat 2 b) :
    k ≤ padicValRat 2 (a + b) := by
  have inst : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  exact le_trans (le_min ha hb) (padicValRat.min_le_padicValRat_add hab)

private lemma padicValRat_add_eq_min_2 {a b : ℚ}
    (ha : a ≠ 0) (hb : b ≠ 0) (hab : a + b ≠ 0) (hne : padicValRat 2 a ≠ padicValRat 2 b) :
    padicValRat 2 (a + b) = min (padicValRat 2 a) (padicValRat 2 b) := by
  have inst : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rcases lt_trichotomy (padicValRat 2 a) (padicValRat 2 b) with hlt | heq | hgt
  · rw [min_eq_left hlt.le]
    exact padicValRat.add_eq_of_lt hab ha hb hlt
  · exact absurd heq hne
  · rw [min_eq_right hgt.le, add_comm]
    rw [add_comm] at hab
    exact padicValRat.add_eq_of_lt hab hb ha hgt

private lemma padicValRat_sub_eq_min_2 {a b : ℚ}
    (ha : a ≠ 0) (hb : b ≠ 0) (hab : a - b ≠ 0) (hne : padicValRat 2 a ≠ padicValRat 2 b) :
    padicValRat 2 (a - b) = min (padicValRat 2 a) (padicValRat 2 b) := by
  rw [sub_eq_add_neg] at hab ⊢
  have hnb : -b ≠ 0 := neg_ne_zero.mpr hb
  have hne' : padicValRat 2 a ≠ padicValRat 2 (-b) := by simpa using hne
  simpa using padicValRat_add_eq_min_2 ha hnb hab hne'

private lemma add_xCoord_formula_of_ne_2 {B : ℚ}
    {Q₁ Q₂ : (shortWeierstrassCurve B).toAffine.Point}
    (hQ₁ : Q₁ ≠ 0) (hQ₂ : Q₂ ≠ 0) (hx_ne : Q₁.xCoord ≠ Q₂.xCoord) :
    (Q₁ + Q₂).xCoord =
      ((Q₂.yCoord - Q₁.yCoord) / (Q₂.xCoord - Q₁.xCoord)) ^ 2 - Q₁.xCoord - Q₂.xCoord := by
  conv_lhs => rw [← some_coords hQ₁, ← some_coords hQ₂]
  have ha1 : (shortWeierstrassCurve B).toAffine.a₁ = 0 := rfl
  have ha2 : (shortWeierstrassCurve B).toAffine.a₂ = 0 := rfl
  rw [add_of_X_ne hx_ne, xCoord_some, WeierstrassCurve.Affine.addX,
    WeierstrassCurve.Affine.slope_of_X_ne hx_ne, ha1, ha2]
  have hdiff : Q₁.xCoord - Q₂.xCoord ≠ 0 := sub_ne_zero.mpr hx_ne
  have hdiff' : Q₂.xCoord - Q₁.xCoord ≠ 0 := sub_ne_zero.mpr hx_ne.symm
  field_simp [hdiff, hdiff']
  ring

private lemma add_xCoord_mul_dx_sq_2 {B : ℚ}
    {Q₁ Q₂ : (shortWeierstrassCurve B).toAffine.Point}
    (hQ₁ : Q₁ ≠ 0) (hQ₂ : Q₂ ≠ 0) (hx_ne : Q₁.xCoord ≠ Q₂.xCoord) :
    (Q₁ + Q₂).xCoord * (Q₂.xCoord - Q₁.xCoord) ^ 2 =
      Q₁.xCoord * Q₂.xCoord * (Q₁.xCoord + Q₂.xCoord) + 2 * B - 2 * Q₁.yCoord * Q₂.yCoord := by
  have heq₁ := yCoord_sq_eq_xCoord_cube_add hQ₁
  have heq₂ := yCoord_sq_eq_xCoord_cube_add hQ₂
  have hdiff : Q₂.xCoord - Q₁.xCoord ≠ 0 := sub_ne_zero.mpr hx_ne.symm
  rw [add_xCoord_formula_of_ne_2 hQ₁ hQ₂ hx_ne]
  field_simp [hdiff]
  linear_combination heq₁ + heq₂

private lemma padicValRat_xCoord_add_self_two {B : ℤ}
    {Q : (shortWeierstrassCurve (B : ℚ)).toAffine.Point} (hQ : Q ≠ 0)
    (hneg : padicValRat 2 Q.xCoord < 0) (h2Q : Q + Q ≠ 0) :
    padicValRat 2 (Q + Q).xCoord < 0 := by
  have inst : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨he_pos, hx_val, hy_val⟩ := padicValRat_coords_of_neg Nat.prime_two hQ hneg
  set e : ℤ := (multiplicity 2 (pointDenom Q) : ℤ)
  have hx0 : Q.xCoord ≠ 0 := by intro h0; rw [h0, padicValRat.zero] at hx_val; linarith
  have hy0 : Q.yCoord ≠ 0 := by intro h0; rw [h0, padicValRat.zero] at hy_val; linarith
  have hp4 : padicValRat 2 (4 : ℚ) = 2 := by
    rw [show (4 : ℚ) = 2 ^ 2 by norm_num, padicValRat.pow, padicValRat_two_self]; norm_num
  have hp8 : padicValRat 2 (8 : ℚ) = 3 := by
    rw [show (8 : ℚ) = 2 ^ 3 by norm_num, padicValRat.pow, padicValRat_two_self]; norm_num
  have hx4_val : padicValRat 2 (Q.xCoord ^ 4) = -8 * e := by
    rw [padicValRat.pow, hx_val]; ring
  have hnum_val : padicValRat 2 (Q.xCoord ^ 4 - 8 * (B : ℚ) * Q.xCoord) = -8 * e := by
    by_cases hB : B = 0
    · simp [hB, hx4_val]
    · have hBq : (B : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hB
      have h8Bx_ne : 8 * (B : ℚ) * Q.xCoord ≠ 0 :=
        mul_ne_zero (mul_ne_zero (by norm_num) hBq) hx0
      have hB_nonneg : 0 ≤ padicValRat 2 (B : ℚ) := padicValRat_int_nonneg_2 B
      have h8Bx_val : padicValRat 2 (8 * (B : ℚ) * Q.xCoord) =
          3 + padicValRat 2 (B : ℚ) - 2 * e := by
        rw [padicValRat.mul (mul_ne_zero (by norm_num) hBq) hx0,
          padicValRat.mul (by norm_num) hBq, hp8, hx_val]
        ring
      have hnum_ne : Q.xCoord ^ 4 - 8 * (B : ℚ) * Q.xCoord ≠ 0 := by
        intro h0
        have heq := congrArg (padicValRat 2) (sub_eq_zero.mp h0)
        linarith
      rw [padicValRat_sub_eq_min_2 (pow_ne_zero 4 hx0) h8Bx_ne hnum_ne (by linarith),
        hx4_val, h8Bx_val, min_eq_left (by linarith)]
  have hnum_ne : Q.xCoord ^ 4 - 8 * (B : ℚ) * Q.xCoord ≠ 0 := by
    intro h0; rw [h0, padicValRat.zero] at hnum_val; linarith
  rw [xCoord_add_self_short hQ h2Q,
    padicValRat.div hnum_ne (mul_ne_zero (by norm_num) (pow_ne_zero 2 hy0)),
    hnum_val, padicValRat.mul (by norm_num) (pow_ne_zero 2 hy0),
    hp4, padicValRat.pow, hy_val]
  push_cast
  linarith

private lemma add_xCoord_neg_two_of_lt {B : ℤ}
    {Q₁ Q₂ : (shortWeierstrassCurve (B : ℚ)).toAffine.Point}
    (hQ₁ : Q₁ ≠ 0) (hQ₂ : Q₂ ≠ 0) (hx_ne : Q₁.xCoord ≠ Q₂.xCoord)
    (hneg₁ : padicValRat 2 Q₁.xCoord < 0) (hneg₂ : padicValRat 2 Q₂.xCoord < 0)
    (hlt : multiplicity 2 (pointDenom Q₁) < multiplicity 2 (pointDenom Q₂)) :
    padicValRat 2 (Q₁ + Q₂).xCoord < 0 := by
  have inst : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨he₁_pos, hx₁_val, hy₁_val⟩ := padicValRat_coords_of_neg Nat.prime_two hQ₁ hneg₁
  obtain ⟨he₂_pos, hx₂_val, hy₂_val⟩ := padicValRat_coords_of_neg Nat.prime_two hQ₂ hneg₂
  set e₁ : ℤ := (multiplicity 2 (pointDenom Q₁) : ℤ)
  set e₂ : ℤ := (multiplicity 2 (pointDenom Q₂) : ℤ)
  have he_lt : e₁ < e₂ := Int.ofNat_lt.mpr hlt
  have hx₁0 : Q₁.xCoord ≠ 0 := by intro h0; rw [h0, padicValRat.zero] at hx₁_val; linarith
  have hx₂0 : Q₂.xCoord ≠ 0 := by intro h0; rw [h0, padicValRat.zero] at hx₂_val; linarith
  have hy₁0 : Q₁.yCoord ≠ 0 := by intro h0; rw [h0, padicValRat.zero] at hy₁_val; linarith
  have hy₂0 : Q₂.yCoord ≠ 0 := by intro h0; rw [h0, padicValRat.zero] at hy₂_val; linarith
  have hp2 : padicValRat 2 (2 : ℚ) = 1 := padicValRat_two_self
  have hdx_ne : Q₂.xCoord - Q₁.xCoord ≠ 0 := sub_ne_zero.mpr hx_ne.symm
  have hdx_val : padicValRat 2 (Q₂.xCoord - Q₁.xCoord) = -2 * e₂ := by
    rw [padicValRat_sub_eq_min_2 hx₂0 hx₁0 hdx_ne (by linarith), hx₂_val, hx₁_val,
      min_eq_left (by linarith)]
  have hsx_ne : Q₁.xCoord + Q₂.xCoord ≠ 0 := by
    intro h0
    have heq := congrArg (padicValRat 2) (eq_neg_of_add_eq_zero_left h0)
    rw [padicValRat.neg] at heq
    linarith
  have hsx_val : padicValRat 2 (Q₁.xCoord + Q₂.xCoord) = -2 * e₂ := by
    rw [padicValRat_add_eq_min_2 hx₁0 hx₂0 hsx_ne (by linarith), hx₁_val, hx₂_val,
      min_eq_right (by linarith)]
  have ht1_ne : Q₁.xCoord * Q₂.xCoord * (Q₁.xCoord + Q₂.xCoord) ≠ 0 :=
    mul_ne_zero (mul_ne_zero hx₁0 hx₂0) hsx_ne
  have ht1_val : padicValRat 2 (Q₁.xCoord * Q₂.xCoord * (Q₁.xCoord + Q₂.xCoord)) =
      -2 * e₁ - 4 * e₂ := by
    rw [padicValRat.mul (mul_ne_zero hx₁0 hx₂0) hsx_ne,
      padicValRat.mul hx₁0 hx₂0, hx₁_val, hx₂_val, hsx_val]
    ring
  have ht2_ne : 2 * Q₁.yCoord * Q₂.yCoord ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) hy₁0) hy₂0
  have ht2_val : padicValRat 2 (2 * Q₁.yCoord * Q₂.yCoord) = 1 - 3 * e₁ - 3 * e₂ := by
    rw [padicValRat.mul (mul_ne_zero (by norm_num) hy₁0) hy₂0,
      padicValRat.mul (by norm_num) hy₁0, hp2, hy₁_val, hy₂_val]
    ring
  have ht12_ne : Q₁.xCoord * Q₂.xCoord * (Q₁.xCoord + Q₂.xCoord) + 2 * (B : ℚ) ≠ 0 := by
    by_cases hB : B = 0
    · simpa [hB] using ht1_ne
    · intro h0
      have heq := congrArg (padicValRat 2) (eq_neg_of_add_eq_zero_left h0)
      have hB_nonneg : 0 ≤ padicValRat 2 (B : ℚ) := padicValRat_int_nonneg_2 B
      rw [padicValRat.neg, padicValRat.mul (by norm_num) (Int.cast_ne_zero.mpr hB), hp2] at heq
      linarith
  have ht12_val : padicValRat 2 (Q₁.xCoord * Q₂.xCoord * (Q₁.xCoord + Q₂.xCoord) + 2 * (B : ℚ)) =
      -2 * e₁ - 4 * e₂ := by
    by_cases hB : B = 0
    · simpa [hB] using ht1_val
    · have hBq : (B : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hB
      have h2B_val : padicValRat 2 (2 * (B : ℚ)) = 1 + padicValRat 2 (B : ℚ) := by
        rw [padicValRat.mul (by norm_num) hBq, hp2]
      have hB_nonneg : 0 ≤ padicValRat 2 (B : ℚ) := padicValRat_int_nonneg_2 B
      rw [padicValRat_add_eq_min_2 ht1_ne (mul_ne_zero (by norm_num) hBq) ht12_ne (by linarith),
        ht1_val, h2B_val, min_eq_left (by linarith)]
  have hrhs_ne : Q₁.xCoord * Q₂.xCoord * (Q₁.xCoord + Q₂.xCoord) + 2 * (B : ℚ) -
      2 * Q₁.yCoord * Q₂.yCoord ≠ 0 := by
    intro h0
    have heq := congrArg (padicValRat 2) (sub_eq_zero.mp h0)
    linarith
  have hrhs_val : padicValRat 2 (Q₁.xCoord * Q₂.xCoord * (Q₁.xCoord + Q₂.xCoord) + 2 * (B : ℚ) -
      2 * Q₁.yCoord * Q₂.yCoord) = -2 * e₁ - 4 * e₂ := by
    rw [padicValRat_sub_eq_min_2 ht12_ne ht2_ne hrhs_ne (by linarith),
      ht12_val, ht2_val, min_eq_left (by linarith)]
  have hmul_eq := add_xCoord_mul_dx_sq_2 hQ₁ hQ₂ hx_ne
  have hx₃_ne : (Q₁ + Q₂).xCoord ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hmul_eq
    exact hrhs_ne hmul_eq.symm
  have hval_mul := congrArg (padicValRat 2) hmul_eq
  rw [padicValRat.mul hx₃_ne (pow_ne_zero 2 hdx_ne), padicValRat.pow, hdx_val, hrhs_val]
    at hval_mul
  push_cast at hval_mul
  linarith

private lemma add_xCoord_neg_two_of_eq {B : ℤ}
    {Q₁ Q₂ : (shortWeierstrassCurve (B : ℚ)).toAffine.Point}
    (hQ₁ : Q₁ ≠ 0) (hQ₂ : Q₂ ≠ 0) (hx_ne : Q₁.xCoord ≠ Q₂.xCoord)
    (hneg₁ : padicValRat 2 Q₁.xCoord < 0) (hneg₂ : padicValRat 2 Q₂.xCoord < 0)
    (heq : multiplicity 2 (pointDenom Q₁) = multiplicity 2 (pointDenom Q₂)) :
    padicValRat 2 (Q₁ + Q₂).xCoord < 0 := by
  have inst : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨he_pos_z, hx₁_val, _⟩ := padicValRat_coords_of_neg Nat.prime_two hQ₁ hneg₁
  obtain ⟨_, hx₂_val_raw, _⟩ := padicValRat_coords_of_neg Nat.prime_two hQ₂ hneg₂
  set e : ℕ := multiplicity 2 (pointDenom Q₁)
  have hx₂_val : padicValRat 2 Q₂.xCoord = -2 * (e : ℤ) := by rw [hx₂_val_raw, ← heq]
  have hx₁0 : Q₁.xCoord ≠ 0 := by intro h0; rw [h0, padicValRat.zero] at hx₁_val; linarith
  obtain ⟨hd₁_pos, _, _, hx₁_coord, hy₁_coord, hcop₁, _⟩ := point_coords_lowest_terms hQ₁
  obtain ⟨hd₂_pos, _, _, hx₂_coord, hy₂_coord, hcop₂, _⟩ := point_coords_lowest_terms hQ₂
  have h2d₁ : 2 ∣ pointDenom Q₁ :=
    (prime_dvd_pointDenom_iff_padicValRat_xCoord_neg Nat.prime_two hQ₁).mpr hneg₁
  have h2d₂ : 2 ∣ pointDenom Q₂ :=
    (prime_dvd_pointDenom_iff_padicValRat_xCoord_neg Nat.prime_two hQ₂).mpr hneg₂
  have hcop1' : Nat.gcd (pointNumX Q₁ * pointNumY Q₁).natAbs (pointDenom Q₁) = 1 := by
    simpa using hcop₁
  have hcop2' : Nat.gcd (pointNumX Q₂ * pointNumY Q₂).natAbs (pointDenom Q₂) = 1 := by
    simpa using hcop₂
  have hu₁_odd : pointNumX Q₁ % 2 = 1 := by
    by_contra h
    have h2u : (2 : ℤ) ∣ pointNumX Q₁ := Int.dvd_of_emod_eq_zero (by omega)
    have h2g : 2 ∣ Nat.gcd (pointNumX Q₁ * pointNumY Q₁).natAbs (pointDenom Q₁) := by
      refine Nat.dvd_gcd ?_ h2d₁
      rw [Int.natAbs_mul]
      exact dvd_mul_of_dvd_left (Int.ofNat_dvd_left.mp h2u) _
    rw [hcop1'] at h2g; omega
  have hv₁_odd : pointNumY Q₁ % 2 = 1 := by
    by_contra h
    have h2v : (2 : ℤ) ∣ pointNumY Q₁ := Int.dvd_of_emod_eq_zero (by omega)
    have h2g : 2 ∣ Nat.gcd (pointNumX Q₁ * pointNumY Q₁).natAbs (pointDenom Q₁) := by
      refine Nat.dvd_gcd ?_ h2d₁
      rw [Int.natAbs_mul]
      exact dvd_mul_of_dvd_right (Int.ofNat_dvd_left.mp h2v) _
    rw [hcop1'] at h2g; omega
  have hu₂_odd : pointNumX Q₂ % 2 = 1 := by
    by_contra h
    have h2u : (2 : ℤ) ∣ pointNumX Q₂ := Int.dvd_of_emod_eq_zero (by omega)
    have h2g : 2 ∣ Nat.gcd (pointNumX Q₂ * pointNumY Q₂).natAbs (pointDenom Q₂) := by
      refine Nat.dvd_gcd ?_ h2d₂
      rw [Int.natAbs_mul]
      exact dvd_mul_of_dvd_left (Int.ofNat_dvd_left.mp h2u) _
    rw [hcop2'] at h2g; omega
  have hv₂_odd : pointNumY Q₂ % 2 = 1 := by
    by_contra h
    have h2v : (2 : ℤ) ∣ pointNumY Q₂ := Int.dvd_of_emod_eq_zero (by omega)
    have h2g : 2 ∣ Nat.gcd (pointNumX Q₂ * pointNumY Q₂).natAbs (pointDenom Q₂) := by
      refine Nat.dvd_gcd ?_ h2d₂
      rw [Int.natAbs_mul]
      exact dvd_mul_of_dvd_right (Int.ofNat_dvd_left.mp h2v) _
    rw [hcop2'] at h2g; omega
  obtain ⟨d₁', hd₁_eq⟩ := pow_multiplicity_dvd 2 (pointDenom Q₁)
  obtain ⟨d₂', hd₂_eq⟩ := pow_multiplicity_dvd 2 (pointDenom Q₂)
  rw [← heq] at hd₂_eq
  have hd₁'_odd : ¬ 2 ∣ d₁' := by
    intro ⟨k, hk⟩
    have hk_ne : k ≠ 0 := by intro h0; rw [h0, mul_zero] at hk; rw [hk, mul_zero] at hd₁_eq; omega
    have hval1 : padicValRat 2 (pointDenom Q₁ : ℚ) = (e : ℤ) := by
      rw [padicValRat.of_nat]
    have hval2 : padicValRat 2 (pointDenom Q₁ : ℚ) =
        (e : ℤ) + 1 + padicValRat 2 (k : ℚ) := by
      have hq : (pointDenom Q₁ : ℚ) = (2 : ℚ) ^ (e + 1) * (k : ℚ) := by
        have : pointDenom Q₁ = 2 ^ (e + 1) * k := by rw [hd₁_eq, hk]; ring
        exact_mod_cast this
      rw [hq, padicValRat.mul (pow_ne_zero _ (by norm_num)) (Nat.cast_ne_zero.mpr hk_ne),
        padicValRat.pow, padicValRat_two_self, mul_one]
      push_cast; ring
    have hknn : 0 ≤ padicValRat 2 (k : ℚ) := by rw [padicValRat.of_nat]; exact Nat.cast_nonneg _
    linarith
  have hd₂'_odd : ¬ 2 ∣ d₂' := by
    intro ⟨k, hk⟩
    have hk_ne : k ≠ 0 := by intro h0; rw [h0, mul_zero] at hk; rw [hk, mul_zero] at hd₂_eq; omega
    have hval1 : padicValRat 2 (pointDenom Q₂ : ℚ) = (e : ℤ) := by
      rw [padicValRat.of_nat, ← heq]
    have hval2 : padicValRat 2 (pointDenom Q₂ : ℚ) =
        (e : ℤ) + 1 + padicValRat 2 (k : ℚ) := by
      have hq : (pointDenom Q₂ : ℚ) = (2 : ℚ) ^ (e + 1) * (k : ℚ) := by
        have : pointDenom Q₂ = 2 ^ (e + 1) * k := by rw [hd₂_eq, hk]; ring
        exact_mod_cast this
      rw [hq, padicValRat.mul (pow_ne_zero _ (by norm_num)) (Nat.cast_ne_zero.mpr hk_ne),
        padicValRat.pow, padicValRat_two_self, mul_one]
      push_cast; ring
    have hknn : 0 ≤ padicValRat 2 (k : ℚ) := by rw [padicValRat.of_nat]; exact Nat.cast_nonneg _
    linarith
  have hd₁'_ne : (d₁' : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr fun h => hd₁'_odd (h ▸ dvd_zero 2)
  have hd₂'_ne : (d₂' : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr fun h => hd₂'_odd (h ▸ dvd_zero 2)
  have hd₁'_mod : (d₁' : ℤ) % 2 = 1 := by omega
  have hd₂'_mod : (d₂' : ℤ) % 2 = 1 := by omega
  set Sx : ℚ := Q₂.xCoord ^ 2 + Q₂.xCoord * Q₁.xCoord + Q₁.xCoord ^ 2
  set Sy : ℚ := Q₂.yCoord + Q₁.yCoord
  have hSx_ne : Sx ≠ 0 := by
    intro h0
    have hsq : (2 * Q₂.xCoord + Q₁.xCoord) ^ 2 + 3 * Q₁.xCoord ^ 2 = 0 := by
      dsimp only [Sx] at h0; linear_combination 4 * h0
    have h1 : 0 ≤ (2 * Q₂.xCoord + Q₁.xCoord) ^ 2 := sq_nonneg _
    have h2 : 0 < 3 * Q₁.xCoord ^ 2 := mul_pos (by norm_num) (sq_pos_of_ne_zero hx₁0)
    linarith
  have hSy_ne : Sy ≠ 0 := by
    intro h0
    have hy_eq : Q₂.yCoord = -Q₁.yCoord := eq_neg_of_add_eq_zero_left h0
    have heq₁ := yCoord_sq_eq_xCoord_cube_add hQ₁
    have heq₂ := yCoord_sq_eq_xCoord_cube_add hQ₂
    rw [hy_eq, neg_sq] at heq₂
    have hdiff : (Q₂.xCoord - Q₁.xCoord) * Sx = 0 := by
      calc (Q₂.xCoord - Q₁.xCoord) * Sx
          = Q₂.xCoord ^ 3 - Q₁.xCoord ^ 3 := by dsimp only [Sx]; ring
        _ = (Q₂.xCoord ^ 3 + B) - (Q₁.xCoord ^ 3 + B) := by ring
        _ = Q₁.yCoord ^ 2 - Q₁.yCoord ^ 2 := by rw [← heq₂, ← heq₁]
        _ = 0 := sub_self _
    exact sub_ne_zero.mpr hx_ne.symm ((mul_eq_zero.mp hdiff).resolve_right hSx_ne)
  have hsecant : (Q₂.yCoord - Q₁.yCoord) / (Q₂.xCoord - Q₁.xCoord) = Sx / Sy := by
    have hdx_ne : Q₂.xCoord - Q₁.xCoord ≠ 0 := sub_ne_zero.mpr hx_ne.symm
    have heq₁ := yCoord_sq_eq_xCoord_cube_add hQ₁
    have heq₂ := yCoord_sq_eq_xCoord_cube_add hQ₂
    field_simp [hdx_ne, hSy_ne]
    dsimp only [Sx, Sy]
    linear_combination heq₂ - heq₁
  have hx₁_scale : (2 : ℚ) ^ (2 * e) * Q₁.xCoord = (pointNumX Q₁ : ℚ) / (d₁' : ℚ) ^ 2 := by
    rw [hx₁_coord]
    have hd1q : (pointDenom Q₁ : ℚ) = (2 : ℚ) ^ e * (d₁' : ℚ) := by exact_mod_cast hd₁_eq
    rw [Int.cast_natCast, hd1q]; field_simp [hd₁'_ne]; ring
  have hx₂_scale : (2 : ℚ) ^ (2 * e) * Q₂.xCoord = (pointNumX Q₂ : ℚ) / (d₂' : ℚ) ^ 2 := by
    rw [hx₂_coord]
    have hd2q : (pointDenom Q₂ : ℚ) = (2 : ℚ) ^ e * (d₂' : ℚ) := by exact_mod_cast hd₂_eq
    rw [Int.cast_natCast, hd2q]; field_simp [hd₂'_ne]; ring
  have hy₁_scale : (2 : ℚ) ^ (3 * e) * Q₁.yCoord = (pointNumY Q₁ : ℚ) / (d₁' : ℚ) ^ 3 := by
    rw [hy₁_coord]
    have hd1q : (pointDenom Q₁ : ℚ) = (2 : ℚ) ^ e * (d₁' : ℚ) := by exact_mod_cast hd₁_eq
    rw [Int.cast_natCast, hd1q]; field_simp [hd₁'_ne]; ring
  have hy₂_scale : (2 : ℚ) ^ (3 * e) * Q₂.yCoord = (pointNumY Q₂ : ℚ) / (d₂' : ℚ) ^ 3 := by
    rw [hy₂_coord]
    have hd2q : (pointDenom Q₂ : ℚ) = (2 : ℚ) ^ e * (d₂' : ℚ) := by exact_mod_cast hd₂_eq
    rw [Int.cast_natCast, hd2q]; field_simp [hd₂'_ne]; ring
  set N : ℤ := pointNumX Q₂ ^ 2 * (d₁' : ℤ) ^ 4 +
    pointNumX Q₁ * pointNumX Q₂ * (d₁' : ℤ) ^ 2 * (d₂' : ℤ) ^ 2 +
    pointNumX Q₁ ^ 2 * (d₂' : ℤ) ^ 4
  set D : ℕ := (d₁' * d₂') ^ 4
  have hSx_scale : (2 : ℚ) ^ (4 * e) * Sx = (N : ℚ) / (D : ℚ) := by
    have hcalc : (2 : ℚ) ^ (4 * e) * Sx =
        ((2 : ℚ) ^ (2 * e) * Q₂.xCoord) ^ 2 +
          ((2 : ℚ) ^ (2 * e) * Q₁.xCoord) * ((2 : ℚ) ^ (2 * e) * Q₂.xCoord) +
          ((2 : ℚ) ^ (2 * e) * Q₁.xCoord) ^ 2 := by dsimp only [Sx]; ring
    rw [hcalc, hx₁_scale, hx₂_scale]; push_cast [N, D]; field_simp [hd₁'_ne, hd₂'_ne]
  have hN_odd : ¬ (2 : ℤ) ∣ N := by
    intro ⟨k, hk⟩
    have hmod : N % 2 = 0 := by omega
    have h1 : pointNumX Q₂ ^ 2 * (d₁' : ℤ) ^ 4 % 2 = 1 := by
      simp [pow_succ, Int.mul_emod, hu₂_odd, hd₁'_mod]
    have h2 : pointNumX Q₁ * pointNumX Q₂ * (d₁' : ℤ) ^ 2 * (d₂' : ℤ) ^ 2 % 2 = 1 := by
      simp [pow_succ, Int.mul_emod, hu₁_odd, hu₂_odd, hd₁'_mod, hd₂'_mod]
    have h3 : pointNumX Q₁ ^ 2 * (d₂' : ℤ) ^ 4 % 2 = 1 := by
      simp [pow_succ, Int.mul_emod, hu₁_odd, hd₂'_mod]
    dsimp only [N] at hmod; omega
  have hD_odd : ¬ 2 ∣ D := by
    intro h
    rcases Nat.prime_two.dvd_mul.mp (Nat.prime_two.dvd_of_dvd_pow h) with h1 | h2
    · exact hd₁'_odd h1
    · exact hd₂'_odd h2
  have hN_ne : (N : ℚ) ≠ 0 := Int.cast_ne_zero.mpr (fun h => hN_odd (h ▸ dvd_zero 2))
  have hD_ne : (D : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (fun h => hD_odd (h ▸ dvd_zero 2))
  have hSx_val : padicValRat 2 Sx = -4 * (e : ℤ) := by
    have h1 := congrArg (padicValRat 2) hSx_scale
    rw [padicValRat.mul (pow_ne_zero _ (by norm_num)) hSx_ne, padicValRat.pow,
      padicValRat_two_self, padicValRat.div hN_ne hD_ne, padicValRat.of_int,
      padicValInt.eq_zero_of_not_dvd hN_odd, padicValRat.of_nat,
      multiplicity_eq_zero_of_not_dvd hD_odd] at h1
    push_cast at h1; linarith
  set M : ℤ := pointNumY Q₂ * (d₁' : ℤ) ^ 3 + pointNumY Q₁ * (d₂' : ℤ) ^ 3
  set D' : ℕ := (d₁' * d₂') ^ 3
  have hSy_scale : (2 : ℚ) ^ (3 * e) * Sy = (M : ℚ) / (D' : ℚ) := by
    have hcalc : (2 : ℚ) ^ (3 * e) * Sy =
        (2 : ℚ) ^ (3 * e) * Q₂.yCoord + (2 : ℚ) ^ (3 * e) * Q₁.yCoord := by
      dsimp only [Sy]; ring
    rw [hcalc, hy₁_scale, hy₂_scale]; push_cast [M, D']; field_simp [hd₁'_ne, hd₂'_ne]
  have hM_even : (2 : ℤ) ∣ M := by
    refine Int.dvd_of_emod_eq_zero ?_
    dsimp only [M]
    have h1 : pointNumY Q₂ * (d₁' : ℤ) ^ 3 % 2 = 1 := by
      simp [pow_succ, Int.mul_emod, hv₂_odd, hd₁'_mod]
    have h2 : pointNumY Q₁ * (d₂' : ℤ) ^ 3 % 2 = 1 := by
      simp [pow_succ, Int.mul_emod, hv₁_odd, hd₂'_mod]
    omega
  have hD'_odd : ¬ 2 ∣ D' := by
    intro h
    rcases Nat.prime_two.dvd_mul.mp (Nat.prime_two.dvd_of_dvd_pow h) with h1 | h2
    · exact hd₁'_odd h1
    · exact hd₂'_odd h2
  have hD'_ne : (D' : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (fun h => hD'_odd (h ▸ dvd_zero 2))
  have hM_ne_int : M ≠ 0 := by
    intro h0
    have h1 : (2 : ℚ) ^ (3 * e) * Sy = 0 := by rw [hSy_scale, h0]; simp
    exact hSy_ne ((mul_eq_zero.mp h1).resolve_left (pow_ne_zero _ (by norm_num)))
  have hM_ne : (M : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hM_ne_int
  have hSy_val : -3 * (e : ℤ) + 1 ≤ padicValRat 2 Sy := by
    have h1 := congrArg (padicValRat 2) hSy_scale
    have hm1 : 1 ≤ padicValInt 2 M :=
      one_le_multiplicity_of_dvd (Int.natAbs_ne_zero.mpr hM_ne_int) (Int.ofNat_dvd_left.mp hM_even)
    rw [padicValRat.mul (pow_ne_zero _ (by norm_num)) hSy_ne, padicValRat.pow,
      padicValRat_two_self, padicValRat.div hM_ne hD'_ne, padicValRat.of_int,
      padicValRat.of_nat, multiplicity_eq_zero_of_not_dvd hD'_odd] at h1
    push_cast at h1; linarith
  have hsl2_lt : padicValRat 2 ((Sx / Sy) ^ 2) ≤ -2 * (e : ℤ) - 2 := by
    rw [padicValRat.pow, padicValRat.div hSx_ne hSy_ne, hSx_val]; push_cast; linarith
  have hx₃_eq : (Q₁ + Q₂).xCoord = (Sx / Sy) ^ 2 - (Q₁.xCoord + Q₂.xCoord) := by
    rw [← hsecant]; linarith [add_xCoord_formula_of_ne_2 hQ₁ hQ₂ hx_ne]
  have hx12_ge : Q₁.xCoord + Q₂.xCoord = 0 ∨
      (Q₁.xCoord + Q₂.xCoord ≠ 0 ∧ -2 * (e : ℤ) ≤ padicValRat 2 (Q₁.xCoord + Q₂.xCoord)) := by
    by_cases h12 : Q₁.xCoord + Q₂.xCoord = 0
    · exact Or.inl h12
    · exact Or.inr ⟨h12, padicValRat_le_add_2 h12 (by linarith) (by linarith)⟩
  rw [hx₃_eq]
  rcases hx12_ge with hs0 | ⟨hs_ne, hs_ge⟩
  · rw [hs0, sub_zero]; have : 1 ≤ (e : ℤ) := he_pos_z; linarith
  · have hsub_ne : (Sx / Sy) ^ 2 - (Q₁.xCoord + Q₂.xCoord) ≠ 0 := by
      intro h0; have h1 := congrArg (padicValRat 2) (sub_eq_zero.mp h0); linarith
    rw [padicValRat_sub_eq_min_2 (pow_ne_zero 2 (div_ne_zero hSx_ne hSy_ne))
        hs_ne hsub_ne (by linarith), min_eq_left (by linarith)]
    linarith

private lemma add_xCoord_ne_neg_two {B : ℤ}
    {Q₁ Q₂ : (shortWeierstrassCurve (B : ℚ)).toAffine.Point}
    (hQ₁ : Q₁ ≠ 0) (hQ₂ : Q₂ ≠ 0) (hx_ne : Q₁.xCoord ≠ Q₂.xCoord)
    (hneg₁ : padicValRat 2 Q₁.xCoord < 0) (hneg₂ : padicValRat 2 Q₂.xCoord < 0) :
    padicValRat 2 (Q₁ + Q₂).xCoord < 0 := by
  rcases lt_trichotomy (multiplicity 2 (pointDenom Q₁)) (multiplicity 2 (pointDenom Q₂)) with
    hlt | heq | hgt
  · exact add_xCoord_neg_two_of_lt hQ₁ hQ₂ hx_ne hneg₁ hneg₂ hlt
  · exact add_xCoord_neg_two_of_eq hQ₁ hQ₂ hx_ne hneg₁ hneg₂ heq
  · rw [add_comm]
    exact add_xCoord_neg_two_of_lt hQ₂ hQ₁ hx_ne.symm hneg₂ hneg₁ hgt

end TwoAdicHelpers

section AllPrimesKernel

/-- **Subgroup closure of `E₁(ℚ, p)` under addition (all primes)**: for any prime `p`
(including `p = 2`), the kernel of reduction `inKernelOfReduction B p` is closed under addition
on `shortWeierstrassCurve (B : ℚ)`. -/
theorem inKernelOfReduction_add_of_prime {B : ℤ} {p : ℕ} (hp : p.Prime)
    {Q₁ Q₂ : (shortWeierstrassCurve (B : ℚ)).toAffine.Point}
    (h₁ : inKernelOfReduction B p Q₁) (h₂ : inKernelOfReduction B p Q₂) :
    inKernelOfReduction B p (Q₁ + Q₂) := by
  by_cases hp2 : p = 2
  · subst hp2
    rcases h₁ with rfl | hneg₁
    · simpa using h₂
    · rcases h₂ with rfl | hneg₂
      · rw [add_zero]; exact Or.inr hneg₁
      · have hQ₁ : Q₁ ≠ 0 := by intro h0; subst h0; simp at hneg₁
        have hQ₂ : Q₂ ≠ 0 := by intro h0; subst h0; simp at hneg₂
        by_cases hQ₁₂ : Q₁ + Q₂ = 0
        · exact Or.inl hQ₁₂
        · right
          by_cases hx_eq : Q₁.xCoord = Q₂.xCoord
          · rcases eq_or_eq_neg_of_xCoord_eq hQ₁ hQ₂ hx_eq with hsame | hneg
            · subst hsame
              exact padicValRat_xCoord_add_self_two hQ₁ hneg₁ hQ₁₂
            · exfalso; apply hQ₁₂; rw [hneg]; exact neg_add_cancel Q₂
          · exact add_xCoord_ne_neg_two hQ₁ hQ₂ hx_eq hneg₁ hneg₂
  · exact inKernelOfReduction_add hp hp2 h₁ h₂

/-- **Subgroup closure of `E₁(ℚ, p)` under `ℤ`-multiples (all primes)**: if `Q ∈ E₁(ℚ, p)` for
any prime `p`, then `n • Q ∈ E₁(ℚ, p)` for every integer `n`. -/
theorem inKernelOfReduction_zsmul_of_prime {B : ℤ} {p : ℕ} (hp : p.Prime)
    {Q : (shortWeierstrassCurve (B : ℚ)).toAffine.Point}
    (hQ : inKernelOfReduction B p Q) (n : ℤ) :
    inKernelOfReduction B p (n • Q) := by
  have hnsmul : ∀ k : ℕ, inKernelOfReduction B p (k • Q) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [succ_nsmul]
      exact inKernelOfReduction_add_of_prime hp ih hQ
  rcases n with k | k
  · simpa using hnsmul k
  · rw [negSucc_zsmul, inKernelOfReduction_neg]
    exact hnsmul (k + 1)

end AllPrimesKernel

section TwoAdicReductionOrder

private lemma not_sq_congr_five_mod_eight (x : ℤ) : x ^ 2 % 8 ≠ 5 := by
  have h : x % 8 = 0 ∨ x % 8 = 1 ∨ x % 8 = 2 ∨ x % 8 = 3 ∨
      x % 8 = 4 ∨ x % 8 = 5 ∨ x % 8 = 6 ∨ x % 8 = 7 := by omega
  have hsq : x ^ 2 % 8 = (x % 8) ^ 2 % 8 := by simp [sq, Int.mul_emod]
  rw [hsq]
  rcases h with h | h | h | h | h | h | h | h <;> rw [h] <;> decide

private lemma not_sq_congr_eight_mod_sixteen (x : ℤ) : x ^ 2 % 16 ≠ 8 := by
  have hsq : x ^ 2 % 16 = (x % 16) ^ 2 % 16 := by simp [sq, Int.mul_emod]
  rw [hsq]
  have hlt : 0 ≤ x % 16 ∧ x % 16 < 16 :=
    ⟨Int.emod_nonneg x (by decide), Int.emod_lt_of_pos x (by decide)⟩
  rcases hlt with ⟨h0, h16⟩
  interval_cases x % 16 <;> decide

private lemma eight_dvd_of_sq_eq_sixtyFour_mul {v w : ℤ} (h : v ^ 2 = 64 * w) : (8 : ℤ) ∣ v := by
  have hv2 : (2 : ℤ) ∣ v := by
    refine Int.dvd_of_emod_eq_zero ?_
    rcases Int.emod_two_eq_zero_or_one v with h0 | h1
    · exact h0
    · exfalso; have hsq : v ^ 2 % 2 = 1 := by simp [sq, Int.mul_emod, h1]
      omega
  obtain ⟨v₁, rfl⟩ := hv2
  have hv1_sq : v₁ ^ 2 = 16 * w := by linarith
  have hv₁2 : (2 : ℤ) ∣ v₁ := by
    refine Int.dvd_of_emod_eq_zero ?_
    rcases Int.emod_two_eq_zero_or_one v₁ with h0 | h1
    · exact h0
    · exfalso; have hsq : v₁ ^ 2 % 2 = 1 := by simp [sq, Int.mul_emod, h1]
      omega
  obtain ⟨v₂, rfl⟩ := hv₁2
  have hv2_sq : v₂ ^ 2 = 4 * w := by linarith
  have hv₂2 : (2 : ℤ) ∣ v₂ := by
    refine Int.dvd_of_emod_eq_zero ?_
    rcases Int.emod_two_eq_zero_or_one v₂ with h0 | h1
    · exact h0
    · exfalso; have hsq : v₂ ^ 2 % 2 = 1 := by simp [sq, Int.mul_emod, h1]
      omega
  obtain ⟨v₃, rfl⟩ := hv₂2
  exact ⟨v₃, by ring⟩

/-- **$2$-adic reduction order for even squarefree `m`**:
if `m` is squarefree and `2 ∣ m`, then `2 • P ∈ E₁(ℚ, 2)` for every rational point `P` on
`Y ^ 2 = X ^ 3 - 432 * m ^ 2`. -/
theorem two_smul_inKernel_of_two_dvd_squarefree {m : ℕ} (hm_sq : Squarefree m)
    (h2m : 2 ∣ m)
    (P : (shortWeierstrassCurve ((-432 * (m : ℤ) ^ 2 : ℤ) : ℚ)).toAffine.Point) :
    inKernelOfReduction (-432 * (m : ℤ) ^ 2) 2 ((2 : ℤ) • P) := by
  have inst : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨m', rfl⟩ := h2m
  have hm'_odd : ¬ 2 ∣ m' := by
    rintro ⟨k, hk⟩
    exact Nat.prime_two.not_isUnit (hm_sq 2 ⟨k, by rw [hk]; ring⟩)
  have hm'_mod2 : (m' : ℤ) % 2 = 1 := by omega
  have hm'_sq_mod8 : (m' : ℤ) ^ 2 % 8 = 1 := by
    have hm'_div : (m' : ℤ) = 2 * ((m' : ℤ) / 2) + 1 := by omega
    have hev : ((m' : ℤ) / 2) * ((m' : ℤ) / 2 + 1) % 2 = 0 := by
      rcases Int.emod_two_eq_zero_or_one ((m' : ℤ) / 2) with h | h <;>
        simp [Int.mul_emod, Int.add_emod, h]
    have hsq : (m' : ℤ) ^ 2 = 4 * (((m' : ℤ) / 2) * ((m' : ℤ) / 2 + 1)) + 1 := by
      conv_lhs => rw [hm'_div]
      ring
    omega
  let B : ℤ := -432 * ((2 * m' : ℕ) : ℤ) ^ 2
  set K : ℤ := 27 * (m' : ℤ) ^ 2
  have hB_eq : B = -64 * K := by dsimp only [B, K]; push_cast; ring
  have hK_mod8 : K % 8 = 3 := by
    dsimp only [K]
    have hmul : (27 * (m' : ℤ) ^ 2) % 8 = (27 % 8) * ((m' : ℤ) ^ 2 % 8) % 8 := by
      rw [Int.mul_emod]
    rw [hm'_sq_mod8] at hmul; omega
  by_cases hP_ker : inKernelOfReduction B 2 P
  · exact inKernelOfReduction_zsmul_of_prime Nat.prime_two hP_ker 2
  · by_cases h2P0 : (2 : ℤ) • P = 0
    · rw [h2P0]; exact Or.inl rfl
    · have h2P_eq : (2 : ℤ) • P = P + P := by
        change (2 : ℕ) • P = P + P; exact two_nsmul P
      have hP0 : P ≠ 0 := fun h0 => hP_ker (Or.inl h0)
      have hPP0 : P + P ≠ 0 := by rwa [← h2P_eq]
      obtain ⟨hd_pos, _, _, hx_coord, hy_coord, _, heq_uvd⟩ := point_coords_lowest_terms hP0
      set u : ℤ := pointNumX P
      set v : ℤ := pointNumY P
      set d : ℤ := (pointDenom P : ℤ)
      have hd_odd_nat : ¬ 2 ∣ pointDenom P := by
        intro hd2
        exact hP_ker (Or.inr
          ((prime_dvd_pointDenom_iff_padicValRat_xCoord_neg Nat.prime_two hP0).mp hd2))
      have hd_odd : d % 2 = 1 := by dsimp only [d]; omega
      have hd_ne : (d : ℚ) ≠ 0 := Int.cast_ne_zero.mpr (Int.natCast_ne_zero.mpr hd_pos.ne')
      have hd2_mod8 : d ^ 2 % 8 = 1 := by
        have hd_div : d = 2 * (d / 2) + 1 := by omega
        have hev : (d / 2) * (d / 2 + 1) % 2 = 0 := by
          rcases Int.emod_two_eq_zero_or_one (d / 2) with h | h <;>
            simp [Int.mul_emod, Int.add_emod, h]
        have hsq : d ^ 2 = 4 * ((d / 2) * (d / 2 + 1)) + 1 := by
          conv_lhs => rw [hd_div]
          ring
        omega
      have hd6_mod8 : d ^ 6 % 8 = 1 := by
        have hd6 : d ^ 6 = (d ^ 2) * (d ^ 2) * (d ^ 2) := by ring
        rw [hd6]; simp [Int.mul_emod, hd2_mod8]
      have hv_ne_rat : P.yCoord ≠ 0 := by
        intro hy0; apply hPP0; rw [← some_coords hP0]
        refine add_self_of_Y_eq ?_
        rw [shortWeierstrassCurve_negY, hy0, _root_.neg_zero]
      have hv0 : v ≠ 0 := by
        intro hv0'; apply hv_ne_rat; rw [hy_coord, hv0', Int.cast_zero, zero_div]
      have hv_ne : (v : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hv0
      have heq_uvd' : v ^ 2 = u ^ 3 - 64 * K * d ^ 6 := by
        have h1 : B * d ^ 6 = -64 * K * d ^ 6 := by rw [hB_eq]
        linarith
      have h2P_x : (P + P).xCoord =
          ((u : ℚ) * ((u : ℚ) ^ 3 + 512 * (K : ℚ) * (d : ℚ) ^ 6)) /
            (4 * (d : ℚ) ^ 2 * (v : ℚ) ^ 2) := by
        rw [xCoord_add_self_short hP0 hPP0, hx_coord, hy_coord]
        have hBq : (B : ℚ) = -64 * (K : ℚ) := by exact_mod_cast hB_eq
        rw [hBq]; field_simp [hd_ne, hv_ne]; ring
      have hpad_pow2 : ∀ n : ℕ, padicValRat 2 ((2 : ℚ) ^ n) = (n : ℤ) := by
        intro n; rw [padicValRat.pow, padicValRat_two_self, mul_one]
      rw [h2P_eq]; right
      rcases Int.emod_two_eq_zero_or_one u with hu_even | hu_odd
      · obtain ⟨u₁, hu_eq⟩ := Int.dvd_of_emod_eq_zero hu_even
        rcases Int.emod_two_eq_zero_or_one u₁ with hu₁_even | hu₁_odd
        · obtain ⟨u₂, rfl⟩ := Int.dvd_of_emod_eq_zero hu₁_even
          rcases Int.emod_two_eq_zero_or_one u₂ with hu₂_even | hu₂_odd
          · obtain ⟨u₃, rfl⟩ := Int.dvd_of_emod_eq_zero hu₂_even
            exfalso
            have heq_u3 : v ^ 2 = 64 * (8 * u₃ ^ 3 - K * d ^ 6) := by
              rw [hu_eq] at heq_uvd'
              linear_combination heq_uvd'
            obtain ⟨v₂, hv_eq⟩ := eight_dvd_of_sq_eq_sixtyFour_mul heq_u3
            have hv2_sq : v₂ ^ 2 = 8 * u₃ ^ 3 - K * d ^ 6 := by
              have h64 : 64 * v₂ ^ 2 = 64 * (8 * u₃ ^ 3 - K * d ^ 6) := by
                calc 64 * v₂ ^ 2 = (8 * v₂) ^ 2 := by ring
                  _ = v ^ 2 := by rw [hv_eq]
                  _ = 64 * (8 * u₃ ^ 3 - K * d ^ 6) := heq_u3
              linarith
            have hKd6 : (K * d ^ 6) % 8 = 3 := by rw [Int.mul_emod, hK_mod8, hd6_mod8]; norm_num
            exact not_sq_congr_five_mod_eight v₂ (by omega)
          · have heq_u2 : v ^ 2 = 64 * (u₂ ^ 3 - K * d ^ 6) := by
              rw [hu_eq] at heq_uvd'
              linear_combination heq_uvd'
            obtain ⟨v₂, hv_eq⟩ := eight_dvd_of_sq_eq_sixtyFour_mul heq_u2
            have hv2_sq : v₂ ^ 2 = u₂ ^ 3 - K * d ^ 6 := by
              have h64 : 64 * v₂ ^ 2 = 64 * (u₂ ^ 3 - K * d ^ 6) := by
                calc 64 * v₂ ^ 2 = (8 * v₂) ^ 2 := by ring
                  _ = v ^ 2 := by rw [hv_eq]
                  _ = 64 * (u₂ ^ 3 - K * d ^ 6) := heq_u2
              linarith
            have hv2_even : (2 : ℤ) ∣ v₂ := by
              refine Int.dvd_of_emod_eq_zero ?_
              have hK1 : K % 2 = 1 := by omega
              have hu2_3 : u₂ ^ 3 % 2 = 1 := by simp [pow_succ, Int.mul_emod, hu₂_odd]
              have hKd6 : (K * d ^ 6) % 2 = 1 := by simp [pow_succ, Int.mul_emod, hK1, hd_odd]
              have hv2_sq_mod : v₂ ^ 2 % 2 = 0 := by
                rw [hv2_sq, Int.sub_emod, hu2_3, hKd6]; norm_num
              rcases Int.emod_two_eq_zero_or_one v₂ with h0 | h1
              · exact h0
              · exfalso; have hv2_mod : v₂ ^ 2 % 2 = 1 := by simp [sq, Int.mul_emod, h1]
                omega
            obtain ⟨v₃, hv₂_eq⟩ := hv2_even
            have hv16 : v = 16 * v₃ := by rw [hv_eq, hv₂_eq]; ring
            have hv₃0 : v₃ ≠ 0 := by intro h0; apply hv0; rw [hv16, h0]; ring
            set num_odd : ℤ := u₂ * (u₂ ^ 3 + 8 * K * d ^ 6)
            have hnum_odd : ¬ (2 : ℤ) ∣ num_odd := by
              intro h2
              have hmod : num_odd % 2 = 0 := Int.emod_eq_zero_of_dvd h2
              have hu2_3 : u₂ ^ 3 % 2 = 1 := by simp [pow_succ, Int.mul_emod, hu₂_odd]
              have h8 : (8 * K * d ^ 6) % 2 = 0 := by
                rw [Int.mul_emod, Int.mul_emod 8 K]; norm_num
              have h1 : (u₂ ^ 3 + 8 * K * d ^ 6) % 2 = 1 := by
                rw [Int.add_emod, hu2_3, h8]; norm_num
              have h2' : num_odd % 2 = (u₂ % 2) * ((u₂ ^ 3 + 8 * K * d ^ 6) % 2) % 2 := by
                dsimp only [num_odd]; rw [Int.mul_emod]
              rw [hu₂_odd, h1] at h2'; omega
            have hnum_ne : (num_odd : ℚ) ≠ 0 :=
              Int.cast_ne_zero.mpr (fun h => hnum_odd (h ▸ dvd_zero 2))
            have hfac : (P + P).xCoord =
                ((2 : ℚ) ^ 8 * (num_odd : ℚ)) /
                  ((2 : ℚ) ^ 10 * ((d : ℚ) ^ 2 * (v₃ : ℚ) ^ 2)) := by
              rw [h2P_x, hu_eq]
              have hvq : (v : ℚ) = 16 * (v₃ : ℚ) := by exact_mod_cast hv16
              rw [hvq]; push_cast [num_odd]; field_simp [hd_ne, Int.cast_ne_zero.mpr hv₃0]; ring
            have hdv_ne : (d : ℚ) ^ 2 * (v₃ : ℚ) ^ 2 ≠ 0 :=
              mul_ne_zero (pow_ne_zero 2 hd_ne) (pow_ne_zero 2 (Int.cast_ne_zero.mpr hv₃0))
            have hdv_nonneg : 0 ≤ padicValRat 2 ((d : ℚ) ^ 2 * (v₃ : ℚ) ^ 2) := by
              rw [padicValRat.mul (pow_ne_zero 2 hd_ne) (pow_ne_zero 2 (Int.cast_ne_zero.mpr hv₃0)),
                padicValRat.pow, padicValRat.pow]
              have hd_nn := padicValRat_int_nonneg_2 d
              have hv_nn := padicValRat_int_nonneg_2 v₃
              push_cast
              linarith
            rw [hfac, padicValRat.div (mul_ne_zero (pow_ne_zero 8 (by norm_num)) hnum_ne)
                (mul_ne_zero (pow_ne_zero 10 (by norm_num)) hdv_ne),
              padicValRat.mul (pow_ne_zero 8 (by norm_num)) hnum_ne,
              padicValRat.mul (pow_ne_zero 10 (by norm_num)) hdv_ne,
              hpad_pow2 8, hpad_pow2 10, padicValRat.of_int,
              padicValInt.eq_zero_of_not_dvd hnum_odd]
            push_cast; linarith
        · exfalso
          have hu1_3 : u₁ ^ 3 % 2 = 1 := by simp [pow_succ, Int.mul_emod, hu₁_odd]
          have h8u1 : (8 * u₁ ^ 3) % 16 = 8 := by omega
          have h64k : (64 * K * d ^ 6) % 16 = 0 := by
            rw [Int.mul_emod, Int.mul_emod 64 K]; norm_num
          have hv2_mod16 : v ^ 2 % 16 = 8 := by
            rw [heq_uvd', hu_eq]
            have hexp : (2 * u₁) ^ 3 - 64 * K * d ^ 6 = 8 * u₁ ^ 3 - 64 * K * d ^ 6 := by ring
            rw [hexp, Int.sub_emod, h8u1, h64k]; norm_num
          exact not_sq_congr_eight_mod_sixteen v hv2_mod16
      · have hv_odd : v % 2 = 1 := by
          have hu3 : u ^ 3 % 2 = 1 := by simp [pow_succ, Int.mul_emod, hu_odd]
          have h64 : (64 * K * d ^ 6) % 2 = 0 := by
            rw [Int.mul_emod, Int.mul_emod 64 K]; norm_num
          have hv2_2 : v ^ 2 % 2 = 1 := by
            rw [heq_uvd', Int.sub_emod, hu3, h64]; norm_num
          rcases Int.emod_two_eq_zero_or_one v with h0 | h1
          · exfalso; have hsq0 : v ^ 2 % 2 = 0 := by simp [sq, Int.mul_emod, h0]
            omega
          · exact h1
        set num_odd : ℤ := u * (u ^ 3 + 512 * K * d ^ 6)
        have hnum_odd : ¬ (2 : ℤ) ∣ num_odd := by
          intro h2
          have hmod : num_odd % 2 = 0 := Int.emod_eq_zero_of_dvd h2
          have hu3 : u ^ 3 % 2 = 1 := by simp [pow_succ, Int.mul_emod, hu_odd]
          have h512 : (512 * K * d ^ 6) % 2 = 0 := by
            rw [Int.mul_emod, Int.mul_emod 512 K]; norm_num
          have h1 : (u ^ 3 + 512 * K * d ^ 6) % 2 = 1 := by
            rw [Int.add_emod, hu3, h512]; norm_num
          have h2' : num_odd % 2 = (u % 2) * ((u ^ 3 + 512 * K * d ^ 6) % 2) % 2 := by
            dsimp only [num_odd]; rw [Int.mul_emod]
          rw [hu_odd, h1] at h2'; omega
        set den_odd : ℤ := d ^ 2 * v ^ 2
        have hden_odd : ¬ (2 : ℤ) ∣ den_odd := by
          intro h2
          have hmod : den_odd % 2 = 0 := Int.emod_eq_zero_of_dvd h2
          have h1 : den_odd % 2 = 1 := by
            dsimp only [den_odd]; simp [sq, Int.mul_emod, hd_odd, hv_odd]
          omega
        have hnum_ne : (num_odd : ℚ) ≠ 0 :=
          Int.cast_ne_zero.mpr (fun h => hnum_odd (h ▸ dvd_zero 2))
        have hden_ne : (den_odd : ℚ) ≠ 0 :=
          Int.cast_ne_zero.mpr (fun h => hden_odd (h ▸ dvd_zero 2))
        have hfac : (P + P).xCoord = (num_odd : ℚ) / ((2 : ℚ) ^ 2 * (den_odd : ℚ)) := by
          rw [h2P_x]; push_cast [num_odd, den_odd]; ring
        rw [hfac, padicValRat.div hnum_ne (mul_ne_zero (pow_ne_zero 2 (by norm_num)) hden_ne),
          padicValRat.mul (pow_ne_zero 2 (by norm_num)) hden_ne, hpad_pow2 2,
          padicValRat.of_int, padicValInt.eq_zero_of_not_dvd hnum_odd,
          padicValRat.of_int, padicValInt.eq_zero_of_not_dvd hden_odd]
        norm_num

end TwoAdicReductionOrder

end Papers.arxiv_2404_03970
