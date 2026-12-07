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

public import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
public import Mathlib.AlgebraicGeometry.EllipticCurve.Weierstrass
public import Mathlib.NumberTheory.Padics.PadicVal.Basic
public import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.Basic

import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Rat.Lemmas
import Mathlib.RingTheory.Int.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Short Weierstrass Curves, Rational-Point Denominators, and Kernel of Reduction

This module sets up the canonical `WeierstrassCurve ℚ` carriers and $p$-adic denominator theory
used in Sections 1–3 of P. G. Walsh, *A question of Erd\H{o}s on $3$-powerful numbers and an
elliptic curve analogue of the Ankeny-Artin-Chowla conjecture* (`arXiv:2404.03970`):

1. **Walsh elliptic curves (`shortWeierstrassCurve`, `walshCurve2`, `walshCurve4`)**:
   the short Weierstrass models $Y^2 = X^3 + B$ over $\mathbb{Q}$, specializing to
   $E_{m,2} : Y^2 = X^3 - 432 m^2$ and $E_{m,4} : Y^2 = X^3 - 432 m^4$, with discriminant
   $\Delta = -432 B^2$ and `[IsElliptic]` whenever $m \ne 0$.
2. **Canonical lowest-terms representation $(u/d^2, v/d^3)$ (`pointDenom`, `pointNumX`,
   `pointNumY`, `point_coords_lowest_terms`)**: for any nonzero rational point $Q \in E(\mathbb{Q})$
   on $Y^2 = X^3 + B$ ($B \in \mathbb{Z}$), constructs the unique positive integer $d$ and coprime
   integers $u, v$ such that $X(Q) = u/d^2$, $Y(Q) = v/d^3$, $\gcd(uv, d) = 1$, and
   $v^2 = u^3 + B d^6$.
3. **$p$-adic valuation characterization (`prime_dvd_pointDenom_iff_padicValRat_xCoord_neg`)**:
   for any prime $p$ and nonzero $Q \in E(\mathbb{Q})$, $p \mid d$ if and only if
   $v_p(X(Q)) < 0$ (equivalently $v_p(Y(Q)) < 0$).
4. **Kernel of reduction $E_1(\mathbb{Q}, p)$ (`inKernelOfReduction`,
   `inKernelOfReduction_zsmul`)**: proves that $E_1(\mathbb{Q}, p) = \{\mathcal{O}\} \cup
   \{Q \mid v_p(X(Q)) < 0\}$ is closed under negation, addition, and $\mathbb{Z}$-scalar
   multiplication for every odd prime $p$.

## Main declarations

- `Papers.arxiv_2404_03970.shortWeierstrassCurve`, `walshCurve2`, `walshCurve4`:
  short Weierstrass curves $Y^2 = X^3 + B$, $E_{m,2}$, and $E_{m,4}$ over $\mathbb{Q}$.
- `Papers.arxiv_2404_03970.pointDenom`, `pointNumX`, `pointNumY`,
  `point_coords_lowest_terms`: canonical $(u/d^2, v/d^3)$ coordinates of rational points.
- `Papers.arxiv_2404_03970.prime_dvd_pointDenom_iff_padicValRat_xCoord_neg`: equivalence
  between $p \mid d$ and $v_p(X(Q)) < 0$.
- `Papers.arxiv_2404_03970.inKernelOfReduction`, `inKernelOfReduction_neg`,
  `inKernelOfReduction_add`, `inKernelOfReduction_zsmul`: subgroup closure of the kernel of
  reduction $E_1(\mathbb{Q}, p)$ for odd primes $p$.

## Source correspondence

- `main.tex` (`arXiv:2404.03970`, Section 1 lines 171–179,
  Section 2 line 190, Section 3 lines 202–207):
  - Elliptic curves $E_{p,2} : Y^2 = X^3 - 432 p^2$ and $E_{p,4} : Y^2 = X^3 - 432 p^4$:
    `walshCurve2`, `walshCurve4`, `walshCurve2_isElliptic`, `walshCurve4_isElliptic`.
  - Lowest-terms representation $(X, Y) = (u/d^2, v/d^3)$ with $\gcd(uv, d) = 1$:
    `pointDenom`, `pointNumX`, `pointNumY`, `point_coords_lowest_terms`.
  - Denominator divisibility $p \mid d$ and closure under multiples:
    `prime_dvd_pointDenom_iff_padicValRat_xCoord_neg`, `inKernelOfReduction`,
    `inKernelOfReduction_zsmul`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2404_03970

open WeierstrassCurve WeierstrassCurve.Affine WeierstrassCurve.Affine.Point

/-! ### Short Weierstrass Curves and Walsh Families -/

section Curves

/-- The short Weierstrass curve `Y ^ 2 = X ^ 3 + B` over `ℚ`. -/
@[expose] def shortWeierstrassCurve (B : ℚ) : WeierstrassCurve ℚ :=
  ⟨0, 0, 0, 0, B⟩

/-- Walsh's first elliptic curve family `E_{m,2} : Y ^ 2 = X ^ 3 - 432 * m ^ 2` over `ℚ`. -/
@[expose] def walshCurve2 (m : ℚ) : WeierstrassCurve ℚ :=
  shortWeierstrassCurve (-432 * m ^ 2)

/-- Walsh's second elliptic curve family `E_{m,4} : Y ^ 2 = X ^ 3 - 432 * m ^ 4` over `ℚ`. -/
@[expose] def walshCurve4 (m : ℚ) : WeierstrassCurve ℚ :=
  shortWeierstrassCurve (-432 * m ^ 4)

/-- Definitional unfolding lemma for `walshCurve2`. -/
theorem walshCurve2_def (m : ℚ) : walshCurve2 m = shortWeierstrassCurve (-432 * m ^ 2) := rfl

/-- Definitional unfolding lemma for `walshCurve4`. -/
theorem walshCurve4_def (m : ℚ) : walshCurve4 m = shortWeierstrassCurve (-432 * m ^ 4) := rfl

@[simp]
theorem shortWeierstrassCurve_a₁ (B : ℚ) : (shortWeierstrassCurve B).a₁ = 0 := rfl

@[simp]
theorem shortWeierstrassCurve_a₂ (B : ℚ) : (shortWeierstrassCurve B).a₂ = 0 := rfl

@[simp]
theorem shortWeierstrassCurve_a₃ (B : ℚ) : (shortWeierstrassCurve B).a₃ = 0 := rfl

@[simp]
theorem shortWeierstrassCurve_a₄ (B : ℚ) : (shortWeierstrassCurve B).a₄ = 0 := rfl

@[simp]
theorem shortWeierstrassCurve_a₆ (B : ℚ) : (shortWeierstrassCurve B).a₆ = B := rfl

/-- Discriminant of `shortWeierstrassCurve B`: `Δ = -432 * B ^ 2`. -/
@[simp]
theorem shortWeierstrassCurve_Δ (B : ℚ) : (shortWeierstrassCurve B).Δ = -432 * B ^ 2 := by
  simp only [shortWeierstrassCurve, WeierstrassCurve.Δ, WeierstrassCurve.b₂,
    WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  ring

/-- `shortWeierstrassCurve B` is an elliptic curve whenever `B ≠ 0`. -/
theorem shortWeierstrassCurve_isElliptic {B : ℚ} (hB : B ≠ 0) :
    (shortWeierstrassCurve B).IsElliptic := by
  rw [WeierstrassCurve.isElliptic_iff, shortWeierstrassCurve_Δ, isUnit_iff_ne_zero]
  exact mul_ne_zero (by norm_num) (pow_ne_zero 2 hB)

/-- `walshCurve2 m` is an elliptic curve whenever `m ≠ 0`. -/
theorem walshCurve2_isElliptic {m : ℚ} (hm : m ≠ 0) : (walshCurve2 m).IsElliptic :=
  shortWeierstrassCurve_isElliptic (mul_ne_zero (by norm_num) (pow_ne_zero 2 hm))

/-- `walshCurve4 m` is an elliptic curve whenever `m ≠ 0`. -/
theorem walshCurve4_isElliptic {m : ℚ} (hm : m ≠ 0) : (walshCurve4 m).IsElliptic :=
  shortWeierstrassCurve_isElliptic (mul_ne_zero (by norm_num) (pow_ne_zero 4 hm))

/-- Affine equation on `shortWeierstrassCurve B`: `y ^ 2 = x ^ 3 + B`. -/
theorem shortWeierstrassCurve_equation_iff (B x y : ℚ) :
    (shortWeierstrassCurve B).toAffine.Equation x y ↔ y ^ 2 = x ^ 3 + B := by
  rw [WeierstrassCurve.Affine.equation_iff]
  simp only [shortWeierstrassCurve, WeierstrassCurve.toAffine]
  constructor <;> intro h <;> linarith

/-- Negation of `y` on `shortWeierstrassCurve B`: `negY x y = -y`. -/
theorem shortWeierstrassCurve_negY (B x y : ℚ) :
    (shortWeierstrassCurve B).toAffine.negY x y = -y := by
  simp [WeierstrassCurve.Affine.negY, shortWeierstrassCurve]

/-- Coordinates of a nonzero point `Q` on `shortWeierstrassCurve B` satisfy
`Q.yCoord ^ 2 = Q.xCoord ^ 3 + B`. -/
theorem yCoord_sq_eq_xCoord_cube_add {B : ℚ}
    {Q : (shortWeierstrassCurve B).toAffine.Point} (hQ : Q ≠ 0) :
    Q.yCoord ^ 2 = Q.xCoord ^ 3 + B :=
  (shortWeierstrassCurve_equation_iff B Q.xCoord Q.yCoord).mp (nonsingular_coords hQ).1

end Curves

/-! ### Canonical Lowest-Terms Coordinates $(u/d^2, v/d^3)$ -/

section Denominators

/-- The canonical denominator `d : ℕ` of a point `Q` on `shortWeierstrassCurve (B : ℚ)`,
defined as `Q.yCoord.den / Q.xCoord.den` for `Q ≠ 0` and `0` at `0`. -/
def pointDenom {B : ℚ} (Q : (shortWeierstrassCurve B).toAffine.Point) : ℕ :=
  if Q = 0 then 0 else Q.yCoord.den / Q.xCoord.den

/-- The canonical numerator `u = Q.xCoord.num` of the `X`-coordinate of `Q`. -/
def pointNumX {B : ℚ} (Q : (shortWeierstrassCurve B).toAffine.Point) : ℤ :=
  Q.xCoord.num

/-- The canonical numerator `v = Q.yCoord.num` of the `Y`-coordinate of `Q`. -/
def pointNumY {B : ℚ} (Q : (shortWeierstrassCurve B).toAffine.Point) : ℤ :=
  Q.yCoord.num

/-- Defining equation for `pointDenom`. -/
theorem pointDenom_def {B : ℚ} (Q : (shortWeierstrassCurve B).toAffine.Point) :
    pointDenom Q = if Q = 0 then 0 else Q.yCoord.den / Q.xCoord.den := by
  unfold pointDenom
  rfl

/-- Defining equation for `pointNumX`. -/
theorem pointNumX_def {B : ℚ} (Q : (shortWeierstrassCurve B).toAffine.Point) :
    pointNumX Q = Q.xCoord.num := by
  unfold pointNumX
  rfl

/-- Defining equation for `pointNumY`. -/
theorem pointNumY_def {B : ℚ} (Q : (shortWeierstrassCurve B).toAffine.Point) :
    pointNumY Q = Q.yCoord.num := by
  unfold pointNumY
  rfl

@[simp]
theorem pointDenom_zero (B : ℚ) :
    pointDenom (0 : (shortWeierstrassCurve B).toAffine.Point) = 0 := by
  simp [pointDenom]

private lemma rat_den_cube_eq_sq_of_sq_eq_cube_add_int {x y : ℚ} {B : ℤ}
    (heq : y ^ 2 = x ^ 3 + (B : ℚ)) : x.den ^ 3 = y.den ^ 2 := by
  have hdx : (x.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr x.den_nz
  have hdy : (y.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr y.den_nz
  have hq : ((y.num : ℚ) / y.den) ^ 2 = ((x.num : ℚ) / x.den) ^ 3 + (B : ℚ) := by
    rwa [Rat.num_div_den, Rat.num_div_den]
  have hint_q : ((y.num ^ 2 * (x.den : ℤ) ^ 3 : ℤ) : ℚ) =
      (((x.num ^ 3 + B * (x.den : ℤ) ^ 3) * (y.den : ℤ) ^ 2 : ℤ) : ℚ) := by
    push_cast
    field_simp [hdx, hdy] at hq
    linarith
  have hint : y.num ^ 2 * (x.den : ℤ) ^ 3 =
      (x.num ^ 3 + B * (x.den : ℤ) ^ 3) * (y.den : ℤ) ^ 2 :=
    Int.cast_injective hint_q
  have hdy_dvd_dx : y.den ^ 2 ∣ x.den ^ 3 := by
    have hdvd_z : ((y.den : ℤ) ^ 2) ∣ y.num ^ 2 * (x.den : ℤ) ^ 3 :=
      ⟨x.num ^ 3 + B * (x.den : ℤ) ^ 3, by linarith⟩
    have hdvd_n : y.den ^ 2 ∣ y.num.natAbs ^ 2 * x.den ^ 3 := by
      have := Int.ofNat_dvd_left.mp hdvd_z
      simpa [Int.natAbs_mul, Int.natAbs_pow] using this
    exact (y.reduced.symm.pow 2 2).dvd_of_dvd_mul_left hdvd_n
  have hdx_dvd_dy : x.den ^ 3 ∣ y.den ^ 2 := by
    have hdvd_z : ((x.den : ℤ) ^ 3) ∣ x.num ^ 3 * (y.den : ℤ) ^ 2 := by
      refine ⟨y.num ^ 2 - B * (y.den : ℤ) ^ 2, ?_⟩
      linarith
    have hdvd_n : x.den ^ 3 ∣ x.num.natAbs ^ 3 * y.den ^ 2 := by
      have := Int.ofNat_dvd_left.mp hdvd_z
      simpa [Int.natAbs_mul, Int.natAbs_pow] using this
    exact (x.reduced.symm.pow 3 3).dvd_of_dvd_mul_left hdvd_n
  exact Nat.dvd_antisymm hdx_dvd_dy hdy_dvd_dx

private lemma nat_den_decomp_of_cube_eq_sq {d₁ d₂ : ℕ} (hd₁ : 0 < d₁) (hd₂ : 0 < d₂)
    (heq : d₁ ^ 3 = d₂ ^ 2) :
    let d := d₂ / d₁
    0 < d ∧ d₁ = d ^ 2 ∧ d₂ = d ^ 3 := by
  let q : ℚ := (d₂ : ℚ) / (d₁ : ℚ)
  have hd₁q : (d₁ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hd₁.ne'
  have hq2 : q ^ 2 = (d₁ : ℚ) := by
    dsimp only [q]
    rw [div_pow, div_eq_iff (pow_ne_zero 2 hd₁q)]
    have heq' : ((d₂ ^ 2 : ℕ) : ℚ) = ((d₁ ^ 3 : ℕ) : ℚ) := congrArg Nat.cast heq.symm
    push_cast at heq'
    linarith
  have hq_den : q.den = 1 := by
    have hq_num : ((q.num : ℚ) / q.den) ^ 2 = (d₁ : ℚ) := by
      rw [Rat.num_div_den]; exact hq2
    have hden_ne : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
    field_simp [hden_ne] at hq_num
    have hint_q : ((q.num ^ 2 : ℤ) : ℚ) = (((d₁ : ℤ) * (q.den : ℤ) ^ 2 : ℤ) : ℚ) := by
      push_cast
      linarith
    have hint : q.num ^ 2 = (d₁ : ℤ) * (q.den : ℤ) ^ 2 := Int.cast_injective hint_q
    have hdvd_n : q.den ^ 2 ∣ q.num.natAbs ^ 2 := by
      have hdvd_z : ((q.den : ℤ) ^ 2) ∣ q.num ^ 2 := ⟨(d₁ : ℤ), by linarith⟩
      have := Int.ofNat_dvd_left.mp hdvd_z
      simpa [Int.natAbs_pow] using this
    have h1 : q.den ^ 2 ∣ 1 := by
      have hcop : Nat.Coprime (q.den ^ 2) (q.num.natAbs ^ 2) := q.reduced.symm.pow 2 2
      exact hcop.dvd_of_dvd_mul_right (by simpa using hdvd_n)
    exact Nat.eq_one_of_dvd_one (Nat.dvd_trans (dvd_pow_self q.den (by decide)) h1)
  have hq_int : q = ((q.num : ℤ) : ℚ) := by
    conv_lhs => rw [← Rat.num_div_den q, hq_den]
    simp
  have hnum_nonneg : 0 ≤ q.num := by
    have hq_nonneg : (0 : ℚ) ≤ q := by dsimp only [q]; positivity
    have : ((0 : ℤ) : ℚ) ≤ (q.num : ℚ) := by rwa [← hq_int]
    exact Int.cast_le.mp this
  set m : ℕ := q.num.natAbs
  have hm_eq : (m : ℚ) = q := by
    calc (m : ℚ) = (((q.num.natAbs : ℕ) : ℤ) : ℚ) := (Int.cast_natCast m).symm
      _ = ((q.num : ℤ) : ℚ) := by rw [Int.ofNat_natAbs_of_nonneg hnum_nonneg]
      _ = q := hq_int.symm
  have hdiv : d₂ / d₁ = m := by
    have hq_eq : ((d₂ : ℕ) : ℚ) = ((d₁ * m : ℕ) : ℚ) := by
      have h1 : (d₂ : ℚ) = q * (d₁ : ℚ) := by dsimp only [q]; field_simp [hd₁q]
      rw [h1, ← hm_eq, Nat.cast_mul, mul_comm]
    have hd₂_eq : d₂ = d₁ * m := Nat.cast_injective hq_eq
    rw [hd₂_eq, Nat.mul_div_cancel_left _ hd₁]
  dsimp only
  rw [hdiv]
  have hd_pos : 0 < m := by
    by_contra h0
    have hq0 : q = 0 := by
      rw [← hm_eq]
      have : m = 0 := by omega
      simp [this]
    rw [hq0, zero_pow (by decide)] at hq2
    have : (0 : ℚ) < (d₁ : ℚ) := Nat.cast_pos.mpr hd₁
    linarith
  have hd₁_eq : d₁ = m ^ 2 := by
    have hq_eq : ((d₁ : ℕ) : ℚ) = ((m ^ 2 : ℕ) : ℚ) := by
      rw [← hq2, ← hm_eq, Nat.cast_pow]
    exact Nat.cast_injective hq_eq
  have hd₂_eq : d₂ = m ^ 3 := by
    have hsq : d₂ ^ 2 = (m ^ 3) ^ 2 := by
      calc d₂ ^ 2 = d₁ ^ 3 := heq.symm
        _ = (m ^ 2) ^ 3 := by rw [hd₁_eq]
        _ = (m ^ 3) ^ 2 := by ring
    exact (Nat.pow_left_injective (by decide : 2 ≠ 0)) hsq
  exact ⟨hd_pos, hd₁_eq, hd₂_eq⟩

/-- **Canonical lowest-terms representation** (`arXiv:2404.03970`, Sections 1–3):
for any integer `B` and nonzero rational point `Q` on `Y ^ 2 = X ^ 3 + B`, setting
`u = pointNumX Q`, `v = pointNumY Q`, and `d = (pointDenom Q : ℤ)` gives `0 < d`,
`Q.xCoord = u / d ^ 2`, `Q.yCoord = v / d ^ 3`, `Nat.Coprime (u * v).natAbs d.natAbs`, and
`v ^ 2 = u ^ 3 + B * d ^ 6`. -/
theorem point_coords_lowest_terms {B : ℤ} {Q : (shortWeierstrassCurve (B : ℚ)).toAffine.Point}
    (hQ : Q ≠ 0) :
    let u := pointNumX Q
    let v := pointNumY Q
    let d : ℤ := (pointDenom Q : ℤ)
    0 < pointDenom Q ∧
      Q.xCoord.den = (pointDenom Q) ^ 2 ∧
      Q.yCoord.den = (pointDenom Q) ^ 3 ∧
      Q.xCoord = (u : ℚ) / (d : ℚ) ^ 2 ∧
      Q.yCoord = (v : ℚ) / (d : ℚ) ^ 3 ∧
      Nat.Coprime (u * v).natAbs d.natAbs ∧
      v ^ 2 = u ^ 3 + B * d ^ 6 := by
  have heq_rat : Q.yCoord ^ 2 = Q.xCoord ^ 3 + (B : ℚ) := yCoord_sq_eq_xCoord_cube_add hQ
  have hden_rel : Q.xCoord.den ^ 3 = Q.yCoord.den ^ 2 :=
    rat_den_cube_eq_sq_of_sq_eq_cube_add_int heq_rat
  obtain ⟨hd_pos, hdx, hdy⟩ :=
    nat_den_decomp_of_cube_eq_sq Q.xCoord.den_pos Q.yCoord.den_pos hden_rel
  have hdenom_eq : pointDenom Q = Q.yCoord.den / Q.xCoord.den := by simp [pointDenom, hQ]
  rw [← hdenom_eq] at hd_pos hdx hdy
  dsimp only [pointNumX, pointNumY]
  have hdq : ((pointDenom Q : ℤ) : ℚ) ≠ 0 := by exact_mod_cast hd_pos.ne'
  have hx_eq : Q.xCoord = (Q.xCoord.num : ℚ) / ((pointDenom Q : ℤ) : ℚ) ^ 2 := by
    conv_lhs => rw [← Rat.num_div_den Q.xCoord, hdx]
    push_cast
    rfl
  have hy_eq : Q.yCoord = (Q.yCoord.num : ℚ) / ((pointDenom Q : ℤ) : ℚ) ^ 3 := by
    conv_lhs => rw [← Rat.num_div_den Q.yCoord, hdy]
    push_cast
    rfl
  have hcop_ud : Nat.Coprime Q.xCoord.num.natAbs (pointDenom Q) := by
    have h := Q.xCoord.reduced
    rw [hdx] at h
    exact (Nat.coprime_pow_right_iff (by decide) _ _).mp h
  have hcop_vd : Nat.Coprime Q.yCoord.num.natAbs (pointDenom Q) := by
    have h := Q.yCoord.reduced
    rw [hdy] at h
    exact (Nat.coprime_pow_right_iff (by decide) _ _).mp h
  have hcop_uvd : Nat.Coprime (Q.xCoord.num * Q.yCoord.num).natAbs ((pointDenom Q : ℤ)).natAbs := by
    rw [Int.natAbs_mul, Int.natAbs_natCast]
    exact hcop_ud.mul_left hcop_vd
  have hint_q : ((Q.yCoord.num ^ 2 : ℤ) : ℚ) =
      ((Q.xCoord.num ^ 3 + B * ((pointDenom Q : ℤ) ^ 6) : ℤ) : ℚ) := by
    have h1 := heq_rat
    rw [hx_eq, hy_eq] at h1
    field_simp [hdq] at h1
    push_cast at h1 ⊢
    linear_combination h1
  exact ⟨hd_pos, hdx, hdy, hx_eq, hy_eq, hcop_uvd, Int.cast_injective hint_q⟩

/-- **Characterization of prime divisors of `pointDenom Q`** via `padicValRat`:
for a prime `p` and a nonzero rational point `Q` on `Y ^ 2 = X ^ 3 + B` (`B : ℤ`),
`p ∣ pointDenom Q ↔ padicValRat p Q.xCoord < 0`. -/
theorem prime_dvd_pointDenom_iff_padicValRat_xCoord_neg {B : ℤ} {p : ℕ} (hp : p.Prime)
    {Q : (shortWeierstrassCurve (B : ℚ)).toAffine.Point} (hQ : Q ≠ 0) :
    p ∣ pointDenom Q ↔ padicValRat p Q.xCoord < 0 := by
  obtain ⟨hd_pos, hdx, _, _, _, _, _⟩ := point_coords_lowest_terms hQ
  have inst : Fact p.Prime := ⟨hp⟩
  have hx_den_ne : Q.xCoord.den ≠ 0 := Q.xCoord.den_nz
  rw [padicValRat_def]
  constructor
  · intro hpd
    have hpd_den : p ∣ Q.xCoord.den := by
      rw [hdx]; exact dvd_pow hpd (by decide)
    have hnot_num : ¬ (p : ℤ) ∣ Q.xCoord.num := by
      intro hpnum
      have h1 : p ∣ Q.xCoord.num.natAbs := Int.ofNat_dvd_left.mp hpnum
      have hg : Nat.gcd Q.xCoord.num.natAbs Q.xCoord.den = 1 := Q.xCoord.reduced
      have hdvd1 : p ∣ 1 := by simpa [hg] using Nat.dvd_gcd h1 hpd_den
      exact hp.not_dvd_one hdvd1
    have hnum_zero : padicValInt p Q.xCoord.num = 0 :=
      padicValInt.eq_zero_of_not_dvd hnot_num
    have hden_pos : 1 ≤ multiplicity p Q.xCoord.den :=
      one_le_multiplicity_of_dvd hx_den_ne hpd_den
    omega
  · intro hneg
    have hden_ne : multiplicity p Q.xCoord.den ≠ 0 := by
      by_contra h0
      have hnonneg : (0 : ℤ) ≤ (padicValInt p Q.xCoord.num : ℤ) := Int.natCast_nonneg _
      omega
    have hpd_den : p ∣ Q.xCoord.den :=
      (dvd_iff_multiplicity_ne_zero hx_den_ne).mpr hden_ne
    rw [hdx] at hpd_den
    exact hp.dvd_of_dvd_pow hpd_den

/-- Characterization of `p ∣ pointDenom Q` via `padicValRat p Q.yCoord < 0`. -/
theorem prime_dvd_pointDenom_iff_padicValRat_yCoord_neg {B : ℤ} {p : ℕ} (hp : p.Prime)
    {Q : (shortWeierstrassCurve (B : ℚ)).toAffine.Point} (hQ : Q ≠ 0) :
    p ∣ pointDenom Q ↔ padicValRat p Q.yCoord < 0 := by
  obtain ⟨_, _, hdy, _, _, _, _⟩ := point_coords_lowest_terms hQ
  have inst : Fact p.Prime := ⟨hp⟩
  have hy_den_ne : Q.yCoord.den ≠ 0 := Q.yCoord.den_nz
  rw [padicValRat_def]
  constructor
  · intro hpd
    have hpd_den : p ∣ Q.yCoord.den := by
      rw [hdy]; exact dvd_pow hpd (by decide)
    have hnot_num : ¬ (p : ℤ) ∣ Q.yCoord.num := by
      intro hpnum
      have h1 : p ∣ Q.yCoord.num.natAbs := Int.ofNat_dvd_left.mp hpnum
      have hg : Nat.gcd Q.yCoord.num.natAbs Q.yCoord.den = 1 := Q.yCoord.reduced
      have hdvd1 : p ∣ 1 := by simpa [hg] using Nat.dvd_gcd h1 hpd_den
      exact hp.not_dvd_one hdvd1
    have hnum_zero : padicValInt p Q.yCoord.num = 0 :=
      padicValInt.eq_zero_of_not_dvd hnot_num
    have hden_pos : 1 ≤ multiplicity p Q.yCoord.den :=
      one_le_multiplicity_of_dvd hy_den_ne hpd_den
    omega
  · intro hneg
    have hden_ne : multiplicity p Q.yCoord.den ≠ 0 := by
      by_contra h0
      have hnonneg : (0 : ℤ) ≤ (padicValInt p Q.yCoord.num : ℤ) := Int.natCast_nonneg _
      omega
    have hpd_den : p ∣ Q.yCoord.den :=
      (dvd_iff_multiplicity_ne_zero hy_den_ne).mpr hden_ne
    rw [hdy] at hpd_den
    exact hp.dvd_of_dvd_pow hpd_den

end Denominators

/-! ### $p$-Adic Valuations of Coordinates and Kernel of Reduction $E_1(\mathbb{Q}, p)$ -/

section KernelOfReduction

/-- Exact `p`-adic valuation formulas `v_p(xCoord Q) = -2 e` and `v_p(yCoord Q) = -3 e`
when `Q ≠ 0` and `v_p(xCoord Q) < 0`. -/
theorem padicValRat_coords_of_neg {B : ℤ} {p : ℕ} (hp : p.Prime)
    {Q : (shortWeierstrassCurve (B : ℚ)).toAffine.Point} (hQ : Q ≠ 0)
    (hneg : padicValRat p Q.xCoord < 0) :
    let e : ℤ := (multiplicity p (pointDenom Q) : ℤ)
    1 ≤ e ∧ padicValRat p Q.xCoord = -2 * e ∧ padicValRat p Q.yCoord = -3 * e := by
  have inst : Fact p.Prime := ⟨hp⟩
  obtain ⟨hd_pos, hdx, hdy, _, _, _, _⟩ := point_coords_lowest_terms hQ
  have hpd : p ∣ pointDenom Q :=
    (prime_dvd_pointDenom_iff_padicValRat_xCoord_neg hp hQ).mpr hneg
  have he_pos : 1 ≤ multiplicity p (pointDenom Q) :=
    one_le_multiplicity_of_dvd hd_pos.ne' hpd
  have hnot_x : ¬ (p : ℤ) ∣ Q.xCoord.num := by
    intro hpn
    have hdvd1 : p ∣ 1 := by
      have hg := Nat.dvd_gcd (Int.ofNat_dvd_left.mp hpn) (hdx ▸ dvd_pow hpd (by decide))
      rwa [Nat.Coprime.gcd_eq_one Q.xCoord.reduced] at hg
    exact hp.not_dvd_one hdvd1
  have hnot_y : ¬ (p : ℤ) ∣ Q.yCoord.num := by
    intro hpn
    have hdvd1 : p ∣ 1 := by
      have hg := Nat.dvd_gcd (Int.ofNat_dvd_left.mp hpn) (hdy ▸ dvd_pow hpd (by decide))
      rwa [Nat.Coprime.gcd_eq_one Q.yCoord.reduced] at hg
    exact hp.not_dvd_one hdvd1
  have hmult_x : (multiplicity p Q.xCoord.den : ℤ) = 2 * (multiplicity p (pointDenom Q) : ℤ) := by
    rw [hdx, ← padicValRat.of_nat, Nat.cast_pow, padicValRat.pow, padicValRat.of_nat]
    ring
  have hmult_y : (multiplicity p Q.yCoord.den : ℤ) = 3 * (multiplicity p (pointDenom Q) : ℤ) := by
    rw [hdy, ← padicValRat.of_nat, Nat.cast_pow, padicValRat.pow, padicValRat.of_nat]
    ring
  have hx_val : padicValRat p Q.xCoord = -2 * (multiplicity p (pointDenom Q) : ℤ) := by
    rw [padicValRat_def, padicValInt.eq_zero_of_not_dvd hnot_x, hmult_x]
    simp only [Nat.cast_zero, zero_sub]
    ring
  have hy_val : padicValRat p Q.yCoord = -3 * (multiplicity p (pointDenom Q) : ℤ) := by
    rw [padicValRat_def, padicValInt.eq_zero_of_not_dvd hnot_y, hmult_y]
    simp only [Nat.cast_zero, zero_sub]
    ring
  exact ⟨by exact_mod_cast he_pos, hx_val, hy_val⟩

/-- Nonnegativity of `padicValRat p Q.yCoord` whenever `0 ≤ padicValRat p Q.xCoord`. -/
theorem padicValRat_yCoord_nonneg_of_xCoord_nonneg {B : ℤ} {p : ℕ} (hp : p.Prime)
    {Q : (shortWeierstrassCurve (B : ℚ)).toAffine.Point} (hQ : Q ≠ 0)
    (hx_nonneg : 0 ≤ padicValRat p Q.xCoord) :
    0 ≤ padicValRat p Q.yCoord := by
  by_contra hlt
  push Not at hlt
  have hpd : p ∣ pointDenom Q :=
    (prime_dvd_pointDenom_iff_padicValRat_yCoord_neg hp hQ).mpr hlt
  have hneg_x : padicValRat p Q.xCoord < 0 :=
    (prime_dvd_pointDenom_iff_padicValRat_xCoord_neg hp hQ).mp hpd
  linarith

/-- The kernel of reduction `E₁(ℚ, p)` at a prime `p`: points `Q` that are either `0` or satisfy
`padicValRat p Q.xCoord < 0` (equivalently `p ∣ pointDenom Q`). -/
@[expose] def inKernelOfReduction (B : ℤ) (p : ℕ)
    (Q : (shortWeierstrassCurve (B : ℚ)).toAffine.Point) : Prop :=
  Q = 0 ∨ padicValRat p Q.xCoord < 0

@[simp]
theorem inKernelOfReduction_zero (B : ℤ) (p : ℕ) :
    inKernelOfReduction B p 0 :=
  Or.inl rfl

theorem inKernelOfReduction_iff_dvd_pointDenom {B : ℤ} {p : ℕ} (hp : p.Prime)
    (Q : (shortWeierstrassCurve (B : ℚ)).toAffine.Point) :
    inKernelOfReduction B p Q ↔ Q = 0 ∨ p ∣ pointDenom Q := by
  by_cases hQ : Q = 0
  · subst hQ; simp
  · simp [inKernelOfReduction, hQ, prime_dvd_pointDenom_iff_padicValRat_xCoord_neg hp hQ]

@[simp]
theorem inKernelOfReduction_neg {B : ℤ} {p : ℕ}
    {Q : (shortWeierstrassCurve (B : ℚ)).toAffine.Point} :
    inKernelOfReduction B p (-Q) ↔ inKernelOfReduction B p Q := by
  simp [inKernelOfReduction, xCoord_neg]

private lemma padicValRat_le_add {p : ℕ} (hp : p.Prime) {a b : ℚ} (hab : a + b ≠ 0)
    {m : ℤ} (ha : m ≤ padicValRat p a) (hb : m ≤ padicValRat p b) :
    m ≤ padicValRat p (a + b) := by
  have inst : Fact p.Prime := ⟨hp⟩
  exact le_trans (le_min ha hb) (padicValRat.min_le_padicValRat_add hab)

private lemma padicValRat_le_sub {p : ℕ} (hp : p.Prime) {a b : ℚ} (hab : a - b ≠ 0)
    {m : ℤ} (ha : m ≤ padicValRat p a) (hb : m ≤ padicValRat p b) :
    m ≤ padicValRat p (a - b) := by
  rw [sub_eq_add_neg] at hab ⊢
  exact padicValRat_le_add hp hab ha (by simpa using hb)

private lemma padicValRat_add_eq_min {p : ℕ} (hp : p.Prime) {a b : ℚ}
    (ha : a ≠ 0) (hb : b ≠ 0) (hab : a + b ≠ 0) (hne : padicValRat p a ≠ padicValRat p b) :
    padicValRat p (a + b) = min (padicValRat p a) (padicValRat p b) := by
  have inst : Fact p.Prime := ⟨hp⟩
  rcases lt_trichotomy (padicValRat p a) (padicValRat p b) with hlt | heq | hgt
  · rw [min_eq_left hlt.le]
    exact padicValRat.add_eq_of_lt hab ha hb hlt
  · exact absurd heq hne
  · rw [min_eq_right hgt.le, add_comm]
    rw [add_comm] at hab
    exact padicValRat.add_eq_of_lt hab hb ha hgt

private lemma padicValRat_sub_eq_min {p : ℕ} (hp : p.Prime) {a b : ℚ}
    (ha : a ≠ 0) (hb : b ≠ 0) (hab : a - b ≠ 0) (hne : padicValRat p a ≠ padicValRat p b) :
    padicValRat p (a - b) = min (padicValRat p a) (padicValRat p b) := by
  rw [sub_eq_add_neg] at hab ⊢
  have hnb : -b ≠ 0 := neg_ne_zero.mpr hb
  have hne' : padicValRat p a ≠ padicValRat p (-b) := by simpa using hne
  simpa using padicValRat_add_eq_min hp ha hnb hab hne'

private lemma padicValRat_int_nonneg (p : ℕ) (z : ℤ) : 0 ≤ padicValRat p (z : ℚ) := by
  rw [padicValRat.of_int]
  exact Int.natCast_nonneg _

private lemma padicValRat_two_eq_zero {p : ℕ} (hp : p.Prime) (hp_odd : p ≠ 2) :
    padicValRat p (2 : ℚ) = 0 := by
  have inst : Fact p.Prime := ⟨hp⟩
  have hnot : ¬ (p : ℤ) ∣ 2 := by
    intro hdvd
    have hle : p ≤ 2 := Nat.le_of_dvd (by decide) (Int.ofNat_dvd_left.mp hdvd)
    have := hp.two_le
    omega
  have h2 : (2 : ℚ) = ((2 : ℤ) : ℚ) := rfl
  rw [h2, padicValRat.of_int, padicValInt.eq_zero_of_not_dvd hnot, Nat.cast_zero]

/-- Explicit `X`-coordinate formula for point doubling on `shortWeierstrassCurve B`:
`xCoord (Q + Q) = (x ^ 4 - 8 * B * x) / (4 * y ^ 2)` when `Q ≠ 0` and `Q + Q ≠ 0`. -/
theorem xCoord_add_self_short {B : ℚ} {Q : (shortWeierstrassCurve B).toAffine.Point}
    (hQ : Q ≠ 0) (h2Q : Q + Q ≠ 0) :
    (Q + Q).xCoord = (Q.xCoord ^ 4 - 8 * B * Q.xCoord) / (4 * Q.yCoord ^ 2) := by
  have hy_ne : Q.yCoord ≠ (shortWeierstrassCurve B).toAffine.negY Q.xCoord Q.yCoord := by
    intro hy
    apply h2Q
    rw [← some_coords hQ]
    exact add_self_of_Y_eq hy
  have hy0 : Q.yCoord ≠ 0 := by
    rw [shortWeierstrassCurve_negY] at hy_ne
    intro h0
    apply hy_ne
    simp [h0]
  have heq : Q.yCoord ^ 2 = Q.xCoord ^ 3 + B := yCoord_sq_eq_xCoord_cube_add hQ
  conv_lhs => rw [← some_coords hQ]
  rw [add_self_of_Y_ne hy_ne, xCoord_some, WeierstrassCurve.Affine.addX,
    WeierstrassCurve.Affine.slope_of_Y_ne rfl hy_ne, shortWeierstrassCurve_negY]
  have ha1 : (shortWeierstrassCurve B).toAffine.a₁ = 0 := rfl
  have ha2 : (shortWeierstrassCurve B).toAffine.a₂ = 0 := rfl
  have ha4 : (shortWeierstrassCurve B).toAffine.a₄ = 0 := rfl
  rw [ha1, ha2, ha4]
  field_simp [hy0]
  linear_combination -32 * Q.xCoord * heq

/-- Doubling preserves `padicValRat p Q.xCoord < 0` for every odd prime `p`. -/
theorem padicValRat_xCoord_add_self_eq {B : ℤ} {p : ℕ} (hp : p.Prime) (hp_odd : p ≠ 2)
    {Q : (shortWeierstrassCurve (B : ℚ)).toAffine.Point} (hQ : Q ≠ 0)
    (hneg : padicValRat p Q.xCoord < 0) (h2Q : Q + Q ≠ 0) :
    padicValRat p (Q + Q).xCoord = padicValRat p Q.xCoord := by
  have inst : Fact p.Prime := ⟨hp⟩
  obtain ⟨he_pos, hx_val, hy_val⟩ := padicValRat_coords_of_neg hp hQ hneg
  set e : ℤ := (multiplicity p (pointDenom Q) : ℤ)
  have hx0 : Q.xCoord ≠ 0 := by
    intro h0; rw [h0, padicValRat.zero] at hx_val; linarith
  have hy0 : Q.yCoord ≠ 0 := by
    intro h0; rw [h0, padicValRat.zero] at hy_val; linarith
  have hp2 : padicValRat p (2 : ℚ) = 0 := padicValRat_two_eq_zero hp hp_odd
  have hp4 : padicValRat p (4 : ℚ) = 0 := by
    have : (4 : ℚ) = 2 ^ 2 := by norm_num
    rw [this, padicValRat.pow, hp2, mul_zero]
  have hp8 : padicValRat p (8 : ℚ) = 0 := by
    have : (8 : ℚ) = 2 ^ 3 := by norm_num
    rw [this, padicValRat.pow, hp2, mul_zero]
  have hx4_val : padicValRat p (Q.xCoord ^ 4) = -8 * e := by
    rw [padicValRat.pow, hx_val]; ring
  have hnum_val : padicValRat p (Q.xCoord ^ 4 - 8 * (B : ℚ) * Q.xCoord) = -8 * e := by
    by_cases hB : B = 0
    · simp [hB, hx4_val]
    · have hBq : (B : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hB
      have h8Bx_ne : 8 * (B : ℚ) * Q.xCoord ≠ 0 :=
        mul_ne_zero (mul_ne_zero (by norm_num) hBq) hx0
      have hB_nonneg : 0 ≤ padicValRat p (B : ℚ) := padicValRat_int_nonneg p B
      have h8Bx_val : padicValRat p (8 * (B : ℚ) * Q.xCoord) =
          padicValRat p (B : ℚ) - 2 * e := by
        rw [padicValRat.mul (mul_ne_zero (by norm_num) hBq) hx0,
          padicValRat.mul (by norm_num) hBq, hp8, hx_val]
        ring
      have hnum_ne : Q.xCoord ^ 4 - 8 * (B : ℚ) * Q.xCoord ≠ 0 := by
        intro h0
        have heq0 : Q.xCoord ^ 4 = 8 * (B : ℚ) * Q.xCoord := sub_eq_zero.mp h0
        have hval_eq := congrArg (padicValRat p) heq0
        rw [hx4_val, h8Bx_val] at hval_eq
        linarith
      rw [padicValRat_sub_eq_min hp (pow_ne_zero 4 hx0) h8Bx_ne hnum_ne (by linarith),
        hx4_val, h8Bx_val, min_eq_left (by linarith)]
  rw [xCoord_add_self_short hQ h2Q,
    padicValRat.div (by
      intro h0; rw [h0, padicValRat.zero] at hnum_val; linarith)
      (mul_ne_zero (by norm_num) (pow_ne_zero 2 hy0)),
    hnum_val, padicValRat.mul (by norm_num) (pow_ne_zero 2 hy0),
    hp4, padicValRat.pow, hy_val, hx_val]
  ring

private lemma add_xCoord_formula_of_ne {B : ℚ}
    {Q₁ Q₂ : (shortWeierstrassCurve B).toAffine.Point}
    (hQ₁ : Q₁ ≠ 0) (hQ₂ : Q₂ ≠ 0) (hx_ne : Q₁.xCoord ≠ Q₂.xCoord) :
    (Q₁ + Q₂).xCoord =
      ((Q₂.yCoord - Q₁.yCoord) / (Q₂.xCoord - Q₁.xCoord)) ^ 2 - Q₁.xCoord - Q₂.xCoord := by
  conv_lhs => rw [← some_coords hQ₁, ← some_coords hQ₂]
  rw [add_of_X_ne hx_ne, xCoord_some, WeierstrassCurve.Affine.addX,
    WeierstrassCurve.Affine.slope_of_X_ne hx_ne]
  simp only [shortWeierstrassCurve, WeierstrassCurve.toAffine]
  have hdiff : Q₁.xCoord - Q₂.xCoord ≠ 0 := sub_ne_zero.mpr hx_ne
  have hdiff' : Q₂.xCoord - Q₁.xCoord ≠ 0 := sub_ne_zero.mpr hx_ne.symm
  field_simp [hdiff, hdiff']
  ring

private lemma add_xCoord_mul_dx_sq {B : ℚ}
    {Q₁ Q₂ : (shortWeierstrassCurve B).toAffine.Point}
    (hQ₁ : Q₁ ≠ 0) (hQ₂ : Q₂ ≠ 0) (hx_ne : Q₁.xCoord ≠ Q₂.xCoord) :
    (Q₁ + Q₂).xCoord * (Q₂.xCoord - Q₁.xCoord) ^ 2 =
      Q₁.xCoord * Q₂.xCoord * (Q₁.xCoord + Q₂.xCoord) + 2 * B - 2 * Q₁.yCoord * Q₂.yCoord := by
  have heq₁ := yCoord_sq_eq_xCoord_cube_add hQ₁
  have heq₂ := yCoord_sq_eq_xCoord_cube_add hQ₂
  have hdiff : Q₂.xCoord - Q₁.xCoord ≠ 0 := sub_ne_zero.mpr hx_ne.symm
  rw [add_xCoord_formula_of_ne hQ₁ hQ₂ hx_ne]
  field_simp [hdiff]
  linear_combination heq₁ + heq₂

private lemma add_xCoord_neg_of_lt_denom {B : ℤ} {p : ℕ} (hp : p.Prime) (hp_odd : p ≠ 2)
    {Q₁ Q₂ : (shortWeierstrassCurve (B : ℚ)).toAffine.Point}
    (hQ₁ : Q₁ ≠ 0) (hQ₂ : Q₂ ≠ 0) (hx_ne : Q₁.xCoord ≠ Q₂.xCoord)
    (hneg₁ : padicValRat p Q₁.xCoord < 0) (hneg₂ : padicValRat p Q₂.xCoord < 0)
    (hlt : multiplicity p (pointDenom Q₁) < multiplicity p (pointDenom Q₂)) :
    padicValRat p (Q₁ + Q₂).xCoord < 0 := by
  have inst : Fact p.Prime := ⟨hp⟩
  obtain ⟨he₁_pos, hx₁_val, hy₁_val⟩ := padicValRat_coords_of_neg hp hQ₁ hneg₁
  obtain ⟨he₂_pos, hx₂_val, hy₂_val⟩ := padicValRat_coords_of_neg hp hQ₂ hneg₂
  set e₁ : ℤ := (multiplicity p (pointDenom Q₁) : ℤ)
  set e₂ : ℤ := (multiplicity p (pointDenom Q₂) : ℤ)
  have he_lt : e₁ < e₂ := Int.ofNat_lt.mpr hlt
  have hx₁0 : Q₁.xCoord ≠ 0 := by intro h0; rw [h0, padicValRat.zero] at hx₁_val; linarith
  have hx₂0 : Q₂.xCoord ≠ 0 := by intro h0; rw [h0, padicValRat.zero] at hx₂_val; linarith
  have hy₁0 : Q₁.yCoord ≠ 0 := by intro h0; rw [h0, padicValRat.zero] at hy₁_val; linarith
  have hy₂0 : Q₂.yCoord ≠ 0 := by intro h0; rw [h0, padicValRat.zero] at hy₂_val; linarith
  have hp2 : padicValRat p (2 : ℚ) = 0 := padicValRat_two_eq_zero hp hp_odd
  have hdx_ne : Q₂.xCoord - Q₁.xCoord ≠ 0 := sub_ne_zero.mpr hx_ne.symm
  have hdx_val : padicValRat p (Q₂.xCoord - Q₁.xCoord) = -2 * e₂ := by
    rw [padicValRat_sub_eq_min hp hx₂0 hx₁0 hdx_ne (by linarith), hx₂_val, hx₁_val,
      min_eq_left (by linarith)]
  have hsx_ne : Q₁.xCoord + Q₂.xCoord ≠ 0 := by
    intro h0
    have heq := congrArg (padicValRat p) (eq_neg_of_add_eq_zero_left h0)
    rw [padicValRat.neg] at heq
    linarith
  have hsx_val : padicValRat p (Q₁.xCoord + Q₂.xCoord) = -2 * e₂ := by
    rw [padicValRat_add_eq_min hp hx₁0 hx₂0 hsx_ne (by linarith), hx₁_val, hx₂_val,
      min_eq_right (by linarith)]
  have ht1_ne : Q₁.xCoord * Q₂.xCoord * (Q₁.xCoord + Q₂.xCoord) ≠ 0 :=
    mul_ne_zero (mul_ne_zero hx₁0 hx₂0) hsx_ne
  have ht1_val : padicValRat p (Q₁.xCoord * Q₂.xCoord * (Q₁.xCoord + Q₂.xCoord)) =
      -2 * e₁ - 4 * e₂ := by
    rw [padicValRat.mul (mul_ne_zero hx₁0 hx₂0) hsx_ne,
      padicValRat.mul hx₁0 hx₂0, hx₁_val, hx₂_val, hsx_val]
    ring
  have ht2_ne : 2 * Q₁.yCoord * Q₂.yCoord ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) hy₁0) hy₂0
  have ht2_val : padicValRat p (2 * Q₁.yCoord * Q₂.yCoord) = -3 * e₁ - 3 * e₂ := by
    rw [padicValRat.mul (mul_ne_zero (by norm_num) hy₁0) hy₂0,
      padicValRat.mul (by norm_num) hy₁0, hp2, hy₁_val, hy₂_val]
    ring
  have ht12_ne : Q₁.xCoord * Q₂.xCoord * (Q₁.xCoord + Q₂.xCoord) + 2 * (B : ℚ) ≠ 0 := by
    by_cases hB : B = 0
    · simpa [hB] using ht1_ne
    · intro h0
      have heq := congrArg (padicValRat p) (eq_neg_of_add_eq_zero_left h0)
      have hB_nonneg : 0 ≤ padicValRat p (B : ℚ) := padicValRat_int_nonneg p B
      rw [padicValRat.neg, padicValRat.mul (by norm_num) (Int.cast_ne_zero.mpr hB), hp2] at heq
      linarith
  have ht12_val : padicValRat p (Q₁.xCoord * Q₂.xCoord * (Q₁.xCoord + Q₂.xCoord) + 2 * (B : ℚ)) =
      -2 * e₁ - 4 * e₂ := by
    by_cases hB : B = 0
    · simpa [hB] using ht1_val
    · have hBq : (B : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hB
      have h2B_val : padicValRat p (2 * (B : ℚ)) = padicValRat p (B : ℚ) := by
        rw [padicValRat.mul (by norm_num) hBq, hp2, zero_add]
      have hB_nonneg : 0 ≤ padicValRat p (B : ℚ) := padicValRat_int_nonneg p B
      rw [padicValRat_add_eq_min hp ht1_ne (mul_ne_zero (by norm_num) hBq) ht12_ne (by linarith),
        ht1_val, h2B_val, min_eq_left (by linarith)]
  have hrhs_ne : Q₁.xCoord * Q₂.xCoord * (Q₁.xCoord + Q₂.xCoord) + 2 * (B : ℚ) -
      2 * Q₁.yCoord * Q₂.yCoord ≠ 0 := by
    intro h0
    have heq := congrArg (padicValRat p) (sub_eq_zero.mp h0)
    linarith
  have hrhs_val : padicValRat p (Q₁.xCoord * Q₂.xCoord * (Q₁.xCoord + Q₂.xCoord) + 2 * (B : ℚ) -
      2 * Q₁.yCoord * Q₂.yCoord) = -2 * e₁ - 4 * e₂ := by
    rw [padicValRat_sub_eq_min hp ht12_ne ht2_ne hrhs_ne (by linarith),
      ht12_val, ht2_val, min_eq_left (by linarith)]
  have hmul_eq := add_xCoord_mul_dx_sq hQ₁ hQ₂ hx_ne
  have hx₃_ne : (Q₁ + Q₂).xCoord ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hmul_eq
    exact hrhs_ne hmul_eq.symm
  have hval_mul := congrArg (padicValRat p) hmul_eq
  rw [padicValRat.mul hx₃_ne (pow_ne_zero 2 hdx_ne), padicValRat.pow, hdx_val, hrhs_val] at hval_mul
  push_cast at hval_mul
  linarith

private lemma add_xCoord_neg_of_eq_denom_close {B : ℤ} {p : ℕ} (hp : p.Prime) (hp_odd : p ≠ 2)
    {Q₁ Q₂ : (shortWeierstrassCurve (B : ℚ)).toAffine.Point}
    (hQ₁ : Q₁ ≠ 0) (hQ₂ : Q₂ ≠ 0) (hx_ne : Q₁.xCoord ≠ Q₂.xCoord)
    (hneg₁ : padicValRat p Q₁.xCoord < 0)
    (hdx_gt : -2 * (multiplicity p (pointDenom Q₁) : ℤ) <
      padicValRat p (Q₂.xCoord - Q₁.xCoord))
    (hdy_gt : -3 * (multiplicity p (pointDenom Q₁) : ℤ) <
      padicValRat p (Q₂.yCoord - Q₁.yCoord)) :
    padicValRat p (Q₁ + Q₂).xCoord < 0 := by
  have inst : Fact p.Prime := ⟨hp⟩
  obtain ⟨he_pos, hx₁_val, hy₁_val⟩ := padicValRat_coords_of_neg hp hQ₁ hneg₁
  obtain ⟨e, he_def⟩ : ∃ e : ℤ, (multiplicity p (pointDenom Q₁) : ℤ) = e := ⟨_, rfl⟩
  rw [he_def] at he_pos hx₁_val hy₁_val hdx_gt hdy_gt
  have hx₁0 : Q₁.xCoord ≠ 0 := by intro h0; rw [h0, padicValRat.zero] at hx₁_val; linarith
  have hy₁0 : Q₁.yCoord ≠ 0 := by intro h0; rw [h0, padicValRat.zero] at hy₁_val; linarith
  have hp2 : padicValRat p (2 : ℚ) = 0 := padicValRat_two_eq_zero hp hp_odd
  set dx := Q₂.xCoord - Q₁.xCoord
  set dy := Q₂.yCoord - Q₁.yCoord
  have hdx_ne : dx ≠ 0 := sub_ne_zero.mpr hx_ne.symm
  have hdx_ge : -2 * e + 1 ≤ padicValRat p dx := by linarith
  have hdy_ge : -3 * e + 1 ≤ padicValRat p dy := by linarith
  have h2y₁_val : padicValRat p (2 * Q₁.yCoord) = -3 * e := by
    rw [padicValRat.mul (by norm_num) hy₁0, hp2, zero_add, hy₁_val]
  have hy_sum_eq : Q₂.yCoord + Q₁.yCoord = 2 * Q₁.yCoord + dy := by dsimp only [dy]; ring
  have hy_sum_ne : Q₂.yCoord + Q₁.yCoord ≠ 0 := by
    rw [hy_sum_eq]
    intro h0
    have heq := congrArg (padicValRat p) (eq_neg_of_add_eq_zero_left h0)
    rw [padicValRat.neg] at heq
    linarith
  have hy_sum_val : padicValRat p (Q₂.yCoord + Q₁.yCoord) = -3 * e := by
    by_cases hdy0 : dy = 0
    · rw [hy_sum_eq, hdy0, add_zero, h2y₁_val]
    · rw [hy_sum_eq, padicValRat_add_eq_min hp (mul_ne_zero (by norm_num) hy₁0) hdy0
        (by rwa [← hy_sum_eq]) (by linarith), h2y₁_val, min_eq_left (by linarith)]
  have heq₁ := yCoord_sq_eq_xCoord_cube_add hQ₁
  have heq₂ := yCoord_sq_eq_xCoord_cube_add hQ₂
  have hsecant : dy * (Q₂.yCoord + Q₁.yCoord) =
      dx * (Q₂.xCoord ^ 2 + Q₂.xCoord * Q₁.xCoord + Q₁.xCoord ^ 2) := by
    dsimp only [dx, dy]
    linear_combination heq₂ - heq₁
  have hprod_eq : (Q₁ + Q₂).xCoord * (Q₂.yCoord + Q₁.yCoord) ^ 2 =
      (Q₂.xCoord ^ 2 + Q₂.xCoord * Q₁.xCoord + Q₁.xCoord ^ 2) ^ 2 -
        (Q₁.xCoord + Q₂.xCoord) * (Q₂.yCoord + Q₁.yCoord) ^ 2 := by
    have hx₃_f := add_xCoord_formula_of_ne hQ₁ hQ₂ hx_ne
    have hmul : (Q₁ + Q₂).xCoord * (Q₂.xCoord - Q₁.xCoord) ^ 2 * (Q₂.yCoord + Q₁.yCoord) ^ 2 =
        (Q₂.xCoord - Q₁.xCoord) ^ 2 *
          ((Q₂.xCoord ^ 2 + Q₂.xCoord * Q₁.xCoord + Q₁.xCoord ^ 2) ^ 2 -
            (Q₁.xCoord + Q₂.xCoord) * (Q₂.yCoord + Q₁.yCoord) ^ 2) := by
      calc (Q₁ + Q₂).xCoord * (Q₂.xCoord - Q₁.xCoord) ^ 2 * (Q₂.yCoord + Q₁.yCoord) ^ 2
          = ((Q₁ + Q₂).xCoord + Q₁.xCoord + Q₂.xCoord) * (Q₂.xCoord - Q₁.xCoord) ^ 2 *
              (Q₂.yCoord + Q₁.yCoord) ^ 2 -
              (Q₁.xCoord + Q₂.xCoord) * (Q₂.xCoord - Q₁.xCoord) ^ 2 *
                (Q₂.yCoord + Q₁.yCoord) ^ 2 := by ring
        _ = (dy * (Q₂.yCoord + Q₁.yCoord)) ^ 2 -
              (Q₁.xCoord + Q₂.xCoord) * (Q₂.xCoord - Q₁.xCoord) ^ 2 *
                (Q₂.yCoord + Q₁.yCoord) ^ 2 := by
            rw [hx₃_f]
            dsimp only [dy]
            field_simp [hdx_ne]
            ring
        _ = (dx * (Q₂.xCoord ^ 2 + Q₂.xCoord * Q₁.xCoord + Q₁.xCoord ^ 2)) ^ 2 -
              (Q₁.xCoord + Q₂.xCoord) * (Q₂.xCoord - Q₁.xCoord) ^ 2 *
                (Q₂.yCoord + Q₁.yCoord) ^ 2 := by rw [hsecant]
        _ = (Q₂.xCoord - Q₁.xCoord) ^ 2 *
              ((Q₂.xCoord ^ 2 + Q₂.xCoord * Q₁.xCoord + Q₁.xCoord ^ 2) ^ 2 -
                (Q₁.xCoord + Q₂.xCoord) * (Q₂.yCoord + Q₁.yCoord) ^ 2) := by
            dsimp only [dx]; ring
    exact mul_left_cancel₀ (pow_ne_zero 2 hdx_ne) (by linear_combination hmul)
  set R1 := 6 * Q₁.xCoord ^ 2 * (3 * Q₁.xCoord + dx) +
    dx * (3 * Q₁.xCoord + dx) ^ 2 - (Q₂.yCoord + Q₁.yCoord) ^ 2
  set R2 := 8 * Q₁.xCoord * Q₁.yCoord + 2 * Q₁.xCoord * dy
  have hrhs_decomp :
      (Q₂.xCoord ^ 2 + Q₂.xCoord * Q₁.xCoord + Q₁.xCoord ^ 2) ^ 2 -
        (Q₁.xCoord + Q₂.xCoord) * (Q₂.yCoord + Q₁.yCoord) ^ 2 =
      (Q₁.xCoord ^ 4 - 8 * (B : ℚ) * Q₁.xCoord) + (dx * R1 - dy * R2) := by
    have hx₂_eq : Q₂.xCoord = Q₁.xCoord + dx := by dsimp only [dx]; ring
    have hy₂_eq : Q₂.yCoord = Q₁.yCoord + dy := by dsimp only [dy]; ring
    dsimp only [R1, R2]
    rw [hx₂_eq, hy₂_eq]
    linear_combination -8 * Q₁.xCoord * heq₁
  have hR_ge : dx * R1 - dy * R2 = 0 ∨ -8 * e + 1 ≤ padicValRat p (dx * R1 - dy * R2) := by
    have h3x_ge : 3 * Q₁.xCoord + dx = 0 ∨ -2 * e ≤ padicValRat p (3 * Q₁.xCoord + dx) := by
      by_cases h0 : 3 * Q₁.xCoord + dx = 0
      · exact Or.inl h0
      · right
        have h3_nonneg : 0 ≤ padicValRat p (3 : ℚ) := padicValRat_int_nonneg p 3
        have h3x : -2 * e ≤ padicValRat p (3 * Q₁.xCoord) := by
          rw [padicValRat.mul (by norm_num) hx₁0, hx₁_val]; linarith
        exact padicValRat_le_add hp h0 h3x (by linarith)
    have hR1_ge : R1 = 0 ∨ -6 * e ≤ padicValRat p R1 := by
      by_cases h0 : R1 = 0
      · exact Or.inl h0
      · right
        have ha_ge : 6 * Q₁.xCoord ^ 2 * (3 * Q₁.xCoord + dx) = 0 ∨
            -6 * e ≤ padicValRat p (6 * Q₁.xCoord ^ 2 * (3 * Q₁.xCoord + dx)) := by
          by_cases h3_ne : 3 * Q₁.xCoord + dx = 0
          · exact Or.inl (by simp [h3_ne])
          · right
            have h3v : -2 * e ≤ padicValRat p (3 * Q₁.xCoord + dx) := h3x_ge.resolve_left h3_ne
            have h6_nonneg : 0 ≤ padicValRat p (6 : ℚ) := padicValRat_int_nonneg p 6
            rw [padicValRat.mul (mul_ne_zero (by norm_num) (pow_ne_zero 2 hx₁0)) h3_ne,
              padicValRat.mul (by norm_num) (pow_ne_zero 2 hx₁0), padicValRat.pow, hx₁_val]
            push_cast
            linarith
        have hb_ge : dx * (3 * Q₁.xCoord + dx) ^ 2 = 0 ∨
            -6 * e ≤ padicValRat p (dx * (3 * Q₁.xCoord + dx) ^ 2) := by
          by_cases h3_ne : 3 * Q₁.xCoord + dx = 0
          · exact Or.inl (by simp [h3_ne])
          · right
            have h3v : -2 * e ≤ padicValRat p (3 * Q₁.xCoord + dx) := h3x_ge.resolve_left h3_ne
            rw [padicValRat.mul hdx_ne (pow_ne_zero 2 h3_ne), padicValRat.pow]
            push_cast
            linarith
        have hc_val : padicValRat p ((Q₂.yCoord + Q₁.yCoord) ^ 2) = -6 * e := by
          rw [padicValRat.pow, hy_sum_val]; ring
        have hab_ge : 6 * Q₁.xCoord ^ 2 * (3 * Q₁.xCoord + dx) + dx * (3 * Q₁.xCoord + dx) ^ 2 = 0 ∨
            -6 * e ≤ padicValRat p (6 * Q₁.xCoord ^ 2 * (3 * Q₁.xCoord + dx) +
              dx * (3 * Q₁.xCoord + dx) ^ 2) := by
          by_cases hab0 : 6 * Q₁.xCoord ^ 2 * (3 * Q₁.xCoord + dx) +
              dx * (3 * Q₁.xCoord + dx) ^ 2 = 0
          · exact Or.inl hab0
          · right
            rcases ha_ge with ha0 | hav
            · rw [ha0, zero_add] at hab0 ⊢
              exact hb_ge.resolve_left hab0
            · rcases hb_ge with hb0 | hbv
              · rw [hb0, add_zero]; exact hav
              · exact padicValRat_le_add hp hab0 hav hbv
        rcases hab_ge with hab0 | habv
        · dsimp only [R1]
          rw [hab0, zero_sub, padicValRat.neg, hc_val]
        · exact padicValRat_le_sub hp h0 habv (by linarith)
    have hdxR1_ge : dx * R1 = 0 ∨ -8 * e + 1 ≤ padicValRat p (dx * R1) := by
      by_cases hR1_ne : R1 = 0
      · exact Or.inl (by simp [hR1_ne])
      · right
        have hR1v : -6 * e ≤ padicValRat p R1 := hR1_ge.resolve_left hR1_ne
        rw [padicValRat.mul hdx_ne hR1_ne]; linarith
    have hdyR2_ge : dy * R2 = 0 ∨ -8 * e + 1 ≤ padicValRat p (dy * R2) := by
      by_cases hdyR20 : dy * R2 = 0
      · exact Or.inl hdyR20
      · right
        have hdy_ne : dy ≠ 0 := left_ne_zero_of_mul hdyR20
        have hR2_ne : R2 ≠ 0 := right_ne_zero_of_mul hdyR20
        have hR2_ge : -5 * e ≤ padicValRat p R2 := by
          have ha_val : padicValRat p (8 * Q₁.xCoord * Q₁.yCoord) = -5 * e := by
            rw [padicValRat.mul (mul_ne_zero (by norm_num) hx₁0) hy₁0,
              padicValRat.mul (by norm_num) hx₁0, hx₁_val, hy₁_val]
            have : (8 : ℚ) = 2 ^ 3 := by norm_num
            rw [this, padicValRat.pow, hp2]; ring
          have hb_val : padicValRat p (2 * Q₁.xCoord * dy) = -2 * e + padicValRat p dy := by
            rw [padicValRat.mul (mul_ne_zero (by norm_num) hx₁0) hdy_ne,
              padicValRat.mul (by norm_num) hx₁0, hp2, hx₁_val]; ring
          exact padicValRat_le_add hp hR2_ne (by linarith) (by linarith)
        rw [padicValRat.mul hdy_ne hR2_ne]; linarith
    by_cases h0 : dx * R1 - dy * R2 = 0
    · exact Or.inl h0
    · right
      rcases hdxR1_ge with h1 | h1v
      · rw [h1, zero_sub] at h0 ⊢
        rw [padicValRat.neg]
        exact hdyR2_ge.resolve_left (neg_ne_zero.mp h0)
      · rcases hdyR2_ge with h2 | h2v
        · rw [h2, sub_zero]; exact h1v
        · exact padicValRat_le_sub hp h0 h1v h2v
  have hmain_val : padicValRat p (Q₁.xCoord ^ 4 - 8 * (B : ℚ) * Q₁.xCoord) = -8 * e := by
    have hx4_val : padicValRat p (Q₁.xCoord ^ 4) = -8 * e := by
      rw [padicValRat.pow, hx₁_val]; ring
    by_cases hB : B = 0
    · simp [hB, hx4_val]
    · have hBq : (B : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hB
      have h8Bx_ne : 8 * (B : ℚ) * Q₁.xCoord ≠ 0 :=
        mul_ne_zero (mul_ne_zero (by norm_num) hBq) hx₁0
      have hB_nonneg : 0 ≤ padicValRat p (B : ℚ) := padicValRat_int_nonneg p B
      have h8Bx_val : padicValRat p (8 * (B : ℚ) * Q₁.xCoord) = padicValRat p (B : ℚ) - 2 * e := by
        rw [padicValRat.mul (mul_ne_zero (by norm_num) hBq) hx₁0,
          padicValRat.mul (by norm_num) hBq, hx₁_val]
        have : (8 : ℚ) = 2 ^ 3 := by norm_num
        rw [this, padicValRat.pow, hp2]; ring
      have hsub_ne : Q₁.xCoord ^ 4 - 8 * (B : ℚ) * Q₁.xCoord ≠ 0 := by
        intro h0
        have heq := congrArg (padicValRat p) (sub_eq_zero.mp h0)
        linarith
      rw [padicValRat_sub_eq_min hp (pow_ne_zero 4 hx₁0) h8Bx_ne hsub_ne (by linarith),
        hx4_val, h8Bx_val, min_eq_left (by linarith)]
  have hmain_ne : Q₁.xCoord ^ 4 - 8 * (B : ℚ) * Q₁.xCoord ≠ 0 := by
    intro h0; rw [h0, padicValRat.zero] at hmain_val; linarith
  have hrhs_val : padicValRat p ((Q₁.xCoord ^ 4 - 8 * (B : ℚ) * Q₁.xCoord) +
      (dx * R1 - dy * R2)) = -8 * e := by
    by_cases hR_ne : dx * R1 - dy * R2 = 0
    · rw [hR_ne, add_zero, hmain_val]
    · have hRv : -8 * e + 1 ≤ padicValRat p (dx * R1 - dy * R2) := hR_ge.resolve_left hR_ne
      have hsum_ne : (Q₁.xCoord ^ 4 - 8 * (B : ℚ) * Q₁.xCoord) + (dx * R1 - dy * R2) ≠ 0 := by
        intro h0
        have heq := congrArg (padicValRat p) (eq_neg_of_add_eq_zero_left h0)
        rw [padicValRat.neg] at heq
        linarith
      rw [padicValRat_add_eq_min hp hmain_ne hR_ne hsum_ne (by linarith),
        hmain_val, min_eq_left (by linarith)]
  rw [hrhs_decomp] at hprod_eq
  have hx₃_ne : (Q₁ + Q₂).xCoord ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hprod_eq
    have heq := congrArg (padicValRat p) hprod_eq
    rw [padicValRat.zero, hrhs_val] at heq
    linarith
  have hval_prod := congrArg (padicValRat p) hprod_eq
  rw [padicValRat.mul hx₃_ne (pow_ne_zero 2 hy_sum_ne), padicValRat.pow, hy_sum_val, hrhs_val]
    at hval_prod
  push_cast at hval_prod
  linarith

private lemma add_xCoord_neg_of_eq_denom_dx_eq {B : ℤ} {p : ℕ} (hp : p.Prime) (hp_odd : p ≠ 2)
    {Q₁ Q₂ : (shortWeierstrassCurve (B : ℚ)).toAffine.Point}
    (hQ₁ : Q₁ ≠ 0) (hQ₂ : Q₂ ≠ 0) (hx_ne : Q₁.xCoord ≠ Q₂.xCoord)
    (hneg₁ : padicValRat p Q₁.xCoord < 0) (hneg₂ : padicValRat p Q₂.xCoord < 0)
    (he_eq : (multiplicity p (pointDenom Q₁) : ℤ) = (multiplicity p (pointDenom Q₂) : ℤ))
    (hdx_eq : padicValRat p (Q₂.xCoord - Q₁.xCoord) =
      -2 * (multiplicity p (pointDenom Q₁) : ℤ)) :
    padicValRat p (Q₁ + Q₂).xCoord < 0 := by
  have inst : Fact p.Prime := ⟨hp⟩
  obtain ⟨he_pos, hx₁_val, hy₁_val⟩ := padicValRat_coords_of_neg hp hQ₁ hneg₁
  obtain ⟨_, hx₂_val_raw, hy₂_val_raw⟩ := padicValRat_coords_of_neg hp hQ₂ hneg₂
  obtain ⟨e, he_def⟩ : ∃ e : ℤ, (multiplicity p (pointDenom Q₁) : ℤ) = e := ⟨_, rfl⟩
  rw [he_def] at he_pos hx₁_val hy₁_val he_eq hdx_eq
  have hx₂_val : padicValRat p Q₂.xCoord = -2 * e := by
    rw [hx₂_val_raw, ← he_eq]
  have hy₂_val : padicValRat p Q₂.yCoord = -3 * e := by
    rw [hy₂_val_raw, ← he_eq]
  have hx₁0 : Q₁.xCoord ≠ 0 := by intro h0; rw [h0, padicValRat.zero] at hx₁_val; linarith
  have hx₂0 : Q₂.xCoord ≠ 0 := by intro h0; rw [h0, padicValRat.zero] at hx₂_val; linarith
  have hy₁0 : Q₁.yCoord ≠ 0 := by intro h0; rw [h0, padicValRat.zero] at hy₁_val; linarith
  have hy₂0 : Q₂.yCoord ≠ 0 := by intro h0; rw [h0, padicValRat.zero] at hy₂_val; linarith
  have hp2 : padicValRat p (2 : ℚ) = 0 := padicValRat_two_eq_zero hp hp_odd
  have hdx_ne : Q₂.xCoord - Q₁.xCoord ≠ 0 := sub_ne_zero.mpr hx_ne.symm
  by_contra hnonneg
  push Not at hnonneg
  have hmul_eq := add_xCoord_mul_dx_sq hQ₁ hQ₂ hx_ne
  set T1 := Q₁.xCoord * Q₂.xCoord * (Q₁.xCoord + Q₂.xCoord)
  set T2 := 2 * Q₁.yCoord * Q₂.yCoord
  have hT2_ne : T2 ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) hy₁0) hy₂0
  have hT2_val : padicValRat p T2 = -6 * e := by
    dsimp only [T2]
    rw [padicValRat.mul (mul_ne_zero (by norm_num) hy₁0) hy₂0,
      padicValRat.mul (by norm_num) hy₁0, hp2, hy₁_val, hy₂_val]
    ring
  have hlhs_ge : (Q₁ + Q₂).xCoord * (Q₂.xCoord - Q₁.xCoord) ^ 2 = 0 ∨
      -4 * e ≤ padicValRat p ((Q₁ + Q₂).xCoord * (Q₂.xCoord - Q₁.xCoord) ^ 2) := by
    by_cases hx₃0 : (Q₁ + Q₂).xCoord = 0
    · exact Or.inl (by simp [hx₃0])
    · right
      rw [padicValRat.mul hx₃0 (pow_ne_zero 2 hdx_ne), padicValRat.pow, hdx_eq]
      push_cast
      linarith
  have h2B_ge : 2 * (B : ℚ) = 0 ∨ 0 ≤ padicValRat p (2 * (B : ℚ)) := by
    by_cases hB : B = 0
    · exact Or.inl (by simp [hB])
    · right
      have hB_nonneg : 0 ≤ padicValRat p (B : ℚ) := padicValRat_int_nonneg p B
      rw [padicValRat.mul (by norm_num) (Int.cast_ne_zero.mpr hB), hp2]; linarith
  have hdiff_eq : T1 - T2 = (Q₁ + Q₂).xCoord * (Q₂.xCoord - Q₁.xCoord) ^ 2 - 2 * (B : ℚ) := by
    dsimp only [T1, T2]
    linarith [hmul_eq]
  have hdiff_ge : T1 - T2 = 0 ∨ -6 * e + 1 ≤ padicValRat p (T1 - T2) := by
    rw [hdiff_eq]
    by_cases h0 : (Q₁ + Q₂).xCoord * (Q₂.xCoord - Q₁.xCoord) ^ 2 - 2 * (B : ℚ) = 0
    · exact Or.inl h0
    · right
      rcases hlhs_ge with h1 | h1v
      · rw [h1, zero_sub] at h0 ⊢
        rw [padicValRat.neg]
        have := h2B_ge.resolve_left (neg_ne_zero.mp h0)
        linarith
      · rcases h2B_ge with h2 | h2v
        · rw [h2, sub_zero]; linarith
        · have := padicValRat_le_sub hp h0 h1v (by linarith); linarith
  have hT1_ge : T1 = 0 ∨ -6 * e ≤ padicValRat p T1 := by
    by_cases hT10 : T1 = 0
    · exact Or.inl hT10
    · right
      have hsx_ne : Q₁.xCoord + Q₂.xCoord ≠ 0 := by
        intro h0; apply hT10; dsimp only [T1]; rw [h0, mul_zero]
      have hsx_ge : -2 * e ≤ padicValRat p (Q₁.xCoord + Q₂.xCoord) :=
        padicValRat_le_add hp hsx_ne (by linarith) (by linarith)
      dsimp only [T1]
      rw [padicValRat.mul (mul_ne_zero hx₁0 hx₂0) hsx_ne, padicValRat.mul hx₁0 hx₂0,
        hx₁_val, hx₂_val]
      linarith
  have hsum_ge : T1 + T2 = 0 ∨ -6 * e ≤ padicValRat p (T1 + T2) := by
    by_cases h0 : T1 + T2 = 0
    · exact Or.inl h0
    · right
      rcases hT1_ge with h1 | h1v
      · rw [h1, zero_add, hT2_val]
      · exact padicValRat_le_add hp h0 h1v (by linarith)
  have hsq_diff_ge : T1 ^ 2 - T2 ^ 2 = 0 ∨ -12 * e + 1 ≤ padicValRat p (T1 ^ 2 - T2 ^ 2) := by
    have hfac : T1 ^ 2 - T2 ^ 2 = (T1 - T2) * (T1 + T2) := by ring
    rw [hfac]
    by_cases hd_ne : T1 - T2 = 0
    · exact Or.inl (by simp [hd_ne])
    · by_cases hs_ne : T1 + T2 = 0
      · exact Or.inl (by simp [hs_ne])
      · right
        have hdv : -6 * e + 1 ≤ padicValRat p (T1 - T2) := hdiff_ge.resolve_left hd_ne
        have hsv : -6 * e ≤ padicValRat p (T1 + T2) := hsum_ge.resolve_left hs_ne
        rw [padicValRat.mul hd_ne hs_ne]; linarith
  have heq₁ := yCoord_sq_eq_xCoord_cube_add hQ₁
  have heq₂ := yCoord_sq_eq_xCoord_cube_add hQ₂
  have hid : T1 ^ 2 - T2 ^ 2 =
      Q₁.xCoord ^ 2 * Q₂.xCoord ^ 2 * (Q₂.xCoord - Q₁.xCoord) ^ 2 -
        4 * (B : ℚ) * (Q₁.xCoord ^ 3 + Q₂.xCoord ^ 3 + (B : ℚ)) := by
    dsimp only [T1, T2]
    linear_combination -4 * Q₂.yCoord ^ 2 * heq₁ - 4 * (Q₁.xCoord ^ 3 + (B : ℚ)) * heq₂
  have hlead_ne : Q₁.xCoord ^ 2 * Q₂.xCoord ^ 2 * (Q₂.xCoord - Q₁.xCoord) ^ 2 ≠ 0 :=
    mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hx₁0) (pow_ne_zero 2 hx₂0)) (pow_ne_zero 2 hdx_ne)
  have hlead_val : padicValRat p (Q₁.xCoord ^ 2 * Q₂.xCoord ^ 2 * (Q₂.xCoord - Q₁.xCoord) ^ 2) =
      -12 * e := by
    rw [padicValRat.mul (mul_ne_zero (pow_ne_zero 2 hx₁0) (pow_ne_zero 2 hx₂0))
        (pow_ne_zero 2 hdx_ne),
      padicValRat.mul (pow_ne_zero 2 hx₁0) (pow_ne_zero 2 hx₂0),
      padicValRat.pow, padicValRat.pow, padicValRat.pow, hx₁_val, hx₂_val, hdx_eq]
    ring
  have htail_ge : 4 * (B : ℚ) * (Q₁.xCoord ^ 3 + Q₂.xCoord ^ 3 + (B : ℚ)) = 0 ∨
      -6 * e ≤ padicValRat p (4 * (B : ℚ) * (Q₁.xCoord ^ 3 + Q₂.xCoord ^ 3 + (B : ℚ))) := by
    by_cases h0 : 4 * (B : ℚ) * (Q₁.xCoord ^ 3 + Q₂.xCoord ^ 3 + (B : ℚ)) = 0
    · exact Or.inl h0
    · right
      have hB : B ≠ 0 := by intro hB0; apply h0; simp [hB0]
      have hBq : (B : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hB
      have hB_nonneg : 0 ≤ padicValRat p (B : ℚ) := padicValRat_int_nonneg p B
      have h4B_nonneg : 0 ≤ padicValRat p (4 * (B : ℚ)) := by
        rw [padicValRat.mul (by norm_num) hBq]
        have : (4 : ℚ) = 2 ^ 2 := by norm_num
        rw [this, padicValRat.pow, hp2]; linarith
      have hcub_ne : Q₁.xCoord ^ 3 + Q₂.xCoord ^ 3 + (B : ℚ) ≠ 0 := right_ne_zero_of_mul h0
      have hcub1_val : padicValRat p (Q₁.xCoord ^ 3) = -6 * e := by
        rw [padicValRat.pow, hx₁_val]; ring
      have hcub2_val : padicValRat p (Q₂.xCoord ^ 3) = -6 * e := by
        rw [padicValRat.pow, hx₂_val]; ring
      have hc12_ge : Q₁.xCoord ^ 3 + Q₂.xCoord ^ 3 = 0 ∨
          -6 * e ≤ padicValRat p (Q₁.xCoord ^ 3 + Q₂.xCoord ^ 3) := by
        by_cases hc12 : Q₁.xCoord ^ 3 + Q₂.xCoord ^ 3 = 0
        · exact Or.inl hc12
        · right; exact padicValRat_le_add hp hc12 (by linarith) (by linarith)
      have hcub_ge : -6 * e ≤ padicValRat p (Q₁.xCoord ^ 3 + Q₂.xCoord ^ 3 + (B : ℚ)) := by
        rcases hc12_ge with hc12 | hc12v
        · rw [hc12, zero_add]; linarith
        · exact padicValRat_le_add hp hcub_ne hc12v (by linarith)
      rw [padicValRat.mul (mul_ne_zero (by norm_num) hBq) hcub_ne]; linarith
  have hsq_val : padicValRat p (T1 ^ 2 - T2 ^ 2) = -12 * e := by
    rw [hid]
    by_cases ht_ne : 4 * (B : ℚ) * (Q₁.xCoord ^ 3 + Q₂.xCoord ^ 3 + (B : ℚ)) = 0
    · rw [ht_ne, sub_zero, hlead_val]
    · have htv : -6 * e ≤ padicValRat p (4 * (B : ℚ) * (Q₁.xCoord ^ 3 + Q₂.xCoord ^ 3 + (B : ℚ))) :=
        htail_ge.resolve_left ht_ne
      have hs_ne : Q₁.xCoord ^ 2 * Q₂.xCoord ^ 2 * (Q₂.xCoord - Q₁.xCoord) ^ 2 -
          4 * (B : ℚ) * (Q₁.xCoord ^ 3 + Q₂.xCoord ^ 3 + (B : ℚ)) ≠ 0 := by
        intro h0
        have heq := congrArg (padicValRat p) (sub_eq_zero.mp h0)
        linarith
      rw [padicValRat_sub_eq_min hp hlead_ne ht_ne hs_ne (by linarith),
        hlead_val, min_eq_left (by linarith)]
  rcases hsq_diff_ge with h0 | hv
  · rw [h0, padicValRat.zero] at hsq_val; linarith
  · linarith

private lemma add_xCoord_ne_neg_of_xCoord_ne {B : ℤ} {p : ℕ} (hp : p.Prime) (hp_odd : p ≠ 2)
    {Q₁ Q₂ : (shortWeierstrassCurve (B : ℚ)).toAffine.Point}
    (hQ₁ : Q₁ ≠ 0) (hQ₂ : Q₂ ≠ 0) (hx_ne : Q₁.xCoord ≠ Q₂.xCoord)
    (hneg₁ : padicValRat p Q₁.xCoord < 0) (hneg₂ : padicValRat p Q₂.xCoord < 0) :
    padicValRat p (Q₁ + Q₂).xCoord < 0 := by
  rcases lt_trichotomy (multiplicity p (pointDenom Q₁)) (multiplicity p (pointDenom Q₂)) with
    hlt | heq | hgt
  · exact add_xCoord_neg_of_lt_denom hp hp_odd hQ₁ hQ₂ hx_ne hneg₁ hneg₂ hlt
  · have inst : Fact p.Prime := ⟨hp⟩
    obtain ⟨he_pos, hx₁_val, hy₁_val⟩ := padicValRat_coords_of_neg hp hQ₁ hneg₁
    obtain ⟨_, hx₂_val_raw, hy₂_val_raw⟩ := padicValRat_coords_of_neg hp hQ₂ hneg₂
    obtain ⟨e, he_def⟩ : ∃ e : ℤ, (multiplicity p (pointDenom Q₁) : ℤ) = e := ⟨_, rfl⟩
    have he_eq' : e = (multiplicity p (pointDenom Q₂) : ℤ) := by
      rw [← he_def]; exact congrArg Nat.cast heq
    rw [he_def] at he_pos hx₁_val hy₁_val
    have hx₂_val : padicValRat p Q₂.xCoord = -2 * e := by
      rw [hx₂_val_raw, ← he_eq']
    have hy₂_val : padicValRat p Q₂.yCoord = -3 * e := by
      rw [hy₂_val_raw, ← he_eq']
    have hx_sub_ne : Q₂.xCoord - Q₁.xCoord ≠ 0 := sub_ne_zero.mpr hx_ne.symm
    have hy_sub_ne : Q₂.yCoord - Q₁.yCoord ≠ 0 := by
      intro h0
      have hy_eq : Q₂.yCoord = Q₁.yCoord := sub_eq_zero.mp h0
      have heq₁ := yCoord_sq_eq_xCoord_cube_add hQ₁
      have heq₂ := yCoord_sq_eq_xCoord_cube_add hQ₂
      rw [hy_eq] at heq₂
      have hcube_eq : Q₂.xCoord ^ 3 = Q₁.xCoord ^ 3 := by linarith
      have hdiff_factor : (Q₂.xCoord - Q₁.xCoord) *
          (Q₂.xCoord ^ 2 + Q₂.xCoord * Q₁.xCoord + Q₁.xCoord ^ 2) = 0 := by
        linear_combination hcube_eq
      have hx₁0 : Q₁.xCoord ≠ 0 := by intro h0; rw [h0, padicValRat.zero] at hx₁_val; linarith
      have hquad_ne : Q₂.xCoord ^ 2 + Q₂.xCoord * Q₁.xCoord + Q₁.xCoord ^ 2 ≠ 0 := by
        intro hq0
        have hsq : (2 * Q₂.xCoord + Q₁.xCoord) ^ 2 + 3 * Q₁.xCoord ^ 2 = 0 := by
          linear_combination 4 * hq0
        have h1 : 0 ≤ (2 * Q₂.xCoord + Q₁.xCoord) ^ 2 := sq_nonneg _
        have h2 : 0 < 3 * Q₁.xCoord ^ 2 := mul_pos (by norm_num) (sq_pos_of_ne_zero hx₁0)
        linarith
      exact hx_sub_ne ((mul_eq_zero.mp hdiff_factor).resolve_right hquad_ne)
    have hx_sub_ge : -2 * e ≤ padicValRat p (Q₂.xCoord - Q₁.xCoord) :=
      padicValRat_le_sub hp hx_sub_ne (by linarith) (by linarith)
    have hy_sub_ge : -3 * e ≤ padicValRat p (Q₂.yCoord - Q₁.yCoord) :=
      padicValRat_le_sub hp hy_sub_ne (by linarith) (by linarith)
    by_cases hdx_eq : padicValRat p (Q₂.xCoord - Q₁.xCoord) = -2 * e
    · exact add_xCoord_neg_of_eq_denom_dx_eq hp hp_odd hQ₁ hQ₂ hx_ne hneg₁ hneg₂
        (by rw [he_def]; exact he_eq') (by rw [he_def]; exact hdx_eq)
    · have hdx_gt : -2 * e < padicValRat p (Q₂.xCoord - Q₁.xCoord) := by omega
      by_cases hdy_eq : padicValRat p (Q₂.yCoord - Q₁.yCoord) = -3 * e
      · have hsl_lt : padicValRat p ((Q₂.yCoord - Q₁.yCoord) / (Q₂.xCoord - Q₁.xCoord)) < -e := by
          rw [padicValRat.div hy_sub_ne hx_sub_ne, hdy_eq]; linarith
        have hsl2_lt : padicValRat p (((Q₂.yCoord - Q₁.yCoord) / (Q₂.xCoord - Q₁.xCoord)) ^ 2) <
            -2 * e := by
          rw [padicValRat.pow]; push_cast; linarith
        have hx12_ge : Q₁.xCoord + Q₂.xCoord = 0 ∨
            -2 * e ≤ padicValRat p (Q₁.xCoord + Q₂.xCoord) := by
          by_cases h12 : Q₁.xCoord + Q₂.xCoord = 0
          · exact Or.inl h12
          · right; exact padicValRat_le_add hp h12 (by linarith) (by linarith)
        have hx₃_eq : (Q₁ + Q₂).xCoord =
            ((Q₂.yCoord - Q₁.yCoord) / (Q₂.xCoord - Q₁.xCoord)) ^ 2 - (Q₁.xCoord + Q₂.xCoord) := by
          linarith [add_xCoord_formula_of_ne hQ₁ hQ₂ hx_ne]
        rw [hx₃_eq]
        by_cases hs_ne : Q₁.xCoord + Q₂.xCoord = 0
        · rw [hs_ne, sub_zero]; linarith
        · have h12v : -2 * e ≤ padicValRat p (Q₁.xCoord + Q₂.xCoord) := hx12_ge.resolve_left hs_ne
          have hsub_ne' : ((Q₂.yCoord - Q₁.yCoord) / (Q₂.xCoord - Q₁.xCoord)) ^ 2 -
              (Q₁.xCoord + Q₂.xCoord) ≠ 0 := by
            intro h0
            have heq' := congrArg (padicValRat p) (sub_eq_zero.mp h0)
            linarith
          rw [padicValRat_sub_eq_min hp (pow_ne_zero 2 (div_ne_zero hy_sub_ne hx_sub_ne))
            hs_ne hsub_ne' (by linarith), min_eq_left (by linarith)]
          linarith
      · have hdy_gt : -3 * e < padicValRat p (Q₂.yCoord - Q₁.yCoord) := by omega
        exact add_xCoord_neg_of_eq_denom_close hp hp_odd hQ₁ hQ₂ hx_ne hneg₁
          (by rw [he_def]; exact hdx_gt) (by rw [he_def]; exact hdy_gt)
  · rw [add_comm]
    exact add_xCoord_neg_of_lt_denom hp hp_odd hQ₂ hQ₁ hx_ne.symm hneg₂ hneg₁ hgt

/-- **Subgroup closure of `E₁(ℚ, p)` under addition**: for any odd prime `p`, the kernel of
reduction `inKernelOfReduction B p` is closed under addition on `shortWeierstrassCurve (B : ℚ)`. -/
theorem inKernelOfReduction_add {B : ℤ} {p : ℕ} (hp : p.Prime) (hp_odd : p ≠ 2)
    {Q₁ Q₂ : (shortWeierstrassCurve (B : ℚ)).toAffine.Point}
    (h₁ : inKernelOfReduction B p Q₁) (h₂ : inKernelOfReduction B p Q₂) :
    inKernelOfReduction B p (Q₁ + Q₂) := by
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
            rw [padicValRat_xCoord_add_self_eq hp hp_odd hQ₁ hneg₁ hQ₁₂]
            exact hneg₁
          · exfalso; apply hQ₁₂; rw [hneg]; exact neg_add_cancel Q₂
        · exact add_xCoord_ne_neg_of_xCoord_ne hp hp_odd hQ₁ hQ₂ hx_eq hneg₁ hneg₂

/-- **Subgroup closure of `E₁(ℚ, p)` under `ℤ`-multiples**: if `Q ∈ E₁(ℚ, p)` for an odd prime
`p`, then `n • Q ∈ E₁(ℚ, p)` for every integer `n`. -/
theorem inKernelOfReduction_zsmul {B : ℤ} {p : ℕ} (hp : p.Prime) (hp_odd : p ≠ 2)
    {Q : (shortWeierstrassCurve (B : ℚ)).toAffine.Point}
    (hQ : inKernelOfReduction B p Q) (n : ℤ) :
    inKernelOfReduction B p (n • Q) := by
  have hnsmul : ∀ k : ℕ, inKernelOfReduction B p (k • Q) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [succ_nsmul]
      exact inKernelOfReduction_add hp hp_odd ih hQ
  rcases n with k | k
  · simpa using hnsmul k
  · rw [negSucc_zsmul, inKernelOfReduction_neg]
    exact hnsmul (k + 1)

end KernelOfReduction

end Papers.arxiv_2404_03970
