module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrej Dujella, Matija Kazalicki, Vinko
   Petričević, "Rational Diophantine sextuples with strong pair", arXiv:2403.17959v1,
   https://arxiv.org/abs/2403.17959v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_17959.Defs

import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Regularity of Quadruples and Quintuples on the Induced Elliptic Curve

This file establishes the symmetry and square-product properties of the regularity polynomials
$r_4$ and $r_5$, and proves the elliptic-curve characterizations of regularity on $E_{a,b,c}$
under standard Lean axioms.

## Main declarations
- `r4_comm_ab`, `r4_comm_bc`, `r4_comm_cd`: adjacent-transposition symmetries of $r_4$.
- `r5_comm_ab`, `r5_comm_bc`, `r5_comm_cd`, `r5_comm_de`: adjacent-transposition symmetries of
  $r_5$.
- `isSquare_mul_add_one_mul_of_r4_eq_zero`, `isSquare_prod_of_r5_eq_zero`: square-product
  consequences of vanishing regularity polynomials.
- `r4_eq_zero_iff_point_eq_pm_P_pm_S`: elliptic-curve characterization of $r_4(a, b, c, d) = 0$.
- `r5_eq_zero_iff_point_eq_pm_D_pm_S`: elliptic-curve characterization of $r_5(a, b, c, d, e) = 0$.
- `prop_regularity_a`, `prop_regularity_a_B`, `prop_regularity_b`: Proposition characterizing
  regularity of $(a, a, b, c)$, $(a, b, b, c)$, and $(a, a, b, b, c)$ in terms of $A, B, P, S$
  on $E_{a,b,c}$.

## Source correspondence
- Section 3 (`main.tex:209-237`), including Definition of regularity (`main.tex:209-214`) and
  Proposition `prop:regularity` (`main.tex:224-237`), of `arXiv:2403.17959v1`.
-/

public section

namespace Papers.arxiv_2403_17959

open WeierstrassCurve

/-! ### Symmetry and square properties of `r4` and `r5` -/

/-- The regularity polynomial `r4` is symmetric in its first two arguments. -/
theorem r4_comm_ab (a b c d : ℚ) : r4 b a c d = r4 a b c d :=
  PaperLib.diophantineRegQuadPoly_swap_ab 1 a b c d

/-- The regularity polynomial `r4` is symmetric in its middle two arguments. -/
theorem r4_comm_bc (a b c d : ℚ) : r4 a c b d = r4 a b c d :=
  PaperLib.diophantineRegQuadPoly_swap_bc 1 a b c d

/-- The regularity polynomial `r4` is symmetric in its last two arguments. -/
theorem r4_comm_cd (a b c d : ℚ) : r4 a b d c = r4 a b c d :=
  PaperLib.diophantineRegQuadPoly_swap_cd 1 a b c d

/-- The regularity polynomial `r5` is symmetric in its first two arguments. -/
theorem r5_comm_ab (a b c d e : ℚ) : r5 b a c d e = r5 a b c d e := by
  simp only [r5_def]
  ring

/-- The regularity polynomial `r5` is symmetric in its second and third arguments. -/
theorem r5_comm_bc (a b c d e : ℚ) : r5 a c b d e = r5 a b c d e := by
  simp only [r5_def]
  ring

/-- The regularity polynomial `r5` is symmetric in its third and fourth arguments. -/
theorem r5_comm_cd (a b c d e : ℚ) : r5 a b d c e = r5 a b c d e := by
  simp only [r5_def]
  ring

/-- The regularity polynomial `r5` is symmetric in its last two arguments. -/
theorem r5_comm_de (a b c d e : ℚ) : r5 a b c e d = r5 a b c d e := by
  simp only [r5_def]
  ring

/-- If `r4 a b c d = 0`, then `(a * b + 1) * (c * d + 1)` is a rational square. -/
theorem isSquare_mul_add_one_mul_of_r4_eq_zero {a b c d : ℚ} (h : r4 a b c d = 0) :
    IsSquare ((a * b + 1) * (c * d + 1)) := by
  rw [r4_def] at h
  refine ⟨(a + b - c - d) / 2, ?_⟩
  linarith [show 4 * ((a + b - c - d) / 2 * ((a + b - c - d) / 2)) = (a + b - c - d) ^ 2 by ring]

/-- If `r5 a b c d e = 0`, then `(a * b + 1) * (a * c + 1) * (b * c + 1) * (d * e + 1)` is a
rational square. -/
theorem isSquare_prod_of_r5_eq_zero {a b c d e : ℚ} (h : r5 a b c d e = 0) :
    IsSquare ((a * b + 1) * (a * c + 1) * (b * c + 1) * (d * e + 1)) := by
  rw [r5_def] at h
  refine ⟨(a * b * c * d * e + 2 * a * b * c + a + b + c - d - e) / 2, ?_⟩
  linarith [show 4 * ((a * b * c * d * e + 2 * a * b * c + a + b + c - d - e) / 2 *
      ((a * b * c * d * e + 2 * a * b * c + a + b + c - d - e) / 2)) =
      (a * b * c * d * e + 2 * a * b * c + a + b + c - d - e) ^ 2 by ring]

/-! ### Private elliptic-curve arithmetic helpers on `inducedCurve a b c` -/

private theorem inducedCurve_negY (a b c x y : ℚ) :
    (inducedCurve a b c).toAffine.negY x y = -y := by
  change -y - (inducedCurve a b c).a₁ * x - (inducedCurve a b c).a₃ = -y
  simp only [inducedCurve_a₁, inducedCurve_a₃]
  ring

private theorem yCoord_neg_inducedCurve {a b c : ℚ}
    {P : (inducedCurve a b c).toAffine.Point} (hP : P ≠ 0) :
    (-P).yCoord = -P.yCoord := by
  rw [WeierstrassCurve.Affine.Point.yCoord_neg hP, inducedCurve_negY]

private theorem add_ne_zero_of_xCoord_ne {a b c : ℚ}
    {P Q : (inducedCurve a b c).toAffine.Point} (hP : P ≠ 0) (hQ : Q ≠ 0)
    (hx : P.xCoord ≠ Q.xCoord) : P + Q ≠ 0 := by
  obtain ⟨x₁, y₁, h₁, rfl⟩ := WeierstrassCurve.Affine.Point.exists_eq_some_of_ne_zero hP
  obtain ⟨x₂, y₂, h₂, rfl⟩ := WeierstrassCurve.Affine.Point.exists_eq_some_of_ne_zero hQ
  simp only [WeierstrassCurve.Affine.Point.xCoord_some] at hx
  rw [WeierstrassCurve.Affine.Point.add_of_X_ne hx]
  exact WeierstrassCurve.Affine.Point.some_ne_zero _

private theorem xCoord_add_of_xCoord_ne {a b c : ℚ}
    {P Q : (inducedCurve a b c).toAffine.Point} (hP : P ≠ 0) (hQ : Q ≠ 0)
    (hx : P.xCoord ≠ Q.xCoord) :
    (P + Q).xCoord =
      ((P.yCoord - Q.yCoord) ^ 2 -
        (a * b + a * c + b * c + P.xCoord + Q.xCoord) * (P.xCoord - Q.xCoord) ^ 2) /
        (P.xCoord - Q.xCoord) ^ 2 := by
  obtain ⟨x₁, y₁, h₁, rfl⟩ := WeierstrassCurve.Affine.Point.exists_eq_some_of_ne_zero hP
  obtain ⟨x₂, y₂, h₂, rfl⟩ := WeierstrassCurve.Affine.Point.exists_eq_some_of_ne_zero hQ
  simp only [WeierstrassCurve.Affine.Point.xCoord_some,
    WeierstrassCurve.Affine.Point.yCoord_some] at hx ⊢
  rw [WeierstrassCurve.Affine.Point.add_of_X_ne hx, WeierstrassCurve.Affine.Point.xCoord_some,
    WeierstrassCurve.Affine.addX_of_X_ne hx]
  change ((y₁ - y₂) ^ 2 + (inducedCurve a b c).a₁ * (y₁ - y₂) * (x₁ - x₂) -
      ((inducedCurve a b c).a₂ + x₁ + x₂) * (x₁ - x₂) ^ 2) / (x₁ - x₂) ^ 2 = _
  simp only [inducedCurve_a₁, inducedCurve_a₂]
  ring

private theorem sub_ne_zero_of_xCoord_ne {a b c : ℚ}
    {P Q : (inducedCurve a b c).toAffine.Point} (hP : P ≠ 0) (hQ : Q ≠ 0)
    (hx : P.xCoord ≠ Q.xCoord) : P - Q ≠ 0 := by
  rw [sub_eq_add_neg]
  refine add_ne_zero_of_xCoord_ne hP (neg_ne_zero.mpr hQ) ?_
  rwa [WeierstrassCurve.Affine.Point.xCoord_neg]

private theorem xCoord_sub_of_xCoord_ne {a b c : ℚ}
    {P Q : (inducedCurve a b c).toAffine.Point} (hP : P ≠ 0) (hQ : Q ≠ 0)
    (hx : P.xCoord ≠ Q.xCoord) :
    (P - Q).xCoord =
      ((P.yCoord + Q.yCoord) ^ 2 -
        (a * b + a * c + b * c + P.xCoord + Q.xCoord) * (P.xCoord - Q.xCoord) ^ 2) /
        (P.xCoord - Q.xCoord) ^ 2 := by
  rw [sub_eq_add_neg, xCoord_add_of_xCoord_ne hP (neg_ne_zero.mpr hQ)
    (by rwa [WeierstrassCurve.Affine.Point.xCoord_neg])]
  rw [WeierstrassCurve.Affine.Point.xCoord_neg, yCoord_neg_inducedCurve hQ]
  ring

private theorem xCoord_eq_iff_eq_or_eq_neg {a b c : ℚ}
    {P Q : (inducedCurve a b c).toAffine.Point} (hP : P ≠ 0) (hQ : Q ≠ 0) :
    P.xCoord = Q.xCoord ↔ P = Q ∨ P = -Q := by
  constructor
  · exact WeierstrassCurve.Affine.Point.eq_or_eq_neg_of_xCoord_eq hP hQ
  · rintro (rfl | rfl)
    · rfl
    · exact WeierstrassCurve.Affine.Point.xCoord_neg Q

private theorem two_nsmul_ne_zero_of_yCoord_ne_zero {a b c : ℚ}
    {Q : (inducedCurve a b c).toAffine.Point} (hQ : Q ≠ 0) (hy : Q.yCoord ≠ 0) :
    (2 : ℕ) • Q ≠ 0 := by
  rw [two_nsmul]
  obtain ⟨x, y, hns, rfl⟩ := WeierstrassCurve.Affine.Point.exists_eq_some_of_ne_zero hQ
  simp only [WeierstrassCurve.Affine.Point.yCoord_some] at hy
  have hne : y ≠ (inducedCurve a b c).toAffine.negY x y := by
    rw [inducedCurve_negY]
    intro h
    apply hy
    linarith
  rw [WeierstrassCurve.Affine.Point.add_self_of_Y_ne hne]
  exact WeierstrassCurve.Affine.Point.some_ne_zero _

private theorem xCoord_two_nsmul_of_yCoord_ne_zero {a b c : ℚ}
    {Q : (inducedCurve a b c).toAffine.Point} (hQ : Q ≠ 0) (hy : Q.yCoord ≠ 0) :
    ((2 : ℕ) • Q).xCoord =
      let E := inducedCurve a b c
      (Q.xCoord ^ 4 - E.b₄ * Q.xCoord ^ 2 - 2 * E.b₆ * Q.xCoord - E.b₈) /
        (4 * Q.xCoord ^ 3 + E.b₂ * Q.xCoord ^ 2 + 2 * E.b₄ * Q.xCoord + E.b₆) := by
  rw [two_nsmul]
  obtain ⟨x, y, hns, rfl⟩ := WeierstrassCurve.Affine.Point.exists_eq_some_of_ne_zero hQ
  simp only [WeierstrassCurve.Affine.Point.xCoord_some,
    WeierstrassCurve.Affine.Point.yCoord_some] at hy ⊢
  have hne : y ≠ (inducedCurve a b c).toAffine.negY x y := by
    rw [inducedCurve_negY]
    intro h
    apply hy
    linarith
  rw [WeierstrassCurve.Affine.Point.add_self_of_Y_ne hne,
    WeierstrassCurve.Affine.Point.xCoord_some,
    WeierstrassCurve.Affine.addX_self_of_Y_ne hns.left hne]

private theorem yCoord_sq_eq {a b c : ℚ} {D : (inducedCurve a b c).toAffine.Point} (hD : D ≠ 0) :
    D.yCoord ^ 2 = (D.xCoord + a * b) * (D.xCoord + a * c) * (D.xCoord + b * c) :=
  (inducedCurve_equation_iff a b c D.xCoord D.yCoord).mp
    (WeierstrassCurve.Affine.Point.nonsingular_coords hD).left

private theorem sign_equiv_four {G : Type*} [AddCommGroup G] (A B S : G) :
    (A + B + S = 0 ∨ A + B - S = 0 ∨ A - B + S = 0 ∨ A - B - S = 0) ↔
      (B = A + S ∨ B = A - S ∨ B = -A + S ∨ B = -A - S) := by
  have h1 : A + B + S = 0 ↔ B = -A - S := by
    constructor <;> intro h
    · calc B = (A + B + S) - A - S := by abel
        _ = -A - S := by rw [h]; abel
    · rw [h]; abel
  have h2 : A + B - S = 0 ↔ B = -A + S := by
    constructor <;> intro h
    · calc B = (A + B - S) - A + S := by abel
        _ = -A + S := by rw [h]; abel
    · rw [h]; abel
  have h3 : A - B + S = 0 ↔ B = A + S := by
    constructor <;> intro h
    · calc B = A + S - (A - B + S) := by abel
        _ = A + S := by rw [h]; abel
    · rw [h]; abel
  have h4 : A - B - S = 0 ↔ B = A - S := by
    constructor <;> intro h
    · calc B = A - S - (A - B - S) := by abel
        _ = A - S := by rw [h]; abel
    · rw [h]; abel
  rw [h1, h2, h3, h4]
  tauto

/-! ### Elliptic-curve characterization of `r4(a, b, c, d) = 0` -/

/-- General elliptic-curve characterization of `r4(a, b, c, d) = 0` on `inducedCurve a b c`:
for any nonzero point `D` with `D.xCoord = d * (a * b * c)`, `r4 a b c d = 0` holds if and only
if `D = ±P ± S` for some choice of signs. -/
theorem r4_eq_zero_iff_point_eq_pm_P_pm_S {a b c r s t d : ℚ}
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hr : a * b + 1 = r ^ 2) (hs : a * c + 1 = s ^ 2) (ht : b * c + 1 = t ^ 2)
    {D : (inducedCurve a b c).toAffine.Point} (hD : D ≠ 0)
    (hxD : D.xCoord = d * (a * b * c)) :
    r4 a b c d = 0 ↔
      let P := pointP ha hb hc hab hac hbc
      let S := pointS ha hb hc hab hac hbc hr hs ht
      D = P + S ∨ D = P - S ∨ D = -P + S ∨ D = -P - S := by
  dsimp only
  set P := pointP ha hb hc hab hac hbc
  set S := pointS ha hb hc hab hac hbc hr hs ht
  have hP : P ≠ 0 := pointP_ne_zero ha hb hc hab hac hbc
  have hS : S ≠ 0 := pointS_ne_zero ha hb hc hab hac hbc hr hs ht
  have hxPS : P.xCoord ≠ S.xCoord := by
    simp only [P, S, xCoord_pointP, xCoord_pointS]
    norm_num
  have hPS_ne : P + S ≠ 0 := add_ne_zero_of_xCoord_ne hP hS hxPS
  have hPmS_ne : P - S ≠ 0 := sub_ne_zero_of_xCoord_ne hP hS hxPS
  have hx_add : (P + S).xCoord = (a * b * c - r * s * t) ^ 2 - (a * b + a * c + b * c + 1) := by
    rw [xCoord_add_of_xCoord_ne hP hS hxPS]
    simp only [P, S, xCoord_pointP, yCoord_pointP, xCoord_pointS, yCoord_pointS]
    ring
  have hx_sub : (P - S).xCoord = (a * b * c + r * s * t) ^ 2 - (a * b + a * c + b * c + 1) := by
    rw [xCoord_sub_of_xCoord_ne hP hS hxPS]
    simp only [P, S, xCoord_pointP, yCoord_pointP, xCoord_pointS, yCoord_pointS]
    ring
  have hid :
      (D.xCoord - (P + S).xCoord) * (D.xCoord - (P - S).xCoord) =
        (a * b * c) ^ 2 * r4 a b c d := by
    rw [hxD, hx_add, hx_sub, r4_def]
    have hrst : (r * s * t) ^ 2 = (a * b + 1) * (a * c + 1) * (b * c + 1) := by
      calc (r * s * t) ^ 2 = r ^ 2 * s ^ 2 * t ^ 2 := by ring
        _ = (a * b + 1) * (a * c + 1) * (b * c + 1) := by rw [← hr, ← hs, ← ht]
    calc
      (d * (a * b * c) - ((a * b * c - r * s * t) ^ 2 - (a * b + a * c + b * c + 1))) *
          (d * (a * b * c) - ((a * b * c + r * s * t) ^ 2 - (a * b + a * c + b * c + 1))) =
        (d * (a * b * c) + a * b + a * c + b * c + 1 - (a * b * c) ^ 2 - (r * s * t) ^ 2) ^ 2 -
          4 * (a * b * c) ^ 2 * (r * s * t) ^ 2 := by ring
      _ = (d * (a * b * c) + a * b + a * c + b * c + 1 - (a * b * c) ^ 2 -
            (a * b + 1) * (a * c + 1) * (b * c + 1)) ^ 2 -
          4 * (a * b * c) ^ 2 * ((a * b + 1) * (a * c + 1) * (b * c + 1)) := by rw [hrst]
      _ = (a * b * c) ^ 2 * ((a + b - c - d) ^ 2 - 4 * (a * b + 1) * (c * d + 1)) := by ring
  have habc : (a * b * c) ^ 2 ≠ 0 := pow_ne_zero 2 (mul_ne_zero (mul_ne_zero ha hb) hc)
  have hiff_x : r4 a b c d = 0 ↔ D.xCoord = (P + S).xCoord ∨ D.xCoord = (P - S).xCoord := by
    rw [← mul_eq_zero_iff_left habc, ← hid, mul_eq_zero, sub_eq_zero, sub_eq_zero]
  rw [hiff_x, xCoord_eq_iff_eq_or_eq_neg hD hPS_ne, xCoord_eq_iff_eq_or_eq_neg hD hPmS_ne]
  have hneg1 : -(P + S) = -P - S := by abel
  have hneg2 : -(P - S) = -P + S := by abel
  rw [hneg1, hneg2]
  tauto

/-- Characterization of regularity for `(a, a, b, c)` on `inducedCurve a b c`:
`r4 a a b c = 0` holds if and only if `A = ±P ± S` for some choice of signs. -/
theorem prop_regularity_a {a b c r s t u : ℚ}
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hr : a * b + 1 = r ^ 2) (hs : a * c + 1 = s ^ 2) (ht : b * c + 1 = t ^ 2)
    (hu : a ^ 2 + 1 = u ^ 2) :
    r4 a a b c = 0 ↔
      let A := pointA ha hb hc hab hac hbc hr hs hu
      let P := pointP ha hb hc hab hac hbc
      let S := pointS ha hb hc hab hac hbc hr hs ht
      A = P + S ∨ A = P - S ∨ A = -P + S ∨ A = -P - S := by
  have hsym : r4 a a b c = r4 a b c a := by
    rw [r4_comm_bc a b a c, r4_comm_cd a b c a]
  rw [hsym]
  exact r4_eq_zero_iff_point_eq_pm_P_pm_S ha hb hc hab hac hbc hr hs ht
    (pointA_ne_zero ha hb hc hab hac hbc hr hs hu)
    (xCoord_pointA ha hb hc hab hac hbc hr hs hu)

/-- Symmetric characterization of regularity for `(a, b, b, c)` on `inducedCurve a b c`:
`r4 a b b c = 0` holds if and only if `B = ±P ± S` for some choice of signs. -/
theorem prop_regularity_a_B {a b c r s t v : ℚ}
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hr : a * b + 1 = r ^ 2) (hs : a * c + 1 = s ^ 2) (ht : b * c + 1 = t ^ 2)
    (hv : b ^ 2 + 1 = v ^ 2) :
    r4 a b b c = 0 ↔
      let B := pointB ha hb hc hab hac hbc hr ht hv
      let P := pointP ha hb hc hab hac hbc
      let S := pointS ha hb hc hab hac hbc hr hs ht
      B = P + S ∨ B = P - S ∨ B = -P + S ∨ B = -P - S := by
  rw [r4_comm_cd a b c b]
  exact r4_eq_zero_iff_point_eq_pm_P_pm_S ha hb hc hab hac hbc hr hs ht
    (pointB_ne_zero ha hb hc hab hac hbc hr ht hv)
    (xCoord_pointB ha hb hc hab hac hbc hr ht hv)

/-! ### Elliptic-curve characterization of `r5(a, b, c, d, e) = 0` -/

/-- General elliptic-curve characterization of `r5(a, b, c, d, e) = 0` on `inducedCurve a b c`
when `D.xCoord ≠ S.xCoord` (i.e. `d * (a * b * c) ≠ 1`): `r5 a b c d e = 0` holds if and only if
`E = ±D ± S` for some choice of signs. -/
theorem r5_eq_zero_iff_point_eq_pm_D_pm_S {a b c r s t d e : ℚ}
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hr : a * b + 1 = r ^ 2) (hs : a * c + 1 = s ^ 2) (ht : b * c + 1 = t ^ 2)
    {D E : (inducedCurve a b c).toAffine.Point} (hD : D ≠ 0) (hE : E ≠ 0)
    (hxD : D.xCoord = d * (a * b * c)) (hxE : E.xCoord = e * (a * b * c))
    (hd1 : d * (a * b * c) ≠ 1) :
    r5 a b c d e = 0 ↔
      let S := pointS ha hb hc hab hac hbc hr hs ht
      E = D + S ∨ E = D - S ∨ E = -D + S ∨ E = -D - S := by
  dsimp only
  set S := pointS ha hb hc hab hac hbc hr hs ht
  have hS : S ≠ 0 := pointS_ne_zero ha hb hc hab hac hbc hr hs ht
  have hxDS : D.xCoord ≠ S.xCoord := by
    rw [hxD]
    simpa [S, xCoord_pointS] using hd1
  have hDS_ne : D + S ≠ 0 := add_ne_zero_of_xCoord_ne hD hS hxDS
  have hDmS_ne : D - S ≠ 0 := sub_ne_zero_of_xCoord_ne hD hS hxDS
  have hx_sub_ne : d * (a * b * c) - 1 ≠ 0 := sub_ne_zero.mpr hd1
  have hyD_sq :
      D.yCoord ^ 2 = (d * (a * b * c) + a * b) * (d * (a * b * c) + a * c) *
        (d * (a * b * c) + b * c) := by
    rw [← hxD]
    exact yCoord_sq_eq hD
  have hyS_sq : S.yCoord ^ 2 = (a * b + 1) * (a * c + 1) * (b * c + 1) := by
    simp only [S, yCoord_pointS]
    calc (r * s * t) ^ 2 = r ^ 2 * s ^ 2 * t ^ 2 := by ring
      _ = (a * b + 1) * (a * c + 1) * (b * c + 1) := by rw [← hr, ← hs, ← ht]
  have hx_add :
      (D + S).xCoord =
        ((D.yCoord - S.yCoord) ^ 2 -
          (a * b + a * c + b * c + d * (a * b * c) + 1) * (d * (a * b * c) - 1) ^ 2) /
          (d * (a * b * c) - 1) ^ 2 := by
    rw [xCoord_add_of_xCoord_ne hD hS hxDS, hxD]
    simp only [S, xCoord_pointS]
  have hx_sub :
      (D - S).xCoord =
        ((D.yCoord + S.yCoord) ^ 2 -
          (a * b + a * c + b * c + d * (a * b * c) + 1) * (d * (a * b * c) - 1) ^ 2) /
          (d * (a * b * c) - 1) ^ 2 := by
    rw [xCoord_sub_of_xCoord_ne hD hS hxDS, hxD]
    simp only [S, xCoord_pointS]
  have hpoly :
      (((e * (a * b * c) + a * b + a * c + b * c + d * (a * b * c) + 1) *
            (d * (a * b * c) - 1) ^ 2 - D.yCoord ^ 2 - S.yCoord ^ 2) ^ 2 -
          4 * D.yCoord ^ 2 * S.yCoord ^ 2) =
        (a * b * c) ^ 2 * (d * (a * b * c) - 1) ^ 2 * r5 a b c d e := by
    rw [hyD_sq, hyS_sq, r5_def]
    ring
  have hid :
      (E.xCoord - (D + S).xCoord) * (E.xCoord - (D - S).xCoord) * (d * (a * b * c) - 1) ^ 4 =
        (a * b * c) ^ 2 * (d * (a * b * c) - 1) ^ 2 * r5 a b c d e := by
    have hclear : ∀ x n₁ n₂ k : ℚ, k ≠ 0 →
        (x - n₁ / k ^ 2) * (x - n₂ / k ^ 2) * k ^ 4 = (x * k ^ 2 - n₁) * (x * k ^ 2 - n₂) := by
      intro x n₁ n₂ k hk
      field_simp [hk]
    rw [hxE, hx_add, hx_sub, hclear _ _ _ _ hx_sub_ne, ← hpoly]
    ring
  have hfac_ne : (a * b * c) ^ 2 * (d * (a * b * c) - 1) ^ 2 ≠ 0 :=
    mul_ne_zero (pow_ne_zero 2 (mul_ne_zero (mul_ne_zero ha hb) hc)) (pow_ne_zero 2 hx_sub_ne)
  have hpow4_ne : (d * (a * b * c) - 1) ^ 4 ≠ 0 := pow_ne_zero 4 hx_sub_ne
  have hiff_x : r5 a b c d e = 0 ↔ E.xCoord = (D + S).xCoord ∨ E.xCoord = (D - S).xCoord := by
    rw [← mul_eq_zero_iff_left hfac_ne, ← hid, mul_eq_zero_iff_right hpow4_ne,
      mul_eq_zero, sub_eq_zero, sub_eq_zero]
  rw [hiff_x, xCoord_eq_iff_eq_or_eq_neg hE hDS_ne, xCoord_eq_iff_eq_or_eq_neg hE hDmS_ne]
  have hneg1 : -(D + S) = -D - S := by abel
  have hneg2 : -(D - S) = -D + S := by abel
  rw [hneg1, hneg2]
  tauto

/-- Characterization of regularity for `(a, a, b, b, c)` on `inducedCurve a b c`:
`r5 a a b b c = 0` holds if and only if `A ± B ± S = 0` for some choice of signs. -/
theorem prop_regularity_b {a b c r s t u v : ℚ}
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hr : a * b + 1 = r ^ 2) (hs : a * c + 1 = s ^ 2) (ht : b * c + 1 = t ^ 2)
    (hu : a ^ 2 + 1 = u ^ 2) (hv : b ^ 2 + 1 = v ^ 2) :
    r5 a a b b c = 0 ↔
      let A := pointA ha hb hc hab hac hbc hr hs hu
      let B := pointB ha hb hc hab hac hbc hr ht hv
      let S := pointS ha hb hc hab hac hbc hr hs ht
      A + B + S = 0 ∨ A + B - S = 0 ∨ A - B + S = 0 ∨ A - B - S = 0 := by
  dsimp only
  set A := pointA ha hb hc hab hac hbc hr hs hu
  set B := pointB ha hb hc hab hac hbc hr ht hv
  set S := pointS ha hb hc hab hac hbc hr hs ht
  rw [sign_equiv_four A B S]
  by_cases ha1 : a * (a * b * c) = 1
  · have hA : A ≠ 0 := pointA_ne_zero ha hb hc hab hac hbc hr hs hu
    have hB : B ≠ 0 := pointB_ne_zero ha hb hc hab hac hbc hr ht hv
    have hS : S ≠ 0 := pointS_ne_zero ha hb hc hab hac hbc hr hs ht
    have hAS : A = S ∨ A = -S := by
      refine WeierstrassCurve.Affine.Point.eq_or_eq_neg_of_xCoord_eq hA hS ?_
      simp only [A, S, xCoord_pointA, xCoord_pointS, ha1]
    have hab1_ne : a * b + 1 ≠ 0 := by
      intro h0
      have h1 : a * b = -1 := by linarith
      have h2 : a * c = -1 := by nlinarith [ha1, h1]
      apply hbc
      exact mul_left_cancel₀ ha (by linarith)
    have hac1_ne : a * c + 1 ≠ 0 := by
      intro h0
      have h1 : a * c = -1 := by linarith
      have h2 : a * b = -1 := by nlinarith [ha1, h1]
      apply hbc
      exact mul_left_cancel₀ ha (by linarith)
    have hbc1_ne : b * c + 1 ≠ 0 := by
      intro h0
      have h1 : b * c = -1 := by linarith
      have h2 : a ^ 2 + 1 = 0 := by nlinarith [ha1, h1]
      nlinarith [sq_nonneg a]
    have hyS_ne : S.yCoord ≠ 0 := by
      simp only [S, yCoord_pointS]
      intro h0
      have hsq : (r * s * t) ^ 2 = 0 := by rw [h0]; ring
      have hprod : (a * b + 1) * (a * c + 1) * (b * c + 1) = 0 := by
        calc (a * b + 1) * (a * c + 1) * (b * c + 1) = r ^ 2 * s ^ 2 * t ^ 2 := by
              rw [hr, hs, ht]
          _ = (r * s * t) ^ 2 := by ring
          _ = 0 := hsq
      exact mul_ne_zero (mul_ne_zero hab1_ne hac1_ne) hbc1_ne hprod
    have h2S_ne : (2 : ℕ) • S ≠ 0 := two_nsmul_ne_zero_of_yCoord_ne_zero hS hyS_ne
    have h_rhs :
        (B = A + S ∨ B = A - S ∨ B = -A + S ∨ B = -A - S) ↔
          B = (2 : ℕ) • S ∨ B = -((2 : ℕ) • S) := by
      rcases hAS with hAS | hAS
      · rw [hAS]
        constructor
        · rintro (h | h | h | h)
          · left; rwa [two_nsmul]
          · exfalso; apply hB; rw [h]; abel
          · exfalso; apply hB; rw [h]; abel
          · right; rw [h, two_nsmul]; abel
        · rintro (h | h)
          · left; rwa [two_nsmul] at h
          · right; right; right; rw [h, two_nsmul]; abel
      · rw [hAS]
        constructor
        · rintro (h | h | h | h)
          · exfalso; apply hB; rw [h]; abel
          · right; rw [h, two_nsmul]; abel
          · left; rw [h, two_nsmul]; abel
          · exfalso; apply hB; rw [h]; abel
        · rintro (h | h)
          · right; right; left; rw [h, two_nsmul]; abel
          · right; left; rw [h, two_nsmul]; abel
    rw [h_rhs, ← xCoord_eq_iff_eq_or_eq_neg hB h2S_ne]
    have hc_eq : c = 1 / (a ^ 2 * b) := by
      have ha2b : a ^ 2 * b ≠ 0 := mul_ne_zero (pow_ne_zero 2 ha) hb
      rw [eq_div_iff ha2b]
      linarith [show c * (a ^ 2 * b) = a * (a * b * c) by ring]
    have ha2_pos : a ^ 2 + 1 ≠ 0 := by nlinarith [sq_nonneg a]
    have h_r5 :
        r5 a a b b c =
          -(a * b + 1) ^ 3 * (4 * a ^ 3 * b + 3 * a * b - 1) / (a ^ 4 * b ^ 2) := by
      rw [r5_def, hc_eq]
      field_simp [ha, hb]
      ring
    have h_x2S :
        B.xCoord - ((2 : ℕ) • S).xCoord =
          (a * b + 1) * (4 * a ^ 3 * b + 3 * a * b - 1) / (4 * a ^ 3 * b * (a ^ 2 + 1)) := by
      rw [xCoord_two_nsmul_of_yCoord_ne_zero hS hyS_ne]
      dsimp only
      have hden_eq :
          4 * S.xCoord ^ 3 + (inducedCurve a b c).b₂ * S.xCoord ^ 2 +
              2 * (inducedCurve a b c).b₄ * S.xCoord + (inducedCurve a b c).b₆ =
            4 * (a * b + 1) ^ 2 * (a ^ 2 + 1) / (a ^ 3 * b) := by
        simp only [S, xCoord_pointS, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
          WeierstrassCurve.b₆, inducedCurve_a₁, inducedCurve_a₂, inducedCurve_a₃,
          inducedCurve_a₄, inducedCurve_a₆, hc_eq]
        field_simp [ha, hb]
        ring
      rw [hden_eq]
      have hden_ne : 4 * (a * b + 1) ^ 2 * (a ^ 2 + 1) / (a ^ 3 * b) ≠ 0 :=
        div_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 hab1_ne)) ha2_pos)
          (mul_ne_zero (pow_ne_zero 3 ha) hb)
      suffices hdiv :
          (S.xCoord ^ 4 - (inducedCurve a b c).b₄ * S.xCoord ^ 2 -
              2 * (inducedCurve a b c).b₆ * S.xCoord - (inducedCurve a b c).b₈) /
            (4 * (a * b + 1) ^ 2 * (a ^ 2 + 1) / (a ^ 3 * b)) =
          B.xCoord - (a * b + 1) * (4 * a ^ 3 * b + 3 * a * b - 1) /
            (4 * a ^ 3 * b * (a ^ 2 + 1)) by
        linarith
      rw [div_eq_iff hden_ne]
      simp only [B, S, xCoord_pointB, xCoord_pointS, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
        WeierstrassCurve.b₈, inducedCurve_a₁, inducedCurve_a₂, inducedCurve_a₃, inducedCurve_a₄,
        inducedCurve_a₆, hc_eq]
      field_simp [ha, hb, ha2_pos]
      ring
    rw [h_r5, ← sub_eq_zero (a := B.xCoord), h_x2S]
    have hden1 : a ^ 4 * b ^ 2 ≠ 0 := mul_ne_zero (pow_ne_zero 4 ha) (pow_ne_zero 2 hb)
    have hden2 : 4 * a ^ 3 * b * (a ^ 2 + 1) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 3 ha)) hb) ha2_pos
    rw [div_eq_zero_iff, div_eq_zero_iff]
    simp only [hden1, hden2, or_false, mul_eq_zero, neg_eq_zero, pow_eq_zero_iff',
      hab1_ne, false_and, false_or]
  · have hsym : r5 a a b b c = r5 a b c a b := by
      calc r5 a a b b c = r5 a b a b c := r5_comm_bc a b a b c
        _ = r5 a b a c b := r5_comm_de a b a c b
        _ = r5 a b c a b := r5_comm_cd a b c a b
    rw [hsym]
    exact r5_eq_zero_iff_point_eq_pm_D_pm_S ha hb hc hab hac hbc hr hs ht
      (pointA_ne_zero ha hb hc hab hac hbc hr hs hu)
      (pointB_ne_zero ha hb hc hab hac hbc hr ht hv)
      (xCoord_pointA ha hb hc hab hac hbc hr hs hu)
      (xCoord_pointB ha hb hc hab hac hbc hr ht hv)
      ha1

end Papers.arxiv_2403_17959

end
