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

public import Papers.arxiv_2403_17959.CurveAndFamilies
public import Papers.arxiv_2403_17959.CurveIsomorphism
public import Papers.arxiv_2403_17959.Defs
public import Papers.arxiv_2403_17959.InducedCurve
public import Papers.arxiv_2403_17959.Regularity

import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Formula
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Family Isomorphisms and Numerical Examples

This module formalizes Section 6 ("Another view on families $\mathcal{F}_i$") and the numerical
examples from Sections 3 and 6 of `arXiv:2403.17959v1`:
- Proposition `prop:imrn` (`main.tex:341-348`) and its application to `W₁ = A + T₃` and
  `W₂ = B + T₂` (`main.tex:350`), together with exact coordinate formulas for `W₁`, `W₂`, and
  `B + T₃`.
- The Section 6 proposition (`main.tex:355-369`) on the isomorphism $\phi_{W_1}$, the three
  $2$-torsion images, the consequences (`main.tex:371-377`) that the induced triple is special
  with $P' + B' + S' = \mathcal{O}$ and $r_4(a', b', b', c') = 0$, and the erratum witness for
  the coordinate-ordering mismatch between `main.tex:334` and `main.tex:355`.
- All six transitions among the parametric families $\mathcal{F}_1, \mathcal{F}_2, \mathcal{F}_3$
  induced by $W_1$ and $W_2$ (`main.tex:381-385`).
- Full verification of the three introductory numerical examples (`main.tex:201-205, 219-220`),
  the explicit points and isomorphisms in Section 6 (`main.tex:388-399`), and the erratum witness
  that $(-119/128, -135/169)$ lies on $s_1 = 0$ rather than $C : p = 0$ (`main.tex:390`).

## Axioms
Every declaration in this module is proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Source correspondence
- Section 3 (`main.tex:199-205, 219-220`) and Section 6 (`main.tex:336-400`) of
  `arXiv:2403.17959v1`.

## Formalization Notes
- Comparing `main.tex:334` with `main.tex:355`: under the ordering fixed at `main.tex:334`, the
  coordinate matching $x(\phi_{W_1}(B + T_3)) / (a' b' c')$ is $c' = (a - b)/(ab + 1)$ rather
  than $b' = (a - c)/(ac + 1)$ (`counterexample_sec6_line334_ordering`).
- In the Section 6 example (`main.tex:390`), $(u_0, v_0) = (-119/128, -135/169)$ satisfies
  $s_1(u_0, v_0) = 0$ rather than $p(u_0, v_0) = 0$; its image $\sigma(u_0, v_0) =
  (-128/119, 135/169)$ lies on $C : p = 0$ and produces the negated triples
  (`counterexample_example_point_not_on_C`). See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2403_17959

open WeierstrassCurve
open WeierstrassCurve.Affine (Point)

/-! ### Private elliptic-curve and symmetry helpers -/

private lemma inducedCurve_toAffine_a₁ (a b c : ℚ) : (inducedCurve a b c).toAffine.a₁ = 0 :=
  inducedCurve_a₁ a b c

private lemma inducedCurve_toAffine_a₂ (a b c : ℚ) :
    (inducedCurve a b c).toAffine.a₂ = a * b + a * c + b * c :=
  inducedCurve_a₂ a b c

private lemma inducedCurve_negY (a b c x y : ℚ) :
    (inducedCurve a b c).toAffine.negY x y = -y := by
  simp [WeierstrassCurve.Affine.negY]

private lemma inducedCurve_swap_bc (a b c : ℚ) : inducedCurve a c b = inducedCurve a b c := by
  ext <;> simp [inducedCurve_a₁, inducedCurve_a₂, inducedCurve_a₃, inducedCurve_a₄,
    inducedCurve_a₆] <;> ring

private lemma inducedCurve_perm_cab (a b c : ℚ) : inducedCurve c a b = inducedCurve a b c := by
  ext <;> simp [inducedCurve_a₁, inducedCurve_a₂, inducedCurve_a₃, inducedCurve_a₄,
    inducedCurve_a₆] <;> ring

private lemma inducedCurve_perm_bca (a b c : ℚ) : inducedCurve b c a = inducedCurve a b c := by
  ext <;> simp [inducedCurve_a₁, inducedCurve_a₂, inducedCurve_a₃, inducedCurve_a₄,
    inducedCurve_a₆] <;> ring

private lemma inducedCurve_perm_cba (a b c : ℚ) : inducedCurve c b a = inducedCurve a b c := by
  ext <;> simp [inducedCurve_a₁, inducedCurve_a₂, inducedCurve_a₃, inducedCurve_a₄,
    inducedCurve_a₆] <;> ring

private lemma two_smul_ne_zero_of_yCoord_ne_zero {a b c : ℚ}
    {W : (inducedCurve a b c).toAffine.Point} (hW : W ≠ 0) (hy : W.yCoord ≠ 0) :
    2 • W ≠ 0 := by
  obtain ⟨x, y, hns, rfl⟩ := Point.exists_eq_some_of_ne_zero hW
  rw [Point.yCoord_some] at hy
  have hyne : y ≠ (inducedCurve a b c).toAffine.negY x y := by
    rw [inducedCurve_negY]; intro h; exact hy (by linarith)
  rw [two_nsmul, Point.add_self_of_Y_ne hyne]
  exact Point.some_ne_zero _

private lemma sq_add_one_ne_zero (x : ℚ) : x ^ 2 + 1 ≠ 0 := by positivity

private lemma ne_zero_of_sq_eq_sq_add_one {x u : ℚ} (hu : x ^ 2 + 1 = u ^ 2) : u ≠ 0 := by
  intro h; rw [h] at hu; nlinarith [sq_nonneg x]

private lemma ne_zero_of_sq_eq {x r : ℚ} (hr : x = r ^ 2) (hx : x ≠ 0) : r ≠ 0 := by
  intro h; rw [h] at hr; exact hx (by linarith)

/-! ### Proposition `prop:imrn` and explicit coordinates of $W_1$ and $W_2$ -/

/-- For a short-form Weierstrass curve $y^2 = x^3 + a_2 x^2 + a_4 x + \alpha^2$ over $\mathbb{Q}$
and nonzero points $Q, T$ with $Q + T \neq \mathcal{O}$, the quantity
$x(Q) x(T) x(Q + T) + \alpha^2$ is a rational square. -/
theorem prop_imrn {W : WeierstrassCurve ℚ} (ha₁ : W.a₁ = 0) (ha₃ : W.a₃ = 0)
    {α : ℚ} (ha₆ : W.a₆ = α ^ 2) {Q T : W.toAffine.Point}
    (hQ : Q ≠ 0) (hT : T ≠ 0) (hQT : Q + T ≠ 0) :
    IsSquare (Q.xCoord * T.xCoord * (Q + T).xCoord + α ^ 2) :=
  isSquare_xCoord_mul_add_sq ha₁ ha₃ ha₆ hQ hT hQT

/-- The point `W₁ = A + T₃` on `inducedCurve a b c` is nonzero. -/
@[simp] theorem pointW1_ne_zero {a b c r s u : ℚ}
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hr : a * b + 1 = r ^ 2) (hs : a * c + 1 = s ^ 2) (hu : a ^ 2 + 1 = u ^ 2) :
    pointW1 ha hb hc hab hac hbc hr hs hu ≠ 0 := by
  have hxne : a * (a * b * c) ≠ -(b * c) := fun h ↦
    mul_ne_zero (mul_ne_zero hb hc) (sq_add_one_ne_zero a) (by linarith)
  rw [pointW1_def, pointA_def, pointT3_def, Point.add_of_X_ne hxne]
  exact Point.some_ne_zero _

/-- Explicit $x$-coordinate formula for `W₁ = A + T₃` on `inducedCurve a b c`. -/
theorem xCoord_pointW1 {a b c r s u : ℚ}
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hr : a * b + 1 = r ^ 2) (hs : a * c + 1 = s ^ 2) (hu : a ^ 2 + 1 = u ^ 2) :
    (pointW1 ha hb hc hab hac hbc hr hs hu).xCoord =
      1 - (a * b + 1) * (a * c + 1) / (a ^ 2 + 1) := by
  have ha2 : a ^ 2 + 1 ≠ 0 := sq_add_one_ne_zero a
  have hxne : a * (a * b * c) ≠ -(b * c) := fun h ↦
    mul_ne_zero (mul_ne_zero hb hc) ha2 (by linarith)
  rw [pointW1_def, pointA_def, pointT3_def, Point.add_of_X_ne hxne, Point.xCoord_some]
  simp only [WeierstrassCurve.Affine.addX, WeierstrassCurve.Affine.slope_of_X_ne hxne,
    inducedCurve_toAffine_a₁, inducedCurve_toAffine_a₂]
  have hden : a * (a * b * c) - -(b * c) = b * c * (a ^ 2 + 1) := by ring
  have hsq : (a * b * c * (r * s * u)) ^ 2 =
      (a * b * c) ^ 2 * (a * b + 1) * (a * c + 1) * (a ^ 2 + 1) := by
    calc (a * b * c * (r * s * u)) ^ 2 = (a * b * c) ^ 2 * r ^ 2 * s ^ 2 * u ^ 2 := by ring
      _ = (a * b * c) ^ 2 * (a * b + 1) * (a * c + 1) * (a ^ 2 + 1) := by rw [← hr, ← hs, ← hu]
  rw [hden, show ((a * b * c * (r * s * u) - 0) / (b * c * (a ^ 2 + 1))) ^ 2 =
      a ^ 2 * (a * b + 1) * (a * c + 1) / (a ^ 2 + 1) by
    rw [sub_zero, div_pow, hsq]; field_simp [hb, hc, ha2]]
  field_simp [ha2]; ring

/-- Explicit square formula `1 - x(W₁) = (r * s / u) ^ 2`. -/
theorem one_sub_xCoord_pointW1 {a b c r s u : ℚ}
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hr : a * b + 1 = r ^ 2) (hs : a * c + 1 = s ^ 2) (hu : a ^ 2 + 1 = u ^ 2) :
    1 - (pointW1 ha hb hc hab hac hbc hr hs hu).xCoord = (r * s / u) ^ 2 := by
  rw [xCoord_pointW1 ha hb hc hab hac hbc hr hs hu, hr, hs, hu]
  have hu0 : u ≠ 0 := ne_zero_of_sq_eq_sq_add_one hu
  field_simp [hu0]; ring

/-- `1 - x(W₁)` is a rational square. -/
theorem isSquare_one_sub_xCoord_pointW1 {a b c r s u : ℚ}
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hr : a * b + 1 = r ^ 2) (hs : a * c + 1 = s ^ 2) (hu : a ^ 2 + 1 = u ^ 2) :
    IsSquare (1 - (pointW1 ha hb hc hab hac hbc hr hs hu).xCoord) :=
  ⟨r * s / u, by rw [one_sub_xCoord_pointW1 ha hb hc hab hac hbc hr hs hu, sq]⟩

/-- Explicit $y$-coordinate formula for `W₁ = A + T₃` on `inducedCurve a b c`. -/
theorem yCoord_pointW1 {a b c r s u : ℚ}
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hr : a * b + 1 = r ^ 2) (hs : a * c + 1 = s ^ 2) (hu : a ^ 2 + 1 = u ^ 2) :
    (pointW1 ha hb hc hab hac hbc hr hs hu).yCoord =
      -(a * r * s / u) * ((a - b) * (a - c) / (a ^ 2 + 1)) := by
  have ha2 : a ^ 2 + 1 ≠ 0 := sq_add_one_ne_zero a
  have hu0 : u ≠ 0 := ne_zero_of_sq_eq_sq_add_one hu
  have hxne : a * (a * b * c) ≠ -(b * c) := fun h ↦
    mul_ne_zero (mul_ne_zero hb hc) ha2 (by linarith)
  have hslope : (inducedCurve a b c).toAffine.slope (a * (a * b * c)) (-(b * c))
      (a * b * c * (r * s * u)) 0 = a * r * s / u := by
    rw [WeierstrassCurve.Affine.slope_of_X_ne hxne,
      show a * (a * b * c) - -(b * c) = b * c * u ^ 2 by rw [← hu]; ring]
    field_simp [hb, hc, hu0]; ring
  have haddx : (inducedCurve a b c).toAffine.addX (a * (a * b * c)) (-(b * c))
      ((inducedCurve a b c).toAffine.slope (a * (a * b * c)) (-(b * c))
        (a * b * c * (r * s * u)) 0) =
      1 - (a * b + 1) * (a * c + 1) / (a ^ 2 + 1) := by
    have h := xCoord_pointW1 ha hb hc hab hac hbc hr hs hu
    rw [pointW1_def, pointA_def, pointT3_def, Point.add_of_X_ne hxne, Point.xCoord_some] at h
    exact h
  rw [pointW1_def, pointA_def, pointT3_def, Point.add_of_X_ne hxne, Point.yCoord_some,
    WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negAddY, inducedCurve_negY,
    haddx, hslope]
  rw [show a * b * c * (r * s * u) = a * b * c * r * s * (a ^ 2 + 1) / u by
    field_simp [hu0]; rw [hu]]
  field_simp [ha2, hu0]; ring

/-- When `r ≠ 0` and `s ≠ 0`, `W₁ = A + T₃` is not $2$-torsion (`2 • W₁ ≠ 0`). -/
theorem two_smul_pointW1_ne_zero {a b c r s u : ℚ}
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hr : a * b + 1 = r ^ 2) (hs : a * c + 1 = s ^ 2) (hu : a ^ 2 + 1 = u ^ 2)
    (hr0 : r ≠ 0) (hs0 : s ≠ 0) :
    2 • pointW1 ha hb hc hab hac hbc hr hs hu ≠ 0 := by
  refine two_smul_ne_zero_of_yCoord_ne_zero (pointW1_ne_zero ha hb hc hab hac hbc hr hs hu) ?_
  rw [yCoord_pointW1 ha hb hc hab hac hbc hr hs hu]
  exact mul_ne_zero
    (neg_ne_zero.mpr (div_ne_zero (mul_ne_zero (mul_ne_zero ha hr0) hs0)
      (ne_zero_of_sq_eq_sq_add_one hu)))
    (div_ne_zero (mul_ne_zero (sub_ne_zero.mpr hab) (sub_ne_zero.mpr hac)) (sq_add_one_ne_zero a))

/-- The point `W₂ = B + T₂` on `inducedCurve a b c` is nonzero. -/
@[simp] theorem pointW2_ne_zero {a b c r t v : ℚ}
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hr : a * b + 1 = r ^ 2) (ht : b * c + 1 = t ^ 2) (hv : b ^ 2 + 1 = v ^ 2) :
    pointW2 ha hb hc hab hac hbc hr ht hv ≠ 0 := by
  have hxne : b * (a * b * c) ≠ -(a * c) := fun h ↦
    mul_ne_zero (mul_ne_zero ha hc) (sq_add_one_ne_zero b) (by linarith)
  rw [pointW2_def, pointB_def, pointT2_def, Point.add_of_X_ne hxne]
  exact Point.some_ne_zero _

/-- Explicit $x$-coordinate formula for `W₂ = B + T₂` on `inducedCurve a b c`. -/
theorem xCoord_pointW2 {a b c r t v : ℚ}
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hr : a * b + 1 = r ^ 2) (ht : b * c + 1 = t ^ 2) (hv : b ^ 2 + 1 = v ^ 2) :
    (pointW2 ha hb hc hab hac hbc hr ht hv).xCoord =
      1 - (a * b + 1) * (b * c + 1) / (b ^ 2 + 1) := by
  have hb2 : b ^ 2 + 1 ≠ 0 := sq_add_one_ne_zero b
  have hxne : b * (a * b * c) ≠ -(a * c) := fun h ↦
    mul_ne_zero (mul_ne_zero ha hc) hb2 (by linarith)
  rw [pointW2_def, pointB_def, pointT2_def, Point.add_of_X_ne hxne, Point.xCoord_some]
  simp only [WeierstrassCurve.Affine.addX, WeierstrassCurve.Affine.slope_of_X_ne hxne,
    inducedCurve_toAffine_a₁, inducedCurve_toAffine_a₂]
  have hden : b * (a * b * c) - -(a * c) = a * c * (b ^ 2 + 1) := by ring
  have hsq : (a * b * c * (r * t * v)) ^ 2 =
      (a * b * c) ^ 2 * (a * b + 1) * (b * c + 1) * (b ^ 2 + 1) := by
    calc (a * b * c * (r * t * v)) ^ 2 = (a * b * c) ^ 2 * r ^ 2 * t ^ 2 * v ^ 2 := by ring
      _ = (a * b * c) ^ 2 * (a * b + 1) * (b * c + 1) * (b ^ 2 + 1) := by rw [← hr, ← ht, ← hv]
  rw [hden, show ((a * b * c * (r * t * v) - 0) / (a * c * (b ^ 2 + 1))) ^ 2 =
      b ^ 2 * (a * b + 1) * (b * c + 1) / (b ^ 2 + 1) by
    rw [sub_zero, div_pow, hsq]; field_simp [ha, hc, hb2]]
  field_simp [hb2]; ring

/-- Explicit square formula `1 - x(W₂) = (r * t / v) ^ 2`. -/
theorem one_sub_xCoord_pointW2 {a b c r t v : ℚ}
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hr : a * b + 1 = r ^ 2) (ht : b * c + 1 = t ^ 2) (hv : b ^ 2 + 1 = v ^ 2) :
    1 - (pointW2 ha hb hc hab hac hbc hr ht hv).xCoord = (r * t / v) ^ 2 := by
  rw [xCoord_pointW2 ha hb hc hab hac hbc hr ht hv, hr, ht, hv]
  have hv0 : v ≠ 0 := ne_zero_of_sq_eq_sq_add_one hv
  field_simp [hv0]; ring

/-- `1 - x(W₂)` is a rational square. -/
theorem isSquare_one_sub_xCoord_pointW2 {a b c r t v : ℚ}
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hr : a * b + 1 = r ^ 2) (ht : b * c + 1 = t ^ 2) (hv : b ^ 2 + 1 = v ^ 2) :
    IsSquare (1 - (pointW2 ha hb hc hab hac hbc hr ht hv).xCoord) :=
  ⟨r * t / v, by rw [one_sub_xCoord_pointW2 ha hb hc hab hac hbc hr ht hv, sq]⟩

/-- Explicit $y$-coordinate formula for `W₂ = B + T₂` on `inducedCurve a b c`. -/
theorem yCoord_pointW2 {a b c r t v : ℚ}
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hr : a * b + 1 = r ^ 2) (ht : b * c + 1 = t ^ 2) (hv : b ^ 2 + 1 = v ^ 2) :
    (pointW2 ha hb hc hab hac hbc hr ht hv).yCoord =
      -(b * r * t / v) * ((b - a) * (b - c) / (b ^ 2 + 1)) := by
  have hb2 : b ^ 2 + 1 ≠ 0 := sq_add_one_ne_zero b
  have hv0 : v ≠ 0 := ne_zero_of_sq_eq_sq_add_one hv
  have hxne : b * (a * b * c) ≠ -(a * c) := fun h ↦
    mul_ne_zero (mul_ne_zero ha hc) hb2 (by linarith)
  have hslope : (inducedCurve a b c).toAffine.slope (b * (a * b * c)) (-(a * c))
      (a * b * c * (r * t * v)) 0 = b * r * t / v := by
    rw [WeierstrassCurve.Affine.slope_of_X_ne hxne,
      show b * (a * b * c) - -(a * c) = a * c * v ^ 2 by rw [← hv]; ring]
    field_simp [ha, hc, hv0]; ring
  have haddx : (inducedCurve a b c).toAffine.addX (b * (a * b * c)) (-(a * c))
      ((inducedCurve a b c).toAffine.slope (b * (a * b * c)) (-(a * c))
        (a * b * c * (r * t * v)) 0) =
      1 - (a * b + 1) * (b * c + 1) / (b ^ 2 + 1) := by
    have h := xCoord_pointW2 ha hb hc hab hac hbc hr ht hv
    rw [pointW2_def, pointB_def, pointT2_def, Point.add_of_X_ne hxne, Point.xCoord_some] at h
    exact h
  rw [pointW2_def, pointB_def, pointT2_def, Point.add_of_X_ne hxne, Point.yCoord_some,
    WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negAddY, inducedCurve_negY,
    haddx, hslope]
  rw [show a * b * c * (r * t * v) = a * b * c * r * t * (b ^ 2 + 1) / v by
    field_simp [hv0]; rw [hv]]
  field_simp [hb2, hv0]; ring

/-- When `r ≠ 0` and `t ≠ 0`, `W₂ = B + T₂` is not $2$-torsion (`2 • W₂ ≠ 0`). -/
theorem two_smul_pointW2_ne_zero {a b c r t v : ℚ}
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hr : a * b + 1 = r ^ 2) (ht : b * c + 1 = t ^ 2) (hv : b ^ 2 + 1 = v ^ 2)
    (hr0 : r ≠ 0) (ht0 : t ≠ 0) :
    2 • pointW2 ha hb hc hab hac hbc hr ht hv ≠ 0 := by
  refine two_smul_ne_zero_of_yCoord_ne_zero (pointW2_ne_zero ha hb hc hab hac hbc hr ht hv) ?_
  rw [yCoord_pointW2 ha hb hc hab hac hbc hr ht hv]
  exact mul_ne_zero
    (neg_ne_zero.mpr (div_ne_zero (mul_ne_zero (mul_ne_zero hb hr0) ht0)
      (ne_zero_of_sq_eq_sq_add_one hv)))
    (div_ne_zero (mul_ne_zero (sub_ne_zero.mpr hab.symm) (sub_ne_zero.mpr hbc))
      (sq_add_one_ne_zero b))

/-! ### Explicit `phiTriple`, $2$-torsion images, $B + T_3$, and the Section 6 proposition -/

/-- Closed formula for `phiTriple` at `W₁ = A + T₃` with square root `-(r * s / u)`. -/
theorem phiTriple_pointW1 {a b c r s u : ℚ}
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hr : a * b + 1 = r ^ 2) (hs : a * c + 1 = s ^ 2) (hu : a ^ 2 + 1 = u ^ 2)
    (hr0 : r ≠ 0) (hs0 : s ≠ 0) :
    phiTriple a b c (pointW1 ha hb hc hab hac hbc hr hs hu) (-(r * s / u)) =
      (a, (a - c) / (a * c + 1), (a - b) / (a * b + 1)) := by
  have ha2 : a ^ 2 + 1 ≠ 0 := sq_add_one_ne_zero a
  have hu0 : u ≠ 0 := ne_zero_of_sq_eq_sq_add_one hu
  have hab1 : a * b + 1 ≠ 0 := by rw [hr]; exact pow_ne_zero 2 hr0
  have hac1 : a * c + 1 ≠ 0 := by rw [hs]; exact pow_ne_zero 2 hs0
  have hab' : a - b ≠ 0 := sub_ne_zero.mpr hab
  have hac' : a - c ≠ 0 := sub_ne_zero.mpr hac
  have hx := xCoord_pointW1 ha hb hc hab hac hbc hr hs hu
  have hy := yCoord_pointW1 ha hb hc hab hac hbc hr hs hu
  simp only [phiTriple_def, hx, hy, Prod.mk.injEq]
  refine ⟨?_, ?_, ?_⟩
  · rw [show b * c + (1 - (a * b + 1) * (a * c + 1) / (a ^ 2 + 1)) =
        (a - b) * (a - c) / (a ^ 2 + 1) by field_simp [ha2]; ring]
    field_simp [ha2, hu0, hr0, hs0, hab', hac']
  · rw [show a * c + (1 - (a * b + 1) * (a * c + 1) / (a ^ 2 + 1)) =
        a * (a - b) * (a * c + 1) / (a ^ 2 + 1) by field_simp [ha2]; ring]
    field_simp [ha, ha2, hu0, hr0, hs0, hab', hac1]
  · rw [show a * b + (1 - (a * b + 1) * (a * c + 1) / (a ^ 2 + 1)) =
        a * (a - c) * (a * b + 1) / (a ^ 2 + 1) by field_simp [ha2]; ring]
    field_simp [ha, ha2, hu0, hr0, hs0, hac', hab1]

/-- Closed formula for `phiTriple` at `W₂ = B + T₂` with square root `r * t / v`. -/
theorem phiTriple_pointW2 {a b c r t v : ℚ}
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hr : a * b + 1 = r ^ 2) (ht : b * c + 1 = t ^ 2) (hv : b ^ 2 + 1 = v ^ 2)
    (hr0 : r ≠ 0) (ht0 : t ≠ 0) :
    phiTriple a b c (pointW2 ha hb hc hab hac hbc hr ht hv) (r * t / v) =
      ((c - b) / (b * c + 1), -b, (a - b) / (a * b + 1)) := by
  have hb2 : b ^ 2 + 1 ≠ 0 := sq_add_one_ne_zero b
  have hv0 : v ≠ 0 := ne_zero_of_sq_eq_sq_add_one hv
  have hab1 : a * b + 1 ≠ 0 := by rw [hr]; exact pow_ne_zero 2 hr0
  have hbc1 : b * c + 1 ≠ 0 := by rw [ht]; exact pow_ne_zero 2 ht0
  have hba' : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
  have hbc' : b - c ≠ 0 := sub_ne_zero.mpr hbc
  have hx := xCoord_pointW2 ha hb hc hab hac hbc hr ht hv
  have hy := yCoord_pointW2 ha hb hc hab hac hbc hr ht hv
  simp only [phiTriple_def, hx, hy, Prod.mk.injEq]
  refine ⟨?_, ?_, ?_⟩
  · rw [show b * c + (1 - (a * b + 1) * (b * c + 1) / (b ^ 2 + 1)) =
        b * (b - a) * (b * c + 1) / (b ^ 2 + 1) by field_simp [hb2]; ring]
    field_simp [hb, hb2, hv0, hr0, ht0, hba', hbc1]; ring
  · rw [show a * c + (1 - (a * b + 1) * (b * c + 1) / (b ^ 2 + 1)) =
        (b - a) * (b - c) / (b ^ 2 + 1) by field_simp [hb2]; ring]
    field_simp [hb2, hv0, hr0, ht0, hba', hbc']
  · rw [show a * b + (1 - (a * b + 1) * (b * c + 1) / (b ^ 2 + 1)) =
        b * (b - c) * (a * b + 1) / (b ^ 2 + 1) by field_simp [hb2]; ring]
    field_simp [hb, hb2, hv0, hr0, ht0, hbc', hab1]; ring

private lemma pointW1_k_sq {a b c r s u k : ℚ}
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hr : a * b + 1 = r ^ 2) (hs : a * c + 1 = s ^ 2) (hu : a ^ 2 + 1 = u ^ 2)
    (hk : k ≠ 0) (hkx : 1 - (pointW1 ha hb hc hab hac hbc hr hs hu).xCoord = k ^ 2) :
    k ^ 2 = (a * b + 1) * (a * c + 1) / (a ^ 2 + 1) ∧ a * b + 1 ≠ 0 ∧ a * c + 1 ≠ 0 := by
  have hk2 : k ^ 2 = (a * b + 1) * (a * c + 1) / (a ^ 2 + 1) := by
    rw [← hkx, xCoord_pointW1 ha hb hc hab hac hbc hr hs hu]; ring
  have hne : (a * b + 1) * (a * c + 1) ≠ 0 := fun h0 ↦
    pow_ne_zero 2 hk (by rw [hk2, h0, zero_div])
  exact ⟨hk2, (mul_ne_zero_iff.mp hne).1, (mul_ne_zero_iff.mp hne).2⟩

/-- Under $\phi_{W_1}$, the $2$-torsion point `T₁ = [-ab, 0]` has image $x$-coordinate
$-a(a - c)/(ac + 1)$. -/
theorem xCoord_phiAddEquiv_pointW1_T1 {a b c r s u k : ℚ}
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hr : a * b + 1 = r ^ 2) (hs : a * c + 1 = s ^ 2) (hu : a ^ 2 + 1 = u ^ 2)
    (h2W : 2 • pointW1 ha hb hc hab hac hbc hr hs hu ≠ 0)
    (hk : k ≠ 0) (hkx : 1 - (pointW1 ha hb hc hab hac hbc hr hs hu).xCoord = k ^ 2) :
    (phiAddEquiv h2W hk hkx (pointT1 ha hb hc hab hac hbc)).xCoord =
      -(a * (a - c) / (a * c + 1)) := by
  obtain ⟨hk2, hab1, hac1⟩ := pointW1_k_sq ha hb hc hab hac hbc hr hs hu hk hkx
  have ha2 := sq_add_one_ne_zero a
  rw [xCoord_phiAddEquiv_of_ne_zero h2W hk hkx (pointT1_ne_zero ha hb hc hab hac hbc),
    xCoord_pointT1, hk2]
  field_simp [ha2, hab1, hac1]; ring

/-- Under $\phi_{W_1}$, the $2$-torsion point `T₂ = [-ac, 0]` has image $x$-coordinate
$-a(a - b)/(ab + 1)$. -/
theorem xCoord_phiAddEquiv_pointW1_T2 {a b c r s u k : ℚ}
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hr : a * b + 1 = r ^ 2) (hs : a * c + 1 = s ^ 2) (hu : a ^ 2 + 1 = u ^ 2)
    (h2W : 2 • pointW1 ha hb hc hab hac hbc hr hs hu ≠ 0)
    (hk : k ≠ 0) (hkx : 1 - (pointW1 ha hb hc hab hac hbc hr hs hu).xCoord = k ^ 2) :
    (phiAddEquiv h2W hk hkx (pointT2 ha hb hc hab hac hbc)).xCoord =
      -(a * (a - b) / (a * b + 1)) := by
  obtain ⟨hk2, hab1, hac1⟩ := pointW1_k_sq ha hb hc hab hac hbc hr hs hu hk hkx
  have ha2 := sq_add_one_ne_zero a
  rw [xCoord_phiAddEquiv_of_ne_zero h2W hk hkx (pointT2_ne_zero ha hb hc hab hac hbc),
    xCoord_pointT2, hk2]
  field_simp [ha2, hab1, hac1]; ring

/-- Under $\phi_{W_1}$, the $2$-torsion point `T₃ = [-bc, 0]` has image $x$-coordinate
$-(a - b)(a - c)/((ab + 1)(ac + 1))$. -/
theorem xCoord_phiAddEquiv_pointW1_T3 {a b c r s u k : ℚ}
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hr : a * b + 1 = r ^ 2) (hs : a * c + 1 = s ^ 2) (hu : a ^ 2 + 1 = u ^ 2)
    (h2W : 2 • pointW1 ha hb hc hab hac hbc hr hs hu ≠ 0)
    (hk : k ≠ 0) (hkx : 1 - (pointW1 ha hb hc hab hac hbc hr hs hu).xCoord = k ^ 2) :
    (phiAddEquiv h2W hk hkx (pointT3 ha hb hc hab hac hbc)).xCoord =
      -((a - b) * (a - c) / ((a * b + 1) * (a * c + 1))) := by
  obtain ⟨hk2, hab1, hac1⟩ := pointW1_k_sq ha hb hc hab hac hbc hr hs hu hk hkx
  have ha2 := sq_add_one_ne_zero a
  set p1 := a * b + 1; set p2 := a * c + 1
  have hp1 : p1 ≠ 0 := hab1; have hp2 : p2 ≠ 0 := hac1
  rw [xCoord_phiAddEquiv_of_ne_zero h2W hk hkx (pointT3_ne_zero ha hb hc hab hac hbc),
    xCoord_pointT3, hk2]
  field_simp [ha2, hp1, hp2]; dsimp only [p1, p2]; ring

/-- When `r ≠ 0` (equivalently `ab + 1 ≠ 0`), `B + T₃` is nonzero on `inducedCurve a b c`. -/
theorem pointB_add_pointT3_ne_zero {a b c r t v : ℚ}
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hr : a * b + 1 = r ^ 2) (ht : b * c + 1 = t ^ 2) (hv : b ^ 2 + 1 = v ^ 2)
    (hr0 : r ≠ 0) :
    pointB ha hb hc hab hac hbc hr ht hv + pointT3 ha hb hc hab hac hbc ≠ 0 := by
  have hab1 : a * b + 1 ≠ 0 := by rw [hr]; exact pow_ne_zero 2 hr0
  have hxne : b * (a * b * c) ≠ -(b * c) := fun h ↦
    mul_ne_zero (mul_ne_zero hb hc) hab1 (by linarith)
  rw [pointB_def, pointT3_def, Point.add_of_X_ne hxne]
  exact Point.some_ne_zero _

/-- Explicit $x$-coordinate formula for `B + T₃` on `inducedCurve a b c`. -/
theorem xCoord_pointB_add_pointT3 {a b c r t v : ℚ}
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hr : a * b + 1 = r ^ 2) (ht : b * c + 1 = t ^ 2) (hv : b ^ 2 + 1 = v ^ 2)
    (hr0 : r ≠ 0) :
    (pointB ha hb hc hab hac hbc hr ht hv + pointT3 ha hb hc hab hac hbc).xCoord =
      a * (a - b ^ 2 * c - b - c) / (a * b + 1) := by
  have hab1 : a * b + 1 ≠ 0 := by rw [hr]; exact pow_ne_zero 2 hr0
  have hxne : b * (a * b * c) ≠ -(b * c) := fun h ↦
    mul_ne_zero (mul_ne_zero hb hc) hab1 (by linarith)
  rw [pointB_def, pointT3_def, Point.add_of_X_ne hxne, Point.xCoord_some]
  simp only [WeierstrassCurve.Affine.addX, WeierstrassCurve.Affine.slope_of_X_ne hxne,
    inducedCurve_toAffine_a₁, inducedCurve_toAffine_a₂]
  have hden : b * (a * b * c) - -(b * c) = b * c * (a * b + 1) := by ring
  have hsq : (a * b * c * (r * t * v)) ^ 2 =
      (a * b * c) ^ 2 * (a * b + 1) * (b * c + 1) * (b ^ 2 + 1) := by
    calc (a * b * c * (r * t * v)) ^ 2 = (a * b * c) ^ 2 * r ^ 2 * t ^ 2 * v ^ 2 := by ring
      _ = (a * b * c) ^ 2 * (a * b + 1) * (b * c + 1) * (b ^ 2 + 1) := by rw [← hr, ← ht, ← hv]
  rw [hden, show ((a * b * c * (r * t * v) - 0) / (b * c * (a * b + 1))) ^ 2 =
      a ^ 2 * (b * c + 1) * (b ^ 2 + 1) / (a * b + 1) by
    rw [sub_zero, div_pow, hsq]; field_simp [hb, hc, hab1]]
  field_simp [hab1]; ring

/-- For any choice of square root `k` of `1 - x(W₁)`, the induced triple
`T' = phiTriple a b c W₁ k` satisfies `T'.1 ^ 2 = a ^ 2` and
`T'.2.2 = x(φ_{W₁}(B + T₃)) / (T'.1 * T'.2.1 * T'.2.2)`. -/
theorem prop_sec6_W1_phiTriple {a b c r s t u v k : ℚ}
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hr : a * b + 1 = r ^ 2) (hs : a * c + 1 = s ^ 2) (ht : b * c + 1 = t ^ 2)
    (hu : a ^ 2 + 1 = u ^ 2) (hv : b ^ 2 + 1 = v ^ 2)
    (h2W : 2 • pointW1 ha hb hc hab hac hbc hr hs hu ≠ 0)
    (hk : k ≠ 0) (hkx : 1 - (pointW1 ha hb hc hab hac hbc hr hs hu).xCoord = k ^ 2) :
    let W₁ := pointW1 ha hb hc hab hac hbc hr hs hu
    let T' := phiTriple a b c W₁ k
    let B := pointB ha hb hc hab hac hbc hr ht hv
    let T₃ := pointT3 ha hb hc hab hac hbc
    T'.1 ^ 2 = a ^ 2 ∧
      T'.2.2 = (phiAddEquiv h2W hk hkx (B + T₃)).xCoord / (T'.1 * T'.2.1 * T'.2.2) := by
  dsimp only
  have ha2 : a ^ 2 + 1 ≠ 0 := sq_add_one_ne_zero a
  have hk_sq : k ^ 2 = (r * s / u) ^ 2 := by
    rw [← hkx, one_sub_xCoord_pointW1 ha hb hc hab hac hbc hr hs hu]
  have hrs_ne : r * s ≠ 0 := fun h0 ↦
    pow_ne_zero 2 hk (by rw [hk_sq, h0, zero_div]; ring)
  have hr0 : r ≠ 0 := (mul_ne_zero_iff.mp hrs_ne).1
  have hs0 : s ≠ 0 := (mul_ne_zero_iff.mp hrs_ne).2
  have hab1 : a * b + 1 ≠ 0 := by rw [hr]; exact pow_ne_zero 2 hr0
  have hac1 : a * c + 1 ≠ 0 := by rw [hs]; exact pow_ne_zero 2 hs0
  have hab' : a - b ≠ 0 := sub_ne_zero.mpr hab
  have hac' : a - c ≠ 0 := sub_ne_zero.mpr hac
  have hphi_x :
      (phiAddEquiv h2W hk hkx
        (pointB ha hb hc hab hac hbc hr ht hv + pointT3 ha hb hc hab hac hbc)).xCoord =
      a * (a - c) * (a - b) ^ 2 / ((a * c + 1) * (a * b + 1) ^ 2) := by
    rw [xCoord_phiAddEquiv_of_ne_zero h2W hk hkx
        (pointB_add_pointT3_ne_zero ha hb hc hab hac hbc hr ht hv hr0),
      xCoord_pointB_add_pointT3 ha hb hc hab hac hbc hr ht hv hr0,
      show k ^ 2 = (a * b + 1) * (a * c + 1) / (a ^ 2 + 1) by
        rw [← hkx, xCoord_pointW1 ha hb hc hab hac hbc hr hs hu]; ring]
    set p1 := a * b + 1
    set p2 := a * c + 1
    have hp1 : p1 ≠ 0 := hab1
    have hp2 : p2 ≠ 0 := hac1
    field_simp [ha2, hp1, hp2]
    dsimp only [p1, p2]; ring
  rw [hphi_x]
  have hT_base := phiTriple_pointW1 ha hb hc hab hac hbc hr hs hu hr0 hs0
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hk_sq with hpos | hneg
  · have hT : phiTriple a b c (pointW1 ha hb hc hab hac hbc hr hs hu) k =
        (-a, -((a - c) / (a * c + 1)), -((a - b) / (a * b + 1))) := by
      have hneg' := phiTriple_neg_k a b c (pointW1 ha hb hc hab hac hbc hr hs hu) (-(r * s / u))
      rw [neg_neg, hT_base] at hneg'
      simpa [hpos] using hneg'
    rw [hT]; refine ⟨by ring, ?_⟩; field_simp [ha, hab1, hac1, hab', hac']
  · have hT : phiTriple a b c (pointW1 ha hb hc hab hac hbc hr hs hu) k =
        (a, (a - c) / (a * c + 1), (a - b) / (a * b + 1)) := by simpa [hneg] using hT_base
    rw [hT]; refine ⟨rfl, ?_⟩; field_simp [ha, hab1, hac1, hab', hac']

/-- Swapped-ordering form of the Section 6 proposition: setting
`(a', b', c') = (a, (a - b)/(ab + 1), (a - c)/(ac + 1))`, we have `a' ^ 2 = a ^ 2`,
`inducedCurve T'.1 T'.2.1 T'.2.2 = inducedCurve a' b' c'`, and
`b' = x(φ_{W₁}(B + T₃)) / (a' * b' * c')`. -/
theorem prop_sec6_W1_swapped {a b c r s t u v : ℚ}
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hr : a * b + 1 = r ^ 2) (hs : a * c + 1 = s ^ 2) (ht : b * c + 1 = t ^ 2)
    (hu : a ^ 2 + 1 = u ^ 2) (hv : b ^ 2 + 1 = v ^ 2)
    (hr0 : r ≠ 0) (hs0 : s ≠ 0) :
    have h2W : 2 • pointW1 ha hb hc hab hac hbc hr hs hu ≠ 0 :=
      two_smul_pointW1_ne_zero ha hb hc hab hac hbc hr hs hu hr0 hs0
    have hk : -(r * s / u) ≠ 0 :=
      neg_ne_zero.mpr (div_ne_zero (mul_ne_zero hr0 hs0)
        (fun h ↦ by rw [h] at hu; nlinarith [sq_nonneg a]))
    have hkx : 1 - (pointW1 ha hb hc hab hac hbc hr hs hu).xCoord = (-(r * s / u)) ^ 2 := by
      rw [one_sub_xCoord_pointW1 ha hb hc hab hac hbc hr hs hu, neg_sq]
    let a' := a
    let b' := (a - b) / (a * b + 1)
    let c' := (a - c) / (a * c + 1)
    let T' := phiTriple a b c (pointW1 ha hb hc hab hac hbc hr hs hu) (-(r * s / u))
    a' ^ 2 = a ^ 2 ∧
      inducedCurve T'.1 T'.2.1 T'.2.2 = inducedCurve a' b' c' ∧
      b' = (phiAddEquiv h2W hk hkx
        (pointB ha hb hc hab hac hbc hr ht hv + pointT3 ha hb hc hab hac hbc)).xCoord /
          (a' * b' * c') := by
  intro h2W hk hkx
  dsimp only
  have hT := phiTriple_pointW1 ha hb hc hab hac hbc hr hs hu hr0 hs0
  have hmain := prop_sec6_W1_phiTriple ha hb hc hab hac hbc hr hs ht hu hv h2W hk hkx
  dsimp only at hmain
  refine ⟨rfl, ?_, ?_⟩
  · rw [hT]; exact inducedCurve_swap_bc a ((a - b) / (a * b + 1)) ((a - c) / (a * c + 1))
  · have h2 := hmain.2
    set X := (phiAddEquiv h2W hk hkx
      (pointB ha hb hc hab hac hbc hr ht hv + pointT3 ha hb hc hab hac hbc)).xCoord
    rw [hT] at h2
    simpa [mul_assoc, mul_left_comm, mul_comm] using h2

/-- Consequences of the Section 6 proposition: given a special triple `{a, b, c}` with
`A + B + S = 0`, the swapped induced triple `(a', b', c') = (a, (a - b)/(ab + 1), (a - c)/(ac + 1))`
is a special rational Diophantine triple, satisfies `r4 a' b' b' c' = 0`, and admits rational
points `B', S'` on `inducedCurve a' b' c'` with `x(B') = b' * (a' * b' * c')`, `x(S') = 1`,
`3 • S' = 0`, and `P' + B' + S' = 0`. -/
theorem prop_sec6_W1_special_and_regular {a b c r s t u v : ℚ}
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hr : a * b + 1 = r ^ 2) (hs : a * c + 1 = s ^ 2) (ht : b * c + 1 = t ^ 2)
    (hu : a ^ 2 + 1 = u ^ 2) (hv : b ^ 2 + 1 = v ^ 2)
    (hS : orderThreePoly a b c = 0)
    (hABS : pointA ha hb hc hab hac hbc hr hs hu + pointB ha hb hc hab hac hbc hr ht hv +
      pointS ha hb hc hab hac hbc hr hs ht = 0) :
    let a' := a
    let b' := (a - b) / (a * b + 1)
    let c' := (a - c) / (a * c + 1)
    IsSpecialTriple a' b' c' ∧ r4 a' b' b' c' = 0 ∧
      ∃ (hdist' : TripleDistinctNonzero (a', b', c')),
        let hd := (tripleDistinctNonzero_iff a' b' c').mp hdist'
        let P' := pointP hd.1 hd.2.1 hd.2.2.1 hd.2.2.2.1 hd.2.2.2.2.1 hd.2.2.2.2.2
        ∃ B' S' : (inducedCurve a' b' c').toAffine.Point,
          B' ≠ 0 ∧ B'.xCoord = b' * (a' * b' * c') ∧
          S' ≠ 0 ∧ S'.xCoord = 1 ∧ 3 • S' = 0 ∧ P' + B' + S' = 0 := by
  dsimp only
  obtain ⟨hab1, hac1, _⟩ := mul_add_one_ne_zero_of_orderThreePoly ha hb hc hab hac hbc hS
  have hr0 : r ≠ 0 := ne_zero_of_sq_eq hr hab1
  have hs0 : s ≠ 0 := ne_zero_of_sq_eq hs hac1
  have hu0 : u ≠ 0 := ne_zero_of_sq_eq_sq_add_one hu
  set W₁ := pointW1 ha hb hc hab hac hbc hr hs hu
  set k₁ : ℚ := -(r * s / u)
  have h2W : 2 • W₁ ≠ 0 := two_smul_pointW1_ne_zero ha hb hc hab hac hbc hr hs hu hr0 hs0
  have hk : k₁ ≠ 0 := neg_ne_zero.mpr (div_ne_zero (mul_ne_zero hr0 hs0) hu0)
  have hkx : 1 - W₁.xCoord = k₁ ^ 2 := by
    dsimp only [W₁, k₁]; rw [one_sub_xCoord_pointW1 ha hb hc hab hac hbc hr hs hu, neg_sq]
  have hWx_ne1 : W₁.xCoord ≠ 1 := fun h1 ↦
    pow_ne_zero 2 hk (by rw [← hkx, h1, sub_self])
  obtain ⟨_, htripT, hST, _, _⟩ := prop_phi_forward ha hb hc hab hac hbc hr hs ht hS
    (fun h ↦ hWx_ne1 (by rw [h, xCoord_pointS]))
    (fun h ↦ hWx_ne1 (by rw [h, Point.xCoord_neg, xCoord_pointS])) h2W hkx
  have hT_eq := phiTriple_pointW1 ha hb hc hab hac hbc hr hs hu hr0 hs0
  set b' : ℚ := (a - b) / (a * b + 1)
  set c' : ℚ := (a - c) / (a * c + 1)
  rw [hT_eq] at htripT hST
  rw [isRatDiophantineTriple_iff] at htripT
  obtain ⟨ha', hc', hb', hac', hab', hcb', ⟨s', hs'⟩, ⟨r', hr'⟩, ⟨t', ht'⟩⟩ := htripT
  have hbc' : b' ≠ c' := hcb'.symm
  have hr'' : a * b' + 1 = r' ^ 2 := by rw [hr']; ring
  have hs'' : a * c' + 1 = s' ^ 2 := by rw [hs']; ring
  have ht'' : b' * c' + 1 = t' ^ 2 := by rw [mul_comm, ht']; ring
  have hS' : orderThreePoly a b' c' = 0 := by
    rw [orderThreePoly_def] at hST ⊢; linear_combination hST
  have hspec' : IsSpecialTriple a b' c' := by
    rw [isSpecialTriple_iff, isRatDiophantineTriple_iff, isStrongElement_iff, isStrongElement_iff]
    refine ⟨⟨ha', hb', hc', hab', hac', hbc', ⟨r', hr'⟩, ⟨s', hs'⟩,
      ⟨t', by rw [mul_comm, ht']⟩⟩, ⟨u, by linarith [hu]⟩, ?_, hS'⟩
    refine ⟨u * v / (a * b + 1), ?_⟩
    have hsq : (u * v) ^ 2 = (a ^ 2 + 1) * (b ^ 2 + 1) := by
      calc (u * v) ^ 2 = u ^ 2 * v ^ 2 := by ring
        _ = (a ^ 2 + 1) * (b ^ 2 + 1) := by rw [← hu, ← hv]
    set p := a * b + 1
    have hp : p ≠ 0 := hab1
    change ((a - b) / p) ^ 2 + 1 = (u * v / p) * (u * v / p)
    field_simp [hp]; dsimp only [p]; linear_combination -hsq
  have hcurve_eq :
      inducedCurve (phiTriple a b c W₁ k₁).1 (phiTriple a b c W₁ k₁).2.1
        (phiTriple a b c W₁ k₁).2.2 = inducedCurve a b' c' := by
    rw [hT_eq]; exact inducedCurve_swap_bc a b' c'
  let ψ : (inducedCurve a b c).toAffine.Point ≃+ (inducedCurve a b' c').toAffine.Point :=
    (phiAddEquiv h2W hk hkx).trans
      (AddEquiv.cast (M := fun V : WeierstrassCurve ℚ ↦ V.toAffine.Point) hcurve_eq)
  have hψ_coords : ∀ Q : (inducedCurve a b c).toAffine.Point, Q ≠ 0 →
      (ψ Q).xCoord = (phiAddEquiv h2W hk hkx Q).xCoord ∧
      (ψ Q).yCoord = (phiAddEquiv h2W hk hkx Q).yCoord := by
    intro Q hQ
    have hφQ : phiAddEquiv h2W hk hkx Q ≠ 0 := fun h ↦
      hQ ((phiAddEquiv h2W hk hkx).injective (h.trans (map_zero _).symm))
    obtain ⟨x, y, hns, hQeq⟩ := Point.exists_eq_some_of_ne_zero hφQ
    simp only [ψ, AddEquiv.trans_apply, hQeq, AddEquiv.cast_apply, Point.cast_some hcurve_eq,
      Point.xCoord_some, Point.yCoord_some, and_self]
  set A := pointA ha hb hc hab hac hbc hr hs hu
  set B := pointB ha hb hc hab hac hbc hr ht hv
  set S := pointS ha hb hc hab hac hbc hr hs ht
  set T₃ := pointT3 ha hb hc hab hac hbc
  set P' := pointP ha' hb' hc' hab' hac' hbc'
  set B' := ψ (B + T₃)
  set S' := ψ S
  have hBT3_ne : B + T₃ ≠ 0 := pointB_add_pointT3_ne_zero ha hb hc hab hac hbc hr ht hv hr0
  have hB'_ne : B' ≠ 0 := fun h ↦ hBT3_ne (ψ.injective (h.trans (map_zero ψ).symm))
  have hS'_ne : S' ≠ 0 := fun h ↦
    pointS_ne_zero ha hb hc hab hac hbc hr hs ht (ψ.injective (h.trans (map_zero ψ).symm))
  have hψW₁ : ψ W₁ = P' := by
    have hW₁0 : W₁ ≠ 0 := pointW1_ne_zero ha hb hc hab hac hbc hr hs hu
    have hψW₁0 : ψ W₁ ≠ 0 := fun h ↦ hW₁0 (ψ.injective (h.trans (map_zero ψ).symm))
    have hφW₁ := phiAddEquiv_W ha hb hc hab hac hbc h2W hk hkx
    dsimp only at hφW₁
    refine Point.eq_of_coords hψW₁0 (pointP_ne_zero ha' hb' hc' hab' hac' hbc') ?_ ?_
    · rw [(hψ_coords W₁ hW₁0).1, hφW₁, xCoord_pointP, xCoord_pointP]
    · rw [(hψ_coords W₁ hW₁0).2, hφW₁, yCoord_pointP, yCoord_pointP, hT_eq]; ring
  have hB'x : B'.xCoord = b' * (a * b' * c') := by
    rw [(hψ_coords (B + T₃) hBT3_ne).1]
    have hsw := prop_sec6_W1_swapped ha hb hc hab hac hbc hr hs ht hu hv hr0 hs0
    dsimp only at hsw
    exact ((eq_div_iff (mul_ne_zero (mul_ne_zero ha' hb') hc')).mp hsw.2.2).symm
  have hS'x : S'.xCoord = 1 := by
    rw [(hψ_coords S (pointS_ne_zero ha hb hc hab hac hbc hr hs ht)).1]
    exact xCoord_phiAddEquiv_pointS ha hb hc hab hac hbc hr hs ht h2W hk hkx
  have h3S' : 3 • S' = 0 := by
    rw [← map_nsmul, (three_smul_pointS_eq_zero_iff ha hb hc hab hac hbc hr hs ht).mpr hS,
      map_zero]
  have hsum0 : P' + B' + S' = 0 := by
    have h2T3 : T₃ + T₃ = 0 := by
      rw [← two_nsmul]; exact two_smul_pointT3 ha hb hc hab hac hbc
    have hrew : W₁ + (B + T₃) + S = 0 := by
      rw [show W₁ = A + T₃ from pointW1_def ha hb hc hab hac hbc hr hs hu]
      calc (A + T₃) + (B + T₃) + S = (A + B + S) + (T₃ + T₃) := by abel
        _ = 0 := by rw [hABS, h2T3, add_zero]
    calc P' + B' + S' = ψ W₁ + ψ (B + T₃) + ψ S := by rw [hψW₁]
      _ = ψ (W₁ + (B + T₃) + S) := by rw [← map_add, ← map_add]
      _ = 0 := by rw [hrew, map_zero]
  have hr4_eq : r4 a b' b' c' = 0 := by
    rw [r4_comm_cd a b' c' b']
    refine (r4_eq_zero_iff_point_eq_pm_P_pm_S ha' hb' hc' hab' hac' hbc' hr'' hs'' ht''
      hB'_ne hB'x).mpr ?_
    dsimp only
    set S₀ := pointS ha' hb' hc' hab' hac' hbc' hr'' hs'' ht''
    rcases Point.eq_or_eq_neg_of_xCoord_eq hS'_ne
        (pointS_ne_zero ha' hb' hc' hab' hac' hbc' hr'' hs'' ht'')
        (by rw [hS'x, xCoord_pointS]) with hSe | hSe
    · right; right; right
      calc B' = (P' + B' + S') - P' - S' := by abel
        _ = -P' - S₀ := by rw [hsum0, hSe]; abel
    · right; right; left
      calc B' = (P' + B' + S') - P' - S' := by abel
        _ = -P' + S₀ := by rw [hsum0, hSe]; abel
  exact ⟨hspec', hr4_eq, (tripleDistinctNonzero_iff _ _ _).mpr ⟨ha', hb', hc', hab', hac', hbc'⟩,
    B', S', hB'_ne, hB'x, hS'_ne, hS'x, h3S', hsum0⟩

/-! ### All six transitions among $\mathcal{F}_1, \mathcal{F}_2, \mathcal{F}_3$ -/

private lemma familyF1_ab1_eq {u v : ℚ} (hdef : familyF1Defined u v) :
    let (a, b, _) := familyF1 u v
    a * b + 1 = (u * v + v + 1 - u) * (u * v - v + u + 1) /
      ((u - 1) * (u + 1) * ((v - 1) * (v + 1))) := by
  obtain ⟨hu, hv, _⟩ := (familyF1Defined_iff u v).mp hdef
  set d1 := (u - 1) * (u + 1); set d2 := (v - 1) * (v + 1)
  simp only [familyF1_def]
  change 2 * u / d1 * (2 * v / d2) + 1 = (u * v + v + 1 - u) * (u * v - v + u + 1) / (d1 * d2)
  field_simp [hu, hv]; dsimp only [d1, d2]; ring

private lemma familyF2_ab1_ac1_eq {u v : ℚ} (hdef : familyF2Defined u v) :
    let (a, b, c) := familyF2 u v
    a * b + 1 = (u ^ 2 + 1) ^ 2 * ((v - 1) * (v + 1)) /
        ((u - 1) * (u + 1) * (u * v + v + 1 - u) * (u * v - v + u + 1)) ∧
      a * c + 1 = (u ^ 2 + 1) ^ 2 * (-v + u * v - u - 1) ^ 2 /
        (((u - 1) * (u + 1)) ^ 2 * (u * v + v + 1 - u) ^ 2) := by
  obtain ⟨hu, h1, h2⟩ := (familyF2Defined_iff u v).mp hdef
  set d0 := (u - 1) * (u + 1); set e1 := u * v + v + 1 - u; set e2 := u * v - v + u + 1
  simp only [familyF2_def]
  constructor
  · change 2 * u / d0 * -(2 * (u - v) * (u * v + 1) / (e1 * e2)) + 1 =
      (u ^ 2 + 1) ^ 2 * ((v - 1) * (v + 1)) / (d0 * e1 * e2)
    field_simp [hu, h1, h2]; dsimp only [d0, e1, e2]; ring
  · change 2 * u / d0 * -(2 * e2 * (u ^ 3 * v - u ^ 3 - v - 1) / (d0 * e1 ^ 2)) + 1 =
      (u ^ 2 + 1) ^ 2 * (-v + u * v - u - 1) ^ 2 / (d0 ^ 2 * e1 ^ 2)
    field_simp [hu, h1]; dsimp only [d0, e1, e2]; ring

private lemma familyF3_ab1_ac1_eq {u v : ℚ} (hdef : familyF3Defined u v) :
    let (a, b, c) := familyF3 u v
    a * b + 1 = ((u - 1) * (u + 1)) * (v ^ 2 + 1) ^ 2 /
        ((v - 1) * (v + 1) * (u * v + v + 1 - u) * (u * v - v + u + 1)) ∧
      a * c + 1 = (v ^ 2 + 1) ^ 2 * (-v + u * v - u - 1) ^ 2 /
        (((v - 1) * (v + 1)) ^ 2 * (u * v - v + u + 1) ^ 2) := by
  obtain ⟨hv, h1, h2⟩ := (familyF3Defined_iff u v).mp hdef
  set d0 := (v - 1) * (v + 1); set e1 := u * v + v + 1 - u; set e2 := u * v - v + u + 1
  simp only [familyF3_def]
  constructor
  · change -(2 * v / d0) * -(2 * (u - v) * (u * v + 1) / (e1 * e2)) + 1 =
      (u - 1) * (u + 1) * (v ^ 2 + 1) ^ 2 / (d0 * e1 * e2)
    field_simp [hv, h1, h2]; dsimp only [d0, e1, e2]; ring
  · rw [show (u * v - v + u + 1) ^ 2 * (v + 1) * (v - 1) = e2 ^ 2 * d0 by
      dsimp only [d0, e2]; ring]
    change -(2 * v / d0) * (2 * e1 * (v ^ 3 * u - v ^ 3 - u - 1) / (e2 ^ 2 * d0)) + 1 =
      (v ^ 2 + 1) ^ 2 * (-v + u * v - u - 1) ^ 2 / (d0 ^ 2 * e2 ^ 2)
    field_simp [hv, h2]; dsimp only [d0, e1, e2]; ring

private lemma familyF1_W1_alg {u v : ℚ} (hdef1 : familyF1Defined u v)
    (hdef2 : familyF2Defined u v) :
    let (a, b, c) := familyF1 u v
    (a, (a - b) / (a * b + 1), (a - c) / (a * c + 1)) = familyF2 u v := by
  obtain ⟨hu, hv, hden⟩ := (familyF1Defined_iff u v).mp hdef1
  obtain ⟨_, h1, h2⟩ := (familyF2Defined_iff u v).mp hdef2
  set d1 := (u - 1) * (u + 1); set d2 := (v - 1) * (v + 1); set d3 := -v + u * v - u - 1
  set e1 := u * v + v + 1 - u; set e2 := u * v - v + u + 1
  simp only [familyF1_def, familyF2_def, Prod.mk.injEq]
  refine ⟨trivial, ?_, ?_⟩
  · change (2 * u / d1 - 2 * v / d2) / (2 * u / d1 * (2 * v / d2) + 1) =
      -(2 * (u - v) * (u * v + 1) / (e1 * e2))
    rw [show 2 * u / d1 * (2 * v / d2) + 1 = e1 * e2 / (d1 * d2) by
      field_simp [hu, hv]; dsimp only [d1, d2, e1, e2]; ring]
    field_simp [hu, hv, h1, h2]; dsimp only [d1, d2, e1, e2]; ring
  · rw [show 2 * (v - 1) * (v + 1) * (u - 1) * (u + 1) = 2 * d2 * d1 by
      dsimp only [d1, d2]; ring]
    change (2 * u / d1 - 2 * d2 * d1 / d3 ^ 2) / (2 * u / d1 * (2 * d2 * d1 / d3 ^ 2) + 1) =
      -(2 * e2 * (u ^ 3 * v - u ^ 3 - v - 1) / (d1 * e1 ^ 2))
    rw [show 2 * u / d1 * (2 * d2 * d1 / d3 ^ 2) + 1 = e1 ^ 2 / d3 ^ 2 by
      field_simp [hu, hden]; dsimp only [d1, d2, d3, e1]; ring]
    field_simp [hu, hden, h1]; dsimp only [d1, d2, d3, e1, e2]; ring

private lemma familyF1_W2_alg {u v : ℚ} (hdef1 : familyF1Defined u v)
    (hdef3 : familyF3Defined u v) :
    let (a, b, c) := familyF1 u v
    (-b, (a - b) / (a * b + 1), (c - b) / (b * c + 1)) = familyF3 u v := by
  obtain ⟨hu, hv, hden⟩ := (familyF1Defined_iff u v).mp hdef1
  obtain ⟨_, h1, h2⟩ := (familyF3Defined_iff u v).mp hdef3
  set d1 := (u - 1) * (u + 1); set d2 := (v - 1) * (v + 1); set d3 := -v + u * v - u - 1
  set e1 := u * v + v + 1 - u; set e2 := u * v - v + u + 1
  simp only [familyF1_def, familyF3_def, Prod.mk.injEq]
  refine ⟨trivial, ?_, ?_⟩
  · change (2 * u / d1 - 2 * v / d2) / (2 * u / d1 * (2 * v / d2) + 1) =
      -(2 * (u - v) * (u * v + 1) / (e1 * e2))
    rw [show 2 * u / d1 * (2 * v / d2) + 1 = e1 * e2 / (d1 * d2) by
      field_simp [hu, hv]; dsimp only [d1, d2, e1, e2]; ring]
    field_simp [hu, hv, h1, h2]; dsimp only [d1, d2, e1, e2]; ring
  · rw [show 2 * (v - 1) * (v + 1) * (u - 1) * (u + 1) = 2 * d2 * d1 by dsimp only [d1, d2]; ring,
      show (u * v - v + u + 1) ^ 2 * (v + 1) * (v - 1) = e2 ^ 2 * d2 by dsimp only [d2, e2]; ring]
    change (2 * d2 * d1 / d3 ^ 2 - 2 * v / d2) / (2 * v / d2 * (2 * d2 * d1 / d3 ^ 2) + 1) =
      2 * e1 * (v ^ 3 * u - v ^ 3 - u - 1) / (e2 ^ 2 * d2)
    rw [show 2 * v / d2 * (2 * d2 * d1 / d3 ^ 2) + 1 = e2 ^ 2 / d3 ^ 2 by
      field_simp [hv, hden]; dsimp only [d1, d2, d3, e2]; ring]
    field_simp [hv, hden, h2]; dsimp only [d1, d2, d3, e1, e2]; ring

private lemma familyF2_W1_alg {u v : ℚ} (hdef2 : familyF2Defined u v)
    (hdef1 : familyF1Defined u v) :
    let (a, b, c) := familyF2 u v
    (a, (a - b) / (a * b + 1), (a - c) / (a * c + 1)) = familyF1 u v := by
  obtain ⟨hu, hv, hden⟩ := (familyF1Defined_iff u v).mp hdef1
  obtain ⟨_, h1, h2⟩ := (familyF2Defined_iff u v).mp hdef2
  have hu2 : u ^ 2 + 1 ≠ 0 := sq_add_one_ne_zero u
  set d1 := (u - 1) * (u + 1); set d2 := (v - 1) * (v + 1); set d3 := -v + u * v - u - 1
  set e1 := u * v + v + 1 - u; set e2 := u * v - v + u + 1; set q := u ^ 2 + 1
  simp only [familyF2_def, familyF1_def, Prod.mk.injEq]
  refine ⟨trivial, ?_, ?_⟩
  · change (2 * u / d1 - -(2 * (u - v) * (u * v + 1) / (e1 * e2))) /
      (2 * u / d1 * -(2 * (u - v) * (u * v + 1) / (e1 * e2)) + 1) = 2 * v / d2
    rw [show 2 * u / d1 * -(2 * (u - v) * (u * v + 1) / (e1 * e2)) + 1 =
        q ^ 2 * d2 / (d1 * e1 * e2) by
      field_simp [hu, h1, h2]; dsimp only [d1, d2, e1, e2, q]; ring]
    field_simp [hu, hv, h1, h2, hu2]; dsimp only [d1, d2, e1, e2, q]; ring
  · rw [show 2 * (v - 1) * (v + 1) * (u - 1) * (u + 1) = 2 * d2 * d1 by
      dsimp only [d1, d2]; ring]
    change (2 * u / d1 - -(2 * e2 * (u ^ 3 * v - u ^ 3 - v - 1) / (d1 * e1 ^ 2))) /
      (2 * u / d1 * -(2 * e2 * (u ^ 3 * v - u ^ 3 - v - 1) / (d1 * e1 ^ 2)) + 1) =
      2 * d2 * d1 / d3 ^ 2
    rw [show 2 * u / d1 * -(2 * e2 * (u ^ 3 * v - u ^ 3 - v - 1) / (d1 * e1 ^ 2)) + 1 =
        q ^ 2 * d3 ^ 2 / (d1 ^ 2 * e1 ^ 2) by
      field_simp [hu, h1]; dsimp only [d1, d3, e1, e2, q]; ring]
    field_simp [hu, h1, hden, hu2]; dsimp only [d1, d2, d3, e1, e2, q]; ring

private lemma familyF2_W2_alg {u v : ℚ} (hdef2 : familyF2Defined u v)
    (hdef3 : familyF3Defined u v) :
    let (a, b, c) := familyF2 u v
    (-((a - b) / (a * b + 1)), b, -((c - b) / (b * c + 1))) = familyF3 u v := by
  obtain ⟨hu, h1, h2⟩ := (familyF2Defined_iff u v).mp hdef2
  obtain ⟨hv, _, _⟩ := (familyF3Defined_iff u v).mp hdef3
  have hu2 : u ^ 2 + 1 ≠ 0 := sq_add_one_ne_zero u
  set d1 := (u - 1) * (u + 1); set d2 := (v - 1) * (v + 1); set q := u ^ 2 + 1
  set e1 := u * v + v + 1 - u; set e2 := u * v - v + u + 1
  simp only [familyF2_def, familyF3_def, Prod.mk.injEq]
  refine ⟨?_, trivial, ?_⟩
  · change -((2 * u / d1 - -(2 * (u - v) * (u * v + 1) / (e1 * e2))) /
      (2 * u / d1 * -(2 * (u - v) * (u * v + 1) / (e1 * e2)) + 1)) = -(2 * v / d2)
    rw [show 2 * u / d1 * -(2 * (u - v) * (u * v + 1) / (e1 * e2)) + 1 =
        q ^ 2 * d2 / (d1 * e1 * e2) by
      field_simp [hu, h1, h2]; dsimp only [d1, d2, e1, e2, q]; ring]
    field_simp [hu, hv, h1, h2, hu2]; dsimp only [d1, d2, e1, e2, q]; ring
  · rw [show (u * v - v + u + 1) ^ 2 * (v + 1) * (v - 1) = e2 ^ 2 * d2 by
      dsimp only [d2, e2]; ring]
    change -((-(2 * e2 * (u ^ 3 * v - u ^ 3 - v - 1) / (d1 * e1 ^ 2)) -
        -(2 * (u - v) * (u * v + 1) / (e1 * e2))) /
      (-(2 * (u - v) * (u * v + 1) / (e1 * e2)) *
        -(2 * e2 * (u ^ 3 * v - u ^ 3 - v - 1) / (d1 * e1 ^ 2)) + 1)) =
      2 * e1 * (v ^ 3 * u - v ^ 3 - u - 1) / (e2 ^ 2 * d2)
    rw [show -(2 * (u - v) * (u * v + 1) / (e1 * e2)) *
        -(2 * e2 * (u ^ 3 * v - u ^ 3 - v - 1) / (d1 * e1 ^ 2)) + 1 =
        q ^ 2 * d2 * e2 / (d1 * e1 ^ 3) by
      field_simp [hu, h1, h2]; dsimp only [d1, d2, e1, e2, q]; ring]
    field_simp [hu, hv, h1, h2, hu2]; dsimp only [d1, d2, e1, e2, q]; ring

private lemma familyF3_W1_alg {u v : ℚ} (hdef3 : familyF3Defined u v)
    (hdef1 : familyF1Defined u v) :
    let (a, b, c) := familyF3 u v
    (-((a - b) / (a * b + 1)), -a, -((a - c) / (a * c + 1))) = familyF1 u v := by
  obtain ⟨hu, hv, hden⟩ := (familyF1Defined_iff u v).mp hdef1
  obtain ⟨_, h1, h2⟩ := (familyF3Defined_iff u v).mp hdef3
  have hv2 : v ^ 2 + 1 ≠ 0 := sq_add_one_ne_zero v
  set d1 := (u - 1) * (u + 1); set d2 := (v - 1) * (v + 1); set d3 := -v + u * v - u - 1
  set e1 := u * v + v + 1 - u; set e2 := u * v - v + u + 1; set q := v ^ 2 + 1
  simp only [familyF3_def, familyF1_def, Prod.mk.injEq]
  refine ⟨?_, by ring, ?_⟩
  · change -((-(2 * v / d2) - -(2 * (u - v) * (u * v + 1) / (e1 * e2))) /
      (-(2 * v / d2) * -(2 * (u - v) * (u * v + 1) / (e1 * e2)) + 1)) = 2 * u / d1
    rw [show -(2 * v / d2) * -(2 * (u - v) * (u * v + 1) / (e1 * e2)) + 1 =
        d1 * q ^ 2 / (d2 * e1 * e2) by
      field_simp [hv, h1, h2]; dsimp only [d1, d2, e1, e2, q]; ring]
    field_simp [hu, hv, h1, h2, hv2]; dsimp only [d1, d2, e1, e2, q]; ring
  · rw [show (u * v - v + u + 1) ^ 2 * (v + 1) * (v - 1) = e2 ^ 2 * d2 by dsimp only [d2, e2]; ring,
      show 2 * (v - 1) * (v + 1) * (u - 1) * (u + 1) = 2 * d2 * d1 by dsimp only [d1, d2]; ring]
    change -((-(2 * v / d2) - 2 * e1 * (v ^ 3 * u - v ^ 3 - u - 1) / (e2 ^ 2 * d2)) /
      (-(2 * v / d2) * (2 * e1 * (v ^ 3 * u - v ^ 3 - u - 1) / (e2 ^ 2 * d2)) + 1)) =
      2 * d2 * d1 / d3 ^ 2
    rw [show -(2 * v / d2) * (2 * e1 * (v ^ 3 * u - v ^ 3 - u - 1) / (e2 ^ 2 * d2)) + 1 =
        q ^ 2 * d3 ^ 2 / (d2 ^ 2 * e2 ^ 2) by
      field_simp [hv, h2]; dsimp only [d2, d3, e1, e2, q]; ring]
    field_simp [hv, h2, hden, hv2]; dsimp only [d1, d2, d3, e1, e2, q]; ring

private lemma familyF3_W2_alg {u v : ℚ} (hdef3 : familyF3Defined u v)
    (hdef2 : familyF2Defined u v) :
    let (a, b, c) := familyF3 u v
    (-((a - b) / (a * b + 1)), b, -((c - b) / (b * c + 1))) = familyF2 u v := by
  obtain ⟨hu, h1, h2⟩ := (familyF2Defined_iff u v).mp hdef2
  obtain ⟨hv, _, _⟩ := (familyF3Defined_iff u v).mp hdef3
  have hv2 : v ^ 2 + 1 ≠ 0 := sq_add_one_ne_zero v
  set d1 := (u - 1) * (u + 1); set d2 := (v - 1) * (v + 1); set q := v ^ 2 + 1
  set e1 := u * v + v + 1 - u; set e2 := u * v - v + u + 1
  simp only [familyF3_def, familyF2_def, Prod.mk.injEq]
  refine ⟨?_, trivial, ?_⟩
  · change -((-(2 * v / d2) - -(2 * (u - v) * (u * v + 1) / (e1 * e2))) /
      (-(2 * v / d2) * -(2 * (u - v) * (u * v + 1) / (e1 * e2)) + 1)) = 2 * u / d1
    rw [show -(2 * v / d2) * -(2 * (u - v) * (u * v + 1) / (e1 * e2)) + 1 =
        d1 * q ^ 2 / (d2 * e1 * e2) by
      field_simp [hv, h1, h2]; dsimp only [d1, d2, e1, e2, q]; ring]
    field_simp [hu, hv, h1, h2, hv2]; dsimp only [d1, d2, e1, e2, q]; ring
  · rw [show (u * v - v + u + 1) ^ 2 * (v + 1) * (v - 1) = e2 ^ 2 * d2 by
      dsimp only [d2, e2]; ring]
    change -((2 * e1 * (v ^ 3 * u - v ^ 3 - u - 1) / (e2 ^ 2 * d2) -
        -(2 * (u - v) * (u * v + 1) / (e1 * e2))) /
      (-(2 * (u - v) * (u * v + 1) / (e1 * e2)) *
        (2 * e1 * (v ^ 3 * u - v ^ 3 - u - 1) / (e2 ^ 2 * d2)) + 1)) =
      -(2 * e2 * (u ^ 3 * v - u ^ 3 - v - 1) / (d1 * e1 ^ 2))
    rw [show -(2 * (u - v) * (u * v + 1) / (e1 * e2)) *
        (2 * e1 * (v ^ 3 * u - v ^ 3 - u - 1) / (e2 ^ 2 * d2)) + 1 =
        d1 * q ^ 2 * e1 / (d2 * e2 ^ 3) by
      field_simp [hv, h1, h2]; dsimp only [d1, d2, e1, e2, q]; ring]
    field_simp [hu, hv, h1, h2, hv2]; dsimp only [d1, d2, e1, e2, q]; ring

private lemma finset_triple_swap_bc (x y z : ℚ) : ({x, y, z} : Finset ℚ) = {x, z, y} := by
  ext w; simp [or_comm]

private lemma finset_triple_perm_cab (x y z : ℚ) : ({x, y, z} : Finset ℚ) = {y, z, x} := by
  ext w; simp [or_comm, or_left_comm]

private lemma finset_triple_perm_bca (x y z : ℚ) : ({x, y, z} : Finset ℚ) = {z, x, y} := by
  ext w; simp [or_comm, or_left_comm]

private lemma finset_triple_perm_cba (x y z : ℚ) : ({x, y, z} : Finset ℚ) = {z, y, x} := by
  ext w; simp [or_comm, or_left_comm]

private lemma isogeny_of_perm {a b c d e f : ℚ}
    {W : (inducedCurve a b c).toAffine.Point} {k : ℚ}
    (h2W : 2 • W ≠ 0) (hk : k ≠ 0) (hkx : 1 - W.xCoord = k ^ 2)
    (hperm : inducedCurve (phiTriple a b c W k).1 (phiTriple a b c W k).2.1
      (phiTriple a b c W k).2.2 = inducedCurve d e f) :
    ∃ φ : TauCeti.Isogeny (inducedCurve a b c) (inducedCurve d e f), φ.degree = 1 :=
  ⟨TauCeti.Isogeny.variableChangeIsogeny (phiVariableChange k hk)
      ((phiVariableChange_smul_inducedCurve h2W hk hkx).trans hperm),
    TauCeti.Isogeny.degree_variableChangeIsogeny _ _⟩

private lemma transition_acb {a b c : ℚ} {W : (inducedCurve a b c).toAffine.Point} {k : ℚ}
    {F : ℚ × ℚ × ℚ} (h2W : 2 • W ≠ 0) (hk : k ≠ 0) (hkx : 1 - W.xCoord = k ^ 2)
    (htuple : ((phiTriple a b c W k).1, (phiTriple a b c W k).2.2,
      (phiTriple a b c W k).2.1) = F) :
    ({(phiTriple a b c W k).1, (phiTriple a b c W k).2.1,
        (phiTriple a b c W k).2.2} : Finset ℚ) = {F.1, F.2.1, F.2.2} ∧
      ∃ φ : TauCeti.Isogeny (inducedCurve a b c) (inducedCurve F.1 F.2.1 F.2.2),
        φ.degree = 1 := by
  subst htuple
  exact ⟨finset_triple_swap_bc _ _ _, isogeny_of_perm h2W hk hkx (inducedCurve_swap_bc _ _ _)⟩

private lemma transition_bca {a b c : ℚ} {W : (inducedCurve a b c).toAffine.Point} {k : ℚ}
    {F : ℚ × ℚ × ℚ} (h2W : 2 • W ≠ 0) (hk : k ≠ 0) (hkx : 1 - W.xCoord = k ^ 2)
    (htuple : ((phiTriple a b c W k).2.1, (phiTriple a b c W k).2.2,
      (phiTriple a b c W k).1) = F) :
    ({(phiTriple a b c W k).1, (phiTriple a b c W k).2.1,
        (phiTriple a b c W k).2.2} : Finset ℚ) = {F.1, F.2.1, F.2.2} ∧
      ∃ φ : TauCeti.Isogeny (inducedCurve a b c) (inducedCurve F.1 F.2.1 F.2.2),
        φ.degree = 1 := by
  subst htuple
  exact ⟨finset_triple_perm_cab _ _ _, isogeny_of_perm h2W hk hkx (inducedCurve_perm_cab _ _ _)⟩

private lemma transition_cab {a b c : ℚ} {W : (inducedCurve a b c).toAffine.Point} {k : ℚ}
    {F : ℚ × ℚ × ℚ} (h2W : 2 • W ≠ 0) (hk : k ≠ 0) (hkx : 1 - W.xCoord = k ^ 2)
    (htuple : ((phiTriple a b c W k).2.2, (phiTriple a b c W k).1,
      (phiTriple a b c W k).2.1) = F) :
    ({(phiTriple a b c W k).1, (phiTriple a b c W k).2.1,
        (phiTriple a b c W k).2.2} : Finset ℚ) = {F.1, F.2.1, F.2.2} ∧
      ∃ φ : TauCeti.Isogeny (inducedCurve a b c) (inducedCurve F.1 F.2.1 F.2.2),
        φ.degree = 1 := by
  subst htuple
  exact ⟨finset_triple_perm_bca _ _ _, isogeny_of_perm h2W hk hkx (inducedCurve_perm_bca _ _ _)⟩

private lemma transition_cba {a b c : ℚ} {W : (inducedCurve a b c).toAffine.Point} {k : ℚ}
    {F : ℚ × ℚ × ℚ} (h2W : 2 • W ≠ 0) (hk : k ≠ 0) (hkx : 1 - W.xCoord = k ^ 2)
    (htuple : ((phiTriple a b c W k).2.2, (phiTriple a b c W k).2.1,
      (phiTriple a b c W k).1) = F) :
    ({(phiTriple a b c W k).1, (phiTriple a b c W k).2.1,
        (phiTriple a b c W k).2.2} : Finset ℚ) = {F.1, F.2.1, F.2.2} ∧
      ∃ φ : TauCeti.Isogeny (inducedCurve a b c) (inducedCurve F.1 F.2.1 F.2.2),
        φ.degree = 1 := by
  subst htuple
  exact ⟨finset_triple_perm_cba _ _ _, isogeny_of_perm h2W hk hkx (inducedCurve_perm_cba _ _ _)⟩

/-- Transition $\mathcal{F}_1(u_0, v_0) \xrightarrow{W_1} \mathcal{F}_2(u_0, v_0)$:
for a valid triple from $\mathcal{F}_1$ on $C(\mathbb{Q})$, `W₁` induces `familyF2 u₀ v₀`. -/
theorem familyF1_W1_to_familyF2 {u₀ v₀ r s u : ℚ}
    (hC : curvePoly u₀ v₀ = 0) (hdef : familyF1Defined u₀ v₀)
    (hdist : TripleDistinctNonzero (familyF1 u₀ v₀))
    (hr : (familyF1 u₀ v₀).1 * (familyF1 u₀ v₀).2.1 + 1 = r ^ 2)
    (hs : (familyF1 u₀ v₀).1 * (familyF1 u₀ v₀).2.2 + 1 = s ^ 2)
    (hu : (familyF1 u₀ v₀).1 ^ 2 + 1 = u ^ 2) :
    have hd := (tripleDistinctNonzero_iff _ _ _).mp hdist
    let a := (familyF1 u₀ v₀).1
    let b := (familyF1 u₀ v₀).2.1
    let c := (familyF1 u₀ v₀).2.2
    let W₁ := pointW1 hd.1 hd.2.1 hd.2.2.1 hd.2.2.2.1 hd.2.2.2.2.1 hd.2.2.2.2.2 hr hs hu
    let k₁ := -(r * s / u)
    let T := phiTriple a b c W₁ k₁
    let F2 := familyF2 u₀ v₀
    familyF2Defined u₀ v₀ ∧
      2 • W₁ ≠ 0 ∧ k₁ ≠ 0 ∧ 1 - W₁.xCoord = k₁ ^ 2 ∧
      (T.1, T.2.2, T.2.1) = F2 ∧
      ({T.1, T.2.1, T.2.2} : Finset ℚ) = {F2.1, F2.2.1, F2.2.2} ∧
      ∃ φ : TauCeti.Isogeny (inducedCurve a b c) (inducedCurve F2.1 F2.2.1 F2.2.2),
        φ.degree = 1 := by
  intro hd; dsimp only
  have hS := ((isSpecialTriple_iff _ _ _).mp (familyF1_isSpecialTriple hC hdef hdist)).2.2.2
  obtain ⟨hab1, hac1, _⟩ := mul_add_one_ne_zero_of_orderThreePoly
    hd.1 hd.2.1 hd.2.2.1 hd.2.2.2.1 hd.2.2.2.2.1 hd.2.2.2.2.2 hS
  have hdef2 : familyF2Defined u₀ v₀ := by
    rw [familyF2Defined_iff]
    have hfac := familyF1_ab1_eq hdef; dsimp only at hfac; rw [hfac] at hab1
    have hnum := (div_ne_zero_iff.mp hab1).1
    exact ⟨((familyF1Defined_iff u₀ v₀).mp hdef).1, (mul_ne_zero_iff.mp hnum).1,
      (mul_ne_zero_iff.mp hnum).2⟩
  have hr0 := ne_zero_of_sq_eq hr hab1; have hs0 := ne_zero_of_sq_eq hs hac1
  set W₁ := pointW1 hd.1 hd.2.1 hd.2.2.1 hd.2.2.2.1 hd.2.2.2.2.1 hd.2.2.2.2.2 hr hs hu
  set T := phiTriple (familyF1 u₀ v₀).1 (familyF1 u₀ v₀).2.1 (familyF1 u₀ v₀).2.2 W₁ (-(r * s / u))
  have h2W := two_smul_pointW1_ne_zero hd.1 hd.2.1 hd.2.2.1 hd.2.2.2.1 hd.2.2.2.2.1
    hd.2.2.2.2.2 hr hs hu hr0 hs0
  have hk : -(r * s / u) ≠ 0 :=
    neg_ne_zero.mpr (div_ne_zero (mul_ne_zero hr0 hs0) (ne_zero_of_sq_eq_sq_add_one hu))
  have hkx : 1 - W₁.xCoord = (-(r * s / u)) ^ 2 := by rw [one_sub_xCoord_pointW1, neg_sq]
  have htuple : (T.1, T.2.2, T.2.1) = familyF2 u₀ v₀ := by
    dsimp only [T, W₁]
    rw [phiTriple_pointW1 hd.1 hd.2.1 hd.2.2.1 hd.2.2.2.1 hd.2.2.2.2.1 hd.2.2.2.2.2
      hr hs hu hr0 hs0]
    exact familyF1_W1_alg hdef hdef2
  exact ⟨hdef2, h2W, hk, hkx, htuple, transition_acb h2W hk hkx htuple⟩

/-- Transition $\mathcal{F}_1(u_0, v_0) \xrightarrow{W_2} \mathcal{F}_3(u_0, v_0)$:
for a valid triple from $\mathcal{F}_1$ on $C(\mathbb{Q})$, `W₂` induces `familyF3 u₀ v₀`. -/
theorem familyF1_W2_to_familyF3 {u₀ v₀ r t v : ℚ}
    (hC : curvePoly u₀ v₀ = 0) (hdef : familyF1Defined u₀ v₀)
    (hdist : TripleDistinctNonzero (familyF1 u₀ v₀))
    (hr : (familyF1 u₀ v₀).1 * (familyF1 u₀ v₀).2.1 + 1 = r ^ 2)
    (ht : (familyF1 u₀ v₀).2.1 * (familyF1 u₀ v₀).2.2 + 1 = t ^ 2)
    (hv : (familyF1 u₀ v₀).2.1 ^ 2 + 1 = v ^ 2) :
    have hd := (tripleDistinctNonzero_iff _ _ _).mp hdist
    let a := (familyF1 u₀ v₀).1
    let b := (familyF1 u₀ v₀).2.1
    let c := (familyF1 u₀ v₀).2.2
    let W₂ := pointW2 hd.1 hd.2.1 hd.2.2.1 hd.2.2.2.1 hd.2.2.2.2.1 hd.2.2.2.2.2 hr ht hv
    let k₂ := r * t / v
    let T := phiTriple a b c W₂ k₂
    let F3 := familyF3 u₀ v₀
    familyF3Defined u₀ v₀ ∧
      2 • W₂ ≠ 0 ∧ k₂ ≠ 0 ∧ 1 - W₂.xCoord = k₂ ^ 2 ∧
      (T.2.1, T.2.2, T.1) = F3 ∧
      ({T.1, T.2.1, T.2.2} : Finset ℚ) = {F3.1, F3.2.1, F3.2.2} ∧
      ∃ φ : TauCeti.Isogeny (inducedCurve a b c) (inducedCurve F3.1 F3.2.1 F3.2.2),
        φ.degree = 1 := by
  intro hd; dsimp only
  have hS := ((isSpecialTriple_iff _ _ _).mp (familyF1_isSpecialTriple hC hdef hdist)).2.2.2
  obtain ⟨hab1, _, hbc1⟩ := mul_add_one_ne_zero_of_orderThreePoly
    hd.1 hd.2.1 hd.2.2.1 hd.2.2.2.1 hd.2.2.2.2.1 hd.2.2.2.2.2 hS
  have hdef3 : familyF3Defined u₀ v₀ := by
    rw [familyF3Defined_iff]
    have hfac := familyF1_ab1_eq hdef; dsimp only at hfac; rw [hfac] at hab1
    have hnum := (div_ne_zero_iff.mp hab1).1
    exact ⟨((familyF1Defined_iff u₀ v₀).mp hdef).2.1, (mul_ne_zero_iff.mp hnum).1,
      (mul_ne_zero_iff.mp hnum).2⟩
  have hr0 := ne_zero_of_sq_eq hr hab1; have ht0 := ne_zero_of_sq_eq ht hbc1
  set W₂ := pointW2 hd.1 hd.2.1 hd.2.2.1 hd.2.2.2.1 hd.2.2.2.2.1 hd.2.2.2.2.2 hr ht hv
  set T := phiTriple (familyF1 u₀ v₀).1 (familyF1 u₀ v₀).2.1 (familyF1 u₀ v₀).2.2 W₂ (r * t / v)
  have h2W := two_smul_pointW2_ne_zero hd.1 hd.2.1 hd.2.2.1 hd.2.2.2.1 hd.2.2.2.2.1
    hd.2.2.2.2.2 hr ht hv hr0 ht0
  have hk : r * t / v ≠ 0 :=
    div_ne_zero (mul_ne_zero hr0 ht0) (ne_zero_of_sq_eq_sq_add_one hv)
  have hkx := one_sub_xCoord_pointW2 hd.1 hd.2.1 hd.2.2.1 hd.2.2.2.1 hd.2.2.2.2.1
    hd.2.2.2.2.2 hr ht hv
  have htuple : (T.2.1, T.2.2, T.1) = familyF3 u₀ v₀ := by
    dsimp only [T, W₂]
    rw [phiTriple_pointW2 hd.1 hd.2.1 hd.2.2.1 hd.2.2.2.1 hd.2.2.2.2.1 hd.2.2.2.2.2
      hr ht hv hr0 ht0]
    exact familyF1_W2_alg hdef hdef3
  exact ⟨hdef3, h2W, hk, hkx, htuple, transition_bca h2W hk hkx htuple⟩

/-- Transition $\mathcal{F}_2(u_0, v_0) \xrightarrow{W_1} \mathcal{F}_1(u_0, v_0)$:
for a valid triple from $\mathcal{F}_2$ on $C(\mathbb{Q})$, `W₁` induces `familyF1 u₀ v₀`. -/
theorem familyF2_W1_to_familyF1 {u₀ v₀ r s u : ℚ}
    (hC : curvePoly u₀ v₀ = 0) (hdef : familyF2Defined u₀ v₀)
    (hdist : TripleDistinctNonzero (familyF2 u₀ v₀))
    (hr : (familyF2 u₀ v₀).1 * (familyF2 u₀ v₀).2.1 + 1 = r ^ 2)
    (hs : (familyF2 u₀ v₀).1 * (familyF2 u₀ v₀).2.2 + 1 = s ^ 2)
    (hu : (familyF2 u₀ v₀).1 ^ 2 + 1 = u ^ 2) :
    have hd := (tripleDistinctNonzero_iff _ _ _).mp hdist
    let a := (familyF2 u₀ v₀).1
    let b := (familyF2 u₀ v₀).2.1
    let c := (familyF2 u₀ v₀).2.2
    let W₁ := pointW1 hd.1 hd.2.1 hd.2.2.1 hd.2.2.2.1 hd.2.2.2.2.1 hd.2.2.2.2.2 hr hs hu
    let k₁ := -(r * s / u)
    let T := phiTriple a b c W₁ k₁
    let F1 := familyF1 u₀ v₀
    familyF1Defined u₀ v₀ ∧
      2 • W₁ ≠ 0 ∧ k₁ ≠ 0 ∧ 1 - W₁.xCoord = k₁ ^ 2 ∧
      (T.1, T.2.2, T.2.1) = F1 ∧
      ({T.1, T.2.1, T.2.2} : Finset ℚ) = {F1.1, F1.2.1, F1.2.2} ∧
      ∃ φ : TauCeti.Isogeny (inducedCurve a b c) (inducedCurve F1.1 F1.2.1 F1.2.2),
        φ.degree = 1 := by
  intro hd; dsimp only
  have hS := ((isSpecialTriple_iff _ _ _).mp (familyF2_isSpecialTriple hC hdef hdist)).2.2.2
  obtain ⟨hab1, hac1, _⟩ := mul_add_one_ne_zero_of_orderThreePoly
    hd.1 hd.2.1 hd.2.2.1 hd.2.2.2.1 hd.2.2.2.2.1 hd.2.2.2.2.2 hS
  have hdef1 : familyF1Defined u₀ v₀ := by
    rw [familyF1Defined_iff]
    obtain ⟨heq1, heq2⟩ := familyF2_ab1_ac1_eq hdef; rw [heq1] at hab1; rw [heq2] at hac1
    exact ⟨((familyF2Defined_iff u₀ v₀).mp hdef).1,
      (mul_ne_zero_iff.mp (div_ne_zero_iff.mp hab1).1).2,
      fun h0 ↦ (mul_ne_zero_iff.mp (div_ne_zero_iff.mp hac1).1).2 (by rw [h0]; ring)⟩
  have hr0 := ne_zero_of_sq_eq hr hab1; have hs0 := ne_zero_of_sq_eq hs hac1
  set W₁ := pointW1 hd.1 hd.2.1 hd.2.2.1 hd.2.2.2.1 hd.2.2.2.2.1 hd.2.2.2.2.2 hr hs hu
  set T := phiTriple (familyF2 u₀ v₀).1 (familyF2 u₀ v₀).2.1 (familyF2 u₀ v₀).2.2 W₁ (-(r * s / u))
  have h2W := two_smul_pointW1_ne_zero hd.1 hd.2.1 hd.2.2.1 hd.2.2.2.1 hd.2.2.2.2.1
    hd.2.2.2.2.2 hr hs hu hr0 hs0
  have hk : -(r * s / u) ≠ 0 :=
    neg_ne_zero.mpr (div_ne_zero (mul_ne_zero hr0 hs0) (ne_zero_of_sq_eq_sq_add_one hu))
  have hkx : 1 - W₁.xCoord = (-(r * s / u)) ^ 2 := by rw [one_sub_xCoord_pointW1, neg_sq]
  have htuple : (T.1, T.2.2, T.2.1) = familyF1 u₀ v₀ := by
    dsimp only [T, W₁]
    rw [phiTriple_pointW1 hd.1 hd.2.1 hd.2.2.1 hd.2.2.2.1 hd.2.2.2.2.1 hd.2.2.2.2.2
      hr hs hu hr0 hs0]
    exact familyF2_W1_alg hdef hdef1
  exact ⟨hdef1, h2W, hk, hkx, htuple, transition_acb h2W hk hkx htuple⟩

/-- Transition $\mathcal{F}_2(u_0, v_0) \xrightarrow{W_2} \mathcal{F}_3(u_0, v_0)$:
for a valid triple from $\mathcal{F}_2$ on $C(\mathbb{Q})$, `W₂` induces `familyF3 u₀ v₀`. -/
theorem familyF2_W2_to_familyF3 {u₀ v₀ r t v : ℚ}
    (hC : curvePoly u₀ v₀ = 0) (hdef : familyF2Defined u₀ v₀)
    (hdist : TripleDistinctNonzero (familyF2 u₀ v₀))
    (hr : (familyF2 u₀ v₀).1 * (familyF2 u₀ v₀).2.1 + 1 = r ^ 2)
    (ht : (familyF2 u₀ v₀).2.1 * (familyF2 u₀ v₀).2.2 + 1 = t ^ 2)
    (hv : (familyF2 u₀ v₀).2.1 ^ 2 + 1 = v ^ 2) :
    have hd := (tripleDistinctNonzero_iff _ _ _).mp hdist
    let a := (familyF2 u₀ v₀).1
    let b := (familyF2 u₀ v₀).2.1
    let c := (familyF2 u₀ v₀).2.2
    let W₂ := pointW2 hd.1 hd.2.1 hd.2.2.1 hd.2.2.2.1 hd.2.2.2.2.1 hd.2.2.2.2.2 hr ht hv
    let k₂ := -(r * t / v)
    let T := phiTriple a b c W₂ k₂
    let F3 := familyF3 u₀ v₀
    familyF3Defined u₀ v₀ ∧
      2 • W₂ ≠ 0 ∧ k₂ ≠ 0 ∧ 1 - W₂.xCoord = k₂ ^ 2 ∧
      (T.2.2, T.2.1, T.1) = F3 ∧
      ({T.1, T.2.1, T.2.2} : Finset ℚ) = {F3.1, F3.2.1, F3.2.2} ∧
      ∃ φ : TauCeti.Isogeny (inducedCurve a b c) (inducedCurve F3.1 F3.2.1 F3.2.2),
        φ.degree = 1 := by
  intro hd; dsimp only
  have hS := ((isSpecialTriple_iff _ _ _).mp (familyF2_isSpecialTriple hC hdef hdist)).2.2.2
  obtain ⟨hab1, _, hbc1⟩ := mul_add_one_ne_zero_of_orderThreePoly
    hd.1 hd.2.1 hd.2.2.1 hd.2.2.2.1 hd.2.2.2.2.1 hd.2.2.2.2.2 hS
  have hdef3 : familyF3Defined u₀ v₀ := by
    rw [familyF3Defined_iff]
    obtain ⟨heq1, _⟩ := familyF2_ab1_ac1_eq hdef; rw [heq1] at hab1
    exact ⟨(mul_ne_zero_iff.mp (div_ne_zero_iff.mp hab1).1).2,
      ((familyF2Defined_iff u₀ v₀).mp hdef).2.1, ((familyF2Defined_iff u₀ v₀).mp hdef).2.2⟩
  have hr0 := ne_zero_of_sq_eq hr hab1; have ht0 := ne_zero_of_sq_eq ht hbc1
  set W₂ := pointW2 hd.1 hd.2.1 hd.2.2.1 hd.2.2.2.1 hd.2.2.2.2.1 hd.2.2.2.2.2 hr ht hv
  set T := phiTriple (familyF2 u₀ v₀).1 (familyF2 u₀ v₀).2.1 (familyF2 u₀ v₀).2.2 W₂ (-(r * t / v))
  have h2W := two_smul_pointW2_ne_zero hd.1 hd.2.1 hd.2.2.1 hd.2.2.2.1 hd.2.2.2.2.1
    hd.2.2.2.2.2 hr ht hv hr0 ht0
  have hk : -(r * t / v) ≠ 0 :=
    neg_ne_zero.mpr (div_ne_zero (mul_ne_zero hr0 ht0) (ne_zero_of_sq_eq_sq_add_one hv))
  have hkx : 1 - W₂.xCoord = (-(r * t / v)) ^ 2 := by rw [one_sub_xCoord_pointW2, neg_sq]
  have htuple : (T.2.2, T.2.1, T.1) = familyF3 u₀ v₀ := by
    dsimp only [T, W₂]
    rw [phiTriple_neg_k, phiTriple_pointW2 hd.1 hd.2.1 hd.2.2.1 hd.2.2.2.1 hd.2.2.2.2.1
      hd.2.2.2.2.2 hr ht hv hr0 ht0, neg_neg]
    exact familyF2_W2_alg hdef hdef3
  exact ⟨hdef3, h2W, hk, hkx, htuple, transition_cba h2W hk hkx htuple⟩

/-- Transition $\mathcal{F}_3(u_0, v_0) \xrightarrow{W_1} \mathcal{F}_1(u_0, v_0)$:
for a valid triple from $\mathcal{F}_3$ on $C(\mathbb{Q})$, `W₁` induces `familyF1 u₀ v₀`. -/
theorem familyF3_W1_to_familyF1 {u₀ v₀ r s u : ℚ}
    (hC : curvePoly u₀ v₀ = 0) (hdef : familyF3Defined u₀ v₀)
    (hdist : TripleDistinctNonzero (familyF3 u₀ v₀))
    (hr : (familyF3 u₀ v₀).1 * (familyF3 u₀ v₀).2.1 + 1 = r ^ 2)
    (hs : (familyF3 u₀ v₀).1 * (familyF3 u₀ v₀).2.2 + 1 = s ^ 2)
    (hu : (familyF3 u₀ v₀).1 ^ 2 + 1 = u ^ 2) :
    have hd := (tripleDistinctNonzero_iff _ _ _).mp hdist
    let a := (familyF3 u₀ v₀).1
    let b := (familyF3 u₀ v₀).2.1
    let c := (familyF3 u₀ v₀).2.2
    let W₁ := pointW1 hd.1 hd.2.1 hd.2.2.1 hd.2.2.2.1 hd.2.2.2.2.1 hd.2.2.2.2.2 hr hs hu
    let k₁ := r * s / u
    let T := phiTriple a b c W₁ k₁
    let F1 := familyF1 u₀ v₀
    familyF1Defined u₀ v₀ ∧
      2 • W₁ ≠ 0 ∧ k₁ ≠ 0 ∧ 1 - W₁.xCoord = k₁ ^ 2 ∧
      (T.2.2, T.1, T.2.1) = F1 ∧
      ({T.1, T.2.1, T.2.2} : Finset ℚ) = {F1.1, F1.2.1, F1.2.2} ∧
      ∃ φ : TauCeti.Isogeny (inducedCurve a b c) (inducedCurve F1.1 F1.2.1 F1.2.2),
        φ.degree = 1 := by
  intro hd; dsimp only
  have hS := ((isSpecialTriple_iff _ _ _).mp (familyF3_isSpecialTriple hC hdef hdist)).2.2.2
  obtain ⟨hab1, hac1, _⟩ := mul_add_one_ne_zero_of_orderThreePoly
    hd.1 hd.2.1 hd.2.2.1 hd.2.2.2.1 hd.2.2.2.2.1 hd.2.2.2.2.2 hS
  have hdef1 : familyF1Defined u₀ v₀ := by
    rw [familyF1Defined_iff]
    obtain ⟨heq1, heq2⟩ := familyF3_ab1_ac1_eq hdef; rw [heq1] at hab1; rw [heq2] at hac1
    exact ⟨(mul_ne_zero_iff.mp (div_ne_zero_iff.mp hab1).1).1,
      ((familyF3Defined_iff u₀ v₀).mp hdef).1,
      fun h0 ↦ (mul_ne_zero_iff.mp (div_ne_zero_iff.mp hac1).1).2 (by rw [h0]; ring)⟩
  have hr0 := ne_zero_of_sq_eq hr hab1; have hs0 := ne_zero_of_sq_eq hs hac1
  set W₁ := pointW1 hd.1 hd.2.1 hd.2.2.1 hd.2.2.2.1 hd.2.2.2.2.1 hd.2.2.2.2.2 hr hs hu
  set T := phiTriple (familyF3 u₀ v₀).1 (familyF3 u₀ v₀).2.1 (familyF3 u₀ v₀).2.2 W₁ (r * s / u)
  have h2W := two_smul_pointW1_ne_zero hd.1 hd.2.1 hd.2.2.1 hd.2.2.2.1 hd.2.2.2.2.1
    hd.2.2.2.2.2 hr hs hu hr0 hs0
  have hk : r * s / u ≠ 0 :=
    div_ne_zero (mul_ne_zero hr0 hs0) (ne_zero_of_sq_eq_sq_add_one hu)
  have hkx := one_sub_xCoord_pointW1 hd.1 hd.2.1 hd.2.2.1 hd.2.2.2.1 hd.2.2.2.2.1
    hd.2.2.2.2.2 hr hs hu
  have htuple : (T.2.2, T.1, T.2.1) = familyF1 u₀ v₀ := by
    dsimp only [T, W₁]
    have hneg := phiTriple_neg_k (familyF3 u₀ v₀).1 (familyF3 u₀ v₀).2.1 (familyF3 u₀ v₀).2.2
      W₁ (-(r * s / u))
    rw [neg_neg, phiTriple_pointW1 hd.1 hd.2.1 hd.2.2.1 hd.2.2.2.1 hd.2.2.2.2.1 hd.2.2.2.2.2
      hr hs hu hr0 hs0] at hneg
    rw [hneg]; exact familyF3_W1_alg hdef hdef1
  exact ⟨hdef1, h2W, hk, hkx, htuple, transition_cab h2W hk hkx htuple⟩

/-- Transition $\mathcal{F}_3(u_0, v_0) \xrightarrow{W_2} \mathcal{F}_2(u_0, v_0)$:
for a valid triple from $\mathcal{F}_3$ on $C(\mathbb{Q})$, `W₂` induces `familyF2 u₀ v₀`. -/
theorem familyF3_W2_to_familyF2 {u₀ v₀ r t v : ℚ}
    (hC : curvePoly u₀ v₀ = 0) (hdef : familyF3Defined u₀ v₀)
    (hdist : TripleDistinctNonzero (familyF3 u₀ v₀))
    (hr : (familyF3 u₀ v₀).1 * (familyF3 u₀ v₀).2.1 + 1 = r ^ 2)
    (ht : (familyF3 u₀ v₀).2.1 * (familyF3 u₀ v₀).2.2 + 1 = t ^ 2)
    (hv : (familyF3 u₀ v₀).2.1 ^ 2 + 1 = v ^ 2) :
    have hd := (tripleDistinctNonzero_iff _ _ _).mp hdist
    let a := (familyF3 u₀ v₀).1
    let b := (familyF3 u₀ v₀).2.1
    let c := (familyF3 u₀ v₀).2.2
    let W₂ := pointW2 hd.1 hd.2.1 hd.2.2.1 hd.2.2.2.1 hd.2.2.2.2.1 hd.2.2.2.2.2 hr ht hv
    let k₂ := -(r * t / v)
    let T := phiTriple a b c W₂ k₂
    let F2 := familyF2 u₀ v₀
    familyF2Defined u₀ v₀ ∧
      2 • W₂ ≠ 0 ∧ k₂ ≠ 0 ∧ 1 - W₂.xCoord = k₂ ^ 2 ∧
      (T.2.2, T.2.1, T.1) = F2 ∧
      ({T.1, T.2.1, T.2.2} : Finset ℚ) = {F2.1, F2.2.1, F2.2.2} ∧
      ∃ φ : TauCeti.Isogeny (inducedCurve a b c) (inducedCurve F2.1 F2.2.1 F2.2.2),
        φ.degree = 1 := by
  intro hd; dsimp only
  have hS := ((isSpecialTriple_iff _ _ _).mp (familyF3_isSpecialTriple hC hdef hdist)).2.2.2
  obtain ⟨hab1, _, hbc1⟩ := mul_add_one_ne_zero_of_orderThreePoly
    hd.1 hd.2.1 hd.2.2.1 hd.2.2.2.1 hd.2.2.2.2.1 hd.2.2.2.2.2 hS
  have hdef2 : familyF2Defined u₀ v₀ := by
    rw [familyF2Defined_iff]
    obtain ⟨heq1, _⟩ := familyF3_ab1_ac1_eq hdef; rw [heq1] at hab1
    exact ⟨(mul_ne_zero_iff.mp (div_ne_zero_iff.mp hab1).1).1,
      ((familyF3Defined_iff u₀ v₀).mp hdef).2.1, ((familyF3Defined_iff u₀ v₀).mp hdef).2.2⟩
  have hr0 := ne_zero_of_sq_eq hr hab1; have ht0 := ne_zero_of_sq_eq ht hbc1
  set W₂ := pointW2 hd.1 hd.2.1 hd.2.2.1 hd.2.2.2.1 hd.2.2.2.2.1 hd.2.2.2.2.2 hr ht hv
  set T := phiTriple (familyF3 u₀ v₀).1 (familyF3 u₀ v₀).2.1 (familyF3 u₀ v₀).2.2 W₂ (-(r * t / v))
  have h2W := two_smul_pointW2_ne_zero hd.1 hd.2.1 hd.2.2.1 hd.2.2.2.1 hd.2.2.2.2.1
    hd.2.2.2.2.2 hr ht hv hr0 ht0
  have hk : -(r * t / v) ≠ 0 :=
    neg_ne_zero.mpr (div_ne_zero (mul_ne_zero hr0 ht0) (ne_zero_of_sq_eq_sq_add_one hv))
  have hkx : 1 - W₂.xCoord = (-(r * t / v)) ^ 2 := by rw [one_sub_xCoord_pointW2, neg_sq]
  have htuple : (T.2.2, T.2.1, T.1) = familyF2 u₀ v₀ := by
    dsimp only [T, W₂]
    rw [phiTriple_neg_k, phiTriple_pointW2 hd.1 hd.2.1 hd.2.2.1 hd.2.2.2.1 hd.2.2.2.2.1
      hd.2.2.2.2.2 hr ht hv hr0 ht0, neg_neg]
    exact familyF3_W2_alg hdef hdef2
  exact ⟨hdef2, h2W, hk, hkx, htuple, transition_cba h2W hk hkx htuple⟩

/-! ### Numerical examples and erratum witnesses -/

/-- First numerical example triple `{30464/2223, 22815/5168, 361/7956}`. -/
def exampleTriple1 : ℚ × ℚ × ℚ :=
  (30464 / 2223, 22815 / 5168, 361 / 7956)

theorem exampleTriple1_def :
    exampleTriple1 = (30464 / 2223, 22815 / 5168, 361 / 7956) := by rfl

/-- Second numerical example triple `{30464/2223, 4807/31824, 10881/1292}`. -/
def exampleTriple2 : ℚ × ℚ × ℚ :=
  (30464 / 2223, 4807 / 31824, 10881 / 1292)

theorem exampleTriple2_def :
    exampleTriple2 = (30464 / 2223, 4807 / 31824, 10881 / 1292) := by rfl

/-- Third numerical example triple `{-22815/5168, 4807/31824, -8092/2223}`. -/
def exampleTriple3 : ℚ × ℚ × ℚ :=
  (-22815 / 5168, 4807 / 31824, -8092 / 2223)

theorem exampleTriple3_def :
    exampleTriple3 = (-22815 / 5168, 4807 / 31824, -8092 / 2223) := by rfl

/-- All three numerical example triples are special rational Diophantine triples, with
`r5 a₁ a₁ b₁ b₁ c₁ = 0`, `r4 a₂ b₂ b₂ c₂ = 0`, and `r4 a₃ b₃ b₃ c₃ = 0`. -/
theorem example_triples_special_and_regular :
    let (a₁, b₁, c₁) := exampleTriple1
    let (a₂, b₂, c₂) := exampleTriple2
    let (a₃, b₃, c₃) := exampleTriple3
    IsSpecialTriple a₁ b₁ c₁ ∧ IsSpecialTriple a₂ b₂ c₂ ∧ IsSpecialTriple a₃ b₃ c₃ ∧
      r5 a₁ a₁ b₁ b₁ c₁ = 0 ∧ r4 a₂ b₂ b₂ c₂ = 0 ∧ r4 a₃ b₃ b₃ c₃ = 0 := by
  simp only [exampleTriple1_def, exampleTriple2_def, exampleTriple3_def,
    isSpecialTriple_iff, isRatDiophantineTriple_iff, isStrongElement_iff,
    orderThreePoly_def, r4_def, r5_def]
  refine ⟨⟨⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
      ⟨149 / 19, by norm_num⟩, ⟨149 / 117, by norm_num⟩, ⟨149 / 136, by norm_num⟩⟩,
      ⟨30545 / 2223, by norm_num⟩, ⟨23393 / 5168, by norm_num⟩, by norm_num⟩,
    ⟨⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
      ⟨205 / 117, by norm_num⟩, ⟨205 / 19, by norm_num⟩, ⟨205 / 136, by norm_num⟩⟩,
      ⟨30545 / 2223, by norm_num⟩, ⟨32185 / 31824, by norm_num⟩, by norm_num⟩,
    ⟨⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
      ⟨157 / 272, by norm_num⟩, ⟨157 / 38, by norm_num⟩, ⟨157 / 234, by norm_num⟩⟩,
      ⟨23393 / 5168, by norm_num⟩, ⟨32185 / 31824, by norm_num⟩, by norm_num⟩,
    by norm_num, by norm_num, by norm_num⟩

/-- Counterexample witnessing the coordinate-ordering mismatch between the choice of
`phiTriple` fixing `[-ab, 0] ↦ [-a'b', 0], [-ac, 0] ↦ [-a'c', 0], [-bc, 0] ↦ [-b'c', 0]`
and the formula `b' = x(φ_{W₁}(B + T₃)) / (a' b' c')`: on `exampleTriple1`, the second entry
`10881/1292` differs from `x(φ_{W₁}(B + T₃)) / (a' b' c') = 4807/31824`, which equals the
third entry. -/
theorem counterexample_sec6_line334_ordering :
    have ha : (30464 / 2223 : ℚ) ≠ 0 := by norm_num
    have hb : (22815 / 5168 : ℚ) ≠ 0 := by norm_num
    have hc : (361 / 7956 : ℚ) ≠ 0 := by norm_num
    have hab : (30464 / 2223 : ℚ) ≠ 22815 / 5168 := by norm_num
    have hac : (30464 / 2223 : ℚ) ≠ 361 / 7956 := by norm_num
    have hbc : (22815 / 5168 : ℚ) ≠ 361 / 7956 := by norm_num
    have hr : (30464 / 2223 : ℚ) * (22815 / 5168) + 1 = (149 / 19 : ℚ) ^ 2 := by norm_num
    have hs : (30464 / 2223 : ℚ) * (361 / 7956) + 1 = (149 / 117 : ℚ) ^ 2 := by norm_num
    have ht : (22815 / 5168 : ℚ) * (361 / 7956) + 1 = (-149 / 136 : ℚ) ^ 2 := by norm_num
    have hu : (30464 / 2223 : ℚ) ^ 2 + 1 = (30545 / 2223 : ℚ) ^ 2 := by norm_num
    have hv : (22815 / 5168 : ℚ) ^ 2 + 1 = (-23393 / 5168 : ℚ) ^ 2 := by norm_num
    have h2W : 2 • pointW1 ha hb hc hab hac hbc hr hs hu ≠ 0 :=
      two_smul_pointW1_ne_zero ha hb hc hab hac hbc hr hs hu (by norm_num) (by norm_num)
    have hk : -((149 / 19 : ℚ) * (149 / 117) / (30545 / 2223)) ≠ 0 := by norm_num
    have hkx : 1 - (pointW1 ha hb hc hab hac hbc hr hs hu).xCoord =
        (-((149 / 19 : ℚ) * (149 / 117) / (30545 / 2223))) ^ 2 := by
      rw [one_sub_xCoord_pointW1 ha hb hc hab hac hbc hr hs hu, neg_sq]
    let T' := phiTriple (30464 / 2223) (22815 / 5168) (361 / 7956)
      (pointW1 ha hb hc hab hac hbc hr hs hu) (-((149 / 19) * (149 / 117) / (30545 / 2223)))
    let B := pointB ha hb hc hab hac hbc hr ht hv
    let T₃ := pointT3 ha hb hc hab hac hbc
    T' = (30464 / 2223, 10881 / 1292, 4807 / 31824) ∧
      T'.2.1 ≠ (phiAddEquiv h2W hk hkx (B + T₃)).xCoord / (T'.1 * T'.2.1 * T'.2.2) ∧
      T'.2.2 = (phiAddEquiv h2W hk hkx (B + T₃)).xCoord / (T'.1 * T'.2.1 * T'.2.2) := by
  intro ha hb hc hab hac hbc hr hs ht hu hv h2W hk hkx
  dsimp only
  have hT : phiTriple (30464 / 2223) (22815 / 5168) (361 / 7956)
      (pointW1 ha hb hc hab hac hbc hr hs hu)
      (-((149 / 19) * (149 / 117) / (30545 / 2223))) =
      (30464 / 2223, 10881 / 1292, 4807 / 31824) := by
    rw [phiTriple_pointW1 ha hb hc hab hac hbc hr hs hu (by norm_num) (by norm_num)]
    norm_num
  have hprop := prop_sec6_W1_phiTriple ha hb hc hab hac hbc hr hs ht hu hv h2W hk hkx
  dsimp only at hprop
  refine ⟨hT, ?_, hprop.2⟩
  rw [← hprop.2, hT]; norm_num

/-- Complete verification of the numerical example points `A, B, S, W₁, W₂`, the relations
`3 • S = 0` and `A + B + S = 0`, and the degree-one isomorphisms from `exampleTriple1` to
`exampleTriple2` and `exampleTriple3`. -/
theorem example_section6_points_and_isomorphisms :
    familyF1 (-119 / 128) (-135 / 169) = exampleTriple1 ∧
    familyF2 (-119 / 128) (-135 / 169) = exampleTriple2 ∧
    familyF3 (-119 / 128) (-135 / 169) = exampleTriple3 ∧
    have ha : (30464 / 2223 : ℚ) ≠ 0 := by norm_num
    have hb : (22815 / 5168 : ℚ) ≠ 0 := by norm_num
    have hc : (361 / 7956 : ℚ) ≠ 0 := by norm_num
    have hab : (30464 / 2223 : ℚ) ≠ 22815 / 5168 := by norm_num
    have hac : (30464 / 2223 : ℚ) ≠ 361 / 7956 := by norm_num
    have hbc : (22815 / 5168 : ℚ) ≠ 361 / 7956 := by norm_num
    have hr : (30464 / 2223 : ℚ) * (22815 / 5168) + 1 = (149 / 19 : ℚ) ^ 2 := by norm_num
    have hs : (30464 / 2223 : ℚ) * (361 / 7956) + 1 = (149 / 117 : ℚ) ^ 2 := by norm_num
    have ht : (22815 / 5168 : ℚ) * (361 / 7956) + 1 = (-149 / 136 : ℚ) ^ 2 := by norm_num
    have hu : (30464 / 2223 : ℚ) ^ 2 + 1 = (30545 / 2223 : ℚ) ^ 2 := by norm_num
    have hv : (22815 / 5168 : ℚ) ^ 2 + 1 = (-23393 / 5168 : ℚ) ^ 2 := by norm_num
    let A := pointA ha hb hc hab hac hbc hr hs hu
    let B := pointB ha hb hc hab hac hbc hr ht hv
    let S := pointS ha hb hc hab hac hbc hr hs ht
    let W₁ := pointW1 ha hb hc hab hac hbc hr hs hu
    let W₂ := pointW2 ha hb hc hab hac hbc hr ht hv
    let k₁ : ℚ := -((149 / 19) * (149 / 117) / (30545 / 2223))
    let k₂ : ℚ := (149 / 19) * (-149 / 136) / (-23393 / 5168)
    let T₁' := phiTriple (30464 / 2223) (22815 / 5168) (361 / 7956) W₁ k₁
    let T₂' := phiTriple (30464 / 2223) (22815 / 5168) (361 / 7956) W₂ k₂
    (A.xCoord, A.yCoord) = (250880 / 6669, 94938136300 / 252028179) ∧
    (B.xCoord, B.yCoord) = (266175 / 21964, 18177179755 / 170264928) ∧
    (S.xCoord, S.yCoord) = (1, -3307949 / 302328) ∧
    3 • S = 0 ∧ A + B + S = 0 ∧
    (W₁.xCoord, W₁.yCoord) = (19824 / 42025, -726438832196 / 108524729625) ∧
    (W₂.xCoord, W₂.yCoord) = (-64155 / 24649, 29291888395 / 1764671208) ∧
    ({T₁'.1, T₁'.2.1, T₁'.2.2} : Finset ℚ) =
      {exampleTriple2.1, exampleTriple2.2.1, exampleTriple2.2.2} ∧
    ({T₂'.1, T₂'.2.1, T₂'.2.2} : Finset ℚ) =
      {exampleTriple3.1, exampleTriple3.2.1, exampleTriple3.2.2} ∧
    (∃ φ₁ : TauCeti.Isogeny (inducedCurve (30464 / 2223) (22815 / 5168) (361 / 7956))
        (inducedCurve exampleTriple2.1 exampleTriple2.2.1 exampleTriple2.2.2),
        φ₁.degree = 1) ∧
    (∃ φ₂ : TauCeti.Isogeny (inducedCurve (30464 / 2223) (22815 / 5168) (361 / 7956))
        (inducedCurve exampleTriple3.1 exampleTriple3.2.1 exampleTriple3.2.2),
        φ₂.degree = 1) := by
  refine ⟨by simp only [familyF1_def, exampleTriple1_def]; norm_num,
    by simp only [familyF2_def, exampleTriple2_def]; norm_num,
    by simp only [familyF3_def, exampleTriple3_def]; norm_num, ?_⟩
  intro ha hb hc hab hac hbc hr hs ht hu hv
  dsimp only
  set A := pointA ha hb hc hab hac hbc hr hs hu
  set B := pointB ha hb hc hab hac hbc hr ht hv
  set S := pointS ha hb hc hab hac hbc hr hs ht
  set W₁ := pointW1 ha hb hc hab hac hbc hr hs hu
  set W₂ := pointW2 ha hb hc hab hac hbc hr ht hv
  set k₁ : ℚ := -((149 / 19) * (149 / 117) / (30545 / 2223))
  set k₂ : ℚ := (149 / 19) * (-149 / 136) / (-23393 / 5168)
  have h3S : 3 • S = 0 :=
    (three_smul_pointS_eq_zero_iff ha hb hc hab hac hbc hr hs ht).mpr
      (by simp only [orderThreePoly_def]; norm_num)
  have hABS : A + B + S = 0 := by
    refine add_eq_zero_iff_eq_neg.mpr ?_
    have hxne : (30464 / 2223 : ℚ) * ((30464 / 2223) * (22815 / 5168) * (361 / 7956)) ≠
        (22815 / 5168) * ((30464 / 2223) * (22815 / 5168) * (361 / 7956)) := by norm_num
    rw [show A = pointA ha hb hc hab hac hbc hr hs hu from rfl,
      show B = pointB ha hb hc hab hac hbc hr ht hv from rfl,
      pointA_def, pointB_def, Point.add_of_X_ne hxne]
    refine Point.eq_of_coords (Point.some_ne_zero _)
      (neg_ne_zero.mpr (pointS_ne_zero ha hb hc hab hac hbc hr hs ht)) ?_ ?_
    · rw [Point.xCoord_some, Point.xCoord_neg, xCoord_pointS]
      simp only [WeierstrassCurve.Affine.addX, WeierstrassCurve.Affine.slope_of_X_ne hxne,
        inducedCurve_toAffine_a₁, inducedCurve_toAffine_a₂]
      norm_num
    · rw [Point.yCoord_some, Point.yCoord_neg (pointS_ne_zero ha hb hc hab hac hbc hr hs ht),
        inducedCurve_negY, yCoord_pointS]
      simp only [WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negAddY,
        WeierstrassCurve.Affine.addX, WeierstrassCurve.Affine.slope_of_X_ne hxne,
        inducedCurve_toAffine_a₁, inducedCurve_toAffine_a₂, inducedCurve_negY]
      norm_num
  have hT₁ : phiTriple (30464 / 2223) (22815 / 5168) (361 / 7956) W₁ k₁ =
      (30464 / 2223, 10881 / 1292, 4807 / 31824) := by
    rw [phiTriple_pointW1 ha hb hc hab hac hbc hr hs hu (by norm_num) (by norm_num)]; norm_num
  have hT₂ : phiTriple (30464 / 2223) (22815 / 5168) (361 / 7956) W₂ k₂ =
      (-8092 / 2223, -22815 / 5168, 4807 / 31824) := by
    rw [phiTriple_pointW2 ha hb hc hab hac hbc hr ht hv (by norm_num) (by norm_num)]; norm_num
  have h2W1 : 2 • W₁ ≠ 0 :=
    two_smul_pointW1_ne_zero ha hb hc hab hac hbc hr hs hu (by norm_num) (by norm_num)
  have h2W2 : 2 • W₂ ≠ 0 :=
    two_smul_pointW2_ne_zero ha hb hc hab hac hbc hr ht hv (by norm_num) (by norm_num)
  have hk1 : k₁ ≠ 0 := by dsimp only [k₁]; norm_num
  have hk2 : k₂ ≠ 0 := by dsimp only [k₂]; norm_num
  have hkx1 : 1 - W₁.xCoord = k₁ ^ 2 := by
    dsimp only [W₁, k₁]; rw [one_sub_xCoord_pointW1, neg_sq]
  have hkx2 : 1 - W₂.xCoord = k₂ ^ 2 := one_sub_xCoord_pointW2 ..
  refine ⟨by simp only [A, xCoord_pointA, yCoord_pointA]; norm_num,
    by simp only [B, xCoord_pointB, yCoord_pointB]; norm_num,
    by simp only [S, xCoord_pointS, yCoord_pointS]; norm_num,
    h3S, hABS,
    by rw [xCoord_pointW1, yCoord_pointW1]; norm_num,
    by rw [xCoord_pointW2, yCoord_pointW2]; norm_num,
    by rw [hT₁, exampleTriple2_def]; ext x; simp [or_comm, or_left_comm],
    by rw [hT₂, exampleTriple3_def]; ext x; simp [or_comm, or_left_comm],
    ?_, ?_⟩
  · refine isogeny_of_perm h2W1 hk1 hkx1 ?_
    rw [hT₁, exampleTriple2_def]; exact inducedCurve_swap_bc _ _ _
  · refine isogeny_of_perm h2W2 hk2 hkx2 ?_
    rw [hT₂, exampleTriple3_def]; exact inducedCurve_perm_cab _ _ _

/-- Erratum witness for the numerical example parameter `(u₀, v₀) = (-119/128, -135/169)`:
it does not lie on $C : p(u, v) = 0$ (where `p(u₀, v₀) = 79514590977 / 3041632256 ≠ 0`),
but rather on the isomorphic curve $s_1(u, v) = 0$; its image `σ(u₀, v₀) = (-128/119, 135/169)`
lies on $C : p(u, v) = 0$ and produces the negated triples `-exampleTriple1`, `-exampleTriple2`,
`-exampleTriple3`. -/
theorem counterexample_example_point_not_on_C :
    curvePoly (-119 / 128) (-135 / 169) = 79514590977 / 3041632256 ∧
    curvePoly (-119 / 128) (-135 / 169) ≠ 0 ∧
    curvePolyS1 (-119 / 128) (-135 / 169) = 0 ∧
    curvePoly (-128 / 119) (135 / 169) = 0 ∧
    familyF1 (-128 / 119) (135 / 169) =
      (-exampleTriple1.1, -exampleTriple1.2.1, -exampleTriple1.2.2) ∧
    familyF2 (-128 / 119) (135 / 169) =
      (-exampleTriple2.1, -exampleTriple2.2.1, -exampleTriple2.2.2) ∧
    familyF3 (-128 / 119) (135 / 169) =
      (-exampleTriple3.1, -exampleTriple3.2.1, -exampleTriple3.2.2) := by
  simp only [curvePoly_def, curvePolyS1_def, familyF1_def, familyF2_def, familyF3_def,
    exampleTriple1_def, exampleTriple2_def, exampleTriple3_def]
  norm_num

end Papers.arxiv_2403_17959

end
