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

public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.GroupTheory.OrderOfElement
public import Papers.arxiv_2403_17959.Defs

import PaperLib.AlgebraicGeometry.AbelianVariety.MazurTorsion
import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Formula
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.Torsion
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Arithmetic of the Induced Elliptic Curve $E_{a,b,c}$

Elliptic-curve arithmetic on $E_{a,b,c} : y^2 = (x + ab)(x + ac)(x + bc)$ for constructing
infinitely many rational Diophantine sextuples extending a triple $\{a, b, c\}$ with
$S(a, b, c) = 0$.

## Main declarations
- `isSquare_xCoord_mul_add_sq`: $x(Q) x(T) x(Q + T) + \alpha^2$ is a square on
  $y^2 = x^3 + a_2 x^2 + a_4 x + \alpha^2$.
- `isSquare_mul_xCoord_add_ab`, `isSquare_mul_xCoord_add_ac`, `isSquare_mul_xCoord_add_bc`,
  `isSquare_xCoord_two_smul_add`, `isSquare_mul_add_one_of_two_smul`: two-descent squareness
  criteria on $E_{a,b,c}$.
- `two_smul_pointT1`, `two_smul_pointT2`, `two_smul_pointT3`, `pointT1_ne_pointT2`,
  `pointT1_ne_pointT3`, `pointT2_ne_pointT3`, `pointT1_add_pointT2`: $2$-torsion points.
- `pointR_ne_zero`, `yCoord_pointR_ne_zero`, `two_smul_pointR`: the halving relation $2R = S$.
- `mul_add_one_ne_zero_of_orderThreePoly`, `three_smul_pointS_eq_zero_iff`,
  `addOrderOf_pointS_eq_three_iff`: order-$3$ criterion for $S$ via $S(a,b,c) = 0$.
- `dkms_sextuple_of_infiniteOrder`, `infinite_sextuple_extensions_of_infiniteOrder`: infinitely
  many sextuple extensions when $S(a,b,c) = 0$ and $P$ has infinite order.
- `xCoord_two_smul_pointP`, `not_isOfFinAddOrder_pointP_of_r4_ne_zero`: infinite-order criterion
  for $P$ via Mazur's torsion theorem when $S(a,b,c) = 0$ and $r_4(a, b, c, 0) \neq 0$.

## Axioms
Every declaration except `not_isOfFinAddOrder_pointP_of_r4_ne_zero` is proved under standard Lean
axioms. `not_isOfFinAddOrder_pointP_of_r4_ne_zero` uses
`TauCeti.AlgebraicGeometry.AbelianVariety.mazur_torsion`.

## Source correspondence
- Section 2 (`main.tex:166-190`) and Proposition `prop:imrn` (`main.tex:341-348`) of
  `arXiv:2403.17959v1`.

## Formalization Notes
- `two_smul_pointR` uses the corrected coordinate $x(R) = rs + rt + st + 1$ defined in `Defs.lean`
  (see `README.md#formalization-notes`).
-/

public section

namespace Papers.arxiv_2403_17959

open WeierstrassCurve

private lemma inducedCurve_toAffine_a₁ (a b c : ℚ) : (inducedCurve a b c).toAffine.a₁ = 0 :=
  inducedCurve_a₁ a b c
private lemma inducedCurve_toAffine_a₂ (a b c : ℚ) :
    (inducedCurve a b c).toAffine.a₂ = a * b + a * c + b * c := inducedCurve_a₂ a b c
private lemma inducedCurve_toAffine_a₃ (a b c : ℚ) : (inducedCurve a b c).toAffine.a₃ = 0 :=
  inducedCurve_a₃ a b c
private lemma inducedCurve_toAffine_a₄ (a b c : ℚ) :
    (inducedCurve a b c).toAffine.a₄ = a * b * c * (a + b + c) := inducedCurve_a₄ a b c
private lemma inducedCurve_toAffine_a₆ (a b c : ℚ) :
    (inducedCurve a b c).toAffine.a₆ = (a * b * c) ^ 2 := inducedCurve_a₆ a b c
private lemma inducedCurve_negY (a b c x y : ℚ) :
    (inducedCurve a b c).toAffine.negY x y = -y := by simp [WeierstrassCurve.Affine.negY]

/-! ### Coordinate-shift squareness and the three-point product identity -/

private lemma eval_addPolynomial_eq_sq {W : WeierstrassCurve ℚ} (ha₁ : W.a₁ = 0) (ha₃ : W.a₃ = 0)
    {Q T : W.toAffine.Point} (hQ : Q ≠ 0) (hT : T ≠ 0) (hQT : Q + T ≠ 0) (e : ℚ) :
    IsSquare ((Q.xCoord - e) * (T.xCoord - e) * ((Q + T).xCoord - e) +
      (e ^ 3 + W.a₂ * e ^ 2 + W.a₄ * e + W.a₆)) := by
  obtain ⟨x₁, y₁, h₁, rfl⟩ := WeierstrassCurve.Affine.Point.exists_eq_some_of_ne_zero hQ
  obtain ⟨x₂, y₂, h₂, rfl⟩ := WeierstrassCurve.Affine.Point.exists_eq_some_of_ne_zero hT
  have hxy : ¬(x₁ = x₂ ∧ y₁ = W.toAffine.negY x₂ y₂) := by
    rintro ⟨hx, hy⟩; exact hQT (WeierstrassCurve.Affine.Point.add_of_Y_eq hx hy)
  set ℓ := W.toAffine.slope x₁ x₂ y₁ y₂
  have hadd := WeierstrassCurve.Affine.Point.add_some (W := W.toAffine) hxy (h₁ := h₁) (h₂ := h₂)
  rw [hadd, WeierstrassCurve.Affine.Point.xCoord_some, WeierstrassCurve.Affine.Point.xCoord_some,
    WeierstrassCurve.Affine.Point.xCoord_some]
  have hpoly := congrArg (Polynomial.eval e)
    (WeierstrassCurve.Affine.addPolynomial_slope h₁.1 h₂.1 hxy)
  rw [WeierstrassCurve.Affine.addPolynomial_eq] at hpoly
  simp only [Polynomial.eval_neg, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
    Polynomial.eval_C, Cubic.toPoly, Polynomial.eval_add, Polynomial.eval_pow,
    show W.toAffine.a₁ = 0 from ha₁, show W.toAffine.a₃ = 0 from ha₃,
    show W.toAffine.a₂ = W.a₂ from rfl, show W.toAffine.a₄ = W.a₄ from rfl,
    show W.toAffine.a₆ = W.a₆ from rfl] at hpoly
  exact ⟨ℓ * (e - x₁) + y₁, by linarith [hpoly]⟩

/-- For a short-form Weierstrass curve $y^2 = x^3 + a_2 x^2 + a_4 x + \alpha^2$ over $\mathbb{Q}$
and nonzero points $Q, T$ with $Q + T \neq \mathcal{O}$, the quantity
$x(Q) x(T) x(Q + T) + \alpha^2$ is a rational square. -/
theorem isSquare_xCoord_mul_add_sq {W : WeierstrassCurve ℚ} (ha₁ : W.a₁ = 0) (ha₃ : W.a₃ = 0)
    {α : ℚ} (ha₆ : W.a₆ = α ^ 2) {Q T : W.toAffine.Point}
    (hQ : Q ≠ 0) (hT : T ≠ 0) (hQT : Q + T ≠ 0) :
    IsSquare (Q.xCoord * T.xCoord * (Q + T).xCoord + α ^ 2) := by
  simpa [ha₆] using eval_addPolynomial_eq_sq ha₁ ha₃ hQ hT hQT 0

private lemma isSquare_of_sq_mul {u v : ℚ} (hu : u ≠ 0) (h : IsSquare (u * u * v)) :
    IsSquare v := by
  rcases h with ⟨w, hw⟩; refine ⟨w / u, ?_⟩; field_simp [hu]; linarith

private lemma isSquare_of_mul_isSquare {u v : ℚ} (hu : u ≠ 0) (hsu : IsSquare u)
    (huv : IsSquare (u * v)) : IsSquare v := by
  rcases hsu with ⟨r, hr⟩
  have hr0 : r ≠ 0 := by intro h0; subst h0; simp only [mul_zero] at hr; exact hu hr
  exact isSquare_of_sq_mul hr0 (hr ▸ huv)

private lemma isSquare_div_of_mul {u v : ℚ} (hv : v ≠ 0) (h : IsSquare (v * u)) :
    IsSquare (u / v) := by
  rcases h with ⟨w, hw⟩; refine ⟨w / v, ?_⟩; field_simp [hv]; linarith

/-! ### Two-descent coordinate-shift squareness on $E_{a,b,c}$ -/

private lemma isSquare_mul_xCoord_add_of_root {a b c e : ℚ}
    {Q T : (inducedCurve a b c).toAffine.Point} (hQ : Q ≠ 0) (hT : T ≠ 0) (hQT : Q + T ≠ 0)
    (hroot : (-e) ^ 3 + (inducedCurve a b c).a₂ * (-e) ^ 2 +
      (inducedCurve a b c).a₄ * (-e) + (inducedCurve a b c).a₆ = 0) :
    IsSquare ((Q.xCoord + e) * (T.xCoord + e) * ((Q + T).xCoord + e)) := by
  have h := eval_addPolynomial_eq_sq (inducedCurve_a₁ a b c) (inducedCurve_a₃ a b c)
    hQ hT hQT (-e)
  rw [hroot, add_zero, sub_neg_eq_add, sub_neg_eq_add, sub_neg_eq_add] at h
  exact h

/-- For nonzero points $Q, T$ on $E_{a,b,c}$ with $Q + T \neq \mathcal{O}$, the product
$(x(Q) + ab)(x(T) + ab)(x(Q + T) + ab)$ is a rational square. -/
theorem isSquare_mul_xCoord_add_ab {a b c : ℚ} {Q T : (inducedCurve a b c).toAffine.Point}
    (hQ : Q ≠ 0) (hT : T ≠ 0) (hQT : Q + T ≠ 0) :
    IsSquare ((Q.xCoord + a * b) * (T.xCoord + a * b) * ((Q + T).xCoord + a * b)) :=
  isSquare_mul_xCoord_add_of_root hQ hT hQT (by
    simp only [inducedCurve_a₂, inducedCurve_a₄, inducedCurve_a₆]; ring)

/-- For nonzero points $Q, T$ on $E_{a,b,c}$ with $Q + T \neq \mathcal{O}$, the product
$(x(Q) + ac)(x(T) + ac)(x(Q + T) + ac)$ is a rational square. -/
theorem isSquare_mul_xCoord_add_ac {a b c : ℚ} {Q T : (inducedCurve a b c).toAffine.Point}
    (hQ : Q ≠ 0) (hT : T ≠ 0) (hQT : Q + T ≠ 0) :
    IsSquare ((Q.xCoord + a * c) * (T.xCoord + a * c) * ((Q + T).xCoord + a * c)) :=
  isSquare_mul_xCoord_add_of_root hQ hT hQT (by
    simp only [inducedCurve_a₂, inducedCurve_a₄, inducedCurve_a₆]; ring)

/-- For nonzero points $Q, T$ on $E_{a,b,c}$ with $Q + T \neq \mathcal{O}$, the product
$(x(Q) + bc)(x(T) + bc)(x(Q + T) + bc)$ is a rational square. -/
theorem isSquare_mul_xCoord_add_bc {a b c : ℚ} {Q T : (inducedCurve a b c).toAffine.Point}
    (hQ : Q ≠ 0) (hT : T ≠ 0) (hQT : Q + T ≠ 0) :
    IsSquare ((Q.xCoord + b * c) * (T.xCoord + b * c) * ((Q + T).xCoord + b * c)) :=
  isSquare_mul_xCoord_add_of_root hQ hT hQT (by
    simp only [inducedCurve_a₂, inducedCurve_a₄, inducedCurve_a₆]; ring)

private lemma yCoord_ne_zero_of_two_smul_ne_zero {a b c : ℚ}
    {N : (inducedCurve a b c).toAffine.Point} (hN : 2 • N ≠ 0) : N.yCoord ≠ 0 := by
  have hN0 : N ≠ 0 := by intro h0; subst h0; exact hN (nsmul_zero 2)
  obtain ⟨x, y, hns, rfl⟩ := WeierstrassCurve.Affine.Point.exists_eq_some_of_ne_zero hN0
  rw [WeierstrassCurve.Affine.Point.yCoord_some]
  intro hy; subst hy
  exact hN (by
    rw [two_nsmul]
    exact WeierstrassCurve.Affine.Point.add_self_of_Y_eq (by rw [inducedCurve_negY]; ring))

/-- If $2N \neq \mathcal{O}$ on $E_{a,b,c}$, then $x(2N) + ab$, $x(2N) + ac$, and $x(2N) + bc$
are all rational squares. -/
theorem isSquare_xCoord_two_smul_add {a b c : ℚ} {N : (inducedCurve a b c).toAffine.Point}
    (hN : 2 • N ≠ 0) :
    IsSquare ((2 • N).xCoord + a * b) ∧
    IsSquare ((2 • N).xCoord + a * c) ∧
    IsSquare ((2 • N).xCoord + b * c) := by
  have hN0 : N ≠ 0 := by intro h0; subst h0; exact hN (nsmul_zero 2)
  have hNN : N + N ≠ 0 := by rwa [← two_nsmul]
  have hy : N.yCoord ≠ 0 := yCoord_ne_zero_of_two_smul_ne_zero hN
  have heq : N.yCoord ^ 2 = (N.xCoord + a * b) * (N.xCoord + a * c) * (N.xCoord + b * c) :=
    (inducedCurve_equation_iff a b c N.xCoord N.yCoord).mp
      (WeierstrassCurve.Affine.Point.nonsingular_coords hN0).1
  have hprod_ne : (N.xCoord + a * b) * (N.xCoord + a * c) * (N.xCoord + b * c) ≠ 0 := by
    rw [← heq]; exact pow_ne_zero 2 hy
  have h1 := isSquare_mul_xCoord_add_ab hN0 hN0 hNN
  have h2 := isSquare_mul_xCoord_add_ac hN0 hN0 hNN
  have h3 := isSquare_mul_xCoord_add_bc hN0 hN0 hNN
  rw [← two_nsmul] at h1 h2 h3
  exact ⟨isSquare_of_sq_mul (fun h ↦ hprod_ne (by simp [h])) h1,
    isSquare_of_sq_mul (fun h ↦ hprod_ne (by simp [h])) h2,
    isSquare_of_sq_mul (fun h ↦ hprod_ne (by simp [h])) h3⟩

private lemma xCoord_pointP_add_some_zero {a b c x₂ : ℚ}
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hx₂ : x₂ ≠ 0) (h₂ : (inducedCurve a b c).toAffine.Nonsingular x₂ 0) :
    (pointP ha hb hc hab hac hbc + .some x₂ 0 h₂).xCoord =
      (a * b * c) ^ 2 / x₂ ^ 2 - (a * b + a * c + b * c) - x₂ := by
  rw [pointP_def, WeierstrassCurve.Affine.Point.add_of_X_ne hx₂.symm,
    WeierstrassCurve.Affine.Point.xCoord_some]
  simp only [WeierstrassCurve.Affine.addX, WeierstrassCurve.Affine.slope_of_X_ne hx₂.symm,
    inducedCurve_toAffine_a₁, inducedCurve_toAffine_a₂]
  field_simp [hx₂]; ring

private lemma isSquare_root_mul_add_of_two_smul {a b c e₁ e₂ e₃ : ℚ}
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    {T : (inducedCurve a b c).toAffine.Point} (hT : T ≠ 0)
    (he₁ : e₁ ≠ 0) (hsum : e₁ + e₂ + e₃ = a * b + a * c + b * c)
    (hprod_e : e₁ * e₂ * e₃ = (a * b * c) ^ 2)
    (hroot : (-e₁ + a * b) * (-e₁ + a * c) * (-e₁ + b * c) = 0)
    (hs1 : IsSquare (T.xCoord + e₁)) (hs2 : IsSquare (T.xCoord + e₂))
    (hs3 : IsSquare (T.xCoord + e₃))
    (hPprod : IsSquare (((pointP ha hb hc hab hac hbc).xCoord + e₁) * (T.xCoord + e₁) *
      ((pointP ha hb hc hab hac hbc + T).xCoord + e₁))) :
    IsSquare (e₁ * ((pointP ha hb hc hab hac hbc + T).xCoord + e₁)) := by
  by_cases h0 : T.xCoord + e₁ = 0
  · have hx : T.xCoord = -e₁ := by linarith
    have heq := (inducedCurve_equation_iff a b c T.xCoord T.yCoord).mp
      (WeierstrassCurve.Affine.Point.nonsingular_coords hT).1
    have hy : T.yCoord = 0 := sq_eq_zero_iff.mp (by rw [heq, hx, hroot])
    have hns : (inducedCurve a b c).toAffine.Nonsingular (-e₁) 0 := by
      rw [← hx, ← hy]; exact WeierstrassCurve.Affine.Point.nonsingular_coords hT
    have hT_eq : T = .some (-e₁) 0 hns :=
      WeierstrassCurve.Affine.Point.eq_of_coords hT (WeierstrassCurve.Affine.Point.some_ne_zero _)
        (by simp [hx]) (by simp [hy])
    have hMx : (pointP ha hb hc hab hac hbc + T).xCoord =
        (a * b * c) ^ 2 / (-e₁) ^ 2 - (a * b + a * c + b * c) - (-e₁) := by
      rw [hT_eq]; exact xCoord_pointP_add_some_zero ha hb hc hab hac hbc (neg_ne_zero.mpr he₁) hns
    have hident : e₁ * ((pointP ha hb hc hab hac hbc + T).xCoord + e₁) =
        (T.xCoord + e₂) * (T.xCoord + e₃) := by
      rw [hMx, hx, ← hsum, ← hprod_e]; field_simp [he₁]; ring
    rw [hident]; exact hs2.mul hs3
  · rw [xCoord_pointP, zero_add] at hPprod
    have hPprod' : IsSquare ((T.xCoord + e₁) *
        (e₁ * ((pointP ha hb hc hab hac hbc + T).xCoord + e₁))) := by
      convert hPprod using 1; ring
    exact isSquare_of_mul_isSquare h0 hs1 hPprod'

/-- Two-descent extension criterion on $E_{a,b,c}$: for any $N \in E_{a,b,c}(\mathbb{Q})$ with
$M = P + 2N \neq \mathcal{O}$ and $d = x(M) / (abc)$, the quantities $ad + 1$, $bd + 1$, and
$cd + 1$ are all rational squares. -/
theorem isSquare_mul_add_one_of_two_smul {a b c : ℚ}
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (N : (inducedCurve a b c).toAffine.Point)
    (hM : pointP ha hb hc hab hac hbc + 2 • N ≠ 0) :
    let d := (pointP ha hb hc hab hac hbc + 2 • N).xCoord / (a * b * c)
    IsSquare (a * d + 1) ∧ IsSquare (b * d + 1) ∧ IsSquare (c * d + 1) := by
  dsimp only
  set P := pointP ha hb hc hab hac hbc
  set M := P + 2 • N
  set d := M.xCoord / (a * b * c)
  have hP0 : P ≠ 0 := pointP_ne_zero ha hb hc hab hac hbc
  by_cases h2N : 2 • N = 0
  · have hd : d = 0 := by simp [d, M, h2N, P]
    simp only [hd, mul_zero, zero_add]
    exact ⟨⟨1, by ring⟩, ⟨1, by ring⟩, ⟨1, by ring⟩⟩
  · obtain ⟨hTab, hTac, hTbc⟩ := isSquare_xCoord_two_smul_add h2N
    have had : a * d + 1 = (M.xCoord + b * c) / (b * c) := by dsimp [d]; field_simp [ha, hb, hc]
    have hbd : b * d + 1 = (M.xCoord + a * c) / (a * c) := by dsimp [d]; field_simp [ha, hb, hc]
    have hcd : c * d + 1 = (M.xCoord + a * b) / (a * b) := by dsimp [d]; field_simp [ha, hb, hc]
    rw [had, hbd, hcd]
    exact ⟨isSquare_div_of_mul (mul_ne_zero hb hc)
        (isSquare_root_mul_add_of_two_smul ha hb hc hab hac hbc h2N (mul_ne_zero hb hc)
          (by ring) (by ring) (by ring) hTbc hTab hTac (isSquare_mul_xCoord_add_bc hP0 h2N hM)),
      isSquare_div_of_mul (mul_ne_zero ha hc)
        (isSquare_root_mul_add_of_two_smul ha hb hc hab hac hbc h2N (mul_ne_zero ha hc)
          (by ring) (by ring) (by ring) hTac hTab hTbc (isSquare_mul_xCoord_add_ac hP0 h2N hM)),
      isSquare_div_of_mul (mul_ne_zero ha hb)
        (isSquare_root_mul_add_of_two_smul ha hb hc hab hac hbc h2N (mul_ne_zero ha hb)
          (by ring) (by ring) (by ring) hTab hTac hTbc (isSquare_mul_xCoord_add_ab hP0 h2N hM))⟩

/-! ### Properties of the points $T_1, T_2, T_3, R, S$ on $E_{a,b,c}$ -/

/-- The point `T₁ = [-ab, 0]` has order dividing `2`. -/
@[simp] theorem two_smul_pointT1 {a b c : ℚ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) : 2 • pointT1 ha hb hc hab hac hbc = 0 := by
  rw [two_nsmul, pointT1_def]
  exact WeierstrassCurve.Affine.Point.add_self_of_Y_eq (by rw [inducedCurve_negY]; ring)

/-- The point `T₂ = [-ac, 0]` has order dividing `2`. -/
@[simp] theorem two_smul_pointT2 {a b c : ℚ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) : 2 • pointT2 ha hb hc hab hac hbc = 0 := by
  rw [two_nsmul, pointT2_def]
  exact WeierstrassCurve.Affine.Point.add_self_of_Y_eq (by rw [inducedCurve_negY]; ring)

/-- The point `T₃ = [-bc, 0]` has order dividing `2`. -/
@[simp] theorem two_smul_pointT3 {a b c : ℚ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) : 2 • pointT3 ha hb hc hab hac hbc = 0 := by
  rw [two_nsmul, pointT3_def]
  exact WeierstrassCurve.Affine.Point.add_self_of_Y_eq (by rw [inducedCurve_negY]; ring)

/-- `T₁` and `T₂` are distinct on $E_{a,b,c}$. -/
theorem pointT1_ne_pointT2 {a b c : ℚ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    pointT1 ha hb hc hab hac hbc ≠ pointT2 ha hb hc hab hac hbc := by
  intro h; have hx := congrArg WeierstrassCurve.Affine.Point.xCoord h
  simp only [xCoord_pointT1, xCoord_pointT2, neg_inj] at hx; exact hbc (mul_left_cancel₀ ha hx)

/-- `T₁` and `T₃` are distinct on $E_{a,b,c}$. -/
theorem pointT1_ne_pointT3 {a b c : ℚ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    pointT1 ha hb hc hab hac hbc ≠ pointT3 ha hb hc hab hac hbc := by
  intro h; have hx := congrArg WeierstrassCurve.Affine.Point.xCoord h
  simp only [xCoord_pointT1, xCoord_pointT3, neg_inj] at hx
  exact hac (mul_right_cancel₀ hb (hx.trans (mul_comm b c)))

/-- `T₂` and `T₃` are distinct on $E_{a,b,c}$. -/
theorem pointT2_ne_pointT3 {a b c : ℚ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    pointT2 ha hb hc hab hac hbc ≠ pointT3 ha hb hc hab hac hbc := by
  intro h; have hx := congrArg WeierstrassCurve.Affine.Point.xCoord h
  simp only [xCoord_pointT2, xCoord_pointT3, neg_inj] at hx; exact hab (mul_right_cancel₀ hc hx)

/-- The sum of the two-torsion points `T₁` and `T₂` equals `T₃`. -/
theorem pointT1_add_pointT2 {a b c : ℚ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    pointT1 ha hb hc hab hac hbc + pointT2 ha hb hc hab hac hbc =
      pointT3 ha hb hc hab hac hbc := by
  have hxne : -(a * b) ≠ -(a * c) := fun h ↦ hbc (mul_left_cancel₀ ha (neg_inj.mp h))
  rw [pointT1_def, pointT2_def, WeierstrassCurve.Affine.Point.add_of_X_ne hxne]
  apply WeierstrassCurve.Affine.Point.eq_of_coords
    (WeierstrassCurve.Affine.Point.some_ne_zero _) (pointT3_ne_zero ha hb hc hab hac hbc)
  · simp only [WeierstrassCurve.Affine.Point.xCoord_some, xCoord_pointT3,
      WeierstrassCurve.Affine.addX, WeierstrassCurve.Affine.slope_of_X_ne hxne,
      inducedCurve_toAffine_a₁, inducedCurve_toAffine_a₂]; ring
  · simp only [WeierstrassCurve.Affine.Point.yCoord_some, yCoord_pointT3,
      WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negAddY,
      WeierstrassCurve.Affine.slope_of_X_ne hxne, inducedCurve_negY]; ring

/-- The point `R` on $E_{a,b,c}$ is nonzero. -/
@[simp] theorem pointR_ne_zero {a b c r s t : ℚ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hr : a * b + 1 = r ^ 2) (hs : a * c + 1 = s ^ 2) (ht : b * c + 1 = t ^ 2) :
    pointR ha hb hc hab hac hbc hr hs ht ≠ 0 := by
  rw [pointR_def]; exact WeierstrassCurve.Affine.Point.some_ne_zero _

/-- The $y$-coordinate `(r + s)(r + t)(s + t)` of `pointR` is nonzero for distinct nonzero
`a, b, c`. -/
theorem yCoord_pointR_ne_zero {a b c r s t : ℚ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hr : a * b + 1 = r ^ 2) (hs : a * c + 1 = s ^ 2) (ht : b * c + 1 = t ^ 2) :
    (pointR ha hb hc hab hac hbc hr hs ht).yCoord ≠ 0 := by
  rw [yCoord_pointR]
  have hsq : ∀ {x y : ℚ}, x + y = 0 → x ^ 2 = y ^ 2 := fun {x y} h ↦ by
    rw [show x = -y by linarith]; ring
  exact mul_ne_zero (mul_ne_zero
    (fun h ↦ hbc (mul_left_cancel₀ ha (by linarith [hsq h])))
    (fun h ↦ hac (mul_right_cancel₀ hb (by linarith [hsq h]))))
    (fun h ↦ hab (mul_right_cancel₀ hc (by linarith [hsq h])))

/-- On $E_{a,b,c}$, doubling `pointR` unconditionally gives `pointS`. -/
theorem two_smul_pointR {a b c r s t : ℚ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hr : a * b + 1 = r ^ 2) (hs : a * c + 1 = s ^ 2) (ht : b * c + 1 = t ^ 2) :
    2 • pointR ha hb hc hab hac hbc hr hs ht = pointS ha hb hc hab hac hbc hr hs ht := by
  have hy0 : (r + s) * (r + t) * (s + t) ≠ 0 := by
    simpa [yCoord_pointR] using yCoord_pointR_ne_zero ha hb hc hab hac hbc hr hs ht
  have hyne : (r + s) * (r + t) * (s + t) ≠
      (inducedCurve a b c).toAffine.negY (r * s + r * t + s * t + 1)
        ((r + s) * (r + t) * (s + t)) := by
    rw [inducedCurve_negY]; intro h; exact hy0 (by linarith)
  have hab' : a * b = r ^ 2 - 1 := by linarith
  have hac' : a * c = s ^ 2 - 1 := by linarith
  have hbc' : b * c = t ^ 2 - 1 := by linarith
  have hslope : (inducedCurve a b c).toAffine.slope
      (r * s + r * t + s * t + 1) (r * s + r * t + s * t + 1)
      ((r + s) * (r + t) * (s + t)) ((r + s) * (r + t) * (s + t)) = r + s + t := by
    rw [WeierstrassCurve.Affine.slope_of_Y_ne rfl hyne, inducedCurve_negY]
    simp only [inducedCurve_toAffine_a₁, inducedCurve_toAffine_a₂, inducedCurve_toAffine_a₄]
    have hnum : a * b * c * (a + b + c) =
        (r ^ 2 - 1) * (s ^ 2 - 1) + (r ^ 2 - 1) * (t ^ 2 - 1) + (s ^ 2 - 1) * (t ^ 2 - 1) := by
      have : a * b * c * (a + b + c) = (a * b) * (a * c) + (a * b) * (b * c) + (a * c) * (b * c) :=
        by ring
      rw [this, hab', hac', hbc']
    have hden : (r + s) * (r + t) * (s + t) - -((r + s) * (r + t) * (s + t)) ≠ 0 := by
      rw [show (r + s) * (r + t) * (s + t) - -((r + s) * (r + t) * (s + t)) =
          2 * ((r + s) * (r + t) * (s + t)) by ring]
      exact mul_ne_zero (by norm_num) hy0
    rw [hnum, hab', hac', hbc', div_eq_iff hden]; ring
  rw [two_nsmul, pointR_def, WeierstrassCurve.Affine.Point.add_self_of_Y_ne hyne]
  apply WeierstrassCurve.Affine.Point.eq_of_coords
    (WeierstrassCurve.Affine.Point.some_ne_zero _) (pointS_ne_zero ha hb hc hab hac hbc hr hs ht)
  · rw [WeierstrassCurve.Affine.Point.xCoord_some, xCoord_pointS,
      WeierstrassCurve.Affine.addX, hslope]
    simp only [inducedCurve_toAffine_a₁, inducedCurve_toAffine_a₂, hab', hac', hbc']; ring
  · rw [WeierstrassCurve.Affine.Point.yCoord_some, yCoord_pointS,
      WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negAddY, inducedCurve_negY,
      WeierstrassCurve.Affine.addX, hslope]
    simp only [inducedCurve_toAffine_a₁, inducedCurve_toAffine_a₂, hab', hac', hbc']; ring

/-- If `a, b, c` are distinct and nonzero with `orderThreePoly a b c = 0`, then `ab + 1`, `ac + 1`,
and `bc + 1` are all nonzero. -/
theorem mul_add_one_ne_zero_of_orderThreePoly {a b c : ℚ}
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hS : orderThreePoly a b c = 0) :
    a * b + 1 ≠ 0 ∧ a * c + 1 ≠ 0 ∧ b * c + 1 ≠ 0 := by
  have haux : ∀ x y z : ℚ, x ≠ 0 → x ≠ z → y ≠ z → orderThreePoly x y z = 0 →
      x * y + 1 ≠ 0 := by
    intro x y z hx hxz hyz hpoly hxy
    have hy : y = -(1 / x) := by field_simp [hx]; linarith
    have hval : x ^ 2 * orderThreePoly x y z = -(x - z) ^ 2 * (x * z + 1) ^ 2 := by
      rw [orderThreePoly_def, hy]; field_simp [hx]; ring
    rw [hpoly, mul_zero] at hval
    rcases mul_eq_zero.mp (show (x - z) ^ 2 * (x * z + 1) ^ 2 = 0 by linarith) with h1 | h2
    · exact hxz (sub_eq_zero.mp (sq_eq_zero_iff.mp h1))
    · have hxz' : x * z + 1 = 0 := sq_eq_zero_iff.mp h2
      exact hyz (mul_left_cancel₀ hx (by linarith))
  have hS_cab : orderThreePoly c a b = 0 := by
    rw [orderThreePoly_def] at hS ⊢; linear_combination hS
  have hS_bca : orderThreePoly b c a = 0 := by
    rw [orderThreePoly_def] at hS ⊢; linear_combination hS
  exact ⟨haux a b c ha hac hbc hS,
    by rw [mul_comm]; exact haux c a b hc hbc.symm hab hS_cab,
    haux b c a hb hab.symm hac.symm hS_bca⟩

/-- On $E_{a,b,c}$, `3 • S = 0` holds if and only if `orderThreePoly a b c = 0`. -/
theorem three_smul_pointS_eq_zero_iff {a b c r s t : ℚ}
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hr : a * b + 1 = r ^ 2) (hs : a * c + 1 = s ^ 2) (ht : b * c + 1 = t ^ 2) :
    3 • pointS ha hb hc hab hac hbc hr hs ht = 0 ↔ orderThreePoly a b c = 0 := by
  set S := pointS ha hb hc hab hac hbc hr hs ht
  have hS0 : S ≠ 0 := pointS_ne_zero ha hb hc hab hac hbc hr hs ht
  obtain ⟨hnsS, hS_eq⟩ : ∃ hns, S = .some 1 (r * s * t) hns :=
    ⟨_, pointS_def ha hb hc hab hac hbc hr hs ht⟩
  have h3_iff : 3 • S = 0 ↔ 2 • S = -S := by rw [succ_nsmul, add_eq_zero_iff_eq_neg]
  rw [h3_iff]
  by_cases hrst : r * s * t = 0
  · have h2S : 2 • S = 0 := by
      rw [two_nsmul, hS_eq]
      exact WeierstrassCurve.Affine.Point.add_self_of_Y_eq (by
        rw [inducedCurve_negY, hrst, neg_zero])
    constructor
    · intro h; rw [h2S] at h; exact absurd h.symm (neg_ne_zero.mpr hS0)
    · intro hpoly
      obtain ⟨h1, h2, h3⟩ := mul_add_one_ne_zero_of_orderThreePoly ha hb hc hab hac hbc hpoly
      have hsq : (r * s * t) ^ 2 = (a * b + 1) * (a * c + 1) * (b * c + 1) := by
        rw [hr, hs, ht]; ring
      exact absurd (show (r * s * t) ^ 2 = 0 by rw [hrst]; ring)
        (by rw [hsq]; exact mul_ne_zero (mul_ne_zero h1 h2) h3)
  · have hyne : r * s * t ≠ (inducedCurve a b c).toAffine.negY 1 (r * s * t) := by
      rw [inducedCurve_negY]; intro h; exact hrst (by linarith)
    have h2S_some : 2 • S = .some _ _
        (WeierstrassCurve.Affine.nonsingular_add hnsS hnsS (fun hxy ↦ hyne hxy.2)) := by
      rw [two_nsmul, hS_eq, WeierstrassCurve.Affine.Point.add_self_of_Y_ne hyne]
    have h2S0 : 2 • S ≠ 0 := by rw [h2S_some]; exact WeierstrassCurve.Affine.Point.some_ne_zero _
    have hx_iff : 2 • S = -S ↔ (2 • S).xCoord = 1 := by
      constructor
      · intro h; rw [h, WeierstrassCurve.Affine.Point.xCoord_neg, xCoord_pointS]
      · intro hx
        have h' : (2 • S).xCoord = S.xCoord := by rw [hx, xCoord_pointS]
        rcases WeierstrassCurve.Affine.Point.eq_or_eq_neg_of_xCoord_eq h2S0 hS0 h' with h | h
        · exact absurd (add_left_cancel ((by rwa [← two_nsmul] : S + S = S).trans
            (add_zero S).symm)) hS0
        · exact h
    rw [hx_iff]
    have hprod : (r * s * t) ^ 2 = (a * b + 1) * (a * c + 1) * (b * c + 1) := by
      rw [hr, hs, ht]; ring
    have hden_ne : (4 * (r * s * t) ^ 2 : ℚ) ≠ 0 :=
      mul_ne_zero (by norm_num) (pow_ne_zero 2 hrst)
    have h2Sx : (2 • S).xCoord =
        (1 ^ 4 - (inducedCurve a b c).toAffine.b₄ * 1 ^ 2 -
          2 * (inducedCurve a b c).toAffine.b₆ * 1 - (inducedCurve a b c).toAffine.b₈) /
        (4 * 1 ^ 3 + (inducedCurve a b c).toAffine.b₂ * 1 ^ 2 +
          2 * (inducedCurve a b c).toAffine.b₄ * 1 + (inducedCurve a b c).toAffine.b₆) := by
      rw [h2S_some, WeierstrassCurve.Affine.Point.xCoord_some]
      exact WeierstrassCurve.Affine.addX_self_of_Y_ne hnsS.1 hyne
    have hden_eq : 4 * 1 ^ 3 + (inducedCurve a b c).toAffine.b₂ * 1 ^ 2 +
        2 * (inducedCurve a b c).toAffine.b₄ * 1 + (inducedCurve a b c).toAffine.b₆ =
        4 * (r * s * t) ^ 2 := by
      simp only [WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
        inducedCurve_toAffine_a₁, inducedCurve_toAffine_a₂, inducedCurve_toAffine_a₃,
        inducedCurve_toAffine_a₄, inducedCurve_toAffine_a₆]
      rw [hprod]; ring
    have hsub : (2 • S).xCoord - 1 = -(orderThreePoly a b c) / (4 * (r * s * t) ^ 2) := by
      rw [h2Sx, hden_eq, div_sub_one hden_ne]
      congr 1
      simp only [WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈,
        inducedCurve_toAffine_a₁, inducedCurve_toAffine_a₂, inducedCurve_toAffine_a₃,
        inducedCurve_toAffine_a₄, inducedCurve_toAffine_a₆, orderThreePoly_def]
      rw [hprod]; ring
    constructor
    · intro hx
      have h0 : -(orderThreePoly a b c) / (4 * (r * s * t) ^ 2) = 0 := by rw [← hsub, hx, sub_self]
      have hneg0 := (div_eq_zero_iff.mp h0).resolve_right hden_ne
      linarith
    · intro hpoly
      have h0 : (2 • S).xCoord - 1 = 0 := by rw [hsub, hpoly, neg_zero, zero_div]
      linarith

/-- On $E_{a,b,c}$, the additive order of `pointS` equals `3` if and only if
`orderThreePoly a b c = 0`. -/
theorem addOrderOf_pointS_eq_three_iff {a b c r s t : ℚ}
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hr : a * b + 1 = r ^ 2) (hs : a * c + 1 = s ^ 2) (ht : b * c + 1 = t ^ 2) :
    addOrderOf (pointS ha hb hc hab hac hbc hr hs ht) = 3 ↔ orderThreePoly a b c = 0 := by
  rw [← three_smul_pointS_eq_zero_iff ha hb hc hab hac hbc hr hs ht]
  have hS0 : pointS ha hb hc hab hac hbc hr hs ht ≠ 0 :=
    pointS_ne_zero ha hb hc hab hac hbc hr hs ht
  constructor
  · intro h; rw [← h, addOrderOf_nsmul_eq_zero]
  · intro h3
    have hdvd : addOrderOf (pointS ha hb hc hab hac hbc hr hs ht) ∣ 3 :=
      addOrderOf_dvd_of_nsmul_eq_zero h3
    have hne1 : addOrderOf (pointS ha hb hc hab hac hbc hr hs ht) ≠ 1 := by
      intro h1
      have h0 := addOrderOf_nsmul_eq_zero (pointS ha hb hc hab hac hbc hr hs ht)
      rw [h1, one_nsmul] at h0; exact hS0 h0
    exact (Nat.prime_three.eq_one_or_self_of_dvd _ hdvd).resolve_left hne1

/-! ### Construction of rational Diophantine sextuples when $P$ has infinite order -/

private lemma zsmul_ne_zero_of_not_isOfFinAddOrder {G : Type*} [AddCommGroup G]
    {x : G} (hx : ¬ IsOfFinAddOrder x) {k : ℤ} (hk : k ≠ 0) : k • x ≠ 0 := by
  intro h; apply hx; rw [isOfFinAddOrder_iff_nsmul_eq_zero]
  refine ⟨k.natAbs, Int.natAbs_pos.mpr hk, ?_⟩
  rcases Int.natAbs_eq k with hpos | hneg
  · have : (k.natAbs : ℤ) • x = 0 := by rwa [← hpos]
    simpa [natCast_zsmul] using this
  · have : -((k.natAbs : ℤ) • x) = 0 := by rw [← neg_zsmul, ← hneg]; exact h
    have : (k.natAbs : ℤ) • x = 0 := neg_eq_zero.mp this
    simpa [natCast_zsmul] using this

private lemma zsmul_add_three_torsion_ne_zero {G : Type*} [AddCommGroup G]
    {P T : G} (hP : ¬ IsOfFinAddOrder P) (h3T : (3 : ℤ) • T = 0) {k : ℤ} (hk : k ≠ 0) :
    k • P + T ≠ 0 := by
  intro h
  have h0 : (3 * k) • P = 0 := by
    calc (3 * k) • P = (3 : ℤ) • (k • P) := by rw [mul_zsmul]
      _ = (3 : ℤ) • (k • P) + (3 : ℤ) • T := by rw [h3T, add_zero]
      _ = (3 : ℤ) • (k • P + T) := (zsmul_add (k • P) T 3).symm
      _ = 0 := by rw [h, zsmul_zero]
  exact zsmul_ne_zero_of_not_isOfFinAddOrder hP (by omega) h0

private lemma xCoord_add_three_torsion_ne {W : WeierstrassCurve ℚ} {P T₁ T₂ : W.toAffine.Point}
    (hP : ¬ IsOfFinAddOrder P) (h3T₁ : (3 : ℤ) • T₁ = 0) (h3T₂ : (3 : ℤ) • T₂ = 0)
    (hTne : T₁ ≠ T₂) {k : ℤ} (hk : k ≠ 0) :
    (k • P + T₁).xCoord ≠ (k • P + T₂).xCoord := by
  intro hx
  have h1 := zsmul_add_three_torsion_ne_zero hP h3T₁ hk
  have h2 := zsmul_add_three_torsion_ne_zero hP h3T₂ hk
  rcases WeierstrassCurve.Affine.Point.eq_or_eq_neg_of_xCoord_eq h1 h2 hx with heq | heq
  · exact hTne (add_left_cancel heq)
  · have hsum : (2 * k) • P + (T₁ + T₂) = 0 := by
      have h0 : (k • P + T₁) + (k • P + T₂) = 0 := add_eq_zero_iff_eq_neg.mpr heq
      rw [mul_zsmul, two_zsmul]; abel_nf at h0 ⊢; exact h0
    have h3T : (3 : ℤ) • (T₁ + T₂) = 0 := by rw [zsmul_add, h3T₁, h3T₂, add_zero]
    exact zsmul_add_three_torsion_ne_zero hP h3T (by omega) hsum

private lemma isSquare_div_mul_add_one {a b c : ℚ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    {X Y : (inducedCurve a b c).toAffine.Point} (hX : X ≠ 0) (hY : Y ≠ 0) (hXY : X + Y ≠ 0)
    (hYx : Y.xCoord = 1) :
    IsSquare (X.xCoord / (a * b * c) * ((X + Y).xCoord / (a * b * c)) + 1) := by
  have h := isSquare_xCoord_mul_add_sq (inducedCurve_a₁ a b c) (inducedCurve_a₃ a b c)
    (inducedCurve_a₆ a b c) hX hY hXY
  rw [hYx] at h
  rcases h with ⟨w, hw⟩
  refine ⟨w / (a * b * c), ?_⟩
  field_simp [ha, hb, hc]
  linarith

/-- Given a rational Diophantine triple `{a, b, c}` with `orderThreePoly a b c = 0` and `pointP`
of infinite order, every integer `n` for which the three x-coordinates divided by `a * b * c` avoid
`{0, a, b, c}` yields a rational Diophantine sextuple extending `{a, b, c}`. -/
theorem dkms_sextuple_of_infiniteOrder {a b c r s t : ℚ}
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hr : a * b + 1 = r ^ 2) (hs : a * c + 1 = s ^ 2) (ht : b * c + 1 = t ^ 2)
    (hS : orderThreePoly a b c = 0)
    (hP : ¬ IsOfFinAddOrder (pointP ha hb hc hab hac hbc))
    (n : ℤ)
    (hd₁ : ((2 * n + 1) • pointP ha hb hc hab hac hbc).xCoord / (a * b * c) ∉
      ({0, a, b, c} : Finset ℚ))
    (hd₂ : ((2 * n + 1) • pointP ha hb hc hab hac hbc +
      pointS ha hb hc hab hac hbc hr hs ht).xCoord / (a * b * c) ∉
      ({0, a, b, c} : Finset ℚ))
    (hd₃ : ((2 * n + 1) • pointP ha hb hc hab hac hbc -
      pointS ha hb hc hab hac hbc hr hs ht).xCoord / (a * b * c) ∉
      ({0, a, b, c} : Finset ℚ)) :
    let Q := (2 * n + 1) • pointP ha hb hc hab hac hbc
    let S := pointS ha hb hc hab hac hbc hr hs ht
    IsRatDiophantineTuple
      ({a, b, c, Q.xCoord / (a * b * c), (Q + S).xCoord / (a * b * c),
        (Q - S).xCoord / (a * b * c)} : Finset ℚ) 6 := by
  classical
  dsimp only
  set P := pointP ha hb hc hab hac hbc
  set R := pointR ha hb hc hab hac hbc hr hs ht
  set S := pointS ha hb hc hab hac hbc hr hs ht
  set Q := (2 * n + 1) • P
  set d₁ := Q.xCoord / (a * b * c)
  set d₂ := (Q + S).xCoord / (a * b * c)
  set d₃ := (Q - S).xCoord / (a * b * c)
  have habc : a * b * c ≠ 0 := mul_ne_zero (mul_ne_zero ha hb) hc
  have hS0 : S ≠ 0 := pointS_ne_zero ha hb hc hab hac hbc hr hs ht
  have h2R : 2 • R = S := two_smul_pointR ha hb hc hab hac hbc hr hs ht
  have h3Sn : (3 : ℕ) • S = 0 :=
    (three_smul_pointS_eq_zero_iff ha hb hc hab hac hbc hr hs ht).mpr hS
  have h3S : (3 : ℤ) • S = 0 := by rwa [← natCast_zsmul] at h3Sn
  have h3negS : (3 : ℤ) • (-S) = 0 := by rw [zsmul_neg, h3S, neg_zero]
  have h2n1 : 2 * n + 1 ≠ 0 := by omega
  have hQ0 : Q ≠ 0 := zsmul_ne_zero_of_not_isOfFinAddOrder hP h2n1
  have hQS0 : Q + S ≠ 0 := zsmul_add_three_torsion_ne_zero hP h3S h2n1
  have hQmS0 : Q - S ≠ 0 := by
    rw [sub_eq_add_neg]; exact zsmul_add_three_torsion_ne_zero hP h3negS h2n1
  have hSneNeg : S ≠ -S := by
    intro h
    have h2S : (2 : ℕ) • S = 0 := by rw [two_nsmul]; exact add_eq_zero_iff_eq_neg.mpr h
    have h3' : (3 : ℕ) • S = (2 : ℕ) • S + S := succ_nsmul S 2
    rw [h2S, zero_add] at h3'; exact hS0 (h3'.symm.trans h3Sn)
  have hd₁₂ : d₁ ≠ d₂ := fun h ↦
    xCoord_add_three_torsion_ne hP (zsmul_zero 3) h3S hS0.symm h2n1
      (by simpa [Q] using (div_left_inj₀ habc).mp h)
  have hd₁₃ : d₁ ≠ d₃ := fun h ↦
    xCoord_add_three_torsion_ne hP (zsmul_zero 3) h3negS (neg_ne_zero.mpr hS0).symm h2n1
      (by simpa [Q, sub_eq_add_neg] using (div_left_inj₀ habc).mp h)
  have hd₂₃ : d₂ ≠ d₃ := fun h ↦
    xCoord_add_three_torsion_ne hP h3S h3negS hSneNeg h2n1
      (by simpa [Q, sub_eq_add_neg] using (div_left_inj₀ habc).mp h)
  have hQ_eq : Q = P + 2 • (n • P) := by
    have h2 : (2 : ℕ) • (n • P) = (2 * n) • P := by rw [← natCast_zsmul, ← mul_zsmul]; rfl
    rw [h2]; dsimp [Q]; rw [add_zsmul, one_zsmul, add_comm]
  have hQS_eq : Q + S = P + 2 • (n • P + R) := by rw [nsmul_add, h2R, ← add_assoc, ← hQ_eq]
  have hQmS_eq : Q - S = P + 2 • (n • P - R) := by rw [nsmul_sub, h2R, ← add_sub_assoc, ← hQ_eq]
  have h2desc :
      ∀ {M : (inducedCurve a b c).toAffine.Point} (N : (inducedCurve a b c).toAffine.Point),
      M = P + 2 • N → M ≠ 0 →
      IsSquare (a * (M.xCoord / (a * b * c)) + 1) ∧
      IsSquare (b * (M.xCoord / (a * b * c)) + 1) ∧
      IsSquare (c * (M.xCoord / (a * b * c)) + 1) := by
    intro M N hMN hM0
    have h := isSquare_mul_add_one_of_two_smul ha hb hc hab hac hbc N (hMN ▸ hM0)
    dsimp only at h
    have h' : (pointP ha hb hc hab hac hbc + 2 • N).xCoord / (a * b * c) =
        M.xCoord / (a * b * c) := by rw [hMN]
    rwa [h'] at h
  have hsq1 := h2desc (n • P) hQ_eq hQ0
  have hsq2 := h2desc (n • P + R) hQS_eq hQS0
  have hsq3 := h2desc (n • P - R) hQmS_eq hQmS0
  have hd₁₂_sq : IsSquare (d₁ * d₂ + 1) :=
    isSquare_div_mul_add_one ha hb hc hQ0 hS0 hQS0 (xCoord_pointS ha hb hc hab hac hbc hr hs ht)
  have hd₁₃_sq : IsSquare (d₁ * d₃ + 1) := by
    have h := isSquare_div_mul_add_one ha hb hc hQ0 (neg_ne_zero.mpr hS0)
      (by simpa [sub_eq_add_neg] using hQmS0)
      (by rw [WeierstrassCurve.Affine.Point.xCoord_neg, xCoord_pointS])
    simpa [d₁, d₃, sub_eq_add_neg] using h
  have hd₂₃_sq : IsSquare (d₂ * d₃ + 1) := by
    have hsum : (Q + S) + S = Q - S := by
      have h2S : S + S = -S := by
        rw [succ_nsmul, two_nsmul, add_eq_zero_iff_eq_neg] at h3Sn; exact h3Sn
      rw [add_assoc, h2S, ← sub_eq_add_neg]
    have h := isSquare_div_mul_add_one ha hb hc hQS0 hS0 (hsum.symm ▸ hQmS0)
      (xCoord_pointS ha hb hc hab hac hbc hr hs ht)
    rwa [hsum] at h
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hd₁ hd₂ hd₃
  obtain ⟨hd₁0, hd₁a, hd₁b, hd₁c⟩ := hd₁
  obtain ⟨hd₂0, hd₂a, hd₂b, hd₂c⟩ := hd₂
  obtain ⟨hd₃0, hd₃a, hd₃b, hd₃c⟩ := hd₃
  rw [isRatDiophantineTuple_iff, isRatDiophantineSet_iff]
  refine ⟨?_, ?_, ?_⟩
  · repeat rw [Finset.card_insert_of_notMem]
    · simp
    · simpa only [Finset.mem_singleton] using hd₂₃
    · simp [hd₁₂, hd₁₃]
    · simp [Ne.symm hd₁c, Ne.symm hd₂c, Ne.symm hd₃c]
    · simp [hbc, Ne.symm hd₁b, Ne.symm hd₂b, Ne.symm hd₃b]
    · simp [hab, hac, Ne.symm hd₁a, Ne.symm hd₂a, Ne.symm hd₃a]
  · intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
  · intro x hx y hy hxy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
    have hab_sq : IsSquare (a * b + 1) := ⟨r, by rw [hr]; ring⟩
    have hac_sq : IsSquare (a * c + 1) := ⟨s, by rw [hs]; ring⟩
    have hbc_sq : IsSquare (b * c + 1) := ⟨t, by rw [ht]; ring⟩
    have hsym : ∀ {u v : ℚ}, IsSquare (u * v + 1) → IsSquare (v * u + 1) := fun h ↦ by
      rwa [mul_comm]
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;>
      rcases hy with rfl | rfl | rfl | rfl | rfl | rfl <;>
      first
      | exact absurd rfl hxy | exact hab_sq | exact hsym hab_sq
      | exact hac_sq | exact hsym hac_sq | exact hbc_sq | exact hsym hbc_sq
      | exact hsq1.1 | exact hsym hsq1.1 | exact hsq1.2.1 | exact hsym hsq1.2.1
      | exact hsq1.2.2 | exact hsym hsq1.2.2 | exact hsq2.1 | exact hsym hsq2.1
      | exact hsq2.2.1 | exact hsym hsq2.2.1 | exact hsq2.2.2 | exact hsym hsq2.2.2
      | exact hsq3.1 | exact hsym hsq3.1 | exact hsq3.2.1 | exact hsym hsq3.2.1
      | exact hsq3.2.2 | exact hsym hsq3.2.2 | exact hd₁₂_sq | exact hsym hd₁₂_sq
      | exact hd₁₃_sq | exact hsym hd₁₃_sq | exact hd₂₃_sq | exact hsym hd₂₃_sq

private lemma injective_xCoord_odd_smul_add {W : WeierstrassCurve ℚ} {P T : W.toAffine.Point}
    (hP : ¬ IsOfFinAddOrder P) (h3T : (3 : ℤ) • T = 0) {c : ℚ} (hc : c ≠ 0) :
    Function.Injective (fun n : ℕ ↦ ((2 * (n : ℤ) + 1) • P + T).xCoord / c) := by
  intro n m h
  have hx : ((2 * (n : ℤ) + 1) • P + T).xCoord = ((2 * (m : ℤ) + 1) • P + T).xCoord :=
    (div_left_inj₀ hc).mp h
  have hn0 := zsmul_add_three_torsion_ne_zero hP h3T (k := 2 * (n : ℤ) + 1) (by omega)
  have hm0 := zsmul_add_three_torsion_ne_zero hP h3T (k := 2 * (m : ℤ) + 1) (by omega)
  rcases WeierstrassCurve.Affine.Point.eq_or_eq_neg_of_xCoord_eq hn0 hm0 hx with heq | heq
  · have hsub : ((2 * (n : ℤ) + 1) - (2 * (m : ℤ) + 1)) • P = 0 := by
      rw [sub_zsmul, ← sub_eq_add_neg, sub_eq_zero]; exact add_right_cancel heq
    by_contra hnm
    exact zsmul_ne_zero_of_not_isOfFinAddOrder hP (by omega) hsub
  · have hsum : ((2 * (n : ℤ) + 1) + (2 * (m : ℤ) + 1)) • P + (2 : ℤ) • T = 0 := by
      have h1 : ((2 * (n : ℤ) + 1) • P + T) + ((2 * (m : ℤ) + 1) • P + T) = 0 :=
        add_eq_zero_iff_eq_neg.mpr heq
      rw [add_zsmul, two_zsmul]; abel_nf at h1 ⊢; exact h1
    have h3 : (3 * ((2 * (n : ℤ) + 1) + (2 * (m : ℤ) + 1))) • P = 0 := by
      have hcomm : (3 : ℤ) • ((2 : ℤ) • T) = (2 : ℤ) • ((3 : ℤ) • T) := by
        rw [← mul_zsmul, mul_comm, mul_zsmul]
      calc (3 * ((2 * (n : ℤ) + 1) + (2 * (m : ℤ) + 1))) • P
          = (3 : ℤ) • (((2 * (n : ℤ) + 1) + (2 * (m : ℤ) + 1)) • P) := by rw [mul_zsmul]
        _ = (3 : ℤ) • (((2 * (n : ℤ) + 1) + (2 * (m : ℤ) + 1)) • P) +
              (2 : ℤ) • ((3 : ℤ) • T) := by rw [h3T, zsmul_zero, add_zero]
        _ = (3 : ℤ) • (((2 * (n : ℤ) + 1) + (2 * (m : ℤ) + 1)) • P + (2 : ℤ) • T) := by
              rw [zsmul_add, hcomm]
        _ = 0 := by rw [hsum, zsmul_zero]
    exact absurd h3 (zsmul_ne_zero_of_not_isOfFinAddOrder hP (by omega))

/-- If `{a, b, c}` is a rational Diophantine triple with `orderThreePoly a b c = 0` and `pointP`
has infinite order on $E_{a,b,c}$, then `{a, b, c}` extends to infinitely many rational Diophantine
sextuples. -/
theorem infinite_sextuple_extensions_of_infiniteOrder {a b c r s t : ℚ}
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hr : a * b + 1 = r ^ 2) (hs : a * c + 1 = s ^ 2) (ht : b * c + 1 = t ^ 2)
    (hS : orderThreePoly a b c = 0)
    (hP : ¬ IsOfFinAddOrder (pointP ha hb hc hab hac hbc)) :
    {T : Finset ℚ | ({a, b, c} : Finset ℚ) ⊆ T ∧ IsRatDiophantineTuple T 6}.Infinite := by
  classical
  set P := pointP ha hb hc hab hac hbc
  set S := pointS ha hb hc hab hac hbc hr hs ht
  have habc : a * b * c ≠ 0 := mul_ne_zero (mul_ne_zero ha hb) hc
  have h3S : (3 : ℤ) • S = 0 := by
    have h : (3 : ℕ) • S = 0 :=
      (three_smul_pointS_eq_zero_iff ha hb hc hab hac hbc hr hs ht).mpr hS
    rwa [← natCast_zsmul] at h
  let d₁ : ℕ → ℚ := fun n ↦ ((2 * (n : ℤ) + 1) • P).xCoord / (a * b * c)
  let d₂ : ℕ → ℚ := fun n ↦ ((2 * (n : ℤ) + 1) • P + S).xCoord / (a * b * c)
  let d₃ : ℕ → ℚ := fun n ↦ ((2 * (n : ℤ) + 1) • P - S).xCoord / (a * b * c)
  have hd₁_inj : Function.Injective d₁ := by
    simpa [d₁] using injective_xCoord_odd_smul_add hP (T := 0) (zsmul_zero 3) habc
  have hd₂_inj : Function.Injective d₂ := injective_xCoord_odd_smul_add hP h3S habc
  have hd₃_inj : Function.Injective d₃ := by
    have h3neg : (3 : ℤ) • (-S) = 0 := by rw [zsmul_neg, h3S, neg_zero]
    simpa [d₃, sub_eq_add_neg] using injective_xCoord_odd_smul_add hP h3neg habc
  let bad : Set ℕ :=
    d₁ ⁻¹' ({0, a, b, c} : Finset ℚ) ∪ d₂ ⁻¹' ({0, a, b, c} : Finset ℚ) ∪
      d₃ ⁻¹' ({0, a, b, c} : Finset ℚ)
  have hbad_fin : bad.Finite := by
    have hfin : (({0, a, b, c} : Finset ℚ) : Set ℚ).Finite := Finset.finite_toSet _
    exact ((hfin.preimage hd₁_inj.injOn).union (hfin.preimage hd₂_inj.injOn)).union
      (hfin.preimage hd₃_inj.injOn)
  intro hXfin
  have hUfin : (⋃ T ∈ {T : Finset ℚ | ({a, b, c} : Finset ℚ) ⊆ T ∧
      IsRatDiophantineTuple T 6}, (T : Set ℚ)).Finite :=
    hXfin.biUnion fun T _ ↦ T.finite_toSet
  have hsub : d₂ '' (badᶜ : Set ℕ) ⊆
      ⋃ T ∈ {T : Finset ℚ | ({a, b, c} : Finset ℚ) ⊆ T ∧ IsRatDiophantineTuple T 6},
        (T : Set ℚ) := by
    rintro x ⟨n, hn, rfl⟩
    simp only [Set.mem_compl_iff, bad, Set.mem_union, Set.mem_preimage, Finset.mem_coe,
      not_or] at hn
    obtain ⟨⟨hn1, hn2⟩, hn3⟩ := hn
    set T : Finset ℚ := {a, b, c, d₁ n, d₂ n, d₃ n}
    have hT_tup := dkms_sextuple_of_infiniteOrder ha hb hc hab hac hbc hr hs ht hS hP
      (n : ℤ) hn1 hn2 hn3
    have hT_sub : ({a, b, c} : Finset ℚ) ⊆ T := by
      intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl <;> simp [T]
    exact Set.mem_biUnion ⟨hT_sub, hT_tup⟩ (by simp [T])
  exact (hbad_fin.infinite_compl.image hd₂_inj.injOn) (hUfin.subset hsub)

/-! ### Infinite-order criterion for `pointP` via Mazur's torsion theorem -/

/-- The $x$-coordinate of `2 • pointP` on $E_{a,b,c}$ equals
$(a^2 + b^2 + c^2 - 2ab - 2ac - 2bc) / 4$. -/
theorem xCoord_two_smul_pointP {a b c : ℚ}
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    (2 • pointP ha hb hc hab hac hbc).xCoord =
      (a ^ 2 + b ^ 2 + c ^ 2 - 2 * a * b - 2 * a * c - 2 * b * c) / 4 := by
  have habc : a * b * c ≠ 0 := mul_ne_zero (mul_ne_zero ha hb) hc
  have hyne : a * b * c ≠ (inducedCurve a b c).toAffine.negY 0 (a * b * c) := by
    rw [inducedCurve_negY]; intro h; exact habc (by linarith)
  rw [two_nsmul, pointP_def, WeierstrassCurve.Affine.Point.add_self_of_Y_ne hyne,
    WeierstrassCurve.Affine.Point.xCoord_some]
  have heqP : (inducedCurve a b c).toAffine.Equation 0 (a * b * c) := by
    rw [inducedCurve_equation_iff]; ring
  rw [WeierstrassCurve.Affine.addX_self_of_Y_ne heqP hyne]
  simp only [WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈,
    inducedCurve_toAffine_a₁, inducedCurve_toAffine_a₂, inducedCurve_toAffine_a₃,
    inducedCurve_toAffine_a₄, inducedCurve_toAffine_a₆]
  field_simp [habc]; ring

private lemma two_smul_eq_zero_or_pm_of_isMazurTorsionGroup {G : Type*} [AddCommGroup G]
    (hM : PaperLib.AlgebraicGeometry.AbelianVariety.IsMazurTorsionGroup G)
    {t₁ t₂ t₃ s : G} (ht₁0 : t₁ ≠ 0) (ht₂0 : t₂ ≠ 0) (ht₃0 : t₃ ≠ 0)
    (ht₁₂ : t₁ ≠ t₂) (ht₁₃ : t₁ ≠ t₃) (ht₂₃ : t₂ ≠ t₃)
    (h2t₁ : 2 • t₁ = 0) (h2t₂ : 2 • t₂ = 0) (h2t₃ : 2 • t₃ = 0)
    (hs0 : s ≠ 0) (h3s : 3 • s = 0) (p : G) :
    2 • p = 0 ∨ 2 • p = s ∨ 2 • p = -s := by
  rw [PaperLib.AlgebraicGeometry.AbelianVariety.isMazurTorsionGroup_iff] at hM
  rcases hM with ⟨n, hn, ⟨e⟩⟩ | ⟨m, hm, ⟨e⟩⟩
  · exfalso
    have h4le : ∀ {k : ℕ} [NeZero k] (f : G ≃+ ZMod k),
        4 ≤ (Finset.univ.filter (fun x : ZMod k ↦ 2 • x = 0)).card := by
      intro k _ f
      have hf0 : ∀ g : G, g ≠ 0 → f g ≠ 0 := fun g hg h ↦
        hg (f.injective (h.trans (map_zero f).symm))
      have hsub : ({0, f t₁, f t₂, f t₃} : Finset (ZMod k)) ⊆
          Finset.univ.filter (fun x : ZMod k ↦ 2 • x = 0) := by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rcases hx with rfl | rfl | rfl | rfl
        · simp
        · rw [← map_nsmul, h2t₁, map_zero]
        · rw [← map_nsmul, h2t₂, map_zero]
        · rw [← map_nsmul, h2t₃, map_zero]
      have hcard4 : ({0, f t₁, f t₂, f t₃} : Finset (ZMod k)).card = 4 := by
        repeat rw [Finset.card_insert_of_notMem]
        · simp
        · simp [f.injective.ne ht₂₃]
        · simp [f.injective.ne ht₁₂, f.injective.ne ht₁₃]
        · simp [(hf0 t₁ ht₁0).symm, (hf0 t₂ ht₂0).symm, (hf0 t₃ ht₃0).symm]
      exact hcard4 ▸ Finset.card_le_card hsub
    rw [PaperLib.AlgebraicGeometry.AbelianVariety.mem_mazurCyclicOrders] at hn
    rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact absurd (h4le e) (by decide)
  · rw [PaperLib.AlgebraicGeometry.AbelianVariety.mem_mazurBicyclicHalves] at hm
    have hes0 : e s ≠ 0 := fun h ↦ hs0 (e.injective (h.trans (map_zero e).symm))
    have h3es : 3 • e s = 0 := by rw [← map_nsmul, h3s, map_zero]
    have hm3 : m = 3 := by
      rcases hm with rfl | rfl | rfl | rfl
      · exact absurd h3es ((by decide : ∀ y : ZMod 2 × ZMod 2, y ≠ 0 → 3 • y ≠ 0) (e s) hes0)
      · exact absurd h3es ((by decide : ∀ y : ZMod 2 × ZMod 4, y ≠ 0 → 3 • y ≠ 0) (e s) hes0)
      · rfl
      · exact absurd h3es ((by decide : ∀ y : ZMod 2 × ZMod 8, y ≠ 0 → 3 • y ≠ 0) (e s) hes0)
    subst hm3
    have hdec : ∀ x y : ZMod 2 × ZMod 6, y ≠ 0 → 3 • y = 0 →
        2 • x = 0 ∨ 2 • x = y ∨ 2 • x = -y := by decide
    rcases hdec (e p) (e s) hes0 h3es with h0 | hpos | hneg
    · exact Or.inl (e.injective (by rw [map_nsmul, h0, map_zero]))
    · exact Or.inr (Or.inl (e.injective (by rw [map_nsmul, hpos])))
    · exact Or.inr (Or.inr (e.injective (by rw [map_nsmul, map_neg, hneg])))

/-- If `{a, b, c}` is a rational Diophantine triple with `orderThreePoly a b c = 0` and
`r4 a b c 0 ≠ 0`, then `pointP` has infinite order on $E_{a,b,c}$. -/
theorem not_isOfFinAddOrder_pointP_of_r4_ne_zero {a b c r s t : ℚ}
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hr : a * b + 1 = r ^ 2) (hs : a * c + 1 = s ^ 2) (ht : b * c + 1 = t ^ 2)
    (hS : orderThreePoly a b c = 0) (hr4 : r4 a b c 0 ≠ 0) :
    ¬ IsOfFinAddOrder (pointP ha hb hc hab hac hbc) := by
  intro hP
  have _ : (inducedCurve a b c).IsElliptic := inducedCurve_isElliptic ha hb hc hab hac hbc
  have hMazur := PaperLib.AlgebraicGeometry.AbelianVariety.mazur_torsion (inducedCurve a b c)
  set G := AddCommGroup.torsion (inducedCurve a b c).toAffine.Point
  have h3S : 3 • pointS ha hb hc hab hac hbc hr hs ht = 0 :=
    (three_smul_pointS_eq_zero_iff ha hb hc hab hac hbc hr hs ht).mpr hS
  let t₁ : G := ⟨pointT1 ha hb hc hab hac hbc,
    isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨2, by norm_num, two_smul_pointT1 ha hb hc hab hac hbc⟩⟩
  let t₂ : G := ⟨pointT2 ha hb hc hab hac hbc,
    isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨2, by norm_num, two_smul_pointT2 ha hb hc hab hac hbc⟩⟩
  let t₃ : G := ⟨pointT3 ha hb hc hab hac hbc,
    isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨2, by norm_num, two_smul_pointT3 ha hb hc hab hac hbc⟩⟩
  let s_pt : G := ⟨pointS ha hb hc hab hac hbc hr hs ht,
    isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨3, by norm_num, h3S⟩⟩
  let p_pt : G := ⟨pointP ha hb hc hab hac hbc, hP⟩
  have hcases := two_smul_eq_zero_or_pm_of_isMazurTorsionGroup hMazur
    (t₁ := t₁) (t₂ := t₂) (t₃ := t₃) (s := s_pt)
    (fun h ↦ pointT1_ne_zero ha hb hc hab hac hbc (congrArg Subtype.val h))
    (fun h ↦ pointT2_ne_zero ha hb hc hab hac hbc (congrArg Subtype.val h))
    (fun h ↦ pointT3_ne_zero ha hb hc hab hac hbc (congrArg Subtype.val h))
    (fun h ↦ pointT1_ne_pointT2 ha hb hc hab hac hbc (congrArg Subtype.val h))
    (fun h ↦ pointT1_ne_pointT3 ha hb hc hab hac hbc (congrArg Subtype.val h))
    (fun h ↦ pointT2_ne_pointT3 ha hb hc hab hac hbc (congrArg Subtype.val h))
    (Subtype.ext (two_smul_pointT1 ha hb hc hab hac hbc))
    (Subtype.ext (two_smul_pointT2 ha hb hc hab hac hbc))
    (Subtype.ext (two_smul_pointT3 ha hb hc hab hac hbc))
    (fun h ↦ pointS_ne_zero ha hb hc hab hac hbc hr hs ht (congrArg Subtype.val h))
    (Subtype.ext h3S) p_pt
  have h2P_ne : 2 • pointP ha hb hc hab hac hbc ≠ 0 := by
    have habc : a * b * c ≠ 0 := mul_ne_zero (mul_ne_zero ha hb) hc
    have hyne : a * b * c ≠ (inducedCurve a b c).toAffine.negY 0 (a * b * c) := by
      rw [inducedCurve_negY]; intro h; exact habc (by linarith)
    rw [two_nsmul, pointP_def, WeierstrassCurve.Affine.Point.add_self_of_Y_ne hyne]
    exact WeierstrassCurve.Affine.Point.some_ne_zero _
  have hx_eq : (2 • pointP ha hb hc hab hac hbc).xCoord = 1 := by
    rcases hcases with h0 | hpos | hneg
    · exact absurd (congrArg Subtype.val h0) h2P_ne
    · rw [show 2 • pointP ha hb hc hab hac hbc = pointS ha hb hc hab hac hbc hr hs ht from
        congrArg Subtype.val hpos, xCoord_pointS]
    · rw [show 2 • pointP ha hb hc hab hac hbc = -pointS ha hb hc hab hac hbc hr hs ht from
        congrArg Subtype.val hneg, WeierstrassCurve.Affine.Point.xCoord_neg, xCoord_pointS]
  rw [xCoord_two_smul_pointP ha hb hc hab hac hbc] at hx_eq
  apply hr4; rw [r4_def]; linarith

end Papers.arxiv_2403_17959

end
