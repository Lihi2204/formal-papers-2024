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

public import PaperLib.NumberTheory.Diophantine.DiophantineTuple.QuadrupleGap
public import Mathlib.Algebra.Group.Even
public import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
public import Mathlib.AlgebraicGeometry.EllipticCurve.Weierstrass
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Rat.Defs
public import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.Basic

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Core Definitions for Rational Diophantine Sextuples with a Strong Pair

This file defines rational Diophantine $m$-tuples, strong elements and strong pairs, regular
quadruples and quintuples, the curve $C : p(u, v) = 0$, the birationally equivalent elliptic curve
$E : y^2 + xy + y = x^3 - 33x + 68$, the three parametric families $\mathcal{F}_1, \mathcal{F}_2,
\mathcal{F}_3$, and the induced elliptic curve $E_{a,b,c}$ together with its canonical rational
points $P, T_1, T_2, T_3, S, R, A, B, W_1, W_2$.

## Main declarations
- `IsRatDiophantineSet`, `IsRatDiophantineTuple`: rational Diophantine sets and $m$-tuples
  (specializing `Finset.IsNonzeroDiophantineSet` and `Finset.IsNonzeroDiophantineTuple` at shift
  `1`).
- `IsStrongElement`, `IsStrongRatDiophantinePair`, `IsStrongRatDiophantineTuple`: strong elements,
  pairs, and $m$-tuples.
- `orderThreePoly`, `IsSpecialTriple`: the polynomial $S(a, b, c)$ and special triples.
- `r4`, `r5`, `IsRegularQuadruple`, `IsRegularQuintuple`: regularity polynomials (`r4` specializing
  `diophantineRegQuadPoly` at shift `1`) and predicates.
- `curvePoly`, `curvePolyS1`, `tPoly`: defining polynomials of $C$, $s_1 = 0$, and $t(u, v)$.
- `baseEllipticCurve`, `baseEllipticCurveInt`: the curve $E : y^2 + xy + y = x^3 - 33x + 68$.
- `familyF1`, `familyF2`, `familyF3` and denominator-nonvanishing guards `familyF1Defined`,
  `familyF2Defined`, `familyF3Defined`.
- `inducedCurve`, `pointP`, `pointT1`, `pointT2`, `pointT3`, `pointS`, `pointR`, `pointA`,
  `pointB`, `pointW1`, `pointW2`: the induced elliptic curve $E_{a,b,c}$ and its rational points.

## Source correspondence
- Definitions in Section 1 (`main.tex:67-149`), Section 2 (`main.tex:166-190`), Section 3
  (`main.tex:209-214`), Section 4 (`main.tex:246-271`), and Section 6 (`main.tex:337`) of
  `arXiv:2403.17959v1`.

## Formalization Notes
- In Section 2 (`main.tex:177`), the half-point $R$ with $2R = S$ is printed as
  $[rs + rt + st, (r + s)(r + t)(s + t)]$, omitting $+ 1$ from the $x$-coordinate; `pointR` uses
  the corrected coordinate $x(R) = rs + rt + st + 1$ (see `README.md#formalization-notes`).
-/

public section

namespace Papers.arxiv_2403_17959

open WeierstrassCurve

/-! ### Rational Diophantine $m$-tuples and strong pairs -/

/-- A finite set of nonzero rational numbers such that `x * y + 1` is a rational square for all
distinct `x, y ∈ S`. -/
abbrev IsRatDiophantineSet (S : Finset ℚ) : Prop :=
  PaperLib.Finset.IsNonzeroDiophantineSet S (1 : ℚ)

theorem isRatDiophantineSet_iff (S : Finset ℚ) :
    IsRatDiophantineSet S ↔
      (∀ x ∈ S, x ≠ 0) ∧ ∀ x ∈ S, ∀ y ∈ S, x ≠ y → IsSquare (x * y + 1) := by
  simp only [IsRatDiophantineSet, PaperLib.Finset.isNonzeroDiophantineSet_iff, Set.Pairwise,
    Finset.mem_coe]

/-- A rational Diophantine $m$-tuple is a finite set of `m` distinct nonzero rational numbers
forming a rational Diophantine set. -/
abbrev IsRatDiophantineTuple (S : Finset ℚ) (m : ℕ) : Prop :=
  PaperLib.Finset.IsNonzeroDiophantineTuple S (1 : ℚ) m

theorem isRatDiophantineTuple_iff (S : Finset ℚ) (m : ℕ) :
    IsRatDiophantineTuple S m ↔ S.card = m ∧ IsRatDiophantineSet S := by
  rw [IsRatDiophantineTuple, PaperLib.Finset.isNonzeroDiophantineTuple_iff, and_comm]

/-- A rational number `a` is strong if `a ^ 2 + 1` is a rational square. -/
def IsStrongElement (a : ℚ) : Prop :=
  IsSquare (a ^ 2 + 1)

@[simp]
theorem isStrongElement_iff (a : ℚ) : IsStrongElement a ↔ IsSquare (a ^ 2 + 1) := by
  rfl

/-- A pair `{a, b}` of rational numbers is a strong Diophantine pair if it is a rational
Diophantine pair and both `a ^ 2 + 1` and `b ^ 2 + 1` are rational squares. -/
def IsStrongRatDiophantinePair (a b : ℚ) : Prop :=
  a ≠ 0 ∧ b ≠ 0 ∧ a ≠ b ∧ IsSquare (a * b + 1) ∧ IsStrongElement a ∧ IsStrongElement b

theorem isStrongRatDiophantinePair_iff (a b : ℚ) :
    IsStrongRatDiophantinePair a b ↔
      a ≠ 0 ∧ b ≠ 0 ∧ a ≠ b ∧ IsSquare (a * b + 1) ∧ IsStrongElement a ∧ IsStrongElement b := by
  rfl

/-- A rational Diophantine $m$-tuple is strong if every element is strong. -/
def IsStrongRatDiophantineTuple (S : Finset ℚ) (m : ℕ) : Prop :=
  IsRatDiophantineTuple S m ∧ ∀ x ∈ S, IsStrongElement x

theorem isStrongRatDiophantineTuple_iff (S : Finset ℚ) (m : ℕ) :
    IsStrongRatDiophantineTuple S m ↔ IsRatDiophantineTuple S m ∧ ∀ x ∈ S, IsStrongElement x := by
  rfl

/-- A rational Diophantine triple characterized by three elements `a, b, c`. -/
def IsRatDiophantineTriple (a b c : ℚ) : Prop :=
  a ≠ 0 ∧ b ≠ 0 ∧ c ≠ 0 ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
    IsSquare (a * b + 1) ∧ IsSquare (a * c + 1) ∧ IsSquare (b * c + 1)

theorem isRatDiophantineTriple_iff (a b c : ℚ) :
    IsRatDiophantineTriple a b c ↔
      a ≠ 0 ∧ b ≠ 0 ∧ c ≠ 0 ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
        IsSquare (a * b + 1) ∧ IsSquare (a * c + 1) ∧ IsSquare (b * c + 1) := by
  rfl

/-- Equivalence between `IsRatDiophantineTriple a b c` and `IsRatDiophantineTuple {a, b, c} 3`. -/
theorem isRatDiophantineTriple_iff_tuple (a b c : ℚ) :
    IsRatDiophantineTriple a b c ↔ IsRatDiophantineTuple ({a, b, c} : Finset ℚ) 3 :=
  PaperLib.Finset.isNonzeroDiophantineTuple_triple_iff.symm

/-- The polynomial $S(a, b, c)$ characterizing when $S = [1, rst]$ has order $3$ on $E_{a,b,c}$. -/
def orderThreePoly (a b c : ℚ) : ℚ :=
  3 + 4 * (a * b + a * c + b * c) + 6 * a * b * c * (a + b + c) -
    (a * b * c) ^ 2 * (-12 + a ^ 2 + b ^ 2 + c ^ 2 - 2 * a * b - 2 * a * c - 2 * b * c)

theorem orderThreePoly_def (a b c : ℚ) :
    orderThreePoly a b c =
      3 + 4 * (a * b + a * c + b * c) + 6 * a * b * c * (a + b + c) -
        (a * b * c) ^ 2 * (-12 + a ^ 2 + b ^ 2 + c ^ 2 - 2 * a * b - 2 * a * c - 2 * b * c) := by
  rfl

/-- Negating all three entries preserves `orderThreePoly`. -/
@[simp]
theorem orderThreePoly_neg (a b c : ℚ) :
    orderThreePoly (-a) (-b) (-c) = orderThreePoly a b c := by
  simp only [orderThreePoly_def]
  ring

/-- A rational Diophantine triple `{a, b, c}` is special if `{a, b}` is a strong pair and
`S(a, b, c) = 0`. -/
def IsSpecialTriple (a b c : ℚ) : Prop :=
  IsRatDiophantineTriple a b c ∧ IsStrongElement a ∧ IsStrongElement b ∧ orderThreePoly a b c = 0

theorem isSpecialTriple_iff (a b c : ℚ) :
    IsSpecialTriple a b c ↔
      IsRatDiophantineTriple a b c ∧ IsStrongElement a ∧ IsStrongElement b ∧
        orderThreePoly a b c = 0 := by
  rfl

/-! ### Regular quadruples and quintuples -/

/-- The regularity polynomial $r_4(a, b, c, d)$ for quadruples, specializing
`diophantineRegQuadPoly` at shift `1`. -/
abbrev r4 (a b c d : ℚ) : ℚ :=
  PaperLib.diophantineRegQuadPoly (1 : ℚ) a b c d

theorem r4_def (a b c d : ℚ) :
    r4 a b c d = (a + b - c - d) ^ 2 - 4 * (a * b + 1) * (c * d + 1) :=
  PaperLib.diophantineRegQuadPoly_one a b c d

/-- The regularity polynomial $r_5(a, b, c, d, e)$ for quintuples. -/
def r5 (a b c d e : ℚ) : ℚ :=
  (a * b * c * d * e + 2 * a * b * c + a + b + c - d - e) ^ 2 -
    4 * (a * b + 1) * (a * c + 1) * (b * c + 1) * (d * e + 1)

theorem r5_def (a b c d e : ℚ) :
    r5 a b c d e =
      (a * b * c * d * e + 2 * a * b * c + a + b + c - d - e) ^ 2 -
        4 * (a * b + 1) * (a * c + 1) * (b * c + 1) * (d * e + 1) := by
  rfl

/-- A quadruple `(a, b, c, d) ∈ ℚ⁴` is regular if `r₄(a, b, c, d) = 0`. -/
def IsRegularQuadruple (a b c d : ℚ) : Prop :=
  r4 a b c d = 0

@[simp]
theorem isRegularQuadruple_iff (a b c d : ℚ) :
    IsRegularQuadruple a b c d ↔ r4 a b c d = 0 := by
  rfl

/-- A quintuple `(a, b, c, d, e) ∈ ℚ⁵` is regular if `r₅(a, b, c, d, e) = 0`. -/
def IsRegularQuintuple (a b c d e : ℚ) : Prop :=
  r5 a b c d e = 0

@[simp]
theorem isRegularQuintuple_iff (a b c d e : ℚ) :
    IsRegularQuintuple a b c d e ↔ r5 a b c d e = 0 := by
  rfl

/-! ### The curve $C : p(u, v) = 0$, the elliptic curve $E$, and the three families -/

/-- The defining polynomial $p(u, v)$ of the affine curve $C$. -/
def curvePoly (u v : ℚ) : ℚ :=
  3 * u ^ 4 * v ^ 4 - 8 * u ^ 4 * v ^ 3 + 6 * u ^ 4 * v ^ 2 - u ^ 4
    - 8 * u ^ 3 * v ^ 4 + 4 * u ^ 3 * v ^ 3 - 8 * u ^ 3 * v ^ 2 + 12 * u ^ 3 * v
    + 6 * u ^ 2 * v ^ 4 - 8 * u ^ 2 * v ^ 3 + 4 * u ^ 2 * v ^ 2 + 8 * u ^ 2 * v + 6 * u ^ 2
    + 12 * u * v ^ 3 + 8 * u * v ^ 2 + 4 * u * v + 8 * u
    - v ^ 4 + 6 * v ^ 2 + 8 * v + 3

theorem curvePoly_def (u v : ℚ) :
    curvePoly u v =
      3 * u ^ 4 * v ^ 4 - 8 * u ^ 4 * v ^ 3 + 6 * u ^ 4 * v ^ 2 - u ^ 4
        - 8 * u ^ 3 * v ^ 4 + 4 * u ^ 3 * v ^ 3 - 8 * u ^ 3 * v ^ 2 + 12 * u ^ 3 * v
        + 6 * u ^ 2 * v ^ 4 - 8 * u ^ 2 * v ^ 3 + 4 * u ^ 2 * v ^ 2 + 8 * u ^ 2 * v + 6 * u ^ 2
        + 12 * u * v ^ 3 + 8 * u * v ^ 2 + 4 * u * v + 8 * u
        - v ^ 4 + 6 * v ^ 2 + 8 * v + 3 := by
  rfl

/-- The companion polynomial $s_1(u, v)$ from Section 4, isomorphic to $C$ via $(u, v) \mapsto
(1/u, -v)$. -/
def curvePolyS1 (u v : ℚ) : ℚ :=
  1 + 8 * v * u ^ 4 - 8 * u ^ 3 * v ^ 2 - 8 * v ^ 3 * u ^ 2 + 4 * v * u ^ 3 + 8 * u * v ^ 2
    - 8 * v ^ 3 + 8 * v * u ^ 2 + 8 * u * v ^ 4 + 12 * v ^ 3 * u ^ 3 + 4 * u * v ^ 3
    + 12 * u * v - 4 * u ^ 2 * v ^ 2 - 6 * u ^ 2 * v ^ 4 + u ^ 4 * v ^ 4
    - 6 * u ^ 4 * v ^ 2 - 6 * u ^ 2 - 6 * v ^ 2 - 3 * v ^ 4 - 3 * u ^ 4 - 8 * u ^ 3

theorem curvePolyS1_def (u v : ℚ) :
    curvePolyS1 u v =
      1 + 8 * v * u ^ 4 - 8 * u ^ 3 * v ^ 2 - 8 * v ^ 3 * u ^ 2 + 4 * v * u ^ 3 + 8 * u * v ^ 2
        - 8 * v ^ 3 + 8 * v * u ^ 2 + 8 * u * v ^ 4 + 12 * v ^ 3 * u ^ 3 + 4 * u * v ^ 3
        + 12 * u * v - 4 * u ^ 2 * v ^ 2 - 6 * u ^ 2 * v ^ 4 + u ^ 4 * v ^ 4
        - 6 * u ^ 4 * v ^ 2 - 6 * u ^ 2 - 6 * v ^ 2 - 3 * v ^ 4 - 3 * u ^ 4 - 8 * u ^ 3 := by
  rfl

/-- The polynomial $t(u, v)$, equal to the numerator times denominator of $ab + 1$ for
$\mathcal{F}_1(u, v)$. -/
def tPoly (u v : ℚ) : ℚ :=
  u ^ 4 * v ^ 4 - 2 * u ^ 4 * v ^ 2 + u ^ 4 + 4 * u ^ 3 * v ^ 3 - 4 * u ^ 3 * v
    - 2 * u ^ 2 * v ^ 4 + 4 * u ^ 2 * v ^ 2 - 2 * u ^ 2 - 4 * u * v ^ 3 + 4 * u * v
    + v ^ 4 - 2 * v ^ 2 + 1

theorem tPoly_def (u v : ℚ) :
    tPoly u v =
      u ^ 4 * v ^ 4 - 2 * u ^ 4 * v ^ 2 + u ^ 4 + 4 * u ^ 3 * v ^ 3 - 4 * u ^ 3 * v
        - 2 * u ^ 2 * v ^ 4 + 4 * u ^ 2 * v ^ 2 - 2 * u ^ 2 - 4 * u * v ^ 3 + 4 * u * v
        + v ^ 4 - 2 * v ^ 2 + 1 := by
  rfl

/-- Integral Weierstrass model of the elliptic curve $E : y^2 + xy + y = x^3 - 33x + 68$. -/
def baseEllipticCurveInt : WeierstrassCurve ℤ :=
  ⟨1, 0, 1, -33, 68⟩

theorem baseEllipticCurveInt_def :
    baseEllipticCurveInt = ⟨1, 0, 1, -33, 68⟩ := by
  rfl

/-- The rational elliptic curve $E : y^2 + xy + y = x^3 - 33x + 68$ birational to $C$. -/
def baseEllipticCurve : WeierstrassCurve ℚ :=
  baseEllipticCurveInt.baseChange ℚ

theorem baseEllipticCurve_def :
    baseEllipticCurve = baseEllipticCurveInt.baseChange ℚ := by
  rfl

@[simp] theorem baseEllipticCurve_a₁ : baseEllipticCurve.a₁ = 1 := by rfl
@[simp] theorem baseEllipticCurve_a₂ : baseEllipticCurve.a₂ = 0 := by rfl
@[simp] theorem baseEllipticCurve_a₃ : baseEllipticCurve.a₃ = 1 := by rfl
@[simp] theorem baseEllipticCurve_a₄ : baseEllipticCurve.a₄ = -33 := by rfl
@[simp] theorem baseEllipticCurve_a₆ : baseEllipticCurve.a₆ = 68 := by rfl

/-- The curve $E : y^2 + xy + y = x^3 - 33x + 68$ is elliptic ($\Delta \neq 0$). -/
instance instIsEllipticBaseEllipticCurve : baseEllipticCurve.IsElliptic := by
  refine ⟨isUnit_iff_ne_zero.mpr ?_⟩
  simp only [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈, baseEllipticCurve_a₁, baseEllipticCurve_a₂,
    baseEllipticCurve_a₃, baseEllipticCurve_a₄, baseEllipticCurve_a₆]
  norm_num

/-- The first parametric family $\mathcal{F}_1(u, v)$. -/
def familyF1 (u v : ℚ) : ℚ × ℚ × ℚ :=
  (2 * u / ((u - 1) * (u + 1)),
   2 * v / ((v - 1) * (v + 1)),
   2 * (v - 1) * (v + 1) * (u - 1) * (u + 1) / (-v + u * v - u - 1) ^ 2)

theorem familyF1_def (u v : ℚ) :
    familyF1 u v =
      (2 * u / ((u - 1) * (u + 1)),
       2 * v / ((v - 1) * (v + 1)),
       2 * (v - 1) * (v + 1) * (u - 1) * (u + 1) / (-v + u * v - u - 1) ^ 2) := by
  rfl

/-- Denominator-nonvanishing condition for $\mathcal{F}_1(u, v)$ to be defined. -/
def familyF1Defined (u v : ℚ) : Prop :=
  (u - 1) * (u + 1) ≠ 0 ∧ (v - 1) * (v + 1) ≠ 0 ∧ -v + u * v - u - 1 ≠ 0

theorem familyF1Defined_iff (u v : ℚ) :
    familyF1Defined u v ↔
      (u - 1) * (u + 1) ≠ 0 ∧ (v - 1) * (v + 1) ≠ 0 ∧ -v + u * v - u - 1 ≠ 0 := by
  rfl

/-- The second parametric family $\mathcal{F}_2(u, v)$. -/
def familyF2 (u v : ℚ) : ℚ × ℚ × ℚ :=
  (2 * u / ((u - 1) * (u + 1)),
   -(2 * (u - v) * (u * v + 1) / ((u * v + v + 1 - u) * (u * v - v + u + 1))),
   -(2 * (u * v - v + u + 1) * (u ^ 3 * v - u ^ 3 - v - 1) /
      ((u - 1) * (u + 1) * (u * v + v + 1 - u) ^ 2)))

theorem familyF2_def (u v : ℚ) :
    familyF2 u v =
      (2 * u / ((u - 1) * (u + 1)),
       -(2 * (u - v) * (u * v + 1) / ((u * v + v + 1 - u) * (u * v - v + u + 1))),
       -(2 * (u * v - v + u + 1) * (u ^ 3 * v - u ^ 3 - v - 1) /
          ((u - 1) * (u + 1) * (u * v + v + 1 - u) ^ 2))) := by
  rfl

/-- Denominator-nonvanishing condition for $\mathcal{F}_2(u, v)$ to be defined. -/
def familyF2Defined (u v : ℚ) : Prop :=
  (u - 1) * (u + 1) ≠ 0 ∧ u * v + v + 1 - u ≠ 0 ∧ u * v - v + u + 1 ≠ 0

theorem familyF2Defined_iff (u v : ℚ) :
    familyF2Defined u v ↔
      (u - 1) * (u + 1) ≠ 0 ∧ u * v + v + 1 - u ≠ 0 ∧ u * v - v + u + 1 ≠ 0 := by
  rfl

/-- The third parametric family $\mathcal{F}_3(u, v)$. -/
def familyF3 (u v : ℚ) : ℚ × ℚ × ℚ :=
  (-(2 * v / ((v - 1) * (v + 1))),
   -(2 * (u - v) * (u * v + 1) / ((u * v + v + 1 - u) * (u * v - v + u + 1))),
   2 * (u * v + v + 1 - u) * (v ^ 3 * u - v ^ 3 - u - 1) /
      ((u * v - v + u + 1) ^ 2 * (v + 1) * (v - 1)))

theorem familyF3_def (u v : ℚ) :
    familyF3 u v =
      (-(2 * v / ((v - 1) * (v + 1))),
       -(2 * (u - v) * (u * v + 1) / ((u * v + v + 1 - u) * (u * v - v + u + 1))),
       2 * (u * v + v + 1 - u) * (v ^ 3 * u - v ^ 3 - u - 1) /
          ((u * v - v + u + 1) ^ 2 * (v + 1) * (v - 1))) := by
  rfl

/-- Denominator-nonvanishing condition for $\mathcal{F}_3(u, v)$ to be defined. -/
def familyF3Defined (u v : ℚ) : Prop :=
  (v - 1) * (v + 1) ≠ 0 ∧ u * v + v + 1 - u ≠ 0 ∧ u * v - v + u + 1 ≠ 0

theorem familyF3Defined_iff (u v : ℚ) :
    familyF3Defined u v ↔
      (v - 1) * (v + 1) ≠ 0 ∧ u * v + v + 1 - u ≠ 0 ∧ u * v - v + u + 1 ≠ 0 := by
  rfl

/-- Condition that all three entries of a triple `(a, b, c)` are distinct and nonzero. -/
def TripleDistinctNonzero (T : ℚ × ℚ × ℚ) : Prop :=
  T.1 ≠ 0 ∧ T.2.1 ≠ 0 ∧ T.2.2 ≠ 0 ∧ T.1 ≠ T.2.1 ∧ T.1 ≠ T.2.2 ∧ T.2.1 ≠ T.2.2

theorem tripleDistinctNonzero_iff (a b c : ℚ) :
    TripleDistinctNonzero (a, b, c) ↔
      a ≠ 0 ∧ b ≠ 0 ∧ c ≠ 0 ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c := by
  rfl

/-! ### The induced elliptic curve $E_{a,b,c}$ and its canonical points -/

/-- The elliptic curve $E_{a,b,c} : y^2 = (x + ab)(x + ac)(x + bc)$ induced by a triple
`{a, b, c}`. -/
def inducedCurve (a b c : ℚ) : WeierstrassCurve ℚ :=
  ⟨0, a * b + a * c + b * c, 0, a * b * c * (a + b + c), (a * b * c) ^ 2⟩

theorem inducedCurve_def (a b c : ℚ) :
    inducedCurve a b c =
      ⟨0, a * b + a * c + b * c, 0, a * b * c * (a + b + c), (a * b * c) ^ 2⟩ := by
  rfl

@[simp] theorem inducedCurve_a₁ (a b c : ℚ) : (inducedCurve a b c).a₁ = 0 := by rfl
@[simp] theorem inducedCurve_a₂ (a b c : ℚ) :
    (inducedCurve a b c).a₂ = a * b + a * c + b * c := by rfl
@[simp] theorem inducedCurve_a₃ (a b c : ℚ) : (inducedCurve a b c).a₃ = 0 := by rfl
@[simp] theorem inducedCurve_a₄ (a b c : ℚ) :
    (inducedCurve a b c).a₄ = a * b * c * (a + b + c) := by rfl
@[simp] theorem inducedCurve_a₆ (a b c : ℚ) :
    (inducedCurve a b c).a₆ = (a * b * c) ^ 2 := by rfl

/-- The equation of `inducedCurve a b c` in factored form `y ^ 2 = (x + ab)(x + ac)(x + bc)`. -/
theorem inducedCurve_equation_iff (a b c x y : ℚ) :
    (inducedCurve a b c).toAffine.Equation x y ↔
      y ^ 2 = (x + a * b) * (x + a * c) * (x + b * c) := by
  rw [WeierstrassCurve.Affine.equation_iff]
  change y ^ 2 + (inducedCurve a b c).a₁ * x * y + (inducedCurve a b c).a₃ * y =
      x ^ 3 + (inducedCurve a b c).a₂ * x ^ 2 + (inducedCurve a b c).a₄ * x +
        (inducedCurve a b c).a₆ ↔ _
  simp only [inducedCurve_a₁, inducedCurve_a₂, inducedCurve_a₃, inducedCurve_a₄, inducedCurve_a₆]
  constructor <;> intro h <;> linarith [show
    (x + a * b) * (x + a * c) * (x + b * c) =
      x ^ 3 + (a * b + a * c + b * c) * x ^ 2 + a * b * c * (a + b + c) * x + (a * b * c) ^ 2
    by ring]

/-- Discriminant formula for `inducedCurve a b c`. -/
theorem inducedCurve_Δ (a b c : ℚ) :
    (inducedCurve a b c).Δ =
      16 * a ^ 2 * b ^ 2 * c ^ 2 * (a - b) ^ 2 * (a - c) ^ 2 * (b - c) ^ 2 := by
  simp only [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈, inducedCurve_a₁, inducedCurve_a₂,
    inducedCurve_a₃, inducedCurve_a₄, inducedCurve_a₆]
  ring

/-- For distinct nonzero `a, b, c`, the discriminant of `inducedCurve a b c` is nonzero. -/
theorem inducedCurve_Δ_ne_zero {a b c : ℚ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) : (inducedCurve a b c).Δ ≠ 0 := by
  rw [inducedCurve_Δ]
  have hab' : a - b ≠ 0 := sub_ne_zero.mpr hab
  have hac' : a - c ≠ 0 := sub_ne_zero.mpr hac
  have hbc' : b - c ≠ 0 := sub_ne_zero.mpr hbc
  positivity

/-- For distinct nonzero `a, b, c`, `inducedCurve a b c` is an elliptic curve. -/
theorem inducedCurve_isElliptic {a b c : ℚ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) : (inducedCurve a b c).IsElliptic :=
  ⟨isUnit_iff_ne_zero.mpr (inducedCurve_Δ_ne_zero ha hb hc hab hac hbc)⟩

/-- Nonsingularity criterion for points on `inducedCurve a b c` when `a, b, c` are distinct and
nonzero. -/
theorem inducedCurve_nonsingular {a b c x y : ℚ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (heq : y ^ 2 = (x + a * b) * (x + a * c) * (x + b * c)) :
    (inducedCurve a b c).toAffine.Nonsingular x y :=
  (WeierstrassCurve.Affine.equation_iff_nonsingular_of_Δ_ne_zero
    (inducedCurve_Δ_ne_zero ha hb hc hab hac hbc)).mp
    ((inducedCurve_equation_iff a b c x y).mpr heq)

/-- The canonical point `P = [0, abc]` on `inducedCurve a b c`. -/
def pointP {a b c : ℚ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) : (inducedCurve a b c).toAffine.Point :=
  .some 0 (a * b * c) (inducedCurve_nonsingular ha hb hc hab hac hbc (by ring))

theorem pointP_def {a b c : ℚ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    pointP ha hb hc hab hac hbc =
      .some 0 (a * b * c) (inducedCurve_nonsingular ha hb hc hab hac hbc (by ring)) := by
  rfl

@[simp]
theorem xCoord_pointP {a b c : ℚ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    (pointP ha hb hc hab hac hbc).xCoord = 0 := by
  simp only [pointP_def, WeierstrassCurve.Affine.Point.xCoord_some]

@[simp]
theorem yCoord_pointP {a b c : ℚ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    (pointP ha hb hc hab hac hbc).yCoord = a * b * c := by
  simp only [pointP_def, WeierstrassCurve.Affine.Point.yCoord_some]

@[simp]
theorem pointP_ne_zero {a b c : ℚ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    pointP ha hb hc hab hac hbc ≠ 0 := by
  rw [pointP_def]
  exact WeierstrassCurve.Affine.Point.some_ne_zero _

/-- The 2-torsion point `T₁ = [-ab, 0]` on `inducedCurve a b c`. -/
def pointT1 {a b c : ℚ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) : (inducedCurve a b c).toAffine.Point :=
  .some (-(a * b)) 0 (inducedCurve_nonsingular ha hb hc hab hac hbc (by ring))

theorem pointT1_def {a b c : ℚ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    pointT1 ha hb hc hab hac hbc =
      .some (-(a * b)) 0 (inducedCurve_nonsingular ha hb hc hab hac hbc (by ring)) := by
  rfl

@[simp]
theorem xCoord_pointT1 {a b c : ℚ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    (pointT1 ha hb hc hab hac hbc).xCoord = -(a * b) := by
  simp only [pointT1_def, WeierstrassCurve.Affine.Point.xCoord_some]

@[simp]
theorem yCoord_pointT1 {a b c : ℚ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    (pointT1 ha hb hc hab hac hbc).yCoord = 0 := by
  simp only [pointT1_def, WeierstrassCurve.Affine.Point.yCoord_some]

@[simp]
theorem pointT1_ne_zero {a b c : ℚ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    pointT1 ha hb hc hab hac hbc ≠ 0 := by
  rw [pointT1_def]
  exact WeierstrassCurve.Affine.Point.some_ne_zero _

/-- The 2-torsion point `T₂ = [-ac, 0]` on `inducedCurve a b c`. -/
def pointT2 {a b c : ℚ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) : (inducedCurve a b c).toAffine.Point :=
  .some (-(a * c)) 0 (inducedCurve_nonsingular ha hb hc hab hac hbc (by ring))

theorem pointT2_def {a b c : ℚ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    pointT2 ha hb hc hab hac hbc =
      .some (-(a * c)) 0 (inducedCurve_nonsingular ha hb hc hab hac hbc (by ring)) := by
  rfl

@[simp]
theorem xCoord_pointT2 {a b c : ℚ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    (pointT2 ha hb hc hab hac hbc).xCoord = -(a * c) := by
  simp only [pointT2_def, WeierstrassCurve.Affine.Point.xCoord_some]

@[simp]
theorem yCoord_pointT2 {a b c : ℚ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    (pointT2 ha hb hc hab hac hbc).yCoord = 0 := by
  simp only [pointT2_def, WeierstrassCurve.Affine.Point.yCoord_some]

@[simp]
theorem pointT2_ne_zero {a b c : ℚ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    pointT2 ha hb hc hab hac hbc ≠ 0 := by
  rw [pointT2_def]
  exact WeierstrassCurve.Affine.Point.some_ne_zero _

/-- The 2-torsion point `T₃ = [-bc, 0]` on `inducedCurve a b c`. -/
def pointT3 {a b c : ℚ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) : (inducedCurve a b c).toAffine.Point :=
  .some (-(b * c)) 0 (inducedCurve_nonsingular ha hb hc hab hac hbc (by ring))

theorem pointT3_def {a b c : ℚ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    pointT3 ha hb hc hab hac hbc =
      .some (-(b * c)) 0 (inducedCurve_nonsingular ha hb hc hab hac hbc (by ring)) := by
  rfl

@[simp]
theorem xCoord_pointT3 {a b c : ℚ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    (pointT3 ha hb hc hab hac hbc).xCoord = -(b * c) := by
  simp only [pointT3_def, WeierstrassCurve.Affine.Point.xCoord_some]

@[simp]
theorem yCoord_pointT3 {a b c : ℚ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    (pointT3 ha hb hc hab hac hbc).yCoord = 0 := by
  simp only [pointT3_def, WeierstrassCurve.Affine.Point.yCoord_some]

@[simp]
theorem pointT3_ne_zero {a b c : ℚ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    pointT3 ha hb hc hab hac hbc ≠ 0 := by
  rw [pointT3_def]
  exact WeierstrassCurve.Affine.Point.some_ne_zero _

/-- The canonical point `S = [1, rst]` on `inducedCurve a b c`, where `ab + 1 = r²`,
`ac + 1 = s²`, `bc + 1 = t²`. -/
def pointS {a b c r s t : ℚ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hr : a * b + 1 = r ^ 2) (hs : a * c + 1 = s ^ 2) (ht : b * c + 1 = t ^ 2) :
    (inducedCurve a b c).toAffine.Point :=
  .some 1 (r * s * t) (inducedCurve_nonsingular ha hb hc hab hac hbc (by
    have h1 : 1 + a * b = r ^ 2 := by linarith
    have h2 : 1 + a * c = s ^ 2 := by linarith
    have h3 : 1 + b * c = t ^ 2 := by linarith
    rw [h1, h2, h3]; ring))

theorem pointS_def {a b c r s t : ℚ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hr : a * b + 1 = r ^ 2) (hs : a * c + 1 = s ^ 2) (ht : b * c + 1 = t ^ 2) :
    pointS ha hb hc hab hac hbc hr hs ht =
      .some 1 (r * s * t) (inducedCurve_nonsingular ha hb hc hab hac hbc (by
        have h1 : 1 + a * b = r ^ 2 := by linarith
        have h2 : 1 + a * c = s ^ 2 := by linarith
        have h3 : 1 + b * c = t ^ 2 := by linarith
        rw [h1, h2, h3]; ring)) := by
  rfl

@[simp]
theorem xCoord_pointS {a b c r s t : ℚ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hr : a * b + 1 = r ^ 2) (hs : a * c + 1 = s ^ 2) (ht : b * c + 1 = t ^ 2) :
    (pointS ha hb hc hab hac hbc hr hs ht).xCoord = 1 := by
  simp only [pointS_def, WeierstrassCurve.Affine.Point.xCoord_some]

@[simp]
theorem yCoord_pointS {a b c r s t : ℚ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hr : a * b + 1 = r ^ 2) (hs : a * c + 1 = s ^ 2) (ht : b * c + 1 = t ^ 2) :
    (pointS ha hb hc hab hac hbc hr hs ht).yCoord = r * s * t := by
  simp only [pointS_def, WeierstrassCurve.Affine.Point.yCoord_some]

@[simp]
theorem pointS_ne_zero {a b c r s t : ℚ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hr : a * b + 1 = r ^ 2) (hs : a * c + 1 = s ^ 2) (ht : b * c + 1 = t ^ 2) :
    pointS ha hb hc hab hac hbc hr hs ht ≠ 0 := by
  rw [pointS_def]
  exact WeierstrassCurve.Affine.Point.some_ne_zero _

/-- The half-point `R = [rs + rt + st + 1, (r + s)(r + t)(s + t)]` on `inducedCurve a b c`,
satisfying `2 • R = S`. -/
def pointR {a b c r s t : ℚ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hr : a * b + 1 = r ^ 2) (hs : a * c + 1 = s ^ 2) (ht : b * c + 1 = t ^ 2) :
    (inducedCurve a b c).toAffine.Point :=
  .some (r * s + r * t + s * t + 1) ((r + s) * (r + t) * (s + t))
    (inducedCurve_nonsingular ha hb hc hab hac hbc (by
      have h1 : a * b = r ^ 2 - 1 := by linarith
      have h2 : a * c = s ^ 2 - 1 := by linarith
      have h3 : b * c = t ^ 2 - 1 := by linarith
      rw [h1, h2, h3]; ring))

theorem pointR_def {a b c r s t : ℚ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hr : a * b + 1 = r ^ 2) (hs : a * c + 1 = s ^ 2) (ht : b * c + 1 = t ^ 2) :
    pointR ha hb hc hab hac hbc hr hs ht =
      .some (r * s + r * t + s * t + 1) ((r + s) * (r + t) * (s + t))
        (inducedCurve_nonsingular ha hb hc hab hac hbc (by
          have h1 : a * b = r ^ 2 - 1 := by linarith
          have h2 : a * c = s ^ 2 - 1 := by linarith
          have h3 : b * c = t ^ 2 - 1 := by linarith
          rw [h1, h2, h3]; ring)) := by
  rfl

@[simp]
theorem xCoord_pointR {a b c r s t : ℚ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hr : a * b + 1 = r ^ 2) (hs : a * c + 1 = s ^ 2) (ht : b * c + 1 = t ^ 2) :
    (pointR ha hb hc hab hac hbc hr hs ht).xCoord = r * s + r * t + s * t + 1 := by
  simp only [pointR_def, WeierstrassCurve.Affine.Point.xCoord_some]

@[simp]
theorem yCoord_pointR {a b c r s t : ℚ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hr : a * b + 1 = r ^ 2) (hs : a * c + 1 = s ^ 2) (ht : b * c + 1 = t ^ 2) :
    (pointR ha hb hc hab hac hbc hr hs ht).yCoord = (r + s) * (r + t) * (s + t) := by
  simp only [pointR_def, WeierstrassCurve.Affine.Point.yCoord_some]

/-- The strong-element point `A = [a · abc, abc · rsu]` on `inducedCurve a b c`, where
`a² + 1 = u²`. -/
def pointA {a b c r s u : ℚ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hr : a * b + 1 = r ^ 2) (hs : a * c + 1 = s ^ 2) (hu : a ^ 2 + 1 = u ^ 2) :
    (inducedCurve a b c).toAffine.Point :=
  .some (a * (a * b * c)) (a * b * c * (r * s * u))
    (inducedCurve_nonsingular ha hb hc hab hac hbc (by
      have h1 : a * (a * b * c) + a * b = a * b * (a * c + 1) := by ring
      have h2 : a * (a * b * c) + a * c = a * c * (a * b + 1) := by ring
      have h3 : a * (a * b * c) + b * c = b * c * (a ^ 2 + 1) := by ring
      rw [h1, h2, h3, hr, hs, hu]; ring))

theorem pointA_def {a b c r s u : ℚ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hr : a * b + 1 = r ^ 2) (hs : a * c + 1 = s ^ 2) (hu : a ^ 2 + 1 = u ^ 2) :
    pointA ha hb hc hab hac hbc hr hs hu =
      .some (a * (a * b * c)) (a * b * c * (r * s * u))
        (inducedCurve_nonsingular ha hb hc hab hac hbc (by
          have h1 : a * (a * b * c) + a * b = a * b * (a * c + 1) := by ring
          have h2 : a * (a * b * c) + a * c = a * c * (a * b + 1) := by ring
          have h3 : a * (a * b * c) + b * c = b * c * (a ^ 2 + 1) := by ring
          rw [h1, h2, h3, hr, hs, hu]; ring)) := by
  rfl

@[simp]
theorem xCoord_pointA {a b c r s u : ℚ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hr : a * b + 1 = r ^ 2) (hs : a * c + 1 = s ^ 2) (hu : a ^ 2 + 1 = u ^ 2) :
    (pointA ha hb hc hab hac hbc hr hs hu).xCoord = a * (a * b * c) := by
  simp only [pointA_def, WeierstrassCurve.Affine.Point.xCoord_some]

@[simp]
theorem yCoord_pointA {a b c r s u : ℚ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hr : a * b + 1 = r ^ 2) (hs : a * c + 1 = s ^ 2) (hu : a ^ 2 + 1 = u ^ 2) :
    (pointA ha hb hc hab hac hbc hr hs hu).yCoord = a * b * c * (r * s * u) := by
  simp only [pointA_def, WeierstrassCurve.Affine.Point.yCoord_some]

@[simp]
theorem pointA_ne_zero {a b c r s u : ℚ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hr : a * b + 1 = r ^ 2) (hs : a * c + 1 = s ^ 2) (hu : a ^ 2 + 1 = u ^ 2) :
    pointA ha hb hc hab hac hbc hr hs hu ≠ 0 := by
  rw [pointA_def]
  exact WeierstrassCurve.Affine.Point.some_ne_zero _

/-- The strong-element point `B = [b · abc, abc · rtv]` on `inducedCurve a b c`, where
`b² + 1 = v²`. -/
def pointB {a b c r t v : ℚ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hr : a * b + 1 = r ^ 2) (ht : b * c + 1 = t ^ 2) (hv : b ^ 2 + 1 = v ^ 2) :
    (inducedCurve a b c).toAffine.Point :=
  .some (b * (a * b * c)) (a * b * c * (r * t * v))
    (inducedCurve_nonsingular ha hb hc hab hac hbc (by
      have h1 : b * (a * b * c) + a * b = a * b * (b * c + 1) := by ring
      have h2 : b * (a * b * c) + a * c = a * c * (b ^ 2 + 1) := by ring
      have h3 : b * (a * b * c) + b * c = b * c * (a * b + 1) := by ring
      rw [h1, h2, h3, hr, ht, hv]; ring))

theorem pointB_def {a b c r t v : ℚ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hr : a * b + 1 = r ^ 2) (ht : b * c + 1 = t ^ 2) (hv : b ^ 2 + 1 = v ^ 2) :
    pointB ha hb hc hab hac hbc hr ht hv =
      .some (b * (a * b * c)) (a * b * c * (r * t * v))
        (inducedCurve_nonsingular ha hb hc hab hac hbc (by
          have h1 : b * (a * b * c) + a * b = a * b * (b * c + 1) := by ring
          have h2 : b * (a * b * c) + a * c = a * c * (b ^ 2 + 1) := by ring
          have h3 : b * (a * b * c) + b * c = b * c * (a * b + 1) := by ring
          rw [h1, h2, h3, hr, ht, hv]; ring)) := by
  rfl

@[simp]
theorem xCoord_pointB {a b c r t v : ℚ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hr : a * b + 1 = r ^ 2) (ht : b * c + 1 = t ^ 2) (hv : b ^ 2 + 1 = v ^ 2) :
    (pointB ha hb hc hab hac hbc hr ht hv).xCoord = b * (a * b * c) := by
  simp only [pointB_def, WeierstrassCurve.Affine.Point.xCoord_some]

@[simp]
theorem yCoord_pointB {a b c r t v : ℚ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hr : a * b + 1 = r ^ 2) (ht : b * c + 1 = t ^ 2) (hv : b ^ 2 + 1 = v ^ 2) :
    (pointB ha hb hc hab hac hbc hr ht hv).yCoord = a * b * c * (r * t * v) := by
  simp only [pointB_def, WeierstrassCurve.Affine.Point.yCoord_some]

@[simp]
theorem pointB_ne_zero {a b c r t v : ℚ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hr : a * b + 1 = r ^ 2) (ht : b * c + 1 = t ^ 2) (hv : b ^ 2 + 1 = v ^ 2) :
    pointB ha hb hc hab hac hbc hr ht hv ≠ 0 := by
  rw [pointB_def]
  exact WeierstrassCurve.Affine.Point.some_ne_zero _

/-- The point `W₁ = A + T₃` on `inducedCurve a b c` from Section 6. -/
noncomputable def pointW1 {a b c r s u : ℚ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hr : a * b + 1 = r ^ 2) (hs : a * c + 1 = s ^ 2) (hu : a ^ 2 + 1 = u ^ 2) :
    (inducedCurve a b c).toAffine.Point :=
  pointA ha hb hc hab hac hbc hr hs hu + pointT3 ha hb hc hab hac hbc

theorem pointW1_def {a b c r s u : ℚ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hr : a * b + 1 = r ^ 2) (hs : a * c + 1 = s ^ 2) (hu : a ^ 2 + 1 = u ^ 2) :
    pointW1 ha hb hc hab hac hbc hr hs hu =
      pointA ha hb hc hab hac hbc hr hs hu + pointT3 ha hb hc hab hac hbc := by
  rfl

/-- The point `W₂ = B + T₂` on `inducedCurve a b c` from Section 6. -/
noncomputable def pointW2 {a b c r t v : ℚ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hr : a * b + 1 = r ^ 2) (ht : b * c + 1 = t ^ 2) (hv : b ^ 2 + 1 = v ^ 2) :
    (inducedCurve a b c).toAffine.Point :=
  pointB ha hb hc hab hac hbc hr ht hv + pointT2 ha hb hc hab hac hbc

theorem pointW2_def {a b c r t v : ℚ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hr : a * b + 1 = r ^ 2) (ht : b * c + 1 = t ^ 2) (hv : b ^ 2 + 1 = v ^ 2) :
    pointW2 ha hb hc hab hac hbc hr ht hv =
      pointB ha hb hc hab hac hbc hr ht hv + pointT2 ha hb hc hab hac hbc := by
  rfl

end Papers.arxiv_2403_17959

end
