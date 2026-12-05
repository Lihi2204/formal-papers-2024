module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ryan Klemm, Bo Chen, "Hiding Sensitive
   Information Using PDF Steganography", arXiv:2405.00865, https://arxiv.org/abs/2405.00865.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Computability.Languages.RegularExpressions
public import Cslib.Computability.Languages.RegularLanguage
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
public import Mathlib.Computability.RegularExpressions
public import Mathlib.Data.Matrix.Basic
public import Papers.arxiv_2405_00865.Algorithm
public import Papers.arxiv_2405_00865.Defs

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# PDF Stream Operators, Geometric Semantics, Miter Limit, and Regex Invariance

This module formalizes the PDF stream operator taxonomy, geometric and text-state semantics,
miter-limit analysis, operator-detection regular expressions, and Section 5 case-study
arithmetic from Sections 4–5 and Appendix A of Ryan Klemm and Bo Chen, *Hiding Sensitive
Information Using PDF Steganography* (`arXiv:2405.00865`,
`main.tex`).

## Main definitions

- `OperatorCategory`, `PdfOperator`: The 32 usable floating-point PDF stream operators across
  the 4 categories of Table 1, Table 2, and Appendix A (`main.tex:122-225, 407-1692`).
- `bernstein3`, `cubicBezier`, `bezierV`, `bezierY`: Cubic Bézier curve semantics for graphics
  operators `c`, `v`, `y` (`main.tex:414, 426-459`).
- `pdfAffineMatrix`, `applyPdfAffine`, `PdfTextState`, `execTd`, `execTL`, `execTD`, `execTm`,
  `rectSubpath`: 2D homogeneous affine matrix semantics (`cm`, `Tm`), rectangle subpath (`re`),
  and PDF text state transitions (`main.tex:570-637, 1057-1120, 1292-1304`).
- `miterLimit`, `miterAngle`: Exact miter limit formula `M = 1 / sin(j / 2)` and its inverse
  `j = 2 * arcsin(1 / M)` (`main.tex:702-734`).
- `numTokenRegex`, `operatorSeqRegex`: Formal `RegularExpression Char` specifications for
  `[\d\.\-]+` and `(?:[\d\.\-]+\s+){a, b}op[\[\s]` (`main.tex:235-246`).

## Main results

- `card_pdfOperator`: Exactly 32 usable operators (10 graphics, 10 color, 10 text, 2 misc),
  partitioning the 73 ISO PDF stream operators with 41 unusable operators (`main.tex:122-123`).
- `cubicBezier_relPerturb_le`, `bezierV_relPerturb_le`, `bezierY_relPerturb_le`: Relative
  control-point perturbation bound for `c`, `v`, `y` curves (`main.tex:437, 448, 459`).
- `pdfAffineMatrix_mul`, `applyPdfAffine_mul`, `applyPdfAffine_translate`,
  `execTD_eq_execTL_then_execTd`: Closure of PDF affine matrices and exact equivalence of
  `x y TD` with `-y TL; x y Td` (`main.tex:634, 1119-1120`).
- `miterAngle_miterLimit`, `miterLimit_miterAngle`, `miterLimit_pi_div_two`,
  `miterLimit_pi_div_three`, `hasDerivAt_miterAngle`, `miterAngle_strictAntiOn`,
  `miterAngle_elasticity_tendsto_one`: Complete analytical characterization of the `M` operator
  including asymptotic relative elasticity `→ 1` (`main.tex:707-734`).
- `numTokenRegex_isRegular`, `operatorSeqRegex_isRegular`, `formatDecimal_mem_numTokenRegex`,
  `embedOperand_formatDecimal_mem_numTokenRegex`,
  `formatOperatorInvocation_embedStream_mem_operatorSeqRegex`: Regularity via
  `Cslib.Language.IsRegular.regex` and regex-match invariance under LSB embedding
  (`main.tex:235-246`).
-/

namespace Papers.arxiv_2405_00865

public section

/-! ### PDF Stream Operator Catalog (`main.tex:122-225, 407-1692`) -/

/-- The four operator categories evaluated in Appendix A (`main.tex:411, 787, 1001, 1569`). -/
inductive OperatorCategory
  /-- Path construction and graphics state operators (`c, v, y, l, m, re, cm, i, M, w`). -/
  | graphics
  /-- Stroking and nonstroking color space operators (`G, g, K, k, RG, rg, sc, SC, scn, SCN`). -/
  | color
  /-- Text state, positioning, and showing operators (`Tc, Td, TD, Tf, TL, Tm, Ts, Tw, Tz, TJ`). -/
  | text
  /-- Type 3 font glyph metrics operators (`d0, d1`). -/
  | misc
  deriving DecidableEq, Repr

/-- The 32 PDF stream operators accepting floating-point precision operands usable for adaptive
LSB steganography (`tbl:operators`, `tbl:recommended`, `main.tex:122-225`). -/
inductive PdfOperator
  | c | v | y | l | m | re | cm | i | M | w
  | G | g | K | k | RG | rg | sc | SC | scn | SCN
  | Tc | Td | TD | Tf | TL | Tm | Ts | Tw | Tz | TJ
  | d0 | d1
  deriving DecidableEq, Repr

/-- List of all 32 usable PDF stream operators in Table 1 order (`main.tex:130-161`). -/
def allPdfOperators : List PdfOperator :=
  [.c, .v, .y, .l, .m, .re, .cm, .i, .M, .w,
   .G, .g, .K, .k, .RG, .rg, .sc, .SC, .scn, .SCN,
   .Tc, .Td, .TD, .Tf, .TL, .Tm, .Ts, .Tw, .Tz, .TJ,
   .d0, .d1]

instance instFintypePdfOperator : Fintype PdfOperator where
  elems := allPdfOperators.toFinset
  complete x := by
    rw [List.mem_toFinset]
    cases x <;> decide

/-- Category of each usable PDF operator (`main.tex:411-1692`). -/
def PdfOperator.category : PdfOperator → OperatorCategory
  | .c | .v | .y | .l | .m | .re | .cm | .i | .M | .w => .graphics
  | .G | .g | .K | .k | .RG | .rg | .sc | .SC | .scn | .SCN => .color
  | .Tc | .Td | .TD | .Tf | .TL | .Tm | .Ts | .Tw | .Tz | .TJ => .text
  | .d0 | .d1 => .misc

/-- Number of usable numerical operands per fixed-arity operator from Table 2 (`main.tex:190-222`;
`none` for variable-arity `sc`/`SC`/`scn`/`SCN` and `TJ`). Notice `d0` has 2 total operands
with `w_y = 0` fixed (leaving `1` usable) and `d1` has 6 total operands with `w_y = 0` fixed
(leaving `5` usable, `main.tex:1573-1580, 1631-1646`). -/
def PdfOperator.fixedUsableOperands : PdfOperator → Option ℕ
  | .c | .cm | .Tm => some 6
  | .d1 => some 5
  | .v | .y | .re | .K | .k => some 4
  | .RG | .rg => some 3
  | .l | .m | .Td | .TD => some 2
  | .i | .M | .w | .G | .g | .Tc | .Tf | .TL | .Ts | .Tw | .Tz | .d0 => some 1
  | .sc | .SC | .scn | .SCN | .TJ => none

/-- Exact count of usable PDF stream operators in Table 1 (`main.tex:122-164`): `32`, leaving
`41` unusable operators out of `73` total PDF stream operators. -/
theorem card_pdfOperator :
    Fintype.card PdfOperator = 32 ∧ Fintype.card PdfOperator + 41 = 73 := by
  decide

/-- Category partition of the 32 usable PDF operators (`main.tex:411-1692`):
10 graphics, 10 color, 10 text, and 2 miscellaneous operators. -/
theorem card_pdfOperator_by_category :
    (Finset.univ.filter fun op : PdfOperator ↦ op.category = .graphics).card = 10 ∧
      (Finset.univ.filter fun op : PdfOperator ↦ op.category = .color).card = 10 ∧
      (Finset.univ.filter fun op : PdfOperator ↦ op.category = .text).card = 10 ∧
      (Finset.univ.filter fun op : PdfOperator ↦ op.category = .misc).card = 2 := by
  decide

/-- Fixed-arity verification for Type 3 glyph metrics operators `d0` and `d1`
(`main.tex:1573-1580, 1631-1646`): fixing `w_y = 0` reduces `2 → 1` and `6 → 5` usable operands. -/
theorem usable_operands_d0_d1 :
    PdfOperator.d0.fixedUsableOperands = some 1 ∧
      PdfOperator.d1.fixedUsableOperands = some 5 := by
  decide

/-! ### Cubic Bézier Curve Operators `c`, `v`, `y` (`main.tex:414, 426-459`) -/

/-- Cubic Bernstein basis polynomial `b_{3,k}(t)` for `k ∈ Fin 4`. -/
def bernstein3 : Fin 4 → ℝ → ℝ
  | 0, t => (1 - t) ^ 3
  | 1, t => 3 * (1 - t) ^ 2 * t
  | 2, t => 3 * (1 - t) * t ^ 2
  | 3, t => t ^ 3

/-- Cubic Bézier curve `B(t)` defined by control points `p0, p1, p2, p3 ∈ ℝ × ℝ` (`c` operator,
`main.tex:426-434`). -/
def cubicBezier (p0 p1 p2 p3 : ℝ × ℝ) (t : ℝ) : ℝ × ℝ :=
  (bernstein3 0 t * p0.1 + bernstein3 1 t * p1.1 + bernstein3 2 t * p2.1 + bernstein3 3 t * p3.1,
   bernstein3 0 t * p0.2 + bernstein3 1 t * p1.2 + bernstein3 2 t * p2.2 + bernstein3 3 t * p3.2)

/-- Cubic Bézier curve for the `v` operator (`main.tex:439-447`), using the current point `p0`
as the first control point (`p1 = p0`). -/
def bezierV (p0 p2 p3 : ℝ × ℝ) (t : ℝ) : ℝ × ℝ :=
  cubicBezier p0 p0 p2 p3 t

/-- Cubic Bézier curve for the `y` operator (`main.tex:450-458`), using the endpoint `p3`
as the second control point (`p2 = p3`). -/
def bezierY (p0 p1 p3 : ℝ × ℝ) (t : ℝ) : ℝ × ℝ :=
  cubicBezier p0 p1 p3 p3 t

/-- Nonnegativity of the cubic Bernstein basis polynomials on `[0, 1]`. -/
theorem bernstein3_nonneg (k : Fin 4) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    0 ≤ bernstein3 k t := by
  have h0 : 0 ≤ t := ht.1
  have h1 : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
  fin_cases k <;> simp only [bernstein3] <;> positivity

/-- Partition of unity for the cubic Bernstein basis: `∑ k, b_{3,k}(t) = 1`. -/
theorem bernstein3_sum_eq_one (t : ℝ) :
    bernstein3 0 t + bernstein3 1 t + bernstein3 2 t + bernstein3 3 t = 1 := by
  simp only [bernstein3]
  ring

/-- Endpoint interpolation of `cubicBezier` at `t = 0` and `t = 1`. -/
theorem cubicBezier_endpoints (p0 p1 p2 p3 : ℝ × ℝ) :
    cubicBezier p0 p1 p2 p3 0 = p0 ∧ cubicBezier p0 p1 p2 p3 1 = p3 := by
  constructor <;> apply Prod.ext <;> simp [cubicBezier, bernstein3]

private theorem cubic_convex_relPerturb_le {a0 a1 a2 a3 a0' a1' a2' a3' p t : ℝ}
    (hp : 0 ≤ p) (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (h0 : |a0' - a0| ≤ p * |a0|) (h1 : |a1' - a1| ≤ p * |a1|)
    (h2 : |a2' - a2| ≤ p * |a2|) (h3 : |a3' - a3| ≤ p * |a3|) :
    |(bernstein3 0 t * a0' + bernstein3 1 t * a1' + bernstein3 2 t * a2' + bernstein3 3 t * a3') -
      (bernstein3 0 t * a0 + bernstein3 1 t * a1 + bernstein3 2 t * a2 + bernstein3 3 t * a3)| ≤
      p * max (max |a0| |a1|) (max |a2| |a3|) := by
  set M := max (max |a0| |a1|) (max |a2| |a3|)
  have hm0 : |a0| ≤ M := le_trans (le_max_left _ _) (le_max_left _ _)
  have hm1 : |a1| ≤ M := le_trans (le_max_right _ _) (le_max_left _ _)
  have hm2 : |a2| ≤ M := le_trans (le_max_left _ _) (le_max_right _ _)
  have hm3 : |a3| ≤ M := le_trans (le_max_right _ _) (le_max_right _ _)
  have hb0 : 0 ≤ bernstein3 0 t := bernstein3_nonneg 0 ht
  have hb1 : 0 ≤ bernstein3 1 t := bernstein3_nonneg 1 ht
  have hb2 : 0 ≤ bernstein3 2 t := bernstein3_nonneg 2 ht
  have hb3 : 0 ≤ bernstein3 3 t := bernstein3_nonneg 3 ht
  have hdiff :
      (bernstein3 0 t * a0' + bernstein3 1 t * a1' +
        bernstein3 2 t * a2' + bernstein3 3 t * a3') -
      (bernstein3 0 t * a0 + bernstein3 1 t * a1 +
        bernstein3 2 t * a2 + bernstein3 3 t * a3) =
      bernstein3 0 t * (a0' - a0) + bernstein3 1 t * (a1' - a1) +
        bernstein3 2 t * (a2' - a2) + bernstein3 3 t * (a3' - a3) := by ring
  rw [hdiff]
  have htri :
      |bernstein3 0 t * (a0' - a0) + bernstein3 1 t * (a1' - a1) +
        bernstein3 2 t * (a2' - a2) + bernstein3 3 t * (a3' - a3)| ≤
      |bernstein3 0 t * (a0' - a0)| + |bernstein3 1 t * (a1' - a1)| +
        |bernstein3 2 t * (a2' - a2)| + |bernstein3 3 t * (a3' - a3)| := by
    calc |bernstein3 0 t * (a0' - a0) + bernstein3 1 t * (a1' - a1) +
            bernstein3 2 t * (a2' - a2) + bernstein3 3 t * (a3' - a3)|
      _ ≤ |bernstein3 0 t * (a0' - a0) + bernstein3 1 t * (a1' - a1) +
            bernstein3 2 t * (a2' - a2)| + |bernstein3 3 t * (a3' - a3)| := abs_add_le _ _
      _ ≤ |bernstein3 0 t * (a0' - a0) + bernstein3 1 t * (a1' - a1)| +
            |bernstein3 2 t * (a2' - a2)| + |bernstein3 3 t * (a3' - a3)| := by
            gcongr; exact abs_add_le _ _
      _ ≤ |bernstein3 0 t * (a0' - a0)| + |bernstein3 1 t * (a1' - a1)| +
            |bernstein3 2 t * (a2' - a2)| + |bernstein3 3 t * (a3' - a3)| := by
            gcongr; exact abs_add_le _ _
  have hbound :
      |bernstein3 0 t * (a0' - a0)| + |bernstein3 1 t * (a1' - a1)| +
        |bernstein3 2 t * (a2' - a2)| + |bernstein3 3 t * (a3' - a3)| ≤
      (bernstein3 0 t + bernstein3 1 t + bernstein3 2 t + bernstein3 3 t) * (p * M) := by
    rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_nonneg hb0, abs_of_nonneg hb1,
      abs_of_nonneg hb2, abs_of_nonneg hb3]
    have h0' : bernstein3 0 t * |a0' - a0| ≤ bernstein3 0 t * (p * M) :=
      mul_le_mul_of_nonneg_left (le_trans h0 (mul_le_mul_of_nonneg_left hm0 hp)) hb0
    have h1' : bernstein3 1 t * |a1' - a1| ≤ bernstein3 1 t * (p * M) :=
      mul_le_mul_of_nonneg_left (le_trans h1 (mul_le_mul_of_nonneg_left hm1 hp)) hb1
    have h2' : bernstein3 2 t * |a2' - a2| ≤ bernstein3 2 t * (p * M) :=
      mul_le_mul_of_nonneg_left (le_trans h2 (mul_le_mul_of_nonneg_left hm2 hp)) hb2
    have h3' : bernstein3 3 t * |a3' - a3| ≤ bernstein3 3 t * (p * M) :=
      mul_le_mul_of_nonneg_left (le_trans h3 (mul_le_mul_of_nonneg_left hm3 hp)) hb3
    linarith
  have hsum := bernstein3_sum_eq_one t
  calc |(bernstein3 0 t * (a0' - a0) + bernstein3 1 t * (a1' - a1) +
          bernstein3 2 t * (a2' - a2) + bernstein3 3 t * (a3' - a3))|
    _ ≤ (bernstein3 0 t + bernstein3 1 t + bernstein3 2 t + bernstein3 3 t) * (p * M) :=
        le_trans htri hbound
    _ = p * M := by rw [hsum, one_mul]

/-- Relative perturbation stability of the cubic Bézier operator `c` (`main.tex:435-459`):
if every control-point coordinate is perturbed by relative error `≤ p`, then at every `t ∈ [0, 1]`
each curve coordinate changes by at most `p` times the maximum control-point coordinate
magnitude. -/
theorem cubicBezier_relPerturb_le {p0 p1 p2 p3 p0' p1' p2' p3' : ℝ × ℝ} {p t : ℝ}
    (hp : 0 ≤ p) (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (h0x : |p0'.1 - p0.1| ≤ p * |p0.1|) (h1x : |p1'.1 - p1.1| ≤ p * |p1.1|)
    (h2x : |p2'.1 - p2.1| ≤ p * |p2.1|) (h3x : |p3'.1 - p3.1| ≤ p * |p3.1|)
    (h0y : |p0'.2 - p0.2| ≤ p * |p0.2|) (h1y : |p1'.2 - p1.2| ≤ p * |p1.2|)
    (h2y : |p2'.2 - p2.2| ≤ p * |p2.2|) (h3y : |p3'.2 - p3.2| ≤ p * |p3.2|) :
    |(cubicBezier p0' p1' p2' p3' t).1 - (cubicBezier p0 p1 p2 p3 t).1| ≤
        p * max (max |p0.1| |p1.1|) (max |p2.1| |p3.1|) ∧
      |(cubicBezier p0' p1' p2' p3' t).2 - (cubicBezier p0 p1 p2 p3 t).2| ≤
        p * max (max |p0.2| |p1.2|) (max |p2.2| |p3.2|) :=
  ⟨cubic_convex_relPerturb_le hp ht h0x h1x h2x h3x,
   cubic_convex_relPerturb_le hp ht h0y h1y h2y h3y⟩

/-- Identical relative perturbation stability for the `v` Bézier operator (`main.tex:448`). -/
theorem bezierV_relPerturb_le {p0 p2 p3 p0' p2' p3' : ℝ × ℝ} {p t : ℝ}
    (hp : 0 ≤ p) (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (h0x : |p0'.1 - p0.1| ≤ p * |p0.1|) (h2x : |p2'.1 - p2.1| ≤ p * |p2.1|)
    (h3x : |p3'.1 - p3.1| ≤ p * |p3.1|)
    (h0y : |p0'.2 - p0.2| ≤ p * |p0.2|) (h2y : |p2'.2 - p2.2| ≤ p * |p2.2|)
    (h3y : |p3'.2 - p3.2| ≤ p * |p3.2|) :
    |(bezierV p0' p2' p3' t).1 - (bezierV p0 p2 p3 t).1| ≤
        p * max (max |p0.1| |p0.1|) (max |p2.1| |p3.1|) ∧
      |(bezierV p0' p2' p3' t).2 - (bezierV p0 p2 p3 t).2| ≤
        p * max (max |p0.2| |p0.2|) (max |p2.2| |p3.2|) :=
  cubicBezier_relPerturb_le hp ht h0x h0x h2x h3x h0y h0y h2y h3y

/-- Identical relative perturbation stability for the `y` Bézier operator (`main.tex:459`). -/
theorem bezierY_relPerturb_le {p0 p1 p3 p0' p1' p3' : ℝ × ℝ} {p t : ℝ}
    (hp : 0 ≤ p) (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (h0x : |p0'.1 - p0.1| ≤ p * |p0.1|) (h1x : |p1'.1 - p1.1| ≤ p * |p1.1|)
    (h3x : |p3'.1 - p3.1| ≤ p * |p3.1|)
    (h0y : |p0'.2 - p0.2| ≤ p * |p0.2|) (h1y : |p1'.2 - p1.2| ≤ p * |p1.2|)
    (h3y : |p3'.2 - p3.2| ≤ p * |p3.2|) :
    |(bezierY p0' p1' p3' t).1 - (bezierY p0 p1 p3 t).1| ≤
        p * max (max |p0.1| |p1.1|) (max |p3.1| |p3.1|) ∧
      |(bezierY p0' p1' p3' t).2 - (bezierY p0 p1 p3 t).2| ≤
        p * max (max |p0.2| |p1.2|) (max |p3.2| |p3.2|) :=
  cubicBezier_relPerturb_le hp ht h0x h1x h3x h3x h0y h1y h3y h3y

/-! ### 2D Affine Matrices (`cm`, `Tm`), Rectangle `re`, and Text State (`TD ≡ -y TL; x y Td`) -/

/-- The `3 × 3` homogeneous PDF transformation matrix `[a b c d e f]` used by `cm` and `Tm`
(`main.tex:626-637, 1292-1304`), acting on row vectors `[x, y, 1]`. -/
def pdfAffineMatrix (a b c d e f : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => a | 0, 1 => b | 0, 2 => 0
    | 1, 0 => c | 1, 1 => d | 1, 2 => 0
    | 2, 0 => e | 2, 1 => f | 2, 2 => 1

/-- Action of a PDF `3 × 3` homogeneous transformation matrix on a 2D point `(x, y)` via
row-vector multiplication `[x, y, 1] * M`. -/
def applyPdfAffine (M : Matrix (Fin 3) (Fin 3) ℝ) (pt : ℝ × ℝ) : ℝ × ℝ :=
  let v : Fin 3 → ℝ := fun i ↦ match i with | 0 => pt.1 | 1 => pt.2 | 2 => 1
  let w := Matrix.vecMul v M
  (w 0, w 1)

/-- The PDF identity matrix `[1 0 0 1 0 0]` (`main.tex:1297`) is the `3 × 3` identity matrix `1`. -/
theorem pdfAffineMatrix_id : pdfAffineMatrix 1 0 0 1 0 0 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [pdfAffineMatrix]

/-- Closure of PDF affine transformation matrices under matrix multiplication (`cm` concatenation,
`main.tex:629-632`). -/
theorem pdfAffineMatrix_mul (a₁ b₁ c₁ d₁ e₁ f₁ a₂ b₂ c₂ d₂ e₂ f₂ : ℝ) :
    pdfAffineMatrix a₁ b₁ c₁ d₁ e₁ f₁ * pdfAffineMatrix a₂ b₂ c₂ d₂ e₂ f₂ =
      pdfAffineMatrix
        (a₁ * a₂ + b₁ * c₂) (a₁ * b₂ + b₁ * d₂)
        (c₁ * a₂ + d₁ * c₂) (c₁ * b₂ + d₁ * d₂)
        (e₁ * a₂ + f₁ * c₂ + e₂) (e₁ * b₂ + f₁ * d₂ + f₂) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [pdfAffineMatrix, Matrix.mul_apply, Fin.sum_univ_three]

/-- Pure translation `[1 0 0 1 e f]` shifts `(x, y)` to `(x + e, y + f)` (`main.tex:634`). -/
theorem applyPdfAffine_translate (e f x y : ℝ) :
    applyPdfAffine (pdfAffineMatrix 1 0 0 1 e f) (x, y) = (x + e, y + f) := by
  apply Prod.ext <;> simp [applyPdfAffine, pdfAffineMatrix, Matrix.vecMul, dotProduct,
    Fin.sum_univ_three]

/-- Concatenation compatibility: applying `M₁ * M₂` equals applying `M₁` followed by `M₂`
(`main.tex:629-632`). -/
theorem applyPdfAffine_mul (a₁ b₁ c₁ d₁ e₁ f₁ a₂ b₂ c₂ d₂ e₂ f₂ : ℝ) (pt : ℝ × ℝ) :
    applyPdfAffine (pdfAffineMatrix a₁ b₁ c₁ d₁ e₁ f₁ * pdfAffineMatrix a₂ b₂ c₂ d₂ e₂ f₂) pt =
      applyPdfAffine (pdfAffineMatrix a₂ b₂ c₂ d₂ e₂ f₂)
        (applyPdfAffine (pdfAffineMatrix a₁ b₁ c₁ d₁ e₁ f₁) pt) := by
  rw [pdfAffineMatrix_mul]
  apply Prod.ext <;>
    simp only [applyPdfAffine, pdfAffineMatrix, Matrix.vecMul, dotProduct, Fin.sum_univ_three,
      Matrix.of_apply] <;>
    ring

/-- PDF text state relevant to text-control operators `Tc, Td, TD, Tf, TL, Tm, Ts, Tw, Tz, TJ`
(`main.tex:1001-1567`). -/
@[ext]
structure PdfTextState where
  /-- Current text matrix `T_m`. -/
  tm : Matrix (Fin 3) (Fin 3) ℝ
  /-- Current text line matrix `T_lm`. -/
  tlm : Matrix (Fin 3) (Fin 3) ℝ
  /-- Text leading `T_l` (`TL`, `TD`). -/
  leading : ℝ
  /-- Character spacing `T_c` (`Tc`). -/
  charSpace : ℝ
  /-- Word spacing `T_w` (`Tw`). -/
  wordSpace : ℝ
  /-- Horizontal scaling `T_h = scale / 100` (`Tz`). -/
  horizScale : ℝ
  /-- Text font size `T_fs` (`Tf`). -/
  fontSize : ℝ
  /-- Text rise `T_rise` (`Ts`). -/
  rise : ℝ

/-- Semantics of `tx ty Td` (`main.tex:1057-1062`): translate `T_lm` by `(tx, ty)` and set
`T_m := T_lm`. -/
def execTd (tx ty : ℝ) (st : PdfTextState) : PdfTextState :=
  let m := pdfAffineMatrix 1 0 0 1 tx ty * st.tlm
  { st with tm := m, tlm := m }

/-- Semantics of `lead TL` (`main.tex:1237-1242`): set text leading `T_l := lead`. -/
def execTL (lead : ℝ) (st : PdfTextState) : PdfTextState :=
  { st with leading := lead }

/-- Semantics of `tx ty TD` (`main.tex:1112-1120`): move by `(tx, ty)` and set leading `-ty`. -/
def execTD (tx ty : ℝ) (st : PdfTextState) : PdfTextState :=
  let m := pdfAffineMatrix 1 0 0 1 tx ty * st.tlm
  { st with tm := m, tlm := m, leading := -ty }

/-- Semantics of `a b c d e f Tm` (`main.tex:1292-1301`): replace both `T_m` and `T_lm`. -/
def execTm (a b c d e f : ℝ) (st : PdfTextState) : PdfTextState :=
  let m := pdfAffineMatrix a b c d e f
  { st with tm := m, tlm := m }

/-- Exact PDF standard equivalence stated in Appendix A (`main.tex:1119-1120`):
`tx ty TD` is semantically identical to `-ty TL` followed by `tx ty Td`. -/
theorem execTD_eq_execTL_then_execTd (tx ty : ℝ) (st : PdfTextState) :
    execTD tx ty st = execTd tx ty (execTL (-ty) st) := by
  ext <;> simp [execTD, execTd, execTL]

/-- Closed 4-segment polygonal subpath appended by `x y width height re` (`main.tex:570-577`),
equivalent to drawing four line segments with `m` and `l`. -/
def rectSubpath (x y w h : ℝ) : List ((ℝ × ℝ) × (ℝ × ℝ)) :=
  [((x, y), (x + w, y)),
   ((x + w, y), (x + w, y + h)),
   ((x + w, y + h), (x, y + h)),
   ((x, y + h), (x, y))]

/-- `re` appends exactly 4 contiguous line segments forming a closed rectangular subpath
(`main.tex:577`). -/
theorem rectSubpath_closed (x y w h : ℝ) :
    (rectSubpath x y w h).length = 4 ∧
      (rectSubpath x y w h).head?.map Prod.fst = (rectSubpath x y w h).getLast?.map Prod.snd := by
  simp [rectSubpath]

/-! ### Miter Limit Operator `M` Exact Analysis (`main.tex:702-734`) -/

/-- ISO 32000 miter limit as a function of meeting angle `j` in radians (`main.tex:707`):
`M(j) = 1 / sin(j / 2)`. -/
noncomputable def miterLimit (j : ℝ) : ℝ :=
  1 / Real.sin (j / 2)

/-- Cutoff angle in radians as a function of miter limit `M` (`main.tex:709`):
`j(M) = 2 * arcsin(1 / M)`. -/
noncomputable def miterAngle (M : ℝ) : ℝ :=
  2 * Real.arcsin (1 / M)

/-- For any meeting angle `j ∈ (0, π]`, `miterLimit j ≥ 1` (`main.tex:707`). -/
theorem miterLimit_ge_one {j : ℝ} (hj : j ∈ Set.Ioc (0 : ℝ) Real.pi) :
    1 ≤ miterLimit j := by
  rw [miterLimit, one_le_div]
  · exact Real.sin_le_one (j / 2)
  · apply Real.sin_pos_of_pos_of_lt_pi
    · linarith [hj.1]
    · linarith [hj.2, Real.pi_pos]

/-- For any miter limit `M ≥ 1`, `miterAngle M ∈ (0, π]` (`main.tex:709`). -/
theorem miterAngle_mem_Ioc {M : ℝ} (hM : 1 ≤ M) :
    miterAngle M ∈ Set.Ioc (0 : ℝ) Real.pi := by
  have hMpos : 0 < M := lt_of_lt_of_le zero_lt_one hM
  have hinv_pos : 0 < 1 / M := one_div_pos.mpr hMpos
  have hinv_le : 1 / M ≤ 1 := div_le_one_of_le₀ hM (le_of_lt hMpos)
  rw [miterAngle]
  constructor
  · have harc : 0 < Real.arcsin (1 / M) := Real.arcsin_pos.mpr hinv_pos
    linarith
  · have harc : Real.arcsin (1 / M) ≤ Real.pi / 2 := Real.arcsin_le_pi_div_two (1 / M)
    linarith

/-- Exact left inverse (`main.tex:707-709`): for `j ∈ (0, π]`,
`miterAngle (miterLimit j) = j`. -/
theorem miterAngle_miterLimit {j : ℝ} (hj : j ∈ Set.Ioc (0 : ℝ) Real.pi) :
    miterAngle (miterLimit j) = j := by
  rw [miterAngle, miterLimit, one_div_one_div, Real.arcsin_sin]
  · ring
  · linarith [hj.1, Real.pi_pos]
  · linarith [hj.2]

/-- Exact right inverse (`main.tex:707-709`): for `1 ≤ M`,
`miterLimit (miterAngle M) = M`. -/
theorem miterLimit_miterAngle {M : ℝ} (hM : 1 ≤ M) :
    miterLimit (miterAngle M) = M := by
  have hMpos : 0 < M := lt_of_lt_of_le zero_lt_one hM
  have hinv_pos : 0 < 1 / M := one_div_pos.mpr hMpos
  have hinv_le : 1 / M ≤ 1 := div_le_one_of_le₀ hM (le_of_lt hMpos)
  rw [miterLimit, miterAngle]
  have hhalf : 2 * Real.arcsin (1 / M) / 2 = Real.arcsin (1 / M) := by ring
  rw [hhalf, Real.sin_arcsin (by linarith) hinv_le, one_div_one_div]

/-- Exact ISO 32000 benchmark values (`main.tex:711`): `90°` (`π / 2`) corresponds to
`M = √2` (`≈ 1.414`) and `60°` (`π / 3`) corresponds to `M = 2`. -/
theorem miterLimit_benchmarks :
    miterLimit (Real.pi / 2) = Real.sqrt 2 ∧
      miterLimit (Real.pi / 3) = 2 ∧
      miterAngle (Real.sqrt 2) = Real.pi / 2 ∧
      miterAngle 2 = Real.pi / 3 := by
  have h90 : miterLimit (Real.pi / 2) = Real.sqrt 2 := by
    rw [miterLimit]
    have h4 : Real.pi / 2 / 2 = Real.pi / 4 := by ring
    rw [h4, Real.sin_pi_div_four]
    have hsq : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
    field_simp
    norm_num
  have h60 : miterLimit (Real.pi / 3) = 2 := by
    rw [miterLimit]
    have h6 : Real.pi / 3 / 2 = Real.pi / 6 := by ring
    rw [h6, Real.sin_pi_div_six]
    norm_num
  refine ⟨h90, h60, ?_, ?_⟩
  · rw [← h90]
    exact miterAngle_miterLimit ⟨by positivity, by linarith [Real.pi_pos]⟩
  · rw [← h60]
    exact miterAngle_miterLimit ⟨by positivity, by linarith [Real.pi_pos]⟩

/-- Strict anti-monotonicity of the miter cutoff angle on `[1, ∞)` (`main.tex:715-734`):
increasing the miter limit strictly decreases the cutoff angle. -/
theorem miterAngle_strictAntiOn : StrictAntiOn miterAngle (Set.Ici (1 : ℝ)) := by
  intro a ha b hb hab
  rw [miterAngle, miterAngle]
  have ha_pos : 0 < a := lt_of_lt_of_le zero_lt_one ha
  have hb_pos : 0 < b := lt_of_lt_of_le zero_lt_one hb
  have hinv : 1 / b < 1 / a := one_div_lt_one_div_of_lt ha_pos hab
  have h1 : -1 ≤ 1 / b := by linarith [one_div_pos.mpr hb_pos]
  have h2 : 1 / a ≤ 1 := div_le_one_of_le₀ ha (le_of_lt ha_pos)
  have harc : Real.arcsin (1 / b) < Real.arcsin (1 / a) := by
    by_contra hnot
    have hle : Real.arcsin (1 / a) ≤ Real.arcsin (1 / b) := le_of_not_gt hnot
    have hsin : Real.sin (Real.arcsin (1 / a)) ≤ Real.sin (Real.arcsin (1 / b)) :=
      Real.sin_le_sin_of_le_of_le_pi_div_two (Real.neg_pi_div_two_le_arcsin _)
        (Real.arcsin_le_pi_div_two _) hle
    rw [Real.sin_arcsin (le_trans h1 (le_of_lt hinv)) h2,
      Real.sin_arcsin h1 (le_trans (le_of_lt hinv) h2)] at hsin
    linarith
  linarith

/-- Exact derivative of the miter cutoff angle `j(M) = 2 * arcsin(1 / M)` for `M > 1`
(`main.tex:709, 734`): `j'(M) = -2 / (M * √(M^2 - 1))`. -/
theorem hasDerivAt_miterAngle {M : ℝ} (hM : 1 < M) :
    HasDerivAt miterAngle (-2 / (M * Real.sqrt (M ^ 2 - 1))) M := by
  have hMpos : 0 < M := lt_trans zero_lt_one hM
  have hMne : M ≠ 0 := ne_of_gt hMpos
  have hinv_ne_neg1 : (1 / M) ≠ -1 := by
    have : 0 < 1 / M := one_div_pos.mpr hMpos
    linarith
  have hinv_ne_1 : (1 / M) ≠ 1 := by
    have : 1 / M < 1 := (div_lt_one hMpos).mpr hM
    linarith
  have hinv : HasDerivAt (fun x : ℝ ↦ 1 / x) (-(1 / M ^ 2)) M := by
    have h := hasDerivAt_inv hMne
    simpa [one_div] using h
  have harc : HasDerivAt Real.arcsin (1 / Real.sqrt (1 - (1 / M) ^ 2)) (1 / M) :=
    Real.hasDerivAt_arcsin hinv_ne_neg1 hinv_ne_1
  have hcomp : HasDerivAt (fun x : ℝ ↦ Real.arcsin (1 / x))
      ((1 / Real.sqrt (1 - (1 / M) ^ 2)) * -(1 / M ^ 2)) M :=
    harc.comp M hinv
  have hmul : HasDerivAt (fun x : ℝ ↦ 2 * Real.arcsin (1 / x))
      (2 * ((1 / Real.sqrt (1 - (1 / M) ^ 2)) * -(1 / M ^ 2))) M :=
    hcomp.const_mul 2
  have hsqrt_eq : Real.sqrt (1 - (1 / M) ^ 2) = Real.sqrt (M ^ 2 - 1) / M := by
    have hsub : 1 - (1 / M) ^ 2 = (M ^ 2 - 1) / M ^ 2 := by
      field_simp
    rw [hsub, Real.sqrt_div (by nlinarith), Real.sqrt_sq (le_of_lt hMpos)]
  have hsqpos : 0 < Real.sqrt (M ^ 2 - 1) := Real.sqrt_pos.mpr (by nlinarith)
  have hderiv_eq :
      2 * ((1 / Real.sqrt (1 - (1 / M) ^ 2)) * -(1 / M ^ 2)) =
        -2 / (M * Real.sqrt (M ^ 2 - 1)) := by
    rw [hsqrt_eq]
    field_simp
  rw [hderiv_eq] at hmul
  exact hmul

/-- Asymptotic relative elasticity theorem for the `M` operator (`main.tex:734`):
as `M → ∞` (small meeting angle `j → 0`), the relative sensitivity
`|M * j'(M) / j(M)| = 1 / (√(M^2 - 1) * arcsin(1 / M))` converges to `1`, justifying the
paper's observation that percentage change in miter limit closely tracks percentage change in
cutoff angle. -/
theorem miterAngle_elasticity_tendsto_one :
    Filter.Tendsto
      (fun M : ℝ ↦ 1 / (Real.sqrt (M ^ 2 - 1) * Real.arcsin (1 / M)))
      Filter.atTop (nhds 1) := by
  have hinv0 : Filter.Tendsto (fun M : ℝ ↦ (1 : ℝ) / M) Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop Filter.tendsto_id
  have harc0 : HasDerivAt Real.arcsin 1 0 := by
    have h := Real.hasDerivAt_arcsin (x := 0) (by norm_num) (by norm_num)
    simpa using h
  have hslope0 : Filter.Tendsto (fun u : ℝ ↦ Real.arcsin u / u) (nhdsWithin 0 {0}ᶜ) (nhds 1) := by
    have h := harc0.tendsto_slope_zero
    simpa [Real.arcsin_zero, smul_eq_mul, inv_mul_eq_div] using h
  have hinv_within :
      Filter.Tendsto (fun M : ℝ ↦ (1 : ℝ) / M) Filter.atTop (nhdsWithin 0 {0}ᶜ) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨hinv0, ?_⟩
    filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with M hM
    exact ne_of_gt (one_div_pos.mpr hM)
  have harc_ratio :
      Filter.Tendsto (fun M : ℝ ↦ Real.arcsin (1 / M) / (1 / M)) Filter.atTop (nhds 1) :=
    hslope0.comp hinv_within
  have hsqrt_tendsto :
      Filter.Tendsto (fun M : ℝ ↦ Real.sqrt (1 - (1 / M) ^ 2)) Filter.atTop (nhds 1) := by
    have hsq : Filter.Tendsto (fun M : ℝ ↦ 1 - (1 / M) ^ 2) Filter.atTop (nhds 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub (hinv0.pow 2)
    have hcomp := (Real.continuous_sqrt.tendsto 1).comp hsq
    simpa [Function.comp_def] using hcomp
  have hprod :
      Filter.Tendsto
        (fun M : ℝ ↦ Real.sqrt (1 - (1 / M) ^ 2) * (Real.arcsin (1 / M) / (1 / M)))
        Filter.atTop (nhds 1) := by
    simpa using hsqrt_tendsto.mul harc_ratio
  have hdenom :
      Filter.Tendsto
        (fun M : ℝ ↦ Real.sqrt (M ^ 2 - 1) * Real.arcsin (1 / M))
        Filter.atTop (nhds 1) := by
    refine hprod.congr' ?_
    filter_upwards [Filter.eventually_gt_atTop (1 : ℝ)] with M hM
    have hMpos : 0 < M := lt_trans zero_lt_one hM
    have hsub : 1 - (1 / M) ^ 2 = (M ^ 2 - 1) / M ^ 2 := by
      field_simp
    rw [hsub, Real.sqrt_div (by nlinarith), Real.sqrt_sq (le_of_lt hMpos)]
    field_simp
  have hrec :
      Filter.Tendsto
        (fun M : ℝ ↦ (1 : ℝ) / (Real.sqrt (M ^ 2 - 1) * Real.arcsin (1 / M)))
        Filter.atTop (nhds (1 / 1)) :=
    (tendsto_const_nhds (x := (1 : ℝ))).div hdenom (by norm_num)
  simpa using hrec

/-! ### Operator-Detection Regular Languages (`main.tex:235-246`) -/

/-- Character class `[\d\.\-]` for PDF numerical operands (`main.tex:236, 243`). -/
def numChars : List Char :=
  ['0', '1', '2', '3', '4', '5', '6', '7', '8', '9', '.', '-']

/-- Character class `\s` for PDF stream whitespace (`main.tex:236`). -/
def wsChars : List Char :=
  [' ', '\t', '\n', '\r']

/-- Character class `[\[\s]` for operator-terminating delimiters (`main.tex:236`). -/
def delimChars : List Char :=
  '[' :: wsChars

/-- Regular expression matching any single character from a list `cs`. -/
def charClassRegex (cs : List Char) : RegularExpression Char :=
  (cs.map RegularExpression.char).sum

/-- One-or-more repetition `r+ = r * r*`. -/
def plusRegex (r : RegularExpression Char) : RegularExpression Char :=
  r * r.star

/-- Exact literal string regular expression matching `s : List Char`. -/
def exactStringRegex (s : List Char) : RegularExpression Char :=
  (s.map RegularExpression.char).prod

/-- Bounded repetition `r{a, b} = ∑_{k=a}^{b} r^k` (`main.tex:236`). -/
def repeatRangeRegex (r : RegularExpression Char) (a b : ℕ) : RegularExpression Char :=
  ((List.range' a (b - a + 1)).map (fun k ↦ r ^ k)).sum

/-- Numerical operand token regex `[\d\.\-]+` (`main.tex:243`). -/
def numTokenRegex : RegularExpression Char :=
  plusRegex (charClassRegex numChars)

/-- Operator sequence detection regex `(?:[\d\.\-]+\s+){a, b}op[\[\s]` (`main.tex:236`). -/
def operatorSeqRegex (a b : ℕ) (op : List Char) : RegularExpression Char :=
  repeatRangeRegex (numTokenRegex * plusRegex (charClassRegex wsChars)) a b *
    exactStringRegex op * charClassRegex delimChars

/-- Regularity of the numerical operand token language (`main.tex:243`) via
`Cslib.Language.IsRegular.regex`. -/
theorem numTokenRegex_isRegular : numTokenRegex.matches'.IsRegular :=
  Cslib.Language.IsRegular.regex numTokenRegex

/-- Regularity of the PDF operator-sequence detection language (`main.tex:236`) via
`Cslib.Language.IsRegular.regex`. -/
theorem operatorSeqRegex_isRegular (a b : ℕ) (op : List Char) :
    (operatorSeqRegex a b op).matches'.IsRegular :=
  Cslib.Language.IsRegular.regex (operatorSeqRegex a b op)

private theorem mem_charClassRegex_iff (cs : List Char) (w : List Char) :
    w ∈ (charClassRegex cs).matches' ↔ ∃ c ∈ cs, w = [c] := by
  rw [charClassRegex, RegularExpression.mem_sum_matches']
  simp

private theorem mem_exactStringRegex_self (s : List Char) :
    s ∈ (exactStringRegex s).matches' := by
  induction s with
  | nil =>
    simp [exactStringRegex, RegularExpression.matches'_epsilon]
  | cons c cs ih =>
    simp only [exactStringRegex, List.map_cons, List.prod_cons, RegularExpression.matches'_mul,
      RegularExpression.matches'_char]
    exact ⟨[c], rfl, cs, ih, rfl⟩

private theorem mem_plusRegex_of_all_mem {cs : List Char} {w : List Char}
    (hne : w ≠ []) (hall : ∀ c ∈ w, c ∈ cs) :
    w ∈ (plusRegex (charClassRegex cs)).matches' := by
  cases w with
  | nil => exact absurd rfl hne
  | cons c tl =>
    rw [plusRegex, RegularExpression.matches'_mul, RegularExpression.matches'_star,
      Language.mem_mul]
    refine ⟨[c], ?_, tl, ?_, rfl⟩
    · exact (mem_charClassRegex_iff cs [c]).mpr ⟨c, hall c List.mem_cons_self, rfl⟩
    · rw [Language.mem_kstar]
      refine ⟨tl.map (fun x ↦ [x]), ?_, ?_⟩
      · clear hne hall
        induction tl with
        | nil => rfl
        | cons x xs ih =>
          rw [List.map_cons, List.flatten_cons, List.singleton_append, ← ih]
      · intro s hs
        rcases List.mem_map.mp hs with ⟨x, hx, rfl⟩
        exact (mem_charClassRegex_iff cs [x]).mpr ⟨x, hall x (List.mem_cons_of_mem c hx), rfl⟩

private theorem mem_numChars_of_isDigit {c : Char} (hc : c.isDigit = true) : c ∈ numChars := by
  simp only [Char.isDigit, Bool.and_eq_true, decide_eq_true_eq] at hc
  have h1 : 48 ≤ c.toNat := hc.1
  have h2 : c.toNat ≤ 57 := hc.2
  have hchar : c = Char.ofNat c.toNat := (Char.ofNat_toNat c).symm
  rw [hchar]
  have hval : c.toNat ∈ [48, 49, 50, 51, 52, 53, 54, 55, 56, 57] := by
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    omega
  rcases List.mem_cons.mp hval with h | h
  · rw [h]; decide
  rcases List.mem_cons.mp h with h | h
  · rw [h]; decide
  rcases List.mem_cons.mp h with h | h
  · rw [h]; decide
  rcases List.mem_cons.mp h with h | h
  · rw [h]; decide
  rcases List.mem_cons.mp h with h | h
  · rw [h]; decide
  rcases List.mem_cons.mp h with h | h
  · rw [h]; decide
  rcases List.mem_cons.mp h with h | h
  · rw [h]; decide
  rcases List.mem_cons.mp h with h | h
  · rw [h]; decide
  rcases List.mem_cons.mp h with h | h
  · rw [h]; decide
  · simp only [List.mem_singleton] at h
    rw [h]; decide

private theorem formatUnsignedDecimal_ne_nil (m s : ℕ) :
    formatUnsignedDecimal m s ≠ [] := by
  by_cases hs : s = 0
  · rw [hs, formatUnsignedDecimal_zero]
    exact Nat.toDecimal_ne_nil m
  · by_cases hlt : s < (Nat.toDecimal m).length
    · rw [formatUnsignedDecimal_of_lt hs hlt]
      simp
    · rw [formatUnsignedDecimal_of_le hs (Nat.le_of_not_lt hlt)]
      simp

private theorem formatUnsignedDecimal_all_numChars (m s : ℕ) :
    ∀ c ∈ formatUnsignedDecimal m s, c ∈ numChars := by
  intro c hc
  by_cases hs : s = 0
  · rw [hs, formatUnsignedDecimal_zero] at hc
    exact mem_numChars_of_isDigit (Nat.isDigit_of_mem_toDecimal hc)
  · by_cases hlt : s < (Nat.toDecimal m).length
    · rw [formatUnsignedDecimal_of_lt hs hlt] at hc
      rcases List.mem_append.mp hc with htake | hcons
      · exact mem_numChars_of_isDigit
          (Nat.isDigit_of_mem_toDecimal (List.mem_of_mem_take htake))
      · rcases List.mem_cons.mp hcons with rfl | hdrop
        · decide
        · exact mem_numChars_of_isDigit
            (Nat.isDigit_of_mem_toDecimal (List.mem_of_mem_drop hdrop))
    · rw [formatUnsignedDecimal_of_le hs (Nat.le_of_not_lt hlt)] at hc
      simp only [List.cons_append, List.mem_cons, List.mem_append] at hc
      rcases hc with rfl | rfl | hrep | hdec
      · decide
      · decide
      · rw [(List.mem_replicate.mp hrep).2]
        decide
      · exact mem_numChars_of_isDigit (Nat.isDigit_of_mem_toDecimal hdec)

/-- Every formatted `DecimalOperand` matches the numerical-operand regex `[\d\.\-]+`
(`main.tex:243`). -/
theorem formatDecimal_mem_numTokenRegex (o : DecimalOperand) :
    o.formatDecimal ∈ numTokenRegex.matches' := by
  apply mem_plusRegex_of_all_mem
  · cases hneg : o.neg
    · rw [DecimalOperand.formatDecimal_of_neg_false hneg]
      exact formatUnsignedDecimal_ne_nil o.mantissa o.scale
    · rw [DecimalOperand.formatDecimal_of_neg_true hneg]
      simp
  · intro c hc
    cases hneg : o.neg
    · rw [DecimalOperand.formatDecimal_of_neg_false hneg] at hc
      exact formatUnsignedDecimal_all_numChars o.mantissa o.scale c hc
    · rw [DecimalOperand.formatDecimal_of_neg_true hneg] at hc
      rcases List.mem_cons.mp hc with rfl | hrest
      · decide
      · exact formatUnsignedDecimal_all_numChars o.mantissa o.scale c hrest

/-- Regex-match invariance for individual stego operands (`main.tex:243`): embedding bits via
`embedOperand` always yields a decimal string still matched by `numTokenRegex`. -/
theorem embedOperand_formatDecimal_mem_numTokenRegex (o : DecimalOperand) (p : ℚ) (n : ℕ)
    (s : Cslib.BitString n) :
    (embedOperand o p n s).formatDecimal ∈ numTokenRegex.matches' :=
  formatDecimal_mem_numTokenRegex (embedOperand o p n s)

/-- Format a sequence of `DecimalOperand`s followed by PDF operator name `op` and delimiter `d`
as a PDF stream command string. -/
def formatOperatorInvocation (ops : List DecimalOperand) (op : List Char) (d : Char) :
    List Char :=
  (ops.flatMap fun o ↦ o.formatDecimal ++ [' ']) ++ op ++ [d]

private theorem mem_pow_operand_ws (ops : List DecimalOperand) :
    (ops.flatMap fun o ↦ o.formatDecimal ++ [' ']) ∈
      ((numTokenRegex * plusRegex (charClassRegex wsChars)) ^ ops.length).matches' := by
  induction ops with
  | nil =>
    simp [RegularExpression.matches'_pow]
  | cons o rest ih =>
    rw [RegularExpression.matches'_pow] at ih ⊢
    simp only [List.flatMap_cons, List.length_cons, pow_succ']
    refine ⟨o.formatDecimal ++ [' '], ?_, rest.flatMap fun o ↦ o.formatDecimal ++ [' '], ih, rfl⟩
    rw [RegularExpression.matches'_mul]
    refine ⟨o.formatDecimal, formatDecimal_mem_numTokenRegex o, [' '], ?_, rfl⟩
    exact mem_plusRegex_of_all_mem (by simp) (fun c hc ↦ by
      rw [List.mem_singleton.mp hc]
      decide)

/-- Every formatted PDF operator invocation with `a ≤ ops.length ≤ b` operands and valid
delimiter `d ∈ delimChars` matches `(operatorSeqRegex a b op).matches'` (`main.tex:236`). -/
theorem formatOperatorInvocation_mem_operatorSeqRegex (ops : List DecimalOperand)
    (a b : ℕ) (ha : a ≤ ops.length) (hb : ops.length ≤ b) (op : List Char)
    {d : Char} (hd : d ∈ delimChars) :
    formatOperatorInvocation ops op d ∈ (operatorSeqRegex a b op).matches' := by
  rw [formatOperatorInvocation, operatorSeqRegex, RegularExpression.matches'_mul,
    RegularExpression.matches'_mul, Language.mem_mul]
  refine ⟨(ops.flatMap fun o ↦ o.formatDecimal ++ [' ']) ++ op, ?_, [d], ?_, rfl⟩
  · rw [Language.mem_mul]
    refine ⟨ops.flatMap fun o ↦ o.formatDecimal ++ [' '], ?_, op,
      mem_exactStringRegex_self op, rfl⟩
    rw [repeatRangeRegex, RegularExpression.mem_sum_matches']
    refine ⟨(numTokenRegex * plusRegex (charClassRegex wsChars)) ^ ops.length, ?_,
      mem_pow_operand_ws ops⟩
    refine List.mem_map.mpr ⟨ops.length, ?_, rfl⟩
    rw [List.mem_range']
    refine ⟨ops.length - a, ?_, by omega⟩
    omega
  · exact (mem_charClassRegex_iff delimChars [d]).mpr ⟨d, hd, rfl⟩

/-- End-to-end regex-match invariance under stream LSB embedding (`main.tex:184, 236`):
replacing a PDF operator's cover operands with their stego counterparts produced by `embedStream`
preserves membership in `(operatorSeqRegex a b op).matches'`. -/
theorem formatOperatorInvocation_embedStream_mem_operatorSeqRegex
    (items : List (DecimalOperand × EmbedParam)) (msg : List Bool)
    (a b : ℕ) (ha : a ≤ items.length) (hb : items.length ≤ b) (op : List Char)
    {d : Char} (hd : d ∈ delimChars) :
    formatOperatorInvocation (embedStream items msg) op d ∈ (operatorSeqRegex a b op).matches' := by
  apply formatOperatorInvocation_mem_operatorSeqRegex
  · rw [embedStream_length]; exact ha
  · rw [embedStream_length]; exact hb
  · exact hd

/-! ### Section 5 Case Study Exact Arithmetic Summary (`main.tex:299-327`) -/

/-- Exact arithmetic verification of the Section 5 case-study byte counts and rates
(`main.tex:300-325`): embedding the 335,872-byte payload into the 22,491,828-byte Adobe PDF 1.7
specification (capacity 464,007 bytes; uncompressed 30,840,706 → 32,284,996 bytes; compressed
22,491,828 → 22,909,867 bytes). -/
theorem case_study_arithmetic_summary :
    let coverComp : ℕ := 22491828
    let coverDecomp : ℕ := 30840706
    let stegDecomp : ℕ := 32284996
    let stegComp : ℕ := 22909867
    let payload : ℕ := 335872
    let capacity : ℕ := 464007
    let incDecomp := stegDecomp - coverDecomp
    let incComp := stegComp - coverComp
    payload ≤ capacity ∧
      incDecomp = 1444290 ∧
      incComp = 418039 ∧
      (206 : ℚ) / 10000 ≤ (capacity : ℚ) / coverComp ∧
      (capacity : ℚ) / coverComp < 207 / 10000 ∧
      (2325 : ℚ) / 10000 ≤ (payload : ℚ) / incDecomp ∧
      (payload : ℚ) / incDecomp < 2326 / 10000 ∧
      (8034 : ℚ) / 10000 ≤ (payload : ℚ) / incComp ∧
      (payload : ℚ) / incComp < 8035 / 10000 ∧
      (468 : ℚ) / 10000 ≤ (incDecomp : ℚ) / coverDecomp ∧
      (incDecomp : ℚ) / coverDecomp < 469 / 10000 ∧
      (185 : ℚ) / 10000 ≤ (incComp : ℚ) / coverComp ∧
      (incComp : ℚ) / coverComp < 186 / 10000 := by
  norm_num

end

end Papers.arxiv_2405_00865
