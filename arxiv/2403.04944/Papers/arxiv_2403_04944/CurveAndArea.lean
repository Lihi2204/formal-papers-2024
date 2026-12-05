module

/- Source paper attribution (adapted work):
   Adapted from Maja Petrovic, Branko Malesevic (https://arxiv.org/abs/2403.04944); copyright
   (c) 2024 the author(s), CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties. Modifications: formalized in Lean 4; no endorsement implied. See
   Papers/arxiv_2403_04944/README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Maja Petrović and Branko Malešević,
"The area of Hügelschäffer curves via Taylor series", arXiv:2403.04944 (v1),
https://arxiv.org/abs/2403.04944. Original paper copyright (c) 2024 Maja Petrović and Branko
Malešević (figures: (c) First Author), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See Papers/arxiv_2403_04944/README.md.
-/

public import TauCeti.Analysis.Green.Examples.CurveArea.SignedArea
public import TauCeti.Analysis.SpecialFunctions.EllipticIntegral.Legendre
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Hügelschäffer Curves and Exact Elliptic-Integral Area Formulas

This module formalizes Sections 1 and 2 of Maja Petrović and Branko Malešević,
*"The area of Hügelschäffer curves via Taylor series"*, `arXiv:2403.04944v1`.

For positive real parameters $a, b, w > 0$ with $w \neq a$, the Hügelschäffer algebraic cubic curve
$$\mathcal{F} : 2 w x y^2 + b^2 x^2 + (a^2 + w^2) y^2 - a^2 b^2 = 0$$
decomposes into a disjoint union $\mathcal{F} = \mathcal{F}_{\mathrm{egg}} \cup
\mathcal{F}_{\mathrm{hyp}}$ of a closed egg-shaped oval over $[-a, a]$ and a two-branch hyperbolic
part over $(-\infty, \gamma)$ with vertical asymptote $\gamma = -(a^2 + w^2) / (2 w) < -a$.
Introducing the unified shape parameter $q = 1$ for $w \le a$ and $q = a / w$ for $w > a$, both
non-degenerate regimes $w < a$ and $w > a$ are unified by the curve $\mathcal{F}_q$ and its
explicit two-circle trigonometric parametrization $P_t = (x(t), y(t))$ for $t \in [0, 2\pi]$.

We establish two canonical geometric bridges for the area functional
$\mathcal{A}_{q,\mathrm{egg}} = -2 \int_0^\pi y(t) x'(t)\,dt$:
1. it equals the Green's-theorem signed area `TauCeti.signedArea` of the closed complex curve
   $t \mapsto x(t) + i y(t)$ over $[0, 2\pi]$; and
2. it equals the two-dimensional Lebesgue area `MeasureTheory.volume.real` of the planar region
   bounded by $\mathcal{F}_{q,\mathrm{egg}}$ over $[-a, a]$.

Evaluating the auxiliary elliptic integrals $I_1, I_2, I_3$ on $[0, \pi/2]$ and $J_1, J_2, J_3$ on
$[\pi/2, \pi]$ via explicit antiderivatives yields the closed-form formula for
$\mathcal{A}_{q,\mathrm{egg}}$ in terms of Legendre's complete elliptic integrals $\mathbf{K}(k)$
and $\mathbf{E}(k)$ at modulus $k = q^2 w / a \in (0, 1)$, together with the algebraic difference
identities for $\mathcal{A}_{q,2} - \mathcal{A}_{q,1}$.

## Main declarations

- `HugelschafferCurve.cubicPoly`, `HugelschafferCurve.curveLocus`, `HugelschafferCurve.asymptote`,
  `HugelschafferCurve.eggLocus`, `HugelschafferCurve.hypLocus`: defining polynomial, zero locus,
  asymptote $\gamma$, and egg/hyperbolic branch loci of $\mathcal{F}$.
- `HugelschafferCurve.curveLocus_eq_eggLocus_union_hypLocus`,
  `HugelschafferCurve.disjoint_eggLocus_hypLocus`: disjoint decomposition
  $\mathcal{F} = \mathcal{F}_{\mathrm{egg}} \cup \mathcal{F}_{\mathrm{hyp}}$.
- `HugelschafferCurve.extremumAbscissa`, `HugelschafferCurve.shapeParam`,
  `HugelschafferCurve.shapeParam_eq_sqrt_min_max`,
  `HugelschafferCurve.extremumAbscissa_eq_neg_sq_mul`: extremum abscissa $u$, shape parameter $q$,
  min/max radical formula, and relation $u = -q^2 w$.
- `HugelschafferCurve.unifiedCubicPoly`, `HugelschafferCurve.unifiedCurveLocus`,
  `HugelschafferCurve.unifiedCubicPoly_coeff_ratio_iff`,
  `HugelschafferCurve.unifiedCurveLocus_eq_curveLocus_iff`,
  `HugelschafferCurve.unifiedCurveLocus_shapeParam`,
  `HugelschafferCurve.unifiedCurveLocus_eq_union`: unified curve $\mathcal{F}_q$, coefficient-ratio
  and locus characterizations of $\mathcal{F}_q = \mathcal{F}$, and decomposition into
  $\mathcal{F}_{q,\mathrm{egg}} \cup \mathcal{F}_{q,\mathrm{hyp}}$.
- `HugelschafferCurve.circle1`, `HugelschafferCurve.circle2`, `HugelschafferCurve.eggX`,
  `HugelschafferCurve.eggY`, `HugelschafferCurve.eggPoint`,
  `HugelschafferCurve.eggPoint_mem_unifiedEggLocus`, `HugelschafferCurve.upperEggArc`,
  `HugelschafferCurve.lowerEggArc`, `HugelschafferCurve.arcL1`, `HugelschafferCurve.arcL2`,
  `HugelschafferCurve.upperEggArc_eq_arcL1_union_arcL2`, `HugelschafferCurve.disjoint_arcL1_arcL2`:
  generating circles $\mathcal{K}_1, \mathcal{K}_2$, egg parametrization, and upper-arc partition
  $\mathcal{F}_{q,\mathrm{egg}}^+ = \ell_1 \cup \ell_2$.
- `HugelschafferCurve.eggModulus`, `HugelschafferCurve.eggAreaIntegral`,
  `HugelschafferCurve.eggAreaPart2`, `HugelschafferCurve.eggAreaPart1`,
  `HugelschafferCurve.signedArea_eggComplexCurve`, `HugelschafferCurve.volume_real_eggRegion`:
  elliptic modulus $k = q^2 w / a$, parametric area integrals, and canonical bridges to
  `TauCeti.signedArea` and `MeasureTheory.volume.real`.
- `HugelschafferCurve.integralI1`, `HugelschafferCurve.integralI2`, `HugelschafferCurve.integralI3`,
  `HugelschafferCurve.integralJ1`, `HugelschafferCurve.integralJ2`, `HugelschafferCurve.integralJ3`:
  auxiliary trigonometric and elliptic integrals and their closed-form evaluations.
- `HugelschafferCurve.eggAreaIntegral_eq_legendre`,
  `HugelschafferCurve.eggAreaIntegral_eq_legendre_of_lt`,
  `HugelschafferCurve.volume_real_eggRegion_eq_legendre`,
  `HugelschafferCurve.eggAreaPart2_sub_eggAreaPart1`: exact elliptic-integral formula for the egg
  area and algebraic formulas for $\mathcal{A}_{q,2} - \mathcal{A}_{q,1}$.

## Source correspondence

Formalizes Sections 1–2 (lines 91–668) of `arXiv:2403.04944v1`
(`PrePrint_arXiv-The_area_of_Hugelschaffer_curves_via_Taylor_series.TeX`):
- `\label{F}` (line 95): `HugelschafferCurve.cubicPoly`, `HugelschafferCurve.curveLocus`.
- `\label{UnionF}` and asymptote characterization (lines 100–110):
  `HugelschafferCurve.asymptote`, `HugelschafferCurve.asymptote_lt_neg_iff`,
  `HugelschafferCurve.eggLocus`, `HugelschafferCurve.hypLocus`,
  `HugelschafferCurve.curveLocus_eq_eggLocus_union_hypLocus`,
  `HugelschafferCurve.disjoint_eggLocus_hypLocus`.
- `\label{Uu}`, `\label{QUu}`, `\label{UuN}` (lines 136–172):
  `HugelschafferCurve.extremumAbscissa`, `HugelschafferCurve.shapeParam`,
  `HugelschafferCurve.shapeParam_eq_sqrt_min_max`, `HugelschafferCurve.shapeParam_mem_Ioc`,
  `HugelschafferCurve.extremumAbscissa_eq_neg_sq_mul`.
- `\label{Fq}`, `\label{Eq}`, Eq. (8), `\label{UnionFq}` (lines 201–238):
  `HugelschafferCurve.unifiedCubicPoly`, `HugelschafferCurve.unifiedCurveLocus`,
  `HugelschafferCurve.unifiedCubicPoly_coeff_ratio_iff`,
  `HugelschafferCurve.unifiedCurveLocus_eq_curveLocus_iff`,
  `HugelschafferCurve.unifiedCurveLocus_shapeParam`,
  `HugelschafferCurve.unifiedCurveLocus_eq_union`.
- Eq. (10), `\label{11}`, Eq. (12) (lines 244–314):
  `HugelschafferCurve.circle1`, `HugelschafferCurve.circle2`, `HugelschafferCurve.eggX`,
  `HugelschafferCurve.eggY`, `HugelschafferCurve.eggPoint`,
  `HugelschafferCurve.eggPoint_mem_unifiedEggLocus`,
  `HugelschafferCurve.upperEggArc_eq_arcL1_union_arcL2`, `HugelschafferCurve.disjoint_arcL1_arcL2`.
- Eqs. (13)–(14), `\label{povrs_2}`, `\label{povrs_1}` (lines 346–379):
  `HugelschafferCurve.eggAreaIntegral`, `HugelschafferCurve.eggAreaPart2`,
  `HugelschafferCurve.eggAreaPart1`, `HugelschafferCurve.eggAreaIntegral_eq_add`,
  `HugelschafferCurve.signedArea_eggComplexCurve`, `HugelschafferCurve.volume_real_eggRegion`.
- Eqs. (17)–(31) (lines 402–615):
  `HugelschafferCurve.integralI1_eq`, `HugelschafferCurve.integralI2_eq`,
  `HugelschafferCurve.integralI3_eq`, `HugelschafferCurve.eggAreaPart2_eq_legendre`,
  `HugelschafferCurve.integralJ1_eq`, `HugelschafferCurve.integralJ2_eq`,
  `HugelschafferCurve.integralJ3_eq`, `HugelschafferCurve.eggAreaPart1_eq_legendre`.
- `\label{A1&A2}`, `\label{prethodna}` (lines 623–656):
  `HugelschafferCurve.eggAreaIntegral_eq_legendre_of_lt`,
  `HugelschafferCurve.eggAreaIntegral_eq_legendre`,
  `HugelschafferCurve.volume_real_eggRegion_eq_legendre`,
  `HugelschafferCurve.eggAreaPart2_sub_eggAreaPart1_eq_mul_eggModulus`,
  `HugelschafferCurve.eggAreaPart2_sub_eggAreaPart1`,
  `HugelschafferCurve.eggAreaPart2_sub_eggAreaPart1_of_lt`,
  `HugelschafferCurve.eggAreaPart2_sub_eggAreaPart1_of_gt`.
-/

public section

noncomputable section

namespace Papers.arxiv_2403_04944.HugelschafferCurve

open MeasureTheory Real Set intervalIntegral
open scoped Real Interval

/-! ### 1.1 Algebraic Hügelschäffer curve and branch decomposition -/

/-- Defining cubic polynomial $2 w x y^2 + b^2 x^2 + (a^2 + w^2) y^2 - a^2 b^2$ of the
Hügelschäffer curve $\mathcal{F}$ at a planar point $p = (x, y)$. -/
def cubicPoly (a b w : ℝ) (p : ℝ × ℝ) : ℝ :=
  2 * w * p.1 * p.2 ^ 2 + b ^ 2 * p.1 ^ 2 + (a ^ 2 + w ^ 2) * p.2 ^ 2 - a ^ 2 * b ^ 2

theorem cubicPoly_def (a b w : ℝ) (p : ℝ × ℝ) :
    cubicPoly a b w p =
      2 * w * p.1 * p.2 ^ 2 + b ^ 2 * p.1 ^ 2 + (a ^ 2 + w ^ 2) * p.2 ^ 2 - a ^ 2 * b ^ 2 := (rfl)

/-- Planar zero locus $\mathcal{F} = \{p \in \mathbb{R}^2 \mid \text{cubicPoly}(a,b,w,p) = 0\}$
of the Hügelschäffer cubic curve. -/
def curveLocus (a b w : ℝ) : Set (ℝ × ℝ) := {p | cubicPoly a b w p = 0}

theorem curveLocus_def (a b w : ℝ) : curveLocus a b w = {p | cubicPoly a b w p = 0} := (rfl)

@[simp, grind =]
theorem mem_curveLocus {a b w : ℝ} {p : ℝ × ℝ} :
    p ∈ curveLocus a b w ↔ cubicPoly a b w p = 0 := Iff.rfl

/-- Vertical asymptote abscissa $\gamma = -(a^2 + w^2) / (2 w)$ separating the hyperbolic branches
of the Hügelschäffer curve from its egg-shaped oval. -/
def asymptote (a w : ℝ) : ℝ := -(a ^ 2 + w ^ 2) / (2 * w)

theorem asymptote_def (a w : ℝ) : asymptote a w = -(a ^ 2 + w ^ 2) / (2 * w) := (rfl)

/-- For $w > 0$, the asymptote $\gamma = -(a^2 + w^2) / (2 w)$ lies strictly to the left of $-a$
if and only if $(a - w)^2 > 0$. -/
theorem asymptote_lt_neg_iff {a w : ℝ} (hw : 0 < w) :
    asymptote a w < -a ↔ (a - w) ^ 2 > 0 := by
  rw [asymptote_def, div_lt_iff₀ (by positivity : 0 < 2 * w)]
  constructor <;> intro h <;> linarith [show (a - w) ^ 2 = a ^ 2 - 2 * a * w + w ^ 2 by ring]

/-- For $w > 0$, the asymptote satisfies $\gamma \le -a$. -/
theorem asymptote_le_neg {a w : ℝ} (hw : 0 < w) : asymptote a w ≤ -a := by
  rw [asymptote_def, div_le_iff₀ (by positivity : 0 < 2 * w)]
  nlinarith [sq_nonneg (a - w)]

/-- Egg-shaped part $\mathcal{F}_{\mathrm{egg}}$ of the Hügelschäffer curve over $[-a, a]$. -/
def eggLocus (a b w : ℝ) : Set (ℝ × ℝ) := {p ∈ curveLocus a b w | p.1 ∈ Icc (-a) a}

theorem eggLocus_def (a b w : ℝ) :
    eggLocus a b w = {p ∈ curveLocus a b w | p.1 ∈ Icc (-a) a} := (rfl)

@[simp, grind =]
theorem mem_eggLocus {a b w : ℝ} {p : ℝ × ℝ} :
    p ∈ eggLocus a b w ↔ cubicPoly a b w p = 0 ∧ p.1 ∈ Icc (-a) a := Iff.rfl

/-- Hyperbolic part $\mathcal{F}_{\mathrm{hyp}}$ of the Hügelschäffer curve over
$(-\infty, \gamma)$. -/
def hypLocus (a b w : ℝ) : Set (ℝ × ℝ) := {p ∈ curveLocus a b w | p.1 < asymptote a w}

theorem hypLocus_def (a b w : ℝ) :
    hypLocus a b w = {p ∈ curveLocus a b w | p.1 < asymptote a w} := (rfl)

@[simp, grind =]
theorem mem_hypLocus {a b w : ℝ} {p : ℝ × ℝ} :
    p ∈ hypLocus a b w ↔ cubicPoly a b w p = 0 ∧ p.1 < asymptote a w := Iff.rfl

/-- For $a, b, w > 0$, the Hügelschäffer cubic curve decomposes into its egg-shaped part over
$[-a, a]$ and its hyperbolic part over $(-\infty, \gamma)$:
$\mathcal{F} = \mathcal{F}_{\mathrm{egg}} \cup \mathcal{F}_{\mathrm{hyp}}$. -/
theorem curveLocus_eq_eggLocus_union_hypLocus {a b w : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hw : 0 < w) :
    curveLocus a b w = eggLocus a b w ∪ hypLocus a b w := by
  ext p
  simp only [mem_curveLocus, mem_union, mem_eggLocus, mem_hypLocus, mem_Icc]
  refine ⟨fun hp ↦ ?_, fun hp ↦ hp.elim And.left And.left⟩
  have hfac : (2 * w * p.1 + a ^ 2 + w ^ 2) * p.2 ^ 2 = b ^ 2 * (a ^ 2 - p.1 ^ 2) := by
    linarith [cubicPoly_def a b w p]
  rcases lt_or_ge p.1 (-a) with hlt | hge
  · right
    refine ⟨hp, ?_⟩
    have hrhs : b ^ 2 * (a ^ 2 - p.1 ^ 2) < 0 :=
      mul_neg_of_pos_of_neg (sq_pos_of_pos hb) (by nlinarith)
    have hcoeff : 2 * w * p.1 + a ^ 2 + w ^ 2 < 0 := by
      by_contra! hnn
      linarith [mul_nonneg hnn (sq_nonneg p.2)]
    rw [asymptote_def, lt_div_iff₀ (by positivity : 0 < 2 * w)]
    linarith
  · rcases le_or_gt p.1 a with hle | hgt
    · exact Or.inl ⟨hp, hge, hle⟩
    · exfalso
      have hrhs : b ^ 2 * (a ^ 2 - p.1 ^ 2) < 0 :=
        mul_neg_of_pos_of_neg (sq_pos_of_pos hb) (by nlinarith)
      linarith [mul_nonneg (by nlinarith : 0 ≤ 2 * w * p.1 + a ^ 2 + w ^ 2) (sq_nonneg p.2)]

/-- For $w > 0$, the egg-shaped part $\mathcal{F}_{\mathrm{egg}}$ and the hyperbolic part
$\mathcal{F}_{\mathrm{hyp}}$ are disjoint. -/
theorem disjoint_eggLocus_hypLocus {a b w : ℝ} (hw : 0 < w) :
    Disjoint (eggLocus a b w) (hypLocus a b w) := by
  rw [disjoint_left]
  rintro p ⟨-, hx, -⟩ ⟨-, hlt⟩
  linarith [asymptote_le_neg (a := a) hw]

/-! ### 1.2 Extremum abscissa and unifying shape parameter -/

/-- Abscissa $u$ at which the Hügelschäffer egg curve attains its vertical extrema over $[-a, a]$:
$u = -w$ when $w \le a$ and $u = -a^2 / w$ when $a < w$. -/
def extremumAbscissa (a w : ℝ) : ℝ := if w ≤ a then -w else -a ^ 2 / w

theorem extremumAbscissa_def (a w : ℝ) :
    extremumAbscissa a w = if w ≤ a then -w else -a ^ 2 / w := (rfl)

/-- When $w \le a$, the extremum abscissa is $u = -w$. -/
theorem extremumAbscissa_of_le {a w : ℝ} (h : w ≤ a) : extremumAbscissa a w = -w := by
  simp [extremumAbscissa_def, h]

/-- In case (I) ($w < a$), the extremum abscissa is $u = -w$. -/
theorem extremumAbscissa_of_lt {a w : ℝ} (h : w < a) : extremumAbscissa a w = -w :=
  extremumAbscissa_of_le h.le

/-- In case (II) ($a < w$), the extremum abscissa is $u = -a^2 / w$. -/
theorem extremumAbscissa_of_gt {a w : ℝ} (h : a < w) : extremumAbscissa a w = -a ^ 2 / w := by
  simp [extremumAbscissa_def, not_le_of_gt h]

/-- Unifying shape parameter $q$ of the Hügelschäffer curve: $q = 1$ when $w \le a$ and
$q = a / w$ when $a < w$. -/
def shapeParam (a w : ℝ) : ℝ := if w ≤ a then 1 else a / w

theorem shapeParam_def (a w : ℝ) : shapeParam a w = if w ≤ a then 1 else a / w := (rfl)

/-- When $w \le a$, the shape parameter is $q = 1$. -/
theorem shapeParam_of_le {a w : ℝ} (h : w ≤ a) : shapeParam a w = 1 := by
  simp [shapeParam_def, h]

/-- In case (I) ($w < a$), the shape parameter is $q = 1$. -/
theorem shapeParam_of_lt {a w : ℝ} (h : w < a) : shapeParam a w = 1 := shapeParam_of_le h.le

/-- In case (II) ($a < w$), the shape parameter is $q = a / w$. -/
theorem shapeParam_of_gt {a w : ℝ} (h : a < w) : shapeParam a w = a / w := by
  simp [shapeParam_def, not_le_of_gt h]

/-- Radical min/max representation of the shape parameter for $a, w > 0$:
$q = \frac{\sqrt{a}}{\sqrt{w}} \frac{\min(\sqrt{a}, \sqrt{w})}{\max(\sqrt{a}, \sqrt{w})}$. -/
theorem shapeParam_eq_sqrt_min_max {a w : ℝ} (ha : 0 < a) (hw : 0 < w) :
    shapeParam a w = √a / √w * (min √a √w / max √a √w) := by
  have hsa : 0 < √a := Real.sqrt_pos.mpr ha
  have hsw : 0 < √w := Real.sqrt_pos.mpr hw
  rcases le_or_gt w a with h | h
  · have hsle : √w ≤ √a := Real.sqrt_le_sqrt h
    rw [shapeParam_of_le h, min_eq_right hsle, max_eq_left hsle]
    field_simp [hsa.ne', hsw.ne']
  · have hslt : √a < √w := Real.sqrt_lt_sqrt ha.le h
    rw [shapeParam_of_gt h, min_eq_left hslt.le, max_eq_right hslt.le, div_mul_div_comm,
      Real.mul_self_sqrt ha.le, Real.mul_self_sqrt hw.le]

/-- For $a, w > 0$, the shape parameter $q$ is strictly positive. -/
theorem shapeParam_pos {a w : ℝ} (ha : 0 < a) (hw : 0 < w) : 0 < shapeParam a w := by
  rcases le_or_gt w a with h | h
  · rw [shapeParam_of_le h]; exact one_pos
  · rw [shapeParam_of_gt h]; exact div_pos ha hw

/-- For $w > 0$, the shape parameter satisfies $q \le 1$. -/
theorem shapeParam_le_one {a w : ℝ} (hw : 0 < w) : shapeParam a w ≤ 1 := by
  rcases le_or_gt w a with h | h
  · rw [shapeParam_of_le h]
  · rw [shapeParam_of_gt h, div_le_one hw]; exact h.le

/-- For $a, w > 0$, the shape parameter lies in $(0, 1]$. -/
theorem shapeParam_mem_Ioc {a w : ℝ} (ha : 0 < a) (hw : 0 < w) : shapeParam a w ∈ Ioc 0 1 :=
  ⟨shapeParam_pos ha hw, shapeParam_le_one hw⟩

/-- For $w > 0$, the extremum abscissa and shape parameter satisfy $u = -q^2 w$. -/
theorem extremumAbscissa_eq_neg_sq_mul {a w : ℝ} (hw : 0 < w) :
    extremumAbscissa a w = -(shapeParam a w) ^ 2 * w := by
  rcases le_or_gt w a with h | h
  · rw [extremumAbscissa_of_le h, shapeParam_of_le h]; ring
  · rw [extremumAbscissa_of_gt h, shapeParam_of_gt h]; field_simp [hw.ne']

/-! ### 1.3 Unified cubic curve $\mathcal{F}_q$ and locus equivalence -/

/-- Defining cubic polynomial $2 q^2 w x y^2 + q^2 b^2 x^2 + (a^2 + q^4 w^2) y^2 - a^2 b^2 q^2$
of the unified Hügelschäffer curve $\mathcal{F}_q$ at $p = (x, y)$. -/
def unifiedCubicPoly (a b w q : ℝ) (p : ℝ × ℝ) : ℝ :=
  2 * q ^ 2 * w * p.1 * p.2 ^ 2 + q ^ 2 * b ^ 2 * p.1 ^ 2 +
    (a ^ 2 + q ^ 4 * w ^ 2) * p.2 ^ 2 - a ^ 2 * b ^ 2 * q ^ 2

theorem unifiedCubicPoly_def (a b w q : ℝ) (p : ℝ × ℝ) :
    unifiedCubicPoly a b w q p =
      2 * q ^ 2 * w * p.1 * p.2 ^ 2 + q ^ 2 * b ^ 2 * p.1 ^ 2 +
        (a ^ 2 + q ^ 4 * w ^ 2) * p.2 ^ 2 - a ^ 2 * b ^ 2 * q ^ 2 := (rfl)

private lemma unifiedCubicPoly_eq_add_factor (a b w q : ℝ) (p : ℝ × ℝ) :
    unifiedCubicPoly a b w q p =
      q ^ 2 * cubicPoly a b w p + (q ^ 2 - 1) * (q ^ 2 * w ^ 2 - a ^ 2) * p.2 ^ 2 := by
  rw [unifiedCubicPoly_def, cubicPoly_def]; ring

/-- Planar zero locus $\mathcal{F}_q = \{p \in \mathbb{R}^2 \mid
\text{unifiedCubicPoly}(a,b,w,q,p) = 0\}$. -/
def unifiedCurveLocus (a b w q : ℝ) : Set (ℝ × ℝ) := {p | unifiedCubicPoly a b w q p = 0}

theorem unifiedCurveLocus_def (a b w q : ℝ) :
    unifiedCurveLocus a b w q = {p | unifiedCubicPoly a b w q p = 0} := (rfl)

@[simp, grind =]
theorem mem_unifiedCurveLocus {a b w q : ℝ} {p : ℝ × ℝ} :
    p ∈ unifiedCurveLocus a b w q ↔ unifiedCubicPoly a b w q p = 0 := Iff.rfl

/-- Vertical asymptote $\gamma_q = -(a^2 + q^4 w^2) / (2 q^2 w)$ of the unified curve
$\mathcal{F}_q$. -/
def unifiedAsymptote (a w q : ℝ) : ℝ := -(a ^ 2 + q ^ 4 * w ^ 2) / (2 * q ^ 2 * w)

theorem unifiedAsymptote_def (a w q : ℝ) :
    unifiedAsymptote a w q = -(a ^ 2 + q ^ 4 * w ^ 2) / (2 * q ^ 2 * w) := (rfl)

/-- Egg-shaped part $\mathcal{F}_{q,\mathrm{egg}}$ of the unified curve $\mathcal{F}_q$ over
$[-a, a]$. -/
def unifiedEggLocus (a b w q : ℝ) : Set (ℝ × ℝ) :=
  {p ∈ unifiedCurveLocus a b w q | p.1 ∈ Icc (-a) a}

theorem unifiedEggLocus_def (a b w q : ℝ) :
    unifiedEggLocus a b w q = {p ∈ unifiedCurveLocus a b w q | p.1 ∈ Icc (-a) a} := (rfl)

@[simp, grind =]
theorem mem_unifiedEggLocus {a b w q : ℝ} {p : ℝ × ℝ} :
    p ∈ unifiedEggLocus a b w q ↔ unifiedCubicPoly a b w q p = 0 ∧ p.1 ∈ Icc (-a) a := Iff.rfl

/-- Hyperbolic part $\mathcal{F}_{q,\mathrm{hyp}}$ of the unified curve $\mathcal{F}_q$ over
$(-\infty, \gamma_q)$. -/
def unifiedHypLocus (a b w q : ℝ) : Set (ℝ × ℝ) :=
  {p ∈ unifiedCurveLocus a b w q | p.1 < unifiedAsymptote a w q}

theorem unifiedHypLocus_def (a b w q : ℝ) :
    unifiedHypLocus a b w q =
      {p ∈ unifiedCurveLocus a b w q | p.1 < unifiedAsymptote a w q} := (rfl)

@[simp, grind =]
theorem mem_unifiedHypLocus {a b w q : ℝ} {p : ℝ × ℝ} :
    p ∈ unifiedHypLocus a b w q ↔
      unifiedCubicPoly a b w q p = 0 ∧ p.1 < unifiedAsymptote a w q := Iff.rfl

/-- For $a, b, w > 0$, proportionality of all four monomial coefficients of $\mathcal{F}_q$ and
$\mathcal{F}$ holds if and only if $(q^2 - 1)(q^2 w^2 - a^2) = 0$. -/
theorem unifiedCubicPoly_coeff_ratio_iff {a b w q : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hw : 0 < w) :
    (2 * q ^ 2 * w / (2 * w) = q ^ 2 * b ^ 2 / b ^ 2 ∧
      q ^ 2 * b ^ 2 / b ^ 2 = (a ^ 2 + q ^ 4 * w ^ 2) / (a ^ 2 + w ^ 2) ∧
      (a ^ 2 + q ^ 4 * w ^ 2) / (a ^ 2 + w ^ 2) = a ^ 2 * b ^ 2 * q ^ 2 / (a ^ 2 * b ^ 2)) ↔
      (q ^ 2 - 1) * (q ^ 2 * w ^ 2 - a ^ 2) = 0 := by
  have haw : a ^ 2 + w ^ 2 ≠ 0 := (add_pos (sq_pos_of_pos ha) (sq_pos_of_pos hw)).ne'
  have ha' : a ≠ 0 := ha.ne'
  have hb' : b ≠ 0 := hb.ne'
  have hw' : w ≠ 0 := hw.ne'
  have h1 : 2 * q ^ 2 * w / (2 * w) = q ^ 2 := by field_simp
  have h2 : q ^ 2 * b ^ 2 / b ^ 2 = q ^ 2 := by field_simp
  have h4 : a ^ 2 * b ^ 2 * q ^ 2 / (a ^ 2 * b ^ 2) = q ^ 2 := by field_simp
  rw [h1, h2, h4]
  constructor
  · rintro ⟨-, hmid, -⟩
    rw [eq_div_iff haw] at hmid
    linarith [show (q ^ 2 - 1) * (q ^ 2 * w ^ 2 - a ^ 2) =
      a ^ 2 + q ^ 4 * w ^ 2 - q ^ 2 * (a ^ 2 + w ^ 2) by ring]
  · intro hfac
    have hmid : (a ^ 2 + q ^ 4 * w ^ 2) / (a ^ 2 + w ^ 2) = q ^ 2 := by
      rw [div_eq_iff haw]
      linarith [show (q ^ 2 - 1) * (q ^ 2 * w ^ 2 - a ^ 2) =
        a ^ 2 + q ^ 4 * w ^ 2 - q ^ 2 * (a ^ 2 + w ^ 2) by ring]
    exact ⟨rfl, hmid.symm, hmid⟩

/-- For $a, b, w, q > 0$, the unified zero locus $\mathcal{F}_q$ coincides with $\mathcal{F}$
if and only if $(q^2 - 1)(q^2 w^2 - a^2) = 0$. -/
theorem unifiedCurveLocus_eq_curveLocus_iff {a b w q : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hw : 0 < w) (hq : 0 < q) :
    unifiedCurveLocus a b w q = curveLocus a b w ↔
      (q ^ 2 - 1) * (q ^ 2 * w ^ 2 - a ^ 2) = 0 := by
  constructor
  · intro hEq
    have haw : 0 < a ^ 2 + w ^ 2 := add_pos (sq_pos_of_pos ha) (sq_pos_of_pos hw)
    let y₀ : ℝ := a * b / √(a ^ 2 + w ^ 2)
    have hy₀_pos : 0 < y₀ := div_pos (mul_pos ha hb) (Real.sqrt_pos.mpr haw)
    have hy₀_sq : y₀ ^ 2 = a ^ 2 * b ^ 2 / (a ^ 2 + w ^ 2) := by
      dsimp only [y₀]; rw [div_pow, mul_pow, Real.sq_sqrt haw.le]
    have hp₀_mem : (0, y₀) ∈ curveLocus a b w := by
      rw [mem_curveLocus, cubicPoly_def]; simp only [hy₀_sq]; field_simp [haw.ne']; ring
    have hp₀_uni : unifiedCubicPoly a b w q (0, y₀) = 0 := by
      rwa [← mem_unifiedCurveLocus, hEq]
    rw [unifiedCubicPoly_eq_add_factor, mem_curveLocus.mp hp₀_mem, mul_zero, zero_add] at hp₀_uni
    exact (mul_eq_zero.mp hp₀_uni).resolve_right (pow_ne_zero 2 hy₀_pos.ne')
  · intro hfac
    ext p
    rw [mem_unifiedCurveLocus, mem_curveLocus, unifiedCubicPoly_eq_add_factor, hfac, zero_mul,
      add_zero, mul_eq_zero]
    exact ⟨fun h ↦ h.resolve_left (pow_ne_zero 2 hq.ne'), Or.inr⟩

/-- For $w > 0$, the unifying shape parameter $q = \text{shapeParam}(a, w)$ satisfies the locus
compatibility equation $(q^2 - 1)(q^2 w^2 - a^2) = 0$. -/
theorem shapeParam_sq_sub_one_mul_eq_zero {a w : ℝ} (hw : 0 < w) :
    ((shapeParam a w) ^ 2 - 1) * ((shapeParam a w) ^ 2 * w ^ 2 - a ^ 2) = 0 := by
  rcases le_or_gt w a with h | h
  · rw [shapeParam_of_le h]; ring
  · rw [shapeParam_of_gt h]
    have h2 : (a / w) ^ 2 * w ^ 2 - a ^ 2 = 0 := by field_simp [hw.ne']; ring
    rw [h2, mul_zero]

/-- For $a, w > 0$, the unified asymptote at $q = \text{shapeParam}(a, w)$ equals $\gamma$:
$\gamma_q = \gamma$. -/
theorem unifiedAsymptote_shapeParam {a w : ℝ} (ha : 0 < a) (hw : 0 < w) :
    unifiedAsymptote a w (shapeParam a w) = asymptote a w := by
  have hq : 0 < shapeParam a w := shapeParam_pos ha hw
  have hfac := shapeParam_sq_sub_one_mul_eq_zero (a := a) hw
  rw [unifiedAsymptote_def, asymptote_def, div_eq_div_iff (by positivity) (by positivity)]
  linear_combination -2 * w * hfac

/-- For $a, b, w > 0$, the unified curve $\mathcal{F}_q$ at $q = \text{shapeParam}(a, w)$ coincides
with the Hügelschäffer curve $\mathcal{F}$. -/
theorem unifiedCurveLocus_shapeParam {a b w : ℝ} (ha : 0 < a) (hb : 0 < b) (hw : 0 < w) :
    unifiedCurveLocus a b w (shapeParam a w) = curveLocus a b w :=
  (unifiedCurveLocus_eq_curveLocus_iff ha hb hw (shapeParam_pos ha hw)).mpr
    (shapeParam_sq_sub_one_mul_eq_zero hw)

/-- For $a, b, w > 0$, the unified egg locus at $q = \text{shapeParam}(a, w)$ coincides with
$\mathcal{F}_{\mathrm{egg}}$. -/
theorem unifiedEggLocus_shapeParam {a b w : ℝ} (ha : 0 < a) (hb : 0 < b) (hw : 0 < w) :
    unifiedEggLocus a b w (shapeParam a w) = eggLocus a b w := by
  rw [unifiedEggLocus_def, eggLocus_def, unifiedCurveLocus_shapeParam ha hb hw]

/-- For $a, b, w > 0$, the unified hyperbolic locus at $q = \text{shapeParam}(a, w)$ coincides with
$\mathcal{F}_{\mathrm{hyp}}$. -/
theorem unifiedHypLocus_shapeParam {a b w : ℝ} (ha : 0 < a) (hb : 0 < b) (hw : 0 < w) :
    unifiedHypLocus a b w (shapeParam a w) = hypLocus a b w := by
  rw [unifiedHypLocus_def, hypLocus_def, unifiedCurveLocus_shapeParam ha hb hw,
    unifiedAsymptote_shapeParam ha hw]

/-- Rescaling identity $\text{unifiedCubicPoly}(a, b, w, q, p) = \text{cubicPoly}(a, q b, q^2 w, p)$
relating the unified cubic polynomial to `cubicPoly`. -/
theorem unifiedCubicPoly_eq_cubicPoly (a b w q : ℝ) (p : ℝ × ℝ) :
    unifiedCubicPoly a b w q p = cubicPoly a (q * b) (q ^ 2 * w) p := by
  rw [unifiedCubicPoly_def, cubicPoly_def]; ring

/-- For $a, b, w, q > 0$, the unified curve decomposes into its egg-shaped part over $[-a, a]$ and
its hyperbolic part over $(-\infty, \gamma_q)$:
$\mathcal{F}_q = \mathcal{F}_{q,\mathrm{egg}} \cup \mathcal{F}_{q,\mathrm{hyp}}$. -/
theorem unifiedCurveLocus_eq_union {a b w q : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hw : 0 < w) (hq : 0 < q) :
    unifiedCurveLocus a b w q = unifiedEggLocus a b w q ∪ unifiedHypLocus a b w q := by
  have hL : unifiedCurveLocus a b w q = curveLocus a (q * b) (q ^ 2 * w) := by
    ext p; simp only [mem_unifiedCurveLocus, mem_curveLocus, unifiedCubicPoly_eq_cubicPoly]
  have hA : unifiedAsymptote a w q = asymptote a (q ^ 2 * w) := by
    rw [unifiedAsymptote_def, asymptote_def]; ring
  rw [unifiedEggLocus_def, unifiedHypLocus_def, hL, hA, ← eggLocus_def, ← hypLocus_def]
  exact curveLocus_eq_eggLocus_union_hypLocus ha (mul_pos hq hb) (mul_pos (sq_pos_of_pos hq) hw)

/-- For $w, q > 0$, the unified egg locus and unified hyperbolic locus are disjoint. -/
theorem disjoint_unifiedEggLocus_unifiedHypLocus {a b w q : ℝ} (hw : 0 < w) (hq : 0 < q) :
    Disjoint (unifiedEggLocus a b w q) (unifiedHypLocus a b w q) := by
  have hL : unifiedCurveLocus a b w q = curveLocus a (q * b) (q ^ 2 * w) := by
    ext p; simp only [mem_unifiedCurveLocus, mem_curveLocus, unifiedCubicPoly_eq_cubicPoly]
  have hA : unifiedAsymptote a w q = asymptote a (q ^ 2 * w) := by
    rw [unifiedAsymptote_def, asymptote_def]; ring
  rw [unifiedEggLocus_def, unifiedHypLocus_def, hL, hA, ← eggLocus_def, ← hypLocus_def]
  exact disjoint_eggLocus_hypLocus (mul_pos (sq_pos_of_pos hq) hw)

/-! ### 1.4 Two-circle construction, egg parametrization, and arc decomposition -/

/-- First generating circle $\mathcal{K}_1(t) = (a \cos t, a \sin t)$ centered at the origin with
radius $a$. -/
def circle1 (a t : ℝ) : ℝ × ℝ := (a * Real.cos t, a * Real.sin t)

theorem circle1_def (a t : ℝ) : circle1 a t = (a * Real.cos t, a * Real.sin t) := (rfl)

@[simp]
theorem circle1_sq_add_sq (a t : ℝ) : (circle1 a t).1 ^ 2 + (circle1 a t).2 ^ 2 = a ^ 2 := by
  rw [circle1_def]; linear_combination a ^ 2 * Real.sin_sq_add_cos_sq t

/-- Second generating circle $\mathcal{K}_2(t) = (-q^2 w + q b \cos t, q b \sin t)$ centered at
$(-q^2 w, 0)$ with radius $q b$. -/
def circle2 (b w q t : ℝ) : ℝ × ℝ := (-q ^ 2 * w + q * b * Real.cos t, q * b * Real.sin t)

theorem circle2_def (b w q t : ℝ) :
    circle2 b w q t = (-q ^ 2 * w + q * b * Real.cos t, q * b * Real.sin t) := (rfl)

@[simp]
theorem circle2_shifted_sq_add_sq (b w q t : ℝ) :
    ((circle2 b w q t).1 + q ^ 2 * w) ^ 2 + (circle2 b w q t).2 ^ 2 = (q * b) ^ 2 := by
  rw [circle2_def]; linear_combination (q * b) ^ 2 * Real.sin_sq_add_cos_sq t

/-- Parametric abscissa $x(t) = -q^2 w \sin^2 t + \cos t \sqrt{a^2 - q^4 w^2 \sin^2 t}$ of the
egg-shaped curve $\mathcal{F}_{q,\mathrm{egg}}$. -/
def eggX (a w q t : ℝ) : ℝ :=
  -q ^ 2 * w * Real.sin t ^ 2 + Real.cos t * √(a ^ 2 - q ^ 4 * w ^ 2 * Real.sin t ^ 2)

theorem eggX_def (a w q t : ℝ) :
    eggX a w q t =
      -q ^ 2 * w * Real.sin t ^ 2 + Real.cos t * √(a ^ 2 - q ^ 4 * w ^ 2 * Real.sin t ^ 2) := (rfl)

/-- Parametric ordinate $y(t) = q b \sin t$ of the egg-shaped curve
$\mathcal{F}_{q,\mathrm{egg}}$. -/
def eggY (b q t : ℝ) : ℝ := q * b * Real.sin t

theorem eggY_def (b q t : ℝ) : eggY b q t = q * b * Real.sin t := (rfl)

/-- Parametric point $P_t = (x(t), y(t))$ on the egg-shaped curve
$\mathcal{F}_{q,\mathrm{egg}}$. -/
def eggPoint (a b w q t : ℝ) : ℝ × ℝ := (eggX a w q t, eggY b q t)

theorem eggPoint_def (a b w q t : ℝ) : eggPoint a b w q t = (eggX a w q t, eggY b q t) := (rfl)

@[simp, grind =]
theorem eggPoint_fst (a b w q t : ℝ) : (eggPoint a b w q t).1 = eggX a w q t := (rfl)

@[simp, grind =]
theorem eggPoint_snd (a b w q t : ℝ) : (eggPoint a b w q t).2 = eggY b q t := (rfl)

private lemma eggRadicand_nonneg {a w q : ℝ} (ha : 0 ≤ a) (hqw0 : 0 ≤ q ^ 2 * w)
    (hqwa : q ^ 2 * w ≤ a) (t : ℝ) :
    0 ≤ a ^ 2 - q ^ 4 * w ^ 2 * Real.sin t ^ 2 := by
  have hu2 : q ^ 4 * w ^ 2 ≤ a ^ 2 := by nlinarith
  nlinarith [Real.sin_sq_le_one t, sq_nonneg (Real.sin t), sq_nonneg (q ^ 2 * w), ha]

/-- Every point $P_t = (x(t), y(t))$ of the egg parametrization lies on the unified egg locus
$\mathcal{F}_{q,\mathrm{egg}}$ when $0 < a$ and $0 \le q^2 w \le a$. -/
theorem eggPoint_mem_unifiedEggLocus {a b w q : ℝ}
    (ha : 0 < a) (hqw0 : 0 ≤ q ^ 2 * w) (hqwa : q ^ 2 * w ≤ a) (t : ℝ) :
    eggPoint a b w q t ∈ unifiedEggLocus a b w q := by
  rw [mem_unifiedEggLocus, unifiedCubicPoly_def, eggPoint_fst, eggPoint_snd, mem_Icc]
  set S : ℝ := √(a ^ 2 - q ^ 4 * w ^ 2 * Real.sin t ^ 2)
  have hS_sq : S ^ 2 = a ^ 2 - q ^ 4 * w ^ 2 * Real.sin t ^ 2 :=
    Real.sq_sqrt (eggRadicand_nonneg ha.le hqw0 hqwa t)
  have hquad : (eggX a w q t) ^ 2 + 2 * q ^ 2 * w * (eggX a w q t) * Real.sin t ^ 2 +
      (a ^ 2 + q ^ 4 * w ^ 2) * Real.sin t ^ 2 - a ^ 2 = 0 := by
    calc (eggX a w q t) ^ 2 + 2 * q ^ 2 * w * (eggX a w q t) * Real.sin t ^ 2 +
          (a ^ 2 + q ^ 4 * w ^ 2) * Real.sin t ^ 2 - a ^ 2
        = Real.cos t ^ 2 * S ^ 2 - q ^ 4 * w ^ 2 * Real.sin t ^ 4 +
            (a ^ 2 + q ^ 4 * w ^ 2) * Real.sin t ^ 2 - a ^ 2 := by rw [eggX_def]; ring
      _ = 0 := by rw [hS_sq, Real.cos_sq']; ring
  refine ⟨?_, ?_, ?_⟩
  · rw [eggY_def]; linear_combination q ^ 2 * b ^ 2 * hquad
  · have hdiff : (a - q ^ 2 * w * Real.sin t ^ 2) ^ 2 - (Real.cos t * S) ^ 2 =
        (a - q ^ 2 * w) ^ 2 * Real.sin t ^ 2 := by
      rw [mul_pow, hS_sq, Real.cos_sq']; ring
    have hsub_nn : 0 ≤ a - q ^ 2 * w * Real.sin t ^ 2 := by
      nlinarith [Real.sin_sq_le_one t, sq_nonneg (Real.sin t)]
    have habs : |Real.cos t * S| ≤ a - q ^ 2 * w * Real.sin t ^ 2 := by
      simpa [abs_of_nonneg hsub_nn] using sq_le_sq.mp
        (by nlinarith [sq_nonneg (a - q ^ 2 * w), sq_nonneg (Real.sin t)] :
          (Real.cos t * S) ^ 2 ≤ (a - q ^ 2 * w * Real.sin t ^ 2) ^ 2)
    rw [eggX_def]; linarith [neg_abs_le (Real.cos t * S)]
  · have hdiff : (a + q ^ 2 * w * Real.sin t ^ 2) ^ 2 - (Real.cos t * S) ^ 2 =
        (a + q ^ 2 * w) ^ 2 * Real.sin t ^ 2 := by
      rw [mul_pow, hS_sq, Real.cos_sq']; ring
    have hadd_nn : 0 ≤ a + q ^ 2 * w * Real.sin t ^ 2 := by nlinarith [sq_nonneg (Real.sin t)]
    have habs : |Real.cos t * S| ≤ a + q ^ 2 * w * Real.sin t ^ 2 := by
      simpa [abs_of_nonneg hadd_nn] using sq_le_sq.mp
        (by nlinarith [sq_nonneg (a + q ^ 2 * w), sq_nonneg (Real.sin t)] :
          (Real.cos t * S) ^ 2 ≤ (a + q ^ 2 * w * Real.sin t ^ 2) ^ 2)
    rw [eggX_def]; linarith [le_abs_self (Real.cos t * S)]

/-- At $t = 0$, the egg parametrization starts at the right vertex $P_0 = (a, 0)$. -/
theorem eggPoint_zero {a b w q : ℝ} (ha : 0 ≤ a) : eggPoint a b w q 0 = (a, 0) := by
  ext <;> simp [eggPoint_def, eggX_def, eggY_def, Real.sqrt_sq ha]

/-- At $t = \pi$, the egg parametrization reaches the left vertex $P_\pi = (-a, 0)$. -/
theorem eggPoint_pi {a b w q : ℝ} (ha : 0 ≤ a) : eggPoint a b w q π = (-a, 0) := by
  ext <;> simp [eggPoint_def, eggX_def, eggY_def, Real.sqrt_sq ha]

/-- At $t = 2\pi$, the egg parametrization returns to the right vertex $P_{2\pi} = (a, 0)$. -/
theorem eggPoint_two_pi {a b w q : ℝ} (ha : 0 ≤ a) : eggPoint a b w q (2 * π) = (a, 0) := by
  ext <;> simp [eggPoint_def, eggX_def, eggY_def, Real.sqrt_sq ha]

/-- At $t = \pi / 2$, the egg parametrization attains the upper extremum point
$P_{\pi/2} = (-q^2 w, q b)$. -/
@[simp]
theorem eggPoint_pi_div_two (a b w q : ℝ) : eggPoint a b w q (π / 2) = (-q ^ 2 * w, q * b) := by
  ext <;> simp [eggPoint_def, eggX_def, eggY_def]

/-- For $w > 0$ and $q = \text{shapeParam}(a, w)$, the abscissa of $P_{\pi/2}$ equals the extremum
abscissa $u$. -/
theorem eggPoint_pi_div_two_fst_shapeParam {a b w : ℝ} (hw : 0 < w) :
    (eggPoint a b w (shapeParam a w) (π / 2)).1 = extremumAbscissa a w := by
  rw [eggPoint_pi_div_two, extremumAbscissa_eq_neg_sq_mul hw]

/-- Upper egg arc $\mathcal{F}_{q,\mathrm{egg}}^+ = \{P_t \mid t \in [0, \pi]\}$. -/
def upperEggArc (a b w q : ℝ) : Set (ℝ × ℝ) := eggPoint a b w q '' Icc 0 π

theorem upperEggArc_def (a b w q : ℝ) : upperEggArc a b w q = eggPoint a b w q '' Icc 0 π := (rfl)

/-- Lower egg arc $\mathcal{F}_{q,\mathrm{egg}}^- = \{P_t \mid t \in [\pi, 2\pi]\}$. -/
def lowerEggArc (a b w q : ℝ) : Set (ℝ × ℝ) := eggPoint a b w q '' Icc π (2 * π)

theorem lowerEggArc_def (a b w q : ℝ) :
    lowerEggArc a b w q = eggPoint a b w q '' Icc π (2 * π) := (rfl)

/-- Right upper sub-arc $\ell_2 = \{P_t \mid t \in [0, \pi/2)\}$. -/
def arcL2 (a b w q : ℝ) : Set (ℝ × ℝ) := eggPoint a b w q '' Ico 0 (π / 2)

theorem arcL2_def (a b w q : ℝ) : arcL2 a b w q = eggPoint a b w q '' Ico 0 (π / 2) := (rfl)

/-- Left upper sub-arc $\ell_1 = \{P_t \mid t \in [\pi/2, \pi]\}$. -/
def arcL1 (a b w q : ℝ) : Set (ℝ × ℝ) := eggPoint a b w q '' Icc (π / 2) π

theorem arcL1_def (a b w q : ℝ) : arcL1 a b w q = eggPoint a b w q '' Icc (π / 2) π := (rfl)

/-- Decomposition of the upper egg arc into left and right portions:
$\mathcal{F}_{q,\mathrm{egg}}^+ = \ell_1 \cup \ell_2$. -/
theorem upperEggArc_eq_arcL1_union_arcL2 (a b w q : ℝ) :
    upperEggArc a b w q = arcL1 a b w q ∪ arcL2 a b w q := by
  rw [upperEggArc_def, arcL1_def, arcL2_def, union_comm, ← image_union,
    Ico_union_Icc_eq_Icc (by positivity : (0 : ℝ) ≤ π / 2) (by linarith [Real.pi_pos])]

/-- Disjointness of the upper sub-arcs $\ell_1$ and $\ell_2$ when $0 < a$, $0 < b$, $0 < q$, and
$0 \le q^2 w \le a$. -/
theorem disjoint_arcL1_arcL2 {a b w q : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hq : 0 < q) (hqw0 : 0 ≤ q ^ 2 * w) (hqwa : q ^ 2 * w ≤ a) :
    Disjoint (arcL1 a b w q) (arcL2 a b w q) := by
  rw [disjoint_left]
  rintro p ⟨t₁, ht₁, rfl⟩ ⟨t₂, ht₂, hEq⟩
  have hy : eggY b q t₁ = eggY b q t₂ := congrArg Prod.snd hEq.symm
  have hx : eggX a w q t₁ = eggX a w q t₂ := congrArg Prod.fst hEq.symm
  have hsin : Real.sin t₁ = Real.sin t₂ :=
    mul_left_cancel₀ (mul_ne_zero hq.ne' hb.ne') (by simpa [eggY_def] using hy)
  rw [eggX_def, eggX_def, hsin] at hx
  have hrad_pos : 0 < a ^ 2 - q ^ 4 * w ^ 2 * Real.sin t₂ ^ 2 := by
    have hs_lt : Real.sin t₂ ^ 2 < 1 :=
      TauCeti.sin_sq_lt_one_of_abs_lt (by rw [abs_of_nonneg ht₂.1]; exact ht₂.2)
    have hu2 : q ^ 4 * w ^ 2 ≤ a ^ 2 := by nlinarith
    nlinarith [sq_pos_of_pos ha, sq_nonneg (Real.sin t₂)]
  have hS_pos : 0 < √(a ^ 2 - q ^ 4 * w ^ 2 * Real.sin t₂ ^ 2) := Real.sqrt_pos.mpr hrad_pos
  have hcos_eq : Real.cos t₁ = Real.cos t₂ :=
    mul_right_cancel₀ hS_pos.ne' (by linarith)
  have hcos₁ : Real.cos t₁ ≤ 0 := Real.cos_nonpos_of_pi_div_two_le_of_le ht₁.1
    (by linarith [ht₁.2, Real.pi_pos])
  have hcos₂ : 0 < Real.cos t₂ := Real.cos_pos_of_mem_Ioo
    ⟨by linarith [ht₂.1, Real.pi_pos], ht₂.2⟩
  linarith

/-! ### 2.1 Elliptic modulus, parametric area integrals, and canonical area bridges -/

/-- Elliptic modulus $k = q^2 w / a$ governing the area of $\mathcal{F}_{q,\mathrm{egg}}$. -/
def eggModulus (a w q : ℝ) : ℝ := q ^ 2 * w / a

theorem eggModulus_def (a w q : ℝ) : eggModulus a w q = q ^ 2 * w / a := (rfl)

/-- In case (I) ($w < a$), the elliptic modulus at $q = \text{shapeParam}(a, w)$ is $w / a$. -/
theorem eggModulus_of_lt {a w : ℝ} (h : w < a) :
    eggModulus a w (shapeParam a w) = w / a := by
  rw [eggModulus_def, shapeParam_of_lt h, one_pow, one_mul]

/-- In case (II) ($a < w$), the elliptic modulus at $q = \text{shapeParam}(a, w)$ is $a / w$. -/
theorem eggModulus_of_gt {a w : ℝ} (h : a < w) :
    eggModulus a w (shapeParam a w) = a / w := by
  rw [eggModulus_def, shapeParam_of_gt h]
  rcases eq_or_ne a 0 with rfl | ha
  · simp
  · rcases eq_or_ne w 0 with rfl | hw
    · simp
    · field_simp

/-- For $a, w > 0$, the elliptic modulus $k = \text{eggModulus}(a, w, \text{shapeParam}(a, w))$ is
strictly positive. -/
theorem eggModulus_pos {a w : ℝ} (ha : 0 < a) (hw : 0 < w) :
    0 < eggModulus a w (shapeParam a w) :=
  div_pos (mul_pos (sq_pos_of_pos (shapeParam_pos ha hw)) hw) ha

/-- For $a, w > 0$ with $w \neq a$, the unifying parameter satisfies $q^2 w < a$. -/
theorem shapeParam_sq_mul_lt {a w : ℝ} (ha : 0 < a) (hw : 0 < w) (hne : w ≠ a) :
    (shapeParam a w) ^ 2 * w < a := by
  rcases lt_or_gt_of_ne hne with h | h
  · rw [shapeParam_of_lt h, one_pow, one_mul]; exact h
  · rw [shapeParam_of_gt h]
    calc (a / w) ^ 2 * w = a * (a / w) := by field_simp [hw.ne']
      _ < a * 1 := mul_lt_mul_of_pos_left ((div_lt_one hw).mpr h) ha
      _ = a := mul_one a

/-- For $a, w > 0$ with $w \neq a$, the elliptic modulus at $q = \text{shapeParam}(a, w)$ satisfies
$k < 1$. -/
theorem eggModulus_lt_one {a w : ℝ} (ha : 0 < a) (hw : 0 < w) (hne : w ≠ a) :
    eggModulus a w (shapeParam a w) < 1 :=
  (div_lt_one ha).mpr (shapeParam_sq_mul_lt ha hw hne)

/-- For $a, w > 0$ with $w \neq a$, the squared elliptic modulus at $q = \text{shapeParam}(a, w)$
satisfies $k^2 < 1$. -/
theorem eggModulus_sq_lt_one {a w : ℝ} (ha : 0 < a) (hw : 0 < w) (hne : w ≠ a) :
    (eggModulus a w (shapeParam a w)) ^ 2 < 1 := by
  nlinarith [eggModulus_pos ha hw, eggModulus_lt_one ha hw hne]

private lemma eggRadicand_pos {a w q : ℝ} (hqw0 : 0 ≤ q ^ 2 * w) (hqwa : q ^ 2 * w < a) (t : ℝ) :
    0 < a ^ 2 - q ^ 4 * w ^ 2 * Real.sin t ^ 2 := by
  have hu2 : q ^ 4 * w ^ 2 < a ^ 2 := by
    have := mul_self_lt_mul_self hqw0 hqwa
    linarith [show (q ^ 2 * w) * (q ^ 2 * w) = q ^ 4 * w ^ 2 by ring,
      show a * a = a ^ 2 by ring]
  nlinarith [Real.sin_sq_le_one t, sq_nonneg (Real.sin t), sq_nonneg (q ^ 2 * w)]

private lemma hasDerivAt_sin_sq (t : ℝ) :
    HasDerivAt (fun s ↦ Real.sin s ^ 2) (2 * Real.sin t * Real.cos t) t :=
  ((hasDerivAt_pow 2 (Real.sin t)).comp t (Real.hasDerivAt_sin t)).congr_deriv (by ring)

/-- Explicit derivative of the parametric abscissa $x(t)$ when $0 \le q^2 w < a$. -/
theorem hasDerivAt_eggX {a w q : ℝ} (hqw0 : 0 ≤ q ^ 2 * w) (hqwa : q ^ 2 * w < a) (t : ℝ) :
    HasDerivAt (eggX a w q)
      (-(2 * q ^ 2 * w * Real.sin t * Real.cos t +
        Real.sin t * √(a ^ 2 - q ^ 4 * w ^ 2 * Real.sin t ^ 2) +
        q ^ 4 * w ^ 2 * Real.sin t * Real.cos t ^ 2 /
          √(a ^ 2 - q ^ 4 * w ^ 2 * Real.sin t ^ 2))) t := by
  have hrad : 0 < a ^ 2 - q ^ 4 * w ^ 2 * Real.sin t ^ 2 := eggRadicand_pos hqw0 hqwa t
  have hS : 0 < √(a ^ 2 - q ^ 4 * w ^ 2 * Real.sin t ^ 2) := Real.sqrt_pos.mpr hrad
  have hterm1 := (hasDerivAt_sin_sq t).const_mul (-q ^ 2 * w)
  have hinner : HasDerivAt (fun s ↦ a ^ 2 - q ^ 4 * w ^ 2 * Real.sin s ^ 2)
      (0 - q ^ 4 * w ^ 2 * (2 * Real.sin t * Real.cos t)) t :=
    (hasDerivAt_const t (a ^ 2)).sub ((hasDerivAt_sin_sq t).const_mul (q ^ 4 * w ^ 2))
  have hterm2 := (Real.hasDerivAt_cos t).mul (hinner.sqrt hrad.ne')
  refine (hterm1.add hterm2).congr_deriv ?_
  field_simp [hS.ne']
  ring

/-- Closed-form expression for `deriv (eggX a w q) t` when $0 \le q^2 w < a$. -/
theorem deriv_eggX {a w q : ℝ} (hqw0 : 0 ≤ q ^ 2 * w) (hqwa : q ^ 2 * w < a) (t : ℝ) :
    deriv (eggX a w q) t =
      -(2 * q ^ 2 * w * Real.sin t * Real.cos t +
        Real.sin t * √(a ^ 2 - q ^ 4 * w ^ 2 * Real.sin t ^ 2) +
        q ^ 4 * w ^ 2 * Real.sin t * Real.cos t ^ 2 /
          √(a ^ 2 - q ^ 4 * w ^ 2 * Real.sin t ^ 2)) :=
  (hasDerivAt_eggX hqw0 hqwa t).deriv

private lemma hasDerivAt_deriv_eggX {a w q : ℝ} (hqw0 : 0 ≤ q ^ 2 * w) (hqwa : q ^ 2 * w < a)
    (t : ℝ) : HasDerivAt (eggX a w q) (deriv (eggX a w q) t) t :=
  (hasDerivAt_eggX hqw0 hqwa t).differentiableAt.hasDerivAt

private lemma continuous_deriv_eggX {a w q : ℝ} (hqw0 : 0 ≤ q ^ 2 * w) (hqwa : q ^ 2 * w < a) :
    Continuous (deriv (eggX a w q)) := by
  rw [funext (deriv_eggX hqw0 hqwa)]
  have hS_ne : ∀ t, √(a ^ 2 - q ^ 4 * w ^ 2 * Real.sin t ^ 2) ≠ 0 :=
    fun t ↦ (Real.sqrt_pos.mpr (eggRadicand_pos hqw0 hqwa t)).ne'
  fun_prop (disch := exact hS_ne _)

/-- Parametric area integral $\mathcal{A}_{q,\mathrm{egg}} = -2 \int_0^\pi y(t) x'(t)\,dt$ of the
surface bounded by $\mathcal{F}_{q,\mathrm{egg}}$. -/
def eggAreaIntegral (a b w q : ℝ) : ℝ :=
  -2 * ∫ t in (0 : ℝ)..π, eggY b q t * deriv (eggX a w q) t

theorem eggAreaIntegral_def (a b w q : ℝ) :
    eggAreaIntegral a b w q = -2 * ∫ t in (0 : ℝ)..π, eggY b q t * deriv (eggX a w q) t := (rfl)

/-- Reversed-interval form $\mathcal{A}_{q,\mathrm{egg}} = 2 \int_\pi^0 y(t) x'(t)\,dt$. -/
theorem eggAreaIntegral_eq_two_mul_integral_pi_zero (a b w q : ℝ) :
    eggAreaIntegral a b w q = 2 * ∫ t in π..(0 : ℝ), eggY b q t * deriv (eggX a w q) t := by
  rw [eggAreaIntegral_def, intervalIntegral.integral_symm]; ring

/-- Right-portion area integral $\mathcal{A}_{q,2} = -2 \int_0^{\pi/2} y(t) x'(t)\,dt$. -/
def eggAreaPart2 (a b w q : ℝ) : ℝ :=
  -2 * ∫ t in (0 : ℝ)..(π / 2), eggY b q t * deriv (eggX a w q) t

theorem eggAreaPart2_def (a b w q : ℝ) :
    eggAreaPart2 a b w q = -2 * ∫ t in (0 : ℝ)..(π / 2), eggY b q t * deriv (eggX a w q) t := (rfl)

/-- Left-portion area integral $\mathcal{A}_{q,1} = -2 \int_{\pi/2}^\pi y(t) x'(t)\,dt$. -/
def eggAreaPart1 (a b w q : ℝ) : ℝ :=
  -2 * ∫ t in (π / 2)..π, eggY b q t * deriv (eggX a w q) t

theorem eggAreaPart1_def (a b w q : ℝ) :
    eggAreaPart1 a b w q = -2 * ∫ t in (π / 2)..π, eggY b q t * deriv (eggX a w q) t := (rfl)

/-- Additive decomposition $\mathcal{A}_{q,\mathrm{egg}} = \mathcal{A}_{q,2} + \mathcal{A}_{q,1}$
over $[0, \pi/2]$ and $[\pi/2, \pi]$ when $0 \le q^2 w < a$. -/
theorem eggAreaIntegral_eq_add {a b w q : ℝ} (hqw0 : 0 ≤ q ^ 2 * w) (hqwa : q ^ 2 * w < a) :
    eggAreaIntegral a b w q = eggAreaPart2 a b w q + eggAreaPart1 a b w q := by
  have hcont : Continuous fun t ↦ eggY b q t * deriv (eggX a w q) t :=
    (by unfold eggY; fun_prop : Continuous (eggY b q)).mul (continuous_deriv_eggX hqw0 hqwa)
  rw [eggAreaIntegral_def, eggAreaPart2_def, eggAreaPart1_def,
    ← intervalIntegral.integral_add_adjacent_intervals (hcont.intervalIntegrable 0 (π / 2))
      (hcont.intervalIntegrable (π / 2) π)]
  ring

/-- Complex-plane parametrization $\gamma(t) = x(t) + i y(t)$ of the closed egg curve
$\mathcal{F}_{q,\mathrm{egg}}$ on $[0, 2\pi]$. -/
def eggComplexCurve (a b w q t : ℝ) : ℂ := ⟨eggX a w q t, eggY b q t⟩

theorem eggComplexCurve_def (a b w q t : ℝ) :
    eggComplexCurve a b w q t = ⟨eggX a w q t, eggY b q t⟩ := (rfl)

/-- Green's-theorem bridge: for $0 \le q^2 w < a$, the signed area `TauCeti.signedArea` of the
closed curve `eggComplexCurve` over $[0, 2\pi]$ equals `eggAreaIntegral`. -/
theorem signedArea_eggComplexCurve {a b w q : ℝ} (hqw0 : 0 ≤ q ^ 2 * w) (hqwa : q ^ 2 * w < a) :
    TauCeti.signedArea (eggComplexCurve a b w q) 0 (2 * π) = eggAreaIntegral a b w q := by
  let x' : ℝ → ℝ := deriv (eggX a w q)
  let y' : ℝ → ℝ := fun t ↦ q * b * Real.cos t
  have hx : ∀ t, HasDerivAt (eggX a w q) (x' t) t := hasDerivAt_deriv_eggX hqw0 hqwa
  have hy : ∀ t, HasDerivAt (eggY b q) (y' t) t := fun t ↦
    (Real.hasDerivAt_sin t).const_mul (q * b)
  have hγ : ∀ t, HasDerivAt (eggComplexCurve a b w q) ⟨x' t, y' t⟩ t := fun t ↦ by
    have hmk : eggComplexCurve a b w q =
        fun s ↦ (eggX a w q s : ℂ) + (eggY b q s : ℂ) * Complex.I := by
      funext s; apply Complex.ext <;> simp [eggComplexCurve_def]
    rw [hmk]
    refine ((hx t).ofReal_comp.add ((hy t).ofReal_comp.mul_const Complex.I)).congr_deriv ?_
    apply Complex.ext <;> simp
  rw [TauCeti.signedArea_eq_of_ae_hasDerivAt (Filter.Eventually.of_forall fun t _ ↦ hγ t)]
  simp only [eggComplexCurve_def]
  have hx_cont : Continuous (eggX a w q) :=
    continuous_iff_continuousAt.mpr fun t ↦ (hx t).continuousAt
  have hx'_cont : Continuous x' := continuous_deriv_eggX hqw0 hqwa
  have hy_cont : Continuous (eggY b q) := by unfold eggY; fun_prop
  have hy'_cont : Continuous y' := by dsimp only [y']; fun_prop
  have hprod_int : ∫ t in (0 : ℝ)..(2 * π), (x' t * eggY b q t + eggX a w q t * y' t) = 0 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ (hx t).mul (hy t))
      (((hx'_cont.mul hy_cont).add (hx_cont.mul hy'_cont)).intervalIntegrable 0 (2 * π))]
    simp [eggY_def]
  have hsplit1 : ∫ t in (0 : ℝ)..(2 * π), (x' t * eggY b q t + eggX a w q t * y' t) =
      (∫ t in (0 : ℝ)..(2 * π), x' t * eggY b q t) +
        ∫ t in (0 : ℝ)..(2 * π), eggX a w q t * y' t :=
    intervalIntegral.integral_add
      ((hx'_cont.mul hy_cont).intervalIntegrable (μ := volume) 0 (2 * π))
      ((hx_cont.mul hy'_cont).intervalIntegrable (μ := volume) 0 (2 * π))
  have hsplit2 : ∫ t in (0 : ℝ)..(2 * π), (eggX a w q t * y' t - eggY b q t * x' t) =
      (∫ t in (0 : ℝ)..(2 * π), eggX a w q t * y' t) -
        ∫ t in (0 : ℝ)..(2 * π), eggY b q t * x' t :=
    intervalIntegral.integral_sub
      ((hx_cont.mul hy'_cont).intervalIntegrable (μ := volume) 0 (2 * π))
      ((hy_cont.mul hx'_cont).intervalIntegrable (μ := volume) 0 (2 * π))
  have hyx' : ∫ t in (0 : ℝ)..(2 * π), x' t * eggY b q t =
      ∫ t in (0 : ℝ)..(2 * π), eggY b q t * x' t :=
    intervalIntegral.integral_congr fun t _ ↦ mul_comm _ _
  have hsymm : ∫ t in π..(2 * π), eggY b q t * x' t =
      ∫ t in (0 : ℝ)..π, eggY b q t * x' t := by
    have heven : ∀ t, eggY b q (2 * π - t) * x' (2 * π - t) = eggY b q t * x' t := fun t ↦ by
      have hs : Real.sin (2 * π - t) = -Real.sin t := by
        rw [show 2 * π - t = -t + 2 * π by ring, Real.sin_add_two_pi, Real.sin_neg]
      have hc : Real.cos (2 * π - t) = Real.cos t := by
        rw [show 2 * π - t = -t + 2 * π by ring, Real.cos_add_two_pi, Real.cos_neg]
      simp only [eggY_def, x', deriv_eggX hqw0 hqwa, hs, hc, neg_sq]
      ring
    have hcomp := intervalIntegral.integral_comp_sub_left
      (fun t ↦ eggY b q t * x' t) (2 * π) (a := π) (b := 2 * π)
    rw [sub_self, show 2 * π - π = π by ring] at hcomp
    rw [← hcomp]
    exact intervalIntegral.integral_congr fun t _ ↦ (heven t).symm
  have hadj : (∫ t in (0 : ℝ)..π, eggY b q t * x' t) +
      (∫ t in π..(2 * π), eggY b q t * x' t) =
      ∫ t in (0 : ℝ)..(2 * π), eggY b q t * x' t :=
    intervalIntegral.integral_add_adjacent_intervals
      ((hy_cont.mul hx'_cont).intervalIntegrable (μ := volume) 0 π)
      ((hy_cont.mul hx'_cont).intervalIntegrable (μ := volume) π (2 * π))
  rw [hsplit2, eggAreaIntegral_def]
  linarith

/-- Compact planar region bounded by the egg curve $\mathcal{F}_{q,\mathrm{egg}}$ over $[-a, a]$. -/
def eggRegion (a b w q : ℝ) : Set (ℝ × ℝ) :=
  {p | p.1 ∈ Icc (-a) a ∧ unifiedCubicPoly a b w q p ≤ 0}

theorem eggRegion_def (a b w q : ℝ) :
    eggRegion a b w q = {p | p.1 ∈ Icc (-a) a ∧ unifiedCubicPoly a b w q p ≤ 0} := (rfl)

@[simp, grind =]
theorem mem_eggRegion {a b w q : ℝ} {p : ℝ × ℝ} :
    p ∈ eggRegion a b w q ↔ p.1 ∈ Icc (-a) a ∧ unifiedCubicPoly a b w q p ≤ 0 := Iff.rfl

/-- Lebesgue-area bridge: for $b, w, q > 0$ with $q^2 w < a$, the two-dimensional Lebesgue measure
`MeasureTheory.volume.real` of `eggRegion` equals `eggAreaIntegral`. -/
theorem volume_real_eggRegion {a b w q : ℝ}
    (hb : 0 < b) (hw : 0 < w) (hq : 0 < q) (hqwa : q ^ 2 * w < a) :
    MeasureTheory.volume.real (eggRegion a b w q) = eggAreaIntegral a b w q := by
  have hqw_pos : 0 < q ^ 2 * w := mul_pos (sq_pos_of_pos hq) hw
  have ha : 0 < a := hqw_pos.trans hqwa
  let D : ℝ → ℝ := fun x ↦ a ^ 2 + q ^ 4 * w ^ 2 + 2 * q ^ 2 * w * x
  let Y : ℝ → ℝ := fun x ↦ q * b * √(a ^ 2 - x ^ 2) / √(D x)
  have hD_pos : ∀ x ∈ Icc (-a) a, 0 < D x := fun x hx ↦ by
    dsimp only [D]
    nlinarith [sq_pos_of_pos (sub_pos.mpr hqwa), hx.1]
  have hY_nonneg : ∀ x ∈ Icc (-a) a, 0 ≤ Y x := fun x _ ↦ by dsimp only [Y]; positivity
  have hslice : ∀ x ∈ Icc (-a) a,
      Prod.mk x ⁻¹' eggRegion a b w q = Icc (-Y x) (Y x) := fun x hx ↦ by
    ext y
    simp only [mem_preimage, mem_eggRegion, mem_Icc]
    have hDx : 0 < D x := hD_pos x hx
    have hYx0 : 0 ≤ Y x := hY_nonneg x hx
    have hYsq : (Y x) ^ 2 = q ^ 2 * b ^ 2 * (a ^ 2 - x ^ 2) / D x := by
      dsimp only [Y]
      rw [div_pow, mul_pow, mul_pow, Real.sq_sqrt (by nlinarith [hx.1, hx.2]), Real.sq_sqrt hDx.le]
    have hpoly : unifiedCubicPoly a b w q (x, y) =
        D x * y ^ 2 - q ^ 2 * b ^ 2 * (a ^ 2 - x ^ 2) := by
      rw [unifiedCubicPoly_def]; dsimp only [D]; ring
    rw [hpoly]
    constructor
    · rintro ⟨-, hle⟩
      have hy2 : y ^ 2 ≤ (Y x) ^ 2 := by rw [hYsq, le_div_iff₀ hDx]; linarith
      exact abs_le.mp (by simpa [abs_of_nonneg hYx0] using sq_le_sq.mp hy2)
    · rintro ⟨hy1, hy2⟩
      refine ⟨hx, ?_⟩
      have habs : |y| ≤ Y x := abs_le.mpr ⟨hy1, hy2⟩
      have hy2' : y ^ 2 ≤ (Y x) ^ 2 := by
        simpa [abs_of_nonneg hYx0] using sq_le_sq.mpr (by simpa [abs_of_nonneg hYx0] using habs)
      rw [hYsq, le_div_iff₀ hDx] at hy2'
      linarith
  have hclosed : IsClosed (eggRegion a b w q) := by
    have hpoly_cont : Continuous (unifiedCubicPoly a b w q) := by
      unfold unifiedCubicPoly; fun_prop
    have heq : eggRegion a b w q =
        Prod.fst ⁻¹' Icc (-a) a ∩ {p | unifiedCubicPoly a b w q p ≤ 0} := by
      ext p; simp [eggRegion_def]
    rw [heq]
    exact (isClosed_Icc.preimage continuous_fst).inter (isClosed_le hpoly_cont continuous_const)
  have hprod : MeasureTheory.volume (eggRegion a b w q) =
      ∫⁻ x in Icc (-a) a, ENNReal.ofReal (2 * Y x) := by
    change (MeasureTheory.volume.prod MeasureTheory.volume) (eggRegion a b w q) = _
    rw [Measure.prod_apply hclosed.measurableSet, ← lintegral_indicator measurableSet_Icc]
    congr 1; ext x
    by_cases hx : x ∈ Icc (-a) a
    · rw [indicator_of_mem hx, hslice x hx, Real.volume_Icc]; ring_nf
    · rw [indicator_of_notMem hx, show Prod.mk x ⁻¹' eggRegion a b w q = ∅ by ext; simp [hx],
        measure_empty]
  have hY_cont : ContinuousOn (fun x ↦ 2 * Y x) (Icc (-a) a) :=
    continuousOn_const.mul ((continuousOn_const.mul
      (continuousOn_const.sub (continuousOn_id.pow 2)).sqrt).div
      (continuousOn_const.add (continuousOn_const.mul continuousOn_id)).sqrt
      fun x hx ↦ (Real.sqrt_pos.mpr (hD_pos x hx)).ne')
  have hint : IntegrableOn (fun x ↦ 2 * Y x) (Icc (-a) a) := hY_cont.integrableOn_Icc
  have hnn : 0 ≤ᵐ[MeasureTheory.volume.restrict (Icc (-a) a)] fun x ↦ 2 * Y x :=
    (ae_restrict_iff' measurableSet_Icc).mpr
      (Filter.Eventually.of_forall fun x hx ↦ mul_nonneg zero_le_two (hY_nonneg x hx))
  rw [Measure.real, hprod, ← ofReal_integral_eq_lintegral_ofReal hint hnn,
    ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Icc fun x hx ↦
      mul_nonneg zero_le_two (hY_nonneg x hx)),
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith : -a ≤ a)]
  have hcov := intervalIntegral.integral_comp_mul_deriv'
    (a := π) (b := 0) (f := eggX a w q) (f' := deriv (eggX a w q)) (g := fun x ↦ 2 * Y x)
    (fun t _ ↦ hasDerivAt_deriv_eggX hqw_pos.le hqwa t)
    (continuous_deriv_eggX hqw_pos.le hqwa).continuousOn
    (hY_cont.mono (by rintro _ ⟨t, -, rfl⟩
                      exact (eggPoint_mem_unifiedEggLocus (b := b) ha hqw_pos.le hqwa.le t).2))
  have hf_pi : eggX a w q π = -a := by
    simpa using congrArg Prod.fst (eggPoint_pi (b := b) (w := w) (q := q) ha.le)
  have hf_zero : eggX a w q 0 = a := by
    simpa using congrArg Prod.fst (eggPoint_zero (b := b) (w := w) (q := q) ha.le)
  rw [hf_pi, hf_zero] at hcov
  rw [← hcov, eggAreaIntegral_eq_two_mul_integral_pi_zero, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun t ht ↦ ?_
  rw [uIcc_of_ge Real.pi_pos.le] at ht
  simp only [Function.comp_apply]
  set S : ℝ := √(a ^ 2 - q ^ 4 * w ^ 2 * Real.sin t ^ 2)
  have hrad : 0 < a ^ 2 - q ^ 4 * w ^ 2 * Real.sin t ^ 2 := eggRadicand_pos hqw_pos.le hqwa t
  have hS_pos : 0 < S := Real.sqrt_pos.mpr hrad
  have hS_sq : S ^ 2 = a ^ 2 - q ^ 4 * w ^ 2 * Real.sin t ^ 2 := Real.sq_sqrt hrad.le
  have hsum_pos : 0 < S + q ^ 2 * w * Real.cos t := by
    have hdiff : S ^ 2 - (q ^ 2 * w * Real.cos t) ^ 2 = a ^ 2 - q ^ 4 * w ^ 2 := by
      rw [mul_pow, hS_sq, Real.cos_sq']; ring
    have habs : |q ^ 2 * w * Real.cos t| < S := by
      simpa [abs_of_pos hS_pos] using sq_lt_sq.mp
        (by nlinarith : (q ^ 2 * w * Real.cos t) ^ 2 < S ^ 2)
    linarith [neg_abs_le (q ^ 2 * w * Real.cos t)]
  have hD_eq : D (eggX a w q t) = (S + q ^ 2 * w * Real.cos t) ^ 2 := by
    dsimp only [D]
    rw [eggX_def, add_sq, mul_pow, mul_pow, hS_sq, Real.cos_sq']
    dsimp only [S]; ring
  have ha2_eq : a ^ 2 - (eggX a w q t) ^ 2 =
      ((S + q ^ 2 * w * Real.cos t) * Real.sin t) ^ 2 := by
    calc a ^ 2 - (eggX a w q t) ^ 2
        = a ^ 2 - q ^ 4 * w ^ 2 * Real.sin t ^ 4 +
            2 * q ^ 2 * w * Real.sin t ^ 2 * Real.cos t * S - Real.cos t ^ 2 * S ^ 2 := by
          rw [eggX_def]; dsimp only [S]; ring
      _ = ((S + q ^ 2 * w * Real.cos t) * Real.sin t) ^ 2 := by
          rw [mul_pow, add_sq, mul_pow, mul_pow, hS_sq, Real.cos_sq']; ring
  have hY_eval : Y (eggX a w q t) = eggY b q t := by
    dsimp only [Y]
    rw [hD_eq, ha2_eq, Real.sqrt_sq hsum_pos.le,
      Real.sqrt_sq (mul_nonneg hsum_pos.le (Real.sin_nonneg_of_mem_Icc ht)), eggY_def]
    field_simp [hsum_pos.ne']
  rw [hY_eval]
  ring

/-! ### 2.2 Auxiliary integrals $I_1, I_2, I_3$ and $J_1, J_2, J_3$ -/

/-- First auxiliary integral $I_1 = \int_0^{\pi/2} \sin^2 t \cos t\,dt$. -/
def integralI1 : ℝ := ∫ t in (0 : ℝ)..(π / 2), Real.sin t ^ 2 * Real.cos t

theorem integralI1_def : integralI1 = ∫ t in (0 : ℝ)..(π / 2), Real.sin t ^ 2 * Real.cos t := (rfl)

/-- Second auxiliary integral $I_2(k) = \int_0^{\pi/2} \sin^2 t \sqrt{1 - k^2 \sin^2 t}\,dt$. -/
def integralI2 (k : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..(π / 2), Real.sin t ^ 2 * √(1 - k ^ 2 * Real.sin t ^ 2)

theorem integralI2_def (k : ℝ) :
    integralI2 k = ∫ t in (0 : ℝ)..(π / 2), Real.sin t ^ 2 * √(1 - k ^ 2 * Real.sin t ^ 2) := (rfl)

/-- Third auxiliary integral
$I_3(k) = \int_0^{\pi/2} \frac{\sin^2 t \cos^2 t}{\sqrt{1 - k^2 \sin^2 t}}\,dt$. -/
def integralI3 (k : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..(π / 2), Real.sin t ^ 2 * Real.cos t ^ 2 / √(1 - k ^ 2 * Real.sin t ^ 2)

theorem integralI3_def (k : ℝ) :
    integralI3 k =
      ∫ t in (0 : ℝ)..(π / 2), Real.sin t ^ 2 * Real.cos t ^ 2 / √(1 - k ^ 2 * Real.sin t ^ 2) :=
  (rfl)

private lemma hasDerivAt_sin_cube_div_three (t : ℝ) :
    HasDerivAt (fun s ↦ Real.sin s ^ 3 / 3) (Real.sin t ^ 2 * Real.cos t) t :=
  (((hasDerivAt_pow 3 (Real.sin t)).comp t (Real.hasDerivAt_sin t)).div_const 3).congr_deriv
    (by ring)

/-- Exact evaluation $I_1 = 1 / 3$. -/
theorem integralI1_eq : integralI1 = 1 / 3 := by
  rw [integralI1_def, intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ ↦ hasDerivAt_sin_cube_div_three t)
    ((by fun_prop : Continuous fun t ↦ Real.sin t ^ 2 * Real.cos t).intervalIntegrable _ _)]
  simp

private lemma hasDerivAt_sin_mul_cos_mul_sqrt {k : ℝ} (hk1 : k ^ 2 < 1) (t : ℝ) :
    HasDerivAt (fun s ↦ Real.sin s * Real.cos s * √(1 - k ^ 2 * Real.sin s ^ 2))
      ((Real.cos t * Real.cos t + Real.sin t * (-Real.sin t)) * √(1 - k ^ 2 * Real.sin t ^ 2) +
        Real.sin t * Real.cos t *
          ((0 - k ^ 2 * (2 * Real.sin t * Real.cos t)) /
            (2 * √(1 - k ^ 2 * Real.sin t ^ 2)))) t := by
  have hΔ : 0 < 1 - k ^ 2 * Real.sin t ^ 2 := TauCeti.one_sub_mul_sin_sq_pos hk1 t
  have hinner : HasDerivAt (fun s ↦ 1 - k ^ 2 * Real.sin s ^ 2)
      (0 - k ^ 2 * (2 * Real.sin t * Real.cos t)) t :=
    (hasDerivAt_const t 1).sub ((hasDerivAt_sin_sq t).const_mul (k ^ 2))
  exact ((Real.hasDerivAt_sin t).mul (Real.hasDerivAt_cos t)).mul (hinner.sqrt hΔ.ne')

private def primI2 (k t : ℝ) : ℝ :=
  -(1 / 3 : ℝ) * (Real.sin t * Real.cos t * √(1 - k ^ 2 * Real.sin t ^ 2)) +
    (1 - k ^ 2) / (3 * k ^ 2) * TauCeti.Real.legendreF t k +
    (2 * k ^ 2 - 1) / (3 * k ^ 2) * TauCeti.Real.legendreE t k

private lemma hasDerivAt_primI2 {k : ℝ} (hk0 : 0 < k ^ 2) (hk1 : k ^ 2 < 1) (t : ℝ) :
    HasDerivAt (primI2 k) (Real.sin t ^ 2 * √(1 - k ^ 2 * Real.sin t ^ 2)) t := by
  have hk_ne : k ≠ 0 := fun h ↦ by simp [h] at hk0
  have hΔ : 0 < 1 - k ^ 2 * Real.sin t ^ 2 := TauCeti.one_sub_mul_sin_sq_pos hk1 t
  have hS : 0 < √(1 - k ^ 2 * Real.sin t ^ 2) := Real.sqrt_pos.mpr hΔ
  have h1 := (hasDerivAt_sin_mul_cos_mul_sqrt hk1 t).const_mul (-(1 / 3 : ℝ))
  have hF : HasDerivAt (fun s ↦ (1 - k ^ 2) / (3 * k ^ 2) * TauCeti.Real.legendreF s k)
      ((1 - k ^ 2) / (3 * k ^ 2) * (1 / √(1 - k ^ 2 * Real.sin t ^ 2))) t := by
    have hf := (TauCeti.Real.hasDerivAt_legendreF hk1 t).const_mul ((1 - k ^ 2) / (3 * k ^ 2))
    rwa [TauCeti.Real.legendreF_integrand_eq_inv_sqrt, inv_eq_one_div] at hf
  have hE : HasDerivAt (fun s ↦ (2 * k ^ 2 - 1) / (3 * k ^ 2) * TauCeti.Real.legendreE s k)
      ((2 * k ^ 2 - 1) / (3 * k ^ 2) * √(1 - k ^ 2 * Real.sin t ^ 2)) t := by
    have he := (TauCeti.Real.hasDerivAt_legendreE k t).const_mul ((2 * k ^ 2 - 1) / (3 * k ^ 2))
    rwa [← Real.sqrt_eq_rpow] at he
  refine ((h1.add hF).add hE).congr_deriv ?_
  set S : ℝ := √(1 - k ^ 2 * Real.sin t ^ 2)
  have hS_sq : S ^ 2 = 1 - k ^ 2 * Real.sin t ^ 2 := Real.sq_sqrt hΔ.le
  have hEq : (-(1 / 3 : ℝ) *
        ((Real.cos t * Real.cos t + Real.sin t * (-Real.sin t)) * S +
          Real.sin t * Real.cos t * ((0 - k ^ 2 * (2 * Real.sin t * Real.cos t)) / (2 * S))) +
      (1 - k ^ 2) / (3 * k ^ 2) * (1 / S) + (2 * k ^ 2 - 1) / (3 * k ^ 2) * S) *
        (6 * k ^ 2 * S) =
      (Real.sin t ^ 2 * S) * (6 * k ^ 2 * S) := by
    field_simp [hS.ne', hk_ne]
    rw [hS_sq, Real.cos_sq']
    linear_combination 2 * k ^ 4 * Real.sin t ^ 2 * Real.sin_sq_add_cos_sq t
  exact mul_right_cancel₀ (by positivity : 6 * k ^ 2 * S ≠ 0) hEq

/-- Closed-form evaluation of $I_2(k)$ for $0 < k^2 < 1$:
$I_2(k) = \frac{1 - k^2}{3 k^2} \mathbf{K}(k) + \frac{2 k^2 - 1}{3 k^2} \mathbf{E}(k)$. -/
theorem integralI2_eq {k : ℝ} (hk0 : 0 < k ^ 2) (hk1 : k ^ 2 < 1) :
    integralI2 k =
      (1 - k ^ 2) / (3 * k ^ 2) * TauCeti.Real.legendreK k +
        (2 * k ^ 2 - 1) / (3 * k ^ 2) * TauCeti.Real.legendreEc k := by
  rw [integralI2_def, intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ ↦ hasDerivAt_primI2 hk0 hk1 t)
    ((by fun_prop : Continuous fun t ↦ Real.sin t ^ 2 * √(1 - k ^ 2 * Real.sin t ^ 2)
      ).intervalIntegrable _ _)]
  simp [primI2, TauCeti.Real.legendreK_def, TauCeti.Real.legendreEc_def]

private def primI3 (k t : ℝ) : ℝ :=
  -(1 / (3 * k ^ 2)) * (Real.sin t * Real.cos t * √(1 - k ^ 2 * Real.sin t ^ 2)) +
    (2 * k ^ 2 - 2) / (3 * k ^ 4) * TauCeti.Real.legendreF t k +
    (2 - k ^ 2) / (3 * k ^ 4) * TauCeti.Real.legendreE t k

private lemma hasDerivAt_primI3 {k : ℝ} (hk0 : 0 < k ^ 2) (hk1 : k ^ 2 < 1) (t : ℝ) :
    HasDerivAt (primI3 k)
      (Real.sin t ^ 2 * Real.cos t ^ 2 / √(1 - k ^ 2 * Real.sin t ^ 2)) t := by
  have hk_ne : k ≠ 0 := fun h ↦ by simp [h] at hk0
  have hΔ : 0 < 1 - k ^ 2 * Real.sin t ^ 2 := TauCeti.one_sub_mul_sin_sq_pos hk1 t
  have hS : 0 < √(1 - k ^ 2 * Real.sin t ^ 2) := Real.sqrt_pos.mpr hΔ
  have h1 := (hasDerivAt_sin_mul_cos_mul_sqrt hk1 t).const_mul (-(1 / (3 * k ^ 2)))
  have hF : HasDerivAt (fun s ↦ (2 * k ^ 2 - 2) / (3 * k ^ 4) * TauCeti.Real.legendreF s k)
      ((2 * k ^ 2 - 2) / (3 * k ^ 4) * (1 / √(1 - k ^ 2 * Real.sin t ^ 2))) t := by
    have hf := (TauCeti.Real.hasDerivAt_legendreF hk1 t).const_mul ((2 * k ^ 2 - 2) / (3 * k ^ 4))
    rwa [TauCeti.Real.legendreF_integrand_eq_inv_sqrt, inv_eq_one_div] at hf
  have hE : HasDerivAt (fun s ↦ (2 - k ^ 2) / (3 * k ^ 4) * TauCeti.Real.legendreE s k)
      ((2 - k ^ 2) / (3 * k ^ 4) * √(1 - k ^ 2 * Real.sin t ^ 2)) t := by
    have he := (TauCeti.Real.hasDerivAt_legendreE k t).const_mul ((2 - k ^ 2) / (3 * k ^ 4))
    rwa [← Real.sqrt_eq_rpow] at he
  refine ((h1.add hF).add hE).congr_deriv ?_
  have hk4 : 0 < k ^ 4 := by nlinarith [sq_pos_of_pos hk0]
  set S : ℝ := √(1 - k ^ 2 * Real.sin t ^ 2)
  have hS_sq : S ^ 2 = 1 - k ^ 2 * Real.sin t ^ 2 := Real.sq_sqrt hΔ.le
  have hEq : (-(1 / (3 * k ^ 2)) *
        ((Real.cos t * Real.cos t + Real.sin t * (-Real.sin t)) * S +
          Real.sin t * Real.cos t * ((0 - k ^ 2 * (2 * Real.sin t * Real.cos t)) / (2 * S))) +
      (2 * k ^ 2 - 2) / (3 * k ^ 4) * (1 / S) + (2 - k ^ 2) / (3 * k ^ 4) * S) *
        (6 * k ^ 4 * S) =
      (Real.sin t ^ 2 * Real.cos t ^ 2 / S) * (6 * k ^ 4 * S) := by
    field_simp [hS.ne', hk_ne]
    rw [hS_sq, Real.cos_sq']
    linear_combination 2 * k ^ 4 * Real.sin t ^ 2 * Real.sin_sq_add_cos_sq t
  exact mul_right_cancel₀ (by positivity : 6 * k ^ 4 * S ≠ 0) hEq

/-- Closed-form evaluation of $I_3(k)$ for $0 < k^2 < 1$:
$I_3(k) = \frac{2 k^2 - 2}{3 k^4} \mathbf{K}(k) + \frac{2 - k^2}{3 k^4} \mathbf{E}(k)$. -/
theorem integralI3_eq {k : ℝ} (hk0 : 0 < k ^ 2) (hk1 : k ^ 2 < 1) :
    integralI3 k =
      (2 * k ^ 2 - 2) / (3 * k ^ 4) * TauCeti.Real.legendreK k +
        (2 - k ^ 2) / (3 * k ^ 4) * TauCeti.Real.legendreEc k := by
  have hS_ne : ∀ t, √(1 - k ^ 2 * Real.sin t ^ 2) ≠ 0 :=
    fun t ↦ (Real.sqrt_pos.mpr (TauCeti.one_sub_mul_sin_sq_pos hk1 t)).ne'
  rw [integralI3_def, intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ ↦ hasDerivAt_primI3 hk0 hk1 t)
    ((by fun_prop (disch := exact hS_ne _) : Continuous _).intervalIntegrable _ _)]
  simp [primI3, TauCeti.Real.legendreK_def, TauCeti.Real.legendreEc_def]

private lemma eggIntegrand_eq_of_lt {a b w q : ℝ} (hqw0 : 0 ≤ q ^ 2 * w) (hqwa : q ^ 2 * w < a)
    (t : ℝ) :
    -2 * (eggY b q t * deriv (eggX a w q) t) =
      4 * q ^ 3 * w * b * (Real.sin t ^ 2 * Real.cos t) +
        2 * q * a * b * (Real.sin t ^ 2 * √(1 - (eggModulus a w q) ^ 2 * Real.sin t ^ 2)) +
        2 * (q ^ 5 * b * w ^ 2 / a) *
          (Real.sin t ^ 2 * Real.cos t ^ 2 / √(1 - (eggModulus a w q) ^ 2 * Real.sin t ^ 2)) := by
  have ha : 0 < a := hqw0.trans_lt hqwa
  have hrad_eq : √(a ^ 2 - q ^ 4 * w ^ 2 * Real.sin t ^ 2) =
      a * √(1 - (eggModulus a w q) ^ 2 * Real.sin t ^ 2) := by
    have hfact : a ^ 2 - q ^ 4 * w ^ 2 * Real.sin t ^ 2 =
        a ^ 2 * (1 - (eggModulus a w q) ^ 2 * Real.sin t ^ 2) := by
      rw [eggModulus_def]; field_simp [ha.ne']
    rw [hfact, Real.sqrt_mul (sq_nonneg a), Real.sqrt_sq ha.le]
  rw [eggY_def, deriv_eggX hqw0 hqwa, hrad_eq]
  field_simp [ha.ne']
  ring

private lemma eggAreaInterval_eq_linear_comb {a b w q : ℝ}
    (hqw0 : 0 ≤ q ^ 2 * w) (hqwa : q ^ 2 * w < a) (u v : ℝ) :
    -2 * (∫ t in u..v, eggY b q t * deriv (eggX a w q) t) =
      4 * q ^ 3 * w * b * (∫ t in u..v, Real.sin t ^ 2 * Real.cos t) +
        2 * q * a * b *
          (∫ t in u..v, Real.sin t ^ 2 * √(1 - (eggModulus a w q) ^ 2 * Real.sin t ^ 2)) +
        2 * (q ^ 5 * b * w ^ 2 / a) *
          (∫ t in u..v, Real.sin t ^ 2 * Real.cos t ^ 2 /
            √(1 - (eggModulus a w q) ^ 2 * Real.sin t ^ 2)) := by
  have ha : 0 < a := hqw0.trans_lt hqwa
  have hk1 : (eggModulus a w q) ^ 2 < 1 := by
    rw [eggModulus_def, div_pow, div_lt_one (sq_pos_of_pos ha)]
    have := mul_self_lt_mul_self hqw0 hqwa
    linarith [show (q ^ 2 * w) * (q ^ 2 * w) = (q ^ 2 * w) ^ 2 by ring,
      show a * a = a ^ 2 by ring]
  have hS_ne : ∀ t, √(1 - (eggModulus a w q) ^ 2 * Real.sin t ^ 2) ≠ 0 :=
    fun t ↦ (Real.sqrt_pos.mpr (TauCeti.one_sub_mul_sin_sq_pos hk1 t)).ne'
  have hi1 : IntervalIntegrable (fun t ↦ 4 * q ^ 3 * w * b * (Real.sin t ^ 2 * Real.cos t))
      volume u v := (by fun_prop : Continuous _).intervalIntegrable _ _
  have hi2 : IntervalIntegrable (fun t ↦ 2 * q * a * b *
      (Real.sin t ^ 2 * √(1 - (eggModulus a w q) ^ 2 * Real.sin t ^ 2))) volume u v :=
    (by fun_prop : Continuous _).intervalIntegrable _ _
  have hi3 : IntervalIntegrable (fun t ↦ 2 * (q ^ 5 * b * w ^ 2 / a) *
      (Real.sin t ^ 2 * Real.cos t ^ 2 / √(1 - (eggModulus a w q) ^ 2 * Real.sin t ^ 2)))
      volume u v :=
    (by fun_prop (disch := exact hS_ne _) : Continuous _).intervalIntegrable _ _
  rw [← intervalIntegral.integral_const_mul]
  simp_rw [eggIntegrand_eq_of_lt hqw0 hqwa]
  rw [intervalIntegral.integral_add (hi1.add hi2) hi3, intervalIntegral.integral_add hi1 hi2,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul]

/-- Decomposition of $\mathcal{A}_{q,2}$ as a linear combination of $I_1, I_2(k), I_3(k)$ when
$0 \le q^2 w < a$. -/
theorem eggAreaPart2_eq_linear_comb {a b w q : ℝ} (hqw0 : 0 ≤ q ^ 2 * w) (hqwa : q ^ 2 * w < a) :
    eggAreaPart2 a b w q =
      4 * q ^ 3 * w * b * integralI1 +
        2 * q * a * b * integralI2 (eggModulus a w q) +
        2 * (q ^ 5 * b * w ^ 2 / a) * integralI3 (eggModulus a w q) := by
  rw [eggAreaPart2_def, eggAreaInterval_eq_linear_comb hqw0 hqwa,
    ← integralI1_def, ← integralI2_def, ← integralI3_def]

/-- Closed-form Legendre evaluation of $\mathcal{A}_{q,2}$ for $w, q > 0$ and $q^2 w < a$:
$\mathcal{A}_{q,2} = \frac{2}{3} a b q \left((1 - k^{-2}) \mathbf{K}(k) +
(1 + k^{-2}) \mathbf{E}(k) + 2 k\right)$ with $k = q^2 w / a$. -/
theorem eggAreaPart2_eq_legendre {a b w q : ℝ} (hw : 0 < w) (hq : 0 < q) (hqwa : q ^ 2 * w < a) :
    eggAreaPart2 a b w q =
      2 / 3 * a * b * q *
        ((1 - 1 / (eggModulus a w q) ^ 2) * TauCeti.Real.legendreK (eggModulus a w q) +
          (1 + 1 / (eggModulus a w q) ^ 2) * TauCeti.Real.legendreEc (eggModulus a w q) +
          2 * eggModulus a w q) := by
  have hqw_pos : 0 < q ^ 2 * w := mul_pos (sq_pos_of_pos hq) hw
  have ha : 0 < a := hqw_pos.trans hqwa
  set k : ℝ := eggModulus a w q
  have hk_pos : 0 < k := div_pos hqw_pos ha
  have hk0 : 0 < k ^ 2 := sq_pos_of_pos hk_pos
  have hk_lt : k < 1 := by dsimp only [k]; rw [eggModulus_def]; exact (div_lt_one ha).mpr hqwa
  have hk1 : k ^ 2 < 1 := by nlinarith
  have hk_rel : q ^ 2 * w = a * k := by dsimp only [k]; rw [eggModulus_def]; field_simp [ha.ne']
  rw [eggAreaPart2_eq_linear_comb hqw_pos.le hqwa, integralI1_eq, integralI2_eq hk0 hk1,
    integralI3_eq hk0 hk1]
  have hq3 : q ^ 3 * w = a * q * k := by linear_combination q * hk_rel
  have hq5 : q ^ 5 * b * w ^ 2 / a = a * b * q * k ^ 2 := by
    have hsq : q ^ 4 * w ^ 2 = a ^ 2 * k ^ 2 := by
      calc q ^ 4 * w ^ 2 = (q ^ 2 * w) ^ 2 := by ring
        _ = a ^ 2 * k ^ 2 := by rw [hk_rel]; ring
    rw [show q ^ 5 * b * w ^ 2 = q * b * (q ^ 4 * w ^ 2) by ring, hsq]
    field_simp [ha.ne']
  rw [show 4 * q ^ 3 * w * b = 4 * (q ^ 3 * w) * b by ring, hq3, hq5]
  field_simp [hk_pos.ne']
  ring

/-- First left-portion auxiliary integral $J_1 = \int_{\pi/2}^\pi \sin^2 t \cos t\,dt$. -/
def integralJ1 : ℝ := ∫ t in (π / 2)..π, Real.sin t ^ 2 * Real.cos t

theorem integralJ1_def : integralJ1 = ∫ t in (π / 2)..π, Real.sin t ^ 2 * Real.cos t := (rfl)

/-- Second left-portion auxiliary integral
$J_2(k) = \int_{\pi/2}^\pi \sin^2 t \sqrt{1 - k^2 \sin^2 t}\,dt$. -/
def integralJ2 (k : ℝ) : ℝ :=
  ∫ t in (π / 2)..π, Real.sin t ^ 2 * √(1 - k ^ 2 * Real.sin t ^ 2)

theorem integralJ2_def (k : ℝ) :
    integralJ2 k = ∫ t in (π / 2)..π, Real.sin t ^ 2 * √(1 - k ^ 2 * Real.sin t ^ 2) := (rfl)

/-- Third left-portion auxiliary integral
$J_3(k) = \int_{\pi/2}^\pi \frac{\sin^2 t \cos^2 t}{\sqrt{1 - k^2 \sin^2 t}}\,dt$. -/
def integralJ3 (k : ℝ) : ℝ :=
  ∫ t in (π / 2)..π, Real.sin t ^ 2 * Real.cos t ^ 2 / √(1 - k ^ 2 * Real.sin t ^ 2)

theorem integralJ3_def (k : ℝ) :
    integralJ3 k =
      ∫ t in (π / 2)..π, Real.sin t ^ 2 * Real.cos t ^ 2 / √(1 - k ^ 2 * Real.sin t ^ 2) :=
  (rfl)

/-- Decomposition of $\mathcal{A}_{q,1}$ as a linear combination of $J_1, J_2(k), J_3(k)$ when
$0 \le q^2 w < a$. -/
theorem eggAreaPart1_eq_linear_comb {a b w q : ℝ} (hqw0 : 0 ≤ q ^ 2 * w) (hqwa : q ^ 2 * w < a) :
    eggAreaPart1 a b w q =
      4 * q ^ 3 * w * b * integralJ1 +
        2 * q * a * b * integralJ2 (eggModulus a w q) +
        2 * (q ^ 5 * b * w ^ 2 / a) * integralJ3 (eggModulus a w q) := by
  rw [eggAreaPart1_def, eggAreaInterval_eq_linear_comb hqw0 hqwa,
    ← integralJ1_def, ← integralJ2_def, ← integralJ3_def]

/-- Exact evaluation $J_1 = -1 / 3$. -/
theorem integralJ1_eq : integralJ1 = -1 / 3 := by
  rw [integralJ1_def, intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ ↦ hasDerivAt_sin_cube_div_three t)
    ((by fun_prop : Continuous fun t ↦ Real.sin t ^ 2 * Real.cos t).intervalIntegrable _ _)]
  simp; ring

/-- Quarter-period shift representation
$J_2(k) = \int_0^{\pi/2} \cos^2 t \sqrt{1 - k^2 \cos^2 t}\,dt$. -/
theorem integralJ2_eq_cos_integral (k : ℝ) :
    integralJ2 k = ∫ t in (0 : ℝ)..(π / 2), Real.cos t ^ 2 * √(1 - k ^ 2 * Real.cos t ^ 2) := by
  have hcomp := intervalIntegral.integral_comp_add_right
    (fun t ↦ Real.sin t ^ 2 * √(1 - k ^ 2 * Real.sin t ^ 2)) (π / 2) (a := 0) (b := π / 2)
  rw [zero_add, add_halves] at hcomp
  rw [integralJ2_def, ← hcomp]
  exact intervalIntegral.integral_congr fun t _ ↦ by simp [Real.sin_add_pi_div_two]

/-- Quarter-period shift representation
$J_3(k) = \int_0^{\pi/2} \frac{\cos^2 t \sin^2 t}{\sqrt{1 - k^2 \cos^2 t}}\,dt$. -/
theorem integralJ3_eq_cos_integral (k : ℝ) :
    integralJ3 k =
      ∫ t in (0 : ℝ)..(π / 2),
        Real.cos t ^ 2 * Real.sin t ^ 2 / √(1 - k ^ 2 * Real.cos t ^ 2) := by
  have hcomp := intervalIntegral.integral_comp_add_right
    (fun t ↦ Real.sin t ^ 2 * Real.cos t ^ 2 / √(1 - k ^ 2 * Real.sin t ^ 2)) (π / 2)
    (a := 0) (b := π / 2)
  rw [zero_add, add_halves] at hcomp
  rw [integralJ3_def, ← hcomp]
  exact intervalIntegral.integral_congr fun t _ ↦ by
    simp [Real.sin_add_pi_div_two, Real.cos_add_pi_div_two]

/-- Symmetry identity $J_2(k) = I_2(k)$. -/
theorem integralJ2_eq_integralI2 (k : ℝ) : integralJ2 k = integralI2 k := by
  have hcomp := intervalIntegral.integral_comp_sub_left
    (fun t ↦ Real.sin t ^ 2 * √(1 - k ^ 2 * Real.sin t ^ 2)) π (a := π / 2) (b := π)
  rw [sub_self, sub_half] at hcomp
  rw [integralI2_def, ← hcomp, integralJ2_def]
  exact intervalIntegral.integral_congr fun t _ ↦ by simp [Real.sin_pi_sub]

/-- Symmetry identity $J_3(k) = I_3(k)$. -/
theorem integralJ3_eq_integralI3 (k : ℝ) : integralJ3 k = integralI3 k := by
  have hcomp := intervalIntegral.integral_comp_sub_left
    (fun t ↦ Real.sin t ^ 2 * Real.cos t ^ 2 / √(1 - k ^ 2 * Real.sin t ^ 2)) π
    (a := π / 2) (b := π)
  rw [sub_self, sub_half] at hcomp
  rw [integralI3_def, ← hcomp, integralJ3_def]
  exact intervalIntegral.integral_congr fun t _ ↦ by simp [Real.sin_pi_sub, Real.cos_pi_sub]

/-- Closed-form evaluation of $J_2(k)$ for $0 < k^2 < 1$. -/
theorem integralJ2_eq {k : ℝ} (hk0 : 0 < k ^ 2) (hk1 : k ^ 2 < 1) :
    integralJ2 k =
      (1 - k ^ 2) / (3 * k ^ 2) * TauCeti.Real.legendreK k +
        (2 * k ^ 2 - 1) / (3 * k ^ 2) * TauCeti.Real.legendreEc k := by
  rw [integralJ2_eq_integralI2, integralI2_eq hk0 hk1]

/-- Closed-form evaluation of $J_3(k)$ for $0 < k^2 < 1$. -/
theorem integralJ3_eq {k : ℝ} (hk0 : 0 < k ^ 2) (hk1 : k ^ 2 < 1) :
    integralJ3 k =
      (2 * k ^ 2 - 2) / (3 * k ^ 4) * TauCeti.Real.legendreK k +
        (2 - k ^ 2) / (3 * k ^ 4) * TauCeti.Real.legendreEc k := by
  rw [integralJ3_eq_integralI3, integralI3_eq hk0 hk1]

/-- Closed-form Legendre evaluation of $\mathcal{A}_{q,1}$ for $w, q > 0$ and $q^2 w < a$:
$\mathcal{A}_{q,1} = \frac{2}{3} a b q \left((1 - k^{-2}) \mathbf{K}(k) +
(1 + k^{-2}) \mathbf{E}(k) - 2 k\right)$ with $k = q^2 w / a$. -/
theorem eggAreaPart1_eq_legendre {a b w q : ℝ} (hw : 0 < w) (hq : 0 < q) (hqwa : q ^ 2 * w < a) :
    eggAreaPart1 a b w q =
      2 / 3 * a * b * q *
        ((1 - 1 / (eggModulus a w q) ^ 2) * TauCeti.Real.legendreK (eggModulus a w q) +
          (1 + 1 / (eggModulus a w q) ^ 2) * TauCeti.Real.legendreEc (eggModulus a w q) -
          2 * eggModulus a w q) := by
  have hqw_pos : 0 < q ^ 2 * w := mul_pos (sq_pos_of_pos hq) hw
  have ha : 0 < a := hqw_pos.trans hqwa
  have hdiff : eggAreaPart1 a b w q - eggAreaPart2 a b w q =
      -8 / 3 * a * b * q * eggModulus a w q := by
    rw [eggAreaPart1_eq_linear_comb hqw_pos.le hqwa, eggAreaPart2_eq_linear_comb hqw_pos.le hqwa,
      integralI1_eq, integralJ1_eq, integralJ2_eq_integralI2, integralJ3_eq_integralI3,
      eggModulus_def]
    field_simp [ha.ne']
    ring
  linarith [eggAreaPart2_eq_legendre (b := b) hw hq hqwa]

/-! ### 2.3 Exact elliptic-integral formula for the egg area and area-difference identities -/

/-- Exact elliptic-integral formula for the area $\mathcal{A}_{q,\mathrm{egg}}$ at general positive
parameters $w, q > 0$ satisfying $q^2 w < a$:
$\mathcal{A}_{q,\mathrm{egg}} = \frac{4}{3} a b q \left((1 - k^{-2}) \mathbf{K}(k) +
(1 + k^{-2}) \mathbf{E}(k)\right)$ where $k = q^2 w / a$. -/
theorem eggAreaIntegral_eq_legendre_of_lt {a b w q : ℝ}
    (hw : 0 < w) (hq : 0 < q) (hqwa : q ^ 2 * w < a) :
    eggAreaIntegral a b w q =
      4 / 3 * a * b * q *
        ((1 - 1 / (eggModulus a w q) ^ 2) * TauCeti.Real.legendreK (eggModulus a w q) +
          (1 + 1 / (eggModulus a w q) ^ 2) * TauCeti.Real.legendreEc (eggModulus a w q)) := by
  have hqw_pos : 0 < q ^ 2 * w := mul_pos (sq_pos_of_pos hq) hw
  rw [eggAreaIntegral_eq_add hqw_pos.le hqwa, eggAreaPart2_eq_legendre hw hq hqwa,
    eggAreaPart1_eq_legendre hw hq hqwa]
  ring

/-- Exact elliptic-integral formula for the area $\mathcal{A}_{q,\mathrm{egg}}$ of a non-degenerate
Hügelschäffer egg curve ($a, w > 0$, $w \neq a$, $q = \text{shapeParam}(a, w)$,
$k = \text{eggModulus}(a, w, q)$). -/
theorem eggAreaIntegral_eq_legendre {a b w : ℝ} (ha : 0 < a) (hw : 0 < w) (hne : w ≠ a) :
    eggAreaIntegral a b w (shapeParam a w) =
      4 / 3 * a * b * shapeParam a w *
        ((1 - 1 / (eggModulus a w (shapeParam a w)) ^ 2) *
            TauCeti.Real.legendreK (eggModulus a w (shapeParam a w)) +
          (1 + 1 / (eggModulus a w (shapeParam a w)) ^ 2) *
            TauCeti.Real.legendreEc (eggModulus a w (shapeParam a w))) :=
  eggAreaIntegral_eq_legendre_of_lt hw (shapeParam_pos ha hw) (shapeParam_sq_mul_lt ha hw hne)

/-- Exact elliptic-integral formula for the planar Lebesgue area of `eggRegion` at
$q = \text{shapeParam}(a, w)$ when $a, b, w > 0$ and $w \neq a$. -/
theorem volume_real_eggRegion_eq_legendre {a b w : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hw : 0 < w) (hne : w ≠ a) :
    MeasureTheory.volume.real (eggRegion a b w (shapeParam a w)) =
      4 / 3 * a * b * shapeParam a w *
        ((1 - 1 / (eggModulus a w (shapeParam a w)) ^ 2) *
            TauCeti.Real.legendreK (eggModulus a w (shapeParam a w)) +
          (1 + 1 / (eggModulus a w (shapeParam a w)) ^ 2) *
            TauCeti.Real.legendreEc (eggModulus a w (shapeParam a w))) := by
  rw [volume_real_eggRegion hb hw (shapeParam_pos ha hw) (shapeParam_sq_mul_lt ha hw hne),
    eggAreaIntegral_eq_legendre ha hw hne]

/-- Exact elliptic-integral formula for the Green's-theorem signed area of `eggComplexCurve` at
$q = \text{shapeParam}(a, w)$ when $a, w > 0$ and $w \neq a$. -/
theorem signedArea_eggComplexCurve_eq_legendre {a b w : ℝ}
    (ha : 0 < a) (hw : 0 < w) (hne : w ≠ a) :
    TauCeti.signedArea (eggComplexCurve a b w (shapeParam a w)) 0 (2 * π) =
      4 / 3 * a * b * shapeParam a w *
        ((1 - 1 / (eggModulus a w (shapeParam a w)) ^ 2) *
            TauCeti.Real.legendreK (eggModulus a w (shapeParam a w)) +
          (1 + 1 / (eggModulus a w (shapeParam a w)) ^ 2) *
            TauCeti.Real.legendreEc (eggModulus a w (shapeParam a w))) := by
  have hqw0 : 0 ≤ (shapeParam a w) ^ 2 * w := mul_nonneg (sq_nonneg _) hw.le
  rw [signedArea_eggComplexCurve hqw0 (shapeParam_sq_mul_lt ha hw hne),
    eggAreaIntegral_eq_legendre ha hw hne]

/-- Area difference in terms of the elliptic modulus:
$\mathcal{A}_{q,2} - \mathcal{A}_{q,1} = \frac{8}{3} a b q k$ when $0 \le q^2 w < a$. -/
theorem eggAreaPart2_sub_eggAreaPart1_eq_mul_eggModulus {a b w q : ℝ}
    (hqw0 : 0 ≤ q ^ 2 * w) (hqwa : q ^ 2 * w < a) :
    eggAreaPart2 a b w q - eggAreaPart1 a b w q = 8 / 3 * a * b * q * eggModulus a w q := by
  have ha : 0 < a := hqw0.trans_lt hqwa
  rw [eggAreaPart2_eq_linear_comb hqw0 hqwa, eggAreaPart1_eq_linear_comb hqw0 hqwa,
    integralI1_eq, integralJ1_eq, integralJ2_eq_integralI2, integralJ3_eq_integralI3,
    eggModulus_def]
  field_simp [ha.ne']
  ring

/-- Algebraic area-difference identity
$\mathcal{A}_{q,2} - \mathcal{A}_{q,1} = \frac{8}{3} w b q^3$ when $0 \le q^2 w < a$. -/
theorem eggAreaPart2_sub_eggAreaPart1 {a b w q : ℝ}
    (hqw0 : 0 ≤ q ^ 2 * w) (hqwa : q ^ 2 * w < a) :
    eggAreaPart2 a b w q - eggAreaPart1 a b w q = 8 / 3 * w * b * q ^ 3 := by
  have ha : 0 < a := hqw0.trans_lt hqwa
  rw [eggAreaPart2_sub_eggAreaPart1_eq_mul_eggModulus hqw0 hqwa, eggModulus_def]
  field_simp [ha.ne']

/-- In case (I) ($0 \le w < a$), at $q = \text{shapeParam}(a, w)$ the area difference is
$\mathcal{A}_{q,2} - \mathcal{A}_{q,1} = 8 w b / 3$. -/
theorem eggAreaPart2_sub_eggAreaPart1_of_lt {a b w : ℝ} (hw : 0 ≤ w) (h : w < a) :
    eggAreaPart2 a b w (shapeParam a w) - eggAreaPart1 a b w (shapeParam a w) =
      8 * w * b / 3 := by
  have hqw0 : 0 ≤ (shapeParam a w) ^ 2 * w := by
    rw [shapeParam_of_lt h, one_pow, one_mul]; exact hw
  have hqwa : (shapeParam a w) ^ 2 * w < a := by
    rw [shapeParam_of_lt h, one_pow, one_mul]; exact h
  rw [eggAreaPart2_sub_eggAreaPart1 hqw0 hqwa, shapeParam_of_lt h]
  ring

/-- In case (II) ($0 < a < w$), at $q = \text{shapeParam}(a, w)$ the area difference is
$\mathcal{A}_{q,2} - \mathcal{A}_{q,1} = \frac{8}{3 w^2} b a^3$. -/
theorem eggAreaPart2_sub_eggAreaPart1_of_gt {a b w : ℝ} (ha : 0 < a) (h : a < w) :
    eggAreaPart2 a b w (shapeParam a w) - eggAreaPart1 a b w (shapeParam a w) =
      8 / (3 * w ^ 2) * b * a ^ 3 := by
  have hw : 0 < w := ha.trans h
  have hqw0 : 0 ≤ (shapeParam a w) ^ 2 * w := mul_nonneg (sq_nonneg _) hw.le
  have hqwa : (shapeParam a w) ^ 2 * w < a := shapeParam_sq_mul_lt ha hw h.ne'
  rw [eggAreaPart2_sub_eggAreaPart1 hqw0 hqwa, shapeParam_of_gt h]
  field_simp [hw.ne']

/-- Combined piecewise area-difference formula at $q = \text{shapeParam}(a, w)$ across both
non-degenerate regimes $w < a$ and $a < w$. -/
theorem eggAreaPart2_sub_eggAreaPart1_shapeParam {a b w : ℝ}
    (ha : 0 < a) (hw : 0 < w) (hne : w ≠ a) :
    eggAreaPart2 a b w (shapeParam a w) - eggAreaPart1 a b w (shapeParam a w) =
      if w < a then 8 * w * b / 3 else 8 / (3 * w ^ 2) * b * a ^ 3 := by
  rcases lt_or_gt_of_ne hne with h | h
  · simp [h, eggAreaPart2_sub_eggAreaPart1_of_lt hw.le h]
  · simp [not_lt_of_gt h, eggAreaPart2_sub_eggAreaPart1_of_gt ha h]

/-! ### 2.4 Concrete non-degenerate Case I and Case II sanity checks -/

/-- Concrete Case I ($w = 1 < 2 = a$, $b = 1$) sanity check: $q = 1$, $k = 1 / 2$, and
$\mathcal{A}_{q,2} - \mathcal{A}_{q,1} = 8 / 3$. -/
theorem caseI_benchmark :
    shapeParam 2 1 = 1 ∧
      eggModulus 2 1 (shapeParam 2 1) = 1 / 2 ∧
      eggAreaPart2 2 1 1 (shapeParam 2 1) - eggAreaPart1 2 1 1 (shapeParam 2 1) = 8 / 3 := by
  refine ⟨shapeParam_of_lt (by norm_num), ?_, ?_⟩
  · rw [eggModulus_of_lt (by norm_num)]
  · rw [eggAreaPart2_sub_eggAreaPart1_of_lt (by norm_num) (by norm_num)]; norm_num

/-- Concrete Case II ($a = 1 < 2 = w$, $b = 1$) sanity check: $q = 1 / 2$, $k = 1 / 2$, and
$\mathcal{A}_{q,2} - \mathcal{A}_{q,1} = 2 / 3$. -/
theorem caseII_benchmark :
    shapeParam 1 2 = 1 / 2 ∧
      eggModulus 1 2 (shapeParam 1 2) = 1 / 2 ∧
      eggAreaPart2 1 1 2 (shapeParam 1 2) - eggAreaPart1 1 1 2 (shapeParam 1 2) = 2 / 3 := by
  refine ⟨shapeParam_of_gt (by norm_num), ?_, ?_⟩
  · rw [eggModulus_of_gt (by norm_num)]
  · rw [eggAreaPart2_sub_eggAreaPart1_of_gt (by norm_num) (by norm_num)]; norm_num

end Papers.arxiv_2403_04944.HugelschafferCurve
