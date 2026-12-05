module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Oday Hazaimah, "A Third Order Dynamical System for Mixed Variational Inequalities",
arXiv:2406.19345 (v1), https://arxiv.org/abs/2406.19345. Original paper copyright (c) 2024 Oday
Hazaimah, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original author is implied. See README.md. -/

public import PaperLib.Analysis.Variational.MoreauDecomposition
public import PaperLib.Optimization.GameTheory.VariationalInequality
public import PaperLib.Optimization.MonotoneOperator.MaximalMonotone
public import PaperLib.Optimization.VariationalAnalysis.InfimalConvolution

import TauCeti.Analysis.Convex.EffectiveDomain

/-!
# Mixed Variational Inequalities, Monotone Inclusions, Complementarity, and Operator Classes

Foundational definitions and structural equivalences for mixed variational inequalities on real
inner product and Hilbert spaces (`main.tex`, `arXiv:2406.19345v1`,
Section 2, lines 203–250):

1. **Mixed variational inequalities and monotone consequences**: `IsMVISolution`, `mviSolutionSet`,
   extended-real to `toReal` and real-valued specializations, zero-regularizer reduction to
   operator roots, and the scaled Minty–monotone variational inequality.
2. **Stampacchia variational inequalities and indicator projections**: reduction of `IsMVISolution`
   for `VariationalAnalysis.charIndicator C` to canonical `GameTheory.IsVariationalInequalitySol`,
   properness of the indicator, and identification of `TauCeti.proximalMap` with
   `Metric.nearestPointProj`.
3. **First-order smooth convex optimality and monotone inclusions**: Fréchet-derivative and
   Hilbert-gradient characterizations of constrained convex minimizers, equivalence of
   `IsMVISolution` with `-T xStar ∈ TauCeti.subdifferential (innerₗ H) φ xStar` and
   `MonotoneOperator.zeroSet (MonotoneOperator.opAdd (MonotoneOperator.ofFun T) (∂φ))`, composite
   smooth-plus-nonsmooth convex minimization, and pure nonsmooth minimization.
4. **Generalized complementarity on cones**: `dualCone`, agreement with `ProperCone.innerDual`,
   `IsComplementaritySolution`, equivalence with `GameTheory.IsVariationalInequalitySol` on
   additive subsets containing `0` (hence on pointed convex cones and proper cones), and a
   counterexample showing that quantifying the dual cone over all of `H` collapses it to `{0}`.
5. **Monotonicity hierarchy and Lipschitz bridge**: bridges between global `IsMonotoneOperator` /
   `IsStronglyMonotoneOperator` and `GameTheory.IsMonotoneOperatorOn` /
   `GameTheory.IsStrictlyMonotoneOperatorOn` / `GameTheory.IsStronglyMonotoneOperatorOn`,
   separation on the zero operator, uniqueness of MVI solutions under strict monotonicity, and the
   norm characterization of Mathlib's `LipschitzWith`.

## Main declarations

- `Papers.arxiv_2406_19345.IsMVISolution`, `Papers.arxiv_2406_19345.isMVISolution_def`,
  `Papers.arxiv_2406_19345.isMVISolution_iff`, `Papers.arxiv_2406_19345.mviSolutionSet`,
  `Papers.arxiv_2406_19345.mviSolutionSet_def`,
  `Papers.arxiv_2406_19345.mem_mviSolutionSet_iff`,
  `Papers.arxiv_2406_19345.isMVISolution_iff_toReal`,
  `Papers.arxiv_2406_19345.isMVISolution_coe_iff`,
  `Papers.arxiv_2406_19345.isMVISolution_zero_reg_iff`,
  `Papers.arxiv_2406_19345.IsMVISolution.inner_smul_add_mul_sub_nonneg`,
  `Papers.arxiv_2406_19345.IsMVISolution.le_add_of_isMonotoneOperator`
- `Papers.arxiv_2406_19345.isProper_charIndicator_iff`,
  `Papers.arxiv_2406_19345.isMVISolution_charIndicator_iff`,
  `Papers.arxiv_2406_19345.proximalMap_charIndicator_eq_nearestPointProj`
- `Papers.arxiv_2406_19345.fderiv_le_sub_of_convexOn`,
  `Papers.arxiv_2406_19345.isMinOn_iff_forall_fderiv_nonneg`,
  `Papers.arxiv_2406_19345.isMinOn_iff_forall_inner_gradient_nonneg`,
  `Papers.arxiv_2406_19345.isMVISolution_iff_neg_mem_subdifferential`,
  `Papers.arxiv_2406_19345.isMVISolution_iff_mem_zeroSet_opAdd`,
  `Papers.arxiv_2406_19345.isMVISolution_iff_isMinOn_add_of_hasFDerivAt`,
  `Papers.arxiv_2406_19345.isMVISolution_iff_isMinOn_add_of_hasGradientAt`,
  `Papers.arxiv_2406_19345.isMVISolution_zero_op_iff_isMinOn`
- `Papers.arxiv_2406_19345.dualCone`, `Papers.arxiv_2406_19345.dualCone_def`,
  `Papers.arxiv_2406_19345.mem_dualCone_iff`,
  `Papers.arxiv_2406_19345.coe_innerDual_eq_dualCone`,
  `Papers.arxiv_2406_19345.sourceDualCone_eq_singleton_zero`,
  `Papers.arxiv_2406_19345.vi_not_equiv_sourceDualCone_counterexample`,
  `Papers.arxiv_2406_19345.IsComplementaritySolution`,
  `Papers.arxiv_2406_19345.isComplementaritySolution_def`,
  `Papers.arxiv_2406_19345.isComplementaritySolution_iff`,
  `Papers.arxiv_2406_19345.isVariationalInequalitySol_iff_isComplementaritySolution`,
  `Papers.arxiv_2406_19345.isVariationalInequalitySol_convexCone_iff_isComplementaritySolution`,
  `Papers.arxiv_2406_19345.isVariationalInequalitySol_properCone_iff_isComplementaritySolution`
- `Papers.arxiv_2406_19345.isMonotoneOperator_iff_isMonotoneOperatorOn_univ`,
  `Papers.arxiv_2406_19345.isStronglyMonotoneOperator_iff_isStronglyMonotoneOperatorOn_univ`,
  `Papers.arxiv_2406_19345.IsStronglyMonotoneOperator.isStrictlyMonotoneOperatorOn_univ`,
  `Papers.arxiv_2406_19345.isMonotoneOperator_of_isStrictlyMonotoneOperatorOn_univ`,
  `Papers.arxiv_2406_19345.isMonotoneOperator_zero`,
  `Papers.arxiv_2406_19345.not_isStronglyMonotoneOperator_zero`,
  `Papers.arxiv_2406_19345.not_isStrictlyMonotoneOperatorOn_univ_zero`,
  `Papers.arxiv_2406_19345.subsingleton_mviSolutionSet_of_isStrictlyMonotoneOperatorOn_univ`,
  `Papers.arxiv_2406_19345.lipschitzWith_iff_forall_norm_sub_le`

## Source correspondence

Read against `main.tex` (`arXiv:2406.19345v1`, Section 2,
lines 203–250, and Eq. `\label{MVI-conv-thm}` on line 372):

- `\label{MVI}` (lines 209–212): `IsMVISolution`, `mviSolutionSet`, `isMVISolution_iff_toReal`,
  `isMVISolution_coe_iff`, `isMVISolution_zero_reg_iff`.
- `\label{MVI-conv-thm}` (line 372): `IsMVISolution.inner_smul_add_mul_sub_nonneg`,
  `IsMVISolution.le_add_of_isMonotoneOperator`.
- `\label{VI}` (lines 215–221): `GameTheory.IsVariationalInequalitySol`,
  `isMVISolution_charIndicator_iff`, `proximalMap_charIndicator_eq_nearestPointProj`.
- `\label{inclusion}` (lines 222–229): `isMVISolution_iff_neg_mem_subdifferential`,
  `isMVISolution_iff_mem_zeroSet_opAdd`, `isMVISolution_iff_isMinOn_add_of_hasFDerivAt`,
  `isMVISolution_iff_isMinOn_add_of_hasGradientAt`, `isMVISolution_zero_op_iff_isMinOn`.
- Complementarity and smooth convex optimality (lines 230–234): `dualCone`,
  `sourceDualCone_eq_singleton_zero`, `vi_not_equiv_sourceDualCone_counterexample`,
  `IsComplementaritySolution`, `isVariationalInequalitySol_iff_isComplementaritySolution`,
  `isMinOn_iff_forall_fderiv_nonneg`, `isMinOn_iff_forall_inner_gradient_nonneg`.
- `\label{monotonedefi}` and Lipschitz continuity (lines 237–250):
  `IsStronglyMonotoneOperator.isStrictlyMonotoneOperatorOn_univ`,
  `isMonotoneOperator_of_isStrictlyMonotoneOperatorOn_univ`, `not_isStronglyMonotoneOperator_zero`,
  `subsingleton_mviSolutionSet_of_isStrictlyMonotoneOperatorOn_univ`,
  `lipschitzWith_iff_forall_norm_sub_le`.

## Formalization Notes

- **Dual cone quantifier (`main.tex`, Section 2, line 230)**: The manuscript defines the dual cone
  of a convex cone $C \subseteq \mathcal{H}$ with quantifier $\forall y \in \mathcal{H}$, which
  collapses the set to $\{0\}$ (`sourceDualCone_eq_singleton_zero`) and breaks the equivalence with
  Stampacchia variational inequalities (`vi_not_equiv_sourceDualCone_counterexample`). `dualCone C`
  quantifies over $y \in C$, agreeing with `ProperCone.innerDual` (`coe_innerDual_eq_dualCone`) and
  restoring the complementarity equivalence.
-/

@[expose] public section

open Filter Set Topology
open scoped InnerProductSpace NNReal

namespace Papers.arxiv_2406_19345

/-! ### 1. Mixed Variational Inequality and Solution Set -/

section MVIDefs

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- A point $x^* \in H$ solves the *mixed variational inequality* for an operator $T : H \to H$ and
an extended-real regularizer $\varphi : H \to \overline{\mathbb{R}}$ if $\varphi(x^*)$ is finite
($\ne \bot, \top$) and $\varphi(x^*) \le \langle T(x^*), x - x^* \rangle + \varphi(x)$ for every
$x \in H$. The additive form avoids indeterminate $\top - \top$ subtraction in `EReal`. -/
def IsMVISolution (T : H → H) (φ : H → EReal) (xStar : H) : Prop :=
  φ xStar ≠ ⊥ ∧ φ xStar ≠ ⊤ ∧ ∀ x : H, φ xStar ≤ (⟪T xStar, x - xStar⟫_ℝ : EReal) + φ x

/-- Definitional equality for `IsMVISolution`. -/
theorem isMVISolution_def (T : H → H) (φ : H → EReal) (xStar : H) :
    IsMVISolution T φ xStar =
      (φ xStar ≠ ⊥ ∧ φ xStar ≠ ⊤ ∧ ∀ x : H, φ xStar ≤ (⟪T xStar, x - xStar⟫_ℝ : EReal) + φ x) :=
  rfl

-- Not `@[simp]`: specialized `@[simp]` lemmas (`isMVISolution_coe_iff`,
-- `isMVISolution_zero_reg_iff`, `isMVISolution_charIndicator_iff`) rewrite `IsMVISolution` on
-- concrete regularizers without violating `simpNF`.
/-- Unfolding equivalence for `IsMVISolution`. -/
@[grind =]
theorem isMVISolution_iff {T : H → H} {φ : H → EReal} {xStar : H} :
    IsMVISolution T φ xStar ↔
      φ xStar ≠ ⊥ ∧ φ xStar ≠ ⊤ ∧ ∀ x : H, φ xStar ≤ (⟪T xStar, x - xStar⟫_ℝ : EReal) + φ x :=
  Iff.rfl

/-- At any MVI solution `xStar`, `φ xStar ≠ ⊥`. -/
theorem IsMVISolution.ne_bot {T : H → H} {φ : H → EReal} {xStar : H}
    (h : IsMVISolution T φ xStar) : φ xStar ≠ ⊥ :=
  h.1

/-- At any MVI solution `xStar`, `φ xStar ≠ ⊤`. -/
theorem IsMVISolution.ne_top {T : H → H} {φ : H → EReal} {xStar : H}
    (h : IsMVISolution T φ xStar) : φ xStar ≠ ⊤ :=
  h.2.1

/-- Pointwise extended-real variational inequality at an MVI solution `xStar`. -/
theorem IsMVISolution.le_add {T : H → H} {φ : H → EReal} {xStar : H}
    (h : IsMVISolution T φ xStar) (x : H) :
    φ xStar ≤ (⟪T xStar, x - xStar⟫_ℝ : EReal) + φ x :=
  h.2.2 x

/-- If `IsMVISolution T φ xStar` holds, then `φ` never takes the value `⊥` anywhere on `H`. -/
theorem IsMVISolution.apply_ne_bot {T : H → H} {φ : H → EReal} {xStar : H}
    (h : IsMVISolution T φ xStar) (x : H) : φ x ≠ ⊥ := by
  intro hx
  have hle := h.le_add x
  rw [hx, EReal.add_bot, le_bot_iff] at hle
  exact h.ne_bot hle

/-- The *solution set* $\{x^* \in H \mid \mathrm{IsMVISolution}\; T\; \varphi\; x^*\}$ of a mixed
variational inequality. -/
def mviSolutionSet (T : H → H) (φ : H → EReal) : Set H :=
  {xStar | IsMVISolution T φ xStar}

/-- Definitional set-builder formula for `mviSolutionSet`. -/
theorem mviSolutionSet_def (T : H → H) (φ : H → EReal) :
    mviSolutionSet T φ = {xStar | IsMVISolution T φ xStar} :=
  rfl

/-- Membership characterization for `mviSolutionSet`. -/
@[simp, grind =]
theorem mem_mviSolutionSet_iff {T : H → H} {φ : H → EReal} {xStar : H} :
    xStar ∈ mviSolutionSet T φ ↔ IsMVISolution T φ xStar :=
  Iff.rfl

/-- Real-representative characterization of `IsMVISolution` when `φ` avoids `⊥` everywhere:
$x^*$ solves the MVI if and only if $\varphi(x^*) \ne \top$ and
$0 \le \langle T(x^*), x - x^* \rangle + \varphi(x) - \varphi(x^*)$ on the effective domain
$\{\varphi \ne \top\}$. -/
theorem isMVISolution_iff_toReal {T : H → H} {φ : H → EReal} {xStar : H}
    (hbot : ∀ x, φ x ≠ ⊥) :
    IsMVISolution T φ xStar ↔
      φ xStar ≠ ⊤ ∧
        ∀ x : H, φ x ≠ ⊤ → 0 ≤ ⟪T xStar, x - xStar⟫_ℝ + (φ x).toReal - (φ xStar).toReal := by
  rw [isMVISolution_iff]
  refine ⟨fun ⟨_, hx_top, hall⟩ ↦ ⟨hx_top, fun x hx ↦ ?_⟩,
    fun ⟨hx_top, hall⟩ ↦ ⟨hbot xStar, hx_top, fun x ↦ ?_⟩⟩
  · have hle := hall x
    rw [← EReal.coe_toReal hx_top (hbot xStar), ← EReal.coe_toReal hx (hbot x),
      ← EReal.coe_add, EReal.coe_le_coe_iff] at hle
    linarith
  · rcases eq_or_ne (φ x) ⊤ with hx | hx
    · rw [hx, EReal.add_top_of_ne_bot (EReal.coe_ne_bot _)]
      exact le_top
    · rw [← EReal.coe_toReal hx_top (hbot xStar), ← EReal.coe_toReal hx (hbot x),
        ← EReal.coe_add, EReal.coe_le_coe_iff]
      linarith [hall x hx]

/-- For a real-valued function $f : H \to \mathbb{R}$ coerced to `EReal`, `IsMVISolution` reduces
to $0 \le \langle T(x^*), x - x^* \rangle + f(x) - f(x^*)$ for all $x \in H$. -/
@[simp]
theorem isMVISolution_coe_iff {T : H → H} {f : H → ℝ} {xStar : H} :
    IsMVISolution T (fun x ↦ (f x : EReal)) xStar ↔
      ∀ x : H, 0 ≤ ⟪T xStar, x - xStar⟫_ℝ + f x - f xStar := by
  rw [isMVISolution_iff_toReal (fun x ↦ EReal.coe_ne_bot (f x))]
  simp [EReal.coe_ne_top]

/-- With zero regularizer $\varphi = 0$, solving the MVI is equivalent to $T(x^*) = 0$. -/
@[simp]
theorem isMVISolution_zero_reg_iff {T : H → H} {xStar : H} :
    IsMVISolution T 0 xStar ↔ T xStar = 0 := by
  have hzero : (0 : H → EReal) = fun _ : H ↦ ((0 : ℝ) : EReal) := rfl
  rw [hzero, isMVISolution_coe_iff]
  simp only [add_zero, sub_zero]
  refine ⟨fun h ↦ ?_, fun h x ↦ by simp [h]⟩
  have hneg := h (xStar - T xStar)
  rw [show xStar - T xStar - xStar = -T xStar by abel, inner_neg_right,
    real_inner_self_eq_norm_sq, neg_nonneg] at hneg
  exact norm_eq_zero.mp (le_antisymm (by nlinarith [norm_nonneg (T xStar)]) (norm_nonneg _))

/-- **Minty–monotone MVI inequality (`toReal` form)**: if $x^*$ solves the MVI for $(T, \varphi)$,
$T$ is monotone, $\varphi(y) \ne \top$, and $\lambda \ge 0$, then
$0 \le \langle \lambda T(y), y - x^* \rangle + \lambda \varphi(y) - \lambda \varphi(x^*)$. -/
theorem IsMVISolution.inner_smul_add_mul_sub_nonneg {T : H → H} {φ : H → EReal} {xStar y : H}
    {lam : ℝ} (hsol : IsMVISolution T φ xStar) (hmono : IsMonotoneOperator T)
    (hy : φ y ≠ ⊤) (hlam : 0 ≤ lam) :
    0 ≤ ⟪lam • T y, y - xStar⟫_ℝ + lam * (φ y).toReal - lam * (φ xStar).toReal := by
  have hbot : ∀ z, φ z ≠ ⊥ := hsol.apply_ne_bot
  have hmvi := ((isMVISolution_iff_toReal hbot).mp hsol).2 y hy
  have hop : 0 ≤ ⟪T y - T xStar, y - xStar⟫_ℝ := isMonotoneOperator_iff.mp hmono y xStar
  rw [inner_sub_left] at hop
  have hbase : 0 ≤ ⟪T y, y - xStar⟫_ℝ + (φ y).toReal - (φ xStar).toReal := by linarith
  have hmul := mul_nonneg hlam hbase
  rw [real_inner_smul_left]
  linarith

/-- **Minty–monotone MVI inequality (`EReal` form)**: if $x^*$ solves the MVI for $(T, \varphi)$,
$T$ is monotone, and $\lambda \ge 0$, then
$\lambda \varphi(x^*) \le \langle \lambda T(y), y - x^* \rangle + \lambda \varphi(y)$ for every
$y \in H$. -/
theorem IsMVISolution.le_add_of_isMonotoneOperator {T : H → H} {φ : H → EReal} {xStar : H}
    {lam : ℝ} (hsol : IsMVISolution T φ xStar) (hmono : IsMonotoneOperator T)
    (hlam : 0 ≤ lam) (y : H) :
    (lam : EReal) * φ xStar ≤ (⟪lam • T y, y - xStar⟫_ℝ : EReal) + (lam : EReal) * φ y := by
  rcases eq_or_lt_of_le hlam with rfl | hlam_pos
  · simp
  · rcases eq_or_ne (φ y) ⊤ with hy | hy
    · rw [hy, EReal.coe_mul_top_of_pos hlam_pos, EReal.add_top_of_ne_bot (EReal.coe_ne_bot _)]
      exact le_top
    · have hineq := hsol.inner_smul_add_mul_sub_nonneg hmono hy hlam
      rw [← EReal.coe_toReal hsol.ne_top hsol.ne_bot,
        ← EReal.coe_toReal hy (hsol.apply_ne_bot y), ← EReal.coe_mul, ← EReal.coe_mul,
        ← EReal.coe_add, EReal.coe_le_coe_iff]
      linarith

end MVIDefs

/-! ### 2. Stampacchia Variational Inequality and Indicator Reduction -/

section StampacchiaVI

/-- The characteristic indicator `VariationalAnalysis.charIndicator C` is proper
(`TauCeti.IsProper`) if and only if $C$ is nonempty. -/
theorem isProper_charIndicator_iff {E : Type*} {C : Set E} :
    TauCeti.IsProper (VariationalAnalysis.charIndicator C) ↔ C.Nonempty := by
  rw [TauCeti.isProper_iff]
  refine ⟨fun ⟨_, x₀, hx₀⟩ ↦ ⟨x₀, ?_⟩,
    fun ⟨x₀, hx₀⟩ ↦ ⟨VariationalAnalysis.charIndicator_ne_bot C, x₀, ?_⟩⟩
  · rwa [ne_eq, VariationalAnalysis.charIndicator_eq_top_iff, not_not] at hx₀
  · rwa [ne_eq, VariationalAnalysis.charIndicator_eq_top_iff, not_not]

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Specializing $\varphi$ to `VariationalAnalysis.charIndicator C` reduces `IsMVISolution` to the
classical Stampacchia variational inequality `GameTheory.IsVariationalInequalitySol C T xStar`. -/
@[simp]
theorem isMVISolution_charIndicator_iff {T : H → H} {C : Set H} {xStar : H} :
    IsMVISolution T (VariationalAnalysis.charIndicator C) xStar ↔
      GameTheory.IsVariationalInequalitySol C T xStar := by
  rw [isMVISolution_iff_toReal (VariationalAnalysis.charIndicator_ne_bot C),
    GameTheory.isVariationalInequalitySol_iff]
  simp only [ne_eq, VariationalAnalysis.charIndicator_eq_top_iff, not_not]
  refine and_congr_right fun hxStar ↦ forall₂_congr fun x hx ↦ ?_
  rw [VariationalAnalysis.charIndicator_of_mem hxStar, VariationalAnalysis.charIndicator_of_mem hx,
    EReal.toReal_zero, add_zero, sub_zero]

/-- On a complete real inner product space, the proximal operator of the characteristic indicator
`VariationalAnalysis.charIndicator C` of a nonempty closed convex set $C$ with step $\tau > 0$
coincides with the nearest-point projection `Metric.nearestPointProj C`. -/
theorem proximalMap_charIndicator_eq_nearestPointProj [CompleteSpace H] {C : Set H}
    (hC_ne : C.Nonempty) (hC_cl : IsClosed C) (hC_conv : Convex ℝ C) {τ : ℝ≥0} (hτ : 0 < τ)
    (x : H) :
    TauCeti.proximalMap (VariationalAnalysis.charIndicator C) τ x =
      Metric.nearestPointProj C x := by
  symm
  have hprop : TauCeti.IsProper (VariationalAnalysis.charIndicator C) :=
    isProper_charIndicator_iff.mpr hC_ne
  have hepi : Convex ℝ {p : H × ℝ | VariationalAnalysis.charIndicator C p.1 ≤ (p.2 : EReal)} :=
    VariationalAnalysis.convex_epigraph_charIndicator_iff.mpr hC_conv
  have hlsc : LowerSemicontinuous (VariationalAnalysis.charIndicator C) :=
    VariationalAnalysis.lowerSemicontinuous_charIndicator_iff.mpr hC_cl
  rw [TauCeti.eq_proximalMap_iff_mem_moreauYosidaResolvent hprop hepi hlsc hτ,
    TauCeti.mem_moreauYosidaResolvent_iff_mem_subdifferential hprop hepi hτ,
    VariationalAnalysis.mem_subdifferential_charIndicator_iff]
  have hunp : x ∈ Metric.unpSet C := by
    rw [Metric.unpSet_eq_univ_of_isClosed_convex hC_ne hC_cl hC_conv]
    exact mem_univ x
  have hmem : Metric.nearestPointProj C x ∈ Metric.metricProjSet C x := by
    rw [Metric.metricProjSet_eq_singleton_of_mem_unpSet hunp]
    exact mem_singleton _
  obtain ⟨hpC, hinner⟩ := (Metric.mem_metricProjSet_iff_inner_le_zero hC_conv).mp hmem
  refine ⟨hpC, fun z hz ↦ ?_⟩
  rw [innerₗ_apply_apply, real_inner_smul_right, real_inner_comm]
  exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr (NNReal.coe_nonneg τ)) (hinner z hz)

end StampacchiaVI

/-! ### 3. First-Order Smooth Convex Optimality and Monotone Inclusions -/

section SmoothConvexOptimality

private lemma tendsto_inv_mul_sub_of_hasFDerivAt {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : E → ℝ} {f' : E →L[ℝ] ℝ} {x : E} (hf_deriv : HasFDerivAt f f' x)
    (v : E) :
    Tendsto (fun t : ℝ ↦ t⁻¹ * (f (x + t • v) - f x)) (𝓝[>] (0 : ℝ)) (𝓝 (f' v)) := by
  have hline : HasDerivAt (fun t : ℝ ↦ x + t • v) v 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add x
  have hcomp : HasDerivAt (fun t : ℝ ↦ f (x + t • v)) (f' v) 0 := by
    have hf0 : HasFDerivAt f f' (x + (0 : ℝ) • v) := by simpa using hf_deriv
    exact hf0.comp_hasDerivAt 0 hline
  have hsub : Ioi (0 : ℝ) ⊆ ({0} : Set ℝ)ᶜ := fun _ ht ↦ ne_of_gt ht
  have h0 := (hasDerivAt_iff_tendsto_slope_zero.mp hcomp).mono_left (nhdsWithin_mono (0 : ℝ) hsub)
  have hfx : f (x + (0 : ℝ) • v) = f x := by simp
  simpa only [zero_add, hfx, smul_eq_mul] using h0

/-- First-order global subgradient inequality for a differentiable convex function: if $f$ is
convex on $C$, $x, y \in C$, and $f$ has Fréchet derivative $f'$ at $x$, then
$f'(y - x) \le f(y) - f(x)$. -/
theorem fderiv_le_sub_of_convexOn {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {C : Set H} {f : H → ℝ} {f' : H →L[ℝ] ℝ} {x y : H}
    (hf_conv : ConvexOn ℝ C f) (hx : x ∈ C) (hy : y ∈ C) (hf_deriv : HasFDerivAt f f' x) :
    f' (y - x) ≤ f y - f x := by
  have hslope := tendsto_inv_mul_sub_of_hasFDerivAt hf_deriv (y - x)
  have hev : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), t⁻¹ * (f (x + t • (y - x)) - f x) ≤ f y - f x := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
    have hcomb : (1 - t) • x + t • y = x + t • (y - x) := by
      rw [sub_smul, one_smul, smul_sub]
      abel
    have hcvx := hf_conv.2 hx hy (sub_nonneg.mpr ht.2.le) ht.1.le (sub_add_cancel 1 t)
    rw [hcomb, smul_eq_mul, smul_eq_mul] at hcvx
    have hsub : f (x + t • (y - x)) - f x ≤ t * (f y - f x) := by linarith
    exact (inv_mul_le_iff₀ ht.1).mpr hsub
  exact le_of_tendsto hslope hev

/-- **First-order optimality condition for smooth convex minimization (Fréchet form)**: for a
convex function $f : H \to \mathbb{R}$ on $C$ with Fréchet derivative $f'$ at $x \in C$, $x$
minimizes $f$ on $C$ if and only if $f'(y - x) \ge 0$ for all $y \in C$. -/
theorem isMinOn_iff_forall_fderiv_nonneg {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {C : Set H} {f : H → ℝ} {f' : H →L[ℝ] ℝ} {x : H}
    (hf_conv : ConvexOn ℝ C f) (hx : x ∈ C) (hf_deriv : HasFDerivAt f f' x) :
    IsMinOn f C x ↔ ∀ y ∈ C, 0 ≤ f' (y - x) := by
  rw [isMinOn_iff]
  refine ⟨fun hmin y hy ↦ ?_, fun hnn y hy ↦ ?_⟩
  · have hslope := tendsto_inv_mul_sub_of_hasFDerivAt hf_deriv (y - x)
    have hev : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), 0 ≤ t⁻¹ * (f (x + t • (y - x)) - f x) := by
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
      have hmem : x + t • (y - x) ∈ C := by
        have hcomb : (1 - t) • x + t • y = x + t • (y - x) := by
          rw [sub_smul, one_smul, smul_sub]
          abel
        rw [← hcomb]
        exact hf_conv.1 hx hy (sub_nonneg.mpr ht.2.le) ht.1.le (sub_add_cancel 1 t)
      exact mul_nonneg (inv_nonneg.mpr ht.1.le) (sub_nonneg.mpr (hmin _ hmem))
    exact ge_of_tendsto hslope hev
  · linarith [hnn y hy, fderiv_le_sub_of_convexOn hf_conv hx hy hf_deriv]

/-- **First-order optimality condition for smooth convex minimization (Hilbert gradient form)**:
on a complete real inner product space, if $f : H \to \mathbb{R}$ is convex on $C$ and
differentiable at $x \in C$, then $x$ minimizes $f$ on $C$ if and only if
$\langle \nabla f(x), y - x \rangle \ge 0$ for all $y \in C$. -/
theorem isMinOn_iff_forall_inner_gradient_nonneg {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {C : Set H} {f : H → ℝ} {x : H}
    (hf_conv : ConvexOn ℝ C f) (hx : x ∈ C) (hf_diff : DifferentiableAt ℝ f x) :
    IsMinOn f C x ↔ ∀ y ∈ C, 0 ≤ ⟪gradient f x, y - x⟫_ℝ := by
  have hf_deriv : HasFDerivAt f (InnerProductSpace.toDual ℝ H (gradient f x)) x :=
    hasGradientAt_iff_hasFDerivAt.mp hf_diff.hasGradientAt
  simpa only [InnerProductSpace.toDual_apply_apply] using
    isMinOn_iff_forall_fderiv_nonneg hf_conv hx hf_deriv

end SmoothConvexOptimality

section MonotoneInclusion

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- **Subdifferential inclusion characterization**: $x^*$ solves the mixed variational inequality
for $(T, \varphi)$ if and only if $-T(x^*) \in \partial \varphi(x^*)$. -/
theorem isMVISolution_iff_neg_mem_subdifferential {T : H → H} {φ : H → EReal} {xStar : H} :
    IsMVISolution T φ xStar ↔ -T xStar ∈ TauCeti.subdifferential (innerₗ H) φ xStar := by
  rw [isMVISolution_iff, TauCeti.mem_subdifferential_iff]
  refine and_congr_right fun hx_bot ↦ and_congr_right fun hx_top ↦ forall_congr' fun x ↦ ?_
  rw [innerₗ_apply_apply, inner_neg_right, real_inner_comm (x - xStar) (T xStar),
    ← EReal.coe_toReal hx_top hx_bot]
  rcases eq_or_ne (φ x) ⊥ with hx | hx
  · rw [hx, EReal.add_bot, le_bot_iff, le_bot_iff, ← EReal.coe_add]
    simp [EReal.coe_ne_bot]
  · rcases eq_or_ne (φ x) ⊤ with hxt | hxt
    · rw [hxt, EReal.add_top_of_ne_bot (EReal.coe_ne_bot _)]
      simp
    · rw [← EReal.coe_toReal hxt hx, ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff,
        EReal.coe_le_coe_iff]
      constructor <;> intro h <;> linarith

/-- **Monotone inclusion zero-set characterization**: $x^*$ solves the MVI for $(T, \varphi)$ if
and only if $0 \in (T + \partial \varphi)(x^*)$, i.e., $x^*$ belongs to the zero set of
`MonotoneOperator.opAdd (MonotoneOperator.ofFun T) (TauCeti.subdifferential (innerₗ H) φ)`. -/
theorem isMVISolution_iff_mem_zeroSet_opAdd {T : H → H} {φ : H → EReal} {xStar : H} :
    IsMVISolution T φ xStar ↔
      xStar ∈ MonotoneOperator.zeroSet
        (MonotoneOperator.opAdd (MonotoneOperator.ofFun T)
          (TauCeti.subdifferential (innerₗ H) φ)) := by
  rw [isMVISolution_iff_neg_mem_subdifferential, MonotoneOperator.mem_zeroSet_iff,
    MonotoneOperator.mem_opAdd_iff]
  simp only [MonotoneOperator.mem_ofFun_iff, exists_eq_left]
  refine ⟨fun h ↦ ⟨-T xStar, h, add_neg_cancel (T xStar)⟩, fun ⟨v, hv, hsum⟩ ↦ ?_⟩
  have hv_eq : v = -T xStar := eq_neg_of_add_eq_zero_right hsum
  exact hv_eq ▸ hv

/-- **Composite smooth-plus-nonsmooth convex optimization reduction (Fréchet form)**: if
$f : H \to \mathbb{R}$ is convex on $H$ with Fréchet derivative `innerSL ℝ (T xStar)` at $x^*$,
$\varphi$ avoids $\bot$ everywhere and has convex real epigraph, then $x^*$ solves the MVI for
$(T, \varphi)$ if and only if $\varphi(x^*) \ne \top$ and $x^*$ globally minimizes $f + \varphi$. -/
theorem isMVISolution_iff_isMinOn_add_of_hasFDerivAt {T : H → H} {f : H → ℝ} {φ : H → EReal}
    {xStar : H} (hf_conv : ConvexOn ℝ univ f)
    (hf_deriv : HasFDerivAt f (innerSL ℝ (T xStar)) xStar)
    (hφ_conv : Convex ℝ {p : H × ℝ | φ p.1 ≤ (p.2 : EReal)}) (hbot : ∀ x, φ x ≠ ⊥) :
    IsMVISolution T φ xStar ↔
      φ xStar ≠ ⊤ ∧ IsMinOn (fun x ↦ (f x : EReal) + φ x) univ xStar := by
  rw [isMVISolution_iff_toReal hbot, isMinOn_univ_iff]
  refine and_congr_right fun hx_top ↦ ⟨fun hmvi x ↦ ?_, fun hmin y hy_top ↦ ?_⟩
  · rcases eq_or_ne (φ x) ⊤ with hx | hx
    · rw [hx, EReal.add_top_of_ne_bot (EReal.coe_ne_bot _)]
      exact le_top
    · have hf_sub := fderiv_le_sub_of_convexOn hf_conv (mem_univ xStar) (mem_univ x) hf_deriv
      rw [innerSL_apply_apply] at hf_sub
      have hy := hmvi x hx
      rw [← EReal.coe_toReal hx_top (hbot xStar), ← EReal.coe_toReal hx (hbot x),
        ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff]
      linarith
  · have hslope : Tendsto (fun t : ℝ ↦ t⁻¹ * (f (xStar + t • (y - xStar)) - f xStar))
        (𝓝[>] (0 : ℝ)) (𝓝 ⟪T xStar, y - xStar⟫_ℝ) := by
      simpa only [innerSL_apply_apply] using
        tendsto_inv_mul_sub_of_hasFDerivAt hf_deriv (y - xStar)
    have hev : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ),
        (φ xStar).toReal - (φ y).toReal ≤ t⁻¹ * (f (xStar + t • (y - xStar)) - f xStar) := by
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
      set z := xStar + t • (y - xStar)
      have hz_eq : (1 - t) • xStar + t • y = z := by
        simp only [z, sub_smul, one_smul, smul_sub]
        abel
      have hepi := TauCeti.le_coe_of_convex_epigraph hφ_conv hx_top hy_top
        (sub_nonneg.mpr ht.2.le) ht.1.le (sub_add_cancel 1 t)
      rw [hz_eq] at hepi
      have hmin_z := hmin z
      have hchain : ((f xStar + (φ xStar).toReal : ℝ) : EReal) ≤
          ((f z + ((1 - t) * (φ xStar).toReal + t * (φ y).toReal) : ℝ) : EReal) := by
        rw [EReal.coe_add, EReal.coe_toReal hx_top (hbot xStar)]
        exact hmin_z.trans (by rw [EReal.coe_add]; exact add_le_add le_rfl hepi)
      rw [EReal.coe_le_coe_iff] at hchain
      have hmul : t * ((φ xStar).toReal - (φ y).toReal) ≤ f z - f xStar := by linarith
      exact (le_inv_mul_iff₀ ht.1).mpr hmul
    linarith [ge_of_tendsto hslope hev]

/-- **Composite smooth-plus-nonsmooth convex optimization reduction (Hilbert gradient form)**:
on a complete real inner product space, if $f : H \to \mathbb{R}$ is convex on $H$ with Riesz
gradient $T(x^*)$ at $x^*$ and $\varphi$ avoids $\bot$ and has convex real epigraph, then $x^*$
solves the MVI for $(T, \varphi)$ if and only if $\varphi(x^*) \ne \top$ and $x^*$ globally
minimizes $f + \varphi$. -/
theorem isMVISolution_iff_isMinOn_add_of_hasGradientAt [CompleteSpace H] {T : H → H}
    {f : H → ℝ} {φ : H → EReal} {xStar : H} (hf_conv : ConvexOn ℝ univ f)
    (hf_grad : HasGradientAt f (T xStar) xStar)
    (hφ_conv : Convex ℝ {p : H × ℝ | φ p.1 ≤ (p.2 : EReal)}) (hbot : ∀ x, φ x ≠ ⊥) :
    IsMVISolution T φ xStar ↔
      φ xStar ≠ ⊤ ∧ IsMinOn (fun x ↦ (f x : EReal) + φ x) univ xStar := by
  have hf_deriv : HasFDerivAt f (innerSL ℝ (T xStar)) xStar :=
    (ContinuousLinearMap.ext fun _ ↦ rfl :
      InnerProductSpace.toDual ℝ H (T xStar) = innerSL ℝ (T xStar)) ▸ hf_grad.hasFDerivAt
  exact isMVISolution_iff_isMinOn_add_of_hasFDerivAt hf_conv hf_deriv hφ_conv hbot

/-- **Nonsmooth minimization reduction ($T = 0$)**: for a proper functional $\varphi$, $x^*$ solves
`IsMVISolution 0 φ xStar` if and only if $x^*$ globally minimizes $\varphi$ on $H$. -/
theorem isMVISolution_zero_op_iff_isMinOn {φ : H → EReal} {xStar : H} (hφ : TauCeti.IsProper φ) :
    IsMVISolution 0 φ xStar ↔ IsMinOn φ univ xStar := by
  rw [isMVISolution_iff_neg_mem_subdifferential]
  simp only [Pi.zero_apply, neg_zero]
  exact TauCeti.zero_mem_subdifferential_iff_isMinOn (innerₗ H) hφ xStar

end MonotoneInclusion

/-! ### 4. Generalized Complementarity Problem on Convex Cones -/

section Complementarity

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The *dual cone* $C^* = \{u \in H \mid \forall y \in C,\; 0 \le \langle u, y \rangle\}$ of a
subset $C \subseteq H$. -/
def dualCone (C : Set H) : Set H :=
  {u : H | ∀ y ∈ C, 0 ≤ ⟪u, y⟫_ℝ}

/-- Definitional set-builder formula for `dualCone`. -/
theorem dualCone_def (C : Set H) :
    dualCone C = {u : H | ∀ y ∈ C, 0 ≤ ⟪u, y⟫_ℝ} := by
  rfl

/-- Membership characterization for `dualCone`. -/
@[simp, grind =]
theorem mem_dualCone_iff {C : Set H} {u : H} :
    u ∈ dualCone C ↔ ∀ y ∈ C, 0 ≤ ⟪u, y⟫_ℝ :=
  Iff.rfl

/-- On a complete real inner product space, the underlying set of `ProperCone.innerDual C` agrees
with `dualCone C`. -/
theorem coe_innerDual_eq_dualCone [CompleteSpace H] (C : Set H) :
    (ProperCone.innerDual C : Set H) = dualCone C := by
  ext u
  simp only [SetLike.mem_coe, ProperCone.mem_innerDual, mem_dualCone_iff]
  exact forall₂_congr fun y _ ↦ by rw [real_inner_comm]

/-- Quantifying the dual-cone condition over the whole space $H$ instead of $C$ collapses the set
to $\{0\}$ on any real inner product space. -/
theorem sourceDualCone_eq_singleton_zero :
    {u : H | ∀ y : H, 0 ≤ ⟪u, y⟫_ℝ} = {0} := by
  ext u
  simp only [mem_ofPred_eq, mem_singleton_iff]
  refine ⟨fun h ↦ ?_, fun h y ↦ by simp [h]⟩
  have hneg := h (-u)
  rw [inner_neg_right, real_inner_self_eq_norm_sq, neg_nonneg] at hneg
  exact norm_eq_zero.mp (le_antisymm (by nlinarith [norm_nonneg u]) (norm_nonneg u))

/-- Counterexample showing that replacing `dualCone C` with $\{u \in \mathbb{R} \mid \forall y \in
\mathbb{R},\; 0 \le \langle u, y \rangle\}$ breaks the equivalence between Stampacchia variational
inequalities and complementarity on the proper cone $[0, \infty) \subseteq \mathbb{R}$: $x = 0$
solves the VI for $T \equiv 1$ while $T(0) = 1 \notin \{0\}$. -/
theorem vi_not_equiv_sourceDualCone_counterexample :
    GameTheory.IsVariationalInequalitySol (Ici (0 : ℝ)) (fun _ ↦ (1 : ℝ)) 0 ∧
      (1 : ℝ) ∉ {u : ℝ | ∀ y : ℝ, 0 ≤ ⟪u, y⟫_ℝ} := by
  refine ⟨?_, ?_⟩
  · rw [GameTheory.isVariationalInequalitySol_iff]
    refine ⟨Set.self_mem_Ici, fun y hy ↦ ?_⟩
    simpa [RCLike.inner_apply] using Set.mem_Ici.mp hy
  · rw [sourceDualCone_eq_singleton_zero]
    simp

/-- A point $x \in H$ solves the *generalized complementarity problem* on $C \subseteq H$ for
$T : H \to H$ if $x \in C$, $T(x) \in C^*$, and $\langle T(x), x \rangle = 0$. -/
def IsComplementaritySolution (T : H → H) (C : Set H) (x : H) : Prop :=
  x ∈ C ∧ T x ∈ dualCone C ∧ ⟪T x, x⟫_ℝ = 0

/-- Definitional equality for `IsComplementaritySolution`. -/
theorem isComplementaritySolution_def (T : H → H) (C : Set H) (x : H) :
    IsComplementaritySolution T C x = (x ∈ C ∧ T x ∈ dualCone C ∧ ⟪T x, x⟫_ℝ = 0) := by
  rfl

/-- Unfolding characterization of `IsComplementaritySolution`. -/
@[simp, grind =]
theorem isComplementaritySolution_iff {T : H → H} {C : Set H} {x : H} :
    IsComplementaritySolution T C x ↔ x ∈ C ∧ T x ∈ dualCone C ∧ ⟪T x, x⟫_ℝ = 0 :=
  Iff.rfl

/-- **Variational inequality–complementarity equivalence**: if $C \subseteq H$ contains $0$ and is
closed under addition, then `GameTheory.IsVariationalInequalitySol C T x` holds if and only if
`IsComplementaritySolution T C x` holds. -/
theorem isVariationalInequalitySol_iff_isComplementaritySolution {T : H → H} {C : Set H}
    (h0 : (0 : H) ∈ C) (hadd : ∀ ⦃u⦄, u ∈ C → ∀ ⦃v⦄, v ∈ C → u + v ∈ C) {x : H} :
    GameTheory.IsVariationalInequalitySol C T x ↔ IsComplementaritySolution T C x := by
  rw [GameTheory.isVariationalInequalitySol_iff, isComplementaritySolution_iff, mem_dualCone_iff]
  refine ⟨fun ⟨hx, hvi⟩ ↦ ⟨hx, ?_, ?_⟩, fun ⟨hx, hdual, horth⟩ ↦ ⟨hx, fun y hy ↦ ?_⟩⟩
  · intro y hy
    simpa [add_sub_cancel_right] using hvi (y + x) (hadd hy hx)
  · have hle : ⟪T x, x⟫_ℝ ≤ 0 := by
      have h := hvi 0 h0
      rwa [zero_sub, inner_neg_right, neg_nonneg] at h
    have hge : 0 ≤ ⟪T x, x⟫_ℝ := by
      simpa [add_sub_cancel_right] using hvi (x + x) (hadd hx hx)
    exact le_antisymm hle hge
  · rw [inner_sub_right, horth, sub_zero]
    exact hdual y hy

/-- Complementarity equivalence for a convex cone $K$ containing $0$. -/
theorem isVariationalInequalitySol_convexCone_iff_isComplementaritySolution {T : H → H}
    {K : ConvexCone ℝ H} (h0 : (0 : H) ∈ K) {x : H} :
    GameTheory.IsVariationalInequalitySol (K : Set H) T x ↔
      IsComplementaritySolution T (K : Set H) x :=
  isVariationalInequalitySol_iff_isComplementaritySolution h0 fun _ hu _ hv ↦ K.add_mem hu hv

/-- Complementarity equivalence for a proper cone $K$ (which contains $0$ and is closed under
addition). -/
theorem isVariationalInequalitySol_properCone_iff_isComplementaritySolution {T : H → H}
    (K : ProperCone ℝ H) {x : H} :
    GameTheory.IsVariationalInequalitySol (K : Set H) T x ↔
      IsComplementaritySolution T (K : Set H) x :=
  isVariationalInequalitySol_iff_isComplementaritySolution K.zero_mem
    fun _ hu _ hv ↦ K.add_mem hu hv

end Complementarity

/-! ### 5. Monotonicity Hierarchy and Lipschitz Operators -/

section OperatorClasses

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Global monotonicity `IsMonotoneOperator T` coincides with
`GameTheory.IsMonotoneOperatorOn Set.univ T`. -/
theorem isMonotoneOperator_iff_isMonotoneOperatorOn_univ {T : H → H} :
    IsMonotoneOperator T ↔ GameTheory.IsMonotoneOperatorOn Set.univ T := by
  rw [isMonotoneOperator_iff, GameTheory.isMonotoneOperatorOn_iff]
  simp

/-- Global $\lambda$-strong monotonicity `IsStronglyMonotoneOperator lam T` coincides with
`GameTheory.IsStronglyMonotoneOperatorOn Set.univ lam T`. -/
theorem isStronglyMonotoneOperator_iff_isStronglyMonotoneOperatorOn_univ {lam : ℝ} {T : H → H} :
    IsStronglyMonotoneOperator lam T ↔ GameTheory.IsStronglyMonotoneOperatorOn Set.univ lam T := by
  rw [isStronglyMonotoneOperator_iff, GameTheory.isStronglyMonotoneOperatorOn_iff]
  simp

/-- Every $\lambda$-strongly monotone operator with $\lambda > 0$ is globally strictly monotone
(`GameTheory.IsStrictlyMonotoneOperatorOn Set.univ T`). -/
theorem IsStronglyMonotoneOperator.isStrictlyMonotoneOperatorOn_univ {lam : ℝ} {T : H → H}
    (hT : IsStronglyMonotoneOperator lam T) (hlam : 0 < lam) :
    GameTheory.IsStrictlyMonotoneOperatorOn Set.univ T :=
  (isStronglyMonotoneOperator_iff_isStronglyMonotoneOperatorOn_univ.mp
    hT).isStrictlyMonotoneOperatorOn hlam

/-- Every globally strictly monotone operator is monotone. -/
theorem isMonotoneOperator_of_isStrictlyMonotoneOperatorOn_univ {T : H → H}
    (hT : GameTheory.IsStrictlyMonotoneOperatorOn Set.univ T) : IsMonotoneOperator T :=
  isMonotoneOperator_iff_isMonotoneOperatorOn_univ.mpr hT.isMonotoneOperatorOn

/-- The constant zero operator $0 : H \to H$ is monotone. -/
theorem isMonotoneOperator_zero : IsMonotoneOperator (0 : H → H) := by
  rw [isMonotoneOperator_iff]
  intro x y
  simp

/-- On any nontrivial real inner product space, the zero operator is not $\lambda$-strongly
monotone for any $\lambda > 0$, showing that monotonicity is strictly weaker than strong
monotonicity. -/
theorem not_isStronglyMonotoneOperator_zero [Nontrivial H] {lam : ℝ} (hlam : 0 < lam) :
    ¬ IsStronglyMonotoneOperator lam (0 : H → H) := by
  intro h
  obtain ⟨x, hx⟩ := exists_ne (0 : H)
  have hineq := isStronglyMonotoneOperator_iff.mp h x 0
  simp only [Pi.zero_apply, sub_zero, inner_zero_left] at hineq
  exact not_lt_of_ge hineq (mul_pos hlam (sq_pos_of_pos (norm_pos_iff.mpr hx)))

/-- On any nontrivial real inner product space, the zero operator is not globally strictly
monotone. -/
theorem not_isStrictlyMonotoneOperatorOn_univ_zero [Nontrivial H] :
    ¬ GameTheory.IsStrictlyMonotoneOperatorOn Set.univ (0 : H → H) := by
  intro h
  obtain ⟨x, hx⟩ := exists_ne (0 : H)
  have hlt :=
    (GameTheory.isStrictlyMonotoneOperatorOn_iff.mp h) x (mem_univ x) 0 (mem_univ 0) hx
  simp at hlt

/-- **Uniqueness of MVI solutions under strict monotonicity**: if $T : H \to H$ is strictly
monotone on $H$, then for every $\varphi : H \to \overline{\mathbb{R}}$, `mviSolutionSet T φ`
contains at most one point. -/
theorem subsingleton_mviSolutionSet_of_isStrictlyMonotoneOperatorOn_univ {T : H → H}
    (hT : GameTheory.IsStrictlyMonotoneOperatorOn Set.univ T) (φ : H → EReal) :
    (mviSolutionSet T φ).Subsingleton := by
  intro x₁ hx₁ x₂ hx₂
  rw [mem_mviSolutionSet_iff] at hx₁ hx₂
  by_contra hne
  have h1 := ((isMVISolution_iff_toReal hx₁.apply_ne_bot).mp hx₁).2 x₂ hx₂.ne_top
  have h2 := ((isMVISolution_iff_toReal hx₂.apply_ne_bot).mp hx₂).2 x₁ hx₁.ne_top
  have hsum : 0 ≤ -⟪T x₁ - T x₂, x₁ - x₂⟫_ℝ := by
    have hrew : -⟪T x₁ - T x₂, x₁ - x₂⟫_ℝ = ⟪T x₁, x₂ - x₁⟫_ℝ + ⟪T x₂, x₁ - x₂⟫_ℝ := by
      rw [inner_sub_left, show x₂ - x₁ = -(x₁ - x₂) by abel, inner_neg_right]
      ring
    linarith
  have hlt :=
    (GameTheory.isStrictlyMonotoneOperatorOn_iff.mp hT) x₁ (mem_univ _) x₂ (mem_univ _) hne
  exact not_lt_of_ge (neg_nonneg.mp hsum) hlt

end OperatorClasses

section LipschitzOperator

variable {H : Type*} [NormedAddCommGroup H]

/-- Norm-difference characterization of Mathlib's `LipschitzWith L T` on a normed additive group. -/
theorem lipschitzWith_iff_forall_norm_sub_le {L : ℝ≥0} {T : H → H} :
    LipschitzWith L T ↔ ∀ x y : H, ‖T x - T y‖ ≤ (L : ℝ) * ‖x - y‖ := by
  refine ⟨fun h x y ↦ ?_, fun h ↦ LipschitzWith.of_dist_le_mul fun x y ↦ ?_⟩
  · simpa only [dist_eq_norm] using h.dist_le_mul x y
  · simpa only [dist_eq_norm] using h x y

end LipschitzOperator

end Papers.arxiv_2406_19345
