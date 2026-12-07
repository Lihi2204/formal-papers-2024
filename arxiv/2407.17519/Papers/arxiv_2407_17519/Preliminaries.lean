module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anton Klimza, Alexander Gasnikov, Fedor
   Stonyakin, Mohammad Alkousa, "Universal methods for variational inequalities: deterministic
   and stochastic cases", arXiv:2407.17519v2 (submitted 2024-07-17; updated 2024-10-03),
   https://arxiv.org/abs/2407.17519v2. Original paper copyright (c) 2024 Anton Klimza, Alexander
   Gasnikov, Fedor Stonyakin, and Mohammad Alkousa, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4 (formalization code licensed under
   Apache-2.0; see formalization.yaml); no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Topology.EMetricSpace.Lipschitz

import PaperLib.Topology.FixedPoint.KyFanEquilibrium
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Convex.Deriv
import Mathlib.MeasureTheory.Measure.Dirac.Basic

/-!
# Preliminaries and Problem Statement for Universal Variational Inequality Methods

Euclidean variational inequality preliminaries on $\mathbb{R}^n$ (`EuclideanSpace ℝ (Fin n)`),
covering the positive-part operator $|x|_+ = \max\{0, x\}$, diameter-bounded domains, monotone and
Hölder-continuous operators ($\nu \in [0, 1]$, including discontinuous bounded-variation operators
at $\nu = 0$), Minty (weak) and Stampacchia (strong) variational inequalities with Minty's
equivalence and KKM/Ky Fan existence theorems, canonical reductions of constrained convex
minimization, convex-concave saddle-point problems, and fixed-point problems to Stampacchia
variational inequalities, the restricted gap (merit) function $\mathrm{Gap}(\widehat{x})$ with
complete `sSup` boundedness and Lipschitz/measurability guards, unbiased bounded-variance
stochastic variational inequality oracles, and a concrete joint non-vacuity witness on
`EuclideanSpace ℝ (Fin 2)`.

## Main declarations

- `Papers.arxiv_2407_17519.posPart`, `posPart_def`, `posPart_nonneg`, `le_posPart`,
  `posPart_of_nonneg`, `posPart_of_nonpos`, `posPart_le_iff`: positive part $|x|_+ = \max\{0, x\}$.
- `Papers.arxiv_2407_17519.IsDiameterBounded`, `IsMonotoneOn`, `IsHolderOn`: Euclidean diameter
  bound, operator monotonicity, and $(\nu, L_\nu)$-Hölder continuity on $Q \subseteq \mathbb{R}^n$
  with continuity for $\nu > 0$ and uniform norm bounds across all $\nu \in [0, 1]$.
- `Papers.arxiv_2407_17519.IsMintyVISolution`, `IsStampacchiaVISolution`,
  `isMintyVISolution_iff_isStampacchiaVISolution`, `exists_isMintyVISolution`,
  `exists_isStampacchiaVISolution`: Minty and Stampacchia variational inequality solutions,
  equivalence under convexity, continuity, and monotonicity, and solution existence on nonempty
  compact convex domains under standard Lean axioms.
- `Papers.arxiv_2407_17519.isStampacchiaVISolution_iff_isMinOn`, `IsSaddlePoint`,
  `saddleOperator`, `finAddEquivProdL2`, `saddleSet`, `saddleOperatorEuclidean`,
  `saddleOperator_vi_iff_isSaddlePoint`, `isStampacchiaVISolution_saddleOperatorEuclidean_iff`,
  `fixedPointOp`, `isStampacchiaVISolution_fixedPointOp_of_isFixedPt`,
  `isStampacchiaVISolution_univ_fixedPointOp_iff`: convex minimization, convex-concave
  saddle-point, and fixed-point specializations of Stampacchia variational inequalities.
- `Papers.arxiv_2407_17519.viGap`, `IsApproxVISolution`, `bddAbove_viGap_image_of_norm_bdd`,
  `bddAbove_viGap_image_of_continuousOn`, `bddAbove_viGap_image_of_isHolderOn`,
  `exists_mem_eq_viGap`, `inner_le_viGap`, `viGap_le_iff`, `viGap_nonneg`,
  `viGap_eq_zero_iff_isMintyVISolution`, `lipschitzWith_viGap_of_norm_le`,
  `continuous_viGap_of_isHolderOn`, `measurable_viGap_of_isHolderOn`, `viGap_le_mul_of_norm_le`:
  restricted gap function $\mathrm{Gap}(\widehat{x}) = \sup_{u \in Q} \langle g(u), \widehat{x} - u
  \rangle$, `sSup` guards, attainment, Lipschitz continuity, measurability, and $\varepsilon$-gap
  approximate solutions.
- `Papers.arxiv_2407_17519.IsStochasticVIOracle`, `IsStochasticVIOracle.integrable_norm_sub`,
  `IsStochasticVIOracle.integral_norm_sub_le`, `IsStochasticVIOracle.integrable_norm`,
  `IsStochasticVIOracle.integral_norm_le`: unbiased bounded-variance stochastic oracle interface
  and $L^1$/$L^2$ moment bounds on probability spaces.
- `Papers.arxiv_2407_17519.exists_preliminaries_witness_fin2`: genuine two-dimensional intended
  domain witness on the closed unit ball in `EuclideanSpace ℝ (Fin 2)` with a non-Lipschitz
  $(1/2)$-Hölder monotone operator and Rademacher stochastic oracle.

## Source correspondence

Anchored to `arXiv:2407.17519v2` (`cas-sc-template.tex`, Section 2, Preliminaries and Problem
Statement, lines 201–278):
- Positive part $|x|_+$ (line 202): `posPart`.
- Compact convex domain diameter bound $D \ge \max_{x, y \in Q} \|x - y\|$ (line 204):
  `IsDiameterBounded`.
- Minty variational inequality (Equation (1), lines 205–207): `IsMintyVISolution`.
- Monotone operator (Equation (2), lines 209–211): `IsMonotoneOn`.
- Hölder-continuous operator (Equation (3), lines 213–217): `IsHolderOn`.
- Stampacchia variational inequality (Equation (4)) and Minty equivalence (lines 219–222):
  `IsStampacchiaVISolution`, `isMintyVISolution_iff_isStampacchiaVISolution`.
- Example 1 (Equation (5), lines 227–233): `isStampacchiaVISolution_iff_isMinOn`.
- Example 2 (Equation (6), lines 235–241): `IsSaddlePoint`, `saddleOperator`,
  `saddleSet`, `saddleOperatorEuclidean`, `saddleOperator_vi_iff_isSaddlePoint`,
  `isStampacchiaVISolution_saddleOperatorEuclidean_iff`.
- Example 3 (Equation (7), lines 243–250): `fixedPointOp`,
  `isStampacchiaVISolution_fixedPointOp_of_isFixedPt`,
  `isStampacchiaVISolution_univ_fixedPointOp_iff`.
- Restricted gap function (Equation (8)) and $\varepsilon$-approximate solution (Equation (9))
  (lines 252–261): `viGap`, `IsApproxVISolution`.
- Stochastic oracle (Equation (10)) and Assumption 1 (Equation (11), lines 266–278):
  `IsStochasticVIOracle`.
-/

public section

open Filter MeasureTheory Set
open scoped InnerProductSpace Topology

namespace Papers.arxiv_2407_17519

/-! ### Positive Part $|x|_+ = \max\{0, x\}$ -/

/-- The positive part $|x|_+ := \max\{0, x\}$ of a real number $x \in \mathbb{R}$. -/
@[expose] def posPart (x : ℝ) : ℝ :=
  max 0 x

/-- Definitional unfolding of `posPart`. -/
lemma posPart_def (x : ℝ) : posPart x = max 0 x := rfl

/-- The positive part `posPart x` is always nonnegative. -/
@[simp]
lemma posPart_nonneg (x : ℝ) : 0 ≤ posPart x := le_max_left 0 x

/-- Every real number is bounded above by its positive part. -/
lemma le_posPart (x : ℝ) : x ≤ posPart x := le_max_right 0 x

/-- On nonnegative reals, `posPart` is the identity. -/
lemma posPart_of_nonneg {x : ℝ} (hx : 0 ≤ x) : posPart x = x := max_eq_right hx

/-- On nonpositive reals, `posPart` vanishes. -/
lemma posPart_of_nonpos {x : ℝ} (hx : x ≤ 0) : posPart x = 0 := max_eq_left hx

/-- At zero, `posPart 0 = 0`. -/
@[simp]
lemma posPart_zero : posPart 0 = 0 := max_self 0

/-- Upper-bound characterization of `posPart`: $\max\{0, x\} \le y \iff 0 \le y \land x \le y$. -/
@[simp, grind =]
lemma posPart_le_iff {x y : ℝ} : posPart x ≤ y ↔ 0 ≤ y ∧ x ≤ y := max_le_iff

/-- Monotonicity of `posPart` on $\mathbb{R}$. -/
lemma posPart_mono : Monotone posPart := fun _ _ h ↦ max_le_max_left 0 h

/-! ### Diameter Bounds, Monotonicity, and Hölder Continuity -/

section DomainAndOperatorClasses

variable {n : ℕ} {Q Q' : Set (EuclideanSpace ℝ (Fin n))} {D ν Lν : ℝ}
  {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}

/-- Euclidean diameter bound on $Q \subseteq \mathbb{R}^n$: $\|x - y\| \le D$ for all
$x, y \in Q$. -/
@[expose] def IsDiameterBounded (Q : Set (EuclideanSpace ℝ (Fin n))) (D : ℝ) : Prop :=
  ∀ x ∈ Q, ∀ y ∈ Q, ‖x - y‖ ≤ D

/-- Definitional unfolding of `IsDiameterBounded`. -/
lemma isDiameterBounded_def (Q : Set (EuclideanSpace ℝ (Fin n))) (D : ℝ) :
    IsDiameterBounded Q D ↔ ∀ x ∈ Q, ∀ y ∈ Q, ‖x - y‖ ≤ D := Iff.rfl

/-- Logical characterization of `IsDiameterBounded`. -/
@[simp, grind =]
lemma isDiameterBounded_iff : IsDiameterBounded Q D ↔ ∀ x ∈ Q, ∀ y ∈ Q, ‖x - y‖ ≤ D := Iff.rfl

/-- Pairwise Euclidean distance bound from `IsDiameterBounded`. -/
lemma IsDiameterBounded.norm_sub_le (hD : IsDiameterBounded Q D)
    {x y : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Q) (hy : y ∈ Q) : ‖x - y‖ ≤ D :=
  hD x hx y hy

/-- Any diameter bound on a nonempty subset of $\mathbb{R}^n$ is nonnegative. -/
lemma IsDiameterBounded.nonneg_of_nonempty (hD : IsDiameterBounded Q D) (hQ : Q.Nonempty) :
    0 ≤ D := by
  rcases hQ with ⟨x, hx⟩
  simpa using hD x hx x hx

/-- Squared pairwise distance bound $\|x - y\|^2 \le D^2$ for $x, y \in Q$ under
`IsDiameterBounded Q D`. -/
lemma IsDiameterBounded.norm_sub_sq_le (hD : IsDiameterBounded Q D)
    {x y : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Q) (hy : y ∈ Q) : ‖x - y‖ ^ 2 ≤ D ^ 2 :=
  pow_le_pow_left₀ (norm_nonneg _) (hD x hx y hy) 2

/-- Every diameter-bounded subset of $\mathbb{R}^n$ is metrically bounded. -/
lemma IsDiameterBounded.isBounded (hD : IsDiameterBounded Q D) : Bornology.IsBounded Q := by
  rw [Metric.isBounded_iff]
  refine ⟨max 0 D, fun x hx y hy ↦ ?_⟩
  rw [dist_eq_norm]
  exact (hD x hx y hy).trans (le_max_right 0 D)

/-- Every metrically bounded subset of $\mathbb{R}^n$ admits a nonnegative diameter bound. -/
lemma exists_isDiameterBounded_of_isBounded (hQ : Bornology.IsBounded Q) :
    ∃ D, 0 ≤ D ∧ IsDiameterBounded Q D := by
  obtain ⟨C, hC⟩ := Metric.isBounded_iff.mp hQ
  refine ⟨max 0 C, le_max_left 0 C, fun x hx y hy ↦ ?_⟩
  rw [← dist_eq_norm]
  exact (hC hx hy).trans (le_max_right 0 C)

/-- Monotonicity of an operator $g : \mathbb{R}^n \to \mathbb{R}^n$ on $Q$:
$\langle g(x) - g(y), x - y \rangle \ge 0$ for all $x, y \in Q$. -/
@[expose] def IsMonotoneOn (Q : Set (EuclideanSpace ℝ (Fin n)))
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) : Prop :=
  ∀ x ∈ Q, ∀ y ∈ Q, 0 ≤ ⟪g x - g y, x - y⟫_ℝ

/-- Definitional unfolding of `IsMonotoneOn`. -/
lemma isMonotoneOn_def (Q : Set (EuclideanSpace ℝ (Fin n)))
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) :
    IsMonotoneOn Q g ↔ ∀ x ∈ Q, ∀ y ∈ Q, 0 ≤ ⟪g x - g y, x - y⟫_ℝ := Iff.rfl

/-- Logical characterization of `IsMonotoneOn`. -/
@[simp, grind =]
lemma isMonotoneOn_iff : IsMonotoneOn Q g ↔ ∀ x ∈ Q, ∀ y ∈ Q, 0 ≤ ⟪g x - g y, x - y⟫_ℝ := Iff.rfl

/-- Direct monotonicity inequality $0 \le \langle g(x) - g(y), x - y \rangle$ on $Q$. -/
lemma IsMonotoneOn.inner_sub_nonneg (hg : IsMonotoneOn Q g)
    {x y : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Q) (hy : y ∈ Q) : 0 ≤ ⟪g x - g y, x - y⟫_ℝ :=
  hg x hx y hy

/-- Antitone sign-flipped form $\langle g(y) - g(x), x - y \rangle \le 0$ for a monotone operator
$g$ on $Q$. -/
lemma IsMonotoneOn.inner_sub_nonpos (hg : IsMonotoneOn Q g)
    {x y : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Q) (hy : y ∈ Q) : ⟪g y - g x, x - y⟫_ℝ ≤ 0 := by
  have h := hg x hx y hy
  rw [show g y - g x = -(g x - g y) by abel, inner_neg_left]
  linarith

/-- Restriction to a subset preserves `IsMonotoneOn`. -/
lemma IsMonotoneOn.mono (hg : IsMonotoneOn Q g) (hsub : Q' ⊆ Q) : IsMonotoneOn Q' g :=
  fun x hx y hy ↦ hg x (hsub hx) y (hsub hy)

/-- Hölder continuity of an operator $g : \mathbb{R}^n \to \mathbb{R}^n$ on $Q$ with exponent
$\nu \in [0, 1]$ and constant $L_\nu \ge 0$:
$\|g(x) - g(y)\| \le L_\nu \|x - y\|^\nu$ for all $x, y \in Q$. -/
@[expose] def IsHolderOn (Q : Set (EuclideanSpace ℝ (Fin n))) (ν Lν : ℝ)
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) : Prop :=
  0 ≤ ν ∧ ν ≤ 1 ∧ 0 ≤ Lν ∧ ∀ x ∈ Q, ∀ y ∈ Q, ‖g x - g y‖ ≤ Lν * ‖x - y‖ ^ ν

/-- Definitional unfolding of `IsHolderOn`. -/
lemma isHolderOn_def (Q : Set (EuclideanSpace ℝ (Fin n))) (ν Lν : ℝ)
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) :
    IsHolderOn Q ν Lν g ↔
      0 ≤ ν ∧ ν ≤ 1 ∧ 0 ≤ Lν ∧ ∀ x ∈ Q, ∀ y ∈ Q, ‖g x - g y‖ ≤ Lν * ‖x - y‖ ^ ν := Iff.rfl

/-- Logical characterization of `IsHolderOn`. -/
@[simp, grind =]
lemma isHolderOn_iff :
    IsHolderOn Q ν Lν g ↔
      0 ≤ ν ∧ ν ≤ 1 ∧ 0 ≤ Lν ∧ ∀ x ∈ Q, ∀ y ∈ Q, ‖g x - g y‖ ≤ Lν * ‖x - y‖ ^ ν := Iff.rfl

/-- Nonnegativity $0 \le \nu$ of the Hölder exponent. -/
lemma IsHolderOn.nu_nonneg (h : IsHolderOn Q ν Lν g) : 0 ≤ ν := h.1

/-- Upper bound $\nu \le 1$ on the Hölder exponent. -/
lemma IsHolderOn.nu_le_one (h : IsHolderOn Q ν Lν g) : ν ≤ 1 := h.2.1

/-- Nonnegativity $0 \le L_\nu$ of the Hölder constant. -/
lemma IsHolderOn.const_nonneg (h : IsHolderOn Q ν Lν g) : 0 ≤ Lν := h.2.2.1

/-- Pairwise Hölder bound $\|g(x) - g(y)\| \le L_\nu \|x - y\|^\nu$ for $x, y \in Q$. -/
lemma IsHolderOn.norm_sub_le (h : IsHolderOn Q ν Lν g)
    {x y : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Q) (hy : y ∈ Q) :
    ‖g x - g y‖ ≤ Lν * ‖x - y‖ ^ ν :=
  h.2.2.2 x hx y hy

/-- Any $(\nu, L_\nu)$-Hölder operator on $Q$ with strictly positive exponent $\nu > 0$ is
continuous on $Q$. -/
theorem IsHolderOn.continuousOn_of_pos (h : IsHolderOn Q ν Lν g) (hν : 0 < ν) :
    ContinuousOn g Q := by
  intro x hx
  rw [ContinuousWithinAt, tendsto_iff_norm_sub_tendsto_zero]
  have hnorm_tendsto : Tendsto (fun y ↦ ‖y - x‖) (𝓝[Q] x) (𝓝 0) := by
    have hcont : Continuous (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y - x‖) :=
      (continuous_id.sub continuous_const).norm
    simpa using (hcont.tendsto x).mono_left nhdsWithin_le_nhds
  have hrpow_tendsto : Tendsto (fun y ↦ Lν * ‖y - x‖ ^ ν) (𝓝[Q] x) (𝓝 0) := by
    have hr : ContinuousAt (fun r : ℝ ↦ Lν * r ^ ν) 0 :=
      continuousAt_const.mul (Real.continuousAt_rpow_const 0 ν (Or.inr hν.le))
    have h0 : Lν * (0 : ℝ) ^ ν = 0 := by rw [Real.zero_rpow hν.ne', mul_zero]
    simpa [h0, Function.comp_def] using hr.tendsto.comp hnorm_tendsto
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hrpow_tendsto
    (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
  filter_upwards [self_mem_nhdsWithin] with y hy
  exact h.norm_sub_le hy hx

/-- Uniform operator-norm bound on a diameter-bounded set $Q$ for all $\nu \in [0, 1]$ (including
$\nu = 0$): $\|g(x)\| \le \|g(x_0)\| + L_\nu D^\nu$ for all $x, x_0 \in Q$. -/
theorem IsHolderOn.norm_le_of_isDiameterBounded (h : IsHolderOn Q ν Lν g)
    (hD : IsDiameterBounded Q D) {x x₀ : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Q) (hx₀ : x₀ ∈ Q) :
    ‖g x‖ ≤ ‖g x₀‖ + Lν * D ^ ν := by
  have htri : ‖g x‖ ≤ ‖g x₀‖ + ‖g x - g x₀‖ := by
    simpa [add_sub_cancel] using norm_add_le (g x₀) (g x - g x₀)
  have hrpow : ‖x - x₀‖ ^ ν ≤ D ^ ν :=
    Real.rpow_le_rpow (norm_nonneg _) (hD x hx x₀ hx₀) h.nu_nonneg
  have hmul : Lν * ‖x - x₀‖ ^ ν ≤ Lν * D ^ ν :=
    mul_le_mul_of_nonneg_left hrpow h.const_nonneg
  linarith [h.norm_sub_le hx hx₀]

end DomainAndOperatorClasses

/-! ### Minty and Stampacchia Variational Inequalities -/

section VariationalInequalities

variable {n : ℕ} {Q : Set (EuclideanSpace ℝ (Fin n))}
  {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
  {xStar x : EuclideanSpace ℝ (Fin n)}

/-- A point $x^* \in Q$ solves the Minty (weak) variational inequality on $Q$ for $g$ if
$\langle g(x), x^* - x \rangle \le 0$ for all $x \in Q$. -/
@[expose] def IsMintyVISolution (Q : Set (EuclideanSpace ℝ (Fin n)))
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (xStar : EuclideanSpace ℝ (Fin n)) : Prop :=
  xStar ∈ Q ∧ ∀ x ∈ Q, ⟪g x, xStar - x⟫_ℝ ≤ 0

/-- Definitional unfolding of `IsMintyVISolution`. -/
lemma isMintyVISolution_def (Q : Set (EuclideanSpace ℝ (Fin n)))
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (xStar : EuclideanSpace ℝ (Fin n)) :
    IsMintyVISolution Q g xStar ↔ xStar ∈ Q ∧ ∀ x ∈ Q, ⟪g x, xStar - x⟫_ℝ ≤ 0 := Iff.rfl

/-- Logical characterization of `IsMintyVISolution`. -/
@[simp, grind =]
lemma isMintyVISolution_iff :
    IsMintyVISolution Q g xStar ↔ xStar ∈ Q ∧ ∀ x ∈ Q, ⟪g x, xStar - x⟫_ℝ ≤ 0 := Iff.rfl

/-- Feasibility of a Minty variational inequality solution. -/
lemma IsMintyVISolution.mem (h : IsMintyVISolution Q g xStar) : xStar ∈ Q := h.1

/-- Variational inequality bound $\langle g(x), x^* - x \rangle \le 0$ of a Minty solution. -/
lemma IsMintyVISolution.inner_le_zero (h : IsMintyVISolution Q g xStar) (hx : x ∈ Q) :
    ⟪g x, xStar - x⟫_ℝ ≤ 0 := h.2 x hx

/-- A point $x^* \in Q$ solves the Stampacchia (strong) variational inequality on $Q$ for $g$ if
$\langle g(x^*), x^* - x \rangle \le 0$ for all $x \in Q$. -/
@[expose] def IsStampacchiaVISolution (Q : Set (EuclideanSpace ℝ (Fin n)))
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (xStar : EuclideanSpace ℝ (Fin n)) : Prop :=
  xStar ∈ Q ∧ ∀ x ∈ Q, ⟪g xStar, xStar - x⟫_ℝ ≤ 0

/-- Definitional unfolding of `IsStampacchiaVISolution`. -/
lemma isStampacchiaVISolution_def (Q : Set (EuclideanSpace ℝ (Fin n)))
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (xStar : EuclideanSpace ℝ (Fin n)) :
    IsStampacchiaVISolution Q g xStar ↔ xStar ∈ Q ∧ ∀ x ∈ Q, ⟪g xStar, xStar - x⟫_ℝ ≤ 0 := Iff.rfl

/-- Logical characterization of `IsStampacchiaVISolution`. -/
@[simp, grind =]
lemma isStampacchiaVISolution_iff :
    IsStampacchiaVISolution Q g xStar ↔ xStar ∈ Q ∧ ∀ x ∈ Q, ⟪g xStar, xStar - x⟫_ℝ ≤ 0 := Iff.rfl

/-- Feasibility of a Stampacchia variational inequality solution. -/
lemma IsStampacchiaVISolution.mem (h : IsStampacchiaVISolution Q g xStar) : xStar ∈ Q := h.1

/-- Variational inequality bound $\langle g(x^*), x^* - x \rangle \le 0$ of a Stampacchia
solution. -/
lemma IsStampacchiaVISolution.inner_le_zero (h : IsStampacchiaVISolution Q g xStar) (hx : x ∈ Q) :
    ⟪g xStar, xStar - x⟫_ℝ ≤ 0 := h.2 x hx

/-- For any monotone operator $g$ on $Q$, every Stampacchia variational inequality solution is a
Minty variational inequality solution. -/
theorem IsStampacchiaVISolution.isMintyVISolution (hg_mono : IsMonotoneOn Q g)
    (h : IsStampacchiaVISolution Q g xStar) : IsMintyVISolution Q g xStar := by
  refine ⟨h.1, fun y hy ↦ ?_⟩
  have hmono := hg_mono xStar h.1 y hy
  rw [inner_sub_left] at hmono
  linarith [h.2 y hy]

/-- Minty–Stampacchia equivalence: on a convex set $Q \subseteq \mathbb{R}^n$, for any continuous
monotone operator $g$, a point $x^*$ solves the Minty variational inequality if and only if it
solves the Stampacchia variational inequality. -/
theorem isMintyVISolution_iff_isStampacchiaVISolution (hQ : Convex ℝ Q)
    (hg_cont : ContinuousOn g Q) (hg_mono : IsMonotoneOn Q g) :
    IsMintyVISolution Q g xStar ↔ IsStampacchiaVISolution Q g xStar := by
  refine ⟨fun ⟨hxStar, hmin⟩ ↦ ⟨hxStar, fun y hy ↦ ?_⟩,
    IsStampacchiaVISolution.isMintyVISolution hg_mono⟩
  let γ : ℝ → EuclideanSpace ℝ (Fin n) := fun t ↦ (1 - t) • xStar + t • y
  have hγ_cont : Continuous γ :=
    ((continuous_const.sub continuous_id).smul
      (continuous_const : Continuous fun _ : ℝ ↦ xStar)).add
      (continuous_id.smul (continuous_const : Continuous fun _ : ℝ ↦ y))
  have hγ_within : Tendsto γ (𝓝[>] (0 : ℝ)) (𝓝[Q] xStar) := by
    change Tendsto γ (𝓝[>] (0 : ℝ)) (𝓝 xStar ⊓ 𝓟 Q)
    refine tendsto_inf.mpr ⟨?_, tendsto_principal.mpr ?_⟩
    · have hγ0 : γ 0 = xStar := by simp [γ]
      exact hγ0 ▸ (hγ_cont.tendsto 0).mono_left nhdsWithin_le_nhds
    · filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
      exact hQ hxStar hy (sub_nonneg.mpr ht.2.le) ht.1.le (by ring)
  have hgγ : Tendsto (fun t ↦ g (γ t)) (𝓝[>] (0 : ℝ)) (𝓝 (g xStar)) :=
    Tendsto.comp (hg_cont xStar hxStar) hγ_within
  have hinner_cont : Continuous (fun z : EuclideanSpace ℝ (Fin n) ↦ ⟪z, xStar - y⟫_ℝ) :=
    continuous_id.inner continuous_const
  have hinner : Tendsto (fun t ↦ ⟪g (γ t), xStar - y⟫_ℝ) (𝓝[>] (0 : ℝ))
      (𝓝 ⟪g xStar, xStar - y⟫_ℝ) :=
    (hinner_cont.tendsto (g xStar)).comp hgγ
  have : (𝓝[>] (0 : ℝ)).NeBot := nhdsGT_neBot_of_exists_gt ⟨1, zero_lt_one⟩
  refine le_of_tendsto hinner ?_
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
  have hmem : γ t ∈ Q := hQ hxStar hy (sub_nonneg.mpr ht.2.le) ht.1.le (by ring)
  have hle : ⟪g (γ t), xStar - γ t⟫_ℝ ≤ 0 := hmin (γ t) hmem
  have hsub : xStar - γ t = t • (xStar - y) := by
    dsimp only [γ]
    rw [sub_smul, one_smul, smul_sub]
    abel
  rw [hsub, inner_smul_right] at hle
  exact nonpos_of_mul_nonpos_right hle ht.1

/-- Hartman–Stampacchia existence theorem: on a nonempty compact convex set $Q \subseteq
\mathbb{R}^n$, every continuous operator $g$ admits a Stampacchia variational inequality solution.
-/
theorem exists_isStampacchiaVISolution (hQ_ne : Q.Nonempty) (hQ_comp : IsCompact Q)
    (hQ_conv : Convex ℝ Q) (hg_cont : ContinuousOn g Q) :
    ∃ xStar, IsStampacchiaVISolution Q g xStar := by
  let φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ := fun u y ↦ ⟪g y, y - u⟫_ℝ
  have hdiag : ∀ y ∈ Q, φ y y ≤ 0 := fun y _ ↦ by simp [φ]
  have hconc : ∀ y ∈ Q, ConcaveOn ℝ Q (fun u ↦ φ u y) := fun y _ ↦ by
    refine ⟨hQ_conv, fun x₁ _ x₂ _ a b _ _ hab ↦ le_of_eq ?_⟩
    have hsub : y - (a • x₁ + b • x₂) = a • (y - x₁) + b • (y - x₂) := by
      have hy : y = a • y + b • y := (Convex.combo_self hab y).symm
      calc y - (a • x₁ + b • x₂) = (a • y + b • y) - (a • x₁ + b • x₂) := by rw [← hy]
        _ = a • (y - x₁) + b • (y - x₂) := by rw [smul_sub, smul_sub]; abel
    simp only [φ, smul_eq_mul]
    rw [hsub, inner_add_right, inner_smul_right, inner_smul_right]
  have hlsc : ∀ u ∈ Q, LowerSemicontinuousOn (φ u) Q := fun _ _ ↦
    (hg_cont.inner (continuousOn_id.sub continuousOn_const)).lowerSemicontinuousOn
  obtain ⟨yStar, hyQ, hle⟩ :=
    exists_isKyFanEquilibriumPtOn_of_concaveOn hQ_ne hQ_comp hQ_conv hdiag hconc hlsc
  exact ⟨yStar, hyQ, hle⟩

/-- Minty existence theorem via KKM covering: on a nonempty compact convex set $Q \subseteq
\mathbb{R}^n$, every monotone operator $g$ (without requiring continuity, hence covering $\nu = 0$
Hölder operators) admits a Minty variational inequality solution. -/
theorem exists_isMintyVISolution (hQ_ne : Q.Nonempty) (hQ_comp : IsCompact Q)
    (hQ_conv : Convex ℝ Q) (hg_mono : IsMonotoneOn Q g) :
    ∃ xStar, IsMintyVISolution Q g xStar := by
  let F : EuclideanSpace ℝ (Fin n) → Set (EuclideanSpace ℝ (Fin n)) :=
    fun u ↦ {y ∈ Q | ⟪g u, y - u⟫_ℝ ≤ 0}
  have hKKM : IsKKMMapOn Q F := by
    intro A hAQ _ _ y hy
    have hyQ : y ∈ Q := convexHull_min hAQ hQ_conv hy
    by_contra hy_not
    have hA_sub : A ⊆ {z : EuclideanSpace ℝ (Fin n) | 0 < ⟪g y, y - z⟫_ℝ} := by
      intro u huA
      have hu_pos : 0 < ⟪g u, y - u⟫_ℝ := by
        by_contra hle
        exact hy_not (Set.mem_biUnion huA ⟨hyQ, not_lt.mp hle⟩)
      have hmono := hg_mono y hyQ u (hAQ huA)
      rw [inner_sub_left] at hmono
      exact lt_of_lt_of_le hu_pos (sub_nonneg.mp hmono)
    have hS_conv : Convex ℝ {z : EuclideanSpace ℝ (Fin n) | 0 < ⟪g y, y - z⟫_ℝ} := by
      intro z₁ hz₁ z₂ hz₂ a b ha hb hab
      change 0 < ⟪g y, y - (a • z₁ + b • z₂)⟫_ℝ
      have hsub : y - (a • z₁ + b • z₂) = a • (y - z₁) + b • (y - z₂) := by
        have hy_comb : y = a • y + b • y := (Convex.combo_self hab y).symm
        calc y - (a • z₁ + b • z₂) = (a • y + b • y) - (a • z₁ + b • z₂) := by rw [← hy_comb]
          _ = a • (y - z₁) + b • (y - z₂) := by rw [smul_sub, smul_sub]; abel
      rw [hsub, inner_add_right, inner_smul_right, inner_smul_right]
      rcases ha.eq_or_lt with rfl | ha_pos
      · simp only [zero_mul, zero_add] at hab ⊢
        subst hab
        simpa using hz₂
      · exact add_pos_of_pos_of_nonneg (mul_pos ha_pos hz₁) (mul_nonneg hb hz₂.le)
    have hy_mem : y ∈ {z : EuclideanSpace ℝ (Fin n) | 0 < ⟪g y, y - z⟫_ℝ} :=
      convexHull_min hA_sub hS_conv hy
    change 0 < ⟪g y, y - y⟫_ℝ at hy_mem
    simp at hy_mem
  have hclosed : ∀ u ∈ Q, IsClosed (((↑) : Q → EuclideanSpace ℝ (Fin n)) ⁻¹' F u) := by
    intro u _
    have heq : ((↑) : Q → EuclideanSpace ℝ (Fin n)) ⁻¹' F u =
        (fun y : Q ↦ ⟪g u, (y : EuclideanSpace ℝ (Fin n)) - u⟫_ℝ) ⁻¹' Set.Iic 0 := by
      ext ⟨y, _⟩
      simp [F]
    rw [heq]
    exact isClosed_Iic.preimage
      (continuous_const.inner (continuous_subtype_val.sub continuous_const))
  obtain ⟨yStar, hyStarQ, hyStarF⟩ :=
    hKKM.exists_mem_forall_mem_of_isCompact Subset.rfl hQ_ne hQ_comp hQ_conv hclosed
  exact ⟨yStar, hyStarQ, fun u hu ↦ (hyStarF u hu).2⟩

end VariationalInequalities

/-! ### Specializations: Convex Minimization, Saddle Points, and Fixed Points -/

private lemma hasGradientAt_neg {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {f : E → ℝ} {gf x : E} (h : HasGradientAt f gf x) :
    HasGradientAt (fun y ↦ -f y) (-gf) x := by
  rw [hasGradientAt_iff_hasFDerivAt, map_neg]
  exact h.hasFDerivAt.fun_neg

private lemma hasDerivAt_lineSlice {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {f : E → ℝ} {gx x y : E} (hgx : HasGradientAt f gx x) :
    HasDerivAt (fun t : ℝ ↦ f (x + t • (y - x))) ⟪gx, y - x⟫_ℝ 0 := by
  have hγ : HasDerivAt (fun t : ℝ ↦ x + t • (y - x)) (y - x) 0 := by
    have hlin : HasDerivAt (fun t : ℝ ↦ t • (y - x)) ((1 : ℝ) • (y - x)) 0 :=
      (hasDerivAt_id (0 : ℝ)).smul_const (y - x)
    simpa using (hasDerivAt_const (0 : ℝ) x).fun_add hlin
  have hf : HasFDerivAt f (InnerProductSpace.toDual ℝ E gx) (x + (0 : ℝ) • (y - x)) := by
    simpa using hgx.hasFDerivAt
  simpa [Function.comp_def, InnerProductSpace.toDual_apply_apply] using
    HasFDerivAt.comp_hasDerivAt (0 : ℝ) hf hγ

private lemma inner_sub_le_of_convexOn_hasGradientAt {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {S : Set E} {f : E → ℝ} {gx x y : E}
    (hf : ConvexOn ℝ S f) (hx : x ∈ S) (hy : y ∈ S) (hgx : HasGradientAt f gx x) :
    ⟪gx, y - x⟫_ℝ ≤ f y - f x := by
  let γ : ℝ → E := fun t ↦ x + t • (y - x)
  have hγ_combo : ∀ t : ℝ, γ t = (1 - t) • x + t • y := fun t ↦ by
    simp only [γ, sub_smul, one_smul, smul_sub]
    abel
  have hγ_mem : ∀ {t : ℝ}, t ∈ Set.Icc (0 : ℝ) 1 → γ t ∈ S := fun {t} ht ↦ by
    rw [hγ_combo]
    exact hf.1 hx hy (sub_nonneg.mpr ht.2) ht.1 (by ring)
  have hφ_conv : ConvexOn ℝ (Set.Icc (0 : ℝ) 1) (fun t ↦ f (γ t)) := by
    refine ⟨convex_Icc 0 1, fun t₁ ht₁ t₂ ht₂ a b ha hb hab ↦ ?_⟩
    have haff : γ (a * t₁ + b * t₂) = a • γ t₁ + b • γ t₂ := by
      calc γ (a * t₁ + b * t₂)
          = (a + b) • x + (a * t₁ + b * t₂) • (y - x) := by simp [γ, hab]
        _ = a • (x + t₁ • (y - x)) + b • (x + t₂ • (y - x)) := by
            rw [add_smul, add_smul, mul_smul, mul_smul, smul_add, smul_add]
            abel
    dsimp only [smul_eq_mul]
    rw [haff]
    exact hf.2 (hγ_mem ht₁) (hγ_mem ht₂) ha hb hab
  have hslope := hφ_conv.le_slope_of_hasDerivAt (Set.left_mem_Icc.mpr zero_le_one)
    (Set.right_mem_Icc.mpr zero_le_one) zero_lt_one (hasDerivAt_lineSlice hgx)
  simpa [γ, slope_def_field] using hslope

private lemma inner_sub_nonneg_of_isMinOn_hasGradientAt {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {S : Set E} {f : E → ℝ} {gx x y : E}
    (hS : Convex ℝ S) (hx : x ∈ S) (hy : y ∈ S) (hmin : IsMinOn f S x)
    (hgx : HasGradientAt f gx x) : 0 ≤ ⟪gx, y - x⟫_ℝ := by
  let φ : ℝ → ℝ := fun t ↦ f (x + t • (y - x))
  have hderiv : HasDerivAt φ ⟪gx, y - x⟫_ℝ 0 := hasDerivAt_lineSlice hgx
  have htend : Tendsto (slope φ 0) (𝓝[>] (0 : ℝ)) (𝓝 ⟪gx, y - x⟫_ℝ) :=
    (hasDerivAt_iff_tendsto_slope.mp hderiv).mono_left
      (nhdsWithin_mono 0 fun _ ht ↦ ne_of_gt ht)
  have : (𝓝[>] (0 : ℝ)).NeBot := nhdsGT_neBot_of_exists_gt ⟨1, zero_lt_one⟩
  refine ge_of_tendsto htend ?_
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
  have hmem : x + t • (y - x) ∈ S := by
    have heq : x + t • (y - x) = (1 - t) • x + t • y := by
      rw [sub_smul, one_smul, smul_sub]
      abel
    rw [heq]
    exact hS hx hy (sub_nonneg.mpr ht.2.le) ht.1.le (by ring)
  have hle : φ 0 ≤ φ t := by simpa [φ] using hmin hmem
  rw [slope_def_field, sub_zero]
  exact div_nonneg (sub_nonneg.mpr hle) ht.1.le

/-- First-order variational characterization of constrained convex minimization: on a convex set
$Q \subseteq \mathbb{R}^n$, for a convex function $f$ with gradient $g$ on $Q$, $x^*$ solves the
Stampacchia variational inequality for $g$ on $Q$ if and only if $x^* \in Q$ minimizes $f$ on $Q$.
-/
theorem isStampacchiaVISolution_iff_isMinOn {n : ℕ} {Q : Set (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hQ : Convex ℝ Q) (hf : ConvexOn ℝ Q f) (hg : ∀ x ∈ Q, HasGradientAt f (g x) x)
    {xStar : EuclideanSpace ℝ (Fin n)} :
    IsStampacchiaVISolution Q g xStar ↔ xStar ∈ Q ∧ IsMinOn f Q xStar := by
  refine ⟨fun ⟨hxStar, hvi⟩ ↦ ⟨hxStar, fun x hx ↦ ?_⟩,
    fun ⟨hxStar, hmin⟩ ↦ ⟨hxStar, fun x hx ↦ ?_⟩⟩
  · change f xStar ≤ f x
    have hsub := inner_sub_le_of_convexOn_hasGradientAt hf hxStar hx (hg xStar hxStar)
    have hvi_x := hvi x hx
    rw [show x - xStar = -(xStar - x) by abel, inner_neg_right] at hsub
    linarith
  · have hge := inner_sub_nonneg_of_isMinOn_hasGradientAt hQ hxStar hx hmin (hg xStar hxStar)
    rw [show xStar - x = -(x - xStar) by abel, inner_neg_right]
    linarith

/-- The gradient of a convex differentiable function on $Q \subseteq \mathbb{R}^n$ is a monotone
operator on $Q$. -/
theorem isMonotoneOn_of_convexOn_hasGradientAt {n : ℕ} {Q : Set (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hf : ConvexOn ℝ Q f) (hg : ∀ x ∈ Q, HasGradientAt f (g x) x) : IsMonotoneOn Q g := by
  intro x hx y hy
  have h1 := inner_sub_le_of_convexOn_hasGradientAt hf hx hy (hg x hx)
  have h2 := inner_sub_le_of_convexOn_hasGradientAt hf hy hx (hg y hy)
  rw [show y - x = -(x - y) by abel, inner_neg_right] at h1
  rw [inner_sub_left]
  linarith

section SaddlePoint

variable {nu nv : ℕ}
  {Qu : Set (EuclideanSpace ℝ (Fin nu))} {Qv : Set (EuclideanSpace ℝ (Fin nv))}
  {f : EuclideanSpace ℝ (Fin nu) → EuclideanSpace ℝ (Fin nv) → ℝ}
  {gradU : EuclideanSpace ℝ (Fin nu) → EuclideanSpace ℝ (Fin nv) → EuclideanSpace ℝ (Fin nu)}
  {gradV : EuclideanSpace ℝ (Fin nu) → EuclideanSpace ℝ (Fin nv) → EuclideanSpace ℝ (Fin nv)}

/-- Saddle-point condition for $\min_{u \in Q_u} \max_{v \in Q_v} f(u, v)$ on the $\ell_2$ product
space $\mathbb{R}^{n_u} \times_2 \mathbb{R}^{n_v}$: $(u^*, v^*) \in Q_u \times Q_v$ satisfies
$f(u^*, v) \le f(u^*, v^*) \le f(u, v^*)$ for all $u \in Q_u$ and $v \in Q_v$. -/
@[expose] def IsSaddlePoint (Qu : Set (EuclideanSpace ℝ (Fin nu)))
    (Qv : Set (EuclideanSpace ℝ (Fin nv)))
    (f : EuclideanSpace ℝ (Fin nu) → EuclideanSpace ℝ (Fin nv) → ℝ)
    (xStar : WithLp 2 (EuclideanSpace ℝ (Fin nu) × EuclideanSpace ℝ (Fin nv))) : Prop :=
  xStar.ofLp.1 ∈ Qu ∧ xStar.ofLp.2 ∈ Qv ∧
  (∀ v ∈ Qv, f xStar.ofLp.1 v ≤ f xStar.ofLp.1 xStar.ofLp.2) ∧
  (∀ u ∈ Qu, f xStar.ofLp.1 xStar.ofLp.2 ≤ f u xStar.ofLp.2)

/-- Definitional unfolding of `IsSaddlePoint`. -/
lemma isSaddlePoint_def (Qu : Set (EuclideanSpace ℝ (Fin nu)))
    (Qv : Set (EuclideanSpace ℝ (Fin nv)))
    (f : EuclideanSpace ℝ (Fin nu) → EuclideanSpace ℝ (Fin nv) → ℝ)
    (xStar : WithLp 2 (EuclideanSpace ℝ (Fin nu) × EuclideanSpace ℝ (Fin nv))) :
    IsSaddlePoint Qu Qv f xStar ↔
      xStar.ofLp.1 ∈ Qu ∧ xStar.ofLp.2 ∈ Qv ∧
      (∀ v ∈ Qv, f xStar.ofLp.1 v ≤ f xStar.ofLp.1 xStar.ofLp.2) ∧
      (∀ u ∈ Qu, f xStar.ofLp.1 xStar.ofLp.2 ≤ f u xStar.ofLp.2) := Iff.rfl

/-- Logical characterization of `IsSaddlePoint`. -/
@[simp, grind =]
lemma isSaddlePoint_iff
    {xStar : WithLp 2 (EuclideanSpace ℝ (Fin nu) × EuclideanSpace ℝ (Fin nv))} :
    IsSaddlePoint Qu Qv f xStar ↔
      xStar.ofLp.1 ∈ Qu ∧ xStar.ofLp.2 ∈ Qv ∧
      (∀ v ∈ Qv, f xStar.ofLp.1 v ≤ f xStar.ofLp.1 xStar.ofLp.2) ∧
      (∀ u ∈ Qu, f xStar.ofLp.1 xStar.ofLp.2 ≤ f u xStar.ofLp.2) := Iff.rfl

/-- Saddle-point variational operator $(u, v) \mapsto (\nabla_u f(u, v), -\nabla_v f(u, v))$ on
$\mathbb{R}^{n_u} \times_2 \mathbb{R}^{n_v}$. -/
@[expose] def saddleOperator
    (gradU : EuclideanSpace ℝ (Fin nu) → EuclideanSpace ℝ (Fin nv) → EuclideanSpace ℝ (Fin nu))
    (gradV : EuclideanSpace ℝ (Fin nu) → EuclideanSpace ℝ (Fin nv) → EuclideanSpace ℝ (Fin nv))
    (x : WithLp 2 (EuclideanSpace ℝ (Fin nu) × EuclideanSpace ℝ (Fin nv))) :
    WithLp 2 (EuclideanSpace ℝ (Fin nu) × EuclideanSpace ℝ (Fin nv)) :=
  WithLp.toLp 2 (gradU x.ofLp.1 x.ofLp.2, -gradV x.ofLp.1 x.ofLp.2)

/-- Definitional unfolding of `saddleOperator`. -/
lemma saddleOperator_def
    (gradU : EuclideanSpace ℝ (Fin nu) → EuclideanSpace ℝ (Fin nv) → EuclideanSpace ℝ (Fin nu))
    (gradV : EuclideanSpace ℝ (Fin nu) → EuclideanSpace ℝ (Fin nv) → EuclideanSpace ℝ (Fin nv))
    (x : WithLp 2 (EuclideanSpace ℝ (Fin nu) × EuclideanSpace ℝ (Fin nv))) :
    saddleOperator gradU gradV x =
      WithLp.toLp 2 (gradU x.ofLp.1 x.ofLp.2, -gradV x.ofLp.1 x.ofLp.2) := rfl

/-- Pointwise evaluation of `saddleOperator`. -/
@[simp, grind =]
lemma saddleOperator_apply
    (gradU : EuclideanSpace ℝ (Fin nu) → EuclideanSpace ℝ (Fin nv) → EuclideanSpace ℝ (Fin nu))
    (gradV : EuclideanSpace ℝ (Fin nu) → EuclideanSpace ℝ (Fin nv) → EuclideanSpace ℝ (Fin nv))
    (x : WithLp 2 (EuclideanSpace ℝ (Fin nu) × EuclideanSpace ℝ (Fin nv))) :
    (saddleOperator gradU gradV x).ofLp = (gradU x.ofLp.1 x.ofLp.2, -gradV x.ofLp.1 x.ofLp.2) :=
  rfl

/-- Canonical linear isometric equivalence between `EuclideanSpace ℝ (Fin (nu + nv))` and the
$\ell_2$ product `WithLp 2 (EuclideanSpace ℝ (Fin nu) × EuclideanSpace ℝ (Fin nv))`. -/
@[expose] noncomputable def finAddEquivProdL2 (nu nv : ℕ) :
    EuclideanSpace ℝ (Fin (nu + nv)) ≃ₗᵢ[ℝ]
      WithLp 2 (EuclideanSpace ℝ (Fin nu) × EuclideanSpace ℝ (Fin nv)) :=
  (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ finSumFinEquiv.symm).trans
    (PiLp.sumPiLpEquivProdLpPiLp 2 fun _ ↦ ℝ)

/-- Product constraint set $Q_u \times Q_v$ transported to `EuclideanSpace ℝ (Fin (nu + nv))`
along `finAddEquivProdL2`. -/
@[expose]
def saddleSet (Qu : Set (EuclideanSpace ℝ (Fin nu))) (Qv : Set (EuclideanSpace ℝ (Fin nv))) :
    Set (EuclideanSpace ℝ (Fin (nu + nv))) :=
  {z | (finAddEquivProdL2 nu nv z).ofLp.1 ∈ Qu ∧ (finAddEquivProdL2 nu nv z).ofLp.2 ∈ Qv}

/-- Definitional unfolding of `saddleSet`. -/
lemma saddleSet_def (Qu : Set (EuclideanSpace ℝ (Fin nu)))
    (Qv : Set (EuclideanSpace ℝ (Fin nv))) :
    saddleSet Qu Qv =
      {z | (finAddEquivProdL2 nu nv z).ofLp.1 ∈ Qu ∧
        (finAddEquivProdL2 nu nv z).ofLp.2 ∈ Qv} := rfl

/-- Membership characterization of `saddleSet`. -/
@[simp, grind =]
lemma mem_saddleSet_iff {z : EuclideanSpace ℝ (Fin (nu + nv))} :
    z ∈ saddleSet Qu Qv ↔
      (finAddEquivProdL2 nu nv z).ofLp.1 ∈ Qu ∧ (finAddEquivProdL2 nu nv z).ofLp.2 ∈ Qv := Iff.rfl

/-- Saddle-point operator transported to `EuclideanSpace ℝ (Fin (nu + nv))` along
`finAddEquivProdL2`. -/
@[expose] noncomputable def saddleOperatorEuclidean
    (gradU : EuclideanSpace ℝ (Fin nu) → EuclideanSpace ℝ (Fin nv) → EuclideanSpace ℝ (Fin nu))
    (gradV : EuclideanSpace ℝ (Fin nu) → EuclideanSpace ℝ (Fin nv) → EuclideanSpace ℝ (Fin nv))
    (z : EuclideanSpace ℝ (Fin (nu + nv))) : EuclideanSpace ℝ (Fin (nu + nv)) :=
  (finAddEquivProdL2 nu nv).symm (saddleOperator gradU gradV (finAddEquivProdL2 nu nv z))

/-- Definitional unfolding of `saddleOperatorEuclidean`. -/
lemma saddleOperatorEuclidean_def
    (gradU : EuclideanSpace ℝ (Fin nu) → EuclideanSpace ℝ (Fin nv) → EuclideanSpace ℝ (Fin nu))
    (gradV : EuclideanSpace ℝ (Fin nu) → EuclideanSpace ℝ (Fin nv) → EuclideanSpace ℝ (Fin nv))
    (z : EuclideanSpace ℝ (Fin (nu + nv))) :
    saddleOperatorEuclidean gradU gradV z =
      (finAddEquivProdL2 nu nv).symm (saddleOperator gradU gradV (finAddEquivProdL2 nu nv z)) := rfl

/-- Action of `finAddEquivProdL2` on `saddleOperatorEuclidean`. -/
@[simp, grind =]
lemma finAddEquivProdL2_saddleOperatorEuclidean
    (gradU : EuclideanSpace ℝ (Fin nu) → EuclideanSpace ℝ (Fin nv) → EuclideanSpace ℝ (Fin nu))
    (gradV : EuclideanSpace ℝ (Fin nu) → EuclideanSpace ℝ (Fin nv) → EuclideanSpace ℝ (Fin nv))
    (z : EuclideanSpace ℝ (Fin (nu + nv))) :
    finAddEquivProdL2 nu nv (saddleOperatorEuclidean gradU gradV z) =
      saddleOperator gradU gradV (finAddEquivProdL2 nu nv z) :=
  (finAddEquivProdL2 nu nv).apply_symm_apply _

/-- Saddle-point equivalence directly on `WithLp 2 (EuclideanSpace ℝ (Fin nu) × EuclideanSpace ℝ
(Fin nv))`: for convex $Q_u, Q_v$ and convex-concave $f$ with partial gradients `gradU`, `gradV`,
solving the Stampacchia variational inequality on $Q_u \times Q_v$ for `saddleOperator gradU gradV`
is equivalent to `IsSaddlePoint Qu Qv f xStar`. -/
theorem saddleOperator_vi_iff_isSaddlePoint (hQu : Convex ℝ Qu) (hQv : Convex ℝ Qv)
    (hf_conv : ∀ v ∈ Qv, ConvexOn ℝ Qu (fun u ↦ f u v))
    (hf_conc : ∀ u ∈ Qu, ConcaveOn ℝ Qv (fun v ↦ f u v))
    (hgrad : ∀ u ∈ Qu, ∀ v ∈ Qv,
      HasGradientAt (fun u' ↦ f u' v) (gradU u v) u ∧
      HasGradientAt (fun v' ↦ f u v') (gradV u v) v)
    {xStar : WithLp 2 (EuclideanSpace ℝ (Fin nu) × EuclideanSpace ℝ (Fin nv))} :
    (xStar.ofLp ∈ Qu ×ˢ Qv ∧
      ∀ x : WithLp 2 (EuclideanSpace ℝ (Fin nu) × EuclideanSpace ℝ (Fin nv)),
        x.ofLp ∈ Qu ×ˢ Qv → ⟪saddleOperator gradU gradV xStar, xStar - x⟫_ℝ ≤ 0) ↔
      IsSaddlePoint Qu Qv f xStar := by
  let uStar := xStar.ofLp.1
  let vStar := xStar.ofLp.2
  constructor
  · rintro ⟨⟨huStar, hvStar⟩, hvi⟩
    refine ⟨huStar, hvStar, fun v hv ↦ ?_, fun u hu ↦ ?_⟩
    · have htest := hvi (WithLp.toLp 2 (uStar, v)) ⟨huStar, hv⟩
      simp only [WithLp.prod_inner_apply, saddleOperator_apply, WithLp.ofLp_sub, Prod.fst_sub,
        Prod.snd_sub, uStar, sub_self, inner_zero_right, zero_add, inner_neg_left] at htest
      have hneg_conv : ConvexOn ℝ Qv (fun v' ↦ -f uStar v') := (hf_conc uStar huStar).neg
      have hneg_grad : HasGradientAt (fun v' ↦ -f uStar v') (-gradV uStar vStar) vStar :=
        hasGradientAt_neg (hgrad uStar huStar vStar hvStar).2
      have hsub := inner_sub_le_of_convexOn_hasGradientAt hneg_conv hvStar hv hneg_grad
      rw [inner_neg_left, show v - vStar = -(vStar - v) by abel, inner_neg_right, neg_neg] at hsub
      linarith
    · have htest := hvi (WithLp.toLp 2 (u, vStar)) ⟨hu, hvStar⟩
      simp only [WithLp.prod_inner_apply, saddleOperator_apply, WithLp.ofLp_sub, Prod.fst_sub,
        Prod.snd_sub, vStar, sub_self, inner_zero_right, add_zero] at htest
      have hsub := inner_sub_le_of_convexOn_hasGradientAt (hf_conv vStar hvStar) huStar hu
        (hgrad uStar huStar vStar hvStar).1
      rw [show u - uStar = -(uStar - u) by abel, inner_neg_right] at hsub
      linarith
  · rintro ⟨huStar, hvStar, hmax, hmin⟩
    refine ⟨⟨huStar, hvStar⟩, fun x ⟨hu, hv⟩ ↦ ?_⟩
    have hu_ineq : 0 ≤ ⟪gradU uStar vStar, x.ofLp.1 - uStar⟫_ℝ :=
      inner_sub_nonneg_of_isMinOn_hasGradientAt hQu huStar hu (fun u' hu' ↦ hmin u' hu')
        (hgrad uStar huStar vStar hvStar).1
    have hv_min : IsMinOn (fun v' ↦ -f uStar v') Qv vStar :=
      fun v' hv' ↦ neg_le_neg (hmax v' hv')
    have hv_ineq : 0 ≤ ⟪-gradV uStar vStar, x.ofLp.2 - vStar⟫_ℝ :=
      inner_sub_nonneg_of_isMinOn_hasGradientAt hQv hvStar hv hv_min
        (hasGradientAt_neg (hgrad uStar huStar vStar hvStar).2)
    simp only [WithLp.prod_inner_apply, saddleOperator_apply, WithLp.ofLp_sub, Prod.fst_sub,
      Prod.snd_sub]
    change ⟪gradU uStar vStar, uStar - x.ofLp.1⟫_ℝ +
        ⟪-gradV uStar vStar, vStar - x.ofLp.2⟫_ℝ ≤ 0
    rw [show uStar - x.ofLp.1 = -(x.ofLp.1 - uStar) by abel,
      show vStar - x.ofLp.2 = -(x.ofLp.2 - vStar) by abel, inner_neg_right, inner_neg_right]
    linarith

/-- Saddle-point Stampacchia variational inequality equivalence transferred to
`EuclideanSpace ℝ (Fin (nu + nv))`: `zStar` solves `IsStampacchiaVISolution` on `saddleSet Qu Qv`
for `saddleOperatorEuclidean gradU gradV` if and only if `finAddEquivProdL2 nu nv zStar` is a
saddle point of $f$ on $Q_u \times Q_v$. -/
theorem isStampacchiaVISolution_saddleOperatorEuclidean_iff (hQu : Convex ℝ Qu) (hQv : Convex ℝ Qv)
    (hf_conv : ∀ v ∈ Qv, ConvexOn ℝ Qu (fun u ↦ f u v))
    (hf_conc : ∀ u ∈ Qu, ConcaveOn ℝ Qv (fun v ↦ f u v))
    (hgrad : ∀ u ∈ Qu, ∀ v ∈ Qv,
      HasGradientAt (fun u' ↦ f u' v) (gradU u v) u ∧
      HasGradientAt (fun v' ↦ f u v') (gradV u v) v)
    {zStar : EuclideanSpace ℝ (Fin (nu + nv))} :
    IsStampacchiaVISolution (saddleSet Qu Qv) (saddleOperatorEuclidean gradU gradV) zStar ↔
      IsSaddlePoint Qu Qv f (finAddEquivProdL2 nu nv zStar) := by
  rw [← saddleOperator_vi_iff_isSaddlePoint hQu hQv hf_conv hf_conc hgrad]
  let e := finAddEquivProdL2 nu nv
  constructor
  · rintro ⟨hzStar, hvi⟩
    refine ⟨hzStar, fun x hx ↦ ?_⟩
    have htest := hvi (e.symm x) (by simpa [e] using hx)
    have hinner : ⟪saddleOperatorEuclidean gradU gradV zStar, zStar - e.symm x⟫_ℝ =
        ⟪saddleOperator gradU gradV (e zStar), e zStar - x⟫_ℝ := by
      rw [← e.inner_map_map]
      simp [e, map_sub]
    rwa [hinner] at htest
  · rintro ⟨hzStar, hvi⟩
    refine ⟨hzStar, fun z hz ↦ ?_⟩
    have htest := hvi (e z) hz
    have hinner : ⟪saddleOperatorEuclidean gradU gradV zStar, zStar - z⟫_ℝ =
        ⟪saddleOperator gradU gradV (e zStar), e zStar - e z⟫_ℝ := by
      rw [← e.inner_map_map]
      simp [e, map_sub]
    rwa [← hinner] at htest

/-- Inverse-isometry form of `isStampacchiaVISolution_saddleOperatorEuclidean_iff` for a pair
`xStar : WithLp 2 (EuclideanSpace ℝ (Fin nu) × EuclideanSpace ℝ (Fin nv))`. -/
theorem isStampacchiaVISolution_saddleOperatorEuclidean_symm_iff
    (hQu : Convex ℝ Qu) (hQv : Convex ℝ Qv)
    (hf_conv : ∀ v ∈ Qv, ConvexOn ℝ Qu (fun u ↦ f u v))
    (hf_conc : ∀ u ∈ Qu, ConcaveOn ℝ Qv (fun v ↦ f u v))
    (hgrad : ∀ u ∈ Qu, ∀ v ∈ Qv,
      HasGradientAt (fun u' ↦ f u' v) (gradU u v) u ∧
      HasGradientAt (fun v' ↦ f u v') (gradV u v) v)
    {xStar : WithLp 2 (EuclideanSpace ℝ (Fin nu) × EuclideanSpace ℝ (Fin nv))} :
    IsStampacchiaVISolution (saddleSet Qu Qv) (saddleOperatorEuclidean gradU gradV)
        ((finAddEquivProdL2 nu nv).symm xStar) ↔
      IsSaddlePoint Qu Qv f xStar := by
  simpa using isStampacchiaVISolution_saddleOperatorEuclidean_iff hQu hQv hf_conv hf_conc hgrad
    (zStar := (finAddEquivProdL2 nu nv).symm xStar)

/-- Monotonicity of `saddleOperatorEuclidean` on `saddleSet Qu Qv` for any convex-concave function
$f$ with partial gradients `gradU`, `gradV`. -/
theorem isMonotoneOn_saddleOperatorEuclidean
    (hf_conv : ∀ v ∈ Qv, ConvexOn ℝ Qu (fun u ↦ f u v))
    (hf_conc : ∀ u ∈ Qu, ConcaveOn ℝ Qv (fun v ↦ f u v))
    (hgrad : ∀ u ∈ Qu, ∀ v ∈ Qv,
      HasGradientAt (fun u' ↦ f u' v) (gradU u v) u ∧
      HasGradientAt (fun v' ↦ f u v') (gradV u v) v) :
    IsMonotoneOn (saddleSet Qu Qv) (saddleOperatorEuclidean gradU gradV) := by
  let e := finAddEquivProdL2 nu nv
  intro z₁ ⟨hu₁, hv₁⟩ z₂ ⟨hu₂, hv₂⟩
  let u₁ := (e z₁).ofLp.1
  let v₁ := (e z₁).ofLp.2
  let u₂ := (e z₂).ofLp.1
  let v₂ := (e z₂).ofLp.2
  have h1 := inner_sub_le_of_convexOn_hasGradientAt (hf_conv v₁ hv₁) hu₁ hu₂
    (hgrad u₁ hu₁ v₁ hv₁).1
  have h2 := inner_sub_le_of_convexOn_hasGradientAt (hf_conv v₂ hv₂) hu₂ hu₁
    (hgrad u₂ hu₂ v₂ hv₂).1
  have hneg₁ : ConvexOn ℝ Qv (fun v' ↦ -f u₁ v') := (hf_conc u₁ hu₁).neg
  have hneg₂ : ConvexOn ℝ Qv (fun v' ↦ -f u₂ v') := (hf_conc u₂ hu₂).neg
  have h3 := inner_sub_le_of_convexOn_hasGradientAt hneg₁ hv₁ hv₂
    (hasGradientAt_neg (hgrad u₁ hu₁ v₁ hv₁).2)
  have h4 := inner_sub_le_of_convexOn_hasGradientAt hneg₂ hv₂ hv₁
    (hasGradientAt_neg (hgrad u₂ hu₂ v₂ hv₂).2)
  dsimp only [u₁, v₁, u₂, v₂] at h1 h2 h3 h4
  change ⟪gradU (e z₁).ofLp.1 (e z₁).ofLp.2, (e z₂).ofLp.1 - (e z₁).ofLp.1⟫_ℝ ≤ _ at h1
  change ⟪gradU (e z₂).ofLp.1 (e z₂).ofLp.2, (e z₁).ofLp.1 - (e z₂).ofLp.1⟫_ℝ ≤ _ at h2
  change ⟪-gradV (e z₁).ofLp.1 (e z₁).ofLp.2, (e z₂).ofLp.2 - (e z₁).ofLp.2⟫_ℝ ≤
    -f (e z₁).ofLp.1 (e z₂).ofLp.2 - -f (e z₁).ofLp.1 (e z₁).ofLp.2 at h3
  change ⟪-gradV (e z₂).ofLp.1 (e z₂).ofLp.2, (e z₁).ofLp.2 - (e z₂).ofLp.2⟫_ℝ ≤
    -f (e z₂).ofLp.1 (e z₁).ofLp.2 - -f (e z₂).ofLp.1 (e z₂).ofLp.2 at h4
  rw [← e.inner_map_map]
  simp only [e, map_sub, finAddEquivProdL2_saddleOperatorEuclidean, WithLp.prod_inner_apply,
    WithLp.ofLp_sub, Prod.fst_sub, Prod.snd_sub, saddleOperator_apply]
  change 0 ≤ ⟪gradU (e z₁).ofLp.1 (e z₁).ofLp.2 - gradU (e z₂).ofLp.1 (e z₂).ofLp.2,
      (e z₁).ofLp.1 - (e z₂).ofLp.1⟫_ℝ +
    ⟪-gradV (e z₁).ofLp.1 (e z₁).ofLp.2 - -gradV (e z₂).ofLp.1 (e z₂).ofLp.2,
      (e z₁).ofLp.2 - (e z₂).ofLp.2⟫_ℝ
  rw [show (e z₂).ofLp.1 - (e z₁).ofLp.1 = -((e z₁).ofLp.1 - (e z₂).ofLp.1) by abel,
    inner_neg_right] at h1
  rw [show (e z₂).ofLp.2 - (e z₁).ofLp.2 = -((e z₁).ofLp.2 - (e z₂).ofLp.2) by abel,
    inner_neg_right] at h3
  rw [inner_sub_left, inner_sub_left]
  linarith

end SaddlePoint

/-- Residual operator $g(x) = x - F(x)$ associated with a fixed-point problem $F(x^*) = x^*$ on
$\mathbb{R}^n$. -/
@[expose] def fixedPointOp {n : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  x - F x

/-- Definitional unfolding of `fixedPointOp`. -/
lemma fixedPointOp_def {n : ℕ} (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) : fixedPointOp F x = x - F x := rfl

/-- Pointwise evaluation of `fixedPointOp`. -/
@[simp, grind =]
lemma fixedPointOp_apply {n : ℕ} (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) : fixedPointOp F x = x - F x := rfl

/-- Zero-set characterization of `fixedPointOp`: $x - F(x) = 0 \iff F(x) = x$. -/
lemma fixedPointOp_eq_zero_iff {n : ℕ} {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {x : EuclideanSpace ℝ (Fin n)} : fixedPointOp F x = 0 ↔ Function.IsFixedPt F x := by
  rw [fixedPointOp_apply, sub_eq_zero, eq_comm]
  rfl

/-- Every feasible fixed point $x^* \in Q$ of $F$ solves the Stampacchia variational inequality
for `fixedPointOp F` on $Q$. -/
theorem isStampacchiaVISolution_fixedPointOp_of_isFixedPt {n : ℕ}
    {Q : Set (EuclideanSpace ℝ (Fin n))}
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {xStar : EuclideanSpace ℝ (Fin n)} (hxStar : xStar ∈ Q) (hfix : Function.IsFixedPt F xStar) :
    IsStampacchiaVISolution Q (fixedPointOp F) xStar := by
  refine ⟨hxStar, fun x _ ↦ ?_⟩
  rw [fixedPointOp_eq_zero_iff.mpr hfix, inner_zero_left]

/-- Unconstrained fixed-point equivalence on $Q = \mathbb{R}^n$: $x^*$ solves the Stampacchia
variational inequality for `fixedPointOp F` on `Set.univ` if and only if $F(x^*) = x^*$. -/
theorem isStampacchiaVISolution_univ_fixedPointOp_iff {n : ℕ}
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {xStar : EuclideanSpace ℝ (Fin n)} :
    IsStampacchiaVISolution Set.univ (fixedPointOp F) xStar ↔ Function.IsFixedPt F xStar := by
  refine ⟨fun ⟨_, hvi⟩ ↦ ?_, isStampacchiaVISolution_fixedPointOp_of_isFixedPt (mem_univ xStar)⟩
  have hself : ⟪xStar - F xStar, xStar - F xStar⟫_ℝ ≤ 0 := hvi (F xStar) (mem_univ _)
  rw [real_inner_self_nonpos] at hself
  exact fixedPointOp_eq_zero_iff.mp hself

/-! ### Restricted Gap (Merit) Function and Approximate Solutions -/

section GapAndApprox

variable {n : ℕ} {Q : Set (EuclideanSpace ℝ (Fin n))}
  {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
  {D ν Lν M ε ε₁ ε₂ B : ℝ} {xHat x₀ u : EuclideanSpace ℝ (Fin n)}

/-- Restricted gap (merit) function $\mathrm{Gap}(\widehat{x}) := \sup_{u \in Q}
\langle g(u), \widehat{x} - u \rangle$ assessing the Minty variational inequality residual of
$\widehat{x}$ on $Q$. -/
@[expose] noncomputable def viGap (Q : Set (EuclideanSpace ℝ (Fin n)))
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (xHat : EuclideanSpace ℝ (Fin n)) : ℝ :=
  sSup ((fun u ↦ ⟪g u, xHat - u⟫_ℝ) '' Q)

/-- Definitional unfolding of `viGap`. -/
lemma viGap_def (Q : Set (EuclideanSpace ℝ (Fin n)))
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (xHat : EuclideanSpace ℝ (Fin n)) :
    viGap Q g xHat = sSup ((fun u ↦ ⟪g u, xHat - u⟫_ℝ) '' Q) := rfl

/-- Guard for `sSup` in `viGap`: if $Q$ is metrically bounded and $g$ is norm-bounded on $Q$,
then $\{\langle g(u), \widehat{x} - u \rangle \mid u \in Q\}$ is bounded above. -/
theorem bddAbove_viGap_image_of_norm_bdd (hQ : Bornology.IsBounded Q)
    (hg : ∃ M, ∀ u ∈ Q, ‖g u‖ ≤ M) (xHat : EuclideanSpace ℝ (Fin n)) :
    BddAbove ((fun u ↦ ⟪g u, xHat - u⟫_ℝ) '' Q) := by
  obtain ⟨R, hR⟩ := hQ.exists_norm_le
  obtain ⟨M, hM⟩ := hg
  refine ⟨max 0 M * (‖xHat‖ + max 0 R), ?_⟩
  rintro _ ⟨v, hv, rfl⟩
  have hgv : ‖g v‖ ≤ max 0 M := (hM v hv).trans (le_max_right 0 M)
  have hv_le : ‖v‖ ≤ max 0 R := (hR v hv).trans (le_max_right 0 R)
  have hxv : ‖xHat - v‖ ≤ ‖xHat‖ + max 0 R := by linarith [norm_sub_le xHat v]
  exact (real_inner_le_norm (g v) (xHat - v)).trans
    (mul_le_mul hgv hxv (norm_nonneg _) (le_max_left 0 M))

/-- Guard for `sSup` in `viGap` under compactness and continuity: if $Q$ is compact and $g$ is
continuous on $Q$, then $\{\langle g(u), \widehat{x} - u \rangle \mid u \in Q\}$ is bounded
above. -/
theorem bddAbove_viGap_image_of_continuousOn (hQ : IsCompact Q) (hg : ContinuousOn g Q)
    (xHat : EuclideanSpace ℝ (Fin n)) : BddAbove ((fun u ↦ ⟪g u, xHat - u⟫_ℝ) '' Q) :=
  (hQ.image_of_continuousOn (hg.inner (continuousOn_const.sub continuousOn_id))).bddAbove

/-- Guard for `sSup` in `viGap` under diameter boundedness and Hölder continuity across all
$\nu \in [0, 1]$ (including $\nu = 0$). -/
theorem bddAbove_viGap_image_of_isDiameterBounded_of_isHolderOn (hD : IsDiameterBounded Q D)
    (hg : IsHolderOn Q ν Lν g) (xHat : EuclideanSpace ℝ (Fin n)) :
    BddAbove ((fun u ↦ ⟪g u, xHat - u⟫_ℝ) '' Q) := by
  rcases Q.eq_empty_or_nonempty with rfl | ⟨y₀, hy₀⟩
  · simp
  · exact bddAbove_viGap_image_of_norm_bdd hD.isBounded
      ⟨‖g y₀‖ + Lν * D ^ ν, fun v hv ↦ hg.norm_le_of_isDiameterBounded hD hv hy₀⟩ xHat

/-- Guard for `sSup` in `viGap` under compactness and Hölder continuity across all $\nu \in [0, 1]$
(including $\nu = 0$). -/
theorem bddAbove_viGap_image_of_isHolderOn (hQ : IsCompact Q) (hg : IsHolderOn Q ν Lν g)
    (xHat : EuclideanSpace ℝ (Fin n)) : BddAbove ((fun u ↦ ⟪g u, xHat - u⟫_ℝ) '' Q) := by
  obtain ⟨D, _, hD⟩ := exists_isDiameterBounded_of_isBounded hQ.isBounded
  exact bddAbove_viGap_image_of_isDiameterBounded_of_isHolderOn hD hg xHat

/-- Attainment of the supremum in `viGap`: when $Q$ is nonempty and compact and $g$ is continuous
on $Q$, there exists $u \in Q$ achieving $\langle g(u), \widehat{x} - u \rangle =
\mathrm{Gap}(\widehat{x})$. -/
theorem exists_mem_eq_viGap (hQ_comp : IsCompact Q) (hQ_ne : Q.Nonempty)
    (hg_cont : ContinuousOn g Q) (xHat : EuclideanSpace ℝ (Fin n)) :
    ∃ u ∈ Q, ⟪g u, xHat - u⟫_ℝ = viGap Q g xHat := by
  have hcont : ContinuousOn (fun v ↦ ⟪g v, xHat - v⟫_ℝ) Q :=
    hg_cont.inner (continuousOn_const.sub continuousOn_id)
  obtain ⟨v, hvQ, hmax⟩ := hQ_comp.exists_isMaxOn hQ_ne hcont
  refine ⟨v, hvQ, ?_⟩
  have hgreat : IsGreatest ((fun w ↦ ⟪g w, xHat - w⟫_ℝ) '' Q) ⟪g v, xHat - v⟫_ℝ :=
    ⟨mem_image_of_mem _ hvQ, forall_mem_image.mpr hmax⟩
  exact hgreat.csSup_eq.symm

/-- Pointwise bound $\langle g(u), \widehat{x} - u \rangle \le \mathrm{Gap}(\widehat{x})$ for
$u \in Q$ whenever the gap image is bounded above. -/
theorem inner_le_viGap (hu : u ∈ Q)
    (hbdd : BddAbove ((fun v ↦ ⟪g v, xHat - v⟫_ℝ) '' Q)) :
    ⟪g u, xHat - u⟫_ℝ ≤ viGap Q g xHat :=
  le_csSup hbdd (mem_image_of_mem _ hu)

/-- Upper-bound characterization of `viGap` on a nonempty domain with bounded-above gap image. -/
theorem viGap_le_iff (hQ_ne : Q.Nonempty)
    (hbdd : BddAbove ((fun v ↦ ⟪g v, xHat - v⟫_ℝ) '' Q)) :
    viGap Q g xHat ≤ B ↔ ∀ u ∈ Q, ⟪g u, xHat - u⟫_ℝ ≤ B :=
  (csSup_le_iff hbdd (hQ_ne.image _)).trans forall_mem_image

/-- Nonnegativity $\mathrm{Gap}(\widehat{x}) \ge 0$ for every feasible point $\widehat{x} \in Q$
whenever the gap image is bounded above. -/
theorem viGap_nonneg (hx : xHat ∈ Q)
    (hbdd : BddAbove ((fun v ↦ ⟪g v, xHat - v⟫_ℝ) '' Q)) : 0 ≤ viGap Q g xHat := by
  simpa using inner_le_viGap hx hbdd

/-- Zero-gap characterization: for $\widehat{x} \in Q$ with bounded-above gap image,
$\mathrm{Gap}(\widehat{x}) = 0$ if and only if $\widehat{x}$ solves the Minty variational
inequality on $Q$. -/
theorem viGap_eq_zero_iff_isMintyVISolution (hx : xHat ∈ Q)
    (hbdd : BddAbove ((fun v ↦ ⟪g v, xHat - v⟫_ℝ) '' Q)) :
    viGap Q g xHat = 0 ↔ IsMintyVISolution Q g xHat := by
  constructor
  · intro h0
    exact ⟨hx, (viGap_le_iff ⟨xHat, hx⟩ hbdd).mp h0.le⟩
  · intro hsol
    exact le_antisymm ((viGap_le_iff ⟨xHat, hx⟩ hbdd).mpr hsol.2) (viGap_nonneg hx hbdd)

/-- Global Lipschitz bound $|\mathrm{Gap}(x_1) - \mathrm{Gap}(x_2)| \le M \|x_1 - x_2\|$ when $Q$
is bounded and $\|g(u)\| \le M$ on $Q$. -/
theorem abs_viGap_sub_le_of_norm_le (hQ : Bornology.IsBounded Q) (hM : 0 ≤ M)
    (hg : ∀ u ∈ Q, ‖g u‖ ≤ M) (x₁ x₂ : EuclideanSpace ℝ (Fin n)) :
    |viGap Q g x₁ - viGap Q g x₂| ≤ M * ‖x₁ - x₂‖ := by
  rcases Q.eq_empty_or_nonempty with rfl | hQ_ne
  · simp only [viGap_def, image_empty, Real.sSup_empty, sub_self, abs_zero]
    exact mul_nonneg hM (norm_nonneg _)
  · have step : ∀ a b : EuclideanSpace ℝ (Fin n),
        viGap Q g a - viGap Q g b ≤ M * ‖a - b‖ := by
      intro a b
      have hb_bdd := bddAbove_viGap_image_of_norm_bdd hQ ⟨M, hg⟩ b
      have ha_bdd := bddAbove_viGap_image_of_norm_bdd hQ ⟨M, hg⟩ a
      rw [sub_le_iff_le_add', (viGap_le_iff hQ_ne ha_bdd)]
      intro v hv
      have hdecomp : ⟪g v, a - v⟫_ℝ = ⟪g v, b - v⟫_ℝ + ⟪g v, a - b⟫_ℝ := by
        rw [← inner_add_right]
        congr 1
        abel
      have h1 : ⟪g v, b - v⟫_ℝ ≤ viGap Q g b := inner_le_viGap hv hb_bdd
      have h2 : ⟪g v, a - b⟫_ℝ ≤ M * ‖a - b‖ :=
        (real_inner_le_norm (g v) (a - b)).trans
          (mul_le_mul_of_nonneg_right (hg v hv) (norm_nonneg _))
      linarith
    rw [abs_sub_le_iff]
    exact ⟨step x₁ x₂, by simpa [norm_sub_rev] using step x₂ x₁⟩

/-- `LipschitzWith` regularity of `viGap Q g` when $Q$ is bounded and $\|g(u)\| \le M$ on $Q$. -/
theorem lipschitzWith_viGap_of_norm_le (hQ : Bornology.IsBounded Q) (hM : 0 ≤ M)
    (hg : ∀ u ∈ Q, ‖g u‖ ≤ M) : LipschitzWith ⟨M, hM⟩ (viGap Q g) := by
  refine LipschitzWith.of_dist_le_mul fun x₁ x₂ ↦ ?_
  rw [Real.dist_eq, dist_eq_norm]
  exact abs_viGap_sub_le_of_norm_le hQ hM hg x₁ x₂

/-- Global continuity of `viGap Q g` when $Q$ is compact and $g$ is $(\nu, L_\nu)$-Hölder on $Q$
for any $\nu \in [0, 1]$ (including $\nu = 0$). -/
theorem continuous_viGap_of_isHolderOn (hQ : IsCompact Q) (hg : IsHolderOn Q ν Lν g) :
    Continuous (viGap Q g) := by
  rcases Q.eq_empty_or_nonempty with rfl | ⟨y₀, hy₀⟩
  · have hconst : viGap ∅ g = fun _ ↦ 0 := by ext; simp [viGap_def]
    rw [hconst]
    exact continuous_const
  · obtain ⟨D, hD0, hD⟩ := exists_isDiameterBounded_of_isBounded hQ.isBounded
    have hM0 : 0 ≤ ‖g y₀‖ + Lν * D ^ ν :=
      add_nonneg (norm_nonneg _) (mul_nonneg hg.const_nonneg (Real.rpow_nonneg hD0 ν))
    exact (lipschitzWith_viGap_of_norm_le hQ.isBounded hM0
      fun v hv ↦ hg.norm_le_of_isDiameterBounded hD hv hy₀).continuous

/-- Borel measurability of `viGap Q g` when $Q$ is compact and $g$ is $(\nu, L_\nu)$-Hölder on $Q$
for any $\nu \in [0, 1]$ (including $\nu = 0$). -/
theorem measurable_viGap_of_isHolderOn (hQ : IsCompact Q) (hg : IsHolderOn Q ν Lν g) :
    Measurable (viGap Q g) :=
  (continuous_viGap_of_isHolderOn hQ hg).measurable

/-- Uniform upper bound $\mathrm{Gap}(\widehat{x}) \le M D$ for $\widehat{x} \in Q$ when $Q$ has
diameter bound $D$ and $\|g(u)\| \le M$ on $Q$. -/
theorem viGap_le_mul_of_norm_le (hD : IsDiameterBounded Q D) (hM : 0 ≤ M)
    (hg : ∀ u ∈ Q, ‖g u‖ ≤ M) (hxHat : xHat ∈ Q) : viGap Q g xHat ≤ M * D := by
  have hbdd := bddAbove_viGap_image_of_norm_bdd hD.isBounded ⟨M, hg⟩ xHat
  rw [viGap_le_iff ⟨xHat, hxHat⟩ hbdd]
  intro v hv
  exact (real_inner_le_norm (g v) (xHat - v)).trans
    (mul_le_mul (hg v hv) (hD xHat hxHat v hv) (norm_nonneg _) hM)

/-- Uniform upper bound $\mathrm{Gap}(\widehat{x}) \le (\|g(x_0)\| + L_\nu D^\nu) D$ for
$\widehat{x}, x_0 \in Q$ under `IsDiameterBounded Q D` and `IsHolderOn Q ν Lν g` across all
$\nu \in [0, 1]$. -/
theorem viGap_le_of_isHolderOn (hD : IsDiameterBounded Q D) (hg : IsHolderOn Q ν Lν g)
    (hx₀ : x₀ ∈ Q) (hxHat : xHat ∈ Q) : viGap Q g xHat ≤ (‖g x₀‖ + Lν * D ^ ν) * D := by
  have hD0 : 0 ≤ D := hD.nonneg_of_nonempty ⟨x₀, hx₀⟩
  have hM0 : 0 ≤ ‖g x₀‖ + Lν * D ^ ν :=
    add_nonneg (norm_nonneg _) (mul_nonneg hg.const_nonneg (Real.rpow_nonneg hD0 ν))
  exact viGap_le_mul_of_norm_le hD hM0
    (fun v hv ↦ hg.norm_le_of_isDiameterBounded hD hv hx₀) hxHat

/-- An $\varepsilon$-approximate Minty variational inequality solution $\widehat{x} \in Q$
satisfies $\mathrm{Gap}(\widehat{x}) \le \varepsilon$. -/
@[expose] def IsApproxVISolution (Q : Set (EuclideanSpace ℝ (Fin n)))
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (ε : ℝ)
    (xHat : EuclideanSpace ℝ (Fin n)) : Prop :=
  xHat ∈ Q ∧ viGap Q g xHat ≤ ε

/-- Definitional unfolding of `IsApproxVISolution`. -/
lemma isApproxVISolution_def (Q : Set (EuclideanSpace ℝ (Fin n)))
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (ε : ℝ)
    (xHat : EuclideanSpace ℝ (Fin n)) :
    IsApproxVISolution Q g ε xHat ↔ xHat ∈ Q ∧ viGap Q g xHat ≤ ε := Iff.rfl

/-- Logical characterization of `IsApproxVISolution`. -/
@[simp, grind =]
lemma isApproxVISolution_iff : IsApproxVISolution Q g ε xHat ↔ xHat ∈ Q ∧ viGap Q g xHat ≤ ε :=
  Iff.rfl

/-- Feasibility of an $\varepsilon$-approximate variational inequality solution. -/
lemma IsApproxVISolution.mem (h : IsApproxVISolution Q g ε xHat) : xHat ∈ Q := h.1

/-- Gap bound $\mathrm{Gap}(\widehat{x}) \le \varepsilon$ of an $\varepsilon$-approximate
solution. -/
lemma IsApproxVISolution.viGap_le (h : IsApproxVISolution Q g ε xHat) : viGap Q g xHat ≤ ε := h.2

/-- Monotonicity of `IsApproxVISolution` in the tolerance $\varepsilon$. -/
lemma IsApproxVISolution.mono_eps (h : IsApproxVISolution Q g ε₁ xHat) (hε : ε₁ ≤ ε₂) :
    IsApproxVISolution Q g ε₂ xHat :=
  ⟨h.1, h.2.trans hε⟩

end GapAndApprox

/-! ### Stochastic Unbiased Bounded-Variance Oracle -/

/-- Unbiased stochastic variational inequality oracle $g(\cdot, \xi)$ on $Q \subseteq \mathbb{R}^n$
with uniformly bounded variance $\sigma^2$: joint measurability of $(x, \xi) \mapsto g(x, \xi)$,
Bochner integrability and unbiasedness $\mathbb{E}_\xi[g(x, \xi)] = g(x)$, and uniform variance
bound $\mathbb{E}_\xi[\|g(x, \xi) - g(x)\|^2] \le \sigma^2$ for all $x \in Q$. -/
@[expose] def IsStochasticVIOracle {n : ℕ} {Ξ : Type*} [MeasurableSpace Ξ]
    (Q : Set (EuclideanSpace ℝ (Fin n))) (νξ : MeasureTheory.Measure Ξ)
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (gStoch : EuclideanSpace ℝ (Fin n) → Ξ → EuclideanSpace ℝ (Fin n))
    (σ : ℝ) : Prop :=
  0 ≤ σ ∧
  Measurable (Function.uncurry gStoch) ∧
  (∀ x ∈ Q, MeasureTheory.Integrable (gStoch x) νξ) ∧
  (∀ x ∈ Q, ∫ ξ, gStoch x ξ ∂νξ = g x) ∧
  (∀ x ∈ Q, MeasureTheory.Integrable (fun ξ ↦ ‖gStoch x ξ - g x‖ ^ 2) νξ) ∧
  (∀ x ∈ Q, ∫ ξ, ‖gStoch x ξ - g x‖ ^ 2 ∂νξ ≤ σ ^ 2)

/-- Definitional unfolding of `IsStochasticVIOracle`. -/
lemma isStochasticVIOracle_def {n : ℕ} {Ξ : Type*} [MeasurableSpace Ξ]
    (Q : Set (EuclideanSpace ℝ (Fin n))) (νξ : MeasureTheory.Measure Ξ)
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (gStoch : EuclideanSpace ℝ (Fin n) → Ξ → EuclideanSpace ℝ (Fin n))
    (σ : ℝ) :
    IsStochasticVIOracle Q νξ g gStoch σ ↔
      0 ≤ σ ∧
      Measurable (Function.uncurry gStoch) ∧
      (∀ x ∈ Q, MeasureTheory.Integrable (gStoch x) νξ) ∧
      (∀ x ∈ Q, ∫ ξ, gStoch x ξ ∂νξ = g x) ∧
      (∀ x ∈ Q, MeasureTheory.Integrable (fun ξ ↦ ‖gStoch x ξ - g x‖ ^ 2) νξ) ∧
      (∀ x ∈ Q, ∫ ξ, ‖gStoch x ξ - g x‖ ^ 2 ∂νξ ≤ σ ^ 2) := Iff.rfl

/-- Logical characterization of `IsStochasticVIOracle`. -/
@[simp, grind =]
lemma isStochasticVIOracle_iff {n : ℕ} {Ξ : Type*} [MeasurableSpace Ξ]
    {Q : Set (EuclideanSpace ℝ (Fin n))} {νξ : MeasureTheory.Measure Ξ}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {gStoch : EuclideanSpace ℝ (Fin n) → Ξ → EuclideanSpace ℝ (Fin n)} {σ : ℝ} :
    IsStochasticVIOracle Q νξ g gStoch σ ↔
      0 ≤ σ ∧
      Measurable (Function.uncurry gStoch) ∧
      (∀ x ∈ Q, MeasureTheory.Integrable (gStoch x) νξ) ∧
      (∀ x ∈ Q, ∫ ξ, gStoch x ξ ∂νξ = g x) ∧
      (∀ x ∈ Q, MeasureTheory.Integrable (fun ξ ↦ ‖gStoch x ξ - g x‖ ^ 2) νξ) ∧
      (∀ x ∈ Q, ∫ ξ, ‖gStoch x ξ - g x‖ ^ 2 ∂νξ ≤ σ ^ 2) := Iff.rfl

section StochasticOracleProjections

variable {n : ℕ} {Ξ : Type*} [MeasurableSpace Ξ]
  {Q : Set (EuclideanSpace ℝ (Fin n))} {νξ : MeasureTheory.Measure Ξ}
  {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
  {gStoch : EuclideanSpace ℝ (Fin n) → Ξ → EuclideanSpace ℝ (Fin n)}
  {σ : ℝ} {x : EuclideanSpace ℝ (Fin n)}

/-- Nonnegativity $0 \le \sigma$ of the standard-deviation bound. -/
lemma IsStochasticVIOracle.sigma_nonneg (h : IsStochasticVIOracle Q νξ g gStoch σ) : 0 ≤ σ := h.1

/-- Joint measurability of `Function.uncurry gStoch`. -/
lemma IsStochasticVIOracle.measurable_uncurry (h : IsStochasticVIOracle Q νξ g gStoch σ) :
    Measurable (Function.uncurry gStoch) := h.2.1

/-- Measurability of $\xi \mapsto g(x, \xi)$ for each fixed $x \in \mathbb{R}^n$. -/
lemma IsStochasticVIOracle.measurable_apply (h : IsStochasticVIOracle Q νξ g gStoch σ)
    (x : EuclideanSpace ℝ (Fin n)) : Measurable (gStoch x) :=
  h.measurable_uncurry.comp (measurable_const.prodMk measurable_id)

/-- Bochner integrability of $\xi \mapsto g(x, \xi)$ for $x \in Q$. -/
lemma IsStochasticVIOracle.integrable (h : IsStochasticVIOracle Q νξ g gStoch σ) (hx : x ∈ Q) :
    MeasureTheory.Integrable (gStoch x) νξ := h.2.2.1 x hx

/-- Unbiasedness $\int_\Xi g(x, \xi)\,d\nu_\xi(\xi) = g(x)$ for $x \in Q$. -/
lemma IsStochasticVIOracle.integral_eq (h : IsStochasticVIOracle Q νξ g gStoch σ) (hx : x ∈ Q) :
    ∫ ξ, gStoch x ξ ∂νξ = g x := h.2.2.2.1 x hx

/-- Integrability of the squared noise norm $\|g(x, \xi) - g(x)\|^2$ for $x \in Q$. -/
lemma IsStochasticVIOracle.integrable_norm_sub_sq (h : IsStochasticVIOracle Q νξ g gStoch σ)
    (hx : x ∈ Q) : MeasureTheory.Integrable (fun ξ ↦ ‖gStoch x ξ - g x‖ ^ 2) νξ :=
  h.2.2.2.2.1 x hx

/-- Uniform variance bound $\int_\Xi \|g(x, \xi) - g(x)\|^2\,d\nu_\xi(\xi) \le \sigma^2$ for
$x \in Q$. -/
lemma IsStochasticVIOracle.variance_le (h : IsStochasticVIOracle Q νξ g gStoch σ) (hx : x ∈ Q) :
    ∫ ξ, ‖gStoch x ξ - g x‖ ^ 2 ∂νξ ≤ σ ^ 2 := h.2.2.2.2.2 x hx

/-- On a probability space, the centered noise $\xi \mapsto g(x, \xi) - g(x)$ is Bochner
integrable for $x \in Q$. -/
theorem IsStochasticVIOracle.integrable_sub [MeasureTheory.IsProbabilityMeasure νξ]
    (h : IsStochasticVIOracle Q νξ g gStoch σ) (hx : x ∈ Q) :
    MeasureTheory.Integrable (fun ξ ↦ gStoch x ξ - g x) νξ :=
  (h.integrable hx).sub (integrable_const (g x))

/-- On a probability space, the centered noise has zero expectation:
$\int_\Xi (g(x, \xi) - g(x))\,d\nu_\xi(\xi) = 0$ for $x \in Q$. -/
theorem IsStochasticVIOracle.integral_sub_eq_zero [MeasureTheory.IsProbabilityMeasure νξ]
    (h : IsStochasticVIOracle Q νξ g gStoch σ) (hx : x ∈ Q) :
    ∫ ξ, (gStoch x ξ - g x) ∂νξ = 0 := by
  rw [integral_sub (h.integrable hx) (integrable_const (g x)), h.integral_eq hx,
    integral_const, probReal_univ, one_smul, sub_self]

/-- On a probability space, the noise norm $\xi \mapsto \|g(x, \xi) - g(x)\|$ is integrable for
$x \in Q$. -/
theorem IsStochasticVIOracle.integrable_norm_sub [MeasureTheory.IsProbabilityMeasure νξ]
    (h : IsStochasticVIOracle Q νξ g gStoch σ) (hx : x ∈ Q) :
    MeasureTheory.Integrable (fun ξ ↦ ‖gStoch x ξ - g x‖) νξ :=
  (h.integrable_sub hx).norm

/-- On a probability space, Cauchy–Schwarz / Jensen yields the first-moment noise bound
$\int_\Xi \|g(x, \xi) - g(x)\|\,d\nu_\xi(\xi) \le \sigma$ for $x \in Q$. -/
theorem IsStochasticVIOracle.integral_norm_sub_le [MeasureTheory.IsProbabilityMeasure νξ]
    (h : IsStochasticVIOracle Q νξ g gStoch σ) (hx : x ∈ Q) :
    ∫ ξ, ‖gStoch x ξ - g x‖ ∂νξ ≤ σ := by
  let φ : Ξ → ℝ := fun ξ ↦ ‖gStoch x ξ - g x‖
  let c : ℝ := ∫ ξ, φ ξ ∂νξ
  have hφ : Integrable φ νξ := h.integrable_norm_sub hx
  have hφ2 : Integrable (fun ξ ↦ φ ξ ^ 2) νξ := h.integrable_norm_sub_sq hx
  have hnonneg : 0 ≤ ∫ ξ, (φ ξ - c) ^ 2 ∂νξ :=
    integral_nonneg fun ξ ↦ sq_nonneg (φ ξ - c)
  have hlin : Integrable (fun ξ ↦ 2 * c * φ ξ) νξ := hφ.const_mul (2 * c)
  have hsub_int : Integrable (fun ξ ↦ φ ξ ^ 2 - 2 * c * φ ξ) νξ := hφ2.sub hlin
  have hexpand_int : ∫ ξ, (φ ξ - c) ^ 2 ∂νξ = (∫ ξ, φ ξ ^ 2 ∂νξ) - c ^ 2 := by
    calc ∫ ξ, (φ ξ - c) ^ 2 ∂νξ
        = ∫ ξ, ((φ ξ ^ 2 - 2 * c * φ ξ) + c ^ 2) ∂νξ :=
          integral_congr_ae (Eventually.of_forall fun ξ ↦ by ring)
      _ = (∫ ξ, (φ ξ ^ 2 - 2 * c * φ ξ) ∂νξ) + ∫ _, c ^ 2 ∂νξ :=
          integral_add hsub_int (integrable_const (c ^ 2))
      _ = (∫ ξ, φ ξ ^ 2 ∂νξ) - (∫ ξ, 2 * c * φ ξ ∂νξ) + c ^ 2 := by
          rw [integral_sub hφ2 hlin, integral_const, probReal_univ, smul_eq_mul, one_mul]
      _ = (∫ ξ, φ ξ ^ 2 ∂νξ) - 2 * c * c + c ^ 2 := by
          rw [integral_const_mul]
      _ = (∫ ξ, φ ξ ^ 2 ∂νξ) - c ^ 2 := by ring
  have hc_sq : c ^ 2 ≤ σ ^ 2 := by linarith [h.variance_le hx, hexpand_int, hnonneg]
  exact (abs_le_of_sq_le_sq' hc_sq h.sigma_nonneg).2

/-- For any stochastic variational inequality oracle, $\xi \mapsto \|g(x, \xi)\|$ is integrable for
$x \in Q$. -/
theorem IsStochasticVIOracle.integrable_norm
    (h : IsStochasticVIOracle Q νξ g gStoch σ) (hx : x ∈ Q) :
    MeasureTheory.Integrable (fun ξ ↦ ‖gStoch x ξ‖) νξ :=
  (h.integrable hx).norm

/-- On a probability space, $\int_\Xi \|g(x, \xi)\|\,d\nu_\xi(\xi) \le \|g(x)\| + \sigma$ for
$x \in Q$. -/
theorem IsStochasticVIOracle.integral_norm_le [MeasureTheory.IsProbabilityMeasure νξ]
    (h : IsStochasticVIOracle Q νξ g gStoch σ) (hx : x ∈ Q) :
    ∫ ξ, ‖gStoch x ξ‖ ∂νξ ≤ ‖g x‖ + σ := by
  have hpoint : ∀ ξ, ‖gStoch x ξ‖ ≤ ‖g x‖ + ‖gStoch x ξ - g x‖ := fun ξ ↦ by
    simpa [add_sub_cancel] using norm_add_le (g x) (gStoch x ξ - g x)
  have hint_rhs : Integrable (fun ξ ↦ ‖g x‖ + ‖gStoch x ξ - g x‖) νξ :=
    (integrable_const ‖g x‖).add (h.integrable_norm_sub hx)
  have hint_le : ∫ ξ, ‖gStoch x ξ‖ ∂νξ ≤ ‖g x‖ + ∫ ξ, ‖gStoch x ξ - g x‖ ∂νξ := by
    calc ∫ ξ, ‖gStoch x ξ‖ ∂νξ
        ≤ ∫ ξ, (‖g x‖ + ‖gStoch x ξ - g x‖) ∂νξ :=
          integral_mono (h.integrable_norm hx) hint_rhs hpoint
      _ = ‖g x‖ + ∫ ξ, ‖gStoch x ξ - g x‖ ∂νξ := by
          rw [integral_add (integrable_const ‖g x‖) (h.integrable_norm_sub hx),
            integral_const, probReal_univ, smul_eq_mul, one_mul]
  linarith [h.integral_norm_sub_le hx]

end StochasticOracleProjections

/-! ### Intended-Domain Non-Vacuity Witness on `EuclideanSpace ℝ (Fin 2)` -/

section WitnessFin2

private noncomputable def witnessOpFin2 (x : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![Real.sqrt (x 0 + 1) - x 1, x 0]

private noncomputable def witnessStochFin2 (x : EuclideanSpace ℝ (Fin 2)) (b : Bool) :
    EuclideanSpace ℝ (Fin 2) :=
  witnessOpFin2 x + if b then EuclideanSpace.single 0 1 else -EuclideanSpace.single 0 1

private noncomputable def witnessProbBool : Measure Bool :=
  (1 / 2 : ENNReal) • (Measure.dirac true + Measure.dirac false)

private lemma abs_sqrt_sub_sqrt_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    |Real.sqrt a - Real.sqrt b| ≤ Real.sqrt |a - b| := by
  wlog hab : a ≤ b generalizing a b
  · rw [abs_sub_comm, abs_sub_comm a b]
    exact this hb ha (le_of_not_ge hab)
  have habs : |a - b| = b - a := by rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hab)]
  rw [habs, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (Real.sqrt_le_sqrt hab))]
  refine Real.le_sqrt_of_sq_le ?_
  have hprod : 0 ≤ Real.sqrt a * (Real.sqrt b - Real.sqrt a) :=
    mul_nonneg (Real.sqrt_nonneg a) (sub_nonneg.mpr (Real.sqrt_le_sqrt hab))
  have ha2 : Real.sqrt a * Real.sqrt a = a := Real.mul_self_sqrt ha
  have hb2 : Real.sqrt b * Real.sqrt b = b := Real.mul_self_sqrt hb
  nlinarith

private lemma isProbabilityMeasure_witnessProbBool : IsProbabilityMeasure witnessProbBool := by
  constructor
  simp only [witnessProbBool, smul_apply, add_apply, Measure.dirac_apply' _ MeasurableSet.univ,
    Set.indicator_univ, Pi.one_apply, smul_eq_mul]
  rw [show (1 : ENNReal) + 1 = 2 by norm_num, one_div, ENNReal.inv_mul_cancel] <;> norm_num

/-- Non-vacuity witness on `EuclideanSpace ℝ (Fin 2)`: the closed unit ball
$Q = \overline{B}(0, 1) \subseteq \mathbb{R}^2$ with diameter bound $D = 2$, the genuinely
two-dimensional non-Lipschitz $(1/2)$-Hölder monotone operator
$g(x_0, x_1) = (\sqrt{x_0 + 1} - x_1, x_0)$, and the Rademacher `Bool` stochastic oracle with
$\sigma = 1 > 0$ jointly inhabit `IsCompact`, `Convex`, `Nonempty`, `IsDiameterBounded`,
`IsMonotoneOn`, `IsHolderOn`, `IsStochasticVIOracle`, and `IsMintyVISolution`. -/
theorem exists_preliminaries_witness_fin2 :
    ∃ (Q : Set (EuclideanSpace ℝ (Fin 2))) (D ν Lν σ : ℝ)
      (νξ : Measure Bool)
      (g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (gStoch : EuclideanSpace ℝ (Fin 2) → Bool → EuclideanSpace ℝ (Fin 2)),
      IsCompact Q ∧ Convex ℝ Q ∧ Q.Nonempty ∧
      0 < D ∧ IsDiameterBounded Q D ∧
      0 < ν ∧ ν < 1 ∧ IsMonotoneOn Q g ∧ IsHolderOn Q ν Lν g ∧
      (∀ L : ℝ, ¬ IsHolderOn Q 1 L g) ∧
      IsProbabilityMeasure νξ ∧ 0 < σ ∧ IsStochasticVIOracle Q νξ g gStoch σ ∧
      (∃ xStar, IsMintyVISolution Q g xStar ∧ IsStampacchiaVISolution Q g xStar) := by
  let Q : Set (EuclideanSpace ℝ (Fin 2)) := Metric.closedBall 0 1
  have hQ_comp : IsCompact Q := isCompact_closedBall 0 1
  have hQ_conv : Convex ℝ Q := convex_closedBall 0 1
  have hQ_ne : Q.Nonempty := ⟨0, Metric.mem_closedBall_self zero_le_one⟩
  have hD : IsDiameterBounded Q 2 := by
    intro x hx y hy
    rw [Metric.mem_closedBall, dist_zero_right] at hx hy
    linarith [norm_sub_le x y]
  have hg_mono : IsMonotoneOn Q witnessOpFin2 := by
    intro x _ y _
    simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
      Fin.sum_univ_two, PiLp.sub_apply, witnessOpFin2, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
    have hskew : (x 0 - y 0) * ((Real.sqrt (x 0 + 1) - x 1) - (Real.sqrt (y 0 + 1) - y 1)) +
        (x 1 - y 1) * (x 0 - y 0) =
        (x 0 - y 0) * (Real.sqrt (x 0 + 1) - Real.sqrt (y 0 + 1)) := by ring
    rw [hskew]
    rcases le_total (y 0) (x 0) with hle | hle
    · exact mul_nonneg (sub_nonneg.mpr hle)
        (sub_nonneg.mpr (Real.sqrt_le_sqrt (by linarith)))
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hle)
        (sub_nonpos.mpr (Real.sqrt_le_sqrt (by linarith)))
  have hg_holder : IsHolderOn Q (1 / 2) 3 witnessOpFin2 := by
    refine ⟨by norm_num, by norm_num, by norm_num, fun x hx y hy ↦ ?_⟩
    let r : EuclideanSpace ℝ (Fin 2) :=
      WithLp.toLp 2 ![Real.sqrt (x 0 + 1) - Real.sqrt (y 0 + 1), 0]
    let s : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-(x 1 - y 1), x 0 - y 0]
    have hsplit : witnessOpFin2 x - witnessOpFin2 y = r + s := by
      ext i
      fin_cases i <;> simp [witnessOpFin2, r, s]; ring
    have hr_norm : ‖r‖ ≤ ‖x - y‖ ^ (1 / 2 : ℝ) := by
      have hr_sq : ‖r‖ ^ 2 = (Real.sqrt (x 0 + 1) - Real.sqrt (y 0 + 1)) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        simp [Fin.sum_univ_two, r]
      have hr_abs : ‖r‖ = |Real.sqrt (x 0 + 1) - Real.sqrt (y 0 + 1)| := by
        rw [← Real.sqrt_sq (norm_nonneg r), hr_sq, Real.sqrt_sq_eq_abs]
      have hcoord : |x 0 - y 0| ≤ ‖x - y‖ := by
        simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (x - y) 0
      rw [hr_abs, ← Real.sqrt_eq_rpow]
      have habs_eq : |(x 0 + 1) - (y 0 + 1)| = |x 0 - y 0| := by ring_nf
      have hx0 : 0 ≤ x 0 + 1 := by
        have h1 : |x 0| ≤ 1 := le_trans
          (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x 0)
          (by simpa [Q, Metric.mem_closedBall, dist_zero_right] using hx)
        linarith [(abs_le.mp h1).1]
      have hy0 : 0 ≤ y 0 + 1 := by
        have h1 : |y 0| ≤ 1 := le_trans
          (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le y 0)
          (by simpa [Q, Metric.mem_closedBall, dist_zero_right] using hy)
        linarith [(abs_le.mp h1).1]
      exact (abs_sqrt_sub_sqrt_le hx0 hy0).trans
        (habs_eq ▸ Real.sqrt_le_sqrt hcoord)
    have hs_norm : ‖s‖ ≤ 2 * ‖x - y‖ ^ (1 / 2 : ℝ) := by
      have hs_eq : ‖s‖ = ‖x - y‖ := by
        rw [← sq_eq_sq₀ (norm_nonneg s) (norm_nonneg (x - y)), EuclideanSpace.norm_sq_eq,
          EuclideanSpace.norm_sq_eq]
        simp only [Fin.sum_univ_two, s, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_fin_one, PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
        ring
      have hd_le : ‖x - y‖ ≤ 2 := hD x hx y hy
      have hd_nonneg : 0 ≤ ‖x - y‖ := norm_nonneg _
      rw [hs_eq, ← Real.sqrt_eq_rpow]
      have hsq : ‖x - y‖ ^ 2 ≤ (2 * Real.sqrt ‖x - y‖) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hd_nonneg]
        nlinarith
      exact le_of_pow_le_pow_left₀ (n := 2) (by decide)
        (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)) hsq
    calc ‖witnessOpFin2 x - witnessOpFin2 y‖
        = ‖r + s‖ := by rw [hsplit]
      _ ≤ ‖r‖ + ‖s‖ := norm_add_le r s
      _ ≤ ‖x - y‖ ^ (1 / 2 : ℝ) + 2 * ‖x - y‖ ^ (1 / 2 : ℝ) := add_le_add hr_norm hs_norm
      _ = 3 * ‖x - y‖ ^ (1 / 2 : ℝ) := by ring
  have hg_not_lip : ∀ L : ℝ, ¬ IsHolderOn Q 1 L witnessOpFin2 := by
    intro L hL
    have hL0 : 0 ≤ L := hL.const_nonneg
    let t : ℝ := 1 / (L + 1) ^ 2
    have ht_pos : 0 < t := by positivity
    have ht_le_one : t ≤ 1 := div_le_one_of_le₀ (by nlinarith) (by positivity)
    let y : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-1, 0]
    let x : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-1 + t, 0]
    have hyQ : y ∈ Q := by
      rw [Metric.mem_closedBall, dist_zero_right]
      have hy_sq : ‖y‖ ^ 2 ≤ 1 ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        simp [Fin.sum_univ_two, y]
      exact le_of_pow_le_pow_left₀ (n := 2) (by decide) zero_le_one hy_sq
    have hxQ : x ∈ Q := by
      rw [Metric.mem_closedBall, dist_zero_right]
      have hx_sq : ‖x‖ ^ 2 ≤ 1 ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        simp only [Fin.sum_univ_two, x, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_fin_one, Real.norm_eq_abs, sq_abs]
        nlinarith
      exact le_of_pow_le_pow_left₀ (n := 2) (by decide) zero_le_one hx_sq
    have hxy_norm : ‖x - y‖ = t := by
      have hsq : ‖x - y‖ ^ 2 = t ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        simp [Fin.sum_univ_two, x, y]
      exact (sq_eq_sq₀ (norm_nonneg _) ht_pos.le).mp hsq
    have hg_lb : Real.sqrt t ≤ ‖witnessOpFin2 x - witnessOpFin2 y‖ := by
      have hcoord : |((witnessOpFin2 x - witnessOpFin2 y) 0)| ≤
          ‖witnessOpFin2 x - witnessOpFin2 y‖ := by
        simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (witnessOpFin2 x - witnessOpFin2 y) 0
      have hval : (witnessOpFin2 x - witnessOpFin2 y) 0 = Real.sqrt t := by
        simp [witnessOpFin2, x, y]
      rw [hval, abs_of_nonneg (Real.sqrt_nonneg t)] at hcoord
      exact hcoord
    have hbound := hL.norm_sub_le hxQ hyQ
    rw [hxy_norm, Real.rpow_one] at hbound
    have hsqrt_t : Real.sqrt t = 1 / (L + 1) := by
      simp only [t, one_div, Real.sqrt_inv]
      rw [Real.sqrt_sq (by linarith : 0 ≤ L + 1)]
    have hineq : 1 / (L + 1) ≤ L * (1 / (L + 1) ^ 2) := hsqrt_t ▸ hg_lb.trans hbound
    have hmul := mul_le_mul_of_nonneg_left hineq (sq_nonneg (L + 1))
    have hpos : (L + 1) ≠ 0 := by linarith
    have hlhs : (L + 1) ^ 2 * (1 / (L + 1)) = L + 1 := by field_simp
    have hrhs : (L + 1) ^ 2 * (L * (1 / (L + 1) ^ 2)) = L := by field_simp
    linarith
  have hprob : IsProbabilityMeasure witnessProbBool := isProbabilityMeasure_witnessProbBool
  have hg_cont_global : Continuous witnessOpFin2 := by
    refine PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ) |>.comp (continuous_pi fun i ↦ ?_)
    fin_cases i
    · simp only [Fin.zero_eta, Matrix.cons_val_zero]
      exact (((PiLp.continuous_apply 2 _ 0).add continuous_const).sqrt).sub
        (PiLp.continuous_apply 2 _ 1)
    · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      exact PiLp.continuous_apply 2 _ 0
  have horacle : IsStochasticVIOracle Q witnessProbBool witnessOpFin2 witnessStochFin2 1 := by
    let e0 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    have he0_norm : ‖e0‖ = 1 := by simp [e0]
    refine ⟨zero_le_one, ?_, fun _ _ ↦ Integrable.of_finite, ?_,
      fun _ _ ↦ Integrable.of_finite, ?_⟩
    · have hrad : Continuous (fun b : Bool ↦
          if b then EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
          else -EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) := continuous_of_discreteTopology
      exact ((hg_cont_global.comp continuous_fst).add (hrad.comp continuous_snd)).measurable
    · intro x _
      simp only [witnessProbBool, integral_smul_measure, ENNReal.toReal_div,
        ENNReal.toReal_one, ENNReal.toReal_ofNat]
      rw [integral_add_measure Integrable.of_finite Integrable.of_finite,
        integral_dirac, integral_dirac]
      simp only [witnessStochFin2, ↓reduceIte, Bool.false_eq_true]
      have hsum : (witnessOpFin2 x + e0) + (witnessOpFin2 x + -e0) =
          (2 : ℝ) • witnessOpFin2 x := by rw [two_smul]; abel
      change (1 / 2 : ℝ) • ((witnessOpFin2 x + e0) + (witnessOpFin2 x + -e0)) = witnessOpFin2 x
      rw [hsum, smul_smul]
      norm_num
    · intro x _
      simp only [witnessProbBool, integral_smul_measure, ENNReal.toReal_div,
        ENNReal.toReal_one, ENNReal.toReal_ofNat]
      rw [integral_add_measure Integrable.of_finite Integrable.of_finite,
        integral_dirac, integral_dirac]
      simp only [witnessStochFin2, add_sub_cancel_left, ↓reduceIte, Bool.false_eq_true, norm_neg]
      change (1 / 2 : ℝ) • (‖e0‖ ^ 2 + ‖e0‖ ^ 2) ≤ 1 ^ 2
      rw [he0_norm]
      norm_num
  obtain ⟨xStar, hxStar_st⟩ :=
    exists_isStampacchiaVISolution hQ_ne hQ_comp hQ_conv hg_cont_global.continuousOn
  refine ⟨Q, 2, 1 / 2, 3, 1, witnessProbBool, witnessOpFin2, witnessStochFin2,
    hQ_comp, hQ_conv, hQ_ne, by norm_num, hD, by norm_num, by norm_num, hg_mono, hg_holder,
    hg_not_lip, hprob, zero_lt_one, horacle,
    ⟨xStar, hxStar_st.isMintyVISolution hg_mono, hxStar_st⟩⟩

end WitnessFin2

end Papers.arxiv_2407_17519
