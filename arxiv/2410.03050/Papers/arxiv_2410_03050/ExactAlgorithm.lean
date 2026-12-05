module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: José Luis Romero, Damián Fernández, and Germán
   Ariel Torres, "Enhancing sharp augmented Lagrangian methods with smoothing techniques for
   nonlinear programming", arXiv:2410.03050 (v1), https://arxiv.org/abs/2410.03050. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Formalization license: Apache-2.0.
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.VariationalAnalysis.HilbertClarke
public import Papers.arxiv_2410_03050.Defs
public import TauCeti.Analysis.Convex.Subdifferential

import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Exact Smoothed Sharp Augmented Lagrangian Duality and Modified Subgradient Method

Formalization under standard Lean axioms of the augmented dual problem associated with
$\tilde{L}_{\lambda, r}$, convexity and subgradients of $-\tilde{q}$, the exact modified
subgradient method, primal-dual optimality and zero duality gap on stopping, dual monotonicity,
multiplier and penalty boundedness, finite termination, Clarke generalized-gradient KKT
stationarity, and planar quadratic benchmark witnesses.

## Main declarations

- **Augmented dual & subgradients**: `Papers.arxiv_2410_03050.IsPrimalOptimal`,
  `Papers.arxiv_2410_03050.augDualFunc`, `Papers.arxiv_2410_03050.augDualFunc_le_primal`,
  `Papers.arxiv_2410_03050.convex_epigraph_neg_augDualFunc`,
  `Papers.arxiv_2410_03050.smoothMinimizerSet`, `Papers.arxiv_2410_03050.IsDualOptimal`,
  `Papers.arxiv_2410_03050.dualOptimalSet`,
  `Papers.arxiv_2410_03050.eq_norm_of_mem_smoothMinimizerSet`,
  `Papers.arxiv_2410_03050.augDualFunc_le_add_inner`,
  `Papers.arxiv_2410_03050.neg_mem_subdifferential_neg_augDualFunc`.
- **Modified subgradient method, convergence & KKT stationarity**:
  `Papers.arxiv_2410_03050.isMinOn_proximalDualSubproblem_iff`,
  `Papers.arxiv_2410_03050.IsExactAlgStepSeq`, `Papers.arxiv_2410_03050.IsExactAlgStopAt`,
  `Papers.arxiv_2410_03050.IsExactAlgInfinite`, `Papers.arxiv_2410_03050.IsExactAlgTrajectory`,
  `Papers.arxiv_2410_03050.exists_isExactAlgTrajectory`,
  `Papers.arxiv_2410_03050.exactAlg_stop_optimal_and_zero_duality_gap`,
  `Papers.arxiv_2410_03050.augDualFunc_mono_of_not_isDualOptimal`,
  `Papers.arxiv_2410_03050.exactAlg_isBounded_lam_of_isBounded_r`,
  `Papers.arxiv_2410_03050.exactAlg_isBounded_r_of_isBounded_lam`,
  `Papers.arxiv_2410_03050.exactAlg_isBounded_r_of_nonempty_dualOptimalSet`,
  `Papers.arxiv_2410_03050.exists_stop_of_nonempty_dualOptimalSet`,
  `Papers.arxiv_2410_03050.clarkeGradSubdiff_sharpAugLag_of_eq_zero`,
  `Papers.arxiv_2410_03050.isNLPStationary_of_exactAlg_stop`,
  `Papers.arxiv_2410_03050.planarQuad_stop_at_zero_counterexample`,
  `Papers.arxiv_2410_03050.exists_planarQuad_not_pos_stop_counterexample`,
  `Papers.arxiv_2410_03050.planarQuad_stop_at_one_witness`,
  `Papers.arxiv_2410_03050.exists_planarQuad_isExactAlgStepSeq`,
  `Papers.arxiv_2410_03050.exists_planarConst_isExactAlgInfinite`.

## Source correspondence

Corresponds to `paper_ROMERO.tex` (`arXiv:2410.03050v1`),
Section 2 (`\label{sec:exact}`, lines 123–358): `\label{SLModified}` (lines 141–174, 216–222),
`\label{lem:Aproper}` (`\label{t=normh(x)}`, lines 183–213),
`\label{thm:teo1}` (`\label{it:SLModStop}`, lines 228–262),
`\label{acot_var_dual}` (lines 266–290), `\label{acot_rk}` (lines 294–309), finite termination
(lines 313–324), and KKT stationarity at stopping (lines 328–343).

## Formalization Notes

In `arXiv:2410.03050v1` lines 313–315, finite termination is stated with $\bar{k} > 0$, whereas
initialization sets $k := 0$ (line 150) and stopping at $\bar{k} = 0$ ($t_1 = 0$) is forced when
$A(\lambda^0, r_0)$ has only $t = 0$ minimizers (`planarQuad_stop_at_zero_counterexample`). We
prove $\bar{k} \in \mathbb{N}$ in `exists_stop_of_nonempty_dualOptimalSet` and $\bar{k} > 0$ when
$t_1 \neq 0$ in `exists_pos_stop_of_nonempty_dualOptimalSet_of_ne_zero`.
-/

public section

namespace Papers.arxiv_2410_03050

open Filter Set VariationalAnalysis
open scoped Topology BigOperators Gradient InnerProductSpace ContDiff Pointwise

section AugmentedDual
variable {n m : ℕ}
local notation "Rn" => EuclideanSpace ℝ (Fin n)
local notation "Rm" => EuclideanSpace ℝ (Fin m)
local notation "DualPair" => WithLp 2 (EuclideanSpace ℝ (Fin m) × ℝ)
local notation "PrimalSmooth" => WithLp 2 (EuclideanSpace ℝ (Fin n) × ℝ)

/-- Global primal optimality of $x^*$ for $\min \{ f(x) \mid h(x) = 0 \}$. -/
def IsPrimalOptimal (f : Rn → ℝ) (h : Rn → Rm) (xStar : Rn) : Prop :=
  xStar ∈ nlpFeasibleSet h ∧ ∀ x ∈ nlpFeasibleSet h, f xStar ≤ f x
/-- Definitional unfolding of `IsPrimalOptimal`. -/
theorem isPrimalOptimal_def (f : Rn → ℝ) (h : Rn → Rm) (xStar : Rn) :
    IsPrimalOptimal f h xStar =
      (xStar ∈ nlpFeasibleSet h ∧ ∀ x ∈ nlpFeasibleSet h, f xStar ≤ f x) := by rfl
@[simp, grind =] theorem isPrimalOptimal_iff (f : Rn → ℝ) (h : Rn → Rm) (xStar : Rn) :
    IsPrimalOptimal f h xStar ↔
      xStar ∈ nlpFeasibleSet h ∧ ∀ x ∈ nlpFeasibleSet h, f xStar ≤ f x := by rfl

/-- Characterization of `IsPrimalOptimal` via feasibility and `IsLeast` on objective values. -/
theorem isPrimalOptimal_iff_mem_and_isLeast (f : Rn → ℝ) (h : Rn → Rm) (xStar : Rn) :
    IsPrimalOptimal f h xStar ↔
      xStar ∈ nlpFeasibleSet h ∧ IsLeast (f '' nlpFeasibleSet h) (f xStar) := by
  rw [isPrimalOptimal_iff]
  refine ⟨fun ⟨hx, hle⟩ ↦ ⟨hx, ⟨xStar, hx, rfl⟩, ?_⟩, fun ⟨hx, _, hle⟩ ↦ ⟨hx, fun x hm ↦ ?_⟩⟩
  · rintro _ ⟨x, hm, rfl⟩; exact hle x hm
  · exact hle ⟨x, hm, rfl⟩

/-- Augmented dual function $\tilde{q}(\lambda, r) = \inf_{(x, t)} \tilde{L}_{\lambda, r}(x, t)$
for $r > 0$, extended by $\bot$ for $r \le 0$. -/
noncomputable def augDualFunc (f : Rn → ℝ) (h : Rn → Rm) (w : DualPair) : EReal :=
  if 0 < w.ofLp.2 then ⨅ z : PrimalSmooth, smoothAugLag f h w.ofLp.1 w.ofLp.2 z.ofLp.1 z.ofLp.2
  else ⊥
/-- Definitional unfolding of `augDualFunc`. -/
theorem augDualFunc_def (f : Rn → ℝ) (h : Rn → Rm) :
    augDualFunc f h = fun w ↦ if 0 < w.ofLp.2 then
      ⨅ z : PrimalSmooth, smoothAugLag f h w.ofLp.1 w.ofLp.2 z.ofLp.1 z.ofLp.2 else ⊥ := by rfl
/-- Value of `augDualFunc` when $w_2 > 0$. -/
theorem augDualFunc_of_pos (f : Rn → ℝ) (h : Rn → Rm) {w : DualPair} (hw : 0 < w.ofLp.2) :
    augDualFunc f h w =
      ⨅ z : PrimalSmooth, smoothAugLag f h w.ofLp.1 w.ofLp.2 z.ofLp.1 z.ofLp.2 := by
  simp only [augDualFunc, hw, ↓reduceIte]

/-- Value of `augDualFunc` when $w_2 \le 0$. -/
theorem augDualFunc_of_nonpos (f : Rn → ℝ) (h : Rn → Rm) {w : DualPair} (hw : w.ofLp.2 ≤ 0) :
    augDualFunc f h w = ⊥ := by simp only [augDualFunc, hw.not_gt, ↓reduceIte]

/-- For $r > 0$, `augDualFunc` minorizes `smoothAugLag` at every $(x, t)$. -/
theorem augDualFunc_le_smoothAugLag (f : Rn → ℝ) (h : Rn → Rm) (lam : Rm) {r : ℝ} (hr : 0 < r)
    (x : Rn) (t : ℝ) :
    augDualFunc f h (WithLp.toLp 2 (lam, r)) ≤ smoothAugLag f h lam r x t := by
  rw [augDualFunc_of_pos f h (by simpa using hr)]
  exact iInf_le (fun z : PrimalSmooth ↦ smoothAugLag f h lam r z.ofLp.1 z.ofLp.2)
    (WithLp.toLp 2 (x, t))

/-- For $r > 0$, $\tilde{q}(\lambda, r) < \top$. -/
theorem augDualFunc_lt_top (f : Rn → ℝ) (h : Rn → Rm) (lam : Rm) {r : ℝ} (hr : 0 < r) :
    augDualFunc f h (WithLp.toLp 2 (lam, r)) < ⊤ :=
  (augDualFunc_le_smoothAugLag f h lam hr 0 1).trans_lt <| by
    rw [smoothAugLag_of_pos f h lam r 0 zero_lt_one]; exact EReal.coe_lt_top _

/-- Equivalence with the sharp augmented dual function for $r > 0$:
$\tilde{q}(\lambda, r) = \inf_x \bar{L}_1(x; \lambda, r)$. -/
theorem augDualFunc_eq_iInf_sharpAugLag (f : Rn → ℝ) (h : Rn → Rm) (lam : Rm) {r : ℝ}
    (hr : 0 < r) :
    augDualFunc f h (WithLp.toLp 2 (lam, r)) = ⨅ x : Rn, (sharpAugLag f h x lam r : EReal) := by
  refine le_antisymm (le_iInf fun x ↦ (augDualFunc_le_smoothAugLag f h lam hr x ‖h x‖).trans_eq
    (smoothAugLag_norm_eq_sharpAugLag f h lam hr x)) ?_
  rw [augDualFunc_of_pos f h (by simpa using hr)]
  exact le_iInf fun z ↦ (iInf_le _ z.ofLp.1).trans
    (sharpAugLag_le_smoothAugLag f h lam hr z.ofLp.1 z.ofLp.2)

/-- Weak duality: for $r > 0$ and feasible $x$, $\tilde{q}(\lambda, r) \le f(x)$. -/
theorem augDualFunc_le_primal (f : Rn → ℝ) (h : Rn → Rm) (lam : Rm) {r : ℝ} (hr : 0 < r)
    {x : Rn} (hx : x ∈ nlpFeasibleSet h) :
    augDualFunc f h (WithLp.toLp 2 (lam, r)) ≤ (f x : EReal) :=
  (augDualFunc_le_smoothAugLag f h lam hr x 0).trans_eq
    (smoothAugLag_zero_of_eq_zero f h lam r ((mem_nlpFeasibleSet_iff h).1 hx))

/-- Global weak duality between the augmented dual supremum and the primal feasible infimum. -/
theorem iSup_augDualFunc_le_iInf_primal (f : Rn → ℝ) (h : Rn → Rm) :
    (⨆ w : DualPair, augDualFunc f h w) ≤ ⨅ x ∈ nlpFeasibleSet h, (f x : EReal) := by
  refine iSup_le fun w ↦ le_iInf₂ fun x hx ↦ ?_
  by_cases hw : 0 < w.ofLp.2
  · exact augDualFunc_le_primal f h w.ofLp.1 hw hx
  · rw [augDualFunc_of_nonpos f h (not_lt.1 hw)]; exact bot_le

private lemma neg_ereal_le_coe_iff {a : EReal} {c : ℝ} : -a ≤ (c : EReal) ↔ (-c : EReal) ≤ a := by
  induction a with
  | bot => simp
  | coe r => rw [← EReal.coe_neg, EReal.coe_le_coe_iff, ← EReal.coe_neg, EReal.coe_le_coe_iff]
             exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  | top => simp

/-- Convexity of the epigraph of $-\tilde{q}$ on $\mathbb{R}^m \times \mathbb{R}$. -/
theorem convex_epigraph_neg_augDualFunc (f : Rn → ℝ) (h : Rn → Rm) :
    Convex ℝ {p : DualPair × ℝ | (-augDualFunc f h) p.1 ≤ (p.2 : EReal)} := by
  rintro ⟨w₁, c₁⟩ hw₁ ⟨w₂, c₂⟩ hw₂ a b ha hb hab
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · rw [zero_add] at hab; subst hab; simpa using hw₂
  rcases eq_or_lt_of_le hb with rfl | hb_pos
  · rw [add_zero] at hab; subst hab; simpa using hw₁
  change -augDualFunc f h w₁ ≤ (c₁ : EReal) at hw₁
  change -augDualFunc f h w₂ ≤ (c₂ : EReal) at hw₂
  have hr₁ : 0 < w₁.ofLp.2 := by
    by_contra hle; rw [augDualFunc_of_nonpos f h (not_lt.1 hle)] at hw₁; exact absurd hw₁ (by simp)
  have hr₂ : 0 < w₂.ofLp.2 := by
    by_contra hle; rw [augDualFunc_of_nonpos f h (not_lt.1 hle)] at hw₂; exact absurd hw₂ (by simp)
  have hr_comb : 0 < (a • w₁ + b • w₂).ofLp.2 := by
    change 0 < a * w₁.ofLp.2 + b * w₂.ofLp.2; positivity
  change -augDualFunc f h (a • w₁ + b • w₂) ≤ ((a * c₁ + b * c₂ : ℝ) : EReal)
  have heq (w : DualPair) (hw : 0 < w.ofLp.2) :
      augDualFunc f h w = ⨅ x : Rn, (sharpAugLag f h x w.ofLp.1 w.ofLp.2 : EReal) :=
    augDualFunc_eq_iInf_sharpAugLag f h w.ofLp.1 hw
  rw [neg_ereal_le_coe_iff, heq _ hr_comb]
  rw [neg_ereal_le_coe_iff, heq _ hr₁] at hw₁
  rw [neg_ereal_le_coe_iff, heq _ hr₂] at hw₂
  refine le_iInf fun x ↦ ?_
  have hx₁ := EReal.coe_le_coe_iff.1 ((EReal.coe_neg c₁).symm ▸ hw₁.trans (iInf_le _ x))
  have hx₂ := EReal.coe_le_coe_iff.1 ((EReal.coe_neg c₂).symm ▸ hw₂.trans (iInf_le _ x))
  rw [← EReal.coe_neg, EReal.coe_le_coe_iff]
  simp only [sharpAugLag_apply] at hx₁ hx₂ ⊢
  have hlin : ⟪(a • w₁ + b • w₂).ofLp.1, h x⟫_ℝ =
      a * ⟪w₁.ofLp.1, h x⟫_ℝ + b * ⟪w₂.ofLp.1, h x⟫_ℝ := by
    change ⟪a • w₁.ofLp.1 + b • w₂.ofLp.1, h x⟫_ℝ = _
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
  have hr_eq : (a • w₁ + b • w₂).ofLp.2 = a * w₁.ofLp.2 + b * w₂.ofLp.2 := rfl
  have hf_eq : a * f x + b * f x = f x := by rw [← add_mul, hab, one_mul]
  rw [hlin, hr_eq]
  linarith [mul_le_mul_of_nonneg_left hx₁ ha, mul_le_mul_of_nonneg_left hx₂ hb]

/-- Solution set $A(\lambda, r) = \{ (x, t) \mid \tilde{L}_{\lambda, r}(x, t) =
\tilde{q}(\lambda, r) \}$ of global minimizers of $\tilde{L}_{\lambda, r}$. -/
def smoothMinimizerSet (f : Rn → ℝ) (h : Rn → Rm) (lam : Rm) (r : ℝ) : Set (Rn × ℝ) :=
  {p | smoothAugLag f h lam r p.1 p.2 = augDualFunc f h (WithLp.toLp 2 (lam, r))}
/-- Definitional unfolding of `smoothMinimizerSet`. -/
theorem smoothMinimizerSet_def (f : Rn → ℝ) (h : Rn → Rm) (lam : Rm) (r : ℝ) :
    smoothMinimizerSet f h lam r =
      {p | smoothAugLag f h lam r p.1 p.2 = augDualFunc f h (WithLp.toLp 2 (lam, r))} := by rfl
@[simp, grind =] theorem mem_smoothMinimizerSet_iff (f : Rn → ℝ) (h : Rn → Rm) (lam : Rm)
    (r : ℝ) {p : Rn × ℝ} : p ∈ smoothMinimizerSet f h lam r ↔
      smoothAugLag f h lam r p.1 p.2 = augDualFunc f h (WithLp.toLp 2 (lam, r)) := by rfl

/-- For $r > 0$, $(x, t) \in A(\lambda, r)$ iff $(x, t)$ globally minimizes
$\tilde{L}_{\lambda, r}$. -/
theorem mem_smoothMinimizerSet_iff_le (f : Rn → ℝ) (h : Rn → Rm) (lam : Rm) {r : ℝ} (hr : 0 < r)
    (xHat : Rn) (tHat : ℝ) :
    (xHat, tHat) ∈ smoothMinimizerSet f h lam r ↔
      ∀ (x : Rn) (t : ℝ), smoothAugLag f h lam r xHat tHat ≤ smoothAugLag f h lam r x t := by
  rw [mem_smoothMinimizerSet_iff]
  refine ⟨fun hmem x t ↦ hmem.trans_le (augDualFunc_le_smoothAugLag f h lam hr x t), fun hle ↦ ?_⟩
  refine le_antisymm ?_ (augDualFunc_le_smoothAugLag f h lam hr xHat tHat)
  rw [augDualFunc_of_pos f h (by simpa using hr)]; exact le_iInf fun z ↦ hle z.ofLp.1 z.ofLp.2

/-- When $r > 0$ and $(\hat{x}, \hat{t}) \in A(\lambda, r)$, $\tilde{q}(\lambda, r)$ is finite. -/
theorem augDualFunc_eq_coe_of_mem_smoothMinimizerSet (f : Rn → ℝ) (h : Rn → Rm)
    {lam : Rm} {r : ℝ} (hr : 0 < r) {xHat : Rn} {tHat : ℝ}
    (hmem : (xHat, tHat) ∈ smoothMinimizerSet f h lam r) :
    augDualFunc f h (WithLp.toLp 2 (lam, r)) =
      ((augDualFunc f h (WithLp.toLp 2 (lam, r))).toReal : EReal) := by
  have hbot : augDualFunc f h (WithLp.toLp 2 (lam, r)) ≠ ⊥ :=
    (mem_smoothMinimizerSet_iff f h lam r).1 hmem ▸ smoothAugLag_ne_bot f h lam r xHat tHat
  exact (EReal.coe_toReal (augDualFunc_lt_top f h lam hr).ne hbot).symm

/-- Global optimality of $(\lambda^*, r^*) \in \mathbb{R}^m \times (0, \infty)$ for maximizing
$\tilde{q}$. -/
def IsDualOptimal (f : Rn → ℝ) (h : Rn → Rm) (lamStar : Rm) (rStar : ℝ) : Prop :=
  0 < rStar ∧ ∀ (lam : Rm) {r : ℝ}, 0 < r →
    augDualFunc f h (WithLp.toLp 2 (lam, r)) ≤ augDualFunc f h (WithLp.toLp 2 (lamStar, rStar))
/-- Definitional unfolding of `IsDualOptimal`. -/
theorem isDualOptimal_def (f : Rn → ℝ) (h : Rn → Rm) (lamStar : Rm) (rStar : ℝ) :
    IsDualOptimal f h lamStar rStar = (0 < rStar ∧ ∀ (lam : Rm) {r : ℝ}, 0 < r →
      augDualFunc f h (WithLp.toLp 2 (lam, r)) ≤
        augDualFunc f h (WithLp.toLp 2 (lamStar, rStar))) := by rfl
@[simp, grind =] theorem isDualOptimal_iff (f : Rn → ℝ) (h : Rn → Rm) (lamStar : Rm) (rStar : ℝ) :
    IsDualOptimal f h lamStar rStar ↔ 0 < rStar ∧ ∀ (lam : Rm) {r : ℝ}, 0 < r →
      augDualFunc f h (WithLp.toLp 2 (lam, r)) ≤
        augDualFunc f h (WithLp.toLp 2 (lamStar, rStar)) := by rfl

/-- Set of optimal dual solutions in $\mathbb{R}^m \times (0, \infty)$. -/
def dualOptimalSet (f : Rn → ℝ) (h : Rn → Rm) : Set (Rm × ℝ) := {q | IsDualOptimal f h q.1 q.2}
/-- Definitional unfolding of `dualOptimalSet`. -/
theorem dualOptimalSet_def (f : Rn → ℝ) (h : Rn → Rm) :
    dualOptimalSet f h = {q | IsDualOptimal f h q.1 q.2} := by rfl
@[simp, grind =] theorem mem_dualOptimalSet_iff (f : Rn → ℝ) (h : Rn → Rm) {q : Rm × ℝ} :
    q ∈ dualOptimalSet f h ↔ IsDualOptimal f h q.1 q.2 := by rfl

/-! ### Minimizer Norm Identity and Subgradient Property -/

/-- Any global minimizer $(\hat{x}, \hat{t}) \in A(\hat{\lambda}, \hat{r})$ with $\hat{r} > 0$
attains $\bar{L}_1(\hat{x}; \hat{\lambda}, \hat{r})$ as the dual value. -/
theorem augDualFunc_eq_sharpAugLag_of_mem_smoothMinimizerSet (f : Rn → ℝ) (h : Rn → Rm)
    {lamHat : Rm} {rHat : ℝ} (hrHat : 0 < rHat) {xHat : Rn} {tHat : ℝ}
    (hmem : (xHat, tHat) ∈ smoothMinimizerSet f h lamHat rHat) :
    augDualFunc f h (WithLp.toLp 2 (lamHat, rHat)) =
      (sharpAugLag f h xHat lamHat rHat : EReal) := by
  refine le_antisymm ((augDualFunc_le_smoothAugLag f h lamHat hrHat xHat ‖h xHat‖).trans_eq
    (smoothAugLag_norm_eq_sharpAugLag f h lamHat hrHat xHat)) ?_
  rw [← (mem_smoothMinimizerSet_iff f h lamHat rHat).1 hmem]
  exact sharpAugLag_le_smoothAugLag f h lamHat hrHat xHat tHat

/-- Norm identity: if $\hat{r} > 0$ and $(\hat{x}, \hat{t}) \in A(\hat{\lambda}, \hat{r})$, then
$\hat{t} = \|h(\hat{x})\|$. -/
theorem eq_norm_of_mem_smoothMinimizerSet (f : Rn → ℝ) (h : Rn → Rm)
    {lamHat : Rm} {rHat : ℝ} (hrHat : 0 < rHat) {xHat : Rn} {tHat : ℝ}
    (hmem : (xHat, tHat) ∈ smoothMinimizerSet f h lamHat rHat) : tHat = ‖h xHat‖ := by
  rw [← smoothAugLag_eq_sharpAugLag_iff f h lamHat hrHat xHat tHat,
    (mem_smoothMinimizerSet_iff f h lamHat rHat).1 hmem]
  exact augDualFunc_eq_sharpAugLag_of_mem_smoothMinimizerSet f h hrHat hmem

/-- If $\hat{r} > 0$ and $(\hat{x}, \hat{t}) \in A(\hat{\lambda}, \hat{r})$, then $\hat{x}$
globally minimizes $x \mapsto \bar{L}_1(x; \hat{\lambda}, \hat{r})$. -/
theorem isMinOn_sharpAugLag_of_mem_smoothMinimizerSet (f : Rn → ℝ) (h : Rn → Rm)
    {lamHat : Rm} {rHat : ℝ} (hrHat : 0 < rHat) {xHat : Rn} {tHat : ℝ}
    (hmem : (xHat, tHat) ∈ smoothMinimizerSet f h lamHat rHat) :
    IsMinOn (fun x ↦ sharpAugLag f h x lamHat rHat) Set.univ xHat := fun x _ ↦
  EReal.coe_le_coe_iff.1 <| by
    rw [← augDualFunc_eq_sharpAugLag_of_mem_smoothMinimizerSet f h hrHat hmem,
      ← smoothAugLag_norm_eq_sharpAugLag f h lamHat hrHat x]
    exact augDualFunc_le_smoothAugLag f h lamHat hrHat x ‖h x‖

/-- Concave upper-support inequality for $\tilde{q}$ on $\mathbb{R}^m \times (0, \infty)$ induced
by any $(\hat{x}, \hat{t}) \in A(\hat{\lambda}, \hat{r})$. -/
theorem augDualFunc_le_add_inner (f : Rn → ℝ) (h : Rn → Rm)
    {lamHat : Rm} {rHat : ℝ} (hrHat : 0 < rHat) {xHat : Rn} {tHat : ℝ}
    (hmem : (xHat, tHat) ∈ smoothMinimizerSet f h lamHat rHat) (lam : Rm) {r : ℝ} (hr : 0 < r) :
    augDualFunc f h (WithLp.toLp 2 (lam, r)) ≤
      augDualFunc f h (WithLp.toLp 2 (lamHat, rHat)) +
        ((⟪h xHat, lam - lamHat⟫_ℝ + tHat * (r - rHat) : ℝ) : EReal) := by
  have ht : tHat = ‖h xHat‖ := eq_norm_of_mem_smoothMinimizerSet f h hrHat hmem
  rw [augDualFunc_eq_sharpAugLag_of_mem_smoothMinimizerSet f h hrHat hmem, ← EReal.coe_add]
  have hsharp : sharpAugLag f h xHat lamHat rHat + (⟪h xHat, lam - lamHat⟫_ℝ + tHat * (r - rHat)) =
      sharpAugLag f h xHat lam r := by
    simp only [sharpAugLag_apply, ht]
    rw [inner_sub_right, real_inner_comm (h xHat) lam, real_inner_comm (h xHat) lamHat]; ring
  rw [hsharp, ← smoothAugLag_norm_eq_sharpAugLag f h lam hr xHat]
  exact augDualFunc_le_smoothAugLag f h lam hr xHat ‖h xHat‖

/-- For $\hat{r} > 0$ and $(\hat{x}, \hat{t}) \in A(\hat{\lambda}, \hat{r})$,
$-(h(\hat{x}), \hat{t})$ belongs to $\partial (-\tilde{q})(\hat{\lambda}, \hat{r})$. -/
theorem neg_mem_subdifferential_neg_augDualFunc (f : Rn → ℝ) (h : Rn → Rm)
    {lamHat : Rm} {rHat : ℝ} (hrHat : 0 < rHat) {xHat : Rn} {tHat : ℝ}
    (hmem : (xHat, tHat) ∈ smoothMinimizerSet f h lamHat rHat) :
    -WithLp.toLp 2 (h xHat, tHat) ∈
      TauCeti.subdifferential (innerₗ DualPair) (-augDualFunc f h)
        (WithLp.toLp 2 (lamHat, rHat)) := by
  rw [TauCeti.mem_subdifferential_iff]
  have hq : (-augDualFunc f h) (WithLp.toLp 2 (lamHat, rHat)) =
      ((-sharpAugLag f h xHat lamHat rHat : ℝ) : EReal) := by
    change -augDualFunc f h (WithLp.toLp 2 (lamHat, rHat)) = _
    rw [augDualFunc_eq_sharpAugLag_of_mem_smoothMinimizerSet f h hrHat hmem, EReal.coe_neg]
  refine ⟨hq ▸ EReal.coe_ne_bot _, hq ▸ EReal.coe_ne_top _, fun w ↦ ?_⟩
  by_cases hw : 0 < w.ofLp.2
  · have hle := augDualFunc_le_add_inner f h hrHat hmem w.ofLp.1 hw
    rw [augDualFunc_eq_sharpAugLag_of_mem_smoothMinimizerSet f h hrHat hmem, ← EReal.coe_add] at hle
    have hneg : ((-(sharpAugLag f h xHat lamHat rHat +
        (⟪h xHat, w.ofLp.1 - lamHat⟫_ℝ + tHat * (w.ofLp.2 - rHat))) : ℝ) : EReal) ≤
        (-augDualFunc f h) w := by rw [EReal.coe_neg]; exact EReal.neg_le_neg_iff.2 hle
    have hip : innerₗ DualPair (w - WithLp.toLp 2 (lamHat, rHat))
        (-WithLp.toLp 2 (h xHat, tHat)) =
        -(⟪h xHat, w.ofLp.1 - lamHat⟫_ℝ + tHat * (w.ofLp.2 - rHat)) := by
      rw [innerₗ_apply_apply, inner_neg_right, WithLp.prod_inner_apply]
      simp only [WithLp.ofLp_sub, Prod.fst_sub, Prod.snd_sub, RCLike.inner_apply, conj_trivial]
      rw [real_inner_comm (h xHat) (w.ofLp.1 - lamHat)]
    rw [hq, hip, ← EReal.coe_add, ← neg_add]; exact hneg
  · change _ ≤ -augDualFunc f h w
    rw [augDualFunc_of_nonpos f h (not_lt.1 hw)]; simp

/-! ### Proximal Dual Subproblem and Modified Subgradient Trajectories -/

/-- Vector form of the dual update when $t_{k+1} \neq 0$. -/
theorem dualUpdate_eq_add_smul (h : Rn → Rm) (lam : Rm) (r : ℝ) (xNext : Rn) {tNext : ℝ}
    (ht : tNext ≠ 0) :
    WithLp.toLp 2 (lam + (r / tNext) • h xNext, 2 * r) =
      WithLp.toLp 2 (lam, r) + (r / tNext) • WithLp.toLp 2 (h xNext, tNext) := by
  apply WithLp.ofLp_injective 2
  simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Prod.mk_add_mk, Prod.smul_mk, smul_eq_mul]
  exact Prod.ext rfl (by field_simp; ring)

/-- The dual update $(\lambda^k + \frac{r_k}{t_{k+1}} h(x^{k+1}), 2 r_k)$ is the unique global
minimizer of the proximal linearization subproblem when $r_k > 0$ and $t_{k+1} > 0$. -/
theorem isMinOn_proximalDualSubproblem_iff (h : Rn → Rm) (qVal : ℝ) (lam : Rm) {r : ℝ}
    (hr : 0 < r) (xNext : Rn) {tNext : ℝ} (ht : 0 < tNext) (w : DualPair) :
    IsMinOn (fun u : DualPair ↦
      qVal - ⟪WithLp.toLp 2 (h xNext, tNext), u - WithLp.toLp 2 (lam, r)⟫_ℝ +
        (tNext / (2 * r)) * ‖u - WithLp.toLp 2 (lam, r)‖ ^ 2) Set.univ w ↔
      w = WithLp.toLp 2 (lam + (r / tNext) • h xNext, 2 * r) := by
  let w₀ : DualPair := WithLp.toLp 2 (lam, r)
  let g : DualPair := WithLp.toLp 2 (h xNext, tNext)
  let wStar : DualPair := WithLp.toLp 2 (lam + (r / tNext) • h xNext, 2 * r)
  let Φ : DualPair → ℝ := fun u ↦ qVal - ⟪g, u - w₀⟫_ℝ + (tNext / (2 * r)) * ‖u - w₀‖ ^ 2
  have hw_sub : wStar - w₀ = (r / tNext) • g := by
    dsimp only [wStar, w₀, g]; rw [dualUpdate_eq_add_smul h lam r xNext ht.ne', add_sub_cancel_left]
  have hquad : ∀ u : DualPair, Φ u - Φ wStar = (tNext / (2 * r)) * ‖u - wStar‖ ^ 2 := fun u ↦ by
    rw [show u - wStar = (u - w₀) - (wStar - w₀) by abel, hw_sub, norm_sub_sq_real, norm_smul,
      Real.norm_eq_abs, mul_pow, sq_abs, inner_smul_right]
    dsimp only [Φ]
    rw [hw_sub, inner_smul_right, real_inner_self_eq_norm_sq, norm_smul, Real.norm_eq_abs,
      mul_pow, sq_abs, real_inner_comm g (u - w₀)]
    have hne1 : r ≠ 0 := hr.ne'; have hne2 : tNext ≠ 0 := ht.ne'
    field_simp; ring
  have hc : 0 < tNext / (2 * r) := by positivity
  refine ⟨fun hmin ↦ ?_, fun heq u _ ↦ ?_⟩
  · have hle : Φ w ≤ Φ wStar := hmin (mem_univ wStar)
    have h0 : ‖w - wStar‖ ^ 2 ≤ 0 := by nlinarith [hquad w]
    exact sub_eq_zero.1 (norm_eq_zero.1 (sq_eq_zero_iff.1 (le_antisymm h0 (sq_nonneg _))))
  · rw [heq]; change Φ wStar ≤ Φ u
    linarith [hquad u, show 0 ≤ (tNext / (2 * r)) * ‖u - wStar‖ ^ 2 by positivity]

/-- Finite $K$-step execution trace of the exact modified-subgradient method. -/
def IsExactAlgStepSeq (f : Rn → ℝ) (h : Rn → Rm) (x : ℕ → Rn) (t : ℕ → ℝ)
    (lam : ℕ → Rm) (r : ℕ → ℝ) (K : ℕ) : Prop :=
  0 < r 0 ∧ (∀ j ≤ K, (x (j + 1), t (j + 1)) ∈ smoothMinimizerSet f h (lam j) (r j)) ∧
    ∀ j < K, t (j + 1) ≠ 0 ∧ lam (j + 1) = lam j + (r j / t (j + 1)) • h (x (j + 1)) ∧
      r (j + 1) = 2 * r j
/-- Definitional unfolding of `IsExactAlgStepSeq`. -/
theorem isExactAlgStepSeq_def (f : Rn → ℝ) (h : Rn → Rm) (x : ℕ → Rn) (t : ℕ → ℝ)
    (lam : ℕ → Rm) (r : ℕ → ℝ) (K : ℕ) :
    IsExactAlgStepSeq f h x t lam r K = (0 < r 0 ∧
      (∀ j ≤ K, (x (j + 1), t (j + 1)) ∈ smoothMinimizerSet f h (lam j) (r j)) ∧
      ∀ j < K, t (j + 1) ≠ 0 ∧ lam (j + 1) = lam j + (r j / t (j + 1)) • h (x (j + 1)) ∧
        r (j + 1) = 2 * r j) := by rfl
@[simp, grind =] theorem isExactAlgStepSeq_iff (f : Rn → ℝ) (h : Rn → Rm) (x : ℕ → Rn)
    (t : ℕ → ℝ) (lam : ℕ → Rm) (r : ℕ → ℝ) (K : ℕ) :
    IsExactAlgStepSeq f h x t lam r K ↔ 0 < r 0 ∧
      (∀ j ≤ K, (x (j + 1), t (j + 1)) ∈ smoothMinimizerSet f h (lam j) (r j)) ∧
      ∀ j < K, t (j + 1) ≠ 0 ∧ lam (j + 1) = lam j + (r j / t (j + 1)) • h (x (j + 1)) ∧
        r (j + 1) = 2 * r j := by rfl

/-- Finite termination of the exact modified-subgradient method at iteration $k$ ($t_{k+1} = 0$). -/
def IsExactAlgStopAt (f : Rn → ℝ) (h : Rn → Rm) (x : ℕ → Rn) (t : ℕ → ℝ)
    (lam : ℕ → Rm) (r : ℕ → ℝ) (k : ℕ) : Prop :=
  IsExactAlgStepSeq f h x t lam r k ∧ t (k + 1) = 0
/-- Definitional unfolding of `IsExactAlgStopAt`. -/
theorem isExactAlgStopAt_def (f : Rn → ℝ) (h : Rn → Rm) (x : ℕ → Rn) (t : ℕ → ℝ)
    (lam : ℕ → Rm) (r : ℕ → ℝ) (k : ℕ) :
    IsExactAlgStopAt f h x t lam r k = (IsExactAlgStepSeq f h x t lam r k ∧ t (k + 1) = 0) := by
  rfl
@[simp, grind =] theorem isExactAlgStopAt_iff (f : Rn → ℝ) (h : Rn → Rm) (x : ℕ → Rn)
    (t : ℕ → ℝ) (lam : ℕ → Rm) (r : ℕ → ℝ) (k : ℕ) :
    IsExactAlgStopAt f h x t lam r k ↔ IsExactAlgStepSeq f h x t lam r k ∧ t (k + 1) = 0 := by rfl

/-- Non-terminating infinite execution of the exact modified-subgradient method. -/
def IsExactAlgInfinite (f : Rn → ℝ) (h : Rn → Rm) (x : ℕ → Rn) (t : ℕ → ℝ)
    (lam : ℕ → Rm) (r : ℕ → ℝ) : Prop :=
  0 < r 0 ∧ ∀ k, (x (k + 1), t (k + 1)) ∈ smoothMinimizerSet f h (lam k) (r k) ∧
    t (k + 1) ≠ 0 ∧ lam (k + 1) = lam k + (r k / t (k + 1)) • h (x (k + 1)) ∧ r (k + 1) = 2 * r k
/-- Definitional unfolding of `IsExactAlgInfinite`. -/
theorem isExactAlgInfinite_def (f : Rn → ℝ) (h : Rn → Rm) (x : ℕ → Rn) (t : ℕ → ℝ)
    (lam : ℕ → Rm) (r : ℕ → ℝ) :
    IsExactAlgInfinite f h x t lam r = (0 < r 0 ∧
      ∀ k, (x (k + 1), t (k + 1)) ∈ smoothMinimizerSet f h (lam k) (r k) ∧ t (k + 1) ≠ 0 ∧
        lam (k + 1) = lam k + (r k / t (k + 1)) • h (x (k + 1)) ∧ r (k + 1) = 2 * r k) := by rfl
@[simp, grind =] theorem isExactAlgInfinite_iff (f : Rn → ℝ) (h : Rn → Rm) (x : ℕ → Rn)
    (t : ℕ → ℝ) (lam : ℕ → Rm) (r : ℕ → ℝ) :
    IsExactAlgInfinite f h x t lam r ↔ 0 < r 0 ∧
      ∀ k, (x (k + 1), t (k + 1)) ∈ smoothMinimizerSet f h (lam k) (r k) ∧ t (k + 1) ≠ 0 ∧
        lam (k + 1) = lam k + (r k / t (k + 1)) • h (x (k + 1)) ∧ r (k + 1) = 2 * r k := by rfl

/-- Full trajectory of the exact modified-subgradient method. -/
def IsExactAlgTrajectory (f : Rn → ℝ) (h : Rn → Rm) (x : ℕ → Rn) (t : ℕ → ℝ)
    (lam : ℕ → Rm) (r : ℕ → ℝ) : Prop :=
  0 < r 0 ∧ ∀ k, (∀ j < k, t (j + 1) ≠ 0) →
    (x (k + 1), t (k + 1)) ∈ smoothMinimizerSet f h (lam k) (r k) ∧
      (t (k + 1) ≠ 0 → lam (k + 1) = lam k + (r k / t (k + 1)) • h (x (k + 1)) ∧
        r (k + 1) = 2 * r k)
/-- Definitional unfolding of `IsExactAlgTrajectory`. -/
theorem isExactAlgTrajectory_def (f : Rn → ℝ) (h : Rn → Rm) (x : ℕ → Rn) (t : ℕ → ℝ)
    (lam : ℕ → Rm) (r : ℕ → ℝ) :
    IsExactAlgTrajectory f h x t lam r = (0 < r 0 ∧ ∀ k, (∀ j < k, t (j + 1) ≠ 0) →
      (x (k + 1), t (k + 1)) ∈ smoothMinimizerSet f h (lam k) (r k) ∧
        (t (k + 1) ≠ 0 → lam (k + 1) = lam k + (r k / t (k + 1)) • h (x (k + 1)) ∧
          r (k + 1) = 2 * r k)) := by rfl
@[simp, grind =] theorem isExactAlgTrajectory_iff (f : Rn → ℝ) (h : Rn → Rm) (x : ℕ → Rn)
    (t : ℕ → ℝ) (lam : ℕ → Rm) (r : ℕ → ℝ) :
    IsExactAlgTrajectory f h x t lam r ↔ 0 < r 0 ∧ ∀ k, (∀ j < k, t (j + 1) ≠ 0) →
      (x (k + 1), t (k + 1)) ∈ smoothMinimizerSet f h (lam k) (r k) ∧
        (t (k + 1) ≠ 0 → lam (k + 1) = lam k + (r k / t (k + 1)) • h (x (k + 1)) ∧
          r (k + 1) = 2 * r k) := by rfl

private lemma stepSeq_r_pos {f : Rn → ℝ} {h : Rn → Rm} {x : ℕ → Rn} {t : ℕ → ℝ}
    {lam : ℕ → Rm} {r : ℕ → ℝ} {K : ℕ} (hstep : IsExactAlgStepSeq f h x t lam r K) :
    ∀ j ≤ K, 0 < r j := fun j hj ↦ by
  induction j with
  | zero => exact hstep.1
  | succ j ih =>
    rw [(hstep.2.2 j (Nat.lt_of_succ_le hj)).2.2]; exact mul_pos zero_lt_two (ih (by omega))

private lemma trajectory_stepSeq_of_ne_zero {f : Rn → ℝ} {h : Rn → Rm} {x : ℕ → Rn} {t : ℕ → ℝ}
    {lam : ℕ → Rm} {r : ℕ → ℝ} (htraj : IsExactAlgTrajectory f h x t lam r) {K : ℕ}
    (hprev : ∀ j < K, t (j + 1) ≠ 0) : IsExactAlgStepSeq f h x t lam r K :=
  ⟨htraj.1, fun j hj ↦ (htraj.2 j fun i hi ↦ hprev i (lt_of_lt_of_le hi hj)).1,
    fun j hj ↦ ⟨hprev j hj, (htraj.2 j (fun i hi ↦ hprev i (hi.trans hj))).2 (hprev j hj)⟩⟩

/-- Existence of a trajectory starting at any $(\lambda^0, r_0)$ with $r_0 > 0$ whenever
$A(\lambda, r) \neq \emptyset$ for all $(\lambda, r) \in \mathbb{R}^m \times (0, \infty)$. -/
theorem exists_isExactAlgTrajectory {f : Rn → ℝ} {h : Rn → Rm}
    (hA : ∀ (lam : Rm) {r : ℝ}, 0 < r → (smoothMinimizerSet f h lam r).Nonempty)
    (lam₀ : Rm) {r₀ : ℝ} (hr₀ : 0 < r₀) :
    ∃ (x : ℕ → Rn) (t : ℕ → ℝ) (lam : ℕ → Rm) (r : ℕ → ℝ),
      lam 0 = lam₀ ∧ r 0 = r₀ ∧ IsExactAlgTrajectory f h x t lam r := by
  classical
  let stepDual : Rm × {r : ℝ // 0 < r} → Rm × {r : ℝ // 0 < r} := fun s ↦
    let p := (hA s.1 s.2.2).some
    if p.2 ≠ 0 then (s.1 + (s.2.1 / p.2) • h p.1, ⟨2 * s.2.1, mul_pos zero_lt_two s.2.2⟩) else s
  let state : ℕ → Rm × {r : ℝ // 0 < r} := fun k ↦ stepDual^[k] (lam₀, ⟨r₀, hr₀⟩)
  let lam : ℕ → Rm := fun k ↦ (state k).1
  let r : ℕ → ℝ := fun k ↦ (state k).2.1
  let x : ℕ → Rn := fun k ↦ match k with | 0 => 0 | k + 1 => (hA (state k).1 (state k).2.2).some.1
  let t : ℕ → ℝ := fun k ↦ match k with | 0 => 0 | k + 1 => (hA (state k).1 (state k).2.2).some.2
  refine ⟨x, t, lam, r, rfl, rfl, hr₀, fun k _ ↦ ⟨(hA (state k).1 (state k).2.2).some_mem,
    fun htk ↦ ?_⟩⟩
  have hsucc : state (k + 1) = stepDual (state k) := Function.iterate_succ_apply' stepDual k _
  have hif : stepDual (state k) = (lam k + (r k / t (k + 1)) • h (x (k + 1)),
    ⟨2 * r k, mul_pos zero_lt_two (state k).2.2⟩) :=
    ite_eq_left_iff.2 fun hnot ↦ absurd htk hnot
  exact ⟨congrArg Prod.fst (hsucc.trans hif),
    congrArg (fun u : Rm × {r : ℝ // 0 < r} ↦ u.2.1) (hsucc.trans hif)⟩

/-! ### Stopping Optimality, Dual Monotonicity, Boundedness, and Finite Termination -/

/-- If the exact modified-subgradient method stops at iteration $k$, then $x^{k+1}$ is primal
optimal, $(\lambda^k, r_k)$ is dual optimal, and the primal and augmented dual optimal values
coincide with $f(x^{k+1}) = \tilde{q}(\lambda^k, r_k)$. -/
theorem exactAlg_stop_optimal_and_zero_duality_gap {f : Rn → ℝ} {h : Rn → Rm}
    {x : ℕ → Rn} {t : ℕ → ℝ} {lam : ℕ → Rm} {r : ℕ → ℝ} {k : ℕ}
    (hstop : IsExactAlgStopAt f h x t lam r k) :
    IsPrimalOptimal f h (x (k + 1)) ∧ IsDualOptimal f h (lam k) (r k) ∧
      augDualFunc f h (WithLp.toLp 2 (lam k, r k)) = (f (x (k + 1)) : EReal) ∧
      (⨅ y ∈ nlpFeasibleSet h, (f y : EReal)) = (f (x (k + 1)) : EReal) ∧
      (⨆ w : DualPair, augDualFunc f h w) = (f (x (k + 1)) : EReal) ∧
      (⨅ y ∈ nlpFeasibleSet h, (f y : EReal)) = ⨆ w : DualPair, augDualFunc f h w := by
  obtain ⟨hstep, ht0⟩ := hstop
  have hrk : 0 < r k := stepSeq_r_pos hstep k le_rfl
  have hmem := hstep.2.1 k le_rfl
  have hx0 : h (x (k + 1)) = 0 :=
    norm_eq_zero.1 ((eq_norm_of_mem_smoothMinimizerSet f h hrk hmem).symm.trans ht0)
  have hfeas : x (k + 1) ∈ nlpFeasibleSet h := (mem_nlpFeasibleSet_iff h).2 hx0
  have hq_val : augDualFunc f h (WithLp.toLp 2 (lam k, r k)) = (f (x (k + 1)) : EReal) := by
    rw [← (mem_smoothMinimizerSet_iff f h (lam k) (r k)).1 hmem, ht0,
      smoothAugLag_zero_of_eq_zero f h (lam k) (r k) hx0]
  have hPrimal : IsPrimalOptimal f h (x (k + 1)) := ⟨hfeas, fun y hy ↦
    EReal.coe_le_coe_iff.1 (hq_val ▸ augDualFunc_le_primal f h (lam k) hrk hy)⟩
  have hDual : IsDualOptimal f h (lam k) (r k) := ⟨hrk, fun lam' {r'} hr' ↦ by
    simpa [hx0, ht0] using augDualFunc_le_add_inner f h hrk hmem lam' hr'⟩
  have hiInf : (⨅ y ∈ nlpFeasibleSet h, (f y : EReal)) = (f (x (k + 1)) : EReal) :=
    le_antisymm (iInf₂_le (x (k + 1)) hfeas)
      (le_iInf₂ fun y hy ↦ EReal.coe_le_coe_iff.2 (hPrimal.2 y hy))
  have hiSup : (⨆ w : DualPair, augDualFunc f h w) = (f (x (k + 1)) : EReal) := by
    rw [← hq_val]; refine le_antisymm (iSup_le fun w ↦ ?_)
      (le_iSup (augDualFunc f h) (WithLp.toLp 2 (lam k, r k)))
    by_cases hw : 0 < w.ofLp.2
    · exact hDual.2 w.ofLp.1 hw
    · rw [augDualFunc_of_nonpos f h (not_lt.1 hw)]; exact bot_le
  exact ⟨hPrimal, hDual, hq_val, hiInf, hiSup, hiInf.trans hiSup.symm⟩

/-- Dual monotonicity when $(\lambda^k, r_k)$ is not an optimal dual solution. -/
theorem augDualFunc_mono_of_not_isDualOptimal {f : Rn → ℝ} {h : Rn → Rm}
    {x : ℕ → Rn} {t : ℕ → ℝ} {lam : ℕ → Rm} {r : ℕ → ℝ}
    (htraj : IsExactAlgTrajectory f h x t lam r) {k : ℕ}
    (hprev : ∀ j < k, t (j + 1) ≠ 0) (hnot : ¬ IsDualOptimal f h (lam k) (r k)) :
    t (k + 1) ≠ 0 ∧ augDualFunc f h (WithLp.toLp 2 (lam k, r k)) ≤
      augDualFunc f h (WithLp.toLp 2 (lam (k + 1), r (k + 1))) := by
  have hstep_k := trajectory_stepSeq_of_ne_zero htraj hprev
  have ht1 : t (k + 1) ≠ 0 := fun ht0 ↦
    hnot (exactAlg_stop_optimal_and_zero_duality_gap ⟨hstep_k, ht0⟩).2.1
  refine ⟨ht1, ?_⟩
  have hprev_succ : ∀ j < k + 1, t (j + 1) ≠ 0 := fun j hj ↦
    (Nat.lt_succ_iff_lt_or_eq.1 hj).elim (hprev j) fun heq ↦ heq ▸ ht1
  have hstep_succ := trajectory_stepSeq_of_ne_zero htraj hprev_succ
  have hrk : 0 < r k := stepSeq_r_pos hstep_k k le_rfl
  have hr_succ : 0 < r (k + 1) := stepSeq_r_pos hstep_succ (k + 1) le_rfl
  have hmem₁ := hstep_k.2.1 k le_rfl; have hmem₂ := hstep_succ.2.1 (k + 1) le_rfl
  have hupd := hstep_succ.2.2 k (Nat.lt_succ_self k)
  have ht1_eq : t (k + 1) = ‖h (x (k + 1))‖ := eq_norm_of_mem_smoothMinimizerSet f h hrk hmem₁
  have ht1_pos : 0 < t (k + 1) := lt_of_le_of_ne (ht1_eq ▸ norm_nonneg _) ht1.symm
  rw [augDualFunc_eq_sharpAugLag_of_mem_smoothMinimizerSet f h hr_succ hmem₂]
  refine (augDualFunc_le_smoothAugLag f h (lam k) hrk (x (k + 2)) ‖h (x (k + 2))‖).trans ?_
  rw [smoothAugLag_norm_eq_sharpAugLag f h (lam k) hrk (x (k + 2)), EReal.coe_le_coe_iff]
  simp only [sharpAugLag_apply, hupd.2.1, hupd.2.2, inner_add_left, real_inner_smul_left]
  have hcs : -(⟪h (x (k + 1)), h (x (k + 2))⟫_ℝ) ≤ t (k + 1) * ‖h (x (k + 2))‖ := by
    rw [ht1_eq]; linarith [(abs_le.1 (abs_real_inner_le_norm (h (x (k + 1))) (h (x (k + 2))))).1]
  have hmul := mul_le_mul_of_nonneg_left hcs (by positivity : 0 ≤ r k / t (k + 1))
  have hc : (r k / t (k + 1)) * (t (k + 1) * ‖h (x (k + 2))‖) = r k * ‖h (x (k + 2))‖ := by
    field_simp
  linarith

/-- Quantitative multiplier drift bound $\|\lambda^K - \lambda^0\| \le r_K - r_0$. -/
theorem norm_lam_sub_init_le_r_sub_init {f : Rn → ℝ} {h : Rn → Rm}
    {x : ℕ → Rn} {t : ℕ → ℝ} {lam : ℕ → Rm} {r : ℕ → ℝ} {K : ℕ}
    (hstep : IsExactAlgStepSeq f h x t lam r K) : ‖lam K - lam 0‖ ≤ r K - r 0 := by
  induction K with
  | zero => simp
  | succ K ih =>
    have hstepK : IsExactAlgStepSeq f h x t lam r K :=
      ⟨hstep.1, fun j hj ↦ hstep.2.1 j (by omega), fun j hj ↦ hstep.2.2 j (by omega)⟩
    have hrK : 0 < r K := stepSeq_r_pos hstepK K le_rfl
    obtain ⟨htK, hlamK, hrK_succ⟩ := hstep.2.2 K (Nat.lt_succ_self K)
    have ht_eq := eq_norm_of_mem_smoothMinimizerSet f h hrK (hstepK.2.1 K le_rfl)
    have ht_pos : 0 < t (K + 1) := lt_of_le_of_ne (ht_eq ▸ norm_nonneg _) htK.symm
    have hdiff : ‖lam (K + 1) - lam K‖ = r (K + 1) - r K := by
      rw [hlamK, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, ← ht_eq,
        abs_of_pos (div_pos hrK ht_pos), div_mul_cancel₀ _ htK, hrK_succ]; ring
    linarith [ih hstepK, norm_sub_le_norm_sub_add_norm_sub (lam (K + 1)) (lam K) (lam 0)]

/-- General exogenous step-size boundedness: for $\alpha_k \ge 0$ with
$\lambda^{k+1} = \lambda^k + \alpha_k h(x^{k+1})$ and $r_{k+1} = r_k + \alpha_k t_{k+1}$,
boundedness of $\{r_k\}$ implies boundedness of $\{\lambda^k\}$. -/
theorem isBounded_lam_of_isBounded_r_general {f : Rn → ℝ} {h : Rn → Rm}
    {x : ℕ → Rn} {t : ℕ → ℝ} {lam : ℕ → Rm} {r α : ℕ → ℝ}
    (hr₀ : 0 < r 0) (hα : ∀ k, 0 ≤ α k)
    (hmem : ∀ k, (x (k + 1), t (k + 1)) ∈ smoothMinimizerSet f h (lam k) (r k))
    (hlam : ∀ k, lam (k + 1) = lam k + α k • h (x (k + 1)))
    (hr : ∀ k, r (k + 1) = r k + α k * t (k + 1))
    (hr_bdd : Bornology.IsBounded (Set.range r)) : Bornology.IsBounded (Set.range lam) := by
  have hr_pos : ∀ k, 0 < r k := fun k ↦ by
    induction k with
    | zero => exact hr₀
    | succ k ih =>
      have ht_nn : 0 ≤ t (k + 1) :=
        (eq_norm_of_mem_smoothMinimizerSet f h ih (hmem k)) ▸ norm_nonneg _
      rw [hr k]; linarith [mul_nonneg (hα k) ht_nn]
  have hdrift : ∀ k, ‖lam k - lam 0‖ ≤ r k - r 0 := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      have ht_eq := eq_norm_of_mem_smoothMinimizerSet f h (hr_pos k) (hmem k)
      have hstep : ‖lam (k + 1) - lam k‖ = r (k + 1) - r k := by
        rw [hlam k, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg (hα k),
          ← ht_eq, hr k]; ring
      linarith [norm_sub_le_norm_sub_add_norm_sub (lam (k + 1)) (lam k) (lam 0)]
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.1 hr_bdd
  refine isBounded_iff_forall_norm_le.2 ⟨C - r 0 + ‖lam 0‖, ?_⟩
  rintro _ ⟨k, rfl⟩
  have hrk_le : r k ≤ C :=
    (le_abs_self (r k)).trans (by simpa [Real.norm_eq_abs] using hC (r k) ⟨k, rfl⟩)
  calc ‖lam k‖ = ‖(lam k - lam 0) + lam 0‖ := by rw [sub_add_cancel]
    _ ≤ ‖lam k - lam 0‖ + ‖lam 0‖ := norm_add_le _ _
    _ ≤ C - r 0 + ‖lam 0‖ := by linarith [hdrift k]

private lemma inner_add_t_mul_sub_nonneg_of_isDualOptimal {f : Rn → ℝ} {h : Rn → Rm}
    {lam : Rm} {r : ℝ} (hr : 0 < r) {xNext : Rn} {tNext : ℝ}
    (hmem : (xNext, tNext) ∈ smoothMinimizerSet f h lam r)
    {lamBar : Rm} {rBar : ℝ} (hopt : IsDualOptimal f h lamBar rBar) :
    0 ≤ ⟪h xNext, lamBar - lam⟫_ℝ + tNext * (rBar - r) := by
  have hcomb := (hopt.2 lam hr).trans (augDualFunc_le_add_inner f h hr hmem lamBar hopt.1)
  rw [augDualFunc_eq_sharpAugLag_of_mem_smoothMinimizerSet f h hr hmem, ← EReal.coe_add,
    EReal.coe_le_coe_iff] at hcomb
  linarith

/-- Pointwise penalty bound $r_k \le \|\bar{\lambda} - \lambda^k\| + \bar{r}$ against any optimal
dual solution $(\bar{\lambda}, \bar{r})$ when $t_{k+1} \neq 0$. -/
theorem r_le_norm_sub_add_of_isDualOptimal {f : Rn → ℝ} {h : Rn → Rm}
    {lam : Rm} {r : ℝ} (hr : 0 < r) {xNext : Rn} {tNext : ℝ}
    (hmem : (xNext, tNext) ∈ smoothMinimizerSet f h lam r) (ht : tNext ≠ 0)
    {lamBar : Rm} {rBar : ℝ} (hopt : IsDualOptimal f h lamBar rBar) :
    r ≤ ‖lamBar - lam‖ + rBar := by
  have ht_eq := eq_norm_of_mem_smoothMinimizerSet f h hr hmem
  have ht_pos : 0 < tNext := lt_of_le_of_ne (ht_eq ▸ norm_nonneg _) ht.symm
  have hsub := inner_add_t_mul_sub_nonneg_of_isDualOptimal hr hmem hopt
  have hcs : ⟪h xNext, lamBar - lam⟫_ℝ ≤ tNext * ‖lamBar - lam‖ :=
    ht_eq ▸ real_inner_le_norm _ _
  linarith [nonneg_of_mul_nonneg_right (by linarith : 0 ≤ tNext * (‖lamBar - lam‖ + rBar - r))
    ht_pos]

/-- Fejér contraction $\|\bar{\lambda} - (\lambda^k + \frac{r_k}{t_{k+1}} h(x^{k+1}))\|^2 \le
\|\bar{\lambda} - \lambda^k\|^2$ once $r_k \ge 2 \bar{r}$. -/
theorem norm_sub_lam_next_sq_le {f : Rn → ℝ} {h : Rn → Rm}
    {lam : Rm} {r : ℝ} (hr : 0 < r) {xNext : Rn} {tNext : ℝ}
    (hmem : (xNext, tNext) ∈ smoothMinimizerSet f h lam r) (ht : tNext ≠ 0)
    {lamBar : Rm} {rBar : ℝ} (hopt : IsDualOptimal f h lamBar rBar) (hrBar : 2 * rBar ≤ r) :
    ‖lamBar - (lam + (r / tNext) • h xNext)‖ ^ 2 ≤ ‖lamBar - lam‖ ^ 2 := by
  have ht_eq := eq_norm_of_mem_smoothMinimizerSet f h hr hmem
  have ht_pos : 0 < tNext := lt_of_le_of_ne (ht_eq ▸ norm_nonneg _) ht.symm
  have hsub := inner_add_t_mul_sub_nonneg_of_isDualOptimal hr hmem hopt
  rw [show lamBar - (lam + (r / tNext) • h xNext) = (lamBar - lam) - (r / tNext) • h xNext by abel,
    norm_sub_sq_real, inner_smul_right, real_inner_comm (h xNext) (lamBar - lam), norm_smul,
    Real.norm_eq_abs, mul_pow, sq_abs, ← ht_eq]
  have hsq : (r / tNext) ^ 2 * tNext ^ 2 = r ^ 2 := by field_simp
  have h1 := mul_le_mul_of_nonneg_left
    (by linarith : -⟪h xNext, lamBar - lam⟫_ℝ ≤ tNext * (rBar - r))
    (by positivity : 0 ≤ 2 * (r / tNext))
  have h2 : 2 * (r / tNext) * (tNext * (rBar - r)) = 2 * r * (rBar - r) := by field_simp
  nlinarith

private lemma infinite_stepSeq {f : Rn → ℝ} {h : Rn → Rm} {x : ℕ → Rn} {t : ℕ → ℝ}
    {lam : ℕ → Rm} {r : ℕ → ℝ} (hinf : IsExactAlgInfinite f h x t lam r) (K : ℕ) :
    IsExactAlgStepSeq f h x t lam r K := ⟨hinf.1, fun j _ ↦ (hinf.2 j).1, fun j _ ↦ (hinf.2 j).2⟩

/-- Along an infinite execution, boundedness of $\{r_k\}$ implies boundedness of $\{\lambda^k\}$. -/
theorem exactAlg_isBounded_lam_of_isBounded_r {f : Rn → ℝ} {h : Rn → Rm}
    {x : ℕ → Rn} {t : ℕ → ℝ} {lam : ℕ → Rm} {r : ℕ → ℝ}
    (hinf : IsExactAlgInfinite f h x t lam r) (hr_bdd : Bornology.IsBounded (Set.range r)) :
    Bornology.IsBounded (Set.range lam) := by
  have hr_pos : ∀ k, 0 < r k := fun k ↦ stepSeq_r_pos (infinite_stepSeq hinf k) k le_rfl
  refine isBounded_lam_of_isBounded_r_general (α := fun k ↦ r k / t (k + 1)) hinf.1
    (fun k ↦ div_nonneg (hr_pos k).le
      ((eq_norm_of_mem_smoothMinimizerSet f h (hr_pos k) (hinf.2 k).1) ▸ norm_nonneg _))
    (fun k ↦ (hinf.2 k).1) (fun k ↦ (hinf.2 k).2.2.1)
    (fun k ↦ by rw [(hinf.2 k).2.2.2, div_mul_cancel₀ _ (hinf.2 k).2.1]; ring) hr_bdd

/-- Along an infinite execution, boundedness of $\{\lambda^k\}$ and nonemptiness of
`dualOptimalSet` imply boundedness of $\{r_k\}$. -/
theorem exactAlg_isBounded_r_of_isBounded_lam {f : Rn → ℝ} {h : Rn → Rm}
    {x : ℕ → Rn} {t : ℕ → ℝ} {lam : ℕ → Rm} {r : ℕ → ℝ}
    (hinf : IsExactAlgInfinite f h x t lam r)
    (hlam_bdd : Bornology.IsBounded (Set.range lam)) (hDual : (dualOptimalSet f h).Nonempty) :
    Bornology.IsBounded (Set.range r) := by
  obtain ⟨⟨lamBar, rBar⟩, hopt⟩ := hDual
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.1 hlam_bdd
  refine isBounded_iff_forall_norm_le.2 ⟨‖lamBar‖ + C + rBar, ?_⟩
  rintro _ ⟨k, rfl⟩
  have hrk : 0 < r k := stepSeq_r_pos (infinite_stepSeq hinf k) k le_rfl
  have hle := r_le_norm_sub_add_of_isDualOptimal hrk (hinf.2 k).1 (hinf.2 k).2.1 hopt
  have hsub : ‖lamBar - lam k‖ ≤ ‖lamBar‖ + C :=
    (norm_sub_le lamBar (lam k)).trans (by linarith [hC (lam k) ⟨k, rfl⟩])
  rw [Real.norm_eq_abs, abs_of_pos hrk]; linarith

/-- Along an infinite execution, nonemptiness of `dualOptimalSet` implies boundedness of
$\{r_k\}$. -/
theorem exactAlg_isBounded_r_of_nonempty_dualOptimalSet {f : Rn → ℝ} {h : Rn → Rm}
    {x : ℕ → Rn} {t : ℕ → ℝ} {lam : ℕ → Rm} {r : ℕ → ℝ}
    (hinf : IsExactAlgInfinite f h x t lam r) (hDual : (dualOptimalSet f h).Nonempty) :
    Bornology.IsBounded (Set.range r) := by
  by_contra hr_unbdd
  obtain ⟨⟨lamBar, rBar⟩, hopt⟩ := hDual
  have hr_pos : ∀ k, 0 < r k := fun k ↦ stepSeq_r_pos (infinite_stepSeq hinf k) k le_rfl
  have hr_mono : Monotone r := monotone_nat_of_le_succ fun k ↦ by
    rw [(hinf.2 k).2.2.2]; linarith [hr_pos k]
  have hex_k₀ : ∃ k₀ : ℕ, 2 * rBar ≤ r k₀ := by
    by_contra! hlt; refine hr_unbdd (isBounded_iff_forall_norm_le.2 ⟨2 * rBar, ?_⟩)
    rintro _ ⟨k, rfl⟩; rw [Real.norm_eq_abs, abs_of_pos (hr_pos k)]; exact (hlt k).le
  obtain ⟨k₀, hk₀⟩ := hex_k₀
  have hfejer : ∀ d : ℕ, ‖lamBar - lam (k₀ + d)‖ ≤ ‖lamBar - lam k₀‖ := fun d ↦ by
    induction d with
    | zero => simp
    | succ d ih =>
      have hsq := norm_sub_lam_next_sq_le (hr_pos (k₀ + d)) (hinf.2 (k₀ + d)).1
        (hinf.2 (k₀ + d)).2.1 hopt (hk₀.trans (hr_mono (Nat.le_add_right k₀ d)))
      rw [← (hinf.2 (k₀ + d)).2.2.1, Nat.add_succ] at hsq
      exact (le_of_sq_le_sq hsq (norm_nonneg _)).trans ih
  have htail : Bornology.IsBounded ((fun d : ℕ ↦ lam (k₀ + d)) '' Set.univ) := by
    refine isBounded_iff_forall_norm_le.2 ⟨‖lamBar‖ + ‖lamBar - lam k₀‖, ?_⟩
    rintro _ ⟨d, _, rfl⟩
    calc ‖lam (k₀ + d)‖ = ‖lamBar - (lamBar - lam (k₀ + d))‖ := by abel_nf
      _ ≤ ‖lamBar‖ + ‖lamBar - lam (k₀ + d)‖ := norm_sub_le _ _
      _ ≤ ‖lamBar‖ + ‖lamBar - lam k₀‖ := by linarith [hfejer d]
  have hcov : Set.range lam ⊆ lam '' Set.Iio k₀ ∪ (fun d : ℕ ↦ lam (k₀ + d)) '' Set.univ := by
    rintro _ ⟨k, rfl⟩
    by_cases hk : k < k₀
    · exact Or.inl ⟨k, hk, rfl⟩
    · exact Or.inr ⟨k - k₀, trivial, by dsimp only; rw [Nat.add_sub_of_le (not_lt.1 hk)]⟩
  exact hr_unbdd (exactAlg_isBounded_r_of_isBounded_lam hinf
    ((((Set.finite_Iio k₀).image lam).isBounded.union htail).subset hcov) ⟨(lamBar, rBar), hopt⟩)

/-- When `dualOptimalSet` is nonempty, no execution can continue infinitely. -/
theorem not_isExactAlgInfinite_of_nonempty_dualOptimalSet {f : Rn → ℝ} {h : Rn → Rm}
    (hDual : (dualOptimalSet f h).Nonempty) (x : ℕ → Rn) (t : ℕ → ℝ) (lam : ℕ → Rm)
    (r : ℕ → ℝ) : ¬ IsExactAlgInfinite f h x t lam r := fun hinf ↦ by
  have hr_pos : ∀ k, 0 < r k := fun k ↦ stepSeq_r_pos (infinite_stepSeq hinf k) k le_rfl
  have hr_ge : ∀ k, r 0 ≤ r k := fun k ↦ by
    induction k with
    | zero => exact le_rfl
    | succ k ih => rw [(hinf.2 k).2.2.2]; linarith [hr_pos k]
  have hlin : ∀ k : ℕ, (k : ℝ) * r 0 ≤ r k - r 0 := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih => rw [Nat.cast_succ, add_mul, one_mul, (hinf.2 k).2.2.2]; linarith [hr_ge k]
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.1
    (exactAlg_isBounded_r_of_nonempty_dualOptimalSet hinf hDual)
  obtain ⟨k, hk⟩ := exists_nat_gt (C / r 0)
  have hle : r k ≤ C :=
    (le_abs_self (r k)).trans (by simpa [Real.norm_eq_abs] using hC (r k) ⟨k, rfl⟩)
  linarith [(div_lt_iff₀ hinf.1).1 hk, hlin k, hinf.1]

/-- Finite termination along any trajectory when `dualOptimalSet` is nonempty. -/
theorem exists_stop_of_nonempty_dualOptimalSet {f : Rn → ℝ} {h : Rn → Rm}
    (hDual : (dualOptimalSet f h).Nonempty)
    {x : ℕ → Rn} {t : ℕ → ℝ} {lam : ℕ → Rm} {r : ℕ → ℝ}
    (htraj : IsExactAlgTrajectory f h x t lam r) :
    ∃ kBar : ℕ, IsExactAlgStopAt f h x t lam r kBar ∧
      IsPrimalOptimal f h (x (kBar + 1)) ∧ IsDualOptimal f h (lam kBar) (r kBar) := by
  have hex_stop : ∃ kBar : ℕ, IsExactAlgStopAt f h x t lam r kBar := by
    by_contra! hnostop
    have hne : ∀ k, t (k + 1) ≠ 0 := fun k ↦ by
      induction k using Nat.strong_induction_on with
      | ind k ih => exact fun htk ↦ hnostop k ⟨trajectory_stepSeq_of_ne_zero htraj ih, htk⟩
    refine not_isExactAlgInfinite_of_nonempty_dualOptimalSet hDual x t lam r ⟨htraj.1, fun k ↦ ?_⟩
    obtain ⟨hmem, hupd⟩ := htraj.2 k (fun j _ ↦ hne j)
    exact ⟨hmem, hne k, hupd (hne k)⟩
  obtain ⟨kBar, hstop⟩ := hex_stop
  obtain ⟨hP, hD, -⟩ := exactAlg_stop_optimal_and_zero_duality_gap hstop
  exact ⟨kBar, hstop, hP, hD⟩

/-- Combined trajectory existence and finite termination from $(\lambda^0, r_0)$ with $r_0 > 0$. -/
theorem exists_trajectory_stop_of_nonempty_dualOptimalSet {f : Rn → ℝ} {h : Rn → Rm}
    (hA : ∀ (lam : Rm) {r : ℝ}, 0 < r → (smoothMinimizerSet f h lam r).Nonempty)
    (hDual : (dualOptimalSet f h).Nonempty) (lam₀ : Rm) {r₀ : ℝ} (hr₀ : 0 < r₀) :
    ∃ (x : ℕ → Rn) (t : ℕ → ℝ) (lam : ℕ → Rm) (r : ℕ → ℝ) (kBar : ℕ),
      lam 0 = lam₀ ∧ r 0 = r₀ ∧ IsExactAlgTrajectory f h x t lam r ∧
      IsExactAlgStopAt f h x t lam r kBar ∧
      IsPrimalOptimal f h (x (kBar + 1)) ∧ IsDualOptimal f h (lam kBar) (r kBar) := by
  obtain ⟨x, t, lam, r, hlam₀, hr₀_eq, htraj⟩ := exists_isExactAlgTrajectory hA lam₀ hr₀
  obtain ⟨kBar, hstop, hP, hD⟩ := exists_stop_of_nonempty_dualOptimalSet hDual htraj
  exact ⟨x, t, lam, r, kBar, hlam₀, hr₀_eq, htraj, hstop, hP, hD⟩

/-- Strict-positivity refinement: if $t_1 \neq 0$ and `dualOptimalSet` is nonempty, then the
trajectory stops at some $\bar{k} > 0$. -/
theorem exists_pos_stop_of_nonempty_dualOptimalSet_of_ne_zero {f : Rn → ℝ} {h : Rn → Rm}
    (hDual : (dualOptimalSet f h).Nonempty)
    {x : ℕ → Rn} {t : ℕ → ℝ} {lam : ℕ → Rm} {r : ℕ → ℝ}
    (htraj : IsExactAlgTrajectory f h x t lam r) (ht1 : t 1 ≠ 0) :
    ∃ kBar > 0, IsExactAlgStopAt f h x t lam r kBar ∧
      IsPrimalOptimal f h (x (kBar + 1)) ∧ IsDualOptimal f h (lam kBar) (r kBar) := by
  obtain ⟨kBar, hstop, hP, hD⟩ := exists_stop_of_nonempty_dualOptimalSet hDual htraj
  refine ⟨kBar, ?_, hstop, hP, hD⟩
  by_contra hk0; have hzero := Nat.eq_zero_of_not_pos hk0; subst hzero; exact ht1 hstop.2

/-! ### Clarke Generalized Gradient Formula and KKT Stationarity at Stopping -/

private lemma hasStrictFDerivAt_of_contDiffAt_one {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {g : E → F} {x : E}
    (hg : ContDiffAt ℝ 1 g x) : HasStrictFDerivAt g (fderiv ℝ g x) x := by
  obtain ⟨g', ⟨u, hu, hfderiv⟩, hcont⟩ :=
    (contDiffAt_succ_iff_hasFDerivAt (𝕜 := ℝ) (n := 0)).1 (by simpa using hg)
  have hx : g' x = fderiv ℝ g x := (hfderiv x (mem_of_mem_nhds hu)).fderiv.symm
  exact hx ▸ hasStrictFDerivAt_of_hasFDerivAt_of_continuousAt
    (Eventually.mono hu hfderiv) hcont.continuousAt

private lemma isLocallyLipschitzWithAt_norm_comp {h : Rn → Rm} {A : Rn →L[ℝ] Rm} {xHat : Rn}
    (hh : HasStrictFDerivAt h A xHat) :
    IsLocallyLipschitzWithAt (1 + ‖A‖) (fun y ↦ ‖h y‖) xHat := by
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 (hh.isLittleO.bound zero_lt_one)
  refine ⟨by positivity, Metric.ball xHat δ, Metric.ball_mem_nhds xHat hδ, fun y hy z hz ↦ ?_⟩
  have hmem : (y, z) ∈ Metric.ball (xHat, xHat) δ := by
    rw [Metric.mem_ball, Prod.dist_eq]; exact max_lt (Metric.mem_ball.1 hy) (Metric.mem_ball.1 hz)
  have hrem : ‖h y - h z - A (y - z)‖ ≤ ‖y - z‖ := by simpa [one_mul] using hball hmem
  calc |‖h y‖ - ‖h z‖| ≤ ‖(h y - h z - A (y - z)) + A (y - z)‖ := by
          simpa [sub_add_cancel] using abs_norm_sub_norm_le (h y) (h z)
    _ ≤ ‖y - z‖ + ‖A‖ * ‖y - z‖ := (norm_add_le _ _).trans (add_le_add hrem (A.le_opNorm _))
    _ = (1 + ‖A‖) * ‖y - z‖ := by ring

private lemma clarkeDirDeriv_norm_comp_of_eq_zero {h : Rn → Rm} {A : Rn →L[ℝ] Rm} {xHat : Rn}
    (hh : HasStrictFDerivAt h A xHat) (hx : h xHat = 0) (v : Rn) :
    clarkeDirDeriv (fun y ↦ ‖h y‖) xHat v = (‖A v‖ : EReal) := by
  let ψ : Rn → ℝ := fun y ↦ ‖h y‖
  have hlip := isLocallyLipschitzWithAt_norm_comp hh
  rw [← hlip.coe_toReal_clarkeDirDeriv v, EReal.coe_eq_coe_iff]
  refine le_antisymm ?_ ?_
  · rcases eq_or_ne v 0 with rfl | hv
    · rw [clarkeDirDeriv_zero_right, map_zero, norm_zero, EReal.toReal_zero]
    · have hv_pos : 0 < ‖v‖ := norm_pos_iff.2 hv
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 (hh.isLittleO.bound (div_pos hε hv_pos))
      have hle_ev : ∀ᶠ p : Rn × ℝ in 𝓝 xHat ×ˢ 𝓝[>] (0 : ℝ),
          (((ψ (p.1 + p.2 • v) - ψ p.1) / p.2 : ℝ) : EReal) ≤ ((‖A v‖ + ε : ℝ) : EReal) := by
        filter_upwards [prod_mem_prod (Metric.ball_mem_nhds xHat (half_pos hδ))
          (Ioo_mem_nhdsGT (div_pos (half_pos hδ) hv_pos))] with p ⟨hp₁, hp₂_pos, hp₂_lt⟩
        rw [EReal.coe_le_coe_iff, div_le_iff₀ hp₂_pos]
        have hp_add : p.1 + p.2 • v ∈ Metric.ball xHat δ := by
          rw [Metric.mem_ball]
          have hd1 : dist (p.1 + p.2 • v) p.1 < δ / 2 := by
            rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hp₂_pos]
            exact (lt_div_iff₀ hv_pos).1 hp₂_lt
          linarith [dist_triangle (p.1 + p.2 • v) p.1 xHat, Metric.mem_ball.1 hp₁]
        have hmem : (p.1 + p.2 • v, p.1) ∈ Metric.ball (xHat, xHat) δ := by
          rw [Metric.mem_ball, Prod.dist_eq]
          exact max_lt hp_add ((Metric.mem_ball.1 hp₁).trans (half_lt_self hδ))
        have hrem : ‖h (p.1 + p.2 • v) - h p.1 - A (p.2 • v)‖ ≤ (ε / ‖v‖) * ‖p.2 • v‖ := by
          simpa [add_sub_cancel_left] using hball hmem
        have hsub : ψ (p.1 + p.2 • v) - ψ p.1 ≤
            ‖h (p.1 + p.2 • v) - h p.1 - A (p.2 • v)‖ + ‖A (p.2 • v)‖ := by
          calc ‖h (p.1 + p.2 • v)‖ - ‖h p.1‖
              ≤ ‖h (p.1 + p.2 • v) - h p.1‖ := norm_sub_norm_le _ _
            _ = ‖(h (p.1 + p.2 • v) - h p.1 - A (p.2 • v)) + A (p.2 • v)‖ := by
                  rw [sub_add_cancel]
            _ ≤ ‖h (p.1 + p.2 • v) - h p.1 - A (p.2 • v)‖ + ‖A (p.2 • v)‖ := norm_add_le _ _
        simp only [map_smul, norm_smul, Real.norm_eq_abs, abs_of_pos hp₂_pos] at hrem hsub
        have hc : (ε / ‖v‖) * (p.2 * ‖v‖) = p.2 * ε := by field_simp
        linarith
      have hsup : clarkeDirDeriv ψ xHat v ≤ ((‖A v‖ + ε : ℝ) : EReal) := by
        have : (𝓝 xHat ×ˢ 𝓝[>] (0 : ℝ)).NeBot := inferInstance
        rw [clarkeDirDeriv_def]
        refine le_of_le_of_eq ?_
          (Filter.limsup_const (f := 𝓝 xHat ×ˢ 𝓝[>] (0 : ℝ)) ((‖A v‖ + ε : ℝ) : EReal))
        rw [Filter.limsup_eq, Filter.limsup_eq]
        exact sInf_le_sInf fun _ hc ↦ (hle_ev.and hc).mono fun _ ⟨h₁, h₂⟩ ↦ h₁.trans h₂
      exact EReal.coe_le_coe_iff.1 ((hlip.coe_toReal_clarkeDirDeriv v).trans_le hsup)
  · by_contra! hlt
    set r := (clarkeDirDeriv ψ xHat v).toReal
    let ε : ℝ := (‖A v‖ - r) / 2
    have hev : ∀ᶠ p : Rn × ℝ in 𝓝 xHat ×ˢ 𝓝[>] (0 : ℝ),
        (((ψ (p.1 + p.2 • v) - ψ p.1) / p.2 : ℝ) : EReal) < ((r + ε : ℝ) : EReal) :=
      eventually_lt_of_limsup_lt <| by
        rw [← clarkeDirDeriv_def, ← hlip.coe_toReal_clarkeDirDeriv v, EReal.coe_lt_coe_iff]
        dsimp only [ε]; linarith
    have hev_s : ∀ᶠ s : ℝ in 𝓝[>] (0 : ℝ), (ψ (xHat + s • v) - ψ xHat) / s < r + ε :=
      ((tendsto_const_nhds.prodMk tendsto_id).eventually hev).mono fun _ hs ↦
        EReal.coe_lt_coe_iff.1 hs
    have hderiv : HasDerivAt (fun s : ℝ ↦ h (xHat + s • v)) (A v) 0 := by
      have h1 : HasDerivAt (fun s : ℝ ↦ xHat + s • v) v 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add xHat
      have hh0 : HasFDerivAt h A (xHat + (0 : ℝ) • v) := by
        simpa [zero_smul, add_zero] using hh.hasFDerivAt
      exact hh0.comp_hasDerivAt (0 : ℝ) h1
    have htend : Tendsto (fun s : ℝ ↦ ‖s⁻¹ • (h (xHat + s • v) - h xHat)‖)
        (𝓝[>] (0 : ℝ)) (𝓝 ‖A v‖) :=
      ((continuous_norm.continuousAt.tendsto.comp hderiv.tendsto_slope_zero).mono_left
        (nhdsWithin_mono 0 fun _ hs ↦ Set.mem_compl_singleton_iff.2 ( LT.lt.ne' hs ))).congr
        fun s ↦ by simp [zero_smul, add_zero]
    have hgt_s := htend.eventually (Ioi_mem_nhds (show ‖A v‖ - ε < ‖A v‖ by dsimp [ε]; linarith))
    have hcomb : ∀ᶠ _s : ℝ in 𝓝[>] (0 : ℝ), False := by
      filter_upwards [self_mem_nhdsWithin, hev_s, hgt_s] with s (hs_pos : 0 < s) h1 h2
      have heq_q : (ψ (xHat + s • v) - ψ xHat) / s = ‖s⁻¹ • (h (xHat + s • v) - h xHat)‖ := by
        dsimp only [ψ]; rw [hx, norm_zero, sub_zero, sub_zero, norm_smul, Real.norm_eq_abs,
          abs_of_pos (inv_pos.2 hs_pos), div_eq_inv_mul]
      dsimp only [ε] at h1 h2; linarith
    have hnb : (𝓝[>] (0 : ℝ)).NeBot := inferInstance
    exact absurd hcomb (Filter.eventually_false_iff_eq_bot.not.2 hnb.ne)

private lemma clarkeGradSubdiff_norm_comp_of_eq_zero {h : Rn → Rm} {xHat : Rn}
    (hh : ContDiffAt ℝ 1 h xHat) (hx : h xHat = 0) :
    clarkeGradSubdiff (fun y ↦ ‖h y‖) xHat =
      {g : Rn | ∃ ξ : Rm, ‖ξ‖ ≤ 1 ∧ g = (fderiv ℝ h xHat).adjoint ξ} := by
  let A : Rn →L[ℝ] Rm := fderiv ℝ h xHat
  have hstrict := hasStrictFDerivAt_of_contDiffAt_one hh
  ext g; rw [mem_clarkeGradSubdiff_iff_forall_inner_le]
  simp only [clarkeDirDeriv_norm_comp_of_eq_zero hstrict hx, EReal.coe_le_coe_iff,
    Set.mem_ofPred_eq]
  refine ⟨fun hg ↦ ?_, fun ⟨ξ, hξ, hge⟩ v ↦ ?_⟩
  · let C : Set Rn := A.adjoint '' Metric.closedBall (0 : Rm) 1
    suffices hgC : g ∈ C by
      obtain ⟨ξ, hξ, heq⟩ := hgC
      exact ⟨ξ, by simpa [Metric.mem_closedBall, dist_zero_right] using hξ, heq.symm⟩
    have hconv : Convex ℝ C := (convex_closedBall (0 : Rm) 1).linear_image A.adjoint.toLinearMap
    have hclosed : IsClosed C :=
      ((isCompact_closedBall (0 : Rm) 1).image A.adjoint.continuous).isClosed
    by_contra hg_notMem
    obtain ⟨L, u, hL_lt, hu_lt⟩ := geometric_hahn_banach_closed_point hconv hclosed hg_notMem
    let v : Rn := (InnerProductSpace.toDual ℝ Rn).symm L
    have hL_eq : ∀ z : Rn, L z = ⟪z, v⟫_ℝ := fun z ↦ by
      rw [real_inner_comm]; change L z = InnerProductSpace.toDual ℝ Rn v z
      rw [LinearIsometryEquiv.apply_symm_apply]
    let ξ₀ : Rm := if A v = 0 then 0 else ‖A v‖⁻¹ • A v
    have hξ₀_ball : ξ₀ ∈ Metric.closedBall (0 : Rm) 1 := by
      rw [Metric.mem_closedBall, dist_zero_right]; dsimp only [ξ₀]
      split_ifs with hAv
      · simp
      · have hp : 0 < ‖A v‖ := norm_pos_iff.2 hAv
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hp), inv_mul_cancel₀ hp.ne']
    have hξ₀_ip : ⟪A.adjoint ξ₀, v⟫_ℝ = ‖A v‖ := by
      rw [ContinuousLinearMap.adjoint_inner_left]; dsimp only [ξ₀]
      split_ifs with hAv
      · simp [hAv]
      · have hp : 0 < ‖A v‖ := norm_pos_iff.2 hAv
        rw [real_inner_smul_left, real_inner_self_eq_norm_sq]; field_simp
    have h1 := hL_lt (A.adjoint ξ₀) ⟨ξ₀, hξ₀_ball, rfl⟩
    rw [hL_eq, hξ₀_ip] at h1; rw [hL_eq] at hu_lt; linarith [hg v]
  · rw [hge, ContinuousLinearMap.adjoint_inner_left]
    exact (real_inner_le_norm ξ (A v)).trans (mul_le_of_le_one_left (norm_nonneg _) hξ)

/-- Exact Clarke generalized gradient of $x \mapsto \bar{L}_1(x; \lambda, r)$ at $h(\hat{x}) = 0$
for $C^1$ data $f, h$ and $r > 0$. -/
theorem clarkeGradSubdiff_sharpAugLag_of_eq_zero {f : Rn → ℝ} {h : Rn → Rm} {xHat : Rn}
    (hf : ContDiffAt ℝ 1 f xHat) (hh : ContDiffAt ℝ 1 h xHat) (hx : h xHat = 0)
    (lam : Rm) {r : ℝ} (_hr : 0 < r) :
    clarkeGradSubdiff (fun x ↦ sharpAugLag f h x lam r) xHat =
      {g : Rn | ∃ ξ : Rm, ‖ξ‖ ≤ 1 ∧ g = ∇ f xHat + (fderiv ℝ h xHat).adjoint (lam + r • ξ)} := by
  let ψ : Rn → ℝ := fun y ↦ ‖h y‖
  have hstrict_f : HasStrictFDerivAt f (innerSL ℝ (∇ f xHat)) xHat := by
    have h2 : fderiv ℝ f xHat = innerSL ℝ (∇ f xHat) := by
      ext d; exact (inner_gradient_left (f := f) (x := xHat) (y := d)).symm
    exact h2 ▸ hasStrictFDerivAt_of_contDiffAt_one hf
  have hstrict_h := hasStrictFDerivAt_of_contDiffAt_one hh
  have hstrict_ip : HasStrictFDerivAt (fun y ↦ ⟪lam, h y⟫_ℝ)
      (innerSL ℝ ((fderiv ℝ h xHat).adjoint lam)) xHat := by
    have hclm : innerSL ℝ ((fderiv ℝ h xHat).adjoint lam) =
        (InnerProductSpace.toDual ℝ Rm lam).comp (fderiv ℝ h xHat) := by
      ext d; simp [ContinuousLinearMap.adjoint_inner_left]
    exact hclm ▸ (InnerProductSpace.toDual ℝ Rm lam).hasStrictFDerivAt.comp xHat hstrict_h
  have hstrict_L : HasStrictFDerivAt (fun y ↦ nlpLagrangian f h y lam)
      (innerSL ℝ (∇ f xHat + (fderiv ℝ h xHat).adjoint lam)) xHat := by
    rw [show (fun y ↦ nlpLagrangian f h y lam) = f + fun y ↦ ⟪lam, h y⟫_ℝ from
      funext fun y ↦ nlpLagrangian_apply f h y lam, map_add]
    exact hstrict_f.add hstrict_ip
  have hfun : (fun x ↦ sharpAugLag f h x lam r) = (r • ψ) + (fun y ↦ nlpLagrangian f h y lam) := by
    ext x; simp only [sharpAugLag_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      nlpLagrangian_apply, ψ]; ring
  rw [hfun, clarkeGradSubdiff_add_eq_of_hasStrictFDerivAt hstrict_L,
    clarkeGradSubdiff_smul (isLocallyLipschitzWithAt_norm_comp hstrict_h).isLocallyLipschitzAt r,
    clarkeGradSubdiff_norm_comp_of_eq_zero hh hx]
  ext g; simp only [Set.mem_add, Set.mem_smul_set, Set.mem_ofPred_eq, Set.mem_singleton_iff]
  exact ⟨fun ⟨_, ⟨_, ⟨ξ, hξ, rfl⟩, rfl⟩, _, rfl, heq⟩ ↦
      ⟨ξ, hξ, by rw [← heq, map_add, map_smul]; abel⟩,
    fun ⟨ξ, hξ, hge⟩ ↦ ⟨r • (fderiv ℝ h xHat).adjoint ξ, ⟨_, ⟨ξ, hξ, rfl⟩, rfl⟩, _, rfl,
      by rw [hge, map_add, map_smul]; abel⟩⟩

/-- Stopping iterate KKT multiplier existence for $C^1$ functions $f, h$. -/
theorem exists_isNLPStationaryWith_of_exactAlg_stop {f : Rn → ℝ} {h : Rn → Rm}
    (hf : ContDiff ℝ 1 f) (hh : ContDiff ℝ 1 h)
    {x : ℕ → Rn} {t : ℕ → ℝ} {lam : ℕ → Rm} {r : ℕ → ℝ} {k : ℕ}
    (hstop : IsExactAlgStopAt f h x t lam r k) :
    ∃ ξ : Rm, ‖ξ‖ ≤ 1 ∧ IsNLPStationaryWith f h (x (k + 1)) (lam k + r k • ξ) := by
  obtain ⟨hstep, ht0⟩ := hstop
  have hrk : 0 < r k := stepSeq_r_pos hstep k le_rfl
  have hmem := hstep.2.1 k le_rfl
  have hx0 : h (x (k + 1)) = 0 :=
    norm_eq_zero.1 ((eq_norm_of_mem_smoothMinimizerSet f h hrk hmem).symm.trans ht0)
  have h0_mem := zero_mem_clarkeGradSubdiff_of_isLocalMin
    ((isMinOn_sharpAugLag_of_mem_smoothMinimizerSet f h hrk hmem).isLocalMin univ_mem)
  rw [clarkeGradSubdiff_sharpAugLag_of_eq_zero hf.contDiffAt hh.contDiffAt hx0 (lam k) hrk]
    at h0_mem
  obtain ⟨ξ, hξ, heq⟩ := h0_mem
  exact ⟨ξ, hξ, (isNLPStationaryWith_iff_gradient (hf.differentiable one_ne_zero (x (k + 1)))
    (hh.differentiable one_ne_zero (x (k + 1))) _).2 ⟨heq.symm, hx0⟩⟩

/-- Stopping iterate KKT stationarity for $C^1$ functions $f, h$. -/
theorem isNLPStationary_of_exactAlg_stop {f : Rn → ℝ} {h : Rn → Rm}
    (hf : ContDiff ℝ 1 f) (hh : ContDiff ℝ 1 h)
    {x : ℕ → Rn} {t : ℕ → ℝ} {lam : ℕ → Rm} {r : ℕ → ℝ} {k : ℕ}
    (hstop : IsExactAlgStopAt f h x t lam r k) : IsNLPStationary f h (x (k + 1)) := by
  rw [isNLPStationary_iff]
  obtain ⟨ξ, _, hstat⟩ := exists_isNLPStationaryWith_of_exactAlg_stop hf hh hstop
  exact ⟨lam k + r k • ξ, hstat⟩

end AugmentedDual

/-! ### Planar Quadratic Benchmark Witnesses and `k = 0` Stopping Example -/

section PlanarQuadExample

/-- Planar point $(a, b) \in \mathbb{R}^2$. -/
def planarPt (a b : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 fun i : Fin 2 ↦ if i = 0 then a else b
/-- Definitional unfolding of `planarPt`. -/
theorem planarPt_def (a b : ℝ) :
    planarPt a b = WithLp.toLp 2 fun i : Fin 2 ↦ if i = 0 then a else b := by rfl
@[simp] theorem planarPt_zero (a b : ℝ) : planarPt a b 0 = a := by rfl
@[simp] theorem planarPt_one (a b : ℝ) : planarPt a b 1 = b := by rfl

/-- One-dimensional dual vector $\mu \in \mathbb{R}^1$. -/
def scalarDual (μ : ℝ) : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ : Fin 1 ↦ μ
/-- Definitional unfolding of `scalarDual`. -/
theorem scalarDual_def (μ : ℝ) : scalarDual μ = WithLp.toLp 2 fun _ : Fin 1 ↦ μ := by rfl
@[simp] theorem scalarDual_apply (μ : ℝ) (i : Fin 1) : scalarDual μ i = μ := by rfl

/-- Planar quadratic objective $f(x_1, x_2) = \frac{1}{2}(x_1^2 + x_2^2)$ on $\mathbb{R}^2$. -/
noncomputable def planarQuadObj (x : EuclideanSpace ℝ (Fin 2)) : ℝ := ((x 0) ^ 2 + (x 1) ^ 2) / 2
/-- Definitional unfolding of `planarQuadObj`. -/
theorem planarQuadObj_def :
    planarQuadObj = fun x : EuclideanSpace ℝ (Fin 2) ↦ ((x 0) ^ 2 + (x 1) ^ 2) / 2 := by rfl
@[simp, grind =] theorem planarQuadObj_apply (x : EuclideanSpace ℝ (Fin 2)) :
    planarQuadObj x = ((x 0) ^ 2 + (x 1) ^ 2) / 2 := by rfl

/-- Affine equality constraint $h(x_1, x_2) = x_1 - 1$ from $\mathbb{R}^2$ to $\mathbb{R}^1$. -/
noncomputable def planarLinCon (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 1) :=
  WithLp.toLp 2 (fun _ : Fin 1 ↦ x 0 - 1)
/-- Definitional unfolding of `planarLinCon`. -/
theorem planarLinCon_def :
    planarLinCon = fun x : EuclideanSpace ℝ (Fin 2) ↦
      WithLp.toLp 2 (fun _ : Fin 1 ↦ x 0 - 1) := by rfl
@[simp, grind =] theorem planarLinCon_apply (x : EuclideanSpace ℝ (Fin 2)) (i : Fin 1) :
    planarLinCon x i = x 0 - 1 := by rfl

private lemma planarLinCon_norm (x : EuclideanSpace ℝ (Fin 2)) : ‖planarLinCon x‖ = |x 0 - 1| :=
  ((sq_eq_sq₀ (abs_nonneg _) (norm_nonneg _)).1 (by simp [EuclideanSpace.real_norm_sq_eq])).symm

private lemma planarQuad_sharpAugLag_eq (x : EuclideanSpace ℝ (Fin 2))
    (lam : EuclideanSpace ℝ (Fin 1)) (r : ℝ) :
    sharpAugLag planarQuadObj planarLinCon x lam r =
      ((x 0) ^ 2 + (x 1) ^ 2) / 2 + lam 0 * (x 0 - 1) + r * |x 0 - 1| := by
  simp only [sharpAugLag_apply, planarQuadObj_apply, PiLp.inner_apply, Fin.sum_univ_one,
    planarLinCon_apply, RCLike.inner_apply, conj_trivial, planarLinCon_norm]; ring

private lemma planarPt_ext {x : EuclideanSpace ℝ (Fin 2)} {a b : ℝ}
    (h0 : x 0 = a) (h1 : x 1 = b) : x = planarPt a b := by
  ext i; fin_cases i <;> simpa [planarPt]

private lemma planarQuad_minimizerSet_eq_of_unique {lam : EuclideanSpace ℝ (Fin 1)} {r : ℝ}
    (hr : 0 < r) {xStar : EuclideanSpace ℝ (Fin 2)} {tStar : ℝ}
    (htStar : ‖planarLinCon xStar‖ = tStar)
    (hmin : ∀ y, sharpAugLag planarQuadObj planarLinCon xStar lam r ≤
      sharpAugLag planarQuadObj planarLinCon y lam r)
    (huniq : ∀ y, sharpAugLag planarQuadObj planarLinCon y lam r ≤
      sharpAugLag planarQuadObj planarLinCon xStar lam r → y = xStar) :
    smoothMinimizerSet planarQuadObj planarLinCon lam r = {(xStar, tStar)} := by
  ext p; rw [Set.mem_singleton_iff]
  refine ⟨fun hp ↦ ?_, fun hp ↦ ?_⟩
  · have ht := eq_norm_of_mem_smoothMinimizerSet planarQuadObj planarLinCon hr hp
    have hx := huniq p.1
      (isMinOn_sharpAugLag_of_mem_smoothMinimizerSet _ _ hr hp (mem_univ xStar))
    exact Prod.ext hx (ht.trans (hx ▸ htStar))
  · rw [hp, ← htStar, mem_smoothMinimizerSet_iff_le _ _ lam hr,
      smoothAugLag_norm_eq_sharpAugLag _ _ lam hr xStar]
    exact fun x t ↦ (EReal.coe_le_coe_iff.2 (hmin x)).trans
      (sharpAugLag_le_smoothAugLag _ _ lam hr x t)

private lemma planarQuad_minimizerSet_of_abs_le {lam : EuclideanSpace ℝ (Fin 1)} {r : ℝ}
    (hr : 0 < r) (h1 : |1 + lam 0| ≤ r) :
    smoothMinimizerSet planarQuadObj planarLinCon lam r = {(planarPt 1 0, 0)} := by
  have habs := abs_le.1 h1
  refine planarQuad_minimizerSet_eq_of_unique hr (by simp [planarLinCon_norm]) (fun y ↦ ?_)
    (fun y hle ↦ ?_)
  · rw [planarQuad_sharpAugLag_eq, planarQuad_sharpAugLag_eq]
    simp only [planarPt_zero, planarPt_one, sub_self, abs_zero, mul_zero, add_zero]
    rcases le_total 0 (y 0 - 1) with hu | hu
    · rw [abs_of_nonneg hu]; nlinarith [sq_nonneg (y 0 - 1), sq_nonneg (y 1)]
    · rw [abs_of_nonpos hu]; nlinarith [sq_nonneg (y 0 - 1), sq_nonneg (y 1)]
  · rw [planarQuad_sharpAugLag_eq, planarQuad_sharpAugLag_eq] at hle
    simp only [planarPt_zero, planarPt_one, sub_self, abs_zero, mul_zero, add_zero] at hle
    rcases le_total 0 (y 0 - 1) with hu | hu
    · rw [abs_of_nonneg hu] at hle
      exact planarPt_ext (by nlinarith [sq_nonneg (y 0 - 1), sq_nonneg (y 1)])
        (by nlinarith [sq_nonneg (y 0 - 1), sq_nonneg (y 1)])
    · rw [abs_of_nonpos hu] at hle
      exact planarPt_ext (by nlinarith [sq_nonneg (y 0 - 1), sq_nonneg (y 1)])
        (by nlinarith [sq_nonneg (y 0 - 1), sq_nonneg (y 1)])

private lemma planarQuad_minimizerSet_of_gt {lam : EuclideanSpace ℝ (Fin 1)} {r : ℝ}
    (hr : 0 < r) (hgt : r < 1 + lam 0) :
    smoothMinimizerSet planarQuadObj planarLinCon lam r =
      {(planarPt (r - lam 0) 0, 1 + lam 0 - r)} := by
  refine planarQuad_minimizerSet_eq_of_unique hr
    (by rw [planarLinCon_norm, planarPt_zero, abs_of_neg (by linarith)]; ring)
    (fun y ↦ ?_) (fun y hle ↦ ?_)
  · rw [planarQuad_sharpAugLag_eq, planarQuad_sharpAugLag_eq]
    simp only [planarPt_zero, planarPt_one, abs_of_neg (by linarith : r - lam 0 - 1 < 0)]
    nlinarith [mul_le_mul_of_nonneg_left (neg_le_abs (y 0 - 1)) hr.le,
      sq_nonneg (y 0 - (r - lam 0)), sq_nonneg (y 1)]
  · rw [planarQuad_sharpAugLag_eq, planarQuad_sharpAugLag_eq] at hle
    simp only [planarPt_zero, planarPt_one, abs_of_neg (by linarith : r - lam 0 - 1 < 0)] at hle
    have hge := mul_le_mul_of_nonneg_left (neg_le_abs (y 0 - 1)) hr.le
    exact planarPt_ext (by nlinarith [sq_nonneg (y 0 - (r - lam 0)), sq_nonneg (y 1)])
      (by nlinarith [sq_nonneg (y 0 - (r - lam 0)), sq_nonneg (y 1)])

/-- Smoothness ($C^2$) and nonemptiness of `smoothMinimizerSet` and `dualOptimalSet` for
$\min \{ \frac{1}{2}(x_1^2 + x_2^2) \mid x_1 - 1 = 0 \}$ on $\mathbb{R}^2$. -/
theorem planarQuad_nonempty_smoothMinimizerSet_and_dualOptimalSet :
    ContDiff ℝ 2 planarQuadObj ∧ ContDiff ℝ 2 planarLinCon ∧
      (∀ (lam : EuclideanSpace ℝ (Fin 1)) {r : ℝ}, 0 < r →
        (smoothMinimizerSet planarQuadObj planarLinCon lam r).Nonempty) ∧
      (dualOptimalSet planarQuadObj planarLinCon).Nonempty := by
  let p0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 0
  let p1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 1
  have hf : ContDiff ℝ 2 planarQuadObj := by
    rw [planarQuadObj_def]; exact ((p0.contDiff.pow 2).add (p1.contDiff.pow 2)).div_const 2
  have hh : ContDiff ℝ 2 planarLinCon := by
    rw [planarLinCon_def, contDiff_euclidean]; intro _; exact p0.contDiff.sub contDiff_const
  refine ⟨hf, hh, fun lam {r} hr ↦ ?_, ⟨(scalarDual (-1), 1), zero_lt_one, fun lam {r} hr ↦ ?_⟩⟩
  · by_cases h1 : |1 + lam 0| ≤ r
    · rw [planarQuad_minimizerSet_of_abs_le hr h1]; exact singleton_nonempty _
    · by_cases hpos : 0 ≤ 1 + lam 0
      · rw [planarQuad_minimizerSet_of_gt hr (by linarith [abs_of_nonneg hpos, not_le.1 h1])]
        exact singleton_nonempty _
      · have hneg : 1 + lam 0 < -r := by linarith [abs_of_neg (not_le.1 hpos), not_le.1 h1]
        let xS := planarPt (-r - lam 0) 0
        refine ⟨(xS, ‖planarLinCon xS‖), ?_⟩
        rw [mem_smoothMinimizerSet_iff_le _ _ lam hr, smoothAugLag_norm_eq_sharpAugLag _ _ lam hr]
        refine fun y t ↦ (EReal.coe_le_coe_iff.2 ?_).trans
          (sharpAugLag_le_smoothAugLag _ _ lam hr y t)
        rw [planarQuad_sharpAugLag_eq, planarQuad_sharpAugLag_eq]
        simp only [xS, planarPt_zero, planarPt_one, abs_of_pos (by linarith : 0 < -r - lam 0 - 1)]
        nlinarith [mul_le_mul_of_nonneg_left (le_abs_self (y 0 - 1)) hr.le,
          sq_nonneg (y 0 - (-r - lam 0)), sq_nonneg (y 1)]
  · have hmem0 : (planarPt 1 0, 0) ∈
        smoothMinimizerSet planarQuadObj planarLinCon (scalarDual (-1)) 1 := by
      rw [planarQuad_minimizerSet_of_abs_le zero_lt_one (by norm_num)]; rfl
    have hfeas : planarPt 1 0 ∈ nlpFeasibleSet planarLinCon := by
      rw [mem_nlpFeasibleSet_iff]; ext i; simp
    rw [← (mem_smoothMinimizerSet_iff _ _ _ _).1 hmem0,
      smoothAugLag_zero_of_eq_zero _ _ _ _ ((mem_nlpFeasibleSet_iff _).1 hfeas)]
    exact augDualFunc_le_primal planarQuadObj planarLinCon lam hr hfeas

/-- Counterexample to $\bar{k} > 0$: from $\lambda^0 = -1$ and $r_0 = 1$,
$A(\lambda^0, r_0) = \{ ((1, 0), 0) \}$, so every trajectory stops at $\bar{k} = 0$ and never at
any $\bar{k} > 0$. -/
theorem planarQuad_stop_at_zero_counterexample :
    smoothMinimizerSet planarQuadObj planarLinCon (scalarDual (-1)) 1 = {(planarPt 1 0, 0)} ∧
      ∀ (x : ℕ → EuclideanSpace ℝ (Fin 2)) (t : ℕ → ℝ)
        (lam : ℕ → EuclideanSpace ℝ (Fin 1)) (r : ℕ → ℝ),
        lam 0 = scalarDual (-1) → r 0 = 1 →
        IsExactAlgTrajectory planarQuadObj planarLinCon x t lam r →
        IsExactAlgStopAt planarQuadObj planarLinCon x t lam r 0 ∧
          ¬ ∃ kBar > 0, IsExactAlgStopAt planarQuadObj planarLinCon x t lam r kBar := by
  have hset := planarQuad_minimizerSet_of_abs_le (lam := scalarDual (-1)) zero_lt_one (by norm_num)
  refine ⟨hset, fun x t lam r hlam0 hr0 htraj ↦ ?_⟩
  have hmem0 := (htraj.2 0 (by simp)).1
  rw [hlam0, hr0, hset, Set.mem_singleton_iff] at hmem0
  have ht1 : t 1 = 0 := congrArg Prod.snd hmem0
  exact ⟨⟨trajectory_stepSeq_of_ne_zero htraj (by simp), ht1⟩,
    fun ⟨_, hk_pos, hstop_k⟩ ↦ (hstop_k.1.2.2 0 hk_pos).1 ht1⟩

/-- Two-stage planar execution witness: from $\lambda^0 = 0$ and $r_0 = \frac{1}{2}$, every
trajectory has $t_1 = \frac{1}{2} \neq 0$, strictly increases $\tilde{q}$ from $\frac{3}{8}$ to
$\frac{1}{2}$ at $(\lambda^1, r_1) = (-\frac{1}{2}, 1)$, and stops at $\bar{k} = 1 > 0$ at a KKT
stationary global solution. -/
theorem planarQuad_stop_at_one_witness :
    ∀ (x : ℕ → EuclideanSpace ℝ (Fin 2)) (t : ℕ → ℝ)
      (lam : ℕ → EuclideanSpace ℝ (Fin 1)) (r : ℕ → ℝ),
      lam 0 = scalarDual 0 → r 0 = 1 / 2 →
      IsExactAlgTrajectory planarQuadObj planarLinCon x t lam r →
      t 1 = 1 / 2 ∧ ¬ IsDualOptimal planarQuadObj planarLinCon (lam 0) (r 0) ∧
        augDualFunc planarQuadObj planarLinCon (WithLp.toLp 2 (lam 0, r 0)) <
          augDualFunc planarQuadObj planarLinCon (WithLp.toLp 2 (lam 1, r 1)) ∧
        IsExactAlgStopAt planarQuadObj planarLinCon x t lam r 1 ∧
        IsNLPStationary planarQuadObj planarLinCon (x 2) := by
  intro x t lam r hlam0 hr0 htraj
  have hr0_pos : (0 : ℝ) < 1 / 2 := by norm_num
  have hset0 := planarQuad_minimizerSet_of_gt (lam := scalarDual 0) hr0_pos (by norm_num)
  have hmem0 : (x 1, t 1) ∈ smoothMinimizerSet planarQuadObj planarLinCon (scalarDual 0) (1 / 2) :=
    hlam0 ▸ hr0 ▸ (htraj.2 0 (by simp)).1
  have hp1 : (x 1, t 1) = (planarPt (1 / 2) 0, 1 / 2) := by
    have hp := Set.mem_singleton_iff.1 (hset0 ▸ hmem0)
    refine Prod.ext (by simpa using congrArg Prod.fst hp) ?_
    have hs := congrArg Prod.snd hp; simp only [scalarDual_apply] at hs; norm_num at hs; exact hs
  have hx1 : x 1 = planarPt (1 / 2) 0 := congrArg Prod.fst hp1
  have ht1 : t 1 = 1 / 2 := congrArg Prod.snd hp1
  have ht1_ne : t 1 ≠ 0 := by rw [ht1]; norm_num
  obtain ⟨hlam1_eq, hr1_eq⟩ := (htraj.2 0 (by simp)).2 ht1_ne
  have hlam1 : lam 1 = scalarDual (-1 / 2) := by
    rw [hlam1_eq, hlam0, hr0, ht1, hx1]; ext i; simp; norm_num
  have hr1 : r 1 = 1 := by rw [hr1_eq, hr0]; norm_num
  have hprev1 : ∀ j < 1, t (j + 1) ≠ 0 := fun j hj ↦ (Nat.lt_one_iff.1 hj) ▸ ht1_ne
  have hmem1 : (x 2, t 2) ∈ smoothMinimizerSet planarQuadObj planarLinCon
      (scalarDual (-1 / 2)) 1 := hlam1 ▸ hr1 ▸ (htraj.2 1 hprev1).1
  have hset1 := planarQuad_minimizerSet_of_abs_le (lam := scalarDual (-1 / 2)) zero_lt_one
    (by norm_num)
  have hp2 : (x 2, t 2) = (planarPt 1 0, 0) := Set.mem_singleton_iff.1 (hset1 ▸ hmem1)
  have hstop1 : IsExactAlgStopAt planarQuadObj planarLinCon x t lam r 1 :=
    ⟨trajectory_stepSeq_of_ne_zero htraj hprev1, congrArg Prod.snd hp2⟩
  have hq0 : augDualFunc planarQuadObj planarLinCon (WithLp.toLp 2 (lam 0, r 0)) =
      ((3 / 8 : ℝ) : EReal) := by
    rw [hlam0, hr0, augDualFunc_eq_sharpAugLag_of_mem_smoothMinimizerSet _ _ hr0_pos hmem0,
      EReal.coe_eq_coe_iff, hx1, planarQuad_sharpAugLag_eq]
    simp only [planarPt_zero, planarPt_one, scalarDual_apply]
    rw [abs_of_neg (by norm_num : (1 : ℝ) / 2 - 1 < 0)]; norm_num
  have hq1 : augDualFunc planarQuadObj planarLinCon (WithLp.toLp 2 (lam 1, r 1)) =
      ((1 / 2 : ℝ) : EReal) := by
    have hval := (exactAlg_stop_optimal_and_zero_duality_gap hstop1).2.2.1
    change _ = (planarQuadObj (x 2) : EReal) at hval
    have hx2 : x 2 = planarPt 1 0 := congrArg Prod.fst hp2
    rw [hval, hx2, planarQuadObj_apply, planarPt_zero, planarPt_one]; norm_num
  have hlt_q : augDualFunc planarQuadObj planarLinCon (WithLp.toLp 2 (lam 0, r 0)) <
      augDualFunc planarQuadObj planarLinCon (WithLp.toLp 2 (lam 1, r 1)) := by
    rw [hq0, hq1, EReal.coe_lt_coe_iff]; norm_num
  have hnot_opt0 : ¬ IsDualOptimal planarQuadObj planarLinCon (lam 0) (r 0) := fun hopt ↦
    not_lt_of_ge (hopt.2 (lam 1) (by rw [hr1]; exact zero_lt_one)) hlt_q
  obtain ⟨hf, hh, -⟩ := planarQuad_nonempty_smoothMinimizerSet_and_dualOptimalSet
  exact ⟨ht1, hnot_opt0, hlt_q, hstop1,
    isNLPStationary_of_exactAlg_stop (hf.of_le one_le_two) (hh.of_le one_le_two) hstop1⟩

/-- Existential counterexample to the strict $\bar{k} > 0$ bound in Theorem 2.2 on the shared
$C^2$ carriers: all hypotheses of Theorem 2.2 hold on `(planarQuadObj, planarLinCon)`, yet there
exists a valid trajectory stopping at $\bar{k} = 0$ and never at any $\bar{k} > 0$. -/
theorem exists_planarQuad_not_pos_stop_counterexample :
    ∃ (f : EuclideanSpace ℝ (Fin 2) → ℝ)
      (h : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 1))
      (x : ℕ → EuclideanSpace ℝ (Fin 2)) (t : ℕ → ℝ)
      (lam : ℕ → EuclideanSpace ℝ (Fin 1)) (r : ℕ → ℝ),
      ContDiff ℝ 2 f ∧ ContDiff ℝ 2 h ∧
      (∀ (μ : EuclideanSpace ℝ (Fin 1)) {ρ : ℝ}, 0 < ρ →
        (smoothMinimizerSet f h μ ρ).Nonempty) ∧
      (dualOptimalSet f h).Nonempty ∧
      IsExactAlgTrajectory f h x t lam r ∧
      IsExactAlgStopAt f h x t lam r 0 ∧
      ¬ ∃ kBar > 0, IsExactAlgStopAt f h x t lam r kBar := by
  obtain ⟨hf, hh, hA, hDual⟩ := planarQuad_nonempty_smoothMinimizerSet_and_dualOptimalSet
  obtain ⟨x, t, lam, r, hlam0, hr0, htraj⟩ :=
    exists_isExactAlgTrajectory hA (scalarDual (-1)) zero_lt_one
  obtain ⟨hstop0, hnot_pos⟩ :=
    planarQuad_stop_at_zero_counterexample.2 x t lam r hlam0 hr0 htraj
  exact ⟨planarQuadObj, planarLinCon, x, t, lam, r, hf, hh, hA, hDual, htraj, hstop0, hnot_pos⟩

/-- Concrete two-stage planar witness producing `IsExactAlgStepSeq` with $t_1 = \frac{1}{2} \neq 0$
before stopping at iteration $1$. -/
theorem exists_planarQuad_isExactAlgStepSeq :
    ∃ (x : ℕ → EuclideanSpace ℝ (Fin 2)) (t : ℕ → ℝ)
      (lam : ℕ → EuclideanSpace ℝ (Fin 1)) (r : ℕ → ℝ),
      t 1 = 1 / 2 ∧ IsExactAlgStepSeq planarQuadObj planarLinCon x t lam r 1 := by
  obtain ⟨_, _, hA, _⟩ := planarQuad_nonempty_smoothMinimizerSet_and_dualOptimalSet
  obtain ⟨x, t, lam, r, hlam0, hr0, htraj⟩ :=
    exists_isExactAlgTrajectory hA (scalarDual 0) (by norm_num : (0 : ℝ) < 1 / 2)
  obtain ⟨ht1, _, _, hstop1, _⟩ := planarQuad_stop_at_one_witness x t lam r hlam0 hr0 htraj
  exact ⟨x, t, lam, r, ht1, hstop1.1⟩

/-- Everywhere-infeasible constant constraint $h(x_1, x_2) = 1$ from $\mathbb{R}^2$ to
$\mathbb{R}^1$. -/
def planarConstCon (_x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 1) := scalarDual 1

/-- Definitional unfolding of `planarConstCon`. -/
theorem planarConstCon_def :
    planarConstCon = fun _ : EuclideanSpace ℝ (Fin 2) ↦ scalarDual 1 := by rfl

@[simp, grind =] theorem planarConstCon_apply (x : EuclideanSpace ℝ (Fin 2)) (i : Fin 1) :
    planarConstCon x i = 1 := by rfl

/-- Concrete $C^2$ planar witness producing `IsExactAlgInfinite`: on $f(x) = \frac{1}{2}\|x\|^2$
with infeasible constant constraint $h(x) = 1$, $A(\lambda, r) = \{((0, 0), 1)\} \neq \emptyset$
holds for all $(\lambda, r) \in \mathbb{R}^1 \times (0, \infty)$, `dualOptimalSet` is empty, and
Algorithm 1 generates an unbounded infinite execution. -/
theorem exists_planarConst_isExactAlgInfinite :
    ContDiff ℝ 2 planarQuadObj ∧ ContDiff ℝ 2 planarConstCon ∧
      (∀ (lam : EuclideanSpace ℝ (Fin 1)) {r : ℝ}, 0 < r →
        (smoothMinimizerSet planarQuadObj planarConstCon lam r).Nonempty) ∧
      dualOptimalSet planarQuadObj planarConstCon = ∅ ∧
      ∃ (x : ℕ → EuclideanSpace ℝ (Fin 2)) (t : ℕ → ℝ)
        (lam : ℕ → EuclideanSpace ℝ (Fin 1)) (r : ℕ → ℝ),
        IsExactAlgInfinite planarQuadObj planarConstCon x t lam r ∧
        ¬ Bornology.IsBounded (Set.range r) ∧
        ¬ Bornology.IsBounded (Set.range lam) := by
  obtain ⟨hf, _, _, _⟩ := planarQuad_nonempty_smoothMinimizerSet_and_dualOptimalSet
  have hh : ContDiff ℝ 2 planarConstCon := contDiff_const
  have hnorm_one : ∀ y : EuclideanSpace ℝ (Fin 2), ‖planarConstCon y‖ = 1 := fun y ↦
    ((sq_eq_sq₀ zero_le_one (norm_nonneg _)).1
      (by simp [EuclideanSpace.real_norm_sq_eq])).symm
  have hmem0 : ∀ (μ : EuclideanSpace ℝ (Fin 1)) {ρ : ℝ}, 0 < ρ →
      ((0 : EuclideanSpace ℝ (Fin 2)), (1 : ℝ)) ∈
        smoothMinimizerSet planarQuadObj planarConstCon μ ρ := fun μ {ρ} hρ ↦ by
    rw [← hnorm_one 0, mem_smoothMinimizerSet_iff_le _ _ μ hρ,
      smoothAugLag_norm_eq_sharpAugLag _ _ μ hρ 0]
    refine fun y τ ↦ (EReal.coe_le_coe_iff.2 ?_).trans
      (sharpAugLag_le_smoothAugLag _ _ μ hρ y τ)
    simp only [sharpAugLag_apply, planarQuadObj_apply, PiLp.zero_apply, PiLp.inner_apply,
      Fin.sum_univ_one, planarConstCon_apply, RCLike.inner_apply, conj_trivial, hnorm_one]
    nlinarith [sq_nonneg (y 0), sq_nonneg (y 1)]
  let x : ℕ → EuclideanSpace ℝ (Fin 2) := fun _ ↦ 0
  let t : ℕ → ℝ := fun _ ↦ 1
  let r : ℕ → ℝ := fun k ↦ (2 : ℝ) ^ k
  let lam : ℕ → EuclideanSpace ℝ (Fin 1) := fun k ↦ scalarDual ((2 : ℝ) ^ k - 1)
  have hinf : IsExactAlgInfinite planarQuadObj planarConstCon x t lam r := by
    rw [isExactAlgInfinite_iff]
    refine ⟨by simp [r], fun k ↦ ⟨hmem0 (lam k) (by positivity), one_ne_zero, ?_, ?_⟩⟩
    · ext i
      simp only [lam, r, t, x, PiLp.add_apply, PiLp.smul_apply, scalarDual_apply,
        planarConstCon_apply, smul_eq_mul, pow_succ]
      ring
    · simp only [r, pow_succ]
      ring
  have hdual_empty : dualOptimalSet planarQuadObj planarConstCon = ∅ :=
    Set.eq_empty_iff_forall_notMem.2 fun q hq ↦
      not_isExactAlgInfinite_of_nonempty_dualOptimalSet ⟨q, hq⟩ x t lam r hinf
  have hr_unbdd : ¬ Bornology.IsBounded (Set.range r) := fun hbdd ↦
    not_bddAbove_of_tendsto_atTop (tendsto_pow_atTop_atTop_of_one_lt one_lt_two) hbdd.bddAbove
  have hlam_unbdd : ¬ Bornology.IsBounded (Set.range lam) := fun hbdd ↦ by
    obtain ⟨B, hB⟩ := hbdd.exists_norm_le
    refine hr_unbdd (isBounded_iff_forall_norm_le.2 ⟨B + 1, ?_⟩)
    rintro _ ⟨k, rfl⟩
    have hnorm_lam : ‖lam k‖ = (2 : ℝ) ^ k - 1 := by
      have hge : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ one_le_two
      refine ((sq_eq_sq₀ (by linarith) (norm_nonneg _)).1 ?_).symm
      simp [lam, EuclideanSpace.real_norm_sq_eq]
    have hk := hB (lam k) ⟨k, rfl⟩
    rw [Real.norm_of_nonneg (by positivity : 0 ≤ r k)]
    dsimp only [r]
    linarith [hnorm_lam]
  exact ⟨hf, hh, fun μ {ρ} hρ ↦ ⟨(0, 1), hmem0 μ hρ⟩, hdual_empty,
    ⟨x, t, lam, r, hinf, hr_unbdd, hlam_unbdd⟩⟩

end PlanarQuadExample

end Papers.arxiv_2410_03050
