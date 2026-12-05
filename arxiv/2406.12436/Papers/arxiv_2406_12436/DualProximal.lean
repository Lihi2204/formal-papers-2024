module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alberto De Marchi, "Affordable
   mixed-integer Lagrangian methods: optimality conditions and convergence analysis",
   arXiv:2406.12436, https://arxiv.org/abs/2406.12436. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Variational.MoreauDecomposition
public import Papers.arxiv_2406_12436.ConicDuality

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Dual Proximal Point Interpretations of the Augmented Lagrangian

This module formalizes the Lagrangian dual function, its Moreau–Yosida proximal mapping on the
polar multiplier cone, the proximal-Lagrangian local saddle-point theorem, the exact dual proximal
identity at step size $\mu^{-1}$, and counterexamples isolating step-size scaling and nonconvex
duality gaps under standard Lean axioms.

## Main declarations

- Dual function `MixedIntegerNLP.dualFunc`, cone-restricted negated dual objective
  `MixedIntegerNLP.negDualFuncOnCone`, epigraph convexity
  `MixedIntegerNLP.convex_epigraph_negDualFuncOnCone`, and dual proximal operator
  `MixedIntegerNLP.dualProx` (built on `TauCeti.proximalMap`).
- Unconditional primal criticality and proximal-Lagrangian local saddle-point theorem
  `MixedIntegerNLP.proxPoint_localSaddle_and_primalCritical`.
- Exact dual proximal identity `MixedIntegerNLP.augMultiplier_eq_dualProx_inv` at step size
  $\mu^{-1}$ under global primal Lagrangian optimality, together with its convex continuous
  corollary `MixedIntegerNLP.augMultiplier_eq_dualProx_inv_of_convex`.
- Counterexamples `thm_proxPointMethod_counterexample_stepSize` ($\mu = 2 \neq \mu^{-1}$) and
  `thm_proxPointMethod_counterexample_nonconvexGap` ($\mu = \mu^{-1} = 1$, discrete duality gap).

## Source correspondence

- Section 4.3 dual problem, proximal operator, and Theorem 4.5 `\label{thm:proxPointMethod0}`
  (`main.tex:1354-1478`, `arXiv:2406.12436`): `MixedIntegerNLP.dualFunc`,
  `MixedIntegerNLP.negDualFuncOnCone`, `MixedIntegerNLP.convex_epigraph_negDualFuncOnCone`,
  `MixedIntegerNLP.dualProx`, `MixedIntegerNLP.proxPoint_localSaddle_and_primalCritical`,
  `MixedIntegerNLP.augMultiplier_eq_dualProx_inv`,
  `MixedIntegerNLP.augMultiplier_eq_dualProx_inv_of_convex`,
  `thm_proxPointMethod_counterexample_stepSize`,
  `thm_proxPointMethod_counterexample_nonconvexGap`.

## Formalization Notes

In Theorem 4.5 (`\label{thm:proxPointMethod0}`, `main.tex:1403-1410`, `arXiv:2406.12436`), the
displayed identity $\bar{y} = \mathrm{prox}_{-\mu \varphi}(w)$ uses proximal parameter $\nu = \mu$
rather than $\nu = \mu^{-1}$ under the proximal convention
$\mathrm{prox}_{-\nu \varphi}(w) = \arg\min_{y \in \mathcal{Y}} \{-\varphi(y) +
\frac{1}{2\nu}\|y - w\|^2\}$ of `main.tex:1385-1388`, and passing from
$\max_{y \in \mathcal{Y}} h(\bar{x}, y)$ to $\mathrm{prox}_{-\mu^{-1}\varphi}(w)$ requires
$\bar{x}$ to globally minimize $\mathcal{L}(\cdot, \bar{y})$ over $\mathcal{X}$ rather than merely
being critical (`thm_proxPointMethod_counterexample_stepSize`,
`thm_proxPointMethod_counterexample_nonconvexGap`). Both the unconditional local-saddle / primal
criticality conclusions (`MixedIntegerNLP.proxPoint_localSaddle_and_primalCritical`) and the
repaired dual proximal identity at $\mu^{-1}$ (`MixedIntegerNLP.augMultiplier_eq_dualProx_inv`,
`MixedIntegerNLP.augMultiplier_eq_dualProx_inv_of_convex`) are established here; see
`README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2406_12436

open scoped Topology InnerProductSpace Gradient NNReal ENNReal

/-! ### Dual function and Moreau–Yosida dual proximal mapping -/

namespace MixedIntegerNLP

/-- Lagrangian dual function $\varphi(y) = \inf_{x \in \mathcal{X}} \mathcal{L}(x, y)$ taking
values in `EReal`. -/
noncomputable def dualFunc {n m : ℕ} (P : MixedIntegerNLP n m)
    (y : EuclideanSpace ℝ (Fin m)) : EReal :=
  ⨅ x : P.mixedIntSet, (P.lagrangian x.1 y : EReal)

/-- Unapplied functional definition of `dualFunc`. -/
lemma dualFunc_def {n m : ℕ} (P : MixedIntegerNLP n m) :
    P.dualFunc = fun y ↦ ⨅ x : P.mixedIntSet, (P.lagrangian x.1 y : EReal) := by rfl

/-- Pointwise evaluation of `dualFunc`. -/
@[simp, grind =]
lemma dualFunc_apply {n m : ℕ} (P : MixedIntegerNLP n m) (y : EuclideanSpace ℝ (Fin m)) :
    P.dualFunc y = ⨅ x : P.mixedIntSet, (P.lagrangian x.1 y : EReal) := by rfl

/-- Upper bound $\varphi(y) \le \mathcal{L}(x, y)$ for every $x \in \mathcal{X}$. -/
theorem dualFunc_le_lagrangian {n m : ℕ} (P : MixedIntegerNLP n m)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ P.mixedIntSet) (y : EuclideanSpace ℝ (Fin m)) :
    P.dualFunc y ≤ (P.lagrangian x y : EReal) := by
  rw [dualFunc_apply]
  exact iInf_le (fun u : P.mixedIntSet ↦ (P.lagrangian u.1 y : EReal)) ⟨x, hx⟩

/-- Greatest-lower-bound characterization of `P.dualFunc y`. -/
theorem le_dualFunc_iff {n m : ℕ} (P : MixedIntegerNLP n m)
    {c : EReal} {y : EuclideanSpace ℝ (Fin m)} :
    c ≤ P.dualFunc y ↔ ∀ x ∈ P.mixedIntSet, c ≤ (P.lagrangian x y : EReal) := by
  rw [dualFunc_apply, le_iInf_iff, Subtype.forall]

/-- Extended-real convex dual objective minimized over $\mathcal{Y}$: equals $-\varphi(y)$ for
$y \in \mathcal{Y}$ and $+\infty$ (`⊤`) outside $\mathcal{Y}$. -/
noncomputable def negDualFuncOnCone {n m : ℕ} (P : MixedIntegerNLP n m)
    (y : EuclideanSpace ℝ (Fin m)) : EReal :=
  @ite EReal (y ∈ P.dualCone) (Classical.propDecidable _) (-P.dualFunc y) ⊤

/-- Unapplied functional definition of `negDualFuncOnCone`. -/
lemma negDualFuncOnCone_def {n m : ℕ} (P : MixedIntegerNLP n m) :
    P.negDualFuncOnCone = fun y ↦
      @ite EReal (y ∈ P.dualCone) (Classical.propDecidable _) (-P.dualFunc y) ⊤ := by rfl

/-- Pointwise evaluation of `negDualFuncOnCone`. -/
lemma negDualFuncOnCone_apply {n m : ℕ} (P : MixedIntegerNLP n m)
    (y : EuclideanSpace ℝ (Fin m)) :
    P.negDualFuncOnCone y =
      @ite EReal (y ∈ P.dualCone) (Classical.propDecidable _) (-P.dualFunc y) ⊤ := by rfl

/-- Evaluation of `negDualFuncOnCone` inside `P.dualCone`. -/
@[simp, grind =]
lemma negDualFuncOnCone_of_mem {n m : ℕ} (P : MixedIntegerNLP n m)
    {y : EuclideanSpace ℝ (Fin m)} (hy : y ∈ P.dualCone) :
    P.negDualFuncOnCone y = -P.dualFunc y := by
  rw [negDualFuncOnCone_apply]; simp [hy]

/-- Evaluation of `negDualFuncOnCone` outside `P.dualCone`. -/
@[simp, grind =]
lemma negDualFuncOnCone_of_notMem {n m : ℕ} (P : MixedIntegerNLP n m)
    {y : EuclideanSpace ℝ (Fin m)} (hy : y ∉ P.dualCone) :
    P.negDualFuncOnCone y = ⊤ := by
  rw [negDualFuncOnCone_apply]; simp [hy]

/-- Epigraph convexity of `P.negDualFuncOnCone`, reflecting concavity of the dual function
$\varphi$ on `P.dualCone`. -/
theorem convex_epigraph_negDualFuncOnCone {n m : ℕ} (P : MixedIntegerNLP n m) :
    Convex ℝ {p : EuclideanSpace ℝ (Fin m) × ℝ | P.negDualFuncOnCone p.1 ≤ (p.2 : EReal)} := by
  rintro ⟨y₁, r₁⟩ h₁ ⟨y₂, r₂⟩ h₂ a b ha hb hab
  change P.negDualFuncOnCone y₁ ≤ (r₁ : EReal) at h₁
  change P.negDualFuncOnCone y₂ ≤ (r₂ : EReal) at h₂
  change P.negDualFuncOnCone (a • y₁ + b • y₂) ≤ ((a * r₁ + b * r₂ : ℝ) : EReal)
  have hy₁ : y₁ ∈ P.dualCone := by
    by_contra hNot; rw [P.negDualFuncOnCone_of_notMem hNot] at h₁
    exact EReal.coe_ne_top r₁ (top_le_iff.mp h₁)
  have hy₂ : y₂ ∈ P.dualCone := by
    by_contra hNot; rw [P.negDualFuncOnCone_of_notMem hNot] at h₂
    exact EReal.coe_ne_top r₂ (top_le_iff.mp h₂)
  have hyComb : a • y₁ + b • y₂ ∈ P.dualCone := P.convex_dualCone hy₁ hy₂ ha hb hab
  rw [P.negDualFuncOnCone_of_mem hy₁] at h₁
  rw [P.negDualFuncOnCone_of_mem hy₂] at h₂
  rw [P.negDualFuncOnCone_of_mem hyComb]
  have h₁' : ((-r₁ : ℝ) : EReal) ≤ P.dualFunc y₁ := by
    rw [EReal.coe_neg, ← EReal.neg_le_neg_iff, neg_neg]; exact h₁
  have h₂' : ((-r₂ : ℝ) : EReal) ≤ P.dualFunc y₂ := by
    rw [EReal.coe_neg, ← EReal.neg_le_neg_iff, neg_neg]; exact h₂
  have hComb : ((-(a * r₁ + b * r₂) : ℝ) : EReal) ≤ P.dualFunc (a • y₁ + b • y₂) := by
    rw [P.le_dualFunc_iff]
    intro x hx
    have hx₁ : -r₁ ≤ P.lagrangian x y₁ :=
      EReal.coe_le_coe_iff.mp (h₁'.trans (P.dualFunc_le_lagrangian hx y₁))
    have hx₂ : -r₂ ≤ P.lagrangian x y₂ :=
      EReal.coe_le_coe_iff.mp (h₂'.trans (P.dualFunc_le_lagrangian hx y₂))
    rw [EReal.coe_le_coe_iff]
    have hAff : P.lagrangian x (a • y₁ + b • y₂) =
        a * P.lagrangian x y₁ + b * P.lagrangian x y₂ := by
      simp only [P.lagrangian_apply, inner_add_left, real_inner_smul_left]
      calc
        P.obj x + (a * ⟪y₁, P.constr x⟫_ℝ + b * ⟪y₂, P.constr x⟫_ℝ) =
            (a + b) * P.obj x + (a * ⟪y₁, P.constr x⟫_ℝ + b * ⟪y₂, P.constr x⟫_ℝ) := by
          rw [hab, one_mul]
        _ = a * (P.obj x + ⟪y₁, P.constr x⟫_ℝ) + b * (P.obj x + ⟪y₂, P.constr x⟫_ℝ) := by ring
    rw [hAff]; nlinarith
  rw [EReal.coe_neg, ← EReal.neg_le_neg_iff, neg_neg] at hComb
  exact hComb

/-- Dual proximal operator $\mathrm{prox}_{-\nu \varphi}(w)$ defined via `TauCeti.proximalMap` on
`P.negDualFuncOnCone`. -/
noncomputable def dualProx {n m : ℕ} (P : MixedIntegerNLP n m) (ν : ℝ≥0)
    (w : EuclideanSpace ℝ (Fin m)) : EuclideanSpace ℝ (Fin m) :=
  TauCeti.proximalMap P.negDualFuncOnCone ν w

/-- Unapplied functional definition of `dualProx`. -/
lemma dualProx_def {n m : ℕ} (P : MixedIntegerNLP n m) :
    P.dualProx = fun ν w ↦ TauCeti.proximalMap P.negDualFuncOnCone ν w := by rfl

/-- Pointwise evaluation of `dualProx`. -/
@[simp, grind =]
lemma dualProx_apply {n m : ℕ} (P : MixedIntegerNLP n m) (ν : ℝ≥0)
    (w : EuclideanSpace ℝ (Fin m)) :
    P.dualProx ν w = TauCeti.proximalMap P.negDualFuncOnCone ν w := by rfl

private lemma dualProx_eq_of_resolvent_eq_singleton {n m : ℕ} (P : MixedIntegerNLP n m)
    {ν : ℝ≥0} {w yBar : EuclideanSpace ℝ (Fin m)}
    (hRes : TauCeti.moreauYosidaResolvent P.negDualFuncOnCone ν w = {yBar}) :
    P.dualProx ν w = yBar := by
  rw [dualProx_apply]
  have hNe : (TauCeti.moreauYosidaResolvent P.negDualFuncOnCone ν w).Nonempty := by
    rw [hRes]; exact Set.singleton_nonempty yBar
  have hMem := TauCeti.proximalMap_mem_of_nonempty hNe
  rwa [hRes, Set.mem_singleton_iff] at hMem

private lemma lagrangian_augMultiplier_sub_quad_eq {n m : ℕ} (P : MixedIntegerNLP n m)
    (hCone : P.IsConic) (x : EuclideanSpace ℝ (Fin n)) (w : EuclideanSpace ℝ (Fin m))
    {μ : ℝ} (hμ : 0 < μ) :
    P.lagrangian x (P.augMultiplier μ x w) - (μ / 2) * ‖P.augMultiplier μ x w - w‖ ^ 2 =
      P.augLagrangian μ x w := by
  have hEq := Optimization.polarCone_proximal_quad_eq P.constrSet_nonempty P.isClosed_constrSet
    P.convex_constrSet hCone.smul_mem (P.constr x) w hμ
  dsimp only at hEq
  rw [P.lagrangian_apply, P.augMultiplier_apply, P.augSlack_apply, P.augLagrangian_apply]
  linarith

private lemma lagrangian_sub_quad_le_augLagrangian {n m : ℕ} (P : MixedIntegerNLP n m)
    (x : EuclideanSpace ℝ (Fin n)) (w : EuclideanSpace ℝ (Fin m))
    {μ : ℝ} (hμ : 0 < μ) {y : EuclideanSpace ℝ (Fin m)} (hy : y ∈ P.dualCone) :
    P.lagrangian x y - (μ / 2) * ‖y - w‖ ^ 2 ≤
      P.augLagrangian μ x w - (μ / 2) * ‖y - P.augMultiplier μ x w‖ ^ 2 := by
  rw [P.dualCone_def] at hy
  have hLe := Optimization.polarCone_proximal_quad_le P.constrSet_nonempty P.isClosed_constrSet
    P.convex_constrSet (P.constr x) w hμ hy
  dsimp only at hLe
  rw [P.lagrangian_apply, P.augMultiplier_apply, P.augSlack_apply, P.augLagrangian_apply]
  linarith

private lemma hasGradientAt_neg_proxLagrangian_dual {n m : ℕ} (P : MixedIntegerNLP n m)
    (x : EuclideanSpace ℝ (Fin n)) (w y : EuclideanSpace ℝ (Fin m)) (μ : ℝ) :
    HasGradientAt (fun v ↦ -(P.lagrangian x v - (μ / 2) * ‖v - w‖ ^ 2))
      (-P.constr x + μ • (y - w)) y := by
  rw [hasGradientAt_iff_hasFDerivAt, map_add]
  have hNegL := hasGradientAt_iff_hasFDerivAt.mp (P.hasGradientAt_neg_lagrangian_dual x y)
  have hQuad := (((hasFDerivAt_id y).sub_const w).norm_sq).const_mul (μ / 2)
  have hQuadEq : (μ / 2) • ((2 : ℕ) • innerSL ℝ (y - w)) =
      InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin m)) (μ • (y - w)) := by
    ext u
    simp only [smul_apply, InnerProductSpace.toDual_apply_apply, innerSL_apply_apply,
      inner_smul_left, RCLike.conj_to_real, nsmul_eq_mul, Nat.cast_ofNat, smul_eq_mul]
    ring
  have hFn : (fun v ↦ -(P.lagrangian x v - (μ / 2) * ‖v - w‖ ^ 2)) =
      fun v ↦ -P.lagrangian x v + (μ / 2) * ‖v - w‖ ^ 2 := by
    ext v; ring
  rw [hFn]
  exact hNegL.fun_add (hQuadEq ▸ hQuad)

/-! ### Proximal-Lagrangian local saddle points and dual proximal identity -/

/-- If $\bar{x}$ is critical for $\mathcal{L}_\mu(\cdot, w)$ over $\mathcal{X}$ ($\mu > 0$) on a
smooth integer-bounded conic MINLP and $\bar{y} := w + \mu^{-1}(c(\bar{x}) - \bar{s})$ with
$\bar{s} := \mathrm{proj}_{\mathcal{K}}(c(\bar{x}) + \mu w)$, then $\bar{y} \in \mathcal{Y}$,
$\bar{x}$ is critical for $\mathcal{L}(\cdot, \bar{y})$ over $\mathcal{X}$, $(\bar{x}, \bar{y})$ is
a local saddle point of $h(x, y) := \mathcal{L}(x, y) - \frac{\mu}{2}\|y - w\|^2$ over
$\mathcal{X} \times \mathcal{Y}$, and $\bar{y}$ is the unique strong quadratic maximizer of
$h(\bar{x}, \cdot)$ on $\mathcal{Y}$ with optimal value $\mathcal{L}_\mu(\bar{x}, w)$. -/
theorem proxPoint_localSaddle_and_primalCritical {n m : ℕ} (P : MixedIntegerNLP n m)
    (hCone : P.IsConic) (hSmooth : P.IsSmooth) (hInt : P.IsIntegerBounded)
    (N : PLNorm n P.intVars) (M : PLNorm m ∅) (w : EuclideanSpace ℝ (Fin m))
    {μ : ℝ} (hμ : 0 < μ) {xBar : EuclideanSpace ℝ (Fin n)}
    (hCrit : IsCriticalPoint N (fun x ↦ P.augLagrangian μ x w) P.mixedIntSet xBar) :
    let yBar := P.augMultiplier μ xBar w
    yBar ∈ P.dualCone ∧
      IsCriticalPoint N (fun x ↦ P.lagrangian x yBar) P.mixedIntSet xBar ∧
      IsLocalSaddlePoint N M (fun x y ↦ P.lagrangian x y - (μ / 2) * ‖y - w‖ ^ 2)
        P.mixedIntSet P.dualCone xBar yBar ∧
      (∀ y ∈ P.dualCone,
        P.lagrangian xBar y - (μ / 2) * ‖y - w‖ ^ 2 ≤
          P.lagrangian xBar yBar - (μ / 2) * ‖yBar - w‖ ^ 2 - (μ / 2) * ‖y - yBar‖ ^ 2) ∧
      P.lagrangian xBar yBar - (μ / 2) * ‖yBar - w‖ ^ 2 = P.augLagrangian μ xBar w := by
  intro yBar
  have hyBarMem : yBar ∈ P.dualCone := by
    rw [P.dualCone_def]; dsimp [yBar]
    rw [P.augMultiplier_apply, P.augSlack_apply]
    exact Optimization.polarCone_proximal_maximizer_mem P.constrSet_nonempty P.isClosed_constrSet
      P.convex_constrSet hCone.smul_mem (P.constr xBar) w hμ
  have hComp : ∀ Δ > 0, IsCompact (P.mixedIntSet ∩ plBall N xBar Δ) :=
    fun Δ _ ↦ P.isCompact_mixedIntSet_inter_plBall hInt N xBar Δ
  obtain ⟨hxBar, Δ, hΔ, hPsiAL⟩ :=
    (isCriticalPoint_iff_eq_zero N (fun x ↦ P.augLagrangian μ x w) hComp).mp hCrit
  have hPsiL : psiMeas N (fun x ↦ P.lagrangian x yBar) P.mixedIntSet xBar Δ = 0 := by
    rw [← psiMeas_congr_gradient N P.mixedIntSet Δ
      (P.gradient_augLagrangian_primal_eq_lagrangian hSmooth hμ xBar w)]
    exact hPsiAL
  have hCritL : IsCriticalPoint N (fun x ↦ P.lagrangian x yBar) P.mixedIntSet xBar :=
    (isCriticalPoint_iff N _ P.mixedIntSet xBar).mpr ⟨hxBar, Δ, hΔ, hPsiL.le⟩
  have hGradPrimalH :
      ∇ (fun x ↦ P.lagrangian x yBar - (μ / 2) * ‖yBar - w‖ ^ 2) xBar =
        ∇ (fun x ↦ P.lagrangian x yBar) xBar := by
    have hHasGrad : HasGradientAt
        (fun x ↦ P.lagrangian x yBar - (μ / 2) * ‖yBar - w‖ ^ 2)
        (∇ P.obj xBar + (fderiv ℝ P.constr xBar).adjoint yBar) xBar := by
      rw [hasGradientAt_iff_hasFDerivAt]
      exact (hasGradientAt_iff_hasFDerivAt.mp
        (P.hasGradientAt_lagrangian_primal hSmooth xBar yBar)).sub_const _
    rw [hHasGrad.gradient, P.gradient_lagrangian_primal hSmooth xBar yBar]
  have hPsiPrimalH :
      psiMeas N (fun x ↦ P.lagrangian x yBar - (μ / 2) * ‖yBar - w‖ ^ 2)
        P.mixedIntSet xBar Δ = 0 := by
    rw [psiMeas_congr_gradient N P.mixedIntSet Δ hGradPrimalH]; exact hPsiL
  have hGradDualH :
      ∇ (fun y ↦ -(P.lagrangian xBar y - (μ / 2) * ‖y - w‖ ^ 2)) yBar =
        -P.augSlack μ xBar w := by
    rw [(P.hasGradientAt_neg_proxLagrangian_dual xBar w yBar μ).gradient]
    have hSub : yBar - w = μ⁻¹ • (P.constr xBar - P.augSlack μ xBar w) := by
      dsimp [yBar]; rw [P.augMultiplier_apply, add_sub_cancel_left]
    rw [hSub, smul_smul, mul_inv_cancel₀ hμ.ne', one_smul]; abel
  have hsBarNC : P.augSlack μ xBar w ∈ Optimization.normalCone P.dualCone yBar := by
    rw [P.dualCone_def]
    exact (Optimization.mem_normalCone_polarCone_iff P.constrSet_nonempty P.isClosed_constrSet
      P.convex_constrSet hCone.smul_mem).mpr (P.augMultiplier_mem_normalCone hμ xBar w)
  have hPsiDualH :
      psiMeas M (fun y ↦ -(P.lagrangian xBar y - (μ / 2) * ‖y - w‖ ^ 2))
        P.dualCone yBar Δ = 0 :=
    ((dual_psiMeas_eq_zero_iff_mem_normalCone M
      (fun y ↦ -(P.lagrangian xBar y - (μ / 2) * ‖y - w‖ ^ 2))
      P.isClosed_dualCone P.convex_dualCone hyBarMem hGradDualH hΔ).2).mpr hsBarNC
  have hSaddle : IsLocalSaddlePoint N M
      (fun x y ↦ P.lagrangian x y - (μ / 2) * ‖y - w‖ ^ 2)
      P.mixedIntSet P.dualCone xBar yBar :=
    (isLocalSaddlePoint_iff N M _ P.mixedIntSet P.dualCone xBar yBar).mpr
      ⟨hxBar, hyBarMem, Δ, hΔ, hPsiPrimalH, hPsiDualH⟩
  have hValEq :
      P.lagrangian xBar yBar - (μ / 2) * ‖yBar - w‖ ^ 2 = P.augLagrangian μ xBar w :=
    P.lagrangian_augMultiplier_sub_quad_eq hCone xBar w hμ
  refine ⟨hyBarMem, hCritL, hSaddle, fun y hy ↦ ?_, hValEq⟩
  rw [hValEq]; exact P.lagrangian_sub_quad_le_augLagrangian xBar w hμ hy

/-- On a conic MINLP with $\mu > 0$, if $\bar{x} \in \mathcal{X}$ globally minimizes
$\mathcal{L}(\cdot, \bar{y})$ over $\mathcal{X}$ for $\bar{y} := y_\mu(\bar{x}, w)$, then $\bar{x}$
globally minimizes $\mathcal{L}_\mu(\cdot, w)$ over $\mathcal{X}$, the Moreau–Yosida resolvent of
`P.negDualFuncOnCone` at step size $\mu^{-1}$ is the singleton $\{\bar{y}\}$, and
$\bar{y} = \mathrm{prox}_{-\mu^{-1} \varphi}(w)$. -/
theorem augMultiplier_eq_dualProx_inv {n m : ℕ} (P : MixedIntegerNLP n m) (hCone : P.IsConic)
    (w : EuclideanSpace ℝ (Fin m)) {μ : ℝ} (hμ : 0 < μ)
    {xBar : EuclideanSpace ℝ (Fin n)} (hxBar : xBar ∈ P.mixedIntSet)
    (hMin : ∀ x ∈ P.mixedIntSet,
      P.lagrangian xBar (P.augMultiplier μ xBar w) ≤
        P.lagrangian x (P.augMultiplier μ xBar w)) :
    let yBar := P.augMultiplier μ xBar w
    (∀ x ∈ P.mixedIntSet, P.augLagrangian μ xBar w ≤ P.augLagrangian μ x w) ∧
      TauCeti.moreauYosidaResolvent P.negDualFuncOnCone ⟨μ⁻¹, inv_nonneg.mpr hμ.le⟩ w = {yBar} ∧
      yBar = P.dualProx ⟨μ⁻¹, inv_nonneg.mpr hμ.le⟩ w := by
  intro yBar
  have hyBarMem : yBar ∈ P.dualCone := by
    rw [P.dualCone_def]; dsimp [yBar]
    rw [P.augMultiplier_apply, P.augSlack_apply]
    exact Optimization.polarCone_proximal_maximizer_mem P.constrSet_nonempty P.isClosed_constrSet
      P.convex_constrSet hCone.smul_mem (P.constr xBar) w hμ
  have hValEq : P.lagrangian xBar yBar - (μ / 2) * ‖yBar - w‖ ^ 2 = P.augLagrangian μ xBar w :=
    P.lagrangian_augMultiplier_sub_quad_eq hCone xBar w hμ
  have hALMin : ∀ x ∈ P.mixedIntSet, P.augLagrangian μ xBar w ≤ P.augLagrangian μ x w := by
    intro x hx
    have hL := hMin x hx
    have hUpper := P.lagrangian_sub_quad_le_augLagrangian x w hμ hyBarMem
    have hGapNonneg : 0 ≤ (μ / 2) * ‖yBar - P.augMultiplier μ x w‖ ^ 2 :=
      mul_nonneg (by positivity) (sq_nonneg _)
    linarith
  let τ : ℝ≥0 := ⟨μ⁻¹, inv_nonneg.mpr hμ.le⟩
  have hτPos : 0 < τ := Subtype.mk_lt_mk.mpr (inv_pos.mpr hμ)
  have hPenEq : ∀ u : EuclideanSpace ℝ (Fin m),
      ((edist w u ^ 2 / (2 * τ) : ℝ≥0∞) : EReal) = (((μ / 2) * ‖u - w‖ ^ 2 : ℝ) : EReal) := by
    intro u
    rw [TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div hτPos w u, dist_eq_norm, norm_sub_rev]
    congr 1
    change ‖u - w‖ ^ 2 / (2 * μ⁻¹) = (μ / 2) * ‖u - w‖ ^ 2
    field_simp [hμ.ne']
  have hDualAtYBar : P.dualFunc yBar = (P.lagrangian xBar yBar : EReal) :=
    le_antisymm (P.dualFunc_le_lagrangian hxBar yBar)
      (P.le_dualFunc_iff.mpr fun x hx ↦ EReal.coe_le_coe_iff.mpr (hMin x hx))
  let r₀ : ℝ := -(P.lagrangian xBar yBar - (μ / 2) * ‖yBar - w‖ ^ 2)
  have hObjYBar :
      P.negDualFuncOnCone yBar + ((edist w yBar ^ 2 / (2 * τ) : ℝ≥0∞) : EReal) =
        (r₀ : EReal) := by
    rw [P.negDualFuncOnCone_of_mem hyBarMem, hDualAtYBar, hPenEq yBar, ← EReal.coe_neg,
      ← EReal.coe_add]
    congr 1; dsimp [r₀]; ring
  have hStrongGrowth : ∀ u : EuclideanSpace ℝ (Fin m),
      ((r₀ + (μ / 2) * ‖u - yBar‖ ^ 2 : ℝ) : EReal) ≤
        P.negDualFuncOnCone u + ((edist w u ^ 2 / (2 * τ) : ℝ≥0∞) : EReal) := by
    intro u
    by_cases hu : u ∈ P.dualCone
    · rw [P.negDualFuncOnCone_of_mem hu, hPenEq u]
      have hNegDualGe : ((-P.lagrangian xBar u : ℝ) : EReal) ≤ -P.dualFunc u := by
        rw [EReal.coe_neg, EReal.neg_le_neg_iff]
        exact P.dualFunc_le_lagrangian hxBar u
      have hQuad := P.lagrangian_sub_quad_le_augLagrangian xBar w hμ hu
      have hRealLe : r₀ + (μ / 2) * ‖u - yBar‖ ^ 2 ≤
          -P.lagrangian xBar u + (μ / 2) * ‖u - w‖ ^ 2 := by
        dsimp [r₀]; linarith
      exact (EReal.coe_le_coe_iff.mpr hRealLe).trans
        (by rw [EReal.coe_add]; exact add_le_add_left hNegDualGe _)
    · rw [P.negDualFuncOnCone_of_notMem hu, hPenEq u, EReal.top_add_coe]
      exact le_top
  have hRes : TauCeti.moreauYosidaResolvent P.negDualFuncOnCone τ w = {yBar} := by
    ext z
    rw [TauCeti.mem_moreauYosidaResolvent_iff, Set.mem_singleton_iff]
    refine ⟨fun ⟨_, hMinZ⟩ ↦ ?_, fun hzEq ↦ ?_⟩
    · have hLe := (hStrongGrowth z).trans (hMinZ yBar (edist_ne_top w yBar))
      rw [hObjYBar, EReal.coe_le_coe_iff] at hLe
      have hNormSqNonpos : ‖z - yBar‖ ^ 2 ≤ 0 := by
        have hMulNonpos : (μ / 2) * ‖z - yBar‖ ^ 2 ≤ 0 := by linarith
        exact nonpos_of_mul_nonpos_right hMulNonpos (by positivity)
      exact sub_eq_zero.mp
        (norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hNormSqNonpos (sq_nonneg _))))
    · subst hzEq
      refine ⟨edist_ne_top w yBar, fun u _ ↦ ?_⟩
      rw [hObjYBar]
      have hNonneg : r₀ ≤ r₀ + (μ / 2) * ‖u - yBar‖ ^ 2 := by
        have : 0 ≤ (μ / 2) * ‖u - yBar‖ ^ 2 := mul_nonneg (by positivity) (sq_nonneg _)
        linarith
      exact (EReal.coe_le_coe_iff.mpr hNonneg).trans (hStrongGrowth u)
  exact ⟨hALMin, hRes, (P.dualProx_eq_of_resolvent_eq_singleton hRes).symm⟩

private lemma convexOn_inner_gradient_le_sub {n : ℕ} {S : Set (EuclideanSpace ℝ (Fin n))}
    {φ : EuclideanSpace ℝ (Fin n) → ℝ} (hConv : ConvexOn ℝ S φ)
    {x₀ x g : EuclideanSpace ℝ (Fin n)} (hx₀ : x₀ ∈ S) (hx : x ∈ S)
    (hGrad : HasGradientAt φ g x₀) :
    ⟪g, x - x₀⟫_ℝ ≤ φ x - φ x₀ := by
  have hFDeriv : HasFDerivAt φ (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) g)
      (x₀ + (0 : ℝ) • (x - x₀)) := by
    simpa using hasGradientAt_iff_hasFDerivAt.mp hGrad
  have hLine : HasDerivAt (fun t : ℝ ↦ x₀ + t • (x - x₀)) (x - x₀) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (x - x₀)).const_add x₀
  have hComp := hFDeriv.comp_hasDerivAt 0 hLine
  have hEv : ∀ᶠ t : ℝ in 𝓝[>] 0,
      t⁻¹ * (φ (x₀ + t • (x - x₀)) - φ x₀) ≤ φ x - φ x₀ := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
    have hCombEq : (1 - t) • x₀ + t • x = x₀ + t • (x - x₀) := by module
    have hIneq := hConv.2 hx₀ hx (sub_nonneg.mpr ht.2.le) ht.1.le (sub_add_cancel 1 t)
    rw [hCombEq, smul_eq_mul, smul_eq_mul] at hIneq
    rw [inv_mul_le_iff₀ ht.1]
    linarith
  have hLim : Filter.Tendsto (fun t : ℝ ↦ t⁻¹ * (φ (x₀ + t • (x - x₀)) - φ x₀))
      (𝓝[>] 0) (𝓝 ⟪g, x - x₀⟫_ℝ) := by
    simpa using hComp.tendsto_slope_zero_right
  exact le_of_tendsto hLim hEv

/-- On a smooth purely continuous conic program (`P.intVars = ∅`) where `P.obj` is convex on
`P.polySet` and $x \mapsto \langle y, c(x) \rangle$ is convex on `P.polySet` for every
$y \in \mathcal{Y}$, any critical point $\bar{x}$ of $\mathcal{L}_\mu(\cdot, w)$ ($\mu > 0$)
globally minimizes both $\mathcal{L}(\cdot, \bar{y})$ and $\mathcal{L}_\mu(\cdot, w)$ over
$\mathcal{X}$, and satisfies $\bar{y} = \mathrm{prox}_{-\mu^{-1}\varphi}(w)$. -/
theorem augMultiplier_eq_dualProx_inv_of_convex {n m : ℕ} (P : MixedIntegerNLP n m)
    (hIntEmpty : P.intVars = ∅) (hCone : P.IsConic) (hSmooth : P.IsSmooth)
    (hConvObj : ConvexOn ℝ P.polySet P.obj)
    (hConvConstr : ∀ y ∈ P.dualCone, ConvexOn ℝ P.polySet (fun x ↦ ⟪y, P.constr x⟫_ℝ))
    (N : PLNorm n P.intVars) (w : EuclideanSpace ℝ (Fin m)) {μ : ℝ} (hμ : 0 < μ)
    {xBar : EuclideanSpace ℝ (Fin n)}
    (hCrit : IsCriticalPoint N (fun x ↦ P.augLagrangian μ x w) P.mixedIntSet xBar) :
    let yBar := P.augMultiplier μ xBar w
    (∀ x ∈ P.mixedIntSet, P.lagrangian xBar yBar ≤ P.lagrangian x yBar) ∧
      (∀ x ∈ P.mixedIntSet, P.augLagrangian μ xBar w ≤ P.augLagrangian μ x w) ∧
      yBar = P.dualProx ⟨μ⁻¹, inv_nonneg.mpr hμ.le⟩ w := by
  intro yBar
  have hIntBdd : P.IsIntegerBounded := by simp [hIntEmpty]
  have hMixEq : P.mixedIntSet = P.polySet := by
    ext x; simp [P.mem_mixedIntSet_iff, hIntEmpty]
  obtain ⟨hyBarMem, hCritL, _, _, _⟩ :=
    P.proxPoint_localSaddle_and_primalCritical hCone hSmooth hIntBdd N (plNormSup m ∅) w hμ hCrit
  have hComp : ∀ Δ > 0, IsCompact (P.mixedIntSet ∩ plBall N xBar Δ) :=
    fun Δ _ ↦ P.isCompact_mixedIntSet_inter_plBall hIntBdd N xBar Δ
  obtain ⟨hxBar, Δ, hΔ, hPsiZero⟩ :=
    (isCriticalPoint_iff_eq_zero N (fun x ↦ P.lagrangian x yBar) hComp).mp hCritL
  rw [hMixEq] at hPsiZero hxBar
  have hAllInnerLe : ∀ x ∈ P.polySet,
      ⟪∇ (fun u ↦ P.lagrangian u yBar) xBar, xBar - x⟫_ℝ ≤ 0 :=
    ((psiMeas_eq_zero_iff_forall_inner_le_of_eq_empty hIntEmpty N
      (fun u ↦ P.lagrangian u yBar) P.isClosed_polySet P.convex_polySet hxBar hΔ).2).mp hPsiZero
  have hConvL : ConvexOn ℝ P.polySet (fun u ↦ P.lagrangian u yBar) := by
    rw [P.lagrangian_def]; exact hConvObj.add (hConvConstr yBar hyBarMem)
  have hMinL : ∀ x ∈ P.mixedIntSet, P.lagrangian xBar yBar ≤ P.lagrangian x yBar := by
    intro x hx
    have hxPoly : x ∈ P.polySet := hMixEq ▸ hx
    have hHasGrad := P.hasGradientAt_lagrangian_primal hSmooth xBar yBar
    have hSub := convexOn_inner_gradient_le_sub hConvL hxBar hxPoly hHasGrad
    have hVI := hAllInnerLe x hxPoly
    rw [hHasGrad.gradient, show xBar - x = -(x - xBar) by abel, inner_neg_right] at hVI
    linarith
  have hxBarMix : xBar ∈ P.mixedIntSet := hMixEq.symm ▸ hxBar
  obtain ⟨hALMin, _, hProxEq⟩ := P.augMultiplier_eq_dualProx_inv hCone w hμ hxBarMix hMinL
  exact ⟨hMinL, hALMin, hProxEq⟩

end MixedIntegerNLP

/-! ### Counterexamples for step-size scaling and nonconvex duality gaps -/

private lemma inner_fin1 (u v : EuclideanSpace ℝ (Fin 1)) : ⟪u, v⟫_ℝ = u 0 * v 0 := by
  simp [PiLp.inner_apply]; ring

private lemma norm_sq_fin1 (u : EuclideanSpace ℝ (Fin 1)) : ‖u‖ ^ 2 = (u 0) ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_one, Real.norm_eq_abs, sq_abs]

private lemma metricProj_singleton_zero {m : ℕ} (z : EuclideanSpace ℝ (Fin m)) :
    Optimization.metricProj ({0} : Set (EuclideanSpace ℝ (Fin m))) z = 0 := by
  symm
  rw [Optimization.eq_metricProj_iff (Set.singleton_nonempty 0) isClosed_singleton
    (convex_singleton 0)]
  exact ⟨Set.mem_singleton 0, fun y hy ↦ by rw [Set.mem_singleton_iff.mp hy, sub_self,
    inner_zero_right]⟩

private lemma contDiff_coord0_fin1 : ContDiff ℝ 1 (fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0) := by
  let e₀ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1]
  have hEq : (fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0) = innerSL ℝ e₀ := by
    ext x; simp [e₀, inner_fin1]
  rw [hEq]; exact (innerSL ℝ e₀).contDiff

private lemma hasFDerivAt_coord0_fin1 (x : EuclideanSpace ℝ (Fin 1)) :
    HasFDerivAt (fun u : EuclideanSpace ℝ (Fin 1) ↦ u 0)
      (innerSL ℝ (WithLp.toLp 2 ![(1 : ℝ)] : EuclideanSpace ℝ (Fin 1))) x := by
  let e₀ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![(1 : ℝ)]
  have hEq : (fun u : EuclideanSpace ℝ (Fin 1) ↦ u 0) = innerSL ℝ e₀ := by
    ext u; simp [e₀, inner_fin1]
  rw [hEq]; exact (innerSL ℝ e₀).hasFDerivAt

private lemma hasFDerivAt_zero_of_forall {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} {L : E →L[ℝ] ℝ} {x : E} (h : HasFDerivAt f L x) (h0 : ∀ u, L u = 0) :
    HasFDerivAt f (0 : E →L[ℝ] ℝ) x := by
  have hL : L = 0 := by ext u; exact h0 u
  exact hL ▸ h

/-- Step-size counterexample on the strongly convex continuous equality-constrained problem
$\min_{x \in \mathbb{R}} \frac{1}{2} x^2$ subject to $x = 0$ with $w = 1$ and $\mu = 2$: the
unique global minimizer and critical point $\bar{x} = -\frac{2}{3}$ of $\mathcal{L}_2(\cdot, 1)$
yields $\bar{y} = \frac{2}{3} = \mathrm{prox}_{-\frac{1}{2} \varphi}(1)$, whereas
$\mathrm{prox}_{-2 \varphi}(1) = \frac{1}{3} \neq \bar{y}$. -/
theorem thm_proxPointMethod_counterexample_stepSize :
    let P : MixedIntegerNLP 1 1 :=
      { obj := fun x ↦ (1 / 2 : ℝ) * (x 0) ^ 2
        constr := fun x ↦ x
        polySet := Set.univ
        intVars := ∅
        constrSet := {0}
        isConvexPolyhedron_polySet := TauCeti.isConvexPolyhedron_univ
        mixedIntSet_nonempty := ⟨0, Set.mem_univ 0, by simp⟩
        constrSet_nonempty := Set.singleton_nonempty 0
        isClosed_constrSet := isClosed_singleton
        convex_constrSet := convex_singleton 0 }
    let w : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![(1 : ℝ)]
    let xBar : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![-2 / 3]
    P.IsStandardMINLP ∧
      P.IsConic ∧
      IsCriticalPoint (plNormSup 1 ∅) (fun x ↦ P.augLagrangian 2 x w) P.mixedIntSet xBar ∧
      (∀ x ∈ P.mixedIntSet, P.augLagrangian 2 xBar w ≤ P.augLagrangian 2 x w) ∧
      P.augMultiplier 2 xBar w = P.dualProx ⟨(2 : ℝ)⁻¹, by positivity⟩ w ∧
      P.augMultiplier 2 xBar w ≠ P.dualProx 2 w := by
  intro P w xBar
  have hWellPosed : P.IsWellPosed := by
    rw [P.isWellPosed_iff]
    refine ⟨⟨0, P.mem_feasibleSet_iff.mpr (P.isFeasible_iff.mpr
      ⟨P.mem_mixedIntSet_iff.mpr ⟨Set.mem_univ 0, by simp [P]⟩, rfl⟩)⟩, ⟨0, ?_⟩⟩
    rintro _ ⟨x, _, rfl⟩
    change (0 : ℝ) ≤ (1 / 2 : ℝ) * (x 0) ^ 2; positivity
  have hSmooth : P.IsSmooth :=
    P.isSmooth_iff.mpr ⟨contDiff_const.mul (contDiff_coord0_fin1.pow 2), contDiff_id⟩
  have hIntBdd : P.IsIntegerBounded := by simp [P]
  have hStd : P.IsStandardMINLP := P.isStandardMINLP_iff.mpr ⟨hWellPosed, hSmooth, hIntBdd⟩
  have hCone : P.IsConic := by
    rw [P.isConic_iff]; rintro c _ u (rfl : u = 0); simp [P]
  have hyBar : P.augMultiplier 2 xBar w = WithLp.toLp 2 ![2 / 3] := by
    rw [P.augMultiplier_apply, P.augSlack_apply, show P.constrSet = {0} from rfl,
      metricProj_singleton_zero]
    ext i; fin_cases i; simp [P, w, xBar]; norm_num
  have hALFormula : ∀ x : EuclideanSpace ℝ (Fin 1),
      P.augLagrangian 2 x w = (3 / 4 : ℝ) * (x 0 + 2 / 3) ^ 2 - 1 / 3 := by
    intro x
    rw [P.augLagrangian_apply, show P.constrSet = {0} from rfl, Metric.infDist_singleton,
      dist_zero_right, norm_sq_fin1, norm_sq_fin1]
    change (1 / 2 : ℝ) * (x 0) ^ 2 + (1 / (2 * 2) : ℝ) * (x 0 + 2 * 1) ^ 2 -
      (2 / 2 : ℝ) * (1 : ℝ) ^ 2 = (3 / 4 : ℝ) * (x 0 + 2 / 3) ^ 2 - 1 / 3
    ring
  have hALMin : ∀ x ∈ P.mixedIntSet, P.augLagrangian 2 xBar w ≤ P.augLagrangian 2 x w := by
    intro x _
    rw [hALFormula xBar, hALFormula x, show xBar 0 = -2 / 3 from rfl]
    linarith [sq_nonneg (x 0 + 2 / 3)]
  have hxBarMix : xBar ∈ P.mixedIntSet :=
    P.mem_mixedIntSet_iff.mpr ⟨Set.mem_univ xBar, by simp [P]⟩
  have hGradALZero : ∇ (fun x ↦ P.augLagrangian 2 x w) xBar = 0 := by
    have hHasGradAL : HasGradientAt (fun x ↦ P.augLagrangian 2 x w) 0 xBar := by
      rw [hasGradientAt_iff_hasFDerivAt, map_zero]
      have hAff := (hasFDerivAt_coord0_fin1 xBar).add_const (2 / 3 : ℝ)
      have hPow := ((hAff.pow 2).const_mul (3 / 4 : ℝ)).sub_const (1 / 3 : ℝ)
      have hPowZero := hasFDerivAt_zero_of_forall hPow fun u ↦ by
        simp only [smul_apply, innerSL_apply_apply, inner_fin1, nsmul_eq_mul, smul_eq_mul,
          show xBar 0 = -2 / 3 from rfl]
        norm_num
      exact (funext hALFormula) ▸ hPowZero
    exact hHasGradAL.gradient
  have hCrit : IsCriticalPoint (plNormSup 1 ∅) (fun x ↦ P.augLagrangian 2 x w)
      P.mixedIntSet xBar := by
    rw [isCriticalPoint_iff]; refine ⟨hxBarMix, 1, zero_lt_one, ?_⟩
    have hComp := P.isCompact_mixedIntSet_inter_plBall hIntBdd (plNormSup 1 ∅) xBar 1
    rw [psiMeas_le_iff (plNormSup 1 ∅) _ hComp hxBarMix zero_le_one]
    intro u _; rw [hGradALZero, inner_zero_left]
  have hMinL : ∀ x ∈ P.mixedIntSet,
      P.lagrangian xBar (P.augMultiplier 2 xBar w) ≤
        P.lagrangian x (P.augMultiplier 2 xBar w) := by
    intro x _
    rw [P.lagrangian_apply, P.lagrangian_apply, hyBar, inner_fin1, inner_fin1]
    change (1 / 2 : ℝ) * (-2 / 3) ^ 2 + (2 / 3 : ℝ) * (-2 / 3) ≤
      (1 / 2 : ℝ) * (x 0) ^ 2 + (2 / 3 : ℝ) * x 0
    nlinarith [sq_nonneg (x 0 + 2 / 3)]
  have hProxHalf : P.augMultiplier 2 xBar w = P.dualProx ⟨(2 : ℝ)⁻¹, by positivity⟩ w :=
    (P.augMultiplier_eq_dualProx_inv hCone w two_pos hxBarMix hMinL).2.2
  have hNegDualEq : P.negDualFuncOnCone =
      fun y : EuclideanSpace ℝ (Fin 1) ↦ ((‖y‖ ^ 2 / 2 : ℝ) : EReal) := by
    ext y
    have hyDual : y ∈ P.dualCone := by simp [P]
    rw [P.negDualFuncOnCone_of_mem hyDual]
    have hDualVal : P.dualFunc y = ((-(‖y‖ ^ 2 / 2) : ℝ) : EReal) := by
      refine le_antisymm ?_ ?_
      · have hNegYMem : -y ∈ P.mixedIntSet :=
          P.mem_mixedIntSet_iff.mpr ⟨Set.mem_univ (-y), by simp [P]⟩
        refine (P.dualFunc_le_lagrangian hNegYMem y).trans ?_
        rw [EReal.coe_le_coe_iff, P.lagrangian_apply, inner_fin1, norm_sq_fin1]
        change (1 / 2 : ℝ) * (-y 0) ^ 2 + y 0 * (-y 0) ≤ -((y 0) ^ 2 / 2); linarith
      · rw [P.le_dualFunc_iff]; intro x _
        rw [EReal.coe_le_coe_iff, P.lagrangian_apply, inner_fin1, norm_sq_fin1]
        change -((y 0) ^ 2 / 2) ≤ (1 / 2 : ℝ) * (x 0) ^ 2 + y 0 * x 0
        nlinarith [sq_nonneg (x 0 + y 0)]
    rw [hDualVal, ← EReal.coe_neg, neg_neg]
  have hProxTwo : P.dualProx 2 w = WithLp.toLp 2 ![1 / 3] := by
    rw [P.dualProx_apply, hNegDualEq, TauCeti.proximalMap_half_norm_sq]
    ext i; fin_cases i; simp [w]; norm_num
  have hNe : P.augMultiplier 2 xBar w ≠ P.dualProx 2 w := by
    rw [hyBar, hProxTwo]; intro hEq
    have h0 := congr_arg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) hEq
    norm_num at h0
  exact ⟨hStd, hCone, hCrit, hALMin, hProxHalf, hNe⟩

/-- Nonconvex / mixed-integer duality-gap counterexample on $\min_{x \in [-1, 1] \cap \mathbb{Z}}
\frac{1}{4}(x^2 - 1)^2 - \frac{1}{2} x^2$ subject to $x = 0$ at $w = 0$ and $\mu = \mu^{-1} = 1$:
$\bar{x} = 1$ is both a critical point and a global minimizer of $\mathcal{L}_1(\cdot, 0)$ over
$\mathcal{X} = \{-1, 0, 1\}$, yet $\bar{y} = y_1(\bar{x}, 0) = 1$ while
$\mathrm{prox}_{-\varphi}(0) = 0 \neq \bar{y}$. -/
theorem thm_proxPointMethod_counterexample_nonconvexGap :
    let P : MixedIntegerNLP 1 1 :=
      { obj := fun x ↦ (1 / 4 : ℝ) * ((x 0) ^ 2 - 1) ^ 2 - (1 / 2 : ℝ) * (x 0) ^ 2
        constr := fun x ↦ x
        polySet := {x | -1 ≤ x 0 ∧ x 0 ≤ 1}
        intVars := Set.univ
        constrSet := {0}
        isConvexPolyhedron_polySet := by
          let e₀ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![(1 : ℝ)]
          let proj0 : EuclideanSpace ℝ (Fin 1) →ᴬ[ℝ] ℝ := (innerSL ℝ e₀).toContinuousAffineMap
          let c1 : EuclideanSpace ℝ (Fin 1) →ᴬ[ℝ] ℝ := ContinuousAffineMap.const ℝ _ 1
          have hSetEq : {x : EuclideanSpace ℝ (Fin 1) | -1 ≤ x 0 ∧ x 0 ≤ 1} =
              {x | (-proj0 - c1) x ≤ 0} ∩ {x | (proj0 - c1) x ≤ 0} := by
            ext x
            have hEval1 : (-proj0 - c1) x = -x 0 - 1 := by
              change -(innerSL ℝ e₀ x) - 1 = -x 0 - 1; simp [e₀, PiLp.inner_apply]
            have hEval2 : (proj0 - c1) x = x 0 - 1 := by
              change innerSL ℝ e₀ x - 1 = x 0 - 1; simp [e₀, PiLp.inner_apply]
            simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, hEval1, hEval2]
            constructor <;> intro h <;> constructor <;> linarith
          rw [hSetEq]
          exact (TauCeti.isConvexPolyhedron_setOf_le (-proj0 - c1)).inter
            (TauCeti.isConvexPolyhedron_setOf_le (proj0 - c1))
        mixedIntSet_nonempty := ⟨0, ⟨by norm_num, by norm_num⟩, by simp⟩
        constrSet_nonempty := Set.singleton_nonempty 0
        isClosed_constrSet := isClosed_singleton
        convex_constrSet := convex_singleton 0 }
    let xBar : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![(1 : ℝ)]
    P.IsStandardMINLP ∧
      P.IsConic ∧
      IsCriticalPoint (plNormSup 1 Set.univ) (fun x ↦ P.augLagrangian 1 x 0) P.mixedIntSet xBar ∧
      (∀ x ∈ P.mixedIntSet, P.augLagrangian 1 xBar 0 ≤ P.augLagrangian 1 x 0) ∧
      P.augMultiplier 1 xBar 0 ≠ P.dualProx 1 0 := by
  intro P xBar
  have hZeroFeas : P.IsFeasible 0 :=
    P.isFeasible_iff.mpr
      ⟨P.mem_mixedIntSet_iff.mpr ⟨⟨by norm_num, by norm_num⟩, by simp [P]⟩, rfl⟩
  have hWellPosed : P.IsWellPosed := by
    rw [P.isWellPosed_iff]
    refine ⟨⟨0, P.mem_feasibleSet_iff.mpr hZeroFeas⟩, ⟨-1, ?_⟩⟩
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨⟨hLo, hHi⟩, _⟩ :=
      P.mem_mixedIntSet_iff.mp (P.isFeasible_iff.mp (P.mem_feasibleSet_iff.mp hx)).1
    change (-1 : ℝ) ≤ (1 / 4 : ℝ) * ((x 0) ^ 2 - 1) ^ 2 - (1 / 2 : ℝ) * (x 0) ^ 2
    have hSq : (x 0) ^ 2 ≤ 1 := by nlinarith
    linarith [sq_nonneg ((x 0) ^ 2 - 1)]
  have hSmooth : P.IsSmooth := P.isSmooth_iff.mpr
    ⟨(contDiff_const.mul (((contDiff_coord0_fin1.pow 2).sub contDiff_const).pow 2)).sub
      (contDiff_const.mul (contDiff_coord0_fin1.pow 2)), contDiff_id⟩
  have hIntBdd : P.IsIntegerBounded := by
    rw [P.isIntegerBounded_iff]; intro i _; fin_cases i
    refine ⟨⟨-1, ?_⟩, ⟨1, ?_⟩⟩
    · rintro a ⟨x, hx, hxEq⟩
      exact_mod_cast (hxEq ▸ (P.mem_mixedIntSet_iff.mp hx).1.1 : (-1 : ℝ) ≤ (a : ℝ))
    · rintro a ⟨x, hx, hxEq⟩
      exact_mod_cast (hxEq ▸ (P.mem_mixedIntSet_iff.mp hx).1.2 : (a : ℝ) ≤ (1 : ℝ))
  have hStd : P.IsStandardMINLP := P.isStandardMINLP_iff.mpr ⟨hWellPosed, hSmooth, hIntBdd⟩
  have hCone : P.IsConic := by
    rw [P.isConic_iff]; rintro c _ u (rfl : u = 0); simp [P]
  have hALFormula : ∀ x : EuclideanSpace ℝ (Fin 1),
      P.augLagrangian 1 x 0 = (1 / 4 : ℝ) * ((x 0) ^ 2 - 1) ^ 2 := by
    intro x
    rw [P.augLagrangian_apply, show P.constrSet = {0} from rfl, smul_zero, add_zero,
      Metric.infDist_singleton, dist_zero_right, norm_sq_fin1, norm_zero]
    change ((1 / 4 : ℝ) * ((x 0) ^ 2 - 1) ^ 2 - (1 / 2 : ℝ) * (x 0) ^ 2) +
      (1 / (2 * 1) : ℝ) * (x 0) ^ 2 - (1 / 2 : ℝ) * 0 ^ 2 =
      (1 / 4 : ℝ) * ((x 0) ^ 2 - 1) ^ 2
    ring
  have hxBarMix : xBar ∈ P.mixedIntSet := by
    rw [P.mem_mixedIntSet_iff]
    refine ⟨⟨by simp [xBar], by simp [xBar]⟩, ?_⟩
    rw [mem_mixedIntPoints_iff]; intro i _; fin_cases i; exact ⟨1, by simp [xBar]⟩
  have hALMin : ∀ x ∈ P.mixedIntSet, P.augLagrangian 1 xBar 0 ≤ P.augLagrangian 1 x 0 := by
    intro x _
    rw [hALFormula xBar, hALFormula x, show xBar 0 = 1 from rfl]
    linarith [sq_nonneg ((x 0) ^ 2 - 1)]
  have hyBar : P.augMultiplier 1 xBar 0 = xBar := by
    rw [P.augMultiplier_apply, P.augSlack_apply, show P.constrSet = {0} from rfl,
      metricProj_singleton_zero]
    simp [P]
  have hGradALZero : ∇ (fun x ↦ P.augLagrangian 1 x 0) xBar = 0 := by
    have hHasGradAL : HasGradientAt (fun x ↦ P.augLagrangian 1 x 0) 0 xBar := by
      rw [hasGradientAt_iff_hasFDerivAt, map_zero]
      have hSq := (hasFDerivAt_coord0_fin1 xBar).pow 2
      have hQuar := ((hSq.sub_const 1).pow 2).const_mul (1 / 4 : ℝ)
      have hQuarZero := hasFDerivAt_zero_of_forall hQuar fun u ↦ by
        simp only [smul_apply, innerSL_apply_apply, inner_fin1, nsmul_eq_mul, smul_eq_mul,
          show xBar 0 = 1 from rfl]
        norm_num
      exact (funext hALFormula) ▸ hQuarZero
    exact hHasGradAL.gradient
  have hCrit : IsCriticalPoint (plNormSup 1 Set.univ) (fun x ↦ P.augLagrangian 1 x 0)
      P.mixedIntSet xBar := by
    rw [isCriticalPoint_iff]; refine ⟨hxBarMix, 1, zero_lt_one, ?_⟩
    have hComp := P.isCompact_mixedIntSet_inter_plBall hIntBdd (plNormSup 1 Set.univ) xBar 1
    rw [psiMeas_le_iff (plNormSup 1 Set.univ) _ hComp hxBarMix zero_le_one]
    intro u _; rw [hGradALZero, inner_zero_left]
  have hMixCases : ∀ x ∈ P.mixedIntSet, x 0 = -1 ∨ x 0 = 0 ∨ x 0 = 1 := by
    intro x hx
    obtain ⟨⟨hLo, hHi⟩, hInt⟩ := P.mem_mixedIntSet_iff.mp hx
    obtain ⟨z, hz⟩ := mem_mixedIntPoints_iff.mp hInt 0 (Set.mem_univ 0)
    have hzLo : (-1 : ℤ) ≤ z := by exact_mod_cast (hz ▸ hLo : (-1 : ℝ) ≤ (z : ℝ))
    have hzHi : z ≤ (1 : ℤ) := by exact_mod_cast (hz ▸ hHi : (z : ℝ) ≤ (1 : ℝ))
    have hzCases : z = -1 ∨ z = 0 ∨ z = 1 := by omega
    rcases hzCases with rfl | rfl | rfl <;> simp [← hz]
  have hNegMixMem : WithLp.toLp 2 ![-1] ∈ P.mixedIntSet := by
    rw [P.mem_mixedIntSet_iff]; refine ⟨⟨by simp, by simp⟩, ?_⟩
    rw [mem_mixedIntPoints_iff]; intro i _; fin_cases i; exact ⟨-1, by simp⟩
  have hDualVal : ∀ y : EuclideanSpace ℝ (Fin 1),
      P.dualFunc y = ((-1 / 2 - |y 0| : ℝ) : EReal) := by
    intro y; refine le_antisymm ?_ ?_
    · by_cases hy0 : 0 ≤ y 0
      · refine (P.dualFunc_le_lagrangian hNegMixMem y).trans ?_
        rw [EReal.coe_le_coe_iff, P.lagrangian_apply, inner_fin1, abs_of_nonneg hy0]
        change (1 / 4 : ℝ) * ((-1 : ℝ) ^ 2 - 1) ^ 2 - (1 / 2 : ℝ) * (-1 : ℝ) ^ 2 +
          y 0 * (-1) ≤ -1 / 2 - y 0
        norm_num
      · push Not at hy0
        refine (P.dualFunc_le_lagrangian hxBarMix y).trans ?_
        rw [EReal.coe_le_coe_iff, P.lagrangian_apply, inner_fin1, abs_of_neg hy0]
        change (1 / 4 : ℝ) * ((1 : ℝ) ^ 2 - 1) ^ 2 - (1 / 2 : ℝ) * (1 : ℝ) ^ 2 +
          y 0 * 1 ≤ -1 / 2 - -y 0
        norm_num
    · rw [P.le_dualFunc_iff]; intro x hx
      rw [EReal.coe_le_coe_iff, P.lagrangian_apply, inner_fin1]
      change -1 / 2 - |y 0| ≤
        (1 / 4 : ℝ) * ((x 0) ^ 2 - 1) ^ 2 - (1 / 2 : ℝ) * (x 0) ^ 2 + y 0 * x 0
      rcases hMixCases x hx with hx0 | hx0 | hx0 <;> rw [hx0]
      · have hLe := le_abs_self (y 0); ring_nf; linarith
      · have hAbs := abs_nonneg (y 0); ring_nf; linarith
      · have hNeg := neg_abs_le (y 0); ring_nf; linarith
  have hResZero : TauCeti.moreauYosidaResolvent P.negDualFuncOnCone 1 0 = {0} := by
    have hEval : ∀ u : EuclideanSpace ℝ (Fin 1),
        P.negDualFuncOnCone u +
          ((edist (0 : EuclideanSpace ℝ (Fin 1)) u ^ 2 / (2 * (1 : ℝ≥0)) : ℝ≥0∞) : EReal) =
          ((1 / 2 + |u 0| + (u 0) ^ 2 / 2 : ℝ) : EReal) := by
      intro u
      have huDual : u ∈ P.dualCone := by simp [P]
      rw [P.negDualFuncOnCone_of_mem huDual, hDualVal u,
        TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div zero_lt_one 0 u, dist_zero_left,
        NNReal.coe_one, mul_one, norm_sq_fin1, ← EReal.coe_neg, ← EReal.coe_add]
      congr 1; ring
    ext z
    rw [TauCeti.mem_moreauYosidaResolvent_iff, Set.mem_singleton_iff]
    refine ⟨fun ⟨_, hMinZ⟩ ↦ ?_, fun hzEq ↦ ?_⟩
    · have hLe := hMinZ 0 (edist_ne_top 0 0)
      rw [hEval z, hEval 0, EReal.coe_le_coe_iff,
        show ((0 : EuclideanSpace ℝ (Fin 1)) 0) = 0 from rfl, abs_zero] at hLe
      have hz0Sq : (z 0) ^ 2 = 0 := by linarith [abs_nonneg (z 0), sq_nonneg (z 0)]
      ext i; fin_cases i; exact sq_eq_zero_iff.mp hz0Sq
    · subst hzEq
      refine ⟨edist_ne_top 0 0, fun u _ ↦ ?_⟩
      rw [hEval 0, hEval u, EReal.coe_le_coe_iff,
        show ((0 : EuclideanSpace ℝ (Fin 1)) 0) = 0 from rfl, abs_zero]
      linarith [abs_nonneg (u 0), sq_nonneg (u 0)]
  have hProxZero : P.dualProx 1 0 = 0 := P.dualProx_eq_of_resolvent_eq_singleton hResZero
  have hNe : P.augMultiplier 1 xBar 0 ≠ P.dualProx 1 0 := by
    rw [hyBar, hProxZero]; intro hEq
    have h0 := congr_arg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) hEq
    change (1 : ℝ) = 0 at h0; norm_num at h0
  exact ⟨hStd, hCone, hCrit, hALMin, hNe⟩

end Papers.arxiv_2406_12436
