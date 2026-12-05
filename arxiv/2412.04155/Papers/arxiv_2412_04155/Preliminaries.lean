/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amos Uderzo, "Marginal Analysis of Convex
   Optimization Problems with Set-Valued Inclusion Constraints", arXiv:2412.04155 (v1),
   https://arxiv.org/abs/2412.04155. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.MetricRegularity.InclusionErrorBound
public import PaperLib.Optimization.VariationalAnalysis.ConvexSubtransversality
public import PaperLib.Optimization.VariationalAnalysis.ParametricValueSubdiff
public import TauCeti.Analysis.InnerProductSpace.SpecialOrthogonal

import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Preliminaries on Set-Valued Inclusions, Metric $C$-Increase, and $C$-Concavity

This module formalizes Section 1 and Section 2 of Amos Uderzo,
*Marginal Analysis of Convex Optimization Problems with Set-Valued Inclusion Constraints*
(`arXiv:2412.04155v1`), strictly inside `namespace Papers.arxiv_2412_04155` on canonical
`Mathlib`, `TauCeti`, and `PaperLib` carriers:

- **Section 1 problem carriers**: parametric feasible-region correspondence `feasibleRegion`
  ($\mathsf{R}(p) = F^{+1}(p, \cdot)(C)$), extended-real optimal value function `optimalValue`
  ($\mathsf{val}(p) = \inf_{x \in \mathsf{R}(p)} \varphi(p, x)$), and solution correspondence
  `argminSet` ($\mathsf{Argmin}(p)$).
- **Section 2.1 (`Elements of convex analysis`)**: Proposition 2.1,
  indicator subdifferential identity (`\label{eq:indsubd}` on `VariationalAnalysis.charIndicator`),
  linear composition subdifferential identity, convex coderivative, and
  Banach-space interiority and finite-dimensional normed-space polyhedral subtransversality
  criteria.
- **Section 2.2 (`C-Increasing multi-valued mappings`)**: Definition of metric $C$-increase,
  Example 2.3 (rescaled rotations in $\mathrm{SO}(n)$ on
  $\mathbb{R}^n$ with Lipschitz additive set-valued perturbations), Example 2.4
  (`\label{ex:compgenfan}`: compactly generated fans, Banach adjoint characterization of
  $\mathrm{sur}(\Lambda)$, inner-radius increase bound $1 + \eta_{\mathcal{G}} r_0$, and the
  compiling sharpness counterexample `exactCIncreaseBound_fan_sharpness_fin2` on $\mathbb{R}^2$).
- **Section 2.3 (`C-concave multi-valued mappings`)**: Definition of $C$-concavity, Example 2.5,
  Example 2.6 (`separableFanMap`), Proposition 2.7, and Theorem 2.8.

## Main declarations

- `Papers.arxiv_2412_04155.feasibleRegion`, `Papers.arxiv_2412_04155.optimalValue`,
  `Papers.arxiv_2412_04155.argminSet`.
- `Papers.arxiv_2412_04155.prop_2_1_subdiff_dist_and_normalCone`,
  `Papers.arxiv_2412_04155.eq_2_1_subdiff_indicator_eq_normalCone`,
  `Papers.arxiv_2412_04155.eq_2_2_subdiff_comp_continuousLinearMap`,
  `Papers.arxiv_2412_04155.subtransversal_criteria_banach_and_polyhedral`.
- `Papers.arxiv_2412_04155.nonnegOrthant`,
  `Papers.arxiv_2412_04155.example_2_3_rescaled_rotation_cIncrease`,
  `Papers.arxiv_2412_04155.example_2_3_rescaled_rotation_perturbation_cIncrease`.
- `Papers.arxiv_2412_04155.example_2_4_compactly_generated_fan`,
  `Papers.arxiv_2412_04155.exactCIncreaseBound_fan_sharpness_fin2`.
- `Papers.arxiv_2412_04155.example_2_5_coordwise_concave_and_family`,
  `Papers.arxiv_2412_04155.separableFanMap`,
  `Papers.arxiv_2412_04155.example_2_6_separable_fan`,
  `Papers.arxiv_2412_04155.prop_2_7_feasibleRegion_convex`,
  `Papers.arxiv_2412_04155.thm_2_8_continuous_selection_and_global_error_bound`.

## Source correspondence

Anchored to `main.tex` (`arXiv:2412.04155v1`, Section 1–Section 2):
- Lines 234–270: `feasibleRegion`, `optimalValue`, `argminSet`.
- `\label{pro:subdnconerel}` (lines 372–380): `prop_2_1_subdiff_dist_and_normalCone`.
- `\label{eq:indsubd}` (lines 384–386): `eq_2_1_subdiff_indicator_eq_normalCone`.
- `\label{eq:subdlincomp}` (lines 394–397): `eq_2_2_subdiff_comp_continuousLinearMap`.
- Lines 427–432: `subtransversal_criteria_banach_and_polyhedral`.
- `\label{in:mCincrdef}` (lines 442–457): re-exposed via
  `VariationalAnalysis.IsMetricallyCIncreasingAt` and `VariationalAnalysis.exactCIncreaseBound`.
- Lines 465–490 (Example 2.3): `example_2_3_rescaled_rotation_cIncrease`,
  `example_2_3_rescaled_rotation_perturbation_cIncrease`.
- `\label{ex:compgenfan}` (lines 496–552): `example_2_4_compactly_generated_fan` and
  `exactCIncreaseBound_fan_sharpness_fin2`.
- `\label{ex:Cconcgomega}` (lines 577–615): `example_2_5_coordwise_concave_and_family`.
- Lines 617–643 (Example 2.6): `separableFanMap`, `example_2_6_separable_fan`.
- `\label{pro:FRegconv}` (lines 650–676): `prop_2_7_feasibleRegion_convex`.
- `\label{thm:cselectFreg}`, `\label{in:glerbosvi}` (lines 691–720):
  `thm_2_8_continuous_selection_and_global_error_bound`.

## Formalization Notes

- Example 2.4 (`\label{ex:compgenfan}`, lines 516–528 of `arXiv:2412.04155v1`) states
  $\mathrm{inc}(H_{\mathcal{G}}; x) \ge \eta_{\mathcal{G}} + 1$ solely from
  $\inf_{\Lambda \in \mathcal{G}} \mathrm{sur}(\Lambda) = \eta_{\mathcal{G}} > 0$ and
  $\mathrm{int}\bigl(\bigcap_{\Lambda \in \mathcal{G}} \Lambda^{-1}(C)\bigr) \ne \emptyset$. In
  general the inner ball $\overline{B}(v_0, r_0) \subseteq \bigcap_{\Lambda \in \mathcal{G}}
  \Lambda^{-1}(C)$ centered at a unit vector $\|v_0\| = 1$ has radius $r_0 \in (0, 1]$, giving the
  repaired sharp bound $\mathrm{inc}(H_{\mathcal{G}}; x) \ge 1 + \eta_{\mathcal{G}} r_0$
  (`example_2_4_compactly_generated_fan`); `exactCIncreaseBound_fan_sharpness_fin2` proves on
  $\mathbb{R}^2$ that $\mathcal{G} = \{I_2\}$ and $C = \{y \in \mathbb{R}^2 : y_0 \ge 2|y_1|\}$
  satisfy $\eta_{\mathcal{G}} = 1$ and $\mathrm{int}(C) \ne \emptyset$ while
  $\mathrm{inc}(H_{\mathcal{G}}; 0) = 1 + 1/\sqrt{5} < 2$. See `README.md#formalization-notes` Item
  1.
-/

public section

open Filter Function Metric Set Topology VariationalAnalysis
open scoped ENNReal Pointwise Topology RealInnerProductSpace

namespace Papers.arxiv_2412_04155

/-! ### Section 1: Parametric Set-Valued Inclusion Problem Carriers -/

section ProblemCarriers

/-- Parametric feasible-region correspondence $\mathsf{R}(p) := F^{+1}(p, \cdot)(C) =
\{x \in X : F(p, x) \subseteq C\}$ (`main.tex` eq. (1.1), line 254). -/
def feasibleRegion {P X Y : Type*} (F : P → X → Set Y) (C : Set Y) (p : P) : Set X :=
  SetValuedMap.core (F p) C

lemma feasibleRegion_def {P X Y : Type*} (F : P → X → Set Y) (C : Set Y) (p : P) :
    feasibleRegion F C p = SetValuedMap.core (F p) C := by rfl

@[simp, grind =] lemma mem_feasibleRegion_iff {P X Y : Type*} {F : P → X → Set Y} {C : Set Y}
    {p : P} {x : X} : x ∈ feasibleRegion F C p ↔ F p x ⊆ C :=
  SetValuedMap.mem_core_iff

/-- Extended-real optimal value (marginal) function
$\mathsf{val}(p) := \inf_{x \in \mathsf{R}(p)} \varphi(p, x) \in [-\infty, +\infty]$ of problem
$(\mathsf{P}_p)$ for a real-valued objective $\varphi : P \to X \to \mathbb{R}$ (`main.tex` eq.
(1.2), line 264). -/
noncomputable def optimalValue {P X Y : Type*} (φ : P → X → ℝ) (F : P → X → Set Y) (C : Set Y)
    (p : P) : EReal :=
  VariationalAnalysis.valueFun (fun q x ↦ (φ q x : EReal)) (feasibleRegion F C) p

lemma optimalValue_def {P X Y : Type*} (φ : P → X → ℝ) (F : P → X → Set Y) (C : Set Y) (p : P) :
    optimalValue φ F C p =
      VariationalAnalysis.valueFun (fun q x ↦ (φ q x : EReal)) (feasibleRegion F C) p := by rfl

lemma optimalValue_eq_iInf {P X Y : Type*} (φ : P → X → ℝ) (F : P → X → Set Y) (C : Set Y)
    (p : P) :
    optimalValue φ F C p = ⨅ x ∈ feasibleRegion F C p, (φ p x : EReal) :=
  VariationalAnalysis.valueFun_apply _ _ p

lemma optimalValue_le_of_mem {P X Y : Type*} (φ : P → X → ℝ) {F : P → X → Set Y} {C : Set Y}
    {p : P} {x : X} (hx : x ∈ feasibleRegion F C p) :
    optimalValue φ F C p ≤ (φ p x : EReal) :=
  VariationalAnalysis.valueFun_le_of_mem (fun q z ↦ (φ q z : EReal)) hx

lemma le_optimalValue_iff {P X Y : Type*} {φ : P → X → ℝ} {F : P → X → Set Y} {C : Set Y}
    {p : P} {a : EReal} :
    a ≤ optimalValue φ F C p ↔ ∀ x ∈ feasibleRegion F C p, a ≤ (φ p x : EReal) :=
  VariationalAnalysis.le_valueFun_iff

lemma optimalValue_of_empty {P X Y : Type*} (φ : P → X → ℝ) {F : P → X → Set Y} {C : Set Y}
    {p : P} (hemp : feasibleRegion F C p = ∅) :
    optimalValue φ F C p = ⊤ :=
  VariationalAnalysis.valueFun_of_empty _ hemp

/-- Optimal solution correspondence $\mathsf{Argmin}(p) := \{x \in \mathsf{R}(p) :
\varphi(p, x) = \mathsf{val}(p)\}$ (`main.tex` line 269). -/
def argminSet {P X Y : Type*} (φ : P → X → ℝ) (F : P → X → Set Y) (C : Set Y) (p : P) : Set X :=
  {x ∈ feasibleRegion F C p | (φ p x : EReal) = optimalValue φ F C p}

lemma argminSet_def {P X Y : Type*} (φ : P → X → ℝ) (F : P → X → Set Y) (C : Set Y) (p : P) :
    argminSet φ F C p = {x ∈ feasibleRegion F C p | (φ p x : EReal) = optimalValue φ F C p} := by
  rfl

@[simp, grind =] lemma mem_argminSet_iff {P X Y : Type*} {φ : P → X → ℝ} {F : P → X → Set Y}
    {C : Set Y} {p : P} {x : X} :
    x ∈ argminSet φ F C p ↔ x ∈ feasibleRegion F C p ∧ (φ p x : EReal) = optimalValue φ F C p :=
  Iff.rfl

lemma mem_argminSet_iff_forall_le {P X Y : Type*} {φ : P → X → ℝ} {F : P → X → Set Y}
    {C : Set Y} {p : P} {xBar : X} :
    xBar ∈ argminSet φ F C p ↔
      xBar ∈ feasibleRegion F C p ∧ ∀ x ∈ feasibleRegion F C p, φ p xBar ≤ φ p x := by
  rw [mem_argminSet_iff]
  refine and_congr_right fun hxBar ↦ ⟨fun heq x hx ↦ ?_, fun hle ↦ ?_⟩
  · exact EReal.coe_le_coe_iff.mp (heq ▸ optimalValue_le_of_mem φ hx)
  · exact le_antisymm
      (le_optimalValue_iff.mpr fun x hx ↦ EReal.coe_le_coe_iff.mpr (hle x hx))
      (optimalValue_le_of_mem φ hxBar)

end ProblemCarriers

/-! ### Section 2.1: Elements of Convex Analysis -/

section ConvexAnalysisPreliminaries

/-- **Proposition 2.1**: for any subset $\Omega \subseteq X$ (in
particular any closed convex set) and $\bar{x} \in \Omega$,
(i) $\partial\mathrm{dist}(\cdot; \Omega)(\bar{x}) = \mathrm{N}(\Omega; \bar{x}) \cap \mathbb{B}^*$
and (ii) $\mathrm{N}(\Omega; \bar{x}) = \bigcup_{t \ge 0} t\,\partial\mathrm{dist}(\cdot;
\Omega)(\bar{x}) = \mathrm{cone}\,\partial\mathrm{dist}(\cdot; \Omega)(\bar{x})$. -/
theorem prop_2_1_subdiff_dist_and_normalCone {X : Type*} [SeminormedAddCommGroup X]
    [NormedSpace ℝ X] {Ω : Set X} {xBar : X} (hxBar : xBar ∈ Ω) :
    TauCeti.subdifferential (topDualPairing ℝ X).flip
        (fun x ↦ (Metric.infDist x Ω : EReal)) xBar =
      dualNormalCone Ω xBar ∩ Metric.closedBall (0 : StrongDual ℝ X) 1 ∧
    dualNormalCone Ω xBar = ProperCone.conicHull
      (TauCeti.subdifferential (topDualPairing ℝ X).flip
        (fun x ↦ (Metric.infDist x Ω : EReal)) xBar) :=
  ⟨subdifferential_infDist_of_mem hxBar, dualNormalCone_eq_conicHull_subdifferential_infDist hxBar⟩

/-- **Equation (2.1)**: for any subset $\Omega \subseteq X$ and
$\bar{x} \in X$ (in particular $\bar{x} \in \Omega$),
$\partial\iota(\cdot; \Omega)(\bar{x}) = \mathrm{N}(\Omega; \bar{x})$ on the canonical extended-real
characteristic indicator `VariationalAnalysis.charIndicator`. -/
theorem eq_2_1_subdiff_indicator_eq_normalCone {X : Type*} [SeminormedAddCommGroup X]
    [NormedSpace ℝ X] (Ω : Set X) (xBar : X) :
    TauCeti.subdifferential (topDualPairing ℝ X).flip (charIndicator Ω) xBar =
      dualNormalCone Ω xBar :=
  (dualNormalCone_eq_subdifferential_charIndicator Ω xBar).symm

/-- **Equation (2.2)**: for $\Lambda \in \mathcal{L}(X, Y)$ and a convex
function $\psi : Y \to \mathbb{R} \cup \{+\infty\}$ finite and continuous at $\Lambda \bar{x}$,
$\partial(\psi \circ \Lambda)(\bar{x}) = \Lambda^*(\partial\psi(\Lambda \bar{x}))$. -/
theorem eq_2_2_subdiff_comp_continuousLinearMap {X Y : Type*} [SeminormedAddCommGroup X]
    [NormedSpace ℝ X] [SeminormedAddCommGroup Y] [NormedSpace ℝ Y]
    (Λ : X →L[ℝ] Y) {ψ : Y → EReal}
    (hψ_conv : Convex ℝ {p : Y × ℝ | ψ p.1 ≤ (p.2 : EReal)}) (hψ_bot : ∀ y, ψ y ≠ ⊥)
    {xBar : X} (hψ_fin : ψ (Λ xBar) ≠ ⊤) (hψ_cont : ContinuousAt ψ (Λ xBar)) :
    TauCeti.subdifferential (topDualPairing ℝ X).flip (ψ ∘ Λ) xBar =
      adjointCLM Λ '' TauCeti.subdifferential (topDualPairing ℝ Y).flip ψ (Λ xBar) := by
  have hbdd : ∃ M : ℝ, ∀ᶠ y in 𝓝 (Λ xBar), ψ y ≤ (M : EReal) := by
    let M : ℝ := (ψ (Λ xBar)).toReal + 1
    have hlt : ψ (Λ xBar) < (M : EReal) := by
      rw [← EReal.coe_toReal hψ_fin (hψ_bot (Λ xBar)), EReal.coe_lt_coe_iff]
      dsimp [M]; linarith
    exact ⟨M, (hψ_cont.eventually (Iio_mem_nhds hlt)).mono fun _ hy ↦ le_of_lt hy⟩
  exact subdifferential_comp_continuousLinearMap Λ hψ_conv hψ_bot hψ_fin hbdd

/-- **Section 2.1 subtransversality criteria (`main.tex` lines 427–432)**: (1) closed convex sets
$A, B$ in a Banach space with $0 \in \mathrm{int}(A - B)$ are subtransversal at every
$\bar{x} \in A \cap B$, and (2) polyhedral convex sets in a finite-dimensional real normed space
are subtransversal at every intersection point. -/
theorem subtransversal_criteria_banach_and_polyhedral :
    (∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
      {A B : Set E} {xBar : E},
      IsClosed A → IsClosed B → Convex ℝ A → Convex ℝ B →
      xBar ∈ A ∩ B → (0 : E) ∈ interior (A - B) → AreSubtransversalAt A B xBar) ∧
    (∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
      {A B : Set E} {xBar : E},
      TauCeti.IsConvexPolyhedron A → TauCeti.IsConvexPolyhedron B →
      xBar ∈ A ∩ B → AreSubtransversalAt A B xBar) :=
  ⟨fun hAcl hBcl hAc hBc hx h0 ↦
    areSubtransversalAt_of_isClosed_convex_zero_mem_interior_sub hAcl hAc hBcl hBc hx h0,
    fun hAp hBp hx ↦ areSubtransversalAt_of_isConvexPolyhedron_normed hAp hBp hx⟩

end ConvexAnalysisPreliminaries

/-! ### Section 2.2: Metric $C$-Increase, Rescaled Rotations, and Compactly Generated Fans -/

section CIncreasingExamples

/-- The standard nonnegative orthant $\mathbb{R}^n_+ \subseteq \mathrm{EuclideanSpace}\,\mathbb{R}\,
(\mathrm{Fin}\,n)$ (`main.tex` line 467). -/
def nonnegOrthant (n : ℕ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {y | ∀ i : Fin n, 0 ≤ y i}

lemma nonnegOrthant_def (n : ℕ) :
    nonnegOrthant n = {y : EuclideanSpace ℝ (Fin n) | ∀ i : Fin n, 0 ≤ y i} := by rfl

@[simp, grind =] lemma mem_nonnegOrthant_iff {n : ℕ} {y : EuclideanSpace ℝ (Fin n)} :
    y ∈ nonnegOrthant n ↔ ∀ i : Fin n, 0 ≤ y i := Iff.rfl

lemma isClosed_nonnegOrthant (n : ℕ) : IsClosed (nonnegOrthant n) := by
  have heq : nonnegOrthant n = ⋂ i : Fin n, (fun y : EuclideanSpace ℝ (Fin n) ↦ y i) ⁻¹' Ici 0 := by
    ext y; simp
  rw [heq]
  exact isClosed_iInter fun i ↦ isClosed_Ici.preimage (PiLp.continuous_apply 2 _ i)

lemma convex_nonnegOrthant (n : ℕ) : Convex ℝ (nonnegOrthant n) :=
  fun _ hx _ hy _ _ ha hb _ i ↦ add_nonneg (mul_nonneg ha (hx i)) (mul_nonneg hb (hy i))

lemma smul_mem_nonnegOrthant {n : ℕ} {t : ℝ} (ht : 0 ≤ t) {y : EuclideanSpace ℝ (Fin n)}
    (hy : y ∈ nonnegOrthant n) : t • y ∈ nonnegOrthant n :=
  fun i ↦ mul_nonneg ht (hy i)

/-- **Example 2.3 (part 1, `main.tex` lines 465–476)**: for $n \ge 2$, any rotation
$O \in \mathrm{SO}(\mathbb{R}^n)$ (`TauCeti.specialOrthogonalGroup`), and any scale $\lambda > n$,
the rescaled rotation $x \mapsto \{\lambda O x\}$ is metrically $\mathbb{R}^n_+$-increasing at
every $x_0 \in \mathbb{R}^n$ with
$\mathrm{inc}(\lambda O; x_0) \ge \lambda / \sqrt{n} > \sqrt{n} > 1$. -/
theorem example_2_3_rescaled_rotation_cIncrease {n : ℕ} (hn : 2 ≤ n)
    {O : TauCeti.specialOrthogonalGroup (EuclideanSpace ℝ (Fin n))}
    {lam : ℝ} (hlam : (n : ℝ) < lam) (x₀ : EuclideanSpace ℝ (Fin n)) :
    let G : EuclideanSpace ℝ (Fin n) → Set (EuclideanSpace ℝ (Fin n)) :=
      fun x ↦ {lam • (O.1 : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) x}
    ENNReal.ofReal (Real.sqrt n) < ENNReal.ofReal (lam / Real.sqrt n) ∧
      ENNReal.ofReal (lam / Real.sqrt n) ≤ exactCIncreaseBound G (nonnegOrthant n) x₀ ∧
      IsMetricallyCIncreasingAt G (nonnegOrthant n) x₀ := by
  intro G
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (lt_of_lt_of_le zero_lt_two hn)
  have hsqrt_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
  have h1_lt_sqrt : 1 < Real.sqrt n := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt zero_le_one (by exact_mod_cast (lt_of_lt_of_le one_lt_two hn))
  have hsqrt_lt_div : Real.sqrt n < lam / Real.sqrt n := by
    rw [lt_div_iff₀ hsqrt_pos, Real.mul_self_sqrt hn_pos.le]
    exact hlam
  have hα_gt1 : 1 < lam / Real.sqrt n := h1_lt_sqrt.trans hsqrt_lt_div
  let Oequiv : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) :=
    Unitary.linearIsometryEquiv O.1
  have hO_apply : ∀ v : EuclideanSpace ℝ (Fin n),
      (O.1 : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) v = Oequiv v :=
    fun _ ↦ rfl
  let e : EuclideanSpace ℝ (Fin n) :=
    WithLp.toLp 2 (fun _ : Fin n ↦ (Real.sqrt n)⁻¹)
  have he_norm : ‖e‖ = 1 := by
    rw [EuclideanSpace.norm_eq]
    simp only [e, Real.norm_eq_abs, abs_inv, abs_of_pos hsqrt_pos, inv_pow,
      Real.sq_sqrt hn_pos.le, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_inv_cancel₀ hn_pos.ne', Real.sqrt_one]
  have hwit : IsMetricallyCIncreasingAtWith G (nonnegOrthant n) x₀ (lam / Real.sqrt n) := by
    refine isMetricallyCIncreasingAtWith_iff.mpr ⟨hα_gt1, 1, zero_lt_one, fun r hr0 _ ↦ ?_⟩
    let u : EuclideanSpace ℝ (Fin n) := x₀ + r • Oequiv.symm e
    have hu_ball : u ∈ closedBall x₀ r := by
      rw [mem_closedBall, dist_eq_norm]
      simp only [u, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hr0.le,
        LinearIsometryEquiv.norm_map, he_norm, mul_one, le_rfl]
    refine ⟨u, hu_ball, fun y hy ↦ ?_⟩
    have hy_ball : y ∈ closedBall
        (lam • (O.1 : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) u)
        ((lam / Real.sqrt n) * r) := by
      rwa [closedEnlargement_singleton] at hy
    rw [mem_closedBall, dist_eq_norm] at hy_ball
    have hOu : (O.1 : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) u =
        (O.1 : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) x₀ + r • e := by
      simp [u, hO_apply, map_add, map_smul]
    let w : EuclideanSpace ℝ (Fin n) := y - lam •
      (O.1 : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) u
    have hw_norm : ‖w‖ ≤ (lam / Real.sqrt n) * r := hy_ball
    have hc_mem : (lam * r) • e + w ∈ nonnegOrthant n := fun i ↦ by
      have hcoord_abs : |w i| ≤ ‖w‖ := by
        simpa [Real.norm_eq_abs] using (PiLp.norm_apply_le w i)
      have hw_ge : -((lam / Real.sqrt n) * r) ≤ w i :=
        (neg_le_neg (hcoord_abs.trans hw_norm)).trans (neg_abs_le (w i))
      have he_coord : ((lam * r) • e) i = (lam / Real.sqrt n) * r := by
        change (lam * r) * (Real.sqrt n)⁻¹ = (lam / Real.sqrt n) * r
        ring
      change 0 ≤ ((lam * r) • e) i + w i
      linarith
    have hy_mem_sum : y ∈ G x₀ + nonnegOrthant n := by
      refine ⟨lam • (O.1 : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) x₀, rfl,
        (lam * r) • e + w, hc_mem, ?_⟩
      simp only [w, hOu, smul_add, smul_smul]
      abel
    exact subset_closedEnlargement hr0.le hy_mem_sum
  refine ⟨ENNReal.ofReal_lt_ofReal_iff (by positivity) |>.mpr hsqrt_lt_div,
    ofReal_le_exactCIncreaseBound hwit, isMetricallyCIncreasingAt_iff.mpr ⟨_, hwit⟩⟩

/-- **Example 2.3 (part 2, `main.tex` lines 477–490)**: if $H : \mathbb{R}^n \rightrightarrows
\mathbb{R}^n$ is $\ell$-Hausdorff-Lipschitz around $x_0$ with $0 \le \ell < 1 - 1/\sqrt{n}$ and
$O \in \mathrm{SO}(\mathbb{R}^n)$, $\lambda > n$, then $\lambda O + H$ is metrically
$\mathbb{R}^n_+$-increasing at $x_0$ with
$\mathrm{inc}(\lambda O + H; x_0) \ge (1 - \ell)\sqrt{n} > 1$. -/
theorem example_2_3_rescaled_rotation_perturbation_cIncrease {n : ℕ} (hn : 2 ≤ n)
    {O : TauCeti.specialOrthogonalGroup (EuclideanSpace ℝ (Fin n))}
    {lam : ℝ} (hlam : (n : ℝ) < lam)
    {H : EuclideanSpace ℝ (Fin n) → Set (EuclideanSpace ℝ (Fin n))}
    {x₀ : EuclideanSpace ℝ (Fin n)} {ℓ : ℝ} (hℓ0 : 0 ≤ ℓ)
    (hℓ_lt : ℓ < 1 - 1 / Real.sqrt n)
    (hHlip : ∃ δ₀ > 0, ∀ u ∈ closedBall x₀ δ₀,
      eExcess (H u) (H x₀) ≤ ENNReal.ofReal (ℓ * dist u x₀)) :
    let G : EuclideanSpace ℝ (Fin n) → Set (EuclideanSpace ℝ (Fin n)) :=
      fun x ↦ {lam • (O.1 : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) x} + H x
    1 < (1 - ℓ) * Real.sqrt n ∧
      ENNReal.ofReal ((1 - ℓ) * Real.sqrt n) ≤ exactCIncreaseBound G (nonnegOrthant n) x₀ ∧
      IsMetricallyCIncreasingAt G (nonnegOrthant n) x₀ := by
  intro G
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (lt_of_lt_of_le zero_lt_two hn)
  have hsqrt_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
  have h1_lt_sqrt : 1 < Real.sqrt n := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt zero_le_one (by exact_mod_cast (lt_of_lt_of_le one_lt_two hn))
  obtain ⟨hstrict, hge, hinc_G₀⟩ := example_2_3_rescaled_rotation_cIncrease hn (O := O) hlam x₀
  have hsqrt_lt_inc : ENNReal.ofReal (Real.sqrt n) < exactCIncreaseBound
      (fun x ↦ {lam • (O.1 : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) x})
      (nonnegOrthant n) x₀ := hstrict.trans_le hge
  have hG₀_gt1 : 1 < exactCIncreaseBound
      (fun x ↦ {lam • (O.1 : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) x})
      (nonnegOrthant n) x₀ :=
    one_lt_exactCIncreaseBound_iff.mpr hinc_G₀
  have hinv_le : (exactCIncreaseBound
      (fun x ↦ {lam • (O.1 : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) x})
      (nonnegOrthant n) x₀)⁻¹ ≤ ENNReal.ofReal (1 / Real.sqrt n) := by
    rw [one_div, ENNReal.ofReal_inv_of_pos hsqrt_pos]
    exact ENNReal.inv_le_inv.mpr hsqrt_lt_inc.le
  have hℓ_lt_enn : ENNReal.ofReal ℓ < 1 - (exactCIncreaseBound
      (fun x ↦ {lam • (O.1 : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) x})
      (nonnegOrthant n) x₀)⁻¹ := by
    have hlt_real : ENNReal.ofReal ℓ < ENNReal.ofReal (1 - 1 / Real.sqrt n) :=
      (ENNReal.ofReal_lt_ofReal_iff (sub_pos.mpr
        ((div_lt_one hsqrt_pos).mpr h1_lt_sqrt))).mpr hℓ_lt
    refine hlt_real.trans_le ?_
    rw [ENNReal.ofReal_sub 1 (by positivity), ENNReal.ofReal_one]
    exact tsub_le_tsub_left hinv_le 1
  have hadd := exactCIncreaseBound_add_ge_of_hausdorffLip hG₀_gt1 hℓ0 hℓ_lt_enn hHlip
  have h1_lt_prod : 1 < (1 - ℓ) * Real.sqrt n := by
    have : 1 / Real.sqrt n < 1 - ℓ := by linarith
    rwa [div_lt_iff₀ hsqrt_pos] at this
  have h1l_nonneg : 0 ≤ 1 - ℓ := by
    have : 0 < 1 / Real.sqrt n := by positivity
    linarith
  have hprod_le :
      ENNReal.ofReal ((1 - ℓ) * Real.sqrt n) ≤ exactCIncreaseBound G (nonnegOrthant n) x₀ := by
    rw [ENNReal.ofReal_mul h1l_nonneg]
    have hmul_le : ENNReal.ofReal (1 - ℓ) * ENNReal.ofReal (Real.sqrt n) ≤
        ENNReal.ofReal (1 - ℓ) * exactCIncreaseBound
          (fun x ↦ {lam • (O.1 : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) x})
          (nonnegOrthant n) x₀ := mul_le_mul_right hsqrt_lt_inc.le _
    refine hmul_le.trans ?_
    have h1l_eq : ENNReal.ofReal (1 - ℓ) = 1 - ENNReal.ofReal ℓ := by
      rw [ENNReal.ofReal_sub 1 hℓ0, ENNReal.ofReal_one]
    rw [h1l_eq]
    exact hadd
  have hgt1_G : 1 < exactCIncreaseBound G (nonnegOrthant n) x₀ :=
    (ENNReal.one_lt_ofReal.mpr h1_lt_prod).trans_le hprod_le
  exact ⟨h1_lt_prod, hprod_le, one_lt_exactCIncreaseBound_iff.mp hgt1_G⟩

/-- **Example 2.4 (`\label{ex:compgenfan}`, `main.tex` lines 496–552)**: for a nonempty, convex,
compact generator set $\mathcal{G} \subseteq \mathcal{L}(X, Y)$ on Banach spaces $X$ (nontrivial)
and $Y$ and a closed convex cone $C \subseteq Y$, the fan $H_{\mathcal{G}}$ (`fanMap G`) satisfies:
(i) positive homogeneity $H_{\mathcal{G}}(t x) = t H_{\mathcal{G}}(x)$ ($t > 0$),
(ii) nonempty, compact (hence closed), convex values,
(iii) subadditivity $H_{\mathcal{G}}(x_1 + x_2) \subseteq
H_{\mathcal{G}}(x_1) + H_{\mathcal{G}}(x_2)$,
(iv) global Pompeiu–Hausdorff Lipschitz continuity,
(v) Banach adjoint characterization $\mathrm{sur}(\Lambda) = \inf_{\|y^*\|=1} \|\Lambda^* y^*\|$,
and (vi) whenever $\eta_{\mathcal{G}} := \inf_{\Lambda \in \mathcal{G}} \mathrm{sur}(\Lambda) > 0$
and $\mathrm{int}\bigl(\bigcap_{\Lambda \in \mathcal{G}} \Lambda^{-1}(C)\bigr) \ne \emptyset$,
there exist $\|v_0\| = 1$ and $r_0 > 0$ with $\overline{B}(v_0, r_0) \subseteq
\bigcap_{\Lambda \in \mathcal{G}} \Lambda^{-1}(C)$, for which every $x_0 \in X$ satisfies the
repaired bound $\mathrm{inc}(H_{\mathcal{G}}; x_0) \ge 1 + \eta_{\mathcal{G}} r_0 > 1$. -/
theorem example_2_4_compactly_generated_fan {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] [Nontrivial X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {G : Set (X →L[ℝ] Y)} (hGne : G.Nonempty) (hGconv : Convex ℝ G) (hGcpt : IsCompact G)
    {C : Set Y} (hCcone : ∀ t : ℝ, 0 ≤ t → ∀ c ∈ C, t • c ∈ C) :
    (∀ (t : ℝ), 0 < t → ∀ x : X, fanMap G (t • x) = t • fanMap G x) ∧
    (∀ x : X, (fanMap G x).Nonempty ∧ IsClosed (fanMap G x) ∧ Convex ℝ (fanMap G x) ∧
      IsCompact (fanMap G x)) ∧
    (∀ x₁ x₂ : X, fanMap G (x₁ + x₂) ⊆ fanMap G x₁ + fanMap G x₂) ∧
    (∃ L : ℝ, 0 ≤ L ∧ ∀ x₁ x₂ : X,
      Metric.hausdorffEDist (fanMap G x₁) (fanMap G x₂) ≤ ENNReal.ofReal (L * dist x₁ x₂)) ∧
    (∀ Λ : X →L[ℝ] Y,
      exactSurjectionBound Λ =
        ⨅ yStar ∈ sphere (0 : StrongDual ℝ Y) 1, ENNReal.ofReal ‖adjointCLM Λ yStar‖) ∧
    ((0 < ⨅ Λ ∈ G, exactSurjectionBound Λ) →
      (interior (⋂ Λ ∈ G, Λ ⁻¹' C)).Nonempty →
      ∃ v₀ : X, ‖v₀‖ = 1 ∧ ∃ r₀ : ℝ, 0 < r₀ ∧ closedBall v₀ r₀ ⊆ (⋂ Λ ∈ G, Λ ⁻¹' C) ∧
        ∀ x₀ : X,
          1 + (⨅ Λ ∈ G, exactSurjectionBound Λ) * ENNReal.ofReal r₀ ≤
            exactCIncreaseBound (fanMap G) C x₀ ∧
          IsMetricallyCIncreasingAt (fanMap G) C x₀) := by
  refine ⟨fun t ht x ↦ fanMap_smul_nonneg G ht.le x,
    fun x ↦ ⟨nonempty_fanMap hGne x, (isCompact_fanMap hGcpt x).isClosed,
      convex_fanMap hGconv x, isCompact_fanMap hGcpt x⟩,
    fanMap_add_subset G, ?_, exactSurjectionBound_eq_iInf_sphere_adjoint, ?_⟩
  · obtain ⟨L, hL⟩ := hGcpt.isBounded.exists_norm_le
    have hL0 : 0 ≤ L := (norm_nonneg hGne.some).trans (hL hGne.some hGne.some_mem)
    refine ⟨L, hL0, fun x₁ x₂ ↦ (hausdorffEDist_fanMap_le G x₁ x₂).trans ?_⟩
    rw [edist_dist, ENNReal.ofReal_mul hL0]
    gcongr
    exact iSup₂_le fun Λ hΛ ↦ ENNReal.ofReal_le_ofReal (hL Λ hΛ)
  · intro hsur hint
    obtain ⟨v₀, hv₀, r₀, hr₀, hsub⟩ :=
      exists_unit_closedBall_subset_biInter_preimage_of_nonempty_interior hCcone hint
    refine ⟨v₀, hv₀, r₀, hr₀, hsub, fun x₀ ↦ ?_⟩
    have hge := exactCIncreaseBound_fanMap_ge hCcone hv₀ hr₀ hsub hsur x₀
    have hpos_prod : 0 < (⨅ Λ ∈ G, exactSurjectionBound Λ) * ENNReal.ofReal r₀ :=
      ENNReal.mul_pos hsur.ne' (ENNReal.ofReal_pos.mpr hr₀).ne'
    have hgt1 : 1 < exactCIncreaseBound (fanMap G) C x₀ :=
      (ENNReal.lt_add_right ENNReal.one_ne_top hpos_prod.ne').trans_le hge
    exact ⟨hge, one_lt_exactCIncreaseBound_iff.mp hgt1⟩

/-- **Sharpness counterexample for Example 2.4 (`README.md#formalization-notes` Item 1)**: on
$X = Y = \mathbb{R}^2$
with the closed, pointed, convex cone $C = \{(y_0, y_1) \in \mathbb{R}^2 : y_0 \ge 2|y_1|\}$ and
singleton compact fan $\mathcal{G} = \{I_2\}$, we have $\eta_{\mathcal{G}} = \mathrm{sur}(I_2) = 1$
and $\mathrm{int}(I_2^{-1}(C)) = \mathrm{int}(C) \ne \emptyset$, yet
$\mathrm{inc}(H_{\mathcal{G}}; 0) = 1 + 1/\sqrt{5} < 2 = \eta_{\mathcal{G}} + 1$. -/
theorem exactCIncreaseBound_fan_sharpness_fin2 :
    let E := EuclideanSpace ℝ (Fin 2)
    let C : Set E := {y | 2 * |y 1| ≤ y 0}
    let G : Set (E →L[ℝ] E) := {ContinuousLinearMap.id ℝ E}
    IsClosed C ∧ Convex ℝ C ∧ (∀ t : ℝ, 0 ≤ t → ∀ c ∈ C, t • c ∈ C) ∧
      (∀ c ∈ C, -c ∈ C → c = 0) ∧
      (⨅ Λ ∈ G, exactSurjectionBound Λ) = 1 ∧
      (interior (⋂ Λ ∈ G, Λ ⁻¹' C)).Nonempty ∧
      exactCIncreaseBound (fanMap G) C 0 = ENNReal.ofReal (1 + 1 / Real.sqrt 5) ∧
      exactCIncreaseBound (fanMap G) C 0 < 2 := by
  intro E C G
  have hcont0 : Continuous (fun y : E ↦ y 0) := PiLp.continuous_apply 2 _ 0
  have hcont1 : Continuous (fun y : E ↦ y 1) := PiLp.continuous_apply 2 _ 1
  have hCcl : IsClosed C := isClosed_le (continuous_const.mul hcont1.abs) hcont0
  have hCconv : Convex ℝ C := fun x hx y hy a b ha hb _ ↦ by
    change 2 * |a * x 1 + b * y 1| ≤ a * x 0 + b * y 0
    have hx' : 2 * |x 1| ≤ x 0 := hx
    have hy' : 2 * |y 1| ≤ y 0 := hy
    have habs : |a * x 1 + b * y 1| ≤ a * |x 1| + b * |y 1| :=
      (abs_add_le _ _).trans_eq (by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb])
    linarith [mul_le_mul_of_nonneg_left hx' ha, mul_le_mul_of_nonneg_left hy' hb]
  have hCcone : ∀ t : ℝ, 0 ≤ t → ∀ c ∈ C, t • c ∈ C := fun t ht c hc ↦ by
    change 2 * |t * c 1| ≤ t * c 0
    have hc' : 2 * |c 1| ≤ c 0 := hc
    rw [abs_mul, abs_of_nonneg ht]
    linarith [mul_le_mul_of_nonneg_left hc' ht]
  have hCpointed : ∀ c ∈ C, -c ∈ C → c = 0 := fun c hc hnc ↦ by
    have hc' : 2 * |c 1| ≤ c 0 := hc
    have hnc' : 2 * |-c 1| ≤ -c 0 := hnc
    rw [abs_neg] at hnc'
    have hc0 : c 0 = 0 := by linarith [abs_nonneg (c 1)]
    have hc1 : c 1 = 0 := abs_eq_zero.mp (le_antisymm (by linarith) (abs_nonneg _))
    ext i; fin_cases i
    · exact hc0
    · exact hc1
  have hsur_id : exactSurjectionBound (ContinuousLinearMap.id ℝ E) = 1 := by
    refine le_antisymm ?_ ?_
    · rw [exactSurjectionBound_def]
      refine sSup_le ?_
      rintro _ ⟨η, hη, hsub, rfl⟩
      let e₀ : E := WithLp.toLp 2 ![1, 0]
      have he₀_norm : ‖e₀‖ = 1 := by
        rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
        simp [e₀]
      have hmem : η • e₀ ∈ closedBall (0 : E) η := by
        rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg hη.le, he₀_norm, mul_one]
      obtain ⟨x, hx, hxeq⟩ := hsub hmem
      have hnorm : η = ‖x‖ := by
        calc η = ‖η • e₀‖ := by rw [norm_smul, Real.norm_of_nonneg hη.le, he₀_norm, mul_one]
          _ = ‖x‖ := by simpa using congrArg norm hxeq.symm
      exact ENNReal.ofReal_le_one.mpr (hnorm.trans_le (mem_closedBall_zero_iff.mp hx))
    · exact ENNReal.ofReal_one ▸ ofReal_le_exactSurjectionBound zero_lt_one fun y hy ↦ ⟨y, hy, rfl⟩
  have hsur : (⨅ Λ ∈ G, exactSurjectionBound Λ) = 1 := by simp [G, hsur_id]
  let v₀ : E := WithLp.toLp 2 ![1, 0]
  have hv₀_norm : ‖v₀‖ = 1 := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
    simp [v₀]
  have hsqrt5_pos : 0 < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
  have hr₀_pos : 0 < 1 / Real.sqrt 5 := by positivity
  have hball_sub_C : closedBall v₀ (1 / Real.sqrt 5) ⊆ C := fun z hz ↦ by
    rw [mem_closedBall, dist_eq_norm] at hz
    have hsq : ‖z - v₀‖ ^ 2 ≤ (1 / Real.sqrt 5) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hz 2
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at hsq
    have hcoord0 : (z - v₀) 0 = z 0 - 1 := by
      change z 0 - v₀ 0 = z 0 - 1; simp [v₀]
    have hcoord1 : (z - v₀) 1 = z 1 := by
      change z 1 - v₀ 1 = z 1; simp [v₀]
    rw [Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs, hcoord0, hcoord1, one_div, inv_pow,
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)] at hsq
    have hexp : (z 0 - 1) ^ 2 + z 1 ^ 2 = (z 0 - 1) ^ 2 + |z 1| ^ 2 := by rw [sq_abs]
    rw [hexp] at hsq
    change 2 * |z 1| ≤ z 0
    have hquad : 0 ≤ (2 * (z 0 - 1) + |z 1|) ^ 2 := sq_nonneg _
    nlinarith
  have hint : (interior (⋂ Λ ∈ G, Λ ⁻¹' C)).Nonempty := by
    have hpre : (⋂ Λ ∈ G, Λ ⁻¹' C) = C := by ext z; simp [G]
    rw [hpre]
    exact ⟨v₀, mem_interior.mpr ⟨ball v₀ (1 / Real.sqrt 5),
      ball_subset_closedBall.trans hball_sub_C, isOpen_ball, mem_ball_self hr₀_pos⟩⟩
  have hsub_G : closedBall v₀ (1 / Real.sqrt 5) ⊆ ⋂ Λ ∈ G, Λ ⁻¹' C := by
    intro z hz; simp only [G, mem_iInter, mem_singleton_iff, forall_eq]
    exact hball_sub_C hz
  have hlow : ENNReal.ofReal (1 + 1 / Real.sqrt 5) ≤ exactCIncreaseBound (fanMap G) C 0 := by
    have hge := exactCIncreaseBound_fanMap_ge hCcone hv₀_norm hr₀_pos hsub_G (by simp [hsur]) 0
    rwa [hsur, one_mul, ← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one hr₀_pos.le] at hge
  have hup : exactCIncreaseBound (fanMap G) C 0 ≤ ENNReal.ofReal (1 + 1 / Real.sqrt 5) := by
    rw [exactCIncreaseBound_def]
    refine sSup_le ?_
    rintro _ ⟨α, hα, rfl⟩
    refine ENNReal.ofReal_le_ofReal ?_
    obtain ⟨hα1, δ, hδ, Hstep⟩ := isMetricallyCIncreasingAtWith_iff.mp hα
    obtain ⟨u, hu_ball, hu_inc⟩ := Hstep δ hδ le_rfl
    rw [mem_closedBall_zero_iff] at hu_ball
    let sgn : ℝ := if 0 ≤ u 1 then 1 else -1
    have hsgn_abs : sgn * u 1 = |u 1| := by
      dsimp [sgn]; split_ifs with h
      · rw [one_mul, abs_of_nonneg h]
      · rw [neg_one_mul, abs_of_neg (lt_of_not_ge h)]
    have hsgn_sq : sgn ^ 2 = 1 := by dsimp [sgn]; split_ifs <;> norm_num
    let ν : E := WithLp.toLp 2 ![-1 / Real.sqrt 5, sgn * 2 / Real.sqrt 5]
    have hν_norm : ‖ν‖ = 1 := by
      rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
      have hcalc : ‖ν 0‖ ^ 2 + ‖ν 1‖ ^ 2 = 1 := by
        have h0 : ν 0 = -1 / Real.sqrt 5 := by simp [ν]
        have h1 : ν 1 = sgn * 2 / Real.sqrt 5 := by simp [ν]
        rw [Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs, h0, h1, div_pow, div_pow,
          mul_pow, hsgn_sq, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]
        norm_num
      rw [hcalc, Real.sqrt_one]
    have hν_C : ∀ c ∈ C, ⟪ν, c⟫ ≤ 0 := fun c hc ↦ by
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
      have h0 : ν 0 = -1 / Real.sqrt 5 := by simp [ν]
      have h1 : ν 1 = sgn * 2 / Real.sqrt 5 := by simp [ν]
      simp only [star_trivial, h0, h1]
      have hc' : 2 * |c 1| ≤ c 0 := hc
      have hle_abs : c 1 * (sgn * 2 / Real.sqrt 5) ≤ 2 * |c 1| / Real.sqrt 5 := by
        have hs : sgn * c 1 ≤ |c 1| := by
          dsimp [sgn]; split_ifs
          · simpa using le_abs_self (c 1)
          · simpa using neg_le_abs (c 1)
        calc c 1 * (sgn * 2 / Real.sqrt 5) = 2 * (sgn * c 1) / Real.sqrt 5 := by ring
          _ ≤ 2 * |c 1| / Real.sqrt 5 := by gcongr
      have hdiv : c 0 * (-1 / Real.sqrt 5) + 2 * |c 1| / Real.sqrt 5 =
          (2 * |c 1| - c 0) / Real.sqrt 5 := by ring
      linarith [div_nonpos_of_nonpos_of_nonneg (by linarith : 2 * |c 1| - c 0 ≤ 0) hsqrt5_pos.le]
    have hν_u : -δ / Real.sqrt 5 ≤ ⟪ν, u⟫ := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
      have h0 : ν 0 = -1 / Real.sqrt 5 := by simp [ν]
      have h1 : ν 1 = sgn * 2 / Real.sqrt 5 := by simp [ν]
      simp only [star_trivial, h0, h1]
      have hu0_le : u 0 ≤ ‖u‖ :=
        (le_abs_self _).trans (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le u 0)
      have hcalc : u 0 * (-1 / Real.sqrt 5) + u 1 * (sgn * 2 / Real.sqrt 5) =
          (-u 0 + 2 * |u 1|) / Real.sqrt 5 := by
        calc u 0 * (-1 / Real.sqrt 5) + u 1 * (sgn * 2 / Real.sqrt 5)
            = (-u 0 + 2 * (sgn * u 1)) / Real.sqrt 5 := by ring
          _ = (-u 0 + 2 * |u 1|) / Real.sqrt 5 := by rw [hsgn_abs]
      rw [hcalc]
      exact div_le_div_of_nonneg_right (by linarith [abs_nonneg (u 1), hu0_le, hu_ball])
        hsqrt5_pos.le
    have hfan_u : fanMap G u = {u} := by ext z; simp [fanMap_def, G, eq_comm]
    have hfan_0 : fanMap G 0 = {0} := by ext z; simp [fanMap_def, G]
    let y : E := u + (α * δ) • ν
    have hy_mem : y ∈ closedEnlargement (fanMap G u) (α * δ) := by
      rw [hfan_u, closedEnlargement_singleton, mem_closedBall, dist_eq_norm]
      simp [y, norm_smul, Real.norm_of_nonneg (mul_pos (zero_lt_one.trans hα1) hδ).le, hν_norm]
    have hy_rhs := hu_inc hy_mem
    have hzero_add_C : ({(0 : E)} : Set E) + C = C := by simp
    rw [hfan_0, hzero_add_C] at hy_rhs
    have hinf_le : Metric.infEDist y C ≤ ENNReal.ofReal δ :=
      (mem_closedEnlargement_iff.mp hy_rhs).2
    have hC_ne : C.Nonempty := ⟨0, by simp [C]⟩
    have hdist_le : Metric.infDist y C ≤ δ := by
      rw [Metric.infDist]
      exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hinf_le).trans_eq
        (ENNReal.toReal_ofReal hδ.le)
    have hinner_yc : ⟪ν, y⟫ ≤ δ := le_of_forall_pos_lt_add fun ε hε ↦ by
      obtain ⟨c', hc', hyc'⟩ := (Metric.infDist_lt_iff hC_ne).mp
        (by linarith : Metric.infDist y C < δ + ε)
      rw [dist_eq_norm] at hyc'
      have hsplit : ⟪ν, y⟫ = ⟪ν, c'⟫ + ⟪ν, y - c'⟫ := by rw [← inner_add_right, add_sub_cancel]
      have hyc_bd : ⟪ν, y - c'⟫ ≤ ‖y - c'‖ :=
        (le_abs_self _).trans (by simpa [hν_norm, one_mul] using abs_real_inner_le_norm ν (y - c'))
      linarith [hν_C c' hc']
    have hinner_expand : ⟪ν, y⟫ = ⟪ν, u⟫ + α * δ := by
      simp [y, inner_add_right, inner_smul_right, hν_norm]
    have hmul : (-1 / Real.sqrt 5 + α) * δ ≤ 1 * δ := by
      have : -δ / Real.sqrt 5 + α * δ ≤ δ := by linarith
      calc (-1 / Real.sqrt 5 + α) * δ = -δ / Real.sqrt 5 + α * δ := by ring
        _ ≤ δ := this
        _ = 1 * δ := (one_mul δ).symm
    have hle1 : -(1 / Real.sqrt 5) + α ≤ 1 := by
      have h := le_of_mul_le_mul_right hmul hδ
      rwa [neg_div] at h
    linarith
  have heq : exactCIncreaseBound (fanMap G) C 0 = ENNReal.ofReal (1 + 1 / Real.sqrt 5) :=
    le_antisymm hup hlow
  have hlt2 : exactCIncreaseBound (fanMap G) C 0 < 2 := by
    rw [heq, show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num]
    refine (ENNReal.ofReal_lt_ofReal_iff zero_lt_two).mpr ?_
    have hgt1 : 1 < Real.sqrt 5 := by
      rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one (by norm_num)
    have : 1 / Real.sqrt 5 < 1 := (div_lt_one hsqrt5_pos).mpr hgt1
    linarith
  exact ⟨hCcl, hCconv, hCcone, hCpointed, hsur, hint, heq, hlt2⟩

end CIncreasingExamples

/-! ### Section 2.3: $C$-Concavity, Separable Fans, Convex Feasible Map, and Selection Theorem -/

section CConcavityAndSelection

/-- **Example 2.5 (`\label{ex:Cconcgomega}`, `main.tex` lines 577–615)**:
(1) if $g_i : X \to \mathbb{R}$ is concave on $X$ for each $i \in \mathrm{Fin}\,m$, then
$g(x) := (g_1(x), \dots, g_m(x))$ is $\mathbb{R}^m_+$-concave as a single-valued map;
(2) for any family $g : \Omega \to X \to Y$ that is $C$-concave in $x$ for every
$\omega \in \Omega$, $G_{g, \Omega}(x) := \{g(\omega, x) : \omega \in \Omega\}$ is $C$-concave;
(3) in particular $x \mapsto h(x) + C$ is $C$-concave whenever $h : X \to Y$ is $C$-concave, and
every fan $H_{\mathcal{G}}$ (`fanMap G`) is $C$-concave for every cone $C$ containing $0$. -/
theorem example_2_5_coordwise_concave_and_family :
    (∀ {X : Type*} [AddCommGroup X] [Module ℝ X] {m : ℕ}
      {g : Fin m → X → ℝ}, (∀ i, ConcaveOn ℝ Set.univ (g i)) →
      IsCConcaveMap (fun x : X ↦ WithLp.toLp 2 (fun i ↦ g i x)) (nonnegOrthant m)) ∧
    (∀ {X Y Ω : Type*} [AddCommGroup X] [Module ℝ X] [AddCommGroup Y] [Module ℝ Y]
      {C : Set Y} {g : Ω → X → Y},
      (∀ ω, IsCConcaveMap (g ω) C) → IsCConcave (fun x ↦ (fun ω ↦ g ω x) '' Set.univ) C) ∧
    (∀ {X Y : Type*} [AddCommGroup X] [Module ℝ X] [AddCommGroup Y] [Module ℝ Y]
      {C : Set Y} {h : X → Y}, (0 : Y) ∈ C → Convex ℝ C →
      (∀ t : ℝ, 0 ≤ t → ∀ c ∈ C, t • c ∈ C) → IsCConcaveMap h C →
      IsCConcave (fun x ↦ {h x} + C) C) ∧
    (∀ {X Y : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]
      [SeminormedAddCommGroup Y] [NormedSpace ℝ Y] (G : Set (X →L[ℝ] Y)) {C : Set Y},
      (0 : Y) ∈ C → IsCConcave (fanMap G) C) := by
  refine ⟨?_, ?_, ?_, fun G _ hC0 ↦ isCConcave_fanMap G hC0⟩
  · intro X _ _ m g hg
    rw [isCConcaveMap_iff_sub_mem]
    intro x₁ x₂ t ht0 ht1 i
    change 0 ≤ g i (t • x₁ + (1 - t) • x₂) - (t * g i x₁ + (1 - t) * g i x₂)
    exact sub_nonneg.mpr
      ((hg i).2 (mem_univ x₁) (mem_univ x₂) ht0 (sub_nonneg.mpr ht1) (add_sub_cancel t 1))
  · intro X Y Ω _ _ _ _ C g hg
    exact IsCConcave.image_family (g := fun x ω ↦ g ω x) (Ω₀ := Set.univ) fun ω _ ↦ hg ω
  · intro X Y _ _ _ _ C h hC0 hCconv hCcone hh
    exact hh.isCConcave_add_cone hCconv hC0 hCcone

/-- **Separable fan (`main.tex` Example 2.6, lines 617–643)**: for an indexed family
$A : \iota \to \mathrm{Set}\,Y$ on a finite index type $\iota$,
$H_{\mathcal{A}}(x) := \sum_{i} x_i A_i$. -/
def separableFanMap {ι Y : Type*} [Fintype ι] [AddCommMonoid Y] [Module ℝ Y]
    (A : ι → Set Y) (x : ι → ℝ) : Set Y :=
  ∑ i : ι, x i • A i

lemma separableFanMap_def {ι Y : Type*} [Fintype ι] [AddCommMonoid Y] [Module ℝ Y]
    (A : ι → Set Y) (x : ι → ℝ) :
    separableFanMap A x = ∑ i : ι, x i • A i := by rfl

/-- **Example 2.6 (`main.tex` lines 617–643)**: when each $A_i \subseteq Y$ ($i \in \iota$,
$\iota$ finite) is nonempty, convex, and compact, the separable fan
$H_{\mathcal{A}}(x) = \sum_i x_i A_i$ has nonempty, convex, compact values, satisfies
$H_{\mathcal{A}}(t x) = t H_{\mathcal{A}}(x)$ for $t > 0$ and
$H_{\mathcal{A}}(x + z) \subseteq H_{\mathcal{A}}(x) + H_{\mathcal{A}}(z)$, and is $C$-concave
with respect to every convex cone $C \subseteq Y$ ($0 \in C$). -/
theorem example_2_6_separable_fan {ι Y : Type*} [Fintype ι] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {A : ι → Set Y} (hAne : ∀ i, (A i).Nonempty) (hAconv : ∀ i, Convex ℝ (A i))
    (hAcpt : ∀ i, IsCompact (A i)) :
    (∀ x : ι → ℝ, (separableFanMap A x).Nonempty ∧ Convex ℝ (separableFanMap A x) ∧
      IsCompact (separableFanMap A x)) ∧
    (∀ (t : ℝ), 0 < t → ∀ x : ι → ℝ, separableFanMap A (t • x) = t • separableFanMap A x) ∧
    (∀ x z : ι → ℝ, separableFanMap A (x + z) ⊆ separableFanMap A x + separableFanMap A z) ∧
    (∀ {C : Set Y}, (0 : Y) ∈ C → Convex ℝ C → (∀ t : ℝ, 0 ≤ t → ∀ c ∈ C, t • c ∈ C) →
      IsCConcave (separableFanMap A) C) := by
  classical
  have hsum_props : ∀ (s : Finset ι) (x : ι → ℝ),
      (∑ i ∈ s, x i • A i).Nonempty ∧ Convex ℝ (∑ i ∈ s, x i • A i) ∧
        IsCompact (∑ i ∈ s, x i • A i) := by
    intro s x
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      exact ⟨⟨0, rfl⟩, convex_singleton 0, isCompact_singleton⟩
    | @insert i s hi ih =>
      rw [Finset.sum_insert hi]
      exact ⟨((hAne i).smul_set).add ih.1, ((hAconv i).smul (x i)).add ih.2.1,
        ((hAcpt i).image (continuous_const.smul continuous_id)).add ih.2.2⟩
  have hsmul : ∀ (t : ℝ), 0 < t → ∀ x : ι → ℝ,
      separableFanMap A (t • x) = t • separableFanMap A x := by
    intro t _ x
    rw [separableFanMap_def, separableFanMap_def]
    have hstep : ∀ s : Finset ι, ∑ i ∈ s, (t * x i) • A i = t • ∑ i ∈ s, x i • A i := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | @insert i s hi ih =>
        rw [Finset.sum_insert hi, Finset.sum_insert hi, smul_add, ← ih, ← smul_smul]
    exact hstep Finset.univ
  have hsubadd : ∀ x z : ι → ℝ,
      separableFanMap A (x + z) ⊆ separableFanMap A x + separableFanMap A z := by
    intro x z
    rw [separableFanMap_def, separableFanMap_def, separableFanMap_def]
    have hstep : ∀ s : Finset ι,
        ∑ i ∈ s, (x i + z i) • A i ⊆ (∑ i ∈ s, x i • A i) + ∑ i ∈ s, z i • A i := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | @insert i s hi ih =>
        rw [Finset.sum_insert hi, Finset.sum_insert hi, Finset.sum_insert hi]
        have h1 : (x i + z i) • A i ⊆ x i • A i + z i • A i := by
          rintro _ ⟨a, ha, rfl⟩
          exact ⟨x i • a, Set.smul_mem_smul_set ha, z i • a, Set.smul_mem_smul_set ha,
            (add_smul (x i) (z i) a).symm⟩
        intro y hy
        obtain ⟨u, hu, v, hv, rfl⟩ := Set.mem_add.mp hy
        obtain ⟨u₁, hu₁, u₂, hu₂, rfl⟩ := h1 hu
        obtain ⟨v₁, hv₁, v₂, hv₂, rfl⟩ := ih hv
        exact ⟨u₁ + v₁, Set.add_mem_add hu₁ hv₁, u₂ + v₂, Set.add_mem_add hu₂ hv₂, by ac_rfl⟩
    exact hstep Finset.univ
  refine ⟨fun x ↦ hsum_props Finset.univ x, hsmul, hsubadd, ?_⟩
  intro C hC0 hCconv hCcone
  have hcoord : ∀ i : ι, IsCConcave (fun x : ι → ℝ ↦ x i • A i) C := fun i ↦ by
    rw [isCConcave_iff]
    intro x₁ x₂ t _ _
    rintro _ ⟨y, hy, rfl⟩
    dsimp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have hrew : (t * x₁ i + (1 - t) * x₂ i) • y = t • (x₁ i • y) + (1 - t) • (x₂ i • y) + 0 := by
      simp [add_smul, mul_smul]
    rw [hrew]
    exact Set.add_mem_add
      (Set.add_mem_add (Set.smul_mem_smul_set (Set.smul_mem_smul_set hy))
        (Set.smul_mem_smul_set (Set.smul_mem_smul_set hy))) hC0
  have hsum_conc : ∀ s : Finset ι, IsCConcave (fun x : ι → ℝ ↦ ∑ i ∈ s, x i • A i) C := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      rw [isCConcave_iff]; intro x₁ x₂ t _ _ y hy
      simp only [Finset.sum_empty, Set.mem_zero] at hy; subst hy
      exact ⟨0, by simp, 0, hC0, zero_add 0⟩
    | @insert i s hi ih =>
      have hadd := isCConcave_add (hcoord i) ih hCconv hCcone
      simpa only [Finset.sum_insert hi] using hadd
  rw [show separableFanMap A = fun x : ι → ℝ ↦ ∑ i : ι, x i • A i from
    funext (separableFanMap_def A)]
  exact hsum_conc Finset.univ

/-- **Proposition 2.7 (`\label{pro:FRegconv}`, `main.tex` lines 650–676)**: if
$F : P \times X \rightrightarrows Y$ is $C$-concave for a convex cone $C \subseteq Y$, then the
feasible-region mapping $\mathsf{R}(p) = F^{+1}(p, \cdot)(C)$ is a convex set-valued mapping:
$\mathrm{gph}\,\mathsf{R}$ is convex in $P \times X$, every value $\mathsf{R}(p)$ is convex in $X$,
and $t\,\mathsf{R}(p_1) + (1 - t)\,\mathsf{R}(p_2) \subseteq \mathsf{R}(t p_1 + (1 - t) p_2)$ for
all $p_1, p_2 \in P$ and $t \in [0, 1]$. -/
theorem prop_2_7_feasibleRegion_convex {P X Y : Type*} [AddCommGroup P] [Module ℝ P]
    [AddCommGroup X] [Module ℝ X] [AddCommGroup Y] [Module ℝ Y]
    {F : P → X → Set Y} {C : Set Y} (hCconv : Convex ℝ C)
    (hCcone : ∀ t : ℝ, 0 ≤ t → ∀ c ∈ C, t • c ∈ C)
    (hF : IsCConcave (fun q : P × X ↦ F q.1 q.2) C) :
    Convex ℝ (SetValuedMap.graph (feasibleRegion F C)) ∧
    (∀ p : P, Convex ℝ (feasibleRegion F C p)) ∧
    (∀ (p₁ p₂ : P) {t : ℝ}, 0 ≤ t → t ≤ 1 →
      t • feasibleRegion F C p₁ + (1 - t) • feasibleRegion F C p₂ ⊆
        feasibleRegion F C (t • p₁ + (1 - t) • p₂)) := by
  have hF_slice : ∀ p : P, IsCConcave (F p) C := fun p ↦ by
    rw [isCConcave_iff]
    intro x₁ x₂ t ht0 ht1
    have h := (isCConcave_iff.mp hF) (p, x₁) (p, x₂) t ht0 ht1
    have hp : t • p + (1 - t) • p = p := by rw [← add_smul, add_sub_cancel, one_smul]
    simpa [hp] using h
  have hgr : Convex ℝ (SetValuedMap.graph (feasibleRegion F C)) :=
    IsCConcave.convex_graph_core hF hCconv hCcone
  have hslice : ∀ p : P, Convex ℝ (feasibleRegion F C p) :=
    fun p ↦ (hF_slice p).convex_core_slice hCconv hCcone
  refine ⟨hgr, hslice, fun p₁ p₂ t ht0 ht1 ↦ ?_⟩
  rintro _ ⟨u₁, ⟨x₁, hx₁, rfl⟩, u₂, ⟨x₂, hx₂, rfl⟩, rfl⟩
  have hg₁ : (p₁, x₁) ∈ SetValuedMap.graph (feasibleRegion F C) :=
    SetValuedMap.mem_graph_iff.mpr hx₁
  have hg₂ : (p₂, x₂) ∈ SetValuedMap.graph (feasibleRegion F C) :=
    SetValuedMap.mem_graph_iff.mpr hx₂
  exact SetValuedMap.mem_graph_iff.mp (hgr hg₁ hg₂ ht0 (sub_nonneg.mpr ht1) (add_sub_cancel t 1))

/-- **Theorem 2.8 (`\label{thm:cselectFreg}`, `main.tex` lines 691–720)**:
under (i) pointwise $C$-boundedness $\exists \hat{x}_p$ with $F(p, \hat{x}_p)$ $C$-bounded,
(ii) slicewise lower semicontinuity of $F(p, \cdot)$, (iii) slicewise $C$-concavity of
$F(p, \cdot)$, (iv) Hausdorff $C$-upper semicontinuity of $F(\cdot, x)$ on $P$, and
(v) $\alpha_F > 1$, we have $\mathrm{dom}\,\mathsf{R} = P$ ($\mathsf{R}(p)$ nonempty, closed, and
convex for every $p \in P$), $\mathsf{R}$ is lower semicontinuous and admits a continuous selection
$\mathsf{s} : P \to X$, and for every $\alpha \in (1, \alpha_F)$ and $(p, x) \in P \times X$,
$\mathrm{dist}(x, \mathsf{R}(p)) \le \mathrm{exc}(F(p, x); C) / (\alpha - 1)$. -/
theorem thm_2_8_continuous_selection_and_global_error_bound {P X Y : Type*} [MetricSpace P]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {F : P → X → Set Y} {C : Set Y} (hC0 : (0 : Y) ∈ C) (hCclosed : IsClosed C)
    (hCconv : Convex ℝ C) (hCcone : ∀ t : ℝ, 0 ≤ t → ∀ c ∈ C, t • c ∈ C)
    (hCbd : ∀ p : P, ∃ xHat : X, IsCBounded C (F p xHat))
    (hFlhc : ∀ p : P, LowerHemicontinuous (F p))
    (hFconc : ∀ p : P, IsCConcave (F p) C)
    (hFcusc : ∀ x : X, IsHausdorffCUSC (fun p ↦ F p x) C)
    (hinc : 1 < problemCIncreaseInf F C) :
    (∀ p : P, (feasibleRegion F C p).Nonempty ∧ IsClosed (feasibleRegion F C p) ∧
      Convex ℝ (feasibleRegion F C p)) ∧
    LowerHemicontinuous (feasibleRegion F C) ∧
    (∃ s : P → X, Continuous s ∧ ∀ p : P, s p ∈ feasibleRegion F C p) ∧
    (∀ α : ℝ, 1 < α → ENNReal.ofReal α < problemCIncreaseInf F C → ∀ (p : P) (x : X),
      Metric.infEDist x (feasibleRegion F C p) ≤
        eExcess (F p x) C / ENNReal.ofReal (α - 1)) := by
  obtain ⟨hne, hcl, hcv, hEB, hlhc, hsel⟩ :=
    parametric_global_error_bound_and_continuous_selection
      hC0 hCclosed hCconv hCcone hCbd hFlhc hFconc hFcusc hinc
  exact ⟨fun p ↦ ⟨hne p, hcl p, hcv p⟩, hlhc, hsel, hEB⟩

end CConcavityAndSelection

end Papers.arxiv_2412_04155
