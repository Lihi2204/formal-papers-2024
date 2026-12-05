module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yao Yao, Qihang Lin, and Tianbao Yang,
   "A Note on Complexity for Two Classes of Structured Non-Smooth Non-Convex Compositional
   Optimization", arXiv:2411.14342 (v1), https://arxiv.org/abs/2411.14342. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5
   of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import PaperLib.Optimization.VariationalAnalysis.Coderivative
public import Papers.arxiv_2411_14342.MoreauProximal

import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-!
# Smoothing Compositional Gradient Method for Non-Smooth Compositional Optimization

This module formalizes Section 4 of Yao, Lin, and Yang (`arXiv:2411.14342v1`), analyzing the
Smoothing Compositional Gradient Method (SCGM) for minimizing `f(x) = h(g(x))`, where `h : F → ℝ`
is globally `L_h`-Lipschitz continuous and bounded below, and `g : E → F` is `L_g`-Lipschitz,
`C¹`-smooth with `β`-Lipschitz Fréchet derivative, and bounded in norm by `C_g`.

## Main declarations

- `Papers.arxiv_2411_14342.IsCompositionalObj`: structural assumptions on
  `h` and `g`.
- `Papers.arxiv_2411_14342.smul_sub_mem_realLimitingSubdiff_proximal` and
  `Papers.arxiv_2411_14342.mem_proximal_resolvent_set`: proximal Fermat and resolvent inclusions.
- `Papers.arxiv_2411_14342.compositionalSupVal`, `Papers.arxiv_2411_14342.proximalBoundConst`,
  and `Papers.arxiv_2411_14342.norm_le_proximalBoundConst_of_mem_realProximalSet`: uniform norm
  bound `‖v‖ ≤ C_v` for proximal points `v ∈ prox_{μ h}(g(x))`.
- `Papers.arxiv_2411_14342.realMoreauEnvelope_comp_le_quadratic`: quadratic majorization of the
  composed Moreau envelope `u ↦ h_μ(g(u))`.
- `Papers.arxiv_2411_14342.adjoint_fderiv_image_realFrechetSubdiff_subset` and
  `Papers.arxiv_2411_14342.realLimitingSubdiff_comp_subset_adjoint_fderiv_image`: Fréchet and
  limiting subdifferential chain rules for `h ∘ g`.
- `Papers.arxiv_2411_14342.goldsteinBallSubdiff`,
  `Papers.arxiv_2411_14342.IsChainRuleStationary`, and
  `Papers.arxiv_2411_14342.IsStochasticChainRuleStationary`: deterministic and stochastic
  chain-rule `(δ, ε)`-stationarity.
- `Papers.arxiv_2411_14342.IsSCGMIterates`,
  `Papers.arxiv_2411_14342.scgm_stochastic_stationary`, and
  `Papers.arxiv_2411_14342.scgm_stochastic_stationary_paper_const`: SCGM iterates and
  `O(1 / (δ * ε²))` iteration complexity guarantee (Algorithm 1 & Theorem 4.7).

## Source correspondence

Anchored to Yao Yao, Qihang Lin, and Tianbao Yang, *A Note on Complexity for Two Classes of
Structured Non-Smooth Non-Convex Compositional Optimization*, `arXiv:2411.14342v1`, Section 4
(`Outer Function with Easy Mapping`, lines 175–416):

- `\label{asm:comp}` (lines 177–192): `IsCompositionalObj`.
- `\label{lemma1}` (lines 209–215): `mem_proximal_resolvent_set`,
  `smul_sub_mem_realLimitingSubdiff_proximal`.
- `\label{lemma2}` (lines 217–242): `compositionalSupVal`, `proximalBoundConst`,
  `bddAbove_range_comp_of_isCompositionalObj`, `norm_le_proximalBoundConst_of_mem_realProximalSet`.
- `\label{thm:chainrule}` (lines 247–253): `adjoint_fderiv_image_realFrechetSubdiff_subset`,
  `realFrechetSubdiff_comp_subset_realLimitingSubdiff`,
  `realLimitingSubdiff_comp_subset_adjoint_fderiv_image`.
- `\label{def1}` and Remark 4.6 (lines 266–284): `goldsteinBallSubdiff`, `IsChainRuleStationary`,
  `IsStochasticChainRuleStationary`, `isChainRuleStationary_of_exists_ball_subdiff`.
- `\label{alg:spgm}` and Theorem 4.7 (lines 294–412): `IsSCGMIterates`,
  `isMinimizer_scgmSubproblem`, `exists_scgmIterates`, `scgm_stochastic_stationary`,
  `scgm_stochastic_stationary_paper_const`.

## Formalization Notes

In `arXiv:2411.14342v1`, equation `(13)` (`\eqref{eqn:G}`, line 335) and Theorem 4.7 (line 310)
write `C_v L_g` in the quadratic remainder coefficient `C = L_g^2 + β C_g + C_v L_g`, whereas the
quadratic Taylor remainder `‖g(u) - g(x_k) - ∇g(x_k)(u - x_k)‖ ≤ (β / 2) ‖u - x_k‖²` yields
`C_v β`, i.e., `C = L_g^2 + β (C_g + C_v)`. Both the unconditional theorem with
`C = L_g^2 + β (C_g + C_v)` and the corollary with `L_g^2 + β C_g + C_v L_g` under `β ≤ L_g` are
established below.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology InnerProductSpace

namespace Papers.arxiv_2411_14342

/-! ### 1. Structural Assumptions on the Compositional Objective -/

section CompositionalAssumptions

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- Structural assumption for the compositional objective `f(x) = h(g(x))`:
`h : F → ℝ` is `L_h`-Lipschitz continuous and bounded below by `h_inf`, and `g : E → F` is
`L_g`-Lipschitz continuous, `C¹`-smooth with `β`-Lipschitz Fréchet derivative, and bounded in
norm by `C_g`. -/
@[expose] def IsCompositionalObj (h : F → ℝ) (g : E → F) (L_h h_inf L_g β C_g : ℝ) : Prop :=
  (0 ≤ L_h ∧ (∀ y₁ y₂, |h y₁ - h y₂| ≤ L_h * ‖y₁ - y₂‖) ∧ (∀ y, h_inf ≤ h y)) ∧
  (0 ≤ L_g ∧ (∀ x₁ x₂, ‖g x₁ - g x₂‖ ≤ L_g * ‖x₁ - x₂‖) ∧ ContDiff ℝ 1 g) ∧
  (0 ≤ β ∧ (∀ x₁ x₂, ‖fderiv ℝ g x₁ - fderiv ℝ g x₂‖ ≤ β * ‖x₁ - x₂‖)) ∧
  (0 ≤ C_g ∧ (∀ x, ‖g x‖ ≤ C_g))

/-- Definitional unfolding of `IsCompositionalObj`. -/
theorem isCompositionalObj_def (h : F → ℝ) (g : E → F) (L_h h_inf L_g β C_g : ℝ) :
    IsCompositionalObj h g L_h h_inf L_g β C_g =
      ((0 ≤ L_h ∧ (∀ y₁ y₂, |h y₁ - h y₂| ≤ L_h * ‖y₁ - y₂‖) ∧ (∀ y, h_inf ≤ h y)) ∧
      (0 ≤ L_g ∧ (∀ x₁ x₂, ‖g x₁ - g x₂‖ ≤ L_g * ‖x₁ - x₂‖) ∧ ContDiff ℝ 1 g) ∧
      (0 ≤ β ∧ (∀ x₁ x₂, ‖fderiv ℝ g x₁ - fderiv ℝ g x₂‖ ≤ β * ‖x₁ - x₂‖)) ∧
      (0 ≤ C_g ∧ (∀ x, ‖g x‖ ≤ C_g))) := rfl

@[simp, grind =]
theorem isCompositionalObj_iff {h : F → ℝ} {g : E → F} {L_h h_inf L_g β C_g : ℝ} :
    IsCompositionalObj h g L_h h_inf L_g β C_g ↔
      (0 ≤ L_h ∧ (∀ y₁ y₂, |h y₁ - h y₂| ≤ L_h * ‖y₁ - y₂‖) ∧ (∀ y, h_inf ≤ h y)) ∧
      (0 ≤ L_g ∧ (∀ x₁ x₂, ‖g x₁ - g x₂‖ ≤ L_g * ‖x₁ - x₂‖) ∧ ContDiff ℝ 1 g) ∧
      (0 ≤ β ∧ (∀ x₁ x₂, ‖fderiv ℝ g x₁ - fderiv ℝ g x₂‖ ≤ β * ‖x₁ - x₂‖)) ∧
      (0 ≤ C_g ∧ (∀ x, ‖g x‖ ≤ C_g)) := Iff.rfl

/-- Global continuity of the outer objective `h` under `IsCompositionalObj`. -/
theorem IsCompositionalObj.continuous_h {h : F → ℝ} {g : E → F} {L_h h_inf L_g β C_g : ℝ}
    (hc : IsCompositionalObj h g L_h h_inf L_g β C_g) :
    Continuous h := by
  rcases isCompositionalObj_iff.1 hc with ⟨⟨hLh, hlip, _⟩, _⟩
  refine (LipschitzWith.of_dist_le_mul (K := L_h.toNNReal) fun y₁ y₂ ↦ ?_).continuous
  rw [Real.dist_eq, dist_eq_norm, Real.coe_toNNReal L_h hLh]
  exact hlip y₁ y₂

end CompositionalAssumptions

/-! ### 2. Proximal Inclusion and Uniform Proximal Norm Bound -/

section ProximalProperties

/-- Proximal limiting-subdifferential inclusion (`\eqref{eqn:lemma1_2}` in `\label{lemma1}`):
if `0 < μ` and `v ∈ realProximalSet h μ (g x)`, then
`(1 / μ) • (g x - v) ∈ realLimitingSubdiff h v`. -/
theorem smul_sub_mem_realLimitingSubdiff_proximal {E F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] {h : F → ℝ} {g : E → F} {μ : ℝ} (hμ : 0 < μ) {x : E} {v : F}
    (hv : v ∈ realProximalSet h μ (g x)) :
    (1 / μ) • (g x - v) ∈ realLimitingSubdiff h v :=
  smul_sub_mem_realLimitingSubdiff_of_mem_realProximalSet hμ hv

/-- Proximal resolvent inclusion (`\eqref{eqn:lemma1_1}` in `\label{lemma1}`): if `0 < μ` and
`v ∈ realProximalSet h μ (g x)`, then `g x ∈ (I + μ ∂h)(v)`. -/
theorem mem_proximal_resolvent_set {E F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {h : F → ℝ} {g : E → F} {μ : ℝ} (hμ : 0 < μ) {x : E} {v : F}
    (hv : v ∈ realProximalSet h μ (g x)) :
    g x ∈ {y : F | ∃ w ∈ realLimitingSubdiff h v, y = v + μ • w} := by
  refine ⟨(1 / μ) • (g x - v), smul_sub_mem_realLimitingSubdiff_proximal hμ hv, ?_⟩
  rw [smul_smul, mul_one_div_cancel hμ.ne', one_smul, add_sub_cancel]

/-- The supremum value `sup_x h(g(x))` of the composed objective over `E`. -/
@[expose] noncomputable def compositionalSupVal {E F : Type*} (h : F → ℝ) (g : E → F) : ℝ :=
  sSup (Set.range (fun x ↦ h (g x)))

/-- Definitional unfolding of `compositionalSupVal`. -/
theorem compositionalSupVal_def {E F : Type*} (h : F → ℝ) (g : E → F) :
    compositionalSupVal h g = sSup (Set.range (fun x ↦ h (g x))) := rfl

/-- The uniform norm upper bound constant `C_v := C_g + √(2 μ (sup_x h(g(x)) - h_inf))` from
`\label{lemma2}`. -/
@[expose] noncomputable def proximalBoundConst {E F : Type*} (h : F → ℝ) (g : E → F)
    (μ h_inf C_g : ℝ) : ℝ :=
  C_g + Real.sqrt (2 * μ * (compositionalSupVal h g - h_inf))

/-- Definitional unfolding of `proximalBoundConst`. -/
theorem proximalBoundConst_def {E F : Type*} (h : F → ℝ) (g : E → F) (μ h_inf C_g : ℝ) :
    proximalBoundConst h g μ h_inf C_g =
      C_g + Real.sqrt (2 * μ * (compositionalSupVal h g - h_inf)) := rfl

section NormedProximalProperties

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- Boundedness above of `Set.range (fun x ↦ h (g x))` under `IsCompositionalObj`. -/
theorem bddAbove_range_comp_of_isCompositionalObj {h : F → ℝ} {g : E → F}
    {L_h h_inf L_g β C_g : ℝ} (hc : IsCompositionalObj h g L_h h_inf L_g β C_g) :
    BddAbove (Set.range (fun x ↦ h (g x))) := by
  rcases isCompositionalObj_iff.1 hc with ⟨⟨hLh, hlip_h, _⟩, _, _, ⟨_, hCg⟩⟩
  refine ⟨|h 0| + L_h * C_g, ?_⟩
  rintro _ ⟨x, rfl⟩
  have h1 : h (g x) - h 0 ≤ L_h * ‖g x‖ := by
    have h0 := (le_abs_self (h (g x) - h 0)).trans (hlip_h (g x) 0)
    simpa using h0
  have h2 : L_h * ‖g x‖ ≤ L_h * C_g := mul_le_mul_of_nonneg_left (hCg x) hLh
  have h3 : h 0 ≤ |h 0| := le_abs_self (h 0)
  linarith

/-- Lower bound `h_inf ≤ compositionalSupVal h g` whenever `IsCompositionalObj` holds and `E` is
nonempty. -/
theorem le_compositionalSupVal_of_isCompositionalObj {h : F → ℝ} {g : E → F}
    {L_h h_inf L_g β C_g : ℝ} (hc : IsCompositionalObj h g L_h h_inf L_g β C_g) (x : E) :
    h_inf ≤ compositionalSupVal h g := by
  rcases isCompositionalObj_iff.1 hc with ⟨⟨_, _, hh_inf⟩, _⟩
  exact (hh_inf (g x)).trans (le_csSup (bddAbove_range_comp_of_isCompositionalObj hc) ⟨x, rfl⟩)

/-- Uniform norm bound: under `IsCompositionalObj h g L_h h_inf L_g β C_g` and
`0 < μ`, every proximal point `v ∈ realProximalSet h μ (g x)` satisfies
`‖v‖ ≤ proximalBoundConst h g μ h_inf C_g`. -/
theorem norm_le_proximalBoundConst_of_mem_realProximalSet {h : F → ℝ} {g : E → F}
    {L_h h_inf L_g β C_g μ : ℝ} (hc : IsCompositionalObj h g L_h h_inf L_g β C_g)
    (hμ : 0 < μ) {x : E} {v : F} (hv : v ∈ realProximalSet h μ (g x)) :
    ‖v‖ ≤ proximalBoundConst h g μ h_inf C_g := by
  have hbdd := bddAbove_range_comp_of_isCompositionalObj hc
  rcases isCompositionalObj_iff.1 hc with ⟨⟨_, _, hh_inf⟩, _, _, ⟨_, hCg⟩⟩
  have hdec := add_norm_sub_sq_le_self_of_mem_realProximalSet hμ hv
  have hsup : h (g x) ≤ compositionalSupVal h g := le_csSup hbdd ⟨x, rfl⟩
  have hpen : (1 / (2 * μ)) * ‖v - g x‖ ^ 2 ≤ compositionalSupVal h g - h_inf := by
    linarith [hh_inf v]
  have hsq : ‖v - g x‖ ^ 2 ≤ 2 * μ * (compositionalSupVal h g - h_inf) := by
    have hmul := mul_le_mul_of_nonneg_left hpen (show (0 : ℝ) ≤ 2 * μ by positivity)
    rwa [show (2 * μ) * ((1 / (2 * μ)) * ‖v - g x‖ ^ 2) = ‖v - g x‖ ^ 2 by field_simp [hμ.ne']]
      at hmul
  have hdiff_le : ‖v - g x‖ ≤ Real.sqrt (2 * μ * (compositionalSupVal h g - h_inf)) := by
    rw [← Real.sqrt_sq (norm_nonneg (v - g x))]
    exact Real.sqrt_le_sqrt hsq
  calc ‖v‖ = ‖(v - g x) + g x‖ := by rw [sub_add_cancel]
    _ ≤ ‖v - g x‖ + ‖g x‖ := norm_add_le _ _
    _ ≤ Real.sqrt (2 * μ * (compositionalSupVal h g - h_inf)) + C_g :=
        add_le_add hdiff_le (hCg x)
    _ = proximalBoundConst h g μ h_inf C_g := by
        rw [proximalBoundConst_def, add_comm]

end NormedProximalProperties

end ProximalProperties

/-! ### 3. Quadratic Majorization of the Composed Moreau Envelope -/

section MoreauQuadraticUpperBound

private lemma norm_sub_sq_sub_norm_sub_sq_inner {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] (v y z : F) :
    ‖v - z‖ ^ 2 - ‖v - y‖ ^ 2 = 2 * ⟪y - v, z - y⟫_ℝ + ‖z - y‖ ^ 2 := by
  have hsplit : v - z = (v - y) - (z - y) := by abel
  rw [hsplit, norm_sub_sq_real, ← neg_sub y v, inner_neg_left]
  ring

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

/-- Quadratic majorization of `u ↦ realMoreauEnvelope h μ (g u)` around `x`: under
`IsCompositionalObj h g L_h h_inf L_g β C_g` and `0 < μ`, for any `u x : E` and any
`v ∈ realProximalSet h μ (g x)`,
`h_μ(g(u)) ≤ h_μ(g(x)) + ⟪(1 / μ) • ∇g(x)† (g(x) - v), u - x⟫ + (C / (2 μ)) ‖u - x‖²`,
where `C = L_g^2 + β * (C_g + proximalBoundConst h g μ h_inf C_g)`. -/
theorem realMoreauEnvelope_comp_le_quadratic {h : F → ℝ} {g : E → F}
    {L_h h_inf L_g β C_g μ : ℝ} (hc : IsCompositionalObj h g L_h h_inf L_g β C_g)
    (hμ : 0 < μ) (u x : E) {v : F} (hv : v ∈ realProximalSet h μ (g x)) :
    realMoreauEnvelope h μ (g u) ≤
      realMoreauEnvelope h μ (g x) +
        ⟪(1 / μ) • ContinuousLinearMap.adjoint (fderiv ℝ g x) (g x - v), u - x⟫_ℝ +
        ((L_g ^ 2 + β * (C_g + proximalBoundConst h g μ h_inf C_g)) / (2 * μ)) * ‖u - x‖ ^ 2 := by
  have hv_bd := norm_le_proximalBoundConst_of_mem_realProximalSet hc hμ hv
  rcases isCompositionalObj_iff.1 hc with
    ⟨⟨_, _, hh_inf⟩, ⟨_, hlip_g, hc1_g⟩, ⟨hβ, hjac_g⟩, ⟨_, hCg⟩⟩
  have h_env_u : realMoreauEnvelope h μ (g u) ≤ h v + (1 / (2 * μ)) * ‖v - g u‖ ^ 2 :=
    realMoreauEnvelope_le_add hμ ⟨h_inf, hh_inf⟩ (g u) v
  have h_env_x : realMoreauEnvelope h μ (g x) = h v + (1 / (2 * μ)) * ‖v - g x‖ ^ 2 :=
    realMoreauEnvelope_eq_of_mem_realProximalSet hμ hv
  set C_v := proximalBoundConst h g μ h_inf C_g
  set r := g u - g x - fderiv ℝ g x (u - x)
  have hr_norm : ‖r‖ ≤ (β / 2) * ‖u - x‖ ^ 2 :=
    norm_sub_fderiv_le_half_mul_norm_sq hc1_g hβ hjac_g u x
  have hgv_norm : ‖g x - v‖ ≤ C_g + C_v :=
    (norm_sub_le (g x) v).trans (add_le_add (hCg x) hv_bd)
  have hgv_nn : 0 ≤ C_g + C_v := (norm_nonneg (g x - v)).trans hgv_norm
  have hinner_split : ⟪g x - v, g u - g x⟫_ℝ =
      ⟪ContinuousLinearMap.adjoint (fderiv ℝ g x) (g x - v), u - x⟫_ℝ + ⟪g x - v, r⟫_ℝ := by
    have hdecomp : g u - g x = fderiv ℝ g x (u - x) + r := by dsimp [r]; abel
    rw [hdecomp, inner_add_right, ContinuousLinearMap.adjoint_inner_left]
  have hrem_inner : ⟪g x - v, r⟫_ℝ ≤ (β * (C_g + C_v) / 2) * ‖u - x‖ ^ 2 := by
    calc ⟪g x - v, r⟫_ℝ ≤ ‖g x - v‖ * ‖r‖ := real_inner_le_norm _ _
      _ ≤ (C_g + C_v) * ((β / 2) * ‖u - x‖ ^ 2) :=
          mul_le_mul hgv_norm hr_norm (norm_nonneg r) hgv_nn
      _ = (β * (C_g + C_v) / 2) * ‖u - x‖ ^ 2 := by ring
  have hg_sq : ‖g u - g x‖ ^ 2 ≤ L_g ^ 2 * ‖u - x‖ ^ 2 := by
    calc ‖g u - g x‖ ^ 2 ≤ (L_g * ‖u - x‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) (hlip_g u x) 2
      _ = L_g ^ 2 * ‖u - x‖ ^ 2 := by ring
  have hdiff : realMoreauEnvelope h μ (g u) - realMoreauEnvelope h μ (g x) ≤
      (1 / (2 * μ)) * (‖v - g u‖ ^ 2 - ‖v - g x‖ ^ 2) := by
    linarith
  have hquad : (1 / (2 * μ)) * (‖v - g u‖ ^ 2 - ‖v - g x‖ ^ 2) =
      ⟪(1 / μ) • ContinuousLinearMap.adjoint (fderiv ℝ g x) (g x - v), u - x⟫_ℝ +
        (1 / μ) * ⟪g x - v, r⟫_ℝ + (1 / (2 * μ)) * ‖g u - g x‖ ^ 2 := by
    rw [norm_sub_sq_sub_norm_sub_sq_inner, hinner_split, real_inner_smul_left]
    field_simp [hμ.ne']
  have hrem_scaled : (1 / μ) * ⟪g x - v, r⟫_ℝ ≤ (β * (C_g + C_v) / (2 * μ)) * ‖u - x‖ ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_left hrem_inner (show (0 : ℝ) ≤ 1 / μ by positivity)
    convert hmul using 1; ring
  have hg_scaled : (1 / (2 * μ)) * ‖g u - g x‖ ^ 2 ≤ (L_g ^ 2 / (2 * μ)) * ‖u - x‖ ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_left hg_sq (show (0 : ℝ) ≤ 1 / (2 * μ) by positivity)
    convert hmul using 1; ring
  have hsum_coeff :
      (β * (C_g + C_v) / (2 * μ)) * ‖u - x‖ ^ 2 + (L_g ^ 2 / (2 * μ)) * ‖u - x‖ ^ 2 =
        ((L_g ^ 2 + β * (C_g + C_v)) / (2 * μ)) * ‖u - x‖ ^ 2 := by ring
  linarith

/-- Quadratic majorization corollary with the paper's constant `L_g^2 + β * C_g + C_v * L_g`
under the regime `β ≤ L_g`. -/
theorem realMoreauEnvelope_comp_le_quadratic_paper_const {h : F → ℝ} {g : E → F}
    {L_h h_inf L_g β C_g μ : ℝ} (hc : IsCompositionalObj h g L_h h_inf L_g β C_g)
    (hμ : 0 < μ) (hβLg : β ≤ L_g) (u x : E) {v : F} (hv : v ∈ realProximalSet h μ (g x)) :
    realMoreauEnvelope h μ (g u) ≤
      realMoreauEnvelope h μ (g x) +
        ⟪(1 / μ) • ContinuousLinearMap.adjoint (fderiv ℝ g x) (g x - v), u - x⟫_ℝ +
        ((L_g ^ 2 + β * C_g + proximalBoundConst h g μ h_inf C_g * L_g) / (2 * μ)) *
          ‖u - x‖ ^ 2 := by
  have hq := realMoreauEnvelope_comp_le_quadratic hc hμ u x hv
  have hv_nn : 0 ≤ proximalBoundConst h g μ h_inf C_g :=
    (norm_nonneg v).trans (norm_le_proximalBoundConst_of_mem_realProximalSet hc hμ hv)
  have hconst : L_g ^ 2 + β * (C_g + proximalBoundConst h g μ h_inf C_g) ≤
      L_g ^ 2 + β * C_g + proximalBoundConst h g μ h_inf C_g * L_g := by
    nlinarith
  have hterm : ((L_g ^ 2 + β * (C_g + proximalBoundConst h g μ h_inf C_g)) / (2 * μ)) *
      ‖u - x‖ ^ 2 ≤
      ((L_g ^ 2 + β * C_g + proximalBoundConst h g μ h_inf C_g * L_g) / (2 * μ)) * ‖u - x‖ ^ 2 :=
    mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right hconst (by positivity)) (sq_nonneg _)
  linarith

end MoreauQuadraticUpperBound

/-! ### 4. Chain Rule and Chain-Rule `(δ, ε)`-Stationarity -/

section ChainRuleAndStationarity

/-- Second inclusion in `\label{thm:chainrule}`: Fréchet subgradients of `h ∘ g` are limiting
subgradients of `h ∘ g`. -/
theorem realFrechetSubdiff_comp_subset_realLimitingSubdiff {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (h : F → ℝ) (g : E → F) (x : E) :
    realFrechetSubdiff (h ∘ g) x ⊆ realLimitingSubdiff (h ∘ g) x :=
  realFrechetSubdiff_subset_realLimitingSubdiff (h ∘ g) x

/-- Fréchet subdifferential chain-rule inclusion (`\label{thm:chainrule}`, first inclusion):
`∇g(x)† \hat{\partial} h(g(x)) ⊆ \hat{\partial}(h ∘ g)(x)` whenever `g` is differentiable at `x`. -/
theorem adjoint_fderiv_image_realFrechetSubdiff_subset {E F : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [CompleteSpace F] {h : F → ℝ} {g : E → F} {x : E} (hg : DifferentiableAt ℝ g x) :
    ContinuousLinearMap.adjoint (fderiv ℝ g x) '' realFrechetSubdiff h (g x) ⊆
      realFrechetSubdiff (h ∘ g) x := by
  rintro _ ⟨w, hw, rfl⟩
  rw [mem_realFrechetSubdiff_iff_eventually] at hw ⊢
  intro ε hε
  set A := fderiv ℝ g x
  let ε₁ : ℝ := ε / (2 * (‖A‖ + 1))
  let ε₂ : ℝ := ε / (2 * (‖w‖ + 1))
  have hε₁ : 0 < ε₁ := div_pos hε (by positivity)
  have hε₂ : 0 < ε₂ := div_pos hε (by positivity)
  have hh_ev : ∀ᶠ z in 𝓝 x,
      h (g x) + ⟪w, g z - g x⟫_ℝ - ε₁ * ‖g z - g x‖ ≤ h (g z) :=
    hg.continuousAt.tendsto.eventually (hw ε₁ hε₁)
  have hrem1_ev : ∀ᶠ z in 𝓝 x, ‖g z - g x - A (z - x)‖ ≤ 1 * ‖z - x‖ := by
    simpa [A, dist_eq_norm] using hg.hasFDerivAt.isLittleO.bound zero_lt_one
  have hrem2_ev : ∀ᶠ z in 𝓝 x, ‖g z - g x - A (z - x)‖ ≤ ε₂ * ‖z - x‖ := by
    simpa [A, dist_eq_norm] using hg.hasFDerivAt.isLittleO.bound hε₂
  filter_upwards [hh_ev, hrem1_ev, hrem2_ev] with z hhz hrem1z hrem2z
  have hgz_norm : ‖g z - g x‖ ≤ (‖A‖ + 1) * ‖z - x‖ := by
    calc ‖g z - g x‖ = ‖A (z - x) + (g z - g x - A (z - x))‖ := by congr 1; abel
      _ ≤ ‖A (z - x)‖ + ‖g z - g x - A (z - x)‖ := norm_add_le _ _
      _ ≤ ‖A‖ * ‖z - x‖ + 1 * ‖z - x‖ := add_le_add (A.le_opNorm _) hrem1z
      _ = (‖A‖ + 1) * ‖z - x‖ := by ring
  have hinner_eq : ⟪w, g z - g x⟫_ℝ =
      ⟪ContinuousLinearMap.adjoint A w, z - x⟫_ℝ + ⟪w, g z - g x - A (z - x)⟫_ℝ := by
    calc ⟪w, g z - g x⟫_ℝ = ⟪w, A (z - x) + (g z - g x - A (z - x))⟫_ℝ := by congr 1; abel
      _ = ⟪ContinuousLinearMap.adjoint A w, z - x⟫_ℝ + ⟪w, g z - g x - A (z - x)⟫_ℝ := by
          rw [inner_add_right, ContinuousLinearMap.adjoint_inner_left]
  have hrem_inner : - (‖w‖ * (ε₂ * ‖z - x‖)) ≤ ⟪w, g z - g x - A (z - x)⟫_ℝ := by
    have habs : |⟪w, g z - g x - A (z - x)⟫_ℝ| ≤ ‖w‖ * (ε₂ * ‖z - x‖) :=
      (abs_real_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_left hrem2z (norm_nonneg w))
    linarith [neg_abs_le ⟪w, g z - g x - A (z - x)⟫_ℝ]
  have hterm1 : ε₁ * ‖g z - g x‖ ≤ (ε / 2) * ‖z - x‖ := by
    calc ε₁ * ‖g z - g x‖ ≤ ε₁ * ((‖A‖ + 1) * ‖z - x‖) :=
          mul_le_mul_of_nonneg_left hgz_norm hε₁.le
      _ = (ε / 2) * ‖z - x‖ := by
          dsimp only [ε₁]
          field_simp
  have hterm2 : ‖w‖ * (ε₂ * ‖z - x‖) ≤ (ε / 2) * ‖z - x‖ := by
    calc ‖w‖ * (ε₂ * ‖z - x‖) ≤ (‖w‖ + 1) * (ε₂ * ‖z - x‖) :=
          mul_le_mul_of_nonneg_right (by linarith [norm_nonneg w]) (by positivity)
      _ = (ε / 2) * ‖z - x‖ := by
          dsimp only [ε₂]
          field_simp
  dsimp only [Function.comp_apply]
  linarith

/-- Limiting subdifferential chain-rule inclusion (`\label{thm:chainrule}`, third inclusion):
`\partial(h ∘ g)(x) ⊆ ∇g(x)† \partial h(g(x))` when `h` is globally `L_h`-Lipschitz and `g` is
`C¹`-smooth. -/
theorem realLimitingSubdiff_comp_subset_adjoint_fderiv_image {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    {h : F → ℝ} {g : E → F} {L_h : ℝ} (hLh : 0 ≤ L_h)
    (hlip : ∀ y₁ y₂, |h y₁ - h y₂| ≤ L_h * ‖y₁ - y₂‖) (hc1 : ContDiff ℝ 1 g) (x : E) :
    realLimitingSubdiff (h ∘ g) x ⊆
      ContinuousLinearMap.adjoint (fderiv ℝ g x) '' realLimitingSubdiff h (g x) := by
  have hlipW : LipschitzWith L_h.toNNReal h :=
    LipschitzWith.of_dist_le_mul (K := L_h.toNNReal) fun y₁ y₂ ↦ by
      rw [Real.dist_eq, dist_eq_norm, Real.coe_toNNReal L_h hLh]
      exact hlip y₁ y₂
  have hloc : VariationalAnalysis.IsLocallyLipschitzAt h (g x) :=
    VariationalAnalysis.locallyLipschitzAt_iff_isLocallyLipschitzAt.1
      (hlipW.locallyLipschitzAt (g x))
  have hstrict : HasStrictFDerivAt g (fderiv ℝ g x) x := hc1.hasStrictFDerivAt one_ne_zero
  simpa only [realLimitingSubdiff_def, Function.comp_apply] using
    VariationalAnalysis.innerLimitingSubdiff_comp_subset_of_hasStrictFDerivAt hloc hstrict

/-- The Goldstein `δ`-subdifferential `\partial h(y + δ B) := conv(⋃_{z ∈ B̄(y, δ)} \partial h(z))`
from `\label{def1}`. -/
@[expose] def goldsteinBallSubdiff {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (h : F → ℝ) (δ : ℝ) (y : F) : Set F :=
  convexHull ℝ (⋃ z ∈ Metric.closedBall y δ, realLimitingSubdiff h z)

/-- Definitional unfolding of `goldsteinBallSubdiff`. -/
theorem goldsteinBallSubdiff_def {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (h : F → ℝ) (δ : ℝ) (y : F) :
    goldsteinBallSubdiff h δ y =
      convexHull ℝ (⋃ z ∈ Metric.closedBall y δ, realLimitingSubdiff h z) := rfl

/-- Any limiting subgradient `w ∈ realLimitingSubdiff h z` at a point `z ∈ Metric.closedBall y δ`
belongs to `goldsteinBallSubdiff h δ y`. -/
theorem mem_goldsteinBallSubdiff_of_mem_closedBall {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] {h : F → ℝ} {δ : ℝ} {y z w : F}
    (hz : z ∈ Metric.closedBall y δ) (hw : w ∈ realLimitingSubdiff h z) :
    w ∈ goldsteinBallSubdiff h δ y :=
  subset_convexHull ℝ _ (Set.mem_biUnion hz hw)

section StationarityDefinitions

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

/-- Deterministic chain-rule `(δ, ε)`-stationarity:
`dist(0, ∇g(x)† \partial h(g(x) + δ B)) ≤ ε`. -/
@[expose] noncomputable def IsChainRuleStationary (h : F → ℝ) (g : E → F) (δ ε : ℝ)
    (x : E) : Prop :=
  Metric.infDist (0 : E)
    (ContinuousLinearMap.adjoint (fderiv ℝ g x) '' goldsteinBallSubdiff h δ (g x)) ≤ ε

/-- Definitional unfolding of `IsChainRuleStationary`. -/
theorem isChainRuleStationary_def (h : F → ℝ) (g : E → F) (δ ε : ℝ) (x : E) :
    IsChainRuleStationary h g δ ε x =
      (Metric.infDist (0 : E)
        (ContinuousLinearMap.adjoint (fderiv ℝ g x) '' goldsteinBallSubdiff h δ (g x)) ≤ ε) := rfl

@[simp, grind =]
theorem isChainRuleStationary_iff {h : F → ℝ} {g : E → F} {δ ε : ℝ} {x : E} :
    IsChainRuleStationary h g δ ε x ↔
      Metric.infDist (0 : E)
        (ContinuousLinearMap.adjoint (fderiv ℝ g x) '' goldsteinBallSubdiff h δ (g x)) ≤ ε :=
  Iff.rfl

/-- Stochastic chain-rule `(δ, ε)`-stationarity:
`𝔼[dist(0, ∇g(X)† \partial h(g(X) + δ B))] ≤ ε`, with Bochner integrability guaranteed. -/
@[expose] noncomputable def IsStochasticChainRuleStationary {Ω : Type*} [MeasurableSpace Ω]
    (ℙ : Measure Ω) (h : F → ℝ) (g : E → F) (δ ε : ℝ) (X : Ω → E) : Prop :=
  Integrable (fun ω ↦ Metric.infDist (0 : E)
    (ContinuousLinearMap.adjoint (fderiv ℝ g (X ω)) '' goldsteinBallSubdiff h δ (g (X ω)))) ℙ ∧
  (∫ ω, Metric.infDist (0 : E)
    (ContinuousLinearMap.adjoint (fderiv ℝ g (X ω)) '' goldsteinBallSubdiff h δ (g (X ω))) ∂ℙ) ≤
    ε

/-- Definitional unfolding of `IsStochasticChainRuleStationary`. -/
theorem isStochasticChainRuleStationary_def {Ω : Type*} [MeasurableSpace Ω] (ℙ : Measure Ω)
    (h : F → ℝ) (g : E → F) (δ ε : ℝ) (X : Ω → E) :
    IsStochasticChainRuleStationary ℙ h g δ ε X =
      (Integrable (fun ω ↦ Metric.infDist (0 : E)
        (ContinuousLinearMap.adjoint (fderiv ℝ g (X ω)) '' goldsteinBallSubdiff h δ (g (X ω))))
        ℙ ∧
      (∫ ω, Metric.infDist (0 : E)
        (ContinuousLinearMap.adjoint (fderiv ℝ g (X ω)) '' goldsteinBallSubdiff h δ (g (X ω)))
        ∂ℙ) ≤ ε) := rfl

@[simp, grind =]
theorem isStochasticChainRuleStationary_iff {Ω : Type*} [MeasurableSpace Ω] {ℙ : Measure Ω}
    {h : F → ℝ} {g : E → F} {δ ε : ℝ} {X : Ω → E} :
    IsStochasticChainRuleStationary ℙ h g δ ε X ↔
      Integrable (fun ω ↦ Metric.infDist (0 : E)
        (ContinuousLinearMap.adjoint (fderiv ℝ g (X ω)) '' goldsteinBallSubdiff h δ (g (X ω))))
        ℙ ∧
      (∫ ω, Metric.infDist (0 : E)
        (ContinuousLinearMap.adjoint (fderiv ℝ g (X ω)) '' goldsteinBallSubdiff h δ (g (X ω)))
        ∂ℙ) ≤ ε :=
  Iff.rfl

/-- Approximate KKT sufficiency for chain-rule `(δ, ε)`-stationarity (Remark 4.4): if there exist
`v ∈ Metric.closedBall (g x) δ` and `w ∈ realLimitingSubdiff h v` with
`‖∇g(x)† w‖ ≤ ε`, then `IsChainRuleStationary h g δ ε x`. -/
theorem isChainRuleStationary_of_exists_ball_subdiff {h : F → ℝ} {g : E → F} {δ ε : ℝ} {x : E}
    (hex : ∃ v ∈ Metric.closedBall (g x) δ, ∃ w ∈ realLimitingSubdiff h v,
      ‖ContinuousLinearMap.adjoint (fderiv ℝ g x) w‖ ≤ ε) :
    IsChainRuleStationary h g δ ε x := by
  rcases hex with ⟨v, hv, w, hw, hnorm⟩
  have hmem : ContinuousLinearMap.adjoint (fderiv ℝ g x) w ∈
      ContinuousLinearMap.adjoint (fderiv ℝ g x) '' goldsteinBallSubdiff h δ (g x) :=
    ⟨w, mem_goldsteinBallSubdiff_of_mem_closedBall hv hw, rfl⟩
  rw [isChainRuleStationary_iff]
  calc Metric.infDist (0 : E)
        (ContinuousLinearMap.adjoint (fderiv ℝ g x) '' goldsteinBallSubdiff h δ (g x))
      ≤ dist (0 : E) (ContinuousLinearMap.adjoint (fderiv ℝ g x) w) :=
        Metric.infDist_le_dist_of_mem hmem
    _ = ‖ContinuousLinearMap.adjoint (fderiv ℝ g x) w‖ := by
        rw [dist_zero_left]
    _ ≤ ε := hnorm

end StationarityDefinitions

end ChainRuleAndStationarity

/-! ### 5. Smoothing Compositional Gradient Method (SCGM) and Complexity -/

section SCGMConvergence

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

/-- Iterate trajectory relation for Algorithm 4.5: for each `k < K`,
`v k ∈ realProximalSet h μ (g (x k))` and
`x (k + 1) = x k - (1 / (γ * μ)) • ∇g(x k)† (g (x k) - v k)`. -/
@[expose] def IsSCGMIterates (h : F → ℝ) (g : E → F) (μ γ : ℝ) (K : ℕ) (x : ℕ → E)
    (v : ℕ → F) : Prop :=
  ∀ k < K,
    v k ∈ realProximalSet h μ (g (x k)) ∧
    x (k + 1) =
      x k - (1 / (γ * μ)) • ContinuousLinearMap.adjoint (fderiv ℝ g (x k)) (g (x k) - v k)

/-- Definitional unfolding of `IsSCGMIterates`. -/
theorem isSCGMIterates_def (h : F → ℝ) (g : E → F) (μ γ : ℝ) (K : ℕ) (x : ℕ → E) (v : ℕ → F) :
    IsSCGMIterates h g μ γ K x v =
      (∀ k < K,
        v k ∈ realProximalSet h μ (g (x k)) ∧
        x (k + 1) =
          x k - (1 / (γ * μ)) • ContinuousLinearMap.adjoint (fderiv ℝ g (x k)) (g (x k) - v k)) :=
  rfl

@[simp, grind =]
theorem isSCGMIterates_iff {h : F → ℝ} {g : E → F} {μ γ : ℝ} {K : ℕ} {x : ℕ → E} {v : ℕ → F} :
    IsSCGMIterates h g μ γ K x v ↔
      ∀ k < K,
        v k ∈ realProximalSet h μ (g (x k)) ∧
        x (k + 1) =
          x k - (1 / (γ * μ)) • ContinuousLinearMap.adjoint (fderiv ℝ g (x k)) (g (x k) - v k) :=
  Iff.rfl

/-- Exact quadratic subproblem characterization (Algorithm 4.5, lines 300–301): for `0 < γ`,
`x_next = x_k - (1 / (γ * μ)) • ∇g(x_k)† (g(x_k) - v_k)` is the unique global minimizer of
`F_k(u) = ⟪(1 / μ) • ∇g(x_k)† (g(x_k) - v_k), u - x_k⟫ + (γ / 2) ‖u - x_k‖²`. -/
theorem isMinimizer_scgmSubproblem {g : E → F} {μ γ : ℝ} (hγ : 0 < γ) (x_k : E) (v_k : F) :
    let d := (1 / μ) • ContinuousLinearMap.adjoint (fderiv ℝ g x_k) (g x_k - v_k)
    let x_next := x_k - (1 / (γ * μ)) • ContinuousLinearMap.adjoint (fderiv ℝ g x_k) (g x_k - v_k)
    let F_k : E → ℝ := fun u ↦ ⟪d, u - x_k⟫_ℝ + (γ / 2) * ‖u - x_k‖ ^ 2
    (∀ u : E, F_k x_next ≤ F_k u) ∧ (∀ u : E, F_k u ≤ F_k x_next → u = x_next) := by
  intro d x_next F_k
  have hx_eq : x_next = x_k - (1 / γ) • d := by
    dsimp only [x_next, d]
    rw [smul_smul, show (1 / γ) * (1 / μ) = 1 / (γ * μ) by ring]
  have hid : ∀ u : E, F_k u = (γ / 2) * ‖u - x_next‖ ^ 2 - (1 / (2 * γ)) * ‖d‖ ^ 2 := by
    intro u
    have hsplit : u - x_k = (u - x_next) - (1 / γ) • d := by
      rw [hx_eq]
      abel
    have hnorm_smul : ‖(1 / γ) • d‖ = (1 / γ) * ‖d‖ := by
      rw [norm_smul, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / γ)]
    dsimp only [F_k]
    rw [hsplit, inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, norm_sub_sq_real,
      hnorm_smul, real_inner_smul_right, real_inner_comm (u - x_next) d]
    field_simp [hγ.ne']
    ring
  refine ⟨fun u ↦ ?_, fun u hu ↦ ?_⟩
  · rw [hid u, hid x_next, sub_self, norm_zero]
    have hnn : 0 ≤ (γ / 2) * ‖u - x_next‖ ^ 2 := by positivity
    linarith
  · rw [hid u, hid x_next, sub_self, norm_zero] at hu
    have hle : (γ / 2) * ‖u - x_next‖ ^ 2 ≤ 0 := by linarith
    have hsq0 : ‖u - x_next‖ ^ 2 ≤ 0 := by nlinarith
    have hn0 : ‖u - x_next‖ = 0 :=
      le_antisymm (by nlinarith [norm_nonneg (u - x_next)]) (norm_nonneg _)
    exact sub_eq_zero.1 (norm_eq_zero.1 hn0)

/-- Existence of an SCGM iterate sequence starting at any initial point `x₀ : E` under
`IsCompositionalObj` and `0 < μ`. -/
theorem exists_scgmIterates {h : F → ℝ} {g : E → F} {L_h h_inf L_g β C_g μ : ℝ}
    (hc : IsCompositionalObj h g L_h h_inf L_g β C_g) (hμ : 0 < μ) (γ : ℝ) (K : ℕ) (x₀ : E) :
    ∃ (x : ℕ → E) (v : ℕ → F), x 0 = x₀ ∧ IsSCGMIterates h g μ γ K x v := by
  have hh_cont : Continuous h := hc.continuous_h
  have hh_inf : ∀ y, h_inf ≤ h y := (isCompositionalObj_iff.1 hc).1.2.2
  let proxSel : E → F := fun y ↦
    (nonempty_realProximalSet_of_continuous_bddBelow hh_cont hh_inf hμ (g y)).choose
  have hproxSel : ∀ y : E, proxSel y ∈ realProximalSet h μ (g y) := fun y ↦
    (nonempty_realProximalSet_of_continuous_bddBelow hh_cont hh_inf hμ (g y)).choose_spec
  let x : ℕ → E := Nat.rec x₀ fun _ xk ↦
    xk - (1 / (γ * μ)) • ContinuousLinearMap.adjoint (fderiv ℝ g xk) (g xk - proxSel xk)
  refine ⟨x, fun k ↦ proxSel (x k), rfl, fun k _ ↦ ⟨hproxSel (x k), rfl⟩⟩

private lemma scgm_one_step_descent_of_ge {h : F → ℝ} {g : E → F}
    {L_h h_inf L_g β C_g μ γ C : ℝ} (hc : IsCompositionalObj h g L_h h_inf L_g β C_g)
    (hμ : 0 < μ) (hC_eq : C = L_g ^ 2 + β * (C_g + proximalBoundConst h g μ h_inf C_g))
    (hγ : 0 < γ) (hγ_ge : 2 * C / μ ≤ γ) {x_k x_next : E} {v_k : F}
    (hv : v_k ∈ realProximalSet h μ (g x_k))
    (hx : x_next =
      x_k - (1 / (γ * μ)) • ContinuousLinearMap.adjoint (fderiv ℝ g x_k) (g x_k - v_k)) :
    ‖(1 / μ) • ContinuousLinearMap.adjoint (fderiv ℝ g x_k) (g x_k - v_k)‖ ^ 2 ≤
      4 * γ * (realMoreauEnvelope h μ (g x_k) - realMoreauEnvelope h μ (g x_next)) := by
  set d := (1 / μ) • ContinuousLinearMap.adjoint (fderiv ℝ g x_k) (g x_k - v_k)
  have hstep : x_next - x_k = -((1 / γ) • d) := by
    rw [hx]; dsimp only [d]; rw [smul_smul, show (1 / γ) * (1 / μ) = 1 / (γ * μ) by ring]; abel
  have hquad := realMoreauEnvelope_comp_le_quadratic hc hμ x_next x_k hv
  rw [← hC_eq] at hquad
  have hinner : ⟪d, x_next - x_k⟫_ℝ = -(1 / γ) * ‖d‖ ^ 2 := by
    rw [hstep, inner_neg_right, inner_smul_right, real_inner_self_eq_norm_sq]; ring
  have hnorm_sq : ‖x_next - x_k‖ ^ 2 = (1 / γ ^ 2) * ‖d‖ ^ 2 := by
    rw [hstep, norm_neg, norm_smul, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / γ)]; ring
  have hC_le : C / (2 * μ) ≤ γ / 4 := by
    have h1 : 2 * C ≤ γ * μ := (div_le_iff₀ hμ).1 hγ_ge
    rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith
  rw [hinner, hnorm_sq] at hquad
  have hquad' : realMoreauEnvelope h μ (g x_next) ≤
      realMoreauEnvelope h μ (g x_k) - (1 / γ) * ‖d‖ ^ 2 +
        (γ / 4) * ((1 / γ ^ 2) * ‖d‖ ^ 2) := by
    have hmul := mul_le_mul_of_nonneg_right hC_le
      (show (0 : ℝ) ≤ (1 / γ ^ 2) * ‖d‖ ^ 2 by positivity)
    linarith
  have halg : -(1 / γ) * ‖d‖ ^ 2 + (γ / 4) * ((1 / γ ^ 2) * ‖d‖ ^ 2) =
      -(3 / (4 * γ)) * ‖d‖ ^ 2 := by field_simp [hγ.ne']; ring
  have hdec : (1 / (4 * γ)) * ‖d‖ ^ 2 ≤
      realMoreauEnvelope h μ (g x_k) - realMoreauEnvelope h μ (g x_next) := by
    have h13 : (1 : ℝ) / (4 * γ) ≤ 3 / (4 * γ) :=
      div_le_div_of_nonneg_right (by norm_num) (by positivity)
    have hcoeff := mul_le_mul_of_nonneg_right h13 (sq_nonneg ‖d‖)
    linarith
  have hmul := mul_le_mul_of_nonneg_left hdec (show (0 : ℝ) ≤ 4 * γ by positivity)
  convert hmul using 1; field_simp [hγ.ne']

private theorem scgm_stochastic_stationary_of_ge {h : F → ℝ} {g : E → F}
    {L_h h_inf L_g β C_g δ ε μ C γ : ℝ} {K : ℕ} {x : ℕ → E} {v : ℕ → F}
    (hc : IsCompositionalObj h g L_h h_inf L_g β C_g)
    (hδ : 0 < δ) (hε : 0 < ε) (hLh : 0 < L_h) (hμ_eq : μ = δ / (2 * L_h))
    (hC_eq : C = L_g ^ 2 + β * (C_g + proximalBoundConst h g μ h_inf C_g))
    (hγ : 0 < γ) (hγ_ge : 2 * C / μ ≤ γ) (hK : 1 ≤ K)
    (hγ_bound : 4 * γ * (h (g (x 0)) - h_inf) ≤ (K : ℝ) * ε ^ 2)
    (hiter : IsSCGMIterates h g μ γ K x v)
    {Ω : Type*} [MeasurableSpace Ω] {ℙ : Measure Ω} [IsProbabilityMeasure ℙ]
    {τ : Ω → Fin K} (hτ : IsUniformFinSample ℙ τ) :
    IsStochasticChainRuleStationary ℙ h g δ ε (fun ω ↦ x (τ ω).val) := by
  have hμ : 0 < μ := by rw [hμ_eq]; positivity
  have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (show 0 < K from hK)
  rcases isCompositionalObj_iff.1 hc with ⟨⟨_, hlip_h, hh_inf⟩, _⟩
  let d : ℕ → E := fun k ↦
    (1 / μ) • ContinuousLinearMap.adjoint (fderiv ℝ g (x k)) (g (x k) - v k)
  let ψ : Fin K → ℝ := fun k ↦
    Metric.infDist (0 : E)
      (ContinuousLinearMap.adjoint (fderiv ℝ g (x k.val)) ''
        goldsteinBallSubdiff h δ (g (x k.val)))
  have hsum_desc : ∑ k ∈ Finset.range K, ‖d k‖ ^ 2 ≤ 4 * γ * (h (g (x 0)) - h_inf) := by
    have hstep_sum : ∑ k ∈ Finset.range K, ‖d k‖ ^ 2 ≤
        ∑ k ∈ Finset.range K,
          4 * γ * (realMoreauEnvelope h μ (g (x k)) - realMoreauEnvelope h μ (g (x (k + 1)))) :=
      Finset.sum_le_sum fun k hk ↦
        scgm_one_step_descent_of_ge hc hμ hC_eq hγ hγ_ge
          (hiter k (Finset.mem_range.1 hk)).1 (hiter k (Finset.mem_range.1 hk)).2
    have htele : ∑ k ∈ Finset.range K,
        4 * γ * (realMoreauEnvelope h μ (g (x k)) - realMoreauEnvelope h μ (g (x (k + 1)))) =
        4 * γ * (realMoreauEnvelope h μ (g (x 0)) - realMoreauEnvelope h μ (g (x K))) := by
      rw [← Finset.mul_sum, Finset.sum_range_sub' (fun k ↦ realMoreauEnvelope h μ (g (x k))) K]
    have h0_le := realMoreauEnvelope_le_self hμ ⟨h_inf, hh_inf⟩ (g (x 0))
    have hK_ge : h_inf ≤ realMoreauEnvelope h μ (g (x K)) :=
      le_realMoreauEnvelope_of_forall_le hμ hh_inf
    have hdiff_le : realMoreauEnvelope h μ (g (x 0)) - realMoreauEnvelope h μ (g (x K)) ≤
        h (g (x 0)) - h_inf := by linarith
    calc ∑ k ∈ Finset.range K, ‖d k‖ ^ 2
        ≤ 4 * γ * (realMoreauEnvelope h μ (g (x 0)) - realMoreauEnvelope h μ (g (x K))) :=
          hstep_sum.trans_eq htele
      _ ≤ 4 * γ * (h (g (x 0)) - h_inf) := mul_le_mul_of_nonneg_left hdiff_le (by positivity)
  have hψ_le : ∀ k : Fin K, (ψ k) ^ 2 ≤ ‖d k.val‖ ^ 2 := fun k ↦ by
    obtain ⟨hv_prox, _⟩ := hiter k.val k.isLt
    have hv_dist : ‖v k.val - g (x k.val)‖ ≤ δ := by
      calc ‖v k.val - g (x k.val)‖ ≤ 2 * μ * L_h :=
            norm_sub_le_of_mem_realProximalSet_of_lipschitz hμ hLh.le hlip_h hv_prox
        _ = δ := by rw [hμ_eq]; field_simp [hLh.ne']
    have hv_ball : v k.val ∈ Metric.closedBall (g (x k.val)) δ := by
      rwa [Metric.mem_closedBall, dist_eq_norm]
    have hd_mem : d k.val ∈
        ContinuousLinearMap.adjoint (fderiv ℝ g (x k.val)) ''
          goldsteinBallSubdiff h δ (g (x k.val)) := by
      refine ⟨(1 / μ) • (g (x k.val) - v k.val), mem_goldsteinBallSubdiff_of_mem_closedBall hv_ball
        (smul_sub_mem_realLimitingSubdiff_proximal hμ hv_prox), ?_⟩
      dsimp only [d]; exact map_smul _ _ _
    have hψ_bd : ψ k ≤ ‖d k.val‖ :=
      (Metric.infDist_le_dist_of_mem hd_mem).trans_eq (dist_zero_left _)
    exact pow_le_pow_left₀ Metric.infDist_nonneg hψ_bd 2
  have hsq_exp : (∫ ω, (ψ (τ ω)) ^ 2 ∂ℙ) ≤ ε ^ 2 := by
    rw [integral_comp_of_isUniformFinSample hK hτ (fun k ↦ (ψ k) ^ 2)]
    have hsum_ψ : ∑ k : Fin K, (ψ k) ^ 2 ≤ 4 * γ * (h (g (x 0)) - h_inf) := by
      calc ∑ k : Fin K, (ψ k) ^ 2 ≤ ∑ k : Fin K, ‖d k.val‖ ^ 2 :=
            Finset.sum_le_sum fun k _ ↦ hψ_le k
        _ = ∑ k ∈ Finset.range K, ‖d k‖ ^ 2 :=
            Fin.sum_univ_eq_sum_range (fun k ↦ ‖d k‖ ^ 2) K
        _ ≤ 4 * γ * (h (g (x 0)) - h_inf) := hsum_desc
    calc (1 / (K : ℝ)) * ∑ k : Fin K, (ψ k) ^ 2
        ≤ (1 / (K : ℝ)) * (4 * γ * (h (g (x 0)) - h_inf)) :=
          mul_le_mul_of_nonneg_left hsum_ψ (by positivity)
      _ ≤ (1 / (K : ℝ)) * ((K : ℝ) * ε ^ 2) :=
          mul_le_mul_of_nonneg_left hγ_bound (by positivity)
      _ = ε ^ 2 := by field_simp [hK_pos.ne']
  rw [isStochasticChainRuleStationary_iff]
  refine ⟨integrable_comp_of_isUniformFinSample hτ ψ, ?_⟩
  calc (∫ ω, ψ (τ ω) ∂ℙ) ≤ Real.sqrt (∫ ω, (ψ (τ ω)) ^ 2 ∂ℙ) :=
        integral_comp_le_sqrt_integral_sq_of_isUniformFinSample hK hτ ψ
    _ ≤ Real.sqrt (ε ^ 2) := Real.sqrt_le_sqrt hsq_exp
    _ = ε := Real.sqrt_sq hε.le

private lemma four_mul_gamma_bound_of_iter_bound {L_h δ ε C γ Δ : ℝ} {K : ℕ}
    (hδ : 0 < δ) (hε : 0 < ε) (hLh : 0 < L_h) (hγ_eq : γ = 2 * C / (δ / (2 * L_h)))
    (hK_bound : 16 * L_h * C * Δ / (δ * ε ^ 2) ≤ (K : ℝ)) :
    4 * γ * Δ ≤ (K : ℝ) * ε ^ 2 := by
  have hγ_expr : 4 * γ * Δ = 16 * L_h * C * Δ / δ := by
    rw [hγ_eq]; field_simp [hδ.ne', hLh.ne']; ring
  have hnum_le : 16 * L_h * C * Δ ≤ (K : ℝ) * (δ * ε ^ 2) := by
    have hmul := mul_le_mul_of_nonneg_right hK_bound (show (0 : ℝ) ≤ δ * ε ^ 2 by positivity)
    rwa [div_mul_cancel₀ _ (by positivity)] at hmul
  rw [hγ_expr, div_le_iff₀ hδ]
  calc 16 * L_h * C * Δ ≤ (K : ℝ) * (δ * ε ^ 2) := hnum_le
    _ = (K : ℝ) * ε ^ 2 * δ := by ring

/-- **Iteration complexity of SCGM** (Theorem 4.7, `main.tex:309–412`): under
`IsCompositionalObj h g L_h h_inf L_g β C_g`, with `μ = δ / (2 L_h)`,
`C = L_g^2 + β (C_g + C_v)`, `γ = 2 C / μ`, and
`K ≥ 16 L_h C (h(g(x_0)) - h_inf) / (δ ε^2)`, the uniformly sampled iterate `x_τ` is a
stochastic chain-rule `(δ, ε)`-stationary point for `f(x) = h(g(x))`. -/
theorem scgm_stochastic_stationary {h : F → ℝ} {g : E → F}
    {L_h h_inf L_g β C_g δ ε μ C γ : ℝ} {K : ℕ} {x : ℕ → E} {v : ℕ → F}
    (hc : IsCompositionalObj h g L_h h_inf L_g β C_g)
    (hδ : 0 < δ) (hε : 0 < ε) (hLh : 0 < L_h) (hμ_eq : μ = δ / (2 * L_h))
    (hC_eq : C = L_g ^ 2 + β * (C_g + proximalBoundConst h g μ h_inf C_g))
    (hC : 0 < C) (hγ_eq : γ = 2 * C / μ) (hK : 1 ≤ K)
    (hK_bound : 16 * L_h * C * (h (g (x 0)) - h_inf) / (δ * ε ^ 2) ≤ (K : ℝ))
    (hiter : IsSCGMIterates h g μ γ K x v)
    {Ω : Type*} [MeasurableSpace Ω] {ℙ : Measure Ω} [IsProbabilityMeasure ℙ]
    {τ : Ω → Fin K} (hτ : IsUniformFinSample ℙ τ) :
    IsStochasticChainRuleStationary ℙ h g δ ε (fun ω ↦ x (τ ω).val) := by
  have hμ : 0 < μ := by rw [hμ_eq]; positivity
  have hγ : 0 < γ := by rw [hγ_eq]; positivity
  have hγ_bound := four_mul_gamma_bound_of_iter_bound hδ hε hLh (hμ_eq ▸ hγ_eq) hK_bound
  exact scgm_stochastic_stationary_of_ge hc hδ hε hLh hμ_eq hC_eq hγ hγ_eq.ge hK hγ_bound
    hiter hτ

/-- Corollary of Theorem 4.7 using the paper's constant
`C_paper = L_g^2 + β * C_g + C_v * L_g` whenever `β ≤ L_g`. -/
theorem scgm_stochastic_stationary_paper_const {h : F → ℝ} {g : E → F}
    {L_h h_inf L_g β C_g δ ε μ C_paper γ : ℝ} {K : ℕ} {x : ℕ → E} {v : ℕ → F}
    (hc : IsCompositionalObj h g L_h h_inf L_g β C_g)
    (hβLg : β ≤ L_g) (hδ : 0 < δ) (hε : 0 < ε) (hLh : 0 < L_h) (hμ_eq : μ = δ / (2 * L_h))
    (hC_paper : C_paper = L_g ^ 2 + β * C_g + proximalBoundConst h g μ h_inf C_g * L_g)
    (hC_pos : 0 < C_paper) (hγ_eq : γ = 2 * C_paper / μ) (hK : 1 ≤ K)
    (hK_bound : 16 * L_h * C_paper * (h (g (x 0)) - h_inf) / (δ * ε ^ 2) ≤ (K : ℝ))
    (hiter : IsSCGMIterates h g μ γ K x v)
    {Ω : Type*} [MeasurableSpace Ω] {ℙ : Measure Ω} [IsProbabilityMeasure ℙ]
    {τ : Ω → Fin K} (hτ : IsUniformFinSample ℙ τ) :
    IsStochasticChainRuleStationary ℙ h g δ ε (fun ω ↦ x (τ ω).val) := by
  have hμ : 0 < μ := by rw [hμ_eq]; positivity
  have hγ : 0 < γ := by rw [hγ_eq]; positivity
  set C := L_g ^ 2 + β * (C_g + proximalBoundConst h g μ h_inf C_g)
  have hCv_nn : 0 ≤ proximalBoundConst h g μ h_inf C_g :=
    (norm_nonneg (v 0)).trans
      (norm_le_proximalBoundConst_of_mem_realProximalSet hc hμ (hiter 0 hK).1)
  have hC_le : C ≤ C_paper := by dsimp only [C]; rw [hC_paper]; nlinarith
  have hγ_ge : 2 * C / μ ≤ γ := by
    rw [hγ_eq]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hC_le zero_le_two) hμ.le
  have hγ_bound := four_mul_gamma_bound_of_iter_bound hδ hε hLh (hμ_eq ▸ hγ_eq) hK_bound
  exact scgm_stochastic_stationary_of_ge hc hδ hε hLh hμ_eq rfl hγ hγ_ge hK hγ_bound hiter hτ

/-- Instantiation of Theorem 4.7 on the canonical uniform discrete probability space
`(Fin K, uniformFinMeasure K)` with `τ = id`. -/
theorem scgm_stochastic_stationary_uniformFinMeasure {h : F → ℝ} {g : E → F}
    {L_h h_inf L_g β C_g δ ε μ C γ : ℝ} {K : ℕ} {x : ℕ → E} {v : ℕ → F}
    (hc : IsCompositionalObj h g L_h h_inf L_g β C_g)
    (hδ : 0 < δ) (hε : 0 < ε) (hLh : 0 < L_h) (hμ_eq : μ = δ / (2 * L_h))
    (hC_eq : C = L_g ^ 2 + β * (C_g + proximalBoundConst h g μ h_inf C_g))
    (hC : 0 < C) (hγ_eq : γ = 2 * C / μ) (hK : 1 ≤ K)
    (hK_bound : 16 * L_h * C * (h (g (x 0)) - h_inf) / (δ * ε ^ 2) ≤ (K : ℝ))
    (hiter : IsSCGMIterates h g μ γ K x v) :
    IsStochasticChainRuleStationary (uniformFinMeasure K) h g δ ε (fun k : Fin K ↦ x k.val) := by
  have : IsProbabilityMeasure (uniformFinMeasure K) := isProbabilityMeasure_uniformFinMeasure hK
  exact scgm_stochastic_stationary hc hδ hε hLh hμ_eq hC_eq hC hγ_eq hK hK_bound hiter
    (isUniformFinSample_uniformFinMeasure_id hK)

end SCGMConvergence

end Papers.arxiv_2411_14342
