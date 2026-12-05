module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vincent Guigues, Jiaming Liang, Renato D.
   C. Monteiro, "Universal subgradient and proximal bundle methods for convex and strongly
   convex hybrid composite optimization", arXiv:2407.10073 (v4),
   https://arxiv.org/abs/2407.10073. Original paper copyright (c) 2024-2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2407_10073.Defs
public import Papers.arxiv_2407_10073.TechnicalLemmas

/-!
# Functional Framework for Strongly Convex Optimization (FSCO)

Formalization of the Black-Box (BB) inexact proximal subproblem specification, its proximal
contraction inequality, and the oracle-complexity guarantees of the Functional Framework for
Strongly Convex Optimization (FSCO) on `EuclideanSpace ℝ (Fin n)`:

1. **Black-Box (BB) proximal specification**: `IsBlackBoxOutput` capturing the bundle minorization
   `Γ ≤ φ`, exact model proximal step `x`, and `(χ, ε)`-inexactness certificate at `y`, together
   with uniqueness via `VariationalAnalysis.proximalOp`, the inexact proximal gap bound on the
   original objective `φ`, and concrete inhabitation by the exact proximal operator
   `isBlackBoxOutput_exact_proximalOp`.
2. **Proximal slope and approximate-subgradient residual**: `bbSlope` and `bbResidual`,
   establishing the exact model subgradient inclusion `s ∈ ∂Γ(x)`, the approximate objective
   subgradient inclusion `s ∈ ∂_η φ(y)`, and the two-sided residual bound
   `0 ≤ 2 * lam * η ≤ 2 * lam * ε - ‖y - x‖ ^ 2 + (1 - χ) * ‖y - xPrev‖ ^ 2`.
3. **Intrinsic-convexity recovery and proximal contraction**: the `ζ`-parameterized quadratic lower
   bound on `φ` recovering `intrinsicConvexity φ - ν` alongside `(ν / 2)`-quadratic terms around
   `x`, its comparison with the direct `ζ * intrinsicConvexity φ` bound via Cauchy–Schwarz, and the
   contraction inequality controlled by `fscoSigma` in both `toReal` and global `EReal` forms.
4. **FSCO execution and primal iteration complexity**: `IsFSCOStep`, `IsFSCOExecution`,
   finite-horizon and sequential model strong-convexity aggregates `fscoModelNu` and `fscoSeqNu`,
   non-terminating step-count upper bounds, existence of an `εBar`-optimal iterate once the
   iteration count reaches `fscoComplexityBound`, and specialization to exact proximal-point
   iterations.

## Main declarations

* `IsBlackBoxOutput`, `isBlackBoxOutput_def`, `isBlackBoxOutput_iff`,
  `IsBlackBoxOutput.of_eps_pos`, `IsBlackBoxOutput.eq_proximalOp`,
  `IsBlackBoxOutput.inexact_prox_gap`, `isBlackBoxOutput_exact_proximalOp`.
* `bbSlope`, `bbSlope_def`, `bbSlope_apply`, `bbResidual`, `bbResidual_def`, `bbResidual_apply`,
  `IsBlackBoxOutput.bbSlope_mem_subdifferential`,
  `IsBlackBoxOutput.ereal_model_ge_add_inner_bbSlope`,
  `IsBlackBoxOutput.toReal_model_ge_add_inner_bbSlope`,
  `IsBlackBoxOutput.bbSlope_mem_approxSubdifferential`, `IsBlackBoxOutput.bbResidual_nonneg`,
  `IsBlackBoxOutput.two_mul_lam_mul_bbResidual_nonneg`,
  `IsBlackBoxOutput.two_mul_lam_mul_bbResidual_le`.
* `IsBlackBoxOutput.toReal_ge_zeta_lower_bound`,
  `IsBlackBoxOutput.toReal_ge_direct_zeta_lower_bound`, `zeta_nu_quad_ge_norm_sub_sq`,
  `IsBlackBoxOutput.two_mul_lam_mul_sub_le`, `IsBlackBoxOutput.ereal_two_mul_lam_contraction`.
* `IsFSCOStep`, `isFSCOStep_def`, `isFSCOStep_iff`, `IsFSCOStep.two_mul_lam_mul_sub_le`,
  `IsFSCOExecution`, `isFSCOExecution_def`, `isFSCOExecution_iff`, `fscoModelNu`, `fscoSeqNu`,
  `fsco_nonterminating_steps_le_of_stronglyConvex`, `fsco_nonterminating_steps_le`,
  `fsco_nonterminating_steps_le_of_le_fscoModelNu`, `fsco_nonterminating_steps_le_seqNu`,
  `exists_fsco_eps_solution_of_stronglyConvex`,
  `exists_fsco_eps_solution_of_ge_fscoComplexityBound_modelNu`,
  `exists_fsco_eps_solution_of_ge_fscoComplexityBound`,
  `exists_iterate_proximalOp_eps_solution`.

## Source correspondence

Read against `version4-JOTA_revision.tex` (`arXiv:2407.10073v4`):

* `\label{sec:FSCO}` (lines 1533–1603): `\label{def:prox}`, `\label{defxhatk}`
  (`IsBlackBoxOutput`, `IsBlackBoxOutput.eq_proximalOp`, `IsBlackBoxOutput.inexact_prox_gap`,
  `isBlackBoxOutput_exact_proximalOp`).
* `\label{propouter}` (lines 1611–1626, proof lines 2146–2179): `\label{ineq:contraction}`,
  `\label{ineqxku}` (`IsBlackBoxOutput.two_mul_lam_mul_sub_le`,
  `IsBlackBoxOutput.ereal_two_mul_lam_contraction`).
* `\label{sec:FSCO}` (lines 1745–1926): FSCO framework (`IsFSCOStep`, `IsFSCOExecution`),
  `\label{eq:nu}` (`fscoModelNu`, `fscoSeqNu`), `\label{ohiustb}`
  (`IsFSCOStep.two_mul_lam_mul_sub_le`), `\label{complprimal}`
  (`fsco_nonterminating_steps_le`, `exists_fsco_eps_solution_of_ge_fscoComplexityBound`).
* `\label{subsec:contraction}` (lines 2034–2132): `\label{lemetab}`, `\label{defsb}` (`bbSlope`),
  `\label{defetab}` (`bbResidual`), `\label{eq:subdifb}`
  (`IsBlackBoxOutput.bbSlope_mem_subdifferential`,
  `IsBlackBoxOutput.ereal_model_ge_add_inner_bbSlope`,
  `IsBlackBoxOutput.toReal_model_ge_add_inner_bbSlope`), `\label{ineqetab}`
  (`IsBlackBoxOutput.bbSlope_mem_approxSubdifferential`,
  `IsBlackBoxOutput.bbResidual_nonneg`,
  `IsBlackBoxOutput.two_mul_lam_mul_bbResidual_le`), `\label{qphi-1}`
  (`IsBlackBoxOutput.toReal_ge_zeta_lower_bound`), `\label{ineq:direct}`
  (`IsBlackBoxOutput.toReal_ge_direct_zeta_lower_bound`, `zeta_nu_quad_ge_norm_sub_sq`).

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2407_10073

open Filter PaperLib.Optimization Set Topology
open scoped NNReal InnerProductSpace RealInnerProductSpace

/-! ### Black-box inexact proximal subproblem specification -/

section BlackBox

variable {n : ℕ}

/-- Specification of the FSCO Black-Box (BB) oracle at proximal center `xPrev` with tolerances
`χ ∈ [0, 1)` and `0 ≤ ε`: the quadruple `(x, y, Γ, lam)` consists of finite-domain points `x, y` of
`φ`, a closed proper convex minorant `Γ ≤ φ`, and a positive step size `0 < lam` such that `x`
globally minimizes `u ↦ Γ u + ‖u - xPrev‖ ^ 2 / (2 * lam)` and `y` satisfies the functional
certificate `(φ y).toReal + χ / (2 * lam) * ‖y - xPrev‖ ^ 2 - ((Γ x).toReal +
‖x - xPrev‖ ^ 2 / (2 * lam)) ≤ ε`. Allowing `0 ≤ ε` covers both strictly positive tolerances
`0 < ε` and the exact zero-error case `ε = 0`. -/
def IsBlackBoxOutput (φ : EuclideanSpace ℝ (Fin n) → EReal)
    (xPrev : EuclideanSpace ℝ (Fin n)) (χ ε : ℝ) (x y : EuclideanSpace ℝ (Fin n))
    (Γ : EuclideanSpace ℝ (Fin n) → EReal) (lam : ℝ) : Prop :=
  φ xPrev ≠ ⊤ ∧ 0 ≤ χ ∧ χ < 1 ∧ 0 ≤ ε ∧
    φ x ≠ ⊤ ∧ φ y ≠ ⊤ ∧ IsClosedProperConvex Γ ∧ 0 < lam ∧ (∀ u, Γ u ≤ φ u) ∧
    (∀ u : EuclideanSpace ℝ (Fin n),
      Γ x + ((‖x - xPrev‖ ^ 2 / (2 * lam) : ℝ) : EReal) ≤
        Γ u + ((‖u - xPrev‖ ^ 2 / (2 * lam) : ℝ) : EReal)) ∧
    (φ y).toReal + χ / (2 * lam) * ‖y - xPrev‖ ^ 2 -
      ((Γ x).toReal + ‖x - xPrev‖ ^ 2 / (2 * lam)) ≤ ε

/-- Definitional unfolding of `IsBlackBoxOutput`. -/
theorem isBlackBoxOutput_def (φ : EuclideanSpace ℝ (Fin n) → EReal)
    (xPrev : EuclideanSpace ℝ (Fin n)) (χ ε : ℝ) (x y : EuclideanSpace ℝ (Fin n))
    (Γ : EuclideanSpace ℝ (Fin n) → EReal) (lam : ℝ) :
    IsBlackBoxOutput φ xPrev χ ε x y Γ lam =
      (φ xPrev ≠ ⊤ ∧ 0 ≤ χ ∧ χ < 1 ∧ 0 ≤ ε ∧
        φ x ≠ ⊤ ∧ φ y ≠ ⊤ ∧ IsClosedProperConvex Γ ∧ 0 < lam ∧ (∀ u, Γ u ≤ φ u) ∧
        (∀ u : EuclideanSpace ℝ (Fin n),
          Γ x + ((‖x - xPrev‖ ^ 2 / (2 * lam) : ℝ) : EReal) ≤
            Γ u + ((‖u - xPrev‖ ^ 2 / (2 * lam) : ℝ) : EReal)) ∧
        (φ y).toReal + χ / (2 * lam) * ‖y - xPrev‖ ^ 2 -
          ((Γ x).toReal + ‖x - xPrev‖ ^ 2 / (2 * lam)) ≤ ε) := rfl

@[simp, grind =]
theorem isBlackBoxOutput_iff {φ : EuclideanSpace ℝ (Fin n) → EReal}
    {xPrev : EuclideanSpace ℝ (Fin n)} {χ ε : ℝ} {x y : EuclideanSpace ℝ (Fin n)}
    {Γ : EuclideanSpace ℝ (Fin n) → EReal} {lam : ℝ} :
    IsBlackBoxOutput φ xPrev χ ε x y Γ lam ↔
      φ xPrev ≠ ⊤ ∧ 0 ≤ χ ∧ χ < 1 ∧ 0 ≤ ε ∧
        φ x ≠ ⊤ ∧ φ y ≠ ⊤ ∧ IsClosedProperConvex Γ ∧ 0 < lam ∧ (∀ u, Γ u ≤ φ u) ∧
        (∀ u : EuclideanSpace ℝ (Fin n),
          Γ x + ((‖x - xPrev‖ ^ 2 / (2 * lam) : ℝ) : EReal) ≤
            Γ u + ((‖u - xPrev‖ ^ 2 / (2 * lam) : ℝ) : EReal)) ∧
        (φ y).toReal + χ / (2 * lam) * ‖y - xPrev‖ ^ 2 -
          ((Γ x).toReal + ‖x - xPrev‖ ^ 2 / (2 * lam)) ≤ ε := Iff.rfl

/-- Constructor for `IsBlackBoxOutput` from a strictly positive tolerance `0 < ε`. -/
theorem IsBlackBoxOutput.of_eps_pos {φ : EuclideanSpace ℝ (Fin n) → EReal}
    {xPrev : EuclideanSpace ℝ (Fin n)} {χ ε : ℝ} {x y : EuclideanSpace ℝ (Fin n)}
    {Γ : EuclideanSpace ℝ (Fin n) → EReal} {lam : ℝ}
    (hxPrev : φ xPrev ≠ ⊤) (hχ0 : 0 ≤ χ) (hχ1 : χ < 1) (hε : 0 < ε)
    (hx : φ x ≠ ⊤) (hy : φ y ≠ ⊤) (hΓ : IsClosedProperConvex Γ) (hlam : 0 < lam)
    (hminor : ∀ u, Γ u ≤ φ u)
    (hprox : ∀ u : EuclideanSpace ℝ (Fin n),
      Γ x + ((‖x - xPrev‖ ^ 2 / (2 * lam) : ℝ) : EReal) ≤
        Γ u + ((‖u - xPrev‖ ^ 2 / (2 * lam) : ℝ) : EReal))
    (hinex : (φ y).toReal + χ / (2 * lam) * ‖y - xPrev‖ ^ 2 -
      ((Γ x).toReal + ‖x - xPrev‖ ^ 2 / (2 * lam)) ≤ ε) :
    IsBlackBoxOutput φ xPrev χ ε x y Γ lam :=
  ⟨hxPrev, hχ0, hχ1, hε.le, hx, hy, hΓ, hlam, hminor, hprox, hinex⟩

/-- Projection `φ xPrev ≠ ⊤` from `IsBlackBoxOutput`. -/
theorem IsBlackBoxOutput.xPrev_ne_top {φ : EuclideanSpace ℝ (Fin n) → EReal}
    {xPrev : EuclideanSpace ℝ (Fin n)} {χ ε : ℝ} {x y : EuclideanSpace ℝ (Fin n)}
    {Γ : EuclideanSpace ℝ (Fin n) → EReal} {lam : ℝ}
    (h : IsBlackBoxOutput φ xPrev χ ε x y Γ lam) : φ xPrev ≠ ⊤ := h.1

/-- Projection `0 ≤ χ` from `IsBlackBoxOutput`. -/
theorem IsBlackBoxOutput.chi_nonneg {φ : EuclideanSpace ℝ (Fin n) → EReal}
    {xPrev : EuclideanSpace ℝ (Fin n)} {χ ε : ℝ} {x y : EuclideanSpace ℝ (Fin n)}
    {Γ : EuclideanSpace ℝ (Fin n) → EReal} {lam : ℝ}
    (h : IsBlackBoxOutput φ xPrev χ ε x y Γ lam) : 0 ≤ χ := h.2.1

/-- Projection `χ < 1` from `IsBlackBoxOutput`. -/
theorem IsBlackBoxOutput.chi_lt_one {φ : EuclideanSpace ℝ (Fin n) → EReal}
    {xPrev : EuclideanSpace ℝ (Fin n)} {χ ε : ℝ} {x y : EuclideanSpace ℝ (Fin n)}
    {Γ : EuclideanSpace ℝ (Fin n) → EReal} {lam : ℝ}
    (h : IsBlackBoxOutput φ xPrev χ ε x y Γ lam) : χ < 1 := h.2.2.1

/-- Positivity `0 < 1 - χ` from `IsBlackBoxOutput`. -/
theorem IsBlackBoxOutput.one_sub_chi_pos {φ : EuclideanSpace ℝ (Fin n) → EReal}
    {xPrev : EuclideanSpace ℝ (Fin n)} {χ ε : ℝ} {x y : EuclideanSpace ℝ (Fin n)}
    {Γ : EuclideanSpace ℝ (Fin n) → EReal} {lam : ℝ}
    (h : IsBlackBoxOutput φ xPrev χ ε x y Γ lam) : 0 < 1 - χ :=
  sub_pos.2 h.chi_lt_one

/-- Projection `0 ≤ ε` from `IsBlackBoxOutput`. -/
theorem IsBlackBoxOutput.eps_nonneg {φ : EuclideanSpace ℝ (Fin n) → EReal}
    {xPrev : EuclideanSpace ℝ (Fin n)} {χ ε : ℝ} {x y : EuclideanSpace ℝ (Fin n)}
    {Γ : EuclideanSpace ℝ (Fin n) → EReal} {lam : ℝ}
    (h : IsBlackBoxOutput φ xPrev χ ε x y Γ lam) : 0 ≤ ε := h.2.2.2.1

/-- Projection `φ x ≠ ⊤` from `IsBlackBoxOutput`. -/
theorem IsBlackBoxOutput.x_ne_top {φ : EuclideanSpace ℝ (Fin n) → EReal}
    {xPrev : EuclideanSpace ℝ (Fin n)} {χ ε : ℝ} {x y : EuclideanSpace ℝ (Fin n)}
    {Γ : EuclideanSpace ℝ (Fin n) → EReal} {lam : ℝ}
    (h : IsBlackBoxOutput φ xPrev χ ε x y Γ lam) : φ x ≠ ⊤ := h.2.2.2.2.1

/-- Projection `φ y ≠ ⊤` from `IsBlackBoxOutput`. -/
theorem IsBlackBoxOutput.y_ne_top {φ : EuclideanSpace ℝ (Fin n) → EReal}
    {xPrev : EuclideanSpace ℝ (Fin n)} {χ ε : ℝ} {x y : EuclideanSpace ℝ (Fin n)}
    {Γ : EuclideanSpace ℝ (Fin n) → EReal} {lam : ℝ}
    (h : IsBlackBoxOutput φ xPrev χ ε x y Γ lam) : φ y ≠ ⊤ := h.2.2.2.2.2.1

/-- Projection `IsClosedProperConvex Γ` from `IsBlackBoxOutput`. -/
theorem IsBlackBoxOutput.isClosedProperConvex_model {φ : EuclideanSpace ℝ (Fin n) → EReal}
    {xPrev : EuclideanSpace ℝ (Fin n)} {χ ε : ℝ} {x y : EuclideanSpace ℝ (Fin n)}
    {Γ : EuclideanSpace ℝ (Fin n) → EReal} {lam : ℝ}
    (h : IsBlackBoxOutput φ xPrev χ ε x y Γ lam) : IsClosedProperConvex Γ :=
  h.2.2.2.2.2.2.1

/-- Projection `0 < lam` from `IsBlackBoxOutput`. -/
theorem IsBlackBoxOutput.lam_pos {φ : EuclideanSpace ℝ (Fin n) → EReal}
    {xPrev : EuclideanSpace ℝ (Fin n)} {χ ε : ℝ} {x y : EuclideanSpace ℝ (Fin n)}
    {Γ : EuclideanSpace ℝ (Fin n) → EReal} {lam : ℝ}
    (h : IsBlackBoxOutput φ xPrev χ ε x y Γ lam) : 0 < lam :=
  h.2.2.2.2.2.2.2.1

/-- Minorization `Γ u ≤ φ u` from `IsBlackBoxOutput`. -/
theorem IsBlackBoxOutput.model_le {φ : EuclideanSpace ℝ (Fin n) → EReal}
    {xPrev : EuclideanSpace ℝ (Fin n)} {χ ε : ℝ} {x y : EuclideanSpace ℝ (Fin n)}
    {Γ : EuclideanSpace ℝ (Fin n) → EReal} {lam : ℝ}
    (h : IsBlackBoxOutput φ xPrev χ ε x y Γ lam) (u : EuclideanSpace ℝ (Fin n)) :
    Γ u ≤ φ u :=
  h.2.2.2.2.2.2.2.2.1 u

/-- Global proximal minimality of `x` for `Γ` from `IsBlackBoxOutput`. -/
theorem IsBlackBoxOutput.prox_min {φ : EuclideanSpace ℝ (Fin n) → EReal}
    {xPrev : EuclideanSpace ℝ (Fin n)} {χ ε : ℝ} {x y : EuclideanSpace ℝ (Fin n)}
    {Γ : EuclideanSpace ℝ (Fin n) → EReal} {lam : ℝ}
    (h : IsBlackBoxOutput φ xPrev χ ε x y Γ lam) (u : EuclideanSpace ℝ (Fin n)) :
    Γ x + ((‖x - xPrev‖ ^ 2 / (2 * lam) : ℝ) : EReal) ≤
      Γ u + ((‖u - xPrev‖ ^ 2 / (2 * lam) : ℝ) : EReal) :=
  h.2.2.2.2.2.2.2.2.2.1 u

/-- Functional inexactness inequality for `y` from `IsBlackBoxOutput`. -/
theorem IsBlackBoxOutput.inexact_bound {φ : EuclideanSpace ℝ (Fin n) → EReal}
    {xPrev : EuclideanSpace ℝ (Fin n)} {χ ε : ℝ} {x y : EuclideanSpace ℝ (Fin n)}
    {Γ : EuclideanSpace ℝ (Fin n) → EReal} {lam : ℝ}
    (h : IsBlackBoxOutput φ xPrev χ ε x y Γ lam) :
    (φ y).toReal + χ / (2 * lam) * ‖y - xPrev‖ ^ 2 -
      ((Γ x).toReal + ‖x - xPrev‖ ^ 2 / (2 * lam)) ≤ ε :=
  h.2.2.2.2.2.2.2.2.2.2

/-- Under `IsBlackBoxOutput`, the minorized objective `φ` never takes the value `⊥`. -/
theorem IsBlackBoxOutput.obj_ne_bot {φ : EuclideanSpace ℝ (Fin n) → EReal}
    {xPrev : EuclideanSpace ℝ (Fin n)} {χ ε : ℝ} {x y : EuclideanSpace ℝ (Fin n)}
    {Γ : EuclideanSpace ℝ (Fin n) → EReal} {lam : ℝ}
    (h : IsBlackBoxOutput φ xPrev χ ε x y Γ lam) (u : EuclideanSpace ℝ (Fin n)) :
    φ u ≠ ⊥ := fun hbot ↦
  h.isClosedProperConvex_model.ne_bot u (le_bot_iff.mp (hbot ▸ h.model_le u))

/-- Under `IsBlackBoxOutput`, the bundle model `Γ` is finite at `x`. -/
theorem IsBlackBoxOutput.model_x_ne_top {φ : EuclideanSpace ℝ (Fin n) → EReal}
    {xPrev : EuclideanSpace ℝ (Fin n)} {χ ε : ℝ} {x y : EuclideanSpace ℝ (Fin n)}
    {Γ : EuclideanSpace ℝ (Fin n) → EReal} {lam : ℝ}
    (h : IsBlackBoxOutput φ xPrev χ ε x y Γ lam) : Γ x ≠ ⊤ :=
  ne_top_of_le_ne_top h.x_ne_top (h.model_le x)

private lemma IsBlackBoxOutput.mem_moreauYosidaResolvent {φ : EuclideanSpace ℝ (Fin n) → EReal}
    {xPrev : EuclideanSpace ℝ (Fin n)} {χ ε : ℝ} {x y : EuclideanSpace ℝ (Fin n)}
    {Γ : EuclideanSpace ℝ (Fin n) → EReal} {lam : ℝ}
    (h : IsBlackBoxOutput φ xPrev χ ε x y Γ lam) :
    x ∈ TauCeti.moreauYosidaResolvent Γ (⟨lam, h.lam_pos.le⟩ : ℝ≥0) xPrev := by
  let τ : ℝ≥0 := ⟨lam, h.lam_pos.le⟩
  have hτ : 0 < τ := NNReal.coe_pos.1 h.lam_pos
  change x ∈ TauCeti.moreauYosidaResolvent Γ τ xPrev
  rw [TauCeti.mem_moreauYosidaResolvent_iff_isMinOn, isMinOn_univ_iff]
  intro u
  rw [TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div hτ xPrev x,
    TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div hτ xPrev u,
    dist_eq_norm, dist_eq_norm, norm_sub_rev xPrev x, norm_sub_rev xPrev u]
  exact h.prox_min u

/-- Under `IsBlackBoxOutput`, the next proximal center `x` is uniquely determined as
`VariationalAnalysis.proximalOp Γ (⟨lam, h.lam_pos.le⟩ : ℝ≥0) xPrev`. -/
theorem IsBlackBoxOutput.eq_proximalOp {φ : EuclideanSpace ℝ (Fin n) → EReal}
    {xPrev : EuclideanSpace ℝ (Fin n)} {χ ε : ℝ} {x y : EuclideanSpace ℝ (Fin n)}
    {Γ : EuclideanSpace ℝ (Fin n) → EReal} {lam : ℝ}
    (h : IsBlackBoxOutput φ xPrev χ ε x y Γ lam) :
    x = VariationalAnalysis.proximalOp Γ (⟨lam, h.lam_pos.le⟩ : ℝ≥0) xPrev := by
  have hprop : VariationalAnalysis.IsProperPotential Γ :=
    VariationalAnalysis.isProperPotential_iff.2
      ⟨h.isClosedProperConvex_model.ne_bot, h.isClosedProperConvex_model.exists_ne_top⟩
  have hτ : (0 : ℝ≥0) < (⟨lam, h.lam_pos.le⟩ : ℝ≥0) := NNReal.coe_pos.1 h.lam_pos
  exact (VariationalAnalysis.eq_proximalOp_iff_mem_moreauYosidaResolvent hprop
    h.isClosedProperConvex_model.convex_epigraph
    h.isClosedProperConvex_model.lowerSemicontinuous hτ).2 h.mem_moreauYosidaResolvent

/-- Under `IsBlackBoxOutput`, `y` is an `(ε + (1 - χ) * ‖y - xPrev‖ ^ 2 / (2 * lam))`-approximate
minimizer of the proximal subproblem `u ↦ φ u + ‖u - xPrev‖ ^ 2 / (2 * lam)` across `dom φ`. -/
theorem IsBlackBoxOutput.inexact_prox_gap {φ : EuclideanSpace ℝ (Fin n) → EReal}
    {xPrev : EuclideanSpace ℝ (Fin n)} {χ ε : ℝ} {x y : EuclideanSpace ℝ (Fin n)}
    {Γ : EuclideanSpace ℝ (Fin n) → EReal} {lam : ℝ}
    (h : IsBlackBoxOutput φ xPrev χ ε x y Γ lam)
    {u : EuclideanSpace ℝ (Fin n)} (hu : φ u ≠ ⊤) :
    (φ y).toReal + ‖y - xPrev‖ ^ 2 / (2 * lam) -
      ((φ u).toReal + ‖u - xPrev‖ ^ 2 / (2 * lam)) ≤
      ε + (1 - χ) * ‖y - xPrev‖ ^ 2 / (2 * lam) := by
  have hΓu_top : Γ u ≠ ⊤ := ne_top_of_le_ne_top hu (h.model_le u)
  have hΓx_bot : Γ x ≠ ⊥ := h.isClosedProperConvex_model.ne_bot x
  have hΓu_bot : Γ u ≠ ⊥ := h.isClosedProperConvex_model.ne_bot u
  have hmin := h.prox_min u
  rw [← EReal.coe_toReal h.model_x_ne_top hΓx_bot, ← EReal.coe_toReal hΓu_top hΓu_bot,
    ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff] at hmin
  have hle_φ : (Γ u).toReal ≤ (φ u).toReal :=
    EReal.toReal_le_toReal (h.model_le u) hΓu_bot hu
  have hinex := h.inexact_bound
  have hsplit : ‖y - xPrev‖ ^ 2 / (2 * lam) - χ / (2 * lam) * ‖y - xPrev‖ ^ 2 =
      (1 - χ) * ‖y - xPrev‖ ^ 2 / (2 * lam) := by ring
  linarith

/-- Concrete realization of `IsBlackBoxOutput` via the exact proximal operator: for any closed
proper convex `φ`, `xPrev ∈ dom φ`, `χ ∈ [0, 1)`, `0 ≤ ε`, and `0 < lam`, setting `Γ = φ` and
`x = y = VariationalAnalysis.proximalOp φ ⟨lam, hlam.le⟩ xPrev` satisfies
`IsBlackBoxOutput φ xPrev χ ε x x φ lam`. -/
theorem isBlackBoxOutput_exact_proximalOp {φ : EuclideanSpace ℝ (Fin n) → EReal}
    (hφ : IsClosedProperConvex φ) {xPrev : EuclideanSpace ℝ (Fin n)} (hxPrev : φ xPrev ≠ ⊤)
    {χ ε lam : ℝ} (hχ0 : 0 ≤ χ) (hχ1 : χ < 1) (hε : 0 ≤ ε) (hlam : 0 < lam) :
    let x := VariationalAnalysis.proximalOp φ (⟨lam, hlam.le⟩ : ℝ≥0) xPrev
    IsBlackBoxOutput φ xPrev χ ε x x φ lam := by
  dsimp only
  let τ : ℝ≥0 := ⟨lam, hlam.le⟩
  have hτ : 0 < τ := NNReal.coe_pos.1 hlam
  have hprop : VariationalAnalysis.IsProperPotential φ :=
    VariationalAnalysis.isProperPotential_iff.2 ⟨hφ.ne_bot, hφ.exists_ne_top⟩
  let x := VariationalAnalysis.proximalOp φ τ xPrev
  have hx_top : φ x ≠ ⊤ :=
    VariationalAnalysis.apply_proximalOp_ne_top hprop hφ.convex_epigraph hφ.lowerSemicontinuous
      hτ xPrev
  have hx_mem : x ∈ TauCeti.moreauYosidaResolvent φ τ xPrev :=
    VariationalAnalysis.proximalOp_mem_moreauYosidaResolvent hprop hφ.convex_epigraph
      hφ.lowerSemicontinuous hτ xPrev
  refine ⟨hxPrev, hχ0, hχ1, hε, hx_top, hx_top, hφ, hlam, fun _ ↦ le_rfl, fun u ↦ ?_, ?_⟩
  · have hmin := TauCeti.apply_add_le_apply_add_of_mem_moreauYosidaResolvent hτ hx_mem u
    rwa [dist_eq_norm, dist_eq_norm, norm_sub_rev xPrev x, norm_sub_rev xPrev u] at hmin
  · have hnonpos : χ / (2 * lam) * ‖x - xPrev‖ ^ 2 - ‖x - xPrev‖ ^ 2 / (2 * lam) ≤ 0 := by
      have heq : χ / (2 * lam) * ‖x - xPrev‖ ^ 2 - ‖x - xPrev‖ ^ 2 / (2 * lam) =
          -((1 - χ) * ‖x - xPrev‖ ^ 2 / (2 * lam)) := by ring
      rw [heq, neg_nonpos]
      have h1χ : 0 ≤ 1 - χ := sub_nonneg.2 hχ1.le
      positivity
    linarith

end BlackBox

/-! ### Proximal slope, residual, and approximate-subgradient properties -/

section SlopeAndResidual

variable {n : ℕ}

/-- The proximal step slope `s = lam⁻¹ • (xPrev - x)` associated with proximal center `xPrev`,
next center `x`, and step size `lam`. -/
def bbSlope (xPrev x : EuclideanSpace ℝ (Fin n)) (lam : ℝ) : EuclideanSpace ℝ (Fin n) :=
  lam⁻¹ • (xPrev - x)

/-- Unapplied definitional unfolding of `bbSlope`. -/
theorem bbSlope_def (xPrev x : EuclideanSpace ℝ (Fin n)) :
    bbSlope xPrev x = fun lam ↦ lam⁻¹ • (xPrev - x) := rfl

@[simp, grind =]
theorem bbSlope_apply (xPrev x : EuclideanSpace ℝ (Fin n)) (lam : ℝ) :
    bbSlope xPrev x lam = lam⁻¹ • (xPrev - x) := rfl

/-- The approximate-subgradient residual `η = (φ y).toReal - (Γ x).toReal - ⟪bbSlope xPrev x lam,
y - x⟫_ℝ` associated with a Black-Box step `(x, y, Γ, lam)` from `xPrev`. -/
def bbResidual (φ Γ : EuclideanSpace ℝ (Fin n) → EReal)
    (xPrev x y : EuclideanSpace ℝ (Fin n)) (lam : ℝ) : ℝ :=
  (φ y).toReal - (Γ x).toReal - ⟪bbSlope xPrev x lam, y - x⟫_ℝ

/-- Unapplied definitional unfolding of `bbResidual`. -/
theorem bbResidual_def (φ Γ : EuclideanSpace ℝ (Fin n) → EReal)
    (xPrev x y : EuclideanSpace ℝ (Fin n)) :
    bbResidual φ Γ xPrev x y =
      fun lam ↦ (φ y).toReal - (Γ x).toReal - ⟪bbSlope xPrev x lam, y - x⟫_ℝ := rfl

@[simp, grind =]
theorem bbResidual_apply (φ Γ : EuclideanSpace ℝ (Fin n) → EReal)
    (xPrev x y : EuclideanSpace ℝ (Fin n)) (lam : ℝ) :
    bbResidual φ Γ xPrev x y lam =
      (φ y).toReal - (Γ x).toReal - ⟪bbSlope xPrev x lam, y - x⟫_ℝ := rfl

/-- Under `IsBlackBoxOutput`, `bbSlope xPrev x lam` belongs to the exact subdifferential of the
model `Γ` at `x`. -/
theorem IsBlackBoxOutput.bbSlope_mem_subdifferential {φ : EuclideanSpace ℝ (Fin n) → EReal}
    {xPrev : EuclideanSpace ℝ (Fin n)} {χ ε : ℝ} {x y : EuclideanSpace ℝ (Fin n)}
    {Γ : EuclideanSpace ℝ (Fin n) → EReal} {lam : ℝ}
    (h : IsBlackBoxOutput φ xPrev χ ε x y Γ lam) :
    bbSlope xPrev x lam ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n))) Γ x := by
  have hτ : (0 : ℝ≥0) < (⟨lam, h.lam_pos.le⟩ : ℝ≥0) := NNReal.coe_pos.1 h.lam_pos
  exact VariationalAnalysis.mem_subdifferential_of_mem_moreauYosidaResolvent hτ
    h.isClosedProperConvex_model.ne_bot h.isClosedProperConvex_model.convex_epigraph
    h.isClosedProperConvex_model.exists_ne_top h.mem_moreauYosidaResolvent

/-- Global `EReal` subgradient lower bound on `Γ` at `x` with slope `bbSlope xPrev x lam`. -/
theorem IsBlackBoxOutput.ereal_model_ge_add_inner_bbSlope {φ : EuclideanSpace ℝ (Fin n) → EReal}
    {xPrev : EuclideanSpace ℝ (Fin n)} {χ ε : ℝ} {x y : EuclideanSpace ℝ (Fin n)}
    {Γ : EuclideanSpace ℝ (Fin n) → EReal} {lam : ℝ}
    (h : IsBlackBoxOutput φ xPrev χ ε x y Γ lam) (u : EuclideanSpace ℝ (Fin n)) :
    Γ x + ((⟪bbSlope xPrev x lam, u - x⟫_ℝ : ℝ) : EReal) ≤ Γ u := by
  have hsub := TauCeti.add_le_of_mem_subdifferential (innerₗ (EuclideanSpace ℝ (Fin n)))
    h.bbSlope_mem_subdifferential u
  rwa [innerₗ_apply_apply, real_inner_comm] at hsub

/-- Real-representative subgradient lower bound on `Γ` across `dom Γ` with slope
`bbSlope xPrev x lam`. -/
theorem IsBlackBoxOutput.toReal_model_ge_add_inner_bbSlope {φ : EuclideanSpace ℝ (Fin n) → EReal}
    {xPrev : EuclideanSpace ℝ (Fin n)} {χ ε : ℝ} {x y : EuclideanSpace ℝ (Fin n)}
    {Γ : EuclideanSpace ℝ (Fin n) → EReal} {lam : ℝ}
    (h : IsBlackBoxOutput φ xPrev χ ε x y Γ lam)
    {u : EuclideanSpace ℝ (Fin n)} (hu : Γ u ≠ ⊤) :
    (Γ x).toReal + ⟪bbSlope xPrev x lam, u - x⟫_ℝ ≤ (Γ u).toReal := by
  have hsub := TauCeti.toReal_add_le_toReal_of_mem_subdifferential
    (innerₗ (EuclideanSpace ℝ (Fin n))) h.bbSlope_mem_subdifferential hu
  rwa [innerₗ_apply_apply, real_inner_comm] at hsub

private lemma IsBlackBoxOutput.toReal_obj_ge_add_inner_sub_bbResidual
    {φ : EuclideanSpace ℝ (Fin n) → EReal}
    {xPrev : EuclideanSpace ℝ (Fin n)} {χ ε : ℝ} {x y : EuclideanSpace ℝ (Fin n)}
    {Γ : EuclideanSpace ℝ (Fin n) → EReal} {lam : ℝ}
    (h : IsBlackBoxOutput φ xPrev χ ε x y Γ lam)
    {u : EuclideanSpace ℝ (Fin n)} (hu : φ u ≠ ⊤) :
    (φ y).toReal + ⟪bbSlope xPrev x lam, u - y⟫_ℝ - bbResidual φ Γ xPrev x y lam ≤
      (φ u).toReal := by
  have hΓu_top : Γ u ≠ ⊤ := ne_top_of_le_ne_top hu (h.model_le u)
  have hmod := h.toReal_model_ge_add_inner_bbSlope hΓu_top
  have hle_φ : (Γ u).toReal ≤ (φ u).toReal :=
    EReal.toReal_le_toReal (h.model_le u) (h.isClosedProperConvex_model.ne_bot u) hu
  have hsplit : ⟪bbSlope xPrev x lam, u - x⟫_ℝ =
      ⟪bbSlope xPrev x lam, u - y⟫_ℝ + ⟪bbSlope xPrev x lam, y - x⟫_ℝ := by
    rw [← inner_add_right, sub_add_sub_cancel]
  rw [bbResidual_apply]
  linarith

/-- Under `IsBlackBoxOutput`, the residual `bbResidual φ Γ xPrev x y lam` is nonnegative. -/
theorem IsBlackBoxOutput.bbResidual_nonneg {φ : EuclideanSpace ℝ (Fin n) → EReal}
    {xPrev : EuclideanSpace ℝ (Fin n)} {χ ε : ℝ} {x y : EuclideanSpace ℝ (Fin n)}
    {Γ : EuclideanSpace ℝ (Fin n) → EReal} {lam : ℝ}
    (h : IsBlackBoxOutput φ xPrev χ ε x y Γ lam) :
    0 ≤ bbResidual φ Γ xPrev x y lam := by
  have hy := h.toReal_obj_ge_add_inner_sub_bbResidual h.y_ne_top
  rw [sub_self, inner_zero_right, add_zero] at hy
  linarith

/-- Under `IsBlackBoxOutput`, `0 ≤ 2 * lam * bbResidual φ Γ xPrev x y lam`. -/
theorem IsBlackBoxOutput.two_mul_lam_mul_bbResidual_nonneg {φ : EuclideanSpace ℝ (Fin n) → EReal}
    {xPrev : EuclideanSpace ℝ (Fin n)} {χ ε : ℝ} {x y : EuclideanSpace ℝ (Fin n)}
    {Γ : EuclideanSpace ℝ (Fin n) → EReal} {lam : ℝ}
    (h : IsBlackBoxOutput φ xPrev χ ε x y Γ lam) :
    0 ≤ 2 * lam * bbResidual φ Γ xPrev x y lam :=
  mul_nonneg (mul_nonneg zero_le_two h.lam_pos.le) h.bbResidual_nonneg

/-- Under `IsBlackBoxOutput`, `bbSlope xPrev x lam` belongs to the
`(bbResidual φ Γ xPrev x y lam)`-approximate subdifferential of `φ` at `y`. -/
theorem IsBlackBoxOutput.bbSlope_mem_approxSubdifferential {φ : EuclideanSpace ℝ (Fin n) → EReal}
    {xPrev : EuclideanSpace ℝ (Fin n)} {χ ε : ℝ} {x y : EuclideanSpace ℝ (Fin n)}
    {Γ : EuclideanSpace ℝ (Fin n) → EReal} {lam : ℝ}
    (h : IsBlackBoxOutput φ xPrev χ ε x y Γ lam) :
    bbSlope xPrev x lam ∈
      approxSubdifferential (innerₗ (EuclideanSpace ℝ (Fin n)))
        (bbResidual φ Γ xPrev x y lam) φ y := by
  rw [approxSubdifferential, TauCeti.mem_epsSubdifferential_iff_forall_toReal_add_sub_le
    (innerₗ (EuclideanSpace ℝ (Fin n))) h.obj_ne_bot h.y_ne_top]
  intro u hu
  rw [innerₗ_apply_apply, real_inner_comm]
  exact h.toReal_obj_ge_add_inner_sub_bbResidual hu

/-- Under `IsBlackBoxOutput`, `2 * lam * bbResidual φ Γ xPrev x y lam` is bounded above by
`2 * lam * ε - ‖y - x‖ ^ 2 + (1 - χ) * ‖y - xPrev‖ ^ 2`. -/
theorem IsBlackBoxOutput.two_mul_lam_mul_bbResidual_le {φ : EuclideanSpace ℝ (Fin n) → EReal}
    {xPrev : EuclideanSpace ℝ (Fin n)} {χ ε : ℝ} {x y : EuclideanSpace ℝ (Fin n)}
    {Γ : EuclideanSpace ℝ (Fin n) → EReal} {lam : ℝ}
    (h : IsBlackBoxOutput φ xPrev χ ε x y Γ lam) :
    2 * lam * bbResidual φ Γ xPrev x y lam ≤
      2 * lam * ε - ‖y - x‖ ^ 2 + (1 - χ) * ‖y - xPrev‖ ^ 2 := by
  have hlam : 0 < lam := h.lam_pos
  have hinex := mul_le_mul_of_nonneg_left h.inexact_bound (by positivity : 0 ≤ 2 * lam)
  have hscale : 2 * lam * ((φ y).toReal + χ / (2 * lam) * ‖y - xPrev‖ ^ 2 -
      ((Γ x).toReal + ‖x - xPrev‖ ^ 2 / (2 * lam))) =
      2 * lam * ((φ y).toReal - (Γ x).toReal) + χ * ‖y - xPrev‖ ^ 2 - ‖x - xPrev‖ ^ 2 := by
    field_simp [hlam.ne']
    ring
  rw [hscale] at hinex
  have hinner : 2 * lam * ⟪bbSlope xPrev x lam, y - x⟫_ℝ = 2 * ⟪xPrev - x, y - x⟫_ℝ := by
    rw [bbSlope_apply, real_inner_smul_left]
    field_simp [hlam.ne']
  have hpol : ‖y - xPrev‖ ^ 2 =
      ‖y - x‖ ^ 2 - 2 * ⟪xPrev - x, y - x⟫_ℝ + ‖x - xPrev‖ ^ 2 := by
    have hsub : y - xPrev = (y - x) - (xPrev - x) := by abel
    rw [hsub, norm_sub_sq_real (y - x) (xPrev - x), real_inner_comm (y - x) (xPrev - x),
      norm_sub_rev xPrev x]
  rw [bbResidual_apply]
  have hexpand : 2 * lam * ((φ y).toReal - (Γ x).toReal - ⟪bbSlope xPrev x lam, y - x⟫_ℝ) =
      2 * lam * ((φ y).toReal - (Γ x).toReal) - 2 * lam * ⟪bbSlope xPrev x lam, y - x⟫_ℝ := by
    ring
  rw [hexpand, hinner]
  linarith

end SlopeAndResidual

/-! ### Intrinsic-convexity recovery and proximal contraction inequality -/

section ZetaLowerBoundAndContraction

variable {n : ℕ}

private lemma ereal_add_coe_ne_top_iff (w : EReal) (r : ℝ) :
    w + (r : EReal) ≠ ⊤ ↔ w ≠ ⊤ := by
  induction w with
  | bot => simp
  | top => simp
  | coe s => rw [← EReal.coe_add]; simp

private lemma ereal_toReal_add_coe {w : EReal} (htop : w ≠ ⊤) (hbot : w ≠ ⊥) (r : ℝ) :
    (w + (r : EReal)).toReal = w.toReal + r := by
  conv_lhs => rw [← EReal.coe_toReal htop hbot, ← EReal.coe_add, EReal.toReal_coe]

private lemma norm_smul_add_smul_sub_sq {a b : ℝ} (hab : a + b = 1)
    (z₁ z₂ c : EuclideanSpace ℝ (Fin n)) :
    ‖(a • z₁ + b • z₂) - c‖ ^ 2 =
      a * ‖z₁ - c‖ ^ 2 + b * ‖z₂ - c‖ ^ 2 - a * b * ‖z₁ - z₂‖ ^ 2 := by
  have hshift : (a • z₁ + b • z₂) - c = a • (z₁ - c) + b • (z₂ - c) := by
    calc (a • z₁ + b • z₂) - c = (a • z₁ + b • z₂) - (a + b) • c := by rw [hab, one_smul]
      _ = a • (z₁ - c) + b • (z₂ - c) := by module
  have hdiff : (z₁ - c) - (z₂ - c) = z₁ - z₂ := by abel
  rw [hshift, norm_add_sq_real (a • (z₁ - c)) (b • (z₂ - c)),
    norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
    mul_pow, mul_pow, sq_abs, sq_abs, real_inner_smul_left, real_inner_smul_right,
    ← hdiff, norm_sub_sq_real (z₁ - c) (z₂ - c)]
  have hb : b = 1 - a := by linarith
  subst hb
  ring

private lemma isStrongConvexEReal_sub_half_norm_sub_sq {μ ν : ℝ}
    {φ : EuclideanSpace ℝ (Fin n) → EReal} (hφ : TauCeti.IsStrongConvexEReal μ φ)
    (c : EuclideanSpace ℝ (Fin n)) :
    TauCeti.IsStrongConvexEReal (μ - ν)
      (fun z ↦ φ z + ((-((ν / 2) * ‖z - c‖ ^ 2) : ℝ) : EReal)) := by
  let φTilde : EuclideanSpace ℝ (Fin n) → EReal :=
    fun z ↦ φ z + ((-((ν / 2) * ‖z - c‖ ^ 2) : ℝ) : EReal)
  rw [TauCeti.isStrongConvexEReal_iff] at hφ ⊢
  obtain ⟨hbot, hconv_dom, hsc⟩ := hφ
  have hbot' : ∀ z, φTilde z ≠ ⊥ := fun z ↦
    EReal.add_ne_bot_iff.2 ⟨hbot z, EReal.coe_ne_bot _⟩
  have hdom_iff : ∀ z, φTilde z ≠ ⊤ ↔ φ z ≠ ⊤ := fun z ↦
    ereal_add_coe_ne_top_iff (φ z) (-((ν / 2) * ‖z - c‖ ^ 2))
  have hdom_eq : {z | φTilde z ≠ ⊤} = {z | φ z ≠ ⊤} := by
    ext z; exact hdom_iff z
  have htoReal : ∀ z, φ z ≠ ⊤ → (φTilde z).toReal = (φ z).toReal - (ν / 2) * ‖z - c‖ ^ 2 :=
    fun z hz ↦ by
      dsimp only [φTilde]
      rw [ereal_toReal_add_coe hz (hbot z)]
      ring
  refine ⟨hbot', hdom_eq ▸ hconv_dom, fun z₁ hz₁ z₂ hz₂ a b ha hb hab ↦ ?_⟩
  have hz₁' : φ z₁ ≠ ⊤ := (hdom_iff z₁).1 hz₁
  have hz₂' : φ z₂ ≠ ⊤ := (hdom_iff z₂).1 hz₂
  have hcomb' : φ (a • z₁ + b • z₂) ≠ ⊤ := hconv_dom hz₁' hz₂' ha hb hab
  have ineq := hsc hz₁' hz₂' ha hb hab
  simp only [smul_eq_mul] at ineq ⊢
  rw [htoReal _ hcomb', htoReal z₁ hz₁', htoReal z₂ hz₂',
    norm_smul_add_smul_sub_sq hab z₁ z₂ c]
  linarith

/-- **Quadratic lower bound on `φ` recovering `intrinsicConvexity φ - ν`.** Under
`IsBlackBoxOutput φ xPrev χ ε x y Γ lam`, `IsClosedProperConvex φ`, and
`IsClosedProperStronglyConvex ν Γ`, for every `ζ ∈ [0, 1)` and `u ∈ dom φ`:
`(φ y).toReal + ⟪bbSlope xPrev x lam, u - y⟫_ℝ + (ζ * (intrinsicConvexity φ - ν) / 2) *
‖u - y‖ ^ 2 - bbResidual φ Γ xPrev x y lam / (1 - ζ) + (ζ / (1 - ζ)) * (ν / 2) * ‖y - x‖ ^ 2 +
(ν / 2) * ‖u - x‖ ^ 2 ≤ (φ u).toReal`. -/
theorem IsBlackBoxOutput.toReal_ge_zeta_lower_bound {φ : EuclideanSpace ℝ (Fin n) → EReal}
    {xPrev : EuclideanSpace ℝ (Fin n)} {χ ε : ℝ} {x y : EuclideanSpace ℝ (Fin n)}
    {Γ : EuclideanSpace ℝ (Fin n) → EReal} {lam ν ζ : ℝ}
    (h : IsBlackBoxOutput φ xPrev χ ε x y Γ lam)
    (hφ : IsClosedProperConvex φ) (hΓν : IsClosedProperStronglyConvex ν Γ)
    (hζ0 : 0 ≤ ζ) (hζ1 : ζ < 1)
    {u : EuclideanSpace ℝ (Fin n)} (hu : φ u ≠ ⊤) :
    (φ y).toReal + ⟪bbSlope xPrev x lam, u - y⟫_ℝ +
      (ζ * (intrinsicConvexity φ - ν) / 2) * ‖u - y‖ ^ 2 -
      bbResidual φ Γ xPrev x y lam / (1 - ζ) +
      (ζ / (1 - ζ)) * (ν / 2) * ‖y - x‖ ^ 2 + (ν / 2) * ‖u - x‖ ^ 2 ≤ (φ u).toReal := by
  let μ := intrinsicConvexity φ
  let s := bbSlope xPrev x lam
  let η := bbResidual φ Γ xPrev x y lam
  let φTilde : EuclideanSpace ℝ (Fin n) → EReal :=
    fun z ↦ φ z + ((-((ν / 2) * ‖z - xPrev‖ ^ 2) : ℝ) : EReal)
  let sTilde : EuclideanSpace ℝ (Fin n) := s + ν • (xPrev - x)
  let ηTilde : ℝ := η - (ν / 2) * ‖y - x‖ ^ 2
  have hsc_tilde : TauCeti.IsStrongConvexEReal (μ - ν) φTilde :=
    isStrongConvexEReal_sub_half_norm_sub_sq
      (isStrongConvexEReal_intrinsicConvexity hφ.ne_bot hφ.convex_epigraph) xPrev
  have hbot_tilde : ∀ z, φTilde z ≠ ⊥ :=
    (TauCeti.isStrongConvexEReal_iff.mp hsc_tilde).1
  have hdom_tilde : ∀ z, φTilde z ≠ ⊤ ↔ φ z ≠ ⊤ := fun z ↦
    ereal_add_coe_ne_top_iff (φ z) (-((ν / 2) * ‖z - xPrev‖ ^ 2))
  have htoReal_tilde : ∀ z, φ z ≠ ⊤ →
      (φTilde z).toReal = (φ z).toReal - (ν / 2) * ‖z - xPrev‖ ^ 2 := fun z hz ↦ by
    dsimp only [φTilde]
    rw [ereal_toReal_add_coe hz (hφ.ne_bot z)]
    ring
  have hpol_shift : ∀ z : EuclideanSpace ℝ (Fin n),
      ‖z - xPrev‖ ^ 2 = ‖z - x‖ ^ 2 - 2 * ⟪xPrev - x, z - x⟫_ℝ + ‖xPrev - x‖ ^ 2 := fun z ↦ by
    have hsub : z - xPrev = (z - x) - (xPrev - x) := by abel
    rw [hsub, norm_sub_sq_real (z - x) (xPrev - x), real_inner_comm (z - x) (xPrev - x)]
  have htilde_ineq : ∀ z, φ z ≠ ⊤ →
      (φTilde y).toReal + ⟪sTilde, z - y⟫_ℝ - ηTilde ≤ (φTilde z).toReal := fun z hz ↦ by
    have hΓz_top : Γ z ≠ ⊤ := ne_top_of_le_ne_top hz (h.model_le z)
    have hsc_Γ := TauCeti.toReal_add_inner_add_half_mul_norm_sq_le_of_mem_subdifferential
      hΓν.isStrongConvexEReal h.bbSlope_mem_subdifferential hΓz_top
    have hle_φ : (Γ z).toReal ≤ (φ z).toReal :=
      EReal.toReal_le_toReal (h.model_le z) (hΓν.ne_bot z) hz
    change (Γ x).toReal + ⟪z - x, s⟫_ℝ + (ν / 2) * ‖z - x‖ ^ 2 ≤ (Γ z).toReal at hsc_Γ
    rw [real_inner_comm s (z - x)] at hsc_Γ
    rw [htoReal_tilde y h.y_ne_top, htoReal_tilde z hz]
    have hinner_expand : ⟪sTilde, z - y⟫_ℝ =
        ⟪s, z - x⟫_ℝ - ⟪s, y - x⟫_ℝ + ν * ⟪xPrev - x, z - x⟫_ℝ - ν * ⟪xPrev - x, y - x⟫_ℝ := by
      dsimp only [sTilde]
      have hzy : z - y = (z - x) - (y - x) := by abel
      rw [hzy, inner_add_left, inner_sub_right s (z - x) (y - x),
        real_inner_smul_left, inner_sub_right (xPrev - x) (z - x) (y - x)]
      ring
    have hη_eq : η = (φ y).toReal - (Γ x).toReal - ⟪s, y - x⟫_ℝ := rfl
    dsimp only [ηTilde]
    rw [hη_eq, hinner_expand, hpol_shift y, hpol_shift z]
    linarith
  have hs_tilde_mem : sTilde ∈
      approxSubdifferential (innerₗ (EuclideanSpace ℝ (Fin n))) ηTilde φTilde y := by
    rw [approxSubdifferential, TauCeti.mem_epsSubdifferential_iff_forall_toReal_add_sub_le
      (innerₗ (EuclideanSpace ℝ (Fin n))) hbot_tilde ((hdom_tilde y).2 h.y_ne_top)]
    intro z hz
    rw [innerₗ_apply_apply, real_inner_comm]
    exact htilde_ineq z ((hdom_tilde z).1 hz)
  have hzeta := toReal_ge_of_isStrongConvexEReal_of_mem_approxSubdifferential_zeta
    hsc_tilde hs_tilde_mem hζ0 hζ1 ((hdom_tilde u).2 hu)
  rw [htoReal_tilde y h.y_ne_top, htoReal_tilde u hu] at hzeta
  have hs_tilde_uy : ⟪sTilde, u - y⟫_ℝ =
      ⟪s, u - y⟫_ℝ + ν * (⟪xPrev - x, u - x⟫_ℝ - ⟪xPrev - x, y - x⟫_ℝ) := by
    dsimp only [sTilde]
    have huy : u - y = (u - x) - (y - x) := by abel
    rw [inner_add_left, real_inner_smul_left]
    conv_lhs => rhs; rw [huy, inner_sub_right]
  have h1ζ : 1 - ζ ≠ 0 := (sub_pos.2 hζ1).ne'
  have hdiv_η : ηTilde / (1 - ζ) =
      η / (1 - ζ) - ((1 - ζ)⁻¹ * (ν / 2)) * ‖y - x‖ ^ 2 := by
    dsimp only [ηTilde]
    ring
  have hcoeff : ((1 - ζ)⁻¹ - 1) * (ν / 2) * ‖y - x‖ ^ 2 =
      (ζ / (1 - ζ)) * (ν / 2) * ‖y - x‖ ^ 2 := by
    congr 1
    field_simp [h1ζ]
    ring
  rw [hs_tilde_uy, hdiv_η, hpol_shift y, hpol_shift u] at hzeta
  change (φ y).toReal + ⟪s, u - y⟫_ℝ + (ζ * (μ - ν) / 2) * ‖u - y‖ ^ 2 - η / (1 - ζ) +
    (ζ / (1 - ζ)) * (ν / 2) * ‖y - x‖ ^ 2 + (ν / 2) * ‖u - x‖ ^ 2 ≤ (φ u).toReal
  linarith

/-- **Direct `ζ`-quadratic lower bound on `φ`** obtained without subtracting the model curvature
`ν`: for `ζ ∈ [0, 1)` and `u ∈ dom φ`, `(φ y).toReal + ⟪bbSlope xPrev x lam, u - y⟫_ℝ +
(ζ * intrinsicConvexity φ / 2) * ‖u - y‖ ^ 2 - bbResidual φ Γ xPrev x y lam / (1 - ζ) ≤
(φ u).toReal`. -/
theorem IsBlackBoxOutput.toReal_ge_direct_zeta_lower_bound {φ : EuclideanSpace ℝ (Fin n) → EReal}
    {xPrev : EuclideanSpace ℝ (Fin n)} {χ ε : ℝ} {x y : EuclideanSpace ℝ (Fin n)}
    {Γ : EuclideanSpace ℝ (Fin n) → EReal} {lam ζ : ℝ}
    (h : IsBlackBoxOutput φ xPrev χ ε x y Γ lam)
    (hφ : IsClosedProperConvex φ) (hζ0 : 0 ≤ ζ) (hζ1 : ζ < 1)
    {u : EuclideanSpace ℝ (Fin n)} (hu : φ u ≠ ⊤) :
    (φ y).toReal + ⟪bbSlope xPrev x lam, u - y⟫_ℝ +
      (ζ * intrinsicConvexity φ / 2) * ‖u - y‖ ^ 2 -
      bbResidual φ Γ xPrev x y lam / (1 - ζ) ≤ (φ u).toReal := by
  have hmain := toReal_ge_of_isStrongConvexEReal_of_mem_approxSubdifferential_zeta
    (isStrongConvexEReal_intrinsicConvexity hφ.ne_bot hφ.convex_epigraph)
    h.bbSlope_mem_approxSubdifferential hζ0 hζ1 hu
  linarith

/-- **Cauchy–Schwarz quadratic comparison** showing that the two `ν`-quadratic terms in
`IsBlackBoxOutput.toReal_ge_zeta_lower_bound` dominate `(ζ * ν / 2) * ‖u - y‖ ^ 2` whenever
`ζ ∈ [0, 1)` and `0 ≤ ν`, so `toReal_ge_zeta_lower_bound` is at least as tight as
`toReal_ge_direct_zeta_lower_bound`. -/
theorem zeta_nu_quad_ge_norm_sub_sq {ζ ν : ℝ} (hζ0 : 0 ≤ ζ) (hζ1 : ζ < 1) (hν0 : 0 ≤ ν)
    (x y u : EuclideanSpace ℝ (Fin n)) :
    (ζ * ν / 2) * ‖u - y‖ ^ 2 ≤
      (ζ / (1 - ζ)) * (ν / 2) * ‖y - x‖ ^ 2 + (ν / 2) * ‖u - x‖ ^ 2 := by
  have h1ζ : 0 < 1 - ζ := sub_pos.2 hζ1
  have htri : ‖u - y‖ ≤ ‖y - x‖ + ‖u - x‖ := by
    calc ‖u - y‖ = ‖(u - x) - (y - x)‖ := by congr 1; abel
      _ ≤ ‖u - x‖ + ‖y - x‖ := norm_sub_le _ _
      _ = ‖y - x‖ + ‖u - x‖ := add_comm _ _
  have hsq : ‖u - y‖ ^ 2 ≤ (‖y - x‖ + ‖u - x‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) htri 2
  have hmul_tri : (ζ * ν / 2) * ‖u - y‖ ^ 2 ≤ (ζ * ν / 2) * (‖y - x‖ + ‖u - x‖) ^ 2 :=
    mul_le_mul_of_nonneg_left hsq (by positivity)
  refine hmul_tri.trans (le_of_mul_le_mul_left ?_ h1ζ)
  have hlhs : (1 - ζ) * ((ζ * ν / 2) * (‖y - x‖ + ‖u - x‖) ^ 2) =
      (ν / 2) * (ζ * (1 - ζ) * (‖y - x‖ + ‖u - x‖) ^ 2) := by ring
  have hrhs : (1 - ζ) * ((ζ / (1 - ζ)) * (ν / 2) * ‖y - x‖ ^ 2 + (ν / 2) * ‖u - x‖ ^ 2) =
      (ν / 2) * (ζ * ‖y - x‖ ^ 2 + (1 - ζ) * ‖u - x‖ ^ 2) := by
    field_simp [h1ζ.ne']
  rw [hlhs, hrhs]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hsos : (ζ * ‖y - x‖ ^ 2 + (1 - ζ) * ‖u - x‖ ^ 2) -
      ζ * (1 - ζ) * (‖y - x‖ + ‖u - x‖) ^ 2 =
      (ζ * ‖y - x‖ - (1 - ζ) * ‖u - x‖) ^ 2 := by ring
  nlinarith [sq_nonneg (ζ * ‖y - x‖ - (1 - ζ) * ‖u - x‖)]

/-- **Black-Box proximal contraction inequality (`toReal` form).** For `IsClosedProperConvex φ`,
`IsBlackBoxOutput φ xPrev χ ε x y Γ lam`, `IsClosedProperStronglyConvex ν Γ` with
`0 ≤ ν ≤ intrinsicConvexity φ`, and `u ∈ dom φ`:
`2 * lam * ((φ y).toReal - (φ u).toReal) ≤ 2 * lam * ε / (1 - χ) + ‖xPrev - u‖ ^ 2 -
(1 + fscoSigma χ lam (intrinsicConvexity φ) ν) * ‖x - u‖ ^ 2`. -/
theorem IsBlackBoxOutput.two_mul_lam_mul_sub_le {φ : EuclideanSpace ℝ (Fin n) → EReal}
    {xPrev : EuclideanSpace ℝ (Fin n)} {χ ε : ℝ} {x y : EuclideanSpace ℝ (Fin n)}
    {Γ : EuclideanSpace ℝ (Fin n) → EReal} {lam ν : ℝ}
    (h : IsBlackBoxOutput φ xPrev χ ε x y Γ lam)
    (hφ : IsClosedProperConvex φ) (hΓν : IsClosedProperStronglyConvex ν Γ)
    (hν0 : 0 ≤ ν) (hνμ : ν ≤ intrinsicConvexity φ)
    {u : EuclideanSpace ℝ (Fin n)} (hu : φ u ≠ ⊤) :
    2 * lam * ((φ y).toReal - (φ u).toReal) ≤
      2 * lam * ε / (1 - χ) + ‖xPrev - u‖ ^ 2 -
        (1 + fscoSigma χ lam (intrinsicConvexity φ) ν) * ‖x - u‖ ^ 2 := by
  let μ := intrinsicConvexity φ
  have hlam : 0 < lam := h.lam_pos
  have hχ0 : 0 ≤ χ := h.chi_nonneg
  have hχ1 : χ < 1 := h.chi_lt_one
  have h1χ : 0 < 1 - χ := sub_pos.2 hχ1
  have hzeta := mul_le_mul_of_nonneg_left
    (h.toReal_ge_zeta_lower_bound hφ hΓν hχ0 hχ1 hu) (by positivity : 0 ≤ 2 * lam)
  have h4pt : ‖xPrev - u‖ ^ 2 - ‖x - u‖ ^ 2 - (‖xPrev - y‖ ^ 2 - ‖x - y‖ ^ 2) =
      -2 * lam * ⟪bbSlope xPrev x lam, u - y⟫_ℝ := by
    have hs : -2 * lam * ⟪bbSlope xPrev x lam, u - y⟫_ℝ = -2 * ⟪xPrev - x, u - y⟫_ℝ := by
      rw [bbSlope_apply, real_inner_smul_left]
      field_simp [hlam.ne']
    rw [hs]
    have h1 : xPrev - u = (xPrev - x) - (u - x) := by abel
    have h2 : xPrev - y = (xPrev - x) - (y - x) := by abel
    have h3 : u - y = (u - x) - (y - x) := by abel
    rw [h1, h2, h3, norm_sub_sq_real (xPrev - x) (u - x),
      norm_sub_sq_real (xPrev - x) (y - x), norm_sub_rev x u, norm_sub_rev x y,
      inner_sub_right (xPrev - x) (u - x) (y - x)]
    ring
  have hη_div : 2 * lam * (bbResidual φ Γ xPrev x y lam / (1 - χ)) ≤
      2 * lam * ε / (1 - χ) - ‖x - y‖ ^ 2 / (1 - χ) + ‖xPrev - y‖ ^ 2 := by
    have hres := div_le_div_of_nonneg_right h.two_mul_lam_mul_bbResidual_le h1χ.le
    rw [norm_sub_rev y x, norm_sub_rev y xPrev] at hres
    have hrhs : (2 * lam * ε - ‖x - y‖ ^ 2 + (1 - χ) * ‖xPrev - y‖ ^ 2) / (1 - χ) =
        2 * lam * ε / (1 - χ) - ‖x - y‖ ^ 2 / (1 - χ) + ‖xPrev - y‖ ^ 2 := by
      field_simp [h1χ.ne']
    have hlhs : 2 * lam * (bbResidual φ Γ xPrev x y lam / (1 - χ)) =
        (2 * lam * bbResidual φ Γ xPrev x y lam) / (1 - χ) := (mul_div_assoc _ _ _).symm
    linarith
  have htelesc : 2 * lam * ((φ y).toReal - (φ u).toReal) ≤
      2 * lam * ε / (1 - χ) + ‖xPrev - u‖ ^ 2 - (1 + ν * lam) * ‖x - u‖ ^ 2 -
        χ * (((1 + ν * lam) / (1 - χ)) * ‖x - y‖ ^ 2 + (μ - ν) * lam * ‖u - y‖ ^ 2) := by
    rw [norm_sub_rev y x, norm_sub_rev u x] at hzeta
    have hexp_zeta :
        2 * lam * ((φ y).toReal + ⟪bbSlope xPrev x lam, u - y⟫_ℝ +
          (χ * (μ - ν) / 2) * ‖u - y‖ ^ 2 -
          bbResidual φ Γ xPrev x y lam / (1 - χ) +
          (χ / (1 - χ)) * (ν / 2) * ‖x - y‖ ^ 2 + (ν / 2) * ‖x - u‖ ^ 2) =
        2 * lam * (φ y).toReal + 2 * lam * ⟪bbSlope xPrev x lam, u - y⟫_ℝ +
          χ * (μ - ν) * lam * ‖u - y‖ ^ 2 -
          2 * lam * (bbResidual φ Γ xPrev x y lam / (1 - χ)) +
          (χ * ν * lam / (1 - χ)) * ‖x - y‖ ^ 2 + ν * lam * ‖x - u‖ ^ 2 := by ring
    change _ ≤ 2 * lam * (φ u).toReal at hzeta
    rw [hexp_zeta] at hzeta
    have hcoeff_xy :
        ‖x - y‖ ^ 2 - (χ * ν * lam / (1 - χ)) * ‖x - y‖ ^ 2 - ‖x - y‖ ^ 2 / (1 - χ) =
          -(χ * (((1 + ν * lam) / (1 - χ)) * ‖x - y‖ ^ 2)) := by
      field_simp [h1χ.ne']
      ring
    have hdist_chi :
        χ * (((1 + ν * lam) / (1 - χ)) * ‖x - y‖ ^ 2 + (μ - ν) * lam * ‖u - y‖ ^ 2) =
          χ * (((1 + ν * lam) / (1 - χ)) * ‖x - y‖ ^ 2) + χ * (μ - ν) * lam * ‖u - y‖ ^ 2 := by
      ring
    rw [hdist_chi]
    linarith
  have hquad_sigma :
      (fscoSigma χ lam μ ν - ν * lam) * ‖x - u‖ ^ 2 ≤
        χ * (((1 + ν * lam) / (1 - χ)) * ‖x - y‖ ^ 2 + (μ - ν) * lam * ‖u - y‖ ^ 2) := by
    let A : ℝ := (1 + ν * lam) / (1 - χ)
    let B : ℝ := (μ - ν) * lam
    have hA_pos : 0 < A := div_pos (by linarith [mul_nonneg hν0 hlam.le]) h1χ
    have hB_nonneg : 0 ≤ B := mul_nonneg (sub_nonneg.2 hνμ) hlam.le
    have hAB_pos : 0 < A + B := add_pos_of_pos_of_nonneg hA_pos hB_nonneg
    have htri : ‖x - u‖ ≤ ‖x - y‖ + ‖u - y‖ := by
      calc ‖x - u‖ = ‖(x - y) - (u - y)‖ := by congr 1; abel
        _ ≤ ‖x - y‖ + ‖u - y‖ := norm_sub_le _ _
    have hsq : ‖x - u‖ ^ 2 ≤ (‖x - y‖ + ‖u - y‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) htri 2
    have hcs : A * B * (‖x - y‖ + ‖u - y‖) ^ 2 ≤
        (A + B) * (A * ‖x - y‖ ^ 2 + B * ‖u - y‖ ^ 2) := by
      have hsos : (A + B) * (A * ‖x - y‖ ^ 2 + B * ‖u - y‖ ^ 2) -
          A * B * (‖x - y‖ + ‖u - y‖) ^ 2 =
          (A * ‖x - y‖ - B * ‖u - y‖) ^ 2 := by ring
      nlinarith [sq_nonneg (A * ‖x - y‖ - B * ‖u - y‖)]
    have hdiv : (A * B / (A + B)) * ‖x - u‖ ^ 2 ≤ A * ‖x - y‖ ^ 2 + B * ‖u - y‖ ^ 2 := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hAB_pos, mul_comm _ (A + B)]
      exact (mul_le_mul_of_nonneg_left hsq (mul_nonneg hA_pos.le hB_nonneg)).trans hcs
    let D : ℝ := 1 + μ * lam + χ * lam * (ν - μ)
    have hD : 0 < D := fscoSigma_denom_pos hχ1 hlam hν0 hνμ
    have hsigma_diff : fscoSigma χ lam μ ν - ν * lam = χ * (A * B / (A + B)) := by
      have hlhs : (fscoSigma χ lam μ ν - ν * lam) * D = χ * lam * (μ - ν) * (1 + ν * lam) := by
        dsimp only [D]
        rw [fscoSigma_def, sub_mul, div_mul_cancel₀ _ hD.ne']
        ring
      have hAB_mul : (1 - χ) * (A + B) = D := by
        dsimp only [A, B, D]
        rw [mul_add, mul_div_cancel₀ _ h1χ.ne']
        ring
      have hprod_mul : (1 - χ) * (A * B) = lam * (μ - ν) * (1 + ν * lam) := by
        dsimp only [A, B]
        rw [← mul_assoc, mul_div_cancel₀ _ h1χ.ne']
        ring
      have hrhs : χ * (A * B / (A + B)) * D = χ * lam * (μ - ν) * (1 + ν * lam) := by
        calc χ * (A * B / (A + B)) * D
            = χ * (A * B / (A + B)) * ((1 - χ) * (A + B)) := by rw [hAB_mul]
          _ = χ * ((1 - χ) * ((A * B / (A + B)) * (A + B))) := by ring
          _ = χ * ((1 - χ) * (A * B)) := by rw [div_mul_cancel₀ _ hAB_pos.ne']
          _ = χ * lam * (μ - ν) * (1 + ν * lam) := by rw [hprod_mul]; ring
      exact mul_right_cancel₀ hD.ne' (hlhs.trans hrhs.symm)
    rw [hsigma_diff, mul_assoc]
    exact mul_le_mul_of_nonneg_left hdiv hχ0
  change 2 * lam * ((φ y).toReal - (φ u).toReal) ≤
    2 * lam * ε / (1 - χ) + ‖xPrev - u‖ ^ 2 - (1 + fscoSigma χ lam μ ν) * ‖x - u‖ ^ 2
  linarith

/-- **Global `EReal` Black-Box proximal contraction inequality** valid for every
`u : EuclideanSpace ℝ (Fin n)`:
`((2 * lam : ℝ) : EReal) * (φ y - φ u) ≤ ((2 * lam * ε / (1 - χ) + ‖xPrev - u‖ ^ 2 -
(1 + fscoSigma χ lam (intrinsicConvexity φ) ν) * ‖x - u‖ ^ 2 : ℝ) : EReal)`. -/
theorem IsBlackBoxOutput.ereal_two_mul_lam_contraction {φ : EuclideanSpace ℝ (Fin n) → EReal}
    {xPrev : EuclideanSpace ℝ (Fin n)} {χ ε : ℝ} {x y : EuclideanSpace ℝ (Fin n)}
    {Γ : EuclideanSpace ℝ (Fin n) → EReal} {lam ν : ℝ}
    (h : IsBlackBoxOutput φ xPrev χ ε x y Γ lam)
    (hφ : IsClosedProperConvex φ) (hΓν : IsClosedProperStronglyConvex ν Γ)
    (hν0 : 0 ≤ ν) (hνμ : ν ≤ intrinsicConvexity φ)
    (u : EuclideanSpace ℝ (Fin n)) :
    ((2 * lam : ℝ) : EReal) * (φ y - φ u) ≤
      ((2 * lam * ε / (1 - χ) + ‖xPrev - u‖ ^ 2 -
        (1 + fscoSigma χ lam (intrinsicConvexity φ) ν) * ‖x - u‖ ^ 2 : ℝ) : EReal) := by
  have hy_coe : φ y = ((φ y).toReal : EReal) := (EReal.coe_toReal h.y_ne_top (hφ.ne_bot y)).symm
  rcases eq_or_ne (φ u) ⊤ with hu | hu
  · have h2lam : 0 < 2 * lam := by linarith [h.lam_pos]
    rw [hy_coe, hu, sub_eq_add_neg, EReal.neg_top, EReal.add_bot,
      EReal.coe_mul_bot_of_pos h2lam]
    exact bot_le
  · rw [hy_coe, ← EReal.coe_toReal hu (hφ.ne_bot u), ← EReal.coe_sub, ← EReal.coe_mul,
      EReal.coe_le_coe_iff]
    exact h.two_mul_lam_mul_sub_le hφ hΓν hν0 hνμ hu

end ZetaLowerBoundAndContraction

/-! ### FSCO framework and primal oracle complexity -/

section FSCOFramework

variable {n : ℕ}

/-- Single outer step of the FSCO framework with target primal tolerance `εBar` and parameter `χ`:
invokes the Black-Box oracle at `xPrev` with inexactness tolerance `ε = (1 - χ) * εBar / 2`. -/
def IsFSCOStep (φ : EuclideanSpace ℝ (Fin n) → EReal) (χ εBar : ℝ)
    (xPrev x y : EuclideanSpace ℝ (Fin n)) (Γ : EuclideanSpace ℝ (Fin n) → EReal)
    (lam : ℝ) : Prop :=
  IsBlackBoxOutput φ xPrev χ ((1 - χ) * εBar / 2) x y Γ lam

/-- Definitional unfolding of `IsFSCOStep`. -/
theorem isFSCOStep_def (φ : EuclideanSpace ℝ (Fin n) → EReal) (χ εBar : ℝ)
    (xPrev x y : EuclideanSpace ℝ (Fin n)) (Γ : EuclideanSpace ℝ (Fin n) → EReal)
    (lam : ℝ) :
    IsFSCOStep φ χ εBar xPrev x y Γ lam =
      IsBlackBoxOutput φ xPrev χ ((1 - χ) * εBar / 2) x y Γ lam := rfl

@[simp, grind =]
theorem isFSCOStep_iff {φ : EuclideanSpace ℝ (Fin n) → EReal} {χ εBar : ℝ}
    {xPrev x y : EuclideanSpace ℝ (Fin n)} {Γ : EuclideanSpace ℝ (Fin n) → EReal}
    {lam : ℝ} :
    IsFSCOStep φ χ εBar xPrev x y Γ lam ↔
      IsBlackBoxOutput φ xPrev χ ((1 - χ) * εBar / 2) x y Γ lam := Iff.rfl

/-- Underlying `IsBlackBoxOutput` projection from `IsFSCOStep`. -/
theorem IsFSCOStep.isBlackBoxOutput {φ : EuclideanSpace ℝ (Fin n) → EReal} {χ εBar : ℝ}
    {xPrev x y : EuclideanSpace ℝ (Fin n)} {Γ : EuclideanSpace ℝ (Fin n) → EReal}
    {lam : ℝ} (h : IsFSCOStep φ χ εBar xPrev x y Γ lam) :
    IsBlackBoxOutput φ xPrev χ ((1 - χ) * εBar / 2) x y Γ lam := h

/-- Under `IsFSCOStep` and a step-size lower bound `0 < lamLow ≤ lam`, the one-step FSCO
contraction inequality holds with uniform contraction modulus
`fscoSigma χ lamLow (intrinsicConvexity φ) ν` and error term `lam * εBar`. -/
theorem IsFSCOStep.two_mul_lam_mul_sub_le {φ : EuclideanSpace ℝ (Fin n) → EReal} {χ εBar : ℝ}
    {xPrev x y : EuclideanSpace ℝ (Fin n)} {Γ : EuclideanSpace ℝ (Fin n) → EReal}
    {lam lamLow ν : ℝ}
    (h : IsFSCOStep φ χ εBar xPrev x y Γ lam)
    (hφ : IsClosedProperConvex φ) (hΓν : IsClosedProperStronglyConvex ν Γ)
    (hν0 : 0 ≤ ν) (hνμ : ν ≤ intrinsicConvexity φ)
    (hlamLow : 0 < lamLow) (hlam : lamLow ≤ lam)
    {u : EuclideanSpace ℝ (Fin n)} (hu : φ u ≠ ⊤) :
    2 * lam * ((φ y).toReal - (φ u).toReal) ≤
      lam * εBar + ‖xPrev - u‖ ^ 2 -
        (1 + fscoSigma χ lamLow (intrinsicConvexity φ) ν) * ‖x - u‖ ^ 2 := by
  have hBB := h.isBlackBoxOutput
  have hstep := hBB.two_mul_lam_mul_sub_le hφ hΓν hν0 hνμ hu
  have h1χ : 1 - χ ≠ 0 := hBB.one_sub_chi_pos.ne'
  have herr : 2 * lam * ((1 - χ) * εBar / 2) / (1 - χ) = lam * εBar := by
    field_simp [h1χ]
  rw [herr] at hstep
  have hmono := fscoSigma_mono_lam hBB.chi_nonneg hBB.chi_lt_one hν0 hνμ hlamLow hlam
  have hquad : (1 + fscoSigma χ lamLow (intrinsicConvexity φ) ν) * ‖x - u‖ ^ 2 ≤
      (1 + fscoSigma χ lam (intrinsicConvexity φ) ν) * ‖x - u‖ ^ 2 :=
    mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
  linarith

/-- Finite `K`-step execution of FSCO starting from `xHat 0 ∈ dom φ` with parameters
`χ ∈ [0, 1)` and `0 ≤ εBar`, invoking `IsFSCOStep` at every iteration `k ∈ Finset.Icc 1 K`. -/
def IsFSCOExecution (φ : EuclideanSpace ℝ (Fin n) → EReal) (χ εBar : ℝ) (K : ℕ)
    (xHat yHat : ℕ → EuclideanSpace ℝ (Fin n))
    (ΓHat : ℕ → EuclideanSpace ℝ (Fin n) → EReal) (lamSeq : ℕ → ℝ) : Prop :=
  φ (xHat 0) ≠ ⊤ ∧ 0 ≤ χ ∧ χ < 1 ∧ 0 ≤ εBar ∧
    ∀ k ∈ Finset.Icc 1 K,
      IsFSCOStep φ χ εBar (xHat (k - 1)) (xHat k) (yHat k) (ΓHat k) (lamSeq k)

/-- Definitional unfolding of `IsFSCOExecution`. -/
theorem isFSCOExecution_def (φ : EuclideanSpace ℝ (Fin n) → EReal) (χ εBar : ℝ) (K : ℕ)
    (xHat yHat : ℕ → EuclideanSpace ℝ (Fin n))
    (ΓHat : ℕ → EuclideanSpace ℝ (Fin n) → EReal) (lamSeq : ℕ → ℝ) :
    IsFSCOExecution φ χ εBar K xHat yHat ΓHat lamSeq =
      (φ (xHat 0) ≠ ⊤ ∧ 0 ≤ χ ∧ χ < 1 ∧ 0 ≤ εBar ∧
        ∀ k ∈ Finset.Icc 1 K,
          IsFSCOStep φ χ εBar (xHat (k - 1)) (xHat k) (yHat k) (ΓHat k) (lamSeq k)) := rfl

@[simp, grind =]
theorem isFSCOExecution_iff {φ : EuclideanSpace ℝ (Fin n) → EReal} {χ εBar : ℝ} {K : ℕ}
    {xHat yHat : ℕ → EuclideanSpace ℝ (Fin n)}
    {ΓHat : ℕ → EuclideanSpace ℝ (Fin n) → EReal} {lamSeq : ℕ → ℝ} :
    IsFSCOExecution φ χ εBar K xHat yHat ΓHat lamSeq ↔
      φ (xHat 0) ≠ ⊤ ∧ 0 ≤ χ ∧ χ < 1 ∧ 0 ≤ εBar ∧
        ∀ k ∈ Finset.Icc 1 K,
          IsFSCOStep φ χ εBar (xHat (k - 1)) (xHat k) (yHat k) (ΓHat k) (lamSeq k) := Iff.rfl

/-- Finite-horizon aggregate model strong-convexity modulus
`min (intrinsicConvexity φ) (min_{1 ≤ k ≤ K} intrinsicConvexity (ΓHat k))` over iterations
`1, ..., K` (defaulting to `intrinsicConvexity φ` when `K = 0`). -/
def fscoModelNu (φ : EuclideanSpace ℝ (Fin n) → EReal) (K : ℕ)
    (ΓHat : ℕ → EuclideanSpace ℝ (Fin n) → EReal) : ℝ :=
  if hK : K = 0 then intrinsicConvexity φ
  else min (intrinsicConvexity φ)
    ((Finset.Icc 1 K).inf' (Finset.nonempty_Icc.mpr (Nat.one_le_iff_ne_zero.mpr hK))
      (fun k ↦ intrinsicConvexity (ΓHat k)))

/-- Definitional unfolding of `fscoModelNu`. -/
theorem fscoModelNu_def (φ : EuclideanSpace ℝ (Fin n) → EReal) (K : ℕ)
    (ΓHat : ℕ → EuclideanSpace ℝ (Fin n) → EReal) :
    fscoModelNu φ K ΓHat =
      if hK : K = 0 then intrinsicConvexity φ
      else min (intrinsicConvexity φ)
        ((Finset.Icc 1 K).inf' (Finset.nonempty_Icc.mpr (Nat.one_le_iff_ne_zero.mpr hK))
          (fun k ↦ intrinsicConvexity (ΓHat k))) := rfl

/-- At `K = 0`, `fscoModelNu φ 0 ΓHat = intrinsicConvexity φ`. -/
@[simp]
theorem fscoModelNu_zero (φ : EuclideanSpace ℝ (Fin n) → EReal)
    (ΓHat : ℕ → EuclideanSpace ℝ (Fin n) → EReal) :
    fscoModelNu φ 0 ΓHat = intrinsicConvexity φ := by
  simp [fscoModelNu_def]

/-- For `1 ≤ K`, `fscoModelNu φ K ΓHat` equals
`min (intrinsicConvexity φ) ((Finset.Icc 1 K).inf' ... (fun k ↦ intrinsicConvexity (ΓHat k)))`. -/
theorem fscoModelNu_of_one_le (φ : EuclideanSpace ℝ (Fin n) → EReal) {K : ℕ} (hK : 1 ≤ K)
    (ΓHat : ℕ → EuclideanSpace ℝ (Fin n) → EReal) :
    fscoModelNu φ K ΓHat =
      min (intrinsicConvexity φ)
        ((Finset.Icc 1 K).inf' (Finset.nonempty_Icc.mpr hK)
          (fun k ↦ intrinsicConvexity (ΓHat k))) := by
  have hne : K ≠ 0 := by omega
  simp [fscoModelNu_def, hne]

/-- `fscoModelNu φ K ΓHat` never exceeds `intrinsicConvexity φ`. -/
theorem fscoModelNu_le_intrinsicConvexity (φ : EuclideanSpace ℝ (Fin n) → EReal) (K : ℕ)
    (ΓHat : ℕ → EuclideanSpace ℝ (Fin n) → EReal) :
    fscoModelNu φ K ΓHat ≤ intrinsicConvexity φ := by
  rw [fscoModelNu_def]
  split_ifs
  · exact le_rfl
  · exact min_le_left _ _

/-- For every `k ∈ Finset.Icc 1 K`, `fscoModelNu φ K ΓHat ≤ intrinsicConvexity (ΓHat k)`. -/
theorem fscoModelNu_le_intrinsicConvexity_model (φ : EuclideanSpace ℝ (Fin n) → EReal) {K k : ℕ}
    (ΓHat : ℕ → EuclideanSpace ℝ (Fin n) → EReal) (hk : k ∈ Finset.Icc 1 K) :
    fscoModelNu φ K ΓHat ≤ intrinsicConvexity (ΓHat k) := by
  have hK : 1 ≤ K := (Finset.mem_Icc.mp hk).1.trans (Finset.mem_Icc.mp hk).2
  rw [fscoModelNu_of_one_le φ hK ΓHat]
  exact (min_le_right _ _).trans
    (Finset.inf'_le (fun j ↦ intrinsicConvexity (ΓHat j)) hk)

/-- Greatest-lower-bound characterization for `fscoModelNu φ K ΓHat`. -/
theorem le_fscoModelNu {φ : EuclideanSpace ℝ (Fin n) → EReal} {K : ℕ}
    {ΓHat : ℕ → EuclideanSpace ℝ (Fin n) → EReal} {ν : ℝ}
    (hνφ : ν ≤ intrinsicConvexity φ)
    (hνΓ : ∀ k ∈ Finset.Icc 1 K, ν ≤ intrinsicConvexity (ΓHat k)) :
    ν ≤ fscoModelNu φ K ΓHat := by
  rw [fscoModelNu_def]
  split_ifs with hK
  · exact hνφ
  · exact le_min hνφ (Finset.le_inf' _ _ hνΓ)

/-- Nonnegativity of `fscoModelNu φ K ΓHat` when `φ` and `ΓHat k` (`1 ≤ k ≤ K`) are closed,
proper, and convex. -/
theorem fscoModelNu_nonneg {φ : EuclideanSpace ℝ (Fin n) → EReal} {K : ℕ}
    {ΓHat : ℕ → EuclideanSpace ℝ (Fin n) → EReal}
    (hφ : IsClosedProperConvex φ)
    (hΓ : ∀ k ∈ Finset.Icc 1 K, IsClosedProperConvex (ΓHat k)) :
    0 ≤ fscoModelNu φ K ΓHat :=
  le_fscoModelNu (intrinsicConvexity_nonneg hφ.ne_bot hφ.convex_epigraph) fun k hk ↦
    intrinsicConvexity_nonneg (hΓ k hk).ne_bot (hΓ k hk).convex_epigraph

/-- Every closed proper convex model `ΓHat k` (`k ∈ Finset.Icc 1 K`) is
`(fscoModelNu φ K ΓHat)`-strongly convex. -/
theorem isClosedProperStronglyConvex_fscoModelNu (φ : EuclideanSpace ℝ (Fin n) → EReal)
    {K k : ℕ} {ΓHat : ℕ → EuclideanSpace ℝ (Fin n) → EReal}
    (hk : k ∈ Finset.Icc 1 K) (hΓk : IsClosedProperConvex (ΓHat k)) :
    IsClosedProperStronglyConvex (fscoModelNu φ K ΓHat) (ΓHat k) :=
  hΓk.isClosedProperStronglyConvex_intrinsicConvexity.mono
    (fscoModelNu_le_intrinsicConvexity_model φ ΓHat hk)

/-- Infinite-sequence aggregate model strong-convexity modulus
`min (intrinsicConvexity φ) (⨅ k : ℕ, intrinsicConvexity (ΓHat (k + 1)))` over all iterations
`k ≥ 1`. -/
def fscoSeqNu (φ : EuclideanSpace ℝ (Fin n) → EReal)
    (ΓHat : ℕ → EuclideanSpace ℝ (Fin n) → EReal) : ℝ :=
  min (intrinsicConvexity φ) (⨅ k : ℕ, intrinsicConvexity (ΓHat (k + 1)))

/-- Definitional unfolding of `fscoSeqNu`. -/
theorem fscoSeqNu_def (φ : EuclideanSpace ℝ (Fin n) → EReal)
    (ΓHat : ℕ → EuclideanSpace ℝ (Fin n) → EReal) :
    fscoSeqNu φ ΓHat =
      min (intrinsicConvexity φ) (⨅ k : ℕ, intrinsicConvexity (ΓHat (k + 1))) := rfl

/-- `fscoSeqNu φ ΓHat` never exceeds `intrinsicConvexity φ`. -/
theorem fscoSeqNu_le_intrinsicConvexity (φ : EuclideanSpace ℝ (Fin n) → EReal)
    (ΓHat : ℕ → EuclideanSpace ℝ (Fin n) → EReal) :
    fscoSeqNu φ ΓHat ≤ intrinsicConvexity φ :=
  min_le_left _ _

/-- Greatest-lower-bound characterization for `fscoSeqNu φ ΓHat`. -/
theorem le_fscoSeqNu {φ : EuclideanSpace ℝ (Fin n) → EReal}
    {ΓHat : ℕ → EuclideanSpace ℝ (Fin n) → EReal} {ν : ℝ}
    (hνφ : ν ≤ intrinsicConvexity φ)
    (hνΓ : ∀ k : ℕ, 1 ≤ k → ν ≤ intrinsicConvexity (ΓHat k)) :
    ν ≤ fscoSeqNu φ ΓHat :=
  le_min hνφ (le_ciInf fun k ↦ hνΓ (k + 1) (Nat.le_add_left 1 k))

/-- Nonnegativity of `fscoSeqNu φ ΓHat` when `φ` and `ΓHat k` (`1 ≤ k`) are closed, proper, and
convex. -/
theorem fscoSeqNu_nonneg {φ : EuclideanSpace ℝ (Fin n) → EReal}
    {ΓHat : ℕ → EuclideanSpace ℝ (Fin n) → EReal}
    (hφ : IsClosedProperConvex φ)
    (hΓ : ∀ k : ℕ, 1 ≤ k → IsClosedProperConvex (ΓHat k)) :
    0 ≤ fscoSeqNu φ ΓHat :=
  le_fscoSeqNu (intrinsicConvexity_nonneg hφ.ne_bot hφ.convex_epigraph) fun k hk ↦
    intrinsicConvexity_nonneg (hΓ k hk).ne_bot (hΓ k hk).convex_epigraph

/-- When `ΓHat j` is closed, proper, and convex for every `j ≥ 1`, `fscoSeqNu φ ΓHat ≤
intrinsicConvexity (ΓHat k)` for every `k ≥ 1`. -/
theorem fscoSeqNu_le_intrinsicConvexity_model (φ : EuclideanSpace ℝ (Fin n) → EReal)
    {ΓHat : ℕ → EuclideanSpace ℝ (Fin n) → EReal}
    (hΓ : ∀ j : ℕ, 1 ≤ j → IsClosedProperConvex (ΓHat j))
    {k : ℕ} (hk : 1 ≤ k) :
    fscoSeqNu φ ΓHat ≤ intrinsicConvexity (ΓHat k) := by
  have hbdd : BddBelow (Set.range (fun j : ℕ ↦ intrinsicConvexity (ΓHat (j + 1)))) :=
    ⟨0, Set.forall_mem_range.2 fun j ↦
      intrinsicConvexity_nonneg (hΓ (j + 1) (Nat.le_add_left 1 j)).ne_bot
        (hΓ (j + 1) (Nat.le_add_left 1 j)).convex_epigraph⟩
  have hk_eq : (k - 1) + 1 = k := Nat.sub_add_cancel hk
  calc fscoSeqNu φ ΓHat
      ≤ ⨅ j : ℕ, intrinsicConvexity (ΓHat (j + 1)) := min_le_right _ _
    _ ≤ intrinsicConvexity (ΓHat ((k - 1) + 1)) := ciInf_le hbdd (k - 1)
    _ = intrinsicConvexity (ΓHat k) := by rw [hk_eq]

/-- When `ΓHat j` is closed, proper, and convex for every `j ≥ 1`, every `ΓHat k` (`1 ≤ k`) is
`(fscoSeqNu φ ΓHat)`-strongly convex. -/
theorem isClosedProperStronglyConvex_fscoSeqNu (φ : EuclideanSpace ℝ (Fin n) → EReal)
    {ΓHat : ℕ → EuclideanSpace ℝ (Fin n) → EReal}
    (hΓ : ∀ j : ℕ, 1 ≤ j → IsClosedProperConvex (ΓHat j))
    {k : ℕ} (hk : 1 ≤ k) :
    IsClosedProperStronglyConvex (fscoSeqNu φ ΓHat) (ΓHat k) :=
  (hΓ k hk).isClosedProperStronglyConvex_intrinsicConvexity.mono
    (fscoSeqNu_le_intrinsicConvexity_model φ hΓ hk)

/-- When `ΓHat j` is closed, proper, and convex for every `j ≥ 1`, `fscoSeqNu φ ΓHat` is bounded
above by the finite-prefix aggregate `fscoModelNu φ K ΓHat` for every `K : ℕ`. -/
theorem fscoSeqNu_le_fscoModelNu (φ : EuclideanSpace ℝ (Fin n) → EReal) (K : ℕ)
    {ΓHat : ℕ → EuclideanSpace ℝ (Fin n) → EReal}
    (hΓ : ∀ j : ℕ, 1 ≤ j → IsClosedProperConvex (ΓHat j)) :
    fscoSeqNu φ ΓHat ≤ fscoModelNu φ K ΓHat :=
  le_fscoModelNu (fscoSeqNu_le_intrinsicConvexity φ ΓHat) fun _ hk ↦
    fscoSeqNu_le_intrinsicConvexity_model φ hΓ (Finset.mem_Icc.mp hk).1

/-- **Existence of an `εBar`-optimal FSCO iterate (general `ν`-strongly convex models).** Given
`IsClosedProperConvex φ`, nonempty `optSolutionSet φ`, `0 < εBar`, `0 < lamLow`, and `1 ≤ K`
steps satisfying `IsFSCOStep`, `lamLow ≤ lamSeq k`, and `IsClosedProperStronglyConvex ν (ΓHat k)`
with `0 ≤ ν ≤ intrinsicConvexity φ`, whenever
`fscoComplexityBound χ lamLow (intrinsicConvexity φ) ν (initOptDist φ (xHat 0)) εBar ≤ K`, some
iterate `k ∈ Finset.Icc 1 K` satisfies `(φ (yHat k)).toReal - optValue φ ≤ εBar`. -/
theorem exists_fsco_eps_solution_of_stronglyConvex {φ : EuclideanSpace ℝ (Fin n) → EReal}
    {χ εBar lamLow ν : ℝ} {K : ℕ}
    {xHat yHat : ℕ → EuclideanSpace ℝ (Fin n)}
    {ΓHat : ℕ → EuclideanSpace ℝ (Fin n) → EReal} {lamSeq : ℕ → ℝ}
    (hφ : IsClosedProperConvex φ) (hopt : (optSolutionSet φ).Nonempty)
    (hε : 0 < εBar) (hlamLow : 0 < lamLow)
    (hν0 : 0 ≤ ν) (hνμ : ν ≤ intrinsicConvexity φ)
    (hsteps : ∀ k ∈ Finset.Icc 1 K,
      IsFSCOStep φ χ εBar (xHat (k - 1)) (xHat k) (yHat k) (ΓHat k) (lamSeq k))
    (hlam : ∀ k ∈ Finset.Icc 1 K, lamLow ≤ lamSeq k)
    (hΓν : ∀ k ∈ Finset.Icc 1 K, IsClosedProperStronglyConvex ν (ΓHat k))
    (hK : 1 ≤ K)
    (hK_bound : fscoComplexityBound χ lamLow (intrinsicConvexity φ) ν
      (initOptDist φ (xHat 0)) εBar ≤ (K : ℝ)) :
    ∃ k ∈ Finset.Icc 1 K, (φ (yHat k)).toReal - optValue φ ≤ εBar := by
  have h1_mem : 1 ∈ Finset.Icc 1 K := Finset.mem_Icc.mpr ⟨le_rfl, hK⟩
  have hBB1 := (hsteps 1 h1_mem).isBlackBoxOutput
  have hχ0 : 0 ≤ χ := hBB1.chi_nonneg
  have hχ1 : χ < 1 := hBB1.chi_lt_one
  obtain ⟨xStar, hxStar, hdist⟩ :=
    exists_mem_optSolutionSet_norm_sub_eq_initOptDist hφ hopt (xHat 0)
  have hopt_eq : (φ xStar).toReal = optValue φ :=
    toReal_eq_optValue_of_mem_optSolutionSet hφ.ne_bot hxStar
  let μ := intrinsicConvexity φ
  let σ := fscoSigma χ lamLow μ ν
  let γ : ℕ → ℝ := fun j ↦ if 1 ≤ j ∧ j ≤ K then 2 * lamSeq j else 2 * lamLow
  let η : ℕ → ℝ := fun j ↦ if 1 ≤ j ∧ j ≤ K then (φ (yHat j)).toReal - optValue φ else 0
  let α : ℕ → ℝ := fun j ↦ if j ≤ K then ‖xHat j - xStar‖ ^ 2 else 0
  have hσ_nonneg : 0 ≤ σ := fscoSigma_nonneg hχ0 hχ1 hlamLow hν0 hνμ
  have hγ_low : ∀ j, 1 ≤ j → 2 * lamLow ≤ γ j := fun j hj ↦ by
    dsimp only [γ]
    split_ifs with hjK
    · linarith [hlam j (Finset.mem_Icc.mpr hjK)]
    · exact le_rfl
  have hrec : ∀ j, 1 ≤ j →
      γ j * η j ≤ α (j - 1) - (1 + σ) * α j + γ j * (εBar / 2) := fun j hj ↦ by
    by_cases hjK : j ≤ K
    · have hj_mem : j ∈ Finset.Icc 1 K := Finset.mem_Icc.mpr ⟨hj, hjK⟩
      have hj_prev : j - 1 ≤ K := Nat.sub_le_of_le_add (by omega)
      have hγ_eq : γ j = 2 * lamSeq j := by simp only [γ, hj, hjK, and_self, ↓reduceIte]
      have hη_eq : η j = (φ (yHat j)).toReal - optValue φ := by
        simp only [η, hj, hjK, and_self, ↓reduceIte]
      have hα_prev : α (j - 1) = ‖xHat (j - 1) - xStar‖ ^ 2 := by
        simp only [α, hj_prev, ↓reduceIte]
      have hα_cur : α j = ‖xHat j - xStar‖ ^ 2 := by simp only [α, hjK, ↓reduceIte]
      rw [hγ_eq, hη_eq, hα_prev, hα_cur, ← hopt_eq]
      have hstep_ineq := (hsteps j hj_mem).two_mul_lam_mul_sub_le hφ (hΓν j hj_mem)
        hν0 hνμ hlamLow (hlam j hj_mem) hxStar.1
      linarith
    · have hη_eq : η j = 0 := by simp only [η, hjK, and_false, ↓reduceIte]
      have hα_cur : α j = 0 := by simp only [α, hjK, ↓reduceIte]
      have hγ_eq : γ j = 2 * lamLow := by simp only [γ, hjK, and_false, ↓reduceIte]
      have hα_prev_nonneg : 0 ≤ α (j - 1) := by
        dsimp only [α]; split_ifs <;> positivity
      rw [hη_eq, hα_cur, hγ_eq, mul_zero, mul_zero, sub_zero]
      have hpos : 0 < 2 * lamLow * (εBar / 2) := by positivity
      linarith
  have hα_nonneg : ∀ j, 0 ≤ α j := fun j ↦ by
    dsimp only [α]; split_ifs <;> positivity
  have hα0 : α 0 = initOptDist φ (xHat 0) ^ 2 := by
    have h0K : 0 ≤ K := Nat.zero_le K
    have hα0_eq : α 0 = ‖xHat 0 - xStar‖ ^ 2 := by simp only [α, h0K, ↓reduceIte]
    rw [hα0_eq, norm_sub_rev, hdist]
  have hrecur_le : recurComplexityBound σ (α 0) (2 * lamLow) (εBar / 2) ≤ (K : ℝ) := by
    rw [hα0]
    exact (recurComplexityBound_fscoSigma_le_fscoComplexityBound
      hχ0 hχ1 hlamLow hν0 hνμ hε).trans hK_bound
  obtain ⟨k, hk, hk_le⟩ := exists_mem_Icc_le_two_mul_of_ge_recurComplexityBound
    hσ_nonneg (half_pos hε) (by positivity) hγ_low hrec hα_nonneg hK hrecur_le
  refine ⟨k, hk, ?_⟩
  obtain ⟨hk1, hkK⟩ := Finset.mem_Icc.mp hk
  have hη_k : η k = (φ (yHat k)).toReal - optValue φ := by
    simp only [η, hk1, hkK, and_self, ↓reduceIte]
  linarith

/-- **Existence of an `εBar`-optimal FSCO iterate (finite-prefix `fscoModelNu` form).** Whenever
`1 ≤ K` and `fscoComplexityBound χ lamLow (intrinsicConvexity φ) (fscoModelNu φ K ΓHat)
(initOptDist φ (xHat 0)) εBar ≤ K`, a `K`-step FSCO trajectory satisfying `lamLow ≤ lamSeq k`
produces an iterate `k ∈ Finset.Icc 1 K` with `(φ (yHat k)).toReal - optValue φ ≤ εBar`. -/
theorem exists_fsco_eps_solution_of_ge_fscoComplexityBound_modelNu
    {φ : EuclideanSpace ℝ (Fin n) → EReal} {χ εBar lamLow : ℝ} {K : ℕ}
    {xHat yHat : ℕ → EuclideanSpace ℝ (Fin n)}
    {ΓHat : ℕ → EuclideanSpace ℝ (Fin n) → EReal} {lamSeq : ℕ → ℝ}
    (hφ : IsClosedProperConvex φ) (hopt : (optSolutionSet φ).Nonempty)
    (hε : 0 < εBar) (hlamLow : 0 < lamLow)
    (hsteps : ∀ k ∈ Finset.Icc 1 K,
      IsFSCOStep φ χ εBar (xHat (k - 1)) (xHat k) (yHat k) (ΓHat k) (lamSeq k))
    (hlam : ∀ k ∈ Finset.Icc 1 K, lamLow ≤ lamSeq k)
    (hK : 1 ≤ K)
    (hK_bound : fscoComplexityBound χ lamLow (intrinsicConvexity φ) (fscoModelNu φ K ΓHat)
      (initOptDist φ (xHat 0)) εBar ≤ (K : ℝ)) :
    ∃ k ∈ Finset.Icc 1 K, (φ (yHat k)).toReal - optValue φ ≤ εBar := by
  have hΓ_cpc : ∀ k ∈ Finset.Icc 1 K, IsClosedProperConvex (ΓHat k) := fun k hk ↦
    (hsteps k hk).isBlackBoxOutput.isClosedProperConvex_model
  exact exists_fsco_eps_solution_of_stronglyConvex hφ hopt hε hlamLow
    (fscoModelNu_nonneg hφ hΓ_cpc) (fscoModelNu_le_intrinsicConvexity φ K ΓHat)
    hsteps hlam (fun k hk ↦ isClosedProperStronglyConvex_fscoModelNu φ hk (hΓ_cpc k hk))
    hK hK_bound

/-- **Existence of an `εBar`-optimal FSCO iterate (infinite-trajectory `fscoSeqNu` form).** Given
an FSCO sequence `(xHat, yHat, ΓHat, lamSeq)` satisfying `IsFSCOStep` and `lamLow ≤ lamSeq k` for
every `k ≥ 1`, for every `K ≥ 1` with `fscoComplexityBound χ lamLow (intrinsicConvexity φ)
(fscoSeqNu φ ΓHat) (initOptDist φ (xHat 0)) εBar ≤ K` there exists `k ∈ Finset.Icc 1 K` such that
`(φ (yHat k)).toReal - optValue φ ≤ εBar`. -/
theorem exists_fsco_eps_solution_of_ge_fscoComplexityBound
    {φ : EuclideanSpace ℝ (Fin n) → EReal} {χ εBar lamLow : ℝ} {K : ℕ}
    {xHat yHat : ℕ → EuclideanSpace ℝ (Fin n)}
    {ΓHat : ℕ → EuclideanSpace ℝ (Fin n) → EReal} {lamSeq : ℕ → ℝ}
    (hφ : IsClosedProperConvex φ) (hopt : (optSolutionSet φ).Nonempty)
    (hε : 0 < εBar) (hlamLow : 0 < lamLow)
    (hsteps : ∀ k : ℕ, 1 ≤ k →
      IsFSCOStep φ χ εBar (xHat (k - 1)) (xHat k) (yHat k) (ΓHat k) (lamSeq k))
    (hlam : ∀ k : ℕ, 1 ≤ k → lamLow ≤ lamSeq k)
    (hK : 1 ≤ K)
    (hK_bound : fscoComplexityBound χ lamLow (intrinsicConvexity φ) (fscoSeqNu φ ΓHat)
      (initOptDist φ (xHat 0)) εBar ≤ (K : ℝ)) :
    ∃ k ∈ Finset.Icc 1 K, (φ (yHat k)).toReal - optValue φ ≤ εBar := by
  have hΓ_cpc : ∀ j : ℕ, 1 ≤ j → IsClosedProperConvex (ΓHat j) := fun j hj ↦
    (hsteps j hj).isBlackBoxOutput.isClosedProperConvex_model
  have hnu_le : fscoSeqNu φ ΓHat ≤ fscoModelNu φ K ΓHat :=
    fscoSeqNu_le_fscoModelNu φ K hΓ_cpc
  have hbound_mod : fscoComplexityBound χ lamLow (intrinsicConvexity φ) (fscoModelNu φ K ΓHat)
      (initOptDist φ (xHat 0)) εBar ≤ (K : ℝ) :=
    (fscoComplexityBound_anti_nu hnu_le hlamLow hε).trans hK_bound
  exact exists_fsco_eps_solution_of_ge_fscoComplexityBound_modelNu hφ hopt hε hlamLow
    (fun k hk ↦ hsteps k (Finset.mem_Icc.mp hk).1)
    (fun k hk ↦ hlam k (Finset.mem_Icc.mp hk).1) hK hbound_mod

/-- **Non-terminating FSCO step-count bound (general `ν`-strongly convex models).** If `K` outer
steps of FSCO satisfy `lamLow ≤ lamSeq k`, `IsClosedProperStronglyConvex ν (ΓHat k)` for some
`0 ≤ ν ≤ intrinsicConvexity φ`, and `εBar < (φ (yHat k)).toReal - optValue φ` for all
`k ∈ Finset.Icc 1 K`, then `(K : ℝ) ≤ fscoComplexityBound χ lamLow (intrinsicConvexity φ) ν
(initOptDist φ (xHat 0)) εBar`. -/
theorem fsco_nonterminating_steps_le_of_stronglyConvex
    {φ : EuclideanSpace ℝ (Fin n) → EReal} {χ εBar lamLow ν : ℝ} {K : ℕ}
    {xHat yHat : ℕ → EuclideanSpace ℝ (Fin n)}
    {ΓHat : ℕ → EuclideanSpace ℝ (Fin n) → EReal} {lamSeq : ℕ → ℝ}
    (hφ : IsClosedProperConvex φ) (hopt : (optSolutionSet φ).Nonempty)
    (hε : 0 < εBar) (hlamLow : 0 < lamLow)
    (hν0 : 0 ≤ ν) (hνμ : ν ≤ intrinsicConvexity φ)
    (hsteps : ∀ k ∈ Finset.Icc 1 K,
      IsFSCOStep φ χ εBar (xHat (k - 1)) (xHat k) (yHat k) (ΓHat k) (lamSeq k))
    (hlam : ∀ k ∈ Finset.Icc 1 K, lamLow ≤ lamSeq k)
    (hΓν : ∀ k ∈ Finset.Icc 1 K, IsClosedProperStronglyConvex ν (ΓHat k))
    (hnot_stop : ∀ k ∈ Finset.Icc 1 K, εBar < (φ (yHat k)).toReal - optValue φ) :
    (K : ℝ) ≤ fscoComplexityBound χ lamLow (intrinsicConvexity φ) ν
      (initOptDist φ (xHat 0)) εBar := by
  rcases Nat.eq_zero_or_pos K with rfl | hK_pos
  · simpa only [Nat.cast_zero] using
      fscoComplexityBound_nonneg hlamLow hε χ (intrinsicConvexity φ) ν (initOptDist φ (xHat 0))
  · by_contra hlt
    push Not at hlt
    obtain ⟨k, hk, hle⟩ := exists_fsco_eps_solution_of_stronglyConvex hφ hopt hε hlamLow
      hν0 hνμ hsteps hlam hΓν (Nat.succ_le_of_lt hK_pos) hlt.le
    exact (hnot_stop k hk).not_ge hle

/-- **FSCO primal oracle-complexity bound (`fscoModelNu` form).** In any `K`-step FSCO prefix
satisfying `lamLow ≤ lamSeq k` in which none of iterations `1, ..., K` satisfies the termination
criterion `(φ (yHat k)).toReal - optValue φ ≤ εBar`, the step count `K` satisfies
`(K : ℝ) ≤ fscoComplexityBound χ lamLow (intrinsicConvexity φ) (fscoModelNu φ K ΓHat)
(initOptDist φ (xHat 0)) εBar`. -/
theorem fsco_nonterminating_steps_le
    {φ : EuclideanSpace ℝ (Fin n) → EReal} {χ εBar lamLow : ℝ} {K : ℕ}
    {xHat yHat : ℕ → EuclideanSpace ℝ (Fin n)}
    {ΓHat : ℕ → EuclideanSpace ℝ (Fin n) → EReal} {lamSeq : ℕ → ℝ}
    (hφ : IsClosedProperConvex φ) (hopt : (optSolutionSet φ).Nonempty)
    (hε : 0 < εBar) (hlamLow : 0 < lamLow)
    (hsteps : ∀ k ∈ Finset.Icc 1 K,
      IsFSCOStep φ χ εBar (xHat (k - 1)) (xHat k) (yHat k) (ΓHat k) (lamSeq k))
    (hlam : ∀ k ∈ Finset.Icc 1 K, lamLow ≤ lamSeq k)
    (hnot_stop : ∀ k ∈ Finset.Icc 1 K, εBar < (φ (yHat k)).toReal - optValue φ) :
    (K : ℝ) ≤ fscoComplexityBound χ lamLow (intrinsicConvexity φ) (fscoModelNu φ K ΓHat)
      (initOptDist φ (xHat 0)) εBar := by
  have hΓ_cpc : ∀ k ∈ Finset.Icc 1 K, IsClosedProperConvex (ΓHat k) := fun k hk ↦
    (hsteps k hk).isBlackBoxOutput.isClosedProperConvex_model
  exact fsco_nonterminating_steps_le_of_stronglyConvex hφ hopt hε hlamLow
    (fscoModelNu_nonneg hφ hΓ_cpc) (fscoModelNu_le_intrinsicConvexity φ K ΓHat)
    hsteps hlam (fun k hk ↦ isClosedProperStronglyConvex_fscoModelNu φ hk (hΓ_cpc k hk))
    hnot_stop

/-- Monotone corollary of `fsco_nonterminating_steps_le`: for any lower bound
`ν ≤ fscoModelNu φ K ΓHat` (such as `fscoSeqNu φ ΓHat` or `intrinsicConvexity h` in composite
models), a non-terminating `K`-step FSCO prefix satisfies
`(K : ℝ) ≤ fscoComplexityBound χ lamLow (intrinsicConvexity φ) ν (initOptDist φ (xHat 0)) εBar`. -/
theorem fsco_nonterminating_steps_le_of_le_fscoModelNu
    {φ : EuclideanSpace ℝ (Fin n) → EReal} {χ εBar lamLow ν : ℝ} {K : ℕ}
    {xHat yHat : ℕ → EuclideanSpace ℝ (Fin n)}
    {ΓHat : ℕ → EuclideanSpace ℝ (Fin n) → EReal} {lamSeq : ℕ → ℝ}
    (hφ : IsClosedProperConvex φ) (hopt : (optSolutionSet φ).Nonempty)
    (hε : 0 < εBar) (hlamLow : 0 < lamLow)
    (hsteps : ∀ k ∈ Finset.Icc 1 K,
      IsFSCOStep φ χ εBar (xHat (k - 1)) (xHat k) (yHat k) (ΓHat k) (lamSeq k))
    (hlam : ∀ k ∈ Finset.Icc 1 K, lamLow ≤ lamSeq k)
    (hnot_stop : ∀ k ∈ Finset.Icc 1 K, εBar < (φ (yHat k)).toReal - optValue φ)
    (hν : ν ≤ fscoModelNu φ K ΓHat) :
    (K : ℝ) ≤ fscoComplexityBound χ lamLow (intrinsicConvexity φ) ν
      (initOptDist φ (xHat 0)) εBar :=
  (fsco_nonterminating_steps_le hφ hopt hε hlamLow hsteps hlam hnot_stop).trans
    (fscoComplexityBound_anti_nu hν hlamLow hε)

/-- **FSCO primal oracle-complexity bound (`fscoSeqNu` form).** When `ΓHat j` is closed, proper,
and convex for every `j ≥ 1`, any `K`-step non-terminating FSCO prefix satisfying
`lamLow ≤ lamSeq k` satisfies `(K : ℝ) ≤ fscoComplexityBound χ lamLow (intrinsicConvexity φ)
(fscoSeqNu φ ΓHat) (initOptDist φ (xHat 0)) εBar`. -/
theorem fsco_nonterminating_steps_le_seqNu
    {φ : EuclideanSpace ℝ (Fin n) → EReal} {χ εBar lamLow : ℝ} {K : ℕ}
    {xHat yHat : ℕ → EuclideanSpace ℝ (Fin n)}
    {ΓHat : ℕ → EuclideanSpace ℝ (Fin n) → EReal} {lamSeq : ℕ → ℝ}
    (hφ : IsClosedProperConvex φ) (hopt : (optSolutionSet φ).Nonempty)
    (hε : 0 < εBar) (hlamLow : 0 < lamLow)
    (hΓ : ∀ j : ℕ, 1 ≤ j → IsClosedProperConvex (ΓHat j))
    (hsteps : ∀ k ∈ Finset.Icc 1 K,
      IsFSCOStep φ χ εBar (xHat (k - 1)) (xHat k) (yHat k) (ΓHat k) (lamSeq k))
    (hlam : ∀ k ∈ Finset.Icc 1 K, lamLow ≤ lamSeq k)
    (hnot_stop : ∀ k ∈ Finset.Icc 1 K, εBar < (φ (yHat k)).toReal - optValue φ) :
    (K : ℝ) ≤ fscoComplexityBound χ lamLow (intrinsicConvexity φ) (fscoSeqNu φ ΓHat)
      (initOptDist φ (xHat 0)) εBar :=
  fsco_nonterminating_steps_le_of_le_fscoModelNu hφ hopt hε hlamLow hsteps hlam hnot_stop
    (fscoSeqNu_le_fscoModelNu φ K hΓ)

/-- Step-count upper bound directly on `IsFSCOExecution` when iterations `1, ..., K` have not yet
met the `εBar`-optimality stopping test. -/
theorem IsFSCOExecution.nonterminating_steps_le
    {φ : EuclideanSpace ℝ (Fin n) → EReal} {χ εBar lamLow : ℝ} {K : ℕ}
    {xHat yHat : ℕ → EuclideanSpace ℝ (Fin n)}
    {ΓHat : ℕ → EuclideanSpace ℝ (Fin n) → EReal} {lamSeq : ℕ → ℝ}
    (hexec : IsFSCOExecution φ χ εBar K xHat yHat ΓHat lamSeq)
    (hφ : IsClosedProperConvex φ) (hopt : (optSolutionSet φ).Nonempty)
    (hε : 0 < εBar) (hlamLow : 0 < lamLow)
    (hlam : ∀ k ∈ Finset.Icc 1 K, lamLow ≤ lamSeq k)
    (hnot_stop : ∀ k ∈ Finset.Icc 1 K, εBar < (φ (yHat k)).toReal - optValue φ) :
    (K : ℝ) ≤ fscoComplexityBound χ lamLow (intrinsicConvexity φ) (fscoModelNu φ K ΓHat)
      (initOptDist φ (xHat 0)) εBar :=
  fsco_nonterminating_steps_le hφ hopt hε hlamLow hexec.2.2.2.2 hlam hnot_stop

/-- **Concrete instantiation of FSCO via the exact proximal point method.** For any closed proper
convex `φ` with nonempty `optSolutionSet φ`, `x₀ ∈ dom φ`, `χ ∈ [0, 1)`, `0 < εBar`, and `0 < lam`,
iterating `VariationalAnalysis.proximalOp φ ⟨lam, hlam.le⟩` from `x₀` forms an `IsFSCOExecution` at
every horizon `K` and produces an `εBar`-optimal iterate within `K ≥ 1` steps whenever
`fscoComplexityBound χ lam (intrinsicConvexity φ) (intrinsicConvexity φ) (initOptDist φ x₀)
εBar ≤ K`. -/
theorem exists_iterate_proximalOp_eps_solution {φ : EuclideanSpace ℝ (Fin n) → EReal}
    (hφ : IsClosedProperConvex φ) (hopt : (optSolutionSet φ).Nonempty)
    {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : φ x₀ ≠ ⊤)
    {χ εBar lam : ℝ} (hχ0 : 0 ≤ χ) (hχ1 : χ < 1) (hε : 0 < εBar) (hlam : 0 < lam)
    {K : ℕ} (hK : 1 ≤ K)
    (hK_bound : fscoComplexityBound χ lam (intrinsicConvexity φ) (intrinsicConvexity φ)
      (initOptDist φ x₀) εBar ≤ (K : ℝ)) :
    let xHat : ℕ → EuclideanSpace ℝ (Fin n) :=
      fun k ↦ (VariationalAnalysis.proximalOp φ (⟨lam, hlam.le⟩ : ℝ≥0))^[k] x₀
    IsFSCOExecution φ χ εBar K xHat xHat (fun _ ↦ φ) (fun _ ↦ lam) ∧
      ∃ k ∈ Finset.Icc 1 K, (φ (xHat k)).toReal - optValue φ ≤ εBar := by
  dsimp only
  let τ : ℝ≥0 := ⟨lam, hlam.le⟩
  have hτ : 0 < τ := NNReal.coe_pos.1 hlam
  have hprop : VariationalAnalysis.IsProperPotential φ :=
    VariationalAnalysis.isProperPotential_iff.2 ⟨hφ.ne_bot, hφ.exists_ne_top⟩
  let xHat : ℕ → EuclideanSpace ℝ (Fin n) :=
    fun k ↦ (VariationalAnalysis.proximalOp φ τ)^[k] x₀
  have hx0_eq : xHat 0 = x₀ := rfl
  have hx_dom : ∀ k : ℕ, φ (xHat k) ≠ ⊤ := by
    intro k
    induction k with
    | zero => exact hx₀
    | succ m _ =>
      dsimp only [xHat]
      rw [Function.iterate_succ_apply']
      exact VariationalAnalysis.apply_proximalOp_ne_top hprop hφ.convex_epigraph
        hφ.lowerSemicontinuous hτ _
  have hε_bb : 0 ≤ (1 - χ) * εBar / 2 := by
    have h1χ : 0 ≤ 1 - χ := sub_nonneg.2 hχ1.le
    positivity
  have hstep_all : ∀ k : ℕ, 1 ≤ k →
      IsFSCOStep φ χ εBar (xHat (k - 1)) (xHat k) (xHat k) φ lam := fun k hk ↦ by
    rw [isFSCOStep_iff]
    have hk_eq : xHat k = VariationalAnalysis.proximalOp φ τ (xHat (k - 1)) := by
      dsimp only [xHat]
      conv_lhs => rw [← Nat.sub_add_cancel hk, Function.iterate_succ_apply']
    rw [hk_eq]
    exact isBlackBoxOutput_exact_proximalOp hφ (hx_dom (k - 1)) hχ0 hχ1 hε_bb hlam
  have hexec : IsFSCOExecution φ χ εBar K xHat xHat (fun _ ↦ φ) (fun _ ↦ lam) :=
    ⟨hx₀, hχ0, hχ1, hε.le, fun k hk ↦ hstep_all k (Finset.mem_Icc.mp hk).1⟩
  have hseq_nu : fscoSeqNu φ (fun _ ↦ φ) = intrinsicConvexity φ := by
    rw [fscoSeqNu_def, ciInf_const, min_self]
  refine ⟨hexec, exists_fsco_eps_solution_of_ge_fscoComplexityBound hφ hopt hε hlam
    hstep_all (fun _ _ ↦ le_rfl) hK ?_⟩
  rw [hx0_eq, hseq_nu]
  exact hK_bound

end FSCOFramework

end Papers.arxiv_2407_10073

end

end
