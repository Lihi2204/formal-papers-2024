module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Álvaro Castañeda, Ignacio Huerta, Gonzalo
   Robledo, "Smoothness of linearization by mixing parameters of dichotomy, bounded growth and
   perturbation", arXiv:2409.19197, https://arxiv.org/abs/2409.19197, DOI:
   https://doi.org/10.1007/s00030-026-01264-6. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2409_19197.Basic

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Half-Line Topological Conjugacy, Dichotomy, Green's Operator, and Bounded Growth

Core definitions and dichotomy/growth estimates on $[0, \infty)$ over an arbitrary real Banach
space `E` for nonautonomous linearization via Green's operator:

1. **Topological conjugacy on $[0, \infty)$**: `IsTopConjHalfLine`, characterizing time-dependent
   homeomorphisms $H_t, G_t : E \to E$ intertwining `linEvol A` and `nonlinFlow A f` with
   coercivity $\lVert H(t, \xi)\rVert \to \infty$ as $\lVert \xi\rVert \to \infty$, together with
   the bundled homeomorphism `IsTopConjHalfLine.homeomorph`.
2. **Nonuniform exponential dichotomy on $[0, \infty)$**: `HasNonuniformExpDichotomyWith` and
   `HasNonuniformExpDichotomyHalfLine`, together with conjugation invariance, kernel equivalence
   `HasNonuniformExpDichotomyWith.kerProjEquiv`, kernel rank/dimension invariance
   (`HasNonuniformExpDichotomyWith.rank_ker_proj_eq`,
   `HasNonuniformExpDichotomyWith.finrank_ker_proj_eq`), and half-line continuity of the invariant
   projector family $P$.
3. **Green's operator and improper integral infrastructure**: `greenOp`, operator norm bounds,
   piecewise continuity on $(0, t]$ and $(t, \infty)$, Bochner integrability on $(0, \infty)$
   against exponentially bounded continuous forcing, explicit splitting and norm estimates, the
   half-line variation-of-constants Green identity, and half-line differentiability.
4. **Nonuniform bounded growth and rate constraint**: `HasNonuniformBoundedGrowthHalfLine` and
   `growth_add_max_ge_dichotomyRate` proving $\alpha \le a + \max(\mu, \varepsilon)$ when `E` is
   nontrivial and complete.

## Main declarations

- `Papers.arxiv_2409_19197.IsTopConjHalfLine`,
  `Papers.arxiv_2409_19197.IsTopConjHalfLine.homeomorph`: half-line topological conjugacy and
  time-slice homeomorphisms.
- `Papers.arxiv_2409_19197.HasNonuniformExpDichotomyWith`,
  `Papers.arxiv_2409_19197.HasNonuniformExpDichotomyHalfLine`,
  `Papers.arxiv_2409_19197.HasNonuniformExpDichotomyWith.proj_conj`,
  `Papers.arxiv_2409_19197.HasNonuniformExpDichotomyWith.kerProjEquiv`,
  `Papers.arxiv_2409_19197.HasNonuniformExpDichotomyWith.rank_ker_proj_eq`,
  `Papers.arxiv_2409_19197.HasNonuniformExpDichotomyWith.finrank_ker_proj_eq`,
  `Papers.arxiv_2409_19197.HasNonuniformExpDichotomyWith.continuousOn_proj`,
  `Papers.arxiv_2409_19197.linEvol_eq_proj_add_sub_proj`,
  `Papers.arxiv_2409_19197.HasNonuniformExpDichotomyWith.tendsto_linEvol_proj_nhds_zero`,
  `Papers.arxiv_2409_19197.HasNonuniformExpDichotomyWith.tendsto_norm_linEvol_sub_proj_atTop`:
  nonuniform exponential dichotomy on $[0, \infty)$, kernel isomorphism and dimension invariance
  across times, continuity of the invariant projector family, and dichotomic contraction/expansion
  splitting.
- `Papers.arxiv_2409_19197.greenOp`,
  `Papers.arxiv_2409_19197.HasNonuniformExpDichotomyWith.norm_greenOp_le_of_le`,
  `Papers.arxiv_2409_19197.HasNonuniformExpDichotomyWith.norm_greenOp_le_of_gt`,
  `Papers.arxiv_2409_19197.HasNonuniformExpDichotomyWith.continuousOn_greenOp_Ioc`,
  `Papers.arxiv_2409_19197.HasNonuniformExpDichotomyWith.continuousOn_greenOp_Ioi`,
  `Papers.arxiv_2409_19197.HasNonuniformExpDichotomyWith.greenOp_apply_integrableOn_of_norm_le`,
  `Papers.arxiv_2409_19197.HasNonuniformExpDichotomyWith.integral_greenOp_eq_sub`,
  `Papers.arxiv_2409_19197.HasNonuniformExpDichotomyWith.norm_integral_Ioi_greenOp_le`,
  `Papers.arxiv_2409_19197.HasNonuniformExpDichotomyWith.norm_integral_greenOp_le`,
  `Papers.arxiv_2409_19197.HasNonuniformExpDichotomyWith.integrableOn_norm_greenOp_mul_exp`,
  `Papers.arxiv_2409_19197.HasNonuniformExpDichotomyWith.integral_norm_greenOp_mul_exp_le`,
  `Papers.arxiv_2409_19197.HasNonuniformExpDichotomyWith.hasDerivWithinAt_Ici_integral_greenOp`,
  `Papers.arxiv_2409_19197.HasNonuniformExpDichotomyWith.continuousOn_integral_greenOp`: Green's
  operator, half-line Green variation-of-constants identity
  (`integral_greenOp_eq_linEvol_add_intervalIntegral`), and Green integral calculus.
- `Papers.arxiv_2409_19197.HasNonuniformBoundedGrowthHalfLine`,
  `Papers.arxiv_2409_19197.growth_add_max_ge_dichotomyRate`: nonuniform bounded growth on
  $[0, \infty)$ and rate compatibility inequality.

## Source correspondence

Corresponds to `arXiv:2409.19197` (`Version_2025_nuevo.tex`):
- Section 1 (`\label{eqtopnouniforme}`, `\eqref{conjugacion}`, `\eqref{conj2}`, `lines 86–105`):
  `IsTopConjHalfLine`, `IsTopConjHalfLine.homeomorph`.
- Section 2.1 (`\label{NUEDD}`, `\eqref{NUED}`, Remark 1(i), Remark 3, `lines 254–291`):
  `HasNonuniformExpDichotomyWith`, `HasNonuniformExpDichotomyHalfLine`,
  `HasNonuniformExpDichotomyWith.kerProjEquiv`, `HasNonuniformExpDichotomyWith.rank_ker_proj_eq`,
  `HasNonuniformExpDichotomyWith.finrank_ker_proj_eq`, `linEvol_eq_proj_add_sub_proj`,
  `HasNonuniformExpDichotomyWith.tendsto_linEvol_proj_nhds_zero`,
  `HasNonuniformExpDichotomyWith.tendsto_norm_linEvol_sub_proj_atTop`.
- Section 2.1 (`\eqref{Green}`, `lines 294–303`) and Section 2.2 (`\eqref{Green1}`,
  `lines 861–867`): `greenOp` and Green integral lemmas.
- Section 2.1 (`\label{NUBG}`, `lines 305–311`): `HasNonuniformBoundedGrowthHalfLine`.
- Section 2.1 (`\label{constraints-IH}`, `lines 322–328`): `growth_add_max_ge_dichotomyRate`
  (with `[Nontrivial E]` expressing $n \ge 1$ when generalized from $\mathbb{R}^n$ to Banach
  spaces).

## Formalization Notes

None (over an arbitrary real Banach space `E`, `[Nontrivial E]` in
`growth_add_max_ge_dichotomyRate` expresses $n \ge 1$; sharpness on zero-dimensional spaces is
proved in `Papers.arxiv_2409_19197.not_growth_add_max_ge_dichotomyRate_subsingleton`).
-/

@[expose] public section

open Filter Function MeasureTheory Set
open scoped Topology

namespace Papers.arxiv_2409_19197

open Dynamics

/-! ### 1. Topological Conjugacy on `[0, ∞)` -/

section TopConj

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Nonautonomous topological conjugacy on `[0, ∞)` between `x' = A(t) x` and
`y' = A(t) y + f(t, y)` via inverse homeomorphisms `H t` and `G t` with norm coercivity. -/
def IsTopConjHalfLine (A : ℝ → E →L[ℝ] E) (f : ℝ → E → E) (H G : ℝ → E → E) : Prop :=
  (∀ t ≥ 0, (∀ ξ : E, G t (H t ξ) = ξ) ∧ (∀ η : E, H t (G t η) = η) ∧
    Continuous (H t) ∧ Continuous (G t)) ∧
  (∀ t ≥ 0, ∀ τ ≥ 0, ∀ ξ : E, H t (linEvol A t τ ξ) = nonlinFlow A f t τ (H τ ξ)) ∧
  (∀ t ≥ 0, ∀ τ ≥ 0, ∀ η : E, G t (nonlinFlow A f t τ η) = linEvol A t τ (G τ η)) ∧
  (∀ t ≥ 0, Tendsto (fun ξ : E ↦ ‖H t ξ‖) (comap norm atTop) atTop)

lemma isTopConjHalfLine_def (A : ℝ → E →L[ℝ] E) (f : ℝ → E → E) (H G : ℝ → E → E) :
    IsTopConjHalfLine A f H G =
      ((∀ t ≥ 0, (∀ ξ : E, G t (H t ξ) = ξ) ∧ (∀ η : E, H t (G t η) = η) ∧
        Continuous (H t) ∧ Continuous (G t)) ∧
      (∀ t ≥ 0, ∀ τ ≥ 0, ∀ ξ : E, H t (linEvol A t τ ξ) = nonlinFlow A f t τ (H τ ξ)) ∧
      (∀ t ≥ 0, ∀ τ ≥ 0, ∀ η : E, G t (nonlinFlow A f t τ η) = linEvol A t τ (G τ η)) ∧
      (∀ t ≥ 0, Tendsto (fun ξ : E ↦ ‖H t ξ‖) (comap norm atTop) atTop)) := rfl

@[simp, grind =]
lemma isTopConjHalfLine_iff {A : ℝ → E →L[ℝ] E} {f : ℝ → E → E} {H G : ℝ → E → E} :
    IsTopConjHalfLine A f H G ↔
      (∀ t ≥ 0, (∀ ξ : E, G t (H t ξ) = ξ) ∧ (∀ η : E, H t (G t η) = η) ∧
        Continuous (H t) ∧ Continuous (G t)) ∧
      (∀ t ≥ 0, ∀ τ ≥ 0, ∀ ξ : E, H t (linEvol A t τ ξ) = nonlinFlow A f t τ (H τ ξ)) ∧
      (∀ t ≥ 0, ∀ τ ≥ 0, ∀ η : E, G t (nonlinFlow A f t τ η) = linEvol A t τ (G τ η)) ∧
      (∀ t ≥ 0, Tendsto (fun ξ : E ↦ ‖H t ξ‖) (comap norm atTop) atTop) := Iff.rfl

/-- Time-`t` homeomorphism `E ≃ₜ E` extracted from `IsTopConjHalfLine A f H G` for `0 ≤ t`. -/
def IsTopConjHalfLine.homeomorph {A : ℝ → E →L[ℝ] E} {f : ℝ → E → E} {H G : ℝ → E → E}
    (h : IsTopConjHalfLine A f H G) {t : ℝ} (ht : 0 ≤ t) : E ≃ₜ E where
  toFun := H t
  invFun := G t
  left_inv := (h.1 t ht).1
  right_inv := (h.1 t ht).2.1
  continuous_toFun := (h.1 t ht).2.2.1
  continuous_invFun := (h.1 t ht).2.2.2

@[simp, grind =]
lemma IsTopConjHalfLine.homeomorph_apply {A : ℝ → E →L[ℝ] E} {f : ℝ → E → E} {H G : ℝ → E → E}
    (h : IsTopConjHalfLine A f H G) {t : ℝ} (ht : 0 ≤ t) (ξ : E) :
    h.homeomorph ht ξ = H t ξ := rfl

@[simp, grind =]
lemma IsTopConjHalfLine.homeomorph_symm_apply {A : ℝ → E →L[ℝ] E} {f : ℝ → E → E} {H G : ℝ → E → E}
    (h : IsTopConjHalfLine A f H G) {t : ℝ} (ht : 0 ≤ t) (η : E) :
    (h.homeomorph ht).symm η = G t η := rfl

lemma IsTopConjHalfLine.left_inv {A : ℝ → E →L[ℝ] E} {f : ℝ → E → E} {H G : ℝ → E → E}
    (h : IsTopConjHalfLine A f H G) {t : ℝ} (ht : 0 ≤ t) (ξ : E) : G t (H t ξ) = ξ :=
  (h.1 t ht).1 ξ

lemma IsTopConjHalfLine.right_inv {A : ℝ → E →L[ℝ] E} {f : ℝ → E → E} {H G : ℝ → E → E}
    (h : IsTopConjHalfLine A f H G) {t : ℝ} (ht : 0 ≤ t) (η : E) : H t (G t η) = η :=
  (h.1 t ht).2.1 η

lemma IsTopConjHalfLine.continuous_H {A : ℝ → E →L[ℝ] E} {f : ℝ → E → E} {H G : ℝ → E → E}
    (h : IsTopConjHalfLine A f H G) {t : ℝ} (ht : 0 ≤ t) : Continuous (H t) :=
  (h.1 t ht).2.2.1

lemma IsTopConjHalfLine.continuous_G {A : ℝ → E →L[ℝ] E} {f : ℝ → E → E} {H G : ℝ → E → E}
    (h : IsTopConjHalfLine A f H G) {t : ℝ} (ht : 0 ≤ t) : Continuous (G t) :=
  (h.1 t ht).2.2.2

lemma IsTopConjHalfLine.conj_linEvol {A : ℝ → E →L[ℝ] E} {f : ℝ → E → E} {H G : ℝ → E → E}
    (h : IsTopConjHalfLine A f H G) {t τ : ℝ} (ht : 0 ≤ t) (hτ : 0 ≤ τ) (ξ : E) :
    H t (linEvol A t τ ξ) = nonlinFlow A f t τ (H τ ξ) :=
  h.2.1 t ht τ hτ ξ

lemma IsTopConjHalfLine.conj_nonlinFlow {A : ℝ → E →L[ℝ] E} {f : ℝ → E → E} {H G : ℝ → E → E}
    (h : IsTopConjHalfLine A f H G) {t τ : ℝ} (ht : 0 ≤ t) (hτ : 0 ≤ τ) (η : E) :
    G t (nonlinFlow A f t τ η) = linEvol A t τ (G τ η) :=
  h.2.2.1 t ht τ hτ η

lemma IsTopConjHalfLine.tendsto_norm {A : ℝ → E →L[ℝ] E} {f : ℝ → E → E} {H G : ℝ → E → E}
    (h : IsTopConjHalfLine A f H G) {t : ℝ} (ht : 0 ≤ t) :
    Tendsto (fun ξ : E ↦ ‖H t ξ‖) (comap norm atTop) atTop :=
  h.2.2.2 t ht

end TopConj

/-! ### 2. Nonuniform Exponential Dichotomy on `[0, ∞)` -/

section NonuniformExpDichotomy

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Nonuniform exponential dichotomy on `[0, ∞)` for `x' = A(t) x` with invariant projection
family `P` and constants `(K, α, μ)` (`1 ≤ K`, `0 < α`, `0 ≤ μ < α`). -/
def HasNonuniformExpDichotomyWith (A : ℝ → E →L[ℝ] E) (P : ℝ → E →L[ℝ] E) (K α μ : ℝ) : Prop :=
  (1 ≤ K ∧ 0 < α ∧ 0 ≤ μ ∧ μ < α) ∧
  (∀ t ≥ 0, IsIdempotentElem (P t)) ∧
  (∀ t ≥ 0, ∀ s ≥ 0, (P t).comp (linEvol A t s) = (linEvol A t s).comp (P s)) ∧
  (∀ t ≥ 0, ∀ s ≥ 0, s ≤ t → ‖(linEvol A t s).comp (P s)‖ ≤ K * Real.exp (-α * (t - s) + μ * s)) ∧
  (∀ t ≥ 0, ∀ s ≥ 0, t ≤ s →
    ‖(linEvol A t s).comp (ContinuousLinearMap.id ℝ E - P s)‖ ≤ K * Real.exp (α * (t - s) + μ * s))

lemma hasNonuniformExpDichotomyWith_def (A : ℝ → E →L[ℝ] E) (P : ℝ → E →L[ℝ] E) (K α μ : ℝ) :
    HasNonuniformExpDichotomyWith A P K α μ =
      ((1 ≤ K ∧ 0 < α ∧ 0 ≤ μ ∧ μ < α) ∧
      (∀ t ≥ 0, IsIdempotentElem (P t)) ∧
      (∀ t ≥ 0, ∀ s ≥ 0, (P t).comp (linEvol A t s) = (linEvol A t s).comp (P s)) ∧
      (∀ t ≥ 0, ∀ s ≥ 0, s ≤ t →
        ‖(linEvol A t s).comp (P s)‖ ≤ K * Real.exp (-α * (t - s) + μ * s)) ∧
      (∀ t ≥ 0, ∀ s ≥ 0, t ≤ s →
        ‖(linEvol A t s).comp (ContinuousLinearMap.id ℝ E - P s)‖ ≤
          K * Real.exp (α * (t - s) + μ * s))) := rfl

@[simp, grind =]
lemma hasNonuniformExpDichotomyWith_iff {A : ℝ → E →L[ℝ] E} {P : ℝ → E →L[ℝ] E} {K α μ : ℝ} :
    HasNonuniformExpDichotomyWith A P K α μ ↔
      (1 ≤ K ∧ 0 < α ∧ 0 ≤ μ ∧ μ < α) ∧
      (∀ t ≥ 0, IsIdempotentElem (P t)) ∧
      (∀ t ≥ 0, ∀ s ≥ 0, (P t).comp (linEvol A t s) = (linEvol A t s).comp (P s)) ∧
      (∀ t ≥ 0, ∀ s ≥ 0, s ≤ t →
        ‖(linEvol A t s).comp (P s)‖ ≤ K * Real.exp (-α * (t - s) + μ * s)) ∧
      (∀ t ≥ 0, ∀ s ≥ 0, t ≤ s →
        ‖(linEvol A t s).comp (ContinuousLinearMap.id ℝ E - P s)‖ ≤
          K * Real.exp (α * (t - s) + μ * s)) := Iff.rfl

lemma HasNonuniformExpDichotomyWith.K_ge_one {A P : ℝ → E →L[ℝ] E} {K α μ : ℝ}
    (hd : HasNonuniformExpDichotomyWith A P K α μ) : 1 ≤ K :=
  hd.1.1

lemma HasNonuniformExpDichotomyWith.alpha_pos {A P : ℝ → E →L[ℝ] E} {K α μ : ℝ}
    (hd : HasNonuniformExpDichotomyWith A P K α μ) : 0 < α :=
  hd.1.2.1

lemma HasNonuniformExpDichotomyWith.mu_nonneg {A P : ℝ → E →L[ℝ] E} {K α μ : ℝ}
    (hd : HasNonuniformExpDichotomyWith A P K α μ) : 0 ≤ μ :=
  hd.1.2.2.1

lemma HasNonuniformExpDichotomyWith.mu_lt_alpha {A P : ℝ → E →L[ℝ] E} {K α μ : ℝ}
    (hd : HasNonuniformExpDichotomyWith A P K α μ) : μ < α :=
  hd.1.2.2.2

lemma HasNonuniformExpDichotomyWith.idem {A P : ℝ → E →L[ℝ] E} {K α μ : ℝ}
    (hd : HasNonuniformExpDichotomyWith A P K α μ) {t : ℝ} (ht : 0 ≤ t) :
    IsIdempotentElem (P t) :=
  hd.2.1 t ht

lemma HasNonuniformExpDichotomyWith.comm {A P : ℝ → E →L[ℝ] E} {K α μ : ℝ}
    (hd : HasNonuniformExpDichotomyWith A P K α μ) {t s : ℝ} (ht : 0 ≤ t) (hs : 0 ≤ s) :
    (P t).comp (linEvol A t s) = (linEvol A t s).comp (P s) :=
  hd.2.2.1 t ht s hs

lemma HasNonuniformExpDichotomyWith.fwd {A P : ℝ → E →L[ℝ] E} {K α μ : ℝ}
    (hd : HasNonuniformExpDichotomyWith A P K α μ) {t s : ℝ} (ht : 0 ≤ t) (hs : 0 ≤ s)
    (hst : s ≤ t) :
    ‖(linEvol A t s).comp (P s)‖ ≤ K * Real.exp (-α * (t - s) + μ * s) :=
  hd.2.2.2.1 t ht s hs hst

lemma HasNonuniformExpDichotomyWith.bwd {A P : ℝ → E →L[ℝ] E} {K α μ : ℝ}
    (hd : HasNonuniformExpDichotomyWith A P K α μ) {t s : ℝ} (ht : 0 ≤ t) (hs : 0 ≤ s)
    (hts : t ≤ s) :
    ‖(linEvol A t s).comp (ContinuousLinearMap.id ℝ E - P s)‖ ≤
      K * Real.exp (α * (t - s) + μ * s) :=
  hd.2.2.2.2 t ht s hs hts

/-- Idempotence written as operator composition `(P t).comp (P t) = P t` for `0 ≤ t`. -/
lemma HasNonuniformExpDichotomyWith.comp_proj_self {A P : ℝ → E →L[ℝ] E} {K α μ : ℝ}
    (hd : HasNonuniformExpDichotomyWith A P K α μ) {t : ℝ} (ht : 0 ≤ t) :
    (P t).comp (P t) = P t :=
  (hd.idem ht).eq

/-- Commutation of the complementary projector `id - P` with `linEvol A t s` on `[0, ∞)`. -/
lemma HasNonuniformExpDichotomyWith.comm_complement {A P : ℝ → E →L[ℝ] E} {K α μ : ℝ}
    (hd : HasNonuniformExpDichotomyWith A P K α μ) {t s : ℝ} (ht : 0 ≤ t) (hs : 0 ≤ s) :
    (ContinuousLinearMap.id ℝ E - P t).comp (linEvol A t s) =
      (linEvol A t s).comp (ContinuousLinearMap.id ℝ E - P s) := by
  simp only [ContinuousLinearMap.sub_comp, ContinuousLinearMap.comp_sub,
    ContinuousLinearMap.id_comp, ContinuousLinearMap.comp_id, hd.comm ht hs]

/-- Conjugation formula `P t = Φ(t, s) ∘ P s ∘ Φ(s, t)` for an invariant dichotomy projector. -/
theorem HasNonuniformExpDichotomyWith.proj_conj [CompleteSpace E] {A P : ℝ → E →L[ℝ] E}
    (hA : ContinuousOn A (Ici 0)) {K α μ : ℝ} (hd : HasNonuniformExpDichotomyWith A P K α μ)
    {t s : ℝ} (ht : 0 ≤ t) (hs : 0 ≤ s) :
    P t = (linEvol A t s).comp ((P s).comp (linEvol A s t)) := by
  have hc := congrArg (·.comp (linEvol A s t)) (hd.comm ht hs)
  simpa only [ContinuousLinearMap.comp_assoc, linEvol_comp_symm hA t s,
    ContinuousLinearMap.comp_id] using hc

/-- Continuity of the invariant projector family `P` on `[0, ∞)` derived from `proj_conj` at
`s = 0` and joint continuity of `linEvol A`. -/
theorem HasNonuniformExpDichotomyWith.continuousOn_proj [CompleteSpace E] {A P : ℝ → E →L[ℝ] E}
    (hA : ContinuousOn A (Ici 0)) {K α μ : ℝ} (hd : HasNonuniformExpDichotomyWith A P K α μ) :
    ContinuousOn P (Ici 0) := by
  have heq : EqOn P (fun t ↦ (linEvol A t 0).comp ((P 0).comp (linEvol A 0 t))) (Ici 0) :=
    fun t ht ↦ hd.proj_conj hA ht le_rfl
  have h1 : Continuous fun t : ℝ ↦ linEvol A t 0 :=
    (continuous_linEvol hA).comp (continuous_id.prodMk continuous_const)
  have h2 : Continuous fun t : ℝ ↦ linEvol A 0 t :=
    (continuous_linEvol hA).comp (continuous_const.prodMk continuous_id)
  have hcont : Continuous fun t : ℝ ↦ (linEvol A t 0).comp ((P 0).comp (linEvol A 0 t)) :=
    (ContinuousLinearMap.compL ℝ E E E).continuous₂.comp
      (h1.prodMk ((ContinuousLinearMap.compL ℝ E E E (P 0)).continuous.comp h2))
  exact hcont.continuousOn.congr heq

/-- Continuous linear equivalence `ker (P s) ≃L[ℝ] ker (P t)` induced by `linEvol A t s` for
`0 ≤ t` and `0 ≤ s`. -/
noncomputable def HasNonuniformExpDichotomyWith.kerProjEquiv [CompleteSpace E]
    {A P : ℝ → E →L[ℝ] E} (hA : ContinuousOn A (Ici 0)) {K α μ : ℝ}
    (hd : HasNonuniformExpDichotomyWith A P K α μ) {t s : ℝ} (ht : 0 ≤ t) (hs : 0 ≤ s) :
    LinearMap.ker (P s : E →ₗ[ℝ] E) ≃L[ℝ] LinearMap.ker (P t : E →ₗ[ℝ] E) where
  toFun v := ⟨linEvol A t s v, LinearMap.mem_ker.mpr <| by
    have hv : P s v = 0 := LinearMap.mem_ker.mp v.2
    change (P t).comp (linEvol A t s) (v : E) = 0
    rw [hd.comm ht hs, ContinuousLinearMap.comp_apply, hv, map_zero]⟩
  invFun v := ⟨linEvol A s t v, LinearMap.mem_ker.mpr <| by
    have hv : P t v = 0 := LinearMap.mem_ker.mp v.2
    change (P s).comp (linEvol A s t) (v : E) = 0
    rw [hd.comm hs ht, ContinuousLinearMap.comp_apply, hv, map_zero]⟩
  map_add' _ _ := Subtype.ext (map_add _ _ _)
  map_smul' _ _ := Subtype.ext (map_smul _ _ _)
  left_inv v := Subtype.ext (linEvol_comp_symm_apply hA s t v)
  right_inv v := Subtype.ext (linEvol_comp_symm_apply hA t s v)
  continuous_toFun := ((linEvol A t s).continuous.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := ((linEvol A s t).continuous.comp continuous_subtype_val).subtype_mk _

@[simp, grind =]
lemma HasNonuniformExpDichotomyWith.coe_kerProjEquiv_apply [CompleteSpace E]
    {A P : ℝ → E →L[ℝ] E} (hA : ContinuousOn A (Ici 0)) {K α μ : ℝ}
    (hd : HasNonuniformExpDichotomyWith A P K α μ) {t s : ℝ} (ht : 0 ≤ t) (hs : 0 ≤ s)
    (v : LinearMap.ker (P s : E →ₗ[ℝ] E)) :
    ((hd.kerProjEquiv hA ht hs v : LinearMap.ker (P t : E →ₗ[ℝ] E)) : E) = linEvol A t s v :=
  rfl

@[simp, grind =]
lemma HasNonuniformExpDichotomyWith.coe_kerProjEquiv_symm_apply [CompleteSpace E]
    {A P : ℝ → E →L[ℝ] E} (hA : ContinuousOn A (Ici 0)) {K α μ : ℝ}
    (hd : HasNonuniformExpDichotomyWith A P K α μ) {t s : ℝ} (ht : 0 ≤ t) (hs : 0 ≤ s)
    (v : LinearMap.ker (P t : E →ₗ[ℝ] E)) :
    (((hd.kerProjEquiv hA ht hs).symm v : LinearMap.ker (P s : E →ₗ[ℝ] E)) : E) =
      linEvol A s t v :=
  rfl

/-- Cardinal rank invariance `Module.rank ℝ (ker (P t)) = Module.rank ℝ (ker (P s))` across
`[0, ∞)` for an invariant dichotomy projector family `P` (Section 2.1, Remark 1(i)). -/
theorem HasNonuniformExpDichotomyWith.rank_ker_proj_eq [CompleteSpace E]
    {A P : ℝ → E →L[ℝ] E} (hA : ContinuousOn A (Ici 0)) {K α μ : ℝ}
    (hd : HasNonuniformExpDichotomyWith A P K α μ) {t s : ℝ} (ht : 0 ≤ t) (hs : 0 ≤ s) :
    Module.rank ℝ (LinearMap.ker (P t : E →ₗ[ℝ] E)) =
      Module.rank ℝ (LinearMap.ker (P s : E →ₗ[ℝ] E)) :=
  (hd.kerProjEquiv hA hs ht).toLinearEquiv.rank_eq

/-- Finite-dimensional kernel dimension invariance
`Module.finrank ℝ (ker (P t)) = Module.finrank ℝ (ker (P s))` across `[0, ∞)` when `E` is
finite-dimensional (Section 2.1, Remark 1(i)). -/
theorem HasNonuniformExpDichotomyWith.finrank_ker_proj_eq [FiniteDimensional ℝ E]
    {A P : ℝ → E →L[ℝ] E} (hA : ContinuousOn A (Ici 0)) {K α μ : ℝ}
    (hd : HasNonuniformExpDichotomyWith A P K α μ) {t s : ℝ} (ht : 0 ≤ t) (hs : 0 ≤ s) :
    Module.finrank ℝ (LinearMap.ker (P t : E →ₗ[ℝ] E)) =
      Module.finrank ℝ (LinearMap.ker (P s : E →ₗ[ℝ] E)) :=
  (hd.kerProjEquiv hA hs ht).toLinearEquiv.finrank_eq

/-- Decomposition of any linear trajectory `linEvol A t t₀ ξ` into its stable component
`linEvol A t t₀ (P t₀ ξ)` plus its unstable component
`linEvol A t t₀ ((ContinuousLinearMap.id ℝ E - P t₀) ξ)`. -/
theorem linEvol_eq_proj_add_sub_proj (A P : ℝ → E →L[ℝ] E) (t t₀ : ℝ) (ξ : E) :
    linEvol A t t₀ ξ =
      linEvol A t t₀ (P t₀ ξ) + linEvol A t t₀ ((ContinuousLinearMap.id ℝ E - P t₀) ξ) := by
  rw [← map_add, sub_apply, ContinuousLinearMap.id_apply, add_sub_cancel]

/-- Nonuniform exponential decay to `0` as `t → ∞` of the stable component
`t ↦ linEvol A t t₀ (P t₀ ξ)` for any `t₀ ≥ 0` and `ξ : E`. -/
theorem HasNonuniformExpDichotomyWith.tendsto_linEvol_proj_nhds_zero {A P : ℝ → E →L[ℝ] E}
    {K α μ : ℝ} (hd : HasNonuniformExpDichotomyWith A P K α μ) {t₀ : ℝ} (ht₀ : 0 ≤ t₀) (ξ : E) :
    Tendsto (fun t ↦ linEvol A t t₀ (P t₀ ξ)) atTop (𝓝 0) := by
  refine squeeze_zero_norm'
    (a := fun t ↦ (K * Real.exp ((α + μ) * t₀) * ‖ξ‖) * Real.exp (-α * t))
    ((eventually_ge_atTop t₀).mono fun t ht ↦ ?_) ?_
  · calc ‖linEvol A t t₀ (P t₀ ξ)‖
        = ‖((linEvol A t t₀).comp (P t₀)) ξ‖ := rfl
      _ ≤ ‖(linEvol A t t₀).comp (P t₀)‖ * ‖ξ‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ (K * Real.exp (-α * (t - t₀) + μ * t₀)) * ‖ξ‖ :=
          mul_le_mul_of_nonneg_right (hd.fwd (ht₀.trans ht) ht₀ ht) (norm_nonneg _)
      _ = (K * Real.exp ((α + μ) * t₀) * ‖ξ‖) * Real.exp (-α * t) := by
          have hexp : Real.exp (-α * (t - t₀) + μ * t₀) =
              Real.exp ((α + μ) * t₀) * Real.exp (-α * t) := by
            rw [← Real.exp_add]; congr 1; ring
          rw [hexp]; ring
  · simpa only [mul_zero, Function.comp_def, id_eq] using
      (Real.tendsto_exp_atBot.comp
        (Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hd.alpha_pos) tendsto_id)).const_mul
        (K * Real.exp ((α + μ) * t₀) * ‖ξ‖)

/-- Nonuniform exponential divergence to `+∞` as `t → ∞` of the norm of any nonzero unstable
component `t ↦ ‖linEvol A t t₀ ((ContinuousLinearMap.id ℝ E - P t₀) ξ)‖` for `t₀ ≥ 0`. -/
theorem HasNonuniformExpDichotomyWith.tendsto_norm_linEvol_sub_proj_atTop [CompleteSpace E]
    {A P : ℝ → E →L[ℝ] E} (hA : ContinuousOn A (Ici 0)) {K α μ : ℝ}
    (hd : HasNonuniformExpDichotomyWith A P K α μ) {t₀ : ℝ} (ht₀ : 0 ≤ t₀) {ξ : E}
    (hξ : (ContinuousLinearMap.id ℝ E - P t₀) ξ ≠ 0) :
    Tendsto (fun t ↦ ‖linEvol A t t₀ ((ContinuousLinearMap.id ℝ E - P t₀) ξ)‖) atTop atTop := by
  set v : E := (ContinuousLinearMap.id ℝ E - P t₀) ξ
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hξ
  have hK_pos : 0 < K := zero_lt_one.trans_le hd.K_ge_one
  have hαμ : 0 < α - μ := sub_pos.mpr hd.mu_lt_alpha
  have hlow : ∀ᶠ t in atTop,
      (‖v‖ / K * Real.exp (-α * t₀)) * Real.exp ((α - μ) * t) ≤ ‖linEvol A t t₀ v‖ := by
    refine (eventually_ge_atTop t₀).mono fun t ht ↦ ?_
    have ht0 : 0 ≤ t := ht₀.trans ht
    let Q : ℝ → E →L[ℝ] E := fun s ↦ ContinuousLinearMap.id ℝ E - P s
    have hQv : Q t₀ v = v := by
      simp only [Q, v, sub_apply, ContinuousLinearMap.id_apply, map_sub]
      rw [← ContinuousLinearMap.comp_apply, hd.comp_proj_self ht₀, sub_self, sub_zero]
    have hback : v = ((linEvol A t₀ t).comp (Q t)) (linEvol A t t₀ v) := by
      have hcomm : (Q t).comp (linEvol A t t₀) = (linEvol A t t₀).comp (Q t₀) :=
        hd.comm_complement ht0 ht₀
      calc v
          = linEvol A t₀ t (linEvol A t t₀ (Q t₀ v)) := by
              rw [hQv, linEvol_comp_symm_apply hA t₀ t]
        _ = linEvol A t₀ t (((linEvol A t t₀).comp (Q t₀)) v) := rfl
        _ = linEvol A t₀ t (((Q t).comp (linEvol A t t₀)) v) := by rw [hcomm]
        _ = ((linEvol A t₀ t).comp (Q t)) (linEvol A t t₀ v) := rfl
    have hbd : ‖v‖ ≤ (K * Real.exp (α * (t₀ - t) + μ * t)) * ‖linEvol A t t₀ v‖ := by
      calc ‖v‖
          = ‖((linEvol A t₀ t).comp (Q t)) (linEvol A t t₀ v)‖ := congrArg norm hback
        _ ≤ ‖(linEvol A t₀ t).comp (Q t)‖ * ‖linEvol A t t₀ v‖ :=
            ContinuousLinearMap.le_opNorm _ _
        _ ≤ (K * Real.exp (α * (t₀ - t) + μ * t)) * ‖linEvol A t t₀ v‖ :=
            mul_le_mul_of_nonneg_right (hd.bwd ht₀ ht0 ht) (norm_nonneg _)
    have hmul := mul_le_mul_of_nonneg_left hbd
      (mul_nonneg (one_div_nonneg.mpr hK_pos.le)
        (Real.exp_nonneg (-(α * (t₀ - t) + μ * t))))
    have hlhs : ((1 / K) * Real.exp (-(α * (t₀ - t) + μ * t))) * ‖v‖ =
        (‖v‖ / K * Real.exp (-α * t₀)) * Real.exp ((α - μ) * t) := by
      calc ((1 / K) * Real.exp (-(α * (t₀ - t) + μ * t))) * ‖v‖
          = (‖v‖ / K) * Real.exp ((-α * t₀) + ((α - μ) * t)) := by
              rw [show -(α * (t₀ - t) + μ * t) = (-α * t₀) + ((α - μ) * t) by ring]
              ring
        _ = (‖v‖ / K * Real.exp (-α * t₀)) * Real.exp ((α - μ) * t) := by
              rw [Real.exp_add]; ring
    have hrhs : ((1 / K) * Real.exp (-(α * (t₀ - t) + μ * t))) *
        ((K * Real.exp (α * (t₀ - t) + μ * t)) * ‖linEvol A t t₀ v‖) =
        ‖linEvol A t t₀ v‖ := by
      calc ((1 / K) * Real.exp (-(α * (t₀ - t) + μ * t))) *
            ((K * Real.exp (α * (t₀ - t) + μ * t)) * ‖linEvol A t t₀ v‖)
          = ((1 / K * K) *
              (Real.exp (-(α * (t₀ - t) + μ * t)) * Real.exp (α * (t₀ - t) + μ * t))) *
              ‖linEvol A t t₀ v‖ := by ring
        _ = ‖linEvol A t t₀ v‖ := by
            rw [one_div_mul_cancel hK_pos.ne', ← Real.exp_add, neg_add_cancel, Real.exp_zero,
              one_mul, one_mul]
    rwa [hlhs, hrhs] at hmul
  refine tendsto_atTop_mono' atTop hlow ?_
  have hc_pos : 0 < ‖v‖ / K * Real.exp (-α * t₀) :=
    mul_pos (div_pos hv_pos hK_pos) (Real.exp_pos _)
  exact Tendsto.const_mul_atTop hc_pos
    (Real.tendsto_exp_atTop.comp (Tendsto.const_mul_atTop hαμ tendsto_id))

/-- Existence of a nonuniform exponential dichotomy on `[0, ∞)` for `x' = A(t) x` with
constants `(K, α, μ)`. -/
def HasNonuniformExpDichotomyHalfLine (A : ℝ → E →L[ℝ] E) (K α μ : ℝ) : Prop :=
  ∃ P : ℝ → E →L[ℝ] E, HasNonuniformExpDichotomyWith A P K α μ

lemma hasNonuniformExpDichotomyHalfLine_def (A : ℝ → E →L[ℝ] E) (K α μ : ℝ) :
    HasNonuniformExpDichotomyHalfLine A K α μ =
      ∃ P : ℝ → E →L[ℝ] E, HasNonuniformExpDichotomyWith A P K α μ := rfl

@[simp, grind =]
lemma hasNonuniformExpDichotomyHalfLine_iff {A : ℝ → E →L[ℝ] E} {K α μ : ℝ} :
    HasNonuniformExpDichotomyHalfLine A K α μ ↔
      ∃ P : ℝ → E →L[ℝ] E, HasNonuniformExpDichotomyWith A P K α μ := Iff.rfl

end NonuniformExpDichotomy

/-! ### 3. Green's Operator and Half-Line Green Integral Infrastructure -/

section GreenOperator

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Green's operator `G(t, s)` associated to `x' = A(t) x` and projection family `P`, equal to
`Φ(t, s) ∘ P s` for `s ≤ t` and `-Φ(t, s) ∘ (Id - P s)` for `t < s`. -/
noncomputable def greenOp (A : ℝ → E →L[ℝ] E) (P : ℝ → E →L[ℝ] E) (t s : ℝ) : E →L[ℝ] E :=
  if s ≤ t then (linEvol A t s).comp (P s)
  else -((linEvol A t s).comp (ContinuousLinearMap.id ℝ E - P s))

lemma greenOp_def (A : ℝ → E →L[ℝ] E) (P : ℝ → E →L[ℝ] E) (t s : ℝ) :
    greenOp A P t s =
      if s ≤ t then (linEvol A t s).comp (P s)
      else -((linEvol A t s).comp (ContinuousLinearMap.id ℝ E - P s)) := rfl

@[simp, grind =]
lemma greenOp_apply_le (A : ℝ → E →L[ℝ] E) (P : ℝ → E →L[ℝ] E) {t s : ℝ} (hst : s ≤ t) :
    greenOp A P t s = (linEvol A t s).comp (P s) := by
  simp [greenOp_def, hst]

@[simp, grind =]
lemma greenOp_apply_gt (A : ℝ → E →L[ℝ] E) (P : ℝ → E →L[ℝ] E) {t s : ℝ} (hts : t < s) :
    greenOp A P t s = -((linEvol A t s).comp (ContinuousLinearMap.id ℝ E - P s)) := by
  simp [greenOp_def, not_le.mpr hts]

/-- Dichotomy operator norm bound on `greenOp A P t s` for `0 ≤ s ≤ t`. -/
theorem HasNonuniformExpDichotomyWith.norm_greenOp_le_of_le {A P : ℝ → E →L[ℝ] E} {K α μ : ℝ}
    (hd : HasNonuniformExpDichotomyWith A P K α μ) {t s : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    ‖greenOp A P t s‖ ≤ K * Real.exp (-α * (t - s) + μ * s) := by
  rw [greenOp_apply_le A P hst]
  exact hd.fwd (hs.trans hst) hs hst

/-- Dichotomy operator norm bound on `greenOp A P t s` for `0 ≤ t < s`. -/
theorem HasNonuniformExpDichotomyWith.norm_greenOp_le_of_gt {A P : ℝ → E →L[ℝ] E} {K α μ : ℝ}
    (hd : HasNonuniformExpDichotomyWith A P K α μ) {t s : ℝ} (ht : 0 ≤ t) (hts : t < s) :
    ‖greenOp A P t s‖ ≤ K * Real.exp (α * (t - s) + μ * s) := by
  rw [greenOp_apply_gt A P hts, norm_neg]
  exact hd.bwd ht (ht.trans hts.le) hts.le

section Complete

variable [CompleteSpace E]

/-- Continuity of `s ↦ greenOp A P t s` on `[0, t]`. -/
theorem HasNonuniformExpDichotomyWith.continuousOn_greenOp_Icc {A P : ℝ → E →L[ℝ] E}
    (hA : ContinuousOn A (Ici 0)) {K α μ : ℝ} (hd : HasNonuniformExpDichotomyWith A P K α μ)
    (t : ℝ) : ContinuousOn (fun s ↦ greenOp A P t s) (Icc 0 t) := by
  have h1 : Continuous fun s : ℝ ↦ linEvol A t s :=
    (continuous_linEvol hA).comp (continuous_const.prodMk continuous_id)
  have hcomp : ContinuousOn (fun s ↦ (linEvol A t s).comp (P s)) (Icc 0 t) :=
    (ContinuousLinearMap.compL ℝ E E E).continuous₂.continuousOn.comp
      (h1.continuousOn.prodMk ((hd.continuousOn_proj hA).mono Icc_subset_Ici_self))
      (fun _ _ ↦ mem_univ _)
  exact hcomp.congr fun s hs ↦ greenOp_apply_le A P hs.2

/-- Continuity of `s ↦ greenOp A P t s` on `(0, t]`. -/
theorem HasNonuniformExpDichotomyWith.continuousOn_greenOp_Ioc {A P : ℝ → E →L[ℝ] E}
    (hA : ContinuousOn A (Ici 0)) {K α μ : ℝ} (hd : HasNonuniformExpDichotomyWith A P K α μ)
    (t : ℝ) : ContinuousOn (fun s ↦ greenOp A P t s) (Ioc 0 t) :=
  (hd.continuousOn_greenOp_Icc hA t).mono Ioc_subset_Icc_self

/-- Continuity of `s ↦ greenOp A P t s` on `(t, ∞)` for `0 ≤ t`. -/
theorem HasNonuniformExpDichotomyWith.continuousOn_greenOp_Ioi {A P : ℝ → E →L[ℝ] E}
    (hA : ContinuousOn A (Ici 0)) {K α μ : ℝ} (hd : HasNonuniformExpDichotomyWith A P K α μ)
    {t : ℝ} (ht : 0 ≤ t) : ContinuousOn (fun s ↦ greenOp A P t s) (Ioi t) := by
  have h1 : Continuous fun s : ℝ ↦ linEvol A t s :=
    (continuous_linEvol hA).comp (continuous_const.prodMk continuous_id)
  have hQ : ContinuousOn (fun s ↦ ContinuousLinearMap.id ℝ E - P s) (Ioi t) :=
    continuousOn_const.sub ((hd.continuousOn_proj hA).mono (Ioi_subset_Ici ht))
  have hcomp : ContinuousOn
      (fun s ↦ -((linEvol A t s).comp (ContinuousLinearMap.id ℝ E - P s))) (Ioi t) :=
    ((ContinuousLinearMap.compL ℝ E E E).continuous₂.continuousOn.comp
      (h1.continuousOn.prodMk hQ) (fun _ _ ↦ mem_univ _)).neg
  exact hcomp.congr fun s (hs : t < s) ↦ greenOp_apply_gt A P hs

private lemma tendsto_neg_mul_atTop {ν : ℝ} (hν : 0 < ν) :
    Tendsto (fun s : ℝ ↦ -ν * s) atTop atBot :=
  Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hν) tendsto_id

private lemma integrableOn_Ioi_exp_neg_mul {ν : ℝ} (hν : 0 < ν) (C T : ℝ) :
    IntegrableOn (fun s : ℝ ↦ C * Real.exp (-ν * s)) (Ioi T) volume ∧
      ∫ s in Ioi T, C * Real.exp (-ν * s) = (C / ν) * Real.exp (-ν * T) := by
  have hderiv_raw : ∀ s : ℝ, HasDerivAt (fun r : ℝ ↦ -(1 / ν) * Real.exp (-ν * r))
      (Real.exp (-ν * s)) s := fun s ↦ by
    have hl : HasDerivAt (fun r : ℝ ↦ -ν * r) (-ν) s := by
      simpa using (hasDerivAt_id s).const_mul (-ν)
    refine ((Real.hasDerivAt_exp _).comp s hl |>.const_mul (-(1 / ν))).congr_deriv ?_
    field_simp [hν.ne']
  have hlim_raw : Tendsto (fun r : ℝ ↦ -(1 / ν) * Real.exp (-ν * r)) atTop (𝓝 0) := by
    simpa only [mul_zero, Function.comp_def] using
      (Real.tendsto_exp_atBot.comp (tendsto_neg_mul_atTop hν)).const_mul (-(1 / ν))
  have h1 : IntegrableOn (fun s : ℝ ↦ Real.exp (-ν * s)) (Ioi T) volume :=
    integrableOn_Ioi_deriv_of_nonneg' (fun s _ ↦ hderiv_raw s) (fun _ _ ↦ (Real.exp_pos _).le)
      hlim_raw
  refine ⟨h1.const_mul C, ?_⟩
  have hderiv : ∀ s : ℝ, HasDerivAt (fun r : ℝ ↦ -(C / ν) * Real.exp (-ν * r))
      (C * Real.exp (-ν * s)) s := fun s ↦ by
    have hl : HasDerivAt (fun r : ℝ ↦ -ν * r) (-ν) s := by
      simpa using (hasDerivAt_id s).const_mul (-ν)
    refine ((Real.hasDerivAt_exp _).comp s hl |>.const_mul (-(C / ν))).congr_deriv ?_
    field_simp [hν.ne']
  have hlim : Tendsto (fun r : ℝ ↦ -(C / ν) * Real.exp (-ν * r)) atTop (𝓝 0) := by
    simpa only [mul_zero, Function.comp_def] using
      (Real.tendsto_exp_atBot.comp (tendsto_neg_mul_atTop hν)).const_mul (-(C / ν))
  have hval := integral_Ioi_of_hasDerivAt_of_tendsto'
    (fun s _ ↦ hderiv s) (h1.const_mul C) hlim
  rw [hval, zero_sub, neg_mul, neg_neg]

private lemma intervalIntegral_exp_mul (c r a b : ℝ) (hr : r ≠ 0) :
    ∫ s in a..b, c * Real.exp (r * s) = (c / r) * (Real.exp (r * b) - Real.exp (r * a)) := by
  have hd : ∀ s ∈ uIcc a b,
      HasDerivAt (fun u : ℝ ↦ (c / r) * Real.exp (r * u)) (c * Real.exp (r * s)) s :=
    fun s _ ↦ by
      have hl : HasDerivAt (fun u : ℝ ↦ r * u) r s := by
        simpa using (hasDerivAt_id s).const_mul r
      refine ((Real.hasDerivAt_exp _).comp s hl |>.const_mul (c / r)).congr_deriv ?_
      field_simp [hr]
  have hint : IntervalIntegrable (fun s ↦ c * Real.exp (r * s)) volume a b :=
    Continuous.intervalIntegrable (by fun_prop) a b
  simpa only [mul_sub] using intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint

omit [CompleteSpace E] in
private lemma norm_greenOp_apply_le_of_gt {A P : ℝ → E →L[ℝ] E} {K α μ : ℝ}
    (hd : HasNonuniformExpDichotomyWith A P K α μ) {g : ℝ → E} {C γ : ℝ}
    (hg_bd : ∀ s ≥ 0, ‖g s‖ ≤ C * Real.exp (γ * s)) {t s : ℝ} (ht : 0 ≤ t) (hts : t < s) :
    ‖greenOp A P t s (g s)‖ ≤ (K * C * Real.exp (α * t)) * Real.exp (-(α - (γ + μ)) * s) := by
  have hs0 : 0 ≤ s := ht.trans hts.le
  have hK0 : 0 ≤ K := zero_le_one.trans hd.K_ge_one
  have h1 : ‖greenOp A P t s‖ ≤ K * Real.exp (α * (t - s) + μ * s) :=
    hd.norm_greenOp_le_of_gt ht hts
  have h2 : ‖g s‖ ≤ C * Real.exp (γ * s) := hg_bd s hs0
  calc ‖greenOp A P t s (g s)‖
      ≤ ‖greenOp A P t s‖ * ‖g s‖ := ContinuousLinearMap.le_opNorm _ _
    _ ≤ (K * Real.exp (α * (t - s) + μ * s)) * (C * Real.exp (γ * s)) :=
        mul_le_mul h1 h2 (norm_nonneg _) (mul_nonneg hK0 (Real.exp_nonneg _))
    _ = (K * C * Real.exp (α * t)) * Real.exp (-(α - (γ + μ)) * s) := by
        rw [mul_mul_mul_comm, ← Real.exp_add, mul_assoc (K * C), ← Real.exp_add]
        congr 2
        ring

/-- Bochner integrability of `s ↦ greenOp A P t s (g s)` on `(0, t]` whenever `g` is continuous
on `[0, ∞)`. -/
theorem HasNonuniformExpDichotomyWith.greenOp_apply_integrableOn_Ioc {A P : ℝ → E →L[ℝ] E}
    (hA : ContinuousOn A (Ici 0)) {K α μ : ℝ} (hd : HasNonuniformExpDichotomyWith A P K α μ)
    {g : ℝ → E} (hg_cont : ContinuousOn g (Ici 0)) (t : ℝ) :
    IntegrableOn (fun s ↦ greenOp A P t s (g s)) (Ioc 0 t) volume :=
  ((hd.continuousOn_greenOp_Icc hA t).clm_apply
    (hg_cont.mono Icc_subset_Ici_self)).integrableOn_Icc.mono_set Ioc_subset_Icc_self

/-- Bochner integrability of `s ↦ greenOp A P t s (g s)` on `(T, ∞)` for `0 ≤ t ≤ T` under the
growth condition `γ + μ < α`. -/
theorem HasNonuniformExpDichotomyWith.greenOp_apply_integrableOn_Ioi_of_le {A P : ℝ → E →L[ℝ] E}
    (hA : ContinuousOn A (Ici 0)) {K α μ : ℝ} (hd : HasNonuniformExpDichotomyWith A P K α μ)
    {g : ℝ → E} (hg_cont : ContinuousOn g (Ici 0)) {C γ : ℝ} (hγ : γ + μ < α)
    (hg_bd : ∀ s ≥ 0, ‖g s‖ ≤ C * Real.exp (γ * s)) {t T : ℝ} (ht : 0 ≤ t) (htT : t ≤ T) :
    IntegrableOn (fun s ↦ greenOp A P t s (g s)) (Ioi T) volume := by
  have hcont : ContinuousOn (fun s ↦ greenOp A P t s (g s)) (Ioi T) :=
    ((hd.continuousOn_greenOp_Ioi hA ht).mono (Ioi_subset_Ioi htT)).clm_apply
      (hg_cont.mono (Ioi_subset_Ici (ht.trans htT)))
  have hν : 0 < α - (γ + μ) := sub_pos.mpr hγ
  refine (integrableOn_Ioi_exp_neg_mul hν (K * C * Real.exp (α * t)) T).1.mono'
    (hcont.aestronglyMeasurable measurableSet_Ioi) ?_
  rw [ae_restrict_iff' measurableSet_Ioi]
  exact Eventually.of_forall fun s (hs : T < s) ↦
    norm_greenOp_apply_le_of_gt hd hg_bd ht (htT.trans_lt hs)

/-- Bochner integrability of `s ↦ greenOp A P t s (g s)` on `(0, ∞)` for any `t ≥ 0` when `g` is
continuous on `[0, ∞)` and satisfies `‖g s‖ ≤ C * exp (γ * s)` with `γ + μ < α`. -/
theorem HasNonuniformExpDichotomyWith.greenOp_apply_integrableOn_of_norm_le {A P : ℝ → E →L[ℝ] E}
    (hA : ContinuousOn A (Ici 0)) {K α μ : ℝ} (hd : HasNonuniformExpDichotomyWith A P K α μ)
    {g : ℝ → E} (hg_cont : ContinuousOn g (Ici 0)) {C γ : ℝ} (hγ : γ + μ < α)
    (hg_bd : ∀ s ≥ 0, ‖g s‖ ≤ C * Real.exp (γ * s)) {t : ℝ} (ht : 0 ≤ t) :
    IntegrableOn (fun s ↦ greenOp A P t s (g s)) (Ioi 0) volume := by
  rw [← Ioc_union_Ioi_eq_Ioi ht, integrableOn_union]
  exact ⟨hd.greenOp_apply_integrableOn_Ioc hA hg_cont t,
    hd.greenOp_apply_integrableOn_Ioi_of_le hA hg_cont hγ hg_bd ht le_rfl⟩

/-- Splitting formula decomposing `∫ s in Ioi 0, greenOp A P t s (g s)` into the stable integral
over `(0, t]` minus the unstable integral over `(t, ∞)` for `0 ≤ t`. -/
theorem HasNonuniformExpDichotomyWith.integral_greenOp_eq_sub {A P : ℝ → E →L[ℝ] E}
    (hA : ContinuousOn A (Ici 0)) {K α μ : ℝ} (hd : HasNonuniformExpDichotomyWith A P K α μ)
    {g : ℝ → E} (hg_cont : ContinuousOn g (Ici 0)) {C γ : ℝ} (hγ : γ + μ < α)
    (hg_bd : ∀ s ≥ 0, ‖g s‖ ≤ C * Real.exp (γ * s)) {t : ℝ} (ht : 0 ≤ t) :
    ∫ s in Ioi 0, greenOp A P t s (g s) =
      (∫ s in Ioc 0 t, (linEvol A t s).comp (P s) (g s)) -
        ∫ s in Ioi t, (linEvol A t s).comp (ContinuousLinearMap.id ℝ E - P s) (g s) := by
  have hi1 := hd.greenOp_apply_integrableOn_Ioc hA hg_cont t
  have hi2 := hd.greenOp_apply_integrableOn_Ioi_of_le hA hg_cont hγ hg_bd ht le_rfl
  rw [← Ioc_union_Ioi_eq_Ioi ht,
    setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi hi1 hi2]
  have h1 : ∫ s in Ioc 0 t, greenOp A P t s (g s) =
      ∫ s in Ioc 0 t, (linEvol A t s).comp (P s) (g s) :=
    setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ by
      rw [greenOp_apply_le A P hs.2]
  have h2 : ∫ s in Ioi t, greenOp A P t s (g s) =
      -∫ s in Ioi t, (linEvol A t s).comp (ContinuousLinearMap.id ℝ E - P s) (g s) := by
    rw [← integral_neg]
    exact setIntegral_congr_fun measurableSet_Ioi fun s (hs : t < s) ↦ by
      rw [greenOp_apply_gt A P hs, neg_apply]
  rw [h1, h2, sub_eq_add_neg]

/-- Tail norm bound on `∫ s in Ioi T, greenOp A P t s (g s)` for `0 ≤ t ≤ T`. -/
theorem HasNonuniformExpDichotomyWith.norm_integral_Ioi_greenOp_le {A P : ℝ → E →L[ℝ] E}
    (hA : ContinuousOn A (Ici 0)) {K α μ : ℝ} (hd : HasNonuniformExpDichotomyWith A P K α μ)
    {g : ℝ → E} (hg_cont : ContinuousOn g (Ici 0)) {C γ : ℝ} (hγ : γ + μ < α)
    (hg_bd : ∀ s ≥ 0, ‖g s‖ ≤ C * Real.exp (γ * s)) {t T : ℝ} (ht : 0 ≤ t) (htT : t ≤ T) :
    ‖∫ s in Ioi T, greenOp A P t s (g s)‖ ≤
      (K * C / (α - (γ + μ))) * Real.exp (α * t - (α - (γ + μ)) * T) := by
  have _hint : IntegrableOn (fun s ↦ greenOp A P t s (g s)) (Ioi T) volume :=
    hd.greenOp_apply_integrableOn_Ioi_of_le hA hg_cont hγ hg_bd ht htT
  have hν : 0 < α - (γ + μ) := sub_pos.mpr hγ
  have hmaj := integrableOn_Ioi_exp_neg_mul hν (K * C * Real.exp (α * t)) T
  have hnorm : ‖∫ s in Ioi T, greenOp A P t s (g s)‖ ≤
      ∫ s in Ioi T, (K * C * Real.exp (α * t)) * Real.exp (-(α - (γ + μ)) * s) := by
    refine norm_integral_le_of_norm_le hmaj.1 ?_
    rw [ae_restrict_iff' measurableSet_Ioi]
    exact Eventually.of_forall fun s (hs : T < s) ↦
      norm_greenOp_apply_le_of_gt hd hg_bd ht (htT.trans_lt hs)
  refine hnorm.trans_eq ?_
  rw [hmaj.2, mul_div_right_comm, mul_assoc (K * C / _), ← Real.exp_add, neg_mul, ← sub_eq_add_neg]

/-- Stable-branch norm bound on `∫ s in Ioc 0 t, greenOp A P t s (g s)` for `0 ≤ t` when
`0 < α + μ + γ`. -/
theorem HasNonuniformExpDichotomyWith.norm_integral_Ioc_greenOp_le {A P : ℝ → E →L[ℝ] E}
    (hA : ContinuousOn A (Ici 0)) {K α μ : ℝ} (hd : HasNonuniformExpDichotomyWith A P K α μ)
    {g : ℝ → E} (hg_cont : ContinuousOn g (Ici 0)) {C γ : ℝ} (hpos : 0 < α + μ + γ)
    (hg_bd : ∀ s ≥ 0, ‖g s‖ ≤ C * Real.exp (γ * s)) {t : ℝ} (ht : 0 ≤ t) :
    ‖∫ s in Ioc 0 t, greenOp A P t s (g s)‖ ≤
      (K * C / (α + μ + γ)) * (Real.exp ((μ + γ) * t) - Real.exp (-α * t)) := by
  have _hint : IntegrableOn (fun s ↦ greenOp A P t s (g s)) (Ioc 0 t) volume :=
    hd.greenOp_apply_integrableOn_Ioc hA hg_cont t
  have hK0 : 0 ≤ K := zero_le_one.trans hd.K_ge_one
  have hint_maj : IntegrableOn
      (fun s ↦ (K * C * Real.exp (-α * t)) * Real.exp ((α + μ + γ) * s)) (Ioc 0 t) volume :=
    (Continuous.integrableOn_Icc (by fun_prop)).mono_set Ioc_subset_Icc_self
  have hnorm : ‖∫ s in Ioc 0 t, greenOp A P t s (g s)‖ ≤
      ∫ s in Ioc 0 t, (K * C * Real.exp (-α * t)) * Real.exp ((α + μ + γ) * s) := by
    refine norm_integral_le_of_norm_le hint_maj ?_
    rw [ae_restrict_iff' measurableSet_Ioc]
    refine Eventually.of_forall fun s ⟨hs0, hst⟩ ↦ ?_
    have h1 : ‖greenOp A P t s‖ ≤ K * Real.exp (-α * (t - s) + μ * s) :=
      hd.norm_greenOp_le_of_le hs0.le hst
    have h2 : ‖g s‖ ≤ C * Real.exp (γ * s) := hg_bd s hs0.le
    calc ‖greenOp A P t s (g s)‖
        ≤ ‖greenOp A P t s‖ * ‖g s‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ (K * Real.exp (-α * (t - s) + μ * s)) * (C * Real.exp (γ * s)) :=
          mul_le_mul h1 h2 (norm_nonneg _) (mul_nonneg hK0 (Real.exp_nonneg _))
      _ = (K * C * Real.exp (-α * t)) * Real.exp ((α + μ + γ) * s) := by
          rw [mul_mul_mul_comm, ← Real.exp_add, mul_assoc (K * C), ← Real.exp_add]
          congr 2
          ring
  refine hnorm.trans_eq ?_
  rw [← intervalIntegral.integral_of_le ht,
    intervalIntegral_exp_mul (K * C * Real.exp (-α * t)) (α + μ + γ) 0 t hpos.ne',
    mul_zero, Real.exp_zero]
  calc (K * C * Real.exp (-α * t) / (α + μ + γ)) * (Real.exp ((α + μ + γ) * t) - 1)
      = (K * C / (α + μ + γ)) *
          (Real.exp (-α * t) * Real.exp ((α + μ + γ) * t) - Real.exp (-α * t)) := by ring
    _ = (K * C / (α + μ + γ)) * (Real.exp ((μ + γ) * t) - Real.exp (-α * t)) := by
        rw [← Real.exp_add]
        congr 3
        ring

/-- Explicit norm bound on `∫ s in Ioi 0, greenOp A P t s (g s)` for `0 ≤ t` when
`0 < α + μ + γ` and `γ + μ < α`. -/
theorem HasNonuniformExpDichotomyWith.norm_integral_greenOp_le {A P : ℝ → E →L[ℝ] E}
    (hA : ContinuousOn A (Ici 0)) {K α μ : ℝ} (hd : HasNonuniformExpDichotomyWith A P K α μ)
    {g : ℝ → E} (hg_cont : ContinuousOn g (Ici 0)) {C γ : ℝ} (hpos : 0 < α + μ + γ)
    (hγ : γ + μ < α) (hg_bd : ∀ s ≥ 0, ‖g s‖ ≤ C * Real.exp (γ * s)) {t : ℝ} (ht : 0 ≤ t) :
    ‖∫ s in Ioi 0, greenOp A P t s (g s)‖ ≤
      (K * C / (α + μ + γ) + K * C / (α - (γ + μ))) * Real.exp ((μ + γ) * t) := by
  have hi1 := hd.greenOp_apply_integrableOn_Ioc hA hg_cont t
  have hi2 := hd.greenOp_apply_integrableOn_Ioi_of_le hA hg_cont hγ hg_bd ht le_rfl
  have hC0 : 0 ≤ C := (norm_nonneg (g 0)).trans (by simpa using hg_bd 0 le_rfl)
  have hK0 : 0 ≤ K := zero_le_one.trans hd.K_ge_one
  have hsplit : ∫ s in Ioi 0, greenOp A P t s (g s) =
      (∫ s in Ioc 0 t, greenOp A P t s (g s)) + ∫ s in Ioi t, greenOp A P t s (g s) := by
    rw [← Ioc_union_Ioi_eq_Ioi ht,
      setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi hi1 hi2]
  have hb1 : ‖∫ s in Ioc 0 t, greenOp A P t s (g s)‖ ≤
      (K * C / (α + μ + γ)) * Real.exp ((μ + γ) * t) := by
    refine (hd.norm_integral_Ioc_greenOp_le hA hg_cont hpos hg_bd ht).trans ?_
    refine mul_le_mul_of_nonneg_left (sub_le_self _ (Real.exp_nonneg _)) ?_
    exact div_nonneg (mul_nonneg hK0 hC0) hpos.le
  have hb2 : ‖∫ s in Ioi t, greenOp A P t s (g s)‖ ≤
      (K * C / (α - (γ + μ))) * Real.exp ((μ + γ) * t) := by
    simpa only [show α * t - (α - (γ + μ)) * t = (μ + γ) * t by ring] using
      hd.norm_integral_Ioi_greenOp_le hA hg_cont hγ hg_bd ht le_rfl
  calc ‖∫ s in Ioi 0, greenOp A P t s (g s)‖
      = ‖(∫ s in Ioc 0 t, greenOp A P t s (g s)) + ∫ s in Ioi t, greenOp A P t s (g s)‖ := by
          rw [hsplit]
    _ ≤ ‖∫ s in Ioc 0 t, greenOp A P t s (g s)‖ + ‖∫ s in Ioi t, greenOp A P t s (g s)‖ :=
        norm_add_le _ _
    _ ≤ (K * C / (α + μ + γ)) * Real.exp ((μ + γ) * t) +
          (K * C / (α - (γ + μ))) * Real.exp ((μ + γ) * t) := add_le_add hb1 hb2
    _ = (K * C / (α + μ + γ) + K * C / (α - (γ + μ))) * Real.exp ((μ + γ) * t) :=
        (add_mul _ _ _).symm

/-- Integrability of `s ↦ ‖greenOp A P t s‖ * exp (γ * s)` on `(0, ∞)` for `0 ≤ t` whenever
`γ + μ < α`. -/
theorem HasNonuniformExpDichotomyWith.integrableOn_norm_greenOp_mul_exp
    {A P : ℝ → E →L[ℝ] E} (hA : ContinuousOn A (Ici 0)) {K α μ γ : ℝ}
    (hd : HasNonuniformExpDichotomyWith A P K α μ) (hγ : γ + μ < α) {t : ℝ} (ht : 0 ≤ t) :
    IntegrableOn (fun s ↦ ‖greenOp A P t s‖ * Real.exp (γ * s)) (Ioi 0) volume := by
  rw [← Ioc_union_Ioi_eq_Ioi ht, integrableOn_union]
  refine ⟨?_, ?_⟩
  · have hc : ContinuousOn (fun s ↦ ‖greenOp A P t s‖ * Real.exp (γ * s)) (Icc 0 t) :=
      (hd.continuousOn_greenOp_Icc hA t).norm.mul (Continuous.continuousOn (by fun_prop))
    exact hc.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  · have hc : ContinuousOn (fun s ↦ ‖greenOp A P t s‖ * Real.exp (γ * s)) (Ioi t) :=
      (hd.continuousOn_greenOp_Ioi hA ht).norm.mul (Continuous.continuousOn (by fun_prop))
    have hν : 0 < α - (γ + μ) := sub_pos.mpr hγ
    refine (integrableOn_Ioi_exp_neg_mul hν (K * Real.exp (α * t)) t).1.mono'
      (hc.aestronglyMeasurable measurableSet_Ioi) ?_
    rw [ae_restrict_iff' measurableSet_Ioi]
    refine Eventually.of_forall fun s (hts : t < s) ↦ ?_
    rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (Real.exp_nonneg _))]
    calc ‖greenOp A P t s‖ * Real.exp (γ * s)
        ≤ (K * Real.exp (α * (t - s) + μ * s)) * Real.exp (γ * s) :=
          mul_le_mul_of_nonneg_right (hd.norm_greenOp_le_of_gt ht hts) (Real.exp_nonneg _)
      _ = (K * Real.exp (α * t)) * Real.exp (-(α - (γ + μ)) * s) := by
          rw [mul_assoc K, ← Real.exp_add, mul_assoc K, ← Real.exp_add]
          congr 2; ring

/-- Scalar Green operator-norm integral bound on `(0, ∞)` for `0 ≤ t` when `0 < α + μ + γ` and
`γ + μ < α`. -/
theorem HasNonuniformExpDichotomyWith.integral_norm_greenOp_mul_exp_le
    {A P : ℝ → E →L[ℝ] E} (hA : ContinuousOn A (Ici 0)) {K α μ γ : ℝ}
    (hd : HasNonuniformExpDichotomyWith A P K α μ) (hpos : 0 < α + μ + γ) (hγ : γ + μ < α)
    {t : ℝ} (ht : 0 ≤ t) :
    ∫ s in Ioi 0, ‖greenOp A P t s‖ * Real.exp (γ * s) ≤
      (K / (α + μ + γ) + K / (α - (γ + μ))) * Real.exp ((μ + γ) * t) := by
  have hint := hd.integrableOn_norm_greenOp_mul_exp hA hγ ht
  have hK0 : 0 ≤ K := zero_le_one.trans hd.K_ge_one
  rw [← Ioc_union_Ioi_eq_Ioi ht,
    setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
      (hint.mono_set Ioc_subset_Ioi_self) (hint.mono_set (Ioi_subset_Ioi ht))]
  have hb1 : ∫ s in Ioc 0 t, ‖greenOp A P t s‖ * Real.exp (γ * s) ≤
      (K / (α + μ + γ)) * Real.exp ((μ + γ) * t) := by
    have hm : IntegrableOn
        (fun s ↦ (K * Real.exp (-α * t)) * Real.exp ((α + μ + γ) * s)) (Ioc 0 t) volume :=
      (Continuous.integrableOn_Icc (by fun_prop)).mono_set Ioc_subset_Icc_self
    have hle : ∫ s in Ioc 0 t, ‖greenOp A P t s‖ * Real.exp (γ * s) ≤
        ∫ s in Ioc 0 t, (K * Real.exp (-α * t)) * Real.exp ((α + μ + γ) * s) := by
      refine setIntegral_mono_on (hint.mono_set Ioc_subset_Ioi_self) hm measurableSet_Ioc
        fun s ⟨hs0, hst⟩ ↦ ?_
      calc ‖greenOp A P t s‖ * Real.exp (γ * s)
          ≤ (K * Real.exp (-α * (t - s) + μ * s)) * Real.exp (γ * s) :=
            mul_le_mul_of_nonneg_right (hd.norm_greenOp_le_of_le hs0.le hst) (Real.exp_nonneg _)
        _ = (K * Real.exp (-α * t)) * Real.exp ((α + μ + γ) * s) := by
            rw [mul_assoc K, ← Real.exp_add, mul_assoc K, ← Real.exp_add]
            congr 2; ring
    refine hle.trans ?_
    rw [← intervalIntegral.integral_of_le ht,
      intervalIntegral_exp_mul (K * Real.exp (-α * t)) (α + μ + γ) 0 t hpos.ne',
      mul_zero, Real.exp_zero]
    have hcalc : (K * Real.exp (-α * t) / (α + μ + γ)) * (Real.exp ((α + μ + γ) * t) - 1) =
        (K / (α + μ + γ)) * (Real.exp ((μ + γ) * t) - Real.exp (-α * t)) := by
      calc (K * Real.exp (-α * t) / (α + μ + γ)) * (Real.exp ((α + μ + γ) * t) - 1)
          = (K / (α + μ + γ)) *
              (Real.exp (-α * t) * Real.exp ((α + μ + γ) * t) - Real.exp (-α * t)) := by ring
        _ = (K / (α + μ + γ)) * (Real.exp ((μ + γ) * t) - Real.exp (-α * t)) := by
            rw [← Real.exp_add]; congr 3; ring
    rw [hcalc]
    exact mul_le_mul_of_nonneg_left (sub_le_self _ (Real.exp_nonneg _)) (div_nonneg hK0 hpos.le)
  have hb2 : ∫ s in Ioi t, ‖greenOp A P t s‖ * Real.exp (γ * s) ≤
      (K / (α - (γ + μ))) * Real.exp ((μ + γ) * t) := by
    have hν : 0 < α - (γ + μ) := sub_pos.mpr hγ
    have hm := integrableOn_Ioi_exp_neg_mul hν (K * Real.exp (α * t)) t
    have hle : ∫ s in Ioi t, ‖greenOp A P t s‖ * Real.exp (γ * s) ≤
        ∫ s in Ioi t, (K * Real.exp (α * t)) * Real.exp (-(α - (γ + μ)) * s) := by
      refine setIntegral_mono_on (hint.mono_set (Ioi_subset_Ioi ht)) hm.1 measurableSet_Ioi
        fun s (hts : t < s) ↦ ?_
      calc ‖greenOp A P t s‖ * Real.exp (γ * s)
          ≤ (K * Real.exp (α * (t - s) + μ * s)) * Real.exp (γ * s) :=
            mul_le_mul_of_nonneg_right (hd.norm_greenOp_le_of_gt ht hts) (Real.exp_nonneg _)
        _ = (K * Real.exp (α * t)) * Real.exp (-(α - (γ + μ)) * s) := by
            rw [mul_assoc K, ← Real.exp_add, mul_assoc K, ← Real.exp_add]
            congr 2; ring
    refine hle.trans_eq ?_
    rw [hm.2, mul_div_right_comm, mul_assoc (K / _), ← Real.exp_add]
    congr 2; ring
  exact (add_le_add hb1 hb2).trans_eq (add_mul _ _ _).symm

/-- Half-line variation-of-constants Green identity: for `0 ≤ t`,
`∫ s in Ioi 0, greenOp A P t s (g s) = linEvol A t 0 (∫ s in Ioi 0, greenOp A P 0 s (g s)) +
∫ s in 0..t, linEvol A t s (g s)`. -/
theorem HasNonuniformExpDichotomyWith.integral_greenOp_eq_linEvol_add_intervalIntegral
    {A P : ℝ → E →L[ℝ] E} (hA : ContinuousOn A (Ici 0)) {K α μ : ℝ}
    (hd : HasNonuniformExpDichotomyWith A P K α μ) {g : ℝ → E}
    (hg_cont : ContinuousOn g (Ici 0)) {C γ : ℝ} (hγ : γ + μ < α)
    (hg_bd : ∀ s ≥ 0, ‖g s‖ ≤ C * Real.exp (γ * s)) {t : ℝ} (ht : 0 ≤ t) :
    ∫ s in Ioi 0, greenOp A P t s (g s) =
      linEvol A t 0 (∫ s in Ioi 0, greenOp A P 0 s (g s)) +
        ∫ s in (0 : ℝ)..t, linEvol A t s (g s) := by
  have hi0 : IntegrableOn (fun s ↦ greenOp A P 0 s (g s)) (Ioi 0) volume :=
    hd.greenOp_apply_integrableOn_of_norm_le hA hg_cont hγ hg_bd le_rfl
  have hit : IntegrableOn (fun s ↦ greenOp A P t s (g s)) (Ioi 0) volume :=
    hd.greenOp_apply_integrableOn_of_norm_le hA hg_cont hγ hg_bd ht
  have hi_pull : IntegrableOn (fun s ↦ linEvol A t 0 (greenOp A P 0 s (g s))) (Ioi 0) volume :=
    (linEvol A t 0).integrable_comp hi0
  have hlin_0 : linEvol A t 0 (∫ s in Ioi 0, greenOp A P 0 s (g s)) =
      ∫ s in Ioi 0, linEvol A t 0 (greenOp A P 0 s (g s)) :=
    ((linEvol A t 0).integral_comp_comm hi0).symm
  have hcomp_gt : ∀ s : ℝ, 0 < s →
      linEvol A t 0 (greenOp A P 0 s (g s)) =
        -((linEvol A t s).comp (ContinuousLinearMap.id ℝ E - P s) (g s)) := fun s hs0 ↦ by
    rw [greenOp_apply_gt A P hs0, neg_apply, map_neg,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, linEvol_comp_apply hA]
  have hsplit_t : ∫ s in Ioi 0, greenOp A P t s (g s) =
      (∫ s in Ioc 0 t, greenOp A P t s (g s)) + ∫ s in Ioi t, greenOp A P t s (g s) := by
    rw [← Ioc_union_Ioi_eq_Ioi ht,
      setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
        (hit.mono_set Ioc_subset_Ioi_self) (hit.mono_set (Ioi_subset_Ioi ht))]
  have hsplit_0 : ∫ s in Ioi 0, linEvol A t 0 (greenOp A P 0 s (g s)) =
      (∫ s in Ioc 0 t, linEvol A t 0 (greenOp A P 0 s (g s))) +
        ∫ s in Ioi t, linEvol A t 0 (greenOp A P 0 s (g s)) := by
    rw [← Ioc_union_Ioi_eq_Ioi ht,
      setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
        (hi_pull.mono_set Ioc_subset_Ioi_self) (hi_pull.mono_set (Ioi_subset_Ioi ht))]
  have h_ioc_evol : IntegrableOn (fun s ↦ linEvol A t s (g s)) (Ioc 0 t) volume := by
    have hcont : ContinuousOn (fun s ↦ linEvol A t s (g s)) (Icc 0 t) :=
      ((continuous_linEvol hA).comp (continuous_const.prodMk continuous_id)).continuousOn.clm_apply
        (hg_cont.mono Icc_subset_Ici_self)
    exact hcont.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have h_ioc_eq : (∫ s in Ioc 0 t, linEvol A t 0 (greenOp A P 0 s (g s))) +
      ∫ s in (0 : ℝ)..t, linEvol A t s (g s) =
      ∫ s in Ioc 0 t, greenOp A P t s (g s) := by
    rw [intervalIntegral.integral_of_le ht,
      ← integral_add (hi_pull.mono_set Ioc_subset_Ioi_self) h_ioc_evol]
    refine setIntegral_congr_fun measurableSet_Ioc fun s ⟨hs0, hst⟩ ↦ ?_
    rw [hcomp_gt s hs0, greenOp_apply_le A P hst, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.comp_apply, sub_apply, ContinuousLinearMap.id_apply, map_sub]
    abel
  have h_ioi_eq : ∫ s in Ioi t, linEvol A t 0 (greenOp A P 0 s (g s)) =
      ∫ s in Ioi t, greenOp A P t s (g s) :=
    setIntegral_congr_fun measurableSet_Ioi fun s (hts : t < s) ↦ by
      rw [hcomp_gt s (ht.trans_lt hts), greenOp_apply_gt A P hts, neg_apply]
  rw [hlin_0, hsplit_t, hsplit_0, add_assoc, add_comm (∫ s in Ioi t, _), ← add_assoc, h_ioc_eq,
    h_ioi_eq]

private lemma intervalIntegral_hasDerivWithinAt_Ici {h : ℝ → E} (hh : ContinuousOn h (Ici 0))
    {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (fun τ ↦ ∫ s in (0 : ℝ)..τ, h s) (h t) (Ici 0) t := by
  let h_ext : ℝ → E := fun s ↦ h (max s 0)
  have hh_ext : Continuous h_ext :=
    hh.comp_continuous (continuous_id.max continuous_const) fun s ↦ le_max_right s 0
  have hd : HasDerivWithinAt (fun τ ↦ ∫ s in (0 : ℝ)..τ, h_ext s) (h t) (Ici 0) t := by
    simpa only [h_ext, max_eq_left ht] using
      (hh_ext.integral_hasStrictDerivAt 0 t).hasDerivAt.hasDerivWithinAt (s := Ici 0)
  refine hd.congr_of_eventuallyEq (eventually_nhdsWithin_of_forall fun τ (hτ : 0 ≤ τ) ↦ ?_) ?_
  · exact intervalIntegral.integral_congr fun s hs ↦ by
      rw [uIcc_of_le hτ] at hs
      simp only [h_ext, max_eq_left hs.1]
  · exact intervalIntegral.integral_congr fun s hs ↦ by
      rw [uIcc_of_le ht] at hs
      simp only [h_ext, max_eq_left hs.1]

/-- Half-line differentiation of the Green integral: for `0 ≤ t`,
`τ ↦ ∫ s in Ioi 0, greenOp A P τ s (g s)` solves `u' = A(t) u + g(t)` within `[0, ∞)`. -/
theorem HasNonuniformExpDichotomyWith.hasDerivWithinAt_Ici_integral_greenOp {A P : ℝ → E →L[ℝ] E}
    (hA : ContinuousOn A (Ici 0)) {K α μ : ℝ} (hd : HasNonuniformExpDichotomyWith A P K α μ)
    {g : ℝ → E} (hg_cont : ContinuousOn g (Ici 0)) {C γ : ℝ} (hγ : γ + μ < α)
    (hg_bd : ∀ s ≥ 0, ‖g s‖ ≤ C * Real.exp (γ * s)) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (fun τ ↦ ∫ s in Ioi 0, greenOp A P τ s (g s))
      (A t (∫ s in Ioi 0, greenOp A P t s (g s)) + g t) (Ici 0) t := by
  set I0 : E := ∫ s in Ioi 0, greenOp A P 0 s (g s)
  have hcont_0 : ContinuousOn (fun s ↦ linEvol A 0 s (g s)) (Ici 0) :=
    ((continuous_linEvol hA).comp (continuous_const.prodMk continuous_id)).continuousOn.clm_apply
      hg_cont
  have hd_evol : HasDerivWithinAt (fun τ ↦ linEvol A τ 0) ((A t).comp (linEvol A t 0)) (Ici 0) t :=
    (hasDerivAt_linEvol_fst hA ht 0).hasDerivWithinAt
  have hd_int : HasDerivWithinAt (fun τ ↦ I0 + ∫ s in (0 : ℝ)..τ, linEvol A 0 s (g s))
      (linEvol A 0 t (g t)) (Ici 0) t :=
    (intervalIntegral_hasDerivWithinAt_Ici hcont_0 ht).const_add I0
  have hd_prod : HasDerivWithinAt
      (fun τ ↦ linEvol A τ 0 (I0 + ∫ s in (0 : ℝ)..τ, linEvol A 0 s (g s)))
      ((A t) (linEvol A t 0 (I0 + ∫ s in (0 : ℝ)..t, linEvol A 0 s (g s))) +
        linEvol A t 0 (linEvol A 0 t (g t))) (Ici 0) t := by
    simpa only [ContinuousLinearMap.comp_apply] using hd_evol.clm_apply hd_int
  have hrepr : ∀ τ ∈ Ici (0 : ℝ),
      linEvol A τ 0 (I0 + ∫ s in (0 : ℝ)..τ, linEvol A 0 s (g s)) =
        ∫ s in Ioi 0, greenOp A P τ s (g s) := fun τ (hτ : 0 ≤ τ) ↦ by
    have hint_0 : IntervalIntegrable (fun s ↦ linEvol A 0 s (g s)) volume 0 τ :=
      (hcont_0.mono (by rw [uIcc_of_le hτ]; exact Icc_subset_Ici_self)).intervalIntegrable
    rw [map_add, ← ContinuousLinearMap.intervalIntegral_comp_comm (linEvol A τ 0) hint_0]
    have hcomp_int : ∫ s in (0 : ℝ)..τ, linEvol A τ 0 (linEvol A 0 s (g s)) =
        ∫ s in (0 : ℝ)..τ, linEvol A τ s (g s) :=
      intervalIntegral.integral_congr fun s _ ↦ linEvol_comp_apply hA τ 0 s (g s)
    rw [hcomp_int, (hd.integral_greenOp_eq_linEvol_add_intervalIntegral
      hA hg_cont hγ hg_bd hτ).symm]
  have hd_eq := hd_prod.congr_of_eventuallyEq
    (eventually_nhdsWithin_of_forall fun τ hτ ↦ (hrepr τ hτ).symm) (hrepr t ht).symm
  simpa only [hrepr t ht, linEvol_comp_symm_apply hA t 0] using hd_eq

/-- Half-line continuity of `t ↦ ∫ s in Ioi 0, greenOp A P t s (g s)` on `[0, ∞)`. -/
theorem HasNonuniformExpDichotomyWith.continuousOn_integral_greenOp {A P : ℝ → E →L[ℝ] E}
    (hA : ContinuousOn A (Ici 0)) {K α μ : ℝ} (hd : HasNonuniformExpDichotomyWith A P K α μ)
    {g : ℝ → E} (hg_cont : ContinuousOn g (Ici 0)) {C γ : ℝ} (hγ : γ + μ < α)
    (hg_bd : ∀ s ≥ 0, ‖g s‖ ≤ C * Real.exp (γ * s)) :
    ContinuousOn (fun t ↦ ∫ s in Ioi 0, greenOp A P t s (g s)) (Ici 0) :=
  fun _ ht ↦ (hd.hasDerivWithinAt_Ici_integral_greenOp hA hg_cont hγ hg_bd ht).continuousWithinAt

end Complete

end GreenOperator

/-! ### 4. Nonuniform Bounded Growth and Dichotomy-Growth Rate Constraint -/

section BoundedGrowthAndLemma1

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Nonuniform bounded growth on `[0, ∞)` for `x' = A(t) x` with constants `(K₀, a, ε)`
(`1 ≤ K₀`, `0 < a`, `0 ≤ ε`): `‖Φ(t, s)‖ ≤ K₀ * exp (a * |t - s| + ε * s)` for `t, s ≥ 0`. -/
def HasNonuniformBoundedGrowthHalfLine (A : ℝ → E →L[ℝ] E) (K₀ a ε : ℝ) : Prop :=
  1 ≤ K₀ ∧ 0 < a ∧ 0 ≤ ε ∧
    ∀ t ≥ 0, ∀ s ≥ 0, ‖linEvol A t s‖ ≤ K₀ * Real.exp (a * |t - s| + ε * s)

lemma hasNonuniformBoundedGrowthHalfLine_def (A : ℝ → E →L[ℝ] E) (K₀ a ε : ℝ) :
    HasNonuniformBoundedGrowthHalfLine A K₀ a ε =
      (1 ≤ K₀ ∧ 0 < a ∧ 0 ≤ ε ∧
        ∀ t ≥ 0, ∀ s ≥ 0, ‖linEvol A t s‖ ≤ K₀ * Real.exp (a * |t - s| + ε * s)) := rfl

@[simp, grind =]
lemma hasNonuniformBoundedGrowthHalfLine_iff {A : ℝ → E →L[ℝ] E} {K₀ a ε : ℝ} :
    HasNonuniformBoundedGrowthHalfLine A K₀ a ε ↔
      1 ≤ K₀ ∧ 0 < a ∧ 0 ≤ ε ∧
        ∀ t ≥ 0, ∀ s ≥ 0, ‖linEvol A t s‖ ≤ K₀ * Real.exp (a * |t - s| + ε * s) := Iff.rfl

lemma HasNonuniformBoundedGrowthHalfLine.K0_ge_one {A : ℝ → E →L[ℝ] E} {K₀ a ε : ℝ}
    (h : HasNonuniformBoundedGrowthHalfLine A K₀ a ε) : 1 ≤ K₀ :=
  h.1

lemma HasNonuniformBoundedGrowthHalfLine.a_pos {A : ℝ → E →L[ℝ] E} {K₀ a ε : ℝ}
    (h : HasNonuniformBoundedGrowthHalfLine A K₀ a ε) : 0 < a :=
  h.2.1

lemma HasNonuniformBoundedGrowthHalfLine.eps_nonneg {A : ℝ → E →L[ℝ] E} {K₀ a ε : ℝ}
    (h : HasNonuniformBoundedGrowthHalfLine A K₀ a ε) : 0 ≤ ε :=
  h.2.2.1

lemma HasNonuniformBoundedGrowthHalfLine.bound {A : ℝ → E →L[ℝ] E} {K₀ a ε : ℝ}
    (h : HasNonuniformBoundedGrowthHalfLine A K₀ a ε) {t s : ℝ} (ht : 0 ≤ t) (hs : 0 ≤ s) :
    ‖linEvol A t s‖ ≤ K₀ * Real.exp (a * |t - s| + ε * s) :=
  h.2.2.2 t ht s hs

/-- Compatibility inequality `α ≤ a + max μ ε` between nonuniform exponential dichotomy and
nonuniform bounded growth rates on a nontrivial complete real Banach space `E`. -/
theorem growth_add_max_ge_dichotomyRate [CompleteSpace E] [Nontrivial E]
    {A : ℝ → E →L[ℝ] E} (hA : ContinuousOn A (Ici 0)) {K α μ K₀ a ε : ℝ}
    (hNUED : HasNonuniformExpDichotomyHalfLine A K α μ)
    (hNUBG : HasNonuniformBoundedGrowthHalfLine A K₀ a ε) :
    α ≤ a + max μ ε := by
  by_contra hnot
  have hgt : a + max μ ε < α := lt_of_not_ge hnot
  have h_eps : -α + a + ε < 0 := by linarith [le_max_right μ ε]
  have h_mu : -α + a + μ < 0 := by linarith [le_max_left μ ε]
  obtain ⟨P, hd⟩ := hNUED
  have hK0 : 0 ≤ K := zero_le_one.trans hd.K_ge_one
  have hK0' : 0 ≤ K₀ := zero_le_one.trans hNUBG.K0_ge_one
  have h_est : ∀ t ≥ 0, (1 : ℝ) ≤
      K * K₀ * (Real.exp ((-α + a + ε) * t) + Real.exp ((-α + a + μ) * t)) := fun t ht ↦ by
    have hid : ContinuousLinearMap.id ℝ E =
        ((linEvol A t 0).comp (P 0)).comp (linEvol A 0 t) +
          (linEvol A t 0).comp ((linEvol A 0 t).comp (ContinuousLinearMap.id ℝ E - P t)) := by
      have hsplit : ContinuousLinearMap.id ℝ E = P 0 + (ContinuousLinearMap.id ℝ E - P 0) :=
        (add_sub_cancel _ _).symm
      calc ContinuousLinearMap.id ℝ E
          = (linEvol A t 0).comp (linEvol A 0 t) := (linEvol_comp_symm hA t 0).symm
        _ = (linEvol A t 0).comp ((ContinuousLinearMap.id ℝ E).comp (linEvol A 0 t)) := by
            rw [ContinuousLinearMap.id_comp]
        _ = (linEvol A t 0).comp
              ((P 0 + (ContinuousLinearMap.id ℝ E - P 0)).comp (linEvol A 0 t)) := by
            conv_lhs => rw [hsplit]
        _ = ((linEvol A t 0).comp (P 0)).comp (linEvol A 0 t) +
              (linEvol A t 0).comp ((ContinuousLinearMap.id ℝ E - P 0).comp (linEvol A 0 t)) := by
            simp only [ContinuousLinearMap.add_comp, ContinuousLinearMap.comp_add,
              ContinuousLinearMap.comp_assoc]
        _ = ((linEvol A t 0).comp (P 0)).comp (linEvol A 0 t) +
              (linEvol A t 0).comp ((linEvol A 0 t).comp (ContinuousLinearMap.id ℝ E - P t)) := by
            rw [hd.comm_complement le_rfl ht]
    have h1 : ‖((linEvol A t 0).comp (P 0)).comp (linEvol A 0 t)‖ ≤
        K * K₀ * Real.exp ((-α + a + ε) * t) := by
      have hf := hd.fwd ht le_rfl ht
      have hb := hNUBG.bound le_rfl ht
      rw [sub_zero, mul_zero, add_zero] at hf
      rw [zero_sub, abs_neg, abs_of_nonneg ht] at hb
      calc ‖((linEvol A t 0).comp (P 0)).comp (linEvol A 0 t)‖
          ≤ ‖(linEvol A t 0).comp (P 0)‖ * ‖linEvol A 0 t‖ := ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ (K * Real.exp (-α * t)) * (K₀ * Real.exp (a * t + ε * t)) :=
            mul_le_mul hf hb (norm_nonneg _) (mul_nonneg hK0 (Real.exp_nonneg _))
        _ = K * K₀ * Real.exp ((-α + a + ε) * t) := by
            rw [mul_mul_mul_comm, ← Real.exp_add,
              show -α * t + (a * t + ε * t) = (-α + a + ε) * t by ring]
    have h2 : ‖(linEvol A t 0).comp ((linEvol A 0 t).comp (ContinuousLinearMap.id ℝ E - P t))‖ ≤
        K * K₀ * Real.exp ((-α + a + μ) * t) := by
      have hg := hNUBG.bound ht le_rfl
      have hq := hd.bwd le_rfl ht ht
      rw [sub_zero, abs_of_nonneg ht, mul_zero, add_zero] at hg
      rw [zero_sub] at hq
      calc ‖(linEvol A t 0).comp ((linEvol A 0 t).comp (ContinuousLinearMap.id ℝ E - P t))‖
          ≤ ‖linEvol A t 0‖ * ‖(linEvol A 0 t).comp (ContinuousLinearMap.id ℝ E - P t)‖ :=
            ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ (K₀ * Real.exp (a * t)) * (K * Real.exp (α * (-t) + μ * t)) :=
            mul_le_mul hg hq (norm_nonneg _) (mul_nonneg hK0' (Real.exp_nonneg _))
        _ = K * K₀ * Real.exp ((-α + a + μ) * t) := by
            rw [mul_mul_mul_comm, mul_comm K₀ K, ← Real.exp_add,
              show a * t + (α * (-t) + μ * t) = (-α + a + μ) * t by ring]
    calc (1 : ℝ)
        = ‖ContinuousLinearMap.id ℝ E‖ := (ContinuousLinearMap.norm_id (𝕜 := ℝ) (E := E)).symm
      _ = ‖((linEvol A t 0).comp (P 0)).comp (linEvol A 0 t) +
            (linEvol A t 0).comp ((linEvol A 0 t).comp (ContinuousLinearMap.id ℝ E - P t))‖ :=
          congrArg norm hid
      _ ≤ ‖((linEvol A t 0).comp (P 0)).comp (linEvol A 0 t)‖ +
            ‖(linEvol A t 0).comp ((linEvol A 0 t).comp (ContinuousLinearMap.id ℝ E - P t))‖ :=
          norm_add_le _ _
      _ ≤ K * K₀ * Real.exp ((-α + a + ε) * t) + K * K₀ * Real.exp ((-α + a + μ) * t) :=
          add_le_add h1 h2
      _ = K * K₀ * (Real.exp ((-α + a + ε) * t) + Real.exp ((-α + a + μ) * t)) :=
          (mul_add _ _ _).symm
  have hlim1 : Tendsto (fun t : ℝ ↦ Real.exp ((-α + a + ε) * t)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (Tendsto.const_mul_atTop_of_neg h_eps tendsto_id)
  have hlim2 : Tendsto (fun t : ℝ ↦ Real.exp ((-α + a + μ) * t)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (Tendsto.const_mul_atTop_of_neg h_mu tendsto_id)
  have hlim : Tendsto
      (fun t : ℝ ↦ K * K₀ * (Real.exp ((-α + a + ε) * t) + Real.exp ((-α + a + μ) * t)))
      atTop (𝓝 0) := by
    simpa only [add_zero, mul_zero] using (hlim1.add hlim2).const_mul (K * K₀)
  have hle0 : (1 : ℝ) ≤ 0 :=
    ge_of_tendsto hlim ((eventually_ge_atTop 0).mono fun t ht ↦ h_est t ht)
  linarith

end BoundedGrowthAndLemma1

end Papers.arxiv_2409_19197
