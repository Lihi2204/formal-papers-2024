module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yingcong Li, Ankit Singh Rawat, Samet
   Oymak, "Fine-grained Analysis of In-context Linear Estimation: Data, Architecture, and
   Beyond", arXiv:2407.10005 (v1), https://arxiv.org/abs/2407.10005. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Strong
public import Papers.arxiv_2407_10005.ModelEquivalence

import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Strong Convexity of PGD Risk and Uniqueness of Optimal Attention Predictors

Formalizes Lemma 1 of Section 2 (`sec/setup.tex`) and Appendix A (`app/simplified.tex`):

* `pgdQuadObj`, `pgdLinTerm`, `pgdConstTerm`, and `pgdRisk_eq_pgdQuadObj_add_lin_const`:
  quadratic-linear-constant decomposition (`\eqref{cvx eq 1}`) of `pgdRisk` under
  `HasDataMoments` and `HasIndependentZeroOddNoise`.
* `pgdRisk_strongConvexOn_iff` and `strongConvexOn_pgdQuadObj_iff`: equivalence between
  `m`-strong convexity of `pgdRisk` (under the Frobenius norm), `m`-strong convexity of
  `pgdQuadObj`, and the coercivity bound `(m / 2) * ‖W‖ ^ 2 ≤ pgdQuadObj ... W`.
* `continuous_pgdRisk`, `existsUnique_isMinOn_pgdRisk_of_strongConvexOn`, and
  `optAttPred_ae_eq_optPgdPred` (**Lemma 1**): existence and uniqueness
  of the global minimizer `W_opt` of `pgdRisk`, and `P`-almost-everywhere agreement between any
  optimal single-layer linear attention predictor and the optimal 1-step PGD predictor.

## Main declarations

* `Papers.arxiv_2407_10005.pgdQuadObj`,
  `Papers.arxiv_2407_10005.pgdLinTerm`,
  `Papers.arxiv_2407_10005.pgdConstTerm`,
  `Papers.arxiv_2407_10005.pgdRisk_eq_pgdQuadObj_add_lin_const`.
* `Papers.arxiv_2407_10005.pgdRisk_strongConvexOn_iff`,
  `Papers.arxiv_2407_10005.strongConvexOn_pgdQuadObj_iff`,
  `Papers.arxiv_2407_10005.continuous_pgdRisk`,
  `Papers.arxiv_2407_10005.existsUnique_isMinOn_pgdRisk_of_strongConvexOn`,
  `Papers.arxiv_2407_10005.optAttPred_ae_eq_optPgdPred`.

## Source correspondence

* `sec/setup.tex`: `\label{lemma cvx 1}`.
* `app/simplified.tex`: `\eqref{cvx eq 1}` and Proof of Lemma 1.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Matrix
open scoped Matrix Matrix.Norms.Frobenius

namespace Papers.arxiv_2407_10005

section StrongConvexityLemma1

variable {Ω : Type*} [MeasurableSpace Ω] {n d : ℕ}

/-! ### 1. Quadratic-linear-constant decomposition of `pgdRisk` -/

/-- The homogeneous quadratic part
$\mathbb{E}[(x^\top W X^\top X \beta)^2] + \mathbb{E}[(x^\top W X^\top \xi)^2]$
of the population PGD risk. -/
def pgdQuadObj (P : Measure Ω) (X : Ω → Matrix (Fin n) (Fin d) ℝ)
    (x β : Ω → Fin d → ℝ) (ξ : Ω → Fin n → ℝ) (W : Matrix (Fin d) (Fin d) ℝ) : ℝ :=
  (∫ ω, (x ω ⬝ᵥ (W * (X ω)ᵀ * X ω).mulVec (β ω)) ^ 2 ∂P) +
    ∫ ω, (x ω ⬝ᵥ (W * (X ω)ᵀ).mulVec (ξ ω)) ^ 2 ∂P

theorem pgdQuadObj_def (P : Measure Ω) (X : Ω → Matrix (Fin n) (Fin d) ℝ)
    (x β : Ω → Fin d → ℝ) (ξ : Ω → Fin n → ℝ) (W : Matrix (Fin d) (Fin d) ℝ) :
    pgdQuadObj P X x β ξ W =
      (∫ ω, (x ω ⬝ᵥ (W * (X ω)ᵀ * X ω).mulVec (β ω)) ^ 2 ∂P) +
        ∫ ω, (x ω ⬝ᵥ (W * (X ω)ᵀ).mulVec (ξ ω)) ^ 2 ∂P := rfl

/-- The linear term $-2\mathbb{E}[(x^\top\beta)(x^\top W X^\top X\beta) +
\xi_{\mathrm{query}}(x^\top W X^\top\xi)]$ in the expansion of `pgdRisk`. -/
def pgdLinTerm (P : Measure Ω) (X : Ω → Matrix (Fin n) (Fin d) ℝ)
    (x β : Ω → Fin d → ℝ) (ξ : Ω → Fin n → ℝ) (ξ_query : Ω → ℝ)
    (W : Matrix (Fin d) (Fin d) ℝ) : ℝ :=
  -2 * ∫ ω, ((x ω ⬝ᵥ β ω) * (x ω ⬝ᵥ (W * (X ω)ᵀ * X ω).mulVec (β ω)) +
    ξ_query ω * (x ω ⬝ᵥ (W * (X ω)ᵀ).mulVec (ξ ω))) ∂P

theorem pgdLinTerm_def (P : Measure Ω) (X : Ω → Matrix (Fin n) (Fin d) ℝ)
    (x β : Ω → Fin d → ℝ) (ξ : Ω → Fin n → ℝ) (ξ_query : Ω → ℝ)
    (W : Matrix (Fin d) (Fin d) ℝ) :
    pgdLinTerm P X x β ξ ξ_query W =
      -2 * ∫ ω, ((x ω ⬝ᵥ β ω) * (x ω ⬝ᵥ (W * (X ω)ᵀ * X ω).mulVec (β ω)) +
        ξ_query ω * (x ω ⬝ᵥ (W * (X ω)ᵀ).mulVec (ξ ω))) ∂P := rfl

/-- The constant (weight-independent) term
$\mathbb{E}[(x^\top \beta)^2 + \xi_{\mathrm{query}}^2]$ in the expansion of `pgdRisk`. -/
def pgdConstTerm (P : Measure Ω) (x β : Ω → Fin d → ℝ) (ξ_query : Ω → ℝ) : ℝ :=
  ∫ ω, ((x ω ⬝ᵥ β ω) ^ 2 + (ξ_query ω) ^ 2) ∂P

theorem pgdConstTerm_def (P : Measure Ω) (x β : Ω → Fin d → ℝ) (ξ_query : Ω → ℝ) :
    pgdConstTerm P x β ξ_query = ∫ ω, ((x ω ⬝ᵥ β ω) ^ 2 + (ξ_query ω) ^ 2) ∂P := rfl

private lemma pgdPred_split (W : Matrix (Fin d) (Fin d) ℝ) (X : Matrix (Fin n) (Fin d) ℝ)
    (x β : Fin d → ℝ) (ξ : Fin n → ℝ) :
    pgdPred W X (linearDemoLabels X β ξ) x =
      x ⬝ᵥ (W * Xᵀ * X).mulVec β + x ⬝ᵥ (W * Xᵀ).mulVec ξ := by
  rw [pgdPred_def, linearDemoLabels_def, Matrix.mulVec_add, dotProduct_add]
  simp only [Matrix.mulVec_mulVec]

/-- Quadratic-linear-constant decomposition of `pgdRisk` under `HasDataMoments` and
`HasIndependentZeroOddNoise`. -/
theorem pgdRisk_eq_pgdQuadObj_add_lin_const {P : Measure Ω}
    {X : Ω → Matrix (Fin n) (Fin d) ℝ} {x β : Ω → Fin d → ℝ}
    {ξ : Ω → Fin n → ℝ} {ξ_query : Ω → ℝ}
    (h_int : HasDataMoments P X x β)
    (h_noise : HasIndependentZeroOddNoise P X x β ξ ξ_query)
    (W : Matrix (Fin d) (Fin d) ℝ) :
    pgdRisk P X x β ξ ξ_query W =
      pgdQuadObj P X x β ξ W + pgdLinTerm P X x β ξ ξ_query W +
        pgdConstTerm P x β ξ_query := by
  have ht := integrable_pgdRisk_terms h_int h_noise W
  let sig : Ω → ℝ := fun ω ↦ x ω ⬝ᵥ β ω - x ω ⬝ᵥ (W * (X ω)ᵀ * X ω).mulVec (β ω)
  let noi : Ω → ℝ := fun ω ↦ ξ_query ω - x ω ⬝ᵥ (W * (X ω)ᵀ).mulVec (ξ ω)
  have h1 : ∀ ω, (linearQueryLabel (x ω) (β ω) (ξ_query ω) -
      pgdPred W (X ω) (linearDemoLabels (X ω) (β ω) (ξ ω)) (x ω)) ^ 2 =
      ((sig ω) ^ 2 + (noi ω) ^ 2) + 2 * (sig ω * noi ω) := fun ω ↦ by
    rw [linearQueryLabel_def, pgdPred_split]
    dsimp [sig, noi]; ring
  have hsig_sq : ∫ ω, (sig ω) ^ 2 ∂P =
      (∫ ω, (x ω ⬝ᵥ β ω) ^ 2 ∂P) +
        (∫ ω, (x ω ⬝ᵥ (W * (X ω)ᵀ * X ω).mulVec (β ω)) ^ 2 ∂P) -
        ∫ ω, 2 * ((x ω ⬝ᵥ β ω) * (x ω ⬝ᵥ (W * (X ω)ᵀ * X ω).mulVec (β ω))) ∂P := by
    have hs : ∀ ω, (sig ω) ^ 2 = ((x ω ⬝ᵥ β ω) ^ 2 +
        (x ω ⬝ᵥ (W * (X ω)ᵀ * X ω).mulVec (β ω)) ^ 2) -
        2 * ((x ω ⬝ᵥ β ω) * (x ω ⬝ᵥ (W * (X ω)ᵀ * X ω).mulVec (β ω))) := fun ω ↦ by
      dsimp [sig]; ring
    simp_rw [hs]
    rw [integral_sub (by exact ht.2.2.2.2.1.add ht.2.2.2.1) (by exact ht.2.2.2.2.2.1),
      integral_add (by exact ht.2.2.2.2.1) (by exact ht.2.2.2.1)]
  have hnoi_sq : ∫ ω, (noi ω) ^ 2 ∂P =
      (∫ ω, (ξ_query ω) ^ 2 ∂P) + (∫ ω, (x ω ⬝ᵥ (W * (X ω)ᵀ).mulVec (ξ ω)) ^ 2 ∂P) -
        ∫ ω, 2 * (ξ_query ω * (x ω ⬝ᵥ (W * (X ω)ᵀ).mulVec (ξ ω))) ∂P := by
    have hn : ∀ ω, (noi ω) ^ 2 = ((ξ_query ω) ^ 2 +
        (x ω ⬝ᵥ (W * (X ω)ᵀ).mulVec (ξ ω)) ^ 2) -
        2 * (ξ_query ω * (x ω ⬝ᵥ (W * (X ω)ᵀ).mulVec (ξ ω))) := fun ω ↦ by
      dsimp [noi]; ring
    simp_rw [hn]
    rw [integral_sub (by exact ht.2.2.2.2.2.2.2.1.add ht.2.2.2.2.2.2.1)
        (by exact ht.2.2.2.2.2.2.2.2.1),
      integral_add (by exact ht.2.2.2.2.2.2.2.1) (by exact ht.2.2.2.2.2.2.1)]
  have hlin1 : Integrable (fun ω ↦ (x ω ⬝ᵥ β ω) *
      (x ω ⬝ᵥ (W * (X ω)ᵀ * X ω).mulVec (β ω))) P := by
    simpa [mul_assoc] using ht.2.2.2.2.2.1.const_mul (1 / 2 : ℝ)
  have hlin2 : Integrable (fun ω ↦ ξ_query ω * (x ω ⬝ᵥ (W * (X ω)ᵀ).mulVec (ξ ω))) P := by
    simpa [mul_assoc] using ht.2.2.2.2.2.2.2.2.1.const_mul (1 / 2 : ℝ)
  have hlin_split : pgdLinTerm P X x β ξ ξ_query W =
      - (∫ ω, 2 * ((x ω ⬝ᵥ β ω) * (x ω ⬝ᵥ (W * (X ω)ᵀ * X ω).mulVec (β ω))) ∂P) -
        ∫ ω, 2 * (ξ_query ω * (x ω ⬝ᵥ (W * (X ω)ᵀ).mulVec (ξ ω))) ∂P := by
    rw [pgdLinTerm_def, integral_add hlin1 hlin2,
      integral_const_mul (2 : ℝ) (fun ω ↦ (x ω ⬝ᵥ β ω) * _),
      integral_const_mul (2 : ℝ) (fun ω ↦ ξ_query ω * _)]
    ring
  rw [pgdRisk_def]
  simp_rw [h1]
  rw [integral_add (by exact ht.1.add ht.2.1) (by exact ht.2.2.1),
    integral_add (by exact ht.1) (by exact ht.2.1), integral_const_mul,
    ht.2.2.2.2.2.2.2.2.2, mul_zero, add_zero, hsig_sq, hnoi_sq, pgdQuadObj_def, hlin_split,
    pgdConstTerm_def, integral_add (by exact ht.2.2.2.2.1) (by exact ht.2.2.2.2.2.2.2.1)]
  ring

private lemma pgdLinTerm_affine {P : Measure Ω} {X : Ω → Matrix (Fin n) (Fin d) ℝ}
    {x β : Ω → Fin d → ℝ} {ξ : Ω → Fin n → ℝ} {ξ_query : Ω → ℝ}
    (h_int : HasDataMoments P X x β) (h_noise : HasIndependentZeroOddNoise P X x β ξ ξ_query)
    {a b : ℝ} (U V : Matrix (Fin d) (Fin d) ℝ) :
    pgdLinTerm P X x β ξ ξ_query (a • U + b • V) =
      a * pgdLinTerm P X x β ξ ξ_query U + b * pgdLinTerm P X x β ξ ξ_query V := by
  have hint (W : Matrix (Fin d) (Fin d) ℝ) :
      Integrable (fun ω ↦ (x ω ⬝ᵥ β ω) * (x ω ⬝ᵥ (W * (X ω)ᵀ * X ω).mulVec (β ω)) +
        ξ_query ω * (x ω ⬝ᵥ (W * (X ω)ᵀ).mulVec (ξ ω))) P := by
    have ht := integrable_pgdRisk_terms h_int h_noise W
    have h1 : Integrable (fun ω ↦ (x ω ⬝ᵥ β ω) *
        (x ω ⬝ᵥ (W * (X ω)ᵀ * X ω).mulVec (β ω))) P := by
      simpa [mul_assoc] using ht.2.2.2.2.2.1.const_mul (1 / 2 : ℝ)
    have h2 : Integrable (fun ω ↦ ξ_query ω * (x ω ⬝ᵥ (W * (X ω)ᵀ).mulVec (ξ ω))) P := by
      simpa [mul_assoc] using ht.2.2.2.2.2.2.2.2.1.const_mul (1 / 2 : ℝ)
    exact h1.add h2
  have hpt (ω : Ω) :
      (x ω ⬝ᵥ β ω) * (x ω ⬝ᵥ ((a • U + b • V) * (X ω)ᵀ * X ω).mulVec (β ω)) +
        ξ_query ω * (x ω ⬝ᵥ ((a • U + b • V) * (X ω)ᵀ).mulVec (ξ ω)) =
      a * ((x ω ⬝ᵥ β ω) * (x ω ⬝ᵥ (U * (X ω)ᵀ * X ω).mulVec (β ω)) +
        ξ_query ω * (x ω ⬝ᵥ (U * (X ω)ᵀ).mulVec (ξ ω))) +
      b * ((x ω ⬝ᵥ β ω) * (x ω ⬝ᵥ (V * (X ω)ᵀ * X ω).mulVec (β ω)) +
        ξ_query ω * (x ω ⬝ᵥ (V * (X ω)ᵀ).mulVec (ξ ω))) := by
    simp only [Matrix.add_mul, Matrix.smul_mul, Matrix.add_mulVec, Matrix.smul_mulVec,
      dotProduct_add, dotProduct_smul, smul_eq_mul]
    ring
  rw [pgdLinTerm_def]
  simp_rw [hpt]
  rw [integral_add ((hint U).const_mul a) ((hint V).const_mul b),
    integral_const_mul, integral_const_mul, pgdLinTerm_def, pgdLinTerm_def]
  ring

/-! ### 2. Strong convexity equivalences and coercivity characterization -/

/-- Under `HasDataMoments` and `HasIndependentZeroOddNoise`, `pgdRisk` is `m`-strongly convex on
`Set.univ` (under the Frobenius norm) if and only if the quadratic part `pgdQuadObj` is
`m`-strongly convex. -/
theorem pgdRisk_strongConvexOn_iff {P : Measure Ω}
    {X : Ω → Matrix (Fin n) (Fin d) ℝ} {x β : Ω → Fin d → ℝ}
    {ξ : Ω → Fin n → ℝ} {ξ_query : Ω → ℝ}
    (h_int : HasDataMoments P X x β)
    (h_noise : HasIndependentZeroOddNoise P X x β ξ ξ_query) (m : ℝ) :
    StrongConvexOn (Set.univ : Set (Matrix (Fin d) (Fin d) ℝ)) m
        (pgdRisk P X x β ξ ξ_query) ↔
      StrongConvexOn (Set.univ : Set (Matrix (Fin d) (Fin d) ℝ)) m
        (pgdQuadObj P X x β ξ) := by
  refine and_congr_right fun _ ↦
    forall₄_congr fun U _ V _ ↦ forall₅_congr fun a b _ _ hab ↦ ?_
  have hc : a * pgdConstTerm P x β ξ_query + b * pgdConstTerm P x β ξ_query =
      pgdConstTerm P x β ξ_query := by
    rw [← add_mul, hab, one_mul]
  simp only [pgdRisk_eq_pgdQuadObj_add_lin_const h_int h_noise,
    pgdLinTerm_affine h_int h_noise, smul_eq_mul]
  constructor <;> intro h <;> linarith [hc]

private lemma quad_integral_parallelogram (g : Ω → Matrix (Fin d) (Fin d) ℝ →ₗ[ℝ] ℝ)
    {P : Measure Ω} (hg : ∀ W, Integrable (fun ω ↦ (g ω W) ^ 2) P)
    (U V : Matrix (Fin d) (Fin d) ℝ) {a b : ℝ} (hab : a + b = 1) :
    a * (∫ ω, (g ω U) ^ 2 ∂P) + b * (∫ ω, (g ω V) ^ 2 ∂P) -
        (∫ ω, (g ω (a • U + b • V)) ^ 2 ∂P) =
      a * b * ∫ ω, (g ω (U - V)) ^ 2 ∂P := by
  have hpt (ω : Ω) :
      a * (g ω U) ^ 2 + b * (g ω V) ^ 2 - (g ω (a • U + b • V)) ^ 2 =
        a * b * (g ω (U - V)) ^ 2 := by
    rw [map_add, map_smul, map_smul, map_sub, smul_eq_mul, smul_eq_mul]
    obtain rfl : b = 1 - a := eq_sub_of_add_eq' hab
    ring
  rw [← integral_const_mul a, ← integral_const_mul b,
    ← integral_add (by exact (hg U).const_mul a) (by exact (hg V).const_mul b),
    ← integral_sub (by exact ((hg U).const_mul a).add ((hg V).const_mul b)) (by exact hg _)]
  have heq : (fun ω ↦ (a * (g ω U) ^ 2 + b * (g ω V) ^ 2) - (g ω (a • U + b • V)) ^ 2) =
      fun ω ↦ a * b * (g ω (U - V)) ^ 2 := funext hpt
  rw [heq, integral_const_mul]

/-- Characterization of `StrongConvexOn` for `pgdQuadObj` via a homogeneous quadratic lower bound
`(m / 2) * ‖W‖ ^ 2 ≤ pgdQuadObj ... W` under the Frobenius norm. -/
theorem strongConvexOn_pgdQuadObj_iff {P : Measure Ω}
    {X : Ω → Matrix (Fin n) (Fin d) ℝ} {x β : Ω → Fin d → ℝ}
    {ξ : Ω → Fin n → ℝ} {ξ_query : Ω → ℝ}
    (h_int : HasDataMoments P X x β)
    (h_noise : HasIndependentZeroOddNoise P X x β ξ ξ_query) (m : ℝ) :
    StrongConvexOn (Set.univ : Set (Matrix (Fin d) (Fin d) ℝ)) m
        (pgdQuadObj P X x β ξ) ↔
      ∀ W : Matrix (Fin d) (Fin d) ℝ, (m / 2) * ‖W‖ ^ 2 ≤ pgdQuadObj P X x β ξ W := by
  let L₁ : Ω → Matrix (Fin d) (Fin d) ℝ →ₗ[ℝ] ℝ := fun ω ↦
    { toFun := fun W ↦ x ω ⬝ᵥ (W * (X ω)ᵀ * X ω).mulVec (β ω)
      map_add' := fun U V ↦ by
        simp only [Matrix.add_mul, Matrix.add_mulVec, dotProduct_add]
      map_smul' := fun r U ↦ by
        simp only [Matrix.smul_mul, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul,
          RingHom.id_apply] }
  let L₂ : Ω → Matrix (Fin d) (Fin d) ℝ →ₗ[ℝ] ℝ := fun ω ↦
    { toFun := fun W ↦ x ω ⬝ᵥ (W * (X ω)ᵀ).mulVec (ξ ω)
      map_add' := fun U V ↦ by
        simp only [Matrix.add_mul, Matrix.add_mulVec, dotProduct_add]
      map_smul' := fun r U ↦ by
        simp only [Matrix.smul_mul, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul,
          RingHom.id_apply] }
  have h1 : ∀ W, Integrable (fun ω ↦ (L₁ ω W) ^ 2) P := fun W ↦
    (integrable_pgdRisk_terms h_int h_noise W).2.2.2.1
  have h2 : ∀ W, Integrable (fun ω ↦ (L₂ ω W) ^ 2) P := fun W ↦
    (integrable_pgdRisk_terms h_int h_noise W).2.2.2.2.2.2.1
  have hpar (U V : Matrix (Fin d) (Fin d) ℝ) {a b : ℝ} (hab : a + b = 1) :
      a * pgdQuadObj P X x β ξ U + b * pgdQuadObj P X x β ξ V -
          pgdQuadObj P X x β ξ (a • U + b • V) =
        a * b * pgdQuadObj P X x β ξ (U - V) := by
    have p1 := quad_integral_parallelogram L₁ h1 U V hab
    have p2 := quad_integral_parallelogram L₂ h2 U V hab
    dsimp [L₁, L₂] at p1 p2
    rw [pgdQuadObj_def, pgdQuadObj_def, pgdQuadObj_def, pgdQuadObj_def]
    linarith
  constructor
  · intro hsc W
    have h := hsc.2 (Set.mem_univ W) (Set.mem_univ (0 : Matrix (Fin d) (Fin d) ℝ))
      (by norm_num) (by norm_num) (by norm_num : (1 / 2 : ℝ) + (1 / 2 : ℝ) = 1)
    have h0 : pgdQuadObj P X x β ξ 0 = 0 := by simp [pgdQuadObj_def]
    have hp := hpar W 0 (by norm_num : (1 / 2 : ℝ) + (1 / 2 : ℝ) = 1)
    rw [h0, mul_zero, add_zero, sub_zero] at hp
    simp only [smul_eq_mul] at h
    rw [h0, mul_zero, add_zero, sub_zero] at h
    linarith
  · intro hlow
    refine ⟨convex_univ, fun U _ V _ a b ha hb hab ↦ ?_⟩
    have hmul := mul_le_mul_of_nonneg_left (hlow (U - V)) (mul_nonneg ha hb)
    have hp := hpar U V hab
    simp only [smul_eq_mul]
    linarith

/-! ### 3. Continuity, unique minimizer, and optimal attention equivalence (Lemma 1) -/

private lemma continuous_entry (k l : Fin d) :
    Continuous (fun W : Matrix (Fin d) (Fin d) ℝ ↦ W k l) := by
  refine continuous_iff_continuousAt.mpr fun W₀ ↦
    Metric.continuousAt_iff.mpr fun ε hε ↦ ⟨ε, hε, fun {W} hW ↦ ?_⟩
  rw [dist_eq_norm] at hW ⊢
  rw [Real.norm_eq_abs, ← Matrix.sub_apply W W₀ k l]
  exact (Matrix.norm_apply_le_frobenius_norm (W - W₀) k l).trans_lt hW

private lemma dot_mul_mulVec_eq_sum_single {m : ℕ} (W : Matrix (Fin d) (Fin d) ℝ)
    (A : Matrix (Fin d) (Fin m) ℝ) (v : Fin m → ℝ) (x : Fin d → ℝ) :
    x ⬝ᵥ (W * A).mulVec v =
      ∑ p : Fin d × Fin d, W p.1 p.2 * (x ⬝ᵥ (Matrix.single p.1 p.2 (1 : ℝ) * A).mulVec v) := by
  have hL : x ⬝ᵥ (W * A).mulVec v =
      ∑ p₁ : Fin d, ∑ p₂ : Fin d, W p₁ p₂ * (x p₁ * ∑ k : Fin m, A p₂ k * v k) := by
    rw [dotProduct]
    calc ∑ p₁ : Fin d, x p₁ * ((W * A).mulVec v) p₁
      _ = ∑ p₁ : Fin d, x p₁ * ∑ k : Fin m, (∑ p₂ : Fin d, W p₁ p₂ * A p₂ k) * v k := by
          refine Finset.sum_congr rfl fun p₁ _ ↦ ?_
          simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply]
      _ = ∑ p₁ : Fin d, ∑ k : Fin m, ∑ p₂ : Fin d, x p₁ * (W p₁ p₂ * A p₂ k * v k) := by
          refine Finset.sum_congr rfl fun p₁ _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [Finset.sum_mul, Finset.mul_sum]
      _ = ∑ p₁ : Fin d, ∑ p₂ : Fin d, ∑ k : Fin m, W p₁ p₂ * (x p₁ * (A p₂ k * v k)) := by
          refine Finset.sum_congr rfl fun p₁ _ ↦ ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun p₂ _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
      _ = ∑ p₁ : Fin d, ∑ p₂ : Fin d, W p₁ p₂ * (x p₁ * ∑ k : Fin m, A p₂ k * v k) := by
          refine Finset.sum_congr rfl fun p₁ _ ↦ Finset.sum_congr rfl fun p₂ _ ↦ ?_
          rw [← Finset.mul_sum, ← Finset.mul_sum]
  have hsingle (p₁ p₂ : Fin d) :
      x ⬝ᵥ (Matrix.single p₁ p₂ (1 : ℝ) * A).mulVec v = x p₁ * ∑ k : Fin m, A p₂ k * v k := by
    have hrow (i : Fin d) (k : Fin m) :
        (Matrix.single p₁ p₂ (1 : ℝ) * A) i k = if i = p₁ then A p₂ k else 0 := by
      rw [Matrix.mul_apply]
      by_cases hi : i = p₁
      · subst hi
        simp only [↓reduceIte]
        rw [Finset.sum_eq_single p₂
          (fun j _ hj ↦ by simp [hj.symm])
          (fun hmem ↦ (hmem (Finset.mem_univ _)).elim)]
        simp
      · simp only [hi, ↓reduceIte]
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        simp [Ne.symm hi]
    rw [dotProduct]
    calc ∑ i : Fin d, x i * ((Matrix.single p₁ p₂ (1 : ℝ) * A).mulVec v) i
      _ = ∑ i : Fin d, if i = p₁ then x p₁ * ∑ k : Fin m, A p₂ k * v k else 0 := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          simp only [Matrix.mulVec, dotProduct, hrow]
          by_cases hi : i = p₁
          · subst hi; simp
          · simp [hi]
      _ = x p₁ * ∑ k : Fin m, A p₂ k * v k := by simp
  rw [hL, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun p₁ _ ↦ Finset.sum_congr rfl fun p₂ _ ↦ ?_
  rw [hsingle p₁ p₂]

private lemma pgdQuadObj_eq_poly {P : Measure Ω}
    {X : Ω → Matrix (Fin n) (Fin d) ℝ} {x β : Ω → Fin d → ℝ}
    {ξ : Ω → Fin n → ℝ} {ξ_query : Ω → ℝ}
    (h_int : HasDataMoments P X x β)
    (h_noise : HasIndependentZeroOddNoise P X x β ξ ξ_query)
    (W : Matrix (Fin d) (Fin d) ℝ) :
    pgdQuadObj P X x β ξ W =
      ∑ p : Fin d × Fin d, ∑ q : Fin d × Fin d, W p.1 p.2 * W q.1 q.2 *
        ((∫ ω, (x ω ⬝ᵥ (Matrix.single p.1 p.2 (1 : ℝ) * (X ω)ᵀ * X ω).mulVec (β ω)) *
          (x ω ⬝ᵥ (Matrix.single q.1 q.2 (1 : ℝ) * (X ω)ᵀ * X ω).mulVec (β ω)) ∂P) +
        (∫ ω, (x ω ⬝ᵥ (Matrix.single p.1 p.2 (1 : ℝ) * (X ω)ᵀ).mulVec (ξ ω)) *
          (x ω ⬝ᵥ (Matrix.single q.1 q.2 (1 : ℝ) * (X ω)ᵀ).mulVec (ξ ω)) ∂P)) := by
  let E : Fin d × Fin d → Matrix (Fin d) (Fin d) ℝ :=
    fun p ↦ Matrix.single p.1 p.2 (1 : ℝ)
  have hA (p : Fin d × Fin d) :
      Integrable (fun ω ↦ (x ω ⬝ᵥ (E p * (X ω)ᵀ * X ω).mulVec (β ω)) ^ 2) P :=
    (integrable_pgdRisk_terms h_int h_noise (E p)).2.2.2.1
  have hB (p : Fin d × Fin d) :
      Integrable (fun ω ↦ (x ω ⬝ᵥ (E p * (X ω)ᵀ).mulVec (ξ ω)) ^ 2) P :=
    (integrable_pgdRisk_terms h_int h_noise (E p)).2.2.2.2.2.2.1
  have hA_mul (p q : Fin d × Fin d) :
      Integrable (fun ω ↦ (x ω ⬝ᵥ (E p * (X ω)ᵀ * X ω).mulVec (β ω)) *
        (x ω ⬝ᵥ (E q * (X ω)ᵀ * X ω).mulVec (β ω))) P := by
    have hsum := (integrable_pgdRisk_terms h_int h_noise (E p + E q)).2.2.2.1
    have hp := hA p; have hq := hA q
    have heq : (fun ω ↦ (x ω ⬝ᵥ (E p * (X ω)ᵀ * X ω).mulVec (β ω)) *
        (x ω ⬝ᵥ (E q * (X ω)ᵀ * X ω).mulVec (β ω))) =
        fun ω ↦ (1 / 2 : ℝ) * ((x ω ⬝ᵥ ((E p + E q) * (X ω)ᵀ * X ω).mulVec (β ω)) ^ 2 -
          (x ω ⬝ᵥ (E p * (X ω)ᵀ * X ω).mulVec (β ω)) ^ 2 -
          (x ω ⬝ᵥ (E q * (X ω)ᵀ * X ω).mulVec (β ω)) ^ 2) := by
      ext ω
      simp only [Matrix.add_mul, Matrix.add_mulVec, dotProduct_add]
      ring
    rw [heq]
    exact ((hsum.sub hp).sub hq).const_mul _
  have hB_mul (p q : Fin d × Fin d) :
      Integrable (fun ω ↦ (x ω ⬝ᵥ (E p * (X ω)ᵀ).mulVec (ξ ω)) *
        (x ω ⬝ᵥ (E q * (X ω)ᵀ).mulVec (ξ ω))) P := by
    have hsum := (integrable_pgdRisk_terms h_int h_noise (E p + E q)).2.2.2.2.2.2.1
    have hp := hB p; have hq := hB q
    have heq : (fun ω ↦ (x ω ⬝ᵥ (E p * (X ω)ᵀ).mulVec (ξ ω)) *
        (x ω ⬝ᵥ (E q * (X ω)ᵀ).mulVec (ξ ω))) =
        fun ω ↦ (1 / 2 : ℝ) * ((x ω ⬝ᵥ ((E p + E q) * (X ω)ᵀ).mulVec (ξ ω)) ^ 2 -
          (x ω ⬝ᵥ (E p * (X ω)ᵀ).mulVec (ξ ω)) ^ 2 -
          (x ω ⬝ᵥ (E q * (X ω)ᵀ).mulVec (ξ ω)) ^ 2) := by
      ext ω
      simp only [Matrix.add_mul, Matrix.add_mulVec, dotProduct_add]
      ring
    rw [heq]
    exact ((hsum.sub hp).sub hq).const_mul _
  have h_lin1 (ω : Ω) :
      x ω ⬝ᵥ (W * (X ω)ᵀ * X ω).mulVec (β ω) =
        ∑ p : Fin d × Fin d, W p.1 p.2 * (x ω ⬝ᵥ (E p * (X ω)ᵀ * X ω).mulVec (β ω)) := by
    simpa [E, Matrix.mul_assoc] using
      dot_mul_mulVec_eq_sum_single W ((X ω)ᵀ * X ω) (β ω) (x ω)
  have h_lin2 (ω : Ω) :
      x ω ⬝ᵥ (W * (X ω)ᵀ).mulVec (ξ ω) =
        ∑ p : Fin d × Fin d, W p.1 p.2 * (x ω ⬝ᵥ (E p * (X ω)ᵀ).mulVec (ξ ω)) :=
    dot_mul_mulVec_eq_sum_single W (X ω)ᵀ (ξ ω) (x ω)
  have h_int1 :
      (∫ ω, (x ω ⬝ᵥ (W * (X ω)ᵀ * X ω).mulVec (β ω)) ^ 2 ∂P) =
        ∑ p : Fin d × Fin d, ∑ q : Fin d × Fin d, W p.1 p.2 * W q.1 q.2 *
          ∫ ω, (x ω ⬝ᵥ (E p * (X ω)ᵀ * X ω).mulVec (β ω)) *
            (x ω ⬝ᵥ (E q * (X ω)ᵀ * X ω).mulVec (β ω)) ∂P := by
    have heq : (fun ω ↦ (x ω ⬝ᵥ (W * (X ω)ᵀ * X ω).mulVec (β ω)) ^ 2) =
        fun ω ↦ ∑ p : Fin d × Fin d, ∑ q : Fin d × Fin d,
          (W p.1 p.2 * W q.1 q.2) *
            ((x ω ⬝ᵥ (E p * (X ω)ᵀ * X ω).mulVec (β ω)) *
              (x ω ⬝ᵥ (E q * (X ω)ᵀ * X ω).mulVec (β ω))) := by
      ext ω
      rw [h_lin1 ω, sq, Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ by ring
    rw [heq, integral_finsetSum _ fun p _ ↦
      integrable_finsetSum _ fun q _ ↦ (hA_mul p q).const_mul _]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [integral_finsetSum _ fun q _ ↦ (hA_mul p q).const_mul _]
    refine Finset.sum_congr rfl fun q _ ↦ by rw [integral_const_mul]
  have h_int2 :
      (∫ ω, (x ω ⬝ᵥ (W * (X ω)ᵀ).mulVec (ξ ω)) ^ 2 ∂P) =
        ∑ p : Fin d × Fin d, ∑ q : Fin d × Fin d, W p.1 p.2 * W q.1 q.2 *
          ∫ ω, (x ω ⬝ᵥ (E p * (X ω)ᵀ).mulVec (ξ ω)) *
            (x ω ⬝ᵥ (E q * (X ω)ᵀ).mulVec (ξ ω)) ∂P := by
    have heq : (fun ω ↦ (x ω ⬝ᵥ (W * (X ω)ᵀ).mulVec (ξ ω)) ^ 2) =
        fun ω ↦ ∑ p : Fin d × Fin d, ∑ q : Fin d × Fin d,
          (W p.1 p.2 * W q.1 q.2) *
            ((x ω ⬝ᵥ (E p * (X ω)ᵀ).mulVec (ξ ω)) *
              (x ω ⬝ᵥ (E q * (X ω)ᵀ).mulVec (ξ ω))) := by
      ext ω
      rw [h_lin2 ω, sq, Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ by ring
    rw [heq, integral_finsetSum _ fun p _ ↦
      integrable_finsetSum _ fun q _ ↦ (hB_mul p q).const_mul _]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [integral_finsetSum _ fun q _ ↦ (hB_mul p q).const_mul _]
    refine Finset.sum_congr rfl fun q _ ↦ by rw [integral_const_mul]
  rw [pgdQuadObj_def, h_int1, h_int2, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun q _ ↦ by ring

private lemma pgdLinTerm_eq_sum {P : Measure Ω}
    {X : Ω → Matrix (Fin n) (Fin d) ℝ} {x β : Ω → Fin d → ℝ}
    {ξ : Ω → Fin n → ℝ} {ξ_query : Ω → ℝ}
    (h_int : HasDataMoments P X x β)
    (h_noise : HasIndependentZeroOddNoise P X x β ξ ξ_query)
    (W : Matrix (Fin d) (Fin d) ℝ) :
    pgdLinTerm P X x β ξ ξ_query W =
      ∑ p : Fin d × Fin d, W p.1 p.2 *
        pgdLinTerm P X x β ξ ξ_query (Matrix.single p.1 p.2 (1 : ℝ)) := by
  let E : Fin d × Fin d → Matrix (Fin d) (Fin d) ℝ :=
    fun p ↦ Matrix.single p.1 p.2 (1 : ℝ)
  have hint (W' : Matrix (Fin d) (Fin d) ℝ) :
      Integrable (fun ω ↦ (x ω ⬝ᵥ β ω) * (x ω ⬝ᵥ (W' * (X ω)ᵀ * X ω).mulVec (β ω)) +
        ξ_query ω * (x ω ⬝ᵥ (W' * (X ω)ᵀ).mulVec (ξ ω))) P := by
    have ht := integrable_pgdRisk_terms h_int h_noise W'
    have h1 : Integrable (fun ω ↦ (x ω ⬝ᵥ β ω) *
        (x ω ⬝ᵥ (W' * (X ω)ᵀ * X ω).mulVec (β ω))) P := by
      simpa [mul_assoc] using ht.2.2.2.2.2.1.const_mul (1 / 2 : ℝ)
    have h2 : Integrable (fun ω ↦ ξ_query ω * (x ω ⬝ᵥ (W' * (X ω)ᵀ).mulVec (ξ ω))) P := by
      simpa [mul_assoc] using ht.2.2.2.2.2.2.2.2.1.const_mul (1 / 2 : ℝ)
    exact h1.add h2
  have hpt (ω : Ω) :
      (x ω ⬝ᵥ β ω) * (x ω ⬝ᵥ (W * (X ω)ᵀ * X ω).mulVec (β ω)) +
        ξ_query ω * (x ω ⬝ᵥ (W * (X ω)ᵀ).mulVec (ξ ω)) =
      ∑ p : Fin d × Fin d, W p.1 p.2 *
        ((x ω ⬝ᵥ β ω) * (x ω ⬝ᵥ (E p * (X ω)ᵀ * X ω).mulVec (β ω)) +
          ξ_query ω * (x ω ⬝ᵥ (E p * (X ω)ᵀ).mulVec (ξ ω))) := by
    have h1 := dot_mul_mulVec_eq_sum_single W ((X ω)ᵀ * X ω) (β ω) (x ω)
    have h2 := dot_mul_mulVec_eq_sum_single W (X ω)ᵀ (ξ ω) (x ω)
    simp only [← Matrix.mul_assoc] at h1
    rw [h1, h2, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    dsimp [E]; ring
  rw [pgdLinTerm_def]
  simp_rw [hpt]
  rw [integral_finsetSum _ fun p _ ↦ (hint (E p)).const_mul (W p.1 p.2), Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [integral_const_mul, pgdLinTerm_def]
  ring

/-- Continuity of `pgdRisk` under the Frobenius norm when `HasDataMoments` and
`HasIndependentZeroOddNoise` hold. -/
theorem continuous_pgdRisk {P : Measure Ω}
    {X : Ω → Matrix (Fin n) (Fin d) ℝ} {x β : Ω → Fin d → ℝ}
    {ξ : Ω → Fin n → ℝ} {ξ_query : Ω → ℝ}
    (h_int : HasDataMoments P X x β)
    (h_noise : HasIndependentZeroOddNoise P X x β ξ ξ_query) :
    Continuous (pgdRisk P X x β ξ ξ_query) := by
  have heq : pgdRisk P X x β ξ ξ_query = fun W ↦
      pgdQuadObj P X x β ξ W + pgdLinTerm P X x β ξ ξ_query W +
        pgdConstTerm P x β ξ_query :=
    funext (pgdRisk_eq_pgdQuadObj_add_lin_const h_int h_noise)
  rw [heq]
  have hq : Continuous (pgdQuadObj P X x β ξ) := by
    have heq' : pgdQuadObj P X x β ξ = _ :=
      funext (pgdQuadObj_eq_poly (ξ_query := ξ_query) h_int h_noise)
    rw [heq']
    refine continuous_finsetSum _ fun p _ ↦ continuous_finsetSum _ fun q _ ↦ ?_
    exact ((continuous_entry p.1 p.2).mul (continuous_entry q.1 q.2)).mul continuous_const
  have hl : Continuous (pgdLinTerm P X x β ξ ξ_query) := by
    have heq' : pgdLinTerm P X x β ξ ξ_query = _ := funext (pgdLinTerm_eq_sum h_int h_noise)
    rw [heq']
    exact continuous_finsetSum _ fun p _ ↦ (continuous_entry p.1 p.2).mul continuous_const
  exact (hq.add hl).add continuous_const

/-- Existence and uniqueness of the global minimizer of `pgdRisk` when `pgdRisk` is `m`-strongly
convex with `0 < m`. -/
theorem existsUnique_isMinOn_pgdRisk_of_strongConvexOn {P : Measure Ω}
    {X : Ω → Matrix (Fin n) (Fin d) ℝ} {x β : Ω → Fin d → ℝ}
    {ξ : Ω → Fin n → ℝ} {ξ_query : Ω → ℝ}
    (h_int : HasDataMoments P X x β)
    (h_noise : HasIndependentZeroOddNoise P X x β ξ ξ_query)
    {m : ℝ} (hm : 0 < m)
    (hsc : StrongConvexOn (Set.univ : Set (Matrix (Fin d) (Fin d) ℝ)) m
      (pgdRisk P X x β ξ ξ_query)) :
    ∃! W_opt : Matrix (Fin d) (Fin d) ℝ,
      IsMinOn (pgdRisk P X x β ξ ξ_query) Set.univ W_opt := by
  have hquad_sc := (pgdRisk_strongConvexOn_iff h_int h_noise m).mp hsc
  have hlow := (strongConvexOn_pgdQuadObj_iff h_int h_noise m).mp hquad_sc
  let C : ℝ := ∑ p : Fin d × Fin d,
    |pgdLinTerm P X x β ξ ξ_query (Matrix.single p.1 p.2 (1 : ℝ))|
  have hlin_bound (W : Matrix (Fin d) (Fin d) ℝ) :
      |pgdLinTerm P X x β ξ ξ_query W| ≤ C * ‖W‖ := by
    rw [pgdLinTerm_eq_sum h_int h_noise W]
    calc |∑ p : Fin d × Fin d, W p.1 p.2 *
          pgdLinTerm P X x β ξ ξ_query (Matrix.single p.1 p.2 (1 : ℝ))|
      _ ≤ ∑ p : Fin d × Fin d, |W p.1 p.2 *
          pgdLinTerm P X x β ξ ξ_query (Matrix.single p.1 p.2 (1 : ℝ))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ p : Fin d × Fin d, ‖W‖ *
          |pgdLinTerm P X x β ξ ξ_query (Matrix.single p.1 p.2 (1 : ℝ))| := by
          refine Finset.sum_le_sum fun p _ ↦ ?_
          rw [abs_mul]
          refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
          simpa [Real.norm_eq_abs] using Matrix.norm_apply_le_frobenius_norm W p.1 p.2
      _ = C * ‖W‖ := by rw [← Finset.mul_sum]; ring
  let R : ℝ := (2 * C + 2) / m
  have hC : 0 ≤ C := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hR_pos : 0 < R := by dsimp [R]; positivity
  have hcoerc (W : Matrix (Fin d) (Fin d) ℝ) (hW : R < ‖W‖) :
      pgdRisk P X x β ξ ξ_query 0 < pgdRisk P X x β ξ ξ_query W := by
    have h0 : pgdRisk P X x β ξ ξ_query 0 = pgdConstTerm P x β ξ_query := by
      rw [pgdRisk_eq_pgdQuadObj_add_lin_const h_int h_noise]
      simp [pgdQuadObj_def, pgdLinTerm_def]
    have h_abs := abs_le.mp (hlin_bound W)
    have h_quad := hlow W
    have hW_pos : 0 < ‖W‖ := hR_pos.trans hW
    have hmW : (m / 2) * ‖W‖ - C > 0 := by
      have h1 : m * R = 2 * C + 2 := by dsimp [R]; field_simp [hm.ne']
      have h2 : m * R < m * ‖W‖ := mul_lt_mul_of_pos_left hW hm
      linarith
    have h_diff : 0 < (m / 2) * ‖W‖ ^ 2 - C * ‖W‖ := by
      have : (m / 2) * ‖W‖ ^ 2 - C * ‖W‖ = ‖W‖ * ((m / 2) * ‖W‖ - C) := by ring
      rw [this]
      exact mul_pos hW_pos hmW
    rw [h0, pgdRisk_eq_pgdQuadObj_add_lin_const h_int h_noise W]
    linarith
  have hcomp : IsCompact (Metric.closedBall (0 : Matrix (Fin d) (Fin d) ℝ) R) :=
    isCompact_closedBall 0 R
  have hne : (Metric.closedBall (0 : Matrix (Fin d) (Fin d) ℝ) R).Nonempty :=
    ⟨0, Metric.mem_closedBall_self hR_pos.le⟩
  obtain ⟨W_opt, _, hmin⟩ := hcomp.exists_isMinOn hne
    (continuous_pgdRisk h_int h_noise).continuousOn
  have hmin_univ : IsMinOn (pgdRisk P X x β ξ ξ_query) Set.univ W_opt := by
    intro W _
    by_cases hW : W ∈ Metric.closedBall (0 : Matrix (Fin d) (Fin d) ℝ) R
    · exact hmin hW
    · rw [Metric.mem_closedBall, dist_zero_right, not_le] at hW
      exact (hmin (Metric.mem_closedBall_self hR_pos.le)).trans (hcoerc W hW).le
  refine ⟨W_opt, hmin_univ, fun W' hW' ↦ ?_⟩
  by_contra hne_W
  have hsc_strict := hsc.strictConvexOn hm
  have hlt := hsc_strict.2 (Set.mem_univ W') (Set.mem_univ W_opt) hne_W
    (by norm_num) (by norm_num) (by norm_num : (1 / 2 : ℝ) + (1 / 2 : ℝ) = 1)
  have heq_val : pgdRisk P X x β ξ ξ_query W' = pgdRisk P X x β ξ ξ_query W_opt :=
    le_antisymm (hW' (Set.mem_univ W_opt)) (hmin_univ (Set.mem_univ W'))
  have hmid_ge : pgdRisk P X x β ξ ξ_query W_opt ≤
      pgdRisk P X x β ξ ξ_query ((1 / 2 : ℝ) • W' + (1 / 2 : ℝ) • W_opt) :=
    hmin_univ (Set.mem_univ _)
  simp only [smul_eq_mul, heq_val] at hlt
  linarith

/-- Under `HasZeroOddDataMoments`, `HasIndependentZeroOddNoise`, and `0 < m` strong convexity of
`pgdRisk`, there exists a unique global minimizer `W_opt` of `pgdRisk` realizing
`optPgdRisk = optAttRisk`, any minimizer `(Wk, Wq, Wv, v)` of `attRisk` has
`attEffectiveWeight Wk Wq Wv v = W_opt` and agrees `P`-almost everywhere with `pgdPred W_opt`, and
the canonical embedding `(attWkOfPgd, attWqOfPgd W_opt, attWvOfPgd, attHeadOfPgd)` realizes
`optAttRisk` identically. -/
theorem optAttPred_ae_eq_optPgdPred {P : Measure Ω}
    {X : Ω → Matrix (Fin n) (Fin d) ℝ} {x β : Ω → Fin d → ℝ}
    {ξ : Ω → Fin n → ℝ} {ξ_query : Ω → ℝ}
    (h_data : HasZeroOddDataMoments P X x β)
    (h_noise : HasIndependentZeroOddNoise P X x β ξ ξ_query)
    {m : ℝ} (hm : 0 < m)
    (hsc : StrongConvexOn (Set.univ : Set (Matrix (Fin d) (Fin d) ℝ)) m
      (pgdRisk P X x β ξ ξ_query)) :
    ∃! W_opt : Matrix (Fin d) (Fin d) ℝ,
      pgdRisk P X x β ξ ξ_query W_opt = optPgdRisk P X x β ξ ξ_query ∧
      attRisk P X x β ξ ξ_query (attWkOfPgd (d := d)) (attWqOfPgd W_opt)
        (attWvOfPgd (d := d)) (attHeadOfPgd (d := d)) = optAttRisk P X x β ξ ξ_query ∧
      ∀ (Wk Wq Wv : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) (v : Fin (d + 1) → ℝ),
        attRisk P X x β ξ ξ_query Wk Wq Wv v = optAttRisk P X x β ξ ξ_query →
        attEffectiveWeight Wk Wq Wv v = W_opt ∧
        (fun ω ↦ attPred Wk Wq Wv v (X ω) (linearDemoLabels (X ω) (β ω) (ξ ω)) (x ω)) =ᵐ[P]
          (fun ω ↦ pgdPred W_opt (X ω) (linearDemoLabels (X ω) (β ω) (ξ ω)) (x ω)) := by
  obtain ⟨W_opt, hmin, huniq⟩ :=
    existsUnique_isMinOn_pgdRisk_of_strongConvexOn h_data.1 h_noise hm hsc
  have hopt_pgd : pgdRisk P X x β ξ ξ_query W_opt = optPgdRisk P X x β ξ ξ_query := by
    refine le_antisymm ?_ (optPgdRisk_le ..)
    rw [optPgdRisk_def]
    exact le_csInf (Set.range_nonempty _) fun _ ⟨W, hW⟩ ↦ hW ▸ hmin (Set.mem_univ W)
  have heq_opt := optAttRisk_eq_optPgdRisk h_data h_noise
  refine ⟨W_opt, ⟨hopt_pgd, ?_, ?_⟩, fun W' hW' ↦ huniq W' fun W _ ↦ ?_⟩
  · rw [attRisk_ofPgd, hopt_pgd, heq_opt]
  · intro Wk Wq Wv v h_att_opt
    rw [heq_opt] at h_att_opt
    obtain ⟨h_eff_opt, h_res_zero⟩ :=
      attResidual_ae_eq_zero_of_attRisk_eq_opt h_data h_noise h_att_opt
    have h_eff_min : IsMinOn (pgdRisk P X x β ξ ξ_query) Set.univ
        (attEffectiveWeight Wk Wq Wv v) := fun W _ ↦ by
      rw [h_eff_opt]
      exact optPgdRisk_le P X x β ξ ξ_query W
    have heff : attEffectiveWeight Wk Wq Wv v = W_opt := huniq _ h_eff_min
    refine ⟨heff, h_res_zero.mono fun ω hω ↦ ?_⟩
    change attPred Wk Wq Wv v (X ω) (linearDemoLabels (X ω) (β ω) (ξ ω)) (x ω) =
      pgdPred W_opt (X ω) (linearDemoLabels (X ω) (β ω) (ξ ω)) (x ω)
    rw [attPred_eq_pgdPred_add_attResidual, heff]
    rw [show attResidual Wk Wq Wv v (X ω) (linearDemoLabels (X ω) (β ω) (ξ ω)) (x ω) = 0
      from hω, add_zero]
  · rw [hW'.1]
    exact optPgdRisk_le P X x β ξ ξ_query W

end StrongConvexityLemma1

end Papers.arxiv_2407_10005
