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

public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.Probability.Independence.Conditional
public import Mathlib.Probability.Independence.Integration
public import TauCeti.Probability.Distributions.Gaussian.MixedMoments
public import TauCeti.Probability.Distributions.Gaussian.OddMoments
public import Papers.arxiv_2407_10005.Setup

import TauCeti.MeasureTheory.Constructions.Pi

/-!
# Population Risk Objectives and Data/Noise Moment Assumptions

Defines the squared-error population risks and optimal risks for one-step PGD, one-step WPGD,
single-layer linear attention, and single-layer H3 SSM, and formalizes Assumptions 1 and 2
together with demonstration exchangeability and Gaussian transfer lemmas.

## Main declarations

- `Papers.arxiv_2407_10005.pgdRisk`, `Papers.arxiv_2407_10005.wpgdRisk`,
  `Papers.arxiv_2407_10005.attRisk`, `Papers.arxiv_2407_10005.ssmRisk`,
  `Papers.arxiv_2407_10005.optPgdRisk`, `Papers.arxiv_2407_10005.optWpgdRisk`,
  `Papers.arxiv_2407_10005.optAttRisk`, `Papers.arxiv_2407_10005.optSsmRisk`:
  population squared-error risks and their infima.
- `Papers.arxiv_2407_10005.DataCoordIdx`, `Papers.arxiv_2407_10005.dataCoord`,
  `Papers.arxiv_2407_10005.noiseCoord`: coordinate lookups for $(X, x, \beta)$ and
  $(\xi, \xi_{\mathrm{query}})$.
- `Papers.arxiv_2407_10005.HasDataMoments`,
  `Papers.arxiv_2407_10005.HasZeroOddDataMoments`,
  `Papers.arxiv_2407_10005.hasZeroOddDataMoments_iff_multiIndex`,
  `Papers.arxiv_2407_10005.HasIndependentZeroOddNoise`,
  `Papers.arxiv_2407_10005.HasExchangeableDemos`,
  `Papers.arxiv_2407_10005.hasExchangeableDemos_of_perm_map_eq`,
  `Papers.arxiv_2407_10005.demoPair`,
  `Papers.arxiv_2407_10005.hasExchangeableDemos_of_condIndep`,
  `Papers.arxiv_2407_10005.hasExchangeableDemos_of_condIndep_indepQuery`,
  `Papers.arxiv_2407_10005.hasExchangeableDemos_of_condIndepFun`,
  `Papers.arxiv_2407_10005.hasExchangeableDemos_of_condIndepFun_indepQuery`:
  Assumptions 1 and 2 and demonstration exchangeability (from permutation symmetry or conditional
  i.i.d. demonstrations given `(x, β)`).
- `Papers.arxiv_2407_10005.hasZeroOddDataMoments_of_hasLaw_multivariateGaussian`,
  `Papers.arxiv_2407_10005.hasZeroOddNoiseMoments_of_hasLaw_pi`, and
  `Papers.arxiv_2407_10005.integrable_and_integral_noiseCoord_prod_mul_dataCoord_prod`:
  centered Gaussian verification of Assumptions 1 and 2 and noise-data moment factorization.

## Source correspondence

- `sec/setup.tex`:
  Eq. (5), Eq. (6),
  Proposition 1 (conditional i.i.d. demonstration hypothesis).
- `app/simplified.tex`:
  Eq. (16), Eq. (23).

## Formalization Notes

None.
-/

public section

open MeasureTheory ProbabilityTheory Matrix
open scoped Matrix NNReal ProbabilityTheory

namespace Papers.arxiv_2407_10005

/-! ### 1. Population risks and optimal risks -/

section Risks

variable {Ω : Type*} [MeasurableSpace Ω] {n d : ℕ}

/-- Population squared-error risk $\mathcal{L}_{\mathrm{gd}}(W) =
\mathbb{E}[(y - g_{\mathrm{gd}}(Z))^2]$ of the 1-step PGD predictor. -/
@[expose] noncomputable def pgdRisk (P : Measure Ω) (X : Ω → Matrix (Fin n) (Fin d) ℝ)
    (x β : Ω → Fin d → ℝ) (ξ : Ω → Fin n → ℝ) (ξ_query : Ω → ℝ)
    (W : Matrix (Fin d) (Fin d) ℝ) : ℝ :=
  ∫ ω, (linearQueryLabel (x ω) (β ω) (ξ_query ω) -
    pgdPred W (X ω) (linearDemoLabels (X ω) (β ω) (ξ ω)) (x ω)) ^ 2 ∂P

theorem pgdRisk_def (P : Measure Ω) (X : Ω → Matrix (Fin n) (Fin d) ℝ) (x β : Ω → Fin d → ℝ)
    (ξ : Ω → Fin n → ℝ) (ξ_query : Ω → ℝ) (W : Matrix (Fin d) (Fin d) ℝ) :
    pgdRisk P X x β ξ ξ_query W =
      ∫ ω, (linearQueryLabel (x ω) (β ω) (ξ_query ω) -
        pgdPred W (X ω) (linearDemoLabels (X ω) (β ω) (ξ ω)) (x ω)) ^ 2 ∂P := by rfl

theorem pgdRisk_nonneg (P : Measure Ω) (X : Ω → Matrix (Fin n) (Fin d) ℝ) (x β : Ω → Fin d → ℝ)
    (ξ : Ω → Fin n → ℝ) (ξ_query : Ω → ℝ) (W : Matrix (Fin d) (Fin d) ℝ) :
    0 ≤ pgdRisk P X x β ξ ξ_query W := integral_nonneg fun _ ↦ sq_nonneg _

/-- Population squared-error risk $\mathcal{L}_{\mathrm{wpgd}}(W, \omega) =
\mathbb{E}[(y - g_{\mathrm{wpgd}}(Z))^2]$ of the 1-step WPGD predictor. -/
@[expose] noncomputable def wpgdRisk (P : Measure Ω) (X : Ω → Matrix (Fin n) (Fin d) ℝ)
    (x β : Ω → Fin d → ℝ) (ξ : Ω → Fin n → ℝ) (ξ_query : Ω → ℝ)
    (W : Matrix (Fin d) (Fin d) ℝ) (ω_w : Fin n → ℝ) : ℝ :=
  ∫ ω, (linearQueryLabel (x ω) (β ω) (ξ_query ω) -
    wpgdPred W ω_w (X ω) (linearDemoLabels (X ω) (β ω) (ξ ω)) (x ω)) ^ 2 ∂P

theorem wpgdRisk_def (P : Measure Ω) (X : Ω → Matrix (Fin n) (Fin d) ℝ) (x β : Ω → Fin d → ℝ)
    (ξ : Ω → Fin n → ℝ) (ξ_query : Ω → ℝ) (W : Matrix (Fin d) (Fin d) ℝ) (ω_w : Fin n → ℝ) :
    wpgdRisk P X x β ξ ξ_query W ω_w =
      ∫ ω, (linearQueryLabel (x ω) (β ω) (ξ_query ω) -
        wpgdPred W ω_w (X ω) (linearDemoLabels (X ω) (β ω) (ξ ω)) (x ω)) ^ 2 ∂P := by rfl

theorem wpgdRisk_nonneg (P : Measure Ω) (X : Ω → Matrix (Fin n) (Fin d) ℝ) (x β : Ω → Fin d → ℝ)
    (ξ : Ω → Fin n → ℝ) (ξ_query : Ω → ℝ) (W : Matrix (Fin d) (Fin d) ℝ) (ω_w : Fin n → ℝ) :
    0 ≤ wpgdRisk P X x β ξ ξ_query W ω_w := integral_nonneg fun _ ↦ sq_nonneg _

@[simp, grind =]
theorem wpgdRisk_ones (P : Measure Ω) (X : Ω → Matrix (Fin n) (Fin d) ℝ) (x β : Ω → Fin d → ℝ)
    (ξ : Ω → Fin n → ℝ) (ξ_query : Ω → ℝ) (W : Matrix (Fin d) (Fin d) ℝ) :
    wpgdRisk P X x β ξ ξ_query W (fun _ ↦ 1) = pgdRisk P X x β ξ ξ_query W := by
  simp only [wpgdRisk_def, pgdRisk_def, wpgdPred_ones]

theorem wpgdRisk_const (P : Measure Ω) (X : Ω → Matrix (Fin n) (Fin d) ℝ) (x β : Ω → Fin d → ℝ)
    (ξ : Ω → Fin n → ℝ) (ξ_query : Ω → ℝ) (W : Matrix (Fin d) (Fin d) ℝ) (c : ℝ) :
    wpgdRisk P X x β ξ ξ_query W (fun _ ↦ c) = pgdRisk P X x β ξ ξ_query (c • W) := by
  simp only [wpgdRisk_def, pgdRisk_def, wpgdPred_const]

/-- Population squared-error risk $\mathcal{L}_{\mathrm{att}}(W_K, W_Q, W_V, v) =
\mathbb{E}[(y - g_{\mathrm{att}}(Z))^2]$ of the 1-layer linear attention predictor. -/
noncomputable def attRisk (P : Measure Ω) (X : Ω → Matrix (Fin n) (Fin d) ℝ)
    (x β : Ω → Fin d → ℝ) (ξ : Ω → Fin n → ℝ) (ξ_query : Ω → ℝ)
    (Wk Wq Wv : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) (v : Fin (d + 1) → ℝ) : ℝ :=
  ∫ ω, (linearQueryLabel (x ω) (β ω) (ξ_query ω) -
    attPred Wk Wq Wv v (X ω) (linearDemoLabels (X ω) (β ω) (ξ ω)) (x ω)) ^ 2 ∂P

theorem attRisk_def (P : Measure Ω) (X : Ω → Matrix (Fin n) (Fin d) ℝ) (x β : Ω → Fin d → ℝ)
    (ξ : Ω → Fin n → ℝ) (ξ_query : Ω → ℝ)
    (Wk Wq Wv : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) (v : Fin (d + 1) → ℝ) :
    attRisk P X x β ξ ξ_query Wk Wq Wv v =
      ∫ ω, (linearQueryLabel (x ω) (β ω) (ξ_query ω) -
        attPred Wk Wq Wv v (X ω) (linearDemoLabels (X ω) (β ω) (ξ ω)) (x ω)) ^ 2 ∂P := by rfl

theorem attRisk_nonneg (P : Measure Ω) (X : Ω → Matrix (Fin n) (Fin d) ℝ) (x β : Ω → Fin d → ℝ)
    (ξ : Ω → Fin n → ℝ) (ξ_query : Ω → ℝ)
    (Wk Wq Wv : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) (v : Fin (d + 1) → ℝ) :
    0 ≤ attRisk P X x β ξ ξ_query Wk Wq Wv v := integral_nonneg fun _ ↦ sq_nonneg _

@[simp, grind =]
theorem attRisk_ofPgd (P : Measure Ω) (X : Ω → Matrix (Fin n) (Fin d) ℝ) (x β : Ω → Fin d → ℝ)
    (ξ : Ω → Fin n → ℝ) (ξ_query : Ω → ℝ) (W : Matrix (Fin d) (Fin d) ℝ) :
    attRisk P X x β ξ ξ_query (attWkOfPgd (d := d)) (attWqOfPgd W)
      (attWvOfPgd (d := d)) (attHeadOfPgd (d := d)) = pgdRisk P X x β ξ ξ_query W := by
  simp only [attRisk_def, pgdRisk_def, attPred_ofPgd]

/-- Population squared-error risk $\mathcal{L}_{\mathrm{ssm}}(W_K, W_Q, W_V, v, f) =
\mathbb{E}[(y - g_{\mathrm{ssm}}(Z))^2]$ of the 1-layer H3 SSM predictor. -/
noncomputable def ssmRisk (P : Measure Ω) (X : Ω → Matrix (Fin n) (Fin d) ℝ)
    (x β : Ω → Fin d → ℝ) (ξ : Ω → Fin n → ℝ) (ξ_query : Ω → ℝ)
    (Wk Wq Wv : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) (v : Fin (d + 1) → ℝ)
    (f : Fin (n + 1) → ℝ) : ℝ :=
  ∫ ω, (linearQueryLabel (x ω) (β ω) (ξ_query ω) -
    ssmPred Wk Wq Wv v f (X ω) (linearDemoLabels (X ω) (β ω) (ξ ω)) (x ω)) ^ 2 ∂P

theorem ssmRisk_def (P : Measure Ω) (X : Ω → Matrix (Fin n) (Fin d) ℝ) (x β : Ω → Fin d → ℝ)
    (ξ : Ω → Fin n → ℝ) (ξ_query : Ω → ℝ)
    (Wk Wq Wv : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) (v : Fin (d + 1) → ℝ)
    (f : Fin (n + 1) → ℝ) :
    ssmRisk P X x β ξ ξ_query Wk Wq Wv v f =
      ∫ ω, (linearQueryLabel (x ω) (β ω) (ξ_query ω) -
        ssmPred Wk Wq Wv v f (X ω) (linearDemoLabels (X ω) (β ω) (ξ ω)) (x ω)) ^ 2 ∂P := by rfl

theorem ssmRisk_nonneg (P : Measure Ω) (X : Ω → Matrix (Fin n) (Fin d) ℝ) (x β : Ω → Fin d → ℝ)
    (ξ : Ω → Fin n → ℝ) (ξ_query : Ω → ℝ)
    (Wk Wq Wv : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) (v : Fin (d + 1) → ℝ)
    (f : Fin (n + 1) → ℝ) :
    0 ≤ ssmRisk P X x β ξ ξ_query Wk Wq Wv v f := integral_nonneg fun _ ↦ sq_nonneg _

@[simp, grind =]
theorem ssmRisk_ofWpgd (P : Measure Ω) (X : Ω → Matrix (Fin n) (Fin d) ℝ) (x β : Ω → Fin d → ℝ)
    (ξ : Ω → Fin n → ℝ) (ξ_query : Ω → ℝ) (W : Matrix (Fin d) (Fin d) ℝ) (ω_w : Fin n → ℝ) :
    ssmRisk P X x β ξ ξ_query (ssmWkOfWpgd W) (ssmWqOfWpgd (d := d))
      (ssmWvOfWpgd (d := d)) (ssmHeadOfWpgd (d := d)) (ssmFilterOfWpgd ω_w) =
      wpgdRisk P X x β ξ ξ_query W ω_w := by
  simp only [ssmRisk_def, wpgdRisk_def, ssmPred_ofWpgd]

@[simp, grind =]
theorem ssmRisk_ofPgd_allOnesFilter (P : Measure Ω) (X : Ω → Matrix (Fin n) (Fin d) ℝ)
    (x β : Ω → Fin d → ℝ) (ξ : Ω → Fin n → ℝ) (ξ_query : Ω → ℝ) (W : Matrix (Fin d) (Fin d) ℝ) :
    ssmRisk P X x β ξ ξ_query (ssmWkOfWpgd W) (ssmWqOfWpgd (d := d))
      (ssmWvOfWpgd (d := d)) (ssmHeadOfWpgd (d := d)) (fun _ ↦ 1) =
      pgdRisk P X x β ξ ξ_query W := by
  simp only [ssmRisk_def, pgdRisk_def, ssmPred_ofPgd_allOnesFilter]

/-- Optimal 1-step PGD population risk $\mathcal{L}_{\mathrm{gd}}^\star =
\inf_{W} \mathcal{L}_{\mathrm{gd}}(W)$. -/
noncomputable def optPgdRisk (P : Measure Ω) (X : Ω → Matrix (Fin n) (Fin d) ℝ)
    (x β : Ω → Fin d → ℝ) (ξ : Ω → Fin n → ℝ) (ξ_query : Ω → ℝ) : ℝ :=
  sInf (Set.range (pgdRisk P X x β ξ ξ_query))

theorem optPgdRisk_def (P : Measure Ω) (X : Ω → Matrix (Fin n) (Fin d) ℝ) (x β : Ω → Fin d → ℝ)
    (ξ : Ω → Fin n → ℝ) (ξ_query : Ω → ℝ) :
    optPgdRisk P X x β ξ ξ_query = sInf (Set.range (pgdRisk P X x β ξ ξ_query)) := by rfl

theorem optPgdRisk_le (P : Measure Ω) (X : Ω → Matrix (Fin n) (Fin d) ℝ) (x β : Ω → Fin d → ℝ)
    (ξ : Ω → Fin n → ℝ) (ξ_query : Ω → ℝ) (W : Matrix (Fin d) (Fin d) ℝ) :
    optPgdRisk P X x β ξ ξ_query ≤ pgdRisk P X x β ξ ξ_query W :=
  csInf_le ⟨0, fun _ ⟨W', hW'⟩ ↦ hW' ▸ pgdRisk_nonneg P X x β ξ ξ_query W'⟩ ⟨W, rfl⟩

/-- Optimal 1-step WPGD population risk $\mathcal{L}_{\mathrm{wpgd}}^\star =
\inf_{W, \omega} \mathcal{L}_{\mathrm{wpgd}}(W, \omega)$. -/
noncomputable def optWpgdRisk (P : Measure Ω) (X : Ω → Matrix (Fin n) (Fin d) ℝ)
    (x β : Ω → Fin d → ℝ) (ξ : Ω → Fin n → ℝ) (ξ_query : Ω → ℝ) : ℝ :=
  sInf {r | ∃ W ω_w, wpgdRisk P X x β ξ ξ_query W ω_w = r}

theorem optWpgdRisk_def (P : Measure Ω) (X : Ω → Matrix (Fin n) (Fin d) ℝ) (x β : Ω → Fin d → ℝ)
    (ξ : Ω → Fin n → ℝ) (ξ_query : Ω → ℝ) :
    optWpgdRisk P X x β ξ ξ_query = sInf {r | ∃ W ω_w, wpgdRisk P X x β ξ ξ_query W ω_w = r} := by
  rfl

theorem optWpgdRisk_le (P : Measure Ω) (X : Ω → Matrix (Fin n) (Fin d) ℝ) (x β : Ω → Fin d → ℝ)
    (ξ : Ω → Fin n → ℝ) (ξ_query : Ω → ℝ) (W : Matrix (Fin d) (Fin d) ℝ) (ω_w : Fin n → ℝ) :
    optWpgdRisk P X x β ξ ξ_query ≤ wpgdRisk P X x β ξ ξ_query W ω_w :=
  csInf_le ⟨0, fun _ ⟨W', ω', h⟩ ↦ h ▸ wpgdRisk_nonneg P X x β ξ ξ_query W' ω'⟩ ⟨W, ω_w, rfl⟩

/-- Optimal 1-layer linear attention population risk $\mathcal{L}_{\mathrm{att}}^\star =
\inf_{W_K, W_Q, W_V, v} \mathcal{L}_{\mathrm{att}}(W_K, W_Q, W_V, v)$. -/
noncomputable def optAttRisk (P : Measure Ω) (X : Ω → Matrix (Fin n) (Fin d) ℝ)
    (x β : Ω → Fin d → ℝ) (ξ : Ω → Fin n → ℝ) (ξ_query : Ω → ℝ) : ℝ :=
  sInf {r | ∃ Wk Wq Wv v, attRisk P X x β ξ ξ_query Wk Wq Wv v = r}

theorem optAttRisk_def (P : Measure Ω) (X : Ω → Matrix (Fin n) (Fin d) ℝ) (x β : Ω → Fin d → ℝ)
    (ξ : Ω → Fin n → ℝ) (ξ_query : Ω → ℝ) :
    optAttRisk P X x β ξ ξ_query =
      sInf {r | ∃ Wk Wq Wv v, attRisk P X x β ξ ξ_query Wk Wq Wv v = r} := by rfl

theorem optAttRisk_le (P : Measure Ω) (X : Ω → Matrix (Fin n) (Fin d) ℝ) (x β : Ω → Fin d → ℝ)
    (ξ : Ω → Fin n → ℝ) (ξ_query : Ω → ℝ)
    (Wk Wq Wv : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) (v : Fin (d + 1) → ℝ) :
    optAttRisk P X x β ξ ξ_query ≤ attRisk P X x β ξ ξ_query Wk Wq Wv v :=
  csInf_le ⟨0, fun _ ⟨Wk', Wq', Wv', v', h⟩ ↦
    h ▸ attRisk_nonneg P X x β ξ ξ_query Wk' Wq' Wv' v'⟩ ⟨Wk, Wq, Wv, v, rfl⟩

/-- Optimal 1-layer H3 SSM population risk $\mathcal{L}_{\mathrm{ssm}}^\star =
\inf_{W_K, W_Q, W_V, v, f} \mathcal{L}_{\mathrm{ssm}}(W_K, W_Q, W_V, v, f)$. -/
noncomputable def optSsmRisk (P : Measure Ω) (X : Ω → Matrix (Fin n) (Fin d) ℝ)
    (x β : Ω → Fin d → ℝ) (ξ : Ω → Fin n → ℝ) (ξ_query : Ω → ℝ) : ℝ :=
  sInf {r | ∃ Wk Wq Wv v f, ssmRisk P X x β ξ ξ_query Wk Wq Wv v f = r}

theorem optSsmRisk_def (P : Measure Ω) (X : Ω → Matrix (Fin n) (Fin d) ℝ) (x β : Ω → Fin d → ℝ)
    (ξ : Ω → Fin n → ℝ) (ξ_query : Ω → ℝ) :
    optSsmRisk P X x β ξ ξ_query =
      sInf {r | ∃ Wk Wq Wv v f, ssmRisk P X x β ξ ξ_query Wk Wq Wv v f = r} := by rfl

theorem optSsmRisk_le (P : Measure Ω) (X : Ω → Matrix (Fin n) (Fin d) ℝ) (x β : Ω → Fin d → ℝ)
    (ξ : Ω → Fin n → ℝ) (ξ_query : Ω → ℝ)
    (Wk Wq Wv : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) (v : Fin (d + 1) → ℝ)
    (f : Fin (n + 1) → ℝ) :
    optSsmRisk P X x β ξ ξ_query ≤ ssmRisk P X x β ξ ξ_query Wk Wq Wv v f :=
  csInf_le ⟨0, fun _ ⟨Wk', Wq', Wv', v', f', h⟩ ↦
    h ▸ ssmRisk_nonneg P X x β ξ ξ_query Wk' Wq' Wv' v' f'⟩ ⟨Wk, Wq, Wv, v, f, rfl⟩

/-! ### 2. Coordinate lookups, Assumptions 1 and 2, and demonstration exchangeability -/

/-- Index type `(Fin n × Fin d) ⊕ Fin d ⊕ Fin d` for all scalar entries of $(X, x, \beta)$. -/
abbrev DataCoordIdx (n d : ℕ) : Type := (Fin n × Fin d) ⊕ Fin d ⊕ Fin d

/-- Coordinate lookup returning the scalar entry of $(X, x, \beta)$ indexed by
`u : DataCoordIdx n d`. -/
@[expose] def dataCoord (X : Matrix (Fin n) (Fin d) ℝ) (x β : Fin d → ℝ) : DataCoordIdx n d → ℝ
  | Sum.inl (i, k) => X i k
  | Sum.inr (Sum.inl k) => x k
  | Sum.inr (Sum.inr k) => β k

@[simp, grind =]
theorem dataCoord_inl (X : Matrix (Fin n) (Fin d) ℝ) (x β : Fin d → ℝ) (i : Fin n) (k : Fin d) :
    dataCoord X x β (Sum.inl (i, k)) = X i k := by rfl

@[simp, grind =]
theorem dataCoord_inr_inl (X : Matrix (Fin n) (Fin d) ℝ) (x β : Fin d → ℝ) (k : Fin d) :
    dataCoord X x β (Sum.inr (Sum.inl k)) = x k := by rfl

@[simp, grind =]
theorem dataCoord_inr_inr (X : Matrix (Fin n) (Fin d) ℝ) (x β : Fin d → ℝ) (k : Fin d) :
    dataCoord X x β (Sum.inr (Sum.inr k)) = β k := by rfl

/-- Coordinate lookup for the $(n + 1)$ label-noise variables $(\xi_1, \dots, \xi_n, \xi_{n+1})$.
-/
@[expose] def noiseCoord (ξ : Fin n → ℝ) (ξ_query : ℝ) : Fin (n + 1) → ℝ := Fin.snoc ξ ξ_query

theorem noiseCoord_def (ξ : Fin n → ℝ) (ξ_query : ℝ) :
    noiseCoord ξ ξ_query = Fin.snoc ξ ξ_query := by rfl

@[simp, grind =]
theorem noiseCoord_castSucc (ξ : Fin n → ℝ) (ξ_query : ℝ) (i : Fin n) :
    noiseCoord ξ ξ_query i.castSucc = ξ i := by simp [noiseCoord]

@[simp, grind =]
theorem noiseCoord_last (ξ : Fin n → ℝ) (ξ_query : ℝ) :
    noiseCoord ξ ξ_query (Fin.last n) = ξ_query := by simp [noiseCoord]

/-- Finite polynomial-moment integrability condition for all entries of $(X, x, \beta)$. -/
@[expose] def HasDataMoments (P : Measure Ω) (X : Ω → Matrix (Fin n) (Fin d) ℝ)
    (x β : Ω → Fin d → ℝ) : Prop :=
  ∀ (k : ℕ) (idx : Fin k → DataCoordIdx n d),
    Integrable (fun ω ↦ ∏ r : Fin k, dataCoord (X ω) (x ω) (β ω) (idx r)) P

theorem hasDataMoments_def (P : Measure Ω) (X : Ω → Matrix (Fin n) (Fin d) ℝ)
    (x β : Ω → Fin d → ℝ) :
    HasDataMoments P X x β ↔
      ∀ (k : ℕ) (idx : Fin k → DataCoordIdx n d),
        Integrable (fun ω ↦ ∏ r : Fin k, dataCoord (X ω) (x ω) (β ω) (idx r)) P := Iff.rfl

/-- Vanishing odd-order cross-moments condition on the entries of $(X, x, \beta)$: all finite
monomial products of entries of $(X, x, \beta)$ are $P$-integrable, and every monomial product of
odd total degree has expectation zero. -/
@[expose] def HasZeroOddDataMoments (P : Measure Ω) (X : Ω → Matrix (Fin n) (Fin d) ℝ)
    (x β : Ω → Fin d → ℝ) : Prop :=
  HasDataMoments P X x β ∧
  (∀ (k : ℕ) (idx : Fin k → DataCoordIdx n d), Odd k →
    ∫ ω, (∏ r : Fin k, dataCoord (X ω) (x ω) (β ω) (idx r)) ∂P = 0)

theorem hasZeroOddDataMoments_def (P : Measure Ω) (X : Ω → Matrix (Fin n) (Fin d) ℝ)
    (x β : Ω → Fin d → ℝ) :
    HasZeroOddDataMoments P X x β ↔
      HasDataMoments P X x β ∧
      (∀ (k : ℕ) (idx : Fin k → DataCoordIdx n d), Odd k →
        ∫ ω, (∏ r : Fin k, dataCoord (X ω) (x ω) (β ω) (idx r)) ∂P = 0) := Iff.rfl

private lemma exists_fin_prod_eq_finset_prod_pow {α : Type*} (s : Finset α) (m : α → ℕ) :
    ∃ idx : Fin (∑ u ∈ s, m u) → α,
      ∀ f : α → ℝ, (∏ u ∈ s, (f u) ^ (m u)) = ∏ r : Fin (∑ u ∈ s, m u), f (idx r) := by
  classical
  refine Finset.induction_on s ?_ ?_
  · have h0 : ∑ u ∈ (∅ : Finset α), m u = 0 := Finset.sum_empty
    refine ⟨Fin.elim0 ∘ Fin.cast h0, fun f ↦ ?_⟩
    rw [Finset.prod_empty]; symm; exact Finset.prod_eq_one fun r _ ↦ Fin.elim0 (Fin.cast h0 r)
  · intro a s ha ⟨idx_s, hidx_s⟩
    have hsum : ∑ u ∈ insert a s, m u = m a + ∑ u ∈ s, m u := Finset.sum_insert ha
    let idx_add : Fin (m a + ∑ u ∈ s, m u) → α := Fin.append (fun _ : Fin (m a) ↦ a) idx_s
    refine ⟨idx_add ∘ Fin.cast hsum, fun f ↦ ?_⟩
    rw [Finset.prod_insert ha, hidx_s f]
    have hcast :
        (∏ r : Fin (∑ u ∈ insert a s, m u), f ((idx_add ∘ Fin.cast hsum) r)) =
          ∏ r : Fin (m a + ∑ u ∈ s, m u), f (idx_add r) := by
      simpa [Function.comp] using
        (Equiv.prod_comp (Fin.castOrderIso hsum).toEquiv (fun r ↦ f (idx_add r)))
    rw [hcast, Fin.prod_univ_add]
    simp [idx_add]

private lemma fin_prod_eq_univ_prod_pow {α : Type*} [Fintype α] {k : ℕ} (idx : Fin k → α) :
    ∃ m : α → ℕ, (∑ u : α, m u) = k ∧
      ∀ f : α → ℝ, (∏ r : Fin k, f (idx r)) = ∏ u : α, (f u) ^ (m u) := by
  classical
  let m : α → ℕ := fun u ↦ ({r : Fin k | idx r = u} : Finset (Fin k)).card
  refine ⟨m, ?_, fun f ↦ ?_⟩
  · simpa [m] using (Finset.card_eq_sum_card_fiberwise
      (f := idx) (s := (Finset.univ : Finset (Fin k))) (t := (Finset.univ : Finset α))
      (fun r _ ↦ Finset.mem_univ (idx r))).symm
  · rw [← Finset.prod_fiberwise_of_maps_to (g := idx) (t := (Finset.univ : Finset α))
      (fun r _ ↦ Finset.mem_univ (idx r)) (fun r ↦ f (idx r))]
    refine Finset.prod_congr rfl fun u _ ↦ ?_
    rw [Finset.prod_congr rfl (g := fun _ ↦ f u) fun r hr ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr; rw [hr], Finset.prod_const]

/-- Multi-index characterization of `HasZeroOddDataMoments`: every monomial
$\prod_u D_u^{m_u}$ is integrable and has expectation zero whenever $\sum_u m_u$ is odd. -/
theorem hasZeroOddDataMoments_iff_multiIndex (P : Measure Ω)
    (X : Ω → Matrix (Fin n) (Fin d) ℝ) (x β : Ω → Fin d → ℝ) :
    HasZeroOddDataMoments P X x β ↔
      (∀ m : DataCoordIdx n d → ℕ,
        Integrable (fun ω ↦ ∏ u : DataCoordIdx n d, (dataCoord (X ω) (x ω) (β ω) u) ^ (m u)) P) ∧
      (∀ m : DataCoordIdx n d → ℕ, Odd (∑ u : DataCoordIdx n d, m u) →
        ∫ ω, (∏ u : DataCoordIdx n d, (dataCoord (X ω) (x ω) (β ω) u) ^ (m u)) ∂P = 0) := by
  constructor
  · rintro ⟨hint, hzero⟩; refine ⟨fun m ↦ ?_, fun m hodd ↦ ?_⟩
    · obtain ⟨idx, hidx⟩ := exists_fin_prod_eq_finset_prod_pow Finset.univ m
      have heq :
          (fun ω ↦ ∏ u : DataCoordIdx n d, (dataCoord (X ω) (x ω) (β ω) u) ^ (m u)) =
            (fun ω ↦ ∏ r : Fin (∑ u : DataCoordIdx n d, m u),
              dataCoord (X ω) (x ω) (β ω) (idx r)) :=
        funext fun ω ↦ hidx (dataCoord (X ω) (x ω) (β ω))
      rw [heq]; exact hint _ idx
    · obtain ⟨idx, hidx⟩ := exists_fin_prod_eq_finset_prod_pow Finset.univ m
      have heq :
          (fun ω ↦ ∏ u : DataCoordIdx n d, (dataCoord (X ω) (x ω) (β ω) u) ^ (m u)) =
            (fun ω ↦ ∏ r : Fin (∑ u : DataCoordIdx n d, m u),
              dataCoord (X ω) (x ω) (β ω) (idx r)) :=
        funext fun ω ↦ hidx (dataCoord (X ω) (x ω) (β ω))
      rw [heq]; exact hzero _ idx hodd
  · rintro ⟨hint, hzero⟩; refine ⟨fun k idx ↦ ?_, fun k idx hodd ↦ ?_⟩
    · obtain ⟨m, _, hm⟩ := fin_prod_eq_univ_prod_pow idx
      have heq :
          (fun ω ↦ ∏ r : Fin k, dataCoord (X ω) (x ω) (β ω) (idx r)) =
            (fun ω ↦ ∏ u : DataCoordIdx n d, (dataCoord (X ω) (x ω) (β ω) u) ^ (m u)) :=
        funext fun ω ↦ hm (dataCoord (X ω) (x ω) (β ω))
      rw [heq]; exact hint m
    · obtain ⟨m, hsum, hm⟩ := fin_prod_eq_univ_prod_pow idx
      have heq :
          (fun ω ↦ ∏ r : Fin k, dataCoord (X ω) (x ω) (β ω) (idx r)) =
            (fun ω ↦ ∏ u : DataCoordIdx n d, (dataCoord (X ω) (x ω) (β ω) u) ^ (m u)) :=
        funext fun ω ↦ hm (dataCoord (X ω) (x ω) (β ω))
      rw [heq]; exact hzero m (hsum.symm ▸ hodd)

/-- Independent noise condition with vanishing odd-order noise moments: the label noise tuple
$(\xi, \xi_{\mathrm{query}})$ is independent of $(X, x, \beta)$, all five random variables are
$P$-a.e. measurable, all finite monomial products of noise entries are $P$-integrable, and every
noise monomial product of odd total degree has expectation zero. -/
@[expose] def HasIndependentZeroOddNoise (P : Measure Ω) (X : Ω → Matrix (Fin n) (Fin d) ℝ)
    (x β : Ω → Fin d → ℝ) (ξ : Ω → Fin n → ℝ) (ξ_query : Ω → ℝ) : Prop :=
  IndepFun (fun ω ↦ (ξ ω, ξ_query ω)) (fun ω ↦ (X ω, x ω, β ω)) P ∧
  (AEMeasurable X P ∧ AEMeasurable x P ∧ AEMeasurable β P ∧
    AEMeasurable ξ P ∧ AEMeasurable ξ_query P) ∧
  (∀ (k : ℕ) (idx : Fin k → Fin (n + 1)),
    Integrable (fun ω ↦ ∏ r : Fin k, noiseCoord (ξ ω) (ξ_query ω) (idx r)) P) ∧
  (∀ (k : ℕ) (idx : Fin k → Fin (n + 1)), Odd k →
    ∫ ω, (∏ r : Fin k, noiseCoord (ξ ω) (ξ_query ω) (idx r)) ∂P = 0)

theorem hasIndependentZeroOddNoise_def (P : Measure Ω) (X : Ω → Matrix (Fin n) (Fin d) ℝ)
    (x β : Ω → Fin d → ℝ) (ξ : Ω → Fin n → ℝ) (ξ_query : Ω → ℝ) :
    HasIndependentZeroOddNoise P X x β ξ ξ_query ↔
      IndepFun (fun ω ↦ (ξ ω, ξ_query ω)) (fun ω ↦ (X ω, x ω, β ω)) P ∧
      (AEMeasurable X P ∧ AEMeasurable x P ∧ AEMeasurable β P ∧
        AEMeasurable ξ P ∧ AEMeasurable ξ_query P) ∧
      (∀ (k : ℕ) (idx : Fin k → Fin (n + 1)),
        Integrable (fun ω ↦ ∏ r : Fin k, noiseCoord (ξ ω) (ξ_query ω) (idx r)) P) ∧
      (∀ (k : ℕ) (idx : Fin k → Fin (n + 1)), Odd k →
        ∫ ω, (∏ r : Fin k, noiseCoord (ξ ω) (ξ_query ω) (idx r)) ∂P = 0) := Iff.rfl

/-- Demonstration exchangeability condition for 1-step WPGD and PGD: for every preconditioner
$W \in \mathbb{R}^{d \times d}$, letting
$Z_i(\omega) = (x(\omega)^\top W x_i(\omega)) y_i(\omega)$ and
$y_q(\omega) = x(\omega)^\top \beta(\omega) + \xi_{\mathrm{query}}(\omega)$, the moments
$\mathbb{E}[Z_i^2]$, $\mathbb{E}[Z_i Z_j]$ ($i \ne j$), and $\mathbb{E}[y_q Z_i]$ are invariant
under permutation of demonstration indices. -/
@[expose] def HasExchangeableDemos (P : Measure Ω) (X : Ω → Matrix (Fin n) (Fin d) ℝ)
    (x β : Ω → Fin d → ℝ) (ξ : Ω → Fin n → ℝ) (ξ_query : Ω → ℝ) : Prop :=
  ∀ W : Matrix (Fin d) (Fin d) ℝ,
    let Z_i : Fin n → Ω → ℝ := fun i ω ↦
      (x ω ⬝ᵥ W.mulVec (X ω i)) * linearDemoLabels (X ω) (β ω) (ξ ω) i
    let y_q : Ω → ℝ := fun ω ↦ linearQueryLabel (x ω) (β ω) (ξ_query ω)
    (∀ i j : Fin n, ∫ ω, (Z_i i ω) ^ 2 ∂P = ∫ ω, (Z_i j ω) ^ 2 ∂P) ∧
    (∀ i j i' j' : Fin n, i ≠ j → i' ≠ j' →
      ∫ ω, Z_i i ω * Z_i j ω ∂P = ∫ ω, Z_i i' ω * Z_i j' ω ∂P) ∧
    (∀ i j : Fin n, ∫ ω, y_q ω * Z_i i ω ∂P = ∫ ω, y_q ω * Z_i j ω ∂P)

/-- If the joint distribution of `(X, x, β, ξ, ξ_query)` under `P` is invariant under every
permutation `σ : Equiv.Perm (Fin n)` of the `n` demonstration rows `(X i, ξ i)`, then
`HasExchangeableDemos` holds. -/
theorem hasExchangeableDemos_of_perm_map_eq
    {P : Measure Ω} {X : Ω → Matrix (Fin n) (Fin d) ℝ} {x β : Ω → Fin d → ℝ}
    {ξ : Ω → Fin n → ℝ} {ξ_query : Ω → ℝ}
    (h_meas : AEMeasurable X P ∧ AEMeasurable x P ∧ AEMeasurable β P ∧
      AEMeasurable ξ P ∧ AEMeasurable ξ_query P)
    (h_perm : ∀ σ : Equiv.Perm (Fin n),
      Measure.map (fun ω ↦
        (Matrix.of (fun i ↦ X ω (σ i)), x ω, β ω, fun i ↦ ξ ω (σ i), ξ_query ω)) P =
        Measure.map (fun ω ↦ (X ω, x ω, β ω, ξ ω, ξ_query ω)) P) :
    HasExchangeableDemos P X x β ξ ξ_query := by
  intro W
  let Q := Matrix (Fin n) (Fin d) ℝ × (Fin d → ℝ) × (Fin d → ℝ) × (Fin n → ℝ) × ℝ
  let Z_i : Fin n → Ω → ℝ := fun i ω ↦
    (x ω ⬝ᵥ W.mulVec (X ω i)) * linearDemoLabels (X ω) (β ω) (ξ ω) i
  let y_q : Ω → ℝ := fun ω ↦ linearQueryLabel (x ω) (β ω) (ξ_query ω)
  let T : Equiv.Perm (Fin n) → Ω → Q :=
    fun σ ω ↦ (Matrix.of (fun i ↦ X ω (σ i)), x ω, β ω, fun i ↦ ξ ω (σ i), ξ_query ω)
  have hT_meas : ∀ σ : Equiv.Perm (Fin n), AEMeasurable (T σ) P := fun σ ↦
    AEMeasurable.prodMk
      ((Measurable.of_eval fun i ↦ measurable_pi_apply (σ i)).comp_aemeasurable h_meas.1)
      (h_meas.2.1.prodMk (h_meas.2.2.1.prodMk (AEMeasurable.prodMk
        ((Measurable.of_eval fun i ↦ measurable_pi_apply (σ i)).comp_aemeasurable h_meas.2.2.2.1)
        h_meas.2.2.2.2)))
  have hT1 : T 1 = fun ω ↦ (X ω, x ω, β ω, ξ ω, ξ_query ω) := rfl
  have hint_eq : ∀ (σ : Equiv.Perm (Fin n)) (g : Q → ℝ),
      Measurable g → ∫ ω, g (T σ ω) ∂P = ∫ ω, g (T 1 ω) ∂P := fun σ g hg ↦ by
    rw [← integral_map (hT_meas σ) hg.aestronglyMeasurable, h_perm σ, ← hT1,
      integral_map (hT_meas 1) hg.aestronglyMeasurable]
  let gZ : Fin n → Q → ℝ :=
    fun i q ↦ (q.2.1 ⬝ᵥ W.mulVec (q.1 i)) * (q.1 i ⬝ᵥ q.2.2.1 + q.2.2.2.1 i)
  let gy : Q → ℝ := fun q ↦ q.2.1 ⬝ᵥ q.2.2.1 + q.2.2.2.2
  have hgZ_apply : ∀ (σ : Equiv.Perm (Fin n)) (i : Fin n) (ω : Ω),
      gZ i (T σ ω) = Z_i (σ i) ω := fun _ _ _ ↦ rfl
  have hgy_apply : ∀ (σ : Equiv.Perm (Fin n)) (ω : Ω), gy (T σ ω) = y_q ω := fun _ _ ↦ rfl
  have hq2 : ∀ k : Fin d, Measurable (fun q : Q ↦ q.2.1 k) := fun k ↦
    (measurable_pi_apply k).comp (measurable_fst.comp measurable_snd)
  have hq3 : ∀ k : Fin d, Measurable (fun q : Q ↦ q.2.2.1 k) := fun k ↦
    (measurable_pi_apply k).comp (measurable_fst.comp (measurable_snd.comp measurable_snd))
  have hgZ_meas : ∀ i : Fin n, Measurable (gZ i) := fun i ↦ by
    have hq1 : ∀ l : Fin d, Measurable (fun q : Q ↦ q.1 i l) := fun l ↦
      (measurable_pi_apply l).comp ((measurable_pi_apply i).comp measurable_fst)
    have hq4 : Measurable (fun q : Q ↦ q.2.2.2.1 i) :=
      (measurable_pi_apply i).comp
        (measurable_fst.comp (measurable_snd.comp (measurable_snd.comp measurable_snd)))
    exact (Finset.measurable_sum Finset.univ fun k _ ↦
      (hq2 k).mul (Finset.measurable_sum Finset.univ fun l _ ↦ measurable_const.mul (hq1 l))).mul
      ((Finset.measurable_sum Finset.univ fun k _ ↦ (hq1 k).mul (hq3 k)).add hq4)
  have hgy_meas : Measurable gy :=
    (Finset.measurable_sum Finset.univ fun k _ ↦ (hq2 k).mul (hq3 k)).add
      (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp measurable_snd)))
  refine ⟨fun i j ↦ ?_, fun i j i' j' hij hij' ↦ ?_, fun i j ↦ ?_⟩
  · have h := (hint_eq (Equiv.swap i j) (fun q ↦ (gZ i q) ^ 2) ((hgZ_meas i).pow_const 2)).symm
    simp_rw [hgZ_apply, Equiv.Perm.one_apply, Equiv.swap_apply_left] at h; exact h
  · let σ₁ := Equiv.swap i i'
    let σ := σ₁.trans (Equiv.swap (σ₁ j) j')
    have hσi : σ i = i' := by
      have hne1 : i' ≠ σ₁ j := fun h ↦ hij (σ₁.injective (by simpa [σ₁] using h))
      simp [σ, σ₁, Equiv.swap_apply_of_ne_of_ne hne1 hij']
    have hσj : σ j = j' := by simp [σ]
    have h := (hint_eq σ (fun q ↦ gZ i q * gZ j q) ((hgZ_meas i).mul (hgZ_meas j))).symm
    simp_rw [hgZ_apply, Equiv.Perm.one_apply, hσi, hσj] at h; exact h
  · have h := (hint_eq (Equiv.swap i j) (fun q ↦ gy q * gZ i q) (hgy_meas.mul (hgZ_meas i))).symm
    simp_rw [hgZ_apply, hgy_apply, Equiv.Perm.one_apply, Equiv.swap_apply_left] at h; exact h

/-- Paired demonstration $(x_i, y_i) \in \mathbb{R}^d \times \mathbb{R}$ for index `i`. -/
def demoPair (X : Matrix (Fin n) (Fin d) ℝ) (β : Fin d → ℝ) (ξ : Fin n → ℝ)
    (i : Fin n) : (Fin d → ℝ) × ℝ :=
  (X i, linearDemoLabels X β ξ i)

theorem demoPair_def (X : Matrix (Fin n) (Fin d) ℝ) (β : Fin d → ℝ) (ξ : Fin n → ℝ)
    (i : Fin n) : demoPair X β ξ i = (X i, linearDemoLabels X β ξ i) := by rfl

@[simp, grind =]
theorem demoPair_apply (X : Matrix (Fin n) (Fin d) ℝ) (β : Fin d → ℝ) (ξ : Fin n → ℝ)
    (i : Fin n) : demoPair X β ξ i = (X i, X i ⬝ᵥ β + ξ i) := by rfl

private lemma measurable_demoPair (i : Fin n) :
    Measurable (fun q : Matrix (Fin n) (Fin d) ℝ × (Fin d → ℝ) × (Fin n → ℝ) ↦
      demoPair q.1 q.2.1 q.2.2 i) := by
  refine Measurable.prodMk ((measurable_pi_apply i).comp measurable_fst) ?_
  have hsum : Measurable (fun q : Matrix (Fin n) (Fin d) ℝ × (Fin d → ℝ) × (Fin n → ℝ) ↦
      ∑ k : Fin d, q.1 i k * q.2.1 k) :=
    Finset.measurable_sum Finset.univ fun k _ ↦
      ((measurable_pi_apply k).comp ((measurable_pi_apply i).comp measurable_fst)).mul
        ((measurable_pi_apply k).comp (measurable_fst.comp measurable_snd))
  exact hsum.add ((measurable_pi_apply i).comp (measurable_snd.comp measurable_snd))

private abbrev xySigma {Ω : Type*} {d : ℕ} (x β : Ω → Fin d → ℝ) : MeasurableSpace Ω :=
  MeasurableSpace.comap (fun ω ↦ (x ω, β ω)) inferInstance

private lemma condProb_query_inter_eq_mul_of_indepFun
    {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → Matrix (Fin n) (Fin d) ℝ} {x β : Ω → Fin d → ℝ}
    {ξ : Ω → Fin n → ℝ} {ξ_query : Ω → ℝ}
    (hx : Measurable x) (hβ : Measurable β)
    (hX : AEMeasurable X P) (hξ : AEMeasurable ξ P) (hξq : AEMeasurable ξ_query P)
    (h_indep : IndepFun ξ_query (fun ω ↦ (X ω, x ω, β ω, ξ ω)) P)
    {u : Set ℝ} (hu : MeasurableSet u)
    {B : Fin n → Set ((Fin d → ℝ) × ℝ)} (hB : ∀ i : Fin n, MeasurableSet (B i)) :
    let mxy := xySigma x β
    let D : Fin n → Ω → (Fin d → ℝ) × ℝ := fun i ω ↦ demoPair (X ω) (β ω) (ξ ω) i
    P⟦ξ_query ⁻¹' u ∩ ⋂ i : Fin n, D i ⁻¹' B i | mxy⟧ =ᵐ[P]
      fun ω ↦ (P⟦ξ_query ⁻¹' u | mxy⟧) ω * (P⟦⋂ i : Fin n, D i ⁻¹' B i | mxy⟧) ω := by
  dsimp only
  have hmxy : xySigma x β ≤ ‹MeasurableSpace Ω› := (hx.prodMk hβ).comap_le
  let X' := hX.mk X
  let ξ' := hξ.mk ξ
  let ξq' := hξq.mk ξ_query
  have hX'_meas : Measurable X' := hX.measurable_mk
  have hξ'_meas : Measurable ξ' := hξ.measurable_mk
  have hξq'_meas : Measurable ξq' := hξq.measurable_mk
  let D : Fin n → Ω → (Fin d → ℝ) × ℝ := fun i ω ↦ demoPair (X ω) (β ω) (ξ ω) i
  let D' : Fin n → Ω → (Fin d → ℝ) × ℝ := fun i ω ↦ demoPair (X' ω) (β ω) (ξ' ω) i
  have hD'_meas : ∀ i : Fin n, Measurable (D' i) := fun i ↦
    (measurable_demoPair i).comp (hX'_meas.prodMk (hβ.prodMk hξ'_meas))
  have h_ae_tuple : (fun ω ↦ (X ω, x ω, β ω, ξ ω)) =ᵐ[P]
      fun ω ↦ (X' ω, x ω, β ω, ξ' ω) := by
    filter_upwards [hX.ae_eq_mk, hξ.ae_eq_mk] with ω h1 h2
    simp only [X', ξ', h1, h2]
  have h_indep' : IndepFun ξq' (fun ω ↦ (X' ω, x ω, β ω, ξ' ω)) P :=
    h_indep.congr hξq.ae_eq_mk h_ae_tuple
  let F : Set Ω := ξ_query ⁻¹' u
  let F' : Set Ω := ξq' ⁻¹' u
  let E : Set Ω := ⋂ i : Fin n, D i ⁻¹' B i
  let E' : Set Ω := ⋂ i : Fin n, D' i ⁻¹' B i
  have hF'_meas : MeasurableSet F' := hξq'_meas hu
  have hE'_meas : MeasurableSet E' := MeasurableSet.iInter fun i ↦ hD'_meas i (hB i)
  have hF_ind : F.indicator (fun _ ↦ (1 : ℝ)) =ᵐ[P] F'.indicator (fun _ ↦ (1 : ℝ)) := by
    filter_upwards [hξq.ae_eq_mk] with ω hω
    by_cases hmem : ξq' ω ∈ u <;> simp [F, F', ξq', Set.indicator, hω, hmem]
  have hE_ind : E.indicator (fun _ ↦ (1 : ℝ)) =ᵐ[P] E'.indicator (fun _ ↦ (1 : ℝ)) := by
    filter_upwards [hX.ae_eq_mk, hξ.ae_eq_mk] with ω h1 h2
    have hD_eq : ∀ i, D i ω = D' i ω := fun i ↦ by simp [D, D', X', ξ', h1, h2]
    have hiff : ω ∈ E ↔ ω ∈ E' := by simp [E, E', hD_eq]
    by_cases hmem : ω ∈ E' <;> simp [Set.indicator, hiff.mpr, mt hiff.mp, hmem]
  have hFE_ind : (F ∩ E).indicator (fun _ ↦ (1 : ℝ)) =ᵐ[P]
      (F' ∩ E').indicator (fun _ ↦ (1 : ℝ)) := by
    filter_upwards [hξq.ae_eq_mk, hX.ae_eq_mk, hξ.ae_eq_mk] with ω hq h1 h2
    have hF_iff : ω ∈ F ↔ ω ∈ F' := by simp [F, F', ξq', hq]
    have hE_iff : ω ∈ E ↔ ω ∈ E' := by simp [E, E', D, D', X', ξ', h1, h2]
    by_cases hf : ω ∈ F' <;> by_cases he : ω ∈ E' <;>
      simp [Set.indicator, hF_iff, hE_iff, hf, he]
  have h_ceF : P⟦F' | xySigma x β⟧ =ᵐ[P] fun _ ↦ P.real F' := by
    refine (ae_eq_condExp_of_forall_setIntegral_eq hmxy
      ((integrable_const (1 : ℝ)).indicator hF'_meas)
      (fun _ _ _ ↦ integrableOn_const) ?_
      stronglyMeasurable_const.aestronglyMeasurable).symm
    rintro s ⟨t, ht, rfl⟩ _
    let proj_xβ : Matrix (Fin n) (Fin d) ℝ × (Fin d → ℝ) × (Fin d → ℝ) × (Fin n → ℝ) →
        (Fin d → ℝ) × (Fin d → ℝ) := fun q ↦ (q.2.1, q.2.2.1)
    have hproj_meas : Measurable proj_xβ :=
      (measurable_fst.comp measurable_snd).prodMk
        (measurable_fst.comp (measurable_snd.comp measurable_snd))
    have hmul : P (F' ∩ (fun ω ↦ (x ω, β ω)) ⁻¹' t) =
        P F' * P ((fun ω ↦ (x ω, β ω)) ⁻¹' t) := by
      simpa [F', proj_xβ, Set.preimage_preimage] using
        h_indep'.measure_inter_preimage_eq_mul u (proj_xβ ⁻¹' t) hu (hproj_meas ht)
    rw [setIntegral_const, smul_eq_mul, integral_indicator hF'_meas, setIntegral_const]
    simp only [measureReal_def, smul_eq_mul, mul_one]
    rw [Measure.restrict_apply hF'_meas, hmul, ENNReal.toReal_mul, mul_comm]
  have h_ceFE : P⟦F' ∩ E' | xySigma x β⟧ =ᵐ[P]
      fun ω ↦ P.real F' * (P⟦E' | xySigma x β⟧) ω := by
    refine (ae_eq_condExp_of_forall_setIntegral_eq hmxy
      ((integrable_const (1 : ℝ)).indicator (hF'_meas.inter hE'_meas))
      (fun _ _ _ ↦ (integrable_condExp.const_mul (P.real F')).integrableOn) ?_
      (stronglyMeasurable_condExp.const_mul (P.real F')).aestronglyMeasurable).symm
    rintro s ⟨t, ht, rfl⟩ _
    have hs_mxy : MeasurableSet[xySigma x β] ((fun ω ↦ (x ω, β ω)) ⁻¹' t) := ⟨t, ht, rfl⟩
    let S_tE : Set (Matrix (Fin n) (Fin d) ℝ × (Fin d → ℝ) × (Fin d → ℝ) × (Fin n → ℝ)) :=
      ((fun q ↦ (q.2.1, q.2.2.1)) ⁻¹' t) ∩
        ⋂ i : Fin n, (fun q ↦ demoPair q.1 q.2.2.1 q.2.2.2 i) ⁻¹' B i
    have hS_tE_meas : MeasurableSet S_tE := by
      refine MeasurableSet.inter ?_ (MeasurableSet.iInter fun i ↦ ?_)
      · exact ((measurable_fst.comp measurable_snd).prodMk
          (measurable_fst.comp (measurable_snd.comp measurable_snd))) ht
      · exact ((measurable_demoPair i).comp (measurable_fst.prodMk
          ((measurable_fst.comp (measurable_snd.comp measurable_snd)).prodMk
            (measurable_snd.comp (measurable_snd.comp measurable_snd))))) (hB i)
    have hpre_eq : (fun ω ↦ (x ω, β ω)) ⁻¹' t ∩ E' =
        (fun ω ↦ (X' ω, x ω, β ω, ξ' ω)) ⁻¹' S_tE := by
      ext ω; simp [S_tE, E', D']
    have hmul : P (F' ∩ ((fun ω ↦ (x ω, β ω)) ⁻¹' t ∩ E')) =
        P F' * P ((fun ω ↦ (x ω, β ω)) ⁻¹' t ∩ E') := by
      rw [hpre_eq]
      exact h_indep'.measure_inter_preimage_eq_mul u S_tE hu hS_tE_meas
    rw [integral_const_mul, setIntegral_condExp hmxy ((integrable_const 1).indicator hE'_meas)
        hs_mxy,
      integral_indicator hE'_meas, setIntegral_const,
      integral_indicator (hF'_meas.inter hE'_meas), setIntegral_const]
    simp only [measureReal_def, smul_eq_mul, mul_one]
    rw [Measure.restrict_apply hE'_meas, Set.inter_comm E' _,
      Measure.restrict_apply (hF'_meas.inter hE'_meas),
      Set.inter_comm (F' ∩ E') _, Set.inter_left_comm, hmul, ENNReal.toReal_mul]
  filter_upwards [condExp_congr_ae hFE_ind, condExp_congr_ae hF_ind, condExp_congr_ae hE_ind,
    h_ceF, h_ceFE] with ω h1 h2 h3 h4 h5
  rw [h1, h5, h3, h2, h4]

/-- Conditional independence of a family of functions `(f i)` given a sub-`σ`-algebra `m'`:
for every finite index set `s` and measurable sets `B i`, the conditional probability of
`⋂ i ∈ s, f i ⁻¹' B i` given `m'` equals a.e. the product of marginal conditional probabilities. -/
def IsCondIndepFunFamily {Ω' ι α : Type*} {m₀ : MeasurableSpace Ω'} [MeasurableSpace α]
    (m' : MeasurableSpace Ω') (f : ι → Ω' → α) (μ : @Measure Ω' m₀) : Prop :=
  ∀ (s : Finset ι) {B : ι → Set α}, (∀ i ∈ s, MeasurableSet (B i)) →
    μ⟦⋂ i ∈ s, f i ⁻¹' B i | m'⟧ =ᵐ[μ] ∏ i ∈ s, μ⟦f i ⁻¹' B i | m'⟧

private theorem IsCondIndepFunFamily.condProb_biInter_eq {Ω' ι α : Type*}
    {m₀ : MeasurableSpace Ω'} [MeasurableSpace α] {m' : MeasurableSpace Ω'} {f : ι → Ω' → α}
    {μ : @Measure Ω' m₀} (h : IsCondIndepFunFamily m' f μ) (s : Finset ι) {B : ι → Set α}
    (hB : ∀ i ∈ s, MeasurableSet (B i)) :
    μ⟦⋂ i ∈ s, f i ⁻¹' B i | m'⟧ =ᵐ[μ] ∏ i ∈ s, μ⟦f i ⁻¹' B i | m'⟧ :=
  h s hB

private theorem IsCondIndepFunFamily.congr_ae {Ω' ι α : Type*} {m₀ : MeasurableSpace Ω'}
    [MeasurableSpace α] {m' : MeasurableSpace Ω'} {f g : ι → Ω' → α} {μ : @Measure Ω' m₀}
    (h : IsCondIndepFunFamily m' f μ) (hfg : ∀ i, f i =ᵐ[μ] g i) :
    IsCondIndepFunFamily m' g μ := by
  let : MeasurableSpace Ω' := m₀
  intro s B hB
  have hall : ∀ᵐ ω ∂μ, ∀ i ∈ s, f i ω = g i ω :=
    (ae_ball_iff s.countable_toSet).mpr fun i _ ↦ hfg i
  have hLHS : (⋂ i ∈ s, f i ⁻¹' B i).indicator (fun _ ↦ (1 : ℝ)) =ᵐ[μ]
      (⋂ i ∈ s, g i ⁻¹' B i).indicator (fun _ ↦ (1 : ℝ)) := by
    filter_upwards [hall] with ω hω
    have hiff : (ω ∈ ⋂ i ∈ s, f i ⁻¹' B i) ↔ (ω ∈ ⋂ i ∈ s, g i ⁻¹' B i) := by
      simp only [Set.mem_iInter, Set.mem_preimage]
      exact forall₂_congr fun i hi ↦ by rw [hω i hi]
    by_cases hm : ω ∈ ⋂ i ∈ s, g i ⁻¹' B i <;>
      simp [Set.indicator, hiff.mpr, mt hiff.mp, hm]
  have hRHS : ∀ᵐ ω ∂μ, ∀ i ∈ s, (μ⟦f i ⁻¹' B i | m'⟧) ω = (μ⟦g i ⁻¹' B i | m'⟧) ω := by
    refine (ae_ball_iff s.countable_toSet).mpr fun i _ ↦ condExp_congr_ae ?_
    filter_upwards [hfg i] with ω hω
    by_cases hm : g i ω ∈ B i <;> simp [Set.indicator, hω, hm]
  filter_upwards [condExp_congr_ae hLHS, h s hB, hRHS] with ω h1 h2 h3
  rw [← h1, h2]
  simp only [Finset.prod_apply]
  exact Finset.prod_congr rfl fun i hi ↦ h3 i hi

private theorem isCondIndepFunFamily_iff_iCondIndepFun {Ω' ι α : Type*}
    {m₀ : MeasurableSpace Ω'} [@StandardBorelSpace Ω' m₀] [MeasurableSpace α]
    {m' : MeasurableSpace Ω'} (hm' : m' ≤ m₀) {f : ι → Ω' → α}
    (hf : ∀ i, @Measurable Ω' α m₀ _ (f i)) {μ : @Measure Ω' m₀} [IsFiniteMeasure μ] :
    IsCondIndepFunFamily m' f μ ↔ iCondIndepFun m' hm' f μ := by
  let : MeasurableSpace Ω' := m₀
  rw [iCondIndepFun_iff_condExp_inter_preimage_eq_mul (fun _ ↦ inferInstance) f hf]
  rfl

/-- Conditional identical distribution of `f` given `m₁` and `g` given `m₂` under `μ`. -/
def CondIdentDistrib {Ω' α : Type*} {m₀ : MeasurableSpace Ω'} [MeasurableSpace α]
    (f g : Ω' → α) (m₁ m₂ : MeasurableSpace Ω') (μ : @Measure Ω' m₀) : Prop :=
  AEMeasurable f μ ∧ AEMeasurable g μ ∧
    ∀ ⦃B : Set α⦄, MeasurableSet B → μ⟦f ⁻¹' B | m₁⟧ =ᵐ[μ] μ⟦g ⁻¹' B | m₂⟧

private theorem condIdentDistrib_def {Ω' α : Type*} {m₀ : MeasurableSpace Ω'} [MeasurableSpace α]
    {f g : Ω' → α} {m₁ m₂ : MeasurableSpace Ω'} {μ : @Measure Ω' m₀} :
    CondIdentDistrib f g m₁ m₂ μ ↔
      AEMeasurable f μ ∧ AEMeasurable g μ ∧
        ∀ ⦃B : Set α⦄, MeasurableSet B → μ⟦f ⁻¹' B | m₁⟧ =ᵐ[μ] μ⟦g ⁻¹' B | m₂⟧ :=
  Iff.rfl

private theorem CondIdentDistrib.condProb_preimage_eq {Ω' α : Type*} {m₀ : MeasurableSpace Ω'}
    [MeasurableSpace α] {f g : Ω' → α} {m₁ m₂ : MeasurableSpace Ω'} {μ : @Measure Ω' m₀}
    (h : CondIdentDistrib f g m₁ m₂ μ) {B : Set α} (hB : MeasurableSet B) :
    μ⟦f ⁻¹' B | m₁⟧ =ᵐ[μ] μ⟦g ⁻¹' B | m₂⟧ :=
  h.2.2 hB

private theorem CondIdentDistrib.congr_ae {Ω' α : Type*} {m₀ : MeasurableSpace Ω'}
    [MeasurableSpace α] {f f' g g' : Ω' → α} {m₁ m₂ : MeasurableSpace Ω'} {μ : @Measure Ω' m₀}
    (h : CondIdentDistrib f g m₁ m₂ μ) (hf : f =ᵐ[μ] f') (hg : g =ᵐ[μ] g') :
    CondIdentDistrib f' g' m₁ m₂ μ := by
  let : MeasurableSpace Ω' := m₀
  refine ⟨h.1.congr hf, h.2.1.congr hg, fun B hB ↦ ?_⟩
  have h1 : (f ⁻¹' B).indicator (fun _ ↦ (1 : ℝ)) =ᵐ[μ] (f' ⁻¹' B).indicator (fun _ ↦ (1 : ℝ)) := by
    filter_upwards [hf] with ω hω
    by_cases hm : f' ω ∈ B <;> simp [Set.indicator, hω, hm]
  have h2 : (g ⁻¹' B).indicator (fun _ ↦ (1 : ℝ)) =ᵐ[μ] (g' ⁻¹' B).indicator (fun _ ↦ (1 : ℝ)) := by
    filter_upwards [hg] with ω hω
    by_cases hm : g' ω ∈ B <;> simp [Set.indicator, hω, hm]
  filter_upwards [condExp_congr_ae h1, h.2.2 hB, condExp_congr_ae h2] with ω ha hb hc
  rw [← ha, hb, hc]

/-- Under a finite measure `P`, if the demonstration pairs `(X_i, y_i)_{i=1}^n` are conditionally
independent and conditionally identically distributed given `(x, β)`, and the query noise
`ξ_query` factorizes conditionally with the demonstration pairs given `(x, β)`, then
`HasExchangeableDemos` holds (`sec/setup.tex:179`, `app/simplified.tex:211,427`). -/
theorem hasExchangeableDemos_of_condIndep
    {P : Measure Ω} [IsFiniteMeasure P]
    {X : Ω → Matrix (Fin n) (Fin d) ℝ} {x β : Ω → Fin d → ℝ}
    {ξ : Ω → Fin n → ℝ} {ξ_query : Ω → ℝ}
    (hx : Measurable x) (hβ : Measurable β)
    (hX : AEMeasurable X P) (hξ : AEMeasurable ξ P) (hξq : AEMeasurable ξ_query P)
    (h_ci : IsCondIndepFunFamily
      (MeasurableSpace.comap (fun ω ↦ (x ω, β ω)) inferInstance)
      (fun i ω ↦ demoPair (X ω) (β ω) (ξ ω) i) P)
    (h_id : ∀ i j : Fin n,
      CondIdentDistrib (fun ω ↦ demoPair (X ω) (β ω) (ξ ω) i)
        (fun ω ↦ demoPair (X ω) (β ω) (ξ ω) j)
        (MeasurableSpace.comap (fun ω ↦ (x ω, β ω)) inferInstance)
        (MeasurableSpace.comap (fun ω ↦ (x ω, β ω)) inferInstance) P)
    (h_query : ∀ (u : Set ℝ) (B : Fin n → Set ((Fin d → ℝ) × ℝ)),
      MeasurableSet u → (∀ i : Fin n, MeasurableSet (B i)) →
      P⟦ξ_query ⁻¹' u ∩
          ⋂ i : Fin n, (fun ω ↦ demoPair (X ω) (β ω) (ξ ω) i) ⁻¹' B i |
          MeasurableSpace.comap (fun ω ↦ (x ω, β ω)) inferInstance⟧ =ᵐ[P]
        fun ω ↦
          (P⟦ξ_query ⁻¹' u |
              MeasurableSpace.comap (fun ω' ↦ (x ω', β ω')) inferInstance⟧) ω *
            (P⟦⋂ i : Fin n, (fun ω' ↦ demoPair (X ω') (β ω') (ξ ω') i) ⁻¹' B i |
                MeasurableSpace.comap (fun ω' ↦ (x ω', β ω')) inferInstance⟧) ω) :
    HasExchangeableDemos P X x β ξ ξ_query := by
  have hmxy : xySigma x β ≤ ‹MeasurableSpace Ω› := (hx.prodMk hβ).comap_le
  let X' := hX.mk X
  let ξ' := hξ.mk ξ
  let ξq' := hξq.mk ξ_query
  have hX'_meas : Measurable X' := hX.measurable_mk
  have hξ'_meas : Measurable ξ' := hξ.measurable_mk
  have hξq'_meas : Measurable ξq' := hξq.measurable_mk
  let D : Fin n → Ω → (Fin d → ℝ) × ℝ := fun i ω ↦ demoPair (X ω) (β ω) (ξ ω) i
  let D' : Fin n → Ω → (Fin d → ℝ) × ℝ := fun i ω ↦ demoPair (X' ω) (β ω) (ξ' ω) i
  have hD_ae : ∀ i, D i =ᵐ[P] D' i := fun i ↦ by
    filter_upwards [hX.ae_eq_mk, hξ.ae_eq_mk] with ω h1 h2
    simp [D, D', X', ξ', h1, h2]
  have hD'_meas : ∀ i : Fin n, Measurable (D' i) := fun i ↦
    (measurable_demoPair i).comp (hX'_meas.prodMk (hβ.prodMk hξ'_meas))
  have h_ci' : IsCondIndepFunFamily (xySigma x β) D' P := h_ci.congr_ae hD_ae
  have h_id' : ∀ i j : Fin n, CondIdentDistrib (D' i) (D' j) (xySigma x β) (xySigma x β) P :=
    fun i j ↦ (h_id i j).congr_ae (hD_ae i) (hD_ae j)
  have h_query' : ∀ (u : Set ℝ) (B : Fin n → Set ((Fin d → ℝ) × ℝ)),
      MeasurableSet u → (∀ i : Fin n, MeasurableSet (B i)) →
      P⟦ξq' ⁻¹' u ∩ ⋂ i : Fin n, D' i ⁻¹' B i | xySigma x β⟧ =ᵐ[P]
        fun ω ↦
          (P⟦ξq' ⁻¹' u | xySigma x β⟧) ω * (P⟦⋂ i : Fin n, D' i ⁻¹' B i | xySigma x β⟧) ω := by
    intro u B hu hB
    have hF_ind : (ξ_query ⁻¹' u).indicator (fun _ ↦ (1 : ℝ)) =ᵐ[P]
        (ξq' ⁻¹' u).indicator (fun _ ↦ (1 : ℝ)) := by
      filter_upwards [hξq.ae_eq_mk] with ω hω
      by_cases hmem : ξq' ω ∈ u <;> simp [ξq', Set.indicator, hω, hmem]
    have hE_ind : (⋂ i : Fin n, D i ⁻¹' B i).indicator (fun _ ↦ (1 : ℝ)) =ᵐ[P]
        (⋂ i : Fin n, D' i ⁻¹' B i).indicator (fun _ ↦ (1 : ℝ)) := by
      filter_upwards [hX.ae_eq_mk, hξ.ae_eq_mk] with ω h1 h2
      have hD_eq : ∀ i, D i ω = D' i ω := fun i ↦ by simp [D, D', X', ξ', h1, h2]
      have hiff : (ω ∈ ⋂ i : Fin n, D i ⁻¹' B i) ↔ ω ∈ ⋂ i : Fin n, D' i ⁻¹' B i := by
        simp [hD_eq]
      by_cases hmem : ω ∈ ⋂ i : Fin n, D' i ⁻¹' B i <;>
        simp [Set.indicator, hiff.mpr, mt hiff.mp, hmem]
    have hFE_ind : (ξ_query ⁻¹' u ∩ ⋂ i : Fin n, D i ⁻¹' B i).indicator (fun _ ↦ (1 : ℝ)) =ᵐ[P]
        (ξq' ⁻¹' u ∩ ⋂ i : Fin n, D' i ⁻¹' B i).indicator (fun _ ↦ (1 : ℝ)) := by
      filter_upwards [hξq.ae_eq_mk, hX.ae_eq_mk, hξ.ae_eq_mk] with ω hq h1 h2
      have hF_iff : ω ∈ ξ_query ⁻¹' u ↔ ω ∈ ξq' ⁻¹' u := by simp [ξq', hq]
      have hE_iff : (ω ∈ ⋂ i : Fin n, D i ⁻¹' B i) ↔ ω ∈ ⋂ i : Fin n, D' i ⁻¹' B i := by
        simp [D, D', X', ξ', h1, h2]
      by_cases hf : ω ∈ ξq' ⁻¹' u <;> by_cases he : ω ∈ ⋂ i : Fin n, D' i ⁻¹' B i <;>
        simp [Set.indicator, hF_iff, hE_iff, hf, he]
    filter_upwards [condExp_congr_ae hFE_ind, condExp_congr_ae hF_ind,
      condExp_congr_ae hE_ind, h_query u B hu hB] with ω h1 h2 h3 h4
    rw [← h1, h4, h2, h3]
  let ψ : Equiv.Perm (Fin n) →
      Ω → ((Fin d → ℝ) × (Fin d → ℝ)) × (ℝ × (Fin n → ((Fin d → ℝ) × ℝ))) :=
    fun σ ω ↦ ((x ω, β ω), (ξ_query ω, fun i ↦ D (σ i) ω))
  let ψ' : Equiv.Perm (Fin n) →
      Ω → ((Fin d → ℝ) × (Fin d → ℝ)) × (ℝ × (Fin n → ((Fin d → ℝ) × ℝ))) :=
    fun σ ω ↦ ((x ω, β ω), (ξq' ω, fun i ↦ D' (σ i) ω))
  have hψ'_meas : ∀ σ : Equiv.Perm (Fin n), Measurable (ψ' σ) := fun σ ↦
    (hx.prodMk hβ).prodMk (hξq'_meas.prodMk (Measurable.of_eval fun i ↦ hD'_meas (σ i)))
  have hψ_ae : ∀ τ : Equiv.Perm (Fin n), ψ τ =ᵐ[P] ψ' τ := fun τ ↦ by
    filter_upwards [hξq.ae_eq_mk, hX.ae_eq_mk, hξ.ae_eq_mk] with ω hq h1 h2
    have hD_eq : ∀ i, D i ω = D' i ω := fun i ↦ by simp [D, D', X', ξ', h1, h2]
    simp [ψ, ψ', ξq', hq, hD_eq]
  have h_perm_R : ∀ σ : Equiv.Perm (Fin n), Measure.map (ψ σ) P = Measure.map (ψ 1) P := by
    intro σ
    rw [Measure.map_congr (hψ_ae σ), Measure.map_congr (hψ_ae 1)]
    refine Measure.ext_prod fun {s t} hs ht ↦ ?_
    let μs : Measure (ℝ × (Fin n → ((Fin d → ℝ) × ℝ))) :=
      ((Measure.map (ψ' σ) P).restrict (s ×ˢ Set.univ)).map Prod.snd
    let νs : Measure (ℝ × (Fin n → ((Fin d → ℝ) × ℝ))) :=
      ((Measure.map (ψ' 1) P).restrict (s ×ˢ Set.univ)).map Prod.snd
    have hμν : μs = νs := by
      refine Measure.ext_prod_pi fun u hu B hB ↦ ?_
      have huB_meas : MeasurableSet (u ×ˢ Set.univ.pi B) :=
        hu.prod (MeasurableSet.univ_pi hB)
      have hm1 : μs (u ×ˢ Set.univ.pi B) =
          P ((fun ω ↦ (x ω, β ω)) ⁻¹' s ∩
            (ξq' ⁻¹' u ∩ ⋂ i : Fin n, D' (σ i) ⁻¹' B i)) := by
        dsimp only [μs]
        rw [Measure.map_apply measurable_snd huB_meas,
          Measure.restrict_apply (measurable_snd huB_meas),
          Measure.map_apply (hψ'_meas σ) ((measurable_snd huB_meas).inter (hs.prod .univ))]
        congr 1; ext ω
        simp only [ψ', Set.mem_inter_iff, Set.mem_preimage, Set.mem_iInter, Set.mem_prod,
          Set.mem_pi, Set.mem_univ, and_true]
        tauto
      have hm2 : νs (u ×ˢ Set.univ.pi B) =
          P ((fun ω ↦ (x ω, β ω)) ⁻¹' s ∩
            (ξq' ⁻¹' u ∩ ⋂ i : Fin n, D' i ⁻¹' B i)) := by
        dsimp only [νs]
        rw [Measure.map_apply measurable_snd huB_meas,
          Measure.restrict_apply (measurable_snd huB_meas),
          Measure.map_apply (hψ'_meas 1) ((measurable_snd huB_meas).inter (hs.prod .univ))]
        congr 1; ext ω
        simp only [ψ', Set.mem_inter_iff, Set.mem_preimage, Set.mem_iInter, Set.mem_prod,
          Set.mem_pi, Set.mem_univ, and_true]
        tauto
      rw [hm1, hm2]
      have hinter_σ : (⋂ i : Fin n, D' (σ i) ⁻¹' B i) =
          ⋂ j : Fin n, D' j ⁻¹' B (σ⁻¹ j) := by
        ext ω; simp only [Set.mem_iInter, Set.mem_preimage]
        exact ⟨fun h j ↦ by simpa using h (σ⁻¹ j), fun h i ↦ by simpa using h (σ i)⟩
      have h_ce_eq : P⟦ξq' ⁻¹' u ∩ ⋂ i : Fin n, D' (σ i) ⁻¹' B i | xySigma x β⟧ =ᵐ[P]
          P⟦ξq' ⁻¹' u ∩ ⋂ i : Fin n, D' i ⁻¹' B i | xySigma x β⟧ := by
        have hqσ := h_query' u (fun j ↦ B (σ⁻¹ j)) hu fun j ↦ hB (σ⁻¹ j)
        have hciσ :=
          h_ci'.condProb_biInter_eq Finset.univ (B := fun j ↦ B (σ⁻¹ j)) fun j _ ↦ hB (σ⁻¹ j)
        have hci1 := h_ci'.condProb_biInter_eq Finset.univ fun i _ ↦ hB i
        have hid_all : ∀ᵐ ω ∂P, ∀ i : Fin n,
            (P⟦D' (σ i) ⁻¹' B i | xySigma x β⟧) ω = (P⟦D' i ⁻¹' B i | xySigma x β⟧) ω :=
          ae_all_iff.mpr fun i ↦ (h_id' (σ i) i).condProb_preimage_eq (hB i)
        filter_upwards [hqσ, hciσ, hid_all, hci1, h_query' u B hu hB] with ω h1 h2 h3 h4 h5
        simp only [Finset.prod_apply, Finset.mem_univ, Set.iInter_true] at h2 h4
        rw [hinter_σ, h1, h2]
        have hprod_perm : (∏ j : Fin n, (P⟦D' j ⁻¹' B (σ⁻¹ j) | xySigma x β⟧) ω) =
            ∏ i : Fin n, (P⟦D' (σ i) ⁻¹' B i | xySigma x β⟧) ω := by
          refine (Fintype.prod_equiv σ _ _ fun i ↦ ?_).symm
          simp
        rw [hprod_perm, Finset.prod_congr rfl fun i _ ↦ h3 i, ← h4, ← h5]
      let Eσ : Set Ω := ξq' ⁻¹' u ∩ ⋂ i : Fin n, D' (σ i) ⁻¹' B i
      let E₁ : Set Ω := ξq' ⁻¹' u ∩ ⋂ i : Fin n, D' i ⁻¹' B i
      have hEσ_meas : MeasurableSet Eσ :=
        (hξq'_meas hu).inter (MeasurableSet.iInter fun i ↦ hD'_meas (σ i) (hB i))
      have hE₁_meas : MeasurableSet E₁ :=
        (hξq'_meas hu).inter (MeasurableSet.iInter fun i ↦ hD'_meas i (hB i))
      have hs_mxy : MeasurableSet[xySigma x β] ((fun ω ↦ (x ω, β ω)) ⁻¹' s) := ⟨s, hs, rfl⟩
      have h_int_eq : ∫ ω in (fun ω ↦ (x ω, β ω)) ⁻¹' s,
            (Eσ.indicator (fun _ ↦ (1 : ℝ))) ω ∂P =
          ∫ ω in (fun ω ↦ (x ω, β ω)) ⁻¹' s,
            (E₁.indicator (fun _ ↦ (1 : ℝ))) ω ∂P := by
        calc ∫ ω in (fun ω ↦ (x ω, β ω)) ⁻¹' s, (Eσ.indicator (fun _ ↦ (1 : ℝ))) ω ∂P
            = ∫ ω in (fun ω ↦ (x ω, β ω)) ⁻¹' s, (P⟦Eσ | xySigma x β⟧) ω ∂P :=
              (setIntegral_condExp hmxy ((integrable_const 1).indicator hEσ_meas) hs_mxy).symm
          _ = ∫ ω in (fun ω ↦ (x ω, β ω)) ⁻¹' s, (P⟦E₁ | xySigma x β⟧) ω ∂P :=
              setIntegral_congr_ae (hmxy _ hs_mxy) (h_ce_eq.mono fun _ hω _ ↦ hω)
          _ = ∫ ω in (fun ω ↦ (x ω, β ω)) ⁻¹' s, (E₁.indicator (fun _ ↦ (1 : ℝ))) ω ∂P :=
              setIntegral_condExp hmxy ((integrable_const 1).indicator hE₁_meas) hs_mxy
      rw [integral_indicator hEσ_meas, setIntegral_const,
        integral_indicator hE₁_meas, setIntegral_const] at h_int_eq
      simp only [measureReal_def, smul_eq_mul, mul_one] at h_int_eq
      rw [Measure.restrict_apply hEσ_meas, Set.inter_comm Eσ _,
        Measure.restrict_apply hE₁_meas, Set.inter_comm E₁ _] at h_int_eq
      exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top P _) (measure_ne_top P _)).mp h_int_eq
    have heval := congrArg (fun ν : Measure (ℝ × (Fin n → ((Fin d → ℝ) × ℝ))) ↦ ν t) hμν
    have hprod : Prod.snd ⁻¹' t ∩ (s ×ˢ Set.univ) = s ×ˢ t := by
      ext p; simp [Set.mem_prod, and_comm]
    simpa [μs, νs, Measure.map_apply measurable_snd ht,
      Measure.restrict_apply (measurable_snd ht), hprod] using heval
  have h_meas_all : AEMeasurable X P ∧ AEMeasurable x P ∧ AEMeasurable β P ∧
      AEMeasurable ξ P ∧ AEMeasurable ξ_query P :=
    ⟨hX, hx.aemeasurable, hβ.aemeasurable, hξ, hξq⟩
  refine hasExchangeableDemos_of_perm_map_eq h_meas_all fun σ ↦ ?_
  let R := ((Fin d → ℝ) × (Fin d → ℝ)) × (ℝ × (Fin n → ((Fin d → ℝ) × ℝ)))
  let Q := Matrix (Fin n) (Fin d) ℝ × (Fin d → ℝ) × (Fin d → ℝ) × (Fin n → ℝ) × ℝ
  let φ : R → Q := fun r ↦
    (Matrix.of (fun i ↦ (r.2.2 i).1), r.1.1, r.1.2,
      fun i ↦ (r.2.2 i).2 - (r.2.2 i).1 ⬝ᵥ r.1.2, r.2.1)
  have hφ_meas : Measurable φ := by
    refine Measurable.prodMk (Measurable.of_eval fun i ↦
      measurable_fst.comp ((measurable_pi_apply i).comp (measurable_snd.comp measurable_snd))) ?_
    refine Measurable.prodMk (measurable_fst.comp measurable_fst) ?_
    refine Measurable.prodMk (measurable_snd.comp measurable_fst) ?_
    refine Measurable.prodMk (Measurable.of_eval fun i ↦ ?_) (measurable_fst.comp measurable_snd)
    have hdot : Measurable (fun r : R ↦ ∑ k : Fin d, (r.2.2 i).1 k * r.1.2 k) :=
      Finset.measurable_sum Finset.univ fun k _ ↦
        ((measurable_pi_apply k).comp (measurable_fst.comp
          ((measurable_pi_apply i).comp (measurable_snd.comp measurable_snd)))).mul
          ((measurable_pi_apply k).comp (measurable_snd.comp measurable_fst))
    exact (measurable_snd.comp ((measurable_pi_apply i).comp
      (measurable_snd.comp measurable_snd))).sub hdot
  have hcomp_eq : ∀ τ : Equiv.Perm (Fin n), φ ∘ ψ τ = fun ω ↦
      (Matrix.of (fun i ↦ X ω (τ i)), x ω, β ω, fun i ↦ ξ ω (τ i), ξ_query ω) := by
    intro τ; ext1 ω
    simp [φ, ψ, D, demoPair_apply, sub_eq_add_neg]
  calc Measure.map (fun ω ↦
        (Matrix.of (fun i ↦ X ω (σ i)), x ω, β ω, fun i ↦ ξ ω (σ i), ξ_query ω)) P
      = Measure.map (φ ∘ ψ σ) P := by rw [hcomp_eq σ]
    _ = Measure.map (φ ∘ ψ' σ) P := Measure.map_congr ((hψ_ae σ).mono fun _ hω ↦ congrArg φ hω)
    _ = (Measure.map (ψ' σ) P).map φ := (Measure.map_map hφ_meas (hψ'_meas σ)).symm
    _ = (Measure.map (ψ σ) P).map φ := by rw [Measure.map_congr (hψ_ae σ)]
    _ = (Measure.map (ψ 1) P).map φ := by rw [h_perm_R σ]
    _ = (Measure.map (ψ' 1) P).map φ := by rw [Measure.map_congr (hψ_ae 1)]
    _ = Measure.map (φ ∘ ψ' 1) P := Measure.map_map hφ_meas (hψ'_meas 1)
    _ = Measure.map (φ ∘ ψ 1) P :=
        Measure.map_congr ((hψ_ae 1).mono fun _ hω ↦ (congrArg φ hω).symm)
    _ = Measure.map (fun ω ↦ (X ω, x ω, β ω, ξ ω, ξ_query ω)) P := by
        rw [hcomp_eq 1]; rfl

/-- Under a probability measure `P`, if `(X_i, y_i)_{i=1}^n` are conditionally i.i.d. given
`(x, β)` and `ξ_query` is independent of `(X, x, β, ξ)`, then `HasExchangeableDemos` holds
(`sec/setup.tex:179`, `app/simplified.tex:211,427`). -/
theorem hasExchangeableDemos_of_condIndep_indepQuery
    {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → Matrix (Fin n) (Fin d) ℝ} {x β : Ω → Fin d → ℝ}
    {ξ : Ω → Fin n → ℝ} {ξ_query : Ω → ℝ}
    (hx : Measurable x) (hβ : Measurable β)
    (hX : AEMeasurable X P) (hξ : AEMeasurable ξ P) (hξq : AEMeasurable ξ_query P)
    (h_ci : IsCondIndepFunFamily
      (MeasurableSpace.comap (fun ω ↦ (x ω, β ω)) inferInstance)
      (fun i ω ↦ demoPair (X ω) (β ω) (ξ ω) i) P)
    (h_id : ∀ i j : Fin n,
      CondIdentDistrib (fun ω ↦ demoPair (X ω) (β ω) (ξ ω) i)
        (fun ω ↦ demoPair (X ω) (β ω) (ξ ω) j)
        (MeasurableSpace.comap (fun ω ↦ (x ω, β ω)) inferInstance)
        (MeasurableSpace.comap (fun ω ↦ (x ω, β ω)) inferInstance) P)
    (h_indep_q : IndepFun ξ_query (fun ω ↦ (X ω, x ω, β ω, ξ ω)) P) :
    HasExchangeableDemos P X x β ξ ξ_query :=
  hasExchangeableDemos_of_condIndep hx hβ hX hξ hξq h_ci h_id fun _ _ hu hB ↦
    condProb_query_inter_eq_mul_of_indepFun hx hβ hX hξ hξq h_indep_q hu hB

/-- Standard-Borel Mathlib `iCondIndepFun` / `condDistrib` / `CondIndepFun` formulation of
`hasExchangeableDemos_of_condIndep` (`sec/setup.tex:179`, `app/simplified.tex:211,427`). -/
theorem hasExchangeableDemos_of_condIndepFun [StandardBorelSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P]
    {X : Ω → Matrix (Fin n) (Fin d) ℝ} {x β : Ω → Fin d → ℝ}
    {ξ : Ω → Fin n → ℝ} {ξ_query : Ω → ℝ}
    (hx : Measurable x) (hβ : Measurable β)
    (hX : Measurable X) (hξ : Measurable ξ) (hξq : Measurable ξ_query)
    (h_ci : iCondIndepFun (MeasurableSpace.comap (fun ω ↦ (x ω, β ω)) inferInstance)
      (hx.prodMk hβ).comap_le (fun i ω ↦ demoPair (X ω) (β ω) (ξ ω) i) P)
    (h_cd : ∀ i j : Fin n,
      condDistrib (fun ω ↦ demoPair (X ω) (β ω) (ξ ω) i) (fun ω ↦ (x ω, β ω)) P =ᵐ[
        P.map (fun ω ↦ (x ω, β ω))]
        condDistrib (fun ω ↦ demoPair (X ω) (β ω) (ξ ω) j) (fun ω ↦ (x ω, β ω)) P)
    (h_query : CondIndepFun (MeasurableSpace.comap (fun ω ↦ (x ω, β ω)) inferInstance)
      (hx.prodMk hβ).comap_le ξ_query (fun ω i ↦ demoPair (X ω) (β ω) (ξ ω) i) P) :
    HasExchangeableDemos P X x β ξ ξ_query := by
  let D : Fin n → Ω → (Fin d → ℝ) × ℝ := fun i ω ↦ demoPair (X ω) (β ω) (ξ ω) i
  have hD_meas : ∀ i : Fin n, Measurable (D i) := fun i ↦
    (measurable_demoPair i).comp (hX.prodMk (hβ.prodMk hξ))
  have h_ci' : IsCondIndepFunFamily (xySigma x β) D P :=
    (isCondIndepFunFamily_iff_iCondIndepFun (hx.prodMk hβ).comap_le hD_meas).mpr h_ci
  have h_id' : ∀ i j : Fin n, CondIdentDistrib (D i) (D j) (xySigma x β) (xySigma x β) P := by
    intro i j
    rw [condIdentDistrib_def]
    refine ⟨(hD_meas i).aemeasurable, (hD_meas j).aemeasurable, fun B hB ↦ ?_⟩
    have hk := hx.prodMk hβ
    have hi := condDistrib_ae_eq_condExp (μ := P) hk (hD_meas i) hB
    have hj := condDistrib_ae_eq_condExp (μ := P) hk (hD_meas j) hB
    have hcd_ae := ae_of_ae_map hk.aemeasurable (h_cd i j)
    filter_upwards [hi, hj, hcd_ae] with ω hωi hωj hcd
    rw [← hωi, ← hωj, hcd]
  have h_query' := (condIndepFun_iff_condExp_inter_preimage_eq_mul hξq
    (Measurable.of_eval hD_meas)).mp h_query
  refine hasExchangeableDemos_of_condIndep hx hβ hX.aemeasurable hξ.aemeasurable
    hξq.aemeasurable h_ci' h_id' fun u B hu hB ↦ ?_
  have hpre : (fun ω i ↦ D i ω) ⁻¹' Set.univ.pi B = ⋂ i : Fin n, D i ⁻¹' B i := by
    ext ω; simp [Set.mem_pi]
  have hq := h_query' u (Set.univ.pi B) hu (MeasurableSet.univ_pi hB)
  rw [hpre] at hq
  exact hq

/-- Standard-Borel Mathlib `iCondIndepFun` / `condDistrib` formulation of
`hasExchangeableDemos_of_condIndep_indepQuery` (`sec/setup.tex:179`,
`app/simplified.tex:211,427`). -/
theorem hasExchangeableDemos_of_condIndepFun_indepQuery [StandardBorelSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → Matrix (Fin n) (Fin d) ℝ} {x β : Ω → Fin d → ℝ}
    {ξ : Ω → Fin n → ℝ} {ξ_query : Ω → ℝ}
    (hx : Measurable x) (hβ : Measurable β)
    (hX : Measurable X) (hξ : Measurable ξ) (hξq : Measurable ξ_query)
    (h_ci : iCondIndepFun (MeasurableSpace.comap (fun ω ↦ (x ω, β ω)) inferInstance)
      (hx.prodMk hβ).comap_le (fun i ω ↦ demoPair (X ω) (β ω) (ξ ω) i) P)
    (h_cd : ∀ i j : Fin n,
      condDistrib (fun ω ↦ demoPair (X ω) (β ω) (ξ ω) i) (fun ω ↦ (x ω, β ω)) P =ᵐ[
        P.map (fun ω ↦ (x ω, β ω))]
        condDistrib (fun ω ↦ demoPair (X ω) (β ω) (ξ ω) j) (fun ω ↦ (x ω, β ω)) P)
    (h_indep_q : IndepFun ξ_query (fun ω ↦ (X ω, x ω, β ω, ξ ω)) P) :
    HasExchangeableDemos P X x β ξ ξ_query := by
  let D : Fin n → Ω → (Fin d → ℝ) × ℝ := fun i ω ↦ demoPair (X ω) (β ω) (ξ ω) i
  have hD_meas : ∀ i : Fin n, Measurable (D i) := fun i ↦
    (measurable_demoPair i).comp (hX.prodMk (hβ.prodMk hξ))
  have h_ci' : IsCondIndepFunFamily (xySigma x β) D P :=
    (isCondIndepFunFamily_iff_iCondIndepFun (hx.prodMk hβ).comap_le hD_meas).mpr h_ci
  have h_id' : ∀ i j : Fin n, CondIdentDistrib (D i) (D j) (xySigma x β) (xySigma x β) P := by
    intro i j
    rw [condIdentDistrib_def]
    refine ⟨(hD_meas i).aemeasurable, (hD_meas j).aemeasurable, fun B hB ↦ ?_⟩
    have hk := hx.prodMk hβ
    have hi := condDistrib_ae_eq_condExp (μ := P) hk (hD_meas i) hB
    have hj := condDistrib_ae_eq_condExp (μ := P) hk (hD_meas j) hB
    have hcd_ae := ae_of_ae_map hk.aemeasurable (h_cd i j)
    filter_upwards [hi, hj, hcd_ae] with ω hωi hωj hcd
    rw [← hωi, ← hωj, hcd]
  exact hasExchangeableDemos_of_condIndep_indepQuery hx hβ hX.aemeasurable hξ.aemeasurable
    hξq.aemeasurable h_ci' h_id' h_indep_q

/-! ### 3. Gaussian verification of Assumptions 1 and 2 -/

/-- Any random triple `(X, x, β)` whose stacked coordinate vector follows a centered multivariate
Gaussian law `multivariateGaussian 0 S` satisfies `HasZeroOddDataMoments`. -/
theorem hasZeroOddDataMoments_of_hasLaw_multivariateGaussian
    {P : Measure Ω} {X : Ω → Matrix (Fin n) (Fin d) ℝ} {x β : Ω → Fin d → ℝ}
    {S : Matrix (DataCoordIdx n d) (DataCoordIdx n d) ℝ}
    (h_law : HasLaw (fun ω ↦ WithLp.toLp 2 (dataCoord (X ω) (x ω) (β ω)))
      (multivariateGaussian 0 S) P) :
    HasZeroOddDataMoments P X x β := by
  classical
  let Z : Ω → EuclideanSpace ℝ (DataCoordIdx n d) :=
    fun ω ↦ WithLp.toLp 2 (dataCoord (X ω) (x ω) (β ω))
  refine ⟨fun k idx ↦ ?_, fun k idx hodd ↦ ?_⟩
  · have hint_law : Integrable (fun z : EuclideanSpace ℝ (DataCoordIdx n d) ↦
        ∏ r : Fin k, (EuclideanSpace.proj (idx r) : StrongDual ℝ _) z)
        (multivariateGaussian 0 S) := by
      simpa using IsGaussian.integrable_prod_clm (multivariateGaussian 0 S)
        (Finset.univ : Finset (Fin k)) (fun r ↦ EuclideanSpace.proj (idx r)) 0
    exact h_law.integrable_comp hint_law
  · have hm : Measurable (fun z : EuclideanSpace ℝ (DataCoordIdx n d) ↦
        ∏ r : Fin k, (EuclideanSpace.proj (idx r) : StrongDual ℝ _) z) := by fun_prop
    rw [show (fun ω ↦ ∏ r : Fin k, dataCoord (X ω) (x ω) (β ω) (idx r)) =
        (fun z : EuclideanSpace ℝ (DataCoordIdx n d) ↦
          ∏ r : Fin k, (EuclideanSpace.proj (idx r) : StrongDual ℝ _) z) ∘ Z from rfl,
      h_law.integral_comp hm.aestronglyMeasurable]
    have h0 := IsGaussian.integral_prod_pow_sub_dual_eq_zero_of_odd (multivariateGaussian 0 S)
      (Finset.univ : Finset (Fin k)) (fun r ↦ EuclideanSpace.proj (idx r)) (fun _ ↦ 1)
      (by simpa using hodd)
    have hmean (r : Fin k) :
        (multivariateGaussian 0 S)[(EuclideanSpace.proj (idx r) :
          StrongDual ℝ (EuclideanSpace ℝ (DataCoordIdx n d)))] = 0 := by
      rw [IsGaussian.integral_dual, integral_id_multivariateGaussian, map_zero]
    simpa [hmean] using h0

/-- Any `(n + 1)`-tuple of independent centered Gaussian noise variables with variance `σ^2`
has all finite monomial products integrable and all odd-degree noise monomial moments zero. -/
theorem hasZeroOddNoiseMoments_of_hasLaw_pi
    {P : Measure Ω} {ξ : Ω → Fin n → ℝ} {ξ_query : Ω → ℝ} {σ : ℝ}
    (h_law : HasLaw (fun ω ↦ noiseCoord (ξ ω) (ξ_query ω))
      (Measure.pi fun _ : Fin (n + 1) ↦ gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩) P) :
    (∀ (k : ℕ) (idx : Fin k → Fin (n + 1)),
      Integrable (fun ω ↦ ∏ r : Fin k, noiseCoord (ξ ω) (ξ_query ω) (idx r)) P) ∧
    (∀ (k : ℕ) (idx : Fin k → Fin (n + 1)), Odd k →
      ∫ ω, (∏ r : Fin k, noiseCoord (ξ ω) (ξ_query ω) (idx r)) ∂P = 0) := by
  classical
  let v : ℝ≥0 := ⟨σ ^ 2, sq_nonneg σ⟩
  let ν : Measure (Fin (n + 1) → ℝ) := Measure.pi fun _ : Fin (n + 1) ↦ gaussianReal 0 v
  have hint_m (m : Fin (n + 1) → ℕ) :
      Integrable (fun y : Fin (n + 1) → ℝ ↦ ∏ i : Fin (n + 1), (y i) ^ (m i)) ν := by
    refine Integrable.fintype_prod (f := fun i u ↦ u ^ (m i)) fun i ↦ ?_
    simpa using IsGaussian.integrable_prod_clm (gaussianReal 0 v)
      (Finset.univ : Finset (Fin (m i))) (fun _ ↦ ContinuousLinearMap.id ℝ ℝ) 0
  have hzero_m (m : Fin (n + 1) → ℕ) (hm : Odd (∑ i : Fin (n + 1), m i)) :
      (∫ y : Fin (n + 1) → ℝ, ∏ i : Fin (n + 1), (y i) ^ (m i) ∂ν) = 0 := by
    rw [integral_fintype_prod_eq_prod (f := fun i u ↦ u ^ (m i))]
    obtain ⟨i, _, hi⟩ : ∃ i ∈ (Finset.univ : Finset (Fin (n + 1))), Odd (m i) := by
      by_contra hall
      push Not at hall
      exact (Nat.not_odd_iff_even.mpr (Finset.even_sum m hall)) hm
    obtain ⟨t, ht⟩ := hi
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    have hgauss := TauCeti.Probability.centralMoment_id_two_mul_add_one_gaussianReal 0 v t
    simpa [centralMoment, integral_id_gaussianReal, ht] using hgauss
  refine ⟨fun k idx ↦ ?_, fun k idx hodd ↦ ?_⟩
  · obtain ⟨m, _, hm⟩ := fin_prod_eq_univ_prod_pow idx
    have heq : (fun ω ↦ ∏ r : Fin k, noiseCoord (ξ ω) (ξ_query ω) (idx r)) =
        (fun y : Fin (n + 1) → ℝ ↦ ∏ i : Fin (n + 1), (y i) ^ (m i)) ∘
          (fun ω ↦ noiseCoord (ξ ω) (ξ_query ω)) :=
      funext fun ω ↦ hm (noiseCoord (ξ ω) (ξ_query ω))
    rw [heq]
    exact h_law.integrable_comp (hint_m m)
  · obtain ⟨m, hsum, hm⟩ := fin_prod_eq_univ_prod_pow idx
    have heq : (fun ω ↦ ∏ r : Fin k, noiseCoord (ξ ω) (ξ_query ω) (idx r)) =
        (fun y : Fin (n + 1) → ℝ ↦ ∏ i : Fin (n + 1), (y i) ^ (m i)) ∘
          (fun ω ↦ noiseCoord (ξ ω) (ξ_query ω)) :=
      funext fun ω ↦ hm (noiseCoord (ξ ω) (ξ_query ω))
    have hmeas : Measurable (fun y : Fin (n + 1) → ℝ ↦ ∏ i : Fin (n + 1), (y i) ^ (m i)) :=
      Finset.measurable_prod Finset.univ fun i _ ↦ (measurable_pi_apply i).pow_const (m i)
    rw [heq, h_law.integral_comp hmeas.aestronglyMeasurable]
    exact hzero_m m (hsum.symm ▸ hodd)

/-! ### 4. Noise-data integrability and moment factorization -/

private lemma measurable_noiseCoord_apply (r : Fin (n + 1)) :
    Measurable (fun p : (Fin n → ℝ) × ℝ ↦ noiseCoord p.1 p.2 r) := by
  refine Fin.lastCases (by simp only [noiseCoord_last]; exact measurable_snd) (fun i ↦ ?_) r
  simp only [noiseCoord_castSucc]; exact (measurable_pi_apply i).comp measurable_fst

private lemma measurable_dataCoord_apply (u : DataCoordIdx n d) :
    Measurable (fun q : Matrix (Fin n) (Fin d) ℝ × (Fin d → ℝ) × (Fin d → ℝ) ↦
      dataCoord q.1 q.2.1 q.2.2 u) := by
  rcases u with ⟨i, k⟩ | (k | k)
  · change Measurable (fun q : (Fin n → Fin d → ℝ) × (Fin d → ℝ) × (Fin d → ℝ) ↦ q.1 i k)
    exact (measurable_pi_apply k).comp ((measurable_pi_apply i).comp measurable_fst)
  · exact (measurable_pi_apply k).comp (measurable_fst.comp measurable_snd)
  · exact (measurable_pi_apply k).comp (measurable_snd.comp measurable_snd)

private lemma indepFun_noiseCoord_prod_dataCoord_prod
    {P : Measure Ω} {X : Ω → Matrix (Fin n) (Fin d) ℝ} {x β : Ω → Fin d → ℝ}
    {ξ : Ω → Fin n → ℝ} {ξ_query : Ω → ℝ}
    (hind : IndepFun (fun ω ↦ (ξ ω, ξ_query ω)) (fun ω ↦ (X ω, x ω, β ω)) P)
    {l k : ℕ} (idx_ξ : Fin l → Fin (n + 1)) (idx_d : Fin k → DataCoordIdx n d) :
    IndepFun (fun ω ↦ ∏ r : Fin l, noiseCoord (ξ ω) (ξ_query ω) (idx_ξ r))
      (fun ω ↦ ∏ s : Fin k, dataCoord (X ω) (x ω) (β ω) (idx_d s)) P :=
  hind.comp (Finset.measurable_prod Finset.univ fun r _ ↦ measurable_noiseCoord_apply (idx_ξ r))
    (Finset.measurable_prod Finset.univ fun s _ ↦ measurable_dataCoord_apply (idx_d s))

/-- Under `HasDataMoments` and `HasIndependentZeroOddNoise`, the product of any noise monomial of
degree `l` and any data monomial of degree `k` is integrable and its expectation factors. -/
theorem integrable_and_integral_noiseCoord_prod_mul_dataCoord_prod
    {P : Measure Ω} {X : Ω → Matrix (Fin n) (Fin d) ℝ} {x β : Ω → Fin d → ℝ}
    {ξ : Ω → Fin n → ℝ} {ξ_query : Ω → ℝ}
    (h_int : HasDataMoments P X x β)
    (h_noise : HasIndependentZeroOddNoise P X x β ξ ξ_query)
    {l k : ℕ} (idx_ξ : Fin l → Fin (n + 1)) (idx_d : Fin k → DataCoordIdx n d) :
    Integrable (fun ω ↦
      (∏ r : Fin l, noiseCoord (ξ ω) (ξ_query ω) (idx_ξ r)) *
        (∏ s : Fin k, dataCoord (X ω) (x ω) (β ω) (idx_d s))) P ∧
    (∫ ω, (∏ r : Fin l, noiseCoord (ξ ω) (ξ_query ω) (idx_ξ r)) *
        (∏ s : Fin k, dataCoord (X ω) (x ω) (β ω) (idx_d s)) ∂P =
      (∫ ω, ∏ r : Fin l, noiseCoord (ξ ω) (ξ_query ω) (idx_ξ r) ∂P) *
        (∫ ω, ∏ s : Fin k, dataCoord (X ω) (x ω) (β ω) (idx_d s) ∂P)) := by
  have hind := indepFun_noiseCoord_prod_dataCoord_prod h_noise.1 idx_ξ idx_d
  have h_int_ξ := h_noise.2.2.1 l idx_ξ; have h_int_d := h_int k idx_d
  exact ⟨hind.integrable_mul h_int_ξ h_int_d,
    hind.integral_fun_mul_eq_mul_integral h_int_ξ.aestronglyMeasurable h_int_d.aestronglyMeasurable⟩

end Risks

end Papers.arxiv_2407_10005
