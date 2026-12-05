module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dingcheng Luo, Joshua Chen, Peng Chen, Omar
   Ghattas, "Gaussian mixture Taylor approximations of risk measures constrained by PDEs with
   Gaussian random field inputs", arXiv:2408.06615 (v1), https://arxiv.org/abs/2408.06615.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Papers.arxiv_2408_06615.Defs
public import TauCeti.Analysis.Calculus.Morse.Linearization
import PaperLib.Probability.ExtremeValue.MaxStability
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Function.EssSup
import Mathlib.Probability.Distributions.Gaussian.Fernique
import TauCeti.Probability.Distributions.Uniform.Finite

/-!
# Empirical SAA CVaR Estimators and Section 2 CVaR Boundary Identities

Formalizes the single-Gaussian and Gaussian-mixture quadratic sample-average approximation (SAA)
CVaR estimators from Sections 3.1.1 and 3.1.2 together with the Section 2 CVaR boundary behaviors
at $\alpha = 0$ and as $\alpha \to 1^-$ for `arXiv:2408.06615v1`, including smooth genuine-carrier
counterexamples to two literal source displays:

1. In Section 3.1.1 (`taylorgm_main.tex:332`), the printed single-Gaussian SAA CVaR objective omits
   $(1 - \alpha)^{-1}$, causing its infimum to collapse to the sample mean for every $\alpha$.
2. In Section 2 (`taylorgm_main.tex:124`), the printed worst-case identity
   $\mathrm{CVaR}_1[Q] = \|Q\|_{L^\infty(\nu)}$ fails for signed or negative quantities of interest
   (where the limit as $\alpha \to 1^-$ is the essential supremum $\mathrm{ess\,sup}_\nu Q <
   0 \le \|Q\|_{L^\infty(\nu)}$, and literal evaluation at $\alpha = 1$ divides by $1 - 1 = 0$).

## Main declarations

* `Papers.«arxiv-2408.06615».saaCVaRObj_eq_rockafellarUryasevObj`,
  `Papers.«arxiv-2408.06615».saaCVaR_eq_expectedShortfall`,
  `Papers.«arxiv-2408.06615».isLeast_range_saaCVaRObj`:
  empirical-measure Rockafellar–Uryasev equivalence and attainment for `saaCVaR`.
* `Papers.«arxiv-2408.06615».mixtureSaaCVaRObj_eq_rockafellarUryasevObj`,
  `Papers.«arxiv-2408.06615».mixtureSaaCVaR_eq_expectedShortfall`,
  `Papers.«arxiv-2408.06615».isLeast_range_mixtureSaaCVaRObj`:
  empirical-mixture Rockafellar–Uryasev equivalence and attainment for `mixtureSaaCVaR`.
* `Papers.«arxiv-2408.06615».isLeast_range_saaCVaRObjLiteral`,
  `Papers.«arxiv-2408.06615».saaCVaRLiteral_eq_mean`,
  `Papers.«arxiv-2408.06615».exists_counterexample_literal_saaCVaR`:
  collapse of literal `saaCVaRLiteral` to the sample mean and smooth counterexample.
* `Papers.«arxiv-2408.06615».rvExpectedShortfall_zero_eq_integral`,
  `Papers.«arxiv-2408.06615».tendsto_rvExpectedShortfall_nhdsLT_one_essSup`,
  `Papers.«arxiv-2408.06615».tendsto_rvExpectedShortfall_nhdsLT_one_eLpNorm`,
  `Papers.«arxiv-2408.06615».tendsto_rvExpectedShortfall_nhdsLT_one_atTop`,
  `Papers.«arxiv-2408.06615».exists_counterexample_cvar_one_ne_eLpNorm`:
  Section 2 boundary identities at $\alpha = 0$ and $\alpha \to 1^-$ and negative-QoI
  counterexample.

## Source correspondence

* `taylorgm_main.tex` Section 2 (`\label{eq:cvar_min}`, `\label{eq:cvar}`, lines 108–125) and
  Section 3.1 (lines 330–334; `\label{eq:cvar_quaDix}`, lines 381–386) of `arXiv:2408.06615v1`.

## Formalization notes

* Section 3.1.1 (`taylorgm_main.tex:332`) omits $(1 - \alpha)^{-1}$ in the single-Gaussian SAA
  CVaR minimization; repaired in `saaCVaRObj`/`saaCVaR` and refuted for literal `saaCVaRLiteral`
  in `saaCVaRLiteral_eq_mean` and `exists_counterexample_literal_saaCVaR`.
* Section 2 (`taylorgm_main.tex:124`) states $\mathrm{CVaR}_1[Q] = \|Q\|_{L^\infty(\nu)}$, which
  holds in the $\alpha \to 1^-$ limit for a.e.-nonnegative essentially bounded $Q$
  (`tendsto_rvExpectedShortfall_nhdsLT_one_eLpNorm`) and in general yields $\mathrm{ess\,sup}
  Q$ (`tendsto_rvExpectedShortfall_nhdsLT_one_essSup`), but fails for negative/signed $Q$
  (`exists_counterexample_cvar_one_ne_eLpNorm`). See `Papers/arxiv-2408.06615/README.md`
  (`## Formalization Notes`).
-/

public section

noncomputable section

namespace Papers.arxiv_2408_06615

open Convexity Filter MeasureTheory ProbabilityTheory Real Set Topology
open scoped BigOperators ENNReal Matrix MatrixOrder NNReal RealInnerProductSpace

/-! ### Section 3.1: Empirical single-Gaussian and Gaussian-mixture quadratic SAA CVaR -/

section EmpiricalSAACVaR

private lemma isProbabilityMeasure_empirical {M : ℕ} [NeZero M] (q : Fin M → ℝ) :
    IsProbabilityMeasure ((uniformOn (Set.univ : Set (Fin M))).map q) := by
  have hunif : IsProbabilityMeasure (uniformOn (Set.univ : Set (Fin M))) :=
    ProbabilityTheory.isProbabilityMeasure_uniformOn Set.finite_univ Set.univ_nonempty
  exact (Measure.isProbabilityMeasure_map_iff
    (Measurable.of_discrete (f := q)).aemeasurable).mpr hunif

private lemma integrable_id_empirical {M : ℕ} [NeZero M] (q : Fin M → ℝ) :
    Integrable id ((uniformOn (Set.univ : Set (Fin M))).map q) := by
  have hq_int : Integrable q (uniformOn (Set.univ : Set (Fin M))) := by
    have hunif : IsProbabilityMeasure (uniformOn (Set.univ : Set (Fin M))) :=
      ProbabilityTheory.isProbabilityMeasure_uniformOn Set.finite_univ Set.univ_nonempty
    exact Integrable.of_finite
  exact (integrable_map_measure aestronglyMeasurable_id
    (Measurable.of_discrete (f := q)).aemeasurable).mpr hq_int

/-- For scalar samples $q : \mathrm{Fin}\, M \to \mathbb{R}$, the repaired SAA CVaR objective
`saaCVaRObj α q t` equals `rockafellarUryasevObj` of the empirical distribution
`((uniformOn Set.univ).map q)`. -/
theorem saaCVaRObj_eq_rockafellarUryasevObj {M : ℕ} (α : ℝ) (q : Fin M → ℝ) (t : ℝ) :
    saaCVaRObj α q t = rockafellarUryasevObj ((uniformOn (Set.univ : Set (Fin M))).map q) α t := by
  have hcont : Continuous (fun x : ℝ ↦ max (x - t) 0) :=
    (continuous_id.sub continuous_const).max continuous_const
  rw [saaCVaRObj_apply, rockafellarUryasevObj_apply,
    integral_map (Measurable.of_discrete (f := q)).aemeasurable hcont.aestronglyMeasurable]
  congr 2
  rw [TauCeti.Probability.integral_uniformOn_univ (fun j : Fin M ↦ max (q j - t) 0),
    Fintype.card_fin, smul_eq_mul]

/-- For $\alpha \in (0, 1)$ and $M \ge 1$, the repaired single-Gaussian SAA CVaR estimator
`saaCVaR α q` equals `expectedShortfall` of the empirical measure of $q$. -/
theorem saaCVaR_eq_expectedShortfall {M : ℕ} [NeZero M] {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    (q : Fin M → ℝ) :
    saaCVaR α q = expectedShortfall ((uniformOn (Set.univ : Set (Fin M))).map q) α := by
  let _ := isProbabilityMeasure_empirical q
  have hleast := isLeast_range_rockafellarUryasevObj (integrable_id_empirical q) hα
  rw [saaCVaR_def, funext (saaCVaRObj_eq_rockafellarUryasevObj α q)]
  exact hleast.csInf_eq

/-- For $\alpha \in (0, 1)$ and $M \ge 1$, the variational infimum defining `saaCVaR α q` is
attained on $\mathbb{R}$. -/
theorem isLeast_range_saaCVaRObj {M : ℕ} [NeZero M] {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    (q : Fin M → ℝ) :
    IsLeast (Set.range (saaCVaRObj α q)) (saaCVaR α q) := by
  let _ := isProbabilityMeasure_empirical q
  rw [saaCVaR_eq_expectedShortfall hα q, funext (saaCVaRObj_eq_rockafellarUryasevObj α q)]
  exact isLeast_range_rockafellarUryasevObj (integrable_id_empirical q) hα

/-- For a Gaussian mixture with simplex weights $w$, component sample sizes $M_i \ge 1$, and
samples $q_{i,j}$, `mixtureSaaCVaRObj α p M q t` equals `rockafellarUryasevObj` of the weighted
empirical mixture $\sum_i w_i \, (\mathrm{uniformOn}_{\mathrm{Fin}\,M_i})_\# q_i$. -/
theorem mixtureSaaCVaRObj_eq_rockafellarUryasevObj {κ : Type*} [Fintype κ] (α : ℝ)
    (p : StdSimplex ℝ≥0 κ) (M : κ → ℕ) [∀ i, NeZero (M i)]
    (q : ∀ i : κ, Fin (M i) → ℝ) (t : ℝ) :
    mixtureSaaCVaRObj α p M q t =
      rockafellarUryasevObj
        (TauCeti.Probability.finiteMixtureMeasure p
          (fun i ↦ (uniformOn (Set.univ : Set (Fin (M i)))).map (q i))) α t := by
  let emp : κ → Measure ℝ := fun i ↦ (uniformOn (Set.univ : Set (Fin (M i)))).map (q i)
  have _ : ∀ i, IsProbabilityMeasure (emp i) := fun i ↦ isProbabilityMeasure_empirical (q i)
  have hcont : Continuous (fun x : ℝ ↦ max (x - t) 0) :=
    (continuous_id.sub continuous_const).max continuous_const
  have hmax_emp (i : κ) : Integrable (fun x : ℝ ↦ max (x - t) 0) (emp i) := by
    dsimp only [emp]
    rw [integrable_map_measure hcont.aestronglyMeasurable
      (Measurable.of_discrete (f := q i)).aemeasurable]
    have _ : IsProbabilityMeasure (uniformOn (Set.univ : Set (Fin (M i)))) :=
      ProbabilityTheory.isProbabilityMeasure_uniformOn Set.finite_univ Set.univ_nonempty
    exact Integrable.of_finite
  have hint_mix : Integrable (fun x : ℝ ↦ max (x - t) 0)
      (TauCeti.Probability.finiteMixtureMeasure p emp) :=
    TauCeti.Probability.integrable_finiteMixtureMeasure_iff.mpr fun i _ ↦ hmax_emp i
  rw [mixtureSaaCVaRObj_apply, rockafellarUryasevObj_apply,
    TauCeti.Probability.integral_finiteMixtureMeasure hint_mix]
  congr 2
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [smul_eq_mul]
  congr 1
  dsimp only [emp]
  rw [integral_map (Measurable.of_discrete (f := q i)).aemeasurable hcont.aestronglyMeasurable,
    TauCeti.Probability.integral_uniformOn_univ (fun j : Fin (M i) ↦ max (q i j - t) 0),
    Fintype.card_fin, smul_eq_mul]

/-- For $\alpha \in (0, 1)$ and $M_i \ge 1$, the mixture quadratic SAA CVaR estimator
`mixtureSaaCVaR α p M q` equals `expectedShortfall` of the weighted empirical mixture measure. -/
theorem mixtureSaaCVaR_eq_expectedShortfall {κ : Type*} [Fintype κ] {α : ℝ}
    (hα : α ∈ Set.Ioo (0 : ℝ) 1) (p : StdSimplex ℝ≥0 κ) (M : κ → ℕ) [∀ i, NeZero (M i)]
    (q : ∀ i : κ, Fin (M i) → ℝ) :
    mixtureSaaCVaR α p M q =
      expectedShortfall
        (TauCeti.Probability.finiteMixtureMeasure p
          (fun i ↦ (uniformOn (Set.univ : Set (Fin (M i)))).map (q i))) α := by
  let emp : κ → Measure ℝ := fun i ↦ (uniformOn (Set.univ : Set (Fin (M i)))).map (q i)
  have _ : ∀ i, IsProbabilityMeasure (emp i) := fun i ↦ isProbabilityMeasure_empirical (q i)
  have _ : IsProbabilityMeasure (TauCeti.Probability.finiteMixtureMeasure p emp) :=
    TauCeti.Probability.isProbabilityMeasure_finiteMixtureMeasure
  have hid : Integrable id (TauCeti.Probability.finiteMixtureMeasure p emp) :=
    TauCeti.Probability.integrable_finiteMixtureMeasure_iff.mpr fun i _ ↦
      integrable_id_empirical (q i)
  have hleast := isLeast_range_rockafellarUryasevObj hid hα
  rw [mixtureSaaCVaR_def, funext (mixtureSaaCVaRObj_eq_rockafellarUryasevObj α p M q)]
  exact hleast.csInf_eq

/-- For $\alpha \in (0, 1)$ and $M_i \ge 1$, the variational infimum defining `mixtureSaaCVaR`
is attained on $\mathbb{R}$. -/
theorem isLeast_range_mixtureSaaCVaRObj {κ : Type*} [Fintype κ] {α : ℝ}
    (hα : α ∈ Set.Ioo (0 : ℝ) 1) (p : StdSimplex ℝ≥0 κ) (M : κ → ℕ) [∀ i, NeZero (M i)]
    (q : ∀ i : κ, Fin (M i) → ℝ) :
    IsLeast (Set.range (mixtureSaaCVaRObj α p M q)) (mixtureSaaCVaR α p M q) := by
  let emp : κ → Measure ℝ := fun i ↦ (uniformOn (Set.univ : Set (Fin (M i)))).map (q i)
  have _ : ∀ i, IsProbabilityMeasure (emp i) := fun i ↦ isProbabilityMeasure_empirical (q i)
  have _ : IsProbabilityMeasure (TauCeti.Probability.finiteMixtureMeasure p emp) :=
    TauCeti.Probability.isProbabilityMeasure_finiteMixtureMeasure
  have hid : Integrable id (TauCeti.Probability.finiteMixtureMeasure p emp) :=
    TauCeti.Probability.integrable_finiteMixtureMeasure_iff.mpr fun i _ ↦
      integrable_id_empirical (q i)
  rw [mixtureSaaCVaR_eq_expectedShortfall hα p M q,
    funext (mixtureSaaCVaRObj_eq_rockafellarUryasevObj α p M q)]
  exact isLeast_range_rockafellarUryasevObj hid hα

/-- For any $M \ge 1$ and sample vector $q : \mathrm{Fin}\, M \to \mathbb{R}$, the literal
objective `saaCVaRObjLiteral q t = t + M⁻¹ ∑ j, max (q j - t) 0` attains its global minimum at
$t = \min_j q_j$, with minimum equal to the sample mean $M^{-1} \sum_j q_j$. -/
theorem isLeast_range_saaCVaRObjLiteral {M : ℕ} [NeZero M] (q : Fin M → ℝ) :
    IsLeast (Set.range (saaCVaRObjLiteral q)) ((M : ℝ)⁻¹ * ∑ j : Fin M, q j) := by
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (NeZero.pos M)
  let t₀ : ℝ := Finset.univ.inf' Finset.univ_nonempty q
  refine ⟨⟨t₀, ?_⟩, ?_⟩
  · have hmax (j : Fin M) : max (q j - t₀) 0 = q j - t₀ :=
      max_eq_left (sub_nonneg.mpr (Finset.inf'_le q (Finset.mem_univ j)))
    rw [saaCVaRObjLiteral_apply]
    simp_rw [hmax, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    field_simp [hM_pos.ne']
    ring
  · rintro _ ⟨t, rfl⟩
    rw [saaCVaRObjLiteral_apply]
    have hsum : (∑ j : Fin M, (q j - t)) ≤ ∑ j : Fin M, max (q j - t) 0 :=
      Finset.sum_le_sum fun j _ ↦ le_max_left _ _
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul] at hsum
    have hmul := mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hM_pos.le)
    rw [mul_sub, ← mul_assoc, inv_mul_cancel₀ hM_pos.ne', one_mul] at hmul
    linarith

/-- Without the factor $(1 - \alpha)^{-1}$, the literal infimum `saaCVaRLiteral q` equals the
sample mean $M^{-1}\sum_j q_j$ for every $M \ge 1$. -/
theorem saaCVaRLiteral_eq_mean {M : ℕ} [NeZero M] (q : Fin M → ℝ) :
    saaCVaRLiteral q = (M : ℝ)⁻¹ * ∑ j : Fin M, q j := by
  rw [saaCVaRLiteral_def]
  exact (isLeast_range_saaCVaRObjLiteral q).csInf_eq

/-- Smooth genuine-carrier counterexample showing why the literal SAA CVaR display in Section 3.1.1
(`taylorgm_main.tex:332`) requires the factor $(1 - \alpha)^{-1}$: on `EuclideanSpace ℝ (Fin 2)`
with $C = I_2$, $\bar{m} = 0$, $Q(m) = m_0$, generalized eigenpair $(\lambda_0, \phi_0) = (0, e_0)$,
$M = 2$, and two low-rank samples $q = (0, 2)$ drawn at $y^{(0)} = 0, y^{(1)} = (0, 2)$, at
confidence level $\alpha = 1/2 \in (0, 1)$ the literal objective yields $1$ whereas the true
$(1 - \alpha)^{-1}$-scaled SAA CVaR equals $2$. -/
theorem exists_counterexample_literal_saaCVaR :
    ∃ (C H2 : Matrix (Fin 2) (Fin 2) ℝ) (mBar g : EuclideanSpace ℝ (Fin 2))
      (lam : Fin 1 → ℝ) (φ : Fin 1 → EuclideanSpace ℝ (Fin 2))
      (Q : EuclideanSpace ℝ (Fin 2) → ℝ) (y : Fin 2 → Fin 2 → ℝ) (α : ℝ),
      let q : Fin 2 → ℝ := fun j ↦ lowRankQuadSampleRV Q mBar g C lam φ (y j)
      C.PosDef ∧ H2.IsSymm ∧ ContDiff ℝ 3 Q ∧
      g = gradient Q mBar ∧
      Matrix.toEuclideanCLM (𝕜 := ℝ) H2 = TauCeti.hessianOperator Q mBar ∧
      (∀ i j : Fin 1, ⟪φ i, Matrix.toEuclideanLin C⁻¹ (φ j)⟫ = if i = j then 1 else 0) ∧
      (∀ j : Fin 1, Matrix.toEuclideanLin H2 (φ j) = lam j • Matrix.toEuclideanLin C⁻¹ (φ j)) ∧
      α ∈ Set.Ioo (0 : ℝ) 1 ∧
      saaCVaRLiteral q < saaCVaR α q ∧
      saaCVaRLiteral q = 1 ∧ saaCVaR α q = 2 := by
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let Q : EuclideanSpace ℝ (Fin 2) → ℝ := fun m ↦ (innerSL ℝ e₀) m
  let y : Fin 2 → Fin 2 → ℝ := ![fun _ ↦ 0, fun _ ↦ 2]
  have hg : e₀ = gradient Q 0 := by
    apply ext_inner_right ℝ; intro v
    rw [inner_gradient_left, (innerSL ℝ e₀).fderiv, innerSL_apply_apply]
  have hH2 : Matrix.toEuclideanCLM (𝕜 := ℝ) (0 : Matrix (Fin 2) (Fin 2) ℝ) =
      TauCeti.hessianOperator Q 0 := by
    ext1 u; apply ext_inner_right ℝ; intro v
    have hfd : fderiv ℝ Q = fun _ ↦ innerSL ℝ e₀ := funext fun _ ↦ (innerSL ℝ e₀).fderiv
    rw [TauCeti.inner_hessianOperator_left, hfd, fderiv_const_apply]; simp
  have hinv : ∀ i j : Fin 1,
      ⟪(fun _ : Fin 1 ↦ e₀) i,
        Matrix.toEuclideanLin (1 : Matrix (Fin 2) (Fin 2) ℝ)⁻¹ ((fun _ : Fin 1 ↦ e₀) j)⟫ =
        if i = j then 1 else 0 := fun i j ↦ by
    fin_cases i; fin_cases j; simp [e₀]
  let q : Fin 2 → ℝ := fun j ↦ lowRankQuadSampleRV Q 0 e₀ 1 0 (fun _ ↦ e₀) (y j)
  have hq0 : q 0 = 0 := by simp [q, Q, y, e₀, lowRankQuadSampleRV_apply]
  have hq1 : q 1 = 2 := by simp [q, Q, y, e₀, lowRankQuadSampleRV_apply]
  have hlit : saaCVaRLiteral q = 1 := by
    rw [saaCVaRLiteral_eq_mean q, Fin.sum_univ_two, hq0, hq1]; norm_num
  have hrep : saaCVaR (1 / 2) q = 2 := by
    have hleast : IsLeast (Set.range (saaCVaRObj (1 / 2) q)) 2 := by
      refine ⟨⟨0, ?_⟩, ?_⟩
      · rw [saaCVaRObj_apply, Fin.sum_univ_two, hq0, hq1]; norm_num
      · rintro _ ⟨t, rfl⟩
        rw [saaCVaRObj_apply, Fin.sum_univ_two, hq0, hq1]
        have h1 : 0 ≤ max (-t) 0 := le_max_right _ _
        have h2 : 2 - t ≤ max (2 - t) 0 := le_max_left _ _
        have hmul : (1 - (1 / 2 : ℝ))⁻¹ * ((↑(2 : ℕ) : ℝ)⁻¹ *
            (max (0 - t) 0 + max (2 - t) 0)) = max (-t) 0 + max (2 - t) 0 := by
          norm_num; ring
        rw [hmul]; linarith
    rw [saaCVaR_def]
    exact hleast.csInf_eq
  refine ⟨1, 0, 0, e₀, 0, fun _ ↦ e₀, Q, y, 1 / 2, Matrix.PosDef.one, Matrix.isSymm_zero,
    (innerSL ℝ e₀).contDiff, hg, hH2, hinv, fun j ↦ by fin_cases j; simp, by norm_num,
    by linarith, hlit, hrep⟩

end EmpiricalSAACVaR

/-! ### Section 2: CVaR boundary identities at $\alpha = 0$ and $\alpha \to 1^-$ -/

section CVaRBoundaries

variable {E : Type*} [MeasurableSpace E]

/-- Section 2 boundary identity at $\alpha = 0$: $\mathrm{CVaR}_0[Q] = \mathbb{E}_\nu[Q]$. -/
theorem rvExpectedShortfall_zero_eq_integral (ν₀ : Measure E) [IsProbabilityMeasure ν₀]
    {Q : E → ℝ} (hQ : Integrable Q ν₀) :
    rvExpectedShortfall ν₀ 0 Q = ∫ m, Q m ∂ν₀ := by
  have _ : IsProbabilityMeasure (ν₀.map Q) :=
    (Measure.isProbabilityMeasure_map_iff hQ.aemeasurable).mpr inferInstance
  rw [rvExpectedShortfall_apply, ProbabilityTheory.expectedShortfall_zero]
  exact integral_map hQ.aemeasurable aestronglyMeasurable_id

private lemma cdf_map_lt_one_of_not_ae_le (ν₀ : Measure E) [IsProbabilityMeasure ν₀]
    {Q : E → ℝ} (hQ : Integrable Q ν₀) {x : ℝ} (hx : ¬ ∀ᵐ m ∂ν₀, Q m ≤ x) :
    cdf (ν₀.map Q) x < 1 := by
  have _ : IsProbabilityMeasure (ν₀.map Q) :=
    (Measure.isProbabilityMeasure_map_iff hQ.aemeasurable).mpr inferInstance
  refine lt_of_le_of_ne (cdf_le_one (ν₀.map Q) x) fun h1 ↦ hx ?_
  have hreal0 : (ν₀.map Q).real (Set.Ioi x) = 0 := by
    have hu : (ν₀.map Q).real (Set.Iic x ∪ Set.Ioi x) =
        (ν₀.map Q).real (Set.Iic x) + (ν₀.map Q).real (Set.Ioi x) :=
      measureReal_union (Set.Iic_disjoint_Ioi le_rfl) measurableSet_Ioi
    rw [Set.Iic_union_Ioi, probReal_univ, ← cdf_eq_real, h1] at hu
    linarith
  have hmeas0 : (ν₀.map Q) (Set.Ioi x) = 0 :=
    ((ENNReal.toReal_eq_zero_iff _).mp hreal0).resolve_right (measure_ne_top _ _)
  rw [Measure.map_apply_of_aemeasurable hQ.aemeasurable measurableSet_Ioi] at hmeas0
  rw [ae_iff]
  convert hmeas0 using 2
  ext m; simp

private lemma bddBelow_setOf_ae_le (ν₀ : Measure E) [IsProbabilityMeasure ν₀]
    {Q : E → ℝ} (hQ : Integrable Q ν₀) :
    BddBelow {a : ℝ | ν₀ {m | a < Q m} = 0} := by
  refine ⟨∫ m, Q m ∂ν₀, fun a ha ↦ ?_⟩
  have hae : ∀ᵐ m ∂ν₀, Q m ≤ a := by
    rw [ae_iff]
    simpa only [Set.mem_ofPred_eq, not_le] using ha
  simpa using integral_mono_ae hQ (integrable_const a) hae

private lemma ae_le_essSup_of_bdd (ν₀ : Measure E) {Q : E → ℝ}
    (hQ_bdd : ∃ c : ℝ, ∀ᵐ m ∂ν₀, Q m ≤ c) :
    ∀ᵐ m ∂ν₀, Q m ≤ essSup Q ν₀ := by
  rcases hQ_bdd with ⟨c, hc⟩
  exact ae_le_essSup (μ := ν₀) (f := Q) (⟨c, Filter.eventually_map.mpr hc⟩)

private lemma tendsto_quantile_nhdsLT_one_essSup (ν₀ : Measure E) [IsProbabilityMeasure ν₀]
    {Q : E → ℝ} (hQ : Integrable Q ν₀) (hQ_bdd : ∃ c : ℝ, ∀ᵐ m ∂ν₀, Q m ≤ c) :
    Tendsto (fun α : ℝ ↦ (ν₀.map Q).quantile α) (𝓝[<] 1) (𝓝 (essSup Q ν₀)) := by
  have _ : IsProbabilityMeasure (ν₀.map Q) :=
    (Measure.isProbabilityMeasure_map_iff hQ.aemeasurable).mpr inferInstance
  have hQ_ae : ∀ᵐ m ∂ν₀, Q m ≤ essSup Q ν₀ := ae_le_essSup_of_bdd ν₀ hQ_bdd
  have hmap_ae : ∀ᵐ y ∂(ν₀.map Q), y ≤ essSup Q ν₀ :=
    (ae_map_iff hQ.aemeasurable measurableSet_Iic).mpr hQ_ae
  have hlt : ∀ x : ℝ, x < essSup Q ν₀ → cdf (ν₀.map Q) x < 1 := fun x hx ↦ by
    refine cdf_map_lt_one_of_not_ae_le ν₀ hQ fun hae ↦ ?_
    have hmem : x ∈ {a : ℝ | ν₀ {m | a < Q m} = 0} := by
      have hae' : ν₀ {m | ¬ Q m ≤ x} = 0 := ae_iff.mp hae
      simpa only [Set.mem_ofPred_eq, not_le] using hae'
    have hle : essSup Q ν₀ ≤ x := by
      rw [essSup_eq_sInf]
      exact csInf_le (bddBelow_setOf_ae_le ν₀ hQ) hmem
    linarith
  have hlim := Measure.tendsto_quantile_nhdsLT_one_of_ae_le_of_cdf_lt_one (ν₀.map Q) hmap_ae hlt
  exact EReal.tendsto_coe.mp hlim

private lemma rvExpectedShortfall_le_essSup (ν₀ : Measure E) [IsProbabilityMeasure ν₀]
    {Q : E → ℝ} (hQ : Integrable Q ν₀) (hQ_bdd : ∃ c : ℝ, ∀ᵐ m ∂ν₀, Q m ≤ c)
    {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    rvExpectedShortfall ν₀ α Q ≤ essSup Q ν₀ := by
  have _ : IsProbabilityMeasure (ν₀.map Q) :=
    (Measure.isProbabilityMeasure_map_iff hQ.aemeasurable).mpr inferInstance
  have hQ_ae : ∀ᵐ m ∂ν₀, Q m ≤ essSup Q ν₀ := ae_le_essSup_of_bdd ν₀ hQ_bdd
  have hmap_ae : ∀ᵐ y ∂(ν₀.map Q), y ≤ essSup Q ν₀ :=
    (ae_map_iff hQ.aemeasurable measurableSet_Iic).mpr hQ_ae
  have hcdf1 : cdf (ν₀.map Q) (essSup Q ν₀) = 1 :=
    Measure.cdf_eq_one_of_ae_le (ν₀.map Q) hmap_ae
  have hq_le : ∀ u ∈ Set.Ioo α 1, (ν₀.map Q).quantile u ≤ essSup Q ν₀ := fun u hu ↦
    (Measure.quantile_le_iff _ (hα.1.trans hu.1) hu.2).mpr (hcdf1.symm ▸ hu.2.le)
  have h1α : 0 < 1 - α := sub_pos.mpr hα.2
  have hq_int : IntegrableOn (fun u ↦ (ν₀.map Q).quantile u) (Set.Ioo α 1) volume := by
    have hid : Integrable id (ν₀.map Q) :=
      (integrable_map_measure aestronglyMeasurable_id hQ.aemeasurable).mpr hQ
    exact ((Measure.integrableOn_quantile_iff (ν₀.map Q)).mpr hid).mono_set
      (Set.Ioo_subset_Ioo hα.1.le le_rfl)
  rw [rvExpectedShortfall_apply, expectedShortfall_apply, inv_mul_le_iff₀ h1α]
  refine (setIntegral_mono_on hq_int (integrableOn_const (by simp)) measurableSet_Ioo
    hq_le).trans_eq ?_
  rw [setIntegral_const, Measure.real, Real.volume_Ioo, ENNReal.toReal_ofReal h1α.le, smul_eq_mul]

/-- Section 2 boundary limit as $\alpha \to 1^-$ for essentially upper-bounded integrable $Q$:
$\lim_{\alpha \to 1^-} \mathrm{CVaR}_\alpha[Q] = \mathrm{ess\,sup}_\nu Q$. -/
theorem tendsto_rvExpectedShortfall_nhdsLT_one_essSup (ν₀ : Measure E) [IsProbabilityMeasure ν₀]
    {Q : E → ℝ} (hQ : Integrable Q ν₀) (hQ_bdd : ∃ c : ℝ, ∀ᵐ m ∂ν₀, Q m ≤ c) :
    Tendsto (fun α : ℝ ↦ rvExpectedShortfall ν₀ α Q) (𝓝[<] 1) (𝓝 (essSup Q ν₀)) := by
  have _ : IsProbabilityMeasure (ν₀.map Q) :=
    (Measure.isProbabilityMeasure_map_iff hQ.aemeasurable).mpr inferInstance
  have hid : Integrable id (ν₀.map Q) :=
    (integrable_map_measure aestronglyMeasurable_id hQ.aemeasurable).mpr hQ
  have hIoo : Set.Ioo (0 : ℝ) 1 ∈ 𝓝[<] (1 : ℝ) := Ioo_mem_nhdsLT (zero_lt_one' ℝ)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (tendsto_quantile_nhdsLT_one_essSup ν₀ hQ hQ_bdd) tendsto_const_nhds ?_ ?_
  · filter_upwards [hIoo] with α hα
    rw [rvExpectedShortfall_apply, ← valueAtRisk_apply]
    exact valueAtRisk_le_expectedShortfall hid hα
  · filter_upwards [hIoo] with α hα
    exact rvExpectedShortfall_le_essSup ν₀ hQ hQ_bdd hα

/-- Under nonnegativity $Q \ge 0$ a.e. and essential upper boundedness, the essential supremum
coincides with $\|Q\|_{L^\infty(\nu)}$, so
$\lim_{\alpha \to 1^-} \mathrm{CVaR}_\alpha[Q] = \|Q\|_{L^\infty(\nu)}$. -/
theorem tendsto_rvExpectedShortfall_nhdsLT_one_eLpNorm (ν₀ : Measure E) [IsProbabilityMeasure ν₀]
    {Q : E → ℝ} (hQ : Integrable Q ν₀) (hQ_nn : ∀ᵐ m ∂ν₀, 0 ≤ Q m)
    (hQ_bdd : ∃ c : ℝ, ∀ᵐ m ∂ν₀, Q m ≤ c) :
    Tendsto (fun α : ℝ ↦ rvExpectedShortfall ν₀ α Q) (𝓝[<] 1)
      (𝓝 (eLpNorm Q ∞ ν₀).toReal) := by
  suffices h : essSup Q ν₀ = (eLpNorm Q ∞ ν₀).toReal by
    rw [← h]; exact tendsto_rvExpectedShortfall_nhdsLT_one_essSup ν₀ hQ hQ_bdd
  have htop : eLpNorm Q ∞ ν₀ = eLpNormEssSup Q ν₀ := eLpNorm_exponent_top hQ.aestronglyMeasurable
  rcases hQ_bdd with ⟨c, hc⟩
  have hM_lt : eLpNorm Q ∞ ν₀ < ⊤ := by
    rw [htop]
    refine (eLpNormEssSup_le_of_ae_bound (C := max c 0) ?_).trans_lt ENNReal.coe_lt_top
    filter_upwards [hQ_nn, hc] with m hm0 hmc
    rw [Real.norm_of_nonneg hm0]
    exact le_trans hmc (le_max_left c 0)
  have hQ_ae_ess : ∀ᵐ m ∂ν₀, Q m ≤ essSup Q ν₀ := ae_le_essSup_of_bdd ν₀ ⟨c, hc⟩
  have hess_nn : 0 ≤ essSup Q ν₀ := by
    have hboth : ∀ᵐ m ∂ν₀, 0 ≤ Q m ∧ Q m ≤ essSup Q ν₀ := hQ_nn.and hQ_ae_ess
    obtain ⟨m, hm0, hm1⟩ := hboth.exists
    linarith
  have hle1 : essSup Q ν₀ ≤ (eLpNorm Q ∞ ν₀).toReal := by
    have hmem : (eLpNorm Q ∞ ν₀).toReal ∈ {a : ℝ | ν₀ {m | a < Q m} = 0} := by
      have hae : ∀ᵐ m ∂ν₀, Q m ≤ (eLpNorm Q ∞ ν₀).toReal := by
        filter_upwards [ae_le_eLpNormEssSup (f := Q) (μ := ν₀)] with m hm
        rw [← htop] at hm
        have hm' := ENNReal.toReal_mono hM_lt.ne hm
        rw [← ofReal_norm, ENNReal.toReal_ofReal (norm_nonneg _), Real.norm_eq_abs] at hm'
        exact (le_abs_self _).trans hm'
      have hae' : ν₀ {m | ¬ Q m ≤ (eLpNorm Q ∞ ν₀).toReal} = 0 := ae_iff.mp hae
      simpa only [Set.mem_ofPred_eq, not_le] using hae'
    rw [essSup_eq_sInf]
    exact csInf_le (bddBelow_setOf_ae_le ν₀ hQ) hmem
  have hle2 : (eLpNorm Q ∞ ν₀).toReal ≤ essSup Q ν₀ := by
    rw [htop]
    have hsup : eLpNormEssSup Q ν₀ ≤ ENNReal.ofReal (essSup Q ν₀) := by
      refine eLpNormEssSup_le_of_ae_bound ?_
      filter_upwards [hQ_nn, hQ_ae_ess] with m hm0 hm1
      rwa [Real.norm_of_nonneg hm0]
    exact (ENNReal.toReal_mono ENNReal.ofReal_lt_top.ne hsup).trans_eq
      (ENNReal.toReal_ofReal hess_nn)
  exact le_antisymm hle1 hle2

/-- When $Q$ is not essentially bounded above under $\nu_0$, $\mathrm{CVaR}_\alpha[Q] \to +\infty$
as $\alpha \to 1^-$. -/
theorem tendsto_rvExpectedShortfall_nhdsLT_one_atTop (ν₀ : Measure E) [IsProbabilityMeasure ν₀]
    {Q : E → ℝ} (hQ : Integrable Q ν₀) (hQ_unbdd : ¬ ∃ c : ℝ, ∀ᵐ m ∂ν₀, Q m ≤ c) :
    Tendsto (fun α : ℝ ↦ rvExpectedShortfall ν₀ α Q) (𝓝[<] 1) atTop := by
  have _ : IsProbabilityMeasure (ν₀.map Q) :=
    (Measure.isProbabilityMeasure_map_iff hQ.aemeasurable).mpr inferInstance
  have hid : Integrable id (ν₀.map Q) :=
    (integrable_map_measure aestronglyMeasurable_id hQ.aemeasurable).mpr hQ
  have hlt : ∀ x : ℝ, cdf (ν₀.map Q) x < 1 := fun x ↦
    cdf_map_lt_one_of_not_ae_le ν₀ hQ fun hx ↦ hQ_unbdd ⟨x, hx⟩
  have hq : Tendsto (fun α : ℝ ↦ (ν₀.map Q).quantile α) (𝓝[<] 1) atTop :=
    EReal.tendsto_coe_nhds_top_iff.mp (Measure.tendsto_quantile_nhdsLT_one_of_cdf_lt_one _ hlt)
  refine tendsto_atTop_mono' _ ?_ hq
  filter_upwards [Ioo_mem_nhdsLT (zero_lt_one' ℝ)] with α hα
  rw [rvExpectedShortfall_apply, ← valueAtRisk_apply]
  exact valueAtRisk_le_expectedShortfall hid hα

/-- Smooth genuine-carrier counterexample to the literal Section 2 identity
$\mathrm{CVaR}_1[Q] = \|Q\|_{L^\infty(\nu)}$ (`taylorgm_main.tex:124`) for signed/negative QoIs:
on `EuclideanSpace ℝ (Fin 2)` with $\nu = \mathcal{N}(0, I_2)$ and $Q(m) = -2 + \cos(m_0) \in
[-3, -1]$, for every $\alpha \in [0, 1)$, $\mathrm{CVaR}_\alpha[Q] \le -1 < 0 < 1 \le
\|Q\|_{L^\infty(\nu)}$, so $\lim_{\alpha \to 1^-} \mathrm{CVaR}_\alpha[Q] = \mathrm{ess\,sup}
Q \ne \|Q\|_{L^\infty(\nu)}$, and direct evaluation at $\alpha = 1$ gives $0 \ne
\mathrm{ess\,sup} Q$. -/
theorem exists_counterexample_cvar_one_ne_eLpNorm :
    ∃ (C : Matrix (Fin 2) (Fin 2) ℝ) (Q : EuclideanSpace ℝ (Fin 2) → ℝ),
      let ν := multivariateGaussian 0 C
      C.PosDef ∧ ContDiff ℝ 3 Q ∧ Integrable Q ν ∧
      (∀ α ∈ Set.Ico (0 : ℝ) 1, rvExpectedShortfall ν α Q ≤ -1) ∧
      (1 : ℝ) ≤ (eLpNorm Q ∞ ν).toReal ∧
      (∀ α ∈ Set.Ico (0 : ℝ) 1, rvExpectedShortfall ν α Q < (eLpNorm Q ∞ ν).toReal) ∧
      essSup Q ν ≤ -1 ∧ essSup Q ν ≠ (eLpNorm Q ∞ ν).toReal ∧
      rvExpectedShortfall ν 1 Q ≠ essSup Q ν := by
  let C : Matrix (Fin 2) (Fin 2) ℝ := 1
  let p₀ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 0
  let Q : EuclideanSpace ℝ (Fin 2) → ℝ := fun m ↦ -2 + Real.cos (m 0)
  let ν := multivariateGaussian (0 : EuclideanSpace ℝ (Fin 2)) C
  have hQ_cd : ContDiff ℝ 3 Q := by
    have hcos : ContDiff ℝ 3 (fun m ↦ Real.cos (p₀ m)) := Real.contDiff_cos.comp p₀.contDiff
    exact contDiff_const.add hcos
  have hQ_le : ∀ m, Q m ≤ -1 := fun m ↦ by linarith [Real.cos_le_one (m 0)]
  have hQ_ge : ∀ m, -3 ≤ Q m := fun m ↦ by linarith [Real.neg_one_le_cos (m 0)]
  have hQ_abs : ∀ m, |Q m| ≤ 3 := fun m ↦ abs_le.mpr ⟨hQ_ge m, by linarith [hQ_le m]⟩
  have hQ_int : Integrable Q ν :=
    Integrable.of_bound hQ_cd.continuous.aestronglyMeasurable 3
      (ae_of_all _ fun m ↦ by simpa [Real.norm_eq_abs] using hQ_abs m)
  have hcvar_le : ∀ α ∈ Set.Ico (0 : ℝ) 1, rvExpectedShortfall ν α Q ≤ -1 := by
    intro α hα
    rcases eq_or_lt_of_le hα.1 with rfl | hα0
    · rw [rvExpectedShortfall_zero_eq_integral ν hQ_int]
      simpa using integral_mono_ae hQ_int (integrable_const (-1 : ℝ)) (ae_of_all _ hQ_le)
    · have _ : IsProbabilityMeasure (ν.map Q) :=
        (Measure.isProbabilityMeasure_map_iff hQ_int.aemeasurable).mpr inferInstance
      have hid : Integrable id (ν.map Q) :=
        (integrable_map_measure aestronglyMeasurable_id hQ_int.aemeasurable).mpr hQ_int
      have hru := expectedShortfall_le_rockafellarUryasevObj hid ⟨hα0, hα.2⟩ (-1 : ℝ)
      rw [← rvExpectedShortfall_apply, rockafellarUryasevObj_apply,
        integral_map hQ_int.aemeasurable (Continuous.aestronglyMeasurable (by fun_prop))] at hru
      have hmax0 : ∀ m, max (Q m - (-1)) 0 = 0 := fun m ↦ max_eq_right (by linarith [hQ_le m])
      simp_rw [hmax0] at hru
      simpa using hru
  have hnorm_ge1 : (1 : ℝ) ≤ (eLpNorm Q ∞ ν).toReal := by
    have htop : eLpNorm Q ∞ ν = eLpNormEssSup Q ν :=
      eLpNorm_exponent_top hQ_cd.continuous.aestronglyMeasurable
    have hlt : eLpNorm Q ∞ ν < ⊤ := by
      rw [htop]
      exact (eLpNormEssSup_le_of_ae_bound (ae_of_all _ fun m ↦ by
        simpa [Real.norm_eq_abs] using hQ_abs m)).trans_lt ENNReal.coe_lt_top
    have h1_le : (eLpNorm (fun _ : EuclideanSpace ℝ (Fin 2) ↦ (1 : ℝ)) ∞ ν) ≤ eLpNorm Q ∞ ν := by
      refine eLpNorm_mono_ae aestronglyMeasurable_const (ae_of_all _ fun m ↦ ?_)
      simp only [Real.norm_eq_abs, abs_one]
      have hq1 : Q m ≤ -1 := hQ_le m
      exact le_abs.mpr (Or.inr (by linarith))
    have hconst : eLpNorm (fun _ : EuclideanSpace ℝ (Fin 2) ↦ (1 : ℝ)) ∞ ν = 1 := by
      rw [eLpNorm_exponent_top aestronglyMeasurable_const,
        eLpNormEssSup_const _ (IsProbabilityMeasure.ne_zero ν)]
      simp
    rw [hconst] at h1_le
    simpa using ENNReal.toReal_mono hlt.ne h1_le
  have hess_le : essSup Q ν ≤ -1 := by
    have hmem : (-1 : ℝ) ∈ {a : ℝ | ν {m | a < Q m} = 0} := by
      have hae : ν {m | ¬ Q m ≤ -1} = 0 := ae_iff.mp (ae_of_all _ hQ_le)
      simpa only [Set.mem_ofPred_eq, not_le] using hae
    rw [essSup_eq_sInf]
    exact csInf_le (bddBelow_setOf_ae_le ν hQ_int) hmem
  have h1_val : rvExpectedShortfall ν 1 Q = 0 := by
    simp [rvExpectedShortfall_apply, expectedShortfall_apply]
  have hess_ge : -3 ≤ essSup Q ν := by
    have hae : ∀ᵐ m ∂ν, Q m ≤ essSup Q ν := ae_le_essSup_of_bdd ν ⟨-1, ae_of_all _ hQ_le⟩
    obtain ⟨m, hm⟩ := hae.exists
    linarith [hQ_ge m]
  refine ⟨C, Q, Matrix.PosDef.one, hQ_cd, hQ_int, hcvar_le, hnorm_ge1,
    fun α hα ↦ lt_of_le_of_lt (hcvar_le α hα) (by linarith), hess_le,
    by linarith, by rw [h1_val]; linarith⟩

end CVaRBoundaries

end Papers.arxiv_2408_06615
