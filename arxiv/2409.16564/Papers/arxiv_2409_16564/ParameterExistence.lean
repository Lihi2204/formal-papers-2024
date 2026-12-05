module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chao Wang, Alexandre H Thiery, "Normalizing
   flow regularization for photoacoustic tomography", arXiv:2409.16564,
   https://arxiv.org/abs/2409.16564, DOI: https://doi.org/10.1088/1361-6420/ad7d30. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_16564.ParameterAdmissibility
import Papers.arxiv_2409_16564.WellPosedness

/-!
# Bracketing, Argmin Stability, and Existence of Consistent Regularization Parameters

Formalizes noise-assumption range witnesses, strict finite-`λ` bracketing, upper hemicontinuity of
compact minimizer sets, and existence of regularizer-consistent regularization parameters `λ > 0`
from Section 3.3 (`sec:3.3`) of Chao Wang and Alexandre H. Thiery's *Normalizing flow
regularization for photoacoustic tomography* (`arXiv:2409.16564`, compiled source
`glow_3rd_clean.tex`), proved under standard Lean axioms:

1. **Noise assumptions and bracketing (`as:noise-assumption`, `cor:exist-rx`)**:
   nonzero range-projection witness (`noiseAssumption_one_range_witness`) and repaired strict
   bracketing existence (`cor_exist_rx_strict`, `cor_exist_rx`).
2. **Stability of compact minimizer sets (`the:continuous-lambda`)**:
   upper hemicontinuity of compact argmin sets wrt `λ` (`thm_continuous_lambda_upper_hemicont`)
   and pointwise convergence for unique minimizers (`thm_continuous_lambda_of_unique`).
3. **Existence of consistent regularization parameters (`the:exist-rx-lambda`)**:
   end-to-end threshold interval `[l, u]` and exact `R`-consistency on compact domains containing
   `xBar` and `xUnder` (`thm_exist_rx_lambda`, `thm_exist_rx_lambda_of_unique`), plus the large
   closed-ball theorem derived directly from `Continuous R`, `IsCoercive R`, and strict
   `NoiseAssumptions` (`thm_exist_rx_lambda_of_strict_noiseAssumptions`).

## Main declarations

* `Papers.arxiv_2409_16564.noiseAssumption_one_range_witness`,
  `Papers.arxiv_2409_16564.cor_exist_rx_strict`,
  `Papers.arxiv_2409_16564.cor_exist_rx`.
* `Papers.arxiv_2409_16564.thm_continuous_lambda_upper_hemicont`,
  `Papers.arxiv_2409_16564.thm_continuous_lambda_of_unique`.
* `Papers.arxiv_2409_16564.thm_exist_rx_lambda`,
  `Papers.arxiv_2409_16564.thm_exist_rx_lambda_of_unique`,
  `Papers.arxiv_2409_16564.thm_exist_rx_lambda_of_strict_noiseAssumptions`,
  `Papers.arxiv_2409_16564.isCompact_box`,
  `Papers.arxiv_2409_16564.thm_exist_rx_lambda_nonneg_box`.

## Source correspondence

* `sec:3.3`, `as:noise-assumption`, `cor:exist-rx`: range-projection witness and strict finite-`λ`
  bracketing.
* `the:continuous-lambda`: upper hemicontinuity and unique-minimizer continuity on compact
  domains.
* `the:exist-rx-lambda`, line 682: existence of consistent `λ > 0` on compact domains, large
  closed balls, and coordinate hypercubes `[0, M]^{D_x}` from strict noise assumptions.

## Formalization notes

Statements corresponding to `cor:exist-rx`, `the:continuous-lambda`, and `the:exist-rx-lambda`
incorporate the repairs documented in `Papers/arxiv_2409_16564/README.md`
(`## Formalization Notes`): `cor_exist_rx` adds strict bounds `∃ x₀, R x₀ < R xStar` and
`R xStar < R xEta`; `thm_continuous_lambda_upper_hemicont` uses upper hemicontinuity
(`∀ xBar, ∃ xLam`); and `thm_exist_rx_lambda` assumes strict `NoiseAssumptions` bounds and
constancy of `R` on the argmin set when `l = u`.
-/

public section

namespace Papers.arxiv_2409_16564

open Bornology Filter InnerProductSpace Metric Set
open scoped InnerProductSpace Real Topology

/-! ### 1. Noise Assumptions and Strict Bracketing -/

section NoiseAndBracketing

/-- Range-projection witness from the orthogonality noise assumption: when `E` is
finite-dimensional, `η ≠ 0`, and `η ∉ (LinearMap.range (F : E →ₗ[ℝ] G))ᗮ`, the orthogonal
projection of `η` onto `range F` is nonzero and is attained by some nonzero `x : E`. -/
theorem noiseAssumption_one_range_witness {E G : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [NormedAddCommGroup G] [InnerProductSpace ℝ G]
    (F : E →L[ℝ] G) {η : G}
    (h1 : η ≠ 0 → η ∉ (LinearMap.range (F : E →ₗ[ℝ] G))ᗮ) (hη : η ≠ 0) :
    (LinearMap.range (F : E →ₗ[ℝ] G)).starProjection η ≠ 0 ∧
      ∃ x : E, x ≠ 0 ∧ F x = (LinearMap.range (F : E →ₗ[ℝ] G)).starProjection η := by
  let Rng : Submodule ℝ G := LinearMap.range (F : E →ₗ[ℝ] G)
  have hprojNe : Rng.starProjection η ≠ 0 := fun hzero ↦ by
    have horth := Rng.sub_starProjection_mem_orthogonal η
    rw [hzero, sub_zero] at horth; exact h1 hη horth
  obtain ⟨x, hx⟩ : ∃ x : E, F x = Rng.starProjection η := Rng.starProjection_apply_mem η
  refine ⟨hprojNe, x, fun hx0 ↦ ?_, hx⟩
  rw [hx0, map_zero] at hx; exact hprojNe hx.symm

/-- Strict finite-`λ` bracketing under minimal hypotheses: under `[FiniteDimensional ℝ E]`,
`Continuous R`, `IsCoercive R`, `∃ x₀ : E, R x₀ < R xStar`, and strict least-squares bound
`R xStar < R xEta`, there exist `0 < lamOver ≤ lamUnder` admitting global minimizers and forcing
`R xUnder < R xStar` for every global minimizer at `lamUnder` and `R xStar < R xOver` for every
global minimizer at `lamOver`. -/
theorem cor_exist_rx_strict {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup G] [NormedSpace ℝ G] {F : E →L[ℝ] G}
    {R : E → ℝ} (hR : Continuous R) (hCoerc : IsCoercive R) (xStar : E) (η : G)
    (hx₀ : ∃ x₀ : E, R x₀ < R xStar)
    (hLS : ∀ xEta : E, IsMinOn (fun x ↦ ‖F x - (F xStar + η)‖ ^ 2) Set.univ xEta →
      R xStar < R xEta) :
    ∃ lamUnder lamOver : ℝ, 0 < lamOver ∧ lamOver ≤ lamUnder ∧
      (∃ xUnder : E, IsMinOn (tikhonovMapObj F R lamUnder (F xStar + η)) Set.univ xUnder ∧
        R xUnder < R xStar) ∧
      (∀ xUnder : E, IsMinOn (tikhonovMapObj F R lamUnder (F xStar + η)) Set.univ xUnder →
        R xUnder < R xStar) ∧
      (∃ xOver : E, IsMinOn (tikhonovMapObj F R lamOver (F xStar + η)) Set.univ xOver ∧
        R xStar < R xOver) ∧
      (∀ xOver : E, IsMinOn (tikhonovMapObj F R lamOver (F xStar + η)) Set.univ xOver →
        R xStar < R xOver) := by
  let yEta : G := F xStar + η
  have hLo : ∃ lamOver > 0, ∀ x : E,
      IsMinOn (tikhonovMapObj F R lamOver yEta) Set.univ x → R xStar < R x := by
    by_contra hno; push Not at hno
    let lamSeq : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1)
    choose xSeq hxSeqMin hxSeqLe using fun n ↦ hno (lamSeq n) (by positivity)
    obtain ⟨xLim, _, φ, hφ, hxLim⟩ :=
      (isCompact_sublevel_of_continuous_isCoercive hR hCoerc (R xStar)).tendsto_subseq hxSeqLe
    obtain ⟨xLS, hxLS⟩ := nonempty_leastSquares_minimizers F yEta
    have hBound : ∀ n : ℕ, (1 / 2 : ℝ) * ‖yEta - F (xSeq (φ n))‖ ^ 2 +
        lamSeq (φ n) * R (xSeq (φ n)) ≤
        (1 / 2 : ℝ) * ‖yEta - F xLS‖ ^ 2 + lamSeq (φ n) * R xLS := fun n ↦ by
      have hle : tikhonovMapObj F R (lamSeq (φ n)) yEta (xSeq (φ n)) ≤
          tikhonovMapObj F R (lamSeq (φ n)) yEta xLS := hxSeqMin (φ n) (mem_univ xLS)
      rwa [tikhonovMapObj_apply, tikhonovMapObj_apply] at hle
    have hLimSq := tendsto_tikhonovMapObj_subseq_misfit hR yEta
      (tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop) hxLim hBound
    have hxLimLS : IsMinOn (fun z ↦ ‖F z - yEta‖ ^ 2) Set.univ xLim := fun z hz ↦ by
      have hux : ‖yEta - F xLS‖ ^ 2 ≤ ‖yEta - F z‖ ^ 2 := hxLS hz
      change ‖F xLim - yEta‖ ^ 2 ≤ ‖F z - yEta‖ ^ 2
      rw [norm_sub_rev (F xLim) yEta, norm_sub_rev (F z) yEta]; exact hLimSq.trans hux
    linarith [hLS xLim hxLimLS, le_of_tendsto (hR.continuousAt.tendsto.comp hxLim)
      (Filter.Eventually.of_forall fun k ↦ hxSeqLe (φ k))]
  obtain ⟨lamOver, hlamOverPos, hOverAll⟩ := hLo
  obtain ⟨xBar, hxBarMin⟩ := exists_isMinOn_univ_of_continuous_isCoercive hR hCoerc
  obtain ⟨x₀, hx₀lt⟩ := hx₀
  let gap : ℝ := R xStar - R xBar
  have hgapPos : 0 < gap := sub_pos.mpr ((hxBarMin (mem_univ x₀)).trans_lt hx₀lt)
  let lamHi : ℝ := (‖yEta - F xBar‖ ^ 2 + 1) / gap
  have hlamHiPos : 0 < lamHi := by positivity
  let lamUnder : ℝ := max lamHi lamOver
  have hlamUnderPos : 0 < lamUnder := lt_of_lt_of_le hlamOverPos (le_max_right _ _)
  have hUnderAll : ∀ x : E,
      IsMinOn (tikhonovMapObj F R lamUnder yEta) Set.univ x → R x < R xStar := fun x hxMin ↦ by
    have hle : tikhonovMapObj F R lamUnder yEta x ≤ tikhonovMapObj F R lamUnder yEta xBar :=
      hxMin (mem_univ xBar)
    rw [tikhonovMapObj_apply, tikhonovMapObj_apply] at hle
    have h0 : 0 ≤ (1 / 2 : ℝ) * ‖yEta - F x‖ ^ 2 := by positivity
    have h1 : R x ≤ ‖yEta - F xBar‖ ^ 2 / (2 * lamUnder) + R xBar := by
      have hdiv : R x ≤ ((1 / 2 : ℝ) * ‖yEta - F xBar‖ ^ 2 + lamUnder * R xBar) / lamUnder :=
        (le_div_iff₀ hlamUnderPos).mpr (by linarith)
      rwa [show ((1 / 2 : ℝ) * ‖yEta - F xBar‖ ^ 2 + lamUnder * R xBar) / lamUnder =
          ‖yEta - F xBar‖ ^ 2 / (2 * lamUnder) + R xBar by
        field_simp [hlamUnderPos.ne']] at hdiv
    have h2 : ‖yEta - F xBar‖ ^ 2 / (2 * lamUnder) ≤ ‖yEta - F xBar‖ ^ 2 / (2 * lamHi) :=
      div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
        (by linarith [le_max_left lamHi lamOver])
    have h3 : ‖yEta - F xBar‖ ^ 2 / (2 * lamHi) =
        gap * (‖yEta - F xBar‖ ^ 2 / (2 * (‖yEta - F xBar‖ ^ 2 + 1))) := by
      dsimp only [lamHi]; field_simp [hgapPos.ne']
    have h4 : ‖yEta - F xBar‖ ^ 2 / (2 * (‖yEta - F xBar‖ ^ 2 + 1)) < 1 := by
      rw [div_lt_one (by positivity)]; nlinarith [sq_nonneg ‖yEta - F xBar‖]
    have hbound : ‖yEta - F xBar‖ ^ 2 / (2 * lamHi) < gap := by nlinarith
    dsimp only [gap] at hbound; linarith
  obtain ⟨xUnder, hxUnderMin⟩ := thm_1_existence F hR hCoerc yEta hlamUnderPos
  obtain ⟨xOver, hxOverMin⟩ := thm_1_existence F hR hCoerc yEta hlamOverPos
  exact ⟨lamUnder, lamOver, hlamOverPos, le_max_right _ _,
    ⟨xUnder, hxUnderMin, hUnderAll xUnder hxUnderMin⟩,
    hUnderAll, ⟨xOver, hxOverMin, hOverAll xOver hxOverMin⟩, hOverAll⟩

/-- Strict finite-`λ` bracketing under `NoiseAssumptions`: under `NoiseAssumptions F R xStar η`,
`Continuous R`, `IsCoercive R`, `∃ x₀ : E, R x₀ < R xStar`, and
`∀ xEta, IsMinOn ... xEta → R xStar < R xEta`, there exist `0 < lamOver ≤ lamUnder` admitting
global minimizers and forcing `0 < R xUnder < R xStar < R xOver` for all corresponding global
minimizers (and hence `≤` and `≥`). -/
theorem cor_exist_rx {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup G] [InnerProductSpace ℝ G] {F : E →L[ℝ] G}
    {R : E → ℝ} (hR : Continuous R) (hCoerc : IsCoercive R) (xStar : E) (η : G)
    (hNoise : NoiseAssumptions F R xStar η)
    (hx₀ : ∃ x₀ : E, R x₀ < R xStar)
    (hLS : ∀ xEta : E, IsMinOn (fun x ↦ ‖F x - (F xStar + η)‖ ^ 2) Set.univ xEta →
      R xStar < R xEta) :
    ∃ lamUnder lamOver : ℝ, 0 < lamOver ∧ lamOver ≤ lamUnder ∧
      (∃ xUnder : E, IsMinOn (tikhonovMapObj F R lamUnder (F xStar + η)) Set.univ xUnder ∧
        0 < R xUnder ∧ R xUnder < R xStar) ∧
      (∀ xUnder : E, IsMinOn (tikhonovMapObj F R lamUnder (F xStar + η)) Set.univ xUnder →
        0 < R xUnder ∧ R xUnder < R xStar) ∧
      (∃ xOver : E, IsMinOn (tikhonovMapObj F R lamOver (F xStar + η)) Set.univ xOver ∧
        R xStar < R xOver) ∧
      (∀ xOver : E, IsMinOn (tikhonovMapObj F R lamOver (F xStar + η)) Set.univ xOver →
        R xStar < R xOver) := by
  obtain ⟨lamUnder, lamOver, hpos, hle, ⟨xUnder, hxU, hUlt⟩, hUAll, ⟨xOver, hxO, hOgt⟩, hOAll⟩ :=
    cor_exist_rx_strict hR hCoerc xStar η hx₀ hLS
  obtain ⟨_, ⟨m, hmPos, hmLe⟩, _⟩ := (noiseAssumptions_def F R xStar η).mp hNoise
  exact ⟨lamUnder, lamOver, hpos, hle,
    ⟨xUnder, hxU, lt_of_lt_of_le hmPos (hmLe xUnder), hUlt⟩,
    fun x hx ↦ ⟨lt_of_lt_of_le hmPos (hmLe x), hUAll x hx⟩,
    ⟨xOver, hxO, hOgt⟩, hOAll⟩

end NoiseAndBracketing

/-! ### 2. Stability of Compact Minimizer Sets -/

section ContinuousLambda

private lemma exists_delta_for_minimizer_set {E G : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup G] [NormedSpace ℝ G] {F : E →L[ℝ] G} {R : E → ℝ}
    (hR : Continuous R) {Ω : Set E} (hΩ : IsCompact Ω) (lam : ℝ) (y : G)
    (A : Set E) (hA_sub : A ⊆ Ω) (hA_ne : A.Nonempty)
    (hA_min : ∀ a ∈ A, IsMinOn (tikhonovMapObj F R lam y) Ω a)
    (hA_all : ∀ x ∈ Ω, IsMinOn (tikhonovMapObj F R lam y) Ω x → x ∈ A)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ lamBar : ℝ, |lamBar - lam| < δ → ∀ xBar ∈ Ω,
      IsMinOn (tikhonovMapObj F R lamBar y) Ω xBar → ∃ a ∈ A, ‖xBar - a‖ < ε := by
  obtain ⟨a₀, ha₀⟩ := hA_ne
  obtain ⟨xMax, _, hxMax⟩ := hΩ.exists_isMaxOn ⟨a₀, hA_sub ha₀⟩ hR.abs.continuousOn
  let C : ℝ := max |R xMax| 1
  have hCpos : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_right _ 1)
  have hLip : ∀ lam₁ lam₂ : ℝ, ∀ x ∈ Ω,
      |tikhonovMapObj F R lam₁ y x - tikhonovMapObj F R lam₂ y x| ≤ C * |lam₁ - lam₂| := by
    intro lam₁ lam₂ x hx; rw [tikhonovMapObj_apply, tikhonovMapObj_apply]
    rw [show ((1 / 2 : ℝ) * ‖y - F x‖ ^ 2 + lam₁ * R x) -
        ((1 / 2 : ℝ) * ‖y - F x‖ ^ 2 + lam₂ * R x) = (lam₁ - lam₂) * R x by ring,
      abs_mul, mul_comm C]
    exact mul_le_mul_of_nonneg_left ((hxMax hx).trans (le_max_left _ 1)) (abs_nonneg _)
  let K : Set E := {x ∈ Ω | ∀ a ∈ A, ε ≤ ‖x - a‖}
  have hKclosed : IsClosed K := by
    rw [show K = Ω ∩ ⋂ a ∈ A, {x : E | ε ≤ ‖x - a‖} by
      ext x; simp only [K, mem_ofPred_eq, mem_inter_iff, mem_iInter]]
    exact hΩ.isClosed.inter (isClosed_biInter fun a _ ↦
      isClosed_le continuous_const (continuous_id.sub continuous_const).norm)
  by_cases hKne : K.Nonempty
  · obtain ⟨xK, hxK, hxKmin⟩ := (hΩ.of_isClosed_subset hKclosed fun _ hx ↦ hx.1).exists_isMinOn
      hKne (continuous_tikhonovMapObj F hR lam y).continuousOn
    have hxKnotMin : ¬ IsMinOn (tikhonovMapObj F R lam y) Ω xK := fun hmin ↦ by
      have hle := hxK.2 xK (hA_all xK hxK.1 hmin); rw [sub_self, norm_zero] at hle; linarith
    have hgap : tikhonovMapObj F R lam y a₀ < tikhonovMapObj F R lam y xK := by
      by_contra hnot; exact hxKnotMin fun z hz ↦ (le_of_not_gt hnot).trans (hA_min a₀ ha₀ hz)
    let gap : ℝ := tikhonovMapObj F R lam y xK - tikhonovMapObj F R lam y a₀
    have hgapPos : 0 < gap := sub_pos.mpr hgap
    refine ⟨gap / (3 * C), by positivity, fun lamBar hlamBar xBar hxBarΩ hxBarMin ↦ ?_⟩
    by_contra hno; push Not at hno
    have h1 : tikhonovMapObj F R lam y xK ≤ tikhonovMapObj F R lam y xBar := hxKmin ⟨hxBarΩ, hno⟩
    have h2 : tikhonovMapObj F R lam y xBar ≤
        tikhonovMapObj F R lamBar y xBar + C * |lamBar - lam| := by
      have hle := (abs_le.mp (hLip lam lamBar xBar hxBarΩ)).2; rw [abs_sub_comm] at hle; linarith
    have h3 : tikhonovMapObj F R lamBar y xBar ≤ tikhonovMapObj F R lamBar y a₀ :=
      hxBarMin (hA_sub ha₀)
    have h4 : tikhonovMapObj F R lamBar y a₀ ≤
        tikhonovMapObj F R lam y a₀ + C * |lamBar - lam| := by
      linarith [(abs_le.mp (hLip lamBar lam a₀ (hA_sub ha₀))).2]
    have hlt : 2 * C * |lamBar - lam| < gap := by
      calc 2 * C * |lamBar - lam| < 2 * C * (gap / (3 * C)) :=
            mul_lt_mul_of_pos_left hlamBar (by positivity)
        _ = (2 / 3 : ℝ) * gap := by field_simp [hCpos.ne']
        _ < gap := by linarith
    linarith
  · refine ⟨1, one_pos, fun _ _ xBar hxBarΩ _ ↦ ?_⟩
    by_contra hno; push Not at hno; exact hKne ⟨xBar, hxBarΩ, hno⟩

/-- Upper hemicontinuity of compact argmin sets: for compact nonempty `Ω`, continuous `R`, and any
`ε > 0`, there exists `δ > 0` such that whenever `|lamBar - lam| < δ`, every minimizer `xBar ∈ Ω`
of `tikhonovMapObj F R lamBar y` on `Ω` lies within `ε` of some minimizer `xLam ∈ Ω` of
`tikhonovMapObj F R lam y` on `Ω`. -/
theorem thm_continuous_lambda_upper_hemicont {E G : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup G] [NormedSpace ℝ G] {F : E →L[ℝ] G} {R : E → ℝ}
    (hR : Continuous R) {Ω : Set E} (hΩ : IsCompact Ω) (hΩne : Ω.Nonempty) (lam : ℝ) (y : G) :
    ∀ ε > 0, ∃ δ > 0, ∀ lamBar : ℝ, |lamBar - lam| < δ → ∀ xBar ∈ Ω,
      IsMinOn (tikhonovMapObj F R lamBar y) Ω xBar →
        ∃ xLam ∈ Ω, IsMinOn (tikhonovMapObj F R lam y) Ω xLam ∧ ‖xBar - xLam‖ < ε := by
  obtain ⟨x₀, hx₀Ω, hx₀Min⟩ :=
    hΩ.exists_isMinOn hΩne (continuous_tikhonovMapObj F hR lam y).continuousOn
  intro ε hε
  obtain ⟨δ, hδ, hstep⟩ := exists_delta_for_minimizer_set hR hΩ lam y
    {x ∈ Ω | IsMinOn (tikhonovMapObj F R lam y) Ω x} (fun _ hx ↦ hx.1) ⟨x₀, hx₀Ω, hx₀Min⟩
    (fun _ hx ↦ hx.2) (fun _ hx hmin ↦ ⟨hx, hmin⟩) hε
  exact ⟨δ, hδ, fun lamBar hlamBar xBar hxBarΩ hxBarMin ↦
    let ⟨xLam, ⟨hxLamΩ, hxLamMin⟩, hdist⟩ := hstep lamBar hlamBar xBar hxBarΩ hxBarMin
    ⟨xLam, hxLamΩ, hxLamMin, hdist⟩⟩

/-- Continuity at a unique compact minimizer: if `xLam ∈ Ω` is the unique minimizer of
`tikhonovMapObj F R lam y` on compact `Ω`, then any minimizer `xBar ∈ Ω` of
`tikhonovMapObj F R lamBar y` on `Ω` satisfies `‖xBar - xLam‖ < ε` for `|lamBar - lam| < δ`. -/
theorem thm_continuous_lambda_of_unique {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {F : E →L[ℝ] G} {R : E → ℝ} (hR : Continuous R)
    {Ω : Set E} (hΩ : IsCompact Ω) (lam : ℝ) (y : G) {xLam : E} (hxLamMem : xLam ∈ Ω)
    (hxLamMin : IsMinOn (tikhonovMapObj F R lam y) Ω xLam)
    (hxLamUniq : ∀ x' ∈ Ω, IsMinOn (tikhonovMapObj F R lam y) Ω x' → x' = xLam) :
    ∀ ε > 0, ∃ δ > 0, ∀ lamBar : ℝ, |lamBar - lam| < δ → ∀ xBar ∈ Ω,
      IsMinOn (tikhonovMapObj F R lamBar y) Ω xBar → ‖xBar - xLam‖ < ε := fun ε hε ↦ by
  obtain ⟨δ, hδ, hstep⟩ := exists_delta_for_minimizer_set hR hΩ lam y {xLam}
    (singleton_subset_iff.mpr hxLamMem) (singleton_nonempty xLam)
    (fun a ha ↦ (mem_singleton_iff.mp ha).symm ▸ hxLamMin)
    (fun x hx hmin ↦ mem_singleton_iff.mpr (hxLamUniq x hx hmin)) hε
  exact ⟨δ, hδ, fun lamBar hlamBar xBar hxBarΩ hxBarMin ↦
    let ⟨a, ha, hdist⟩ := hstep lamBar hlamBar xBar hxBarΩ hxBarMin
    (mem_singleton_iff.mp ha) ▸ hdist⟩

end ContinuousLambda

/-! ### 3. Existence of Regularizer-Consistent Parameter -/

section ExistRxLambda

private theorem exists_strict_bracketing_of_compact {E G : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup G] [NormedSpace ℝ G] {F : E →L[ℝ] G} {R : E → ℝ}
    (hR : Continuous R) {Ω : Set E} (hΩ : IsCompact Ω) (xStar : E) (η : G) {xBar xUnder : E}
    (hxBarMem : xBar ∈ Ω) (hxBarMin : IsMinOn R Set.univ xBar)
    (hxUnderMem : xUnder ∈ Ω)
    (hxUnderMin : IsMinOn (fun z ↦ ‖F z - (F xStar + η)‖ ^ 2) Set.univ xUnder)
    (hx₀ : ∃ x₀ : E, R x₀ < R xStar)
    (hLS : ∀ xEta : E, IsMinOn (fun x ↦ ‖F x - (F xStar + η)‖ ^ 2) Set.univ xEta →
      R xStar < R xEta) :
    (∃ lamLo > 0, ∀ x ∈ Ω,
      IsMinOn (tikhonovMapObj F R lamLo (F xStar + η)) Ω x → R xStar < R x) ∧
    (∃ lamHi > 0, ∀ x ∈ Ω,
      IsMinOn (tikhonovMapObj F R lamHi (F xStar + η)) Ω x → R x < R xStar) := by
  let yEta : G := F xStar + η
  constructor
  · by_contra hno; push Not at hno
    let lamSeq : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1)
    choose xSeq hxSeqΩ hxSeqMin hxSeqLe using fun n ↦ hno (lamSeq n) (by positivity)
    obtain ⟨xLim, _, φ, hφ, hxLim⟩ := hΩ.tendsto_subseq hxSeqΩ
    have hBound : ∀ k : ℕ, (1 / 2 : ℝ) * ‖yEta - F (xSeq (φ k))‖ ^ 2 +
        lamSeq (φ k) * R (xSeq (φ k)) ≤
        (1 / 2 : ℝ) * ‖yEta - F xUnder‖ ^ 2 + lamSeq (φ k) * R xUnder := fun k ↦ by
      have hle : tikhonovMapObj F R (lamSeq (φ k)) yEta (xSeq (φ k)) ≤
          tikhonovMapObj F R (lamSeq (φ k)) yEta xUnder := hxSeqMin (φ k) hxUnderMem
      rw [tikhonovMapObj_apply, tikhonovMapObj_apply] at hle; exact hle
    have hLimSq := tendsto_tikhonovMapObj_subseq_misfit hR yEta
      (tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop) hxLim hBound
    have hxLimLS : IsMinOn (fun z ↦ ‖F z - yEta‖ ^ 2) Set.univ xLim := fun z hz ↦ by
      have hux : ‖F xUnder - yEta‖ ^ 2 ≤ ‖F z - yEta‖ ^ 2 := hxUnderMin hz
      change ‖F xLim - yEta‖ ^ 2 ≤ ‖F z - yEta‖ ^ 2
      rw [norm_sub_rev (F xLim) yEta]; rw [norm_sub_rev (F xUnder) yEta] at hux
      exact hLimSq.trans hux
    linarith [hLS xLim hxLimLS, le_of_tendsto (hR.continuousAt.tendsto.comp hxLim)
      (Filter.Eventually.of_forall fun k ↦ hxSeqLe (φ k))]
  · obtain ⟨x₀, hx₀lt⟩ := hx₀
    let gap : ℝ := R xStar - R xBar
    have hgapPos : 0 < gap := sub_pos.mpr ((hxBarMin (mem_univ x₀)).trans_lt hx₀lt)
    let lamHi : ℝ := (‖yEta - F xBar‖ ^ 2 + 1) / gap
    refine ⟨lamHi, by positivity, fun x _ hxMin ↦ ?_⟩
    have hle : tikhonovMapObj F R lamHi yEta x ≤ tikhonovMapObj F R lamHi yEta xBar :=
      hxMin hxBarMem
    rw [tikhonovMapObj_apply, tikhonovMapObj_apply] at hle
    have h0 : 0 ≤ (1 / 2 : ℝ) * ‖yEta - F x‖ ^ 2 := by positivity
    have h1 : R x ≤ ((1 / 2 : ℝ) * ‖yEta - F xBar‖ ^ 2 + lamHi * R xBar) / lamHi :=
      (le_div_iff₀ (by positivity)).mpr (by linarith)
    rw [show ((1 / 2 : ℝ) * ‖yEta - F xBar‖ ^ 2 + lamHi * R xBar) / lamHi =
        ‖yEta - F xBar‖ ^ 2 / (2 * lamHi) + R xBar by
          field_simp [(show 0 < lamHi by positivity).ne']] at h1
    have h3 : ‖yEta - F xBar‖ ^ 2 / (2 * lamHi) =
        gap * (‖yEta - F xBar‖ ^ 2 / (2 * (‖yEta - F xBar‖ ^ 2 + 1))) := by
      dsimp only [lamHi]; field_simp [hgapPos.ne']
    have h4 : ‖yEta - F xBar‖ ^ 2 / (2 * (‖yEta - F xBar‖ ^ 2 + 1)) < 1 := by
      rw [div_lt_one (by positivity)]; nlinarith [sq_nonneg ‖yEta - F xBar‖]
    have hbound : ‖yEta - F xBar‖ ^ 2 / (2 * lamHi) < gap := by nlinarith
    dsimp only [gap] at hbound; linarith

private theorem exists_rx_lambda_of_brackets {E G : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup G] [NormedSpace ℝ G] {F : E →L[ℝ] G} {R : E → ℝ}
    (hR : Continuous R) {Ω : Set E} (hΩ : IsCompact Ω) (hΩne : Ω.Nonempty) (yEta : G)
    (xStar : E)
    (hBracketLo : ∃ lamLo > 0, ∀ x ∈ Ω,
      IsMinOn (tikhonovMapObj F R lamLo yEta) Ω x → R xStar < R x)
    (hBracketHi : ∃ lamHi > 0, ∀ x ∈ Ω,
      IsMinOn (tikhonovMapObj F R lamHi yEta) Ω x → R x < R xStar) :
    let l := sSup {lam : ℝ | 0 < lam ∧ ∀ x ∈ Ω,
      IsMinOn (tikhonovMapObj F R lam yEta) Ω x → R xStar < R x}
    let u := sInf {lam : ℝ | 0 < lam ∧ ∀ x ∈ Ω,
      IsMinOn (tikhonovMapObj F R lam yEta) Ω x → R x < R xStar}
    0 < l ∧ l ≤ u ∧
      (l < u → ∀ lam ∈ Set.Ioo l u, ∀ xLam ∈ Ω,
        IsMinOn (tikhonovMapObj F R lam yEta) Ω xLam → R xLam = R xStar) ∧
      (l = u →
        (∀ x₁ ∈ Ω, ∀ x₂ ∈ Ω, IsMinOn (tikhonovMapObj F R l yEta) Ω x₁ →
          IsMinOn (tikhonovMapObj F R l yEta) Ω x₂ → R x₁ = R x₂) →
        ∀ xLam ∈ Ω, IsMinOn (tikhonovMapObj F R l yEta) Ω xLam → R xLam = R xStar) := by
  let Sgt : Set ℝ :=
    {lam : ℝ | 0 < lam ∧ ∀ x ∈ Ω, IsMinOn (tikhonovMapObj F R lam yEta) Ω x → R xStar < R x}
  let Slt : Set ℝ :=
    {lam : ℝ | 0 < lam ∧ ∀ x ∈ Ω, IsMinOn (tikhonovMapObj F R lam yEta) Ω x → R x < R xStar}
  let l : ℝ := sSup Sgt
  let u : ℝ := sInf Slt
  obtain ⟨lamLo, hlamLoPos, hlamLo⟩ := hBracketLo
  obtain ⟨lamHi, hlamHiPos, hlamHi⟩ := hBracketHi
  have hSgtNe : Sgt.Nonempty := ⟨lamLo, hlamLoPos, hlamLo⟩
  have hSltNe : Slt.Nonempty := ⟨lamHi, hlamHiPos, hlamHi⟩
  have hSltBdd : BddBelow Slt := ⟨0, fun _ h ↦ h.1.le⟩
  have hLt : ∀ a ∈ Sgt, ∀ b ∈ Slt, a < b := by
    intro a ha b hb; by_contra hnot
    obtain ⟨xa, hxaΩ, hxaMin⟩ :=
      hΩ.exists_isMinOn hΩne (continuous_tikhonovMapObj F hR a yEta).continuousOn
    obtain ⟨xb, hxbΩ, hxbMin⟩ :=
      hΩ.exists_isMinOn hΩne (continuous_tikhonovMapObj F hR b yEta).continuousOn
    have hRa := ha.2 xa hxaΩ hxaMin; have hRb := hb.2 xb hxbΩ hxbMin
    rcases eq_or_lt_of_le (le_of_not_gt hnot) with rfl | hlt
    · linarith [hb.2 xa hxaΩ hxaMin]
    · linarith [(thm_monotonicity_of_R_step_on hb.1 hlt hxbΩ hxaΩ hxbMin hxaMin).1]
  have hSgtBdd : BddAbove Sgt := ⟨lamHi, fun a ha ↦ (hLt a ha lamHi ⟨hlamHiPos, hlamHi⟩).le⟩
  have hlPos : 0 < l := lt_of_lt_of_le hlamLoPos (le_csSup hSgtBdd ⟨hlamLoPos, hlamLo⟩)
  have hlu : l ≤ u := le_csInf hSltNe fun b hb ↦ csSup_le hSgtNe fun a ha ↦ (hLt a ha b hb).le
  refine ⟨hlPos, hlu, ?_, ?_⟩
  · intro _ lam hlam xLam hxLamΩ hxLamMin
    rcases lt_trichotomy (R xLam) (R xStar) with hRlt | hReq | hRgt
    · have hlamPos : 0 < lam := hlPos.trans hlam.1
      have hμGt : lam < (lam + u) / 2 := by linarith [hlam.2]
      have huLe := csInf_le hSltBdd ⟨hlamPos.trans hμGt, fun x hxΩ hxMin ↦
        (thm_monotonicity_of_R_step_on hlamPos hμGt hxLamΩ hxΩ hxLamMin hxMin).1.trans_lt hRlt⟩
      linarith [hlam.2]
    · exact hReq
    · have hμGt : l < (l + lam) / 2 := by linarith [hlam.1]
      have hleL := le_csSup hSgtBdd ⟨hlPos.trans hμGt, fun x hxΩ hxMin ↦ hRgt.trans_le
        (thm_monotonicity_of_R_step_on (hlPos.trans hμGt) (by linarith [hlam.1]) hxΩ hxLamΩ
          hxMin hxLamMin).1⟩
      linarith [hlam.1]
  · intro hluEq hConst xLam hxLamΩ hxLamMin
    have hlEq : l = u := hluEq
    refine eq_of_forall_dist_le fun ε hε ↦ ?_
    obtain ⟨η₁, hη₁, hRUnif⟩ := Metric.uniformContinuousOn_iff.mp
      (hΩ.uniformContinuousOn_of_continuous hR.continuousOn) ε hε
    obtain ⟨δ, hδ, hCont⟩ := thm_continuous_lambda_upper_hemicont hR hΩ hΩne l yEta η₁ hη₁
    obtain ⟨lBar, hlBarMem, hlBarGt⟩ := exists_lt_of_lt_csSup hSgtNe (sub_lt_self l hδ)
    have hlBarLe := le_csSup hSgtBdd hlBarMem
    obtain ⟨uBar, huBarMem, huBarLt⟩ := exists_lt_of_csInf_lt hSltNe (lt_add_of_pos_right u hδ)
    have huBarGe := csInf_le hSltBdd huBarMem
    obtain ⟨xLBar, hxLBarΩ, hxLBarMin⟩ :=
      hΩ.exists_isMinOn hΩne (continuous_tikhonovMapObj F hR lBar yEta).continuousOn
    obtain ⟨xUBar, hxUBarΩ, hxUBarMin⟩ :=
      hΩ.exists_isMinOn hΩne (continuous_tikhonovMapObj F hR uBar yEta).continuousOn
    obtain ⟨a₁, ha₁Ω, ha₁Min, ha₁Dist⟩ :=
      hCont lBar (abs_lt.mpr ⟨by linarith, by linarith⟩) xLBar hxLBarΩ hxLBarMin
    obtain ⟨a₂, ha₂Ω, ha₂Min, ha₂Dist⟩ :=
      hCont uBar (by rw [hlEq, abs_lt]; constructor <;> linarith) xUBar hxUBarΩ hxUBarMin
    have hRdiff₁ : |R xLBar - R xLam| < ε := by
      rw [← hConst a₁ ha₁Ω xLam hxLamΩ ha₁Min hxLamMin]
      exact hRUnif xLBar hxLBarΩ a₁ ha₁Ω (by simpa [dist_eq_norm] using ha₁Dist)
    have hRdiff₂ : |R xUBar - R xLam| < ε := by
      rw [← hConst a₂ ha₂Ω xLam hxLamΩ ha₂Min hxLamMin]
      exact hRUnif xUBar hxUBarΩ a₂ ha₂Ω (by simpa [dist_eq_norm] using ha₂Dist)
    have h1 := hlBarMem.2 xLBar hxLBarΩ hxLBarMin
    have h2 := huBarMem.2 xUBar hxUBarΩ hxUBarMin
    rw [Real.dist_eq, abs_le]
    constructor <;> linarith [(abs_lt.mp hRdiff₁).2, (abs_lt.mp hRdiff₂).1]

/-- Existence of regularizer-consistent parameters on compact domains: on a compact domain `Ω`
containing a global `R`-minimizer `xBar` and a global least-squares minimizer `xUnder`, under
`Continuous R`, `NoiseAssumptions F R xStar η`, `∃ x₀, R x₀ < R xStar`, and strict least-squares
bound `R xStar < R xEta`, the threshold bracket `[l, u]` satisfies `0 < l ≤ u`, yields exact
consistency `R xLam = R xStar` (with `0 < R xLam`) on `Set.Ioo l u` and at `l` when `R` is
constant on `Ω`-minimizers at `l`, and hence yields `∃ lam > 0` with consistent minimizers on
`Ω`. -/
theorem thm_exist_rx_lambda {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [InnerProductSpace ℝ G] {F : E →L[ℝ] G} {R : E → ℝ}
    (hR : Continuous R) {Ω : Set E} (hΩ : IsCompact Ω) (xStar : E) (η : G)
    (hNoise : NoiseAssumptions F R xStar η) {xBar xUnder : E}
    (hxBarMem : xBar ∈ Ω) (hxBarMin : IsMinOn R Set.univ xBar)
    (hxUnderMem : xUnder ∈ Ω)
    (hxUnderMin : IsMinOn (fun z ↦ ‖F z - (F xStar + η)‖ ^ 2) Set.univ xUnder)
    (hx₀ : ∃ x₀ : E, R x₀ < R xStar)
    (hLS : ∀ xEta : E, IsMinOn (fun x ↦ ‖F x - (F xStar + η)‖ ^ 2) Set.univ xEta →
      R xStar < R xEta) :
    let yEta := F xStar + η
    let l := sSup {lam : ℝ | 0 < lam ∧ ∀ x ∈ Ω,
      IsMinOn (tikhonovMapObj F R lam yEta) Ω x → R xStar < R x}
    let u := sInf {lam : ℝ | 0 < lam ∧ ∀ x ∈ Ω,
      IsMinOn (tikhonovMapObj F R lam yEta) Ω x → R x < R xStar}
    0 < l ∧ l ≤ u ∧
      (l < u → ∀ lam ∈ Set.Ioo l u, ∀ xLam ∈ Ω,
        IsMinOn (tikhonovMapObj F R lam yEta) Ω xLam → R xLam = R xStar ∧ 0 < R xLam) ∧
      (l = u →
        (∀ x₁ ∈ Ω, ∀ x₂ ∈ Ω, IsMinOn (tikhonovMapObj F R l yEta) Ω x₁ →
          IsMinOn (tikhonovMapObj F R l yEta) Ω x₂ → R x₁ = R x₂) →
        ∀ xLam ∈ Ω, IsMinOn (tikhonovMapObj F R l yEta) Ω xLam →
          R xLam = R xStar ∧ 0 < R xLam) ∧
      ((l = u → ∀ x₁ ∈ Ω, ∀ x₂ ∈ Ω, IsMinOn (tikhonovMapObj F R l yEta) Ω x₁ →
          IsMinOn (tikhonovMapObj F R l yEta) Ω x₂ → R x₁ = R x₂) →
        ∃ lam > 0, (∃ xLam ∈ Ω, IsMinOn (tikhonovMapObj F R lam yEta) Ω xLam ∧
            R xLam = R xStar ∧ 0 < R xLam) ∧
          ∀ xLam ∈ Ω, IsMinOn (tikhonovMapObj F R lam yEta) Ω xLam → R xLam = R xStar) := by
  have hΩne : Ω.Nonempty := ⟨xBar, hxBarMem⟩
  obtain ⟨hLo, hHi⟩ := exists_strict_bracketing_of_compact hR hΩ xStar η hxBarMem hxBarMin
    hxUnderMem hxUnderMin hx₀ hLS
  obtain ⟨hlPos, hlu, hIoo, hEq⟩ :=
    exists_rx_lambda_of_brackets hR hΩ hΩne (F xStar + η) xStar hLo hHi
  obtain ⟨_, ⟨m, hmPos, hmLe⟩, _⟩ := (noiseAssumptions_def F R xStar η).mp hNoise
  have hpos : ∀ x : E, 0 < R x := fun x ↦ lt_of_lt_of_le hmPos (hmLe x)
  refine ⟨hlPos, hlu,
    fun hlt lam hlam xLam hxΩ hxMin ↦ ⟨hIoo hlt lam hlam xLam hxΩ hxMin, hpos xLam⟩,
    fun heq hConst xLam hxΩ hxMin ↦ ⟨hEq heq hConst xLam hxΩ hxMin, hpos xLam⟩,
    fun hTie ↦ ?_⟩
  rcases eq_or_lt_of_le hlu with heq | hlt
  · have hAll := hEq heq (hTie heq)
    obtain ⟨xLam, hxLamΩ, hxLamMin⟩ :=
      hΩ.exists_isMinOn hΩne (continuous_tikhonovMapObj F hR _ (F xStar + η)).continuousOn
    exact ⟨_, hlPos, ⟨xLam, hxLamΩ, hxLamMin, hAll xLam hxLamΩ hxLamMin, hpos xLam⟩, hAll⟩
  · let l' := sSup {lam : ℝ | 0 < lam ∧ ∀ x ∈ Ω,
      IsMinOn (tikhonovMapObj F R lam (F xStar + η)) Ω x → R xStar < R x}
    let u' := sInf {lam : ℝ | 0 < lam ∧ ∀ x ∈ Ω,
      IsMinOn (tikhonovMapObj F R lam (F xStar + η)) Ω x → R x < R xStar}
    have hlamMem : (l' + u') / 2 ∈ Set.Ioo l' u' := ⟨by linarith, by linarith⟩
    obtain ⟨xLam, hxLamΩ, hxLamMin⟩ :=
      hΩ.exists_isMinOn hΩne
        (continuous_tikhonovMapObj F hR ((l' + u') / 2) (F xStar + η)).continuousOn
    exact ⟨(l' + u') / 2, hlPos.trans hlamMem.1, ⟨xLam, hxLamΩ, hxLamMin,
      hIoo hlt ((l' + u') / 2) hlamMem xLam hxLamΩ hxLamMin, hpos xLam⟩,
      hIoo hlt ((l' + u') / 2) hlamMem⟩

/-- Unique-minimizer corollary of `thm_exist_rx_lambda`: when the minimizer on `Ω` at threshold
`l` is unique, there exists `lam > 0` admitting a minimizer `xLam ∈ Ω` with `0 < R xLam` and
forcing `R xLam = R xStar` for every minimizer in `Ω` at `lam`. -/
theorem thm_exist_rx_lambda_of_unique {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [InnerProductSpace ℝ G] {F : E →L[ℝ] G} {R : E → ℝ}
    (hR : Continuous R) {Ω : Set E} (hΩ : IsCompact Ω) (xStar : E) (η : G)
    (hNoise : NoiseAssumptions F R xStar η) {xBar xUnder : E}
    (hxBarMem : xBar ∈ Ω) (hxBarMin : IsMinOn R Set.univ xBar)
    (hxUnderMem : xUnder ∈ Ω)
    (hxUnderMin : IsMinOn (fun z ↦ ‖F z - (F xStar + η)‖ ^ 2) Set.univ xUnder)
    (hx₀ : ∃ x₀ : E, R x₀ < R xStar)
    (hLS : ∀ xEta : E, IsMinOn (fun x ↦ ‖F x - (F xStar + η)‖ ^ 2) Set.univ xEta →
      R xStar < R xEta)
    (hUniq : ∀ x₁ ∈ Ω, ∀ x₂ ∈ Ω,
      IsMinOn (tikhonovMapObj F R (sSup {lam : ℝ | 0 < lam ∧ ∀ x ∈ Ω,
        IsMinOn (tikhonovMapObj F R lam (F xStar + η)) Ω x → R xStar < R x}) (F xStar + η)) Ω
        x₁ →
      IsMinOn (tikhonovMapObj F R (sSup {lam : ℝ | 0 < lam ∧ ∀ x ∈ Ω,
        IsMinOn (tikhonovMapObj F R lam (F xStar + η)) Ω x → R xStar < R x}) (F xStar + η)) Ω
        x₂ →
      x₁ = x₂) :
    ∃ lam > 0, (∃ xLam ∈ Ω, IsMinOn (tikhonovMapObj F R lam (F xStar + η)) Ω xLam ∧
        R xLam = R xStar ∧ 0 < R xLam) ∧
      ∀ xLam ∈ Ω, IsMinOn (tikhonovMapObj F R lam (F xStar + η)) Ω xLam → R xLam = R xStar :=
  (thm_exist_rx_lambda hR hΩ xStar η hNoise hxBarMem hxBarMin hxUnderMem hxUnderMin hx₀
    hLS).2.2.2.2 fun _ x₁ hx₁ x₂ hx₂ hm₁ hm₂ ↦ by rw [hUniq x₁ hx₁ x₂ hx₂ hm₁ hm₂]

/-- End-to-end closed-ball existence from strict `NoiseAssumptions`: on a finite-dimensional
domain with `Continuous R`, `IsCoercive R`, and strict `NoiseAssumptions`, there exists `M > 0`
such that `Ω = Metric.closedBall 0 M` contains `xStar`, a global `R`-minimizer `xBar`, and a
minimal-`R` least-squares minimizer `xUnder`, admits threshold bounds `0 < l ≤ u`, and yields
`lam > 0` with `R xLam = R xStar` whenever `R` is constant on `Ω`-minimizers at `l = u`. -/
theorem thm_exist_rx_lambda_of_strict_noiseAssumptions {E G : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [NormedAddCommGroup G] [InnerProductSpace ℝ G]
    {F : E →L[ℝ] G} {R : E → ℝ} (hR : Continuous R) (hCoerc : IsCoercive R)
    (xStar : E) (η : G) (hNoise : NoiseAssumptions F R xStar η)
    (hx₀ : ∃ x₀ : E, R x₀ < R xStar)
    (hLS : ∀ xEta : E, IsMinOn (fun x ↦ ‖F x - (F xStar + η)‖ ^ 2) Set.univ xEta →
      R xStar < R xEta) :
    ∃ M > 0,
      let Ω := closedBall (0 : E) M
      let yEta := F xStar + η
      let l := sSup {lam : ℝ | 0 < lam ∧ ∀ x ∈ Ω,
        IsMinOn (tikhonovMapObj F R lam yEta) Ω x → R xStar < R x}
      let u := sInf {lam : ℝ | 0 < lam ∧ ∀ x ∈ Ω,
        IsMinOn (tikhonovMapObj F R lam yEta) Ω x → R x < R xStar}
      IsCompact Ω ∧ Ω.Nonempty ∧ xStar ∈ Ω ∧
        (∃ xBar ∈ Ω, IsMinOn R Set.univ xBar ∧ 0 < R xBar) ∧
        (∃ xUnder ∈ Ω, IsMinOn (fun z ↦ ‖F z - yEta‖ ^ 2) Set.univ xUnder ∧
          IsMinOn R {z : E | IsMinOn (fun w ↦ ‖F w - yEta‖ ^ 2) Set.univ z} xUnder) ∧
        0 < l ∧ l ≤ u ∧
        ((l = u → ∀ x₁ ∈ Ω, ∀ x₂ ∈ Ω, IsMinOn (tikhonovMapObj F R l yEta) Ω x₁ →
            IsMinOn (tikhonovMapObj F R l yEta) Ω x₂ → R x₁ = R x₂) →
          ∃ lam > 0, (∃ xLam ∈ Ω, IsMinOn (tikhonovMapObj F R lam yEta) Ω xLam ∧
              R xLam = R xStar ∧ 0 < R xLam) ∧
            ∀ xLam ∈ Ω, IsMinOn (tikhonovMapObj F R lam yEta) Ω xLam → R xLam = R xStar) := by
  obtain ⟨xBar, hxBarMin⟩ := exists_isMinOn_univ_of_continuous_isCoercive hR hCoerc
  obtain ⟨xUnder, hxUnderLS, hxUnderR⟩ := exists_leastSquares_min_R F hR hCoerc (F xStar + η)
  obtain ⟨_, ⟨m, hmPos, hmLe⟩, _⟩ := (noiseAssumptions_def F R xStar η).mp hNoise
  let M : ℝ := max ‖xStar‖ (max ‖xBar‖ ‖xUnder‖) + 1
  have hMpos : 0 < M := by
    linarith [le_trans (norm_nonneg xStar) (le_max_left ‖xStar‖ (max ‖xBar‖ ‖xUnder‖))]
  have hxStarΩ : xStar ∈ closedBall (0 : E) M :=
    mem_closedBall_zero_iff.mpr ((le_max_left _ _).trans (by linarith))
  have hxBarΩ : xBar ∈ closedBall (0 : E) M :=
    mem_closedBall_zero_iff.mpr (((le_max_left _ _).trans (le_max_right _ _)).trans (by linarith))
  have hxUnderΩ : xUnder ∈ closedBall (0 : E) M :=
    mem_closedBall_zero_iff.mpr
      (((le_max_right _ _).trans (le_max_right _ _)).trans (by linarith))
  have hxUnderLS' : IsMinOn (fun z ↦ ‖F z - (F xStar + η)‖ ^ 2) Set.univ xUnder :=
    fun z hz ↦ by simpa only [norm_sub_rev] using hxUnderLS hz
  have hxUnderR' :
      IsMinOn R {z : E | IsMinOn (fun w ↦ ‖F w - (F xStar + η)‖ ^ 2) Set.univ z} xUnder :=
    fun z hz ↦ hxUnderR fun w hw ↦ by simpa only [norm_sub_rev] using hz hw
  obtain ⟨hlPos, hlu, _, _, hExist⟩ := thm_exist_rx_lambda hR (isCompact_closedBall (0 : E) M)
    xStar η hNoise hxBarΩ hxBarMin hxUnderΩ hxUnderLS' hx₀ hLS
  exact ⟨M, hMpos, isCompact_closedBall (0 : E) M, ⟨xStar, hxStarΩ⟩, hxStarΩ,
    ⟨xBar, hxBarΩ, hxBarMin, lt_of_lt_of_le hmPos (hmLe xBar)⟩,
    ⟨xUnder, hxUnderΩ, hxUnderLS', hxUnderR'⟩, hlPos, hlu, hExist⟩

/-- Compactness of any coordinate hypercube `{x | ∀ i, x i ∈ Set.Icc a b}` in
`EuclideanSpace ℝ (Fin Dx)`. -/
theorem isCompact_box {Dx : ℕ} (a b : ℝ) :
    IsCompact {x : EuclideanSpace ℝ (Fin Dx) | ∀ i, x i ∈ Set.Icc a b} := by
  let e := PiLp.homeomorph 2 (fun _ : Fin Dx ↦ ℝ)
  have heq : {x : EuclideanSpace ℝ (Fin Dx) | ∀ i, x i ∈ Set.Icc a b} =
      e.symm '' (Set.univ.pi fun _ : Fin Dx ↦ Set.Icc a b) := by
    ext x
    constructor
    · intro hx
      exact ⟨e x, fun i _ ↦ hx i, e.symm_apply_apply x⟩
    · rintro ⟨y, hy, rfl⟩ i
      exact hy i trivial
  rw [heq]
  exact (isCompact_univ_pi fun _ ↦ isCompact_Icc).image e.symm.continuous

/-- Nonnegative hypercube specialization (`glow_3rd_clean.tex:682`, `Ω = [0, M]^{Dx}`): when
`xStar`, a global `R`-minimizer `xBar`, and a global least-squares minimizer `xUnder` are
coordinatewise nonnegative, there exists `M > 0` such that the compact hypercube
`Ω = [0, M]^{Dx}` contains all three vectors and, whenever `Ω`-minimizers are unique at every
`lam > 0`, yields `lam > 0` admitting a minimizer `xLam ∈ Ω` with `R xLam = R xStar` and
`0 < R xLam`. -/
theorem thm_exist_rx_lambda_nonneg_box {Dx : ℕ} {G : Type*} [NormedAddCommGroup G]
    [InnerProductSpace ℝ G] {F : EuclideanSpace ℝ (Fin Dx) →L[ℝ] G}
    {R : EuclideanSpace ℝ (Fin Dx) → ℝ} (hR : Continuous R)
    (xStar : EuclideanSpace ℝ (Fin Dx)) (η : G) (hNoise : NoiseAssumptions F R xStar η)
    {xBar xUnder : EuclideanSpace ℝ (Fin Dx)}
    (hxStar0 : ∀ i, 0 ≤ xStar i) (hxBar0 : ∀ i, 0 ≤ xBar i) (hxUnder0 : ∀ i, 0 ≤ xUnder i)
    (hxBarMin : IsMinOn R Set.univ xBar)
    (hxUnderMin : IsMinOn (fun z ↦ ‖F z - (F xStar + η)‖ ^ 2) Set.univ xUnder)
    (hx₀ : ∃ x₀ : EuclideanSpace ℝ (Fin Dx), R x₀ < R xStar)
    (hLS : ∀ xEta : EuclideanSpace ℝ (Fin Dx),
      IsMinOn (fun x ↦ ‖F x - (F xStar + η)‖ ^ 2) Set.univ xEta → R xStar < R xEta) :
    ∃ M > 0,
      let Ω : Set (EuclideanSpace ℝ (Fin Dx)) := {x | ∀ i, x i ∈ Set.Icc 0 M}
      IsCompact Ω ∧ xStar ∈ Ω ∧ xBar ∈ Ω ∧ xUnder ∈ Ω ∧
        ((∀ lam > 0, ∀ u₁ ∈ Ω, ∀ u₂ ∈ Ω,
            IsMinOn (tikhonovMapObj F R lam (F xStar + η)) Ω u₁ →
            IsMinOn (tikhonovMapObj F R lam (F xStar + η)) Ω u₂ → R u₁ = R u₂) →
          ∃ lam > 0, ∃ xLam ∈ Ω,
            IsMinOn (tikhonovMapObj F R lam (F xStar + η)) Ω xLam ∧
              R xLam = R xStar ∧ 0 < R xLam) := by
  let M : ℝ := max ‖xStar‖ (max ‖xBar‖ ‖xUnder‖) + 1
  have hMpos : 0 < M := by
    linarith [le_trans (norm_nonneg xStar) (le_max_left ‖xStar‖ (max ‖xBar‖ ‖xUnder‖))]
  have hmem_box : ∀ (v : EuclideanSpace ℝ (Fin Dx)), (∀ i, 0 ≤ v i) → ‖v‖ < M →
      v ∈ {x : EuclideanSpace ℝ (Fin Dx) | ∀ i, x i ∈ Set.Icc 0 M} := fun v hv0 hvM i ↦
    ⟨hv0 i, ((le_abs_self (v i)).trans
      (Real.norm_eq_abs (v i) ▸ PiLp.norm_apply_le v i)).trans hvM.le⟩
  have hxStarΩ := hmem_box xStar hxStar0 ((le_max_left _ _).trans_lt (by linarith))
  have hxBarΩ := hmem_box xBar hxBar0 (((le_max_left _ _).trans (le_max_right _ _)).trans_lt
    (by linarith))
  have hxUnderΩ := hmem_box xUnder hxUnder0 (((le_max_right _ _).trans (le_max_right _ _)).trans_lt
    (by linarith))
  obtain ⟨hlPos, _, _, _, hExist⟩ :=
    thm_exist_rx_lambda hR (isCompact_box 0 M) xStar η hNoise hxBarΩ hxBarMin hxUnderΩ
      hxUnderMin hx₀ hLS
  refine ⟨M, hMpos, isCompact_box 0 M, hxStarΩ, hxBarΩ, hxUnderΩ, fun hConst ↦ ?_⟩
  obtain ⟨lam, hlamPos, hxLam, _⟩ := hExist (fun _ ↦ hConst _ hlPos)
  exact ⟨lam, hlamPos, hxLam⟩

end ExistRxLambda

end Papers.arxiv_2409_16564
