module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhaolei Cui, Yuebao Wang, "A Breiman's
   theorem for conditional dependent random vector and its applications to risk theory",
   arXiv:2404.17404, https://arxiv.org/abs/2404.17404. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2404_17404.BreimanCD

/-!
# Corollaries and Moment-Reduction Example for Conditional-Dependence Breiman (Subsection 2.2)

This module formalizes Corollaries 2.1–2.4, Remark 2.1(i), and Repaired Example 2.1 of Zhaolei Cui
and Yuebao Wang (`arXiv:2404.17404`), specializing Theorem 2.1 (`thm2_1_breiman_cd`) to bivariate
Sarmanov, Frank, Ali–Mikhail–Haq, and difference-type conditionally dependent random vectors.

## Main declarations

- `corol2_1_sarmanov`, `corol2_2_frank`, `corol2_3_amh`, `corol2_4_diff`: Corollaries 2.1–2.4.
- `rem2_1_moment_bound_of_isCondDepWith`: Remark 2.1(i) upper bound `E[Y^β s(Y)] ≤ C E[Y^β]`.
- `ex2_1_no_pos_mean_zero_kernel`, `ex2_1_moment_reduction_sarmanov`,
  `ex2_1_bivariate_sarmanov_witness_breiman_cd`: refutation of the literal `φ₁ > 0` mean-zero
  condition in Example 2.1 (`main.tex`, line 717), repaired sign-changing Sarmanov moment-reduction
  construction, and complete bivariate Sarmanov witness where `E[Y^α] = ∞` (so Theorem 1.C fails to
  apply) while Theorem 2.1 applies via `E[Y^{α + ε} s(Y)] < ∞`.

## Source correspondence

- `main.tex` (`arXiv:2404.17404`), lines 685–754 (Corollaries
  2.1–2.4, Remark 2.1, and Example 2.1).
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped Topology Asymptotics

namespace Papers.arxiv_2404_17404

/-! ### Corollaries 2.1–2.4, Remark 2.1, and Repaired Example 2.1 -/

section CorollariesAndExample

/-- **Corollary 2.1 (Sarmanov conditional-dependence Breiman theorem)**: combining Proposition 2.1
and Theorem 2.1 for a bivariate Sarmanov vector `(X, Y)` with `s(y) = 1 + θ d₁ φ₂(y)`. -/
theorem corol2_1_sarmanov {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X Y : Ω → ℝ} {θ α d₁ : ℝ} {φ₁ φ₂ : ℝ → ℝ}
    (hX : Measurable X) (hY : Measurable Y)
    (hS : IsBivariateSarmanov P X Y θ φ₁ φ₂) (hYpos : ∀ᵐ ω ∂P, 0 < Y ω)
    (hα : 0 ≤ α) (hF : Asymptotics.IsRegularlyVarying (fun x ↦ 1 - cdf (P.map X) x) (-α))
    (hLighter : HasLighterTail (cdf (P.map Y)) (cdf (P.map X)))
    (hφ₁ : Tendsto φ₁ atTop (𝓝 d₁)) (hφ₂_cont : ContinuousOn φ₂ (Set.Ioi 0))
    (hs_lb : ∃ c > 0, ∀ y ∈ ProbabilityTheory.rightPosSupport (P.map Y),
      c ≤ 1 + θ * d₁ * φ₂ y)
    (hcond : (∃ ε > 0, Integrable (fun ω ↦ (Y ω) ^ (α + ε) * (1 + θ * d₁ * φ₂ (Y ω))) P) ∨
      (Integrable (fun ω ↦ (Y ω) ^ α * (1 + θ * d₁ * φ₂ (Y ω))) P ∧
        ∃ (g L : ℝ → ℝ), Asymptotics.IsSlowlyVarying L ∧ (∀ x > 0, 0 < L x) ∧
          ((fun x ↦ 1 - cdf (P.map X) x) ~[atTop] (fun x ↦ x ^ (-α) * L x)) ∧
          CutoffFor g (cdf (P.map Y)) (cdf (P.map X)) ∧
          ∃ C : ℝ, ∀ᶠ x in atTop, ∀ y ∈ Set.Icc 1 (x * g x), L (x / y) / L x ≤ C)) :
    0 < ∫ ω, (Y ω) ^ α * (1 + θ * d₁ * φ₂ (Y ω)) ∂P ∧
      Asymptotics.IsRegularlyVarying (fun x ↦ 1 - cdf (P.map (fun ω ↦ X ω * Y ω)) x) (-α) ∧
      (fun x ↦ 1 - cdf (P.map (fun ω ↦ X ω * Y ω)) x) ~[atTop]
        (fun x ↦ (∫ ω, (Y ω) ^ α * (1 + θ * d₁ * φ₂ (Y ω)) ∂P) * (1 - cdf (P.map X) x)) := by
  have _ : IsProbabilityMeasure (P.map X) :=
    (Measure.isProbabilityMeasure_map_iff hX.aemeasurable).mpr inferInstance
  have _ : IsProbabilityMeasure (P.map Y) :=
    (Measure.isProbabilityMeasure_map_iff hY.aemeasurable).mpr inferInstance
  have hinfF := hasInfiniteRightEndpoint_of_isRegularlyVarying_one_sub hF
  have hCD := prop2_1_sarmanov_isCondDepWith hS hYpos hinfF hφ₁ hφ₂_cont hs_lb
  let s_ext := extendSupport (ProbabilityTheory.rightPosSupport (P.map Y))
    (fun y ↦ 1 + θ * d₁ * φ₂ y)
  have hae_supp : ∀ᵐ ω ∂P, Y ω ∈ ProbabilityTheory.rightPosSupport (P.map Y) := by
    refine ae_of_ae_map hY.aemeasurable ?_
    have h1 : ∀ᵐ y ∂(P.map Y), 0 < y :=
      (ae_map_iff hY.aemeasurable measurableSet_Ioi).mpr hYpos
    have h2 : ∀ᵐ y ∂(P.map Y), y ∈ Set.Ioi (0 : ℝ) →
        y ∈ ProbabilityTheory.rightPosSupport (P.map Y) := by
      rw [ae_iff]
      convert ProbabilityTheory.measure_Ioi_diff_rightPosSupport_eq_zero (P.map Y) using 2
      ext y; simp
    exact h1.and h2 |>.mono fun _ ⟨h1', h2'⟩ ↦ h2' h1'
  have hae_eq : ∀ β : ℝ,
      (fun ω ↦ (Y ω) ^ β * s_ext (Y ω)) =ᵐ[P]
        (fun ω ↦ (Y ω) ^ β * (1 + θ * d₁ * φ₂ (Y ω))) := fun β ↦
    hae_supp.mono fun ω hω ↦ by dsimp only [s_ext]; rw [extendSupport_of_mem hω]
  have hcond' : (∃ ε > 0, Integrable (fun ω ↦ (Y ω) ^ (α + ε) * s_ext (Y ω)) P) ∨
      (Integrable (fun ω ↦ (Y ω) ^ α * s_ext (Y ω)) P ∧
        ∃ (g L : ℝ → ℝ), Asymptotics.IsSlowlyVarying L ∧ (∀ x > 0, 0 < L x) ∧
          ((fun x ↦ 1 - cdf (P.map X) x) ~[atTop] (fun x ↦ x ^ (-α) * L x)) ∧
          CutoffFor g (cdf (P.map Y)) (cdf (P.map X)) ∧
          ∃ C : ℝ, ∀ᶠ x in atTop, ∀ y ∈ Set.Icc 1 (x * g x), L (x / y) / L x ≤ C) :=
    hcond.elim
      (fun ⟨ε, hε, hi⟩ ↦ Or.inl ⟨ε, hε, hi.congr (hae_eq (α + ε)).symm⟩)
      (fun ⟨hi, rest⟩ ↦ Or.inr ⟨hi.congr (hae_eq α).symm, rest⟩)
  have hres := thm2_1_breiman_cd hX hY hYpos hα hCD hF hLighter hcond'
  have hint_eq : ∫ ω, (Y ω) ^ α * s_ext (Y ω) ∂P =
      ∫ ω, (Y ω) ^ α * (1 + θ * d₁ * φ₂ (Y ω)) ∂P := integral_congr_ae (hae_eq α)
  rw [hint_eq] at hres
  exact hres

/-- **Remark 2.1(i)**: for any uniformly conditionally dependent vector `(X, Y)` with modulating
function `s` and `0 < Y` a.s., there exists `C > 0` such that `E[Y^β s(Y)] ≤ C E[Y^β]`
whenever `E[Y^β] < ∞`. -/
theorem rem2_1_moment_bound_of_isCondDepWith {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X Y : Ω → ℝ} {s : ℝ → ℝ} (hY : Measurable Y)
    (hYpos : ∀ᵐ ω ∂P, 0 < Y ω) (hCD : IsCondDepWith P X Y s) :
    ∃ C > 0, ∀ β : ℝ, Integrable (fun ω ↦ (Y ω) ^ β) P →
      Integrable (fun ω ↦ (Y ω) ^ β * s (Y ω)) P ∧
        ∫ ω, (Y ω) ^ β * s (Y ω) ∂P ≤ C * ∫ ω, (Y ω) ^ β ∂P := by
  have _ : IsProbabilityMeasure (P.map Y) :=
    (Measure.isProbabilityMeasure_map_iff hY.aemeasurable).mpr inferInstance
  obtain ⟨C, hC_pos, hC⟩ := prop2_4_bddAbove hCD
  have hae_supp : ∀ᵐ ω ∂P, Y ω ∈ ProbabilityTheory.rightPosSupport (P.map Y) := by
    refine ae_of_ae_map hY.aemeasurable ?_
    have h1 : ∀ᵐ y ∂(P.map Y), 0 < y :=
      (ae_map_iff hY.aemeasurable measurableSet_Ioi).mpr hYpos
    have h2 : ∀ᵐ y ∂(P.map Y), y ∈ Set.Ioi (0 : ℝ) →
        y ∈ ProbabilityTheory.rightPosSupport (P.map Y) := by
      rw [ae_iff]
      convert ProbabilityTheory.measure_Ioi_diff_rightPosSupport_eq_zero (P.map Y) using 2
      ext y; simp
    exact h1.and h2 |>.mono fun _ ⟨h1', h2'⟩ ↦ h2' h1'
  obtain ⟨hs_meas, hs_pos, _, _, _⟩ := (isCondDepWith_iff P X Y s).mp hCD
  refine ⟨C, hC_pos, fun β hY_int ↦ ?_⟩
  have hint_prod : Integrable (fun ω ↦ (Y ω) ^ β * s (Y ω)) P := by
    refine (hY_int.const_mul C).mono'
      (((hY.pow_const β).mul (hs_meas.comp hY)).aestronglyMeasurable) ?_
    filter_upwards [hYpos, hae_supp] with ω hy0 hy_supp
    have hsy_pos : 0 < s (Y ω) := hs_pos (Y ω) hy0
    have hyb_nn : 0 ≤ (Y ω) ^ β := Real.rpow_nonneg hy0.le β
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hyb_nn hsy_pos.le), mul_comm C]
    exact mul_le_mul_of_nonneg_left (hC (Y ω) hy_supp) hyb_nn
  refine ⟨hint_prod, ?_⟩
  rw [← integral_const_mul]
  refine integral_mono_ae hint_prod (hY_int.const_mul C) ?_
  filter_upwards [hYpos, hae_supp] with ω hy0 hy_supp
  rw [mul_comm C]
  exact mul_le_mul_of_nonneg_left (hC (Y ω) hy_supp) (Real.rpow_nonneg hy0.le β)

/-- **Refutation of the literal kernel requirement in Example 2.1 (`main.tex`, line 717)**: on any
probability space, no integrable `φ₁ ∘ X` with `φ₁(x) > 0` everywhere can satisfy
`∫ ω, φ₁ (X ω) ∂P = 0` (its expectation is strictly positive). Moreover, for `s₀(y) = c / (1 + y)`
(`c > 0`), no uniform positive lower bound `c₀ ≤ s₀(y)` can hold across an unbounded set `D`. -/
theorem ex2_1_no_pos_mean_zero_kernel :
    (∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (X : Ω → ℝ) (φ₁ : ℝ → ℝ),
      Integrable (fun ω ↦ φ₁ (X ω)) P → (∀ x : ℝ, 0 < φ₁ x) →
      ∫ ω, φ₁ (X ω) ∂P ≠ 0) ∧
    (∀ {c : ℝ}, 0 < c → ∀ {D : Set ℝ}, (∀ M : ℝ, ∃ y ∈ D, M < y) →
      ¬ ∃ c₀ > 0, ∀ y ∈ D, c₀ ≤ c / (1 + y)) := by
  refine ⟨fun P _ X φ₁ hint hpos ↦ ?_, fun {c} hc {D} hD ⟨c₀, hc₀, hlb⟩ ↦ ?_⟩
  · refine ( ?_ : 0 < ∫ ω, φ₁ (X ω) ∂P).ne'
    rw [integral_pos_iff_support_of_nonneg_ae
      (Eventually.of_forall fun ω ↦ (hpos (X ω)).le) hint]
    have hsupp : Function.support (fun ω ↦ φ₁ (X ω)) = Set.univ := by
      ext ω; simp [(hpos (X ω)).ne']
    rw [hsupp, measure_univ]
    exact zero_lt_one
  · obtain ⟨y, hyD, hy_gt⟩ := hD (c / c₀)
    have hy_pos : 0 < y := (div_pos hc hc₀).trans hy_gt
    have hle := hlb y hyD
    have hmul := (le_div_iff₀ (by linarith : 0 < 1 + y)).mp hle
    have hcc : c₀ * (c / c₀) = c := mul_div_cancel₀ c hc₀.ne'
    nlinarith

/-- **Repaired Example 2.1**: given `0 < Y` a.s. and a sign-changing measurable `φ₁` satisfying
`-(1 / θ) ≤ φ₁(x) ≤ d₁` (repairing `main.tex`, line 717, where `φ₁ > 0` and `E[φ₁(X)] = 0` are
incompatible; see `ex2_1_no_pos_mean_zero_kernel`), setting `θ = (d₁ E[1/(1+Y)])⁻¹` and
`φ₂(y) = 1/(1+y) - 1/(θ d₁)` produces `θ > 0`, continuous `φ₂` on `(0, ∞)`, `E[φ₂(Y)] = 0`,
`s(y) = 1 + θ d₁ φ₂(y) = θ d₁ / (1 + y) > 0`, nonnegativity of `1 + θ φ₁(x) φ₂(y)` on
`ℝ × (0, ∞)`, and the reduced moment bound `E[Y^α / (1 + Y)] ≤ P(Y ≤ 1) + E[Y^{α - 1} 1_{Y > 1}]`.
-/
theorem ex2_1_moment_reduction_sarmanov {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Y : Ω → ℝ} {φ₁ : ℝ → ℝ} {d₁ : ℝ}
    (hY : Measurable Y) (hYpos : ∀ᵐ ω ∂P, 0 < Y ω) (hd₁_pos : 0 < d₁)
    (hinv_int : Integrable (fun ω ↦ 1 / (1 + Y ω)) P)
    (hinv_pos : 0 < ∫ ω, 1 / (1 + Y ω) ∂P) :
    let θ : ℝ := 1 / (d₁ * ∫ ω, 1 / (1 + Y ω) ∂P)
    let φ₂ : ℝ → ℝ := fun y ↦ 1 / (1 + y) - 1 / (θ * d₁)
    0 < θ ∧
      ContinuousOn φ₂ (Set.Ioi 0) ∧
      (∀ y > 0, 1 + θ * d₁ * φ₂ y = θ * d₁ / (1 + y) ∧ 0 < 1 + θ * d₁ * φ₂ y) ∧
      Integrable (fun ω ↦ φ₂ (Y ω)) P ∧
      ∫ ω, φ₂ (Y ω) ∂P = 0 ∧
      (∀ (x y : ℝ), -(1 / θ) ≤ φ₁ x → φ₁ x ≤ d₁ → 0 < y → 0 ≤ 1 + θ * φ₁ x * φ₂ y) ∧
      (∀ α : ℝ, 0 ≤ α → Integrable (fun ω ↦ (Y ω) ^ α * (1 / (1 + Y ω))) P →
        IntegrableOn (fun ω ↦ (Y ω) ^ (α - 1)) {ω | 1 < Y ω} P →
        ∫ ω, (Y ω) ^ α * (1 / (1 + Y ω)) ∂P ≤
          P.real {ω | Y ω ≤ 1} +
            ∫ ω in {ω | 1 < Y ω}, (Y ω) ^ (α - 1) ∂P) := by
  let θ : ℝ := 1 / (d₁ * ∫ ω, 1 / (1 + Y ω) ∂P)
  let φ₂ : ℝ → ℝ := fun y ↦ 1 / (1 + y) - 1 / (θ * d₁)
  have hθ_pos : 0 < θ := one_div_pos.mpr (mul_pos hd₁_pos hinv_pos)
  have hθd₁ : θ * d₁ = 1 / ∫ ω, 1 / (1 + Y ω) ∂P := by
    dsimp [θ]; field_simp [hd₁_pos.ne', hinv_pos.ne']
  have hφ₂_cont : ContinuousOn φ₂ (Set.Ioi 0) := fun y hy ↦ by
    have hne : (1 : ℝ) + y ≠ 0 := by linarith [show (0 : ℝ) < y from hy]
    exact ((continuousAt_const.div (continuousAt_const.add continuousAt_id) hne).sub
      continuousAt_const).continuousWithinAt
  have hs_eq : ∀ y > 0, 1 + θ * d₁ * φ₂ y = θ * d₁ / (1 + y) ∧ 0 < 1 + θ * d₁ * φ₂ y := by
    intro y hy
    have heq : 1 + θ * d₁ * φ₂ y = θ * d₁ / (1 + y) := by
      dsimp [φ₂]; field_simp [hθ_pos.ne', hd₁_pos.ne', (by linarith : (0 : ℝ) < 1 + y).ne']; ring
    exact ⟨heq, heq ▸ div_pos (mul_pos hθ_pos hd₁_pos) (by linarith)⟩
  have hφ₂_int : Integrable (fun ω ↦ φ₂ (Y ω)) P := hinv_int.sub (integrable_const _)
  have hφ₂_exp : ∫ ω, φ₂ (Y ω) ∂P = 0 := by
    dsimp [φ₂]
    rw [integral_sub hinv_int (integrable_const _), integral_const, smul_eq_mul,
      Measure.real, measure_univ, ENNReal.toReal_one, one_mul, hθd₁, one_div_one_div, sub_self]
  refine ⟨hθ_pos, hφ₂_cont, hs_eq, hφ₂_int, hφ₂_exp,
    fun x y hx_lb hx_ub hy ↦ ?_, fun α hα h_lhs h_rhs ↦ ?_⟩
  · rcases le_or_gt 0 (φ₁ x) with hx0 | hx0
    · have hφ₂_lb : -(1 / (θ * d₁)) ≤ φ₂ y := by
        dsimp [φ₂]; linarith [div_nonneg zero_le_one (by linarith : (0 : ℝ) ≤ 1 + y)]
      have hmul : θ * φ₁ x * (-(1 / (θ * d₁))) ≤ θ * φ₁ x * φ₂ y :=
        mul_le_mul_of_nonneg_left hφ₂_lb (mul_nonneg hθ_pos.le hx0)
      have hsimp : θ * φ₁ x * (-(1 / (θ * d₁))) = -(φ₁ x / d₁) := by
        field_simp [hθ_pos.ne', hd₁_pos.ne']
      have hdiv_le : φ₁ x / d₁ ≤ 1 := (div_le_one hd₁_pos).mpr hx_ub
      linarith
    · have hφ₂_ub : φ₂ y ≤ 1 := by
        dsimp [φ₂]
        have h1 : 1 / (1 + y) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
        have h2 : 0 ≤ 1 / (θ * d₁) := by positivity
        linarith
      have hmul : θ * φ₁ x * 1 ≤ θ * φ₁ x * φ₂ y :=
        mul_le_mul_of_nonpos_left hφ₂_ub (mul_nonpos_of_nonneg_of_nonpos hθ_pos.le hx0.le)
      have hθx : -1 ≤ θ * φ₁ x := by
        have hlb' : -(1 / θ) ≤ φ₁ x := hx_lb
        rw [← neg_div] at hlb'
        have := (div_le_iff₀' hθ_pos).mp hlb'
        linarith
      linarith
  · let A : Set Ω := {ω | Y ω ≤ 1}
    have hA : MeasurableSet A := measurableSet_le hY measurable_const
    have hAc : Aᶜ = {ω | 1 < Y ω} := by ext ω; simp [A]
    rw [← integral_add_compl hA h_lhs, hAc]
    refine add_le_add ?_ ?_
    · have hconst : ∫ _ in A, (1 : ℝ) ∂P = P.real A := by
        rw [setIntegral_const, smul_eq_mul, mul_one]
      rw [← hconst]
      refine setIntegral_mono_on_ae h_lhs.integrableOn
        (integrableOn_const (measure_ne_top P _)) hA ?_
      filter_upwards [hYpos] with ω hy0 hωA
      have h1 : (Y ω) ^ α ≤ 1 := Real.rpow_le_one hy0.le hωA hα
      have h2 : 1 / (1 + Y ω) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
      nlinarith [Real.rpow_nonneg hy0.le α,
        div_nonneg zero_le_one (by linarith : (0 : ℝ) ≤ 1 + Y ω)]
    · refine setIntegral_mono_on h_lhs.integrableOn h_rhs (measurableSet_lt measurable_const hY) ?_
      intro ω hω
      have hy1 : 1 < Y ω := hω
      have hy0 : 0 < Y ω := zero_lt_one.trans hy1
      have hinv_le : 1 / (1 + Y ω) ≤ (Y ω) ^ (-1 : ℝ) := by
        rw [Real.rpow_neg_one, one_div]
        exact inv_anti₀ hy0 (by linarith)
      calc (Y ω) ^ α * (1 / (1 + Y ω))
          ≤ (Y ω) ^ α * (Y ω) ^ (-1 : ℝ) :=
            mul_le_mul_of_nonneg_left hinv_le (Real.rpow_nonneg hy0.le α)
        _ = (Y ω) ^ (α + (-1 : ℝ)) := (Real.rpow_add hy0 α (-1)).symm
        _ = (Y ω) ^ (α - 1) := by rw [← sub_eq_add_neg]

/-- **Corollary 2.2 (Frank conditional-dependence Breiman theorem)**: combining Proposition 2.2
and Theorem 2.1 for a bivariate Frank vector `(X, Y)` with `θ > 0` and atomless `Y`. -/
theorem corol2_2_frank {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X Y : Ω → ℝ} {θ α : ℝ}
    (hX : Measurable X) (hY : Measurable Y) [NullSingletonClass (P.map Y)]
    (hYpos : ∀ᵐ ω ∂P, 0 < Y ω) (hα : 0 ≤ α)
    (hF : Asymptotics.IsRegularlyVarying (fun x ↦ 1 - cdf (P.map X) x) (-α))
    (hLighter : HasLighterTail (cdf (P.map Y)) (cdf (P.map X)))
    (hFrank : IsBivariateFrank P X Y θ)
    (hcond : (∃ ε > 0, Integrable (fun ω ↦ (Y ω) ^ (α + ε) *
        (θ * Real.exp (-θ * (1 - cdf (P.map Y) (Y ω))) / (1 - Real.exp (-θ)))) P) ∨
      (Integrable (fun ω ↦ (Y ω) ^ α *
          (θ * Real.exp (-θ * (1 - cdf (P.map Y) (Y ω))) / (1 - Real.exp (-θ)))) P ∧
        ∃ (g L : ℝ → ℝ), Asymptotics.IsSlowlyVarying L ∧ (∀ x > 0, 0 < L x) ∧
          ((fun x ↦ 1 - cdf (P.map X) x) ~[atTop] (fun x ↦ x ^ (-α) * L x)) ∧
          CutoffFor g (cdf (P.map Y)) (cdf (P.map X)) ∧
          ∃ C : ℝ, ∀ᶠ x in atTop, ∀ y ∈ Set.Icc 1 (x * g x), L (x / y) / L x ≤ C)) :
    let s : ℝ → ℝ := fun y ↦ θ * Real.exp (-θ * (1 - cdf (P.map Y) y)) / (1 - Real.exp (-θ))
    0 < ∫ ω, (Y ω) ^ α * s (Y ω) ∂P ∧
      Asymptotics.IsRegularlyVarying (fun x ↦ 1 - cdf (P.map (fun ω ↦ X ω * Y ω)) x) (-α) ∧
      (fun x ↦ 1 - cdf (P.map (fun ω ↦ X ω * Y ω)) x) ~[atTop]
        (fun x ↦ (∫ ω, (Y ω) ^ α * s (Y ω) ∂P) * (1 - cdf (P.map X) x)) := by
  have _ : IsProbabilityMeasure (P.map X) :=
    (Measure.isProbabilityMeasure_map_iff hX.aemeasurable).mpr inferInstance
  have hinfF := hasInfiniteRightEndpoint_of_isRegularlyVarying_one_sub hF
  exact thm2_1_breiman_cd hX hY hYpos hα
    (prop2_2_frank_isCondDepWith hX hY hinfF hFrank) hF hLighter hcond

/-- **Corollary 2.3 (AMH conditional-dependence Breiman theorem)**: combining Proposition 2.3
and Theorem 2.1 for a bivariate AMH vector `(X, Y)` with `θ ∈ (-1, 1)` and atomless `Y`. -/
theorem corol2_3_amh {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X Y : Ω → ℝ} {θ α : ℝ}
    (hX : Measurable X) (hY : Measurable Y) [NullSingletonClass (P.map Y)]
    (hYpos : ∀ᵐ ω ∂P, 0 < Y ω) (hα : 0 ≤ α)
    (hF : Asymptotics.IsRegularlyVarying (fun x ↦ 1 - cdf (P.map X) x) (-α))
    (hLighter : HasLighterTail (cdf (P.map Y)) (cdf (P.map X)))
    (hAMH : IsBivariateAMH P X Y θ) (hθ_gt : -1 < θ)
    (hcond : (∃ ε > 0, Integrable (fun ω ↦ (Y ω) ^ (α + ε) *
        (1 + θ * (1 - 2 * (1 - cdf (P.map Y) (Y ω))))) P) ∨
      (Integrable (fun ω ↦ (Y ω) ^ α *
          (1 + θ * (1 - 2 * (1 - cdf (P.map Y) (Y ω))))) P ∧
        ∃ (g L : ℝ → ℝ), Asymptotics.IsSlowlyVarying L ∧ (∀ x > 0, 0 < L x) ∧
          ((fun x ↦ 1 - cdf (P.map X) x) ~[atTop] (fun x ↦ x ^ (-α) * L x)) ∧
          CutoffFor g (cdf (P.map Y)) (cdf (P.map X)) ∧
          ∃ C : ℝ, ∀ᶠ x in atTop, ∀ y ∈ Set.Icc 1 (x * g x), L (x / y) / L x ≤ C)) :
    let s : ℝ → ℝ := fun y ↦ 1 + θ * (1 - 2 * (1 - cdf (P.map Y) y))
    0 < ∫ ω, (Y ω) ^ α * s (Y ω) ∂P ∧
      Asymptotics.IsRegularlyVarying (fun x ↦ 1 - cdf (P.map (fun ω ↦ X ω * Y ω)) x) (-α) ∧
      (fun x ↦ 1 - cdf (P.map (fun ω ↦ X ω * Y ω)) x) ~[atTop]
        (fun x ↦ (∫ ω, (Y ω) ^ α * s (Y ω) ∂P) * (1 - cdf (P.map X) x)) := by
  have _ : IsProbabilityMeasure (P.map X) :=
    (Measure.isProbabilityMeasure_map_iff hX.aemeasurable).mpr inferInstance
  have hinfF := hasInfiniteRightEndpoint_of_isRegularlyVarying_one_sub hF
  exact thm2_1_breiman_cd hX hY hYpos hα
    (prop2_3_amh_isCondDepWith hX hY hinfF hθ_gt hAMH) hF hLighter hcond

/-- **Corollary 2.4 (difference-type conditional-dependence Breiman theorem)**: combining
Proposition 2.5 and Theorem 2.1 for `(ξ - η, η)`. -/
theorem corol2_4_diff {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ξ η : Ω → ℝ} {s₀ : ℝ → ℝ} {α : ℝ}
    (hξ : Measurable ξ) (hη : Measurable η)
    (hCD : IsCondDepWith P ξ η s₀) (hηpos : ∀ᵐ ω ∂P, 0 < η ω)
    (hs₀_cont : ContinuousOn s₀ (Set.Ioi 0))
    (hlong : IsLongTailed (cdf (P.map ξ)))
    (hbdd : ∃ B : ℝ, ∀ y ∈ ProbabilityTheory.rightPosSupport (P.map η), y ≤ B)
    (hlim_rc : ∀ y ∈ ProbabilityTheory.rightPosSupport (P.map η), ∀ z : ℝ,
      ContinuousWithinAt (fun u ↦ condTailLim P ξ η u y) (Set.Ici z) z)
    (hα : 0 ≤ α)
    (hF : Asymptotics.IsRegularlyVarying
      (fun x ↦ 1 - cdf (P.map (fun ω ↦ ξ ω - η ω)) x) (-α))
    (hLighter : HasLighterTail (cdf (P.map η)) (cdf (P.map (fun ω ↦ ξ ω - η ω))))
    (hcond : (∃ ε > 0, Integrable (fun ω ↦ (η ω) ^ (α + ε) *
        (s₀ (η ω) / ∫ ω', s₀ (η ω') ∂P)) P) ∨
      (Integrable (fun ω ↦ (η ω) ^ α * (s₀ (η ω) / ∫ ω', s₀ (η ω') ∂P)) P ∧
        ∃ (g L : ℝ → ℝ), Asymptotics.IsSlowlyVarying L ∧ (∀ x > 0, 0 < L x) ∧
          ((fun x ↦ 1 - cdf (P.map (fun ω ↦ ξ ω - η ω)) x) ~[atTop]
            (fun x ↦ x ^ (-α) * L x)) ∧
          CutoffFor g (cdf (P.map η)) (cdf (P.map (fun ω ↦ ξ ω - η ω))) ∧
          ∃ C : ℝ, ∀ᶠ x in atTop, ∀ y ∈ Set.Icc 1 (x * g x), L (x / y) / L x ≤ C)) :
    let s : ℝ → ℝ := fun y ↦ s₀ y / ∫ ω', s₀ (η ω') ∂P
    ContinuousOn s (Set.Ioi 0) ∧
      0 < ∫ ω, (η ω) ^ α * s (η ω) ∂P ∧
      Asymptotics.IsRegularlyVarying
        (fun x ↦ 1 - cdf (P.map (fun ω ↦ (ξ ω - η ω) * η ω)) x) (-α) ∧
      (fun x ↦ 1 - cdf (P.map (fun ω ↦ (ξ ω - η ω) * η ω)) x) ~[atTop]
        (fun x ↦ (∫ ω, (η ω) ^ α * s (η ω) ∂P) *
          (1 - cdf (P.map (fun ω ↦ ξ ω - η ω)) x)) := by
  obtain ⟨hCD_diff, hs_cont⟩ :=
    prop2_5_diff_isCondDepWith hξ hη hCD hηpos hs₀_cont hlong hbdd hlim_rc
  exact ⟨hs_cont, thm2_1_breiman_cd (hξ.sub hη) hη hηpos hα hCD_diff hF hLighter hcond⟩

/-- **Complete bivariate Sarmanov witness for Example 2.1 (`main.tex`, lines 715–736)**: constructs
a proper bivariate Sarmanov probability law `P₀` on `ℝ × ℝ` with `X ~ paretoMeasure 1 1` (`α = 1`),
`Y = exp(Z) / (1 + Z)` (`Z ~ expMeasure 1`), eventually-constant sign-changing `φ₁(x) → 1`, and
`s(y) = θ / (1 + y)` on `rightPosSupport` such that:
1. `(X, Y)` satisfies `IsCondDepWith P₀ Prod.fst Prod.snd s`, `1 - F ∈ R_{-1}`,
   `HasLighterTail (cdf (P₀.map Prod.snd)) (cdf (P₀.map Prod.fst))`, and
   `E[Y^{1 + 1/2} s(Y)] < ∞` (so Theorem 2.1 Case (i) applies and yields
   `P₀(X Y > x) ~ E[Y s(Y)] (1 - F(x))`);
2. `E[Y] = ∞` (`¬ Integrable Prod.snd P₀`, with arbitrarily large truncated first moments), so
   Theorem 1.C fails to apply (`E[Y^α] = ∞`) even though Theorem 2.1 succeeds. -/
theorem ex2_1_bivariate_sarmanov_witness_breiman_cd :
    ∃ (P₀ : Measure (ℝ × ℝ)) (θ : ℝ) (φ₁ φ₂ s : ℝ → ℝ),
      IsProbabilityMeasure P₀ ∧
      IsProperBivariateSarmanov P₀ Prod.fst Prod.snd θ φ₁ φ₂ ∧
      P₀.map Prod.fst = paretoMeasure 1 1 ∧
      (∀ᵐ p ∂P₀, (1 : ℝ) ≤ p.1 ∧ (1 : ℝ) ≤ p.2) ∧
      Tendsto φ₁ atTop (𝓝 (1 : ℝ)) ∧
      ContinuousOn φ₂ (Set.Ioi 0) ∧
      (∀ y > 0, 1 + θ * 1 * φ₂ y = θ / (1 + y) ∧ 0 < 1 + θ * 1 * φ₂ y) ∧
      IsCondDepWith P₀ Prod.fst Prod.snd s ∧
      (∀ᵐ p ∂P₀, s p.2 = θ / (1 + p.2)) ∧
      Asymptotics.IsRegularlyVarying (fun x ↦ 1 - cdf (P₀.map Prod.fst) x) (-1) ∧
      HasLighterTail (cdf (P₀.map Prod.snd)) (cdf (P₀.map Prod.fst)) ∧
      Integrable (fun p ↦ p.2 ^ (1 + (1 / 2 : ℝ)) * s p.2) P₀ ∧
      ¬ Integrable Prod.snd P₀ ∧
      (∀ N : ℕ, ∃ M ≥ (1 : ℝ), (N : ℝ) / 2 ≤ ∫ y in Set.Icc 1 M, y ∂(P₀.map Prod.snd)) ∧
      0 < ∫ p, p.2 ^ (1 : ℝ) * s p.2 ∂P₀ ∧
      (fun x ↦ 1 - cdf (P₀.map (fun p ↦ p.1 * p.2)) x) ~[atTop]
        (fun x ↦ (∫ p, p.2 ^ (1 : ℝ) * s p.2 ∂P₀) * (1 - cdf (P₀.map Prod.fst) x)) := by
  let μ : Measure ℝ := paretoMeasure (1 : ℝ) 1
  have hμ_prob : IsProbabilityMeasure μ :=
    isProbabilityMeasure_paretoMeasure zero_lt_one zero_lt_one
  have hsurv_μ : ∀ {x : ℝ}, 1 ≤ x → 1 - cdf μ x = x⁻¹ := fun {x} hx ↦ by
    dsimp only [μ]
    rw [TauCeti.Probability.cdf_paretoMeasure_eq zero_lt_one zero_lt_one x,
      ite_eq_right (not_lt.mpr hx), Real.rpow_one, one_div, sub_sub_cancel]
  have hμ_ge1 : ∀ᵐ x ∂μ, (1 : ℝ) ≤ x := TauCeti.Probability.ae_paretoMeasure_mem_Ici 1 1
  let ψ : ℝ → ℝ := fun z ↦ if 0 < z then Real.exp z / (1 + z) else 1
  have hψ_meas : Measurable ψ :=
    Measurable.ite measurableSet_Ioi
      (Real.measurable_exp.div (measurable_const.add measurable_id)) measurable_const
  have hψ_ge1 : ∀ z : ℝ, 1 ≤ ψ z := fun z ↦ by
    dsimp only [ψ]
    split_ifs with hz
    · exact (one_le_div (by linarith)).mpr (by linarith [Real.add_one_le_exp z])
    · exact le_rfl
  have hexp_prob : IsProbabilityMeasure (expMeasure 1) :=
    isProbabilityMeasure_expMeasure zero_lt_one
  let ν : Measure ℝ := (expMeasure 1).map ψ
  have hν_prob : IsProbabilityMeasure ν :=
    (Measure.isProbabilityMeasure_map_iff hψ_meas.aemeasurable).mpr inferInstance
  have hν_ge1 : ∀ᵐ y ∂ν, (1 : ℝ) ≤ y :=
    (ae_map_iff hψ_meas.aemeasurable measurableSet_Ici).mpr (Eventually.of_forall hψ_ge1)
  have hν_pos : ∀ᵐ y ∂ν, (0 : ℝ) < y := hν_ge1.mono fun y hy ↦ zero_lt_one.trans_le hy
  have hinv_meas : Measurable (fun y : ℝ ↦ 1 / (1 + y)) :=
    measurable_const.div (measurable_const.add measurable_id)
  have hinv_int : Integrable (fun y : ℝ ↦ 1 / (1 + y)) ν :=
    Integrable.of_bound hinv_meas.aestronglyMeasurable 1 (hν_pos.mono fun y hy ↦ by
      rw [Real.norm_eq_abs, abs_of_pos (by positivity)]
      exact div_le_one_of_le₀ (by linarith) (by positivity))
  let m : ℝ := ∫ y, 1 / (1 + y) ∂ν
  have hexp1_ge2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hexp1_le4 : Real.exp 1 ≤ 4 := by
    have h1 : (1 / 2 : ℝ) ≤ Real.exp (-1 / 2) := by linarith [Real.add_one_le_exp (-1 / 2 : ℝ)]
    have h2 : (1 / 4 : ℝ) ≤ Real.exp (-1) := by
      calc (1 / 4 : ℝ) = (1 / 2) * (1 / 2) := by norm_num
        _ ≤ Real.exp (-1 / 2) * Real.exp (-1 / 2) :=
            mul_le_mul h1 h1 (by norm_num) (by positivity)
        _ = Real.exp (-1) := by rw [← Real.exp_add]; norm_num
    have h3 := mul_le_mul_of_nonneg_right h2 (Real.exp_pos 1).le
    rw [← Real.exp_add] at h3
    norm_num at h3
    linarith
  have hexp_neg1_le : Real.exp (-1) ≤ 1 / 2 := by
    have h1 := mul_le_mul_of_nonneg_right hexp1_ge2 (Real.exp_pos (-1)).le
    rw [← Real.exp_add] at h1
    norm_num at h1
    linarith
  have hm_ge : 1 / 10 ≤ m := by
    have hm_map : m = ∫ z, 1 / (1 + ψ z) ∂(expMeasure 1) :=
      integral_map hψ_meas.aemeasurable hinv_meas.aestronglyMeasurable
    have hint_z : Integrable (fun z ↦ 1 / (1 + ψ z)) (expMeasure 1) :=
      (integrable_map_measure hinv_meas.aestronglyMeasurable hψ_meas.aemeasurable).mp hinv_int
    have hnn_z : ∀ᵐ z ∂(expMeasure 1), 0 ≤ 1 / (1 + ψ z) :=
      Eventually.of_forall fun z ↦ by
        have := hψ_ge1 z; positivity
    have hIoc_prob : 1 / 2 ≤ (expMeasure 1).real (Set.Ioc 0 1) := by
      have hu : Set.Ioc (0 : ℝ) 1 ∪ Set.Ioi 1 = Set.Ioi 0 := Set.Ioc_union_Ioi_eq_Ioi zero_le_one
      have hd : Disjoint (Set.Ioc (0 : ℝ) 1) (Set.Ioi 1) :=
        Set.disjoint_left.mpr fun _ h1 h2 ↦ not_lt_of_ge h1.2 h2
      have hm_u := measureReal_union (μ := expMeasure 1) hd measurableSet_Ioi
        (measure_ne_top _ _) (measure_ne_top _ _)
      rw [hu, TauCeti.Probability.measureReal_Ioi_expMeasure zero_lt_one 0,
        TauCeti.Probability.measureReal_Ioi_expMeasure zero_lt_one 1,
        ite_eq_left le_rfl, ite_eq_left zero_le_one] at hm_u
      simp only [one_mul, mul_zero, neg_zero, Real.exp_zero] at hm_u
      linarith
    have hlo_Ioc : (1 / 5 : ℝ) * (expMeasure 1).real (Set.Ioc 0 1) ≤
        ∫ z in Set.Ioc 0 1, 1 / (1 + ψ z) ∂(expMeasure 1) := by
      have hconst : ∫ _ in Set.Ioc (0 : ℝ) 1, (1 / 5 : ℝ) ∂(expMeasure 1) =
          (1 / 5 : ℝ) * (expMeasure 1).real (Set.Ioc 0 1) := by
        rw [setIntegral_const, smul_eq_mul, mul_comm]
      rw [← hconst]
      refine setIntegral_mono_on (integrableOn_const (measure_ne_top _ _))
        hint_z.integrableOn measurableSet_Ioc fun z hz ↦ ?_
      have hψ_le4 : ψ z ≤ 4 := by
        dsimp only [ψ]; rw [ite_eq_left hz.1]
        have h1 : Real.exp z ≤ Real.exp 1 := Real.exp_le_exp.mpr hz.2
        exact (div_le_iff₀ (by linarith [hz.1])).mpr (by linarith [hz.1, h1, hexp1_le4])
      exact (div_le_div_iff₀ (by norm_num) (by linarith [hψ_ge1 z])).mpr (by linarith)
    have hset_le := setIntegral_le_integral hint_z hnn_z (s := Set.Ioc 0 1)
    rw [hm_map]
    nlinarith
  have hm_pos : 0 < m := by linarith
  let φ₁ : ℝ → ℝ := fun x ↦ if x ≤ 11 then -(1 / 10 : ℝ) else 1
  have hφ₁_eq_ind :
      φ₁ = fun x ↦ -(1 / 10 : ℝ) + (11 / 10 : ℝ) * (Set.Ioi 11).indicator (fun _ ↦ (1 : ℝ)) x := by
    ext x; dsimp only [φ₁]
    by_cases hx : x ≤ 11
    · rw [ite_eq_left hx, Set.indicator_of_notMem (by simp [hx]), mul_zero, add_zero]
    · rw [ite_eq_right hx, Set.indicator_of_mem (Set.mem_Ioi.mpr (not_le.mp hx))]
      norm_num
  have hφ₁_meas : Measurable φ₁ := by
    rw [hφ₁_eq_ind]
    exact measurable_const.add (measurable_const.mul (measurable_const.indicator measurableSet_Ioi))
  have hφ₁_int : Integrable φ₁ μ := by
    rw [hφ₁_eq_ind]
    exact (integrable_const _).add
      (((integrableOn_const (C := (1 : ℝ)) (hs := measure_ne_top μ _)).integrable_indicator
        measurableSet_Ioi).const_mul (11 / 10 : ℝ))
  have hφ₁_zero : ∫ x, φ₁ x ∂μ = 0 := by
    rw [hφ₁_eq_ind]
    dsimp only
    rw [integral_add (integrable_const _)
        (((integrableOn_const (C := (1 : ℝ)) (hs := measure_ne_top μ _)).integrable_indicator
          measurableSet_Ioi).const_mul (11 / 10 : ℝ)),
      integral_const, probReal_univ, smul_eq_mul, one_mul, integral_const_mul,
      integral_indicator measurableSet_Ioi, setIntegral_const, smul_eq_mul, mul_one,
      Measure.measureReal_Ioi_eq_one_sub_cdf, hsurv_μ (by norm_num : (1 : ℝ) ≤ 11)]
    norm_num
  have hex_red := ex2_1_moment_reduction_sarmanov (P := ν) (Y := id) (φ₁ := φ₁) (d₁ := 1)
    measurable_id hν_pos zero_lt_one hinv_int hm_pos
  let θ : ℝ := 1 / (1 * ∫ y, 1 / (1 + y) ∂ν)
  let φ₂ : ℝ → ℝ := fun y ↦ 1 / (1 + y) - 1 / (θ * 1)
  obtain ⟨_, hφ₂_cont, _, hφ₂_int, hφ₂_zero, hker_nn, _⟩ := hex_red
  have hθ_eq : θ = 1 / m := by dsimp [θ, m]; ring
  have hθ_pos : 0 < θ := by rw [hθ_eq]; positivity
  have hφ₂_eq : φ₂ = fun y ↦ 1 / (1 + y) - m := by
    ext y; dsimp [φ₂]; rw [hθ_eq, mul_one, one_div_one_div]
  have hφ₂_meas : Measurable φ₂ := by
    rw [hφ₂_eq]; exact hinv_meas.sub measurable_const
  have hφ₁_bounds : ∀ x : ℝ, -(1 / θ) ≤ φ₁ x ∧ φ₁ x ≤ 1 := fun x ↦ by
    have hinv_θ : 1 / θ = m := by rw [hθ_eq, one_div_one_div]
    rw [hinv_θ]
    dsimp only [φ₁]
    split_ifs <;> exact ⟨by linarith, by norm_num⟩
  have hsupp_nn : ∀ x ∈ realSupport μ, ∀ y ∈ ProbabilityTheory.posSupport ν,
      0 ≤ 1 + θ * φ₁ x * φ₂ y :=
    fun x _ y hy ↦ hker_nn x y (hφ₁_bounds x).1 (hφ₁_bounds x).2 hy.1
  have hne₁ : ¬ (φ₁ =ᵐ[μ] 0) := fun hae ↦ by
    have hsub : Set.Ioi (11 : ℝ) ⊆ {x : ℝ | φ₁ x ≠ 0} := fun x (hx : 11 < x) ↦ by
      dsimp only [Set.mem_ofPred_eq, φ₁]
      rw [ite_eq_right (not_le.mpr hx)]
      exact one_ne_zero
    have hpos : 0 < μ (Set.Ioi (11 : ℝ)) :=
      measure_pos_of_measureReal_pos (by
        rw [Measure.measureReal_Ioi_eq_one_sub_cdf, hsurv_μ (by norm_num)]; norm_num)
    exact hpos.ne' (measure_mono_null hsub (ae_iff.mp hae))
  have hne₂ : ¬ (φ₂ =ᵐ[ν] 0) := fun hae ↦ by
    have hae_z : (fun z : ℝ ↦ φ₂ (ψ z)) =ᵐ[expMeasure 1] 0 :=
      ae_of_ae_map hψ_meas.aemeasurable hae
    rcases le_or_gt m (1 / 7) with hm_small | hm_large
    · have hsub : Set.Ioc (0 : ℝ) 1 ⊆ {z : ℝ | φ₂ (ψ z) ≠ 0} := fun z hz ↦ by
        have hψ_le4 : ψ z ≤ 4 := by
          dsimp only [ψ]; rw [ite_eq_left hz.1]
          have h1 : Real.exp z ≤ Real.exp 1 := Real.exp_le_exp.mpr hz.2
          exact (div_le_iff₀ (by linarith [hz.1])).mpr (by linarith [hz.1, h1, hexp1_le4])
        have hge : 1 / 5 ≤ 1 / (1 + ψ z) :=
          (div_le_div_iff₀ (by norm_num) (by linarith [hψ_ge1 z])).mpr (by linarith)
        change φ₂ (ψ z) ≠ 0
        rw [hφ₂_eq]; dsimp only
        linarith
      have hpos : 0 < (expMeasure 1) (Set.Ioc 0 1) := by
        refine measure_pos_of_measureReal_pos ?_
        have hu : Set.Ioc (0 : ℝ) 1 ∪ Set.Ioi 1 = Set.Ioi 0 :=
          Set.Ioc_union_Ioi_eq_Ioi zero_le_one
        have hd : Disjoint (Set.Ioc (0 : ℝ) 1) (Set.Ioi 1) :=
          Set.disjoint_left.mpr fun _ h1 h2 ↦ not_lt_of_ge h1.2 h2
        have hm_u := measureReal_union (μ := expMeasure 1) hd measurableSet_Ioi
          (measure_ne_top _ _) (measure_ne_top _ _)
        rw [hu, TauCeti.Probability.measureReal_Ioi_expMeasure zero_lt_one 0,
          TauCeti.Probability.measureReal_Ioi_expMeasure zero_lt_one 1,
          ite_eq_left le_rfl, ite_eq_left zero_le_one] at hm_u
        simp only [one_mul, mul_zero, neg_zero, Real.exp_zero] at hm_u
        linarith
      exact hpos.ne' (measure_mono_null hsub (ae_iff.mp hae_z))
    · have hsub : Set.Ioc (6 : ℝ) 7 ⊆ {z : ℝ | φ₂ (ψ z) ≠ 0} := fun z hz ↦ by
        have hexp6 : (64 : ℝ) ≤ Real.exp 6 := by
          have hpow : (2 : ℝ) ^ (6 : ℕ) ≤ (Real.exp 1) ^ (6 : ℕ) :=
            pow_le_pow_left₀ (by norm_num) hexp1_ge2 6
          have heq : (Real.exp 1) ^ (6 : ℕ) = Real.exp 6 := by
            rw [← Real.exp_nat_mul]; norm_num
          norm_num at hpow; linarith
        have hψ_ge8 : 8 ≤ ψ z := by
          dsimp only [ψ]; rw [ite_eq_left (by linarith [hz.1] : 0 < z)]
          have h1 : Real.exp 6 ≤ Real.exp z := Real.exp_le_exp.mpr hz.1.le
          exact (le_div_iff₀ (by linarith [hz.1])).mpr (by linarith [hz.2])
        have hle : 1 / (1 + ψ z) ≤ 1 / 9 :=
          (div_le_div_iff₀ (by linarith) (by norm_num)).mpr (by linarith)
        change φ₂ (ψ z) ≠ 0
        rw [hφ₂_eq]; dsimp only
        linarith
      have hpos : 0 < (expMeasure 1) (Set.Ioc 6 7) := by
        refine measure_pos_of_measureReal_pos ?_
        have hu : Set.Ioc (6 : ℝ) 7 ∪ Set.Ioi 7 = Set.Ioi 6 :=
          Set.Ioc_union_Ioi_eq_Ioi (by norm_num)
        have hd : Disjoint (Set.Ioc (6 : ℝ) 7) (Set.Ioi 7) :=
          Set.disjoint_left.mpr fun _ h1 h2 ↦ not_lt_of_ge h1.2 h2
        have hm_u := measureReal_union (μ := expMeasure 1) hd measurableSet_Ioi
          (measure_ne_top _ _) (measure_ne_top _ _)
        rw [hu, TauCeti.Probability.measureReal_Ioi_expMeasure zero_lt_one 6,
          TauCeti.Probability.measureReal_Ioi_expMeasure zero_lt_one 7,
          ite_eq_left (by norm_num), ite_eq_left (by norm_num), one_mul, one_mul] at hm_u
        have hlt : Real.exp (-7) < Real.exp (-6) := Real.exp_lt_exp.mpr (by norm_num)
        linarith
      exact hpos.ne' (measure_mono_null hsub (ae_iff.mp hae_z))
  let P₀ : Measure (ℝ × ℝ) := sarmanovMeasure μ ν θ φ₁ φ₂
  let _ : IsProbabilityMeasure P₀ :=
    sarmanovMeasure_isProbabilityMeasure μ ν θ hφ₁_int hφ₂_int hφ₁_zero hν_pos hsupp_nn
  have hPropS : IsProperBivariateSarmanov P₀ Prod.fst Prod.snd θ φ₁ φ₂ :=
    isProperBivariateSarmanov_sarmanovMeasure μ ν θ hφ₁_meas hφ₂_meas hφ₁_int hφ₂_int
      hφ₁_zero hφ₂_zero hν_pos hsupp_nn hθ_pos.ne' hne₁ hne₂
  have hfst : P₀.map Prod.fst = μ :=
    sarmanovMeasure_fst μ ν θ hφ₁_int hφ₂_int hφ₂_zero hν_pos hsupp_nn
  have hsnd : P₀.map Prod.snd = ν :=
    sarmanovMeasure_snd μ ν θ hφ₁_int hφ₂_int hφ₁_zero hν_pos hsupp_nn
  have hP₀_ge1 : ∀ᵐ p ∂P₀, (1 : ℝ) ≤ p.1 ∧ (1 : ℝ) ≤ p.2 :=
    ((ae_map_iff measurable_fst.aemeasurable measurableSet_Ici).mp (hfst ▸ hμ_ge1)).and
      ((ae_map_iff measurable_snd.aemeasurable measurableSet_Ici).mp (hsnd ▸ hν_ge1))
  have hP₀_pos : ∀ᵐ p ∂P₀, (0 : ℝ) < p.2 :=
    hP₀_ge1.mono fun _ hp ↦ zero_lt_one.trans_le hp.2
  have hF_rv : Asymptotics.IsRegularlyVarying (fun x ↦ 1 - cdf (P₀.map Prod.fst) x) (-1) := by
    rw [hfst]
    have hinf_μ : HasInfiniteRightEndpoint (cdf μ) :=
      hasInfiniteRightEndpoint_cdf_paretoMeasure zero_lt_one zero_lt_one
    refine Asymptotics.isRegularlyVarying_iff.mpr
      ⟨Eventually.of_forall hinf_μ.one_sub_pos, fun c hc ↦ tendsto_const_nhds.congr' ?_⟩
    filter_upwards [eventually_ge_atTop (max 1 (1 / c))] with x hx
    have hx1 : 1 ≤ x := (le_max_left _ _).trans hx
    have hcx1 : 1 ≤ c * x := mul_comm x c ▸ (div_le_iff₀ hc).mp ((le_max_right _ _).trans hx)
    have hx_pos : 0 < x := zero_lt_one.trans_le hx1
    rw [hsurv_μ hcx1, hsurv_μ hx1, mul_inv, Real.rpow_neg_one]
    field_simp [hc.ne', hx_pos.ne']
  have hinfF : HasInfiniteRightEndpoint (cdf (P₀.map Prod.fst)) :=
    hasInfiniteRightEndpoint_of_isRegularlyVarying_one_sub hF_rv
  have hφ₁_ev : φ₁ =ᶠ[atTop] fun _ : ℝ ↦ (1 : ℝ) := by
    filter_upwards [eventually_gt_atTop (11 : ℝ)] with x hx
    dsimp only [φ₁]; rw [ite_eq_right (not_le.mpr hx)]
  have hφ₁_lim : Tendsto φ₁ atTop (𝓝 (1 : ℝ)) := tendsto_const_nhds.congr' hφ₁_ev.symm
  have hs_form : ∀ y > 0, 1 + θ * 1 * φ₂ y = θ / (1 + y) ∧ 0 < 1 + θ * 1 * φ₂ y := fun y hy ↦ by
    have heq : 1 + θ * 1 * φ₂ y = θ / (1 + y) := by
      rw [hφ₂_eq, hθ_eq]
      field_simp [(by linarith : (0 : ℝ) < 1 + y).ne', hm_pos.ne']
      ring
    exact ⟨heq, heq ▸ div_pos hθ_pos (by linarith)⟩
  let s : ℝ → ℝ := extendSupport (ProbabilityTheory.rightPosSupport (P₀.map Prod.snd))
    (fun y ↦ 1 + θ * 1 * φ₂ y)
  have hCD : IsCondDepWith P₀ Prod.fst Prod.snd s :=
    prop2_1_sarmanov_isCondDepWith_of_eventuallyEq hPropS.1 hP₀_pos hinfF hφ₁_ev hφ₂_cont
      fun y hy ↦ (hs_form y hy.1).2
  have hae_supp : ∀ᵐ p ∂P₀, p.2 ∈ ProbabilityTheory.rightPosSupport (P₀.map Prod.snd) := by
    refine ae_of_ae_map measurable_snd.aemeasurable ?_
    have h1 : ∀ᵐ y ∂(P₀.map Prod.snd), 0 < y :=
      (ae_map_iff measurable_snd.aemeasurable measurableSet_Ioi).mpr hP₀_pos
    have h2 : ∀ᵐ y ∂(P₀.map Prod.snd), y ∈ Set.Ioi (0 : ℝ) →
        y ∈ ProbabilityTheory.rightPosSupport (P₀.map Prod.snd) := by
      rw [ae_iff]
      convert ProbabilityTheory.measure_Ioi_diff_rightPosSupport_eq_zero (P₀.map Prod.snd) using 2
      ext y; simp
    exact h1.and h2 |>.mono fun _ ⟨h1', h2'⟩ ↦ h2' h1'
  have hs_ae : ∀ᵐ p ∂P₀, s p.2 = θ / (1 + p.2) :=
    (hae_supp.and hP₀_pos).mono fun p ⟨hp_supp, hp_pos⟩ ↦ by
      dsimp only [s]; rw [extendSupport_of_mem hp_supp, (hs_form p.2 hp_pos).1]
  have hLighter : HasLighterTail (cdf (P₀.map Prod.snd)) (cdf (P₀.map Prod.fst)) := by
    rw [hfst, hsnd, hasLighterTail_iff]
    have hinf_μ : HasInfiniteRightEndpoint (cdf μ) :=
      hasInfiniteRightEndpoint_cdf_paretoMeasure zero_lt_one zero_lt_one
    refine ⟨Eventually.of_forall hinf_μ.one_sub_pos, ?_⟩
    have hlog_top : Tendsto (fun x : ℝ ↦ (1 + Real.log x)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_left _ 1 Real.tendsto_log_atTop)
    refine squeeze_zero' ((eventually_gt_atTop (1 : ℝ)).mono fun x _ ↦
        div_nonneg (sub_nonneg.mpr (cdf_le_one _ _)) (hinf_μ.one_sub_pos x).le)
      ((eventually_gt_atTop (1 : ℝ)).mono fun x (hx : 1 < x) ↦ ?_) hlog_top
    have hx_pos : 0 < x := zero_lt_one.trans hx
    have hlog_pos : 0 < Real.log x := Real.log_pos hx
    let a : ℝ := Real.log (x * (1 + Real.log x))
    have ha_nn : 0 ≤ a := Real.log_nonneg (by nlinarith)
    have hsub_pre : ψ ⁻¹' Set.Ioi x ⊆ Set.Ioi a := fun z (hz : x < ψ z) ↦ by
      have hz_pos : 0 < z := by
        by_contra hle; dsimp only [ψ] at hz; rw [ite_eq_right hle] at hz; linarith
      dsimp only [ψ] at hz; rw [ite_eq_left hz_pos] at hz
      have hmul1 : x * (1 + z) < Real.exp z := (lt_div_iff₀ (by linarith)).mp hz
      have hx_exp : x < Real.exp z := by nlinarith
      have hlog_lt : Real.log x < z := (Real.log_lt_iff_lt_exp hx_pos).mpr hx_exp
      have hmul2 : x * (1 + Real.log x) < Real.exp z := by nlinarith
      exact (Real.log_lt_iff_lt_exp (by positivity)).mpr hmul2
    have hG_le : 1 - cdf ν x ≤ (x * (1 + Real.log x))⁻¹ := by
      rw [← Measure.measureReal_Ioi_eq_one_sub_cdf]
      dsimp only [ν]
      rw [map_measureReal_apply hψ_meas measurableSet_Ioi]
      calc (expMeasure 1).real (ψ ⁻¹' Set.Ioi x)
          ≤ (expMeasure 1).real (Set.Ioi a) :=
            measureReal_mono hsub_pre (measure_ne_top _ _)
        _ = (x * (1 + Real.log x))⁻¹ := by
            rw [TauCeti.Probability.measureReal_Ioi_expMeasure zero_lt_one a,
              ite_eq_left ha_nn, one_mul, Real.exp_neg,
              Real.exp_log (by positivity : 0 < x * (1 + Real.log x))]
    rw [hsurv_μ hx.le]
    calc (1 - cdf ν x) / x⁻¹
        ≤ (x * (1 + Real.log x))⁻¹ / x⁻¹ := div_le_div_of_nonneg_right hG_le (by positivity)
      _ = (1 + Real.log x)⁻¹ := by
          field_simp [hx_pos.ne', (by positivity : (0 : ℝ) < 1 + Real.log x).ne']
  have hint_32 : Integrable (fun p : ℝ × ℝ ↦ p.2 ^ (1 + (1 / 2 : ℝ)) * s p.2) P₀ := by
    have hmeas_g : Measurable (fun y : ℝ ↦ y ^ (1 + (1 / 2 : ℝ)) * (θ / (1 + y))) :=
      (measurable_id.pow_const _).mul (measurable_const.div (measurable_const.add measurable_id))
    have hint_exp : Integrable
        (fun z : ℝ ↦ (ψ z) ^ (1 + (1 / 2 : ℝ)) * (θ / (1 + ψ z))) (expMeasure 1) := by
      have hdom : Integrable (fun z : ℝ ↦ θ * Real.exp ((1 / 2 : ℝ) * z)) (expMeasure 1) :=
        ((TauCeti.Probability.integrable_exp_mul_expMeasure_iff zero_lt_one).mpr
          (by norm_num : (1 / 2 : ℝ) < 1)).const_mul θ
      refine hdom.mono' (hmeas_g.comp hψ_meas).aestronglyMeasurable ?_
      filter_upwards [TauCeti.Probability.ae_pos_expMeasure 1] with z hz
      have hψ1 : 1 ≤ ψ z := hψ_ge1 z
      have hψ_pos : 0 < ψ z := zero_lt_one.trans_le hψ1
      have hψ_le_exp : ψ z ≤ Real.exp z := by
        dsimp only [ψ]; rw [ite_eq_left hz]
        exact div_le_self (Real.exp_pos z).le (by linarith)
      have hdiv_le : θ / (1 + ψ z) ≤ θ * (ψ z) ^ (-1 : ℝ) := by
        rw [Real.rpow_neg_one, div_eq_mul_inv]
        exact mul_le_mul_of_nonneg_left (inv_anti₀ hψ_pos (by linarith)) hθ_pos.le
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.rpow_nonneg hψ_pos.le _)
        (div_nonneg hθ_pos.le (by linarith)))]
      calc (ψ z) ^ (1 + (1 / 2 : ℝ)) * (θ / (1 + ψ z))
          ≤ (ψ z) ^ (1 + (1 / 2 : ℝ)) * (θ * (ψ z) ^ (-1 : ℝ)) :=
            mul_le_mul_of_nonneg_left hdiv_le (Real.rpow_nonneg hψ_pos.le _)
        _ = θ * ((ψ z) ^ (1 + (1 / 2 : ℝ)) * (ψ z) ^ (-1 : ℝ)) := by ring
        _ = θ * (ψ z) ^ (1 / 2 : ℝ) := by
            rw [← Real.rpow_add hψ_pos]; congr 2; ring
        _ ≤ θ * (Real.exp z) ^ (1 / 2 : ℝ) :=
            mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hψ_pos.le hψ_le_exp (by norm_num))
              hθ_pos.le
        _ = θ * Real.exp ((1 / 2 : ℝ) * z) := by
            rw [← Real.exp_mul, mul_comm z (1 / 2 : ℝ)]
    have hint_ν : Integrable (fun y : ℝ ↦ y ^ (1 + (1 / 2 : ℝ)) * (θ / (1 + y))) ν :=
      (integrable_map_measure hmeas_g.aestronglyMeasurable hψ_meas.aemeasurable).mpr hint_exp
    have hint_P₀ : Integrable (fun p : ℝ × ℝ ↦ p.2 ^ (1 + (1 / 2 : ℝ)) * (θ / (1 + p.2))) P₀ :=
      (integrable_map_measure hmeas_g.aestronglyMeasurable measurable_snd.aemeasurable).mp
        (hsnd.symm ▸ hint_ν)
    exact hint_P₀.congr (hs_ae.mono fun p hp ↦ by dsimp only; rw [hp])
  have hdyadic : ∀ N : ℕ,
      (N : ℝ) / 2 ≤ ∫ z in Set.Ioc (0 : ℝ) ((2 : ℝ) ^ N - 1), (1 / (1 + z)) := by
    have hint_Ioc : ∀ {a b : ℝ}, 0 ≤ a → IntegrableOn (fun z : ℝ ↦ 1 / (1 + z)) (Set.Ioc a b) := by
      intro a b ha
      refine (integrableOn_const (C := (1 : ℝ)) (hs := measure_Ioc_lt_top.ne)).mono'
        (measurable_const.div (measurable_const.add measurable_id)).aestronglyMeasurable ?_
      refine ae_restrict_of_forall_mem measurableSet_Ioc fun z hz ↦ ?_
      have hz0 : 0 < z := ha.trans_lt hz.1
      rw [Real.norm_eq_abs, abs_of_pos (by positivity)]
      exact div_le_one_of_le₀ (by linarith) (by positivity)
    intro N
    induction N with
    | zero => simp
    | succ k ih =>
      have hk_nn : 0 ≤ (2 : ℝ) ^ k - 1 := by
        linarith [one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2) (n := k)]
      have hk_le : (2 : ℝ) ^ k - 1 ≤ (2 : ℝ) ^ (k + 1) - 1 := by
        rw [pow_succ]; linarith [show (0 : ℝ) ≤ (2 : ℝ) ^ k by positivity]
      rw [← Set.Ioc_union_Ioc_eq_Ioc hk_nn hk_le,
        setIntegral_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
          (hint_Ioc le_rfl) (hint_Ioc hk_nn)]
      have hstep : 1 / 2 ≤
          ∫ z in Set.Ioc ((2 : ℝ) ^ k - 1) ((2 : ℝ) ^ (k + 1) - 1), (1 / (1 + z)) := by
        let c := 1 / (2 : ℝ) ^ (k + 1)
        have hc_int : ∫ _ in Set.Ioc ((2 : ℝ) ^ k - 1) ((2 : ℝ) ^ (k + 1) - 1), c = 1 / 2 := by
          rw [setIntegral_const, smul_eq_mul, measureReal_def, Real.volume_Ioc,
            ENNReal.toReal_ofReal (by linarith)]
          dsimp [c]; rw [pow_succ]; field_simp; ring
        rw [← hc_int]
        refine setIntegral_mono_on (integrableOn_const (hs := measure_Ioc_lt_top.ne))
          (hint_Ioc hk_nn) measurableSet_Ioc fun z hz ↦ ?_
        have hz0 : 0 < z := hk_nn.trans_lt hz.1
        exact one_div_le_one_div_of_le (by linarith) (by linarith [hz.2])
      push_cast
      linarith
  have htrunc : ∀ N : ℕ, ∃ M ≥ (1 : ℝ),
      (N : ℝ) / 2 ≤ ∫ y in Set.Icc 1 M, y ∂(P₀.map Prod.snd) := by
    intro N
    let B : ℝ := (2 : ℝ) ^ N - 1
    have hB_nn : 0 ≤ B := by
      dsimp [B]; linarith [one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2) (n := N)]
    let M : ℝ := Real.exp B
    have hM_ge1 : 1 ≤ M := Real.one_le_exp hB_nn
    refine ⟨M, hM_ge1, ?_⟩
    rw [hsnd, ← integral_indicator measurableSet_Icc]
    have hmeas_ind : Measurable ((Set.Icc 1 M).indicator (fun y : ℝ ↦ y)) :=
      measurable_id.indicator measurableSet_Icc
    dsimp only [ν]
    rw [integral_map hψ_meas.aemeasurable hmeas_ind.aestronglyMeasurable]
    have hint_trunc :
        Integrable (fun z ↦ (Set.Icc 1 M).indicator (fun y : ℝ ↦ y) (ψ z)) (expMeasure 1) :=
      Integrable.of_bound (hmeas_ind.comp hψ_meas).aestronglyMeasurable M
        (Eventually.of_forall fun z ↦ by
          by_cases h : ψ z ∈ Set.Icc 1 M
          · rw [Set.indicator_of_mem h, Real.norm_eq_abs, abs_of_nonneg (by linarith [h.1])]
            exact h.2
          · rw [Set.indicator_of_notMem h, norm_zero]; positivity)
    rw [TauCeti.Probability.integral_expMeasure_eq_integral_Ioi zero_lt_one]
    have hint_Ioi := (TauCeti.Probability.integrable_expMeasure_iff_integrableOn_Ioi
      zero_lt_one (fun z ↦ (Set.Icc 1 M).indicator (fun y : ℝ ↦ y) (ψ z))).mp hint_trunc
    have hnn_Ioi : 0 ≤ᵐ[volume.restrict (Set.Ioi (0 : ℝ))]
        fun z ↦ (1 * Real.exp (-(1 * z))) • (Set.Icc 1 M).indicator (fun y : ℝ ↦ y) (ψ z) :=
      Eventually.of_forall fun z ↦ by
        dsimp only; rw [smul_eq_mul]
        exact mul_nonneg (by positivity)
          (Set.indicator_nonneg (fun u hu ↦ by linarith [hu.1]) (ψ z))
    have hmono_set := setIntegral_mono_set hint_Ioi hnn_Ioi
      (Eventually.of_forall fun _ (hz : _ ∈ Set.Ioc (0 : ℝ) B) ↦ hz.1)
    have hcongr_B : ∫ z in Set.Ioc 0 B,
        (1 * Real.exp (-(1 * z))) • (Set.Icc 1 M).indicator (fun y : ℝ ↦ y) (ψ z) =
        ∫ z in Set.Ioc 0 B, (1 / (1 + z)) := by
      refine setIntegral_congr_fun measurableSet_Ioc fun z hz ↦ ?_
      have hψ_mem : ψ z ∈ Set.Icc 1 M := by
        refine ⟨hψ_ge1 z, ?_⟩
        dsimp only [ψ, M]; rw [ite_eq_left hz.1]
        exact (div_le_self (Real.exp_pos z).le (by linarith [hz.1])).trans
          (Real.exp_le_exp.mpr hz.2)
      rw [Set.indicator_of_mem hψ_mem, one_mul, one_mul, smul_eq_mul]
      dsimp only [ψ]; rw [ite_eq_left hz.1, Real.exp_neg, ← mul_div_assoc,
        inv_mul_cancel₀ (Real.exp_pos z).ne']
    exact (hdyadic N).trans (hcongr_B ▸ hmono_set)
  have hnot_int : ¬ Integrable Prod.snd P₀ := fun hint_snd ↦ by
    have hint_id : Integrable (id : ℝ → ℝ) (P₀.map Prod.snd) :=
      (integrable_map_measure measurable_id.aestronglyMeasurable measurable_snd.aemeasurable).mpr
        hint_snd
    let L_val : ℝ := ∫ y, y ∂(P₀.map Prod.snd)
    let N : ℕ := ⌈2 * max L_val 0⌉₊ + 1
    obtain ⟨M, _, hM_ge⟩ := htrunc N
    have hle_L : ∫ y in Set.Icc 1 M, y ∂(P₀.map Prod.snd) ≤ L_val :=
      setIntegral_le_integral hint_id
        ((ae_map_iff measurable_snd.aemeasurable measurableSet_Ioi).mpr hP₀_pos |>.mono
          fun _ hy ↦ hy.le)
    have hceil : 2 * max L_val 0 ≤ (⌈2 * max L_val 0⌉₊ : ℝ) :=
      Nat.le_ceil (2 * max L_val 0)
    have hN_cast : (N : ℝ) = (⌈2 * max L_val 0⌉₊ : ℝ) + 1 := by dsimp [N]; push_cast; rfl
    have hL_le_max : L_val ≤ max L_val 0 := le_max_left _ _
    linarith
  obtain ⟨hEs_pos, _, hXY_asymp⟩ := thm2_1_breiman_cd measurable_fst measurable_snd hP₀_pos
    zero_le_one hCD hF_rv hLighter (Or.inl ⟨1 / 2, by norm_num, hint_32⟩)
  exact ⟨P₀, θ, φ₁, φ₂, s, inferInstance, hPropS, hfst, hP₀_ge1, hφ₁_lim, hφ₂_cont, hs_form,
    hCD, hs_ae, hF_rv, hLighter, hint_32, hnot_int, htrunc, hEs_pos, hXY_asymp⟩

end CorollariesAndExample

end Papers.arxiv_2404_17404

end

end
