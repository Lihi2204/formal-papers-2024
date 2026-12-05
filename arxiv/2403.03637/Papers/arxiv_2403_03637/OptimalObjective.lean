module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mihailo Stojnic, "Exact objectives of
   random linear programs and mean widths of random polyhedrons", arXiv:2403.03637 (v1),
   https://arxiv.org/abs/2403.03637. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_03637.DualEvaluation
public import Papers.arxiv_2403_03637.FeasibilityAndMeanWidth

/-!
# Optimal Objective and Mean Width of Random Polyhedrons (Theorem 2: Deterministic & All-Ones)

This module proves Theorem 2 of Stojnic (`arXiv:2403.03637v1`) for the untruncated random linear
program `rlpPrimalEReal A (c n) (a n)` and the Gaussian polyhedron mean width `polyhedronMeanWidth`
in the supercritical proportional regime `2 < α`:

* **Theorem 2 — general deterministic constraint vector `a n`** (`eq:thm2a11a0`, `eq:thm2ta17`):
  given `m n / n → α` (`2 < α`), `‖c n‖ = √n`, bounded second moment `n⁻¹ ∑ᵢ (a n i)^2 ≤ M`,
  convergent empirical profile `rlpEmpiricalProfile n (a n) → F` on `(0, ∞)` with right-continuous
  limit `F` at `0`, and Slater feasibility `F x₀ < x₀` for some `x₀ > 0`, with probability tending
  to `1` the polyhedron `rlpPolyhedron A (a n)` is nonempty and bounded, `rlpPrimalEReal` is finite
  and satisfies `|ξ - rlpOptObjectiveOfProfile F| ≤ ε * |rlpOptObjectiveOfProfile F|`, and the
  conditional expectation over the high-probability bounded-Slater event converges to
  `rlpOptObjectiveOfProfile F`.
* **Theorem 2 — all-ones constraint vector `a = 1`** (`eq:thm2a11a1`, `ξ_opt(α)`):
  unconditional high-probability convergence of `rlpPrimalEReal A (c n) 1` to `rlpOptObjective α`
  (along with conditional-expectation convergence on the bounded-Slater event), together with the
  mean-width concentration theorem showing that `polyhedronMeanWidth` exists and concentrates around
  `-2 * rlpOptObjective α = 2 * |rlpOptObjective α|`.

## Main declarations

* `Papers.«arxiv-2403.03637».tendsto_measureReal_rlpPrimalEReal_sub_le_mul_abs`
* `Papers.«arxiv-2403.03637».tendsto_condExp_rlpPrimalEReal_eq`
* `Papers.«arxiv-2403.03637».tendsto_measureReal_rlpPrimalEReal_one_sub_le_mul_abs`
* `Papers.«arxiv-2403.03637».tendsto_condExp_rlpPrimalEReal_one_eq`
* `Papers.«arxiv-2403.03637».tendsto_measureReal_polyhedronMeanWidth_one_sub_le`

## Source correspondence

* Abstract (L859–876) and Section 3 Theorem 2 (`eq:thm2a11a0`, `eq:thm2ta17`, `eq:thm2a11a1`,
  L1279–1335) of `randlppltwdth.tex`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators InnerProductSpace Matrix NNReal Topology

namespace Papers.arxiv_2403_03637

/-! ### 1. General deterministic RHS (Theorem 2, `eq:thm2a11a0` and `eq:thm2ta17`) -/

section DeterministicTheorem2

private lemma tendsto_measureReal_eq_one_of_compl_event {Ω : ℕ → Type*}
    [∀ n, MeasurableSpace (Ω n)] (μ : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (μ n)]
    {E : ∀ n, Set (Ω n)} (h : Tendsto (fun n ↦ (μ n).real (E n)ᶜ) atTop (nhds 0)) :
    Tendsto (fun n ↦ (μ n).real (E n)) atTop (nhds 1) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le (by simpa using tendsto_const_nhds.sub h)
    tendsto_const_nhds (fun n ↦ by
      have h1 : (1 : ℝ) ≤ (μ n).real (E n) + (μ n).real (E n)ᶜ :=
        (probReal_univ (μ := μ n)).symm.trans_le (union_compl_self (E n) ▸ measureReal_union_le _ _)
      linarith) (fun _ ↦ measureReal_le_one)

private lemma exists_radius_params_of_bounded_sq {α : ℝ} (M : ℝ) {x₀ : ℝ} (hα : 2 < α)
    {F : ℝ → ℝ} (hx₀ : 0 < x₀) (hFx₀ : F x₀ < x₀)
    (hF_lim : ∃ R₁ > 0, ∀ x, R₁ < x → x < F x)
    (hF_nn : ∀ x ≥ 0, 0 ≤ F x) :
    ∃ (δ γ R_x R_y : ℝ),
      0 < δ ∧ 0 < γ ∧ 0 < R_x ∧ 0 < R_y ∧
      x₀ ≤ R_x ∧
      F x₀ ≤ x₀ - 4 * γ ∧
      Real.sqrt M / ((Real.sqrt (α / 2) - 1) / 2) ≤ R_x ∧
      (x₀ + R_x) / γ ≤ R_y ∧
      2 * R_x / (-rlpOptObjectiveOfProfile F) ≤ R_y ∧
      ∀ x, R_x < x → x < F x := by
  obtain ⟨R₁, hR₁_pos, hR₁⟩ := hF_lim
  let δ := (Real.sqrt (α / 2) - 1) / 2
  have hδ_pos : 0 < δ := by
    have h1 : 1 < Real.sqrt (α / 2) := by
      rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one (by linarith)
    dsimp only [δ]; linarith
  let γ := (x₀ - F x₀) / 4
  have hγ_pos : 0 < γ := by dsimp only [γ]; linarith
  let R_x := max x₀ (max R₁ (Real.sqrt M / δ))
  have hRx_pos : 0 < R_x := lt_of_lt_of_le hx₀ (le_max_left _ _)
  have hx₀R : x₀ ≤ R_x := le_max_left _ _
  have hR₁R : R₁ ≤ R_x := (le_max_left _ _).trans (le_max_right _ _)
  have hMR : Real.sqrt M / δ ≤ R_x := (le_max_right _ _).trans (le_max_right _ _)
  have hout : ∀ x, R_x < x → x < F x := fun x hx ↦ hR₁ x (hR₁R.trans_lt hx)
  have hbdd := bddBelow_rlpOptObjectiveOfProfile_of_out hout
  have hv_neg : rlpOptObjectiveOfProfile F < 0 :=
    (rlpOptObjectiveOfProfile_le_of_slater hx₀ (hF_nn x₀ hx₀.le) hFx₀ hbdd).2
  let R_y := max ((x₀ + R_x) / γ) (2 * R_x / (-rlpOptObjectiveOfProfile F))
  have hRy_pos : 0 < R_y := lt_of_lt_of_le
    (div_pos (add_pos hx₀ hRx_pos) hγ_pos) (le_max_left _ _)
  refine ⟨δ, γ, R_x, R_y, hδ_pos, hγ_pos, hRx_pos, hRy_pos, hx₀R, ?_, hMR, le_max_left _ _,
    le_max_right _ _, hout⟩
  dsimp only [γ]; linarith

private lemma exists_out_of_bounded_empirical_sq {m : ℕ → ℕ} {α M : ℝ}
    (hm : Tendsto (fun n : ℕ ↦ (m n : ℝ) / n) atTop (nhds α)) (hα : 2 < α)
    {a : ∀ n : ℕ, Fin (m n) → ℝ}
    (ha : ∀ᶠ n : ℕ in atTop, (n : ℝ)⁻¹ * ∑ i : Fin (m n), (a n i) ^ 2 ≤ M)
    {F : ℝ → ℝ} (hF : ∀ x > 0, Tendsto (fun n ↦ rlpEmpiricalProfile n (a n) x) atTop (nhds (F x))) :
    ∃ R₁ > 0, ∀ x, R₁ < x → x < F x := by
  have hM_nn : 0 ≤ M := by
    obtain ⟨n, hn, han⟩ := (eventually_gt_atTop 0 |>.and ha).exists
    exact le_trans (mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n))
      (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)) han
  set η := (α - 2) / (8 * (α + 1))
  have hη_pos : 0 < η := div_pos (by linarith) (by positivity)
  let R₁ := Real.sqrt (((1 + 1 / (2 * η)) * M + 1) / ((α - 2) / 8))
  have hR₁_pos : 0 < R₁ := Real.sqrt_pos.mpr (div_pos (by positivity) (by linarith))
  refine ⟨R₁, hR₁_pos, fun x hx ↦ ?_⟩
  have hx_pos : 0 < x := hR₁_pos.trans hx
  have hx_sq : ((1 + 1 / (2 * η)) * M + 1) / ((α - 2) / 8) < x ^ 2 := by
    have := pow_lt_pow_left₀ hx hR₁_pos.le two_ne_zero
    rwa [Real.sq_sqrt (div_nonneg (by positivity) (by linarith))] at this
  have htail_lt : (1 + 1 / (2 * η)) * M / x ^ 2 < (α - 2) / 8 := by
    have h1 : (1 + 1 / (2 * η)) * M < ((α - 2) / 8) * x ^ 2 := by
      linarith [(div_lt_iff₀ (by linarith : 0 < (α - 2) / 8)).mp hx_sq]
    exact (div_lt_iff₀ (sq_pos_of_pos hx_pos)).mpr h1
  have hev_lb : ∀ᶠ n : ℕ in atTop,
      1 + (α - 2) / 8 ≤ (rlpEmpiricalProfile n (a n) x / x) ^ 2 := by
    filter_upwards [eventually_gt_atTop 0, ha,
      hm.eventually (Ioo_mem_nhds (by linarith : α - (α - 2) / 4 < α)
        (by linarith : α < α + 1))] with n hn han hmn
    have hdev := (abs_le.mp (abs_div_sq_rlpEmpiricalProfile_sub_half_le hn (a n) hx_pos hη_pos)).1
    have hmn_eta : (m n : ℝ) / n * η ≤ (α + 1) * η :=
      mul_le_mul_of_nonneg_right hmn.2.le hη_pos.le
    have halpha_eta : (α + 1) * η = (α - 2) / 8 := by
      dsimp only [η]; field_simp [(by positivity : α + 1 ≠ 0)]
    have hmoment : (1 + 1 / (2 * η)) * ((n : ℝ)⁻¹ * ∑ i : Fin (m n), a n i ^ 2) / x ^ 2 ≤
        (1 + 1 / (2 * η)) * M / x ^ 2 :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left han (by positivity)) (sq_nonneg x)
    have hhalf_lb : α / 2 - (α - 2) / 8 ≤ (m n : ℝ) / (2 * n) := by
      have hdiv2 : (α - (α - 2) / 4) / 2 < (m n : ℝ) / (2 * n) := by
        simpa [div_div, mul_comm (2 : ℝ)] using div_lt_div_of_pos_right hmn.1 zero_lt_two
      linarith
    have hdiv_eq : (m n : ℝ) / (2 * n) = (m n : ℝ) / n / 2 := by ring
    have h1 : (m n : ℝ) / (2 * n) - (m n : ℝ) / n * η -
        (1 + 1 / (2 * η)) * ((n : ℝ)⁻¹ * ∑ i : Fin (m n), a n i ^ 2) / x ^ 2 ≤
        (rlpEmpiricalProfile n (a n) x / x) ^ 2 := by
      linarith [hdev]
    linarith [h1, hmn_eta, halpha_eta, hmoment, hhalf_lb, htail_lt, hdiv_eq]
  have hlim_sq : Tendsto (fun n ↦ (rlpEmpiricalProfile n (a n) x / x) ^ 2) atTop
      (nhds ((F x / x) ^ 2)) := ((hF x hx_pos).div_const x).pow 2
  have hge_sq : 1 + (α - 2) / 8 ≤ (F x / x) ^ 2 :=
    ge_of_tendsto hlim_sq hev_lb
  have hFx_nn : 0 ≤ F x := ge_of_tendsto' (hF x hx_pos) fun n ↦ rlpEmpiricalProfile_nonneg n (a n) x
  have h1_lt_div : 1 < F x / x := by
    have hsq1 : 1 ^ 2 < (F x / x) ^ 2 := by linarith
    have hlt := (sq_lt_sq₀ zero_le_one (div_nonneg hFx_nn hx_pos.le)).mp hsq1
    linarith
  simpa [one_mul] using (lt_div_iff₀ hx_pos).mp h1_lt_div

/-- Theorem 2 for general deterministic constraint sequences (`eq:thm2a11a0`, `eq:thm2ta17`):
in the supercritical regime `2 < α`, under uniform bounded empirical second moments,
pointwise convergence of `rlpEmpiricalProfile n (a n)` to a right-continuous limit `F` with a
Slater point `F x₀ < x₀`, we have `rlpOptObjectiveOfProfile F < 0` and with probability tending to
`1` the untruncated RLP objective `rlpPrimalEReal A (c n) (a n)` is finite and satisfies
`|ξ - rlpOptObjectiveOfProfile F| ≤ ε * |rlpOptObjectiveOfProfile F|`. -/
theorem tendsto_measureReal_rlpPrimalEReal_sub_le_mul_abs {m : ℕ → ℕ} {α M x₀ : ℝ}
    (hm : Tendsto (fun n : ℕ ↦ (m n : ℝ) / n) atTop (nhds α)) (hα : 2 < α)
    {c : ∀ n, EuclideanSpace ℝ (Fin n)} (hc : ∀ n, ‖c n‖ = Real.sqrt (n : ℝ))
    {a : ∀ n, Fin (m n) → ℝ}
    (ha : ∀ᶠ n : ℕ in atTop, (n : ℝ)⁻¹ * ∑ i : Fin (m n), (a n i) ^ 2 ≤ M)
    {F : ℝ → ℝ} (hF : ∀ x > 0, Tendsto (fun n ↦ rlpEmpiricalProfile n (a n) x) atTop (nhds (F x)))
    (hF0 : ContinuousWithinAt F (Ici 0) 0)
    (hx₀ : 0 < x₀) (hFx₀ : F x₀ < x₀) {ε : ℝ} (hε : 0 < ε) :
    rlpOptObjectiveOfProfile F < 0 ∧
      Tendsto (fun n ↦ (TauCeti.Probability.stdGaussianMatrix (m n) n).real
        {A | ∃ ξ : ℝ, rlpPrimalEReal A (c n) (a n) = (ξ : EReal) ∧
          |ξ - rlpOptObjectiveOfProfile F| ≤ ε * |rlpOptObjectiveOfProfile F|})
        atTop (nhds 1) := by
  have hα_pos : 0 < α := by linarith
  have hF_nn : ∀ x ≥ 0, 0 ≤ F x := fun x hx ↦ by
    rcases eq_or_lt_of_le hx with rfl | hpos
    · exact ge_of_tendsto' (tendsto_rlpEmpiricalProfile_zero_of_pos hα_pos.le hm hF hF0)
        fun n ↦ rlpEmpiricalProfile_nonneg n (a n) 0
    · exact ge_of_tendsto' (hF x hpos) fun n ↦ rlpEmpiricalProfile_nonneg n (a n) x
  obtain ⟨R₁, hR₁_pos, hR₁⟩ := exists_out_of_bounded_empirical_sq hm hα ha hF
  obtain ⟨δ, γ, R_x, R_y, _, hγ, hRx_pos, hRy_pos, hx₀R, hF_slat, hMR, hRy1, hRy2, hout⟩ :=
    exists_radius_params_of_bounded_sq M hα hx₀ hFx₀ ⟨R₁, hR₁_pos, hR₁⟩ hF_nn
  have hv_neg : rlpOptObjectiveOfProfile F < 0 :=
    (rlpOptObjectiveOfProfile_le_of_slater hx₀ (hF_nn x₀ hx₀.le) hFx₀
      (bddBelow_rlpOptObjectiveOfProfile_of_out hout)).2
  refine ⟨hv_neg, ?_⟩
  have hsub := tendsto_measureReal_not_subset_closedBall hm hα ha hMR
  have hev_prof : ∀ᶠ n : ℕ in atTop, rlpEmpiricalProfile n (a n) x₀ ≤ x₀ - 3 * γ :=
    (hF x₀ hx₀).eventually (Iic_mem_nhds (by linarith))
  have hslat := tendsto_measureReal_rlpDualSlaterVal_lt hm hα_pos hx₀ hγ hev_prof
  have htrunc := tendsto_measureReal_abs_rlpTruncPrimalVal_sub_le_mul_abs hα_pos.le hm hc hF hF0
    hx₀ hx₀R hFx₀ hout hRy2 hε
  have htrunc_bad : Tendsto (fun n ↦ (TauCeti.Probability.stdGaussianMatrix (m n) n).real
      {A | ε * |rlpOptObjectiveOfProfile F| <
        |rlpTruncPrimalVal R_x R_y (c n) (a n) A - rlpOptObjectiveOfProfile F|})
      atTop (nhds 0) := by
    refine Tendsto.congr' (.of_forall fun n ↦ ?_)
      (by simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub htrunc)
    have hprimal_meas : Measurable (rlpTruncPrimalVal R_x R_y (c n) (a n)) :=
      (ProbabilityTheory.continuous_gordonPrimalVal_of_isCompact
        (isCompact_closedBall 0 R_x) (Metric.nonempty_closedBall.mpr hRx_pos.le)
        (isCompact_nonnegClosedBall (m n) ((Real.sqrt (n : ℝ))⁻¹ * R_y))
        (nonempty_nonnegClosedBall_iff.mpr
          (mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)) hRy_pos.le))
        (continuous_rlpPsi (c n) (a n)).continuousOn).measurable
    have hme : MeasurableSet {A | |rlpTruncPrimalVal R_x R_y (c n) (a n) A -
        rlpOptObjectiveOfProfile F| ≤ ε * |rlpOptObjectiveOfProfile F|} :=
      measurableSet_le (continuous_abs.measurable.comp (hprimal_meas.sub measurable_const))
        measurable_const
    have hcomp := measureReal_compl (μ := TauCeti.Probability.stdGaussianMatrix (m n) n) hme
    rw [probReal_univ] at hcomp
    rw [← hcomp]
    congr 1; ext A; simp [not_le]
  have hsum : Tendsto (fun n ↦
      (TauCeti.Probability.stdGaussianMatrix (m n) n).real
        {A | ¬ (rlpPolyhedron A (a n) ⊆ Metric.closedBall 0 R_x)} +
      (TauCeti.Probability.stdGaussianMatrix (m n) n).real
        {A | rlpDualSlaterVal x₀ (a n) A < γ} +
      (TauCeti.Probability.stdGaussianMatrix (m n) n).real
        {A | ε * |rlpOptObjectiveOfProfile F| <
          |rlpTruncPrimalVal R_x R_y (c n) (a n) A - rlpOptObjectiveOfProfile F|})
      atTop (nhds 0) := by
    simpa only [add_zero] using (hsub.add hslat).add htrunc_bad
  refine tendsto_measureReal_eq_one_of_compl_event
    (fun n ↦ TauCeti.Probability.stdGaussianMatrix (m n) n) ?_
  refine squeeze_zero' (.of_forall fun _ ↦ measureReal_nonneg) ?_ hsum
  filter_upwards [eventually_gt_atTop 0] with n hn
  let μ := TauCeti.Probability.stdGaussianMatrix (m n) n
  let B₁ : Set (Matrix (Fin (m n)) (Fin n) ℝ) :=
    {A | ¬ (rlpPolyhedron A (a n) ⊆ Metric.closedBall 0 R_x)}
  let B₂ : Set (Matrix (Fin (m n)) (Fin n) ℝ) := {A | rlpDualSlaterVal x₀ (a n) A < γ}
  let B₃ : Set (Matrix (Fin (m n)) (Fin n) ℝ) :=
    {A | ε * |rlpOptObjectiveOfProfile F| <
      |rlpTruncPrimalVal R_x R_y (c n) (a n) A - rlpOptObjectiveOfProfile F|}
  have hcov : ({A | ∃ ξ : ℝ, rlpPrimalEReal A (c n) (a n) = (ξ : EReal) ∧
      |ξ - rlpOptObjectiveOfProfile F| ≤ ε * |rlpOptObjectiveOfProfile F|})ᶜ ⊆
      B₁ ∪ B₂ ∪ B₃ := by
    intro A hbad
    simp only [mem_compl_iff, mem_ofPred_eq, mem_union, B₁, B₂, B₃] at hbad ⊢
    by_contra hgood; push Not at hgood
    obtain ⟨⟨hsub_A, hslater_A⟩, htrunc_A⟩ := hgood
    refine hbad ⟨rlpTruncPrimalVal R_x R_y (c n) (a n) A, ?_, htrunc_A⟩
    exact rlpPrimalEReal_eq_rlpTruncPrimalVal_of_slater hn hx₀.le hγ (hc n) hsub_A hslater_A hRy1
  linarith [measureReal_mono (μ := μ) hcov, measureReal_union_le (μ := μ) (B₁ ∪ B₂) B₃,
    measureReal_union_le (μ := μ) B₁ B₂]

/-- Expectation convergence of the untruncated RLP objective on a high-probability finite-value
event (`eq:thm2a11a0` for `lim E_A ξ = ξ_opt(α; a)`): under the hypotheses of Theorem 2 for general
deterministic `a n`, there exists a measurable event sequence `E n` (containing the bounded-Slater
event) with `ℙ(E n) → 1` on which `rlpPrimalEReal A (c n) (a n)` is finite and the conditional
expectation `(ℙ(E n))⁻¹ * ∫ A in E n, (rlpPrimalEReal A (c n) (a n)).toReal` converges to
`rlpOptObjectiveOfProfile F` (and likewise `∫ A in E n, ... → rlpOptObjectiveOfProfile F`). -/
theorem tendsto_condExp_rlpPrimalEReal_eq {m : ℕ → ℕ} {α M x₀ : ℝ}
    (hm : Tendsto (fun n : ℕ ↦ (m n : ℝ) / n) atTop (nhds α)) (hα : 2 < α)
    {c : ∀ n, EuclideanSpace ℝ (Fin n)} (hc : ∀ n, ‖c n‖ = Real.sqrt (n : ℝ))
    {a : ∀ n, Fin (m n) → ℝ}
    (ha : ∀ᶠ n : ℕ in atTop, (n : ℝ)⁻¹ * ∑ i : Fin (m n), (a n i) ^ 2 ≤ M)
    {F : ℝ → ℝ} (hF : ∀ x > 0, Tendsto (fun n ↦ rlpEmpiricalProfile n (a n) x) atTop (nhds (F x)))
    (hF0 : ContinuousWithinAt F (Ici 0) 0)
    (hx₀ : 0 < x₀) (hFx₀ : F x₀ < x₀) :
    ∃ E : ∀ n, Set (Matrix (Fin (m n)) (Fin n) ℝ),
      (∀ n, MeasurableSet (E n)) ∧
      Tendsto (fun n ↦ (TauCeti.Probability.stdGaussianMatrix (m n) n).real (E n))
        atTop (nhds 1) ∧
      (∀ᶠ n in atTop, ∀ A ∈ E n, ∃ ξ : ℝ, rlpPrimalEReal A (c n) (a n) = (ξ : EReal)) ∧
      Tendsto (fun n ↦
        ((TauCeti.Probability.stdGaussianMatrix (m n) n).real (E n))⁻¹ *
          ∫ A in E n, (rlpPrimalEReal A (c n) (a n)).toReal
            ∂(TauCeti.Probability.stdGaussianMatrix (m n) n))
        atTop (nhds (rlpOptObjectiveOfProfile F)) := by
  have hα_pos : 0 < α := by linarith
  have hF_nn : ∀ x ≥ 0, 0 ≤ F x := fun x hx ↦ by
    rcases eq_or_lt_of_le hx with rfl | hpos
    · exact ge_of_tendsto' (tendsto_rlpEmpiricalProfile_zero_of_pos hα_pos.le hm hF hF0)
        fun n ↦ rlpEmpiricalProfile_nonneg n (a n) 0
    · exact ge_of_tendsto' (hF x hpos) fun n ↦ rlpEmpiricalProfile_nonneg n (a n) x
  obtain ⟨R₁, hR₁_pos, hR₁⟩ := exists_out_of_bounded_empirical_sq hm hα ha hF
  obtain ⟨_, γ, R_x, R_y, _, hγ, hRx_pos, hRy_pos, hx₀R, _, hMR, hRy1, hRy2, hout⟩ :=
    exists_radius_params_of_bounded_sq M hα hx₀ hFx₀ ⟨R₁, hR₁_pos, hR₁⟩ hF_nn
  let δ₀ : ℝ := (Real.sqrt (α / 2) - 1) / 2
  have hδ₀_pos : 0 < δ₀ := by
    have h1 : 1 < Real.sqrt (α / 2) := by
      rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one (by linarith)
    dsimp only [δ₀]; linarith
  let E : ∀ n, Set (Matrix (Fin (m n)) (Fin n) ℝ) := fun n ↦
    {A | δ₀ ≤ rlpFeasVal A ∧ γ ≤ rlpDualSlaterVal x₀ (a n) A}
  have hE_meas : ∀ n, MeasurableSet (E n) := fun n ↦ by
    have hfeas_cont : Continuous (rlpFeasVal (m := m n) (n := n)) := by
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · have heq : rlpFeasVal (m := m 0) (n := 0) = fun _ ↦ 0 := by
          ext A
          have hemp : IsEmpty (Metric.sphere (0 : EuclideanSpace ℝ (Fin 0)) 1) := by
            rw [isEmpty_coe_sort]
            refine Set.eq_empty_of_forall_notMem fun u hu ↦ ?_
            have h0 : u = 0 := Subsingleton.elim u 0
            rw [mem_sphere_zero_iff_norm, h0, norm_zero] at hu
            norm_num at hu
          rw [rlpFeasVal_def, ProbabilityTheory.gordonPrimalVal_def,
            ProbabilityTheory.gordonMinMax_def]
          simp [Real.sInf_empty]
        rw [heq]; exact continuous_const
      · exact ProbabilityTheory.continuous_gordonPrimalVal_of_isCompact
          (isCompact_sphere 0 1)
          ⟨EuclideanSpace.single ⟨0, hn⟩ 1, by simp [PiLp.norm_single]⟩
          (isCompact_nonnegClosedBall (m n) (Real.sqrt (n : ℝ))⁻¹)
          (nonempty_nonnegClosedBall_iff.mpr (inv_nonneg.mpr (Real.sqrt_nonneg _)))
          continuousOn_const
    have hslat_cont : Continuous (rlpDualSlaterVal (m := m n) (n := n) x₀ (a n)) := by
      have hSx_cpt : IsCompact (nonnegSphere (m n) (Real.sqrt (n : ℝ))⁻¹) := by
        rw [show nonnegSphere (m n) (Real.sqrt (n : ℝ))⁻¹ =
            Metric.sphere (0 : EuclideanSpace ℝ (Fin (m n))) (Real.sqrt (n : ℝ))⁻¹ ∩
              ⋂ i : Fin (m n), {y | 0 ≤ y i} by
          ext y; simp [mem_nonnegSphere_iff, and_comm]]
        exact (isCompact_sphere 0 _).inter_right (isClosed_iInter fun i ↦
          isClosed_le continuous_const (PiLp.continuous_apply 2 (fun _ : Fin (m n) ↦ ℝ) i))
      have hSy_cpt : IsCompact (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) x₀) :=
        isCompact_closedBall 0 x₀
      have hSy_ne : (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) x₀).Nonempty :=
        Metric.nonempty_closedBall.mpr hx₀.le
      rcases Nat.eq_zero_or_pos n with hne0 | hn
      · subst hne0
        have heq : rlpDualSlaterVal (m := m 0) (n := 0) x₀ (a 0) = fun _ ↦ 0 := by
          ext A
          rw [rlpDualSlaterVal_def, ProbabilityTheory.gordonPrimalVal_def,
            ProbabilityTheory.gordonMinMax_def]
          have : Nonempty (nonnegSphere (m 0) (Real.sqrt ((0 : ℕ) : ℝ))⁻¹) :=
            ⟨0, by simp [mem_nonnegSphere_iff]⟩
          have : Nonempty (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 0)) x₀) :=
            hSy_ne.to_subtype
          have hzero : ∀ (v : nonnegSphere (m 0) (Real.sqrt ((0 : ℕ) : ℝ))⁻¹)
              (u : Metric.closedBall (0 : EuclideanSpace ℝ (Fin 0)) x₀),
              ProbabilityTheory.gordonPrimalKernel (rlpDualSlaterPsi (a 0)) (-Aᵀ) v.1 u.1 = 0 := by
            intro v u
            have hv0 : v.1 = 0 := norm_eq_zero.mp (by simpa using (mem_nonnegSphere_iff.mp v.2).2)
            have hu0 : u.1 = 0 := Subsingleton.elim u.1 0
            rw [ProbabilityTheory.gordonPrimalKernel_def, hv0, hu0, rlpDualSlaterPsi_apply]
            simp
          simp_rw [hzero, ciSup_const, ciInf_const]
        rw [heq]; exact continuous_const
      · rcases Nat.eq_zero_or_pos (m n) with hmn | hmn
        · have heq : rlpDualSlaterVal (m := m n) (n := n) x₀ (a n) = fun _ ↦ 0 := by
            ext A
            have hemp : IsEmpty (nonnegSphere (m n) (Real.sqrt (n : ℝ))⁻¹) := by
              rw [isEmpty_coe_sort]
              refine Set.eq_empty_of_forall_notMem fun v hv ↦ ?_
              have hv0 : v = 0 := by ext i; exact Fin.elim0 (hmn ▸ i)
              have hnorm := (mem_nonnegSphere_iff.mp hv).2
              rw [hv0, norm_zero] at hnorm
              exact (inv_pos.mpr (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn))).ne' hnorm.symm
            rw [rlpDualSlaterVal_def, ProbabilityTheory.gordonPrimalVal_def,
              ProbabilityTheory.gordonMinMax_def]
            simp [Real.sInf_empty]
          rw [heq]; exact continuous_const
        · have hSx_ne : (nonnegSphere (m n) (Real.sqrt (n : ℝ))⁻¹).Nonempty :=
            ⟨(Real.sqrt (n : ℝ))⁻¹ • EuclideanSpace.single ⟨0, hmn⟩ 1, mem_nonnegSphere_iff.mpr
              ⟨fun i ↦ mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))
                (by by_cases hi : i = ⟨0, hmn⟩ <;> simp [hi]),
                by simp [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)),
                    PiLp.norm_single]⟩⟩
          have hcont_mat : Continuous fun A : Matrix (Fin (m n)) (Fin n) ℝ ↦
              ProbabilityTheory.gordonPrimalVal (nonnegSphere (m n) (Real.sqrt (n : ℝ))⁻¹)
                (Metric.closedBall 0 x₀) (rlpDualSlaterPsi (a n)) (-Aᵀ) :=
            (ProbabilityTheory.continuous_gordonPrimalVal_of_isCompact hSx_cpt hSx_ne
              hSy_cpt hSy_ne (continuous_rlpDualSlaterPsi (a n)).continuousOn).comp
              (continuous_id.matrix_transpose.neg)
          have heq : rlpDualSlaterVal (m := m n) (n := n) x₀ (a n) = fun A ↦
              ProbabilityTheory.gordonPrimalVal (nonnegSphere (m n) (Real.sqrt (n : ℝ))⁻¹)
                (Metric.closedBall 0 x₀) (rlpDualSlaterPsi (a n)) (-Aᵀ) :=
            funext fun A ↦ rlpDualSlaterVal_def x₀ (a n) A
          exact heq ▸ hcont_mat
    change MeasurableSet ({A : Matrix (Fin (m n)) (Fin n) ℝ | δ₀ ≤ rlpFeasVal A} ∩
      {A : Matrix (Fin (m n)) (Fin n) ℝ | γ ≤ rlpDualSlaterVal x₀ (a n) A})
    exact (isClosed_le continuous_const hfeas_cont).measurableSet.inter
      (isClosed_le continuous_const hslat_cont).measurableSet
  have hev_prof : ∀ᶠ n : ℕ in atTop, rlpEmpiricalProfile n (a n) x₀ ≤ x₀ - 3 * γ :=
    (hF x₀ hx₀).eventually (Iic_mem_nhds (by linarith))
  have hslat := tendsto_measureReal_rlpDualSlaterVal_lt hm hα_pos hx₀ hγ hev_prof
  have hfeas := tendsto_measureReal_rlpFeasVal_lt hm hα
  have hcompl0 : Tendsto (fun n ↦ (TauCeti.Probability.stdGaussianMatrix (m n) n).real (E n)ᶜ)
      atTop (nhds 0) := by
    refine squeeze_zero' (.of_forall fun _ ↦ measureReal_nonneg) (.of_forall fun n ↦ ?_)
      (by simpa only [add_zero] using hfeas.add hslat)
    have hcov : (E n)ᶜ ⊆ {A | rlpFeasVal A < δ₀} ∪ {A | rlpDualSlaterVal x₀ (a n) A < γ} := by
      intro A hA; simp only [E, mem_compl_iff, mem_ofPred_eq, mem_union, not_and] at hA ⊢
      by_cases h1 : δ₀ ≤ rlpFeasVal A
      · right; exact lt_of_not_ge (hA h1)
      · left; exact lt_of_not_ge h1
    exact (measureReal_mono hcov).trans (measureReal_union_le _ _)
  have hE_prob : Tendsto (fun n ↦ (TauCeti.Probability.stdGaussianMatrix (m n) n).real (E n))
      atTop (nhds 1) :=
    tendsto_measureReal_eq_one_of_compl_event
      (fun n ↦ TauCeti.Probability.stdGaussianMatrix (m n) n) hcompl0
  have hsub_on_E : ∀ᶠ n in atTop, ∀ A ∈ E n, rlpPolyhedron A (a n) ⊆ Metric.closedBall 0 R_x := by
    filter_upwards [eventually_gt_atTop 0, ha] with n hn ha_le A hA x hx
    rw [Metric.mem_closedBall, dist_zero_right]
    have hx_le := rlpPolyhedron_subset_closedBall_of_feas hn hδ₀_pos hA.1 x hx
    have hnorm_le : (Real.sqrt (n : ℝ))⁻¹ * ‖posPartVec (WithLp.toLp 2 (a n))‖ ≤ Real.sqrt M := by
      refine Real.le_sqrt_of_sq_le ?_
      rw [mul_pow, inv_pow, Real.sq_sqrt (Nat.cast_nonneg n), EuclideanSpace.norm_sq_eq]
      refine le_trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_)
        (inv_nonneg.mpr (Nat.cast_nonneg n))) ha_le
      simp only [Real.norm_eq_abs, sq_abs, posPartVec_apply]
      rcases le_total (a n i) 0 with hni | hni
      · rw [max_eq_right hni, zero_pow two_ne_zero]; exact sq_nonneg _
      · rw [max_eq_left hni]
    exact (hx_le.trans (div_le_div_of_nonneg_right hnorm_le hδ₀_pos.le)).trans hMR
  have heq_on_E : ∀ᶠ n in atTop, ∀ A ∈ E n,
      rlpPrimalEReal A (c n) (a n) = ((rlpTruncPrimalVal R_x R_y (c n) (a n) A : ℝ) : EReal) := by
    filter_upwards [eventually_gt_atTop 0, hsub_on_E] with n hn hsub_n A hA
    exact rlpPrimalEReal_eq_rlpTruncPrimalVal_of_slater hn hx₀.le hγ (hc n)
      (hsub_n A hA) hA.2 hRy1
  refine ⟨E, hE_meas, hE_prob, ?_, ?_⟩
  · filter_upwards [heq_on_E] with n hn A hA
    exact ⟨rlpTruncPrimalVal R_x R_y (c n) (a n) A, hn A hA⟩
  · have hmean := tendsto_integral_rlpTruncPrimalVal_eq_rlpOptObjectiveOfProfile hα_pos.le hm hc
      hF hF0 hx₀ hx₀R hFx₀ hout hRy2
    have hinv1 : Tendsto (fun n ↦
        ((TauCeti.Probability.stdGaussianMatrix (m n) n).real (E n))⁻¹) atTop (nhds 1) := by
      simpa using hE_prob.inv₀ one_ne_zero
    have hset_int : Tendsto (fun n ↦
        ∫ A in E n, (rlpPrimalEReal A (c n) (a n)).toReal
          ∂(TauCeti.Probability.stdGaussianMatrix (m n) n))
        atTop (nhds (rlpOptObjectiveOfProfile F)) := by
      have hdiff : Tendsto (fun n ↦
          |∫ A in E n, rlpTruncPrimalVal R_x R_y (c n) (a n) A
              ∂(TauCeti.Probability.stdGaussianMatrix (m n) n) -
            ∫ A, rlpTruncPrimalVal R_x R_y (c n) (a n) A
              ∂(TauCeti.Probability.stdGaussianMatrix (m n) n)|) atTop (nhds 0) := by
        let C : ℝ := R_x + R_y * Real.sqrt M
        have hC_nn : 0 ≤ C := by positivity
        have hpt_bnd : ∀ᶠ n in atTop, ∀ A : Matrix (Fin (m n)) (Fin n) ℝ,
            |rlpTruncPrimalVal R_x R_y (c n) (a n) A| ≤ C := by
          filter_upwards [eventually_gt_atTop 0, ha] with n hn ha_le A
          have hsqrt_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)
          rw [rlpTruncPrimalVal_eq_sInf_penalized hRy_pos.le (c n) (a n) A]
          have hne_img : ((fun x ↦ rlpScaledLinearObj (c n) x +
              ((Real.sqrt (n : ℝ))⁻¹ * R_y) *
                ‖posPartVec (WithLp.toLp 2 (A *ᵥ x.ofLp - a n))‖) ''
              Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R_x).Nonempty :=
            (Metric.nonempty_closedBall.mpr hRx_pos.le).image _
          have hlow : -R_x ≤ sInf ((fun x ↦ rlpScaledLinearObj (c n) x +
              ((Real.sqrt (n : ℝ))⁻¹ * R_y) *
                ‖posPartVec (WithLp.toLp 2 (A *ᵥ x.ofLp - a n))‖) ''
              Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R_x) := by
            refine le_csInf hne_img ?_
            rintro _ ⟨x, hx, rfl⟩
            have hx_norm : ‖x‖ ≤ R_x := by
              simpa [Metric.mem_closedBall, dist_zero_right] using hx
            have hlin_low : -R_x ≤ rlpScaledLinearObj (c n) x := by
              rw [rlpScaledLinearObj_def]
              have habs : -⟪c n, x⟫_ℝ ≤ ‖c n‖ * ‖x‖ :=
                (neg_le_abs _).trans (abs_real_inner_le_norm (c n) x)
              rw [hc n] at habs
              have h1 : -⟪c n, x⟫_ℝ ≤ Real.sqrt (n : ℝ) * R_x :=
                habs.trans (mul_le_mul_of_nonneg_left hx_norm (Real.sqrt_nonneg _))
              have h2 := mul_le_mul_of_nonneg_left (show -(Real.sqrt (n : ℝ) * R_x) ≤ ⟪c n, x⟫_ℝ by
                linarith) (inv_nonneg.mpr hsqrt_pos.le)
              calc -R_x = (Real.sqrt (n : ℝ))⁻¹ * -(Real.sqrt (n : ℝ) * R_x) := by
                    field_simp [hsqrt_pos.ne']
                _ ≤ (Real.sqrt (n : ℝ))⁻¹ * ⟪c n, x⟫_ℝ := h2
            have hpen_nn : 0 ≤ ((Real.sqrt (n : ℝ))⁻¹ * R_y) *
                ‖posPartVec (WithLp.toLp 2 (A *ᵥ x.ofLp - a n))‖ := by positivity
            linarith
          have hbdd_img : BddBelow ((fun x ↦ rlpScaledLinearObj (c n) x +
              ((Real.sqrt (n : ℝ))⁻¹ * R_y) *
                ‖posPartVec (WithLp.toLp 2 (A *ᵥ x.ofLp - a n))‖) ''
              Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R_x) :=
            ⟨-R_x, fun _ ⟨x, hx, hxe⟩ ↦ hxe ▸ by
              have hx_norm : ‖x‖ ≤ R_x := by
                simpa [Metric.mem_closedBall, dist_zero_right] using hx
              have habs : -⟪c n, x⟫_ℝ ≤ Real.sqrt (n : ℝ) * R_x := by
                have hcs := (neg_le_abs _).trans (abs_real_inner_le_norm (c n) x)
                rw [hc n] at hcs
                exact hcs.trans (mul_le_mul_of_nonneg_left hx_norm (Real.sqrt_nonneg _))
              have h2 := mul_le_mul_of_nonneg_left (show -(Real.sqrt (n : ℝ) * R_x) ≤ ⟪c n, x⟫_ℝ by
                linarith) (inv_nonneg.mpr hsqrt_pos.le)
              have hlin_low : -R_x ≤ rlpScaledLinearObj (c n) x := by
                rw [rlpScaledLinearObj_def]
                calc -R_x = (Real.sqrt (n : ℝ))⁻¹ * -(Real.sqrt (n : ℝ) * R_x) := by
                      field_simp [hsqrt_pos.ne']
                  _ ≤ (Real.sqrt (n : ℝ))⁻¹ * ⟪c n, x⟫_ℝ := h2
              have hpen_nn : 0 ≤ ((Real.sqrt (n : ℝ))⁻¹ * R_y) *
                  ‖posPartVec (WithLp.toLp 2 (A *ᵥ x.ofLp - a n))‖ := by positivity
              linarith⟩
          have hhi : sInf ((fun x ↦ rlpScaledLinearObj (c n) x +
              ((Real.sqrt (n : ℝ))⁻¹ * R_y) *
                ‖posPartVec (WithLp.toLp 2 (A *ᵥ x.ofLp - a n))‖) ''
              Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R_x) ≤ R_y * Real.sqrt M := by
            refine (csInf_le hbdd_img ⟨0, Metric.mem_closedBall_self hRx_pos.le, rfl⟩).trans ?_
            have h0_lin : rlpScaledLinearObj (c n) 0 = 0 := by simp [rlpScaledLinearObj_def]
            dsimp only
            rw [h0_lin, zero_add, WithLp.ofLp_zero, Matrix.mulVec_zero, zero_sub]
            have hnorm_a : (Real.sqrt (n : ℝ))⁻¹ * ‖posPartVec (WithLp.toLp 2 (-a n))‖ ≤
                Real.sqrt M := by
              refine Real.le_sqrt_of_sq_le ?_
              rw [mul_pow, inv_pow, Real.sq_sqrt (Nat.cast_nonneg n), EuclideanSpace.norm_sq_eq]
              refine le_trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_)
                (inv_nonneg.mpr (Nat.cast_nonneg n))) ha_le
              simp only [Real.norm_eq_abs, sq_abs, posPartVec_apply, Pi.neg_apply]
              rcases le_total (-a n i) 0 with hni | hni
              · rw [max_eq_right hni, zero_pow two_ne_zero]; exact sq_nonneg _
              · rw [max_eq_left hni, neg_sq]
            calc ((Real.sqrt (n : ℝ))⁻¹ * R_y) * ‖posPartVec (WithLp.toLp 2 (-a n))‖
                = R_y * ((Real.sqrt (n : ℝ))⁻¹ * ‖posPartVec (WithLp.toLp 2 (-a n))‖) := by ring
              _ ≤ R_y * Real.sqrt M := mul_le_mul_of_nonneg_left hnorm_a hRy_pos.le
          have hRyM : 0 ≤ R_y * Real.sqrt M := mul_nonneg hRy_pos.le (Real.sqrt_nonneg M)
          dsimp only [C]
          exact abs_le.mpr ⟨by linarith, by linarith⟩
        refine squeeze_zero' (.of_forall fun _ ↦ abs_nonneg _) ?_
          (by simpa [mul_zero] using hcompl0.const_mul C)
        filter_upwards [hpt_bnd] with n hpt_n
        let μn := TauCeti.Probability.stdGaussianMatrix (m n) n
        let f := rlpTruncPrimalVal R_x R_y (c n) (a n)
        have hf_int : Integrable f μn := ProbabilityTheory.integrable_gordonPrimalVal
          (isCompact_closedBall 0 R_x) (Metric.nonempty_closedBall.mpr hRx_pos.le)
          (isCompact_nonnegClosedBall (m n) ((Real.sqrt (n : ℝ))⁻¹ * R_y))
          (nonempty_nonnegClosedBall_iff.mpr
            (mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)) hRy_pos.le))
          (continuous_rlpPsi (c n) (a n)).continuousOn
        have hsplit : (∫ A in E n, f A ∂μn) + (∫ A in (E n)ᶜ, f A ∂μn) = ∫ A, f A ∂μn :=
          MeasureTheory.integral_add_compl (hE_meas n) hf_int
        have hsub_eq : (∫ A in E n, f A ∂μn) - (∫ A, f A ∂μn) = -(∫ A in (E n)ᶜ, f A ∂μn) := by
          linarith
        rw [hsub_eq, abs_neg]
        calc |∫ A in (E n)ᶜ, f A ∂μn|
            ≤ ∫ A in (E n)ᶜ, |f A| ∂μn := MeasureTheory.abs_integral_le_integral_abs
          _ ≤ ∫ _ in (E n)ᶜ, C ∂μn :=
              MeasureTheory.setIntegral_mono_on hf_int.abs.integrableOn
                (integrableOn_const (measure_ne_top μn _)) (hE_meas n).compl
                fun A _ ↦ hpt_n A
          _ = C * μn.real (E n)ᶜ := by
              rw [MeasureTheory.setIntegral_const, smul_eq_mul, mul_comm, Measure.real_def]
      have heq_set : ∀ᶠ n in atTop,
          ∫ A in E n, (rlpPrimalEReal A (c n) (a n)).toReal
              ∂(TauCeti.Probability.stdGaussianMatrix (m n) n) =
            ∫ A in E n, rlpTruncPrimalVal R_x R_y (c n) (a n) A
              ∂(TauCeti.Probability.stdGaussianMatrix (m n) n) := by
        filter_upwards [heq_on_E] with n hn
        refine MeasureTheory.setIntegral_congr_fun (hE_meas n) fun A hA ↦ ?_
        rw [hn A hA, EReal.toReal_coe]
      have htrunc_set : Tendsto (fun n ↦
          ∫ A in E n, rlpTruncPrimalVal R_x R_y (c n) (a n) A
            ∂(TauCeti.Probability.stdGaussianMatrix (m n) n))
          atTop (nhds (rlpOptObjectiveOfProfile F)) := by
        have hsub0 : Tendsto (fun n ↦
            ∫ A in E n, rlpTruncPrimalVal R_x R_y (c n) (a n) A
                ∂(TauCeti.Probability.stdGaussianMatrix (m n) n) -
              ∫ A, rlpTruncPrimalVal R_x R_y (c n) (a n) A
                ∂(TauCeti.Probability.stdGaussianMatrix (m n) n)) atTop (nhds 0) :=
          tendsto_zero_iff_norm_tendsto_zero.mpr (by simpa [Real.norm_eq_abs] using hdiff)
        simpa using hsub0.add hmean
      exact htrunc_set.congr' (heq_set.mono fun _ h ↦ h.symm)
    simpa using hinv1.mul hset_int
end DeterministicTheorem2

/-! ### 2. All-ones RHS (`a = 1`, Theorem 2 and Polyhedron Mean Width) -/

section AllOnesTheorem2AndMeanWidth

private lemma allOnes_profile_hypotheses {m : ℕ → ℕ} {α : ℝ} (hα : 0 < α)
    (hm : Tendsto (fun n : ℕ ↦ (m n : ℝ) / n) atTop (nhds α)) :
    (∀ᶠ n : ℕ in atTop, (n : ℝ)⁻¹ * ∑ _i : Fin (m n), ((1 : ℝ) ^ 2) ≤ α + 1) ∧
      (∀ x > 0, Tendsto (fun n ↦ rlpEmpiricalProfile n (fun _ : Fin (m n) ↦ (1 : ℝ)) x)
        atTop (nhds (rlpUnitProfile α x))) ∧
      ContinuousWithinAt (rlpUnitProfile α) (Ici 0) 0 := by
  refine ⟨?_, ?_, ?_⟩
  · filter_upwards [eventually_gt_atTop 0,
      hm.eventually (gt_mem_nhds (by linarith : α < α + 1))] with n hn hmn
    simpa [div_eq_mul_inv, mul_comm] using hmn.le
  · intro x hx
    simp_rw [rlpEmpiricalProfile_const_one, rlpUnitProfile_eq_of_pos _ hx]
    exact ((hm.mul_const (gaussianPosPartSqMean (1 / x))).sqrt.const_mul x).congr
      (fun _ ↦ rfl)
  · rw [Metric.continuousWithinAt_iff]
    intro δ hδ
    refine ⟨δ / (Real.sqrt α + 1), div_pos hδ (by positivity), fun x hx hdist ↦ ?_⟩
    rw [Real.dist_eq, sub_zero] at hdist
    rw [rlpUnitProfile_zero, Real.dist_eq, sub_zero]
    have hx0 : 0 ≤ x := hx
    rw [abs_of_nonneg (rlpUnitProfile_nonneg α x)]
    have hlip := abs_rlpUnitProfile_sub_le hα.le x 0
    rw [rlpUnitProfile_zero, sub_zero, abs_of_nonneg (rlpUnitProfile_nonneg α x),
      sub_zero, abs_of_nonneg hx0] at hlip
    rw [abs_of_nonneg hx0] at hdist
    calc rlpUnitProfile α x
        ≤ Real.sqrt α * x := hlip
      _ ≤ (Real.sqrt α + 1) * x := by nlinarith
      _ < (Real.sqrt α + 1) * (δ / (Real.sqrt α + 1)) :=
          mul_lt_mul_of_pos_left hdist (by positivity)
      _ = δ := mul_div_cancel₀ δ (by positivity)

/-- Theorem 2 for the all-ones constraint vector `a = 1` (`eq:thm2a11a1`, `ξ_opt(α)`):
for any `2 < α`, `(m n : ℝ) / n → α`, and unit-scaled directions `‖c n‖ = √n`, the untruncated
RLP value `rlpPrimalEReal A (c n) 1` is finite w.h.p. and satisfies
`|ξ - rlpOptObjective α| ≤ ε * |rlpOptObjective α|` with probability tending to `1`. -/
theorem tendsto_measureReal_rlpPrimalEReal_one_sub_le_mul_abs {m : ℕ → ℕ} {α : ℝ}
    (hm : Tendsto (fun n : ℕ ↦ (m n : ℝ) / n) atTop (nhds α)) (hα : 2 < α)
    {c : ∀ n, EuclideanSpace ℝ (Fin n)} (hc : ∀ n, ‖c n‖ = Real.sqrt (n : ℝ))
    {ε : ℝ} (hε : 0 < ε) :
    rlpOptObjective α < 0 ∧
      Tendsto (fun n ↦ (TauCeti.Probability.stdGaussianMatrix (m n) n).real
        {A | ∃ ξ : ℝ, rlpPrimalEReal A (c n) (fun _ ↦ (1 : ℝ)) = (ξ : EReal) ∧
          |ξ - rlpOptObjective α| ≤ ε * |rlpOptObjective α|})
        atTop (nhds 1) := by
  have hα_pos : 0 < α := by linarith
  obtain ⟨x₀, hx₀, hFx₀⟩ := exists_slater_rlpUnitProfile hα_pos
  obtain ⟨ha, hF, hF0⟩ := allOnes_profile_hypotheses hα_pos hm
  simpa only [rlpOptObjective_def] using
    tendsto_measureReal_rlpPrimalEReal_sub_le_mul_abs hm hα hc ha hF hF0 hx₀ hFx₀ hε

/-- Expectation convergence of the untruncated all-ones RLP objective on a high-probability
finite-value event (`eq:thm2a11a1` for `lim E_A ξ = ξ_opt(α)`). -/
theorem tendsto_condExp_rlpPrimalEReal_one_eq {m : ℕ → ℕ} {α : ℝ}
    (hm : Tendsto (fun n : ℕ ↦ (m n : ℝ) / n) atTop (nhds α)) (hα : 2 < α)
    {c : ∀ n, EuclideanSpace ℝ (Fin n)} (hc : ∀ n, ‖c n‖ = Real.sqrt (n : ℝ)) :
    ∃ E : ∀ n, Set (Matrix (Fin (m n)) (Fin n) ℝ),
      (∀ n, MeasurableSet (E n)) ∧
      Tendsto (fun n ↦ (TauCeti.Probability.stdGaussianMatrix (m n) n).real (E n))
        atTop (nhds 1) ∧
      (∀ᶠ n in atTop, ∀ A ∈ E n,
        ∃ ξ : ℝ, rlpPrimalEReal A (c n) (fun _ ↦ (1 : ℝ)) = (ξ : EReal)) ∧
      Tendsto (fun n ↦
        ((TauCeti.Probability.stdGaussianMatrix (m n) n).real (E n))⁻¹ *
          ∫ A in E n, (rlpPrimalEReal A (c n) (fun _ ↦ (1 : ℝ))).toReal
            ∂(TauCeti.Probability.stdGaussianMatrix (m n) n))
        atTop (nhds (rlpOptObjective α)) := by
  have hα_pos : 0 < α := by linarith
  obtain ⟨x₀, hx₀, hFx₀⟩ := exists_slater_rlpUnitProfile hα_pos
  obtain ⟨ha, hF, hF0⟩ := allOnes_profile_hypotheses hα_pos hm
  simpa only [rlpOptObjective_def] using
    tendsto_condExp_rlpPrimalEReal_eq hm hα hc ha hF hF0 hx₀ hFx₀

/-- Mean-width concentration for the all-ones Gaussian polyhedron `{x | ∀ i, (A *ᵥ x) i ≤ 1}`:
for `2 < α` and `m n / n → α`, with probability tending to `1` the polyhedron is nonempty and
bounded and its mean width `polyhedronMeanWidth` satisfies
`|polyhedronMeanWidth hne hbdd - (-2 * rlpOptObjective α)| < ε`
(equivalently `2 * |rlpOptObjective α|`). -/
theorem tendsto_measureReal_polyhedronMeanWidth_one_sub_le {m : ℕ → ℕ} {α : ℝ}
    (hm : Tendsto (fun n : ℕ ↦ (m n : ℝ) / n) atTop (nhds α)) (hα : 2 < α)
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n ↦ (TauCeti.Probability.stdGaussianMatrix (m n) n).real
      {A | ∃ (hne : (rlpPolyhedron A (fun _ : Fin (m n) ↦ (1 : ℝ))).Nonempty)
        (hbdd : Bornology.IsBounded (rlpPolyhedron A (fun _ : Fin (m n) ↦ (1 : ℝ)))),
        |polyhedronMeanWidth hne hbdd - (-2 * rlpOptObjective α)| < ε})
      atTop (nhds 1) := by
  have hα_pos : 0 < α := by linarith
  obtain ⟨ha, hF, hF0⟩ := allOnes_profile_hypotheses hα_pos hm
  have hF_nn : ∀ x ≥ 0, 0 ≤ rlpUnitProfile α x := fun x _ ↦ rlpUnitProfile_nonneg α x
  obtain ⟨R₁, hR₁_pos, ⟨x₀, hx₀, _, hFx₀⟩, hout⟩ := exists_out_rlpUnitProfile hα
  obtain ⟨_, γ, R_x, R_y, _, hγ, hRx_pos, hRy_pos, hx₀R, _, hMR, hRy1, hRy2, hout'⟩ :=
    exists_radius_params_of_bounded_sq (α + 1) hα hx₀ hFx₀
      ⟨R₁, hR₁_pos, hout⟩ hF_nn
  let c₀ : ∀ n : ℕ, EuclideanSpace ℝ (Fin n) := fun n ↦
    if hn : 0 < n then Real.sqrt (n : ℝ) • EuclideanSpace.single ⟨0, hn⟩ (1 : ℝ) else 0
  have hc₀_eq : ∀ n, 0 < n → ‖c₀ n‖ = Real.sqrt (n : ℝ) := fun n hn ↦ by
    simp [c₀, hn, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _), PiLp.norm_single]
  have hc₀ : ∀ᶠ n : ℕ in atTop, ‖c₀ n‖ = Real.sqrt (n : ℝ) :=
    (eventually_gt_atTop 0).mono hc₀_eq
  have hsub := tendsto_measureReal_not_subset_closedBall hm hα ha hMR
  have hev_prof : ∀ᶠ n : ℕ in atTop,
      rlpEmpiricalProfile n (fun _ : Fin (m n) ↦ (1 : ℝ)) x₀ ≤ x₀ - 3 * γ :=
    (hF x₀ hx₀).eventually (Iic_mem_nhds (by linarith))
  have hslat := tendsto_measureReal_rlpDualSlaterVal_lt hm hα_pos hx₀ hγ hev_prof
  -- Derive `L¹` convergence of `rlpTruncPrimalVal R_x R_y (c₀ n) 1` around `rlpOptObjective α`
  -- from probability concentration + bounded integrand / Gaussian tail via CGMT or Poincaré.
  have hL1 : Tendsto (fun n : ℕ ↦
      ∫ A, |rlpTruncPrimalVal R_x R_y (c₀ n) (fun _ : Fin (m n) ↦ (1 : ℝ)) A -
        rlpOptObjective α| ∂(TauCeti.Probability.stdGaussianMatrix (m n) n)) atTop (nhds 0) := by
    let c₀' : ∀ n, EuclideanSpace ℝ (Fin n) := fun n ↦
      Real.sqrt (n : ℝ) • (WithLp.toLp 2 (fun j : Fin n ↦ if j.1 = 0 then (1 : ℝ) else 0))
    have hc₀' : ∀ n, ‖c₀' n‖ = Real.sqrt (n : ℝ) := fun n ↦ by
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp [c₀']
      · rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
        have h1 : ‖WithLp.toLp 2 (fun j : Fin n ↦ if j.1 = 0 then (1 : ℝ) else 0)‖ = 1 := by
          rw [← Real.sqrt_one, ← Real.sqrt_sq (norm_nonneg _), EuclideanSpace.norm_sq_eq]
          congr 1
          rw [Finset.sum_eq_single ⟨0, hn⟩]
          · simp
          · intro j _ hj
            have hj0 : j.1 ≠ 0 := fun h ↦ hj (Fin.ext h)
            simp [hj0]
          · intro h; exact absurd (Finset.mem_univ _) h
        rw [h1, mul_one]
    have hc₀_eq_c₀' : ∀ n, 0 < n → c₀ n = c₀' n := fun n hn ↦ by
      simp only [c₀, hn, ↓reduceDIte, c₀']
      congr 1; ext j
      rw [EuclideanSpace.single]
      simp only [PiLp.single_apply, Fin.ext_iff]
    have hmean := tendsto_integral_rlpTruncPrimalVal_eq_rlpOptObjectiveOfProfile hα_pos.le hm hc₀'
      hF hF0 hx₀ hx₀R hFx₀ hout' hRy2
    have hpoinc : Tendsto (fun n : ℕ ↦ R_x * ((Real.sqrt (n : ℝ))⁻¹ * R_y)) atTop (nhds 0) := by
      have hinv : Tendsto (fun n : ℕ ↦ (Real.sqrt (n : ℝ))⁻¹) atTop (nhds 0) :=
        tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
      simpa only [mul_zero, zero_mul] using (hinv.mul_const R_y).const_mul R_x
    have hgap : Tendsto (fun n : ℕ ↦
        |∫ A, rlpTruncPrimalVal R_x R_y (c₀' n) (fun _ : Fin (m n) ↦ (1 : ℝ)) A
          ∂(TauCeti.Probability.stdGaussianMatrix (m n) n) - rlpOptObjective α|)
        atTop (nhds 0) := by
      simpa [rlpOptObjective_def, Real.norm_eq_abs] using
        tendsto_iff_norm_sub_tendsto_zero.mp hmean
    refine squeeze_zero' (.of_forall fun _ ↦ integral_nonneg fun _ ↦ abs_nonneg _) ?_
      (by simpa only [add_zero] using hpoinc.add hgap)
    filter_upwards [eventually_gt_atTop 0] with n hn
    rw [hc₀_eq_c₀' n hn]
    let μ := TauCeti.Probability.stdGaussianMatrix (m n) n
    let f : Matrix (Fin (m n)) (Fin n) ℝ → ℝ :=
      rlpTruncPrimalVal R_x R_y (c₀' n) (fun _ : Fin (m n) ↦ (1 : ℝ))
    have hf_int : Integrable f μ := ProbabilityTheory.integrable_gordonPrimalVal
      (isCompact_closedBall 0 R_x) (Metric.nonempty_closedBall.mpr hRx_pos.le)
      (isCompact_nonnegClosedBall (m n) ((Real.sqrt (n : ℝ))⁻¹ * R_y))
      (nonempty_nonnegClosedBall_iff.mpr (mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))
        hRy_pos.le))
      (continuous_rlpPsi (c₀' n) _).continuousOn
    set mA := ∫ A, f A ∂μ
    have htri : ∫ A, |f A - rlpOptObjective α| ∂μ ≤
        ∫ A, (|f A - mA| + |mA - rlpOptObjective α|) ∂μ := by
      refine integral_mono (hf_int.sub (integrable_const _)).abs
        ((hf_int.sub (integrable_const _)).abs.add (integrable_const _)) fun A ↦ ?_
      simpa [rlpOptObjective_def] using abs_sub_le (f A) mA (rlpOptObjective α)
    have hadd : ∫ A, |f A - mA| + |mA - rlpOptObjective α| ∂μ =
        (∫ A, |f A - mA| ∂μ) + |mA - rlpOptObjective α| := by
      have hi1 : Integrable (fun A ↦ |f A - mA|) μ := (hf_int.sub (integrable_const _)).abs
      have hi2 : Integrable (fun _ : Matrix (Fin (m n)) (Fin n) ℝ ↦
          |mA - rlpOptObjective α|) μ := integrable_const _
      exact (integral_add hi1 hi2).trans (by simp [integral_const, probReal_univ])
    exact (htri.trans_eq hadd).trans (add_le_add
      (integral_abs_rlpTruncPrimalVal_sub_integral_le hRx_pos.le hRy_pos.le (c₀' n) _) le_rfl)
  have hbad := tendsto_measureReal_not_exists_polyhedronMeanWidth_sub_lt hx₀.le hγ hRx_pos.le hRy1
    hc₀ hsub hslat hL1 hε
  exact tendsto_measureReal_eq_one_of_compl_event
    (fun n ↦ TauCeti.Probability.stdGaussianMatrix (m n) n)
    (hbad.congr fun n ↦ by congr 1)

end AllOnesTheorem2AndMeanWidth

end Papers.arxiv_2403_03637

end
