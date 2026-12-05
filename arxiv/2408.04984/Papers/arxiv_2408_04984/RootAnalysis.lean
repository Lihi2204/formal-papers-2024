module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thamer Hmidhi, Radhouane Fekih-Salem, and
   Jérôme Harmand, "Analysis of anaerobic digestion model with two serial interconnected
   chemostats", arXiv:2408.04984 (v1, HFH-24-08-09.tex), https://arxiv.org/abs/2408.04984v1.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors or
   copyright holders is implied. See README.md. -/

public import Papers.arxiv_2408_04984.BreakEven
public import Papers.arxiv_2408_04984.SimpleZeros

import Mathlib.Topology.Order.IntermediateValue

/-!
# Steady-State Root Analysis and `\phi_j` Functions

Proves existence, uniqueness, monotonicity, and odd generic multiplicity for the scalar
steady-state equations `f_1(x) = g_1(x)`, `f_2(x) = g_2(x)`,
and `f_3(x) = g_2(x)`, defines `x12Sol`, `x12SolE10`, `phi1`, `phi2`, and proves
`(S_1^{in} - \lambda_1^2) / k_1 < X_1^{2*}` when both `\lambda_1^1, \lambda_1^2 < S_1^{in}`.

## Main declarations

* `g1Fun_sub_f1Fun_strictMonoOn`, `x12Sol`, `lemH1`, `lemH1_of_nonneg`: unique solution
  `X_1^{2*}` of `f_1(x) = g_1(x)` on `(X_1^{1*}, S_1^{in} / k_1)` and `S_1^{in}`-monotonicity.
* `x12SolE10`, `sub_lambda1Two_div_lt_x12SolE10`: `X_1^{2*}` evaluated along `E_{10}` and strict
  comparison with `(S_1^{in} - \lambda_1^2) / k_1`.
* `phiVal`, `phiAux`, `phi1`, `phi2`: `WithBot ℝ` representations of `\phi_j`
  with universal order characterizations, `\phi_2 \le \phi_1`, and `S_1^{in}`-monotonicity.
* `lemH2_exists`, `lemH2_unique`, `lemH2_deriv_lt_at_unique`, `lemH2_odd`: solutions of
  `f_2(x) = g_2(x)`.
* `lemH3_exists`, `lemH3_unique`, `lemH3_deriv_lt_at_unique`, `lemH3_odd`: solutions of
  `f_3(x) = g_2(x)`.

## Source correspondence

All declarations live in `namespace Papers.arxiv_2408_04984`:

* Section `\label{SecExisMulti}` (`HFH-24-08-09.tex`):
  * `\label{TabFunc1}`: `x12SolE10`, `phiVal`, `phi1`, `phi2`.
* Appendix `\label{AppProof}`:
  * `\label{lemH1}`: `lemH1`, `lemH1_of_nonneg`, `x12Sol`, `x12Sol_strictMono_s1In`.
  * `\label{lemH2}`: `lemH2_exists`, `lemH2_unique`, `lemH2_deriv_lt_at_unique`, `lemH2_odd`.
  * `\label{lemH3}`: `lemH3_exists`, `lemH3_unique`, `lemH3_deriv_lt_at_unique`, `lemH3_odd`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2408_04984

open Set

/-! ## 1. Equation `f_1(x) = g_1(x)` and `x12Sol` -/

/-- Strict monotonicity of `x ↦ g_1(x) - f_1(x)` on `(0, S_1^{in} / k_1]` for `0 ≤ X_1^{1*}`. -/
theorem g1Fun_sub_f1Fun_strictMonoOn {sc : StoichCoeffs} {op : SerialOpParams} {μ₁ : ℝ → ℝ}
    {m₁ : ℝ} (h₁ : IsMonoGrowth μ₁ m₁) {x11Star : ℝ} (hx11 : 0 ≤ x11Star) :
    StrictMonoOn (fun x ↦ g1Fun op x11Star x - f1Fun sc op μ₁ x) (Ioc 0 (op.s1In / sc.k₁)) := by
  intro x hx y hy hxy
  have hg : g1Fun op x11Star x ≤ g1Fun op x11Star y :=
    gHyp_monotoneOn op hx11 hx.1 hy.1 hxy.le
  have hsy : 0 ≤ op.s1In - sc.k₁ * y := by
    have := (le_div_iff₀' sc.k₁_pos).mp hy.2; linarith
  have hsx : 0 ≤ op.s1In - sc.k₁ * x := by
    have := (le_div_iff₀' sc.k₁_pos).mp hx.2; linarith
  have hf : f1Fun sc op μ₁ y < f1Fun sc op μ₁ x :=
    h₁.strictMonoOn hsy hsx (by nlinarith [sc.k₁_pos])
  linarith

/-- Unique solution `X_1^{2*}` of `f_1(x) = g_1(x)` in `(X_1^{1*}, S_1^{in} / k_1)`. Returns `0`
outside the existence regime. -/
noncomputable def x12Sol (sc : StoichCoeffs) (op : SerialOpParams) (μ₁ : ℝ → ℝ)
    (x11Star : ℝ) : ℝ := by
  classical
  exact if h : ∃ x ∈ Ioo x11Star (op.s1In / sc.k₁),
      f1Fun sc op μ₁ x = g1Fun op x11Star x then
    Classical.choose h
  else
    0

theorem x12Sol_def (sc : StoichCoeffs) (op : SerialOpParams) (μ₁ : ℝ → ℝ) (x11Star : ℝ) :
    x12Sol sc op μ₁ x11Star = by
      classical
      exact if h : ∃ x ∈ Ioo x11Star (op.s1In / sc.k₁),
          f1Fun sc op μ₁ x = g1Fun op x11Star x then
        Classical.choose h
      else 0 := rfl

/-- Existence and uniqueness of a solution to `f_1(x) = g_1(x)` on `(X_1^{1*}, S_1^{in} / k_1)`
(`0 < X_1^{1*} < S_1^{in} / k_1`). -/
theorem lemH1 {sc : StoichCoeffs} {op : SerialOpParams} {μ₁ : ℝ → ℝ} {m₁ : ℝ}
    (h₁ : IsMonoGrowth μ₁ m₁) {x11Star : ℝ} (hx11_pos : 0 < x11Star)
    (hx11_lt : x11Star < op.s1In / sc.k₁) :
    ∃! x : ℝ, x ∈ Ioo x11Star (op.s1In / sc.k₁) ∧ f1Fun sc op μ₁ x = g1Fun op x11Star x := by
  let b : ℝ := op.s1In / sc.k₁
  let F : ℝ → ℝ := fun x ↦ f1Fun sc op μ₁ x - g1Fun op x11Star x
  have hcont_f : ContinuousOn (f1Fun sc op μ₁) (Icc x11Star b) :=
    continuousOn_affine_comp h₁.continuousOn
      (by dsimp [b]; rw [mul_div_cancel₀ _ sc.k₁_ne_zero, sub_self]) sc.k₁_pos
  have hcont_g : ContinuousOn (g1Fun op x11Star) (Icc x11Star b) :=
    (continuousOn_gHyp op x11Star).mono fun _ hx ↦ mem_Ioi.mpr (hx11_pos.trans_le hx.1)
  have hcont : ContinuousOn F (Icc x11Star b) := hcont_f.sub hcont_g
  have hFa : 0 < F x11Star := by
    have hs : 0 < op.s1In - sc.k₁ * x11Star := by
      have := (lt_div_iff₀' sc.k₁_pos).mp hx11_lt; linarith
    have hg0 : g1Fun op x11Star x11Star = 0 := by simp [g1Fun_def]
    simp only [F, f1Fun_def, hg0, sub_zero]
    exact h₁.pos_of_pos hs
  have hFb : F b < 0 := by
    have hs : op.s1In - sc.k₁ * b = 0 := by
      dsimp [b]; rw [mul_div_cancel₀ _ sc.k₁_ne_zero, sub_self]
    have hf0 : f1Fun sc op μ₁ b = 0 := by simp [f1Fun_def, hs, h₁.apply_zero]
    have hg_pos : 0 < g1Fun op x11Star b := by
      rw [g1Fun_def]
      exact mul_pos op.D₂_pos (div_pos (sub_pos.mpr hx11_lt) (hx11_pos.trans hx11_lt))
    linarith [show F b = f1Fun sc op μ₁ b - g1Fun op x11Star b from rfl]
  obtain ⟨x, hx_mem, hFx0⟩ := intermediate_value_Icc' hx11_lt.le hcont ⟨hFb.le, hFa.le⟩
  have hx_lt_b : x < b := lt_of_le_of_ne hx_mem.2 fun h ↦ by rw [h] at hFx0; exact hFb.ne hFx0
  have hx_gt_a : x11Star < x := lt_of_le_of_ne hx_mem.1 fun h ↦ by
    rw [← h] at hFx0; exact hFa.ne' hFx0
  have hmono := g1Fun_sub_f1Fun_strictMonoOn (sc := sc) (op := op) h₁ hx11_pos.le
  refine ⟨x, ⟨⟨hx_gt_a, hx_lt_b⟩, sub_eq_zero.mp hFx0⟩, fun y ⟨hy_mem, hyeq⟩ ↦ ?_⟩
  exact hmono.injOn ⟨hx11_pos.trans hy_mem.1, hy_mem.2.le⟩
    ⟨hx11_pos.trans hx_gt_a, hx_lt_b.le⟩ (by simp [hyeq, sub_eq_zero.mp hFx0])

/-- Variant of `lemH1` allowing `0 ≤ X_1^{1*}` when `D_2 < \mu_1(S_1^{in})` at `X_1^{1*} = 0`. -/
theorem lemH1_of_nonneg {sc : StoichCoeffs} {op : SerialOpParams} {μ₁ : ℝ → ℝ} {m₁ : ℝ}
    (h₁ : IsMonoGrowth μ₁ m₁) {x11Star : ℝ} (hx11_nn : 0 ≤ x11Star)
    (hx11_lt : x11Star < op.s1In / sc.k₁) (h0 : x11Star = 0 → op.D₂ < μ₁ op.s1In) :
    ∃! x : ℝ, x ∈ Ioo x11Star (op.s1In / sc.k₁) ∧ f1Fun sc op μ₁ x = g1Fun op x11Star x := by
  rcases hx11_nn.eq_or_lt with rfl | hpos
  · have hD : op.D₂ < μ₁ op.s1In := h0 rfl
    have hcont : ContinuousOn (f1Fun sc op μ₁) (Icc 0 (op.s1In / sc.k₁)) :=
      continuousOn_affine_comp h₁.continuousOn
        (by rw [mul_div_cancel₀ _ sc.k₁_ne_zero, sub_self]) sc.k₁_pos
    have hiv : op.D₂ ∈ Icc (f1Fun sc op μ₁ (op.s1In / sc.k₁)) (f1Fun sc op μ₁ 0) := by
      simp only [f1Fun_def, mul_div_cancel₀ _ sc.k₁_ne_zero, sub_self, h₁.apply_zero,
        mul_zero, sub_zero]
      exact ⟨op.D₂_pos.le, hD.le⟩
    obtain ⟨x, hx_mem, hfx⟩ := intermediate_value_Icc' hx11_lt.le hcont hiv
    have hx_pos : 0 < x := lt_of_le_of_ne hx_mem.1 fun h ↦ by
      rw [← h, f1Fun_def, mul_zero, sub_zero] at hfx; exact hD.ne hfx.symm
    have hx_lt : x < op.s1In / sc.k₁ := lt_of_le_of_ne hx_mem.2 fun h ↦ by
      rw [h, f1Fun_def, mul_div_cancel₀ _ sc.k₁_ne_zero, sub_self, h₁.apply_zero] at hfx
      exact op.D₂_pos.ne hfx
    have hgeq : ∀ t > 0, g1Fun op 0 t = op.D₂ := fun t ht ↦ by simp [g1Fun_def, ht.ne']
    refine ⟨x, ⟨⟨hx_pos, hx_lt⟩, hfx.trans (hgeq x hx_pos).symm⟩, fun y ⟨hy, hyeq⟩ ↦ ?_⟩
    have hmono := g1Fun_sub_f1Fun_strictMonoOn (sc := sc) (op := op) h₁ le_rfl
    exact hmono.injOn ⟨hy.1, hy.2.le⟩ ⟨hx_pos, hx_lt.le⟩ (by simp [hyeq, hfx, hgeq x hx_pos])
  · exact lemH1 h₁ hpos hx11_lt

theorem x12Sol_mem_Ioo {sc : StoichCoeffs} {op : SerialOpParams} {μ₁ : ℝ → ℝ} {m₁ : ℝ}
    (h₁ : IsMonoGrowth μ₁ m₁) {x11Star : ℝ} (hx11 : 0 < x11Star)
    (hx11_lt : x11Star < op.s1In / sc.k₁) :
    x12Sol sc op μ₁ x11Star ∈ Ioo x11Star (op.s1In / sc.k₁) := by
  classical
  obtain ⟨x, hx, -⟩ := lemH1 h₁ hx11 hx11_lt
  have hcond : ∃ y ∈ Ioo x11Star (op.s1In / sc.k₁), f1Fun sc op μ₁ y = g1Fun op x11Star y :=
    ⟨x, hx⟩
  rw [x12Sol_def, dite_eq_left hcond]
  exact (Classical.choose_spec hcond).1

theorem x12Sol_spec {sc : StoichCoeffs} {op : SerialOpParams} {μ₁ : ℝ → ℝ} {m₁ : ℝ}
    (h₁ : IsMonoGrowth μ₁ m₁) {x11Star : ℝ} (hx11 : 0 < x11Star)
    (hx11_lt : x11Star < op.s1In / sc.k₁) :
    f1Fun sc op μ₁ (x12Sol sc op μ₁ x11Star) = g1Fun op x11Star (x12Sol sc op μ₁ x11Star) := by
  classical
  obtain ⟨x, hx, -⟩ := lemH1 h₁ hx11 hx11_lt
  have hcond : ∃ y ∈ Ioo x11Star (op.s1In / sc.k₁), f1Fun sc op μ₁ y = g1Fun op x11Star y :=
    ⟨x, hx⟩
  rw [x12Sol_def, dite_eq_left hcond]
  exact (Classical.choose_spec hcond).2

theorem x12Sol_eq_of_mem_Ioo {sc : StoichCoeffs} {op : SerialOpParams} {μ₁ : ℝ → ℝ} {m₁ : ℝ}
    (h₁ : IsMonoGrowth μ₁ m₁) {x11Star x : ℝ} (hx11 : 0 < x11Star)
    (hx_mem : x ∈ Ioo x11Star (op.s1In / sc.k₁))
    (heq : f1Fun sc op μ₁ x = g1Fun op x11Star x) :
    x12Sol sc op μ₁ x11Star = x := by
  have hx11_lt : x11Star < op.s1In / sc.k₁ := hx_mem.1.trans hx_mem.2
  obtain ⟨u, hu, huniq⟩ := lemH1 h₁ hx11 hx11_lt
  have h1 := huniq _ ⟨x12Sol_mem_Ioo h₁ hx11 hx11_lt, x12Sol_spec h₁ hx11 hx11_lt⟩
  have h2 := huniq x ⟨hx_mem, heq⟩
  exact h1.trans h2.symm

theorem deriv_f1Fun_lt_deriv_g1Fun {sc : StoichCoeffs} {op : SerialOpParams} {μ₁ : ℝ → ℝ}
    {m₁ : ℝ} (h₁ : IsMonoGrowth μ₁ m₁) {x11Star x : ℝ} (hx11 : 0 ≤ x11Star)
    (hx_pos : 0 < x) (hx_lt : x < op.s1In / sc.k₁) :
    deriv (f1Fun sc op μ₁) x < deriv (g1Fun op x11Star) x := by
  have hs : 0 < op.s1In - sc.k₁ * x := by
    have := (lt_div_iff₀' sc.k₁_pos).mp hx_lt; linarith
  have hdf : HasDerivAt (f1Fun sc op μ₁) (-sc.k₁ * deriv μ₁ (op.s1In - sc.k₁ * x)) x :=
    hasDerivAt_f1Fun sc op h₁ hs
  have hdg : HasDerivAt (g1Fun op x11Star) (op.D₂ * x11Star / x ^ 2) x :=
    hasDerivAt_g1Fun op x11Star hx_pos
  rw [hdf.deriv, hdg.deriv]
  have hf_neg : -sc.k₁ * deriv μ₁ (op.s1In - sc.k₁ * x) < 0 :=
    mul_neg_of_neg_of_pos (neg_neg_of_pos sc.k₁_pos) (h₁.deriv_pos hs)
  have hg_nn : 0 ≤ op.D₂ * x11Star / x ^ 2 := by positivity [op.D₂_pos.le]
  exact hf_neg.trans_le hg_nn

theorem deriv_f1Fun_lt_deriv_g1Fun_at_x12Sol {sc : StoichCoeffs} {op : SerialOpParams}
    {μ₁ : ℝ → ℝ} {m₁ : ℝ} (h₁ : IsMonoGrowth μ₁ m₁) {x11Star : ℝ} (hx11 : 0 < x11Star)
    (hx11_lt : x11Star < op.s1In / sc.k₁) :
    deriv (f1Fun sc op μ₁) (x12Sol sc op μ₁ x11Star) <
      deriv (g1Fun op x11Star) (x12Sol sc op μ₁ x11Star) := by
  have hmem := x12Sol_mem_Ioo h₁ hx11 hx11_lt
  exact deriv_f1Fun_lt_deriv_g1Fun h₁ hx11.le (hx11.trans hmem.1) hmem.2

/-- Strict monotonicity of `x12Sol` when `S_1^{in}` strictly increases and `X_1^{1*}` does not
decrease (`D_2` fixed). -/
theorem x12Sol_strictMono_s1In {sc : StoichCoeffs} {op₁ op₂ : SerialOpParams} {μ₁ : ℝ → ℝ}
    {m₁ : ℝ} (h₁ : IsMonoGrowth μ₁ m₁) (hD₂ : op₁.D₂ = op₂.D₂)
    (hs1 : op₁.s1In < op₂.s1In) {x11₁ x11₂ : ℝ} (hx11₁ : 0 < x11₁)
    (hx11₁_lt : x11₁ < op₁.s1In / sc.k₁) (hx11₂ : 0 < x11₂)
    (hx11₂_lt : x11₂ < op₂.s1In / sc.k₁) (hx11_le : x11₁ ≤ x11₂) :
    x12Sol sc op₁ μ₁ x11₁ < x12Sol sc op₂ μ₁ x11₂ := by
  let x₁ := x12Sol sc op₁ μ₁ x11₁
  let x₂ := x12Sol sc op₂ μ₁ x11₂
  have hx₁_mem := x12Sol_mem_Ioo h₁ hx11₁ hx11₁_lt
  have hx₂_mem := x12Sol_mem_Ioo h₁ hx11₂ hx11₂_lt
  rcases le_or_gt x₁ x11₂ with hle | hgt
  · exact hle.trans_lt hx₂_mem.1
  · have hx₁_lt₂ : x₁ < op₂.s1In / sc.k₁ :=
      hx₁_mem.2.trans (div_lt_div_of_pos_right hs1 sc.k₁_pos)
    have hmono := g1Fun_sub_f1Fun_strictMonoOn h₁ (sc := sc) (op := op₂) hx11₂.le
    by_contra hnot
    have hx₂_le : x₂ ≤ x₁ := not_lt.mp hnot
    have hsub_le : g1Fun op₂ x11₂ x₂ - f1Fun sc op₂ μ₁ x₂ ≤
        g1Fun op₂ x11₂ x₁ - f1Fun sc op₂ μ₁ x₁ :=
      hmono.monotoneOn ⟨hx11₂.trans hx₂_mem.1, hx₂_mem.2.le⟩
        ⟨hx11₂.trans hgt, hx₁_lt₂.le⟩ hx₂_le
    have hx₁_pos : 0 < x₁ := hx11₁.trans hx₁_mem.1
    have hg_le : g1Fun op₂ x11₂ x₁ ≤ g1Fun op₁ x11₁ x₁ := by
      rw [g1Fun_def, g1Fun_def, ← hD₂]
      exact mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_right (sub_le_sub_left hx11_le x₁) hx₁_pos.le) op₁.D₂_pos.le
    have hs₁_nn : 0 ≤ op₁.s1In - sc.k₁ * x₁ := by
      have := (le_div_iff₀' sc.k₁_pos).mp hx₁_mem.2.le; linarith
    have hs₂_nn : 0 ≤ op₂.s1In - sc.k₁ * x₁ := by linarith
    have hf_lt : f1Fun sc op₁ μ₁ x₁ < f1Fun sc op₂ μ₁ x₁ :=
      h₁.strictMonoOn hs₁_nn hs₂_nn (by linarith)
    have heq₁ : f1Fun sc op₁ μ₁ x₁ = g1Fun op₁ x11₁ x₁ := x12Sol_spec h₁ hx11₁ hx11₁_lt
    have heq₂ : f1Fun sc op₂ μ₁ x₂ = g1Fun op₂ x11₂ x₂ := x12Sol_spec h₁ hx11₂ hx11₂_lt
    linarith

/-- Second-chemostat acidogenic biomass `X_1^{2*}(D, r, S_1^{in})` evaluated at the first-chemostat
equilibrium `X_1^{1*} = (S_1^{in} - \lambda_1^1) / k_1`. -/
noncomputable def x12SolE10 (sc : StoichCoeffs) (op : SerialOpParams) (μ₁ : ℝ → ℝ)
    (m₁ : ℝ) : ℝ :=
  x12Sol sc op μ₁ ((op.s1In - (lambda1One op μ₁ m₁).untopD 0) / sc.k₁)

theorem x12SolE10_def (sc : StoichCoeffs) (op : SerialOpParams) (μ₁ : ℝ → ℝ) (m₁ : ℝ) :
    x12SolE10 sc op μ₁ m₁ =
      x12Sol sc op μ₁ ((op.s1In - (lambda1One op μ₁ m₁).untopD 0) / sc.k₁) := rfl

section X12SolE10

variable {sc : StoichCoeffs} {μ₁ : ℝ → ℝ} {m₁ : ℝ} (h₁ : IsMonoGrowth μ₁ m₁)
include h₁

omit h₁ in
private lemma x11StarE10_bounds {op : SerialOpParams}
    (hs1 : lambda1One op μ₁ m₁ < (op.s1In : WithTop ℝ)) :
    let x11 := (op.s1In - (lambda1One op μ₁ m₁).untopD 0) / sc.k₁
    0 < x11 ∧ x11 < op.s1In / sc.k₁ := by
  have hne : lambda1One op μ₁ m₁ ≠ ⊤ := ne_top_of_lt hs1
  obtain ⟨l₁, hl₁⟩ := WithTop.ne_top_iff_exists.mp hne
  have hl₁_pos : 0 < l₁ := pos_of_lambda1_eq_coe hl₁.symm
  have hl₁_lt : l₁ < op.s1In := by rw [← WithTop.coe_lt_coe, hl₁]; exact hs1
  have hu : (lambda1One op μ₁ m₁).untopD 0 = l₁ := by rw [← hl₁, WithTop.untopD_coe]
  rw [hu]
  exact ⟨div_pos (sub_pos.mpr hl₁_lt) sc.k₁_pos,
    div_lt_div_of_pos_right (sub_lt_self op.s1In hl₁_pos) sc.k₁_pos⟩

theorem x12SolE10_mem_Ioo {op : SerialOpParams}
    (hs1 : lambda1One op μ₁ m₁ < (op.s1In : WithTop ℝ)) :
    x12SolE10 sc op μ₁ m₁ ∈
      Ioo ((op.s1In - (lambda1One op μ₁ m₁).untopD 0) / sc.k₁) (op.s1In / sc.k₁) := by
  obtain ⟨hpos, hlt⟩ := x11StarE10_bounds hs1
  exact x12Sol_mem_Ioo h₁ hpos hlt

theorem x12SolE10_pos {op : SerialOpParams}
    (hs1 : lambda1One op μ₁ m₁ < (op.s1In : WithTop ℝ)) :
    0 < x12SolE10 sc op μ₁ m₁ :=
  (x11StarE10_bounds hs1).1.trans (x12SolE10_mem_Ioo h₁ hs1).1

theorem x12SolE10_spec {op : SerialOpParams}
    (hs1 : lambda1One op μ₁ m₁ < (op.s1In : WithTop ℝ)) :
    f1Fun sc op μ₁ (x12SolE10 sc op μ₁ m₁) =
      g1Fun op ((op.s1In - (lambda1One op μ₁ m₁).untopD 0) / sc.k₁) (x12SolE10 sc op μ₁ m₁) := by
  obtain ⟨hpos, hlt⟩ := x11StarE10_bounds hs1
  exact x12Sol_spec h₁ hpos hlt

/-- Strict comparison `(S_1^{in} - \lambda_1^2) / k_1 < X_1^{2*}` whenever both
`\lambda_1^1 < S_1^{in}` and `\lambda_1^2 < S_1^{in}`. -/
theorem sub_lambda1Two_div_lt_x12SolE10 {op : SerialOpParams}
    (hs1 : lambda1One op μ₁ m₁ < (op.s1In : WithTop ℝ))
    (hs2 : lambda1Two op μ₁ m₁ < (op.s1In : WithTop ℝ)) :
    (op.s1In - (lambda1Two op μ₁ m₁).untopD 0) / sc.k₁ < x12SolE10 sc op μ₁ m₁ := by
  have hne2 : lambda1Two op μ₁ m₁ ≠ ⊤ := ne_top_of_lt hs2
  obtain ⟨l₂, hl₂⟩ := WithTop.ne_top_iff_exists.mp hne2
  obtain ⟨hl₂_pos, hμ₂⟩ := (lambda1_coe_eq_iff h₁).mp hl₂.symm
  have hl₂_lt : l₂ < op.s1In := by rw [← WithTop.coe_lt_coe, hl₂]; exact hs2
  have hu2 : (lambda1Two op μ₁ m₁).untopD 0 = l₂ := by rw [← hl₂, WithTop.untopD_coe]
  rw [hu2]
  let x11 : ℝ := (op.s1In - (lambda1One op μ₁ m₁).untopD 0) / sc.k₁
  let xtilde : ℝ := (op.s1In - l₂) / sc.k₁
  obtain ⟨hx11_pos, hx11_lt⟩ := x11StarE10_bounds (sc := sc) hs1
  have hxt_pos : 0 < xtilde := div_pos (sub_pos.mpr hl₂_lt) sc.k₁_pos
  have hxt_lt : xtilde < op.s1In / sc.k₁ :=
    div_lt_div_of_pos_right (sub_lt_self op.s1In hl₂_pos) sc.k₁_pos
  have hf_eq : f1Fun sc op μ₁ xtilde = op.D₂ := by
    rw [f1Fun_def]
    have hs_eq : op.s1In - sc.k₁ * xtilde = l₂ := by
      dsimp [xtilde]; field_simp [sc.k₁_ne_zero]; ring
    rw [hs_eq]; exact hμ₂
  have hg_lt : g1Fun op x11 xtilde < op.D₂ := gHyp_lt_D2 op hx11_pos hxt_pos
  have hx12_mem := x12SolE10_mem_Ioo (sc := sc) h₁ hs1
  have hx12_pos : 0 < x12SolE10 sc op μ₁ m₁ := hx11_pos.trans hx12_mem.1
  have hspec : f1Fun sc op μ₁ (x12SolE10 sc op μ₁ m₁) =
      g1Fun op x11 (x12SolE10 sc op μ₁ m₁) := x12SolE10_spec h₁ hs1
  have hsub_lt : g1Fun op x11 xtilde - f1Fun sc op μ₁ xtilde <
      g1Fun op x11 (x12SolE10 sc op μ₁ m₁) - f1Fun sc op μ₁ (x12SolE10 sc op μ₁ m₁) := by
    linarith
  have hmono := g1Fun_sub_f1Fun_strictMonoOn (sc := sc) (op := op) h₁ hx11_pos.le
  by_contra hle
  have hle' : x12SolE10 sc op μ₁ m₁ ≤ xtilde := not_lt.mp hle
  have := hmono.monotoneOn ⟨hx12_pos, hx12_mem.2.le⟩ ⟨hxt_pos, hxt_lt.le⟩ hle'
  linarith

/-- Strict monotonicity of `S_1^{in} ↦ X_1^{2*}(D, r, S_1^{in})` on `(\lambda_1^1, ∞)` with
`D` and `r` fixed. -/
theorem x12SolE10_strictMono_s1In {op₁ op₂ : SerialOpParams}
    (hD : op₁.D = op₂.D) (hr : op₁.r = op₂.r)
    (hs1 : lambda1One op₁ μ₁ m₁ < (op₁.s1In : WithTop ℝ)) (hs12 : op₁.s1In < op₂.s1In) :
    x12SolE10 sc op₁ μ₁ m₁ < x12SolE10 sc op₂ μ₁ m₁ := by
  have hD₁ : op₁.D₁ = op₂.D₁ := by simp [SerialOpParams.D₁_def, SerialOpParams.r₁_def, hD, hr]
  have hD₂ : op₁.D₂ = op₂.D₂ := by simp [SerialOpParams.D₂_def, SerialOpParams.r₂_def, hD, hr]
  have hl : lambda1One op₁ μ₁ m₁ = lambda1One op₂ μ₁ m₁ := by simp [lambda1One_def, hD₁]
  have hs2 : lambda1One op₂ μ₁ m₁ < (op₂.s1In : WithTop ℝ) :=
    hl ▸ hs1.trans (WithTop.coe_lt_coe.mpr hs12)
  obtain ⟨hp1, hlt1⟩ := x11StarE10_bounds (sc := sc) hs1
  obtain ⟨hp2, hlt2⟩ := x11StarE10_bounds (sc := sc) hs2
  have hx11_le : (op₁.s1In - (lambda1One op₁ μ₁ m₁).untopD 0) / sc.k₁ ≤
      (op₂.s1In - (lambda1One op₂ μ₁ m₁).untopD 0) / sc.k₁ := by
    rw [hl]
    exact div_le_div_of_nonneg_right (sub_le_sub_right hs12.le _) sc.k₁_nonneg
  exact x12Sol_strictMono_s1In h₁ hD₂ hs12 hp1 hlt1 hp2 hlt2 hx11_le

end X12SolE10

/-! ## 2. Auxiliary Functions `\phi_1, \phi_2` -/

/-- Real-valued difference `S_2^{in} + k_2 x_{12} - \lambda_2`. -/
noncomputable def phiVal (sc : StoichCoeffs) (op : SerialOpParams) (x12 l2 : ℝ) : ℝ :=
  op.s2In + sc.k₂ * x12 - l2

theorem phiVal_def (sc : StoichCoeffs) (op : SerialOpParams) (x12 l2 : ℝ) :
    phiVal sc op x12 l2 = op.s2In + sc.k₂ * x12 - l2 := rfl

/-- Auxiliary `WithBot ℝ` representation of `S_2^{in} + k_2 X_1^{2*} - l_2`, taking `⊥` when
`l_2 = ⊤`. -/
noncomputable def phiAux (sc : StoichCoeffs) (op : SerialOpParams) (μ₁ : ℝ → ℝ) (m₁ : ℝ)
    (l2 : WithTop ℝ) : WithBot ℝ := by
  classical
  exact if h : l2 ≠ ⊤ then
    ((phiVal sc op (x12SolE10 sc op μ₁ m₁) (l2.untop h) : ℝ) : WithBot ℝ)
  else
    ⊥

/-- Function `\phi_1(D, r, S_1^{in}, S_2^{in}) := S_2^{in} + k_2 X_1^{2*} - \lambda_2^{21}` in
`WithBot ℝ`. -/
noncomputable def phi1 (sc : StoichCoeffs) (op : SerialOpParams) (μ₁ μ₂ : ℝ → ℝ)
    (m₁ s₂m : ℝ) : WithBot ℝ :=
  phiAux sc op μ₁ m₁ (lambda21Two op μ₂ s₂m)

/-- Function `\phi_2(D, r, S_1^{in}, S_2^{in}) := S_2^{in} + k_2 X_1^{2*} - \lambda_2^{22}` in
`WithBot ℝ`. -/
noncomputable def phi2 (sc : StoichCoeffs) (op : SerialOpParams) (μ₁ μ₂ : ℝ → ℝ)
    (m₁ s₂m : ℝ) : WithBot ℝ :=
  phiAux sc op μ₁ m₁ (lambda22Two op μ₂ s₂m)

theorem phiAux_def (sc : StoichCoeffs) (op : SerialOpParams) (μ₁ : ℝ → ℝ) (m₁ : ℝ)
    (l2 : WithTop ℝ) :
    phiAux sc op μ₁ m₁ l2 = by
      classical
      exact if h : l2 ≠ ⊤ then
        ((phiVal sc op (x12SolE10 sc op μ₁ m₁) (l2.untop h) : ℝ) : WithBot ℝ)
      else ⊥ := rfl

theorem phi1_def (sc : StoichCoeffs) (op : SerialOpParams) (μ₁ μ₂ : ℝ → ℝ) (m₁ s₂m : ℝ) :
    phi1 sc op μ₁ μ₂ m₁ s₂m = phiAux sc op μ₁ m₁ (lambda21Two op μ₂ s₂m) := rfl

theorem phi2_def (sc : StoichCoeffs) (op : SerialOpParams) (μ₁ μ₂ : ℝ → ℝ) (m₁ s₂m : ℝ) :
    phi2 sc op μ₁ μ₂ m₁ s₂m = phiAux sc op μ₁ m₁ (lambda22Two op μ₂ s₂m) := rfl

@[simp]
theorem phiAux_top (sc : StoichCoeffs) (op : SerialOpParams) (μ₁ : ℝ → ℝ) (m₁ : ℝ) :
    phiAux sc op μ₁ m₁ ⊤ = ⊥ := by
  classical
  rw [phiAux_def, dite_eq_right (not_not.mpr rfl)]

@[simp]
theorem phiAux_coe (sc : StoichCoeffs) (op : SerialOpParams) (μ₁ : ℝ → ℝ) (m₁ l : ℝ) :
    phiAux sc op μ₁ m₁ (l : WithTop ℝ) =
      ((phiVal sc op (x12SolE10 sc op μ₁ m₁) l : ℝ) : WithBot ℝ) := by
  classical
  rw [phiAux_def, dite_eq_left WithTop.coe_ne_top]; rfl

theorem zero_lt_phiAux_iff (sc : StoichCoeffs) (op : SerialOpParams) (μ₁ : ℝ → ℝ) (m₁ : ℝ)
    (l2 : WithTop ℝ) :
    (0 : WithBot ℝ) < phiAux sc op μ₁ m₁ l2 ↔
      l2 < ((op.s2In + sc.k₂ * x12SolE10 sc op μ₁ m₁ : ℝ) : WithTop ℝ) := by
  cases l2 with
  | top =>
    rw [phiAux_top, ← WithBot.coe_zero]
    exact iff_of_false not_lt_bot not_top_lt
  | coe l =>
    rw [phiAux_coe, phiVal_def, ← WithBot.coe_zero, WithBot.coe_lt_coe, WithTop.coe_lt_coe,
      sub_pos]

theorem phiAux_lt_zero_iff (sc : StoichCoeffs) (op : SerialOpParams) (μ₁ : ℝ → ℝ) (m₁ : ℝ)
    (l2 : WithTop ℝ) :
    phiAux sc op μ₁ m₁ l2 < (0 : WithBot ℝ) ↔
      ((op.s2In + sc.k₂ * x12SolE10 sc op μ₁ m₁ : ℝ) : WithTop ℝ) < l2 := by
  cases l2 with
  | top =>
    rw [phiAux_top, ← WithBot.coe_zero]
    exact iff_of_true (WithBot.bot_lt_coe 0) (WithTop.coe_lt_top _)
  | coe l =>
    rw [phiAux_coe, phiVal_def, ← WithBot.coe_zero, WithBot.coe_lt_coe, WithTop.coe_lt_coe,
      sub_neg]

theorem phiAux_eq_zero_iff (sc : StoichCoeffs) (op : SerialOpParams) (μ₁ : ℝ → ℝ) (m₁ : ℝ)
    (l2 : WithTop ℝ) :
    phiAux sc op μ₁ m₁ l2 = 0 ↔
      ((op.s2In + sc.k₂ * x12SolE10 sc op μ₁ m₁ : ℝ) : WithTop ℝ) = l2 := by
  cases l2 with
  | top =>
    rw [phiAux_top, ← WithBot.coe_zero]
    exact iff_of_false WithBot.bot_ne_coe WithTop.coe_ne_top
  | coe l =>
    rw [phiAux_coe, phiVal_def, ← WithBot.coe_zero, WithBot.coe_eq_coe, WithTop.coe_eq_coe,
      sub_eq_zero, eq_comm]

theorem zero_lt_phi1_iff (sc : StoichCoeffs) (op : SerialOpParams) (μ₁ μ₂ : ℝ → ℝ) (m₁ s₂m : ℝ) :
    (0 : WithBot ℝ) < phi1 sc op μ₁ μ₂ m₁ s₂m ↔
      lambda21Two op μ₂ s₂m < ((op.s2In + sc.k₂ * x12SolE10 sc op μ₁ m₁ : ℝ) : WithTop ℝ) :=
  zero_lt_phiAux_iff sc op μ₁ m₁ (lambda21Two op μ₂ s₂m)

theorem zero_lt_phi2_iff (sc : StoichCoeffs) (op : SerialOpParams) (μ₁ μ₂ : ℝ → ℝ) (m₁ s₂m : ℝ) :
    (0 : WithBot ℝ) < phi2 sc op μ₁ μ₂ m₁ s₂m ↔
      lambda22Two op μ₂ s₂m < ((op.s2In + sc.k₂ * x12SolE10 sc op μ₁ m₁ : ℝ) : WithTop ℝ) :=
  zero_lt_phiAux_iff sc op μ₁ m₁ (lambda22Two op μ₂ s₂m)

theorem phi1_lt_zero_iff (sc : StoichCoeffs) (op : SerialOpParams) (μ₁ μ₂ : ℝ → ℝ) (m₁ s₂m : ℝ) :
    phi1 sc op μ₁ μ₂ m₁ s₂m < (0 : WithBot ℝ) ↔
      ((op.s2In + sc.k₂ * x12SolE10 sc op μ₁ m₁ : ℝ) : WithTop ℝ) < lambda21Two op μ₂ s₂m :=
  phiAux_lt_zero_iff sc op μ₁ m₁ (lambda21Two op μ₂ s₂m)

theorem phi2_lt_zero_iff (sc : StoichCoeffs) (op : SerialOpParams) (μ₁ μ₂ : ℝ → ℝ) (m₁ s₂m : ℝ) :
    phi2 sc op μ₁ μ₂ m₁ s₂m < (0 : WithBot ℝ) ↔
      ((op.s2In + sc.k₂ * x12SolE10 sc op μ₁ m₁ : ℝ) : WithTop ℝ) < lambda22Two op μ₂ s₂m :=
  phiAux_lt_zero_iff sc op μ₁ m₁ (lambda22Two op μ₂ s₂m)

theorem phi1_eq_zero_iff (sc : StoichCoeffs) (op : SerialOpParams) (μ₁ μ₂ : ℝ → ℝ) (m₁ s₂m : ℝ) :
    phi1 sc op μ₁ μ₂ m₁ s₂m = 0 ↔
      ((op.s2In + sc.k₂ * x12SolE10 sc op μ₁ m₁ : ℝ) : WithTop ℝ) = lambda21Two op μ₂ s₂m :=
  phiAux_eq_zero_iff sc op μ₁ m₁ (lambda21Two op μ₂ s₂m)

theorem phi2_eq_zero_iff (sc : StoichCoeffs) (op : SerialOpParams) (μ₁ μ₂ : ℝ → ℝ) (m₁ s₂m : ℝ) :
    phi2 sc op μ₁ μ₂ m₁ s₂m = 0 ↔
      ((op.s2In + sc.k₂ * x12SolE10 sc op μ₁ m₁ : ℝ) : WithTop ℝ) = lambda22Two op μ₂ s₂m :=
  phiAux_eq_zero_iff sc op μ₁ m₁ (lambda22Two op μ₂ s₂m)

theorem phi2_le_phi1 {sc : StoichCoeffs} {op : SerialOpParams} {μ₁ μ₂ : ℝ → ℝ} {m₁ s₂m : ℝ}
    (h₂ : IsInhibitedGrowth μ₂ s₂m) :
    phi2 sc op μ₁ μ₂ m₁ s₂m ≤ phi1 sc op μ₁ μ₂ m₁ s₂m := by
  have hle : lambda21Two op μ₂ s₂m ≤ lambda22Two op μ₂ s₂m := lambda21_le_lambda22 h₂ op.D₂
  cases h22 : lambda22Two op μ₂ s₂m with
  | top => simp [phi2_def, h22]
  | coe l₂ =>
    have h21_ne : lambda21Two op μ₂ s₂m ≠ ⊤ :=
      ne_top_of_le_ne_top WithTop.coe_ne_top (h22 ▸ hle)
    obtain ⟨l₁, h21⟩ := WithTop.ne_top_iff_exists.mp h21_ne
    have hl₁₂ : l₁ ≤ l₂ := by rw [← WithTop.coe_le_coe, h21, ← h22]; exact hle
    simp only [phi1_def, phi2_def, ← h21, h22, phiAux_coe, phiVal_def, WithBot.coe_le_coe]
    linarith

/-- Strict monotonicity of `S_1^{in} ↦ \phi_j` on `(\lambda_1^1, ∞)` when `D, r, S_2^{in}` are
fixed and `D ≤ D_2^m`. -/
theorem phiAux_strictMono_s1In {sc : StoichCoeffs} {op₁ op₂ : SerialOpParams} {μ₁ : ℝ → ℝ}
    {m₁ : ℝ} (h₁ : IsMonoGrowth μ₁ m₁) (hD : op₁.D = op₂.D) (hr : op₁.r = op₂.r)
    (hs2 : op₁.s2In = op₂.s2In) (hs1 : lambda1One op₁ μ₁ m₁ < (op₁.s1In : WithTop ℝ))
    (hs12 : op₁.s1In < op₂.s1In) {l2 : WithTop ℝ} (hl2 : l2 ≠ ⊤) :
    phiAux sc op₁ μ₁ m₁ l2 < phiAux sc op₂ μ₁ m₁ l2 := by
  obtain ⟨l, rfl⟩ := WithTop.ne_top_iff_exists.mp hl2
  simp only [phiAux_coe, phiVal_def, WithBot.coe_lt_coe, hs2]
  have hx := x12SolE10_strictMono_s1In h₁ hD hr hs1 hs12 (sc := sc)
  nlinarith [sc.k₂_pos]

/-! ## 3. Equations `f_2(x) = g_2(x)` and `f_3(x) = g_2(x)` -/

private lemma g2Fun_sub_f_strictMonoOn {k₃ c : ℝ} (hk₃ : 0 < k₃) (op : SerialOpParams)
    {μ₂ : ℝ → ℝ} {s₂m : ℝ} (h₂ : IsInhibitedGrowth μ₂ s₂m) {x21Star : ℝ} (hx21 : 0 ≤ x21Star)
    {a : ℝ} (ha_pos : 0 < a) (ha : (c - s₂m) / k₃ ≤ a) :
    StrictMonoOn (fun x ↦ g2Fun op x21Star x - μ₂ (c - k₃ * x)) (Icc a (c / k₃)) := by
  intro x hx y hy hxy
  have hx_pos : 0 < x := ha_pos.trans_le hx.1
  have hy_pos : 0 < y := hx_pos.trans hxy
  have hg : g2Fun op x21Star x ≤ g2Fun op x21Star y :=
    gHyp_monotoneOn op hx21 hx_pos hy_pos hxy.le
  have hcx : c - k₃ * x ≤ s₂m := by
    have := (div_le_iff₀ hk₃).mp (ha.trans hx.1); linarith
  have hcy0 : 0 ≤ c - k₃ * y := by
    have := (le_div_iff₀ hk₃).mp hy.2; linarith
  have hcy : c - k₃ * y ≤ s₂m := by linarith [mul_lt_mul_of_pos_left hxy hk₃]
  have hcx0 : 0 ≤ c - k₃ * x := by linarith [mul_lt_mul_of_pos_left hxy hk₃]
  have hf : μ₂ (c - k₃ * y) < μ₂ (c - k₃ * x) :=
    h₂.strictMonoOn_Icc ⟨hcy0, hcy⟩ ⟨hcx0, hcx⟩ (by nlinarith)
  linarith

private lemma f_eq_g2_exists {c k₃ : ℝ} (hk₃ : 0 < k₃) (op : SerialOpParams) {μ₂ : ℝ → ℝ}
    {s₂m : ℝ} (h₂ : IsInhibitedGrowth μ₂ s₂m) {x21Star : ℝ} (hx21_pos : 0 < x21Star)
    (hx21_lt : x21Star < c / k₃) :
    ∃ x ∈ Ioo x21Star (c / k₃), μ₂ (c - k₃ * x) = g2Fun op x21Star x := by
  let b : ℝ := c / k₃
  let F : ℝ → ℝ := fun x ↦ μ₂ (c - k₃ * x) - g2Fun op x21Star x
  have hcont_f : ContinuousOn (fun x ↦ μ₂ (c - k₃ * x)) (Icc x21Star b) :=
    continuousOn_affine_comp h₂.continuousOn
      (by dsimp [b]; rw [mul_div_cancel₀ _ hk₃.ne', sub_self]) hk₃
  have hcont_g : ContinuousOn (g2Fun op x21Star) (Icc x21Star b) :=
    (continuousOn_gHyp op x21Star).mono fun _ hx ↦ mem_Ioi.mpr (hx21_pos.trans_le hx.1)
  have hcont : ContinuousOn F (Icc x21Star b) := hcont_f.sub hcont_g
  have hFa : 0 < F x21Star := by
    have hs : 0 < c - k₃ * x21Star := by
      have := (lt_div_iff₀ hk₃).mp hx21_lt; linarith
    have hg0 : g2Fun op x21Star x21Star = 0 := by simp [g2Fun_def]
    simp only [F, hg0, sub_zero]
    exact h₂.pos_of_pos hs
  have hFb : F b < 0 := by
    have hs : c - k₃ * b = 0 := by dsimp [b]; rw [mul_div_cancel₀ _ hk₃.ne', sub_self]
    have hf0 : μ₂ (c - k₃ * b) = 0 := by rw [hs, h₂.apply_zero]
    have hg_pos : 0 < g2Fun op x21Star b := by
      rw [g2Fun_def]
      exact mul_pos op.D₂_pos (div_pos (sub_pos.mpr hx21_lt) (hx21_pos.trans hx21_lt))
    linarith [show F b = μ₂ (c - k₃ * b) - g2Fun op x21Star b from rfl]
  obtain ⟨x, hx_mem, hFx0⟩ := intermediate_value_Icc' hx21_lt.le hcont ⟨hFb.le, hFa.le⟩
  refine ⟨x, ⟨lt_of_le_of_ne hx_mem.1 ?_, lt_of_le_of_ne hx_mem.2 ?_⟩, sub_eq_zero.mp hFx0⟩
  · rintro rfl; exact hFa.ne' hFx0
  · rintro rfl; exact hFb.ne hFx0

private lemma f_eq_g2_unique {c k₃ : ℝ} (hk₃ : 0 < k₃) (op : SerialOpParams) {μ₂ : ℝ → ℝ}
    {s₂m : ℝ} (h₂ : IsInhibitedGrowth μ₂ s₂m) {x21Star : ℝ} (hx21_pos : 0 < x21Star)
    (hx21_lt : x21Star < c / k₃) (hxm : (c - s₂m) / k₃ ≤ x21Star) :
    ∃! x : ℝ, x ∈ Ioo x21Star (c / k₃) ∧ μ₂ (c - k₃ * x) = g2Fun op x21Star x := by
  obtain ⟨x, hx_mem, hx_eq⟩ := f_eq_g2_exists hk₃ op h₂ hx21_pos hx21_lt
  have hmono := g2Fun_sub_f_strictMonoOn hk₃ op h₂ hx21_pos.le hx21_pos hxm
  refine ⟨x, ⟨hx_mem, hx_eq⟩, fun y ⟨hy_mem, hy_eq⟩ ↦ ?_⟩
  exact hmono.injOn ⟨hy_mem.1.le, hy_mem.2.le⟩ ⟨hx_mem.1.le, hx_mem.2.le⟩
    (by simp [hy_eq, hx_eq])

private lemma f_eq_g2_deriv_lt {c k₃ : ℝ} (hk₃ : 0 < k₃) (op : SerialOpParams) {μ₂ : ℝ → ℝ}
    {s₂m : ℝ} (h₂ : IsInhibitedGrowth μ₂ s₂m) {x21Star x : ℝ} (hx21_pos : 0 < x21Star)
    (hxm : (c - s₂m) / k₃ ≤ x21Star) (hx_mem : x ∈ Ioo x21Star (c / k₃)) :
    deriv (fun t ↦ μ₂ (c - k₃ * t)) x < deriv (g2Fun op x21Star) x := by
  have hs_pos : 0 < c - k₃ * x := by
    have := (lt_div_iff₀ hk₃).mp hx_mem.2; linarith
  have hxm_lt : (c - s₂m) / k₃ < x := hxm.trans_lt hx_mem.1
  have hs_lt : c - k₃ * x < s₂m := by
    have := (div_lt_iff₀ hk₃).mp hxm_lt; linarith
  have hdf : HasDerivAt (fun t ↦ μ₂ (c - k₃ * t)) (-k₃ * deriv μ₂ (c - k₃ * x)) x :=
    hasDerivAt_affine_comp (fun _ hp ↦ h₂.hasDerivAt_of_pos hp) hs_pos
  have hdg : HasDerivAt (g2Fun op x21Star) (op.D₂ * x21Star / x ^ 2) x :=
    hasDerivAt_g2Fun op x21Star (hx21_pos.trans hx_mem.1)
  rw [hdf.deriv, hdg.deriv]
  have hf_neg : -k₃ * deriv μ₂ (c - k₃ * x) < 0 :=
    mul_neg_of_neg_of_pos (neg_neg_of_pos hk₃) (h₂.deriv_pos_of_mem_Ioo ⟨hs_pos, hs_lt⟩)
  have hg_pos : 0 < op.D₂ * x21Star / x ^ 2 := by
    have hx_pos := hx21_pos.trans hx_mem.1; positivity [op.D₂_pos, hx21_pos]
  exact hf_neg.trans hg_pos

private lemma f_eq_g2_odd {c k₃ : ℝ} (hk₃ : 0 < k₃) (op : SerialOpParams) {μ₂ : ℝ → ℝ}
    {s₂m : ℝ} (h₂ : IsInhibitedGrowth μ₂ s₂m) {x21Star : ℝ} (hx21_pos : 0 < x21Star)
    (hx21_lt : x21Star < c / k₃)
    (hsimple : ∀ x ∈ Ioo x21Star (c / k₃),
      μ₂ (c - k₃ * x) = g2Fun op x21Star x →
        deriv (fun t ↦ μ₂ (c - k₃ * t)) x ≠ deriv (g2Fun op x21Star) x) :
    {x ∈ Ioo x21Star (c / k₃) | μ₂ (c - k₃ * x) = g2Fun op x21Star x}.Finite ∧
      Odd {x ∈ Ioo x21Star (c / k₃) | μ₂ (c - k₃ * x) = g2Fun op x21Star x}.ncard ∧
      ∃ x ∈ Ioo x21Star (c / k₃), μ₂ (c - k₃ * x) = g2Fun op x21Star x ∧
        deriv (fun t ↦ μ₂ (c - k₃ * t)) x < deriv (g2Fun op x21Star) x := by
  let b : ℝ := c / k₃
  let F : ℝ → ℝ := fun x ↦ μ₂ (c - k₃ * x) - g2Fun op x21Star x
  let F' : ℝ → ℝ := fun x ↦ deriv (fun t ↦ μ₂ (c - k₃ * t)) x - deriv (g2Fun op x21Star) x
  have hcont_f : ContinuousOn (fun x ↦ μ₂ (c - k₃ * x)) (Icc x21Star b) :=
    continuousOn_affine_comp h₂.continuousOn
      (by dsimp [b]; rw [mul_div_cancel₀ _ hk₃.ne', sub_self]) hk₃
  have hcont_g : ContinuousOn (g2Fun op x21Star) (Icc x21Star b) :=
    (continuousOn_gHyp op x21Star).mono fun _ hx ↦ mem_Ioi.mpr (hx21_pos.trans_le hx.1)
  have hcont : ContinuousOn F (Icc x21Star b) := hcont_f.sub hcont_g
  have ha : 0 < F x21Star := by
    have hs : 0 < c - k₃ * x21Star := by
      have := (lt_div_iff₀ hk₃).mp hx21_lt; linarith
    have hg0 : g2Fun op x21Star x21Star = 0 := by simp [g2Fun_def]
    simp only [F, hg0, sub_zero]
    exact h₂.pos_of_pos hs
  have hb : F b < 0 := by
    have hs : c - k₃ * b = 0 := by dsimp [b]; rw [mul_div_cancel₀ _ hk₃.ne', sub_self]
    have hf0 : μ₂ (c - k₃ * b) = 0 := by rw [hs, h₂.apply_zero]
    have hg_pos : 0 < g2Fun op x21Star b := by
      rw [g2Fun_def]
      exact mul_pos op.D₂_pos (div_pos (sub_pos.mpr hx21_lt) (hx21_pos.trans hx21_lt))
    linarith [show F b = μ₂ (c - k₃ * b) - g2Fun op x21Star b from rfl]
  have hderiv : ∀ x ∈ Ioo x21Star b, F x = 0 → HasDerivAt F (F' x) x := by
    intro x hx _
    have hs : 0 < c - k₃ * x := by
      have := (lt_div_iff₀ hk₃).mp hx.2; linarith
    have hdf := hasDerivAt_affine_comp (fun _ hp ↦ h₂.hasDerivAt_of_pos hp) hs
    have hdg := hasDerivAt_g2Fun op x21Star (hx21_pos.trans hx.1)
    rw [← hdf.deriv] at hdf
    rw [← hdg.deriv] at hdg
    exact hdf.sub hdg
  have hne : ∀ x ∈ Ioo x21Star b, F x = 0 → F' x ≠ 0 := fun x hx hFx ↦
    sub_ne_zero.mpr (hsimple x hx (sub_eq_zero.mp hFx))
  have hres := odd_ncard_zeros_of_simple (F := F) (F' := F') hx21_lt hcont ha hb hderiv hne
  have hset : {x ∈ Ioo x21Star b | F x = 0} =
      {x ∈ Ioo x21Star (c / k₃) | μ₂ (c - k₃ * x) = g2Fun op x21Star x} := by
    ext x; simp [F, b, sub_eq_zero]
  change {x ∈ Ioo x21Star b | F x = 0}.Finite ∧ Odd {x ∈ Ioo x21Star b | F x = 0}.ncard ∧
      ∃ x ∈ Ioo x21Star b, F x = 0 ∧ F' x < 0 at hres
  rw [hset] at hres
  refine ⟨hres.1, hres.2.1, ?_⟩
  obtain ⟨x, hx_mem, hFx0, hF'⟩ := hres.2.2
  exact ⟨x, hx_mem, sub_eq_zero.mp hFx0, sub_neg.mp hF'⟩

/-- Existence of a solution to `f_2(x) = g_2(x)` in `(X_2^{1*}, S_2^{in} / k_3)`. -/
theorem lemH2_exists {sc : StoichCoeffs} {op : SerialOpParams} {μ₂ : ℝ → ℝ} {s₂m : ℝ}
    (h₂ : IsInhibitedGrowth μ₂ s₂m) {x21Star : ℝ} (hx21_pos : 0 < x21Star)
    (hx21_lt : x21Star < op.s2In / sc.k₃) :
    ∃ x ∈ Ioo x21Star (op.s2In / sc.k₃), f2Fun sc op μ₂ x = g2Fun op x21Star x :=
  f_eq_g2_exists sc.k₃_pos op h₂ hx21_pos hx21_lt

/-- Uniqueness of the solution to `f_2(x) = g_2(x)` in `(X_2^{1*}, S_2^{in} / k_3)` when
`x_1^m ≤ X_2^{1*}` (`\label{lemH2}(1)`). -/
theorem lemH2_unique {sc : StoichCoeffs} {op : SerialOpParams} {μ₂ : ℝ → ℝ} {s₂m : ℝ}
    (h₂ : IsInhibitedGrowth μ₂ s₂m) {x21Star : ℝ} (hx21_pos : 0 < x21Star)
    (hx21_lt : x21Star < op.s2In / sc.k₃) (hxm : x1m sc op s₂m ≤ x21Star) :
    ∃! x : ℝ, x ∈ Ioo x21Star (op.s2In / sc.k₃) ∧ f2Fun sc op μ₂ x = g2Fun op x21Star x :=
  f_eq_g2_unique sc.k₃_pos op h₂ hx21_pos hx21_lt hxm

/-- Derivative inequality `f_2'(x) < g_2'(x)` at any root `x ∈ (X_2^{1*}, S_2^{in} / k_3)` when
`x_1^m ≤ X_2^{1*}` (`\label{lemH2}(1)`). -/
theorem lemH2_deriv_lt_at_unique {sc : StoichCoeffs} {op : SerialOpParams} {μ₂ : ℝ → ℝ}
    {s₂m : ℝ} (h₂ : IsInhibitedGrowth μ₂ s₂m) {x21Star x : ℝ} (hx21_pos : 0 < x21Star)
    (hxm : x1m sc op s₂m ≤ x21Star) (hx_mem : x ∈ Ioo x21Star (op.s2In / sc.k₃)) :
    deriv (f2Fun sc op μ₂) x < deriv (g2Fun op x21Star) x :=
  f_eq_g2_deriv_lt sc.k₃_pos op h₂ hx21_pos hxm hx_mem

/-- Finiteness, odd cardinality, and existence of a branch with `f_2'(x) < g_2'(x)` when all
interior roots of `f_2 = g_2` are simple (`\label{lemH2}(2)`). -/
theorem lemH2_odd {sc : StoichCoeffs} {op : SerialOpParams} {μ₂ : ℝ → ℝ} {s₂m : ℝ}
    (h₂ : IsInhibitedGrowth μ₂ s₂m) {x21Star : ℝ} (hx21_pos : 0 < x21Star)
    (hx21_lt : x21Star < op.s2In / sc.k₃)
    (hsimple : ∀ x ∈ Ioo x21Star (op.s2In / sc.k₃),
      f2Fun sc op μ₂ x = g2Fun op x21Star x →
        deriv (f2Fun sc op μ₂) x ≠ deriv (g2Fun op x21Star) x) :
    {x ∈ Ioo x21Star (op.s2In / sc.k₃) | f2Fun sc op μ₂ x = g2Fun op x21Star x}.Finite ∧
      Odd {x ∈ Ioo x21Star (op.s2In / sc.k₃) |
        f2Fun sc op μ₂ x = g2Fun op x21Star x}.ncard ∧
      ∃ x ∈ Ioo x21Star (op.s2In / sc.k₃), f2Fun sc op μ₂ x = g2Fun op x21Star x ∧
        deriv (f2Fun sc op μ₂) x < deriv (g2Fun op x21Star) x :=
  f_eq_g2_odd sc.k₃_pos op h₂ hx21_pos hx21_lt hsimple

/-- Existence of a solution to `f_3(x) = g_2(x)` in `(X_2^{1*}, d)`. -/
theorem lemH3_exists {sc : StoichCoeffs} {op : SerialOpParams} {μ₂ : ℝ → ℝ} {s₂m : ℝ}
    (h₂ : IsInhibitedGrowth μ₂ s₂m) {x12Star x21Star : ℝ} (hx21_pos : 0 < x21Star)
    (hx21_lt : x21Star < (op.s2In + sc.k₂ * x12Star) / sc.k₃) :
    ∃ x ∈ Ioo x21Star ((op.s2In + sc.k₂ * x12Star) / sc.k₃),
      f3Fun sc op μ₂ x12Star x = g2Fun op x21Star x :=
  f_eq_g2_exists sc.k₃_pos op h₂ hx21_pos hx21_lt

/-- Uniqueness of the solution to `f_3(x) = g_2(x)` in `(X_2^{1*}, d)` when `x_2^m ≤ X_2^{1*}`
(`\label{lemH3}(1)`). -/
theorem lemH3_unique {sc : StoichCoeffs} {op : SerialOpParams} {μ₂ : ℝ → ℝ} {s₂m : ℝ}
    (h₂ : IsInhibitedGrowth μ₂ s₂m) {x12Star x21Star : ℝ} (hx21_pos : 0 < x21Star)
    (hx21_lt : x21Star < (op.s2In + sc.k₂ * x12Star) / sc.k₃)
    (hxm : x2m sc op s₂m x12Star ≤ x21Star) :
    ∃! x : ℝ, x ∈ Ioo x21Star ((op.s2In + sc.k₂ * x12Star) / sc.k₃) ∧
      f3Fun sc op μ₂ x12Star x = g2Fun op x21Star x :=
  f_eq_g2_unique sc.k₃_pos op h₂ hx21_pos hx21_lt hxm

/-- Derivative inequality `f_3'(x) < g_2'(x)` at any root `x ∈ (X_2^{1*}, d)` when
`x_2^m ≤ X_2^{1*}` (`\label{lemH3}(1)`). -/
theorem lemH3_deriv_lt_at_unique {sc : StoichCoeffs} {op : SerialOpParams} {μ₂ : ℝ → ℝ}
    {s₂m : ℝ} (h₂ : IsInhibitedGrowth μ₂ s₂m) {x12Star x21Star x : ℝ} (hx21_pos : 0 < x21Star)
    (hxm : x2m sc op s₂m x12Star ≤ x21Star)
    (hx_mem : x ∈ Ioo x21Star ((op.s2In + sc.k₂ * x12Star) / sc.k₃)) :
    deriv (f3Fun sc op μ₂ x12Star) x < deriv (g2Fun op x21Star) x :=
  f_eq_g2_deriv_lt sc.k₃_pos op h₂ hx21_pos hxm hx_mem

/-- Finiteness, odd cardinality, and existence of a branch with `f_3'(x) < g_2'(x)` when all
interior roots of `f_3 = g_2` are simple (`\label{lemH3}(2)`). -/
theorem lemH3_odd {sc : StoichCoeffs} {op : SerialOpParams} {μ₂ : ℝ → ℝ} {s₂m : ℝ}
    (h₂ : IsInhibitedGrowth μ₂ s₂m) {x12Star x21Star : ℝ} (hx21_pos : 0 < x21Star)
    (hx21_lt : x21Star < (op.s2In + sc.k₂ * x12Star) / sc.k₃)
    (hsimple : ∀ x ∈ Ioo x21Star ((op.s2In + sc.k₂ * x12Star) / sc.k₃),
      f3Fun sc op μ₂ x12Star x = g2Fun op x21Star x →
        deriv (f3Fun sc op μ₂ x12Star) x ≠ deriv (g2Fun op x21Star) x) :
    {x ∈ Ioo x21Star ((op.s2In + sc.k₂ * x12Star) / sc.k₃) |
        f3Fun sc op μ₂ x12Star x = g2Fun op x21Star x}.Finite ∧
      Odd {x ∈ Ioo x21Star ((op.s2In + sc.k₂ * x12Star) / sc.k₃) |
        f3Fun sc op μ₂ x12Star x = g2Fun op x21Star x}.ncard ∧
      ∃ x ∈ Ioo x21Star ((op.s2In + sc.k₂ * x12Star) / sc.k₃),
        f3Fun sc op μ₂ x12Star x = g2Fun op x21Star x ∧
        deriv (f3Fun sc op μ₂ x12Star) x < deriv (g2Fun op x21Star) x :=
  f_eq_g2_odd sc.k₃_pos op h₂ hx21_pos hx21_lt hsimple

end Papers.arxiv_2408_04984
