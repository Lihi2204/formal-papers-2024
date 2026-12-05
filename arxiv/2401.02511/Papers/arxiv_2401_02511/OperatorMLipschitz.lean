module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maxence Lamarque, Luke Bhan, Rafael
   Vazquez, Miroslav Krstic, "Gain Scheduling with a Neural Operator for a Transport PDE with
   Nonlinear Recirculation", arXiv:2401.02511 (v1), https://arxiv.org/abs/2401.02511. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_02511.KernelRegularity

/-!
# Operator $\mathcal{M}$ Lipschitz Continuity (`lemma:M_Lipschitzness`)

This module proves explicit Lipschitz continuity estimates for the backstepping kernel
operator `\mathcal{K}` and its derivatives `\partial_\nu`, `\partial_x`, and
`\partial_\nu \partial_x` (`\mathcal{M}` in `\ref{def-operatorK}`) on rectangular
$C^{1,1}$-bounded gains (`\ref{lemma:M_Lipschitzness}` of `arXiv:2401.02511v1`).

## Main declarations

- `Papers.arxiv_2401_02511.kernelLipschitzConst`,
  `Papers.arxiv_2401_02511.kernelDnuLipschitzConst`,
  `Papers.arxiv_2401_02511.kernelDxLipschitzConst`,
  `Papers.arxiv_2401_02511.kernelDxnuLipschitzConst`,
  `Papers.arxiv_2401_02511.operatorMLipschitzConst`
- `Papers.arxiv_2401_02511.backsteppingKernel_lipschitz`,
  `Papers.arxiv_2401_02511.dnu_backsteppingKernel_lipschitz`,
  `Papers.arxiv_2401_02511.dx_backsteppingKernel_lipschitz`,
  `Papers.arxiv_2401_02511.dxnu_backsteppingKernel_lipschitz`,
  `Papers.arxiv_2401_02511.M_lipschitz`

## Source correspondence

- `\label{lemma:M_Lipschitzness}`: `backsteppingKernel_lipschitz`,
  `dnu_backsteppingKernel_lipschitz`, `dx_backsteppingKernel_lipschitz`,
  `dxnu_backsteppingKernel_lipschitz`, `M_lipschitz`.

## Formalization Notes

Note `\eqref{eq:K_Lipschitz}` in the source writes `<` rather than `\leq` inside a proof
display when `\beta_1 = \beta_2`; the non-strict inequality `\leq` is proved here.
-/

public section

namespace Papers.arxiv_2401_02511

open Filter MeasureTheory Metric Set Topology intervalIntegral

/-! ### 3. Operator $\mathcal{M}$ Lipschitz Continuity (`lemma:M_Lipschitzness`) -/

section OperatorMLipschitz

/-- Lipschitz constant for `β ↦ backsteppingKernel β` on `C^0([0, 1] × [-Bν, Bν])`. -/
noncomputable def kernelLipschitzConst (Bβ : ℝ) : ℝ :=
  (1 + Bβ * Real.exp Bβ) * Real.exp Bβ

lemma kernelLipschitzConst_def (Bβ : ℝ) :
    kernelLipschitzConst Bβ = (1 + Bβ * Real.exp Bβ) * Real.exp Bβ := by
  exact kernelLipschitzConst.eq_1 Bβ

lemma kernelLipschitzConst_pos {Bβ : ℝ} (hBβ : 0 ≤ Bβ) : 0 < kernelLipschitzConst Bβ := by
  rw [kernelLipschitzConst_def]; positivity

/-- Lipschitz constant for `β ↦ dnu Bν (backsteppingKernel β)` on
`C^{0,1}_ν([0, 1] × [-Bν, Bν])`. -/
noncomputable def kernelDnuLipschitzConst (Bβ Bβν : ℝ) : ℝ :=
  (1 + Bβ * Real.exp Bβ + Bβν * kernelLipschitzConst Bβ +
    max Bβ Bβν * Real.exp (max Bβ Bβν) * (1 + max Bβ Bβν)) * Real.exp Bβ

lemma kernelDnuLipschitzConst_def (Bβ Bβν : ℝ) :
    kernelDnuLipschitzConst Bβ Bβν =
      (1 + Bβ * Real.exp Bβ + Bβν * kernelLipschitzConst Bβ +
        max Bβ Bβν * Real.exp (max Bβ Bβν) * (1 + max Bβ Bβν)) * Real.exp Bβ := by
  exact kernelDnuLipschitzConst.eq_1 Bβ Bβν

lemma kernelDnuLipschitzConst_pos {Bβ Bβν : ℝ} (hBβ : 0 ≤ Bβ) (hBβν : 0 ≤ Bβν) :
    0 < kernelDnuLipschitzConst Bβ Bβν := by
  rw [kernelDnuLipschitzConst_def]
  have hk := kernelLipschitzConst_pos hBβ
  have hα : 0 ≤ max Bβ Bβν := hBβ.trans (le_max_left _ _)
  positivity

/-- Lipschitz constant for `β ↦ dx (backsteppingKernel β)` on `H`. -/
noncomputable def kernelDxLipschitzConst (Bβ Bβx : ℝ) : ℝ :=
  1 + (Bβ + Bβx) * kernelLipschitzConst Bβ + Bβ * Real.exp Bβ

lemma kernelDxLipschitzConst_def (Bβ Bβx : ℝ) :
    kernelDxLipschitzConst Bβ Bβx =
      1 + (Bβ + Bβx) * kernelLipschitzConst Bβ + Bβ * Real.exp Bβ := by
  exact kernelDxLipschitzConst.eq_1 Bβ Bβx

lemma kernelDxLipschitzConst_pos {Bβ Bβx : ℝ} (hBβ : 0 ≤ Bβ) (hBβx : 0 ≤ Bβx) :
    0 < kernelDxLipschitzConst Bβ Bβx := by
  rw [kernelDxLipschitzConst_def]; have hk := kernelLipschitzConst_pos hBβ; positivity

/-- Lipschitz constant for `β ↦ dxnu Bν (backsteppingKernel β)` on `H`. -/
noncomputable def kernelDxnuLipschitzConst (Bβ Bβν Bβx Bβxν : ℝ) : ℝ :=
  1 + (Bβν + Bβxν) * kernelLipschitzConst Bβ +
    (Bβ + Bβx) * kernelDnuLipschitzConst Bβ Bβν +
    2 * Bβ * Real.exp Bβ +
    2 * (max Bβ Bβν * Real.exp (max Bβ Bβν) * (1 + max Bβ Bβν))

lemma kernelDxnuLipschitzConst_def (Bβ Bβν Bβx Bβxν : ℝ) :
    kernelDxnuLipschitzConst Bβ Bβν Bβx Bβxν =
      1 + (Bβν + Bβxν) * kernelLipschitzConst Bβ +
        (Bβ + Bβx) * kernelDnuLipschitzConst Bβ Bβν +
        2 * Bβ * Real.exp Bβ +
        2 * (max Bβ Bβν * Real.exp (max Bβ Bβν) * (1 + max Bβ Bβν)) := by
  exact kernelDxnuLipschitzConst.eq_1 Bβ Bβν Bβx Bβxν

lemma kernelDxnuLipschitzConst_pos {Bβ Bβν Bβx Bβxν : ℝ}
    (hBβ : 0 ≤ Bβ) (hBβν : 0 ≤ Bβν) (hBβx : 0 ≤ Bβx) (hBβxν : 0 ≤ Bβxν) :
    0 < kernelDxnuLipschitzConst Bβ Bβν Bβx Bβxν := by
  rw [kernelDxnuLipschitzConst_def]
  have hk := kernelLipschitzConst_pos hBβ
  have hkν := kernelDnuLipschitzConst_pos hBβ hBβν
  have hα : 0 ≤ max Bβ Bβν := hBβ.trans (le_max_left _ _)
  positivity

/-- Combined uniform Lipschitz constant for the operator `\mathcal{M}` on `H`. -/
noncomputable def operatorMLipschitzConst (Bβ Bβν Bβx Bβxν : ℝ) : ℝ :=
  max (max (kernelLipschitzConst Bβ) (kernelDnuLipschitzConst Bβ Bβν))
    (max (kernelDxLipschitzConst Bβ Bβx) (kernelDxnuLipschitzConst Bβ Bβν Bβx Bβxν))

lemma operatorMLipschitzConst_def (Bβ Bβν Bβx Bβxν : ℝ) :
    operatorMLipschitzConst Bβ Bβν Bβx Bβxν =
      max (max (kernelLipschitzConst Bβ) (kernelDnuLipschitzConst Bβ Bβν))
        (max (kernelDxLipschitzConst Bβ Bβx) (kernelDxnuLipschitzConst Bβ Bβν Bβx Bβxν)) := by
  exact operatorMLipschitzConst.eq_1 Bβ Bβν Bβx Bβxν

lemma operatorMLipschitzConst_pos {Bβ Bβν Bβx Bβxν : ℝ} (hBβ : 0 ≤ Bβ) :
    0 < operatorMLipschitzConst Bβ Bβν Bβx Bβxν := by
  rw [operatorMLipschitzConst_def]
  exact (kernelLipschitzConst_pos hBβ).trans_le ((le_max_left _ _).trans (le_max_left _ _))

private lemma backsteppingKernel_uniform_bound {Bν Bβ : ℝ} {β : ℝ → ℝ → ℝ}
    (hβ : ContinuousOn (Function.uncurry β) (domainRect Bν))
    (hbd : ∀ x ∈ Icc (0 : ℝ) 1, ∀ ν ∈ Icc (-Bν) Bν, |β x ν| ≤ Bβ) (hBβ : 0 ≤ Bβ)
    {ν : ℝ} (hν : ν ∈ Icc (-Bν) Bν) :
    ∀ y ∈ Icc (0 : ℝ) 1, |backsteppingKernel β y ν| ≤ Bβ * Real.exp Bβ := fun _ hy ↦
  (backsteppingKernel_abs_le hβ hbd hy hν).trans
    (mul_le_mul_of_nonneg_left (exp_mul_le_exp hBβ hy) hBβ)

private lemma backsteppingKernel_dnu_uniform_bound {Bν Bβ Bβν : ℝ} (hBν : 0 < Bν)
    {β : ℝ → ℝ → ℝ} (hβ : ContinuousOn (Function.uncurry β) (domainRect Bν))
    (hβnu : ContinuousOn (Function.uncurry (dnu Bν β)) (domainRect Bν))
    (hd : ∀ x ∈ Icc (0 : ℝ) 1, ∀ ν ∈ Icc (-Bν) Bν,
      HasDerivWithinAt (fun η ↦ β x η) (dnu Bν β x ν) (Icc (-Bν) Bν) ν)
    (hBβ : ∀ x ∈ Icc (0 : ℝ) 1, ∀ ν ∈ Icc (-Bν) Bν, |β x ν| ≤ Bβ)
    (hBβν : ∀ x ∈ Icc (0 : ℝ) 1, ∀ ν ∈ Icc (-Bν) Bν, |dnu Bν β x ν| ≤ Bβν)
    (hBβ0 : 0 ≤ Bβ) {ν : ℝ} (hν : ν ∈ Icc (-Bν) Bν) :
    ∀ y ∈ Icc (0 : ℝ) 1,
      |dnu Bν (backsteppingKernel β) y ν| ≤
        max Bβ Bβν * Real.exp (max Bβ Bβν) * (1 + max Bβ Bβν) := fun _ hy ↦ by
  have hα : 0 ≤ max Bβ Bβν := hBβ0.trans (le_max_left _ _)
  exact (backsteppingKernel_dnu_abs_le hBν hβ hβnu hd hBβ hBβν hy hν).trans
    (mul_le_mul (mul_le_mul_of_nonneg_left (exp_mul_le_exp hα hy) hα)
      (by gcongr; exact mul_le_of_le_one_right hα hy.2)
      (add_nonneg zero_le_one (mul_nonneg hα hy.1)) (mul_nonneg hα (Real.exp_pos _).le))

private lemma gainHNorm_sub_bounds {Bν Bβ Bβν Bβx Bβxν : ℝ} (hBν : 0 < Bν)
    {β₁ β₂ : ℝ → ℝ → ℝ} (hbd₁ : HasRectC11Bounds Bν Bβ Bβν Bβx Bβxν β₁)
    (hbd₂ : HasRectC11Bounds Bν Bβ Bβν Bβx Bβxν β₂) :
    0 ≤ Bβ ∧ 0 ≤ Bβν ∧ 0 ≤ Bβx ∧ 0 ≤ Bβxν ∧
      0 ≤ rectSupNorm Bν (fun ξ η ↦ β₁ ξ η - β₂ ξ η) ∧
      0 ≤ rectSupNorm Bν (fun ξ η ↦ dnu Bν β₁ ξ η - dnu Bν β₂ ξ η) ∧
      0 ≤ rectSupNorm Bν (fun ξ η ↦ dx β₁ ξ η - dx β₂ ξ η) ∧
      0 ≤ rectSupNorm Bν (fun ξ η ↦ dxnu Bν β₁ ξ η - dxnu Bν β₂ ξ η) ∧
      gainHNorm Bν (fun ξ η ↦ β₁ ξ η - β₂ ξ η) =
        rectSupNorm Bν (fun ξ η ↦ β₁ ξ η - β₂ ξ η) +
        rectSupNorm Bν (fun ξ η ↦ dnu Bν β₁ ξ η - dnu Bν β₂ ξ η) +
        rectSupNorm Bν (fun ξ η ↦ dx β₁ ξ η - dx β₂ ξ η) +
        rectSupNorm Bν (fun ξ η ↦ dxnu Bν β₁ ξ η - dxnu Bν β₂ ξ η) := by
  have hb0 := hbd₁.2 0 ⟨le_rfl, zero_le_one⟩ 0 ⟨by linarith, hBν.le⟩
  exact ⟨(abs_nonneg _).trans hb0.1, (abs_nonneg _).trans hb0.2.1,
    (abs_nonneg _).trans hb0.2.2.1, (abs_nonneg _).trans hb0.2.2.2,
    rectSupNorm_nonneg hBν.le (continuousOn_uncurry_sub hbd₁.1.1 hbd₂.1.1),
    rectSupNorm_nonneg hBν.le (continuousOn_uncurry_sub hbd₁.1.2.2.1 hbd₂.1.2.2.1),
    rectSupNorm_nonneg hBν.le (continuousOn_uncurry_sub hbd₁.1.2.1 hbd₂.1.2.1),
    rectSupNorm_nonneg hBν.le (continuousOn_uncurry_sub hbd₁.1.2.2.2.1 hbd₂.1.2.2.2.1),
    gainHNorm_sub_eq hbd₁.1 hbd₂.1⟩

/-- Lipschitz continuity `\eqref{eq:K_Lipschitz}` of `β ↦ backsteppingKernel β` on
`C^0([0, 1] × [-Bν, Bν])`. -/
lemma backsteppingKernel_lipschitz {Bν Bβ : ℝ} (hBν : 0 ≤ Bν) {β₁ β₂ : ℝ → ℝ → ℝ}
    (hβ₁ : ContinuousOn (Function.uncurry β₁) (domainRect Bν))
    (hβ₂ : ContinuousOn (Function.uncurry β₂) (domainRect Bν))
    (hbd₁ : ∀ x ∈ Icc (0 : ℝ) 1, ∀ ν ∈ Icc (-Bν) Bν, |β₁ x ν| ≤ Bβ)
    (hbd₂ : ∀ x ∈ Icc (0 : ℝ) 1, ∀ ν ∈ Icc (-Bν) Bν, |β₂ x ν| ≤ Bβ)
    {x ν : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (hν : ν ∈ Icc (-Bν) Bν) :
    |backsteppingKernel β₁ x ν - backsteppingKernel β₂ x ν| ≤
      kernelLipschitzConst Bβ * rectSupNorm Bν (fun ξ η ↦ β₁ ξ η - β₂ ξ η) := by
  let D₀ := rectSupNorm Bν (fun ξ η ↦ β₁ ξ η - β₂ ξ η)
  have hBβ : 0 ≤ Bβ := (abs_nonneg (β₁ 0 ν)).trans (hbd₁ 0 ⟨le_rfl, zero_le_one⟩ ν hν)
  have hD₀ : 0 ≤ D₀ := rectSupNorm_nonneg hBν (continuousOn_uncurry_sub hβ₁ hβ₂)
  have hdiff : ∀ ξ ∈ Icc (0 : ℝ) 1, |β₁ ξ ν - β₂ ξ ν| ≤ D₀ :=
    fun ξ hξ ↦ abs_le_rectSupNorm (continuousOn_uncurry_sub hβ₁ hβ₂) hξ hν
  have hk₂ := backsteppingKernel_uniform_bound hβ₂ hbd₂ hBβ hν
  have hE : ∀ s ∈ Icc (0 : ℝ) x, |(-β₁ s ν - -β₂ s ν) +
      ∫ y in (0 : ℝ)..s, (β₁ (s - y) ν - β₂ (s - y) ν) * backsteppingKernel β₂ y ν| ≤
      D₀ * (1 + Bβ * Real.exp Bβ) := fun s hs ↦ by
    have h1 : |-β₁ s ν - -β₂ s ν| ≤ D₀ := by
      rw [neg_sub_neg, abs_sub_comm]; exact hdiff s ⟨hs.1, hs.2.trans hx.2⟩
    exact ((abs_add_le _ _).trans
      (add_le_add h1 (abs_conv_le_one hdiff hk₂ ⟨hs.1, hs.2.trans hx.2⟩))).trans_eq (by ring)
  have hbd := abs_sub_le_exp_of_volterra_eq (slice_left_continuousOn hβ₁ hν)
    (slice_left_continuousOn hβ₂ hν) (slice_left_continuousOn hβ₁ hν).neg
    (slice_left_continuousOn hβ₂ hν).neg (backsteppingKernel_isVolterraSolution hβ₁ hν).1
    (backsteppingKernel_isVolterraSolution hβ₂ hν).1
    (fun ξ hξ ↦ backsteppingKernel_eq hβ₁ hξ hν) (fun ξ hξ ↦ backsteppingKernel_eq hβ₂ hξ hν)
    (fun ξ hξ ↦ hbd₁ ξ hξ ν hν) hx hE
  calc |backsteppingKernel β₁ x ν - backsteppingKernel β₂ x ν|
      ≤ D₀ * (1 + Bβ * Real.exp Bβ) * Real.exp (Bβ * x) := hbd
    _ ≤ D₀ * (1 + Bβ * Real.exp Bβ) * Real.exp Bβ :=
        mul_le_mul_of_nonneg_left (exp_mul_le_exp hBβ hx) (mul_nonneg hD₀ (by positivity))
    _ = kernelLipschitzConst Bβ * D₀ := by rw [kernelLipschitzConst_def]; ring

/-- Lipschitz continuity `\eqref{eq:delta_k_nu_bound}` of `β ↦ dnu Bν (backsteppingKernel β)`
using only `β₁ - β₂` and `∂_ν β₁ - ∂_ν β₂` (`Bν > 0`). -/
lemma dnu_backsteppingKernel_lipschitz {Bν Bβ Bβν : ℝ} (hBν : 0 < Bν) {β₁ β₂ : ℝ → ℝ → ℝ}
    (hβ₁ : ContinuousOn (Function.uncurry β₁) (domainRect Bν))
    (hβ₂ : ContinuousOn (Function.uncurry β₂) (domainRect Bν))
    (hβν₁ : ContinuousOn (Function.uncurry (dnu Bν β₁)) (domainRect Bν))
    (hβν₂ : ContinuousOn (Function.uncurry (dnu Bν β₂)) (domainRect Bν))
    (hd₁ : ∀ x ∈ Icc (0 : ℝ) 1, ∀ ν ∈ Icc (-Bν) Bν,
      HasDerivWithinAt (fun η ↦ β₁ x η) (dnu Bν β₁ x ν) (Icc (-Bν) Bν) ν)
    (hd₂ : ∀ x ∈ Icc (0 : ℝ) 1, ∀ ν ∈ Icc (-Bν) Bν,
      HasDerivWithinAt (fun η ↦ β₂ x η) (dnu Bν β₂ x ν) (Icc (-Bν) Bν) ν)
    (hbd₁ : ∀ x ∈ Icc (0 : ℝ) 1, ∀ ν ∈ Icc (-Bν) Bν, |β₁ x ν| ≤ Bβ ∧ |dnu Bν β₁ x ν| ≤ Bβν)
    (hbd₂ : ∀ x ∈ Icc (0 : ℝ) 1, ∀ ν ∈ Icc (-Bν) Bν, |β₂ x ν| ≤ Bβ ∧ |dnu Bν β₂ x ν| ≤ Bβν)
    {x ν : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (hν : ν ∈ Icc (-Bν) Bν) :
    |dnu Bν (backsteppingKernel β₁) x ν - dnu Bν (backsteppingKernel β₂) x ν| ≤
      kernelDnuLipschitzConst Bβ Bβν *
        (rectSupNorm Bν (fun ξ η ↦ β₁ ξ η - β₂ ξ η) +
          rectSupNorm Bν (fun ξ η ↦ dnu Bν β₁ ξ η - dnu Bν β₂ ξ η)) := by
  let D₀ := rectSupNorm Bν (fun ξ η ↦ β₁ ξ η - β₂ ξ η)
  let D₁ := rectSupNorm Bν (fun ξ η ↦ dnu Bν β₁ ξ η - dnu Bν β₂ ξ η)
  let α := max Bβ Bβν
  have hBβ : 0 ≤ Bβ := (abs_nonneg (β₁ 0 ν)).trans (hbd₁ 0 ⟨le_rfl, zero_le_one⟩ ν hν).1
  have hBβν : 0 ≤ Bβν := (abs_nonneg (dnu Bν β₁ 0 ν)).trans (hbd₁ 0 ⟨le_rfl, zero_le_one⟩ ν hν).2
  have hα : 0 ≤ α := hBβ.trans (le_max_left _ _)
  have hD₀ : 0 ≤ D₀ := rectSupNorm_nonneg hBν.le (continuousOn_uncurry_sub hβ₁ hβ₂)
  have hD₁ : 0 ≤ D₁ := rectSupNorm_nonneg hBν.le (continuousOn_uncurry_sub hβν₁ hβν₂)
  have hC₀ : 0 < kernelLipschitzConst Bβ := kernelLipschitzConst_pos hBβ
  have hk₂_bd := backsteppingKernel_uniform_bound hβ₂ (fun ξ hξ η hη ↦ (hbd₂ ξ hξ η hη).1) hBβ hν
  have hkd_bd : ∀ y ∈ Icc (0 : ℝ) 1,
      |backsteppingKernel β₁ y ν - backsteppingKernel β₂ y ν| ≤ kernelLipschitzConst Bβ * D₀ :=
    fun y hy ↦ backsteppingKernel_lipschitz hBν.le hβ₁ hβ₂
      (fun ξ hξ η hη ↦ (hbd₁ ξ hξ η hη).1) (fun ξ hξ η hη ↦ (hbd₂ ξ hξ η hη).1) hy hν
  have hkν₂_bd := backsteppingKernel_dnu_uniform_bound hBν hβ₂ hβν₂ hd₂
    (fun ξ hξ η hη ↦ (hbd₂ ξ hξ η hη).1) (fun ξ hξ η hη ↦ (hbd₂ ξ hξ η hη).2) hBβ hν
  let C : ℝ := 1 + Bβ * Real.exp Bβ + Bβν * kernelLipschitzConst Bβ + α * Real.exp α * (1 + α)
  have hC0 : 0 ≤ C := by dsimp [C]; positivity
  have hE : ∀ s ∈ Icc (0 : ℝ) x,
      |((-(dnu Bν β₁ s ν) + ∫ y in (0 : ℝ)..s, dnu Bν β₁ (s - y) ν * backsteppingKernel β₁ y ν) -
        (-(dnu Bν β₂ s ν) + ∫ y in (0 : ℝ)..s, dnu Bν β₂ (s - y) ν * backsteppingKernel β₂ y ν)) +
        ∫ y in (0 : ℝ)..s, (β₁ (s - y) ν - β₂ (s - y) ν) * dnu Bν (backsteppingKernel β₂) y ν| ≤
        C * (D₀ + D₁) := fun s hs ↦ by
    have hs01 : s ∈ Icc (0 : ℝ) 1 := ⟨hs.1, hs.2.trans hx.2⟩
    have ha : |-(dnu Bν β₁ s ν) - -(dnu Bν β₂ s ν)| ≤ D₁ := by
      rw [neg_sub_neg, abs_sub_comm]
      exact abs_le_rectSupNorm (continuousOn_uncurry_sub hβν₁ hβν₂) hs01 hν
    have hb := abs_conv_sub_conv_le (slice_left_continuousOn hβν₁ hν)
      (slice_left_continuousOn hβν₂ hν) (backsteppingKernel_isVolterraSolution hβ₁ hν).1
      (backsteppingKernel_isVolterraSolution hβ₂ hν).1 (fun ξ hξ ↦ (hbd₁ ξ hξ ν hν).2)
      (fun ξ hξ ↦ abs_le_rectSupNorm (continuousOn_uncurry_sub hβν₁ hβν₂) hξ hν)
      hk₂_bd hkd_bd hs01
    have hc := abs_conv_le_one
      (fun ξ hξ ↦ abs_le_rectSupNorm (continuousOn_uncurry_sub hβ₁ hβ₂) hξ hν)
      hkν₂_bd hs01
    rw [show (-(dnu Bν β₁ s ν) +
          ∫ y in (0 : ℝ)..s, dnu Bν β₁ (s - y) ν * backsteppingKernel β₁ y ν) -
        (-(dnu Bν β₂ s ν) +
          ∫ y in (0 : ℝ)..s, dnu Bν β₂ (s - y) ν * backsteppingKernel β₂ y ν) =
        (-(dnu Bν β₁ s ν) - -(dnu Bν β₂ s ν)) +
        ((∫ y in (0 : ℝ)..s, dnu Bν β₁ (s - y) ν * backsteppingKernel β₁ y ν) -
          ∫ y in (0 : ℝ)..s, dnu Bν β₂ (s - y) ν * backsteppingKernel β₂ y ν) by ring]
    have hsum : D₁ + (Bβν * (kernelLipschitzConst Bβ * D₀) + D₁ * (Bβ * Real.exp Bβ)) +
        D₀ * (α * Real.exp α * (1 + α)) ≤ C * (D₀ + D₁) := by
      have hp1 : 0 ≤ Bβν * kernelLipschitzConst Bβ := by positivity
      have hp2 : 0 ≤ Bβ * Real.exp Bβ := by positivity
      have hp3 : 0 ≤ α * Real.exp α * (1 + α) := by positivity
      dsimp [C]; nlinarith
    exact ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ha hb))
      hc)).trans hsum
  have hbd := abs_sub_le_exp_of_volterra_eq (slice_left_continuousOn hβ₁ hν)
    (slice_left_continuousOn hβ₂ hν)
    ((slice_left_continuousOn hβν₁ hν).neg.add (continuousOn_conv_Icc
      (slice_left_continuousOn hβν₁ hν) (backsteppingKernel_isVolterraSolution hβ₁ hν).1))
    ((slice_left_continuousOn hβν₂ hν).neg.add (continuousOn_conv_Icc
      (slice_left_continuousOn hβν₂ hν) (backsteppingKernel_isVolterraSolution hβ₂ hν).1))
    (slice_left_continuousOn (backsteppingKernel_dnu_continuousOn hBν hβ₁ hβν₁ hd₁) hν)
    (slice_left_continuousOn (backsteppingKernel_dnu_continuousOn hBν hβ₂ hβν₂ hd₂) hν)
    (fun ξ hξ ↦ backsteppingKernel_dnu_formula hBν hβ₁ hβν₁ hd₁ hξ hν)
    (fun ξ hξ ↦ backsteppingKernel_dnu_formula hBν hβ₂ hβν₂ hd₂ hξ hν)
    (fun ξ hξ ↦ (hbd₁ ξ hξ ν hν).1) hx hE
  calc |dnu Bν (backsteppingKernel β₁) x ν - dnu Bν (backsteppingKernel β₂) x ν|
      ≤ C * (D₀ + D₁) * Real.exp (Bβ * x) := hbd
    _ ≤ C * (D₀ + D₁) * Real.exp Bβ :=
        mul_le_mul_of_nonneg_left (exp_mul_le_exp hBβ hx) (mul_nonneg hC0 (add_nonneg hD₀ hD₁))
    _ = kernelDnuLipschitzConst Bβ Bβν * (D₀ + D₁) := by
        rw [kernelDnuLipschitzConst_def]; dsimp [C, α]; ring

/-- Lipschitz continuity of `β ↦ dx (backsteppingKernel β)` with respect to `gainHNorm` on `H`
(`Bν > 0`). -/
lemma dx_backsteppingKernel_lipschitz {Bν Bβ Bβν Bβx Bβxν : ℝ} (hBν : 0 < Bν)
    {β₁ β₂ : ℝ → ℝ → ℝ} (hbd₁ : HasRectC11Bounds Bν Bβ Bβν Bβx Bβxν β₁)
    (hbd₂ : HasRectC11Bounds Bν Bβ Bβν Bβx Bβxν β₂) {x ν : ℝ}
    (hx : x ∈ Icc (0 : ℝ) 1) (hν : ν ∈ Icc (-Bν) Bν) :
    |dx (backsteppingKernel β₁) x ν - dx (backsteppingKernel β₂) x ν| ≤
      kernelDxLipschitzConst Bβ Bβx * gainHNorm Bν (fun ξ η ↦ β₁ ξ η - β₂ ξ η) := by
  obtain ⟨hBβ, _, hBβx, _, hD₀, hD₁, hDx, hDxν, hH_eq⟩ := gainHNorm_sub_bounds hBν hbd₁ hbd₂
  rcases hbd₁ with ⟨⟨hβ₁, hdx₁, _, _, hx₁, _, _⟩, hb₁⟩
  rcases hbd₂ with ⟨⟨hβ₂, hdx₂, _, _, hx₂, _, _⟩, hb₂⟩
  let D₀ := rectSupNorm Bν (fun ξ η ↦ β₁ ξ η - β₂ ξ η)
  let Dx := rectSupNorm Bν (fun ξ η ↦ dx β₁ ξ η - dx β₂ ξ η)
  let H := gainHNorm Bν (fun ξ η ↦ β₁ ξ η - β₂ ξ η)
  have hk₂_bd := backsteppingKernel_uniform_bound hβ₂ (fun ξ hξ η hη ↦ (hb₂ ξ hξ η hη).1) hBβ hν
  have hkd_bd : ∀ y ∈ Icc (0 : ℝ) 1,
      |backsteppingKernel β₁ y ν - backsteppingKernel β₂ y ν| ≤ kernelLipschitzConst Bβ * D₀ :=
    fun y hy ↦ backsteppingKernel_lipschitz hBν.le hβ₁ hβ₂
      (fun ξ hξ η hη ↦ (hb₁ ξ hξ η hη).1) (fun ξ hξ η hη ↦ (hb₂ ξ hξ η hη).1) hy hν
  have ht1 : |-(dx β₁ x ν) - -(dx β₂ x ν)| ≤ Dx := by
    rw [neg_sub_neg, abs_sub_comm]
    exact abs_le_rectSupNorm (continuousOn_uncurry_sub hdx₁ hdx₂) hx hν
  have ht2 := abs_mul_sub_mul_le (hb₁ 0 ⟨le_rfl, zero_le_one⟩ ν hν).1
    (abs_le_rectSupNorm (continuousOn_uncurry_sub hβ₁ hβ₂) ⟨le_rfl, zero_le_one⟩ hν)
    (hk₂_bd x hx) (hkd_bd x hx) hBβ hD₀
  have ht3 := abs_conv_sub_conv_le (slice_left_continuousOn hdx₁ hν)
    (slice_left_continuousOn hdx₂ hν) (backsteppingKernel_isVolterraSolution hβ₁ hν).1
    (backsteppingKernel_isVolterraSolution hβ₂ hν).1 (fun ξ hξ ↦ (hb₁ ξ hξ ν hν).2.2.1)
    (fun ξ hξ ↦ abs_le_rectSupNorm (continuousOn_uncurry_sub hdx₁ hdx₂) hξ hν) hk₂_bd hkd_bd hx
  rw [backsteppingKernel_dx_formula hβ₁ hdx₁ hx₁ hx hν,
    backsteppingKernel_dx_formula hβ₂ hdx₂ hx₂ hx hν,
    show (-(dx β₁ x ν) + β₁ 0 ν * backsteppingKernel β₁ x ν +
        ∫ y in (0 : ℝ)..x, dx β₁ (x - y) ν * backsteppingKernel β₁ y ν) -
      (-(dx β₂ x ν) + β₂ 0 ν * backsteppingKernel β₂ x ν +
        ∫ y in (0 : ℝ)..x, dx β₂ (x - y) ν * backsteppingKernel β₂ y ν) =
      (-(dx β₁ x ν) - -(dx β₂ x ν)) +
      (β₁ 0 ν * backsteppingKernel β₁ x ν - β₂ 0 ν * backsteppingKernel β₂ x ν) +
      ((∫ y in (0 : ℝ)..x, dx β₁ (x - y) ν * backsteppingKernel β₁ y ν) -
        ∫ y in (0 : ℝ)..x, dx β₂ (x - y) ν * backsteppingKernel β₂ y ν) by ring]
  have hsum : Dx + (Bβ * (kernelLipschitzConst Bβ * D₀) + D₀ * (Bβ * Real.exp Bβ)) +
      (Bβx * (kernelLipschitzConst Bβ * D₀) + Dx * (Bβ * Real.exp Bβ)) ≤
      kernelDxLipschitzConst Bβ Bβx * H := by
    have hk_pos := kernelLipschitzConst_pos hBβ
    have hp1 : 0 ≤ (Bβ + Bβx) * kernelLipschitzConst Bβ := by positivity
    have hp2 : 0 ≤ Bβ * Real.exp Bβ := by positivity
    rw [kernelDxLipschitzConst_def]
    nlinarith [show D₀ ≤ H by linarith, show D₀ + Dx ≤ H by linarith]
  exact ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ht1 ht2))
    ht3)).trans hsum

/-- Lipschitz continuity `\eqref{eq:kx_Lipschitz}` of `β ↦ dxnu Bν (backsteppingKernel β)` with
respect to `gainHNorm` on `H` (`Bν > 0`). -/
lemma dxnu_backsteppingKernel_lipschitz {Bν Bβ Bβν Bβx Bβxν : ℝ} (hBν : 0 < Bν)
    {β₁ β₂ : ℝ → ℝ → ℝ} (hbd₁ : HasRectC11Bounds Bν Bβ Bβν Bβx Bβxν β₁)
    (hbd₂ : HasRectC11Bounds Bν Bβ Bβν Bβx Bβxν β₂) {x ν : ℝ}
    (hx : x ∈ Icc (0 : ℝ) 1) (hν : ν ∈ Icc (-Bν) Bν) :
    |dxnu Bν (backsteppingKernel β₁) x ν - dxnu Bν (backsteppingKernel β₂) x ν| ≤
      kernelDxnuLipschitzConst Bβ Bβν Bβx Bβxν * gainHNorm Bν (fun ξ η ↦ β₁ ξ η - β₂ ξ η) := by
  obtain ⟨hBβ, hBβν, hBβx, hBβxν, hD₀, hD₁, hDx, hDxν, hH_eq⟩ := gainHNorm_sub_bounds hBν hbd₁ hbd₂
  have hreg₁ : HasRectC11Regularity Bν β₁ := hbd₁.1
  have hreg₂ : HasRectC11Regularity Bν β₂ := hbd₂.1
  rcases hbd₁ with ⟨⟨hβ₁, hdx₁, hβν₁, hdxν₁, _, hν₁, _⟩, hb₁⟩
  rcases hbd₂ with ⟨⟨hβ₂, hdx₂, hβν₂, hdxν₂, _, hν₂, _⟩, hb₂⟩
  let D₀ := rectSupNorm Bν (fun ξ η ↦ β₁ ξ η - β₂ ξ η)
  let D₁ := rectSupNorm Bν (fun ξ η ↦ dnu Bν β₁ ξ η - dnu Bν β₂ ξ η)
  let Dx := rectSupNorm Bν (fun ξ η ↦ dx β₁ ξ η - dx β₂ ξ η)
  let Dxν := rectSupNorm Bν (fun ξ η ↦ dxnu Bν β₁ ξ η - dxnu Bν β₂ ξ η)
  let H := gainHNorm Bν (fun ξ η ↦ β₁ ξ η - β₂ ξ η)
  let α := max Bβ Bβν
  have hα : 0 ≤ α := hBβ.trans (le_max_left _ _)
  have hk₂_bd := backsteppingKernel_uniform_bound hβ₂ (fun ξ hξ η hη ↦ (hb₂ ξ hξ η hη).1) hBβ hν
  have hkd_bd : ∀ y ∈ Icc (0 : ℝ) 1,
      |backsteppingKernel β₁ y ν - backsteppingKernel β₂ y ν| ≤ kernelLipschitzConst Bβ * D₀ :=
    fun y hy ↦ backsteppingKernel_lipschitz hBν.le hβ₁ hβ₂
      (fun ξ hξ η hη ↦ (hb₁ ξ hξ η hη).1) (fun ξ hξ η hη ↦ (hb₂ ξ hξ η hη).1) hy hν
  have hkν₂_bd := backsteppingKernel_dnu_uniform_bound hBν hβ₂ hβν₂ hν₂
    (fun ξ hξ η hη ↦ (hb₂ ξ hξ η hη).1) (fun ξ hξ η hη ↦ (hb₂ ξ hξ η hη).2.1) hBβ hν
  have hkνd_bd : ∀ y ∈ Icc (0 : ℝ) 1,
      |dnu Bν (backsteppingKernel β₁) y ν - dnu Bν (backsteppingKernel β₂) y ν| ≤
        kernelDnuLipschitzConst Bβ Bβν * (D₀ + D₁) := fun y hy ↦
    dnu_backsteppingKernel_lipschitz hBν hβ₁ hβ₂ hβν₁ hβν₂ hν₁ hν₂
      (fun ξ hξ η hη ↦ ⟨(hb₁ ξ hξ η hη).1, (hb₁ ξ hξ η hη).2.1⟩)
      (fun ξ hξ η hη ↦ ⟨(hb₂ ξ hξ η hη).1, (hb₂ ξ hξ η hη).2.1⟩) hy hν
  have hk₁_c := (backsteppingKernel_isVolterraSolution hβ₁ hν).1
  have hk₂_c := (backsteppingKernel_isVolterraSolution hβ₂ hν).1
  have hkν₁_c := slice_left_continuousOn (backsteppingKernel_dnu_continuousOn hBν hβ₁ hβν₁ hν₁) hν
  have hkν₂_c := slice_left_continuousOn (backsteppingKernel_dnu_continuousOn hBν hβ₂ hβν₂ hν₂) hν
  have ht1 : |-(dxnu Bν β₁ x ν) - -(dxnu Bν β₂ x ν)| ≤ Dxν := by
    rw [neg_sub_neg, abs_sub_comm]
    exact abs_le_rectSupNorm (continuousOn_uncurry_sub hdxν₁ hdxν₂) hx hν
  have ht2 := abs_mul_sub_mul_le (hb₁ 0 ⟨le_rfl, zero_le_one⟩ ν hν).2.1
    (abs_le_rectSupNorm (continuousOn_uncurry_sub hβν₁ hβν₂) ⟨le_rfl, zero_le_one⟩ hν)
    (hk₂_bd x hx) (hkd_bd x hx) hBβν hD₁
  have ht3 := abs_mul_sub_mul_le (hb₁ 0 ⟨le_rfl, zero_le_one⟩ ν hν).1
    (abs_le_rectSupNorm (continuousOn_uncurry_sub hβ₁ hβ₂) ⟨le_rfl, zero_le_one⟩ hν)
    (hkν₂_bd x hx) (hkνd_bd x hx) hBβ hD₀
  have ht4 := abs_conv_sub_conv_le (slice_left_continuousOn hdxν₁ hν)
    (slice_left_continuousOn hdxν₂ hν) hk₁_c hk₂_c (fun ξ hξ ↦ (hb₁ ξ hξ ν hν).2.2.2)
    (fun ξ hξ ↦ abs_le_rectSupNorm (continuousOn_uncurry_sub hdxν₁ hdxν₂) hξ hν) hk₂_bd hkd_bd hx
  have ht5 := abs_conv_sub_conv_le (slice_left_continuousOn hdx₁ hν)
    (slice_left_continuousOn hdx₂ hν) hkν₁_c hkν₂_c (fun ξ hξ ↦ (hb₁ ξ hξ ν hν).2.2.1)
    (fun ξ hξ ↦ abs_le_rectSupNorm (continuousOn_uncurry_sub hdx₁ hdx₂) hξ hν) hkν₂_bd hkνd_bd hx
  rw [backsteppingKernel_dxnu_formula hBν hreg₁ hx hν,
    backsteppingKernel_dxnu_formula hBν hreg₂ hx hν,
    intervalIntegral.integral_add (intervalIntegrable_conv (slice_left_continuousOn hdxν₁ hν)
      hk₁_c hx) (intervalIntegrable_conv (slice_left_continuousOn hdx₁ hν) hkν₁_c hx),
    intervalIntegral.integral_add (intervalIntegrable_conv (slice_left_continuousOn hdxν₂ hν)
      hk₂_c hx) (intervalIntegrable_conv (slice_left_continuousOn hdx₂ hν) hkν₂_c hx),
    show (-(dxnu Bν β₁ x ν) + (dnu Bν β₁ 0 ν * backsteppingKernel β₁ x ν +
          β₁ 0 ν * dnu Bν (backsteppingKernel β₁) x ν) +
        ((∫ y in (0 : ℝ)..x, dxnu Bν β₁ (x - y) ν * backsteppingKernel β₁ y ν) +
          ∫ y in (0 : ℝ)..x, dx β₁ (x - y) ν * dnu Bν (backsteppingKernel β₁) y ν)) -
        (-(dxnu Bν β₂ x ν) + (dnu Bν β₂ 0 ν * backsteppingKernel β₂ x ν +
          β₂ 0 ν * dnu Bν (backsteppingKernel β₂) x ν) +
        ((∫ y in (0 : ℝ)..x, dxnu Bν β₂ (x - y) ν * backsteppingKernel β₂ y ν) +
          ∫ y in (0 : ℝ)..x, dx β₂ (x - y) ν * dnu Bν (backsteppingKernel β₂) y ν)) =
        (-(dxnu Bν β₁ x ν) - -(dxnu Bν β₂ x ν)) +
        ((dnu Bν β₁ 0 ν * backsteppingKernel β₁ x ν - dnu Bν β₂ 0 ν * backsteppingKernel β₂ x ν) +
          (β₁ 0 ν * dnu Bν (backsteppingKernel β₁) x ν -
            β₂ 0 ν * dnu Bν (backsteppingKernel β₂) x ν)) +
        (((∫ y in (0 : ℝ)..x, dxnu Bν β₁ (x - y) ν * backsteppingKernel β₁ y ν) -
            ∫ y in (0 : ℝ)..x, dxnu Bν β₂ (x - y) ν * backsteppingKernel β₂ y ν) +
          ((∫ y in (0 : ℝ)..x, dx β₁ (x - y) ν * dnu Bν (backsteppingKernel β₁) y ν) -
            ∫ y in (0 : ℝ)..x, dx β₂ (x - y) ν * dnu Bν (backsteppingKernel β₂) y ν)) by ring]
  have hsum : Dxν + ((Bβν * (kernelLipschitzConst Bβ * D₀) + D₁ * (Bβ * Real.exp Bβ)) +
        (Bβ * (kernelDnuLipschitzConst Bβ Bβν * (D₀ + D₁)) + D₀ * (α * Real.exp α * (1 + α)))) +
      ((Bβxν * (kernelLipschitzConst Bβ * D₀) + Dxν * (Bβ * Real.exp Bβ)) +
        (Bβx * (kernelDnuLipschitzConst Bβ Bβν * (D₀ + D₁)) +
          Dx * (α * Real.exp α * (1 + α)))) ≤
      kernelDxnuLipschitzConst Bβ Bβν Bβx Bβxν * H := by
    have hk_pos := kernelLipschitzConst_pos hBβ
    have hkν_pos := kernelDnuLipschitzConst_pos hBβ hBβν
    have hp1 : 0 ≤ (Bβν + Bβxν) * kernelLipschitzConst Bβ := by positivity
    have hp2 : 0 ≤ (Bβ + Bβx) * kernelDnuLipschitzConst Bβ Bβν := by positivity
    have hp3 : 0 ≤ Bβ * Real.exp Bβ := by positivity
    have hp4 : 0 ≤ α * Real.exp α * (1 + α) := by positivity
    rw [kernelDxnuLipschitzConst_def]; dsimp only [α]
    nlinarith [show D₀ ≤ H by linarith, show D₀ + D₁ ≤ H by linarith,
      show D₁ + Dxν ≤ 2 * H by linarith, show D₀ + Dx ≤ 2 * H by linarith]
  exact ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ht1
    ((abs_add_le _ _).trans (add_le_add ht2 ht3))))
    ((abs_add_le _ _).trans (add_le_add ht4 ht5)))).trans hsum

/-- Bundled Lipschitz continuity `Lemma \ref{lemma:M_Lipschitzness}` for `\mathcal{M}` on
rectangular $C^{1,1}$-bounded gains (`Bν > 0`). -/
lemma M_lipschitz {Bν Bβ Bβν Bβx Bβxν : ℝ} (hBν : 0 < Bν) {β₁ β₂ : ℝ → ℝ → ℝ}
    (hbd₁ : HasRectC11Bounds Bν Bβ Bβν Bβx Bβxν β₁)
    (hbd₂ : HasRectC11Bounds Bν Bβ Bβν Bβx Bβxν β₂) :
    0 < operatorMLipschitzConst Bβ Bβν Bβx Bβxν ∧
      rectSupNorm Bν (fun x ν ↦ backsteppingKernel β₁ x ν - backsteppingKernel β₂ x ν) ≤
        operatorMLipschitzConst Bβ Bβν Bβx Bβxν * gainHNorm Bν (fun x ν ↦ β₁ x ν - β₂ x ν) ∧
      rectSupNorm Bν (fun x ν ↦
          dnu Bν (backsteppingKernel β₁) x ν - dnu Bν (backsteppingKernel β₂) x ν) ≤
        operatorMLipschitzConst Bβ Bβν Bβx Bβxν * gainHNorm Bν (fun x ν ↦ β₁ x ν - β₂ x ν) ∧
      rectSupNorm Bν (fun x ν ↦
          dx (backsteppingKernel β₁) x ν - dx (backsteppingKernel β₂) x ν) ≤
        operatorMLipschitzConst Bβ Bβν Bβx Bβxν * gainHNorm Bν (fun x ν ↦ β₁ x ν - β₂ x ν) ∧
      rectSupNorm Bν (fun x ν ↦
          dxnu Bν (backsteppingKernel β₁) x ν - dxnu Bν (backsteppingKernel β₂) x ν) ≤
        operatorMLipschitzConst Bβ Bβν Bβx Bβxν * gainHNorm Bν (fun x ν ↦ β₁ x ν - β₂ x ν) := by
  obtain ⟨hBβ, hBβν, _, _, hD₀, hD₁, hDx, hDxν, hH_eq⟩ := gainHNorm_sub_bounds hBν hbd₁ hbd₂
  obtain ⟨⟨hβ₁, _, hβν₁, _, _, hν₁, _⟩, hb₁⟩ := id hbd₁
  obtain ⟨⟨hβ₂, _, hβν₂, _, _, hν₂, _⟩, hb₂⟩ := id hbd₂
  let H := gainHNorm Bν (fun x ν ↦ β₁ x ν - β₂ x ν)
  have hH : 0 ≤ H := by dsimp [H]; linarith
  let L := operatorMLipschitzConst Bβ Bβν Bβx Bβxν
  have hL0 : kernelLipschitzConst Bβ ≤ L := by
    rw [show L = _ from operatorMLipschitzConst_def _ _ _ _]
    exact (le_max_left _ _).trans (le_max_left _ _)
  have hL1 : kernelDnuLipschitzConst Bβ Bβν ≤ L := by
    rw [show L = _ from operatorMLipschitzConst_def _ _ _ _]
    exact (le_max_right _ _).trans (le_max_left _ _)
  have hL2 : kernelDxLipschitzConst Bβ Bβx ≤ L := by
    rw [show L = _ from operatorMLipschitzConst_def _ _ _ _]
    exact (le_max_left _ _).trans (le_max_right _ _)
  have hL3 : kernelDxnuLipschitzConst Bβ Bβν Bβx Bβxν ≤ L := by
    rw [show L = _ from operatorMLipschitzConst_def _ _ _ _]
    exact (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨operatorMLipschitzConst_pos hBβ,
    rectSupNorm_le hBν.le fun x hx ν hν ↦ (backsteppingKernel_lipschitz hBν.le hβ₁ hβ₂
      (fun ξ hξ η hη ↦ (hb₁ ξ hξ η hη).1) (fun ξ hξ η hη ↦ (hb₂ ξ hξ η hη).1) hx hν).trans
      (mul_le_mul hL0 (by linarith) hD₀ ((kernelLipschitzConst_pos hBβ).trans_le hL0).le),
    rectSupNorm_le hBν.le fun x hx ν hν ↦ (dnu_backsteppingKernel_lipschitz hBν hβ₁ hβ₂
      hβν₁ hβν₂ hν₁ hν₂ (fun ξ hξ η hη ↦ ⟨(hb₁ ξ hξ η hη).1, (hb₁ ξ hξ η hη).2.1⟩)
      (fun ξ hξ η hη ↦ ⟨(hb₂ ξ hξ η hη).1, (hb₂ ξ hξ η hη).2.1⟩) hx hν).trans
      (mul_le_mul hL1 (by linarith) (add_nonneg hD₀ hD₁)
        ((kernelDnuLipschitzConst_pos hBβ hBβν).trans_le hL1).le),
    rectSupNorm_le hBν.le fun x hx ν hν ↦
      (dx_backsteppingKernel_lipschitz hBν hbd₁ hbd₂ hx hν).trans
        (mul_le_mul_of_nonneg_right hL2 hH),
    rectSupNorm_le hBν.le fun x hx ν hν ↦
      (dxnu_backsteppingKernel_lipschitz hBν hbd₁ hbd₂ hx hν).trans
        (mul_le_mul_of_nonneg_right hL3 hH)⟩

end OperatorMLipschitz

end Papers.arxiv_2401_02511
