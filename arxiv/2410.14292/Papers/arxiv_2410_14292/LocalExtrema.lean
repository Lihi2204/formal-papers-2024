module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rémi Abgrall, Miaosen Jiao, Yongle Liu,
   Kailiang Wu, "Bound-preserving Point-Average-Moment PolynomiAl-interpreted (PAMPA) scheme:
   One-dimensional case", arXiv:2410.14292 (v4), https://arxiv.org/abs/2410.14292. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_14292.ScalarScheme
public import PaperLib.NumericalAnalysis.TimeIntegration.RungeKutta

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Local Maximum Principle, Smooth Extrema Relaxation, and SSP-RK3 Scalar BP-PAMPA

Formalization of the local maximum principle, parabolic smooth-extrema relaxation detector,
coupled forward-Euler scalar BP-PAMPA evolution, MOOD-type relaxed global maximum principle, and
three-stage Gottlieb–Shu–Osher SSP-RK3 time integration of `arXiv:2410.14292v4` in Lean with
standard axioms:

1. **Local maximum principle**: cell-local bounds `localCellMin`, `localCellMax`, blending factor
   `localAvgBlendSeq`, `[0, 1]` membership, optimality equivalence, local bound preservation
   `blendedAvgStep_mem_localCellIcc`, and monotonicity `localAvgBlendSeq_le_globalAvgBlendSeq`.
2. **Smooth extrema relaxation detector**: derivative evaluations `pampaDerivMid`, `pampaDerivLeft`,
   `pampaDerivRight`, `neighborDerivMin`, `neighborDerivMax`, factors `smoothDetectFactor`,
   `smoothDetectLeft`, `smoothDetectRight`, `IsSmoothCellProfile`, geometric characterization
   `isSmoothCellProfile_iff_deriv_mem_Icc`, quadratic preservation
   `isSmoothCellProfile_of_quadratic`, and spike rejection `not_isSmoothCellProfile_spike`.
3. **Coupled forward-Euler BP-PAMPA algorithm**: active bounds `alg1CellMin`, `alg1CellMax`,
   limiters `alg1BlendSeq`, `alg1InterfaceBlendSeq`, coupled update `alg1Step`, and joint global
   BP, non-smooth LMP, smooth relaxation, and conservation (`alg1Step_guarantees`).
4. **Relaxed global maximum principle**: tolerance `relaxedGmpMargin`, bounds `relaxedGmpMin`,
   `relaxedGmpMax`, Jiang–Shu and Burgers benchmark intervals, and an explicit smooth quadratic
   extremum benchmark contrasting strict vs. relaxed GMP (`remark_strict_vs_relaxed_gmp`).
5. **SSP-RK3 multi-stage coupled bound preservation**: semi-discrete operator `scalarPampaRhs` and
   three-stage `shuOsherStages` invariance of `[uMin, uMax]` bounds and periodic discrete mass
   (`shuOsherRK3_scalarPampa_mem_Icc`, `shuOsherRK3_scalarPampa_conserved`), instantiated on the
   non-convex Buckley–Leverett benchmark (`buckleyLeverett_sspRK3_benchmark`).

## Main declarations

- Local maximum principle: `localCellMin`, `localCellMax`, `uAvg_mem_localCellIcc`,
  `riemannIntermState_left_mem_localCellIcc`, `riemannIntermState_right_mem_localCellIcc`,
  `riemannIntermState_mem_pred_localCellIcc`, `localCellIcc_subset_neighborIcc`,
  `localCellIcc_subset_globalIcc`, `localAvgBlendSeq`, `localAvgBlendSeq_mem_Icc`,
  `perturbed_mem_localCellIcc_iff_le_localAvgBlendSeq`, `blendedAvgStep_mem_localCellIcc`,
  `localAvgBlendSeq_le_globalAvgBlendSeq`.
- Smooth extrema detector: `pampaDerivMid`, `pampaDerivLeft`, `pampaDerivRight`,
  `neighborDerivMin`, `neighborDerivMax`, `smoothDetectFactor`, `smoothDetectLeft`,
  `smoothDetectRight`, `IsSmoothCellProfile`, `smoothDetectFactor_eq_one_iff`,
  `isSmoothCellProfile_iff_deriv_mem_Icc`, `isSmoothCellProfile_of_quadratic`,
  `not_isSmoothCellProfile_spike`.
- Coupled evolution: `alg1CellMin`, `alg1CellMax`, `alg1BlendSeq`, `alg1InterfaceBlendSeq`,
  `alg1AvgStep`, `alg1PtStep`, `alg1Step`, `alg1AvgStep_mem_alg1CellIcc`, `alg1Step_guarantees`.
- Relaxed global bounds: `relaxedGmpMargin`, `relaxedGmpMin`, `relaxedGmpMax`,
  `relaxedGmp_jiangShu`, `relaxedGmp_burgers`, `globalAvgBlendCoeff_relaxedGmp_eq_one`,
  `remark_strict_vs_relaxed_gmp`.
- SSP-RK3 coupled integration: `scalarPampaRhs`, `forwardEulerStep_scalarPampaRhs_eq_alg1Step`,
  `shuOsherRK3_scalarPampa_mem_Icc`, `shuOsherRK3_scalarPampa_conserved`,
  `buckleyLeverett_sspRK3_benchmark`.

## Source correspondence

- Section 2 (`\label{sec2}`, line 145) & Section 4 (`\label{sec4}`, line 599): SSP-RK3 time
  stepping via convex combinations of forward-Euler steps (`scalarPampaRhs`,
  `shuOsherRK3_scalarPampa_mem_Icc`, `shuOsherRK3_scalarPampa_conserved`).
- Subsection 3.3 (`\label{subsec33}`, Eqs. `(3.16)`–`(3.18)`, lines 431–500): local maximum
  principle (`localCellMin`, `localCellMax`, `localAvgBlendSeq`,
  `blendedAvgStep_mem_localCellIcc`) and smooth extrema detector (`IsSmoothCellProfile`,
  `isSmoothCellProfile_iff_deriv_mem_Icc`, `isSmoothCellProfile_of_quadratic`).
- Algorithm 1 (`\label{alg1}`, lines 504–528): coupled forward-Euler BP-PAMPA evolution
  (`alg1CellMin`, `alg1CellMax`, `alg1BlendSeq`, `alg1InterfaceBlendSeq`, `alg1Step`,
  `alg1Step_guarantees`).
- Subsection 4.1 (`\label{subsec41}`, lines 610–664, 676, 704, Remark 4.1): relaxed global bounds
  (`relaxedGmpMargin`, `relaxedGmpMin`, `relaxedGmpMax`, `remark_strict_vs_relaxed_gmp`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2410_14292

/-! ### Local Maximum Principle for Cell Averages -/

private noncomputable def twoSidedAvgBlendCoeff (mL ML mR MR α uStar dF : ℝ) : ℝ :=
  if 0 < dF then min 1 ((α / |dF|) * min (MR - uStar) (uStar - mL))
  else if dF < 0 then min 1 ((α / |dF|) * min (uStar - mR) (ML - uStar))
  else 1
private theorem twoSidedAvgBlendCoeff_mem_Icc {mL ML mR MR α uStar dF : ℝ} (hα : 0 ≤ α)
    (hL : uStar ∈ Set.Icc mL ML) (hR : uStar ∈ Set.Icc mR MR) :
    twoSidedAvgBlendCoeff mL ML mR MR α uStar dF ∈ Set.Icc 0 1 := by
  unfold twoSidedAvgBlendCoeff; split_ifs
  · exact ⟨le_min zero_le_one (mul_nonneg (div_nonneg hα (abs_nonneg dF))
      (le_min (sub_nonneg.mpr hR.2) (sub_nonneg.mpr hL.1))), min_le_left _ _⟩
  · exact ⟨le_min zero_le_one (mul_nonneg (div_nonneg hα (abs_nonneg dF))
      (le_min (sub_nonneg.mpr hR.1) (sub_nonneg.mpr hL.2))), min_le_left _ _⟩
  · exact ⟨zero_le_one, le_rfl⟩
private theorem perturbed_mem_Icc_iff_of_pos {mL ML mR MR α uStar dF η : ℝ}
    (hα : 0 < α) (hdF : 0 < dF) (hL : uStar ∈ Set.Icc mL ML) (hR : uStar ∈ Set.Icc mR MR)
    (hη : η ∈ Set.Icc 0 1) :
    (uStar + η * (dF / α) ∈ Set.Icc mR MR ∧ uStar - η * (dF / α) ∈ Set.Icc mL ML) ↔
      η ≤ min 1 ((α / |dF|) * min (MR - uStar) (uStar - mL)) := by
  have hnonneg : 0 ≤ η * (dF / α) := mul_nonneg hη.1 (div_nonneg hdF.le hα.le)
  rw [abs_of_pos hdF]; constructor
  · rintro ⟨⟨_, hMR⟩, ⟨hmL, _⟩⟩; refine le_min hη.2 ?_
    have hm : η * (dF / α) ≤ min (MR - uStar) (uStar - mL) := le_min (by linarith) (by linarith)
    rw [← mul_div_assoc, div_le_iff₀ hα] at hm
    calc η = (η * dF) / dF := by field_simp
      _ ≤ (min (MR - uStar) (uStar - mL) * α) / dF := div_le_div_of_nonneg_right hm hdF.le
      _ = (α / dF) * min (MR - uStar) (uStar - mL) := by ring
  · intro hle
    have hm := mul_le_mul_of_nonneg_right (le_trans hle (min_le_right _ _)) hdF.le
    have hsimp : (α / dF) * min (MR - uStar) (uStar - mL) * dF =
        min (MR - uStar) (uStar - mL) * α := by field_simp
    rw [hsimp] at hm
    have hb : η * (dF / α) ≤ min (MR - uStar) (uStar - mL) := by
      rw [← mul_div_assoc, div_le_iff₀ hα]; exact hm
    have h1 := le_trans hb (min_le_left _ _); have h2 := le_trans hb (min_le_right _ _)
    exact ⟨⟨by linarith [hR.1], by linarith⟩, ⟨by linarith, by linarith [hL.2]⟩⟩
private theorem perturbed_mem_Icc_iff_le_twoSidedAvgBlendCoeff {mL ML mR MR α uStar dF η : ℝ}
    (hα : 0 < α) (hL : uStar ∈ Set.Icc mL ML) (hR : uStar ∈ Set.Icc mR MR)
    (hη : η ∈ Set.Icc 0 1) :
    (uStar + η * (dF / α) ∈ Set.Icc mR MR ∧ uStar - η * (dF / α) ∈ Set.Icc mL ML) ↔
      η ≤ twoSidedAvgBlendCoeff mL ML mR MR α uStar dF := by
  unfold twoSidedAvgBlendCoeff; split_ifs with hpos hneg
  · exact perturbed_mem_Icc_iff_of_pos hα hpos hL hR hη
  · have heq := perturbed_mem_Icc_iff_of_pos hα (neg_pos.mpr hneg) hR hL hη
    have hp : uStar + η * (-dF / α) = uStar - η * (dF / α) := by ring
    have hm : uStar - η * (-dF / α) = uStar + η * (dF / α) := by ring
    rw [hp, hm, abs_neg, min_comm (ML - uStar) (uStar - mR), and_comm] at heq; exact heq
  · have hdF0 : dF = 0 := le_antisymm (not_lt.mp hpos) (not_lt.mp hneg)
    subst hdF0; simp [hL, hR, hη.2]
private theorem twoSidedAvgBlendCoeff_mono_bounds {mL ML mR MR mL' ML' mR' MR' α uStar dF : ℝ}
    (hα : 0 ≤ α) (hmL : mL' ≤ mL) (hML : ML ≤ ML') (hmR : mR' ≤ mR) (hMR : MR ≤ MR') :
    twoSidedAvgBlendCoeff mL ML mR MR α uStar dF ≤
      twoSidedAvgBlendCoeff mL' ML' mR' MR' α uStar dF := by
  unfold twoSidedAvgBlendCoeff; split_ifs
  · exact min_le_min_left 1 (mul_le_mul_of_nonneg_left
      (min_le_min (by linarith) (by linarith)) (div_nonneg hα (abs_nonneg dF)))
  · exact min_le_min_left 1 (mul_le_mul_of_nonneg_left
      (min_le_min (by linarith) (by linarith)) (div_nonneg hα (abs_nonneg dF)))
  · exact le_rfl
private theorem twoSidedAvgBlendCoeff_self (uMin uMax α uStar dF : ℝ) :
    twoSidedAvgBlendCoeff uMin uMax uMin uMax α uStar dF =
      globalAvgBlendCoeff uMin uMax α uStar dF := by
  unfold twoSidedAvgBlendCoeff; rw [globalAvgBlendCoeff_def]
  rcases lt_trichotomy dF 0 with hneg | rfl | hpos
  · simp [hneg, not_lt_of_gt hneg, ne_of_lt hneg, min_comm]
  · simp
  · simp [hpos, ne_of_gt hpos]
private theorem convex3_mem_Icc {uMin uMax c₀ c₁ c₂ x₀ x₁ x₂ : ℝ}
    (hc₀ : 0 ≤ c₀) (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂) (hsum : c₀ + c₁ + c₂ = 1)
    (hx₀ : x₀ ∈ Set.Icc uMin uMax) (hx₁ : x₁ ∈ Set.Icc uMin uMax)
    (hx₂ : x₂ ∈ Set.Icc uMin uMax) :
    c₀ * x₀ + c₁ * x₁ + c₂ * x₂ ∈ Set.Icc uMin uMax := by
  have hl₀ := mul_nonneg hc₀ (sub_nonneg.mpr hx₀.1)
  have hl₁ := mul_nonneg hc₁ (sub_nonneg.mpr hx₁.1)
  have hl₂ := mul_nonneg hc₂ (sub_nonneg.mpr hx₂.1)
  have hu₀ := mul_nonneg hc₀ (sub_nonneg.mpr hx₀.2)
  have hu₁ := mul_nonneg hc₁ (sub_nonneg.mpr hx₁.2)
  have hu₂ := mul_nonneg hc₂ (sub_nonneg.mpr hx₂.2)
  have hid1 : c₀ * x₀ + c₁ * x₁ + c₂ * x₂ - uMin =
      c₀ * (x₀ - uMin) + c₁ * (x₁ - uMin) + c₂ * (x₂ - uMin) + (c₀ + c₁ + c₂ - 1) * uMin := by ring
  have hid2 : uMax - (c₀ * x₀ + c₁ * x₁ + c₂ * x₂) =
      c₀ * (uMax - x₀) + c₁ * (uMax - x₁) + c₂ * (uMax - x₂) + (1 - (c₀ + c₁ + c₂)) * uMax := by
    ring
  rw [hsum] at hid1 hid2; exact ⟨by linarith, by linarith⟩

/-- Cell-local lower bound $u_{j+1/2}^{\min} = \min(\bar{u}_{j+1/2}, u_j^*, u_{j+1}^*)$ for the
local maximum principle on cell $I_{j+1/2}$. -/
noncomputable def localCellMin (f : ℝ → ℝ) (α uAvg : ℤ → ℝ) (j : ℤ) : ℝ :=
  min (uAvg j) (min (riemannIntermState f (α j) (uAvg (j - 1)) (uAvg j))
    (riemannIntermState f (α (j + 1)) (uAvg j) (uAvg (j + 1))))
/-- Cell-local upper bound $u_{j+1/2}^{\max} = \max(\bar{u}_{j+1/2}, u_j^*, u_{j+1}^*)$ for the
local maximum principle on cell $I_{j+1/2}$. -/
noncomputable def localCellMax (f : ℝ → ℝ) (α uAvg : ℤ → ℝ) (j : ℤ) : ℝ :=
  max (uAvg j) (max (riemannIntermState f (α j) (uAvg (j - 1)) (uAvg j))
    (riemannIntermState f (α (j + 1)) (uAvg j) (uAvg (j + 1))))
theorem localCellMin_def (f : ℝ → ℝ) (α uAvg : ℤ → ℝ) (j : ℤ) :
    localCellMin f α uAvg j =
      min (uAvg j) (min (riemannIntermState f (α j) (uAvg (j - 1)) (uAvg j))
        (riemannIntermState f (α (j + 1)) (uAvg j) (uAvg (j + 1)))) := rfl
theorem localCellMax_def (f : ℝ → ℝ) (α uAvg : ℤ → ℝ) (j : ℤ) :
    localCellMax f α uAvg j =
      max (uAvg j) (max (riemannIntermState f (α j) (uAvg (j - 1)) (uAvg j))
        (riemannIntermState f (α (j + 1)) (uAvg j) (uAvg (j + 1)))) := rfl
/-- The cell average `uAvg j` always belongs to
`[localCellMin f α uAvg j, localCellMax f α uAvg j]`. -/
theorem uAvg_mem_localCellIcc (f : ℝ → ℝ) (α uAvg : ℤ → ℝ) (j : ℤ) :
    uAvg j ∈ Set.Icc (localCellMin f α uAvg j) (localCellMax f α uAvg j) := by
  rw [localCellMin_def, localCellMax_def]; exact ⟨min_le_left _ _, le_max_left _ _⟩
/-- Ordering `localCellMin f α uAvg j ≤ localCellMax f α uAvg j` on every cell `j`. -/
theorem localCellMin_le_localCellMax (f : ℝ → ℝ) (α uAvg : ℤ → ℝ) (j : ℤ) :
    localCellMin f α uAvg j ≤ localCellMax f α uAvg j :=
  le_trans (uAvg_mem_localCellIcc f α uAvg j).1 (uAvg_mem_localCellIcc f α uAvg j).2
/-- Left interface Riemann intermediate state $u_j^*$ belongs to
`[localCellMin f α uAvg j, localCellMax f α uAvg j]`. -/
theorem riemannIntermState_left_mem_localCellIcc (f : ℝ → ℝ) (α uAvg : ℤ → ℝ) (j : ℤ) :
    riemannIntermState f (α j) (uAvg (j - 1)) (uAvg j) ∈
      Set.Icc (localCellMin f α uAvg j) (localCellMax f α uAvg j) := by
  rw [localCellMin_def, localCellMax_def]
  exact ⟨le_trans (min_le_right _ _) (min_le_left _ _),
    le_trans (le_max_left _ _) (le_max_right _ _)⟩
/-- Right interface Riemann intermediate state $u_{j+1}^*$ belongs to
`[localCellMin f α uAvg j, localCellMax f α uAvg j]`. -/
theorem riemannIntermState_right_mem_localCellIcc (f : ℝ → ℝ) (α uAvg : ℤ → ℝ) (j : ℤ) :
    riemannIntermState f (α (j + 1)) (uAvg j) (uAvg (j + 1)) ∈
      Set.Icc (localCellMin f α uAvg j) (localCellMax f α uAvg j) := by
  rw [localCellMin_def, localCellMax_def]
  exact ⟨le_trans (min_le_right _ _) (min_le_right _ _),
    le_trans (le_max_right _ _) (le_max_right _ _)⟩
/-- Interface Riemann intermediate state $u_j^*$ also belongs to the left-adjacent cell interval
`[localCellMin f α uAvg (j - 1), localCellMax f α uAvg (j - 1)]`. -/
theorem riemannIntermState_mem_pred_localCellIcc (f : ℝ → ℝ) (α uAvg : ℤ → ℝ) (j : ℤ) :
    riemannIntermState f (α j) (uAvg (j - 1)) (uAvg j) ∈
      Set.Icc (localCellMin f α uAvg (j - 1)) (localCellMax f α uAvg (j - 1)) := by
  have h := riemannIntermState_right_mem_localCellIcc f α uAvg (j - 1)
  rwa [sub_add_cancel] at h
/-- Under positive wave speeds and secant bounds at interfaces `j` and `j + 1`, the local bound
interval is contained in the three-cell stencil extrema interval. -/
theorem localCellIcc_subset_neighborIcc {f : ℝ → ℝ} {α uAvg : ℤ → ℝ} {j : ℤ}
    (hαL : 0 < α j) (hαR : 0 < α (j + 1))
    (hsecL : |f (uAvg j) - f (uAvg (j - 1))| ≤ α j * |uAvg j - uAvg (j - 1)|)
    (hsecR : |f (uAvg (j + 1)) - f (uAvg j)| ≤ α (j + 1) * |uAvg (j + 1) - uAvg j|) :
    Set.Icc (localCellMin f α uAvg j) (localCellMax f α uAvg j) ⊆
      Set.Icc (min (uAvg (j - 1)) (min (uAvg j) (uAvg (j + 1))))
        (max (uAvg (j - 1)) (max (uAvg j) (uAvg (j + 1)))) := by
  obtain ⟨hL1, hL2⟩ := riemannIntermState_mem_Icc hαL hsecL
  obtain ⟨hR1, hR2⟩ := riemannIntermState_mem_Icc hαR hsecR
  have hmin : min (uAvg (j - 1)) (min (uAvg j) (uAvg (j + 1))) ≤ localCellMin f α uAvg j := by
    rw [localCellMin_def]
    exact le_min (le_trans (min_le_right _ _) (min_le_left _ _))
      (le_min (le_trans (min_le_min_left _ (min_le_left _ _)) hL1)
        (le_trans (min_le_right _ _) hR1))
  have hmax : localCellMax f α uAvg j ≤ max (uAvg (j - 1)) (max (uAvg j) (uAvg (j + 1))) := by
    rw [localCellMax_def]
    exact max_le (le_trans (le_max_left _ _) (le_max_right _ _))
      (max_le (le_trans hL2 (max_le_max_left _ (le_max_left _ _)))
        (le_trans hR2 (le_max_right _ _)))
  exact fun _x hx ↦ ⟨le_trans hmin hx.1, le_trans hx.2 hmax⟩
/-- Under positive wave speeds, secant bounds, and stencil membership in `[uMin, uMax]`, the local
cell bound interval is contained in `[uMin, uMax]`. -/
theorem localCellIcc_subset_globalIcc {f : ℝ → ℝ} {uMin uMax : ℝ} {α uAvg : ℤ → ℝ} {j : ℤ}
    (huL : uAvg (j - 1) ∈ Set.Icc uMin uMax) (huM : uAvg j ∈ Set.Icc uMin uMax)
    (huR : uAvg (j + 1) ∈ Set.Icc uMin uMax) (hαL : 0 < α j) (hαR : 0 < α (j + 1))
    (hsecL : |f (uAvg j) - f (uAvg (j - 1))| ≤ α j * |uAvg j - uAvg (j - 1)|)
    (hsecR : |f (uAvg (j + 1)) - f (uAvg j)| ≤ α (j + 1) * |uAvg (j + 1) - uAvg j|) :
    Set.Icc (localCellMin f α uAvg j) (localCellMax f α uAvg j) ⊆ Set.Icc uMin uMax := by
  intro x hx
  have hnb := localCellIcc_subset_neighborIcc hαL hαR hsecL hsecR hx
  exact ⟨le_trans (le_min huL.1 (le_min huM.1 huR.1)) hnb.1,
    le_trans hnb.2 (max_le huL.2 (max_le huM.2 huR.2))⟩
/-- Optimal interface flux blending sequence $\eta_j$ enforcing the local maximum principle on both
adjacent cells $I_{j-1/2}$ and $I_{j+1/2}$ (returning `1` when `fluxDiff f α uAvg uPt j = 0`). -/
noncomputable def localAvgBlendSeq (f : ℝ → ℝ) (α uAvg uPt : ℤ → ℝ) (j : ℤ) : ℝ :=
  if 0 < fluxDiff f α uAvg uPt j then
    min 1 ((α j / |fluxDiff f α uAvg uPt j|) *
      min (localCellMax f α uAvg j - riemannIntermState f (α j) (uAvg (j - 1)) (uAvg j))
        (riemannIntermState f (α j) (uAvg (j - 1)) (uAvg j) - localCellMin f α uAvg (j - 1)))
  else if fluxDiff f α uAvg uPt j < 0 then
    min 1 ((α j / |fluxDiff f α uAvg uPt j|) *
      min (riemannIntermState f (α j) (uAvg (j - 1)) (uAvg j) - localCellMin f α uAvg j)
        (localCellMax f α uAvg (j - 1) - riemannIntermState f (α j) (uAvg (j - 1)) (uAvg j)))
  else 1
theorem localAvgBlendSeq_def (f : ℝ → ℝ) (α uAvg uPt : ℤ → ℝ) (j : ℤ) :
    localAvgBlendSeq f α uAvg uPt j =
      if 0 < fluxDiff f α uAvg uPt j then
        min 1 ((α j / |fluxDiff f α uAvg uPt j|) *
          min (localCellMax f α uAvg j - riemannIntermState f (α j) (uAvg (j - 1)) (uAvg j))
            (riemannIntermState f (α j) (uAvg (j - 1)) (uAvg j) - localCellMin f α uAvg (j - 1)))
      else if fluxDiff f α uAvg uPt j < 0 then
        min 1 ((α j / |fluxDiff f α uAvg uPt j|) *
          min (riemannIntermState f (α j) (uAvg (j - 1)) (uAvg j) - localCellMin f α uAvg j)
            (localCellMax f α uAvg (j - 1) - riemannIntermState f (α j) (uAvg (j - 1)) (uAvg j)))
      else 1 := rfl
private theorem localAvgBlendSeq_eq_twoSided (f : ℝ → ℝ) (α uAvg uPt : ℤ → ℝ) (j : ℤ) :
    localAvgBlendSeq f α uAvg uPt j =
      twoSidedAvgBlendCoeff (localCellMin f α uAvg (j - 1)) (localCellMax f α uAvg (j - 1))
        (localCellMin f α uAvg j) (localCellMax f α uAvg j) (α j)
        (riemannIntermState f (α j) (uAvg (j - 1)) (uAvg j)) (fluxDiff f α uAvg uPt j) := rfl
/-- For $\alpha_j \ge 0$, `localAvgBlendSeq f α uAvg uPt j` unconditionally lies in $[0, 1]$. -/
theorem localAvgBlendSeq_mem_Icc (f : ℝ → ℝ) {α uAvg uPt : ℤ → ℝ} {j : ℤ} (hα : 0 ≤ α j) :
    localAvgBlendSeq f α uAvg uPt j ∈ Set.Icc 0 1 := by
  rw [localAvgBlendSeq_eq_twoSided]
  exact twoSidedAvgBlendCoeff_mem_Icc hα
    (riemannIntermState_mem_pred_localCellIcc f α uAvg j)
    (riemannIntermState_left_mem_localCellIcc f α uAvg j)
/-- Exact optimality characterization of `localAvgBlendSeq`: for $\alpha_j > 0$ and
$\eta \in [0, 1]$, both perturbed Riemann states at interface $x_j$ stay in their respective
adjacent local cell intervals if and only if $\eta \le \mathrm{localAvgBlendSeq}$. -/
theorem perturbed_mem_localCellIcc_iff_le_localAvgBlendSeq {f : ℝ → ℝ} {α uAvg uPt : ℤ → ℝ}
    {j : ℤ} {η : ℝ} (hα : 0 < α j) (hη : η ∈ Set.Icc 0 1) :
    (riemannIntermState f (α j) (uAvg (j - 1)) (uAvg j) +
        η * (fluxDiff f α uAvg uPt j / α j) ∈
          Set.Icc (localCellMin f α uAvg j) (localCellMax f α uAvg j) ∧
      riemannIntermState f (α j) (uAvg (j - 1)) (uAvg j) -
        η * (fluxDiff f α uAvg uPt j / α j) ∈
          Set.Icc (localCellMin f α uAvg (j - 1)) (localCellMax f α uAvg (j - 1))) ↔
      η ≤ localAvgBlendSeq f α uAvg uPt j := by
  rw [localAvgBlendSeq_eq_twoSided]
  exact perturbed_mem_Icc_iff_le_twoSidedAvgBlendCoeff hα
    (riemannIntermState_mem_pred_localCellIcc f α uAvg j)
    (riemannIntermState_left_mem_localCellIcc f α uAvg j) hη
/-- **Local Maximum Principle**: under $\alpha_j > 0$, $\alpha_{j+1} > 0$, $\lambda \ge 0$,
$\lambda(\alpha_j + \alpha_{j+1}) \le 1$, and $0 \le \eta_k \le \mathrm{localAvgBlendSeq}_k$ for
$k = j, j + 1$, the updated cell average `blendedAvgStep` stays in
`[localCellMin f α uAvg j, localCellMax f α uAvg j]`. -/
theorem blendedAvgStep_mem_localCellIcc {f : ℝ → ℝ} {lam : ℝ} {α η uAvg uPt : ℤ → ℝ} {j : ℤ}
    (hαL : 0 < α j) (hαR : 0 < α (j + 1)) (hlam : 0 ≤ lam) (hcfl : lam * (α j + α (j + 1)) ≤ 1)
    (hηL0 : 0 ≤ η j) (hηL : η j ≤ localAvgBlendSeq f α uAvg uPt j)
    (hηR0 : 0 ≤ η (j + 1)) (hηR : η (j + 1) ≤ localAvgBlendSeq f α uAvg uPt (j + 1)) :
    blendedAvgStep f lam α η uAvg uPt j ∈
      Set.Icc (localCellMin f α uAvg j) (localCellMax f α uAvg j) := by
  have hηL1 : η j ≤ 1 := le_trans hηL (localAvgBlendSeq_mem_Icc f hαL.le).2
  have hηR1 : η (j + 1) ≤ 1 := le_trans hηR (localAvgBlendSeq_mem_Icc f hαR.le).2
  have htildeL : avgIntermLeft f α η uAvg uPt j ∈
      Set.Icc (localCellMin f α uAvg j) (localCellMax f α uAvg j) := by
    rw [avgIntermLeft_def]
    exact ((perturbed_mem_localCellIcc_iff_le_localAvgBlendSeq hαL ⟨hηL0, hηL1⟩).mpr hηL).1
  have htildeR : avgIntermRight f α η uAvg uPt j ∈
      Set.Icc (localCellMin f α uAvg j) (localCellMax f α uAvg j) := by
    have hR := ((perturbed_mem_localCellIcc_iff_le_localAvgBlendSeq hαR ⟨hηR0, hηR1⟩).mpr hηR).2
    rw [add_sub_cancel_right] at hR; rw [avgIntermRight_def]; exact hR
  rw [blendedAvgStep_eq_convex_comb f lam (ne_of_gt hαL) (ne_of_gt hαR)]
  exact convex3_mem_Icc (by linarith) (mul_nonneg hlam hαL.le) (mul_nonneg hlam hαR.le) (by ring)
    (uAvg_mem_localCellIcc f α uAvg j) htildeL htildeR
/-- Direct specialization of `blendedAvgStep_mem_localCellIcc` to `η = localAvgBlendSeq`. -/
theorem blendedAvgStep_localAvgBlendSeq_mem_localCellIcc {f : ℝ → ℝ} {lam : ℝ}
    {α uAvg uPt : ℤ → ℝ} {j : ℤ} (hαL : 0 < α j) (hαR : 0 < α (j + 1))
    (hlam : 0 ≤ lam) (hcfl : lam * (α j + α (j + 1)) ≤ 1) :
    blendedAvgStep f lam α (localAvgBlendSeq f α uAvg uPt) uAvg uPt j ∈
      Set.Icc (localCellMin f α uAvg j) (localCellMax f α uAvg j) :=
  blendedAvgStep_mem_localCellIcc hαL hαR hlam hcfl
    (localAvgBlendSeq_mem_Icc f hαL.le).1 le_rfl (localAvgBlendSeq_mem_Icc f hαR.le).1 le_rfl
/-- Whenever the four-cell stencil `j - 2, j - 1, j, j + 1` lies in `[uMin, uMax]` and positive
secant wave speeds hold at `j - 1, j, j + 1`, `localAvgBlendSeq` is bounded above by
`globalAvgBlendSeq`. -/
theorem localAvgBlendSeq_le_globalAvgBlendSeq {f : ℝ → ℝ} {uMin uMax : ℝ} {α uAvg uPt : ℤ → ℝ}
    {j : ℤ} (huLL : uAvg (j - 2) ∈ Set.Icc uMin uMax) (huL : uAvg (j - 1) ∈ Set.Icc uMin uMax)
    (huM : uAvg j ∈ Set.Icc uMin uMax) (huR : uAvg (j + 1) ∈ Set.Icc uMin uMax)
    (hαLL : 0 < α (j - 1)) (hαL : 0 < α j) (hαR : 0 < α (j + 1))
    (hsecLL : |f (uAvg (j - 1)) - f (uAvg (j - 2))| ≤ α (j - 1) * |uAvg (j - 1) - uAvg (j - 2)|)
    (hsecL : |f (uAvg j) - f (uAvg (j - 1))| ≤ α j * |uAvg j - uAvg (j - 1)|)
    (hsecR : |f (uAvg (j + 1)) - f (uAvg j)| ≤ α (j + 1) * |uAvg (j + 1) - uAvg j|) :
    localAvgBlendSeq f α uAvg uPt j ≤ globalAvgBlendSeq uMin uMax f α uAvg uPt j := by
  have hidx1 : j - 1 - 1 = j - 2 := by omega
  have hidx2 : j - 1 + 1 = j := by omega
  have hsubL := localCellIcc_subset_globalIcc (j := j - 1) (by rwa [hidx1]) huL (by rwa [hidx2])
    hαLL (by rwa [hidx2]) (by rwa [hidx1]) (by rwa [hidx2])
  have hsubR := localCellIcc_subset_globalIcc huL huM huR hαL hαR hsecL hsecR
  have hbL1 := (hsubL (Set.left_mem_Icc.mpr (localCellMin_le_localCellMax f α uAvg (j - 1)))).1
  have hbL2 := (hsubL (Set.right_mem_Icc.mpr (localCellMin_le_localCellMax f α uAvg (j - 1)))).2
  have hbR1 := (hsubR (Set.left_mem_Icc.mpr (localCellMin_le_localCellMax f α uAvg j))).1
  have hbR2 := (hsubR (Set.right_mem_Icc.mpr (localCellMin_le_localCellMax f α uAvg j))).2
  rw [localAvgBlendSeq_eq_twoSided, globalAvgBlendSeq_def, ← twoSidedAvgBlendCoeff_self]
  exact twoSidedAvgBlendCoeff_mono_bounds hαL.le hbL1 hbL2 hbR1 hbR2

/-! ### Parabolic Smooth Extrema Relaxation Detector -/

/-- Midpoint derivative $\zeta' = \mathfrak{u}_{j+1/2}'(x_{j+1/2})$ of `pampaParabolic` on
$I_{j+1/2}$. -/
noncomputable def pampaDerivMid (dx : ℝ) (uAvg uPt : ℤ → ℝ) (j : ℤ) : ℝ :=
  deriv (pampaParabolic dx uAvg uPt j) (((j : ℝ) + 1 / 2) * dx)
/-- Left-boundary derivative $\zeta'_L = \mathfrak{u}_{j+1/2}'(x_j)$ of `pampaParabolic` on
$I_{j+1/2}$. -/
noncomputable def pampaDerivLeft (dx : ℝ) (uAvg uPt : ℤ → ℝ) (j : ℤ) : ℝ :=
  deriv (pampaParabolic dx uAvg uPt j) (j * dx)
/-- Right-boundary derivative $\zeta'_R = \mathfrak{u}_{j+1/2}'(x_{j+1})$ of `pampaParabolic` on
$I_{j+1/2}$. -/
noncomputable def pampaDerivRight (dx : ℝ) (uAvg uPt : ℤ → ℝ) (j : ℤ) : ℝ :=
  deriv (pampaParabolic dx uAvg uPt j) (((j + 1 : ℤ) : ℝ) * dx)
/-- Minimum $\zeta'^{,j+1/2}_{\min}$ of the left- and right-neighbor parabolic derivatives
$\mathfrak{u}'_{j-1/2}(x_i)$ and $\mathfrak{u}'_{j+3/2}(x_i)$ evaluated at $x_j$ and $x_{j+1}$. -/
noncomputable def neighborDerivMin (dx : ℝ) (uAvg uPt : ℤ → ℝ) (j : ℤ) : ℝ :=
  min (min (deriv (pampaParabolic dx uAvg uPt (j - 1)) (j * dx))
      (deriv (pampaParabolic dx uAvg uPt (j - 1)) (((j + 1 : ℤ) : ℝ) * dx)))
    (min (deriv (pampaParabolic dx uAvg uPt (j + 1)) (j * dx))
      (deriv (pampaParabolic dx uAvg uPt (j + 1)) (((j + 1 : ℤ) : ℝ) * dx)))
/-- Maximum $\zeta'^{,j+1/2}_{\max}$ of the left- and right-neighbor parabolic derivatives
$\mathfrak{u}'_{j-1/2}(x_i)$ and $\mathfrak{u}'_{j+3/2}(x_i)$ evaluated at $x_j$ and $x_{j+1}$. -/
noncomputable def neighborDerivMax (dx : ℝ) (uAvg uPt : ℤ → ℝ) (j : ℤ) : ℝ :=
  max (max (deriv (pampaParabolic dx uAvg uPt (j - 1)) (j * dx))
      (deriv (pampaParabolic dx uAvg uPt (j - 1)) (((j + 1 : ℤ) : ℝ) * dx)))
    (max (deriv (pampaParabolic dx uAvg uPt (j + 1)) (j * dx))
      (deriv (pampaParabolic dx uAvg uPt (j + 1)) (((j + 1 : ℤ) : ℝ) * dx)))
theorem pampaDerivMid_def (dx : ℝ) (uAvg uPt : ℤ → ℝ) (j : ℤ) :
    pampaDerivMid dx uAvg uPt j =
      deriv (pampaParabolic dx uAvg uPt j) (((j : ℝ) + 1 / 2) * dx) := rfl
theorem pampaDerivLeft_def (dx : ℝ) (uAvg uPt : ℤ → ℝ) (j : ℤ) :
    pampaDerivLeft dx uAvg uPt j = deriv (pampaParabolic dx uAvg uPt j) (j * dx) := rfl
theorem pampaDerivRight_def (dx : ℝ) (uAvg uPt : ℤ → ℝ) (j : ℤ) :
    pampaDerivRight dx uAvg uPt j =
      deriv (pampaParabolic dx uAvg uPt j) (((j + 1 : ℤ) : ℝ) * dx) := rfl
theorem neighborDerivMin_def (dx : ℝ) (uAvg uPt : ℤ → ℝ) (j : ℤ) :
    neighborDerivMin dx uAvg uPt j =
      min (min (deriv (pampaParabolic dx uAvg uPt (j - 1)) (j * dx))
          (deriv (pampaParabolic dx uAvg uPt (j - 1)) (((j + 1 : ℤ) : ℝ) * dx)))
        (min (deriv (pampaParabolic dx uAvg uPt (j + 1)) (j * dx))
          (deriv (pampaParabolic dx uAvg uPt (j + 1)) (((j + 1 : ℤ) : ℝ) * dx))) := rfl
theorem neighborDerivMax_def (dx : ℝ) (uAvg uPt : ℤ → ℝ) (j : ℤ) :
    neighborDerivMax dx uAvg uPt j =
      max (max (deriv (pampaParabolic dx uAvg uPt (j - 1)) (j * dx))
          (deriv (pampaParabolic dx uAvg uPt (j - 1)) (((j + 1 : ℤ) : ℝ) * dx)))
        (max (deriv (pampaParabolic dx uAvg uPt (j + 1)) (j * dx))
          (deriv (pampaParabolic dx uAvg uPt (j + 1)) (((j + 1 : ℤ) : ℝ) * dx))) := rfl
/-- Ordering `neighborDerivMin dx uAvg uPt j ≤ neighborDerivMax dx uAvg uPt j`. -/
theorem neighborDerivMin_le_neighborDerivMax (dx : ℝ) (uAvg uPt : ℤ → ℝ) (j : ℤ) :
    neighborDerivMin dx uAvg uPt j ≤ neighborDerivMax dx uAvg uPt j := by
  rw [neighborDerivMin_def, neighborDerivMax_def]
  exact le_trans (le_trans (min_le_left _ _) (min_le_left _ _))
    (le_trans (le_max_left _ _) (le_max_left _ _))
/-- Closed-form expression `(uPt (j + 1) - uPt j) / dx` for `pampaDerivMid` when $\Delta x \neq 0$.
-/
theorem pampaDerivMid_eq {dx : ℝ} (hdx : dx ≠ 0) (uAvg uPt : ℤ → ℝ) (j : ℤ) :
    pampaDerivMid dx uAvg uPt j = (uPt (j + 1) - uPt j) / dx :=
  deriv_pampaParabolic_mid hdx uAvg uPt j
/-- Closed-form expression `(2 / dx) * (-2 * uPt j + 3 * uAvg j - uPt (j + 1))` for
`pampaDerivLeft` when $\Delta x \neq 0$. -/
theorem pampaDerivLeft_eq {dx : ℝ} (hdx : dx ≠ 0) (uAvg uPt : ℤ → ℝ) (j : ℤ) :
    pampaDerivLeft dx uAvg uPt j = (2 / dx) * (-2 * uPt j + 3 * uAvg j - uPt (j + 1)) :=
  deriv_pampaParabolic_left hdx uAvg uPt j
/-- Closed-form expression `(2 / dx) * (uPt j - 3 * uAvg j + 2 * uPt (j + 1))` for
`pampaDerivRight` when $\Delta x \neq 0$. -/
theorem pampaDerivRight_eq {dx : ℝ} (hdx : dx ≠ 0) (uAvg uPt : ℤ → ℝ) (j : ℤ) :
    pampaDerivRight dx uAvg uPt j = (2 / dx) * (uPt j - 3 * uAvg j + 2 * uPt (j + 1)) :=
  deriv_pampaParabolic_right hdx uAvg uPt j
/-- For $\Delta x \neq 0$, `pampaDerivMid` equals the arithmetic mean of `pampaDerivLeft` and
`pampaDerivRight`. -/
theorem pampaDerivMid_eq_avg {dx : ℝ} (hdx : dx ≠ 0) (uAvg uPt : ℤ → ℝ) (j : ℤ) :
    pampaDerivMid dx uAvg uPt j =
      (pampaDerivLeft dx uAvg uPt j + pampaDerivRight dx uAvg uPt j) / 2 := by
  rw [pampaDerivMid_eq hdx, pampaDerivLeft_eq hdx, pampaDerivRight_eq hdx]; field_simp; ring
/-- Closed-form derivative of $\mathfrak{u}_{j-1/2}$ extrapolated to $x_{j+1}$ for
$\Delta x \neq 0$. -/
theorem deriv_pampaParabolic_pred_succ {dx : ℝ} (hdx : dx ≠ 0) (uAvg uPt : ℤ → ℝ) (j : ℤ) :
    deriv (pampaParabolic dx uAvg uPt (j - 1)) (((j + 1 : ℤ) : ℝ) * dx) =
      (2 / dx) * (4 * uPt (j - 1) - 9 * uAvg (j - 1) + 5 * uPt j) := by
  rw [deriv_pampaParabolic hdx]
  have hs : ((((j + 1 : ℤ) : ℝ) * dx - ((j - 1 : ℤ) : ℝ) * dx) / dx) = 2 := by
    push_cast; field_simp; ring
  rw [hs, show j - 1 + 1 = j by omega]; ring
/-- Closed-form derivative of $\mathfrak{u}_{j+3/2}$ extrapolated to $x_j$ for $\Delta x \neq 0$. -/
theorem deriv_pampaParabolic_succ_left_extrap {dx : ℝ} (hdx : dx ≠ 0) (uAvg uPt : ℤ → ℝ) (j : ℤ) :
    deriv (pampaParabolic dx uAvg uPt (j + 1)) (j * dx) =
      (2 / dx) * (-5 * uPt (j + 1) + 9 * uAvg (j + 1) - 4 * uPt (j + 2)) := by
  rw [deriv_pampaParabolic hdx]
  have hs : ((j * dx - ((j + 1 : ℤ) : ℝ) * dx) / dx) = -1 := by push_cast; field_simp; ring
  rw [hs, show j + 1 + 1 = j + 2 by omega]; ring
/-- Closed-form derivative of $\mathfrak{u}_{j+3/2}$ at $x_{j+1}$ for $\Delta x \neq 0$. -/
theorem deriv_pampaParabolic_succ_at_succ {dx : ℝ} (hdx : dx ≠ 0) (uAvg uPt : ℤ → ℝ) (j : ℤ) :
    deriv (pampaParabolic dx uAvg uPt (j + 1)) (((j + 1 : ℤ) : ℝ) * dx) =
      (2 / dx) * (-2 * uPt (j + 1) + 3 * uAvg (j + 1) - uPt (j + 2)) := by
  rw [deriv_pampaParabolic_left hdx uAvg uPt (j + 1), show j + 1 + 1 = j + 2 by omega]
/-- Algebraic closed form of `neighborDerivMin` when $\Delta x \neq 0$. -/
theorem neighborDerivMin_eq {dx : ℝ} (hdx : dx ≠ 0) (uAvg uPt : ℤ → ℝ) (j : ℤ) :
    neighborDerivMin dx uAvg uPt j =
      min (min ((2 / dx) * (uPt (j - 1) - 3 * uAvg (j - 1) + 2 * uPt j))
          ((2 / dx) * (4 * uPt (j - 1) - 9 * uAvg (j - 1) + 5 * uPt j)))
        (min ((2 / dx) * (-5 * uPt (j + 1) + 9 * uAvg (j + 1) - 4 * uPt (j + 2)))
          ((2 / dx) * (-2 * uPt (j + 1) + 3 * uAvg (j + 1) - uPt (j + 2)))) := by
  rw [neighborDerivMin_def, deriv_pampaParabolic_pred_right hdx, deriv_pampaParabolic_pred_succ hdx,
    deriv_pampaParabolic_succ_left_extrap hdx, deriv_pampaParabolic_succ_at_succ hdx]
/-- Algebraic closed form of `neighborDerivMax` when $\Delta x \neq 0$. -/
theorem neighborDerivMax_eq {dx : ℝ} (hdx : dx ≠ 0) (uAvg uPt : ℤ → ℝ) (j : ℤ) :
    neighborDerivMax dx uAvg uPt j =
      max (max ((2 / dx) * (uPt (j - 1) - 3 * uAvg (j - 1) + 2 * uPt j))
          ((2 / dx) * (4 * uPt (j - 1) - 9 * uAvg (j - 1) + 5 * uPt j)))
        (max ((2 / dx) * (-5 * uPt (j + 1) + 9 * uAvg (j + 1) - 4 * uPt (j + 2)))
          ((2 / dx) * (-2 * uPt (j + 1) + 3 * uAvg (j + 1) - uPt (j + 2)))) := by
  rw [neighborDerivMax_def, deriv_pampaParabolic_pred_right hdx, deriv_pampaParabolic_pred_succ hdx,
    deriv_pampaParabolic_succ_left_extrap hdx, deriv_pampaParabolic_succ_at_succ hdx]
/-- Directional smooth-extrema detection factor comparing boundary derivative `zBnd` against
midpoint derivative `zMid` and neighbor derivative bounds `[zMin, zMax]`. -/
noncomputable def smoothDetectFactor (zMid zBnd zMin zMax : ℝ) : ℝ :=
  if zMid < zBnd then min 1 ((zMax - zMid) / (zBnd - zMid))
  else if zBnd < zMid then min 1 ((zMin - zMid) / (zBnd - zMid))
  else 1
/-- Left smooth-extrema detection factor $\xi_L$ on cell $I_{j+1/2}$. -/
noncomputable def smoothDetectLeft (dx : ℝ) (uAvg uPt : ℤ → ℝ) (j : ℤ) : ℝ :=
  smoothDetectFactor (pampaDerivMid dx uAvg uPt j) (pampaDerivLeft dx uAvg uPt j)
    (neighborDerivMin dx uAvg uPt j) (neighborDerivMax dx uAvg uPt j)
/-- Right smooth-extrema detection factor $\xi_R$ on cell $I_{j+1/2}$. -/
noncomputable def smoothDetectRight (dx : ℝ) (uAvg uPt : ℤ → ℝ) (j : ℤ) : ℝ :=
  smoothDetectFactor (pampaDerivMid dx uAvg uPt j) (pampaDerivRight dx uAvg uPt j)
    (neighborDerivMin dx uAvg uPt j) (neighborDerivMax dx uAvg uPt j)
/-- Smooth-profile predicate $\xi_L = 1 \land \xi_R = 1$ relaxing the local maximum principle on
cell $I_{j+1/2}$. -/
def IsSmoothCellProfile (dx : ℝ) (uAvg uPt : ℤ → ℝ) (j : ℤ) : Prop :=
  smoothDetectLeft dx uAvg uPt j = 1 ∧ smoothDetectRight dx uAvg uPt j = 1
theorem smoothDetectFactor_def (zMid zBnd zMin zMax : ℝ) :
    smoothDetectFactor zMid zBnd zMin zMax =
      if zMid < zBnd then min 1 ((zMax - zMid) / (zBnd - zMid))
      else if zBnd < zMid then min 1 ((zMin - zMid) / (zBnd - zMid))
      else 1 := rfl
theorem smoothDetectLeft_def (dx : ℝ) (uAvg uPt : ℤ → ℝ) (j : ℤ) :
    smoothDetectLeft dx uAvg uPt j =
      smoothDetectFactor (pampaDerivMid dx uAvg uPt j) (pampaDerivLeft dx uAvg uPt j)
        (neighborDerivMin dx uAvg uPt j) (neighborDerivMax dx uAvg uPt j) := rfl
theorem smoothDetectRight_def (dx : ℝ) (uAvg uPt : ℤ → ℝ) (j : ℤ) :
    smoothDetectRight dx uAvg uPt j =
      smoothDetectFactor (pampaDerivMid dx uAvg uPt j) (pampaDerivRight dx uAvg uPt j)
        (neighborDerivMin dx uAvg uPt j) (neighborDerivMax dx uAvg uPt j) := rfl
theorem isSmoothCellProfile_def (dx : ℝ) (uAvg uPt : ℤ → ℝ) (j : ℤ) :
    IsSmoothCellProfile dx uAvg uPt j =
      (smoothDetectLeft dx uAvg uPt j = 1 ∧ smoothDetectRight dx uAvg uPt j = 1) := rfl
@[simp, grind =] theorem isSmoothCellProfile_iff {dx : ℝ} {uAvg uPt : ℤ → ℝ} {j : ℤ} :
    IsSmoothCellProfile dx uAvg uPt j ↔
      smoothDetectLeft dx uAvg uPt j = 1 ∧ smoothDetectRight dx uAvg uPt j = 1 := Iff.rfl
/-- `smoothDetectFactor` never exceeds `1`. -/
theorem smoothDetectFactor_le_one (zMid zBnd zMin zMax : ℝ) :
    smoothDetectFactor zMid zBnd zMin zMax ≤ 1 := by
  rw [smoothDetectFactor_def]
  split_ifs <;> [exact min_le_left _ _; exact min_le_left _ _; exact le_rfl]
/-- Exact criterion for `smoothDetectFactor zMid zBnd zMin zMax = 1`. -/
theorem smoothDetectFactor_eq_one_iff (zMid zBnd zMin zMax : ℝ) :
    smoothDetectFactor zMid zBnd zMin zMax = 1 ↔
      (zMid < zBnd → zBnd ≤ zMax) ∧ (zBnd < zMid → zMin ≤ zBnd) := by
  rw [smoothDetectFactor_def]; split_ifs with hgt hlt
  · have hpos : 0 < zBnd - zMid := sub_pos.mpr hgt
    rw [min_eq_left_iff, le_div_iff₀ hpos, one_mul]
    exact ⟨fun h ↦ ⟨fun _ ↦ by linarith, fun hlt' ↦ absurd hlt' (not_lt_of_gt hgt)⟩,
      fun h ↦ by linarith [h.1 hgt]⟩
  · have hpos : 0 < zMid - zBnd := sub_pos.mpr hlt
    have hdiv : (zMin - zMid) / (zBnd - zMid) = (zMid - zMin) / (zMid - zBnd) := by
      have hne : zBnd - zMid ≠ 0 := sub_ne_zero.mpr (ne_of_lt hlt)
      have hne' : zMid - zBnd ≠ 0 := ne_of_gt hpos
      field_simp; ring
    rw [hdiv, min_eq_left_iff, le_div_iff₀ hpos, one_mul]
    exact ⟨fun h ↦ ⟨fun hgt' ↦ absurd hgt' (not_lt_of_gt hlt), fun _ ↦ by linarith⟩,
      fun h ↦ by linarith [h.2 hlt]⟩
  · exact ⟨fun _ ↦ ⟨fun h ↦ absurd h hgt, fun h ↦ absurd h hlt⟩, fun _ ↦ rfl⟩
/-- When `zMid ∈ Set.Icc zMin zMax`, `smoothDetectFactor = 1` iff `zBnd ∈ Set.Icc zMin zMax`. -/
theorem smoothDetectFactor_eq_one_iff_mem_Icc {zMid zBnd zMin zMax : ℝ}
    (hMid : zMid ∈ Set.Icc zMin zMax) :
    smoothDetectFactor zMid zBnd zMin zMax = 1 ↔ zBnd ∈ Set.Icc zMin zMax := by
  rw [smoothDetectFactor_eq_one_iff]
  refine ⟨fun ⟨h1, h2⟩ ↦ ?_, fun hb ↦ ⟨fun _ ↦ hb.2, fun _ ↦ hb.1⟩⟩
  rcases lt_trichotomy zMid zBnd with hgt | rfl | hlt
  · exact ⟨le_trans hMid.1 hgt.le, h1 hgt⟩
  · exact hMid
  · exact ⟨h2 hlt, le_trans hlt.le hMid.2⟩
/-- **Exact Geometric Characterization of `IsSmoothCellProfile`**: whenever the cell midpoint
derivative lies in `[neighborDerivMin, neighborDerivMax]`, `IsSmoothCellProfile` holds if and only
if both cell boundary derivatives lie in `[neighborDerivMin, neighborDerivMax]`. -/
theorem isSmoothCellProfile_iff_deriv_mem_Icc {dx : ℝ} {uAvg uPt : ℤ → ℝ} {j : ℤ}
    (hMid : pampaDerivMid dx uAvg uPt j ∈
      Set.Icc (neighborDerivMin dx uAvg uPt j) (neighborDerivMax dx uAvg uPt j)) :
    IsSmoothCellProfile dx uAvg uPt j ↔
      pampaDerivLeft dx uAvg uPt j ∈
        Set.Icc (neighborDerivMin dx uAvg uPt j) (neighborDerivMax dx uAvg uPt j) ∧
      pampaDerivRight dx uAvg uPt j ∈
        Set.Icc (neighborDerivMin dx uAvg uPt j) (neighborDerivMax dx uAvg uPt j) := by
  rw [isSmoothCellProfile_iff, smoothDetectLeft_def, smoothDetectRight_def,
    smoothDetectFactor_eq_one_iff_mem_Icc hMid, smoothDetectFactor_eq_one_iff_mem_Icc hMid]
private theorem isSmoothCellProfile_congr {dx : ℝ} {uAvg₁ uPt₁ uAvg₂ uPt₂ : ℤ → ℝ} {j : ℤ}
    (hjm1 : pampaParabolic dx uAvg₁ uPt₁ (j - 1) = pampaParabolic dx uAvg₂ uPt₂ (j - 1))
    (hj : pampaParabolic dx uAvg₁ uPt₁ j = pampaParabolic dx uAvg₂ uPt₂ j)
    (hjp1 : pampaParabolic dx uAvg₁ uPt₁ (j + 1) = pampaParabolic dx uAvg₂ uPt₂ (j + 1)) :
    IsSmoothCellProfile dx uAvg₁ uPt₁ j ↔ IsSmoothCellProfile dx uAvg₂ uPt₂ j := by
  simp only [isSmoothCellProfile_iff, smoothDetectLeft_def, smoothDetectRight_def,
    pampaDerivMid_def, pampaDerivLeft_def, pampaDerivRight_def, neighborDerivMin_def,
    neighborDerivMax_def, hjm1, hj, hjp1]
/-- **Exact Quadratic Smooth-Extremum Preservation**: for any quadratic polynomial
$p(x) = c_2 x^2 + c_1 x + c_0$ (including strict smooth extrema $c_2 \neq 0$) and $\Delta x \neq 0$,
sampling point values and cell averages from $p$ satisfies `IsSmoothCellProfile dx uAvg uPt j` on
every cell $j \in \mathbb{Z}$. -/
theorem isSmoothCellProfile_of_quadratic {dx : ℝ} (hdx : dx ≠ 0) (c₂ c₁ c₀ : ℝ)
    {p : ℝ → ℝ} (hp : ∀ x, p x = c₂ * x ^ 2 + c₁ * x + c₀)
    {uAvg uPt : ℤ → ℝ} (huPt : ∀ k : ℤ, uPt k = p (k * dx))
    (huAvg : ∀ k : ℤ, uAvg k = (∫ x in (k * dx)..(((k + 1 : ℤ) : ℝ) * dx), p x) / dx) (j : ℤ) :
    IsSmoothCellProfile dx uAvg uPt j := by
  have hpara : ∀ k : ℤ, pampaParabolic dx uAvg uPt k = p :=
    fun k ↦ funext (pampaParabolic_eq_of_quadratic hdx c₂ c₁ c₀ hp huPt huAvg k)
  have hL_mem : pampaDerivLeft dx uAvg uPt j ∈
      Set.Icc (neighborDerivMin dx uAvg uPt j) (neighborDerivMax dx uAvg uPt j) := by
    rw [pampaDerivLeft_def, neighborDerivMin_def, neighborDerivMax_def, hpara j, hpara (j - 1)]
    exact ⟨le_trans (min_le_left _ _) (min_le_left _ _),
      le_trans (le_max_left _ _) (le_max_left _ _)⟩
  have hR_mem : pampaDerivRight dx uAvg uPt j ∈
      Set.Icc (neighborDerivMin dx uAvg uPt j) (neighborDerivMax dx uAvg uPt j) := by
    rw [pampaDerivRight_def, neighborDerivMin_def, neighborDerivMax_def, hpara j, hpara (j - 1)]
    exact ⟨le_trans (min_le_left _ _) (min_le_right _ _),
      le_trans (le_max_right _ _) (le_max_left _ _)⟩
  rw [isSmoothCellProfile_iff, smoothDetectLeft_def, smoothDetectRight_def,
    smoothDetectFactor_eq_one_iff, smoothDetectFactor_eq_one_iff]
  exact ⟨⟨fun _ ↦ hL_mem.2, fun _ ↦ hL_mem.1⟩, ⟨fun _ ↦ hR_mem.2, fun _ ↦ hR_mem.1⟩⟩
/-- Concrete isolated cell-average spike profile (`1` on cell `0` and `0` elsewhere) for testing
selectivity of `IsSmoothCellProfile`. -/
def spikeCellAvg (k : ℤ) : ℝ := if k = 0 then 1 else 0
theorem spikeCellAvg_def (k : ℤ) : spikeCellAvg k = if k = 0 then 1 else 0 := rfl
/-- **Non-Smooth Spike Rejection**: on the isolated cell-average spike `spikeCellAvg` with zero
interface point values and $\Delta x = 1$, both `smoothDetectLeft` and `smoothDetectRight` vanish
and `¬IsSmoothCellProfile 1 spikeCellAvg (fun _ ↦ 0) 0`. -/
theorem not_isSmoothCellProfile_spike :
    smoothDetectLeft 1 spikeCellAvg (fun _ ↦ 0) 0 = 0 ∧
    smoothDetectRight 1 spikeCellAvg (fun _ ↦ 0) 0 = 0 ∧
    ¬IsSmoothCellProfile 1 spikeCellAvg (fun _ ↦ 0) 0 := by
  have hdx : (1 : ℝ) ≠ 0 := one_ne_zero
  have hMid : pampaDerivMid 1 spikeCellAvg (fun _ ↦ 0) 0 = 0 := by norm_num [pampaDerivMid_eq hdx]
  have hL : pampaDerivLeft 1 spikeCellAvg (fun _ ↦ 0) 0 = 6 := by
    norm_num [pampaDerivLeft_eq hdx, spikeCellAvg_def]
  have hR : pampaDerivRight 1 spikeCellAvg (fun _ ↦ 0) 0 = -6 := by
    norm_num [pampaDerivRight_eq hdx, spikeCellAvg_def]
  have hMin : neighborDerivMin 1 spikeCellAvg (fun _ ↦ 0) 0 = 0 := by
    norm_num [neighborDerivMin_eq hdx, spikeCellAvg_def]
  have hMax : neighborDerivMax 1 spikeCellAvg (fun _ ↦ 0) 0 = 0 := by
    norm_num [neighborDerivMax_eq hdx, spikeCellAvg_def]
  have hdL : smoothDetectLeft 1 spikeCellAvg (fun _ ↦ 0) 0 = 0 := by
    rw [smoothDetectLeft_def, hMid, hL, hMin, hMax, smoothDetectFactor_def]; norm_num
  have hdR : smoothDetectRight 1 spikeCellAvg (fun _ ↦ 0) 0 = 0 := by
    rw [smoothDetectRight_def, hMid, hR, hMin, hMax, smoothDetectFactor_def]; norm_num
  exact ⟨hdL, hdR, fun hs ↦ by linarith [hs.1, hdL]⟩

/-! ### Coupled Forward-Euler Scalar BP-PAMPA Evolution -/

/-- Active lower cell bound on $I_{j+1/2}$: global `uMin` on smooth cells and `localCellMin` on
non-smooth cells. -/
noncomputable def alg1CellMin (dx uMin : ℝ) (f : ℝ → ℝ) (α uAvg uPt : ℤ → ℝ) (j : ℤ) : ℝ := by
  classical
  exact if IsSmoothCellProfile dx uAvg uPt j then uMin else localCellMin f α uAvg j
/-- Active upper cell bound on $I_{j+1/2}$: global `uMax` on smooth cells and `localCellMax` on
non-smooth cells. -/
noncomputable def alg1CellMax (dx uMax : ℝ) (f : ℝ → ℝ) (α uAvg uPt : ℤ → ℝ) (j : ℤ) : ℝ := by
  classical
  exact if IsSmoothCellProfile dx uAvg uPt j then uMax else localCellMax f α uAvg j
/-- Per-cell smooth-extrema-relaxed LMP flux blending coefficient sequence at interface $x_j$. -/
noncomputable def alg1BlendSeq (dx uMin uMax : ℝ) (f : ℝ → ℝ) (α uAvg uPt : ℤ → ℝ)
    (j : ℤ) : ℝ :=
  if 0 < fluxDiff f α uAvg uPt j then
    min 1 ((α j / |fluxDiff f α uAvg uPt j|) *
      min (alg1CellMax dx uMax f α uAvg uPt j -
          riemannIntermState f (α j) (uAvg (j - 1)) (uAvg j))
        (riemannIntermState f (α j) (uAvg (j - 1)) (uAvg j) -
          alg1CellMin dx uMin f α uAvg uPt (j - 1)))
  else if fluxDiff f α uAvg uPt j < 0 then
    min 1 ((α j / |fluxDiff f α uAvg uPt j|) *
      min (riemannIntermState f (α j) (uAvg (j - 1)) (uAvg j) -
          alg1CellMin dx uMin f α uAvg uPt j)
        (alg1CellMax dx uMax f α uAvg uPt (j - 1) -
          riemannIntermState f (α j) (uAvg (j - 1)) (uAvg j)))
  else 1
/-- Interface-switching flux blending coefficient sequence using `globalAvgBlendSeq` when both
adjacent cells $I_{j-1/2}$ and $I_{j+1/2}$ satisfy `IsSmoothCellProfile` and `localAvgBlendSeq`
otherwise. -/
noncomputable def alg1InterfaceBlendSeq (dx uMin uMax : ℝ) (f : ℝ → ℝ) (α uAvg uPt : ℤ → ℝ)
    (j : ℤ) : ℝ := by
  classical
  exact if IsSmoothCellProfile dx uAvg uPt (j - 1) ∧ IsSmoothCellProfile dx uAvg uPt j then
    globalAvgBlendSeq uMin uMax f α uAvg uPt j
  else
    localAvgBlendSeq f α uAvg uPt j
theorem alg1BlendSeq_def (dx uMin uMax : ℝ) (f : ℝ → ℝ) (α uAvg uPt : ℤ → ℝ) (j : ℤ) :
    alg1BlendSeq dx uMin uMax f α uAvg uPt j =
      if 0 < fluxDiff f α uAvg uPt j then
        min 1 ((α j / |fluxDiff f α uAvg uPt j|) *
          min (alg1CellMax dx uMax f α uAvg uPt j -
              riemannIntermState f (α j) (uAvg (j - 1)) (uAvg j))
            (riemannIntermState f (α j) (uAvg (j - 1)) (uAvg j) -
              alg1CellMin dx uMin f α uAvg uPt (j - 1)))
      else if fluxDiff f α uAvg uPt j < 0 then
        min 1 ((α j / |fluxDiff f α uAvg uPt j|) *
          min (riemannIntermState f (α j) (uAvg (j - 1)) (uAvg j) -
              alg1CellMin dx uMin f α uAvg uPt j)
            (alg1CellMax dx uMax f α uAvg uPt (j - 1) -
              riemannIntermState f (α j) (uAvg (j - 1)) (uAvg j)))
      else 1 := rfl
private theorem alg1BlendSeq_eq_twoSided (dx uMin uMax : ℝ) (f : ℝ → ℝ) (α uAvg uPt : ℤ → ℝ)
    (j : ℤ) :
    alg1BlendSeq dx uMin uMax f α uAvg uPt j =
      twoSidedAvgBlendCoeff (alg1CellMin dx uMin f α uAvg uPt (j - 1))
        (alg1CellMax dx uMax f α uAvg uPt (j - 1))
        (alg1CellMin dx uMin f α uAvg uPt j) (alg1CellMax dx uMax f α uAvg uPt j) (α j)
        (riemannIntermState f (α j) (uAvg (j - 1)) (uAvg j)) (fluxDiff f α uAvg uPt j) := rfl
theorem alg1CellMin_of_smooth {dx : ℝ} (uMin : ℝ) (f : ℝ → ℝ) {α uAvg uPt : ℤ → ℝ} {j : ℤ}
    (hs : IsSmoothCellProfile dx uAvg uPt j) :
    alg1CellMin dx uMin f α uAvg uPt j = uMin := by
  classical unfold alg1CellMin; exact ite_eq_left_iff.mpr fun h ↦ absurd hs h
theorem alg1CellMin_of_not_smooth {dx : ℝ} (uMin : ℝ) (f : ℝ → ℝ) {α uAvg uPt : ℤ → ℝ}
    {j : ℤ} (hs : ¬IsSmoothCellProfile dx uAvg uPt j) :
    alg1CellMin dx uMin f α uAvg uPt j = localCellMin f α uAvg j := by
  classical unfold alg1CellMin; exact ite_eq_right_iff.mpr fun h ↦ absurd h hs
theorem alg1CellMax_of_smooth {dx : ℝ} (uMax : ℝ) (f : ℝ → ℝ) {α uAvg uPt : ℤ → ℝ} {j : ℤ}
    (hs : IsSmoothCellProfile dx uAvg uPt j) :
    alg1CellMax dx uMax f α uAvg uPt j = uMax := by
  classical unfold alg1CellMax; exact ite_eq_left_iff.mpr fun h ↦ absurd hs h
theorem alg1CellMax_of_not_smooth {dx : ℝ} (uMax : ℝ) (f : ℝ → ℝ) {α uAvg uPt : ℤ → ℝ}
    {j : ℤ} (hs : ¬IsSmoothCellProfile dx uAvg uPt j) :
    alg1CellMax dx uMax f α uAvg uPt j = localCellMax f α uAvg j := by
  classical unfold alg1CellMax; exact ite_eq_right_iff.mpr fun h ↦ absurd h hs
theorem alg1InterfaceBlendSeq_of_smooth {dx : ℝ} (uMin uMax : ℝ) (f : ℝ → ℝ)
    {α uAvg uPt : ℤ → ℝ} {j : ℤ} (hsL : IsSmoothCellProfile dx uAvg uPt (j - 1))
    (hsR : IsSmoothCellProfile dx uAvg uPt j) :
    alg1InterfaceBlendSeq dx uMin uMax f α uAvg uPt j =
      globalAvgBlendSeq uMin uMax f α uAvg uPt j := by
  classical unfold alg1InterfaceBlendSeq; exact ite_eq_left_iff.mpr fun h ↦ absurd ⟨hsL, hsR⟩ h
theorem alg1InterfaceBlendSeq_of_not_smooth {dx : ℝ} (uMin uMax : ℝ) (f : ℝ → ℝ)
    {α uAvg uPt : ℤ → ℝ} {j : ℤ}
    (hns : ¬(IsSmoothCellProfile dx uAvg uPt (j - 1) ∧ IsSmoothCellProfile dx uAvg uPt j)) :
    alg1InterfaceBlendSeq dx uMin uMax f α uAvg uPt j = localAvgBlendSeq f α uAvg uPt j := by
  classical unfold alg1InterfaceBlendSeq; exact ite_eq_right_iff.mpr fun h ↦ absurd h hns
/-- When both adjacent cells satisfy `IsSmoothCellProfile`, `alg1BlendSeq` reduces to
`globalAvgBlendSeq`. -/
theorem alg1BlendSeq_of_smooth {dx : ℝ} (uMin uMax : ℝ) (f : ℝ → ℝ) {α uAvg uPt : ℤ → ℝ}
    {j : ℤ} (hsL : IsSmoothCellProfile dx uAvg uPt (j - 1))
    (hsR : IsSmoothCellProfile dx uAvg uPt j) :
    alg1BlendSeq dx uMin uMax f α uAvg uPt j = globalAvgBlendSeq uMin uMax f α uAvg uPt j := by
  rw [alg1BlendSeq_eq_twoSided, alg1CellMin_of_smooth uMin f hsL, alg1CellMax_of_smooth uMax f hsL,
    alg1CellMin_of_smooth uMin f hsR, alg1CellMax_of_smooth uMax f hsR, twoSidedAvgBlendCoeff_self,
    globalAvgBlendSeq_def]
private theorem alg1Cell_bounds_sandwich {dx uMin uMax : ℝ} {f : ℝ → ℝ} {α uAvg uPt : ℤ → ℝ}
    {k : ℤ} (huL : uAvg (k - 1) ∈ Set.Icc uMin uMax) (huM : uAvg k ∈ Set.Icc uMin uMax)
    (huR : uAvg (k + 1) ∈ Set.Icc uMin uMax) (hαL : 0 < α k) (hαR : 0 < α (k + 1))
    (hsecL : |f (uAvg k) - f (uAvg (k - 1))| ≤ α k * |uAvg k - uAvg (k - 1)|)
    (hsecR : |f (uAvg (k + 1)) - f (uAvg k)| ≤ α (k + 1) * |uAvg (k + 1) - uAvg k|) :
    uMin ≤ alg1CellMin dx uMin f α uAvg uPt k ∧
      alg1CellMin dx uMin f α uAvg uPt k ≤ localCellMin f α uAvg k ∧
      localCellMax f α uAvg k ≤ alg1CellMax dx uMax f α uAvg uPt k ∧
      alg1CellMax dx uMax f α uAvg uPt k ≤ uMax := by
  have hsub := localCellIcc_subset_globalIcc huL huM huR hαL hαR hsecL hsecR
  have hm := (hsub (Set.left_mem_Icc.mpr (localCellMin_le_localCellMax f α uAvg k))).1
  have hM := (hsub (Set.right_mem_Icc.mpr (localCellMin_le_localCellMax f α uAvg k))).2
  by_cases hs : IsSmoothCellProfile dx uAvg uPt k
  · rw [alg1CellMin_of_smooth uMin f hs, alg1CellMax_of_smooth uMax f hs]
    exact ⟨le_rfl, hm, hM, le_rfl⟩
  · rw [alg1CellMin_of_not_smooth uMin f hs, alg1CellMax_of_not_smooth uMax f hs]
    exact ⟨hm, le_rfl, le_rfl, hM⟩
/-- Ordering chain
`0 ≤ localAvgBlendSeq ≤ alg1InterfaceBlendSeq ≤ alg1BlendSeq ≤ globalAvgBlendSeq` under
`[uMin, uMax]` cell-average bounds and positive secant wave speeds. -/
theorem alg1BlendSeq_chain {dx uMin uMax : ℝ} {f : ℝ → ℝ} {α uAvg uPt : ℤ → ℝ} {j : ℤ}
    (huLL : uAvg (j - 2) ∈ Set.Icc uMin uMax) (huL : uAvg (j - 1) ∈ Set.Icc uMin uMax)
    (huM : uAvg j ∈ Set.Icc uMin uMax) (huR : uAvg (j + 1) ∈ Set.Icc uMin uMax)
    (hαLL : 0 < α (j - 1)) (hαL : 0 < α j) (hαR : 0 < α (j + 1))
    (hsecLL : |f (uAvg (j - 1)) - f (uAvg (j - 2))| ≤ α (j - 1) * |uAvg (j - 1) - uAvg (j - 2)|)
    (hsecL : |f (uAvg j) - f (uAvg (j - 1))| ≤ α j * |uAvg j - uAvg (j - 1)|)
    (hsecR : |f (uAvg (j + 1)) - f (uAvg j)| ≤ α (j + 1) * |uAvg (j + 1) - uAvg j|) :
    0 ≤ localAvgBlendSeq f α uAvg uPt j ∧
      localAvgBlendSeq f α uAvg uPt j ≤ alg1InterfaceBlendSeq dx uMin uMax f α uAvg uPt j ∧
      alg1InterfaceBlendSeq dx uMin uMax f α uAvg uPt j ≤
        alg1BlendSeq dx uMin uMax f α uAvg uPt j ∧
      alg1BlendSeq dx uMin uMax f α uAvg uPt j ≤ globalAvgBlendSeq uMin uMax f α uAvg uPt j := by
  have hidx1 : j - 1 - 1 = j - 2 := by omega
  have hidx2 : j - 1 + 1 = j := by omega
  have hsandL := alg1Cell_bounds_sandwich (dx := dx) (uMin := uMin) (uMax := uMax) (uPt := uPt)
    (k := j - 1) (by rwa [hidx1]) huL (by rwa [hidx2]) hαLL (by rwa [hidx2])
    (by rwa [hidx1]) (by rwa [hidx2])
  have hsandR := alg1Cell_bounds_sandwich (dx := dx) (uMin := uMin) (uMax := uMax) (uPt := uPt)
    huL huM huR hαL hαR hsecL hsecR
  have hloc_le_alg :
      localAvgBlendSeq f α uAvg uPt j ≤ alg1BlendSeq dx uMin uMax f α uAvg uPt j := by
    rw [localAvgBlendSeq_eq_twoSided, alg1BlendSeq_eq_twoSided]
    exact twoSidedAvgBlendCoeff_mono_bounds hαL.le hsandL.2.1 hsandL.2.2.1 hsandR.2.1 hsandR.2.2.1
  have halg_le_glob :
      alg1BlendSeq dx uMin uMax f α uAvg uPt j ≤ globalAvgBlendSeq uMin uMax f α uAvg uPt j := by
    rw [alg1BlendSeq_eq_twoSided, globalAvgBlendSeq_def, ← twoSidedAvgBlendCoeff_self]
    exact twoSidedAvgBlendCoeff_mono_bounds hαL.le hsandL.1 hsandL.2.2.2 hsandR.1 hsandR.2.2.2
  refine ⟨(localAvgBlendSeq_mem_Icc f hαL.le).1, ?_, ?_, halg_le_glob⟩
  · by_cases hs : IsSmoothCellProfile dx uAvg uPt (j - 1) ∧ IsSmoothCellProfile dx uAvg uPt j
    · rw [alg1InterfaceBlendSeq_of_smooth uMin uMax f hs.1 hs.2]
      exact le_trans hloc_le_alg halg_le_glob
    · rw [alg1InterfaceBlendSeq_of_not_smooth uMin uMax f hs]
  · by_cases hs : IsSmoothCellProfile dx uAvg uPt (j - 1) ∧ IsSmoothCellProfile dx uAvg uPt j
    · rw [alg1InterfaceBlendSeq_of_smooth uMin uMax f hs.1 hs.2,
        alg1BlendSeq_of_smooth uMin uMax f hs.1 hs.2]
    · rw [alg1InterfaceBlendSeq_of_not_smooth uMin uMax f hs]; exact hloc_le_alg
/-- Forward-Euler cell-average update with smooth-extrema-relaxed LMP blending `alg1BlendSeq`. -/
noncomputable def alg1AvgStep (dx uMin uMax : ℝ) (f : ℝ → ℝ) (lam : ℝ) (α uAvg uPt : ℤ → ℝ)
    (j : ℤ) : ℝ :=
  blendedAvgStep f lam α (alg1BlendSeq dx uMin uMax f α uAvg uPt) uAvg uPt j
/-- Forward-Euler point-value update with global residual blending `globalPtBlendLeftSeq` and
`globalPtBlendRightSeq`. -/
noncomputable def alg1PtStep (uMin uMax : ℝ) (f df : ℝ → ℝ) (lam : ℝ) (βL βR uAvg uPt : ℤ → ℝ)
    (j : ℤ) : ℝ :=
  blendedPtStep f df lam βL βR (globalPtBlendLeftSeq uMin uMax f df βL uAvg uPt)
    (globalPtBlendRightSeq uMin uMax f df βR uAvg uPt) uAvg uPt j
/-- Coupled forward-Euler BP-PAMPA evolution advancing `(uAvg, uPt)` simultaneously over one time
step with mesh ratio `lam = Δt / Δx`. -/
noncomputable def alg1Step (dx uMin uMax : ℝ) (f df : ℝ → ℝ) (lam : ℝ) (α βL βR : ℤ → ℝ)
    (u : (ℤ → ℝ) × (ℤ → ℝ)) : (ℤ → ℝ) × (ℤ → ℝ) :=
  (alg1AvgStep dx uMin uMax f lam α u.1 u.2, alg1PtStep uMin uMax f df lam βL βR u.1 u.2)
theorem alg1AvgStep_def (dx uMin uMax : ℝ) (f : ℝ → ℝ) (lam : ℝ) (α uAvg uPt : ℤ → ℝ) (j : ℤ) :
    alg1AvgStep dx uMin uMax f lam α uAvg uPt j =
      blendedAvgStep f lam α (alg1BlendSeq dx uMin uMax f α uAvg uPt) uAvg uPt j := rfl
theorem alg1PtStep_def (uMin uMax : ℝ) (f df : ℝ → ℝ) (lam : ℝ) (βL βR uAvg uPt : ℤ → ℝ)
    (j : ℤ) :
    alg1PtStep uMin uMax f df lam βL βR uAvg uPt j =
      blendedPtStep f df lam βL βR (globalPtBlendLeftSeq uMin uMax f df βL uAvg uPt)
        (globalPtBlendRightSeq uMin uMax f df βR uAvg uPt) uAvg uPt j := rfl
theorem alg1Step_def (dx uMin uMax : ℝ) (f df : ℝ → ℝ) (lam : ℝ) (α βL βR : ℤ → ℝ)
    (u : (ℤ → ℝ) × (ℤ → ℝ)) :
    alg1Step dx uMin uMax f df lam α βL βR u =
      (alg1AvgStep dx uMin uMax f lam α u.1 u.2,
        alg1PtStep uMin uMax f df lam βL βR u.1 u.2) := rfl
/-- Per-cell active-interval invariance: `alg1AvgStep` keeps every cell average inside its own
active bound `[alg1CellMin, alg1CellMax]` (`[uMin, uMax]` on smooth cells and
`[localCellMin, localCellMax]` on non-smooth cells). -/
theorem alg1AvgStep_mem_alg1CellIcc {dx uMin uMax lam : ℝ} {f : ℝ → ℝ} {α uAvg uPt : ℤ → ℝ}
    {j : ℤ} (hu : ∀ k : ℤ, uAvg k ∈ Set.Icc uMin uMax)
    (hα : ∀ k : ℤ, 0 < α k ∧ |f (uAvg k) - f (uAvg (k - 1))| ≤ α k * |uAvg k - uAvg (k - 1)|)
    (hlam : 0 ≤ lam) (hcfl : lam * (α j + α (j + 1)) ≤ 1) :
    alg1AvgStep dx uMin uMax f lam α uAvg uPt j ∈
      Set.Icc (alg1CellMin dx uMin f α uAvg uPt j) (alg1CellMax dx uMax f α uAvg uPt j) := by
  have hsand : ∀ k : ℤ, uMin ≤ alg1CellMin dx uMin f α uAvg uPt k ∧
      alg1CellMin dx uMin f α uAvg uPt k ≤ localCellMin f α uAvg k ∧
      localCellMax f α uAvg k ≤ alg1CellMax dx uMax f α uAvg uPt k ∧
      alg1CellMax dx uMax f α uAvg uPt k ≤ uMax :=
    fun k ↦ alg1Cell_bounds_sandwich (hu (k - 1)) (hu k) (hu (k + 1)) (hα k).1 (hα (k + 1)).1
      (hα k).2 (by simpa [add_sub_cancel_right] using (hα (k + 1)).2)
  have hstar_alg : ∀ k : ℤ,
      riemannIntermState f (α k) (uAvg (k - 1)) (uAvg k) ∈
        Set.Icc (alg1CellMin dx uMin f α uAvg uPt (k - 1))
          (alg1CellMax dx uMax f α uAvg uPt (k - 1)) ∧
      riemannIntermState f (α k) (uAvg (k - 1)) (uAvg k) ∈
        Set.Icc (alg1CellMin dx uMin f α uAvg uPt k)
          (alg1CellMax dx uMax f α uAvg uPt k) := fun k ↦ by
    have hpred := riemannIntermState_mem_pred_localCellIcc f α uAvg k
    have hcurr := riemannIntermState_left_mem_localCellIcc f α uAvg k
    exact ⟨⟨le_trans (hsand (k - 1)).2.1 hpred.1, le_trans hpred.2 (hsand (k - 1)).2.2.1⟩,
      ⟨le_trans (hsand k).2.1 hcurr.1, le_trans hcurr.2 (hsand k).2.2.1⟩⟩
  have hηL_mem : alg1BlendSeq dx uMin uMax f α uAvg uPt j ∈ Set.Icc 0 1 := by
    rw [alg1BlendSeq_eq_twoSided]
    exact twoSidedAvgBlendCoeff_mem_Icc (hα j).1.le (hstar_alg j).1 (hstar_alg j).2
  have hηR_mem : alg1BlendSeq dx uMin uMax f α uAvg uPt (j + 1) ∈ Set.Icc 0 1 := by
    rw [alg1BlendSeq_eq_twoSided]
    exact twoSidedAvgBlendCoeff_mem_Icc (hα (j + 1)).1.le (hstar_alg (j + 1)).1
      (hstar_alg (j + 1)).2
  have htildeL : avgIntermLeft f α (alg1BlendSeq dx uMin uMax f α uAvg uPt) uAvg uPt j ∈
      Set.Icc (alg1CellMin dx uMin f α uAvg uPt j) (alg1CellMax dx uMax f α uAvg uPt j) := by
    rw [avgIntermLeft_def]
    exact ((perturbed_mem_Icc_iff_le_twoSidedAvgBlendCoeff (hα j).1 (hstar_alg j).1
      (hstar_alg j).2 hηL_mem).mpr (le_of_eq (alg1BlendSeq_eq_twoSided _ _ _ _ _ _ _ _))).1
  have htildeR : avgIntermRight f α (alg1BlendSeq dx uMin uMax f α uAvg uPt) uAvg uPt j ∈
      Set.Icc (alg1CellMin dx uMin f α uAvg uPt j) (alg1CellMax dx uMax f α uAvg uPt j) := by
    have hR := ((perturbed_mem_Icc_iff_le_twoSidedAvgBlendCoeff (hα (j + 1)).1
      (hstar_alg (j + 1)).1 (hstar_alg (j + 1)).2 hηR_mem).mpr
        (le_of_eq (alg1BlendSeq_eq_twoSided _ _ _ _ _ _ _ _))).2
    rw [add_sub_cancel_right] at hR; rw [avgIntermRight_def]; exact hR
  have hu_alg : uAvg j ∈
      Set.Icc (alg1CellMin dx uMin f α uAvg uPt j) (alg1CellMax dx uMax f α uAvg uPt j) := by
    have hloc := uAvg_mem_localCellIcc f α uAvg j
    exact ⟨le_trans (hsand j).2.1 hloc.1, le_trans hloc.2 (hsand j).2.2.1⟩
  rw [alg1AvgStep_def, blendedAvgStep_eq_convex_comb f lam (ne_of_gt (hα j).1)
    (ne_of_gt (hα (j + 1)).1)]
  exact convex3_mem_Icc (by linarith) (mul_nonneg hlam (hα j).1.le)
    (mul_nonneg hlam (hα (j + 1)).1.le) (by ring) hu_alg htildeL htildeR
/-- **Full Coupled Forward-Euler BP-PAMPA Guarantees**: under global `[uMin, uMax]` bounds,
positive secant wave speeds, and CFL bounds $\lambda(\alpha_j + \alpha_{j+1}) \le 1$ and
$2\lambda(\beta_{L,j} + \beta_{R,j}) \le 1$, `alg1Step` simultaneously ensures:
1. global `[uMin, uMax]` preservation for all cell averages and all interface point values;
2. cell-local maximum principle `[localCellMin, localCellMax]` on every non-smooth cell;
3. relaxation of `alg1BlendSeq` and `alg1InterfaceBlendSeq` to `globalAvgBlendSeq` at interfaces
   between smooth cells; and
4. exact discrete telescoping conservation over any finite cell block `Finset.Icc a b`. -/
theorem alg1Step_guarantees {dx uMin uMax lam : ℝ} {f df : ℝ → ℝ} {α βL βR : ℤ → ℝ}
    {u : (ℤ → ℝ) × (ℤ → ℝ)}
    (hBounds : ∀ k : ℤ, u.1 k ∈ Set.Icc uMin uMax ∧ u.2 k ∈ Set.Icc uMin uMax)
    (hα : ∀ k : ℤ, 0 < α k ∧ |f (u.1 k) - f (u.1 (k - 1))| ≤ α k * |u.1 k - u.1 (k - 1)|)
    (hβL : ∀ k : ℤ, 0 < βL k ∧ |f (u.2 k) - f (u.1 (k - 1))| ≤ βL k * |u.2 k - u.1 (k - 1)|)
    (hβR : ∀ k : ℤ, 0 < βR k ∧ |f (u.1 k) - f (u.2 k)| ≤ βR k * |u.1 k - u.2 k|)
    (hlam : 0 ≤ lam) (hcflAvg : ∀ k : ℤ, lam * (α k + α (k + 1)) ≤ 1)
    (hcflPt : ∀ k : ℤ, 2 * lam * (βL k + βR k) ≤ 1) :
    (∀ j : ℤ, (alg1Step dx uMin uMax f df lam α βL βR u).1 j ∈ Set.Icc uMin uMax ∧
      (alg1Step dx uMin uMax f df lam α βL βR u).2 j ∈ Set.Icc uMin uMax) ∧
    (∀ j : ℤ, ¬IsSmoothCellProfile dx u.1 u.2 j →
      (alg1Step dx uMin uMax f df lam α βL βR u).1 j ∈
        Set.Icc (localCellMin f α u.1 j) (localCellMax f α u.1 j)) ∧
    (∀ j : ℤ, IsSmoothCellProfile dx u.1 u.2 (j - 1) → IsSmoothCellProfile dx u.1 u.2 j →
      alg1BlendSeq dx uMin uMax f α u.1 u.2 j = globalAvgBlendSeq uMin uMax f α u.1 u.2 j ∧
        alg1InterfaceBlendSeq dx uMin uMax f α u.1 u.2 j =
          globalAvgBlendSeq uMin uMax f α u.1 u.2 j) ∧
    (∀ a b : ℤ, a ≤ b →
      ∑ j ∈ Finset.Icc a b, (alg1Step dx uMin uMax f df lam α βL βR u).1 j =
        (∑ j ∈ Finset.Icc a b, u.1 j) -
          lam * (blendedFlux f α (alg1BlendSeq dx uMin uMax f α u.1 u.2) u.1 u.2 (b + 1) -
            blendedFlux f α (alg1BlendSeq dx uMin uMax f α u.1 u.2) u.1 u.2 a)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro j; rw [alg1Step_def]; dsimp only
    have hcell := alg1AvgStep_mem_alg1CellIcc (dx := dx) (uPt := u.2)
      (fun k ↦ (hBounds k).1) hα hlam (hcflAvg j)
    have hsand := alg1Cell_bounds_sandwich (dx := dx) (uMin := uMin) (uMax := uMax) (uPt := u.2)
      (hBounds (j - 1)).1 (hBounds j).1 (hBounds (j + 1)).1 (hα j).1 (hα (j + 1)).1
      (hα j).2 (by simpa [add_sub_cancel_right] using (hα (j + 1)).2)
    have hpt := (blendedPtStep_mem_Icc (df := df) (hBounds (j - 1)).1 (hBounds j).2 (hBounds j).1
      (hβL j).2 (hβR j).2 (hβL j).1 (hβR j).1 hlam (hcflPt j) rfl rfl).2.2
    exact ⟨⟨le_trans hsand.1 hcell.1, le_trans hcell.2 hsand.2.2.2⟩, hpt⟩
  · intro j hns; rw [alg1Step_def]; dsimp only
    have hcell := alg1AvgStep_mem_alg1CellIcc (dx := dx) (uPt := u.2)
      (fun k ↦ (hBounds k).1) hα hlam (hcflAvg j)
    rwa [alg1CellMin_of_not_smooth uMin f hns, alg1CellMax_of_not_smooth uMax f hns] at hcell
  · exact fun j hsL hsR ↦ ⟨alg1BlendSeq_of_smooth uMin uMax f hsL hsR,
      alg1InterfaceBlendSeq_of_smooth uMin uMax f hsL hsR⟩
  · intro a b hab; rw [alg1Step_def]; dsimp only
    exact sum_Icc_blendedAvgStep f lam α (alg1BlendSeq dx uMin uMax f α u.1 u.2) u.1 u.2 hab

/-! ### MOOD-Style Relaxed Global Maximum Principle -/

/-- MOOD-type relaxation tolerance $\max(10^{-4}, 10^{-3}(u_{\max} - u_{\min}))$ allowing small
high-order overshoots and undershoots near smooth global extrema. -/
noncomputable def relaxedGmpMargin (uMin uMax : ℝ) : ℝ :=
  max (10 ^ (-4 : ℤ) : ℝ) ((10 ^ (-3 : ℤ) : ℝ) * (uMax - uMin))
/-- Relaxed global lower bound $u_{\min} - \mathrm{relaxedGmpMargin}(u_{\min}, u_{\max})$. -/
noncomputable def relaxedGmpMin (uMin uMax : ℝ) : ℝ := uMin - relaxedGmpMargin uMin uMax
/-- Relaxed global upper bound $u_{\max} + \mathrm{relaxedGmpMargin}(u_{\min}, u_{\max})$. -/
noncomputable def relaxedGmpMax (uMin uMax : ℝ) : ℝ := uMax + relaxedGmpMargin uMin uMax
theorem relaxedGmpMargin_def (uMin uMax : ℝ) :
    relaxedGmpMargin uMin uMax =
      max (10 ^ (-4 : ℤ) : ℝ) ((10 ^ (-3 : ℤ) : ℝ) * (uMax - uMin)) := rfl
theorem relaxedGmpMin_def (uMin uMax : ℝ) :
    relaxedGmpMin uMin uMax = uMin - relaxedGmpMargin uMin uMax := rfl
theorem relaxedGmpMax_def (uMin uMax : ℝ) :
    relaxedGmpMax uMin uMax = uMax + relaxedGmpMargin uMin uMax := rfl
/-- Strict positivity `0 < relaxedGmpMargin uMin uMax`. -/
theorem relaxedGmpMargin_pos (uMin uMax : ℝ) : 0 < relaxedGmpMargin uMin uMax := by
  rw [relaxedGmpMargin_def]; exact lt_of_lt_of_le (by norm_num) (le_max_left _ _)
/-- Strict interior inclusion `[uMin, uMax] ⊆ (relaxedGmpMin uMin uMax, relaxedGmpMax uMin uMax)`.
-/
theorem icc_subset_relaxedGmpIoo (uMin uMax : ℝ) :
    Set.Icc uMin uMax ⊆ Set.Ioo (relaxedGmpMin uMin uMax) (relaxedGmpMax uMin uMax) := by
  intro u hu
  have hm := relaxedGmpMargin_pos uMin uMax
  rw [relaxedGmpMin_def, relaxedGmpMax_def]; exact ⟨by linarith [hu.1], by linarith [hu.2]⟩
/-- Closed-interval inclusion `[uMin, uMax] ⊆ [relaxedGmpMin uMin uMax, relaxedGmpMax uMin uMax]`.
-/
theorem icc_subset_relaxedGmpIcc (uMin uMax : ℝ) :
    Set.Icc uMin uMax ⊆ Set.Icc (relaxedGmpMin uMin uMax) (relaxedGmpMax uMin uMax) :=
  fun _u hu ↦ Set.Ioo_subset_Icc_self (icc_subset_relaxedGmpIoo uMin uMax hu)
/-- Jiang–Shu scalar benchmark relaxed bounds: `[0, 1]` relaxes to `[-1 / 1000, 1001 / 1000]`
(`[-0.001, 1.001]`). -/
theorem relaxedGmp_jiangShu :
    relaxedGmpMin 0 1 = -1 / 1000 ∧ relaxedGmpMax 0 1 = 1001 / 1000 := by
  norm_num [relaxedGmpMin_def, relaxedGmpMax_def, relaxedGmpMargin_def]
/-- Self-steepening Burgers benchmark relaxed bounds: `[-1, 2]` relaxes to
`[-1003 / 1000, 2003 / 1000]` (`[-1.003, 2.003]`). -/
theorem relaxedGmp_burgers :
    relaxedGmpMin (-1) 2 = -1003 / 1000 ∧ relaxedGmpMax (-1) 2 = 2003 / 1000 := by
  norm_num [relaxedGmpMin_def, relaxedGmpMax_def, relaxedGmpMargin_def]
/-- Under `relaxedGmpMin` and `relaxedGmpMax`, any intermediate state $u^* \in [u_{\min}, u_{\max}]$
whose high-order flux difference satisfies $|dF| \le \alpha \cdot \mathrm{relaxedGmpMargin}$
achieves exact unclipped third-order blending `globalAvgBlendCoeff = 1`. -/
theorem globalAvgBlendCoeff_relaxedGmp_eq_one {uMin uMax α uStar dF : ℝ} (hα : 0 < α)
    (hu : uStar ∈ Set.Icc uMin uMax) (hdF : |dF| ≤ α * relaxedGmpMargin uMin uMax) :
    globalAvgBlendCoeff (relaxedGmpMin uMin uMax) (relaxedGmpMax uMin uMax) α uStar dF = 1 := by
  rw [globalAvgBlendCoeff_def]; split_ifs with h0
  · rfl
  · have habs : 0 < |dF| := abs_pos.mpr h0
    rw [min_eq_left_iff, relaxedGmpMin_def, relaxedGmpMax_def]
    have hslack : relaxedGmpMargin uMin uMax ≤
        min (uMax + relaxedGmpMargin uMin uMax - uStar)
          (uStar - (uMin - relaxedGmpMargin uMin uMax)) :=
      le_min (by linarith [hu.2]) (by linarith [hu.1])
    calc (1 : ℝ) = |dF| / |dF| := (div_self (ne_of_gt habs)).symm
      _ ≤ (α * relaxedGmpMargin uMin uMax) / |dF| := div_le_div_of_nonneg_right hdF habs.le
      _ = (α / |dF|) * relaxedGmpMargin uMin uMax := by ring
      _ ≤ (α / |dF|) * min (uMax + relaxedGmpMargin uMin uMax - uStar)
            (uStar - (uMin - relaxedGmpMargin uMin uMax)) :=
        mul_le_mul_of_nonneg_left hslack (div_nonneg hα.le habs.le)
/-- Point-residual counterpart of `globalAvgBlendCoeff_relaxedGmp_eq_one`. -/
theorem globalPtBlendCoeff_relaxedGmp_eq_one {uMin uMax β uStar dPhi : ℝ} (hβ : 0 < β)
    (hu : uStar ∈ Set.Icc uMin uMax) (hdPhi : |dPhi| ≤ β * relaxedGmpMargin uMin uMax) :
    globalPtBlendCoeff (relaxedGmpMin uMin uMax) (relaxedGmpMax uMin uMax) β uStar dPhi = 1 := by
  rw [globalPtBlendCoeff_eq_globalAvgBlendCoeff]
  exact globalAvgBlendCoeff_relaxedGmp_eq_one hβ hu hdPhi
/-- Smooth quadratic profile $p(x) = 1 - \frac{1}{2000}(x + 1/2)^2$ attaining its peak $1$ inside
cell $I_{-1/2} = [-1, 0]$ at unit mesh spacing $\Delta x = 1$. -/
noncomputable def smoothPeakQuad (x : ℝ) : ℝ := 1 - (1 / 2000) * (x + 1 / 2) ^ 2
/-- Clamped cell-average sequence in `[0, 1]` matching `smoothPeakQuad` on cells `{-2, -1, 0, 1}`.
-/
noncomputable def smoothPeakAvg (k : ℤ) : ℝ :=
  1 - (1 / 2000) * ((((max (-2) (min 1 k) : ℤ) : ℝ) + 1) ^ 2 + 1 / 12)
/-- Clamped interface point-value sequence in `[0, 1]` matching `smoothPeakQuad` on nodes
`{-2, -1, 0, 1, 2}`. -/
noncomputable def smoothPeakPt (k : ℤ) : ℝ :=
  smoothPeakQuad ((max (-2) (min 2 k) : ℤ) : ℝ)
private noncomputable def smoothPeakQuadAvg (k : ℤ) : ℝ :=
  (∫ x in (k * (1 : ℝ))..(((k + 1 : ℤ) : ℝ) * 1), smoothPeakQuad x) / 1
private noncomputable def smoothPeakQuadPt (k : ℤ) : ℝ := smoothPeakQuad (k * (1 : ℝ))
private theorem smoothPeakQuadAvg_eq (k : ℤ) :
    smoothPeakQuadAvg k = 1 - (1 / 2000) * (((k : ℝ) + 1) ^ 2 + 1 / 12) := by
  unfold smoothPeakQuadAvg
  let F : ℝ → ℝ := fun x ↦ x - (1 / 6000) * (x + 1 / 2) ^ 3
  have hF : ∀ x ∈ Set.uIcc ((k : ℝ) * 1) (((k + 1 : ℤ) : ℝ) * 1),
      HasDerivAt F (smoothPeakQuad x) x := fun x _ ↦ by
    have hpow : HasDerivAt (fun t : ℝ ↦ (1 / 6000) * (t + 1 / 2) ^ 3)
        ((1 / 2000) * (x + 1 / 2) ^ 2) x :=
      ((((hasDerivAt_id x).add (hasDerivAt_const x (1 / 2 : ℝ))).pow 3).const_mul
        (1 / 6000 : ℝ)).congr_deriv (by dsimp; ring)
    exact ((hasDerivAt_id x).sub hpow).congr_deriv (by unfold smoothPeakQuad; ring)
  have hint : IntervalIntegrable smoothPeakQuad MeasureTheory.volume
      ((k : ℝ) * 1) (((k + 1 : ℤ) : ℝ) * 1) := by
    unfold smoothPeakQuad; exact Continuous.intervalIntegrable (by fun_prop) _ _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF hint]
  simp only [F]; push_cast; ring
/-- **Strict vs. Relaxed Global Maximum Principle at Smooth Extrema**:
1. On the smooth peak data `(smoothPeakAvg, smoothPeakPt)` at $\Delta x = 1$, all cell averages and
   point values lie in `[0, 1]` and both adjacent cells `-1` and `0` satisfy `IsSmoothCellProfile`
   (activating smooth extrema relaxation), yet strict GMP `[0, 1]` clips `globalAvgBlendSeq` and
   `alg1BlendSeq` at interface `0` to `1 / 2 < 1`, whereas relaxed GMP
   `[relaxedGmpMin 0 1, relaxedGmpMax 0 1]` yields exact third-order blending `= 1`.
2. Generally, for any data in `[uMin, uMax]`, relaxed GMP achieves `globalAvgBlendCoeff = 1`
   whenever $|dF_j| \le \alpha_j \cdot \mathrm{relaxedGmpMargin}(u_{\min}, u_{\max})$. -/
theorem remark_strict_vs_relaxed_gmp :
    ((∀ k : ℤ, smoothPeakAvg k ∈ Set.Icc (0 : ℝ) 1 ∧ smoothPeakPt k ∈ Set.Icc (0 : ℝ) 1) ∧
      IsSmoothCellProfile 1 smoothPeakAvg smoothPeakPt (-1) ∧
      IsSmoothCellProfile 1 smoothPeakAvg smoothPeakPt 0 ∧
      globalAvgBlendSeq 0 1 linearAdvectionFlux (fun _ ↦ 1) smoothPeakAvg smoothPeakPt 0 =
        1 / 2 ∧
      alg1BlendSeq 1 0 1 linearAdvectionFlux (fun _ ↦ 1) smoothPeakAvg smoothPeakPt 0 =
        1 / 2 ∧
      globalAvgBlendSeq (relaxedGmpMin 0 1) (relaxedGmpMax 0 1) linearAdvectionFlux (fun _ ↦ 1)
        smoothPeakAvg smoothPeakPt 0 = 1 ∧
      alg1BlendSeq 1 (relaxedGmpMin 0 1) (relaxedGmpMax 0 1) linearAdvectionFlux (fun _ ↦ 1)
        smoothPeakAvg smoothPeakPt 0 = 1) ∧
    (∀ (uMin uMax α uStar dF : ℝ), 0 < α → uStar ∈ Set.Icc uMin uMax →
      |dF| ≤ α * relaxedGmpMargin uMin uMax →
      globalAvgBlendCoeff (relaxedGmpMin uMin uMax) (relaxedGmpMax uMin uMax) α uStar dF = 1) := by
  refine ⟨?_, fun _ _ _ _ _ hα hu hdF ↦ globalAvgBlendCoeff_relaxedGmp_eq_one hα hu hdF⟩
  have hpQ : ∀ x : ℝ, smoothPeakQuad x = (-1 / 2000) * x ^ 2 + (-1 / 2000) * x + (7999 / 8000) :=
    fun x ↦ by unfold smoothPeakQuad; ring
  have hpara_eq : ∀ k : ℤ, -2 ≤ k → k ≤ 1 →
      pampaParabolic 1 smoothPeakAvg smoothPeakPt k =
        pampaParabolic 1 smoothPeakQuadAvg smoothPeakQuadPt k := fun k hk1 hk2 ↦ by
    ext x
    have ha : smoothPeakAvg k = smoothPeakQuadAvg k := by
      unfold smoothPeakAvg
      rw [show max (-2) (min 1 k) = k by omega, smoothPeakQuadAvg_eq]
    have hp0 : smoothPeakPt k = smoothPeakQuadPt k := by
      unfold smoothPeakPt smoothPeakQuadPt
      rw [show max (-2) (min 2 k) = k by omega, mul_one]
    have hp1 : smoothPeakPt (k + 1) = smoothPeakQuadPt (k + 1) := by
      unfold smoothPeakPt smoothPeakQuadPt
      rw [show max (-2) (min 2 (k + 1)) = k + 1 by omega, mul_one]
    rw [pampaParabolic_def, pampaParabolic_def, ha, hp0, hp1]
  have hs_m1 : IsSmoothCellProfile 1 smoothPeakAvg smoothPeakPt (-1) :=
    (isSmoothCellProfile_congr (hpara_eq (-1 - 1) (by omega) (by omega))
      (hpara_eq (-1) (by omega) (by omega)) (hpara_eq (-1 + 1) (by omega) (by omega))).mpr
      (isSmoothCellProfile_of_quadratic one_ne_zero (-1 / 2000) (-1 / 2000) (7999 / 8000) hpQ
        (uAvg := smoothPeakQuadAvg) (uPt := smoothPeakQuadPt) (fun _ ↦ rfl) (fun _ ↦ rfl) (-1))
  have hs_0 : IsSmoothCellProfile 1 smoothPeakAvg smoothPeakPt 0 :=
    (isSmoothCellProfile_congr (hpara_eq (0 - 1) (by omega) (by omega))
      (hpara_eq 0 (by omega) (by omega)) (hpara_eq (0 + 1) (by omega) (by omega))).mpr
      (isSmoothCellProfile_of_quadratic one_ne_zero (-1 / 2000) (-1 / 2000) (7999 / 8000) hpQ
        (uAvg := smoothPeakQuadAvg) (uPt := smoothPeakQuadPt) (fun _ ↦ rfl) (fun _ ↦ rfl) 0)
  have hbounds : ∀ k : ℤ,
      smoothPeakAvg k ∈ Set.Icc (0 : ℝ) 1 ∧ smoothPeakPt k ∈ Set.Icc (0 : ℝ) 1 := fun k ↦ by
    refine ⟨?_, ?_⟩
    · unfold smoothPeakAvg
      have hm1 : (-2 : ℝ) ≤ (max (-2) (min 1 k) : ℤ) := by
        exact_mod_cast (show -2 ≤ max (-2) (min 1 k) by omega)
      have hm2 : ((max (-2) (min 1 k) : ℤ) : ℝ) ≤ 1 := by
        exact_mod_cast (show max (-2) (min 1 k) ≤ 1 by omega)
      exact ⟨by nlinarith [sq_nonneg (((max (-2) (min 1 k) : ℤ) : ℝ) + 1)],
        by nlinarith [sq_nonneg (((max (-2) (min 1 k) : ℤ) : ℝ) + 1)]⟩
    · unfold smoothPeakPt smoothPeakQuad
      have hm1 : (-2 : ℝ) ≤ (max (-2) (min 2 k) : ℤ) := by
        exact_mod_cast (show -2 ≤ max (-2) (min 2 k) by omega)
      have hm2 : ((max (-2) (min 2 k) : ℤ) : ℝ) ≤ 2 := by
        exact_mod_cast (show max (-2) (min 2 k) ≤ 2 by omega)
      exact ⟨by nlinarith [sq_nonneg (((max (-2) (min 2 k) : ℤ) : ℝ) + 1 / 2)],
        by nlinarith [sq_nonneg (((max (-2) (min 2 k) : ℤ) : ℝ) + 1 / 2)]⟩
  have ha_m1 : smoothPeakAvg (-1) = 23999 / 24000 := by
    unfold smoothPeakAvg; rw [show max (-2) (min 1 (-1 : ℤ)) = -1 by omega]; norm_num
  have ha_0 : smoothPeakAvg 0 = 23987 / 24000 := by
    unfold smoothPeakAvg; rw [show max (-2) (min 1 (0 : ℤ)) = 0 by omega]; norm_num
  have hp_0 : smoothPeakPt 0 = 7999 / 8000 := by
    unfold smoothPeakPt smoothPeakQuad; rw [show max (-2) (min 2 (0 : ℤ)) = 0 by omega]; norm_num
  have hstar : riemannIntermState linearAdvectionFlux 1 (smoothPeakAvg ((0 : ℤ) - 1))
      (smoothPeakAvg 0) = 23999 / 24000 := by
    rw [riemannIntermState_def, linearAdvectionFlux_def, linearAdvectionFlux_def,
      show (0 : ℤ) - 1 = -1 by omega, ha_m1, ha_0]; norm_num
  have hdF : fluxDiff linearAdvectionFlux (fun _ ↦ 1) smoothPeakAvg smoothPeakPt 0 =
      -1 / 12000 := by
    rw [fluxDiff_def, llfFlux_def, linearAdvectionFlux_def, linearAdvectionFlux_def,
      linearAdvectionFlux_def, show (0 : ℤ) - 1 = -1 by omega, ha_m1, ha_0, hp_0]; norm_num
  have hstrict : globalAvgBlendSeq 0 1 linearAdvectionFlux (fun _ ↦ 1)
      smoothPeakAvg smoothPeakPt 0 = 1 / 2 := by
    rw [globalAvgBlendSeq_def, hstar, hdF, globalAvgBlendCoeff_def,
      ite_eq_right_iff.mpr fun h ↦ absurd h (by norm_num),
      abs_of_neg (by norm_num : (-1 / 12000 : ℝ) < 0),
      min_eq_left (by norm_num : (1 : ℝ) - 23999 / 24000 ≤ 23999 / 24000 - 0),
      min_eq_right (by norm_num)]
    norm_num
  have hrelax : globalAvgBlendSeq (relaxedGmpMin 0 1) (relaxedGmpMax 0 1) linearAdvectionFlux
      (fun _ ↦ 1) smoothPeakAvg smoothPeakPt 0 = 1 := by
    rw [globalAvgBlendSeq_def, hstar, hdF]
    refine globalAvgBlendCoeff_relaxedGmp_eq_one (by norm_num) ⟨by norm_num, by norm_num⟩ ?_
    rw [abs_of_neg (by norm_num : (-1 / 12000 : ℝ) < 0), relaxedGmpMargin_def,
      max_eq_right (by norm_num)]
    norm_num
  exact ⟨hbounds, hs_m1, hs_0, hstrict,
    by rw [alg1BlendSeq_of_smooth 0 1 linearAdvectionFlux hs_m1 hs_0, hstrict], hrelax,
    by rw [alg1BlendSeq_of_smooth (relaxedGmpMin 0 1) (relaxedGmpMax 0 1) linearAdvectionFlux
        hs_m1 hs_0, hrelax]⟩

/-! ### SSP-RK3 Multi-Stage Coupled PAMPA Bound Preservation and Conservation -/

private theorem shuOsherRK3_stage_one_eq {V : Type*} [AddCommGroup V] [Module ℝ V]
    (L : V → V) (dt : ℝ) (u₀ : V) :
    shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta L dt u₀ 1 = forwardEulerStep L dt u₀ := by
  have hsol := (ButcherTableau.isStageSolution_iff_forall.mp
    (shuOsherRK3Tableau_isStageSolution L dt u₀)) 1
  rw [Fin.sum_univ_three] at hsol
  simp only [Fin.isValue, Fin.val_zero, Fin.val_one, shuOsherRK3Tableau_matrix_one_zero,
    shuOsherRK3Tableau_matrix_of_le (le_refl (1 : Fin 3)),
    shuOsherRK3Tableau_matrix_of_le (show (1 : Fin 3) ≤ 2 by decide), one_smul, zero_smul, add_zero,
    shuOsherStages_zero] at hsol
  rw [← hsol, forwardEulerStep_apply]
private theorem shuOsherRK3_stage_two_eq {V : Type*} [AddCommGroup V] [Module ℝ V]
    (L : V → V) (dt : ℝ) (u₀ : V) :
    shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta L dt u₀ 2 =
      (3 / 4 : ℝ) • u₀ + (1 / 4 : ℝ) •
        forwardEulerStep L dt (shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta L dt u₀ 1) := by
  have h1 := shuOsherRK3_stage_one_eq L dt u₀; rw [forwardEulerStep_apply] at h1
  have hsol := (ButcherTableau.isStageSolution_iff_forall.mp
    (shuOsherRK3Tableau_isStageSolution L dt u₀)) 2
  rw [Fin.sum_univ_three] at hsol
  simp only [Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two,
    shuOsherRK3Tableau_matrix_two_zero, shuOsherRK3Tableau_matrix_two_one,
    shuOsherRK3Tableau_matrix_of_le (le_refl (2 : Fin 3)), zero_smul, add_zero,
    shuOsherStages_zero] at hsol
  rw [← hsol, forwardEulerStep_apply, h1]; module
private theorem shuOsherRK3_stage_three_eq {V : Type*} [AddCommGroup V] [Module ℝ V]
    (L : V → V) (dt : ℝ) (u₀ : V) :
    shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta L dt u₀ 3 =
      (1 / 3 : ℝ) • u₀ + (2 / 3 : ℝ) •
        forwardEulerStep L dt (shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta L dt u₀ 2) := by
  have hsol2 := (ButcherTableau.isStageSolution_iff_forall.mp
    (shuOsherRK3Tableau_isStageSolution L dt u₀)) 2
  rw [Fin.sum_univ_three] at hsol2
  simp only [Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two,
    shuOsherRK3Tableau_matrix_two_zero, shuOsherRK3Tableau_matrix_two_one,
    shuOsherRK3Tableau_matrix_of_le (le_refl (2 : Fin 3)), zero_smul, add_zero,
    shuOsherStages_zero] at hsol2
  have h3 := shuOsherStages_three_eq_stageOut L dt u₀
  rw [ButcherTableau.stageOut_apply, Fin.sum_univ_three] at h3
  simp only [Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, shuOsherRK3Tableau_weights_zero,
    shuOsherRK3Tableau_weights_one, shuOsherRK3Tableau_weights_two, shuOsherStages_zero] at h3
  rw [h3, forwardEulerStep_apply, ← hsol2]; module
/-- Convex-set invariance for 3-stage Shu–Osher SSP-RK3: any convex subset `S ⊆ V` preserved by
`forwardEulerStep L dt` contains all stages `0 ≤ i ≤ 3` of `shuOsherStages`. -/
theorem shuOsherRK3_mem_of_convex {V : Type*} [AddCommGroup V] [Module ℝ V] {S : Set V}
    {L : V → V} {dt : ℝ} {u₀ : V} (hconv : Convex ℝ S) (hu₀ : u₀ ∈ S)
    (hFE : ∀ u ∈ S, forwardEulerStep L dt u ∈ S) :
    ∀ i ≤ 3, shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta L dt u₀ i ∈ S := by
  have h0 : shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta L dt u₀ 0 ∈ S := by
    rwa [shuOsherStages_zero]
  have h1 : shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta L dt u₀ 1 ∈ S := by
    rw [shuOsherRK3_stage_one_eq]; exact hFE u₀ hu₀
  have h2 : shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta L dt u₀ 2 ∈ S := by
    rw [shuOsherRK3_stage_two_eq]; exact hconv hu₀ (hFE _ h1) (by norm_num) (by norm_num)
      (by norm_num)
  have h3 : shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta L dt u₀ 3 ∈ S := by
    rw [shuOsherRK3_stage_three_eq]; exact hconv hu₀ (hFE _ h2) (by norm_num) (by norm_num)
      (by norm_num)
  intro i hi; interval_cases i <;> assumption
/-- Semi-discrete coupled scalar BP-PAMPA spatial operator on `(ℤ → ℝ) × (ℤ → ℝ)` recomputing
local wave speeds via `ws`, smooth-extrema-relaxed LMP flux limiters, and global point-residual
limiters at each stage. -/
noncomputable def scalarPampaRhs (dx uMin uMax : ℝ) (f df : ℝ → ℝ) (ws : ℝ → ℝ → ℝ)
    (u : (ℤ → ℝ) × (ℤ → ℝ)) : (ℤ → ℝ) × (ℤ → ℝ) :=
  let α : ℤ → ℝ := fun j ↦ ws (u.1 (j - 1)) (u.1 j)
  let βL : ℤ → ℝ := fun j ↦ ws (u.1 (j - 1)) (u.2 j)
  let βR : ℤ → ℝ := fun j ↦ ws (u.2 j) (u.1 j)
  let η : ℤ → ℝ := alg1BlendSeq dx uMin uMax f α u.1 u.2
  (fun j ↦ -(blendedFlux f α η u.1 u.2 (j + 1) - blendedFlux f α η u.1 u.2 j) / dx,
    fun j ↦ -2 * (blendedResRight f df βL (globalPtBlendLeftSeq uMin uMax f df βL u.1 u.2)
        u.1 u.2 j +
      blendedResLeft f df βR (globalPtBlendRightSeq uMin uMax f df βR u.1 u.2) u.1 u.2 j) / dx)
theorem scalarPampaRhs_def (dx uMin uMax : ℝ) (f df : ℝ → ℝ) (ws : ℝ → ℝ → ℝ)
    (u : (ℤ → ℝ) × (ℤ → ℝ)) :
    scalarPampaRhs dx uMin uMax f df ws u =
      let α : ℤ → ℝ := fun j ↦ ws (u.1 (j - 1)) (u.1 j)
      let βL : ℤ → ℝ := fun j ↦ ws (u.1 (j - 1)) (u.2 j)
      let βR : ℤ → ℝ := fun j ↦ ws (u.2 j) (u.1 j)
      let η : ℤ → ℝ := alg1BlendSeq dx uMin uMax f α u.1 u.2
      (fun j ↦ -(blendedFlux f α η u.1 u.2 (j + 1) - blendedFlux f α η u.1 u.2 j) / dx,
        fun j ↦ -2 * (blendedResRight f df βL (globalPtBlendLeftSeq uMin uMax f df βL u.1 u.2)
            u.1 u.2 j +
          blendedResLeft f df βR (globalPtBlendRightSeq uMin uMax f df βR u.1 u.2) u.1 u.2 j) /
            dx) := rfl
/-- One `forwardEulerStep` of `scalarPampaRhs` with time step `dt` and mesh spacing `dx ≠ 0`
coincides with `alg1Step` at mesh ratio `lam = dt / dx`. -/
theorem forwardEulerStep_scalarPampaRhs_eq_alg1Step {dx : ℝ} (hdx : dx ≠ 0) (uMin uMax : ℝ)
    (f df : ℝ → ℝ) (ws : ℝ → ℝ → ℝ) (dt : ℝ) (u : (ℤ → ℝ) × (ℤ → ℝ)) :
    forwardEulerStep (scalarPampaRhs dx uMin uMax f df ws) dt u =
      alg1Step dx uMin uMax f df (dt / dx) (fun j ↦ ws (u.1 (j - 1)) (u.1 j))
        (fun j ↦ ws (u.1 (j - 1)) (u.2 j)) (fun j ↦ ws (u.2 j) (u.1 j)) u := by
  rw [forwardEulerStep_apply, scalarPampaRhs_def, alg1Step_def]; ext j
  · change u.1 j + dt * (-(blendedFlux f _ _ u.1 u.2 (j + 1) -
        blendedFlux f _ _ u.1 u.2 j) / dx) = alg1AvgStep dx uMin uMax f (dt / dx) _ u.1 u.2 j
    rw [alg1AvgStep_def, blendedAvgStep_def]; field_simp; ring
  · change u.2 j + dt * (-2 * (blendedResRight f df _ _ u.1 u.2 j +
        blendedResLeft f df _ _ u.1 u.2 j) / dx) =
        alg1PtStep uMin uMax f df (dt / dx) _ _ u.1 u.2 j
    rw [alg1PtStep_def, blendedPtStep_def]; field_simp; ring
private theorem convex_coupledBounds (uMin uMax : ℝ) :
    Convex ℝ {u : (ℤ → ℝ) × (ℤ → ℝ) |
      ∀ j : ℤ, u.1 j ∈ Set.Icc uMin uMax ∧ u.2 j ∈ Set.Icc uMin uMax} := by
  intro u hu v hv a b ha hb hab j
  change a * u.1 j + b * v.1 j ∈ Set.Icc uMin uMax ∧ a * u.2 j + b * v.2 j ∈ Set.Icc uMin uMax
  exact ⟨(convex_Icc uMin uMax) (hu j).1 (hv j).1 ha hb hab,
    (convex_Icc uMin uMax) (hu j).2 (hv j).2 ha hb hab⟩
private theorem forwardEuler_scalarPampaRhs_mem_Icc {dx dt uMin uMax L_max : ℝ} {f df : ℝ → ℝ}
    {ws : ℝ → ℝ → ℝ} {u : (ℤ → ℝ) × (ℤ → ℝ)}
    (hdx : 0 < dx) (hdt : 0 ≤ dt) (hcfl : 4 * (dt / dx) * L_max ≤ 1)
    (hws : ∀ a ∈ Set.Icc uMin uMax, ∀ b ∈ Set.Icc uMin uMax,
      0 < ws a b ∧ ws a b ≤ L_max ∧ |f b - f a| ≤ ws a b * |b - a|)
    (hu : ∀ j : ℤ, u.1 j ∈ Set.Icc uMin uMax ∧ u.2 j ∈ Set.Icc uMin uMax) :
    ∀ j : ℤ,
      (forwardEulerStep (scalarPampaRhs dx uMin uMax f df ws) dt u).1 j ∈ Set.Icc uMin uMax ∧
      (forwardEulerStep (scalarPampaRhs dx uMin uMax f df ws) dt u).2 j ∈ Set.Icc uMin uMax := by
  have hlam : 0 ≤ dt / dx := div_nonneg hdt hdx.le
  rw [forwardEulerStep_scalarPampaRhs_eq_alg1Step hdx.ne']
  refine (alg1Step_guarantees hu
    (fun k ↦ ⟨(hws _ (hu (k - 1)).1 _ (hu k).1).1, (hws _ (hu (k - 1)).1 _ (hu k).1).2.2⟩)
    (fun k ↦ ⟨(hws _ (hu (k - 1)).1 _ (hu k).2).1, (hws _ (hu (k - 1)).1 _ (hu k).2).2.2⟩)
    (fun k ↦ ⟨(hws _ (hu k).2 _ (hu k).1).1, (hws _ (hu k).2 _ (hu k).1).2.2⟩) hlam ?_ ?_).1
  · intro k; rw [add_sub_cancel_right]
    have h1 := (hws _ (hu (k - 1)).1 _ (hu k).1).2.1
    have h2 := (hws _ (hu k).1 _ (hu (k + 1)).1).2.1
    have hposL : 0 < L_max := lt_of_lt_of_le (hws _ (hu k).1 _ (hu k).1).1
      (hws _ (hu k).1 _ (hu k).1).2.1
    calc (dt / dx) * (ws (u.1 (k - 1)) (u.1 k) + ws (u.1 k) (u.1 (k + 1)))
      _ ≤ (dt / dx) * (2 * L_max) := mul_le_mul_of_nonneg_left (by linarith) hlam
      _ ≤ 4 * (dt / dx) * L_max := by linarith [mul_nonneg hlam hposL.le]
      _ ≤ 1 := hcfl
  · intro k; have h1 := (hws _ (hu (k - 1)).1 _ (hu k).2).2.1
    have h2 := (hws _ (hu k).2 _ (hu k).1).2.1
    calc 2 * (dt / dx) * (ws (u.1 (k - 1)) (u.2 k) + ws (u.2 k) (u.1 k))
      _ ≤ 2 * (dt / dx) * (2 * L_max) := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
      _ = 4 * (dt / dx) * L_max := by ring
      _ ≤ 1 := hcfl
/-- **SSP-RK3 Multi-Stage Coupled Bound Preservation**: under a positive secant wave speed `ws`
bounded above by `L_max` on `[uMin, uMax]` and CFL condition `4 * (dt / dx) * L_max ≤ 1`
(`0 < dx`, `0 ≤ dt`), all stages `0 ≤ i ≤ 3` of `shuOsherStages` keep both cell averages and
interface point values inside `[uMin, uMax]`. -/
theorem shuOsherRK3_scalarPampa_mem_Icc {dx dt uMin uMax L_max : ℝ} {f df : ℝ → ℝ}
    {ws : ℝ → ℝ → ℝ} {u₀ : (ℤ → ℝ) × (ℤ → ℝ)}
    (hdx : 0 < dx) (hdt : 0 ≤ dt) (hcfl : 4 * (dt / dx) * L_max ≤ 1)
    (hws : ∀ a ∈ Set.Icc uMin uMax, ∀ b ∈ Set.Icc uMin uMax,
      0 < ws a b ∧ ws a b ≤ L_max ∧ |f b - f a| ≤ ws a b * |b - a|)
    (hu₀ : ∀ j : ℤ, u₀.1 j ∈ Set.Icc uMin uMax ∧ u₀.2 j ∈ Set.Icc uMin uMax) :
    ∀ i ≤ 3, ∀ j : ℤ,
      (shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta
        (scalarPampaRhs dx uMin uMax f df ws) dt u₀ i).1 j ∈ Set.Icc uMin uMax ∧
      (shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta
        (scalarPampaRhs dx uMin uMax f df ws) dt u₀ i).2 j ∈ Set.Icc uMin uMax :=
  shuOsherRK3_mem_of_convex (convex_coupledBounds uMin uMax) hu₀
    (fun _ hu ↦ forwardEuler_scalarPampaRhs_mem_Icc hdx hdt hcfl hws hu)
private theorem isSmoothCellProfile_periodic {dx : ℝ} (hdx : dx ≠ 0) {uAvg uPt : ℤ → ℝ} {N : ℤ}
    (hAvg : ∀ k : ℤ, uAvg (k + N) = uAvg k) (hPt : ∀ k : ℤ, uPt (k + N) = uPt k) (j : ℤ) :
    IsSmoothCellProfile dx uAvg uPt (j + N) ↔ IsSmoothCellProfile dx uAvg uPt j := by
  have hpm1 : j + N - 1 = j - 1 + N := by omega
  have hpp1 : j + N + 1 = j + 1 + N := by omega
  have hpp2 : j + N + 2 = j + 2 + N := by omega
  have hdMid : pampaDerivMid dx uAvg uPt (j + N) = pampaDerivMid dx uAvg uPt j := by
    rw [pampaDerivMid_eq hdx, pampaDerivMid_eq hdx, hpp1, hPt (j + 1), hPt j]
  have hdL : pampaDerivLeft dx uAvg uPt (j + N) = pampaDerivLeft dx uAvg uPt j := by
    rw [pampaDerivLeft_eq hdx, pampaDerivLeft_eq hdx, hpp1, hPt j, hAvg j, hPt (j + 1)]
  have hdR : pampaDerivRight dx uAvg uPt (j + N) = pampaDerivRight dx uAvg uPt j := by
    rw [pampaDerivRight_eq hdx, pampaDerivRight_eq hdx, hpp1, hPt j, hAvg j, hPt (j + 1)]
  have hnMin : neighborDerivMin dx uAvg uPt (j + N) = neighborDerivMin dx uAvg uPt j := by
    rw [neighborDerivMin_eq hdx, neighborDerivMin_eq hdx, hpm1, hpp1, hpp2, hPt (j - 1),
      hAvg (j - 1), hPt j, hPt (j + 1), hAvg (j + 1), hPt (j + 2)]
  have hnMax : neighborDerivMax dx uAvg uPt (j + N) = neighborDerivMax dx uAvg uPt j := by
    rw [neighborDerivMax_eq hdx, neighborDerivMax_eq hdx, hpm1, hpp1, hpp2, hPt (j - 1),
      hAvg (j - 1), hPt j, hPt (j + 1), hAvg (j + 1), hPt (j + 2)]
  rw [isSmoothCellProfile_iff, isSmoothCellProfile_iff, smoothDetectLeft_def,
    smoothDetectRight_def, hdMid, hdL, hdR, hnMin, hnMax, ← smoothDetectLeft_def,
    ← smoothDetectRight_def]
private theorem alg1Step_ws_periodic {dx : ℝ} (hdx : dx ≠ 0) (uMin uMax lam : ℝ) (f df : ℝ → ℝ)
    (ws : ℝ → ℝ → ℝ) {u : (ℤ → ℝ) × (ℤ → ℝ)} {N : ℤ}
    (hper : ∀ k : ℤ, u.1 (k + N) = u.1 k ∧ u.2 (k + N) = u.2 k) :
    let α : ℤ → ℝ := fun j ↦ ws (u.1 (j - 1)) (u.1 j)
    let βL : ℤ → ℝ := fun j ↦ ws (u.1 (j - 1)) (u.2 j)
    let βR : ℤ → ℝ := fun j ↦ ws (u.2 j) (u.1 j)
    let η : ℤ → ℝ := alg1BlendSeq dx uMin uMax f α u.1 u.2
    (∀ k : ℤ, blendedFlux f α η u.1 u.2 (k + N) = blendedFlux f α η u.1 u.2 k) ∧
      (∀ k : ℤ, (alg1Step dx uMin uMax f df lam α βL βR u).1 (k + N) =
          (alg1Step dx uMin uMax f df lam α βL βR u).1 k ∧
        (alg1Step dx uMin uMax f df lam α βL βR u).2 (k + N) =
          (alg1Step dx uMin uMax f df lam α βL βR u).2 k) := by
  intro α βL βR η
  have hAvg : ∀ k : ℤ, u.1 (k + N) = u.1 k := fun k ↦ (hper k).1
  have hPt : ∀ k : ℤ, u.2 (k + N) = u.2 k := fun k ↦ (hper k).2
  have hα : ∀ k : ℤ, α (k + N) = α k := fun k ↦ by
    dsimp only [α]; rw [show k + N - 1 = k - 1 + N by omega, hAvg (k - 1), hAvg k]
  have hβL : ∀ k : ℤ, βL (k + N) = βL k := fun k ↦ by
    dsimp only [βL]; rw [show k + N - 1 = k - 1 + N by omega, hAvg (k - 1), hPt k]
  have hβR : ∀ k : ℤ, βR (k + N) = βR k := fun k ↦ by dsimp only [βR]; rw [hPt k, hAvg k]
  have hstar : ∀ k : ℤ, riemannIntermState f (α (k + N)) (u.1 (k + N - 1)) (u.1 (k + N)) =
      riemannIntermState f (α k) (u.1 (k - 1)) (u.1 k) := fun k ↦ by
    rw [show k + N - 1 = k - 1 + N by omega, hα k, hAvg (k - 1), hAvg k]
  have hlocMin : ∀ k : ℤ, localCellMin f α u.1 (k + N) = localCellMin f α u.1 k := fun k ↦ by
    have hs1 := hstar (k + 1)
    rw [add_sub_cancel_right, show k + 1 + N - 1 = k + N by omega] at hs1
    rw [localCellMin_def, localCellMin_def, hstar k, show k + N + 1 = k + 1 + N by omega, hs1,
      hAvg k]
  have hlocMax : ∀ k : ℤ, localCellMax f α u.1 (k + N) = localCellMax f α u.1 k := fun k ↦ by
    have hs1 := hstar (k + 1)
    rw [add_sub_cancel_right, show k + 1 + N - 1 = k + N by omega] at hs1
    rw [localCellMax_def, localCellMax_def, hstar k, show k + N + 1 = k + 1 + N by omega, hs1,
      hAvg k]
  have halgMin : ∀ k : ℤ, alg1CellMin dx uMin f α u.1 u.2 (k + N) =
      alg1CellMin dx uMin f α u.1 u.2 k := fun k ↦ by
    have hsm := isSmoothCellProfile_periodic hdx hAvg hPt k
    by_cases hs : IsSmoothCellProfile dx u.1 u.2 k
    · rw [alg1CellMin_of_smooth uMin f (hsm.mpr hs), alg1CellMin_of_smooth uMin f hs]
    · rw [alg1CellMin_of_not_smooth uMin f (mt hsm.mp hs), alg1CellMin_of_not_smooth uMin f hs,
        hlocMin k]
  have halgMax : ∀ k : ℤ, alg1CellMax dx uMax f α u.1 u.2 (k + N) =
      alg1CellMax dx uMax f α u.1 u.2 k := fun k ↦ by
    have hsm := isSmoothCellProfile_periodic hdx hAvg hPt k
    by_cases hs : IsSmoothCellProfile dx u.1 u.2 k
    · rw [alg1CellMax_of_smooth uMax f (hsm.mpr hs), alg1CellMax_of_smooth uMax f hs]
    · rw [alg1CellMax_of_not_smooth uMax f (mt hsm.mp hs), alg1CellMax_of_not_smooth uMax f hs,
        hlocMax k]
  have hdF : ∀ k : ℤ, fluxDiff f α u.1 u.2 (k + N) = fluxDiff f α u.1 u.2 k := fun k ↦ by
    rw [fluxDiff_def, fluxDiff_def, show k + N - 1 = k - 1 + N by omega, hPt k, hα k,
      hAvg (k - 1), hAvg k]
  have hη : ∀ k : ℤ, η (k + N) = η k := fun k ↦ by
    dsimp only [η]
    rw [alg1BlendSeq_eq_twoSided, alg1BlendSeq_eq_twoSided, hstar k, hdF k, hα k,
      halgMin k, halgMax k, show k + N - 1 = k - 1 + N by omega, halgMin (k - 1), halgMax (k - 1)]
  have hflux : ∀ k : ℤ, blendedFlux f α η u.1 u.2 (k + N) = blendedFlux f α η u.1 u.2 k :=
    fun k ↦ by
      rw [blendedFlux_def, blendedFlux_def, show k + N - 1 = k - 1 + N by omega, hα k,
        hAvg (k - 1), hAvg k, hη k, hdF k]
  have hresR : ∀ k : ℤ,
      resDiffRight f df βL u.1 u.2 (k + N) = resDiffRight f df βL u.1 u.2 k := fun k ↦ by
    rw [resDiffRight_def, resDiffRight_def, hoResRight_def, hoResRight_def,
      show k + N - 1 = k - 1 + N by omega, hPt (k - 1), hAvg (k - 1), hPt k, hβL k]
  have hresL : ∀ k : ℤ,
      resDiffLeft f df βR u.1 u.2 (k + N) = resDiffLeft f df βR u.1 u.2 k := fun k ↦ by
    rw [resDiffLeft_def, resDiffLeft_def, hoResLeft_def, hoResLeft_def,
      show k + N + 1 = k + 1 + N by omega, hPt k, hAvg k, hPt (k + 1), hβR k]
  refine ⟨hflux, fun k ↦ ?_⟩
  rw [alg1Step_def]; dsimp only; refine ⟨?_, ?_⟩
  · rw [alg1AvgStep_def, alg1AvgStep_def, blendedAvgStep_def, blendedAvgStep_def, hAvg k,
      show k + N + 1 = k + 1 + N by omega, hflux (k + 1), hflux k]
  · rw [alg1PtStep_def, alg1PtStep_def, blendedPtStep_def, blendedPtStep_def,
      blendedResRight_def, blendedResRight_def, blendedResLeft_def, blendedResLeft_def,
      globalPtBlendLeftSeq_def, globalPtBlendLeftSeq_def, globalPtBlendRightSeq_def,
      globalPtBlendRightSeq_def, ptRiemannLeft_def, ptRiemannLeft_def, ptRiemannRight_def,
      ptRiemannRight_def, show k + N - 1 = k - 1 + N by omega, hAvg (k - 1), hPt k, hAvg k,
      hβL k, hβR k, hresR k, hresL k]
/-- **SSP-RK3 Multi-Stage Coupled Bound Preservation and Periodic Mass Conservation**: for an
$N$-periodic initial profile $u_0$ ($N \ge 1$) in `[uMin, uMax]`, all stages `0 ≤ i ≤ 3` of
`shuOsherStages` remain $N$-periodic, stay inside `[uMin, uMax]`, and conserve discrete cell-average
mass $\sum_{j = a}^{a + N - 1} \bar{u}_{j+1/2}^{(i)}$ over every period window. -/
theorem shuOsherRK3_scalarPampa_conserved {dx dt uMin uMax L_max : ℝ} {f df : ℝ → ℝ}
    {ws : ℝ → ℝ → ℝ} {u₀ : (ℤ → ℝ) × (ℤ → ℝ)} {N : ℤ} (a : ℤ)
    (hN : 1 ≤ N) (hdx : 0 < dx) (hdt : 0 ≤ dt) (hcfl : 4 * (dt / dx) * L_max ≤ 1)
    (hws : ∀ x ∈ Set.Icc uMin uMax, ∀ y ∈ Set.Icc uMin uMax,
      0 < ws x y ∧ ws x y ≤ L_max ∧ |f y - f x| ≤ ws x y * |y - x|)
    (hu₀ : ∀ j : ℤ, u₀.1 j ∈ Set.Icc uMin uMax ∧ u₀.2 j ∈ Set.Icc uMin uMax)
    (hper₀ : ∀ j : ℤ, u₀.1 (j + N) = u₀.1 j ∧ u₀.2 (j + N) = u₀.2 j) :
    ∀ i ≤ 3,
      (∀ j : ℤ, (shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta
          (scalarPampaRhs dx uMin uMax f df ws) dt u₀ i).1 j ∈ Set.Icc uMin uMax ∧
        (shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta
          (scalarPampaRhs dx uMin uMax f df ws) dt u₀ i).2 j ∈ Set.Icc uMin uMax) ∧
      (∀ j : ℤ, (shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta
          (scalarPampaRhs dx uMin uMax f df ws) dt u₀ i).1 (j + N) =
          (shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta
            (scalarPampaRhs dx uMin uMax f df ws) dt u₀ i).1 j ∧
        (shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta
          (scalarPampaRhs dx uMin uMax f df ws) dt u₀ i).2 (j + N) =
          (shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta
            (scalarPampaRhs dx uMin uMax f df ws) dt u₀ i).2 j) ∧
      ∑ j ∈ Finset.Icc a (a + N - 1), (shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta
          (scalarPampaRhs dx uMin uMax f df ws) dt u₀ i).1 j =
        ∑ j ∈ Finset.Icc a (a + N - 1), u₀.1 j := by
  let S : Set ((ℤ → ℝ) × (ℤ → ℝ)) :=
    {u | (∀ j : ℤ, u.1 j ∈ Set.Icc uMin uMax ∧ u.2 j ∈ Set.Icc uMin uMax) ∧
      (∀ j : ℤ, u.1 (j + N) = u.1 j ∧ u.2 (j + N) = u.2 j) ∧
      ∑ j ∈ Finset.Icc a (a + N - 1), u.1 j = ∑ j ∈ Finset.Icc a (a + N - 1), u₀.1 j}
  have hconv : Convex ℝ S := by
    rintro u ⟨hub, hup, hum⟩ v ⟨hvb, hvp, hvm⟩ c₀ c₁ hc₀ hc₁ hsum
    refine ⟨convex_coupledBounds uMin uMax hub hvb hc₀ hc₁ hsum, fun j ↦ ?_, ?_⟩
    · change c₀ * u.1 (j + N) + c₁ * v.1 (j + N) = c₀ * u.1 j + c₁ * v.1 j ∧
        c₀ * u.2 (j + N) + c₁ * v.2 (j + N) = c₀ * u.2 j + c₁ * v.2 j
      rw [(hup j).1, (hvp j).1, (hup j).2, (hvp j).2]; exact ⟨rfl, rfl⟩
    · have hlin : ∑ j ∈ Finset.Icc a (a + N - 1), (c₀ • u + c₁ • v).1 j =
          c₀ * (∑ j ∈ Finset.Icc a (a + N - 1), u.1 j) +
            c₁ * (∑ j ∈ Finset.Icc a (a + N - 1), v.1 j) := by
        change ∑ j ∈ Finset.Icc a (a + N - 1), (c₀ * u.1 j + c₁ * v.1 j) = _
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      rw [hlin, hum, hvm, ← add_mul, hsum, one_mul]
  refine shuOsherRK3_mem_of_convex hconv ⟨hu₀, hper₀, rfl⟩ ?_
  rintro u ⟨hub, hup, hum⟩
  have hper_step := alg1Step_ws_periodic hdx.ne' uMin uMax (dt / dx) f df ws hup
  refine ⟨forwardEuler_scalarPampaRhs_mem_Icc (df := df) hdx hdt hcfl hws hub, ?_, ?_⟩
  · rw [forwardEulerStep_scalarPampaRhs_eq_alg1Step hdx.ne']; exact hper_step.2
  · rw [forwardEulerStep_scalarPampaRhs_eq_alg1Step hdx.ne', alg1Step_def]; dsimp only
    have hsum : ∑ j ∈ Finset.Icc a (a + N - 1),
        alg1AvgStep dx uMin uMax f (dt / dx) (fun j ↦ ws (u.1 (j - 1)) (u.1 j)) u.1 u.2 j =
        ∑ j ∈ Finset.Icc a (a + N - 1), u.1 j :=
      sum_Icc_blendedAvgStep_eq_of_flux_eq f (dt / dx) _ _ u.1 u.2 (by omega)
        (by rw [show a + N - 1 + 1 = a + N by omega]; exact hper_step.1 a)
    rw [hsum, hum]
/-- Strictly positive local interval wave speed
$\max(1/10, \mathrm{intervalWaveSpeed}(\mathrm{buckleyLeverettDeriv}, a, b))$ for the non-convex
Buckley–Leverett equation. -/
noncomputable def buckleyLeverettLocalWaveSpeed (a b : ℝ) : ℝ :=
  max (1 / 10) (intervalWaveSpeed buckleyLeverettDeriv a b)
/-- Discontinuous 200-periodic square-wave initial state in `[0, 1]` on a 200-cell uniform mesh of
`[-1, 1]` ($\Delta x = 1/100$) for the Buckley–Leverett benchmark. -/
def buckleyLeverettBenchInit : (ℤ → ℝ) × (ℤ → ℝ) :=
  (fun j ↦ if j % 200 < 50 then 1 else 0, fun j ↦ if j % 200 ≤ 50 then 1 else 0)
/-- **End-to-End Non-Convex Buckley–Leverett SSP-RK3 Benchmark**: with state-dependent local wave
speed `buckleyLeverettLocalWaveSpeed`, mesh spacing $\Delta x = 1/100$, CFL $0.2$ time step
$\Delta t = 1/1500$ ($L_{\max} = 3$), and non-constant 200-periodic discontinuous initial data
`buckleyLeverettBenchInit` in `[0, 1]`, all three stages of `shuOsherStages` keep cell averages and
point values in `[0, 1]`, remain 200-periodic, and conserve exact discrete mass over `[0, 199]`. -/
theorem buckleyLeverett_sspRK3_benchmark :
    buckleyLeverettBenchInit.1 0 ≠ buckleyLeverettBenchInit.1 100 ∧
    ∀ i ≤ 3,
      (∀ j : ℤ, (shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta
          (scalarPampaRhs (1 / 100) 0 1 buckleyLeverettFlux buckleyLeverettDeriv
            buckleyLeverettLocalWaveSpeed) (1 / 1500) buckleyLeverettBenchInit i).1 j ∈
          Set.Icc (0 : ℝ) 1 ∧
        (shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta
          (scalarPampaRhs (1 / 100) 0 1 buckleyLeverettFlux buckleyLeverettDeriv
            buckleyLeverettLocalWaveSpeed) (1 / 1500) buckleyLeverettBenchInit i).2 j ∈
          Set.Icc (0 : ℝ) 1) ∧
      (∀ j : ℤ, (shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta
          (scalarPampaRhs (1 / 100) 0 1 buckleyLeverettFlux buckleyLeverettDeriv
            buckleyLeverettLocalWaveSpeed) (1 / 1500) buckleyLeverettBenchInit i).1 (j + 200) =
          (shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta
            (scalarPampaRhs (1 / 100) 0 1 buckleyLeverettFlux buckleyLeverettDeriv
              buckleyLeverettLocalWaveSpeed) (1 / 1500) buckleyLeverettBenchInit i).1 j ∧
        (shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta
          (scalarPampaRhs (1 / 100) 0 1 buckleyLeverettFlux buckleyLeverettDeriv
            buckleyLeverettLocalWaveSpeed) (1 / 1500) buckleyLeverettBenchInit i).2 (j + 200) =
          (shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta
            (scalarPampaRhs (1 / 100) 0 1 buckleyLeverettFlux buckleyLeverettDeriv
              buckleyLeverettLocalWaveSpeed) (1 / 1500) buckleyLeverettBenchInit i).2 j) ∧
      ∑ j ∈ Finset.Icc (0 : ℤ) 199, (shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta
          (scalarPampaRhs (1 / 100) 0 1 buckleyLeverettFlux buckleyLeverettDeriv
            buckleyLeverettLocalWaveSpeed) (1 / 1500) buckleyLeverettBenchInit i).1 j =
        ∑ j ∈ Finset.Icc (0 : ℤ) 199, buckleyLeverettBenchInit.1 j := by
  refine ⟨by norm_num [buckleyLeverettBenchInit], ?_⟩
  have hws : ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1,
      0 < buckleyLeverettLocalWaveSpeed x y ∧ buckleyLeverettLocalWaveSpeed x y ≤ 3 ∧
        |buckleyLeverettFlux y - buckleyLeverettFlux x| ≤
          buckleyLeverettLocalWaveSpeed x y * |y - x| := by
    intro x _ y _; unfold buckleyLeverettLocalWaveSpeed
    have hbdd : BddAbove ((fun u ↦ |buckleyLeverettDeriv u|) '' Set.uIcc x y) :=
      ⟨3, by rintro _ ⟨u, _, rfl⟩; exact abs_buckleyLeverettDeriv_le_three u⟩
    have hiws_le : intervalWaveSpeed buckleyLeverettDeriv x y ≤ 3 := by
      rw [intervalWaveSpeed_def]
      refine csSup_le ⟨|buckleyLeverettDeriv x|, ⟨x, Set.left_mem_uIcc, rfl⟩⟩ ?_
      rintro _ ⟨u, _, rfl⟩; exact abs_buckleyLeverettDeriv_le_three u
    have hsec := abs_sub_le_intervalWaveSpeed_mul (fun u _ ↦ hasDerivAt_buckleyLeverettFlux u) hbdd
    exact ⟨lt_of_lt_of_le (by norm_num) (le_max_left _ _), max_le (by norm_num) hiws_le,
      le_trans hsec (mul_le_mul_of_nonneg_right (le_max_right _ _) (abs_nonneg _))⟩
  have hu₀ : ∀ j : ℤ, buckleyLeverettBenchInit.1 j ∈ Set.Icc (0 : ℝ) 1 ∧
      buckleyLeverettBenchInit.2 j ∈ Set.Icc (0 : ℝ) 1 := fun j ↦ by
    dsimp only [buckleyLeverettBenchInit]
    exact ⟨by split_ifs <;> constructor <;> norm_num, by split_ifs <;> constructor <;> norm_num⟩
  have hper₀ : ∀ j : ℤ, buckleyLeverettBenchInit.1 (j + 200) = buckleyLeverettBenchInit.1 j ∧
      buckleyLeverettBenchInit.2 (j + 200) = buckleyLeverettBenchInit.2 j := fun j ↦ by
    dsimp only [buckleyLeverettBenchInit]; simp only [show (j + 200) % 200 = j % 200 by omega,
      and_self]
  simpa using shuOsherRK3_scalarPampa_conserved (L_max := 3) (N := 200) 0
    (by omega) (by norm_num) (by norm_num) (by norm_num) hws hu₀ hper₀

end Papers.arxiv_2410_14292
