module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Milan Jirasek, Martin Horak, Emma La Malfa
   Ribolla, Chiara Bonvissuto, "Shear-flexible geometrically exact beam element based on finite
   differences", arXiv:2410.04915 (v2), https://arxiv.org/abs/2410.04915v2, DOI:
   https://doi.org/10.1016/j.cma.2024.117671. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2410_04915.ZieglerBuckling

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Topology.Order.Basic

/-!
# Ziegler-Engesser Critical Buckling Loads, Asymptotics, and Model Ordering

Analytical compressive buckling loads, critical strains, stocky-column bifurcation cutoffs,
asymptotic limits, and cross-model ordering inequalities for axially loaded planar Ziegler columns
under standard Lean axioms for Milan Jirásek, Martin Horák, Emma La Malfa Ribolla, and Chiara
Bonvissuto, *Shear-flexible geometrically exact beam element based on finite differences*
(`arXiv:2410.04915v2`).

## Main declarations (`namespace Papers.arxiv_2410_04915`)

* **Unified Ziegler buckling equation and fundamental-mode bifurcation**:
  `zieglerBucklingEq_bounds`, `zieglerWavenumber_eq_pi_div_iff`,
  `zieglerCompressiveBifurcation_iff_bucklingEq`.
* **Quadratic roots, Ziegler-Engesser critical load/strain, and stocky cutoff**:
  `zieglerCritLoad`, `zieglerUpperRoot`, `zieglerCritStrain`, `engesserCritLoad`,
  `zieglerCritLoad_and_strain_slenderness`, `zieglerBucklingEq_roots_iff`,
  `zieglerDiscriminant_nonneg_iff`.
* **Special cases and asymptotic limits**:
  `zieglerCritStrain_unitGamma`, `zieglerCritStrain_tendsto_slender`,
  `zieglerCritStrain_tendsto_stocky`, `zieglerCritLoad_tendsto_kirchhoff`,
  `zieglerCritStrain_tendsto_kirchhoff`, `engesserCritLoad_eq_root_iff`,
  `zieglerCritLoad_tendsto_engesser`.
* **Strict cross-model critical-strain ordering and clamped rectangular benchmark**:
  `zieglerCritLoad_lt_reissnerCritLoad_iff`, `ziegler_reissner_euler_kirchhoff_ordering`,
  `table5_clampedColumn_ordering`.

## Source correspondence

* Appendix C.3 (`\label{eq:kk}`, lines 3616–3748): unified
  buckling condition `k = π / L_b`, quadratic root pair, compressive critical load `P_{Zc}` and
  strain `ε_{Zc}`, discriminant cutoff `s ≥ π √(4 - 1 / Γ)`, unit-`Γ` formula, slender/stocky
  asymptotics, Kirchhoff `GA_s → ∞` limit, and Engesser `EA → ∞` inextensible limit.
* Section 5.1 (`\label{sec:ex6.1}`, Table 5, lines 1796–1866):
  clamped-clamped isotropic rectangular column with `ν = 1 / 4` (`Γ = 1 / 3`) and depth-to-span
  ratios `h / L = 1 / 6` (`s^2 = 108`) and `h / L = 1 / 12` (`s^2 = 432`), verifying
  `0 < ε_{Zc} < ε_{Rc} < π^2 / s^2 < ε_K < 1 / 2`.

## Formalization Notes

None.
-/

public section
noncomputable section
namespace Papers.arxiv_2410_04915

open Set Filter Topology
open Real (cos sin sqrt)

/-! ### Unified Ziegler buckling equation and fundamental-mode bifurcation -/

/-- Any real root `P` of the Ziegler buckling equation
`(1 / GA_s + 1 / P_E) (1 - P / EA) P = 1` automatically lies in the oscillatory compressive
regime `0 < P < EA` and `(1 - P / EA) P < GA_s`. -/
theorem zieglerBucklingEq_bounds {S : SectionStiffness} (hS : S.IsPositive)
    {Lb P : ℝ} (hLb : 0 < Lb)
    (heq : (1 / S.shear + 1 / eulerBucklingLoad S.bending Lb) * (1 - P / S.axial) * P = 1) :
    0 < P ∧ P < S.axial ∧ (1 - P / S.axial) * P < S.shear := by
  have hEA := S.axial_pos hS; have hGA := S.shear_pos hS
  have hPE := eulerBucklingLoad_pos (S.bending_pos hS) hLb
  set q := (1 - P / S.axial) * P
  set c := 1 / S.shear + 1 / eulerBucklingLoad S.bending Lb
  have hc_pos : 0 < c := by positivity
  have hcq : c * q = 1 := by dsimp only [c, q]; linarith [heq]
  have hq_pos : 0 < q := by
    by_contra! hle; linarith [mul_nonpos_of_nonneg_of_nonpos hc_pos.le hle, hcq]
  have hP_pos : 0 < P := by
    by_contra! hle
    have hlam : 0 ≤ 1 - P / S.axial := by linarith [div_nonpos_of_nonpos_of_nonneg hle hEA.le]
    have hq_le : q ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hlam hle
    linarith [hq_pos]
  have hP_ax : P < S.axial := by
    by_contra! hge
    have hlam : 1 - P / S.axial ≤ 0 := sub_nonpos.mpr ((one_le_div hEA).mpr hge)
    linarith [mul_nonpos_of_nonpos_of_nonneg hlam hP_pos.le, hq_pos]
  have hq_sh : q < S.shear := by
    have hsum : q / S.shear + q / eulerBucklingLoad S.bending Lb = 1 := by
      calc q / S.shear + q / eulerBucklingLoad S.bending Lb = c * q := by dsimp only [c]; ring
        _ = 1 := hcq
    exact (div_lt_one hGA).mp (by linarith [div_pos hq_pos hPE])
  exact ⟨hP_pos, hP_ax, hq_sh⟩

/-- Equivalence of the fundamental wavenumber condition `k = π / L_b` with the Ziegler algebraic
buckling equation `(1 / GA_s + 1 / P_E) (1 - P / EA) P = 1`. -/
theorem zieglerWavenumber_eq_pi_div_iff {S : SectionStiffness} (hS : S.IsPositive)
    {Lb : ℝ} (hLb : 0 < Lb) (P : ℝ) :
    zieglerWavenumber S P = Real.pi / Lb ↔
      (1 / S.shear + 1 / eulerBucklingLoad S.bending Lb) * (1 - P / S.axial) * P = 1 := by
  have hEI := S.bending_pos hS; have hGA := S.shear_pos hS
  have hPE := eulerBucklingLoad_pos hEI hLb
  have hpi_Lb : 0 < Real.pi / Lb := div_pos Real.pi_pos hLb
  set q := (1 - P / S.axial) * P
  refine ⟨fun hk ↦ ?_, fun heq ↦ ?_⟩
  · set R := (P / S.bending) * (1 - P / S.axial) / (1 - q / S.shear)
    have hsqrt : sqrt R = Real.pi / Lb := by rw [← hk, zieglerWavenumber_def]
    have hR_pos : 0 < R := Real.sqrt_pos.mp (hsqrt ▸ hpi_Lb)
    have hnum_eq : (P / S.bending) * (1 - P / S.axial) = q / S.bending := by
      dsimp only [q]; ring
    have hden_pos : 0 < 1 - q / S.shear := by
      by_contra! hle
      have hq_pos : 0 < q := hGA.trans_le ((one_le_div hGA).mp (by linarith))
      have hR_le : R ≤ 0 := by
        dsimp only [R]; rw [hnum_eq]
        exact div_nonpos_of_nonneg_of_nonpos (div_pos hq_pos hEI).le hle
      linarith
    have hR_sq : R = (Real.pi / Lb) ^ 2 := by rw [← hsqrt, Real.sq_sqrt hR_pos.le]
    have hPE_eq : eulerBucklingLoad S.bending Lb = S.bending * (Real.pi / Lb) ^ 2 := by
      rw [eulerBucklingLoad_def]; ring
    have hq_eq : q = eulerBucklingLoad S.bending Lb * (1 - q / S.shear) := by
      have h1 : (q / S.bending) / (1 - q / S.shear) = (Real.pi / Lb) ^ 2 := by
        rw [← hnum_eq]; exact hR_sq
      rw [div_eq_iff hden_pos.ne'] at h1
      have h2 := congrArg (S.bending * ·) h1
      rw [mul_div_cancel₀ _ hEI.ne'] at h2
      calc q = S.bending * ((Real.pi / Lb) ^ 2 * (1 - q / S.shear)) := h2
        _ = eulerBucklingLoad S.bending Lb * (1 - q / S.shear) := by rw [hPE_eq]; ring
    have hdiv := congrArg (· / eulerBucklingLoad S.bending Lb) hq_eq
    rw [mul_div_cancel_left₀ _ hPE.ne'] at hdiv
    calc (1 / S.shear + 1 / eulerBucklingLoad S.bending Lb) * (1 - P / S.axial) * P
        = q / S.shear + q / eulerBucklingLoad S.bending Lb := by dsimp only [q]; ring
      _ = 1 := by linarith
  · obtain ⟨hP, hP_ax, hP_sh⟩ := zieglerBucklingEq_bounds hS hLb heq
    obtain ⟨hk_pos, hk_sq, _⟩ := zieglerWavenumber_pos_and_sq hS hP hP_ax hP_sh
    set k := zieglerWavenumber S P
    have hq_pos : 0 < q := mul_pos (sub_pos.mpr ((div_lt_one (S.axial_pos hS)).mpr hP_ax)) hP
    have hden_eq : 1 - q / S.shear = q / eulerBucklingLoad S.bending Lb := by
      have hsum : q / S.shear + q / eulerBucklingLoad S.bending Lb = 1 := by
        calc q / S.shear + q / eulerBucklingLoad S.bending Lb
            = (1 / S.shear + 1 / eulerBucklingLoad S.bending Lb) * (1 - P / S.axial) * P := by
                dsimp only [q]; ring
          _ = 1 := heq
      linarith
    have hk_sq_eq : k ^ 2 = (Real.pi / Lb) ^ 2 := by
      have h1 : S.bending * k ^ 2 = eulerBucklingLoad S.bending Lb := by
        calc S.bending * k ^ 2 = q / (1 - q / S.shear) := hk_sq
          _ = q / (q / eulerBucklingLoad S.bending Lb) := by rw [hden_eq]
          _ = eulerBucklingLoad S.bending Lb := by field_simp [hq_pos.ne', hPE.ne']
      rw [eulerBucklingLoad_def] at h1
      have h2 : S.bending * (k ^ 2 - (Real.pi / Lb) ^ 2) = 0 := by
        linarith [h1, show S.bending * Real.pi ^ 2 / Lb ^ 2 = S.bending * (Real.pi / Lb) ^ 2 by
          ring]
      linarith [(mul_eq_zero.mp h2).resolve_left hEI.ne']
    nlinarith [hk_pos, hpi_Lb, hk_sq_eq]

/-- Unified fundamental-mode compressive bifurcation characterization for the Ziegler model
(`0 < P < EA`, `(1 - P / EA) P < GA_s`): on `(0, π L / L_b]`, nontrivial linearized perturbations
exist if and only if `(1 / GA_s + 1 / P_E(L_b)) (1 - P / EA) P = 1` with `L_b = 2 L`
(clamped-free), `L_b = L` (simply supported), and `L_b = L / 2` (clamped-clamped). -/
theorem zieglerCompressiveBifurcation_iff_bucklingEq {S : SectionStiffness} (hS : S.IsPositive)
    {L P : ℝ} (hL : 0 < L) (hP : 0 < P) (hP_ax : P < S.axial)
    (hP_sh : (1 - P / S.axial) * P < S.shear) :
    let k := zieglerWavenumber S P
    (k * L ≤ Real.pi / 2 →
      ((∃ δZab δMab : ℝ, ∃ δxs δzs δφ : ℝ → ℝ,
          DifferentiableOn ℝ δxs (Icc 0 L) ∧ DifferentiableOn ℝ δzs (Icc 0 L) ∧
          ContDiffOn ℝ 2 δφ (Icc 0 L) ∧ ZieglerLinearizedODE S L P δZab δMab δxs δzs δφ ∧
          LinearClampedFreeBC L P δZab δMab δxs δzs δφ ∧
          ∃ ξ ∈ Icc 0 L, δxs ξ ≠ 0 ∨ δzs ξ ≠ 0 ∨ δφ ξ ≠ 0) ↔
        (1 / S.shear + 1 / eulerBucklingLoad S.bending (2 * L)) * (1 - P / S.axial) * P = 1)) ∧
    (k * L ≤ Real.pi →
      ((∃ δZab δMab : ℝ, ∃ δxs δzs δφ : ℝ → ℝ,
          DifferentiableOn ℝ δxs (Icc 0 L) ∧ DifferentiableOn ℝ δzs (Icc 0 L) ∧
          ContDiffOn ℝ 2 δφ (Icc 0 L) ∧ ZieglerLinearizedODE S L P δZab δMab δxs δzs δφ ∧
          LinearSimplySupportedBC L δZab δMab δxs δzs ∧
          ∃ ξ ∈ Icc 0 L, δxs ξ ≠ 0 ∨ δzs ξ ≠ 0 ∨ δφ ξ ≠ 0) ↔
        (1 / S.shear + 1 / eulerBucklingLoad S.bending L) * (1 - P / S.axial) * P = 1)) ∧
    (k * L ≤ 2 * Real.pi →
      ((∃ δZab δMab : ℝ, ∃ δxs δzs δφ : ℝ → ℝ,
          DifferentiableOn ℝ δxs (Icc 0 L) ∧ DifferentiableOn ℝ δzs (Icc 0 L) ∧
          ContDiffOn ℝ 2 δφ (Icc 0 L) ∧ ZieglerLinearizedODE S L P δZab δMab δxs δzs δφ ∧
          LinearClampedClampedBC L δxs δzs δφ ∧
          ∃ ξ ∈ Icc 0 L, δxs ξ ≠ 0 ∨ δzs ξ ≠ 0 ∨ δφ ξ ≠ 0) ↔
        (1 / S.shear + 1 / eulerBucklingLoad S.bending (L / 2)) * (1 - P / S.axial) * P = 1)) := by
  intro k
  obtain ⟨hk_pos, _, _⟩ := zieglerWavenumber_pos_and_sq hS hP hP_ax hP_sh
  have hkL_pos : 0 < k * L := mul_pos hk_pos hL
  refine ⟨fun hle ↦ ?_, fun hle ↦ ?_, fun hle ↦ ?_⟩
  · rw [zieglerClampedFree_nontrivial_iff hS hL hP hP_ax hP_sh,
      ← zieglerWavenumber_eq_pi_div_iff hS (by positivity : 0 < 2 * L) P]
    have hk_iff : k = Real.pi / (2 * L) ↔ k * L = Real.pi / 2 := by
      rw [eq_div_iff (by positivity : 2 * L ≠ 0), eq_div_iff two_ne_zero]; constructor <;>
        (intro h; linarith)
    rw [show cos (zieglerWavenumber S P * L) = cos (k * L) from rfl,
      show (zieglerWavenumber S P = Real.pi / (2 * L)) = (k = Real.pi / (2 * L)) from rfl, hk_iff]
    exact ⟨fun hc ↦ (lt_or_eq_of_le hle).elim
      (fun hlt ↦ absurd hc (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hlt⟩).ne') id,
      fun h ↦ by rw [h, Real.cos_pi_div_two]⟩
  · rw [zieglerSimplySupported_nontrivial_iff hS hL hP hP_ax hP_sh,
      ← zieglerWavenumber_eq_pi_div_iff hS hL P]
    have hk_iff : k = Real.pi / L ↔ k * L = Real.pi := eq_div_iff hL.ne'
    rw [show sin (zieglerWavenumber S P * L) = sin (k * L) from rfl,
      show (zieglerWavenumber S P = Real.pi / L) = (k = Real.pi / L) from rfl, hk_iff]
    exact ⟨fun hs ↦ (lt_or_eq_of_le hle).elim
      (fun hlt ↦ absurd hs (Real.sin_pos_of_pos_of_lt_pi hkL_pos hlt).ne') id,
      fun h ↦ by rw [h, Real.sin_pi]⟩
  · have hcc : _ ↔ _ := zieglerClampedClamped_nontrivial_iff hS hL hP hP_ax hP_sh
    rw [hcc, ← zieglerWavenumber_eq_pi_div_iff hS (half_pos hL) P]
    have hk_iff : k = Real.pi / (L / 2) ↔ k * L = 2 * Real.pi := by
      rw [eq_div_iff (half_pos hL).ne']; constructor <;> (intro h; linarith)
    rw [show (zieglerWavenumber S P = Real.pi / (L / 2)) = (k = Real.pi / (L / 2)) from rfl,
      hk_iff]
    refine ⟨fun hdisj ↦ ?_, fun h ↦ Or.inl ?_⟩
    · rcases lt_or_eq_of_le hle with hlt | heq
      · have hx : zieglerWavenumber S P * L / 2 ∈ Ioo 0 Real.pi :=
          ⟨by dsimp only [k] at hkL_pos; linarith, by dsimp only [k] at hlt; linarith⟩
        rcases hdisj with hc1 | hsec
        · have hsin_pos : 0 < sin (k * L / 2) := Real.sin_pos_of_pos_of_lt_pi hx.1 hx.2
          have hcos2 : cos (k * L) - 1 = -2 * sin (k * L / 2) ^ 2 := by
            have h2 : cos (k * L) = cos (k * L / 2 + k * L / 2) := by ring_nf
            rw [h2, Real.cos_add]; linear_combination Real.sin_sq_add_cos_sq (k * L / 2)
          rw [hc1, sub_self] at hcos2
          nlinarith [sq_pos_of_pos hsin_pos, hcos2]
        · exact absurd hsec (zieglerClampedClamped_no_secondary_root hS hP hP_ax hP_sh hx).1
      · exact heq
    · change cos (k * L) = 1; rw [h, Real.cos_two_pi]

/-! ### Quadratic roots, Ziegler-Engesser critical load/strain, and stocky cutoff -/

/-- Ziegler-Engesser compressive critical load
`P_{Zc} = (EA / 2) (1 - √(1 - (4 / EA) (P_E GA_s / (P_E + GA_s))))`, the smaller positive root
of the quadratic Ziegler buckling equation when the discriminant is nonnegative. -/
def zieglerCritLoad (S : SectionStiffness) (Lb : ℝ) : ℝ :=
  (S.axial / 2) * (1 - sqrt (1 - 4 / S.axial *
    (eulerBucklingLoad S.bending Lb * S.shear / (eulerBucklingLoad S.bending Lb + S.shear))))
theorem zieglerCritLoad_def (S : SectionStiffness) (Lb : ℝ) :
    zieglerCritLoad S Lb = (S.axial / 2) * (1 - sqrt (1 - 4 / S.axial *
      (eulerBucklingLoad S.bending Lb * S.shear /
        (eulerBucklingLoad S.bending Lb + S.shear)))) := by rfl

/-- Upper positive root `(EA / 2) (1 + √(1 - (4 / EA) (P_E GA_s / (P_E + GA_s))))` of the
quadratic Ziegler buckling equation. -/
def zieglerUpperRoot (S : SectionStiffness) (Lb : ℝ) : ℝ :=
  (S.axial / 2) * (1 + sqrt (1 - 4 / S.axial *
    (eulerBucklingLoad S.bending Lb * S.shear / (eulerBucklingLoad S.bending Lb + S.shear))))
theorem zieglerUpperRoot_def (S : SectionStiffness) (Lb : ℝ) :
    zieglerUpperRoot S Lb = (S.axial / 2) * (1 + sqrt (1 - 4 / S.axial *
      (eulerBucklingLoad S.bending Lb * S.shear /
        (eulerBucklingLoad S.bending Lb + S.shear)))) := by rfl

/-- Ziegler-Engesser critical compressive strain `ε_{Zc} = P_{Zc} / EA`. -/
def zieglerCritStrain (S : SectionStiffness) (Lb : ℝ) : ℝ := zieglerCritLoad S Lb / S.axial
theorem zieglerCritStrain_def (S : SectionStiffness) (Lb : ℝ) :
    zieglerCritStrain S Lb = zieglerCritLoad S Lb / S.axial := by rfl

/-- Classical Engesser critical buckling load `P_E / (1 + P_E / GA_s)` for an axially
inextensible (`EA → ∞`), shear-flexible column. -/
def engesserCritLoad (GAs EI Lb : ℝ) : ℝ :=
  eulerBucklingLoad EI Lb / (1 + eulerBucklingLoad EI Lb / GAs)
theorem engesserCritLoad_def (GAs EI Lb : ℝ) :
    engesserCritLoad GAs EI Lb =
      eulerBucklingLoad EI Lb / (1 + eulerBucklingLoad EI Lb / GAs) := by rfl

/-- Dimensionless slenderness representations of `zieglerCritLoad` and `zieglerCritStrain` in
terms of `Γ = GA_s / EA` and `s = L_b / i_y`, together with the Engesser combination identity
`P_E GA_s / (P_E + GA_s) = engesserCritLoad GA_s EI L_b`. -/
theorem zieglerCritLoad_and_strain_slenderness {S : SectionStiffness} (hS : S.IsPositive)
    {Lb : ℝ} (hLb : 0 < Lb) :
    let Γ := S.stiffnessRatio; let s := S.slenderness Lb
    zieglerCritLoad S Lb =
        (S.axial / 2) * (1 - sqrt (1 - 4 * Real.pi ^ 2 * Γ / (Γ * s ^ 2 + Real.pi ^ 2))) ∧
      zieglerCritStrain S Lb =
        (1 / 2) * (1 - sqrt (1 - 4 * Real.pi ^ 2 * Γ / (Γ * s ^ 2 + Real.pi ^ 2))) ∧
      eulerBucklingLoad S.bending Lb * S.shear / (eulerBucklingLoad S.bending Lb + S.shear) =
        engesserCritLoad S.shear S.bending Lb := by
  intro Γ s
  have hEA := S.axial_pos hS; have hGA := S.shear_pos hS
  have hPE := eulerBucklingLoad_pos (S.bending_pos hS) hLb
  have hs_pos : 0 < s := S.slenderness_pos hS hLb
  have hΓ_pos : 0 < Γ := S.stiffnessRatio_pos hS
  have hPE_div : eulerBucklingLoad S.bending Lb / S.axial = Real.pi ^ 2 / s ^ 2 :=
    eulerBucklingLoad_div_axial_eq hS hLb
  have hPE_eq : eulerBucklingLoad S.bending Lb = S.axial * Real.pi ^ 2 / s ^ 2 := by
    rw [div_eq_iff hEA.ne'] at hPE_div; rw [hPE_div]; ring
  have hGA_eq : S.shear = S.axial * Γ := by
    dsimp only [Γ]; rw [S.stiffnessRatio_def, mul_div_cancel₀ _ hEA.ne']
  have hden_sl : 0 < Γ * s ^ 2 + Real.pi ^ 2 := by positivity
  have hsum_pos : 0 < eulerBucklingLoad S.bending Lb + S.shear := by positivity
  have hrad : 4 / S.axial * (eulerBucklingLoad S.bending Lb * S.shear /
      (eulerBucklingLoad S.bending Lb + S.shear)) =
      4 * Real.pi ^ 2 * Γ / (Γ * s ^ 2 + Real.pi ^ 2) := by
    rw [hPE_eq, hGA_eq]; field_simp [hEA.ne', hs_pos.ne', hden_sl.ne']; ring
  have hload : zieglerCritLoad S Lb =
      (S.axial / 2) * (1 - sqrt (1 - 4 * Real.pi ^ 2 * Γ / (Γ * s ^ 2 + Real.pi ^ 2))) := by
    rw [zieglerCritLoad_def, hrad]
  refine ⟨hload, ?_, ?_⟩
  · rw [zieglerCritStrain_def, hload]; field_simp [hEA.ne']
  · rw [engesserCritLoad_def]; field_simp [hGA.ne', hsum_pos.ne']; ring

/-- When the Ziegler discriminant is nonnegative, the roots of
`(1 / GA_s + 1 / P_E) (1 - P / EA) P = 1` are precisely `zieglerCritLoad S Lb` and
`zieglerUpperRoot S Lb`, satisfying `0 < P_{Zc} ≤ EA / 2 ≤ P_{upper} < EA`. -/
theorem zieglerBucklingEq_roots_iff {S : SectionStiffness} (hS : S.IsPositive)
    {Lb : ℝ} (hLb : 0 < Lb)
    (hdisc : 0 ≤ 1 - 4 / S.axial *
      (eulerBucklingLoad S.bending Lb * S.shear /
        (eulerBucklingLoad S.bending Lb + S.shear))) :
    let PE := eulerBucklingLoad S.bending Lb
    (∀ P : ℝ,
      (1 / S.shear + 1 / PE) * (1 - P / S.axial) * P = 1 ↔
        P = zieglerCritLoad S Lb ∨ P = zieglerUpperRoot S Lb) ∧
      0 < zieglerCritLoad S Lb ∧ zieglerCritLoad S Lb ≤ S.axial / 2 ∧
      S.axial / 2 ≤ zieglerUpperRoot S Lb ∧ zieglerCritLoad S Lb ≤ zieglerUpperRoot S Lb ∧
      zieglerUpperRoot S Lb < S.axial := by
  intro PE
  have hEA := S.axial_pos hS; have hGA := S.shear_pos hS
  have hPE : 0 < PE := eulerBucklingLoad_pos (S.bending_pos hS) hLb
  have hsum : 0 < PE + S.shear := by positivity
  set PEng := PE * S.shear / (PE + S.shear)
  have hPEng_pos : 0 < PEng := by positivity
  set Δ := 1 - 4 / S.axial * PEng
  set d := sqrt Δ
  have hd_nonneg : 0 ≤ d := Real.sqrt_nonneg Δ
  have hd_sq : d ^ 2 = Δ := Real.sq_sqrt hdisc
  have hΔ_lt_one : Δ < 1 := by
    dsimp only [Δ]; have h4 : 0 < 4 / S.axial * PEng := by positivity
    linarith
  have hd_lt_one : d < 1 := by nlinarith [hd_sq, hΔ_lt_one, hd_nonneg]
  have hc_inv : 1 / S.shear + 1 / PE = 1 / PEng := by
    dsimp only [PEng]; field_simp [hGA.ne', hPE.ne', hsum.ne']
  have hquad (P : ℝ) : (1 / S.shear + 1 / PE) * (1 - P / S.axial) * P = 1 ↔
      (2 * P / S.axial - 1) ^ 2 = d ^ 2 := by
    rw [hc_inv, hd_sq]; dsimp only [Δ]
    have hPEng0 := hPEng_pos.ne'; have hEA0 := hEA.ne'
    constructor <;> intro h
    · have h1 : (1 - P / S.axial) * P = PEng := by
        calc (1 - P / S.axial) * P = PEng * (1 / PEng * (1 - P / S.axial) * P) := by
              rw [← mul_assoc, ← mul_assoc, mul_one_div_cancel hPEng0, one_mul]
          _ = PEng := by rw [h, mul_one]
      rw [← h1]; field_simp [hEA0]; ring
    · have h1 : 4 / S.axial * PEng = 4 / S.axial * ((1 - P / S.axial) * P) := by
        have heq : 1 - (2 * P / S.axial - 1) ^ 2 = 4 / S.axial * ((1 - P / S.axial) * P) := by
          field_simp [hEA0]; ring
        linarith
      have h2 : (1 - P / S.axial) * P = PEng :=
        (mul_right_inj' (div_ne_zero (by norm_num) hEA0)).mp h1.symm
      calc 1 / PEng * (1 - P / S.axial) * P = 1 / PEng * ((1 - P / S.axial) * P) := by ring
        _ = 1 := by rw [h2, one_div_mul_cancel hPEng0]
  have hroots (P : ℝ) : (2 * P / S.axial - 1) ^ 2 = d ^ 2 ↔
      P = zieglerCritLoad S Lb ∨ P = zieglerUpperRoot S Lb := by
    rw [zieglerCritLoad_def, zieglerUpperRoot_def]
    change (2 * P / S.axial - 1) ^ 2 = d ^ 2 ↔
      P = S.axial / 2 * (1 - d) ∨ P = S.axial / 2 * (1 + d)
    rw [sq_eq_sq_iff_eq_or_eq_neg]
    constructor
    · rintro (hpos | hneg)
      · right; field_simp [hEA.ne'] at hpos ⊢; linarith
      · left; field_simp [hEA.ne'] at hneg ⊢; linarith
    · rintro (rfl | rfl)
      · right; field_simp [hEA.ne']; ring
      · left; field_simp [hEA.ne']; ring
  have hZ_def : zieglerCritLoad S Lb = S.axial / 2 * (1 - d) := rfl
  have hU_def : zieglerUpperRoot S Lb = S.axial / 2 * (1 + d) := rfl
  refine ⟨fun P ↦ (hquad P).trans (hroots P), ?_, ?_, ?_, ?_, ?_⟩
  · rw [hZ_def]; exact mul_pos (half_pos hEA) (sub_pos.mpr hd_lt_one)
  · rw [hZ_def]; nlinarith [hd_nonneg, hEA]
  · rw [hU_def]; nlinarith [hd_nonneg, hEA]
  · rw [hZ_def, hU_def]; nlinarith [hd_nonneg, hEA]
  · rw [hU_def]; nlinarith [hd_lt_one, hEA]

/-- Characterization of the nonnegative Ziegler discriminant via `(4 GA_s - EA) P_E ≤ EA GA_s`
and the stocky-column slenderness cutoff `Γ ≤ 1 / 4 ∨ π √(4 - 1 / Γ) ≤ s`, together with the
cutoff value `ε_{Zc} = 1 / 2` at equality (`s = π`, `P_E = EA`, `P_{Zc} = EA / 2` for `Γ = 1 / 3`)
and nonexistence of real roots when the discriminant is negative. -/
theorem zieglerDiscriminant_nonneg_iff {S : SectionStiffness} (hS : S.IsPositive)
    {Lb : ℝ} (hLb : 0 < Lb) :
    let PE := eulerBucklingLoad S.bending Lb
    let Γ := S.stiffnessRatio
    let s := S.slenderness Lb
    let Δ := 1 - 4 / S.axial * (PE * S.shear / (PE + S.shear))
    (0 ≤ Δ ↔ (4 * S.shear - S.axial) * PE ≤ S.axial * S.shear) ∧
      (0 ≤ Δ ↔ Γ ≤ 1 / 4 ∨ Real.pi * sqrt (4 - 1 / Γ) ≤ s) ∧
      (1 / 4 < Γ → (0 ≤ Δ ↔ PE ≤ S.axial * Γ / (4 * Γ - 1))) ∧
      (Δ = 0 → zieglerCritLoad S Lb = S.axial / 2 ∧ zieglerCritStrain S Lb = 1 / 2) ∧
      (Γ = 1 / 3 → s = Real.pi →
        Δ = 0 ∧ PE = S.axial ∧ zieglerCritLoad S Lb = S.axial / 2 ∧
          zieglerCritStrain S Lb = 1 / 2) ∧
      (Δ < 0 → ∀ P : ℝ, (1 / S.shear + 1 / PE) * (1 - P / S.axial) * P ≠ 1) := by
  intro PE Γ s Δ
  have hEA := S.axial_pos hS; have hGA := S.shear_pos hS
  have hPE : 0 < PE := eulerBucklingLoad_pos (S.bending_pos hS) hLb
  have hs_pos : 0 < s := S.slenderness_pos hS hLb
  have hΓ_pos : 0 < Γ := S.stiffnessRatio_pos hS
  have hsum_pos : 0 < PE + S.shear := by positivity
  have hPE_div : PE / S.axial = Real.pi ^ 2 / s ^ 2 := eulerBucklingLoad_div_axial_eq hS hLb
  have hGA_eq : S.shear = S.axial * Γ := by
    dsimp only [Γ]; rw [S.stiffnessRatio_def, mul_div_cancel₀ _ hEA.ne']
  have h1 : 0 ≤ Δ ↔ (4 * S.shear - S.axial) * PE ≤ S.axial * S.shear := by
    dsimp only [Δ]
    rw [sub_nonneg, div_mul_div_comm, div_le_one (mul_pos hEA hsum_pos)]
    constructor <;> (intro h; linarith)
  have h3 (hΓ_gt : 1 / 4 < Γ) : 0 ≤ Δ ↔ PE ≤ S.axial * Γ / (4 * Γ - 1) := by
    have h4Γ : 0 < 4 * Γ - 1 := by linarith
    rw [h1, hGA_eq, le_div_iff₀ h4Γ]
    rw [show (4 * (S.axial * Γ) - S.axial) * PE = S.axial * (PE * (4 * Γ - 1)) by ring]
    exact mul_le_mul_iff_right₀ hEA
  have h2 : 0 ≤ Δ ↔ Γ ≤ 1 / 4 ∨ Real.pi * sqrt (4 - 1 / Γ) ≤ s := by
    rcases le_or_gt Γ (1 / 4) with hle | hgt
    · refine ⟨fun _ ↦ Or.inl hle, fun _ ↦ h1.mpr ?_⟩
      have h4sh : 4 * S.shear - S.axial ≤ 0 := by rw [hGA_eq]; nlinarith [hEA, hle]
      exact (mul_nonpos_of_nonpos_of_nonneg h4sh hPE.le).trans (mul_pos hEA hGA).le
    · have h4Γ : 0 < 4 * Γ - 1 := by linarith
      have hrad_pos : 0 < 4 - 1 / Γ := by
        rw [show 4 - 1 / Γ = (4 * Γ - 1) / Γ by field_simp [hΓ_pos.ne']]; exact div_pos h4Γ hΓ_pos
      have hsl_iff : PE ≤ S.axial * Γ / (4 * Γ - 1) ↔ Real.pi * sqrt (4 - 1 / Γ) ≤ s := by
        have hdiv : PE ≤ S.axial * Γ / (4 * Γ - 1) ↔ PE / S.axial ≤ Γ / (4 * Γ - 1) := by
          rw [le_div_iff₀ h4Γ, div_le_div_iff₀ hEA h4Γ, mul_comm Γ S.axial]
        rw [hdiv, hPE_div, div_le_div_iff₀ (sq_pos_of_pos hs_pos) h4Γ]
        have h_inv : Real.pi ^ 2 * (4 * Γ - 1) ≤ Γ * s ^ 2 ↔
            (Real.pi * sqrt (4 - 1 / Γ)) ^ 2 ≤ s ^ 2 := by
          rw [mul_pow, Real.sq_sqrt hrad_pos.le]
          have hmul : Real.pi ^ 2 * (4 - 1 / Γ) * Γ = Real.pi ^ 2 * (4 * Γ - 1) := by
            field_simp [hΓ_pos.ne']
          constructor <;> intro h
          · exact (mul_le_mul_iff_left₀ hΓ_pos).mp (by linarith [hmul])
          · have hm := mul_le_mul_of_nonneg_right h hΓ_pos.le; linarith [hmul]
        rw [h_inv]
        have hlhs_pos : 0 < Real.pi * sqrt (4 - 1 / Γ) :=
          mul_pos Real.pi_pos (Real.sqrt_pos.mpr hrad_pos)
        exact ⟨fun h ↦ by nlinarith [hlhs_pos, hs_pos, h],
          fun h ↦ by nlinarith [hlhs_pos, hs_pos, h]⟩
      rw [h3 hgt, hsl_iff]
      exact ⟨Or.inr, fun h ↦ h.elim (fun hle ↦ absurd hle hgt.not_ge) id⟩
  have h4 (hΔ0 : Δ = 0) : zieglerCritLoad S Lb = S.axial / 2 ∧ zieglerCritStrain S Lb = 1 / 2 := by
    have hload : zieglerCritLoad S Lb = S.axial / 2 := by
      rw [zieglerCritLoad_def]; change S.axial / 2 * (1 - sqrt Δ) = S.axial / 2
      rw [hΔ0, Real.sqrt_zero, sub_zero, mul_one]
    exact ⟨hload, by rw [zieglerCritStrain_def, hload]; field_simp [hEA.ne']⟩
  refine ⟨h1, h2, h3, h4, fun hΓ3 hs_pi ↦ ?_, fun hΔ_neg P heq ↦ ?_⟩
  · have hPE_eq : PE = S.axial := by
      have hd := hPE_div; rw [hs_pi, div_self (pow_ne_zero 2 Real.pi_pos.ne')] at hd
      exact (div_eq_one_iff_eq hEA.ne').mp hd
    have hΔ0 : Δ = 0 := by
      dsimp only [Δ]; rw [hPE_eq, hGA_eq, hΓ3]; field_simp [hEA.ne']; ring
    exact ⟨hΔ0, hPE_eq, (h4 hΔ0).1, (h4 hΔ0).2⟩
  · set PEng := PE * S.shear / (PE + S.shear)
    have hPEng_pos : 0 < PEng := by positivity
    have hc_inv : 1 / S.shear + 1 / PE = 1 / PEng := by
      dsimp only [PEng]; field_simp [hGA.ne', hPE.ne', hsum_pos.ne']
    have hq_eq : (1 - P / S.axial) * P = PEng := by
      rw [hc_inv] at heq
      calc (1 - P / S.axial) * P = PEng * (1 / PEng * (1 - P / S.axial) * P) := by
            rw [← mul_assoc, ← mul_assoc, mul_one_div_cancel hPEng_pos.ne', one_mul]
        _ = PEng := by rw [heq, mul_one]
    have hsq : (2 * P / S.axial - 1) ^ 2 = Δ := by
      dsimp only [Δ]
      rw [show PE * S.shear / (PE + S.shear) = PEng from rfl, ← hq_eq]
      field_simp [hEA.ne']; ring
    linarith [sq_nonneg (2 * P / S.axial - 1), hsq, hΔ_neg]

/-! ### Special cases and asymptotic limits -/

/-- At unit stiffness ratio `Γ = 1` (`GA_s = EA`) and slenderness `s ≥ √3 π`, the Ziegler critical
strain simplifies to `(1 - √((s^2 - 3 π^2) / (s^2 + π^2))) / 2`. -/
theorem zieglerCritStrain_unitGamma {S : SectionStiffness} (hS : S.IsPositive)
    {Lb : ℝ} (hLb : 0 < Lb) (hΓ : S.stiffnessRatio = 1)
    (hs : sqrt 3 * Real.pi ≤ S.slenderness Lb) :
    let s := S.slenderness Lb
    0 ≤ (s ^ 2 - 3 * Real.pi ^ 2) / (s ^ 2 + Real.pi ^ 2) ∧
      zieglerCritStrain S Lb =
        (1 - sqrt ((s ^ 2 - 3 * Real.pi ^ 2) / (s ^ 2 + Real.pi ^ 2))) / 2 := by
  intro s
  have hs_sq : 3 * Real.pi ^ 2 ≤ s ^ 2 := by
    have hpos : 0 < sqrt 3 * Real.pi := mul_pos (Real.sqrt_pos.mpr (by norm_num)) Real.pi_pos
    have hle : (sqrt 3 * Real.pi) ^ 2 ≤ s ^ 2 := by nlinarith [hs, hpos]
    rwa [mul_pow, Real.sq_sqrt (by norm_num)] at hle
  have hden_pos : 0 < s ^ 2 + Real.pi ^ 2 := by positivity
  refine ⟨div_nonneg (sub_nonneg.mpr hs_sq) hden_pos.le, ?_⟩
  have hstrain := (zieglerCritLoad_and_strain_slenderness hS hLb).2.1
  change zieglerCritStrain S Lb =
    1 / 2 * (1 - sqrt (1 - 4 * Real.pi ^ 2 * S.stiffnessRatio /
      (S.stiffnessRatio * s ^ 2 + Real.pi ^ 2))) at hstrain
  rw [hstrain, hΓ, show 1 - 4 * Real.pi ^ 2 * 1 / (1 * s ^ 2 + Real.pi ^ 2) =
    (s ^ 2 - 3 * Real.pi ^ 2) / (s ^ 2 + Real.pi ^ 2) by field_simp [hden_pos.ne']; ring]
  ring

/-- Slender-column asymptotic behavior (`Lb → ∞`, `s → ∞`): `P_{Zc} / P_E → 1`,
`s^2 ε_{Zc} → π^2`, `ε_{Zc}` is asymptotically equivalent to the Engesser strain
`π^2 Γ / (π^2 + Γ s^2)` (which strictly bounds `ε_{Zc}` from below whenever the discriminant is
nonnegative), and for `Γ < 1`, `ε_{Zc}` approaches the Euler hyperbola `π^2 / s^2` strictly from
below. -/
theorem zieglerCritStrain_tendsto_slender {S : SectionStiffness} (hS : S.IsPositive) :
    Tendsto (fun Lb ↦ zieglerCritLoad S Lb / eulerBucklingLoad S.bending Lb) atTop (𝓝 1) ∧
      Tendsto (fun Lb ↦ S.slenderness Lb ^ 2 * zieglerCritStrain S Lb)
        atTop (𝓝 (Real.pi ^ 2)) ∧
      Tendsto (fun Lb ↦ zieglerCritStrain S Lb /
        (Real.pi ^ 2 * S.stiffnessRatio /
          (Real.pi ^ 2 + S.stiffnessRatio * S.slenderness Lb ^ 2))) atTop (𝓝 1) ∧
      (∀ Lb, 0 < Lb →
        0 ≤ 1 - 4 / S.axial * (eulerBucklingLoad S.bending Lb * S.shear /
          (eulerBucklingLoad S.bending Lb + S.shear)) →
        Real.pi ^ 2 * S.stiffnessRatio /
            (Real.pi ^ 2 + S.stiffnessRatio * S.slenderness Lb ^ 2) <
          zieglerCritStrain S Lb) ∧
      (S.stiffnessRatio < 1 →
        ∀ᶠ Lb in atTop, zieglerCritStrain S Lb < Real.pi ^ 2 / S.slenderness Lb ^ 2) := by
  have hEI := S.bending_pos hS; have hEA := S.axial_pos hS; have hGA := S.shear_pos hS
  have hPE_zero : Tendsto (fun Lb : ℝ ↦ eulerBucklingLoad S.bending Lb) atTop (𝓝 0) := by
    have h0 : Tendsto (fun Lb : ℝ ↦ S.bending * Real.pi ^ 2 * (Lb⁻¹) ^ 2) atTop (𝓝 0) := by
      simpa using (tendsto_inv_atTop_zero (𝕜 := ℝ) |>.pow 2).const_mul (S.bending * Real.pi ^ 2)
    exact h0.congr fun Lb ↦ by rw [eulerBucklingLoad_def]; ring
  let g (x : ℝ) : ℝ :=
    (2 * S.shear / (x + S.shear)) / (1 + sqrt (1 - 4 / S.axial * (x * S.shear / (x + S.shear))))
  have hg_cont : ContinuousAt g 0 := by
    have hden1 : ContinuousAt (fun x ↦ x + S.shear) 0 :=
      continuousAt_id.add continuousAt_const
    have hfrac : ContinuousAt (fun x ↦ x * S.shear / (x + S.shear)) 0 :=
      (continuousAt_id.mul continuousAt_const).div hden1 (by simp [hGA.ne'])
    have hrad : ContinuousAt (fun x ↦ 1 + sqrt (1 - 4 / S.axial * (x * S.shear / (x + S.shear))))
        0 := continuousAt_const.add (Real.continuous_sqrt.continuousAt.comp
          (continuousAt_const.sub (continuousAt_const.mul hfrac)))
    exact (continuousAt_const.div hden1 (by simp [hGA.ne'])).div hrad (by simp)
  have hg0 : g 0 = 1 := by dsimp only [g]; simp [hGA.ne']; norm_num
  have ht1_aux : Tendsto (fun Lb ↦ g (eulerBucklingLoad S.bending Lb)) atTop (𝓝 1) := by
    rw [← hg0]; exact hg_cont.tendsto.comp hPE_zero
  have hev_pos : ∀ᶠ Lb in atTop, 0 < Lb ∧ eulerBucklingLoad S.bending Lb < S.axial / 4 :=
    (Filter.eventually_gt_atTop (0 : ℝ)).and
      (hPE_zero.eventually (gt_mem_nhds (by positivity : 0 < S.axial / 4)))
  have ht1 : Tendsto (fun Lb ↦ zieglerCritLoad S Lb / eulerBucklingLoad S.bending Lb)
      atTop (𝓝 1) := ht1_aux.congr' <| hev_pos.mono fun Lb ⟨hLb, hPE4⟩ ↦ by
    dsimp only [g]
    set PE := eulerBucklingLoad S.bending Lb
    have hPE : 0 < PE := eulerBucklingLoad_pos hEI hLb
    have hsum : 0 < PE + S.shear := by positivity
    have hPEng_lt : PE * S.shear / (PE + S.shear) < PE := by
      rw [div_lt_iff₀ hsum]; nlinarith [hPE]
    have hdisc : 0 ≤ 1 - 4 / S.axial * (PE * S.shear / (PE + S.shear)) := by
      have hlt : 4 / S.axial * (PE * S.shear / (PE + S.shear)) < 1 := by
        calc 4 / S.axial * (PE * S.shear / (PE + S.shear))
            < 4 / S.axial * (S.axial / 4) :=
              mul_lt_mul_of_pos_left (hPEng_lt.trans hPE4) (by positivity)
          _ = 1 := by field_simp [hEA.ne']
      exact sub_nonneg.mpr hlt.le
    set d := sqrt (1 - 4 / S.axial * (PE * S.shear / (PE + S.shear)))
    have hd_sq : d ^ 2 = 1 - 4 / S.axial * (PE * S.shear / (PE + S.shear)) := Real.sq_sqrt hdisc
    have hd1 : 0 < 1 + d := by positivity
    have hrat : S.axial / 2 * (1 - d) = 2 * (PE * S.shear / (PE + S.shear)) / (1 + d) := by
      rw [eq_div_iff hd1.ne']
      have hc : S.axial * (4 / S.axial * (PE * S.shear / (PE + S.shear))) =
          4 * (PE * S.shear / (PE + S.shear)) := by field_simp [hEA.ne']
      nlinarith [hd_sq, hc]
    rw [zieglerCritLoad_def]; change g PE = S.axial / 2 * (1 - d) / PE
    rw [hrat]; dsimp only [g]; change (2 * S.shear / (PE + S.shear)) / (1 + d) = _
    field_simp [hPE.ne', hsum.ne', hd1.ne']
  have ht2 : Tendsto (fun Lb ↦ S.slenderness Lb ^ 2 * zieglerCritStrain S Lb)
      atTop (𝓝 (Real.pi ^ 2)) := by
    have hmul : Tendsto (fun Lb ↦ Real.pi ^ 2 *
        (zieglerCritLoad S Lb / eulerBucklingLoad S.bending Lb)) atTop (𝓝 (Real.pi ^ 2)) := by
      simpa only [mul_one] using ht1.const_mul (Real.pi ^ 2)
    refine hmul.congr' ((Filter.eventually_gt_atTop (0 : ℝ)).mono fun Lb hLb ↦ ?_)
    dsimp only
    have hPE := eulerBucklingLoad_pos hEI hLb; have hs := S.slenderness_pos hS hLb
    have hpi : Real.pi ^ 2 = S.slenderness Lb ^ 2 * (eulerBucklingLoad S.bending Lb / S.axial) :=
      by rw [eulerBucklingLoad_div_axial_eq hS hLb, mul_div_cancel₀ _ (pow_ne_zero 2 hs.ne')]
    rw [zieglerCritStrain_def, hpi]; field_simp [hPE.ne', hEA.ne']
  have ht3 : Tendsto (fun Lb ↦ zieglerCritStrain S Lb /
      (Real.pi ^ 2 * S.stiffnessRatio /
        (Real.pi ^ 2 + S.stiffnessRatio * S.slenderness Lb ^ 2))) atTop (𝓝 1) := by
    have heng_ratio : Tendsto (fun Lb ↦ (eulerBucklingLoad S.bending Lb + S.shear) / S.shear)
        atTop (𝓝 1) := by
      have h0 : Tendsto (fun Lb ↦ (eulerBucklingLoad S.bending Lb + S.shear) / S.shear)
          atTop (𝓝 ((0 + S.shear) / S.shear)) :=
        (hPE_zero.add tendsto_const_nhds).div_const S.shear
      rwa [zero_add, div_self hGA.ne'] at h0
    have hprod := ht1.mul heng_ratio
    rw [mul_one] at hprod
    refine hprod.congr' ((Filter.eventually_gt_atTop (0 : ℝ)).mono fun Lb hLb ↦ ?_)
    dsimp only
    have hPE := eulerBucklingLoad_pos hEI hLb; have hs := S.slenderness_pos hS hLb
    have hPE_div := eulerBucklingLoad_div_axial_eq hS hLb
    have hPE_eq : eulerBucklingLoad S.bending Lb =
        S.axial * Real.pi ^ 2 / S.slenderness Lb ^ 2 := by
      rw [div_eq_iff hEA.ne'] at hPE_div; rw [hPE_div]; ring
    have hsum : 0 < eulerBucklingLoad S.bending Lb + S.shear := by positivity
    have hden_sl : 0 < Real.pi ^ 2 + S.shear / S.axial * S.slenderness Lb ^ 2 := by positivity
    have hid : Real.pi ^ 2 * S.stiffnessRatio /
        (Real.pi ^ 2 + S.stiffnessRatio * S.slenderness Lb ^ 2) =
        (eulerBucklingLoad S.bending Lb / S.axial) *
          (S.shear / (eulerBucklingLoad S.bending Lb + S.shear)) := by
      rw [S.stiffnessRatio_def, hPE_eq]
      field_simp [hEA.ne', hs.ne', hden_sl.ne']
    rw [hid, zieglerCritStrain_def]
    field_simp [hPE.ne', hEA.ne', hGA.ne', hsum.ne']
  refine ⟨ht1, ht2, ht3, fun Lb hLb hdisc ↦ ?_, fun hΓ1 ↦ ?_⟩
  · obtain ⟨_, hstrain, _⟩ := zieglerCritLoad_and_strain_slenderness hS hLb
    set Γ := S.stiffnessRatio; set s := S.slenderness Lb
    have hs := S.slenderness_pos hS hLb
    have hΓ_pos : 0 < Γ := S.stiffnessRatio_pos hS
    set u := 4 * Real.pi ^ 2 * Γ / (Γ * s ^ 2 + Real.pi ^ 2)
    have hden_sl_pos : 0 < Γ * s ^ 2 + Real.pi ^ 2 := by
      have h1 : 0 < Real.pi ^ 2 := sq_pos_of_pos Real.pi_pos
      have h2 : 0 < Γ * s ^ 2 := mul_pos hΓ_pos (sq_pos_of_pos hs)
      linarith
    have hu_pos : 0 < u := div_pos (mul_pos (by positivity) hΓ_pos) hden_sl_pos
    have hrad_eq : 1 - u = 1 - 4 / S.axial * (eulerBucklingLoad S.bending Lb * S.shear /
        (eulerBucklingLoad S.bending Lb + S.shear)) := by
      have hPE_div := eulerBucklingLoad_div_axial_eq hS hLb
      have hPE_eq : eulerBucklingLoad S.bending Lb = S.axial * Real.pi ^ 2 / s ^ 2 := by
        rw [div_eq_iff hEA.ne'] at hPE_div; rw [hPE_div]; ring
      have hsum' : 0 < S.axial * Real.pi ^ 2 / s ^ 2 + S.shear := by
        have h1 : 0 < S.axial * Real.pi ^ 2 / s ^ 2 :=
          div_pos (mul_pos hEA (sq_pos_of_pos Real.pi_pos)) (sq_pos_of_pos hs)
        linarith
      have hden_sl' : 0 < S.shear / S.axial * s ^ 2 + Real.pi ^ 2 := by
        rw [← S.stiffnessRatio_def]; exact hden_sl_pos
      dsimp only [u, Γ]; rw [S.stiffnessRatio_def, hPE_eq]
      congr 1
      have hs0 : s ≠ 0 := hs.ne'
      rw [div_mul_div_comm, div_eq_div_iff hden_sl'.ne' (mul_pos hEA hsum').ne']
      field_simp [hEA.ne', hs0]; ring
    have h1u_nonneg : 0 ≤ 1 - u := hrad_eq.symm ▸ hdisc
    have hd_sq : sqrt (1 - u) ^ 2 = 1 - u := Real.sq_sqrt h1u_nonneg
    have hd_lt_one : sqrt (1 - u) < 1 := by
      nlinarith [hd_sq, hu_pos, Real.sqrt_nonneg (1 - u)]
    have hrat : 1 / 2 * (1 - sqrt (1 - u)) = u / (2 * (1 + sqrt (1 - u))) := by
      have hd1 : (2 * (1 + sqrt (1 - u))) ≠ 0 := by positivity
      rw [eq_div_iff hd1]; nlinarith [hd_sq]
    have heng_eq : Real.pi ^ 2 * Γ / (Real.pi ^ 2 + Γ * s ^ 2) = u / 4 := by
      dsimp only [u]; rw [add_comm (Real.pi ^ 2)]; ring
    rw [hstrain, heng_eq]; change u / 4 < 1 / 2 * (1 - sqrt (1 - u))
    rw [hrat, div_lt_div_iff₀ (by norm_num) (by positivity)]
    nlinarith [hd_lt_one, hu_pos]
  · have hGA_lt : S.shear < S.axial := (S.stiffnessRatio_lt_one_iff hS).mp hΓ1
    have hev_diff : ∀ᶠ Lb in atTop, eulerBucklingLoad S.bending Lb < S.axial - S.shear :=
      hPE_zero.eventually (gt_mem_nhds (sub_pos.mpr hGA_lt))
    refine (hev_pos.and hev_diff).mono fun Lb ⟨⟨hLb, hPE4⟩, hPE_diff⟩ ↦ ?_
    set PE := eulerBucklingLoad S.bending Lb
    have hPE : 0 < PE := eulerBucklingLoad_pos hEI hLb
    have hsum : 0 < PE + S.shear := by positivity
    have hPEng_lt : PE * S.shear / (PE + S.shear) < PE := by
      rw [div_lt_iff₀ hsum]; nlinarith [hPE]
    have hlt1 : 4 / S.axial * (PE * S.shear / (PE + S.shear)) < 1 := by
      calc 4 / S.axial * (PE * S.shear / (PE + S.shear))
          < 4 / S.axial * (S.axial / 4) :=
            mul_lt_mul_of_pos_left (hPEng_lt.trans hPE4) (by positivity)
        _ = 1 := by field_simp [hEA.ne']
    obtain ⟨hroots, _, hPZ_half, _, _, _⟩ :=
      zieglerBucklingEq_roots_iff hS hLb (sub_nonneg.mpr hlt1.le)
    set PZ := zieglerCritLoad S Lb
    have hPZ_eq := (hroots PZ).mpr (Or.inl rfl)
    have hq_PZ : (1 - PZ / S.axial) * PZ = PE * S.shear / (PE + S.shear) := by
      have hc : 1 / S.shear + 1 / PE = (PE + S.shear) / (PE * S.shear) := by
        field_simp [hGA.ne', hPE.ne']
      rw [hc] at hPZ_eq
      calc (1 - PZ / S.axial) * PZ = (PE * S.shear / (PE + S.shear)) *
            ((PE + S.shear) / (PE * S.shear) * (1 - PZ / S.axial) * PZ) := by
              field_simp [hGA.ne', hPE.ne', hsum.ne']
        _ = PE * S.shear / (PE + S.shear) := by rw [hPZ_eq, mul_one]
    have hq_diff : (PE - PZ) * (1 - (PE + PZ) / S.axial) =
        PE ^ 2 * (S.axial - S.shear - PE) / (S.axial * (PE + S.shear)) := by
      have hlhs : (PE - PZ) * (1 - (PE + PZ) / S.axial) =
          (1 - PE / S.axial) * PE - (1 - PZ / S.axial) * PZ := by
        field_simp [hEA.ne']; ring
      rw [hlhs, hq_PZ]; field_simp [hEA.ne', hsum.ne']; ring
    have hrhs_pos : 0 < PE ^ 2 * (S.axial - S.shear - PE) / (S.axial * (PE + S.shear)) :=
      div_pos (mul_pos (sq_pos_of_pos hPE) (sub_pos.mpr hPE_diff)) (by positivity)
    have hsum_lt : 0 < 1 - (PE + PZ) / S.axial :=
      sub_pos.mpr ((div_lt_one hEA).mpr (by linarith [hPE4, hPZ_half]))
    have hPZ_lt_PE : PZ < PE := by nlinarith [hq_diff, hrhs_pos, hsum_lt]
    rw [zieglerCritStrain_def, ← eulerBucklingLoad_div_axial_eq hS hLb]
    exact div_lt_div_of_pos_right hPZ_lt_PE hEA

/-- Stocky-column asymptotic limit (`Lb → 0⁺`, `s → 0⁺`) when `Γ ≤ 1 / 4`: the Ziegler critical
strain converges to `(1 - √(1 - 4 Γ)) / 2` while remaining strictly below `1 / 2` for every
`0 < Lb`. -/
theorem zieglerCritStrain_tendsto_stocky {S : SectionStiffness} (hS : S.IsPositive)
    (hΓ : S.stiffnessRatio ≤ 1 / 4) :
    Tendsto (fun Lb ↦ zieglerCritStrain S Lb) (𝓝[>] 0)
        (𝓝 ((1 - sqrt (1 - 4 * S.stiffnessRatio)) / 2)) ∧
      ∀ Lb, 0 < Lb → zieglerCritStrain S Lb < 1 / 2 := by
  set Γ := S.stiffnessRatio
  have hΓ_pos : 0 < Γ := S.stiffnessRatio_pos hS
  let F (Lb : ℝ) : ℝ :=
    (1 - sqrt (1 - 4 * Real.pi ^ 2 * Γ / (Γ * S.slenderness Lb ^ 2 + Real.pi ^ 2))) / 2
  have hsl_cont : Continuous (fun Lb ↦ S.slenderness Lb) := by
    simpa only [SectionStiffness.slenderness_def] using continuous_id'.div_const S.radiusOfInertia
  have hF_cont : ContinuousAt F 0 := by
    have hden : ContinuousAt (fun Lb ↦ Γ * S.slenderness Lb ^ 2 + Real.pi ^ 2) 0 :=
      ((continuous_const.mul (hsl_cont.pow 2)).add continuous_const).continuousAt
    have hden0 : Γ * S.slenderness 0 ^ 2 + Real.pi ^ 2 ≠ 0 := by
      simp [SectionStiffness.slenderness_def, Real.pi_pos.ne']
    exact ((continuousAt_const.sub (Real.continuous_sqrt.continuousAt.comp
      (continuousAt_const.sub (continuousAt_const.div hden hden0))))).div_const 2
  have hF0 : F 0 = (1 - sqrt (1 - 4 * Γ)) / 2 := by
    dsimp only [F]; rw [SectionStiffness.slenderness_def, zero_div, zero_pow two_ne_zero,
      mul_zero, zero_add, show 4 * Real.pi ^ 2 * Γ / Real.pi ^ 2 = 4 * Γ by
        field_simp [Real.pi_pos.ne']]
  have htend : Tendsto F (𝓝[>] 0) (𝓝 ((1 - sqrt (1 - 4 * Γ)) / 2)) := by
    rw [← hF0]; exact hF_cont.tendsto.mono_left nhdsWithin_le_nhds
  refine ⟨htend.congr' (eventually_nhdsWithin_iff.mpr (Filter.Eventually.of_forall
    fun Lb (hLb : 0 < Lb) ↦ ?_)), fun Lb hLb ↦ ?_⟩
  · have hstrain := (zieglerCritLoad_and_strain_slenderness hS hLb).2.1
    dsimp only [F]; change _ = zieglerCritStrain S Lb
    change zieglerCritStrain S Lb = _ at hstrain; rw [hstrain]; ring
  · have hstrain := (zieglerCritLoad_and_strain_slenderness hS hLb).2.1
    set s := S.slenderness Lb
    have hs_pos : 0 < s := S.slenderness_pos hS hLb
    have hden_gt : Real.pi ^ 2 < Γ * s ^ 2 + Real.pi ^ 2 := by
      linarith [mul_pos hΓ_pos (sq_pos_of_pos hs_pos)]
    have hfrac_lt : 4 * Real.pi ^ 2 * Γ / (Γ * s ^ 2 + Real.pi ^ 2) < 1 := by
      rw [div_lt_one (by positivity)]; nlinarith [hden_gt, hΓ, Real.pi_pos]
    have hsqrt_pos : 0 < sqrt (1 - 4 * Real.pi ^ 2 * Γ / (Γ * s ^ 2 + Real.pi ^ 2)) :=
      Real.sqrt_pos.mpr (sub_pos.mpr hfrac_lt)
    change zieglerCritStrain S Lb =
      1 / 2 * (1 - sqrt (1 - 4 * Real.pi ^ 2 * Γ / (Γ * s ^ 2 + Real.pi ^ 2))) at hstrain
    rw [hstrain]; linarith

/-- Kirchhoff shear-rigid limit (`GA_s → ∞` with `0 < EA` and `4 P_E ≤ EA` fixed):
`zieglerCritLoad ⟨EA, GA_s, EI⟩ Lb → kirchhoffCritLoad EA EI Lb`. -/
theorem zieglerCritLoad_tendsto_kirchhoff {EA EI Lb : ℝ} (hEA : 0 < EA)
    (hdisc : 0 ≤ 1 - 4 * eulerBucklingLoad EI Lb / EA) :
    Tendsto (fun GAs ↦ zieglerCritLoad ⟨EA, GAs, EI⟩ Lb) atTop
      (𝓝 (kirchhoffCritLoad EA EI Lb)) := by
  set PE := eulerBucklingLoad EI Lb
  let H (u : ℝ) : ℝ := 2 * (PE / (1 + PE * u)) / (1 + sqrt (1 - 4 / EA * (PE / (1 + PE * u))))
  have hH_cont : ContinuousAt H 0 := by
    have hden : ContinuousAt (fun u ↦ 1 + PE * u) 0 :=
      continuousAt_const.add (continuousAt_const.mul continuousAt_id)
    have hfrac : ContinuousAt (fun u ↦ PE / (1 + PE * u)) 0 :=
      continuousAt_const.div hden (by simp)
    exact (continuousAt_const.mul hfrac).div (continuousAt_const.add
      (Real.continuous_sqrt.continuousAt.comp
        (continuousAt_const.sub (continuousAt_const.mul hfrac)))) (by positivity)
  have hH0 : H 0 = kirchhoffCritLoad EA EI Lb := by
    dsimp only [H, PE]; rw [kirchhoffCritLoad_def, mul_zero, add_zero, div_one]
    rw [show 4 / EA * eulerBucklingLoad EI Lb = 4 * eulerBucklingLoad EI Lb / EA by ring]
    set dK := sqrt (1 - 4 * eulerBucklingLoad EI Lb / EA)
    have hdK_sq : dK ^ 2 = 1 - 4 * eulerBucklingLoad EI Lb / EA := Real.sq_sqrt hdisc
    have hc : EA * (4 * eulerBucklingLoad EI Lb / EA) = 4 * eulerBucklingLoad EI Lb :=
      mul_div_cancel₀ _ hEA.ne'
    rw [div_eq_iff (by positivity : (1 + dK) ≠ 0)]; nlinarith [hdK_sq, hc]
  have htend : Tendsto (fun GAs : ℝ ↦ H (GAs⁻¹)) atTop (𝓝 (kirchhoffCritLoad EA EI Lb)) := by
    rw [← hH0]; exact hH_cont.tendsto.comp tendsto_inv_atTop_zero
  refine htend.congr' ((Filter.eventually_gt_atTop (max 0 (-PE))).mono fun GAs hGAs ↦ ?_)
  have hGAs_pos : 0 < GAs := (le_max_left 0 (-PE)).trans_lt hGAs
  have hsum_pos : 0 < PE + GAs := by linarith [(le_max_right 0 (-PE)).trans_lt hGAs]
  have hden_eq : 1 + PE * GAs⁻¹ = (PE + GAs) / GAs := by field_simp [hGAs_pos.ne']; ring
  have hfrac : PE / (1 + PE * GAs⁻¹) = PE * GAs / (PE + GAs) := by
    rw [hden_eq]; field_simp [hGAs_pos.ne', hsum_pos.ne']
  have hdisc_GAs : 0 ≤ 1 - 4 / EA * (PE * GAs / (PE + GAs)) := by
    rcases le_or_gt 0 PE with hPE_nonneg | hPE_neg
    · have hle : PE * GAs / (PE + GAs) ≤ PE := by
        rw [div_le_iff₀ hsum_pos]; nlinarith [hPE_nonneg]
      have hmul : 4 / EA * (PE * GAs / (PE + GAs)) ≤ 4 * PE / EA := by
        calc 4 / EA * (PE * GAs / (PE + GAs)) ≤ 4 / EA * PE :=
              mul_le_mul_of_nonneg_left hle (by positivity)
          _ = 4 * PE / EA := by ring
      linarith [hdisc]
    · have hneg : PE * GAs / (PE + GAs) < 0 :=
        div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hPE_neg hGAs_pos) hsum_pos
      linarith [mul_neg_of_pos_of_neg (by positivity : 0 < 4 / EA) hneg]
  dsimp only [H]; rw [hfrac, zieglerCritLoad_def]; dsimp only
  set d := sqrt (1 - 4 / EA * (PE * GAs / (PE + GAs)))
  have hd_sq : d ^ 2 = 1 - 4 / EA * (PE * GAs / (PE + GAs)) := Real.sq_sqrt hdisc_GAs
  have hc : EA * (4 / EA * (PE * GAs / (PE + GAs))) = 4 * (PE * GAs / (PE + GAs)) := by
    field_simp [hEA.ne']
  rw [div_eq_iff (by positivity : (1 + d) ≠ 0)]; nlinarith [hd_sq, hc]

/-- Kirchhoff shear-rigid critical strain limit (`GA_s → ∞` with `2 π ≤ s`):
`zieglerCritStrain ⟨S.axial, GA_s, S.bending⟩ Lb → kirchhoffCritStrain S Lb`. -/
theorem zieglerCritStrain_tendsto_kirchhoff {S : SectionStiffness} (hS : S.IsPositive)
    {Lb : ℝ} (hLb : 0 < Lb) (hs : 2 * Real.pi ≤ S.slenderness Lb) :
    Tendsto (fun GAs ↦ zieglerCritStrain ⟨S.axial, GAs, S.bending⟩ Lb) atTop
      (𝓝 (kirchhoffCritStrain S Lb)) := by
  have hEA := S.axial_pos hS; have hs_pos := S.slenderness_pos hS hLb
  have hdisc : 0 ≤ 1 - 4 * eulerBucklingLoad S.bending Lb / S.axial := by
    rw [mul_div_assoc, eulerBucklingLoad_div_axial_eq hS hLb, ← mul_div_assoc, sub_nonneg,
      div_le_one (sq_pos_of_pos hs_pos)]
    nlinarith [Real.pi_pos, hs]
  have ht := (zieglerCritLoad_tendsto_kirchhoff hEA hdisc).div_const S.axial
  simpa only [zieglerCritStrain_def, kirchhoffCritStrain_def] using ht

/-- The Engesser critical load `P_E / (1 + P_E / GA_s)` is the unique solution of the reduced
inextensible linear buckling equation `(1 / GA_s + 1 / P_E) P = 1`. -/
theorem engesserCritLoad_eq_root_iff {GAs EI Lb : ℝ} (hGAs : 0 < GAs) (hEI : 0 < EI)
    (hLb : 0 < Lb) (P : ℝ) :
    (1 / GAs + 1 / eulerBucklingLoad EI Lb) * P = 1 ↔ P = engesserCritLoad GAs EI Lb := by
  have hPE := eulerBucklingLoad_pos hEI hLb
  rw [engesserCritLoad_def]
  have hc : 1 / GAs + 1 / eulerBucklingLoad EI Lb =
      (1 + eulerBucklingLoad EI Lb / GAs) / eulerBucklingLoad EI Lb := by
    field_simp [hGAs.ne', hPE.ne']; ring
  have h1_pos : 0 < 1 + eulerBucklingLoad EI Lb / GAs := by positivity
  rw [hc, div_mul_eq_mul_div, div_eq_one_iff_eq hPE.ne']
  exact ⟨fun h ↦ (eq_div_iff h1_pos.ne').mpr (by linarith),
    fun h ↦ by rw [h, mul_div_cancel₀ _ h1_pos.ne']⟩

/-- Engesser axially inextensible limit (`EA → ∞` with `GA_s, EI, Lb > 0` fixed):
`zieglerCritLoad ⟨EA, GA_s, EI⟩ Lb → engesserCritLoad GA_s EI Lb`. -/
theorem zieglerCritLoad_tendsto_engesser {GAs EI Lb : ℝ} (hGAs : 0 < GAs) (hEI : 0 < EI)
    (hLb : 0 < Lb) :
    Tendsto (fun EA ↦ zieglerCritLoad ⟨EA, GAs, EI⟩ Lb) atTop
      (𝓝 (engesserCritLoad GAs EI Lb)) := by
  set PE := eulerBucklingLoad EI Lb
  have hPE := eulerBucklingLoad_pos hEI hLb
  have hsum : 0 < PE + GAs := by positivity
  set PEng := engesserCritLoad GAs EI Lb
  have hPEng_eq : PE * GAs / (PE + GAs) = PEng := by
    dsimp only [PEng]; rw [engesserCritLoad_def]; field_simp [hGAs.ne', hsum.ne']; ring
  have hPEng_pos : 0 < PEng := hPEng_eq ▸ by positivity
  let K (u : ℝ) : ℝ := 2 * PEng / (1 + sqrt (1 - 4 * PEng * u))
  have hK_cont : ContinuousAt K 0 := continuousAt_const.div
    (continuousAt_const.add (Real.continuous_sqrt.continuousAt.comp
      (continuousAt_const.sub (continuousAt_const.mul continuousAt_id)))) (by simp)
  have hK0 : K 0 = PEng := by dsimp only [K]; norm_num
  have htend : Tendsto (fun EA : ℝ ↦ K (EA⁻¹)) atTop (𝓝 PEng) := by
    rw [← hK0]; exact hK_cont.tendsto.comp tendsto_inv_atTop_zero
  refine htend.congr' ((Filter.eventually_gt_atTop (4 * PEng)).mono fun EA hEA ↦ ?_)
  have hEA_pos : 0 < EA := (by positivity : 0 < 4 * PEng).trans hEA
  dsimp only [K]; rw [zieglerCritLoad_def]; dsimp only
  rw [hPEng_eq]
  have hdisc : 0 ≤ 1 - 4 / EA * PEng := by
    rw [sub_nonneg, div_mul_eq_mul_div, div_le_one hEA_pos]; exact hEA.le
  set d := sqrt (1 - 4 / EA * PEng)
  have hd_sq : d ^ 2 = 1 - 4 / EA * PEng := Real.sq_sqrt hdisc
  have hd1 : 0 < 1 + d := by positivity
  rw [show 4 * PEng * EA⁻¹ = 4 / EA * PEng by ring]
  change 2 * PEng / (1 + d) = EA / 2 * (1 - d)
  rw [div_eq_iff hd1.ne']
  have hc : EA * (4 / EA * PEng) = 4 * PEng := by field_simp [hEA_pos.ne']
  nlinarith [hd_sq, hc]

/-! ### Cross-model critical-strain ordering and Table 5 clamped-column benchmark -/

private lemma ziegler_lt_reissner_poly {x g dZ dR : ℝ} (h1gx : 1 + g * x ≠ 0)
    (hdZ : dZ ^ 2 = 1 - 4 * x / (1 + g * x)) (hdR : dR ^ 2 = 1 + 4 * (g - 1) * x) :
    (dZ * (1 + dR)) ^ 2 - (1 + dR - 4 * x) ^ 2 =
      (8 * g * x ^ 2 / (1 + g * x)) * (dR - (1 + 2 * x)) := by
  have h1 : (1 + dR) ^ 2 = 2 + 4 * (g - 1) * x + 2 * dR := by
    calc (1 + dR) ^ 2 = 1 + 2 * dR + dR ^ 2 := by ring
      _ = 2 + 4 * (g - 1) * x + 2 * dR := by rw [hdR]; ring
  have h2 : (1 + dR - 4 * x) ^ 2 =
      2 + 4 * (g - 3) * x + 16 * x ^ 2 + 2 * (1 - 4 * x) * dR := by
    calc (1 + dR - 4 * x) ^ 2 = (1 - 4 * x) ^ 2 + 2 * (1 - 4 * x) * dR + dR ^ 2 := by ring
      _ = 2 + 4 * (g - 3) * x + 16 * x ^ 2 + 2 * (1 - 4 * x) * dR := by rw [hdR]; ring
  rw [mul_pow, hdZ, h1, h2]
  have hdiff : (1 - 4 * x / (1 + g * x)) * (2 + 4 * (g - 1) * x + 2 * dR) -
      (2 + 4 * (g - 3) * x + 16 * x ^ 2 + 2 * (1 - 4 * x) * dR) =
      ((1 + g * x - 4 * x) * (2 + 4 * (g - 1) * x + 2 * dR) -
        (1 + g * x) * (2 + 4 * (g - 3) * x + 16 * x ^ 2 + 2 * (1 - 4 * x) * dR)) /
        (1 + g * x) := by
    have h1x : 1 - 4 * x / (1 + g * x) = (1 + g * x - 4 * x) / (1 + g * x) := by
      rw [eq_div_iff h1gx, sub_mul, div_mul_cancel₀ _ h1gx]; ring
    rw [h1x, div_mul_eq_mul_div, div_sub' h1gx]
  rw [hdiff]
  have hnum : (1 + g * x - 4 * x) * (2 + 4 * (g - 1) * x + 2 * dR) -
      (1 + g * x) * (2 + 4 * (g - 3) * x + 16 * x ^ 2 + 2 * (1 - 4 * x) * dR) =
      8 * g * x ^ 2 * (dR - (1 + 2 * x)) := by ring
  rw [hnum, div_mul_eq_mul_div]

/-- Exact sharp comparison between the Ziegler-Engesser and Reissner-Haringx critical loads
under `P_E < EA` and nonnegative Ziegler discriminant:
`zieglerCritLoad S Lb < reissnerCritLoad S Lb ↔ 2 + P_E / EA < 1 / Γ`. -/
theorem zieglerCritLoad_lt_reissnerCritLoad_iff {S : SectionStiffness} (hS : S.IsPositive)
    {Lb : ℝ} (hLb : 0 < Lb) (hPE_lt : eulerBucklingLoad S.bending Lb < S.axial)
    (hdisc : 0 ≤ 1 - 4 / S.axial *
      (eulerBucklingLoad S.bending Lb * S.shear /
        (eulerBucklingLoad S.bending Lb + S.shear))) :
    zieglerCritLoad S Lb < reissnerCritLoad S Lb ↔
      2 + eulerBucklingLoad S.bending Lb / S.axial < 1 / S.stiffnessRatio := by
  have hEA := S.axial_pos hS; have hGA := S.shear_pos hS
  set PE := eulerBucklingLoad S.bending Lb
  have hPE : 0 < PE := eulerBucklingLoad_pos (S.bending_pos hS) hLb
  have hsum : 0 < PE + S.shear := by positivity
  set x := PE / S.axial
  set g := 1 / S.stiffnessRatio
  have hx_pos : 0 < x := div_pos hPE hEA
  have hx_lt_one : x < 1 := (div_lt_one hEA).mpr hPE_lt
  have hg_pos : 0 < g := one_div_pos.mpr (S.stiffnessRatio_pos hS)
  have hg_eq : g = S.axial / S.shear := by
    dsimp only [g]; rw [S.stiffnessRatio_def, one_div_div]
  have h1gx : 0 < 1 + g * x := by positivity
  have hrad_Z_eq : 1 - 4 / S.axial * (PE * S.shear / (PE + S.shear)) =
      1 - 4 * x / (1 + g * x) := by
    dsimp only [x]; rw [hg_eq]
    congr 1; field_simp [hEA.ne', hGA.ne', hsum.ne', h1gx.ne']; ring
  have hrad_R_eq : 1 + 4 * S.reissnerBeta * PE = 1 + 4 * (g - 1) * x := by
    rw [S.reissnerBeta_def, hg_eq]; dsimp only [x]; field_simp [hEA.ne', hGA.ne']
  have hdisc_Z' : 0 ≤ 1 - 4 * x / (1 + g * x) := hrad_Z_eq ▸ hdisc
  have h4g_bound : (4 - g) * x ≤ 1 := by
    have h := sub_nonneg.mp hdisc_Z'; rw [div_le_one h1gx] at h; linarith
  have hdisc_R' : 0 < 1 + 4 * (g - 1) * x := by nlinarith [h4g_bound, hx_pos]
  set dZ := sqrt (1 - 4 * x / (1 + g * x))
  set dR := sqrt (1 + 4 * (g - 1) * x)
  have hdZ_nonneg : 0 ≤ dZ := Real.sqrt_nonneg _
  have hdR_pos : 0 < dR := Real.sqrt_pos.mpr hdisc_R'
  have hdZ_sq : dZ ^ 2 = 1 - 4 * x / (1 + g * x) := Real.sq_sqrt hdisc_Z'
  have hdR_sq : dR ^ 2 = 1 + 4 * (g - 1) * x := Real.sq_sqrt hdisc_R'.le
  have hdR1 : 0 < 1 + dR := by positivity
  have hlhs_pos : 0 < 1 + dR - 4 * x := by
    rcases le_or_gt (4 * x - 1) 0 with hle | hgt
    · linarith
    · have hgx : g * x < g := mul_lt_of_lt_one_right hg_pos hx_lt_one
      have hg_gt : 4 * x - 1 < g := by linarith [h4g_bound, hgx]
      have hsq_pos : 0 < dR ^ 2 - (4 * x - 1) ^ 2 := by
        rw [hdR_sq]; nlinarith [hg_gt, hx_pos]
      rw [show dR ^ 2 - (4 * x - 1) ^ 2 = (dR - (4 * x - 1)) * (dR + (4 * x - 1)) by ring]
        at hsq_pos
      have hdR_gt : 4 * x - 1 < dR :=
        sub_pos.mp ((mul_pos_iff_of_pos_right (by positivity)).mp hsq_pos)
      linarith
  have hlt_iff_rad : zieglerCritLoad S Lb < reissnerCritLoad S Lb ↔
      1 + dR - 4 * x < dZ * (1 + dR) := by
    rw [zieglerCritLoad_def, reissnerCritLoad_def, hrad_Z_eq, hrad_R_eq]
    change S.axial / 2 * (1 - dZ) < 2 * PE / (1 + dR) ↔ _
    rw [lt_div_iff₀ hdR1]
    have hPE_x : PE = S.axial * x := by dsimp only [x]; rw [mul_div_cancel₀ _ hEA.ne']
    rw [hPE_x]; constructor <;> (intro h; nlinarith [h, hEA])
  have hsq_lt_iff : 1 + dR - 4 * x < dZ * (1 + dR) ↔
      0 < (dZ * (1 + dR)) ^ 2 - (1 + dR - 4 * x) ^ 2 := by
    have hsum_pos : 0 < dZ * (1 + dR) + (1 + dR - 4 * x) :=
      add_pos_of_nonneg_of_pos (mul_nonneg hdZ_nonneg hdR1.le) hlhs_pos
    have hfac : (dZ * (1 + dR)) ^ 2 - (1 + dR - 4 * x) ^ 2 =
        (dZ * (1 + dR) - (1 + dR - 4 * x)) * (dZ * (1 + dR) + (1 + dR - 4 * x)) := by ring
    rw [hfac, mul_pos_iff_of_pos_right hsum_pos, sub_pos]
  have hdR_lt_iff : 0 < dR - (1 + 2 * x) ↔ 2 + x < g := by
    have h12x : 0 < 1 + 2 * x := by positivity
    have hdiff : dR ^ 2 - (1 + 2 * x) ^ 2 = (dR - (1 + 2 * x)) * (dR + (1 + 2 * x)) := by ring
    have hsq : 0 < dR - (1 + 2 * x) ↔ 0 < dR ^ 2 - (1 + 2 * x) ^ 2 := by
      rw [hdiff]; exact (mul_pos_iff_of_pos_right (add_pos hdR_pos h12x)).symm
    rw [hsq, hdR_sq, show 1 + 4 * (g - 1) * x - (1 + 2 * x) ^ 2 = 4 * x * (g - (2 + x)) by ring,
      mul_pos_iff_of_pos_left (by positivity), sub_pos]
  rw [hlt_iff_rad, hsq_lt_iff, ziegler_lt_reissner_poly h1gx.ne' hdZ_sq hdR_sq,
    mul_pos_iff_of_pos_left (by positivity), hdR_lt_iff]

/-- Strict ordering of compressive critical strains across all four beam models whenever
`Γ ≤ 4 / 9` and `2 π < s`:
`0 < ε_{Zc} < ε_{Rc} < π^2 / s^2 < ε_K < 1 / 2`. -/
theorem ziegler_reissner_euler_kirchhoff_ordering {S : SectionStiffness} (hS : S.IsPositive)
    {Lb : ℝ} (hLb : 0 < Lb) (hΓ : S.stiffnessRatio ≤ 4 / 9)
    (hs : 2 * Real.pi < S.slenderness Lb) :
    0 < zieglerCritStrain S Lb ∧
      zieglerCritStrain S Lb < reissnerCritStrain S Lb ∧
      reissnerCritStrain S Lb < Real.pi ^ 2 / S.slenderness Lb ^ 2 ∧
      Real.pi ^ 2 / S.slenderness Lb ^ 2 < kirchhoffCritStrain S Lb ∧
      kirchhoffCritStrain S Lb < 1 / 2 := by
  have hEA := S.axial_pos hS; have hGA := S.shear_pos hS
  have hs_pos := S.slenderness_pos hS hLb; have hΓ_pos := S.stiffnessRatio_pos hS
  set PE := eulerBucklingLoad S.bending Lb
  have hPE : 0 < PE := eulerBucklingLoad_pos (S.bending_pos hS) hLb
  have hPE_div : PE / S.axial = Real.pi ^ 2 / S.slenderness Lb ^ 2 :=
    eulerBucklingLoad_div_axial_eq hS hLb
  have hPE_quarter : PE / S.axial < 1 / 4 := by
    rw [hPE_div, div_lt_iff₀ (sq_pos_of_pos hs_pos)]
    have h4 : 4 * Real.pi ^ 2 < S.slenderness Lb ^ 2 := by nlinarith [Real.pi_pos, hs]
    linarith
  have hPE_lt : PE < S.axial := (div_lt_one hEA).mp (hPE_quarter.trans (by norm_num))
  have hdisc : 0 ≤ 1 - 4 / S.axial * (PE * S.shear / (PE + S.shear)) := by
    have hsum : 0 < PE + S.shear := by positivity
    have hPEng_lt : PE * S.shear / (PE + S.shear) < PE := by
      rw [div_lt_iff₀ hsum]; nlinarith [hPE]
    have hlt1 : 4 / S.axial * (PE * S.shear / (PE + S.shear)) < 1 := by
      have hPE4 : PE < S.axial / 4 := by rw [div_lt_iff₀ hEA] at hPE_quarter; linarith
      calc 4 / S.axial * (PE * S.shear / (PE + S.shear))
          < 4 / S.axial * (S.axial / 4) :=
            mul_lt_mul_of_pos_left (hPEng_lt.trans hPE4) (by positivity)
        _ = 1 := by field_simp [hEA.ne']
    exact sub_nonneg.mpr hlt1.le
  have hPZ_pos : 0 < zieglerCritLoad S Lb := (zieglerBucklingEq_roots_iff hS hLb hdisc).2.1
  have h2_lt : 2 + PE / S.axial < 1 / S.stiffnessRatio := by
    have h94 : (9 / 4 : ℝ) ≤ 1 / S.stiffnessRatio := by
      rw [le_one_div (by norm_num) hΓ_pos]; norm_num at hΓ ⊢; exact hΓ
    linarith [hPE_quarter, h94]
  have hZ_lt_R : zieglerCritLoad S Lb < reissnerCritLoad S Lb :=
    (zieglerCritLoad_lt_reissnerCritLoad_iff hS hLb hPE_lt hdisc).mpr h2_lt
  obtain ⟨_, hR_lt_E, hE_lt_K, hK_lt_half⟩ :=
    ((reissner_euler_kirchhoff_ordering hS hLb).2.2.2 hs).2.2.2 (by linarith)
  have hZR_strain : zieglerCritStrain S Lb < reissnerCritStrain S Lb := by
    rw [zieglerCritStrain_def, reissnerCritStrain_def]; exact div_lt_div_of_pos_right hZ_lt_R hEA
  exact ⟨div_pos hPZ_pos hEA, hZR_strain, hR_lt_E, hE_lt_K, hK_lt_half⟩

/-- Instantiation on an isotropic rectangular clamped-clamped column (`Lb = L / 2`, Poisson's
ratio `ν = 1 / 4`, shear factor `5 / 6`), proving `Γ = 1 / 3`, `s^2 = 108` for `h / L = 1 / 6`,
`s^2 = 432` for `h / L = 1 / 12`, and the strict critical-strain ordering
`0 < ε_{Zc} < ε_{Rc} < π^2 / s^2 < ε_K < 1 / 2` for both depth-to-span ratios. -/
theorem table5_clampedColumn_ordering {E b h L : ℝ}
    (hE : 0 < E) (hb : 0 < b) (hh : 0 < h) (hL : 0 < L) :
    let S := SectionStiffness.isotropicRectangular E (1 / 4) b h
    S.stiffnessRatio = 1 / 3 ∧
      (h / L = 1 / 6 → S.slenderness (L / 2) ^ 2 = 108) ∧
      (h / L = 1 / 12 → S.slenderness (L / 2) ^ 2 = 432) ∧
      (h / L = 1 / 6 ∨ h / L = 1 / 12 →
        0 < zieglerCritStrain S (L / 2) ∧
          zieglerCritStrain S (L / 2) < reissnerCritStrain S (L / 2) ∧
          reissnerCritStrain S (L / 2) < Real.pi ^ 2 / S.slenderness (L / 2) ^ 2 ∧
          Real.pi ^ 2 / S.slenderness (L / 2) ^ 2 < kirchhoffCritStrain S (L / 2) ∧
          kirchhoffCritStrain S (L / 2) < 1 / 2) := by
  intro S
  have hS : S.IsPositive :=
    SectionStiffness.isPositive_isotropicRectangular hE (by norm_num) hb hh
  have hLb : 0 < L / 2 := half_pos hL
  have hΓ : S.stiffnessRatio = 1 / 3 :=
    SectionStiffness.isotropicRectangular_stiffnessRatio_quarter hE.ne' hb.ne' hh.ne'
  have hsl_sq : S.slenderness (L / 2) ^ 2 = 3 * L ^ 2 / h ^ 2 :=
    SectionStiffness.isotropicRectangular_slenderness_half_sq hE hb hh
  have hs6 (hr : h / L = 1 / 6) : S.slenderness (L / 2) ^ 2 = 108 := by
    have hh_eq : h = L / 6 := by rw [div_eq_iff hL.ne'] at hr; linarith
    rw [hsl_sq, hh_eq]; field_simp [hL.ne']; norm_num
  have hs12 (hr : h / L = 1 / 12) : S.slenderness (L / 2) ^ 2 = 432 := by
    have hh_eq : h = L / 12 := by rw [div_eq_iff hL.ne'] at hr; linarith
    rw [hsl_sq, hh_eq]; field_simp [hL.ne']; norm_num
  refine ⟨hΓ, hs6, hs12, fun hratio ↦ ?_⟩
  have hs_pos : 0 < S.slenderness (L / 2) := S.slenderness_pos hS hLb
  have hs_ge : 108 ≤ S.slenderness (L / 2) ^ 2 := by
    rcases hratio with hr | hr
    · rw [hs6 hr]
    · rw [hs12 hr]; norm_num
  have hs_gt : 2 * Real.pi < S.slenderness (L / 2) := by
    have hsq_lt : (2 * Real.pi) ^ 2 < S.slenderness (L / 2) ^ 2 := by
      nlinarith [Real.pi_pos, Real.pi_lt_four, hs_ge]
    nlinarith [Real.pi_pos, hs_pos, hsq_lt]
  exact ziegler_reissner_euler_kirchhoff_ordering hS hLb (by rw [hΓ]; norm_num) hs_gt

/-- Concrete zero-parameter joint-hypothesis non-vacuity witness on
`S = SectionStiffness.isotropicRectangular 1 (1 / 4) 1 (1 / 6)` with `L = 1` (`L_b = 1 / 2`),
jointly witnessing Table 5 strict critical-strain ordering and a nontrivial `C^2` clamped-clamped
`ZieglerLinearizedODE` compressive buckling mode at `P = zieglerCritLoad S (1 / 2)`. -/
theorem nonvacuity_zieglerCritLoads_and_buckling_mode :
    let S := SectionStiffness.isotropicRectangular 1 (1 / 4) 1 (1 / 6)
    let P := zieglerCritLoad S (1 / 2)
    S.IsPositive ∧
      0 < zieglerCritStrain S (1 / 2) ∧
      zieglerCritStrain S (1 / 2) < reissnerCritStrain S (1 / 2) ∧
      reissnerCritStrain S (1 / 2) < Real.pi ^ 2 / S.slenderness (1 / 2) ^ 2 ∧
      Real.pi ^ 2 / S.slenderness (1 / 2) ^ 2 < kirchhoffCritStrain S (1 / 2) ∧
      kirchhoffCritStrain S (1 / 2) < 1 / 2 ∧
      ∃ δZab δMab : ℝ, ∃ δxs δzs δφ : ℝ → ℝ,
        DifferentiableOn ℝ δxs (Icc 0 1) ∧ DifferentiableOn ℝ δzs (Icc 0 1) ∧
        ContDiffOn ℝ 2 δφ (Icc 0 1) ∧ ZieglerLinearizedODE S 1 P δZab δMab δxs δzs δφ ∧
        LinearClampedClampedBC 1 δxs δzs δφ ∧
        ∃ ξ ∈ Icc 0 1, δxs ξ ≠ 0 ∨ δzs ξ ≠ 0 ∨ δφ ξ ≠ 0 := by
  intro S P
  have hS : S.IsPositive :=
    SectionStiffness.isPositive_isotropicRectangular one_pos (by norm_num) one_pos (by norm_num)
  have hLb : (0 : ℝ) < 1 / 2 := by norm_num
  have ht5 := table5_clampedColumn_ordering (E := 1) (b := 1) (h := 1 / 6) (L := 1)
    one_pos one_pos (by norm_num) one_pos
  obtain ⟨hΓ, hs6, _, hord_imp⟩ := ht5
  have hord := hord_imp (Or.inl (by norm_num))
  have hs_pos : 0 < S.slenderness (1 / 2) := S.slenderness_pos hS hLb
  have hs_ge : Real.pi * sqrt (4 - 1 / S.stiffnessRatio) ≤ S.slenderness (1 / 2) := by
    have hrad : (0 : ℝ) < 4 - 1 / S.stiffnessRatio := by
      dsimp only [S]; rw [hΓ]; norm_num
    have hsq : (Real.pi * sqrt (4 - 1 / S.stiffnessRatio)) ^ 2 ≤ S.slenderness (1 / 2) ^ 2 := by
      rw [mul_pow, hΓ, show (4 : ℝ) - 1 / (1 / 3) = 1 by norm_num, Real.sqrt_one, one_pow, mul_one,
        hs6 (by norm_num)]
      nlinarith [Real.pi_pos, Real.pi_lt_four]
    nlinarith [mul_pos Real.pi_pos (Real.sqrt_pos.mpr hrad), hs_pos, hsq]
  have hdisc := (zieglerDiscriminant_nonneg_iff hS hLb).2.1.mpr (Or.inr hs_ge)
  have heq : (1 / S.shear + 1 / eulerBucklingLoad S.bending (1 / 2)) * (1 - P / S.axial) * P =
      1 := ((zieglerBucklingEq_roots_iff hS hLb hdisc).1 P).mpr (Or.inl rfl)
  obtain ⟨hP, hP_ax, hP_sh⟩ := zieglerBucklingEq_bounds hS hLb heq
  have hk : zieglerWavenumber S P * 1 = 2 * Real.pi := by
    have h1 := (zieglerWavenumber_eq_pi_div_iff hS hLb P).mpr heq
    rw [h1]; ring
  have hex := ((zieglerCompressiveBifurcation_iff_bucklingEq hS one_pos hP hP_ax hP_sh).2.2
    hk.le).mpr heq
  exact ⟨hS, hord.1, hord.2.1, hord.2.2.1, hord.2.2.2.1, hord.2.2.2.2, hex⟩

end Papers.arxiv_2410_04915
