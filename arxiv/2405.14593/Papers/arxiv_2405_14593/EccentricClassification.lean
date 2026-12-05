module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elisa Maria Alessi, Inmaculada Baldomá, Mar
   Giralt, Marcel Guardia, Alexandre Pousse, "On the role of the fast oscillations in the
   secular dynamics of the lunar coplanar perturbation on Galileo satellites", arXiv:2405.14593
   (v1), https://arxiv.org/abs/2405.14593. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2405_14593.EccentricGeneral
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Angle

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Classification of Non-Circular Critical Points (`\ref{thm:AveragedHam_generalcase}`)

Global bifurcation and stability classification of eccentric (`e \ne 0`) critical points of the
slow-fast Delaunay $h$-averaged system `rHAVField` on `\mathbb{T} \times (0, L / 2)` for
`arXiv:2405.14593v1` (compiled `Averaged.tex`, Section 3.1 and Section 4.8 conclusion):

* `LStarCrit`, `hatGamma0Ecc`, `hatGamma1Ecc`, `hatGamma2Ecc`, `hatGamma3Ecc`, `hatGammaStarEcc`:
  the critical action `L_* = L_*(s_{\max})` and dimensionless bifurcation curves `\hat\Gamma_0`,
  `\hat\Gamma_1(L)`, `\hat\Gamma_2(L)`, `\hat\Gamma_3(L)`, and `\hat\Gamma_*(L)` of Theorem
  `\ref{thm:AveragedHam_generalcase}`.
* `rem_AveragedHam_bounds`: Remark 3.5 quantitative enclosures (`\hat\Gamma_0 = m \hat y_{\min}`,
  interval bounds on `\hat\Gamma_{1,2,3}`, monotonicity, and curve ordering).
* `rHAVFieldAngle`, `rHAVField_eq_zero_angle`, `rHAVFieldAngle_eq_zero_iff`: lift of the
  $2\pi$-periodic Delaunay $h$-averaged vector field to `Real.Angle \times \mathbb{R}` and
  reduction of arbitrary equilibria on `\mathbb{T} \times (0, L / 2)` to `\theta \in \{0, \pi\}`.
* `thm_AveragedHam_generalcase`: complete repaired classification of critical points on
  `\mathbb{T} \times [L \hat y_{\min}, L / 2]` (with exact interior stability on `(0, L / 2)` and
  collision-free characterization on `[L \hat y_{\mathrm{col}}, L / 2]`) across both regimes
  `L \in [L_{\min}, L_*]` and `L \in (L_*, L_{\max}]`.
* `erratum_thm34_collision_and_boundary`: genuine-carrier counterexamples showing that
  `\Gamma \in [L \hat\Gamma_0, L \hat\Gamma_+(\hat y_{\mathrm{col}}; L))` violates the collision
  condition `y / L \ge \hat y_{\mathrm{col}}` (`\eqref{remark_col}`) and `\Gamma = L \hat\Gamma_3`
  hits the circular boundary `y = L / 2` outside `\eqref{def:DomainDelaunay}` (`h = 0`, `det = 0`).
* `nonvacuity_galileo_eccentric_three_equilibria`: explicit Galileo witness (`L = LGalileo`,
  `\Gamma = 0.038 \, LGalileo`) realizing all three interior collision-free eccentric equilibria
  simultaneously under standard Lean axioms.

## Source correspondence

- Compiled source `Averaged.tex` (`arXiv:2405.14593v1`), Section 3.1 (L737–805,
  `\label{thm:AveragedHam_generalcase}` and Remark at L793–805) and Section 4.8 (L2617–2625).

## Notes

* Linear center/saddle assignments in Theorem 3.5 inherit the inverted sign
  from Section 4.8 (`Averaged.tex` L2568): `(0, y_+)` and `(\pi, y_-^2)` are linear centers, while
  `(\pi, y_-)` and `(\pi, y_-^1)` are Lyapunov-unstable saddles.
* Theorem `\ref{thm:AveragedHam_generalcase}` states that all listed critical points satisfy
  `\eqref{def:DomainDelaunay}` (`y \in (0, L / 2)`) and `\eqref{remark_col}`
  (`y / L \ge \hat y_{\mathrm{col}}`), whereas the proof in Sections 4.6–4.8 classifies roots on
  `y / L \in [\hat y_{\min}, 1 / 2]`: for
  `\Gamma \in [L \hat\Gamma_0, L \hat\Gamma_+(\hat y_{\mathrm{col}}; L))` the `(0, y_+)` root has
  `y_+ / L < \hat y_{\mathrm{col}}`, and at `\Gamma = L \hat\Gamma_3(L)` (and `(\pi, y_-^2)` at
  `\Gamma = L \hat\Gamma_2(L)`) the root lies on `y = L / 2` where `h = 0`.
-/

public section

namespace Papers.arxiv_2405_14593

open Real Set

/-! ### Section 1: Bifurcation Thresholds and Remark 3.5 (`rem_AveragedHam_bounds`) -/

/-- Critical Delaunay action `L_* = L_*(s_{\max}) \approx 97590.903` separating the monotone and
unimodal regimes of `\hat\Gamma_-(\cdot; L)` in Theorem `\ref{thm:AveragedHam_generalcase}`. -/
noncomputable def LStarCrit : ℝ := LStar sMax

/-- Constant threshold `\hat\Gamma_0 = \hat\Gamma_{\min}^+ = m \hat y_{\min} \approx 0.013584`
in Theorem `\ref{thm:AveragedHam_generalcase}`. -/
noncomputable def hatGamma0Ecc : ℝ := hatGammaMinPlus

/-- Lower `(\pi, y)` bifurcation curve `\hat\Gamma_1(L) = \hat\Gamma_{\min}^-(L)` in Theorem
`\ref{thm:AveragedHam_generalcase}`. -/
noncomputable def hatGamma1Ecc (L : ℝ) : ℝ := hatGammaMinNeg L

/-- Circular-boundary `(\pi, y)` bifurcation curve `\hat\Gamma_2(L) = \hat\Gamma_{\max}^-(L)` in
Theorem `\ref{thm:AveragedHam_generalcase}`. -/
noncomputable def hatGamma2Ecc (L : ℝ) : ℝ := hatGammaMaxNeg L

/-- Upper `(0, y)` bifurcation curve `\hat\Gamma_3(L) = \hat\Gamma_{\max}^+(L)` in Theorem
`\ref{thm:AveragedHam_generalcase}`. -/
noncomputable def hatGamma3Ecc (L : ℝ) : ℝ := hatGammaMaxPlus L

/-- Turning-point `(\pi, y)` bifurcation curve `\hat\Gamma_*(L) = \hat\Gamma_*^-(L)` in Theorem
`\ref{thm:AveragedHam_generalcase}`. -/
noncomputable def hatGammaStarEcc (L : ℝ) : ℝ := hatGammaStarNeg L

lemma LStarCrit_def : LStarCrit = LStar sMax := by rfl
lemma hatGamma0Ecc_def : hatGamma0Ecc = hatGammaMinPlus := by rfl
lemma hatGamma1Ecc_def (L : ℝ) : hatGamma1Ecc L = hatGammaMinNeg L := by rfl
lemma hatGamma2Ecc_def (L : ℝ) : hatGamma2Ecc L = hatGammaMaxNeg L := by rfl
lemma hatGamma3Ecc_def (L : ℝ) : hatGamma3Ecc L = hatGammaMaxPlus L := by rfl
lemma hatGammaStarEcc_def (L : ℝ) : hatGammaStarEcc L = hatGammaStarNeg L := by rfl

/-- Quantitative enclosures, monotonicity, and curve ordering for `L_*`, `\hat\Gamma_0`,
`\hat\Gamma_{1,2,3}(L)`, and `\hat\Gamma_*(L)` (Remark at `Averaged.tex` L793–805 and L2617–2625).
-/
theorem rem_AveragedHam_bounds :
    (97580 < LStarCrit ∧ LStarCrit < 97600) ∧
    (23890 < aStar sMax ∧ aStar sMax < 23897) ∧
    LStarCrit ∈ Set.Ioo LMin LMax ∧
    hatGamma0Ecc = mResonance * hatYMin ∧
    (0.013584 < hatGamma0Ecc ∧ hatGamma0Ecc < 0.013585) ∧
    StrictAntiOn hatGamma1Ecc (Set.Icc LMin LMax) ∧
    StrictAntiOn hatGamma2Ecc (Set.Icc LMin LMax) ∧
    StrictMonoOn hatGamma3Ecc (Set.Icc LMin LMax) ∧
    StrictAntiOn hatGammaStarEcc (Set.Icc LStarCrit LMax) ∧
    hatGammaStarEcc LStarCrit = hatGamma2Ecc LStarCrit ∧
    (∀ L ∈ Set.Ioc LStarCrit LMax, hatGamma2Ecc L < hatGammaStarEcc L) ∧
    (∀ L ∈ Set.Icc LMin LMax,
      hatGamma1Ecc L ∈ Set.Icc (2 / 5 * hatGamma0Ecc) hatGamma0Ecc ∧
      hatGamma2Ecc L ∈ Set.Icc (1 / 5 * mResonance) (1 / 2 * mResonance) ∧
      hatGamma3Ecc L ∈ Set.Icc (1 / 2 * mResonance) (3 / 4 * mResonance) ∧
      hatGamma1Ecc L < hatGamma0Ecc ∧
      hatGamma0Ecc < hatGamma2Ecc L ∧
      hatGamma2Ecc L ≤ hatGammaStarEcc L ∧
      hatGammaStarEcc L < hatGamma3Ecc L) := by
  rw [LStarCrit_def, hatGamma0Ecc_def, show hatGamma1Ecc = hatGammaMinNeg from rfl,
    show hatGamma2Ecc = hatGammaMaxNeg from rfl, show hatGamma3Ecc = hatGammaMaxPlus from rfl,
    show hatGammaStarEcc = hatGammaStarNeg from rfl]
  refine ⟨LStar_sMax_bounds, aStar_sMax_bounds, LStar_sMax_mem_Ioo,
    by rw [hatGammaMinPlus_def, mul_comm], hatGammaMinPlus_bounds,
    lem_Gammanegincreasing.2.1, lem_Gammanegincreasing.2.2.1,
    (prop_fixedpointscasepos ⟨le_rfl, LMin_lt_LMax.le⟩).1,
    lem_Gammanegincreasing.2.2.2.2.1, rmk_positionGammaast.1, rmk_positionGammaast.2.1,
    fun L hL ↦ ?_⟩
  have hL_ioc : L ∈ Set.Ioc 0 LMax := ⟨LMin_pos.trans_le hL.1, hL.2⟩
  have h12 := lem_Gammanegincreasing.2.2.2.2.2.2.2.2.1 L hL
  have h3 := hatGammaMaxPlus_mem_Ioo hL_ioc
  have hord := rmk_positionGammaast.2.2 L hL
  exact ⟨h12.1, h12.2, ⟨by linarith [h3.1], h3.2.le⟩, hord.1, hord.2.1, hord.2.2.1, hord.2.2.2⟩

/-! ### Section 2: Torus Lift `rHAVFieldAngle` and Angle Reduction -/

/-- The slow-fast Delaunay $h$-averaged vector field lifted to the phase space
`\mathbb{T} \times \mathbb{R} = Real.Angle \times \mathbb{R}`. -/
noncomputable def rHAVFieldAngle (L Γ : ℝ) (p : Real.Angle × ℝ) : ℝ × ℝ :=
  rHAVField L Γ (p.1.toReal, p.2)

lemma rHAVFieldAngle_def (L Γ : ℝ) (p : Real.Angle × ℝ) :
    rHAVFieldAngle L Γ p = rHAVField L Γ (p.1.toReal, p.2) := by rfl

/-- Evaluating `rHAVFieldAngle` at a coerced real angle `(x : Real.Angle)` agrees identically with
`rHAVField` by $2\pi$-periodicity of `\cos` and `\sin`. -/
@[simp] theorem rHAVFieldAngle_coe (L Γ x y : ℝ) :
    rHAVFieldAngle L Γ ((x : Real.Angle), y) = rHAVField L Γ (x, y) := by
  rw [rHAVFieldAngle_def, rHAVField_def, rHAVField_def, rHAVFieldX_def, rHAVFieldX_def,
    rHAVFieldY_def, rHAVFieldY_def, Real.Angle.cos_toReal, Real.Angle.sin_toReal,
    Real.Angle.cos_coe, Real.Angle.sin_coe]

/-- On the elliptic prograde domain `0 < L`, `y \in (0, L / 2)`, `\Gamma \in (0, y / 2)`, every
equilibrium `(x, y)` of `rHAVField` satisfies `\sin x = 0` (equivalently `(x : Real.Angle) = 0`
or `(x : Real.Angle) = \pi`) and reduces to `FCalPos y \Gamma L = 0` or `FCalNeg y \Gamma L = 0`. -/
theorem rHAVField_eq_zero_angle {L y Γ x : ℝ} (hL : 0 < L)
    (hy : y ∈ Set.Ioo (0 : ℝ) (L / 2)) (hΓ : Γ ∈ Set.Ioo (0 : ℝ) (y / 2)) :
    rHAVField L Γ (x, y) = (0, 0) ↔
      ((x : Real.Angle) = 0 ∧ FCalPos y Γ L = 0) ∨
        ((x : Real.Angle) = (Real.pi : Real.Angle) ∧ FCalNeg y Γ L = 0) := by
  have hp1 : 0 < P1 y Γ := P1_pos_of_Ioo hy.1 hΓ
  have hh_ne : hEcc L y Γ ≠ 0 := (hEcc_pos hL hy hΓ).ne'
  constructor
  · intro h0
    have hy0 : hEcc L y Γ * Real.sin x = 0 := by
      rw [← rHAVFieldY_eq_ecc]; exact (Prod.mk.inj h0).2
    have hsin0 : Real.Angle.sin (x : Real.Angle) = 0 := by
      rw [Real.Angle.sin_coe]; exact (mul_eq_zero.mp hy0).resolve_left hh_ne
    rcases Real.Angle.sin_eq_zero_iff.mp hsin0 with hx0 | hxpi
    · left
      have hcos1 : Real.cos x = 1 := by
        rw [← Real.Angle.cos_coe, hx0, Real.Angle.cos_zero]
      have hx_eq : rHAVFieldX L y Γ x = rHAVFieldX L y Γ 0 := by
        rw [rHAVFieldX_def, rHAVFieldX_def, hcos1, Real.cos_zero]
      exact ⟨hx0, (rHAVFieldX_zero_iff_FCalPos hL hy.1 hp1).mp (hx_eq ▸ (Prod.mk.inj h0).1)⟩
    · right
      have hcos_neg : Real.cos x = -1 := by
        rw [← Real.Angle.cos_coe, hxpi, Real.Angle.cos_coe, Real.cos_pi]
      have hx_eq : rHAVFieldX L y Γ x = rHAVFieldX L y Γ Real.pi := by
        rw [rHAVFieldX_def, rHAVFieldX_def, hcos_neg, Real.cos_pi]
      exact ⟨hxpi, (rHAVFieldX_pi_iff_FCalNeg hL hy.1 hp1).mp (hx_eq ▸ (Prod.mk.inj h0).1)⟩
  · rintro (⟨hx0, hFp⟩ | ⟨hxpi, hFn⟩)
    · have hrw : rHAVField L Γ (x, y) = rHAVField L Γ (0, y) := by
        rw [← rHAVFieldAngle_coe, hx0, ← Real.Angle.coe_zero, rHAVFieldAngle_coe]
      rw [hrw, rHAVField_def, Prod.mk.injEq]
      exact ⟨(rHAVFieldX_zero_iff_FCalPos hL hy.1 hp1).mpr hFp,
        (rHAVFieldY_eq_zero_at_zero_pi L y Γ).1⟩
    · have hrw : rHAVField L Γ (x, y) = rHAVField L Γ (Real.pi, y) := by
        rw [← rHAVFieldAngle_coe, hxpi, rHAVFieldAngle_coe]
      rw [hrw, rHAVField_def, Prod.mk.injEq]
      exact ⟨(rHAVFieldX_pi_iff_FCalNeg hL hy.1 hp1).mpr hFn,
        (rHAVFieldY_eq_zero_at_zero_pi L y Γ).2⟩

/-- Torus equilibrium characterization on `Real.Angle \times (0, L / 2)`: `(\theta, y)` is a zero
of `rHAVFieldAngle L \Gamma` if and only if `\theta = 0` and `rHAVField L \Gamma (0, y) = (0, 0)`
or `\theta = \pi` and `rHAVField L \Gamma (\pi, y) = (0, 0)`. -/
theorem rHAVFieldAngle_eq_zero_iff {L y Γ : ℝ} {θ : Real.Angle} (hL : 0 < L)
    (hy : y ∈ Set.Ioo (0 : ℝ) (L / 2)) (hΓ : Γ ∈ Set.Ioo (0 : ℝ) (y / 2)) :
    rHAVFieldAngle L Γ (θ, y) = (0, 0) ↔
      (θ = 0 ∧ rHAVField L Γ (0, y) = (0, 0)) ∨
        (θ = (Real.pi : Real.Angle) ∧ rHAVField L Γ (Real.pi, y) = (0, 0)) := by
  induction θ using Real.Angle.induction_on with | h x =>
  have hp1 : 0 < P1 y Γ := P1_pos_of_Ioo hy.1 hΓ
  rw [rHAVFieldAngle_coe, rHAVField_eq_zero_angle hL hy hΓ]
  have h0_iff : rHAVField L Γ (0, y) = (0, 0) ↔ FCalPos y Γ L = 0 := by
    rw [rHAVField_def, Prod.mk.injEq, and_iff_left (rHAVFieldY_eq_zero_at_zero_pi L y Γ).1,
      rHAVFieldX_zero_iff_FCalPos hL hy.1 hp1]
  have hpi_iff : rHAVField L Γ (Real.pi, y) = (0, 0) ↔ FCalNeg y Γ L = 0 := by
    rw [rHAVField_def, Prod.mk.injEq, and_iff_left (rHAVFieldY_eq_zero_at_zero_pi L y Γ).2,
      rHAVFieldX_pi_iff_FCalNeg hL hy.1 hp1]
  rw [h0_iff, hpi_iff]

/-! ### Section 3: Action Ordering and Section 3.1 Classification (`thm_AveragedHam_generalcase`) -/

private lemma hatGammaNeg_lt_hatGammaPos {L yHat : ℝ} (hL : L ∈ Set.Ioc (0 : ℝ) LMax)
    (hy : yHat ∈ Set.Icc hatYMin (1 / 2)) :
    hatGammaNeg yHat L < hatGammaPos yHat L := by
  have hy0 : 0 < yHat := hatYMin_pos.trans_le hy.1
  have hs_neg : sNegFun yHat L < mResonance := (sNegFun_mem_Ioo ⟨hy0, hy.2⟩ hL).2
  have hs_pos : mResonance ≤ sPosFun yHat L := by
    rcases eq_or_lt_of_le hy.1 with rfl | hlt
    · rw [sPosFun_hatYMin hL]
    · exact (sPosFun_mem_Ioo_of_gt ⟨hlt, hy.2⟩ hL).1.le
  rw [hatGammaNeg_def, hatGammaPos_def]
  exact mul_lt_mul_of_pos_left (hs_neg.trans_le hs_pos) hy0

private lemma yPlus_lt_yNeg_of_le {L Γ : ℝ} (hL : L ∈ Set.Icc LMin LStarCrit)
    (hΓ : Γ ∈ Set.Icc (L * hatGamma0Ecc) (L * hatGamma2Ecc L)) :
    yPlus Γ L < yNeg Γ L := by
  rw [LStarCrit_def] at hL; rw [hatGamma0Ecc_def, hatGamma2Ecc_def] at hΓ
  have hL_ioc : L ∈ Set.Ioc 0 LMax := ⟨LMin_pos.trans_le hL.1, hL.2.trans LStar_sMax_mem_Ioo.2.le⟩
  have hord := rmk_positionGammaast.2.2 L ⟨hL.1, hL.2.trans LStar_sMax_mem_Ioo.2.le⟩
  have hG_pos : Γ / L ∈ Set.Icc hatGammaMinPlus (hatGammaMaxPlus L) :=
    ⟨(le_div_iff₀ hL_ioc.1).mpr (by linarith [hΓ.1]),
     ((div_le_iff₀ hL_ioc.1).mpr (by linarith [hΓ.2])).trans (hord.2.2.1.trans hord.2.2.2.le)⟩
  have hG_neg : Γ / L ∈ Set.Icc (hatGammaMinNeg L) (hatGammaMaxNeg L) :=
    ⟨hord.1.le.trans hG_pos.1, (div_le_iff₀ hL_ioc.1).mpr (by linarith [hΓ.2])⟩
  obtain ⟨hyP, heqP⟩ := yHatPlus_spec hL_ioc hG_pos
  obtain ⟨hyN, heqN⟩ := yHatNeg_spec hL hG_neg
  have hlt_hat : yHatPlus (Γ / L) L < yHatNeg (Γ / L) L := by
    by_contra hge; push Not at hge
    have hm := (lem_Gammanegincreasing.2.2.2.2.2.2.2.2.2.1 L hL).monotoneOn hyN hyP hge
    have hstrict := hatGammaNeg_lt_hatGammaPos hL_ioc hyP
    linarith
  rw [yPlus_def, yNeg_def]; exact mul_lt_mul_of_pos_left hlt_hat hL_ioc.1

private lemma yPlus_lt_yNeg1_of_gt {L Γ : ℝ} (hL : L ∈ Set.Ioc LStarCrit LMax)
    (hΓ : Γ ∈ Set.Icc (L * hatGamma0Ecc) (L * hatGammaStarEcc L)) :
    yPlus Γ L < yNeg1 Γ L := by
  rw [LStarCrit_def] at hL; rw [hatGamma0Ecc_def, hatGammaStarEcc_def] at hΓ
  have hL_ioc : L ∈ Set.Ioc 0 LMax :=
    ⟨LMin_pos.trans_le (LStar_sMax_mem_Ioo.1.le.trans hL.1.le), hL.2⟩
  have hym := yHatMax_mem_Ioo hL
  have hord := rmk_positionGammaast.2.2 L ⟨LStar_sMax_mem_Ioo.1.le.trans hL.1.le, hL.2⟩
  have hG_pos : Γ / L ∈ Set.Icc hatGammaMinPlus (hatGammaMaxPlus L) :=
    ⟨(le_div_iff₀ hL_ioc.1).mpr (by linarith [hΓ.1]),
     ((div_le_iff₀ hL_ioc.1).mpr (by linarith [hΓ.2])).trans hord.2.2.2.le⟩
  have hG_neg : Γ / L ∈ Set.Icc (hatGammaMinNeg L) (hatGammaStarNeg L) :=
    ⟨hord.1.le.trans hG_pos.1, (div_le_iff₀ hL_ioc.1).mpr (by linarith [hΓ.2])⟩
  obtain ⟨hyP, heqP⟩ := yHatPlus_spec hL_ioc hG_pos
  obtain ⟨hyN, heqN⟩ := yHatNeg1_spec hL hG_neg
  have hlt_hat : yHatPlus (Γ / L) L < yHatNeg1 (Γ / L) L := by
    by_contra hge; push Not at hge
    have hyN_full : yHatNeg1 (Γ / L) L ∈ Set.Icc hatYMin (1 / 2) := ⟨hyN.1, hyN.2.trans hym.2.le⟩
    have hm := (hatGammaPos_strictMonoOn hL_ioc).monotoneOn hyN_full hyP hge
    have hstrict := hatGammaNeg_lt_hatGammaPos hL_ioc hyN_full
    linarith
  rw [yPlus_def, yNeg1_def]; exact mul_lt_mul_of_pos_left hlt_hat hL_ioc.1

private lemma pos_root_iff_of_mem {L Γ y : ℝ} (hL : L ∈ Set.Icc LMin LMax)
    (hy : y ∈ Set.Icc (L * hatYMin) (L / 2)) (hΓ : Γ ∈ Set.Ioo (0 : ℝ) (y / 2)) :
    rHAVField L Γ (0, y) = (0, 0) ↔
      Γ ∈ Set.Icc (L * hatGamma0Ecc) (L * hatGamma3Ecc L) ∧ y = yPlus Γ L := by
  rw [hatGamma0Ecc_def, hatGamma3Ecc_def]
  have hL_ioc : L ∈ Set.Ioc 0 LMax := ⟨LMin_pos.trans_le hL.1, hL.2⟩
  have hpos := prop_fixedpointscasepos hL
  have hy_div : y / L ∈ Set.Icc hatYMin (1 / 2) :=
    ⟨(le_div_iff₀ hL_ioc.1).mpr (by linarith [hy.1]),
     (div_le_iff₀ hL_ioc.1).mpr (by linarith [hy.2])⟩
  have hG_div : Γ / L ∈ Set.Ioo (0 : ℝ) ((y / L) / 2) :=
    ⟨div_pos hΓ.1 hL_ioc.1, by
      rw [div_div, div_lt_div_iff₀ hL_ioc.1 (mul_pos hL_ioc.1 two_pos)]; nlinarith [hL_ioc.1, hΓ.2]⟩
  have hy_eq : L * (y / L) = y := mul_div_cancel₀ y hL_ioc.1.ne'
  have hΓ_eq : L * (Γ / L) = Γ := mul_div_cancel₀ Γ hL_ioc.1.ne'
  constructor
  · intro h0
    have hG_in : Γ / L ∈ Set.Icc hatGammaMinPlus (hatGammaMaxPlus L) := by
      by_contra hnot
      exact hpos.2.2.2.2.1 (Γ / L) hnot (y / L) hy_div hG_div (by rwa [hΓ_eq, hy_eq])
    obtain ⟨_, -, huniq⟩ := hpos.2.2.2.2.2.1 (Γ / L) hG_in
    have hy_val : y / L = yHatPlus (Γ / L) L :=
      (huniq (y / L) ⟨hy_div, hG_div, by rwa [hΓ_eq, hy_eq]⟩).trans
        (huniq (yHatPlus (Γ / L) L) (hpos.2.2.2.2.2.2.1 (Γ / L) hG_in)).symm
    exact ⟨⟨by linarith [(le_div_iff₀ hL_ioc.1).mp hG_in.1],
      by linarith [(div_le_iff₀ hL_ioc.1).mp hG_in.2]⟩,
      by rw [yPlus_def, ← hy_val, hy_eq]⟩
  · rintro ⟨hG_in, rfl⟩
    have hG_cc : Γ / L ∈ Set.Icc hatGammaMinPlus (hatGammaMaxPlus L) :=
      ⟨(le_div_iff₀ hL_ioc.1).mpr (by linarith [hG_in.1]),
       (div_le_iff₀ hL_ioc.1).mpr (by linarith [hG_in.2])⟩
    have hsp := hpos.2.2.2.2.2.2.1 (Γ / L) hG_cc
    rw [yPlus_def]; rw [hΓ_eq] at hsp; exact hsp.2.2

private lemma yPlus_mem_and_Gamma {L Γ : ℝ} (hL : L ∈ Set.Icc LMin LMax)
    (hΓ : Γ ∈ Set.Ico (L * hatGamma0Ecc) (L * hatGamma3Ecc L)) :
    yPlus Γ L ∈ Set.Ico (L * hatYMin) (L / 2) ∧
      Γ ∈ Set.Ioo (0 : ℝ) (yPlus Γ L / 2) ∧
      rHAVField L Γ (0, yPlus Γ L) = (0, 0) ∧
      IsLinearCenter (eccJac 1 L (yPlus Γ L) Γ) := by
  rw [hatGamma0Ecc_def, hatGamma3Ecc_def] at hΓ
  have hL_ioc : L ∈ Set.Ioc 0 LMax := ⟨LMin_pos.trans_le hL.1, hL.2⟩
  have hG_cc : Γ / L ∈ Set.Icc hatGammaMinPlus (hatGammaMaxPlus L) :=
    ⟨(le_div_iff₀ hL_ioc.1).mpr (by linarith [hΓ.1]),
     (div_le_iff₀ hL_ioc.1).mpr (by linarith [hΓ.2])⟩
  have hsp := (prop_fixedpointscasepos hL).2.2.2.2.2.2.1 (Γ / L) hG_cc
  have hst := prop_fixedpointscharacter.1 L hL Γ hΓ
  have hΓ_eq : L * (Γ / L) = Γ := mul_div_cancel₀ Γ hL_ioc.1.ne'
  have hΓ_oo : Γ ∈ Set.Ioo (0 : ℝ) (yPlus Γ L / 2) :=
    ⟨by nlinarith [hL_ioc.1, hsp.2.1.1, hΓ_eq],
     by rw [yPlus_def]; nlinarith [hL_ioc.1, hsp.2.1.2, hΓ_eq]⟩
  have hr0 : rHAVField L Γ (0, yPlus Γ L) = (0, 0) := by
    rw [yPlus_def]; rw [hΓ_eq] at hsp; exact hsp.2.2
  exact ⟨hst.1, hΓ_oo, hr0, hst.2⟩

/-- **Repaired Theorem `\ref{thm:AveragedHam_generalcase}`** (Section 3.1): complete classification
of non-circular critical points `(\theta, y) \in \mathbb{T} \times [L \hat y_{\min}, L / 2)` of the
$h$-averaged Delaunay vector field `rHAVFieldAngle` satisfying `\Gamma / y \in (0, 1 / 2)` across
both regimes `L \in [L_{\min}, L_*]` and `L \in (L_*, L_{\max}]`, with exact ordering of actions,
repaired linear/Lyapunov stability, boundary behavior at `\Gamma = L \hat\Gamma_2(L)` and
`\Gamma = L \hat\Gamma_3(L)`, and collision-free characterization `y \ge L \hat y_{\mathrm{col}}`.
-/
theorem thm_AveragedHam_generalcase :
    (∀ L ∈ Set.Icc LMin LStarCrit,
      (∀ Γ : ℝ, Γ ∉ Set.Icc (L * hatGamma1Ecc L) (L * hatGamma3Ecc L) →
        ∀ θ : Real.Angle, ∀ y ∈ Set.Ico (L * hatYMin) (L / 2), Γ ∈ Set.Ioo 0 (y / 2) →
          rHAVFieldAngle L Γ (θ, y) ≠ (0, 0)) ∧
      (∀ Γ ∈ Set.Ico (L * hatGamma1Ecc L) (L * hatGamma0Ecc),
        yNeg Γ L ∈ Set.Ico (L * hatYMin) (L / 2) ∧ Γ ∈ Set.Ioo 0 (yNeg Γ L / 2) ∧
        IsLinearSaddle (eccJac (-1) L (yNeg Γ L) Γ) ∧
        ¬ ODE.IsLyapunovStable (rHAVField L Γ) (Real.pi, yNeg Γ L) ∧
        ∀ θ : Real.Angle, ∀ y ∈ Set.Ico (L * hatYMin) (L / 2),
          (Γ ∈ Set.Ioo 0 (y / 2) ∧ rHAVFieldAngle L Γ (θ, y) = (0, 0)) ↔
            θ = (Real.pi : Real.Angle) ∧ y = yNeg Γ L) ∧
      (∀ Γ ∈ Set.Ico (L * hatGamma0Ecc) (L * hatGamma2Ecc L),
        yPlus Γ L < yNeg Γ L ∧
        yPlus Γ L ∈ Set.Ico (L * hatYMin) (L / 2) ∧ yNeg Γ L ∈ Set.Ico (L * hatYMin) (L / 2) ∧
        IsLinearCenter (eccJac 1 L (yPlus Γ L) Γ) ∧
        IsLinearSaddle (eccJac (-1) L (yNeg Γ L) Γ) ∧
        ¬ ODE.IsLyapunovStable (rHAVField L Γ) (Real.pi, yNeg Γ L) ∧
        ∀ θ : Real.Angle, ∀ y ∈ Set.Ico (L * hatYMin) (L / 2),
          (Γ ∈ Set.Ioo 0 (y / 2) ∧ rHAVFieldAngle L Γ (θ, y) = (0, 0)) ↔
            (θ = 0 ∧ y = yPlus Γ L) ∨ (θ = (Real.pi : Real.Angle) ∧ y = yNeg Γ L)) ∧
      (∀ Γ ∈ Set.Ico (L * hatGamma2Ecc L) (L * hatGamma3Ecc L),
        yPlus Γ L ∈ Set.Ico (L * hatYMin) (L / 2) ∧
        IsLinearCenter (eccJac 1 L (yPlus Γ L) Γ) ∧
        ∀ θ : Real.Angle, ∀ y ∈ Set.Ico (L * hatYMin) (L / 2),
          (Γ ∈ Set.Ioo 0 (y / 2) ∧ rHAVFieldAngle L Γ (θ, y) = (0, 0)) ↔
            θ = 0 ∧ y = yPlus Γ L)) ∧
    (∀ L ∈ Set.Ioc LStarCrit LMax,
      (∀ Γ : ℝ, Γ ∉ Set.Icc (L * hatGamma1Ecc L) (L * hatGamma3Ecc L) →
        ∀ θ : Real.Angle, ∀ y ∈ Set.Ico (L * hatYMin) (L / 2), Γ ∈ Set.Ioo 0 (y / 2) →
          rHAVFieldAngle L Γ (θ, y) ≠ (0, 0)) ∧
      (∀ Γ ∈ Set.Ico (L * hatGamma1Ecc L) (L * hatGamma0Ecc),
        yNeg1 Γ L ∈ Set.Ico (L * hatYMin) (L * yHatMax L) ∧
        IsLinearSaddle (eccJac (-1) L (yNeg1 Γ L) Γ) ∧
        ¬ ODE.IsLyapunovStable (rHAVField L Γ) (Real.pi, yNeg1 Γ L) ∧
        ∀ θ : Real.Angle, ∀ y ∈ Set.Ico (L * hatYMin) (L / 2),
          (Γ ∈ Set.Ioo 0 (y / 2) ∧ rHAVFieldAngle L Γ (θ, y) = (0, 0)) ↔
            θ = (Real.pi : Real.Angle) ∧ y = yNeg1 Γ L) ∧
      (∀ Γ ∈ Set.Icc (L * hatGamma0Ecc) (L * hatGamma2Ecc L),
        yPlus Γ L < yNeg1 Γ L ∧
        yPlus Γ L ∈ Set.Ico (L * hatYMin) (L / 2) ∧ yNeg1 Γ L ∈ Set.Ico (L * hatYMin) (L / 2) ∧
        IsLinearCenter (eccJac 1 L (yPlus Γ L) Γ) ∧
        IsLinearSaddle (eccJac (-1) L (yNeg1 Γ L) Γ) ∧
        ¬ ODE.IsLyapunovStable (rHAVField L Γ) (Real.pi, yNeg1 Γ L) ∧
        ∀ θ : Real.Angle, ∀ y ∈ Set.Ico (L * hatYMin) (L / 2),
          (Γ ∈ Set.Ioo 0 (y / 2) ∧ rHAVFieldAngle L Γ (θ, y) = (0, 0)) ↔
            (θ = 0 ∧ y = yPlus Γ L) ∨ (θ = (Real.pi : Real.Angle) ∧ y = yNeg1 Γ L)) ∧
      (∀ Γ ∈ Set.Ioo (L * hatGamma2Ecc L) (L * hatGammaStarEcc L),
        0 < yPlus Γ L ∧ yPlus Γ L < yNeg1 Γ L ∧ yNeg1 Γ L < yNeg2 Γ L ∧ yNeg2 Γ L < L / 2 ∧
        IsLinearCenter (eccJac 1 L (yPlus Γ L) Γ) ∧
        IsLinearSaddle (eccJac (-1) L (yNeg1 Γ L) Γ) ∧
        ¬ ODE.IsLyapunovStable (rHAVField L Γ) (Real.pi, yNeg1 Γ L) ∧
        IsLinearCenter (eccJac (-1) L (yNeg2 Γ L) Γ) ∧
        ∀ θ : Real.Angle, ∀ y ∈ Set.Ico (L * hatYMin) (L / 2),
          (Γ ∈ Set.Ioo 0 (y / 2) ∧ rHAVFieldAngle L Γ (θ, y) = (0, 0)) ↔
            (θ = 0 ∧ y = yPlus Γ L) ∨ (θ = (Real.pi : Real.Angle) ∧ y = yNeg1 Γ L) ∨
              (θ = (Real.pi : Real.Angle) ∧ y = yNeg2 Γ L)) ∧
      (let Γ := L * hatGammaStarEcc L
       yPlus Γ L < L * yHatMax L ∧ L * yHatMax L < L / 2 ∧
       IsLinearCenter (eccJac 1 L (yPlus Γ L) Γ) ∧
       IsNilpotentParabolic (eccJac (-1) L (L * yHatMax L) Γ) ∧
       ∀ θ : Real.Angle, ∀ y ∈ Set.Ico (L * hatYMin) (L / 2),
         (Γ ∈ Set.Ioo 0 (y / 2) ∧ rHAVFieldAngle L Γ (θ, y) = (0, 0)) ↔
           (θ = 0 ∧ y = yPlus Γ L) ∨ (θ = (Real.pi : Real.Angle) ∧ y = L * yHatMax L)) ∧
      (∀ Γ ∈ Set.Ioo (L * hatGammaStarEcc L) (L * hatGamma3Ecc L),
        yPlus Γ L ∈ Set.Ico (L * hatYMin) (L / 2) ∧
        IsLinearCenter (eccJac 1 L (yPlus Γ L) Γ) ∧
        ∀ θ : Real.Angle, ∀ y ∈ Set.Ico (L * hatYMin) (L / 2),
          (Γ ∈ Set.Ioo 0 (y / 2) ∧ rHAVFieldAngle L Γ (θ, y) = (0, 0)) ↔
            θ = 0 ∧ y = yPlus Γ L)) ∧
    (∀ L ∈ Set.Icc LMin LMax, ∀ Γ ∈ Set.Ico (L * hatGamma0Ecc) (L * hatGamma3Ecc L),
      yPlus Γ L ∈ Set.Ico (L * hatYCol) (L / 2) ↔
        Γ ∈ Set.Ico (L * hatGammaPos hatYCol L) (L * hatGamma3Ecc L)) := by
  refine ⟨fun L hL ↦ ?_, fun L hL ↦ ?_, fun L hL Γ hΓ ↦ ?_⟩
  · have hL_le : L ∈ Set.Icc LMin (LStar sMax) := ⟨hL.1, LStarCrit_def ▸ hL.2⟩
    have hL_cc : L ∈ Set.Icc LMin LMax := ⟨hL.1, hL_le.2.trans LStar_sMax_mem_Ioo.2.le⟩
    have hL0 : 0 < L := LMin_pos.trans_le hL.1
    have hord := (rem_AveragedHam_bounds.2.2.2.2.2.2.2.2.2.2.2 L hL_cc).2.2.2
    have hneg_cls := prop_fixedpointscaseneg.1 L hL_le
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro Γ hnot θ y hy hΓ h0
      have hy_oo : y ∈ Set.Ioo 0 (L / 2) := ⟨(mul_pos hL0 hatYMin_pos).trans_le hy.1, hy.2⟩
      rcases (rHAVFieldAngle_eq_zero_iff hL0 hy_oo hΓ).mp h0 with ⟨_, hr⟩ | ⟨_, hr⟩
      · obtain ⟨hG, _⟩ := (pos_root_iff_of_mem hL_cc ⟨hy.1, hy.2.le⟩ hΓ).mp hr
        exact hnot ⟨(mul_le_mul_of_nonneg_left hord.1.le hL0.le).trans hG.1, hG.2⟩
      · exact hneg_cls.2.2.2 Γ (fun h ↦ hnot ⟨hatGamma1Ecc_def L ▸ h.1,
          h.2.trans (mul_le_mul_of_nonneg_left
            (hatGamma2Ecc_def L ▸ (hord.2.2.1.trans hord.2.2.2.le)) hL0.le)⟩)
          y ⟨hy.1, hy.2.le⟩ hΓ hr
    · intro Γ hΓ
      have hΓ_neg : Γ ∈ Set.Ico (L * hatGammaMinNeg L) (L * hatGammaMaxNeg L) :=
        ⟨hatGamma1Ecc_def L ▸ hΓ.1,
         hΓ.2.trans (mul_lt_mul_of_pos_left (hatGamma0Ecc_def ▸ hatGamma2Ecc_def L ▸ hord.2.1) hL0)⟩
      have hsp := hneg_cls.2.1 Γ ⟨hΓ_neg.1, hΓ_neg.2.le⟩
      have hst := prop_fixedpointscharacter.2.2.1 L hL_le Γ hΓ_neg
      refine ⟨hst.1, hsp.2.1, hst.2.1, hst.2.2, fun θ y hy ↦ ?_⟩
      have hy_oo : y ∈ Set.Ioo 0 (L / 2) := ⟨(mul_pos hL0 hatYMin_pos).trans_le hy.1, hy.2⟩
      constructor
      · rintro ⟨hyΓ, h0⟩
        rcases (rHAVFieldAngle_eq_zero_iff hL0 hy_oo hyΓ).mp h0 with ⟨_, hr⟩ | ⟨hθ, hr⟩
        · obtain ⟨hG, _⟩ := (pos_root_iff_of_mem hL_cc ⟨hy.1, hy.2.le⟩ hyΓ).mp hr
          linarith [hΓ.2, hG.1]
        · obtain ⟨_, -, huniq⟩ := hneg_cls.1 Γ ⟨hΓ_neg.1, hΓ_neg.2.le⟩
          exact ⟨hθ, (huniq y ⟨⟨hy.1, hy.2.le⟩, hyΓ, hr⟩).trans (huniq (yNeg Γ L) hsp).symm⟩
      · rintro ⟨rfl, rfl⟩
        exact ⟨hsp.2.1, (rHAVFieldAngle_coe L Γ Real.pi (yNeg Γ L)).trans hsp.2.2⟩
    · intro Γ hΓ
      have hΓ_pos : Γ ∈ Set.Ico (L * hatGamma0Ecc) (L * hatGamma3Ecc L) :=
        ⟨hΓ.1, hΓ.2.trans_le (mul_le_mul_of_nonneg_left (hord.2.2.1.trans hord.2.2.2.le) hL0.le)⟩
      have hΓ_neg : Γ ∈ Set.Ico (L * hatGammaMinNeg L) (L * hatGammaMaxNeg L) :=
        ⟨(mul_le_mul_of_nonneg_left (hatGamma1Ecc_def L ▸ hatGamma0Ecc_def ▸ hord.1.le)
          hL0.le).trans hΓ.1, hatGamma2Ecc_def L ▸ hΓ.2⟩
      have hP := yPlus_mem_and_Gamma hL_cc hΓ_pos
      have hspN := hneg_cls.2.1 Γ ⟨hΓ_neg.1, hΓ_neg.2.le⟩
      have hstN := prop_fixedpointscharacter.2.2.1 L hL_le Γ hΓ_neg
      refine ⟨yPlus_lt_yNeg_of_le hL ⟨hΓ.1, hΓ.2.le⟩, hP.1, hstN.1, hP.2.2.2, hstN.2.1, hstN.2.2,
        fun θ y hy ↦ ?_⟩
      have hy_oo : y ∈ Set.Ioo 0 (L / 2) := ⟨(mul_pos hL0 hatYMin_pos).trans_le hy.1, hy.2⟩
      constructor
      · rintro ⟨hyΓ, h0⟩
        rcases (rHAVFieldAngle_eq_zero_iff hL0 hy_oo hyΓ).mp h0 with ⟨hθ, hr⟩ | ⟨hθ, hr⟩
        · exact Or.inl ⟨hθ, ((pos_root_iff_of_mem hL_cc ⟨hy.1, hy.2.le⟩ hyΓ).mp hr).2⟩
        · obtain ⟨_, -, huniq⟩ := hneg_cls.1 Γ ⟨hΓ_neg.1, hΓ_neg.2.le⟩
          exact Or.inr ⟨hθ, (huniq y ⟨⟨hy.1, hy.2.le⟩, hyΓ, hr⟩).trans (huniq _ hspN).symm⟩
      · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · exact ⟨hP.2.1, by rw [← Real.Angle.coe_zero, rHAVFieldAngle_coe]; exact hP.2.2.1⟩
        · exact ⟨hspN.2.1, (rHAVFieldAngle_coe L Γ Real.pi (yNeg Γ L)).trans hspN.2.2⟩
    · intro Γ hΓ
      have hΓ_pos : Γ ∈ Set.Ico (L * hatGamma0Ecc) (L * hatGamma3Ecc L) :=
        ⟨(mul_le_mul_of_nonneg_left hord.2.1.le hL0.le).trans hΓ.1, hΓ.2⟩
      have hP := yPlus_mem_and_Gamma hL_cc hΓ_pos
      refine ⟨hP.1, hP.2.2.2, fun θ y hy ↦ ?_⟩
      have hy_oo : y ∈ Set.Ioo 0 (L / 2) := ⟨(mul_pos hL0 hatYMin_pos).trans_le hy.1, hy.2⟩
      constructor
      · rintro ⟨hyΓ, h0⟩
        rcases (rHAVFieldAngle_eq_zero_iff hL0 hy_oo hyΓ).mp h0 with ⟨hθ, hr⟩ | ⟨_, hr⟩
        · exact ⟨hθ, ((pos_root_iff_of_mem hL_cc ⟨hy.1, hy.2.le⟩ hyΓ).mp hr).2⟩
        · rcases eq_or_lt_of_le hΓ.1 with h_eq | h_gt
          · obtain ⟨_, -, huniq⟩ := hneg_cls.1 Γ
              ⟨(mul_le_mul_of_nonneg_left (hatGamma1Ecc_def L ▸ (hord.1.trans hord.2.1).le)
                hL0.le).trans (hatGamma2Ecc_def L ▸ h_eq.le), hatGamma2Ecc_def L ▸ h_eq.symm.le⟩
            have hy_half : yNeg Γ L = L / 2 := by
              have hL_ioc : L ∈ Set.Ioc 0 LMax := ⟨hL0, hL_cc.2⟩
              rw [yNeg_def, ← h_eq, hatGamma2Ecc_def, mul_div_cancel_left₀ _ hL0.ne',
                hatGammaMaxNeg_def, yHatNeg_eq_iff hL_le ⟨by linarith [hatYMin_bounds.2], le_rfl⟩]
              ring
            have hy_eq := (huniq y ⟨⟨hy.1, hy.2.le⟩, hyΓ, hr⟩).trans
              (huniq (yNeg Γ L) (hneg_cls.2.1 Γ
                ⟨(mul_le_mul_of_nonneg_left (hatGamma1Ecc_def L ▸ (hord.1.trans hord.2.1).le)
                  hL0.le).trans (hatGamma2Ecc_def L ▸ h_eq.le),
                 hatGamma2Ecc_def L ▸ h_eq.symm.le⟩)).symm
            linarith [hy.2, hy_half]
          · exact False.elim (hneg_cls.2.2.2 Γ
              (fun h ↦ not_le_of_gt (hatGamma2Ecc_def L ▸ h_gt) h.2) y ⟨hy.1, hy.2.le⟩ hyΓ hr)
      · rintro ⟨rfl, rfl⟩
        exact ⟨hP.2.1, by rw [← Real.Angle.coe_zero, rHAVFieldAngle_coe]; exact hP.2.2.1⟩
  · have hL_gt : L ∈ Set.Ioc (LStar sMax) LMax := ⟨LStarCrit_def ▸ hL.1, hL.2⟩
    have hL_cc : L ∈ Set.Icc LMin LMax := ⟨LStar_sMax_mem_Ioo.1.le.trans hL_gt.1.le, hL.2⟩
    have hL0 : 0 < L := LMin_pos.trans_le hL_cc.1
    have hym := yHatMax_mem_Ioo hL_gt
    have hord := (rem_AveragedHam_bounds.2.2.2.2.2.2.2.2.2.2.2 L hL_cc).2.2.2
    have hneg_cls := prop_fixedpointscaseneg.2 L hL_gt
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro Γ hnot θ y hy hΓ h0
      have hy_oo : y ∈ Set.Ioo 0 (L / 2) := ⟨(mul_pos hL0 hatYMin_pos).trans_le hy.1, hy.2⟩
      rcases (rHAVFieldAngle_eq_zero_iff hL0 hy_oo hΓ).mp h0 with ⟨_, hr⟩ | ⟨_, hr⟩
      · obtain ⟨hG, _⟩ := (pos_root_iff_of_mem hL_cc ⟨hy.1, hy.2.le⟩ hΓ).mp hr
        exact hnot ⟨(mul_le_mul_of_nonneg_left hord.1.le hL0.le).trans hG.1, hG.2⟩
      · exact hneg_cls.2.2.2.2.2 Γ (fun h ↦ hnot ⟨hatGamma1Ecc_def L ▸ h.1,
          h.2.trans (mul_le_mul_of_nonneg_left (hatGammaStarEcc_def L ▸ hord.2.2.2.le) hL0.le)⟩)
          y ⟨hy.1, hy.2.le⟩ hΓ hr
    · intro Γ hΓ
      have hΓ_neg : Γ ∈ Set.Ico (L * hatGammaMinNeg L) (L * hatGammaMaxNeg L) :=
        ⟨hatGamma1Ecc_def L ▸ hΓ.1,
         hΓ.2.trans (mul_lt_mul_of_pos_left (hatGamma0Ecc_def ▸ hatGamma2Ecc_def L ▸ hord.2.1) hL0)⟩
      obtain ⟨y₀, hy₀, huniq⟩ := hneg_cls.1 Γ hΓ_neg
      have hst := prop_fixedpointscharacter.2.2.2.1 L hL_gt Γ hΓ_neg
      have hy1_half : yNeg1 Γ L ∈ Set.Ico (L * hatYMin) (L / 2) :=
        ⟨hst.1.1, hst.1.2.trans (by nlinarith [hL0, hym.2])⟩
      have hy1_spec : y₀ = yNeg1 Γ L := by
        have hG_cc : Γ / L ∈ Set.Icc (hatGammaMinNeg L) (hatGammaStarNeg L) :=
          ⟨(le_div_iff₀ hL0).mpr (by linarith [hΓ_neg.1]),
           ((div_le_iff₀ hL0).mpr (by linarith [hΓ_neg.2])).trans
            (hatGamma2Ecc_def L ▸ hatGammaStarEcc_def L ▸ hord.2.2.1)⟩
        obtain ⟨hy1_c, heq1⟩ := yHatNeg1_spec hL_gt hG_cc
        have hs := sNegFun_mem_Ioo ⟨hatYMin_pos.trans_le hy1_c.1, hy1_c.2.trans hym.2.le⟩
          ⟨hL0, hL.2⟩
        have hgm : Γ ∈ Set.Ioo 0 (yNeg1 Γ L / 2) := by
          have h1 : L * (yHatNeg1 (Γ / L) L * sNegFun (yHatNeg1 (Γ / L) L) L) = Γ := by
            rw [← hatGammaNeg_def, heq1, mul_div_cancel₀ Γ hL0.ne']
          rw [yNeg1_def]
          exact ⟨by rw [← h1]; exact mul_pos hL0 (mul_pos (hatYMin_pos.trans_le hy1_c.1)
              (by linarith [mResonance_pos, hs.1])),
            by nlinarith [mul_pos hL0 (hatYMin_pos.trans_le hy1_c.1), hs.2, mResonance_bounds.2]⟩
        have hr1 : rHAVField L Γ (Real.pi, yNeg1 Γ L) = (0, 0) := by
          rw [yNeg1_def]
          exact (hatGammaNeg_eq_iff_rHAVField_zero ⟨hL0, hL.2⟩
            ⟨hy1_c.1, hy1_c.2.trans hym.2.le⟩ (yNeg1_def Γ L ▸ hgm)).mp heq1
        exact (huniq (yNeg1 Γ L) ⟨⟨hy1_half.1, hy1_half.2.le⟩, hgm, hr1⟩).symm
      rw [hy1_spec] at hy₀ huniq
      refine ⟨hst.1, hst.2.1, hst.2.2, fun θ y hy ↦ ?_⟩
      have hy_oo : y ∈ Set.Ioo 0 (L / 2) := ⟨(mul_pos hL0 hatYMin_pos).trans_le hy.1, hy.2⟩
      constructor
      · rintro ⟨hyΓ, h0⟩
        rcases (rHAVFieldAngle_eq_zero_iff hL0 hy_oo hyΓ).mp h0 with ⟨_, hr⟩ | ⟨hθ, hr⟩
        · obtain ⟨hG, _⟩ := (pos_root_iff_of_mem hL_cc ⟨hy.1, hy.2.le⟩ hyΓ).mp hr
          linarith [hΓ.2, hG.1]
        · exact ⟨hθ, huniq y ⟨⟨hy.1, hy.2.le⟩, hyΓ, hr⟩⟩
      · rintro ⟨rfl, rfl⟩
        exact ⟨hy₀.2.1, (rHAVFieldAngle_coe L Γ Real.pi (yNeg1 Γ L)).trans hy₀.2.2⟩
    · intro Γ hΓ
      have hΓ_pos : Γ ∈ Set.Ico (L * hatGamma0Ecc) (L * hatGamma3Ecc L) :=
        ⟨hΓ.1, hΓ.2.trans_lt (mul_lt_mul_of_pos_left (hord.2.2.1.trans_lt hord.2.2.2) hL0)⟩
      have hP := yPlus_mem_and_Gamma hL_cc hΓ_pos
      have hlt_star : Γ < L * hatGammaStarNeg L :=
        hΓ.2.trans_lt (mul_lt_mul_of_pos_left (rmk_positionGammaast.2.1 L hL_gt) hL0)
      have hΓ_lo : L * hatGammaMinNeg L ≤ Γ :=
        (mul_le_mul_of_nonneg_left (hatGamma1Ecc_def L ▸ hatGamma0Ecc_def ▸ hord.1.le)
          hL0.le).trans hΓ.1
      have hG_cc : Γ / L ∈ Set.Icc (hatGammaMinNeg L) (hatGammaStarNeg L) :=
        ⟨(le_div_iff₀ hL0).mpr (by linarith [hΓ_lo]),
         (div_le_iff₀ hL0).mpr (by linarith [hlt_star])⟩
      obtain ⟨hy1_c, heq1⟩ := yHatNeg1_spec hL_gt hG_cc
      have hs := sNegFun_mem_Ioo ⟨hatYMin_pos.trans_le hy1_c.1, hy1_c.2.trans hym.2.le⟩ ⟨hL0, hL.2⟩
      have hgm1 : Γ ∈ Set.Ioo 0 (yNeg1 Γ L / 2) := by
        have h1 : L * (yHatNeg1 (Γ / L) L * sNegFun (yHatNeg1 (Γ / L) L) L) = Γ := by
          rw [← hatGammaNeg_def, heq1, mul_div_cancel₀ Γ hL0.ne']
        rw [yNeg1_def]
        exact ⟨by rw [← h1]; exact mul_pos hL0 (mul_pos (hatYMin_pos.trans_le hy1_c.1)
            (by linarith [mResonance_pos, hs.1])),
          by nlinarith [mul_pos hL0 (hatYMin_pos.trans_le hy1_c.1), hs.2, mResonance_bounds.2]⟩
      have hr1 : rHAVField L Γ (Real.pi, yNeg1 Γ L) = (0, 0) := by
        rw [yNeg1_def]
        exact (hatGammaNeg_eq_iff_rHAVField_zero ⟨hL0, hL.2⟩
          ⟨hy1_c.1, hy1_c.2.trans hym.2.le⟩ (yNeg1_def Γ L ▸ hgm1)).mp heq1
      have hst1 : yNeg1 Γ L ∈ Set.Ico (L * hatYMin) (L / 2) ∧
          IsLinearSaddle (eccJac (-1) L (yNeg1 Γ L) Γ) ∧
          ¬ ODE.IsLyapunovStable (rHAVField L Γ) (Real.pi, yNeg1 Γ L) := by
        rcases lt_or_eq_of_le (hatGamma2Ecc_def L ▸ hΓ.2) with hlt2 | rfl
        · have h := prop_fixedpointscharacter.2.2.2.1 L hL_gt Γ ⟨hΓ_lo, hlt2⟩
          exact ⟨⟨h.1.1, h.1.2.trans (by nlinarith [hL0, hym.2])⟩, h.2.1, h.2.2⟩
        · have h := prop_fixedpointscharacter.2.2.2.2.2.1 L hL_gt
          exact ⟨⟨mul_le_mul_of_nonneg_left hy1_c.1 hL0.le,
            h.1.trans (by nlinarith [hL0, hym.2])⟩, h.2.2.1, h.2.2.2.1⟩
      refine ⟨yPlus_lt_yNeg1_of_gt hL
          ⟨hΓ.1, hΓ.2.trans (mul_le_mul_of_nonneg_left hord.2.2.1 hL0.le)⟩,
        hP.1, hst1.1, hP.2.2.2, hst1.2.1, hst1.2.2, fun θ y hy ↦ ?_⟩
      have hy_oo : y ∈ Set.Ioo 0 (L / 2) := ⟨(mul_pos hL0 hatYMin_pos).trans_le hy.1, hy.2⟩
      constructor
      · rintro ⟨hyΓ, h0⟩
        rcases (rHAVFieldAngle_eq_zero_iff hL0 hy_oo hyΓ).mp h0 with ⟨hθ, hr⟩ | ⟨hθ, hr⟩
        · exact Or.inl ⟨hθ, ((pos_root_iff_of_mem hL_cc ⟨hy.1, hy.2.le⟩ hyΓ).mp hr).2⟩
        · rcases lt_or_eq_of_le (hatGamma2Ecc_def L ▸ hΓ.2) with hlt2 | h_eq
          · obtain ⟨_, -, huniq⟩ := hneg_cls.1 Γ ⟨hΓ_lo, hlt2⟩
            exact Or.inr ⟨hθ, (huniq y ⟨⟨hy.1, hy.2.le⟩, hyΓ, hr⟩).trans
              (huniq (yNeg1 Γ L) ⟨⟨hst1.1.1, hst1.1.2.le⟩, hgm1, hr1⟩).symm⟩
          · have htwo := (hneg_cls.2.1 Γ ⟨h_eq.symm.le, hlt_star⟩).2.2.2.2.2.2.2.2 y
              ⟨hy.1, hy.2.le⟩ hyΓ hr
            have hy2_eq := (prop_fixedpointscharacter.2.2.2.2.2.1 L hL_gt).2.1
            rcases htwo with h1_eq | h2_eq
            · exact Or.inr ⟨hθ, h1_eq⟩
            · rw [h_eq, hy2_eq] at h2_eq; linarith [hy.2]
      · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · exact ⟨hP.2.1, by rw [← Real.Angle.coe_zero, rHAVFieldAngle_coe]; exact hP.2.2.1⟩
        · exact ⟨hgm1, (rHAVFieldAngle_coe L Γ Real.pi (yNeg1 Γ L)).trans hr1⟩
    · intro Γ hΓ
      have hΓ_pos : Γ ∈ Set.Ico (L * hatGamma0Ecc) (L * hatGamma3Ecc L) :=
        ⟨(mul_le_mul_of_nonneg_left hord.2.1.le hL0.le).trans hΓ.1.le,
         hΓ.2.trans (mul_lt_mul_of_pos_left hord.2.2.2 hL0)⟩
      have hP := yPlus_mem_and_Gamma hL_cc hΓ_pos
      have hΓ_neg : Γ ∈ Set.Ioo (L * hatGammaMaxNeg L) (L * hatGammaStarNeg L) :=
        ⟨hatGamma2Ecc_def L ▸ hΓ.1, hatGammaStarEcc_def L ▸ hΓ.2⟩
      have htwo := hneg_cls.2.1 Γ ⟨hΓ_neg.1.le, hΓ_neg.2⟩
      have hst := prop_fixedpointscharacter.2.2.2.2.1 L hL_gt Γ hΓ_neg
      have hlt_P1 := yPlus_lt_yNeg1_of_gt hL ⟨hΓ_pos.1, hΓ.2.le⟩
      refine ⟨(mul_pos hL0 hatYMin_pos).trans_le hP.1.1, hlt_P1,
        htwo.1.trans htwo.2.1, hst.2.1.2, hP.2.2.2, hst.2.2.1, hst.2.2.2.1, hst.2.2.2.2,
        fun θ y hy ↦ ?_⟩
      have hy_oo : y ∈ Set.Ioo 0 (L / 2) := ⟨(mul_pos hL0 hatYMin_pos).trans_le hy.1, hy.2⟩
      constructor
      · rintro ⟨hyΓ, h0⟩
        rcases (rHAVFieldAngle_eq_zero_iff hL0 hy_oo hyΓ).mp h0 with ⟨hθ, hr⟩ | ⟨hθ, hr⟩
        · exact Or.inl ⟨hθ, ((pos_root_iff_of_mem hL_cc ⟨hy.1, hy.2.le⟩ hyΓ).mp hr).2⟩
        · rcases htwo.2.2.2.2.2.2.2.2 y ⟨hy.1, hy.2.le⟩ hyΓ hr with rfl | rfl
          · exact Or.inr (Or.inl ⟨hθ, rfl⟩)
          · exact Or.inr (Or.inr ⟨hθ, rfl⟩)
      · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · exact ⟨hP.2.1, by rw [← Real.Angle.coe_zero, rHAVFieldAngle_coe]; exact hP.2.2.1⟩
        · exact ⟨htwo.2.2.2.2.1,
            (rHAVFieldAngle_coe L Γ Real.pi (yNeg1 Γ L)).trans htwo.2.2.2.2.2.2.1⟩
        · exact ⟨htwo.2.2.2.2.2.1,
            (rHAVFieldAngle_coe L Γ Real.pi (yNeg2 Γ L)).trans htwo.2.2.2.2.2.2.2.1⟩
    · dsimp only; set Γ := L * hatGammaStarEcc L
      have hΓ_pos : Γ ∈ Set.Ico (L * hatGamma0Ecc) (L * hatGamma3Ecc L) :=
        ⟨mul_le_mul_of_nonneg_left (hord.2.1.le.trans hord.2.2.1) hL0.le,
         mul_lt_mul_of_pos_left hord.2.2.2 hL0⟩
      have hP := yPlus_mem_and_Gamma hL_cc hΓ_pos
      have hy1_at_star : yNeg1 Γ L = L * yHatMax L := by
        rw [yNeg1_def, show Γ / L = hatGammaNeg (yHatMax L) L by
          dsimp [Γ]; rw [hatGammaStarEcc_def, ← hatGammaNeg_yHatMax ⟨hL_gt.1.le, hL_gt.2⟩]
          field_simp [hL0.ne'], yHatNeg1_eq_iff hL_gt ⟨hym.1.le, le_rfl⟩]
      have hlt_PM : yPlus Γ L < L * yHatMax L := by
        rw [← hy1_at_star]; exact yPlus_lt_yNeg1_of_gt hL ⟨hΓ_pos.1, le_rfl⟩
      obtain ⟨y₀, hy₀, huniq⟩ := hneg_cls.2.2.2.2.1
      have hy₀_eq : y₀ = L * yHatMax L := by
        have hgm : (L * hatGammaStarNeg L) ∈ Set.Ioo 0 (L * yHatMax L / 2) := by
          have hs := sNegFun_mem_Ioo ⟨hatYMin_pos.trans hym.1, hym.2.le⟩ ⟨hL0, hL.2⟩
          rw [← hatGammaNeg_yHatMax ⟨hL_gt.1.le, hL_gt.2⟩, hatGammaNeg_def]
          exact ⟨mul_pos hL0 (mul_pos (hatYMin_pos.trans hym.1)
              (by linarith [mResonance_pos, hs.1])),
            by nlinarith [mul_pos hL0 (hatYMin_pos.trans hym.1), hs.2, mResonance_bounds.2]⟩
        have hr_star : rHAVField L (L * hatGammaStarNeg L) (Real.pi, L * yHatMax L) = (0, 0) :=
          (hatGammaNeg_eq_iff_rHAVField_zero ⟨hL0, hL.2⟩ ⟨hym.1.le, hym.2.le⟩ hgm).mp
            ((hatGammaNeg_yHatMax ⟨hL_gt.1.le, hL_gt.2⟩).trans
              (mul_div_cancel_left₀ _ hL0.ne').symm)
        exact (huniq (L * yHatMax L) ⟨⟨mul_le_mul_of_nonneg_left hym.1.le hL0.le,
          by nlinarith [hL0, hym.2]⟩, hgm, hr_star⟩).symm
      rw [hy₀_eq] at hy₀ huniq
      have hpara := prop_fixedpointscharacter.2.2.2.2.2.2.1 L hL_gt
      rw [← hatGammaStarEcc_def] at hy₀ huniq hpara
      refine ⟨hlt_PM, by nlinarith [hL0, hym.2], hP.2.2.2, hpara, fun θ y hy ↦ ?_⟩
      have hy_oo : y ∈ Set.Ioo 0 (L / 2) := ⟨(mul_pos hL0 hatYMin_pos).trans_le hy.1, hy.2⟩
      constructor
      · rintro ⟨hyΓ, h0⟩
        rcases (rHAVFieldAngle_eq_zero_iff hL0 hy_oo hyΓ).mp h0 with ⟨hθ, hr⟩ | ⟨hθ, hr⟩
        · exact Or.inl ⟨hθ, ((pos_root_iff_of_mem hL_cc ⟨hy.1, hy.2.le⟩ hyΓ).mp hr).2⟩
        · exact Or.inr ⟨hθ, huniq y ⟨⟨hy.1, hy.2.le⟩, hyΓ, hr⟩⟩
      · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · exact ⟨hP.2.1, by rw [← Real.Angle.coe_zero, rHAVFieldAngle_coe]; exact hP.2.2.1⟩
        · exact ⟨hy₀.2.1, (rHAVFieldAngle_coe L Γ Real.pi (L * yHatMax L)).trans hy₀.2.2⟩
    · intro Γ hΓ
      have hΓ_pos : Γ ∈ Set.Ico (L * hatGamma0Ecc) (L * hatGamma3Ecc L) :=
        ⟨(mul_le_mul_of_nonneg_left (hord.2.1.le.trans hord.2.2.1) hL0.le).trans hΓ.1.le, hΓ.2⟩
      have hP := yPlus_mem_and_Gamma hL_cc hΓ_pos
      refine ⟨hP.1, hP.2.2.2, fun θ y hy ↦ ?_⟩
      have hy_oo : y ∈ Set.Ioo 0 (L / 2) := ⟨(mul_pos hL0 hatYMin_pos).trans_le hy.1, hy.2⟩
      constructor
      · rintro ⟨hyΓ, h0⟩
        rcases (rHAVFieldAngle_eq_zero_iff hL0 hy_oo hyΓ).mp h0 with ⟨hθ, hr⟩ | ⟨_, hr⟩
        · exact ⟨hθ, ((pos_root_iff_of_mem hL_cc ⟨hy.1, hy.2.le⟩ hyΓ).mp hr).2⟩
        · exact False.elim (hneg_cls.2.2.2.2.2 Γ
            (fun h ↦ not_le_of_gt (hatGammaStarEcc_def L ▸ hΓ.1) h.2) y ⟨hy.1, hy.2.le⟩ hyΓ hr)
      · rintro ⟨rfl, rfl⟩
        exact ⟨hP.2.1, by rw [← Real.Angle.coe_zero, rHAVFieldAngle_coe]; exact hP.2.2.1⟩
  · have hL_ioc : L ∈ Set.Ioc 0 LMax := ⟨LMin_pos.trans_le hL.1, hL.2⟩
    have hP := yPlus_mem_and_Gamma hL hΓ
    rw [hatGamma0Ecc_def, hatGamma3Ecc_def] at hΓ
    have hG_cc : Γ / L ∈ Set.Icc hatGammaMinPlus (hatGammaMaxPlus L) :=
      ⟨(le_div_iff₀ hL_ioc.1).mpr (by linarith [hΓ.1]),
       (div_le_iff₀ hL_ioc.1).mpr (by linarith [hΓ.2])⟩
    have hcol_cc : hatYCol ∈ Set.Icc hatYMin (1 / 2) :=
      ⟨hatYMin_lt_hatYCol.le, by linarith [hatYCol_bounds.2]⟩
    have hcol_G : hatGammaPos hatYCol L ∈ Set.Icc hatGammaMinPlus (hatGammaMaxPlus L) :=
      (prop_fixedpointscasepos hL).2.2.2.1 hatYCol hcol_cc
    have hy_col : yHatPlus (hatGammaPos hatYCol L) L = hatYCol :=
      ((yHatPlus_eq_iff hL_ioc hcol_cc hcol_G).mp rfl).symm
    constructor
    · intro hyc
      refine ⟨?_, hatGamma3Ecc_def L ▸ hΓ.2⟩
      have hge : hatYCol ≤ yHatPlus (Γ / L) L := by
        have h := hyc.1; rw [yPlus_def] at h
        exact (mul_le_mul_iff_of_pos_left hL_ioc.1).mp h
      rw [← hy_col] at hge
      have hG_ge : hatGammaPos hatYCol L ≤ Γ / L := by
        by_contra hlt; push Not at hlt
        exact not_lt_of_ge hge (yHatPlus_strictMonoOn hL_ioc hG_cc hcol_G hlt)
      linarith [(le_div_iff₀ hL_ioc.1).mp hG_ge]
    · intro hGc
      have hG_ge : hatGammaPos hatYCol L ≤ Γ / L :=
        (le_div_iff₀ hL_ioc.1).mpr (by linarith [hGc.1])
      have hy_ge := (yHatPlus_strictMonoOn hL_ioc).monotoneOn hcol_G hG_cc hG_ge
      rw [hy_col] at hy_ge
      exact ⟨by rw [yPlus_def]; exact mul_le_mul_of_nonneg_left hy_ge hL_ioc.1.le, hP.1.2⟩

/-! ### Section 4: Domain Counterexamples & Galileo Three-Equilibria Non-Vacuity Witness -/

/-- Compiling genuine-carrier counterexamples for the domain claims in Theorem
`\ref{thm:AveragedHam_generalcase}`:
1. For every `L \in [L_{\min}, L_{\max}]`, the interval
   `[L \hat\Gamma_0, L \hat\Gamma_+(\hat y_{\mathrm{col}}; L))` is nonempty and its unique `(0, y)`
   equilibrium violates the collision bound `y / L \ge \hat y_{\mathrm{col}}`
   (`\eqref{remark_col}`).
2. At `\Gamma = L \hat\Gamma_3(L)`, the unique `(0, y)` solution on `[L \hat y_{\min}, L / 2]` sits
   at the circular boundary `y = L / 2` outside `\eqref{def:DomainDelaunay}` `(0, L / 2)` with
   `hEcc = 0` and `(eccJac).\mathrm{det} = 0`. -/
theorem erratum_thm34_collision_and_boundary :
    (∀ L ∈ Set.Icc LMin LMax,
      L * hatGamma0Ecc < L * hatGammaPos hatYCol L ∧
      ∀ Γ ∈ Set.Ico (L * hatGamma0Ecc) (L * hatGammaPos hatYCol L),
        Γ ∈ Set.Ico (L * hatGamma0Ecc) (L * hatGamma3Ecc L) ∧
        rHAVField L Γ (0, yPlus Γ L) = (0, 0) ∧
        yPlus Γ L / L < hatYCol) ∧
    (∀ L ∈ Set.Icc LMin LMax,
      yPlus (L * hatGamma3Ecc L) L = L / 2 ∧
      rHAVField L (L * hatGamma3Ecc L) (0, L / 2) = (0, 0) ∧
      hEcc L (L / 2) (L * hatGamma3Ecc L) = 0 ∧
      (eccJac 1 L (L / 2) (L * hatGamma3Ecc L)).det = 0) := by
  refine ⟨fun L hL ↦ ?_, fun L hL ↦ ?_⟩
  · have hL0 : 0 < L := LMin_pos.trans_le hL.1
    have hc_bds := hatGammaPos_hatYCol_bounds hL
    have h0_bds := hatGammaMinPlus_bounds
    have h3_bds := hatGammaMaxPlus_bounds hL
    have hlt : L * hatGamma0Ecc < L * hatGammaPos hatYCol L := by
      rw [hatGamma0Ecc_def]; exact mul_lt_mul_of_pos_left (by linarith) hL0
    refine ⟨hlt, fun Γ hΓ ↦ ?_⟩
    have hΓ3 : Γ ∈ Set.Ico (L * hatGamma0Ecc) (L * hatGamma3Ecc L) :=
      ⟨hΓ.1, hΓ.2.trans (by rw [hatGamma3Ecc_def]; exact mul_lt_mul_of_pos_left (by linarith) hL0)⟩
    have hP := yPlus_mem_and_Gamma hL hΓ3
    have hnot_col : ¬ yPlus Γ L ∈ Set.Ico (L * hatYCol) (L / 2) := fun hc ↦
      not_le_of_gt hΓ.2 ((thm_AveragedHam_generalcase.2.2 L hL Γ hΓ3).mp hc).1
    have hlt_col : yPlus Γ L < L * hatYCol := by
      by_contra hge; push Not at hge; exact hnot_col ⟨hge, hP.1.2⟩
    exact ⟨hΓ3, hP.2.2.1, (div_lt_iff₀ hL0).mpr (by linarith)⟩
  · have hL0 : 0 < L := LMin_pos.trans_le hL.1
    have hb := prop_fixedpointscharacter.2.1 L hL
    rw [← hatGamma3Ecc_def] at hb
    have hsp := (prop_fixedpointscasepos hL).2.2.2.2.2.2.1 (hatGammaMaxPlus L)
      ⟨by linarith [hatGammaMinPlus_bounds.2, (hatGammaMaxPlus_bounds hL).1], le_rfl⟩
    have hr0 : rHAVField L (L * hatGamma3Ecc L) (0, L / 2) = (0, 0) := by
      have h1 := hsp.2.2
      have h2 : L * yHatPlus (hatGammaMaxPlus L) L = yPlus (L * hatGamma3Ecc L) L := by
        rw [yPlus_def, hatGamma3Ecc_def, mul_div_cancel_left₀ _ hL0.ne']
      rw [h2, hb.1] at h1; exact h1
    exact ⟨hb.1, hr0, hb.2.1, hb.2.2⟩

private lemma galileo_delta_lo : 0.112002 < delta (LGalileo) := by
  rw [delta_eq_pow_five, LGalileo_eq_LOfA, aOfL_LOfA (by norm_num [aGalileo_def])]
  norm_num [rho_def, aGalileo_def, mu_def, aM_def]

private lemma galileo_hatGamma2_lt_0035 : hatGamma2Ecc LGalileo < 0.035 := by
  have hLg_ioc : LGalileo ∈ Set.Ioc 0 LMax := ⟨LGalileo_pos, LGalileo_mem.2⟩
  have hy_half : (1 / 2 : ℝ) ∈ Set.Ioc 0 (1 / 2) := ⟨by norm_num, le_rfl⟩
  have hdel : 0.112002 < delta (LGalileo) := galileo_delta_lo
  let r0 : ℝ := Real.sqrt (3 - 2 * (0.07 : ℝ) - 0.07 ^ 2)
  have hr0_eq : Real.sqrt (3 - 2 * (0.07 : ℝ) - 0.07 ^ 2) = r0 := rfl
  have hr1 : 1.689704 < r0 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have hr2 : r0 < 1.689705 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have hr0 : 0 < r0 := lt_trans (by norm_num) hr1
  have hb_lo : 0.537 < bEccNeg 0.07 := by
    rw [bEccNeg_def, bEcc_def, hr0_eq]
    have hdiv : 20 * U2_10 * (3 + 0.07) / (3 * r0) < 6.631 := by
      rw [div_lt_iff₀ (by positivity)]; norm_num [U2_10_def]; linarith
    norm_num [U2_00_def]; nlinarith
  have hc_lo : 71.01 < cEccNeg 0.07 := by
    rw [cEccNeg_def, cEcc_def, hr0_eq]
    have hdiv : 6.630 < 20 * U2_10 * (307 / 100) / (3 * r0) := by
      rw [lt_div_iff₀ (by positivity)]; norm_num [U2_10_def]; linarith
    norm_num [U2_00_def]; linarith
  have hG_pos : 0 < GCalNeg 0.07 (1 / 2) LGalileo := by
    rw [GCalNeg_def, GCal_eq_delta, ← bEccNeg_def, ← cEccNeg_def, aEcc_def]
    have ha : (5 * (0.07 : ℝ) ^ 2 + 8 * 0.07 - 1 : ℝ) = -0.4155 := by norm_num
    have hp3 : ((1 / 2 : ℝ) ^ 3 : ℝ) = 1 / 8 := by norm_num
    have hp5 : ((1 / 2 : ℝ) ^ 5 : ℝ) = 1 / 32 := by norm_num
    rw [ha, hp3, hp5]; nlinarith
  have hs_lt : sNegFun (1 / 2) LGalileo < 0.07 := by
    have hs_oo := sNegFun_mem_Ioo hy_half hLg_ioc
    have hs_cc : sNegFun (1 / 2) LGalileo ∈ Set.Icc (0 : ℝ) (1 / 2) :=
      ⟨by linarith [mResonance_pos, hs_oo.1], by linarith [hs_oo.2, mResonance_bounds.2]⟩
    by_contra hge; push Not at hge
    have hm := (GCalNeg_strictMonoOn (yHat := 1 / 2) (L := LGalileo) (by norm_num)
      LGalileo_pos).monotoneOn ⟨by norm_num, by norm_num⟩ hs_cc hge
    linarith [GCalNeg_sNegFun hy_half hLg_ioc]
  rw [hatGamma2Ecc_def, hatGammaMaxNeg_def, hatGammaNeg_def]; linarith

/-- Joint non-vacuity witness on the actual Galileo satellite (`L = LGalileo \in (L_*, L_{\max}]`):
at `\Gamma = 0.038 \, LGalileo` in
`(LGalileo \hat\Gamma_2(LGalileo), LGalileo \hat\Gamma_*(LGalileo))`, the vector field
`rHAVFieldAngle LGalileo \Gamma` possesses **all three** interior collision-free eccentric critical
points `(0, y_+)`, `(\pi, y_-^1)`, and `(\pi, y_-^2)` simultaneously in
`\mathbb{T} \times [LGalileo \hat y_{\mathrm{col}}, LGalileo / 2)` with `\Gamma \in (0, y / 2)`,
`y_+ < y_-^1 < y_-^2`, `(0, y_+)` and `(\pi, y_-^2)` linear centers, and `(\pi, y_-^1)` a
Lyapunov-unstable linear saddle. -/
theorem nonvacuity_galileo_eccentric_three_equilibria :
    LGalileo ∈ Set.Ioc LStarCrit LMax ∧
    LGalileo * 0.038 ∈
      Set.Ioo (LGalileo * hatGamma2Ecc LGalileo) (LGalileo * hatGammaStarEcc LGalileo) ∧
    yPlus (LGalileo * 0.038) LGalileo ∈ Set.Ico (LGalileo * hatYCol) (LGalileo / 2) ∧
    yNeg1 (LGalileo * 0.038) LGalileo ∈ Set.Ico (LGalileo * hatYCol) (LGalileo / 2) ∧
    yNeg2 (LGalileo * 0.038) LGalileo ∈ Set.Ico (LGalileo * hatYCol) (LGalileo / 2) ∧
    yPlus (LGalileo * 0.038) LGalileo < yNeg1 (LGalileo * 0.038) LGalileo ∧
    yNeg1 (LGalileo * 0.038) LGalileo < yNeg2 (LGalileo * 0.038) LGalileo ∧
    IsLinearCenter (eccJac 1 LGalileo (yPlus (LGalileo * 0.038) LGalileo) (LGalileo * 0.038)) ∧
    IsLinearSaddle (eccJac (-1) LGalileo (yNeg1 (LGalileo * 0.038) LGalileo) (LGalileo * 0.038)) ∧
    ¬ ODE.IsLyapunovStable (rHAVField LGalileo (LGalileo * 0.038))
        (Real.pi, yNeg1 (LGalileo * 0.038) LGalileo) ∧
    IsLinearCenter (eccJac (-1) LGalileo (yNeg2 (LGalileo * 0.038) LGalileo) (LGalileo * 0.038)) ∧
    (∀ θ : Real.Angle, ∀ y ∈ Set.Ico (LGalileo * hatYMin) (LGalileo / 2),
      (LGalileo * 0.038 ∈ Set.Ioo 0 (y / 2) ∧
        rHAVFieldAngle LGalileo (LGalileo * 0.038) (θ, y) = (0, 0)) ↔
        (θ = 0 ∧ y = yPlus (LGalileo * 0.038) LGalileo) ∨
        (θ = (Real.pi : Real.Angle) ∧ y = yNeg1 (LGalileo * 0.038) LGalileo) ∨
        (θ = (Real.pi : Real.Angle) ∧ y = yNeg2 (LGalileo * 0.038) LGalileo)) := by
  have hL : LGalileo ∈ Set.Ioc LStarCrit LMax :=
    ⟨LStarCrit_def ▸ LStar_sMax_lt_LGalileo, LGalileo_mem.2⟩
  have hL_cc : LGalileo ∈ Set.Icc LMin LMax := LGalileo_mem
  have hL0 : 0 < LGalileo := LGalileo_pos
  have h2_lt : hatGamma2Ecc LGalileo < 0.038 := lt_trans galileo_hatGamma2_lt_0035 (by norm_num)
  have hstar_gt : (0.038 : ℝ) < hatGammaStarEcc LGalileo := by
    rw [hatGammaStarEcc_def]
    linarith [(hatGammaStarNeg_bounds ⟨LStar_sMax_lt_LGalileo.le, LGalileo_mem.2⟩).1]
  have hΓ_oo : LGalileo * 0.038 ∈
      Set.Ioo (LGalileo * hatGamma2Ecc LGalileo) (LGalileo * hatGammaStarEcc LGalileo) :=
    ⟨mul_lt_mul_of_pos_left h2_lt hL0, mul_lt_mul_of_pos_left hstar_gt hL0⟩
  have hcls := (thm_AveragedHam_generalcase.2.1 LGalileo hL).2.2.2.1 (LGalileo * 0.038) hΓ_oo
  have h3_gt : (0.038 : ℝ) < hatGamma3Ecc LGalileo := by
    rw [hatGamma3Ecc_def]; linarith [(hatGammaMaxPlus_bounds hL_cc).1]
  have hΓ_col : LGalileo * 0.038 ∈
      Set.Ico (LGalileo * hatGammaPos hatYCol LGalileo) (LGalileo * hatGamma3Ecc LGalileo) :=
    ⟨mul_le_mul_of_nonneg_left (by linarith [(hatGammaPos_hatYCol_bounds hL_cc).2]) hL0.le,
     mul_lt_mul_of_pos_left h3_gt hL0⟩
  have hΓ_03 : LGalileo * 0.038 ∈
      Set.Ico (LGalileo * hatGamma0Ecc) (LGalileo * hatGamma3Ecc LGalileo) :=
    ⟨mul_le_mul_of_nonneg_left (by rw [hatGamma0Ecc_def]; linarith [hatGammaMinPlus_bounds.2])
      hL0.le, hΓ_col.2⟩
  have hyP_col : yPlus (LGalileo * 0.038) LGalileo ∈ Set.Ico (LGalileo * hatYCol) (LGalileo / 2) :=
    (thm_AveragedHam_generalcase.2.2 LGalileo hL_cc (LGalileo * 0.038) hΓ_03).mpr hΓ_col
  have hy1_col : yNeg1 (LGalileo * 0.038) LGalileo ∈ Set.Ico (LGalileo * hatYCol) (LGalileo / 2) :=
    ⟨hyP_col.1.trans hcls.2.1.le, hcls.2.2.1.trans hcls.2.2.2.1⟩
  have hy2_col : yNeg2 (LGalileo * 0.038) LGalileo ∈ Set.Ico (LGalileo * hatYCol) (LGalileo / 2) :=
    ⟨hy1_col.1.trans hcls.2.2.1.le, hcls.2.2.2.1⟩
  exact ⟨hL, hΓ_oo, hyP_col, hy1_col, hy2_col, hcls.2.1, hcls.2.2.1, hcls.2.2.2.2.1,
    hcls.2.2.2.2.2.1, hcls.2.2.2.2.2.2.1, hcls.2.2.2.2.2.2.2.1, hcls.2.2.2.2.2.2.2.2⟩

end Papers.arxiv_2405_14593

end
