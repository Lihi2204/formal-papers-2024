module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manas Bhatnagar, Robin Young, "A Convergent
   Front Tracking Scheme", arXiv:2411.09086, https://arxiv.org/abs/2411.09086. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_09086.EulerLagrangian

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.IntermediateValue

/-!
# Generalized Riemann Problem and Vacuum Criterion for Compressible Gas Dynamics

Global solvability and uniqueness of the positive-pressure generalized Riemann problem for the
Lagrangian $3 \times 3$ compressible Euler equations, secant wave-direction vectors, elementary
wave decompositions, and exact vacuum characterization from Subsection 8.1 of Manas Bhatnagar and
Robin Young, *Weak\* solutions III: A convergent front tracking scheme* (`arXiv:2411.09086`),
formalized on `EuclideanSpace ℝ (Fin 3)` under standard Lean axioms.

## Main declarations

* `invImpedanceAvg`, `invImpedanceAvg_pos`, `invImpedanceAvg_mul_sub_eq_integral`,
  `eulerSimpleWave_secant_zero`, `eulerSimpleWave_secant_two`,
  `HugoniotBranch.hasRankineHugoniot_backward`, `HugoniotBranch.hasRankineHugoniot_forward`.
* `eulerSecantDir`, `linearIndependent_eulerSecantDir`, `eulerWaveInvImpedance`,
  `eulerWaveInvImpedance_pos`, `eulerWavePhi`.
* `eulerVacuumCondition`, `IsEulerGRPSolution`, `IsEulerGRPSolution.wave_transitions`,
  `IsEulerGRPSolution.secant_decomp`.
* `existsUnique_eulerGRPSolution_iff_not_vacuum`, `existsUnique_eulerGRPSolution_of_not_integrable`,
  `tendsto_compressive_simpleWave_atTop_polytropic`, `eulerGRPSolution_polytropic_iff`,
  `eulerGRPSolution_positiveWidth_compressive_witness`, `eulerVacuum_rarefaction_gap`.

## Source correspondence

* Averaged inverse impedance and ahead/behind simple-wave and shock secant relations
  (`\eqref{gdsp}`, `\eqref{gdsh}`): `invImpedanceAvg`, `eulerSimpleWave_secant_zero`,
  `eulerSimpleWave_secant_two`, `HugoniotBranch.hasRankineHugoniot_backward`,
  `HugoniotBranch.hasRankineHugoniot_forward`, `eulerWavePhi`.
* Three-wave state decomposition and linearly independent secant directions (`\eqref{wvc}`,
  `\eqref{rgd}`): `eulerSecantDir`, `linearIndependent_eulerSecantDir`, `eulerWaveInvImpedance`,
  `IsEulerGRPSolution.wave_transitions`, `IsEulerGRPSolution.secant_decomp`.
* Global unique solvability of the Euler generalized Riemann problem and vacuum criterion
  (`\label{lem:strgRP}`, `\eqref{vac}`): `eulerVacuumCondition`, `IsEulerGRPSolution`,
  `existsUnique_eulerGRPSolution_iff_not_vacuum`, `existsUnique_eulerGRPSolution_of_not_integrable`,
  `tendsto_compressive_simpleWave_atTop_polytropic`, `eulerGRPSolution_polytropic_iff`,
  `eulerGRPSolution_positiveWidth_compressive_witness`, `eulerVacuum_rarefaction_gap`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2411_09086

open Set Filter Topology MeasureTheory intervalIntegral

private lemma ext_fin3 {x y : EuclideanSpace ℝ (Fin 3)}
    (h0 : x 0 = y 0) (h1 : x 1 = y 1) (h2 : x 2 = y 2) : x = y := by
  ext i; fin_cases i <;> assumption

private lemma uIcc_subset_Ioi_of_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : uIcc a b ⊆ Ioi 0 :=
  fun _ hx ↦ lt_of_lt_of_le (lt_min ha hb) hx.1

/-! ### Averaged Inverse Impedance and Secant Wave Relations -/

/-- Segment integral average $\langle 1/c \rangle_{lr} = \int_{-1/2}^{1/2}
c(\bar{p} + \eta(p_r - p_l), s)^{-1}\,d\eta$ of inverse acoustic impedance. -/
noncomputable def invImpedanceAvg (H : ThermodynamicEnthalpy) (pL pR s : ℝ) : ℝ :=
  ∫ η in (-2⁻¹ : ℝ)..(2⁻¹ : ℝ), (H.acousticImpedance ((pL + pR) / 2 + η * (pR - pL)) s)⁻¹

/-- Positivity of `invImpedanceAvg H pL pR s` for positive pressures $p_l, p_r > 0$. -/
theorem invImpedanceAvg_pos (H : ThermodynamicEnthalpy) {pL pR : ℝ} (hpL : 0 < pL) (hpR : 0 < pR)
    (s : ℝ) : 0 < invImpedanceAvg H pL pR s := by
  have hseg : ∀ η ∈ uIcc (-2⁻¹ : ℝ) (2⁻¹ : ℝ), 0 < (pL + pR) / 2 + η * (pR - pL) := fun η hη ↦ by
    have h1 : -2⁻¹ ≤ η ∧ η ≤ 2⁻¹ := by simpa [uIcc_of_le (by norm_num : (-2⁻¹ : ℝ) ≤ 2⁻¹)] using hη
    have ha : 0 ≤ 2⁻¹ - η := sub_nonneg.mpr h1.2
    have hb : 0 ≤ 2⁻¹ + η := by linarith [h1.1]
    have hab : (2⁻¹ - η) + (2⁻¹ + η) = 1 := by ring_nf
    have heq : (pL + pR) / 2 + η * (pR - pL) = (2⁻¹ - η) * pL + (2⁻¹ + η) * pR := by ring
    rw [heq]
    rcases eq_or_lt_of_le ha with ha0 | hapos
    · have hbpos : 0 < 2⁻¹ + η := by linarith
      nlinarith
    · exact add_pos_of_pos_of_nonneg (mul_pos hapos hpL) (mul_nonneg hb hpR.le)
  have hc : ContinuousOn
      (fun η ↦ (H.acousticImpedance ((pL + pR) / 2 + η * (pR - pL)) s)⁻¹) (uIcc (-2⁻¹) 2⁻¹) :=
    (H.continuousOn_inv_acousticImpedance s).comp
      (continuousOn_const.add (continuousOn_id.mul continuousOn_const)) fun η hη ↦ hseg η hη
  exact intervalIntegral.intervalIntegral_pos_of_pos_on hc.intervalIntegrable
    (fun η hη ↦ inv_pos.mpr (H.acousticImpedance_pos (hseg η (Ioo_subset_Icc_self hη |> fun h ↦ by
      rwa [uIcc_of_le (by norm_num : (-2⁻¹ : ℝ) ≤ 2⁻¹)])) s)) (by norm_num)

/-- Change-of-variables identity $\langle 1/c \rangle_{lr} (p_r - p_l) =
\int_{p_l}^{p_r} c(p, s)^{-1}\,dp$. -/
theorem invImpedanceAvg_mul_sub_eq_integral (H : ThermodynamicEnthalpy) (pL pR s : ℝ) :
    invImpedanceAvg H pL pR s * (pR - pL) = ∫ p in pL..pR, (H.acousticImpedance p s)⁻¹ := by
  by_cases h : pR - pL = 0
  · rw [sub_eq_zero.mp h]; simp
  · dsimp [invImpedanceAvg]
    have hcomp := intervalIntegral.smul_integral_comp_add_mul (a := (-2⁻¹ : ℝ)) (b := (2⁻¹ : ℝ))
      (f := fun p ↦ (H.acousticImpedance p s)⁻¹) (pR - pL) ((pL + pR) / 2)
    have hl : (pL + pR) / 2 + (pR - pL) * (-2⁻¹) = pL := by ring
    have hr : (pL + pR) / 2 + (pR - pL) * 2⁻¹ = pR := by ring
    rw [hl, hr, smul_eq_mul, mul_comm] at hcomp
    calc (∫ η in (-2⁻¹ : ℝ)..(2⁻¹ : ℝ),
            (H.acousticImpedance ((pL + pR) / 2 + η * (pR - pL)) s)⁻¹) * (pR - pL)
        = (∫ η in (-2⁻¹ : ℝ)..(2⁻¹ : ℝ),
            (H.acousticImpedance ((pL + pR) / 2 + (pR - pL) * η) s)⁻¹) * (pR - pL) := by
            congr 1; exact intervalIntegral.integral_congr fun η _ ↦ by ring_nf
      _ = _ := hcomp

/-- Symmetry $\langle 1/c \rangle_{rl} = \langle 1/c \rangle_{lr}$. -/
theorem invImpedanceAvg_comm (H : ThermodynamicEnthalpy) (pL pR s : ℝ) :
    invImpedanceAvg H pR pL s = invImpedanceAvg H pL pR s := by
  dsimp [invImpedanceAvg]
  have hcomp := intervalIntegral.integral_comp_neg
    (f := fun η ↦ (H.acousticImpedance ((pL + pR) / 2 + η * (pR - pL)) s)⁻¹)
    (a := (-2⁻¹ : ℝ)) (b := (2⁻¹ : ℝ))
  rw [neg_neg] at hcomp
  rw [← hcomp]
  exact intervalIntegral.integral_congr fun η _ ↦ by ring_nf

/-- Backward simple-wave ahead/behind secant formula $u_r - u_l = \langle 1/c \rangle_{lr}
(p_l - p_r)$ and $s_r - s_l = 0$ (ahead state $w_l$, behind state $w_r$). -/
theorem eulerSimpleWave_secant_zero (H : ThermodynamicEnthalpy)
    (wL : EuclideanSpace ℝ (Fin 3)) (ζ : ℝ) :
    let wR := eulerSimpleCurve H 0 wL ζ
    wR 1 - wL 1 = invImpedanceAvg H (wL 0) (wR 0) (wL 2) * (wL 0 - wR 0) ∧ wR 2 - wL 2 = 0 := by
  intro wR
  obtain ⟨hu, hs⟩ := eulerSimpleCurve_jump_zero H wL ζ
  rw [hu, ← invImpedanceAvg_mul_sub_eq_integral]
  exact ⟨by ring, sub_eq_zero.mpr hs⟩

/-- Forward simple-wave ahead/behind secant formula $u_r - u_l = \langle 1/c \rangle_{rl}
(p_r - p_l)$ and $s_r - s_l = 0$ (ahead state $w_r$, behind state $w_l$). -/
theorem eulerSimpleWave_secant_two (H : ThermodynamicEnthalpy)
    (wL : EuclideanSpace ℝ (Fin 3)) (ζ : ℝ) :
    let wR := eulerSimpleCurve H 2 wL ζ
    wR 1 - wL 1 = invImpedanceAvg H (wR 0) (wL 0) (wL 2) * (wR 0 - wL 0) ∧ wR 2 - wL 2 = 0 := by
  intro wR
  obtain ⟨hu, hs⟩ := eulerSimpleCurve_jump_two H wL ζ
  rw [invImpedanceAvg_comm, hu, ← invImpedanceAvg_mul_sub_eq_integral]
  exact ⟨rfl, sub_eq_zero.mpr hs⟩

/-- Backward compressive shock ($p_b > p_l > 0$, speed $\sigma < 0$) along `B` satisfies
`HasRankineHugoniot` and $u_b - u_l = |\sigma|^{-1}(p_l - p_b)$. -/
theorem HugoniotBranch.hasRankineHugoniot_backward {H : ThermodynamicEnthalpy}
    (B : HugoniotBranch H) {wL : EuclideanSpace ℝ (Fin 3)} (hwL : wL ∈ eulerDomain)
    {pB : ℝ} (hlt : wL 0 < pB) :
    let sB := B.shockEntropy (wL 0) (wL 2) pB
    let dv := H.specificVolume (wL 0) (wL 2) - H.specificVolume pB sB
    let uB := wL 1 - Real.sqrt ((pB - wL 0) * dv)
    let σ := -Real.sqrt ((pB - wL 0) / dv)
    σ < 0 ∧ (eulerLagrangianLaw H).HasRankineHugoniot wL (vec3 pB uB sB) σ ∧
      uB - wL 1 = |σ|⁻¹ * (wL 0 - pB) := by
  intro sB dv uB σ
  have hpL : 0 < wL 0 := (mem_eulerDomain_iff wL).1 hwL
  have hdp : 0 < pB - wL 0 := sub_pos.mpr hlt
  have hdv : 0 < dv := sub_pos.mpr (B.volume_lt hpL hlt (wL 2))
  have hrt : 0 < Real.sqrt ((pB - wL 0) / dv) := Real.sqrt_pos.mpr (div_pos hdp hdv)
  have hσ_neg : σ < 0 := neg_lt_zero.mpr hrt
  have hprod : Real.sqrt ((pB - wL 0) / dv) * Real.sqrt ((pB - wL 0) * dv) = pB - wL 0 := by
    rw [← Real.sqrt_mul (le_of_lt (div_pos hdp hdv)),
      show (pB - wL 0) / dv * ((pB - wL 0) * dv) = (pB - wL 0) ^ 2 by field_simp [ne_of_gt hdv],
      Real.sqrt_sq (le_of_lt hdp)]
  refine ⟨hσ_neg, (hasRankineHugoniot_eulerLagrangianLaw_ne_zero_iff H (ne_of_lt hσ_neg)).mpr ?_,
    ?_⟩
  · refine ⟨hwL, (mem_eulerDomain_iff _).2 (by simp [lt_trans hpL hlt]), ?_, ?_, ?_⟩
    · simp only [vec3_zero, vec3_one, vec3_two]
      have hsq : Real.sqrt ((pB - wL 0) * dv) = Real.sqrt ((pB - wL 0) / dv) * dv :=
        (calc Real.sqrt ((pB - wL 0) / dv) * dv
            = Real.sqrt ((pB - wL 0) / dv) * Real.sqrt (dv ^ 2) := by rw [Real.sqrt_sq hdv.le]
          _ = Real.sqrt ((pB - wL 0) * dv) := by
              rw [← Real.sqrt_mul (div_pos hdp hdv).le]; congr 1; field_simp [ne_of_gt hdv]).symm
      dsimp only [uB, σ, dv, sB] at hsq ⊢; linarith
    · simp only [vec3_zero, vec3_one]; dsimp only [uB, σ]; linarith
    · simpa [sB] using B.hugoniot_eq hpL hlt (wL 2)
  · have habs : |σ| = Real.sqrt ((pB - wL 0) / dv) := by dsimp [σ]; rw [abs_neg, abs_of_pos hrt]
    rw [habs, eq_comm, inv_mul_eq_iff_eq_mul₀ (ne_of_gt hrt)]; dsimp only [uB]; linarith

/-- Forward compressive shock ($p_b > p_r > 0$, speed $\sigma > 0$, behind state on the left and
ahead state on the right) along `B` satisfies `HasRankineHugoniot` and
$u_r - u_b = |\sigma|^{-1}(p_r - p_b)$. -/
theorem HugoniotBranch.hasRankineHugoniot_forward {H : ThermodynamicEnthalpy}
    (B : HugoniotBranch H) {wR : EuclideanSpace ℝ (Fin 3)} (hwR : wR ∈ eulerDomain)
    {pB : ℝ} (hlt : wR 0 < pB) :
    let sB := B.shockEntropy (wR 0) (wR 2) pB
    let dv := H.specificVolume (wR 0) (wR 2) - H.specificVolume pB sB
    let uB := wR 1 + Real.sqrt ((pB - wR 0) * dv)
    let σ := Real.sqrt ((pB - wR 0) / dv)
    0 < σ ∧ (eulerLagrangianLaw H).HasRankineHugoniot (vec3 pB uB sB) wR σ ∧
      wR 1 - uB = |σ|⁻¹ * (wR 0 - pB) := by
  intro sB dv uB σ
  have hpR : 0 < wR 0 := (mem_eulerDomain_iff wR).1 hwR
  have hdp : 0 < pB - wR 0 := sub_pos.mpr hlt
  have hdv : 0 < dv := sub_pos.mpr (B.volume_lt hpR hlt (wR 2))
  have hσ_pos : 0 < σ := Real.sqrt_pos.mpr (div_pos hdp hdv)
  have hprod : Real.sqrt ((pB - wR 0) / dv) * Real.sqrt ((pB - wR 0) * dv) = pB - wR 0 := by
    rw [← Real.sqrt_mul (le_of_lt (div_pos hdp hdv)),
      show (pB - wR 0) / dv * ((pB - wR 0) * dv) = (pB - wR 0) ^ 2 by field_simp [ne_of_gt hdv],
      Real.sqrt_sq (le_of_lt hdp)]
  refine ⟨hσ_pos, (hasRankineHugoniot_eulerLagrangianLaw_ne_zero_iff H (ne_of_gt hσ_pos)).mpr ?_,
    ?_⟩
  · refine ⟨(mem_eulerDomain_iff _).2 (by simp [lt_trans hpR hlt]), hwR, ?_, ?_, ?_⟩
    · simp only [vec3_zero, vec3_one, vec3_two]
      have hsq : Real.sqrt ((pB - wR 0) * dv) = Real.sqrt ((pB - wR 0) / dv) * dv :=
        (calc Real.sqrt ((pB - wR 0) / dv) * dv
            = Real.sqrt ((pB - wR 0) / dv) * Real.sqrt (dv ^ 2) := by rw [Real.sqrt_sq hdv.le]
          _ = Real.sqrt ((pB - wR 0) * dv) := by
              rw [← Real.sqrt_mul (div_pos hdp hdv).le]; congr 1; field_simp [ne_of_gt hdv]).symm
      dsimp only [uB, σ, dv, sB] at hsq ⊢; linarith
    · simp only [vec3_zero, vec3_one]; dsimp only [uB, σ]; linarith
    · simp only [vec3_zero, vec3_two]; linarith [B.hugoniot_eq hpR hlt (wR 2)]
  · rw [abs_of_pos hσ_pos, eq_comm, inv_mul_eq_iff_eq_mul₀ (ne_of_gt hσ_pos)]
    dsimp only [uB, σ]; linarith

/-- Secant wave-direction triple $\bar{r}_- = (-1, \mathrm{ic}_-, \mathrm{sp}_-)$,
$\bar{r}_0 = (0, 0, 1)$, $\bar{r}_+ = (1, \mathrm{ic}_+, \mathrm{sp}_+)$. -/
noncomputable def eulerSecantDir (icL spL icR spR : ℝ) (k : Fin 3) : EuclideanSpace ℝ (Fin 3) :=
  match k with
  | 0 => vec3 (-1) icL spL
  | 1 => vec3 0 0 1
  | 2 => vec3 1 icR spR

/-- Linear independence of the three Euler secant wave directions whenever both effective inverse
impedances $\mathrm{ic}_-, \mathrm{ic}_+$ are positive. -/
theorem linearIndependent_eulerSecantDir {icL icR : ℝ} (hicL : 0 < icL) (hicR : 0 < icR)
    (spL spR : ℝ) : LinearIndependent ℝ (eulerSecantDir icL spL icR spR) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have h0 := congr_arg (fun x : EuclideanSpace ℝ (Fin 3) ↦ x 0) hg
  have h1 := congr_arg (fun x : EuclideanSpace ℝ (Fin 3) ↦ x 1) hg
  have h2 := congr_arg (fun x : EuclideanSpace ℝ (Fin 3) ↦ x 2) hg
  simp only [Fin.sum_univ_three, PiLp.add_apply, PiLp.smul_apply, PiLp.zero_apply, smul_eq_mul,
    eulerSecantDir, vec3_zero, vec3_one, vec3_two, mul_zero, mul_one, mul_neg, add_zero] at h0 h1 h2
  have hg2 : g 2 = g 0 := by linarith
  rw [hg2, ← mul_add] at h1
  have hg0 : g 0 = 0 := (mul_eq_zero.mp h1).resolve_right (ne_of_gt (add_pos hicL hicR))
  have hg1 : g 1 = 0 := by rw [hg2, hg0, zero_mul] at h2; linarith
  intro i; fin_cases i <;> [exact hg0; exact hg1; exact hg2.trans hg0]

/-- Effective inverse impedance $1 / \{c\}$ across a generalized Riemann problem wave of width $w$
from ahead state $(p_a, s_a)$ to middle pressure $p_* > 0$: $\langle 1/c \rangle$ on simple waves
($w > 0$ or $p_* \le p_a$) and $|\sigma|^{-1}$ on zero-width shocks ($w \le 0$ and $p_* > p_a$). -/
noncomputable def eulerWaveInvImpedance (H : ThermodynamicEnthalpy) (B : HugoniotBranch H)
    (w pA sA pStar : ℝ) : ℝ :=
  if 0 < w ∨ pStar ≤ pA then invImpedanceAvg H pStar pA sA
  else Real.sqrt ((H.specificVolume pA sA -
    H.specificVolume pStar (B.shockEntropy pA sA pStar)) / (pStar - pA))

/-- Positivity of `eulerWaveInvImpedance H B w pA sA pStar` for $p_a, p_* > 0$. -/
theorem eulerWaveInvImpedance_pos (H : ThermodynamicEnthalpy) (B : HugoniotBranch H) (w : ℝ)
    {pA pStar : ℝ} (hpA : 0 < pA) (hpStar : 0 < pStar) (sA : ℝ) :
    0 < eulerWaveInvImpedance H B w pA sA pStar := by
  dsimp [eulerWaveInvImpedance]
  split_ifs with hsimp
  · exact invImpedanceAvg_pos H hpStar hpA sA
  · have hlt : pA < pStar := lt_of_not_ge (fun hle ↦ hsimp (Or.inr hle))
    exact Real.sqrt_pos.mpr (div_pos (sub_pos.mpr (B.volume_lt hpA hlt sA)) (sub_pos.mpr hlt))

/-! ### Generalized Riemann Problem and Vacuum Characterization -/

/-- Velocity transition function $\Phi_w(p_a, s_a, p_*)$ along the generalized Riemann problem wave
curve of width $w$ from ahead state $(p_a, s_a)$ to middle pressure $p_* > 0$: simple-wave integral
$\int_{p_a}^{p_*} c(p, s_a)^{-1}\,dp$ for $w > 0$ or $p_* \le p_a$, and Hugoniot shock jump for
$w \le 0$ and $p_* > p_a$. -/
noncomputable def eulerWavePhi (H : ThermodynamicEnthalpy) (B : HugoniotBranch H)
    (w pA sA pStar : ℝ) : ℝ :=
  if 0 < w ∨ pStar ≤ pA then ∫ p in pA..pStar, (H.acousticImpedance p sA)⁻¹
  else Real.sqrt ((pStar - pA) * (H.specificVolume pA sA -
    H.specificVolume pStar (B.shockEntropy pA sA pStar)))

/-- Secant factorization $\Phi_w(p_a, s_a, p_*) = (p_* - p_a) / \{c\}$. -/
theorem eulerWavePhi_eq_mul_invImpedance (H : ThermodynamicEnthalpy) (B : HugoniotBranch H)
    (w : ℝ) {pA pStar : ℝ} (hpA : 0 < pA) (sA : ℝ) :
    eulerWavePhi H B w pA sA pStar = (pStar - pA) * eulerWaveInvImpedance H B w pA sA pStar := by
  dsimp [eulerWavePhi, eulerWaveInvImpedance]
  split_ifs with hsimp
  · rw [invImpedanceAvg_comm, ← invImpedanceAvg_mul_sub_eq_integral]; ring
  · have hlt : pA < pStar := lt_of_not_ge (fun hle ↦ hsimp (Or.inr hle))
    have hdp : 0 < pStar - pA := sub_pos.mpr hlt
    have hdv : 0 ≤ H.specificVolume pA sA - H.specificVolume pStar (B.shockEntropy pA sA pStar) :=
      le_of_lt (sub_pos.mpr (B.volume_lt hpA hlt sA))
    calc Real.sqrt ((pStar - pA) * (H.specificVolume pA sA -
            H.specificVolume pStar (B.shockEntropy pA sA pStar)))
        = Real.sqrt ((pStar - pA) ^ 2 * ((H.specificVolume pA sA -
            H.specificVolume pStar (B.shockEntropy pA sA pStar)) / (pStar - pA))) := by
          congr 1; field_simp [ne_of_gt hdp]
      _ = (pStar - pA) * Real.sqrt ((H.specificVolume pA sA -
            H.specificVolume pStar (B.shockEntropy pA sA pStar)) / (pStar - pA)) := by
          rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (le_of_lt hdp)]

/-- Vacuum condition: both escaping rarefaction integrals are integrable on $(0, p_{l/r}]$ and
$u_r - u_l \ge \int_0^{p_l} c(p, s_l)^{-1}\,dp + \int_0^{p_r} c(p, s_r)^{-1}\,dp$. -/
def eulerVacuumCondition (H : ThermodynamicEnthalpy) (wL wR : EuclideanSpace ℝ (Fin 3)) : Prop :=
  IntegrableOn (fun p ↦ (H.acousticImpedance p (wL 2))⁻¹) (Ioc 0 (wL 0)) ∧
  IntegrableOn (fun p ↦ (H.acousticImpedance p (wR 2))⁻¹) (Ioc 0 (wR 0)) ∧
  (∫ p in Ioc 0 (wL 0), (H.acousticImpedance p (wL 2))⁻¹) +
    (∫ p in Ioc 0 (wR 0), (H.acousticImpedance p (wR 2))⁻¹) ≤ wR 1 - wL 1

/-- Positive-pressure Euler generalized Riemann problem solution $(p_*, u_*, s_1, s_2)$ with
backward width $w_1 = w_{L,w}$ and forward width $w_3 = w_{R,w}$ (contact width $0$) connecting
$w_l \to (p_*, u_*, s_1) \to (p_*, u_*, s_2) \to w_r$ by backward wave, contact, and forward
wave. -/
def IsEulerGRPSolution (H : ThermodynamicEnthalpy) (B : HugoniotBranch H)
    (wL_w wR_w : ℝ) (wL wR : EuclideanSpace ℝ (Fin 3)) (pStar uStar s1 s2 : ℝ) : Prop :=
  0 < pStar ∧
  uStar = wL 1 - eulerWavePhi H B wL_w (wL 0) (wL 2) pStar ∧
  uStar = wR 1 + eulerWavePhi H B wR_w (wR 0) (wR 2) pStar ∧
  s1 = (if 0 < wL_w ∨ pStar ≤ wL 0 then wL 2 else B.shockEntropy (wL 0) (wL 2) pStar) ∧
  s2 = (if 0 < wR_w ∨ pStar ≤ wR 0 then wR 2 else B.shockEntropy (wR 0) (wR 2) pStar)

/-- Physical elementary-wave transitions realized by an `IsEulerGRPSolution`: intermediate states
$w_1, w_2 \in \mathcal{U}$, a backward simple wave (rarefaction or positive-width compression) or
zero-width Rankine–Hugoniot shock $w_l \to w_1$, a stationary contact $w_1 \to w_2$, and a forward
simple wave or zero-width Rankine–Hugoniot shock $w_2 \to w_r$. -/
theorem IsEulerGRPSolution.wave_transitions {H : ThermodynamicEnthalpy} {B : HugoniotBranch H}
    {wL_w wR_w : ℝ} {wL wR : EuclideanSpace ℝ (Fin 3)} {pStar uStar s1 s2 : ℝ}
    (hwL : wL ∈ eulerDomain) (hwR : wR ∈ eulerDomain)
    (hsol : IsEulerGRPSolution H B wL_w wR_w wL wR pStar uStar s1 s2) :
    let w1 := vec3 pStar uStar s1
    let w2 := vec3 pStar uStar s2
    w1 ∈ eulerDomain ∧ w2 ∈ eulerDomain ∧
    (((0 < wL_w ∨ pStar ≤ wL 0) ∧ w1 = eulerSimpleCurve H 0 wL (wL 0 - pStar)) ∨
      (wL_w ≤ 0 ∧ wL 0 < pStar ∧
        ∃ σL < 0, (eulerLagrangianLaw H).HasRankineHugoniot wL w1 σL)) ∧
    ((eulerLagrangianLaw H).HasRankineHugoniot w1 w2 0 ∧ w2 = eulerSimpleCurve H 1 w1 (s2 - s1)) ∧
    (((0 < wR_w ∨ pStar ≤ wR 0) ∧ wR = eulerSimpleCurve H 2 w2 (wR 0 - pStar)) ∨
      (wR_w ≤ 0 ∧ wR 0 < pStar ∧
        ∃ σR > 0, (eulerLagrangianLaw H).HasRankineHugoniot w2 wR σR)) := by
  obtain ⟨hpStar, hu1, hu2, hs1, hs2⟩ := hsol
  intro w1 w2
  have hw1 : w1 ∈ eulerDomain := by simp [w1, hpStar]
  have hw2 : w2 ∈ eulerDomain := by simp [w2, hpStar]
  refine ⟨hw1, hw2, ?_, ?_, ?_⟩
  · by_cases hL : 0 < wL_w ∨ pStar ≤ wL 0
    · left; refine ⟨hL, ext_fin3 ?_ ?_ ?_⟩
      · simp [w1]
      · simp only [w1, vec3_one, hu1, eulerWavePhi, hL, ↓reduceIte, eulerSimpleCurve_zero_family,
          sub_sub_cancel]
        rw [intervalIntegral.integral_symm (wL 0) pStar]; ring
      · simp [w1, hs1, hL]
    · right
      have hwL_le : wL_w ≤ 0 := not_lt.mp (fun h ↦ hL (Or.inl h))
      have hlt : wL 0 < pStar := lt_of_not_ge (fun h ↦ hL (Or.inr h))
      obtain ⟨hσ, hrh, _⟩ := B.hasRankineHugoniot_backward hwL hlt
      refine ⟨hwL_le, hlt, _, hσ, ?_⟩
      have heq : w1 = vec3 pStar (wL 1 - Real.sqrt ((pStar - wL 0) *
          (H.specificVolume (wL 0) (wL 2) -
            H.specificVolume pStar (B.shockEntropy (wL 0) (wL 2) pStar))))
          (B.shockEntropy (wL 0) (wL 2) pStar) := by
        refine ext_fin3 ?_ ?_ ?_ <;> simp [w1, hu1, hs1, eulerWavePhi, hL]
      rwa [heq]
  · refine ⟨(hasRankineHugoniot_eulerLagrangianLaw_zero_iff H w1 w2).mpr
      ⟨hw1, hw2, by simp [w1, w2], by simp [w1, w2]⟩, ext_fin3 ?_ ?_ ?_⟩ <;> simp [w1, w2]
  · by_cases hR : 0 < wR_w ∨ pStar ≤ wR 0
    · left; refine ⟨hR, ext_fin3 ?_ ?_ ?_⟩
      · simp [w2]
      · simp only [w2, eulerSimpleCurve_two_family, vec3_zero, vec3_one, vec3_two,
          add_sub_cancel, hu2, hs2, eulerWavePhi, hR, ↓reduceIte]
        rw [intervalIntegral.integral_symm (wR 0) pStar]; ring
      · simp [w2, hs2, hR]
    · right
      have hwR_le : wR_w ≤ 0 := not_lt.mp (fun h ↦ hR (Or.inl h))
      have hlt : wR 0 < pStar := lt_of_not_ge (fun h ↦ hR (Or.inr h))
      obtain ⟨hσ, hrh, _⟩ := B.hasRankineHugoniot_forward hwR hlt
      refine ⟨hwR_le, hlt, _, hσ, ?_⟩
      have heq : w2 = vec3 pStar (wR 1 + Real.sqrt ((pStar - wR 0) *
          (H.specificVolume (wR 0) (wR 2) -
            H.specificVolume pStar (B.shockEntropy (wR 0) (wR 2) pStar))))
          (B.shockEntropy (wR 0) (wR 2) pStar) := by
        refine ext_fin3 ?_ ?_ ?_ <;> simp [w2, hu2, hs2, eulerWavePhi, hR]
      rwa [heq]

/-- Three-wave secant decomposition $w_1 - w_l = (p_l - p_*) \bar{r}_-$,
$w_2 - w_1 = (s_2 - s_1) \bar{r}_0$, $w_r - w_2 = (p_r - p_*) \bar{r}_+$ along linearly
independent directions `eulerSecantDir`. -/
theorem IsEulerGRPSolution.secant_decomp {H : ThermodynamicEnthalpy} {B : HugoniotBranch H}
    {wL_w wR_w : ℝ} {wL wR : EuclideanSpace ℝ (Fin 3)} {pStar uStar s1 s2 : ℝ}
    (hwL : wL ∈ eulerDomain) (hwR : wR ∈ eulerDomain)
    (hsol : IsEulerGRPSolution H B wL_w wR_w wL wR pStar uStar s1 s2) :
    let w1 := vec3 pStar uStar s1
    let w2 := vec3 pStar uStar s2
    let icL := eulerWaveInvImpedance H B wL_w (wL 0) (wL 2) pStar
    let spL := if 0 < wL_w ∨ pStar ≤ wL 0 then 0 else (s1 - wL 2) / (wL 0 - pStar)
    let icR := eulerWaveInvImpedance H B wR_w (wR 0) (wR 2) pStar
    let spR := if 0 < wR_w ∨ pStar ≤ wR 0 then 0 else (wR 2 - s2) / (wR 0 - pStar)
    LinearIndependent ℝ (eulerSecantDir icL spL icR spR) ∧
    w1 - wL = (wL 0 - pStar) • eulerSecantDir icL spL icR spR 0 ∧
    w2 - w1 = (s2 - s1) • eulerSecantDir icL spL icR spR 1 ∧
    wR - w2 = (wR 0 - pStar) • eulerSecantDir icL spL icR spR 2 := by
  obtain ⟨hpStar, hu1, hu2, hs1, hs2⟩ := hsol
  intro w1 w2 icL spL icR spR
  refine ⟨linearIndependent_eulerSecantDir
      (eulerWaveInvImpedance_pos H B wL_w ((mem_eulerDomain_iff _).1 hwL) hpStar (wL 2))
      (eulerWaveInvImpedance_pos H B wR_w ((mem_eulerDomain_iff _).1 hwR) hpStar (wR 2)) spL spR,
    ?_, ?_, ?_⟩
  · refine ext_fin3 ?_ ?_ ?_
    · simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, w1, eulerSecantDir, vec3_zero]; ring
    · simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, w1, eulerSecantDir, vec3_one, hu1,
        eulerWavePhi_eq_mul_invImpedance H B wL_w ((mem_eulerDomain_iff _).1 hwL) (wL 2), icL]; ring
    · simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, w1, eulerSecantDir, vec3_two]
      by_cases hL : 0 < wL_w ∨ pStar ≤ wL 0
      · simp [spL, hs1, hL]
      · have hne : wL 0 - pStar ≠ 0 :=
          sub_ne_zero.mpr (ne_of_lt (lt_of_not_ge fun h ↦ hL (Or.inr h)))
        simp only [spL, hL, ↓reduceIte, mul_div_cancel₀ _ hne]
  · refine ext_fin3 ?_ ?_ ?_ <;> simp [w1, w2, eulerSecantDir]
  · refine ext_fin3 ?_ ?_ ?_
    · simp [w2, eulerSecantDir]
    · simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, w2, eulerSecantDir, vec3_one, hu2,
        eulerWavePhi_eq_mul_invImpedance H B wR_w ((mem_eulerDomain_iff _).1 hwR) (wR 2), icR]; ring
    · simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, w2, eulerSecantDir, vec3_two]
      by_cases hR : 0 < wR_w ∨ pStar ≤ wR 0
      · simp [spR, hs2, hR]
      · have hne : wR 0 - pStar ≠ 0 :=
          sub_ne_zero.mpr (ne_of_lt (lt_of_not_ge fun h ↦ hR (Or.inr h)))
        simp only [spR, hR, ↓reduceIte, mul_div_cancel₀ _ hne]

private lemma continuousOn_eulerWavePhi (H : ThermodynamicEnthalpy) (B : HugoniotBranch H) (w : ℝ)
    {pA : ℝ} (hpA : 0 < pA) (sA : ℝ) :
    ContinuousOn (eulerWavePhi H B w pA sA) (Ioi 0) := by
  have hcont := H.continuousOn_inv_acousticImpedance sA
  have hL : ContinuousOn (fun p ↦ ∫ q in pA..p, (H.acousticImpedance q sA)⁻¹) (Ioi 0) := by
    intro p hp
    have hd := intervalIntegral.integral_hasDerivAt_right
      ((hcont.mono (uIcc_subset_Ioi_of_pos hpA hp)).intervalIntegrable)
      (hcont.stronglyMeasurableAtFilter isOpen_Ioi p hp) (hcont.continuousAt (Ioi_mem_nhds hp))
    exact hd.continuousAt.continuousWithinAt
  by_cases hw : 0 < w
  · exact hL.congr fun p _ ↦ by simp [eulerWavePhi, hw]
  · have hR : ContinuousOn (fun p ↦ Real.sqrt ((p - pA) * (H.specificVolume pA sA -
        H.specificVolume p (B.shockEntropy pA sA p)))) (Ici pA) :=
      ContinuousOn.sqrt ((continuousOn_id.sub continuousOn_const).mul (continuousOn_const.sub
        (H.contDiffOn_specificVolume.continuousOn.comp
          (continuousOn_id.prodMk (B.continuousOn_shockEntropy hpA sA))
          fun p hp ↦ lt_of_lt_of_le hpA hp)))
    intro p hp
    rcases lt_trichotomy p pA with hlt | heq | hgt
    · exact ((hL p hp).congr_of_eventuallyEq (by
        filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hlt)] with q hq
        simp [eulerWavePhi, le_of_lt hq]) (by simp [eulerWavePhi, le_of_lt hlt]))
    · subst heq
      rw [continuousWithinAt_iff_continuousAt (Ioi_mem_nhds hpA),
        continuousAt_iff_continuous_left_right]
      refine ⟨?_, ?_⟩
      · refine ((hL p hpA).continuousAt (Ioi_mem_nhds hpA)).continuousWithinAt.congr_of_eventuallyEq
          ?_ (by simp [eulerWavePhi])
        filter_upwards [self_mem_nhdsWithin] with q hq; simp [eulerWavePhi, mem_Iic.mp hq]
      · refine (hR p le_rfl).congr_of_eventuallyEq ?_ (by simp [eulerWavePhi])
        filter_upwards [self_mem_nhdsWithin] with q hq
        rcases eq_or_lt_of_le (mem_Ici.mp hq) with rfl | hqlt
        · simp [eulerWavePhi]
        · simp [eulerWavePhi, hw, not_le.mpr hqlt]
    · have hR_at : ContinuousAt (fun q ↦ Real.sqrt ((q - pA) * (H.specificVolume pA sA -
          H.specificVolume q (B.shockEntropy pA sA q)))) p :=
        (hR p (le_of_lt hgt)).continuousAt (Ici_mem_nhds hgt)
      refine hR_at.continuousWithinAt.congr_of_eventuallyEq ?_
        (by simp [eulerWavePhi, hw, not_le.mpr hgt])
      filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds hgt)] with q hq
      simp [eulerWavePhi, hw, not_le.mpr hq]

private lemma strictMonoOn_eulerWavePhi (H : ThermodynamicEnthalpy) (B : HugoniotBranch H) (w : ℝ)
    {pA : ℝ} (hpA : 0 < pA) (sA : ℝ) :
    StrictMonoOn (eulerWavePhi H B w pA sA) (Ioi 0) := by
  intro p₁ hp₁ p₂ hp₂ hlt
  have hcont := H.continuousOn_inv_acousticImpedance sA
  have hpos_int : ∀ {a b}, 0 < a → a < b → 0 < ∫ p in a..b, (H.acousticImpedance p sA)⁻¹ :=
    fun ha hab ↦ intervalIntegral.intervalIntegral_pos_of_pos_on
      ((hcont.mono (uIcc_subset_Ioi_of_pos ha (lt_trans ha hab))).intervalIntegrable)
      (fun x hx ↦ inv_pos.mpr (H.acousticImpedance_pos (lt_trans ha hx.1) sA)) hab
  have hsimp_lt : (∫ p in pA..p₁, (H.acousticImpedance p sA)⁻¹) <
      ∫ p in pA..p₂, (H.acousticImpedance p sA)⁻¹ := by
    have hsplit := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      ((hcont.mono (uIcc_subset_Ioi_of_pos hpA hp₁)).intervalIntegrable)
      ((hcont.mono (uIcc_subset_Ioi_of_pos hp₁ hp₂)).intervalIntegrable)
    linarith [hpos_int hp₁ hlt]
  by_cases hw : 0 < w
  · simpa [eulerWavePhi, hw] using hsimp_lt
  · by_cases h2 : p₂ ≤ pA
    · have h1 : p₁ ≤ pA := le_trans (le_of_lt hlt) h2
      simpa [eulerWavePhi, h1, h2] using hsimp_lt
    · by_cases h1 : p₁ ≤ pA
      · simp only [eulerWavePhi, hw, h1, h2, or_false, or_true, ↓reduceIte]
        have hL0 : ∫ p in pA..p₁, (H.acousticImpedance p sA)⁻¹ ≤ 0 := by
          rcases eq_or_lt_of_le h1 with rfl | h1lt
          · simp
          · rw [intervalIntegral.integral_symm]; linarith [hpos_int hp₁ h1lt]
        have hR0 : 0 < Real.sqrt ((p₂ - pA) * (H.specificVolume pA sA -
            H.specificVolume p₂ (B.shockEntropy pA sA p₂))) :=
          Real.sqrt_pos.mpr (mul_pos (sub_pos.mpr (lt_of_not_ge h2))
            (sub_pos.mpr (B.volume_lt hpA (lt_of_not_ge h2) sA)))
        linarith
      · simp only [eulerWavePhi, hw, h1, h2, or_self, ↓reduceIte]
        exact B.strictMonoOn_velJump hpA sA (le_of_lt (lt_of_not_ge h1))
          (le_of_lt (lt_of_not_ge h2)) hlt

private lemma tendsto_eulerWavePhi_atTop (H : ThermodynamicEnthalpy) (B : HugoniotBranch H) (w : ℝ)
    {pA : ℝ} (hpA : 0 < pA) (sA : ℝ)
    (hcomp : 0 < w → Tendsto (fun p ↦ ∫ q in pA..p, (H.acousticImpedance q sA)⁻¹) atTop atTop) :
    Tendsto (eulerWavePhi H B w pA sA) atTop atTop := by
  by_cases hw : 0 < w
  · exact (hcomp hw).congr fun p ↦ by simp [eulerWavePhi, hw]
  · refine (B.tendsto_velJump_atTop hpA sA).congr' ?_
    filter_upwards [eventually_gt_atTop pA] with p hp; simp [eulerWavePhi, hw, not_le.mpr hp]

private lemma inv_impedance_pos_int_le {H : ThermodynamicEnthalpy} {pA : ℝ} (sA : ℝ)
    (hint : IntegrableOn (fun p ↦ (H.acousticImpedance p sA)⁻¹) (Ioc 0 pA))
    {p : ℝ} (hp : 0 < p) (hle : p ≤ pA) :
    ∫ q in p..pA, (H.acousticImpedance q sA)⁻¹ <
      ∫ q in Ioc 0 pA, (H.acousticImpedance q sA)⁻¹ := by
  have hnn : 0 ≤ᵐ[volume.restrict (Ioc 0 pA)] fun q ↦ (H.acousticImpedance q sA)⁻¹ := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with q hq
    exact le_of_lt (inv_pos.mpr (H.acousticImpedance_pos hq.1 sA))
  have h1 : IntegrableOn (fun q ↦ (H.acousticImpedance q sA)⁻¹) (Ioc 0 p) :=
    hint.mono_set (Ioc_subset_Ioc_right hle)
  have h2 : IntegrableOn (fun q ↦ (H.acousticImpedance q sA)⁻¹) (Ioc p pA) :=
    hint.mono_set (Ioc_subset_Ioc_left (le_of_lt hp))
  have hdisj : Disjoint (Ioc 0 p) (Ioc p pA) := Ioc_disjoint_Ioc_of_le le_rfl
  have hunion : Ioc 0 p ∪ Ioc p pA = Ioc 0 pA := Ioc_union_Ioc_eq_Ioc (le_of_lt hp) hle
  rw [intervalIntegral.integral_of_le hle, ← hunion,
    setIntegral_union hdisj measurableSet_Ioc h1 h2]
  have hpos : 0 < ∫ q in Ioc 0 p, (H.acousticImpedance q sA)⁻¹ := by
    have hsub : Ioc (p / 2) p ⊆ Ioc 0 p := Ioc_subset_Ioc_left (by linarith)
    have hnn' : 0 ≤ᵐ[volume.restrict (Ioc 0 p)] fun q ↦ (H.acousticImpedance q sA)⁻¹ :=
      ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Ioc_right hle) hnn
    have hle1 : ∫ q in Ioc (p / 2) p, (H.acousticImpedance q sA)⁻¹ ≤
        ∫ q in Ioc 0 p, (H.acousticImpedance q sA)⁻¹ :=
      setIntegral_mono_set h1 hnn' (Eventually.of_forall fun _ h ↦ hsub h)
    have hpos1 : 0 < ∫ q in (p / 2)..p, (H.acousticImpedance q sA)⁻¹ :=
      intervalIntegral.intervalIntegral_pos_of_pos_on
        (((H.continuousOn_inv_acousticImpedance sA).mono
          (uIcc_subset_Ioi_of_pos (by linarith) hp)).intervalIntegrable)
        (fun x hx ↦ inv_pos.mpr (H.acousticImpedance_pos (by linarith [hx.1]) sA)) (by linarith)
    rw [intervalIntegral.integral_of_le (by linarith)] at hpos1; linarith
  linarith

private lemma tendsto_inv_impedance_zero (H : ThermodynamicEnthalpy) {m pA : ℝ}
    (hm : 0 < m) (hmp : m ≤ pA) (sA : ℝ)
    (hint : IntegrableOn (fun p ↦ (H.acousticImpedance p sA)⁻¹) (Ioc 0 pA)) :
    Tendsto (fun n : ℕ ↦ ∫ p in (m / (n + 1 : ℝ))..pA, (H.acousticImpedance p sA)⁻¹) atTop
      (𝓝 (∫ p in Ioc 0 pA, (H.acousticImpedance p sA)⁻¹)) := by
  have ha : Tendsto (fun n : ℕ ↦ m / (n + 1 : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hcov := aecover_Ioc_of_Ioc (μ := volume) ha (tendsto_const_nhds (x := pA))
  refine (hcov.integral_tendsto_of_countably_generated hint).congr fun n ↦ ?_
  have h1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have hpos : 0 < m / (n + 1 : ℝ) := div_pos hm (by linarith)
  have hle : m / (n + 1 : ℝ) ≤ pA := le_trans (div_le_self (le_of_lt hm) h1) hmp
  rw [intervalIntegral.integral_of_le hle, Measure.restrict_restrict measurableSet_Ioc,
    inter_eq_left.mpr (Ioc_subset_Ioc_left (le_of_lt hpos))]

/-- The positive-pressure Euler generalized Riemann problem with widths `(wL_w, 0, wR_w)` has a
unique solution if and only if the vacuum condition fails (assuming compressive simple-wave
integrals diverge at $p \to \infty$ whenever the corresponding width is strictly positive). -/
theorem existsUnique_eulerGRPSolution_iff_not_vacuum (H : ThermodynamicEnthalpy)
    (B : HugoniotBranch H) (wL_w wR_w : ℝ) {wL wR : EuclideanSpace ℝ (Fin 3)}
    (hwL : wL ∈ eulerDomain) (hwR : wR ∈ eulerDomain)
    (hcompL : 0 < wL_w →
      Tendsto (fun p ↦ ∫ q in (wL 0)..p, (H.acousticImpedance q (wL 2))⁻¹) atTop atTop)
    (hcompR : 0 < wR_w →
      Tendsto (fun p ↦ ∫ q in (wR 0)..p, (H.acousticImpedance q (wR 2))⁻¹) atTop atTop) :
    (∃! q : ℝ × ℝ × ℝ × ℝ, IsEulerGRPSolution H B wL_w wR_w wL wR q.1 q.2.1 q.2.2.1 q.2.2.2) ↔
      ¬eulerVacuumCondition H wL wR := by
  have hpL0 : 0 < wL 0 := mem_eulerDomain_iff _ |>.1 hwL
  have hpR0 : 0 < wR 0 := mem_eulerDomain_iff _ |>.1 hwR
  let F : ℝ → ℝ := fun p ↦
    eulerWavePhi H B wL_w (wL 0) (wL 2) p + eulerWavePhi H B wR_w (wR 0) (wR 2) p
  have hF_cont : ContinuousOn F (Ioi 0) :=
    (continuousOn_eulerWavePhi H B wL_w hpL0 (wL 2)).add
      (continuousOn_eulerWavePhi H B wR_w hpR0 (wR 2))
  have hF_mono : StrictMonoOn F (Ioi 0) :=
    (strictMonoOn_eulerWavePhi H B wL_w hpL0 (wL 2)).add
      (strictMonoOn_eulerWavePhi H B wR_w hpR0 (wR 2))
  have hF_top : Tendsto F atTop atTop :=
    (tendsto_eulerWavePhi_atTop H B wL_w hpL0 (wL 2) hcompL).atTop_add_atTop
      (tendsto_eulerWavePhi_atTop H B wR_w hpR0 (wR 2) hcompR)
  have hsol_iff : ∀ pStar uStar s1 s2,
      IsEulerGRPSolution H B wL_w wR_w wL wR pStar uStar s1 s2 ↔
      0 < pStar ∧ F pStar = wL 1 - wR 1 ∧
      uStar = wL 1 - eulerWavePhi H B wL_w (wL 0) (wL 2) pStar ∧
      s1 = (if 0 < wL_w ∨ pStar ≤ wL 0 then wL 2 else B.shockEntropy (wL 0) (wL 2) pStar) ∧
      s2 = (if 0 < wR_w ∨ pStar ≤ wR 0 then wR 2 else B.shockEntropy (wR 0) (wR 2) pStar) := by
    intro p u s1 s2; simp only [IsEulerGRPSolution, F]; constructor
    · rintro ⟨hp, hu1, hu2, hs1, hs2⟩; exact ⟨hp, by linarith, hu1, hs1, hs2⟩
    · rintro ⟨hp, hF, hu1, hs1, hs2⟩; exact ⟨hp, hu1, by linarith, hs1, hs2⟩
  constructor
  · rintro ⟨⟨pStar, uStar, s1, s2⟩, hsol, _⟩ ⟨hintL, hintR, hvac⟩
    obtain ⟨hp, hF, _, _, _⟩ := (hsol_iff pStar uStar s1 s2).mp hsol
    have hPhi_gt : ∀ {w pA sA} (hpA : 0 < pA)
        (hi : IntegrableOn (fun q ↦ (H.acousticImpedance q sA)⁻¹) (Ioc 0 pA)),
        -(∫ q in Ioc 0 pA, (H.acousticImpedance q sA)⁻¹) < eulerWavePhi H B w pA sA pStar := by
      intro w pA sA hpA hi
      have hpos : 0 < ∫ q in Ioc 0 pA, (H.acousticImpedance q sA)⁻¹ := by
        have := inv_impedance_pos_int_le sA hi (half_pos hpA) (by linarith)
        have h0 : 0 ≤ ∫ q in (pA / 2)..pA, (H.acousticImpedance q sA)⁻¹ :=
          intervalIntegral.integral_nonneg (by linarith) fun x hx ↦
            le_of_lt (inv_pos.mpr (H.acousticImpedance_pos (by linarith [hx.1]) sA))
        linarith
      by_cases hsimp : 0 < w ∨ pStar ≤ pA
      · simp only [eulerWavePhi, hsimp, ↓reduceIte]
        rcases le_or_gt pStar pA with hle | hgt
        · rw [intervalIntegral.integral_symm]
          linarith [inv_impedance_pos_int_le sA hi hp hle]
        · have hnn : 0 ≤ ∫ q in pA..pStar, (H.acousticImpedance q sA)⁻¹ :=
            intervalIntegral.integral_nonneg (le_of_lt hgt) fun x hx ↦
              le_of_lt (inv_pos.mpr (H.acousticImpedance_pos (lt_of_lt_of_le hpA hx.1) sA))
          linarith
      · simp only [eulerWavePhi, hsimp, ↓reduceIte]
        linarith [Real.sqrt_nonneg ((pStar - pA) * (H.specificVolume pA sA -
          H.specificVolume pStar (B.shockEntropy pA sA pStar)))]
    linarith [hPhi_gt (w := wL_w) hpL0 hintL, hPhi_gt (w := wR_w) hpR0 hintR]
  · intro hnvac
    have hlow : ∃ a ∈ Ioi (0 : ℝ), F a < wL 1 - wR 1 := by
      by_contra hno; push Not at hno
      have hseq (pA sA : ℝ) (hpA : 0 < pA) (n : ℕ) :
          IntegrableOn (fun p ↦ (H.acousticImpedance p sA)⁻¹) (Ioc (pA / (n + 1 : ℝ)) pA) :=
        ((H.continuousOn_inv_acousticImpedance sA).mono
          (uIcc_subset_Ioi_of_pos (div_pos hpA (by positivity)) hpA)).intervalIntegrable.1
      have hbd_pair : ∀ {p : ℝ}, 0 < p → p ≤ min (wL 0) (wR 0) →
          (∫ q in p..(wL 0), (H.acousticImpedance q (wL 2))⁻¹) +
            (∫ q in p..(wR 0), (H.acousticImpedance q (wR 2))⁻¹) ≤ wR 1 - wL 1 := by
        intro p hp hle
        have h1 : p ≤ wL 0 := le_trans hle (min_le_left _ _)
        have h2 : p ≤ wR 0 := le_trans hle (min_le_right _ _)
        have hF := hno p hp
        simp only [F, eulerWavePhi, h1, h2, or_true, ↓reduceIte] at hF
        rw [intervalIntegral.integral_symm p (wL 0), intervalIntegral.integral_symm p (wR 0)] at hF
        linarith
      have hint_of : ∀ {pA sA : ℝ} (hpA : 0 < pA)
          (hbound : ∀ p, 0 < p → p ≤ min (wL 0) (wR 0) →
            ∫ q in p..pA, (H.acousticImpedance q sA)⁻¹ ≤ wR 1 - wL 1),
          IntegrableOn (fun p ↦ (H.acousticImpedance p sA)⁻¹) (Ioc 0 pA) := by
        intro pA sA hpA hbound
        have ha : Tendsto (fun n : ℕ ↦ pA / (n + 1 : ℝ)) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
        refine integrableOn_Ioc_of_intervalIntegral_norm_bounded_left (I := wR 1 - wL 1)
          (hseq pA sA hpA) ha ?_
        filter_upwards [ha.eventually (Iio_mem_nhds (lt_min hpL0 hpR0))] with n hn
        have h1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
        have hpos : 0 < pA / (n + 1 : ℝ) := div_pos hpA (by linarith)
        have hle : pA / (n + 1 : ℝ) ≤ pA := div_le_self (le_of_lt hpA) h1
        have heq : ∫ q in Ioc (pA / (n + 1 : ℝ)) pA, ‖(H.acousticImpedance q sA)⁻¹‖ =
            ∫ q in (pA / (n + 1 : ℝ))..pA, (H.acousticImpedance q sA)⁻¹ := by
          rw [intervalIntegral.integral_of_le hle]
          refine setIntegral_congr_fun measurableSet_Ioc fun q hq ↦
            Real.norm_of_nonneg (le_of_lt (inv_pos.mpr
              (H.acousticImpedance_pos (lt_trans hpos hq.1) sA)))
        rw [heq]; exact hbound _ hpos (le_of_lt hn)
      have hintL : IntegrableOn (fun p ↦ (H.acousticImpedance p (wL 2))⁻¹) (Ioc 0 (wL 0)) :=
        hint_of hpL0 fun p hp hle ↦ by
          have h0 : 0 ≤ ∫ q in p..(wR 0), (H.acousticImpedance q (wR 2))⁻¹ :=
            intervalIntegral.integral_nonneg (le_trans hle (min_le_right _ _)) fun x hx ↦
              le_of_lt (inv_pos.mpr (H.acousticImpedance_pos (lt_of_lt_of_le hp hx.1) (wR 2)))
          linarith [hbd_pair hp hle]
      have hintR : IntegrableOn (fun p ↦ (H.acousticImpedance p (wR 2))⁻¹) (Ioc 0 (wR 0)) :=
        hint_of hpR0 fun p hp hle ↦ by
          have h0 : 0 ≤ ∫ q in p..(wL 0), (H.acousticImpedance q (wL 2))⁻¹ :=
            intervalIntegral.integral_nonneg (le_trans hle (min_le_left _ _)) fun x hx ↦
              le_of_lt (inv_pos.mpr (H.acousticImpedance_pos (lt_of_lt_of_le hp hx.1) (wL 2)))
          linarith [hbd_pair hp hle]
      refine hnvac ⟨hintL, hintR, ?_⟩
      let m := min (wL 0) (wR 0)
      have hm : 0 < m := lt_min hpL0 hpR0
      have hlimL := tendsto_inv_impedance_zero H hm (min_le_left _ _) (wL 2) hintL
      have hlimR := tendsto_inv_impedance_zero H hm (min_le_right _ _) (wR 2) hintR
      exact le_of_tendsto (hlimL.add hlimR) (Eventually.of_forall fun n ↦
        hbd_pair (div_pos hm (by positivity))
          (div_le_self (le_of_lt hm) (by linarith [Nat.cast_nonneg (α := ℝ) n])))
    obtain ⟨a, ha, hFa⟩ := hlow
    obtain ⟨b, hFb, hab⟩ := ((hF_top.eventually (eventually_gt_atTop (wL 1 - wR 1))).and
      (eventually_gt_atTop a)).exists
    obtain ⟨pStar, hpStarIcc, hFpStar⟩ :=
      intermediate_value_Icc (le_of_lt hab) (hF_cont.mono fun x hx ↦ lt_of_lt_of_le ha hx.1)
        ⟨le_of_lt hFa, le_of_lt hFb⟩
    have hpStar : 0 < pStar := lt_of_lt_of_le ha hpStarIcc.1
    refine ⟨(pStar, wL 1 - eulerWavePhi H B wL_w (wL 0) (wL 2) pStar,
        if 0 < wL_w ∨ pStar ≤ wL 0 then wL 2 else B.shockEntropy (wL 0) (wL 2) pStar,
        if 0 < wR_w ∨ pStar ≤ wR 0 then wR 2 else B.shockEntropy (wR 0) (wR 2) pStar),
      (hsol_iff _ _ _ _).mpr ⟨hpStar, hFpStar, rfl, rfl, rfl⟩, ?_⟩
    rintro ⟨p', u', s1', s2'⟩ hsol'
    obtain ⟨hp', hFp', hu', hs1', hs2'⟩ := (hsol_iff p' u' s1' s2').mp hsol'
    have hp_eq : p' = pStar := hF_mono.injOn hp' hpStar (hFp'.trans hFpStar.symm)
    subst hp_eq; exact Prod.ext rfl (Prod.ext hu' (Prod.ext hs1' hs2'))

/-- When either vacuum-escape rarefaction integral diverges at $p = 0$, the positive-pressure
generalized Riemann problem is unconditionally uniquely solvable without vacuum. -/
theorem existsUnique_eulerGRPSolution_of_not_integrable (H : ThermodynamicEnthalpy)
    (B : HugoniotBranch H) (wL_w wR_w : ℝ) {wL wR : EuclideanSpace ℝ (Fin 3)}
    (hwL : wL ∈ eulerDomain) (hwR : wR ∈ eulerDomain)
    (hcompL : 0 < wL_w →
      Tendsto (fun p ↦ ∫ q in (wL 0)..p, (H.acousticImpedance q (wL 2))⁻¹) atTop atTop)
    (hcompR : 0 < wR_w →
      Tendsto (fun p ↦ ∫ q in (wR 0)..p, (H.acousticImpedance q (wR 2))⁻¹) atTop atTop)
    (hdiv : ¬IntegrableOn (fun p ↦ (H.acousticImpedance p (wL 2))⁻¹) (Ioc 0 (wL 0)) ∨
      ¬IntegrableOn (fun p ↦ (H.acousticImpedance p (wR 2))⁻¹) (Ioc 0 (wR 0))) :
    ∃! q : ℝ × ℝ × ℝ × ℝ, IsEulerGRPSolution H B wL_w wR_w wL wR q.1 q.2.1 q.2.2.1 q.2.2.2 :=
  (existsUnique_eulerGRPSolution_iff_not_vacuum H B wL_w wR_w hwL hwR hcompL hcompR).mpr
    fun ⟨hL, hR, _⟩ ↦ hdiv.elim (· hL) (· hR)

private lemma polytropic_inv_impedance_integral {γ : ℝ} (hγ : 1 < γ) {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) (s : ℝ) :
    ∫ p in a..b, ((polytropicEnthalpy γ hγ).acousticImpedance p s)⁻¹ =
      2 / (γ - 1) * (polytropicEnthalpy γ hγ).soundSpeed b s -
      2 / (γ - 1) * (polytropicEnthalpy γ hγ).soundSpeed a s := by
  have hγ0 : 0 < γ := lt_trans zero_lt_one hγ
  have hγ1 : 0 < γ - 1 := sub_pos.mpr hγ
  have hexp_gt : -1 < -((γ + 1) / (2 * γ)) := by
    rw [neg_lt_neg_iff, div_lt_one (by positivity)]; linarith
  have hexp_add : -((γ + 1) / (2 * γ)) + 1 = (γ - 1) / (2 * γ) := by field_simp; ring
  let C : ℝ := (Real.sqrt γ)⁻¹ * Real.exp (s / (2 * γ))
  have hcongr : ∀ {p : ℝ}, 0 < p →
      ((polytropicEnthalpy γ hγ).acousticImpedance p s)⁻¹ = C * p ^ (-((γ + 1) / (2 * γ))) := by
    intro p hp
    rw [polytropicEnthalpy_acousticImpedance hγ hp s, mul_inv, mul_inv,
      show (Real.exp (-s / (2 * γ)))⁻¹ = Real.exp (s / (2 * γ)) by
        rw [← Real.exp_neg]; congr 1; ring, ← Real.rpow_neg (le_of_lt hp)]
  have h1 : ∫ p in a..b, ((polytropicEnthalpy γ hγ).acousticImpedance p s)⁻¹ =
      ∫ p in a..b, C * p ^ (-((γ + 1) / (2 * γ))) :=
    intervalIntegral.integral_congr fun p hp ↦ hcongr (uIcc_subset_Ioi_of_pos ha hb hp)
  rw [h1, intervalIntegral.integral_const_mul, integral_rpow (Or.inl hexp_gt), hexp_add,
    polytropicEnthalpy_soundSpeed hγ hb s, polytropicEnthalpy_soundSpeed hγ ha s]
  have hsqne : Real.sqrt γ ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hγ0)
  have hγ1ne : γ - 1 ≠ 0 := ne_of_gt hγ1
  dsimp [C]; field_simp; rw [Real.sq_sqrt (le_of_lt hγ0)]

/-- For an ideal polytropic gas ($\gamma > 1$), the compressive simple-wave velocity integral
$\int_{p_a}^p c(q, s_a)^{-1}\,dq$ diverges to $+\infty$ as $p \to +\infty$. -/
theorem tendsto_compressive_simpleWave_atTop_polytropic {γ : ℝ} (hγ : 1 < γ)
    {pA : ℝ} (hpA : 0 < pA) (sA : ℝ) :
    Tendsto (fun p ↦ ∫ q in pA..p, ((polytropicEnthalpy γ hγ).acousticImpedance q sA)⁻¹)
      atTop atTop := by
  have hγ0 : 0 < γ := lt_trans zero_lt_one hγ
  have hγ1 : 0 < γ - 1 := sub_pos.mpr hγ
  have hexp_pos : 0 < (γ - 1) / (2 * γ) := div_pos hγ1 (by positivity)
  have hK_pos : 0 < 2 / (γ - 1) * (Real.sqrt γ * Real.exp (sA / (2 * γ))) := by positivity
  have hlim : Tendsto (fun p : ℝ ↦
      2 / (γ - 1) * (Real.sqrt γ * Real.exp (sA / (2 * γ))) * p ^ ((γ - 1) / (2 * γ)) -
      2 / (γ - 1) * (polytropicEnthalpy γ hγ).soundSpeed pA sA) atTop atTop :=
    ((tendsto_rpow_atTop hexp_pos).const_mul_atTop hK_pos).atTop_add tendsto_const_nhds
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with p hp
  rw [polytropic_inv_impedance_integral hγ hpA hp sA, polytropicEnthalpy_soundSpeed hγ hp sA]
  ring

private lemma polytropic_escape_integral {γ : ℝ} (hγ : 1 < γ) {pA : ℝ} (hpA : 0 < pA) (s : ℝ) :
    IntegrableOn (fun p ↦ ((polytropicEnthalpy γ hγ).acousticImpedance p s)⁻¹) (Ioc 0 pA) ∧
    ∫ p in Ioc 0 pA, ((polytropicEnthalpy γ hγ).acousticImpedance p s)⁻¹ =
      2 / (γ - 1) * (polytropicEnthalpy γ hγ).soundSpeed pA s := by
  have hγ0 : 0 < γ := lt_trans zero_lt_one hγ
  have hγ1 : 0 < γ - 1 := sub_pos.mpr hγ
  have ha : Tendsto (fun n : ℕ ↦ pA / (n + 1 : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hint : IntegrableOn (fun p ↦ ((polytropicEnthalpy γ hγ).acousticImpedance p s)⁻¹)
      (Ioc 0 pA) := by
    refine integrableOn_Ioc_of_intervalIntegral_norm_bounded_left
      (I := 2 / (γ - 1) * (polytropicEnthalpy γ hγ).soundSpeed pA s) (fun n ↦
        (((polytropicEnthalpy γ hγ).continuousOn_inv_acousticImpedance s).mono
          (uIcc_subset_Ioi_of_pos (div_pos hpA (by positivity)) hpA)).intervalIntegrable.1) ha ?_
    refine Eventually.of_forall fun n ↦ ?_
    have h1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have hpos : 0 < pA / (n + 1 : ℝ) := div_pos hpA (by linarith)
    have hle : pA / (n + 1 : ℝ) ≤ pA := div_le_self (le_of_lt hpA) h1
    have heq : ∫ q in Ioc (pA / (n + 1 : ℝ)) pA,
        ‖((polytropicEnthalpy γ hγ).acousticImpedance q s)⁻¹‖ =
        ∫ q in (pA / (n + 1 : ℝ))..pA, ((polytropicEnthalpy γ hγ).acousticImpedance q s)⁻¹ := by
      rw [intervalIntegral.integral_of_le hle]
      refine setIntegral_congr_fun measurableSet_Ioc fun q hq ↦ Real.norm_of_nonneg
        (le_of_lt (inv_pos.mpr ((polytropicEnthalpy γ hγ).acousticImpedance_pos
          (lt_trans hpos hq.1) s)))
    rw [heq, polytropic_inv_impedance_integral hγ hpos hpA s]
    have hspos : 0 < (polytropicEnthalpy γ hγ).soundSpeed (pA / (n + 1 : ℝ)) s :=
      (polytropicEnthalpy γ hγ).soundSpeed_pos hpos s
    nlinarith [div_pos (by norm_num : (0 : ℝ) < 2) hγ1]
  refine ⟨hint, ?_⟩
  have hlim1 := tendsto_inv_impedance_zero (polytropicEnthalpy γ hγ) hpA le_rfl s hint
  have hlim2 : Tendsto (fun n : ℕ ↦ 2 / (γ - 1) * (polytropicEnthalpy γ hγ).soundSpeed pA s -
      2 / (γ - 1) * (polytropicEnthalpy γ hγ).soundSpeed (pA / (n + 1 : ℝ)) s) atTop
      (𝓝 (2 / (γ - 1) * (polytropicEnthalpy γ hγ).soundSpeed pA s)) := by
    have hexp_pos : 0 < (γ - 1) / (2 * γ) := div_pos hγ1 (by positivity)
    have hrpow : Tendsto (fun n : ℕ ↦ (pA / (n + 1 : ℝ)) ^ ((γ - 1) / (2 * γ))) atTop (𝓝 0) := by
      have hcomp := ((Real.continuous_rpow_const (le_of_lt hexp_pos)).continuousAt.tendsto).comp ha
      rw [Real.zero_rpow (ne_of_gt hexp_pos)] at hcomp; exact hcomp
    have hsound : Tendsto (fun n : ℕ ↦
        (polytropicEnthalpy γ hγ).soundSpeed (pA / (n + 1 : ℝ)) s) atTop (𝓝 0) := by
      have heq : (fun n : ℕ ↦ (polytropicEnthalpy γ hγ).soundSpeed (pA / (n + 1 : ℝ)) s) =
          fun n : ℕ ↦ Real.sqrt γ * Real.exp (s / (2 * γ)) *
            (pA / (n + 1 : ℝ)) ^ ((γ - 1) / (2 * γ)) := funext fun n ↦
        polytropicEnthalpy_soundSpeed hγ (div_pos hpA (by positivity)) s
      rw [heq]; simpa using hrpow.const_mul (Real.sqrt γ * Real.exp (s / (2 * γ)))
    simpa using tendsto_const_nhds.sub (hsound.const_mul (2 / (γ - 1)))
  refine tendsto_nhds_unique hlim1 (hlim2.congr fun n ↦ ?_)
  exact (polytropic_inv_impedance_integral hγ (div_pos hpA (by positivity)) hpA s).symm

/-- Explicit polytropic non-vacuum criterion $u_r - u_l < \frac{2}{\gamma - 1}(a_l + a_r)$ valid
for arbitrary gRP widths $(w_{L,w}, 0, w_{R,w})$. -/
theorem eulerGRPSolution_polytropic_iff {γ : ℝ} (hγ : 1 < γ) (wL_w wR_w : ℝ)
    {wL wR : EuclideanSpace ℝ (Fin 3)} (hwL : wL ∈ eulerDomain) (hwR : wR ∈ eulerDomain) :
    (∃! q : ℝ × ℝ × ℝ × ℝ,
      IsEulerGRPSolution (polytropicEnthalpy γ hγ) (polytropicHugoniotBranch γ hγ)
        wL_w wR_w wL wR q.1 q.2.1 q.2.2.1 q.2.2.2) ↔
      wR 1 - wL 1 < 2 / (γ - 1) * ((polytropicEnthalpy γ hγ).soundSpeed (wL 0) (wL 2) +
        (polytropicEnthalpy γ hγ).soundSpeed (wR 0) (wR 2)) := by
  have hpL : 0 < wL 0 := (mem_eulerDomain_iff _).1 hwL
  have hpR : 0 < wR 0 := (mem_eulerDomain_iff _).1 hwR
  rw [existsUnique_eulerGRPSolution_iff_not_vacuum _ _ wL_w wR_w hwL hwR
    (fun _ ↦ tendsto_compressive_simpleWave_atTop_polytropic hγ hpL (wL 2))
    (fun _ ↦ tendsto_compressive_simpleWave_atTop_polytropic hγ hpR (wR 2)),
    eulerVacuumCondition]
  obtain ⟨hiL, heL⟩ := polytropic_escape_integral hγ hpL (wL 2)
  obtain ⟨hiR, heR⟩ := polytropic_escape_integral hγ hpR (wR 2)
  rw [heL, heR]
  constructor
  · intro h; by_contra hle; exact h ⟨hiL, hiR, by linarith⟩
  · rintro hlt ⟨_, _, hge⟩; linarith

/-- Explicit concrete positive-width compressive simple-wave witness on the $\gamma = 2$ polytropic
Euler system: colliding states $w_l = (1, 1, 0)$ and $w_r = (1, -1, 0)$ with widths $w_1 = w_3 = 1$
admit a unique positive-pressure gRP solution having $p_* > \max(p_l, p_r)$ and isentropic
compressive simple waves ($s_1 = s_l$, $s_2 = s_r$) in both acoustic families. -/
theorem eulerGRPSolution_positiveWidth_compressive_witness :
    let hγ : (1 : ℝ) < 2 := by norm_num
    let H := polytropicEnthalpy 2 hγ
    let B := polytropicHugoniotBranch 2 hγ
    let wL := vec3 1 1 0
    let wR := vec3 1 (-1) 0
    (∃! q : ℝ × ℝ × ℝ × ℝ, IsEulerGRPSolution H B 1 1 wL wR q.1 q.2.1 q.2.2.1 q.2.2.2) ∧
    ∀ q : ℝ × ℝ × ℝ × ℝ, IsEulerGRPSolution H B 1 1 wL wR q.1 q.2.1 q.2.2.1 q.2.2.2 →
      max (wL 0) (wR 0) < q.1 ∧ q.2.2.1 = wL 2 ∧ q.2.2.2 = wR 2 := by
  intro hγ H B wL wR
  have hwL : wL ∈ eulerDomain := by simp [wL]
  have hwR : wR ∈ eulerDomain := by simp [wR]
  have haL : 0 < H.soundSpeed (wL 0) (wL 2) := H.soundSpeed_pos (by simp [wL]) (wL 2)
  have haR : 0 < H.soundSpeed (wR 0) (wR 2) := H.soundSpeed_pos (by simp [wR]) (wR 2)
  refine ⟨(eulerGRPSolution_polytropic_iff hγ 1 1 hwL hwR).mpr ?_, ?_⟩
  · have h1 : wR 1 - wL 1 = -2 := by simp [wL, wR]; norm_num
    rw [h1]; nlinarith
  · rintro ⟨pStar, uStar, s1, s2⟩ ⟨hpStar, hu1, hu2, hs1, hs2⟩
    have hs1' : s1 = wL 2 := by simpa using hs1
    have hs2' : s2 = wR 2 := by simpa using hs2
    refine ⟨?_, hs1', hs2'⟩
    have hmax : max (wL 0) (wR 0) = 1 := by simp [wL, wR]
    rw [hmax]
    by_contra hle
    have hp1 : pStar ≤ 1 := not_lt.mp hle
    have hphi : eulerWavePhi H B 1 1 0 pStar ≤ 0 := by
      simp only [eulerWavePhi, zero_lt_one, true_or, ↓reduceIte]
      rw [intervalIntegral.integral_symm]
      have hnn : 0 ≤ ∫ p in pStar..1, (H.acousticImpedance p 0)⁻¹ :=
        intervalIntegral.integral_nonneg hp1 fun p hp ↦
          le_of_lt (inv_pos.mpr (H.acousticImpedance_pos (lt_of_lt_of_le hpStar hp.1) 0))
      linarith
    have hu1' : uStar = 1 - eulerWavePhi H B 1 1 0 pStar := by simpa [wL] using hu1
    have hu2' : uStar = -1 + eulerWavePhi H B 1 1 0 pStar := by simpa [wR] using hu2
    linarith

/-- Under `eulerVacuumCondition`, the left and right vacuum-escape rarefactions leave a
nonnegative vacuum velocity gap $u_{\mathrm{vac},r} - u_{\mathrm{vac},l} \ge 0$. -/
theorem eulerVacuum_rarefaction_gap (H : ThermodynamicEnthalpy)
    {wL wR : EuclideanSpace ℝ (Fin 3)} (hvac : eulerVacuumCondition H wL wR) :
    0 ≤ (wR 1 - ∫ p in Ioc 0 (wR 0), (H.acousticImpedance p (wR 2))⁻¹) -
      (wL 1 + ∫ p in Ioc 0 (wL 0), (H.acousticImpedance p (wL 2))⁻¹) := by
  linarith [hvac.2.2]

end Papers.arxiv_2411_09086
