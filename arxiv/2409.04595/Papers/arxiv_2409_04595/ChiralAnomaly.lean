/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Renebeth B. Payod, Vasil A. Saroka, "On a
   solution to the Dirac equation with a triangular potential well", arXiv:2409.04595,
   https://arxiv.org/abs/2409.04595, DOI: https://doi.org/10.1063/5.0214567. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_04595.ElectricFieldModes
public import Papers.arxiv_2409_04595.ZeroEnergyEdgeModes
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Field-Independent $\kappa_y = 0$ Energy Ladder and $1+1$ Chiral Anomaly Structure

Formalization of Section III.C (lines 402–430) and Figure 1(b) of
`manuscript.tex`.
We evaluate the special functions $R$ and $V$ at the Dirac point $\kappa_y = 0$
($\mu = \lambda = 0$), derive the valley-independent second-order $\kappa_y = 0$ differential
equation and its trigonometric solution space, establish the boundary determinant
$\sin(\varepsilon L) = 0$ and the equidistant field-independent energy ladder
$\varepsilon_n = \pi n / L$ ($n \in \mathbb{Z}$) with explicit normalized spinors, and formalize
the $1+1$ chiral anomaly structure of the $n = 0$ band: the pinned zero-energy mode at
$\kappa_y = 0$, the turning-point reduction $\alpha(x) = \varepsilon + F x = 0$, asymptotic $L^2$
edge localization onto $x = \mp L/2$ ($\varepsilon = \pm F L / 2$) as $\kappa_y \to \pm \infty$ in
valleys $\mathbf{K}$ and $\mathbf{K}'$, and the exact inter-valley chiral reflection symmetry
$\Delta_{v'}(F, \kappa_y, -\varepsilon, L) = -\Delta_v(F, \kappa_y, \varepsilon, L)$.

## Main declarations

* `Papers.arxiv_2409_04595.rvR_zero_param`, `Papers.arxiv_2409_04595.rvV_zero_param`,
  `Papers.arxiv_2409_04595.rvR_zero_ky`, `Papers.arxiv_2409_04595.rvV_zero_ky`:
  closed-form trigonometric/exponential evaluation of $R$ and $V$ at $\kappa_y = 0$.
* `Papers.arxiv_2409_04595.zeroKyBSecondOrderRes`,
  `Papers.arxiv_2409_04595.SolvesValleyDirac.phiB_shifted_ode_zero_ky`,
  `Papers.arxiv_2409_04595.zeroKyTrigProfile`,
  `Papers.arxiv_2409_04595.zeroKyTrigProfile_ode`,
  `Papers.arxiv_2409_04595.zeroKyFieldSpinor`,
  `Papers.arxiv_2409_04595.solvesValleyDirac_zeroKyFieldSpinor`:
  the $\kappa_y = 0$ second-order ODE, general trigonometric profile, and global smooth spinor.
* `Papers.arxiv_2409_04595.zeroKyBoundaryDet`,
  `Papers.arxiv_2409_04595.zeroKyBoundaryDet_eq_neg_sin`,
  `Papers.arxiv_2409_04595.rvDispersionDet_zero_ky`,
  `Papers.arxiv_2409_04595.zeroKyLadderEnergy`,
  `Papers.arxiv_2409_04595.exists_nontrivial_isValleyDiracMode_zero_ky_iff_ladder`,
  `Papers.arxiv_2409_04595.zeroKyLadderSpinor`,
  `Papers.arxiv_2409_04595.isValleyDiracMode_zeroKyLadderSpinor`,
  `Papers.arxiv_2409_04595.integral_spinorNormSq_zeroKyLadderSpinor`:
  boundary determinant $\sin(\varepsilon L) = 0$, field-independent ladder
  $\varepsilon_n = \pi n / L$, and normalized ladder eigenmodes.
* `Papers.arxiv_2409_04595.isValleyDiracMode_zeroKyLadderSpinor_zero`,
  `Papers.arxiv_2409_04595.valleyDiracRes_at_turningPoint`,
  `Papers.arxiv_2409_04595.localPotential_leftWall_eq_zero_iff`,
  `Papers.arxiv_2409_04595.localPotential_rightWall_eq_zero_iff`,
  `Papers.arxiv_2409_04595.tendsto_left_edge_prob_zemPlus_K`,
  `Papers.arxiv_2409_04595.tendsto_right_edge_prob_zemPlus_K`,
  `Papers.arxiv_2409_04595.tendsto_left_edge_prob_zemPlus_KPrime`,
  `Papers.arxiv_2409_04595.tendsto_right_edge_prob_zemPlus_KPrime`,
  `Papers.arxiv_2409_04595.rvDispersionDet_flip_neg_energy`,
  `Papers.arxiv_2409_04595.exists_joint_witness_chiralAnomaly`:
  $1+1$ chiral anomaly structure, asymptotic edge localization, and valley-energy reflection.

## Source correspondence

* `manuscript.tex` (Section III.C, lines 402–430,
  and Figure 1, lines 98–101):
  - Eq. (47):
    `zeroKyBSecondOrderRes`, `SolvesValleyDirac.phiB_shifted_ode_zero_ky`.
  - Eq. (48):
    `zeroKyTrigProfile`, `zeroKyTrigProfile_ode`, `zeroKyFieldSpinor`,
    `solvesValleyDirac_zeroKyFieldSpinor`.
  - Eqs. (49)–(50) and ladder
    $\varepsilon = \pi n / L$: `zeroKyBoundaryDet`, `zeroKyBoundaryDet_eq_neg_sin`,
    `rvDispersionDet_zero_ky`, `zeroKyLadderEnergy`,
    `exists_nontrivial_isValleyDiracMode_zero_ky_iff_ladder`, `zeroKyLadderSpinor`.
  - Chiral anomaly of the $n = 0$ band (lines 428–430, Fig. 1(b)):
    `isValleyDiracMode_zeroKyLadderSpinor_zero`, `valleyDiracRes_at_turningPoint`,
    `tendsto_left_edge_prob_zemPlus_K`, `tendsto_right_edge_prob_zemPlus_K`,
    `tendsto_left_edge_prob_zemPlus_KPrime`, `tendsto_right_edge_prob_zemPlus_KPrime`,
    `rvDispersionDet_flip_neg_energy`.

## Formalization Notes

1. The edge-localization theorems in this module (`tendsto_left_edge_prob_zemPlus_K`,
   `tendsto_right_edge_prob_zemPlus_K`, `tendsto_left_edge_prob_zemPlus_KPrime`,
   `tendsto_right_edge_prob_zemPlus_KPrime`) formalize the paper's zero-field ZEM (`zemPlus`)
   turning-point heuristic. The full nonzero-field ($F \neq 0$) dispersion-root existence and
   uniqueness, convergence $\varepsilon_0(\kappa_y) \to \pm\mathrm{sign}(v)FL/2$,
   `electricModeSpinor` $L^2$ edge localization, and the counterexample
   `erratum_chiralAnomaly_band_sign_K_valley` for the sign reversal in `manuscript.tex` line 429
   are formalized in `Papers/arxiv_2409_04595/ChiralAnomalyAsymptotics.lean`.
-/

public section

open Filter Set Complex MeasureTheory
open scoped Nat Topology

namespace Papers.arxiv_2409_04595

/-! ## Closed-form evaluation of $R$ and $V$ at $\kappa_y = 0$ -/

private lemma rvCoeff_zero_param_R_succ (ν : ℂ) (m : ℕ) :
    rvCoeff 0 ν 0 1 0 (m + 1) = 0 := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    rcases m with _ | _ | m
    · simp
    · simp
    · rw [show m + 2 + 1 = m + 3 by rfl, rvCoeff_succ_add_two]
      simp [ih m (by omega)]

/-- At $\mu = 0$ and $\lambda = 0$, the first fundamental solution reduces identically to
$R(z, 0, \nu, 0) = 1$. -/
theorem rvR_zero_param (z ν : ℂ) : rvR z 0 ν 0 = 1 := by
  rw [rvR_def]
  refine (hasSum_rvSeries 0 ν 0 1 0 z).unique ?_
  convert hasSum_single (0 : ℕ) (fun b hb ↦ ?_) using 1
  · simp
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hb
    simp [rvCoeff_zero_param_R_succ]

private lemma rvCoeff_zero_param_V_parity (ν : ℂ) (m : ℕ) :
    rvCoeff 0 ν 0 0 1 (2 * m + 1) = 0 ∧
      rvCoeff 0 ν 0 0 1 (2 * m + 2) = (-ν / 2) ^ m / (((m + 1)! : ℕ) : ℂ) := by
  induction m with
  | zero => simp
  | succ m ih =>
    refine ⟨?_, ?_⟩
    · rw [show 2 * (m + 1) + 1 = 2 * m + 3 by omega, rvCoeff_succ_add_two]
      simp [ih.1]
    · rw [show 2 * (m + 1) + 2 = (2 * m + 1) + 3 by omega, rvCoeff_succ_add_two, ih.2]
      have hden : ((2 * m + 1 : ℕ) : ℂ) + 3 = 2 * (((m + 1 + 1 : ℕ) : ℂ)) := by
        push_cast; ring
      have hfac : (((m + 1 + 1)! : ℕ) : ℂ) =
          (((m + 1 + 1 : ℕ) : ℂ)) * (((m + 1)! : ℕ) : ℂ) := by
        rw [Nat.factorial_succ]; push_cast; ring
      have hm2 : (((m + 1 + 1 : ℕ) : ℂ)) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (m + 1)
      have hm1 : (((m + 1)! : ℕ) : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero (m + 1)
      simp only [zero_mul, zero_div, neg_zero, zero_sub, sub_zero]
      rw [hden, hfac, pow_succ]
      field_simp [hm2, hm1]

/-- At $\mu = 0$ and $\lambda = 0$ with $\nu \neq 0$, the second fundamental solution reduces to
$V(z, 0, \nu, 0) = \frac{2 (1 - \exp(-\nu z^2 / 2))}{\nu}$. -/
theorem rvV_zero_param (z ν : ℂ) (hν : ν ≠ 0) :
    rvV z 0 ν 0 = 2 * (1 - Complex.exp (-ν * z ^ 2 / 2)) / ν := by
  have hsum_V : HasSum (fun n : ℕ ↦ (ν / 2) * (rvCoeff 0 ν 0 0 1 n * z ^ n))
      ((ν / 2) * rvV z 0 ν 0) := by
    rw [rvV_def]; exact (hasSum_rvSeries 0 ν 0 0 1 z).mul_left (ν / 2)
  have hsum_shift : HasSum (fun m : ℕ ↦ -((-ν * z ^ 2 / 2) ^ (m + 1) / (((m + 1)! : ℕ) : ℂ)))
      ((ν / 2) * rvV z 0 ν 0) := by
    have hinj : Function.Injective (fun m : ℕ ↦ 2 * m + 2) := fun a b h ↦ by
      dsimp only at h; omega
    rw [← hinj.hasSum_iff] at hsum_V
    · refine hsum_V.congr_fun fun m ↦ ?_
      dsimp only [Function.comp_def]
      rw [(rvCoeff_zero_param_V_parity ν m).2]
      have hm1 : (((m + 1)! : ℕ) : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero (m + 1)
      rw [show 2 * m + 2 = 2 * (m + 1) by omega, pow_mul, pow_succ]
      field_simp [hm1]; ring
    · intro n hn
      have hne : ∀ m : ℕ, n ≠ 2 * m + 2 := fun m hm ↦ hn ⟨m, hm.symm⟩
      rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
      · rcases k with _ | m
        · simp
        · exact False.elim (hne m (by omega))
      · rw [(rvCoeff_zero_param_V_parity ν k).1]; simp
  have hexp : HasSum (fun k : ℕ ↦ (-ν * z ^ 2 / 2) ^ k / ((k ! : ℕ) : ℂ))
      (Complex.exp (-ν * z ^ 2 / 2)) := by
    rw [Complex.exp_eq_exp_ℂ]
    exact NormedSpace.expSeries_div_hasSum_exp (-ν * z ^ 2 / 2)
  have hexp_tail : HasSum (fun m : ℕ ↦ (-ν * z ^ 2 / 2) ^ (m + 1) / (((m + 1)! : ℕ) : ℂ))
      (Complex.exp (-ν * z ^ 2 / 2) - 1) := by
    simpa using (hasSum_nat_add_iff' 1).mpr hexp
  have heq : (ν / 2) * rvV z 0 ν 0 = 1 - Complex.exp (-ν * z ^ 2 / 2) := by
    have huniq := hsum_shift.unique hexp_tail.neg
    linear_combination huniq
  field_simp [hν]
  rw [show -(ν * z ^ 2 / 2) = -ν * z ^ 2 / 2 by ring]
  linear_combination 2 * heq

/-- Closed form of $R$ at $\kappa_y = 0$: $R(z, 0, \mathrm{sign}(v)\,\nu(F), 0) = 1$. -/
@[simp] theorem rvR_zero_ky (v : Valley) (F : ℝ) (z : ℂ) :
    rvR z 0 ((v.sign : ℂ) * rvParamNu F) 0 = 1 :=
  rvR_zero_param z _

/-- Closed form of $V$ at $\kappa_y = 0$ for $F \neq 0$:
$V(z, 0, \mathrm{sign}(v)\,\nu(F), 0) = \frac{2}{F}
\exp(-\mathrm{sign}(v) i F z^2 / 2) \sin(F z^2 / 2)$. -/
theorem rvV_zero_ky (v : Valley) {F : ℝ} (hF : F ≠ 0) (z : ℂ) :
    rvV z 0 ((v.sign : ℂ) * rvParamNu F) 0 =
      (2 / (F : ℂ)) *
        Complex.exp (-(v.sign : ℂ) * I * (F : ℂ) * z ^ 2 / 2) *
        Complex.sin ((F : ℂ) * z ^ 2 / 2) := by
  have hFc : (F : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hF
  have hsv : (v.sign : ℂ) ≠ 0 := by exact_mod_cast v.sign_ne_zero
  have hν : (v.sign : ℂ) * rvParamNu F ≠ 0 := by
    rw [rvParamNu_def]; exact mul_ne_zero hsv (mul_ne_zero (mul_ne_zero two_ne_zero I_ne_zero) hFc)
  rw [rvV_zero_param z _ hν, rvParamNu_def, Complex.sin]
  rcases v with _ | _
  · simp only [Valley.sign_K, Complex.ofReal_one, one_mul, neg_one_mul]
    have hexp1 : Complex.exp (-(2 * I * (F : ℂ)) * z ^ 2 / 2) =
        Complex.exp (-(I * (F : ℂ) * z ^ 2 / 2)) *
          Complex.exp (-((F : ℂ) * z ^ 2 / 2 * I)) := by
      rw [← Complex.exp_add]; congr 1; ring
    have hexp0 : (1 : ℂ) = Complex.exp (-(I * (F : ℂ) * z ^ 2 / 2)) *
        Complex.exp ((F : ℂ) * z ^ 2 / 2 * I) := by
      rw [← Complex.exp_add]
      have hz : -(I * (F : ℂ) * z ^ 2 / 2) + (F : ℂ) * z ^ 2 / 2 * I = 0 := by ring
      rw [hz, Complex.exp_zero]
    rw [hexp1]; conv_lhs => rw [hexp0]
    field_simp [hFc, I_ne_zero]; rw [Complex.I_sq]; ring
  · simp only [Valley.sign_KPrime, Complex.ofReal_neg, Complex.ofReal_one, neg_one_mul, neg_neg,
      one_mul]
    have hexp1 : Complex.exp (2 * I * (F : ℂ) * z ^ 2 / 2) =
        Complex.exp (I * (F : ℂ) * z ^ 2 / 2) *
          Complex.exp ((F : ℂ) * z ^ 2 / 2 * I) := by
      rw [← Complex.exp_add]; congr 1; ring
    have hexp0 : (1 : ℂ) = Complex.exp (I * (F : ℂ) * z ^ 2 / 2) *
        Complex.exp (-((F : ℂ) * z ^ 2 / 2 * I)) := by
      rw [← Complex.exp_add]
      have hz : I * (F : ℂ) * z ^ 2 / 2 + -((F : ℂ) * z ^ 2 / 2 * I) = 0 := by ring
      rw [hz, Complex.exp_zero]
    rw [hexp1]; conv_lhs => rw [hexp0]
    field_simp [hFc, I_ne_zero]; rw [Complex.I_sq]; ring

/-! ## Second-order $\kappa_y = 0$ ODE, trigonometric solutions, and energy ladder -/

/-- Residual of the $\kappa_y = 0$ shifted-coordinate second-order equation
$\partial_{\xi\xi}\phi_B - \frac{1}{\xi}\partial_\xi \phi_B + F^2 \xi^2 \phi_B = 0$. -/
noncomputable def zeroKyBSecondOrderRes (F : ℝ) (φB φB' φB'' : ℂ) (ξ : ℝ) : ℂ :=
  φB'' - (1 / (ξ : ℂ)) * φB' + (F : ℂ) ^ 2 * (ξ : ℂ) ^ 2 * φB

/-- Defining formula for `Papers.arxiv_2409_04595.zeroKyBSecondOrderRes`. -/
theorem zeroKyBSecondOrderRes_def (F : ℝ) (φB φB' φB'' : ℂ) (ξ : ℝ) :
    zeroKyBSecondOrderRes F φB φB' φB'' ξ =
      φB'' - (1 / (ξ : ℂ)) * φB' + (F : ℂ) ^ 2 * (ξ : ℂ) ^ 2 * φB := (rfl)

/-- **Valley-independent $\kappa_y = 0$ second-order ODE**: for both valleys
$v \in \{\mathbf{K}, \mathbf{K}'\}$ and $F \neq 0$, any solution of `SolvesValleyDirac v F 0 ε ψ`
satisfies `zeroKyBSecondOrderRes F (φB ξ) (deriv φB ξ) (deriv (deriv φB) ξ) ξ = 0` for $\xi \neq 0$.
-/
theorem SolvesValleyDirac.phiB_shifted_ode_zero_ky {v : Valley} {F ε : ℝ} (hF : F ≠ 0)
    {ψ : ℝ → Fin 2 → ℂ} (h : SolvesValleyDirac v F 0 ε ψ) {ξ : ℝ} (hξ : ξ ≠ 0) :
    let φB : ℝ → ℂ := fun t ↦ ψ (t - ε / F) 1
    zeroKyBSecondOrderRes F (φB ξ) (deriv φB ξ) (deriv (deriv φB) ξ) ξ = 0 := by
  have hode := h.phiB_shifted_ode hF hξ
  have hsv_sq : (v.sign : ℂ) ^ 2 = 1 := by exact_mod_cast v.sign_sq
  dsimp only [zeroKyBSecondOrderRes]
  simp only [Complex.ofReal_zero, zero_div, zero_pow (by decide : 2 ≠ 0), mul_zero,
    sub_zero] at hode
  linear_combination hode - (F : ℂ) ^ 2 * (ξ : ℂ) ^ 2 * ψ (ξ - ε / F) 1 * hsv_sq

/-- General trigonometric profile
$\phi_B(\xi) = C_1 \cos(F\xi^2/2) + C_2 \sin(F\xi^2/2)$. -/
noncomputable def zeroKyTrigProfile (F : ℝ) (C₁ C₂ : ℂ) (ξ : ℝ) : ℂ :=
  C₁ * Complex.cos ((F : ℂ) * (ξ : ℂ) ^ 2 / 2) +
    C₂ * Complex.sin ((F : ℂ) * (ξ : ℂ) ^ 2 / 2)

/-- Defining formula for `Papers.arxiv_2409_04595.zeroKyTrigProfile`. -/
theorem zeroKyTrigProfile_def (F : ℝ) (C₁ C₂ : ℂ) (ξ : ℝ) :
    zeroKyTrigProfile F C₁ C₂ ξ =
      C₁ * Complex.cos ((F : ℂ) * (ξ : ℂ) ^ 2 / 2) +
        C₂ * Complex.sin ((F : ℂ) * (ξ : ℂ) ^ 2 / 2) := (rfl)

private lemma hasDerivAt_trig_quad (F : ℝ) (ξ : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Complex.cos ((F : ℂ) * (t : ℂ) ^ 2 / 2))
        (-(F : ℂ) * (ξ : ℂ) * Complex.sin ((F : ℂ) * (ξ : ℂ) ^ 2 / 2)) ξ ∧
      HasDerivAt (fun t : ℝ ↦ Complex.sin ((F : ℂ) * (t : ℂ) ^ 2 / 2))
        ((F : ℂ) * (ξ : ℂ) * Complex.cos ((F : ℂ) * (ξ : ℂ) ^ 2 / 2)) ξ := by
  have harg : HasDerivAt (fun z : ℂ ↦ (F : ℂ) * z ^ 2 / 2) ((F : ℂ) * (ξ : ℂ)) (ξ : ℂ) :=
    (((hasDerivAt_pow 2 (ξ : ℂ)).const_mul (F : ℂ)).div_const 2).congr_deriv (by ring)
  refine ⟨?_, ?_⟩
  · simpa [mul_comm] using (harg.ccos.comp_ofReal).congr_deriv (by ring)
  · simpa [mul_comm] using (harg.csin.comp_ofReal).congr_deriv (by ring)

/-- `zeroKyTrigProfile F C₁ C₂` solves the $\kappa_y = 0$ second-order ODE
`zeroKyBSecondOrderRes` for every $\xi \neq 0$. -/
theorem zeroKyTrigProfile_ode (F : ℝ) (C₁ C₂ : ℂ) {ξ : ℝ} (hξ : ξ ≠ 0) :
    zeroKyBSecondOrderRes F (zeroKyTrigProfile F C₁ C₂ ξ)
      (deriv (zeroKyTrigProfile F C₁ C₂) ξ)
      (deriv (deriv (zeroKyTrigProfile F C₁ C₂)) ξ) ξ = 0 := by
  have hd1 : deriv (zeroKyTrigProfile F C₁ C₂) = fun t : ℝ ↦
      (F : ℂ) * (t : ℂ) * (-C₁ * Complex.sin ((F : ℂ) * (t : ℂ) ^ 2 / 2) +
        C₂ * Complex.cos ((F : ℂ) * (t : ℂ) ^ 2 / 2)) := by
    ext t; obtain ⟨hc, hs⟩ := hasDerivAt_trig_quad F t
    exact ((hc.const_mul C₁).fun_add (hs.const_mul C₂)).deriv.trans (by ring)
  have hd2_at : deriv (deriv (zeroKyTrigProfile F C₁ C₂)) ξ =
      (F : ℂ) * (-C₁ * Complex.sin ((F : ℂ) * (ξ : ℂ) ^ 2 / 2) +
        C₂ * Complex.cos ((F : ℂ) * (ξ : ℂ) ^ 2 / 2)) -
      (F : ℂ) ^ 2 * (ξ : ℂ) ^ 2 * zeroKyTrigProfile F C₁ C₂ ξ := by
    rw [hd1]
    obtain ⟨hc, hs⟩ := hasDerivAt_trig_quad F ξ
    have hlin : HasDerivAt (fun t : ℝ ↦ (F : ℂ) * (t : ℂ)) (F : ℂ) ξ := by
      simpa using ((hasDerivAt_id (ξ : ℂ)).const_mul (F : ℂ)).comp_ofReal
    have hcomb := (hs.const_mul (-C₁)).fun_add (hc.const_mul C₂)
    exact (hlin.fun_mul hcomb).deriv.trans (by rw [zeroKyTrigProfile_def]; ring)
  have hξc : (ξ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hξ
  rw [zeroKyBSecondOrderRes_def, hd2_at, hd1]
  field_simp [hξc]; ring

/-- Globally smooth two-component spinor at $\kappa_y = 0$ with shifted coordinate
$\xi(x) = \varepsilon/F + x$:
$\psi(x) = \bigl(-i(-C_1 \sin(F\xi^2/2) + C_2 \cos(F\xi^2/2)),\;
C_1 \cos(F\xi^2/2) + C_2 \sin(F\xi^2/2)\bigr)^T$,
regular even across the classical turning point $\xi(x) = 0$. -/
noncomputable def zeroKyFieldSpinor (F ε : ℝ) (C₁ C₂ : ℂ) (x : ℝ) : Fin 2 → ℂ :=
  let ξ := shiftedCoord F ε x
  ![-I * (-C₁ * Complex.sin ((F : ℂ) * (ξ : ℂ) ^ 2 / 2) +
      C₂ * Complex.cos ((F : ℂ) * (ξ : ℂ) ^ 2 / 2)),
    zeroKyTrigProfile F C₁ C₂ ξ]

/-- Defining formula for `Papers.arxiv_2409_04595.zeroKyFieldSpinor`. -/
theorem zeroKyFieldSpinor_def (F ε : ℝ) (C₁ C₂ : ℂ) (x : ℝ) :
    zeroKyFieldSpinor F ε C₁ C₂ x =
      let ξ := shiftedCoord F ε x
      ![-I * (-C₁ * Complex.sin ((F : ℂ) * (ξ : ℂ) ^ 2 / 2) +
          C₂ * Complex.cos ((F : ℂ) * (ξ : ℂ) ^ 2 / 2)),
        zeroKyTrigProfile F C₁ C₂ ξ] := (rfl)

/-- For every valley $v \in \{\mathbf{K}, \mathbf{K}'\}$ and $F \neq 0$, `zeroKyFieldSpinor`
solves `SolvesValleyDirac v F 0 ε` globally on all of $\mathbb{R}$. -/
theorem solvesValleyDirac_zeroKyFieldSpinor (v : Valley) {F : ℝ} (hF : F ≠ 0) (ε : ℝ)
    (C₁ C₂ : ℂ) : SolvesValleyDirac v F 0 ε (zeroKyFieldSpinor F ε C₁ C₂) := by
  rw [solvesValleyDirac_iff_components]; intro x
  have hξ_der : HasDerivAt (fun t : ℝ ↦ (shiftedCoord F ε t : ℂ)) 1 x := by
    rw [show shiftedCoord F ε = fun t ↦ ε / F + t from funext (shiftedCoord_def F ε)]
    simpa using ((hasDerivAt_id (x : ℂ)).const_add ((ε / F : ℝ) : ℂ)).comp_ofReal
  have harg : HasDerivAt (fun t : ℝ ↦ (F : ℂ) * (shiftedCoord F ε t : ℂ) ^ 2 / 2)
      ((F : ℂ) * (shiftedCoord F ε x : ℂ)) x := by
    have hpow : HasDerivAt (fun t : ℝ ↦ (shiftedCoord F ε t : ℂ) ^ 2)
        (2 * (shiftedCoord F ε x : ℂ) ^ (2 - 1) * 1) x := hξ_der.pow 2
    exact ((hpow.const_mul (F : ℂ)).div_const 2).congr_deriv (by ring)
  have hcos : HasDerivAt (fun t : ℝ ↦ Complex.cos ((F : ℂ) * (shiftedCoord F ε t : ℂ) ^ 2 / 2))
      (-(F : ℂ) * (shiftedCoord F ε x : ℂ) *
        Complex.sin ((F : ℂ) * (shiftedCoord F ε x : ℂ) ^ 2 / 2)) x :=
    ((Complex.hasDerivAt_cos _).comp x harg).congr_deriv (by ring)
  have hsin : HasDerivAt (fun t : ℝ ↦ Complex.sin ((F : ℂ) * (shiftedCoord F ε t : ℂ) ^ 2 / 2))
      ((F : ℂ) * (shiftedCoord F ε x : ℂ) *
        Complex.cos ((F : ℂ) * (shiftedCoord F ε x : ℂ) ^ 2 / 2)) x :=
    ((Complex.hasDerivAt_sin _).comp x harg).congr_deriv (by ring)
  have hdA : HasDerivAt (fun t ↦ zeroKyFieldSpinor F ε C₁ C₂ t 0)
      (-I * ((F : ℂ) * (shiftedCoord F ε x : ℂ) *
        (-C₁ * Complex.cos ((F : ℂ) * (shiftedCoord F ε x : ℂ) ^ 2 / 2) -
          C₂ * Complex.sin ((F : ℂ) * (shiftedCoord F ε x : ℂ) ^ 2 / 2)))) x := by
    simp only [zeroKyFieldSpinor_def, Matrix.cons_val_zero]
    exact (((hsin.const_mul (-C₁)).fun_add (hcos.const_mul C₂)).const_mul (-I)).congr_deriv
      (by ring)
  have hdB : HasDerivAt (fun t ↦ zeroKyFieldSpinor F ε C₁ C₂ t 1)
      ((F : ℂ) * (shiftedCoord F ε x : ℂ) *
        (-C₁ * Complex.sin ((F : ℂ) * (shiftedCoord F ε x : ℂ) ^ 2 / 2) +
          C₂ * Complex.cos ((F : ℂ) * (shiftedCoord F ε x : ℂ) ^ 2 / 2))) x := by
    simp only [zeroKyFieldSpinor_def, Matrix.cons_val_one, Matrix.cons_val_zero,
      zeroKyTrigProfile_def]
    exact ((hcos.const_mul C₁).fun_add (hsin.const_mul C₂)).congr_deriv (by ring)
  have hpot : ((ε + F * x : ℝ) : ℂ) = (F : ℂ) * (shiftedCoord F ε x : ℂ) := by
    rw [shiftedCoord_def]; push_cast; field_simp [Complex.ofReal_ne_zero.mpr hF]
  refine ⟨_, _, hdA, hdB, ?_, ?_⟩
  · simp only [zeroKyFieldSpinor_def, Matrix.cons_val_zero, Matrix.cons_val_one,
      zeroKyTrigProfile_def, Complex.ofReal_zero, mul_zero]
    rw [hpot]; ring
  · simp only [zeroKyFieldSpinor_def, Matrix.cons_val_zero, Matrix.cons_val_one,
      zeroKyTrigProfile_def, Complex.ofReal_zero, mul_zero]
    rw [hpot]
    calc _ = (F : ℂ) * (shiftedCoord F ε x : ℂ) *
          (-C₁ * Complex.sin ((F : ℂ) * (shiftedCoord F ε x : ℂ) ^ 2 / 2) +
            C₂ * Complex.cos ((F : ℂ) * (shiftedCoord F ε x : ℂ) ^ 2 / 2)) *
          (1 + Complex.I ^ 2) := by ring
      _ = 0 := by rw [Complex.I_sq]; ring

/-- Homogeneous boundary determinant at $\kappa_y = 0$:
$\cos(F\xi_1^2/2)\sin(F\xi_2^2/2) - \sin(F\xi_1^2/2)\cos(F\xi_2^2/2)$. -/
noncomputable def zeroKyBoundaryDet (F ε L : ℝ) : ℂ :=
  Complex.cos ((F : ℂ) * (xiUpper F ε L : ℂ) ^ 2 / 2) *
      Complex.sin ((F : ℂ) * (xiLower F ε L : ℂ) ^ 2 / 2) -
    Complex.sin ((F : ℂ) * (xiUpper F ε L : ℂ) ^ 2 / 2) *
      Complex.cos ((F : ℂ) * (xiLower F ε L : ℂ) ^ 2 / 2)

/-- Defining formula for `Papers.arxiv_2409_04595.zeroKyBoundaryDet`. -/
theorem zeroKyBoundaryDet_def (F ε L : ℝ) :
    zeroKyBoundaryDet F ε L =
      Complex.cos ((F : ℂ) * (xiUpper F ε L : ℂ) ^ 2 / 2) *
          Complex.sin ((F : ℂ) * (xiLower F ε L : ℂ) ^ 2 / 2) -
        Complex.sin ((F : ℂ) * (xiUpper F ε L : ℂ) ^ 2 / 2) *
          Complex.cos ((F : ℂ) * (xiLower F ε L : ℂ) ^ 2 / 2) := (rfl)

/-- Trigonometric difference identity:
`zeroKyBoundaryDet F ε L = sin(F (ξ₂² - ξ₁²) / 2)`. -/
theorem zeroKyBoundaryDet_eq_sin_diff (F ε L : ℝ) :
    zeroKyBoundaryDet F ε L =
      Complex.sin ((F : ℂ) * ((xiLower F ε L : ℂ) ^ 2 - (xiUpper F ε L : ℂ) ^ 2) / 2) := by
  rw [zeroKyBoundaryDet_def,
    show (F : ℂ) * ((xiLower F ε L : ℂ) ^ 2 - (xiUpper F ε L : ℂ) ^ 2) / 2 =
      (F : ℂ) * (xiLower F ε L : ℂ) ^ 2 / 2 - (F : ℂ) * (xiUpper F ε L : ℂ) ^ 2 / 2 by ring,
    Complex.sin_sub]
  ring

/-- **Dispersion determinant simplification at $\kappa_y = 0$**: for $F \neq 0$,
`zeroKyBoundaryDet F ε L = -sin(ε L)`. -/
theorem zeroKyBoundaryDet_eq_neg_sin {F : ℝ} (hF : F ≠ 0) (ε L : ℝ) :
    zeroKyBoundaryDet F ε L = -Complex.sin ((ε : ℂ) * (L : ℂ)) := by
  have hFc : (F : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hF
  rw [zeroKyBoundaryDet_eq_sin_diff, xiUpper_def, xiLower_def]
  push_cast
  rw [show (F : ℂ) * (((ε : ℂ) / (F : ℂ) - (L : ℂ) / 2) ^ 2 -
      ((ε : ℂ) / (F : ℂ) + (L : ℂ) / 2) ^ 2) / 2 = -((ε : ℂ) * (L : ℂ)) by
    field_simp [hFc]; ring, Complex.sin_neg]

private lemma cexp_mul_csin_half (s w : ℂ) (hs : s = 1 ∨ s = -1) :
    Complex.exp (-s * I * w / 2) * Complex.sin (w / 2) =
      s * (1 - Complex.exp (-s * I * w)) / (2 * I) := by
  rw [Complex.sin]
  rcases hs with rfl | rfl
  · have h1 : Complex.exp (-1 * I * w / 2) * Complex.exp (w / 2 * I) = 1 := by
      rw [← Complex.exp_add]; have : -1 * I * w / 2 + w / 2 * I = 0 := by ring
      rw [this, Complex.exp_zero]
    have h2 : Complex.exp (-1 * I * w / 2) * Complex.exp (-(w / 2 * I)) =
        Complex.exp (-1 * I * w) := by
      rw [← Complex.exp_add]; congr 1; ring
    calc _ = (Complex.exp (-1 * I * w / 2) * Complex.exp (w / 2 * I) -
            Complex.exp (-1 * I * w / 2) * Complex.exp (-(w / 2 * I))) / (2 * I) := by
          field_simp [I_ne_zero]; rw [Complex.I_sq]; ring
      _ = (1 - Complex.exp (-1 * I * w)) / (2 * I) := by rw [h1, h2]
      _ = _ := by congr 1; ring
  · have h1 : Complex.exp (-(-1) * I * w / 2) * Complex.exp (w / 2 * I) =
        Complex.exp (-(-1) * I * w) := by
      rw [← Complex.exp_add]; congr 1; ring
    have h2 : Complex.exp (-(-1) * I * w / 2) * Complex.exp (-(w / 2 * I)) = 1 := by
      rw [← Complex.exp_add]; have : -(-1) * I * w / 2 + -(w / 2 * I) = 0 := by ring
      rw [this, Complex.exp_zero]
    calc _ = (Complex.exp (-(-1) * I * w / 2) * Complex.exp (w / 2 * I) -
            Complex.exp (-(-1) * I * w / 2) * Complex.exp (-(w / 2 * I))) / (2 * I) := by
          field_simp [I_ne_zero]; rw [Complex.I_sq]; ring
      _ = (Complex.exp (-(-1) * I * w) - 1) / (2 * I) := by rw [h1, h2]
      _ = _ := by congr 1; ring

/-- **Exact factorization of the full electric-field dispersion determinant at $\kappa_y = 0$**:
for $F \neq 0$,
$\Delta_v(F, 0, \varepsilon, L) = -\frac{2}{F}
\exp(-\mathrm{sign}(v) i F (\xi_1^2 + \xi_2^2)/2)\sin(\varepsilon L)$. -/
theorem rvDispersionDet_zero_ky (v : Valley) {F : ℝ} (hF : F ≠ 0) (ε L : ℝ) :
    rvDispersionDet v F 0 ε L =
      -(2 / (F : ℂ)) *
        Complex.exp (-(v.sign : ℂ) * I * (F : ℂ) *
          ((xiUpper F ε L : ℂ) ^ 2 + (xiLower F ε L : ℂ) ^ 2) / 2) *
        Complex.sin ((ε : ℂ) * (L : ℂ)) := by
  have hFc : (F : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hF
  have hs : (v.sign : ℂ) = 1 ∨ (v.sign : ℂ) = -1 := by
    rcases v with _ | _ <;> simp
  have hsv_sq : (v.sign : ℂ) ^ 2 = 1 := by exact_mod_cast v.sign_sq
  rw [rvDispersionDet_def]
  simp only [rvParamMu_def, rvParamLambda_def, Complex.ofReal_zero, mul_zero, zero_mul,
    rvR_zero_ky, one_mul, rvV_zero_ky v hF]
  have hrew2 : Complex.exp (-(v.sign : ℂ) * I * (F : ℂ) * (xiLower F ε L : ℂ) ^ 2 / 2) *
      Complex.sin ((F : ℂ) * (xiLower F ε L : ℂ) ^ 2 / 2) =
      (v.sign : ℂ) * (1 - Complex.exp (-(v.sign : ℂ) * I * ((F : ℂ) * (xiLower F ε L : ℂ) ^ 2))) /
        (2 * I) := by
    have h := cexp_mul_csin_half (v.sign : ℂ) ((F : ℂ) * (xiLower F ε L : ℂ) ^ 2) hs
    convert h using 3; ring
  have hrew1 : Complex.exp (-(v.sign : ℂ) * I * (F : ℂ) * (xiUpper F ε L : ℂ) ^ 2 / 2) *
      Complex.sin ((F : ℂ) * (xiUpper F ε L : ℂ) ^ 2 / 2) =
      (v.sign : ℂ) * (1 - Complex.exp (-(v.sign : ℂ) * I * ((F : ℂ) * (xiUpper F ε L : ℂ) ^ 2))) /
        (2 * I) := by
    have h := cexp_mul_csin_half (v.sign : ℂ) ((F : ℂ) * (xiUpper F ε L : ℂ) ^ 2) hs
    convert h using 3; ring
  have hfac1 : Complex.exp (-(v.sign : ℂ) * I * ((F : ℂ) * (xiUpper F ε L : ℂ) ^ 2)) =
      Complex.exp (-(v.sign : ℂ) * I * (F : ℂ) *
          ((xiUpper F ε L : ℂ) ^ 2 + (xiLower F ε L : ℂ) ^ 2) / 2) *
        Complex.exp (-(v.sign : ℂ) * ((ε : ℂ) * (L : ℂ)) * I) := by
    rw [← Complex.exp_add]; congr 1
    rw [xiUpper_def, xiLower_def]; push_cast; field_simp [hFc]; ring
  have hfac2 : Complex.exp (-(v.sign : ℂ) * I * ((F : ℂ) * (xiLower F ε L : ℂ) ^ 2)) =
      Complex.exp (-(v.sign : ℂ) * I * (F : ℂ) *
          ((xiUpper F ε L : ℂ) ^ 2 + (xiLower F ε L : ℂ) ^ 2) / 2) *
        Complex.exp ((v.sign : ℂ) * ((ε : ℂ) * (L : ℂ)) * I) := by
    rw [← Complex.exp_add]; congr 1
    rw [xiUpper_def, xiLower_def]; push_cast; field_simp [hFc]; ring
  have hsin_v : Complex.sin ((v.sign : ℂ) * ((ε : ℂ) * (L : ℂ))) =
      (v.sign : ℂ) * Complex.sin ((ε : ℂ) * (L : ℂ)) := by
    rcases hs with h | h <;> rw [h] <;> simp
  have hexp_sin : (Complex.exp ((v.sign : ℂ) * ((ε : ℂ) * (L : ℂ)) * I) -
      Complex.exp (-(v.sign : ℂ) * ((ε : ℂ) * (L : ℂ)) * I)) / (2 * I) =
      Complex.sin ((v.sign : ℂ) * ((ε : ℂ) * (L : ℂ))) := by
    rw [Complex.sin]; field_simp [I_ne_zero]; rw [Complex.I_sq]; ring
  calc _ = (2 / (F : ℂ)) *
        (Complex.exp (-(v.sign : ℂ) * I * (F : ℂ) * (xiLower F ε L : ℂ) ^ 2 / 2) *
            Complex.sin ((F : ℂ) * (xiLower F ε L : ℂ) ^ 2 / 2) -
          Complex.exp (-(v.sign : ℂ) * I * (F : ℂ) * (xiUpper F ε L : ℂ) ^ 2 / 2) *
            Complex.sin ((F : ℂ) * (xiUpper F ε L : ℂ) ^ 2 / 2)) := by ring
    _ = -(2 / (F : ℂ)) * (v.sign : ℂ) *
        ((Complex.exp (-(v.sign : ℂ) * I * ((F : ℂ) * (xiLower F ε L : ℂ) ^ 2)) -
          Complex.exp (-(v.sign : ℂ) * I * ((F : ℂ) * (xiUpper F ε L : ℂ) ^ 2))) / (2 * I)) := by
        rw [hrew2, hrew1]; ring
    _ = -(2 / (F : ℂ)) *
        Complex.exp (-(v.sign : ℂ) * I * (F : ℂ) *
          ((xiUpper F ε L : ℂ) ^ 2 + (xiLower F ε L : ℂ) ^ 2) / 2) *
        ((v.sign : ℂ) * ((Complex.exp ((v.sign : ℂ) * ((ε : ℂ) * (L : ℂ)) * I) -
          Complex.exp (-(v.sign : ℂ) * ((ε : ℂ) * (L : ℂ)) * I)) / (2 * I))) := by
        rw [hfac1, hfac2]; ring
    _ = -(2 / (F : ℂ)) *
        Complex.exp (-(v.sign : ℂ) * I * (F : ℂ) *
          ((xiUpper F ε L : ℂ) ^ 2 + (xiLower F ε L : ℂ) ^ 2) / 2) *
        ((v.sign : ℂ) ^ 2 * Complex.sin ((ε : ℂ) * (L : ℂ))) := by
        rw [hexp_sin, hsin_v]; ring
    _ = _ := by rw [hsv_sq, one_mul]

/-- **Erratum 4 counterexample** (`manuscript.tex`, Eq. (30)): multiplying `rvDispersionDet
.KPrime` by the
fixed-$+$ regularizing phase $\exp(i F (\xi_1^2 + \xi_2^2)/2)$ (rather than the valley-dependent
phase $\exp(\mathrm{sign}(v) i F (\xi_1^2 + \xi_2^2)/2)$) fails to make the product purely real at
$v = \mathbf{K}'$, $F = 1 \neq 0$, $\kappa_y = 0$, $\varepsilon = 1 / 2$, and $L = 1 > 0$. -/
theorem erratum_dispersion_fixed_plus_phase_KPrime :
    (Complex.exp (I * (1 : ℂ) *
        ((xiUpper 1 (1 / 2) 1 : ℂ) ^ 2 + (xiLower 1 (1 / 2) 1 : ℂ) ^ 2) / 2) *
      rvDispersionDet .KPrime 1 0 (1 / 2) 1).im ≠ 0 := by
  rw [rvDispersionDet_zero_ky .KPrime one_ne_zero (1 / 2) 1]
  have hxi : ((xiUpper 1 (1 / 2) 1 : ℂ) ^ 2 + (xiLower 1 (1 / 2) 1 : ℂ) ^ 2) = 1 := by
    rw [xiUpper_def, xiLower_def]; push_cast; ring
  have hsin_half : Complex.sin ((1 : ℂ) / 2 * 1) = (Real.sin (1 / 2) : ℂ) := by
    rw [mul_one, ← Complex.ofReal_one, ← Complex.ofReal_ofNat, ← Complex.ofReal_div,
      Complex.ofReal_sin]
  rw [hxi, Valley.sign_KPrime]
  push_cast
  have hprod :
      Complex.exp (I * 1 * 1 / 2) *
        (-(2 / 1) * Complex.exp (-(-1) * I * 1 * 1 / 2) * Complex.sin (1 / 2 * 1)) =
      (-2 : ℂ) * (Real.sin (1 / 2) : ℂ) * Complex.exp ((1 : ℝ) * I) := by
    rw [hsin_half]
    calc Complex.exp (I * 1 * 1 / 2) *
          (-(2 / 1) * Complex.exp (-(-1) * I * 1 * 1 / 2) * (Real.sin (1 / 2) : ℂ))
        = (-2 : ℂ) * (Real.sin (1 / 2) : ℂ) *
            (Complex.exp (I * 1 * 1 / 2) * Complex.exp (-(-1) * I * 1 * 1 / 2)) := by ring
      _ = (-2 : ℂ) * (Real.sin (1 / 2) : ℂ) * Complex.exp ((1 : ℝ) * I) := by
          rw [← Complex.exp_add]; congr 2; push_cast; ring
  rw [hprod, Complex.exp_ofReal_mul_I]
  simp only [Complex.mul_im, Complex.mul_re, Complex.neg_re, Complex.neg_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.add_re, Complex.add_im, Complex.re_ofNat, Complex.im_ofNat,
    Complex.I_re, Complex.I_im, mul_one, mul_zero, zero_mul, sub_zero, zero_add, add_zero, neg_zero]
  have hpi : 2 ≤ Real.pi := Real.two_le_pi
  have hs_half : 0 < Real.sin (1 / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by norm_num) (by linarith)
  have hs_one : 0 < Real.sin 1 :=
    Real.sin_pos_of_pos_of_lt_pi zero_lt_one (by linarith)
  exact mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr two_ne_zero) hs_half.ne') hs_one.ne'

/-- At $\kappa_y = 0$ and $F \neq 0$, `rvDispersionDet v F 0 ε L = 0` holds if and only if
$\sin(\varepsilon L) = 0$. -/
theorem rvDispersionDet_zero_ky_eq_zero_iff (v : Valley) {F : ℝ} (hF : F ≠ 0) (ε L : ℝ) :
    rvDispersionDet v F 0 ε L = 0 ↔ Real.sin (ε * L) = 0 := by
  rw [rvDispersionDet_zero_ky v hF ε L]
  have h2F : (2 / (F : ℂ)) ≠ 0 := div_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr hF)
  simp only [mul_eq_zero, neg_eq_zero, h2F, Complex.exp_ne_zero, false_or]
  rw [show ((ε : ℂ) * (L : ℂ)) = ((ε * L : ℝ) : ℂ) by push_cast; rfl, ← Complex.ofReal_sin,
    Complex.ofReal_eq_zero]

/-- Field-independent equidistant energy ladder $\varepsilon_n = \pi n / L$ ($n \in \mathbb{Z}$)
at $\kappa_y = 0$. -/
noncomputable def zeroKyLadderEnergy (L : ℝ) (n : ℤ) : ℝ := Real.pi * (n : ℝ) / L

/-- Defining formula for `Papers.arxiv_2409_04595.zeroKyLadderEnergy`. -/
theorem zeroKyLadderEnergy_def (L : ℝ) (n : ℤ) :
    zeroKyLadderEnergy L n = Real.pi * (n : ℝ) / L := (rfl)

@[simp] theorem zeroKyLadderEnergy_zero (L : ℝ) : zeroKyLadderEnergy L 0 = 0 := by
  simp [zeroKyLadderEnergy_def]

/-- Characterization of $\sin(\varepsilon L) = 0$ for $L > 0$: $\varepsilon = \pi n / L$ for some
$n \in \mathbb{Z}$. -/
theorem sin_mul_eq_zero_iff_exists_zeroKyLadderEnergy {ε L : ℝ} (hL : 0 < L) :
    Real.sin (ε * L) = 0 ↔ ∃ n : ℤ, ε = zeroKyLadderEnergy L n := by
  rw [Real.sin_eq_zero_iff]
  constructor
  · rintro ⟨n, hn⟩
    refine ⟨n, ?_⟩
    rw [zeroKyLadderEnergy_def, eq_div_iff hL.ne']
    linarith [mul_comm (n : ℝ) Real.pi]
  · rintro ⟨n, rfl⟩
    refine ⟨n, ?_⟩
    rw [zeroKyLadderEnergy_def, div_mul_cancel₀ _ hL.ne']
    ring

/-- **Field-independent $\kappa_y = 0$ spectral ladder theorem**: for every valley $v$, every
nonzero electric field $F \neq 0$, and every stripe width $L > 0$, there exists a nontrivial
confined valley Dirac mode at $\kappa_y = 0$ if and only if $\varepsilon = \pi n / L$ for some
$n \in \mathbb{Z}$, independent of $F$. -/
theorem exists_nontrivial_isValleyDiracMode_zero_ky_iff_ladder (v : Valley) {F : ℝ} (hF : F ≠ 0)
    (ε : ℝ) {L : ℝ} (hL : 0 < L) :
    (∃ ψ : ℝ → Fin 2 → ℂ, IsValleyDiracMode v F 0 ε L ψ ∧ ψ ≠ 0) ↔
      ∃ n : ℤ, ε = zeroKyLadderEnergy L n := by
  rw [exists_nontrivial_isValleyDiracMode_iff_rvDispersionDet v hF 0 ε L,
    rvDispersionDet_zero_ky_eq_zero_iff v hF ε L,
    sin_mul_eq_zero_iff_exists_zeroKyLadderEnergy hL]

/-- Normalized $\kappa_y = 0$ ladder eigenmode spinor at energy $\varepsilon_n = \pi n / L$. -/
noncomputable def zeroKyLadderSpinor (F L : ℝ) (n : ℤ) (x : ℝ) : Fin 2 → ℂ :=
  let θ₁ : ℂ := (F : ℂ) * (xiUpper F (zeroKyLadderEnergy L n) L : ℂ) ^ 2 / 2
  ((1 / Real.sqrt L : ℝ) : ℂ) •
    zeroKyFieldSpinor F (zeroKyLadderEnergy L n) (-Complex.sin θ₁) (Complex.cos θ₁) x

/-- Defining formula for `Papers.arxiv_2409_04595.zeroKyLadderSpinor`. -/
theorem zeroKyLadderSpinor_def (F L : ℝ) (n : ℤ) (x : ℝ) :
    zeroKyLadderSpinor F L n x =
      let θ₁ : ℂ := (F : ℂ) * (xiUpper F (zeroKyLadderEnergy L n) L : ℂ) ^ 2 / 2
      ((1 / Real.sqrt L : ℝ) : ℂ) •
        zeroKyFieldSpinor F (zeroKyLadderEnergy L n) (-Complex.sin θ₁) (Complex.cos θ₁) x := (rfl)

/-- For every valley $v$, nonzero field $F \neq 0$, stripe width $L > 0$, and integer $n \in
\mathbb{Z}$, `zeroKyLadderSpinor F L n` is a confined valley Dirac mode (`IsValleyDiracMode`) at
$\kappa_y = 0$ and $\varepsilon_n = \pi n / L$. -/
theorem isValleyDiracMode_zeroKyLadderSpinor (v : Valley) {F : ℝ} (hF : F ≠ 0) {L : ℝ} (hL : 0 < L)
    (n : ℤ) : IsValleyDiracMode v F 0 (zeroKyLadderEnergy L n) L (zeroKyLadderSpinor F L n) := by
  rw [isValleyDiracMode_iff]
  refine ⟨?_, ?_⟩
  · rw [show zeroKyLadderSpinor F L n = fun x ↦
        ((1 / Real.sqrt L : ℝ) : ℂ) • zeroKyFieldSpinor F (zeroKyLadderEnergy L n)
          (-Complex.sin ((F : ℂ) * (xiUpper F (zeroKyLadderEnergy L n) L : ℂ) ^ 2 / 2))
          (Complex.cos ((F : ℂ) * (xiUpper F (zeroKyLadderEnergy L n) L : ℂ) ^ 2 / 2)) x
      from funext (zeroKyLadderSpinor_def F L n)]
    exact (solvesValleyDirac_zeroKyFieldSpinor v hF _ _ _).smul _
  · rw [satisfiesHardWallBC_iff]
    simp only [zeroKyLadderSpinor_def, zeroKyFieldSpinor_def, Pi.smul_apply, Matrix.cons_val_one,
      Matrix.cons_val_zero, smul_eq_mul, zeroKyTrigProfile_def]
    refine ⟨?_, ?_⟩
    · rw [shiftedCoord_lower]
      have hdet : -Complex.sin ((F : ℂ) * (xiUpper F (zeroKyLadderEnergy L n) L : ℂ) ^ 2 / 2) *
          Complex.cos ((F : ℂ) * (xiLower F (zeroKyLadderEnergy L n) L : ℂ) ^ 2 / 2) +
          Complex.cos ((F : ℂ) * (xiUpper F (zeroKyLadderEnergy L n) L : ℂ) ^ 2 / 2) *
            Complex.sin ((F : ℂ) * (xiLower F (zeroKyLadderEnergy L n) L : ℂ) ^ 2 / 2) =
          zeroKyBoundaryDet F (zeroKyLadderEnergy L n) L := by
        rw [zeroKyBoundaryDet_def]; ring
      rw [hdet, zeroKyBoundaryDet_eq_neg_sin hF, zeroKyLadderEnergy_def]
      rw [show ((Real.pi * (n : ℝ) / L : ℝ) : ℂ) * (L : ℂ) =
          (((n : ℝ) * Real.pi : ℝ) : ℂ) by
        push_cast; field_simp [Complex.ofReal_ne_zero.mpr hL.ne'],
        ← Complex.ofReal_sin, Real.sin_int_mul_pi]
      simp
    · rw [shiftedCoord_upper]; ring

private lemma normSq_zeroKyFieldSpinor_trig (F ε x : ℝ) (θ₁ : ℝ) :
    spinorNormSq (zeroKyFieldSpinor F ε (-Complex.sin (θ₁ : ℂ)) (Complex.cos (θ₁ : ℂ))) x = 1 := by
  let θ : ℝ := F * shiftedCoord F ε x ^ 2 / 2
  have hθ : (F : ℂ) * (shiftedCoord F ε x : ℂ) ^ 2 / 2 = (θ : ℂ) := by
    dsimp only [θ]; push_cast; rfl
  rw [spinorNormSq_def, zeroKyFieldSpinor_def]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, zeroKyTrigProfile_def, hθ,
    ← Complex.ofReal_sin, ← Complex.ofReal_cos]
  have h0 : (-I * (- -↑(Real.sin θ₁) * ↑(Real.sin θ) + ↑(Real.cos θ₁) * ↑(Real.cos θ))) =
      ((-Real.cos (θ - θ₁) : ℝ) : ℂ) * I := by
    rw [Real.cos_sub]; push_cast; ring
  have h1 : (-↑(Real.sin θ₁) * ↑(Real.cos θ) + ↑(Real.cos θ₁) * ↑(Real.sin θ)) =
      ((Real.sin (θ - θ₁) : ℝ) : ℂ) := by
    rw [Real.sin_sub]; push_cast; ring
  rw [h0, h1, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real,
    Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs, neg_sq, Real.cos_sq_add_sin_sq]

/-- **Unit $L^2([-L/2, L/2])$ normalization of `zeroKyLadderSpinor`**: for $L > 0$,
$\int_{-L/2}^{L/2} \|\psi_n(x)\|^2 \, dx = 1$. -/
theorem integral_spinorNormSq_zeroKyLadderSpinor (F : ℝ) {L : ℝ} (hL : 0 < L) (n : ℤ) :
    ∫ x in (-L / 2)..(L / 2), spinorNormSq (zeroKyLadderSpinor F L n) x = 1 := by
  let θ₁ : ℝ := F * xiUpper F (zeroKyLadderEnergy L n) L ^ 2 / 2
  have hθ₁ : (F : ℂ) * (xiUpper F (zeroKyLadderEnergy L n) L : ℂ) ^ 2 / 2 = (θ₁ : ℂ) := by
    dsimp only [θ₁]; push_cast; rfl
  have hconst : ∀ x : ℝ, spinorNormSq (zeroKyLadderSpinor F L n) x = 1 / L := fun x ↦ by
    rw [show zeroKyLadderSpinor F L n = fun t ↦ ((1 / Real.sqrt L : ℝ) : ℂ) •
        zeroKyFieldSpinor F (zeroKyLadderEnergy L n)
          (-Complex.sin (θ₁ : ℂ)) (Complex.cos (θ₁ : ℂ)) t from
      funext fun t ↦ by rw [zeroKyLadderSpinor_def, hθ₁]]
    rw [spinorNormSq_smul, normSq_zeroKyFieldSpinor_trig, Complex.norm_real, Real.norm_eq_abs,
      sq_abs, one_div, inv_pow, Real.sq_sqrt hL.le, mul_one, one_div]
  simp_rw [hconst]
  rw [intervalIntegral.integral_const, smul_eq_mul]
  field_simp [hL.ne']; ring

/-! ## $1+1$ Chiral anomaly structure of the $n = 0$ band -/

/-- **Field-independent pinned zero-energy mode**: at $\kappa_y = 0$ and $n = 0$,
$\varepsilon_0 = 0$ is a unit-normalized confined mode for every $F \neq 0$ and $L > 0$ in both
valleys $\mathbf{K}$ and $\mathbf{K}'$. -/
theorem isValleyDiracMode_zeroKyLadderSpinor_zero (v : Valley) {F : ℝ} (hF : F ≠ 0) {L : ℝ}
    (hL : 0 < L) :
    IsValleyDiracMode v F 0 0 L (zeroKyLadderSpinor F L 0) ∧
      ∫ x in (-L / 2)..(L / 2), spinorNormSq (zeroKyLadderSpinor F L 0) x = 1 := by
  have hmode := isValleyDiracMode_zeroKyLadderSpinor v hF hL 0
  rw [zeroKyLadderEnergy_zero] at hmode
  exact ⟨hmode, integral_spinorNormSq_zeroKyLadderSpinor F hL 0⟩

/-- **Turning-point reduction**: whenever $\alpha(x_0) = \varepsilon + F x_0 = 0$, the
electric-field valley Dirac residual at $x_0$ coincides identically with the zero-field
zero-energy residual. -/
theorem valleyDiracRes_at_turningPoint (v : Valley) (F κ_y ε : ℝ) (ψ ψ' : Fin 2 → ℂ) {x₀ : ℝ}
    (hα : localPotential F ε x₀ = 0) :
    valleyDiracRes v F κ_y ε ψ ψ' x₀ = valleyDiracRes v 0 κ_y 0 ψ ψ' x₀ := by
  rw [localPotential_def] at hα
  rw [valleyDiracRes_def, valleyDiracRes_def]
  simp [show F * x₀ + ε = 0 by linarith]

/-- Classical turning-point energy at the left boundary $x = -L/2$:
$\alpha(-L/2) = 0 \iff \varepsilon = F L / 2$. -/
theorem localPotential_leftWall_eq_zero_iff (F ε L : ℝ) :
    localPotential F ε (-L / 2) = 0 ↔ ε = F * L / 2 := by
  rw [localPotential_def]; constructor <;> intro h <;> linarith

/-- Classical turning-point energy at the right boundary $x = +L/2$:
$\alpha(+L/2) = 0 \iff \varepsilon = -F L / 2$. -/
theorem localPotential_rightWall_eq_zero_iff (F ε L : ℝ) :
    localPotential F ε (L / 2) = 0 ↔ ε = -(F * L / 2) := by
  rw [localPotential_def]; constructor <;> intro h <;> linarith

private lemma spinorNormSq_zemPlus_formula (v : Valley) (κ_y L x : ℝ) :
    spinorNormSq (zemPlus v κ_y L) x =
      (zemNormFactor κ_y L) ^ 2 * Real.exp (-2 * (v.sign * κ_y) * x) := by
  rw [spinorNormSq_def, zemPlus_def]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero, norm_zero, ne_eq,
    OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero, norm_mul, Complex.norm_real,
    Real.norm_eq_abs, Complex.norm_exp, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    sub_zero]
  rw [mul_pow, sq_abs, ← Real.exp_nat_mul]
  congr 2; simp; ring

private lemma integral_exp_neg_two_mul (a u w : ℝ) (ha : a ≠ 0) :
    ∫ x in u..w, Real.exp (-2 * a * x) =
      (Real.exp (-2 * a * u) - Real.exp (-2 * a * w)) / (2 * a) := by
  have hderiv : ∀ x ∈ Set.uIcc u w,
      HasDerivAt (fun t : ℝ ↦ -Real.exp (-2 * a * t) / (2 * a)) (Real.exp (-2 * a * x)) x := by
    intro x _
    have hlin : HasDerivAt (fun t : ℝ ↦ -2 * a * t) (-2 * a) x := by
      simpa using (hasDerivAt_id x).const_mul (-2 * a)
    refine ((hlin.exp.neg).div_const (2 * a)).congr_deriv ?_
    field_simp [ha]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).intervalIntegrable u w)]
  field_simp [ha]; ring

private lemma sinh_mul_ne_zero {κ_y L : ℝ} (hκ : κ_y ≠ 0) (hL : 0 < L) :
    Real.sinh (κ_y * L) ≠ 0 := by
  intro h
  rw [Real.sinh_eq, div_eq_zero_iff, sub_eq_zero] at h
  rcases h with h | h
  · rcases lt_trichotomy (κ_y * L) 0 with hlt | heq | hgt
    · exact (Real.exp_lt_exp.mpr (by linarith)).ne h
    · exact mul_ne_zero hκ hL.ne' heq
    · exact (Real.exp_lt_exp.mpr (by linarith)).ne' h
  · norm_num at h

/-- Exact $L^2$ weight of `zemPlus v κ_y L` in the left edge strip $[-L/2, -L/2 + \delta]$. -/
theorem integral_spinorNormSq_zemPlus_left (v : Valley) {κ_y L : ℝ} (hκ : κ_y ≠ 0) (hL : 0 < L)
    (δ : ℝ) :
    ∫ x in (-L / 2)..(-L / 2 + δ), spinorNormSq (zemPlus v κ_y L) x =
      (Real.exp (v.sign * κ_y * L) - Real.exp (v.sign * κ_y * (L - 2 * δ))) /
        (2 * Real.sinh (v.sign * κ_y * L)) := by
  have hsv : v.sign ≠ 0 := v.sign_ne_zero
  have ha : v.sign * κ_y ≠ 0 := mul_ne_zero hsv hκ
  have hsinh : Real.sinh (κ_y * L) ≠ 0 := sinh_mul_ne_zero hκ hL
  simp_rw [spinorNormSq_zemPlus_formula]
  rw [intervalIntegral.integral_const_mul, integral_exp_neg_two_mul _ _ _ ha,
    zemNormFactor_sq hκ hL]
  have hsinh_eq : Real.sinh (v.sign * κ_y * L) = v.sign * Real.sinh (κ_y * L) := by
    rcases v with _ | _ <;> simp
  have harg1 : -2 * (v.sign * κ_y) * (-L / 2) = v.sign * κ_y * L := by ring
  have harg2 : -2 * (v.sign * κ_y) * (-L / 2 + δ) = v.sign * κ_y * (L - 2 * δ) := by ring
  rw [harg1, harg2, hsinh_eq]
  field_simp [hsv, hκ, hsinh]

/-- Exact $L^2$ weight of `zemPlus v κ_y L` in the right edge strip $[L/2 - \delta, L/2]$. -/
theorem integral_spinorNormSq_zemPlus_right (v : Valley) {κ_y L : ℝ} (hκ : κ_y ≠ 0) (hL : 0 < L)
    (δ : ℝ) :
    ∫ x in (L / 2 - δ)..(L / 2), spinorNormSq (zemPlus v κ_y L) x =
      (Real.exp (-v.sign * κ_y * (L - 2 * δ)) - Real.exp (-v.sign * κ_y * L)) /
        (2 * Real.sinh (v.sign * κ_y * L)) := by
  have hsv : v.sign ≠ 0 := v.sign_ne_zero
  have ha : v.sign * κ_y ≠ 0 := mul_ne_zero hsv hκ
  have hsinh : Real.sinh (κ_y * L) ≠ 0 := sinh_mul_ne_zero hκ hL
  simp_rw [spinorNormSq_zemPlus_formula]
  rw [intervalIntegral.integral_const_mul, integral_exp_neg_two_mul _ _ _ ha,
    zemNormFactor_sq hκ hL]
  have hsinh_eq : Real.sinh (v.sign * κ_y * L) = v.sign * Real.sinh (κ_y * L) := by
    rcases v with _ | _ <;> simp
  have harg1 : -2 * (v.sign * κ_y) * (L / 2 - δ) = -v.sign * κ_y * (L - 2 * δ) := by ring
  have harg2 : -2 * (v.sign * κ_y) * (L / 2) = -v.sign * κ_y * L := by ring
  rw [harg1, harg2, hsinh_eq]
  field_simp [hsv, hκ, hsinh]

private lemma tendsto_prob_ratio_atTop {L δ : ℝ} (hL : 0 < L) (hδ : 0 < δ) :
    Tendsto (fun t : ℝ ↦
        (Real.exp (t * L) - Real.exp (t * (L - 2 * δ))) / (2 * Real.sinh (t * L)))
      atTop (nhds 1) := by
  have hrew : ∀ᶠ t : ℝ in atTop,
      (Real.exp (t * L) - Real.exp (t * (L - 2 * δ))) / (2 * Real.sinh (t * L)) =
        (1 - Real.exp (-2 * δ * t)) / (1 - Real.exp (-2 * L * t)) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t _
    rw [Real.sinh_eq]
    have h1 : Real.exp (t * L) * (1 - Real.exp (-2 * δ * t)) =
        Real.exp (t * L) - Real.exp (t * (L - 2 * δ)) := by
      rw [mul_sub, mul_one, ← Real.exp_add]; congr 2; ring
    have h2 : Real.exp (t * L) * (1 - Real.exp (-2 * L * t)) =
        2 * ((Real.exp (t * L) - Real.exp (-(t * L))) / 2) := by
      rw [mul_sub, mul_one, ← Real.exp_add]
      have : t * L + -2 * L * t = -(t * L) := by ring
      rw [this]; ring
    rw [← h1, ← h2]
    exact mul_div_mul_left _ _ (Real.exp_pos _).ne'
  refine Filter.Tendsto.congr' (Filter.EventuallyEq.symm hrew) ?_
  have hnum : Tendsto (fun t : ℝ ↦ 1 - Real.exp (-2 * δ * t)) atTop (nhds (1 - 0)) :=
    tendsto_const_nhds.sub (Real.tendsto_exp_atBot.comp
      (tendsto_id.const_mul_atTop_of_neg (by linarith)))
  have hden : Tendsto (fun t : ℝ ↦ 1 - Real.exp (-2 * L * t)) atTop (nhds (1 - 0)) :=
    tendsto_const_nhds.sub (Real.tendsto_exp_atBot.comp
      (tendsto_id.const_mul_atTop_of_neg (by linarith)))
  have hdiv : Tendsto (fun t : ℝ ↦ (1 - Real.exp (-2 * δ * t)) / (1 - Real.exp (-2 * L * t)))
      atTop (nhds ((1 - 0) / (1 - 0))) := hnum.div hden (by norm_num)
  simpa using hdiv

/-- **Asymptotic left-edge localization in valley $\mathbf{K}$ as $\kappa_y \to +\infty$**
(Section III.C, Fig. 1(b)): for any $L > 0$ and $\delta > 0$, the $L^2$ probability density of
`zemPlus .K κ_y L` concentrates in $[-L/2, -L/2 + \delta]$ as $\kappa_y \to +\infty$ (where
$\alpha(-L/2) = 0$ selects $\varepsilon \to +F L / 2$). -/
theorem tendsto_left_edge_prob_zemPlus_K {L δ : ℝ} (hL : 0 < L) (hδ : 0 < δ) :
    Tendsto (fun κ_y : ℝ ↦
        ∫ x in (-L / 2)..(-L / 2 + δ), spinorNormSq (zemPlus .K κ_y L) x)
      atTop (nhds 1) := by
  have heq : ∀ᶠ κ_y : ℝ in atTop,
      ∫ x in (-L / 2)..(-L / 2 + δ), spinorNormSq (zemPlus .K κ_y L) x =
        (Real.exp (κ_y * L) - Real.exp (κ_y * (L - 2 * δ))) / (2 * Real.sinh (κ_y * L)) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with κ_y hκ
    simpa using integral_spinorNormSq_zemPlus_left .K hκ.ne' hL δ
  exact (tendsto_prob_ratio_atTop hL hδ).congr' (Filter.EventuallyEq.symm heq)

/-- **Asymptotic right-edge localization in valley $\mathbf{K}$ as $\kappa_y \to -\infty$**
(Section III.C, Fig. 1(b)): for any $L > 0$ and $\delta > 0$, the $L^2$ probability density of
`zemPlus .K κ_y L` concentrates in $[L/2 - \delta, L/2]$ as $\kappa_y \to -\infty$ (where
$\alpha(+L/2) = 0$ selects $\varepsilon \to -F L / 2$). -/
theorem tendsto_right_edge_prob_zemPlus_K {L δ : ℝ} (hL : 0 < L) (hδ : 0 < δ) :
    Tendsto (fun κ_y : ℝ ↦
        ∫ x in (L / 2 - δ)..(L / 2), spinorNormSq (zemPlus .K κ_y L) x)
      atBot (nhds 1) := by
  have heq : ∀ᶠ κ_y : ℝ in atBot,
      ∫ x in (L / 2 - δ)..(L / 2), spinorNormSq (zemPlus .K κ_y L) x =
        (Real.exp ((-κ_y) * L) - Real.exp ((-κ_y) * (L - 2 * δ))) /
          (2 * Real.sinh ((-κ_y) * L)) := by
    filter_upwards [eventually_lt_atBot (0 : ℝ)] with κ_y hκ
    rw [integral_spinorNormSq_zemPlus_right .K hκ.ne hL δ]
    simp only [Valley.sign_K, one_mul, neg_one_mul]
    rw [show -κ_y * L = -(κ_y * L) by ring, Real.sinh_neg]
    ring
  exact ((tendsto_prob_ratio_atTop hL hδ).comp tendsto_neg_atBot_atTop).congr'
    (Filter.EventuallyEq.symm heq)

/-- **Asymptotic left-edge localization in valley $\mathbf{K}'$ as $\kappa_y \to -\infty$**
(Section III.C, Fig. 1(b)): reversed with respect to valley $\mathbf{K}$. -/
theorem tendsto_left_edge_prob_zemPlus_KPrime {L δ : ℝ} (hL : 0 < L) (hδ : 0 < δ) :
    Tendsto (fun κ_y : ℝ ↦
        ∫ x in (-L / 2)..(-L / 2 + δ), spinorNormSq (zemPlus .KPrime κ_y L) x)
      atBot (nhds 1) := by
  have hfun : (fun κ_y : ℝ ↦
      ∫ x in (-L / 2)..(-L / 2 + δ), spinorNormSq (zemPlus .KPrime κ_y L) x) =
      fun κ_y : ℝ ↦
        ∫ x in (-L / 2)..(-L / 2 + δ), spinorNormSq (zemPlus .K (-κ_y) L) x := by
    ext κ_y; rw [← Valley.flip_K, zemPlus_flip]
  rw [hfun]
  exact (tendsto_left_edge_prob_zemPlus_K hL hδ).comp tendsto_neg_atBot_atTop

/-- **Asymptotic right-edge localization in valley $\mathbf{K}'$ as $\kappa_y \to +\infty$**
(Section III.C, Fig. 1(b)): reversed with respect to valley $\mathbf{K}$. -/
theorem tendsto_right_edge_prob_zemPlus_KPrime {L δ : ℝ} (hL : 0 < L) (hδ : 0 < δ) :
    Tendsto (fun κ_y : ℝ ↦
        ∫ x in (L / 2 - δ)..(L / 2), spinorNormSq (zemPlus .KPrime κ_y L) x)
      atTop (nhds 1) := by
  have hfun : (fun κ_y : ℝ ↦
      ∫ x in (L / 2 - δ)..(L / 2), spinorNormSq (zemPlus .KPrime κ_y L) x) =
      fun κ_y : ℝ ↦
        ∫ x in (L / 2 - δ)..(L / 2), spinorNormSq (zemPlus .K (-κ_y) L) x := by
    ext κ_y; rw [← Valley.flip_K, zemPlus_flip]
  rw [hfun]
  exact (tendsto_right_edge_prob_zemPlus_K hL hδ).comp tendsto_neg_atTop_atBot

private lemma rvCoeff_neg_mu_lam_parity (μ ν lam a₀ a₂ : ℂ) (n : ℕ) :
    rvCoeff (-μ) ν (-lam) a₀ a₂ n = (-1 : ℂ) ^ n * rvCoeff μ ν lam a₀ a₂ n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | _ | _ | n
    · simp
    · simp
    · simp
    · rw [rvCoeff_succ_add_two, rvCoeff_succ_add_two,
        ih (n + 2) (by omega), ih (n + 1) (by omega), ih n (by omega)]
      rw [show n + 1 + 1 + 1 = n + 3 by rfl]
      have h3 : (-1 : ℂ) ^ (n + 3) = -((-1 : ℂ) ^ n) := by ring
      have h2 : (-1 : ℂ) ^ (n + 2) = (-1 : ℂ) ^ n := by ring
      have h1 : (-1 : ℂ) ^ (n + 1) = -((-1 : ℂ) ^ n) := by ring
      rw [h3, h2, h1]; ring

private lemma rvSeries_neg_arg_neg_mu_lam (z μ ν lam a₀ a₂ : ℂ) :
    rvSeries (-μ) ν (-lam) a₀ a₂ (-z) = rvSeries μ ν lam a₀ a₂ z := by
  rw [rvSeries_def, rvSeries_def]
  refine (hasSum_rvSeries (-μ) ν (-lam) a₀ a₂ (-z)).unique
    ((hasSum_rvSeries μ ν lam a₀ a₂ z).congr_fun fun n ↦ ?_)
  rw [rvCoeff_neg_mu_lam_parity, neg_pow z n]
  have hsq : (-1 : ℂ) ^ n * ((-1 : ℂ) ^ n * z ^ n) = z ^ n := by
    calc (-1 : ℂ) ^ n * ((-1 : ℂ) ^ n * z ^ n)
        = ((-1 : ℂ) ^ n * (-1 : ℂ) ^ n) * z ^ n := by ring
      _ = z ^ n := by rw [← pow_add, ← two_mul, pow_mul]; norm_num
  calc (-1 : ℂ) ^ n * rvCoeff μ ν lam a₀ a₂ n * ((-1 : ℂ) ^ n * z ^ n)
      = rvCoeff μ ν lam a₀ a₂ n * ((-1 : ℂ) ^ n * ((-1 : ℂ) ^ n * z ^ n)) := by ring
    _ = rvCoeff μ ν lam a₀ a₂ n * z ^ n := by rw [hsq]

/-- **Intra-valley chiral reflection symmetry of the electric-field dispersion relation**
(Fig. 1(b)): within a fixed valley $v$, simultaneously negating $(\kappa_y, \varepsilon) \mapsto
(-\kappa_y, -\varepsilon)$ negates `rvDispersionDet`, so the dispersion branch
$\varepsilon(\kappa_y)$ is an odd function of $\kappa_y$. -/
theorem rvDispersionDet_neg_ky_neg_energy (v : Valley) (F κ_y ε L : ℝ) :
    rvDispersionDet v F (-κ_y) (-ε) L = -rvDispersionDet v F κ_y ε L := by
  rw [rvDispersionDet_def, rvDispersionDet_def]
  have hμ : (v.sign : ℂ) * rvParamMu (-κ_y) = -((v.sign : ℂ) * rvParamMu κ_y) := by
    rw [rvParamMu_def, rvParamMu_def]; push_cast; ring
  have hlam : rvParamLambda F (-κ_y) = -rvParamLambda F κ_y := by
    rw [rvParamLambda_def, rvParamLambda_def]; push_cast; ring
  have hξ₁ : (xiUpper F (-ε) L : ℂ) = -(xiLower F ε L : ℂ) := by
    rw [xiUpper_def, xiLower_def]; push_cast; ring
  have hξ₂ : (xiLower F (-ε) L : ℂ) = -(xiUpper F ε L : ℂ) := by
    rw [xiUpper_def, xiLower_def]; push_cast; ring
  rw [hμ, hlam, hξ₁, hξ₂]
  simp only [rvR_def, rvV_def, rvSeries_neg_arg_neg_mu_lam]
  ring

/-- **Exact inter-valley chiral reflection symmetry of the electric-field dispersion relation**
(Fig. 1(b)): exchanging $\mathbf{K} \leftrightarrow \mathbf{K}'$ and negating energy
$\varepsilon \mapsto -\varepsilon$ at fixed $(F, \kappa_y, L)$ satisfies
$\Delta_{v'}(F, \kappa_y, -\varepsilon, L) = -\overline{\Delta_v(F, \kappa_y, \varepsilon, L)}$,
so $(F, \kappa_y, \varepsilon)$ is a confined mode in valley $\mathbf{K}$ if and only if
$(F, \kappa_y, -\varepsilon)$ is a confined mode in valley $\mathbf{K}'$. -/
theorem rvDispersionDet_flip_neg_energy (v : Valley) (F κ_y ε L : ℝ) :
    rvDispersionDet v.flip F κ_y (-ε) L = -starRingEnd ℂ (rvDispersionDet v F κ_y ε L) := by
  have htwo : starRingEnd ℂ (2 : ℂ) = 2 := map_ofNat (starRingEnd ℂ) 2
  rw [rvDispersionDet_def, rvDispersionDet_def, map_sub, map_mul, map_mul,
    rvR_conj, rvR_conj, rvV_conj, rvV_conj]
  have hμ : (v.flip.sign : ℂ) * rvParamMu κ_y =
      -(starRingEnd ℂ ((v.sign : ℂ) * rvParamMu κ_y)) := by
    rw [Valley.sign_flip, rvParamMu_def, map_mul, map_mul, Complex.conj_ofReal,
      Complex.conj_ofReal, htwo]
    push_cast; ring
  have hν : (v.flip.sign : ℂ) * rvParamNu F =
      starRingEnd ℂ ((v.sign : ℂ) * rvParamNu F) := by
    rw [Valley.sign_flip, rvParamNu_def, map_mul, map_mul, map_mul, Complex.conj_I,
      Complex.conj_ofReal, Complex.conj_ofReal, htwo]
    push_cast; ring
  have hlam : rvParamLambda F κ_y = -(starRingEnd ℂ (rvParamLambda F κ_y)) := by
    rw [rvParamLambda_def, map_mul, map_mul, map_mul, Complex.conj_I, Complex.conj_ofReal,
      Complex.conj_ofReal, htwo]
    ring
  have hξ₁ : (xiUpper F (-ε) L : ℂ) = -(starRingEnd ℂ (xiLower F ε L : ℂ)) := by
    rw [xiUpper_def, xiLower_def, Complex.conj_ofReal]; push_cast; ring
  have hξ₂ : (xiLower F (-ε) L : ℂ) = -(starRingEnd ℂ (xiUpper F ε L : ℂ)) := by
    rw [xiUpper_def, xiLower_def, Complex.conj_ofReal]; push_cast; ring
  rw [hμ, hν, hξ₁, hξ₂]
  conv_lhs => rw [hlam]
  simp only [rvR_def, rvV_def, rvSeries_neg_arg_neg_mu_lam]
  ring

/-- **Joint intended-domain non-vacuity witness** for the $\kappa_y = 0$ ladder and $1+1$ chiral
anomaly API: for $F = 1 \neq 0$, $L = \pi > 0$, and $n = 0, 1$, the equidistant energy ladder
produces distinct unit-normalized confined valley modes (`zeroKyLadderSpinor`) including the
pinned $\varepsilon_0 = 0$ mode, and the dispersion determinants satisfy the inter-valley chiral
reflection identity. -/
theorem exists_joint_witness_chiralAnomaly :
    ∃ (F L : ℝ), F ≠ 0 ∧ 0 < L ∧
      IsValleyDiracMode .K F 0 0 L (zeroKyLadderSpinor F L 0) ∧
      IsValleyDiracMode .KPrime F 0 0 L (zeroKyLadderSpinor F L 0) ∧
      IsValleyDiracMode .K F 0 (zeroKyLadderEnergy L 1) L (zeroKyLadderSpinor F L 1) ∧
      zeroKyLadderEnergy L 0 ≠ zeroKyLadderEnergy L 1 ∧
      ∫ x in (-L / 2)..(L / 2), spinorNormSq (zeroKyLadderSpinor F L 0) x = 1 ∧
      ∫ x in (-L / 2)..(L / 2), spinorNormSq (zeroKyLadderSpinor F L 1) x = 1 ∧
      rvDispersionDet .KPrime F 1 (-1) L = -starRingEnd ℂ (rvDispersionDet .K F 1 1 L) := by
  refine ⟨1, Real.pi, one_ne_zero, Real.pi_pos,
    (isValleyDiracMode_zeroKyLadderSpinor_zero .K one_ne_zero Real.pi_pos).1,
    (isValleyDiracMode_zeroKyLadderSpinor_zero .KPrime one_ne_zero Real.pi_pos).1,
    isValleyDiracMode_zeroKyLadderSpinor .K one_ne_zero Real.pi_pos 1,
    ?_,
    integral_spinorNormSq_zeroKyLadderSpinor 1 Real.pi_pos 0,
    integral_spinorNormSq_zeroKyLadderSpinor 1 Real.pi_pos 1,
    by simpa only [Valley.flip_K] using rvDispersionDet_flip_neg_energy .K 1 1 1 Real.pi⟩
  rw [zeroKyLadderEnergy_zero, zeroKyLadderEnergy_def]
  simp [Real.pi_ne_zero]

end Papers.arxiv_2409_04595

end
