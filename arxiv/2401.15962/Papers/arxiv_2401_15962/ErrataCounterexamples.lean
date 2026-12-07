module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pedro Areias, Charles dos Santos, Rui Melicio,
   and Nuno Silvestre, "An implicit staggered algorithm for CPFEM-based analysis of aluminum",
   arXiv:2401.15962 (v2), https://arxiv.org/abs/2401.15962. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2401_15962.ConstitutiveIntegration
public import Papers.arxiv_2401_15962.HenckyPadeAnalysis

import Mathlib.Topology.MetricSpace.Contracting

import all Papers.arxiv_2401_15962.CrystalPlasticity

/-!
# Repaired Constitutive Sign Theorems and Errata Counterexamples

This module formalizes sharp repaired theorems and concrete pure-aluminum counterexamples for the
two confirmed mathematical statement discrepancies in Section 3 of Pedro Areias, Charles dos Santos,
Rui Melicio, and Nuno Silvestre, *An implicit staggered algorithm for CPFEM-based analysis of
aluminum*, `arXiv:2401.15962v2`:

1. **Multi-slip trial shear stress sign statement** (`main_preprint.tex`, Section 3, line 412,
   below Eq. `eq:taua`): the text states that the trial resolved shear stress
   $\tau_\alpha^\star = \boldsymbol{P}_\alpha \cdot (\boldsymbol{\varepsilon} -
   \boldsymbol{\varepsilon}_s^p)$ satisfies $\tau_\alpha^\star \Delta\gamma_{s+1}^\alpha \ge 0$
   without summation on $\alpha$.
   * **What holds universally**: summing over all $m$ slip systems yields an exact decomposition
     into the nonnegative slip dissipation $\sum_\alpha \tau_\alpha \Delta\gamma_{s+1}^\alpha$ plus
     the nonnegative elastic strain-increment energy
     $(\boldsymbol{\varepsilon}_{s+1}^p - \boldsymbol{\varepsilon}_s^p) \cdot \mathcal{C}
     (\boldsymbol{\varepsilon}_{s+1}^p - \boldsymbol{\varepsilon}_s^p)$
     (`sum_trialShearStress_mul_slipIncrement_eq`,
     `sum_trialShearStress_mul_slipIncrement_nonneg`). Consequently, the un-summed inequality
     $\tau_0^\star \Delta\gamma_{s+1}^0 \ge 0$ holds unconditionally in the single-slip case
     $m = 1$ (`singleSlip_trialShearStress_mul_slipIncrement_nonneg`).
   * **Multi-slip counterexamples on pure FCC aluminum**: for the twelve FCC $\{111\}\langle 110
     \rangle$ slip systems with the pure-aluminum elasticity matrix and material parameters, latent
     elastic cross-coupling $\boldsymbol{P}_\alpha \cdot \boldsymbol{M}_\beta < 0$ between distinct
     slip systems can reverse the sign of $\tau_\alpha^\star$ relative to the converged resolved
     shear stress $\tau_\alpha$. We prove explicit counterexamples at slip system $\alpha = 6$ (the
     seventh tabulated FCC system) both for the decoupled backward-Euler flow law
     (`counterexample_flowLawResidual_eq_zero`,
     `counterexample_trialShearStress_mul_slipIncrement_neg`) and for the full coupled
     flow-and-hardening backward-Euler system
     (`exists_coupled_aluminum_trialShearStress_mul_slipIncrement_neg`,
     `exists_staggeredOp_fixedPoint_aluminum_trialShearStress_neg`).

2. **Scalar $[2/2]$ Padé Hencky error sign** (`main_preprint.tex`, Section 3, Eq. `eq:oned`,
   line 544): Eq. `eq:oned` prints $\frac{1}{2}|[m/n]_{\log}(2E) - \log(1 + 2E)|$ without the minus
   sign on $2E$ present in Eq. `eq:ineq` (`[m/n]_{\log}(-2\boldsymbol{E})`). At $e = 1/4$, the
   printed expression exceeds $1/2$ (`printed_error1DPade22_exceeds_half_at_quarter`) and violates
   the Kenney–Laub upper bound, whereas the sign-consistent formula `error1DPade22 (1 / 4)` is
   strictly below $1/500$ (`error1DPade22_quarter_lt`,
   `printed_vs_repaired_error1DPade22_at_quarter`).

## Main declarations

* `CrystalPlasticity.sum_trialShearStress_mul_slipIncrement_eq`,
  `CrystalPlasticity.sum_trialShearStress_mul_slipIncrement_nonneg`,
  `CrystalPlasticity.singleSlip_trialShearStress_mul_slipIncrement_nonneg`: exact
  elastic-dissipation decomposition, nonnegative total trial plastic work, and single-slip
  ($m = 1$) sign preservation.
* `CrystalPlasticity.counterexampleStress`, `CrystalPlasticity.counterexampleElasticStrain`,
  `CrystalPlasticity.counterexamplePlasticStrain`, `CrystalPlasticity.counterexampleTotalStrain`:
  explicit Voigt stress, elastic strain, backward-Euler plastic strain, and total strain on pure FCC
  aluminum witnessing cross-slip elastic unloading of trial stress against positive converged slip.
* `CrystalPlasticity.dotProduct_counterexampleElasticStrain_eq`,
  `CrystalPlasticity.counterexample_resolvedShearStress_eq`,
  `CrystalPlasticity.counterexample_flowLawResidual_eq_zero`,
  `CrystalPlasticity.counterexample_trialShearStress_mul_slipIncrement_neg`: exact resolved shear
  stress ratios across all twelve FCC slip systems, zero backward-Euler flow-law residual, and
  strict negativity $\tau_6^\star \Delta\gamma^6 < 0$.
* `CrystalPlasticity.exists_coupled_aluminum_trialShearStress_mul_slipIncrement_neg`,
  `CrystalPlasticity.exists_staggeredOp_fixedPoint_aluminum_trialShearStress_neg`: simultaneous
  solution of the full coupled FCC aluminum flow-and-hardening backward-Euler system (and fixed
  point of `staggeredOp`) starting from zero initial plastic strain and initial hardening $\xi_0$
  with $\tau_6^\star \Delta\gamma^6 < 0$.
* `CrystalPlasticity.printed_error1DPade22_exceeds_half_at_quarter`,
  `CrystalPlasticity.error1DPade22_quarter_lt`,
  `CrystalPlasticity.printed_vs_repaired_error1DPade22_at_quarter`: quantitative comparison of the
  printed and sign-consistent 1D $[2/2]$ Padé Hencky error formulas at $e = 1/4$.

## Source correspondence

* Section 3, Eqs. `eq:ep`–`eq:epdet` and line 412 (`main_preprint.tex`, lines 401–418):
  `sum_trialShearStress_mul_slipIncrement_eq`, `sum_trialShearStress_mul_slipIncrement_nonneg`,
  `singleSlip_trialShearStress_mul_slipIncrement_nonneg`, `counterexample_flowLawResidual_eq_zero`,
  `counterexample_trialShearStress_mul_slipIncrement_neg`.
* Section 3, Eqs. `eq:hard-1-2`–`eq:ea6` (`main_preprint.tex`, lines 469–475):
  `exists_coupled_aluminum_trialShearStress_mul_slipIncrement_neg`,
  `exists_staggeredOp_fixedPoint_aluminum_trialShearStress_neg`.
* Section 3, Eqs. `eq:ineq`–`eq:oned` (`main_preprint.tex`, lines 534–545):
  `printed_error1DPade22_exceeds_half_at_quarter`, `error1DPade22_quarter_lt`,
  `printed_vs_repaired_error1DPade22_at_quarter`.

## Formalization Notes

* Section 3, line 412 (`arXiv:2401.15962v2`) states $\tau_\alpha^\star \Delta\gamma_{s+1}^\alpha
  \ge 0$ without summation on $\alpha$; in multi-slip FCC aluminum ($m = 12$) this inequality holds
  after summing over $\alpha$ (`sum_trialShearStress_mul_slipIncrement_nonneg`) and for $m = 1$
  (`singleSlip_trialShearStress_mul_slipIncrement_nonneg`), whereas individual slip systems can
  satisfy $\tau_\alpha^\star \Delta\gamma_{s+1}^\alpha < 0$ due to elastic cross-coupling
  (`counterexample_trialShearStress_mul_slipIncrement_neg`,
  `exists_coupled_aluminum_trialShearStress_mul_slipIncrement_neg`).
* Section 3, Eq. `eq:oned` (line 544 of `arXiv:2401.15962v2`) omits the minus sign inside
  $[m/n]_{\log}(-2E)$; see `printed_error1DPade22_exceeds_half_at_quarter` and
  `printed_vs_repaired_error1DPade22_at_quarter`.
-/

public section

namespace Papers.arxiv_2401_15962.CrystalPlasticity

open Matrix

/-! ### 1. Repaired Positive Theorems for Trial Shear Stress Work -/

/-- Exact decomposition of the total incremental plastic work against the trial shear stress:
for any solution of the backward-Euler flow law `flowLawResidual C M γdot0 ξ n Δt ε εpPrev εp = 0`,
$\sum_\alpha \tau_\alpha^\star \Delta\gamma^\alpha = \sum_\alpha \tau_\alpha \Delta\gamma^\alpha +
(\boldsymbol{\varepsilon}_p - \boldsymbol{\varepsilon}_s^p) \cdot \mathcal{C}
(\boldsymbol{\varepsilon}_p - \boldsymbol{\varepsilon}_s^p)$. -/
theorem sum_trialShearStress_mul_slipIncrement_eq {m : ℕ} (C : Matrix (Fin 6) (Fin 6) ℝ)
    (M : Fin m → (Fin 6 → ℝ)) (γdot0 ξ : Fin m → ℝ) (n : ℕ) (Δt : ℝ)
    (ε εpPrev εp : Fin 6 → ℝ)
    (hres : flowLawResidual C M γdot0 ξ n Δt ε εpPrev εp = 0) :
    ∑ α, trialShearStress C M ε εpPrev α * slipIncrement C M γdot0 ξ n Δt ε εp α =
      (∑ α, resolvedShearStress C M ε εp α * slipIncrement C M γdot0 ξ n Δt ε εp α) +
        dotProduct (εp - εpPrev) (C.mulVec (εp - εpPrev)) := by
  rw [flowLawResidual_def, sub_eq_zero] at hres
  have hterm : ∀ α : Fin m,
      trialShearStress C M ε εpPrev α * slipIncrement C M γdot0 ξ n Δt ε εp α =
        resolvedShearStress C M ε εp α * slipIncrement C M γdot0 ξ n Δt ε εp α +
          dotProduct (C.mulVec (slipIncrement C M γdot0 ξ n Δt ε εp α • M α)) (εp - εpPrev) := by
    intro α
    rw [trialShearStress_def, resolvedShearStress_def, Matrix.mulVec_smul, smul_dotProduct,
      smul_eq_mul]
    have hdiff : dotProduct (C.mulVec (M α)) (ε - εpPrev) - dotProduct (C.mulVec (M α)) (ε - εp) =
        dotProduct (C.mulVec (M α)) (εp - εpPrev) := by
      rw [← dotProduct_sub]
      congr 1
      abel
    linarith [congrArg (· * slipIncrement C M γdot0 ξ n Δt ε εp α) hdiff]
  simp_rw [hterm, Finset.sum_add_distrib]
  congr 1
  rw [← sum_dotProduct, ← Matrix.mulVec_sum, ← hres, dotProduct_comm]

/-- **Repaired multi-slip trial work inequality**: whenever the elasticity matrix $\mathcal{C}$ is
positive definite, $\Delta t \ge 0$, $\dot{\gamma}_0^\alpha \ge 0$ for all $\alpha$, and
$\boldsymbol{\varepsilon}_p$ solves the backward-Euler flow law, the total incremental plastic work
against the trial resolved shear stress $\sum_\alpha \tau_\alpha^\star \Delta\gamma^\alpha$ is
nonnegative. -/
theorem sum_trialShearStress_mul_slipIncrement_nonneg {m : ℕ} {C : Matrix (Fin 6) (Fin 6) ℝ}
    (hC : C.PosDef) (M : Fin m → (Fin 6 → ℝ)) {γdot0 : Fin m → ℝ} (hγ : ∀ α, 0 ≤ γdot0 α)
    (ξ : Fin m → ℝ) (n : ℕ) {Δt : ℝ} (hΔt : 0 ≤ Δt) (ε εpPrev εp : Fin 6 → ℝ)
    (hres : flowLawResidual C M γdot0 ξ n Δt ε εpPrev εp = 0) :
    0 ≤ ∑ α, trialShearStress C M ε εpPrev α * slipIncrement C M γdot0 ξ n Δt ε εp α := by
  rw [sum_trialShearStress_mul_slipIncrement_eq C M γdot0 ξ n Δt ε εpPrev εp hres]
  have hdiss : 0 ≤ ∑ α, resolvedShearStress C M ε εp α * slipIncrement C M γdot0 ξ n Δt ε εp α :=
    Finset.sum_nonneg fun α _ ↦
      resolvedShearStress_mul_slipIncrement_nonneg C M γdot0 ξ n hΔt ε εp (hγ α)
  have helast : 0 ≤ dotProduct (εp - εpPrev) (C.mulVec (εp - εpPrev)) := by
    by_cases hzero : εp - εpPrev = 0
    · simp [hzero]
    · exact le_of_lt (by
        simpa only [star_trivial] using (Matrix.posDef_iff_dotProduct_mulVec.mp hC).2 hzero)
  linarith

/-- **Single-slip ($m = 1$) trial stress sign preservation**: for a crystal model with a single slip
system ($m = 1$), positive-definite stiffness $\mathcal{C}$, $\Delta t \ge 0$, and
$\dot{\gamma}_0^0 \ge 0$, any root of the backward-Euler flow law satisfies
$\tau_0^\star \Delta\gamma^0 \ge 0$. -/
theorem singleSlip_trialShearStress_mul_slipIncrement_nonneg {C : Matrix (Fin 6) (Fin 6) ℝ}
    (hC : C.PosDef) (M : Fin 1 → (Fin 6 → ℝ)) {γdot0 : Fin 1 → ℝ} (hγ : 0 ≤ γdot0 0)
    (ξ : Fin 1 → ℝ) (n : ℕ) {Δt : ℝ} (hΔt : 0 ≤ Δt) (ε εpPrev εp : Fin 6 → ℝ)
    (hres : flowLawResidual C M γdot0 ξ n Δt ε εpPrev εp = 0) :
    0 ≤ trialShearStress C M ε εpPrev 0 * slipIncrement C M γdot0 ξ n Δt ε εp 0 := by
  have hγ_all : ∀ α : Fin 1, 0 ≤ γdot0 α := fun α ↦ Fin.eq_zero α ▸ hγ
  simpa only [Fin.sum_univ_one] using
    sum_trialShearStress_mul_slipIncrement_nonneg hC M hγ_all ξ n hΔt ε εpPrev εp hres

/-! ### 2. Explicit FCC Aluminum Multi-Slip Counterexample (Decoupled Flow Law) -/

private lemma aluminumC11_eq : aluminumC11 = (10675 / 100 : ℝ) * 10 ^ 9 := rfl
private lemma aluminumC12_eq : aluminumC12 = (6041 / 100 : ℝ) * 10 ^ 9 := rfl
private lemma aluminumC44_eq : aluminumC44 = (2834 / 100 : ℝ) * 10 ^ 9 := rfl
private lemma aluminumGammaDot0_eq : aluminumGammaDot0 = 1 / 1000 := rfl
private lemma aluminumH0_eq : aluminumH0 = 75 * 10 ^ 6 := rfl
private lemma aluminumXi0_eq : aluminumXi0 = 31 * 10 ^ 6 := rfl
private lemma aluminumXiInf_eq : aluminumXiInf = 63 * 10 ^ 6 := rfl
private lemma aluminumQ_eq : aluminumQ = 14 / 10 := rfl
private lemma aluminumN_eq : aluminumN = 30 := rfl

private def fccPlaneTable : Fin 12 → (Fin 3 → ℝ)
  | 0 => ![1, 1, 1]
  | 1 => ![1, 1, 1]
  | 2 => ![1, 1, 1]
  | 3 => ![1, 1, -1]
  | 4 => ![1, 1, -1]
  | 5 => ![1, 1, -1]
  | 6 => ![1, -1, 1]
  | 7 => ![1, -1, 1]
  | 8 => ![1, -1, 1]
  | 9 => ![-1, 1, 1]
  | 10 => ![-1, 1, 1]
  | 11 => ![-1, 1, 1]

private def fccDirTable : Fin 12 → (Fin 3 → ℝ)
  | 0 => ![0, 1, -1]
  | 1 => ![1, 0, -1]
  | 2 => ![1, -1, 0]
  | 3 => ![0, 1, 1]
  | 4 => ![-1, 0, -1]
  | 5 => ![-1, 1, 0]
  | 6 => ![0, 1, 1]
  | 7 => ![-1, 0, 1]
  | 8 => ![-1, -1, 0]
  | 9 => ![0, 1, -1]
  | 10 => ![-1, 0, -1]
  | 11 => ![-1, -1, 0]

private lemma fccSlipPlaneRaw_eq : fccSlipPlaneRaw = fccPlaneTable := by
  ext α i
  fin_cases α <;> fin_cases i <;> rfl

private lemma fccSlipDirRaw_eq : fccSlipDirRaw = fccDirTable := by
  ext α i
  fin_cases α <;> fin_cases i <;> rfl

private def fccRawFlowVec : Fin 12 → (Fin 6 → ℝ)
  | 0 => ![0, 1, -1, 0, -1, 1]
  | 1 => ![1, 0, -1, -1, 0, 1]
  | 2 => ![1, -1, 0, -1, 1, 0]
  | 3 => ![0, 1, -1, 0, 1, 1]
  | 4 => ![-1, 0, 1, -1, 0, -1]
  | 5 => ![-1, 1, 0, -1, 1, 0]
  | 6 => ![0, -1, 1, 0, 1, 1]
  | 7 => ![-1, 0, 1, -1, 0, 1]
  | 8 => ![-1, 1, 0, -1, -1, 0]
  | 9 => ![0, 1, -1, 0, 1, -1]
  | 10 => ![1, 0, -1, -1, 0, -1]
  | 11 => ![1, -1, 0, -1, -1, 0]

private def counterexampleShearCoeff : Fin 12 → ℝ :=
  ![13, 9, -4, 9, -9, 0, 1, 5, 4, -5, -5, 0]

private lemma mul_sqrt_three_inv_sqrt_two_inv (a b : ℝ) :
    (Real.sqrt 3)⁻¹ * a * ((Real.sqrt 2)⁻¹ * b) = (Real.sqrt 6)⁻¹ * (a * b) := by
  have hsqrt : Real.sqrt 3 * Real.sqrt 2 = Real.sqrt 6 := by
    rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 3)]
    norm_num
  calc (Real.sqrt 3)⁻¹ * a * ((Real.sqrt 2)⁻¹ * b)
      = ((Real.sqrt 3)⁻¹ * (Real.sqrt 2)⁻¹) * (a * b) := by ring
    _ = (Real.sqrt 6)⁻¹ * (a * b) := by rw [← mul_inv, hsqrt]

private lemma voigtStrain_symmSchmidTensor_scaled (pm pn : Fin 3 → ℝ) :
    voigtStrain (symmSchmidTensor ((1 / Real.sqrt 3) • pm) ((1 / Real.sqrt 2) • pn)) =
      (Real.sqrt 6)⁻¹ •
        ![pm 0 * pn 0, pm 1 * pn 1, pm 2 * pn 2,
          pm 1 * pn 2 + pm 2 * pn 1, pm 0 * pn 2 + pm 2 * pn 0, pm 0 * pn 1 + pm 1 * pn 0] := by
  rw [voigtStrain_def]
  ext k
  fin_cases k <;>
    simp [symmSchmidTensor_apply, mul_sqrt_three_inv_sqrt_two_inv] <;>
    ring

private lemma fccVoigtFlowVector_eq_raw (α : Fin 12) :
    fccVoigtFlowVector α = (Real.sqrt 6)⁻¹ • fccRawFlowVec α := by
  rw [fccVoigtFlowVector_def, fccSymmSchmidTensor_def, fccSlipPlane_def, fccSlipDir_def,
    fccSlipPlaneRaw_eq, fccSlipDirRaw_eq, voigtStrain_symmSchmidTensor_scaled]
  congr 1
  fin_cases α <;> (ext k; fin_cases k <;> norm_num [fccPlaneTable, fccDirTable, fccRawFlowVec])

/-- Converged Cauchy stress vector in Voigt notation for the pure-aluminum multi-slip
counterexample: $\boldsymbol{\sigma} = \frac{\xi_0 \sqrt{6}}{10}\,[0, 2, -2, 0, -2, 7]^T$. -/
noncomputable def counterexampleStress : Fin 6 → ℝ :=
  ((aluminumXi0 * Real.sqrt 6) / 10) • ![0, 2, -2, 0, -2, 7]

theorem counterexampleStress_def :
    counterexampleStress = ((aluminumXi0 * Real.sqrt 6) / 10) • ![0, 2, -2, 0, -2, 7] := by rfl

/-- Elastic strain vector $\boldsymbol{\varepsilon}_e = \mathcal{C}^{-1} \boldsymbol{\sigma}$ in
Voigt form corresponding to `counterexampleStress` for pure FCC aluminum. -/
noncomputable def counterexampleElasticStrain : Fin 6 → ℝ :=
  (cubicElasticityMatrixInv aluminumC11 aluminumC12 aluminumC44).mulVec counterexampleStress

theorem counterexampleElasticStrain_def :
    counterexampleElasticStrain =
      (cubicElasticityMatrixInv aluminumC11 aluminumC12 aluminumC44).mulVec
        counterexampleStress := by rfl

/-- Backward-Euler plastic strain vector $\boldsymbol{\varepsilon}_{s+1}^p$ at $\Delta t = 10^{-3}$
and $\xi = \xi_0$ associated with `counterexampleElasticStrain` for pure FCC aluminum. -/
noncomputable def counterexamplePlasticStrain : Fin 6 → ℝ :=
  ∑ α : Fin 12,
    ((1 / 1000 : ℝ) * viscoPlasticSlipRate aluminumGammaDot0 aluminumXi0 aluminumN
      (dotProduct (aluminumElasticityMatrix.mulVec (fccVoigtFlowVector α))
        counterexampleElasticStrain)) • fccVoigtFlowVector α

theorem counterexamplePlasticStrain_def :
    counterexamplePlasticStrain =
      ∑ α : Fin 12,
        ((1 / 1000 : ℝ) * viscoPlasticSlipRate aluminumGammaDot0 aluminumXi0 aluminumN
          (dotProduct (aluminumElasticityMatrix.mulVec (fccVoigtFlowVector α))
            counterexampleElasticStrain)) • fccVoigtFlowVector α := by rfl

/-- Total Voigt strain $\boldsymbol{\varepsilon} = \boldsymbol{\varepsilon}_e +
\boldsymbol{\varepsilon}_{s+1}^p$ for the pure-aluminum decoupled flow-law counterexample. -/
noncomputable def counterexampleTotalStrain : Fin 6 → ℝ :=
  counterexampleElasticStrain + counterexamplePlasticStrain

theorem counterexampleTotalStrain_def :
    counterexampleTotalStrain = counterexampleElasticStrain + counterexamplePlasticStrain := by rfl

@[simp, grind =]
theorem counterexampleTotalStrain_sub_plasticStrain :
    counterexampleTotalStrain - counterexamplePlasticStrain = counterexampleElasticStrain :=
  add_sub_cancel_right counterexampleElasticStrain counterexamplePlasticStrain

@[simp, grind =]
theorem aluminumElasticityMatrix_mulVec_counterexampleElasticStrain :
    aluminumElasticityMatrix.mulVec counterexampleElasticStrain = counterexampleStress := by
  rw [aluminumElasticityMatrix_def, counterexampleElasticStrain_def, Matrix.mulVec_mulVec,
    cubicElasticityMatrix_mul_inv, Matrix.one_mulVec]
  · rw [aluminumC11_eq, aluminumC12_eq]; norm_num
  · rw [aluminumC11_eq, aluminumC12_eq]; norm_num
  · rw [aluminumC44_eq]; norm_num

/-- Exact resolved shear stress across all twelve FCC slip systems at `counterexampleElasticStrain`:
$\boldsymbol{P}_\alpha \cdot \boldsymbol{\varepsilon}_e = (d_\alpha / 10)\,\xi_0$ with integer
vector $d = [13, 9, -4, 9, -9, 0, 1, 5, 4, -5, -5, 0]$. -/
theorem dotProduct_counterexampleElasticStrain_eq (α : Fin 12) :
    dotProduct (aluminumElasticityMatrix.mulVec (fccVoigtFlowVector α))
        counterexampleElasticStrain =
      ((![13, 9, -4, 9, -9, 0, 1, 5, 4, -5, -5, 0] : Fin 12 → ℝ) α / 10) * aluminumXi0 := by
  have hsym : dotProduct (aluminumElasticityMatrix.mulVec (fccVoigtFlowVector α))
        counterexampleElasticStrain =
      dotProduct (fccVoigtFlowVector α)
        (aluminumElasticityMatrix.mulVec counterexampleElasticStrain) := by
    calc dotProduct (aluminumElasticityMatrix.mulVec (fccVoigtFlowVector α))
          counterexampleElasticStrain
        = dotProduct (aluminumElasticityMatrixᵀ.mulVec (fccVoigtFlowVector α))
            counterexampleElasticStrain := by rw [aluminumElasticityMatrix_isSymm.eq]
      _ = dotProduct (fccVoigtFlowVector α)
            (aluminumElasticityMatrix.mulVec counterexampleElasticStrain) := by
            rw [Matrix.mulVec_transpose, ← Matrix.dotProduct_mulVec]
  rw [hsym, aluminumElasticityMatrix_mulVec_counterexampleElasticStrain, fccVoigtFlowVector_eq_raw,
    counterexampleStress_def, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
  have hsqrt_ne : Real.sqrt 6 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  have hdot : dotProduct (fccRawFlowVec α) ![0, 2, -2, 0, -2, 7] =
      (![13, 9, -4, 9, -9, 0, 1, 5, 4, -5, -5, 0] : Fin 12 → ℝ) α := by
    fin_cases α <;> simp [fccRawFlowVec, dotProduct, Fin.sum_univ_six] <;> norm_num
  rw [hdot]
  field_simp [hsqrt_ne]

/-- Exact converged resolved shear stress `resolvedShearStress` across all twelve FCC slip systems
for `counterexampleTotalStrain` and `counterexamplePlasticStrain`. -/
theorem counterexample_resolvedShearStress_eq (α : Fin 12) :
    resolvedShearStress aluminumElasticityMatrix fccVoigtFlowVector
        counterexampleTotalStrain counterexamplePlasticStrain α =
      ((![13, 9, -4, 9, -9, 0, 1, 5, 4, -5, -5, 0] : Fin 12 → ℝ) α / 10) * aluminumXi0 := by
  rw [resolvedShearStress_def, counterexampleTotalStrain_sub_plasticStrain]
  exact dotProduct_counterexampleElasticStrain_eq α

private lemma aluminumElasticityMatrix_mulVec_fccVoigtFlowVector_six :
    aluminumElasticityMatrix.mulVec (fccVoigtFlowVector 6) =
      (Real.sqrt 6)⁻¹ •
        ![0, -(aluminumC11 - aluminumC12), aluminumC11 - aluminumC12,
          0, aluminumC44, aluminumC44] := by
  rw [fccVoigtFlowVector_eq_raw, Matrix.mulVec_smul, aluminumElasticityMatrix_def,
    cubicElasticityMatrix_def]
  congr 1
  ext i
  fin_cases i <;>
    simp [fccRawFlowVec, Matrix.mulVec, dotProduct, Fin.sum_univ_six] <;>
    ring

private lemma dotProduct_flowVector_six_eq (β : Fin 12) :
    dotProduct (aluminumElasticityMatrix.mulVec (fccVoigtFlowVector 6))
        (fccVoigtFlowVector β) =
      (1 / 6 : ℝ) * dotProduct
        ![0, -(aluminumC11 - aluminumC12), aluminumC11 - aluminumC12,
          0, aluminumC44, aluminumC44]
        (fccRawFlowVec β) := by
  rw [aluminumElasticityMatrix_mulVec_fccVoigtFlowVector_six, fccVoigtFlowVector_eq_raw,
    smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc]
  congr 1
  have hsq : Real.sqrt 6 * Real.sqrt 6 = 6 := Real.mul_self_sqrt (by norm_num)
  rw [← mul_inv, hsq, one_div]

private lemma coupling_six_zero_eq :
    dotProduct (aluminumElasticityMatrix.mulVec (fccVoigtFlowVector 6)) (fccVoigtFlowVector 0) =
      -(2317 / 150 : ℝ) * 10 ^ 9 := by
  rw [dotProduct_flowVector_six_eq, aluminumC11_eq, aluminumC12_eq, aluminumC44_eq]
  simp only [fccRawFlowVec, dotProduct, Fin.sum_univ_six, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val]
  norm_num

private lemma abs_coupling_six_le (β : Fin 12) :
    |dotProduct (aluminumElasticityMatrix.mulVec (fccVoigtFlowVector 6)) (fccVoigtFlowVector β)| ≤
      25 * 10 ^ 9 := by
  rw [dotProduct_flowVector_six_eq, aluminumC11_eq, aluminumC12_eq, aluminumC44_eq]
  fin_cases β <;>
    simp only [fccRawFlowVec, dotProduct, Fin.sum_univ_six, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val] <;>
    norm_num

private noncomputable def ceSlipOf (ξ : Fin 12 → ℝ) (α : Fin 12) : ℝ :=
  (1 / 1000 : ℝ) * viscoPlasticSlipRate aluminumGammaDot0 (ξ α) aluminumN
    (dotProduct (aluminumElasticityMatrix.mulVec (fccVoigtFlowVector α))
      counterexampleElasticStrain)

private lemma ceSlipOf_abs_eq (ξ : Fin 12 → ℝ) (hξ : ∀ α, 0 < ξ α) (α : Fin 12) :
    |ceSlipOf ξ α| =
      (1 / 10 ^ 6 : ℝ) *
        (|counterexampleShearCoeff α / 10| * aluminumXi0 / ξ α) ^ 30 := by
  have hξ0 : 0 < aluminumXi0 := by rw [aluminumXi0_eq]; norm_num
  have hξα : 0 < ξ α := hξ α
  rw [ceSlipOf, viscoPlasticSlipRate_def, dotProduct_counterexampleElasticStrain_eq,
    aluminumGammaDot0_eq, aluminumN_eq]
  change |(1 / 1000 : ℝ) * ((1 / 1000 : ℝ) *
      |(counterexampleShearCoeff α / 10 * aluminumXi0) / ξ α| ^ 30 *
      Real.sign (counterexampleShearCoeff α / 10 * aluminumXi0))| = _
  by_cases hc : counterexampleShearCoeff α = 0
  · simp [hc]
  · have htau_ne : counterexampleShearCoeff α / 10 * aluminumXi0 ≠ 0 :=
      mul_ne_zero (div_ne_zero hc (by norm_num)) hξ0.ne'
    have hsign_abs : |Real.sign (counterexampleShearCoeff α / 10 * aluminumXi0)| = 1 := by
      rcases htau_ne.lt_or_gt with hlt | hgt
      · rw [Real.sign_of_neg hlt]; norm_num
      · rw [Real.sign_of_pos hgt]; norm_num
    simp only [abs_mul, abs_pow, hsign_abs, mul_one, abs_div, abs_of_pos hξ0, abs_of_pos hξα]
    norm_num
    ring

private lemma ceSlipOf_bounds_of_mem_box {ξ : Fin 12 → ℝ}
    (hξ : ∀ α, 31 * 10 ^ 6 ≤ ξ α ∧ ξ α ≤ 32 * 10 ^ 6) :
    0 < ceSlipOf ξ 6 ∧
      (8 / 10000 : ℝ) < ceSlipOf ξ 0 ∧
      |ceSlipOf ξ 0| ≤ 2620 / 10 ^ 6 ∧
      ∀ β : Fin 12, β ≠ 0 → |ceSlipOf ξ β| ≤ 1 / 10 ^ 6 := by
  have hξ_pos : ∀ α, 0 < ξ α := fun α ↦ by linarith [(hξ α).1]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [ceSlipOf, viscoPlasticSlipRate_def, dotProduct_counterexampleElasticStrain_eq,
      aluminumGammaDot0_eq, aluminumN_eq, aluminumXi0_eq]
    have h1 : (0 : ℝ) < ((![13, 9, -4, 9, -9, 0, 1, 5, 4, -5, -5, 0] : Fin 12 → ℝ) 6 / 10) *
        (31 * 10 ^ 6) := by norm_num
    rw [Real.sign_of_pos h1]
    have hquot : 0 < |(((![13, 9, -4, 9, -9, 0, 1, 5, 4, -5, -5, 0] : Fin 12 → ℝ) 6 / 10) *
        (31 * 10 ^ 6)) / ξ 6| := abs_pos.mpr (div_pos h1 (hξ_pos 6)).ne'
    positivity
  · rw [ceSlipOf, viscoPlasticSlipRate_def, dotProduct_counterexampleElasticStrain_eq,
      aluminumGammaDot0_eq, aluminumN_eq, aluminumXi0_eq]
    have h0_val : ((![13, 9, -4, 9, -9, 0, 1, 5, 4, -5, -5, 0] : Fin 12 → ℝ) 0 / 10) *
        (31 * 10 ^ 6) = (403 / 10 : ℝ) * 10 ^ 6 := by norm_num
    rw [h0_val, Real.sign_of_pos (by norm_num)]
    have hdiv_ge : (5 / 4 : ℝ) ≤ ((403 / 10 : ℝ) * 10 ^ 6) / ξ 0 := by
      rw [le_div_iff₀ (hξ_pos 0)]
      linarith [(hξ 0).2]
    have habs_ge : (5 / 4 : ℝ) ≤ |((403 / 10 : ℝ) * 10 ^ 6) / ξ 0| :=
      hdiv_ge.trans (le_abs_self _)
    have hpow_ge : (5 / 4 : ℝ) ^ 30 ≤ |((403 / 10 : ℝ) * 10 ^ 6) / ξ 0| ^ 30 :=
      pow_le_pow_left₀ (by norm_num) habs_ge 30
    have h800 : (800 : ℝ) < (5 / 4 : ℝ) ^ 30 := by norm_num
    linarith
  · rw [ceSlipOf_abs_eq ξ hξ_pos 0, aluminumXi0_eq]
    have hc0 : |counterexampleShearCoeff 0 / 10| = 13 / 10 := by
      norm_num [counterexampleShearCoeff]
    rw [hc0]
    have hquot_le : (13 / 10 : ℝ) * (31 * 10 ^ 6) / ξ 0 ≤ 13 / 10 := by
      rw [div_le_iff₀ (hξ_pos 0)]
      linarith [(hξ 0).1]
    have hquot_nn : 0 ≤ (13 / 10 : ℝ) * (31 * 10 ^ 6) / ξ 0 :=
      div_nonneg (by norm_num) (hξ_pos 0).le
    have hpow_le : ((13 / 10 : ℝ) * (31 * 10 ^ 6) / ξ 0) ^ 30 ≤ (13 / 10 : ℝ) ^ 30 :=
      pow_le_pow_left₀ hquot_nn hquot_le 30
    have h2620 : (13 / 10 : ℝ) ^ 30 ≤ 2620 := by norm_num
    linarith
  · intro β hβ0
    rw [ceSlipOf_abs_eq ξ hξ_pos β, aluminumXi0_eq]
    have hc_le : |counterexampleShearCoeff β / 10| ≤ 1 := by
      fin_cases β <;> simp_all [counterexampleShearCoeff] <;> norm_num
    have hquot_nn : 0 ≤ |counterexampleShearCoeff β / 10| * (31 * 10 ^ 6) / ξ β :=
      div_nonneg (mul_nonneg (abs_nonneg _) (by norm_num)) (hξ_pos β).le
    have hquot_le : |counterexampleShearCoeff β / 10| * (31 * 10 ^ 6) / ξ β ≤ 1 := by
      rw [div_le_one (hξ_pos β)]
      nlinarith [(hξ β).1]
    have hpow_le : (|counterexampleShearCoeff β / 10| * (31 * 10 ^ 6) / ξ β) ^ 30 ≤ 1 :=
      pow_le_one₀ hquot_nn hquot_le
    linarith

private lemma flow_and_neg_trial_of_mem_box {ξ : Fin 12 → ℝ}
    (hξ : ∀ α, 31 * 10 ^ 6 ≤ ξ α ∧ ξ α ≤ 32 * 10 ^ 6) :
    let εp : Fin 6 → ℝ := ∑ α : Fin 12, ceSlipOf ξ α • fccVoigtFlowVector α
    let ε : Fin 6 → ℝ := counterexampleElasticStrain + εp
    flowLawResidual aluminumElasticityMatrix fccVoigtFlowVector
        (fun _ ↦ aluminumGammaDot0) ξ aluminumN (1 / 1000) ε 0 εp = 0 ∧
      slipIncrement aluminumElasticityMatrix fccVoigtFlowVector
        (fun _ ↦ aluminumGammaDot0) ξ aluminumN (1 / 1000) ε εp = ceSlipOf ξ ∧
      trialShearStress aluminumElasticityMatrix fccVoigtFlowVector ε 0 6 *
        slipIncrement aluminumElasticityMatrix fccVoigtFlowVector
          (fun _ ↦ aluminumGammaDot0) ξ aluminumN (1 / 1000) ε εp 6 < 0 := by
  intro εp ε
  have hsub : ε - εp = counterexampleElasticStrain := add_sub_cancel_right _ _
  have hslip : slipIncrement aluminumElasticityMatrix fccVoigtFlowVector
      (fun _ ↦ aluminumGammaDot0) ξ aluminumN (1 / 1000) ε εp = ceSlipOf ξ := by
    ext α
    rw [slipIncrement_def, resolvedShearStress_def, hsub, ceSlipOf]
  have hflow : flowLawResidual aluminumElasticityMatrix fccVoigtFlowVector
      (fun _ ↦ aluminumGammaDot0) ξ aluminumN (1 / 1000) ε 0 εp = 0 := by
    rw [flowLawResidual_def, sub_zero, hslip]
    exact sub_self εp
  obtain ⟨h6_pos, h0_gt, _, hother_le⟩ := ceSlipOf_bounds_of_mem_box hξ
  have htrial_eq : trialShearStress aluminumElasticityMatrix fccVoigtFlowVector ε 0 6 =
      dotProduct (aluminumElasticityMatrix.mulVec (fccVoigtFlowVector 6))
        counterexampleElasticStrain +
        ∑ β : Fin 12, ceSlipOf ξ β *
          dotProduct (aluminumElasticityMatrix.mulVec (fccVoigtFlowVector 6))
            (fccVoigtFlowVector β) := by
    rw [trialShearStress_def, sub_zero]
    dsimp only [ε, εp]
    rw [dotProduct_add, dotProduct_sum]
    congr 1
    refine Finset.sum_congr rfl fun β _ ↦ ?_
    rw [dotProduct_smul, smul_eq_mul]
  have htau6 : dotProduct (aluminumElasticityMatrix.mulVec (fccVoigtFlowVector 6))
      counterexampleElasticStrain = (31 / 10 : ℝ) * 10 ^ 6 := by
    rw [dotProduct_counterexampleElasticStrain_eq, aluminumXi0_eq]
    norm_num
  have hsplit : (∑ β : Fin 12, ceSlipOf ξ β *
        dotProduct (aluminumElasticityMatrix.mulVec (fccVoigtFlowVector 6))
          (fccVoigtFlowVector β)) =
      ceSlipOf ξ 0 *
        dotProduct (aluminumElasticityMatrix.mulVec (fccVoigtFlowVector 6))
          (fccVoigtFlowVector 0) +
      ∑ β ∈ Finset.univ.erase (0 : Fin 12), ceSlipOf ξ β *
        dotProduct (aluminumElasticityMatrix.mulVec (fccVoigtFlowVector 6))
          (fccVoigtFlowVector β) := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : Fin 12))]
  have hterm0 : ceSlipOf ξ 0 *
      dotProduct (aluminumElasticityMatrix.mulVec (fccVoigtFlowVector 6))
        (fccVoigtFlowVector 0) < -12 * 10 ^ 6 := by
    rw [coupling_six_zero_eq]
    nlinarith
  have hrest_le : (∑ β ∈ Finset.univ.erase (0 : Fin 12), ceSlipOf ξ β *
      dotProduct (aluminumElasticityMatrix.mulVec (fccVoigtFlowVector 6))
        (fccVoigtFlowVector β)) ≤ 275000 := by
    calc (∑ β ∈ Finset.univ.erase (0 : Fin 12), ceSlipOf ξ β *
          dotProduct (aluminumElasticityMatrix.mulVec (fccVoigtFlowVector 6))
            (fccVoigtFlowVector β))
        ≤ ∑ β ∈ Finset.univ.erase (0 : Fin 12), (25000 : ℝ) := by
          refine Finset.sum_le_sum fun β hβ ↦ ?_
          have hβ0 : β ≠ 0 := (Finset.mem_erase.mp hβ).1
          calc ceSlipOf ξ β *
                dotProduct (aluminumElasticityMatrix.mulVec (fccVoigtFlowVector 6))
                  (fccVoigtFlowVector β)
              ≤ |ceSlipOf ξ β *
                  dotProduct (aluminumElasticityMatrix.mulVec (fccVoigtFlowVector 6))
                    (fccVoigtFlowVector β)| := le_abs_self _
            _ = |ceSlipOf ξ β| *
                  |dotProduct (aluminumElasticityMatrix.mulVec (fccVoigtFlowVector 6))
                    (fccVoigtFlowVector β)| := abs_mul _ _
            _ ≤ (1 / 10 ^ 6 : ℝ) * (25 * 10 ^ 9) :=
                mul_le_mul (hother_le β hβ0) (abs_coupling_six_le β) (abs_nonneg _) (by norm_num)
            _ = 25000 := by norm_num
      _ = 275000 := by norm_num
  have htrial_neg : trialShearStress aluminumElasticityMatrix fccVoigtFlowVector ε 0 6 < 0 := by
    rw [htrial_eq, htau6, hsplit]
    linarith
  refine ⟨hflow, hslip, ?_⟩
  rw [hslip]
  exact mul_neg_of_neg_of_pos htrial_neg h6_pos

/-- **Exact backward-Euler flow-law solution**: `counterexamplePlasticStrain` is the exact root of
`flowLawResidual` for pure FCC aluminum at $\Delta t = 10^{-3}$, $\boldsymbol{\varepsilon}_s^p = 0$,
and $\xi^\alpha = \xi_0$. -/
theorem counterexample_flowLawResidual_eq_zero :
    flowLawResidual aluminumElasticityMatrix fccVoigtFlowVector
      (fun _ ↦ aluminumGammaDot0) (fun _ ↦ aluminumXi0) aluminumN (1 / 1000)
      counterexampleTotalStrain 0 counterexamplePlasticStrain = 0 := by
  have hbox : ∀ α : Fin 12, 31 * 10 ^ 6 ≤ aluminumXi0 ∧ aluminumXi0 ≤ 32 * 10 ^ 6 := fun _ ↦ by
    rw [aluminumXi0_eq]; norm_num
  exact (flow_and_neg_trial_of_mem_box hbox).1

/-- **Multi-slip counterexample to un-summed trial work nonnegativity (decoupled flow law)**:
on pure FCC aluminum with $\Delta t = 10^{-3}$, $\boldsymbol{\varepsilon}_s^p = 0$, and
$\xi^\alpha = \xi_0$, the unique backward-Euler flow-law solution `counterexamplePlasticStrain`
satisfies $\tau_6^\star \Delta\gamma^6 < 0$ on the seventh FCC slip system ($\alpha = 6$). -/
theorem counterexample_trialShearStress_mul_slipIncrement_neg :
    ∃ τStar Δγ : ℝ,
      τStar =
        trialShearStress aluminumElasticityMatrix fccVoigtFlowVector counterexampleTotalStrain 0 6 ∧
      Δγ =
        slipIncrement aluminumElasticityMatrix fccVoigtFlowVector
          (fun _ ↦ aluminumGammaDot0) (fun _ ↦ aluminumXi0) aluminumN (1 / 1000)
          counterexampleTotalStrain counterexamplePlasticStrain 6 ∧
      τStar * Δγ < 0 := by
  have hbox : ∀ α : Fin 12, 31 * 10 ^ 6 ≤ aluminumXi0 ∧ aluminumXi0 ≤ 32 * 10 ^ 6 := fun _ ↦ by
    rw [aluminumXi0_eq]; norm_num
  exact ⟨_, _, rfl, rfl, (flow_and_neg_trial_of_mem_box hbox).2.2⟩

/-! ### 3. Full Coupled Flow-and-Hardening Counterexample on Pure FCC Aluminum -/

private lemma abs_pow_sub_pow_le {u v R : ℝ} (hu0 : 0 ≤ u) (hv0 : 0 ≤ v)
    (huR : u ≤ R) (hvR : v ≤ R) :
    ∀ k : ℕ, |u ^ (k + 1) - v ^ (k + 1)| ≤ ((k : ℝ) + 1) * R ^ k * |u - v|
  | 0 => by simp
  | k + 1 => by
    have hR0 : 0 ≤ R := hu0.trans huR
    have hsplit : u ^ (k + 2) - v ^ (k + 2) =
        u * (u ^ (k + 1) - v ^ (k + 1)) + (u - v) * v ^ (k + 1) := by ring
    rw [hsplit]
    calc |u * (u ^ (k + 1) - v ^ (k + 1)) + (u - v) * v ^ (k + 1)|
        ≤ |u * (u ^ (k + 1) - v ^ (k + 1))| + |(u - v) * v ^ (k + 1)| := abs_add_le _ _
      _ = u * |u ^ (k + 1) - v ^ (k + 1)| + |u - v| * v ^ (k + 1) := by
          rw [abs_mul, abs_mul, abs_of_nonneg hu0, abs_of_nonneg (pow_nonneg hv0 _)]
      _ ≤ R * (((k : ℝ) + 1) * R ^ k * |u - v|) + |u - v| * R ^ (k + 1) := by
          refine add_le_add (mul_le_mul huR (abs_pow_sub_pow_le hu0 hv0 huR hvR k)
            (abs_nonneg _) hR0) ?_
          exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hv0 hvR (k + 1)) (abs_nonneg _)
      _ = (((k + 1 : ℕ) : ℝ) + 1) * R ^ (k + 1) * |u - v| := by push_cast; ring

private lemma scalar_saturation_term_lipschitz {r x y : ℝ} (hr : 0 ≤ r)
    (hx : 31 * 10 ^ 6 ≤ x ∧ x ≤ 32 * 10 ^ 6)
    (hy : 31 * 10 ^ 6 ≤ y ∧ y ≤ 32 * 10 ^ 6) :
    |((r * (31 * 10 ^ 6)) / x) ^ 30 * (1 - x / (63 * 10 ^ 6)) -
        ((r * (31 * 10 ^ 6)) / y) ^ 30 * (1 - y / (63 * 10 ^ 6))| ≤
      (r ^ 30 / 10 ^ 6) * |x - y| := by
  have hx_pos : 0 < x := by linarith [hx.1]
  have hy_pos : 0 < y := by linarith [hy.1]
  set u := (r * (31 * 10 ^ 6)) / x
  set v := (r * (31 * 10 ^ 6)) / y
  set gx := 1 - x / (63 * 10 ^ 6)
  set gy := 1 - y / (63 * 10 ^ 6)
  have hu0 : 0 ≤ u := div_nonneg (by positivity) hx_pos.le
  have hv0 : 0 ≤ v := div_nonneg (by positivity) hy_pos.le
  have huR : u ≤ r := (div_le_iff₀ hx_pos).mpr (by nlinarith [hx.1])
  have hvR : v ≤ r := (div_le_iff₀ hy_pos).mpr (by nlinarith [hy.1])
  have hxy_ge : (31 * 10 ^ 6 : ℝ) ^ 2 ≤ x * y := by nlinarith [hx.1, hy.1]
  have huv_diff : |u - v| ≤ (r / (31 * 10 ^ 6)) * |x - y| := by
    have heq : u - v = (r * (31 * 10 ^ 6)) * ((y - x) / (x * y)) := by
      dsimp only [u, v]
      field_simp [hx_pos.ne', hy_pos.ne']
    rw [heq, abs_mul, abs_of_nonneg (by positivity : 0 ≤ r * (31 * 10 ^ 6)), abs_div,
      abs_sub_comm, abs_of_pos (mul_pos hx_pos hy_pos)]
    have hdiv_le : |x - y| / (x * y) ≤ |x - y| / (31 * 10 ^ 6 : ℝ) ^ 2 :=
      div_le_div_of_nonneg_left (abs_nonneg _) (by norm_num) hxy_ge
    calc (r * (31 * 10 ^ 6)) * (|x - y| / (x * y))
        ≤ (r * (31 * 10 ^ 6)) * (|x - y| / (31 * 10 ^ 6 : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_left hdiv_le (by positivity)
      _ = (r / (31 * 10 ^ 6)) * |x - y| := by ring
  have hpow_diff : |u ^ 30 - v ^ 30| ≤ (30 * r ^ 30 / (31 * 10 ^ 6)) * |x - y| := by
    calc |u ^ 30 - v ^ 30|
        ≤ ((29 : ℝ) + 1) * r ^ 29 * |u - v| := abs_pow_sub_pow_le hu0 hv0 huR hvR 29
      _ ≤ 30 * r ^ 29 * ((r / (31 * 10 ^ 6)) * |x - y|) := by
          have : (0 : ℝ) ≤ 30 * r ^ 29 := by positivity
          nlinarith
      _ = (30 * r ^ 30 / (31 * 10 ^ 6)) * |x - y| := by ring
  have hgx_abs : |gx| ≤ 1 := by
    rw [abs_of_nonneg (by dsimp only [gx]; linarith [hx.2])]
    dsimp only [gx]; linarith [hx.1]
  have hg_diff : |gx - gy| ≤ |x - y| / (31 * 10 ^ 6) := by
    have hg_eq : gx - gy = (y - x) / (63 * 10 ^ 6) := by dsimp only [gx, gy]; ring
    rw [hg_eq, abs_div, abs_sub_comm, abs_of_pos (by norm_num : (0 : ℝ) < 63 * 10 ^ 6)]
    exact div_le_div_of_nonneg_left (abs_nonneg _) (by norm_num) (by norm_num)
  have hv30_le : v ^ 30 ≤ r ^ 30 := pow_le_pow_left₀ hv0 hvR 30
  have hprod_split : u ^ 30 * gx - v ^ 30 * gy = (u ^ 30 - v ^ 30) * gx + v ^ 30 * (gx - gy) := by
    ring
  rw [hprod_split]
  calc |(u ^ 30 - v ^ 30) * gx + v ^ 30 * (gx - gy)|
      ≤ |(u ^ 30 - v ^ 30) * gx| + |v ^ 30 * (gx - gy)| := abs_add_le _ _
    _ = |u ^ 30 - v ^ 30| * |gx| + v ^ 30 * |gx - gy| := by
        rw [abs_mul, abs_mul, abs_of_nonneg (pow_nonneg hv0 30)]
    _ ≤ (30 * r ^ 30 / (31 * 10 ^ 6)) * |x - y| * 1 +
          r ^ 30 * (|x - y| / (31 * 10 ^ 6)) := by
        refine add_le_add
          (mul_le_mul hpow_diff hgx_abs (abs_nonneg _) (by positivity))
          (mul_le_mul hv30_le hg_diff (abs_nonneg _) (by positivity))
    _ = (r ^ 30 / 10 ^ 6) * |x - y| := by ring

private noncomputable def coupledHardeningMap (ξ : Fin 12 → ℝ) : Fin 12 → ℝ :=
  fun α ↦ aluminumXi0 + aluminumH0 * ∑ β : Fin 12,
    |ceSlipOf ξ β| * (1 - ξ β / aluminumXiInf) * latentHardeningMatrix aluminumQ 12 α β

private lemma exists_coupled_fixedPoint_in_box :
    ∃ ξNext : Fin 12 → ℝ,
      (∀ α, 31 * 10 ^ 6 ≤ ξNext α ∧ ξNext α ≤ 32 * 10 ^ 6) ∧
      coupledHardeningMap ξNext = ξNext := by
  let lo : Fin 12 → ℝ := fun _ ↦ 31 * 10 ^ 6
  let hi : Fin 12 → ℝ := fun _ ↦ 32 * 10 ^ 6
  let s : Set (Fin 12 → ℝ) := Set.Icc lo hi
  have hs_mem : ∀ {x : Fin 12 → ℝ}, x ∈ s ↔ ∀ α, 31 * 10 ^ 6 ≤ x α ∧ x α ≤ 32 * 10 ^ 6 := by
    intro x
    simp [s, Set.mem_Icc, Pi.le_def, lo, hi, forall_and]
  have hs_maps : Set.MapsTo coupledHardeningMap s s := by
    intro ξ hξ_mem
    have hξ := hs_mem.mp hξ_mem
    obtain ⟨_, _, h0_le, hother_le⟩ := ceSlipOf_bounds_of_mem_box hξ
    rw [hs_mem]
    intro α
    have hlat : ∀ β : Fin 12,
        0 ≤ latentHardeningMatrix aluminumQ 12 α β ∧
          latentHardeningMatrix aluminumQ 12 α β ≤ 14 / 10 := fun β ↦ by
      rw [latentHardeningMatrix_apply, aluminumQ_eq]
      split_ifs <;> constructor <;> norm_num
    have hsat : ∀ β : Fin 12,
        0 ≤ 1 - ξ β / aluminumXiInf ∧ 1 - ξ β / aluminumXiInf ≤ 1 := fun β ↦ by
      rw [aluminumXiInf_eq]
      exact ⟨by linarith [(hξ β).2], by linarith [(hξ β).1]⟩
    have hsum_nn : 0 ≤ ∑ β : Fin 12,
        |ceSlipOf ξ β| * (1 - ξ β / aluminumXiInf) * latentHardeningMatrix aluminumQ 12 α β := by
      refine Finset.sum_nonneg fun β _ ↦ ?_
      exact mul_nonneg (mul_nonneg (abs_nonneg _) (hsat β).1) (hlat β).1
    have hsum_le : (∑ β : Fin 12,
        |ceSlipOf ξ β| * (1 - ξ β / aluminumXiInf) * latentHardeningMatrix aluminumQ 12 α β) ≤
          (14 / 10) * (2631 / 10 ^ 6) := by
      have h1 : (∑ β : Fin 12,
          |ceSlipOf ξ β| * (1 - ξ β / aluminumXiInf) * latentHardeningMatrix aluminumQ 12 α β) ≤
          ∑ β : Fin 12, (14 / 10 : ℝ) * |ceSlipOf ξ β| := by
        refine Finset.sum_le_sum fun β _ ↦ ?_
        have hprod1 : (1 - ξ β / aluminumXiInf) * latentHardeningMatrix aluminumQ 12 α β ≤
            14 / 10 := by nlinarith [(hsat β).1, (hsat β).2, (hlat β).1, (hlat β).2]
        nlinarith [abs_nonneg (ceSlipOf ξ β)]
      have h2 : (∑ β : Fin 12, (14 / 10 : ℝ) * |ceSlipOf ξ β|) =
          (14 / 10 : ℝ) *
            (|ceSlipOf ξ 0| + ∑ β ∈ Finset.univ.erase (0 : Fin 12), |ceSlipOf ξ β|) := by
        rw [← Finset.mul_sum, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : Fin 12))]
      have h3 : (∑ β ∈ Finset.univ.erase (0 : Fin 12), |ceSlipOf ξ β|) ≤ 11 / 10 ^ 6 := by
        calc (∑ β ∈ Finset.univ.erase (0 : Fin 12), |ceSlipOf ξ β|)
            ≤ ∑ _β ∈ Finset.univ.erase (0 : Fin 12), (1 / 10 ^ 6 : ℝ) :=
              Finset.sum_le_sum fun β hβ ↦ hother_le β (Finset.mem_erase.mp hβ).1
          _ = 11 / 10 ^ 6 := by norm_num
      linarith
    dsimp only [coupledHardeningMap]
    rw [aluminumXi0_eq, aluminumH0_eq]
    exact ⟨by linarith, by linarith⟩
  have hcontract : ContractingWith (1 / 2 : NNReal)
      (hs_maps.restrict coupledHardeningMap s s) := by
    refine ⟨by norm_num, lipschitzWith_iff_dist_le_mul.mpr fun x y ↦ ?_⟩
    have hx := hs_mem.mp x.2
    have hy := hs_mem.mp y.2
    have hx_pos : ∀ β, 0 < x.1 β := fun β ↦ by linarith [(hx β).1]
    have hy_pos : ∀ β, 0 < y.1 β := fun β ↦ by linarith [(hy β).1]
    change dist (coupledHardeningMap x.1) (coupledHardeningMap y.1) ≤
      ((1 / 2 : NNReal) : ℝ) * dist x.1 y.1
    push_cast
    rw [dist_pi_le_iff (by positivity)]
    intro α
    rw [Real.dist_eq]
    have hdiff_eq : coupledHardeningMap x.1 α - coupledHardeningMap y.1 α =
        ∑ β : Fin 12, (aluminumH0 * latentHardeningMatrix aluminumQ 12 α β) *
          (|ceSlipOf x.1 β| * (1 - x.1 β / aluminumXiInf) -
            |ceSlipOf y.1 β| * (1 - y.1 β / aluminumXiInf)) := by
      dsimp only [coupledHardeningMap]
      rw [add_sub_add_left_eq_sub, ← mul_sub, ← Finset.sum_sub_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun β _ ↦ ?_
      ring
    rw [hdiff_eq]
    have hterm_lip : ∀ β : Fin 12,
        |(aluminumH0 * latentHardeningMatrix aluminumQ 12 α β) *
          (|ceSlipOf x.1 β| * (1 - x.1 β / aluminumXiInf) -
            |ceSlipOf y.1 β| * (1 - y.1 β / aluminumXiInf))| ≤
          ((105 / 10 ^ 6 : ℝ) * |counterexampleShearCoeff β / 10| ^ 30) * dist x.1 y.1 := by
      intro β
      have hlat_abs : |aluminumH0 * latentHardeningMatrix aluminumQ 12 α β| ≤ 105 * 10 ^ 6 := by
        rw [aluminumH0_eq, latentHardeningMatrix_apply, aluminumQ_eq]
        split_ifs <;> norm_num
      have hinner : |(|ceSlipOf x.1 β| * (1 - x.1 β / aluminumXiInf) -
          |ceSlipOf y.1 β| * (1 - y.1 β / aluminumXiInf))| ≤
          (1 / 10 ^ 6 : ℝ) * (|counterexampleShearCoeff β / 10| ^ 30 / 10 ^ 6) *
            dist x.1 y.1 := by
        rw [ceSlipOf_abs_eq x.1 hx_pos β, ceSlipOf_abs_eq y.1 hy_pos β,
          aluminumXi0_eq, aluminumXiInf_eq]
        have hfactor : (1 / 10 ^ 6 : ℝ) *
              (|counterexampleShearCoeff β / 10| * (31 * 10 ^ 6) / x.1 β) ^ 30 *
              (1 - x.1 β / (63 * 10 ^ 6)) -
            (1 / 10 ^ 6 : ℝ) *
              (|counterexampleShearCoeff β / 10| * (31 * 10 ^ 6) / y.1 β) ^ 30 *
              (1 - y.1 β / (63 * 10 ^ 6)) =
            (1 / 10 ^ 6 : ℝ) *
              (((|counterexampleShearCoeff β / 10| * (31 * 10 ^ 6)) / x.1 β) ^ 30 *
                  (1 - x.1 β / (63 * 10 ^ 6)) -
                ((|counterexampleShearCoeff β / 10| * (31 * 10 ^ 6)) / y.1 β) ^ 30 *
                  (1 - y.1 β / (63 * 10 ^ 6))) := by ring
        rw [hfactor, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 10 ^ 6)]
        have hsc := scalar_saturation_term_lipschitz (abs_nonneg (counterexampleShearCoeff β / 10))
          (hx β) (hy β)
        have hcoord : |x.1 β - y.1 β| ≤ dist x.1 y.1 := by
          simpa only [Real.dist_eq] using dist_le_pi_dist x.1 y.1 β
        have hsc' : ((|counterexampleShearCoeff β / 10| ^ 30 / 10 ^ 6) * |x.1 β - y.1 β|) ≤
            (|counterexampleShearCoeff β / 10| ^ 30 / 10 ^ 6) * dist x.1 y.1 :=
          mul_le_mul_of_nonneg_left hcoord (by positivity)
        linarith
      rw [abs_mul]
      calc |aluminumH0 * latentHardeningMatrix aluminumQ 12 α β| *
            |(|ceSlipOf x.1 β| * (1 - x.1 β / aluminumXiInf) -
              |ceSlipOf y.1 β| * (1 - y.1 β / aluminumXiInf))|
          ≤ (105 * 10 ^ 6 : ℝ) *
              ((1 / 10 ^ 6 : ℝ) * (|counterexampleShearCoeff β / 10| ^ 30 / 10 ^ 6) *
                dist x.1 y.1) :=
            mul_le_mul hlat_abs hinner (abs_nonneg _) (by norm_num)
        _ = ((105 / 10 ^ 6 : ℝ) * |counterexampleShearCoeff β / 10| ^ 30) * dist x.1 y.1 := by ring
    have hcoeff_sum : (∑ β : Fin 12,
        (105 / 10 ^ 6 : ℝ) * |counterexampleShearCoeff β / 10| ^ 30) ≤ 1 / 2 := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : Fin 12))]
      have hc0 : (105 / 10 ^ 6 : ℝ) * |counterexampleShearCoeff 0 / 10| ^ 30 ≤ 28 / 100 := by
        have h0 : |counterexampleShearCoeff 0 / 10| = 13 / 10 := by
          norm_num [counterexampleShearCoeff]
        rw [h0]
        norm_num
      have hcrest : (∑ β ∈ Finset.univ.erase (0 : Fin 12),
          (105 / 10 ^ 6 : ℝ) * |counterexampleShearCoeff β / 10| ^ 30) ≤ 11 * (105 / 10 ^ 6) := by
        calc (∑ β ∈ Finset.univ.erase (0 : Fin 12),
              (105 / 10 ^ 6 : ℝ) * |counterexampleShearCoeff β / 10| ^ 30)
            ≤ ∑ _β ∈ Finset.univ.erase (0 : Fin 12), (105 / 10 ^ 6 : ℝ) := by
              refine Finset.sum_le_sum fun β hβ ↦ ?_
              have hβ0 : β ≠ 0 := (Finset.mem_erase.mp hβ).1
              have hle1 : |counterexampleShearCoeff β / 10| ≤ 1 := by
                fin_cases β <;> simp_all [counterexampleShearCoeff] <;> norm_num
              have hp1 : |counterexampleShearCoeff β / 10| ^ 30 ≤ 1 :=
                pow_le_one₀ (abs_nonneg _) hle1
              linarith
          _ = 11 * (105 / 10 ^ 6) := by norm_num
      linarith
    calc |∑ β : Fin 12, (aluminumH0 * latentHardeningMatrix aluminumQ 12 α β) *
          (|ceSlipOf x.1 β| * (1 - x.1 β / aluminumXiInf) -
            |ceSlipOf y.1 β| * (1 - y.1 β / aluminumXiInf))|
        ≤ ∑ β : Fin 12, |(aluminumH0 * latentHardeningMatrix aluminumQ 12 α β) *
            (|ceSlipOf x.1 β| * (1 - x.1 β / aluminumXiInf) -
              |ceSlipOf y.1 β| * (1 - y.1 β / aluminumXiInf))| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ β : Fin 12,
            ((105 / 10 ^ 6 : ℝ) * |counterexampleShearCoeff β / 10| ^ 30) * dist x.1 y.1 :=
          Finset.sum_le_sum fun β _ ↦ hterm_lip β
      _ = (∑ β : Fin 12, (105 / 10 ^ 6 : ℝ) * |counterexampleShearCoeff β / 10| ^ 30) *
            dist x.1 y.1 := (Finset.sum_mul _ _ _).symm
      _ ≤ (1 / 2 : ℝ) * dist x.1 y.1 :=
          mul_le_mul_of_nonneg_right hcoeff_sum dist_nonneg
  have hlo_mem : lo ∈ s := hs_mem.mpr fun _ ↦ ⟨le_rfl, by norm_num⟩
  obtain ⟨ξNext, hξNext_mem, hfix, _, _⟩ :=
    hcontract.exists_fixedPoint' isClosed_Icc.isComplete hs_maps hlo_mem (edist_ne_top _ _)
  exact ⟨ξNext, hs_mem.mp hξNext_mem, hfix⟩

/-- **Full coupled FCC aluminum counterexample to un-summed trial work nonnegativity**:
starting from the pure-aluminum initial conditions $\boldsymbol{\varepsilon}_s^p = 0$ and
$\xi_s^\alpha = \xi_0$ with $\Delta t = 10^{-3}$ and saturation hardening parameters
$(h_0, q, \xi_\infty)$, there exists a total strain $\boldsymbol{\varepsilon}$ and a simultaneous
solution $(\boldsymbol{\varepsilon}_{s+1}^p, \boldsymbol{\xi}_{s+1})$ with $\xi_{s+1}^\alpha > 0$
of both the backward-Euler flow law (`flowLawResidual = 0`) and the backward-Euler saturation
hardening system (`hardeningResidual = 0`) for which $\tau_\alpha^\star \Delta\gamma^\alpha < 0$ on
some slip system $\alpha$. -/
theorem exists_coupled_aluminum_trialShearStress_mul_slipIncrement_neg :
    ∃ (ε εp : Fin 6 → ℝ) (ξNext : Fin 12 → ℝ),
      (∀ α, 0 < ξNext α) ∧
      flowLawResidual aluminumElasticityMatrix fccVoigtFlowVector
        (fun _ ↦ aluminumGammaDot0) ξNext aluminumN (1 / 1000) ε 0 εp = 0 ∧
      hardeningResidual aluminumH0 aluminumQ (fun _ ↦ aluminumXi0) (fun _ ↦ aluminumXiInf)
        (slipIncrement aluminumElasticityMatrix fccVoigtFlowVector
          (fun _ ↦ aluminumGammaDot0) ξNext aluminumN (1 / 1000) ε εp) ξNext = 0 ∧
      ∃ α : Fin 12,
        trialShearStress aluminumElasticityMatrix fccVoigtFlowVector ε 0 α *
          slipIncrement aluminumElasticityMatrix fccVoigtFlowVector
            (fun _ ↦ aluminumGammaDot0) ξNext aluminumN (1 / 1000) ε εp α < 0 := by
  obtain ⟨ξNext, hbox, hfix⟩ := exists_coupled_fixedPoint_in_box
  let εp : Fin 6 → ℝ := ∑ α : Fin 12, ceSlipOf ξNext α • fccVoigtFlowVector α
  let ε : Fin 6 → ℝ := counterexampleElasticStrain + εp
  obtain ⟨hflow, hslip, hneg⟩ := flow_and_neg_trial_of_mem_box hbox
  have hξ_pos : ∀ α, 0 < ξNext α := fun α ↦ by linarith [(hbox α).1]
  have hhard : hardeningResidual aluminumH0 aluminumQ (fun _ ↦ aluminumXi0)
      (fun _ ↦ aluminumXiInf)
      (slipIncrement aluminumElasticityMatrix fccVoigtFlowVector
        (fun _ ↦ aluminumGammaDot0) ξNext aluminumN (1 / 1000) ε εp) ξNext = 0 := by
    rw [hslip, hardeningResidual_eq_zero_iff]
    intro α
    exact (congrFun hfix α).symm
  exact ⟨ε, εp, ξNext, hξ_pos, hflow, hhard, 6, hneg⟩

/-- **Staggered fixed-point form of the coupled aluminum counterexample**: the coupled pure-aluminum
counterexample witness $(\boldsymbol{\varepsilon}, \boldsymbol{\xi}_{s+1})$ is simultaneously an
exact fixed point of the staggered constitutive operator `staggeredOp` on pure aluminum with
strictly negative un-summed trial work $\tau_6^\star \Delta\gamma^6 < 0$. -/
theorem exists_staggeredOp_fixedPoint_aluminum_trialShearStress_neg :
    ∃ (ε : Fin 6 → ℝ) (ξNext : Fin 12 → ℝ),
      (∀ α, 0 < ξNext α) ∧
      staggeredOp
        (flowLawSolverMap aluminumElasticityMatrix fccVoigtFlowVector
          (fun _ ↦ aluminumGammaDot0) aluminumN (1 / 1000) ε 0)
        (hardeningSolverMap aluminumH0 aluminumQ (fun _ ↦ aluminumXi0) (fun _ ↦ aluminumXiInf))
        ξNext = ξNext ∧
      trialShearStress aluminumElasticityMatrix fccVoigtFlowVector ε 0 6 *
        flowLawSolverMap aluminumElasticityMatrix fccVoigtFlowVector
          (fun _ ↦ aluminumGammaDot0) aluminumN (1 / 1000) ε 0 ξNext 6 < 0 := by
  obtain ⟨ξNext, hbox, hfix⟩ := exists_coupled_fixedPoint_in_box
  let εp : Fin 6 → ℝ := ∑ α : Fin 12, ceSlipOf ξNext α • fccVoigtFlowVector α
  let ε : Fin 6 → ℝ := counterexampleElasticStrain + εp
  obtain ⟨hflow, hslip, hneg⟩ := flow_and_neg_trial_of_mem_box hbox
  obtain ⟨_, _, h0_le, hother_le⟩ := ceSlipOf_bounds_of_mem_box hbox
  have hξ_pos : ∀ α, 0 < ξNext α := fun α ↦ by linarith [(hbox α).1]
  have hγ : ∀ _ : Fin 12, 0 ≤ aluminumGammaDot0 := fun _ ↦ by
    rw [aluminumGammaDot0_eq]; norm_num
  have hn : 1 ≤ aluminumN := by rw [aluminumN_eq]; norm_num
  have hεp_eq : εp = flowLawPlasticStrain aluminumElasticityMatrix fccVoigtFlowVector
      (fun _ ↦ aluminumGammaDot0) aluminumN (1 / 1000) ε 0 ξNext :=
    flowLawPlasticStrain_eq aluminumElasticityMatrix fccVoigtFlowVector
      (fun _ ↦ aluminumGammaDot0) ξNext aluminumN (1 / 1000) ε 0 εp
      aluminumElasticityMatrix_posDef (by norm_num) hγ hξ_pos hn hflow
  have hsolver_eq : flowLawSolverMap aluminumElasticityMatrix fccVoigtFlowVector
      (fun _ ↦ aluminumGammaDot0) aluminumN (1 / 1000) ε 0 ξNext = ceSlipOf ξNext := by
    ext α
    rw [flowLawSolverMap_apply, ← hεp_eq, hslip]
  have hd : ∀ γ : Fin 12, 0 ≤ aluminumH0 *
      |flowLawSolverMap aluminumElasticityMatrix fccVoigtFlowVector
        (fun _ ↦ aluminumGammaDot0) aluminumN (1 / 1000) ε 0 ξNext γ| / aluminumXiInf := fun _ ↦ by
    rw [aluminumH0_eq, aluminumXiInf_eq]
    positivity
  have hμ : ∀ γ : Fin 12, 0 < 1 + (1 - aluminumQ) *
      (aluminumH0 * |flowLawSolverMap aluminumElasticityMatrix fccVoigtFlowVector
        (fun _ ↦ aluminumGammaDot0) aluminumN (1 / 1000) ε 0 ξNext γ| / aluminumXiInf) := by
    intro γ
    apply hardeningMatrix_mu_pos_aluminum
    rw [hsolver_eq, aluminumH0_eq, aluminumXiInf_eq]
    by_cases hγ0 : γ = 0
    · subst hγ0; linarith
    · have := hother_le γ hγ0; linarith
  have hhard : hardeningResidual aluminumH0 aluminumQ (fun _ ↦ aluminumXi0)
      (fun _ ↦ aluminumXiInf)
      (fun α ↦ slipIncrement aluminumElasticityMatrix fccVoigtFlowVector
        (fun _ ↦ aluminumGammaDot0) ξNext aluminumN (1 / 1000) ε εp α) ξNext = 0 := by
    have hslip_eta : (fun α ↦ slipIncrement aluminumElasticityMatrix fccVoigtFlowVector
        (fun _ ↦ aluminumGammaDot0) ξNext aluminumN (1 / 1000) ε εp α) = ceSlipOf ξNext := hslip
    rw [hslip_eta, hardeningResidual_eq_zero_iff]
    intro α
    exact (congrFun hfix α).symm
  have hstag_res : staggeredResidual
      (staggeredOp
        (flowLawSolverMap aluminumElasticityMatrix fccVoigtFlowVector
          (fun _ ↦ aluminumGammaDot0) aluminumN (1 / 1000) ε 0)
        (hardeningSolverMap aluminumH0 aluminumQ (fun _ ↦ aluminumXi0) (fun _ ↦ aluminumXiInf)))
      ξNext = 0 :=
    (staggeredResidual_coupledSystem_iff aluminumElasticityMatrix fccVoigtFlowVector
      (fun _ ↦ aluminumGammaDot0) aluminumN (1 / 1000) ε 0 aluminumH0 aluminumQ
      (fun _ ↦ aluminumXi0) (fun _ ↦ aluminumXiInf) ξNext aluminumElasticityMatrix_posDef
      (by norm_num) hγ hξ_pos hn (by rw [aluminumQ_eq]; norm_num) hd hμ).mpr
      ⟨εp, hflow, hhard⟩
  refine ⟨ε, ξNext, hξ_pos, (staggeredResidual_eq_zero_iff _ ξNext).mp hstag_res, ?_⟩
  rw [flowLawSolverMap_apply, ← hεp_eq]
  exact hneg

/-! ### 4. Scalar $[2/2]$ Padé Hencky Error Sign Discrepancy -/

/-- At $e = 1/4$, the un-negated printed 1D Padé formula
$\frac{1}{2}|[2/2]_{\log}(2e) - \log(1 + 2e)|$ strictly exceeds $1/2$. -/
theorem printed_error1DPade22_exceeds_half_at_quarter :
    (1 / 2 : ℝ) <
      (1 / 2 : ℝ) * |Real.padeLog22 (2 * (1 / 4 : ℝ)) - Real.log (1 + 2 * (1 / 4 : ℝ))| := by
  have hp : Real.padeLog22 (2 * (1 / 4 : ℝ)) = -9 / 13 := by
    rw [Real.padeLog22_def]
    norm_num
  have h1p : (1 + 2 * (1 / 4 : ℝ)) = 3 / 2 := by norm_num
  have hlog_gt : (15 / 37 : ℝ) < Real.log (3 / 2) := by
    have hlt := Real.padeLog22AtOne_lt_log (by norm_num : (1 : ℝ) < 3 / 2)
    have hp1 : Real.padeLog22AtOne (3 / 2) = 15 / 37 := by
      rw [Real.padeLog22AtOne_def]
      norm_num
    linarith
  rw [hp, h1p, abs_of_neg (by linarith)]
  linarith

/-- At $e = 1/4$, the sign-consistent 1D $[2/2]$ Padé Hencky error `error1DPade22 (1 / 4)` is
strictly below $1/500$. -/
theorem error1DPade22_quarter_lt :
    error1DPade22 (1 / 4) < 1 / 500 := by
  rw [error1DPade22_eq_abs_henckyPade22_sub, Real.henckyPade22_eq_half_padeLog22AtOne]
  have h32 : (2 * (1 / 4 : ℝ) + 1) = 3 / 2 := by norm_num
  have h1p : (1 + 2 * (1 / 4 : ℝ)) = 3 / 2 := by norm_num
  rw [h32, h1p, ← mul_sub, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  have hlo := Real.padeLog22AtOne_lt_log (by norm_num : (1 : ℝ) < 3 / 2)
  have hhi := log_sub_padeLog22AtOne_le (by norm_num : (1 : ℝ) ≤ 3 / 2)
  rw [abs_of_neg (by linarith)]
  linarith

/-- Side-by-side comparison at $e = 1/4$ between the sign-consistent 1D $[2/2]$ Padé Hencky error
`error1DPade22`, the Kenney–Laub upper bound, and the un-negated printed formula. -/
theorem printed_vs_repaired_error1DPade22_at_quarter :
    let e : ℝ := 1 / 4
    error1DPade22 e < 1 / 500 ∧
      error1DPade22 e ≤ (1 / 2 : ℝ) * (Real.padeLog22 (2 * |e|) - Real.log (1 - 2 * |e|)) ∧
      (1 / 2 : ℝ) * (Real.padeLog22 (2 * |e|) - Real.log (1 - 2 * |e|)) <
        (1 / 2 : ℝ) * |Real.padeLog22 (2 * e) - Real.log (1 + 2 * e)| ∧
      (1 / 2 : ℝ) < (1 / 2 : ℝ) * |Real.padeLog22 (2 * e) - Real.log (1 + 2 * e)| :=
  ⟨error1DPade22_quarter_lt, error1DPade22_le (by norm_num),
    unrepaired_error1DPade22_exceeds_bound, printed_error1DPade22_exceeds_half_at_quarter⟩

end Papers.arxiv_2401_15962.CrystalPlasticity
