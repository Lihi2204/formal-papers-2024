module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammadali Mohammadi, Zahra Mobini, Hien
   Quoc Ngo, Michail Matthaiou, "Next Generation Multiple Access with Cell-Free Massive MIMO",
   arXiv:2408.14598 (v1), https://arxiv.org/abs/2408.14598. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
import TauCeti.Analysis.Matrix.PosSemidef.Determinant
import Mathlib.Tactic

/-!
# Multi-Antenna UE Processing, Power Control, and Energy Efficiency

This module formalizes Section III.C (Multi-Antenna User Equipments, Equations 28–30) and
Section III.D (Downlink Power Control and Energy Efficiency Optimization, Equations 31–34) of
Mohammadali Mohammadi, Zahra Mobini, Hien Quoc Ngo, and Michail Matthaiou, *"Next Generation
Multiple Access with Cell-Free Massive MIMO"*, `arXiv:2408.14598v1`, under standard Lean axioms.

## Main declarations

- **Section III.C (Multi-Antenna UE Uplink Processing, Eqs. 28–30)**:
  `SatisfiesUEMatrixPowerConstraint`, `ulMultiAntennaReceivedSignal`,
  `ulMultiAntennaLevel4Estimate_eq_decomp`, `ulMultiAntennaLevel4D`, `ulMultiAntennaLevel4Sigma`,
  `ulMultiAntennaLevel4Sigma_posDef`, `ulMultiAntennaCMMSE`, `ulMultiAntennaCMMSE_normal_posDef`,
  `ulMultiAntennaLevel4InstantaneousSE`, `ulMultiAntennaLevel4InstantaneousSE_nonneg`,
  `ulMultiAntennaLevel4InstantaneousSE_pos`, `ulMultiAntennaLMMSE`,
  `ulMultiAntennaLMMSE_normal_posDef`, `ulMultiAntennaOptimalLSFD`,
  `ulMultiAntennaOptimalLSFD_normal_posDef`, `ulMultiAntennaLevel3D`,
  `ulMultiAntennaLevel3Sigma`, `ulMultiAntennaLevel3SE`, `ulMultiAntennaLevel3SE_nonneg`,
  `ulMultiAntennaLevel3SE_pos`, `exists_multiAntennaUE_witness`.
- **Section III.D (Downlink Power Control & Energy Efficiency, Eqs. 31–34)**:
  `IsDLPowerControlFeasible`, `dlMaxMinUtility`, `dlMaxMinUtility_le`, `dlSumSEUtility`,
  `card_mul_dlMaxMinUtility_le_dlSumSEUtility`, `dlProportionalFairnessUtility`,
  `dlProportionalFairnessUtility_eq_logb_prod`, `apFronthaulPower`, `totalNetworkPower`,
  `totalEnergyEfficiency`, `totalEnergyEfficiency_def`, `totalEnergyEfficiency_nonneg`,
  `totalEnergyEfficiency_pos`, `totalEnergyEfficiency_le_inv_sum_fronthaulTrafficPower`,
  `exists_dlPowerControl_feasible_witness`.

## Source correspondence and notation notes

- Section III.C multi-antenna UE processing (`Final_CameraReady.tex`, lines 1288–1328): Equations
  (28)–(30), together with the unnumbered C-MMSE, L-MMSE, and optimal LSFD combining expressions.
  Note that `Final_CameraReady.tex` prints `\mathbf{I}_N` in Eqs. (28) & (30) (specifically lines
  1301 and 1324) for the $L \times L$ identity `\mathbf{I}_L`, and `\sigma^2 \mathbf{I}_{ML}` in
  C-MMSE (line 1307) for `\sigma^2 \mathbf{I}_{MN}`; both are typed at exact dimension `ιL` and
  `ιMN`.
- Section III.D power control and energy efficiency (`Final_CameraReady.tex`, lines 1424–1495):
  Equations (31)–(34).
-/

public section

namespace Papers.arxiv_2408_14598

open scoped BigOperators Matrix ComplexOrder

/-! ## Section III.C: Multi-Antenna User Equipments ($L$ Antennas per UE) -/

/-- Per-UE transmit precoding matrix power constraint $\mathrm{tr}(\mathbf{P}_k \mathbf{P}_k^H)
\le p_k$ for an $L$-antenna UE. -/
def SatisfiesUEMatrixPowerConstraint {ιL : Type*} [Fintype ιL]
    (P_k : Matrix ιL ιL ℂ) (p_k : ℝ) : Prop :=
  (P_k * P_k.conjTranspose).trace.re ≤ p_k

/-- Definitional characterization of `SatisfiesUEMatrixPowerConstraint`. -/
theorem satisfiesUEMatrixPowerConstraint_iff {ιL : Type*} [Fintype ιL]
    (P_k : Matrix ιL ιL ℂ) (p_k : ℝ) :
    SatisfiesUEMatrixPowerConstraint P_k p_k ↔ (P_k * P_k.conjTranspose).trace.re ≤ p_k :=
  Iff.rfl

/-- Collective uplink received signal vector
$\mathbf{y} = \sum_{k=1}^K \mathbf{H}_k \mathbf{P}_k \mathbf{x}_k + \mathbf{n} \in
\mathbb{C}^{MN}$ at the CPU for multi-antenna UEs. -/
def ulMultiAntennaReceivedSignal {ιK ιMN ιL : Type*} [Fintype ιK] [Fintype ιL]
    (H : ιK → Matrix ιMN ιL ℂ) (P : ιK → Matrix ιL ιL ℂ)
    (x : ιK → ιL → ℂ) (n : ιMN → ℂ) : ιMN → ℂ :=
  (∑ k : ιK, (H k * P k).mulVec (x k)) + n

/-- Exact signal-plus-interference-plus-noise decomposition of the Level 4 linear estimate
$\hat{\mathbf{x}}_k = \mathbf{V}_k^H \mathbf{y}$ applied to `ulMultiAntennaReceivedSignal`. -/
theorem ulMultiAntennaLevel4Estimate_eq_decomp {ιK ιMN ιL : Type*}
    [Fintype ιK] [Fintype ιMN] [Fintype ιL] [DecidableEq ιK]
    (V_k : Matrix ιMN ιL ℂ) (H : ιK → Matrix ιMN ιL ℂ)
    (P : ιK → Matrix ιL ιL ℂ) (x : ιK → ιL → ℂ) (n : ιMN → ℂ) (k : ιK) :
    V_k.conjTranspose *ᵥ ulMultiAntennaReceivedSignal H P x n =
      (V_k.conjTranspose * H k * P k) *ᵥ x k +
        (∑ l ∈ Finset.univ.erase k, (V_k.conjTranspose * H l * P l) *ᵥ x l) +
        V_k.conjTranspose *ᵥ n := by
  unfold ulMultiAntennaReceivedSignal
  rw [Matrix.mulVec_add, Matrix.mulVec_sum]
  have hterm : ∀ l : ιK,
      V_k.conjTranspose *ᵥ ((H l * P l) *ᵥ x l) =
        (V_k.conjTranspose * H l * P l) *ᵥ x l := fun l => by
    rw [Matrix.mulVec_mulVec, Matrix.mul_assoc]
  simp_rw [hterm]
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k)]

/-- Level 4 effective desired channel matrix
$\mathbf{D}_{k, (4)} = \mathbf{V}_k^H \hat{\mathbf{H}}_k \mathbf{P}_k \in \mathbb{C}^{L \times L}$
for multi-antenna UE $k$. -/
def ulMultiAntennaLevel4D {ιMN ιL : Type*} [Fintype ιMN] [Fintype ιL]
    (V_k H_hat_k : Matrix ιMN ιL ℂ) (P_k : Matrix ιL ιL ℂ) : Matrix ιL ιL ℂ :=
  V_k.conjTranspose * H_hat_k * P_k

/-- Level 4 effective interference-plus-noise covariance matrix
$\boldsymbol{\Sigma}_{k, (4)} = \mathbf{V}_k^H \left(\sum_{\ell \neq k} \hat{\mathbf{H}}_\ell
\bar{\mathbf{P}}_\ell \hat{\mathbf{H}}_\ell^H + \sum_{\ell=1}^K \mathbf{C}_\ell +
\sigma_n^2 \mathbf{I}_{MN}\right) \mathbf{V}_k \in \mathbb{C}^{L \times L}$ for multi-antenna
UE $k$. -/
noncomputable def ulMultiAntennaLevel4Sigma {ιK ιMN ιL : Type*}
    [Fintype ιK] [Fintype ιMN] [Fintype ιL] [DecidableEq ιK] [DecidableEq ιMN]
    (sigma_n_sq : ℝ) (V_k : Matrix ιMN ιL ℂ)
    (H_hat : ιK → Matrix ιMN ιL ℂ) (P : ιK → Matrix ιL ιL ℂ)
    (C : ιK → Matrix ιMN ιMN ℂ) (k : ιK) : Matrix ιL ιL ℂ :=
  let P_bar : ιK → Matrix ιL ιL ℂ := fun l => P l * (P l).conjTranspose
  let M_inner : Matrix ιMN ιMN ℂ :=
    (∑ l ∈ Finset.univ.erase k, H_hat l * P_bar l * (H_hat l).conjTranspose) +
    (∑ l : ιK, C l) + ((sigma_n_sq : ℝ) : ℂ) • (1 : Matrix ιMN ιMN ℂ)
  V_k.conjTranspose * M_inner * V_k

/-- Positive definiteness of `ulMultiAntennaLevel4Sigma` whenever $\sigma_n^2 > 0$, every error
covariance $\mathbf{C}_\ell$ is positive semidefinite, and the combining matrix $\mathbf{V}_k$
has full column rank (`Function.Injective V_k.mulVec`). -/
theorem ulMultiAntennaLevel4Sigma_posDef {ιK ιMN ιL : Type*}
    [Fintype ιK] [Fintype ιMN] [Fintype ιL] [DecidableEq ιK] [DecidableEq ιMN]
    {sigma_n_sq : ℝ} (hσ : 0 < sigma_n_sq)
    {V_k : Matrix ιMN ιL ℂ} (hV : Function.Injective V_k.mulVec)
    (H_hat : ιK → Matrix ιMN ιL ℂ) (P : ιK → Matrix ιL ιL ℂ)
    {C : ιK → Matrix ιMN ιMN ℂ} (hC : ∀ l : ιK, (C l).PosSemidef) (k : ιK) :
    (ulMultiAntennaLevel4Sigma sigma_n_sq V_k H_hat P C k).PosDef := by
  unfold ulMultiAntennaLevel4Sigma
  have h1 : (∑ l ∈ Finset.univ.erase k,
      H_hat l * (P l * (P l).conjTranspose) * (H_hat l).conjTranspose).PosSemidef := by
    refine Matrix.posSemidef_sum _ fun l _ => ?_
    exact (Matrix.posSemidef_self_mul_conjTranspose (P l)).mul_mul_conjTranspose_same (H_hat l)
  have h2 : (∑ l : ιK, C l).PosSemidef := Matrix.posSemidef_sum _ fun l _ => hC l
  have h3 : (((sigma_n_sq : ℝ) : ℂ) • (1 : Matrix ιMN ιMN ℂ)).PosDef := by
    have hcoe : ((sigma_n_sq : ℂ) • (1 : Matrix ιMN ιMN ℂ)) =
        sigma_n_sq • (1 : Matrix ιMN ιMN ℂ) := by
      ext i j; simp [Complex.real_smul]
    rw [hcoe]
    exact (Matrix.PosDef.one : (1 : Matrix ιMN ιMN ℂ).PosDef).smul hσ
  exact (h3.posSemidef_add (h1.add h2)).conjTranspose_mul_mul_same hV

/-- Level 4 centralized MMSE combining matrix
$\mathbf{V}_k^{\mathtt{C-MMSE}} = \left(\sum_{\ell=1}^K (\hat{\mathbf{H}}_\ell
\bar{\mathbf{P}}_\ell \hat{\mathbf{H}}_\ell^H + \mathbf{C}_\ell) +
\sigma^2 \mathbf{I}_{MN}\right)^{-1} \hat{\mathbf{H}}_k \mathbf{P}_k$ for multi-antenna UE $k$. -/
noncomputable def ulMultiAntennaCMMSE {ιK ιMN ιL : Type*}
    [Fintype ιK] [Fintype ιMN] [Fintype ιL] [DecidableEq ιMN]
    (sigma_sq : ℝ) (H_hat : ιK → Matrix ιMN ιL ℂ)
    (P : ιK → Matrix ιL ιL ℂ) (C : ιK → Matrix ιMN ιMN ℂ) (k : ιK) : Matrix ιMN ιL ℂ :=
  let P_bar : ιK → Matrix ιL ιL ℂ := fun l => P l * (P l).conjTranspose
  ((∑ l : ιK, (H_hat l * P_bar l * (H_hat l).conjTranspose + C l)) +
    ((sigma_sq : ℝ) : ℂ) • (1 : Matrix ιMN ιMN ℂ))⁻¹ * H_hat k * P k

/-- Positive definiteness (and hence invertibility) of the normal matrix inverted in
`ulMultiAntennaCMMSE` whenever $\sigma^2 > 0$ and every $\mathbf{C}_\ell$ is positive
semidefinite. -/
theorem ulMultiAntennaCMMSE_normal_posDef {ιK ιMN ιL : Type*}
    [Fintype ιK] [Finite ιMN] [Fintype ιL] [DecidableEq ιMN]
    {sigma_sq : ℝ} (hσ : 0 < sigma_sq)
    (H_hat : ιK → Matrix ιMN ιL ℂ) (P : ιK → Matrix ιL ιL ℂ)
    {C : ιK → Matrix ιMN ιMN ℂ} (hC : ∀ l : ιK, (C l).PosSemidef) :
    ((∑ l : ιK, (H_hat l * (P l * (P l).conjTranspose) * (H_hat l).conjTranspose + C l)) +
      ((sigma_sq : ℝ) : ℂ) • (1 : Matrix ιMN ιMN ℂ)).PosDef := by
  have := Fintype.ofFinite ιMN
  have h1 : (∑ l : ιK,
      (H_hat l * (P l * (P l).conjTranspose) * (H_hat l).conjTranspose + C l)).PosSemidef := by
    refine Matrix.posSemidef_sum _ fun l _ => ?_
    exact ((Matrix.posSemidef_self_mul_conjTranspose (P l)).mul_mul_conjTranspose_same
      (H_hat l)).add (hC l)
  have h2 : (((sigma_sq : ℝ) : ℂ) • (1 : Matrix ιMN ιMN ℂ)).PosDef := by
    have hcoe : ((sigma_sq : ℂ) • (1 : Matrix ιMN ιMN ℂ)) =
        sigma_sq • (1 : Matrix ιMN ιMN ℂ) := by
      ext i j; simp [Complex.real_smul]
    rw [hcoe]
    exact (Matrix.PosDef.one : (1 : Matrix ιMN ιMN ℂ).PosDef).smul hσ
  exact Matrix.PosDef.posSemidef_add h1 h2

/-- Level 4 instantaneous uplink spectral efficiency realization
$\frac{\tau_u}{\tau_c} \log_2 \left|\det\left(\mathbf{I}_L +
\mathbf{D}_{k, (4)}^H \boldsymbol{\Sigma}_{k, (4)}^{-1} \mathbf{D}_{k, (4)}\right)\right|$ for
multi-antenna UE $k$ with MMSE-SIC detection. -/
noncomputable def ulMultiAntennaLevel4InstantaneousSE {ιL : Type*}
    [Fintype ιL] [DecidableEq ιL]
    (tau_u tau_c : ℝ) (D_k4 Sigma_k4 : Matrix ιL ιL ℂ) : ℝ :=
  (tau_u / tau_c) *
    Real.logb 2 ‖(1 + D_k4.conjTranspose * Sigma_k4⁻¹ * D_k4).det‖

private theorem one_le_norm_det_one_add_conjTranspose_mul_inv_mul {ιL : Type*}
    [Fintype ιL] [DecidableEq ιL] {D Sigma : Matrix ιL ιL ℂ} (hSigma : Sigma.PosDef) :
    1 ≤ ‖(1 + D.conjTranspose * Sigma⁻¹ * D).det‖ := by
  have hB : (D.conjTranspose * Sigma⁻¹ * D).PosSemidef :=
    hSigma.inv.posSemidef.conjTranspose_mul_mul_same D
  have hdet : (1 : ℂ) ≤ (1 + D.conjTranspose * Sigma⁻¹ * D).det := by
    simpa only [Matrix.det_one] using
      (Matrix.PosSemidef.one : (1 : Matrix ιL ιL ℂ).PosSemidef).det_le_det_add hB
  have hre : (1 : ℝ) ≤ (1 + D.conjTranspose * Sigma⁻¹ * D).det.re := by
    simpa using (Complex.le_def.mp hdet).1
  exact le_trans hre (Complex.re_le_norm _)

private theorem one_lt_norm_det_one_add_conjTranspose_mul_inv_mul {ιL : Type*}
    [Fintype ιL] [DecidableEq ιL] {D Sigma : Matrix ιL ιL ℂ}
    (hSigma : Sigma.PosDef) (hD : D ≠ 0) :
    1 < ‖(1 + D.conjTranspose * Sigma⁻¹ * D).det‖ := by
  set B : Matrix ιL ιL ℂ := D.conjTranspose * Sigma⁻¹ * D
  have hB : B.PosSemidef := hSigma.inv.posSemidef.conjTranspose_mul_mul_same D
  have hB_ne : B ≠ 0 := by
    have hij : ∃ i j : ιL, D i j ≠ 0 := by
      by_contra hzero
      push Not at hzero
      exact hD (Matrix.ext fun i j => hzero i j)
    obtain ⟨i, j, hij⟩ := hij
    let e : ιL → ℂ := Pi.single j 1
    have hDe : D *ᵥ e ≠ 0 := by
      intro hzero
      have heval := congrFun hzero i
      simp only [e, Matrix.mulVec_single, Pi.zero_apply] at heval
      exact hij (by simpa using heval)
    have hpos := hSigma.inv.re_dotProduct_pos hDe
    have hquad : star e ⬝ᵥ (B *ᵥ e) = star (D *ᵥ e) ⬝ᵥ (Sigma⁻¹ *ᵥ (D *ᵥ e)) := by
      simp only [B, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
        Matrix.star_mulVec, Matrix.vecMul_vecMul]
    intro hBzero
    rw [hBzero, Matrix.zero_mulVec, dotProduct_zero] at hquad
    simp only [RCLike.re_to_complex, ← hquad, Complex.zero_re] at hpos
    exact lt_irrefl (0 : ℝ) hpos
  let μ := hB.isHermitian.eigenvalues
  have hμ_nonneg : ∀ i : ιL, 0 ≤ μ i := fun i => hB.eigenvalues_nonneg i
  have hμ_exists_pos : ∃ i₀ : ιL, 0 < μ i₀ := by
    by_contra hno
    push Not at hno
    have hμ_zero : μ = 0 := funext fun i => le_antisymm (hno i) (hμ_nonneg i)
    exact hB_ne ((hB.isHermitian.eigenvalues_eq_zero_iff).mp hμ_zero)
  obtain ⟨i₀, hi₀⟩ := hμ_exists_pos
  have hdet_eq : (1 + B).det = ∏ i : ιL, ((1 + μ i : ℝ) : ℂ) := by
    have hpencil : 1 + B = 1 - (-1 : ℂ) • B := by simp
    rw [hpencil, hB.isHermitian.det_one_sub_smul]
    refine Finset.prod_congr rfl fun i _ => ?_
    simp [μ]
  have hdet_re : (1 + B).det.re = ∏ i : ιL, (1 + μ i) := by
    rw [hdet_eq, ← Complex.ofReal_prod, Complex.ofReal_re]
  have hprod_gt : 1 < ∏ i : ιL, (1 + μ i) := by
    rw [← Finset.mul_prod_erase Finset.univ (fun i => 1 + μ i) (Finset.mem_univ i₀)]
    have hrest : 1 ≤ ∏ i ∈ Finset.univ.erase i₀, (1 + μ i) :=
      Finset.one_le_prod₀ fun i _ => le_add_of_nonneg_right (hμ_nonneg i)
    exact lt_of_lt_of_le (by linarith) (mul_le_mul_of_nonneg_left hrest (by linarith))
  exact lt_of_lt_of_le (hdet_re ▸ hprod_gt) (Complex.re_le_norm _)

/-- Nonnegativity of `ulMultiAntennaLevel4InstantaneousSE` whenever $\tau_u / \tau_c \ge 0$ and
$\boldsymbol{\Sigma}_{k, (4)}$ is positive definite. -/
theorem ulMultiAntennaLevel4InstantaneousSE_nonneg {ιL : Type*}
    [Fintype ιL] [DecidableEq ιL] {tau_u tau_c : ℝ} (hτ : 0 ≤ tau_u / tau_c)
    (D_k4 : Matrix ιL ιL ℂ) {Sigma_k4 : Matrix ιL ιL ℂ} (hSigma : Sigma_k4.PosDef) :
    0 ≤ ulMultiAntennaLevel4InstantaneousSE tau_u tau_c D_k4 Sigma_k4 := by
  unfold ulMultiAntennaLevel4InstantaneousSE
  exact mul_nonneg hτ
    (Real.logb_nonneg (by norm_num) (one_le_norm_det_one_add_conjTranspose_mul_inv_mul hSigma))

/-- Strict positivity of `ulMultiAntennaLevel4InstantaneousSE` whenever $\tau_u / \tau_c > 0$,
$\boldsymbol{\Sigma}_{k, (4)}$ is positive definite, and $\mathbf{D}_{k, (4)} \neq \mathbf{0}$. -/
theorem ulMultiAntennaLevel4InstantaneousSE_pos {ιL : Type*}
    [Fintype ιL] [DecidableEq ιL] {tau_u tau_c : ℝ} (hτ : 0 < tau_u / tau_c)
    {D_k4 Sigma_k4 : Matrix ιL ιL ℂ} (hSigma : Sigma_k4.PosDef) (hD : D_k4 ≠ 0) :
    0 < ulMultiAntennaLevel4InstantaneousSE tau_u tau_c D_k4 Sigma_k4 := by
  unfold ulMultiAntennaLevel4InstantaneousSE
  exact mul_pos hτ
    (Real.logb_pos (by norm_num) (one_lt_norm_det_one_add_conjTranspose_mul_inv_mul hSigma hD))

/-- Level 3 local MMSE combining matrix
$\mathbf{V}_{mk}^{\mathtt{L-MMSE}} = \left(\sum_{\ell=1}^K (\hat{\mathbf{H}}_{m\ell}
\bar{\mathbf{P}}_\ell \hat{\mathbf{H}}_{m\ell}^H + \mathbf{C}_{m\ell}') +
\sigma^2 \mathbf{I}_N\right)^{-1} \hat{\mathbf{H}}_{mk} \mathbf{P}_k$ at AP $m$ for multi-antenna
UE $k$. -/
noncomputable def ulMultiAntennaLMMSE {ιK ιN ιL : Type*}
    [Fintype ιK] [Fintype ιN] [Fintype ιL] [DecidableEq ιN]
    (sigma_sq : ℝ) (H_hat_m : ιK → Matrix ιN ιL ℂ)
    (P : ιK → Matrix ιL ιL ℂ) (C_m : ιK → Matrix ιN ιN ℂ) (k : ιK) : Matrix ιN ιL ℂ :=
  let P_bar : ιK → Matrix ιL ιL ℂ := fun l => P l * (P l).conjTranspose
  ((∑ l : ιK, (H_hat_m l * P_bar l * (H_hat_m l).conjTranspose + C_m l)) +
    ((sigma_sq : ℝ) : ℂ) • (1 : Matrix ιN ιN ℂ))⁻¹ * H_hat_m k * P k

/-- Positive definiteness (and hence invertibility) of the normal matrix inverted in
`ulMultiAntennaLMMSE` whenever $\sigma^2 > 0$ and every $\mathbf{C}_{m\ell}'$ is positive
semidefinite. -/
theorem ulMultiAntennaLMMSE_normal_posDef {ιK ιN ιL : Type*}
    [Fintype ιK] [Finite ιN] [Fintype ιL] [DecidableEq ιN]
    {sigma_sq : ℝ} (hσ : 0 < sigma_sq)
    (H_hat_m : ιK → Matrix ιN ιL ℂ) (P : ιK → Matrix ιL ιL ℂ)
    {C_m : ιK → Matrix ιN ιN ℂ} (hC : ∀ l : ιK, (C_m l).PosSemidef) :
    ((∑ l : ιK,
        (H_hat_m l * (P l * (P l).conjTranspose) * (H_hat_m l).conjTranspose + C_m l)) +
      ((sigma_sq : ℝ) : ℂ) • (1 : Matrix ιN ιN ℂ)).PosDef :=
  ulMultiAntennaCMMSE_normal_posDef hσ H_hat_m P hC

/-- Optimal Level 3 LSFD coefficient matrix
$\mathbf{A}_k = \left(\sum_{\ell=1}^K \mathbb{E}\{\mathbf{G}_{k\ell} \bar{\mathbf{P}}_\ell
\mathbf{G}_{k\ell}^H\} + \sigma^2 \mathbf{S}_k\right)^{-1} \mathbb{E}\{\mathbf{G}_{kk}\}
\mathbf{P}_k \in \mathbb{C}^{ML \times L}$ for multi-antenna UE $k$. -/
noncomputable def ulMultiAntennaOptimalLSFD {ιK ιML ιL : Type*}
    [Fintype ιK] [Fintype ιML] [Fintype ιL] [DecidableEq ιML]
    (sigma_sq : ℝ) (E_GPG : ιK → Matrix ιML ιML ℂ)
    (S_k : Matrix ιML ιML ℂ) (E_Gkk : Matrix ιML ιL ℂ) (P_k : Matrix ιL ιL ℂ) :
    Matrix ιML ιL ℂ :=
  ((∑ l : ιK, E_GPG l) + ((sigma_sq : ℝ) : ℂ) • S_k)⁻¹ * E_Gkk * P_k

/-- Positive definiteness (and hence invertibility) of the normal matrix inverted in
`ulMultiAntennaOptimalLSFD` whenever $\sigma^2 > 0$, $\mathbf{S}_k \succ \mathbf{0}$, and each
$\mathbb{E}\{\mathbf{G}_{k\ell}\bar{\mathbf{P}}_\ell\mathbf{G}_{k\ell}^H\} \succeq \mathbf{0}$. -/
theorem ulMultiAntennaOptimalLSFD_normal_posDef {ιK ιML : Type*}
    [Fintype ιK] [Finite ιML] {sigma_sq : ℝ} (hσ : 0 < sigma_sq)
    {E_GPG : ιK → Matrix ιML ιML ℂ} (hE : ∀ l : ιK, (E_GPG l).PosSemidef)
    {S_k : Matrix ιML ιML ℂ} (hS : S_k.PosDef) :
    ((∑ l : ιK, E_GPG l) + ((sigma_sq : ℝ) : ℂ) • S_k).PosDef := by
  have := Fintype.ofFinite ιML
  have h1 : (∑ l : ιK, E_GPG l).PosSemidef := Matrix.posSemidef_sum _ fun l _ => hE l
  have h2 : (((sigma_sq : ℝ) : ℂ) • S_k).PosDef := by
    have hcoe : ((sigma_sq : ℂ) • S_k) = sigma_sq • S_k := by
      ext i j; simp [Complex.real_smul]
    rw [hcoe]
    exact hS.smul hσ
  exact Matrix.PosDef.posSemidef_add h1 h2

/-- Level 3 effective desired channel matrix
$\mathbf{D}_{k, (3)} = \mathbf{A}_k^H \mathbb{E}\{\mathbf{G}_{kk}\} \mathbf{P}_k \in
\mathbb{C}^{L \times L}$ for multi-antenna UE $k$. -/
def ulMultiAntennaLevel3D {ιML ιL : Type*} [Fintype ιML] [Fintype ιL]
    (A_k E_Gkk : Matrix ιML ιL ℂ) (P_k : Matrix ιL ιL ℂ) : Matrix ιL ιL ℂ :=
  A_k.conjTranspose * E_Gkk * P_k

/-- Level 3 effective interference-plus-noise covariance matrix
$\boldsymbol{\Sigma}_{k, (3)} = \sum_{\ell=1}^K \mathbf{A}_k^H \mathbb{E}\{\mathbf{G}_{k\ell}
\bar{\mathbf{P}}_\ell \mathbf{G}_{k\ell}^H\} \mathbf{A}_k -
\mathbf{D}_{k, (3)} \mathbf{D}_{k, (3)}^H + \sigma_n^2 \mathbf{A}_k^H \mathbf{S}_k \mathbf{A}_k \in
\mathbb{C}^{L \times L}$ for multi-antenna UE $k$. -/
noncomputable def ulMultiAntennaLevel3Sigma {ιK ιML ιL : Type*}
    [Fintype ιK] [Fintype ιML] [Fintype ιL]
    (sigma_n_sq : ℝ) (A_k E_Gkk : Matrix ιML ιL ℂ) (P_k : Matrix ιL ιL ℂ)
    (E_GPG : ιK → Matrix ιML ιML ℂ) (S_k : Matrix ιML ιML ℂ) : Matrix ιL ιL ℂ :=
  let D_k3 := ulMultiAntennaLevel3D A_k E_Gkk P_k
  (∑ l : ιK, A_k.conjTranspose * E_GPG l * A_k) - D_k3 * D_k3.conjTranspose +
    ((sigma_n_sq : ℝ) : ℂ) • (A_k.conjTranspose * S_k * A_k)

/-- Achievable Level 3 uplink spectral efficiency
$\mathrm{SE}_k^{(3)} = \frac{\tau_u}{\tau_c} \log_2 \left|\det\left(\mathbf{I}_L +
\mathbf{D}_{k, (3)}^H \boldsymbol{\Sigma}_{k, (3)}^{-1} \mathbf{D}_{k, (3)}\right)\right|$ for
multi-antenna UE $k$ with MMSE-SIC detection. -/
noncomputable def ulMultiAntennaLevel3SE {ιL : Type*} [Fintype ιL] [DecidableEq ιL]
    (tau_u tau_c : ℝ) (D_k3 Sigma_k3 : Matrix ιL ιL ℂ) : ℝ :=
  (tau_u / tau_c) *
    Real.logb 2 ‖(1 + D_k3.conjTranspose * Sigma_k3⁻¹ * D_k3).det‖

/-- Nonnegativity of `ulMultiAntennaLevel3SE` whenever $\tau_u / \tau_c \ge 0$ and
$\boldsymbol{\Sigma}_{k, (3)}$ is positive definite. -/
theorem ulMultiAntennaLevel3SE_nonneg {ιL : Type*} [Fintype ιL] [DecidableEq ιL]
    {tau_u tau_c : ℝ} (hτ : 0 ≤ tau_u / tau_c)
    (D_k3 : Matrix ιL ιL ℂ) {Sigma_k3 : Matrix ιL ιL ℂ} (hSigma : Sigma_k3.PosDef) :
    0 ≤ ulMultiAntennaLevel3SE tau_u tau_c D_k3 Sigma_k3 := by
  unfold ulMultiAntennaLevel3SE
  exact mul_nonneg hτ
    (Real.logb_nonneg (by norm_num) (one_le_norm_det_one_add_conjTranspose_mul_inv_mul hSigma))

/-- Strict positivity of `ulMultiAntennaLevel3SE` whenever $\tau_u / \tau_c > 0$,
$\boldsymbol{\Sigma}_{k, (3)}$ is positive definite, and $\mathbf{D}_{k, (3)} \neq \mathbf{0}$. -/
theorem ulMultiAntennaLevel3SE_pos {ιL : Type*} [Fintype ιL] [DecidableEq ιL]
    {tau_u tau_c : ℝ} (hτ : 0 < tau_u / tau_c)
    {D_k3 Sigma_k3 : Matrix ιL ιL ℂ} (hSigma : Sigma_k3.PosDef) (hD : D_k3 ≠ 0) :
    0 < ulMultiAntennaLevel3SE tau_u tau_c D_k3 Sigma_k3 := by
  unfold ulMultiAntennaLevel3SE
  exact mul_pos hτ
    (Real.logb_pos (by norm_num) (one_lt_norm_det_one_add_conjTranspose_mul_inv_mul hSigma hD))

/-- Concrete multi-UE ($K = 2$), multi-antenna ($MN = 2, L = 2$) non-vacuity witness with nonzero
transmit precoding matrices satisfying `SatisfiesUEMatrixPowerConstraint`, full-rank combining
matrix $\mathbf{V}_k$, positive-definite $\boldsymbol{\Sigma}_{k,(4)}$, and strictly positive
Level 4 instantaneous spectral efficiency. -/
theorem exists_multiAntennaUE_witness :
    ∃ (tau_u tau_c sigma_n_sq : ℝ) (p : Fin 2 → ℝ)
      (V_k : Matrix (Fin 2) (Fin 2) ℂ) (H_hat : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ)
      (P : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ) (C : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ)
      (k : Fin 2),
      0 < tau_u ∧ 0 < tau_c ∧ 0 < sigma_n_sq ∧ (∀ l, 0 < p l) ∧
      (∀ l, P l ≠ 0 ∧ SatisfiesUEMatrixPowerConstraint (P l) (p l)) ∧
      (∀ l, (C l).PosSemidef) ∧ Function.Injective V_k.mulVec ∧
      (ulMultiAntennaLevel4Sigma sigma_n_sq V_k H_hat P C k).PosDef ∧
      0 < ulMultiAntennaLevel4InstantaneousSE tau_u tau_c
        (ulMultiAntennaLevel4D V_k (H_hat k) (P k))
        (ulMultiAntennaLevel4Sigma sigma_n_sq V_k H_hat P C k) := by
  let V_k : Matrix (Fin 2) (Fin 2) ℂ := !![(1 : ℂ), Complex.I; 0, 1]
  let H_hat : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ :=
    ![!![(2 : ℂ), 0; 0, 1], !![(1 : ℂ), 0; 0, (1 / 2 : ℂ)]]
  let P : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ :=
    ![!![(1 : ℂ), (1 / 2 : ℂ); 0, 1], !![(1 / 2 : ℂ), 0; 0, 1]]
  let B : Matrix (Fin 2) (Fin 2) ℂ := !![(1 : ℂ), Complex.I; 0, 1]
  let C : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ := fun _ => B.conjTranspose * B
  let p : Fin 2 → ℝ := fun _ => 3
  refine ⟨1, 2, 1, p, V_k, H_hat, P, C, 0, by norm_num, by norm_num, by norm_num,
    fun _ => by norm_num [p], ?_, ?_, ?_, ?_, ?_⟩
  · intro l
    fin_cases l
    · refine ⟨?_, ?_⟩
      · intro h0
        have h00 := congrFun (congrFun h0 0) 0
        simp [P] at h00
      · unfold SatisfiesUEMatrixPowerConstraint
        simp [P, Matrix.trace, Matrix.vecMul, dotProduct, Fin.sum_univ_two]
        norm_num [p]
    · refine ⟨?_, ?_⟩
      · intro h0
        have h00 := congrFun (congrFun h0 0) 0
        simp [P] at h00
      · unfold SatisfiesUEMatrixPowerConstraint
        simp [P, Matrix.trace, Matrix.vecMul, dotProduct, Fin.sum_univ_two]
        norm_num [p]
  · intro _; exact Matrix.posSemidef_conjTranspose_mul_self B
  · refine Matrix.mulVec_injective_of_det_ne_zero ?_
    simp [V_k, Matrix.det_fin_two]
  · have hV : Function.Injective V_k.mulVec :=
      Matrix.mulVec_injective_of_det_ne_zero (by simp [V_k, Matrix.det_fin_two])
    exact ulMultiAntennaLevel4Sigma_posDef (by norm_num) hV H_hat P
      (fun _ => Matrix.posSemidef_conjTranspose_mul_self B) 0
  · have hV : Function.Injective V_k.mulVec :=
      Matrix.mulVec_injective_of_det_ne_zero (by simp [V_k, Matrix.det_fin_two])
    have hSigma : (ulMultiAntennaLevel4Sigma 1 V_k H_hat P C 0).PosDef :=
      ulMultiAntennaLevel4Sigma_posDef (by norm_num) hV H_hat P
        (fun _ => Matrix.posSemidef_conjTranspose_mul_self B) 0
    have hD : ulMultiAntennaLevel4D V_k (H_hat 0) (P 0) ≠ 0 := by
      intro h0
      have h00 := congrFun (congrFun h0 0) 0
      simp [ulMultiAntennaLevel4D, V_k, H_hat, P, Matrix.mul_apply, Fin.sum_univ_two] at h00
    exact ulMultiAntennaLevel4InstantaneousSE_pos (tau_u := 1) (tau_c := 2)
      (by norm_num) hSigma hD

/-! ## Section III.D: Power Control and Energy Efficiency Optimization -/

/-- Downlink power control feasibility set
$\mathcal{S} = \{\boldsymbol{\mu} \ge 0 \mid \forall m \in \mathcal{M},
\|\boldsymbol{\mu}_m\|_2^2 \le \zeta\}$ where $\mu_{mk}$ are the power control coefficients at AP
$m$ and $\zeta$ is the per-AP normalized power budget. -/
def IsDLPowerControlFeasible {ιM ιK : Type*} [Fintype ιK]
    (zeta : ℝ) (mu : ιM → ιK → ℝ) : Prop :=
  (∀ (m : ιM) (k : ιK), 0 ≤ mu m k) ∧
  (∀ m : ιM, ∑ k : ιK, (mu m k) ^ 2 ≤ zeta)

/-- Max-min fairness downlink utility
$\min_{1 \le k \le K} \mathrm{SE}_{k, \mathtt{dl}}(\boldsymbol{\mu})$ over a nonempty finite set of
UEs. -/
noncomputable def dlMaxMinUtility {ιK : Type*} [Fintype ιK] [Nonempty ιK] (se : ιK → ℝ) : ℝ :=
  (Finset.univ.image se).min' (Finset.univ_nonempty.image se)

/-- For every UE $k \in \mathcal{K}$, the max-min fairness utility is a lower bound on UE $k$'s
achievable spectral efficiency $\mathrm{SE}_{k, \mathtt{dl}}$. -/
theorem dlMaxMinUtility_le {ιK : Type*} [Fintype ιK] [Nonempty ιK] (se : ιK → ℝ) (k : ιK) :
    dlMaxMinUtility se ≤ se k :=
  Finset.min'_le _ _ (Finset.mem_image_of_mem se (Finset.mem_univ k))

/-- Sum spectral efficiency utility
$\sum_{k=1}^K \mathrm{SE}_{k, \mathtt{dl}}(\boldsymbol{\mu})$. -/
def dlSumSEUtility {ιK : Type*} [Fintype ιK] (se : ιK → ℝ) : ℝ :=
  ∑ k : ιK, se k

/-- The sum spectral efficiency is bounded below by $K$ times the max-min fairness utility:
$K \cdot \min_{1 \le k \le K} \mathrm{SE}_{k, \mathtt{dl}} \le
\sum_{k=1}^K \mathrm{SE}_{k, \mathtt{dl}}$. -/
theorem card_mul_dlMaxMinUtility_le_dlSumSEUtility {ιK : Type*} [Fintype ιK] [Nonempty ιK]
    (se : ιK → ℝ) :
    (Fintype.card ιK : ℝ) * dlMaxMinUtility se ≤ dlSumSEUtility se := by
  unfold dlSumSEUtility
  calc (Fintype.card ιK : ℝ) * dlMaxMinUtility se
      = ∑ _k : ιK, dlMaxMinUtility se := by simp
    _ ≤ ∑ k : ιK, se k := Finset.sum_le_sum (fun k _ => dlMaxMinUtility_le se k)

/-- Proportional fairness (logarithmic sum) utility
$\sum_{k=1}^K \log_2\left(\mathrm{SE}_{k, \mathtt{dl}}(\boldsymbol{\mu})\right)$. -/
noncomputable def dlProportionalFairnessUtility {ιK : Type*} [Fintype ιK] (se : ιK → ℝ) : ℝ :=
  ∑ k : ιK, Real.logb 2 (se k)

/-- Maximizing the proportional fairness utility $\sum_{k=1}^K \log_2(\mathrm{SE}_{k, \mathtt{dl}})$
is equivalent to maximizing the product (geometric mean) of user spectral efficiencies:
$$\sum_{k=1}^K \log_2\left(\mathrm{SE}_{k, \mathtt{dl}}\right) =
\log_2\left(\prod_{k=1}^K \mathrm{SE}_{k, \mathtt{dl}}\right)$$
whenever $\mathrm{SE}_{k, \mathtt{dl}} \neq 0$ for all $k \in \mathcal{K}$. -/
theorem dlProportionalFairnessUtility_eq_logb_prod {ιK : Type*} [Fintype ιK]
    {se : ιK → ℝ} (hse : ∀ k : ιK, se k ≠ 0) :
    dlProportionalFairnessUtility se = Real.logb 2 (∏ k : ιK, se k) := by
  unfold dlProportionalFairnessUtility Real.logb
  rw [← Finset.sum_div, Real.log_prod (fun k _ => hse k)]

/-- Traffic-dependent fronthaul power consumption
$P_{\mathtt{bh}, m} = P_{0, m} + B_w \cdot \mathrm{SE} \cdot P_{\mathtt{bt}, m}$ at AP $m$, where
$P_{0, m}$ is the traffic-independent fixed fronthaul power, $B_w$ is the system bandwidth,
$\mathrm{SE}$ is the aggregate spectral efficiency, and $P_{\mathtt{bt}, m}$ is the
traffic-dependent fronthaul power coefficient (in Watt per bit/s). -/
def apFronthaulPower (P_0 P_bt B_w SE : ℝ) : ℝ :=
  P_0 + B_w * SE * P_bt

/-- Total network power consumption
$P_{\mathtt{total}} = P_{\mathtt{fixed}} + \sum_{m=1}^M P_{\mathtt{bh}, m}$ combining UE/AP
circuit and transmit power $P_{\mathtt{fixed}}$ with the sum of per-AP fronthaul powers. -/
def totalNetworkPower {ιM : Type*} [Fintype ιM]
    (P_fixed B_w SE : ℝ) (P_0 P_bt : ιM → ℝ) : ℝ :=
  P_fixed + ∑ m : ιM, apFronthaulPower (P_0 m) (P_bt m) B_w SE

/-- Total network energy efficiency (in bit/Joule):
$$\mathtt{EE} = \frac{B_w \times \mathrm{SE}}{P_{\mathtt{total}}}.$$ -/
noncomputable def totalEnergyEfficiency (B_w SE P_total : ℝ) : ℝ :=
  (B_w * SE) / P_total

/-- Definitional unfolding of `totalEnergyEfficiency`. -/
theorem totalEnergyEfficiency_def (B_w SE P_total : ℝ) :
    totalEnergyEfficiency B_w SE P_total = (B_w * SE) / P_total := by rfl

/-- Total energy efficiency is nonnegative whenever $B_w \ge 0$, $\mathrm{SE} \ge 0$, and
$P_{\mathtt{total}} \ge 0$. -/
theorem totalEnergyEfficiency_nonneg {B_w SE P_total : ℝ}
    (hB : 0 ≤ B_w) (hSE : 0 ≤ SE) (hP : 0 ≤ P_total) :
    0 ≤ totalEnergyEfficiency B_w SE P_total :=
  div_nonneg (mul_nonneg hB hSE) hP

/-- Total energy efficiency is strictly positive whenever $B_w > 0$, $\mathrm{SE} > 0$, and
$P_{\mathtt{total}} > 0$. -/
theorem totalEnergyEfficiency_pos {B_w SE P_total : ℝ}
    (hB : 0 < B_w) (hSE : 0 < SE) (hP : 0 < P_total) :
    0 < totalEnergyEfficiency B_w SE P_total :=
  div_pos (mul_pos hB hSE) hP

/-- Fronthaul-traffic asymptotic upper bound on total energy efficiency:
because the traffic-dependent fronthaul power $\sum_{m=1}^M B_w \cdot \mathrm{SE} \cdot
P_{\mathtt{bt}, m}$ grows linearly with the throughput $B_w \cdot \mathrm{SE}$, total network
energy efficiency is bounded above by the reciprocal of the aggregate fronthaul traffic power
coefficient:
$$\mathtt{EE} = \frac{B_w \times \mathrm{SE}}{P_{\mathtt{total}}} \le
\frac{1}{\sum_{m=1}^M P_{\mathtt{bt}, m}}$$
whenever $B_w \ge 0$, $\mathrm{SE} \ge 0$, $P_{\mathtt{fixed}} \ge 0$, $P_{0, m} \ge 0$, and
$\sum_{m=1}^M P_{\mathtt{bt}, m} > 0$. -/
theorem totalEnergyEfficiency_le_inv_sum_fronthaulTrafficPower {ιM : Type*} [Fintype ιM]
    {P_fixed B_w SE : ℝ} {P_0 P_bt : ιM → ℝ}
    (hB : 0 ≤ B_w) (hSE : 0 ≤ SE) (hPfixed : 0 ≤ P_fixed)
    (hP0 : ∀ m : ιM, 0 ≤ P_0 m) (hPbt : 0 < ∑ m : ιM, P_bt m) :
    totalEnergyEfficiency B_w SE (totalNetworkPower P_fixed B_w SE P_0 P_bt) ≤
      1 / ∑ m : ιM, P_bt m := by
  unfold totalEnergyEfficiency totalNetworkPower apFronthaulPower
  have hsum_split :
      (∑ m : ιM, (P_0 m + B_w * SE * P_bt m)) =
        (∑ m : ιM, P_0 m) + B_w * SE * ∑ m : ιM, P_bt m := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [hsum_split]
  have hP0_sum : 0 ≤ ∑ m : ιM, P_0 m := Finset.sum_nonneg (fun m _ => hP0 m)
  have hBSE : 0 ≤ B_w * SE := mul_nonneg hB hSE
  by_cases hPtot : P_fixed + ((∑ m : ιM, P_0 m) + B_w * SE * ∑ m : ιM, P_bt m) ≤ 0
  · have hzero : B_w * SE * ∑ m : ιM, P_bt m ≤ 0 := by linarith
    have hBSE_zero : B_w * SE = 0 := by nlinarith
    rw [hBSE_zero, zero_div]
    exact div_nonneg zero_le_one (le_of_lt hPbt)
  · push Not at hPtot
    rw [div_le_div_iff₀ hPtot hPbt]
    linarith

/-- Concrete multi-AP ($M = 2$), multi-UE ($K = 2$) non-vacuity witness demonstrating strictly
positive feasible downlink power control coefficients $\mu_{mk} > 0$, strictly positive max-min
spectral efficiency utility, and strictly positive network energy efficiency. -/
theorem exists_dlPowerControl_feasible_witness :
    ∃ (zeta B_w P_fixed : ℝ) (mu : Fin 2 → Fin 2 → ℝ) (se : Fin 2 → ℝ)
      (P_0 P_bt : Fin 2 → ℝ),
      0 < zeta ∧ 0 < B_w ∧ 0 ≤ P_fixed ∧
      (∀ m, 0 ≤ P_0 m) ∧ (∀ m, 0 < P_bt m) ∧
      (∀ m k, 0 < mu m k) ∧ IsDLPowerControlFeasible zeta mu ∧
      0 < dlMaxMinUtility se ∧
      0 < totalEnergyEfficiency B_w (dlSumSEUtility se)
        (totalNetworkPower P_fixed B_w (dlSumSEUtility se) P_0 P_bt) := by
  let mu : Fin 2 → Fin 2 → ℝ := ![![(1 : ℝ) / 2, 1 / 3], ![1 / 3, 1 / 2]]
  let se : Fin 2 → ℝ := ![3 / 2, 2]
  let P_0 : Fin 2 → ℝ := ![1, 1]
  let P_bt : Fin 2 → ℝ := ![1 / 4, 1 / 4]
  refine ⟨1, 2, 10, mu, se, P_0, P_bt, by norm_num, by norm_num, by norm_num, ?_, ?_, ?_, ?_,
    ?_, ?_⟩
  · intro m; fin_cases m <;> norm_num [P_0]
  · intro m; fin_cases m <;> norm_num [P_bt]
  · intro m k; fin_cases m <;> fin_cases k <;> norm_num [mu]
  · refine ⟨fun m k => by fin_cases m <;> fin_cases k <;> norm_num [mu], fun m => ?_⟩
    fin_cases m <;> simp [mu, Fin.sum_univ_two] <;> norm_num
  · unfold dlMaxMinUtility
    rw [Finset.lt_min'_iff]
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨k, _, rfl⟩
    fin_cases k <;> norm_num [se]
  · have hSE : 0 < dlSumSEUtility se := by
      simp [dlSumSEUtility, se, Fin.sum_univ_two]; norm_num
    have hP : 0 < totalNetworkPower 10 2 (dlSumSEUtility se) P_0 P_bt := by
      simp [totalNetworkPower, apFronthaulPower, dlSumSEUtility, se, P_0, P_bt, Fin.sum_univ_two]
      norm_num
    exact totalEnergyEfficiency_pos (by norm_num) hSE hP

end Papers.arxiv_2408_14598
