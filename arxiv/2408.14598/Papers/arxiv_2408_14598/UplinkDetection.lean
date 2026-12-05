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
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Probability.Moments.Variance
public import PaperLib.Analysis.Matrix.GeneralizedRayleighQuotient
import PaperLib.Analysis.Matrix.ComplexLogDet
import Mathlib.Tactic

/-!
# Single-Antenna UE Uplink Processing and Detection Hierarchy (Levels 4–1)

This module formalizes the single-antenna user equipment (UE) four-level uplink receive combining
and detection hierarchy (Levels 4, 3, 2, and 1, Equations 18–27) from Section III.C of Mohammadali
Mohammadi, Zahra Mobini, Hien Quoc Ngo, and Michail Matthaiou, *"Next Generation Multiple Access
with Cell-Free Massive MIMO"*, `arXiv:2408.14598v1`, under standard Lean axioms.

## Main declarations

- **Level 4 (Fully Centralized Processing, Eqs. 18–20)**: `ulLevel4ReceivedSignal`,
  `ulLevel4Estimate`, `ulLevel4Estimate_eq_inner`, `cmmseCombiner`, `ulLevel4InterfCov`,
  `ulLevel4ConditionalSINR`, `ulLevel4ConditionalSE`, `ulLevel4InstantaneousSINR`,
  `ulLevel4InstantaneousSE`, `ulLevel4InterfCov_posDef`, `posDef_add_smul_vecMulVec_inv_mulVec`,
  `ulLevel4_shermanMorrison_inv_mulVec`, `cmmseCombiner_eq_smul_inv_mulVec`,
  `ulLevel4ConditionalSINR_le_instantaneous`, `ulLevel4ConditionalSINR_cmmse_eq`,
  `ulLevel4ConditionalSINR_le_cmmse`, `mseQuadForm`, `posDef_mseQuadForm_inv_mulVec_le`,
  `cmmseCombiner_minimizes_mseQuadForm`, `cmmseCombiner_rescaled_minimizes_unitSymbol_mseQuadForm`,
  `ulLevel4InstantaneousSINR_nonneg`, `ulLevel4InstantaneousSE_nonneg`,
  `exists_cmmse_level4_witness`.
- **Level 3 (Local Processing & Complex LSFD, Eqs. 21–26)**: `ulLocalEstimate`,
  `mrLocalCombiner`, `lmmseCombiner`, `lpmmseCombiner`, `lpmmseCombiner_univ_eq_lmmseCombiner`,
  `ulEffectiveLocalChannel`, `ulLSFDEstimate`, `ulLSFDEstimate_eq_decomp`, `lsfdTotalCov`,
  `lsfdTotalCov_quadForm_re`, `ulLevel3SINR`, `ulLevel3SE`, `optimalLSFDWeight`,
  `ulLevel3SINR_nonneg`, `ulLevel3SINR_optimalLSFDWeight_eq`,
  `ulLevel3SINR_smul_optimalLSFDWeight_eq`, `ulLevel3SINR_le_optimalLSFDWeight`,
  `ulLevel3SE_le_optimalLSFDWeight`.
- **Level 2 (Simple Centralized Decoding, Eq. 27) & Probabilistic Bridge**:
  `ulLevel2AverageEstimate`, `ulLevel2SINR`, `ulLevel2SE`, `ulLevel3SINR_const_eq_ulLevel2SINR`,
  `ulLevel3SE_const_eq_ulLevel2SE`, `ulLevel2SE_le_ulLevel3SE_optimalLSFDWeight`,
  `exists_nonDiagonal_lsfd_witness`, `probLSFDChannelMean`, `probLSFDChannelOuter`,
  `probLSFDNoiseDiag`, `probLSFDChannelOuter_posSemidef`, `probLSFDNoiseDiag_posDef`,
  `lsfdTotalCov_prob_posDef`, `lsfdResidualCov_prob_posDef`, `ulLevel2SINR_prob_eq`.
- **Level 1 (Small-Cell Specialization)**: `ulLSFDEstimate_singleton`,
  `ulLevel2AverageEstimate_singleton`, `ulLevel1SingletonSINR_eq`, `ulLevel1SingletonSE_eq`.

## Source correspondence
- `Final_CameraReady.tex`, Section III.C (`\label{sec:UL comb}`,
  lines 1175–1288): Equations (18)–(27).
-/

public section

namespace Papers.arxiv_2408_14598

open MeasureTheory
open scoped BigOperators Matrix ComplexOrder

/-! ## Level 4: Fully Centralized Detection (Eqs. 18–20) -/

/-- Collective uplink received baseband signal vector
$\mathbf{y} = \sum_{i=1}^K \sqrt{\rho_u \varsigma_i} \mathbf{h}_i s_i + \mathbf{n} \in
\mathbb{C}^{MN}$ at the CPU under Level 4 fully centralized processing. -/
noncomputable def ulLevel4ReceivedSignal {ιK ιMN : Type*} [Fintype ιK]
    (rho_u : ℝ) (varsigma : ιK → ℝ) (h : ιK → ιMN → ℂ) (s : ιK → ℂ) (n : ιMN → ℂ) (m : ιMN) : ℂ :=
  (∑ i : ιK, (Real.sqrt (rho_u * varsigma i) : ℂ) * h i m * s i) + n m

/-- Level 4 fully centralized symbol estimate
$\hat{s}_k = \sqrt{\rho_u \varsigma_k} \mathbf{v}_k^H \mathbf{h}_k s_k +
\sqrt{\rho_u} \mathbf{v}_k^H \sum_{i \neq k} \sqrt{\varsigma_i} \mathbf{h}_i s_i +
\mathbf{v}_k^H \mathbf{n}$ at the CPU. -/
noncomputable def ulLevel4Estimate {ιK ιMN : Type*} [Fintype ιK] [Fintype ιMN] [DecidableEq ιK]
    (rho_u : ℝ) (varsigma : ιK → ℝ) (v_k : ιMN → ℂ)
    (h : ιK → ιMN → ℂ) (s : ιK → ℂ) (n : ιMN → ℂ) (k : ιK) : ℂ :=
  (Real.sqrt (rho_u * varsigma k) : ℂ) * dotProduct (star v_k) (h k) * s k +
    (Real.sqrt rho_u : ℂ) *
      (∑ i ∈ Finset.univ.erase k,
        (Real.sqrt (varsigma i) : ℂ) * dotProduct (star v_k) (h i) * s i) +
    dotProduct (star v_k) n

/-- The Level 4 decomposed symbol estimate `ulLevel4Estimate` equals the linear combiner inner
product $\mathbf{v}_k^H \mathbf{y}$ applied to `ulLevel4ReceivedSignal`. -/
theorem ulLevel4Estimate_eq_inner {ιK ιMN : Type*} [Fintype ιK] [Fintype ιMN] [DecidableEq ιK]
    {rho_u : ℝ} (hρ : 0 ≤ rho_u) (varsigma : ιK → ℝ)
    (v_k : ιMN → ℂ) (h : ιK → ιMN → ℂ) (s : ιK → ℂ) (n : ιMN → ℂ) (k : ιK) :
    ulLevel4Estimate rho_u varsigma v_k h s n k =
      dotProduct (star v_k) (ulLevel4ReceivedSignal rho_u varsigma h s n) := by
  unfold ulLevel4Estimate
  have h1 : (Real.sqrt (rho_u * varsigma k) : ℂ) * dotProduct (star v_k) (h k) * s k +
      (Real.sqrt rho_u : ℂ) * (∑ i ∈ Finset.univ.erase k,
        (Real.sqrt (varsigma i) : ℂ) * dotProduct (star v_k) (h i) * s i) =
      ∑ i : ιK, (Real.sqrt (rho_u * varsigma i) : ℂ) * dotProduct (star v_k) (h i) * s i := by
    rw [Finset.mul_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
    congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Real.sqrt_mul hρ (varsigma i)]; push_cast; ring
  rw [h1]; unfold ulLevel4ReceivedSignal
  simp only [dotProduct, Pi.star_apply, mul_add, Finset.sum_add_distrib]; congr 1
  simp_rw [Finset.mul_sum, Finset.sum_mul]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Centralized MMSE (C-MMSE) combining vector
$\mathbf{v}_k^{\mathtt{C-MMSE}} = \varsigma_k \rho_u \left(\sum_{i \in \mathcal{D}_\ell}
\varsigma_i \rho_u (\hat{\mathbf{h}}_i \hat{\mathbf{h}}_i^H + \mathbf{C}_i) +
\mathbf{I}_{MN}\right)^{-1} \hat{\mathbf{h}}_k$. -/
noncomputable def cmmseCombiner {ιK ιMN : Type*} [Fintype ιMN] [DecidableEq ιMN]
    (rho_u : ℝ) (D_l : Finset ιK) (varsigma : ιK → ℝ)
    (h_hat : ιK → ιMN → ℂ) (C : ιK → Matrix ιMN ιMN ℂ) (k : ιK) : ιMN → ℂ :=
  ((varsigma k * rho_u : ℝ) : ℂ) •
    ((∑ i ∈ D_l, ((varsigma i * rho_u : ℝ) : ℂ) •
        (Matrix.vecMulVec (h_hat i) (star (h_hat i)) + C i)) + 1)⁻¹.mulVec (h_hat k)

/-- Conditional interference-plus-noise covariance matrix
$\mathbf{M}_{\mathrm{interf}} = \rho_u \sum_{i \neq k} \varsigma_i \hat{\mathbf{h}}_i
\hat{\mathbf{h}}_i^H + \rho_u \sum_{i=1}^K \varsigma_i \mathbf{C}_i + \sigma_n^2 \mathbf{I}_{MN}$
for Level 4 detection of UE $k$. -/
noncomputable def ulLevel4InterfCov {ιK ιMN : Type*}
    [Fintype ιK] [DecidableEq ιK] [DecidableEq ιMN]
    (rho_u sigma_n_sq : ℝ) (varsigma : ιK → ℝ)
    (h_hat : ιK → ιMN → ℂ) (C : ιK → Matrix ιMN ιMN ℂ) (k : ιK) : Matrix ιMN ιMN ℂ :=
  ((rho_u : ℝ) : ℂ) •
    (∑ i ∈ Finset.univ.erase k,
      ((varsigma i : ℝ) : ℂ) • Matrix.vecMulVec (h_hat i) (star (h_hat i))) +
  ((rho_u : ℝ) : ℂ) • (∑ i : ιK, ((varsigma i : ℝ) : ℂ) • C i) +
  ((sigma_n_sq : ℝ) : ℂ) • (1 : Matrix ιMN ιMN ℂ)

/-- Conditional Level 4 SINR for an arbitrary linear combining vector $\mathbf{v}_k$:
$$\mathrm{SINR}_{k, \mathtt{ul}}^{(4)}(\mathbf{v}_k) =
\frac{\rho_u \varsigma_k |\mathbf{v}_k^H \hat{\mathbf{h}}_k|^2}
{\Re(\mathbf{v}_k^H \mathbf{M}_{\mathrm{interf}} \mathbf{v}_k)}.$$ -/
noncomputable def ulLevel4ConditionalSINR {ιK ιMN : Type*}
    [Fintype ιK] [Fintype ιMN] [DecidableEq ιK] [DecidableEq ιMN]
    (rho_u sigma_n_sq : ℝ) (varsigma : ιK → ℝ) (v_k : ιMN → ℂ)
    (h_hat : ιK → ιMN → ℂ) (C : ιK → Matrix ιMN ιMN ℂ) (k : ιK) : ℝ :=
  let M_interf := ulLevel4InterfCov rho_u sigma_n_sq varsigma h_hat C k
  (rho_u * varsigma k * ‖star v_k ⬝ᵥ h_hat k‖ ^ 2) / (star v_k ⬝ᵥ (M_interf *ᵥ v_k)).re

/-- Conditional Level 4 instantaneous spectral efficiency realization for an arbitrary combiner
$\mathbf{v}_k$. -/
noncomputable def ulLevel4ConditionalSE {ιK ιMN : Type*}
    [Fintype ιK] [Fintype ιMN] [DecidableEq ιK] [DecidableEq ιMN]
    (tau_u tau_c rho_u sigma_n_sq : ℝ) (varsigma : ιK → ℝ) (v_k : ιMN → ℂ)
    (h_hat : ιK → ιMN → ℂ) (C : ιK → Matrix ιMN ιMN ℂ) (k : ιK) : ℝ :=
  (tau_u / tau_c) *
    Real.logb 2 (1 + ulLevel4ConditionalSINR rho_u sigma_n_sq varsigma v_k h_hat C k)

/-- Instantaneous effective SINR argument inside the expectation of the Level 4 C-MMSE uplink
spectral efficiency lower bound:
$$\mathrm{SINR}_{k, \mathtt{ul}}^{(4)} = \rho_u \varsigma_k \hat{\mathbf{h}}_k^H
\left(\rho_u \sum_{i \neq k} \varsigma_i \hat{\mathbf{h}}_i \hat{\mathbf{h}}_i^H +
\rho_u \sum_{i=1}^K \varsigma_i \mathbf{C}_i + \sigma_n^2 \mathbf{I}_{MN}\right)^{-1}
\hat{\mathbf{h}}_k.$$ -/
noncomputable def ulLevel4InstantaneousSINR {ιK ιMN : Type*}
    [Fintype ιK] [Fintype ιMN] [DecidableEq ιK] [DecidableEq ιMN]
    (rho_u sigma_n_sq : ℝ) (varsigma : ιK → ℝ)
    (h_hat : ιK → ιMN → ℂ) (C : ιK → Matrix ιMN ιMN ℂ) (k : ιK) : ℝ :=
  let M_interf : Matrix ιMN ιMN ℂ := ulLevel4InterfCov rho_u sigma_n_sq varsigma h_hat C k
  rho_u * varsigma k * (dotProduct (star (h_hat k)) (M_interf⁻¹.mulVec (h_hat k))).re

/-- Instantaneous uplink spectral efficiency realization
$\frac{\tau_u}{\tau_c} \log_2\left(1 + \mathrm{SINR}_{k, \mathtt{ul}}^{(4)}\right)$ for UE $k$ under
Level 4 C-MMSE processing. -/
noncomputable def ulLevel4InstantaneousSE {ιK ιMN : Type*}
    [Fintype ιK] [Fintype ιMN] [DecidableEq ιK] [DecidableEq ιMN]
    (tau_u tau_c rho_u sigma_n_sq : ℝ) (varsigma : ιK → ℝ)
    (h_hat : ιK → ιMN → ℂ) (C : ιK → Matrix ιMN ιMN ℂ) (k : ιK) : ℝ :=
  (tau_u / tau_c) *
    Real.logb 2 (1 + ulLevel4InstantaneousSINR rho_u sigma_n_sq varsigma h_hat C k)

private theorem posSemidef_sum_of_mem {ι ιM : Type*} {s : Finset ι}
    {A : ι → Matrix ιM ιM ℂ} (hA : ∀ i ∈ s, (A i).PosSemidef) : (∑ i ∈ s, A i).PosSemidef := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Matrix.PosSemidef.zero
  | @insert a t ha ih =>
    rw [Finset.sum_insert ha]
    exact (hA a (Finset.mem_insert_self a t)).add
      (ih fun i hi ↦ hA i (Finset.mem_insert_of_mem hi))

private theorem posSemidef_rho_smul_sum {ι ιM : Type*} (s : Finset ι)
    (rho_u : ℝ) (varsigma : ι → ℝ) {A : ι → Matrix ιM ιM ℂ}
    (hρς : ∀ i ∈ s, 0 ≤ rho_u * varsigma i) (hA : ∀ i ∈ s, (A i).PosSemidef) :
    (((rho_u : ℝ) : ℂ) • ∑ i ∈ s, ((varsigma i : ℝ) : ℂ) • A i).PosSemidef := by
  rw [Finset.smul_sum]
  refine posSemidef_sum_of_mem fun i hi ↦ ?_
  rw [smul_smul, ← Complex.ofReal_mul, Complex.coe_smul]
  exact (hA i hi).smul (hρς i hi)

/-- Positive definiteness of the Level 4 interference-plus-noise covariance matrix
`ulLevel4InterfCov` when error covariances are positive semidefinite, $\sigma_n^2 > 0$, and
$\rho_u \varsigma_i \ge 0$. -/
theorem ulLevel4InterfCov_posDef {ιK ιMN : Type*}
    [Fintype ιK] [Finite ιMN] [DecidableEq ιK] [DecidableEq ιMN]
    {rho_u sigma_n_sq : ℝ} {varsigma : ιK → ℝ} (h_hat : ιK → ιMN → ℂ)
    {C : ιK → Matrix ιMN ιMN ℂ} (k : ιK)
    (hC : ∀ i, (C i).PosSemidef) (hσ : 0 < sigma_n_sq)
    (hρς : ∀ i, 0 ≤ rho_u * varsigma i) :
    (ulLevel4InterfCov rho_u sigma_n_sq varsigma h_hat C k).PosDef := by
  have := Fintype.ofFinite ιMN
  unfold ulLevel4InterfCov
  have h1 : (((rho_u : ℝ) : ℂ) • ∑ i ∈ Finset.univ.erase k,
      ((varsigma i : ℝ) : ℂ) • Matrix.vecMulVec (h_hat i) (star (h_hat i))).PosSemidef :=
    posSemidef_rho_smul_sum _ rho_u varsigma (fun i _ ↦ hρς i)
      (fun i _ ↦ Matrix.posSemidef_vecMulVec_self_star (h_hat i))
  have h2 : (((rho_u : ℝ) : ℂ) • ∑ i : ιK, ((varsigma i : ℝ) : ℂ) • C i).PosSemidef :=
    posSemidef_rho_smul_sum Finset.univ rho_u varsigma (fun i _ ↦ hρς i) (fun i _ ↦ hC i)
  have h3 : (((sigma_n_sq : ℝ) : ℂ) • (1 : Matrix ιMN ιMN ℂ)).PosDef := by
    rw [Complex.coe_smul]
    exact Matrix.PosDef.one.smul hσ
  simpa [add_comm, add_left_comm, add_assoc] using h3.add_posSemidef (h1.add h2)

private theorem cmmseTotalCov_eq_interf_add {ιK ιMN : Type*}
    [Fintype ιK] [DecidableEq ιK] [DecidableEq ιMN]
    (rho_u : ℝ) (varsigma : ιK → ℝ) (h_hat : ιK → ιMN → ℂ)
    (C : ιK → Matrix ιMN ιMN ℂ) (k : ιK) :
    (∑ i : ιK, ((varsigma i * rho_u : ℝ) : ℂ) •
        (Matrix.vecMulVec (h_hat i) (star (h_hat i)) + C i)) + 1 =
      ulLevel4InterfCov rho_u 1 varsigma h_hat C k +
        (rho_u * varsigma k) • Matrix.vecMulVec (h_hat k) (star (h_hat k)) := by
  unfold ulLevel4InterfCov
  have hsplit : (∑ i : ιK, ((varsigma i * rho_u : ℝ) : ℂ) •
      (Matrix.vecMulVec (h_hat i) (star (h_hat i)) + C i)) =
      (∑ i : ιK, ((varsigma i * rho_u : ℝ) : ℂ) • Matrix.vecMulVec (h_hat i) (star (h_hat i))) +
      (∑ i : ιK, ((varsigma i * rho_u : ℝ) : ℂ) • C i) := by
    simp_rw [smul_add, Finset.sum_add_distrib]
  rw [hsplit, ← Finset.add_sum_erase _ _ (Finset.mem_univ k), Finset.smul_sum, Finset.smul_sum]
  have hterm : ∀ i : ιK, ((rho_u : ℝ) : ℂ) • ((varsigma i : ℝ) : ℂ) •
      Matrix.vecMulVec (h_hat i) (star (h_hat i)) =
      ((varsigma i * rho_u : ℝ) : ℂ) • Matrix.vecMulVec (h_hat i) (star (h_hat i)) := fun i ↦ by
    rw [smul_smul, ← Complex.ofReal_mul, mul_comm rho_u (varsigma i)]
  have htermC : ∀ i : ιK, ((rho_u : ℝ) : ℂ) • ((varsigma i : ℝ) : ℂ) • C i =
      ((varsigma i * rho_u : ℝ) : ℂ) • C i := fun i ↦ by
    rw [smul_smul, ← Complex.ofReal_mul, mul_comm rho_u (varsigma i)]
  simp_rw [hterm, htermC, Complex.ofReal_one, one_smul]
  rw [← Complex.coe_smul, mul_comm (varsigma k) rho_u]
  abel

/-- **Rank-1 Sherman–Morrison inverse-vector identity**: for any positive-definite Hermitian matrix
`M`, nonnegative scalar `γ ≥ 0`, and vector `b`,
`(M + γ • vecMulVec b (star b))⁻¹ *ᵥ b = ((1 + γ * (star b ⬝ᵥ M⁻¹ *ᵥ b).re)⁻¹ : ℝ) • (M⁻¹ *ᵥ b)`. -/
theorem posDef_add_smul_vecMulVec_inv_mulVec {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℂ} (hM : M.PosDef) {γ : ℝ} (hγ : 0 ≤ γ) (b : ι → ℂ) :
    (M + γ • Matrix.vecMulVec b (star b))⁻¹ *ᵥ b =
      ((1 + γ * (star b ⬝ᵥ (M⁻¹ *ᵥ b)).re)⁻¹ : ℝ) • (M⁻¹ *ᵥ b) := by
  let u : ι → ℂ := M⁻¹ *ᵥ b
  let β : ℝ := (star b ⬝ᵥ u).re
  have hβnn : 0 ≤ β := hM.re_star_dotProduct_inv_mulVec_nonneg b
  have h1γβ_pos : 0 < 1 + γ * β := by positivity
  have hβ_eq : star b ⬝ᵥ u = (β : ℂ) :=
    Complex.ext rfl (hM.inv.isHermitian.im_star_dotProduct_mulVec_mul_self b)
  have hdenom_eq : 1 + (γ : ℂ) * (star b ⬝ᵥ u) = ((1 + γ * β : ℝ) : ℂ) := by
    rw [hβ_eq]; push_cast; ring
  have hdenom_ne : 1 + (γ : ℂ) * (star b ⬝ᵥ u) ≠ 0 := by
    rw [hdenom_eq]; exact Complex.ofReal_ne_zero.mpr h1γβ_pos.ne'
  have hMunit : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det M).mp hM.isUnit
  have hinv := Matrix.add_smul_vecMulVec_star_inv hMunit hM.isHermitian (γ : ℂ) b hdenom_ne
  rw [← Complex.coe_smul (1 + γ * β)⁻¹ u, ← Complex.coe_smul γ (Matrix.vecMulVec b (star b)),
    hinv, Matrix.sub_mulVec, Matrix.smul_mulVec]
  have hu_dot : star u ⬝ᵥ b = (β : ℂ) := by
    rw [← hβ_eq, Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, hM.inv.isHermitian.eq]
  have hmul : Matrix.vecMulVec u (star u) *ᵥ b = (β : ℂ) • u := by
    ext i
    calc (Matrix.vecMulVec u (star u) *ᵥ b) i
        = ∑ j, u i * (star (u j) * b j) := by
          simp [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, mul_assoc]
      _ = u i * (star u ⬝ᵥ b) := by rw [← Finset.mul_sum]; rfl
      _ = ((β : ℂ) • u) i := by rw [hu_dot, mul_comm]; rfl
  have hsub : M⁻¹ *ᵥ b - ((γ : ℂ) / (1 + (γ : ℂ) * (star b ⬝ᵥ u)) * (β : ℂ)) • u =
      ((1 : ℂ) - (γ : ℂ) / (1 + (γ : ℂ) * (star b ⬝ᵥ u)) * (β : ℂ)) • u := by
    rw [sub_smul, one_smul]
  rw [hmul, smul_smul, hsub]; congr 1
  rw [hdenom_eq]; push_cast; field_simp [h1γβ_pos.ne']; ring

/-- **Level 4 Sherman–Morrison relation**: specializing `posDef_add_smul_vecMulVec_inv_mulVec` to
`M_interf = ulLevel4InterfCov rho_u sigma_n_sq varsigma h_hat C k`. -/
theorem ulLevel4_shermanMorrison_inv_mulVec {ιK ιMN : Type*}
    [Fintype ιK] [Fintype ιMN] [DecidableEq ιK] [DecidableEq ιMN]
    {rho_u sigma_n_sq : ℝ} {varsigma : ιK → ℝ} (h_hat : ιK → ιMN → ℂ)
    {C : ιK → Matrix ιMN ιMN ℂ} (k : ιK)
    (hC : ∀ i, (C i).PosSemidef) (hσ : 0 < sigma_n_sq) (hρς : ∀ i, 0 ≤ rho_u * varsigma i) :
    let M_interf := ulLevel4InterfCov rho_u sigma_n_sq varsigma h_hat C k
    (M_interf + (rho_u * varsigma k) • Matrix.vecMulVec (h_hat k) (star (h_hat k)))⁻¹ *ᵥ
        h_hat k =
      ((1 + rho_u * varsigma k * (star (h_hat k) ⬝ᵥ (M_interf⁻¹ *ᵥ h_hat k)).re)⁻¹ : ℝ) •
        (M_interf⁻¹ *ᵥ h_hat k) :=
  posDef_add_smul_vecMulVec_inv_mulVec
    (ulLevel4InterfCov_posDef h_hat k hC hσ hρς) (hρς k) (h_hat k)

/-- With `D_l = Finset.univ` and unit-noise normalization `sigma_n_sq = 1`, `cmmseCombiner` equals
the positive real scalar `(varsigma k * rho_u) / (1 + rho_u * varsigma k * β)` times
`M_interf⁻¹ *ᵥ h_hat k`. -/
theorem cmmseCombiner_eq_smul_inv_mulVec {ιK ιMN : Type*}
    [Fintype ιK] [Fintype ιMN] [DecidableEq ιK] [DecidableEq ιMN]
    {rho_u : ℝ} {varsigma : ιK → ℝ} (h_hat : ιK → ιMN → ℂ)
    {C : ιK → Matrix ιMN ιMN ℂ} (k : ιK)
    (hC : ∀ i, (C i).PosSemidef) (hρς : ∀ i, 0 ≤ rho_u * varsigma i) :
    let M_interf := ulLevel4InterfCov rho_u 1 varsigma h_hat C k
    let α : ℝ := (varsigma k * rho_u) /
      (1 + rho_u * varsigma k * (star (h_hat k) ⬝ᵥ (M_interf⁻¹ *ᵥ h_hat k)).re)
    cmmseCombiner rho_u Finset.univ varsigma h_hat C k = α • (M_interf⁻¹ *ᵥ h_hat k) := by
  intro M_interf α
  unfold cmmseCombiner
  rw [cmmseTotalCov_eq_interf_add,
    ulLevel4_shermanMorrison_inv_mulVec h_hat k hC one_pos hρς,
    ← Complex.coe_smul α, ← Complex.coe_smul _ (M_interf⁻¹ *ᵥ h_hat k),
    smul_smul, ← Complex.ofReal_mul, ← div_eq_mul_inv]

/-- Every linear combiner $\mathbf{v}_k$ has conditional Level 4 SINR at most
`ulLevel4InstantaneousSINR`. -/
theorem ulLevel4ConditionalSINR_le_instantaneous {ιK ιMN : Type*}
    [Fintype ιK] [Fintype ιMN] [DecidableEq ιK] [DecidableEq ιMN]
    {rho_u sigma_n_sq : ℝ} {varsigma : ιK → ℝ} (v_k : ιMN → ℂ)
    (h_hat : ιK → ιMN → ℂ) {C : ιK → Matrix ιMN ιMN ℂ} (k : ιK)
    (hC : ∀ i, (C i).PosSemidef) (hσ : 0 < sigma_n_sq) (hρς : ∀ i, 0 ≤ rho_u * varsigma i) :
    ulLevel4ConditionalSINR rho_u sigma_n_sq varsigma v_k h_hat C k ≤
      ulLevel4InstantaneousSINR rho_u sigma_n_sq varsigma h_hat C k := by
  unfold ulLevel4ConditionalSINR ulLevel4InstantaneousSINR
  have hM := ulLevel4InterfCov_posDef h_hat k hC hσ hρς
  have hgrq := hM.genRayleighQuotient_le v_k (h_hat k)
  simp only [RCLike.re_to_complex] at hgrq
  rw [mul_div_assoc]
  exact mul_le_mul_of_nonneg_left hgrq (hρς k)

/-- With `D_l = Finset.univ`, `sigma_n_sq = 1`, and `0 < rho_u * varsigma k`, `cmmseCombiner`
attains `ulLevel4InstantaneousSINR`. -/
theorem ulLevel4ConditionalSINR_cmmse_eq {ιK ιMN : Type*}
    [Fintype ιK] [Fintype ιMN] [DecidableEq ιK] [DecidableEq ιMN]
    {rho_u : ℝ} {varsigma : ιK → ℝ} (h_hat : ιK → ιMN → ℂ)
    {C : ιK → Matrix ιMN ιMN ℂ} (k : ιK)
    (hC : ∀ i, (C i).PosSemidef) (hρς : ∀ i, 0 ≤ rho_u * varsigma i)
    (hk : 0 < rho_u * varsigma k) :
    ulLevel4ConditionalSINR rho_u 1 varsigma
        (cmmseCombiner rho_u Finset.univ varsigma h_hat C k) h_hat C k =
      ulLevel4InstantaneousSINR rho_u 1 varsigma h_hat C k := by
  by_cases h0 : h_hat k = 0
  · simp [ulLevel4ConditionalSINR, ulLevel4InstantaneousSINR, h0]
  · have hM := ulLevel4InterfCov_posDef h_hat k hC one_pos hρς
    have hβnn : 0 ≤ (star (h_hat k) ⬝ᵥ
        ((ulLevel4InterfCov rho_u 1 varsigma h_hat C k)⁻¹ *ᵥ h_hat k)).re :=
      hM.inv.posSemidef.re_dotProduct_nonneg (h_hat k)
    have hden_pos : 0 < 1 + rho_u * varsigma k * (star (h_hat k) ⬝ᵥ
        ((ulLevel4InterfCov rho_u 1 varsigma h_hat C k)⁻¹ *ᵥ h_hat k)).re := by positivity
    have hα_pos : 0 < (varsigma k * rho_u) / (1 + rho_u * varsigma k * (star (h_hat k) ⬝ᵥ
        ((ulLevel4InterfCov rho_u 1 varsigma h_hat C k)⁻¹ *ᵥ h_hat k)).re) :=
      div_pos (by linarith) hden_pos
    have hc_ne : ((varsigma k * rho_u / (1 + rho_u * varsigma k * (star (h_hat k) ⬝ᵥ
        ((ulLevel4InterfCov rho_u 1 varsigma h_hat C k)⁻¹ *ᵥ h_hat k)).re) : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr hα_pos.ne'
    have heq := hM.genRayleighQuotient_smul_inv_mulVec_eq h0 hc_ne
    simp only [RCLike.re_to_complex] at heq
    rw [cmmseCombiner_eq_smul_inv_mulVec h_hat k hC hρς]
    unfold ulLevel4ConditionalSINR ulLevel4InstantaneousSINR
    dsimp only
    rw [← Complex.coe_smul, mul_div_assoc, heq]

/-- **Global SINR Optimality of C-MMSE Combining**: with `D_l = Finset.univ`, unit-noise
normalization `sigma_n_sq = 1`, and `0 < rho_u * varsigma k`, `cmmseCombiner` globally maximizes
`ulLevel4ConditionalSINR` over all combining vectors $\mathbf{v}_k \in \mathbb{C}^{MN}$. -/
theorem ulLevel4ConditionalSINR_le_cmmse {ιK ιMN : Type*}
    [Fintype ιK] [Fintype ιMN] [DecidableEq ιK] [DecidableEq ιMN]
    {rho_u : ℝ} {varsigma : ιK → ℝ} (v_k : ιMN → ℂ) (h_hat : ιK → ιMN → ℂ)
    {C : ιK → Matrix ιMN ιMN ℂ} (k : ιK)
    (hC : ∀ i, (C i).PosSemidef) (hρς : ∀ i, 0 ≤ rho_u * varsigma i)
    (hk : 0 < rho_u * varsigma k) :
    ulLevel4ConditionalSINR rho_u 1 varsigma v_k h_hat C k ≤
      ulLevel4ConditionalSINR rho_u 1 varsigma
        (cmmseCombiner rho_u Finset.univ varsigma h_hat C k) h_hat C k :=
  (ulLevel4ConditionalSINR_le_instantaneous v_k h_hat k hC one_pos hρς).trans_eq
    (ulLevel4ConditionalSINR_cmmse_eq h_hat k hC hρς hk).symm

/-- Hermitian MSE quadratic form $\Re(\mathbf{v}^H \mathbf{M} \mathbf{v} - 2 \Re(\mathbf{v}^H
\mathbf{b}) + 1)$ for a positive-definite covariance matrix $\mathbf{M}$ and signal correlation
vector $\mathbf{b}$. -/
def mseQuadForm {ι : Type*} [Fintype ι] (M : Matrix ι ι ℂ) (b v : ι → ℂ) : ℝ :=
  (star v ⬝ᵥ (M *ᵥ v)).re - 2 * (star v ⬝ᵥ b).re + 1

private theorem posDef_mseQuadForm_sub_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℂ} (hM : M.PosDef) (b v : ι → ℂ) :
    mseQuadForm M b v - mseQuadForm M b (M⁻¹ *ᵥ b) =
      (star (v - M⁻¹ *ᵥ b) ⬝ᵥ (M *ᵥ (v - M⁻¹ *ᵥ b))).re := by
  let w : ι → ℂ := M⁻¹ *ᵥ b
  have hMunit : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det M).mp hM.isUnit
  have hMw : M *ᵥ w = b := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv M hMunit, Matrix.one_mulVec]
  have hwMv : star w ⬝ᵥ (M *ᵥ v) = star (star v ⬝ᵥ b) := by
    have hwM : star w ᵥ* M = star b := by
      calc star w ᵥ* M = star w ᵥ* Mᴴ := by rw [hM.isHermitian.eq]
        _ = star (M *ᵥ w) := (Matrix.star_mulVec M w).symm
        _ = star b := by rw [hMw]
    rw [Matrix.dotProduct_mulVec, hwM, Matrix.star_dotProduct, dotProduct_comm]
  have hw_sym : star w ⬝ᵥ b = star b ⬝ᵥ w := by
    rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, hM.inv.isHermitian.eq]
  have hre_conj : (star (star v ⬝ᵥ b)).re = (star v ⬝ᵥ b).re := by simp
  have hre_sub : (star (v - w) ⬝ᵥ (M *ᵥ (v - w))).re =
      (star v ⬝ᵥ (M *ᵥ v)).re - 2 * (star v ⬝ᵥ b).re + (star w ⬝ᵥ b).re := by
    rw [Matrix.mulVec_sub, hMw, star_sub, sub_dotProduct, dotProduct_sub, dotProduct_sub,
      hwMv]
    simp only [Complex.sub_re, hre_conj]
    ring
  unfold mseQuadForm
  rw [hre_sub, hMw, hw_sym]
  have hw_eq : star w ⬝ᵥ b = star b ⬝ᵥ w := hw_sym
  rw [← hw_eq]; ring

/-- **Global MSE Minimization**: for any positive-definite matrix `M` and signal correlation `b`,
`M⁻¹ *ᵥ b` globally minimizes `mseQuadForm M b v` over all `v`. -/
theorem posDef_mseQuadForm_inv_mulVec_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℂ} (hM : M.PosDef) (b v : ι → ℂ) :
    mseQuadForm M b (M⁻¹ *ᵥ b) ≤ mseQuadForm M b v := by
  have hnn : 0 ≤ (star (v - M⁻¹ *ᵥ b) ⬝ᵥ (M *ᵥ (v - M⁻¹ *ᵥ b))).re :=
    hM.posSemidef.re_dotProduct_nonneg _
  linarith [posDef_mseQuadForm_sub_eq hM b v]

private theorem cmmseTotalCov_posDef {ιK ιMN : Type*} [DecidableEq ιMN]
    (rho_u : ℝ) (D_l : Finset ιK) (varsigma : ιK → ℝ) (h_hat : ιK → ιMN → ℂ)
    {C : ιK → Matrix ιMN ιMN ℂ} (hC : ∀ i ∈ D_l, (C i).PosSemidef)
    (hρς : ∀ i ∈ D_l, 0 ≤ rho_u * varsigma i) :
    ((∑ i ∈ D_l, ((varsigma i * rho_u : ℝ) : ℂ) •
        (Matrix.vecMulVec (h_hat i) (star (h_hat i)) + C i)) + 1).PosDef := by
  have hsum : (∑ i ∈ D_l, ((varsigma i * rho_u : ℝ) : ℂ) •
      (Matrix.vecMulVec (h_hat i) (star (h_hat i)) + C i)).PosSemidef := by
    refine posSemidef_sum_of_mem fun i hi ↦ ?_
    have hcoeff : 0 ≤ varsigma i * rho_u := by linarith [hρς i hi]
    rw [Complex.coe_smul]
    exact ((Matrix.posSemidef_vecMulVec_self_star (h_hat i)).add (hC i hi)).smul hcoeff
  simpa [add_comm] using Matrix.PosDef.one.add_posSemidef hsum

/-- **C-MMSE MSE minimization**: `cmmseCombiner` minimizes `mseQuadForm M_tot b_k v` where
`M_tot = ∑ i ∈ D_l, varsigma i * rho_u • (h_hat i h_hat iᴴ + C i) + 1` and
`b_k = (varsigma k * rho_u) • h_hat k`. -/
theorem cmmseCombiner_minimizes_mseQuadForm {ιK ιMN : Type*} [Fintype ιMN] [DecidableEq ιMN]
    (rho_u : ℝ) (D_l : Finset ιK) (varsigma : ιK → ℝ) (h_hat : ιK → ιMN → ℂ)
    {C : ιK → Matrix ιMN ιMN ℂ} (k : ιK) (hC : ∀ i ∈ D_l, (C i).PosSemidef)
    (hρς : ∀ i ∈ D_l, 0 ≤ rho_u * varsigma i) (v : ιMN → ℂ) :
    let M_tot := (∑ i ∈ D_l, ((varsigma i * rho_u : ℝ) : ℂ) •
      (Matrix.vecMulVec (h_hat i) (star (h_hat i)) + C i)) + 1
    let b_k := ((varsigma k * rho_u : ℝ) : ℂ) • h_hat k
    mseQuadForm M_tot b_k (cmmseCombiner rho_u D_l varsigma h_hat C k) ≤
      mseQuadForm M_tot b_k v := by
  intro M_tot b_k
  have hc : cmmseCombiner rho_u D_l varsigma h_hat C k = M_tot⁻¹ *ᵥ b_k := by
    unfold cmmseCombiner; rw [Matrix.mulVec_smul]
  rw [hc]
  exact posDef_mseQuadForm_inv_mulVec_le
    (cmmseTotalCov_posDef rho_u D_l varsigma h_hat hC hρς) b_k v

/-- Rescaling `cmmseCombiner` by `(Real.sqrt (rho_u * varsigma k))⁻¹` minimizes the unit-symbol
MSE quadratic form with signal correlation $\sqrt{\rho_u \varsigma_k} \hat{\mathbf{h}}_k$. -/
theorem cmmseCombiner_rescaled_minimizes_unitSymbol_mseQuadForm {ιK ιMN : Type*}
    [Fintype ιMN] [DecidableEq ιMN]
    {rho_u : ℝ} (D_l : Finset ιK) {varsigma : ιK → ℝ} (h_hat : ιK → ιMN → ℂ)
    {C : ιK → Matrix ιMN ιMN ℂ} (k : ιK) (hC : ∀ i ∈ D_l, (C i).PosSemidef)
    (hρς : ∀ i ∈ D_l, 0 ≤ rho_u * varsigma i) (hk : 0 < rho_u * varsigma k) (v : ιMN → ℂ) :
    let M_tot := (∑ i ∈ D_l, ((varsigma i * rho_u : ℝ) : ℂ) •
      (Matrix.vecMulVec (h_hat i) (star (h_hat i)) + C i)) + 1
    let b_unit := ((Real.sqrt (rho_u * varsigma k) : ℝ) : ℂ) • h_hat k
    mseQuadForm M_tot b_unit
        (((Real.sqrt (rho_u * varsigma k))⁻¹ : ℝ) • cmmseCombiner rho_u D_l varsigma h_hat C k) ≤
      mseQuadForm M_tot b_unit v := by
  intro M_tot b_unit
  have hsne : Real.sqrt (rho_u * varsigma k) ≠ 0 := (Real.sqrt_pos.mpr hk).ne'
  have hc : ((Real.sqrt (rho_u * varsigma k))⁻¹ : ℝ) •
      cmmseCombiner rho_u D_l varsigma h_hat C k = M_tot⁻¹ *ᵥ b_unit := by
    unfold cmmseCombiner
    rw [← Complex.coe_smul, smul_smul, ← Complex.ofReal_mul, Matrix.mulVec_smul]
    congr 2
    rw [inv_mul_eq_iff_eq_mul₀ hsne, Real.mul_self_sqrt hk.le, mul_comm]
  rw [hc]
  exact posDef_mseQuadForm_inv_mulVec_le (cmmseTotalCov_posDef rho_u D_l varsigma h_hat hC hρς)
    b_unit v

/-- Nonnegativity of `ulLevel4InstantaneousSINR`. -/
theorem ulLevel4InstantaneousSINR_nonneg {ιK ιMN : Type*}
    [Fintype ιK] [Fintype ιMN] [DecidableEq ιK] [DecidableEq ιMN]
    {rho_u sigma_n_sq : ℝ} {varsigma : ιK → ℝ} (h_hat : ιK → ιMN → ℂ)
    {C : ιK → Matrix ιMN ιMN ℂ} (k : ιK)
    (hC : ∀ i, (C i).PosSemidef) (hσ : 0 < sigma_n_sq) (hρς : ∀ i, 0 ≤ rho_u * varsigma i) :
    0 ≤ ulLevel4InstantaneousSINR rho_u sigma_n_sq varsigma h_hat C k := by
  unfold ulLevel4InstantaneousSINR
  have hM := ulLevel4InterfCov_posDef h_hat k hC hσ hρς
  exact mul_nonneg (hρς k) (hM.inv.posSemidef.re_dotProduct_nonneg (h_hat k))

/-- Nonnegativity of `ulLevel4InstantaneousSE`. -/
theorem ulLevel4InstantaneousSE_nonneg {ιK ιMN : Type*}
    [Fintype ιK] [Fintype ιMN] [DecidableEq ιK] [DecidableEq ιMN]
    {tau_u tau_c rho_u sigma_n_sq : ℝ} (hτ : 0 ≤ tau_u / tau_c)
    {varsigma : ιK → ℝ} (h_hat : ιK → ιMN → ℂ) {C : ιK → Matrix ιMN ιMN ℂ} (k : ιK)
    (hC : ∀ i, (C i).PosSemidef) (hσ : 0 < sigma_n_sq) (hρς : ∀ i, 0 ≤ rho_u * varsigma i) :
    0 ≤ ulLevel4InstantaneousSE tau_u tau_c rho_u sigma_n_sq varsigma h_hat C k := by
  unfold ulLevel4InstantaneousSE
  have hsinr := ulLevel4InstantaneousSINR_nonneg h_hat k hC hσ hρς
  exact mul_nonneg hτ (Real.logb_nonneg (by norm_num) (by linarith))

/-- **Non-vacuity witness for Level 4 C-MMSE optimality** ($M = 2$ APs, $N = 1$ antenna/AP,
$K = 2$ UEs): with non-orthogonal channel estimates $\hat{\mathbf{h}}_0 = [1, i]^T$,
$\hat{\mathbf{h}}_1 = [1, 1]^T$ and error covariance $\mathbf{C}_0 = \mathbf{I}_2$,
$\mathbf{M}_{\mathrm{interf}}$ is positive definite and non-diagonal, `cmmseCombiner` attains the
exact maximum conditional SINR $3/4 = \mathrm{SINR}_{0, \mathtt{ul}}^{(4)}$, and strictly
outperforms MR combining ($2/3 < 3/4$). -/
theorem exists_cmmse_level4_witness :
    let rho_u : ℝ := 1
    let varsigma : Fin 2 → ℝ := fun _ ↦ 1
    let h_hat : Fin 2 → Fin 2 → ℂ := ![![1, Complex.I], ![1, 1]]
    let C : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ := ![1, 0]
    let M_interf := ulLevel4InterfCov rho_u 1 varsigma h_hat C 0
    let v_cmmse := cmmseCombiner rho_u Finset.univ varsigma h_hat C 0
    let v_mr := h_hat 0
    M_interf.PosDef ∧ M_interf 0 1 ≠ 0 ∧
      ulLevel4ConditionalSINR rho_u 1 varsigma v_cmmse h_hat C 0 = 3 / 4 ∧
      ulLevel4InstantaneousSINR rho_u 1 varsigma h_hat C 0 = 3 / 4 ∧
      ulLevel4ConditionalSINR rho_u 1 varsigma v_mr h_hat C 0 <
        ulLevel4ConditionalSINR rho_u 1 varsigma v_cmmse h_hat C 0 := by
  intro rho_u varsigma h_hat C M_interf v_cmmse v_mr
  have hC : ∀ i : Fin 2, (C i).PosSemidef := fun i ↦ by
    fin_cases i
    · exact Matrix.PosDef.one.posSemidef
    · exact Matrix.PosSemidef.zero
  have hρς : ∀ i : Fin 2, 0 ≤ rho_u * varsigma i := fun _ ↦ by norm_num [rho_u, varsigma]
  have hM := ulLevel4InterfCov_posDef h_hat 0 hC one_pos hρς
  have hMeq : M_interf = !![(3 : ℂ), 1; 1, 3] := by
    have herase : (Finset.univ : Finset (Fin 2)).erase 0 = {1} := by decide
    ext i j
    simp only [M_interf, ulLevel4InterfCov, herase, Finset.sum_singleton, Matrix.add_apply,
      Matrix.smul_apply, Matrix.vecMulVec_apply, Matrix.one_apply,
      Fin.sum_univ_two, rho_u, varsigma, h_hat, C]
    fin_cases i <;> fin_cases j <;> norm_num
  have h01 : M_interf 0 1 ≠ 0 := by rw [hMeq]; simp
  let w : Fin 2 → ℂ := ((1 / 8 : ℝ) : ℂ) • ![3 - Complex.I, -1 + 3 * Complex.I]
  have hMw : M_interf *ᵥ w = h_hat 0 := by
    rw [hMeq]; ext i; fin_cases i <;>
      simp [w, h_hat, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> ring_nf
  have hMinv : M_interf⁻¹ *ᵥ h_hat 0 = w := by
    calc M_interf⁻¹ *ᵥ h_hat 0 = M_interf⁻¹ *ᵥ (M_interf *ᵥ w) := by rw [hMw]
      _ = w := by rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _
          ((Matrix.isUnit_iff_isUnit_det _).mp hM.isUnit), Matrix.one_mulVec]
  have hinst : ulLevel4InstantaneousSINR rho_u 1 varsigma h_hat C 0 = 3 / 4 := by
    unfold ulLevel4InstantaneousSINR
    dsimp only
    change rho_u * varsigma 0 * (star (h_hat 0) ⬝ᵥ (M_interf⁻¹ *ᵥ h_hat 0)).re = 3 / 4
    rw [hMinv]
    simp only [rho_u, varsigma, w, h_hat, dotProduct, Fin.sum_univ_two, Pi.star_apply,
      Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one]
    have hcalc : (1 : ℂ) * (((1 / 8 : ℝ) : ℂ) * (3 - Complex.I)) +
        star Complex.I * (((1 / 8 : ℝ) : ℂ) * (-1 + 3 * Complex.I)) = ((3 / 4 : ℝ) : ℂ) := by
      simp only [Complex.star_def, Complex.conj_I]; push_cast; ring_nf; simp [Complex.I_sq]; ring
    simp only [one_mul, star_one] at hcalc ⊢
    rw [hcalc, Complex.ofReal_re]
  have hcmmse : ulLevel4ConditionalSINR rho_u 1 varsigma v_cmmse h_hat C 0 = 3 / 4 := by
    rw [← hinst]
    exact ulLevel4ConditionalSINR_cmmse_eq h_hat 0 hC hρς (by norm_num [rho_u, varsigma])
  have hmr : ulLevel4ConditionalSINR rho_u 1 varsigma v_mr h_hat C 0 <
      ulLevel4ConditionalSINR rho_u 1 varsigma v_cmmse h_hat C 0 := by
    rw [hcmmse]
    unfold ulLevel4ConditionalSINR
    dsimp only
    change rho_u * varsigma 0 * ‖star v_mr ⬝ᵥ h_hat 0‖ ^ 2 /
        (star v_mr ⬝ᵥ (M_interf *ᵥ v_mr)).re < 3 / 4
    rw [hMeq]
    have hnum : star v_mr ⬝ᵥ h_hat 0 = (2 : ℂ) := by
      simp [v_mr, h_hat, dotProduct, Fin.sum_univ_two]; ring_nf
    have hden : (star v_mr ⬝ᵥ (!![(3 : ℂ), 1; 1, 3] *ᵥ v_mr)).re = 6 := by
      simp [v_mr, h_hat, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring_nf
    rw [hnum, hden]; norm_num [rho_u, varsigma]
  exact ⟨hM, h01, hcmmse, hinst, hmr⟩

/-! ## Level 3: Local Processing and Large-Scale Fading Decoding (Eqs. 21–26) -/

/-- Local symbol estimate $\hat{s}_{k\ell}$ of $s_k$ computed at AP $\ell \in \mathcal{M}_k$:
$$\hat{s}_{k\ell} = \sqrt{\rho_u \varsigma_k} \mathbf{v}_{k\ell}^H \mathbf{h}_{k\ell} s_k +
\sqrt{\rho_u} \mathbf{v}_{k\ell}^H \sum_{i \in \mathcal{D}_\ell \setminus \{k\}}
\sqrt{\varsigma_i} \mathbf{h}_{i\ell} s_i + \mathbf{v}_{k\ell}^H \mathbf{n}_\ell.$$ -/
noncomputable def ulLocalEstimate {ιK ιN : Type*} [Fintype ιN] [DecidableEq ιK]
    (rho_u : ℝ) (D_l : Finset ιK) (varsigma : ιK → ℝ)
    (v_kl : ιN → ℂ) (h_l : ιK → ιN → ℂ) (s : ιK → ℂ) (n_l : ιN → ℂ) (k : ιK) : ℂ :=
  (Real.sqrt (rho_u * varsigma k) : ℂ) * dotProduct (star v_kl) (h_l k) * s k +
    (Real.sqrt rho_u : ℂ) *
      (∑ i ∈ D_l.erase k, (Real.sqrt (varsigma i) : ℂ) * dotProduct (star v_kl) (h_l i) * s i) +
    dotProduct (star v_kl) n_l

/-- Local maximum-ratio (MR) receive combining vector
$\mathbf{v}_{k\ell}^{\mathtt{MR}} = \hat{\mathbf{h}}_{k\ell} \in \mathbb{C}^N$ at AP $\ell$. -/
def mrLocalCombiner {ιN : Type*} (h_hat_kl : ιN → ℂ) : ιN → ℂ := h_hat_kl

/-- Local MMSE (L-MMSE) receive combining vector
$\mathbf{v}_{k\ell}^{\mathtt{L-MMSE}} = \varsigma_k \rho_u \left(\sum_{i=1}^K \varsigma_i \rho_u
(\hat{\mathbf{h}}_{i\ell} \hat{\mathbf{h}}_{i\ell}^H + \mathbf{C}_{i\ell}) +
\mathbf{I}_N\right)^{-1} \hat{\mathbf{h}}_{k\ell}$ at AP $\ell$. -/
noncomputable def lmmseCombiner {ιK ιN : Type*} [Fintype ιK] [Fintype ιN] [DecidableEq ιN]
    (rho_u : ℝ) (varsigma : ιK → ℝ)
    (h_hat_l : ιK → ιN → ℂ) (C_l : ιK → Matrix ιN ιN ℂ) (k : ιK) : ιN → ℂ :=
  ((varsigma k * rho_u : ℝ) : ℂ) •
    ((∑ i : ιK, ((varsigma i * rho_u : ℝ) : ℂ) •
        (Matrix.vecMulVec (h_hat_l i) (star (h_hat_l i)) + C_l i)) + 1)⁻¹.mulVec (h_hat_l k)

/-- Local partial MMSE (LP-MMSE) receive combining vector
$\mathbf{v}_{k\ell}^{\mathtt{LP-MMSE}} = \varsigma_k \rho_u \left(\sum_{i \in \mathcal{D}_\ell}
\varsigma_i \rho_u (\hat{\mathbf{h}}_{i\ell} \hat{\mathbf{h}}_{i\ell}^H + \mathbf{C}_{i\ell}) +
\mathbf{I}_N\right)^{-1} \hat{\mathbf{h}}_{k\ell}$ suppressing interference only from
$\mathcal{D}_\ell$. -/
noncomputable def lpmmseCombiner {ιK ιN : Type*} [Fintype ιN] [DecidableEq ιN]
    (rho_u : ℝ) (D_l : Finset ιK) (varsigma : ιK → ℝ)
    (h_hat_l : ιK → ιN → ℂ) (C_l : ιK → Matrix ιN ιN ℂ) (k : ιK) : ιN → ℂ :=
  ((varsigma k * rho_u : ℝ) : ℂ) •
    ((∑ i ∈ D_l, ((varsigma i * rho_u : ℝ) : ℂ) •
        (Matrix.vecMulVec (h_hat_l i) (star (h_hat_l i)) + C_l i)) + 1)⁻¹.mulVec (h_hat_l k)

/-- When AP $\ell$ serves all $K$ UEs ($\mathcal{D}_\ell = \mathcal{K}$), LP-MMSE coincides
identically with full L-MMSE. -/
@[simp]
theorem lpmmseCombiner_univ_eq_lmmseCombiner {ιK ιN : Type*}
    [Fintype ιK] [Fintype ιN] [DecidableEq ιN]
    (rho_u : ℝ) (varsigma : ιK → ℝ)
    (h_hat_l : ιK → ιN → ℂ) (C_l : ιK → Matrix ιN ιN ℂ) (k : ιK) :
    lpmmseCombiner rho_u Finset.univ varsigma h_hat_l C_l k =
      lmmseCombiner rho_u varsigma h_hat_l C_l k := by
  rfl

/-- Effective scalar channel $g_{ki, \ell} = \mathbf{v}_{k\ell}^H \mathbf{h}_{i\ell}$ between UE
$i$ and AP $\ell$ after local receive combining for UE $k$. -/
def ulEffectiveLocalChannel {ιN : Type*} [Fintype ιN] (v_kl h_il : ιN → ℂ) : ℂ :=
  dotProduct (star v_kl) h_il

/-- Level 3 LSFD symbol estimate $\hat{s}_k = \sum_{\ell \in \mathcal{M}_k} a_{k\ell}^*
\hat{s}_{k\ell}$ formed at the CPU by linearly combining the local AP estimates. -/
def ulLSFDEstimate {ιM : Type*} (M_k : Finset ιM) (a_k s_hat_k : ιM → ℂ) : ℂ :=
  ∑ l ∈ M_k, star (a_k l) * s_hat_k l

/-- Exact decomposition of the Level 3 LSFD symbol estimate into desired signal, inter-user
interference, and effective postcoded noise. -/
theorem ulLSFDEstimate_eq_decomp {ιM ιK ιN : Type*} [Fintype ιN] [DecidableEq ιK]
    (M_k : Finset ιM) (D : Finset ιK) (rho_u : ℝ) (varsigma : ιK → ℝ)
    (a_k : ιM → ℂ) (v_k : ιM → ιN → ℂ) (h : ιK → ιM → ιN → ℂ)
    (s : ιK → ℂ) (n : ιM → ιN → ℂ) (k : ιK) :
    ulLSFDEstimate M_k a_k
      (fun l => ulLocalEstimate rho_u D varsigma (v_k l) (fun i => h i l) s (n l) k) =
    (Real.sqrt (rho_u * varsigma k) : ℂ) *
      (∑ l ∈ M_k, star (a_k l) * ulEffectiveLocalChannel (v_k l) (h k l)) * s k +
    (Real.sqrt rho_u : ℂ) *
      (∑ i ∈ D.erase k, (Real.sqrt (varsigma i) : ℂ) *
        (∑ l ∈ M_k, star (a_k l) * ulEffectiveLocalChannel (v_k l) (h i l)) * s i) +
    (∑ l ∈ M_k, star (a_k l) * dotProduct (star (v_k l)) (n l)) := by
  unfold ulLSFDEstimate ulLocalEstimate ulEffectiveLocalChannel
  simp only [mul_add, Finset.sum_add_distrib]; congr 1; congr 1
  · rw [Finset.mul_sum, Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  · rw [Finset.mul_sum]
    have hswap : ∀ l ∈ M_k, star (a_k l) * ((Real.sqrt rho_u : ℂ) * ∑ i ∈ D.erase k,
        (Real.sqrt (varsigma i) : ℂ) * dotProduct (star (v_k l)) (h i l) * s i) =
      ∑ i ∈ D.erase k, (Real.sqrt rho_u : ℂ) * ((Real.sqrt (varsigma i) : ℂ) *
        (star (a_k l) * dotProduct (star (v_k l)) (h i l)) * s i) := fun l _ ↦ by
      rw [Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [Finset.sum_congr rfl hswap, Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ by
      rw [← Finset.mul_sum, ← Finset.sum_mul, ← Finset.mul_sum]

/-- Total interference-plus-noise covariance matrix
$\mathbf{M}_k = \sum_{i \in \mathcal{D}_\ell} \rho_u \varsigma_i
\mathbb{E}\{\mathbf{g}_{ki} \mathbf{g}_{ki}^H\} + \mathbf{D}_k \in \mathbb{C}^{M_k \times M_k}$
entering the Level 3 LSFD generalized Rayleigh quotient. -/
noncomputable def lsfdTotalCov {ιM ιK : Type*} (D_l : Finset ιK) (rho_u : ℝ)
    (varsigma : ιK → ℝ) (E_g_outer : ιK → Matrix ιM ιM ℂ)
    (D_k : Matrix ιM ιM ℂ) : Matrix ιM ιM ℂ :=
  (∑ i ∈ D_l, ((rho_u * varsigma i : ℝ) : ℂ) • E_g_outer i) + D_k

/-- Expansion of $\Re(\mathbf{a}_k^H \mathbf{M}_k \mathbf{a}_k)$ into per-user received powers
plus postcoded noise variance. -/
theorem lsfdTotalCov_quadForm_re {ιM ιK : Type*} [Fintype ιM]
    (D_l : Finset ιK) (rho_u : ℝ) (varsigma : ιK → ℝ)
    (a_k : ιM → ℂ) (E_g_outer : ιK → Matrix ιM ιM ℂ) (D_k : Matrix ιM ιM ℂ) :
    (star a_k ⬝ᵥ (lsfdTotalCov D_l rho_u varsigma E_g_outer D_k *ᵥ a_k)).re =
      (∑ i ∈ D_l, rho_u * varsigma i * (star a_k ⬝ᵥ (E_g_outer i *ᵥ a_k)).re) +
        (star a_k ⬝ᵥ (D_k *ᵥ a_k)).re := by
  unfold lsfdTotalCov
  rw [Matrix.add_mulVec, dotProduct_add, Complex.add_re, Matrix.sum_mulVec, dotProduct_sum,
    Complex.re_sum]
  refine congrArg (· + _) (Finset.sum_congr rfl fun i _ ↦ ?_)
  rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, Complex.re_ofReal_mul]

/-- Effective uplink SINR for UE $k$ under Level 3 local processing and complex LSFD weight
vector $\mathbf{a}_k \in \mathbb{C}^{M_k}$. -/
noncomputable def ulLevel3SINR {ιM ιK : Type*} [Fintype ιM]
    (D_l : Finset ιK) (rho_u : ℝ) (varsigma : ιK → ℝ)
    (a_k mean_g_kk : ιM → ℂ) (E_g_outer : ιK → Matrix ιM ιM ℂ)
    (D_k : Matrix ιM ιM ℂ) (k : ιK) : ℝ :=
  (rho_u * varsigma k * ‖star a_k ⬝ᵥ mean_g_kk‖ ^ 2) /
    ((star a_k ⬝ᵥ (lsfdTotalCov D_l rho_u varsigma E_g_outer D_k *ᵥ a_k)).re -
      rho_u * varsigma k * ‖star a_k ⬝ᵥ mean_g_kk‖ ^ 2)

/-- Achievable uplink spectral efficiency
$\mathrm{SE}_{k, \mathtt{ul}}^{(3)} = \frac{\tau_u}{\tau_c}
\log_2\left(1 + \mathrm{SINR}_{k, \mathtt{ul}}^{(3)}(\mathbf{a}_k)\right)$ under Level 3
processing. -/
noncomputable def ulLevel3SE {ιM ιK : Type*} [Fintype ιM]
    (tau_u tau_c : ℝ) (D_l : Finset ιK) (rho_u : ℝ) (varsigma : ιK → ℝ)
    (a_k mean_g_kk : ιM → ℂ) (E_g_outer : ιK → Matrix ιM ιM ℂ)
    (D_k : Matrix ιM ιM ℂ) (k : ιK) : ℝ :=
  (tau_u / tau_c) *
    Real.logb 2 (1 + ulLevel3SINR D_l rho_u varsigma a_k mean_g_kk E_g_outer D_k k)

/-- Optimal LSFD weight vector
$\mathbf{a}_k^{\mathtt{opt}} = \mathbf{M}_k^{-1} \mathbb{E}\{\mathbf{g}_{kk}\}$ maximizing the
complex Hermitian generalized Rayleigh quotient in Level 3 processing. -/
noncomputable def optimalLSFDWeight {ιM ιK : Type*} [Fintype ιM] [DecidableEq ιM]
    (D_l : Finset ιK) (rho_u : ℝ) (varsigma : ιK → ℝ)
    (E_g_outer : ιK → Matrix ιM ιM ℂ) (D_k : Matrix ιM ιM ℂ) (mean_g_kk : ιM → ℂ) : ιM → ℂ :=
  (lsfdTotalCov D_l rho_u varsigma E_g_outer D_k)⁻¹ *ᵥ mean_g_kk

/-- Nonnegativity of `ulLevel3SINR` when $\mathbf{M}_k$ and the residual matrix
$\mathbf{M}_k - \rho_u \varsigma_k \mathbb{E}\{\mathbf{g}_{kk}\} \mathbb{E}\{\mathbf{g}_{kk}\}^H$
are positive definite and $\rho_u \varsigma_k \ge 0$. -/
theorem ulLevel3SINR_nonneg {ιM ιK : Type*} [Fintype ιM]
    (D_l : Finset ιK) {rho_u : ℝ} {varsigma : ιK → ℝ}
    (a_k mean_g_kk : ιM → ℂ) (E_g_outer : ιK → Matrix ιM ιM ℂ)
    (D_k : Matrix ιM ιM ℂ) (k : ιK)
    (hM : (lsfdTotalCov D_l rho_u varsigma E_g_outer D_k).PosDef)
    (hc : 0 ≤ rho_u * varsigma k)
    (hsub : (lsfdTotalCov D_l rho_u varsigma E_g_outer D_k -
      ((rho_u * varsigma k : ℝ) : ℂ) • Matrix.vecMulVec mean_g_kk (star mean_g_kk)).PosDef) :
    0 ≤ ulLevel3SINR D_l rho_u varsigma a_k mean_g_kk E_g_outer D_k k := by
  classical
  unfold ulLevel3SINR
  set M := lsfdTotalCov D_l rho_u varsigma E_g_outer D_k
  have hgap := (hM.sub_smul_vecMulVec_posDef_iff (rho_u * varsigma k) mean_g_kk).mp hsub
  by_cases ha : a_k = 0
  · subst ha; simp
  · have hαpos := hM.re_dotProduct_pos ha
    have hmul := mul_le_mul_of_nonneg_left (hM.norm_dotProduct_sq_le_quadForm_mul_inv a_k mean_g_kk)
      hc
    simp only [RCLike.re_to_complex] at hαpos hgap hmul
    exact div_nonneg (mul_nonneg hc (sq_nonneg _)) (by nlinarith)

/-- **Closed-form optimal Level 3 LSFD SINR** at `optimalLSFDWeight`. -/
theorem ulLevel3SINR_optimalLSFDWeight_eq {ιM ιK : Type*} [Fintype ιM] [DecidableEq ιM]
    (D_l : Finset ιK) (rho_u : ℝ) (varsigma : ιK → ℝ)
    {mean_g_kk : ιM → ℂ} (E_g_outer : ιK → Matrix ιM ιM ℂ)
    (D_k : Matrix ιM ιM ℂ) (k : ιK)
    (hM : (lsfdTotalCov D_l rho_u varsigma E_g_outer D_k).PosDef)
    (hg : mean_g_kk ≠ 0) :
    ulLevel3SINR D_l rho_u varsigma
        (optimalLSFDWeight D_l rho_u varsigma E_g_outer D_k mean_g_kk)
        mean_g_kk E_g_outer D_k k =
      (rho_u * varsigma k *
        (star mean_g_kk ⬝ᵥ
          ((lsfdTotalCov D_l rho_u varsigma E_g_outer D_k)⁻¹ *ᵥ mean_g_kk)).re) /
      (1 - rho_u * varsigma k *
        (star mean_g_kk ⬝ᵥ
          ((lsfdTotalCov D_l rho_u varsigma E_g_outer D_k)⁻¹ *ᵥ mean_g_kk)).re) := by
  unfold ulLevel3SINR optimalLSFDWeight
  simpa [RCLike.re_to_complex] using
    hM.sinrQuotient_inv_mulVec_eq (rho_u * varsigma k) hg

/-- **Scale invariance of optimal Level 3 LSFD SINR** for nonzero $s \in \mathbb{C}$. -/
theorem ulLevel3SINR_smul_optimalLSFDWeight_eq {ιM ιK : Type*} [Fintype ιM] [DecidableEq ιM]
    (D_l : Finset ιK) (rho_u : ℝ) (varsigma : ιK → ℝ)
    {mean_g_kk : ιM → ℂ} (E_g_outer : ιK → Matrix ιM ιM ℂ)
    (D_k : Matrix ιM ιM ℂ) (k : ιK) {s : ℂ} (hs : s ≠ 0)
    (hM : (lsfdTotalCov D_l rho_u varsigma E_g_outer D_k).PosDef)
    (hg : mean_g_kk ≠ 0) :
    ulLevel3SINR D_l rho_u varsigma
        (s • optimalLSFDWeight D_l rho_u varsigma E_g_outer D_k mean_g_kk)
        mean_g_kk E_g_outer D_k k =
      ulLevel3SINR D_l rho_u varsigma
        (optimalLSFDWeight D_l rho_u varsigma E_g_outer D_k mean_g_kk)
        mean_g_kk E_g_outer D_k k := by
  rw [ulLevel3SINR_optimalLSFDWeight_eq D_l rho_u varsigma E_g_outer D_k k hM hg]
  unfold ulLevel3SINR optimalLSFDWeight
  simpa [RCLike.re_to_complex] using
    hM.sinrQuotient_smul_inv_mulVec_eq (rho_u * varsigma k) hg hs

/-- **Global Optimality of Complex LSFD Weights for Level 3 SINR**: `optimalLSFDWeight` globally
maximizes `ulLevel3SINR` over all complex weight vectors $\mathbf{a}_k \in \mathbb{C}^{M_k}$. -/
theorem ulLevel3SINR_le_optimalLSFDWeight {ιM ιK : Type*} [Fintype ιM] [DecidableEq ιM]
    (D_l : Finset ιK) {rho_u : ℝ} {varsigma : ιK → ℝ}
    (a_k : ιM → ℂ) {mean_g_kk : ιM → ℂ} (E_g_outer : ιK → Matrix ιM ιM ℂ)
    (D_k : Matrix ιM ιM ℂ) (k : ιK)
    (hM : (lsfdTotalCov D_l rho_u varsigma E_g_outer D_k).PosDef)
    (hc : 0 ≤ rho_u * varsigma k)
    (hsub : (lsfdTotalCov D_l rho_u varsigma E_g_outer D_k -
      ((rho_u * varsigma k : ℝ) : ℂ) • Matrix.vecMulVec mean_g_kk (star mean_g_kk)).PosDef)
    (hg : mean_g_kk ≠ 0) :
    ulLevel3SINR D_l rho_u varsigma a_k mean_g_kk E_g_outer D_k k ≤
      ulLevel3SINR D_l rho_u varsigma
        (optimalLSFDWeight D_l rho_u varsigma E_g_outer D_k mean_g_kk)
        mean_g_kk E_g_outer D_k k := by
  rw [ulLevel3SINR_optimalLSFDWeight_eq D_l rho_u varsigma E_g_outer D_k k hM hg]
  unfold ulLevel3SINR
  simpa [RCLike.re_to_complex] using
    hM.sinrQuotient_le_inv_mulVec_of_sub_posDef hc a_k mean_g_kk hsub

/-- **Global Optimality of Complex LSFD Weights for Level 3 Spectral Efficiency**. -/
theorem ulLevel3SE_le_optimalLSFDWeight {ιM ιK : Type*} [Fintype ιM] [DecidableEq ιM]
    {tau_u tau_c : ℝ} (hτ : 0 ≤ tau_u / tau_c)
    (D_l : Finset ιK) {rho_u : ℝ} {varsigma : ιK → ℝ}
    (a_k : ιM → ℂ) {mean_g_kk : ιM → ℂ} (E_g_outer : ιK → Matrix ιM ιM ℂ)
    (D_k : Matrix ιM ιM ℂ) (k : ιK)
    (hM : (lsfdTotalCov D_l rho_u varsigma E_g_outer D_k).PosDef)
    (hc : 0 ≤ rho_u * varsigma k)
    (hsub : (lsfdTotalCov D_l rho_u varsigma E_g_outer D_k -
      ((rho_u * varsigma k : ℝ) : ℂ) • Matrix.vecMulVec mean_g_kk (star mean_g_kk)).PosDef)
    (hg : mean_g_kk ≠ 0) :
    ulLevel3SE tau_u tau_c D_l rho_u varsigma a_k mean_g_kk E_g_outer D_k k ≤
      ulLevel3SE tau_u tau_c D_l rho_u varsigma
        (optimalLSFDWeight D_l rho_u varsigma E_g_outer D_k mean_g_kk)
        mean_g_kk E_g_outer D_k k := by
  unfold ulLevel3SE
  have hnn := ulLevel3SINR_nonneg D_l a_k mean_g_kk E_g_outer D_k k hM hc hsub
  have hle := ulLevel3SINR_le_optimalLSFDWeight D_l a_k E_g_outer D_k k hM hc hsub hg
  refine mul_le_mul_of_nonneg_left ?_ hτ
  exact Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by linarith) (by linarith)

/-! ## Level 2: Simple Centralized Decoding (Eq. 27) -/

/-- Level 2 simple centralized symbol estimate
$\hat{s}_k^{(2)} = \frac{1}{|\mathcal{M}_k|} \sum_{\ell \in \mathcal{M}_k} \hat{s}_{k\ell}$. -/
noncomputable def ulLevel2AverageEstimate {ιM : Type*} (M_k : Finset ιM) (s_hat_k : ιM → ℂ) : ℂ :=
  ((M_k.card : ℂ)⁻¹) * ∑ l ∈ M_k, s_hat_k l

/-- Effective uplink SINR for UE $k$ under Level 2 local processing and simple centralized
decoding (Eq. 27). -/
noncomputable def ulLevel2SINR {ιM ιK : Type*} [Fintype ιM]
    (D_l : Finset ιK) (rho_u : ℝ) (varsigma : ιK → ℝ)
    (mean_g_kk : ιM → ℂ) (E_g_outer : ιK → Matrix ιM ιM ℂ)
    (D_k : Matrix ιM ιM ℂ) (k : ιK) : ℝ :=
  let desired := rho_u * varsigma k * ‖∑ l : ιM, mean_g_kk l‖ ^ 2
  let total_rx := ∑ i ∈ D_l, rho_u * varsigma i * (∑ l : ιM, ∑ l' : ιM, E_g_outer i l l').re
  let noise := (∑ l : ιM, ∑ l' : ιM, D_k l l').re
  desired / (total_rx - desired + noise)

/-- Achievable uplink spectral efficiency
$\mathrm{SE}_{k, \mathtt{ul}}^{(2)} = \frac{\tau_u}{\tau_c}
\log_2\left(1 + \mathrm{SINR}_{k, \mathtt{ul}}^{(2)}\right)$ under Level 2 processing. -/
noncomputable def ulLevel2SE {ιM ιK : Type*} [Fintype ιM]
    (tau_u tau_c : ℝ) (D_l : Finset ιK) (rho_u : ℝ) (varsigma : ιK → ℝ)
    (mean_g_kk : ιM → ℂ) (E_g_outer : ιK → Matrix ιM ιM ℂ)
    (D_k : Matrix ιM ιM ℂ) (k : ιK) : ℝ :=
  (tau_u / tau_c) *
    Real.logb 2 (1 + ulLevel2SINR D_l rho_u varsigma mean_g_kk E_g_outer D_k k)

/-- Level 3 SINR evaluated at any nonzero complex constant weight vector $a_{k\ell} = c$ reduces
identically to the Level 2 SINR. -/
theorem ulLevel3SINR_const_eq_ulLevel2SINR {ιM ιK : Type*} [Fintype ιM]
    (D_l : Finset ιK) (rho_u : ℝ) (varsigma : ιK → ℝ)
    (mean_g_kk : ιM → ℂ) (E_g_outer : ιK → Matrix ιM ιM ℂ)
    (D_k : Matrix ιM ιM ℂ) (k : ιK) {c : ℂ} (hc : c ≠ 0) :
    ulLevel3SINR D_l rho_u varsigma (fun _ ↦ c) mean_g_kk E_g_outer D_k k =
      ulLevel2SINR D_l rho_u varsigma mean_g_kk E_g_outer D_k k := by
  unfold ulLevel3SINR ulLevel2SINR
  have h1 : ‖star (fun _ : ιM ↦ c) ⬝ᵥ mean_g_kk‖ ^ 2 = ‖c‖ ^ 2 * ‖∑ l, mean_g_kk l‖ ^ 2 := by
    have hdot : star (fun _ : ιM ↦ c) ⬝ᵥ mean_g_kk = star c * ∑ l, mean_g_kk l := by
      simp [dotProduct, Finset.mul_sum]
    rw [hdot, norm_mul, norm_star, mul_pow]
  have hmat : ∀ A : Matrix ιM ιM ℂ,
      (star (fun _ : ιM ↦ c) ⬝ᵥ (A *ᵥ (fun _ : ιM ↦ c))).re =
        ‖c‖ ^ 2 * (∑ l, ∑ l', A l l').re := fun A ↦ by
    have hq : star (fun _ : ιM ↦ c) ⬝ᵥ (A *ᵥ (fun _ : ιM ↦ c)) =
        ((‖c‖ ^ 2 : ℝ) : ℂ) * ∑ l, ∑ l', A l l' := by
      have hc2 : star c * c = ((‖c‖ ^ 2 : ℝ) : ℂ) := by simp [Complex.conj_mul']
      simp only [dotProduct, Matrix.mulVec, Pi.star_apply, ← hc2, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hq, Complex.re_ofReal_mul]
  rw [lsfdTotalCov_quadForm_re, h1, hmat D_k]
  have hsum : (∑ i ∈ D_l, rho_u * varsigma i *
      (star (fun _ : ιM ↦ c) ⬝ᵥ (E_g_outer i *ᵥ (fun _ : ιM ↦ c))).re) =
      ‖c‖ ^ 2 * ∑ i ∈ D_l, rho_u * varsigma i * (∑ l, ∑ l', E_g_outer i l l').re := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [hmat (E_g_outer i)]; ring
  rw [hsum]; dsimp only
  have hc2 : ‖c‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hc)
  conv_rhs => rw [← mul_div_mul_left _ _ hc2]
  congr 1 <;> ring

/-- Level 3 achievable spectral efficiency evaluated at any nonzero complex constant weight vector
reduces identically to the Level 2 spectral efficiency. -/
theorem ulLevel3SE_const_eq_ulLevel2SE {ιM ιK : Type*} [Fintype ιM]
    (tau_u tau_c : ℝ) (D_l : Finset ιK) (rho_u : ℝ) (varsigma : ιK → ℝ)
    (mean_g_kk : ιM → ℂ) (E_g_outer : ιK → Matrix ιM ιM ℂ)
    (D_k : Matrix ιM ιM ℂ) (k : ιK) {c : ℂ} (hc : c ≠ 0) :
    ulLevel3SE tau_u tau_c D_l rho_u varsigma (fun _ ↦ c) mean_g_kk E_g_outer D_k k =
      ulLevel2SE tau_u tau_c D_l rho_u varsigma mean_g_kk E_g_outer D_k k := by
  unfold ulLevel3SE ulLevel2SE
  rw [ulLevel3SINR_const_eq_ulLevel2SINR D_l rho_u varsigma mean_g_kk E_g_outer D_k k hc]

/-- Optimal Level 3 LSFD spectral efficiency always dominates Level 2 uniform-averaging spectral
efficiency. -/
theorem ulLevel2SE_le_ulLevel3SE_optimalLSFDWeight {ιM ιK : Type*} [Fintype ιM] [DecidableEq ιM]
    {tau_u tau_c : ℝ} (hτ : 0 ≤ tau_u / tau_c)
    (D_l : Finset ιK) {rho_u : ℝ} {varsigma : ιK → ℝ}
    {mean_g_kk : ιM → ℂ} (E_g_outer : ιK → Matrix ιM ιM ℂ)
    (D_k : Matrix ιM ιM ℂ) (k : ιK)
    (hM : (lsfdTotalCov D_l rho_u varsigma E_g_outer D_k).PosDef)
    (hc : 0 ≤ rho_u * varsigma k)
    (hsub : (lsfdTotalCov D_l rho_u varsigma E_g_outer D_k -
      ((rho_u * varsigma k : ℝ) : ℂ) • Matrix.vecMulVec mean_g_kk (star mean_g_kk)).PosDef)
    (hg : mean_g_kk ≠ 0) :
    ulLevel2SE tau_u tau_c D_l rho_u varsigma mean_g_kk E_g_outer D_k k ≤
      ulLevel3SE tau_u tau_c D_l rho_u varsigma
        (optimalLSFDWeight D_l rho_u varsigma E_g_outer D_k mean_g_kk)
        mean_g_kk E_g_outer D_k k := by
  rw [← ulLevel3SE_const_eq_ulLevel2SE tau_u tau_c D_l rho_u varsigma mean_g_kk E_g_outer D_k k
    (one_ne_zero : (1 : ℂ) ≠ 0)]
  exact ulLevel3SE_le_optimalLSFDWeight hτ D_l (fun _ ↦ 1) E_g_outer D_k k hM hc hsub hg

/-- **Non-vacuity witness for complex Hermitian LSFD optimality**: a concrete non-diagonal
$2 \times 2$ complex Hermitian LSFD system satisfying all optimality hypotheses and strictly
outperforming both single-AP combining $[1, 0]^T$ and Level 2 uniform combining ($1/7 < 1$). -/
theorem exists_nonDiagonal_lsfd_witness :
    let D_l : Finset (Fin 1) := Finset.univ
    let rho_u : ℝ := 1 / 4
    let varsigma : Fin 1 → ℝ := fun _ ↦ 1
    let E_g_outer : Fin 1 → Matrix (Fin 2) (Fin 2) ℂ :=
      fun _ ↦ !![(6 : ℂ), 4 * Complex.I; -4 * Complex.I, 6]
    let D_k : Matrix (Fin 2) (Fin 2) ℂ :=
      !![((1 / 2 : ℝ) : ℂ), 0; 0, ((1 / 2 : ℝ) : ℂ)]
    let mean_g_kk : Fin 2 → ℂ := ![1, Complex.I]
    let M := lsfdTotalCov D_l rho_u varsigma E_g_outer D_k
    let a_opt := optimalLSFDWeight D_l rho_u varsigma E_g_outer D_k mean_g_kk
    M.PosDef ∧ M 0 1 ≠ 0 ∧ mean_g_kk ≠ 0 ∧
      (M - ((rho_u * varsigma 0 : ℝ) : ℂ) •
        Matrix.vecMulVec mean_g_kk (star mean_g_kk)).PosDef ∧
      ulLevel3SINR D_l rho_u varsigma a_opt mean_g_kk E_g_outer D_k 0 = 1 ∧
      ulLevel3SINR D_l rho_u varsigma ![1, 0] mean_g_kk E_g_outer D_k 0 <
        ulLevel3SINR D_l rho_u varsigma a_opt mean_g_kk E_g_outer D_k 0 ∧
      ulLevel2SINR D_l rho_u varsigma mean_g_kk E_g_outer D_k 0 <
        ulLevel3SINR D_l rho_u varsigma a_opt mean_g_kk E_g_outer D_k 0 := by
  intro D_l rho_u varsigma E_g_outer D_k mean_g_kk M a_opt
  have hMeq : M = !![(2 : ℂ), Complex.I; -Complex.I, 2] := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [M, lsfdTotalCov, D_l, rho_u, varsigma, E_g_outer, D_k] <;> ring
  obtain ⟨hM0, hM01, hg0, _, _, _, hsub0, hopt0, hstrict0⟩ :=
    Matrix.PosDef.exists_nonDiagonal_genRayleigh_witness
  have hcoeff : rho_u * varsigma 0 = 1 / 4 := by norm_num [rho_u, varsigma]
  have hM : M.PosDef := hMeq ▸ hM0
  have h01 : M 0 1 ≠ 0 := hMeq ▸ hM01
  have hsub : (M - ((rho_u * varsigma 0 : ℝ) : ℂ) •
      Matrix.vecMulVec mean_g_kk (star mean_g_kk)).PosDef := by
    rw [hMeq, hcoeff]; exact hsub0
  have hopt : ulLevel3SINR D_l rho_u varsigma a_opt mean_g_kk E_g_outer D_k 0 = 1 := by
    unfold ulLevel3SINR
    have hM' : lsfdTotalCov D_l rho_u varsigma E_g_outer D_k = M := rfl
    have ha' : a_opt = M⁻¹ *ᵥ mean_g_kk := rfl
    rw [hM', ha', hMeq, hcoeff]
    simpa only [RCLike.re_to_complex] using hopt0
  have hstrict_e0 : ulLevel3SINR D_l rho_u varsigma ![1, 0] mean_g_kk E_g_outer D_k 0 <
      ulLevel3SINR D_l rho_u varsigma a_opt mean_g_kk E_g_outer D_k 0 := by
    rw [hopt]; unfold ulLevel3SINR
    have hM' : lsfdTotalCov D_l rho_u varsigma E_g_outer D_k = M := rfl
    rw [hM', hMeq, hcoeff]
    simpa only [RCLike.re_to_complex] using hstrict0
  have hstrict_l2 : ulLevel2SINR D_l rho_u varsigma mean_g_kk E_g_outer D_k 0 <
      ulLevel3SINR D_l rho_u varsigma a_opt mean_g_kk E_g_outer D_k 0 := by
    rw [hopt, ← ulLevel3SINR_const_eq_ulLevel2SINR D_l rho_u varsigma mean_g_kk E_g_outer D_k 0
      (one_ne_zero : (1 : ℂ) ≠ 0)]
    unfold ulLevel3SINR
    have hM' : lsfdTotalCov D_l rho_u varsigma E_g_outer D_k = M := rfl
    have hdot : ‖star (fun _ : Fin 2 ↦ (1 : ℂ)) ⬝ᵥ mean_g_kk‖ ^ 2 = 2 := by
      have hv : star (fun _ : Fin 2 ↦ (1 : ℂ)) ⬝ᵥ mean_g_kk = 1 + Complex.I := by
        simp [mean_g_kk, dotProduct, Fin.sum_univ_two]
      rw [hv, ← Complex.normSq_eq_norm_sq]; simp [Complex.normSq_apply]; norm_num
    have hq : (star (fun _ : Fin 2 ↦ (1 : ℂ)) ⬝ᵥ
        (M *ᵥ (fun _ : Fin 2 ↦ (1 : ℂ)))).re = 4 := by
      rw [hMeq]; simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two]; norm_num
    rw [hM', hcoeff, hdot, hq]; norm_num
  exact ⟨hM, h01, hg0, hsub, hopt, hstrict_e0, hstrict_l2⟩

/-! ## Level 3 / Level 2 Probabilistic Expectation Bridge (Eqs. 23–27) -/

/-- Statistical mean $\mathbb{E}\{\mathbf{g}_{kk}\}$ of the effective local channel vector
$g_{kk, \ell}(\omega) = \mathbf{v}_{k\ell}(\omega)^H \mathbf{h}_{k\ell}(\omega)$. -/
noncomputable def probLSFDChannelMean {Ω ιM ιN : Type*} [MeasurableSpace Ω] [Fintype ιN]
    (P : Measure Ω) (v_k h_k : Ω → ιM → ιN → ℂ) : ιM → ℂ :=
  fun l ↦ ∫ ω, ulEffectiveLocalChannel (v_k ω l) (h_k ω l) ∂P

/-- Statistical second-moment matrix $\mathbb{E}\{\mathbf{g}_{ki} \mathbf{g}_{ki}^H\}$ with
entries $\mathbb{E}\{g_{ki, \ell} g_{ki, \ell'}^*\}$. -/
noncomputable def probLSFDChannelOuter {Ω ιM ιN : Type*} [MeasurableSpace Ω] [Fintype ιN]
    (P : Measure Ω) (v_k h_i : Ω → ιM → ιN → ℂ) : Matrix ιM ιM ℂ :=
  Matrix.of fun l l' ↦
    ∫ ω, ulEffectiveLocalChannel (v_k ω l) (h_i ω l) *
      star (ulEffectiveLocalChannel (v_k ω l') (h_i ω l')) ∂P

/-- Statistical postcoded noise covariance matrix
$\mathbf{D}_k = \mathrm{diag}(\mathbb{E}\{\|\mathbf{v}_{k\ell}\|^2\}, \ell \in \mathcal{M}_k)$. -/
noncomputable def probLSFDNoiseDiag {Ω ιM ιN : Type*} [MeasurableSpace Ω]
    [Fintype ιN] [DecidableEq ιM]
    (P : Measure Ω) (v_k : Ω → ιM → ιN → ℂ) : Matrix ιM ιM ℂ :=
  Matrix.diagonal fun l ↦ ((∫ ω, ∑ n : ιN, ‖v_k ω l n‖ ^ 2 ∂P : ℝ) : ℂ)

/-- Coordinatewise $L^4$ local combiners and channels yield $L^2$ effective local channels. -/
theorem memLp_ulEffectiveLocalChannel_two_of_four {Ω ιN : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [Fintype ιN] {v_kl h_il : Ω → ιN → ℂ}
    (hv : ∀ n, MemLp (fun ω ↦ v_kl ω n) 4 P)
    (hh : ∀ n, MemLp (fun ω ↦ h_il ω n) 4 P) :
    MemLp (fun ω ↦ ulEffectiveLocalChannel (v_kl ω) (h_il ω)) 2 P := by
  have hsum : (fun ω ↦ ulEffectiveLocalChannel (v_kl ω) (h_il ω)) =
      fun ω ↦ ∑ n ∈ (Finset.univ : Finset ιN), star (v_kl ω n) * h_il ω n := by
    ext ω; simp [ulEffectiveLocalChannel, dotProduct]
  rw [hsum]
  refine memLp_finsetSum (Finset.univ : Finset ιN) fun n _ ↦ ?_
  have : ENNReal.HolderTriple 4 4 2 := ⟨by
    rw [show (4 : ENNReal) = 2 * 2 by norm_num,
      ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num)),
      ← two_mul, ← mul_assoc, ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul]⟩
  exact (hv n).star.mul (hh n)

private theorem posSemidef_integral_outer {Ω ιM : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [Finite ιM] (f : ιM → Ω → ℂ) (hf : ∀ l, MemLp (f l) 2 P) :
    (Matrix.of fun l l' ↦ ∫ ω, f l ω * star (f l' ω) ∂P).PosSemidef := by
  let _ : Fintype ιM := Fintype.ofFinite ιM
  have hint : ∀ l l', Integrable (fun ω ↦ f l ω * star (f l' ω)) P := fun l l' ↦
    (hf l).integrable_mul (hf l').star
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun x ↦ ?_⟩
  · ext l l'
    simp only [Matrix.conjTranspose_apply, Matrix.of_apply]
    rw [Complex.star_def, ← integral_conj]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
    simp [mul_comm]
  · have hquad : star x ⬝ᵥ
        ((Matrix.of fun l l' ↦ ∫ ω, f l ω * star (f l' ω) ∂P) *ᵥ x) =
        ((∫ ω, ‖∑ l : ιM, star (x l) * f l ω‖ ^ 2 ∂P : ℝ) : ℂ) := by
      have hterm : ∀ l l', star (x l) * (∫ ω, f l ω * star (f l' ω) ∂P) * x l' =
          ∫ ω, (star (x l) * f l ω) * star (star (x l') * f l' ω) ∂P := fun l l' ↦ by
        rw [← integral_const_mul, ← integral_mul_const]
        refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
        simp only [star_mul, star_star]; ring
      have hint_term : ∀ l l',
          Integrable (fun ω ↦ (star (x l) * f l ω) * star (star (x l') * f l' ω)) P :=
        fun l l' ↦ by
        have heq : (fun ω ↦ (star (x l) * f l ω) * star (star (x l') * f l' ω)) =
            fun ω ↦ star (x l) * (f l ω * star (f l' ω)) * x l' := by
          ext ω; simp only [star_mul, star_star]; ring
        rw [heq]
        exact ((hint l l').const_mul (star (x l))).mul_const (x l')
      have hsum_int : star x ⬝ᵥ
          ((Matrix.of fun l l' ↦ ∫ ω, f l ω * star (f l' ω) ∂P) *ᵥ x) =
          ∫ ω, ∑ l : ιM, ∑ l' : ιM,
            (star (x l) * f l ω) * star (star (x l') * f l' ω) ∂P := by
        simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, Pi.star_apply, Finset.mul_sum]
        have h1 : (∑ i : ιM, ∑ j : ιM,
            star (x i) * ((∫ ω, f i ω * star (f j ω) ∂P) * x j)) =
            ∑ l : ιM, ∑ l' : ιM,
              ∫ ω, (star (x l) * f l ω) * star (star (x l') * f l' ω) ∂P :=
          Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun l' _ ↦ by
            rw [← mul_assoc]; exact hterm l l'
        rw [h1, integral_finsetSum _ fun l _ ↦
          integrable_finsetSum _ fun l' _ ↦ hint_term l l']
        exact Finset.sum_congr rfl fun l _ ↦
          (integral_finsetSum Finset.univ fun l' _ ↦ hint_term l l').symm
      rw [hsum_int]
      have hpoint : (fun ω ↦ ∑ l : ιM, ∑ l' : ιM,
          (star (x l) * f l ω) * star (star (x l') * f l' ω)) =
          fun ω ↦ ((‖∑ l : ιM, star (x l) * f l ω‖ ^ 2 : ℝ) : ℂ) := by
        ext ω
        rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, ← Complex.star_def,
          Finset.sum_mul]
        exact Finset.sum_congr rfl fun l _ ↦ by rw [star_sum, Finset.mul_sum]
      rw [hpoint]
      exact integral_ofReal (𝕜 := ℂ)
    rw [hquad, Complex.zero_le_real]
    exact integral_nonneg fun _ ↦ sq_nonneg _

/-- Positive semidefiniteness of `probLSFDChannelOuter` whenever each effective local channel
component $g_{ki, \ell}$ is square-integrable. -/
theorem probLSFDChannelOuter_posSemidef {Ω ιM ιN : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [Finite ιM] [Fintype ιN] {v_k h_i : Ω → ιM → ιN → ℂ}
    (hg : ∀ l, MemLp (fun ω ↦ ulEffectiveLocalChannel (v_k ω l) (h_i ω l)) 2 P) :
    (probLSFDChannelOuter P v_k h_i).PosSemidef :=
  posSemidef_integral_outer _ hg

/-- Positive definiteness of `probLSFDNoiseDiag` whenever every AP has strictly positive expected
combiner norm squared. -/
theorem probLSFDNoiseDiag_posDef {Ω ιM ιN : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [Fintype ιN] [DecidableEq ιM] {v_k : Ω → ιM → ιN → ℂ}
    (hv : ∀ l, 0 < ∫ ω, ∑ n : ιN, ‖v_k ω l n‖ ^ 2 ∂P) :
    (probLSFDNoiseDiag P v_k).PosDef := by
  unfold probLSFDNoiseDiag
  exact Matrix.PosDef.diagonal fun l ↦ Complex.zero_lt_real.mpr (hv l)

/-- **Automatic Positive Definiteness of `lsfdTotalCov`** on probabilistic statistical moments. -/
theorem lsfdTotalCov_prob_posDef {Ω ιM ιN ιK : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [Finite ιM] [Fintype ιN] [DecidableEq ιM]
    (D_l : Finset ιK) {rho_u : ℝ} {varsigma : ιK → ℝ}
    (v_k : Ω → ιM → ιN → ℂ) (h : Ω → ιK → ιM → ιN → ℂ)
    (hv : ∀ l, 0 < ∫ ω, ∑ n : ιN, ‖v_k ω l n‖ ^ 2 ∂P)
    (hρς : ∀ i ∈ D_l, 0 ≤ rho_u * varsigma i)
    (hg : ∀ i ∈ D_l, ∀ l, MemLp (fun ω ↦ ulEffectiveLocalChannel (v_k ω l) (h ω i l)) 2 P) :
    (lsfdTotalCov D_l rho_u varsigma
      (fun i ↦ probLSFDChannelOuter P v_k (fun ω ↦ h ω i))
      (probLSFDNoiseDiag P v_k)).PosDef := by
  unfold lsfdTotalCov
  have hsum : (∑ i ∈ D_l, ((rho_u * varsigma i : ℝ) : ℂ) •
      probLSFDChannelOuter P v_k (fun ω ↦ h ω i)).PosSemidef := by
    refine posSemidef_sum_of_mem fun i hi ↦ ?_
    rw [Complex.coe_smul]
    exact (probLSFDChannelOuter_posSemidef (hg i hi)).smul (hρς i hi)
  simpa [add_comm] using (probLSFDNoiseDiag_posDef hv).add_posSemidef hsum

private theorem probLSFDChannelOuter_sub_mean_eq {Ω ιM ιN : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] [Fintype ιN]
    (v_k h_k : Ω → ιM → ιN → ℂ)
    (hg : ∀ l, MemLp (fun ω ↦ ulEffectiveLocalChannel (v_k ω l) (h_k ω l)) 2 P) :
    probLSFDChannelOuter P v_k h_k -
        Matrix.vecMulVec (probLSFDChannelMean P v_k h_k)
          (star (probLSFDChannelMean P v_k h_k)) =
      Matrix.of fun l l' ↦
        ∫ ω, (ulEffectiveLocalChannel (v_k ω l) (h_k ω l) - probLSFDChannelMean P v_k h_k l) *
          star (ulEffectiveLocalChannel (v_k ω l') (h_k ω l') -
            probLSFDChannelMean P v_k h_k l') ∂P := by
  let g : ιM → Ω → ℂ := fun l ω ↦ ulEffectiveLocalChannel (v_k ω l) (h_k ω l)
  let μ : ιM → ℂ := probLSFDChannelMean P v_k h_k
  ext l l'
  simp only [Matrix.sub_apply, probLSFDChannelOuter, Matrix.of_apply, Matrix.vecMulVec_apply,
    Pi.star_apply]
  have hint_g : ∀ j, Integrable (g j) P := fun j ↦ (hg j).integrable one_le_two
  have hint_s : ∀ j, Integrable (fun ω ↦ star (g j ω)) P := fun j ↦
    (hg j).star.integrable one_le_two
  have hint_gg : Integrable (fun ω ↦ g l ω * star (g l' ω)) P :=
    (hg l).integrable_mul (hg l').star
  have hstar_int : ∫ ω, star (g l' ω) ∂P = star (μ l') := by
    change ∫ ω, (starRingEnd ℂ) (g l' ω) ∂P = (starRingEnd ℂ) (∫ ω, g l' ω ∂P)
    exact integral_conj
  have hexp : (fun ω ↦ (g l ω - μ l) * star (g l' ω - μ l')) =
      fun ω ↦ ((g l ω * star (g l' ω) - g l ω * star (μ l')) - μ l * star (g l' ω)) +
        μ l * star (μ l') := by
    ext ω; simp only [star_sub]; ring
  have h1 : Integrable (fun ω ↦ g l ω * star (g l' ω) - g l ω * star (μ l')) P :=
    hint_gg.sub ((hint_g l).mul_const _)
  have h2 : Integrable
      (fun ω ↦ (g l ω * star (g l' ω) - g l ω * star (μ l')) - μ l * star (g l' ω)) P :=
    h1.sub ((hint_s l').const_mul _)
  change _ = ∫ ω, (g l ω - μ l) * star (g l' ω - μ l') ∂P
  rw [hexp, integral_add h2 (integrable_const _), integral_sub h1 ((hint_s l').const_mul _),
    integral_sub hint_gg ((hint_g l).mul_const _), integral_mul_const, integral_const_mul,
    integral_const, hstar_int, probReal_univ, one_smul]
  have hμl : ∫ ω, g l ω ∂P = μ l := rfl
  rw [hμl]; ring

/-- **Automatic Positive Definiteness of the Level 3 Residual Covariance Matrix**
$\mathbf{M}_k - \rho_u \varsigma_k \mathbb{E}\{\mathbf{g}_{kk}\} \mathbb{E}\{\mathbf{g}_{kk}\}^H$
using the centered covariance matrix $\mathrm{Cov}(\mathbf{g}_{kk}) \succeq \mathbf{0}$. -/
theorem lsfdResidualCov_prob_posDef {Ω ιM ιN ιK : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] [Finite ιM] [Fintype ιN] [DecidableEq ιM]
    (D_l : Finset ιK) {rho_u : ℝ} {varsigma : ιK → ℝ}
    (v_k : Ω → ιM → ιN → ℂ) (h : Ω → ιK → ιM → ιN → ℂ) {k : ιK} (hk : k ∈ D_l)
    (hv : ∀ l, 0 < ∫ ω, ∑ n : ιN, ‖v_k ω l n‖ ^ 2 ∂P)
    (hρς : ∀ i ∈ D_l, 0 ≤ rho_u * varsigma i)
    (hg : ∀ i ∈ D_l, ∀ l, MemLp (fun ω ↦ ulEffectiveLocalChannel (v_k ω l) (h ω i l)) 2 P) :
    (lsfdTotalCov D_l rho_u varsigma
        (fun i ↦ probLSFDChannelOuter P v_k (fun ω ↦ h ω i)) (probLSFDNoiseDiag P v_k) -
      ((rho_u * varsigma k : ℝ) : ℂ) •
        Matrix.vecMulVec (probLSFDChannelMean P v_k (fun ω ↦ h ω k))
          (star (probLSFDChannelMean P v_k (fun ω ↦ h ω k)))).PosDef := by
  classical
  let E_outer := fun i ↦ probLSFDChannelOuter P v_k (fun ω ↦ h ω i)
  let μ := probLSFDChannelMean P v_k (fun ω ↦ h ω k)
  have hcov : (E_outer k - Matrix.vecMulVec μ (star μ)).PosSemidef := by
    rw [probLSFDChannelOuter_sub_mean_eq v_k (fun ω ↦ h ω k) (hg k hk)]
    exact posSemidef_integral_outer _ fun l ↦ (hg k hk l).sub (memLp_const _)
  have herase : (∑ i ∈ D_l.erase k, ((rho_u * varsigma i : ℝ) : ℂ) • E_outer i).PosSemidef := by
    refine posSemidef_sum_of_mem fun i hi ↦ ?_
    rw [Complex.coe_smul]
    exact (probLSFDChannelOuter_posSemidef (hg i (Finset.mem_of_mem_erase hi))).smul
      (hρς i (Finset.mem_of_mem_erase hi))
  have hterm_k : (((rho_u * varsigma k : ℝ) : ℂ) •
      (E_outer k - Matrix.vecMulVec μ (star μ))).PosSemidef := by
    rw [Complex.coe_smul]
    exact hcov.smul (hρς k hk)
  have hrew : lsfdTotalCov D_l rho_u varsigma E_outer (probLSFDNoiseDiag P v_k) -
      ((rho_u * varsigma k : ℝ) : ℂ) • Matrix.vecMulVec μ (star μ) =
      probLSFDNoiseDiag P v_k + (∑ i ∈ D_l.erase k, ((rho_u * varsigma i : ℝ) : ℂ) • E_outer i) +
        ((rho_u * varsigma k : ℝ) : ℂ) • (E_outer k - Matrix.vecMulVec μ (star μ)) := by
    unfold lsfdTotalCov
    rw [← Finset.add_sum_erase _ _ hk, smul_sub]
    abel
  rw [hrew]
  exact ((probLSFDNoiseDiag_posDef hv).add_posSemidef herase).add_posSemidef hterm_k

/-- Expected squared norm of the summed effective channel equals the double sum of
`probLSFDChannelOuter` entries. -/
theorem sum_probLSFDChannelOuter_re_eq {Ω ιM ιN : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [Fintype ιM] [Fintype ιN] (v_k h_i : Ω → ιM → ιN → ℂ)
    (hg : ∀ l, MemLp (fun ω ↦ ulEffectiveLocalChannel (v_k ω l) (h_i ω l)) 2 P) :
    (∑ l : ιM, ∑ l' : ιM, probLSFDChannelOuter P v_k h_i l l').re =
      ∫ ω, ‖∑ l : ιM, ulEffectiveLocalChannel (v_k ω l) (h_i ω l)‖ ^ 2 ∂P := by
  let g : ιM → Ω → ℂ := fun l ω ↦ ulEffectiveLocalChannel (v_k ω l) (h_i ω l)
  have hint : ∀ l l', Integrable (fun ω ↦ g l ω * star (g l' ω)) P := fun l l' ↦
    (hg l).integrable_mul (hg l').star
  have hsum : (∑ l : ιM, ∑ l' : ιM, probLSFDChannelOuter P v_k h_i l l') =
      ∫ ω, ((‖∑ l : ιM, g l ω‖ ^ 2 : ℝ) : ℂ) ∂P := by
    simp only [probLSFDChannelOuter, Matrix.of_apply]
    have hswap : (∑ l : ιM, ∑ l' : ιM, ∫ ω, g l ω * star (g l' ω) ∂P) =
        ∑ l : ιM, ∫ ω, ∑ l' : ιM, g l ω * star (g l' ω) ∂P :=
      Finset.sum_congr rfl fun l _ ↦ (integral_finsetSum Finset.univ fun l' _ ↦ hint l l').symm
    change (∑ l : ιM, ∑ l' : ιM, ∫ ω, g l ω * star (g l' ω) ∂P) = _
    rw [hswap, ← integral_finsetSum Finset.univ fun l _ ↦
      integrable_finsetSum Finset.univ fun l' _ ↦ hint l l']
    refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
    have hpt : (∑ l : ιM, ∑ l' : ιM, g l ω * star (g l' ω)) =
        ((‖∑ l : ιM, g l ω‖ ^ 2 : ℝ) : ℂ) := by
      rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, ← Complex.star_def, Finset.sum_mul]
      exact Finset.sum_congr rfl fun l _ ↦ by rw [star_sum, Finset.mul_sum]
    exact hpt
  have hre : ∫ ω, ((‖∑ l : ιM, g l ω‖ ^ 2 : ℝ) : ℂ) ∂P =
      ((∫ ω, ‖∑ l : ιM, g l ω‖ ^ 2 ∂P : ℝ) : ℂ) :=
    integral_ofReal (𝕜 := ℂ)
  rw [hsum, hre, Complex.ofReal_re]

/-- Double sum of `probLSFDNoiseDiag` entries equals
$\sum_{\ell} \mathbb{E}\{\|\mathbf{v}_{k\ell}\|^2\}$. -/
theorem sum_probLSFDNoiseDiag_re_eq {Ω ιM ιN : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [Fintype ιM] [Fintype ιN] [DecidableEq ιM] (v_k : Ω → ιM → ιN → ℂ) :
    (∑ l : ιM, ∑ l' : ιM, probLSFDNoiseDiag P v_k l l').re =
      ∑ l : ιM, ∫ ω, ∑ n : ιN, ‖v_k ω l n‖ ^ 2 ∂P := by
  unfold probLSFDNoiseDiag
  simp only [Matrix.diagonal_apply, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
    Complex.re_sum, Complex.ofReal_re]

/-- **Equation (27) Level 2 SINR Identity**: evaluating `ulLevel2SINR` on the statistical moments
`probLSFDChannelMean`, `probLSFDChannelOuter`, and `probLSFDNoiseDiag` recovers Equation (27). -/
theorem ulLevel2SINR_prob_eq {Ω ιM ιN ιK : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [Fintype ιM] [Fintype ιN] [DecidableEq ιM]
    (D_l : Finset ιK) (rho_u : ℝ) (varsigma : ιK → ℝ)
    (v_k : Ω → ιM → ιN → ℂ) (h : Ω → ιK → ιM → ιN → ℂ) (k : ιK)
    (hg : ∀ i ∈ D_l, ∀ l, MemLp (fun ω ↦ ulEffectiveLocalChannel (v_k ω l) (h ω i l)) 2 P) :
    ulLevel2SINR D_l rho_u varsigma
        (probLSFDChannelMean P v_k (fun ω ↦ h ω k))
        (fun i ↦ probLSFDChannelOuter P v_k (fun ω ↦ h ω i))
        (probLSFDNoiseDiag P v_k) k =
      (rho_u * varsigma k *
        ‖∑ l : ιM, ∫ ω, ulEffectiveLocalChannel (v_k ω l) (h ω k l) ∂P‖ ^ 2) /
      ((∑ i ∈ D_l, rho_u * varsigma i *
          ∫ ω, ‖∑ l : ιM, ulEffectiveLocalChannel (v_k ω l) (h ω i l)‖ ^ 2 ∂P) -
        rho_u * varsigma k *
          ‖∑ l : ιM, ∫ ω, ulEffectiveLocalChannel (v_k ω l) (h ω k l) ∂P‖ ^ 2 +
        ∑ l : ιM, ∫ ω, ∑ n : ιN, ‖v_k ω l n‖ ^ 2 ∂P) := by
  unfold ulLevel2SINR
  have hsum : (∑ i ∈ D_l, rho_u * varsigma i *
      (∑ l : ιM, ∑ l' : ιM, probLSFDChannelOuter P v_k (fun ω ↦ h ω i) l l').re) =
      ∑ i ∈ D_l, rho_u * varsigma i *
        ∫ ω, ‖∑ l : ιM, ulEffectiveLocalChannel (v_k ω l) (h ω i l)‖ ^ 2 ∂P :=
    Finset.sum_congr rfl fun i hi ↦ by
      rw [sum_probLSFDChannelOuter_re_eq v_k (fun ω ↦ h ω i) (hg i hi)]
  rw [hsum, sum_probLSFDNoiseDiag_re_eq]; rfl

/-- End-to-end probabilistic Level 3 LSFD SINR optimality on statistical moments. -/
theorem ulLevel3SINR_prob_le_optimalLSFDWeight {Ω ιM ιN ιK : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] [Fintype ιM] [Fintype ιN]
    [DecidableEq ιM]
    (D_l : Finset ιK) {rho_u : ℝ} {varsigma : ιK → ℝ} (a_k : ιM → ℂ)
    (v_k : Ω → ιM → ιN → ℂ) (h : Ω → ιK → ιM → ιN → ℂ) {k : ιK} (hk : k ∈ D_l)
    (hv : ∀ l, 0 < ∫ ω, ∑ n : ιN, ‖v_k ω l n‖ ^ 2 ∂P)
    (hρς : ∀ i ∈ D_l, 0 ≤ rho_u * varsigma i)
    (hg : ∀ i ∈ D_l, ∀ l, MemLp (fun ω ↦ ulEffectiveLocalChannel (v_k ω l) (h ω i l)) 2 P)
    (hmean : probLSFDChannelMean P v_k (fun ω ↦ h ω k) ≠ 0) :
    ulLevel3SINR D_l rho_u varsigma a_k
        (probLSFDChannelMean P v_k (fun ω ↦ h ω k))
        (fun i ↦ probLSFDChannelOuter P v_k (fun ω ↦ h ω i))
        (probLSFDNoiseDiag P v_k) k ≤
      ulLevel3SINR D_l rho_u varsigma
        (optimalLSFDWeight D_l rho_u varsigma
          (fun i ↦ probLSFDChannelOuter P v_k (fun ω ↦ h ω i))
          (probLSFDNoiseDiag P v_k)
          (probLSFDChannelMean P v_k (fun ω ↦ h ω k)))
        (probLSFDChannelMean P v_k (fun ω ↦ h ω k))
        (fun i ↦ probLSFDChannelOuter P v_k (fun ω ↦ h ω i))
        (probLSFDNoiseDiag P v_k) k :=
  ulLevel3SINR_le_optimalLSFDWeight D_l a_k _ _ k
    (lsfdTotalCov_prob_posDef D_l v_k h hv hρς hg) (hρς k hk)
    (lsfdResidualCov_prob_posDef D_l v_k h hk hv hρς hg) hmean

/-! ## Level 1: Small-Cell Network Specialization -/

/-- Under a singleton serving AP set $\mathcal{M}_k = \{\ell_0\}$ with unit CPU weight, the Level 3
LSFD symbol estimate collapses to the local AP estimate $\hat{s}_{k\ell_0}$. -/
@[simp]
theorem ulLSFDEstimate_singleton {ιM : Type*} (l₀ : ιM) (s_hat_k : ιM → ℂ) :
    ulLSFDEstimate {l₀} (fun _ ↦ 1) s_hat_k = s_hat_k l₀ := by
  simp [ulLSFDEstimate]

/-- Under a singleton serving AP set $\mathcal{M}_k = \{\ell_0\}$, the Level 2 averaged symbol
estimate collapses to the local AP estimate $\hat{s}_{k\ell_0}$. -/
@[simp]
theorem ulLevel2AverageEstimate_singleton {ιM : Type*} (l₀ : ιM) (s_hat_k : ιM → ℂ) :
    ulLevel2AverageEstimate {l₀} s_hat_k = s_hat_k l₀ := by
  simp [ulLevel2AverageEstimate]

/-- **Level 1 (Small-Cell) SINR Coincidence**: when only a single AP serves UE $k$
(`[Unique ιM]`, e.g. `ιM = Fin 1`) and `a_k ≠ 0`, Level 3 and Level 2 SINRs coincide identically. -/
theorem ulLevel1SingletonSINR_eq {ιM ιK : Type*} [Fintype ιM] [Unique ιM]
    (D_l : Finset ιK) (rho_u : ℝ) (varsigma : ιK → ℝ)
    {a_k : ιM → ℂ} (ha : a_k ≠ 0) (mean_g_kk : ιM → ℂ)
    (E_g_outer : ιK → Matrix ιM ιM ℂ) (D_k : Matrix ιM ιM ℂ) (k : ιK) :
    ulLevel3SINR D_l rho_u varsigma a_k mean_g_kk E_g_outer D_k k =
      ulLevel2SINR D_l rho_u varsigma mean_g_kk E_g_outer D_k k := by
  have hconst : a_k = fun _ ↦ a_k default := funext fun l ↦ congrArg a_k (Unique.eq_default l)
  have hc : a_k default ≠ 0 := fun h0 ↦ ha (by rw [hconst, h0]; rfl)
  rw [hconst]
  exact ulLevel3SINR_const_eq_ulLevel2SINR D_l rho_u varsigma mean_g_kk E_g_outer D_k k hc

/-- **Level 1 (Small-Cell) SE Coincidence**: when only a single AP serves UE $k$ (`[Unique ιM]`,
e.g. `ιM = Fin 1`) and `a_k ≠ 0`, Level 3 and Level 2 spectral efficiencies coincide identically. -/
theorem ulLevel1SingletonSE_eq {ιM ιK : Type*} [Fintype ιM] [Unique ιM]
    (tau_u tau_c : ℝ) (D_l : Finset ιK) (rho_u : ℝ) (varsigma : ιK → ℝ)
    {a_k : ιM → ℂ} (ha : a_k ≠ 0) (mean_g_kk : ιM → ℂ)
    (E_g_outer : ιK → Matrix ιM ιM ℂ) (D_k : Matrix ιM ιM ℂ) (k : ιK) :
    ulLevel3SE tau_u tau_c D_l rho_u varsigma a_k mean_g_kk E_g_outer D_k k =
      ulLevel2SE tau_u tau_c D_l rho_u varsigma mean_g_kk E_g_outer D_k k := by
  unfold ulLevel3SE ulLevel2SE
  rw [ulLevel1SingletonSINR_eq D_l rho_u varsigma ha mean_g_kk E_g_outer D_k k]

end Papers.arxiv_2408_14598
