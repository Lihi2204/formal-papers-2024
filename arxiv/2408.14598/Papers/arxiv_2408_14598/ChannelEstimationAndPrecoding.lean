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

public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Affine
public import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Moments
import Mathlib.Data.Matrix.ColumnRowPartitioned
import TauCeti.Probability.Distributions.Gaussian.Independence
import Mathlib.Tactic

/-!
# Uplink Channel Estimation and Downlink Precoding in Cell-Free Massive MIMO

Formalizes Section III.A (uplink training, MMSE channel estimation, Gaussian error laws and
estimate-error independence, and pilot contamination) and Section III.B (downlink precoding: CZF,
CB, NCB, ECB, FZF, PZF, and PPZF) of Mohammadi, Mobini, Ngo, and Matthaiou, *"Next Generation
Multiple Access with Cell-Free Massive MIMO"*, `arXiv:2408.14598v1`, under standard Lean axioms.

## Source correspondence
- `Final_CameraReady.tex`, Section III.A (`\label{sec:CHE}`,
  lines 1094–1128, Eqs. 15–17, Def. 8) and Section III.B (`\label{sec:DL precod}`, lines
  1146–1173).
-/

public section

namespace Papers.arxiv_2408_14598

open MeasureTheory ProbabilityTheory TauCeti TauCeti.Probability
open scoped BigOperators Matrix ComplexOrder

/-! ## Section III.A: Uplink Training, Pilot Projection, and Noise Law -/

/-- Mutually orthogonal pilot family $\boldsymbol{\psi}_a^H \boldsymbol{\psi}_b =
\tau_{u,p}\delta_{ab}$. -/
def IsMutuallyOrthogonalPilotSet {ιTau : Type*} [Fintype ιTau] [DecidableEq ιTau]
    (tau_up : ℝ) (psi : ιTau → ιTau → ℂ) : Prop :=
  ∀ a b : ιTau, dotProduct (star (psi a)) (psi b) = if a = b then (tau_up : ℂ) else 0

/-- Co-pilot user subset $\mathcal{P}_k = \{t \in \mathcal{K} \mid i_t = i_k\}$. -/
def coPilotSet {ιK ιTau : Type*} [Fintype ιK] [DecidableEq ιTau]
    (pilotIndex : ιK → ιTau) (k : ιK) : Finset ιK :=
  Finset.univ.filter (fun t => pilotIndex t = pilotIndex k)

/-- Membership in `coPilotSet` holds if and only if the two UEs share the same pilot index. -/
@[simp]
theorem mem_coPilotSet_iff {ιK ιTau : Type*} [Fintype ιK] [DecidableEq ιTau]
    (pilotIndex : ιK → ιTau) (k t : ιK) :
    t ∈ coPilotSet pilotIndex k ↔ pilotIndex t = pilotIndex k := by
  simp [coPilotSet]

/-- Every UE $k$ belongs to its own co-pilot set $\mathcal{P}_k$. -/
theorem self_mem_coPilotSet {ιK ιTau : Type*} [Fintype ιK] [DecidableEq ιTau]
    (pilotIndex : ιK → ιTau) (k : ιK) : k ∈ coPilotSet pilotIndex k := by
  simp [coPilotSet]

/-- If $t \in \mathcal{P}_k$, then $\mathcal{P}_t = \mathcal{P}_k$. -/
theorem coPilotSet_eq_of_mem {ιK ιTau : Type*} [Fintype ιK] [DecidableEq ιTau]
    {pilotIndex : ιK → ιTau} {k t : ιK} (ht : t ∈ coPilotSet pilotIndex k) :
    coPilotSet pilotIndex t = coPilotSet pilotIndex k := by
  rw [mem_coPilotSet_iff] at ht; ext i; simp [ht]

/-- Inner product $\boldsymbol{\psi}_{i_t}^H \boldsymbol{\psi}_{i_k} = \tau_{u,p}$ for
$t \in \mathcal{P}_k$ and $0$ otherwise. -/
theorem pilotInnerProduct_eq {ιK ιTau : Type*}
    [Fintype ιK] [Fintype ιTau] [DecidableEq ιK] [DecidableEq ιTau]
    {tau_up : ℝ} {psi : ιTau → ιTau → ℂ} (horth : IsMutuallyOrthogonalPilotSet tau_up psi)
    (pilotIndex : ιK → ιTau) (t k : ιK) :
    dotProduct (star (psi (pilotIndex t))) (psi (pilotIndex k)) =
      if t ∈ coPilotSet pilotIndex k then (tau_up : ℂ) else 0 := by
  rw [horth (pilotIndex t) (pilotIndex k)]; simp only [mem_coPilotSet_iff]

/-- When $\tau_{u,p} < K$, there exist distinct UEs $k \neq t$ sharing a pilot
($t \in \mathcal{P}_k$). -/
theorem exists_pilot_reuse_of_card_lt {ιK ιTau : Type*}
    [Fintype ιK] [Fintype ιTau] [DecidableEq ιTau]
    (pilotIndex : ιK → ιTau) (hcard : Fintype.card ιTau < Fintype.card ιK) :
    ∃ k t : ιK, k ≠ t ∧ t ∈ coPilotSet pilotIndex k := by
  obtain ⟨k, t, hne, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt pilotIndex hcard
  exact ⟨k, t, hne, (mem_coPilotSet_iff pilotIndex k t).mpr heq.symm⟩

/-- Uplink received pilot matrix
$\mathbf{Y}_\ell = \sum_{i=1}^K \sqrt{\varsigma_i p_p}\mathbf{h}_{\ell i}
\boldsymbol{\psi}_{i_i}^H + \mathbf{N}_\ell \in \mathbb{C}^{N \times \tau_{u,p}}$. -/
noncomputable def ulReceivedPilotMatrix {ιK ιN ιTau : Type*} [Fintype ιK]
    (varsigma : ιK → ℝ) (p_p : ℝ) (h_l : ιK → ιN → ℂ)
    (pilotIndex : ιK → ιTau) (psi : ιTau → ιTau → ℂ)
    (N_l : Matrix ιN ιTau ℂ) : Matrix ιN ιTau ℂ :=
  Matrix.of (fun n j =>
    (∑ i : ιK, (Real.sqrt (varsigma i * p_p) : ℂ) * h_l i n * star (psi (pilotIndex i) j)) +
      N_l n j)

/-- Projected pilot observation $\mathbf{y}_{\ell k} = \frac{1}{\sqrt{\tau_{u,p}}}
\mathbf{Y}_\ell \boldsymbol{\psi}_{i_k} \in \mathbb{C}^N$. -/
noncomputable def ulProjectedPilotSignal {ιN ιTau : Type*} [Fintype ιTau]
    (tau_up : ℝ) (Y_l : Matrix ιN ιTau ℂ) (psi_ik : ιTau → ℂ) (n : ιN) : ℂ :=
  (((Real.sqrt tau_up)⁻¹ : ℝ) : ℂ) * Y_l.mulVec psi_ik n

/-- Projected pilot noise $\mathbf{n}_{\ell k} = \frac{1}{\sqrt{\tau_{u,p}}}
\mathbf{N}_\ell \boldsymbol{\psi}_{i_k} \in \mathbb{C}^N$. -/
noncomputable def ulProjectedPilotNoise {ιN ιTau : Type*} [Fintype ιTau]
    (tau_up : ℝ) (N_l : Matrix ιN ιTau ℂ) (psi_ik : ιTau → ℂ) (n : ιN) : ℂ :=
  (((Real.sqrt tau_up)⁻¹ : ℝ) : ℂ) * N_l.mulVec psi_ik n

/-- Closed-form projected pilot signal
$\sum_{i \in \mathcal{P}_k} \sqrt{\tau_{u,p}\varsigma_i p_p}\mathbf{h}_{\ell i} +
\mathbf{n}_{\ell k}$. -/
noncomputable def ulProjectedPilotClosedForm {ιK ιN ιTau : Type*}
    [Fintype ιK] [Fintype ιTau] [DecidableEq ιTau]
    (tau_up p_p : ℝ) (varsigma : ιK → ℝ) (h_l : ιK → ιN → ℂ)
    (pilotIndex : ιK → ιTau) (psi : ιTau → ιTau → ℂ)
    (N_l : Matrix ιN ιTau ℂ) (k : ιK) (n : ιN) : ℂ :=
  (∑ i ∈ coPilotSet pilotIndex k, (Real.sqrt (tau_up * varsigma i * p_p) : ℂ) * h_l i n) +
    ulProjectedPilotNoise tau_up N_l (psi (pilotIndex k)) n

/-- Projecting $\mathbf{Y}_\ell$ onto $\boldsymbol{\psi}_{i_k}/\sqrt{\tau_{u,p}}$ under mutually
orthogonal pilots yields `ulProjectedPilotClosedForm`. -/
theorem ulProjectedPilotSignal_eq_closedForm {ιK ιN ιTau : Type*}
    [Fintype ιK] [Fintype ιTau] [DecidableEq ιTau]
    {tau_up p_p : ℝ} {varsigma : ιK → ℝ} {psi : ιTau → ιTau → ℂ}
    (hτ : 0 < tau_up) (horth : IsMutuallyOrthogonalPilotSet tau_up psi)
    (h_l : ιK → ιN → ℂ) (pilotIndex : ιK → ιTau)
    (N_l : Matrix ιN ιTau ℂ) (k : ιK) (n : ιN) :
    ulProjectedPilotSignal tau_up
      (ulReceivedPilotMatrix varsigma p_p h_l pilotIndex psi N_l) (psi (pilotIndex k)) n =
      ulProjectedPilotClosedForm tau_up p_p varsigma h_l pilotIndex psi N_l k n := by
  classical
  unfold ulProjectedPilotSignal ulProjectedPilotClosedForm ulProjectedPilotNoise
  unfold ulReceivedPilotMatrix Matrix.mulVec dotProduct
  simp only [Matrix.of_apply, add_mul, Finset.sum_add_distrib, mul_add]
  congr 1; simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
  have hsum :
      (∑ y : ιK, ∑ x : ιTau, (Real.sqrt (varsigma y * p_p) : ℂ) * h_l y n *
          star (psi (pilotIndex y) x) * psi (pilotIndex k) x) =
      ∑ y : ιK, (Real.sqrt (varsigma y * p_p) : ℂ) * h_l y n *
        (if y ∈ coPilotSet pilotIndex k then (tau_up : ℂ) else 0) := by
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [← pilotInnerProduct_eq horth pilotIndex y k, dotProduct, Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ ↦ by simp only [Pi.star_apply]; ring
  rw [hsum]
  simp only [mul_ite, mul_zero, ← Finset.sum_filter, Finset.filter_mem_eq_inter,
    Finset.univ_inter, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have h1 : (Real.sqrt tau_up)⁻¹ * tau_up = Real.sqrt tau_up := by
    rw [inv_mul_eq_iff_eq_mul₀ (Real.sqrt_pos.mpr hτ).ne', Real.mul_self_sqrt hτ.le]
  have hrad : (Real.sqrt tau_up)⁻¹ * (Real.sqrt (varsigma i * p_p) * tau_up) =
      Real.sqrt (tau_up * varsigma i * p_p) := by
    rw [mul_comm (Real.sqrt (varsigma i * p_p)), ← mul_assoc, h1, ← Real.sqrt_mul hτ.le]; ring_nf
  calc (((Real.sqrt tau_up)⁻¹ : ℝ) : ℂ) *
        ((Real.sqrt (varsigma i * p_p) : ℂ) * h_l i n * (tau_up : ℂ))
      = (((Real.sqrt tau_up)⁻¹ * (Real.sqrt (varsigma i * p_p) * tau_up) : ℝ) : ℂ) *
          h_l i n := by push_cast; ring
    _ = (Real.sqrt (tau_up * varsigma i * p_p) : ℂ) * h_l i n := by rw [hrad]

/-- Co-pilot UEs $t \in \mathcal{P}_k$ share the projected pilot vector
$\mathbf{y}_{\ell t} = \mathbf{y}_{\ell k}$. -/
theorem ulProjectedPilotSignal_eq_of_mem_coPilotSet {ιK ιN ιTau : Type*}
    [Fintype ιK] [Fintype ιTau] [DecidableEq ιTau]
    {pilotIndex : ιK → ιTau} {k t : ιK} (ht : t ∈ coPilotSet pilotIndex k)
    (tau_up : ℝ) (Y_l : Matrix ιN ιTau ℂ) (psi : ιTau → ιTau → ℂ) :
    ulProjectedPilotSignal tau_up Y_l (psi (pilotIndex t)) =
      ulProjectedPilotSignal tau_up Y_l (psi (pilotIndex k)) := by
  rw [mem_coPilotSet_iff] at ht; rw [ht]

private noncomputable def ulProjectedPilotNoiseMat {ιN ιTau : Type*} [DecidableEq ιN]
    (tau_up : ℝ) (psi_ik : ιTau → ℂ) : Matrix ιN (ιN × ιTau) ℂ :=
  Matrix.of fun n p ↦ if n = p.1 then (((Real.sqrt tau_up)⁻¹ : ℝ) : ℂ) * psi_ik p.2 else 0

private lemma ulProjectedPilotNoiseMat_mulVec {ιN ιTau : Type*}
    [Fintype ιN] [Fintype ιTau] [DecidableEq ιN]
    (tau_up : ℝ) (psi_ik : ιTau → ℂ) (z : (ιN × ιTau) → ℂ) :
    ulProjectedPilotNoiseMat tau_up psi_ik *ᵥ z =
      ulProjectedPilotNoise tau_up (Matrix.of fun n j ↦ z (n, j)) psi_ik := by
  ext n
  simp only [ulProjectedPilotNoiseMat, ulProjectedPilotNoise, Matrix.mulVec, dotProduct,
    Matrix.of_apply, Fintype.sum_prod_type, ite_mul, zero_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

private lemma ulProjectedPilotNoiseMat_mul_conjTranspose {ιN ιTau : Type*}
    [Fintype ιN] [Fintype ιTau] [DecidableEq ιN]
    {tau_up : ℝ} (hτ : 0 < tau_up) {psi_ik : ιTau → ℂ}
    (hnorm : dotProduct (star psi_ik) psi_ik = (tau_up : ℂ)) :
    ulProjectedPilotNoiseMat (ιN := ιN) tau_up psi_ik *
      (ulProjectedPilotNoiseMat (ιN := ιN) tau_up psi_ik)ᴴ = (1 : Matrix ιN ιN ℂ) := by
  ext n m
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, ulProjectedPilotNoiseMat,
    Matrix.of_apply, Matrix.one_apply, Fintype.sum_prod_type]
  by_cases hnm : n = m
  · subst hnm
    rw [Finset.sum_comm]
    simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    have hc : (((Real.sqrt tau_up)⁻¹ : ℝ) : ℂ) *
        star (((Real.sqrt tau_up)⁻¹ : ℝ) : ℂ) = ((tau_up⁻¹ : ℝ) : ℂ) := by
      rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, ← sq, inv_pow,
        Real.sq_sqrt hτ.le]
    calc ∑ j : ιTau, ((((Real.sqrt tau_up)⁻¹ : ℝ) : ℂ) * psi_ik j) *
          star ((((Real.sqrt tau_up)⁻¹ : ℝ) : ℂ) * psi_ik j)
        = ((((Real.sqrt tau_up)⁻¹ : ℝ) : ℂ) * star (((Real.sqrt tau_up)⁻¹ : ℝ) : ℂ)) *
            dotProduct (star psi_ik) psi_ik := by
          rw [dotProduct, Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ ↦ by rw [star_mul, Pi.star_apply]; ring
      _ = ((tau_up⁻¹ : ℝ) : ℂ) * (tau_up : ℂ) := by rw [hc, hnorm]
      _ = 1 := by rw [← Complex.ofReal_mul, inv_mul_cancel₀ hτ.ne', Complex.ofReal_one]
  · simp [hnm, Ne.symm hnm]

/-- **Projected pilot noise law (`Final_CameraReady.tex:1112`)**: if $\mathbf{N}_\ell \in
\mathbb{C}^{N \times \tau_{u,p}}$ has i.i.d. $\mathcal{CN}(0, \sigma_n^2)$ entries and
$\|\boldsymbol{\psi}_{i_k}\|^2 = \tau_{u,p} > 0$, then $\mathbf{n}_{\ell k} =
\frac{1}{\sqrt{\tau_{u,p}}}\mathbf{N}_\ell \boldsymbol{\psi}_{i_k} \sim
\mathcal{CN}(\mathbf{0}, \sigma_n^2 \mathbf{I}_N)$. -/
theorem map_ulProjectedPilotNoise_properComplexGaussianMeasure {ιN ιTau : Type*}
    [Fintype ιN] [Fintype ιTau] [DecidableEq ιN] [DecidableEq ιTau]
    {tau_up sigma_n_sq : ℝ} (hτ : 0 < tau_up) (hσ : 0 ≤ sigma_n_sq)
    {psi_ik : ιTau → ℂ} (hnorm : dotProduct (star psi_ik) psi_ik = (tau_up : ℂ)) :
    (properComplexGaussianMeasure (0 : (ιN × ιTau) → ℂ)
        (((sigma_n_sq : ℝ) : ℂ) • (1 : Matrix (ιN × ιTau) (ιN × ιTau) ℂ))).map
        (fun z ↦ ulProjectedPilotNoise tau_up (Matrix.of fun n j ↦ z (n, j)) psi_ik) =
      properComplexGaussianMeasure (0 : ιN → ℂ)
        (((sigma_n_sq : ℝ) : ℂ) • (1 : Matrix ιN ιN ℂ)) := by
  have hPSD : (((sigma_n_sq : ℝ) : ℂ) • (1 : Matrix (ιN × ιTau) (ιN × ιTau) ℂ)).PosSemidef := by
    rw [Complex.coe_smul]; exact Matrix.PosSemidef.one.smul hσ
  have hfun : (fun z : (ιN × ιTau) → ℂ ↦
      ulProjectedPilotNoise tau_up (Matrix.of fun n j ↦ z (n, j)) psi_ik) =
      fun z ↦ ulProjectedPilotNoiseMat tau_up psi_ik *ᵥ z + 0 :=
    funext fun z ↦ by rw [ulProjectedPilotNoiseMat_mulVec, add_zero]
  rw [hfun, map_affine_properComplexGaussianMeasure 0 hPSD _ 0, Matrix.mulVec_zero, add_zero,
    Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
    ulProjectedPilotNoiseMat_mul_conjTranspose hτ hnorm]

/-- `HasLaw` form of `map_ulProjectedPilotNoise_properComplexGaussianMeasure`. -/
theorem hasLaw_ulProjectedPilotNoise_of_iid {Ω ιN ιTau : Type*}
    [MeasurableSpace Ω] [Fintype ιN] [Fintype ιTau] [DecidableEq ιN] [DecidableEq ιTau]
    {P : Measure Ω} {N_l : Ω → Matrix ιN ιTau ℂ} {tau_up sigma_n_sq : ℝ}
    (hτ : 0 < tau_up) (hσ : 0 ≤ sigma_n_sq)
    (hN : HasLaw (fun ω (p : ιN × ιTau) ↦ N_l ω p.1 p.2)
      (properComplexGaussianMeasure (0 : (ιN × ιTau) → ℂ)
        (((sigma_n_sq : ℝ) : ℂ) • (1 : Matrix (ιN × ιTau) (ιN × ιTau) ℂ))) P)
    {psi_ik : ιTau → ℂ} (hnorm : dotProduct (star psi_ik) psi_ik = (tau_up : ℂ)) :
    HasLaw (fun ω ↦ ulProjectedPilotNoise tau_up (N_l ω) psi_ik)
      (properComplexGaussianMeasure (0 : ιN → ℂ)
        (((sigma_n_sq : ℝ) : ℂ) • (1 : Matrix ιN ιN ℂ))) P := by
  have hmeas : Measurable (fun z : (ιN × ιTau) → ℂ ↦
      ulProjectedPilotNoise tau_up (Matrix.of fun n j ↦ z (n, j)) psi_ik) := by
    have hL : (fun z : (ιN × ιTau) → ℂ ↦
        ulProjectedPilotNoise tau_up (Matrix.of fun n j ↦ z (n, j)) psi_ik) =
        fun z ↦ ulProjectedPilotNoiseMat tau_up psi_ik *ᵥ z :=
      funext fun z ↦ (ulProjectedPilotNoiseMat_mulVec tau_up psi_ik z).symm
    rw [hL]; fun_prop
  exact (HasLaw.mk hmeas.aemeasurable
    (map_ulProjectedPilotNoise_properComplexGaussianMeasure (ιN := ιN) hτ hσ hnorm)).comp hN

/-! ## Section III.A: MMSE Channel Estimation, Error Law, and Independence -/

/-- Observation covariance $\boldsymbol{\Phi}_{\ell k} = \sum_{i \in \mathcal{P}_k}
\tau_{u,p}\varsigma_i p_p \mathbf{R}_{\ell i} + \sigma_n^2\mathbf{I}_N$. -/
noncomputable def mmseObservationCov {ιK ιN ιTau : Type*}
    [Fintype ιK] [DecidableEq ιN] [DecidableEq ιTau]
    (tau_up p_p sigma_n_sq : ℝ) (varsigma : ιK → ℝ)
    (pilotIndex : ιK → ιTau) (R_l : ιK → Matrix ιN ιN ℂ) (k : ιK) : Matrix ιN ιN ℂ :=
  (∑ i ∈ coPilotSet pilotIndex k, ((tau_up * varsigma i * p_p : ℝ) : ℂ) • R_l i) +
    ((sigma_n_sq : ℝ) : ℂ) • (1 : Matrix ιN ιN ℂ)

/-- Co-pilot users $t \in \mathcal{P}_k$ share the observation covariance
$\boldsymbol{\Phi}_{\ell t} = \boldsymbol{\Phi}_{\ell k}$. -/
theorem mmseObservationCov_eq_of_mem_coPilotSet {ιK ιN ιTau : Type*}
    [Fintype ιK] [DecidableEq ιN] [DecidableEq ιTau]
    {pilotIndex : ιK → ιTau} {k t : ιK} (ht : t ∈ coPilotSet pilotIndex k)
    (tau_up p_p sigma_n_sq : ℝ) (varsigma : ιK → ℝ) (R_l : ιK → Matrix ιN ιN ℂ) :
    mmseObservationCov tau_up p_p sigma_n_sq varsigma pilotIndex R_l t =
      mmseObservationCov tau_up p_p sigma_n_sq varsigma pilotIndex R_l k := by
  unfold mmseObservationCov; rw [coPilotSet_eq_of_mem ht]

/-- Under $\mathbf{R}_{\ell i} \succeq \mathbf{0}$, $\tau_{u,p}, p_p, \varsigma_i \ge 0$, and
$\sigma_n^2 > 0$, $\boldsymbol{\Phi}_{\ell k}$ is positive definite. -/
theorem mmseObservationCov_posDef {ιK ιN ιTau : Type*}
    [Fintype ιK] [DecidableEq ιN] [DecidableEq ιTau]
    {tau_up p_p sigma_n_sq : ℝ} (hτ : 0 ≤ tau_up) (hp : 0 ≤ p_p) (hσ : 0 < sigma_n_sq)
    {varsigma : ιK → ℝ} (hς : ∀ i, 0 ≤ varsigma i) (pilotIndex : ιK → ιTau)
    {R_l : ιK → Matrix ιN ιN ℂ} (hR : ∀ i, (R_l i).PosSemidef) (k : ιK) :
    (mmseObservationCov tau_up p_p sigma_n_sq varsigma pilotIndex R_l k).PosDef := by
  unfold mmseObservationCov
  have hsum : (∑ i ∈ coPilotSet pilotIndex k,
      ((tau_up * varsigma i * p_p : ℝ) : ℂ) • R_l i).PosSemidef := by
    refine Matrix.posSemidef_sum _ fun i _ ↦ ?_
    rw [Complex.coe_smul]; exact (hR i).smul (mul_nonneg (mul_nonneg hτ (hς i)) hp)
  have hnoise : (((sigma_n_sq : ℝ) : ℂ) • (1 : Matrix ιN ιN ℂ)).PosDef := by
    rw [Complex.coe_smul]; exact Matrix.PosDef.one.smul hσ
  rw [add_comm]
  exact hnoise.add_posSemidef hsum

/-- Decomposition $\boldsymbol{\Phi}_{\ell k} = \tau_{u,p}\varsigma_k p_p \mathbf{R}_{\ell k} +
\boldsymbol{\Psi}_{\ell k}$ separating UE $k$'s signal covariance from the co-pilot
interference-plus-noise covariance. -/
theorem mmseObservationCov_eq_smul_add {ιK ιN ιTau : Type*}
    [Fintype ιK] [DecidableEq ιK] [DecidableEq ιN] [DecidableEq ιTau]
    (tau_up p_p sigma_n_sq : ℝ) (varsigma : ιK → ℝ)
    (pilotIndex : ιK → ιTau) (R_l : ιK → Matrix ιN ιN ℂ) (k : ιK) :
    mmseObservationCov tau_up p_p sigma_n_sq varsigma pilotIndex R_l k =
      ((tau_up * varsigma k * p_p : ℝ) : ℂ) • R_l k +
        ((∑ i ∈ (coPilotSet pilotIndex k).erase k,
            ((tau_up * varsigma i * p_p : ℝ) : ℂ) • R_l i) +
          ((sigma_n_sq : ℝ) : ℂ) • (1 : Matrix ιN ιN ℂ)) := by
  unfold mmseObservationCov
  rw [← Finset.add_sum_erase _ _ (self_mem_coPilotSet pilotIndex k), add_assoc]

/-- MMSE channel estimate $\hat{\mathbf{h}}_{\ell k} = \sqrt{\tau_{u,p}\varsigma_k p_p}
\mathbf{R}_{\ell k}\boldsymbol{\Phi}_{\ell k}^{-1}\mathbf{y}_{\ell k}$. -/
noncomputable def mmseChannelEstimate {ιN : Type*} [Fintype ιN] [DecidableEq ιN]
    (tau_up varsigma_k p_p : ℝ) (R_lk Phi_lk : Matrix ιN ιN ℂ) (y_lk : ιN → ℂ) : ιN → ℂ :=
  (Real.sqrt (tau_up * varsigma_k * p_p) : ℂ) • (R_lk * Phi_lk⁻¹).mulVec y_lk

/-- MMSE channel estimation error $\tilde{\mathbf{h}}_{\ell k} = \mathbf{h}_{\ell k} -
\hat{\mathbf{h}}_{\ell k}$. -/
noncomputable def mmseError {ιN : Type*} [Fintype ιN] [DecidableEq ιN]
    (tau_up varsigma_k p_p : ℝ) (R_lk Phi_lk : Matrix ιN ιN ℂ)
    (h_lk y_lk : ιN → ℂ) : ιN → ℂ :=
  h_lk - mmseChannelEstimate tau_up varsigma_k p_p R_lk Phi_lk y_lk

/-- Covariance $\mathbf{\Gamma}_{\ell k} = \tau_{u,p}\varsigma_k p_p \mathbf{R}_{\ell k}
\boldsymbol{\Phi}_{\ell k}^{-1}\mathbf{R}_{\ell k}$ of $\hat{\mathbf{h}}_{\ell k}$. -/
noncomputable def mmseEstimateCov {ιN : Type*} [Fintype ιN] [DecidableEq ιN]
    (tau_up varsigma_k p_p : ℝ) (R_lk Phi_lk : Matrix ιN ιN ℂ) : Matrix ιN ιN ℂ :=
  ((tau_up * varsigma_k * p_p : ℝ) : ℂ) • (R_lk * Phi_lk⁻¹ * R_lk)

/-- Covariance $\mathbf{C}_{\ell k} = \mathbf{R}_{\ell k} - \mathbf{\Gamma}_{\ell k}$ of
$\tilde{\mathbf{h}}_{\ell k} = \mathbf{h}_{\ell k} - \hat{\mathbf{h}}_{\ell k}$. -/
noncomputable def mmseErrorCov {ιN : Type*} [Fintype ιN] [DecidableEq ιN]
    (tau_up varsigma_k p_p : ℝ) (R_lk Phi_lk : Matrix ιN ιN ℂ) : Matrix ιN ιN ℂ :=
  R_lk - mmseEstimateCov tau_up varsigma_k p_p R_lk Phi_lk

/-- Orthogonality decomposition $\mathbf{\Gamma}_{\ell k} + \mathbf{C}_{\ell k} =
\mathbf{R}_{\ell k}$. -/
@[simp]
theorem mmseEstimateCov_add_mmseErrorCov {ιN : Type*} [Fintype ιN] [DecidableEq ιN]
    (tau_up varsigma_k p_p : ℝ) (R_lk Phi_lk : Matrix ιN ιN ℂ) :
    mmseEstimateCov tau_up varsigma_k p_p R_lk Phi_lk +
      mmseErrorCov tau_up varsigma_k p_p R_lk Phi_lk = R_lk :=
  add_sub_cancel _ _

/-- Linear MMSE gain matrix $\mathbf{A}_{\ell k} = \sqrt{\tau_{u,p}\varsigma_k p_p}
\mathbf{R}_{\ell k}\boldsymbol{\Phi}_{\ell k}^{-1}$. -/
noncomputable def mmseGainMatrix {ιN : Type*} [Fintype ιN] [DecidableEq ιN]
    (tau_up varsigma_k p_p : ℝ) (R_lk Phi_lk : Matrix ιN ιN ℂ) : Matrix ιN ιN ℂ :=
  (Real.sqrt (tau_up * varsigma_k * p_p) : ℂ) • (R_lk * Phi_lk⁻¹)

/-- The MMSE channel estimate equals `mmseGainMatrix` applied to $\mathbf{y}_{\ell k}$. -/
theorem mmseChannelEstimate_eq_mmseGainMatrix_mulVec {ιN : Type*}
    [Fintype ιN] [DecidableEq ιN]
    (tau_up varsigma_k p_p : ℝ) (R_lk Phi_lk : Matrix ιN ιN ℂ) (y_lk : ιN → ℂ) :
    mmseChannelEstimate tau_up varsigma_k p_p R_lk Phi_lk y_lk =
      mmseGainMatrix tau_up varsigma_k p_p R_lk Phi_lk *ᵥ y_lk := by
  unfold mmseChannelEstimate mmseGainMatrix; rw [Matrix.smul_mulVec]

/-- **MMSE estimate covariance identity**: $\mathbf{A}_{\ell k}\boldsymbol{\Phi}_{\ell k}
\mathbf{A}_{\ell k}^H = \mathbf{\Gamma}_{\ell k}$. -/
theorem mmseGainMatrix_mul_obsCov_mul_conjTranspose {ιN : Type*}
    [Fintype ιN] [DecidableEq ιN]
    {tau_up varsigma_k p_p : ℝ} {R_lk Phi_lk : Matrix ιN ιN ℂ}
    (hc : 0 ≤ tau_up * varsigma_k * p_p)
    (hR : R_lk.IsHermitian) (hPhi : Phi_lk.IsHermitian) (hunit : IsUnit Phi_lk.det) :
    mmseGainMatrix tau_up varsigma_k p_p R_lk Phi_lk * Phi_lk *
        (mmseGainMatrix tau_up varsigma_k p_p R_lk Phi_lk)ᴴ =
      mmseEstimateCov tau_up varsigma_k p_p R_lk Phi_lk := by
  unfold mmseGainMatrix mmseEstimateCov
  have hPhi_inv_H : (Phi_lk⁻¹)ᴴ = Phi_lk⁻¹ := by rw [Matrix.conjTranspose_nonsing_inv, hPhi.eq]
  rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
    Matrix.conjTranspose_mul, hPhi_inv_H, hR.eq, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.smul_mul, smul_smul, ← Complex.ofReal_mul, Real.mul_self_sqrt hc]
  congr 1; simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc Phi_lk⁻¹ Phi_lk, Matrix.nonsing_inv_mul _ hunit, Matrix.one_mul]

/-- **MMSE orthogonality principle**: $\sqrt{\tau_{u,p}\varsigma_k p_p}\mathbf{R}_{\ell k} -
\mathbf{A}_{\ell k}\boldsymbol{\Phi}_{\ell k} = \mathbf{0}$. -/
theorem mmseError_crossCov_eq_zero {ιN : Type*} [Fintype ιN] [DecidableEq ιN]
    (tau_up varsigma_k p_p : ℝ) (R_lk : Matrix ιN ιN ℂ)
    {Phi_lk : Matrix ιN ιN ℂ} (hunit : IsUnit Phi_lk.det) :
    (Real.sqrt (tau_up * varsigma_k * p_p) : ℂ) • R_lk -
      mmseGainMatrix tau_up varsigma_k p_p R_lk Phi_lk * Phi_lk = 0 := by
  unfold mmseGainMatrix
  rw [Matrix.smul_mul, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hunit, Matrix.mul_one, sub_self]

/-- **MMSE estimation error covariance identity**: expanding $\mathrm{Cov}(\mathbf{h}_{\ell k} -
\mathbf{A}_{\ell k}\mathbf{y}_{\ell k})$ yields $\mathbf{C}_{\ell k}$. -/
theorem mmseError_cov_eq_mmseErrorCov {ιN : Type*} [Fintype ιN] [DecidableEq ιN]
    {tau_up varsigma_k p_p : ℝ} {R_lk Phi_lk : Matrix ιN ιN ℂ}
    (hc : 0 ≤ tau_up * varsigma_k * p_p)
    (hR : R_lk.IsHermitian) (hPhi : Phi_lk.IsHermitian) (hunit : IsUnit Phi_lk.det) :
    R_lk - mmseGainMatrix tau_up varsigma_k p_p R_lk Phi_lk *
        ((Real.sqrt (tau_up * varsigma_k * p_p) : ℂ) • R_lk) -
      ((Real.sqrt (tau_up * varsigma_k * p_p) : ℂ) • R_lk) *
        (mmseGainMatrix tau_up varsigma_k p_p R_lk Phi_lk)ᴴ +
      mmseGainMatrix tau_up varsigma_k p_p R_lk Phi_lk * Phi_lk *
        (mmseGainMatrix tau_up varsigma_k p_p R_lk Phi_lk)ᴴ =
      mmseErrorCov tau_up varsigma_k p_p R_lk Phi_lk := by
  have h1 : mmseGainMatrix tau_up varsigma_k p_p R_lk Phi_lk *
      ((Real.sqrt (tau_up * varsigma_k * p_p) : ℂ) • R_lk) =
      mmseEstimateCov tau_up varsigma_k p_p R_lk Phi_lk := by
    unfold mmseGainMatrix mmseEstimateCov
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← Complex.ofReal_mul, Real.mul_self_sqrt hc]
  have h2 : ((Real.sqrt (tau_up * varsigma_k * p_p) : ℂ) • R_lk) *
      (mmseGainMatrix tau_up varsigma_k p_p R_lk Phi_lk)ᴴ =
      mmseEstimateCov tau_up varsigma_k p_p R_lk Phi_lk := by
    unfold mmseGainMatrix mmseEstimateCov
    rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
      Matrix.conjTranspose_mul, Matrix.conjTranspose_nonsing_inv, hPhi.eq, hR.eq,
      Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← Complex.ofReal_mul,
      Real.mul_self_sqrt hc, Matrix.mul_assoc]
  rw [h1, h2, mmseGainMatrix_mul_obsCov_mul_conjTranspose hc hR hPhi hunit]
  unfold mmseErrorCov; abel

/-- **Proper complex Gaussian law of the MMSE channel estimate**: when $\mathbf{y}_{\ell k} \sim
\mathcal{CN}(\mathbf{0}, \boldsymbol{\Phi}_{\ell k})$ with $\boldsymbol{\Phi}_{\ell k} \succ
\mathbf{0}$, $\hat{\mathbf{h}}_{\ell k} \sim \mathcal{CN}(\mathbf{0}, \mathbf{\Gamma}_{\ell k})$.
-/
theorem map_mmseChannelEstimate_properComplexGaussianMeasure {ιN : Type*}
    [Fintype ιN] [DecidableEq ιN]
    {tau_up varsigma_k p_p : ℝ} {R_lk Phi_lk : Matrix ιN ιN ℂ}
    (hc : 0 ≤ tau_up * varsigma_k * p_p)
    (hR : R_lk.IsHermitian) (hPhi : Phi_lk.PosDef) :
    (properComplexGaussianMeasure (0 : ιN → ℂ) Phi_lk).map
        (mmseChannelEstimate tau_up varsigma_k p_p R_lk Phi_lk) =
      properComplexGaussianMeasure (0 : ιN → ℂ)
        (mmseEstimateCov tau_up varsigma_k p_p R_lk Phi_lk) := by
  have hfun : mmseChannelEstimate tau_up varsigma_k p_p R_lk Phi_lk =
      fun y ↦ mmseGainMatrix tau_up varsigma_k p_p R_lk Phi_lk *ᵥ y + 0 :=
    funext fun y ↦ by rw [mmseChannelEstimate_eq_mmseGainMatrix_mulVec, add_zero]
  have hunit : IsUnit Phi_lk.det := (Matrix.isUnit_iff_isUnit_det _).mp hPhi.isUnit
  rw [hfun, map_affine_properComplexGaussianMeasure 0 hPhi.posSemidef
      (mmseGainMatrix tau_up varsigma_k p_p R_lk Phi_lk) 0,
    Matrix.mulVec_zero, add_zero,
    mmseGainMatrix_mul_obsCov_mul_conjTranspose hc hR hPhi.isHermitian hunit]

/-- Block-diagonal covariance $\mathrm{diag}(\mathbf{R}_{\ell k}, \boldsymbol{\Psi}_{\ell k})$
for the independent pair $(\mathbf{h}_{\ell k}, \mathbf{w}_{\ell k}) \in \mathbb{C}^N \times
\mathbb{C}^N$ of true channel and co-pilot interference-plus-noise. -/
def mmseJointBlockCov {ιN : Type*} (R_lk Psi_lk : Matrix ιN ιN ℂ) :
    Matrix (ιN ⊕ ιN) (ιN ⊕ ιN) ℂ :=
  Matrix.fromBlocks R_lk 0 0 Psi_lk

private lemma fromBlocks_diag_posSemidef {ιN : Type*} [Finite ιN]
    {R_lk Psi_lk : Matrix ιN ιN ℂ} (hR : R_lk.PosSemidef) (hPsi : Psi_lk.PosSemidef) :
    (mmseJointBlockCov R_lk Psi_lk).PosSemidef := by
  classical
  let := Fintype.ofFinite ιN
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ ?_
  · ext (i | i) (j | j) <;> simp [mmseJointBlockCov, hR.isHermitian.apply, hPsi.isHermitian.apply]
  · intro x
    have hmul : mmseJointBlockCov R_lk Psi_lk *ᵥ x =
        Sum.elim (R_lk *ᵥ (x ∘ Sum.inl)) (Psi_lk *ᵥ (x ∘ Sum.inr)) := by
      ext (i | i) <;> simp [mmseJointBlockCov, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
    have hdot : star x ⬝ᵥ mmseJointBlockCov R_lk Psi_lk *ᵥ x =
        star (x ∘ Sum.inl) ⬝ᵥ (R_lk *ᵥ (x ∘ Sum.inl)) +
          star (x ∘ Sum.inr) ⬝ᵥ (Psi_lk *ᵥ (x ∘ Sum.inr)) := by
      rw [hmul]
      simp [dotProduct, Fintype.sum_sum_type]
    rw [hdot]
    exact add_nonneg (hR.dotProduct_mulVec_nonneg _) (hPsi.dotProduct_mulVec_nonneg _)

private lemma indepFun_split_properComplexGaussianMeasure {ι₁ ι₂ : Type*}
    [Fintype ι₁] [Fintype ι₂] [DecidableEq ι₁] [DecidableEq ι₂]
    {C : Matrix (ι₁ ⊕ ι₂) (ι₁ ⊕ ι₂) ℂ} (hC : C.PosSemidef)
    (hcross : C.submatrix Sum.inl Sum.inr = 0) :
    IndepFun (fun w : (ι₁ ⊕ ι₂) → ℂ ↦ w ∘ Sum.inl)
      (fun w : (ι₁ ⊕ ι₂) → ℂ ↦ w ∘ Sum.inr)
      (properComplexGaussianMeasure (0 : (ι₁ ⊕ ι₂) → ℂ) C) := by
  let f₁ : ι₁ ⊕ ι₁ → (ι₁ ⊕ ι₂) ⊕ (ι₁ ⊕ ι₂) := Sum.map Sum.inl Sum.inl
  let f₂ : ι₂ ⊕ ι₂ → (ι₁ ⊕ ι₂) ⊕ (ι₁ ⊕ ι₂) := Sum.map Sum.inr Sum.inr
  let A : Matrix (ι₁ ⊕ ι₁) ((ι₁ ⊕ ι₂) ⊕ (ι₁ ⊕ ι₂)) ℝ :=
    Matrix.of fun a b ↦ if f₁ a = b then 1 else 0
  let B : Matrix (ι₂ ⊕ ι₂) ((ι₁ ⊕ ι₂) ⊕ (ι₁ ⊕ ι₂)) ℝ :=
    Matrix.of fun a b ↦ if f₂ a = b then 1 else 0
  let S := complexGaussianRealCovariance C
  have hS : S.PosSemidef := (posSemidef_complexGaussianRealCovariance_iff C).mpr hC
  have hAB : A * S * Bᵀ = 0 := by
    ext a b
    have hmul : (A * S * Bᵀ) a b = S (f₁ a) (f₂ b) := by
      simp [Matrix.mul_apply, A, B]
    rw [hmul, Matrix.zero_apply]
    rcases a with i₁ | i₁ <;> rcases b with i₂ | i₂ <;>
      · have hc := congrFun (congrFun hcross i₁) i₂
        simp only [Matrix.submatrix_apply] at hc
        simp [S, f₁, f₂, hc]
  have hindR := (indepFun_matrix_multivariateGaussian_iff
    (0 : EuclideanSpace ℝ ((ι₁ ⊕ ι₂) ⊕ (ι₁ ⊕ ι₂))) hS A B).mpr hAB
  have hcomp := hindR.comp (complexToRealEuclidean ι₁).symm.continuous.measurable
    (complexToRealEuclidean ι₂).symm.continuous.measurable
  let e := complexToRealEuclidean (ι₁ ⊕ ι₂)
  have hmap_e : (properComplexGaussianMeasure (0 : (ι₁ ⊕ ι₂) → ℂ) C).map e =
      multivariateGaussian (complexToRealEuclidean (ι₁ ⊕ ι₂) 0) S :=
    map_complexToRealEuclidean_properComplexGaussianMeasure (0 : (ι₁ ⊕ ι₂) → ℂ) C
  have hzero_e : complexToRealEuclidean (ι₁ ⊕ ι₂) 0 = 0 := map_zero _
  rw [hzero_e] at hmap_e
  have hm1 : (fun w : (ι₁ ⊕ ι₂) → ℂ ↦ w ∘ Sum.inl) =
      ((fun x ↦ (complexToRealEuclidean ι₁).symm (A.toEuclideanLin x)) ∘ e) := by
    funext w; ext i
    simp [A, f₁, e, complexToRealEuclidean_symm_apply, Matrix.toEuclideanLin,
      Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
  have hm2 : (fun w : (ι₁ ⊕ ι₂) → ℂ ↦ w ∘ Sum.inr) =
      ((fun x ↦ (complexToRealEuclidean ι₂).symm (B.toEuclideanLin x)) ∘ e) := by
    funext w; ext j
    simp [B, f₂, e, complexToRealEuclidean_symm_apply, Matrix.toEuclideanLin,
      Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
  have hm12 : (fun w : (ι₁ ⊕ ι₂) → ℂ ↦ (w ∘ Sum.inl, w ∘ Sum.inr)) =
      (fun x ↦ ((complexToRealEuclidean ι₁).symm (A.toEuclideanLin x),
        (complexToRealEuclidean ι₂).symm (B.toEuclideanLin x))) ∘ e := by
    funext w; exact Prod.ext (congrFun hm1 w) (congrFun hm2 w)
  have hae1 : AEMeasurable (fun w : (ι₁ ⊕ ι₂) → ℂ ↦ w ∘ Sum.inl)
      (properComplexGaussianMeasure (0 : (ι₁ ⊕ ι₂) → ℂ) C) := by
    rw [hm1]
    exact AEMeasurable.comp_aemeasurable (by fun_prop) e.continuous.measurable.aemeasurable
  have hae2 : AEMeasurable (fun w : (ι₁ ⊕ ι₂) → ℂ ↦ w ∘ Sum.inr)
      (properComplexGaussianMeasure (0 : (ι₁ ⊕ ι₂) → ℂ) C) := by
    rw [hm2]
    exact AEMeasurable.comp_aemeasurable (by fun_prop) e.continuous.measurable.aemeasurable
  rw [indepFun_iff_map_prod_eq_prod_map_map hae1 hae2, hm1, hm2, hm12,
    ← Measure.map_map (by fun_prop) e.continuous.measurable,
    ← Measure.map_map (by fun_prop) e.continuous.measurable,
    ← Measure.map_map (by fun_prop) e.continuous.measurable, hmap_e]
  exact hcomp.map_prod_eq_prod_map_map (by fun_prop) (by fun_prop)

private lemma mmseBlock_est_err_cov {ιN : Type*} [Fintype ιN] [DecidableEq ιN]
    {tau_up varsigma_k p_p : ℝ} (hc : 0 ≤ tau_up * varsigma_k * p_p)
    {R_lk Psi_lk : Matrix ιN ιN ℂ} (hR : R_lk.PosSemidef) (hPsi : Psi_lk.PosSemidef)
    (hPhi : (((tau_up * varsigma_k * p_p : ℝ) : ℂ) • R_lk + Psi_lk).PosDef) :
    let Φ := ((tau_up * varsigma_k * p_p : ℝ) : ℂ) • R_lk + Psi_lk
    let L_y : Matrix ιN (ιN ⊕ ιN) ℂ :=
      Matrix.fromCols ((Real.sqrt (tau_up * varsigma_k * p_p) : ℂ) • 1) 1
    let L_h : Matrix ιN (ιN ⊕ ιN) ℂ := Matrix.fromCols 1 0
    let A := mmseGainMatrix tau_up varsigma_k p_p R_lk Φ
    let L_est := A * L_y
    let L_err := L_h - L_est
    let C := mmseJointBlockCov R_lk Psi_lk
    L_est * C * L_estᴴ = mmseEstimateCov tau_up varsigma_k p_p R_lk Φ ∧
    L_est * C * L_errᴴ = 0 ∧
    L_err * C * L_estᴴ = 0 ∧
    L_err * C * L_errᴴ = mmseErrorCov tau_up varsigma_k p_p R_lk Φ := by
  intro Φ L_y L_h A L_est L_err C
  have hunit : IsUnit Φ.det := (Matrix.isUnit_iff_isUnit_det _).mp hPhi.isUnit
  have hC : C.PosSemidef := fromBlocks_diag_posSemidef hR hPsi
  have hPy : L_y * C * L_yᴴ = Φ := by
    rw [Matrix.conjTranspose_fromCols_eq_fromRows_conjTranspose]
    simp only [L_y, C, mmseJointBlockCov, Matrix.fromCols_mul_fromBlocks,
      Matrix.fromCols_mul_fromRows, Matrix.conjTranspose_smul, Matrix.conjTranspose_one,
      Complex.star_def, Complex.conj_ofReal, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
      Matrix.mul_one, Matrix.mul_zero, add_zero, zero_add, smul_smul, ← Complex.ofReal_mul,
      Real.mul_self_sqrt hc, Φ]
  have hCh : L_h * C * L_hᴴ = R_lk := by
    rw [Matrix.conjTranspose_fromCols_eq_fromRows_conjTranspose]
    simp [L_h, C, mmseJointBlockCov, Matrix.fromCols_mul_fromBlocks, Matrix.fromCols_mul_fromRows]
  have hChy : L_h * C * L_yᴴ = (Real.sqrt (tau_up * varsigma_k * p_p) : ℂ) • R_lk := by
    rw [Matrix.conjTranspose_fromCols_eq_fromRows_conjTranspose]
    simp [L_h, C, mmseJointBlockCov, Matrix.fromCols_mul_fromBlocks, Matrix.fromCols_mul_fromRows]
  have hyCh : L_y * C * L_hᴴ = (Real.sqrt (tau_up * varsigma_k * p_p) : ℂ) • R_lk := by
    have h0 := congrArg Matrix.conjTranspose hChy
    simpa [Matrix.conjTranspose_mul, hC.isHermitian.eq, Matrix.mul_assoc, Complex.star_def,
      hR.isHermitian.eq] using h0
  have hEst : L_est * C * L_estᴴ = mmseEstimateCov tau_up varsigma_k p_p R_lk Φ := by
    dsimp only [L_est]; rw [Matrix.conjTranspose_mul]
    calc A * L_y * C * (L_yᴴ * Aᴴ) = A * (L_y * C * L_yᴴ) * Aᴴ := by simp only [Matrix.mul_assoc]
      _ = A * Φ * Aᴴ := by rw [hPy]
      _ = mmseEstimateCov tau_up varsigma_k p_p R_lk Φ :=
          mmseGainMatrix_mul_obsCov_mul_conjTranspose hc hR.isHermitian hPhi.isHermitian hunit
  have hErrEst : L_err * C * L_estᴴ = 0 := by
    dsimp only [L_err, L_est]
    rw [Matrix.conjTranspose_mul, Matrix.sub_mul, Matrix.sub_mul]
    have t1 : L_h * C * (L_yᴴ * Aᴴ) =
        ((Real.sqrt (tau_up * varsigma_k * p_p) : ℂ) • R_lk) * Aᴴ := by
      rw [← Matrix.mul_assoc, hChy]
    have t2 : A * L_y * C * (L_yᴴ * Aᴴ) = (A * Φ) * Aᴴ := by
      calc A * L_y * C * (L_yᴴ * Aᴴ) = A * (L_y * C * L_yᴴ) * Aᴴ := by simp only [Matrix.mul_assoc]
        _ = (A * Φ) * Aᴴ := by rw [hPy]
    rw [t1, t2, ← Matrix.sub_mul, mmseError_crossCov_eq_zero _ _ _ _ hunit, Matrix.zero_mul]
  have hEstErr : L_est * C * L_errᴴ = 0 := by
    have h0 := congrArg Matrix.conjTranspose hErrEst
    simpa [Matrix.conjTranspose_mul, hC.isHermitian.eq, Matrix.mul_assoc] using h0
  have hErr : L_err * C * L_errᴴ = mmseErrorCov tau_up varsigma_k p_p R_lk Φ := by
    dsimp only [L_err, L_est]
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, Matrix.sub_mul, Matrix.mul_sub,
      Matrix.sub_mul, Matrix.sub_mul, hCh]
    have t2 : L_h * C * (L_yᴴ * Aᴴ) =
        ((Real.sqrt (tau_up * varsigma_k * p_p) : ℂ) • R_lk) * Aᴴ := by
      rw [← Matrix.mul_assoc, hChy]
    have t3 : A * L_y * C * L_hᴴ = A * ((Real.sqrt (tau_up * varsigma_k * p_p) : ℂ) • R_lk) := by
      rw [Matrix.mul_assoc A, Matrix.mul_assoc A, hyCh]
    have t4 : A * L_y * C * (L_yᴴ * Aᴴ) = A * Φ * Aᴴ := by
      calc A * L_y * C * (L_yᴴ * Aᴴ) = A * (L_y * C * L_yᴴ) * Aᴴ := by simp only [Matrix.mul_assoc]
        _ = A * Φ * Aᴴ := by rw [hPy]
    rw [t2, t3, t4, sub_sub_sub_comm]
    rw [← mmseError_cov_eq_mmseErrorCov hc hR.isHermitian hPhi.isHermitian hunit]
    dsimp only [A, Φ]
    simp only [Matrix.smul_mul, Matrix.mul_smul]
    abel
  exact ⟨hEst, hEstErr, hErrEst, hErr⟩

private lemma mmseBlock_y_eq_mulVec {ιN : Type*} [Fintype ιN] [DecidableEq ιN]
    (s : ℂ) (z : (ιN ⊕ ιN) → ℂ) :
    (Matrix.fromCols (s • (1 : Matrix ιN ιN ℂ)) (1 : Matrix ιN ιN ℂ)) *ᵥ z =
      s • (z ∘ Sum.inl) + (z ∘ Sum.inr) := by
  ext n
  simp [Matrix.fromCols_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]

/-- **Proper complex Gaussian law of the MMSE estimation error (`Final_CameraReady.tex:1120`)**:
for independent $\mathbf{h}_{\ell k} \sim \mathcal{CN}(\mathbf{0}, \mathbf{R}_{\ell k})$ and
$\mathbf{w}_{\ell k} \sim \mathcal{CN}(\mathbf{0}, \boldsymbol{\Psi}_{\ell k})$ with
$\mathbf{y}_{\ell k} = \sqrt{\tau_{u,p}\varsigma_k p_p}\mathbf{h}_{\ell k} +
\mathbf{w}_{\ell k}$ and $\boldsymbol{\Phi}_{\ell k} = \tau_{u,p}\varsigma_k p_p
\mathbf{R}_{\ell k} + \boldsymbol{\Psi}_{\ell k} \succ \mathbf{0}$, $\tilde{\mathbf{h}}_{\ell k}
\sim \mathcal{CN}(\mathbf{0}, \mathbf{C}_{\ell k})$. -/
theorem map_mmseError_properComplexGaussianMeasure {ιN : Type*}
    [Fintype ιN] [DecidableEq ιN]
    {tau_up varsigma_k p_p : ℝ} (hc : 0 ≤ tau_up * varsigma_k * p_p)
    {R_lk Psi_lk : Matrix ιN ιN ℂ} (hR : R_lk.PosSemidef) (hPsi : Psi_lk.PosSemidef)
    (hPhi : (((tau_up * varsigma_k * p_p : ℝ) : ℂ) • R_lk + Psi_lk).PosDef) :
    let Φ := ((tau_up * varsigma_k * p_p : ℝ) : ℂ) • R_lk + Psi_lk
    (properComplexGaussianMeasure (0 : (ιN ⊕ ιN) → ℂ) (mmseJointBlockCov R_lk Psi_lk)).map
        (fun z ↦ mmseError tau_up varsigma_k p_p R_lk Φ (z ∘ Sum.inl)
          ((Real.sqrt (tau_up * varsigma_k * p_p) : ℂ) • (z ∘ Sum.inl) + (z ∘ Sum.inr))) =
      properComplexGaussianMeasure (0 : ιN → ℂ) (mmseErrorCov tau_up varsigma_k p_p R_lk Φ) := by
  intro Φ
  let L_y : Matrix ιN (ιN ⊕ ιN) ℂ :=
    Matrix.fromCols ((Real.sqrt (tau_up * varsigma_k * p_p) : ℂ) • 1) 1
  let L_h : Matrix ιN (ιN ⊕ ιN) ℂ := Matrix.fromCols 1 0
  let L_err := L_h - mmseGainMatrix tau_up varsigma_k p_p R_lk Φ * L_y
  have hfun : (fun z : (ιN ⊕ ιN) → ℂ ↦ mmseError tau_up varsigma_k p_p R_lk Φ (z ∘ Sum.inl)
      ((Real.sqrt (tau_up * varsigma_k * p_p) : ℂ) • (z ∘ Sum.inl) + (z ∘ Sum.inr))) =
      fun z ↦ L_err *ᵥ z + 0 := by
    ext z n
    dsimp only [L_err]
    rw [add_zero, Matrix.sub_mulVec, ← Matrix.mulVec_mulVec, mmseBlock_y_eq_mulVec]
    simp [L_h, Matrix.fromCols_mulVec, mmseError, mmseChannelEstimate_eq_mmseGainMatrix_mulVec]
  obtain ⟨_, _, _, hErr⟩ := mmseBlock_est_err_cov hc hR hPsi hPhi
  rw [hfun, map_affine_properComplexGaussianMeasure 0 (fromBlocks_diag_posSemidef hR hPsi)
    L_err 0, Matrix.mulVec_zero, add_zero, hErr]

private noncomputable def mmseJointMatrix {ιN : Type*} [Fintype ιN] [DecidableEq ιN]
    (tau_up varsigma_k p_p : ℝ) (R_lk Phi : Matrix ιN ιN ℂ) :
    Matrix (ιN ⊕ ιN) (ιN ⊕ ιN) ℂ :=
  let L_y : Matrix ιN (ιN ⊕ ιN) ℂ :=
    Matrix.fromCols ((Real.sqrt (tau_up * varsigma_k * p_p) : ℂ) • 1) 1
  let L_h : Matrix ιN (ιN ⊕ ιN) ℂ := Matrix.fromCols 1 0
  let L_est := mmseGainMatrix tau_up varsigma_k p_p R_lk Phi * L_y
  let L_err := L_h - L_est
  Matrix.fromRows L_est L_err

private noncomputable def mmseJointTargetCov {ιN : Type*} [Fintype ιN] [DecidableEq ιN]
    (tau_up varsigma_k p_p : ℝ) (R_lk Phi : Matrix ιN ιN ℂ) :
    Matrix (ιN ⊕ ιN) (ιN ⊕ ιN) ℂ :=
  Matrix.fromBlocks (mmseEstimateCov tau_up varsigma_k p_p R_lk Phi) 0 0
    (mmseErrorCov tau_up varsigma_k p_p R_lk Phi)

private lemma mmseJointMatrix_mulVec_inl {ιN : Type*} [Fintype ιN] [DecidableEq ιN]
    (tau_up varsigma_k p_p : ℝ) (R_lk Phi : Matrix ιN ιN ℂ) (z : (ιN ⊕ ιN) → ℂ) :
    (mmseJointMatrix tau_up varsigma_k p_p R_lk Phi *ᵥ z) ∘ Sum.inl =
      mmseChannelEstimate tau_up varsigma_k p_p R_lk Phi
        ((Real.sqrt (tau_up * varsigma_k * p_p) : ℂ) • (z ∘ Sum.inl) + (z ∘ Sum.inr)) := by
  rw [mmseChannelEstimate_eq_mmseGainMatrix_mulVec]
  ext n
  have hL : ((mmseJointMatrix tau_up varsigma_k p_p R_lk Phi *ᵥ z) ∘ Sum.inl) n =
      ((mmseGainMatrix tau_up varsigma_k p_p R_lk Phi *
        Matrix.fromCols ((Real.sqrt (tau_up * varsigma_k * p_p) : ℂ) • (1 : Matrix ιN ιN ℂ)) 1) *ᵥ
          z) n := rfl
  rw [hL, ← Matrix.mulVec_mulVec, mmseBlock_y_eq_mulVec]

private lemma mmseJointMatrix_mulVec_inr {ιN : Type*} [Fintype ιN] [DecidableEq ιN]
    (tau_up varsigma_k p_p : ℝ) (R_lk Phi : Matrix ιN ιN ℂ) (z : (ιN ⊕ ιN) → ℂ) :
    (mmseJointMatrix tau_up varsigma_k p_p R_lk Phi *ᵥ z) ∘ Sum.inr =
      mmseError tau_up varsigma_k p_p R_lk Phi (z ∘ Sum.inl)
        ((Real.sqrt (tau_up * varsigma_k * p_p) : ℂ) • (z ∘ Sum.inl) + (z ∘ Sum.inr)) := by
  rw [mmseError, mmseChannelEstimate_eq_mmseGainMatrix_mulVec]
  ext n
  have hR : ((mmseJointMatrix tau_up varsigma_k p_p R_lk Phi *ᵥ z) ∘ Sum.inr) n =
      ((Matrix.fromCols (1 : Matrix ιN ιN ℂ) 0 -
        mmseGainMatrix tau_up varsigma_k p_p R_lk Phi *
          Matrix.fromCols ((Real.sqrt (tau_up * varsigma_k * p_p) : ℂ) •
            (1 : Matrix ιN ιN ℂ)) 1) *ᵥ z) n := rfl
  rw [hR, Matrix.sub_mulVec, Pi.sub_apply, ← Matrix.mulVec_mulVec, mmseBlock_y_eq_mulVec]
  simp [Matrix.fromCols_mulVec]

private lemma mmseJointTargetCov_posSemidef_and_map {ιN : Type*} [Fintype ιN] [DecidableEq ιN]
    {tau_up varsigma_k p_p : ℝ} (hc : 0 ≤ tau_up * varsigma_k * p_p)
    {R_lk Psi_lk : Matrix ιN ιN ℂ} (hR : R_lk.PosSemidef) (hPsi : Psi_lk.PosSemidef)
    (hPhi : (((tau_up * varsigma_k * p_p : ℝ) : ℂ) • R_lk + Psi_lk).PosDef) :
    let Φ := ((tau_up * varsigma_k * p_p : ℝ) : ℂ) • R_lk + Psi_lk
    let M := mmseJointMatrix tau_up varsigma_k p_p R_lk Φ
    let Sig := mmseJointTargetCov tau_up varsigma_k p_p R_lk Φ
    Sig.PosSemidef ∧
    (properComplexGaussianMeasure (0 : (ιN ⊕ ιN) → ℂ)
      (mmseJointBlockCov R_lk Psi_lk)).map (fun z ↦ M *ᵥ z) =
      properComplexGaussianMeasure (0 : (ιN ⊕ ιN) → ℂ) Sig := by
  intro Φ M Sig
  have hC := fromBlocks_diag_posSemidef hR hPsi
  obtain ⟨h11, h12, h21, h22⟩ := mmseBlock_est_err_cov hc hR hPsi hPhi
  have hcov : M * mmseJointBlockCov R_lk Psi_lk * Mᴴ = Sig := by
    dsimp only [M, Sig, mmseJointMatrix, mmseJointTargetCov]
    rw [Matrix.conjTranspose_fromRows_eq_fromCols_conjTranspose, Matrix.fromRows_mul,
      Matrix.fromRows_mul_fromCols]
    exact congr (congr (congr (congrArg Matrix.fromBlocks h11) h12) h21) h22
  have hSig : Sig.PosSemidef := hcov ▸ hC.mul_mul_conjTranspose_same M
  have hmap : (properComplexGaussianMeasure (0 : (ιN ⊕ ιN) → ℂ)
      (mmseJointBlockCov R_lk Psi_lk)).map (fun z ↦ M *ᵥ z) =
      properComplexGaussianMeasure (0 : (ιN ⊕ ιN) → ℂ) Sig := by
    simpa [Matrix.mulVec_zero, add_zero, hcov] using
      map_affine_properComplexGaussianMeasure (0 : (ιN ⊕ ιN) → ℂ) hC M 0
  exact ⟨hSig, hmap⟩

/-- **Joint Gaussianity and zero cross-covariance $\mathbb{E}[\tilde{\mathbf{h}}_{\ell k}
\hat{\mathbf{h}}_{\ell k}^H] = \mathbf{0}$ (`Final_CameraReady.tex:1120`)**. -/
theorem integral_mmseError_mul_conj_mmseEstimate_eq_zero {ιN : Type*}
    [Fintype ιN] [DecidableEq ιN]
    {tau_up varsigma_k p_p : ℝ} (hc : 0 ≤ tau_up * varsigma_k * p_p)
    {R_lk Psi_lk : Matrix ιN ιN ℂ} (hR : R_lk.PosSemidef) (hPsi : Psi_lk.PosSemidef)
    (hPhi : (((tau_up * varsigma_k * p_p : ℝ) : ℂ) • R_lk + Psi_lk).PosDef) (i j : ιN) :
    let Φ := ((tau_up * varsigma_k * p_p : ℝ) : ℂ) • R_lk + Psi_lk
    let y : ((ιN ⊕ ιN) → ℂ) → ιN → ℂ := fun z ↦
      (Real.sqrt (tau_up * varsigma_k * p_p) : ℂ) • (z ∘ Sum.inl) + (z ∘ Sum.inr)
    ∫ z, mmseError tau_up varsigma_k p_p R_lk Φ (z ∘ Sum.inl) (y z) i *
        star (mmseChannelEstimate tau_up varsigma_k p_p R_lk Φ (y z) j)
      ∂(properComplexGaussianMeasure (0 : (ιN ⊕ ιN) → ℂ)
        (mmseJointBlockCov R_lk Psi_lk)) = 0 := by
  intro Φ y
  obtain ⟨hSig, hmap⟩ := mmseJointTargetCov_posSemidef_and_map hc hR hPsi hPhi
  have hpair : ∀ z, (mmseJointMatrix tau_up varsigma_k p_p R_lk Φ *ᵥ z) (Sum.inr i) *
      star ((mmseJointMatrix tau_up varsigma_k p_p R_lk Φ *ᵥ z) (Sum.inl j)) =
      mmseError tau_up varsigma_k p_p R_lk Φ (z ∘ Sum.inl) (y z) i *
        star (mmseChannelEstimate tau_up varsigma_k p_p R_lk Φ (y z) j) := fun z ↦ by
    rw [← congrFun (mmseJointMatrix_mulVec_inl tau_up varsigma_k p_p R_lk Φ z) j,
      ← congrFun (mmseJointMatrix_mulVec_inr tau_up varsigma_k p_p R_lk Φ z) i]
    rfl
  simp_rw [← hpair]
  have hint := integral_mul_conj_sub_properComplexGaussianMeasure (0 : (ιN ⊕ ιN) → ℂ) hSig
    (Sum.inr i) (Sum.inl j)
  rw [← hmap, integral_map (by fun_prop) (by fun_prop)] at hint
  simpa [mmseJointTargetCov, Φ] using hint

/-- **Independence of MMSE channel estimate and estimation error (`Final_CameraReady.tex:1120`)**:
$\hat{\mathbf{h}}_{\ell k}$ and $\tilde{\mathbf{h}}_{\ell k} = \mathbf{h}_{\ell k} -
\hat{\mathbf{h}}_{\ell k}$ are probabilistically independent (`IndepFun`). -/
theorem indepFun_mmseChannelEstimate_mmseError {ιN : Type*}
    [Fintype ιN] [DecidableEq ιN]
    {tau_up varsigma_k p_p : ℝ} (hc : 0 ≤ tau_up * varsigma_k * p_p)
    {R_lk Psi_lk : Matrix ιN ιN ℂ} (hR : R_lk.PosSemidef) (hPsi : Psi_lk.PosSemidef)
    (hPhi : (((tau_up * varsigma_k * p_p : ℝ) : ℂ) • R_lk + Psi_lk).PosDef) :
    let Φ := ((tau_up * varsigma_k * p_p : ℝ) : ℂ) • R_lk + Psi_lk
    let y : ((ιN ⊕ ιN) → ℂ) → ιN → ℂ := fun z ↦
      (Real.sqrt (tau_up * varsigma_k * p_p) : ℂ) • (z ∘ Sum.inl) + (z ∘ Sum.inr)
    IndepFun
      (fun z ↦ mmseChannelEstimate tau_up varsigma_k p_p R_lk Φ (y z))
      (fun z ↦ mmseError tau_up varsigma_k p_p R_lk Φ (z ∘ Sum.inl) (y z))
      (properComplexGaussianMeasure (0 : (ιN ⊕ ιN) → ℂ)
        (mmseJointBlockCov R_lk Psi_lk)) := by
  intro Φ y
  obtain ⟨hSig, hmap⟩ := mmseJointTargetCov_posSemidef_and_map hc hR hPsi hPhi
  have hind := indepFun_split_properComplexGaussianMeasure hSig
    (by ext i j; simp [mmseJointTargetCov])
  have hm1 : (fun z : (ιN ⊕ ιN) → ℂ ↦
      mmseChannelEstimate tau_up varsigma_k p_p R_lk Φ (y z)) =
      (fun w : (ιN ⊕ ιN) → ℂ ↦ w ∘ Sum.inl) ∘
        (fun z ↦ mmseJointMatrix tau_up varsigma_k p_p R_lk Φ *ᵥ z) :=
    funext fun z ↦ (mmseJointMatrix_mulVec_inl tau_up varsigma_k p_p R_lk Φ z).symm
  have hm2 : (fun z : (ιN ⊕ ιN) → ℂ ↦
      mmseError tau_up varsigma_k p_p R_lk Φ (z ∘ Sum.inl) (y z)) =
      (fun w : (ιN ⊕ ιN) → ℂ ↦ w ∘ Sum.inr) ∘
        (fun z ↦ mmseJointMatrix tau_up varsigma_k p_p R_lk Φ *ᵥ z) :=
    funext fun z ↦ (mmseJointMatrix_mulVec_inr tau_up varsigma_k p_p R_lk Φ z).symm
  have hm12 : (fun z : (ιN ⊕ ιN) → ℂ ↦
      (mmseChannelEstimate tau_up varsigma_k p_p R_lk Φ (y z),
        mmseError tau_up varsigma_k p_p R_lk Φ (z ∘ Sum.inl) (y z))) =
      (fun w : (ιN ⊕ ιN) → ℂ ↦ (w ∘ Sum.inl, w ∘ Sum.inr)) ∘
        (fun z ↦ mmseJointMatrix tau_up varsigma_k p_p R_lk Φ *ᵥ z) := by
    funext z; exact Prod.ext (congrFun hm1 z) (congrFun hm2 z)
  have hmeas_inl : Measurable (fun w : (ιN ⊕ ιN) → ℂ ↦ w ∘ Sum.inl) :=
    (continuous_pi fun i ↦ continuous_apply (Sum.inl i)).measurable
  have hmeas_inr : Measurable (fun w : (ιN ⊕ ιN) → ℂ ↦ w ∘ Sum.inr) :=
    (continuous_pi fun i ↦ continuous_apply (Sum.inr i)).measurable
  have hmeas_M : Measurable
      (fun z : (ιN ⊕ ιN) → ℂ ↦ mmseJointMatrix tau_up varsigma_k p_p R_lk Φ *ᵥ z) := by
    fun_prop
  have hae1 : AEMeasurable (fun z : (ιN ⊕ ιN) → ℂ ↦
      mmseChannelEstimate tau_up varsigma_k p_p R_lk Φ (y z))
      (properComplexGaussianMeasure (0 : (ιN ⊕ ιN) → ℂ) (mmseJointBlockCov R_lk Psi_lk)) := by
    rw [hm1]; exact (hmeas_inl.comp hmeas_M).aemeasurable
  have hae2 : AEMeasurable (fun z : (ιN ⊕ ιN) → ℂ ↦
      mmseError tau_up varsigma_k p_p R_lk Φ (z ∘ Sum.inl) (y z))
      (properComplexGaussianMeasure (0 : (ιN ⊕ ιN) → ℂ) (mmseJointBlockCov R_lk Psi_lk)) := by
    rw [hm2]; exact (hmeas_inr.comp hmeas_M).aemeasurable
  rw [indepFun_iff_map_prod_eq_prod_map_map hae1 hae2, hm1, hm2, hm12,
    ← Measure.map_map (hmeas_inl.prodMk hmeas_inr) hmeas_M,
    ← Measure.map_map hmeas_inl hmeas_M,
    ← Measure.map_map hmeas_inr hmeas_M, hmap]
  exact hind.map_prod_eq_prod_map_map hmeas_inl.aemeasurable hmeas_inr.aemeasurable

/-- `HasLaw` form of `indepFun_mmseChannelEstimate_mmseError` on any probability space carrying
$(\mathbf{h}_{\ell k}, \mathbf{w}_{\ell k})$ with law $\mathcal{CN}(\mathbf{0},
\mathrm{diag}(\mathbf{R}_{\ell k}, \boldsymbol{\Psi}_{\ell k}))$. -/
theorem indepFun_mmseChannelEstimate_mmseError_of_hasLaw {Ω ιN : Type*}
    [MeasurableSpace Ω] [Fintype ιN] [DecidableEq ιN]
    {P : Measure Ω} {Z : Ω → (ιN ⊕ ιN) → ℂ}
    {tau_up varsigma_k p_p : ℝ} (hc : 0 ≤ tau_up * varsigma_k * p_p)
    {R_lk Psi_lk : Matrix ιN ιN ℂ} (hR : R_lk.PosSemidef) (hPsi : Psi_lk.PosSemidef)
    (hPhi : (((tau_up * varsigma_k * p_p : ℝ) : ℂ) • R_lk + Psi_lk).PosDef)
    (hZ : HasLaw Z (properComplexGaussianMeasure (0 : (ιN ⊕ ιN) → ℂ)
      (mmseJointBlockCov R_lk Psi_lk)) P) :
    let Φ := ((tau_up * varsigma_k * p_p : ℝ) : ℂ) • R_lk + Psi_lk
    let y : ((ιN ⊕ ιN) → ℂ) → ιN → ℂ := fun z ↦
      (Real.sqrt (tau_up * varsigma_k * p_p) : ℂ) • (z ∘ Sum.inl) + (z ∘ Sum.inr)
    IndepFun
      (fun ω ↦ mmseChannelEstimate tau_up varsigma_k p_p R_lk Φ (y (Z ω)))
      (fun ω ↦ mmseError tau_up varsigma_k p_p R_lk Φ (Z ω ∘ Sum.inl) (y (Z ω))) P := by
  intro Φ y
  have := hZ.isProbabilityMeasure
  have hind := indepFun_mmseChannelEstimate_mmseError hc hR hPsi hPhi
  let f1 : ((ιN ⊕ ιN) → ℂ) → ιN → ℂ := fun z ↦
    mmseChannelEstimate tau_up varsigma_k p_p R_lk Φ (y z)
  let f2 : ((ιN ⊕ ιN) → ℂ) → ιN → ℂ := fun z ↦
    mmseError tau_up varsigma_k p_p R_lk Φ (z ∘ Sum.inl) (y z)
  have hf1 : f1 = (fun w : (ιN ⊕ ιN) → ℂ ↦ w ∘ Sum.inl) ∘
      (fun z ↦ mmseJointMatrix tau_up varsigma_k p_p R_lk Φ *ᵥ z) :=
    funext fun z ↦ (mmseJointMatrix_mulVec_inl tau_up varsigma_k p_p R_lk Φ z).symm
  have hf2 : f2 = (fun w : (ιN ⊕ ιN) → ℂ ↦ w ∘ Sum.inr) ∘
      (fun z ↦ mmseJointMatrix tau_up varsigma_k p_p R_lk Φ *ᵥ z) :=
    funext fun z ↦ (mmseJointMatrix_mulVec_inr tau_up varsigma_k p_p R_lk Φ z).symm
  have hf1_meas : Measurable f1 := by rw [hf1]; fun_prop
  have hf2_meas : Measurable f2 := by rw [hf2]; fun_prop
  change IndepFun (f1 ∘ Z) (f2 ∘ Z) P
  rw [indepFun_iff_map_prod_eq_prod_map_map (hf1_meas.comp_aemeasurable hZ.aemeasurable)
    (hf2_meas.comp_aemeasurable hZ.aemeasurable)]
  change Measure.map ((fun z ↦ (f1 z, f2 z)) ∘ Z) P =
    (Measure.map (f1 ∘ Z) P).prod (Measure.map (f2 ∘ Z) P)
  rw [← AEMeasurable.map_map_of_aemeasurable (hf1_meas.prodMk hf2_meas).aemeasurable
      hZ.aemeasurable,
    ← AEMeasurable.map_map_of_aemeasurable hf1_meas.aemeasurable hZ.aemeasurable,
    ← AEMeasurable.map_map_of_aemeasurable hf2_meas.aemeasurable hZ.aemeasurable, hZ.map_eq]
  exact hind.map_prod_eq_prod_map_map hf1_meas.aemeasurable hf2_meas.aemeasurable

/-! ## Section III.A: Uncorrelated Fading, Rank Deficiency, and Definition 8 -/

/-- Scalar observation variance $\phi_{\ell k} = \sum_{i \in \mathcal{P}_k}
\tau_{u,p}\varsigma_i p_p \beta_{\ell i} + \sigma_n^2$ under uncorrelated fading. -/
def uncorrelatedMMSEPhiScalar {ιK ιTau : Type*} [Fintype ιK] [DecidableEq ιTau]
    (tau_up p_p sigma_n_sq : ℝ) (varsigma : ιK → ℝ)
    (pilotIndex : ιK → ιTau) (beta_l : ιK → ℝ) (k : ιK) : ℝ :=
  (∑ i ∈ coPilotSet pilotIndex k, tau_up * varsigma i * p_p * beta_l i) + sigma_n_sq

/-- Per-antenna MMSE estimate variance $\gamma_{\ell k} =
\frac{\tau_{u,p}\varsigma_k p_p \beta_{\ell k}^2}{\phi_{\ell k}}$ under uncorrelated fading. -/
noncomputable def uncorrelatedMMSEGamma {ιK ιTau : Type*} [Fintype ιK] [DecidableEq ιTau]
    (tau_up p_p sigma_n_sq : ℝ) (varsigma : ιK → ℝ)
    (pilotIndex : ιK → ιTau) (beta_l : ιK → ℝ) (k : ιK) : ℝ :=
  (tau_up * varsigma k * p_p * (beta_l k) ^ 2) /
    uncorrelatedMMSEPhiScalar tau_up p_p sigma_n_sq varsigma pilotIndex beta_l k

/-- MMSE channel estimate $\hat{\mathbf{h}}_{\ell k} = \frac{\sqrt{\tau_{u,p}\varsigma_k p_p}
\beta_{\ell k}}{\phi_{\ell k}}\mathbf{y}_{\ell k}$ under uncorrelated fading. -/
noncomputable def uncorrelatedMMSEEstimate {ιN : Type*}
    (tau_up varsigma_k p_p beta_lk phi_lk : ℝ) (y_lk : ιN → ℂ) : ιN → ℂ :=
  (((Real.sqrt (tau_up * varsigma_k * p_p) * beta_lk) / phi_lk : ℝ) : ℂ) • y_lk

/-- Under uncorrelated fading $\mathbf{R}_{\ell i} = \beta_{\ell i}\mathbf{I}_N$,
`mmseObservationCov` reduces to $\phi_{\ell k}\mathbf{I}_N$. -/
theorem mmseObservationCov_uncorrelated_eq {ιK ιN ιTau : Type*}
    [Fintype ιK] [DecidableEq ιN] [DecidableEq ιTau]
    (tau_up p_p sigma_n_sq : ℝ) (varsigma : ιK → ℝ)
    (pilotIndex : ιK → ιTau) (beta_l : ιK → ℝ) (R_l : ιK → Matrix ιN ιN ℂ)
    (hR : ∀ i, R_l i = ((beta_l i : ℝ) : ℂ) • (1 : Matrix ιN ιN ℂ)) (k : ιK) :
    mmseObservationCov tau_up p_p sigma_n_sq varsigma pilotIndex R_l k =
      ((uncorrelatedMMSEPhiScalar tau_up p_p sigma_n_sq varsigma pilotIndex beta_l k : ℝ) : ℂ) •
        (1 : Matrix ιN ιN ℂ) := by
  unfold mmseObservationCov uncorrelatedMMSEPhiScalar
  simp_rw [hR, smul_smul, ← Finset.sum_smul, ← add_smul]
  congr 1; push_cast; simp [mul_assoc]

/-- Under $\mathbf{R}_{\ell k} = \beta_{\ell k}\mathbf{I}_N$ and $\boldsymbol{\Phi}_{\ell k}^{-1}
= \phi_{\ell k}^{-1}\mathbf{I}_N$, `mmseChannelEstimate` equals `uncorrelatedMMSEEstimate`. -/
theorem mmseChannelEstimate_uncorrelated_eq {ιN : Type*} [Fintype ιN] [DecidableEq ιN]
    (tau_up varsigma_k p_p beta_lk phi_lk : ℝ) (Phi_lk : Matrix ιN ιN ℂ)
    (hPhi : Phi_lk⁻¹ = ((phi_lk⁻¹ : ℝ) : ℂ) • (1 : Matrix ιN ιN ℂ)) (y_lk : ιN → ℂ) :
    mmseChannelEstimate tau_up varsigma_k p_p
      (((beta_lk : ℝ) : ℂ) • (1 : Matrix ιN ιN ℂ)) Phi_lk y_lk =
      uncorrelatedMMSEEstimate tau_up varsigma_k p_p beta_lk phi_lk y_lk := by
  unfold mmseChannelEstimate uncorrelatedMMSEEstimate
  rw [hPhi, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul, Matrix.smul_mulVec,
    Matrix.one_mulVec, smul_smul]
  congr 1; push_cast; ring

/-- **Uncorrelated MMSE variance link**: under $\mathbf{R}_{\ell k} = \beta_{\ell k}\mathbf{I}_N$
and $\boldsymbol{\Phi}_{\ell k}^{-1} = \phi_{\ell k}^{-1}\mathbf{I}_N$, `mmseEstimateCov`
equals $\gamma_{\ell k}\mathbf{I}_N$ (`uncorrelatedMMSEGamma`). -/
theorem mmseEstimateCov_uncorrelated_eq {ιK ιN ιTau : Type*}
    [Fintype ιK] [Fintype ιN] [DecidableEq ιN] [DecidableEq ιTau]
    (tau_up p_p sigma_n_sq : ℝ) (varsigma : ιK → ℝ)
    (pilotIndex : ιK → ιTau) (beta_l : ιK → ℝ) (k : ιK) (Phi_lk : Matrix ιN ιN ℂ)
    (hPhi : Phi_lk⁻¹ =
      (((uncorrelatedMMSEPhiScalar tau_up p_p sigma_n_sq varsigma pilotIndex beta_l k)⁻¹ : ℝ) : ℂ) •
        (1 : Matrix ιN ιN ℂ)) :
    mmseEstimateCov tau_up (varsigma k) p_p
      (((beta_l k : ℝ) : ℂ) • (1 : Matrix ιN ιN ℂ)) Phi_lk =
      ((uncorrelatedMMSEGamma tau_up p_p sigma_n_sq varsigma pilotIndex beta_l k : ℝ) : ℂ) •
        (1 : Matrix ιN ιN ℂ) := by
  unfold mmseEstimateCov uncorrelatedMMSEGamma
  rw [hPhi, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one,
    smul_smul, smul_smul, smul_smul]
  congr 1; push_cast; ring

/-- **Uncorrelated MMSE variance link with `mmseObservationCov`**: when $\mathbf{R}_{\ell i} =
\beta_{\ell i}\mathbf{I}_N$ and $\phi_{\ell k} \neq 0$, `mmseEstimateCov` using
`mmseObservationCov` equals $\gamma_{\ell k}\mathbf{I}_N$. -/
theorem mmseEstimateCov_mmseObservationCov_uncorrelated_eq {ιK ιN ιTau : Type*}
    [Fintype ιK] [Fintype ιN] [DecidableEq ιN] [DecidableEq ιTau]
    {tau_up p_p sigma_n_sq : ℝ} {varsigma : ιK → ℝ}
    (pilotIndex : ιK → ιTau) {beta_l : ιK → ℝ} {R_l : ιK → Matrix ιN ιN ℂ}
    (hR : ∀ i, R_l i = ((beta_l i : ℝ) : ℂ) • (1 : Matrix ιN ιN ℂ)) (k : ιK)
    (hphi : uncorrelatedMMSEPhiScalar tau_up p_p sigma_n_sq varsigma pilotIndex beta_l k ≠ 0) :
    mmseEstimateCov tau_up (varsigma k) p_p (R_l k)
        (mmseObservationCov tau_up p_p sigma_n_sq varsigma pilotIndex R_l k) =
      ((uncorrelatedMMSEGamma tau_up p_p sigma_n_sq varsigma pilotIndex beta_l k : ℝ) : ℂ) •
        (1 : Matrix ιN ιN ℂ) := by
  rw [mmseObservationCov_uncorrelated_eq tau_up p_p sigma_n_sq varsigma pilotIndex beta_l R_l hR k,
    hR k]
  refine mmseEstimateCov_uncorrelated_eq tau_up p_p sigma_n_sq varsigma pilotIndex beta_l k _ ?_
  refine Matrix.inv_eq_right_inv ?_
  rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul, ← Complex.ofReal_mul,
    mul_inv_cancel₀ hphi, Complex.ofReal_one, one_smul]

/-- **Uncorrelated MMSE error covariance**: under $\mathbf{R}_{\ell k} = \beta_{\ell k}
\mathbf{I}_N$ and $\boldsymbol{\Phi}_{\ell k}^{-1} = \phi_{\ell k}^{-1}\mathbf{I}_N$,
`mmseErrorCov` equals $(\beta_{\ell k} - \gamma_{\ell k})\mathbf{I}_N$. -/
theorem mmseErrorCov_uncorrelated_eq {ιK ιN ιTau : Type*}
    [Fintype ιK] [Fintype ιN] [DecidableEq ιN] [DecidableEq ιTau]
    (tau_up p_p sigma_n_sq : ℝ) (varsigma : ιK → ℝ)
    (pilotIndex : ιK → ιTau) (beta_l : ιK → ℝ) (k : ιK) (Phi_lk : Matrix ιN ιN ℂ)
    (hPhi : Phi_lk⁻¹ =
      (((uncorrelatedMMSEPhiScalar tau_up p_p sigma_n_sq varsigma pilotIndex beta_l k)⁻¹ : ℝ) : ℂ) •
        (1 : Matrix ιN ιN ℂ)) :
    mmseErrorCov tau_up (varsigma k) p_p
      (((beta_l k : ℝ) : ℂ) • (1 : Matrix ιN ιN ℂ)) Phi_lk =
      ((beta_l k - uncorrelatedMMSEGamma tau_up p_p sigma_n_sq varsigma pilotIndex beta_l k : ℝ) :
        ℂ) • (1 : Matrix ιN ιN ℂ) := by
  unfold mmseErrorCov
  rw [mmseEstimateCov_uncorrelated_eq tau_up p_p sigma_n_sq varsigma pilotIndex beta_l k Phi_lk
    hPhi, ← sub_smul, Complex.ofReal_sub]

/-- **Pilot-contamination linear dependence (`Final_CameraReady.tex:1123`)**: when $\tau_{u,p} < K$
under uncorrelated fading, there exists a nonzero linear combination of $\{\hat{\mathbf{h}}_{\ell
k} : k \in \mathcal{K}\}$ equal to zero. -/
theorem exists_nonzero_linearCombination_uncorrelatedMMSEEstimate_eq_zero {ιK ιN ιTau : Type*}
    [Fintype ιK] [Fintype ιTau] [DecidableEq ιTau]
    (tau_up p_p sigma_n_sq : ℝ) (varsigma : ιK → ℝ)
    (pilotIndex : ιK → ιTau) (psi : ιTau → ιTau → ℂ) (Y_l : Matrix ιN ιTau ℂ)
    (beta_l : ιK → ℝ) (hcard : Fintype.card ιTau < Fintype.card ιK) :
    ∃ c : ιK → ℂ, c ≠ 0 ∧ ∑ k : ιK, c k •
      uncorrelatedMMSEEstimate tau_up (varsigma k) p_p (beta_l k)
        (uncorrelatedMMSEPhiScalar tau_up p_p sigma_n_sq varsigma pilotIndex beta_l k)
        (ulProjectedPilotSignal tau_up Y_l (psi (pilotIndex k))) = 0 := by
  classical
  obtain ⟨k, t, hne, ht⟩ := exists_pilot_reuse_of_card_lt pilotIndex hcard
  let y := ulProjectedPilotSignal tau_up Y_l (psi (pilotIndex k))
  let α : ιK → ℂ := fun i ↦
    (((Real.sqrt (tau_up * varsigma i * p_p) * beta_l i) /
      uncorrelatedMMSEPhiScalar tau_up p_p sigma_n_sq varsigma pilotIndex beta_l i : ℝ) : ℂ)
  have hy : ulProjectedPilotSignal tau_up Y_l (psi (pilotIndex t)) = y :=
    ulProjectedPilotSignal_eq_of_mem_coPilotSet ht tau_up Y_l psi
  by_cases hαt : α t = 0
  · refine ⟨Pi.single t (1 : ℂ), fun h ↦
      (one_ne_zero : (1 : ℂ) ≠ 0) (by simpa using congr_fun h t), ?_⟩
    have hht : uncorrelatedMMSEEstimate tau_up (varsigma t) p_p (beta_l t)
        (uncorrelatedMMSEPhiScalar tau_up p_p sigma_n_sq varsigma pilotIndex beta_l t)
        (ulProjectedPilotSignal tau_up Y_l (psi (pilotIndex t))) = 0 := by
      change α t • _ = 0; simp [hαt]
    simp [Pi.single_apply, hht]
  · refine ⟨Pi.single k (α t) - Pi.single t (α k), fun h ↦ hαt ?_, ?_⟩
    · simpa [Pi.single_apply, hne] using congr_fun h k
    · simp only [Pi.sub_apply, sub_smul, Finset.sum_sub_distrib, Pi.single_apply, ite_smul,
        zero_smul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      have hk1 : uncorrelatedMMSEEstimate tau_up (varsigma k) p_p (beta_l k)
          (uncorrelatedMMSEPhiScalar tau_up p_p sigma_n_sq varsigma pilotIndex beta_l k)
          (ulProjectedPilotSignal tau_up Y_l (psi (pilotIndex k))) = α k • y := rfl
      have ht1 : uncorrelatedMMSEEstimate tau_up (varsigma t) p_p (beta_l t)
          (uncorrelatedMMSEPhiScalar tau_up p_p sigma_n_sq varsigma pilotIndex beta_l t)
          (ulProjectedPilotSignal tau_up Y_l (psi (pilotIndex t))) = α t • y := by
        rw [hy]; rfl
      rw [hk1, ht1, smul_smul, smul_smul, mul_comm (α t) (α k), sub_self]

/-- **Pilot-contamination linear dependence (`Final_CameraReady.tex:1123`)**: when $\tau_{u,p} < K$
under uncorrelated fading, $\{\hat{\mathbf{h}}_{\ell k} : k \in \mathcal{K}\}$ is not linearly
independent over $\mathbb{C}$. -/
theorem uncorrelatedMMSEEstimate_not_linearIndependent_of_card_lt {ιK ιN ιTau : Type*}
    [Fintype ιK] [Fintype ιTau] [DecidableEq ιTau]
    (tau_up p_p sigma_n_sq : ℝ) (varsigma : ιK → ℝ)
    (pilotIndex : ιK → ιTau) (psi : ιTau → ιTau → ℂ) (Y_l : Matrix ιN ιTau ℂ)
    (beta_l : ιK → ℝ) (hcard : Fintype.card ιTau < Fintype.card ιK) :
    ¬ LinearIndependent ℂ (fun k : ιK ↦
      uncorrelatedMMSEEstimate tau_up (varsigma k) p_p (beta_l k)
        (uncorrelatedMMSEPhiScalar tau_up p_p sigma_n_sq varsigma pilotIndex beta_l k)
        (ulProjectedPilotSignal tau_up Y_l (psi (pilotIndex k)))) := by
  intro hli
  obtain ⟨c, hc0, hsum⟩ := exists_nonzero_linearCombination_uncorrelatedMMSEEstimate_eq_zero
    tau_up p_p sigma_n_sq varsigma pilotIndex psi Y_l beta_l hcard
  exact hc0 (funext fun k ↦ Fintype.linearIndependent_iff.mp hli c hsum k)

/-- **Rank deficiency of $\hat{\mathbf{H}}_\ell$ (`Final_CameraReady.tex:1123`)**: when
$\tau_{u,p} < K$ under uncorrelated fading, $\mathrm{rank}(\hat{\mathbf{H}}_\ell) < K$. -/
theorem mmseChannelEstimateMatrix_rank_lt_of_card_lt {ιK ιN ιTau : Type*}
    [Fintype ιK] [Fintype ιTau] [DecidableEq ιTau]
    (tau_up p_p sigma_n_sq : ℝ) (varsigma : ιK → ℝ)
    (pilotIndex : ιK → ιTau) (psi : ιTau → ιTau → ℂ) (Y_l : Matrix ιN ιTau ℂ)
    (beta_l : ιK → ℝ) (hcard : Fintype.card ιTau < Fintype.card ιK) :
    (Matrix.of fun (n : ιN) (k : ιK) ↦
      uncorrelatedMMSEEstimate tau_up (varsigma k) p_p (beta_l k)
        (uncorrelatedMMSEPhiScalar tau_up p_p sigma_n_sq varsigma pilotIndex beta_l k)
        (ulProjectedPilotSignal tau_up Y_l (psi (pilotIndex k))) n).rank <
      Fintype.card ιK := by
  classical
  obtain ⟨c, hc0, hsum⟩ := exists_nonzero_linearCombination_uncorrelatedMMSEEstimate_eq_zero
    tau_up p_p sigma_n_sq varsigma pilotIndex psi Y_l beta_l hcard
  set H_hat : Matrix ιN ιK ℂ := Matrix.of fun n k ↦
    uncorrelatedMMSEEstimate tau_up (varsigma k) p_p (beta_l k)
      (uncorrelatedMMSEPhiScalar tau_up p_p sigma_n_sq varsigma pilotIndex beta_l k)
      (ulProjectedPilotSignal tau_up Y_l (psi (pilotIndex k))) n
  have hker_mem : c ∈ LinearMap.ker H_hat.mulVecLin := by
    rw [LinearMap.mem_ker]; ext n
    simpa [H_hat, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, mul_comm] using
      congr_fun hsum n
  have hker_pos : 0 < Module.finrank ℂ (LinearMap.ker H_hat.mulVecLin) :=
    Module.finrank_pos_iff.mpr ⟨⟨⟨c, hker_mem⟩, 0, by simpa using hc0⟩⟩
  have hrk := H_hat.mulVecLin.finrank_range_add_finrank_ker
  rw [Module.finrank_fintype_fun_eq_card] at hrk
  change Module.finrank ℂ (LinearMap.range H_hat.mulVecLin) < Fintype.card ιK
  omega

/-- **Pilot contamination linear dependence (repaired Definition 8)**:
$\hat{\mathbf{h}}_{\ell k} =
\frac{\sqrt{\varsigma_k}\beta_{\ell k}}{\sqrt{\varsigma_t}\beta_{\ell t}}
\hat{\mathbf{h}}_{\ell t}$. -/
theorem definition8_pilotContamination_corrected {ιN : Type*}
    {tau_up varsigma_k varsigma_t p_p beta_lk beta_lt phi : ℝ}
    (hτp : 0 ≤ tau_up * p_p) (hςk : 0 ≤ varsigma_k) (hςt : 0 < varsigma_t) (hβt : beta_lt ≠ 0)
    (y : ιN → ℂ) :
    uncorrelatedMMSEEstimate tau_up varsigma_k p_p beta_lk phi y =
      (((Real.sqrt varsigma_k * beta_lk) / (Real.sqrt varsigma_t * beta_lt) : ℝ) : ℂ) •
        uncorrelatedMMSEEstimate tau_up varsigma_t p_p beta_lt phi y := by
  unfold uncorrelatedMMSEEstimate; rw [smul_smul]; congr 1
  have hsqrt_t_ne : Real.sqrt varsigma_t ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hςt)
  have hsplit : ∀ ς ≥ 0, Real.sqrt (tau_up * ς * p_p) = Real.sqrt (tau_up * p_p) * Real.sqrt ς :=
    fun ς _ ↦ by rw [show tau_up * ς * p_p = (tau_up * p_p) * ς by ring, Real.sqrt_mul hτp]
  exact_mod_cast (show (Real.sqrt (tau_up * varsigma_k * p_p) * beta_lk) / phi =
      ((Real.sqrt varsigma_k * beta_lk) / (Real.sqrt varsigma_t * beta_lt)) *
        ((Real.sqrt (tau_up * varsigma_t * p_p) * beta_lt) / phi) by
    rw [hsplit varsigma_k hςk, hsplit varsigma_t hςt.le]; field_simp)

/-- When $\varsigma_k = \varsigma_t > 0$, `definition8_pilotContamination_corrected` coincides
with $\frac{\varsigma_k\beta_{\ell k}}{\varsigma_t\beta_{\ell t}}$ in Definition 8. -/
theorem definition8_pilotContamination_of_eq_power {ιN : Type*}
    {tau_up varsigma_k varsigma_t p_p beta_lk beta_lt phi : ℝ}
    (hτp : 0 ≤ tau_up * p_p) (hςt : 0 < varsigma_t) (heq : varsigma_k = varsigma_t)
    (hβt : beta_lt ≠ 0) (y : ιN → ℂ) :
    uncorrelatedMMSEEstimate tau_up varsigma_k p_p beta_lk phi y =
      (((varsigma_k * beta_lk) / (varsigma_t * beta_lt) : ℝ) : ℂ) •
        uncorrelatedMMSEEstimate tau_up varsigma_t p_p beta_lt phi y := by
  subst heq
  rw [definition8_pilotContamination_corrected hτp hςt.le hςt hβt y]; congr 1
  exact_mod_cast (show (Real.sqrt varsigma_k * beta_lk) / (Real.sqrt varsigma_k * beta_lt) =
      (varsigma_k * beta_lk) / (varsigma_k * beta_lt) by
    rw [mul_div_mul_left _ _ (ne_of_gt (Real.sqrt_pos.mpr hςt)),
      mul_div_mul_left _ _ (ne_of_gt hςt)])

/-- Counterexample to the literal ratio in Definition 8 for unequal pilot powers
($\varsigma_k = 1 \neq \varsigma_t = 1/4$). -/
theorem definition8_unequal_pilot_power_counterexample :
    let y : Fin 1 → ℂ := fun _ => 1
    let h_hat_k := uncorrelatedMMSEEstimate 1 1 1 1 1 y
    let h_hat_t := uncorrelatedMMSEEstimate 1 (1 / 4) 1 1 1 y
    h_hat_k = (2 : ℂ) • h_hat_t ∧
    h_hat_k ≠ (((1 * 1) / ((1 / 4) * 1) : ℝ) : ℂ) • h_hat_t := by
  dsimp [uncorrelatedMMSEEstimate]
  refine ⟨by ext i; simp; norm_num, fun h ↦ ?_⟩
  have hi := congr_fun h 0; simp at hi; norm_num at hi

/-! ## Section III.B: Downlink Precoding (CZF, CB, NCB, ECB, FZF, PZF, PPZF) -/

/-- Centralized zero-forcing (CZF) precoding matrix
$\mathbf{W}^{\mathtt{CZF}} = \hat{\mathbf{G}}^* (\hat{\mathbf{G}}^T \hat{\mathbf{G}}^*)^{-1}$. -/
noncomputable def czfPrecoder {ιM ιK : Type*} [Fintype ιM] [Fintype ιK] [DecidableEq ιK]
    (G_hat : Matrix ιM ιK ℂ) : Matrix ιM ιK ℂ :=
  G_hat.map star * (G_hat.transpose * G_hat.map star)⁻¹

/-- Centralized zero-forcing cancels all inter-user interference:
$\hat{\mathbf{G}}^T \mathbf{W}^{\mathtt{CZF}} = \mathbf{I}_K$. -/
theorem transpose_mul_czfPrecoder {ιM ιK : Type*} [Fintype ιM] [Fintype ιK] [DecidableEq ιK]
    (G_hat : Matrix ιM ιK ℂ) (hunit : IsUnit (G_hat.transpose * G_hat.map star)) :
    G_hat.transpose * czfPrecoder G_hat = 1 := by
  unfold czfPrecoder
  rw [← Matrix.mul_assoc,
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hunit)]

/-- **CZF equal-power channel orthogonality (matrix form, `Final_CameraReady.tex:1150`)**:
when $\hat{\mathbf{G}}^T \hat{\mathbf{G}}^*$ is invertible and every AP uses the same power
control coefficient $\eta_{mk} = \eta_k$ for UE $k$, the effective downlink channel matrix is
diagonal. -/
theorem transpose_mul_czfPrecoder_mul_diagonal {ιM ιK : Type*}
    [Fintype ιM] [Fintype ιK] [DecidableEq ιK]
    (G_hat : Matrix ιM ιK ℂ) (hunit : IsUnit (G_hat.transpose * G_hat.map star))
    (η_ue : ιK → ℝ) :
    G_hat.transpose * (czfPrecoder G_hat * Matrix.diagonal fun k ↦ (Real.sqrt (η_ue k) : ℂ)) =
      Matrix.diagonal fun k ↦ (Real.sqrt (η_ue k) : ℂ) := by
  rw [← Matrix.mul_assoc, transpose_mul_czfPrecoder G_hat hunit, Matrix.one_mul]

/-- **CZF equal-power channel orthogonality (entrywise form, `Final_CameraReady.tex:1150`)**:
when $\eta_{mk'} = \eta_{k'}$ for all APs $m$, the effective downlink channel gain between UE $k$
and UE $k'$ equals $\sqrt{\eta_{k'}}\delta_{kk'}$. -/
theorem czfPrecoder_equalPower_orthogonal {ιM ιK : Type*}
    [Fintype ιM] [Fintype ιK] [DecidableEq ιK]
    (G_hat : Matrix ιM ιK ℂ) (hunit : IsUnit (G_hat.transpose * G_hat.map star))
    {η : ιM → ιK → ℝ} {η_ue : ιK → ℝ} (hη : ∀ m k, η m k = η_ue k) (k k' : ιK) :
    ∑ m : ιM, (Real.sqrt (η m k') : ℂ) * star (star (G_hat m k)) * czfPrecoder G_hat m k' =
      if k = k' then (Real.sqrt (η_ue k') : ℂ) else 0 := by
  have hdiag := congrFun (congrFun (transpose_mul_czfPrecoder G_hat hunit) k) k'
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] at hdiag
  calc ∑ m : ιM, (Real.sqrt (η m k') : ℂ) * star (star (G_hat m k)) * czfPrecoder G_hat m k'
      = (Real.sqrt (η_ue k') : ℂ) * ∑ m : ιM, G_hat m k * czfPrecoder G_hat m k' := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun m _ ↦ ?_
          rw [hη m k', star_star]; ring
    _ = if k = k' then (Real.sqrt (η_ue k') : ℂ) else 0 := by
          rw [hdiag, mul_ite, mul_one, mul_zero]

/-- Squared Euclidean norm $\|\mathbf{v}\|_2^2 = \sum_n \|v_n\|^2$ of $\mathbf{v} \in
\mathbb{C}^N$. -/
noncomputable def vecNormSq {ιN : Type*} [Fintype ιN] (v : ιN → ℂ) : ℝ :=
  ∑ n : ιN, ‖v n‖ ^ 2

/-- Euclidean norm $\|\mathbf{v}\|_2 = \sqrt{\sum_n \|v_n\|^2}$ of $\mathbf{v} \in
\mathbb{C}^N$. -/
noncomputable def vecNorm {ιN : Type*} [Fintype ιN] (v : ιN → ℂ) : ℝ :=
  Real.sqrt (vecNormSq v)

/-- The squared Euclidean norm `vecNormSq v` is always nonnegative. -/
theorem vecNormSq_nonneg {ιN : Type*} [Fintype ιN] (v : ιN → ℂ) : 0 ≤ vecNormSq v :=
  Finset.sum_nonneg (fun _ _ => sq_nonneg _)

/-- Conjugate beamforming (CB / MRT) precoding vector $\mathbf{w}_{\ell k}^{\mathtt{CB}} =
\hat{\mathbf{h}}_{\ell k}^*$. -/
def cbPrecoder {ιN : Type*} (h_hat : ιN → ℂ) : ιN → ℂ := star h_hat

/-- Normalized conjugate beamforming (NCB) precoding vector $\mathbf{w}_{\ell k}^{\mathtt{NCB}} =
\frac{\hat{\mathbf{h}}_{\ell k}^*}{\|\hat{\mathbf{h}}_{\ell k}\|}$. -/
noncomputable def ncbPrecoder {ιN : Type*} [Fintype ιN] (h_hat : ιN → ℂ) : ιN → ℂ :=
  (((vecNorm h_hat)⁻¹ : ℝ) : ℂ) • star h_hat

/-- Enhanced normalized conjugate beamforming (ECB) precoding vector
$\mathbf{w}_{\ell k}^{\mathtt{ECB}} = \frac{\hat{\mathbf{h}}_{\ell k}}{\|\hat{\mathbf{h}}_{\ell
k}\|^2}$. -/
noncomputable def ecbPrecoder {ιN : Type*} [Fintype ιN] (h_hat : ιN → ℂ) : ιN → ℂ :=
  (((vecNormSq h_hat)⁻¹ : ℝ) : ℂ) • h_hat

/-- For nonzero $\hat{\mathbf{h}}_{\ell k}$, NCB has unit squared norm
$\|\mathbf{w}_{\ell k}^{\mathtt{NCB}}\|_2^2 = 1$. -/
theorem ncbPrecoder_vecNormSq_eq_one {ιN : Type*} [Fintype ιN]
    {h_hat : ιN → ℂ} (hne : vecNormSq h_hat ≠ 0) :
    vecNormSq (ncbPrecoder h_hat) = 1 := by
  unfold ncbPrecoder vecNorm
  have hpos : 0 < vecNormSq h_hat := lt_of_le_of_ne (vecNormSq_nonneg h_hat) (Ne.symm hne)
  have hterm : vecNormSq ((((Real.sqrt (vecNormSq h_hat))⁻¹ : ℝ) : ℂ) • star h_hat) =
      ((Real.sqrt (vecNormSq h_hat))⁻¹) ^ 2 * vecNormSq h_hat := by
    unfold vecNormSq; dsimp only [Pi.smul_apply, Pi.star_apply, smul_eq_mul]; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [norm_mul, norm_star, Complex.norm_real, Real.norm_of_nonneg (by positivity), mul_pow]
  rw [hterm, inv_pow, Real.sq_sqrt hpos.le, inv_mul_cancel₀ hne]

/-- For nonzero $\hat{\mathbf{h}}_{\ell k}$, ECB achieves deterministic unit effective gain
$\hat{\mathbf{h}}_{\ell k}^H \mathbf{w}_{\ell k}^{\mathtt{ECB}} = 1$. -/
theorem star_dotProduct_ecbPrecoder_eq_one {ιN : Type*} [Fintype ιN]
    {h_hat : ιN → ℂ} (hne : vecNormSq h_hat ≠ 0) :
    star h_hat ⬝ᵥ ecbPrecoder h_hat = 1 := by
  unfold ecbPrecoder; rw [dotProduct_smul, smul_eq_mul]
  have hdot : star h_hat ⬝ᵥ h_hat = ((vecNormSq h_hat : ℝ) : ℂ) := by
    unfold dotProduct vecNormSq; rw [Complex.ofReal_sum]
    exact Finset.sum_congr rfl fun n _ ↦ by
      simp only [Pi.star_apply, Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
  rw [hdot, ← Complex.ofReal_mul, inv_mul_cancel₀ hne, Complex.ofReal_one]

/-- Pilot matrix $\boldsymbol{\Psi} = [\boldsymbol{\psi}_1, \ldots, \boldsymbol{\psi}_{\tau_{u,p}}]
\in \mathbb{C}^{\tau_{u,p} \times \tau_{u,p}}$ whose columns are $\boldsymbol{\psi}_a$. -/
def pilotMatrix {ιTau : Type*} (psi : ιTau → ιTau → ℂ) : Matrix ιTau ιTau ℂ :=
  Matrix.of fun j a ↦ psi a j

/-- Full-pilot channel matrix $\bar{\mathbf{H}}_\ell = \mathbf{Y}_\ell \boldsymbol{\Psi} \in
\mathbb{C}^{N \times \tau_{u,p}}$ (`Final_CameraReady.tex:1162`). -/
def fzfPilotMatrix {ιN ιTau : Type*} [Fintype ιTau]
    (Y_l : Matrix ιN ιTau ℂ) (psi : ιTau → ιTau → ℂ) : Matrix ιN ιTau ℂ :=
  Y_l * pilotMatrix psi

/-- Column $a$ of $\bar{\mathbf{H}}_\ell = \mathbf{Y}_\ell \boldsymbol{\Psi}$ is
$\mathbf{Y}_\ell \boldsymbol{\psi}_a$. -/
theorem fzfPilotMatrix_mulVec_single_eq {ιN ιTau : Type*}
    [Fintype ιTau] [DecidableEq ιTau]
    (Y_l : Matrix ιN ιTau ℂ) (psi : ιTau → ιTau → ℂ) (a : ιTau) :
    (fzfPilotMatrix Y_l psi).mulVec (Pi.single a 1) = Y_l.mulVec (psi a) := by
  have hpsi : (pilotMatrix psi).mulVec (Pi.single a 1) = psi a := by
    ext j; simp [pilotMatrix, Matrix.mulVec, dotProduct, Pi.single_apply]
  rw [fzfPilotMatrix, ← Matrix.mulVec_mulVec, hpsi]

/-- Relation between $(\mathbf{Y}_\ell \boldsymbol{\Psi})\mathbf{e}_a$ and
`ulProjectedPilotSignal`. -/
theorem ulProjectedPilotSignal_eq_fzfPilotMatrix_mulVec {ιN ιTau : Type*}
    [Fintype ιTau] [DecidableEq ιTau]
    (tau_up : ℝ) (Y_l : Matrix ιN ιTau ℂ) (psi : ιTau → ιTau → ℂ) (a : ιTau) :
    ulProjectedPilotSignal tau_up Y_l (psi a) =
      (((Real.sqrt tau_up)⁻¹ : ℝ) : ℂ) • ((fzfPilotMatrix Y_l psi).mulVec (Pi.single a 1)) := by
  rw [fzfPilotMatrix_mulVec_single_eq]; ext n; rfl

/-- For $\tau_{u,p} > 0$, $(\mathbf{Y}_\ell \boldsymbol{\Psi})\mathbf{e}_a = \sqrt{\tau_{u,p}}\,
\mathbf{y}_{\ell a}$. -/
theorem fzfPilotMatrix_mulVec_single_eq_smul_ulProjectedPilotSignal {ιN ιTau : Type*}
    [Fintype ιTau] [DecidableEq ιTau]
    {tau_up : ℝ} (hτ : 0 < tau_up) (Y_l : Matrix ιN ιTau ℂ) (psi : ιTau → ιTau → ℂ) (a : ιTau) :
    (fzfPilotMatrix Y_l psi).mulVec (Pi.single a 1) =
      ((Real.sqrt tau_up : ℝ) : ℂ) • ulProjectedPilotSignal tau_up Y_l (psi a) := by
  rw [ulProjectedPilotSignal_eq_fzfPilotMatrix_mulVec, smul_smul, ← Complex.ofReal_mul,
    mul_inv_cancel₀ (Real.sqrt_pos.mpr hτ).ne', Complex.ofReal_one, one_smul]

/-- Full-pilot zero-forcing (FZF) precoding matrix $\mathbf{W}_\ell^{\mathtt{FZF}} =
\gamma_{\ell k}\sqrt{N - \tau_{u,p}}\bar{\mathbf{H}}_\ell (\bar{\mathbf{H}}_\ell^H
\bar{\mathbf{H}}_\ell)^{-1}$. -/
noncomputable def fzfMatrix {ιN ιTau : Type*} [Fintype ιN] [Fintype ιTau] [DecidableEq ιTau]
    (gamma N tau_up : ℝ) (H_bar : Matrix ιN ιTau ℂ) : Matrix ιN ιTau ℂ :=
  ((gamma * Real.sqrt (N - tau_up) : ℝ) : ℂ) • (H_bar * (H_bar.conjTranspose * H_bar)⁻¹)

/-- Full-pilot zero-forcing (FZF) precoding vector $\mathbf{w}_{\ell k}^{\mathtt{FZF}} =
\gamma_{\ell k}\sqrt{N - \tau_{u,p}}\bar{\mathbf{H}}_\ell (\bar{\mathbf{H}}_\ell^H
\bar{\mathbf{H}}_\ell)^{-1}\mathbf{e}_{i_k}$ (`Final_CameraReady.tex:1162`). -/
noncomputable def fzfPrecoder {ιN ιTau : Type*} [Fintype ιN] [Fintype ιTau] [DecidableEq ιTau]
    (gamma_lk N tau_up : ℝ) (H_bar : Matrix ιN ιTau ℂ) (i_k : ιTau) : ιN → ℂ :=
  ((gamma_lk * Real.sqrt (N - tau_up) : ℝ) : ℂ) •
    (H_bar * (H_bar.conjTranspose * H_bar)⁻¹).mulVec (Pi.single i_k 1)

/-- The FZF precoding vector equals `fzfMatrix` applied to $\mathbf{e}_{i_k}$. -/
theorem fzfPrecoder_eq_fzfMatrix_mulVec {ιN ιTau : Type*}
    [Fintype ιN] [Fintype ιTau] [DecidableEq ιTau]
    (gamma_lk N tau_up : ℝ) (H_bar : Matrix ιN ιTau ℂ) (i_k : ιTau) :
    fzfPrecoder gamma_lk N tau_up H_bar i_k =
      (fzfMatrix gamma_lk N tau_up H_bar).mulVec (Pi.single i_k 1) := by
  unfold fzfPrecoder fzfMatrix; rw [Matrix.smul_mulVec]

/-- Whenever $\bar{\mathbf{H}}_\ell^H \bar{\mathbf{H}}_\ell$ is invertible,
$\bar{\mathbf{H}}_\ell^H \mathbf{W}_\ell^{\mathtt{FZF}} =
\gamma_{\ell k}\sqrt{N - \tau_{u,p}}\mathbf{I}_{\tau_{u,p}}$. -/
theorem conjTranspose_mul_fzfMatrix {ιN ιTau : Type*}
    [Fintype ιN] [Fintype ιTau] [DecidableEq ιTau]
    (gamma N tau_up : ℝ) (H_bar : Matrix ιN ιTau ℂ)
    (hunit : IsUnit (H_bar.conjTranspose * H_bar)) :
    H_bar.conjTranspose * fzfMatrix gamma N tau_up H_bar =
      ((gamma * Real.sqrt (N - tau_up) : ℝ) : ℂ) • (1 : Matrix ιTau ιTau ℂ) := by
  unfold fzfMatrix
  rw [Matrix.mul_smul, ← Matrix.mul_assoc,
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hunit)]

/-- **FZF zero-forcing identity (`Final_CameraReady.tex:1162`)**: when $\bar{\mathbf{H}}_\ell^H
\bar{\mathbf{H}}_\ell$ is invertible, $(\bar{\mathbf{H}}_\ell^T \mathbf{e}_a)^* \cdot
\mathbf{w}_{\ell k}^{\mathtt{FZF}} = \gamma_{\ell k}\sqrt{N - \tau_{u,p}} \delta_{a, i_k}$. -/
theorem star_column_dotProduct_fzfPrecoder {ιK ιN ιTau : Type*}
    [Fintype ιN] [Fintype ιTau] [DecidableEq ιTau]
    (gamma_lk N tau_up : ℝ) (H_bar : Matrix ιN ιTau ℂ)
    (hunit : IsUnit (H_bar.conjTranspose * H_bar)) (pilotIndex : ιK → ιTau)
    (a : ιTau) (k : ιK) :
    star (H_barᵀ a) ⬝ᵥ fzfPrecoder gamma_lk N tau_up H_bar (pilotIndex k) =
      if a = pilotIndex k then ((gamma_lk * Real.sqrt (N - tau_up) : ℝ) : ℂ) else 0 := by
  have hmul : H_bar.conjTranspose.mulVec (fzfPrecoder gamma_lk N tau_up H_bar (pilotIndex k)) =
      ((gamma_lk * Real.sqrt (N - tau_up) : ℝ) : ℂ) • Pi.single (pilotIndex k) 1 := by
    rw [fzfPrecoder_eq_fzfMatrix_mulVec, Matrix.mulVec_mulVec,
      conjTranspose_mul_fzfMatrix gamma_lk N tau_up H_bar hunit,
      Matrix.smul_mulVec, Matrix.one_mulVec]
  simpa [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, Pi.single_apply, mul_ite,
    mul_one, mul_zero] using congrFun hmul a

/-- Local partial zero-forcing (PZF) precoding vector (`Final_CameraReady.tex:1167`): FZF on
strong UEs $k \in \mathcal{S}_\ell$ and MRT on weak UEs $k \in \mathcal{W}_\ell$. -/
noncomputable def pzfPrecoder {ιK ιN ιS : Type*}
    [Fintype ιN] [Fintype ιS] [DecidableEq ιK] [DecidableEq ιS]
    (S_l W_l : Finset ιK) (gamma_l : ιK → ℝ) (N tau_S : ℝ)
    (H_S : Matrix ιN ιS ℂ) (pilotS : ιK → ιS) (w_mrt : ιK → ιN → ℂ) (k : ιK) : ιN → ℂ :=
  if k ∈ S_l then fzfPrecoder (gamma_l k) N tau_S H_S (pilotS k)
  else if k ∈ W_l then w_mrt k
  else 0

/-- Orthogonal-complement projection matrix $\mathbf{B}_\ell = \mathbf{I}_N -
\bar{\mathbf{H}}_{\mathcal{S}_\ell}(\bar{\mathbf{H}}_{\mathcal{S}_\ell}^H
\bar{\mathbf{H}}_{\mathcal{S}_\ell})^{-1}\bar{\mathbf{H}}_{\mathcal{S}_\ell}^H$. -/
noncomputable def ppzfProjectionMatrix {ιN ιS : Type*}
    [Fintype ιN] [Fintype ιS] [DecidableEq ιN] [DecidableEq ιS]
    (H_S : Matrix ιN ιS ℂ) : Matrix ιN ιN ℂ :=
  1 - H_S * (H_S.conjTranspose * H_S)⁻¹ * H_S.conjTranspose

/-- Protective MRT precoding vector $\mathbf{w}_{\ell k}^{\mathtt{PPZF-MRT}} =
\mathbf{B}_\ell \mathbf{w}_{\ell k}^{\mathtt{MRT}}$. -/
noncomputable def ppzfProtectivePrecoder {ιN ιS : Type*}
    [Fintype ιN] [Fintype ιS] [DecidableEq ιN] [DecidableEq ιS]
    (H_S : Matrix ιN ιS ℂ) (w_mrt : ιN → ℂ) : ιN → ℂ :=
  (ppzfProjectionMatrix H_S).mulVec w_mrt

/-- Local protective partial zero-forcing (PPZF) precoding vector (`Final_CameraReady.tex:1169`):
FZF on strong UEs $k \in \mathcal{S}_\ell$ and $\mathbf{B}_\ell \mathbf{w}_{\ell k}^{\mathtt{MRT}}$
on weak UEs $k \in \mathcal{W}_\ell$. -/
noncomputable def ppzfPrecoder {ιK ιN ιS : Type*}
    [Fintype ιN] [Fintype ιS] [DecidableEq ιK] [DecidableEq ιS] [DecidableEq ιN]
    (S_l W_l : Finset ιK) (gamma_l : ιK → ℝ) (N tau_S : ℝ)
    (H_S : Matrix ιN ιS ℂ) (pilotS : ιK → ιS) (w_mrt : ιK → ιN → ℂ) (k : ιK) : ιN → ℂ :=
  if k ∈ S_l then fzfPrecoder (gamma_l k) N tau_S H_S (pilotS k)
  else if k ∈ W_l then ppzfProtectivePrecoder H_S (w_mrt k)
  else 0

/-- The PPZF projection matrix $\mathbf{B}_\ell$ is Hermitian: $\mathbf{B}_\ell^H =
\mathbf{B}_\ell$. -/
theorem ppzfProjectionMatrix_isHermitian {ιN ιS : Type*}
    [Fintype ιN] [Fintype ιS] [DecidableEq ιN] [DecidableEq ιS]
    (H_S : Matrix ιN ιS ℂ) :
    (ppzfProjectionMatrix H_S).IsHermitian := by
  unfold ppzfProjectionMatrix Matrix.IsHermitian
  have hG : (H_S.conjTranspose * H_S).IsHermitian := Matrix.isHermitian_conjTranspose_mul_self H_S
  have hinv : ((H_S.conjTranspose * H_S)⁻¹)ᴴ = (H_S.conjTranspose * H_S)⁻¹ := by
    rw [Matrix.conjTranspose_nonsing_inv, hG.eq]
  rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hinv, Matrix.mul_assoc]

/-- Whenever $\bar{\mathbf{H}}_{\mathcal{S}_\ell}^H \bar{\mathbf{H}}_{\mathcal{S}_\ell}$ is
invertible, $\mathbf{B}_\ell$ is idempotent: $\mathbf{B}_\ell^2 = \mathbf{B}_\ell$. -/
theorem ppzfProjectionMatrix_mul_self {ιN ιS : Type*}
    [Fintype ιN] [Fintype ιS] [DecidableEq ιN] [DecidableEq ιS]
    (H_S : Matrix ιN ιS ℂ) (hunit : IsUnit (H_S.conjTranspose * H_S)) :
    ppzfProjectionMatrix H_S * ppzfProjectionMatrix H_S = ppzfProjectionMatrix H_S := by
  unfold ppzfProjectionMatrix
  have hdet : IsUnit (H_S.conjTranspose * H_S).det := (Matrix.isUnit_iff_isUnit_det _).mp hunit
  set P : Matrix ιN ιN ℂ := H_S * (H_S.conjTranspose * H_S)⁻¹ * H_S.conjTranspose
  have hPP : P * P = P := by
    dsimp only [P]
    calc H_S * (H_S.conjTranspose * H_S)⁻¹ * H_S.conjTranspose *
          (H_S * (H_S.conjTranspose * H_S)⁻¹ * H_S.conjTranspose)
        = H_S * ((H_S.conjTranspose * H_S)⁻¹ * (H_S.conjTranspose * H_S)) *
            (H_S.conjTranspose * H_S)⁻¹ * H_S.conjTranspose := by simp only [Matrix.mul_assoc]
      _ = H_S * (H_S.conjTranspose * H_S)⁻¹ * H_S.conjTranspose := by
          rw [Matrix.nonsing_inv_mul _ hdet, Matrix.mul_one]
  simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, hPP]
  abel

/-- Whenever $\bar{\mathbf{H}}_{\mathcal{S}_\ell}^H \bar{\mathbf{H}}_{\mathcal{S}_\ell}$ is
invertible, $\bar{\mathbf{H}}_{\mathcal{S}_\ell}^H \mathbf{B}_\ell = \mathbf{0}$. -/
theorem conjTranspose_mul_ppzfProjectionMatrix_eq_zero {ιN ιS : Type*}
    [Fintype ιN] [Fintype ιS] [DecidableEq ιN] [DecidableEq ιS]
    (H_S : Matrix ιN ιS ℂ) (hunit : IsUnit (H_S.conjTranspose * H_S)) :
    H_S.conjTranspose * ppzfProjectionMatrix H_S = 0 := by
  unfold ppzfProjectionMatrix
  rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hunit), Matrix.one_mul,
    sub_self]

/-- Under PPZF precoding, $\bar{\mathbf{H}}_{\mathcal{S}_\ell}^H (\mathbf{B}_\ell
\mathbf{w}_{\ell k}^{\mathtt{MRT}}) = \mathbf{0}$. -/
theorem conjTranspose_mulVec_ppzfProtectivePrecoder_eq_zero {ιN ιS : Type*}
    [Fintype ιN] [Fintype ιS] [DecidableEq ιN] [DecidableEq ιS]
    (H_S : Matrix ιN ιS ℂ) (hunit : IsUnit (H_S.conjTranspose * H_S)) (w_mrt : ιN → ℂ) :
    H_S.conjTranspose.mulVec (ppzfProtectivePrecoder H_S w_mrt) = 0 := by
  unfold ppzfProtectivePrecoder
  rw [Matrix.mulVec_mulVec, conjTranspose_mul_ppzfProjectionMatrix_eq_zero H_S hunit,
    Matrix.zero_mulVec]

/-- Under PZF, strong UEs in $\mathcal{S}_\ell$ experience zero intra-group interference across
distinct strong pilots. -/
theorem pzfPrecoder_strong_zero_intragroup_interference {ιK ιN ιS : Type*}
    [Fintype ιN] [Fintype ιS] [DecidableEq ιK] [DecidableEq ιS]
    (S_l W_l : Finset ιK) (gamma_l : ιK → ℝ) (N tau_S : ℝ)
    (H_S : Matrix ιN ιS ℂ) (hunit : IsUnit (H_S.conjTranspose * H_S))
    (pilotS : ιK → ιS) (w_mrt : ιK → ιN → ℂ) (a : ιS) {k : ιK} (hk : k ∈ S_l) :
    star (H_Sᵀ a) ⬝ᵥ pzfPrecoder S_l W_l gamma_l N tau_S H_S pilotS w_mrt k =
      if a = pilotS k then ((gamma_l k * Real.sqrt (N - tau_S) : ℝ) : ℂ) else 0 := by
  simp only [pzfPrecoder, hk, ↓reduceIte]
  exact star_column_dotProduct_fzfPrecoder (gamma_l k) N tau_S H_S hunit pilotS a k

/-- **PPZF zero inter-group interference (`Final_CameraReady.tex:1169`)**: for disjoint
$\mathcal{S}_\ell, \mathcal{W}_\ell$ and invertible $\bar{\mathbf{H}}_{\mathcal{S}_\ell}^H
\bar{\mathbf{H}}_{\mathcal{S}_\ell}$, every weak-UE precoder ($k \in \mathcal{W}_\ell$) lies
in $\ker(\bar{\mathbf{H}}_{\mathcal{S}_\ell}^H)$, causing zero interference to $\mathcal{S}_\ell$.
-/
theorem ppzfPrecoder_weak_zero_interference_to_strong {ιK ιN ιS : Type*}
    [Fintype ιN] [Fintype ιS] [DecidableEq ιK] [DecidableEq ιS] [DecidableEq ιN]
    {S_l W_l : Finset ιK} (hdisj : Disjoint S_l W_l) (gamma_l : ιK → ℝ) (N tau_S : ℝ)
    (H_S : Matrix ιN ιS ℂ) (hunit : IsUnit (H_S.conjTranspose * H_S))
    (pilotS : ιK → ιS) (w_mrt : ιK → ιN → ℂ) (a : ιS) {k : ιK} (hk : k ∈ W_l) :
    star (H_Sᵀ a) ⬝ᵥ ppzfPrecoder S_l W_l gamma_l N tau_S H_S pilotS w_mrt k = 0 := by
  have hnotS : k ∉ S_l := Finset.disjoint_right.mp hdisj hk
  simp only [ppzfPrecoder, hnotS, hk, ↓reduceIte]
  have hzero := congrFun (conjTranspose_mulVec_ppzfProtectivePrecoder_eq_zero H_S hunit (w_mrt k)) a
  simpa [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply] using hzero

/-- **Aggregate PPZF zero weak-to-strong interference**: the sum of weak-UE interference terms over
$\mathcal{W}_\ell$ at any strong-UE channel direction vanishes identically. -/
theorem ppzfPrecoder_sum_weak_zero_interference_to_strong {ιK ιN ιS : Type*}
    [Fintype ιN] [Fintype ιS] [DecidableEq ιK] [DecidableEq ιS] [DecidableEq ιN]
    {S_l W_l : Finset ιK} (hdisj : Disjoint S_l W_l) (gamma_l : ιK → ℝ) (N tau_S : ℝ)
    (H_S : Matrix ιN ιS ℂ) (hunit : IsUnit (H_S.conjTranspose * H_S))
    (pilotS : ιK → ιS) (w_mrt : ιK → ιN → ℂ) (a : ιS) :
    ∑ k ∈ W_l, star (H_Sᵀ a) ⬝ᵥ ppzfPrecoder S_l W_l gamma_l N tau_S H_S pilotS w_mrt k = 0 :=
  Finset.sum_eq_zero fun _ hk ↦
    ppzfPrecoder_weak_zero_interference_to_strong hdisj gamma_l N tau_S H_S hunit pilotS w_mrt a hk

end Papers.arxiv_2408_14598
