module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nithin Babu, Christos Masouros,
   Constantinos B. Papadias, Yonina C. Eldar, "Precoding for Multi-Cell ISAC: from Coordinated
   Beamforming to Coordinated Multipoint and Bi-Static Sensing", arXiv:2402.18387 (v1),
   https://arxiv.org/abs/2402.18387. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Papers.arxiv_2402_18387.FisherInformation
public import Papers.arxiv_2402_18387.SystemModel

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Robust Symbol-Level Precoding for Multi-Cell CBF and CoMP ISAC

This module formalizes Sections IV and V of Nithin Babu, Christos Masouros, Constantinos B.
Papadias, and Yonina C. Eldar, *"Precoding for Multi-Cell ISAC: from Coordinated Beamforming to
Coordinated Multipoint and Bi-Static Sensing"* (`arXiv:2402.18387v1`).

## Main declarations

- **M-PSK Phase Rotation and Constructive Interference (CI) Cone Geometry**:
  `Papers.arxiv_2402_18387.mpskAngle`,
  `Papers.arxiv_2402_18387.phaseRotateVec`,
  `Papers.arxiv_2402_18387.slpTxSymbol`,
  `Papers.arxiv_2402_18387.slp_rxSignal_eq`,
  `Papers.arxiv_2402_18387.inCiCone`,
  `Papers.arxiv_2402_18387.inCiCone_iff_abs_le`,
  `Papers.arxiv_2402_18387.inCiCone_sinr_lower_bound`.
- **Real-Valued Lifting and Exact Dual-Norm SOCP Equivalence**:
  `Papers.arxiv_2402_18387.liftChannelReal`,
  `Papers.arxiv_2402_18387.liftTxImRe`,
  `Papers.arxiv_2402_18387.liftTxReNegIm`,
  `Papers.arxiv_2402_18387.im_vecTransposeMul_eq_inner`,
  `Papers.arxiv_2402_18387.re_vecTransposeMul_eq_inner`,
  `Papers.arxiv_2402_18387.norm_liftChannelReal_eq`,
  `Papers.arxiv_2402_18387.robustCi_iff_socp`,
  `Papers.arxiv_2402_18387.robustIci_iff_socp`.
- **CBF-SLP and CoMP-SLP Feasibility, SDR Upper Bounds, and Convexity**:
  `Papers.arxiv_2402_18387.slpSampleCov`,
  `Papers.arxiv_2402_18387.cbfSlpLeakage`,
  `Papers.arxiv_2402_18387.cbfSlpPower`,
  `Papers.arxiv_2402_18387.compSlpPower`,
  `Papers.arxiv_2402_18387.schurRankOneMatrix`,
  `Papers.arxiv_2402_18387.schurRankOneMatrix_posSemidef`,
  `Papers.arxiv_2402_18387.slpObjective`,
  `Papers.arxiv_2402_18387.concaveOn_slpObjective`,
  `Papers.arxiv_2402_18387.cbfP3BObjective`,
  `Papers.arxiv_2402_18387.convexOn_cbfP3BObjective`,
  `Papers.arxiv_2402_18387.CbfP3Feasible`,
  `Papers.arxiv_2402_18387.CbfP3ASdrFeasible`,
  `Papers.arxiv_2402_18387.CbfP3ARankOneFeasible`,
  `Papers.arxiv_2402_18387.CbfP3BSdrFeasible`,
  `Papers.arxiv_2402_18387.CbfP3BRankOneFeasible`,
  `Papers.arxiv_2402_18387.CompP4SdrFeasible`,
  `Papers.arxiv_2402_18387.CompP4RankOneFeasible`,
  `Papers.arxiv_2402_18387.cbfSlp_socp_implies_robustCi`,
  `Papers.arxiv_2402_18387.compSlp_socp_implies_robustCi`,
  `Papers.arxiv_2402_18387.compSlp_socp_iff_robustCi`,
  `Papers.arxiv_2402_18387.cbfP3A_implies_P3`,
  `Papers.arxiv_2402_18387.compP4_implies_robustCi`,
  `Papers.arxiv_2402_18387.cbfSlp_sdr_upper_bound`,
  `Papers.arxiv_2402_18387.cbfP3B_sdr_upper_bound`,
  `Papers.arxiv_2402_18387.compSlp_sdr_upper_bound`,
  `Papers.arxiv_2402_18387.cbfSlp_sdr_feasible_convex`,
  `Papers.arxiv_2402_18387.cbfP3B_sdr_feasible_convex`,
  `Papers.arxiv_2402_18387.compSlp_sdr_feasible_convex`.
- **Complexity and Signaling Overhead Analysis**:
  `Papers.arxiv_2402_18387.ipmIterComplexity`,
  `Papers.arxiv_2402_18387.compSignalingOverhead`,
  `Papers.arxiv_2402_18387.cbfSignalingOverhead`,
  `Papers.arxiv_2402_18387.ipmIterComplexity_pos`,
  `Papers.arxiv_2402_18387.compSignalingOverhead_eq_cbf_add`,
  `Papers.arxiv_2402_18387.cbfSignalingOverhead_le_compSignalingOverhead`,
  `Papers.arxiv_2402_18387.cbfSignalingOverhead_lt_compSignalingOverhead`.

## Source correspondence

- Equations (45)–(46): M-PSK symbol rotation and constructive interference (CI) cone geometry.
- Equations (47)–(58): Robust CBF-SLP formulation `(P3)`, real-valued SOCP equivalence, and
  alternating SDR subproblems `(P3.A)` and `(P3.B)`.
- Equations (59)–(62): Robust CoMP-SLP formulation `(P4)` and SDR upper bound.
- Equations (63)–(65): Interior-point iteration complexity and CoMP vs. CBF signaling overhead.

## Formalization Notes

- Equations (60)–(61): In CoMP mode, the stacked CSI uncertainty vector `e_k` lies in the ball of
  squared radius `J * δ²` (`compCsiBall J Ntx δ`, norm radius `√J * δ`), rather than `δ`.
- Equation (62d): `\mathbf{D}'_m` in the source text stands for `\mathbf{D}_m^H`
  (`(blockSelect J Ntx m)ᴴ`).
- Equation (65): The CBF signaling overhead expression is labeled `O_CoMP` in the source text
  rather than `O_CBF`.
- Equation (48): `R_{X_m} = (1/L) ∑_s x_{ms} x_{ms}ᴴ = (1/L) ∑_s R_{X_{ms}}` holds at rank-one
  solutions; under SDR (`R_{X_{ms}} ⪰ x_{ms} x_{ms}ᴴ`), the relaxed problem yields an upper
  bound on the rank-one objective.
-/

@[expose] public section

open Finset Matrix
open scoped BigOperators ComplexConjugate ComplexOrder InnerProductSpace

namespace Papers.arxiv_2402_18387

/-! ### 1. M-PSK Phase Rotation and Constructive Interference Cone Geometry -/

section CiConeGeometry

/-- Half-angle `ψ = π / M_psk` of the M-PSK constructive interference (CI) sector. -/
noncomputable def mpskAngle (Mpsk : ℕ) : ℝ := Real.pi / (Mpsk : ℝ)

theorem mpskAngle_def (Mpsk : ℕ) : mpskAngle Mpsk = Real.pi / (Mpsk : ℝ) := rfl

/-- Complex phase rotation `e^{j φ} • v` applied to a complex vector `v ∈ ℂ^n`. -/
noncomputable def phaseRotateVec {n : ℕ} (φ : ℝ) (v : EuclideanSpace ℂ (Fin n)) :
    EuclideanSpace ℂ (Fin n) :=
  Complex.exp (Complex.I * (φ : ℂ)) • v

theorem phaseRotateVec_def {n : ℕ} (φ : ℝ) (v : EuclideanSpace ℂ (Fin n)) :
    phaseRotateVec φ v = Complex.exp (Complex.I * (φ : ℂ)) • v := rfl

@[simp]
theorem phaseRotateVec_apply {n : ℕ} (φ : ℝ) (v : EuclideanSpace ℂ (Fin n)) (i : Fin n) :
    phaseRotateVec φ v i = Complex.exp (Complex.I * (φ : ℂ)) * v i := rfl

theorem phaseRotateVec_add {n : ℕ} (φ : ℝ) (u v : EuclideanSpace ℂ (Fin n)) :
    phaseRotateVec φ (u + v) = phaseRotateVec φ u + phaseRotateVec φ v := by
  simp [phaseRotateVec, smul_add]

theorem norm_phaseRotateVec {n : ℕ} (φ : ℝ) (v : EuclideanSpace ℂ (Fin n)) :
    ‖phaseRotateVec φ v‖ = ‖v‖ := by
  rw [phaseRotateVec_def, norm_smul, Complex.norm_exp_I_mul_ofReal, one_mul]

/-- Symbol-level precoded transmit vector `x_s = ∑_l w_l e^{j φ_l}` for unit-modulus M-PSK
symbols `d_l = e^{j φ_l}`. -/
noncomputable def slpTxSymbol {K n : ℕ} (w : Fin K → EuclideanSpace ℂ (Fin n))
    (φ : Fin K → ℝ) : EuclideanSpace ℂ (Fin n) :=
  ∑ l : Fin K, phaseRotateVec (φ l) (w l)

theorem slpTxSymbol_def {K n : ℕ} (w : Fin K → EuclideanSpace ℂ (Fin n)) (φ : Fin K → ℝ) :
    slpTxSymbol w φ = ∑ l : Fin K, phaseRotateVec (φ l) (w l) := rfl

theorem vecTransposeMul_smul_left {n : ℕ} (c : ℂ) (u v : EuclideanSpace ℂ (Fin n)) :
    vecTransposeMul (c • u) v = c * vecTransposeMul u v := by
  simp [vecTransposeMul_def, Finset.mul_sum, mul_assoc]

theorem vecTransposeMul_smul_right {n : ℕ} (c : ℂ) (u v : EuclideanSpace ℂ (Fin n)) :
    vecTransposeMul u (c • v) = c * vecTransposeMul u v := by
  simp only [vecTransposeMul_def, PiLp.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- Phase-rotated received noiseless signal identity (Eq. (45)):
`hᵀ x_s = (e^{-j φ_k} h)ᵀ x_s * e^{j φ_k}`. -/
theorem slp_rxSignal_eq {K n : ℕ} (h : EuclideanSpace ℂ (Fin n))
    (w : Fin K → EuclideanSpace ℂ (Fin n)) (φ : Fin K → ℝ) (k : Fin K) :
    vecTransposeMul h (slpTxSymbol w φ) =
      vecTransposeMul (phaseRotateVec (-φ k) h) (slpTxSymbol w φ) *
        Complex.exp (Complex.I * (φ k : ℂ)) := by
  rw [phaseRotateVec_def, vecTransposeMul_smul_left, mul_right_comm, ← Complex.exp_add]
  have hexp : Complex.I * ((-φ k : ℝ) : ℂ) + Complex.I * (φ k : ℂ) = 0 := by push_cast; ring
  rw [hexp, Complex.exp_zero, one_mul]

/-- Constructive interference (CI) cone condition `|Im(z)| ≤ (Re(z) - thresh) * tan(ψ)`
(Eq. (46)). -/
def inCiCone (z : ℂ) (thresh tanPsi : ℝ) : Prop := |z.im| ≤ (z.re - thresh) * tanPsi

theorem inCiCone_def (z : ℂ) (thresh tanPsi : ℝ) :
    inCiCone z thresh tanPsi = (|z.im| ≤ (z.re - thresh) * tanPsi) := rfl

/-- Characterization of the CI cone condition `inCiCone` as a pair of linear inequalities. -/
theorem inCiCone_iff_abs_le (z : ℂ) (thresh tanPsi : ℝ) :
    inCiCone z thresh tanPsi ↔
      z.im - (z.re - thresh) * tanPsi ≤ 0 ∧ -z.im - (z.re - thresh) * tanPsi ≤ 0 := by
  rw [inCiCone_def, abs_le]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩

theorem mpskAngle_tan_pos {Mpsk : ℕ} (hM : 4 ≤ Mpsk) : 0 < Real.tan (mpskAngle Mpsk) := by
  have hMpos : (0 : ℝ) < (Mpsk : ℝ) := by exact_mod_cast (by omega : 0 < Mpsk)
  have h4 : (4 : ℝ) ≤ (Mpsk : ℝ) := by exact_mod_cast hM
  have hlt : mpskAngle Mpsk < Real.pi / 2 := by
    rw [mpskAngle_def, div_lt_div_iff₀ hMpos (by norm_num)]; nlinarith [Real.pi_pos]
  exact Real.tan_pos_of_pos_of_lt_pi_div_two (div_pos Real.pi_pos hMpos) hlt

theorem mpskAngle_tan_le_one {Mpsk : ℕ} (hM : 4 ≤ Mpsk) : Real.tan (mpskAngle Mpsk) ≤ 1 := by
  have hMpos : (0 : ℝ) < (Mpsk : ℝ) := by exact_mod_cast (by omega : 0 < Mpsk)
  have h4 : (4 : ℝ) ≤ (Mpsk : ℝ) := by exact_mod_cast hM
  have hnn : 0 ≤ mpskAngle Mpsk := div_nonneg Real.pi_pos.le hMpos.le
  have hle : mpskAngle Mpsk ≤ Real.pi / 4 := by
    rw [mpskAngle_def, div_le_div_iff₀ hMpos (by norm_num)]; nlinarith [Real.pi_pos]
  have hpi4 : Real.pi / 4 < Real.pi / 2 := by linarith [Real.pi_pos]
  exact (Real.strictMonoOn_tan.monotoneOn
    ⟨by linarith [Real.pi_pos, hnn], hle.trans_lt hpi4⟩ ⟨by linarith [Real.pi_pos], hpi4⟩ hle).trans
    Real.tan_pi_div_four.le

/-- If the rotated received signal `z` lies in the M-PSK CI cone (`Mpsk ≥ 4`) with threshold
`√γ * σ` (`γ, σ ≥ 0`), then `√γ * σ ≤ Re(z)` and `γ * σ² ≤ ‖z‖²`. -/
theorem inCiCone_sinr_lower_bound {Mpsk : ℕ} (hM : 4 ≤ Mpsk) (z : ℂ) {γ σ : ℝ}
    (hγ : 0 ≤ γ) (hσ : 0 ≤ σ)
    (hci : inCiCone z (Real.sqrt γ * σ) (Real.tan (mpskAngle Mpsk))) :
    Real.sqrt γ * σ ≤ z.re ∧ γ * σ ^ 2 ≤ ‖z‖ ^ 2 := by
  rw [inCiCone_def] at hci
  have hre : Real.sqrt γ * σ ≤ z.re :=
    sub_nonneg.mp (nonneg_of_mul_nonneg_left ((abs_nonneg z.im).trans hci) (mpskAngle_tan_pos hM))
  have hthresh : 0 ≤ Real.sqrt γ * σ := mul_nonneg (Real.sqrt_nonneg γ) hσ
  have hsq : γ * σ ^ 2 ≤ z.re ^ 2 := by
    calc γ * σ ^ 2 = (Real.sqrt γ * σ) ^ 2 := by rw [mul_pow, Real.sq_sqrt hγ]
      _ ≤ z.re ^ 2 := (sq_le_sq₀ hthresh (hthresh.trans hre)).mpr hre
  have hnorm : z.re ^ 2 ≤ ‖z‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, ← sq, ← sq]; linarith [sq_nonneg z.im]
  exact ⟨hre, hsq.trans hnorm⟩

end CiConeGeometry

/-! ### 2. Real-Valued Lifting and Exact Dual-Norm SOCP Equivalence -/

section RealLiftingSocp

/-- Real-valued lifting `f̂ = [h^R; h^I] ∈ ℝ^(2n)` of a complex channel vector `h ∈ ℂ^n`. -/
def liftChannelReal {n : ℕ} (h : EuclideanSpace ℂ (Fin n)) : EuclideanSpace ℝ (Fin (2 * n)) :=
  WithLp.toLp 2 fun idx : Fin (2 * n) ↦
    if idx.divNat = 0 then (h idx.modNat).re else (h idx.modNat).im

theorem liftChannelReal_def {n : ℕ} (h : EuclideanSpace ℂ (Fin n)) :
    liftChannelReal h = WithLp.toLp 2 (fun idx : Fin (2 * n) ↦
      if idx.divNat = 0 then (h idx.modNat).re else (h idx.modNat).im) := rfl

@[simp]
theorem liftChannelReal_apply {n : ℕ} (h : EuclideanSpace ℂ (Fin n)) (idx : Fin (2 * n)) :
    liftChannelReal h idx = if idx.divNat = 0 then (h idx.modNat).re else (h idx.modNat).im := rfl

/-- Real-valued lifting `x̂ = [x^I; x^R] ∈ ℝ^(2n)` for imaginary-part inner products. -/
def liftTxImRe {n : ℕ} (x : EuclideanSpace ℂ (Fin n)) : EuclideanSpace ℝ (Fin (2 * n)) :=
  WithLp.toLp 2 fun idx : Fin (2 * n) ↦
    if idx.divNat = 0 then (x idx.modNat).im else (x idx.modNat).re

theorem liftTxImRe_def {n : ℕ} (x : EuclideanSpace ℂ (Fin n)) :
    liftTxImRe x = WithLp.toLp 2 (fun idx : Fin (2 * n) ↦
      if idx.divNat = 0 then (x idx.modNat).im else (x idx.modNat).re) := rfl

@[simp]
theorem liftTxImRe_apply {n : ℕ} (x : EuclideanSpace ℂ (Fin n)) (idx : Fin (2 * n)) :
    liftTxImRe x idx = if idx.divNat = 0 then (x idx.modNat).im else (x idx.modNat).re := rfl

/-- Real-valued lifting `x̂' = [x^R; -x^I] ∈ ℝ^(2n)` for real-part inner products. -/
def liftTxReNegIm {n : ℕ} (x : EuclideanSpace ℂ (Fin n)) : EuclideanSpace ℝ (Fin (2 * n)) :=
  WithLp.toLp 2 fun idx : Fin (2 * n) ↦
    if idx.divNat = 0 then (x idx.modNat).re else -(x idx.modNat).im

theorem liftTxReNegIm_def {n : ℕ} (x : EuclideanSpace ℂ (Fin n)) :
    liftTxReNegIm x = WithLp.toLp 2 (fun idx : Fin (2 * n) ↦
      if idx.divNat = 0 then (x idx.modNat).re else -(x idx.modNat).im) := rfl

@[simp]
theorem liftTxReNegIm_apply {n : ℕ} (x : EuclideanSpace ℂ (Fin n)) (idx : Fin (2 * n)) :
    liftTxReNegIm x idx =
      if idx.divNat = 0 then (x idx.modNat).re else -(x idx.modNat).im := rfl

private lemma liftChannelReal_add {n : ℕ} (h e : EuclideanSpace ℂ (Fin n)) :
    liftChannelReal (h + e) = liftChannelReal h + liftChannelReal e := by
  ext idx; by_cases h0 : idx.divNat = 0 <;> simp [h0]

private lemma liftTxImRe_smul {n : ℕ} (a : ℝ) (x : EuclideanSpace ℂ (Fin n)) :
    liftTxImRe (a • x) = a • liftTxImRe x := by
  ext idx; by_cases h0 : idx.divNat = 0 <;> simp [h0]

private lemma liftTxImRe_add {n : ℕ} (x₁ x₂ : EuclideanSpace ℂ (Fin n)) :
    liftTxImRe (x₁ + x₂) = liftTxImRe x₁ + liftTxImRe x₂ := by
  ext idx; by_cases h0 : idx.divNat = 0 <;> simp [h0]

private lemma liftTxReNegIm_smul {n : ℕ} (a : ℝ) (x : EuclideanSpace ℂ (Fin n)) :
    liftTxReNegIm (a • x) = a • liftTxReNegIm x := by
  ext idx; by_cases h0 : idx.divNat = 0 <;> simp [h0]

private lemma liftTxReNegIm_add {n : ℕ} (x₁ x₂ : EuclideanSpace ℂ (Fin n)) :
    liftTxReNegIm (x₁ + x₂) = liftTxReNegIm x₁ + liftTxReNegIm x₂ := by
  ext idx; by_cases h0 : idx.divNat = 0 <;> simp [h0, add_comm]

private lemma sum_fin_two_mul {n : ℕ} (f : Fin (2 * n) → ℝ) :
    ∑ idx : Fin (2 * n), f idx =
      (∑ i : Fin n, f (finProdFinEquiv (0, i))) + (∑ i : Fin n, f (finProdFinEquiv (1, i))) := by
  rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type, Fin.sum_univ_two]

private lemma finProdFinEquiv_divNat {m n : ℕ} (a : Fin m) (b : Fin n) :
    (finProdFinEquiv (a, b)).divNat = a :=
  congrArg Prod.fst (finProdFinEquiv.symm_apply_apply (a, b))

private lemma finProdFinEquiv_modNat {m n : ℕ} (a : Fin m) (b : Fin n) :
    (finProdFinEquiv (a, b)).modNat = b :=
  congrArg Prod.snd (finProdFinEquiv.symm_apply_apply (a, b))

/-- Real inner-product representation of `Im(hᵀ x)`: `Im(hᵀ x) = ⟪f̂, x̂⟫_ℝ` (Eq. (50)). -/
theorem im_vecTransposeMul_eq_inner {n : ℕ} (h x : EuclideanSpace ℂ (Fin n)) :
    Complex.im (vecTransposeMul h x) = ⟪liftChannelReal h, liftTxImRe x⟫_ℝ := by
  rw [PiLp.inner_apply, sum_fin_two_mul]
  simp only [RCLike.inner_apply, conj_trivial, liftChannelReal_apply, liftTxImRe_apply,
    finProdFinEquiv_divNat, finProdFinEquiv_modNat, Fin.isValue, ↓reduceIte, one_ne_zero]
  rw [vecTransposeMul_def, Complex.im_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [Complex.mul_im]; ring

/-- Real inner-product representation of `Re(hᵀ x)`: `Re(hᵀ x) = ⟪f̂, x̂'⟫_ℝ` (Eq. (51)). -/
theorem re_vecTransposeMul_eq_inner {n : ℕ} (h x : EuclideanSpace ℂ (Fin n)) :
    Complex.re (vecTransposeMul h x) = ⟪liftChannelReal h, liftTxReNegIm x⟫_ℝ := by
  rw [PiLp.inner_apply, sum_fin_two_mul]
  simp only [RCLike.inner_apply, conj_trivial, liftChannelReal_apply, liftTxReNegIm_apply,
    finProdFinEquiv_divNat, finProdFinEquiv_modNat, Fin.isValue, ↓reduceIte, one_ne_zero]
  rw [vecTransposeMul_def, Complex.re_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [Complex.mul_re]; ring

/-- Isometry of real-valued channel lifting: `‖f̂‖ = ‖h‖`. -/
theorem norm_liftChannelReal_eq {n : ℕ} (h : EuclideanSpace ℂ (Fin n)) :
    ‖liftChannelReal h‖ = ‖h‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),
    EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, sum_fin_two_mul]
  simp only [Real.norm_eq_abs, sq_abs, liftChannelReal_apply, finProdFinEquiv_divNat,
    finProdFinEquiv_modNat, Fin.isValue, ↓reduceIte, one_ne_zero]
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, ← sq, ← sq]

private def unliftChannelReal {n : ℕ} (u : EuclideanSpace ℝ (Fin (2 * n))) :
    EuclideanSpace ℂ (Fin n) :=
  WithLp.toLp 2 fun i : Fin n ↦ ⟨u (finProdFinEquiv (0, i)), u (finProdFinEquiv (1, i))⟩

private lemma liftChannelReal_unliftChannelReal {n : ℕ} (u : EuclideanSpace ℝ (Fin (2 * n))) :
    liftChannelReal (unliftChannelReal u) = u := by
  ext idx; rcases finProdFinEquiv.surjective idx with ⟨⟨a, b⟩, rfl⟩
  fin_cases a <;> simp [unliftChannelReal, finProdFinEquiv_divNat, finProdFinEquiv_modNat]

private lemma dual_norm_ball_iff {n : ℕ} {r : ℝ} (hr : 0 ≤ r)
    (c : ℝ) (v : EuclideanSpace ℝ (Fin (2 * n))) :
    (∀ e ∈ csiBall n r, c + ⟪liftChannelReal e, v⟫_ℝ ≤ 0) ↔ c + r * ‖v‖ ≤ 0 := by
  refine ⟨fun h ↦ ?_, fun h e he ↦ ?_⟩
  · by_cases hv : v = 0
    · subst hv; simpa using h 0 (zero_mem_csiBall n r)
    · have hvpos : 0 < ‖v‖ := norm_pos_iff.mpr hv
      let e : EuclideanSpace ℂ (Fin n) := unliftChannelReal ((r / ‖v‖) • v)
      have he_mem : e ∈ csiBall n r := by
        rw [mem_csiBall_iff_norm_le hr, ← norm_liftChannelReal_eq,
          liftChannelReal_unliftChannelReal, norm_smul,
          Real.norm_of_nonneg (div_nonneg hr hvpos.le), div_mul_cancel₀ r hvpos.ne']
      have hinner : ⟪liftChannelReal e, v⟫_ℝ = r * ‖v‖ := by
        rw [liftChannelReal_unliftChannelReal, real_inner_smul_left,
          real_inner_self_eq_norm_sq, sq, ← mul_assoc, div_mul_cancel₀ r hvpos.ne']
      have he := h e he_mem
      rwa [hinner] at he
  · rw [mem_csiBall_iff_norm_le hr, ← norm_liftChannelReal_eq] at he
    have hcs : ⟪liftChannelReal e, v⟫_ℝ ≤ r * ‖v‖ :=
      (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right he (norm_nonneg v))
    linarith

/-- Second-order cone (SOCP) reformulation of worst-case constructive interference over a
spherical CSI ball of radius `r` (Eqs. (52)–(53)). -/
def socpCiCond {n : ℕ} (h x : EuclideanSpace ℂ (Fin n)) (r thresh tanPsi : ℝ) : Prop :=
  (⟪liftChannelReal h, liftTxImRe x - tanPsi • liftTxReNegIm x⟫_ℝ +
      thresh * tanPsi + r * ‖liftTxImRe x - tanPsi • liftTxReNegIm x‖ ≤ 0) ∧
    (⟪liftChannelReal h, -liftTxImRe x - tanPsi • liftTxReNegIm x⟫_ℝ +
      thresh * tanPsi + r * ‖liftTxImRe x + tanPsi • liftTxReNegIm x‖ ≤ 0)

theorem socpCiCond_def {n : ℕ} (h x : EuclideanSpace ℂ (Fin n)) (r thresh tanPsi : ℝ) :
    socpCiCond h x r thresh tanPsi =
      ((⟪liftChannelReal h, liftTxImRe x - tanPsi • liftTxReNegIm x⟫_ℝ +
          thresh * tanPsi + r * ‖liftTxImRe x - tanPsi • liftTxReNegIm x‖ ≤ 0) ∧
        (⟪liftChannelReal h, -liftTxImRe x - tanPsi • liftTxReNegIm x⟫_ℝ +
          thresh * tanPsi + r * ‖liftTxImRe x + tanPsi • liftTxReNegIm x‖ ≤ 0)) := rfl

/-- Exact dual-norm second-order cone (SOCP) equivalence for worst-case constructive
interference constraints over spherical CSI uncertainty balls (Eqs. (49a)–(53)). -/
theorem robustCi_iff_socp {n : ℕ} (h x : EuclideanSpace ℂ (Fin n))
    {r : ℝ} (hr : 0 ≤ r) (thresh tanPsi : ℝ) :
    (∀ e ∈ csiBall n r,
      |Complex.im (vecTransposeMul (h + e) x)| ≤
        (Complex.re (vecTransposeMul (h + e) x) - thresh) * tanPsi) ↔
    (⟪liftChannelReal h, liftTxImRe x - tanPsi • liftTxReNegIm x⟫_ℝ +
        thresh * tanPsi + r * ‖liftTxImRe x - tanPsi • liftTxReNegIm x‖ ≤ 0) ∧
      (⟪liftChannelReal h, -liftTxImRe x - tanPsi • liftTxReNegIm x⟫_ℝ +
        thresh * tanPsi + r * ‖liftTxImRe x + tanPsi • liftTxReNegIm x‖ ≤ 0) := by
  let f := liftChannelReal h; let x1 := liftTxImRe x; let x2 := liftTxReNegIm x
  have hpoint (e : EuclideanSpace ℂ (Fin n)) :
      (|Complex.im (vecTransposeMul (h + e) x)| ≤
        (Complex.re (vecTransposeMul (h + e) x) - thresh) * tanPsi) ↔
      ((⟪f, x1 - tanPsi • x2⟫_ℝ + thresh * tanPsi + ⟪liftChannelReal e, x1 - tanPsi • x2⟫_ℝ ≤ 0) ∧
        (⟪f, -x1 - tanPsi • x2⟫_ℝ + thresh * tanPsi +
          ⟪liftChannelReal e, -x1 - tanPsi • x2⟫_ℝ ≤ 0)) := by
    rw [← inCiCone_def, inCiCone_iff_abs_le (vecTransposeMul (h + e) x) thresh tanPsi,
      im_vecTransposeMul_eq_inner, re_vecTransposeMul_eq_inner, liftChannelReal_add]
    simp only [inner_add_left, inner_sub_right, inner_neg_right, inner_smul_right, f, x1, x2]
    exact ⟨fun ⟨ha, hb⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨ha, hb⟩ ↦ ⟨by linarith, by linarith⟩⟩
  simp_rw [hpoint, forall_and]
  have hnorm : ‖-x1 - tanPsi • x2‖ = ‖x1 + tanPsi • x2‖ := by rw [← norm_neg]; congr 1; abel
  rw [dual_norm_ball_iff hr _ (x1 - tanPsi • x2), dual_norm_ball_iff hr _ (-x1 - tanPsi • x2),
    hnorm]

/-- Exact dual-norm equivalence for worst-case inter-cell interference constraints over
spherical CSI uncertainty balls (Eqs. (54)–(56)). -/
theorem robustIci_iff_socp {n : ℕ} (h x : EuclideanSpace ℂ (Fin n))
    {r : ℝ} (hr : 0 ≤ r) (B : ℝ) :
    (∀ e ∈ csiBall n r, ‖vecTransposeMul (h + e) x‖ ≤ B) ↔
      ‖vecTransposeMul h x‖ + r * ‖x‖ ≤ B := by
  refine ⟨fun hball ↦ ?_, fun hle e he ↦ ?_⟩
  · by_cases hx : x = 0
    · subst hx; simpa using hball 0 (zero_mem_csiBall n r)
    · have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
      let u0 : EuclideanSpace ℂ (Fin n) :=
        WithLp.toLp 2 fun i : Fin n ↦ ((1 / ‖x‖ : ℝ) : ℂ) * star (x i)
      have hu0_mul : vecTransposeMul u0 x = (‖x‖ : ℂ) := by
        rw [vecTransposeMul_def]
        have hsum : (∑ i : Fin n, ((1 / ‖x‖ : ℝ) : ℂ) * star (x i) * x i) =
            ((1 / ‖x‖ : ℝ) : ℂ) * ∑ i : Fin n, ((‖x i‖ ^ 2 : ℝ) : ℂ) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [mul_assoc, Complex.star_def, Complex.conj_mul']; norm_cast
        simp only [u0]; rw [hsum, ← Complex.ofReal_sum, ← EuclideanSpace.norm_sq_eq]
        norm_cast; rw [sq, ← mul_assoc, one_div_mul_cancel hxpos.ne', one_mul]
      have hu0_norm : ‖u0‖ = 1 := by
        rw [← sq_eq_sq₀ (norm_nonneg u0) zero_le_one, EuclideanSpace.norm_sq_eq]
        have hsum : (∑ i : Fin n, ‖((1 / ‖x‖ : ℝ) : ℂ) * star (x i)‖ ^ 2) =
            (1 / ‖x‖) ^ 2 * ∑ i : Fin n, ‖x i‖ ^ 2 := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [norm_mul, Complex.norm_of_nonneg (one_div_nonneg.mpr hxpos.le), norm_star, mul_pow]
        simp only [u0]
        rw [hsum, ← EuclideanSpace.norm_sq_eq, ← mul_pow, one_div_mul_cancel hxpos.ne', one_pow]
      let s : ℂ := vecTransposeMul h x
      let phase : ℂ := if s = 0 then 1 else s / (‖s‖ : ℂ)
      have hphase_norm : ‖phase‖ = 1 := by by_cases hs : s = 0 <;> simp [phase, hs]
      let e : EuclideanSpace ℂ (Fin n) := (r : ℂ) • phase • u0
      have he_mem : e ∈ csiBall n r := by
        rw [mem_csiBall_iff_norm_le hr, norm_smul, norm_smul, Complex.norm_of_nonneg hr,
          hphase_norm, hu0_norm, mul_one, mul_one]
      have hval : vecTransposeMul (h + e) x = s + phase * ((r * ‖x‖ : ℝ) : ℂ) := by
        rw [vecTransposeMul_add_left]; simp only [e, vecTransposeMul_smul_left, hu0_mul, s]
        push_cast; ring
      have hnorm_val : ‖vecTransposeMul (h + e) x‖ = ‖vecTransposeMul h x‖ + r * ‖x‖ := by
        rw [hval]
        by_cases hs : s = 0
        · simp [phase, hs, abs_of_nonneg hr, s]
        · have hspos : 0 < ‖s‖ := norm_pos_iff.mpr hs
          have hfactor : s + (s / (‖s‖ : ℂ)) * ((r * ‖x‖ : ℝ) : ℂ) =
              s * ((1 + r * ‖x‖ / ‖s‖ : ℝ) : ℂ) := by push_cast; field_simp [hspos.ne']
          have hnonneg : 0 ≤ 1 + r * ‖x‖ / ‖s‖ :=
            add_nonneg zero_le_one (div_nonneg (mul_nonneg hr hxpos.le) hspos.le)
          simp only [phase, hs, ↓reduceIte, hfactor, norm_mul, Complex.norm_of_nonneg hnonneg, s]
          rw [mul_add, mul_one, mul_div_cancel₀ _ hspos.ne']
      have hb := hball e he_mem; rwa [hnorm_val] at hb
  · rw [mem_csiBall_iff_norm_le hr] at he
    calc
      ‖vecTransposeMul (h + e) x‖
        = ‖vecTransposeMul h x + vecTransposeMul e x‖ := by rw [vecTransposeMul_add_left]
      _ ≤ ‖vecTransposeMul h x‖ + ‖vecTransposeMul e x‖ := norm_add_le _ _
      _ ≤ ‖vecTransposeMul h x‖ + ‖e‖ * ‖x‖ := add_le_add_right (norm_vecTransposeMul_le e x) _
      _ ≤ ‖vecTransposeMul h x‖ + r * ‖x‖ :=
          add_le_add_right (mul_le_mul_of_nonneg_right he (norm_nonneg x)) _
      _ ≤ B := hle

end RealLiftingSocp

/-! ### 3. CBF-SLP and CoMP-SLP Formulations, SDR Upper Bounds, and Convexity -/

section CbfAndCompSlp

/-- Sample transmit covariance matrix `R_X = (1 / L) ∑_{s=1}^L R_{X_s}` over `L` symbol slots. -/
noncomputable def slpSampleCov {N L : ℕ} (R : Fin L → Matrix (Fin N) (Fin N) ℂ) :
    Matrix (Fin N) (Fin N) ℂ :=
  ((1 : ℂ) / (L : ℂ)) • ∑ s : Fin L, R s

theorem slpSampleCov_def {N L : ℕ} (R : Fin L → Matrix (Fin N) (Fin N) ℂ) :
    slpSampleCov R = ((1 : ℂ) / (L : ℂ)) • ∑ s : Fin L, R s := rfl

theorem slpSampleCov_posSemidef {N L : ℕ} {R : Fin L → Matrix (Fin N) (Fin N) ℂ}
    (hR : ∀ s, (R s).PosSemidef) : (slpSampleCov R).PosSemidef := by
  have hsum : (∑ s : Fin L, R s).PosSemidef := Matrix.posSemidef_sum Finset.univ fun s _ ↦ hR s
  have hsmul : slpSampleCov R = ((1 / (L : ℝ) : ℝ)) • ∑ s : Fin L, R s := by
    ext i j; simp [slpSampleCov, Complex.real_smul]
  rw [hsmul]
  exact hsum.smul (one_div_nonneg.mpr (Nat.cast_nonneg L))

private lemma slpSampleCov_comb {N L : ℕ} (a b : ℝ)
    (R₁ R₂ : Fin L → Matrix (Fin N) (Fin N) ℂ) :
    slpSampleCov (fun s ↦ (a : ℂ) • R₁ s + (b : ℂ) • R₂ s) =
      (a : ℂ) • slpSampleCov R₁ + (b : ℂ) • slpSampleCov R₂ := by
  simp only [slpSampleCov, Finset.sum_add_distrib, ← Finset.smul_sum, smul_add]
  congr 1 <;> rw [smul_comm]

/-- Inter-cell target sensing leakage power `v_{mn}ᵀ ((1/L) ∑_s R_{X_{ms}}) v_{mn}*` in CBF-SLP
mode (Eq. (48b)). -/
noncomputable def cbfSlpLeakage {Ntx L : ℕ} (v : Fin Ntx → ℂ)
    (R : Fin L → Matrix (Fin Ntx) (Fin Ntx) ℂ) : ℝ :=
  Complex.re (conjQuadForm (star v) (slpSampleCov R) (star v))

theorem cbfSlpLeakage_def {Ntx L : ℕ} (v : Fin Ntx → ℂ)
    (R : Fin L → Matrix (Fin Ntx) (Fin Ntx) ℂ) :
    cbfSlpLeakage v R = Complex.re (conjQuadForm (star v) (slpSampleCov R) (star v)) := rfl

private lemma conjQuadForm_comb {n : ℕ} (u : Fin n → ℂ) (a b : ℂ)
    (M₁ M₂ : Matrix (Fin n) (Fin n) ℂ) :
    conjQuadForm u (a • M₁ + b • M₂) u = a * conjQuadForm u M₁ u + b * conjQuadForm u M₂ u := by
  simp only [conjQuadForm_eq_sum, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

private lemma cbfSlpLeakage_comb {Ntx L : ℕ} (v : Fin Ntx → ℂ) (a b : ℝ)
    (R₁ R₂ : Fin L → Matrix (Fin Ntx) (Fin Ntx) ℂ) :
    cbfSlpLeakage v (fun s ↦ (a : ℂ) • R₁ s + (b : ℂ) • R₂ s) =
      a * cbfSlpLeakage v R₁ + b * cbfSlpLeakage v R₂ := by
  simp only [cbfSlpLeakage_def, slpSampleCov_comb, conjQuadForm_comb, Complex.add_re,
    Complex.re_ofReal_mul]

/-- Average per-BS transmit power `(1 / L) tr(∑_s R_{X_{ms}})` in CBF-SLP mode (Eq. (48c)). -/
noncomputable def cbfSlpPower {Ntx L : ℕ} (R : Fin L → Matrix (Fin Ntx) (Fin Ntx) ℂ) : ℝ :=
  Complex.re (slpSampleCov R).trace

theorem cbfSlpPower_def {Ntx L : ℕ} (R : Fin L → Matrix (Fin Ntx) (Fin Ntx) ℂ) :
    cbfSlpPower R = Complex.re (slpSampleCov R).trace := rfl

private lemma cbfSlpPower_comb {Ntx L : ℕ} (a b : ℝ)
    (R₁ R₂ : Fin L → Matrix (Fin Ntx) (Fin Ntx) ℂ) :
    cbfSlpPower (fun s ↦ (a : ℂ) • R₁ s + (b : ℂ) • R₂ s) =
      a * cbfSlpPower R₁ + b * cbfSlpPower R₂ := by
  simp only [cbfSlpPower_def, slpSampleCov_comb, Matrix.trace_add, Matrix.trace_smul,
    smul_eq_mul, Complex.add_re, Complex.re_ofReal_mul]

/-- Average per-BS transmit power `(1 / L) tr(D_m (∑_s R_{X_s}) D_mᴴ)` for BS `m` in CoMP-SLP
mode (Eq. (62d)). -/
noncomputable def compSlpPower {J Ntx L : ℕ} (m : Fin J)
    (R : Fin L → Matrix (Fin (J * Ntx)) (Fin (J * Ntx)) ℂ) : ℝ :=
  Complex.re (blockSelect J Ntx m * slpSampleCov R * (blockSelect J Ntx m)ᴴ).trace

theorem compSlpPower_def {J Ntx L : ℕ} (m : Fin J)
    (R : Fin L → Matrix (Fin (J * Ntx)) (Fin (J * Ntx)) ℂ) :
    compSlpPower m R =
      Complex.re (blockSelect J Ntx m * slpSampleCov R * (blockSelect J Ntx m)ᴴ).trace := rfl

private lemma compSlpPower_comb {J Ntx L : ℕ} (m : Fin J) (a b : ℝ)
    (R₁ R₂ : Fin L → Matrix (Fin (J * Ntx)) (Fin (J * Ntx)) ℂ) :
    compSlpPower m (fun s ↦ (a : ℂ) • R₁ s + (b : ℂ) • R₂ s) =
      a * compSlpPower m R₁ + b * compSlpPower m R₂ := by
  simp only [compSlpPower_def, slpSampleCov_comb, Matrix.mul_add, Matrix.add_mul,
    Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_add, Matrix.trace_smul, smul_eq_mul,
    Complex.add_re, Complex.re_ofReal_mul]

/-- Schur-complement block matrix `[[R, x], [xᴴ, 1]] ∈ ℂ^((N+1) × (N+1))` for the SDR
relaxation `R ⪰ x xᴴ` (Eqs. (48d), (62c)). -/
def schurRankOneMatrix {N : ℕ} (R : Matrix (Fin N) (Fin N) ℂ)
    (x : EuclideanSpace ℂ (Fin N)) : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ :=
  Matrix.of fun i j ↦
    if hi : i.1 < N then
      if hj : j.1 < N then R ⟨i.1, hi⟩ ⟨j.1, hj⟩ else x ⟨i.1, hi⟩
    else
      if hj : j.1 < N then star (x ⟨j.1, hj⟩) else 1

theorem schurRankOneMatrix_def {N : ℕ} (R : Matrix (Fin N) (Fin N) ℂ)
    (x : EuclideanSpace ℂ (Fin N)) :
    schurRankOneMatrix R x = Matrix.of fun i j ↦
      if hi : i.1 < N then
        if hj : j.1 < N then R ⟨i.1, hi⟩ ⟨j.1, hj⟩ else x ⟨i.1, hi⟩
      else
        if hj : j.1 < N then star (x ⟨j.1, hj⟩) else 1 := rfl

/-- Rank-one Schur matrix `[[x xᴴ, x], [xᴴ, 1]]` is positive semidefinite for all `x ∈ ℂ^N`. -/
theorem schurRankOneMatrix_posSemidef {N : ℕ} (x : EuclideanSpace ℂ (Fin N)) :
    (schurRankOneMatrix (vecMulVec x.ofLp (star x.ofLp)) x).PosSemidef := by
  let v : Fin (N + 1) → ℂ := fun i ↦ if hi : i.1 < N then x ⟨i.1, hi⟩ else 1
  have heq : schurRankOneMatrix (vecMulVec x.ofLp (star x.ofLp)) x = vecMulVec v (star v) := by
    ext i j; by_cases hi : i.1 < N <;> by_cases hj : j.1 < N <;>
      simp [schurRankOneMatrix, vecMulVec_apply, v, hi, hj]
  rw [heq]; exact Matrix.posSemidef_vecMulVec_self_star v

private lemma schurRankOneMatrix_comb {N : ℕ} {a b : ℝ} (hab : a + b = 1)
    (R₁ R₂ : Matrix (Fin N) (Fin N) ℂ) (x₁ x₂ : EuclideanSpace ℂ (Fin N)) :
    schurRankOneMatrix ((a : ℂ) • R₁ + (b : ℂ) • R₂) (a • x₁ + b • x₂) =
      a • schurRankOneMatrix R₁ x₁ + b • schurRankOneMatrix R₂ x₂ := by
  have h1 : (a : ℂ) * 1 + (b : ℂ) * 1 = 1 := by simp only [mul_one]; exact_mod_cast hab
  ext i j
  by_cases hi : i.1 < N <;> by_cases hj : j.1 < N <;>
    simp only [schurRankOneMatrix, hi, hj, ↓reduceDIte, Matrix.add_apply, Matrix.smul_apply,
      Matrix.of_apply, PiLp.add_apply, PiLp.smul_apply, Complex.real_smul, Complex.coe_smul,
      star_add, star_mul', Complex.star_def, Complex.conj_ofReal, h1]

private lemma posSemidef_of_schurRankOneMatrix {N : ℕ} {R : Matrix (Fin N) (Fin N) ℂ}
    {x : EuclideanSpace ℂ (Fin N)} (h : (schurRankOneMatrix R x).PosSemidef) : R.PosSemidef := by
  have hsub : R = (schurRankOneMatrix R x).submatrix Fin.castSucc Fin.castSucc := by
    ext i j; simp [schurRankOneMatrix, i.isLt, j.isLt]
  rw [hsub]; exact h.submatrix Fin.castSucc

private lemma sub_vecMulVec_posSemidef_of_schurRankOneMatrix {N : ℕ}
    {R : Matrix (Fin N) (Fin N) ℂ} {x : EuclideanSpace ℂ (Fin N)}
    (h : (schurRankOneMatrix R x).PosSemidef) :
    (R - vecMulVec x.ofLp (star x.ofLp)).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ((posSemidef_of_schurRankOneMatrix h).1.sub
    (Matrix.posSemidef_vecMulVec_self_star x.ofLp).1) fun u ↦ ?_
  let s : ℂ := star x.ofLp ⬝ᵥ u
  let w : Fin (N + 1) → ℂ := fun i ↦ if hi : i.1 < N then u ⟨i.1, hi⟩ else -s
  have hw := h.dotProduct_mulVec_nonneg w
  have hmulVec (i : Fin (N + 1)) : (schurRankOneMatrix R x *ᵥ w) i =
      if hi : i.1 < N then (R *ᵥ u) ⟨i.1, hi⟩ + x ⟨i.1, hi⟩ * (-s) else 0 := by
    rw [Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc]
    by_cases hi : i.1 < N
    · simp only [hi, ↓reduceDIte, Fin.val_castSucc, Fin.isLt, Fin.val_last, lt_self_iff_false,
        schurRankOneMatrix, Matrix.of_apply, w, Matrix.mulVec, dotProduct]
    · have hs_eq : (∑ j : Fin N, star (x j) * u j) = s := rfl
      simp only [hi, ↓reduceDIte, Fin.val_castSucc, Fin.isLt, Fin.val_last, lt_self_iff_false,
        schurRankOneMatrix, Matrix.of_apply, w, hs_eq]
      ring
  have hstar : star s = star u ⬝ᵥ x.ofLp := by
    simp only [s, dotProduct, star_sum, star_mul', Pi.star_apply, star_star, mul_comm]
  have heq : star w ⬝ᵥ (schurRankOneMatrix R x *ᵥ w) =
      star u ⬝ᵥ ((R - vecMulVec x.ofLp (star x.ofLp)) *ᵥ u) := by
    rw [dotProduct, Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.isLt, ↓reduceDIte, Fin.val_last, lt_self_iff_false,
      Pi.star_apply, w, hmulVec, mul_zero, add_zero]
    have hdot_ux : (∑ i : Fin N, star (u i) * (x i * -s)) = -(star s * s) := by
      rw [hstar, dotProduct, Finset.sum_mul, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by simp only [Pi.star_apply]; ring
    have hsub_eq : star u ⬝ᵥ ((R - vecMulVec x.ofLp (star x.ofLp)) *ᵥ u) =
        (∑ i : Fin N, star (u i) * (R *ᵥ u) i) - star s * s := by
      have hvm : vecMulVec x.ofLp (star x.ofLp) *ᵥ u = s • x.ofLp := by
        ext i; simp only [Matrix.mulVec, dotProduct, vecMulVec_apply, Pi.smul_apply, smul_eq_mul,
          s, Finset.sum_mul]
        exact Finset.sum_congr rfl fun j _ ↦ by ring
      rw [Matrix.sub_mulVec, dotProduct_sub, hvm, dotProduct_smul, smul_eq_mul, hstar, mul_comm]
      rfl
    simp_rw [mul_add, Finset.sum_add_distrib, hdot_ux, hsub_eq, sub_eq_add_neg]
  rwa [← heq]

/-- Weighted multi-objective utility `(-t₁ * ρ) / nfR + ((1 - ρ) * γ') / nfC` for SLP
problems `(P3)`, `(P3.A)`, and `(P4)` (Eqs. (48), (62)). -/
noncomputable def slpObjective (ρ nfR nfC t1 γ' : ℝ) : ℝ :=
  (-t1 * ρ) / nfR + ((1 - ρ) * γ') / nfC

theorem slpObjective_def (ρ nfR nfC t1 γ' : ℝ) :
    slpObjective ρ nfR nfC t1 γ' = (-t1 * ρ) / nfR + ((1 - ρ) * γ') / nfC := rfl

/-- Joint concavity of the SLP objective `slpObjective` in `(t₁, γ')`. -/
theorem concaveOn_slpObjective (ρ nfR nfC : ℝ) {s : Set (ℝ × ℝ)} (hs : Convex ℝ s) :
    ConcaveOn ℝ s (fun p : ℝ × ℝ ↦ slpObjective ρ nfR nfC p.1 p.2) := by
  refine ⟨hs, fun p₁ _ p₂ _ a b _ _ _ ↦ le_of_eq ?_⟩
  simp only [slpObjective_def, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add,
    smul_eq_mul]
  ring

/-- Normalized weighted leakage-and-interference objective `P_leak / P_leak^max + I^2 / I_max`
for the CBF-SLP subproblem `(P3.B)` (Eq. (58)). -/
noncomputable def cbfP3BObjective (PleakVar IinterVar PleakMax Imax : ℝ) : ℝ :=
  PleakVar / PleakMax + IinterVar ^ 2 / Imax

theorem cbfP3BObjective_def (PleakVar IinterVar PleakMax Imax : ℝ) :
    cbfP3BObjective PleakVar IinterVar PleakMax Imax =
      PleakVar / PleakMax + IinterVar ^ 2 / Imax := rfl

/-- Joint convexity of the `(P3.B)` objective `cbfP3BObjective` in `(PleakVar, IinterVar)`
when `0 ≤ Imax`. -/
theorem convexOn_cbfP3BObjective (PleakMax : ℝ) {Imax : ℝ} (hImax : 0 ≤ Imax) :
    ConvexOn ℝ Set.univ (fun p : ℝ × ℝ ↦ cbfP3BObjective p.1 p.2 PleakMax Imax) := by
  refine ⟨convex_univ, fun p₁ _ p₂ _ a b ha hb hab ↦ ?_⟩
  change cbfP3BObjective (a * p₁.1 + b * p₂.1) (a * p₁.2 + b * p₂.2) PleakMax Imax ≤
    a * cbfP3BObjective p₁.1 p₁.2 PleakMax Imax +
      b * cbfP3BObjective p₂.1 p₂.2 PleakMax Imax
  have hlin : (a * p₁.1 + b * p₂.1) / PleakMax =
      a * (p₁.1 / PleakMax) + b * (p₂.1 / PleakMax) := by ring
  have hid : (a + b) * (a * p₁.2 ^ 2 + b * p₂.2 ^ 2) - (a * p₁.2 + b * p₂.2) ^ 2 =
      a * b * (p₁.2 - p₂.2) ^ 2 := by ring
  rw [hab, one_mul] at hid
  have hsq_nonneg : 0 ≤ a * p₁.2 ^ 2 + b * p₂.2 ^ 2 - (a * p₁.2 + b * p₂.2) ^ 2 := by
    rw [hid]; positivity
  have hdiff : a * (p₁.2 ^ 2 / Imax) + b * (p₂.2 ^ 2 / Imax) -
      (a * p₁.2 + b * p₂.2) ^ 2 / Imax =
      (1 / Imax) * (a * p₁.2 ^ 2 + b * p₂.2 ^ 2 - (a * p₁.2 + b * p₂.2) ^ 2) := by ring
  have hquad : (a * p₁.2 + b * p₂.2) ^ 2 / Imax ≤
      a * (p₁.2 ^ 2 / Imax) + b * (p₂.2 ^ 2 / Imax) := by
    linarith [mul_nonneg (one_div_nonneg.mpr hImax) hsq_nonneg]
  simp only [cbfP3BObjective_def]
  linarith

/-- Joint feasibility predicate for the robust CBF-SLP formulation `(P3)` (Eqs. (48a)–(49a)). -/
def CbfP3Feasible (J K Ntx Nrx L Mpsk : ℕ) (ch : CbfChannel J K Ntx)
    (φ : Fin J → Fin K → Fin L → ℝ) (σRSq : ℝ)
    (G : Fin J → Fin J → Matrix (Fin Nrx) (Fin Ntx) ℂ) (α : Fin J → ℂ)
    (a adot : Fin J → Fin Nrx → ℂ) (vSteer : Fin J → Fin J → Fin Ntx → ℂ)
    (vdot : Fin J → Fin Ntx → ℂ) (δ Pleak Pt : ℝ)
    (x : Fin J → Fin L → EuclideanSpace ℂ (Fin Ntx))
    (R : Fin J → Fin L → Matrix (Fin Ntx) (Fin Ntx) ℂ)
    (t : Fin J → Fin 3 → ℝ) (γ' : ℝ) : Prop :=
  0 ≤ γ' ∧
  (∀ m : Fin J, ∀ l : Fin 3, (schurLmi4 (cbfFimOfCov L
    (cbfNoiseCov L σRSq G (fun j ↦ slpSampleCov (R j)) m)⁻¹
    (α m) (a m) (adot m) (vSteer m m) (vdot m) (slpSampleCov (R m))) l (t m l)).PosSemidef) ∧
  (∀ m n : Fin J, cbfSlpLeakage (vSteer m n) (R m) ≤ Pleak) ∧
  (∀ m : Fin J, cbfSlpPower (R m) ≤ Pt) ∧
  (∀ m : Fin J, ∀ s : Fin L,
    (schurRankOneMatrix (R m s) (x m s)).PosSemidef ∧ (R m s).PosSemidef) ∧
  (∀ m : Fin J, ∀ k : Fin K, ∀ s : Fin L, ∀ e ∈ csiBall Ntx δ,
    inCiCone (vecTransposeMul (phaseRotateVec (-φ m k s) (ch.h m m k + e)) (x m s))
      (γ' * Real.sqrt (ch.sigmaCSq + ∑ n ∈ Finset.univ.erase m,
        ‖vecTransposeMul (phaseRotateVec (-φ n k s) (ch.h n m k + e)) (x n s)‖ ^ 2))
      (Real.tan (mpskAngle Mpsk)))

/-- Feasibility predicate for the convex SDR subproblem `(P3.A)` at BS `m` with fixed
neighboring covariances `Rother` and inter-cell interference bound `Iinter` (Eqs. (52)–(57a)). -/
def CbfP3ASdrFeasible (J K Ntx Nrx L Mpsk : ℕ) (m : Fin J) (ch : CbfChannel J K Ntx)
    (φ : Fin J → Fin K → Fin L → ℝ) (σRSq : ℝ)
    (G : Fin J → Fin J → Matrix (Fin Nrx) (Fin Ntx) ℂ) (α : Fin J → ℂ)
    (a adot : Fin J → Fin Nrx → ℂ) (vSteer : Fin J → Fin J → Fin Ntx → ℂ)
    (vdot : Fin J → Fin Ntx → ℂ) (Rother : Fin J → Matrix (Fin Ntx) (Fin Ntx) ℂ)
    (δ Iinter Pleak Pt : ℝ) (x : Fin L → EuclideanSpace ℂ (Fin Ntx))
    (R : Fin L → Matrix (Fin Ntx) (Fin Ntx) ℂ) (t : Fin 3 → ℝ) (γ' : ℝ) : Prop :=
  0 ≤ γ' ∧
  (∀ l : Fin 3, (schurLmi4 (cbfFimOfCov L (cbfNoiseCov L σRSq G Rother m)⁻¹
    (α m) (a m) (adot m) (vSteer m m) (vdot m) (slpSampleCov R)) l (t l)).PosSemidef) ∧
  (∀ n : Fin J, cbfSlpLeakage (vSteer m n) R ≤ Pleak) ∧ cbfSlpPower R ≤ Pt ∧
  (∀ s : Fin L, (schurRankOneMatrix (R s) (x s)).PosSemidef ∧ (R s).PosSemidef) ∧
  (∀ k : Fin K, ∀ s : Fin L, socpCiCond (phaseRotateVec (-φ m k s) (ch.h m m k)) (x s) δ
    (γ' * Real.sqrt (ch.sigmaCSq + Iinter ^ 2)) (Real.tan (mpskAngle Mpsk))) ∧
  (∀ n ∈ Finset.univ.erase m, ∀ k : Fin K, ∀ s : Fin L,
    ‖vecTransposeMul (phaseRotateVec (-φ m k s) (ch.h m n k)) (x s)‖ + δ * ‖x s‖ ≤
      Iinter / Real.sqrt ((J - 1 : ℕ) : ℝ))

/-- Rank-one restriction of `(P3.A)` where `R_{X_{ms}} = x_{ms} x_{ms}ᴴ` for every slot `s`. -/
def CbfP3ARankOneFeasible (J K Ntx Nrx L Mpsk : ℕ) (m : Fin J) (ch : CbfChannel J K Ntx)
    (φ : Fin J → Fin K → Fin L → ℝ) (σRSq : ℝ)
    (G : Fin J → Fin J → Matrix (Fin Nrx) (Fin Ntx) ℂ) (α : Fin J → ℂ)
    (a adot : Fin J → Fin Nrx → ℂ) (vSteer : Fin J → Fin J → Fin Ntx → ℂ)
    (vdot : Fin J → Fin Ntx → ℂ) (Rother : Fin J → Matrix (Fin Ntx) (Fin Ntx) ℂ)
    (δ Iinter Pleak Pt : ℝ) (x : Fin L → EuclideanSpace ℂ (Fin Ntx)) (t : Fin 3 → ℝ) (γ' : ℝ) :
    Prop :=
  let R : Fin L → Matrix (Fin Ntx) (Fin Ntx) ℂ := fun s ↦ vecMulVec (x s).ofLp (star (x s).ofLp)
  0 ≤ γ' ∧
  (∀ l : Fin 3, (schurLmi4 (cbfFimOfCov L (cbfNoiseCov L σRSq G Rother m)⁻¹
    (α m) (a m) (adot m) (vSteer m m) (vdot m) (slpSampleCov R)) l (t l)).PosSemidef) ∧
  (∀ n : Fin J, cbfSlpLeakage (vSteer m n) R ≤ Pleak) ∧ cbfSlpPower R ≤ Pt ∧
  (∀ k : Fin K, ∀ s : Fin L, socpCiCond (phaseRotateVec (-φ m k s) (ch.h m m k)) (x s) δ
    (γ' * Real.sqrt (ch.sigmaCSq + Iinter ^ 2)) (Real.tan (mpskAngle Mpsk))) ∧
  (∀ n ∈ Finset.univ.erase m, ∀ k : Fin K, ∀ s : Fin L,
    ‖vecTransposeMul (phaseRotateVec (-φ m k s) (ch.h m n k)) (x s)‖ + δ * ‖x s‖ ≤
      Iinter / Real.sqrt ((J - 1 : ℕ) : ℝ))

/-- Feasibility predicate for the alternating interference-minimization subproblem `(P3.B)` at
BS `m` with fixed target thresholds `tStar` and `γ'Star` (Eqs. (58a)–(58e)). -/
def CbfP3BSdrFeasible (J K Ntx Nrx L Mpsk : ℕ) (m : Fin J) (ch : CbfChannel J K Ntx)
    (φ : Fin J → Fin K → Fin L → ℝ) (σRSq : ℝ)
    (G : Fin J → Fin J → Matrix (Fin Nrx) (Fin Ntx) ℂ) (α : Fin J → ℂ)
    (a adot : Fin J → Fin Nrx → ℂ) (vSteer : Fin J → Fin J → Fin Ntx → ℂ)
    (vdot : Fin J → Fin Ntx → ℂ) (Rother : Fin J → Matrix (Fin Ntx) (Fin Ntx) ℂ)
    (tStar : Fin 3 → ℝ) (γ'Star δ Iinter Pt : ℝ) (x : Fin L → EuclideanSpace ℂ (Fin Ntx))
    (R : Fin L → Matrix (Fin Ntx) (Fin Ntx) ℂ) (PleakVar IinterVar : ℝ) : Prop :=
  (∀ l : Fin 3, (schurLmi4 (cbfFimOfCov L (cbfNoiseCov L σRSq G Rother m)⁻¹
    (α m) (a m) (adot m) (vSteer m m) (vdot m) (slpSampleCov R)) l (tStar l)).PosSemidef) ∧
  (∀ k : Fin K, ∀ s : Fin L, socpCiCond (phaseRotateVec (-φ m k s) (ch.h m m k)) (x s) δ
    (γ'Star * Real.sqrt (ch.sigmaCSq + Iinter ^ 2)) (Real.tan (mpskAngle Mpsk))) ∧
  (∀ n ∈ Finset.univ.erase m, ∀ k : Fin K, ∀ s : Fin L,
    ‖vecTransposeMul (phaseRotateVec (-φ m k s) (ch.h m n k)) (x s)‖ + δ * ‖x s‖ ≤
      IinterVar / Real.sqrt ((J - 1 : ℕ) : ℝ)) ∧
  IinterVar ≤ Iinter ∧ (∀ n : Fin J, cbfSlpLeakage (vSteer m n) R ≤ PleakVar) ∧
  cbfSlpPower R ≤ Pt ∧
  (∀ s : Fin L, (schurRankOneMatrix (R s) (x s)).PosSemidef ∧ (R s).PosSemidef)

/-- Rank-one restriction of `(P3.B)` where `R_{X_{ms}} = x_{ms} x_{ms}ᴴ` for every slot `s`. -/
def CbfP3BRankOneFeasible (J K Ntx Nrx L Mpsk : ℕ) (m : Fin J) (ch : CbfChannel J K Ntx)
    (φ : Fin J → Fin K → Fin L → ℝ) (σRSq : ℝ)
    (G : Fin J → Fin J → Matrix (Fin Nrx) (Fin Ntx) ℂ) (α : Fin J → ℂ)
    (a adot : Fin J → Fin Nrx → ℂ) (vSteer : Fin J → Fin J → Fin Ntx → ℂ)
    (vdot : Fin J → Fin Ntx → ℂ) (Rother : Fin J → Matrix (Fin Ntx) (Fin Ntx) ℂ)
    (tStar : Fin 3 → ℝ) (γ'Star δ Iinter Pt : ℝ) (x : Fin L → EuclideanSpace ℂ (Fin Ntx))
    (PleakVar IinterVar : ℝ) : Prop :=
  let R : Fin L → Matrix (Fin Ntx) (Fin Ntx) ℂ := fun s ↦ vecMulVec (x s).ofLp (star (x s).ofLp)
  (∀ l : Fin 3, (schurLmi4 (cbfFimOfCov L (cbfNoiseCov L σRSq G Rother m)⁻¹
    (α m) (a m) (adot m) (vSteer m m) (vdot m) (slpSampleCov R)) l (tStar l)).PosSemidef) ∧
  (∀ k : Fin K, ∀ s : Fin L, socpCiCond (phaseRotateVec (-φ m k s) (ch.h m m k)) (x s) δ
    (γ'Star * Real.sqrt (ch.sigmaCSq + Iinter ^ 2)) (Real.tan (mpskAngle Mpsk))) ∧
  (∀ n ∈ Finset.univ.erase m, ∀ k : Fin K, ∀ s : Fin L,
    ‖vecTransposeMul (phaseRotateVec (-φ m k s) (ch.h m n k)) (x s)‖ + δ * ‖x s‖ ≤
      IinterVar / Real.sqrt ((J - 1 : ℕ) : ℝ)) ∧
  IinterVar ≤ Iinter ∧ (∀ n : Fin J, cbfSlpLeakage (vSteer m n) R ≤ PleakVar) ∧
  cbfSlpPower R ≤ Pt

/-- Feasibility predicate for the CoMP-SLP SDR formulation `(P4)` using the repaired CoMP CSI
ball radius `√J * δ` (Eqs. (60)–(62e)). -/
def CompP4SdrFeasible (J K Ntx Nrx L Mpsk : ℕ) (ch : CompChannel J K Ntx)
    (φ : Fin (J * K) → Fin L → ℝ) (σRSq : ℝ) (α : Fin J → Fin J → ℂ)
    (a adot : Fin J → Fin Nrx → ℂ) (v : Fin J → Fin J → Fin Ntx → ℂ) (vdot : Fin J → Fin Ntx → ℂ)
    (δ Pt : ℝ) (x : Fin L → EuclideanSpace ℂ (Fin (J * Ntx)))
    (R : Fin L → Matrix (Fin (J * Ntx)) (Fin (J * Ntx)) ℂ) (t : Fin J → Fin 3 → ℝ) (f γ' : ℝ) :
    Prop :=
  0 ≤ γ' ∧
  (∀ m : Fin J, ∀ l : Fin 3, (schurLmi4 (compFimOfCov L m
    (compNoiseCov Nrx σRSq)⁻¹ (fun n ↦ α n m) (a m) (adot m) (fun n ↦ v n m) (vdot m)
    (slpSampleCov R)) l (t m l)).PosSemidef) ∧
  (∀ m : Fin J, t m 0 ≤ f) ∧
  (∀ s : Fin L, (schurRankOneMatrix (R s) (x s)).PosSemidef ∧ (R s).PosSemidef) ∧
  (∀ m : Fin J, compSlpPower m R ≤ Pt) ∧
  (∀ k : Fin (J * K), ∀ s : Fin L, socpCiCond (phaseRotateVec (-φ k s) (ch.h k)) (x s)
    (Real.sqrt (J : ℝ) * δ) (γ' * Real.sqrt ch.sigmaCSq) (Real.tan (mpskAngle Mpsk)))

/-- Rank-one restriction of `(P4)` where `R_{X_s} = x_s x_sᴴ` for every symbol slot `s`. -/
def CompP4RankOneFeasible (J K Ntx Nrx L Mpsk : ℕ) (ch : CompChannel J K Ntx)
    (φ : Fin (J * K) → Fin L → ℝ) (σRSq : ℝ) (α : Fin J → Fin J → ℂ)
    (a adot : Fin J → Fin Nrx → ℂ) (v : Fin J → Fin J → Fin Ntx → ℂ) (vdot : Fin J → Fin Ntx → ℂ)
    (δ Pt : ℝ) (x : Fin L → EuclideanSpace ℂ (Fin (J * Ntx))) (t : Fin J → Fin 3 → ℝ) (f γ' : ℝ) :
    Prop :=
  let R : Fin L → Matrix (Fin (J * Ntx)) (Fin (J * Ntx)) ℂ :=
    fun s ↦ vecMulVec (x s).ofLp (star (x s).ofLp)
  0 ≤ γ' ∧
  (∀ m : Fin J, ∀ l : Fin 3, (schurLmi4 (compFimOfCov L m
    (compNoiseCov Nrx σRSq)⁻¹ (fun n ↦ α n m) (a m) (adot m) (fun n ↦ v n m) (vdot m)
    (slpSampleCov R)) l (t m l)).PosSemidef) ∧
  (∀ m : Fin J, t m 0 ≤ f) ∧ (∀ m : Fin J, compSlpPower m R ≤ Pt) ∧
  (∀ k : Fin (J * K), ∀ s : Fin L, socpCiCond (phaseRotateVec (-φ k s) (ch.h k)) (x s)
    (Real.sqrt (J : ℝ) * δ) (γ' * Real.sqrt ch.sigmaCSq) (Real.tan (mpskAngle Mpsk)))

theorem CbfP3Feasible_def (J K Ntx Nrx L Mpsk : ℕ) (ch : CbfChannel J K Ntx)
    (φ : Fin J → Fin K → Fin L → ℝ) (σRSq : ℝ)
    (G : Fin J → Fin J → Matrix (Fin Nrx) (Fin Ntx) ℂ) (α : Fin J → ℂ)
    (a adot : Fin J → Fin Nrx → ℂ) (vSteer : Fin J → Fin J → Fin Ntx → ℂ)
    (vdot : Fin J → Fin Ntx → ℂ) (δ Pleak Pt : ℝ)
    (x : Fin J → Fin L → EuclideanSpace ℂ (Fin Ntx))
    (R : Fin J → Fin L → Matrix (Fin Ntx) (Fin Ntx) ℂ)
    (t : Fin J → Fin 3 → ℝ) (γ' : ℝ) :
    CbfP3Feasible J K Ntx Nrx L Mpsk ch φ σRSq G α a adot vSteer vdot δ Pleak Pt x R t γ' =
      (0 ≤ γ' ∧
        (∀ m : Fin J, ∀ l : Fin 3, (schurLmi4 (cbfFimOfCov L
          (cbfNoiseCov L σRSq G (fun j ↦ slpSampleCov (R j)) m)⁻¹
          (α m) (a m) (adot m) (vSteer m m) (vdot m) (slpSampleCov (R m))) l (t m l)).PosSemidef) ∧
        (∀ m n : Fin J, cbfSlpLeakage (vSteer m n) (R m) ≤ Pleak) ∧
        (∀ m : Fin J, cbfSlpPower (R m) ≤ Pt) ∧
        (∀ m : Fin J, ∀ s : Fin L,
          (schurRankOneMatrix (R m s) (x m s)).PosSemidef ∧ (R m s).PosSemidef) ∧
        (∀ m : Fin J, ∀ k : Fin K, ∀ s : Fin L, ∀ e ∈ csiBall Ntx δ,
          inCiCone (vecTransposeMul (phaseRotateVec (-φ m k s) (ch.h m m k + e)) (x m s))
            (γ' * Real.sqrt (ch.sigmaCSq + ∑ n ∈ Finset.univ.erase m,
              ‖vecTransposeMul (phaseRotateVec (-φ n k s) (ch.h n m k + e)) (x n s)‖ ^ 2))
            (Real.tan (mpskAngle Mpsk)))) := rfl

theorem CbfP3ASdrFeasible_def (J K Ntx Nrx L Mpsk : ℕ) (m : Fin J) (ch : CbfChannel J K Ntx)
    (φ : Fin J → Fin K → Fin L → ℝ) (σRSq : ℝ)
    (G : Fin J → Fin J → Matrix (Fin Nrx) (Fin Ntx) ℂ) (α : Fin J → ℂ)
    (a adot : Fin J → Fin Nrx → ℂ) (vSteer : Fin J → Fin J → Fin Ntx → ℂ)
    (vdot : Fin J → Fin Ntx → ℂ) (Rother : Fin J → Matrix (Fin Ntx) (Fin Ntx) ℂ)
    (δ Iinter Pleak Pt : ℝ) (x : Fin L → EuclideanSpace ℂ (Fin Ntx))
    (R : Fin L → Matrix (Fin Ntx) (Fin Ntx) ℂ) (t : Fin 3 → ℝ) (γ' : ℝ) :
    CbfP3ASdrFeasible J K Ntx Nrx L Mpsk m ch φ σRSq G α a adot vSteer vdot
        Rother δ Iinter Pleak Pt x R t γ' =
      (0 ≤ γ' ∧
        (∀ l : Fin 3, (schurLmi4 (cbfFimOfCov L (cbfNoiseCov L σRSq G Rother m)⁻¹
          (α m) (a m) (adot m) (vSteer m m) (vdot m) (slpSampleCov R)) l (t l)).PosSemidef) ∧
        (∀ n : Fin J, cbfSlpLeakage (vSteer m n) R ≤ Pleak) ∧ cbfSlpPower R ≤ Pt ∧
        (∀ s : Fin L, (schurRankOneMatrix (R s) (x s)).PosSemidef ∧ (R s).PosSemidef) ∧
        (∀ k : Fin K, ∀ s : Fin L, socpCiCond (phaseRotateVec (-φ m k s) (ch.h m m k)) (x s) δ
          (γ' * Real.sqrt (ch.sigmaCSq + Iinter ^ 2)) (Real.tan (mpskAngle Mpsk))) ∧
        (∀ n ∈ Finset.univ.erase m, ∀ k : Fin K, ∀ s : Fin L,
          ‖vecTransposeMul (phaseRotateVec (-φ m k s) (ch.h m n k)) (x s)‖ + δ * ‖x s‖ ≤
            Iinter / Real.sqrt ((J - 1 : ℕ) : ℝ))) := rfl

theorem CbfP3ARankOneFeasible_def (J K Ntx Nrx L Mpsk : ℕ) (m : Fin J) (ch : CbfChannel J K Ntx)
    (φ : Fin J → Fin K → Fin L → ℝ) (σRSq : ℝ)
    (G : Fin J → Fin J → Matrix (Fin Nrx) (Fin Ntx) ℂ) (α : Fin J → ℂ)
    (a adot : Fin J → Fin Nrx → ℂ) (vSteer : Fin J → Fin J → Fin Ntx → ℂ)
    (vdot : Fin J → Fin Ntx → ℂ) (Rother : Fin J → Matrix (Fin Ntx) (Fin Ntx) ℂ)
    (δ Iinter Pleak Pt : ℝ) (x : Fin L → EuclideanSpace ℂ (Fin Ntx)) (t : Fin 3 → ℝ) (γ' : ℝ) :
    CbfP3ARankOneFeasible J K Ntx Nrx L Mpsk m ch φ σRSq G α a adot vSteer vdot
        Rother δ Iinter Pleak Pt x t γ' =
      let R : Fin L → Matrix (Fin Ntx) (Fin Ntx) ℂ :=
        fun s ↦ vecMulVec (x s).ofLp (star (x s).ofLp)
      (0 ≤ γ' ∧
        (∀ l : Fin 3, (schurLmi4 (cbfFimOfCov L (cbfNoiseCov L σRSq G Rother m)⁻¹
          (α m) (a m) (adot m) (vSteer m m) (vdot m) (slpSampleCov R)) l (t l)).PosSemidef) ∧
        (∀ n : Fin J, cbfSlpLeakage (vSteer m n) R ≤ Pleak) ∧ cbfSlpPower R ≤ Pt ∧
        (∀ k : Fin K, ∀ s : Fin L, socpCiCond (phaseRotateVec (-φ m k s) (ch.h m m k)) (x s) δ
          (γ' * Real.sqrt (ch.sigmaCSq + Iinter ^ 2)) (Real.tan (mpskAngle Mpsk))) ∧
        (∀ n ∈ Finset.univ.erase m, ∀ k : Fin K, ∀ s : Fin L,
          ‖vecTransposeMul (phaseRotateVec (-φ m k s) (ch.h m n k)) (x s)‖ + δ * ‖x s‖ ≤
            Iinter / Real.sqrt ((J - 1 : ℕ) : ℝ))) := rfl

theorem CbfP3BSdrFeasible_def (J K Ntx Nrx L Mpsk : ℕ) (m : Fin J) (ch : CbfChannel J K Ntx)
    (φ : Fin J → Fin K → Fin L → ℝ) (σRSq : ℝ)
    (G : Fin J → Fin J → Matrix (Fin Nrx) (Fin Ntx) ℂ) (α : Fin J → ℂ)
    (a adot : Fin J → Fin Nrx → ℂ) (vSteer : Fin J → Fin J → Fin Ntx → ℂ)
    (vdot : Fin J → Fin Ntx → ℂ) (Rother : Fin J → Matrix (Fin Ntx) (Fin Ntx) ℂ)
    (tStar : Fin 3 → ℝ) (γ'Star δ Iinter Pt : ℝ) (x : Fin L → EuclideanSpace ℂ (Fin Ntx))
    (R : Fin L → Matrix (Fin Ntx) (Fin Ntx) ℂ) (PleakVar IinterVar : ℝ) :
    CbfP3BSdrFeasible J K Ntx Nrx L Mpsk m ch φ σRSq G α a adot vSteer vdot
        Rother tStar γ'Star δ Iinter Pt x R PleakVar IinterVar =
      ((∀ l : Fin 3, (schurLmi4 (cbfFimOfCov L (cbfNoiseCov L σRSq G Rother m)⁻¹
          (α m) (a m) (adot m) (vSteer m m) (vdot m) (slpSampleCov R)) l (tStar l)).PosSemidef) ∧
        (∀ k : Fin K, ∀ s : Fin L, socpCiCond (phaseRotateVec (-φ m k s) (ch.h m m k)) (x s) δ
          (γ'Star * Real.sqrt (ch.sigmaCSq + Iinter ^ 2)) (Real.tan (mpskAngle Mpsk))) ∧
        (∀ n ∈ Finset.univ.erase m, ∀ k : Fin K, ∀ s : Fin L,
          ‖vecTransposeMul (phaseRotateVec (-φ m k s) (ch.h m n k)) (x s)‖ + δ * ‖x s‖ ≤
            IinterVar / Real.sqrt ((J - 1 : ℕ) : ℝ)) ∧
        IinterVar ≤ Iinter ∧ (∀ n : Fin J, cbfSlpLeakage (vSteer m n) R ≤ PleakVar) ∧
        cbfSlpPower R ≤ Pt ∧
        (∀ s : Fin L, (schurRankOneMatrix (R s) (x s)).PosSemidef ∧ (R s).PosSemidef)) := rfl

theorem CbfP3BRankOneFeasible_def (J K Ntx Nrx L Mpsk : ℕ) (m : Fin J) (ch : CbfChannel J K Ntx)
    (φ : Fin J → Fin K → Fin L → ℝ) (σRSq : ℝ)
    (G : Fin J → Fin J → Matrix (Fin Nrx) (Fin Ntx) ℂ) (α : Fin J → ℂ)
    (a adot : Fin J → Fin Nrx → ℂ) (vSteer : Fin J → Fin J → Fin Ntx → ℂ)
    (vdot : Fin J → Fin Ntx → ℂ) (Rother : Fin J → Matrix (Fin Ntx) (Fin Ntx) ℂ)
    (tStar : Fin 3 → ℝ) (γ'Star δ Iinter Pt : ℝ) (x : Fin L → EuclideanSpace ℂ (Fin Ntx))
    (PleakVar IinterVar : ℝ) :
    CbfP3BRankOneFeasible J K Ntx Nrx L Mpsk m ch φ σRSq G α a adot vSteer vdot
        Rother tStar γ'Star δ Iinter Pt x PleakVar IinterVar =
      let R : Fin L → Matrix (Fin Ntx) (Fin Ntx) ℂ :=
        fun s ↦ vecMulVec (x s).ofLp (star (x s).ofLp)
      ((∀ l : Fin 3, (schurLmi4 (cbfFimOfCov L (cbfNoiseCov L σRSq G Rother m)⁻¹
          (α m) (a m) (adot m) (vSteer m m) (vdot m) (slpSampleCov R)) l (tStar l)).PosSemidef) ∧
        (∀ k : Fin K, ∀ s : Fin L, socpCiCond (phaseRotateVec (-φ m k s) (ch.h m m k)) (x s) δ
          (γ'Star * Real.sqrt (ch.sigmaCSq + Iinter ^ 2)) (Real.tan (mpskAngle Mpsk))) ∧
        (∀ n ∈ Finset.univ.erase m, ∀ k : Fin K, ∀ s : Fin L,
          ‖vecTransposeMul (phaseRotateVec (-φ m k s) (ch.h m n k)) (x s)‖ + δ * ‖x s‖ ≤
            IinterVar / Real.sqrt ((J - 1 : ℕ) : ℝ)) ∧
        IinterVar ≤ Iinter ∧ (∀ n : Fin J, cbfSlpLeakage (vSteer m n) R ≤ PleakVar) ∧
        cbfSlpPower R ≤ Pt) := rfl

theorem CompP4SdrFeasible_def (J K Ntx Nrx L Mpsk : ℕ) (ch : CompChannel J K Ntx)
    (φ : Fin (J * K) → Fin L → ℝ) (σRSq : ℝ) (α : Fin J → Fin J → ℂ)
    (a adot : Fin J → Fin Nrx → ℂ) (v : Fin J → Fin J → Fin Ntx → ℂ) (vdot : Fin J → Fin Ntx → ℂ)
    (δ Pt : ℝ) (x : Fin L → EuclideanSpace ℂ (Fin (J * Ntx)))
    (R : Fin L → Matrix (Fin (J * Ntx)) (Fin (J * Ntx)) ℂ) (t : Fin J → Fin 3 → ℝ) (f γ' : ℝ) :
    CompP4SdrFeasible J K Ntx Nrx L Mpsk ch φ σRSq α a adot v vdot δ Pt x R t f γ' =
      (0 ≤ γ' ∧
        (∀ m : Fin J, ∀ l : Fin 3, (schurLmi4 (compFimOfCov L m
          (compNoiseCov Nrx σRSq)⁻¹ (fun n ↦ α n m) (a m) (adot m) (fun n ↦ v n m) (vdot m)
          (slpSampleCov R)) l (t m l)).PosSemidef) ∧
        (∀ m : Fin J, t m 0 ≤ f) ∧
        (∀ s : Fin L, (schurRankOneMatrix (R s) (x s)).PosSemidef ∧ (R s).PosSemidef) ∧
        (∀ m : Fin J, compSlpPower m R ≤ Pt) ∧
        (∀ k : Fin (J * K), ∀ s : Fin L, socpCiCond (phaseRotateVec (-φ k s) (ch.h k)) (x s)
          (Real.sqrt (J : ℝ) * δ) (γ' * Real.sqrt ch.sigmaCSq) (Real.tan (mpskAngle Mpsk)))) := rfl

theorem CompP4RankOneFeasible_def (J K Ntx Nrx L Mpsk : ℕ) (ch : CompChannel J K Ntx)
    (φ : Fin (J * K) → Fin L → ℝ) (σRSq : ℝ) (α : Fin J → Fin J → ℂ)
    (a adot : Fin J → Fin Nrx → ℂ) (v : Fin J → Fin J → Fin Ntx → ℂ) (vdot : Fin J → Fin Ntx → ℂ)
    (δ Pt : ℝ) (x : Fin L → EuclideanSpace ℂ (Fin (J * Ntx))) (t : Fin J → Fin 3 → ℝ) (f γ' : ℝ) :
    CompP4RankOneFeasible J K Ntx Nrx L Mpsk ch φ σRSq α a adot v vdot δ Pt x t f γ' =
      let R : Fin L → Matrix (Fin (J * Ntx)) (Fin (J * Ntx)) ℂ :=
        fun s ↦ vecMulVec (x s).ofLp (star (x s).ofLp)
      (0 ≤ γ' ∧
        (∀ m : Fin J, ∀ l : Fin 3, (schurLmi4 (compFimOfCov L m
          (compNoiseCov Nrx σRSq)⁻¹ (fun n ↦ α n m) (a m) (adot m) (fun n ↦ v n m) (vdot m)
          (slpSampleCov R)) l (t m l)).PosSemidef) ∧
        (∀ m : Fin J, t m 0 ≤ f) ∧ (∀ m : Fin J, compSlpPower m R ≤ Pt) ∧
        (∀ k : Fin (J * K), ∀ s : Fin L, socpCiCond (phaseRotateVec (-φ k s) (ch.h k)) (x s)
          (Real.sqrt (J : ℝ) * δ) (γ' * Real.sqrt ch.sigmaCSq) (Real.tan (mpskAngle Mpsk)))) := rfl

/-- Soundness of the SOCP reformulation `(P3.A)` for the worst-case CI constraint in `(P3)`
when `J ≥ 2` and `0 ≤ δ, γ', Iinter, tan(ψ)`. -/
theorem cbfSlp_socp_implies_robustCi {J K Ntx Mpsk : ℕ} (hJ : 2 ≤ J)
    (h : Fin J → Fin J → Fin K → EuclideanSpace ℂ (Fin Ntx)) (φ : Fin J → Fin K → ℝ)
    (σCSq δ Iinter γ' : ℝ) (hδ : 0 ≤ δ) (hI : 0 ≤ Iinter) (hγ : 0 ≤ γ')
    (htan : 0 ≤ Real.tan (mpskAngle Mpsk)) (x : Fin J → EuclideanSpace ℂ (Fin Ntx))
    (hci : ∀ m : Fin J, ∀ k : Fin K, socpCiCond (phaseRotateVec (-φ m k) (h m m k)) (x m) δ
      (γ' * Real.sqrt (σCSq + Iinter ^ 2)) (Real.tan (mpskAngle Mpsk)))
    (hici : ∀ m : Fin J, ∀ n ∈ Finset.univ.erase m, ∀ k : Fin K,
      ‖vecTransposeMul (phaseRotateVec (-φ m k) (h m n k)) (x m)‖ + δ * ‖x m‖ ≤
        Iinter / Real.sqrt ((J - 1 : ℕ) : ℝ)) :
    ∀ m : Fin J, ∀ k : Fin K, ∀ e ∈ csiBall Ntx δ,
      inCiCone (vecTransposeMul (phaseRotateVec (-φ m k) (h m m k + e)) (x m))
        (γ' * Real.sqrt (σCSq + ∑ n ∈ Finset.univ.erase m,
          ‖vecTransposeMul (phaseRotateVec (-φ n k) (h n m k + e)) (x n)‖ ^ 2))
        (Real.tan (mpskAngle Mpsk)) := by
  intro m k e he
  have hrot_ci : ∀ e' ∈ csiBall Ntx δ,
      inCiCone (vecTransposeMul (phaseRotateVec (-φ m k) (h m m k) + e') (x m))
        (γ' * Real.sqrt (σCSq + Iinter ^ 2)) (Real.tan (mpskAngle Mpsk)) := by
    simpa only [inCiCone_def] using
      (robustCi_iff_socp (phaseRotateVec (-φ m k) (h m m k)) (x m) hδ
        (γ' * Real.sqrt (σCSq + Iinter ^ 2)) (Real.tan (mpskAngle Mpsk))).mpr (hci m k)
  have he_rot : ∀ a : ℝ, phaseRotateVec a e ∈ csiBall Ntx δ := fun a ↦ by
    rw [mem_csiBall_iff_norm_le hδ, norm_phaseRotateVec]; exact (mem_csiBall_iff_norm_le hδ).mp he
  have hcone_ub := hrot_ci (phaseRotateVec (-φ m k) e) (he_rot (-φ m k))
  rw [← phaseRotateVec_add] at hcone_ub
  have hinterf : (∑ n ∈ Finset.univ.erase m,
      ‖vecTransposeMul (phaseRotateVec (-φ n k) (h n m k + e)) (x n)‖ ^ 2) ≤ Iinter ^ 2 := by
    have hterm : ∀ n ∈ Finset.univ.erase m,
        ‖vecTransposeMul (phaseRotateVec (-φ n k) (h n m k + e)) (x n)‖ ^ 2 ≤
          (Iinter / Real.sqrt ((J - 1 : ℕ) : ℝ)) ^ 2 := fun n hn ↦ by
      have hn' : m ∈ Finset.univ.erase n :=
        Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hn).1.symm, Finset.mem_univ m⟩
      have hle := ((robustIci_iff_socp (phaseRotateVec (-φ n k) (h n m k)) (x n) hδ
        (Iinter / Real.sqrt ((J - 1 : ℕ) : ℝ))).mpr (hici n m hn' k))
        (phaseRotateVec (-φ n k) e) (he_rot (-φ n k))
      rw [← phaseRotateVec_add] at hle
      exact (sq_le_sq₀ (norm_nonneg _) (div_nonneg hI (Real.sqrt_nonneg _))).mpr hle
    have hcard : (Finset.univ.erase m).card = J - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ m), Finset.card_fin]
    have hJpos : (0 : ℝ) < ((J - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < J - 1)
    calc
      (∑ n ∈ Finset.univ.erase m,
          ‖vecTransposeMul (phaseRotateVec (-φ n k) (h n m k + e)) (x n)‖ ^ 2)
        ≤ ∑ _n ∈ Finset.univ.erase m, (Iinter / Real.sqrt ((J - 1 : ℕ) : ℝ)) ^ 2 :=
          Finset.sum_le_sum hterm
      _ = ((J - 1 : ℕ) : ℝ) * (Iinter ^ 2 / ((J - 1 : ℕ) : ℝ)) := by
          simp [hcard, div_pow, Real.sq_sqrt hJpos.le]
      _ = Iinter ^ 2 := mul_div_cancel₀ _ hJpos.ne'
  have hthresh : γ' * Real.sqrt (σCSq + ∑ n ∈ Finset.univ.erase m,
      ‖vecTransposeMul (phaseRotateVec (-φ n k) (h n m k + e)) (x n)‖ ^ 2) ≤
      γ' * Real.sqrt (σCSq + Iinter ^ 2) :=
    mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (add_le_add_right hinterf σCSq)) hγ
  rw [inCiCone_def] at hcone_ub ⊢
  exact hcone_ub.trans (mul_le_mul_of_nonneg_right (sub_le_sub_left hthresh _) htan)

/-- Soundness of the CoMP-SLP SOCP constraint `(P4)` for the worst-case constructive
interference cone over the stacked CoMP CSI uncertainty ball `compCsiBall J Ntx δ`. -/
theorem compSlp_socp_implies_robustCi {J K Ntx Mpsk : ℕ}
    (h : Fin (J * K) → EuclideanSpace ℂ (Fin (J * Ntx))) (φ : Fin (J * K) → ℝ)
    (σCSq δ γ' : ℝ) (hδ : 0 ≤ δ) (x : EuclideanSpace ℂ (Fin (J * Ntx)))
    (hci : ∀ k : Fin (J * K), socpCiCond (phaseRotateVec (-φ k) (h k)) x
      (Real.sqrt (J : ℝ) * δ) (γ' * Real.sqrt σCSq) (Real.tan (mpskAngle Mpsk))) :
    ∀ k : Fin (J * K), ∀ e ∈ compCsiBall J Ntx δ,
      inCiCone (vecTransposeMul (phaseRotateVec (-φ k) (h k + e)) x)
        (γ' * Real.sqrt σCSq) (Real.tan (mpskAngle Mpsk)) := by
  intro k e he
  have hr : 0 ≤ Real.sqrt (J : ℝ) * δ := mul_nonneg (Real.sqrt_nonneg J) hδ
  have hrot_ci : ∀ e' ∈ csiBall (J * Ntx) (Real.sqrt (J : ℝ) * δ),
      inCiCone (vecTransposeMul (phaseRotateVec (-φ k) (h k) + e') x)
        (γ' * Real.sqrt σCSq) (Real.tan (mpskAngle Mpsk)) := by
    simpa only [inCiCone_def] using
      (robustCi_iff_socp (phaseRotateVec (-φ k) (h k)) x hr
        (γ' * Real.sqrt σCSq) (Real.tan (mpskAngle Mpsk))).mpr (hci k)
  have he_rot : phaseRotateVec (-φ k) e ∈ csiBall (J * Ntx) (Real.sqrt (J : ℝ) * δ) := by
    rw [mem_csiBall_iff_norm_le hr, norm_phaseRotateVec]
    exact (mem_compCsiBall_iff_norm_le hδ).mp he
  have hcone := hrot_ci (phaseRotateVec (-φ k) e) he_rot
  rwa [← phaseRotateVec_add] at hcone

/-- Exact SOCP equivalence for worst-case CoMP-SLP constructive interference over the stacked
CoMP CSI uncertainty ball `compCsiBall J Ntx δ`. -/
theorem compSlp_socp_iff_robustCi {J K Ntx Mpsk : ℕ}
    (h : Fin (J * K) → EuclideanSpace ℂ (Fin (J * Ntx))) (φ : Fin (J * K) → ℝ)
    (σCSq δ γ' : ℝ) (hδ : 0 ≤ δ) (x : EuclideanSpace ℂ (Fin (J * Ntx))) :
    (∀ k : Fin (J * K), ∀ e ∈ compCsiBall J Ntx δ,
      inCiCone (vecTransposeMul (phaseRotateVec (-φ k) (h k + e)) x)
        (γ' * Real.sqrt σCSq) (Real.tan (mpskAngle Mpsk))) ↔
    (∀ k : Fin (J * K), socpCiCond (phaseRotateVec (-φ k) (h k)) x
      (Real.sqrt (J : ℝ) * δ) (γ' * Real.sqrt σCSq) (Real.tan (mpskAngle Mpsk))) := by
  refine ⟨fun hrob k ↦ ?_, compSlp_socp_implies_robustCi h φ σCSq δ γ' hδ x⟩
  have hr : 0 ≤ Real.sqrt (J : ℝ) * δ := mul_nonneg (Real.sqrt_nonneg J) hδ
  refine (robustCi_iff_socp (phaseRotateVec (-φ k) (h k)) x hr
    (γ' * Real.sqrt σCSq) (Real.tan (mpskAngle Mpsk))).mp fun e' he' ↦ ?_
  have he : phaseRotateVec (φ k) e' ∈ compCsiBall J Ntx δ := by
    rw [mem_compCsiBall_iff_norm_le hδ, norm_phaseRotateVec]
    exact (mem_csiBall_iff_norm_le hr).mp he'
  have hrot : phaseRotateVec (-φ k) (h k + phaseRotateVec (φ k) e') =
      phaseRotateVec (-φ k) (h k) + e' := by
    rw [phaseRotateVec_add]
    refine congrArg (phaseRotateVec (-φ k) (h k) + ·) ?_
    rw [phaseRotateVec_def, phaseRotateVec_def, smul_smul, ← Complex.exp_add]
    have hexp : Complex.I * ((-φ k : ℝ) : ℂ) + Complex.I * (φ k : ℂ) = 0 := by push_cast; ring
    rw [hexp, Complex.exp_zero, one_smul]
  have hcone := hrob k (phaseRotateVec (φ k) e') he
  rwa [inCiCone_def, hrot] at hcone

/-- Joint feasibility across all cells `m : Fin J` in `(P3.A)` with consistent neighboring
covariances `fun j ↦ slpSampleCov (R j)` implies full CBF-SLP feasibility `(P3)` when `J ≥ 2`,
`0 ≤ δ`, `0 ≤ Iinter`, and `Mpsk ≥ 4`. -/
theorem cbfP3A_implies_P3 {J K Ntx Nrx L Mpsk : ℕ} {ch : CbfChannel J K Ntx}
    {φ : Fin J → Fin K → Fin L → ℝ} {σRSq : ℝ}
    {G : Fin J → Fin J → Matrix (Fin Nrx) (Fin Ntx) ℂ} {α : Fin J → ℂ}
    {a adot : Fin J → Fin Nrx → ℂ} {vSteer : Fin J → Fin J → Fin Ntx → ℂ}
    {vdot : Fin J → Fin Ntx → ℂ} {δ Iinter Pleak Pt : ℝ}
    {x : Fin J → Fin L → EuclideanSpace ℂ (Fin Ntx)}
    {R : Fin J → Fin L → Matrix (Fin Ntx) (Fin Ntx) ℂ}
    {t : Fin J → Fin 3 → ℝ} {γ' : ℝ}
    (hJ : 2 ≤ J) (hδ : 0 ≤ δ) (hI : 0 ≤ Iinter) (hM : 4 ≤ Mpsk)
    (hfeas : ∀ m : Fin J, CbfP3ASdrFeasible J K Ntx Nrx L Mpsk m ch φ σRSq G α a adot
      vSteer vdot (fun j ↦ slpSampleCov (R j)) δ Iinter Pleak Pt (x m) (R m) (t m) γ') :
    CbfP3Feasible J K Ntx Nrx L Mpsk ch φ σRSq G α a adot vSteer vdot δ Pleak Pt x R t γ' := by
  have hγ : 0 ≤ γ' := (hfeas ⟨0, by omega⟩).1
  refine ⟨hγ, fun m ↦ (hfeas m).2.1, fun m n ↦ (hfeas m).2.2.1 n, fun m ↦ (hfeas m).2.2.2.1,
    fun m ↦ (hfeas m).2.2.2.2.1, fun m k s e he ↦ ?_⟩
  exact cbfSlp_socp_implies_robustCi hJ ch.h (fun m k ↦ φ m k s) ch.sigmaCSq δ Iinter γ'
    hδ hI hγ (mpskAngle_tan_pos hM).le (fun m ↦ x m s)
    (fun m k ↦ (hfeas m).2.2.2.2.2.1 k s) (fun m n hn k ↦ (hfeas m).2.2.2.2.2.2 n hn k s)
    m k e he

/-- Feasibility in the CoMP-SLP SDR formulation `(P4)` implies the worst-case constructive
interference cone condition across the stacked CoMP CSI uncertainty ball `compCsiBall J Ntx δ`
when `0 ≤ δ`. -/
theorem compP4_implies_robustCi {J K Ntx Nrx L Mpsk : ℕ} {ch : CompChannel J K Ntx}
    {φ : Fin (J * K) → Fin L → ℝ} {σRSq : ℝ} {α : Fin J → Fin J → ℂ}
    {a adot : Fin J → Fin Nrx → ℂ} {v : Fin J → Fin J → Fin Ntx → ℂ}
    {vdot : Fin J → Fin Ntx → ℂ} {δ Pt : ℝ}
    {x : Fin L → EuclideanSpace ℂ (Fin (J * Ntx))}
    {R : Fin L → Matrix (Fin (J * Ntx)) (Fin (J * Ntx)) ℂ}
    {t : Fin J → Fin 3 → ℝ} {f γ' : ℝ}
    (hδ : 0 ≤ δ)
    (hfeas : CompP4SdrFeasible J K Ntx Nrx L Mpsk ch φ σRSq α a adot v vdot δ Pt x R t f γ') :
    ∀ k : Fin (J * K), ∀ s : Fin L, ∀ e ∈ compCsiBall J Ntx δ,
      inCiCone (vecTransposeMul (phaseRotateVec (-φ k s) (ch.h k + e)) (x s))
        (γ' * Real.sqrt ch.sigmaCSq) (Real.tan (mpskAngle Mpsk)) :=
  fun k s e he ↦
    compSlp_socp_implies_robustCi ch.h (fun k' ↦ φ k' s) ch.sigmaCSq δ γ' hδ (x s)
      (fun k' ↦ hfeas.2.2.2.2.2 k' s) k e he

/-- Embedding of rank-one CBF-SLP feasible points into the SDR feasible set of `(P3.A)`. -/
theorem cbfSlp_rankOne_imp_sdr {J K Ntx Nrx L Mpsk : ℕ} (m : Fin J) (ch : CbfChannel J K Ntx)
    (φ : Fin J → Fin K → Fin L → ℝ) (σRSq : ℝ) (G : Fin J → Fin J → Matrix (Fin Nrx) (Fin Ntx) ℂ)
    (α : Fin J → ℂ) (a adot : Fin J → Fin Nrx → ℂ) (vSteer : Fin J → Fin J → Fin Ntx → ℂ)
    (vdot : Fin J → Fin Ntx → ℂ) (Rother : Fin J → Matrix (Fin Ntx) (Fin Ntx) ℂ)
    (δ Iinter Pleak Pt : ℝ) {x : Fin L → EuclideanSpace ℂ (Fin Ntx)} {t : Fin 3 → ℝ} {γ' : ℝ}
    (h : CbfP3ARankOneFeasible J K Ntx Nrx L Mpsk m ch φ σRSq G α a adot vSteer vdot
      Rother δ Iinter Pleak Pt x t γ') :
    CbfP3ASdrFeasible J K Ntx Nrx L Mpsk m ch φ σRSq G α a adot vSteer vdot
      Rother δ Iinter Pleak Pt x (fun s ↦ vecMulVec (x s).ofLp (star (x s).ofLp)) t γ' := by
  rcases h with ⟨hγ, hfim, hleak, hpow, hci, hici⟩
  exact ⟨hγ, hfim, hleak, hpow, fun s ↦ ⟨schurRankOneMatrix_posSemidef (x s),
    Matrix.posSemidef_vecMulVec_self_star _⟩, hci, hici⟩

/-- SDR upper bound property for CBF-SLP `(P3.A)`: every rank-one feasible solution achieves an
objective value bounded above by any upper bound on the SDR feasible set (and the SDR sample
covariance dominates the rank-one sample covariance in the Loewner order). -/
theorem cbfSlp_sdr_upper_bound {J K Ntx Nrx L Mpsk : ℕ} (m : Fin J) (ch : CbfChannel J K Ntx)
    (φ : Fin J → Fin K → Fin L → ℝ) (σRSq : ℝ) (G : Fin J → Fin J → Matrix (Fin Nrx) (Fin Ntx) ℂ)
    (α : Fin J → ℂ) (a adot : Fin J → Fin Nrx → ℂ) (vSteer : Fin J → Fin J → Fin Ntx → ℂ)
    (vdot : Fin J → Fin Ntx → ℂ) (Rother : Fin J → Matrix (Fin Ntx) (Fin Ntx) ℂ)
    (δ Iinter Pleak Pt ρ nfR nfC : ℝ) :
    (∀ ub : ℝ,
      (∀ x R t γ', CbfP3ASdrFeasible J K Ntx Nrx L Mpsk m ch φ σRSq G α a adot vSteer vdot
        Rother δ Iinter Pleak Pt x R t γ' → slpObjective ρ nfR nfC (t 0) γ' ≤ ub) →
      (∀ x t γ', CbfP3ARankOneFeasible J K Ntx Nrx L Mpsk m ch φ σRSq G α a adot vSteer vdot
        Rother δ Iinter Pleak Pt x t γ' → slpObjective ρ nfR nfC (t 0) γ' ≤ ub)) ∧
    (∀ x R t γ', CbfP3ASdrFeasible J K Ntx Nrx L Mpsk m ch φ σRSq G α a adot vSteer vdot
        Rother δ Iinter Pleak Pt x R t γ' →
      (slpSampleCov R -
        slpSampleCov (fun s ↦ vecMulVec (x s).ofLp (star (x s).ofLp))).PosSemidef) := by
  refine ⟨fun ub hub x t γ' hr1 ↦ hub x _ t γ'
    (cbfSlp_rankOne_imp_sdr m ch φ σRSq G α a adot vSteer vdot Rother δ Iinter Pleak Pt hr1),
    fun x R t γ' hsdr ↦ ?_⟩
  have hdiff : slpSampleCov R - slpSampleCov (fun s ↦ vecMulVec (x s).ofLp (star (x s).ofLp)) =
      slpSampleCov (fun s ↦ R s - vecMulVec (x s).ofLp (star (x s).ofLp)) := by
    simp only [slpSampleCov_def, Finset.sum_sub_distrib, smul_sub]
  rw [hdiff]
  exact slpSampleCov_posSemidef fun s ↦
    sub_vecMulVec_posSemidef_of_schurRankOneMatrix (hsdr.2.2.2.2.1 s).1

/-- SDR upper bound property for CBF-SLP `(P3.B)`: every rank-one feasible solution embeds into
the SDR feasible set of `(P3.B)`, and every SDR feasible sample covariance dominates the rank-one
sample covariance in the Loewner order. -/
theorem cbfP3B_sdr_upper_bound {J K Ntx Nrx L Mpsk : ℕ} (m : Fin J) (ch : CbfChannel J K Ntx)
    (φ : Fin J → Fin K → Fin L → ℝ) (σRSq : ℝ) (G : Fin J → Fin J → Matrix (Fin Nrx) (Fin Ntx) ℂ)
    (α : Fin J → ℂ) (a adot : Fin J → Fin Nrx → ℂ) (vSteer : Fin J → Fin J → Fin Ntx → ℂ)
    (vdot : Fin J → Fin Ntx → ℂ) (Rother : Fin J → Matrix (Fin Ntx) (Fin Ntx) ℂ)
    (tStar : Fin 3 → ℝ) (γ'Star δ Iinter Pt : ℝ) :
    (∀ x PleakVar IinterVar,
      CbfP3BRankOneFeasible J K Ntx Nrx L Mpsk m ch φ σRSq G α a adot vSteer vdot
        Rother tStar γ'Star δ Iinter Pt x PleakVar IinterVar →
      CbfP3BSdrFeasible J K Ntx Nrx L Mpsk m ch φ σRSq G α a adot vSteer vdot
        Rother tStar γ'Star δ Iinter Pt x
        (fun s ↦ vecMulVec (x s).ofLp (star (x s).ofLp)) PleakVar IinterVar) ∧
    (∀ x R PleakVar IinterVar,
      CbfP3BSdrFeasible J K Ntx Nrx L Mpsk m ch φ σRSq G α a adot vSteer vdot
        Rother tStar γ'Star δ Iinter Pt x R PleakVar IinterVar →
      (slpSampleCov R -
        slpSampleCov (fun s ↦ vecMulVec (x s).ofLp (star (x s).ofLp))).PosSemidef) := by
  refine ⟨fun x PleakVar IinterVar ⟨hfim, hci, hici, hle, hleak, hpow⟩ ↦
    ⟨hfim, hci, hici, hle, hleak, hpow, fun s ↦
      ⟨schurRankOneMatrix_posSemidef (x s), Matrix.posSemidef_vecMulVec_self_star _⟩⟩,
    fun x R PleakVar IinterVar hsdr ↦ ?_⟩
  have hdiff : slpSampleCov R - slpSampleCov (fun s ↦ vecMulVec (x s).ofLp (star (x s).ofLp)) =
      slpSampleCov (fun s ↦ R s - vecMulVec (x s).ofLp (star (x s).ofLp)) := by
    simp only [slpSampleCov_def, Finset.sum_sub_distrib, smul_sub]
  rw [hdiff]
  exact slpSampleCov_posSemidef fun s ↦
    sub_vecMulVec_posSemidef_of_schurRankOneMatrix (hsdr.2.2.2.2.2.2 s).1

/-- Embedding of rank-one CoMP-SLP feasible points into the SDR feasible set of `(P4)`. -/
theorem compSlp_rankOne_imp_sdr {J K Ntx Nrx L Mpsk : ℕ} (ch : CompChannel J K Ntx)
    (φ : Fin (J * K) → Fin L → ℝ) (σRSq : ℝ) (α : Fin J → Fin J → ℂ)
    (a adot : Fin J → Fin Nrx → ℂ) (v : Fin J → Fin J → Fin Ntx → ℂ) (vdot : Fin J → Fin Ntx → ℂ)
    (δ Pt : ℝ) {x : Fin L → EuclideanSpace ℂ (Fin (J * Ntx))} {t : Fin J → Fin 3 → ℝ} {f γ' : ℝ}
    (h : CompP4RankOneFeasible J K Ntx Nrx L Mpsk ch φ σRSq α a adot v vdot δ Pt x t f γ') :
    CompP4SdrFeasible J K Ntx Nrx L Mpsk ch φ σRSq α a adot v vdot δ Pt
      x (fun s ↦ vecMulVec (x s).ofLp (star (x s).ofLp)) t f γ' := by
  rcases h with ⟨hγ, hfim, hf, hpow, hci⟩
  exact ⟨hγ, hfim, hf, fun s ↦ ⟨schurRankOneMatrix_posSemidef (x s),
    Matrix.posSemidef_vecMulVec_self_star _⟩, hpow, hci⟩

/-- SDR upper bound property for CoMP-SLP `(P4)`: every rank-one feasible solution achieves an
objective value bounded above by any upper bound on the SDR feasible set (and the SDR sample
covariance dominates the rank-one sample covariance in the Loewner order). -/
theorem compSlp_sdr_upper_bound {J K Ntx Nrx L Mpsk : ℕ} (ch : CompChannel J K Ntx)
    (φ : Fin (J * K) → Fin L → ℝ) (σRSq : ℝ) (α : Fin J → Fin J → ℂ)
    (a adot : Fin J → Fin Nrx → ℂ) (v : Fin J → Fin J → Fin Ntx → ℂ) (vdot : Fin J → Fin Ntx → ℂ)
    (δ Pt ρ nfR nfC : ℝ) :
    (∀ ub : ℝ,
      (∀ x R t f γ', CompP4SdrFeasible J K Ntx Nrx L Mpsk ch φ σRSq α a adot v vdot
        δ Pt x R t f γ' → slpObjective ρ nfR nfC f γ' ≤ ub) →
      (∀ x t f γ', CompP4RankOneFeasible J K Ntx Nrx L Mpsk ch φ σRSq α a adot v vdot
        δ Pt x t f γ' → slpObjective ρ nfR nfC f γ' ≤ ub)) ∧
    (∀ x R t f γ', CompP4SdrFeasible J K Ntx Nrx L Mpsk ch φ σRSq α a adot v vdot δ Pt x R t f γ' →
      (slpSampleCov R -
        slpSampleCov (fun s ↦ vecMulVec (x s).ofLp (star (x s).ofLp))).PosSemidef) := by
  refine ⟨fun ub hub x t f γ' hr1 ↦ hub x _ t f γ'
    (compSlp_rankOne_imp_sdr ch φ σRSq α a adot v vdot δ Pt hr1),
    fun x R t f γ' hsdr ↦ ?_⟩
  have hdiff : slpSampleCov R - slpSampleCov (fun s ↦ vecMulVec (x s).ofLp (star (x s).ofLp)) =
      slpSampleCov (fun s ↦ R s - vecMulVec (x s).ofLp (star (x s).ofLp)) := by
    simp only [slpSampleCov_def, Finset.sum_sub_distrib, smul_sub]
  rw [hdiff]
  exact slpSampleCov_posSemidef fun s ↦
    sub_vecMulVec_posSemidef_of_schurRankOneMatrix (hsdr.2.2.2.1 s).1

private lemma socp_ci_half_comb {n : ℕ} (f u₁ u₂ : EuclideanSpace ℝ (Fin (2 * n)))
    (C r a b γ'₁ γ'₂ : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hr : 0 ≤ r)
    (h₁ : ⟪f, u₁⟫_ℝ + γ'₁ * C + r * ‖u₁‖ ≤ 0) (h₂ : ⟪f, u₂⟫_ℝ + γ'₂ * C + r * ‖u₂‖ ≤ 0) :
    ⟪f, a • u₁ + b • u₂⟫_ℝ + (a * γ'₁ + b * γ'₂) * C + r * ‖a • u₁ + b • u₂‖ ≤ 0 := by
  have hnorm : ‖a • u₁ + b • u₂‖ ≤ a * ‖u₁‖ + b * ‖u₂‖ := (norm_add_le _ _).trans (by
    rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb])
  have hin : ⟪f, a • u₁ + b • u₂⟫_ℝ = a * ⟪f, u₁⟫_ℝ + b * ⟪f, u₂⟫_ℝ := by
    rw [inner_add_right, inner_smul_right, inner_smul_right]
  have hmul : r * ‖a • u₁ + b • u₂‖ ≤ a * (r * ‖u₁‖) + b * (r * ‖u₂‖) := by
    have hm := mul_le_mul_of_nonneg_left hnorm hr; linarith
  have hcomb : a * (⟪f, u₁⟫_ℝ + γ'₁ * C + r * ‖u₁‖) + b * (⟪f, u₂⟫_ℝ + γ'₂ * C + r * ‖u₂‖) ≤ 0 :=
    add_nonpos (mul_nonpos_of_nonneg_of_nonpos ha h₁) (mul_nonpos_of_nonneg_of_nonpos hb h₂)
  linarith

private lemma socp_ci_comb {n : ℕ} (h x₁ x₂ : EuclideanSpace ℂ (Fin n))
    (tanPsi C r a b γ'₁ γ'₂ : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hr : 0 ≤ r)
    (h₁ : socpCiCond h x₁ r (γ'₁ * C) tanPsi) (h₂ : socpCiCond h x₂ r (γ'₂ * C) tanPsi) :
    socpCiCond h (a • x₁ + b • x₂) r ((a * γ'₁ + b * γ'₂) * C) tanPsi := by
  simp only [socpCiCond_def, liftTxImRe_add, liftTxImRe_smul,
    liftTxReNegIm_add, liftTxReNegIm_smul] at h₁ h₂ ⊢
  have hu : (a • liftTxImRe x₁ + b • liftTxImRe x₂) -
      tanPsi • (a • liftTxReNegIm x₁ + b • liftTxReNegIm x₂) =
      a • (liftTxImRe x₁ - tanPsi • liftTxReNegIm x₁) +
      b • (liftTxImRe x₂ - tanPsi • liftTxReNegIm x₂) := by module
  have hv : -(a • liftTxImRe x₁ + b • liftTxImRe x₂) -
      tanPsi • (a • liftTxReNegIm x₁ + b • liftTxReNegIm x₂) =
      a • (-liftTxImRe x₁ - tanPsi • liftTxReNegIm x₁) +
      b • (-liftTxImRe x₂ - tanPsi • liftTxReNegIm x₂) := by module
  have hnorm (u v : EuclideanSpace ℝ (Fin (2 * n))) : ‖u + tanPsi • v‖ = ‖-u - tanPsi • v‖ := by
    rw [← norm_neg]; congr 1; abel
  refine ⟨?_, ?_⟩
  · rw [hu]
    simpa only [mul_assoc] using socp_ci_half_comb _ _ _ (C * tanPsi) r a b γ'₁ γ'₂ ha hb hr
      (by simpa only [mul_assoc] using h₁.1) (by simpa only [mul_assoc] using h₂.1)
  · rw [hnorm, hv]
    simpa only [mul_assoc] using socp_ci_half_comb _ _ _ (C * tanPsi) r a b γ'₁ γ'₂ ha hb hr
      (by simpa only [hnorm, mul_assoc] using h₁.2) (by simpa only [hnorm, mul_assoc] using h₂.2)

private lemma ici_socp_comb_var {n : ℕ} (h x₁ x₂ : EuclideanSpace ℂ (Fin n))
    {δ B₁ B₂ c₁ c₂ : ℝ} (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂) (hδ : 0 ≤ δ)
    (h₁ : ‖vecTransposeMul h x₁‖ + δ * ‖x₁‖ ≤ B₁)
    (h₂ : ‖vecTransposeMul h x₂‖ + δ * ‖x₂‖ ≤ B₂) :
    ‖vecTransposeMul h (c₁ • x₁ + c₂ • x₂)‖ + δ * ‖c₁ • x₁ + c₂ • x₂‖ ≤ c₁ * B₁ + c₂ * B₂ := by
  have hvec : vecTransposeMul h (c₁ • x₁ + c₂ • x₂) =
      (c₁ : ℂ) * vecTransposeMul h x₁ + (c₂ : ℂ) * vecTransposeMul h x₂ := by
    rw [vecTransposeMul_add_right]; simp only [← Complex.coe_smul, vecTransposeMul_smul_right]
  have hn1 : ‖vecTransposeMul h (c₁ • x₁ + c₂ • x₂)‖ ≤
      c₁ * ‖vecTransposeMul h x₁‖ + c₂ * ‖vecTransposeMul h x₂‖ := by
    rw [hvec]; exact (norm_add_le _ _).trans (by
      rw [norm_mul, norm_mul, Complex.norm_of_nonneg hc₁, Complex.norm_of_nonneg hc₂])
  have hn2 : ‖c₁ • x₁ + c₂ • x₂‖ ≤ c₁ * ‖x₁‖ + c₂ * ‖x₂‖ := (norm_add_le _ _).trans (by
    rw [norm_smul, norm_smul, Real.norm_of_nonneg hc₁, Real.norm_of_nonneg hc₂])
  calc ‖vecTransposeMul h (c₁ • x₁ + c₂ • x₂)‖ + δ * ‖c₁ • x₁ + c₂ • x₂‖
      ≤ (c₁ * ‖vecTransposeMul h x₁‖ + c₂ * ‖vecTransposeMul h x₂‖) +
          δ * (c₁ * ‖x₁‖ + c₂ * ‖x₂‖) := add_le_add hn1 (mul_le_mul_of_nonneg_left hn2 hδ)
    _ = c₁ * (‖vecTransposeMul h x₁‖ + δ * ‖x₁‖) +
        c₂ * (‖vecTransposeMul h x₂‖ + δ * ‖x₂‖) := by ring
    _ ≤ c₁ * B₁ + c₂ * B₂ :=
        add_le_add (mul_le_mul_of_nonneg_left h₁ hc₁) (mul_le_mul_of_nonneg_left h₂ hc₂)

private lemma ici_socp_comb {n : ℕ} (h x₁ x₂ : EuclideanSpace ℂ (Fin n))
    {δ B c₁ c₂ : ℝ} (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂) (hsum : c₁ + c₂ = 1) (hδ : 0 ≤ δ)
    (h₁ : ‖vecTransposeMul h x₁‖ + δ * ‖x₁‖ ≤ B) (h₂ : ‖vecTransposeMul h x₂‖ + δ * ‖x₂‖ ≤ B) :
    ‖vecTransposeMul h (c₁ • x₁ + c₂ • x₂)‖ + δ * ‖c₁ • x₁ + c₂ • x₂‖ ≤ B :=
  (ici_socp_comb_var h x₁ x₂ hc₁ hc₂ hδ h₁ h₂).trans_eq (by rw [← add_mul, hsum, one_mul])

private lemma coe_real_smul_matrix {m n : Type*} (c : ℝ) (M : Matrix m n ℂ) :
    (c : ℂ) • M = c • M := by
  ext i j; simp [Complex.real_smul]

private lemma schurRankOne_convex_step {N : ℕ} {c₁ c₂ : ℝ} (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂)
    (hsum : c₁ + c₂ = 1) {R₁ R₂ : Matrix (Fin N) (Fin N) ℂ} {x₁ x₂ : EuclideanSpace ℂ (Fin N)}
    (h₁ : (schurRankOneMatrix R₁ x₁).PosSemidef ∧ R₁.PosSemidef)
    (h₂ : (schurRankOneMatrix R₂ x₂).PosSemidef ∧ R₂.PosSemidef) :
    (schurRankOneMatrix ((c₁ : ℂ) • R₁ + (c₂ : ℂ) • R₂) (c₁ • x₁ + c₂ • x₂)).PosSemidef ∧
      ((c₁ : ℂ) • R₁ + (c₂ : ℂ) • R₂).PosSemidef := by
  rw [schurRankOneMatrix_comb hsum, coe_real_smul_matrix, coe_real_smul_matrix]
  exact ⟨(h₁.1.smul hc₁).add (h₂.1.smul hc₂), (h₁.2.smul hc₁).add (h₂.2.smul hc₂)⟩

private lemma convex_le_of_le {c₁ c₂ a b M : ℝ} (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂)
    (hsum : c₁ + c₂ = 1) (ha : a ≤ M) (hb : b ≤ M) : c₁ * a + c₂ * b ≤ M := by
  calc c₁ * a + c₂ * b ≤ c₁ * M + c₂ * M :=
      add_le_add (mul_le_mul_of_nonneg_left ha hc₁) (mul_le_mul_of_nonneg_left hb hc₂)
    _ = M := by rw [← add_mul, hsum, one_mul]

/-- Convexity of the SDR feasible set of CBF-SLP `(P3.A)` for `0 ≤ δ`. -/
theorem cbfSlp_sdr_feasible_convex {J K Ntx Nrx L Mpsk : ℕ} (m : Fin J) (ch : CbfChannel J K Ntx)
    (φ : Fin J → Fin K → Fin L → ℝ) (σRSq : ℝ) (G : Fin J → Fin J → Matrix (Fin Nrx) (Fin Ntx) ℂ)
    (α : Fin J → ℂ) (a adot : Fin J → Fin Nrx → ℂ) (vSteer : Fin J → Fin J → Fin Ntx → ℂ)
    (vdot : Fin J → Fin Ntx → ℂ) (Rother : Fin J → Matrix (Fin Ntx) (Fin Ntx) ℂ)
    {δ : ℝ} (hδ : 0 ≤ δ) (Iinter Pleak Pt : ℝ) :
    Convex ℝ {p : (Fin L → EuclideanSpace ℂ (Fin Ntx)) ×
        (Fin L → Matrix (Fin Ntx) (Fin Ntx) ℂ) × (Fin 3 → ℝ) × ℝ |
      CbfP3ASdrFeasible J K Ntx Nrx L Mpsk m ch φ σRSq G α a adot vSteer vdot
        Rother δ Iinter Pleak Pt p.1 p.2.1 p.2.2.1 p.2.2.2} := by
  rintro ⟨x₁, R₁, t₁, γ'₁⟩ h₁ ⟨x₂, R₂, t₂, γ'₂⟩ h₂ c₁ c₂ hc₁ hc₂ hsum
  rcases h₁ with ⟨hγ₁, hfim₁, hleak₁, hpow₁, hschur₁, hci₁, hici₁⟩
  rcases h₂ with ⟨hγ₂, hfim₂, hleak₂, hpow₂, hschur₂, hci₂, hici₂⟩
  change CbfP3ASdrFeasible J K Ntx Nrx L Mpsk m ch φ σRSq G α a adot vSteer vdot
    Rother δ Iinter Pleak Pt (c₁ • x₁ + c₂ • x₂) (c₁ • R₁ + c₂ • R₂)
    (c₁ • t₁ + c₂ • t₂) (c₁ * γ'₁ + c₂ * γ'₂)
  have hR_eq : c₁ • R₁ + c₂ • R₂ = fun s ↦ (c₁ : ℂ) • R₁ s + (c₂ : ℂ) • R₂ s := by
    ext s i j; simp [Complex.real_smul]
  refine ⟨add_nonneg (mul_nonneg hc₁ hγ₁) (mul_nonneg hc₂ hγ₂), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro l
    rw [hR_eq, slpSampleCov_comb, coe_real_smul_matrix, coe_real_smul_matrix,
      cbfFimOfCov_add, cbfFimOfCov_smul, cbfFimOfCov_smul]
    change (schurLmi4 (c₁ • _ + c₂ • _) l (c₁ * t₁ l + c₂ * t₂ l)).PosSemidef
    rw [schurLmi4_convex_comb _ _ l (t₁ l) (t₂ l) c₁ c₂ hsum]
    exact ((hfim₁ l).smul hc₁).add ((hfim₂ l).smul hc₂)
  · intro n; rw [hR_eq, cbfSlpLeakage_comb]
    exact convex_le_of_le hc₁ hc₂ hsum (hleak₁ n) (hleak₂ n)
  · rw [hR_eq, cbfSlpPower_comb]; exact convex_le_of_le hc₁ hc₂ hsum hpow₁ hpow₂
  · intro s; rw [hR_eq]; exact schurRankOne_convex_step hc₁ hc₂ hsum (hschur₁ s) (hschur₂ s)
  · intro k s; dsimp only [Pi.add_apply, Pi.smul_apply]
    exact socp_ci_comb _ (x₁ s) (x₂ s) (Real.tan (mpskAngle Mpsk))
      (Real.sqrt (ch.sigmaCSq + Iinter ^ 2)) δ c₁ c₂ γ'₁ γ'₂ hc₁ hc₂ hδ (hci₁ k s) (hci₂ k s)
  · intro n hn k s; dsimp only [Pi.add_apply, Pi.smul_apply]
    exact ici_socp_comb _ (x₁ s) (x₂ s) hc₁ hc₂ hsum hδ (hici₁ n hn k s) (hici₂ n hn k s)

/-- Convexity of the SDR feasible set of CBF-SLP `(P3.B)` for `0 ≤ δ`. -/
theorem cbfP3B_sdr_feasible_convex {J K Ntx Nrx L Mpsk : ℕ} (m : Fin J) (ch : CbfChannel J K Ntx)
    (φ : Fin J → Fin K → Fin L → ℝ) (σRSq : ℝ) (G : Fin J → Fin J → Matrix (Fin Nrx) (Fin Ntx) ℂ)
    (α : Fin J → ℂ) (a adot : Fin J → Fin Nrx → ℂ) (vSteer : Fin J → Fin J → Fin Ntx → ℂ)
    (vdot : Fin J → Fin Ntx → ℂ) (Rother : Fin J → Matrix (Fin Ntx) (Fin Ntx) ℂ)
    (tStar : Fin 3 → ℝ) (γ'Star : ℝ) {δ : ℝ} (hδ : 0 ≤ δ) (Iinter Pt : ℝ) :
    Convex ℝ {p : (Fin L → EuclideanSpace ℂ (Fin Ntx)) ×
        (Fin L → Matrix (Fin Ntx) (Fin Ntx) ℂ) × ℝ × ℝ |
      CbfP3BSdrFeasible J K Ntx Nrx L Mpsk m ch φ σRSq G α a adot vSteer vdot
        Rother tStar γ'Star δ Iinter Pt p.1 p.2.1 p.2.2.1 p.2.2.2} := by
  rintro ⟨x₁, R₁, Pleak₁, Iinter₁⟩ h₁ ⟨x₂, R₂, Pleak₂, Iinter₂⟩ h₂ c₁ c₂ hc₁ hc₂ hsum
  rcases h₁ with ⟨hfim₁, hci₁, hici₁, hI₁, hleak₁, hpow₁, hschur₁⟩
  rcases h₂ with ⟨hfim₂, hci₂, hici₂, hI₂, hleak₂, hpow₂, hschur₂⟩
  change CbfP3BSdrFeasible J K Ntx Nrx L Mpsk m ch φ σRSq G α a adot vSteer vdot
    Rother tStar γ'Star δ Iinter Pt (c₁ • x₁ + c₂ • x₂) (c₁ • R₁ + c₂ • R₂)
    (c₁ * Pleak₁ + c₂ * Pleak₂) (c₁ * Iinter₁ + c₂ * Iinter₂)
  have hR_eq : c₁ • R₁ + c₂ • R₂ = fun s ↦ (c₁ : ℂ) • R₁ s + (c₂ : ℂ) • R₂ s := by
    ext s i j; simp [Complex.real_smul]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro l
    rw [hR_eq, slpSampleCov_comb, coe_real_smul_matrix, coe_real_smul_matrix,
      cbfFimOfCov_add, cbfFimOfCov_smul, cbfFimOfCov_smul]
    have ht_eq : c₁ * tStar l + c₂ * tStar l = tStar l := by rw [← add_mul, hsum, one_mul]
    rw [← ht_eq]
    change (schurLmi4 (c₁ • _ + c₂ • _) l (c₁ * tStar l + c₂ * tStar l)).PosSemidef
    rw [schurLmi4_convex_comb _ _ l (tStar l) (tStar l) c₁ c₂ hsum]
    exact ((hfim₁ l).smul hc₁).add ((hfim₂ l).smul hc₂)
  · intro k s; dsimp only [Pi.add_apply, Pi.smul_apply]
    have hγ_eq : c₁ * γ'Star + c₂ * γ'Star = γ'Star := by rw [← add_mul, hsum, one_mul]
    rw [← hγ_eq]
    exact socp_ci_comb _ (x₁ s) (x₂ s) (Real.tan (mpskAngle Mpsk))
      (Real.sqrt (ch.sigmaCSq + Iinter ^ 2)) δ c₁ c₂ γ'Star γ'Star hc₁ hc₂ hδ
      (hci₁ k s) (hci₂ k s)
  · intro n hn k s; dsimp only [Pi.add_apply, Pi.smul_apply]
    exact (ici_socp_comb_var _ (x₁ s) (x₂ s) hc₁ hc₂ hδ
      (hici₁ n hn k s) (hici₂ n hn k s)).trans_eq (by ring)
  · exact convex_le_of_le hc₁ hc₂ hsum hI₁ hI₂
  · intro n; rw [hR_eq, cbfSlpLeakage_comb]
    exact add_le_add (mul_le_mul_of_nonneg_left (hleak₁ n) hc₁)
      (mul_le_mul_of_nonneg_left (hleak₂ n) hc₂)
  · rw [hR_eq, cbfSlpPower_comb]; exact convex_le_of_le hc₁ hc₂ hsum hpow₁ hpow₂
  · intro s; rw [hR_eq]; exact schurRankOne_convex_step hc₁ hc₂ hsum (hschur₁ s) (hschur₂ s)

/-- Convexity of the SDR feasible set of CoMP-SLP `(P4)` for `0 ≤ δ`. -/
theorem compSlp_sdr_feasible_convex {J K Ntx Nrx L Mpsk : ℕ} (ch : CompChannel J K Ntx)
    (φ : Fin (J * K) → Fin L → ℝ) (σRSq : ℝ) (α : Fin J → Fin J → ℂ)
    (a adot : Fin J → Fin Nrx → ℂ) (v : Fin J → Fin J → Fin Ntx → ℂ) (vdot : Fin J → Fin Ntx → ℂ)
    {δ : ℝ} (hδ : 0 ≤ δ) (Pt : ℝ) :
    Convex ℝ {p : (Fin L → EuclideanSpace ℂ (Fin (J * Ntx))) ×
        (Fin L → Matrix (Fin (J * Ntx)) (Fin (J * Ntx)) ℂ) × (Fin J → Fin 3 → ℝ) × ℝ × ℝ |
      CompP4SdrFeasible J K Ntx Nrx L Mpsk ch φ σRSq α a adot v vdot δ Pt
        p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2} := by
  rintro ⟨x₁, R₁, t₁, f₁, γ'₁⟩ h₁ ⟨x₂, R₂, t₂, f₂, γ'₂⟩ h₂ c₁ c₂ hc₁ hc₂ hsum
  rcases h₁ with ⟨hγ₁, hfim₁, hf₁, hschur₁, hpow₁, hci₁⟩
  rcases h₂ with ⟨hγ₂, hfim₂, hf₂, hschur₂, hpow₂, hci₂⟩
  change CompP4SdrFeasible J K Ntx Nrx L Mpsk ch φ σRSq α a adot v vdot δ Pt
    (c₁ • x₁ + c₂ • x₂) (c₁ • R₁ + c₂ • R₂) (c₁ • t₁ + c₂ • t₂)
    (c₁ * f₁ + c₂ * f₂) (c₁ * γ'₁ + c₂ * γ'₂)
  have hR_eq : c₁ • R₁ + c₂ • R₂ = fun s ↦ (c₁ : ℂ) • R₁ s + (c₂ : ℂ) • R₂ s := by
    ext s i j; simp [Complex.real_smul]
  refine ⟨add_nonneg (mul_nonneg hc₁ hγ₁) (mul_nonneg hc₂ hγ₂), ?_, ?_, ?_, ?_, ?_⟩
  · intro m l
    rw [hR_eq, slpSampleCov_comb, coe_real_smul_matrix, coe_real_smul_matrix,
      compFimOfCov_add, compFimOfCov_smul, compFimOfCov_smul]
    change (schurLmi4 (c₁ • _ + c₂ • _) l (c₁ * t₁ m l + c₂ * t₂ m l)).PosSemidef
    rw [schurLmi4_convex_comb _ _ l (t₁ m l) (t₂ m l) c₁ c₂ hsum]
    exact ((hfim₁ m l).smul hc₁).add ((hfim₂ m l).smul hc₂)
  · intro m; change c₁ * t₁ m 0 + c₂ * t₂ m 0 ≤ c₁ * f₁ + c₂ * f₂
    exact add_le_add (mul_le_mul_of_nonneg_left (hf₁ m) hc₁) (mul_le_mul_of_nonneg_left (hf₂ m) hc₂)
  · intro s; rw [hR_eq]; exact schurRankOne_convex_step hc₁ hc₂ hsum (hschur₁ s) (hschur₂ s)
  · intro m; rw [hR_eq, compSlpPower_comb]
    exact convex_le_of_le hc₁ hc₂ hsum (hpow₁ m) (hpow₂ m)
  · intro k s; dsimp only [Pi.add_apply, Pi.smul_apply]
    exact socp_ci_comb _ (x₁ s) (x₂ s) (Real.tan (mpskAngle Mpsk)) (Real.sqrt ch.sigmaCSq)
      (Real.sqrt (J : ℝ) * δ) c₁ c₂ γ'₁ γ'₂ hc₁ hc₂ (mul_nonneg (Real.sqrt_nonneg _) hδ)
      (hci₁ k s) (hci₂ k s)

end CbfAndCompSlp

/-! ### 4. Section V Complexity and Signaling Overhead Comparison -/

section ComplexityAndOverhead

/-- Interior-point method (IPM) per-iteration time complexity
`C_t = √V (C V² + C^{2.7} + V^{2.7}) log(1 / ε)` (Eq. (63)). -/
noncomputable def ipmIterComplexity (V C : ℕ) (ε : ℝ) : ℝ :=
  Real.sqrt (V : ℝ) * ((C : ℝ) * (V : ℝ) ^ 2 + (C : ℝ) ^ (2.7 : ℝ) + (V : ℝ) ^ (2.7 : ℝ)) *
    Real.log (1 / ε)

theorem ipmIterComplexity_def (V C : ℕ) (ε : ℝ) :
    ipmIterComplexity V C ε = Real.sqrt (V : ℝ) *
      ((C : ℝ) * (V : ℝ) ^ 2 + (C : ℝ) ^ (2.7 : ℝ) + (V : ℝ) ^ (2.7 : ℝ)) * Real.log (1 / ε) := rfl

/-- Positivity of interior-point iteration complexity `ipmIterComplexity V C ε` whenever `0 < V`
and `0 < ε < 1`. -/
theorem ipmIterComplexity_pos {V : ℕ} (hV : 0 < V) (C : ℕ) {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1) : 0 < ipmIterComplexity V C ε := by
  rw [ipmIterComplexity_def]
  have hVpos : (0 : ℝ) < (V : ℝ) := by exact_mod_cast hV
  have hpoly : 0 < (C : ℝ) * (V : ℝ) ^ 2 + (C : ℝ) ^ (2.7 : ℝ) + (V : ℝ) ^ (2.7 : ℝ) := by
    have h1 : 0 ≤ (C : ℝ) * (V : ℝ) ^ 2 := by positivity
    have h2 : 0 ≤ (C : ℝ) ^ (2.7 : ℝ) := Real.rpow_nonneg (Nat.cast_nonneg C) _
    linarith [Real.rpow_pos_of_pos hVpos (2.7 : ℝ)]
  exact mul_pos (mul_pos (Real.sqrt_pos.mpr hVpos) hpoly) (Real.log_pos (one_lt_one_div hε0 hε1))

/-- CoMP inter-BS signaling overhead `J (J - 1) (K (J β_h + β_S) + β_dir)` (Eq. (64)). -/
def compSignalingOverhead (J K βh βS βdir : ℕ) : ℕ :=
  J * (J - 1) * (K * (J * βh + βS) + βdir)

theorem compSignalingOverhead_def (J K βh βS βdir : ℕ) :
    compSignalingOverhead J K βh βS βdir = J * (J - 1) * (K * (J * βh + βS) + βdir) := rfl

/-- CBF inter-BS signaling overhead `J (J - 1) (K (J β_h) + β_dir)` without user-data sharing
(Eq. (65)). -/
def cbfSignalingOverhead (J K βh βdir : ℕ) : ℕ := J * (J - 1) * (K * (J * βh) + βdir)

theorem cbfSignalingOverhead_def (J K βh βdir : ℕ) :
    cbfSignalingOverhead J K βh βdir = J * (J - 1) * (K * (J * βh) + βdir) := rfl

/-- Exact additive decomposition of CoMP signaling overhead into CBF overhead plus user-data
sharing overhead `J (J - 1) K β_S`. -/
theorem compSignalingOverhead_eq_cbf_add (J K βh βS βdir : ℕ) :
    compSignalingOverhead J K βh βS βdir =
      cbfSignalingOverhead J K βh βdir + J * (J - 1) * K * βS := by
  rw [compSignalingOverhead_def, cbfSignalingOverhead_def]; ring

/-- CBF signaling overhead never exceeds CoMP signaling overhead. -/
theorem cbfSignalingOverhead_le_compSignalingOverhead (J K βh βS βdir : ℕ) :
    cbfSignalingOverhead J K βh βdir ≤ compSignalingOverhead J K βh βS βdir := by
  rw [compSignalingOverhead_eq_cbf_add]; exact Nat.le_add_right _ _

/-- Strict signaling overhead advantage of CBF over CoMP whenever `J ≥ 2`, `K ≥ 1`, and
`β_S ≥ 1`. -/
theorem cbfSignalingOverhead_lt_compSignalingOverhead {J K : ℕ} (hJ : 1 < J) (hK : 0 < K)
    (βh : ℕ) {βS : ℕ} (hβS : 0 < βS) (βdir : ℕ) :
    cbfSignalingOverhead J K βh βdir < compSignalingOverhead J K βh βS βdir := by
  rw [compSignalingOverhead_eq_cbf_add]
  exact Nat.lt_add_of_pos_right
    (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) hK) hβS)

end ComplexityAndOverhead

end Papers.arxiv_2402_18387
