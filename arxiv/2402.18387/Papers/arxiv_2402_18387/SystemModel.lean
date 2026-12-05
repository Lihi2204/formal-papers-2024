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

public import PaperLib.InformationTheory.FisherInformation.SlepianBangs
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Trace

import Mathlib.Algebra.Order.Star.Basic
import Mathlib.Analysis.Normed.Field.Basic

/-!
# Multi-Cell ISAC System Model and Slepian–Bangs Fisher Information Matrix

This module formalizes Section II of Nithin Babu, Christos Masouros, Constantinos B. Papadias,
and Yonina C. Eldar, *"Precoding for Multi-Cell ISAC: from Coordinated Beamforming to Coordinated
Multipoint and Bi-Static Sensing"* (`arXiv:2402.18387v1`).

## Main declarations

- **Spherical CSI Uncertainty Sets**:
  `Papers.arxiv_2402_18387.csiBall`,
  `Papers.arxiv_2402_18387.cbfCsiBall`,
  `Papers.arxiv_2402_18387.compCsiBall`, and norm-characterization lemmas.
- **Complex Inner-Product and Outer-Product Trace Helpers**:
  `Papers.arxiv_2402_18387.vecTransposeMul`,
  `Papers.arxiv_2402_18387.norm_vecTransposeMul_le`,
  `Papers.arxiv_2402_18387.normSq_vecTransposeMul_eq_trace`.
- **Coordinated Beamforming (CBF) Communication Model**:
  `Papers.arxiv_2402_18387.CbfChannel`,
  `Papers.arxiv_2402_18387.CbfBeamformer`,
  `Papers.arxiv_2402_18387.cbfTxCov`,
  `Papers.arxiv_2402_18387.cbfTxMatrix_cov_of_orthogonal`,
  `Papers.arxiv_2402_18387.cbfRxSignal`,
  `Papers.arxiv_2402_18387.cbfIntraInterf`,
  `Papers.arxiv_2402_18387.cbfInterInterf`,
  `Papers.arxiv_2402_18387.cbfSinr`.
- **Coordinated Multipoint (CoMP) Communication Model**:
  `Papers.arxiv_2402_18387.CompChannel`,
  `Papers.arxiv_2402_18387.CompBeamformer`,
  `Papers.arxiv_2402_18387.compTxCov`,
  `Papers.arxiv_2402_18387.blockSelect`,
  `Papers.arxiv_2402_18387.zeroPadVec`,
  `Papers.arxiv_2402_18387.compRxSignal`,
  `Papers.arxiv_2402_18387.compSinr`.
- **Bi-Static / Mono-Static Sensing and `3 × 3` Slepian–Bangs FIM**:
  `Papers.arxiv_2402_18387.targetResponse`,
  `Papers.arxiv_2402_18387.echoSignal`,
  `Papers.arxiv_2402_18387.echoSignal_one_cell`,
  `Papers.arxiv_2402_18387.slepianBangsEntry`,
  `Papers.arxiv_2402_18387.slepianBangsFim`,
  `Papers.arxiv_2402_18387.slepianBangsFim_eq_real_slepianBangs`,
  `Papers.arxiv_2402_18387.slepianBangsFim_posSemidef`.

## Source correspondence

- Equations (1)–(2), (20): CBF spherical CSI uncertainty, received signal, and SINR.
- Equations (3)–(4), (38c): CoMP spherical CSI uncertainty, virtual single-cell model, and SINR.
- Equations (5)–(7): Target response matrices, echo model, `3 × 3` FIM, and Slepian–Bangs
  formula via Wirtinger derivatives.

## Source notes

- None in Section II.A–II.B.1 definitions (see `FisherInformation.lean` and `README.md` under
  `## Formalization Notes` for conjugate and index discrepancies in Propositions 1–2).
-/

@[expose] public section

open Finset Matrix
open scoped BigOperators ComplexConjugate ComplexOrder InnerProductSpace

namespace Papers.arxiv_2402_18387

/-! ### 1. Spherical CSI Uncertainty Sets -/

section CsiUncertainty

/-- Spherical channel state information (CSI) uncertainty set `{e : ‖e‖² ≤ r²}` in `ℂ^n`. -/
def csiBall (n : ℕ) (r : ℝ) : Set (EuclideanSpace ℂ (Fin n)) :=
  {e | ‖e‖ ^ 2 ≤ r ^ 2}

theorem csiBall_def (n : ℕ) (r : ℝ) :
    csiBall n r = {e : EuclideanSpace ℂ (Fin n) | ‖e‖ ^ 2 ≤ r ^ 2} := rfl

@[simp]
theorem mem_csiBall_iff {n : ℕ} {r : ℝ} {e : EuclideanSpace ℂ (Fin n)} :
    e ∈ csiBall n r ↔ ‖e‖ ^ 2 ≤ r ^ 2 := Iff.rfl

/-- Characterization of `csiBall` in terms of Euclidean norm when `0 ≤ r`. -/
theorem mem_csiBall_iff_norm_le {n : ℕ} {r : ℝ} (hr : 0 ≤ r) {e : EuclideanSpace ℂ (Fin n)} :
    e ∈ csiBall n r ↔ ‖e‖ ≤ r := by
  rw [mem_csiBall_iff, sq_le_sq₀ (norm_nonneg e) hr]

theorem zero_mem_csiBall (n : ℕ) (r : ℝ) : (0 : EuclideanSpace ℂ (Fin n)) ∈ csiBall n r := by
  simp [sq_nonneg r]

/-- CBF per-user spherical CSI uncertainty set `ℰ_{mk} = {e : ‖e‖² ≤ δ²}`. -/
def cbfCsiBall (Ntx : ℕ) (δ : ℝ) : Set (EuclideanSpace ℂ (Fin Ntx)) :=
  csiBall Ntx δ

theorem cbfCsiBall_def (Ntx : ℕ) (δ : ℝ) :
    cbfCsiBall Ntx δ = csiBall Ntx δ := rfl

@[simp]
theorem mem_cbfCsiBall_iff {Ntx : ℕ} {δ : ℝ} {e : EuclideanSpace ℂ (Fin Ntx)} :
    e ∈ cbfCsiBall Ntx δ ↔ ‖e‖ ^ 2 ≤ δ ^ 2 := Iff.rfl

/-- CoMP per-user spherical CSI uncertainty set `ℰ_k = {e : ‖e‖² ≤ J * δ²}` in `ℂ^(J * Ntx)`. -/
def compCsiBall (J Ntx : ℕ) (δ : ℝ) : Set (EuclideanSpace ℂ (Fin (J * Ntx))) :=
  {e | ‖e‖ ^ 2 ≤ (J : ℝ) * δ ^ 2}

theorem compCsiBall_def (J Ntx : ℕ) (δ : ℝ) :
    compCsiBall J Ntx δ = {e : EuclideanSpace ℂ (Fin (J * Ntx)) | ‖e‖ ^ 2 ≤ (J : ℝ) * δ ^ 2} :=
  rfl

@[simp]
theorem mem_compCsiBall_iff {J Ntx : ℕ} {δ : ℝ} {e : EuclideanSpace ℂ (Fin (J * Ntx))} :
    e ∈ compCsiBall J Ntx δ ↔ ‖e‖ ^ 2 ≤ (J : ℝ) * δ ^ 2 := Iff.rfl

/-- Characterization of `compCsiBall` in terms of Euclidean norm `‖e‖ ≤ √J * δ` for `0 ≤ δ`. -/
theorem mem_compCsiBall_iff_norm_le {J Ntx : ℕ} {δ : ℝ} (hδ : 0 ≤ δ)
    {e : EuclideanSpace ℂ (Fin (J * Ntx))} :
    e ∈ compCsiBall J Ntx δ ↔ ‖e‖ ≤ Real.sqrt J * δ := by
  have hsq : (J : ℝ) * δ ^ 2 = (Real.sqrt J * δ) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg J)]
  rw [mem_compCsiBall_iff, hsq, sq_le_sq₀ (norm_nonneg e) (mul_nonneg (Real.sqrt_nonneg J) hδ)]

theorem zero_mem_compCsiBall (J Ntx : ℕ) (δ : ℝ) :
    (0 : EuclideanSpace ℂ (Fin (J * Ntx))) ∈ compCsiBall J Ntx δ := by
  simp [mul_nonneg (Nat.cast_nonneg J) (sq_nonneg δ)]

end CsiUncertainty

/-! ### 2. Complex Transpose Inner Product and Rank-One Trace Identities -/

section VectorTraceHelpers

/-- Unconjugated complex transpose product `uᵀ v = ∑ i, u i * v i` for vectors in `ℂ^n`. -/
def vecTransposeMul {n : ℕ} (u v : EuclideanSpace ℂ (Fin n)) : ℂ :=
  ∑ i : Fin n, u i * v i

theorem vecTransposeMul_def {n : ℕ} (u v : EuclideanSpace ℂ (Fin n)) :
    vecTransposeMul u v = ∑ i : Fin n, u i * v i := rfl

@[simp]
theorem vecTransposeMul_zero_left {n : ℕ} (v : EuclideanSpace ℂ (Fin n)) :
    vecTransposeMul 0 v = 0 := by
  simp [vecTransposeMul]

@[simp]
theorem vecTransposeMul_zero_right {n : ℕ} (u : EuclideanSpace ℂ (Fin n)) :
    vecTransposeMul u 0 = 0 := by
  simp [vecTransposeMul]

theorem vecTransposeMul_add_left {n : ℕ} (u₁ u₂ v : EuclideanSpace ℂ (Fin n)) :
    vecTransposeMul (u₁ + u₂) v = vecTransposeMul u₁ v + vecTransposeMul u₂ v := by
  simp [vecTransposeMul, add_mul, Finset.sum_add_distrib]

theorem vecTransposeMul_add_right {n : ℕ} (u v₁ v₂ : EuclideanSpace ℂ (Fin n)) :
    vecTransposeMul u (v₁ + v₂) = vecTransposeMul u v₁ + vecTransposeMul u v₂ := by
  simp [vecTransposeMul, mul_add, Finset.sum_add_distrib]

theorem vecTransposeMul_comm {n : ℕ} (u v : EuclideanSpace ℂ (Fin n)) :
    vecTransposeMul u v = vecTransposeMul v u := by
  simp only [vecTransposeMul, mul_comm]

/-- Cauchy–Schwarz inequality for `vecTransposeMul`: `‖uᵀ v‖ ≤ ‖u‖ * ‖v‖`. -/
theorem norm_vecTransposeMul_le {n : ℕ} (u v : EuclideanSpace ℂ (Fin n)) :
    ‖vecTransposeMul u v‖ ≤ ‖u‖ * ‖v‖ := by
  let uConj : EuclideanSpace ℂ (Fin n) := WithLp.toLp 2 (star u.ofLp)
  have hinner : vecTransposeMul u v = ⟪uConj, v⟫_ℂ := by
    simp [vecTransposeMul, uConj, PiLp.inner_apply, mul_comm]
  have hnorm : ‖uConj‖ = ‖u‖ := by
    rw [← sq_eq_sq₀ (norm_nonneg uConj) (norm_nonneg u)]
    simp [uConj, EuclideanSpace.norm_sq_eq]
  rw [hinner, ← hnorm]
  exact norm_inner_le_norm uConj v

private lemma trace_conjVecMulVec_mul {n : ℕ} (h : Fin n → ℂ) (W : Matrix (Fin n) (Fin n) ℂ) :
    (vecMulVec (star h) h * W).trace = ∑ i : Fin n, ∑ k : Fin n, star (h i) * h k * W k i := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, vecMulVec_apply, Pi.star_apply, mul_assoc]

/-- Rank-one quadratic identity `‖hᵀ w‖² = Re(tr((h* hᵀ)(w wᴴ)))`. -/
theorem normSq_vecTransposeMul_eq_trace {n : ℕ} (h w : EuclideanSpace ℂ (Fin n)) :
    ‖vecTransposeMul h w‖ ^ 2 =
      Complex.re ((vecMulVec (star h.ofLp) h.ofLp * vecMulVec w.ofLp (star w.ofLp)).trace) := by
  have hsq : ((‖vecTransposeMul h w‖ ^ 2 : ℝ) : ℂ) =
      star (vecTransposeMul h w) * vecTransposeMul h w := by
    simp only [Complex.star_def, Complex.conj_mul']
    norm_cast
  have hprod : star (vecTransposeMul h w) * vecTransposeMul h w =
      (vecMulVec (star h.ofLp) h.ofLp * vecMulVec w.ofLp (star w.ofLp)).trace := by
    rw [trace_conjVecMulVec_mul]
    simp only [vecTransposeMul, star_sum, star_mul, vecMulVec_apply, Pi.star_apply]
    rw [Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
    ac_rfl
  simpa only [Complex.ofReal_re] using congrArg Complex.re (hsq.trans hprod)

/-- Quadratic form identity `Re(tr((h* hᵀ) W)) = Re(hᵀ W h*)`. -/
theorem re_trace_conjVecMulVec_mul_eq {n : ℕ} (h : EuclideanSpace ℂ (Fin n))
    (W : Matrix (Fin n) (Fin n) ℂ) :
    Complex.re ((vecMulVec (star h.ofLp) h.ofLp * W).trace) =
      Complex.re (star h.ofLp ⬝ᵥ (Wᵀ *ᵥ h.ofLp)) := by
  rw [trace_conjVecMulVec_mul]
  simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply, Pi.star_apply, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
  ac_rfl

end VectorTraceHelpers

/-! ### 3. Coordinated Beamforming (CBF) Model -/

section CbfModel

/-- Nominal communication channel configuration for a `J`-cell CBF ISAC system with `K` users per
cell and `Ntx` transmit antennas per base station. -/
@[ext]
structure CbfChannel (J K Ntx : ℕ) where
  /-- Nominal channel vector `h n m k` from BS `n` to user `k` in cell `m`. -/
  h : Fin J → Fin J → Fin K → EuclideanSpace ℂ (Fin Ntx)
  /-- Receiver additive white Gaussian noise variance `σ_C²`. -/
  sigmaCSq : ℝ

/-- Block-level CBF beamforming vectors `{w_{mk}}` across `J` cells and `K` users per cell. -/
@[ext]
structure CbfBeamformer (J K Ntx : ℕ) where
  /-- Precoding vector `w m k` for user `k` in cell `m`. -/
  w : Fin J → Fin K → EuclideanSpace ℂ (Fin Ntx)

/-- Beamforming matrix `W_m ∈ ℂ^(Ntx × K)` with columns `w_{m,0}, …, w_{m,K-1}`. -/
def cbfBeamMatrix {J K Ntx : ℕ} (bf : CbfBeamformer J K Ntx) (m : Fin J) :
    Matrix (Fin Ntx) (Fin K) ℂ :=
  Matrix.of fun i k ↦ bf.w m k i

theorem cbfBeamMatrix_apply {J K Ntx : ℕ} (bf : CbfBeamformer J K Ntx) (m : Fin J)
    (i : Fin Ntx) (k : Fin K) :
    cbfBeamMatrix bf m i k = bf.w m k i := rfl

/-- Rank-one user transmit covariance matrix `W_{mk} = w_{mk} w_{mk}ᴴ`. -/
def cbfUserCov {J K Ntx : ℕ} (bf : CbfBeamformer J K Ntx) (m : Fin J) (k : Fin K) :
    Matrix (Fin Ntx) (Fin Ntx) ℂ :=
  vecMulVec (bf.w m k).ofLp (star (bf.w m k).ofLp)

theorem cbfUserCov_def {J K Ntx : ℕ} (bf : CbfBeamformer J K Ntx) (m : Fin J) (k : Fin K) :
    cbfUserCov bf m k = vecMulVec (bf.w m k).ofLp (star (bf.w m k).ofLp) := rfl

theorem cbfUserCov_posSemidef {J K Ntx : ℕ} (bf : CbfBeamformer J K Ntx) (m : Fin J) (k : Fin K) :
    (cbfUserCov bf m k).PosSemidef :=
  Matrix.posSemidef_vecMulVec_self_star _

/-- Base station transmit covariance matrix `R_{X_m} = ∑ k, w_{mk} w_{mk}ᴴ`. -/
def cbfTxCov {J K Ntx : ℕ} (bf : CbfBeamformer J K Ntx) (m : Fin J) :
    Matrix (Fin Ntx) (Fin Ntx) ℂ :=
  ∑ k : Fin K, cbfUserCov bf m k

theorem cbfTxCov_def {J K Ntx : ℕ} (bf : CbfBeamformer J K Ntx) (m : Fin J) :
    cbfTxCov bf m = ∑ k : Fin K, cbfUserCov bf m k := rfl

/-- Identity `R_{X_m} = W_m W_mᴴ` relating sum of rank-one covariances to beamforming matrix. -/
theorem cbfTxCov_eq_beamMatrix_mul_conjTranspose {J K Ntx : ℕ}
    (bf : CbfBeamformer J K Ntx) (m : Fin J) :
    cbfTxCov bf m = cbfBeamMatrix bf m * (cbfBeamMatrix bf m)ᴴ := by
  ext i j
  simp [cbfTxCov, cbfUserCov, cbfBeamMatrix, Matrix.sum_apply, Matrix.mul_apply, vecMulVec_apply]

theorem cbfTxCov_posSemidef {J K Ntx : ℕ} (bf : CbfBeamformer J K Ntx) (m : Fin J) :
    (cbfTxCov bf m).PosSemidef :=
  Matrix.posSemidef_sum Finset.univ fun k _ ↦ cbfUserCov_posSemidef bf m k

/-- Transmitted space-time waveform matrix `X_m = W_m S_m ∈ ℂ^(Ntx × L)` for BS `m`. -/
def cbfTxMatrix {J K Ntx L : ℕ} (bf : CbfBeamformer J K Ntx)
    (S : Fin J → Matrix (Fin K) (Fin L) ℂ) (m : Fin J) :
    Matrix (Fin Ntx) (Fin L) ℂ :=
  cbfBeamMatrix bf m * S m

theorem cbfTxMatrix_def {J K Ntx L : ℕ} (bf : CbfBeamformer J K Ntx)
    (S : Fin J → Matrix (Fin K) (Fin L) ℂ) (m : Fin J) :
    cbfTxMatrix bf S m = cbfBeamMatrix bf m * S m := rfl

/-- Under orthogonal data streams `(1 / L) • (S_m S_mᴴ) = I_K`, the sample transmit covariance
`(1 / L) • (X_m X_mᴴ)` equals `R_{X_m} = W_m W_mᴴ`. -/
theorem cbfTxMatrix_cov_of_orthogonal {J K Ntx L : ℕ} (bf : CbfBeamformer J K Ntx)
    (S : Fin J → Matrix (Fin K) (Fin L) ℂ) (m : Fin J)
    (hS : ((1 : ℂ) / (L : ℂ)) • (S m * (S m)ᴴ) = 1) :
    ((1 : ℂ) / (L : ℂ)) • (cbfTxMatrix bf S m * (cbfTxMatrix bf S m)ᴴ) = cbfTxCov bf m := by
  calc
    ((1 : ℂ) / (L : ℂ)) • (cbfTxMatrix bf S m * (cbfTxMatrix bf S m)ᴴ)
      = cbfBeamMatrix bf m * (((1 : ℂ) / (L : ℂ)) • (S m * (S m)ᴴ)) *
          (cbfBeamMatrix bf m)ᴴ := by
        simp only [cbfTxMatrix_def, Matrix.conjTranspose_mul, Matrix.mul_smul,
          Matrix.smul_mul, Matrix.mul_assoc]
    _ = cbfTxCov bf m := by
        rw [hS, Matrix.mul_one, cbfTxCov_eq_beamMatrix_mul_conjTranspose]

/-- Received signal vector `y_{mk}^C ∈ ℂ^(1 × L)` at user `U_{mk}` in CBF mode (Eq. (2)). -/
def cbfRxSignal {J K Ntx L : ℕ} (ch : CbfChannel J K Ntx) (bf : CbfBeamformer J K Ntx)
    (S : Fin J → Matrix (Fin K) (Fin L) ℂ) (e : EuclideanSpace ℂ (Fin Ntx))
    (z : Matrix (Fin 1) (Fin L) ℂ) (m : Fin J) (k : Fin K) :
    Matrix (Fin 1) (Fin L) ℂ :=
  let hTilde : Fin J → Matrix (Fin 1) (Fin Ntx) ℂ :=
    fun n ↦ Matrix.of fun _ i ↦ (ch.h n m k + e) i
  hTilde m * cbfTxMatrix bf S m +
    (∑ n ∈ Finset.univ.erase m, hTilde n * cbfTxMatrix bf S n) + z

theorem cbfRxSignal_def {J K Ntx L : ℕ} (ch : CbfChannel J K Ntx) (bf : CbfBeamformer J K Ntx)
    (S : Fin J → Matrix (Fin K) (Fin L) ℂ) (e : EuclideanSpace ℂ (Fin Ntx))
    (z : Matrix (Fin 1) (Fin L) ℂ) (m : Fin J) (k : Fin K) :
    cbfRxSignal ch bf S e z m k =
      (Matrix.of fun (_ : Fin 1) i ↦ (ch.h m m k + e) i) * cbfTxMatrix bf S m +
        (∑ n ∈ Finset.univ.erase m,
          (Matrix.of fun (_ : Fin 1) i ↦ (ch.h n m k + e) i) * cbfTxMatrix bf S n) + z := rfl

/-- Intra-cell interference `InCI_{mk}(e_{mk}) = ∑_{l ≠ k} |(h_{m,mk} + e_{mk})ᵀ w_{ml}|²`. -/
noncomputable def cbfIntraInterf {J K Ntx : ℕ} (ch : CbfChannel J K Ntx)
    (bf : CbfBeamformer J K Ntx) (m : Fin J) (k : Fin K)
    (e : EuclideanSpace ℂ (Fin Ntx)) : ℝ :=
  ∑ l ∈ Finset.univ.erase k, ‖vecTransposeMul (ch.h m m k + e) (bf.w m l)‖ ^ 2

theorem cbfIntraInterf_def {J K Ntx : ℕ} (ch : CbfChannel J K Ntx) (bf : CbfBeamformer J K Ntx)
    (m : Fin J) (k : Fin K) (e : EuclideanSpace ℂ (Fin Ntx)) :
    cbfIntraInterf ch bf m k e =
      ∑ l ∈ Finset.univ.erase k, ‖vecTransposeMul (ch.h m m k + e) (bf.w m l)‖ ^ 2 := rfl

theorem cbfIntraInterf_nonneg {J K Ntx : ℕ} (ch : CbfChannel J K Ntx) (bf : CbfBeamformer J K Ntx)
    (m : Fin J) (k : Fin K) (e : EuclideanSpace ℂ (Fin Ntx)) :
    0 ≤ cbfIntraInterf ch bf m k e :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Inter-cell interference from cell `n` to user `U_{mk}`,
`ICI_{n,mk}(e_{mk}) = ∑_{l=1}^K |(h_{n,mk} + e_{mk})ᵀ w_{nl}|²`. -/
noncomputable def cbfInterInterfFrom {J K Ntx : ℕ} (ch : CbfChannel J K Ntx)
    (bf : CbfBeamformer J K Ntx) (n m : Fin J) (k : Fin K)
    (e : EuclideanSpace ℂ (Fin Ntx)) : ℝ :=
  ∑ l : Fin K, ‖vecTransposeMul (ch.h n m k + e) (bf.w n l)‖ ^ 2

theorem cbfInterInterfFrom_def {J K Ntx : ℕ} (ch : CbfChannel J K Ntx)
    (bf : CbfBeamformer J K Ntx) (n m : Fin J) (k : Fin K) (e : EuclideanSpace ℂ (Fin Ntx)) :
    cbfInterInterfFrom ch bf n m k e =
      ∑ l : Fin K, ‖vecTransposeMul (ch.h n m k + e) (bf.w n l)‖ ^ 2 := rfl

theorem cbfInterInterfFrom_nonneg {J K Ntx : ℕ} (ch : CbfChannel J K Ntx)
    (bf : CbfBeamformer J K Ntx) (n m : Fin J) (k : Fin K) (e : EuclideanSpace ℂ (Fin Ntx)) :
    0 ≤ cbfInterInterfFrom ch bf n m k e :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Total inter-cell interference `∑_{n ≠ m} ICI_{n,mk}(e_{mk})` experienced by user `U_{mk}`. -/
noncomputable def cbfInterInterf {J K Ntx : ℕ} (ch : CbfChannel J K Ntx)
    (bf : CbfBeamformer J K Ntx) (m : Fin J) (k : Fin K)
    (e : EuclideanSpace ℂ (Fin Ntx)) : ℝ :=
  ∑ n ∈ Finset.univ.erase m, cbfInterInterfFrom ch bf n m k e

theorem cbfInterInterf_def {J K Ntx : ℕ} (ch : CbfChannel J K Ntx) (bf : CbfBeamformer J K Ntx)
    (m : Fin J) (k : Fin K) (e : EuclideanSpace ℂ (Fin Ntx)) :
    cbfInterInterf ch bf m k e =
      ∑ n ∈ Finset.univ.erase m, cbfInterInterfFrom ch bf n m k e := rfl

theorem cbfInterInterf_nonneg {J K Ntx : ℕ} (ch : CbfChannel J K Ntx) (bf : CbfBeamformer J K Ntx)
    (m : Fin J) (k : Fin K) (e : EuclideanSpace ℂ (Fin Ntx)) :
    0 ≤ cbfInterInterf ch bf m k e :=
  Finset.sum_nonneg fun n _ ↦ cbfInterInterfFrom_nonneg ch bf n m k e

@[simp]
theorem cbfInterInterf_one_cell {K Ntx : ℕ} (ch : CbfChannel 1 K Ntx) (bf : CbfBeamformer 1 K Ntx)
    (m : Fin 1) (k : Fin K) (e : EuclideanSpace ℂ (Fin Ntx)) :
    cbfInterInterf ch bf m k e = 0 := by
  have hem : Finset.univ.erase m = ∅ := by
    ext x
    simp [Fin.eq_zero x, Fin.eq_zero m]
  rw [cbfInterInterf, hem, Finset.sum_empty]

/-- Received SINR `γ_{mk}(e_{mk})` at user `U_{mk}` in CBF mode (Eq. (20)). -/
noncomputable def cbfSinr {J K Ntx : ℕ} (ch : CbfChannel J K Ntx) (bf : CbfBeamformer J K Ntx)
    (m : Fin J) (k : Fin K) (e : EuclideanSpace ℂ (Fin Ntx)) : ℝ :=
  ‖vecTransposeMul (ch.h m m k + e) (bf.w m k)‖ ^ 2 /
    (cbfIntraInterf ch bf m k e + cbfInterInterf ch bf m k e + ch.sigmaCSq)

theorem cbfSinr_def {J K Ntx : ℕ} (ch : CbfChannel J K Ntx) (bf : CbfBeamformer J K Ntx)
    (m : Fin J) (k : Fin K) (e : EuclideanSpace ℂ (Fin Ntx)) :
    cbfSinr ch bf m k e =
      ‖vecTransposeMul (ch.h m m k + e) (bf.w m k)‖ ^ 2 /
        (cbfIntraInterf ch bf m k e + cbfInterInterf ch bf m k e + ch.sigmaCSq) := rfl

theorem cbfSinr_nonneg {J K Ntx : ℕ} (ch : CbfChannel J K Ntx) (bf : CbfBeamformer J K Ntx)
    (hσ : 0 ≤ ch.sigmaCSq) (m : Fin J) (k : Fin K) (e : EuclideanSpace ℂ (Fin Ntx)) :
    0 ≤ cbfSinr ch bf m k e :=
  div_nonneg (sq_nonneg _)
    (add_nonneg (add_nonneg (cbfIntraInterf_nonneg ch bf m k e)
      (cbfInterInterf_nonneg ch bf m k e)) hσ)

end CbfModel

/-! ### 4. Coordinated Multipoint (CoMP) Model and Block Selection Matrices -/

section CompModel

/-- Virtual single-cell CoMP channel configuration for `J * K` total users and `N = J * Ntx`
antennas (Eqs. (3)–(4)). -/
@[ext]
structure CompChannel (J K Ntx : ℕ) where
  /-- Nominal stacked channel vector `h_k ∈ ℂ^(J * Ntx)` to user `k`. -/
  h : Fin (J * K) → EuclideanSpace ℂ (Fin (J * Ntx))
  /-- Receiver additive white Gaussian noise variance `σ_C²`. -/
  sigmaCSq : ℝ

/-- CoMP joint beamforming vectors `{w_k}` for `k ∈ Fin (J * K)` in `ℂ^(J * Ntx)`. -/
@[ext]
structure CompBeamformer (J K Ntx : ℕ) where
  /-- Joint precoding vector `w_k` for virtual user `k`. -/
  w : Fin (J * K) → EuclideanSpace ℂ (Fin (J * Ntx))

/-- CoMP per-user rank-one covariance `W_k = w_k w_kᴴ ∈ ℂ^(N × N)` where `N = J * Ntx`. -/
def compUserCov {J K Ntx : ℕ} (bf : CompBeamformer J K Ntx) (k : Fin (J * K)) :
    Matrix (Fin (J * Ntx)) (Fin (J * Ntx)) ℂ :=
  vecMulVec (bf.w k).ofLp (star (bf.w k).ofLp)

theorem compUserCov_def {J K Ntx : ℕ} (bf : CompBeamformer J K Ntx) (k : Fin (J * K)) :
    compUserCov bf k = vecMulVec (bf.w k).ofLp (star (bf.w k).ofLp) := rfl

theorem compUserCov_posSemidef {J K Ntx : ℕ} (bf : CompBeamformer J K Ntx) (k : Fin (J * K)) :
    (compUserCov bf k).PosSemidef :=
  Matrix.posSemidef_vecMulVec_self_star _

/-- CoMP total transmit covariance matrix `R_X = ∑_{k=1}^{JK} W_k ∈ ℂ^(N × N)`. -/
def compTxCov {J K Ntx : ℕ} (bf : CompBeamformer J K Ntx) :
    Matrix (Fin (J * Ntx)) (Fin (J * Ntx)) ℂ :=
  ∑ k : Fin (J * K), compUserCov bf k

theorem compTxCov_def {J K Ntx : ℕ} (bf : CompBeamformer J K Ntx) :
    compTxCov bf = ∑ k : Fin (J * K), compUserCov bf k := rfl

theorem compTxCov_posSemidef {J K Ntx : ℕ} (bf : CompBeamformer J K Ntx) :
    (compTxCov bf).PosSemidef :=
  Matrix.posSemidef_sum Finset.univ fun k _ ↦ compUserCov_posSemidef bf k

/-- Block selection diagonal matrix `D_m = diag(0_{Ntx}, …, I_{Ntx}, …, 0_{Ntx}) ∈ ℂ^(N × N)`
selecting the `m`-th BS's `Ntx` transmit antennas out of `N = J * Ntx`. -/
def blockSelect (J Ntx : ℕ) (m : Fin J) :
    Matrix (Fin (J * Ntx)) (Fin (J * Ntx)) ℂ :=
  Matrix.diagonal fun idx ↦ if idx.divNat = m then 1 else 0

theorem blockSelect_def (J Ntx : ℕ) (m : Fin J) :
    blockSelect J Ntx m =
      Matrix.diagonal fun idx ↦ if idx.divNat = m then 1 else 0 := rfl

@[simp]
theorem blockSelect_apply (J Ntx : ℕ) (m : Fin J) (i j : Fin (J * Ntx)) :
    blockSelect J Ntx m i j =
      if i = j then (if i.divNat = m then 1 else 0) else 0 := by
  by_cases hij : i = j
  · subst hij
    simp [blockSelect]
  · simp [blockSelect, hij]

theorem blockSelect_isHermitian (J Ntx : ℕ) (m : Fin J) :
    (blockSelect J Ntx m).IsHermitian := by
  refine Matrix.isHermitian_diagonal_of_self_adjoint _ (funext fun idx ↦ ?_)
  change star (if idx.divNat = m then (1 : ℂ) else 0) = if idx.divNat = m then 1 else 0
  rw [apply_ite star, star_one, star_zero]

@[simp]
theorem blockSelect_conjTranspose (J Ntx : ℕ) (m : Fin J) :
    (blockSelect J Ntx m)ᴴ = blockSelect J Ntx m :=
  (blockSelect_isHermitian J Ntx m).eq

@[simp]
theorem blockSelect_mul_self (J Ntx : ℕ) (m : Fin J) :
    blockSelect J Ntx m * blockSelect J Ntx m = blockSelect J Ntx m := by
  ext i j
  by_cases hij : i = j
  · subst hij
    by_cases hm : i.divNat = m <;> simp [blockSelect, hm]
  · simp [blockSelect, hij]

theorem blockSelect_mul_ne {J Ntx : ℕ} {m n : Fin J} (hmn : m ≠ n) :
    blockSelect J Ntx m * blockSelect J Ntx n = 0 := by
  ext i j
  by_cases hij : i = j
  · subst hij
    by_cases hm : i.divNat = m
    · simp [blockSelect, hm, hmn]
    · simp [blockSelect, hm]
  · simp [blockSelect, hij]

theorem sum_blockSelect (J Ntx : ℕ) :
    ∑ m : Fin J, blockSelect J Ntx m = 1 := by
  ext i j
  by_cases hij : i = j
  · subst hij
    simp [Matrix.sum_apply, blockSelect]
  · simp [Matrix.sum_apply, hij]

/-- Zero-padded steering vector `v'_{nm} = [0; …; v_{nm}; …; 0] ∈ ℂ^(J * Ntx)` placing
`v_{nm} ∈ ℂ^Ntx` in the `n`-th BS block. -/
def zeroPadVec (J Ntx : ℕ) (n : Fin J) (v : Fin Ntx → ℂ) : Fin (J * Ntx) → ℂ :=
  fun idx ↦ if idx.divNat = n then v idx.modNat else 0

theorem zeroPadVec_def (J Ntx : ℕ) (n : Fin J) (v : Fin Ntx → ℂ) (idx : Fin (J * Ntx)) :
    zeroPadVec J Ntx n v idx =
      if idx.divNat = n then v idx.modNat else 0 := rfl

@[simp]
theorem blockSelect_mulVec_zeroPadVec_self (J Ntx : ℕ) (n : Fin J) (v : Fin Ntx → ℂ) :
    blockSelect J Ntx n *ᵥ zeroPadVec J Ntx n v = zeroPadVec J Ntx n v := by
  ext idx
  rw [blockSelect_def, Matrix.mulVec_diagonal, zeroPadVec_def]
  by_cases hn : idx.divNat = n <;> simp [hn]

theorem blockSelect_mulVec_zeroPadVec_ne {J Ntx : ℕ} {m n : Fin J} (hmn : m ≠ n)
    (v : Fin Ntx → ℂ) :
    blockSelect J Ntx m *ᵥ zeroPadVec J Ntx n v = 0 := by
  ext idx
  rw [blockSelect_def, Matrix.mulVec_diagonal, zeroPadVec_def, Pi.zero_apply]
  by_cases hm : idx.divNat = m
  · simp [hm, hmn]
  · simp [hm]

/-- Single-cell (`J = 1`) reduction: `blockSelect 1 Ntx 0 = 1`. -/
@[simp]
theorem blockSelect_one_cell (Ntx : ℕ) (m : Fin 1) :
    blockSelect 1 Ntx m = 1 := by
  obtain rfl : m = 0 := Fin.eq_zero m
  ext i j
  have hi : i.divNat = 0 := Fin.eq_zero _
  by_cases hij : i = j
  · subst hij
    simp [hi]
  · simp [hij]

/-- CoMP received signal `y_k^C = (h_k + e_k)ᵀ X + z_k^C` at virtual user `k` (Eq. (4)). -/
def compRxSignal {J K Ntx L : ℕ} (ch : CompChannel J K Ntx)
    (X : Matrix (Fin (J * Ntx)) (Fin L) ℂ) (e : EuclideanSpace ℂ (Fin (J * Ntx)))
    (z : Matrix (Fin 1) (Fin L) ℂ) (k : Fin (J * K)) :
    Matrix (Fin 1) (Fin L) ℂ :=
  (Matrix.of fun (_ : Fin 1) i ↦ (ch.h k + e) i) * X + z

theorem compRxSignal_def {J K Ntx L : ℕ} (ch : CompChannel J K Ntx)
    (X : Matrix (Fin (J * Ntx)) (Fin L) ℂ) (e : EuclideanSpace ℂ (Fin (J * Ntx)))
    (z : Matrix (Fin 1) (Fin L) ℂ) (k : Fin (J * K)) :
    compRxSignal ch X e z k = (Matrix.of fun (_ : Fin 1) i ↦ (ch.h k + e) i) * X + z := rfl

/-- CoMP received SINR `γ_k(e_k) = |(h_k + e_k)ᵀ w_k|² / (∑_{l ≠ k} |(h_k + e_k)ᵀ w_l|² + σ_C²)`
at virtual user `k` (Eq. (38c)). -/
noncomputable def compSinr {J K Ntx : ℕ} (ch : CompChannel J K Ntx)
    (bf : CompBeamformer J K Ntx) (k : Fin (J * K))
    (e : EuclideanSpace ℂ (Fin (J * Ntx))) : ℝ :=
  ‖vecTransposeMul (ch.h k + e) (bf.w k)‖ ^ 2 /
    ((∑ l ∈ Finset.univ.erase k, ‖vecTransposeMul (ch.h k + e) (bf.w l)‖ ^ 2) + ch.sigmaCSq)

theorem compSinr_def {J K Ntx : ℕ} (ch : CompChannel J K Ntx) (bf : CompBeamformer J K Ntx)
    (k : Fin (J * K)) (e : EuclideanSpace ℂ (Fin (J * Ntx))) :
    compSinr ch bf k e =
      ‖vecTransposeMul (ch.h k + e) (bf.w k)‖ ^ 2 /
        ((∑ l ∈ Finset.univ.erase k, ‖vecTransposeMul (ch.h k + e) (bf.w l)‖ ^ 2) +
          ch.sigmaCSq) := rfl

theorem compSinr_nonneg {J K Ntx : ℕ} (ch : CompChannel J K Ntx) (bf : CompBeamformer J K Ntx)
    (hσ : 0 ≤ ch.sigmaCSq) (k : Fin (J * K)) (e : EuclideanSpace ℂ (Fin (J * Ntx))) :
    0 ≤ compSinr ch bf k e :=
  div_nonneg (sq_nonneg _)
    (add_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hσ)

end CompModel

/-! ### 5. Sensing Channel Model and `3 × 3` Slepian–Bangs Fisher Information Matrix -/

section SensingAndFim

/-- Target response matrix `G_{nm} = α_{nm} a_{mm} v_{nm}ᵀ ∈ ℂ^(Nrx × Ntx)` at BS `m` from
BS `n`'s transmission (Eq. (5)). -/
def targetResponse {Nrx Ntx : ℕ} (α : ℂ) (a : Fin Nrx → ℂ) (v : Fin Ntx → ℂ) :
    Matrix (Fin Nrx) (Fin Ntx) ℂ :=
  α • vecMulVec a v

theorem targetResponse_def {Nrx Ntx : ℕ} (α : ℂ) (a : Fin Nrx → ℂ) (v : Fin Ntx → ℂ) :
    targetResponse α a v = α • vecMulVec a v := rfl

@[simp]
theorem targetResponse_apply {Nrx Ntx : ℕ} (α : ℂ) (a : Fin Nrx → ℂ) (v : Fin Ntx → ℂ)
    (r : Fin Nrx) (c : Fin Ntx) :
    targetResponse α a v r c = α * a r * v c := by
  simp [targetResponse, vecMulVec_apply, mul_assoc]

/-- Reflected sensing echo signal `Y_m^I = G_{mm} X_m + ∑_{n ≠ m} G_{nm} X_n + Z_m^R` at BS `m`
(Eq. (5)). -/
def echoSignal {J Nrx Ntx L : ℕ}
    (G : Fin J → Fin J → Matrix (Fin Nrx) (Fin Ntx) ℂ)
    (X : Fin J → Matrix (Fin Ntx) (Fin L) ℂ)
    (Z : Matrix (Fin Nrx) (Fin L) ℂ) (m : Fin J) :
    Matrix (Fin Nrx) (Fin L) ℂ :=
  G m m * X m + (∑ n ∈ Finset.univ.erase m, G n m * X n) + Z

theorem echoSignal_def {J Nrx Ntx L : ℕ}
    (G : Fin J → Fin J → Matrix (Fin Nrx) (Fin Ntx) ℂ)
    (X : Fin J → Matrix (Fin Ntx) (Fin L) ℂ)
    (Z : Matrix (Fin Nrx) (Fin L) ℂ) (m : Fin J) :
    echoSignal G X Z m = G m m * X m + (∑ n ∈ Finset.univ.erase m, G n m * X n) + Z := rfl

/-- Single-cell (`J = 1`) reduction of Eq. (5): inter-cell reflection vanishes and
`Y_0^I = G_{00} X_0 + Z_0^R`. -/
@[simp]
theorem echoSignal_one_cell {Nrx Ntx L : ℕ}
    (G : Fin 1 → Fin 1 → Matrix (Fin Nrx) (Fin Ntx) ℂ)
    (X : Fin 1 → Matrix (Fin Ntx) (Fin L) ℂ)
    (Z : Matrix (Fin Nrx) (Fin L) ℂ) (m : Fin 1) :
    echoSignal G X Z m = G 0 0 * X 0 + Z := by
  obtain rfl : m = 0 := Fin.eq_zero m
  have hem : Finset.univ.erase (0 : Fin 1) = ∅ := by
    ext x
    simp [Fin.eq_zero x]
  rw [echoSignal, hem, Finset.sum_empty, add_zero]

/-- Slepian–Bangs Fisher information bilinear form `Flp = tr((dμ / dζ_l)ᴴ C⁻¹ (dμ / dζ_p))`
(Eq. (7)), recalling `InformationTheory.slepianBangsEntry`. -/
abbrev slepianBangsEntry {Nrx L : ℕ} (Cinv : Matrix (Fin Nrx) (Fin Nrx) ℂ)
    (dmu1 dmu2 : Matrix (Fin Nrx) (Fin L) ℂ) : ℂ :=
  InformationTheory.slepianBangsEntry Cinv dmu1 dmu2

theorem slepianBangsEntry_def {Nrx L : ℕ} (Cinv : Matrix (Fin Nrx) (Fin Nrx) ℂ)
    (dmu1 dmu2 : Matrix (Fin Nrx) (Fin L) ℂ) :
    slepianBangsEntry Cinv dmu1 dmu2 = (dmu1ᴴ * Cinv * dmu2).trace :=
  InformationTheory.slepianBangsEntry_def Cinv dmu1 dmu2

theorem slepianBangsEntry_smul_left {Nrx L : ℕ} (Cinv : Matrix (Fin Nrx) (Fin Nrx) ℂ)
    (c : ℂ) (dmu1 dmu2 : Matrix (Fin Nrx) (Fin L) ℂ) :
    slepianBangsEntry Cinv (c • dmu1) dmu2 = star c * slepianBangsEntry Cinv dmu1 dmu2 :=
  InformationTheory.slepianBangsEntry_smul_left Cinv c dmu1 dmu2

theorem slepianBangsEntry_smul_right {Nrx L : ℕ} (Cinv : Matrix (Fin Nrx) (Fin Nrx) ℂ)
    (c : ℂ) (dmu1 dmu2 : Matrix (Fin Nrx) (Fin L) ℂ) :
    slepianBangsEntry Cinv dmu1 (c • dmu2) = c * slepianBangsEntry Cinv dmu1 dmu2 :=
  InformationTheory.slepianBangsEntry_smul_right Cinv c dmu1 dmu2

theorem slepianBangsEntry_conj {Nrx L : ℕ} {Cinv : Matrix (Fin Nrx) (Fin Nrx) ℂ}
    (hC : Cinv.IsHermitian) (dmu1 dmu2 : Matrix (Fin Nrx) (Fin L) ℂ) :
    star (slepianBangsEntry Cinv dmu1 dmu2) = slepianBangsEntry Cinv dmu2 dmu1 :=
  InformationTheory.slepianBangsEntry_conj hC dmu1 dmu2

/-- Real `3 × 3` Fisher Information Matrix `F_{m,*}` for `(θ_{mm}, α_{mm}^R, α_{mm}^I)`
(Eq. (6)), recalling `InformationTheory.slepianBangsFim`. -/
abbrev slepianBangsFim (F11 F12 F22 : ℂ) : Matrix (Fin 3) (Fin 3) ℝ :=
  InformationTheory.slepianBangsFim F11 F12 F22

theorem slepianBangsFim_def (F11 F12 F22 : ℂ) :
    slepianBangsFim F11 F12 F22 =
      (2 : ℝ) • Matrix.of
        ![![F11.re, F12.re, -F12.im],
          ![F12.re, F22.re, -F22.im],
          ![-F12.im, -F22.im, F22.re]] :=
  InformationTheory.slepianBangsFim_def F11 F12 F22

theorem slepianBangsFim_isHermitian (F11 F12 F22 : ℂ) :
    (slepianBangsFim F11 F12 F22).IsHermitian :=
  InformationTheory.slepianBangsFim_isHermitian F11 F12 F22

/-- Wirtinger derivation of Eq. (6) from Eq. (7): when `Cinv` is Hermitian and
`∂μ / ∂α^I = j • (∂μ / ∂α^R)`, every entry `(p, q)` of `slepianBangsFim F11 F12 F22` equals
`2 * Re(tr((∂μ / ∂ζ_p)ᴴ Cinv (∂μ / ∂ζ_q)))`. -/
theorem slepianBangsFim_eq_real_slepianBangs {Nrx L : ℕ}
    {Cinv : Matrix (Fin Nrx) (Fin Nrx) ℂ} (hC : Cinv.IsHermitian)
    (dmuTheta dmuAlphaR dmuAlphaI : Matrix (Fin Nrx) (Fin L) ℂ)
    (hW : dmuAlphaI = Complex.I • dmuAlphaR) (p q : Fin 3) :
    let F11 := slepianBangsEntry Cinv dmuTheta dmuTheta
    let F12 := slepianBangsEntry Cinv dmuTheta dmuAlphaR
    let F22 := slepianBangsEntry Cinv dmuAlphaR dmuAlphaR
    let dmu : Fin 3 → Matrix (Fin Nrx) (Fin L) ℂ := ![dmuTheta, dmuAlphaR, dmuAlphaI]
    slepianBangsFim F11 F12 F22 p q =
      2 * Complex.re (slepianBangsEntry Cinv (dmu p) (dmu q)) :=
  InformationTheory.slepianBangsFim_eq_real_slepianBangs hC hW p q

/-- Positive semidefiniteness of the `3 × 3` Slepian–Bangs FIM `F_{m,*}` whenever `Cinv` is
Hermitian positive semidefinite and `∂μ / ∂α^I = j • (∂μ / ∂α^R)`. -/
theorem slepianBangsFim_posSemidef {Nrx L : ℕ}
    {Cinv : Matrix (Fin Nrx) (Fin Nrx) ℂ} (hC : Cinv.PosSemidef)
    (dmuTheta dmuAlphaR dmuAlphaI : Matrix (Fin Nrx) (Fin L) ℂ)
    (hW : dmuAlphaI = Complex.I • dmuAlphaR) :
    let F11 := slepianBangsEntry Cinv dmuTheta dmuTheta
    let F12 := slepianBangsEntry Cinv dmuTheta dmuAlphaR
    let F22 := slepianBangsEntry Cinv dmuAlphaR dmuAlphaR
    (slepianBangsFim F11 F12 F22).PosSemidef :=
  InformationTheory.slepianBangsFim_posSemidef hC hW

end SensingAndFim

end Papers.arxiv_2402_18387
