module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Yuan Liu, Ruichen Zhang, Ruihong Jiang, Yongdong Zhu, Huimin Hu, Qiang Ni, Zesong Fei, and
Dusit Niyato, "STAR-RIS Enabled ISAC Systems: Joint Rate Splitting and Beamforming
Optimization", arXiv:2411.09154 (v1), https://arxiv.org/abs/2411.09154v1. Original paper
copyright (c) 2024 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2411_09154.SystemModel
public import Mathlib.LinearAlgebra.Matrix.Rank
public import TauCeti.Analysis.Matrix.GramFactorization

/-!
# Active Beamforming SDR and Spectral Rank-One Equivalence ($\mathbf{P_{B1}}$)

Formalization of the semidefinite relaxation (SDR) active precoder variables, spectral rank-one
factorization, active SDR rate functions (both physical and literal printed denominators), and
exact equivalence between $\mathbf{P_A}$ (at fixed energy-conserving STAR-RIS) and rank-constrained
subproblem $\mathbf{P_{B1}}$ from Section III-B of `arXiv:2411.09154v1`.

All declarations in this module are proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2411_09154.SdrPrecoders`,
  `Papers.arxiv_2411_09154.SdrPrecoders.transmitCov`,
  `Papers.arxiv_2411_09154.SdrPrecoders.totalPower`,
  `Papers.arxiv_2411_09154.SdrPrecoders.IsPsd`,
  `Papers.arxiv_2411_09154.SdrPrecoders.IsRankOne`,
  `Papers.arxiv_2411_09154.SdrPrecoders.IsRankLeOne`,
  `Papers.arxiv_2411_09154.RsmaPrecoders.toSdrPrecoders`: matrix covariance precoders for active
  SDR and canonical embedding of rank-one RSMA precoders.
- `Papers.arxiv_2411_09154.exists_vecMulVec_of_posSemidef_rank_le_one`,
  `Papers.arxiv_2411_09154.feasiblePB1RankLeOne_toSdrPrecoders_iff`,
  `Papers.arxiv_2411_09154.exists_rsmaPrecoders_of_feasiblePB1RankLeOne`: spectral rank-one
  factorization and exact equivalence between $\mathbf{P_A}$ and rank-constrained $\mathbf{P_{B1}}$.

## Source correspondence

- Subproblem $\mathbf{P_{B1}}$, `(9a)`–`(9e)` (`\label{ccs_1}`,
  `TCCN-double_column.tex:771-803`): `SdrPrecoders`, `FeasiblePB1Sdr`, `FeasiblePB1RankLeOne`,
  `FeasiblePB1RankOne`, `FeasiblePB1Lit`.

## Source notes

- Eqs. `(9d)`–`(9e)` sum $\mathrm{Tr}(\mathbf{H}_k \mathbf{W}_0)$ inside the user index loop;
  both physical (`sdrCommonRate`, `sdrPrivateRate`) and literal (`sdrCommonRateLit`,
  `sdrPrivateRateLit`) forms are defined here and compared in `SensingElimination.lean` and
  `ActiveErrata.lean`.
-/

public section

namespace Papers.arxiv_2411_09154

open scoped Matrix ComplexConjugate ComplexOrder

/-! ### 1. Semidefinite Relaxation (SDR) and Spectral Rank-One Factorization -/

/-- Hermitian matrix precoder variables $\{\mathbf{W}_c, \mathbf{W}_{\mathrm{p},k}, \mathbf{W}_0\}$
and common-rate allocation $\{c_k\}$ for the semidefinite relaxation of active BS beamforming. -/
@[ext]
structure SdrPrecoders (N K : ℕ) where
  /-- Common-stream transmit covariance matrix $\mathbf{W}_c \in \mathbb{C}^{N \times N}$. -/
  wC : Matrix (Fin N) (Fin N) ℂ
  /-- Private-stream transmit covariance matrices
  $\mathbf{W}_{\mathrm{p},k} \in \mathbb{C}^{N \times N}$. -/
  wP : Fin K → Matrix (Fin N) (Fin N) ℂ
  /-- Dedicated sensing transmit covariance matrix $\mathbf{W}_0 \in \mathbb{C}^{N \times N}$. -/
  w0 : Matrix (Fin N) (Fin N) ℂ
  /-- Common rate allocation $c_k \in \mathbb{R}$ assigned to GT $k$. -/
  c : Fin K → ℝ

namespace SdrPrecoders

variable {N K : ℕ}

/-- Total BS transmit covariance matrix
$\mathbf{Q} = \mathbf{W}_c + \sum_{k=1}^K \mathbf{W}_{\mathrm{p},k} + \mathbf{W}_0$. -/
noncomputable def transmitCov (sdr : SdrPrecoders N K) : Matrix (Fin N) (Fin N) ℂ :=
  sdr.wC + (∑ k : Fin K, sdr.wP k) + sdr.w0

lemma transmitCov_def (sdr : SdrPrecoders N K) :
    sdr.transmitCov = sdr.wC + (∑ k : Fin K, sdr.wP k) + sdr.w0 := by
  rfl

/-- Total BS transmit power $\mathrm{Tr}(\mathbf{Q})$. -/
noncomputable def totalPower (sdr : SdrPrecoders N K) : ℝ :=
  (sdr.transmitCov.trace).re

lemma totalPower_def (sdr : SdrPrecoders N K) :
    sdr.totalPower = (sdr.transmitCov.trace).re := by
  rfl

/-- Positive semidefiniteness of all active covariance matrices:
$\mathbf{W}_c \succeq 0$, $\mathbf{W}_{\mathrm{p},k} \succeq 0$, and $\mathbf{W}_0 \succeq 0$. -/
def IsPsd (sdr : SdrPrecoders N K) : Prop :=
  sdr.wC.PosSemidef ∧ (∀ k : Fin K, (sdr.wP k).PosSemidef) ∧ sdr.w0.PosSemidef

lemma isPsd_def (sdr : SdrPrecoders N K) :
    sdr.IsPsd =
      (sdr.wC.PosSemidef ∧ (∀ k : Fin K, (sdr.wP k).PosSemidef) ∧ sdr.w0.PosSemidef) := by
  rfl

@[simp, grind =] lemma isPsd_iff {sdr : SdrPrecoders N K} :
    sdr.IsPsd ↔
      sdr.wC.PosSemidef ∧ (∀ k : Fin K, (sdr.wP k).PosSemidef) ∧ sdr.w0.PosSemidef := by
  rfl

/-- If `sdr.IsPsd`, then `sdr.transmitCov` is positive semidefinite. -/
theorem IsPsd.posSemidef_transmitCov {sdr : SdrPrecoders N K} (h : sdr.IsPsd) :
    sdr.transmitCov.PosSemidef := by
  rw [transmitCov_def]
  exact (h.1.add (Matrix.posSemidef_sum Finset.univ fun k _ ↦ h.2.1 k)).add h.2.2

/-- Strict rank-one constraint on all active covariance matrices:
$\mathrm{rank}(\mathbf{W}_c) = 1$, $\mathrm{rank}(\mathbf{W}_{\mathrm{p},k}) = 1$, and
$\mathrm{rank}(\mathbf{W}_0) = 1$. -/
def IsRankOne (sdr : SdrPrecoders N K) : Prop :=
  sdr.wC.rank = 1 ∧ (∀ k : Fin K, (sdr.wP k).rank = 1) ∧ sdr.w0.rank = 1

lemma isRankOne_def (sdr : SdrPrecoders N K) :
    sdr.IsRankOne =
      (sdr.wC.rank = 1 ∧ (∀ k : Fin K, (sdr.wP k).rank = 1) ∧ sdr.w0.rank = 1) := by
  rfl

@[simp, grind =] lemma isRankOne_iff {sdr : SdrPrecoders N K} :
    sdr.IsRankOne ↔
      sdr.wC.rank = 1 ∧ (∀ k : Fin K, (sdr.wP k).rank = 1) ∧ sdr.w0.rank = 1 := by
  rfl

/-- Rank-at-most-one constraint corresponding to outer products $\bm{\varpi}\bm{\varpi}^H$
(including zero beamforming vectors $\bm{\varpi} = 0$). -/
def IsRankLeOne (sdr : SdrPrecoders N K) : Prop :=
  sdr.wC.rank ≤ 1 ∧ (∀ k : Fin K, (sdr.wP k).rank ≤ 1) ∧ sdr.w0.rank ≤ 1

lemma isRankLeOne_def (sdr : SdrPrecoders N K) :
    sdr.IsRankLeOne =
      (sdr.wC.rank ≤ 1 ∧ (∀ k : Fin K, (sdr.wP k).rank ≤ 1) ∧ sdr.w0.rank ≤ 1) := by
  rfl

@[simp, grind =] lemma isRankLeOne_iff {sdr : SdrPrecoders N K} :
    sdr.IsRankLeOne ↔
      sdr.wC.rank ≤ 1 ∧ (∀ k : Fin K, (sdr.wP k).rank ≤ 1) ∧ sdr.w0.rank ≤ 1 := by
  rfl

/-- Strict rank-one implies rank at most one. -/
theorem IsRankOne.isRankLeOne {sdr : SdrPrecoders N K} (h : sdr.IsRankOne) :
    sdr.IsRankLeOne :=
  ⟨h.1.le, fun k ↦ (h.2.1 k).le, h.2.2.le⟩

end SdrPrecoders

/-- Canonical embedding of rank-one RSMA precoders `prec` into SDR covariance matrices
$\mathbf{W}_c = \bm{\varpi}_c \bm{\varpi}_c^H$,
$\mathbf{W}_{\mathrm{p},k} = \bm{\varpi}_{\mathrm{p},k} \bm{\varpi}_{\mathrm{p},k}^H$,
$\mathbf{W}_0 = \bm{\varpi}_0 \bm{\varpi}_0^H$. -/
noncomputable def RsmaPrecoders.toSdrPrecoders {N K : ℕ} (prec : RsmaPrecoders N K) :
    SdrPrecoders N K where
  wC := Matrix.vecMulVec prec.wC (star prec.wC)
  wP k := Matrix.vecMulVec (prec.wP k) (star (prec.wP k))
  w0 := Matrix.vecMulVec prec.w0 (star prec.w0)
  c := prec.c

lemma RsmaPrecoders.toSdrPrecoders_def {N K : ℕ} (prec : RsmaPrecoders N K) :
    prec.toSdrPrecoders = {
      wC := Matrix.vecMulVec prec.wC (star prec.wC)
      wP := fun k ↦ Matrix.vecMulVec (prec.wP k) (star (prec.wP k))
      w0 := Matrix.vecMulVec prec.w0 (star prec.w0)
      c := prec.c
    } := by
  rfl

@[simp, grind =] lemma RsmaPrecoders.toSdrPrecoders_wC {N K : ℕ} (prec : RsmaPrecoders N K) :
    prec.toSdrPrecoders.wC = Matrix.vecMulVec prec.wC (star prec.wC) := by
  rfl

@[simp, grind =] lemma RsmaPrecoders.toSdrPrecoders_wP {N K : ℕ} (prec : RsmaPrecoders N K)
    (k : Fin K) :
    prec.toSdrPrecoders.wP k = Matrix.vecMulVec (prec.wP k) (star (prec.wP k)) := by
  rfl

@[simp, grind =] lemma RsmaPrecoders.toSdrPrecoders_w0 {N K : ℕ} (prec : RsmaPrecoders N K) :
    prec.toSdrPrecoders.w0 = Matrix.vecMulVec prec.w0 (star prec.w0) := by
  rfl

@[simp, grind =] lemma RsmaPrecoders.toSdrPrecoders_c {N K : ℕ} (prec : RsmaPrecoders N K) :
    prec.toSdrPrecoders.c = prec.c := by
  rfl

/-- `prec.toSdrPrecoders` has the same transmit covariance matrix as `prec`. -/
theorem RsmaPrecoders.toSdrPrecoders_transmitCov {N K : ℕ} (prec : RsmaPrecoders N K) :
    prec.toSdrPrecoders.transmitCov = prec.transmitCov := by
  rw [SdrPrecoders.transmitCov_def, RsmaPrecoders.transmitCov_def,
    RsmaPrecoders.toSdrPrecoders_wC, RsmaPrecoders.toSdrPrecoders_w0]
  simp only [RsmaPrecoders.toSdrPrecoders_wP]

/-- `prec.toSdrPrecoders` has the same total transmit power as `prec`. -/
theorem RsmaPrecoders.toSdrPrecoders_totalPower {N K : ℕ} (prec : RsmaPrecoders N K) :
    prec.toSdrPrecoders.totalPower = prec.totalPower := by
  rw [SdrPrecoders.totalPower_def, RsmaPrecoders.totalPower_def,
    prec.toSdrPrecoders_transmitCov]

/-- `prec.toSdrPrecoders` is positive semidefinite. -/
theorem RsmaPrecoders.toSdrPrecoders_isPsd {N K : ℕ} (prec : RsmaPrecoders N K) :
    prec.toSdrPrecoders.IsPsd := by
  rw [SdrPrecoders.isPsd_iff, RsmaPrecoders.toSdrPrecoders_wC, RsmaPrecoders.toSdrPrecoders_w0]
  refine ⟨Matrix.posSemidef_vecMulVec_self_star _, fun k ↦ ?_,
    Matrix.posSemidef_vecMulVec_self_star _⟩
  rw [RsmaPrecoders.toSdrPrecoders_wP]
  exact Matrix.posSemidef_vecMulVec_self_star _

/-- Every matrix in `prec.toSdrPrecoders` has rank at most `1`. -/
theorem RsmaPrecoders.toSdrPrecoders_isRankLeOne {N K : ℕ} (prec : RsmaPrecoders N K) :
    prec.toSdrPrecoders.IsRankLeOne := by
  rw [SdrPrecoders.isRankLeOne_iff, RsmaPrecoders.toSdrPrecoders_wC,
    RsmaPrecoders.toSdrPrecoders_w0]
  refine ⟨Matrix.rank_vecMulVec_le _ _, fun k ↦ ?_, Matrix.rank_vecMulVec_le _ _⟩
  rw [RsmaPrecoders.toSdrPrecoders_wP]
  exact Matrix.rank_vecMulVec_le _ _

/-- If `w ≠ 0`, then `Matrix.vecMulVec w (star w)` has rank `1`. -/
theorem rank_vecMulVec_self_star_eq_one {N : ℕ} {w : Fin N → ℂ} (hw : w ≠ 0) :
    (Matrix.vecMulVec w (star w)).rank = 1 := by
  refine le_antisymm (Matrix.rank_vecMulVec_le w (star w)) ?_
  by_contra hlt
  have h0 : (Matrix.vecMulVec w (star w)).rank = 0 := by omega
  have hmul : (Matrix.vecMulVec w (star w)) *ᵥ w = 0 := by
    rw [Matrix.rank, Submodule.finrank_eq_zero, LinearMap.range_eq_bot] at h0
    exact DFunLike.congr_fun h0 w
  obtain ⟨k, hk⟩ := Function.ne_iff.mp hw
  have hsum_ne : (∑ x : Fin N, star (w x) * w x) ≠ 0 := by
    have hpos : 0 < ∑ x : Fin N, Complex.normSq (w x) :=
      Finset.sum_pos' (fun x _ ↦ Complex.normSq_nonneg _) ⟨k, Finset.mem_univ k,
        Complex.normSq_pos.mpr hk⟩
    have hceq : (∑ x : Fin N, star (w x) * w x) =
        ((∑ x : Fin N, Complex.normSq (w x) : ℝ) : ℂ) := by
      simp only [RCLike.star_def, mul_comm, Complex.mul_conj, Complex.ofReal_sum]
    rw [hceq, Complex.ofReal_ne_zero]
    exact hpos.ne'
  have hk_mul : ((Matrix.vecMulVec w (star w)) *ᵥ w) k = 0 := by rw [hmul]; rfl
  simp only [Matrix.mulVec, Matrix.vecMulVec_apply, Pi.star_apply, dotProduct,
    ← Finset.mul_sum, mul_assoc] at hk_mul
  exact hk ((mul_eq_zero.mp hk_mul).resolve_right hsum_ne)

/-- Spectral rank-one factorization: any positive semidefinite complex matrix `W` with `W.rank ≤ 1`
factors as `W = Matrix.vecMulVec w (star w)` for some `w : Fin N → ℂ`, derived directly from
`Matrix.PosSemidef.exists_eq_conjTranspose_mul_self_of_rank_le`. -/
theorem exists_vecMulVec_of_posSemidef_rank_le_one {N : ℕ} {W : Matrix (Fin N) (Fin N) ℂ}
    (hW : W.PosSemidef) (hr : W.rank ≤ 1) :
    ∃ w : Fin N → ℂ, W = Matrix.vecMulVec w (star w) := by
  obtain ⟨A, rfl⟩ :=
    hW.exists_eq_conjTranspose_mul_self_of_rank_le (m := Fin 1) (by simpa using hr)
  refine ⟨star (A 0), ?_⟩
  ext i j
  simp [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.vecMulVec_apply]

/-- If `W.PosSemidef` and `W.rank = 1`, then `W = Matrix.vecMulVec w (star w)` for a nonzero
vector `w : Fin N → ℂ`. -/
theorem exists_ne_zero_vecMulVec_of_posSemidef_rank_eq_one {N : ℕ}
    {W : Matrix (Fin N) (Fin N) ℂ} (hW : W.PosSemidef) (hr : W.rank = 1) :
    ∃ w : Fin N → ℂ, w ≠ 0 ∧ W = Matrix.vecMulVec w (star w) := by
  obtain ⟨w, rfl⟩ := exists_vecMulVec_of_posSemidef_rank_le_one hW hr.le
  refine ⟨w, ?_, rfl⟩
  intro hw
  subst hw
  have hzero : Matrix.vecMulVec (0 : Fin N → ℂ) (star (0 : Fin N → ℂ)) = 0 := by
    ext i j; simp
  rw [hzero, Matrix.rank_zero] at hr
  omega

/-! ### 2. SDR Achievable Rates and Equivalence of $\mathbf{P_A}$ and $\mathbf{P_{B1}}$ -/

section SdrRates

variable {N M K I : ℕ}

/-- Rank-one channel outer-product matrix $\mathbf{H}_k = \mathbf{h}_k \mathbf{h}_k^H$. -/
noncomputable def gtChannelOuter (net : IsacNetwork N M K I) (Φ : StarRisElements M)
    (k : Fin K) : Matrix (Fin N) (Fin N) ℂ :=
  let hk := effectiveGtChannel net Φ k
  Matrix.vecMulVec hk (star hk)

lemma gtChannelOuter_def (net : IsacNetwork N M K I) (Φ : StarRisElements M) (k : Fin K) :
    gtChannelOuter net Φ k =
      Matrix.vecMulVec (effectiveGtChannel net Φ k) (star (effectiveGtChannel net Φ k)) := by
  rfl

lemma trace_gtChannelOuter_mul_nonneg (net : IsacNetwork N M K I)
    (Φ : StarRisElements M) (k : Fin K) {W : Matrix (Fin N) (Fin N) ℂ} (hW : W.PosSemidef) :
    0 ≤ ((gtChannelOuter net Φ k * W).trace).re := by
  rw [gtChannelOuter_def, trace_vecMulVec_mul]
  exact hW.re_dotProduct_nonneg (effectiveGtChannel net Φ k)

lemma trace_gtChannelOuter_mul_vecMulVec (net : IsacNetwork N M K I)
    (Φ : StarRisElements M) (k : Fin K) (w : Fin N → ℂ) :
    ((gtChannelOuter net Φ k * Matrix.vecMulVec w (star w)).trace).re =
      Complex.normSq (star (effectiveGtChannel net Φ k) ⬝ᵥ w) := by
  rw [gtChannelOuter_def, trace_vecMulVec_mul]
  have hmul : Matrix.vecMulVec w (star w) *ᵥ effectiveGtChannel net Φ k =
      (star w ⬝ᵥ effectiveGtChannel net Φ k) • w := by
    ext i
    simp only [Matrix.mulVec, Matrix.vecMulVec_apply, Pi.star_apply, dotProduct,
      Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hconj : star w ⬝ᵥ effectiveGtChannel net Φ k =
      star (star (effectiveGtChannel net Φ k) ⬝ᵥ w) := by
    simp [dotProduct, mul_comm]
  rw [hmul, dotProduct_smul, smul_eq_mul, hconj, RCLike.star_def, mul_comm, Complex.mul_conj,
    Complex.ofReal_re]

/-- SDR common-stream rate $R_{c,k}$ using the physical interference denominator. -/
noncomputable def sdrCommonRate (net : IsacNetwork N M K I) (Φ : StarRisElements M)
    (sdr : SdrPrecoders N K) (k : Fin K) : ℝ :=
  let Hk := gtChannelOuter net Φ k
  let num := ((Hk * sdr.wC).trace).re
  let den := (∑ i : Fin K, ((Hk * sdr.wP i).trace).re) + ((Hk * sdr.w0).trace).re +
    net.sigmaSq k
  Real.logb 2 (1 + num / den)

lemma sdrCommonRate_def (net : IsacNetwork N M K I) (Φ : StarRisElements M)
    (sdr : SdrPrecoders N K) (k : Fin K) :
    sdrCommonRate net Φ sdr k =
      Real.logb 2 (1 + ((gtChannelOuter net Φ k * sdr.wC).trace).re /
        ((∑ i : Fin K, ((gtChannelOuter net Φ k * sdr.wP i).trace).re) +
          ((gtChannelOuter net Φ k * sdr.w0).trace).re + net.sigmaSq k)) := by
  rfl

/-- SDR common-stream rate using the literal denominator
$\sum_{i=1}^K \mathrm{Tr}(\mathbf{H}_k (\mathbf{W}_{\mathrm{p},i} + \mathbf{W}_0)) + \sigma_k^2$.
-/
noncomputable def sdrCommonRateLit (net : IsacNetwork N M K I) (Φ : StarRisElements M)
    (sdr : SdrPrecoders N K) (k : Fin K) : ℝ :=
  let Hk := gtChannelOuter net Φ k
  let num := ((Hk * sdr.wC).trace).re
  let den := (∑ i : Fin K, ((Hk * (sdr.wP i + sdr.w0)).trace).re) + net.sigmaSq k
  Real.logb 2 (1 + num / den)

lemma sdrCommonRateLit_def (net : IsacNetwork N M K I) (Φ : StarRisElements M)
    (sdr : SdrPrecoders N K) (k : Fin K) :
    sdrCommonRateLit net Φ sdr k =
      Real.logb 2 (1 + ((gtChannelOuter net Φ k * sdr.wC).trace).re /
        ((∑ i : Fin K, ((gtChannelOuter net Φ k * (sdr.wP i + sdr.w0)).trace).re) +
          net.sigmaSq k)) := by
  rfl

/-- SDR private-stream rate $R_{\mathrm{p},k}$ using the physical interference denominator. -/
noncomputable def sdrPrivateRate (net : IsacNetwork N M K I) (Φ : StarRisElements M)
    (sdr : SdrPrecoders N K) (k : Fin K) : ℝ :=
  let Hk := gtChannelOuter net Φ k
  let num := ((Hk * sdr.wP k).trace).re
  let den := (∑ j ∈ Finset.univ.erase k, ((Hk * sdr.wP j).trace).re) +
    ((Hk * sdr.w0).trace).re + net.sigmaSq k
  Real.logb 2 (1 + num / den)

lemma sdrPrivateRate_def (net : IsacNetwork N M K I) (Φ : StarRisElements M)
    (sdr : SdrPrecoders N K) (k : Fin K) :
    sdrPrivateRate net Φ sdr k =
      Real.logb 2 (1 + ((gtChannelOuter net Φ k * sdr.wP k).trace).re /
        ((∑ j ∈ Finset.univ.erase k, ((gtChannelOuter net Φ k * sdr.wP j).trace).re) +
          ((gtChannelOuter net Φ k * sdr.w0).trace).re + net.sigmaSq k)) := by
  rfl

/-- SDR private-stream rate using the literal denominator
$\sum_{j \neq k}^K \mathrm{Tr}(\mathbf{H}_k \mathbf{W}_{\mathrm{p},j} +
\mathbf{H}_k \mathbf{W}_0) + \sigma_k^2$. -/
noncomputable def sdrPrivateRateLit (net : IsacNetwork N M K I) (Φ : StarRisElements M)
    (sdr : SdrPrecoders N K) (k : Fin K) : ℝ :=
  let Hk := gtChannelOuter net Φ k
  let num := ((Hk * sdr.wP k).trace).re
  let den := (∑ j ∈ Finset.univ.erase k,
    ((Hk * sdr.wP j + Hk * sdr.w0).trace).re) + net.sigmaSq k
  Real.logb 2 (1 + num / den)

lemma sdrPrivateRateLit_def (net : IsacNetwork N M K I) (Φ : StarRisElements M)
    (sdr : SdrPrecoders N K) (k : Fin K) :
    sdrPrivateRateLit net Φ sdr k =
      Real.logb 2 (1 + ((gtChannelOuter net Φ k * sdr.wP k).trace).re /
        ((∑ j ∈ Finset.univ.erase k,
          ((gtChannelOuter net Φ k * sdr.wP j + gtChannelOuter net Φ k * sdr.w0).trace).re) +
          net.sigmaSq k)) := by
  rfl

/-- When $\mathbf{W}_0 = 0$, `sdrCommonRateLit` coincides with `sdrCommonRate`. -/
theorem sdrCommonRateLit_eq_sdrCommonRate_of_w0_zero (net : IsacNetwork N M K I)
    (Φ : StarRisElements M) (sdr : SdrPrecoders N K) (hw0 : sdr.w0 = 0) (k : Fin K) :
    sdrCommonRateLit net Φ sdr k = sdrCommonRate net Φ sdr k := by
  rw [sdrCommonRateLit_def, sdrCommonRate_def, hw0]
  simp

/-- When $\mathbf{W}_0 = 0$, `sdrPrivateRateLit` coincides with `sdrPrivateRate`. -/
theorem sdrPrivateRateLit_eq_sdrPrivateRate_of_w0_zero (net : IsacNetwork N M K I)
    (Φ : StarRisElements M) (sdr : SdrPrecoders N K) (hw0 : sdr.w0 = 0) (k : Fin K) :
    sdrPrivateRateLit net Φ sdr k = sdrPrivateRate net Φ sdr k := by
  rw [sdrPrivateRateLit_def, sdrPrivateRate_def, hw0]
  simp

/-- For rank-one precoders `prec.toSdrPrecoders`, `sdrCommonRate` equals `commonRate`. -/
@[simp] theorem sdrCommonRate_toSdrPrecoders (net : IsacNetwork N M K I)
    (Φ : StarRisElements M) (prec : RsmaPrecoders N K) (k : Fin K) :
    sdrCommonRate net Φ prec.toSdrPrecoders k = commonRate net Φ prec k := by
  rw [sdrCommonRate_def, commonRate_apply]
  simp only [RsmaPrecoders.toSdrPrecoders_wC, RsmaPrecoders.toSdrPrecoders_wP,
    RsmaPrecoders.toSdrPrecoders_w0, trace_gtChannelOuter_mul_vecMulVec]

/-- For rank-one precoders `prec.toSdrPrecoders`, `sdrPrivateRate` equals `privateRate`. -/
@[simp] theorem sdrPrivateRate_toSdrPrecoders (net : IsacNetwork N M K I)
    (Φ : StarRisElements M) (prec : RsmaPrecoders N K) (k : Fin K) :
    sdrPrivateRate net Φ prec.toSdrPrecoders k = privateRate net Φ prec k := by
  rw [sdrPrivateRate_def, privateRate_apply]
  simp only [RsmaPrecoders.toSdrPrecoders_wP, RsmaPrecoders.toSdrPrecoders_w0,
    trace_gtChannelOuter_mul_vecMulVec]

/-- Feasibility predicate for the semidefinite relaxation of active beamforming subproblem
$\mathbf{P_{B1}}$ (dropping rank-one constraints). -/
def FeasiblePB1Sdr (net : IsacNetwork N M K I) (Φ : StarRisElements M)
    (sdr : SdrPrecoders N K) : Prop :=
  sdr.totalPower ≤ net.pMax ∧
    sdr.IsPsd ∧
    (∀ k : Fin K, (∑ j : Fin K, sdr.c j) ≤ sdrCommonRate net Φ sdr k) ∧
    (∀ k : Fin K, net.rateTh k ≤ sdr.c k + sdrPrivateRate net Φ sdr k) ∧
    (∀ k : Fin K, 0 ≤ sdr.c k)

lemma feasiblePB1Sdr_def (net : IsacNetwork N M K I) (Φ : StarRisElements M)
    (sdr : SdrPrecoders N K) :
    FeasiblePB1Sdr net Φ sdr =
      (sdr.totalPower ≤ net.pMax ∧
        sdr.IsPsd ∧
        (∀ k : Fin K, (∑ j : Fin K, sdr.c j) ≤ sdrCommonRate net Φ sdr k) ∧
        (∀ k : Fin K, net.rateTh k ≤ sdr.c k + sdrPrivateRate net Φ sdr k) ∧
        (∀ k : Fin K, 0 ≤ sdr.c k)) := by
  rfl

@[simp, grind =] lemma feasiblePB1Sdr_iff {net : IsacNetwork N M K I} {Φ : StarRisElements M}
    {sdr : SdrPrecoders N K} :
    FeasiblePB1Sdr net Φ sdr ↔
      sdr.totalPower ≤ net.pMax ∧
        sdr.IsPsd ∧
        (∀ k : Fin K, (∑ j : Fin K, sdr.c j) ≤ sdrCommonRate net Φ sdr k) ∧
        (∀ k : Fin K, net.rateTh k ≤ sdr.c k + sdrPrivateRate net Φ sdr k) ∧
        (∀ k : Fin K, 0 ≤ sdr.c k) := by
  rfl

/-- Feasibility predicate for the rank-at-most-one active subproblem $\mathbf{P_{B1}}$ (matching
rank-one outer products $\bm{\varpi}\bm{\varpi}^H$). -/
def FeasiblePB1RankLeOne (net : IsacNetwork N M K I) (Φ : StarRisElements M)
    (sdr : SdrPrecoders N K) : Prop :=
  FeasiblePB1Sdr net Φ sdr ∧ sdr.IsRankLeOne

lemma feasiblePB1RankLeOne_def (net : IsacNetwork N M K I) (Φ : StarRisElements M)
    (sdr : SdrPrecoders N K) :
    FeasiblePB1RankLeOne net Φ sdr = (FeasiblePB1Sdr net Φ sdr ∧ sdr.IsRankLeOne) := by
  rfl

@[simp, grind =] lemma feasiblePB1RankLeOne_iff {net : IsacNetwork N M K I}
    {Φ : StarRisElements M} {sdr : SdrPrecoders N K} :
    FeasiblePB1RankLeOne net Φ sdr ↔ FeasiblePB1Sdr net Φ sdr ∧ sdr.IsRankLeOne := by
  rfl

/-- Strict rank-one feasibility predicate of subproblem $\mathbf{P_{B1}}$. -/
def FeasiblePB1RankOne (net : IsacNetwork N M K I) (Φ : StarRisElements M)
    (sdr : SdrPrecoders N K) : Prop :=
  FeasiblePB1Sdr net Φ sdr ∧ sdr.IsRankOne

lemma feasiblePB1RankOne_def (net : IsacNetwork N M K I) (Φ : StarRisElements M)
    (sdr : SdrPrecoders N K) :
    FeasiblePB1RankOne net Φ sdr = (FeasiblePB1Sdr net Φ sdr ∧ sdr.IsRankOne) := by
  rfl

@[simp, grind =] lemma feasiblePB1RankOne_iff {net : IsacNetwork N M K I} {Φ : StarRisElements M}
    {sdr : SdrPrecoders N K} :
    FeasiblePB1RankOne net Φ sdr ↔ FeasiblePB1Sdr net Φ sdr ∧ sdr.IsRankOne := by
  rfl

/-- Feasibility predicate matching `(9b)`–`(9e)` literally (literal rate denominators and strict
rank `1`) together with the summed total-power constraint `sdr.totalPower ≤ net.pMax` from `(8a)`
and `(24b)` (note `(9a)` writes $\mathrm{Tr}(\mathbf{W}_c + \mathbf{W}_{\mathrm{p},k} +
\mathbf{W}_0) \le P_{\max}$ omitting the sum over $k$). -/
def FeasiblePB1Lit (net : IsacNetwork N M K I) (Φ : StarRisElements M)
    (sdr : SdrPrecoders N K) : Prop :=
  sdr.totalPower ≤ net.pMax ∧
    sdr.IsPsd ∧
    sdr.IsRankOne ∧
    (∀ k : Fin K, (∑ j : Fin K, sdr.c j) ≤ sdrCommonRateLit net Φ sdr k) ∧
    (∀ k : Fin K, net.rateTh k ≤ sdr.c k + sdrPrivateRateLit net Φ sdr k) ∧
    (∀ k : Fin K, 0 ≤ sdr.c k)

lemma feasiblePB1Lit_def (net : IsacNetwork N M K I) (Φ : StarRisElements M)
    (sdr : SdrPrecoders N K) :
    FeasiblePB1Lit net Φ sdr =
      (sdr.totalPower ≤ net.pMax ∧
        sdr.IsPsd ∧
        sdr.IsRankOne ∧
        (∀ k : Fin K, (∑ j : Fin K, sdr.c j) ≤ sdrCommonRateLit net Φ sdr k) ∧
        (∀ k : Fin K, net.rateTh k ≤ sdr.c k + sdrPrivateRateLit net Φ sdr k) ∧
        (∀ k : Fin K, 0 ≤ sdr.c k)) := by
  rfl

@[simp, grind =] lemma feasiblePB1Lit_iff {net : IsacNetwork N M K I} {Φ : StarRisElements M}
    {sdr : SdrPrecoders N K} :
    FeasiblePB1Lit net Φ sdr ↔
      sdr.totalPower ≤ net.pMax ∧
        sdr.IsPsd ∧
        sdr.IsRankOne ∧
        (∀ k : Fin K, (∑ j : Fin K, sdr.c j) ≤ sdrCommonRateLit net Φ sdr k) ∧
        (∀ k : Fin K, net.rateTh k ≤ sdr.c k + sdrPrivateRateLit net Φ sdr k) ∧
        (∀ k : Fin K, 0 ≤ sdr.c k) := by
  rfl

/-- For fixed energy-conserving STAR-RIS `Φ`, `prec` is feasible for $\mathbf{P_A}$ if and only if
`prec.toSdrPrecoders` satisfies `FeasiblePB1RankLeOne`. -/
theorem feasiblePB1RankLeOne_toSdrPrecoders_iff [NeZero K] (net : IsacNetwork N M K I)
    {Φ : StarRisElements M} (hΦ : Φ.EnergyConserving) (prec : RsmaPrecoders N K) :
    FeasiblePA net Φ prec ↔ FeasiblePB1RankLeOne net Φ prec.toSdrPrecoders := by
  rw [feasiblePA_iff, feasiblePB1RankLeOne_iff, feasiblePB1Sdr_iff, sum_le_minCommonRate_iff]
  simp only [prec.toSdrPrecoders_totalPower, prec.toSdrPrecoders_isPsd,
    prec.toSdrPrecoders_isRankLeOne, sdrCommonRate_toSdrPrecoders, sdrPrivateRate_toSdrPrecoders,
    RsmaPrecoders.toSdrPrecoders_c, hΦ, and_true, true_and]

/-- Every `FeasiblePB1RankLeOne` solution reconstructs rank-one RSMA precoders `prec` that are
feasible for $\mathbf{P_A}$ and achieve the exact same sensing SINR. -/
theorem exists_rsmaPrecoders_of_feasiblePB1RankLeOne [NeZero K] (net : IsacNetwork N M K I)
    {Φ : StarRisElements M} (hΦ : Φ.EnergyConserving) {sdr : SdrPrecoders N K}
    (hsdr : FeasiblePB1RankLeOne net Φ sdr) :
    ∃ prec : RsmaPrecoders N K,
      FeasiblePA net Φ prec ∧
      prec.toSdrPrecoders = sdr ∧
      sensingSinr net Φ prec = sensingSinrCov net Φ sdr.transmitCov := by
  rw [feasiblePB1RankLeOne_iff] at hsdr
  rcases hsdr with ⟨hfeas, hrank⟩
  rw [feasiblePB1Sdr_iff] at hfeas
  rw [SdrPrecoders.isRankLeOne_iff] at hrank
  rcases hfeas with ⟨hp, hpsd, hrc, hrp, hc0⟩
  rw [SdrPrecoders.isPsd_iff] at hpsd
  rcases hpsd with ⟨hCpsd, hPpsd, h0psd⟩
  rcases hrank with ⟨hrC, hrP, hr0⟩
  obtain ⟨wC, hwC⟩ := exists_vecMulVec_of_posSemidef_rank_le_one hCpsd hrC
  choose wP hwP using fun k ↦ exists_vecMulVec_of_posSemidef_rank_le_one (hPpsd k) (hrP k)
  obtain ⟨w0, hw0⟩ := exists_vecMulVec_of_posSemidef_rank_le_one h0psd hr0
  let prec : RsmaPrecoders N K := ⟨wC, wP, w0, sdr.c⟩
  have hto : prec.toSdrPrecoders = sdr := by
    ext1
    · exact hwC.symm
    · exact funext fun k ↦ (hwP k).symm
    · exact hw0.symm
    · rfl
  refine ⟨prec, ?_, hto, ?_⟩
  · rw [feasiblePB1RankLeOne_toSdrPrecoders_iff net hΦ, hto, feasiblePB1RankLeOne_iff,
      feasiblePB1Sdr_iff, SdrPrecoders.isPsd_iff, SdrPrecoders.isRankLeOne_iff]
    exact ⟨⟨hp, ⟨hCpsd, hPpsd, h0psd⟩, hrc, hrp, hc0⟩, ⟨hrC, hrP, hr0⟩⟩
  · rw [sensingSinr_def, ← prec.toSdrPrecoders_transmitCov, hto]

end SdrRates

end Papers.arxiv_2411_09154
