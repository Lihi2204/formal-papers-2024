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

public import Papers.arxiv_2411_09154.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# RSMA Achievable Rates, Radar Sensing SINR, and Joint Problem $\mathbf{P_A}$

Formalization of the received GT signal, rate-splitting multiple access (RSMA) achievable common
and private rates, radar sensing echo signal, output sensing SINR, global finite upper bound on
sensing SINR, and joint active-passive optimization problem $\mathbf{P_A}$ from Section II-B,
Section II-C, and Section III-A of `arXiv:2411.09154v1`.

All declarations in this module are proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2411_09154.receivedGtSignal`,
  `Papers.arxiv_2411_09154.commonRate`,
  `Papers.arxiv_2411_09154.privateRate`,
  `Papers.arxiv_2411_09154.minCommonRate`,
  `Papers.arxiv_2411_09154.sum_le_minCommonRate_iff`: baseband GT signal and RSMA achievable
  common and private rates.
- `Papers.arxiv_2411_09154.sensingEchoSignal`,
  `Papers.arxiv_2411_09154.sensingSinrCov`,
  `Papers.arxiv_2411_09154.sensingSinr`,
  `Papers.arxiv_2411_09154.sensingSinrCov_le_upperBound`: radar echo signal, output sensing SINR,
  and global finite upper bound over the compact feasible domain.
- `Papers.arxiv_2411_09154.FeasiblePA`,
  `Papers.arxiv_2411_09154.IsOptimalPA`: joint active-passive beamforming and common-rate
  optimization problem $\mathbf{P_A}$.

## Source correspondence

- Eq. `(2)`, `(3)`, `(4)`, `(5)` (`TCCN-double_column.tex:562-624`): `receivedGtSignal`,
  `commonRate`, `privateRate`, `minCommonRate`, `sum_le_minCommonRate_iff`.
- Eq. `(6)`, `(7)`
  (`TCCN-double_column.tex:640-684`): `sensingEchoSignal`, `sensingSinrCov`, `sensingSinr`,
  `complex_sinrRatio_eq_sensingSinrCov`, `sensingSinrCov_le_upperBound`.
- Problem $\mathbf{P_A}$, `(8a)`–`(8f)` (`\label{cs_1}`–`\label{cs_5}`,
  `TCCN-double_column.tex:702-717`): `FeasiblePA`, `IsOptimalPA`.

## Source notes

None in this module (see `ActiveErrata.lean` and `PassiveErrata.lean` for downstream discrepancies).
-/

public section

namespace Papers.arxiv_2411_09154

open scoped Matrix ComplexConjugate ComplexOrder

section RatesAndSinr

variable {N M K I : ℕ}

/-! ### 1. RSMA Achievable Rates and Received Signals -/

/-- Achievable common-stream rate $R_{c,k}$ at GT $k$:
$R_{c,k} = \log_2\!\left(1 + \frac{|\mathbf{h}_k^H \bm{\varpi}_c|^2}
{\sum_{i=1}^K |\mathbf{h}_k^H \bm{\varpi}_{\mathrm{p},i}|^2 + |\mathbf{h}_k^H \bm{\varpi}_0|^2
+ \sigma_k^2}\right)$. -/
noncomputable def commonRate (net : IsacNetwork N M K I) (Φ : StarRisElements M)
    (prec : RsmaPrecoders N K) (k : Fin K) : ℝ :=
  let hk := effectiveGtChannel net Φ k
  let num := Complex.normSq (star hk ⬝ᵥ prec.wC)
  let den := (∑ i : Fin K, Complex.normSq (star hk ⬝ᵥ prec.wP i)) +
    Complex.normSq (star hk ⬝ᵥ prec.w0) + net.sigmaSq k
  Real.logb 2 (1 + num / den)

/-- Achievable private-stream rate $R_{\mathrm{p},k}$ at GT $k$:
$R_{\mathrm{p},k} = \log_2\!\left(1 + \frac{|\mathbf{h}_k^H \bm{\varpi}_{\mathrm{p},k}|^2}
{\sum_{j \neq k} |\mathbf{h}_k^H \bm{\varpi}_{\mathrm{p},j}|^2 + |\mathbf{h}_k^H \bm{\varpi}_0|^2
+ \sigma_k^2}\right)$. -/
noncomputable def privateRate (net : IsacNetwork N M K I) (Φ : StarRisElements M)
    (prec : RsmaPrecoders N K) (k : Fin K) : ℝ :=
  let hk := effectiveGtChannel net Φ k
  let num := Complex.normSq (star hk ⬝ᵥ prec.wP k)
  let den := (∑ j ∈ Finset.univ.erase k, Complex.normSq (star hk ⬝ᵥ prec.wP j)) +
    Complex.normSq (star hk ⬝ᵥ prec.w0) + net.sigmaSq k
  Real.logb 2 (1 + num / den)

lemma commonRate_def (net : IsacNetwork N M K I) (Φ : StarRisElements M)
    (prec : RsmaPrecoders N K) :
    commonRate net Φ prec = fun k ↦
      let hk := effectiveGtChannel net Φ k
      Real.logb 2 (1 + Complex.normSq (star hk ⬝ᵥ prec.wC) /
        ((∑ i : Fin K, Complex.normSq (star hk ⬝ᵥ prec.wP i)) +
          Complex.normSq (star hk ⬝ᵥ prec.w0) + net.sigmaSq k)) := by
  rfl

lemma privateRate_def (net : IsacNetwork N M K I) (Φ : StarRisElements M)
    (prec : RsmaPrecoders N K) :
    privateRate net Φ prec = fun k ↦
      let hk := effectiveGtChannel net Φ k
      Real.logb 2 (1 + Complex.normSq (star hk ⬝ᵥ prec.wP k) /
        ((∑ j ∈ Finset.univ.erase k, Complex.normSq (star hk ⬝ᵥ prec.wP j)) +
          Complex.normSq (star hk ⬝ᵥ prec.w0) + net.sigmaSq k)) := by
  rfl

lemma commonRate_apply (net : IsacNetwork N M K I) (Φ : StarRisElements M)
    (prec : RsmaPrecoders N K) (k : Fin K) :
    commonRate net Φ prec k =
      let hk := effectiveGtChannel net Φ k
      Real.logb 2 (1 + Complex.normSq (star hk ⬝ᵥ prec.wC) /
        ((∑ i : Fin K, Complex.normSq (star hk ⬝ᵥ prec.wP i)) +
          Complex.normSq (star hk ⬝ᵥ prec.w0) + net.sigmaSq k)) := by
  rfl

lemma privateRate_apply (net : IsacNetwork N M K I) (Φ : StarRisElements M)
    (prec : RsmaPrecoders N K) (k : Fin K) :
    privateRate net Φ prec k =
      let hk := effectiveGtChannel net Φ k
      Real.logb 2 (1 + Complex.normSq (star hk ⬝ᵥ prec.wP k) /
        ((∑ j ∈ Finset.univ.erase k, Complex.normSq (star hk ⬝ᵥ prec.wP j)) +
          Complex.normSq (star hk ⬝ᵥ prec.w0) + net.sigmaSq k)) := by
  rfl

/-- Minimum achievable common-stream rate across all GTs,
$R_c = \min_{k \in \mathrm{Fin}\, K} R_{c,k}$ (when $K \ge 1$). -/
noncomputable def minCommonRate [NeZero K] (net : IsacNetwork N M K I) (Φ : StarRisElements M)
    (prec : RsmaPrecoders N K) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty (commonRate net Φ prec)

lemma minCommonRate_def [NeZero K] (net : IsacNetwork N M K I) (Φ : StarRisElements M)
    (prec : RsmaPrecoders N K) :
    minCommonRate net Φ prec =
      Finset.univ.inf' Finset.univ_nonempty (commonRate net Φ prec) := by
  rfl

/-- Total assigned common rate $\sum_{k=1}^K c_k \le R_c$ holds if and only if
$\sum_{j=1}^K c_j \le R_{c,k}$ for every GT $k$. -/
@[simp] theorem sum_le_minCommonRate_iff [NeZero K] (net : IsacNetwork N M K I)
    (Φ : StarRisElements M) (prec : RsmaPrecoders N K) :
    (∑ k : Fin K, prec.c k) ≤ minCommonRate net Φ prec ↔
      ∀ k : Fin K, (∑ j : Fin K, prec.c j) ≤ commonRate net Φ prec k := by
  rw [minCommonRate_def, Finset.le_inf'_iff]
  simp

/-- Common rate $R_{c,k}$ is nonnegative whenever $\sigma_k^2 > 0$. -/
theorem commonRate_nonneg (net : IsacNetwork N M K I) (Φ : StarRisElements M)
    (prec : RsmaPrecoders N K) (k : Fin K) (hσ : 0 < net.sigmaSq k) :
    0 ≤ commonRate net Φ prec k := by
  rw [commonRate_apply, ← Real.logb_one (b := 2)]
  refine Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by norm_num : (0 : ℝ) < 1) ?_
  have hden : 0 < (∑ i : Fin K, Complex.normSq (star (effectiveGtChannel net Φ k) ⬝ᵥ prec.wP i)) +
      Complex.normSq (star (effectiveGtChannel net Φ k) ⬝ᵥ prec.w0) + net.sigmaSq k :=
    add_pos_of_nonneg_of_pos (add_nonneg (Finset.sum_nonneg fun _ _ ↦ Complex.normSq_nonneg _)
      (Complex.normSq_nonneg _)) hσ
  linarith [div_nonneg (Complex.normSq_nonneg (star (effectiveGtChannel net Φ k) ⬝ᵥ prec.wC))
    hden.le]

/-- Private rate $R_{\mathrm{p},k}$ is nonnegative whenever $\sigma_k^2 > 0$. -/
theorem privateRate_nonneg (net : IsacNetwork N M K I) (Φ : StarRisElements M)
    (prec : RsmaPrecoders N K) (k : Fin K) (hσ : 0 < net.sigmaSq k) :
    0 ≤ privateRate net Φ prec k := by
  rw [privateRate_apply, ← Real.logb_one (b := 2)]
  refine Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by norm_num : (0 : ℝ) < 1) ?_
  have hden : 0 < (∑ j ∈ Finset.univ.erase k,
      Complex.normSq (star (effectiveGtChannel net Φ k) ⬝ᵥ prec.wP j)) +
      Complex.normSq (star (effectiveGtChannel net Φ k) ⬝ᵥ prec.w0) + net.sigmaSq k :=
    add_pos_of_nonneg_of_pos (add_nonneg (Finset.sum_nonneg fun _ _ ↦ Complex.normSq_nonneg _)
      (Complex.normSq_nonneg _)) hσ
  linarith [div_nonneg (Complex.normSq_nonneg (star (effectiveGtChannel net Φ k) ⬝ᵥ prec.wP k))
    hden.le]

/-- Baseband signal $y_k$ received at the $k$-th GT from transmitted symbols
$(s_c, s_{\mathrm{p},i}, s_0)$ and receiver noise $n_k$. -/
noncomputable def receivedGtSignal (net : IsacNetwork N M K I) (Φ : StarRisElements M)
    (prec : RsmaPrecoders N K) (sC : ℂ) (sP : Fin K → ℂ) (s0 : ℂ) (nK : ℂ) (k : Fin K) : ℂ :=
  star (effectiveGtChannel net Φ k) ⬝ᵥ
    (sC • prec.wC + (∑ i : Fin K, sP i • prec.wP i) + s0 • prec.w0) + nK

lemma receivedGtSignal_def (net : IsacNetwork N M K I) (Φ : StarRisElements M)
    (prec : RsmaPrecoders N K) (sC : ℂ) (sP : Fin K → ℂ) (s0 : ℂ) (nK : ℂ) (k : Fin K) :
    receivedGtSignal net Φ prec sC sP s0 nK k =
      star (effectiveGtChannel net Φ k) ⬝ᵥ
        (sC • prec.wC + (∑ i : Fin K, sP i • prec.wP i) + s0 • prec.w0) + nK := by
  rfl

/-- Radar echo signal vector $\mathbf{y}_{\mathrm{bs}} \in \mathbb{C}^N$ received at the BS from
transmitted symbols $(s_c, s_{\mathrm{p},k}, s_0)$, clutter scatterer echoes $\mathbf{z}_i$, and
receiver noise $\mathbf{n}_s$. -/
noncomputable def sensingEchoSignal (net : IsacNetwork N M K I) (Φ : StarRisElements M)
    (prec : RsmaPrecoders N K) (sC : ℂ) (sP : Fin K → ℂ) (s0 : ℂ)
    (z : Fin I → Fin N → ℂ) (nS : Fin N → ℂ) : Fin N → ℂ :=
  let hT := effectiveTargetChannel net Φ
  let A0 := targetResponse N net.beta0 net.theta0
  let tx := (∑ k : Fin K, sP k • prec.wP k) + sC • prec.wC + s0 • prec.w0
  Matrix.vecMulVec hT (star hT) *ᵥ (A0 *ᵥ tx) + (∑ i : Fin I, z i) + nS

lemma sensingEchoSignal_def (net : IsacNetwork N M K I) (Φ : StarRisElements M)
    (prec : RsmaPrecoders N K) (sC : ℂ) (sP : Fin K → ℂ) (s0 : ℂ)
    (z : Fin I → Fin N → ℂ) (nS : Fin N → ℂ) :
    sensingEchoSignal net Φ prec sC sP s0 z nS =
      let hT := effectiveTargetChannel net Φ
      let A0 := targetResponse N net.beta0 net.theta0
      let tx := (∑ k : Fin K, sP k • prec.wP k) + sC • prec.wC + s0 • prec.w0
      Matrix.vecMulVec hT (star hT) *ᵥ (A0 *ᵥ tx) + (∑ i : Fin I, z i) + nS := by
  rfl

/-! ### 2. Output Radar Sensing SINR and Global Finite Upper Bound -/

/-- Output radar sensing SINR $\gamma_{\mathrm{bs}}$ as a function of the BS transmit covariance
matrix $\mathbf{Q} \in \mathbb{C}^{N \times N}$:
$\gamma_{\mathrm{bs}} = \frac{\|\mathbf{h}_{\mathrm{t}}\|^2 \mathrm{Tr}\!\left(
\mathbf{h}_{\mathrm{t}} \mathbf{h}_{\mathrm{t}}^H \mathbf{A}(\theta_0) \mathbf{Q}
\mathbf{A}(\theta_0)^H\right)}{\mathrm{Tr}\!\left(\sum_{i=1}^I \|\mathbf{h}_i\|^2
\mathbf{h}_i \mathbf{h}_i^H \mathbf{A}(\theta_i) \mathbf{Q} \mathbf{A}(\theta_i)^H +
\sigma_s^2 \mathbf{I}_N\right)}$. -/
noncomputable def sensingSinrCov (net : IsacNetwork N M K I) (Φ : StarRisElements M)
    (Q : Matrix (Fin N) (Fin N) ℂ) : ℝ :=
  let hT := effectiveTargetChannel net Φ
  let A0 := targetResponse N net.beta0 net.theta0
  let num := (∑ n : Fin N, Complex.normSq (hT n)) *
    ((Matrix.vecMulVec hT (star hT) * (A0 * Q * A0ᴴ)).trace).re
  let den := ((∑ i : Fin I,
      let hI := effectiveScatterChannel net Φ i
      let Ai := targetResponse N (net.betaI i) (net.thetaI i)
      (Matrix.vecMulVec hI (star hI) * (Ai * Q * Aiᴴ)).trace *
        ((∑ n : Fin N, Complex.normSq (hI n) : ℝ) : ℂ)) +
    (net.sigmaSqr : ℂ) * (1 : Matrix (Fin N) (Fin N) ℂ).trace).re
  num / den

lemma sensingSinrCov_def (net : IsacNetwork N M K I) (Φ : StarRisElements M)
    (Q : Matrix (Fin N) (Fin N) ℂ) :
    sensingSinrCov net Φ Q =
      let hT := effectiveTargetChannel net Φ
      let A0 := targetResponse N net.beta0 net.theta0
      let num := (∑ n : Fin N, Complex.normSq (hT n)) *
        ((Matrix.vecMulVec hT (star hT) * (A0 * Q * A0ᴴ)).trace).re
      let den := ((∑ i : Fin I,
          let hI := effectiveScatterChannel net Φ i
          let Ai := targetResponse N (net.betaI i) (net.thetaI i)
          (Matrix.vecMulVec hI (star hI) * (Ai * Q * Aiᴴ)).trace *
            ((∑ n : Fin N, Complex.normSq (hI n) : ℝ) : ℂ)) +
        (net.sigmaSqr : ℂ) * (1 : Matrix (Fin N) (Fin N) ℂ).trace).re
      num / den := by
  rfl

/-- Output radar sensing SINR $\gamma_{\mathrm{bs}}$ for active RSMA precoders `prec`. -/
noncomputable def sensingSinr (net : IsacNetwork N M K I) (Φ : StarRisElements M)
    (prec : RsmaPrecoders N K) : ℝ :=
  sensingSinrCov net Φ prec.transmitCov

lemma sensingSinr_def (net : IsacNetwork N M K I) (Φ : StarRisElements M)
    (prec : RsmaPrecoders N K) :
    sensingSinr net Φ prec = sensingSinrCov net Φ prec.transmitCov := by
  rfl

/-- Trace of `vecMulVec h (star h) * M` equals the quadratic form `star h ⬝ᵥ (M *ᵥ h)`. -/
theorem trace_vecMulVec_mul (h : Fin N → ℂ) (M : Matrix (Fin N) (Fin N) ℂ) :
    (Matrix.vecMulVec h (star h) * M).trace = star h ⬝ᵥ (M *ᵥ h) := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.vecMulVec_apply,
    Pi.star_apply, dotProduct, Matrix.mulVec, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  ring

private theorem star_conjTranspose_mulVec {m n : Type*} [Fintype m]
    (A : Matrix m n ℂ) (h : m → ℂ) : star (Aᴴ *ᵥ h) = star h ᵥ* A := by
  ext j
  simp only [Pi.star_apply, Matrix.mulVec, Matrix.vecMul, dotProduct, Matrix.conjTranspose_apply,
    star_sum, star_mul', star_star]
  exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _

/-- Quadratic form `star h ⬝ᵥ ((A * Q * Aᴴ) *ᵥ h)` equals `star (Aᴴ *ᵥ h) ⬝ᵥ (Q *ᵥ (Aᴴ *ᵥ h))`.
-/
theorem star_dotProduct_conj_mulVec (h : Fin N → ℂ) (A Q : Matrix (Fin N) (Fin N) ℂ) :
    star h ⬝ᵥ ((A * Q * Aᴴ) *ᵥ h) = star (Aᴴ *ᵥ h) ⬝ᵥ (Q *ᵥ (Aᴴ *ᵥ h)) := by
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
    ← star_conjTranspose_mulVec]

/-- For positive semidefinite `Q`, `(vecMulVec h (star h) * (A * Q * Aᴴ)).trace` has zero
imaginary part and nonnegative real part. -/
theorem trace_vecMulVec_mul_conj_nonneg {Q : Matrix (Fin N) (Fin N) ℂ} (hQ : Q.PosSemidef)
    (h : Fin N → ℂ) (A : Matrix (Fin N) (Fin N) ℂ) :
    ((Matrix.vecMulVec h (star h) * (A * Q * Aᴴ)).trace).im = 0 ∧
      0 ≤ ((Matrix.vecMulVec h (star h) * (A * Q * Aᴴ)).trace).re := by
  rw [trace_vecMulVec_mul, star_dotProduct_conj_mulVec]
  exact ⟨(Complex.im_eq_zero_iff_isSelfAdjoint _).mpr
    (hQ.isHermitian.star_dotProduct_mulVec_comm _ _), hQ.re_dotProduct_nonneg _⟩

/-- For Hermitian `Q`, the complex ratio in the sensing SINR definition has zero imaginary part and
coincides with `(sensingSinrCov net Φ Q : ℂ)`. -/
theorem complex_sinrRatio_eq_sensingSinrCov {Q : Matrix (Fin N) (Fin N) ℂ} (hQ : Q.IsHermitian)
    (net : IsacNetwork N M K I) (Φ : StarRisElements M) :
    let hT := effectiveTargetChannel net Φ
    let A0 := targetResponse N net.beta0 net.theta0
    (((∑ n : Fin N, Complex.normSq (hT n) : ℝ) : ℂ) *
        (Matrix.vecMulVec hT (star hT) * (A0 * Q * A0ᴴ)).trace) /
      ((∑ i : Fin I,
          let hI := effectiveScatterChannel net Φ i
          let Ai := targetResponse N (net.betaI i) (net.thetaI i)
          (Matrix.vecMulVec hI (star hI) * (Ai * Q * Aiᴴ)).trace *
            ((∑ n : Fin N, Complex.normSq (hI n) : ℝ) : ℂ)) +
        (net.sigmaSqr : ℂ) * (1 : Matrix (Fin N) (Fin N) ℂ).trace) =
      (sensingSinrCov net Φ Q : ℂ) := by
  have him (h : Fin N → ℂ) (A : Matrix (Fin N) (Fin N) ℂ) :
      ((Matrix.vecMulVec h (star h) * (A * Q * Aᴴ)).trace).im = 0 := by
    rw [trace_vecMulVec_mul, star_dotProduct_conj_mulVec]
    exact (Complex.im_eq_zero_iff_isSelfAdjoint _).mpr (hQ.star_dotProduct_mulVec_comm _ _)
  have hnum_im :
      ((((∑ n : Fin N, Complex.normSq (effectiveTargetChannel net Φ n) : ℝ) : ℂ) *
        (Matrix.vecMulVec (effectiveTargetChannel net Φ)
          (star (effectiveTargetChannel net Φ)) *
          (targetResponse N net.beta0 net.theta0 * Q *
            (targetResponse N net.beta0 net.theta0)ᴴ)).trace)).im = 0 := by
    rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, him, mul_zero]
  have hden_im :
      ((∑ i : Fin I,
          let hI := effectiveScatterChannel net Φ i
          let Ai := targetResponse N (net.betaI i) (net.thetaI i)
          (Matrix.vecMulVec hI (star hI) * (Ai * Q * Aiᴴ)).trace *
            ((∑ n : Fin N, Complex.normSq (hI n) : ℝ) : ℂ)) +
        (net.sigmaSqr : ℂ) * (1 : Matrix (Fin N) (Fin N) ℂ).trace).im = 0 := by
    simp only [Complex.add_im, Complex.im_sum, Complex.mul_im, Complex.ofReal_im, Complex.ofReal_re,
      Matrix.trace_one, Complex.natCast_re, Complex.natCast_im, mul_zero, zero_mul, add_zero]
    exact Finset.sum_eq_zero fun i _ ↦ by rw [him]; ring
  dsimp only
  set num : ℂ := ((∑ n : Fin N, Complex.normSq (effectiveTargetChannel net Φ n) : ℝ) : ℂ) *
    (Matrix.vecMulVec (effectiveTargetChannel net Φ) (star (effectiveTargetChannel net Φ)) *
      (targetResponse N net.beta0 net.theta0 * Q *
        (targetResponse N net.beta0 net.theta0)ᴴ)).trace
  set den : ℂ := (∑ i : Fin I,
      let hI := effectiveScatterChannel net Φ i
      let Ai := targetResponse N (net.betaI i) (net.thetaI i)
      (Matrix.vecMulVec hI (star hI) * (Ai * Q * Aiᴴ)).trace *
        ((∑ n : Fin N, Complex.normSq (hI n) : ℝ) : ℂ)) +
    (net.sigmaSqr : ℂ) * (1 : Matrix (Fin N) (Fin N) ℂ).trace
  have hnum_eq : num = (num.re : ℂ) := Complex.ext rfl hnum_im
  have hden_eq : den = (den.re : ℂ) := Complex.ext rfl hden_im
  rw [hnum_eq, hden_eq, ← Complex.ofReal_div]
  have hnum_re : num.re =
      (∑ n : Fin N, Complex.normSq (effectiveTargetChannel net Φ n)) *
        ((Matrix.vecMulVec (effectiveTargetChannel net Φ) (star (effectiveTargetChannel net Φ)) *
          (targetResponse N net.beta0 net.theta0 * Q *
            (targetResponse N net.beta0 net.theta0)ᴴ)).trace).re := by
    simp [num]
  rw [sensingSinrCov_def, hnum_re]

/-- For positive semidefinite `Q`, the denominator of `sensingSinrCov net Φ Q` is at least
`N * net.sigmaSqr`. -/
theorem sensingSinrCov_den_ge {Q : Matrix (Fin N) (Fin N) ℂ} (hQ : Q.PosSemidef)
    (net : IsacNetwork N M K I) (Φ : StarRisElements M) :
    (N : ℝ) * net.sigmaSqr ≤
      ((∑ i : Fin I,
          let hI := effectiveScatterChannel net Φ i
          let Ai := targetResponse N (net.betaI i) (net.thetaI i)
          (Matrix.vecMulVec hI (star hI) * (Ai * Q * Aiᴴ)).trace *
            ((∑ n : Fin N, Complex.normSq (hI n) : ℝ) : ℂ)) +
        (net.sigmaSqr : ℂ) * (1 : Matrix (Fin N) (Fin N) ℂ).trace).re := by
  simp only [Complex.add_re, Complex.re_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    mul_zero, sub_zero, Matrix.trace_one, Complex.natCast_re, Complex.natCast_im, Fintype.card_fin]
  have hsum : 0 ≤ ∑ i : Fin I,
      ((Matrix.vecMulVec (effectiveScatterChannel net Φ i)
        (star (effectiveScatterChannel net Φ i)) *
        (targetResponse N (net.betaI i) (net.thetaI i) * Q *
          (targetResponse N (net.betaI i) (net.thetaI i))ᴴ)).trace).re *
        ∑ n : Fin N, Complex.normSq (effectiveScatterChannel net Φ i n) := by
    refine Finset.sum_nonneg fun i _ ↦ mul_nonneg
      (trace_vecMulVec_mul_conj_nonneg hQ _ _).2
      (Finset.sum_nonneg fun n _ ↦ Complex.normSq_nonneg _)
  linarith

/-- For positive semidefinite `Q` with `N ≥ 1` and `σ_s^2 > 0`, `sensingSinrCov net Φ Q` is
nonnegative. -/
theorem sensingSinrCov_nonneg {Q : Matrix (Fin N) (Fin N) ℂ} (hQ : Q.PosSemidef)
    (net : IsacNetwork N M K I) (Φ : StarRisElements M) (hN : 0 < N) (hσ : 0 < net.sigmaSqr) :
    0 ≤ sensingSinrCov net Φ Q := by
  rw [sensingSinrCov_def]
  refine div_nonneg ?_ ?_
  · exact mul_nonneg (Finset.sum_nonneg fun n _ ↦ Complex.normSq_nonneg _)
      (trace_vecMulVec_mul_conj_nonneg hQ _ _).2
  · have hpos : (0 : ℝ) < (N : ℝ) * net.sigmaSqr := mul_pos (Nat.cast_pos.mpr hN) hσ
    linarith [sensingSinrCov_den_ge hQ net Φ]

/-- Rayleigh quotient bound for positive semidefinite matrices:
`(star x ⬝ᵥ (Q *ᵥ x)).re ≤ (Q.trace).re * ∑ n, normSq (x n)`. -/
theorem re_dotProduct_mulVec_le_trace_mul_normSq {Q : Matrix (Fin N) (Fin N) ℂ}
    (hQ : Q.PosSemidef) (x : Fin N → ℂ) :
    (star x ⬝ᵥ (Q *ᵥ x)).re ≤ (Q.trace).re * ∑ n : Fin N, Complex.normSq (x n) := by
  classical
  let U : Matrix (Fin N) (Fin N) ℂ := hQ.isHermitian.eigenvectorUnitary
  let lam : Fin N → ℝ := hQ.isHermitian.eigenvalues
  let y : Fin N → ℂ := Uᴴ *ᵥ x
  have hQeq : Q = U * Matrix.diagonal (Complex.ofReal ∘ lam) * Uᴴ := by
    simpa [U, lam, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using
      hQ.isHermitian.spectral_theorem
  have hUU : U * Uᴴ = 1 := Unitary.coe_mul_star_self hQ.isHermitian.eigenvectorUnitary
  have hsum_norm (v : Fin N → ℂ) :
      ((∑ i : Fin N, Complex.normSq (v i) : ℝ) : ℂ) = star v ⬝ᵥ v := by
    simp only [dotProduct, Pi.star_apply, RCLike.star_def, mul_comm, Complex.mul_conj,
      Complex.ofReal_sum]
  have hy_norm : (∑ i : Fin N, Complex.normSq (y i)) = ∑ n : Fin N, Complex.normSq (x n) := by
    have h2 : star y ⬝ᵥ y = star x ⬝ᵥ x := by
      rw [show y = Uᴴ *ᵥ x from rfl, Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose,
        Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, hUU, Matrix.vecMul_one]
    exact Complex.ofReal_injective ((hsum_norm y).trans (h2.trans (hsum_norm x).symm))
  have hquad : (star x ⬝ᵥ (Q *ᵥ x)).re = ∑ i : Fin N, lam i * Complex.normSq (y i) := by
    have hq1 : star x ⬝ᵥ (Q *ᵥ x) =
        star y ⬝ᵥ (Matrix.diagonal (Complex.ofReal ∘ lam) *ᵥ y) := by
      rw [hQeq, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
        Matrix.dotProduct_mulVec, ← star_conjTranspose_mulVec]
    rw [hq1]
    simp only [dotProduct, Matrix.mulVec_diagonal, Function.comp_apply, Pi.star_apply,
      Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [show star (y i) * ((lam i : ℂ) * y i) = (lam i : ℂ) * (y i * star (y i)) by ring,
      RCLike.star_def, Complex.mul_conj, ← Complex.ofReal_mul, Complex.ofReal_re]
  have htr : (Q.trace).re = ∑ j : Fin N, lam j := by
    rw [hQ.isHermitian.trace_eq_sum_eigenvalues, Complex.re_sum]
    simp [lam]
  rw [hquad, ← hy_norm, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  refine mul_le_mul_of_nonneg_right ?_ (Complex.normSq_nonneg _)
  rw [htr]
  exact Finset.single_le_sum (fun j _ ↦ hQ.eigenvalues_nonneg j) (Finset.mem_univ i)

/-- Cauchy-Schwarz inequality for finite complex dot products:
`Complex.normSq (star u ⬝ᵥ v) ≤ (∑ n, Complex.normSq (u n)) * (∑ n, Complex.normSq (v n))`. -/
theorem normSq_dotProduct_le (u v : Fin N → ℂ) :
    Complex.normSq (star u ⬝ᵥ v) ≤
      (∑ n : Fin N, Complex.normSq (u n)) * (∑ n : Fin N, Complex.normSq (v n)) := by
  rw [Complex.normSq_eq_norm_sq, dotProduct]
  have htri : ‖∑ n : Fin N, star (u n) * v n‖ ≤ ∑ n : Fin N, ‖u n‖ * ‖v n‖ := by
    refine (norm_sum_le Finset.univ _).trans (Finset.sum_le_sum fun n _ ↦ ?_)
    rw [Complex.norm_mul, norm_star]
  have hpow : ‖∑ n : Fin N, star (u n) * v n‖ ^ 2 ≤ (∑ n : Fin N, ‖u n‖ * ‖v n‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) htri 2
  refine hpow.trans ?_
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun n ↦ ‖u n‖) (fun n ↦ ‖v n‖)
  simpa only [← Complex.normSq_eq_norm_sq] using hcs

private theorem sum_normSq_mulVec_le (A : Matrix (Fin N) (Fin M) ℂ) (v : Fin M → ℂ) :
    (∑ n : Fin N, Complex.normSq ((A *ᵥ v) n)) ≤
      (∑ n : Fin N, ∑ m : Fin M, Complex.normSq (A n m)) *
        (∑ m : Fin M, Complex.normSq (v m)) := by
  have hrow : ∀ n : Fin N, Complex.normSq ((A *ᵥ v) n) ≤
      (∑ m : Fin M, Complex.normSq (A n m)) * (∑ m : Fin M, Complex.normSq (v m)) := by
    intro n
    have hdot : (A *ᵥ v) n = star (fun m ↦ star (A n m)) ⬝ᵥ v := by
      simp [Matrix.mulVec, dotProduct]
    rw [hdot]
    simpa [Complex.normSq_conj] using normSq_dotProduct_le (fun m ↦ star (A n m)) v
  calc (∑ n : Fin N, Complex.normSq ((A *ᵥ v) n))
      ≤ ∑ n : Fin N, (∑ m : Fin M, Complex.normSq (A n m)) *
          (∑ m : Fin M, Complex.normSq (v m)) := Finset.sum_le_sum fun n _ ↦ hrow n
    _ = (∑ n : Fin N, ∑ m : Fin M, Complex.normSq (A n m)) *
          (∑ m : Fin M, Complex.normSq (v m)) := (Finset.sum_mul _ _ _).symm

private theorem conjTranspose_targetResponse_mulVec (N : ℕ) (β : ℂ) (θ : ℝ) (h : Fin N → ℂ) :
    (targetResponse N β θ)ᴴ *ᵥ h =
      (star β * (star (ulaSteering N θ) ⬝ᵥ h)) • ulaSteering N θ := by
  ext n
  simp only [targetResponse_def, Matrix.conjTranspose_smul, Matrix.conjTranspose_vecMulVec,
    star_star, Matrix.mulVec, dotProduct, Matrix.smul_apply, Matrix.vecMulVec_apply,
    Pi.smul_apply, smul_eq_mul, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- Global finite upper bound on `sensingSinrCov net Φ Q` over all energy-conserving STAR-RIS
configurations `Φ` and all positive semidefinite `Q` with `Q.trace.re ≤ net.pMax`. -/
theorem sensingSinrCov_le_upperBound {Q : Matrix (Fin N) (Fin N) ℂ} (hQ : Q.PosSemidef)
    (net : IsacNetwork N M K I) (Φ : StarRisElements M) (hΦ : Φ.EnergyConserving)
    (hp : (Q.trace).re ≤ net.pMax) (hN : 0 < N) (hσ : 0 < net.sigmaSqr) :
    sensingSinrCov net Φ Q ≤
      (2 * ((∑ n : Fin N, Complex.normSq (net.hBt n)) +
          (∑ n : Fin N, ∑ m : Fin M, Complex.normSq (net.Hbr n m)) *
            (∑ m : Fin M, Complex.normSq (net.hRt m)))) ^ 2 *
        (Complex.normSq net.beta0 * (N : ℝ) ^ 2 * net.pMax) /
        ((N : ℝ) * net.sigmaSqr) := by
  let hT := effectiveTargetChannel net Φ
  let A0 := targetResponse N net.beta0 net.theta0
  let B : ℝ := 2 * ((∑ n : Fin N, Complex.normSq (net.hBt n)) +
    (∑ n : Fin N, ∑ m : Fin M, Complex.normSq (net.Hbr n m)) *
      (∑ m : Fin M, Complex.normSq (net.hRt m)))
  have hB_nonneg : 0 ≤ B := by
    refine mul_nonneg (by norm_num) (add_nonneg
      (Finset.sum_nonneg fun n _ ↦ Complex.normSq_nonneg _)
      (mul_nonneg (Finset.sum_nonneg fun n _ ↦ Finset.sum_nonneg fun m _ ↦ Complex.normSq_nonneg _)
        (Finset.sum_nonneg fun m _ ↦ Complex.normSq_nonneg _)))
  have hhT_le : (∑ n : Fin N, Complex.normSq (hT n)) ≤ B := by
    have htri : ∀ n : Fin N, Complex.normSq (hT n) ≤
        2 * Complex.normSq (net.hBt n) +
          2 * Complex.normSq ((net.Hbr *ᵥ (Φ.transMatrix *ᵥ net.hRt)) n) := by
      intro n
      have h1 : Complex.normSq (net.hBt n + (net.Hbr *ᵥ (Φ.transMatrix *ᵥ net.hRt)) n) ≤
          2 * Complex.normSq (net.hBt n) +
            2 * Complex.normSq ((net.Hbr *ᵥ (Φ.transMatrix *ᵥ net.hRt)) n) := by
        rw [Complex.normSq_add]
        have hsq : 0 ≤ Complex.normSq (net.hBt n - (net.Hbr *ᵥ (Φ.transMatrix *ᵥ net.hRt)) n) :=
          Complex.normSq_nonneg _
        rw [Complex.normSq_sub] at hsq
        linarith
      simpa only [hT, effectiveTargetChannel_apply] using h1
    have hmul : (∑ n : Fin N, Complex.normSq ((net.Hbr *ᵥ (Φ.transMatrix *ᵥ net.hRt)) n)) ≤
        (∑ n : Fin N, ∑ m : Fin M, Complex.normSq (net.Hbr n m)) *
          (∑ m : Fin M, Complex.normSq (net.hRt m)) := by
      calc (∑ n : Fin N, Complex.normSq ((net.Hbr *ᵥ (Φ.transMatrix *ᵥ net.hRt)) n))
          ≤ (∑ n : Fin N, ∑ m : Fin M, Complex.normSq (net.Hbr n m)) *
              (∑ m : Fin M, Complex.normSq ((Φ.transMatrix *ᵥ net.hRt) m)) :=
            sum_normSq_mulVec_le net.Hbr (Φ.transMatrix *ᵥ net.hRt)
        _ ≤ (∑ n : Fin N, ∑ m : Fin M, Complex.normSq (net.Hbr n m)) *
              (∑ m : Fin M, Complex.normSq (net.hRt m)) :=
            mul_le_mul_of_nonneg_left (hΦ.sum_normSq_transMatrix_mulVec_le net.hRt)
              (Finset.sum_nonneg fun n _ ↦ Finset.sum_nonneg fun m _ ↦ Complex.normSq_nonneg _)
    calc (∑ n : Fin N, Complex.normSq (hT n))
        ≤ ∑ n : Fin N, (2 * Complex.normSq (net.hBt n) +
            2 * Complex.normSq ((net.Hbr *ᵥ (Φ.transMatrix *ᵥ net.hRt)) n)) :=
          Finset.sum_le_sum fun n _ ↦ htri n
      _ = 2 * (∑ n : Fin N, Complex.normSq (net.hBt n)) +
            2 * (∑ n : Fin N, Complex.normSq ((net.Hbr *ᵥ (Φ.transMatrix *ᵥ net.hRt)) n)) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      _ ≤ B := by dsimp [B]; linarith
  have hA0hT : (∑ n : Fin N, Complex.normSq ((A0ᴴ *ᵥ hT) n)) ≤
      Complex.normSq net.beta0 * (N : ℝ) ^ 2 * B := by
    let a := ulaSteering N net.theta0
    rw [show A0ᴴ *ᵥ hT = (star net.beta0 * (star a ⬝ᵥ hT)) • a from
      conjTranspose_targetResponse_mulVec N net.beta0 net.theta0 hT]
    have hsum : (∑ n : Fin N, Complex.normSq (((star net.beta0 * (star a ⬝ᵥ hT)) • a) n)) =
        Complex.normSq net.beta0 * Complex.normSq (star a ⬝ᵥ hT) *
          (∑ n : Fin N, Complex.normSq (a n)) := by
      simp only [Pi.smul_apply, smul_eq_mul, Complex.normSq_mul, RCLike.star_def,
        Complex.normSq_conj]
      rw [← Finset.mul_sum]
    rw [hsum, sum_normSq_ulaSteering]
    have hcs : Complex.normSq (star a ⬝ᵥ hT) ≤ (N : ℝ) * B := by
      calc Complex.normSq (star a ⬝ᵥ hT)
          ≤ (∑ n : Fin N, Complex.normSq (a n)) * (∑ n : Fin N, Complex.normSq (hT n)) :=
            normSq_dotProduct_le a hT
        _ = (N : ℝ) * (∑ n : Fin N, Complex.normSq (hT n)) := by rw [sum_normSq_ulaSteering]
        _ ≤ (N : ℝ) * B := mul_le_mul_of_nonneg_left hhT_le (Nat.cast_nonneg N)
    calc Complex.normSq net.beta0 * Complex.normSq (star a ⬝ᵥ hT) * (N : ℝ)
        ≤ Complex.normSq net.beta0 * ((N : ℝ) * B) * (N : ℝ) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hcs (Complex.normSq_nonneg _)) (Nat.cast_nonneg N)
      _ = Complex.normSq net.beta0 * (N : ℝ) ^ 2 * B := by ring
  have hnum_le :
      (∑ n : Fin N, Complex.normSq (hT n)) *
        ((Matrix.vecMulVec hT (star hT) * (A0 * Q * A0ᴴ)).trace).re ≤
      B ^ 2 * (Complex.normSq net.beta0 * (N : ℝ) ^ 2 * net.pMax) := by
    have hQtr_nonneg : 0 ≤ (Q.trace).re := (RCLike.nonneg_iff.mp hQ.trace_nonneg).1
    have htr_le : ((Matrix.vecMulVec hT (star hT) * (A0 * Q * A0ᴴ)).trace).re ≤
        net.pMax * (Complex.normSq net.beta0 * (N : ℝ) ^ 2 * B) := by
      rw [trace_vecMulVec_mul, star_dotProduct_conj_mulVec]
      calc (star (A0ᴴ *ᵥ hT) ⬝ᵥ (Q *ᵥ (A0ᴴ *ᵥ hT))).re
          ≤ (Q.trace).re * ∑ n : Fin N, Complex.normSq ((A0ᴴ *ᵥ hT) n) :=
            re_dotProduct_mulVec_le_trace_mul_normSq hQ _
        _ ≤ net.pMax * (Complex.normSq net.beta0 * (N : ℝ) ^ 2 * B) :=
            mul_le_mul hp hA0hT (Finset.sum_nonneg fun n _ ↦ Complex.normSq_nonneg _)
              (le_trans hQtr_nonneg hp)
    calc (∑ n : Fin N, Complex.normSq (hT n)) *
          ((Matrix.vecMulVec hT (star hT) * (A0 * Q * A0ᴴ)).trace).re
        ≤ B * (net.pMax * (Complex.normSq net.beta0 * (N : ℝ) ^ 2 * B)) :=
          mul_le_mul hhT_le htr_le (trace_vecMulVec_mul_conj_nonneg hQ _ _).2 hB_nonneg
      _ = B ^ 2 * (Complex.normSq net.beta0 * (N : ℝ) ^ 2 * net.pMax) := by ring
  have hden_pos : (0 : ℝ) < (N : ℝ) * net.sigmaSqr := mul_pos (Nat.cast_pos.mpr hN) hσ
  have hnum_nonneg : 0 ≤ B ^ 2 * (Complex.normSq net.beta0 * (N : ℝ) ^ 2 * net.pMax) :=
    mul_nonneg (sq_nonneg B) (mul_nonneg (mul_nonneg (Complex.normSq_nonneg _) (sq_nonneg _))
      (le_trans (RCLike.nonneg_iff.mp hQ.trace_nonneg).1 hp))
  rw [sensingSinrCov_def]
  exact div_le_div₀ hnum_nonneg hnum_le hden_pos (sensingSinrCov_den_ge hQ net Φ)

/-! ### 3. Joint Optimization Problem $\mathbf{P_A}$ -/

/-- Feasibility predicate for the joint active-passive beamforming and common-rate optimization
problem $\mathbf{P_A}$:
- Total BS transmit power constraint $\mathrm{Tr}(\mathbf{Q}) \le P_{\max}$;
- Common-stream rate allocation $\sum_{k=1}^K c_k \le \min_k R_{c,k}$ and $c_k \ge 0$;
- Per-GT QoS rate requirement $c_k + R_{\mathrm{p},k} \ge R_k^{\mathrm{th}}$;
- STAR-RIS energy conservation $\beta_m^{\mathrm{t}} + \beta_m^{\mathrm{r}} = 1$,
  $\beta_m^p \in [0, 1]$, and $\theta_m^p \in [0, 2\pi)$. -/
def FeasiblePA [NeZero K] (net : IsacNetwork N M K I) (Φ : StarRisElements M)
    (prec : RsmaPrecoders N K) : Prop :=
  prec.totalPower ≤ net.pMax ∧
    (∑ k : Fin K, prec.c k) ≤ minCommonRate net Φ prec ∧
    (∀ k : Fin K, net.rateTh k ≤ prec.c k + privateRate net Φ prec k) ∧
    (∀ k : Fin K, 0 ≤ prec.c k) ∧
    Φ.EnergyConserving

lemma feasiblePA_def [NeZero K] (net : IsacNetwork N M K I) (Φ : StarRisElements M)
    (prec : RsmaPrecoders N K) :
    FeasiblePA net Φ prec =
      (prec.totalPower ≤ net.pMax ∧
        (∑ k : Fin K, prec.c k) ≤ minCommonRate net Φ prec ∧
        (∀ k : Fin K, net.rateTh k ≤ prec.c k + privateRate net Φ prec k) ∧
        (∀ k : Fin K, 0 ≤ prec.c k) ∧
        Φ.EnergyConserving) := by
  rfl

@[simp, grind =] lemma feasiblePA_iff [NeZero K] {net : IsacNetwork N M K I}
    {Φ : StarRisElements M} {prec : RsmaPrecoders N K} :
    FeasiblePA net Φ prec ↔
      prec.totalPower ≤ net.pMax ∧
        (∑ k : Fin K, prec.c k) ≤ minCommonRate net Φ prec ∧
        (∀ k : Fin K, net.rateTh k ≤ prec.c k + privateRate net Φ prec k) ∧
        (∀ k : Fin K, 0 ≤ prec.c k) ∧
        Φ.EnergyConserving := by
  rfl

/-- Global optimality predicate for a pair `(Φ, prec)` in problem $\mathbf{P_A}$. -/
def IsOptimalPA [NeZero K] (net : IsacNetwork N M K I) (Φ : StarRisElements M)
    (prec : RsmaPrecoders N K) : Prop :=
  FeasiblePA net Φ prec ∧
    ∀ Φ' : StarRisElements M, ∀ prec' : RsmaPrecoders N K,
      FeasiblePA net Φ' prec' → sensingSinr net Φ' prec' ≤ sensingSinr net Φ prec

lemma isOptimalPA_def [NeZero K] (net : IsacNetwork N M K I) (Φ : StarRisElements M)
    (prec : RsmaPrecoders N K) :
    IsOptimalPA net Φ prec =
      (FeasiblePA net Φ prec ∧
        ∀ Φ' : StarRisElements M, ∀ prec' : RsmaPrecoders N K,
          FeasiblePA net Φ' prec' → sensingSinr net Φ' prec' ≤ sensingSinr net Φ prec) := by
  rfl

@[simp, grind =] lemma isOptimalPA_iff [NeZero K] {net : IsacNetwork N M K I}
    {Φ : StarRisElements M} {prec : RsmaPrecoders N K} :
    IsOptimalPA net Φ prec ↔
      FeasiblePA net Φ prec ∧
        ∀ Φ' : StarRisElements M, ∀ prec' : RsmaPrecoders N K,
          FeasiblePA net Φ' prec' → sensingSinr net Φ' prec' ≤ sensingSinr net Φ prec := by
  rfl

end RatesAndSinr

end Papers.arxiv_2411_09154
