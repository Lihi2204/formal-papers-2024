module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tianya Li, Yongpeng Wu, Junyuan Gao, Wenjun
   Zhang, Xiang-Gen Xia, Derrick Wing Kwan Ng, Chengshan Xiao, "Asynchronous MIMO-OFDM Massive
   Unsourced Random Access with Codeword Collisions", arXiv:2405.11883 (v1),
   https://arxiv.org/abs/2405.11883. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_11883.GbCr2Algorithm
public import Mathlib.Analysis.InnerProductSpace.PiL2

import PaperLib.LinearAlgebra.Matrix.Woodbury
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.FinCases

/-!
# Flat-Fading GB-CR² Extension and Constellation-Aided Offset Refinement

Formalization of Section 4, flat-fading branches of Algorithm 2, Remark 3, Remark `l. 464`, and
Figure 6 of Tianya Li et al.,
"Asynchronous MIMO-OFDM Massive Unsourced Random Access with Codeword Collisions"
(`arXiv:2405.11883v1`), using standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source correspondence (`main.tex`, `ll. 394–465`)

* `\label{equ-41}`, `\label{equ-42}` (`ll. 416–427`), Remark `l. 464`, Remark 3 (`ll. 460–462`):
  `flatReceivedSignal`, `lmmseChannelEstimator`, `equ42_esop_lmmse_eq`,
  `flatReceivedSignal_esop_row`, `equ42_esop_row_superposition`, `remark3_fsf_vs_flat_subcarriers`.
* `\label{equ-43}` (`l. 429`, `ll. 429–436`), `\label{alg-2}` (`ll. 394–405`):
  `flatGridPhase`, `FlatCollisionGraph`, `flatCompensatedChannel`, `flatEdgeWeight`,
  `flatPathWeight`, `flatFindMinWeightPath`, `flatValidPath`, `flatMinEnergySlot`,
  `flatNonCollidedSlots`, `flatAvgChannel`, `flatSicUpdate`, `FlatRecoveredPath`, `gbCr2FlatStep`,
  `gbCr2FlatRun`, `gbCr2FlatRun_length_le`, `flatReCeUpdate`, `flatExactRecovery_of_collisionFree`,
  `flatSicRecovery_of_partiallyCollided`.
* `\label{equ-45}`–`\label{equ-49}`, `\label{pic-6}` (`figure/rotation.pdf`, `ll. 438–457`):
  `codingReceivedSignal`, `codingLmmseSymbols`, `equ46_codingLmmse_eq_woodbury`,
  `compensateCodingSymbols`, `bpskRotationMetric`, `bpskRotationMetric_ideal`,
  `bpskRotationMetric_norm_sq_phase_dispersion`, `bpskRotationMetric_le_of_phase_dispersion`,
  `bpskRotationMetric_lt_of_phase_dispersion`, `bpskRotationMetric_const_rotation_crossing_lt`,
  `constellationOffsetRefine`, `constellationOffsetRefine_spec`,
  `constellationOffsetRefine_eq_of_strict_lt`, and `table1_flat_fading_joint_witness`.

## Source notes

* `main.tex:444` swaps `\mod` and `\lceil \cdot \rceil` in prose (`t = \mod[(l-1)/S]+1`,
  `s = \lceil l/S \rceil`); per `P_k` (`main.tex:439`), the coding-symbol offset is `l / S` and the
  subcarrier index is `l % S`, which `compensateCodingSymbols` implements.
* `main.tex:421` writes `I_S` in `equ-42`, matching `S × S` covariance when `A ∈ ℂ^{S × N}` and
  reducing to `I_N` for ESOP (`A = I_N`, `S = N`). `main.tex:425` writes `z ∈ ℂ^{N × 1}`, which
  represents a `1 × M` row error vector on each row `x̂_n^t`.
* `SystemModel.lean` defines `table1FlatParams` and `table1FsfParams` in a non-`@[expose]` public
  section without field projection lemmas, so `remark3_fsf_vs_flat_subcarriers` witnesses explicit
  `OfdmSystemParams` matching Table 1 (`S = 128` vs `S = 1024`, `Nc = 2048`, `L = 72`), while
  `table1_flat_fading_joint_witness` instantiates `table1FlatParams` directly.
-/

public section

namespace Papers.arxiv_2405_11883

open scoped BigOperators Matrix Matrix.Norms.Frobenius

/-! ### Section 1: Flat-Fading Signal Model, ESOP LMMSE, and Remark 3 -/

/-- Flat-fading received preamble signal `Y^t = ∑_k diag(p_k^t) A c_k^t h_k^T + Z`
(`equ-41`, `main.tex:416`). -/
noncomputable def flatReceivedSignal {S N Ka M : ℕ} (pVec : Fin Ka → Fin S → ℂ)
    (A : Matrix (Fin S) (Fin N) ℂ) (d : Fin Ka → Fin N) (h : Fin Ka → Fin M → ℂ)
    (Z : Matrix (Fin S) (Fin M) ℂ) : Matrix (Fin S) (Fin M) ℂ :=
  (∑ k : Fin Ka, Matrix.diagonal (pVec k) *
    Matrix.of (fun s m ↦ sparcEncodedSignal A (d k) s * h k m)) + Z

theorem flatReceivedSignal_def {S N Ka M : ℕ} (pVec : Fin Ka → Fin S → ℂ)
    (A : Matrix (Fin S) (Fin N) ℂ) (d : Fin Ka → Fin N) (h : Fin Ka → Fin M → ℂ)
    (Z : Matrix (Fin S) (Fin M) ℂ) :
    flatReceivedSignal pVec A d h Z = (∑ k : Fin Ka, Matrix.diagonal (pVec k) *
      Matrix.of (fun s m ↦ sparcEncodedSignal A (d k) s * h k m)) + Z := by rfl

@[simp, grind =]
theorem flatReceivedSignal_apply {S N Ka M : ℕ} (pVec : Fin Ka → Fin S → ℂ)
    (A : Matrix (Fin S) (Fin N) ℂ) (d : Fin Ka → Fin N) (h : Fin Ka → Fin M → ℂ)
    (Z : Matrix (Fin S) (Fin M) ℂ) (s : Fin S) (m : Fin M) :
    flatReceivedSignal pVec A d h Z s m =
      (∑ k : Fin Ka, pVec k s * A s (d k) * h k m) + Z s m := by
  rw [flatReceivedSignal_def, Matrix.add_apply, Matrix.sum_apply]
  congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [Matrix.diagonal_mul, Matrix.of_apply, sparcEncodedSignal_apply]; ring

/-- LMMSE channel estimator `X̂^t = A^H (A A^H + σ_n^2 I_S)⁻¹ Y^t` (`equ-42`, `main.tex:421`). -/
noncomputable def lmmseChannelEstimator {S N M : ℕ} (A : Matrix (Fin S) (Fin N) ℂ)
    (sigNSq : ℝ) (Y : Matrix (Fin S) (Fin M) ℂ) : Matrix (Fin N) (Fin M) ℂ :=
  Aᴴ * (A * Aᴴ + (sigNSq : ℂ) • (1 : Matrix (Fin S) (Fin S) ℂ))⁻¹ * Y

theorem lmmseChannelEstimator_def {S N M : ℕ} (A : Matrix (Fin S) (Fin N) ℂ)
    (sigNSq : ℝ) (Y : Matrix (Fin S) (Fin M) ℂ) :
    lmmseChannelEstimator A sigNSq Y =
      Aᴴ * (A * Aᴴ + (sigNSq : ℂ) • (1 : Matrix (Fin S) (Fin S) ℂ))⁻¹ * Y := by rfl

/-- Under ESOP (`A = I_N`) and `0 ≤ σ_n^2`, `lmmseChannelEstimator` simplifies to scalar
rescaling `Y / (σ_n^2 + 1)` (`equ-42`, `main.tex:421`). -/
theorem equ42_esop_lmmse_eq {N M : ℕ} {sigNSq : ℝ} (hsig : 0 ≤ sigNSq)
    (Y : Matrix (Fin N) (Fin M) ℂ) :
    lmmseChannelEstimator (1 : Matrix (Fin N) (Fin N) ℂ) sigNSq Y =
      ((sigNSq + 1 : ℝ)⁻¹ : ℂ) • Y := by
  have hneR : sigNSq + 1 ≠ 0 := by linarith
  have hsum : (1 : Matrix (Fin N) (Fin N) ℂ) * 1 + (sigNSq : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ) =
      ((sigNSq + 1 : ℝ) : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ) := by
    rw [Matrix.mul_one]
    nth_rw 1 [← one_smul ℂ (1 : Matrix (Fin N) (Fin N) ℂ)]
    rw [← add_smul, add_comm (1 : ℂ), Complex.ofReal_add, Complex.ofReal_one]
  have hinv : (((sigNSq + 1 : ℝ) : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ))⁻¹ =
      ((sigNSq + 1 : ℝ)⁻¹ : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ) := by
    apply Matrix.inv_eq_right_inv
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul, ← Complex.ofReal_inv,
      ← Complex.ofReal_mul, mul_inv_cancel₀ hneR, Complex.ofReal_one, one_smul]
  rw [lmmseChannelEstimator_def, Matrix.conjTranspose_one, Matrix.one_mul, hsum, hinv,
    Matrix.smul_mul, Matrix.one_mul]

/-- Row-wise ESOP superposition (`main.tex:425`, Remark `l. 464`): before rescaling, row `n` of
the received signal shifts each colliding user's phase `p_k^t(n)` directly onto `h_k`. -/
theorem flatReceivedSignal_esop_row {N Ka M : ℕ} (pVec : Fin Ka → Fin N → ℂ)
    (d : Fin Ka → Fin N) (h : Fin Ka → Fin M → ℂ) (Z : Matrix (Fin N) (Fin M) ℂ) (n : Fin N) :
    flatReceivedSignal pVec (1 : Matrix (Fin N) (Fin N) ℂ) d h Z n =
      (∑ k ∈ Finset.univ.filter (fun k ↦ d k = n), pVec k n • h k) + Z n := by
  ext m
  simp only [flatReceivedSignal_apply, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    Matrix.one_apply]
  congr 1; rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  by_cases hk : d k = n <;> simp [hk, Ne.symm]

/-- ESOP LMMSE row superposition (`equ-42` + `l. 425` + Remark `l. 464`): row `n` equals
`(σ_n^2 + 1)⁻¹ • (∑_{k : d_k = n} p_k^t(n) h_k + z_n)`, transferring coupled phase rotations
from codewords onto channel vectors. -/
theorem equ42_esop_row_superposition {N Ka M : ℕ} (pVec : Fin Ka → Fin N → ℂ)
    (d : Fin Ka → Fin N) (h : Fin Ka → Fin M → ℂ) (Z : Matrix (Fin N) (Fin M) ℂ)
    {sigNSq : ℝ} (hsig : 0 ≤ sigNSq) (n : Fin N) :
    lmmseChannelEstimator (1 : Matrix (Fin N) (Fin N) ℂ) sigNSq
        (flatReceivedSignal pVec 1 d h Z) n =
      ((sigNSq + 1 : ℝ)⁻¹ : ℂ) •
        ((∑ k ∈ Finset.univ.filter (fun k ↦ d k = n), pVec k n • h k) + Z n) := by
  rw [equ42_esop_lmmse_eq hsig]
  change ((sigNSq + 1 : ℝ)⁻¹ : ℂ) • flatReceivedSignal pVec 1 d h Z n = _
  rw [flatReceivedSignal_esop_row]

/-- Remark 3 (`main.tex:460–462`): Table 1 models flat fading (`S = 128`) as narrowband and FSF
(`S = 1024`) as wideband under the same `Nc = 2048` and `L = 72`. -/
theorem remark3_fsf_vs_flat_subcarriers :
    ∃ pFlat pFsf : OfdmSystemParams,
      pFlat.S = 128 ∧ pFsf.S = 1024 ∧ pFlat.Nc = 2048 ∧ pFlat.S < pFsf.S ∧
        pFsf.S < pFlat.Nc ∧ pFlat.Nc = pFsf.Nc ∧ pFlat.L = pFsf.L ∧ pFlat.L = 72 := by
  let pFlat : OfdmSystemParams :=
    { Nc := 2048, S := 128, L := 72, hNc := by decide, hS := by decide, hL := by decide,
      subcarriers := fun s ↦ ⟨s.val, by omega⟩, hInj := fun _ _ h ↦ Fin.ext (Fin.mk.inj h) }
  let pFsf : OfdmSystemParams :=
    { Nc := 2048, S := 1024, L := 72, hNc := by decide, hS := by decide, hL := by decide,
      subcarriers := fun s ↦ ⟨s.val, by omega⟩, hInj := fun _ _ h ↦ Fin.ext (Fin.mk.inj h) }
  exact ⟨pFlat, pFsf, rfl, rfl, rfl, by decide, by decide, rfl, rfl, rfl⟩

/-! ### Section 2: 3D Quantized TO+CFO Grid Phase and Flat-Fading GB-CR² -/

/-- Flat-fading TO+CFO phase `q^t_s(τ, ε) = q^t(ε) exp(-2πi · subcarriers s · τ / Nc)`
(`main.tex:153, 436`, 1-based stage `t`). -/
noncomputable def flatGridPhase (p : OfdmSystemParams) (t : ℕ) (s : Fin p.S)
    (τ : ℕ) (ε : ℝ) : ℂ :=
  cfoGridPhase p.Nc p.L t ε *
    Complex.exp (-2 * Real.pi * Complex.I * (p.subcarriers s : ℕ) * (τ : ℕ) / (p.Nc : ℂ))

theorem flatGridPhase_def (p : OfdmSystemParams) (t : ℕ) (s : Fin p.S) (τ : ℕ) (ε : ℝ) :
    flatGridPhase p t s τ ε = cfoGridPhase p.Nc p.L t ε * Complex.exp
      (-2 * Real.pi * Complex.I * (p.subcarriers s : ℕ) * (τ : ℕ) / (p.Nc : ℂ)) := by rfl

/-- `flatGridPhase` factors as `cfoGridPhase * toDelayDiag p τ s s`. -/
theorem flatGridPhase_eq_cfoGridPhase_mul_toDelayDiag (p : OfdmSystemParams) (t : ℕ)
    (s : Fin p.S) (τ : ℕ) (ε : ℝ) :
    flatGridPhase p t s τ ε = cfoGridPhase p.Nc p.L t ε * toDelayDiag p τ s s := by
  rw [flatGridPhase_def, toDelayDiag_apply, ite_eq_left rfl]

/-- Zero timing offset reduces `flatGridPhase` to `cfoGridPhase`. -/
@[simp]
theorem flatGridPhase_zero_to (p : OfdmSystemParams) (t : ℕ) (s : Fin p.S) (ε : ℝ) :
    flatGridPhase p t s 0 ε = cfoGridPhase p.Nc p.L t ε := by
  simp [flatGridPhase_def]

/-- Zero TO and zero CFO yield unit phase. -/
theorem flatGridPhase_zero_zero (p : OfdmSystemParams) (t : ℕ) (s : Fin p.S) :
    flatGridPhase p t s 0 0 = 1 := by
  simp [flatGridPhase_def]

/-- Every `flatGridPhase` lies on the unit circle. -/
theorem norm_flatGridPhase_eq_one (p : OfdmSystemParams) (t : ℕ) (s : Fin p.S)
    (τ : ℕ) (ε : ℝ) : ‖flatGridPhase p t s τ ε‖ = 1 := by
  have hexp : -2 * (Real.pi : ℂ) * Complex.I * ((p.subcarriers s : ℕ) : ℂ) * (τ : ℂ) /
      (p.Nc : ℂ) =
      ((-2 * Real.pi * (p.subcarriers s : ℕ) * (τ : ℝ) / p.Nc : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [flatGridPhase_def, norm_mul, norm_cfoGridPhase_eq_one, one_mul, hexp]
  exact Complex.norm_exp_ofReal_mul_I _

/-- Every `flatGridPhase` is nonzero. -/
theorem flatGridPhase_ne_zero (p : OfdmSystemParams) (t : ℕ) (s : Fin p.S)
    (τ : ℕ) (ε : ℝ) : flatGridPhase p t s τ ε ≠ 0 :=
  norm_ne_zero_iff.mp (by rw [norm_flatGridPhase_eq_one]; exact one_ne_zero)

/-- Additivity of `flatGridPhase` in `(τ, ε)`. -/
theorem flatGridPhase_add (p : OfdmSystemParams) (t : ℕ) (s : Fin p.S)
    (τ₁ τ₂ : ℕ) (ε₁ ε₂ : ℝ) :
    flatGridPhase p t s (τ₁ + τ₂) (ε₁ + ε₂) =
      flatGridPhase p t s τ₁ ε₁ * flatGridPhase p t s τ₂ ε₂ := by
  simp only [flatGridPhase_def, cfoGridPhase_def]
  rw [mul_mul_mul_comm]
  congr 1
  · rw [← Complex.exp_add]; congr 1; push_cast; ring
  · rw [← Complex.exp_add]; congr 1; push_cast; ring

/-- Distinct subcarriers with positive small timing offset (`0 < τ` and
`|(s₁ : ℤ) - (s₂ : ℤ)| * τ < Nc`) produce distinct `flatGridPhase` values. -/
theorem flatGridPhase_ne_of_subcarrier_diff (p : OfdmSystemParams) (t : ℕ) {s₁ s₂ : Fin p.S}
    (hs : s₁ ≠ s₂) {τ : ℕ} (hτ : 0 < τ)
    (hlt : |(p.subcarriers s₁ : ℤ) - (p.subcarriers s₂ : ℤ)| * (τ : ℤ) < (p.Nc : ℤ))
    (ε : ℝ) :
    flatGridPhase p t s₁ τ ε ≠ flatGridPhase p t s₂ τ ε := by
  intro heq
  rw [flatGridPhase_def, flatGridPhase_def] at heq
  obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp
    (mul_left_cancel₀ (cfoGridPhase_ne_zero p.Nc p.L t ε) heq)
  have hNc0 : (p.Nc : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr p.hNc.ne'
  have h2piI : (2 * Real.pi * Complex.I : ℂ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      Complex.I_ne_zero
  have hdiv := congrArg (· * (p.Nc : ℂ)) hk
  rw [div_mul_cancel₀ _ hNc0, add_mul, div_mul_cancel₀ _ hNc0] at hdiv
  have hmul : 2 * Real.pi * Complex.I * ((-(((p.subcarriers s₁ : ℤ) -
      (p.subcarriers s₂ : ℤ)) * (τ : ℤ)) : ℤ) : ℂ) =
      2 * Real.pi * Complex.I * ((k * (p.Nc : ℤ) : ℤ) : ℂ) := by
    push_cast; linear_combination hdiv
  have hdiffC : ((-(((p.subcarriers s₁ : ℤ) - (p.subcarriers s₂ : ℤ)) * (τ : ℤ)) : ℤ) : ℂ) =
      ((k * (p.Nc : ℤ) : ℤ) : ℂ) := mul_left_cancel₀ h2piI hmul
  have hdiffZ : -(((p.subcarriers s₁ : ℤ) - (p.subcarriers s₂ : ℤ)) * (τ : ℤ)) =
      k * (p.Nc : ℤ) := by exact_mod_cast hdiffC
  have hk0 : k = 0 := by
    by_contra hkne
    have hNc_pos : (0 : ℤ) < p.Nc := Int.natCast_pos.mpr p.hNc
    have hle : (p.Nc : ℤ) ≤ |k * (p.Nc : ℤ)| := by
      rw [abs_mul, abs_of_pos hNc_pos]
      exact le_mul_of_one_le_left hNc_pos.le (Int.one_le_abs hkne)
    rw [← hdiffZ, abs_neg, abs_mul, abs_of_nonneg (Int.natCast_nonneg τ)] at hle; omega
  rw [hk0, zero_mul, neg_eq_zero, mul_eq_zero] at hdiffZ
  rcases hdiffZ with hsub | hτ0
  · exact hs (p.hInj (by omega))
  · omega

/-- Multi-stage collision graph for flat fading (`N = S`), storing `Nt`, subcarrier codeword
indices `Fin S`, Euclidean `ℓ₂` node channels `EuclideanSpace ℂ (Fin M)`, and candidate paths. -/
@[ext]
structure FlatCollisionGraph (S M Tp : ℕ) where
  /-- Number of detected nodes `N_t` at stage `t`. -/
  Nt : Fin Tp → ℕ
  /-- Subcarrier/codeword index `v_{t, n_t} ∈ Fin S` associated with each node. -/
  nodeCodeword : ∀ t : Fin Tp, Fin (Nt t) → Fin S
  /-- Estimated `M`-antenna channel vector `x̂^t_{v_{t, n_t}} ∈ ℂ^M` at each node. -/
  nodeChannel : ∀ t : Fin Tp, Fin (Nt t) → EuclideanSpace ℂ (Fin M)
  /-- Candidate tree-spliced paths `p ∈ \mathcal{P}`. -/
  paths : Finset (∀ t : Fin Tp, Fin (Nt t))

/-- Phase-compensated channel vector `x̂^i_{v_{i, p_i}} / q^{i+1}_{v_{i, p_i}}(τ, ε)` at stage
`i : Fin Tp` (`main.tex:433`). -/
noncomputable def flatCompensatedChannel (pSys : OfdmSystemParams) {M Tp : ℕ}
    (g : FlatCollisionGraph pSys.S M Tp) (p : ∀ t : Fin Tp, Fin (g.Nt t))
    (τ : ℕ) (ε : ℝ) (i : Fin Tp) : EuclideanSpace ℂ (Fin M) :=
  (flatGridPhase pSys ((i : ℕ) + 1) (g.nodeCodeword i (p i)) τ ε)⁻¹ • g.nodeChannel i (p i)

theorem flatCompensatedChannel_def (pSys : OfdmSystemParams) {M Tp : ℕ}
    (g : FlatCollisionGraph pSys.S M Tp) (p : ∀ t : Fin Tp, Fin (g.Nt t))
    (τ : ℕ) (ε : ℝ) (i : Fin Tp) :
    flatCompensatedChannel pSys g p τ ε i =
      (flatGridPhase pSys ((i : ℕ) + 1) (g.nodeCodeword i (p i)) τ ε)⁻¹ •
        g.nodeChannel i (p i) := by rfl

@[simp]
theorem flatCompensatedChannel_zero (pSys : OfdmSystemParams) {M Tp : ℕ}
    (g : FlatCollisionGraph pSys.S M Tp) (p : ∀ t : Fin Tp, Fin (g.Nt t)) (i : Fin Tp) :
    flatCompensatedChannel pSys g p 0 0 i = g.nodeChannel i (p i) := by
  simp [flatCompensatedChannel_def]

/-- Pairwise flat-fading edge weight `w_{j, n_j}^{i, n_i}(τ, ε)` (`equ-44`, `main.tex:433`). -/
noncomputable def flatEdgeWeight (pSys : OfdmSystemParams) {M Tp : ℕ}
    (g : FlatCollisionGraph pSys.S M Tp) (p : ∀ t : Fin Tp, Fin (g.Nt t))
    (τ : ℕ) (ε : ℝ) (i j : Fin Tp) : ℝ :=
  ‖flatCompensatedChannel pSys g p τ ε i - flatCompensatedChannel pSys g p τ ε j‖ ^ 2

theorem flatEdgeWeight_def (pSys : OfdmSystemParams) {M Tp : ℕ}
    (g : FlatCollisionGraph pSys.S M Tp) (p : ∀ t : Fin Tp, Fin (g.Nt t))
    (τ : ℕ) (ε : ℝ) (i j : Fin Tp) :
    flatEdgeWeight pSys g p τ ε i j =
      ‖flatCompensatedChannel pSys g p τ ε i - flatCompensatedChannel pSys g p τ ε j‖ ^ 2 := by rfl

/-- Coordinate `ℓ₂` squared-norm formula for `flatEdgeWeight`. -/
theorem flatEdgeWeight_eq_sum (pSys : OfdmSystemParams) {M Tp : ℕ}
    (g : FlatCollisionGraph pSys.S M Tp) (p : ∀ t : Fin Tp, Fin (g.Nt t))
    (τ : ℕ) (ε : ℝ) (i j : Fin Tp) :
    flatEdgeWeight pSys g p τ ε i j =
      ∑ m : Fin M, ‖flatCompensatedChannel pSys g p τ ε i m -
        flatCompensatedChannel pSys g p τ ε j m‖ ^ 2 := by
  rw [flatEdgeWeight_def, EuclideanSpace.norm_sq_eq]; rfl

/-- Nonnegativity of `flatEdgeWeight`. -/
theorem flatEdgeWeight_nonneg (pSys : OfdmSystemParams) {M Tp : ℕ}
    (g : FlatCollisionGraph pSys.S M Tp) (p : ∀ t : Fin Tp, Fin (g.Nt t))
    (τ : ℕ) (ε : ℝ) (i j : Fin Tp) : 0 ≤ flatEdgeWeight pSys g p τ ε i j := sq_nonneg _

/-- An edge weight vanishes iff the compensated channels at slots `i` and `j` agree. -/
theorem flatEdgeWeight_eq_zero_iff (pSys : OfdmSystemParams) {M Tp : ℕ}
    (g : FlatCollisionGraph pSys.S M Tp) (p : ∀ t : Fin Tp, Fin (g.Nt t))
    (τ : ℕ) (ε : ℝ) (i j : Fin Tp) :
    flatEdgeWeight pSys g p τ ε i j = 0 ↔
      flatCompensatedChannel pSys g p τ ε i = flatCompensatedChannel pSys g p τ ε j := by
  rw [flatEdgeWeight_def, sq_eq_zero_iff, norm_eq_zero, sub_eq_zero]

/-- Total flat-fading path weight `Ω(p, τ, ε) = ∑_{i < j} w_{j, n_j}^{i, n_i}(τ, ε)`
(`main.tex:434`). -/
noncomputable def flatPathWeight (pSys : OfdmSystemParams) {M Tp : ℕ}
    (g : FlatCollisionGraph pSys.S M Tp) (p : ∀ t : Fin Tp, Fin (g.Nt t))
    (τ : ℕ) (ε : ℝ) : ℝ :=
  ∑ ij ∈ (Finset.univ : Finset (Fin Tp × Fin Tp)).filter (fun ij ↦ ij.1 < ij.2),
    flatEdgeWeight pSys g p τ ε ij.1 ij.2

theorem flatPathWeight_def (pSys : OfdmSystemParams) {M Tp : ℕ}
    (g : FlatCollisionGraph pSys.S M Tp) (p : ∀ t : Fin Tp, Fin (g.Nt t))
    (τ : ℕ) (ε : ℝ) :
    flatPathWeight pSys g p τ ε =
      ∑ ij ∈ (Finset.univ : Finset (Fin Tp × Fin Tp)).filter (fun ij ↦ ij.1 < ij.2),
        flatEdgeWeight pSys g p τ ε ij.1 ij.2 := by rfl

/-- Nonnegativity of `flatPathWeight`. -/
theorem flatPathWeight_nonneg (pSys : OfdmSystemParams) {M Tp : ℕ}
    (g : FlatCollisionGraph pSys.S M Tp) (p : ∀ t : Fin Tp, Fin (g.Nt t))
    (τ : ℕ) (ε : ℝ) : 0 ≤ flatPathWeight pSys g p τ ε :=
  Finset.sum_nonneg fun _ _ ↦ flatEdgeWeight_nonneg pSys g p τ ε _ _

/-- Total flat-fading path weight vanishes iff compensated node channels agree across all stages. -/
theorem flatPathWeight_eq_zero_iff (pSys : OfdmSystemParams) {M Tp : ℕ}
    (g : FlatCollisionGraph pSys.S M Tp) (p : ∀ t : Fin Tp, Fin (g.Nt t))
    (τ : ℕ) (ε : ℝ) :
    flatPathWeight pSys g p τ ε = 0 ↔
      ∀ i j : Fin Tp,
        flatCompensatedChannel pSys g p τ ε i = flatCompensatedChannel pSys g p τ ε j := by
  rw [flatPathWeight_def, Finset.sum_eq_zero_iff_of_nonneg
    (fun ij _ ↦ flatEdgeWeight_nonneg pSys g p τ ε ij.1 ij.2)]
  constructor
  · intro h i j
    rcases lt_trichotomy i j with hij | rfl | hji
    · exact (flatEdgeWeight_eq_zero_iff pSys g p τ ε i j).mp (h (i, j) (by simp [hij]))
    · rfl
    · exact ((flatEdgeWeight_eq_zero_iff pSys g p τ ε j i).mp (h (j, i) (by simp [hji]))).symm
  · intro h ij _; exact (flatEdgeWeight_eq_zero_iff pSys g p τ ε ij.1 ij.2).mpr (h ij.1 ij.2)

/-- 3D minimum-weight path search (`equ-43`, `main.tex:429`) returning `(p̂, τ̂, ε̂) ∈ P × d × q`
minimizing `flatPathWeight pSys g p τ ε`. -/
noncomputable def flatFindMinWeightPath (pSys : OfdmSystemParams) {M Tp : ℕ}
    (g : FlatCollisionGraph pSys.S M Tp) (P : Finset (∀ t : Fin Tp, Fin (g.Nt t)))
    (hP : P.Nonempty) (d : Finset ℕ) (hd : d.Nonempty) (q : Finset ℝ) (hq : q.Nonempty) :
    (∀ t : Fin Tp, Fin (g.Nt t)) × ℕ × ℝ :=
  Classical.choose (Finset.exists_min_image (P ×ˢ (d ×ˢ q))
    (fun x ↦ flatPathWeight pSys g x.1 x.2.1 x.2.2) (hP.product (hd.product hq)))

/-- Specification of `flatFindMinWeightPath`: `(p̂, τ̂, ε̂) ∈ P × d × q` attains the 3D global
minimum path weight. -/
theorem flatFindMinWeightPath_spec (pSys : OfdmSystemParams) {M Tp : ℕ}
    (g : FlatCollisionGraph pSys.S M Tp) (P : Finset (∀ t : Fin Tp, Fin (g.Nt t)))
    (hP : P.Nonempty) (d : Finset ℕ) (hd : d.Nonempty) (q : Finset ℝ) (hq : q.Nonempty) :
    let res := flatFindMinWeightPath pSys g P hP d hd q hq
    res.1 ∈ P ∧ res.2.1 ∈ d ∧ res.2.2 ∈ q ∧
      ∀ p ∈ P, ∀ τ ∈ d, ∀ ε ∈ q,
        flatPathWeight pSys g res.1 res.2.1 res.2.2 ≤ flatPathWeight pSys g p τ ε := by
  have hspec := Classical.choose_spec (Finset.exists_min_image (P ×ˢ (d ×ˢ q))
    (fun x ↦ flatPathWeight pSys g x.1 x.2.1 x.2.2) (hP.product (hd.product hq)))
  change flatFindMinWeightPath pSys g P hP d hd q hq ∈ P ×ˢ (d ×ˢ q) ∧ _ at hspec
  have h1 := Finset.mem_product.mp hspec.1
  have h2 := Finset.mem_product.mp h1.2
  exact ⟨h1.1, h2.1, h2.2, fun p hp τ hτ ε hε ↦
    hspec.2 (p, τ, ε) (Finset.mem_product.mpr ⟨hp, Finset.mem_product.mpr ⟨hτ, hε⟩⟩)⟩

/-- Flat-fading path validity criterion (`equ-34` adapted to `EuclideanSpace ℂ (Fin M)`). -/
def flatValidPath (pSys : OfdmSystemParams) {M Tp : ℕ}
    (g : FlatCollisionGraph pSys.S M Tp) (p : ∀ t : Fin Tp, Fin (g.Nt t))
    (τ : ℕ) (ε : ℝ) : Prop :=
  ∀ i j : Fin Tp, i ≠ j →
    ‖flatCompensatedChannel pSys g p τ ε i - flatCompensatedChannel pSys g p τ ε j‖ ^ 2 <
      max (‖flatCompensatedChannel pSys g p τ ε i‖ ^ 2)
        (‖flatCompensatedChannel pSys g p τ ε j‖ ^ 2)

theorem flatValidPath_def (pSys : OfdmSystemParams) {M Tp : ℕ}
    (g : FlatCollisionGraph pSys.S M Tp) (p : ∀ t : Fin Tp, Fin (g.Nt t))
    (τ : ℕ) (ε : ℝ) :
    flatValidPath pSys g p τ ε ↔ ∀ i j : Fin Tp, i ≠ j →
      ‖flatCompensatedChannel pSys g p τ ε i - flatCompensatedChannel pSys g p τ ε j‖ ^ 2 <
        max (‖flatCompensatedChannel pSys g p τ ε i‖ ^ 2)
          (‖flatCompensatedChannel pSys g p τ ε j‖ ^ 2) := by exact Iff.rfl

/-- Reference slot `j₀` on `p` minimizing compensated channel energy `‖x̄_j‖₂²`. -/
noncomputable def flatMinEnergySlot (pSys : OfdmSystemParams) {M Tp : ℕ}
    (g : FlatCollisionGraph pSys.S M Tp) (hTp : 0 < Tp)
    (p : ∀ t : Fin Tp, Fin (g.Nt t)) (τ : ℕ) (ε : ℝ) : Fin Tp :=
  Classical.choose (Finset.univ.exists_min_image
    (fun j : Fin Tp ↦ ‖flatCompensatedChannel pSys g p τ ε j‖ ^ 2)
    ⟨⟨0, hTp⟩, Finset.mem_univ _⟩)

/-- Minimality of the reference slot `flatMinEnergySlot`. -/
theorem flatMinEnergySlot_le (pSys : OfdmSystemParams) {M Tp : ℕ}
    (g : FlatCollisionGraph pSys.S M Tp) (hTp : 0 < Tp)
    (p : ∀ t : Fin Tp, Fin (g.Nt t)) (τ : ℕ) (ε : ℝ) (j : Fin Tp) :
    ‖flatCompensatedChannel pSys g p τ ε (flatMinEnergySlot pSys g hTp p τ ε)‖ ^ 2 ≤
      ‖flatCompensatedChannel pSys g p τ ε j‖ ^ 2 :=
  (Classical.choose_spec (Finset.univ.exists_min_image
    (fun k : Fin Tp ↦ ‖flatCompensatedChannel pSys g p τ ε k‖ ^ 2)
    ⟨⟨0, hTp⟩, Finset.mem_univ _⟩)).2 j (Finset.mem_univ j)

/-- Non-collided slot set `\mathcal{V}_p` (`equ-37`, `main.tex:359`) for flat fading. -/
noncomputable def flatNonCollidedSlots (pSys : OfdmSystemParams) {M Tp : ℕ}
    (g : FlatCollisionGraph pSys.S M Tp) (hTp : 0 < Tp)
    (p : ∀ t : Fin Tp, Fin (g.Nt t)) (τ : ℕ) (ε γc : ℝ) : Finset (Fin Tp) :=
  @Finset.filter (Fin Tp)
    (fun i : Fin Tp ↦
      ‖flatCompensatedChannel pSys g p τ ε i -
        flatCompensatedChannel pSys g p τ ε (flatMinEnergySlot pSys g hTp p τ ε)‖ ^ 2 ≤ γc)
    (Classical.decPred _) Finset.univ

theorem flatNonCollidedSlots_def (pSys : OfdmSystemParams) {M Tp : ℕ}
    (g : FlatCollisionGraph pSys.S M Tp) (hTp : 0 < Tp)
    (p : ∀ t : Fin Tp, Fin (g.Nt t)) (τ : ℕ) (ε γc : ℝ) :
    flatNonCollidedSlots pSys g hTp p τ ε γc =
      @Finset.filter (Fin Tp)
        (fun i : Fin Tp ↦
          ‖flatCompensatedChannel pSys g p τ ε i -
            flatCompensatedChannel pSys g p τ ε (flatMinEnergySlot pSys g hTp p τ ε)‖ ^ 2 ≤ γc)
        (Classical.decPred _) Finset.univ := by rfl

@[simp]
theorem mem_flatNonCollidedSlots_iff (pSys : OfdmSystemParams) {M Tp : ℕ}
    (g : FlatCollisionGraph pSys.S M Tp) (hTp : 0 < Tp)
    (p : ∀ t : Fin Tp, Fin (g.Nt t)) (τ : ℕ) (ε γc : ℝ) (i : Fin Tp) :
    i ∈ flatNonCollidedSlots pSys g hTp p τ ε γc ↔
      ‖flatCompensatedChannel pSys g p τ ε i -
        flatCompensatedChannel pSys g p τ ε (flatMinEnergySlot pSys g hTp p τ ε)‖ ^ 2 ≤ γc := by
  rw [flatNonCollidedSlots_def, Finset.mem_filter]; simp

/-- The minimum-energy slot belongs to `flatNonCollidedSlots` whenever `0 ≤ γc`. -/
theorem flatMinEnergySlot_mem_nonCollidedSlots (pSys : OfdmSystemParams) {M Tp : ℕ}
    (g : FlatCollisionGraph pSys.S M Tp) (hTp : 0 < Tp)
    (p : ∀ t : Fin Tp, Fin (g.Nt t)) (τ : ℕ) (ε : ℝ) {γc : ℝ} (hγc : 0 ≤ γc) :
    flatMinEnergySlot pSys g hTp p τ ε ∈ flatNonCollidedSlots pSys g hTp p τ ε γc := by
  rw [mem_flatNonCollidedSlots_iff, sub_self, norm_zero, sq]; simpa using hγc

/-- At least one non-collided slot exists whenever `0 ≤ γc`. -/
theorem card_flatNonCollidedSlots_pos (pSys : OfdmSystemParams) {M Tp : ℕ}
    (g : FlatCollisionGraph pSys.S M Tp) (hTp : 0 < Tp)
    (p : ∀ t : Fin Tp, Fin (g.Nt t)) (τ : ℕ) (ε : ℝ) {γc : ℝ} (hγc : 0 ≤ γc) :
    0 < (flatNonCollidedSlots pSys g hTp p τ ε γc).card :=
  Finset.card_pos.mpr ⟨_, flatMinEnergySlot_mem_nonCollidedSlots pSys g hTp p τ ε hγc⟩

/-- Non-collided flat-fading channel averaging (`equ-39`, `main.tex:367`). -/
noncomputable def flatAvgChannel (pSys : OfdmSystemParams) {M Tp : ℕ}
    (g : FlatCollisionGraph pSys.S M Tp) (hTp : 0 < Tp)
    (p : ∀ t : Fin Tp, Fin (g.Nt t)) (τ : ℕ) (ε γc : ℝ) : EuclideanSpace ℂ (Fin M) :=
  let Vp := flatNonCollidedSlots pSys g hTp p τ ε γc
  (1 / (Vp.card : ℂ)) • ∑ i ∈ Vp, flatCompensatedChannel pSys g p τ ε i

theorem flatAvgChannel_def (pSys : OfdmSystemParams) {M Tp : ℕ}
    (g : FlatCollisionGraph pSys.S M Tp) (hTp : 0 < Tp)
    (p : ∀ t : Fin Tp, Fin (g.Nt t)) (τ : ℕ) (ε γc : ℝ) :
    flatAvgChannel pSys g hTp p τ ε γc =
      let Vp := flatNonCollidedSlots pSys g hTp p τ ε γc
      (1 / (Vp.card : ℂ)) • ∑ i ∈ Vp, flatCompensatedChannel pSys g p τ ε i := by rfl

/-- Averaging identical compensated channel vectors over `Vp` recovers `h` whenever `0 ≤ γc`. -/
theorem flatAvgChannel_eq_of_const (pSys : OfdmSystemParams) {M Tp : ℕ}
    (g : FlatCollisionGraph pSys.S M Tp) (hTp : 0 < Tp)
    (p : ∀ t : Fin Tp, Fin (g.Nt t)) (τ : ℕ) (ε : ℝ) {γc : ℝ} (hγc : 0 ≤ γc)
    (h : EuclideanSpace ℂ (Fin M))
    (hconst : ∀ i ∈ flatNonCollidedSlots pSys g hTp p τ ε γc,
      flatCompensatedChannel pSys g p τ ε i = h) :
    flatAvgChannel pSys g hTp p τ ε γc = h := by
  rw [flatAvgChannel_def]; dsimp only
  have hcard : ((flatNonCollidedSlots pSys g hTp p τ ε γc).card : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (card_flatNonCollidedSlots_pos pSys g hTp p τ ε hγc).ne'
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℂ _ h,
    smul_smul, one_div, inv_mul_cancel₀ hcard, one_smul]

/-- Channel update table for `flatSicUpdate` subtracting
`q^{t+1}_{v_{t, n_t}}(τ̂, ε̂) • ĥ` on collided slots (`alg-2` line 14, `main.tex:401`). -/
noncomputable def flatSicUpdateChannel (pSys : OfdmSystemParams) {M Tp : ℕ}
    (g : FlatCollisionGraph pSys.S M Tp) (hTp : 0 < Tp)
    (p : ∀ t : Fin Tp, Fin (g.Nt t)) (τ : ℕ) (ε γc : ℝ)
    (hHat : EuclideanSpace ℂ (Fin M)) (t : Fin Tp) (v : Fin (g.Nt t)) :
    EuclideanSpace ℂ (Fin M) :=
  @ite _ (t ∉ flatNonCollidedSlots pSys g hTp p τ ε γc ∧ v = p t) (Classical.propDecidable _)
    (g.nodeChannel t v - flatGridPhase pSys ((t : ℕ) + 1) (g.nodeCodeword t v) τ ε • hHat)
    (g.nodeChannel t v)

/-- Flat-fading successive interference cancellation (`alg-2` line 14, `\label{line-14-2}` at
`main.tex:401`): subtracts `q^{t+1}_{v_{t, p_t}}(τ̂, ε̂) • ĥ` from every collided node. -/
@[expose] noncomputable def flatSicUpdate (pSys : OfdmSystemParams) {M Tp : ℕ}
    (g : FlatCollisionGraph pSys.S M Tp) (hTp : 0 < Tp)
    (p : ∀ t : Fin Tp, Fin (g.Nt t)) (τ : ℕ) (ε γc : ℝ)
    (hHat : EuclideanSpace ℂ (Fin M)) : FlatCollisionGraph pSys.S M Tp where
  Nt := g.Nt
  nodeCodeword := g.nodeCodeword
  nodeChannel := flatSicUpdateChannel pSys g hTp p τ ε γc hHat
  paths := g.paths

@[simp]
theorem flatSicUpdate_nt (pSys : OfdmSystemParams) {M Tp : ℕ}
    (g : FlatCollisionGraph pSys.S M Tp) (hTp : 0 < Tp)
    (p : ∀ t : Fin Tp, Fin (g.Nt t)) (τ : ℕ) (ε γc : ℝ) (hHat : EuclideanSpace ℂ (Fin M)) :
    (flatSicUpdate pSys g hTp p τ ε γc hHat).Nt = g.Nt := by rfl

@[simp]
theorem flatSicUpdate_nodeCodeword (pSys : OfdmSystemParams) {M Tp : ℕ}
    (g : FlatCollisionGraph pSys.S M Tp) (hTp : 0 < Tp)
    (p : ∀ t : Fin Tp, Fin (g.Nt t)) (τ : ℕ) (ε γc : ℝ) (hHat : EuclideanSpace ℂ (Fin M)) :
    (flatSicUpdate pSys g hTp p τ ε γc hHat).nodeCodeword = g.nodeCodeword := by rfl

@[simp]
theorem flatSicUpdate_paths (pSys : OfdmSystemParams) {M Tp : ℕ}
    (g : FlatCollisionGraph pSys.S M Tp) (hTp : 0 < Tp)
    (p : ∀ t : Fin Tp, Fin (g.Nt t)) (τ : ℕ) (ε γc : ℝ) (hHat : EuclideanSpace ℂ (Fin M)) :
    (flatSicUpdate pSys g hTp p τ ε γc hHat).paths = g.paths := by rfl

@[simp]
theorem flatSicUpdate_nodeChannel_apply (pSys : OfdmSystemParams) {M Tp : ℕ}
    (g : FlatCollisionGraph pSys.S M Tp) (hTp : 0 < Tp)
    (p : ∀ t : Fin Tp, Fin (g.Nt t)) (τ : ℕ) (ε γc : ℝ)
    (hHat : EuclideanSpace ℂ (Fin M)) (t : Fin Tp) (v : Fin (g.Nt t)) :
    (flatSicUpdate pSys g hTp p τ ε γc hHat).nodeChannel t v =
      @ite _ (t ∉ flatNonCollidedSlots pSys g hTp p τ ε γc ∧ v = p t) (Classical.propDecidable _)
        (g.nodeChannel t v - flatGridPhase pSys ((t : ℕ) + 1) (g.nodeCodeword t v) τ ε • hHat)
        (g.nodeChannel t v) := by rfl

/-- Record of one recovered flat-fading path, channel vector, TO, and CFO. -/
@[ext]
structure FlatRecoveredPath (M Tp : ℕ) (Nt : Fin Tp → ℕ) where
  /-- Recovered multi-stage path `p̂_k`. -/
  path : ∀ t : Fin Tp, Fin (Nt t)
  /-- Reconstructed flat-fading channel vector `ĥ_k ∈ ℂ^M`. -/
  channel : EuclideanSpace ℂ (Fin M)
  /-- Estimated integer timing offset `τ̂_k`. -/
  toOffset : ℕ
  /-- Estimated CFO `ε̂_k`. -/
  cfoOffset : ℝ

/-- Single flat-fading iteration of `alg-2` (`main.tex:395–401`): extracts 3D minimum-weight
`(p̂, τ̂, ε̂)`, removes `p̂` from `paths`, and if valid recovers `ĥ_k` and applies SIC. -/
noncomputable def gbCr2FlatStep (pSys : OfdmSystemParams) {M Tp : ℕ}
    (g : FlatCollisionGraph pSys.S M Tp) (hTp : 0 < Tp)
    (d : Finset ℕ) (hd : d.Nonempty) (q : Finset ℝ) (hq : q.Nonempty) (γc : ℝ) :
    Option (FlatRecoveredPath M Tp g.Nt) × FlatCollisionGraph pSys.S M Tp :=
  if hP : g.paths.Nonempty then
    let res := flatFindMinWeightPath pSys g g.paths hP d hd q hq
    @ite _ (flatValidPath pSys g res.1 res.2.1 res.2.2) (Classical.propDecidable _)
      (let hHat := flatAvgChannel pSys g hTp res.1 res.2.1 res.2.2 γc
       (some ⟨res.1, hHat, res.2.1, res.2.2⟩,
         ⟨g.Nt, g.nodeCodeword,
           (flatSicUpdate pSys g hTp res.1 res.2.1 res.2.2 γc hHat).nodeChannel,
           g.paths.erase res.1⟩))
      (none, ⟨g.Nt, g.nodeCodeword, g.nodeChannel, g.paths.erase res.1⟩)
  else (none, g)

/-- Node counts `Nt` are preserved by `gbCr2FlatStep`. -/
theorem gbCr2FlatStep_nt (pSys : OfdmSystemParams) {M Tp : ℕ}
    (g : FlatCollisionGraph pSys.S M Tp) (hTp : 0 < Tp)
    (d : Finset ℕ) (hd : d.Nonempty) (q : Finset ℝ) (hq : q.Nonempty) (γc : ℝ) :
    (gbCr2FlatStep pSys g hTp d hd q hq γc).2.Nt = g.Nt := by
  classical
  dsimp only [gbCr2FlatStep]
  split_ifs <;> rfl

/-- Strict termination measure decrease for `gbCr2FlatStep` whenever `g.paths.Nonempty`. -/
theorem gbCr2FlatStep_paths_card_lt (pSys : OfdmSystemParams) {M Tp : ℕ}
    (g : FlatCollisionGraph pSys.S M Tp) (hTp : 0 < Tp)
    (d : Finset ℕ) (hd : d.Nonempty) (q : Finset ℝ) (hq : q.Nonempty) (γc : ℝ)
    (hP : g.paths.Nonempty) :
    (gbCr2FlatStep pSys g hTp d hd q hq γc).2.paths.card < g.paths.card := by
  dsimp only [gbCr2FlatStep]; rw [dite_eq_left hP]
  set res := flatFindMinWeightPath pSys g g.paths hP d hd q hq
  have hp_mem : res.1 ∈ g.paths := (flatFindMinWeightPath_spec pSys g g.paths hP d hd q hq).1
  by_cases hv : flatValidPath pSys g res.1 res.2.1 res.2.2
  · rw [ite_eq_left hv]; exact Finset.card_erase_lt_of_mem hp_mem
  · rw [ite_eq_right hv]; exact Finset.card_erase_lt_of_mem hp_mem

/-- Explicit characterization of a valid `gbCr2FlatStep` iteration. -/
theorem gbCr2FlatStep_eq_some_of_valid (pSys : OfdmSystemParams) {M Tp : ℕ}
    (g : FlatCollisionGraph pSys.S M Tp) (hTp : 0 < Tp)
    (d : Finset ℕ) (hd : d.Nonempty) (q : Finset ℝ) (hq : q.Nonempty) (γc : ℝ)
    (hP : g.paths.Nonempty) {p₀ : ∀ t : Fin Tp, Fin (g.Nt t)} {τ₀ : ℕ} {ε₀ : ℝ}
    (hm : flatFindMinWeightPath pSys g g.paths hP d hd q hq = (p₀, τ₀, ε₀))
    (hv : flatValidPath pSys g p₀ τ₀ ε₀)
    {hHat : EuclideanSpace ℂ (Fin M)}
    (hH : flatAvgChannel pSys g hTp p₀ τ₀ ε₀ γc = hHat)
    {nextChan : ∀ t : Fin Tp, Fin (g.Nt t) → EuclideanSpace ℂ (Fin M)}
    (hChan : (flatSicUpdate pSys g hTp p₀ τ₀ ε₀ γc hHat).nodeChannel = nextChan)
    {nextPaths : Finset (∀ t : Fin Tp, Fin (g.Nt t))}
    (hPaths : ∀ p, p ∈ nextPaths ↔ p ∈ g.paths ∧ p ≠ p₀) :
    gbCr2FlatStep pSys g hTp d hd q hq γc =
      (some ⟨p₀, hHat, τ₀, ε₀⟩, ⟨g.Nt, g.nodeCodeword, nextChan, nextPaths⟩) := by
  dsimp only [gbCr2FlatStep]; rw [dite_eq_left hP, hm]; dsimp only
  rw [ite_eq_left hv, hH, hChan]
  have hpaths : g.paths.erase p₀ = nextPaths := by
    ext p; rw [Finset.mem_erase, hPaths p, and_comm]
  rw [hpaths]

/-- Explicit characterization of an invalid `gbCr2FlatStep` iteration. -/
theorem gbCr2FlatStep_eq_none_of_invalid (pSys : OfdmSystemParams) {M Tp : ℕ}
    (g : FlatCollisionGraph pSys.S M Tp) (hTp : 0 < Tp)
    (d : Finset ℕ) (hd : d.Nonempty) (q : Finset ℝ) (hq : q.Nonempty) (γc : ℝ)
    (hP : g.paths.Nonempty) {p₀ : ∀ t : Fin Tp, Fin (g.Nt t)} {τ₀ : ℕ} {ε₀ : ℝ}
    (hm : flatFindMinWeightPath pSys g g.paths hP d hd q hq = (p₀, τ₀, ε₀))
    (hinv : ¬ flatValidPath pSys g p₀ τ₀ ε₀)
    {nextPaths : Finset (∀ t : Fin Tp, Fin (g.Nt t))}
    (hPaths : ∀ p, p ∈ nextPaths ↔ p ∈ g.paths ∧ p ≠ p₀) :
    gbCr2FlatStep pSys g hTp d hd q hq γc =
      (none, ⟨g.Nt, g.nodeCodeword, g.nodeChannel, nextPaths⟩) := by
  dsimp only [gbCr2FlatStep]; rw [dite_eq_left hP, hm]; dsimp only; rw [ite_eq_right hinv]
  have hpaths : g.paths.erase p₀ = nextPaths := by
    ext p; rw [Finset.mem_erase, hPaths p, and_comm]
  rw [hpaths]

/-- Well-founded repeat-until execution of the flat-fading GB-CR² loop
(`alg-2`, `main.tex:390–402`). -/
noncomputable def gbCr2FlatRun (pSys : OfdmSystemParams) {M Tp : ℕ}
    (g : FlatCollisionGraph pSys.S M Tp) (hTp : 0 < Tp)
    (d : Finset ℕ) (hd : d.Nonempty) (q : Finset ℝ) (hq : q.Nonempty) (γc : ℝ) :
    List (FlatRecoveredPath M Tp g.Nt) :=
  if _hP : g.paths.Nonempty then
    match (gbCr2FlatStep pSys g hTp d hd q hq γc).1 with
    | some r => r :: (gbCr2FlatStep_nt pSys g hTp d hd q hq γc ▸
        gbCr2FlatRun pSys (gbCr2FlatStep pSys g hTp d hd q hq γc).2 hTp d hd q hq γc)
    | none => gbCr2FlatStep_nt pSys g hTp d hd q hq γc ▸
        gbCr2FlatRun pSys (gbCr2FlatStep pSys g hTp d hd q hq γc).2 hTp d hd q hq γc
  else []
termination_by g.paths.card
decreasing_by
  all_goals exact gbCr2FlatStep_paths_card_lt pSys g hTp d hd q hq γc (by assumption)

private lemma gbCr2FlatRun_unfold (pSys : OfdmSystemParams) {M Tp : ℕ}
    (g : FlatCollisionGraph pSys.S M Tp) (hTp : 0 < Tp)
    (d : Finset ℕ) (hd : d.Nonempty) (q : Finset ℝ) (hq : q.Nonempty) (γc : ℝ) :
    gbCr2FlatRun pSys g hTp d hd q hq γc =
      if _hP : g.paths.Nonempty then
        match (gbCr2FlatStep pSys g hTp d hd q hq γc).1 with
        | some r => r :: (gbCr2FlatStep_nt pSys g hTp d hd q hq γc ▸
            gbCr2FlatRun pSys (gbCr2FlatStep pSys g hTp d hd q hq γc).2 hTp d hd q hq γc)
        | none => gbCr2FlatStep_nt pSys g hTp d hd q hq γc ▸
            gbCr2FlatRun pSys (gbCr2FlatStep pSys g hTp d hd q hq γc).2 hTp d hd q hq γc
      else [] := by conv_lhs => unfold gbCr2FlatRun

private lemma list_length_eqRec_flat {α : Type*} {a b : α} (h : a = b) (f : α → Type*)
    (l : List (f a)) : (h ▸ l).length = l.length := by subst h; rfl

/-- Recovered flat-fading user count `\hat{K}_a` is bounded above by `g.paths.card`. -/
theorem gbCr2FlatRun_length_le (pSys : OfdmSystemParams) {M Tp : ℕ}
    (g : FlatCollisionGraph pSys.S M Tp) (hTp : 0 < Tp)
    (d : Finset ℕ) (hd : d.Nonempty) (q : Finset ℝ) (hq : q.Nonempty) (γc : ℝ) :
    (gbCr2FlatRun pSys g hTp d hd q hq γc).length ≤ g.paths.card := by
  rw [gbCr2FlatRun_unfold]
  split_ifs with hP
  · have hlt := gbCr2FlatStep_paths_card_lt pSys g hTp d hd q hq γc hP
    have ih := gbCr2FlatRun_length_le pSys
      (gbCr2FlatStep pSys g hTp d hd q hq γc).2 hTp d hd q hq γc
    cases hopt : (gbCr2FlatStep pSys g hTp d hd q hq γc).1 with
    | none =>
      dsimp only; rw [list_length_eqRec_flat (gbCr2FlatStep_nt pSys g hTp d hd q hq γc)]
      exact Nat.le_trans ih hlt.le
    | some r =>
      dsimp only
      rw [List.length_cons, list_length_eqRec_flat (gbCr2FlatStep_nt pSys g hTp d hd q hq γc)]
      exact Nat.succ_le_of_lt (Nat.lt_of_le_of_lt ih hlt)
  · simp
termination_by g.paths.card
decreasing_by exact gbCr2FlatStep_paths_card_lt pSys g hTp d hd q hq γc hP

/-- Channel re-estimation and SIC update with refined offsets (`alg-2` ll. 403–405):
given refined `(τRef, εRef)` from `equ-49`, recomputes `ĥ_k` via `equ-39` and updates collided
slots via line 14 (`line-14-2`). -/
noncomputable def flatReCeUpdate (pSys : OfdmSystemParams) {M Tp : ℕ}
    (g : FlatCollisionGraph pSys.S M Tp) (hTp : 0 < Tp)
    (p : ∀ t : Fin Tp, Fin (g.Nt t)) (τRef : ℕ) (εRef γc : ℝ) :
    FlatRecoveredPath M Tp g.Nt × FlatCollisionGraph pSys.S M Tp :=
  let hRef := flatAvgChannel pSys g hTp p τRef εRef γc
  (⟨p, hRef, τRef, εRef⟩, flatSicUpdate pSys g hTp p τRef εRef γc hRef)

theorem flatReCeUpdate_def (pSys : OfdmSystemParams) {M Tp : ℕ}
    (g : FlatCollisionGraph pSys.S M Tp) (hTp : 0 < Tp)
    (p : ∀ t : Fin Tp, Fin (g.Nt t)) (τRef : ℕ) (εRef γc : ℝ) :
    flatReCeUpdate pSys g hTp p τRef εRef γc =
      let hRef := flatAvgChannel pSys g hTp p τRef εRef γc
      (⟨p, hRef, τRef, εRef⟩, flatSicUpdate pSys g hTp p τRef εRef γc hRef) := by rfl

/-- Exact recovery for a collision-free flat-fading path: when every stage of `p` carries
`q^{t+1}_{v_{t, p_t}}(τ, ε) • h` with `h ≠ 0` and `0 ≤ γc`, `p` has zero path weight, passes
`flatValidPath`, marks all slots non-collided, and `flatAvgChannel` recovers `h` identically. -/
theorem flatExactRecovery_of_collisionFree (pSys : OfdmSystemParams) {M Tp : ℕ}
    (g : FlatCollisionGraph pSys.S M Tp) (hTp : 0 < Tp)
    (p : ∀ t : Fin Tp, Fin (g.Nt t)) (τ : ℕ) (ε γc : ℝ) (hγc : 0 ≤ γc)
    (h : EuclideanSpace ℂ (Fin M)) (hh : h ≠ 0)
    (hchan : ∀ t : Fin Tp,
      g.nodeChannel t (p t) = flatGridPhase pSys ((t : ℕ) + 1) (g.nodeCodeword t (p t)) τ ε • h) :
    (∀ t : Fin Tp, flatCompensatedChannel pSys g p τ ε t = h) ∧
      flatPathWeight pSys g p τ ε = 0 ∧
      flatValidPath pSys g p τ ε ∧
      flatNonCollidedSlots pSys g hTp p τ ε γc = Finset.univ ∧
      flatAvgChannel pSys g hTp p τ ε γc = h := by
  have hcomp : ∀ t : Fin Tp, flatCompensatedChannel pSys g p τ ε t = h := fun t ↦ by
    rw [flatCompensatedChannel_def, hchan t, smul_smul,
      inv_mul_cancel₀ (flatGridPhase_ne_zero pSys ((t : ℕ) + 1) (g.nodeCodeword t (p t)) τ ε),
      one_smul]
  have hnorm_pos : 0 < ‖h‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hh)
  have hw0 : flatPathWeight pSys g p τ ε = 0 :=
    (flatPathWeight_eq_zero_iff pSys g p τ ε).mpr fun i j ↦ by rw [hcomp i, hcomp j]
  have hvalid : flatValidPath pSys g p τ ε := by
    rw [flatValidPath_def]; intro i j _; simpa [hcomp i, hcomp j] using hnorm_pos
  have hVp : flatNonCollidedSlots pSys g hTp p τ ε γc = Finset.univ := by
    ext i; simp [mem_flatNonCollidedSlots_iff, hcomp, hγc]
  exact ⟨hcomp, hw0, hvalid, hVp,
    flatAvgChannel_eq_of_const pSys g hTp p τ ε hγc h fun i _ ↦ hcomp i⟩

/-- Exact Re-CE recovery (`alg-2` ll. 403–405) on a collision-free path once `(τRef, εRef)`
matches the true offsets `(τ, ε)`. -/
theorem flatReCeUpdate_exact_of_collisionFree (pSys : OfdmSystemParams) {M Tp : ℕ}
    (g : FlatCollisionGraph pSys.S M Tp) (hTp : 0 < Tp)
    (p : ∀ t : Fin Tp, Fin (g.Nt t)) (τ : ℕ) (ε γc : ℝ) (hγc : 0 ≤ γc)
    (h : EuclideanSpace ℂ (Fin M)) (hh : h ≠ 0)
    (hchan : ∀ t : Fin Tp,
      g.nodeChannel t (p t) = flatGridPhase pSys ((t : ℕ) + 1) (g.nodeCodeword t (p t)) τ ε • h) :
    (flatReCeUpdate pSys g hTp p τ ε γc).1.channel = h :=
  (flatExactRecovery_of_collisionFree pSys g hTp p τ ε γc hγc h hh hchan).2.2.2.2

/-- Exact partial-collision resolution and SIC cancellation for flat fading (`alg-2` line 14,
`main.tex:401`): `flatNonCollidedSlots` identifies `Snc`, `flatAvgChannel` recovers `h`, and
`flatSicUpdate` cancels `q^{t+1}_{v_{t, p_t}}(τ, ε) • h` from collided slots leaving residual
`q^{t+1}_{v_{t, p_t}}(τ, ε) • I t`. -/
theorem flatSicRecovery_of_partiallyCollided (pSys : OfdmSystemParams) {M Tp : ℕ}
    (g : FlatCollisionGraph pSys.S M Tp) (hTp : 0 < Tp)
    (p : ∀ t : Fin Tp, Fin (g.Nt t)) (τ : ℕ) (ε γc : ℝ) (hγc : 0 ≤ γc)
    (Snc : Finset (Fin Tp)) (hSnc : Snc.Nonempty)
    (h : EuclideanSpace ℂ (Fin M)) (I : Fin Tp → EuclideanSpace ℂ (Fin M))
    (hnc : ∀ t ∈ Snc, flatCompensatedChannel pSys g p τ ε t = h)
    (hcol : ∀ t ∉ Snc, flatCompensatedChannel pSys g p τ ε t = h + I t)
    (he_lt : ∀ t ∉ Snc, ‖h‖ ^ 2 < ‖h + I t‖ ^ 2)
    (hI_gt : ∀ t ∉ Snc, γc < ‖I t‖ ^ 2) :
    flatNonCollidedSlots pSys g hTp p τ ε γc = Snc ∧
      flatAvgChannel pSys g hTp p τ ε γc = h ∧
      (∀ t ∉ Snc, (flatSicUpdate pSys g hTp p τ ε γc h).nodeChannel t (p t) =
        flatGridPhase pSys ((t : ℕ) + 1) (g.nodeCodeword t (p t)) τ ε • I t) ∧
      (∀ t ∈ Snc, (flatSicUpdate pSys g hTp p τ ε γc h).nodeChannel t (p t) =
        g.nodeChannel t (p t)) ∧
      (∀ t v, v ≠ p t →
        (flatSicUpdate pSys g hTp p τ ε γc h).nodeChannel t v = g.nodeChannel t v) := by
  have hj₀_mem : flatMinEnergySlot pSys g hTp p τ ε ∈ Snc := by
    by_contra hmem
    obtain ⟨t0, ht0⟩ := hSnc
    have hmin := flatMinEnergySlot_le pSys g hTp p τ ε t0
    rw [hcol _ hmem, hnc _ ht0] at hmin
    exact (he_lt _ hmem).not_ge hmin
  have hj₀ := hnc _ hj₀_mem
  have hVp : flatNonCollidedSlots pSys g hTp p τ ε γc = Snc := by
    ext t; rw [mem_flatNonCollidedSlots_iff, hj₀]
    by_cases ht : t ∈ Snc
    · simp [ht, hnc t ht, hγc]
    · simp only [ht, iff_false, not_le]; rw [hcol t ht, add_sub_cancel_left]; exact hI_gt t ht
  refine ⟨hVp, flatAvgChannel_eq_of_const pSys g hTp p τ ε hγc h fun t ht ↦ hnc t (hVp ▸ ht),
    ?_, ?_, ?_⟩
  · intro t ht
    rw [flatSicUpdate_nodeChannel_apply, ite_eq_left ⟨by rwa [hVp], rfl⟩]
    have hcomp := hcol t ht; rw [flatCompensatedChannel_def] at hcomp
    have hq := flatGridPhase_ne_zero pSys ((t : ℕ) + 1) (g.nodeCodeword t (p t)) τ ε
    have hmul := congrArg
      (flatGridPhase pSys ((t : ℕ) + 1) (g.nodeCodeword t (p t)) τ ε • ·) hcomp
    rw [smul_smul, mul_inv_cancel₀ hq, one_smul, smul_add] at hmul
    rw [hmul, add_sub_cancel_left]
  · intro t ht; rw [flatSicUpdate_nodeChannel_apply, ite_eq_right fun hnot ↦ hnot.1 (hVp ▸ ht)]
  · intro t v hne; rw [flatSicUpdate_nodeChannel_apply, ite_eq_right fun hnot ↦ hne hnot.2]

/-! ### Section 3: Coding-Part LMMSE, Metric `ρ_k`, `pic-6`, and `equ-49` -/

/-- Coding-part received signal `Y_c = ∑_k P_k f(s_k^c) h_k^T + Z_c ∈ ℂ^{L_c × M}`
(`equ-45`, `main.tex:438`). -/
noncomputable def codingReceivedSignal {Lc Ka M : ℕ} (P : Fin Ka → Fin Lc → ℂ)
    (encodedSym : Fin Ka → Fin Lc → ℂ) (h : Fin Ka → Fin M → ℂ)
    (Zc : Matrix (Fin Lc) (Fin M) ℂ) : Matrix (Fin Lc) (Fin M) ℂ :=
  (∑ k : Fin Ka, Matrix.diagonal (P k) *
    Matrix.of (fun l m ↦ encodedSym k l * h k m)) + Zc

theorem codingReceivedSignal_def {Lc Ka M : ℕ} (P : Fin Ka → Fin Lc → ℂ)
    (encodedSym : Fin Ka → Fin Lc → ℂ) (h : Fin Ka → Fin M → ℂ)
    (Zc : Matrix (Fin Lc) (Fin M) ℂ) :
    codingReceivedSignal P encodedSym h Zc = (∑ k : Fin Ka, Matrix.diagonal (P k) *
      Matrix.of (fun l m ↦ encodedSym k l * h k m)) + Zc := by rfl

@[simp, grind =]
theorem codingReceivedSignal_apply {Lc Ka M : ℕ} (P : Fin Ka → Fin Lc → ℂ)
    (encodedSym : Fin Ka → Fin Lc → ℂ) (h : Fin Ka → Fin M → ℂ)
    (Zc : Matrix (Fin Lc) (Fin M) ℂ) (l : Fin Lc) (m : Fin M) :
    codingReceivedSignal P encodedSym h Zc l m =
      (∑ k : Fin Ka, P k l * encodedSym k l * h k m) + Zc l m := by
  rw [codingReceivedSignal_def, Matrix.add_apply, Matrix.sum_apply]
  congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [Matrix.diagonal_mul, Matrix.of_apply]; ring

/-- Coding-part LMMSE symbol estimator `Ŝ = Ĥ^* (Ĥ^T Ĥ^* + σ_n^2 I_M)⁻¹ Y_c^T ∈ ℂ^{K̂_a × L_c}`
(`equ-46`, `main.tex:442`). -/
noncomputable def codingLmmseSymbols {KaHat M Lc : ℕ} (Hhat : Matrix (Fin KaHat) (Fin M) ℂ)
    (sigNSq : ℝ) (Yc : Matrix (Fin Lc) (Fin M) ℂ) : Matrix (Fin KaHat) (Fin Lc) ℂ :=
  (Hhat.map star) * (Hhatᵀ * (Hhat.map star) + (sigNSq : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ))⁻¹ *
    Ycᵀ

theorem codingLmmseSymbols_def {KaHat M Lc : ℕ} (Hhat : Matrix (Fin KaHat) (Fin M) ℂ)
    (sigNSq : ℝ) (Yc : Matrix (Fin Lc) (Fin M) ℂ) :
    codingLmmseSymbols Hhat sigNSq Yc = (Hhat.map star) *
      (Hhatᵀ * (Hhat.map star) +
        (sigNSq : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ))⁻¹ * Ycᵀ := by rfl

open scoped ComplexOrder in
/-- Woodbury / Searle push-through equivalence for `equ-46`: for `0 < σ_n^2`,
`Ĥ^* (Ĥ^T Ĥ^* + σ_n^2 I_M)⁻¹ Y_c^T = (Ĥ^* Ĥ^T + σ_n^2 I_{K̂_a})⁻¹ Ĥ^* Y_c^T`, reducing
inversion dimension from `M × M` to `K̂_a × K̂_a`. -/
theorem equ46_codingLmmse_eq_woodbury {KaHat M Lc : ℕ} (Hhat : Matrix (Fin KaHat) (Fin M) ℂ)
    {sigNSq : ℝ} (hsig : 0 < sigNSq) (Yc : Matrix (Fin Lc) (Fin M) ℂ) :
    codingLmmseSymbols Hhat sigNSq Yc =
      ((Hhat.map star) * Hhatᵀ + (sigNSq : ℂ) • (1 : Matrix (Fin KaHat) (Fin KaHat) ℂ))⁻¹ *
        (Hhat.map star) * Ycᵀ := by
  let U : Matrix (Fin KaHat) (Fin M) ℂ := Hhat.map star
  have hUh : Uᴴ = Hhatᵀ := by ext i j; simp [U]
  let M1 : Matrix (Fin KaHat) (Fin KaHat) ℂ := U * Uᴴ + (sigNSq : ℂ) • 1
  let M2 : Matrix (Fin M) (Fin M) ℂ := Uᴴ * U + (sigNSq : ℂ) • 1
  have hM1 : IsUnit M1 := by
    simpa [M1, add_comm] using (Matrix.PosSemidef.one (n := Fin M)
      (R := ℂ)).isUnit_smul_one_add_smul_mul_conjTranspose hsig zero_le_one U
  have hM2 : IsUnit M2 := by
    simpa [M2, add_comm, Matrix.conjTranspose_conjTranspose] using
      (Matrix.PosSemidef.one (n := Fin KaHat)
        (R := ℂ)).isUnit_smul_one_add_smul_mul_conjTranspose hsig zero_le_one Uᴴ
  have hcomm : U * M2 = M1 * U := by
    dsimp [M1, M2]
    rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
      Matrix.one_mul, Matrix.mul_assoc]
  have hpush : U * M2⁻¹ = M1⁻¹ * U := by
    calc
      U * M2⁻¹ = 1 * (U * M2⁻¹) := (Matrix.one_mul _).symm
      _ = (M1⁻¹ * M1) * (U * M2⁻¹) := by
        rw [Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hM1)]
      _ = M1⁻¹ * ((M1 * U) * M2⁻¹) := by simp only [Matrix.mul_assoc]
      _ = M1⁻¹ * ((U * M2) * M2⁻¹) := by rw [hcomm]
      _ = M1⁻¹ * (U * (M2 * M2⁻¹)) := by simp only [Matrix.mul_assoc]
      _ = M1⁻¹ * U := by
        rw [Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hM2), Matrix.mul_one]
  rw [codingLmmseSymbols_def]
  have hres : U * M2⁻¹ * Ycᵀ = M1⁻¹ * U * Ycᵀ := by rw [hpush]
  dsimp only [M1, M2] at hres
  rw [hUh] at hres
  exact hres

/-- Phase compensation and de-interleaving (`main.tex:444`) on coding symbols `sHat : Fin Lc → ℂ`
over `T_p` preamble slots and interleaving bijection `π : Equiv.Perm (Fin Lc)`.
Note: `main.tex:444` swaps `\mod` and `\lceil \cdot \rceil` in prose; per `P_k` (`main.tex:439`),
the coding-symbol index is `Tp + 1 + (l : ℕ) / pSys.S` and the subcarrier is `(l : ℕ) % pSys.S`. -/
noncomputable def compensateCodingSymbols (pSys : OfdmSystemParams) (Tp : ℕ) {Lc : ℕ}
    (π : Equiv.Perm (Fin Lc)) (sHat : Fin Lc → ℂ) (τ : ℕ) (ε : ℝ) : Fin Lc → ℂ :=
  fun l' ↦ sHat (π l') /
    flatGridPhase pSys (Tp + 1 + (π l' : ℕ) / pSys.S)
      ⟨(π l' : ℕ) % pSys.S, Nat.mod_lt _ pSys.hS⟩ τ ε

theorem compensateCodingSymbols_def (pSys : OfdmSystemParams) (Tp : ℕ) {Lc : ℕ}
    (π : Equiv.Perm (Fin Lc)) (sHat : Fin Lc → ℂ) (τ : ℕ) (ε : ℝ) :
    compensateCodingSymbols pSys Tp π sHat τ ε = fun l' ↦ sHat (π l') /
      flatGridPhase pSys (Tp + 1 + (π l' : ℕ) / pSys.S)
        ⟨(π l' : ℕ) % pSys.S, Nat.mod_lt _ pSys.hS⟩ τ ε := by rfl

@[simp, grind =]
theorem compensateCodingSymbols_apply (pSys : OfdmSystemParams) (Tp : ℕ) {Lc : ℕ}
    (π : Equiv.Perm (Fin Lc)) (sHat : Fin Lc → ℂ) (τ : ℕ) (ε : ℝ) (l' : Fin Lc) :
    compensateCodingSymbols pSys Tp π sHat τ ε l' = sHat (π l') /
      flatGridPhase pSys (Tp + 1 + (π l' : ℕ) / pSys.S)
        ⟨(π l' : ℕ) % pSys.S, Nat.mod_lt _ pSys.hS⟩ τ ε := by rfl

/-- Exact phase-compensation recovery of interleaved symbols under true offsets `(τ, ε)`. -/
theorem compensateCodingSymbols_exact (pSys : OfdmSystemParams) (Tp : ℕ) {Lc : ℕ}
    (π : Equiv.Perm (Fin Lc)) (u : Fin Lc → ℂ) (τ : ℕ) (ε : ℝ) :
    compensateCodingSymbols pSys Tp π (fun l ↦
      flatGridPhase pSys (Tp + 1 + (l : ℕ) / pSys.S)
        ⟨(l : ℕ) % pSys.S, Nat.mod_lt _ pSys.hS⟩ τ ε * u (π.symm l)) τ ε = u := by
  ext l'; rw [compensateCodingSymbols_apply, π.symm_apply_apply,
    mul_div_cancel_left₀ _ (flatGridPhase_ne_zero _ _ _ _ _)]

/-- BPSK constellation rotation metric `ρ_k = ∑_{Re(ŝ) > 0} ŝ - ∑_{Re(ŝ) < 0} ŝ`
(`equ-48`, `main.tex:446`). -/
noncomputable def bpskRotationMetric {Lc : ℕ} (sHat : Fin Lc → ℂ) : ℂ :=
  (∑ l ∈ @Finset.filter (Fin Lc) (fun l ↦ 0 < (sHat l).re) (Classical.decPred _) Finset.univ,
      sHat l) -
    (∑ l ∈ @Finset.filter (Fin Lc) (fun l ↦ (sHat l).re < 0) (Classical.decPred _) Finset.univ,
      sHat l)

theorem bpskRotationMetric_def {Lc : ℕ} (sHat : Fin Lc → ℂ) :
    bpskRotationMetric sHat =
      (∑ l ∈ @Finset.filter (Fin Lc) (fun l ↦ 0 < (sHat l).re) (Classical.decPred _) Finset.univ,
          sHat l) -
        (∑ l ∈ @Finset.filter (Fin Lc) (fun l ↦ (sHat l).re < 0) (Classical.decPred _) Finset.univ,
          sHat l) := by rfl

private lemma bpskRotationMetric_eq_sum {Lc : ℕ} (sHat : Fin Lc → ℂ) :
    bpskRotationMetric sHat = ∑ l : Fin Lc,
      @ite _ (0 < (sHat l).re) (Classical.propDecidable _) (sHat l)
        (@ite _ ((sHat l).re < 0) (Classical.propDecidable _) (-sHat l) 0) := by
  classical
  rw [bpskRotationMetric_def, Finset.sum_filter, Finset.sum_filter, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  by_cases hp : 0 < (sHat l).re
  · simp [hp, not_lt.mpr hp.le]
  · by_cases hn : (sHat l).re < 0 <;> simp [hp, hn]

/-- Ideal BPSK constellation (`pic-6`(c)): `bpskRotationMetric` equals `(Lc : ℂ)` with norm `Lc`. -/
theorem bpskRotationMetric_ideal {Lc : ℕ} (s : Fin Lc → ℝ)
    (hs : ∀ l : Fin Lc, s l = 1 ∨ s l = -1) :
    bpskRotationMetric (fun l ↦ (s l : ℂ)) = (Lc : ℂ) ∧
      ‖bpskRotationMetric (fun l ↦ (s l : ℂ))‖ = (Lc : ℝ) := by
  have hval : bpskRotationMetric (fun l ↦ (s l : ℂ)) = (Lc : ℂ) := by
    rw [bpskRotationMetric_eq_sum]
    have hterm : ∀ l : Fin Lc,
        @ite _ (0 < ((s l : ℂ)).re) (Classical.propDecidable _) (s l : ℂ)
          (@ite _ (((s l : ℂ)).re < 0) (Classical.propDecidable _) (-(s l : ℂ)) 0) = 1 := fun l ↦ by
      rcases hs l with h1 | hm1
      · simp [h1]
      · simp [hm1]
    simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  exact ⟨hval, by rw [hval, Complex.norm_natCast]⟩

private lemma bpskRotationMetric_signed_unit_eq {Lc : ℕ} (r : Fin Lc → ℝ)
    (hr : ∀ l, r l ≠ 0) (u : Fin Lc → ℂ) (hu_re : ∀ l, 0 < (u l).re) :
    bpskRotationMetric (fun l ↦ (r l : ℂ) * u l) =
      ∑ l : Fin Lc, ((|r l| : ℝ) : ℂ) * u l := by
  rw [bpskRotationMetric_eq_sum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  have hre : ((r l : ℂ) * u l).re = r l * (u l).re := by simp
  rcases lt_or_gt_of_ne (hr l) with hlt | hgt
  · have hneg : ((r l : ℂ) * u l).re < 0 := hre ▸ mul_neg_of_neg_of_pos hlt (hu_re l)
    rw [ite_eq_right hneg.not_gt, ite_eq_left hneg, abs_of_neg hlt, Complex.ofReal_neg, neg_mul]
  · have hpos : 0 < ((r l : ℂ) * u l).re := hre ▸ mul_pos hgt (hu_re l)
    rw [ite_eq_left hpos, abs_of_pos hgt]

private lemma norm_sq_sub_unit_re {u₁ u₂ : ℂ} (h1 : ‖u₁‖ = 1) (h2 : ‖u₂‖ = 1) :
    (u₁ * star u₂).re = 1 - (1 / 2 : ℝ) * ‖u₁ - u₂‖ ^ 2 := by
  have hmul (z : ℂ) : (z * star z).re = ‖z‖ ^ 2 := by
    rw [Complex.star_def, Complex.mul_conj, ← Complex.normSq_eq_norm_sq, Complex.ofReal_re]
  have hsub := hmul (u₁ - u₂)
  have hexp : ((u₁ - u₂) * star (u₁ - u₂)).re =
      (u₁ * star u₁).re + (u₂ * star u₂).re - 2 * (u₁ * star u₂).re := by
    rw [star_sub, mul_sub, sub_mul, sub_mul, Complex.sub_re, Complex.sub_re, Complex.sub_re]
    have hconj : (u₂ * star u₁).re = (u₁ * star u₂).re := by
      simp [Complex.mul_re]; ring
    linarith
  rw [hsub, hmul u₁, hmul u₂, h1, h2] at hexp; linarith

/-- Exact `pic-6` norm-squared phase dispersion identity (`equ-48`):
`‖ρ_a‖² - ‖ρ_b‖² = (1/2) ∑_{l₁, l₂} |r_{l₁}| |r_{l₂}| ‖u_{l₁} - u_{l₂}‖²`. -/
theorem bpskRotationMetric_norm_sq_phase_dispersion {Lc : ℕ} (r : Fin Lc → ℝ)
    (hr : ∀ l, r l ≠ 0) (u : Fin Lc → ℂ) (hu_norm : ∀ l, ‖u l‖ = 1)
    (hu_re : ∀ l, 0 < (u l).re) :
    ‖bpskRotationMetric (fun l ↦ (r l : ℂ))‖ ^ 2 -
        ‖bpskRotationMetric (fun l ↦ (r l : ℂ) * u l)‖ ^ 2 =
      (1 / 2 : ℝ) * ∑ l₁ : Fin Lc, ∑ l₂ : Fin Lc, |r l₁| * |r l₂| * ‖u l₁ - u l₂‖ ^ 2 := by
  have hid : bpskRotationMetric (fun l ↦ (r l : ℂ)) = ((∑ l : Fin Lc, |r l| : ℝ) : ℂ) := by
    simpa [Complex.ofReal_sum] using
      bpskRotationMetric_signed_unit_eq r hr (fun _ ↦ 1) (fun _ ↦ one_pos)
  have hdisp : bpskRotationMetric (fun l ↦ (r l : ℂ) * u l) =
      ∑ l : Fin Lc, ((|r l| : ℝ) : ℂ) * u l :=
    bpskRotationMetric_signed_unit_eq r hr u hu_re
  have hnorm_a : ‖bpskRotationMetric (fun l ↦ (r l : ℂ))‖ = ∑ l : Fin Lc, |r l| := by
    rw [hid, Complex.norm_real, Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)]
  have hnorm_b_sq : ‖bpskRotationMetric (fun l ↦ (r l : ℂ) * u l)‖ ^ 2 =
      ((∑ l₁ : Fin Lc, ((|r l₁| : ℝ) : ℂ) * u l₁) *
        star (∑ l₂ : Fin Lc, ((|r l₂| : ℝ) : ℂ) * u l₂)).re := by
    rw [hdisp, Complex.star_def, Complex.mul_conj, ← Complex.normSq_eq_norm_sq, Complex.ofReal_re]
  rw [hnorm_a, hnorm_b_sq]
  simp_rw [star_sum, Finset.sum_mul, Finset.mul_sum, Complex.re_sum, star_mul,
    Complex.star_def, Complex.conj_ofReal]
  have hterm : ∀ l₁ l₂ : Fin Lc,
      ((((|r l₁| : ℝ) : ℂ) * u l₁) * ((starRingEnd ℂ) (u l₂) * ((|r l₂| : ℝ) : ℂ))).re =
        |r l₁| * |r l₂| - (1 / 2 : ℝ) * (|r l₁| * |r l₂| * ‖u l₁ - u l₂‖ ^ 2) := by
    intro l₁ l₂
    rw [← Complex.star_def]
    have hmul : (((|r l₁| : ℝ) : ℂ) * u l₁) * (star (u l₂) * ((|r l₂| : ℝ) : ℂ)) =
        ((|r l₁| * |r l₂| : ℝ) : ℂ) * (u l₁ * star (u l₂)) := by push_cast; ring
    rw [hmul, Complex.re_ofReal_mul, norm_sq_sub_unit_re (hu_norm l₁) (hu_norm l₂)]; ring
  simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul, sq]; ring

/-- Non-strict `pic-6` phase-dispersion bound: `‖ρ_b‖ ≤ ‖ρ_a‖`. -/
theorem bpskRotationMetric_le_of_phase_dispersion {Lc : ℕ} (r : Fin Lc → ℝ)
    (hr : ∀ l, r l ≠ 0) (u : Fin Lc → ℂ) (hu_norm : ∀ l, ‖u l‖ = 1)
    (hu_re : ∀ l, 0 < (u l).re) :
    ‖bpskRotationMetric (fun l ↦ (r l : ℂ) * u l)‖ ≤
      ‖bpskRotationMetric (fun l ↦ (r l : ℂ))‖ := by
  have hdiff := bpskRotationMetric_norm_sq_phase_dispersion r hr u hu_norm hu_re
  have hsum_nn : 0 ≤ (1 / 2 : ℝ) * ∑ l₁ : Fin Lc, ∑ l₂ : Fin Lc,
      |r l₁| * |r l₂| * ‖u l₁ - u l₂‖ ^ 2 :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
      mul_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (sq_nonneg _))
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by linarith)

/-- Strict `pic-6` inequality (`‖ρ_a‖ > ‖ρ_b‖`): whenever two symbols carry distinct residual unit
phases `u l₁ ≠ u l₂`, phase dispersion strictly shrinks `‖bpskRotationMetric‖`. -/
theorem bpskRotationMetric_lt_of_phase_dispersion {Lc : ℕ} (r : Fin Lc → ℝ)
    (hr : ∀ l, r l ≠ 0) (u : Fin Lc → ℂ) (hu_norm : ∀ l, ‖u l‖ = 1)
    (hu_re : ∀ l, 0 < (u l).re) (hdisp : ∃ l₁ l₂ : Fin Lc, u l₁ ≠ u l₂) :
    ‖bpskRotationMetric (fun l ↦ (r l : ℂ) * u l)‖ <
      ‖bpskRotationMetric (fun l ↦ (r l : ℂ))‖ := by
  obtain ⟨l₁, l₂, hne⟩ := hdisp
  have hdiff := bpskRotationMetric_norm_sq_phase_dispersion r hr u hu_norm hu_re
  have hr1 : 0 < |r l₁| := abs_pos.mpr (hr l₁)
  have hr2 : 0 < |r l₂| := abs_pos.mpr (hr l₂)
  have hnu : 0 < ‖u l₁ - u l₂‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  have hinner : 0 < ∑ j : Fin Lc, |r l₁| * |r j| * ‖u l₁ - u j‖ ^ 2 :=
    Finset.sum_pos'
      (fun j _ ↦ mul_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (sq_nonneg _))
      ⟨l₂, Finset.mem_univ l₂, mul_pos (mul_pos hr1 hr2) (sq_pos_of_pos hnu)⟩
  have hsum_pos : 0 < (1 / 2 : ℝ) * ∑ i : Fin Lc, ∑ j : Fin Lc,
      |r i| * |r j| * ‖u i - u j‖ ^ 2 :=
    mul_pos (by positivity) (Finset.sum_pos'
      (fun i _ ↦ Finset.sum_nonneg fun j _ ↦
        mul_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (sq_nonneg _))
      ⟨l₁, Finset.mem_univ l₁, hinner⟩)
  exact (sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by linarith)

private lemma sum_cone_abs_im_lt_re {α : Type*} (S : Finset α) (hS : S.Nonempty)
    (z : α → ℂ) (hz : ∀ a ∈ S, |(z a).im| < (z a).re) :
    |(∑ a ∈ S, z a).im| < (∑ a ∈ S, z a).re := by
  rw [Complex.im_sum, Complex.re_sum]
  exact (Finset.abs_sum_le_sum_abs _ _).trans_lt (Finset.sum_lt_sum_of_nonempty hS hz)

private lemma cone_re_mul_conj_pos {U V : ℂ} (hU : |U.im| < U.re) (hV : |V.im| < V.re) :
    0 < (U * star V).re := by
  have hUp : 0 < U.re := (abs_nonneg _).trans_lt hU
  have hVp : 0 < V.re := (abs_nonneg _).trans_lt hV
  have hmul : |U.im * V.im| < U.re * V.re := by
    rw [abs_mul]; exact mul_lt_mul'' hU hV (abs_nonneg _) (abs_nonneg _)
  have hlow := (abs_lt.mp hmul).1
  have hre : (U * star V).re = U.re * V.re + U.im * V.im := by simp [Complex.mul_re]
  linarith

/-- Uniform-rotation cluster-tilting case of `pic-6`(b): when noisy BPSK symbols `sA` lie in the
`±45°` BPSK sectors around `±1` (`|Im(sA l)| < b l * Re(sA l)`), a constant unit rotation `w`
that keeps at least one symbol in its cluster half-plane (`0 < b l₁ * Re(w * sA l₁)`) while
pushing at least one symbol onto or across `Re = 0` (`b l₀ * Re(w * sA l₀) ≤ 0`) strictly reduces
`‖bpskRotationMetric‖`. -/
theorem bpskRotationMetric_const_rotation_crossing_lt {Lc : ℕ} (b : Fin Lc → ℝ)
    (hb : ∀ l, b l = 1 ∨ b l = -1) (sA : Fin Lc → ℂ)
    (hsA : ∀ l, |(sA l).im| < b l * (sA l).re) {w : ℂ} (hw : ‖w‖ = 1)
    (hstay : ∃ l₁ : Fin Lc, 0 < b l₁ * (w * sA l₁).re)
    (hcross : ∃ l₀ : Fin Lc, b l₀ * (w * sA l₀).re ≤ 0) :
    ‖bpskRotationMetric (fun l ↦ w * sA l)‖ < ‖bpskRotationMetric sA‖ := by
  classical
  let z : Fin Lc → ℂ := fun l ↦ (b l : ℂ) * sA l
  have hz_cone : ∀ l, |(z l).im| < (z l).re := fun l ↦ by
    have hre : (z l).re = b l * (sA l).re := by simp [z]
    have him : (z l).im = b l * (sA l).im := by simp [z]
    have hab : |b l| = 1 := by rcases hb l with h1 | h1 <;> simp [h1]
    rw [hre, him, abs_mul, hab, one_mul]; exact hsA l
  have hb_sq : ∀ l, b l * b l = 1 := fun l ↦ by rcases hb l with h1 | h1 <;> norm_num [h1]
  have hrhoA : bpskRotationMetric sA = ∑ l : Fin Lc, z l := by
    rw [bpskRotationMetric_eq_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    have hz_pos : 0 < (z l).re := (abs_nonneg _).trans_lt (hz_cone l)
    have hre_s : (sA l).re = b l * (z l).re := by
      have hre : (z l).re = b l * (sA l).re := by simp [z]
      rw [hre, ← mul_assoc, hb_sq l, one_mul]
    rcases hb l with h1 | hm1
    · have hp : 0 < (sA l).re := by rw [hre_s, h1, one_mul]; exact hz_pos
      rw [ite_eq_left hp]; simp [z, h1]
    · have hn : (sA l).re < 0 := by rw [hre_s, hm1]; linarith
      rw [ite_eq_right (not_lt_of_gt hn), ite_eq_left hn]; simp [z, hm1]
  let stay : Finset (Fin Lc) := Finset.univ.filter fun l ↦ 0 < b l * (w * sA l).re
  let flip : Finset (Fin Lc) := Finset.univ.filter fun l ↦ b l * (w * sA l).re < 0
  let zeroS : Finset (Fin Lc) := Finset.univ.filter fun l ↦ b l * (w * sA l).re = 0
  have hrhoB : bpskRotationMetric (fun l ↦ w * sA l) =
      w * ((∑ l ∈ stay, z l) - (∑ l ∈ flip, z l)) := by
    rw [bpskRotationMetric_eq_sum, Finset.sum_filter, Finset.sum_filter, ← Finset.sum_sub_distrib,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    have hzs : w * z l = (b l : ℂ) * (w * sA l) := by simp only [z]; ring
    rcases hb l with h1 | hm1
    · simp only [h1, one_mul]
      rcases lt_trichotomy (w * sA l).re 0 with hn | hz | hp
      · rw [ite_eq_right (not_lt_of_gt hn), ite_eq_left hn, ite_eq_right (not_lt_of_gt hn),
          ite_eq_left hn, zero_sub, mul_neg, hzs, h1]; norm_num
      · simp [hz]
      · rw [ite_eq_left hp, ite_eq_left hp, ite_eq_right (not_lt_of_gt hp), sub_zero, hzs, h1]
        norm_num
    · simp only [hm1, neg_one_mul, neg_pos, neg_lt_zero]
      rcases lt_trichotomy (w * sA l).re 0 with hn | hz | hp
      · rw [ite_eq_right (not_lt_of_gt hn), ite_eq_left hn, ite_eq_left hn,
          ite_eq_right (not_lt_of_gt hn), sub_zero, hzs, hm1]; norm_num
      · simp [hz]
      · rw [ite_eq_left hp, ite_eq_right (not_lt_of_gt hp), ite_eq_left hp, zero_sub, mul_neg, hzs,
          hm1]; norm_num
  have hpart : (∑ l : Fin Lc, z l) =
      (∑ l ∈ stay, z l) + (∑ l ∈ flip, z l) + (∑ l ∈ zeroS, z l) := by
    rw [Finset.sum_filter, Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rcases lt_trichotomy (b l * (w * sA l).re) 0 with hlt | heq | hgt
    · rw [ite_eq_right (not_lt_of_gt hlt), ite_eq_left hlt, ite_eq_right hlt.ne,
        zero_add, add_zero]
    · rw [heq]; simp
    · rw [ite_eq_left hgt, ite_eq_right (not_lt_of_gt hgt), ite_eq_right (ne_of_gt hgt),
        add_zero, add_zero]
  let Sstay : ℂ := ∑ l ∈ stay, z l
  let Sflip : ℂ := ∑ l ∈ flip, z l
  let Szero : ℂ := ∑ l ∈ zeroS, z l
  have hstay_ne : stay.Nonempty := by
    obtain ⟨l₁, hl₁⟩ := hstay; exact ⟨l₁, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hl₁⟩⟩
  have hSstay_cone : |Sstay.im| < Sstay.re :=
    sum_cone_abs_im_lt_re stay hstay_ne z fun a _ ↦ hz_cone a
  have hnorm_b : ‖bpskRotationMetric (fun l ↦ w * sA l)‖ = ‖Sstay - Sflip‖ := by
    rw [hrhoB, norm_mul, hw, one_mul]
  have hnorm_a : ‖bpskRotationMetric sA‖ = ‖Sstay + Sflip + Szero‖ := by rw [hrhoA, hpart]
  have hsq_lt : ‖Sstay - Sflip‖ ^ 2 < ‖Sstay + Sflip + Szero‖ ^ 2 := by
    have hmul (x : ℂ) : ‖x‖ ^ 2 = (x * star x).re := by
      rw [Complex.star_def, Complex.mul_conj, ← Complex.normSq_eq_norm_sq, Complex.ofReal_re]
    have hre_symm (x y : ℂ) : (y * star x).re = (x * star y).re := by
      simp [Complex.mul_re]; ring
    have hexpand : ‖Sstay + Sflip + Szero‖ ^ 2 - ‖Sstay - Sflip‖ ^ 2 =
        4 * (Sstay * star Sflip).re + 2 * (Sstay * star Szero).re +
          2 * (Sflip * star Szero).re + ‖Szero‖ ^ 2 := by
      rw [hmul, hmul, hmul Szero]
      simp only [star_add, star_sub, add_mul, sub_mul, mul_add, mul_sub, Complex.add_re,
        Complex.sub_re]
      linarith [hre_symm Sstay Sflip, hre_symm Sstay Szero, hre_symm Sflip Szero]
    have hB_cone : ∀ T : Finset (Fin Lc),
        (∑ l ∈ T, z l) = 0 ∨ |(∑ l ∈ T, z l).im| < (∑ l ∈ T, z l).re := fun T ↦ by
      by_cases hT : T.Nonempty
      · exact Or.inr (sum_cone_abs_im_lt_re T hT z fun a _ ↦ hz_cone a)
      · rw [Finset.not_nonempty_iff_eq_empty.mp hT]; exact Or.inl Finset.sum_empty
    have hnonneg : ∀ A B : ℂ, |A.im| < A.re → (B = 0 ∨ |B.im| < B.re) → 0 ≤ (A * star B).re := by
      intro A B hA hB
      rcases hB with rfl | hB
      · simp
      · exact (cone_re_mul_conj_pos hA hB).le
    have hSflip_or := hB_cone flip
    have hSzero_or := hB_cone zeroS
    have h1nn := hnonneg Sstay Sflip hSstay_cone hSflip_or
    have h2nn := hnonneg Sstay Szero hSstay_cone hSzero_or
    have h3nn : 0 ≤ (Sflip * star Szero).re := by
      rcases hSflip_or with h0 | hFc
      · change 0 ≤ ((∑ l ∈ flip, z l) * star Szero).re; rw [h0]; simp
      · exact hnonneg Sflip Szero hFc hSzero_or
    obtain ⟨l₀, hl₀⟩ := hcross
    have hpos_diff : 0 < 4 * (Sstay * star Sflip).re + 2 * (Sstay * star Szero).re +
        2 * (Sflip * star Szero).re + ‖Szero‖ ^ 2 := by
      rcases lt_or_eq_of_le hl₀ with hlt0 | heq0
      · have hF := sum_cone_abs_im_lt_re flip ⟨l₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt0⟩⟩
          z fun a _ ↦ hz_cone a
        have h1pos := cone_re_mul_conj_pos hSstay_cone hF
        linarith [sq_nonneg ‖Szero‖]
      · have hZ := sum_cone_abs_im_lt_re zeroS ⟨l₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq0⟩⟩
          z fun a _ ↦ hz_cone a
        have h2pos := cone_re_mul_conj_pos hSstay_cone hZ
        linarith [sq_nonneg ‖Szero‖]
    linarith
  rw [hnorm_b, hnorm_a]
  exact (sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq_lt

/-- Constellation-aided TO and CFO refinement (`equ-49`, `main.tex:450`): selects candidate
`(τ̂, ε̂) ∈ cands` maximizing `‖bpskRotationMetric (sHat (τ̂, ε̂))‖`. -/
noncomputable def constellationOffsetRefine {Lc : ℕ} (cands : Finset (ℕ × ℝ))
    (hcands : cands.Nonempty) (sHat : ℕ × ℝ → Fin Lc → ℂ) : ℕ × ℝ :=
  Classical.choose (Finset.exists_max_image cands
    (fun τε ↦ ‖bpskRotationMetric (sHat τε)‖) hcands)

/-- Specification of `constellationOffsetRefine`: `(τ̂, ε̂) ∈ cands` attains maximum
`‖bpskRotationMetric‖` over all candidates. -/
theorem constellationOffsetRefine_spec {Lc : ℕ} (cands : Finset (ℕ × ℝ))
    (hcands : cands.Nonempty) (sHat : ℕ × ℝ → Fin Lc → ℂ) :
    let res := constellationOffsetRefine cands hcands sHat
    res ∈ cands ∧
      ∀ τε ∈ cands, ‖bpskRotationMetric (sHat τε)‖ ≤ ‖bpskRotationMetric (sHat res)‖ := by
  have hspec := Classical.choose_spec (Finset.exists_max_image cands
    (fun τε ↦ ‖bpskRotationMetric (sHat τε)‖) hcands)
  change constellationOffsetRefine cands hcands sHat ∈ cands ∧ _ at hspec
  exact ⟨hspec.1, fun τε hτε ↦ hspec.2 τε hτε⟩

/-- Exact offset recovery corollary for `constellationOffsetRefine` when a candidate `τε₀ ∈ cands`
strictly maximizes `‖bpskRotationMetric (sHat ·)‖`. -/
theorem constellationOffsetRefine_eq_of_strict_lt {Lc : ℕ} (cands : Finset (ℕ × ℝ))
    (hcands : cands.Nonempty) (sHat : ℕ × ℝ → Fin Lc → ℂ) {τε₀ : ℕ × ℝ} (hmem : τε₀ ∈ cands)
    (hlt : ∀ τε ∈ cands, τε ≠ τε₀ →
      ‖bpskRotationMetric (sHat τε)‖ < ‖bpskRotationMetric (sHat τε₀)‖) :
    constellationOffsetRefine cands hcands sHat = τε₀ := by
  have hspec := constellationOffsetRefine_spec cands hcands sHat
  by_contra hne; exact (hlt _ hspec.1 hne).not_ge (hspec.2 τε₀ hmem)

/-! ### Section 4: Joint Non-Vacuity Witness on `table1FlatParams` -/

private lemma unitBasis_norm_sq {M : ℕ} (m₀ : Fin M) :
    ‖(WithLp.toLp 2 (fun m : Fin M ↦ if m = m₀ then (1 : ℂ) else 0) :
        EuclideanSpace ℂ (Fin M))‖ ^ 2 = 1 := by
  rw [EuclideanSpace.norm_sq_eq, Finset.sum_eq_single m₀]
  · simp
  · intro m _ hm; simp [hm]
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma unitBasis_add_norm_sq {M : ℕ} {m₀ m₁ : Fin M} (hne : m₀ ≠ m₁) :
    ‖(WithLp.toLp 2 (fun m : Fin M ↦ if m = m₀ then (1 : ℂ) else 0) +
      WithLp.toLp 2 (fun m : Fin M ↦ if m = m₁ then (1 : ℂ) else 0) :
        EuclideanSpace ℂ (Fin M))‖ ^ 2 = 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  have hterm : ∀ m : Fin M,
      ‖(if m = m₀ then (1 : ℂ) else 0) + (if m = m₁ then (1 : ℂ) else 0)‖ ^ 2 =
        (if m = m₀ then (1 : ℝ) else 0) + (if m = m₁ then 1 else 0) := fun m ↦ by
    by_cases h0 : m = m₀ <;> by_cases h1 : m = m₁
    · subst h0; exact absurd h1 hne
    · subst h0; simp [hne]
    · subst h1; simp [hne.symm]
    · simp [h0, h1]
  change ∑ m : Fin M, ‖(if m = m₀ then (1 : ℂ) else 0) + (if m = m₁ then (1 : ℂ) else 0)‖ ^ 2 = 2
  simp_rw [hterm]
  rw [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq']
  norm_num

/-- Joint non-vacuity witness on `table1FlatParams` (`M = 16`, `Tp = 4`, `L_c = S * 21`)
instantiating ESOP LMMSE (`equ-42`, Remark `l. 464`), flat-fading GB-CR² (`gbCr2FlatStep` and
`flatSicRecovery_of_partiallyCollided`), coding LMMSE Woodbury (`equ-46`), `pic-6` phase
dispersion (`bpskRotationMetric_lt_of_phase_dispersion`), and `constellationOffsetRefine`
(`equ-49`). -/
theorem table1_flat_fading_joint_witness :
    let S := table1FlatParams.S
    let M := 16
    let Tp := 4
    let Lc := S * 21
    let s0 : Fin S := ⟨0, table1FlatParams.hS⟩
    let m0 : Fin M := ⟨0, Nat.zero_lt_succ 15⟩
    let m1 : Fin M := ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 14)⟩
    let h0 : EuclideanSpace ℂ (Fin M) :=
      WithLp.toLp 2 (fun m : Fin M ↦ if m = m0 then (1 : ℂ) else 0)
    let h1 : EuclideanSpace ℂ (Fin M) :=
      WithLp.toLp 2 (fun m : Fin M ↦ if m = m1 then (1 : ℂ) else 0)
    let pVec : Fin 2 → Fin S → ℂ := fun k s ↦ flatGridPhase table1FlatParams 1 s 0 (k : ℝ)
    let dCode : Fin 2 → Fin S := fun _ ↦ s0
    let Yt := flatReceivedSignal pVec (1 : Matrix (Fin S) (Fin S) ℂ) dCode
      (fun k m ↦ if k = 0 then h0 m else h1 m) 0
    let p0 : ∀ _ : Fin Tp, Fin 1 := fun _ ↦ 0
    let g : FlatCollisionGraph S M Tp :=
      { Nt := fun _ ↦ 1, nodeCodeword := fun _ _ ↦ s0,
        nodeChannel := fun t _ ↦ if (t : ℕ) = 0 then h0 + h1 else h0, paths := {p0} }
    let εErr : ℝ :=
      (table1FlatParams.Nc : ℝ) / (128 * ((table1FlatParams.L + table1FlatParams.Nc : ℕ) : ℝ))
    let cands : Finset (ℕ × ℝ) := {(0, 0), (0, εErr)}
    let π := Equiv.refl (Fin Lc)
    let b : Fin Lc → ℝ := fun l ↦ if (l : ℕ) % 2 = 0 then 1 else -1
    let rawSym : Fin Lc → ℂ := fun l ↦ (b l : ℂ)
    let sHat : ℕ × ℝ → Fin Lc → ℂ := fun τε ↦
      compensateCodingSymbols table1FlatParams Tp π rawSym τε.1 τε.2
    let Hhat : Matrix (Fin 1) (Fin M) ℂ := Matrix.of fun _ m ↦ h0 m
    let Yc : Matrix (Fin Lc) (Fin M) ℂ :=
      codingReceivedSignal (Ka := 1) (fun _ _ ↦ 1) (fun _ ↦ rawSym) (fun _ m ↦ h0 m) 0
    lmmseChannelEstimator (1 : Matrix (Fin S) (Fin S) ℂ) 1 Yt s0 =
        ((2 : ℝ)⁻¹ : ℂ) • (pVec 0 s0 • (fun m ↦ h0 m) + pVec 1 s0 • (fun m ↦ h1 m)) ∧
      (gbCr2FlatStep table1FlatParams g (Nat.zero_lt_succ 3 : 0 < Tp)
        {0} ⟨0, Finset.mem_singleton_self 0⟩
        {0} ⟨0, Finset.mem_singleton_self 0⟩ (1 / 2)).1 = some ⟨p0, h0, 0, 0⟩ ∧
      (flatSicUpdate table1FlatParams g (Nat.zero_lt_succ 3 : 0 < Tp)
        p0 0 0 (1 / 2) h0).nodeChannel (0 : Fin Tp) (0 : Fin 1) = h1 ∧
      codingLmmseSymbols Hhat 1 Yc =
        ((Hhat.map star) * Hhatᵀ + (1 : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ))⁻¹ *
          (Hhat.map star) * Ycᵀ ∧
      ‖bpskRotationMetric (sHat (0, εErr))‖ < ‖bpskRotationMetric (sHat (0, 0))‖ ∧
      constellationOffsetRefine cands ⟨(0, 0), by simp [cands]⟩ sHat = (0, 0) := by
  intro S M Tp Lc s0 m0 m1 h0 h1 pVec dCode Yt p0 g εErr cands π b rawSym sHat Hhat Yc
  have hm01 : m0 ≠ m1 := by simp [m0, m1]
  have hh0_sq : ‖h0‖ ^ 2 = 1 := unitBasis_norm_sq m0
  have hh1_sq : ‖h1‖ ^ 2 = 1 := unitBasis_norm_sq m1
  have hh01_sq : ‖h0 + h1‖ ^ 2 = 2 := unitBasis_add_norm_sq hm01
  have hesop : lmmseChannelEstimator (1 : Matrix (Fin S) (Fin S) ℂ) 1 Yt s0 =
      ((2 : ℝ)⁻¹ : ℂ) • (pVec 0 s0 • (fun m ↦ h0 m) + pVec 1 s0 • (fun m ↦ h1 m)) := by
    have hrow := equ42_esop_row_superposition pVec dCode
      (fun k m ↦ if k = 0 then h0 m else h1 m) 0 (by norm_num : (0 : ℝ) ≤ 1) s0
    have hfilt : (Finset.univ.filter fun k : Fin 2 ↦ dCode k = s0) = Finset.univ :=
      Finset.filter_eq_self.mpr fun _ _ ↦ rfl
    have hz : (0 : Matrix (Fin S) (Fin M) ℂ) s0 = 0 := rfl
    rw [hfilt, Fin.sum_univ_two, hz, add_zero] at hrow
    simpa [Yt, one_add_one_eq_two, smul_add] using hrow
  let Snc : Finset (Fin Tp) := {1, 2, 3}
  have hnc : ∀ t ∈ Snc, flatCompensatedChannel table1FlatParams g p0 0 0 t = h0 := by
    intro t ht
    rw [flatCompensatedChannel_zero]
    have ht0 : t ≠ 0 := by intro h; subst h; simp [Snc] at ht
    simp [g, show (t : ℕ) ≠ 0 from fun h ↦ ht0 (Fin.ext h)]
  have hcol : ∀ t ∉ Snc, flatCompensatedChannel table1FlatParams g p0 0 0 t = h0 + h1 := by
    intro t ht
    have ht0 : t = 0 := by
      by_contra hne
      apply ht
      have ht_ne0 : (t : ℕ) ≠ 0 := fun h ↦ hne (Fin.ext h)
      have ht_lt : (t : ℕ) < 4 := t.isLt
      have hmem : (t : ℕ) = 1 ∨ (t : ℕ) = 2 ∨ (t : ℕ) = 3 := by omega
      rcases hmem with h1' | h2' | h3'
      · exact Finset.mem_insert.mpr (Or.inl (Fin.ext (by dsimp [Tp]; omega)))
      · exact Finset.mem_insert.mpr
          (Or.inr (Finset.mem_insert.mpr (Or.inl (Fin.ext (by dsimp [Tp]; omega)))))
      · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_insert.mpr
          (Or.inr (Finset.mem_singleton.mpr (Fin.ext (by dsimp [Tp]; omega))))))
    subst ht0
    rw [flatCompensatedChannel_zero]
    simp [g]
  have hrec := flatSicRecovery_of_partiallyCollided table1FlatParams g
    (Nat.zero_lt_succ 3 : 0 < Tp) p0 0 0 (1 / 2) (by norm_num) Snc ⟨1, by simp [Snc]⟩ h0
    (fun _ ↦ h1) hnc hcol (fun _ _ ↦ by rw [hh0_sq, hh01_sq]; norm_num)
    (fun _ _ ↦ by rw [hh1_sq]; norm_num)
  have hm_eq : flatFindMinWeightPath table1FlatParams g g.paths ⟨p0, by simp [g]⟩
      {0} ⟨0, Finset.mem_singleton_self 0⟩ {0} ⟨0, Finset.mem_singleton_self 0⟩ = (p0, 0, 0) := by
    have hsp := flatFindMinWeightPath_spec table1FlatParams g g.paths ⟨p0, by simp [g]⟩
      {0} ⟨0, Finset.mem_singleton_self 0⟩ {0} ⟨0, Finset.mem_singleton_self 0⟩
    exact Prod.ext (by simpa [g] using hsp.1)
      (Prod.ext (by simpa using hsp.2.1) (by simpa using hsp.2.2.1))
  have hv_p0 : flatValidPath table1FlatParams g p0 0 0 := by
    rw [flatValidPath_def]; intro i j hij
    rw [flatCompensatedChannel_zero, flatCompensatedChannel_zero]
    have hval : ∀ t : Fin Tp, g.nodeChannel t (p0 t) = if (t : ℕ) = 0 then h0 + h1 else h0 :=
      fun _ ↦ rfl
    rw [hval i, hval j]
    by_cases hi : (i : ℕ) = 0 <;> by_cases hj : (j : ℕ) = 0
    · exact absurd (Fin.ext (hi.trans hj.symm)) hij
    · simp only [hi, ↓reduceIte, hj, add_sub_cancel_left]
      rw [hh1_sq, hh01_sq, hh0_sq]; norm_num
    · simp only [hi, ↓reduceIte, hj, sub_add_cancel_left, norm_neg]
      rw [hh1_sq, hh0_sq, hh01_sq]; norm_num
    · simp only [hi, ↓reduceIte, hj, sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, zero_pow]
      rw [hh0_sq]; norm_num
  have hstep := gbCr2FlatStep_eq_some_of_valid table1FlatParams g (Nat.zero_lt_succ 3 : 0 < Tp)
    {0} ⟨0, Finset.mem_singleton_self 0⟩ {0} ⟨0, Finset.mem_singleton_self 0⟩ (1 / 2)
    ⟨p0, by simp [g]⟩ hm_eq hv_p0 hrec.2.1 rfl (nextPaths := ∅) fun p ↦ by simp [g]
  have hsic0 : (flatSicUpdate table1FlatParams g (Nat.zero_lt_succ 3 : 0 < Tp)
      p0 0 0 (1 / 2) h0).nodeChannel (0 : Fin Tp) (0 : Fin 1) = h1 := by
    simpa [p0] using hrec.2.2.1 0 (by simp [Snc])
  have hwood := equ46_codingLmmse_eq_woodbury Hhat (by norm_num : (0 : ℝ) < 1) Yc
  have hs00 : sHat (0, 0) = fun l ↦ (b l : ℂ) := by
    ext l; simp [sHat, compensateCodingSymbols_apply, rawSym, π]
  let u : Fin Lc → ℂ := fun l ↦
    (flatGridPhase table1FlatParams (Tp + 1 + (l : ℕ) / S)
      ⟨(l : ℕ) % S, Nat.mod_lt _ table1FlatParams.hS⟩ 0 εErr)⁻¹
  have hs0err : sHat (0, εErr) = fun l ↦ (b l : ℂ) * u l := by
    ext l
    dsimp only [sHat, rawSym, π, u, S]
    rw [compensateCodingSymbols_apply, Equiv.refl_apply, div_eq_mul_inv]
  have hNc_pos : (0 : ℝ) < table1FlatParams.Nc := Nat.cast_pos.mpr table1FlatParams.hNc
  have hL_pos : (0 : ℝ) < table1FlatParams.L := Nat.cast_pos.mpr table1FlatParams.hL
  have hLNc_pos : (0 : ℝ) < ((table1FlatParams.L + table1FlatParams.Nc : ℕ) : ℝ) := by
    exact_mod_cast Nat.add_pos_left table1FlatParams.hL _
  let θ : Fin Lc → ℝ := fun l ↦ -(2 * Real.pi * εErr *
    (((table1FlatParams.L + table1FlatParams.Nc : ℝ) *
      ((Tp + 1 + (l : ℕ) / S : ℕ) : ℝ) - ((table1FlatParams.Nc : ℝ) + 1) / 2)) /
    table1FlatParams.Nc)
  have hu_exp : ∀ l : Fin Lc, u l = Complex.exp ((θ l : ℂ) * Complex.I) := fun l ↦ by
    simp only [u, flatGridPhase_zero_to, cfoGridPhase_def, ← Complex.exp_neg, θ]
    congr 1; push_cast; ring
  have hθ_range : ∀ l : Fin Lc, θ l ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) := fun l ↦ by
    have hk_lt : (l : ℕ) / S < 21 := by
      apply Nat.div_lt_of_lt_mul
      have hl : (l : ℕ) < S * 21 := l.isLt
      linarith
    have hcoeff : 2 * Real.pi * εErr / table1FlatParams.Nc =
        Real.pi / (64 * ((table1FlatParams.L + table1FlatParams.Nc : ℕ) : ℝ)) := by
      simp only [εErr]; field_simp [hNc_pos.ne', hLNc_pos.ne']; ring
    have hsub : ((table1FlatParams.L + table1FlatParams.Nc : ℝ) *
        ((Tp + 1 + (l : ℕ) / S : ℕ) : ℝ) - ((table1FlatParams.Nc : ℝ) + 1) / 2) =
        ((table1FlatParams.L + table1FlatParams.Nc : ℕ) : ℝ) *
          (((Tp + 1 + (l : ℕ) / S : ℕ) : ℝ) - ((table1FlatParams.Nc : ℝ) + 1) /
            (2 * ((table1FlatParams.L + table1FlatParams.Nc : ℕ) : ℝ))) := by
      push_cast; field_simp [hLNc_pos.ne']
    have hθ_eq : θ l = -(Real.pi / 64) * (((Tp + 1 + (l : ℕ) / S : ℕ) : ℝ) -
        ((table1FlatParams.Nc : ℝ) + 1) /
          (2 * ((table1FlatParams.L + table1FlatParams.Nc : ℕ) : ℝ))) := by
      rw [show θ l = -(2 * Real.pi * εErr / table1FlatParams.Nc *
          ((table1FlatParams.L + table1FlatParams.Nc : ℝ) *
            ((Tp + 1 + (l : ℕ) / S : ℕ) : ℝ) - ((table1FlatParams.Nc : ℝ) + 1) / 2)) by
        simp only [θ]; ring, hcoeff, hsub]; field_simp [hLNc_pos.ne']
    have hfrac_pos : 0 < ((table1FlatParams.Nc : ℝ) + 1) /
        (2 * ((table1FlatParams.L + table1FlatParams.Nc : ℕ) : ℝ)) := by positivity
    have hfrac_le : ((table1FlatParams.Nc : ℝ) + 1) /
        (2 * ((table1FlatParams.L + table1FlatParams.Nc : ℕ) : ℝ)) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      have : (table1FlatParams.Nc : ℝ) + 1 ≤ ((table1FlatParams.L + table1FlatParams.Nc : ℕ) : ℝ) :=
        by push_cast; linarith [show (1 : ℝ) ≤ table1FlatParams.L from
          by exact_mod_cast table1FlatParams.hL]
      linarith
    have hT_ge : (5 : ℝ) ≤ ((Tp + 1 + (l : ℕ) / S : ℕ) : ℝ) := by
      exact_mod_cast (show 5 ≤ Tp + 1 + (l : ℕ) / S from by dsimp [Tp]; exact Nat.le_add_right 5 _)
    have hT_le : ((Tp + 1 + (l : ℕ) / S : ℕ) : ℝ) ≤ 25 := by
      exact_mod_cast (show Tp + 1 + (l : ℕ) / S ≤ 25 from
        by dsimp [Tp]; exact Nat.add_le_add_left (Nat.le_of_lt_succ hk_lt) 5)
    rw [hθ_eq]; constructor <;> nlinarith [Real.pi_pos]
  have hS_pos : 0 < S := table1FlatParams.hS
  let l0 : Fin Lc := ⟨0, by dsimp [Lc]; positivity⟩
  let l1 : Fin Lc := ⟨S, by dsimp [Lc]; exact lt_mul_of_one_lt_right hS_pos (by norm_num)⟩
  have hu_ne : u l0 ≠ u l1 := by
    intro heq
    have hsin : Real.sin (θ l0) = Real.sin (θ l1) := by
      simpa [hu_exp l0, hu_exp l1, Complex.exp_ofReal_mul_I_im] using congrArg Complex.im heq
    have hθ_eq : θ l0 = θ l1 := Real.strictMonoOn_sin.injOn
      (Set.Ioo_subset_Icc_self (hθ_range l0)) (Set.Ioo_subset_Icc_self (hθ_range l1)) hsin
    have hdiff : θ l0 - θ l1 =
        2 * Real.pi * εErr * (table1FlatParams.L + table1FlatParams.Nc : ℝ) /
          table1FlatParams.Nc := by
      simp only [θ, l0, l1, Nat.div_eq_of_lt hS_pos, Nat.div_self hS_pos]
      push_cast; ring
    have hε : 0 < εErr := by simp only [εErr]; positivity
    have hpos : 0 < θ l0 - θ l1 := by rw [hdiff]; positivity
    linarith
  have hlt_metric :
      ‖bpskRotationMetric (sHat (0, εErr))‖ < ‖bpskRotationMetric (sHat (0, 0))‖ := by
    rw [hs00, hs0err]
    exact bpskRotationMetric_lt_of_phase_dispersion b (fun l ↦ by dsimp [b]; split_ifs <;> norm_num)
      u (fun l ↦ by rw [norm_inv, norm_flatGridPhase_eq_one, inv_one])
      (fun l ↦ by
        rw [hu_exp l, Complex.exp_ofReal_mul_I_re]
        exact Real.cos_pos_of_mem_Ioo (hθ_range l))
      ⟨l0, l1, hu_ne⟩
  refine ⟨hesop, congrArg Prod.fst hstep, hsic0, hwood, hlt_metric, ?_⟩
  refine constellationOffsetRefine_eq_of_strict_lt cands _ sHat (by simp [cands])
    fun τε hmem hne ↦ ?_
  simp only [cands, Finset.mem_insert, Finset.mem_singleton] at hmem
  rcases hmem with rfl | rfl
  · exact absurd rfl hne
  · exact hlt_metric

end Papers.arxiv_2405_11883
