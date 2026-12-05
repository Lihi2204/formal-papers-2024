module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yiping Zuo, Jiajia Guo, Biyun Sheng, Chen
   Dai, Fu Xiao, Shi Jin, "Fluid Antenna for Mobile Edge Computing", arXiv:2403.11806 (v1),
   https://arxiv.org/abs/2403.11806v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose

import Mathlib.Analysis.Complex.Trigonometric

/-!
# Fluid Antenna MEC System Model

Formalizes Section 2 (`sec:SystemModel`) of `arXiv:2403.11806v1` ("Fluid Antenna for Mobile Edge
Computing", `MA_MEC.tex`), including the two-dimensional movable antenna domain, the far-field
field-response channel model, the uplink received signal and rate formulas, and the mixed
federated-learning computation offloading latency model, proved under standard Lean axioms.

## Main declarations

- `rectDomain`, `boxDomain`: local two-dimensional movement regions for fluid antennas.
- `ChannelPaths`, `phaseDiff`, `fieldResponseVec`, `fieldResponseMatrix`, `channelVector`,
  `channelMatrix`: far-field multipath field-response channel (`ChannelVector_hn`).
- `receivedSignal`, `zfCombinerVec`, `literalSinrRate`, `multiUserSinrRate`, `zfRate`: uplink
  signal (`ReceivedSignal_y`), zero-forcing combining (`equ:wn_zf`), and uplink rate equations
  (`equ:TransmissionRate_Rn`, `equ:TransmissionRate_Rn_v2`).
- `UserTask`, `MECServer`, `localLatency`, `uploadLatency`, `offloadLatency`, `mecExecLatency`,
  `userLatency`, `totalLatency`: offloading latency model (`equ:Tn_v2`).
- `literalSinrRate_eq_zfRate_of_singleUser`, `multiUserSinrRate_eq_zfRate_of_zfMatrix`,
  `literalSinrRate_lt_zfRate_of_twoUsers`: exact conditions relating eqs. (3)-(5).

## Source correspondence

- `MA_MEC.tex:63-85` (`sec:SystemModel`, `subsec:CommunicationModel`, `fig:SystemModel`,
  `ReceivedSignal_y`, `ChannelVector_hn`).
- `MA_MEC.tex:87-113` (`subsec:ComputationOffloadingModel`, `equ:TransmissionRate_Rn`,
  `equ:wn_zf`, `equ:TransmissionRate_Rn_v2`, `equ:Tn_v2`).

## Formalization Notes

- For `N ≥ 2`, substituting the per-user normalized combiner (`equ:wn_zf`) into the literal SINR
  expression (`equ:TransmissionRate_Rn`) leaves nonzero interference `∑_{k ≠ n} p_k` and is
  strictly smaller than (`equ:TransmissionRate_Rn_v2`); see `literalSinrRate_lt_zfRate_of_twoUsers`
  and the repair `multiUserSinrRate_eq_zfRate_of_zfMatrix` under `Wᴴ * H = 1`.
-/

public section

namespace Papers.arxiv_2403_11806

open Matrix
open scoped ComplexConjugate InnerProductSpace

/-! ### Antenna Domain and Field-Response Channel (`sec:SystemModel`) -/

/-- General rectangular two-dimensional antenna movement domain
`[xMin, xMax] × [yMin, yMax]`. -/
def boxDomain (xMin xMax yMin yMax : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {d | xMin ≤ d 0 ∧ d 0 ≤ xMax ∧ yMin ≤ d 1 ∧ d 1 ≤ yMax}

theorem boxDomain_def (xMin xMax yMin yMax : ℝ) :
    boxDomain xMin xMax yMin yMax =
      {d | xMin ≤ d 0 ∧ d 0 ≤ xMax ∧ yMin ≤ d 1 ∧ d 1 ≤ yMax} := by
  rfl

@[simp]
theorem mem_boxDomain {xMin xMax yMin yMax : ℝ} {d : EuclideanSpace ℝ (Fin 2)} :
    d ∈ boxDomain xMin xMax yMin yMax ↔
      xMin ≤ d 0 ∧ d 0 ≤ xMax ∧ yMin ≤ d 1 ∧ d 1 ≤ yMax := by
  rfl

/-- Square symmetric local movement region `[-A, A] × [-A, A]` in `EuclideanSpace ℝ (Fin 2)`. -/
def rectDomain (A : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {d | |d 0| ≤ A ∧ |d 1| ≤ A}

theorem rectDomain_def (A : ℝ) :
    rectDomain A = {d | |d 0| ≤ A ∧ |d 1| ≤ A} := by
  rfl

@[simp]
theorem mem_rectDomain {A : ℝ} {d : EuclideanSpace ℝ (Fin 2)} :
    d ∈ rectDomain A ↔ |d 0| ≤ A ∧ |d 1| ≤ A := by
  rfl

/-- Expresses the symmetric square region `rectDomain A` as `boxDomain (-A) A (-A) A`. -/
theorem rectDomain_eq_boxDomain (A : ℝ) :
    rectDomain A = boxDomain (-A) A (-A) A := by
  ext d
  simp [abs_le, and_assoc]

/-- Multipath angles of arrival (`θ_{n,l}`, `φ_{n,l}`) and path-response vector `G_n` for a
single user with `L` receive paths. -/
@[ext]
structure ChannelPaths (L : ℕ) where
  /-- Elevation angles of arrival `θ_{n,l}`. -/
  elevAoA : Fin L → ℝ
  /-- Azimuth angles of arrival `φ_{n,l}`. -/
  azimAoA : Fin L → ℝ
  /-- Complex path-response coefficients `G_n ∈ ℂ^L` to the reference point. -/
  pathResponse : EuclideanSpace ℂ (Fin L)

/-- Signal propagation path-length difference `ρ_{n,l}(d_m)` relative to the origin
`d₀ = [0, 0]ᵀ`: `x_m sin θ_{n,l} cos φ_{n,l} + y_m cos θ_{n,l}`. -/
noncomputable def phaseDiff (θ φ : ℝ) (d : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  d 0 * Real.sin θ * Real.cos φ + d 1 * Real.cos θ

theorem phaseDiff_def (θ φ : ℝ) (d : EuclideanSpace ℝ (Fin 2)) :
    phaseDiff θ φ d = d 0 * Real.sin θ * Real.cos φ + d 1 * Real.cos θ := by
  rfl

@[simp]
theorem phaseDiff_zero (θ φ : ℝ) : phaseDiff θ φ 0 = 0 := by
  simp [phaseDiff]

/-- Receive field-response vector `f_n(d_m) ∈ ℂ^L` at antenna position `d_m` for carrier
wavelength `λ`: entry `l` is `exp(j (2π / λ) ρ_{n,l}(d_m))`. -/
noncomputable def fieldResponseVec {L : ℕ} (lam : ℝ) (ch : ChannelPaths L)
    (d : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℂ (Fin L) :=
  (WithLp.equiv 2 (Fin L → ℂ)).symm fun l ↦
    Complex.exp ((((2 * Real.pi / lam) *
      phaseDiff (ch.elevAoA l) (ch.azimAoA l) d : ℝ) : ℂ) * Complex.I)

@[simp]
theorem fieldResponseVec_apply {L : ℕ} (lam : ℝ) (ch : ChannelPaths L)
    (d : EuclideanSpace ℝ (Fin 2)) (l : Fin L) :
    fieldResponseVec lam ch d l =
      Complex.exp ((((2 * Real.pi / lam) *
        phaseDiff (ch.elevAoA l) (ch.azimAoA l) d : ℝ) : ℂ) * Complex.I) := by
  rfl

/-- Each entry of the receive field-response vector has unit modulus. -/
theorem norm_fieldResponseVec_apply {L : ℕ} (lam : ℝ) (ch : ChannelPaths L)
    (d : EuclideanSpace ℝ (Fin 2)) (l : Fin L) :
    ‖fieldResponseVec lam ch d l‖ = 1 := by
  rw [fieldResponseVec_apply, Complex.norm_exp_ofReal_mul_I]

/-- Field-response matrix `F_n(d) ∈ ℂ^{L × M}` whose columns are `f_n(d_m)`. -/
noncomputable def fieldResponseMatrix {L M : ℕ} (lam : ℝ) (ch : ChannelPaths L)
    (d : Fin M → EuclideanSpace ℝ (Fin 2)) : Matrix (Fin L) (Fin M) ℂ :=
  Matrix.of fun l m ↦ fieldResponseVec lam ch (d m) l

@[simp]
theorem fieldResponseMatrix_apply {L M : ℕ} (lam : ℝ) (ch : ChannelPaths L)
    (d : Fin M → EuclideanSpace ℝ (Fin 2)) (l : Fin L) (m : Fin M) :
    fieldResponseMatrix lam ch d l m = fieldResponseVec lam ch (d m) l := by
  rfl

/-- Uplink channel vector `h_n(d) = F_n(d)^H G_n ∈ ℂ^M` (`ChannelVector_hn`). -/
noncomputable def channelVector {L M : ℕ} (lam : ℝ) (ch : ChannelPaths L)
    (d : Fin M → EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℂ (Fin M) :=
  (WithLp.equiv 2 (Fin M → ℂ)).symm
    ((fieldResponseMatrix lam ch d)ᴴ *ᵥ ch.pathResponse.ofLp)

@[simp]
theorem channelVector_apply {L M : ℕ} (lam : ℝ) (ch : ChannelPaths L)
    (d : Fin M → EuclideanSpace ℝ (Fin 2)) (m : Fin M) :
    channelVector lam ch d m =
      ∑ l : Fin L, star (fieldResponseVec lam ch (d m) l) * ch.pathResponse l := by
  simp [channelVector, Matrix.mulVec, dotProduct]

/-- Multiple-access channel matrix `H(d) = [h₁(d), ..., h_N(d)] ∈ ℂ^{M × N}`. -/
noncomputable def channelMatrix {N M : ℕ} (lam : ℝ) (L : Fin N → ℕ)
    (ch : ∀ n, ChannelPaths (L n))
    (d : Fin M → EuclideanSpace ℝ (Fin 2)) : Matrix (Fin M) (Fin N) ℂ :=
  Matrix.of fun m n ↦ channelVector lam (ch n) d m

@[simp]
theorem channelMatrix_apply {N M : ℕ} (lam : ℝ) (L : Fin N → ℕ)
    (ch : ∀ n, ChannelPaths (L n))
    (d : Fin M → EuclideanSpace ℝ (Fin 2)) (m : Fin M) (n : Fin N) :
    channelMatrix lam L ch d m n = channelVector lam (ch n) d m := by
  rfl

/-- Column `j` of an `M × N` complex matrix viewed in `EuclideanSpace ℂ (Fin M)`. -/
def matrixCol {M N : ℕ} (A : Matrix (Fin M) (Fin N) ℂ) (j : Fin N) :
    EuclideanSpace ℂ (Fin M) :=
  (WithLp.equiv 2 (Fin M → ℂ)).symm fun m ↦ A m j

@[simp]
theorem matrixCol_apply {M N : ℕ} (A : Matrix (Fin M) (Fin N) ℂ) (j : Fin N) (m : Fin M) :
    matrixCol A j m = A m j := by
  rfl

@[simp]
theorem matrixCol_channelMatrix {N M : ℕ} (lam : ℝ) (L : Fin N → ℕ)
    (ch : ∀ n, ChannelPaths (L n)) (d : Fin M → EuclideanSpace ℝ (Fin 2)) (n : Fin N) :
    matrixCol (channelMatrix lam L ch d) n = channelVector lam (ch n) d := by
  ext m
  simp

/-- Uplink received signal `y = W^H H P^{1/2} s + W^H n ∈ ℂ^N` (`ReceivedSignal_y`). -/
noncomputable def receivedSignal {M N : ℕ} (W H : Matrix (Fin M) (Fin N) ℂ)
    (p : Fin N → ℝ) (s : Fin N → ℂ) (noise : Fin M → ℂ) : Fin N → ℂ :=
  Wᴴ *ᵥ (H *ᵥ (fun n ↦ ((Real.sqrt (p n) : ℝ) : ℂ) * s n)) + Wᴴ *ᵥ noise

theorem receivedSignal_def {M N : ℕ} (W H : Matrix (Fin M) (Fin N) ℂ)
    (p : Fin N → ℝ) (s : Fin N → ℂ) (noise : Fin M → ℂ) :
    receivedSignal W H p s noise =
      Wᴴ *ᵥ (H *ᵥ (fun n ↦ ((Real.sqrt (p n) : ℝ) : ℂ) * s n)) + Wᴴ *ᵥ noise := by
  rfl

/-! ### Zero-Forcing Combining and Transmission Rate (`equ:TransmissionRate_Rn`--`v2`) -/

/-- Per-user normalized combiner `w_n = h_n (h_n^H h_n)^{-1}` from `equ:wn_zf`. -/
noncomputable def zfCombinerVec {M : ℕ} (h : EuclideanSpace ℂ (Fin M)) :
    EuclideanSpace ℂ (Fin M) :=
  (((‖h‖ ^ 2 : ℝ) : ℂ)⁻¹) • h

theorem zfCombinerVec_def {M : ℕ} (h : EuclideanSpace ℂ (Fin M)) :
    zfCombinerVec h = (((‖h‖ ^ 2 : ℝ) : ℂ)⁻¹) • h := by
  rfl

@[simp]
theorem zfCombinerVec_apply {M : ℕ} (h : EuclideanSpace ℂ (Fin M)) (m : Fin M) :
    zfCombinerVec h m = (((‖h‖ ^ 2 : ℝ) : ℂ)⁻¹) * h m := by
  rfl

/-- Squared Euclidean norm of the normalized zero-forcing combiner `‖w_n‖² = ‖h_n‖⁻²`. -/
theorem norm_sq_zfCombinerVec {M : ℕ} {h : EuclideanSpace ℂ (Fin M)} (hh : h ≠ 0) :
    ‖zfCombinerVec h‖ ^ 2 = (‖h‖ ^ 2)⁻¹ := by
  have hnorm : ‖h‖ ≠ 0 := norm_ne_zero_iff.mpr hh
  have hsq : ‖h‖ ^ 2 ≠ 0 := pow_ne_zero 2 hnorm
  rw [zfCombinerVec_def, norm_smul, norm_inv, Complex.norm_real,
    Real.norm_of_nonneg (sq_nonneg _), mul_pow, inv_pow]
  field_simp [hsq]

/-- The zero-forcing combiner of a nonzero channel vector is nonzero. -/
theorem zfCombinerVec_ne_zero {M : ℕ} {h : EuclideanSpace ℂ (Fin M)} (hh : h ≠ 0) :
    zfCombinerVec h ≠ 0 := by
  intro hz
  have hsq := norm_sq_zfCombinerVec hh
  rw [hz, norm_zero, zero_pow two_ne_zero] at hsq
  have hpos : 0 < (‖h‖ ^ 2)⁻¹ := inv_pos.mpr (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hh))
  linarith

/-- Inner product normalization `⟨w_n, h_n⟩ = 1` for the per-user combiner `equ:wn_zf`. -/
theorem inner_zfCombinerVec_self {M : ℕ} {h : EuclideanSpace ℂ (Fin M)} (hh : h ≠ 0) :
    ⟪zfCombinerVec h, h⟫_ℂ = 1 := by
  have hnorm : ‖h‖ ≠ 0 := norm_ne_zero_iff.mpr hh
  have hsq : (‖h‖ ^ 2 : ℂ) ≠ 0 := by
    exact_mod_cast pow_ne_zero 2 hnorm
  rw [zfCombinerVec_def, inner_smul_left]
  have hre : ⟪h, h⟫_ℂ = ((‖h‖ ^ 2 : ℝ) : ℂ) := by
    simp [inner_self_eq_norm_sq_to_K]
  rw [hre, starRingEnd_apply, star_inv₀, Complex.star_def, Complex.conj_ofReal]
  field_simp [hsq]

/-- Matrix formed from the column vectors `w_n`. -/
def combinerMatrix {M N : ℕ} (w : Fin N → EuclideanSpace ℂ (Fin M)) :
    Matrix (Fin M) (Fin N) ℂ :=
  Matrix.of fun m n ↦ w n m

@[simp]
theorem combinerMatrix_apply {M N : ℕ} (w : Fin N → EuclideanSpace ℂ (Fin M))
    (m : Fin M) (n : Fin N) :
    combinerMatrix w m n = w n m := by
  rfl

@[simp]
theorem matrixCol_combinerMatrix {M N : ℕ} (w : Fin N → EuclideanSpace ℂ (Fin M)) (n : Fin N) :
    matrixCol (combinerMatrix w) n = w n := by
  ext m
  simp

/-- Literal expression for `R_n` from `equ:TransmissionRate_Rn`, retaining `w_k^H h_k` in the
interference sum. -/
noncomputable def literalSinrRate {M N : ℕ} (W H : Matrix (Fin M) (Fin N) ℂ)
    (p : Fin N → ℝ) (sigmaSq : ℝ) (n : Fin N) : ℝ :=
  Real.logb 2 (1 + (‖(Wᴴ * H) n n‖ ^ 2 * p n) /
    ((∑ k ∈ Finset.univ.erase n, ‖(Wᴴ * H) k k‖ ^ 2 * p k) +
      ‖matrixCol W n‖ ^ 2 * sigmaSq))

/-- Standard multi-user SINR rate using `w_n^H h_k` in the interference sum. -/
noncomputable def multiUserSinrRate {M N : ℕ} (W H : Matrix (Fin M) (Fin N) ℂ)
    (p : Fin N → ℝ) (sigmaSq : ℝ) (n : Fin N) : ℝ :=
  Real.logb 2 (1 + (‖(Wᴴ * H) n n‖ ^ 2 * p n) /
    ((∑ k ∈ Finset.univ.erase n, ‖(Wᴴ * H) n k‖ ^ 2 * p k) +
      ‖matrixCol W n‖ ^ 2 * sigmaSq))

/-- Zero-forcing simplified transmission rate `R_n` from `equ:TransmissionRate_Rn_v2`. -/
noncomputable def zfRate {M : ℕ} (w : EuclideanSpace ℂ (Fin M)) (p sigmaSq : ℝ) : ℝ :=
  Real.logb 2 (1 + p / (‖w‖ ^ 2 * sigmaSq))

theorem zfRate_def {M : ℕ} (w : EuclideanSpace ℂ (Fin M)) (p sigmaSq : ℝ) :
    zfRate w p sigmaSq = Real.logb 2 (1 + p / (‖w‖ ^ 2 * sigmaSq)) := by
  rfl

/-- Evaluates `zfRate` on the normalized combiner `w_n = h_n / ‖h_n‖²` as
`log₂(1 + p ‖h‖² / σ²)`. -/
theorem zfRate_zfCombinerVec {M : ℕ} {h : EuclideanSpace ℂ (Fin M)} (hh : h ≠ 0)
    (p sigmaSq : ℝ) :
    zfRate (zfCombinerVec h) p sigmaSq = Real.logb 2 (1 + p * ‖h‖ ^ 2 / sigmaSq) := by
  rw [zfRate_def, norm_sq_zfCombinerVec hh]
  congr 2
  field_simp

/-- Positivity of the zero-forcing transmission rate for nonzero combiners and positive power and
noise. -/
theorem zfRate_pos {M : ℕ} {w : EuclideanSpace ℂ (Fin M)} (hw : w ≠ 0)
    {p sigmaSq : ℝ} (hp : 0 < p) (hσ : 0 < sigmaSq) :
    0 < zfRate w p sigmaSq := by
  have hw2 : 0 < ‖w‖ ^ 2 := sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hw)
  have hden : 0 < ‖w‖ ^ 2 * sigmaSq := mul_pos hw2 hσ
  have hratio : 0 < p / (‖w‖ ^ 2 * sigmaSq) := div_pos hp hden
  exact Real.logb_pos one_lt_two (by linarith)

private lemma mul_combinerMatrix_apply_eq_inner {M N : ℕ}
    (w h : Fin N → EuclideanSpace ℂ (Fin M)) (i j : Fin N) :
    ((combinerMatrix w)ᴴ * combinerMatrix h) i j = ⟪w i, h j⟫_ℂ := by
  rw [Matrix.mul_apply, EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [Matrix.conjTranspose_apply, combinerMatrix_apply, combinerMatrix_apply]
  change star (w i m) * h j m = h j m * star (w i m)
  exact mul_comm _ _

/-- For `N = 1`, substituting `equ:wn_zf` into `equ:TransmissionRate_Rn` yields
`equ:TransmissionRate_Rn_v2`. -/
theorem literalSinrRate_eq_zfRate_of_singleUser {M : ℕ}
    (h : EuclideanSpace ℂ (Fin M)) (hh : h ≠ 0) (p : Fin 1 → ℝ) (sigmaSq : ℝ) :
    literalSinrRate (combinerMatrix (fun _ ↦ zfCombinerVec h))
      (combinerMatrix (fun _ ↦ h)) p sigmaSq 0 =
      zfRate (zfCombinerVec h) (p 0) sigmaSq := by
  have h00 : ((combinerMatrix (fun _ : Fin 1 ↦ zfCombinerVec h))ᴴ *
      combinerMatrix (fun _ : Fin 1 ↦ h)) 0 0 = 1 := by
    rw [mul_combinerMatrix_apply_eq_inner, inner_zfCombinerVec_self hh]
  simp [literalSinrRate, zfRate, h00]

/-- For arbitrary `N`, a matrix zero-forcing combiner `W` satisfying `Wᴴ * H = 1` reduces the
multi-user SINR rate to `equ:TransmissionRate_Rn_v2`. -/
theorem multiUserSinrRate_eq_zfRate_of_zfMatrix {M N : ℕ}
    {W H : Matrix (Fin M) (Fin N) ℂ} (hZF : Wᴴ * H = 1)
    (p : Fin N → ℝ) (sigmaSq : ℝ) (n : Fin N) :
    multiUserSinrRate W H p sigmaSq n = zfRate (matrixCol W n) (p n) sigmaSq := by
  have hsum : ∑ k ∈ Finset.univ.erase n, ‖(Wᴴ * H) n k‖ ^ 2 * p k = 0 := by
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    have hne : n ≠ k := (Finset.ne_of_mem_erase hk).symm
    rw [hZF, Matrix.one_apply_ne hne]
    simp
  rw [multiUserSinrRate, hsum, zero_add, hZF, Matrix.one_apply_eq]
  simp [zfRate]

/-- For `N ≥ 2` with positive user powers and nonzero channels, substituting the per-user vectors
`equ:wn_zf` into the literal expression `equ:TransmissionRate_Rn` produces a rate strictly smaller
than `equ:TransmissionRate_Rn_v2`. -/
theorem literalSinrRate_lt_zfRate_of_twoUsers {M N : ℕ} (hN : 2 ≤ N)
    (h : Fin N → EuclideanSpace ℂ (Fin M)) (hh : ∀ n, h n ≠ 0)
    (p : Fin N → ℝ) (hp : ∀ n, 0 < p n) {sigmaSq : ℝ} (hσ : 0 < sigmaSq) (n : Fin N) :
    literalSinrRate (combinerMatrix (fun k ↦ zfCombinerVec (h k)))
      (combinerMatrix h) p sigmaSq n <
      zfRate (zfCombinerVec (h n)) (p n) sigmaSq := by
  let W := combinerMatrix (fun k ↦ zfCombinerVec (h k))
  let H := combinerMatrix h
  have hdiag : ∀ k : Fin N, (Wᴴ * H) k k = 1 := by
    intro k
    rw [show (Wᴴ * H) k k = ⟪zfCombinerVec (h k), h k⟫_ℂ from
      mul_combinerMatrix_apply_eq_inner _ _ k k, inner_zfCombinerVec_self (hh k)]
  have hex : ∃ k : Fin N, k ∈ Finset.univ.erase n := by
    have hcard : 1 < (Finset.univ : Finset (Fin N)).card := by
      simpa using Nat.lt_of_lt_of_le Nat.one_lt_two hN
    have herase : 0 < (Finset.univ.erase n).card := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ n), Finset.card_univ, Fintype.card_fin]
      omega
    exact Finset.card_pos.mp herase
  obtain ⟨k₀, hk₀⟩ := hex
  have hinterPos : 0 < ∑ k ∈ Finset.univ.erase n, ‖(Wᴴ * H) k k‖ ^ 2 * p k := by
    refine Finset.sum_pos' (fun k _ ↦ ?_) ⟨k₀, hk₀, ?_⟩
    · rw [hdiag k]
      simpa using (hp k).le
    · rw [hdiag k₀]
      simpa using hp k₀
  have hwnPos : 0 < ‖zfCombinerVec (h n)‖ ^ 2 * sigmaSq :=
    mul_pos (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr (zfCombinerVec_ne_zero (hh n)))) hσ
  have hdenLt : ‖zfCombinerVec (h n)‖ ^ 2 * sigmaSq <
      (∑ k ∈ Finset.univ.erase n, ‖(Wᴴ * H) k k‖ ^ 2 * p k) +
        ‖zfCombinerVec (h n)‖ ^ 2 * sigmaSq := by linarith
  have hnumPos : 0 < p n := hp n
  have hdenSumPos : 0 < (∑ k ∈ Finset.univ.erase n, ‖(Wᴴ * H) k k‖ ^ 2 * p k) +
      ‖matrixCol W n‖ ^ 2 * sigmaSq := by
    rw [show matrixCol W n = zfCombinerVec (h n) from matrixCol_combinerMatrix _ n]
    linarith
  have harg1 : 0 < 1 + (‖(Wᴴ * H) n n‖ ^ 2 * p n) /
      ((∑ k ∈ Finset.univ.erase n, ‖(Wᴴ * H) k k‖ ^ 2 * p k) +
        ‖matrixCol W n‖ ^ 2 * sigmaSq) := by
    rw [hdiag n, norm_one, one_pow, one_mul]
    exact add_pos zero_lt_one (div_pos hnumPos hdenSumPos)
  have hargLt : 1 + (‖(Wᴴ * H) n n‖ ^ 2 * p n) /
      ((∑ k ∈ Finset.univ.erase n, ‖(Wᴴ * H) k k‖ ^ 2 * p k) +
        ‖matrixCol W n‖ ^ 2 * sigmaSq) <
      1 + p n / (‖zfCombinerVec (h n)‖ ^ 2 * sigmaSq) := by
    rw [hdiag n, show matrixCol W n = zfCombinerVec (h n) from matrixCol_combinerMatrix _ n]
    simp only [norm_one, one_pow, one_mul]
    linarith [div_lt_div_of_pos_left hnumPos hwnPos hdenLt]
  exact Real.logb_lt_logb one_lt_two harg1 hargLt

/-! ### Federated Learning Offloading Latency (`subsec:ComputationOffloadingModel`) -/

/-- Local computation and transmission parameters of a single mobile user `n`. -/
@[ext]
structure UserTask where
  /-- CPU cycles `C_n` required per data sample on user `n`. -/
  cyclesPerSample : ℝ
  /-- Total dataset size `D_n` of user `n`. -/
  dataSize : ℝ
  /-- Local mini-batch size ratio `ε_n ∈ (0, 1]`. -/
  miniBatchRatio : ℝ
  /-- Number of local SGD iterations `ι_n`. -/
  sgdIters : ℕ
  /-- Local CPU frequency `f_n^{loc}`. -/
  localCpuFreq : ℝ
  /-- Uplink transmit power `p_n`. -/
  txPower : ℝ
  /-- Maximum tolerable latency `T̄_n` in constraint `C5`. -/
  maxLatency : ℝ

/-- Strict physical positivity conditions on `UserTask`. -/
def UserTask.IsPositive (u : UserTask) : Prop :=
  0 < u.cyclesPerSample ∧ 0 < u.dataSize ∧ 0 < u.miniBatchRatio ∧ u.miniBatchRatio ≤ 1 ∧
    0 < u.sgdIters ∧ 0 < u.localCpuFreq ∧ 0 < u.txPower ∧ 0 < u.maxLatency

theorem UserTask.isPositive_iff (u : UserTask) :
    u.IsPositive ↔
      0 < u.cyclesPerSample ∧ 0 < u.dataSize ∧ 0 < u.miniBatchRatio ∧ u.miniBatchRatio ≤ 1 ∧
        0 < u.sgdIters ∧ 0 < u.localCpuFreq ∧ 0 < u.txPower ∧ 0 < u.maxLatency := by
  rfl

/-- MEC server computation and model-size parameters. -/
@[ext]
structure MECServer where
  /-- CPU cycles `C_M` required per data sample on the MEC server. -/
  cyclesPerSample : ℝ
  /-- Server mini-batch size ratio `ε_M ∈ (0, 1]`. -/
  miniBatchRatio : ℝ
  /-- Number of server SGD iterations `ι_M`. -/
  sgdIters : ℕ
  /-- Maximum total MEC CPU frequency budget `f̄_M`. -/
  maxCpuFreq : ℝ
  /-- Constant ratio `v` relating model parameter size `V_n = v D_n` to dataset size. -/
  paramRatio : ℝ

/-- Strict physical positivity conditions on `MECServer`. -/
def MECServer.IsPositive (srv : MECServer) : Prop :=
  0 < srv.cyclesPerSample ∧ 0 < srv.miniBatchRatio ∧ srv.miniBatchRatio ≤ 1 ∧
    0 < srv.sgdIters ∧ 0 < srv.maxCpuFreq ∧ 0 < srv.paramRatio

theorem MECServer.isPositive_iff (srv : MECServer) :
    srv.IsPositive ↔
      0 < srv.cyclesPerSample ∧ 0 < srv.miniBatchRatio ∧ srv.miniBatchRatio ≤ 1 ∧
        0 < srv.sgdIters ∧ 0 < srv.maxCpuFreq ∧ 0 < srv.paramRatio := by
  rfl

/-- Local SGD training latency `T_n^{loc} = C_n D_n ε_n ι_n / f_n^{loc}`. -/
noncomputable def localLatency (u : UserTask) : ℝ :=
  u.cyclesPerSample * u.dataSize * u.miniBatchRatio * (u.sgdIters : ℝ) / u.localCpuFreq

theorem localLatency_def (u : UserTask) :
    localLatency u =
      u.cyclesPerSample * u.dataSize * u.miniBatchRatio * (u.sgdIters : ℝ) / u.localCpuFreq := by
  rfl

/-- Local model parameter size `V_n = v D_n`. -/
noncomputable def uploadModelSize (v : ℝ) (u : UserTask) : ℝ := v * u.dataSize

theorem uploadModelSize_def (v : ℝ) (u : UserTask) :
    uploadModelSize v u = v * u.dataSize := by
  rfl

/-- Uplink model parameter upload latency `T_n^{up} = V_n / R_n`. -/
noncomputable def uploadLatency (v R : ℝ) (u : UserTask) : ℝ := uploadModelSize v u / R

theorem uploadLatency_def (v R : ℝ) (u : UserTask) :
    uploadLatency v R u = uploadModelSize v u / R := by
  rfl

/-- Uplink dataset offloading latency `T_n^{off} = D_n / R_n`. -/
noncomputable def offloadLatency (R : ℝ) (u : UserTask) : ℝ := u.dataSize / R

theorem offloadLatency_def (R : ℝ) (u : UserTask) :
    offloadLatency R u = u.dataSize / R := by
  rfl

/-- MEC server execution latency `T_n^{exe} = C_M D_n ε_M ι_M / f_n^M`. -/
noncomputable def mecExecLatency (srv : MECServer) (u : UserTask) (fM : ℝ) : ℝ :=
  srv.cyclesPerSample * u.dataSize * srv.miniBatchRatio * (srv.sgdIters : ℝ) / fM

theorem mecExecLatency_def (srv : MECServer) (u : UserTask) (fM : ℝ) :
    mecExecLatency srv u fM =
      srv.cyclesPerSample * u.dataSize * srv.miniBatchRatio * (srv.sgdIters : ℝ) / fM := by
  rfl

/-- Mixed training latency `T_n` of user `n` from `equ:Tn_v2`. -/
noncomputable def userLatency (srv : MECServer) (u : UserTask) (R β fM : ℝ) : ℝ :=
  (1 - β) * (localLatency u + uploadLatency srv.paramRatio R u) +
    β * (offloadLatency R u + mecExecLatency srv u fM)

theorem userLatency_def (srv : MECServer) (u : UserTask) (R β fM : ℝ) :
    userLatency srv u R β fM =
      (1 - β) * (localLatency u + uploadLatency srv.paramRatio R u) +
        β * (offloadLatency R u + mecExecLatency srv u fM) := by
  rfl

@[simp]
theorem userLatency_zero (srv : MECServer) (u : UserTask) (R fM : ℝ) :
    userLatency srv u R 0 fM = localLatency u + uploadLatency srv.paramRatio R u := by
  simp [userLatency]

@[simp]
theorem userLatency_one (srv : MECServer) (u : UserTask) (R fM : ℝ) :
    userLatency srv u R 1 fM = offloadLatency R u + mecExecLatency srv u fM := by
  simp [userLatency]

/-- Sum latency `T = ∑_{n ∈ N} T_n` over all users. -/
noncomputable def totalLatency {N : ℕ} (srv : MECServer) (u : Fin N → UserTask)
    (R β fM : Fin N → ℝ) : ℝ :=
  ∑ n : Fin N, userLatency srv (u n) (R n) (β n) (fM n)

theorem totalLatency_def {N : ℕ} (srv : MECServer) (u : Fin N → UserTask)
    (R β fM : Fin N → ℝ) :
    totalLatency srv u R β fM =
      ∑ n : Fin N, userLatency srv (u n) (R n) (β n) (fM n) := by
  rfl

/-- Positivity of mixed training latency `T_n` under strictly positive task, server, rate,
and CPU frequency parameters. -/
theorem userLatency_pos {srv : MECServer} {u : UserTask}
    (hsrv : srv.IsPositive) (hu : u.IsPositive)
    {R β fM : ℝ} (hR : 0 < R) (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (hf : 0 < fM) :
    0 < userLatency srv u R β fM := by
  rcases hsrv with ⟨hCM, hεM, -, hιM, -, hv⟩
  rcases hu with ⟨hCn, hDn, hεn, -, hιn, hfloc, -, -⟩
  have hιnR : (0 : ℝ) < (u.sgdIters : ℝ) := Nat.cast_pos.mpr hιn
  have hιMR : (0 : ℝ) < (srv.sgdIters : ℝ) := Nat.cast_pos.mpr hιM
  have hLoc : 0 < localLatency u :=
    div_pos (mul_pos (mul_pos (mul_pos hCn hDn) hεn) hιnR) hfloc
  have hUp : 0 < uploadLatency srv.paramRatio R u :=
    div_pos (mul_pos hv hDn) hR
  have hOff : 0 < offloadLatency R u := div_pos hDn hR
  have hExe : 0 < mecExecLatency srv u fM :=
    div_pos (mul_pos (mul_pos (mul_pos hCM hDn) hεM) hιMR) hf
  have hA : 0 < localLatency u + uploadLatency srv.paramRatio R u := add_pos hLoc hUp
  have hB : 0 < offloadLatency R u + mecExecLatency srv u fM := add_pos hOff hExe
  rw [userLatency_def]
  rcases eq_or_lt_of_le hβ0 with rfl | hβpos
  · simp [hA]
  · have h1 : 0 ≤ (1 - β) * (localLatency u + uploadLatency srv.paramRatio R u) :=
      mul_nonneg (sub_nonneg.mpr hβ1) hA.le
    have h2 : 0 < β * (offloadLatency R u + mecExecLatency srv u fM) := mul_pos hβpos hB
    linarith

/-- Positivity of sum latency `T = ∑ n, T_n` when at least one user is present. -/
theorem totalLatency_pos {N : ℕ} (hN : 0 < N) {srv : MECServer} {u : Fin N → UserTask}
    (hsrv : srv.IsPositive) (hu : ∀ n, (u n).IsPositive)
    {R β fM : Fin N → ℝ} (hR : ∀ n, 0 < R n)
    (hβ0 : ∀ n, 0 ≤ β n) (hβ1 : ∀ n, β n ≤ 1) (hf : ∀ n, 0 < fM n) :
    0 < totalLatency srv u R β fM := by
  have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  refine Finset.sum_pos (fun n _ ↦ ?_) Finset.univ_nonempty
  exact userLatency_pos hsrv (hu n) (hR n) (hβ0 n) (hβ1 n) (hf n)

end Papers.arxiv_2403_11806
