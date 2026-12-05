module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anastasios Papazafeiropoulos, Jiancheng An,
   Pandelis Kourtessis, Tharmalingam Ratnarajah, Symeon Chatzinotas, "Achievable Rate
   Optimization for Stacked Intelligent Metasurface-Assisted Holographic MIMO Communications",
   arXiv:2402.16415 (v1), https://arxiv.org/abs/2402.16415. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2402_16415.Gradients

import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Complex.Trigonometric

/-!
# Receive Gradient Counterexample, Block Projections, and Algorithm 1 for SIM-Assisted HMIMO

This module formalizes the Erratum 1 counterexample for the receive gradient formula $\mathrm{C}_k$,
the spectral water-filling and unit-modulus projection operators from Section III.C, and the
projected gradient ascent iterations of Algorithm 1 from Section III.A of Papazafeiropoulos et al.,
*"Achievable Rate Optimization for Stacked Intelligent Metasurface-Assisted Holographic MIMO
Communications"*, arXiv:2402.16415v1.

## Main declarations

- **Erratum 1 witness**: `paperRxCkOne`, `unitSimConfig_rxWirtingerGrad_pos`,
  `unitSimConfig_paperRxCkOne_diag_eq`, `unitSimConfig_not_hasGradientAt_paperRxCkOne`,
  `erratum_rxGrad_paperRxCkOne_counterexample`.
- **Projections & Algorithm 1**: `covProj`, `txPhaseProj`, `rxPhaseProj`, `algoOneStep`,
  `IsAlgoOneSeq`, `isAlgoOneSeq_iff_isThreeBlockProjAscent`.

## Source correspondence & errata

Corresponds to Section III.A–C and Appendix A (Algorithm 1, Lemma 1) of
`StackedMIMOCapacity.tex`. For $N_r \neq N$, the source matrix
$\mathrm{C}_k$ has mismatched inner dimensions, and for $N_r = N, L = K = 1$ on `unitSimConfig`,
`diag(C_1^H)` has negative real part and positive imaginary part whereas `rxWirtingerGrad` is
strictly positive real (`erratum_rxGrad_paperRxCkOne_counterexample`).
-/

@[expose] public section

noncomputable section

open scoped ComplexConjugate ComplexOrder InnerProductSpace Matrix MatrixOrder
open Filter Topology

namespace Papers.arxiv_2402_16415

/-! ### 3. Erratum 1 Disproof for the Receive Gradient Formula `C_k` -/

section ReceiveGradientErratum

/-- Literal `K = 1` formula `C_1 = U^1 * K * Hbar * Q * Pᴴ * Gbarᴴ` from Section III.B and
Appendix A of `arXiv:2402.16415v1` (`0` when `cfg.rxAtoms ≠ cfg.rxAntennas`). -/
def paperRxCkOne (cfg : SimConfig) (G : Matrix (Fin cfg.rxAtoms) (Fin cfg.txAtoms) ℂ)
    (Q : CovSpace cfg) (φ : TxPhaseSpace cfg) (ψ : RxPhaseSpace cfg) :
    Matrix (Fin cfg.rxAntennas) (Fin cfg.rxAtoms) ℂ :=
  if h : cfg.rxAtoms = cfg.rxAntennas then
    Matrix.reindex (Equiv.refl _) (finCongr h) (rxOutputDiffMat cfg) *
      gramKernel cfg G Q φ ψ * normalizedChannel cfg G φ ψ * Q.toMatrix *
      (txSimMat cfg φ)ᴴ * (normalizedHMIMO cfg G)ᴴ
  else 0
/-- Definitional unfolding of `paperRxCkOne`. -/
theorem paperRxCkOne_def (cfg : SimConfig) (G : Matrix (Fin cfg.rxAtoms) (Fin cfg.txAtoms) ℂ)
    (Q : CovSpace cfg) (φ : TxPhaseSpace cfg) (ψ : RxPhaseSpace cfg) :
    paperRxCkOne cfg G Q φ ψ =
      if h : cfg.rxAtoms = cfg.rxAntennas then
        Matrix.reindex (Equiv.refl _) (finCongr h) (rxOutputDiffMat cfg) *
          gramKernel cfg G Q φ ψ * normalizedChannel cfg G φ ψ * Q.toMatrix *
          (txSimMat cfg φ)ᴴ * (normalizedHMIMO cfg G)ᴴ
      else 0 := rfl
/-- Evaluation of `paperRxCkOne` when `cfg.rxAtoms = cfg.rxAntennas`. -/
theorem paperRxCkOne_of_eq (cfg : SimConfig) (h : cfg.rxAtoms = cfg.rxAntennas)
    (G : Matrix (Fin cfg.rxAtoms) (Fin cfg.txAtoms) ℂ) (Q : CovSpace cfg)
    (φ : TxPhaseSpace cfg) (ψ : RxPhaseSpace cfg) :
    paperRxCkOne cfg G Q φ ψ =
      Matrix.reindex (Equiv.refl _) (finCongr h) (rxOutputDiffMat cfg) *
        gramKernel cfg G Q φ ψ * normalizedChannel cfg G φ ψ * Q.toMatrix *
        (txSimMat cfg φ)ᴴ * (normalizedHMIMO cfg G)ᴴ := by
  rw [paperRxCkOne_def, dite_eq_left h]

private lemma unit_fin_val_zero {n : ℕ} (hn : n = 1) (i : Fin n) : i.val = 0 := by
  have hi := i.isLt; omega

private lemma unit_finset_univ {n : ℕ} (hn : n = 1) :
    (Finset.univ : Finset (Fin n)) = {⟨0, by omega⟩} := by
  ext x; have hx := unit_fin_val_zero hn x; simp [Fin.ext_iff, hx]

private lemma unitSimConfig_common :
    let G₁ : Matrix (Fin unitSimConfig.rxAtoms) (Fin unitSimConfig.txAtoms) ℂ :=
      Matrix.of fun _ _ ↦ 1
    let Q₁ : CovSpace unitSimConfig := Matrix.HermFrobenius.ofIsHermitian 1 Matrix.isHermitian_one
    let φ₁ : TxPhaseSpace unitSimConfig := WithLp.toLp 2 fun _ ↦ WithLp.toLp 2 fun _ ↦ (1 : ℂ)
    let ψ₁ : RxPhaseSpace unitSimConfig := WithLp.toLp 2 fun _ ↦ WithLp.toLp 2 fun _ ↦ (1 : ℂ)
    let w : ℂ := ((1 / (2 * Real.pi) : ℝ) : ℂ) - Complex.I
    let r0 : Fin unitSimConfig.rxAntennas := ⟨0, by decide⟩
    txSimMat unitSimConfig φ₁ = txInputDiffMat unitSimConfig ∧
    normalizedHMIMO unitSimConfig G₁ = G₁ ∧
    normalizedChannel unitSimConfig G₁ φ₁ ψ₁ = Matrix.of (fun _ _ ↦ w ^ 2) ∧
    gramKernel unitSimConfig G₁ Q₁ φ₁ ψ₁ r0 r0 = ((1 + Complex.normSq w ^ 2 : ℝ)⁻¹ : ℂ) ∧
    0 < (gramKernel unitSimConfig G₁ Q₁ φ₁ ψ₁ r0 r0).re ∧
    (gramKernel unitSimConfig G₁ Q₁ φ₁ ψ₁ r0 r0).im = 0 := by
  intro G₁ Q₁ φ₁ ψ₁ w r0; have hnv : unitSimConfig.noiseVar = 1 := rfl
  have hP : txSimMat unitSimConfig φ₁ = txInputDiffMat unitSimConfig := by
    rw [txSimMat_of_pos unitSimConfig φ₁ (by decide : 0 < unitSimConfig.txLayers)]
    have hdiag : Matrix.diagonal (φ₁ ⟨unitSimConfig.txLayers - 1,
        Nat.sub_lt (by decide : 0 < unitSimConfig.txLayers) Nat.zero_lt_one⟩).ofLp = 1 := by
      ext i j; simp [φ₁]
    rw [hdiag, Matrix.one_mul, show unitSimConfig.txLayers - 1 = 0 from rfl, txPrefixAux_zero]
  have hG : normalizedHMIMO unitSimConfig G₁ = G₁ := by
    rw [normalizedHMIMO_def, hnv, Real.sqrt_one, Complex.ofReal_one, inv_one, one_smul]
  have hH : normalizedChannel unitSimConfig G₁ φ₁ ψ₁ = Matrix.of fun _ _ ↦ w ^ 2 := by
    rw [normalizedChannel_def, hnv, Real.sqrt_one, Complex.ofReal_one, inv_one, one_smul]
    ext r c; rw [Matrix.of_apply]
    simpa only [hmimoChannel_unitSimConfig] using endToEndChannel_unitSimConfig_ones r c
  let A : Matrix (Fin unitSimConfig.rxAntennas) (Fin unitSimConfig.rxAntennas) ℂ :=
    1 + normalizedChannel unitSimConfig G₁ φ₁ ψ₁ * Q₁.toMatrix *
      (normalizedChannel unitSimConfig G₁ φ₁ ψ₁)ᴴ
  have hA_eq : A = Matrix.of fun _ _ ↦ ((1 + Complex.normSq w ^ 2 : ℝ) : ℂ) := by
    ext i j
    have hij : i = j := Fin.ext ((unit_fin_val_zero rfl i).trans (unit_fin_val_zero rfl j).symm)
    subst hij
    have hmul : (normalizedChannel unitSimConfig G₁ φ₁ ψ₁ * Q₁.toMatrix *
        (normalizedChannel unitSimConfig G₁ φ₁ ψ₁)ᴴ) i i = ((Complex.normSq w ^ 2 : ℝ) : ℂ) := by
      rw [Matrix.HermFrobenius.toMatrix_ofIsHermitian, Matrix.mul_one, hH, Matrix.mul_apply,
        unit_finset_univ (rfl : unitSimConfig.txAntennas = 1), Finset.sum_singleton]
      simp only [Matrix.of_apply, Matrix.conjTranspose_apply, RCLike.star_def, map_pow]
      have hns : w * star w = ((Complex.normSq w : ℝ) : ℂ) := by
        rw [Complex.star_def, Complex.mul_conj]
      calc w ^ 2 * (star w) ^ 2 = (w * star w) ^ 2 := by ring
        _ = ((Complex.normSq w : ℝ) : ℂ) ^ 2 := by rw [hns]
        _ = ((Complex.normSq w ^ 2 : ℝ) : ℂ) := by push_cast; ring
    have hA_apply : A i i = (1 : Matrix (Fin unitSimConfig.rxAntennas) _ ℂ) i i +
        (normalizedChannel unitSimConfig G₁ φ₁ ψ₁ * Q₁.toMatrix *
          (normalizedChannel unitSimConfig G₁ φ₁ ψ₁)ᴴ) i i := rfl
    rw [hA_apply, hmul, Matrix.one_apply_eq, Matrix.of_apply]; push_cast; rfl
  have hden_pos : 0 < 1 + Complex.normSq w ^ 2 := by positivity
  have hinv : A⁻¹ = Matrix.of fun _ _ ↦ ((1 + Complex.normSq w ^ 2 : ℝ)⁻¹ : ℂ) := by
    apply Matrix.inv_eq_right_inv; rw [hA_eq]; ext i j
    have hij : i = j := Fin.ext ((unit_fin_val_zero rfl i).trans (unit_fin_val_zero rfl j).symm)
    subst hij
    rw [Matrix.mul_apply, unit_finset_univ (rfl : unitSimConfig.rxAntennas = 1),
      Finset.sum_singleton, Matrix.of_apply, Matrix.of_apply, Matrix.one_apply_eq]
    exact_mod_cast mul_inv_cancel₀ hden_pos.ne'
  have hk_eq : gramKernel unitSimConfig G₁ Q₁ φ₁ ψ₁ r0 r0 =
      ((1 + Complex.normSq w ^ 2 : ℝ)⁻¹ : ℂ) := by
    rw [gramKernel_def]; change A⁻¹ r0 r0 = _; rw [hinv, Matrix.of_apply]
  exact ⟨hP, hG, hH, hk_eq,
    by rw [hk_eq, ← Complex.ofReal_inv, Complex.ofReal_re]; exact inv_pos.mpr hden_pos,
    by rw [hk_eq, ← Complex.ofReal_inv, Complex.ofReal_im]⟩

/-- On `unitSimConfig` with unit `G₁`, `Q₁`, `φ₁`, `ψ₁`, the repaired receive Wirtinger gradient
entry `rxWirtingerGrad unitSimConfig G₁ Q₁ φ₁ ψ₁ ⟨0, _⟩ ⟨0, _⟩` is strictly positive real. -/
theorem unitSimConfig_rxWirtingerGrad_pos :
    let G₁ : Matrix (Fin unitSimConfig.rxAtoms) (Fin unitSimConfig.txAtoms) ℂ :=
      Matrix.of fun _ _ ↦ 1
    let Q₁ : CovSpace unitSimConfig := Matrix.HermFrobenius.ofIsHermitian 1 Matrix.isHermitian_one
    let φ₁ : TxPhaseSpace unitSimConfig := WithLp.toLp 2 fun _ ↦ WithLp.toLp 2 fun _ ↦ (1 : ℂ)
    let ψ₁ : RxPhaseSpace unitSimConfig := WithLp.toLp 2 fun _ ↦ WithLp.toLp 2 fun _ ↦ (1 : ℂ)
    let k0 : Fin unitSimConfig.rxLayers := ⟨0, by decide⟩
    let n0 : Fin unitSimConfig.rxAtoms := ⟨0, by decide⟩
    0 < (rxWirtingerGrad unitSimConfig G₁ Q₁ φ₁ ψ₁ k0 n0).re ∧
      (rxWirtingerGrad unitSimConfig G₁ Q₁ φ₁ ψ₁ k0 n0).im = 0 := by
  intro G₁ Q₁ φ₁ ψ₁ k0 n0; let w : ℂ := ((1 / (2 * Real.pi) : ℝ) : ℂ) - Complex.I
  let r0 : Fin unitSimConfig.rxAntennas := ⟨0, by decide⟩
  obtain ⟨hP, hG, hH, _, hK_pos, hK_im⟩ := unitSimConfig_common
  have hsuf : rxSuffix unitSimConfig ψ₁ k0 = 1 := rxSuffix_last unitSimConfig ψ₁ (by decide)
  have hpre : rxPrefix unitSimConfig ψ₁ k0 = rxOutputDiffMat unitSimConfig :=
    rxPrefix_zero unitSimConfig ψ₁ (by decide)
  have hmat : rxGradMat unitSimConfig G₁ Q₁ φ₁ ψ₁ k0 n0 n0 =
      ((Complex.normSq w ^ 2 : ℝ) : ℂ) * gramKernel unitSimConfig G₁ Q₁ φ₁ ψ₁ r0 r0 := by
    rw [rxGradMat_def, hsuf, Matrix.one_mul, hG, hP,
      Matrix.HermFrobenius.toMatrix_ofIsHermitian, Matrix.mul_one, hpre]
    simp only [Matrix.mul_apply, unit_finset_univ (rfl : unitSimConfig.rxAntennas = 1),
      unit_finset_univ (rfl : unitSimConfig.txAntennas = 1),
      unit_finset_univ (rfl : unitSimConfig.txAtoms = 1), Finset.sum_singleton,
      txInputDiffMat_unitSimConfig, rxOutputDiffMat_unitSimConfig, Matrix.conjTranspose_apply,
      Matrix.of_apply, G₁]
    rw [show normalizedChannel unitSimConfig G₁ φ₁ ψ₁ r0 ⟨0, by decide⟩ = w ^ 2 by rw [hH]; rfl]
    have hns : w * star w = ((Complex.normSq w : ℝ) : ℂ) := by
      rw [Complex.star_def, Complex.mul_conj]
    calc (1 * w * star (w ^ 2) * gramKernel unitSimConfig G₁ Q₁ φ₁ ψ₁ r0 r0) * w
        = (w * (star w) ^ 2 * w) * gramKernel unitSimConfig G₁ Q₁ φ₁ ψ₁ r0 r0 := by
          rw [RCLike.star_def, map_pow]; ring
      _ = (w * star w) ^ 2 * gramKernel unitSimConfig G₁ Q₁ φ₁ ψ₁ r0 r0 := by ring
      _ = ((Complex.normSq w ^ 2 : ℝ) : ℂ) * gramKernel unitSimConfig G₁ Q₁ φ₁ ψ₁ r0 r0 := by
          rw [hns]; push_cast; ring
  have hstar : star (rxGradMat unitSimConfig G₁ Q₁ φ₁ ψ₁ k0 n0 n0) =
      rxGradMat unitSimConfig G₁ Q₁ φ₁ ψ₁ k0 n0 n0 := by
    rw [hmat, Complex.star_def, map_mul, Complex.conj_ofReal, Complex.conj_eq_iff_im.mpr hK_im]
  have hw_pos : 0 < Complex.normSq w ^ 2 := sq_pos_of_pos (Complex.normSq_pos.mpr
    fun h ↦ by have him := congrArg Complex.im h; simp [w] at him)
  rw [show rxWirtingerGrad unitSimConfig G₁ Q₁ φ₁ ψ₁ k0 n0 =
      ((Complex.normSq w ^ 2 : ℝ) : ℂ) * gramKernel unitSimConfig G₁ Q₁ φ₁ ψ₁ r0 r0 from by
    rw [rxWirtingerGrad_apply, hstar, hmat]]
  exact ⟨by rw [Complex.re_ofReal_mul]; exact mul_pos hw_pos hK_pos,
    by rw [Complex.im_ofReal_mul, hK_im, mul_zero]⟩

/-- On `unitSimConfig`, the literal `K = 1` paper formula `diag (paperRxCkOne ... )ᴴ 0` equals
`((1 / (2 * π) + I) ^ 2) * (normSq (1 / (2 * π) - I) * gramKernel ... 0 0)`, with negative real
part and positive imaginary part. -/
theorem unitSimConfig_paperRxCkOne_diag_eq :
    let G₁ : Matrix (Fin unitSimConfig.rxAtoms) (Fin unitSimConfig.txAtoms) ℂ :=
      Matrix.of fun _ _ ↦ 1
    let Q₁ : CovSpace unitSimConfig := Matrix.HermFrobenius.ofIsHermitian 1 Matrix.isHermitian_one
    let φ₁ : TxPhaseSpace unitSimConfig := WithLp.toLp 2 fun _ ↦ WithLp.toLp 2 fun _ ↦ (1 : ℂ)
    let ψ₁ : RxPhaseSpace unitSimConfig := WithLp.toLp 2 fun _ ↦ WithLp.toLp 2 fun _ ↦ (1 : ℂ)
    let n0 : Fin unitSimConfig.rxAtoms := ⟨0, by decide⟩
    let r0 : Fin unitSimConfig.rxAntennas := ⟨0, by decide⟩
    let d : ℂ := Matrix.diag (paperRxCkOne unitSimConfig G₁ Q₁ φ₁ ψ₁)ᴴ n0
    d = (((1 / (2 * Real.pi) : ℝ) : ℂ) + Complex.I) ^ 2 *
        ((Complex.normSq (((1 / (2 * Real.pi) : ℝ) : ℂ) - Complex.I) : ℂ) *
          gramKernel unitSimConfig G₁ Q₁ φ₁ ψ₁ r0 r0) ∧
      d.re < 0 ∧ 0 < d.im := by
  intro G₁ Q₁ φ₁ ψ₁ n0 r0 d; let w : ℂ := ((1 / (2 * Real.pi) : ℝ) : ℂ) - Complex.I
  obtain ⟨hP, hG, hH, _, hK_pos, hK_im⟩ := unitSimConfig_common
  have hck : paperRxCkOne unitSimConfig G₁ Q₁ φ₁ ψ₁ r0 n0 =
      w ^ 2 * ((Complex.normSq w : ℂ) * gramKernel unitSimConfig G₁ Q₁ φ₁ ψ₁ r0 r0) := by
    rw [paperRxCkOne_of_eq unitSimConfig rfl, hG, hP,
      Matrix.HermFrobenius.toMatrix_ofIsHermitian, Matrix.mul_one]
    simp only [Matrix.mul_apply, unit_finset_univ (rfl : unitSimConfig.rxAntennas = 1),
      unit_finset_univ (rfl : unitSimConfig.txAntennas = 1),
      unit_finset_univ (rfl : unitSimConfig.txAtoms = 1), Finset.sum_singleton,
      Matrix.reindex_apply, Equiv.refl_symm, txInputDiffMat_unitSimConfig,
      rxOutputDiffMat_unitSimConfig, Matrix.conjTranspose_apply, Matrix.of_apply, G₁,
      star_one, mul_one]
    rw [show normalizedChannel unitSimConfig G₁ φ₁ ψ₁ r0 ⟨0, by decide⟩ = w ^ 2 by rw [hH]; rfl]
    have hns : w * star w = (Complex.normSq w : ℂ) := by rw [Complex.star_def, Complex.mul_conj]
    calc w * gramKernel unitSimConfig G₁ Q₁ φ₁ ψ₁ r0 r0 * w ^ 2 * star w
        = w ^ 2 * ((w * star w) * gramKernel unitSimConfig G₁ Q₁ φ₁ ψ₁ r0 r0) := by ring
      _ = w ^ 2 * ((Complex.normSq w : ℂ) * gramKernel unitSimConfig G₁ Q₁ φ₁ ψ₁ r0 r0) := by
          rw [hns]
  have hd_eq : d = (((1 / (2 * Real.pi) : ℝ) : ℂ) + Complex.I) ^ 2 *
      ((Complex.normSq w : ℂ) * gramKernel unitSimConfig G₁ Q₁ φ₁ ψ₁ r0 r0) := by
    change star (paperRxCkOne unitSimConfig G₁ Q₁ φ₁ ψ₁ r0 n0) = _
    rw [hck, Complex.star_def, map_mul, map_mul, map_pow,
      show (starRingEnd ℂ) w = ((1 / (2 * Real.pi) : ℝ) : ℂ) + Complex.I from by
        rw [← Complex.star_def]; simp [w],
      Complex.conj_ofReal, Complex.conj_eq_iff_im.mpr hK_im]
  have hsq : (((1 / (2 * Real.pi) : ℝ) : ℂ) + Complex.I) ^ 2 =
      (((1 / (2 * Real.pi)) ^ 2 - 1 : ℝ) : ℂ) + (((1 / Real.pi : ℝ) : ℂ) * Complex.I) := by
    apply Complex.ext
    · simp [sq]
    · simp [sq]; field_simp [Real.pi_ne_zero]; norm_num
  have hre_neg : (1 / (2 * Real.pi)) ^ 2 - 1 < 0 := by
    have hlt1 : 1 / (2 * Real.pi) < 1 := (div_lt_one (by linarith [Real.two_le_pi])).mpr
      (by linarith [Real.two_le_pi])
    nlinarith [div_nonneg zero_le_one (by linarith [Real.two_le_pi] : 0 ≤ 2 * Real.pi)]
  have hc_pos : 0 < Complex.normSq w * (gramKernel unitSimConfig G₁ Q₁ φ₁ ψ₁ r0 r0).re :=
    mul_pos (Complex.normSq_pos.mpr fun h ↦ by
      have him := congrArg Complex.im h; simp [w] at him) hK_pos
  have hc_im : ((Complex.normSq w : ℂ) * gramKernel unitSimConfig G₁ Q₁ φ₁ ψ₁ r0 r0).im = 0 := by
    rw [Complex.im_ofReal_mul, hK_im, mul_zero]
  have hc_re : ((Complex.normSq w : ℂ) * gramKernel unitSimConfig G₁ Q₁ φ₁ ψ₁ r0 r0).re =
      Complex.normSq w * (gramKernel unitSimConfig G₁ Q₁ φ₁ ψ₁ r0 r0).re :=
    Complex.re_ofReal_mul _ _
  refine ⟨hd_eq, ?_, ?_⟩
  · rw [hd_eq, hsq, Complex.mul_re, hc_im, mul_zero, sub_zero, hc_re]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.ofReal_im, mul_zero, zero_mul, sub_zero, add_zero]
    exact mul_neg_of_neg_of_pos hre_neg hc_pos
  · rw [hd_eq, hsq, Complex.mul_im, hc_im, mul_zero, zero_add, hc_re]
    simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, mul_one, mul_zero, add_zero, zero_add]
    exact mul_pos (one_div_pos.mpr Real.pi_pos) hc_pos

/-- **Erratum 1 counterexample**: on `unitSimConfig`, `diag(C_1^H)` differs from
`rxWirtingerGrad`, and neither `diag(C_1^H)` nor `2 • diag(C_1^H)` is a real gradient of
`ψ' ↦ objFn unitSimConfig G₁ Q₁ φ₁ ψ'` at `ψ₁`. -/
theorem unitSimConfig_not_hasGradientAt_paperRxCkOne :
    let G₁ : Matrix (Fin unitSimConfig.rxAtoms) (Fin unitSimConfig.txAtoms) ℂ :=
      Matrix.of fun _ _ ↦ 1
    let Q₁ : CovSpace unitSimConfig := Matrix.HermFrobenius.ofIsHermitian 1 Matrix.isHermitian_one
    let φ₁ : TxPhaseSpace unitSimConfig := WithLp.toLp 2 fun _ ↦ WithLp.toLp 2 fun _ ↦ (1 : ℂ)
    let ψ₁ : RxPhaseSpace unitSimConfig := WithLp.toLp 2 fun _ ↦ WithLp.toLp 2 fun _ ↦ (1 : ℂ)
    let k0 : Fin unitSimConfig.rxLayers := ⟨0, by decide⟩
    let n0 : Fin unitSimConfig.rxAtoms := ⟨0, by decide⟩
    let paperWirt : RxPhaseSpace unitSimConfig :=
      WithLp.toLp 2 fun _ ↦ WithLp.toLp 2 (Matrix.diag (paperRxCkOne unitSimConfig G₁ Q₁ φ₁ ψ₁)ᴴ)
    Matrix.diag (paperRxCkOne unitSimConfig G₁ Q₁ φ₁ ψ₁)ᴴ n0 ≠
        rxWirtingerGrad unitSimConfig G₁ Q₁ φ₁ ψ₁ k0 n0 ∧
      ¬ HasGradientAt (fun ψ' ↦ objFn unitSimConfig G₁ Q₁ φ₁ ψ') ((2 : ℝ) • paperWirt) ψ₁ ∧
      ¬ HasGradientAt (fun ψ' ↦ objFn unitSimConfig G₁ Q₁ φ₁ ψ') paperWirt ψ₁ := by
  intro G₁ Q₁ φ₁ ψ₁ k0 n0 paperWirt
  have hQ₁_psd : Q₁.toMatrix.PosSemidef := by
    rw [Matrix.HermFrobenius.toMatrix_ofIsHermitian]; exact Matrix.PosSemidef.one
  have htrue := hasGradientAt_objFn_rx unitSimConfig G₁ hQ₁_psd φ₁ ψ₁
  obtain ⟨_, _, him_pos⟩ := unitSimConfig_paperRxCkOne_diag_eq
  obtain ⟨_, hw_im⟩ := unitSimConfig_rxWirtingerGrad_pos
  have hgrad_im : (gradRx unitSimConfig G₁ Q₁ φ₁ ψ₁ k0 n0).im = 0 := by
    rw [gradRx_def]; change ((2 : ℝ) • rxWirtingerGrad unitSimConfig G₁ Q₁ φ₁ ψ₁ k0 n0).im = 0
    rw [Complex.real_smul, Complex.im_ofReal_mul, hw_im, mul_zero]
  refine ⟨fun heq ↦ by have him := congrArg Complex.im heq; rw [hw_im] at him; linarith,
    fun h2 ↦ ?_, fun h1 ↦ ?_⟩
  · have him := congrArg (fun g : RxPhaseSpace unitSimConfig ↦ (g k0 n0).im) (h2.unique htrue)
    have h2im : (((2 : ℝ) • paperWirt) k0 n0).im =
        2 * (Matrix.diag (paperRxCkOne unitSimConfig G₁ Q₁ φ₁ ψ₁)ᴴ n0).im := by
      change ((2 : ℝ) • paperWirt k0 n0).im = _; rw [Complex.real_smul, Complex.im_ofReal_mul]; rfl
    rw [h2im, hgrad_im] at him; linarith
  · have him := congrArg (fun g : RxPhaseSpace unitSimConfig ↦ (g k0 n0).im) (h1.unique htrue)
    change (Matrix.diag (paperRxCkOne unitSimConfig G₁ Q₁ φ₁ ψ₁)ᴴ n0).im =
      (gradRx unitSimConfig G₁ Q₁ φ₁ ψ₁ k0 n0).im at him
    rw [hgrad_im] at him; linarith

/-- Combined summary of Erratum 1 on a well-posed feasible configuration of `unitSimConfig`. -/
theorem erratum_rxGrad_paperRxCkOne_counterexample :
    unitSimConfig.WellPosed ∧
    ∃ (G₁ : Matrix (Fin unitSimConfig.rxAtoms) (Fin unitSimConfig.txAtoms) ℂ)
      (Q₁ : CovSpace unitSimConfig) (φ₁ : TxPhaseSpace unitSimConfig)
      (ψ₁ : RxPhaseSpace unitSimConfig),
      Q₁ ∈ covFeasibleSet unitSimConfig ∧ φ₁ ∈ txPhaseSet unitSimConfig ∧
      ψ₁ ∈ rxPhaseSet unitSimConfig ∧
      Matrix.diag (paperRxCkOne unitSimConfig G₁ Q₁ φ₁ ψ₁)ᴴ ⟨0, by decide⟩ ≠
        rxWirtingerGrad unitSimConfig G₁ Q₁ φ₁ ψ₁ ⟨0, by decide⟩ ⟨0, by decide⟩ ∧
      ¬ HasGradientAt (fun ψ' ↦ objFn unitSimConfig G₁ Q₁ φ₁ ψ')
        ((2 : ℝ) • WithLp.toLp 2 fun _ ↦
          WithLp.toLp 2 (Matrix.diag (paperRxCkOne unitSimConfig G₁ Q₁ φ₁ ψ₁)ᴴ)) ψ₁ ∧
      ¬ HasGradientAt (fun ψ' ↦ objFn unitSimConfig G₁ Q₁ φ₁ ψ')
        (WithLp.toLp 2 fun _ ↦
          WithLp.toLp 2 (Matrix.diag (paperRxCkOne unitSimConfig G₁ Q₁ φ₁ ψ₁)ᴴ)) ψ₁ := by
  let G₁ : Matrix (Fin unitSimConfig.rxAtoms) (Fin unitSimConfig.txAtoms) ℂ :=
    Matrix.of fun _ _ ↦ 1
  let Q₁ : CovSpace unitSimConfig := Matrix.HermFrobenius.ofIsHermitian 1 Matrix.isHermitian_one
  let φ₁ : TxPhaseSpace unitSimConfig := WithLp.toLp 2 fun _ ↦ WithLp.toLp 2 fun _ ↦ (1 : ℂ)
  let ψ₁ : RxPhaseSpace unitSimConfig := WithLp.toLp 2 fun _ ↦ WithLp.toLp 2 fun _ ↦ (1 : ℂ)
  have hQ₁_mem : Q₁ ∈ covFeasibleSet unitSimConfig := by
    rw [mem_covFeasibleSet_iff, Matrix.HermFrobenius.toMatrix_ofIsHermitian]
    exact ⟨Matrix.PosSemidef.one, by
      have hP : unitSimConfig.maxPower = 1 := rfl; have hT : unitSimConfig.txAntennas = 1 := rfl
      simp [Matrix.trace_one, hT, hP]⟩
  obtain ⟨hne, hnot2, hnot1⟩ := unitSimConfig_not_hasGradientAt_paperRxCkOne
  exact ⟨unitSimConfig_wellPosed, G₁, Q₁, φ₁, ψ₁, hQ₁_mem,
    by rw [mem_txPhaseSet_iff]; intro l m; simp [φ₁],
    by rw [mem_rxPhaseSet_iff]; intro k n; simp [ψ₁], hne, hnot2, hnot1⟩

end ReceiveGradientErratum

/-! ### 4. Section III.C Projection Operators and Algorithm 1 -/

section ProjectionsAndAlgorithm

/-- Spectral water-filling projection `P_Q` onto `covFeasibleSet cfg`. -/
def covProj (cfg : SimConfig) (Y : CovSpace cfg) : CovSpace cfg :=
  Optimization.traceBallProj cfg.maxPower Y
/-- Definitional unfolding of `covProj`. -/
theorem covProj_def (cfg : SimConfig) (Y : CovSpace cfg) :
    covProj cfg Y = Optimization.traceBallProj cfg.maxPower Y := rfl
/-- Underlying matrix of `covProj cfg Y`. -/
@[simp, grind =]
theorem toMatrix_covProj (cfg : SimConfig) (Y : CovSpace cfg) :
    (covProj cfg Y).toMatrix = Y.isHermitian_toMatrix.cfc
      (fun t ↦ max (t - Optimization.spectralWaterLevel Y cfg.maxPower) 0) :=
  Optimization.toMatrix_traceBallProj cfg.maxPower Y
/-- Feasibility of `covProj cfg Y` whenever `0 ≤ cfg.maxPower`. -/
theorem covProj_mem {cfg : SimConfig} (hP : 0 ≤ cfg.maxPower) (Y : CovSpace cfg) :
    covProj cfg Y ∈ covFeasibleSet cfg := by
  rw [covProj_def, covFeasibleSet_def]; exact Optimization.traceBallProj_mem hP Y
/-- Obtuse-angle variational inequality for `covProj`. -/
theorem inner_sub_covProj_nonpos (cfg : SimConfig) (Y : CovSpace cfg) {Z : CovSpace cfg}
    (hZ : Z ∈ covFeasibleSet cfg) : inner ℝ (Y - covProj cfg Y) (Z - covProj cfg Y) ≤ 0 := by
  rw [covFeasibleSet_def] at hZ; exact Optimization.inner_sub_traceBallProj_nonpos Y hZ
/-- Exact agreement between `covProj` and `Optimization.metricProj (covFeasibleSet cfg)`. -/
theorem covProj_eq_metricProj {cfg : SimConfig} (hP : 0 ≤ cfg.maxPower) (Y : CovSpace cfg) :
    covProj cfg Y = Optimization.metricProj (covFeasibleSet cfg) Y := by
  rw [covProj_def, covFeasibleSet_def]; exact Optimization.traceBallProj_eq_metricProj hP Y
/-- Nearest-point optimality of `covProj` on `covFeasibleSet cfg` when `0 ≤ cfg.maxPower`. -/
theorem isMetricProjOf_covProj {cfg : SimConfig} (hP : 0 ≤ cfg.maxPower) (Y : CovSpace cfg) :
    Optimization.IsMetricProjOf (covFeasibleSet cfg) Y (covProj cfg Y) := by
  rw [covProj_eq_metricProj hP Y]
  exact Optimization.isMetricProjOf_metricProj (nonempty_covFeasibleSet hP)
    (isClosed_covFeasibleSet cfg) (convex_covFeasibleSet cfg) Y
/-- Real trace of `covProj cfg Y` equals
`spectralWaterSum Y (spectralWaterLevel Y cfg.maxPower)`. -/
theorem trace_re_covProj_eq_spectralWaterSum (cfg : SimConfig) (Y : CovSpace cfg) :
    ((covProj cfg Y).toMatrix.trace).re =
      Optimization.spectralWaterSum Y (Optimization.spectralWaterLevel Y cfg.maxPower) :=
  Optimization.trace_re_traceBallProj_eq_spectralWaterSum cfg.maxPower Y
/-- When positive eigenvalues of `Y` sum to at most `cfg.maxPower`, `covProj cfg Y` equals
`posSemidefPart`. -/
theorem covProj_eq_posSemidefPart_of_le {cfg : SimConfig} {Y : CovSpace cfg}
    (hle : ∑ i, max (Y.isHermitian_toMatrix.eigenvalues i) 0 ≤ cfg.maxPower) :
    (covProj cfg Y).toMatrix = Y.isHermitian_toMatrix.posSemidefPart :=
  Optimization.traceBallProj_eq_posSemidefPart_of_le hle

/-- Unit-modulus projection `P_Φ` onto `txPhaseSet cfg` (with default `1` on zero entries). -/
def txPhaseProj (cfg : SimConfig) (u : TxPhaseSpace cfg) : TxPhaseSpace cfg :=
  Optimization.layeredTorusProj (fun _ _ ↦ 1) u
/-- Definitional unfolding of `txPhaseProj`. -/
theorem txPhaseProj_def (cfg : SimConfig) (u : TxPhaseSpace cfg) :
    txPhaseProj cfg u = Optimization.layeredTorusProj (fun _ _ ↦ 1) u := rfl
/-- Layer evaluation of `txPhaseProj`. -/
theorem txPhaseProj_layer (cfg : SimConfig) (u : TxPhaseSpace cfg) (l : Fin cfg.txLayers) :
    txPhaseProj cfg u l = Optimization.complexTorusProj (fun _ ↦ 1) (u l) := rfl
/-- Coordinatewise formula for `txPhaseProj`. -/
@[simp, grind =]
theorem txPhaseProj_apply (cfg : SimConfig) (u : TxPhaseSpace cfg) (l : Fin cfg.txLayers)
    (m : Fin cfg.txAtoms) :
    txPhaseProj cfg u l m = if u l m = 0 then 1 else u l m / (‖u l m‖ : ℂ) := by
  rw [txPhaseProj_def, Optimization.layeredTorusProj_apply, Optimization.complexTorusProj_apply]
/-- Feasibility of `txPhaseProj cfg u` in `txPhaseSet cfg`. -/
theorem txPhaseProj_mem (cfg : SimConfig) (u : TxPhaseSpace cfg) :
    txPhaseProj cfg u ∈ txPhaseSet cfg := by
  rw [txPhaseProj_def, txPhaseSet_def]
  exact Optimization.layeredTorusProj_mem (fun _ _ ↦ norm_one) u
/-- Nearest-point optimality on `txPhaseSet cfg` for any unit-modulus fallback `defaultVal`. -/
theorem isMetricProjOf_txPhaseSet_layeredTorusProj (cfg : SimConfig)
    {defaultVal : Fin cfg.txLayers → Fin cfg.txAtoms → ℂ} (hd : ∀ l m, ‖defaultVal l m‖ = 1)
    (u : TxPhaseSpace cfg) :
    Optimization.IsMetricProjOf (txPhaseSet cfg) u
      (Optimization.layeredTorusProj defaultVal u) := by
  rw [txPhaseSet_def]; exact Optimization.isMetricProjOf_layeredTorusProj hd u
/-- Nearest-point optimality on `txPhaseSet cfg` with arbitrary angular fallback `e^{j θ}` on zero
entries, matching eq. `(329)–(335)`. -/
theorem isMetricProjOf_txPhaseSet_exp_fallback (cfg : SimConfig)
    (θ : Fin cfg.txLayers → Fin cfg.txAtoms → ℝ) (u : TxPhaseSpace cfg) :
    Optimization.IsMetricProjOf (txPhaseSet cfg) u
      (Optimization.layeredTorusProj (fun l m ↦ Complex.exp ((θ l m : ℂ) * Complex.I)) u) :=
  isMetricProjOf_txPhaseSet_layeredTorusProj cfg
    (fun l m ↦ Complex.norm_exp_ofReal_mul_I (θ l m)) u
/-- Nearest-point optimality of `txPhaseProj` on `txPhaseSet cfg`. -/
theorem isMetricProjOf_txPhaseProj (cfg : SimConfig) (u : TxPhaseSpace cfg) :
    Optimization.IsMetricProjOf (txPhaseSet cfg) u (txPhaseProj cfg u) :=
  isMetricProjOf_txPhaseSet_layeredTorusProj cfg (fun _ _ ↦ norm_one) u

/-- Unit-modulus projection `P_Ψ` onto `rxPhaseSet cfg` (with default `1` on zero entries). -/
def rxPhaseProj (cfg : SimConfig) (u : RxPhaseSpace cfg) : RxPhaseSpace cfg :=
  Optimization.layeredTorusProj (fun _ _ ↦ 1) u
/-- Definitional unfolding of `rxPhaseProj`. -/
theorem rxPhaseProj_def (cfg : SimConfig) (u : RxPhaseSpace cfg) :
    rxPhaseProj cfg u = Optimization.layeredTorusProj (fun _ _ ↦ 1) u := rfl
/-- Layer evaluation of `rxPhaseProj`. -/
theorem rxPhaseProj_layer (cfg : SimConfig) (u : RxPhaseSpace cfg) (k : Fin cfg.rxLayers) :
    rxPhaseProj cfg u k = Optimization.complexTorusProj (fun _ ↦ 1) (u k) := rfl
/-- Coordinatewise formula for `rxPhaseProj`. -/
@[simp, grind =]
theorem rxPhaseProj_apply (cfg : SimConfig) (u : RxPhaseSpace cfg) (k : Fin cfg.rxLayers)
    (n : Fin cfg.rxAtoms) :
    rxPhaseProj cfg u k n = if u k n = 0 then 1 else u k n / (‖u k n‖ : ℂ) := by
  rw [rxPhaseProj_def, Optimization.layeredTorusProj_apply, Optimization.complexTorusProj_apply]
/-- Feasibility of `rxPhaseProj cfg u` in `rxPhaseSet cfg`. -/
theorem rxPhaseProj_mem (cfg : SimConfig) (u : RxPhaseSpace cfg) :
    rxPhaseProj cfg u ∈ rxPhaseSet cfg := by
  rw [rxPhaseProj_def, rxPhaseSet_def]
  exact Optimization.layeredTorusProj_mem (fun _ _ ↦ norm_one) u
/-- Nearest-point optimality on `rxPhaseSet cfg` for any unit-modulus fallback `defaultVal`. -/
theorem isMetricProjOf_rxPhaseSet_layeredTorusProj (cfg : SimConfig)
    {defaultVal : Fin cfg.rxLayers → Fin cfg.rxAtoms → ℂ} (hd : ∀ k n, ‖defaultVal k n‖ = 1)
    (u : RxPhaseSpace cfg) :
    Optimization.IsMetricProjOf (rxPhaseSet cfg) u
      (Optimization.layeredTorusProj defaultVal u) := by
  rw [rxPhaseSet_def]; exact Optimization.isMetricProjOf_layeredTorusProj hd u
/-- Nearest-point optimality on `rxPhaseSet cfg` with arbitrary angular fallback `e^{j θ}` on zero
entries. -/
theorem isMetricProjOf_rxPhaseSet_exp_fallback (cfg : SimConfig)
    (θ : Fin cfg.rxLayers → Fin cfg.rxAtoms → ℝ) (u : RxPhaseSpace cfg) :
    Optimization.IsMetricProjOf (rxPhaseSet cfg) u
      (Optimization.layeredTorusProj (fun k n ↦ Complex.exp ((θ k n : ℂ) * Complex.I)) u) :=
  isMetricProjOf_rxPhaseSet_layeredTorusProj cfg
    (fun k n ↦ Complex.norm_exp_ofReal_mul_I (θ k n)) u
/-- Nearest-point optimality of `rxPhaseProj` on `rxPhaseSet cfg`. -/
theorem isMetricProjOf_rxPhaseProj (cfg : SimConfig) (u : RxPhaseSpace cfg) :
    Optimization.IsMetricProjOf (rxPhaseSet cfg) u (rxPhaseProj cfg u) :=
  isMetricProjOf_rxPhaseSet_layeredTorusProj cfg (fun _ _ ↦ norm_one) u

/-- One iteration of Algorithm 1 using `covProj`, `txPhaseProj`, and `rxPhaseProj` along the
Wirtinger gradients `(covGrad, txWirtingerGrad, rxWirtingerGrad)`. -/
def algoOneStep (cfg : SimConfig) (G : Matrix (Fin cfg.rxAtoms) (Fin cfg.txAtoms) ℂ)
    (μ : ℝ × ℝ × ℝ) (x : SimState cfg) : SimState cfg :=
  Optimization.mkBlock
    (covProj cfg (Optimization.block₁ x + μ.1 • covGrad cfg G (Optimization.block₁ x)
      (Optimization.block₂ x) (Optimization.block₃ x)))
    (txPhaseProj cfg (Optimization.block₂ x + μ.2.1 • txWirtingerGrad cfg G (Optimization.block₁ x)
      (Optimization.block₂ x) (Optimization.block₃ x)))
    (rxPhaseProj cfg (Optimization.block₃ x + μ.2.2 • rxWirtingerGrad cfg G (Optimization.block₁ x)
      (Optimization.block₂ x) (Optimization.block₃ x)))
/-- Definitional unfolding of `algoOneStep`. -/
theorem algoOneStep_def (cfg : SimConfig) (G : Matrix (Fin cfg.rxAtoms) (Fin cfg.txAtoms) ℂ)
    (μ : ℝ × ℝ × ℝ) (x : SimState cfg) :
    algoOneStep cfg G μ x = Optimization.mkBlock
      (covProj cfg (Optimization.block₁ x + μ.1 • covGrad cfg G (Optimization.block₁ x)
        (Optimization.block₂ x) (Optimization.block₃ x)))
      (txPhaseProj cfg (Optimization.block₂ x +
        μ.2.1 • txWirtingerGrad cfg G
          (Optimization.block₁ x) (Optimization.block₂ x) (Optimization.block₃ x)))
      (rxPhaseProj cfg (Optimization.block₃ x +
        μ.2.2 • rxWirtingerGrad cfg G
          (Optimization.block₁ x) (Optimization.block₂ x) (Optimization.block₃ x))) := rfl
/-- First block of `algoOneStep`. -/
@[simp] theorem block₁_algoOneStep (cfg : SimConfig)
    (G : Matrix (Fin cfg.rxAtoms) (Fin cfg.txAtoms) ℂ) (μ : ℝ × ℝ × ℝ) (x : SimState cfg) :
    Optimization.block₁ (algoOneStep cfg G μ x) = covProj cfg (Optimization.block₁ x +
      μ.1 • covGrad cfg G (Optimization.block₁ x) (Optimization.block₂ x)
        (Optimization.block₃ x)) := rfl
/-- Second block of `algoOneStep`. -/
@[simp] theorem block₂_algoOneStep (cfg : SimConfig)
    (G : Matrix (Fin cfg.rxAtoms) (Fin cfg.txAtoms) ℂ) (μ : ℝ × ℝ × ℝ) (x : SimState cfg) :
    Optimization.block₂ (algoOneStep cfg G μ x) = txPhaseProj cfg (Optimization.block₂ x +
      μ.2.1 • txWirtingerGrad cfg G (Optimization.block₁ x) (Optimization.block₂ x)
        (Optimization.block₃ x)) := rfl
/-- Third block of `algoOneStep`. -/
@[simp] theorem block₃_algoOneStep (cfg : SimConfig)
    (G : Matrix (Fin cfg.rxAtoms) (Fin cfg.txAtoms) ℂ) (μ : ℝ × ℝ × ℝ) (x : SimState cfg) :
    Optimization.block₃ (algoOneStep cfg G μ x) = rxPhaseProj cfg (Optimization.block₃ x +
      μ.2.2 • rxWirtingerGrad cfg G (Optimization.block₁ x) (Optimization.block₂ x)
        (Optimization.block₃ x)) := rfl

/-- Every block of `algoOneStep cfg G μ x` is a metric projection of the corresponding Algorithm 1
gradient step when `0 ≤ cfg.maxPower`. -/
theorem algoOneStep_isMetricProjOf {cfg : SimConfig} (hP : 0 ≤ cfg.maxPower)
    (G : Matrix (Fin cfg.rxAtoms) (Fin cfg.txAtoms) ℂ) (μ : ℝ × ℝ × ℝ) (x : SimState cfg) :
    Optimization.IsMetricProjOf (covFeasibleSet cfg) (Optimization.block₁ x + μ.1 • covGrad cfg G
      (Optimization.block₁ x) (Optimization.block₂ x) (Optimization.block₃ x))
      (Optimization.block₁ (algoOneStep cfg G μ x)) ∧
    Optimization.IsMetricProjOf (txPhaseSet cfg) (Optimization.block₂ x +
      μ.2.1 • txWirtingerGrad cfg G (Optimization.block₁ x) (Optimization.block₂ x)
        (Optimization.block₃ x)) (Optimization.block₂ (algoOneStep cfg G μ x)) ∧
    Optimization.IsMetricProjOf (rxPhaseSet cfg) (Optimization.block₃ x +
      μ.2.2 • rxWirtingerGrad cfg G (Optimization.block₁ x) (Optimization.block₂ x)
        (Optimization.block₃ x)) (Optimization.block₃ (algoOneStep cfg G μ x)) :=
  ⟨isMetricProjOf_covProj hP _, isMetricProjOf_txPhaseProj cfg _, isMetricProjOf_rxPhaseProj cfg _⟩

/-- Feasibility of `algoOneStep cfg G μ x` whenever `0 ≤ cfg.maxPower`. -/
theorem algoOneStep_mem {cfg : SimConfig} (hP : 0 ≤ cfg.maxPower)
    (G : Matrix (Fin cfg.rxAtoms) (Fin cfg.txAtoms) ℂ) (μ : ℝ × ℝ × ℝ) (x : SimState cfg) :
    algoOneStep cfg G μ x ∈ simFeasibleSet cfg := by
  have hp := algoOneStep_isMetricProjOf hP G μ x
  rw [mem_simFeasibleSet_iff]; exact ⟨hp.1.mem, hp.2.1.mem, hp.2.2.mem⟩

/-- Sequence predicate for Algorithm 1 using `IsMetricProjOf` on `covFeasibleSet`, `txPhaseSet`,
and `rxPhaseSet`. -/
def IsAlgoOneSeq (cfg : SimConfig) (G : Matrix (Fin cfg.rxAtoms) (Fin cfg.txAtoms) ℂ)
    (μ : ℕ → ℝ × ℝ × ℝ) (x : ℕ → SimState cfg) : Prop :=
  ∀ n : ℕ,
    Optimization.IsMetricProjOf (covFeasibleSet cfg) (Optimization.block₁ (x n) +
      (μ n).1 • covGrad cfg G (Optimization.block₁ (x n)) (Optimization.block₂ (x n))
        (Optimization.block₃ (x n))) (Optimization.block₁ (x (n + 1))) ∧
    Optimization.IsMetricProjOf (txPhaseSet cfg) (Optimization.block₂ (x n) +
      (μ n).2.1 • txWirtingerGrad cfg G (Optimization.block₁ (x n)) (Optimization.block₂ (x n))
        (Optimization.block₃ (x n))) (Optimization.block₂ (x (n + 1))) ∧
    Optimization.IsMetricProjOf (rxPhaseSet cfg) (Optimization.block₃ (x n) +
      (μ n).2.2 • rxWirtingerGrad cfg G (Optimization.block₁ (x n)) (Optimization.block₂ (x n))
        (Optimization.block₃ (x n))) (Optimization.block₃ (x (n + 1)))
/-- Definitional unfolding of `IsAlgoOneSeq`. -/
theorem isAlgoOneSeq_def (cfg : SimConfig) (G : Matrix (Fin cfg.rxAtoms) (Fin cfg.txAtoms) ℂ)
    (μ : ℕ → ℝ × ℝ × ℝ) (x : ℕ → SimState cfg) :
    IsAlgoOneSeq cfg G μ x = ∀ n : ℕ,
      Optimization.IsMetricProjOf (covFeasibleSet cfg) (Optimization.block₁ (x n) +
        (μ n).1 • covGrad cfg G (Optimization.block₁ (x n)) (Optimization.block₂ (x n))
          (Optimization.block₃ (x n))) (Optimization.block₁ (x (n + 1))) ∧
      Optimization.IsMetricProjOf (txPhaseSet cfg) (Optimization.block₂ (x n) +
        (μ n).2.1 • txWirtingerGrad cfg G (Optimization.block₁ (x n)) (Optimization.block₂ (x n))
          (Optimization.block₃ (x n))) (Optimization.block₂ (x (n + 1))) ∧
      Optimization.IsMetricProjOf (rxPhaseSet cfg) (Optimization.block₃ (x n) +
        (μ n).2.2 • rxWirtingerGrad cfg G (Optimization.block₁ (x n)) (Optimization.block₂ (x n))
          (Optimization.block₃ (x n))) (Optimization.block₃ (x (n + 1))) := rfl
/-- Characterization of `IsAlgoOneSeq`. -/
@[simp, grind =]
theorem isAlgoOneSeq_iff {cfg : SimConfig}
    {G : Matrix (Fin cfg.rxAtoms) (Fin cfg.txAtoms) ℂ} {μ : ℕ → ℝ × ℝ × ℝ}
    {x : ℕ → SimState cfg} :
    IsAlgoOneSeq cfg G μ x ↔ ∀ n : ℕ,
      Optimization.IsMetricProjOf (covFeasibleSet cfg) (Optimization.block₁ (x n) +
        (μ n).1 • covGrad cfg G (Optimization.block₁ (x n)) (Optimization.block₂ (x n))
          (Optimization.block₃ (x n))) (Optimization.block₁ (x (n + 1))) ∧
      Optimization.IsMetricProjOf (txPhaseSet cfg) (Optimization.block₂ (x n) +
        (μ n).2.1 • txWirtingerGrad cfg G (Optimization.block₁ (x n)) (Optimization.block₂ (x n))
          (Optimization.block₃ (x n))) (Optimization.block₂ (x (n + 1))) ∧
      Optimization.IsMetricProjOf (rxPhaseSet cfg) (Optimization.block₃ (x n) +
        (μ n).2.2 • rxWirtingerGrad cfg G (Optimization.block₁ (x n)) (Optimization.block₂ (x n))
          (Optimization.block₃ (x n))) (Optimization.block₃ (x (n + 1))) := Iff.rfl

/-- Feasibility invariance along `IsAlgoOneSeq`. -/
theorem IsAlgoOneSeq.mem {cfg : SimConfig} {G : Matrix (Fin cfg.rxAtoms) (Fin cfg.txAtoms) ℂ}
    {μ : ℕ → ℝ × ℝ × ℝ} {x : ℕ → SimState cfg} (hseq : IsAlgoOneSeq cfg G μ x)
    (hx0 : x 0 ∈ simFeasibleSet cfg) (n : ℕ) : x n ∈ simFeasibleSet cfg := by
  cases n with
  | zero => exact hx0
  | succ m =>
    rw [mem_simFeasibleSet_iff]; exact ⟨(hseq m).1.mem, (hseq m).2.1.mem, (hseq m).2.2.mem⟩

/-- Any sequence generated iteratively by `algoOneStep` satisfies `IsAlgoOneSeq` when
`0 ≤ cfg.maxPower`. -/
theorem isAlgoOneSeq_of_algoOneStep {cfg : SimConfig} (hP : 0 ≤ cfg.maxPower)
    {G : Matrix (Fin cfg.rxAtoms) (Fin cfg.txAtoms) ℂ} {μ : ℕ → ℝ × ℝ × ℝ}
    {x : ℕ → SimState cfg} (hstep : ∀ n, x (n + 1) = algoOneStep cfg G (μ n) (x n)) :
    IsAlgoOneSeq cfg G μ x := fun n ↦ by
  rw [hstep n]; exact algoOneStep_isMetricProjOf hP G (μ n) (x n)

/-- **Exact equivalence between Algorithm 1 and three-block Euclidean projected ascent**:
Wirtinger phase steps `((μ n).1, (μ n).2.1, (μ n).2.2)` coincide with Euclidean-gradient steps
`((μ n).1, (μ n).2.1 / 2, (μ n).2.2 / 2)` for `gradState cfg G`. -/
theorem isAlgoOneSeq_iff_isThreeBlockProjAscent (cfg : SimConfig)
    (G : Matrix (Fin cfg.rxAtoms) (Fin cfg.txAtoms) ℂ) (μ : ℕ → ℝ × ℝ × ℝ)
    (x : ℕ → SimState cfg) :
    IsAlgoOneSeq cfg G μ x ↔
      Optimization.IsThreeBlockProjAscent (covFeasibleSet cfg) (txPhaseSet cfg) (rxPhaseSet cfg)
        (gradState cfg G) (fun n ↦ ((μ n).1, (μ n).2.1 / 2, (μ n).2.2 / 2)) x := by
  rw [isAlgoOneSeq_iff, Optimization.isThreeBlockProjAscent_iff]
  refine forall_congr' fun n ↦ ?_
  have htx : ((μ n).2.1 / 2 : ℝ) • Optimization.block₂ (gradState cfg G (x n)) =
      (μ n).2.1 • txWirtingerGrad cfg G (Optimization.block₁ (x n)) (Optimization.block₂ (x n))
        (Optimization.block₃ (x n)) := by
    rw [block₂_gradState, gradTx_def, smul_smul, div_mul_cancel₀ _ two_ne_zero]
  have hrx : ((μ n).2.2 / 2 : ℝ) • Optimization.block₃ (gradState cfg G (x n)) =
      (μ n).2.2 • rxWirtingerGrad cfg G (Optimization.block₁ (x n)) (Optimization.block₂ (x n))
        (Optimization.block₃ (x n)) := by
    rw [block₃_gradState, gradRx_def, smul_smul, div_mul_cancel₀ _ two_ne_zero]
  rw [block₁_gradState, htx, hrx]

end ProjectionsAndAlgorithm

end Papers.arxiv_2402_16415
