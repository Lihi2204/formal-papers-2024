module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Seyed Mohammad Azimi-Abarghouyi, Lav R.
   Varshney, "Federated Learning via Lattice Joint Source-Channel Coding", arXiv:2403.01023
   (v1), https://arxiv.org/abs/2403.01023. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2403_01023.Transmitter
public import Mathlib.Analysis.Convex.Function

/-!
# FedCPU Two-Layer Receiver, Optimal Equalization, Optimal Scaling, and Convexity

Formalizes Section III-B of Seyed Mohammad Azimi-Abarghouyi and Lav R. Varshney,
*Federated Learning via Lattice Joint Source-Channel Coding*, `arXiv:2403.01023v1`:

1. Complex-to-real multiple-access channel equivalence:
   `y_m = ∑_k h_{mk} x_k + z_m` (`x_k` real) iff `Y = H X + Z`.
2. Effective decoding noise decomposition (`isit_arXiv2.tex:329`) and **Theorem 1** (Eq. (9),
   `isit_arXiv2.tex:337-355`): positive definiteness of `(1 / SNR) I + H Hᵀ`, completing the
   square, global optimality and uniqueness of `b_opt`, and minimum DMSE via the matrix inversion
   lemma (Eqs. (11)–(12), `isit_arXiv2.tex:358-365`).
3. **Remark 1** (`isit_arXiv2.tex:369-371`: exact lattice decoding when effective noise lies in
   the Voronoi protection region) and **Remark 2** (`isit_arXiv2.tex:373-376`: additive error
   propagation under lattice decoding error).
4. Layer-2 receiver global update error decomposition (Eq. (14), `isit_arXiv2.tex:380-398`),
   spatial and statistical unbiasedness, **Theorem 2** (`isit_arXiv2.tex:433-454`: global
   optimality and uniqueness of `η_opt`), and minimum QMSE (Eq. (19), `isit_arXiv2.tex:457-460`).
5. Positive definiteness of `(I + SNR Hᵀ H)⁻¹` and strict convexity of the relaxed integer
   coefficient selection problem (`isit_arXiv2.tex:470-475`).

## Main declarations

- `Papers.arxiv_2403_01023.complexToRealSignal_eq_realReceivedSignal`
- `Papers.arxiv_2403_01023.equalizedScaledSignal_eq_integerComb_add_noise`
- `Papers.arxiv_2403_01023.invSmrOneAddMulTranspose_posDef`,
  `Papers.arxiv_2403_01023.dmse_sub_optimalEqualizer_eq`,
  `Papers.arxiv_2403_01023.dmse_optimalEqualizer_le`,
  `Papers.arxiv_2403_01023.dmse_eq_dmse_optimalEqualizer_iff` (Theorem 1)
- `Papers.arxiv_2403_01023.dmse_optimalEqualizer_eq_sub_form`,
  `Papers.arxiv_2403_01023.dmse_optimalEqualizer_eq_woodbury_form`
- `Papers.arxiv_2403_01023.decodedLatticePoint_eq_integerComb_of_noise_mem_voronoi`,
  `Papers.arxiv_2403_01023.globalUpdateEstimate_of_decodingError` (Remarks 1 & 2)
- `Papers.arxiv_2403_01023.globalUpdateEstimate_error_decomposition`,
  `Papers.arxiv_2403_01023.sum_globalUpdateEstimate_eq`
- `Papers.arxiv_2403_01023.qmse_sub_optimalEta_eq`,
  `Papers.arxiv_2403_01023.qmse_optimalEta_le`,
  `Papers.arxiv_2403_01023.qmse_eq_qmse_optimalEta_iff` (Theorem 2),
  `Papers.arxiv_2403_01023.qmse_optimalEta_eq`,
  `Papers.arxiv_2403_01023.qmse_optimalEta_nonneg`
- `Papers.arxiv_2403_01023.oneAddSnrTransposeMul_posDef`,
  `Papers.arxiv_2403_01023.invOneAddSnrTransposeMul_posDef`,
  `Papers.arxiv_2403_01023.strictConvexOn_coeffObjective`,
  `Papers.arxiv_2403_01023.convexOn_coeffObjective_relaxedSet`

## Source correspondence

Corresponds to `isit_arXiv2.tex` (`arXiv:2403.01023v1`):
- `isit_arXiv2.tex:287-300`:
  `complexToRealSignal_eq_realReceivedSignal`.
- `isit_arXiv2.tex:329-365`:
  `equalizedScaledSignal_eq_integerComb_add_noise`, `dmse_optimalEqualizer_le`,
  `dmse_eq_dmse_optimalEqualizer_iff`, `dmse_optimalEqualizer_eq_sub_form`,
  `dmse_optimalEqualizer_eq_woodbury_form`.
- `isit_arXiv2.tex:369-376` (Remarks 1 & 2):
  `decodedLatticePoint_eq_integerComb_of_noise_mem_voronoi`,
  `globalUpdateEstimate_of_decodingError`.
- `isit_arXiv2.tex:380-460` (Eqs. (13)–(16), (19), Theorem 2):
  `globalUpdateEstimate_error_decomposition`, `sum_globalUpdateEstimate_eq`,
  `qmse_optimalEta_le`, `qmse_eq_qmse_optimalEta_iff`, `qmse_optimalEta_eq`,
  `qmse_optimalEta_nonneg`.
- `isit_arXiv2.tex:470-476`: `invOneAddSnrTransposeMul_posDef`, `strictConvexOn_coeffObjective`,
  `convexOn_coeffObjective_relaxedSet`.

## Formalization Notes

None.
-/

public section

open Filter Function MeasureTheory Module PaperLib Set Submodule
open scoped ENNReal Matrix NNReal Pointwise RealInnerProductSpace Topology

noncomputable section

namespace Papers.arxiv_2403_01023

section ComplexToRealChannel

/-- Equivalence between the complex baseband received signal `y_{mj} = ∑_k h_{mk} x_{kj} + z_{mj}`
(for real-valued `X ∈ ℝ^{K × s}`) and the stacked real matrix equation `Y = H X + Z`
(Eq. (5), `isit_arXiv2.tex:287-300`). -/
theorem complexToRealSignal_eq_realReceivedSignal {M K s : ℕ}
    (Hc : Matrix (Fin M) (Fin K) ℂ) (X : Matrix (Fin K) (Fin s) ℝ)
    (Zc Yc : Matrix (Fin M) (Fin s) ℂ)
    (hy : ∀ (m : Fin M) (j : Fin s), Yc m j = (∑ k : Fin K, Hc m k * (X k j : ℂ)) + Zc m j) :
    complexToRealSignal Yc =
      realReceivedSignal (complexToRealMat Hc) X (complexToRealSignal Zc) := by
  rw [realReceivedSignal_def]
  ext r j
  refine Fin.addCases (fun m ↦ ?_) (fun m ↦ ?_) r
  · simp only [complexToRealSignal_castAdd, Matrix.add_apply, Matrix.mul_apply,
      complexToRealMat_castAdd, hy m j, Complex.add_re, Complex.re_sum, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
  · simp only [Fin.natAdd_eq_addNat, complexToRealSignal_addNat, Matrix.add_apply,
      Matrix.mul_apply, complexToRealMat_addNat, hy m j, Complex.add_im, Complex.im_sum,
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_add]

end ComplexToRealChannel

section LayerOneEqualizationAndTheorem1

/-- Exact decomposition of the scaled equalized signal (`isit_arXiv2.tex:329`):
`√((1 + 2 σ_q^2) / P) bᵀ Y = aᵀ ΔW̄ + √((1 + 2 σ_q^2)/P) (bᵀ H - aᵀ) X + √((1 + 2 σ_q^2)/P) bᵀ Z`
whenever `0 < P`, `0 < 1 + 2 σ_q^2`, and `X = √(P / (1 + 2 σ_q^2)) ΔW̄`. -/
theorem equalizedScaledSignal_eq_integerComb_add_noise {M K s : ℕ} {P sq : ℝ}
    (hP : 0 < P) (hsq : 0 < 1 + 2 * sq)
    (H : Matrix (Fin (M + M)) (Fin K) ℝ) (a : Fin K → ℝ) (b : Fin (M + M) → ℝ)
    (WBar X : Matrix (Fin K) (Fin s) ℝ) (Z : Matrix (Fin (M + M)) (Fin s) ℝ)
    (hX : X = Real.sqrt (P / (1 + 2 * sq)) • WBar) :
    equalizedScaledSignal P sq b (realReceivedSignal H X Z) =
      WithLp.toLp 2 (a ᵥ* WBar) + effectiveDecodingNoise P sq H a b X Z := by
  have hsqrt_prod :
      Real.sqrt ((1 + 2 * sq) / P) * Real.sqrt (P / (1 + 2 * sq)) = 1 := by
    rw [← Real.sqrt_mul (div_nonneg hsq.le hP.le), div_mul_div_cancel₀ hP.ne', div_self hsq.ne',
      Real.sqrt_one]
  set c1 : ℝ := Real.sqrt ((1 + 2 * sq) / P)
  set c2 : ℝ := Real.sqrt (P / (1 + 2 * sq))
  rw [equalizedScaledSignal_def, realReceivedSignal_def, effectiveDecodingNoise_def]
  ext j
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, equalizeSignal_apply]
  change c1 * (b ᵥ* (H * X + Z)) j =
    (a ᵥ* WBar) j + (c1 * ((b ᵥ* H - a) ᵥ* X) j + c1 * (b ᵥ* Z) j)
  simp only [Matrix.vecMul, dotProduct, Matrix.add_apply, Matrix.mul_apply, Pi.sub_apply, hX,
    Matrix.smul_apply, smul_eq_mul, mul_add, Finset.sum_add_distrib, sub_mul,
    Finset.sum_sub_distrib]
  have hswap : (∑ r : Fin (M + M), b r * ∑ k : Fin K, H r k * (c2 * WBar k j)) =
      ∑ k : Fin K, (∑ r : Fin (M + M), b r * H r k) * (c2 * WBar k j) := by
    simp_rw [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun r _ ↦ by ring
  have hswap2 : (∑ k : Fin K, a k * (c2 * WBar k j)) = c2 * ∑ k : Fin K, a k * WBar k j := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hswap, hswap2]
  have hprod : c1 * c2 = 1 := hsqrt_prod
  calc c1 * (∑ k : Fin K, (∑ r : Fin (M + M), b r * H r k) * (c2 * WBar k j)) +
        c1 * ∑ r : Fin (M + M), b r * Z r j
      = (c1 * c2) * (∑ k : Fin K, a k * WBar k j) +
        (c1 * ((∑ k : Fin K, (∑ r : Fin (M + M), b r * H r k) * (c2 * WBar k j)) -
          c2 * ∑ k : Fin K, a k * WBar k j) + c1 * ∑ r : Fin (M + M), b r * Z r j) := by ring
    _ = (∑ k : Fin K, a k * WBar k j) +
        (c1 * ((∑ k : Fin K, (∑ r : Fin (M + M), b r * H r k) * (c2 * WBar k j)) -
          c2 * ∑ k : Fin K, a k * WBar k j) + c1 * ∑ r : Fin (M + M), b r * Z r j) := by
        rw [hprod, one_mul]

/-- Symmetry of `(1 / SNR) I + H Hᵀ`. -/
theorem invSmrOneAddMulTranspose_isSymm {M K : ℕ}
    (H : Matrix (Fin (M + M)) (Fin K) ℝ) (snr : ℝ) :
    (snr⁻¹ • (1 : Matrix (Fin (M + M)) (Fin (M + M)) ℝ) + H * Hᵀ).IsSymm := by
  rw [Matrix.IsSymm, Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_one,
    Matrix.transpose_mul, Matrix.transpose_transpose]

private theorem sum_quad_gram {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (u : Fin m → ℝ) :
    (∑ r : Fin m, u r * ∑ r' : Fin m, (∑ k : Fin n, A r k * A r' k) * u r') =
      ∑ k : Fin n, (∑ r : Fin m, u r * A r k) * ∑ r' : Fin m, u r' * A r' k := by
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  conv_lhs => arg 2; ext r; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr (M := ℝ) rfl fun k _ ↦ ?_
  refine Finset.sum_congr (M := ℝ) rfl fun r _ ↦ ?_
  refine Finset.sum_congr (M := ℝ) rfl fun r' _ ↦ ?_
  ring

/-- Positive definiteness of `(1 / SNR) I + H Hᵀ` for `0 < SNR` (`isit_arXiv2.tex:341`). -/
theorem invSmrOneAddMulTranspose_posDef {M K : ℕ}
    (H : Matrix (Fin (M + M)) (Fin K) ℝ) {snr : ℝ} (hsnr : 0 < snr) :
    (snr⁻¹ • (1 : Matrix (Fin (M + M)) (Fin (M + M)) ℝ) + H * Hᵀ).PosDef := by
  have hsymm : (snr⁻¹ • (1 : Matrix (Fin (M + M)) (Fin (M + M)) ℝ) + H * Hᵀ).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    exact (invSmrOneAddMulTranspose_isSymm H snr).eq
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hsymm fun u hu ↦ ?_
  have hquad : star u ⬝ᵥ
      ((snr⁻¹ • (1 : Matrix (Fin (M + M)) (Fin (M + M)) ℝ) + H * Hᵀ) *ᵥ u) =
      snr⁻¹ * (∑ r : Fin (M + M), u r ^ 2) + ∑ k : Fin K, (u ᵥ* H) k ^ 2 := by
    simp only [star_trivial, dotProduct, Matrix.mulVec, Matrix.vecMul, Matrix.add_apply,
      Matrix.one_apply, Matrix.smul_apply, Matrix.mul_apply, Matrix.transpose_apply,
      smul_eq_mul, _root_.sq]
    have h1 : (∑ r : Fin (M + M), u r * ∑ r' : Fin (M + M),
        (snr⁻¹ * if r = r' then 1 else 0) * u r') =
        snr⁻¹ * ∑ r : Fin (M + M), u r * u r := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [Finset.sum_eq_single r]
      · simp; ring
      · intro r' _ hr'
        simp [hr'.symm]
      · intro hr
        exact absurd (Finset.mem_univ r) hr
    have hsplit : (∑ r : Fin (M + M), u r * ∑ r' : Fin (M + M),
        ((snr⁻¹ * if r = r' then 1 else 0) + ∑ k : Fin K, H r k * H r' k) * u r') =
        (∑ r : Fin (M + M), u r * ∑ r' : Fin (M + M),
          (snr⁻¹ * if r = r' then 1 else 0) * u r') +
        (∑ r : Fin (M + M), u r * ∑ r' : Fin (M + M),
          (∑ k : Fin K, H r k * H r' k) * u r') := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [← mul_add, ← Finset.sum_add_distrib]
      exact congr_arg (u r * ·) (Finset.sum_congr rfl fun r' _ ↦ by ring)
    rw [hsplit, h1, sum_quad_gram]
  rw [hquad]
  have hu2 : 0 < ∑ r : Fin (M + M), u r ^ 2 := by
    obtain ⟨r₀, hr₀⟩ := Function.ne_iff.mp hu
    exact Finset.sum_pos' (fun _ _ ↦ sq_nonneg _) ⟨r₀, Finset.mem_univ r₀, sq_pos_of_ne_zero hr₀⟩
  have h1 : 0 < snr⁻¹ * ∑ r : Fin (M + M), u r ^ 2 := mul_pos (inv_pos.mpr hsnr) hu2
  have h2 : 0 ≤ ∑ k : Fin K, (u ᵥ* H) k ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  linarith

/-- Symmetry of the inverse `((1 / SNR) I + H Hᵀ)⁻¹` for `0 < SNR`. -/
theorem inv_invSmrOneAddMulTranspose_isSymm {M K : ℕ}
    (H : Matrix (Fin (M + M)) (Fin K) ℝ) (snr : ℝ) :
    ((snr⁻¹ • (1 : Matrix (Fin (M + M)) (Fin (M + M)) ℝ) + H * Hᵀ)⁻¹).IsSymm := by
  rw [Matrix.IsSymm, Matrix.transpose_nonsing_inv]
  exact congrArg Inv.inv (invSmrOneAddMulTranspose_isSymm H snr).eq

/-- Completing-the-square identity for `DMSE(a, b) - DMSE(a, b_opt)` (`isit_arXiv2.tex:345-351`):
`DMSE(a, b) - DMSE(a, b_opt) = (1 + 2 σ_q^2) (b - b_opt)ᵀ ((1 / SNR) I + H Hᵀ) (b - b_opt)`. -/
theorem dmse_sub_optimalEqualizer_eq {M K : ℕ}
    (H : Matrix (Fin (M + M)) (Fin K) ℝ) (sq : ℝ) {snr : ℝ} (hsnr : 0 < snr)
    (a : Fin K → ℝ) (b : Fin (M + M) → ℝ) :
    dmse H sq snr a b - dmse H sq snr a (optimalEqualizer H snr a) =
      (1 + 2 * sq) *
        ((b - optimalEqualizer H snr a) ⬝ᵥ
          ((snr⁻¹ • (1 : Matrix (Fin (M + M)) (Fin (M + M)) ℝ) + H * Hᵀ) *ᵥ
            (b - optimalEqualizer H snr a))) := by
  let A : Matrix (Fin (M + M)) (Fin (M + M)) ℝ :=
    snr⁻¹ • (1 : Matrix (Fin (M + M)) (Fin (M + M)) ℝ) + H * Hᵀ
  have hA_pd : A.PosDef := invSmrOneAddMulTranspose_posDef H hsnr
  have hA_symm : A.IsSymm := invSmrOneAddMulTranspose_isSymm H snr
  have hA_det : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hA_pd.isUnit
  let bOpt := optimalEqualizer H snr a
  have hAbOpt : A *ᵥ bOpt = H *ᵥ a := by
    rw [show bOpt = A⁻¹ *ᵥ (H *ᵥ a) from optimalEqualizer_def H snr a, Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv A hA_det, Matrix.one_mulVec]
  have hquad : ∀ u : Fin (M + M) → ℝ,
      (∑ k : Fin K, ((u ᵥ* H) k - a k) ^ 2) + snr⁻¹ * ∑ r : Fin (M + M), u r ^ 2 =
        u ⬝ᵥ (A *ᵥ u) - 2 * (u ⬝ᵥ (H *ᵥ a)) + a ⬝ᵥ a := fun u ↦ by
    have h1 : ∑ k : Fin K, ((u ᵥ* H) k - a k) ^ 2 =
        u ⬝ᵥ ((H * Hᵀ) *ᵥ u) - 2 * (u ⬝ᵥ (H *ᵥ a)) + a ⬝ᵥ a := by
      simp only [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, dotProduct, Matrix.mulVec,
        Matrix.vecMul, Matrix.mul_apply, Matrix.transpose_apply, Finset.mul_sum, Finset.sum_mul]
      have hsq1 : ∑ k : Fin K, (∑ r : Fin (M + M), u r * H r k) ^ 2 =
          ∑ x : Fin (M + M), ∑ x_1 : Fin (M + M), ∑ i : Fin K, u x * (H x i * H x_1 i * u x_1) := by
        simp_rw [_root_.sq, Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun r' _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
      have hcross : ∑ k : Fin K, ∑ r : Fin (M + M), 2 * (u r * H r k) * a k =
          ∑ x : Fin (M + M), ∑ i : Fin K, 2 * (u x * (H x i * a i)) := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
      have ha2 : ∑ k : Fin K, a k ^ 2 = ∑ k : Fin K, a k * a k := by
        simp_rw [_root_.sq]
      rw [hsq1, hcross, ha2]
    have h2 : snr⁻¹ * ∑ r : Fin (M + M), u r ^ 2 =
        u ⬝ᵥ ((snr⁻¹ • (1 : Matrix (Fin (M + M)) (Fin (M + M)) ℝ)) *ᵥ u) := by
      simp only [dotProduct, Matrix.mulVec, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
        Finset.mul_sum, _root_.sq]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [Finset.sum_eq_single r]
      · simp; ring
      · intro r' _ hr'
        simp [hr'.symm]
      · intro hr
        exact absurd (Finset.mem_univ r) hr
    rw [h1, h2, Matrix.add_mulVec, dotProduct_add]
    ring
  rw [dmse_def, dmse_def, hquad b, hquad bOpt]
  have hsymm_bilinear : (b - bOpt) ⬝ᵥ (A *ᵥ (b - bOpt)) =
      b ⬝ᵥ (A *ᵥ b) - 2 * (b ⬝ᵥ (A *ᵥ bOpt)) + bOpt ⬝ᵥ (A *ᵥ bOpt) := by
    have hcomm : bOpt ⬝ᵥ (A *ᵥ b) = b ⬝ᵥ (A *ᵥ bOpt) := by
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hA_symm.eq, dotProduct_comm]
    rw [Matrix.mulVec_sub, sub_dotProduct, dotProduct_sub, dotProduct_sub, hcomm]
    ring
  rw [hsymm_bilinear, hAbOpt]
  ring

/-- **Theorem 1 (Optimality)** (Eq. (9), `isit_arXiv2.tex:337-355`): for any given
coefficient vector `a`, `b_opt = ((1 / SNR) I + H Hᵀ)⁻¹ H a` globally minimizes `DMSE(a, b)`
over all `b ∈ ℝ^{2M}` whenever `0 ≤ 1 + 2 σ_q^2` and `0 < SNR`. -/
theorem dmse_optimalEqualizer_le {M K : ℕ}
    (H : Matrix (Fin (M + M)) (Fin K) ℝ) {sq : ℝ} (hsq : 0 ≤ 1 + 2 * sq)
    {snr : ℝ} (hsnr : 0 < snr) (a : Fin K → ℝ) (b : Fin (M + M) → ℝ) :
    dmse H sq snr a (optimalEqualizer H snr a) ≤ dmse H sq snr a b := by
  have hdiff := dmse_sub_optimalEqualizer_eq H sq hsnr a b
  have hpos := (invSmrOneAddMulTranspose_posDef H hsnr).posSemidef.dotProduct_mulVec_nonneg
    (b - optimalEqualizer H snr a)
  have hnonneg : 0 ≤ dmse H sq snr a b - dmse H sq snr a (optimalEqualizer H snr a) := by
    rw [hdiff]
    exact mul_nonneg hsq hpos
  linarith

/-- **Theorem 1 (Uniqueness)** (Eq. (9), `isit_arXiv2.tex:337-355`): when `0 < 1 + 2 σ_q^2`
and `0 < SNR`, `DMSE(a, b) = DMSE(a, b_opt)` holds if and only if `b = b_opt`. -/
theorem dmse_eq_dmse_optimalEqualizer_iff {M K : ℕ}
    (H : Matrix (Fin (M + M)) (Fin K) ℝ) {sq : ℝ} (hsq : 0 < 1 + 2 * sq)
    {snr : ℝ} (hsnr : 0 < snr) (a : Fin K → ℝ) (b : Fin (M + M) → ℝ) :
    dmse H sq snr a b = dmse H sq snr a (optimalEqualizer H snr a) ↔
      b = optimalEqualizer H snr a := by
  constructor
  · intro heq
    have hdiff := dmse_sub_optimalEqualizer_eq H sq hsnr a b
    rw [heq, sub_self, eq_comm, mul_eq_zero, or_iff_right hsq.ne'] at hdiff
    by_contra hne
    have hlt := (invSmrOneAddMulTranspose_posDef H hsnr).dotProduct_mulVec_pos
      (sub_ne_zero.mpr hne)
    rw [star_trivial] at hlt
    linarith
  · rintro rfl; rfl

/-- Minimum DMSE in subtraction form (Eq. (11), `isit_arXiv2.tex:358-360`):
`DMSE(a, b_opt) = (1 + 2 σ_q^2) aᵀ [I - Hᵀ ((1 / SNR) I + H Hᵀ)⁻¹ H] a`. -/
theorem dmse_optimalEqualizer_eq_sub_form {M K : ℕ}
    (H : Matrix (Fin (M + M)) (Fin K) ℝ) (sq : ℝ) {snr : ℝ} (hsnr : 0 < snr)
    (a : Fin K → ℝ) :
    dmse H sq snr a (optimalEqualizer H snr a) =
      (1 + 2 * sq) *
        (a ⬝ᵥ (((1 : Matrix (Fin K) (Fin K) ℝ) -
          Hᵀ * (snr⁻¹ • (1 : Matrix (Fin (M + M)) (Fin (M + M)) ℝ) + H * Hᵀ)⁻¹ * H) *ᵥ a)) := by
  let A : Matrix (Fin (M + M)) (Fin (M + M)) ℝ :=
    snr⁻¹ • (1 : Matrix (Fin (M + M)) (Fin (M + M)) ℝ) + H * Hᵀ
  have hA_pd : A.PosDef := invSmrOneAddMulTranspose_posDef H hsnr
  have hA_det : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hA_pd.isUnit
  have hdiff := dmse_sub_optimalEqualizer_eq H sq hsnr a 0
  have h0 : dmse H sq snr a 0 = (1 + 2 * sq) * (a ⬝ᵥ a) := by
    rw [dmse_def]
    simp only [Matrix.zero_vecMul, Pi.zero_apply, zero_sub, neg_mul_neg, Finset.sum_const_zero,
      mul_zero, add_zero, dotProduct, _root_.sq]
  rw [h0, zero_sub, neg_dotProduct, Matrix.mulVec_neg, dotProduct_neg, neg_neg] at hdiff
  change (1 + 2 * sq) * (a ⬝ᵥ a) - dmse H sq snr a (optimalEqualizer H snr a) =
    (1 + 2 * sq) * (optimalEqualizer H snr a ⬝ᵥ (A *ᵥ optimalEqualizer H snr a)) at hdiff
  have hbOpt_quad : optimalEqualizer H snr a ⬝ᵥ (A *ᵥ optimalEqualizer H snr a) =
      a ⬝ᵥ ((Hᵀ * A⁻¹ * H) *ᵥ a) := by
    have hAb : A *ᵥ optimalEqualizer H snr a = H *ᵥ a := by
      rw [optimalEqualizer_def]
      change A *ᵥ (A⁻¹ *ᵥ (H *ᵥ a)) = H *ᵥ a
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv A hA_det, Matrix.one_mulVec]
    have hHa : H *ᵥ a = a ᵥ* Hᵀ := by
      have hmt := Matrix.mulVec_transpose Hᵀ a
      rw [Matrix.transpose_transpose] at hmt
      exact hmt
    rw [hAb, optimalEqualizer_def]
    change (A⁻¹ *ᵥ (H *ᵥ a)) ⬝ᵥ (H *ᵥ a) = a ⬝ᵥ ((Hᵀ * A⁻¹ * H) *ᵥ a)
    calc (A⁻¹ *ᵥ (H *ᵥ a)) ⬝ᵥ (H *ᵥ a)
        = (H *ᵥ a) ⬝ᵥ (A⁻¹ *ᵥ (H *ᵥ a)) := dotProduct_comm _ _
      _ = (a ᵥ* Hᵀ) ⬝ᵥ (A⁻¹ *ᵥ (H *ᵥ a)) := congr_arg (· ⬝ᵥ (A⁻¹ *ᵥ (H *ᵥ a))) hHa
      _ = a ⬝ᵥ (Hᵀ *ᵥ (A⁻¹ *ᵥ (H *ᵥ a))) := (Matrix.dotProduct_mulVec a Hᵀ _).symm
      _ = a ⬝ᵥ ((Hᵀ * A⁻¹ * H) *ᵥ a) := by
            rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  rw [hbOpt_quad] at hdiff
  have hsub : dmse H sq snr a (optimalEqualizer H snr a) =
      (1 + 2 * sq) * (a ⬝ᵥ a - a ⬝ᵥ ((Hᵀ * A⁻¹ * H) *ᵥ a)) := by
    rw [mul_sub, ← hdiff]
    ring
  rw [hsub, Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub]

/-- Woodbury matrix inversion identity (Eq. (12), `isit_arXiv2.tex:361-365`):
`I - Hᵀ ((1 / SNR) I + H Hᵀ)⁻¹ H = (I + SNR Hᵀ H)⁻¹`. -/
theorem one_sub_transpose_mul_inv_eq_inv_one_add {M K : ℕ}
    (H : Matrix (Fin (M + M)) (Fin K) ℝ) {snr : ℝ} (hsnr : 0 < snr) :
    (1 : Matrix (Fin K) (Fin K) ℝ) -
        Hᵀ * (snr⁻¹ • (1 : Matrix (Fin (M + M)) (Fin (M + M)) ℝ) + H * Hᵀ)⁻¹ * H =
      ((1 : Matrix (Fin K) (Fin K) ℝ) + snr • (Hᵀ * H))⁻¹ := by
  let A : Matrix (Fin (M + M)) (Fin (M + M)) ℝ :=
    snr⁻¹ • (1 : Matrix (Fin (M + M)) (Fin (M + M)) ℝ) + H * Hᵀ
  have hA_pd : A.PosDef := invSmrOneAddMulTranspose_posDef H hsnr
  have hA_det : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hA_pd.isUnit
  have hAA : A * A⁻¹ = 1 := Matrix.mul_nonsing_inv A hA_det
  have hsnrA : snr • A = (1 : Matrix (Fin (M + M)) (Fin (M + M)) ℝ) + snr • (H * Hᵀ) := by
    change snr • (snr⁻¹ • 1 + H * Hᵀ) = 1 + snr • (H * Hᵀ)
    rw [smul_add, smul_smul, mul_inv_cancel₀ hsnr.ne', one_smul]
  refine (Matrix.inv_eq_right_inv ?_).symm
  calc ((1 : Matrix (Fin K) (Fin K) ℝ) + snr • (Hᵀ * H)) * (1 - Hᵀ * A⁻¹ * H)
      = (1 + snr • (Hᵀ * H)) * 1 - (1 + snr • (Hᵀ * H)) * (Hᵀ * A⁻¹ * H) :=
          Matrix.mul_sub _ _ _
    _ = 1 + snr • (Hᵀ * H) - (Hᵀ * A⁻¹ * H + snr • (Hᵀ * H) * (Hᵀ * A⁻¹ * H)) := by
          rw [Matrix.mul_one, Matrix.add_mul, Matrix.one_mul]
    _ = 1 + snr • (Hᵀ * H) - Hᵀ * ((1 + snr • (H * Hᵀ)) * A⁻¹) * H := by
          congr 1
          simp only [Matrix.add_mul, Matrix.one_mul, Matrix.mul_add, Matrix.smul_mul,
            Matrix.mul_smul, Matrix.mul_assoc]
    _ = 1 + snr • (Hᵀ * H) - snr • (Hᵀ * (A * A⁻¹) * H) := by
          rw [← hsnrA, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul]
    _ = 1 := by
          rw [hAA, Matrix.mul_one, add_sub_cancel_right]

/-- Minimum DMSE in Woodbury form (Eq. (12), `isit_arXiv2.tex:363-365`):
`DMSE(a, b_opt) = (1 + 2 σ_q^2) aᵀ (I + SNR Hᵀ H)⁻¹ a`. -/
theorem dmse_optimalEqualizer_eq_woodbury_form {M K : ℕ}
    (H : Matrix (Fin (M + M)) (Fin K) ℝ) (sq : ℝ) {snr : ℝ} (hsnr : 0 < snr)
    (a : Fin K → ℝ) :
    dmse H sq snr a (optimalEqualizer H snr a) =
      (1 + 2 * sq) * coeffObjective H snr a := by
  rw [dmse_optimalEqualizer_eq_sub_form H sq hsnr a,
    one_sub_transpose_mul_inv_eq_inv_one_add H hsnr, coeffObjective_def]

end LayerOneEqualizationAndTheorem1

section RemarksOneAndTwo

/-- **Remark 1** (`isit_arXiv2.tex:369-371`): whenever the effective decoding noise lies in the
fundamental decision region `Ω(Q_Λ)` (`quantizerVoronoiRegion G hG`) and `a ∈ ℤ^K`, the lattice
decoder recovers the exact integer combination `Q_Λ(√((1 + 2 σ_q^2)/P) bᵀ Y) = aᵀ ΔW̄`. -/
theorem decodedLatticePoint_eq_integerComb_of_noise_mem_voronoi {M K s : ℕ}
    (G : Matrix (Fin s) (Fin s) ℝ) (hG : G.det ≠ 0) {P sq : ℝ}
    (hP : 0 < P) (hsq : 0 < 1 + 2 * sq)
    (H : Matrix (Fin (M + M)) (Fin K) ℝ) (aInt : Fin K → ℤ) (b : Fin (M + M) → ℝ)
    (WBar X : Matrix (Fin K) (Fin s) ℝ) (Z : Matrix (Fin (M + M)) (Fin s) ℝ)
    (hX : X = Real.sqrt (P / (1 + 2 * sq)) • WBar)
    (hWBar : ∀ k : Fin K, WithLp.toLp 2 (WBar k) ∈ generatorLattice G)
    (hnoise : effectiveDecodingNoise P sq H (fun k ↦ (aInt k : ℝ)) b X Z ∈
      quantizerVoronoiRegion G hG) :
    decodedLatticePoint (latticeQuantizer G hG) P sq b (realReceivedSignal H X Z) =
      WithLp.toLp 2 ((fun k ↦ (aInt k : ℝ)) ᵥ* WBar) := by
  have hcomb_mem : WithLp.toLp 2 ((fun k ↦ (aInt k : ℝ)) ᵥ* WBar) ∈ generatorLattice G := by
    have heq : WithLp.toLp 2 ((fun k ↦ (aInt k : ℝ)) ᵥ* WBar) =
        ∑ k : Fin K, aInt k • WithLp.toLp 2 (WBar k) := by
      ext j
      simp [Matrix.vecMul, dotProduct, Finset.sum_apply, zsmul_eq_mul]
    rw [heq]
    exact (generatorLattice G).sum_mem fun k _ ↦ generatorLattice_zsmul_mem G (aInt k) (hWBar k)
  rw [decodedLatticePoint_def,
    equalizedScaledSignal_eq_integerComb_add_noise hP hsq H (fun k ↦ (aInt k : ℝ)) b WBar X Z hX,
    add_comm, latticeQuantizer_map_add_mem G hG _ hcomb_mem]
  rw [quantizerVoronoiRegion_def, InformationTheory.mem_quantizerRegion_iff] at hnoise
  rw [hnoise, zero_add]

/-- **Remark 2** (`isit_arXiv2.tex:373-376`): any lattice decoding error
`e_dec = u_dec - u_target` propagates purely additively into the global model estimate as
`Δw_G(u_dec) = Δw_G(u_target) + (1 / (η 1ᵀ a)) e_dec`. -/
theorem globalUpdateEstimate_of_decodingError {K s : ℕ}
    (uDec uTarget : EuclideanSpace ℝ (Fin s))
    (d : Fin K → EuclideanSpace ℝ (Fin s)) (ϑ : Fin K → ℝ) (a : Fin K → ℝ) (η : ℝ) :
    globalUpdateEstimate uDec d ϑ a η =
      globalUpdateEstimate uTarget d ϑ a η +
        ((η * ∑ k : Fin K, a k)⁻¹) • (uDec - uTarget) := by
  ext j
  simp only [globalUpdateEstimate_def, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply,
    smul_eq_mul]
  ring

end RemarksOneAndTwo

section LayerTwoAggregationAndTheorem2

/-- Exact global model update error decomposition (Eq. (14), `isit_arXiv2.tex:392-398`):
when decoding succeeds (`u_dec = ∑_k a_k Δw̄_k`),
`Δw_G = (1 / (1ᵀ a)) ∑_k a_k Δw_k + (∑_k a_k Δŵ_k + ∑_k a_k ε_k) / (η 1ᵀ a) -
(∑_k a_k σ_k Δŵ_k) / (1ᵀ a)`. -/
theorem globalUpdateEstimate_error_decomposition {K s : ℕ}
    (Q : EuclideanSpace ℝ (Fin s) → EuclideanSpace ℝ (Fin s))
    (Δw d : Fin K → EuclideanSpace ℝ (Fin s)) (a : Fin K → ℝ) (η : ℝ)
    (hσ : ∀ k : Fin K, empiricalStd (Δw k) ≠ 0) :
    let uDec := ∑ k : Fin K, a k • quantizedUpdate Q (normalizeUpdate (Δw k)) (d k)
    globalUpdateEstimate uDec d (fun k ↦ empiricalMean (Δw k)) a η =
      ((∑ k : Fin K, a k)⁻¹) • (∑ k : Fin K, a k • Δw k) +
        ((η * ∑ k : Fin K, a k)⁻¹) •
          ((∑ k : Fin K, a k • normalizeUpdate (Δw k)) +
            (∑ k : Fin K, a k • quantizationError Q (normalizeUpdate (Δw k)) (d k))) -
        ((∑ k : Fin K, a k)⁻¹) •
          (∑ k : Fin K, a k • (empiricalStd (Δw k) • normalizeUpdate (Δw k))) := by
  dsimp only
  have hQdiff : (∑ k : Fin K, a k • quantizedUpdate Q (normalizeUpdate (Δw k)) (d k)) -
      (∑ k : Fin K, a k • d k) =
      (∑ k : Fin K, a k • normalizeUpdate (Δw k)) +
        (∑ k : Fin K, a k • quantizationError Q (normalizeUpdate (Δw k)) (d k)) := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← smul_sub, ← smul_add, quantizedUpdate_sub_dither]
  have hw_decomp : (∑ k : Fin K, a k • Δw k) =
      (∑ k : Fin K, a k • (empiricalStd (Δw k) • normalizeUpdate (Δw k))) +
        (∑ k : Fin K, a k * empiricalMean (Δw k)) •
          WithLp.toLp 2 (fun _ : Fin s ↦ (1 : ℝ)) := by
    rw [Finset.sum_smul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    conv_lhs => rw [eq_empiricalStd_smul_normalizeUpdate_add_mean (Δw k) (hσ k)]
    rw [smul_add, mul_smul]
  rw [globalUpdateEstimate_def, hQdiff, hw_decomp]
  ext j
  simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
  ring

/-- Spatial entrywise sum conservation of the global model update estimate (`isit_arXiv2.tex:388`):
for `0 < s`,
`∑_{j=1}^s (Δw_G)_j = ∑_{j=1}^s ((1 / (1ᵀ a)) ∑_k a_k Δw_k)_j +
(1 / (η 1ᵀ a)) ∑_k a_k ∑_{j=1}^s (ε_k)_j`.
In particular, when `𝔼[ε_k] = 0` (`integral_quantizationError_eq_zero`), the estimator is
unbiased (`isit_arXiv2.tex:388`). -/
theorem sum_globalUpdateEstimate_eq {K s : ℕ} (hs : 0 < s)
    (Q : EuclideanSpace ℝ (Fin s) → EuclideanSpace ℝ (Fin s))
    (Δw d : Fin K → EuclideanSpace ℝ (Fin s)) (a : Fin K → ℝ) (η : ℝ)
    (hσ : ∀ k : Fin K, empiricalStd (Δw k) ≠ 0) :
    let uDec := ∑ k : Fin K, a k • quantizedUpdate Q (normalizeUpdate (Δw k)) (d k)
    ∑ j : Fin s, globalUpdateEstimate uDec d (fun k ↦ empiricalMean (Δw k)) a η j =
      (∑ j : Fin s, (((∑ k : Fin K, a k)⁻¹) • (∑ k : Fin K, a k • Δw k)) j) +
        (η * ∑ k : Fin K, a k)⁻¹ *
          ∑ k : Fin K, a k *
            ∑ j : Fin s, quantizationError Q (normalizeUpdate (Δw k)) (d k) j := by
  dsimp only
  rw [globalUpdateEstimate_error_decomposition Q Δw d a η hσ]
  simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
    Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  have h1 : ∑ j : Fin s, (∑ k : Fin K, a k • normalizeUpdate (Δw k)).ofLp j =
      ∑ k : Fin K, a k * ∑ j : Fin s, normalizeUpdate (Δw k) j := by
    simp only [WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, smul_eq_mul]
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum]
  have h2 : ∑ j : Fin s,
      (∑ k : Fin K, a k • (empiricalStd (Δw k) • normalizeUpdate (Δw k))).ofLp j =
      ∑ k : Fin K, a k * (empiricalStd (Δw k) * ∑ j : Fin s, normalizeUpdate (Δw k) j) := by
    simp only [WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, smul_eq_mul]
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum]
  have h3 : ∑ j : Fin s,
      (∑ k : Fin K, a k • quantizationError Q (normalizeUpdate (Δw k)) (d k)).ofLp j =
      ∑ k : Fin K, a k * ∑ j : Fin s, quantizationError Q (normalizeUpdate (Δw k)) (d k) j := by
    simp only [WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, smul_eq_mul]
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum]
  have hzero1 : ∑ k : Fin K, a k * ∑ j : Fin s, normalizeUpdate (Δw k) j = 0 :=
    Finset.sum_eq_zero fun k _ ↦ by rw [sum_normalizeUpdate_eq_zero hs, mul_zero]
  have hzero2 : ∑ k : Fin K, a k * (empiricalStd (Δw k) * ∑ j : Fin s, normalizeUpdate (Δw k) j) =
      0 :=
    Finset.sum_eq_zero fun k _ ↦ by rw [sum_normalizeUpdate_eq_zero hs, mul_zero, mul_zero]
  rw [h1, h2, h3, hzero1, hzero2]
  simp only [zero_add, mul_zero, sub_zero]

/-- Completing-the-square identity for `QMSE(a, η) - QMSE(a, η_opt)`
(`isit_arXiv2.tex:440-454`):
`QMSE(a, η) - QMSE(a, η_opt) = ((1 + σ_q^2) ‖a‖^2 / (1ᵀ a)^2) (1 / η - 1 / η_opt)^2`. -/
theorem qmse_sub_optimalEta_eq {K : ℕ} {sq : ℝ} (hsq : 0 < 1 + sq)
    (σ a : Fin K → ℝ) (ha : ∑ k : Fin K, a k ^ 2 ≠ 0) (η : ℝ) :
    qmse sq σ a η - qmse sq σ a (optimalEta sq σ a) =
      ((∑ k : Fin K, a k) ^ 2)⁻¹ * ((1 + sq) * ∑ k : Fin K, a k ^ 2) *
        (η⁻¹ - (optimalEta sq σ a)⁻¹) ^ 2 := by
  set S0 : ℝ := ∑ k : Fin K, a k ^ 2
  set S1 : ℝ := ∑ k : Fin K, a k ^ 2 * σ k
  set S2 : ℝ := ∑ k : Fin K, a k ^ 2 * σ k ^ 2
  have hC : (1 + sq) * S0 ≠ 0 := mul_ne_zero hsq.ne' ha
  have hquad : ∀ u : ℝ,
      (∑ k : Fin K, a k ^ 2 * (u - σ k) ^ 2) + u ^ 2 * S0 * sq =
        ((1 + sq) * S0) * (u - S1 / ((1 + sq) * S0)) ^ 2 +
          (S2 - S1 ^ 2 / ((1 + sq) * S0)) := fun u ↦ by
    have hexp : ∑ k : Fin K, a k ^ 2 * (u - σ k) ^ 2 =
        S0 * u ^ 2 - 2 * S1 * u + S2 := by
      simp only [sub_sq, mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        ← Finset.sum_mul]
      have hmid : ∑ k : Fin K, a k ^ 2 * (2 * u * σ k) = 2 * S1 * u := by
        simp only [S1, Finset.mul_sum, Finset.sum_mul]
        exact Finset.sum_congr rfl fun k _ ↦ by ring
      rw [hmid]
    rw [hexp]
    have hsq_id : ((1 + sq) * S0) * (u - S1 / ((1 + sq) * S0)) ^ 2 +
        (S2 - S1 ^ 2 / ((1 + sq) * S0)) =
        ((1 + sq) * S0) * u ^ 2 - 2 * S1 * u + S2 := by
      have h1 : ((1 + sq) * S0) * (S1 / ((1 + sq) * S0)) = S1 := mul_div_cancel₀ S1 hC
      have h2 : ((1 + sq) * S0) * (S1 / ((1 + sq) * S0)) ^ 2 = S1 ^ 2 / ((1 + sq) * S0) := by
        rw [div_pow, _root_.sq ((1 + sq) * S0),
          show ((1 + sq) * S0) * (S1 ^ 2 / (((1 + sq) * S0) * ((1 + sq) * S0))) =
            (((1 + sq) * S0) * S1 ^ 2) / (((1 + sq) * S0) * ((1 + sq) * S0)) by ring,
          mul_div_mul_left _ _ hC]
      calc ((1 + sq) * S0) * (u - S1 / ((1 + sq) * S0)) ^ 2 + (S2 - S1 ^ 2 / ((1 + sq) * S0))
          = ((1 + sq) * S0) * u ^ 2 -
              2 * (((1 + sq) * S0) * (S1 / ((1 + sq) * S0))) * u +
              ((1 + sq) * S0) * (S1 / ((1 + sq) * S0)) ^ 2 + S2 -
              S1 ^ 2 / ((1 + sq) * S0) := by ring
        _ = ((1 + sq) * S0) * u ^ 2 - 2 * S1 * u + S2 := by rw [h1, h2]; ring
    rw [hsq_id]
    ring
  have hopt_inv : (optimalEta sq σ a)⁻¹ = S1 / ((1 + sq) * S0) := by
    rw [optimalEta_def, inv_div]
  rw [qmse_def, qmse_def, hquad η⁻¹, hquad (optimalEta sq σ a)⁻¹, hopt_inv, sub_self,
    zero_pow two_ne_zero, mul_zero, zero_add]
  ring

/-- Positivity of `optimalEta` when `0 < 1 + σ_q^2`, `0 < ∑_k a_k^2`, and
`0 < ∑_k a_k^2 σ_k` (`isit_arXiv2.tex:436`). -/
theorem optimalEta_pos {K : ℕ} {sq : ℝ} (hsq : 0 < 1 + sq) (σ a : Fin K → ℝ)
    (ha : 0 < ∑ k : Fin K, a k ^ 2) (hσa : 0 < ∑ k : Fin K, a k ^ 2 * σ k) :
    0 < optimalEta sq σ a := by
  rw [optimalEta_def]
  exact div_pos (mul_pos hsq ha) hσa

/-- **Theorem 2 (Optimality)** (`isit_arXiv2.tex:433-454`): for any given coefficient vector `a`
with `∑_k a_k^2 ≠ 0` and `0 < 1 + σ_q^2`,
`η_opt = ((1 + σ_q^2) ‖a‖^2) / (aᵀ diag(σ) a)` globally minimizes `QMSE(a, η)` over all `η ∈ ℝ`. -/
theorem qmse_optimalEta_le {K : ℕ} {sq : ℝ} (hsq : 0 < 1 + sq)
    (σ a : Fin K → ℝ) (ha : ∑ k : Fin K, a k ^ 2 ≠ 0) (η : ℝ) :
    qmse sq σ a (optimalEta sq σ a) ≤ qmse sq σ a η := by
  have hdiff := qmse_sub_optimalEta_eq hsq σ a ha η
  have ha_nonneg : 0 ≤ ∑ k : Fin K, a k ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hnonneg : 0 ≤ qmse sq σ a η - qmse sq σ a (optimalEta sq σ a) := by
    rw [hdiff]
    exact mul_nonneg (mul_nonneg (inv_nonneg.mpr (sq_nonneg _)) (mul_nonneg hsq.le ha_nonneg))
      (sq_nonneg _)
  linarith

/-- **Theorem 2 (Uniqueness)** (`isit_arXiv2.tex:433-454`): when `∑_k a_k ≠ 0`, `∑_k a_k^2 ≠ 0`,
and `0 < 1 + σ_q^2`, `QMSE(a, η) = QMSE(a, η_opt)` holds iff `η = η_opt`. -/
theorem qmse_eq_qmse_optimalEta_iff {K : ℕ} {sq : ℝ} (hsq : 0 < 1 + sq)
    (σ a : Fin K → ℝ) (hsumA : ∑ k : Fin K, a k ≠ 0) (ha : ∑ k : Fin K, a k ^ 2 ≠ 0)
    (η : ℝ) :
    qmse sq σ a η = qmse sq σ a (optimalEta sq σ a) ↔ η = optimalEta sq σ a := by
  constructor
  · intro heq
    have hdiff := qmse_sub_optimalEta_eq hsq σ a ha η
    rw [heq, sub_self, eq_comm, mul_eq_zero, mul_eq_zero] at hdiff
    rcases hdiff with (h1 | h2) | h3
    · exact absurd (inv_eq_zero.mp h1) (pow_ne_zero 2 hsumA)
    · exact absurd h2 (mul_ne_zero hsq.ne' ha)
    · exact inv_injective (sub_eq_zero.mp (sq_eq_zero_iff.mp h3))
  · rintro rfl; rfl

/-- Minimum QMSE formula (Eq. (19), `isit_arXiv2.tex:457-460`):
`QMSE(a, η_opt) = (1 / (1ᵀ a)^2) (aᵀ diag(σ^2) a - (aᵀ diag(σ) a)^2 / ((1 + σ_q^2) ‖a‖^2))`. -/
theorem qmse_optimalEta_eq {K : ℕ} {sq : ℝ} (hsq : 0 < 1 + sq)
    (σ a : Fin K → ℝ) (ha : ∑ k : Fin K, a k ^ 2 ≠ 0) :
    qmse sq σ a (optimalEta sq σ a) =
      ((∑ k : Fin K, a k) ^ 2)⁻¹ *
        ((∑ k : Fin K, a k ^ 2 * σ k ^ 2) -
          (∑ k : Fin K, a k ^ 2 * σ k) ^ 2 / ((1 + sq) * ∑ k : Fin K, a k ^ 2)) := by
  set S0 : ℝ := ∑ k : Fin K, a k ^ 2
  set S1 : ℝ := ∑ k : Fin K, a k ^ 2 * σ k
  set S2 : ℝ := ∑ k : Fin K, a k ^ 2 * σ k ^ 2
  have hC : (1 + sq) * S0 ≠ 0 := mul_ne_zero hsq.ne' ha
  have hopt_inv : (optimalEta sq σ a)⁻¹ = S1 / ((1 + sq) * S0) := by
    rw [optimalEta_def, inv_div]
  rw [qmse_def, hopt_inv]
  have hexp : (∑ k : Fin K, a k ^ 2 * (S1 / ((1 + sq) * S0) - σ k) ^ 2) +
      (S1 / ((1 + sq) * S0)) ^ 2 * S0 * sq = S2 - S1 ^ 2 / ((1 + sq) * S0) := by
    simp only [sub_sq, mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.sum_mul]
    have hmid : ∑ k : Fin K, a k ^ 2 * (2 * (S1 / ((1 + sq) * S0)) * σ k) =
        2 * (S1 / ((1 + sq) * S0)) * S1 := by
      simp only [S1, Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hmid]
    have h2 : (S1 / ((1 + sq) * S0)) ^ 2 * S0 * (1 + sq) = S1 ^ 2 / ((1 + sq) * S0) := by
      rw [div_pow, _root_.sq ((1 + sq) * S0),
        show (S1 ^ 2 / (((1 + sq) * S0) * ((1 + sq) * S0))) * S0 * (1 + sq) =
          (((1 + sq) * S0) * S1 ^ 2) / (((1 + sq) * S0) * ((1 + sq) * S0)) by ring,
        mul_div_mul_left _ _ hC]
    calc S0 * (S1 / ((1 + sq) * S0)) ^ 2 - 2 * (S1 / ((1 + sq) * S0)) * S1 + S2 +
          (S1 / ((1 + sq) * S0)) ^ 2 * S0 * sq
        = S2 - 2 * ((S1 / ((1 + sq) * S0)) * S1) +
            (S1 / ((1 + sq) * S0)) ^ 2 * S0 * (1 + sq) := by ring
      _ = S2 - 2 * (S1 ^ 2 / ((1 + sq) * S0)) + S1 ^ 2 / ((1 + sq) * S0) := by
          rw [h2]; congr 2; ring
      _ = S2 - S1 ^ 2 / ((1 + sq) * S0) := by ring
  rw [hexp]

/-- Nonnegativity of `QMSE(a, η_opt)` via Cauchy–Schwarz (Eq. (19), `isit_arXiv2.tex:459`). -/
theorem qmse_optimalEta_nonneg {K : ℕ} {sq : ℝ} (hsq : 0 ≤ sq)
    (σ a : Fin K → ℝ) (ha : ∑ k : Fin K, a k ^ 2 ≠ 0) :
    0 ≤ qmse sq σ a (optimalEta sq σ a) := by
  have h1sq : 0 < 1 + sq := by linarith
  have ha_pos : 0 < ∑ k : Fin K, a k ^ 2 :=
    (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _).lt_of_ne' ha
  rw [qmse_optimalEta_eq h1sq σ a ha]
  refine mul_nonneg (inv_nonneg.mpr (sq_nonneg _)) (sub_nonneg.mpr ?_)
  have hcs : (∑ k : Fin K, a k ^ 2 * σ k) ^ 2 ≤
      (∑ k : Fin K, a k ^ 2) * ∑ k : Fin K, a k ^ 2 * σ k ^ 2 := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin K))
      (fun k ↦ a k) (fun k ↦ a k * σ k)
    have h1 : (∑ i : Fin K, a i * (a i * σ i)) = ∑ k : Fin K, a k ^ 2 * σ k :=
      Finset.sum_congr rfl fun k _ ↦ by ring
    have h2 : (∑ i : Fin K, (a i * σ i) ^ 2) = ∑ k : Fin K, a k ^ 2 * σ k ^ 2 :=
      Finset.sum_congr rfl fun k _ ↦ by ring
    rw [h1, h2] at h
    exact h
  have hden : (∑ k : Fin K, a k ^ 2) ≤ (1 + sq) * ∑ k : Fin K, a k ^ 2 := by nlinarith
  have hnum : 0 ≤ (∑ k : Fin K, a k ^ 2) * ∑ k : Fin K, a k ^ 2 * σ k ^ 2 :=
    mul_nonneg ha_pos.le (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _))
  calc (∑ k : Fin K, a k ^ 2 * σ k) ^ 2 / ((1 + sq) * ∑ k : Fin K, a k ^ 2)
      ≤ ((∑ k : Fin K, a k ^ 2) * ∑ k : Fin K, a k ^ 2 * σ k ^ 2) /
          ((1 + sq) * ∑ k : Fin K, a k ^ 2) :=
        div_le_div_of_nonneg_right hcs (mul_nonneg h1sq.le ha_pos.le)
    _ ≤ ((∑ k : Fin K, a k ^ 2) * ∑ k : Fin K, a k ^ 2 * σ k ^ 2) /
          (∑ k : Fin K, a k ^ 2) :=
        div_le_div_of_nonneg_left hnum ha_pos hden
    _ = ∑ k : Fin K, a k ^ 2 * σ k ^ 2 := mul_div_cancel_left₀ _ ha

end LayerTwoAggregationAndTheorem2

section CoefficientSelectionConvexity

/-- Positive definiteness of `I + SNR Hᵀ H` for `0 ≤ SNR` (`isit_arXiv2.tex:470-476`). -/
theorem oneAddSnrTransposeMul_posDef {M K : ℕ}
    (H : Matrix (Fin (M + M)) (Fin K) ℝ) {snr : ℝ} (hsnr : 0 ≤ snr) :
    ((1 : Matrix (Fin K) (Fin K) ℝ) + snr • (Hᵀ * H)).PosDef := by
  have hsymm : ((1 : Matrix (Fin K) (Fin K) ℝ) + snr • (Hᵀ * H)).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_add,
      Matrix.transpose_one, Matrix.transpose_smul, Matrix.transpose_mul, Matrix.transpose_transpose]
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hsymm fun u hu ↦ ?_
  have hquad : star u ⬝ᵥ (((1 : Matrix (Fin K) (Fin K) ℝ) + snr • (Hᵀ * H)) *ᵥ u) =
      (∑ k : Fin K, u k ^ 2) + snr * ∑ r : Fin (M + M), (H *ᵥ u) r ^ 2 := by
    simp only [star_trivial, dotProduct, Matrix.mulVec, Matrix.add_apply, Matrix.one_apply,
      Matrix.smul_apply, Matrix.mul_apply, Matrix.transpose_apply, smul_eq_mul, _root_.sq]
    have h1 : (∑ k : Fin K, u k * ∑ k' : Fin K, (if k = k' then 1 else 0) * u k') =
        ∑ k : Fin K, u k * u k := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Finset.sum_eq_single k]
      · simp
      · intro k' _ hk'
        simp [hk'.symm]
      · intro hk
        exact absurd (Finset.mem_univ k) hk
    have h2 : (∑ k : Fin K, u k * ∑ k' : Fin K,
        (snr * ∑ r : Fin (M + M), H r k * H r k') * u k') =
        snr * ∑ r : Fin (M + M), (∑ k : Fin K, H r k * u k) * ∑ k' : Fin K, H r k' * u k' := by
      have hpull : (∑ k : Fin K, u k * ∑ k' : Fin K,
          (snr * ∑ r : Fin (M + M), H r k * H r k') * u k') =
          snr * ∑ k : Fin K, u k * ∑ k' : Fin K,
            (∑ r : Fin (M + M), Hᵀ k r * Hᵀ k' r) * u k' := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr (M := ℝ) rfl fun k _ ↦ ?_
        rw [← mul_assoc, mul_comm snr (u k), mul_assoc (u k), Finset.mul_sum (a := snr)]
        refine congr_arg (u k * ·) (Finset.sum_congr (M := ℝ) rfl fun k' _ ↦ ?_)
        simp only [Matrix.transpose_apply]
        ring
      rw [hpull, sum_quad_gram Hᵀ u]
      refine congr_arg (snr * ·) (Finset.sum_congr rfl fun r _ ↦ ?_)
      simp only [Matrix.transpose_apply]
      congr 1 <;> exact Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
    have hsplit : (∑ k : Fin K, u k * ∑ k' : Fin K,
          ((if k = k' then 1 else 0) + snr * ∑ r : Fin (M + M), H r k * H r k') * u k') =
          (∑ k : Fin K, u k * ∑ k' : Fin K, (if k = k' then 1 else 0) * u k') +
          (∑ k : Fin K, u k * ∑ k' : Fin K,
            (snr * ∑ r : Fin (M + M), H r k * H r k') * u k') := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [← mul_add, ← Finset.sum_add_distrib]
      exact congr_arg (u k * ·) (Finset.sum_congr rfl fun k' _ ↦ by ring)
    rw [hsplit, h1, h2]
  rw [hquad]
  have hu2 : 0 < ∑ k : Fin K, u k ^ 2 := by
    obtain ⟨k₀, hk₀⟩ := Function.ne_iff.mp hu
    exact Finset.sum_pos' (fun _ _ ↦ sq_nonneg _) ⟨k₀, Finset.mem_univ k₀, sq_pos_of_ne_zero hk₀⟩
  have hHu2 : 0 ≤ snr * ∑ r : Fin (M + M), (H *ᵥ u) r ^ 2 :=
    mul_nonneg hsnr (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  linarith

/-- Positive definiteness of `(I + SNR Hᵀ H)⁻¹` for `0 ≤ SNR` (`isit_arXiv2.tex:475`:
"since the matrix `(I + SNR Hᵀ H)⁻¹` is positive definite"). -/
theorem invOneAddSnrTransposeMul_posDef {M K : ℕ}
    (H : Matrix (Fin (M + M)) (Fin K) ℝ) {snr : ℝ} (hsnr : 0 ≤ snr) :
    (((1 : Matrix (Fin K) (Fin K) ℝ) + snr • (Hᵀ * H))⁻¹).PosDef :=
  (oneAddSnrTransposeMul_posDef H hsnr).inv

/-- Convexity of the relaxed feasible set `{a ∈ ℝ^K : ∀ k, 1 ≤ a_k}` (`isit_arXiv2.tex:473-475`). -/
theorem convex_coeffRelaxedSet (K : ℕ) : Convex ℝ (coeffRelaxedSet K) := by
  intro a ha b hb u v hu hv huv
  simp only [mem_coeffRelaxedSet_iff] at ha hb ⊢
  intro k
  calc 1 = u * 1 + v * 1 := by linarith
    _ ≤ u * a k + v * b k :=
      add_le_add (mul_le_mul_of_nonneg_left (ha k) hu) (mul_le_mul_of_nonneg_left (hb k) hv)

/-- Strict convexity of `a ↦ aᵀ (I + SNR Hᵀ H)⁻¹ a` on `ℝ^K` for `0 ≤ SNR`
(`isit_arXiv2.tex:473-476`). -/
theorem strictConvexOn_coeffObjective {M K : ℕ}
    (H : Matrix (Fin (M + M)) (Fin K) ℝ) {snr : ℝ} (hsnr : 0 ≤ snr) :
    StrictConvexOn ℝ Set.univ (coeffObjective H snr) := by
  let Q := ((1 : Matrix (Fin K) (Fin K) ℝ) + snr • (Hᵀ * H))⁻¹
  have hQ_pd : Q.PosDef := invOneAddSnrTransposeMul_posDef H hsnr
  have hQ_symm : Q.IsSymm := hQ_pd.isHermitian.eq
  refine ⟨convex_univ, fun a _ b _ hab u v hu hv huv ↦ ?_⟩
  have hid : (u • a + v • b) ⬝ᵥ (Q *ᵥ (u • a + v • b)) =
      u * (a ⬝ᵥ (Q *ᵥ a)) + v * (b ⬝ᵥ (Q *ᵥ b)) -
        (u * v) * ((a - b) ⬝ᵥ (Q *ᵥ (a - b))) := by
    have hcomm : b ⬝ᵥ (Q *ᵥ a) = a ⬝ᵥ (Q *ᵥ b) := by
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hQ_symm.eq, dotProduct_comm]
    have hu1 : u ^ 2 = u - u * v := by
      have : u = 1 - v := by linarith
      calc u ^ 2 = u * (1 - v) := by rw [← this, _root_.sq]
        _ = u - u * v := by ring
    have hv1 : v ^ 2 = v - u * v := by
      have : v = 1 - u := by linarith
      calc v ^ 2 = v * (1 - u) := by rw [← this, _root_.sq]
        _ = v - u * v := by ring
    simp only [Matrix.mulVec_add, Matrix.mulVec_sub, Matrix.mulVec_smul, add_dotProduct,
      sub_dotProduct, smul_dotProduct, dotProduct_add, dotProduct_sub, dotProduct_smul,
      smul_eq_mul, hcomm]
    calc u * (u * (a ⬝ᵥ (Q *ᵥ a)) + v * (a ⬝ᵥ (Q *ᵥ b))) +
          v * (u * (a ⬝ᵥ (Q *ᵥ b)) + v * (b ⬝ᵥ (Q *ᵥ b)))
        = u ^ 2 * (a ⬝ᵥ (Q *ᵥ a)) + 2 * (u * v) * (a ⬝ᵥ (Q *ᵥ b)) +
            v ^ 2 * (b ⬝ᵥ (Q *ᵥ b)) := by ring
      _ = (u - u * v) * (a ⬝ᵥ (Q *ᵥ a)) + 2 * (u * v) * (a ⬝ᵥ (Q *ᵥ b)) +
            (v - u * v) * (b ⬝ᵥ (Q *ᵥ b)) := by rw [hu1, hv1]
      _ = u * (a ⬝ᵥ (Q *ᵥ a)) + v * (b ⬝ᵥ (Q *ᵥ b)) -
            u * v * (a ⬝ᵥ (Q *ᵥ a) - a ⬝ᵥ (Q *ᵥ b) - (a ⬝ᵥ (Q *ᵥ b) - b ⬝ᵥ (Q *ᵥ b))) := by ring
  rw [coeffObjective_def, coeffObjective_def, coeffObjective_def, hid]
  have hpos : 0 < (u * v) * ((a - b) ⬝ᵥ (Q *ᵥ (a - b))) :=
    mul_pos (mul_pos hu hv) (hQ_pd.dotProduct_mulVec_pos (sub_ne_zero.mpr hab))
  simp only [smul_eq_mul]
  linarith

/-- Convexity of the relaxed integer-coefficient optimization problem on `{a ∈ ℝ^K : ∀ k, 1 ≤ a_k}`
(`isit_arXiv2.tex:473-476`). -/
theorem convexOn_coeffObjective_relaxedSet {M K : ℕ}
    (H : Matrix (Fin (M + M)) (Fin K) ℝ) {snr : ℝ} (hsnr : 0 ≤ snr) :
    ConvexOn ℝ (coeffRelaxedSet K) (coeffObjective H snr) :=
  ((strictConvexOn_coeffObjective H hsnr).convexOn).subset
    (Set.subset_univ _) (convex_coeffRelaxedSet K)

end CoefficientSelectionConvexity

end Papers.arxiv_2403_01023

end
