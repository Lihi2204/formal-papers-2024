module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rudrajit Das, Naman Agarwal, Sujay
   Sanghavi, Inderjit S. Dhillon, "Towards Quantifying the Preconditioning Effect of Adam",
   arXiv:2402.07114 (v1), https://arxiv.org/abs/2402.07114. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2402_07114.PerCoordinatePL
public import Papers.arxiv_2402_07114.UniformInit

import Mathlib.Analysis.Complex.ExponentialBounds
import Papers.arxiv_2402_07114.ScalarDecay
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm

/-!
# Gradient Descent and Adam on Diagonal Quadratics

Formalization of Section 4 (`thm5`, `thm3-diag`, `cor-2`) and Appendix D (`pf-2`, `lem1-sep30-2`,
`lem1-oct1-2`) of Rudrajit Das, Naman Agarwal, Sujay Sanghavi, and Inderjit S. Dhillon,
*Towards Quantifying the Preconditioning Effect of Adam* (`arXiv:2402.07114v1`, 2024).

The dimension lower bound, counterexample, and repaired bound (`lb-diag`, `lb-diag-pf`) live in
`DiagonalLowerBound.lean`.

## Main declarations

- `quadObj_diagonal_eq`, `quadGrad_diagonal_apply`: diagonal quadratic objective and gradient.
- `quadObj_hasLipschitzGrad`, `quadObj_isPolyakLojasiewicz`: `eigMax`-smoothness and `eigMin`-PL.
- `thm5`, `thm5_normalized`: folklore GD complexity `O(κ log(√κ ‖x₀ - x_*‖₂ / ε))`.
- `lem1_oct1_2`, `lem1_sep30_2`: diagonal Adam (`β₁ = 0`) admissibility and two-stage scalar decay.
- `thm3_diag_det`, `thm3_diag`, `thm3_diag_joint_witness`, `cor_2`: high-probability
  `O(κ_Adam log R log log R)` convergence, separation `κ_Adam < κ`, and uniform-box witness.

## Source correspondence

- `thm5` (`main-adam.tex` L147–150): `quadObj_hasLipschitzGrad`, `quadObj_isPolyakLojasiewicz`,
  `thm5`, `thm5_normalized`.
- `thm3-diag`, `cor-2`, `pf-2`, `lem1-sep30-2`, `lem1-oct1-2` (`main-adam.tex` L153–169, 939–1156):
  `lem1_oct1_2`, `lem1_sep30_2`, `thm3_diag_det`, `thm3_diag`, `thm3_diag_joint_witness`, `cor_2`.

-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2402_07114

open Matrix Finset MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace Matrix.Norms.L2Operator

/-! ### Quadratic smoothness, Polyak–Łojasiewicz, and folklore GD convergence (`thm5`) -/

section QuadSmoothPLAndGD

/-- Diagonal quadratic objective evaluation `f(x) = 1/2 ∑ i, lam i * (x i - xStar i)^2`. -/
theorem quadObj_diagonal_eq {d : ℕ} (lam : Fin d → ℝ) (xStar x : EuclideanSpace ℝ (Fin d)) :
    quadObj (diagonal lam) xStar x = (1 / 2 : ℝ) * ∑ i : Fin d, lam i * (x i - xStar i) ^ 2 := by
  rw [quadObj_def, PiLp.inner_apply]; congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hi : ((diagonal lam).toEuclideanLin (x - xStar)) i = lam i * (x i - xStar i) := by
    change ((diagonal lam) *ᵥ (x.ofLp - xStar.ofLp)) i = _; rw [mulVec_diagonal]; rfl
  simp only [RCLike.inner_apply, conj_trivial, PiLp.sub_apply, hi]; ring

/-- Diagonal quadratic gradient coordinate `(quadGrad (diagonal lam) xStar x) i`. -/
theorem quadGrad_diagonal_apply {d : ℕ} (lam : Fin d → ℝ)
    (xStar x : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    quadGrad (diagonal lam) xStar x i = lam i * (x i - xStar i) := by
  rw [quadGrad_apply, mulVec_diagonal]; rfl

/-- Every positive-definite quadratic objective `quadObj Q xStar` has `(eigMax hQ)`-Lipschitz
gradient `quadGrad Q xStar`. -/
theorem quadObj_hasLipschitzGrad {d : ℕ} [NeZero d] {Q : Matrix (Fin d) (Fin d) ℝ}
    (hQ : Q.PosDef) (xStar : EuclideanSpace ℝ (Fin d)) :
    TauCeti.HasLipschitzGrad (eigMax hQ) (quadObj Q xStar) (quadGrad Q xStar) := by
  refine ⟨(eigMax_pos hQ).le, fun x ↦ hasFDerivAt_quadObj hQ.isHermitian xStar x, fun x y ↦ ?_⟩
  rw [quadGrad_def, quadGrad_def, ← map_sub, sub_sub_sub_cancel_right, ← opNorm_posDef_eq_eigMax hQ]
  simpa [cstar_norm_def] using (toEuclideanCLM (n := Fin d) (𝕜 := ℝ) Q).le_opNorm (x - y)

/-- Every positive-definite quadratic objective `quadObj Q xStar` satisfies the
`(eigMin hQ)`-Polyak–Łojasiewicz inequality with minimum `0`. -/
theorem quadObj_isPolyakLojasiewicz {d : ℕ} [NeZero d] {Q : Matrix (Fin d) (Fin d) ℝ}
    (hQ : Q.PosDef) (xStar : EuclideanSpace ℝ (Fin d)) :
    TauCeti.IsPolyakLojasiewicz (eigMin hQ) 0 (quadObj Q xStar) (quadGrad Q xStar) := by
  refine ⟨eigMin_pos hQ, fun x ↦ ⟨quadObj_nonneg hQ.posSemidef xStar x, ?_⟩⟩
  let U : Matrix (Fin d) (Fin d) ℝ := hQ.isHermitian.eigenvectorUnitary
  let S : Matrix (Fin d) (Fin d) ℝ := diagonal fun i ↦ Real.sqrt (hQ.isHermitian.eigenvalues i)
  let w : EuclideanSpace ℝ (Fin d) := (S * Uᵀ).toEuclideanLin (x - xStar)
  have hS_sq : S * S = diagonal hQ.isHermitian.eigenvalues := by
    rw [diagonal_mul_diagonal]
    exact congrArg diagonal (funext fun i ↦ Real.mul_self_sqrt (hQ.eigenvalues_pos i).le)
  have hST : Sᵀ = S := diagonal_transpose _
  have hQ_fac : (U * S) * (S * Uᵀ) = Q := by
    have hsp : Q = U * diagonal hQ.isHermitian.eigenvalues * Uᵀ := by
      simpa [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
        conjTranspose_eq_transpose_of_trivial, Function.comp_def] using
        hQ.isHermitian.spectral_theorem
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc S, hS_sq, ← Matrix.mul_assoc, ← hsp]
  have hw_norm : ‖w‖ ^ 2 = 2 * quadObj Q xStar x := by
    have hin := Matrix.inner_toEuclideanLin_toEuclideanLin (S * Uᵀ) 1 (x - xStar)
    simp only [toLpLin_one, LinearMap.id_apply, Matrix.mul_one,
      conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul, Matrix.transpose_transpose,
      hST, real_inner_self_eq_norm_sq] at hin; rw [hQ_fac] at hin; rw [quadObj_def, ← hin]; ring
  have hg_norm : ‖quadGrad Q xStar x‖ ^ 2 =
      ∑ i : Fin d, hQ.isHermitian.eigenvalues i * ‖w i‖ ^ 2 := by
    have hUtU : Uᵀ * U = 1 := by
      simpa [U, Matrix.star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using
        Unitary.coe_star_mul_self hQ.isHermitian.eigenvectorUnitary
    have hin := Matrix.inner_toEuclideanLin_toEuclideanLin (U * S) 1 w
    simp only [toLpLin_one, LinearMap.id_apply, Matrix.mul_one,
      conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul, Matrix.mul_assoc,
      ← Matrix.mul_assoc Uᵀ, hUtU, Matrix.one_mul, hST, real_inner_self_eq_norm_sq] at hin
    rw [hS_sq] at hin
    have hg_eq : quadGrad Q xStar x = (U * S).toEuclideanLin w := by
      rw [quadGrad_def, show w = (S * Uᵀ).toEuclideanLin (x - xStar) from rfl,
        ← LinearMap.comp_apply, ← toLpLin_mul_same, hQ_fac]
    have hdiag : ⟪(diagonal hQ.isHermitian.eigenvalues).toEuclideanLin w, w⟫ =
        ∑ i : Fin d, ‖w i‖ ^ 2 * hQ.isHermitian.eigenvalues i :=
      re_inner_toEuclideanLin_diagonal_apply_self hQ.isHermitian.eigenvalues w
    rw [hg_eq, hin, real_inner_comm, hdiag]; exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  rw [sub_zero, show 2 * eigMin hQ * quadObj Q xStar x = eigMin hQ * (2 * quadObj Q xStar x)
    by ring, ← hw_norm, EuclideanSpace.norm_sq_eq, Finset.mul_sum, hg_norm]
  exact Finset.sum_le_sum fun i _ ↦
    mul_le_mul_of_nonneg_right (eigMin_le_eigenvalues hQ i) (sq_nonneg ‖w i‖)

/-- **Folklore gradient descent convergence on quadratics (`thm5`, `main-adam.tex` L147–150)**:
with step size `1 / eigMax hQ`, GD reaches `quadObj Q xStar x_Khat < ε ^ 2 / 2` in
`O(Q.l2CondNumber * max 0 (log (√(2 * eigMax hQ) * ‖x0 - xStar‖ / ε)))` steps. -/
theorem thm5 {d : ℕ} [NeZero d] {Q : Matrix (Fin d) (Fin d) ℝ} (hQ : Q.PosDef)
    (xStar x0 : EuclideanSpace ℝ (Fin d)) {ε : ℝ} (hε : 0 < ε) :
    let Khat : ℕ := Nat.ceil (Q.l2CondNumber * max 0 (Real.log (quadObj Q xStar x0 / (ε ^ 2 / 4))))
    quadObj Q xStar (gdIter (quadGrad Q xStar) (1 / eigMax hQ) x0 Khat) < ε ^ 2 / 2 ∧ (Khat : ℝ) ≤
      Q.l2CondNumber * max 0 (Real.log (2 * (Real.sqrt (eigMax hQ) * ‖x0 - xStar‖ / ε) ^ 2)) + 1 :=
    by
  intro Khat
  obtain ⟨hgd_val, hgd_K⟩ := thm_gd_plc (eigMax_pos hQ) (quadObj_hasLipschitzGrad hQ xStar)
    (quadObj_isPolyakLojasiewicz hQ xStar) (by positivity : 0 < ε ^ 2 / 4) (x0 := x0)
  simp only [sub_zero, ← l2CondNumber_posDef hQ] at hgd_val hgd_K
  refine ⟨hgd_val.trans_lt (by linarith only [sq_pos_of_pos hε]), hgd_K.trans ?_⟩
  have hquad0 : quadObj Q xStar x0 ≤ (1 / 2 : ℝ) * eigMax hQ * ‖x0 - xStar‖ ^ 2 := by
    have hlip := (quadObj_hasLipschitzGrad hQ xStar).lipschitz x0 xStar
    rw [quadGrad_self, sub_zero, quadGrad_def] at hlip; rw [quadObj_def]
    linarith [(real_inner_le_norm (x0 - xStar) (Q.toEuclideanLin (x0 - xStar))).trans
      (mul_le_mul_of_nonneg_left hlip (norm_nonneg _)),
      show ‖x0 - xStar‖ * (eigMax hQ * ‖x0 - xStar‖) = eigMax hQ * ‖x0 - xStar‖ ^ 2 by ring]
  have hratio : quadObj Q xStar x0 / (ε ^ 2 / 4) ≤
      2 * (Real.sqrt (eigMax hQ) * ‖x0 - xStar‖ / ε) ^ 2 :=
    (div_le_div_of_nonneg_right hquad0 (by positivity)).trans_eq
      (by rw [div_pow, mul_pow, Real.sq_sqrt (eigMax_pos hQ).le]; ring)
  have hlog_le : max 0 (Real.log (quadObj Q xStar x0 / (ε ^ 2 / 4))) ≤
      max 0 (Real.log (2 * (Real.sqrt (eigMax hQ) * ‖x0 - xStar‖ / ε) ^ 2)) := by
    rcases (quadObj_nonneg hQ.posSemidef xStar x0).eq_or_lt with h0 | hpos
    · rw [← h0, zero_div, Real.log_zero, max_self]; exact le_max_left _ _
    · exact max_le_max_left 0 (Real.log_le_log (div_pos hpos (by positivity)) hratio)
  exact add_le_add (mul_le_mul_of_nonneg_left hlog_le ((l2CondNumber_posDef hQ).symm ▸
    div_nonneg (eigMax_pos hQ).le (eigMin_pos hQ).le)) le_rfl

/-- Normalized specialization of `thm5` when `eigMin hQ = 1`, so `Q.l2CondNumber = eigMax hQ`. -/
theorem thm5_normalized {d : ℕ} [NeZero d] {Q : Matrix (Fin d) (Fin d) ℝ} (hQ : Q.PosDef)
    (hmin : eigMin hQ = 1) (xStar x0 : EuclideanSpace ℝ (Fin d)) {ε : ℝ} (hε : 0 < ε) :
    let Khat : ℕ := Nat.ceil (eigMax hQ * max 0 (Real.log (quadObj Q xStar x0 / (ε ^ 2 / 4))))
    quadObj Q xStar (gdIter (quadGrad Q xStar) (1 / eigMax hQ) x0 Khat) < ε ^ 2 / 2 ∧ (Khat : ℝ) ≤
      eigMax hQ * max 0 (Real.log (2 * (Real.sqrt (eigMax hQ) * ‖x0 - xStar‖ / ε) ^ 2)) + 1 := by
  have hκ : Q.l2CondNumber = eigMax hQ := by rw [l2CondNumber_posDef hQ, hmin, div_one]
  simpa only [hκ] using thm5 hQ xStar x0 hε

end QuadSmoothPLAndGD

/-! ### Per-coordinate admissibility and two-stage decay (`lem1-oct1-2`, `lem1-sep30-2`) -/

section DiagonalTwoStageDecay

/-- Per-coordinate continuous-descent duration and step-size admissibility (`lem1-oct1-2`,
`main-adam.tex` L1114–1156): both `ŵ_k^(i) ≥ α²` and `eq:84-jan16` hold for every `k : ℕ` with
`(k : ℝ) ≤ KtildeR`. -/
theorem lem1_oct1_2 {d : ℕ} [NeZero d] {lam : Fin d → ℝ} (hlam : ∀ i, 0 < lam i)
    {xStar x0 : EuclideanSpace ℝ (Fin d)} {B phi alpha beta2 : ℝ} {delta : ℕ → ℝ}
    (hB : 0 < B) (hz0 : infNorm (x0 - xStar) ≤ 3 * B) (hphi : 0 ≤ phi) (hα_pos : 0 < alpha)
    (hα_le : alpha ≤ max (3 * B) (phi / qMin (diagonal lam)) / Real.sqrt 2)
    (hβ2 : beta2 = 1 - alpha ^ 2 / (8 * (max (3 * B) (phi / qMin (diagonal lam))) ^ 2))
    (hδ : ∀ k, delta k = beta2 ^ ((k : ℝ) / 2) / Real.sqrt (2 * (1 - beta2)))
    (i : Fin d) (hi_pos : 0 < max ((x0 i - xStar i) ^ 2) ((phi / lam i) ^ 2)) :
    let M : ℝ := max (3 * B) (phi / qMin (diagonal lam))
    let z0i : ℝ := x0 i - xStar i
    let KtildeR : ℝ := Real.log (z0i ^ 2 / alpha ^ 2 +
        max (z0i ^ 2) ((phi / lam i) ^ 2) / (2 * (1 - beta2) * alpha ^ 2)) / Real.log (1 / beta2)
    beta2 ∈ Set.Ioo (1 / 2 : ℝ) 1 ∧ ∀ k : ℕ, (k : ℝ) ≤ KtildeR →
      alpha ^ 2 ≤ (∑ l ∈ Finset.range (k + 1), beta2 ^ (k - l) *
          (adamNoMomIter (quadGrad (diagonal lam) xStar) alpha beta2 phi delta x0 l i -
            xStar i) ^ 2) + max (z0i ^ 2) ((phi / lam i) ^ 2) * (delta k) ^ 2 ∧
        alpha * Real.sqrt (1 - beta2) * beta2 ^ (-((k + 1 : ℝ) / 2)) / (Real.sqrt 2 * M) ≤ 1 := by
  intro M z0i KtildeR
  set w : ℝ := max (z0i ^ 2) ((phi / lam i) ^ 2)
  have hM_pos : 0 < M := lt_max_of_lt_left (by linarith)
  have h1sub : 1 - beta2 = alpha ^ 2 / (8 * M ^ 2) := by rw [hβ2]; dsimp [M]; ring
  have h1sub_pos : 0 < 1 - beta2 := by rw [h1sub]; positivity
  have hβ2_half : (1 / 2 : ℝ) < beta2 := by
    have hα_sq := (pow_le_pow_left₀ hα_pos.le hα_le 2).trans_eq
      (by rw [div_pow, Real.sq_sqrt zero_le_two])
    linarith [show 1 - beta2 ≤ 1 / 16 by rw [h1sub, div_le_iff₀ (by positivity)]; linarith]
  have ⟨hβ2_pos, hβ2_lt⟩ : 0 < beta2 ∧ beta2 < 1 := ⟨by linarith, by linarith⟩
  refine ⟨⟨hβ2_half, hβ2_lt⟩, fun k hk ↦ ?_⟩
  have hexp : (beta2 ^ k)⁻¹ ≤ z0i ^ 2 / alpha ^ 2 + w / (2 * (1 - beta2) * alpha ^ 2) := by
    have hle := Real.exp_le_exp.mpr
      ((le_div_iff₀ (Real.log_pos ((one_lt_div hβ2_pos).mpr hβ2_lt))).mp hk)
    rw [Real.exp_log (add_pos_of_nonneg_of_pos (by positivity) (div_pos hi_pos (by positivity))),
      Real.exp_nat_mul, Real.exp_log (div_pos one_pos hβ2_pos)] at hle
    simpa only [one_div, inv_pow] using hle
  have hδ_sq : (delta k) ^ 2 = beta2 ^ k / (2 * (1 - beta2)) := by
    rw [hδ k, div_pow, Real.sq_sqrt (by positivity), ← Real.rpow_natCast _ 2,
      ← Real.rpow_mul hβ2_pos.le]; push_cast; rw [div_mul_cancel₀ _ two_ne_zero, Real.rpow_natCast]
  have hbase_le : alpha ^ 2 ≤ (z0i ^ 2 + w / (2 * (1 - beta2))) * beta2 ^ k := by
    have hmul := mul_le_mul_of_nonneg_right hexp (by positivity : 0 ≤ beta2 ^ k * alpha ^ 2)
    rwa [inv_mul_cancel_left₀ (pow_pos hβ2_pos k).ne',
      show (z0i ^ 2 / alpha ^ 2 + w / (2 * (1 - beta2) * alpha ^ 2)) * (beta2 ^ k * alpha ^ 2) =
        (z0i ^ 2 + w / (2 * (1 - beta2))) * beta2 ^ k by
        field_simp [hα_pos.ne', h1sub_pos.ne']] at hmul
  have hsum_ge : beta2 ^ k * z0i ^ 2 ≤ ∑ l ∈ Finset.range (k + 1), beta2 ^ (k - l) *
      (adamNoMomIter (quadGrad (diagonal lam) xStar) alpha beta2 phi delta x0 l i - xStar i) ^ 2 :=
      by
    have h0 := Finset.single_le_sum (f := fun l ↦ beta2 ^ (k - l) *
      (adamNoMomIter (quadGrad (diagonal lam) xStar) alpha beta2 phi delta x0 l i - xStar i) ^ 2)
      (fun l _ ↦ mul_nonneg (pow_nonneg hβ2_pos.le _) (sq_nonneg _))
      (Finset.mem_range.mpr (Nat.succ_pos k))
    simpa only [Nat.sub_zero, adamNoMomIter_zero, z0i] using h0
  refine ⟨by rw [hδ_sq]; linarith only [hbase_le, hsum_ge, show (z0i ^ 2 + w / (2 * (1 - beta2))) *
      beta2 ^ k = beta2 ^ k * z0i ^ 2 + w * (beta2 ^ k / (2 * (1 - beta2))) by ring], ?_⟩
  have hw_le : w ≤ M ^ 2 := max_le ((sq_abs z0i) ▸ pow_le_pow_left₀ (abs_nonneg _)
    ((abs_apply_le_infNorm (x0 - xStar) i).trans (hz0.trans (le_max_left _ _))) 2)
    (pow_le_pow_left₀ (div_nonneg hphi (hlam i).le) ((div_le_div_of_nonneg_left hphi
      (qMin_pos (PosDef.diagonal hlam)) ((qMin_le_diag (diagonal lam) i).trans_eq
        (diagonal_apply_eq lam i))).trans (le_max_right _ _)) 2)
  have hnum_le : z0i ^ 2 + w / (2 * (1 - beta2)) ≤ M ^ 2 / (1 - beta2) := by
    have hz_div : z0i ^ 2 ≤ w / (2 * (1 - beta2)) := (le_div_self (sq_nonneg _) (by positivity)
      (by linarith)).trans (div_le_div_of_nonneg_right (le_max_left _ _) (by positivity))
    linarith [hz_div, div_le_div_of_nonneg_right hw_le h1sub_pos.le, show w / (2 * (1 - beta2)) +
      w / (2 * (1 - beta2)) = w / (1 - beta2) by field_simp [h1sub_pos.ne']; ring]
  have hα_bound : alpha ^ 2 ≤ 2 * M ^ 2 * beta2 ^ (k + 1) / (1 - beta2) := by
    have hpow_le : beta2 ^ k ≤ 2 * beta2 ^ (k + 1) := by
      rw [pow_succ']
      linarith only [mul_le_mul_of_nonneg_right hβ2_half.le (pow_nonneg hβ2_pos.le k)]
    exact (hbase_le.trans (mul_le_mul_of_nonneg_right hnum_le (pow_nonneg hβ2_pos.le k))).trans
      ((mul_le_mul_of_nonneg_left hpow_le (by positivity)).trans_eq (by ring))
  have hrpow : (beta2 ^ (-((k + 1 : ℝ) / 2))) ^ 2 = (beta2 ^ (k + 1))⁻¹ := by
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hβ2_pos.le,
      show (-((k + 1 : ℝ) / 2)) * (2 : ℕ) = -((k : ℝ) + 1) by push_cast; ring,
      Real.rpow_neg hβ2_pos.le, Real.rpow_add_one hβ2_pos.ne', Real.rpow_natCast, pow_succ]
  refine le_of_sq_le_sq ?_ zero_le_one
  rw [div_pow, mul_pow, mul_pow, Real.sq_sqrt h1sub_pos.le, hrpow, mul_pow,
    Real.sq_sqrt zero_le_two, one_pow, div_le_one (by positivity)]
  have hpow_pos := pow_pos hβ2_pos (k + 1)
  have hmul := mul_le_mul_of_nonneg_right ((le_div_iff₀ h1sub_pos).mp hα_bound)
    (inv_nonneg.mpr hpow_pos.le)
  rwa [mul_assoc (2 * M ^ 2), mul_inv_cancel₀ hpow_pos.ne', mul_one] at hmul

/-- Two-stage scalar decay for diagonal Adam without momentum (`lem1-sep30-2`, `main-adam.tex`
L1035–1112), proved by instantiating `twoStageQuadDecay`. -/
theorem lem1_sep30_2 {d : ℕ} [NeZero d] {lam : Fin d → ℝ} (hlam : ∀ i, 0 < lam i)
    {xStar x0 : EuclideanSpace ℝ (Fin d)} {B phi alpha beta2 : ℝ} {delta : ℕ → ℝ}
    {Ktilde : ℕ} (i : Fin d) (hB : 0 < B) (hz0 : infNorm (x0 - xStar) ≤ 3 * B) (hphi : 0 ≤ phi)
    (hα_pos : 0 < alpha) (hα_le : alpha ≤ max (3 * B) (phi / qMin (diagonal lam)) / Real.sqrt 2)
    (hβ2 : beta2 = 1 - alpha ^ 2 / (8 * (max (3 * B) (phi / qMin (diagonal lam))) ^ 2))
    (hδ : ∀ k, delta k = beta2 ^ ((k : ℝ) / 2) / Real.sqrt (2 * (1 - beta2)))
    (hKtilde : ∀ k ≤ Ktilde, alpha ^ 2 ≤ (∑ l ∈ Finset.range (k + 1), beta2 ^ (k - l) *
      (adamNoMomIter (quadGrad (diagonal lam) xStar) alpha beta2 phi delta x0 l i - xStar i) ^ 2) +
      max ((x0 i - xStar i) ^ 2) ((phi / lam i) ^ 2) * (delta k) ^ 2) : ∀ k ≤ Ktilde,
      |adamNoMomIter (quadGrad (diagonal lam) xStar) alpha beta2 phi delta x0 (k + 1) i -
          xStar i| ≤ Real.exp (-2 * (beta2 ^ (-(((k : ℝ) + 1) / 2)) - 1)) * |x0 i - xStar i| := by
  let g := quadGrad (diagonal lam) xStar
  let A : ℝ := (max (3 * B) (phi / qMin (diagonal lam))) ^ 2
  let M : ℝ := max ((x0 i - xStar i) ^ 2) ((phi / lam i) ^ 2)
  let a : ℕ → ℝ := fun k ↦ |adamNoMomIter g alpha beta2 phi delta x0 k i - xStar i|
  let b : ℕ → ℝ := fun k ↦ (adamNoMomIter g alpha beta2 phi delta x0 k i - xStar i) ^ 2
  have hA_pos : 0 < A := sq_pos_of_pos (lt_max_of_lt_left (by linarith))
  have hcA : alpha ≤ Real.sqrt (2 * A) := Real.le_sqrt_of_sq_le (by
    linarith only [(pow_le_pow_left₀ hα_pos.le hα_le 2).trans_eq
      (by rw [div_pow, Real.sq_sqrt zero_le_two]), hA_pos])
  have hMA : M ≤ A := max_le ((sq_abs (x0 i - xStar i)) ▸ pow_le_pow_left₀ (abs_nonneg _)
    ((abs_apply_le_infNorm (x0 - xStar) i).trans (hz0.trans (le_max_left _ _))) 2)
    (pow_le_pow_left₀ (div_nonneg hphi (hlam i).le) ((div_le_div_of_nonneg_left hphi
      (qMin_pos (PosDef.diagonal hlam)) ((qMin_le_diag (diagonal lam) i).trans_eq
        (diagonal_apply_eq lam i))).trans (le_max_right _ _)) 2)
  have ha0 : 1 * (a 0) ^ 2 ≤ A := by
    simpa [a, adamNoMomIter_zero, sq_abs] using (le_max_left _ ((phi / lam i) ^ 2)).trans hMA
  have hβ2_eq : 1 - alpha ^ 2 / (8 * A) = beta2 := hβ2.symm
  have hden_pos : ∀ k ≤ Ktilde,
      0 < (∑ l ∈ Finset.range (k + 1), (1 - alpha ^ 2 / (8 * A)) ^ (k - l) * b l) +
        M * (delta k) ^ 2 := fun k hk ↦ hβ2_eq ▸ (sq_pos_of_pos hα_pos).trans_le (hKtilde k hk)
  have hrec : ∀ k ≤ Ktilde,
      let vhat := ∑ l ∈ Finset.range (k + 1), (1 - alpha ^ 2 / (8 * A)) ^ (k - l) * b l
      a (k + 1) ≤ (1 - alpha / Real.sqrt (vhat + M * (delta k) ^ 2)) * a k := by
    intro k hk vhat; set xk := adamNoMomIter g alpha beta2 phi delta x0 k
    have hvhat_eq : vhat = vHatCoord (diagonal lam) xStar alpha beta2 phi delta x0 k i := by
      dsimp only [vhat]; rw [hβ2_eq, vHatCoord_eq_sum]
      exact Finset.sum_congr rfl fun l _ ↦ by
        rw [gHat_diagonal fun j ↦ (hlam j).ne', PiLp.sub_apply]
    have h1 : adamPaperV g alpha 0 beta2 phi delta x0 k i = (lam i) ^ 2 * vhat := by
      dsimp only [g]; rw [hvhat_eq, vHatCoord_def, diagonal_apply_eq]; field_simp [(hlam i).ne']
    have h2 : max ((g x0 i) ^ 2) (phi ^ 2) = (lam i) ^ 2 * M := by
      rw [quadGrad_diagonal_apply, mul_pow, show phi ^ 2 = (lam i) ^ 2 * (phi / lam i) ^ 2 by
        field_simp [(hlam i).ne'], ← mul_max_of_nonneg _ _ (sq_nonneg (lam i))]
    have hden_sqrt : Real.sqrt (adamPaperV g alpha 0 beta2 phi delta x0 k i +
        max ((g x0 i) ^ 2) (phi ^ 2) * (delta k) ^ 2) =
        lam i * Real.sqrt (vhat + M * (delta k) ^ 2) := by
      rw [h1, h2, mul_assoc, ← mul_add, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (hlam i).le]
    have hstep : adamNoMomIter g alpha beta2 phi delta x0 (k + 1) i - xStar i =
        (1 - alpha / Real.sqrt (vhat + M * (delta k) ^ 2)) * (xk i - xStar i) := by
      rw [adamNoMomIter_succ, quadGrad_diagonal_apply, hden_sqrt]
      change xk i - alpha * (lam i * (xk i - xStar i)) /
          (lam i * Real.sqrt (vhat + M * (delta k) ^ 2)) - xStar i = _
      field_simp [(hlam i).ne', (Real.sqrt_pos.mpr (hden_pos k hk)).ne']; ring
    have hcoef_nn : 0 ≤ 1 - alpha / Real.sqrt (vhat + M * (delta k) ^ 2) :=
      sub_nonneg.mpr ((div_le_one (Real.sqrt_pos.mpr (hden_pos k hk))).mpr
        (Real.le_sqrt_of_sq_le (by simpa [vhat, hβ2_eq] using hKtilde k hk)))
    dsimp only [a]; rw [hstep, abs_mul, abs_of_nonneg hcoef_nn]
  have hdec := twoStageQuadDecay (a := a) (b := b) (delta := delta) (c := alpha) (C0 := 1)
    (A := A) (M := M) (Ktilde := Ktilde) (fun _ ↦ abs_nonneg _) zero_le_one
    (fun k _ ↦ by simp [a, b, sq_abs]) ha0 hα_pos hA_pos hcA hMA hden_pos hrec
    (fun k ↦ by rw [hβ2_eq, show alpha ^ 2 / (8 * A) = 1 - beta2 by linarith [hβ2_eq], hδ k])
  intro k hk; simpa only [hβ2_eq, a, adamNoMomIter_zero] using hdec k hk

end DiagonalTwoStageDecay

/-! ### High-probability convergence for diagonal quadratics (`thm3-diag`, `cor-2`) -/

section DiagonalConvergence

private lemma one_div_max_eq_min_one_div {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    1 / max a b = min (1 / a) (1 / b) := by
  rcases le_total a b with h | h
  · rw [max_eq_right h, min_eq_right (by simpa only [one_div] using inv_anti₀ ha h)]
  · rw [max_eq_left h, min_eq_left (by simpa only [one_div] using inv_anti₀ hb h)]

private lemma cond_diagonal_eq_qMax_div_qMin {d : ℕ} [NeZero d] {lam : Fin d → ℝ}
    (hlam : ∀ i, 0 < lam i) :
    (diagonal lam).l2CondNumber = qMax (diagonal lam) / qMin (diagonal lam) := by
  have hQ := PosDef.diagonal hlam
  have hsq := congrArg (· ^ 2) (kappaHat_diagonal hlam)
  rw [kappaHat_eq_rho2_div_rho1 hQ, rho2_diagonal hlam, rho1_diagonal hlam,
    Real.sq_sqrt (zero_le_one.trans (one_le_kappaDiag hQ)),
    kappaDiag_eq_l2CondNumber_of_diagonal hlam, div_pow, inv_pow, inv_pow,
    Real.sq_sqrt (qMin_pos hQ).le, Real.sq_sqrt (qMax_pos hQ).le, inv_div_inv] at hsq
  exact hsq.symm

/-- **Condition-number separation (`cor-2`, `main-adam.tex` L166–169)**: when
`(d : ℝ) < (kappa - 1) * log (1 / p)` for `p ∈ (0, 1)`, `κ_Adam < κ`. -/
theorem cor_2 {d : ℕ} {kappa p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (hd_lt : (d : ℝ) < (kappa - 1) * Real.log (1 / p)) :
    let kappaAdam : ℝ := min ((d : ℝ) / Real.log (1 / p) + 1) kappa
    (d : ℝ) / Real.log (1 / p) + 1 < kappa ∧ kappaAdam < kappa := by
  intro kappaAdam
  have hhlt : (d : ℝ) / Real.log (1 / p) + 1 < kappa := by
    linarith only [(div_lt_iff₀ (Real.log_pos (one_lt_one_div hp.1 hp.2))).mpr hd_lt]
  exact ⟨hhlt, min_lt_iff.mpr (Or.inl hhlt)⟩

private lemma thm3_diag_kstar_ok {d kappa kappaAdam R m alpha beta2 B ε : ℝ}
    (hd_pos : 0 < d) (hkap_pos : 0 < kappa) (hkapAdam_ge1 : 1 ≤ kappaAdam) (hB : 0 < B)
    (hε : 0 < ε) (hm_pos : 0 < m)
    (hR_ge : Real.exp 4 ≤ R) (hR_lo : Real.exp 4 * (Real.sqrt (d * kappa) * B / ε) ≤ R)
    (hα_pos : 0 < alpha) (hα_sq : alpha ^ 2 = B ^ 2 * m ^ 2 / Real.log R)
    (h1sub : 1 - beta2 = alpha ^ 2 / (72 * B ^ 2))
    (h1sub_eq : 1 - beta2 = 1 / (72 * kappaAdam * Real.log R)) :
    let T : ℝ := Real.log ((1 / 4 : ℝ) * (Real.log R) ^ 2) / Real.log (1 / beta2)
    let Kstar : ℕ := Nat.ceil T
    0 < T ∧ 0 < Kstar ∧ beta2 ∈ Set.Ioo (1 / 2 : ℝ) 1 ∧
      (Kstar : ℝ) ≤ 144 * kappaAdam * Real.log R * Real.log (Real.log R) + 1 ∧
      Real.exp (-2 * (beta2 ^ (-((Kstar : ℝ) / 2)) - 1)) * (3 * B) ≤
        (ε / 2) / Real.sqrt (d * kappa) ∧
      ∀ z0i W : ℝ, B ^ 2 * m ^ 4 ≤ W →
        T ≤ Real.log (z0i ^ 2 / alpha ^ 2 + W / (2 * (1 - beta2) * alpha ^ 2)) /
          Real.log (1 / beta2) := by
  intro T Kstar
  have hkapAdam_pos : 0 < kappaAdam := zero_lt_one.trans_le hkapAdam_ge1
  have hlogR_ge4 : 4 ≤ Real.log R := Real.log_exp 4 ▸ Real.log_le_log (Real.exp_pos 4) hR_ge
  have hlogR_pos : 0 < Real.log R := by linarith only [hlogR_ge4]
  have hR_pos : 0 < R := (Real.exp_pos 4).trans_le hR_ge
  have h1sub_pos : 0 < 1 - beta2 := by rw [h1sub]; positivity
  have hβ2_half : (1 / 2 : ℝ) < beta2 := by
    linarith only [show 1 - beta2 ≤ 1 / 16 by
      rw [h1sub_eq, div_le_iff₀ (by positivity)]; nlinarith only [hkapAdam_ge1, hlogR_ge4]]
  have ⟨hβ2_pos, hβ2_lt⟩ : 0 < beta2 ∧ beta2 < 1 := ⟨by linarith, by linarith⟩
  have hnum_ge : 4 ≤ (1 / 4 : ℝ) * (Real.log R) ^ 2 := by nlinarith only [hlogR_ge4]
  have hden_pos : 0 < Real.log (1 / beta2) := Real.log_pos ((one_lt_div hβ2_pos).mpr hβ2_lt)
  have hT_pos : 0 < T := div_pos (Real.log_pos (by linarith only [hnum_ge])) hden_pos
  have hK_bound : (Kstar : ℝ) ≤ 144 * kappaAdam * Real.log R * Real.log (Real.log R) + 1 := by
    have hlog_num : Real.log ((1 / 4 : ℝ) * (Real.log R) ^ 2) ≤ 2 * Real.log (Real.log R) :=
      (Real.log_le_log (by linarith only [hnum_ge]) (by
        nlinarith only [hlogR_ge4] : (1 / 4 : ℝ) * (Real.log R) ^ 2 ≤ (Real.log R) ^ 2)).trans_eq
        (by rw [Real.log_pow, Nat.cast_ofNat])
    have hlog_den : 1 / (72 * kappaAdam * Real.log R) ≤ Real.log (1 / beta2) := by
      rw [← h1sub_eq]
      simpa only [sub_sub_cancel] using log_inv_one_sub_ge (show 1 - beta2 < 1 by linarith)
    have hT_le : T ≤ 144 * kappaAdam * Real.log R * Real.log (Real.log R) :=
      (div_le_div₀ (by linarith [Real.log_pos (by linarith only [hlogR_ge4] : 1 < Real.log R)])
        hlog_num (by positivity) hlog_den).trans_eq
        (by field_simp [hkapAdam_pos.ne', hlogR_pos.ne']; ring)
    exact (Nat.ceil_lt_add_one hT_pos.le).le.trans (add_le_add hT_le le_rfl)
  have hexp_coord : Real.exp (-2 * (beta2 ^ (-((Kstar : ℝ) / 2)) - 1)) * (3 * B) ≤
      (ε / 2) / Real.sqrt (d * kappa) := by
    have hK_rpow : (1 / 2 : ℝ) * Real.log R ≤ beta2 ^ (-((Kstar : ℝ) / 2)) := by
      have hmul := mul_le_mul_of_nonneg_left ((div_le_iff₀ hden_pos).mp (Nat.le_ceil T))
        (by norm_num : (0 : ℝ) ≤ 1 / 2)
      rw [show (1 / 2 : ℝ) * Real.log ((1 / 4 : ℝ) * (Real.log R) ^ 2) =
          Real.log ((1 / 2 : ℝ) * Real.log R) by
        rw [show (1 / 4 : ℝ) * (Real.log R) ^ 2 = ((1 / 2 : ℝ) * Real.log R) ^ 2 by ring,
          Real.log_pow, Nat.cast_ofNat]; ring,
        show (1 / 2 : ℝ) * ((Kstar : ℝ) * Real.log (1 / beta2)) =
          Real.log beta2 * (-((Kstar : ℝ) / 2)) by rw [one_div beta2, Real.log_inv]; ring] at hmul
      have hexp := Real.exp_le_exp.mpr hmul
      rwa [Real.exp_log (by linarith only [hlogR_ge4]), ← Real.rpow_def_of_pos hβ2_pos] at hexp
    have hexp_R : Real.exp (-2 * (beta2 ^ (-((Kstar : ℝ) / 2)) - 1)) ≤ Real.exp 2 / R := by
      rw [← Real.exp_log hR_pos, ← Real.exp_sub]; exact Real.exp_le_exp.mpr (by linarith [hK_rpow])
    have h2 : (6 : ℝ) ≤ Real.exp 2 := by
      rw [show (2 : ℝ) = ↑(2 : ℕ) * 1 by norm_num, Real.exp_nat_mul]
      nlinarith only [Real.exp_one_gt_d9]
    have h6 : (6 : ℝ) * Real.exp 2 ≤ Real.exp 4 :=
      (mul_le_mul_of_nonneg_right h2 (Real.exp_pos 2).le).trans_eq
        (by rw [← Real.exp_add]; norm_num)
    have hR_coord : Real.exp 2 * (3 * B) / R ≤ (ε / 2) / Real.sqrt (d * kappa) := by
      rw [div_le_iff₀ hR_pos, show Real.exp 2 * (3 * B) = (6 * Real.exp 2 *
          (Real.sqrt (d * kappa) * B / ε)) * ((ε / 2) / Real.sqrt (d * kappa)) by
          field_simp [hε.ne', (Real.sqrt_pos.mpr (mul_pos hd_pos hkap_pos)).ne']; ring,
        mul_comm ((ε / 2) / Real.sqrt (d * kappa)) R]
      exact mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right h6 (by positivity)).trans hR_lo)
        (by positivity)
    exact (mul_le_mul_of_nonneg_right hexp_R (by positivity)).trans
      ((by ring : (Real.exp 2 / R) * (3 * B) = Real.exp 2 * (3 * B) / R).trans_le hR_coord)
  refine ⟨hT_pos, Nat.ceil_pos.mpr hT_pos, ⟨hβ2_half, hβ2_lt⟩, hK_bound, hexp_coord,
    fun z0i W hW ↦ div_le_div_of_nonneg_right (Real.log_le_log (by linarith only [hnum_ge]) ?_)
      hden_pos.le⟩
  have hden_eq : 2 * (1 - beta2) * alpha ^ 2 = B ^ 2 * m ^ 4 / (36 * (Real.log R) ^ 2) := by
    rw [h1sub, hα_sq]; field_simp [hB.ne', hlogR_pos.ne']; ring
  have hmul : (1 / 4 : ℝ) * (Real.log R) ^ 2 * (2 * (1 - beta2) * alpha ^ 2) ≤ W := by
    rw [hden_eq, show (1 / 4 : ℝ) * (Real.log R) ^ 2 * (B ^ 2 * m ^ 4 / (36 * (Real.log R) ^ 2)) =
      B ^ 2 * m ^ 4 / 144 by field_simp [hlogR_pos.ne']; ring]
    linarith only [hW, show (0 : ℝ) ≤ B ^ 2 * m ^ 4 by positivity]
  exact ((le_div_iff₀ (by positivity)).mpr hmul).trans (le_add_of_nonneg_left (by positivity))

/-- **Detailed convergence theorem for Adam on diagonal quadratics (`thm3-diag-det`,
`main-adam.tex` L941–1033)**: explicit hyperparameters `(α, β₂, φ, δ_k)` achieving
`f(x_{K*}) < ε² / 2` in `O(κ_Adam * log(√(d κ) B / ε) * log(log(√(d κ) ‖x₀ - x_*‖_∞ / ε)))`
iterations with probability `≥ p`, valid for all `0 < ε`, `0 < B`, `p ∈ (0, 1)`, and normalized
positive diagonal `Q = diagonal lam` (`qMin (diagonal lam) = 1`). -/
theorem thm3_diag_det {Ω : Type*} [MeasurableSpace Ω] {d : ℕ} [NeZero d]
    {lam : Fin d → ℝ} (hlam : ∀ i, 0 < lam i) (hqMin : qMin (diagonal lam) = 1)
    {B : ℝ} (hB : 0 < B) {P : Measure Ω} {x0 : Ω → EuclideanSpace ℝ (Fin d)}
    (h : IsIIDSample (fun i ω ↦ x0 ω i)
      (TauCeti.Probability.uniformMeasure (-2 * B) (2 * B)) P)
    {xStar : EuclideanSpace ℝ (Fin d)} (hxStar : infNorm xStar ≤ B)
    {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) {ε : ℝ} (hε : 0 < ε) :
    let kappa : ℝ := (diagonal lam).l2CondNumber
    let pTilde : ℝ := Real.log (1 / p) / (1 + Real.log (1 / p) / d)
    let kappaAdam : ℝ := min ((d : ℝ) / Real.log (1 / p) + 1) kappa
    let R : ℝ := Real.exp 4 * max 1 (Real.sqrt (d * kappa) * B / ε)
    let phi : ℝ := B
    let alpha : ℝ :=
      B * max (Real.sqrt (pTilde / d)) (1 / Real.sqrt kappa) * (Real.log R) ^ (-(1 / 2 : ℝ))
    let beta2 : ℝ := 1 - alpha ^ 2 / (72 * B ^ 2)
    let delta : ℕ → ℝ := fun k ↦ beta2 ^ ((k : ℝ) / 2) / Real.sqrt (2 * (1 - beta2))
    0 < alpha ∧ beta2 ∈ Set.Ioo (0 : ℝ) 1 ∧ 0 < phi ∧ (∀ k, 0 < delta k) ∧
      p ≤ P.real {ω | ∃ Kstar : ℕ,
        quadObj (diagonal lam) xStar
          (adamNoMomIter (quadGrad (diagonal lam) xStar) alpha beta2 phi delta (x0 ω) Kstar) <
            ε ^ 2 / 2 ∧
        (Kstar : ℝ) ≤ 144 * kappaAdam * Real.log R *
          Real.log (Real.log (Real.exp 4 * max 1
            (Real.sqrt (d * kappa) * infNorm (x0 ω - xStar) / ε))) + 1} := by
  intro kappa pTilde kappaAdam R phi alpha beta2 delta
  have hprobP : IsProbabilityMeasure P := h.isProbabilityMeasure_left
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (Nat.pos_of_neZero d)
  have hkap_eq : kappa = qMax (diagonal lam) := by
    dsimp only [kappa]; rw [cond_diagonal_eq_qMax_div_qMin hlam, hqMin, div_one]
  have hkap_ge1 : 1 ≤ kappa := by
    dsimp only [kappa]; rw [← kappaDiag_eq_l2CondNumber_of_diagonal hlam]
    exact one_le_kappaDiag (PosDef.diagonal hlam)
  have hkap_pos : 0 < kappa := zero_lt_one.trans_le hkap_ge1
  have hlam_le_kap : ∀ i, lam i ≤ kappa := fun i ↦ by
    rw [hkap_eq]; simpa only [diagonal_apply_eq] using diag_le_qMax (diagonal lam) i
  have hlogp_pos : 0 < Real.log (1 / p) := Real.log_pos (one_lt_one_div hp.1 hp.2)
  have hpTilde_pos : 0 < pTilde := div_pos hlogp_pos (by positivity)
  have hpTilde_div_lt : pTilde / d < 1 := by
    dsimp only [pTilde]; rw [div_div, div_lt_one (by positivity)]
    linarith [show (1 + Real.log (1 / p) / d) * d = d + Real.log (1 / p) by field_simp [hd_pos.ne']]
  have hkapAdam_ge1 : 1 ≤ kappaAdam := le_min (by linarith [div_pos hd_pos hlogp_pos]) hkap_ge1
  have hkapAdam_pos : 0 < kappaAdam := zero_lt_one.trans_le hkapAdam_ge1
  have hR_ge : Real.exp 4 ≤ R := le_mul_of_one_le_right (Real.exp_pos 4).le (le_max_left _ _)
  have hR_lo : Real.exp 4 * (Real.sqrt (d * kappa) * B / ε) ≤ R :=
    mul_le_mul_of_nonneg_left (le_max_right _ _) (Real.exp_pos 4).le
  have hlogR_ge4 : 4 ≤ Real.log R := Real.log_exp 4 ▸ Real.log_le_log (Real.exp_pos 4) hR_ge
  have hlogR_pos : 0 < Real.log R := by linarith only [hlogR_ge4]
  set m : ℝ := max (Real.sqrt (pTilde / d)) (1 / Real.sqrt kappa)
  have hm_pos : 0 < m := lt_max_of_lt_right (div_pos one_pos (Real.sqrt_pos.mpr hkap_pos))
  have hm_le_one : m ≤ 1 := max_le (Real.sqrt_le_one.mpr hpTilde_div_lt.le)
    ((div_le_one (Real.sqrt_pos.mpr hkap_pos)).mpr (Real.one_le_sqrt.mpr hkap_ge1))
  have hm_sq : m ^ 2 = max (pTilde / d) (1 / kappa) := by
    dsimp only [m]; rw [max_sq_eq_of_nonneg (Real.sqrt_nonneg _) (by positivity),
      Real.sq_sqrt (by positivity), div_pow, one_pow, Real.sq_sqrt hkap_pos.le]
  have hinv_m_sq : 1 / m ^ 2 = kappaAdam := by
    have hd_pT : (d : ℝ) / pTilde = (d : ℝ) / Real.log (1 / p) + 1 := by
      dsimp only [pTilde]; field_simp [hd_pos.ne', hlogp_pos.ne']
    rw [hm_sq, one_div_max_eq_min_one_div (div_pos hpTilde_pos hd_pos) (div_pos one_pos hkap_pos),
      one_div_div, hd_pT, one_div_div, div_one]
  have hα_pos : 0 < alpha := mul_pos (mul_pos hB hm_pos) (Real.rpow_pos_of_pos hlogR_pos _)
  have hα_sq_eq : alpha ^ 2 = B ^ 2 * m ^ 2 / Real.log R := by
    have hrpow : ((Real.log R) ^ (-(1 / 2 : ℝ))) ^ 2 = (Real.log R)⁻¹ := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hlogR_pos.le]; norm_num [Real.rpow_neg_one]
    dsimp only [alpha]; rw [mul_pow, mul_pow, hrpow, ← div_eq_mul_inv]
  have hM_eq : max (3 * B) (phi / qMin (diagonal lam)) = 3 * B := by
    rw [hqMin, div_one]; exact max_eq_left (by linarith only [hB])
  have hα_le : alpha ≤ max (3 * B) (phi / qMin (diagonal lam)) / Real.sqrt 2 := by
    rw [hM_eq]
    have hrpow_le : (Real.log R) ^ (-(1 / 2 : ℝ)) ≤ 1 / 2 := by
      rw [Real.rpow_neg hlogR_pos.le, ← Real.sqrt_eq_rpow, one_div]
      exact inv_anti₀ two_pos (Real.le_sqrt_of_sq_le (by linarith only [hlogR_ge4]))
    have hsqrt2_lt : Real.sqrt 2 < 6 := (Real.sqrt_lt_sqrt zero_le_two
      (by norm_num : (2 : ℝ) < 6 ^ 2)).trans_eq (Real.sqrt_sq (by norm_num))
    exact (mul_le_mul (mul_le_mul_of_nonneg_left hm_le_one hB.le) hrpow_le
      (Real.rpow_nonneg hlogR_pos.le _) (mul_nonneg hB.le zero_le_one)).trans
      ((by ring : B * 1 * (1 / 2) = (3 * B) / 6).trans_le (div_le_div_of_nonneg_left
        (by linarith only [hB]) (Real.sqrt_pos.mpr two_pos) hsqrt2_lt.le))
  have hβ2_diag : beta2 = 1 - alpha ^ 2 / (8 * (max (3 * B) (phi / qMin (diagonal lam))) ^ 2) := by
    rw [hM_eq]; dsimp only [beta2]; ring
  have h1sub : 1 - beta2 = alpha ^ 2 / (72 * B ^ 2) := by dsimp only [beta2]; ring
  have h1sub_eq : 1 - beta2 = 1 / (72 * kappaAdam * Real.log R) := by
    rw [h1sub, hα_sq_eq, ← hinv_m_sq]; field_simp [hB.ne', hm_pos.ne', hlogR_pos.ne']
  obtain ⟨_, _, ⟨hβ2_half, hβ2_lt⟩, _, _, hT_le_fn⟩ :=
    thm3_diag_kstar_ok hd_pos hkap_pos hkapAdam_ge1 hB hε hm_pos hR_ge hR_lo hα_pos hα_sq_eq h1sub
      h1sub_eq
  have hβ2_pos : 0 < beta2 := by linarith only [hβ2_half]
  have hden_pos : 0 < Real.log (1 / beta2) := Real.log_pos ((one_lt_div hβ2_pos).mpr hβ2_lt)
  have hlog_den : 1 / (72 * kappaAdam * Real.log R) ≤ Real.log (1 / beta2) := by
    rw [← h1sub_eq]
    simpa only [sub_sub_cancel] using log_inv_one_sub_ge (show 1 - beta2 < 1 by linarith)
  have hsqrt_dk_pos : 0 < Real.sqrt (d * kappa) := Real.sqrt_pos.mpr (mul_pos hd_pos hkap_pos)
  have h6exp2 : (6 : ℝ) * Real.exp 2 ≤ Real.exp 4 := by
    rw [show (4 : ℝ) = 2 + 2 by norm_num, Real.exp_add]
    refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos 2).le
    rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]; nlinarith only [Real.exp_one_gt_d9]
  refine ⟨hα_pos, ⟨hβ2_pos, hβ2_lt⟩, hB, fun k ↦ div_pos (Real.rpow_pos_of_pos hβ2_pos _)
    (Real.sqrt_pos.mpr (by linarith only [hβ2_lt])), ?_⟩
  refine (lem5_jan3 hB h xStar hp).trans (measureReal_mono ?_ (measure_ne_top P _))
  intro ω ⟨hω_box, hω_min⟩
  set zInf : ℝ := infNorm (x0 ω - xStar)
  set Rω : ℝ := Real.exp 4 * max 1 (Real.sqrt (d * kappa) * zInf / ε)
  have hzInf_nn : 0 ≤ zInf := infNorm_nonneg _
  have hz0_inf : zInf ≤ 3 * B := (infNorm_le_iff (by linarith only [hB])).mpr fun i ↦ by
    rw [PiLp.sub_apply]
    have htri := abs_sub (x0 ω i) (xStar i)
    linarith only [htri, hω_box i, (abs_apply_le_infNorm xStar i).trans hxStar]
  have hlogRω_ge4 : 4 ≤ Real.log Rω := Real.log_exp 4 ▸ Real.log_le_log (Real.exp_pos 4)
    (le_mul_of_one_le_right (Real.exp_pos 4).le (le_max_left _ _))
  have hloglogRω_pos : 0 < Real.log (Real.log Rω) :=
    Real.log_pos (by linarith only [hlogRω_ge4])
  let x := adamNoMomIter (quadGrad (diagonal lam) xStar) alpha beta2 phi delta (x0 ω)
  by_cases hz_small : Real.sqrt (d * kappa) * zInf < ε
  · refine ⟨0, ?_, by rw [Nat.cast_zero]; positivity⟩
    change quadObj (diagonal lam) xStar (x 0) < ε ^ 2 / 2
    rw [show x 0 = x0 ω from adamNoMomIter_zero _ _ _ _ _ _, quadObj_diagonal_eq]
    have hsum_le : ∑ i : Fin d, lam i * (x0 ω i - xStar i) ^ 2 ≤ ∑ _i : Fin d, kappa * zInf ^ 2 :=
      Finset.sum_le_sum fun i _ ↦ mul_le_mul (hlam_le_kap i)
        ((sq_abs (x0 ω i - xStar i)).symm.trans_le
          (pow_le_pow_left₀ (abs_nonneg _) (abs_apply_le_infNorm (x0 ω - xStar) i) 2))
        (sq_nonneg _) hkap_pos.le
    have hval : (1 / 2 : ℝ) * ∑ _i : Fin d, kappa * zInf ^ 2 =
        (1 / 2 : ℝ) * (Real.sqrt (d * kappa) * zInf) ^ 2 := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_pow,
        Real.sq_sqrt (mul_pos hd_pos hkap_pos).le]; ring
    have hsq_lt : (Real.sqrt (d * kappa) * zInf) ^ 2 < ε ^ 2 :=
      pow_lt_pow_left₀ hz_small (mul_nonneg hsqrt_dk_pos.le hzInf_nn) two_ne_zero
    linarith only [hsum_le, hval, hsq_lt]
  · push Not at hz_small
    have hzInf_pos : 0 < zInf := pos_of_mul_pos_right (hε.trans_le hz_small) hsqrt_dk_pos.le
    set Aω : ℝ := Real.exp 2 * (Real.sqrt (d * kappa) * zInf) / (ε / 2)
    have hAω_pos : 0 < Aω := by positivity
    set L0 : ℝ := Real.log Aω
    have hL0_gt2 : 2 < L0 := by
      have hgt : Real.exp 2 < Aω := calc
        Real.exp 2 < 2 * Real.exp 2 := by linarith only [Real.exp_pos 2]
        _ ≤ 2 * Real.exp 2 * (Real.sqrt (d * kappa) * zInf / ε) :=
          le_mul_of_one_le_right (by positivity) ((one_le_div hε).mpr hz_small)
        _ = Aω := by dsimp only [Aω]; ring
      simpa only [Real.log_exp] using Real.log_lt_log (Real.exp_pos 2) hgt
    have hL0_pos : 0 < L0 := by linarith only [hL0_gt2]
    have hL0_le_R : L0 ≤ Real.log R := Real.log_le_log hAω_pos <| calc
      Aω ≤ Real.exp 2 * (Real.sqrt (d * kappa) * (3 * B)) / (ε / 2) := by
        dsimp only [Aω]; gcongr
      _ = (6 * Real.exp 2) * (Real.sqrt (d * kappa) * B / ε) := by ring
      _ ≤ R := (mul_le_mul_of_nonneg_right h6exp2 (by positivity)).trans hR_lo
    have hL0_le_Rω : L0 ≤ Real.log Rω := Real.log_le_log hAω_pos <| calc
      Aω = (2 * Real.exp 2) * (Real.sqrt (d * kappa) * zInf / ε) := by dsimp only [Aω]; ring
      _ ≤ Real.exp 4 * max 1 (Real.sqrt (d * kappa) * zInf / ε) :=
        mul_le_mul (by linarith only [h6exp2, Real.exp_pos 2]) (le_max_right _ _)
          (by positivity) (Real.exp_pos 4).le
    set Tω : ℝ := Real.log ((1 / 4 : ℝ) * L0 ^ 2) / Real.log (1 / beta2)
    set Kstar : ℕ := Nat.ceil Tω
    have hnumω_gt1 : 1 < (1 / 4 : ℝ) * L0 ^ 2 := by nlinarith only [hL0_gt2]
    have hTω_pos : 0 < Tω := div_pos (Real.log_pos hnumω_gt1) hden_pos
    have hKstar_pos : 0 < Kstar := Nat.ceil_pos.mpr hTω_pos
    have hTω_le_T : Tω ≤ Real.log ((1 / 4 : ℝ) * (Real.log R) ^ 2) / Real.log (1 / beta2) :=
      div_le_div_of_nonneg_right (Real.log_le_log (by linarith only [hnumω_gt1])
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hL0_pos.le hL0_le_R 2) (by norm_num)))
        hden_pos.le
    have hK_bound : (Kstar : ℝ) ≤
        144 * kappaAdam * Real.log R * Real.log (Real.log Rω) + 1 := by
      have hlog_num : Real.log ((1 / 4 : ℝ) * L0 ^ 2) ≤ 2 * Real.log (Real.log Rω) :=
        (Real.log_le_log (by linarith only [hnumω_gt1]) (by
          have hsq := pow_le_pow_left₀ hL0_pos.le hL0_le_Rω 2
          nlinarith only [hsq, sq_nonneg (Real.log Rω)] :
            (1 / 4 : ℝ) * L0 ^ 2 ≤ (Real.log Rω) ^ 2)).trans_eq
          (by rw [Real.log_pow, Nat.cast_ofNat])
      have hTω_le : Tω ≤ 144 * kappaAdam * Real.log R * Real.log (Real.log Rω) :=
        (div_le_div₀ (by positivity) hlog_num (by positivity) hlog_den).trans_eq
          (by field_simp [hkapAdam_pos.ne', hlogR_pos.ne']; ring)
      exact (Nat.ceil_lt_add_one hTω_pos.le).le.trans (add_le_add hTω_le le_rfl)
    let εCoord : ℝ := (ε / 2) / Real.sqrt (d * kappa)
    have hexp_coord : Real.exp (-2 * (beta2 ^ (-((Kstar : ℝ) / 2)) - 1)) * zInf ≤ εCoord := by
      have hK_rpow : (1 / 2 : ℝ) * L0 ≤ beta2 ^ (-((Kstar : ℝ) / 2)) := by
        have hmul := mul_le_mul_of_nonneg_left ((div_le_iff₀ hden_pos).mp (Nat.le_ceil Tω))
          (by norm_num : (0 : ℝ) ≤ 1 / 2)
        rw [show (1 / 2 : ℝ) * Real.log ((1 / 4 : ℝ) * L0 ^ 2) = Real.log ((1 / 2 : ℝ) * L0) by
          rw [show (1 / 4 : ℝ) * L0 ^ 2 = ((1 / 2 : ℝ) * L0) ^ 2 by ring, Real.log_pow,
            Nat.cast_ofNat]; ring,
          show (1 / 2 : ℝ) * ((Kstar : ℝ) * Real.log (1 / beta2)) =
            Real.log beta2 * (-((Kstar : ℝ) / 2)) by rw [one_div beta2, Real.log_inv]; ring] at hmul
        have hexp := Real.exp_le_exp.mpr hmul
        rwa [Real.exp_log (by linarith only [hL0_gt2]), ← Real.rpow_def_of_pos hβ2_pos] at hexp
      have hexp_Aω : Real.exp (-2 * (beta2 ^ (-((Kstar : ℝ) / 2)) - 1)) ≤ Real.exp 2 / Aω := by
        rw [← Real.exp_log hAω_pos, ← Real.exp_sub]
        exact Real.exp_le_exp.mpr (by linarith [hK_rpow])
      refine (mul_le_mul_of_nonneg_right hexp_Aω hzInf_nn).trans_eq ?_
      dsimp only [Aω, εCoord]
      field_simp [hε.ne', hsqrt_dk_pos.ne', hzInf_pos.ne', (Real.exp_pos 2).ne']
    have hcoord_final : ∀ i : Fin d, |x Kstar i - xStar i| ≤ εCoord := fun i ↦ by
      have hi_min : 2 * pTilde * B / d < |x0 ω i - xStar i| :=
        (Finset.lt_inf'_iff Finset.univ_nonempty).mp hω_min i (Finset.mem_univ i)
      have h2p_pos : 0 < 2 * pTilde * B / d := by positivity
      have hi_pos : 0 < max ((x0 ω i - xStar i) ^ 2) ((phi / lam i) ^ 2) :=
        lt_max_of_lt_left (by rw [← sq_abs]; exact sq_pos_of_pos (lt_trans h2p_pos hi_min))
      have hm4_le : B ^ 2 * m ^ 4 ≤ max ((x0 ω i - xStar i) ^ 2) ((phi / lam i) ^ 2) := by
        have hm4_eq : m ^ 4 = max ((pTilde / d) ^ 2) ((1 / kappa) ^ 2) := by
          rw [show m ^ 4 = (m ^ 2) ^ 2 by ring, hm_sq,
            max_sq_eq_of_nonneg (by positivity) (by positivity)]
        rw [hm4_eq, mul_max_of_nonneg _ _ (sq_nonneg B)]; refine max_le_max ?_ ?_
        · rw [← sq_abs (x0 ω i - xStar i), ← mul_pow]
          exact pow_le_pow_left₀ (by positivity) (by linarith only [hi_min, h2p_pos,
            show 2 * pTilde * B / d = 2 * (B * (pTilde / d)) by ring]) 2
        · rw [← mul_pow]; refine pow_le_pow_left₀ (by positivity) ?_ 2
          simpa only [phi, mul_one_div] using
            div_le_div_of_nonneg_left hB.le (hlam i) (hlam_le_kap i)
      have hlem1 := lem1_oct1_2 hlam hB hz0_inf hB.le hα_pos hα_le hβ2_diag (fun _ ↦ rfl) i hi_pos
      have hk_le : ∀ k ≤ Kstar - 1, alpha ^ 2 ≤
          (∑ l ∈ Finset.range (k + 1), beta2 ^ (k - l) * (x l i - xStar i) ^ 2) +
            max ((x0 ω i - xStar i) ^ 2) ((phi / lam i) ^ 2) * (delta k) ^ 2 := fun k hk ↦ by
        have hk1 : (k : ℝ) ≤ (Kstar : ℝ) - 1 := by
          rw [← Nat.cast_one, ← Nat.cast_sub hKstar_pos]; exact Nat.cast_le.mpr hk
        exact (hlem1.2 k (((by linarith only [hk1, Nat.ceil_lt_add_one hTω_pos.le] :
          (k : ℝ) ≤ Tω).trans hTω_le_T).trans (hT_le_fn (x0 ω i - xStar i) _ hm4_le))).1
      have hlem2 := lem1_sep30_2 hlam i hB hz0_inf hB.le hα_pos hα_le hβ2_diag (fun _ ↦ rfl)
        hk_le (Kstar - 1) le_rfl
      rw [Nat.sub_add_cancel hKstar_pos, Nat.cast_sub hKstar_pos, Nat.cast_one, sub_add_cancel]
        at hlem2
      exact hlem2.trans ((mul_le_mul_of_nonneg_left (abs_apply_le_infNorm (x0 ω - xStar) i)
        (Real.exp_pos _).le).trans hexp_coord)
    refine ⟨Kstar, ?_, hK_bound⟩
    rw [quadObj_diagonal_eq]
    have hsum_le : ∑ i : Fin d, lam i * (x Kstar i - xStar i) ^ 2 ≤
        ∑ _i : Fin d, kappa * εCoord ^ 2 := Finset.sum_le_sum fun i _ ↦ mul_le_mul (hlam_le_kap i)
      ((sq_abs (x Kstar i - xStar i)).symm.trans_le
        (pow_le_pow_left₀ (abs_nonneg _) (hcoord_final i) 2)) (sq_nonneg _) hkap_pos.le
    dsimp only [x] at hsum_le
    have hval : (1 / 2 : ℝ) * ∑ _i : Fin d, kappa * εCoord ^ 2 = ε ^ 2 / 8 := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      dsimp only [εCoord]; rw [div_pow, Real.sq_sqrt (mul_pos hd_pos hkap_pos).le]
      field_simp [hd_pos.ne', hkap_pos.ne']; ring
    linarith only [hsum_le, hval, sq_pos_of_pos hε]

/-- **Main convergence theorem for Adam on diagonal quadratics (`thm3-diag`, `main-adam.tex`
L153–160)**: existential packaging of `thm3_diag_det`. -/
theorem thm3_diag {Ω : Type*} [MeasurableSpace Ω] {d : ℕ} [NeZero d]
    {lam : Fin d → ℝ} (hlam : ∀ i, 0 < lam i) (hqMin : qMin (diagonal lam) = 1)
    {B : ℝ} (hB : 0 < B) {P : Measure Ω} {x0 : Ω → EuclideanSpace ℝ (Fin d)}
    (h : IsIIDSample (fun i ω ↦ x0 ω i) (TauCeti.Probability.uniformMeasure (-2 * B) (2 * B)) P)
    {xStar : EuclideanSpace ℝ (Fin d)} (hxStar : infNorm xStar ≤ B)
    {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) {ε : ℝ} (hε : 0 < ε) :
    let kappa : ℝ := (diagonal lam).l2CondNumber
    let kappaAdam : ℝ := min ((d : ℝ) / Real.log (1 / p) + 1) kappa
    let R : ℝ := Real.exp 4 * max 1 (Real.sqrt (d * kappa) * B / ε)
    ∃ alpha beta2 phi : ℝ, ∃ delta : ℕ → ℝ,
      0 < alpha ∧ beta2 ∈ Set.Ioo (0 : ℝ) 1 ∧ 0 < phi ∧ (∀ k, 0 < delta k) ∧
        p ≤ P.real {ω | ∃ Kstar : ℕ,
          quadObj (diagonal lam) xStar
            (adamNoMomIter (quadGrad (diagonal lam) xStar) alpha beta2 phi delta (x0 ω) Kstar) <
              ε ^ 2 / 2 ∧
          (Kstar : ℝ) ≤ 144 * kappaAdam * Real.log R *
            Real.log (Real.log (Real.exp 4 * max 1
              (Real.sqrt (d * kappa) * infNorm (x0 ω - xStar) / ε))) + 1} :=
  ⟨_, _, _, _, thm3_diag_det hlam hqMin hB h hxStar hp hε⟩

/-- Joint non-vacuity and separation witness for `thm3_diag` and `cor_2` on the canonical uniform
box `(unifBoxMeasure 2 1, unifClippedVec 1)` with anisotropic diagonal Hessian `diagonal ![1, 100]`
and `p = 1 / 2`. -/
theorem thm3_diag_joint_witness :
    let lam : Fin 2 → ℝ := ![1, 100]; let xStar : EuclideanSpace ℝ (Fin 2) := 0
    let p : ℝ := 1 / 2; let ε : ℝ := 1 / 2; let kappa : ℝ := (diagonal lam).l2CondNumber
    let kappaAdam : ℝ := min ((2 : ℝ) / Real.log (1 / p) + 1) kappa
    let R : ℝ := Real.exp 4 * max 1 (Real.sqrt ((2 : ℕ) * kappa) * 1 / ε)
    (∀ i, 0 < lam i) ∧ qMin (diagonal lam) = 1 ∧ kappa = 100 ∧ kappaAdam < kappa ∧
      IsIIDSample (fun i ω ↦ unifClippedVec 1 ω i)
        (TauCeti.Probability.uniformMeasure (-2 * 1) (2 * 1)) (unifBoxMeasure 2 1) ∧
      ∃ alpha beta2 phi : ℝ, ∃ delta : ℕ → ℝ,
        0 < alpha ∧ beta2 ∈ Set.Ioo (0 : ℝ) 1 ∧ 0 < phi ∧ (∀ k, 0 < delta k) ∧
          p ≤ (unifBoxMeasure 2 1).real {ω | ∃ Kstar : ℕ,
            quadObj (diagonal lam) xStar
              (adamNoMomIter (quadGrad (diagonal lam) xStar)
                alpha beta2 phi delta (unifClippedVec 1 ω) Kstar) < ε ^ 2 / 2 ∧
            (Kstar : ℝ) ≤ 144 * kappaAdam * Real.log R *
              Real.log (Real.log (Real.exp 4 * max 1
                (Real.sqrt ((2 : ℕ) * kappa) *
                  infNorm (unifClippedVec 1 ω - xStar) / ε))) + 1} := by
  intro lam xStar p ε kappa kappaAdam R
  have hlam : ∀ i, 0 < lam i := fun i ↦ by fin_cases i <;> norm_num [lam]
  have hqMin : qMin (diagonal lam) = 1 := le_antisymm
    ((qMin_le_diag (diagonal lam) 0).trans_eq (by simp [lam]))
    (Finset.le_inf' _ _ fun i _ ↦ by fin_cases i <;> norm_num [lam])
  have hqMax : qMax (diagonal lam) = 100 := le_antisymm
    (Finset.sup'_le _ _ fun i _ ↦ by fin_cases i <;> norm_num [lam])
    ((by simp [lam] : (100 : ℝ) = diagonal lam 1 1).trans_le (diag_le_qMax (diagonal lam) 1))
  have hkap : kappa = 100 := by
    dsimp only [kappa]; rw [cond_diagonal_eq_qMax_div_qMin hlam, hqMin, hqMax, div_one]
  have hp : p ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hlog2 : (1 / 2 : ℝ) < Real.log (1 / p) := by
    have hexp : Real.exp (1 / 2 : ℝ) < 2 := lt_of_pow_lt_pow_left₀ 2 zero_le_two
      (by rw [← Real.exp_nat_mul]; norm_num; linarith only [Real.exp_one_lt_d9])
    simpa [p, Real.log_exp] using Real.log_lt_log (Real.exp_pos _) hexp
  have hiid := isIIDSample_unifClippedVec (d := 2) one_pos
  exact ⟨hlam, hqMin, hkap, (cor_2 (d := 2) (kappa := kappa) hp (by nlinarith [hkap, hlog2])).2,
    hiid, thm3_diag hlam hqMin one_pos hiid (by simp [xStar, infNorm_def]) hp (by norm_num)⟩

end DiagonalConvergence

end Papers.arxiv_2402_07114
