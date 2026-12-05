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

public import Papers.arxiv_2402_07114.UniformInit

import Papers.arxiv_2402_07114.ScalarDecay
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Norm Bridges, Probabilistic Tail Bound, and Continuous-Descent Decay for General Quadratics

Preliminary bounds supporting Section 4 (`thm3`, `lem1-sep30-mini`) and Appendix C (`lem3-jan7`,
`lem1-oct1`, `lem1-sep30`) of Rudrajit Das, Naman Agarwal, Sujay Sanghavi, and Inderjit S.
Dhillon, *Towards Quantifying the Preconditioning Effect of Adam* (`arXiv:2402.07114v1`, 2024).

## Main declarations

- **Norm & diagonal-dominance bridges**: `norm_gBar_le_norm_gHat_div_rho1`,
  `norm_gHat_le_rho2_mul_norm_gBar`, `norm_gHat_le_of_infNorm_le`,
  `infNorm_gHat_le_of_isNuDiagDominant`.
- **Hyperparameter admissibility**: `beta2_mem_Ico_of_le`.
- **Probabilistic & continuous-descent lemmas**: `lem3_jan7`, `lem1_oct1`, `lem1_sep30`,
  `lem1_sep30_mini`.

## Source correspondence

- `lem3-jan7` (`main-adam.tex` L917–927): `lem3_jan7`.
- `lem1-oct1` (`main-adam.tex` L861–915): `lem1_oct1` (guarded by `0 < gMin ∨ 0 < phi` against
  `Real.log 0 = 0`, and `(k : ℝ) ≤ KtildeR` when `KtildeR < 0`).
- `lem1-sep30`, `lem1-sep30-mini` (`main-adam.tex` L354–361, L766–858): `lem1_sep30`,
  `lem1_sep30_mini`.

-/

public section
noncomputable section
namespace Papers.arxiv_2402_07114

open MeasureTheory ProbabilityTheory Matrix Finset
open scoped RealInnerProductSpace Matrix.Norms.L2Operator ENNReal

/-! ### Norm and diagonal-dominance bridges -/

private lemma gBar_eq_inv_qHat_gHat {d : ℕ} {Q : Matrix (Fin d) (Fin d) ℝ} (hQ : Q.PosDef)
    (xStar x : EuclideanSpace ℝ (Fin d)) :
    gBar hQ xStar x = (qHat hQ)⁻¹.toEuclideanLin (gHat Q xStar x) := by
  rw [gHat_eq_qHat_gBar hQ, ← LinearMap.comp_apply, ← toLpLin_mul_same,
    Matrix.nonsing_inv_mul _ ((qHat hQ).isUnit_iff_isUnit_det.mp (isUnit_qHat hQ)),
    toLpLin_one, LinearMap.id_apply]

/-- Norm relation `‖gBar hQ xStar x‖ ≤ ‖gHat Q xStar x‖ / rho1 hQ`. -/
theorem norm_gBar_le_norm_gHat_div_rho1 {d : ℕ} {Q : Matrix (Fin d) (Fin d) ℝ}
    (hQ : Q.PosDef) (xStar x : EuclideanSpace ℝ (Fin d)) :
    ‖gBar hQ xStar x‖ ≤ ‖gHat Q xStar x‖ / rho1 hQ := by
  have hlin : ‖(qHat hQ)⁻¹.toEuclideanLin (gHat Q xStar x)‖ ≤ ‖(qHat hQ)⁻¹‖ * ‖gHat Q xStar x‖ := by
    simpa [cstar_norm_def] using
      (toEuclideanCLM (n := Fin d) (𝕜 := ℝ) (qHat hQ)⁻¹).le_opNorm (gHat Q xStar x)
  rwa [← gBar_eq_inv_qHat_gHat hQ, show ‖(qHat hQ)⁻¹‖ = (rho1 hQ)⁻¹ by rw [rho1_def, inv_inv],
    ← div_eq_inv_mul] at hlin

/-- Norm relation `‖gHat Q xStar x‖ ≤ rho2 hQ * ‖gBar hQ xStar x‖`. -/
theorem norm_gHat_le_rho2_mul_norm_gBar {d : ℕ} {Q : Matrix (Fin d) (Fin d) ℝ} (hQ : Q.PosDef)
    (xStar x : EuclideanSpace ℝ (Fin d)) :
    ‖gHat Q xStar x‖ ≤ rho2 hQ * ‖gBar hQ xStar x‖ := by
  rw [gHat_eq_qHat_gBar hQ, rho2_def]
  simpa [cstar_norm_def] using
    (toEuclideanCLM (n := Fin d) (𝕜 := ℝ) (qHat hQ)).le_opNorm (gBar hQ xStar x)

/-- Euclidean `ℓ₂` norm bound on `gHat` from `infNorm (gHat Q xStar x) ≤ C`. -/
theorem norm_gHat_le_of_infNorm_le {d : ℕ} {Q : Matrix (Fin d) (Fin d) ℝ}
    {xStar x : EuclideanSpace ℝ (Fin d)} {C : ℝ} (h : infNorm (gHat Q xStar x) ≤ C) :
    ‖gHat Q xStar x‖ ≤ Real.sqrt d * C :=
  (norm_le_sqrt_mul_infNorm _).trans (mul_le_mul_of_nonneg_left h (Real.sqrt_nonneg _))

/-- Under `Q.PosDef` and `IsNuDiagDominant ν Q`, `infNorm (gHat Q xStar x) ≤ (1 + ν) *
infNorm (x - xStar)`. -/
theorem infNorm_gHat_le_of_isNuDiagDominant {d : ℕ} {Q : Matrix (Fin d) (Fin d) ℝ} {ν : ℝ}
    (hQ : Q.PosDef) (hdom : IsNuDiagDominant ν Q) (xStar x : EuclideanSpace ℝ (Fin d)) :
    infNorm (gHat Q xStar x) ≤ (1 + ν) * infNorm (x - xStar) := by
  let z : EuclideanSpace ℝ (Fin d) := x - xStar
  refine (infNorm_le_iff (mul_nonneg (by linarith only [hdom.nonneg]) (infNorm_nonneg z))).mpr
    fun i ↦ ?_
  have hq : 0 < Q i i := hQ.diag_pos
  have hg : gHat Q xStar x i = z i + (∑ j ∈ Finset.univ.erase i, Q i j * z j) / Q i i := by
    have hsp : (Q *ᵥ z.ofLp) i = Q i i * z i + ∑ j ∈ Finset.univ.erase i, Q i j * z j :=
      (Finset.add_sum_erase Finset.univ (fun j ↦ Q i j * z j) (Finset.mem_univ i)).symm
    rw [gHat_apply, quadGrad_apply, show x.ofLp - xStar.ofLp = z.ofLp from rfl, hsp,
      add_div, mul_div_cancel_left₀ (z i) hq.ne']
  have hrem : |(∑ j ∈ Finset.univ.erase i, Q i j * z j) / Q i i| ≤ ν * infNorm z := by
    have hoff : ∑ j ∈ Finset.univ.erase i, |Q i j| ≤ ν * Q i i := by
      simpa only [Matrix.offDiagRowSum_def, Real.norm_eq_abs, abs_of_pos hq] using
        hdom.offDiagRowSum_le i
    have hsum : |∑ j ∈ Finset.univ.erase i, Q i j * z j| ≤ ν * Q i i * infNorm z :=
      (Finset.abs_sum_le_sum_abs _ _).trans <| (Finset.sum_le_sum fun j _ ↦ by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left (abs_apply_le_infNorm z j)
          (abs_nonneg _)).trans <| (Finset.sum_mul _ _ _).symm.trans_le
        (mul_le_mul_of_nonneg_right hoff (infNorm_nonneg z))
    rw [abs_div, abs_of_pos hq]
    exact (div_le_div_of_nonneg_right hsum hq.le).trans_eq (by field_simp [hq.ne'])
  have habs : |gHat Q xStar x i| ≤ |z i| + |(∑ j ∈ Finset.univ.erase i, Q i j * z j) / Q i i| := by
    rw [hg]; exact abs_add_le _ _
  linarith only [habs, abs_apply_le_infNorm z i, hrem]

/-! ### Probabilistic bound (`lem3-jan7`) and continuous descent (`lem1-oct1`, `lem1-sep30`) -/

/-- Admissibility of `beta2 ∈ [1 / 2, 1)` and scale identity under the `lem1-oct1` step-size
bound. -/
theorem beta2_mem_Ico_of_le {d : ℕ} [NeZero d] {Q : Matrix (Fin d) (Fin d) ℝ}
    (hQ : Q.PosDef) {B phi alpha : ℝ} (hB : 0 < B) (hphi : 0 ≤ phi) (halpha : 0 < alpha)
    (halpha_le : alpha ≤
      max (3 * kappaHat hQ * Real.sqrt d * B) (phi / qMin Q) / (Real.sqrt 2 * mu1 hQ)) :
    let M0 : ℝ := max (3 * kappaHat hQ * Real.sqrt d * B) (phi / qMin Q)
    let beta2 : ℝ := 1 - alpha ^ 2 * (mu1 hQ) ^ 2 /
      (8 * max (9 * kappaHat hQ ^ 2 * d * B ^ 2) ((phi / qMin Q) ^ 2))
    0 < M0 ∧ M0 ^ 2 = max (9 * kappaHat hQ ^ 2 * d * B ^ 2) ((phi / qMin Q) ^ 2) ∧
      beta2 ∈ Set.Ico (1 / 2 : ℝ) 1 := by
  intro M0 beta2
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (Nat.pos_of_neZero d)
  have hmu1 := mu1_pos hQ; have hkhat := one_le_kappaHat hQ; have hqMin := qMin_pos hQ
  have h3 : 0 < 3 * kappaHat hQ * Real.sqrt d * B := by positivity
  have hM0_sq : M0 ^ 2 = max (9 * kappaHat hQ ^ 2 * d * B ^ 2) ((phi / qMin Q) ^ 2) := by
    dsimp [M0]; rw [max_sq_eq_of_nonneg h3.le (div_nonneg hphi hqMin.le),
      mul_pow, mul_pow, mul_pow, Real.sq_sqrt hd_pos.le]; ring_nf
  have h1sub_eq : 1 - beta2 = alpha ^ 2 * (mu1 hQ) ^ 2 / (8 * M0 ^ 2) := by
    dsimp [beta2]; rw [hM0_sq]; ring
  have hsq : alpha ^ 2 * (mu1 hQ) ^ 2 ≤ M0 ^ 2 / 2 := by
    have hmul : alpha * mu1 hQ ≤ M0 / Real.sqrt 2 :=
      (mul_le_mul_of_nonneg_right halpha_le hmu1.le).trans_eq (by dsimp [M0]; field_simp [hmu1.ne'])
    simpa [mul_pow, div_pow, Real.sq_sqrt zero_le_two] using
      pow_le_pow_left₀ (mul_pos halpha hmu1).le hmul 2
  have h1sub_pos : 0 < 1 - beta2 := by rw [h1sub_eq]; positivity
  have h1sub_le : 1 - beta2 ≤ 1 / 16 := by
    rw [h1sub_eq, div_le_iff₀ (by positivity)]; linarith only [hsq]
  exact ⟨lt_of_lt_of_le h3 (le_max_left _ _), hM0_sq,
    ⟨by linarith only [h1sub_le], by linarith only [h1sub_pos]⟩⟩

/-- Minimum-coordinate probability tail bound (`lem3-jan7`, `main-adam.tex` L917–927). -/
theorem lem3_jan7 {Ω : Type*} [MeasurableSpace Ω] {d : ℕ} [NeZero d]
    {Q : Matrix (Fin d) (Fin d) ℝ} {xStar : EuclideanSpace ℝ (Fin d)}
    {B theta zeta : ℝ} {P : Measure Ω} {x0 : Ω → EuclideanSpace ℝ (Fin d)}
    (h : RandomInitAssumption Q xStar B theta zeta P x0) {p : ℝ}
    (hp : p ∈ Set.Ico (Real.exp (-1)) 1) :
    let pTilde : ℝ := (Real.log (1 / p) / (zeta * (1 + Real.log (1 / p) / d))) ^ (1 / theta)
    zeta * pTilde ^ theta < d ∧ pTilde ∈ Set.Icc (0 : ℝ) 1 ∧
      p ≤ P.real {ω | 2 * pTilde * B / d <
        Finset.univ.inf' Finset.univ_nonempty fun i ↦ |gHat Q xStar (x0 ω) i|} := by
  intro pTilde
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (Nat.pos_of_neZero d)
  have hp_pos : 0 < p := lt_of_lt_of_le (Real.exp_pos (-1)) hp.1
  have hζ_ge := h.one_le_zeta; have hζ_pos : 0 < zeta := zero_lt_one.trans_le hζ_ge
  have hθ_pos : 0 < theta := h.theta_mem_Ioc.1
  have hlog : 0 < Real.log (1 / p) := Real.log_pos (one_lt_one_div hp_pos hp.2)
  have hlog_le1 : Real.log (1 / p) ≤ 1 := by
    have hinv : 1 / p ≤ Real.exp 1 := by
      rw [one_div]; exact (inv_anti₀ (Real.exp_pos (-1)) hp.1).trans_eq
        (by rw [Real.exp_neg, inv_inv])
    simpa [Real.log_exp] using Real.log_le_log (one_div_pos.mpr hp_pos) hinv
  have h1d_ge : 1 ≤ 1 + Real.log (1 / p) / d := by linarith only [div_nonneg hlog.le hd_pos.le]
  have h1d_pos : 0 < 1 + Real.log (1 / p) / d := zero_lt_one.trans_le h1d_ge
  have hu_pos : 0 < Real.log (1 / p) / (zeta * (1 + Real.log (1 / p) / d)) := by positivity
  have hu_le : Real.log (1 / p) / (zeta * (1 + Real.log (1 / p) / d)) ≤ 1 :=
    (div_le_one (by positivity)).mpr <| by
      nlinarith only [hlog_le1, mul_le_mul hζ_ge h1d_ge zero_le_one hζ_pos.le]
  have hnum : zeta * pTilde ^ theta = Real.log (1 / p) / (1 + Real.log (1 / p) / d) := by
    dsimp [pTilde]; rw [← Real.rpow_mul hu_pos.le, one_div_mul_cancel hθ_pos.ne', Real.rpow_one]
    field_simp [hζ_pos.ne']
  have hlt_d : zeta * pTilde ^ theta < d := by
    rw [hnum, div_lt_iff₀ h1d_pos]; nlinarith only [hd_pos, hlog,
      show (d : ℝ) * (Real.log (1 / p) / d) = Real.log (1 / p) by field_simp [hd_pos.ne']]
  have hpTilde_mem : pTilde ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨Real.rpow_nonneg hu_pos.le _, Real.rpow_le_one hu_pos.le hu_le (by positivity)⟩
  have hexp_eq : Real.exp (-(zeta * pTilde ^ theta) / (1 - zeta * pTilde ^ theta / d)) = p := by
    have h1sub : 1 - zeta * pTilde ^ theta / d = 1 / (1 + Real.log (1 / p) / d) := by
      rw [hnum]; field_simp [hd_pos.ne', h1d_pos.ne']; ring
    rw [h1sub, hnum, show -(Real.log (1 / p) / (1 + Real.log (1 / p) / d)) /
        (1 / (1 + Real.log (1 / p) / d)) = Real.log p by
      field_simp [h1d_pos.ne']; rw [one_div, Real.log_inv, neg_neg], Real.exp_log hp_pos]
  exact ⟨hlt_d, hpTilde_mem, hexp_eq ▸ h.tail_prob_ge hpTilde_mem hlt_d⟩

/-- Continuous-descent duration `KtildeR` (`lem1-oct1`, `main-adam.tex` L861–915), guarded by
`0 < gMin ∨ 0 < phi` against `Real.log 0 = 0` and `(k : ℝ) ≤ KtildeR` when `KtildeR < 0`. -/
theorem lem1_oct1 {d : ℕ} [NeZero d] {Q : Matrix (Fin d) (Fin d) ℝ} (hQ : Q.PosDef)
    {xStar x0 : EuclideanSpace ℝ (Fin d)} {B phi alpha : ℝ}
    (hx0 : infNorm (gHat Q xStar x0) ≤ 3 * B) (hB : 0 < B) (hphi : 0 ≤ phi) (halpha : 0 < alpha)
    (halpha_le :
      alpha ≤ max (3 * kappaHat hQ * Real.sqrt d * B) (phi / qMin Q) / (Real.sqrt 2 * mu1 hQ))
    (hgp : 0 < Finset.univ.inf' Finset.univ_nonempty (fun j ↦ |gHat Q xStar x0 j|) ∨ 0 < phi) :
    let beta2 : ℝ := 1 - alpha ^ 2 * (mu1 hQ) ^ 2 /
      (8 * max (9 * kappaHat hQ ^ 2 * d * B ^ 2) ((phi / qMin Q) ^ 2))
    let delta : ℕ → ℝ := fun k ↦ beta2 ^ ((k : ℝ) / 2) / Real.sqrt (2 * (1 - beta2))
    let gMin : ℝ := Finset.univ.inf' Finset.univ_nonempty fun j ↦ |gHat Q xStar x0 j|
    let KtildeR : ℝ := Real.log (gMin ^ 2 / (mu2 hQ * alpha) ^ 2 +
      max (gMin ^ 2) ((phi / qMax Q) ^ 2) / (2 * (1 - beta2) * (mu2 hQ * alpha) ^ 2)) /
      Real.log (1 / beta2)
    beta2 ∈ Set.Ico (1 / 2 : ℝ) 1 ∧
      ∀ k : ℕ, (k : ℝ) ≤ KtildeR →
        (∀ j : Fin d, (mu2 hQ * alpha) ^ 2 ≤ wHatCoord Q xStar alpha beta2 phi delta x0 k j) ∧
        alpha * mu1 hQ * Real.sqrt (1 - beta2) * beta2 ^ (-(((k : ℝ) + 1) / 2)) /
          (Real.sqrt 2 * max (3 * kappaHat hQ * Real.sqrt d * B) (phi / qMin Q)) ≤ 1 := by
  intro beta2 delta gMin KtildeR
  have hd_ge1 : (1 : ℝ) ≤ d := Nat.one_le_cast.mpr (Nat.pos_of_neZero d)
  have hmu1 := mu1_pos hQ; have hmu2 := mu2_pos hQ; have hkhat := one_le_kappaHat hQ
  have hqMin := qMin_pos hQ; have hqMax := qMax_pos hQ
  let M0 : ℝ := max (3 * kappaHat hQ * Real.sqrt d * B) (phi / qMin Q)
  obtain ⟨-, hM0_sq, hbeta2⟩ := beta2_mem_Ico_of_le hQ hB hphi halpha halpha_le
  have hbeta2_pos : 0 < beta2 := by linarith only [hbeta2.1]
  have h1sub_pos : 0 < 1 - beta2 := sub_pos.mpr hbeta2.2
  have hlog_b2 : 0 < Real.log (1 / beta2) := Real.log_pos (one_lt_one_div hbeta2_pos hbeta2.2)
  have hgMin_nn : 0 ≤ gMin := Finset.le_inf' _ _ fun _ _ ↦ abs_nonneg _
  refine ⟨hbeta2, fun k hk ↦ ?_⟩
  have hS_pos : 0 < gMin ^ 2 / (mu2 hQ * alpha) ^ 2 +
      max (gMin ^ 2) ((phi / qMax Q) ^ 2) / (2 * (1 - beta2) * (mu2 hQ * alpha) ^ 2) :=
    add_pos_of_nonneg_of_pos (by positivity) (div_pos (hgp.elim
      (fun hg ↦ lt_max_of_lt_left (sq_pos_of_pos hg))
      (fun hp ↦ lt_max_of_lt_right (sq_pos_of_pos (div_pos hp hqMax)))) (by positivity))
  have hmu2_le_S : (mu2 hQ * alpha) ^ 2 ≤
      (gMin ^ 2 + max (gMin ^ 2) ((phi / qMax Q) ^ 2) / (2 * (1 - beta2))) * beta2 ^ k := by
    have hexp := Real.exp_le_exp.mpr ((le_div_iff₀ hlog_b2).mp hk)
    rw [Real.exp_log hS_pos, ← Real.log_pow,
      Real.exp_log (pow_pos (one_div_pos.mpr hbeta2_pos) k), one_div, inv_pow] at hexp
    have hmul := mul_le_mul_of_nonneg_right hexp (pow_nonneg hbeta2_pos.le k)
    rw [inv_mul_cancel₀ (pow_ne_zero k hbeta2_pos.ne')] at hmul
    have hma : (mu2 hQ * alpha) ^ 2 ≠ 0 := by positivity
    have h1s : 1 - beta2 ≠ 0 := h1sub_pos.ne'
    exact ((mul_one _).symm.trans_le (mul_le_mul_of_nonneg_left hmul (sq_nonneg _))).trans_eq
      (by field_simp)
  refine ⟨fun j ↦ ?_, ?_⟩
  · have hv0 : beta2 ^ k * (gHat Q xStar x0 j) ^ 2 ≤
        vHatCoord Q xStar alpha beta2 phi delta x0 k j := by
      rw [vHatCoord_eq_sum]; simpa [adamNoMomIter_zero] using Finset.single_le_sum (f := fun l ↦
        beta2 ^ (k - l) * (gHat Q xStar (adamNoMomIter (quadGrad Q xStar) alpha beta2 phi delta
          x0 l) j) ^ 2) (fun _ _ ↦ by positivity) (Finset.mem_range.mpr (Nat.zero_lt_succ k))
    have hg_sq : gMin ^ 2 ≤ (gHat Q xStar x0 j) ^ 2 := by
      simpa [sq_abs] using pow_le_pow_left₀ hgMin_nn (Finset.inf'_le _ (Finset.mem_univ j)) 2
    have hphi_sq : (phi / qMax Q) ^ 2 ≤ (phi / Q j j) ^ 2 := pow_le_pow_left₀
      (div_nonneg hphi hqMax.le) (div_le_div_of_nonneg_left hphi hQ.diag_pos (diag_le_qMax Q j)) 2
    have hdelta_sq : (delta k) ^ 2 = beta2 ^ k / (2 * (1 - beta2)) := by
      dsimp [delta]; rw [div_pow, Real.sq_sqrt (by positivity), ← Real.rpow_natCast _ 2,
        ← Real.rpow_mul hbeta2_pos.le,
        show ((k : ℝ) / 2) * (2 : ℕ) = (k : ℝ) by push_cast; ring, Real.rpow_natCast]
    rw [wHatCoord_def, hdelta_sq, add_mul, mul_comm (gMin ^ 2) _, div_mul_eq_mul_div, mul_div_assoc]
      at *
    exact hmu2_le_S.trans (add_le_add
      ((mul_le_mul_of_nonneg_left hg_sq (pow_nonneg hbeta2_pos.le k)).trans hv0)
      (mul_le_mul_of_nonneg_right (max_le_max hg_sq hphi_sq) (by positivity)))
  · have hgMin_le : gMin ≤ 3 * B := (Finset.inf'_le (fun j ↦ |gHat Q xStar x0 j|)
      (Finset.mem_univ ⟨0, Nat.pos_of_neZero d⟩)).trans ((abs_apply_le_infNorm _ _).trans hx0)
    have hmax_le_M0 : max (gMin ^ 2) ((phi / qMax Q) ^ 2) ≤ M0 ^ 2 := by
      rw [hM0_sq]; refine max_le_max ((pow_le_pow_left₀ hgMin_nn hgMin_le 2).trans ?_)
        (pow_le_pow_left₀ (div_nonneg hphi hqMax.le)
          (div_le_div_of_nonneg_left hphi hqMin (qMin_le_qMax Q)) 2)
      calc (3 * B) ^ 2 = 9 * 1 ^ 2 * 1 * B ^ 2 := by ring
        _ ≤ 9 * kappaHat hQ ^ 2 * d * B ^ 2 := by gcongr
    have hS_le : gMin ^ 2 + max (gMin ^ 2) ((phi / qMax Q) ^ 2) / (2 * (1 - beta2)) ≤
        M0 ^ 2 / (1 - beta2) := by
      have hg_div : gMin ^ 2 ≤ M0 ^ 2 / (2 * (1 - beta2)) := (le_div_iff₀ (by positivity)).mpr <|
        (mul_le_mul ((le_max_left _ _).trans hmax_le_M0) (by linarith only [hbeta2.1])
          (by positivity) (sq_nonneg _)).trans_eq (mul_one _)
      linarith only [hg_div, div_le_div_of_nonneg_right hmax_le_M0 (by positivity :
        0 ≤ 2 * (1 - beta2)), show M0 ^ 2 / (2 * (1 - beta2)) + M0 ^ 2 / (2 * (1 - beta2)) =
          M0 ^ 2 / (1 - beta2) by ring]
    have hpow_le : beta2 ^ k ≤ 2 * beta2 ^ (k + 1) := by
      rw [pow_succ']; nlinarith only [hbeta2.1, pow_nonneg hbeta2_pos.le k]
    have halpha_sq : (alpha * mu1 hQ) ^ 2 ≤ 2 * M0 ^ 2 * beta2 ^ (k + 1) / (1 - beta2) :=
      ((pow_le_pow_left₀ (by positivity) (by nlinarith only [halpha, mu1_le_mu2 hQ]) 2).trans
        hmu2_le_S).trans ((mul_le_mul hS_le hpow_le (by positivity) (by positivity)).trans_eq
          (by ring))
    have hrpow_sq : (beta2 ^ (-(((k : ℝ) + 1) / 2))) ^ 2 = (beta2 ^ (k + 1))⁻¹ := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hbeta2_pos.le,
        show (-(((k : ℝ) + 1) / 2)) * (2 : ℕ) = -((k : ℝ) + 1) by push_cast; ring,
        Real.rpow_neg hbeta2_pos.le, ← Real.rpow_natCast beta2 (k + 1)]; push_cast; rfl
    refine le_of_sq_le_sq ?_ zero_le_one
    rw [one_pow, div_pow, mul_pow, mul_pow, mul_pow, mul_pow, Real.sq_sqrt h1sub_pos.le,
      Real.sq_sqrt zero_le_two, hrpow_sq, div_le_one (by positivity)]
    have hne1 : 1 - beta2 ≠ 0 := h1sub_pos.ne'; have hne2 := (pow_pos hbeta2_pos (k + 1)).ne'
    calc alpha ^ 2 * (mu1 hQ) ^ 2 * (1 - beta2) * (beta2 ^ (k + 1))⁻¹
        = (alpha * mu1 hQ) ^ 2 * ((1 - beta2) * (beta2 ^ (k + 1))⁻¹) := by ring
      _ ≤ 2 * M0 ^ 2 * beta2 ^ (k + 1) / (1 - beta2) * ((1 - beta2) * (beta2 ^ (k + 1))⁻¹) :=
          mul_le_mul_of_nonneg_right halpha_sq (by positivity)
      _ = 2 * M0 ^ 2 := by field_simp

/-- Two-stage quadratic norm contraction along continuous-descent iterates (`lem1-sep30`,
`main-adam.tex` L766–858). -/
theorem lem1_sep30 {d : ℕ} [NeZero d] {Q : Matrix (Fin d) (Fin d) ℝ} (hQ : Q.PosDef)
    {xStar x0 : EuclideanSpace ℝ (Fin d)} {B phi alpha : ℝ}
    (hx0 : infNorm (gHat Q xStar x0) ≤ 3 * B) (hB : 0 < B) (hphi : 0 ≤ phi) (halpha : 0 < alpha)
    (halpha_le :
      alpha ≤ max (3 * kappaHat hQ * Real.sqrt d * B) (phi / qMin Q) / (Real.sqrt 2 * mu1 hQ))
    {Ktilde : ℕ} :
    let beta2 : ℝ := 1 - alpha ^ 2 * (mu1 hQ) ^ 2 /
      (8 * max (9 * kappaHat hQ ^ 2 * d * B ^ 2) ((phi / qMin Q) ^ 2))
    let delta : ℕ → ℝ := fun k ↦ beta2 ^ ((k : ℝ) / 2) / Real.sqrt (2 * (1 - beta2))
    (∀ k ≤ Ktilde, ∀ j : Fin d,
      (mu2 hQ * alpha) ^ 2 ≤ wHatCoord Q xStar alpha beta2 phi delta x0 k j) →
    ∀ k ≤ Ktilde,
      ‖gBar hQ xStar (adamNoMomIter (quadGrad Q xStar) alpha beta2 phi delta x0 (k + 1))‖ ≤
        Real.exp (-2 * (beta2 ^ (-(((k : ℝ) + 1) / 2)) - 1)) * ‖gBar hQ xStar x0‖ := by
  intro beta2 delta hw
  have hd_ge1 : (1 : ℝ) ≤ d := Nat.one_le_cast.mpr (Nat.pos_of_neZero d)
  have hmu1 := mu1_pos hQ; have hrho1 := rho1_pos hQ; have hkhat := one_le_kappaHat hQ
  obtain ⟨hM0_pos, hM0_sq, hbeta2⟩ := beta2_mem_Ico_of_le hQ hB hphi halpha halpha_le
  have hbeta2_nn : 0 ≤ beta2 := by linarith only [hbeta2.1]
  let xSeq := adamNoMomIter (quadGrad Q xStar) alpha beta2 phi delta x0
  let a : ℕ → ℝ := fun k ↦ ‖gBar hQ xStar (xSeq k)‖
  let b : ℕ → ℝ := fun k ↦ ‖gHat Q xStar (xSeq k)‖ ^ 2
  let c : ℝ := alpha * mu1 hQ; let C0 : ℝ := (rho2 hQ) ^ 2
  let A : ℝ := max (9 * kappaHat hQ ^ 2 * d * B ^ 2) ((phi / qMin Q) ^ 2)
  let M : ℝ := max (infNorm (gHat Q xStar x0) ^ 2) ((phi / qMin Q) ^ 2)
  have hA_pos : 0 < A := by dsimp [A]; positivity
  have hcA : c ≤ Real.sqrt (2 * A) := by
    have hmul : c ≤ Real.sqrt A / Real.sqrt 2 :=
      (mul_le_mul_of_nonneg_right halpha_le hmu1.le).trans_eq <| by
        dsimp [c, A]; rw [← hM0_sq, Real.sqrt_sq hM0_pos.le]; field_simp [hmu1.ne']
    exact Real.le_sqrt_of_sq_le <| by
      linarith only [(pow_le_pow_left₀ (mul_pos halpha hmu1).le hmul 2).trans_eq
        (by rw [div_pow, Real.sq_sqrt zero_le_two, Real.sq_sqrt hA_pos.le]), hA_pos]
  have hbeta2_eq : 1 - c ^ 2 / (8 * A) = beta2 := by dsimp [c, A, beta2]; ring_nf
  have hMA : M ≤ A := max_le_max ((pow_le_pow_left₀ (infNorm_nonneg _) hx0 2).trans (by
    calc (3 * B) ^ 2 = 9 * 1 ^ 2 * 1 * B ^ 2 := by ring
      _ ≤ 9 * kappaHat hQ ^ 2 * d * B ^ 2 := by gcongr)) le_rfl
  have ha0 : C0 * (a 0) ^ 2 ≤ A := by
    have hbar0 : a 0 ≤ ‖gHat Q xStar x0‖ / rho1 hQ := by
      simpa [a, xSeq, adamNoMomIter_zero] using norm_gBar_le_norm_gHat_div_rho1 hQ xStar x0
    have hhat0 : ‖gHat Q xStar x0‖ ≤ 3 * Real.sqrt d * B := by
      simpa [mul_assoc, mul_comm, mul_left_comm] using norm_gHat_le_of_infNorm_le hx0
    calc C0 * (a 0) ^ 2 ≤ (rho2 hQ) ^ 2 * (‖gHat Q xStar x0‖ / rho1 hQ) ^ 2 := by gcongr
      _ = (kappaHat hQ) ^ 2 * ‖gHat Q xStar x0‖ ^ 2 := by
          rw [kappaHat_eq_rho2_div_rho1 hQ]; field_simp [hrho1.ne']
      _ ≤ (kappaHat hQ) ^ 2 * (3 * Real.sqrt d * B) ^ 2 := by gcongr
      _ ≤ A := (by rw [mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg d)]; ring_nf; exact le_rfl
          : _ ≤ 9 * kappaHat hQ ^ 2 * d * B ^ 2).trans (le_max_left _ _)
  have hvhat_ge_wMax : ∀ k ≤ Ktilde,
      Finset.sup' Finset.univ Finset.univ_nonempty (wHatCoord Q xStar alpha beta2 phi delta x0 k) ≤
        (∑ l ∈ Finset.range (k + 1), (1 - c ^ 2 / (8 * A)) ^ (k - l) * b l) +
          M * (delta k) ^ 2 := fun k _ ↦ by
    rw [hbeta2_eq]
    have hvhat_sum : (∑ l ∈ Finset.range (k + 1), beta2 ^ (k - l) * b l) =
        ∑ j : Fin d, vHatCoord Q xStar alpha beta2 phi delta x0 k j := by
      have hb_eq : ∀ l, beta2 ^ (k - l) * b l = ∑ j : Fin d, beta2 ^ (k - l) *
          (gHat Q xStar (xSeq l) j) ^ 2 := fun l ↦ by
        dsimp [b]; rw [EuclideanSpace.norm_sq_eq, Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ ↦ by rw [Real.norm_eq_abs, sq_abs]
      simp_rw [hb_eq, vHatCoord_eq_sum]; exact Finset.sum_comm
    refine Finset.sup'_le _ _ fun j _ ↦ ?_
    rw [wHatCoord_def, hvhat_sum]
    have hv_le := Finset.single_le_sum
      (fun i _ ↦ vHatCoord_nonneg Q xStar alpha hbeta2_nn phi delta x0 k i) (Finset.mem_univ j)
    have hm_le : max ((gHat Q xStar x0 j) ^ 2) ((phi / Q j j) ^ 2) ≤ M := max_le_max
      (by simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (abs_apply_le_infNorm _ j) 2)
      (pow_le_pow_left₀ (div_nonneg hphi hQ.diag_pos.le)
        (div_le_div_of_nonneg_left hphi (qMin_pos hQ) (qMin_le_diag Q j)) 2)
    linarith only [hv_le, mul_le_mul_of_nonneg_right hm_le (sq_nonneg (delta k))]
  have hwMax_pos : ∀ k ≤ Ktilde, 0 < Finset.sup' Finset.univ Finset.univ_nonempty
      (wHatCoord Q xStar alpha beta2 phi delta x0 k) := fun k hk ↦
    lt_of_lt_of_le (sq_pos_of_pos (mul_pos (mu2_pos hQ) halpha))
      ((hw k hk ⟨0, Nat.pos_of_neZero d⟩).trans (Finset.le_sup' _ (Finset.mem_univ _)))
  have htwo := twoStageQuadDecay (a := a) (b := b) (delta := delta) (c := c) (C0 := C0)
    (A := A) (M := M) (Ktilde := Ktilde) (fun _ ↦ norm_nonneg _) (sq_nonneg _)
    (fun k _ ↦ (pow_le_pow_left₀ (norm_nonneg _)
      (norm_gHat_le_rho2_mul_norm_gBar hQ _ _) 2).trans_eq (mul_pow _ _ _))
    ha0 (mul_pos halpha hmu1) hA_pos hcA hMA
    (fun k hk ↦ lt_of_lt_of_le (hwMax_pos k hk) (hvhat_ge_wMax k hk))
    (fun k hk ↦ (norm_gBar_adamNoMomIter_succ_le hQ halpha (hw k hk)).trans <|
      mul_le_mul_of_nonneg_right (by
        have hdiv := div_le_div_of_nonneg_left (mul_pos halpha hmu1).le
          (Real.sqrt_pos.mpr (hwMax_pos k hk)) (Real.sqrt_le_sqrt (hvhat_ge_wMax k hk))
        rw [show mu1 hQ * alpha = alpha * mu1 hQ by ring]; dsimp [c]; linarith only [hdiv])
        (norm_nonneg _))
    (fun k ↦ by dsimp [delta, beta2, c, A]; rw [show alpha ^ 2 * (mu1 hQ) ^ 2 =
      (alpha * mu1 hQ) ^ 2 by ring, sub_sub_cancel])
  intro k hk
  exact (htwo k hk).trans_eq (by
    rw [hbeta2_eq, show a 0 = ‖gBar hQ xStar x0‖ by dsimp [a, xSeq]; rw [adamNoMomIter_zero]])

/-- Abridged two-stage contraction up to `Nat.floor KtildeR` (`lem1-sep30-mini`, `main-adam.tex`
L354–361). -/
theorem lem1_sep30_mini {d : ℕ} [NeZero d] {Q : Matrix (Fin d) (Fin d) ℝ} (hQ : Q.PosDef)
    {xStar x0 : EuclideanSpace ℝ (Fin d)} {B phi alpha : ℝ}
    (hx0 : infNorm (gHat Q xStar x0) ≤ 3 * B) (hB : 0 < B) (hphi : 0 ≤ phi) (halpha : 0 < alpha)
    (halpha_le :
      alpha ≤ max (3 * kappaHat hQ * Real.sqrt d * B) (phi / qMin Q) / (Real.sqrt 2 * mu1 hQ))
    (hgp : 0 < Finset.univ.inf' Finset.univ_nonempty (fun j ↦ |gHat Q xStar x0 j|) ∨ 0 < phi) :
    let beta2 : ℝ := 1 - alpha ^ 2 * (mu1 hQ) ^ 2 /
      (8 * max (9 * kappaHat hQ ^ 2 * d * B ^ 2) ((phi / qMin Q) ^ 2))
    let delta : ℕ → ℝ := fun k ↦ beta2 ^ ((k : ℝ) / 2) / Real.sqrt (2 * (1 - beta2))
    let gMin : ℝ := Finset.univ.inf' Finset.univ_nonempty fun j ↦ |gHat Q xStar x0 j|
    let KtildeR : ℝ := Real.log (gMin ^ 2 / (mu2 hQ * alpha) ^ 2 +
      max (gMin ^ 2) ((phi / qMax Q) ^ 2) / (2 * (1 - beta2) * (mu2 hQ * alpha) ^ 2)) /
      Real.log (1 / beta2)
    0 ≤ KtildeR → ∀ k ≤ Nat.floor KtildeR,
      ‖gBar hQ xStar (adamNoMomIter (quadGrad Q xStar) alpha beta2 phi delta x0 (k + 1))‖ ≤
        Real.exp (-2 * (beta2 ^ (-(((k : ℝ) + 1) / 2)) - 1)) * ‖gBar hQ xStar x0‖ := by
  intro beta2 delta gMin KtildeR hK k hk
  have hoct := (lem1_oct1 hQ hx0 hB hphi halpha halpha_le hgp).2
  exact lem1_sep30 hQ hx0 hB hphi halpha halpha_le
    (fun l hl ↦ (hoct l ((Nat.cast_le.mpr hl).trans (Nat.floor_le hK))).1) k hk

end Papers.arxiv_2402_07114
