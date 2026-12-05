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

public import Papers.arxiv_2402_07114.GeneralQuadDecay

import Mathlib.Analysis.Complex.ExponentialBounds
import Papers.arxiv_2402_07114.ScalarDecay
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# General Quadratic Convergence of Adam Without Momentum

Formalization of Section 4 (`thm3`, `eq:6-jan8`, `remark-2-jan8`, `rmk-diag-dom`), Appendix B
(`unif-hard`), and Appendix C (`pf-1`, `thm3-det`) of Rudrajit Das, Naman Agarwal, Sujay Sanghavi,
and Inderjit S. Dhillon, *Towards Quantifying the Preconditioning Effect of Adam*
(`arXiv:2402.07114v1`, 2024).

Upstream norm bridges, `lem3_jan7`, `lem1_oct1`, `lem1_sep30`, and `lem1_sep30_mini` live in
`GeneralQuadDecay.lean`.

## Main declarations

- **Main convergence theorems**: `kappaAdam`, `kappaAdam_def`, `thm3_deterministic_pointwise`,
  `thm3_det`, `thm3`, `thm3_approxDiag_unif`.
- **Condition bounds & witness**: `kappaAdam_le_simple`, `remark_2_jan8`, `rmk_diag_dom`,
  `kappaAdam_le_of_isNuDiagDominant`, `generalQuad_nonvacuity_witness`.

## Source correspondence

- `thm3`, `thm3-det` (`main-adam.tex` L184–191, L635–764): `kappaAdam`, `kappaAdam_def`,
  `thm3_deterministic_pointwise`, `thm3_det`, `thm3`.
- `eq:6-jan8`, `remark-2-jan8`, `rmk-diag-dom` (`main-adam.tex` L193–222):
  `kappaAdam_le_simple`, `remark_2_jan8`, `rmk_diag_dom`, `kappaAdam_le_of_isNuDiagDominant`.
- `unif-hard` (`main-adam.tex` L614–625): `thm3_approxDiag_unif`.

-/

@[expose] public section
noncomputable section
namespace Papers.arxiv_2402_07114

open MeasureTheory ProbabilityTheory Matrix Finset
open scoped RealInnerProductSpace Matrix.Norms.L2Operator ENNReal

/-! ### Main convergence theorems (`thm3-det`, `thm3`, `unif-hard`) -/

/-- Effective condition number `κ_Adam` (`main-adam.tex` L190, L648). -/
def kappaAdam {d : ℕ} [NeZero d] {Q : Matrix (Fin d) (Fin d) ℝ} (hQ : Q.PosDef)
    (theta zeta p : ℝ) : ℝ :=
  kappaBar Q * min ((kappaHat hQ * (d : ℝ) ^ (3 / 2 : ℝ) / (Real.log (1 / p)) ^ (1 / theta)) *
    zeta ^ (1 / theta) * (1 + Real.log (1 / p) / d) ^ (1 / theta)) (kappaDiag Q)

/-- Definitional formula for `kappaAdam`. -/
theorem kappaAdam_def {d : ℕ} [NeZero d] {Q : Matrix (Fin d) (Fin d) ℝ} (hQ : Q.PosDef)
    (theta zeta p : ℝ) :
    kappaAdam hQ theta zeta p = kappaBar Q * min ((kappaHat hQ * (d : ℝ) ^ (3 / 2 : ℝ) /
      (Real.log (1 / p)) ^ (1 / theta)) * zeta ^ (1 / theta) *
      (1 + Real.log (1 / p) / d) ^ (1 / theta)) (kappaDiag Q) := rfl

private lemma kappaAdam_eq_kappaBar_mul_min {d : ℕ} [NeZero d] {Q : Matrix (Fin d) (Fin d) ℝ}
    (hQ : Q.PosDef) {theta zeta p : ℝ} (hζ : 0 < zeta) (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    let pTilde : ℝ := (Real.log (1 / p) / (zeta * (1 + Real.log (1 / p) / d))) ^ (1 / theta)
    kappaAdam hQ theta zeta p =
      kappaBar Q * min (kappaHat hQ * (d : ℝ) ^ (3 / 2 : ℝ) / pTilde) (kappaDiag Q) := by
  intro pTilde
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (Nat.pos_of_neZero d)
  have hlog : 0 < Real.log (1 / p) := Real.log_pos (one_lt_one_div hp.1 hp.2)
  have h1d : 0 < 1 + Real.log (1 / p) / d := by positivity
  rw [kappaAdam_def, show pTilde = (Real.log (1 / p)) ^ (1 / theta) /
      (zeta ^ (1 / theta) * (1 + Real.log (1 / p) / d) ^ (1 / theta)) by
    dsimp [pTilde]; rw [Real.div_rpow hlog.le (mul_pos hζ h1d).le, Real.mul_rpow hζ.le h1d.le]]
  have h1 := (Real.rpow_pos_of_pos hlog (1 / theta)).ne'
  have h2 := (Real.rpow_pos_of_pos hζ (1 / theta)).ne'
  have h3 := (Real.rpow_pos_of_pos h1d (1 / theta)).ne'
  congr 2; field_simp

private lemma four_le_log_exp4_mul_max {x : ℝ} : 4 ≤ Real.log (Real.exp 4 * max 1 x) := by
  simpa [Real.log_exp] using
    Real.log_le_log (Real.exp_pos 4) (le_mul_of_one_le_right (Real.exp_pos 4).le (le_max_left _ _))

private lemma thm3_hyperparams_valid {d : ℕ} [NeZero d] {Q : Matrix (Fin d) (Fin d) ℝ}
    (hQ : Q.PosDef) {B t : ℝ} (ε : ℝ) (hB : 0 < B) (ht : t ∈ Set.Ioc (0 : ℝ) 1) :
    let phi : ℝ := kappaHat hQ * Real.sqrt d * B * qMin Q
    let alpha : ℝ := (kappaHat hQ * Real.sqrt d * B / Real.sqrt (mu1 hQ * mu2 hQ)) *
      (max (t ^ 2 / (kappaHat hQ ^ 2 * (d : ℝ) ^ 3)) (1 / kappaDiag Q ^ 2)) ^ (1 / 4 : ℝ) *
      (Real.log (Real.exp 4 * max 1 (Real.sqrt d * B / (rho1 hQ * ε)))) ^ (-(1 / 2 : ℝ))
    let beta2 : ℝ := 1 - alpha ^ 2 * (mu1 hQ) ^ 2 / (72 * (kappaHat hQ) ^ 2 * d * B ^ 2)
    0 < phi ∧ 4 ≤ Real.log (Real.exp 4 * max 1 (Real.sqrt d * B / (rho1 hQ * ε))) ∧ 0 < alpha ∧
      alpha ≤ max (3 * kappaHat hQ * Real.sqrt d * B) (phi / qMin Q) / (Real.sqrt 2 * mu1 hQ) ∧
      beta2 ∈ Set.Ico (1 / 2 : ℝ) 1 ∧ beta2 = 1 - alpha ^ 2 * (mu1 hQ) ^ 2 /
        (8 * max (9 * kappaHat hQ ^ 2 * d * B ^ 2) ((phi / qMin Q) ^ 2)) := by
  intro phi alpha beta2
  let R : ℝ := Real.exp 4 * max 1 (Real.sqrt d * B / (rho1 hQ * ε))
  have hd_ge1 : (1 : ℝ) ≤ d := Nat.one_le_cast.mpr (Nat.pos_of_neZero d)
  have hmu1 := mu1_pos hQ; have hmu2 := mu2_pos hQ; have hmu1_le := mu1_le_mu2 hQ
  have hkhat := one_le_kappaHat hQ; have hkdiag := one_le_kappaDiag hQ; have hqMin := qMin_pos hQ
  have hphi_pos : 0 < phi := by dsimp [phi]; positivity
  have hlogR_ge : 4 ≤ Real.log R := four_le_log_exp4_mul_max
  let Mmin : ℝ := max (t ^ 2 / (kappaHat hQ ^ 2 * (d : ℝ) ^ 3)) (1 / kappaDiag Q ^ 2)
  have hMmin_pos : 0 < Mmin := lt_of_lt_of_le (by positivity [ht.1]) (le_max_left _ _)
  have hMmin_le : Mmin ≤ 1 := max_le ((div_le_one (by positivity)).mpr ((pow_le_one₀ ht.1.le
    ht.2).trans (by nlinarith only [one_le_pow₀ hkhat (n := 2), one_le_pow₀ hd_ge1 (n := 3)])))
    ((div_le_one (by positivity)).mpr (one_le_pow₀ hkdiag))
  have halpha_pos : 0 < alpha := by dsimp [alpha]; positivity
  have halpha_le :
      alpha ≤ max (3 * kappaHat hQ * Real.sqrt d * B) (phi / qMin Q) / (Real.sqrt 2 * mu1 hQ) := by
    have hsqrt_mu : mu1 hQ ≤ Real.sqrt (mu1 hQ * mu2 hQ) := by
      conv_lhs => rw [← Real.sqrt_sq hmu1.le]
      exact Real.sqrt_le_sqrt (by nlinarith only [hmu1, hmu1_le])
    have hrlog_le : (Real.log R) ^ (-(1 / 2 : ℝ)) ≤ 3 / Real.sqrt 2 := by
      rw [Real.rpow_neg (by linarith only [hlogR_ge]), ← Real.sqrt_eq_rpow]
      have h1 : (Real.sqrt (Real.log R))⁻¹ ≤ 1 / 2 :=
        (inv_anti₀ (Real.sqrt_pos.mpr (by norm_num)) (Real.sqrt_le_sqrt hlogR_ge)).trans_eq
          (by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]; ring)
      have hs2 : Real.sqrt 2 ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
      exact h1.trans ((div_le_div_iff₀ (by norm_num) (Real.sqrt_pos.mpr (by norm_num))).mpr
        (by linarith only [hs2]))
    refine ((mul_le_mul (mul_le_mul (div_le_div_of_nonneg_left (by positivity) hmu1 hsqrt_mu)
      (Real.rpow_le_one hMmin_pos.le hMmin_le (by norm_num)) (Real.rpow_nonneg hMmin_pos.le _)
      (by positivity)) hrlog_le (Real.rpow_nonneg (by linarith only [hlogR_ge]) _)
      (by positivity)).trans_eq (by ring)).trans (div_le_div_of_nonneg_right (le_max_left _ _)
        (by positivity))
  have hbeta2_oct : beta2 = 1 - alpha ^ 2 * (mu1 hQ) ^ 2 /
      (8 * max (9 * kappaHat hQ ^ 2 * d * B ^ 2) ((phi / qMin Q) ^ 2)) := by
    have hphi_sq : (phi / qMin Q) ^ 2 = kappaHat hQ ^ 2 * d * B ^ 2 := by
      rw [show phi / qMin Q = kappaHat hQ * Real.sqrt d * B by dsimp [phi]; field_simp [hqMin.ne'],
        mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg d)]
    have hnn : 0 ≤ kappaHat hQ ^ 2 * d * B ^ 2 := by positivity
    rw [hphi_sq, max_eq_left (by linarith only [hnn])]; dsimp [beta2]; ring_nf
  exact ⟨hphi_pos, hlogR_ge, halpha_pos, halpha_le,
    hbeta2_oct.symm ▸ (beta2_mem_Ico_of_le hQ hB hphi_pos.le halpha_pos halpha_le).2.2, hbeta2_oct⟩

private lemma thm3_alpha_sq_and_inv_sub {d : ℕ} [NeZero d] {Q : Matrix (Fin d) (Fin d) ℝ}
    (hQ : Q.PosDef) {B t ε : ℝ} (hB : 0 < B) (ht : t ∈ Set.Ioc (0 : ℝ) 1) :
    let R : ℝ := Real.exp 4 * max 1 (Real.sqrt d * B / (rho1 hQ * ε))
    let alpha : ℝ := (kappaHat hQ * Real.sqrt d * B / Real.sqrt (mu1 hQ * mu2 hQ)) *
      (max (t ^ 2 / (kappaHat hQ ^ 2 * (d : ℝ) ^ 3)) (1 / kappaDiag Q ^ 2)) ^ (1 / 4 : ℝ) *
      (Real.log R) ^ (-(1 / 2 : ℝ))
    let beta2 : ℝ := 1 - alpha ^ 2 * (mu1 hQ) ^ 2 / (72 * (kappaHat hQ) ^ 2 * d * B ^ 2)
    let Mmin : ℝ := max (t ^ 2 / (kappaHat hQ ^ 2 * (d : ℝ) ^ 3)) (1 / kappaDiag Q ^ 2)
    2 * (1 - beta2) * (mu2 hQ * alpha) ^ 2 =
        (kappaHat hQ ^ 2 * d * B ^ 2 * Mmin) / (36 * (Real.log R) ^ 2) ∧
      1 / (1 - beta2) = 72 * (kappaBar Q * min (kappaHat hQ * (d : ℝ) ^ (3 / 2 : ℝ) / t)
        (kappaDiag Q)) * Real.log R := by
  intro R alpha beta2 Mmin
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (Nat.pos_of_neZero d)
  have hmu1 := mu1_pos hQ; have hmu2 := mu2_pos hQ
  have hkhat : 0 < kappaHat hQ := zero_lt_one.trans_le (one_le_kappaHat hQ)
  have hkdiag : 0 < kappaDiag Q := zero_lt_one.trans_le (one_le_kappaDiag hQ)
  have hlogR : 4 ≤ Real.log R := four_le_log_exp4_mul_max
  have hlr0 : Real.log R ≠ 0 := by linarith only [hlogR]
  have hMmin_pos : 0 < Mmin := lt_of_lt_of_le (by positivity [ht.1]) (le_max_left _ _)
  have halpha2 : alpha ^ 2 =
      (kappaHat hQ ^ 2 * d * B ^ 2 / (mu1 hQ * mu2 hQ)) * Real.sqrt Mmin * (Real.log R)⁻¹ := by
    have hM2 : (Mmin ^ (1 / 4 : ℝ)) ^ 2 = Real.sqrt Mmin := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hMmin_pos.le, Real.sqrt_eq_rpow]; norm_num
    have hL2 : ((Real.log R) ^ (-(1 / 2 : ℝ))) ^ 2 = (Real.log R)⁻¹ := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by linarith only [hlogR]),
        show -(1 / 2 : ℝ) * (2 : ℕ) = -1 by norm_num, Real.rpow_neg_one]
    dsimp [alpha]; rw [mul_pow, mul_pow, div_pow, mul_pow, mul_pow,
      Real.sq_sqrt hd_pos.le, Real.sq_sqrt (by positivity), hM2, hL2]
  have h1s : 1 - beta2 = alpha ^ 2 * (mu1 hQ) ^ 2 / (72 * kappaHat hQ ^ 2 * d * B ^ 2) := by
    dsimp [beta2]; ring
  refine ⟨?_, ?_⟩
  · rw [h1s, show 2 * (alpha ^ 2 * (mu1 hQ) ^ 2 / (72 * kappaHat hQ ^ 2 * d * B ^ 2)) *
      (mu2 hQ * alpha) ^ 2 = (mu1 hQ ^ 2 * mu2 hQ ^ 2 * (alpha ^ 2) ^ 2) /
      (36 * kappaHat hQ ^ 2 * d * B ^ 2) by ring, halpha2, mul_pow, mul_pow, div_pow, mul_pow,
      mul_pow, Real.sq_sqrt hMmin_pos.le, inv_pow]
    field_simp [hmu1.ne', hmu2.ne', hkhat.ne', hd_pos.ne', hB.ne', hlr0]
  · let u : ℝ := kappaHat hQ * (d : ℝ) ^ (3 / 2 : ℝ) / t
    have hu_pos : 0 < u := by positivity [ht.1]
    have hd3 : (d : ℝ) ^ 3 = ((d : ℝ) ^ (3 / 2 : ℝ)) ^ 2 := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hd_pos.le]; norm_num
    have hinv_Mmin : (Real.sqrt Mmin)⁻¹ = min u (kappaDiag Q) := by
      rw [show Mmin = (max (u⁻¹) (kappaDiag Q)⁻¹) ^ 2 by dsimp [Mmin, u]; rw [max_sq_eq_of_nonneg
        (by positivity [ht.1]) (by positivity), inv_div, div_pow, mul_pow, ← hd3, inv_pow, one_div],
        Real.sqrt_sq (le_max_of_le_left (by positivity [ht.1]))]
      rcases le_total u (kappaDiag Q) with h | h
      · rw [max_eq_left (inv_anti₀ hu_pos h), inv_inv, min_eq_left h]
      · rw [max_eq_right (inv_anti₀ hkdiag h), inv_inv, min_eq_right h]
    have hsm : Real.sqrt Mmin ≠ 0 := (Real.sqrt_pos.mpr hMmin_pos).ne'
    rw [h1s, one_div_div, halpha2, kappaBar_eq_mu2_div_mu1 hQ, ← hinv_Mmin]
    field_simp [hmu1.ne', hmu2.ne', hkhat.ne', hd_pos.ne', hB.ne', hlr0, hsm]

private lemma thm3_kstar_algebra {d : ℕ} [NeZero d] {Q : Matrix (Fin d) (Fin d) ℝ}
    (hQ : Q.PosDef) {xStar x0 : EuclideanSpace ℝ (Fin d)} {B t ε : ℝ}
    (hB : 0 < B) (hx0 : infNorm (gHat Q xStar x0) ≤ 3 * B) (ht : t ∈ Set.Ioc (0 : ℝ) 1)
    (hgMin : 2 * t * B / d < Finset.univ.inf' Finset.univ_nonempty fun j ↦ |gHat Q xStar x0 j|)
    (hε : 0 < ε) (hnorm0_ge : ε ≤ ‖gBar hQ xStar x0‖) :
    let gMin : ℝ := Finset.univ.inf' Finset.univ_nonempty fun j ↦ |gHat Q xStar x0 j|
    let R : ℝ := Real.exp 4 * max 1 (Real.sqrt d * B / (rho1 hQ * ε))
    let phi : ℝ := kappaHat hQ * Real.sqrt d * B * qMin Q
    let alpha : ℝ := (kappaHat hQ * Real.sqrt d * B / Real.sqrt (mu1 hQ * mu2 hQ)) *
      (max (t ^ 2 / (kappaHat hQ ^ 2 * (d : ℝ) ^ 3)) (1 / kappaDiag Q ^ 2)) ^ (1 / 4 : ℝ) *
      (Real.log R) ^ (-(1 / 2 : ℝ))
    let beta2 : ℝ := 1 - alpha ^ 2 * (mu1 hQ) ^ 2 / (72 * (kappaHat hQ) ^ 2 * d * B ^ 2)
    ∃ Kstar : ℕ, 1 ≤ Kstar ∧ ((Kstar - 1 : ℕ) : ℝ) ≤ Real.log (gMin ^ 2 / (mu2 hQ * alpha) ^ 2 +
        max (gMin ^ 2) ((phi / qMax Q) ^ 2) / (2 * (1 - beta2) * (mu2 hQ * alpha) ^ 2)) /
        Real.log (1 / beta2) ∧
      Real.exp (-2 * (beta2 ^ (-((((Kstar - 1 : ℕ) : ℝ) + 1) / 2)) - 1)) * ‖gBar hQ xStar x0‖ ≤
        ε / 2 ∧
      (Kstar : ℝ) ≤ 144 * (kappaBar Q * min (kappaHat hQ * (d : ℝ) ^ (3 / 2 : ℝ) / t)
        (kappaDiag Q)) * Real.log R *
        Real.log (Real.log (Real.exp 4 * max 1 (‖gBar hQ xStar x0‖ / ε))) + 1 := by
  intro gMin R phi alpha beta2
  obtain ⟨-, -, halpha_pos, -, hbeta2_mem, -⟩ := thm3_hyperparams_valid hQ ε hB ht
  obtain ⟨hden_eq, hinv_1sub⟩ := thm3_alpha_sq_and_inv_sub hQ hB ht
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (Nat.pos_of_neZero d)
  have hmu2 := mu2_pos hQ; have hrho1 := rho1_pos hQ
  have hkhat : 0 < kappaHat hQ := zero_lt_one.trans_le (one_le_kappaHat hQ)
  have hqMin := qMin_pos hQ; have hqMax := qMax_pos hQ
  have hnorm0_pos : 0 < ‖gBar hQ xStar x0‖ := hε.trans_le hnorm0_ge
  have hbeta2_pos : 0 < beta2 := by linarith only [hbeta2_mem.1]
  have h1sub_pos : 0 < 1 - beta2 := sub_pos.mpr hbeta2_mem.2
  have hlogb2 : 0 < Real.log (1 / beta2) := Real.log_pos (one_lt_one_div hbeta2_pos hbeta2_mem.2)
  have h6exp2 : 6 * Real.exp 2 ≤ Real.exp 4 := by
    rw [show (4 : ℝ) = 2 + 2 by norm_num, Real.exp_add]; exact mul_le_mul_of_nonneg_right
      (by rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]; nlinarith only [Real.exp_one_gt_d9])
      (Real.exp_pos 2).le
  let L0 : ℝ := Real.log (Real.exp 2 * ‖gBar hQ xStar x0‖ / (ε / 2))
  let KstarR : ℝ := Real.log ((1 / 4 : ℝ) * L0 ^ 2) / Real.log (1 / beta2)
  let Kstar : ℕ := Nat.ceil KstarR
  have hL0_gt2 : 2 < L0 := by
    simpa [L0, Real.log_exp] using Real.log_lt_log (Real.exp_pos 2) (calc
      Real.exp 2 < 2 * Real.exp 2 := by linarith only [Real.exp_pos 2]
      _ ≤ 2 * Real.exp 2 * (‖gBar hQ xStar x0‖ / ε) :=
          le_mul_of_one_le_right (by positivity) ((one_le_div hε).mpr hnorm0_ge)
      _ = Real.exp 2 * ‖gBar hQ xStar x0‖ / (ε / 2) := by ring)
  have hL0_pos : 0 < L0 := by linarith only [hL0_gt2]
  have hKstarR_pos : 0 < KstarR := div_pos (Real.log_pos (by nlinarith only [hL0_gt2])) hlogb2
  have hKstar_ge1 : 1 ≤ Kstar := Nat.ceil_pos.mpr hKstarR_pos
  have hL0_le_logR : L0 ≤ Real.log R := by
    have hbar0 : ‖gBar hQ xStar x0‖ ≤ 3 * Real.sqrt d * B / rho1 hQ :=
      (norm_gBar_le_norm_gHat_div_rho1 hQ xStar x0).trans (div_le_div_of_nonneg_right
        (by simpa [mul_assoc, mul_comm, mul_left_comm] using norm_gHat_le_of_infNorm_le hx0)
        hrho1.le)
    refine Real.log_le_log (by positivity) (calc Real.exp 2 * ‖gBar hQ xStar x0‖ / (ε / 2)
      _ ≤ Real.exp 2 * (3 * Real.sqrt d * B / rho1 hQ) / (ε / 2) := by gcongr
      _ = (6 * Real.exp 2) * (Real.sqrt d * B / (rho1 hQ * ε)) := by ring
      _ ≤ R := (mul_le_mul_of_nonneg_right h6exp2 (by positivity)).trans
          (mul_le_mul_of_nonneg_left (le_max_right _ _) (Real.exp_pos 4).le))
  let Mmin : ℝ := max (t ^ 2 / (kappaHat hQ ^ 2 * (d : ℝ) ^ 3)) (1 / kappaDiag Q ^ 2)
  have hMmin_pos : 0 < Mmin := lt_of_lt_of_le (by positivity [ht.1]) (le_max_left _ _)
  have hKstarR_le_KtildeR : KstarR ≤ Real.log (gMin ^ 2 / (mu2 hQ * alpha) ^ 2 +
      max (gMin ^ 2) ((phi / qMax Q) ^ 2) / (2 * (1 - beta2) * (mu2 hQ * alpha) ^ 2)) /
      Real.log (1 / beta2) := by
    have hmax_num : kappaHat hQ ^ 2 * d * B ^ 2 * Mmin ≤ max (gMin ^ 2) ((phi / qMax Q) ^ 2) := by
      have h1 : kappaHat hQ ^ 2 * d * B ^ 2 * (t ^ 2 / (kappaHat hQ ^ 2 * (d : ℝ) ^ 3)) ≤
          gMin ^ 2 := (show _ = (t * B / d) ^ 2 by field_simp [hkhat.ne', hd_pos.ne']).trans_le
        (pow_le_pow_left₀ (by positivity [ht.1]) ((div_le_div_of_nonneg_right
          (by linarith only [show 0 ≤ t * B by positivity [ht.1]]) hd_pos.le).trans hgMin.le) 2)
      have h2 : kappaHat hQ ^ 2 * d * B ^ 2 * (1 / kappaDiag Q ^ 2) = (phi / qMax Q) ^ 2 := by
        dsimp [phi]; rw [kappaDiag_def, div_pow, div_pow, mul_pow, mul_pow, mul_pow,
          Real.sq_sqrt hd_pos.le]; field_simp [hqMax.ne', hqMin.ne']
      rw [mul_max_of_nonneg _ _ (by positivity)]; exact max_le_max h1 h2.le
    refine div_le_div_of_nonneg_right (Real.log_le_log (by positivity) ?_) hlogb2.le
    have hne : kappaHat hQ ^ 2 * (d : ℝ) * B ^ 2 * Mmin ≠ 0 := by positivity
    have hterm : (1 / 4 : ℝ) * L0 ^ 2 ≤
        max (gMin ^ 2) ((phi / qMax Q) ^ 2) / (2 * (1 - beta2) * (mu2 hQ * alpha) ^ 2) := calc
      (1 / 4 : ℝ) * L0 ^ 2 ≤ 36 * (Real.log R) ^ 2 := by
          nlinarith only [sq_nonneg (Real.log R), hL0_pos, hL0_le_logR]
      _ = (kappaHat hQ ^ 2 * d * B ^ 2 * Mmin) /
            ((kappaHat hQ ^ 2 * d * B ^ 2 * Mmin) / (36 * (Real.log R) ^ 2)) := by field_simp
      _ ≤ _ := by rw [hden_eq]; exact div_le_div_of_nonneg_right hmax_num (by positivity)
    linarith only [hterm, show 0 ≤ gMin ^ 2 / (mu2 hQ * alpha) ^ 2 by positivity]
  have hhalf_L0 : L0 / 2 ≤ beta2 ^ (-((Kstar : ℝ) / 2)) := by
    have hpow_ge : (1 / 4 : ℝ) * L0 ^ 2 ≤ beta2 ^ (-(Kstar : ℝ)) := by
      have h1 := mul_le_mul_of_nonneg_right (Nat.le_ceil KstarR) hlogb2.le
      dsimp [KstarR] at h1; rw [div_mul_cancel₀ _ hlogb2.ne'] at h1
      have h2 := Real.exp_le_exp.mpr h1
      rwa [Real.exp_log (by positivity), show (Kstar : ℝ) * Real.log (1 / beta2) =
          Real.log ((1 / beta2) ^ (Kstar : ℝ)) by rw [Real.log_rpow (by positivity)],
        Real.exp_log (Real.rpow_pos_of_pos (by positivity) _),
        show (1 / beta2) ^ (Kstar : ℝ) = beta2 ^ (-(Kstar : ℝ)) by
          rw [one_div beta2, Real.inv_rpow hbeta2_pos.le, ← Real.rpow_neg hbeta2_pos.le]] at h2
    have hsq := Real.sqrt_le_sqrt hpow_ge
    rwa [show (1 / 4 : ℝ) * L0 ^ 2 = (L0 / 2) ^ 2 by ring,
      Real.sqrt_sq (div_pos hL0_pos zero_lt_two).le,
      show beta2 ^ (-(Kstar : ℝ)) = (beta2 ^ (-((Kstar : ℝ) / 2))) ^ 2 by
        rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hbeta2_pos.le]; congr 1; push_cast; ring,
      Real.sqrt_sq (Real.rpow_nonneg hbeta2_pos.le _)] at hsq
  have hexp_dec : Real.exp (-2 * (beta2 ^ (-((((Kstar - 1 : ℕ) : ℝ) + 1) / 2)) - 1)) ≤
      (ε / 2) / ‖gBar hQ xStar x0‖ := by
    rw [show (((Kstar - 1 : ℕ) : ℝ) + 1) / 2 = (Kstar : ℝ) / 2 by
      norm_cast; rw [Nat.sub_add_cancel hKstar_ge1]]
    refine (Real.exp_le_exp.mpr ?_).trans_eq (Real.exp_log (by positivity))
    rw [show (ε / 2) / ‖gBar hQ xStar x0‖ = (‖gBar hQ xStar x0‖ / (ε / 2))⁻¹ by rw [inv_div],
      Real.log_inv, ← show 2 * (L0 / 2 - 1) = Real.log (‖gBar hQ xStar x0‖ / (ε / 2)) by
        dsimp [L0]; rw [show Real.exp 2 * ‖gBar hQ xStar x0‖ / (ε / 2) = Real.exp 2 *
          (‖gBar hQ xStar x0‖ / (ε / 2)) by ring, Real.log_mul (Real.exp_pos 2).ne'
            (by positivity), Real.log_exp]; ring]
    linarith only [hhalf_L0]
  have hnum_le : Real.log ((1 / 4 : ℝ) * L0 ^ 2) ≤
      2 * Real.log (Real.log (Real.exp 4 * max 1 (‖gBar hQ xStar x0‖ / ε))) := by
    have hL0_le_R0 : L0 ≤ Real.log (Real.exp 4 * max 1 (‖gBar hQ xStar x0‖ / ε)) := by
      rw [max_eq_right ((one_le_div hε).mpr hnorm0_ge)]; refine Real.log_le_log (by positivity) ?_
      rw [show Real.exp 2 * ‖gBar hQ xStar x0‖ / (ε / 2) =
        (2 * Real.exp 2) * (‖gBar hQ xStar x0‖ / ε) by ring]
      exact mul_le_mul_of_nonneg_right (by linarith only [h6exp2, Real.exp_pos 2]) (by positivity)
    rw [show (1 / 4 : ℝ) * L0 ^ 2 = (L0 / 2) ^ 2 by ring, Real.log_pow, Nat.cast_ofNat]
    exact mul_le_mul_of_nonneg_left
      (Real.log_le_log (by linarith only [hL0_gt2]) (by linarith only [hL0_le_R0, hL0_pos]))
      (by norm_num)
  have hKstarR_le : KstarR ≤
      144 * (kappaBar Q * min (kappaHat hQ * (d : ℝ) ^ (3 / 2 : ℝ) / t) (kappaDiag Q)) *
        Real.log R * Real.log (Real.log (Real.exp 4 * max 1 (‖gBar hQ xStar x0‖ / ε))) := calc
    KstarR ≤ Real.log ((1 / 4 : ℝ) * L0 ^ 2) / (1 - beta2) := div_le_div_of_nonneg_left
        (Real.log_nonneg (by nlinarith only [hL0_gt2])) h1sub_pos (by
          simpa [sub_sub_cancel] using log_inv_one_sub_ge (a := 1 - beta2)
            (by linarith only [hbeta2_mem.1]))
    _ ≤ (2 * Real.log (Real.log (Real.exp 4 * max 1 (‖gBar hQ xStar x0‖ / ε)))) *
          (1 / (1 - beta2)) :=
        (div_le_div_of_nonneg_right hnum_le h1sub_pos.le).trans_eq (div_eq_mul_one_div _ _)
    _ = _ := by rw [hinv_1sub]; ring
  exact ⟨Kstar, hKstar_ge1,
    ((Nat.lt_ceil.mp (Nat.sub_lt hKstar_ge1 zero_lt_one)).le).trans hKstarR_le_KtildeR,
    (mul_le_mul_of_nonneg_right hexp_dec (norm_nonneg _)).trans_eq
      (div_mul_cancel₀ _ hnorm0_pos.ne'),
    by linarith only [hKstarR_le, Nat.ceil_lt_add_one hKstarR_pos.le]⟩

/-- Deterministic pointwise heart of `thm3-det` (`main-adam.tex` L653–764). -/
theorem thm3_deterministic_pointwise {d : ℕ} [NeZero d] {Q : Matrix (Fin d) (Fin d) ℝ}
    (hQ : Q.PosDef) {xStar x0 : EuclideanSpace ℝ (Fin d)} {B t ε : ℝ}
    (hB : 0 < B) (hx0 : infNorm (gHat Q xStar x0) ≤ 3 * B) (ht : t ∈ Set.Ioc (0 : ℝ) 1)
    (hgMin : 2 * t * B / d <
      Finset.univ.inf' Finset.univ_nonempty fun j ↦ |gHat Q xStar x0 j|) (hε : 0 < ε) :
    let phi : ℝ := kappaHat hQ * Real.sqrt d * B * qMin Q
    let R : ℝ := Real.exp 4 * max 1 (Real.sqrt d * B / (rho1 hQ * ε))
    let alpha : ℝ := (kappaHat hQ * Real.sqrt d * B / Real.sqrt (mu1 hQ * mu2 hQ)) *
      (max (t ^ 2 / (kappaHat hQ ^ 2 * (d : ℝ) ^ 3)) (1 / kappaDiag Q ^ 2)) ^ (1 / 4 : ℝ) *
      (Real.log R) ^ (-(1 / 2 : ℝ))
    let beta2 : ℝ := 1 - alpha ^ 2 * (mu1 hQ) ^ 2 / (72 * (kappaHat hQ) ^ 2 * d * B ^ 2)
    let delta : ℕ → ℝ := fun k ↦ beta2 ^ ((k : ℝ) / 2) / Real.sqrt (2 * (1 - beta2))
    0 < alpha ∧ beta2 ∈ Set.Ico (1 / 2 : ℝ) 1 ∧ 0 < phi ∧
      ∃ Kstar : ℕ,
        quadObj Q xStar
          (adamNoMomIter (quadGrad Q xStar) alpha beta2 phi delta x0 Kstar) < ε ^ 2 / 2 ∧
        (Kstar : ℝ) ≤ 144 * (kappaBar Q * min (kappaHat hQ * (d : ℝ) ^ (3 / 2 : ℝ) / t)
          (kappaDiag Q)) * Real.log R *
          Real.log (Real.log (Real.exp 4 * max 1 (‖gBar hQ xStar x0‖ / ε))) + 1 := by
  intro phi R alpha beta2 delta
  obtain ⟨hphi_pos, hlogR_ge, halpha_pos, halpha_le, hbeta2, hbeta2_oct⟩ :=
    thm3_hyperparams_valid hQ ε hB ht
  refine ⟨halpha_pos, hbeta2, hphi_pos, ?_⟩
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (Nat.pos_of_neZero d)
  by_cases hinit_ok : quadObj Q xStar x0 < ε ^ 2 / 2
  · have hlog4 := Real.log_pos
      (by linarith only [four_le_log_exp4_mul_max (x := ‖gBar hQ xStar x0‖ / ε)])
    have hkbar := zero_le_one.trans (one_le_kappaBar hQ)
    have hkhat := zero_le_one.trans (one_le_kappaHat hQ)
    have hkdiag := zero_le_one.trans (one_le_kappaDiag hQ)
    have hrhs := mul_nonneg (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 144) (mul_nonneg hkbar
      (le_min (by positivity [ht.1] : 0 ≤ kappaHat hQ * (d : ℝ) ^ (3 / 2 : ℝ) / t) hkdiag)))
      (by linarith only [hlogR_ge] : 0 ≤ Real.log R)) hlog4.le
    exact ⟨0, by simpa [adamNoMomIter_zero] using hinit_ok, by linarith only [hrhs]⟩
  · push Not at hinit_ok; rw [quadObj_eq_half_norm_gBar_sq hQ] at hinit_ok
    obtain ⟨Kstar, hKstar_ge1, hk_le_KtildeR, hexp_le, hKstar_le⟩ := thm3_kstar_algebra hQ hB hx0
      ht hgMin hε (le_of_sq_le_sq (by linarith only [hinit_ok]) (norm_nonneg _))
    have hgp0 : 0 < 2 * t * B / d := div_pos (mul_pos (mul_pos zero_lt_two ht.1) hB) hd_pos
    have hdec := lem1_sep30_mini hQ hx0 hB hphi_pos.le halpha_pos halpha_le
      (Or.inl (hgp0.trans hgMin))
    dsimp only at hdec; rw [← hbeta2_oct] at hdec
    have hdec' := hdec (le_trans (Nat.cast_nonneg _) hk_le_KtildeR) (Kstar - 1)
      (Nat.le_floor hk_le_KtildeR)
    rw [Nat.sub_add_cancel hKstar_ge1] at hdec'
    refine ⟨Kstar, ?_, hKstar_le⟩
    rw [quadObj_eq_half_norm_gBar_sq hQ]
    nlinarith only [pow_le_pow_left₀ (norm_nonneg _) (hdec'.trans hexp_le) 2, sq_pos_of_pos hε]

/-- Detailed convergence bound for Adam without momentum on general positive-definite quadratic
objectives (`thm3-det`, `main-adam.tex` L635–649). -/
theorem thm3_det {Ω : Type*} [MeasurableSpace Ω] {d : ℕ} [NeZero d]
    {Q : Matrix (Fin d) (Fin d) ℝ} (hQ : Q.PosDef)
    {xStar : EuclideanSpace ℝ (Fin d)} {B theta zeta : ℝ} {P : Measure Ω}
    {x0 : Ω → EuclideanSpace ℝ (Fin d)} (hinit : RandomInitAssumption Q xStar B theta zeta P x0)
    {p : ℝ} (hp : p ∈ Set.Ico (Real.exp (-1)) 1) {ε : ℝ} (hε : 0 < ε) :
    let phi : ℝ := kappaHat hQ * Real.sqrt d * B * qMin Q
    let pTilde : ℝ := (Real.log (1 / p) / (zeta * (1 + Real.log (1 / p) / d))) ^ (1 / theta)
    let R : ℝ := Real.exp 4 * max 1 (Real.sqrt d * B / (rho1 hQ * ε))
    let alpha : ℝ := (kappaHat hQ * Real.sqrt d * B / Real.sqrt (mu1 hQ * mu2 hQ)) *
      (max (pTilde ^ 2 / (kappaHat hQ ^ 2 * (d : ℝ) ^ 3)) (1 / kappaDiag Q ^ 2)) ^ (1 / 4 : ℝ) *
      (Real.log R) ^ (-(1 / 2 : ℝ))
    let beta2 : ℝ := 1 - alpha ^ 2 * (mu1 hQ) ^ 2 / (72 * (kappaHat hQ) ^ 2 * d * B ^ 2)
    let delta : ℕ → ℝ := fun k ↦ beta2 ^ ((k : ℝ) / 2) / Real.sqrt (2 * (1 - beta2))
    0 < alpha ∧ beta2 ∈ Set.Ico (1 / 2 : ℝ) 1 ∧ 0 < phi ∧
      p ≤ P.real {ω | ∃ Kstar : ℕ,
        quadObj Q xStar
          (adamNoMomIter (quadGrad Q xStar) alpha beta2 phi delta (x0 ω) Kstar) < ε ^ 2 / 2 ∧
        (Kstar : ℝ) ≤ 144 * kappaAdam hQ theta zeta p * Real.log R *
          Real.log (Real.log (Real.exp 4 * max 1 (‖gBar hQ xStar (x0 ω)‖ / ε))) + 1} := by
  intro phi pTilde R alpha beta2 delta
  have hprobP := hinit.isProbabilityMeasure
  have hp_ioo : p ∈ Set.Ioo (0 : ℝ) 1 := ⟨lt_of_lt_of_le (Real.exp_pos (-1)) hp.1, hp.2⟩
  have hζ_pos : 0 < zeta := zero_lt_one.trans_le hinit.one_le_zeta
  obtain ⟨-, hpTilde_mem, htail⟩ := lem3_jan7 hinit hp
  have hpTilde_ioc : pTilde ∈ Set.Ioc (0 : ℝ) 1 := by
    have hlogp : 0 < Real.log (1 / p) := Real.log_pos (one_lt_one_div hp_ioo.1 hp_ioo.2)
    have hpT_pos : 0 < pTilde := Real.rpow_pos_of_pos (div_pos hlogp (mul_pos hζ_pos
      (add_pos_of_pos_of_nonneg zero_lt_one (div_nonneg hlogp.le (Nat.cast_nonneg d))))) _
    exact ⟨hpT_pos, hpTilde_mem.2⟩
  obtain ⟨hphi_pos, -, halpha_pos, -, hbeta2, -⟩ :=
    thm3_hyperparams_valid hQ ε hinit.b_pos hpTilde_ioc
  refine ⟨halpha_pos, hbeta2, hphi_pos, htail.trans (measureReal_mono (fun ω hω ↦ ?_)
    (measure_ne_top P _))⟩
  obtain ⟨Kstar, hobj, hKstar⟩ := (thm3_deterministic_pointwise hQ hinit.b_pos
    (hinit.infNorm_gHat_le ω) hpTilde_ioc hω hε).2.2.2
  exact ⟨Kstar, hobj, (kappaAdam_eq_kappaBar_mul_min (theta := theta) hQ hζ_pos hp_ioo) ▸ hKstar⟩

/-- Existence of Adam hyperparameters yielding `f(x_{K*}) < ε² / 2` with probability at least `p`
under `RandomInitAssumption` (`thm3`, `main-adam.tex` L184–191). -/
theorem thm3 {Ω : Type*} [MeasurableSpace Ω] {d : ℕ} [NeZero d]
    {Q : Matrix (Fin d) (Fin d) ℝ} (hQ : Q.PosDef)
    {xStar : EuclideanSpace ℝ (Fin d)} {B theta zeta : ℝ} {P : Measure Ω}
    {x0 : Ω → EuclideanSpace ℝ (Fin d)} (hinit : RandomInitAssumption Q xStar B theta zeta P x0)
    {p : ℝ} (hp : p ∈ Set.Ico (Real.exp (-1)) 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ alpha beta2 phi : ℝ, ∃ delta : ℕ → ℝ,
      0 < alpha ∧ beta2 ∈ Set.Ico (1 / 2 : ℝ) 1 ∧ 0 < phi ∧
        p ≤ P.real {ω | ∃ Kstar : ℕ,
          quadObj Q xStar
            (adamNoMomIter (quadGrad Q xStar) alpha beta2 phi delta (x0 ω) Kstar) < ε ^ 2 / 2 ∧
          (Kstar : ℝ) ≤ 144 * kappaAdam hQ theta zeta p *
            Real.log (Real.exp 4 * max 1 (Real.sqrt d * B / (rho1 hQ * ε))) *
            Real.log (Real.log (Real.exp 4 * max 1 (‖gBar hQ xStar (x0 ω)‖ / ε))) + 1} :=
  ⟨_, _, _, _, thm3_det hQ hinit hp hε⟩

/-- Convergence from i.i.d. uniform initialization on `[-2B, 2B]^d` for `ν`-diagonally-dominant
Hessians with `ν ≤ 1 / (3d)` (`unif-hard`, `main-adam.tex` L614–625). -/
theorem thm3_approxDiag_unif {Ω : Type*} [MeasurableSpace Ω] {d : ℕ} [NeZero d]
    {Q : Matrix (Fin d) (Fin d) ℝ} {ν : ℝ} (hQ : Q.PosDef) (hdom : IsNuDiagDominant ν Q)
    (hν : ν ≤ 1 / (3 * (d : ℝ))) {B : ℝ} (hB : 0 < B) {P : Measure Ω}
    {x0 : Ω → EuclideanSpace ℝ (Fin d)}
    (h : IsIIDSample (fun i ω ↦ x0 ω i)
      (TauCeti.Probability.uniformMeasure (-2 * B) (2 * B)) P)
    {xStar : EuclideanSpace ℝ (Fin d)} (hxStar : infNorm xStar ≤ B) {p : ℝ}
    (hp : p ∈ Set.Ioo (0 : ℝ) 1) (hp_half : 1 / 2 < Real.log (1 / p) / (1 + Real.log (1 / p) / d))
    {ε : ℝ} (hε : 0 < ε) :
    let pTilde : ℝ := Real.log (1 / p) / (1 + Real.log (1 / p) / d)
    let B' : ℝ := (4 / 3 : ℝ) * B
    let t' : ℝ := (3 / 4 : ℝ) * min (pTilde - 1 / 2) 1
    let phi : ℝ := kappaHat hQ * Real.sqrt d * B' * qMin Q
    let R : ℝ := Real.exp 4 * max 1 (Real.sqrt d * B' / (rho1 hQ * ε))
    let alpha : ℝ := (kappaHat hQ * Real.sqrt d * B' / Real.sqrt (mu1 hQ * mu2 hQ)) *
      (max (t' ^ 2 / (kappaHat hQ ^ 2 * (d : ℝ) ^ 3)) (1 / kappaDiag Q ^ 2)) ^ (1 / 4 : ℝ) *
      (Real.log R) ^ (-(1 / 2 : ℝ))
    let beta2 : ℝ := 1 - alpha ^ 2 * (mu1 hQ) ^ 2 / (72 * (kappaHat hQ) ^ 2 * d * B' ^ 2)
    let delta : ℕ → ℝ := fun k ↦ beta2 ^ ((k : ℝ) / 2) / Real.sqrt (2 * (1 - beta2))
    0 < 2 * pTilde - 1 ∧ 0 < alpha ∧ beta2 ∈ Set.Ico (1 / 2 : ℝ) 1 ∧ 0 < phi ∧
      p ≤ P.real {ω | (2 * pTilde - 1) * B / d <
          (Finset.univ.inf' Finset.univ_nonempty fun i ↦ |gHat Q xStar (x0 ω) i|) ∧
        ∃ Kstar : ℕ,
          quadObj Q xStar
            (adamNoMomIter (quadGrad Q xStar) alpha beta2 phi delta (x0 ω) Kstar) < ε ^ 2 / 2 ∧
          (Kstar : ℝ) ≤ 192 * (kappaBar Q * min (kappaHat hQ * (d : ℝ) ^ (3 / 2 : ℝ) /
            min (pTilde - 1 / 2) 1) (kappaDiag Q)) * Real.log R *
            Real.log (Real.log (Real.exp 4 * max 1 (‖gBar hQ xStar (x0 ω)‖ / ε))) + 1} := by
  intro pTilde B' t' phi R alpha beta2 delta
  have hprobP := h.isProbabilityMeasure_left
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (Nat.pos_of_neZero d)
  have hd_ge1 : (1 : ℝ) ≤ d := Nat.one_le_cast.mpr (Nat.pos_of_neZero d)
  have hB'_pos : 0 < B' := mul_pos (by norm_num) hB
  have ht'_ioc : t' ∈ Set.Ioc (0 : ℝ) 1 := ⟨mul_pos (by norm_num)
    (lt_min (by linarith only [hp_half]) zero_lt_one),
    by dsimp [t']; linarith only [min_le_right (pTilde - 1 / 2) 1]⟩
  obtain ⟨hphi_pos, hlogR_ge, halpha_pos, -, hbeta2, -⟩ :=
    thm3_hyperparams_valid hQ ε hB'_pos ht'_ioc
  refine ⟨by dsimp [pTilde] at *; linarith only [hp_half], halpha_pos, hbeta2, hphi_pos,
    (approxDiag_unif_min_gHat_bound_of_le hQ hdom hν hB h hxStar hp).trans
      (measureReal_mono (fun ω ⟨hω_box, hω_min⟩ ↦ ?_) (measure_ne_top P _))⟩
  have hinf_z : infNorm (x0 ω - xStar) ≤ 3 * B := by
    have hinf_x0 : infNorm (x0 ω) ≤ 2 * B := (infNorm_le_iff (by linarith only [hB])).mpr hω_box
    simp only [infNorm_def] at hinf_x0 hxStar ⊢
    exact (norm_sub_le (x0 ω).ofLp xStar.ofLp).trans (by linarith only [hinf_x0, hxStar])
  have hν_le : ν ≤ 1 / 3 :=
    hν.trans (div_le_div_of_nonneg_left zero_le_one (by norm_num) (by linarith only [hd_ge1]))
  have hinf_gHat : infNorm (gHat Q xStar (x0 ω)) ≤ 3 * B' := by
    calc infNorm (gHat Q xStar (x0 ω))
        ≤ (1 + ν) * infNorm (x0 ω - xStar) := infNorm_gHat_le_of_isNuDiagDominant hQ hdom _ _
      _ ≤ (1 + 1 / 3) * (3 * B) :=
          mul_le_mul (by linarith only [hν_le]) hinf_z (infNorm_nonneg _) (by norm_num)
      _ = 3 * B' := by dsimp [B']; ring
  have hgMin' : 2 * t' * B' / d <
      Finset.univ.inf' Finset.univ_nonempty fun i ↦ |gHat Q xStar (x0 ω) i| :=
    lt_of_le_of_lt ((show 2 * t' * B' / d = (2 * min (pTilde - 1 / 2) 1) * B / d by
      dsimp [t', B']; ring).trans_le (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (by linarith only [min_le_left (pTilde - 1 / 2) 1]) hB.le)
        hd_pos.le)) hω_min
  obtain ⟨Kstar, hobj, hKstar⟩ :=
    (thm3_deterministic_pointwise hQ hB'_pos hinf_gHat ht'_ioc hgMin' hε).2.2.2
  have hmin_le : min (kappaHat hQ * (d : ℝ) ^ (3 / 2 : ℝ) / t') (kappaDiag Q) ≤
      (4 / 3 : ℝ) * min (kappaHat hQ * (d : ℝ) ^ (3 / 2 : ℝ) / min (pTilde - 1 / 2) 1)
        (kappaDiag Q) := by
    rw [mul_min_of_nonneg _ _ (by norm_num)]
    exact min_le_min (by dsimp [t']; ring_nf; exact le_rfl) (by linarith only [one_le_kappaDiag hQ])
  have hkbar := zero_le_one.trans (one_le_kappaBar hQ)
  have hlogR : 0 ≤ Real.log R := by linarith only [hlogR_ge]
  have hlogR0 : 0 ≤ Real.log (Real.log (Real.exp 4 * max 1 (‖gBar hQ xStar (x0 ω)‖ / ε))) :=
    Real.log_nonneg (by linarith only [four_le_log_exp4_mul_max (x := ‖gBar hQ xStar (x0 ω)‖ / ε)])
  have hprod_le : 144 * (kappaBar Q * min (kappaHat hQ * (d : ℝ) ^ (3 / 2 : ℝ) / t')
        (kappaDiag Q)) * Real.log R *
        Real.log (Real.log (Real.exp 4 * max 1 (‖gBar hQ xStar (x0 ω)‖ / ε))) ≤
      192 * (kappaBar Q * min (kappaHat hQ * (d : ℝ) ^ (3 / 2 : ℝ) / min (pTilde - 1 / 2) 1)
        (kappaDiag Q)) * Real.log R *
        Real.log (Real.log (Real.exp 4 * max 1 (‖gBar hQ xStar (x0 ω)‖ / ε))) := by
    calc 144 * (kappaBar Q * min (kappaHat hQ * (d : ℝ) ^ (3 / 2 : ℝ) / t') (kappaDiag Q)) *
            Real.log R * Real.log (Real.log (Real.exp 4 * max 1 (‖gBar hQ xStar (x0 ω)‖ / ε)))
        ≤ 144 * (kappaBar Q * ((4 / 3 : ℝ) * min (kappaHat hQ * (d : ℝ) ^ (3 / 2 : ℝ) /
            min (pTilde - 1 / 2) 1) (kappaDiag Q))) * Real.log R *
            Real.log (Real.log (Real.exp 4 * max 1 (‖gBar hQ xStar (x0 ω)‖ / ε))) := by gcongr
      _ = 192 * (kappaBar Q * min (kappaHat hQ * (d : ℝ) ^ (3 / 2 : ℝ) / min (pTilde - 1 / 2) 1)
            (kappaDiag Q)) * Real.log R *
            Real.log (Real.log (Real.exp 4 * max 1 (‖gBar hQ xStar (x0 ω)‖ / ε))) := by ring
  exact ⟨hω_min, Kstar, hobj, by linarith only [hKstar, hprod_le]⟩

/-! ### Condition number simplifications and diagonal-dominance remarks -/

/-- Simplified upper bound for `kappaAdam` (`eq:6-jan8`, `main-adam.tex` L193–196). -/
theorem kappaAdam_le_simple {d : ℕ} [NeZero d] {Q : Matrix (Fin d) (Fin d) ℝ} (hQ : Q.PosDef)
    {theta zeta p : ℝ} (hζ : 0 ≤ zeta) (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    let c : ℝ := zeta ^ (1 / theta) * (1 + Real.log (1 / p) / d) ^ (1 / theta) /
      (Real.log (1 / p)) ^ (1 / theta)
    kappaAdam hQ theta zeta p ≤
      min (c * ((d : ℝ) * kappaBar Q * Real.sqrt (d * kappaBar Q * kappaDiag Q)))
        (kappaBar Q * kappaDiag Q) := by
  intro c
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (Nat.pos_of_neZero d)
  have hlog : 0 < Real.log (1 / p) := Real.log_pos (one_lt_one_div hp.1 hp.2)
  have h1d : 0 < 1 + Real.log (1 / p) / d := by positivity
  have hc_nn : 0 ≤ c := div_nonneg (mul_nonneg (Real.rpow_nonneg hζ _)
    (Real.rpow_nonneg h1d.le _)) (Real.rpow_nonneg hlog.le _)
  have hkbar_nn : 0 ≤ kappaBar Q := zero_le_one.trans (one_le_kappaBar hQ)
  have hkdiag_nn : 0 ≤ kappaDiag Q := zero_le_one.trans (one_le_kappaDiag hQ)
  have hkhat_le : kappaHat hQ * (d : ℝ) ^ (3 / 2 : ℝ) ≤
      d * Real.sqrt (d * kappaBar Q * kappaDiag Q) := by
    rw [show (d : ℝ) ^ (3 / 2 : ℝ) = d * Real.sqrt d by
      rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hd_pos, Real.rpow_one,
        Real.sqrt_eq_rpow]]
    exact (mul_le_mul_of_nonneg_right (kappaHat_le_sqrt_kappaDiag_mul_kappaBar hQ)
      (by positivity)).trans_eq (by
        rw [mul_left_comm, ← Real.sqrt_mul (mul_nonneg hkdiag_nn hkbar_nn)]; ring_nf)
  have hterm : kappaBar Q * ((kappaHat hQ * (d : ℝ) ^ (3 / 2 : ℝ) /
        (Real.log (1 / p)) ^ (1 / theta)) * zeta ^ (1 / theta) *
        (1 + Real.log (1 / p) / d) ^ (1 / theta)) ≤
      c * ((d : ℝ) * kappaBar Q * Real.sqrt (d * kappaBar Q * kappaDiag Q)) :=
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hkhat_le hkbar_nn) hc_nn).trans'
      (by dsimp [c]; ring_nf; exact le_rfl) |>.trans_eq (by ring)
  rw [kappaAdam_def, mul_min_of_nonneg _ _ hkbar_nn]; exact min_le_min hterm le_rfl

/-- Dimension regimes for `d * kappaBar Q * Real.sqrt (d * kappaBar Q * kappaDiag Q) <
Q.l2CondNumber` (`remark-2-jan8`, `main-adam.tex` L198–201). -/
theorem remark_2_jan8 {d : ℕ} [NeZero d] {Q : Matrix (Fin d) (Fin d) ℝ} (hQ : Q.PosDef) :
    ((d : ℝ) < (Q.l2CondNumber ^ 2 / (kappaDiag Q * kappaBar Q ^ 3)) ^ (1 / 3 : ℝ) →
      (d : ℝ) * kappaBar Q * Real.sqrt (d * kappaBar Q * kappaDiag Q) < Q.l2CondNumber) ∧
    ((d : ℝ) < Q.l2CondNumber ^ (1 / 3 : ℝ) / kappaBar Q →
      (d : ℝ) * kappaBar Q * Real.sqrt (d * kappaBar Q * kappaDiag Q) < Q.l2CondNumber) := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (Nat.pos_of_neZero d)
  have hkbar : 0 < kappaBar Q := zero_lt_one.trans_le (one_le_kappaBar hQ)
  have hkdiag : 0 < kappaDiag Q := zero_lt_one.trans_le (one_le_kappaDiag hQ)
  have hkdiag_le := kappaDiag_le_l2CondNumber hQ
  have hl2 : 0 < Q.l2CondNumber := hkdiag.trans_le hkdiag_le
  have hsq_eq : ((d : ℝ) * kappaBar Q * Real.sqrt (d * kappaBar Q * kappaDiag Q)) ^ 2 =
      (d : ℝ) ^ 3 * kappaBar Q ^ 3 * kappaDiag Q := by
    rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]; ring
  refine ⟨fun h1 ↦ ?_, fun h2 ↦ ?_⟩
  · have hp := pow_lt_pow_left₀ h1 hd_pos.le (show 3 ≠ 0 by norm_num)
    conv at hp => rhs; rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul (by positivity),
      show (1 / 3 : ℝ) * (3 : ℕ) = 1 by norm_num, Real.rpow_one]
    have hmul := mul_lt_mul_of_pos_right hp (mul_pos hkdiag (pow_pos hkbar 3))
    rw [div_mul_cancel₀ _ (mul_pos hkdiag (pow_pos hkbar 3)).ne'] at hmul
    exact lt_of_pow_lt_pow_left₀ 2 hl2.le (hsq_eq ▸ by linarith only [hmul])
  · have hp := pow_lt_pow_left₀ ((lt_div_iff₀ hkbar).mp h2) (by positivity)
      (show 3 ≠ 0 by norm_num)
    conv at hp => rhs; rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul hl2.le,
      show (1 / 3 : ℝ) * (3 : ℕ) = 1 by norm_num, Real.rpow_one]
    rw [mul_pow] at hp
    exact lt_of_pow_lt_pow_left₀ 2 hl2.le (hsq_eq ▸ (mul_lt_mul_of_pos_right hp hkdiag).trans_le
      ((mul_le_mul_of_nonneg_left hkdiag_le hl2.le).trans_eq (sq _).symm))

/-- Diagonal-dominance specialization (`rmk-diag-dom`, `main-adam.tex` L219–222). -/
theorem rmk_diag_dom {d : ℕ} [NeZero d] {Q : Matrix (Fin d) (Fin d) ℝ} {ν : ℝ}
    (hQ : Q.PosDef) (hdom : IsNuDiagDominant ν Q) :
    let mNu : ℝ := (1 + ν) / (1 - ν)
    kappaBar Q ≤ mNu ∧ Q.l2CondNumber ≤ mNu * kappaDiag Q ∧
      (d : ℝ) * kappaBar Q * Real.sqrt (d * kappaBar Q * kappaDiag Q) ≤
        (d : ℝ) * mNu * Real.sqrt (d * mNu * kappaDiag Q) ∧
      ((d : ℝ) < Q.l2CondNumber ^ (1 / 3 : ℝ) / mNu →
        (d : ℝ) * kappaBar Q * Real.sqrt (d * kappaBar Q * kappaDiag Q) < Q.l2CondNumber) := by
  intro mNu; obtain ⟨-, hkbar, hkcond⟩ := prop_bar_kappa hQ hdom
  have hd_nn : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hkbar_pos : 0 < kappaBar Q := zero_lt_one.trans_le (one_le_kappaBar hQ)
  have hkdiag_nn : 0 ≤ kappaDiag Q := zero_le_one.trans (one_le_kappaDiag hQ)
  have hl2_nn : 0 ≤ Q.l2CondNumber := hkdiag_nn.trans (kappaDiag_le_l2CondNumber hQ)
  exact ⟨hkbar, hkcond, mul_le_mul (mul_le_mul_of_nonneg_left hkbar hd_nn)
    (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hkbar hd_nn)
      hkdiag_nn)) (Real.sqrt_nonneg _) (mul_nonneg hd_nn (hkbar_pos.le.trans hkbar)),
    fun hlt ↦ (remark_2_jan8 hQ).2 (lt_of_lt_of_le hlt
      (div_le_div_of_nonneg_left (Real.rpow_nonneg hl2_nn _) hkbar_pos hkbar))⟩

/-- Upper bound on `kappaAdam` under `IsNuDiagDominant ν Q`. -/
theorem kappaAdam_le_of_isNuDiagDominant {d : ℕ} [NeZero d] {Q : Matrix (Fin d) (Fin d) ℝ}
    {ν : ℝ} (hQ : Q.PosDef) (hdom : IsNuDiagDominant ν Q)
    {theta zeta p : ℝ} (hζ : 0 ≤ zeta) (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    let mNu : ℝ := (1 + ν) / (1 - ν)
    let c : ℝ := zeta ^ (1 / theta) * (1 + Real.log (1 / p) / d) ^ (1 / theta) /
      (Real.log (1 / p)) ^ (1 / theta)
    kappaAdam hQ theta zeta p ≤
      min (c * ((d : ℝ) * mNu * Real.sqrt (d * mNu * kappaDiag Q))) (mNu * kappaDiag Q) := by
  intro mNu c
  have hlog : 0 < Real.log (1 / p) := Real.log_pos (one_lt_one_div hp.1 hp.2)
  have hc_nn : 0 ≤ c := div_nonneg (mul_nonneg (Real.rpow_nonneg hζ _)
    (Real.rpow_nonneg (by positivity) _)) (Real.rpow_nonneg hlog.le _)
  obtain ⟨hkbar, -, hterm, -⟩ := rmk_diag_dom hQ hdom
  exact (kappaAdam_le_simple hQ hζ hp).trans (min_le_min (mul_le_mul_of_nonneg_left hterm hc_nn)
    (mul_le_mul_of_nonneg_right hkbar (zero_le_one.trans (one_le_kappaDiag hQ))))

/-! ### Non-vacuity witness on a non-diagonal `2 × 2` positive-definite Hessian -/

/-- Non-vacuity witness on `Q = Matrix.of ![![2, 1 / 4], ![1 / 4, 2]]`: establishes
`Q 0 1 ≠ 0`, `Q.PosDef`, `IsNuDiagDominant (1 / 8) Q`, `1 / 8 ≤ 1 / (3 * 2)`,
`RandomInitAssumption Q 0 1 1 1` for the preimage uniform box initialization, and `thm3`. -/
theorem generalQuad_nonvacuity_witness :
    let Q : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![2, 1 / 4], ![1 / 4, 2]]
    let x0 : (Fin 2 → ℝ) → EuclideanSpace ℝ (Fin 2) :=
      fun ω ↦ (diagInv Q * Q)⁻¹.toEuclideanLin (unifClippedVec 1 ω)
    Q 0 1 ≠ 0 ∧ Q.PosDef ∧ IsNuDiagDominant (1 / 8) Q ∧ (1 / 8 : ℝ) ≤ 1 / (3 * ((2 : ℕ) : ℝ)) ∧
      RandomInitAssumption Q 0 1 1 1 (unifBoxMeasure 2 1) x0 ∧
      ∃ hQ : Q.PosDef, ∃ alpha beta2 phi : ℝ, ∃ delta : ℕ → ℝ,
        0 < alpha ∧ beta2 ∈ Set.Ico (1 / 2 : ℝ) 1 ∧ 0 < phi ∧
          (1 / 2 : ℝ) ≤ (unifBoxMeasure 2 1).real {ω | ∃ Kstar : ℕ,
            quadObj Q 0
              (adamNoMomIter (quadGrad Q 0) alpha beta2 phi delta (x0 ω) Kstar) <
                (1 / 2 : ℝ) ^ 2 / 2 ∧
            (Kstar : ℝ) ≤ 144 * kappaAdam hQ 1 1 (1 / 2) *
              Real.log (Real.exp 4 * max 1 (Real.sqrt 2 * 1 / (rho1 hQ * (1 / 2)))) *
              Real.log (Real.log (Real.exp 4 * max 1 (‖gBar hQ 0 (x0 ω)‖ / (1 / 2)))) + 1} := by
  intro Q x0
  have hQ_pos : Q.PosDef := by
    refine PosDef.of_dotProduct_mulVec_pos (by ext i j; fin_cases i <;> fin_cases j <;> rfl)
      fun x hx ↦ ?_
    have hquad : star x ⬝ᵥ Q *ᵥ x = (7 / 4 : ℝ) * ((x 0) ^ 2 + (x 1) ^ 2) +
        (1 / 4 : ℝ) * (x 0 + x 1) ^ 2 := by
      simp only [dotProduct, mulVec, Fin.sum_univ_two, Pi.star_apply, star_trivial,
        Matrix.of_apply, Q, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]; ring
    have hne : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
      by_contra hboth; push Not at hboth
      exact hx (funext fun i ↦ by fin_cases i <;> simp [hboth])
    have hpos : 0 < (x 0) ^ 2 + (x 1) ^ 2 := hne.elim
      (fun h0 ↦ by have := sq_pos_of_ne_zero h0; positivity)
      (fun h1 ↦ by have := sq_pos_of_ne_zero h1; positivity)
    rw [hquad]; linarith only [hpos, show 0 ≤ (1 / 4 : ℝ) * (x 0 + x 1) ^ 2 by positivity]
  have hdom : IsNuDiagDominant (1 / 8) Q := ⟨by norm_num, by norm_num, fun i ↦ by
    fin_cases i <;>
    · simp only [Q, Matrix.offDiagRowSum_def, Real.norm_eq_abs, Matrix.of_apply]; norm_num⟩
  have hT_unit : IsUnit (diagInv Q * Q) := (isUnit_diagInv hQ_pos).mul hQ_pos.isUnit
  have hTx0 : ∀ ω : Fin 2 → ℝ, (diagInv Q * Q).toEuclideanLin (x0 ω) = unifClippedVec 1 ω :=
    fun ω ↦ by dsimp [x0]; rw [← LinearMap.comp_apply, ← toLpLin_mul_same,
      Matrix.mul_nonsing_inv _ ((diagInv Q * Q).isUnit_iff_isUnit_det.mp hT_unit),
      toLpLin_one, LinearMap.id_apply]
  have hrand : RandomInitAssumption Q 0 1 1 1 (unifBoxMeasure 2 1) x0 := by
    refine ⟨isProbabilityMeasure_unifBoxMeasure zero_lt_one, zero_lt_one, ⟨zero_lt_one, le_rfl⟩,
      le_rfl, ?_, by simp [map_zero, infNorm_def],
      fun ω ↦ hTx0 ω ▸ infNorm_unifClippedVec_le zero_le_one ω, fun t ht htd ↦ ?_⟩
    · rw [show x0 = fun ω ↦
          (toEuclideanCLM (n := Fin 2) (𝕜 := ℝ) (diagInv Q * Q)⁻¹) (unifClippedVec 1 ω) by
        ext ω i; simp [x0]]
      exact (toEuclideanCLM (n := Fin 2) (𝕜 := ℝ) (diagInv Q * Q)⁻¹).continuous.measurable.comp
        (measurable_unifClippedVec 1)
    · rw [Real.rpow_one, one_mul] at htd ⊢
      simp_rw [show ∀ ω, gHat Q 0 (x0 ω) = unifClippedVec 1 ω from
        fun ω ↦ by rw [gHat_eq_diagInv_mul_toEuclideanLin, sub_zero, hTx0 ω]]
      simpa only [PiLp.zero_apply, sub_zero] using
        (lem5_jan3_tail (xStar := (0 : EuclideanSpace ℝ (Fin 2)))
          zero_lt_one (isIIDSample_unifClippedVec zero_lt_one) ht.1 htd).2
  refine ⟨by simp [Q], hQ_pos, hdom, by norm_num, hrand, hQ_pos, ?_⟩
  simpa only [Nat.cast_ofNat] using
    thm3 hQ_pos hrand ⟨Real.exp_neg_one_lt_half.le, by norm_num⟩ (by norm_num : (0 : ℝ) < 1 / 2)

end Papers.arxiv_2402_07114
