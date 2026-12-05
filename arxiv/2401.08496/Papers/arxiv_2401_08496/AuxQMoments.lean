module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luca Cocconi, Letian Chen, "On the
   efficiency of an autonomous dynamic Szilard engine operating on a single active particle",
   arXiv:2401.08496 (v1), https://arxiv.org/abs/2401.08496v1. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2401_08496.HarmonicTrapMoments

/-!
# Steady-State Densities, Moments, and Ornstein–Uhlenbeck Convolution of `Q`

This module formalizes the specialization of Appendix A (Eqs. (29)–(30)) and Section III.C
(Eqs. (31)–(32)) of Luca Cocconi and Letian Chen, *On the efficiency of an autonomous dynamic
Szilard engine operating on a single active particle* (`arXiv:2401.08496v1`), under standard
Lean axioms.

## Main Definitions

* `Papers.arxiv_2401_08496.auxQVariance` and `Papers.arxiv_2401_08496.auxQMeanScale`:
  Gaussian variance `(ν^2 / D_x + D_Q) / (2 α)` and drift scale `ν^2 / (2 α D_x)` entering
  `P(Q | w)`.
* `Papers.arxiv_2401_08496.auxQCondDensity` and `Papers.arxiv_2401_08496.auxQMarginalDensity`:
  specialized stationary conditional density `P(Q | w)` (Eq. (29)) and marginal density `P(Q)`.
* `Papers.arxiv_2401_08496.auxQTildeCondDensity` and
  `Papers.arxiv_2401_08496.auxQTildeMarginalDensity`: zero measurement-noise (`D_Q = 0`)
  conditional density `P(Q̃ | w)` and marginal density `P(Q̃)`.

## Main Results

* `Papers.arxiv_2401_08496.integral_auxQCondDensity` and
  `Papers.arxiv_2401_08496.integral_auxQMarginalDensity`:
  normalization of `P(Q | w)` to `1 / 2` and `P(Q)` to `1`.
* `Papers.arxiv_2401_08496.auxQ_corr_eq` and `Papers.arxiv_2401_08496.auxQ_second_moment_eq`:
  exact steady-state moments `⟨w Q⟩ = Pe / 4` and
  `⟨Q^2⟩ = D_Q / (2 α) + (Pe / 2)(1 + Pe / 4)` (Eq. (30)), together with their `D_Q = 0`
  specializations `auxQTilde_corr_eq` and `auxQTilde_second_moment_eq`.
* `Papers.arxiv_2401_08496.auxQCondDensity_eq_conv_gaussian` and
  `Papers.arxiv_2401_08496.auxQMarginalDensity_eq_conv_gaussian`:
  Ornstein–Uhlenbeck Gaussian convolution representations
  `∫ dQ̃ N(Q; Q̃, D_Q/(2α)) P(Q̃ | w) = P(Q | w)` and `∫ dQ̃ N(Q; Q̃, D_Q/(2α)) P(Q̃) = P(Q)`.
-/

public section

noncomputable section

open scoped ENNReal NNReal Real
open MeasureTheory ProbabilityTheory Filter Topology Set

namespace Papers.arxiv_2401_08496

/-! ### Auxiliary Variable `Q` Densities and Moments (`Eqs. (29)–(30)`) -/

/-- Variance `(ν^2 / D_x + D_Q) / (2 α)` of the Gaussian kernel inside `P(Q | w)`. -/
def auxQVariance (ν α D_x D_Q : ℝ) : ℝ :=
  (ν ^ 2 / D_x + D_Q) / (2 * α)

/-- Definitional expansion of `auxQVariance`. -/
theorem auxQVariance_def (ν α D_x D_Q : ℝ) :
    auxQVariance ν α D_x D_Q = (ν ^ 2 / D_x + D_Q) / (2 * α) := by
  simp [auxQVariance]

/-- Pointwise evaluation of `auxQVariance`. -/
@[simp]
theorem auxQVariance_apply (ν α D_x D_Q : ℝ) :
    auxQVariance ν α D_x D_Q = (ν ^ 2 / D_x + D_Q) / (2 * α) := by
  simp [auxQVariance]

/-- Positivity of `auxQVariance` when `0 < α`, `0 < D_x`, `0 ≤ D_Q`, and `ν ≠ 0 ∨ 0 < D_Q`. -/
theorem auxQVariance_pos {ν α D_x D_Q : ℝ}
    (hα : 0 < α) (hD_x : 0 < D_x) (hD_Q : 0 ≤ D_Q) (hne : ν ≠ 0 ∨ 0 < D_Q) :
    0 < auxQVariance ν α D_x D_Q := by
  rw [auxQVariance_apply]
  refine div_pos ?_ (by linarith)
  rcases hne with hν | hDQ
  · linarith [div_pos (sq_pos_of_ne_zero hν) hD_x]
  · linarith [div_nonneg (sq_nonneg ν) hD_x.le]

/-- Drift scale `c₀ = ν^2 / (2 α D_x) = Pe / 2` in the conditional density `P(Q | w)`. -/
def auxQMeanScale (ν α D_x : ℝ) : ℝ :=
  ν ^ 2 / (2 * α * D_x)

/-- Definitional expansion of `auxQMeanScale`. -/
theorem auxQMeanScale_def (ν α D_x : ℝ) :
    auxQMeanScale ν α D_x = ν ^ 2 / (2 * α * D_x) := by
  simp [auxQMeanScale]

/-- Pointwise evaluation of `auxQMeanScale`. -/
@[simp]
theorem auxQMeanScale_apply (ν α D_x : ℝ) :
    auxQMeanScale ν α D_x = ν ^ 2 / (2 * α * D_x) := by
  simp [auxQMeanScale]

/-- Stationary conditional density `P(Q | w)` of the auxiliary measurement variable `Q` (Eq. (29),
normalized so `∫ Q, auxQCondDensity ν α D_x D_Q w Q = 1 / 2` and `∑ w, P(Q | w) = P(Q)`). -/
def auxQCondDensity (ν α D_x D_Q : ℝ) (w : Bool) (Q : ℝ) : ℝ :=
  tucciCondDensity α (2 * α) (ν ^ 2 / D_x + D_Q) (auxQMeanScale ν α D_x) w Q

/-- Definitional expansion of `auxQCondDensity`. -/
theorem auxQCondDensity_def (ν α D_x D_Q : ℝ) (w : Bool) (Q : ℝ) :
    auxQCondDensity ν α D_x D_Q w Q =
      tucciCondDensity α (2 * α) (ν ^ 2 / D_x + D_Q) (auxQMeanScale ν α D_x) w Q := by
  simp [auxQCondDensity]

/-- Hypergeometric normalization form of `P(Q | w)` matching Eq. (29) for `α ≠ 0`. -/
theorem auxQCondDensity_eq {ν α D_x D_Q : ℝ} (hα : α ≠ 0) (w : Bool) (Q : ℝ) :
    auxQCondDensity ν α D_x D_Q w Q =
      (8⁻¹ * (Real.ordinaryHypergeometricPfaff (1 : ℝ) (1 / 2) (3 / 2) (-1))⁻¹) *
        ∫ z in Ioo (-1 : ℝ) 1,
          ProbabilityTheory.gaussianPDFReal (auxQMeanScale ν α D_x * z)
            (Real.toNNReal (auxQVariance ν α D_x D_Q)) Q *
            (1 - trapSpin w * z) ^ (-1 / 2 : ℝ) * (1 + trapSpin w * z) ^ (1 / 2 : ℝ) := by
  have hhalf : α / (2 * α) = 1 / 2 := by field_simp [hα]
  have hsub : (1 / 2 : ℝ) - 1 = -1 / 2 := by norm_num
  have hnorm : tucciNormConst α (2 * α) / 2 =
      8⁻¹ * (Real.ordinaryHypergeometricPfaff (1 : ℝ) (1 / 2) (3 / 2) (-1))⁻¹ := by
    rw [tucciNormConst_specialization hα, ordinaryHypergeometricPfaff_one_half_neg_one]
    field_simp [Real.pi_ne_zero]
    norm_num
  rw [auxQCondDensity_def, tucciCondDensity_apply, hnorm, hhalf, hsub]
  congr 1

/-- Nonnegativity of `auxQCondDensity` for `0 < α`. -/
theorem auxQCondDensity_nonneg {ν α D_x D_Q : ℝ} (hα : 0 < α) (w : Bool) (Q : ℝ) :
    0 ≤ auxQCondDensity ν α D_x D_Q w Q :=
  tucciCondDensity_nonneg hα (by linarith) w Q

/-- Strict positivity of `auxQCondDensity` for `0 < α`, `0 < D_x`, `0 ≤ D_Q`, and
`ν ≠ 0 ∨ 0 < D_Q`. -/
theorem auxQCondDensity_pos {ν α D_x D_Q : ℝ}
    (hα : 0 < α) (hD_x : 0 < D_x) (hD_Q : 0 ≤ D_Q) (hne : ν ≠ 0 ∨ 0 < D_Q) (w : Bool) (Q : ℝ) :
    0 < auxQCondDensity ν α D_x D_Q w Q := by
  have hD : 0 < ν ^ 2 / D_x + D_Q := by
    rcases hne with hν | hDQ
    · linarith [div_pos (sq_pos_of_ne_zero hν) hD_x]
    · linarith [div_nonneg (sq_nonneg ν) hD_x.le]
  exact tucciCondDensity_pos hα (by linarith) hD w Q

/-- Normalization `∫ Q, auxQCondDensity ν α D_x D_Q w Q = 1 / 2`. -/
theorem integral_auxQCondDensity {ν α D_x D_Q : ℝ}
    (hα : 0 < α) (hD_x : 0 < D_x) (hD_Q : 0 ≤ D_Q) (hne : ν ≠ 0 ∨ 0 < D_Q) (w : Bool) :
    ∫ Q : ℝ, auxQCondDensity ν α D_x D_Q w Q = 1 / 2 := by
  have hD : 0 < ν ^ 2 / D_x + D_Q := by
    rcases hne with hν | hDQ
    · linarith [div_pos (sq_pos_of_ne_zero hν) hD_x]
    · linarith [div_nonneg (sq_nonneg ν) hD_x.le]
  exact integral_tucciCondDensity hα (by linarith) hD w

/-- Marginal steady-state probability density `P(Q) = P(Q | +1) + P(Q | -1)`. -/
def auxQMarginalDensity (ν α D_x D_Q Q : ℝ) : ℝ :=
  auxQCondDensity ν α D_x D_Q true Q + auxQCondDensity ν α D_x D_Q false Q

/-- Definitional expansion of `auxQMarginalDensity`. -/
theorem auxQMarginalDensity_def (ν α D_x D_Q Q : ℝ) :
    auxQMarginalDensity ν α D_x D_Q Q =
      auxQCondDensity ν α D_x D_Q true Q + auxQCondDensity ν α D_x D_Q false Q := by
  simp [auxQMarginalDensity]

/-- Nonnegativity of `auxQMarginalDensity` for `0 < α`. -/
theorem auxQMarginalDensity_nonneg {ν α D_x D_Q : ℝ} (hα : 0 < α) (Q : ℝ) :
    0 ≤ auxQMarginalDensity ν α D_x D_Q Q :=
  add_nonneg (auxQCondDensity_nonneg hα true Q) (auxQCondDensity_nonneg hα false Q)

/-- Strict positivity of `auxQMarginalDensity`. -/
theorem auxQMarginalDensity_pos {ν α D_x D_Q : ℝ}
    (hα : 0 < α) (hD_x : 0 < D_x) (hD_Q : 0 ≤ D_Q) (hne : ν ≠ 0 ∨ 0 < D_Q) (Q : ℝ) :
    0 < auxQMarginalDensity ν α D_x D_Q Q :=
  add_pos (auxQCondDensity_pos hα hD_x hD_Q hne true Q)
    (auxQCondDensity_pos hα hD_x hD_Q hne false Q)

/-- Integrability of `auxQCondDensity` and its first two moments. -/
theorem integrable_auxQCondDensity {ν α D_x D_Q : ℝ}
    (hα : 0 < α) (hD_x : 0 < D_x) (hD_Q : 0 ≤ D_Q) (hne : ν ≠ 0 ∨ 0 < D_Q) (w : Bool) :
    Integrable (auxQCondDensity ν α D_x D_Q w) ∧
      Integrable (fun Q : ℝ ↦ Q * auxQCondDensity ν α D_x D_Q w Q) ∧
      Integrable (fun Q : ℝ ↦ Q ^ 2 * auxQCondDensity ν α D_x D_Q w Q) := by
  have hD : 0 < ν ^ 2 / D_x + D_Q := by
    rcases hne with hν | hDQ
    · linarith [div_pos (sq_pos_of_ne_zero hν) hD_x]
    · linarith [div_nonneg (sq_nonneg ν) hD_x.le]
  exact integrable_tucciCondDensity_mul_pow hα (by linarith) hD w

/-- Normalization `∫ Q, auxQMarginalDensity ν α D_x D_Q Q = 1`. -/
theorem integral_auxQMarginalDensity {ν α D_x D_Q : ℝ}
    (hα : 0 < α) (hD_x : 0 < D_x) (hD_Q : 0 ≤ D_Q) (hne : ν ≠ 0 ∨ 0 < D_Q) :
    ∫ Q : ℝ, auxQMarginalDensity ν α D_x D_Q Q = 1 := by
  have hT := (integrable_auxQCondDensity hα hD_x hD_Q hne true).1
  have hF := (integrable_auxQCondDensity hα hD_x hD_Q hne false).1
  simp_rw [auxQMarginalDensity_def]
  rw [integral_add hT hF, integral_auxQCondDensity hα hD_x hD_Q hne true,
    integral_auxQCondDensity hα hD_x hD_Q hne false]
  norm_num

private lemma integral_auxQCondDensity_mul_pow_eq (ν : ℝ) {α : ℝ} (hα : α ≠ 0)
    (D_x D_Q : ℝ) (w : Bool) (k : ℕ) :
    (fun Q : ℝ ↦ Q ^ k * auxQCondDensity ν α D_x D_Q w Q) =
      fun Q : ℝ ↦ (tucciNormConst α (2 * α) / 2) *
        (Q ^ k * ∫ z in Ioo (-1 : ℝ) 1,
          ProbabilityTheory.gaussianPDFReal (auxQMeanScale ν α D_x * z)
            (Real.toNNReal (auxQVariance ν α D_x D_Q)) Q *
            tucciBetaWeight (1 / 2) w z) := by
  ext Q
  rw [auxQCondDensity_def, tucciCondDensity_apply]
  have h12 : α / (2 * α) = 1 / 2 := by field_simp [hα]
  rw [h12]
  have hint_eq :
      (∫ z in Ioo (-1 : ℝ) 1,
        ProbabilityTheory.gaussianPDFReal (auxQMeanScale ν α D_x * z)
          (Real.toNNReal ((ν ^ 2 / D_x + D_Q) / (2 * α))) Q *
          (1 - trapSpin w * z) ^ ((1 / 2 : ℝ) - 1) * (1 + trapSpin w * z) ^ (1 / 2 : ℝ)) =
        ∫ z in Ioo (-1 : ℝ) 1,
          ProbabilityTheory.gaussianPDFReal (auxQMeanScale ν α D_x * z)
            (Real.toNNReal (auxQVariance ν α D_x D_Q)) Q *
            tucciBetaWeight (1 / 2) w z := by
    refine setIntegral_congr_fun measurableSet_Ioo fun z _ ↦ ?_
    rw [auxQVariance_apply, tucciBetaWeight_apply]
    ring
  rw [hint_eq]
  ring

/-- Conditional first moment `∫ Q, Q * P(Q | w) = trapSpin w * (Pe / 8)`. -/
theorem integral_id_mul_auxQCondDensity {ν α D_x D_Q : ℝ}
    (hα : 0 < α) (hD_x : 0 < D_x) (hD_Q : 0 ≤ D_Q) (hne : ν ≠ 0 ∨ 0 < D_Q) (w : Bool) :
    ∫ Q : ℝ, Q * auxQCondDensity ν α D_x D_Q w Q =
      trapSpin w * (ν ^ 2 / (α * D_x) / 8) := by
  have hv_pos : 0 < auxQVariance ν α D_x D_Q := auxQVariance_pos hα hD_x hD_Q hne
  let v := Real.toNNReal (auxQVariance ν α D_x D_Q)
  have hv : v ≠ 0 := by
    rw [ne_eq, Real.toNNReal_eq_zero]
    linarith [hv_pos]
  let c₀ := auxQMeanScale ν α D_x
  let ψ := tucciBetaWeight (1 / 2) w
  have hrew : (fun Q : ℝ ↦ Q * auxQCondDensity ν α D_x D_Q w Q) =
      fun Q : ℝ ↦ (tucciNormConst α (2 * α) / 2) *
        (Q * ∫ z in Ioo (-1 : ℝ) 1, ProbabilityTheory.gaussianPDFReal (c₀ * z) v Q * ψ z) := by
    have h1 := integral_auxQCondDensity_mul_pow_eq ν hα.ne' D_x D_Q w 1
    simpa only [pow_one] using h1
  rw [hrew, integral_const_mul]
  have hswap := fubini_gaussian_beta_moment c₀ id measurable_id ψ
    (measurable_tucciBetaWeight (1 / 2) w)
    (integrableOn_tucciBetaWeight (by norm_num) w)
    (fun z _ ↦ integrable_id_mul_gaussianPDFReal _ _)
    ⟨1 + (v : ℝ) + c₀ ^ 2, fun z hz ↦ by
      dsimp only [id_eq]
      have hle : ∀ x : ℝ, |x| * ProbabilityTheory.gaussianPDFReal (c₀ * z) v x ≤
          (1 + x ^ 2) * ProbabilityTheory.gaussianPDFReal (c₀ * z) v x := fun x ↦ by
        refine mul_le_mul_of_nonneg_right ?_ (ProbabilityTheory.gaussianPDFReal_nonneg _ _ _)
        rcases le_total |x| 1 with h | h
        · linarith [sq_nonneg x]
        · nlinarith [sq_abs x]
      have ha : Integrable (fun x : ℝ ↦ |x| * ProbabilityTheory.gaussianPDFReal (c₀ * z) v x) :=
        (integrable_id_mul_gaussianPDFReal (c₀ * z) v).abs.congr (ae_of_all _ fun x ↦ by
          simp only [abs_mul,
            abs_of_nonneg (ProbabilityTheory.gaussianPDFReal_nonneg (c₀ * z) v x)])
      have hr : Integrable (fun x : ℝ ↦
          (1 + x ^ 2) * ProbabilityTheory.gaussianPDFReal (c₀ * z) v x) := by
        refine ((ProbabilityTheory.integrable_gaussianPDFReal (c₀ * z) v).add
          (integrable_sq_mul_gaussianPDFReal (c₀ * z) v)).congr (ae_of_all _ fun x ↦ ?_)
        dsimp only [Pi.add_apply]
        ring
      have hint_le := integral_mono ha hr hle
      have hsum :
          (∫ x : ℝ, (1 + x ^ 2) * ProbabilityTheory.gaussianPDFReal (c₀ * z) v x) =
            1 + ((v : ℝ) + (c₀ * z) ^ 2) := by
        simp_rw [add_mul, one_mul]
        rw [integral_add (ProbabilityTheory.integrable_gaussianPDFReal _ _)
          (integrable_sq_mul_gaussianPDFReal _ _),
          ProbabilityTheory.integral_gaussianPDFReal_eq_one _ hv,
          integral_sq_mul_gaussianPDFReal _ hv]
      have hz_sq : z ^ 2 ≤ 1 := by rcases hz with ⟨hz1, hz2⟩; nlinarith
      have hc_sq : (c₀ * z) ^ 2 ≤ c₀ ^ 2 := by
        calc (c₀ * z) ^ 2 = c₀ ^ 2 * z ^ 2 := by ring
          _ ≤ c₀ ^ 2 * 1 := mul_le_mul_of_nonneg_left hz_sq (sq_nonneg c₀)
          _ = c₀ ^ 2 := mul_one _
      linarith [hint_le, hsum]⟩
  dsimp only [id_eq] at hswap
  rw [hswap]
  have hinner :
      (∫ z in Ioo (-1 : ℝ) 1,
        (∫ x : ℝ, x * ProbabilityTheory.gaussianPDFReal (c₀ * z) v x) * ψ z) =
        c₀ * ∫ z in Ioo (-1 : ℝ) 1, z * ψ z := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioo fun z _ ↦ ?_
    rw [integral_id_mul_gaussianPDFReal _ hv]
    ring
  rw [hinner, show ∫ z in Ioo (-1 : ℝ) 1, z * ψ z = trapSpin w * (Real.pi / 2) from
    integral_z_mul_tucciBetaWeight w, tucciNormConst_specialization hα.ne']
  dsimp only [c₀]
  rw [auxQMeanScale_apply]
  field_simp [Real.pi_ne_zero, hα.ne', hD_x.ne']
  ring

/-- Steady-state correlation `⟨w Q⟩ = Pe / 4` (Eq. (30)). -/
theorem auxQ_corr_eq {ν α D_x D_Q : ℝ}
    (hα : 0 < α) (hD_x : 0 < D_x) (hD_Q : 0 ≤ D_Q) (hne : ν ≠ 0 ∨ 0 < D_Q) :
    ∑ w : Bool, trapSpin w * ∫ Q : ℝ, Q * auxQCondDensity ν α D_x D_Q w Q =
      (ν ^ 2 / (α * D_x)) / 4 := by
  rw [Fintype.sum_bool,
    integral_id_mul_auxQCondDensity hα hD_x hD_Q hne true,
    integral_id_mul_auxQCondDensity hα hD_x hD_Q hne false]
  simp only [trapSpin_true, trapSpin_false]
  ring

/-- Conditional second moment `∫ Q, Q^2 * P(Q | w)` for each spin `w : Bool`. -/
theorem integral_sq_mul_auxQCondDensity {ν α D_x D_Q : ℝ}
    (hα : 0 < α) (hD_x : 0 < D_x) (hD_Q : 0 ≤ D_Q) (hne : ν ≠ 0 ∨ 0 < D_Q) (w : Bool) :
    ∫ Q : ℝ, Q ^ 2 * auxQCondDensity ν α D_x D_Q w Q =
      (D_Q / (2 * α) + (ν ^ 2 / (α * D_x) / 2) * (1 + (ν ^ 2 / (α * D_x)) / 4)) / 2 := by
  have hv_pos : 0 < auxQVariance ν α D_x D_Q := auxQVariance_pos hα hD_x hD_Q hne
  let v := Real.toNNReal (auxQVariance ν α D_x D_Q)
  have hv : v ≠ 0 := by
    rw [ne_eq, Real.toNNReal_eq_zero]
    linarith [hv_pos]
  have hv_coe : (v : ℝ) = auxQVariance ν α D_x D_Q := Real.coe_toNNReal _ hv_pos.le
  let c₀ := auxQMeanScale ν α D_x
  let ψ := tucciBetaWeight (1 / 2) w
  have hrew : (fun Q : ℝ ↦ Q ^ 2 * auxQCondDensity ν α D_x D_Q w Q) =
      fun Q : ℝ ↦ (tucciNormConst α (2 * α) / 2) *
        (Q ^ 2 * ∫ z in Ioo (-1 : ℝ) 1, ProbabilityTheory.gaussianPDFReal (c₀ * z) v Q * ψ z) :=
    integral_auxQCondDensity_mul_pow_eq ν hα.ne' D_x D_Q w 2
  rw [hrew, integral_const_mul]
  have hswap := fubini_gaussian_beta_moment c₀ (fun x ↦ x ^ 2) (by fun_prop) ψ
    (measurable_tucciBetaWeight (1 / 2) w) (integrableOn_tucciBetaWeight (by norm_num) w)
    (fun z _ ↦ integrable_sq_mul_gaussianPDFReal _ _)
    ⟨(v : ℝ) + c₀ ^ 2, fun z hz ↦ by
      have habs : ∀ x : ℝ, |x ^ 2| = x ^ 2 := fun x ↦ abs_of_nonneg (sq_nonneg x)
      simp_rw [habs]
      rw [integral_sq_mul_gaussianPDFReal _ hv]
      have hz_sq : z ^ 2 ≤ 1 := by rcases hz with ⟨hz1, hz2⟩; nlinarith
      have hc_sq : (c₀ * z) ^ 2 ≤ c₀ ^ 2 := by
        calc (c₀ * z) ^ 2 = c₀ ^ 2 * z ^ 2 := by ring
          _ ≤ c₀ ^ 2 * 1 := mul_le_mul_of_nonneg_left hz_sq (sq_nonneg c₀)
          _ = c₀ ^ 2 := mul_one _
      linarith⟩
  rw [hswap]
  have hψ_int : IntegrableOn ψ (Ioo (-1 : ℝ) 1) := integrableOn_tucciBetaWeight (by norm_num) w
  have hψ_z2_int : IntegrableOn (fun z : ℝ ↦ z ^ 2 * ψ z) (Ioo (-1 : ℝ) 1) := by
    refine hψ_int.mono' (measurable_id.pow_const 2 |>.mul (measurable_tucciBetaWeight _ _)
      |>.aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with z hz
    have hψ_nn : 0 ≤ ψ z := (tucciBetaWeight_pos (ρ := 1 / 2) (σ := w) hz).le
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) hψ_nn)]
    have hz_sq : z ^ 2 ≤ 1 := by rcases hz with ⟨hz1, hz2⟩; nlinarith
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hz_sq hψ_nn
  have hinner :
      (∫ z in Ioo (-1 : ℝ) 1,
        (∫ x : ℝ, x ^ 2 * ProbabilityTheory.gaussianPDFReal (c₀ * z) v x) * ψ z) =
        (v : ℝ) * (∫ z in Ioo (-1 : ℝ) 1, ψ z) +
          c₀ ^ 2 * (∫ z in Ioo (-1 : ℝ) 1, z ^ 2 * ψ z) := by
    have hsplit :
        (∫ z in Ioo (-1 : ℝ) 1,
          (∫ x : ℝ, x ^ 2 * ProbabilityTheory.gaussianPDFReal (c₀ * z) v x) * ψ z) =
          ∫ z in Ioo (-1 : ℝ) 1, (v : ℝ) * ψ z + c₀ ^ 2 * (z ^ 2 * ψ z) := by
      refine setIntegral_congr_fun measurableSet_Ioo fun z _ ↦ ?_
      rw [integral_sq_mul_gaussianPDFReal _ hv]
      ring
    rw [hsplit, integral_add (hψ_int.const_mul (v : ℝ)) (hψ_z2_int.const_mul (c₀ ^ 2)),
      integral_const_mul, integral_const_mul]
  rw [hinner, integral_tucciBetaWeight (by norm_num) w,
    show ∫ z in Ioo (-1 : ℝ) 1, z ^ 2 * ψ z = Real.pi / 2 from
      integral_z_sq_mul_tucciBetaWeight w,
    show (2 : ℝ) ^ (2 * (1 / 2 : ℝ)) = 2 by norm_num,
    show (1 / 2 : ℝ) + 1 = 3 / 2 by norm_num, beta_three_halves_one_half,
    tucciNormConst_specialization hα.ne', hv_coe]
  dsimp only [c₀]
  rw [auxQVariance_apply, auxQMeanScale_apply]
  field_simp [Real.pi_ne_zero, hα.ne', hD_x.ne']
  ring

/-- Steady-state second moment `⟨Q^2⟩ = D_Q / (2 α) + (Pe / 2)(1 + Pe / 4)` (Eq. (30)). -/
theorem auxQ_second_moment_eq {ν α D_x D_Q : ℝ}
    (hα : 0 < α) (hD_x : 0 < D_x) (hD_Q : 0 ≤ D_Q) (hne : ν ≠ 0 ∨ 0 < D_Q) :
    ∫ Q : ℝ, Q ^ 2 * auxQMarginalDensity ν α D_x D_Q Q =
      D_Q / (2 * α) + (ν ^ 2 / (α * D_x) / 2) * (1 + (ν ^ 2 / (α * D_x)) / 4) := by
  have hT := (integrable_auxQCondDensity hα hD_x hD_Q hne true).2.2
  have hF := (integrable_auxQCondDensity hα hD_x hD_Q hne false).2.2
  have hrew : (fun Q : ℝ ↦ Q ^ 2 * auxQMarginalDensity ν α D_x D_Q Q) =
      fun Q : ℝ ↦ Q ^ 2 * auxQCondDensity ν α D_x D_Q true Q +
        Q ^ 2 * auxQCondDensity ν α D_x D_Q false Q := by
    ext Q
    rw [auxQMarginalDensity_def]
    ring
  rw [hrew, integral_add hT hF,
    integral_sq_mul_auxQCondDensity hα hD_x hD_Q hne true,
    integral_sq_mul_auxQCondDensity hα hD_x hD_Q hne false]
  ring

/-! ### Zero Measurement-Noise Limit (`Q̃`) and Gaussian Convolution (`Eqs. (31)–(32)`) -/

/-- Conditional steady-state density `P(Q̃ | w)` in the zero measurement-noise limit `D_Q = 0`. -/
def auxQTildeCondDensity (ν α D_x : ℝ) (w : Bool) (q : ℝ) : ℝ :=
  auxQCondDensity ν α D_x 0 w q

/-- Definitional expansion of `auxQTildeCondDensity`. -/
theorem auxQTildeCondDensity_def (ν α D_x : ℝ) (w : Bool) (q : ℝ) :
    auxQTildeCondDensity ν α D_x w q = auxQCondDensity ν α D_x 0 w q := by
  simp [auxQTildeCondDensity]

/-- Marginal steady-state density `P(Q̃)` in the zero measurement-noise limit `D_Q = 0`. -/
def auxQTildeMarginalDensity (ν α D_x q : ℝ) : ℝ :=
  auxQMarginalDensity ν α D_x 0 q

/-- Definitional expansion of `auxQTildeMarginalDensity`. -/
theorem auxQTildeMarginalDensity_def (ν α D_x q : ℝ) :
    auxQTildeMarginalDensity ν α D_x q = auxQMarginalDensity ν α D_x 0 q := by
  simp [auxQTildeMarginalDensity]

/-- Strict positivity of `auxQTildeMarginalDensity` for `0 < α`, `0 < D_x`, and `ν ≠ 0`. -/
theorem auxQTildeMarginalDensity_pos {ν α D_x : ℝ}
    (hα : 0 < α) (hD_x : 0 < D_x) (hν : ν ≠ 0) (q : ℝ) :
    0 < auxQTildeMarginalDensity ν α D_x q :=
  auxQMarginalDensity_pos hα hD_x le_rfl (Or.inl hν) q

/-- Normalization `∫ q, auxQTildeMarginalDensity ν α D_x q = 1` for `D_Q = 0`. -/
theorem integral_auxQTildeMarginalDensity {ν α D_x : ℝ}
    (hα : 0 < α) (hD_x : 0 < D_x) (hν : ν ≠ 0) :
    ∫ q : ℝ, auxQTildeMarginalDensity ν α D_x q = 1 :=
  integral_auxQMarginalDensity hα hD_x le_rfl (Or.inl hν)

/-- Specialization of `⟨w Q⟩` to `D_Q = 0` (`⟨w Q̃⟩ = Pe / 4`, Appendix A). -/
theorem auxQTilde_corr_eq {ν α D_x : ℝ} (hα : 0 < α) (hD_x : 0 < D_x) (hν : ν ≠ 0) :
    ∑ w : Bool, trapSpin w * ∫ q : ℝ, q * auxQTildeCondDensity ν α D_x w q =
      (ν ^ 2 / (α * D_x)) / 4 :=
  auxQ_corr_eq hα hD_x le_rfl (Or.inl hν)

/-- Specialization of `⟨Q^2⟩` to `D_Q = 0` (`⟨Q̃^2⟩ = (Pe / 2)(1 + Pe / 4)`, Appendix A). -/
theorem auxQTilde_second_moment_eq {ν α D_x : ℝ}
    (hα : 0 < α) (hD_x : 0 < D_x) (hν : ν ≠ 0) :
    ∫ q : ℝ, q ^ 2 * auxQTildeMarginalDensity ν α D_x q =
      (ν ^ 2 / (α * D_x) / 2) * (1 + (ν ^ 2 / (α * D_x)) / 4) := by
  simp_rw [auxQTildeMarginalDensity_def]
  have h := auxQ_second_moment_eq hα hD_x le_rfl (Or.inl hν)
  simpa only [zero_div, zero_add] using h

private lemma integral_gaussianPDFReal_mul_gaussianPDFReal (m₁ Q : ℝ) {v₁ v₂ : ℝ≥0}
    (hv₁ : v₁ ≠ 0) (hv₂ : v₂ ≠ 0) :
    ∫ x : ℝ,
      ProbabilityTheory.gaussianPDFReal x v₂ Q * ProbabilityTheory.gaussianPDFReal m₁ v₁ x =
      ProbabilityTheory.gaussianPDFReal m₁ (v₁ + v₂) Q := by
  have hv₁_pos : (0 : ℝ) < v₁ := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv₁)
  have hv₂_pos : (0 : ℝ) < v₂ := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv₂)
  let v_s : ℝ≥0 := (v₁ * v₂) / (v₁ + v₂)
  have hv_s_ne : v_s ≠ 0 :=
    div_ne_zero (mul_ne_zero hv₁ hv₂) (add_ne_zero.mpr (Or.inl hv₁))
  have hv_s_pos : (0 : ℝ) < v_s := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv_s_ne)
  let m_s : ℝ := ((v₁ : ℝ) * Q + (v₂ : ℝ) * m₁) / ((v₁ : ℝ) + (v₂ : ℝ))
  have hsum_ne : (v₁ : ℝ) + (v₂ : ℝ) ≠ 0 := by linarith
  have hpt : ∀ x : ℝ,
      ProbabilityTheory.gaussianPDFReal x v₂ Q * ProbabilityTheory.gaussianPDFReal m₁ v₁ x =
        ProbabilityTheory.gaussianPDFReal m₁ (v₁ + v₂) Q *
          ProbabilityTheory.gaussianPDFReal m_s v_s x := fun x ↦ by
    simp only [ProbabilityTheory.gaussianPDFReal, NNReal.coe_add]
    have hpref :
        (√(2 * Real.pi * (v₂ : ℝ)))⁻¹ * (√(2 * Real.pi * (v₁ : ℝ)))⁻¹ =
          (√(2 * Real.pi * ((v₁ : ℝ) + (v₂ : ℝ))))⁻¹ * (√(2 * Real.pi * (v_s : ℝ)))⁻¹ := by
      rw [← mul_inv, ← mul_inv, ← Real.sqrt_mul (by positivity),
        ← Real.sqrt_mul (by positivity)]
      congr 2
      have hvs_coe : (v_s : ℝ) = ((v₁ : ℝ) * (v₂ : ℝ)) / ((v₁ : ℝ) + (v₂ : ℝ)) := by
        simp [v_s]
      rw [hvs_coe]
      field_simp [hsum_ne]
    have hexp :
        Real.exp (-(Q - x) ^ 2 / (2 * (v₂ : ℝ))) * Real.exp (-(x - m₁) ^ 2 / (2 * (v₁ : ℝ))) =
          Real.exp (-(Q - m₁) ^ 2 / (2 * ((v₁ : ℝ) + (v₂ : ℝ)))) *
            Real.exp (-(x - m_s) ^ 2 / (2 * (v_s : ℝ))) := by
      rw [← Real.exp_add, ← Real.exp_add]
      congr 1
      have hvs_coe : (v_s : ℝ) = ((v₁ : ℝ) * (v₂ : ℝ)) / ((v₁ : ℝ) + (v₂ : ℝ)) := by
        simp [v_s]
      dsimp only [m_s]
      rw [hvs_coe]
      field_simp [hv₁_pos.ne', hv₂_pos.ne', hsum_ne]
      ring
    calc ((√(2 * Real.pi * (v₂ : ℝ)))⁻¹ * Real.exp (-(Q - x) ^ 2 / (2 * (v₂ : ℝ)))) *
          ((√(2 * Real.pi * (v₁ : ℝ)))⁻¹ * Real.exp (-(x - m₁) ^ 2 / (2 * (v₁ : ℝ))))
        = ((√(2 * Real.pi * (v₂ : ℝ)))⁻¹ * (√(2 * Real.pi * (v₁ : ℝ)))⁻¹) *
            (Real.exp (-(Q - x) ^ 2 / (2 * (v₂ : ℝ))) *
              Real.exp (-(x - m₁) ^ 2 / (2 * (v₁ : ℝ)))) := by ring
      _ = ((√(2 * Real.pi * ((v₁ : ℝ) + (v₂ : ℝ))))⁻¹ * (√(2 * Real.pi * (v_s : ℝ)))⁻¹) *
            (Real.exp (-(Q - m₁) ^ 2 / (2 * ((v₁ : ℝ) + (v₂ : ℝ)))) *
              Real.exp (-(x - m_s) ^ 2 / (2 * (v_s : ℝ)))) := by rw [hpref, hexp]
      _ = ((√(2 * Real.pi * ((v₁ : ℝ) + (v₂ : ℝ))))⁻¹ *
            Real.exp (-(Q - m₁) ^ 2 / (2 * ((v₁ : ℝ) + (v₂ : ℝ))))) *
            ((√(2 * Real.pi * (v_s : ℝ)))⁻¹ * Real.exp (-(x - m_s) ^ 2 / (2 * (v_s : ℝ)))) := by
          ring
  simp_rw [hpt]
  rw [integral_const_mul, ProbabilityTheory.integral_gaussianPDFReal_eq_one m_s hv_s_ne, mul_one]

/-- Integrability of the Ornstein–Uhlenbeck convolution kernel against `auxQTildeCondDensity`. -/
theorem integrable_gaussianPDFReal_mul_auxQTildeCondDensity {ν α D_x D_Q : ℝ}
    (hα : 0 < α) (hD_x : 0 < D_x) (hD_Q : 0 < D_Q) (hν : ν ≠ 0) (w : Bool) (Q : ℝ) :
    Integrable (fun qT : ℝ ↦
      ProbabilityTheory.gaussianPDFReal qT (Real.toNNReal (D_Q / (2 * α))) Q *
        auxQTildeCondDensity ν α D_x w qT) := by
  let v_Q := Real.toNNReal (D_Q / (2 * α))
  have hv_Q_pos : 0 < (v_Q : ℝ) := by
    rw [Real.coe_toNNReal _ (div_pos hD_Q (by linarith)).le]
    exact div_pos hD_Q (by linarith)
  let M : ℝ := (√(2 * Real.pi * (v_Q : ℝ)))⁻¹
  have hM : ∀ qT : ℝ, ProbabilityTheory.gaussianPDFReal qT v_Q Q ≤ M := fun qT ↦ by
    rw [ProbabilityTheory.gaussianPDFReal]
    exact mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.mpr
      (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)))
  have hcont : Continuous (fun qT : ℝ ↦ ProbabilityTheory.gaussianPDFReal qT v_Q Q) := by
    unfold ProbabilityTheory.gaussianPDFReal
    fun_prop
  have hint := (integrable_auxQCondDensity hα hD_x le_rfl (Or.inl hν) w).1
  refine (hint.const_mul M).mono' (hcont.aestronglyMeasurable.mul hint.1) ?_
  filter_upwards with qT
  have hnn : 0 ≤ ProbabilityTheory.gaussianPDFReal qT v_Q Q *
      auxQTildeCondDensity ν α D_x w qT :=
    mul_nonneg (ProbabilityTheory.gaussianPDFReal_nonneg _ _ _)
      (auxQCondDensity_nonneg hα w qT)
  rw [Real.norm_of_nonneg hnn]
  exact mul_le_mul_of_nonneg_right (hM qT) (auxQCondDensity_nonneg hα w qT)

/-- Integrability of the Ornstein–Uhlenbeck convolution kernel against `auxQTildeMarginalDensity`.
-/
theorem integrable_gaussianPDFReal_mul_auxQTildeMarginalDensity {ν α D_x D_Q : ℝ}
    (hα : 0 < α) (hD_x : 0 < D_x) (hD_Q : 0 < D_Q) (hν : ν ≠ 0) (Q : ℝ) :
    Integrable (fun qT : ℝ ↦
      ProbabilityTheory.gaussianPDFReal qT (Real.toNNReal (D_Q / (2 * α))) Q *
        auxQTildeMarginalDensity ν α D_x qT) := by
  have hT := integrable_gaussianPDFReal_mul_auxQTildeCondDensity hα hD_x hD_Q hν true Q
  have hF := integrable_gaussianPDFReal_mul_auxQTildeCondDensity hα hD_x hD_Q hν false Q
  refine (hT.add hF).congr (ae_of_all _ fun qT ↦ ?_)
  dsimp only [Pi.add_apply]
  unfold auxQTildeMarginalDensity auxQMarginalDensity auxQTildeCondDensity
  ring

/-- Conditional Gaussian convolution identity `∫ dQ̃ N(Q; Q̃, D_Q/(2α)) P(Q̃ | w) = P(Q | w)`. -/
theorem auxQCondDensity_eq_conv_gaussian {ν α D_x D_Q : ℝ}
    (hα : 0 < α) (hD_x : 0 < D_x) (hD_Q : 0 < D_Q) (hν : ν ≠ 0) (w : Bool) (Q : ℝ) :
    ∫ qT : ℝ,
      ProbabilityTheory.gaussianPDFReal qT (Real.toNNReal (D_Q / (2 * α))) Q *
        auxQTildeCondDensity ν α D_x w qT =
      auxQCondDensity ν α D_x D_Q w Q := by
  let v₀ := Real.toNNReal (auxQVariance ν α D_x 0)
  let v_Q := Real.toNNReal (D_Q / (2 * α))
  let v := Real.toNNReal (auxQVariance ν α D_x D_Q)
  have hv₀_pos : 0 < auxQVariance ν α D_x 0 := auxQVariance_pos hα hD_x le_rfl (Or.inl hν)
  have hv_Q_pos : 0 < D_Q / (2 * α) := div_pos hD_Q (by linarith)
  have hv₀ : v₀ ≠ 0 := by rw [ne_eq, Real.toNNReal_eq_zero]; linarith [hv₀_pos]
  have hv_Q : v_Q ≠ 0 := by rw [ne_eq, Real.toNNReal_eq_zero]; linarith [hv_Q_pos]
  have hv_add : v₀ + v_Q = v := by
    apply NNReal.coe_injective
    dsimp only [v₀, v_Q, v]
    rw [NNReal.coe_add, Real.coe_toNNReal _ hv₀_pos.le, Real.coe_toNNReal _ hv_Q_pos.le,
      Real.coe_toNNReal _ (auxQVariance_pos hα hD_x hD_Q.le (Or.inr hD_Q)).le,
      auxQVariance_apply, auxQVariance_apply]
    ring
  let c₀ := auxQMeanScale ν α D_x
  let ψ := tucciBetaWeight (1 / 2) w
  let φ : ℝ → ℝ := fun qT ↦ ProbabilityTheory.gaussianPDFReal qT v_Q Q
  have hφ_meas : Measurable φ := by
    unfold φ ProbabilityTheory.gaussianPDFReal
    fun_prop
  have hM_bound : ∀ qT : ℝ, φ qT ≤ (√(2 * Real.pi * (v_Q : ℝ)))⁻¹ := fun qT ↦ by
    dsimp only [φ]
    rw [ProbabilityTheory.gaussianPDFReal]
    exact mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.mpr
      (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)))
  have hφ_int : ∀ z ∈ Ioo (-1 : ℝ) 1,
      Integrable (fun qT : ℝ ↦ φ qT * ProbabilityTheory.gaussianPDFReal (c₀ * z) v₀ qT) := by
    intro z _
    have hint0 := ProbabilityTheory.integrable_gaussianPDFReal (c₀ * z) v₀
    refine (hint0.const_mul (√(2 * Real.pi * (v_Q : ℝ)))⁻¹).mono' ?_ ?_
    · exact hφ_meas.aestronglyMeasurable.mul hint0.1
    · filter_upwards with qT
      rw [Real.norm_of_nonneg (mul_nonneg (ProbabilityTheory.gaussianPDFReal_nonneg _ _ _)
        (ProbabilityTheory.gaussianPDFReal_nonneg _ _ _))]
      exact mul_le_mul_of_nonneg_right (hM_bound qT)
        (ProbabilityTheory.gaussianPDFReal_nonneg _ _ _)
  have hφ_norm : ∃ M : ℝ, ∀ z ∈ Ioo (-1 : ℝ) 1,
      (∫ qT : ℝ, |φ qT| * ProbabilityTheory.gaussianPDFReal (c₀ * z) v₀ qT) ≤ M := by
    refine ⟨(√(2 * Real.pi * (v_Q : ℝ)))⁻¹, fun z hz ↦ ?_⟩
    have hnorm_eq : (fun qT : ℝ ↦ |φ qT| * ProbabilityTheory.gaussianPDFReal (c₀ * z) v₀ qT) =
        fun qT : ℝ ↦ φ qT * ProbabilityTheory.gaussianPDFReal (c₀ * z) v₀ qT := by
      ext qT
      rw [abs_of_nonneg (ProbabilityTheory.gaussianPDFReal_nonneg _ _ _)]
    rw [hnorm_eq, integral_gaussianPDFReal_mul_gaussianPDFReal (c₀ * z) Q hv₀ hv_Q]
    rw [ProbabilityTheory.gaussianPDFReal]
    have hle1 : Real.exp (-(Q - c₀ * z) ^ 2 / (2 * ((v₀ + v_Q : ℝ≥0) : ℝ))) ≤ 1 :=
      Real.exp_le_one_iff.mpr
        (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity))
    have hsq : √(2 * Real.pi * (v_Q : ℝ)) ≤ √(2 * Real.pi * ((v₀ + v_Q : ℝ≥0) : ℝ)) := by
      refine Real.sqrt_le_sqrt ?_
      push_cast
      nlinarith [Real.pi_pos, show (0 : ℝ) ≤ (v₀ : ℝ) from v₀.coe_nonneg]
    exact (mul_le_of_le_one_right (by positivity) hle1).trans
      (inv_anti₀ (by positivity) hsq)
  have hlhs_rew :
      (fun qT : ℝ ↦ φ qT * auxQTildeCondDensity ν α D_x w qT) =
        fun qT : ℝ ↦ (tucciNormConst α (2 * α) / 2) *
          (φ qT *
            ∫ z in Ioo (-1 : ℝ) 1, ProbabilityTheory.gaussianPDFReal (c₀ * z) v₀ qT * ψ z) := by
    ext qT
    have h0 := congrFun (integral_auxQCondDensity_mul_pow_eq ν hα.ne' D_x 0 w 0) qT
    simp only [pow_zero, one_mul, auxQTildeCondDensity_def] at h0 ⊢
    rw [h0]
    ring
  rw [show (fun qT : ℝ ↦
      ProbabilityTheory.gaussianPDFReal qT v_Q Q * auxQTildeCondDensity ν α D_x w qT) =
      fun qT : ℝ ↦ φ qT * auxQTildeCondDensity ν α D_x w qT from rfl,
    hlhs_rew, integral_const_mul,
    fubini_gaussian_beta_moment c₀ φ hφ_meas ψ (measurable_tucciBetaWeight (1 / 2) w)
      (integrableOn_tucciBetaWeight (by norm_num) w) hφ_int hφ_norm]
  have hconv :
      (∫ z in Ioo (-1 : ℝ) 1,
        (∫ qT : ℝ, φ qT * ProbabilityTheory.gaussianPDFReal (c₀ * z) v₀ qT) * ψ z) =
        ∫ z in Ioo (-1 : ℝ) 1, ProbabilityTheory.gaussianPDFReal (c₀ * z) v Q * ψ z := by
    refine setIntegral_congr_fun measurableSet_Ioo fun z _ ↦ ?_
    rw [show ∫ qT : ℝ, φ qT * ProbabilityTheory.gaussianPDFReal (c₀ * z) v₀ qT =
        ProbabilityTheory.gaussianPDFReal (c₀ * z) (v₀ + v_Q) Q from
      integral_gaussianPDFReal_mul_gaussianPDFReal (c₀ * z) Q hv₀ hv_Q, hv_add]
  rw [hconv]
  have h1 := congrFun (integral_auxQCondDensity_mul_pow_eq ν hα.ne' D_x D_Q w 0) Q
  simpa only [pow_zero, one_mul] using h1.symm

/-- Gaussian convolution representation of `P(Q)` from `P(Q̃)` (Eqs. (31)–(32)):
`∫ dQ̃ N(Q; Q̃, D_Q/(2α)) P(Q̃) = P(Q)`. -/
theorem auxQMarginalDensity_eq_conv_gaussian {ν α D_x D_Q : ℝ}
    (hα : 0 < α) (hD_x : 0 < D_x) (hD_Q : 0 < D_Q) (hν : ν ≠ 0) (Q : ℝ) :
    ∫ qT : ℝ,
      ProbabilityTheory.gaussianPDFReal qT (Real.toNNReal (D_Q / (2 * α))) Q *
        auxQTildeMarginalDensity ν α D_x qT =
      auxQMarginalDensity ν α D_x D_Q Q := by
  have hT := integrable_gaussianPDFReal_mul_auxQTildeCondDensity hα hD_x hD_Q hν true Q
  have hF := integrable_gaussianPDFReal_mul_auxQTildeCondDensity hα hD_x hD_Q hν false Q
  have hrew :
      (fun qT : ℝ ↦
        ProbabilityTheory.gaussianPDFReal qT (Real.toNNReal (D_Q / (2 * α))) Q *
          auxQTildeMarginalDensity ν α D_x qT) =
        fun qT : ℝ ↦
          ProbabilityTheory.gaussianPDFReal qT (Real.toNNReal (D_Q / (2 * α))) Q *
            auxQTildeCondDensity ν α D_x true qT +
          ProbabilityTheory.gaussianPDFReal qT (Real.toNNReal (D_Q / (2 * α))) Q *
            auxQTildeCondDensity ν α D_x false qT := by
    ext qT
    unfold auxQTildeMarginalDensity auxQMarginalDensity auxQTildeCondDensity
    ring
  rw [hrew, integral_add hT hF,
    auxQCondDensity_eq_conv_gaussian hα hD_x hD_Q hν true Q,
    auxQCondDensity_eq_conv_gaussian hα hD_x hD_Q hν false Q,
    auxQMarginalDensity_def]

end Papers.arxiv_2401_08496

end
