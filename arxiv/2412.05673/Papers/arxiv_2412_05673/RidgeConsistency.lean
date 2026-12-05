module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Saptarshi Chakraborty, Kshitij Khare,
   George Michailidis, "A generalized Bayesian approach for high-dimensional robust regression
   with serially correlated errors and predictors", arXiv:2412.05673 (v1),
   https://arxiv.org/abs/2412.05673. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_05673.CurvatureConcentration
public import Papers.arxiv_2412_05673.ObjectiveConvexity

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Ridge Posterior Mode and Full Posterior Distribution Consistency

Consistency theorems for the scaled pseudo-Huber ridge estimator and generalized Bayesian
posterior (`arXiv:2412.05673v1`, Section 3.1, Supplement S.3 lines 1109–1844; `paper_arxiv.tex`
lines 457–483): `ridge_posterior_mode_consistency` (`\label{thm:postmean}`, plus
`prefixProcess` and `AssumptionA5` variants) and `ridge_posterior_consistency`. See
`README.md#formalization-notes` for
`ErrorUniformNonDegenerate` and the normalization sign in `\eqref{phood}` (lines 1766, 1813–1829).
-/

public section

noncomputable section

namespace Papers.arxiv_2412_05673

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped Asymptotics ENNReal Matrix Matrix.Norms.L2Operator MatrixOrder NNReal
  RealInnerProductSpace Topology

/-! ### 1. Asymptotic rates, $L^1$-norm integrals, and shared score/curvature bounds -/

private lemma mul_sqrt_div_eq_sqrt_mul {n p : ℕ} (hn : 1 ≤ n) :
    (n : ℝ) * sqrt ((p : ℝ) / (n : ℝ)) = sqrt ((n : ℝ) * (p : ℝ)) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  rw [sqrt_mul hn0.le, sqrt_div (Nat.cast_nonneg p)]
  field_simp [(sqrt_pos.mpr hn0).ne']; rw [sq_sqrt hn0.le, mul_comm]

private lemma norm_inv_norm_smul {p : ℕ} {u : EuclideanSpace ℝ (Fin p)} (hu : 0 < ‖u‖) :
    ‖‖u‖⁻¹ • u‖ = 1 ∧ ∀ x : EuclideanSpace ℝ (Fin p), ⟪x, u⟫ = ‖u‖ * ⟪x, ‖u‖⁻¹ • u⟫ :=
  ⟨by rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hu.le), inv_mul_cancel₀ hu.ne'],
    fun x ↦ by rw [inner_smul_right]; field_simp [hu.ne']⟩

private lemma inv_sq_and_sqrt_le_of_sqrt_two_le {α : ℝ} (hα : sqrt 2 ≤ α) :
    2 * α⁻¹ ^ 2 ≤ 1 ∧ sqrt (1 + α⁻¹ ^ 2) ≤ 2 := by
  have hα_pos : 0 < α := lt_of_lt_of_le (sqrt_pos.mpr zero_lt_two) hα
  have h2α : 2 * α⁻¹ ^ 2 ≤ 1 := by
    rw [inv_pow, ← div_eq_mul_inv, div_le_one (sq_pos_of_pos hα_pos), ← sq_sqrt zero_le_two]
    exact pow_le_pow_left₀ (by positivity) hα 2
  exact ⟨h2α, (sqrt_le_sqrt (by linarith : 1 + α⁻¹ ^ 2 ≤ 4)).trans_eq
    (by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, sqrt_sq zero_le_two])⟩

private lemma assumptionA1_rates {p : ℕ → ℕ} {α : ℕ → ℝ} (hA1 : AssumptionA1 p α) :
    (∀ᶠ n : ℕ in atTop, p n ≤ n) ∧
      Tendsto (fun n : ℕ ↦ sqrt ((p n : ℝ) / (n : ℝ))) atTop (𝓝 0) ∧
      (fun n : ℕ ↦ (p n : ℝ)) =o[atTop] (fun n : ℕ ↦ (n : ℝ)) ∧
      (fun n : ℕ ↦ (p n : ℝ) * log (n : ℝ)) =o[atTop] (fun n : ℕ ↦ (n : ℝ)) := by
  rcases (assumptionA1_def p α).mp hA1 with ⟨hp_o, hp, hα, hα_sq⟩
  have hsqrt := squeeze_zero' (Eventually.of_forall fun _ ↦ sqrt_nonneg _)
    ((hα.eventually_ge_atTop 1).mono fun n hα1 ↦ le_mul_of_one_le_left (sqrt_nonneg _) hα1) hα_sq
  have hp_o_n : (fun n : ℕ ↦ (p n : ℝ)) =o[atTop] (fun n : ℕ ↦ (n : ℝ)) := by
    rw [Asymptotics.isLittleO_iff]; intro c hc
    filter_upwards [hp.eventually_ge_atTop 3, hp_o.bound hc] with n hp3 hbd
    have hlog1 : 1 ≤ log (p n : ℝ) := (le_log_iff_exp_le (Nat.cast_pos.mpr
      (by omega))).mpr (exp_one_lt_three.le.trans (by exact_mod_cast hp3))
    rw [Real.norm_of_nonneg (mul_nonneg (Nat.cast_nonneg _) (by linarith)),
      Real.norm_of_nonneg (Nat.cast_nonneg _)] at hbd
    simpa only [Real.norm_of_nonneg (Nat.cast_nonneg _)] using
      (le_mul_of_one_le_right (Nat.cast_nonneg _) hlog1).trans hbd
  have hp_le_n : ∀ᶠ n : ℕ in atTop, p n ≤ n := (hp_o_n.bound one_pos).mono fun n hbd ↦
    Nat.cast_le (α := ℝ).mp (by simpa [Real.norm_of_nonneg (Nat.cast_nonneg _)] using hbd)
  have hp_log_n : (fun n : ℕ ↦ (p n : ℝ) * log (n : ℝ)) =o[atTop] (fun n : ℕ ↦ (n : ℝ)) := by
    rw [Asymptotics.isLittleO_iff]; intro c hc
    filter_upwards [eventually_ge_atTop 3, hp_o.bound (half_pos hc),
      (by simpa [mul_zero] using tendsto_const_nhds.mul ((tendsto_rpow_neg_atTop
        (by norm_num : (0 : ℝ) < 1 / 4)).comp tendsto_natCast_atTop_atTop) :
        Tendsto (fun n : ℕ ↦ 4 * (n : ℝ) ^ (-(1 / 4 : ℝ))) atTop (𝓝 0)).eventually
        (gt_mem_nhds hc)] with n hn3 hbd1 hbd2
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have hn3' : (3 : ℝ) ≤ n := by exact_mod_cast hn3
    rw [Real.norm_of_nonneg (mul_nonneg (Nat.cast_nonneg _) (log_nonneg (by linarith))),
      Real.norm_of_nonneg hn_pos.le]
    rcases le_or_gt (p n : ℝ) (sqrt n) with hle | hgt
    · have hlog : log (n : ℝ) ≤ 4 * (n : ℝ) ^ (1 / 4 : ℝ) := by
        linarith [log_le_rpow_div hn_pos.le (by norm_num : (0 : ℝ) < 1 / 4)]
      have heq : (n : ℝ) ^ (1 / 2 : ℝ) * (4 * (n : ℝ) ^ (1 / 4 : ℝ)) =
          4 * (n : ℝ) ^ (-(1 / 4 : ℝ)) * (n : ℝ) := by
        rw [mul_left_comm, ← rpow_add hn_pos, mul_assoc 4, ← rpow_add_one hn_pos.ne']
        congr 2; norm_num
      nlinarith [(mul_le_mul (hle.trans_eq (sqrt_eq_rpow _)) hlog (log_nonneg (by linarith))
        (by positivity)).trans_eq heq]
    · have h1 := log_le_log (sqrt_pos.mpr hn_pos) hgt.le; rw [log_sqrt hn_pos.le] at h1
      rw [Real.norm_of_nonneg (mul_nonneg (Nat.cast_nonneg _) (log_pos
        (((lt_sqrt zero_le_one).mpr (by linarith)).trans hgt)).le),
        Real.norm_of_nonneg hn_pos.le] at hbd1
      nlinarith [mul_le_mul_of_nonneg_left (by linarith : log (n : ℝ) ≤ 2 * log (p n : ℝ))
        (Nat.cast_nonneg (p n))]
  exact ⟨hp_le_n, hsqrt, hp_o_n, hp_log_n⟩

private lemma badScore_tendsto_zero {Ω : Type*} [MeasurableSpace Ω] {P₀ : Measure Ω}
    [IsProbabilityMeasure P₀] {p : ℕ → ℕ} {α : ℕ → ℝ}
    {X : ∀ n : ℕ, Fin n → Ω → EuclideanSpace ℝ (Fin (p n))} {ε : ∀ n : ℕ, Fin n → Ω → ℝ}
    {Γ : ∀ n : ℕ, ℤ → Matrix (Fin (p n)) (Fin (p n)) ℝ} {κ₁ κ₂ : ℝ}
    (hA1 : AssumptionA1 p α) (hA2 : AssumptionA2 P₀ X ε Γ κ₁ κ₂) :
    Tendsto (fun n : ℕ ↦ P₀.real {ω | ∃ u : EuclideanSpace ℝ (Fin (p n)), ‖u‖ = 1 ∧
        10 * sqrt (max κ₂ 1) * sqrt ((p n : ℝ) / (n : ℝ)) <
          |(1 / ((n : ℝ) * α n * sqrt (1 + (α n)⁻¹ ^ 2))) *
            ∑ i : Fin n, sphLossDeriv (α n) (ε n i ω) * ⟪X n i ω, u⟫|}) atTop (𝓝 0) := by
  rcases (assumptionA1_def p α).mp hA1 with ⟨_, hp, hα, _⟩
  set K₂ : ℝ := max κ₂ 1; have hK₂ : 0 < K₂ := lt_of_lt_of_le one_pos (le_max_right κ₂ 1)
  have h21 : (21 : ℝ) ≤ exp 5 := (by norm_num : (21 : ℝ) ≤ (2 : ℝ) ^ 5).trans
    ((pow_le_pow_left₀ zero_le_two (by linarith [add_one_le_exp (1 : ℝ)] : (2 : ℝ) ≤ exp 1)
      5).trans_eq (by rw [← exp_nat_mul]; norm_num))
  have hlim : Tendsto (fun n : ℕ ↦ 2 * exp (-(61 / 4 : ℝ) * (p n : ℝ))) atTop (𝓝 0) := by
    simpa [mul_zero] using (tendsto_const_nhds (x := (2 : ℝ))).mul
      (tendsto_exp_neg_atTop_nhds_zero.comp (Tendsto.congr (fun n ↦ by simp)
        ((tendsto_natCast_atTop_atTop.comp hp).const_mul_atTop (by norm_num : (0 : ℝ) < 61 / 4))))
  refine squeeze_zero_norm' ?_ hlim
  filter_upwards [eventually_ge_atTop 1, hp.eventually_ge_atTop 1, hα.eventually_gt_atTop 0] with
    n hn hp1 hαn
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  rw [Real.norm_of_nonneg measureReal_nonneg]
  refine (measureReal_score_gt_le hA2 hn hαn (by positivity)).trans ?_
  rw [show -(81 * (n : ℝ) * (10 * sqrt K₂ * sqrt ((p n : ℝ) / (n : ℝ))) ^ 2) / (400 * K₂) =
      -(81 / 4 : ℝ) * (p n : ℝ) by
    rw [mul_pow, mul_pow, sq_sqrt hK₂.le, sq_sqrt (by positivity)]
    field_simp [hn_pos.ne', hK₂.ne']; ring]
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ((pow_le_pow_left₀ (by positivity)
    h21 (p n)).trans_eq (by rw [← exp_nat_mul] : (exp 5) ^ p n = exp ((p n : ℝ) * 5)))
    zero_le_two) (exp_nonneg _)).trans_eq (by rw [mul_assoc, ← exp_add]; congr 2; ring)

private lemma setIntegral_exp_neg_mul_norm_le {p : ℕ} (hp : 1 ≤ p) {r : ℝ} (hr : 0 < r)
    (S : Set (EuclideanSpace ℝ (Fin p))) :
    Integrable (fun v : EuclideanSpace ℝ (Fin p) ↦ exp (-r * ‖v‖)) volume ∧
      ∫ v in S, exp (-r * ‖v‖) ≤ (2 * sqrt (p : ℝ) / r) ^ p := by
  have hsp : 0 < sqrt (p : ℝ) := sqrt_pos.mpr (by exact_mod_cast hp)
  set r' : ℝ := r / sqrt (p : ℝ); have hr' : 0 < r' := div_pos hr hsp
  have hint1 : Integrable (fun t : ℝ ↦ exp (-r' * |t|)) volume := integrableOn_univ.mp
    ((((integrableOn_exp_mul_Iic hr' 0).congr_fun (fun t ht ↦ by rw [abs_of_nonpos ht,
      neg_mul_neg]) measurableSet_Iic).union ((integrableOn_exp_mul_Ioi (by linarith : -r' < 0)
        0).congr_fun (fun t ht ↦ by rw [abs_of_pos ht]) measurableSet_Ioi)).mono_set
      (by rw [Iic_union_Ioi]))
  have hint_eq : ∫ t : ℝ, exp (-r' * |t|) = 2 / r' := by
    rw [← integral_add_compl measurableSet_Iic hint1, compl_Iic,
      setIntegral_congr_fun measurableSet_Iic (fun t ht ↦ by rw [abs_of_nonpos ht, neg_mul_neg]),
      integral_exp_mul_Iic hr' 0, setIntegral_congr_fun measurableSet_Ioi (fun t ht ↦ by
        rw [abs_of_pos ht]), integral_exp_mul_Ioi (by linarith : -r' < 0) 0]; simp; ring
  let e := (MeasurableEquiv.toLp 2 (Fin p → ℝ)).symm
  have hmp := EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin p)
  have hprod (v : EuclideanSpace ℝ (Fin p)) :
      exp (-r' * ∑ j : Fin p, |v j|) = ∏ j : Fin p, exp (-r' * |e v j|) := by
    dsimp only [e]; rw [Finset.mul_sum, exp_sum]; rfl
  have hint_pi : Integrable (fun x : Fin p → ℝ ↦ ∏ j : Fin p, exp (-r' * |x j|)) volume := by
    rw [MeasureTheory.volume_pi]; exact Integrable.fintype_prod fun _ ↦ hint1
  have hint_g : Integrable (fun v : EuclideanSpace ℝ (Fin p) ↦
      exp (-r' * ∑ j : Fin p, |v j|)) volume :=
    ((hmp.integrable_comp_emb e.measurableEmbedding).mpr hint_pi).congr
      (Eventually.of_forall fun v ↦ (hprod v).symm)
  have hpw (v : EuclideanSpace ℝ (Fin p)) : exp (-r * ‖v‖) ≤ exp (-r' * ∑ j : Fin p, |v j|) := by
    have hl1 : ∑ j : Fin p, |v j| ≤ sqrt (p : ℝ) * ‖v‖ := by
      rw [← sqrt_sq (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _), ← sqrt_sq (norm_nonneg _),
        ← sqrt_mul (Nat.cast_nonneg p)]
      exact sqrt_le_sqrt (by simpa [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs] using
        sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin p))) (f := fun j ↦ |v j|))
    have hr1 : r' * (sqrt (p : ℝ) * ‖v‖) = r * ‖v‖ := by dsimp [r']; field_simp [hsp.ne']
    exact exp_le_exp.mpr (by linarith [(mul_le_mul_of_nonneg_left hl1 hr'.le).trans_eq hr1])
  have hint_f : Integrable (fun v : EuclideanSpace ℝ (Fin p) ↦ exp (-r * ‖v‖)) volume :=
    hint_g.mono' (Continuous.aestronglyMeasurable (by fun_prop))
      (Eventually.of_forall fun v ↦ by rw [Real.norm_of_nonneg (exp_nonneg _)]; exact hpw v)
  refine ⟨hint_f, ((setIntegral_mono_ae hint_f.integrableOn hint_g.restrict
    (Eventually.of_forall hpw)).trans (setIntegral_le_integral hint_g
    (Eventually.of_forall fun _ ↦ exp_nonneg _))).trans_eq ?_⟩
  rw [integral_congr_ae (Eventually.of_forall hprod), hmp.integral_comp e.measurableEmbedding
    (fun x ↦ ∏ j : Fin p, exp (-r' * |x j|)), integral_fintype_prod_volume_eq_pow
    (fun t : ℝ ↦ exp (-r' * |t|)) (ι := Fin p), Fintype.card_fin, hint_eq,
    show 2 / r' = 2 * sqrt (p : ℝ) / r by dsimp [r']; rw [div_div_eq_mul_div]]

private lemma ridgeObjective_curv_score_lower_bound {n p : ℕ} (hn : 1 ≤ n)
    {α τ_sq a_sc b_sc c_curv K₁ C_tau : ℝ} (hα : sqrt 2 ≤ α) (hτ : 0 ≤ τ_sq) (hK₁ : 0 ≤ K₁)
    (ha : 2 * α⁻¹ ^ 2 ≤ a_sc) (X : Fin n → EuclideanSpace ℝ (Fin p))
    (β₀ : EuclideanSpace ℝ (Fin p)) (ε : Fin n → ℝ) {u : EuclideanSpace ℝ (Fin p)}
    (hu : 0 < ‖u‖) (hb : 2 * α⁻¹ ^ 2 * ‖u‖ ^ 2 ≤ b_sc)
    (hCurv : ∀ v : EuclideanSpace ℝ (Fin p), ‖v‖ = 1 →
      c_curv ≤ (n : ℝ)⁻¹ * ∑ i : Fin n,
        (1 + a_sc * (ε i) ^ 2 + b_sc * ⟪X i, v⟫ ^ 2) ^ (-(3 / 2 : ℝ)) * ⟪X i, v⟫ ^ 2)
    (hScore : ∀ v : EuclideanSpace ℝ (Fin p), ‖v‖ = 1 →
      |(1 / ((n : ℝ) * α * sqrt (1 + α⁻¹ ^ 2))) *
        ∑ i : Fin n, sphLossDeriv α (ε i) * ⟪X i, v⟫| ≤ K₁ * sqrt ((p : ℝ) / (n : ℝ)))
    (hτ_bd : τ_sq * ‖β₀‖ ≤ C_tau * α * sqrt ((n : ℝ) * (p : ℝ))) :
    -(2 * K₁ + 2 * C_tau) * α * sqrt ((n : ℝ) * (p : ℝ)) * ‖u‖ +
        (c_curv / 2) * (n : ℝ) * ‖u‖ ^ 2 + τ_sq * ‖u‖ ^ 2 ≤
      (n : ℝ) * α * (ridgeObjective α τ_sq X (fun i ↦ ⟪X i, β₀⟫ + ε i) (β₀ + u) -
        ridgeObjective α τ_sq X (fun i ↦ ⟪X i, β₀⟫ + ε i) β₀) := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hα_pos : 0 < α := lt_of_lt_of_le (sqrt_pos.mpr zero_lt_two) hα
  have hlb_raw := mul_le_mul_of_nonneg_left (ridgeObjective_sub_lower_bound hn hα_pos hτ X
    (fun i ↦ ⟪X i, β₀⟫ + ε i) β₀ ε (fun _ ↦ rfl) u) (by positivity : 0 ≤ (n : ℝ) * α)
  have hlb : -(∑ i : Fin n, sphLossDeriv α (ε i) * ⟪X i, u⟫) - 2 * τ_sq * ‖u‖ * ‖β₀‖ +
      τ_sq * ‖u‖ ^ 2 + (sqrt (1 + α⁻¹ ^ 2) / 2) * ∑ i : Fin n,
        (1 + 2 * α⁻¹ ^ 2 * (ε i) ^ 2 + 2 * α⁻¹ ^ 2 * ⟪X i, u⟫ ^ 2) ^ (-(3 / 2 : ℝ)) *
          ⟪X i, u⟫ ^ 2 ≤
      (n : ℝ) * α * (ridgeObjective α τ_sq X (fun i ↦ ⟪X i, β₀⟫ + ε i) (β₀ + u) -
        ridgeObjective α τ_sq X (fun i ↦ ⟪X i, β₀⟫ + ε i) β₀) := by
    refine le_trans (le_of_eq ?_) hlb_raw; field_simp [hn_pos.ne', hα_pos.ne']
  obtain ⟨hv, hiu⟩ := norm_inv_norm_smul hu
  have hsc : ∑ i : Fin n, sphLossDeriv α (ε i) * ⟪X i, u⟫ ≤
      2 * K₁ * α * sqrt ((n : ℝ) * (p : ℝ)) * ‖u‖ := by
    have h0 := (le_abs_self _).trans (hScore (‖u‖⁻¹ • u) hv)
    rw [one_div, inv_mul_le_iff₀ (by positivity : 0 < (n : ℝ) * α * sqrt (1 + α⁻¹ ^ 2))] at h0
    have h1 := mul_le_mul_of_nonneg_left (h0.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (inv_sq_and_sqrt_le_of_sqrt_two_le hα).2
        (by positivity : 0 ≤ (n : ℝ) * α)) (by positivity : 0 ≤ K₁ * sqrt ((p : ℝ) / (n : ℝ)))))
      hu.le
    rw [show ∑ i : Fin n, sphLossDeriv α (ε i) * ⟪X i, u⟫ =
        ‖u‖ * ∑ i : Fin n, sphLossDeriv α (ε i) * ⟪X i, ‖u‖⁻¹ • u⟫ by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by rw [hiu (X i)]; ring]
    exact h1.trans_eq (by rw [← mul_sqrt_div_eq_sqrt_mul hn]; ring)
  have hcurv : (c_curv / 2) * (n : ℝ) * ‖u‖ ^ 2 ≤ (sqrt (1 + α⁻¹ ^ 2) / 2) * ∑ i : Fin n,
      (1 + 2 * α⁻¹ ^ 2 * (ε i) ^ 2 + 2 * α⁻¹ ^ 2 * ⟪X i, u⟫ ^ 2) ^ (-(3 / 2 : ℝ)) *
        ⟪X i, u⟫ ^ 2 := by
    have hsum_le : ∑ i : Fin n, (1 + a_sc * (ε i) ^ 2 + b_sc * ⟪X i, ‖u‖⁻¹ • u⟫ ^ 2) ^
          (-(3 / 2 : ℝ)) * ⟪X i, ‖u‖⁻¹ • u⟫ ^ 2 ≤ ∑ i : Fin n, (1 + 2 * α⁻¹ ^ 2 * (ε i) ^ 2 +
            2 * α⁻¹ ^ 2 * ⟪X i, u⟫ ^ 2) ^ (-(3 / 2 : ℝ)) * ⟪X i, ‖u‖⁻¹ • u⟫ ^ 2 :=
      Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (rpow_le_rpow_of_nonpos
        (by positivity) (by rw [hiu (X i), mul_pow]; nlinarith [sq_nonneg (ε i),
          mul_le_mul_of_nonneg_right hb (sq_nonneg ⟪X i, ‖u‖⁻¹ • u⟫)])
        (by norm_num)) (sq_nonneg _)
    have hfac : ∑ i : Fin n, (1 + 2 * α⁻¹ ^ 2 * (ε i) ^ 2 + 2 * α⁻¹ ^ 2 * ⟪X i, u⟫ ^ 2) ^
          (-(3 / 2 : ℝ)) * ⟪X i, u⟫ ^ 2 = ‖u‖ ^ 2 * ∑ i : Fin n, (1 + 2 * α⁻¹ ^ 2 * (ε i) ^ 2 +
            2 * α⁻¹ ^ 2 * ⟪X i, u⟫ ^ 2) ^ (-(3 / 2 : ℝ)) * ⟪X i, ‖u‖⁻¹ • u⟫ ^ 2 := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by rw [hiu (X i), mul_pow]; ring
    have hr2 := mul_le_mul_of_nonneg_left (((le_inv_mul_iff₀ hn_pos).mp
      (hCurv (‖u‖⁻¹ • u) hv)).trans hsum_le) (sq_nonneg ‖u‖)
    rw [← hfac, mul_comm] at hr2
    linarith [mul_le_mul_of_nonneg_left (hr2.trans (le_mul_of_one_le_left (Finset.sum_nonneg
      fun _ _ ↦ mul_nonneg (rpow_nonneg (by positivity) _) (sq_nonneg _)) (one_le_sqrt.mpr
      (by linarith [sq_nonneg α⁻¹] : 1 ≤ 1 + α⁻¹ ^ 2)))) (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  linarith [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hτ_bd zero_le_two) hu.le]

/-! ### 2. Theorem 1: Ridge posterior mode consistency -/

/-- Theorem 1: Under Assumptions A1–A4 and uniform curvature
non-degeneracy, the SPH ridge posterior mode satisfies
$\|\hat{\beta}_{\mathrm{pm,ridge}} - \beta_{0,n}\| = O_{P_0}(\alpha_n \sqrt{p_n / n})$. -/
theorem ridge_posterior_mode_consistency {Ω : Type*} [MeasurableSpace Ω] {P₀ : Measure Ω}
    [IsProbabilityMeasure P₀] {p : ℕ → ℕ} {α τ_sq : ℕ → ℝ}
    {β₀ : ∀ n : ℕ, EuclideanSpace ℝ (Fin (p n))}
    {X : ∀ n : ℕ, Fin n → Ω → EuclideanSpace ℝ (Fin (p n))}
    {ε : ∀ n : ℕ, Fin n → Ω → ℝ}
    {Γ : ∀ n : ℕ, ℤ → Matrix (Fin (p n)) (Fin (p n)) ℝ} {κ₁ κ₂ K_ε : ℝ}
    (hA1 : AssumptionA1 p α) (hA2 : AssumptionA2 P₀ X ε Γ κ₁ κ₂)
    (hA3 : AssumptionA3 P₀ ε κ₁ K_ε) (hnd : ErrorUniformNonDegenerate P₀ ε κ₁)
    (hA4 : AssumptionA4 α τ_sq β₀) :
    ∃ M > 0, Tendsto (fun n : ℕ ↦ P₀.real {ω |
        M * α n * sqrt ((p n : ℝ) / (n : ℝ)) <
          ‖ridgePosteriorMode (α n) (τ_sq n) (fun i ↦ X n i ω)
              (fun i ↦ linearModelResponse (X n) (β₀ n) (ε n) i ω) - β₀ n‖})
      atTop (𝓝 0) := by
  rcases (assumptionA1_def p α).mp hA1 with ⟨_, hp, hα, _⟩
  rcases assumptionA1_rates hA1 with ⟨_, hsqrt_lim, _, _⟩
  rcases (assumptionA4_def α τ_sq β₀).mp hA4 with ⟨hτ_pos, C₄, hC₄, hA4_bd⟩
  rcases uniform_curvature_lower_bound hA1 hA2 hA3 hnd with ⟨c_curv, hc_curv, hcurv_lim⟩
  set K₁ : ℝ := 10 * sqrt (max κ₂ 1); set M : ℝ := (2 / c_curv) * (2 * K₁ + 2 * C₄ + 1)
  have hM : 0 < M := by positivity
  refine ⟨M, hM, squeeze_zero_norm' ?_
    (by simpa only [add_zero] using hcurv_lim.add (badScore_tendsto_zero hA1 hA2))⟩
  filter_upwards [eventually_ge_atTop 1, hp.eventually_ge_atTop 1,
    hα.eventually_ge_atTop (sqrt 2),
    hsqrt_lim.eventually (gt_mem_nhds (show 0 < (2 * M)⁻¹ by positivity))] with
    n hn hp1 hα2 hsqrt_small
  rw [Real.norm_of_nonneg measureReal_nonneg]
  have hα_pos : 0 < α n := lt_of_lt_of_le (sqrt_pos.mpr zero_lt_two) hα2
  have hτ_n : 0 < τ_sq n := hτ_pos n hn
  obtain ⟨h2α, _⟩ := inv_sq_and_sqrt_le_of_sqrt_two_le hα2
  set δ : ℝ := M * α n * sqrt ((p n : ℝ) / (n : ℝ)); have hδ_pos : 0 < δ := by positivity
  have h2αδ : 2 * (α n)⁻¹ ^ 2 * δ ^ 2 ≤ 1 := by
    rw [show 2 * (α n)⁻¹ ^ 2 * δ ^ 2 = 2 * (M * sqrt ((p n : ℝ) / (n : ℝ))) ^ 2 by
      dsimp [δ]; field_simp [hα_pos.ne']]
    nlinarith [(mul_le_mul_of_nonneg_left hsqrt_small.le hM.le).trans_eq
        (by field_simp [hM.ne'] : M * (2 * M)⁻¹ = 1 / 2),
      sq_nonneg (M * sqrt ((p n : ℝ) / (n : ℝ)))]
  have hsub : {ω | δ < ‖ridgePosteriorMode (α n) (τ_sq n) (fun i ↦ X n i ω)
        (fun i ↦ linearModelResponse (X n) (β₀ n) (ε n) i ω) - β₀ n‖} ⊆
      {ω | ∃ u : EuclideanSpace ℝ (Fin (p n)), ‖u‖ = 1 ∧ (n : ℝ)⁻¹ * ∑ i : Fin n,
        (1 + (ε n i ω) ^ 2 + ⟪X n i ω, u⟫ ^ 2) ^ (-(3 / 2 : ℝ)) * ⟪X n i ω, u⟫ ^ 2 < c_curv} ∪
      {ω | ∃ u : EuclideanSpace ℝ (Fin (p n)), ‖u‖ = 1 ∧ K₁ * sqrt ((p n : ℝ) / (n : ℝ)) <
        |(1 / ((n : ℝ) * α n * sqrt (1 + (α n)⁻¹ ^ 2))) *
          ∑ i : Fin n, sphLossDeriv (α n) (ε n i ω) * ⟪X n i ω, u⟫|} := by
    intro ω hω; by_contra hnot; rw [mem_union, not_or] at hnot; rcases hnot with ⟨hC, hS⟩
    simp only [mem_ofPred_eq, not_exists, not_and, not_lt] at hC hS
    rw [mem_ofPred_eq] at hω; simp only [linearModelResponse_def] at hω
    refine absurd (hω.trans_le ?_) (lt_irrefl _)
    refine norm_ridgePosteriorMode_sub_le_of_sphere hn hα_pos hτ_n (X n · ω) _ hδ_pos fun u hu ↦ ?_
    have hnorm_du : ‖δ • u‖ = δ := by rw [norm_smul, Real.norm_of_nonneg hδ_pos.le, hu, mul_one]
    have hlb := ridgeObjective_curv_score_lower_bound hn hα2 hτ_n.le (by positivity) h2α
      (X n · ω) (β₀ n) (ε n · ω) (hnorm_du.symm ▸ hδ_pos) (hnorm_du.symm ▸ h2αδ)
      (fun v hv ↦ by simpa only [one_mul] using hC v hv) hS (hA4_bd n hn)
    have hnd_eq : (c_curv / 2) * (n : ℝ) * δ ^ 2 =
        (2 * K₁ + 2 * C₄ + 1) * (α n * sqrt ((n : ℝ) * (p n : ℝ)) * δ) := by
      rw [show (c_curv / 2) * (n : ℝ) * δ ^ 2 = (c_curv / 2 * M) * α n *
          ((n : ℝ) * sqrt ((p n : ℝ) / (n : ℝ))) * δ by dsimp [δ]; ring,
        mul_sqrt_div_eq_sqrt_mul hn]
      dsimp [M]; field_simp [hc_curv.ne']
    rw [hnorm_du] at hlb
    have hsum_pos : 0 < -(2 * K₁ + 2 * C₄) * α n * sqrt ((n : ℝ) * (p n : ℝ)) * δ +
        (c_curv / 2) * (n : ℝ) * δ ^ 2 + τ_sq n * δ ^ 2 := by
      rw [hnd_eq]
      have hring : -(2 * K₁ + 2 * C₄) * α n * sqrt ((n : ℝ) * (p n : ℝ)) * δ +
          (2 * K₁ + 2 * C₄ + 1) * (α n * sqrt ((n : ℝ) * (p n : ℝ)) * δ) =
          α n * sqrt ((n : ℝ) * (p n : ℝ)) * δ := by ring
      have h0 : 0 < α n * sqrt ((n : ℝ) * (p n : ℝ)) * δ := by positivity
      have hτd : 0 ≤ τ_sq n * δ ^ 2 := by positivity
      linarith
    exact sub_pos.mp (pos_of_mul_pos_right (hsum_pos.trans_le hlb) (by positivity))
  exact (measureReal_mono_fin hsub).trans (measureReal_union_le _ _)

/-- Theorem 1 for prefix projections of a single stationary error
sequence (`errorUniformNonDegenerate_of_prefixProcess`). -/
theorem ridge_posterior_mode_consistency_prefixProcess {Ω : Type*} [MeasurableSpace Ω]
    {P₀ : Measure Ω} [IsProbabilityMeasure P₀] {p : ℕ → ℕ} {α τ_sq : ℕ → ℝ}
    {β₀ : ∀ n : ℕ, EuclideanSpace ℝ (Fin (p n))}
    {X : ∀ n : ℕ, Fin n → Ω → EuclideanSpace ℝ (Fin (p n))} {ε₀ : ℕ → Ω → ℝ}
    {Γ : ∀ n : ℕ, ℤ → Matrix (Fin (p n)) (Fin (p n)) ℝ} {κ₁ κ₂ K_ε : ℝ}
    (hA1 : AssumptionA1 p α) (hA2 : AssumptionA2 P₀ X (prefixProcess ε₀) Γ κ₁ κ₂)
    (hA3 : AssumptionA3 P₀ (prefixProcess ε₀) κ₁ K_ε) (hε₀ : Measurable (ε₀ 0))
    (hA4 : AssumptionA4 α τ_sq β₀) :
    ∃ M > 0, Tendsto (fun n : ℕ ↦ P₀.real {ω |
        M * α n * sqrt ((p n : ℝ) / (n : ℝ)) <
          ‖ridgePosteriorMode (α n) (τ_sq n) (fun i ↦ X n i ω)
              (fun i ↦ linearModelResponse (X n) (β₀ n) (prefixProcess ε₀ n) i ω) - β₀ n‖})
      atTop (𝓝 0) :=
  ridge_posterior_mode_consistency hA1 hA2 hA3
    (errorUniformNonDegenerate_of_prefixProcess ((assumptionA2_def P₀ X _ Γ κ₁ κ₂).mp hA2).1 hε₀)
    hA4

/-- Theorem 1 with `ErrorUniformNonDegenerate` discharged automatically
from `AssumptionA5` (`errorUniformNonDegenerate_of_assumptionA5`). -/
theorem ridge_posterior_mode_consistency_of_assumptionA5 {Ω : Type*} [MeasurableSpace Ω]
    {P₀ : Measure Ω} [IsProbabilityMeasure P₀] {p : ℕ → ℕ} {α τ_sq : ℕ → ℝ}
    {β₀ : ∀ n : ℕ, EuclideanSpace ℝ (Fin (p n))}
    {X : ∀ n : ℕ, Fin n → Ω → EuclideanSpace ℝ (Fin (p n))}
    {ε : ∀ n : ℕ, Fin n → Ω → ℝ}
    {Γ : ∀ n : ℕ, ℤ → Matrix (Fin (p n)) (Fin (p n)) ℝ} {κ₁ κ₂ K_ε κ₃ : ℝ}
    (hA1 : AssumptionA1 p α) (hA2 : AssumptionA2 P₀ X ε Γ κ₁ κ₂)
    (hA3 : AssumptionA3 P₀ ε κ₁ K_ε) (hA4 : AssumptionA4 α τ_sq β₀)
    (hA5 : AssumptionA5 P₀ α τ_sq β₀ ε Γ κ₃) :
    ∃ M > 0, Tendsto (fun n : ℕ ↦ P₀.real {ω |
        M * α n * sqrt ((p n : ℝ) / (n : ℝ)) <
          ‖ridgePosteriorMode (α n) (τ_sq n) (fun i ↦ X n i ω)
              (fun i ↦ linearModelResponse (X n) (β₀ n) (ε n) i ω) - β₀ n‖})
      atTop (𝓝 0) :=
  ridge_posterior_mode_consistency hA1 hA2 hA3
    (errorUniformNonDegenerate_of_assumptionA5 ((assumptionA2_def P₀ X ε Γ κ₁ κ₂).mp hA2).1 hA5)
    hA4

/-! ### 3. Measurability, Markov tail, and deterministic posterior bounds for Theorem 2 -/

private lemma integrable_ridgePosterior_real {Ω : Type*} [MeasurableSpace Ω] (P₀ : Measure Ω)
    [IsProbabilityMeasure P₀] {n p : ℕ} (hn : 1 ≤ n) {α τ_sq : ℝ} (hα : 0 < α) (hτ : 0 < τ_sq)
    {X : Fin n → Ω → EuclideanSpace ℝ (Fin p)} (β₀ : EuclideanSpace ℝ (Fin p))
    {ε : Fin n → Ω → ℝ} (hX : ∀ i : Fin n, Measurable (X i)) (hε : ∀ i : Fin n, Measurable (ε i))
    {S : Set (EuclideanSpace ℝ (Fin p))} (hS : MeasurableSet S) :
    Integrable (fun ω ↦ (ridgePosterior α τ_sq (fun i ↦ X i ω)
      (fun i ↦ linearModelResponse X β₀ ε i ω)).real S) P₀ := by
  let F : Ω × EuclideanSpace ℝ (Fin p) → ℝ := fun pωβ ↦ exp (-(n : ℝ) * α *
    ridgeObjective α τ_sq (fun i ↦ X i pωβ.1) (fun i ↦ linearModelResponse X β₀ ε i pωβ.1) pωβ.2)
  have hloss : ∀ i : Fin n, Measurable (fun pωβ : Ω × EuclideanSpace ℝ (Fin p) ↦
      sphLoss α (linearModelResponse X β₀ ε i pωβ.1 - ⟪X i pωβ.1, pωβ.2⟫)) := fun i ↦ by
    simp_rw [sphLoss_def, linearModelResponse_def]
    have hX_m : Measurable (fun pωβ : Ω × EuclideanSpace ℝ (Fin p) ↦ X i pωβ.1) :=
      (hX i).comp measurable_fst
    have hres : Measurable (fun pωβ : Ω × EuclideanSpace ℝ (Fin p) ↦
        ⟪X i pωβ.1, β₀⟫ + ε i pωβ.1 - ⟪X i pωβ.1, pωβ.2⟫) :=
      ((continuous_inner.measurable.comp (hX_m.prodMk measurable_const)).add
        ((hε i).comp measurable_fst)).sub
        (continuous_inner.measurable.comp (hX_m.prodMk measurable_snd))
    exact measurable_const.mul ((continuous_sqrt.measurable.comp
      (measurable_const.add ((hres.div_const α).pow_const 2))).sub measurable_const)
  have hF_meas : Measurable F := continuous_exp.measurable.comp (measurable_const.mul (by
    simp_rw [ridgeObjective_def, sphEmpiricalLoss_def]
    exact (measurable_const.mul (measurable_const.mul
      (Finset.measurable_sum _ fun i _ ↦ hloss i))).add
      (measurable_const.mul ((continuous_norm.pow 2).measurable.comp measurable_snd))))
  have heq : (fun ω ↦ (ridgePosterior α τ_sq (fun i ↦ X i ω)
      (fun i ↦ linearModelResponse X β₀ ε i ω)).real S) =
      fun ω ↦ (∫ β in S, F (ω, β)) / (∫ β, F (ω, β)) :=
    funext fun ω ↦ ridgePosterior_real_eq_integral_ratio hn hα hτ _ _ hS
  refine Integrable.of_bound (heq ▸
    (((hF_meas.stronglyMeasurable.integral_prod_right' (ν := volume.restrict S)).measurable).div
      (hF_meas.stronglyMeasurable.integral_prod_right' (ν := volume)).measurable
      ).aestronglyMeasurable) 1 (Eventually.of_forall fun ω ↦ by
    have := isProbabilityMeasure_ridgePosterior hn hα hτ (fun i ↦ X i ω)
      (fun i ↦ linearModelResponse X β₀ ε i ω)
    rw [Real.norm_of_nonneg measureReal_nonneg]
    exact (measureReal_mono_fin (Set.subset_univ S)).trans_eq probReal_univ)

private lemma integral_le_measureReal_add_of_compl {Ω : Type*} [MeasurableSpace Ω]
    {P₀ : Measure Ω} [IsProbabilityMeasure P₀] {f : Ω → ℝ} (hf_int : Integrable f P₀)
    (hf_le1 : ∀ ω, f ω ≤ 1) {B : Set Ω} {c : ℝ} (hc : 0 ≤ c) (hbd : ∀ ω, ω ∉ B → f ω ≤ c) :
    ∫ ω, f ω ∂P₀ ≤ P₀.real B + c := by
  let B' := toMeasurable P₀ B; have hB' : MeasurableSet B' := measurableSet_toMeasurable P₀ B
  have h1 : Integrable (B'.indicator (1 : Ω → ℝ)) P₀ := (integrable_const 1).indicator hB'
  refine (integral_mono hf_int (h1.add (integrable_const c)) fun ω ↦ ?_).trans_eq ?_
  · by_cases hω : ω ∈ B'
    · simp only [Pi.add_apply, Set.indicator_of_mem hω, Pi.one_apply]; linarith [hf_le1 ω, hc]
    · simp only [Pi.add_apply, Set.indicator_of_notMem hω, zero_add]
      exact hbd ω fun hB ↦ hω (subset_toMeasurable P₀ B hB)
  · change (∫ ω, B'.indicator (1 : Ω → ℝ) ω + c ∂P₀) = P₀.real B + c
    rw [integral_add h1 (integrable_const c), integral_indicator_one hB', integral_const,
      smul_eq_mul, probReal_univ, one_mul, measureReal_def, measure_toMeasurable, ← measureReal_def]

private lemma measureReal_mean_abs_eps_gt_le {Ω : Type*} [MeasurableSpace Ω] {P₀ : Measure Ω}
    [IsProbabilityMeasure P₀] {ε : ∀ n : ℕ, Fin n → Ω → ℝ} {κ₁ K_ε M_ε : ℝ}
    (hA3 : AssumptionA3 P₀ ε κ₁ K_ε)
    (hε_int : ∀ (n : ℕ) (hn : 1 ≤ n), Integrable (ε n ⟨0, hn⟩) P₀)
    (hM_bd : ∀ (n : ℕ) (hn : 1 ≤ n), ∫ ω, |ε n ⟨0, hn⟩ ω| ∂P₀ ≤ M_ε)
    {n : ℕ} (hn : 1 ≤ n) {r : ℝ} (hr : 0 < r) :
    P₀.real {ω | r < (n : ℝ)⁻¹ * ∑ i : Fin n, |ε n i ω|} ≤ M_ε / r := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hid_abs (i : Fin n) : IdentDistrib (fun ω ↦ |ε n i ω|) (fun ω ↦ |ε n ⟨0, hn⟩ ω|) P₀ P₀ :=
    ((((isFiniteStationary_def P₀ (ε n)).mp (((assumptionA3_def P₀ ε κ₁ K_ε).mp
      hA3).2.1 n hn)).2 1 i.1 (by omega)).comp (measurable_pi_apply 0)).comp
      continuous_abs.measurable
  have hint_i (i : Fin n) : Integrable (fun ω ↦ |ε n i ω|) P₀ :=
    (hid_abs i).integrable_iff.mpr (hε_int n hn).abs
  have hint_le : ∫ ω, (n : ℝ)⁻¹ * ∑ i : Fin n, |ε n i ω| ∂P₀ ≤ M_ε := by
    rw [integral_const_mul, integral_finsetSum _ fun i _ ↦ hint_i i]
    exact (mul_le_mul_of_nonneg_left ((Finset.sum_le_sum fun i _ ↦
      (hid_abs i).integral_eq.le.trans (hM_bd n hn)).trans_eq
        (by simp : ∑ _ : Fin n, M_ε = (n : ℝ) * M_ε))
      (inv_nonneg.mpr hn_pos.le)).trans_eq (by field_simp [hn_pos.ne'])
  have hmarkov := mul_meas_ge_le_integral_of_nonneg (Eventually.of_forall fun ω ↦
    mul_nonneg (inv_nonneg.mpr hn_pos.le) (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _))
    ((integrable_finsetSum Finset.univ fun i _ ↦ hint_i i).const_mul (n : ℝ)⁻¹) r
  exact (measureReal_mono_fin fun _ h ↦ (mem_ofPred_eq.mp h).le).trans
    ((le_div_iff₀' hr).mpr (hmarkov.trans hint_le))

private lemma sum_inner_sq_le_of_empCov_sub {n p : ℕ} (hn : 1 ≤ n) {κ₁ : ℝ}
    {X : Fin n → EuclideanSpace ℝ (Fin p)} {Γ₀ : Matrix (Fin p) (Fin p) ℝ}
    (hΓ : ∀ u : EuclideanSpace ℝ (Fin p), u ≠ 0 → ⟪u, Γ₀.toEuclideanLin u⟫ < κ₁⁻¹ * ‖u‖ ^ 2)
    (hcov : ‖empCov X - Γ₀‖ ≤ κ₁⁻¹) (v : EuclideanSpace ℝ (Fin p)) :
    ∑ i : Fin n, ⟪X i, v⟫ ^ 2 ≤ 2 * (n : ℝ) * κ₁⁻¹ * ‖v‖ ^ 2 := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hquad : ⟪v, (empCov X).toEuclideanLin v⟫ = (n : ℝ)⁻¹ * ∑ i : Fin n, ⟪X i, v⟫ ^ 2 := by
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
    rw [Matrix.ofLp_toLpLin (p := 2) (q := 2) (empCov X) v]
    simp only [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, empCov_apply]
    simp_rw [sq, Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
    symm; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring
  have hop_le : |⟪v, (empCov X - Γ₀).toEuclideanLin v⟫| ≤ κ₁⁻¹ * ‖v‖ ^ 2 := by
    have hop := (Matrix.toEuclideanCLM (𝕜 := ℝ) (empCov X - Γ₀)).le_opNorm v
    rw [Matrix.toEuclideanCLM_apply, Matrix.l2_opNorm_toEuclideanCLM] at hop
    exact ((abs_real_inner_le_norm v _).trans (mul_le_mul_of_nonneg_left hop
      (norm_nonneg v))).trans (by nlinarith [mul_le_mul_of_nonneg_right hcov (sq_nonneg ‖v‖)])
  have hcov_le : ⟪v, (empCov X).toEuclideanLin v⟫ ≤ 2 * κ₁⁻¹ * ‖v‖ ^ 2 := by
    have hΓ_le : ⟪v, Γ₀.toEuclideanLin v⟫ ≤ κ₁⁻¹ * ‖v‖ ^ 2 :=
      if hv : v = 0 then by simp [hv] else (hΓ v hv).le
    rw [show ⟪v, (empCov X).toEuclideanLin v⟫ =
        ⟪v, Γ₀.toEuclideanLin v⟫ + ⟪v, (empCov X - Γ₀).toEuclideanLin v⟫ by
      rw [map_sub, LinearMap.sub_apply, inner_sub_right]; ring]
    linarith [(le_abs_self _).trans hop_le]
  rw [hquad] at hcov_le; linarith [(inv_mul_le_iff₀ hn_pos).mp hcov_le]

private lemma integrable_exp_neg_ridgeObjective_sub {n p : ℕ} (hn : 1 ≤ n) {α τ_sq : ℝ}
    (hα : 0 < α) (hτ : 0 < τ_sq) (X : Fin n → EuclideanSpace ℝ (Fin p)) (Y : Fin n → ℝ)
    (β_ref : EuclideanSpace ℝ (Fin p)) :
    Integrable (fun β : EuclideanSpace ℝ (Fin p) ↦
      exp (-(n : ℝ) * α * (ridgeObjective α τ_sq X Y β - ridgeObjective α τ_sq X Y β_ref)))
      volume := by
  rw [show (fun β : EuclideanSpace ℝ (Fin p) ↦
      exp (-(n : ℝ) * α * (ridgeObjective α τ_sq X Y β - ridgeObjective α τ_sq X Y β_ref))) =
      fun β ↦ exp ((n : ℝ) * α * ridgeObjective α τ_sq X Y β_ref) *
        exp (-(n : ℝ) * α * ridgeObjective α τ_sq X Y β) by ext β; rw [← exp_add]; congr 1; ring]
  exact (integrable_exp_neg_ridgeObjective hn hα hτ X Y).const_mul _

private lemma ridgePosterior_real_shift_le {n p : ℕ} (hn : 1 ≤ n) {α τ_sq κ₁ : ℝ}
    (hα : 1 ≤ α) (hτ : 0 < τ_sq) (hκ₁ : 0 < κ₁)
    (X : Fin n → EuclideanSpace ℝ (Fin p)) (Y : Fin n → ℝ) (β₀ : EuclideanSpace ℝ (Fin p))
    (P : ℝ → Prop) (hS : MeasurableSet {β : EuclideanSpace ℝ (Fin p) | P ‖β - β₀‖})
    (hS₀ : MeasurableSet {u : EuclideanSpace ℝ (Fin p) | P ‖u‖})
    (hX_bd : ∀ v : EuclideanSpace ℝ (Fin p),
      ∑ i : Fin n, ⟪X i, v⟫ ^ 2 ≤ 2 * (n : ℝ) * κ₁⁻¹ * ‖v‖ ^ 2)
    {B : ℝ} (hnum : ∫ u in {u : EuclideanSpace ℝ (Fin p) | P ‖u‖}, exp (-(n : ℝ) * α *
        (ridgeObjective α τ_sq X Y (β₀ + u) - ridgeObjective α τ_sq X Y β₀)) ≤ B) :
    (ridgePosterior α τ_sq X Y).real {β : EuclideanSpace ℝ (Fin p) | P ‖β - β₀‖} ≤
      B / (Real.pi / (2 * (n : ℝ) * κ₁⁻¹ + τ_sq)) ^ ((p : ℝ) / 2) := by
  have hα_pos : 0 < α := lt_of_lt_of_le one_pos hα
  set β_hat := ridgePosteriorMode α τ_sq X Y
  have hsh : ∫ β in {β : EuclideanSpace ℝ (Fin p) | P ‖β - β₀‖}, exp (-(n : ℝ) * α *
      (ridgeObjective α τ_sq X Y β - ridgeObjective α τ_sq X Y β₀)) =
      ∫ u in {u : EuclideanSpace ℝ (Fin p) | P ‖u‖}, exp (-(n : ℝ) * α *
        (ridgeObjective α τ_sq X Y (β₀ + u) - ridgeObjective α τ_sq X Y β₀)) := by
    rw [← integral_indicator hS, ← integral_add_left_eq_self _ β₀, ← integral_indicator hS₀]
    refine integral_congr_ae (Eventually.of_forall fun u ↦ ?_); dsimp only
    by_cases hu : P ‖u‖
    · have h1 : β₀ + u ∈ {β : EuclideanSpace ℝ (Fin p) | P ‖β - β₀‖} := by simpa using hu
      have h2 : u ∈ {u : EuclideanSpace ℝ (Fin p) | P ‖u‖} := hu
      rw [Set.indicator_of_mem h1, Set.indicator_of_mem h2]
    · have h1 : β₀ + u ∉ {β : EuclideanSpace ℝ (Fin p) | P ‖β - β₀‖} := by simpa using hu
      have h2 : u ∉ {u : EuclideanSpace ℝ (Fin p) | P ‖u‖} := hu
      rw [Set.indicator_of_notMem h1, Set.indicator_of_notMem h2]
  set a_den : ℝ := 2 * (n : ℝ) * κ₁⁻¹ + τ_sq; have ha_den : 0 < a_den := by positivity
  have hden_ge : (Real.pi / a_den) ^ ((p : ℝ) / 2) ≤ ∫ β, exp (-(n : ℝ) * α *
      (ridgeObjective α τ_sq X Y β - ridgeObjective α τ_sq X Y β_hat)) := by
    have hsqrt_le : sqrt (1 + α⁻¹ ^ 2) / 2 ≤ 1 := by
      have h1 : α⁻¹ ^ 2 ≤ 1 := pow_le_one₀ (by positivity) ((inv_le_one₀ hα_pos).mpr hα)
      linarith [(sqrt_le_sqrt (by linarith : 1 + α⁻¹ ^ 2 ≤ 4)).trans_eq
        (by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, sqrt_sq zero_le_two])]
    have hpw (v : EuclideanSpace ℝ (Fin p)) : exp (-a_den * ‖v‖ ^ 2) ≤ exp (-(n : ℝ) * α *
        (ridgeObjective α τ_sq X Y (β_hat + v) - ridgeObjective α τ_sq X Y β_hat)) := by
      refine exp_le_exp.mpr ?_; dsimp [a_den]
      linarith [ridgeObjective_mode_quadratic_upper hn hα_pos hτ X Y v,
        (mul_le_of_le_one_left (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hsqrt_le).trans
          (hX_bd v)]
    rw [← integral_add_left_eq_self (fun β ↦ exp (-(n : ℝ) * α *
        (ridgeObjective α τ_sq X Y β - ridgeObjective α τ_sq X Y β_hat))) β_hat]
    simpa only [Fintype.card_fin] using (integral_exp_neg_mul_norm_sq (ι := Fin p)
      ha_den).symm.trans_le (integral_mono (integrable_exp_neg_mul_norm_sq (ι := Fin p) ha_den)
      ((integrable_exp_neg_ridgeObjective_sub hn hα_pos hτ X Y β_hat).comp_add_left β_hat) hpw)
  rw [ridgePosterior_real_eq_two_ref_integral_ratio hn hα_pos hτ X Y β₀ β_hat hS, hsh]
  have hnum_nn : 0 ≤ ∫ u in {u : EuclideanSpace ℝ (Fin p) | P ‖u‖}, exp (-(n : ℝ) * α *
      (ridgeObjective α τ_sq X Y (β₀ + u) - ridgeObjective α τ_sq X Y β₀)) :=
    setIntegral_nonneg hS₀ fun _ _ ↦ exp_nonneg _
  exact (mul_le_mul (exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos (by positivity)
    (sub_nonpos.mpr (isMinOn_ridgePosteriorMode hn hα_pos hτ X Y trivial))))
    (div_le_div₀ (hnum_nn.trans hnum) hnum (by positivity) hden_ge)
    (div_nonneg hnum_nn (integral_nonneg fun _ ↦ exp_nonneg _)) zero_le_one).trans_eq (one_mul _)

private lemma ridge_partA_bound {n p : ℕ} (hn : 1 ≤ n) (hp : 1 ≤ p) {α τ_sq κ₁ : ℝ}
    (hα : sqrt 2 ≤ α) (hτ : 0 < τ_sq) (hκ₁ : 0 < κ₁) {C₅ c_l1 K'' : ℝ} (hc_l1 : 0 < c_l1)
    (hK''_eq : K'' = 48 / c_l1) (X : Fin n → EuclideanSpace ℝ (Fin p))
    (β₀ : EuclideanSpace ℝ (Fin p)) (ε : Fin n → ℝ)
    (hX_bd : ∀ v : EuclideanSpace ℝ (Fin p),
      ∑ i : Fin n, ⟪X i, v⟫ ^ 2 ≤ 2 * (n : ℝ) * κ₁⁻¹ * ‖v‖ ^ 2)
    (hL1 : ∀ v : EuclideanSpace ℝ (Fin p), ‖v‖ = 1 → c_l1 ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, |⟪X i, v⟫|)
    (hEps : (n : ℝ)⁻¹ * ∑ i : Fin n, |ε i| ≤ α)
    (hτ_bd : τ_sq * ‖β₀‖ ≤ C₅ * α * sqrt ((n : ℝ) * (p : ℝ)))
    (hC5_small : 2 * C₅ * sqrt ((p : ℝ) / (n : ℝ)) ≤ c_l1 / 2) :
    (ridgePosterior α τ_sq X (fun i ↦ ⟪X i, β₀⟫ + ε i)).real {β | K'' * α < ‖β - β₀‖} ≤
      exp (-6 * (n : ℝ) * α ^ 2) * ((2 * (n : ℝ) * κ₁⁻¹ + τ_sq) / Real.pi) ^ ((p : ℝ) / 2) *
        (8 * sqrt (p : ℝ) / ((n : ℝ) * α * c_l1)) ^ p := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hα1 : 1 ≤ α := (one_le_sqrt.mpr (by norm_num)).trans hα
  have hα_pos : 0 < α := lt_of_lt_of_le one_pos hα1
  have hS : MeasurableSet {β : EuclideanSpace ℝ (Fin p) | K'' * α < ‖β - β₀‖} :=
    (isOpen_lt continuous_const (by fun_prop)).measurableSet
  have hS₀ : MeasurableSet {u : EuclideanSpace ℝ (Fin p) | K'' * α < ‖u‖} :=
    (isOpen_lt continuous_const continuous_norm).measurableSet
  let Y : Fin n → ℝ := fun i ↦ ⟪X i, β₀⟫ + ε i
  have hobj_ge (u : EuclideanSpace ℝ (Fin p)) (hu : K'' * α < ‖u‖) :
      6 * (n : ℝ) * α ^ 2 + ((n : ℝ) * α * c_l1 / 4) * ‖u‖ ≤
        (n : ℝ) * α * (ridgeObjective α τ_sq X Y (β₀ + u) - ridgeObjective α τ_sq X Y β₀) := by
    have hu_pos : 0 < ‖u‖ := lt_trans (mul_pos (by rw [hK''_eq]; positivity) hα_pos) hu
    obtain ⟨hv, hiu⟩ := norm_inv_norm_smul hu_pos
    have hL1_u : (n : ℝ) * c_l1 * ‖u‖ ≤ ∑ i : Fin n, |⟪X i, u⟫| := by
      rw [show ∑ i : Fin n, |⟪X i, u⟫| = ‖u‖ * ∑ i : Fin n, |⟪X i, ‖u‖⁻¹ • u⟫| by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by
          rw [hiu (X i), abs_mul, abs_of_pos hu_pos]]
      nlinarith [mul_le_mul_of_nonneg_left ((le_inv_mul_iff₀ hn_pos).mp (hL1 _ hv)) hu_pos.le]
    have hres_eq : (n : ℝ) * α * (ridgeObjective α τ_sq X Y (β₀ + u) -
        ridgeObjective α τ_sq X Y β₀) = ∑ i : Fin n, (sphLoss α (ε i - ⟪X i, u⟫) -
          sphLoss α (ε i)) + τ_sq * (‖β₀ + u‖ ^ 2 - ‖β₀‖ ^ 2) := by
      simp_rw [mul_sub, mul_ridgeObjective_eq hn hα_pos τ_sq, sphEmpiricalLoss_def, Y,
        inner_add_right, ← mul_assoc, mul_inv_cancel₀ hn_pos.ne', one_mul, Finset.sum_sub_distrib]
      ring_nf
    have hloss_sum : (n : ℝ) * α * c_l1 * ‖u‖ - 6 * (n : ℝ) * α ^ 2 ≤
        ∑ i : Fin n, (sphLoss α (ε i - ⟪X i, u⟫) - sphLoss α (ε i)) := by
      have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ show sqrt (1 + α ^ 2) *
          (|⟪X i, u⟫| - 2 * |ε i| - α) ≤ sphLoss α (ε i - ⟪X i, u⟫) - sphLoss α (ε i) from by
        have habs := (abs_sub_abs_le_abs_sub ⟪X i, u⟫ (ε i)).trans_eq (abs_sub_comm _ _)
        linarith [sphLoss_lower_linear hα_pos (ε i - ⟪X i, u⟫), sphLoss_upper_linear hα_pos (ε i),
          mul_le_mul_of_nonneg_left (sub_le_sub_right habs α) (sqrt_nonneg (1 + α ^ 2))]
      rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
      have hpos_t := mul_le_mul ((sqrt_sq hα_pos.le).symm.trans_le (sqrt_le_sqrt
        (by linarith : α ^ 2 ≤ 1 + α ^ 2))) hL1_u (by positivity) (sqrt_nonneg _)
      have hneg_t := (mul_le_mul ((sqrt_le_sqrt (by nlinarith :
          1 + α ^ 2 ≤ (2 * α) ^ 2)).trans_eq (sqrt_sq (by positivity)))
        (by linarith [(inv_mul_le_iff₀ hn_pos).mp hEps] :
          2 * ∑ i : Fin n, |ε i| + (n : ℝ) * α ≤ 3 * (n : ℝ) * α)
        (by positivity) (by positivity)).trans_eq (by ring :
          2 * α * (3 * (n : ℝ) * α) = 6 * (n : ℝ) * α ^ 2)
      nlinarith
    have hpen_bd : -((n : ℝ) * α * (c_l1 / 2) * ‖u‖) ≤ τ_sq * (‖β₀ + u‖ ^ 2 - ‖β₀‖ ^ 2) := by
      have hq : -2 * (τ_sq * ‖β₀‖) * ‖u‖ ≤ τ_sq * (‖β₀ + u‖ ^ 2 - ‖β₀‖ ^ 2) := by
        rw [norm_add_sq_real]
        nlinarith [neg_le_of_abs_le (abs_real_inner_le_norm β₀ u), sq_nonneg ‖u‖, hτ.le]
      rw [← mul_sqrt_div_eq_sqrt_mul hn] at hτ_bd
      have h2t := (mul_le_mul_of_nonneg_left hτ_bd zero_le_two).trans ((by ring : 2 * (C₅ * α *
        ((n : ℝ) * sqrt ((p : ℝ) / (n : ℝ)))) = (n : ℝ) * α * (2 * C₅ * sqrt ((p : ℝ) /
          (n : ℝ)))).le.trans (mul_le_mul_of_nonneg_left hC5_small (by positivity)))
      nlinarith [mul_le_mul_of_nonneg_right h2t hu_pos.le]
    have hK_bd := ((by rw [hK''_eq]; field_simp [hc_l1.ne']; ring : 12 * (n : ℝ) * α ^ 2 =
      ((n : ℝ) * α * c_l1 / 4) * (K'' * α)).le).trans
        (mul_le_mul_of_nonneg_left hu.le (by positivity))
    linarith
  obtain ⟨hint_norm, hnorm_le⟩ := setIntegral_exp_neg_mul_norm_le hp
    (by positivity : 0 < (n : ℝ) * α * c_l1 / 4) {u : EuclideanSpace ℝ (Fin p) | K'' * α < ‖u‖}
  have hm := setIntegral_mono_on
    ((integrable_exp_neg_ridgeObjective_sub hn hα_pos hτ X Y β₀).comp_add_left β₀).integrableOn
    (hint_norm.const_mul (exp (-6 * (n : ℝ) * α ^ 2))).integrableOn hS₀
    fun u hu ↦ by rw [← exp_add]; exact exp_le_exp.mpr (by linarith [hobj_ge u hu])
  rw [integral_const_mul] at hm
  have hnorm_eq : (2 * sqrt (p : ℝ) / ((n : ℝ) * α * c_l1 / 4)) ^ p =
      (8 * sqrt (p : ℝ) / ((n : ℝ) * α * c_l1)) ^ p := by
    congr 1; rw [div_div_eq_mul_div]; ring
  have hnum_le := hm.trans (mul_le_mul_of_nonneg_left (hnorm_le.trans_eq hnorm_eq) (exp_nonneg _))
  refine (ridgePosterior_real_shift_le hn hα1 hτ hκ₁ X Y β₀ (fun t ↦ K'' * α < t) hS hS₀ hX_bd
    hnum_le).trans_eq ?_
  rw [Real.div_rpow Real.pi_pos.le (by positivity),
    Real.div_rpow (by positivity) Real.pi_pos.le]; field_simp

private lemma ridge_partB_bound {n p : ℕ} (hn : 1 ≤ n) {α τ_sq κ₁ : ℝ}
    (hα : sqrt 2 ≤ α) (hτ : 0 < τ_sq) (hκ₁ : 0 < κ₁) {c_curv' K'' K₁ C₅ M_star c_rat : ℝ}
    (hc_curv' : 0 < c_curv') (hK₁ : 0 < K₁) (hC₅ : 0 < C₅)
    (hM_star_eq : M_star = (8 / c_curv') * (2 * K₁ + 2 * C₅ + 1))
    (hc_rat1 : 1 ≤ c_rat) (hc_rat2 : 2 * κ₁⁻¹ / (c_curv' / 8) ≤ c_rat)
    (X : Fin n → EuclideanSpace ℝ (Fin p)) (β₀ : EuclideanSpace ℝ (Fin p)) (ε : Fin n → ℝ)
    (hX_bd : ∀ v : EuclideanSpace ℝ (Fin p),
      ∑ i : Fin n, ⟪X i, v⟫ ^ 2 ≤ 2 * (n : ℝ) * κ₁⁻¹ * ‖v‖ ^ 2)
    (hCurv : ∀ v : EuclideanSpace ℝ (Fin p), ‖v‖ = 1 →
      c_curv' ≤ (n : ℝ)⁻¹ * ∑ i : Fin n,
        (1 + 2 * (ε i) ^ 2 + 2 * K'' ^ 2 * ⟪X i, v⟫ ^ 2) ^ (-(3 / 2 : ℝ)) * ⟪X i, v⟫ ^ 2)
    (hScore : ∀ v : EuclideanSpace ℝ (Fin p), ‖v‖ = 1 →
      |(1 / ((n : ℝ) * α * sqrt (1 + α⁻¹ ^ 2))) * ∑ i : Fin n, sphLossDeriv α (ε i) * ⟪X i, v⟫| ≤
        K₁ * sqrt ((p : ℝ) / (n : ℝ)))
    (hτ_bd : τ_sq * ‖β₀‖ ≤ C₅ * α * sqrt ((n : ℝ) * (p : ℝ))) :
    (ridgePosterior α τ_sq X (fun i ↦ ⟪X i, β₀⟫ + ε i)).real
        {β | M_star * α * sqrt ((p : ℝ) / (n : ℝ)) < ‖β - β₀‖ ∧ ‖β - β₀‖ ≤ K'' * α} ≤
      exp ((p : ℝ) * (log c_rat / 2 - (c_curv' / 8) * M_star ^ 2 * α ^ 2)) := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hα1 : 1 ≤ α := (one_le_sqrt.mpr (by norm_num)).trans hα
  have hα_pos : 0 < α := lt_of_lt_of_le one_pos hα1
  have hM_star : 0 < M_star := by rw [hM_star_eq]; positivity
  have hc_rat_pos : 0 < c_rat := lt_of_lt_of_le one_pos hc_rat1
  obtain ⟨h2α, _⟩ := inv_sq_and_sqrt_le_of_sqrt_two_le hα
  set P_B : ℝ → Prop := fun t ↦ M_star * α * sqrt ((p : ℝ) / (n : ℝ)) < t ∧ t ≤ K'' * α
  have hS : MeasurableSet {β : EuclideanSpace ℝ (Fin p) | P_B ‖β - β₀‖} := by
    dsimp only [P_B]; rw [ofPred_and]
    exact (isOpen_lt continuous_const (by fun_prop)).measurableSet.inter
      (isClosed_le (by fun_prop) continuous_const).measurableSet
  have hS₀ : MeasurableSet {u : EuclideanSpace ℝ (Fin p) | P_B ‖u‖} := by
    dsimp only [P_B]; rw [ofPred_and]
    exact (isOpen_lt continuous_const continuous_norm).measurableSet.inter
      (isClosed_le continuous_norm continuous_const).measurableSet
  set a_num : ℝ := (c_curv' / 8) * (n : ℝ) + τ_sq; have ha_num : 0 < a_num := by positivity
  let Y : Fin n → ℝ := fun i ↦ ⟪X i, β₀⟫ + ε i
  have hobj_ge (u : EuclideanSpace ℝ (Fin p)) (hu : P_B ‖u‖) :
      (c_curv' / 8) * M_star ^ 2 * (p : ℝ) * α ^ 2 + a_num * ‖u‖ ^ 2 ≤
        (n : ℝ) * α * (ridgeObjective α τ_sq X Y (β₀ + u) - ridgeObjective α τ_sq X Y β₀) := by
    rcases hu with ⟨hu_gt, hu_le⟩
    have hu_pos : 0 < ‖u‖ := lt_of_le_of_lt (by positivity) hu_gt
    have hlb := ridgeObjective_curv_score_lower_bound hn hα hτ.le hK₁.le
      (h2α.trans one_le_two) X β₀ ε hu_pos ((mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ hu_pos.le hu_le 2) (by positivity : 0 ≤ 2 * α⁻¹ ^ 2)).trans_eq
          (by field_simp [hα_pos.ne'])) hCurv hScore hτ_bd
    have hM_le : 2 * K₁ + 2 * C₅ ≤ (c_curv' / 4) * M_star := by
      rw [hM_star_eq]; field_simp [hc_curv'.ne']; nlinarith
    have hlin_bd : (2 * K₁ + 2 * C₅) * α * sqrt ((n : ℝ) * (p : ℝ)) * ‖u‖ ≤
        (c_curv' / 4) * (n : ℝ) * ‖u‖ ^ 2 := by
      have h1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hM_le hα_pos.le) (by positivity : 0 ≤ (n : ℝ) *
          sqrt ((p : ℝ) / (n : ℝ)))) hu_pos.le
      rw [← mul_sqrt_div_eq_sqrt_mul hn]
      exact h1.trans ((by ring : (c_curv' / 4 * M_star) * α * ((n : ℝ) * sqrt ((p : ℝ) / n)) *
        ‖u‖ = (c_curv' / 4) * (n : ℝ) * (M_star * α * sqrt ((p : ℝ) / n)) * ‖u‖).le.trans
          ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hu_gt.le (by positivity))
            hu_pos.le).trans_eq (by ring)))
    have hsplit_u := (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hu_gt.le 2)
      (by positivity : 0 ≤ (c_curv' / 8) * (n : ℝ))).trans_eq' (by
        rw [mul_pow, mul_pow, sq_sqrt (by positivity)]; field_simp [hn_pos.ne'] :
          (c_curv' / 8) * (n : ℝ) * (M_star * α * sqrt ((p : ℝ) / (n : ℝ))) ^ 2 =
            (c_curv' / 8) * M_star ^ 2 * (p : ℝ) * α ^ 2)
    dsimp [a_num]; linarith
  have hint_g : Integrable (fun u : EuclideanSpace ℝ (Fin p) ↦
      exp (-(c_curv' / 8) * M_star ^ 2 * (p : ℝ) * α ^ 2) * exp (-a_num * ‖u‖ ^ 2)) volume :=
    (integrable_exp_neg_mul_norm_sq (ι := Fin p) ha_num).const_mul _
  have hm := setIntegral_mono_on
    ((integrable_exp_neg_ridgeObjective_sub hn hα_pos hτ X Y β₀).comp_add_left β₀).integrableOn
    hint_g.integrableOn hS₀ fun u hu ↦ by
      rw [← exp_add]; exact exp_le_exp.mpr (by linarith [hobj_ge u hu])
  have hnum_le := hm.trans ((setIntegral_le_integral hint_g (Eventually.of_forall fun _ ↦
    by positivity)).trans_eq (by rw [integral_const_mul,
      integral_exp_neg_mul_norm_sq (ι := Fin p) ha_num, Fintype.card_fin]))
  refine (ridgePosterior_real_shift_le hn hα1 hτ hκ₁ X Y β₀ P_B hS hS₀ hX_bd hnum_le).trans ?_
  set a_den : ℝ := 2 * (n : ℝ) * κ₁⁻¹ + τ_sq; have ha_den : 0 < a_den := by positivity
  rw [mul_div_assoc, show (Real.pi / a_num) ^ ((p : ℝ) / 2) / (Real.pi / a_den) ^ ((p : ℝ) / 2) =
      (a_den / a_num) ^ ((p : ℝ) / 2) by
    rw [Real.div_rpow Real.pi_pos.le ha_num.le, Real.div_rpow Real.pi_pos.le ha_den.le,
      Real.div_rpow ha_den.le ha_num.le]; field_simp]
  have hrat_le : a_den / a_num ≤ c_rat := (div_le_iff₀ ha_num).mpr (by
    dsimp [a_den, a_num]
    linarith [mul_le_mul_of_nonneg_right ((div_le_iff₀ (by positivity :
      0 < c_curv' / 8)).mp hc_rat2) hn_pos.le, le_mul_of_one_le_left hτ.le hc_rat1])
  have hrpow : c_rat ^ ((p : ℝ) / 2) = exp ((p : ℝ) * (log c_rat / 2)) := by
    rw [rpow_def_of_pos hc_rat_pos]; ring_nf
  exact (mul_le_mul_of_nonneg_left ((rpow_le_rpow (div_nonneg ha_den.le ha_num.le) hrat_le
    (by positivity)).trans_eq hrpow) (exp_nonneg _)).trans_eq
    (by rw [← exp_add]; congr 1; ring)

/-! ### 4. Theorem 2: Full ridge posterior consistency -/

/-- Theorem 2: Under Assumptions A1–A5, there exists $M^* > 0$ such that
the generalized ridge posterior probability of $\{ \beta : \|\beta - \beta_{0,n}\| >
M^* \alpha_n \sqrt{p_n / n} \}$ converges to $0$ in $L^1(P_0)$ as $n \to \infty$. -/
theorem ridge_posterior_consistency {Ω : Type*} [MeasurableSpace Ω] {P₀ : Measure Ω}
    [IsProbabilityMeasure P₀] {p : ℕ → ℕ} {α τ_sq : ℕ → ℝ}
    {β₀ : ∀ n : ℕ, EuclideanSpace ℝ (Fin (p n))}
    {X : ∀ n : ℕ, Fin n → Ω → EuclideanSpace ℝ (Fin (p n))}
    {ε : ∀ n : ℕ, Fin n → Ω → ℝ}
    {Γ : ∀ n : ℕ, ℤ → Matrix (Fin (p n)) (Fin (p n)) ℝ} {κ₁ κ₂ K_ε κ₃ : ℝ}
    (hA1 : AssumptionA1 p α) (hA2 : AssumptionA2 P₀ X ε Γ κ₁ κ₂)
    (hA3 : AssumptionA3 P₀ ε κ₁ K_ε) (hA4 : AssumptionA4 α τ_sq β₀)
    (hA5 : AssumptionA5 P₀ α τ_sq β₀ ε Γ κ₃) :
    ∃ M_star > 0, Tendsto (fun n : ℕ ↦ ∫ ω,
      (ridgePosterior (α n) (τ_sq n) (fun i ↦ X n i ω)
        (fun i ↦ linearModelResponse (X n) (β₀ n) (ε n) i ω)).real
        {β | M_star * α n * sqrt ((p n : ℝ) / (n : ℝ)) < ‖β - β₀ n‖} ∂P₀)
      atTop (𝓝 0) := by
  rcases (assumptionA1_def p α).mp hA1 with ⟨_, hp, hα, _⟩
  rcases assumptionA1_rates hA1 with ⟨hp_le_n, hsqrt_lim, hp_o_n, hp_log_n⟩
  rcases (assumptionA2_def P₀ X ε Γ κ₁ κ₂).mp hA2 with ⟨hκ₁, _, hX_m, hε_m, _, _, _, hΓ0_eig, _⟩
  rcases (assumptionA4_def α τ_sq β₀).mp hA4 with ⟨hτ_pos, _⟩
  rcases (assumptionA5_def P₀ α τ_sq β₀ ε Γ κ₃).mp hA5 with
    ⟨⟨C₅, hC₅, hA5_tau⟩, ⟨hε_int, M_ε, _, hM_ε_bd⟩, _⟩
  have hnd := errorUniformNonDegenerate_of_assumptionA5 hκ₁ hA5
  rcases measureReal_empCov_sub_gt_le hA2 with ⟨C_cov, hC_cov, hCov_le⟩
  rcases uniform_l1_design_lower_bound hA1 hA2 hA5 with ⟨c_l1, hc_l1, hL1_lim⟩
  set K'' : ℝ := 48 / c_l1
  rcases uniform_scaled_curvature_lower_bound hA1 hA2 hA3 hnd (a_sc := 2)
    (b_sc := 2 * K'' ^ 2) (by positivity) (by positivity) with ⟨c_curv', hc_curv', hCurv_lim⟩
  set K₁ : ℝ := 10 * sqrt (max κ₂ 1)
  set M_star : ℝ := (8 / c_curv') * (2 * K₁ + 2 * C₅ + 1)
  set c_rat : ℝ := max (2 * κ₁⁻¹ / (c_curv' / 8)) 1
  set BadCov : ℕ → Set Ω := fun n ↦
    {ω | C_cov * sqrt ((p n : ℝ) / (n : ℝ)) < ‖empCov (fun i ↦ X n i ω) - Γ n 0‖}
  set BadL1 : ℕ → Set Ω := fun n ↦ {ω | ∃ v : EuclideanSpace ℝ (Fin (p n)), ‖v‖ = 1 ∧
    (n : ℝ)⁻¹ * ∑ i : Fin n, |⟪X n i ω, v⟫| < c_l1}
  set BadEps : ℕ → Set Ω := fun n ↦ {ω | α n < (n : ℝ)⁻¹ * ∑ i : Fin n, |ε n i ω|}
  set BadCurv' : ℕ → Set Ω := fun n ↦ {ω | ∃ u : EuclideanSpace ℝ (Fin (p n)), ‖u‖ = 1 ∧
    (n : ℝ)⁻¹ * ∑ i : Fin n, (1 + 2 * (ε n i ω) ^ 2 +
      2 * K'' ^ 2 * ⟪X n i ω, u⟫ ^ 2) ^ (-(3 / 2 : ℝ)) * ⟪X n i ω, u⟫ ^ 2 < c_curv'}
  set BadScore : ℕ → Set Ω := fun n ↦ {ω | ∃ u : EuclideanSpace ℝ (Fin (p n)), ‖u‖ = 1 ∧
    K₁ * sqrt ((p n : ℝ) / (n : ℝ)) < |(1 / ((n : ℝ) * α n * sqrt (1 + (α n)⁻¹ ^ 2))) *
      ∑ i : Fin n, sphLossDeriv (α n) (ε n i ω) * ⟪X n i ω, u⟫|}
  set B_all : ℕ → Set Ω := fun n ↦ BadCov n ∪ BadL1 n ∪ BadEps n ∪ BadCurv' n ∪ BadScore n
  have hCov_lim : Tendsto (fun n : ℕ ↦ P₀.real (BadCov n)) atTop (𝓝 0) := by
    have h2e : Tendsto (fun n : ℕ ↦ 2 * exp (-(p n : ℝ))) atTop (𝓝 0) := by
      simpa [mul_zero] using (tendsto_const_nhds (x := (2 : ℝ))).mul
        (tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_natCast_atTop_atTop.comp hp))
    refine squeeze_zero_norm' ?_ h2e
    filter_upwards [eventually_ge_atTop 1, hp_le_n] with n hn hpn
    rw [Real.norm_of_nonneg measureReal_nonneg]; exact hCov_le n hn hpn
  have hEps_lim : Tendsto (fun n : ℕ ↦ P₀.real (BadEps n)) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ ((tendsto_const_nhds (x := M_ε)).div_atTop hα)
    filter_upwards [eventually_ge_atTop 1, hα.eventually_gt_atTop 0] with n hn hαn
    rw [Real.norm_of_nonneg measureReal_nonneg]
    exact measureReal_mean_abs_eps_gt_le hA3 hε_int hM_ε_bd hn hαn
  have hB_lim : Tendsto (fun n : ℕ ↦ P₀.real (B_all n)) atTop (𝓝 0) := by
    have hsum : Tendsto (fun n : ℕ ↦ P₀.real (BadCov n) + P₀.real (BadL1 n) +
        P₀.real (BadEps n) + P₀.real (BadCurv' n) + P₀.real (BadScore n)) atTop (𝓝 0) := by
      simpa only [add_zero] using
        (((hCov_lim.add hL1_lim).add hEps_lim).add hCurv_lim).add (badScore_tendsto_zero hA1 hA2)
    refine squeeze_zero_norm' ?_ hsum
    filter_upwards with n; rw [Real.norm_of_nonneg measureReal_nonneg]
    exact (measureReal_union_le _ _).trans (add_le_add ((measureReal_union_le _ _).trans
      (add_le_add ((measureReal_union_le _ _).trans (add_le_add (measureReal_union_le _ _)
        le_rfl)) le_rfl)) le_rfl)
  set PartA_bd : ℕ → ℝ := fun n ↦ exp (-6 * (n : ℝ) * (α n) ^ 2) *
    ((2 * (n : ℝ) * κ₁⁻¹ + τ_sq n) / Real.pi) ^ ((p n : ℝ) / 2) *
    (8 * sqrt (p n : ℝ) / ((n : ℝ) * α n * c_l1)) ^ (p n)
  set PartB_bd : ℕ → ℝ := fun n ↦
    exp ((p n : ℝ) * (log c_rat / 2 - (c_curv' / 8) * M_star ^ 2 * (α n) ^ 2))
  set A_base : ℝ := max (max (2 * κ₁⁻¹ + C₅) (8 / c_l1)) 1
  have hA_base_pos : 0 < A_base := lt_of_lt_of_le one_pos (le_max_right _ 1)
  have hPartA_lim : Tendsto PartA_bd atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num : (0 : ℝ) < 5)))
    have hlog_nn : 0 ≤ log A_base := log_nonneg (le_max_right _ 1)
    filter_upwards [eventually_ge_atTop 1, hp.eventually_ge_atTop 1, hp_le_n,
      hα.eventually_ge_atTop 1, hp_log_n.bound (by norm_num : (0 : ℝ) < 1 / 2),
      hp_o_n.bound (by positivity : 0 < (3 * log A_base + 1)⁻¹)] with
      n hn hp1 hpn hα1 hplogn hp_small
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
    have hα_pos : 0 < α n := lt_of_lt_of_le one_pos hα1
    have hτ_n : 0 < τ_sq n := hτ_pos n hn
    rw [Real.norm_of_nonneg (by positivity)]
    have hA2κ : 2 * κ₁⁻¹ + C₅ ≤ A_base := (le_max_left _ _).trans (le_max_left _ 1)
    have hbase1 : (2 * (n : ℝ) * κ₁⁻¹ + τ_sq n) / Real.pi ≤ A_base * (n : ℝ) ^ 2 := by
      refine (div_le_self (by positivity) (by linarith [Real.pi_gt_three])).trans ?_
      have hτ_le : τ_sq n ≤ C₅ * (n : ℝ) ^ 2 :=
        (hA5_tau n hn).2.trans (div_le_self (by positivity) (by exact_mod_cast hp1))
      have h2κ_le : 2 * (n : ℝ) * κ₁⁻¹ ≤ 2 * κ₁⁻¹ * (n : ℝ) ^ 2 := by
        have := mul_le_mul_of_nonneg_left (by nlinarith : (n : ℝ) ≤ (n : ℝ) ^ 2)
          (by positivity : 0 ≤ 2 * κ₁⁻¹)
        linarith
      have hcomb : (2 * κ₁⁻¹ + C₅) * (n : ℝ) ^ 2 =
          2 * κ₁⁻¹ * (n : ℝ) ^ 2 + C₅ * (n : ℝ) ^ 2 := by ring
      have hA_le := mul_le_mul_of_nonneg_right hA2κ (sq_nonneg (n : ℝ))
      linarith
    have hbase2 : 8 * sqrt (p n : ℝ) / ((n : ℝ) * α n * c_l1) ≤ A_base := by
      have hp_le_r : (p n : ℝ) ≤ n := by exact_mod_cast hpn
      have hsq_le : sqrt (p n : ℝ) ≤ (n : ℝ) * α n :=
        ((sqrt_le_sqrt (hp_le_r.trans (by nlinarith))).trans_eq
          (sqrt_sq hn_pos.le)).trans (le_mul_of_one_le_right hn_pos.le hα1)
      have hdiv : 8 * sqrt (p n : ℝ) / ((n : ℝ) * α n * c_l1) ≤ 8 / c_l1 := by
        rw [div_le_div_iff₀ (by positivity) hc_l1]
        nlinarith [hc_l1]
      exact hdiv.trans ((le_max_right _ _).trans (le_max_left _ 1))
    have hpow1_eq : (A_base * (n : ℝ) ^ 2) ^ ((p n : ℝ) / 2) =
        exp ((p n : ℝ) / 2 * (log A_base + 2 * log (n : ℝ))) := by
      rw [rpow_def_of_pos (by positivity : 0 < A_base * (n : ℝ) ^ 2),
        log_mul hA_base_pos.ne' (sq_pos_of_pos hn_pos).ne', log_pow]
      push_cast; ring_nf
    have hpow1 := (rpow_le_rpow (by positivity) hbase1
      (by positivity : 0 ≤ (p n : ℝ) / 2)).trans_eq hpow1_eq
    have hpow2 := (pow_le_pow_left₀ (by positivity) hbase2 (p n)).trans_eq
      (by conv_lhs => rw [← exp_log hA_base_pos, ← exp_nat_mul])
    rw [Real.norm_of_nonneg (mul_nonneg (Nat.cast_nonneg _)
      (log_nonneg (by exact_mod_cast hn : (1 : ℝ) ≤ n))), Real.norm_of_nonneg hn_pos.le] at hplogn
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg hn_pos.le] at hp_small
    have hlt : (3 * log A_base + 1)⁻¹ * (3 / 2 * log A_base) ≤ 1 / 2 := by
      rw [inv_mul_eq_div, div_le_div_iff₀ (by positivity) zero_lt_two]; linarith
    have h32 : (p n : ℝ) * (3 / 2 * log A_base) ≤ 1 / 2 * (n : ℝ) := by
      nlinarith [mul_le_mul_of_nonneg_right hp_small (by positivity : 0 ≤ 3 / 2 * log A_base)]
    refine ((mul_le_mul (mul_le_mul_of_nonneg_left hpow1 (exp_nonneg _)) hpow2
      (by positivity) (by positivity)).trans_eq (by rw [mul_assoc, ← exp_add, ← exp_add])).trans
      (exp_le_exp.mpr ?_)
    have hna2 := le_mul_of_one_le_right hn_pos.le (one_le_pow₀ (n := 2) hα1)
    linarith
  have hPartB_lim : Tendsto PartB_bd atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_
      (tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_natCast_atTop_atTop.comp hp))
    filter_upwards [((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp hα).eventually_ge_atTop
      ((log c_rat / 2 + 1) / ((c_curv' / 8) * M_star ^ 2))] with n hth
    dsimp only [Function.comp_apply] at hth ⊢
    rw [Real.norm_of_nonneg (exp_nonneg _)]
    have hle1 : log c_rat / 2 - (c_curv' / 8) * M_star ^ 2 * (α n) ^ 2 ≤ -1 := by
      linarith [(div_le_iff₀' (by positivity : 0 < (c_curv' / 8) * M_star ^ 2)).mp hth]
    exact exp_le_exp.mpr (by
      linarith [mul_le_mul_of_nonneg_left hle1 (Nat.cast_nonneg (α := ℝ) (p n))])
  refine ⟨M_star, by positivity, squeeze_zero_norm'
    (a := fun n : ℕ ↦ P₀.real (B_all n) + (PartA_bd n + PartB_bd n)) ?_
    (by simpa only [add_zero] using hB_lim.add (hPartA_lim.add hPartB_lim))⟩
  filter_upwards [eventually_ge_atTop 1, hp.eventually_ge_atTop 1, hp_le_n,
    hα.eventually_ge_atTop (sqrt 2),
    (hsqrt_lim.const_mul C_cov).eventually
      (by simpa [mul_zero] using ge_mem_nhds (inv_pos.mpr hκ₁)),
    (hsqrt_lim.const_mul (2 * C₅)).eventually
      (by simpa [mul_zero] using ge_mem_nhds (by positivity : (0 : ℝ) < c_l1 / 2))] with
    n hn hp1 hpn hα2 hcov_t hc5_t
  have hα_pos : 0 < α n := lt_of_lt_of_le (sqrt_pos.mpr zero_lt_two) hα2
  have hτ_n : 0 < τ_sq n := hτ_pos n hn
  set S : Set (EuclideanSpace ℝ (Fin (p n))) :=
    {β | M_star * α n * sqrt ((p n : ℝ) / (n : ℝ)) < ‖β - β₀ n‖}
  have hS : MeasurableSet S := (isOpen_lt continuous_const (by fun_prop)).measurableSet
  rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ measureReal_nonneg)]
  refine integral_le_measureReal_add_of_compl
    (integrable_ridgePosterior_real P₀ hn hα_pos hτ_n (β₀ n) (hX_m n) (hε_m n) hS) (fun ω ↦ by
      have := isProbabilityMeasure_ridgePosterior hn hα_pos hτ_n (fun i ↦ X n i ω)
        (fun i ↦ linearModelResponse (X n) (β₀ n) (ε n) i ω)
      exact (measureReal_mono_fin (Set.subset_univ S)).trans_eq probReal_univ)
    (by positivity) fun ω hω ↦ ?_
  simp only [B_all, BadCov, BadL1, BadEps, BadCurv', BadScore, mem_union, mem_ofPred_eq,
    not_or, not_lt, not_exists, not_and] at hω
  rcases hω with ⟨⟨⟨⟨hCov, hL1⟩, hEps⟩, hCurv'⟩, hScore⟩
  have hX_bd := sum_inner_sq_le_of_empCov_sub hn (fun u hu ↦ (hΓ0_eig n hn u hu).2)
    (hCov.trans hcov_t)
  simp only [linearModelResponse_def]
  have := isProbabilityMeasure_ridgePosterior hn hα_pos hτ_n (fun i ↦ X n i ω)
    (fun i ↦ ⟪X n i ω, β₀ n⟫ + ε n i ω)
  refine ((measureReal_mono_fin (fun β hβ ↦ (lt_or_ge (K'' * α n) ‖β - β₀ n‖).elim Or.inl
    fun hge ↦ Or.inr ⟨hβ, hge⟩ : S ⊆ {β | K'' * α n < ‖β - β₀ n‖} ∪
      {β | M_star * α n * sqrt ((p n : ℝ) / (n : ℝ)) < ‖β - β₀ n‖ ∧
        ‖β - β₀ n‖ ≤ K'' * α n})).trans (measureReal_union_le _ _)).trans (add_le_add ?_ ?_)
  · exact ridge_partA_bound hn hp1 hα2 hτ_n hκ₁ hc_l1 rfl (fun i ↦ X n i ω) (β₀ n)
      (fun i ↦ ε n i ω) hX_bd hL1 hEps (hA5_tau n hn).1 hc5_t
  · exact ridge_partB_bound hn hα2 hτ_n hκ₁ hc_curv' (by positivity) hC₅ rfl (le_max_right _ 1)
      (le_max_left _ 1) (fun i ↦ X n i ω) (β₀ n) (fun i ↦ ε n i ω) hX_bd hCurv' hScore
      (hA5_tau n hn).1

end Papers.arxiv_2412_05673
