module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Bouwknegt, Shane Chern, Bolin Han,
   "q-Identities for parafermion theories", arXiv:2403.03464 (v2),
   https://arxiv.org/abs/2403.03464. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_03464.Defs

import PaperLib.Analysis.QCalculus.QBinomial
import PaperLib.Analysis.QCalculus.QGauss
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.Normed.Ring.InfiniteSum

/-!
# Sears--Hall ${}_3\phi_2$ Transformation and Confluent Limit (Appendix A, Lemma 8)

This module formalizes Heine's third ${}_2\phi_1$ transformation, Sears--Hall's balanced
${}_3\phi_2$ transformation (Lemma 8, `\eqref{eq:3phi2-1}`, Gasper--Rahman (III.9)), and its
confluent limit used in Section 3.4 of Bouwknegt, Chern, and Han,
*"q-Identities for parafermion theories"* (`arXiv:2403.03464v2`), over $\mathbb{C}$ under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2403_03464.heine_third_transform`: Heine's third ${}_2\phi_1$ transformation.
* `Papers.arxiv_2403_03464.sears_3phi2_transform`: Lemma 8 (`\eqref{eq:3phi2-1}`), Sears--Hall's
  ${}_3\phi_2$ transformation.
* `Papers.arxiv_2403_03464.summable_sears_3phi2_confluent`,
  `Papers.arxiv_2403_03464.sears_3phi2_confluent`: absolute summability and confluent limit
  of Sears--Hall's transformation (`main.tex:849--855, 868--874`).

## Source correspondence

* Appendix A, Lemma 8 (`\eqref{eq:3phi2-1}`) and Section 3.4 (`main.tex:849--855, 868--874`):
  `sears_3phi2_transform`, `sears_3phi2_confluent`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2403_03464

/-! ### Private analytic and algebraic helpers -/

section Helpers

private lemma norm_pow_lt_one {q : ℂ} (hq : ‖q‖ < 1) {k : ℕ} (hk : k ≠ 0) : ‖q ^ k‖ < 1 := by
  rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq hk

private lemma norm_mul_pow_le {q : ℂ} (hq : ‖q‖ < 1) (a : ℂ) (n : ℕ) : ‖a * q ^ n‖ ≤ ‖a‖ := by
  rw [norm_mul, norm_pow]
  exact mul_le_of_le_one_right (norm_nonneg a) (pow_le_one₀ (norm_nonneg q) hq.le)

private lemma norm_qPochhammerInf_mul_pow_le {q : ℂ} (hq : ‖q‖ < 1) (a : ℂ) (n : ℕ) :
    ‖TauCeti.qPochhammerInf (a * q ^ n) q‖ ≤ (1 + ‖a‖) * Real.exp (‖a‖ / (1 - ‖q‖)) := by
  have h1 : ‖1 - a * q ^ n‖ ≤ 1 + ‖a‖ :=
    (norm_sub_le (1 : ℂ) (a * q ^ n)).trans (by rw [norm_one]; linarith [norm_mul_pow_le hq a n])
  have h2 : ‖q‖ * ‖a * q ^ n‖ / (1 - ‖q‖) ≤ ‖a‖ / (1 - ‖q‖) :=
    div_le_div_of_nonneg_right
      ((mul_le_of_le_one_left (norm_nonneg _) hq.le).trans (norm_mul_pow_le hq a n))
      (sub_pos.mpr hq).le
  exact (TauCeti.norm_qPochhammerInf_le hq (a * q ^ n)).trans
    (mul_le_mul h1 (Real.exp_le_exp.mpr h2) (Real.exp_nonneg _) (by positivity))

private lemma qPochhammerInf_mul_div_self {c q : ℂ} (hq : ‖q‖ < 1)
    (hc : TauCeti.qPochhammerInf c q ≠ 0) (n : ℕ) :
    TauCeti.qPochhammerInf (c * q ^ n) q / TauCeti.qPochhammerInf c q =
      (TauCeti.qPochhammer c q n)⁻¹ := by
  have hfac := TauCeti.qPochhammerInf_eq_qPochhammer_mul hq c n
  rw [hfac]
  field_simp [left_ne_zero_of_mul (hfac ▸ hc), right_ne_zero_of_mul (hfac ▸ hc)]

private lemma norm_inv_qPochhammer_le {c q : ℂ} (hq : ‖q‖ < 1)
    (hc : TauCeti.qPochhammerInf c q ≠ 0) (n : ℕ) :
    ‖(TauCeti.qPochhammer c q n)⁻¹‖ ≤
      (1 + ‖c‖) * Real.exp (‖c‖ / (1 - ‖q‖)) / ‖TauCeti.qPochhammerInf c q‖ := by
  rw [← qPochhammerInf_mul_div_self hq hc n, norm_div]
  exact div_le_div_of_nonneg_right (norm_qPochhammerInf_mul_pow_le hq c n) (norm_nonneg _)

private lemma differentiable_qPochhammer_left (q : ℂ) (n : ℕ) :
    Differentiable ℂ fun a : ℂ ↦ TauCeti.qPochhammer a q n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hfun : (fun a : ℂ ↦ TauCeti.qPochhammer a q (n + 1)) =
        fun a : ℂ ↦ TauCeti.qPochhammer a q n * (1 - a * q ^ n) :=
      funext fun a ↦ TauCeti.qPochhammer_succ a q n
    rw [hfun]
    exact ih.mul ((differentiable_const 1).sub (differentiable_id.mul (differentiable_const _)))

private lemma differentiable_tsum_qSeries {z : ℂ} (hz : ‖z‖ < 1)
    (f : ℕ → ℂ → ℂ) (hf_diff : ∀ n, Differentiable ℂ (f n))
    (hf_bound : ∀ R : ℝ, 0 < R → ∃ C : ℝ, ∀ n : ℕ, ∀ t : ℂ, ‖t‖ < R → ‖f n t‖ ≤ C) :
    Differentiable ℂ fun t : ℂ ↦ ∑' n : ℕ, f n t * z ^ n := by
  intro t₀
  let R : ℝ := ‖t₀‖ + 1
  have hR : 0 < R := by positivity
  obtain ⟨C, hC⟩ := hf_bound R hR
  have hdiffOn : DifferentiableOn ℂ (fun t : ℂ ↦ ∑' n : ℕ, f n t * z ^ n) (Metric.ball 0 R) := by
    refine Complex.differentiableOn_tsum_of_summable_norm (u := fun n : ℕ ↦ C * ‖z‖ ^ n)
      ((summable_geometric_of_lt_one (norm_nonneg z) hz).mul_left C)
      (fun n ↦ ((hf_diff n).mul (differentiable_const (z ^ n))).differentiableOn)
      Metric.isOpen_ball (fun n w hw ↦ ?_)
    rw [Metric.mem_ball, dist_zero_right] at hw
    rw [norm_mul, norm_pow]
    exact mul_le_mul_of_nonneg_right (hC n w hw) (pow_nonneg (norm_nonneg z) n)
  exact hdiffOn.differentiableAt (Metric.isOpen_ball.mem_nhds
    (by rw [Metric.mem_ball, dist_zero_right]; dsimp only [R]; linarith))

private lemma eq_of_differentiable_eq_on_punctured_ball {f g : ℂ → ℂ}
    (hf : Differentiable ℂ f) (hg : Differentiable ℂ g)
    {ε : ℝ} (hε : 0 < ε) (heq : ∀ t : ℂ, t ≠ 0 → ‖t‖ < ε → f t = g t) (t : ℂ) :
    f t = g t := by
  have h0 : f 0 = g 0 := by
    let s : ℕ → ℂ := fun n ↦ ((ε / 2 : ℝ) : ℂ) / ((n : ℂ) + 1)
    have hs_tend : Filter.Tendsto s Filter.atTop (nhds 0) := by
      have hnat : Filter.Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) Filter.atTop (nhds 0) :=
        tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      have hnorm : Filter.Tendsto (fun n : ℕ ↦ ‖s n‖) Filter.atTop (nhds 0) := by
        have hrew : (fun n : ℕ ↦ ‖s n‖) = fun n : ℕ ↦ (ε / 2) * ((n : ℝ) + 1)⁻¹ := by
          funext n
          dsimp only [s]
          rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (by linarith),
            show ((n : ℂ) + 1) = (((n : ℝ) + 1 : ℝ) : ℂ) by push_cast; rfl,
            Complex.norm_real, Real.norm_of_nonneg (by positivity), div_eq_mul_inv]
        rw [hrew]
        simpa using hnat.const_mul (ε / 2)
      exact tendsto_zero_iff_norm_tendsto_zero.mpr hnorm
    have hfg_s : ∀ n : ℕ, f (s n) = g (s n) := fun n ↦ by
      refine heq (s n) ?_ ?_
      · dsimp only [s]
        refine div_ne_zero (Complex.ofReal_ne_zero.mpr (by linarith)) ?_
        exact_mod_cast (show (n : ℝ) + 1 ≠ 0 by positivity)
      · dsimp only [s]
        rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (by linarith),
          show ((n : ℂ) + 1) = (((n : ℝ) + 1 : ℝ) : ℂ) by push_cast; rfl,
          Complex.norm_real, Real.norm_of_nonneg (by positivity)]
        have hge : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
        calc (ε / 2) / ((n : ℝ) + 1) ≤ (ε / 2) / 1 :=
              div_le_div_of_nonneg_left (by linarith) zero_lt_one hge
          _ < ε := by linarith
    exact tendsto_nhds_unique ((hf.continuous.tendsto 0).comp hs_tend)
      (((hg.continuous.tendsto 0).comp hs_tend).congr fun n ↦ (hfg_s n).symm)
  have hev : f =ᶠ[nhds 0] g := by
    refine Filter.mem_of_superset (Metric.ball_mem_nhds (0 : ℂ) hε) fun w hw ↦ ?_
    rw [Metric.mem_ball, dist_zero_right] at hw
    by_cases hw0 : w = 0
    · simpa [hw0] using h0
    · exact heq w hw0 hw
  exact (hf.differentiableOn.analyticOnNhd isOpen_univ).eqOn_of_preconnected_of_eventuallyEq
    (hg.differentiableOn.analyticOnNhd isOpen_univ) isPreconnected_univ (Set.mem_univ 0) hev
    (Set.mem_univ t)

end Helpers

/-! ### Lemma 8: Heine's third transformation, Sears--Hall ${}_3\phi_2$, and confluent limit -/

section SearsHall

private lemma phi21_comm (a b c q z : ℂ) :
    QCalculus.phi21 a b c q z = QCalculus.phi21 b a c q z := by
  rw [QCalculus.phi21_eq_tsum, QCalculus.phi21_eq_tsum]
  exact tsum_congr fun k ↦ by ring

private lemma phi21_zero_right (a b c q : ℂ) : QCalculus.phi21 a b c q 0 = 1 := by
  rw [QCalculus.phi21_eq_tsum, tsum_eq_single 0]
  · simp
  · intro k hk; rw [zero_pow hk, mul_zero]

private lemma phi32_zero_right (a b c d e q : ℂ) : QCalculus.phi32 a b c d e q 0 = 1 := by
  rw [QCalculus.phi32_eq_tsum, tsum_eq_single 0]
  · simp
  · intro k hk; rw [zero_pow hk, mul_zero]

private lemma heine_third_small {a b c z q : ℂ} (hq : ‖q‖ < 1)
    (ha : a ≠ 0) (hb : b ≠ 0) (hc0 : c ≠ 0) (hz0 : z ≠ 0)
    (hz : ‖z‖ < 1) (hw : ‖a * b * z / c‖ < 1)
    (hb1 : ‖b‖ < 1) (hcb1 : ‖c / b‖ < 1) (haz1 : ‖a * z‖ < 1)
    (hbz1 : ‖b * z‖ < 1) (hc1 : ‖c‖ < 1) :
    QCalculus.phi21 a b c q z =
      (TauCeti.qPochhammerInf (a * b * z / c) q / TauCeti.qPochhammerInf z q) *
        QCalculus.phi21 (c / a) (c / b) c q (a * b * z / c) := by
  have hno_one : ∀ {u : ℂ}, ‖u‖ < 1 → ∀ k : ℕ, u * q ^ k ≠ 1 := fun {u} hu k h ↦ by
    have hlt : ‖u * q ^ k‖ < 1 := (norm_mul_pow_le hq u k).trans_lt hu
    rw [h, norm_one] at hlt; exact lt_irrefl 1 hlt
  have h1 := QCalculus.heine_first_transform a hq hz hb1 hb (hno_one hc1) (hno_one haz1)
  have h2 := QCalculus.heine_first_transform z hq hb1 hcb1 (div_ne_zero hc0 hb)
    (hno_one haz1) (by simpa only [mul_comm z b] using hno_one hbz1)
  rw [show a * z / (c / b) = a * b * z / c by field_simp [hb, hc0], mul_comm z b] at h2
  have hw0 : a * b * z / c ≠ 0 := div_ne_zero (mul_ne_zero (mul_ne_zero ha hb) hz0) hc0
  have h3 := QCalculus.heine_first_transform b hq hcb1 hw hw0 (hno_one hbz1)
    (by simpa only [mul_div_cancel₀ c hb] using hno_one hc1)
  rw [show b * z / (a * b * z / c) = c / a by field_simp [ha, hb, hc0, hz0],
    mul_div_cancel₀ c hb] at h3
  rw [h1, phi21_comm (c / b) z, h2, phi21_comm (a * b * z / c) b, h3]
  have hne_b := TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq hb1
  have hne_cb := TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq hcb1
  have hne_az := TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq haz1
  have hne_bz := TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq hbz1
  have hne_c := TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq hc1
  have hne_z := TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq hz
  have hne_zb : TauCeti.qPochhammerInf (z * b) q ≠ 0 := by rw [mul_comm]; exact hne_bz
  field_simp [hne_b, hne_cb, hne_az, hne_bz, hne_zb, hne_c, hne_z]

/-- Heine's third ${}_2\phi_1$ transformation (Gasper--Rahman (III.3)) over $\mathbb{C}$:
for $\lVert q \rVert < 1$, $a, b, c \ne 0$, $\lVert z \rVert < 1$, $\lVert a b z / c \rVert < 1$,
and $c q^k \ne 1$,
${}_2\phi_1(a, b; c; q, z) = \frac{(a b z / c; q)_\infty}{(z; q)_\infty}
{}_2\phi_1(c / a, c / b; c; q, a b z / c)$. -/
theorem heine_third_transform {a b c z q : ℂ} (hq : ‖q‖ < 1)
    (ha : a ≠ 0) (hb : b ≠ 0) (hc0 : c ≠ 0)
    (hz : ‖z‖ < 1) (hw : ‖a * b * z / c‖ < 1) (hc : ∀ k : ℕ, c * q ^ k ≠ 1) :
    QCalculus.phi21 a b c q z =
      (TauCeti.qPochhammerInf (a * b * z / c) q / TauCeti.qPochhammerInf z q) *
        QCalculus.phi21 (c / a) (c / b) c q (a * b * z / c) := by
  by_cases hz0 : z = 0
  · subst hz0; simp [phi21_zero_right]
  · set w : ℂ := a * b * z / c
    let L : ℂ → ℂ := fun t ↦ TauCeti.qPochhammerInf z q *
      ∑' n : ℕ, (TauCeti.qPochhammer (t * a) q n * TauCeti.qPochhammer (t * b) q n *
        TauCeti.qPochhammerInf (t ^ 2 * c * q ^ n) q / TauCeti.qPochhammer q q n) * z ^ n
    let R : ℂ → ℂ := fun t ↦ TauCeti.qPochhammerInf w q *
      ∑' k : ℕ, (TauCeti.qPochhammer (t * (c / a)) q k * TauCeti.qPochhammer (t * (c / b)) q k *
        TauCeti.qPochhammerInf (t ^ 2 * c * q ^ k) q / TauCeti.qPochhammer q q k) * w ^ k
    have hCq : 0 ≤ (1 + ‖q‖) * Real.exp (‖q‖ / (1 - ‖q‖)) / ‖TauCeti.qPochhammerInf q q‖ := by
      positivity
    have hL_diff : Differentiable ℂ L := by
      refine (differentiable_const _).mul (differentiable_tsum_qSeries hz _ (fun n ↦ ?_) ?_)
      · refine ((((differentiable_qPochhammer_left q n).comp
            (differentiable_id.mul (differentiable_const a))).mul
          ((differentiable_qPochhammer_left q n).comp
            (differentiable_id.mul (differentiable_const b)))).mul
          ((TauCeti.differentiable_qPochhammerInf_left hq).comp
            (((differentiable_id.pow 2).mul (differentiable_const c)).mul
              (differentiable_const (q ^ n))))).div_const _
      · intro R₀ hR₀
        refine ⟨Real.exp (R₀ * ‖a‖ / (1 - ‖q‖)) * Real.exp (R₀ * ‖b‖ / (1 - ‖q‖)) *
          ((1 + R₀ ^ 2 * ‖c‖) * Real.exp (R₀ ^ 2 * ‖c‖ / (1 - ‖q‖))) *
          ((1 + ‖q‖) * Real.exp (‖q‖ / (1 - ‖q‖)) / ‖TauCeti.qPochhammerInf q q‖),
          fun n t ht ↦ ?_⟩
        rw [div_eq_mul_inv, norm_mul, norm_mul, norm_mul]
        have h1 : ‖TauCeti.qPochhammer (t * a) q n‖ ≤ Real.exp (R₀ * ‖a‖ / (1 - ‖q‖)) :=
          (QCalculus.norm_qPochhammer_le_exp (t * a) hq n).trans <| Real.exp_le_exp.mpr <|
            div_le_div_of_nonneg_right
              (by rw [norm_mul]; exact mul_le_mul_of_nonneg_right ht.le (norm_nonneg a))
              (sub_pos.mpr hq).le
        have h2 : ‖TauCeti.qPochhammer (t * b) q n‖ ≤ Real.exp (R₀ * ‖b‖ / (1 - ‖q‖)) :=
          (QCalculus.norm_qPochhammer_le_exp (t * b) hq n).trans <| Real.exp_le_exp.mpr <|
            div_le_div_of_nonneg_right
              (by rw [norm_mul]; exact mul_le_mul_of_nonneg_right ht.le (norm_nonneg b))
              (sub_pos.mpr hq).le
        have ht2c : ‖t ^ 2 * c‖ ≤ R₀ ^ 2 * ‖c‖ := by
          rw [norm_mul, norm_pow]
          exact mul_le_mul_of_nonneg_right
            (pow_le_pow_left₀ (norm_nonneg t) ht.le 2) (norm_nonneg c)
        have h3 : ‖TauCeti.qPochhammerInf (t ^ 2 * c * q ^ n) q‖ ≤
            (1 + R₀ ^ 2 * ‖c‖) * Real.exp (R₀ ^ 2 * ‖c‖ / (1 - ‖q‖)) :=
          (norm_qPochhammerInf_mul_pow_le hq (t ^ 2 * c) n).trans <|
            mul_le_mul (by linarith)
              (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right ht2c (sub_pos.mpr hq).le))
              (Real.exp_nonneg _) (by positivity)
        have h4 := norm_inv_qPochhammer_le hq
          (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq hq) n
        gcongr
    have hR_diff : Differentiable ℂ R := by
      refine (differentiable_const _).mul (differentiable_tsum_qSeries hw _ (fun k ↦ ?_) ?_)
      · refine ((((differentiable_qPochhammer_left q k).comp
            (differentiable_id.mul (differentiable_const (c / a)))).mul
          ((differentiable_qPochhammer_left q k).comp
            (differentiable_id.mul (differentiable_const (c / b))))).mul
          ((TauCeti.differentiable_qPochhammerInf_left hq).comp
            (((differentiable_id.pow 2).mul (differentiable_const c)).mul
              (differentiable_const (q ^ k))))).div_const _
      · intro R₀ hR₀
        refine ⟨Real.exp (R₀ * ‖c / a‖ / (1 - ‖q‖)) * Real.exp (R₀ * ‖c / b‖ / (1 - ‖q‖)) *
          ((1 + R₀ ^ 2 * ‖c‖) * Real.exp (R₀ ^ 2 * ‖c‖ / (1 - ‖q‖))) *
          ((1 + ‖q‖) * Real.exp (‖q‖ / (1 - ‖q‖)) / ‖TauCeti.qPochhammerInf q q‖),
          fun k t ht ↦ ?_⟩
        rw [div_eq_mul_inv, norm_mul, norm_mul, norm_mul]
        have h1 : ‖TauCeti.qPochhammer (t * (c / a)) q k‖ ≤
            Real.exp (R₀ * ‖c / a‖ / (1 - ‖q‖)) :=
          (QCalculus.norm_qPochhammer_le_exp (t * (c / a)) hq k).trans <| Real.exp_le_exp.mpr <|
            div_le_div_of_nonneg_right
              (by rw [norm_mul]; exact mul_le_mul_of_nonneg_right ht.le (norm_nonneg _))
              (sub_pos.mpr hq).le
        have h2 : ‖TauCeti.qPochhammer (t * (c / b)) q k‖ ≤
            Real.exp (R₀ * ‖c / b‖ / (1 - ‖q‖)) :=
          (QCalculus.norm_qPochhammer_le_exp (t * (c / b)) hq k).trans <| Real.exp_le_exp.mpr <|
            div_le_div_of_nonneg_right
              (by rw [norm_mul]; exact mul_le_mul_of_nonneg_right ht.le (norm_nonneg _))
              (sub_pos.mpr hq).le
        have ht2c : ‖t ^ 2 * c‖ ≤ R₀ ^ 2 * ‖c‖ := by
          rw [norm_mul, norm_pow]
          exact mul_le_mul_of_nonneg_right
            (pow_le_pow_left₀ (norm_nonneg t) ht.le 2) (norm_nonneg c)
        have h3 : ‖TauCeti.qPochhammerInf (t ^ 2 * c * q ^ k) q‖ ≤
            (1 + R₀ ^ 2 * ‖c‖) * Real.exp (R₀ ^ 2 * ‖c‖ / (1 - ‖q‖)) :=
          (norm_qPochhammerInf_mul_pow_le hq (t ^ 2 * c) k).trans <|
            mul_le_mul (by linarith)
              (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right ht2c (sub_pos.mpr hq).le))
              (Real.exp_nonneg _) (by positivity)
        have h4 := norm_inv_qPochhammer_le hq
          (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq hq) k
        gcongr
    let D : ℝ := 1 + ‖a‖ + ‖b‖ + ‖c / b‖ + ‖a * z‖ + ‖b * z‖ + ‖c‖
    let ε : ℝ := D⁻¹
    have hD_pos : 0 < D := by dsimp only [D]; positivity
    have hε : 0 < ε := inv_pos.mpr hD_pos
    have hsmall : ∀ t : ℂ, t ≠ 0 → ‖t‖ < ε → L t = R t := fun t ht0 ht ↦ by
      have hmul_lt : ∀ {u : ℂ}, ‖u‖ < D → ‖t * u‖ < 1 := fun {u} hu ↦ by
        rw [norm_mul]
        calc ‖t‖ * ‖u‖ ≤ ε * ‖u‖ := mul_le_mul_of_nonneg_right ht.le (norm_nonneg u)
          _ < ε * D := mul_lt_mul_of_pos_left hu hε
          _ = 1 := inv_mul_cancel₀ hD_pos.ne'
      have ht1 : ‖t‖ < 1 := ht.trans_le <| inv_le_one_of_one_le₀ <| by
        dsimp only [D]
        linarith [norm_nonneg a, norm_nonneg b, norm_nonneg (c / b),
          norm_nonneg (a * z), norm_nonneg (b * z), norm_nonneg c]
      have htb1 : ‖t * b‖ < 1 := hmul_lt <| by
        dsimp only [D]
        linarith [norm_nonneg a, norm_nonneg (c / b),
          norm_nonneg (a * z), norm_nonneg (b * z), norm_nonneg c]
      have htcb1 : ‖t ^ 2 * c / (t * b)‖ < 1 := by
        rw [show t ^ 2 * c / (t * b) = t * (c / b) by field_simp [ht0, hb]]
        exact hmul_lt <| by
          dsimp only [D]
          linarith [norm_nonneg a, norm_nonneg b,
            norm_nonneg (a * z), norm_nonneg (b * z), norm_nonneg c]
      have htaz1 : ‖t * a * z‖ < 1 := by
        rw [mul_assoc]
        exact hmul_lt <| by
          dsimp only [D]
          linarith [norm_nonneg a, norm_nonneg b,
            norm_nonneg (c / b), norm_nonneg (b * z), norm_nonneg c]
      have htbz1 : ‖t * b * z‖ < 1 := by
        rw [mul_assoc]
        exact hmul_lt <| by
          dsimp only [D]
          linarith [norm_nonneg a, norm_nonneg b,
            norm_nonneg (c / b), norm_nonneg (a * z), norm_nonneg c]
      have ht2c1 : ‖t ^ 2 * c‖ < 1 := by
        rw [sq, mul_assoc, norm_mul]
        exact (mul_le_of_le_one_left (norm_nonneg _) ht1.le).trans_lt <| hmul_lt <| by
          dsimp only [D]
          linarith [norm_nonneg a, norm_nonneg b,
            norm_nonneg (c / b), norm_nonneg (a * z), norm_nonneg (b * z)]
      have hrew_w : (t * a) * (t * b) * z / (t ^ 2 * c) = w := by
        dsimp only [w]; field_simp [ht0, hc0]
      have hthird := heine_third_small hq (mul_ne_zero ht0 ha) (mul_ne_zero ht0 hb)
        (mul_ne_zero (pow_ne_zero 2 ht0) hc0) hz0 hz (hrew_w.symm ▸ hw) htb1 htcb1
        htaz1 htbz1 ht2c1
      rw [hrew_w, show t ^ 2 * c / (t * a) = t * (c / a) by field_simp [ht0, ha],
        show t ^ 2 * c / (t * b) = t * (c / b) by field_simp [ht0, hb]] at hthird
      have hne_c := TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq ht2c1
      have hne_z := TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq hz
      have hmul_eq := congrArg (· * (TauCeti.qPochhammerInf z q *
        TauCeti.qPochhammerInf (t ^ 2 * c) q)) hthird
      have hL_eq : QCalculus.phi21 (t * a) (t * b) (t ^ 2 * c) q z *
          (TauCeti.qPochhammerInf z q * TauCeti.qPochhammerInf (t ^ 2 * c) q) = L t := by
        dsimp only [L]
        rw [QCalculus.phi21_eq_tsum, mul_comm _ (TauCeti.qPochhammerInf z q * _), mul_assoc,
          ← tsum_mul_left]
        congr 1; refine tsum_congr fun n ↦ ?_
        have hfac := qPochhammerInf_mul_div_self hq hne_c n
        have hcn : TauCeti.qPochhammer (t ^ 2 * c) q n ≠ 0 := by
          have h := TauCeti.qPochhammerInf_eq_qPochhammer_mul hq (t ^ 2 * c) n
          exact left_ne_zero_of_mul (h ▸ hne_c)
        have hinf_eq : TauCeti.qPochhammerInf (t ^ 2 * c) q / TauCeti.qPochhammer (t ^ 2 * c) q n =
            TauCeti.qPochhammerInf (t ^ 2 * c * q ^ n) q := by
          rw [TauCeti.qPochhammerInf_eq_qPochhammer_mul hq (t ^ 2 * c) n,
            mul_div_cancel_left₀ _ hcn]
        calc TauCeti.qPochhammerInf (t ^ 2 * c) q *
              (TauCeti.qPochhammer (t * a) q n * TauCeti.qPochhammer (t * b) q n /
                (TauCeti.qPochhammer q q n * TauCeti.qPochhammer (t ^ 2 * c) q n) * z ^ n)
            = TauCeti.qPochhammer (t * a) q n * TauCeti.qPochhammer (t * b) q n *
                (TauCeti.qPochhammerInf (t ^ 2 * c) q / TauCeti.qPochhammer (t ^ 2 * c) q n) /
                TauCeti.qPochhammer q q n * z ^ n := by ring
          _ = _ := by rw [hinf_eq]
      have hR_eq : (TauCeti.qPochhammerInf w q / TauCeti.qPochhammerInf z q) *
          QCalculus.phi21 (t * (c / a)) (t * (c / b)) (t ^ 2 * c) q w *
          (TauCeti.qPochhammerInf z q * TauCeti.qPochhammerInf (t ^ 2 * c) q) = R t := by
        dsimp only [R]
        rw [QCalculus.phi21_eq_tsum]
        have hcancel : TauCeti.qPochhammerInf w q / TauCeti.qPochhammerInf z q *
            (∑' k : ℕ, TauCeti.qPochhammer (t * (c / a)) q k *
              TauCeti.qPochhammer (t * (c / b)) q k /
              (TauCeti.qPochhammer q q k * TauCeti.qPochhammer (t ^ 2 * c) q k) * w ^ k) *
            (TauCeti.qPochhammerInf z q * TauCeti.qPochhammerInf (t ^ 2 * c) q) =
            TauCeti.qPochhammerInf w q * (TauCeti.qPochhammerInf (t ^ 2 * c) q *
              ∑' k : ℕ, TauCeti.qPochhammer (t * (c / a)) q k *
                TauCeti.qPochhammer (t * (c / b)) q k /
                (TauCeti.qPochhammer q q k * TauCeti.qPochhammer (t ^ 2 * c) q k) * w ^ k) := by
          field_simp [hne_z]
        rw [hcancel, ← tsum_mul_left]
        congr 1; refine tsum_congr fun k ↦ ?_
        have hcn : TauCeti.qPochhammer (t ^ 2 * c) q k ≠ 0 :=
          left_ne_zero_of_mul (TauCeti.qPochhammerInf_eq_qPochhammer_mul hq (t ^ 2 * c) k ▸ hne_c)
        have hinf_eq : TauCeti.qPochhammerInf (t ^ 2 * c) q / TauCeti.qPochhammer (t ^ 2 * c) q k =
            TauCeti.qPochhammerInf (t ^ 2 * c * q ^ k) q := by
          rw [TauCeti.qPochhammerInf_eq_qPochhammer_mul hq (t ^ 2 * c) k,
            mul_div_cancel_left₀ _ hcn]
        calc TauCeti.qPochhammerInf (t ^ 2 * c) q *
              (TauCeti.qPochhammer (t * (c / a)) q k * TauCeti.qPochhammer (t * (c / b)) q k /
                (TauCeti.qPochhammer q q k * TauCeti.qPochhammer (t ^ 2 * c) q k) * w ^ k)
            = TauCeti.qPochhammer (t * (c / a)) q k * TauCeti.qPochhammer (t * (c / b)) q k *
                (TauCeti.qPochhammerInf (t ^ 2 * c) q / TauCeti.qPochhammer (t ^ 2 * c) q k) /
                TauCeti.qPochhammer q q k * w ^ k := by ring
          _ = _ := by rw [hinf_eq]
      exact hL_eq.symm.trans (hmul_eq.trans hR_eq)
    have h1 := eq_of_differentiable_eq_on_punctured_ball hL_diff hR_diff hε hsmall 1
    dsimp only [L, R] at h1
    simp only [one_mul, one_pow] at h1
    have hne_c : TauCeti.qPochhammerInf c q ≠ 0 := TauCeti.qPochhammerInf_ne_zero hq hc
    have hne_z : TauCeti.qPochhammerInf z q ≠ 0 :=
      TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq hz
    have hdiv := congrArg (· / (TauCeti.qPochhammerInf z q * TauCeti.qPochhammerInf c q)) h1
    rw [QCalculus.phi21_eq_tsum, QCalculus.phi21_eq_tsum]
    have hL1 : TauCeti.qPochhammerInf z q *
        (∑' n : ℕ, TauCeti.qPochhammer a q n * TauCeti.qPochhammer b q n *
          TauCeti.qPochhammerInf (c * q ^ n) q / TauCeti.qPochhammer q q n * z ^ n) /
        (TauCeti.qPochhammerInf z q * TauCeti.qPochhammerInf c q) =
        ∑' n : ℕ, TauCeti.qPochhammer a q n * TauCeti.qPochhammer b q n /
          (TauCeti.qPochhammer q q n * TauCeti.qPochhammer c q n) * z ^ n := by
      rw [mul_div_mul_left _ _ hne_z, ← tsum_div_const]
      refine tsum_congr fun n ↦ ?_
      calc TauCeti.qPochhammer a q n * TauCeti.qPochhammer b q n *
            TauCeti.qPochhammerInf (c * q ^ n) q / TauCeti.qPochhammer q q n * z ^ n /
            TauCeti.qPochhammerInf c q
          = TauCeti.qPochhammer a q n * TauCeti.qPochhammer b q n *
              (TauCeti.qPochhammerInf (c * q ^ n) q / TauCeti.qPochhammerInf c q) /
              TauCeti.qPochhammer q q n * z ^ n := by ring
        _ = _ := by rw [qPochhammerInf_mul_div_self hq hne_c n]; ring
    have hR1 : TauCeti.qPochhammerInf w q *
        (∑' k : ℕ, TauCeti.qPochhammer (c / a) q k * TauCeti.qPochhammer (c / b) q k *
          TauCeti.qPochhammerInf (c * q ^ k) q / TauCeti.qPochhammer q q k * w ^ k) /
        (TauCeti.qPochhammerInf z q * TauCeti.qPochhammerInf c q) =
        TauCeti.qPochhammerInf w q / TauCeti.qPochhammerInf z q *
          ∑' k : ℕ, TauCeti.qPochhammer (c / a) q k * TauCeti.qPochhammer (c / b) q k /
            (TauCeti.qPochhammer q q k * TauCeti.qPochhammer c q k) * w ^ k := by
      rw [show TauCeti.qPochhammerInf w q *
            (∑' k : ℕ, TauCeti.qPochhammer (c / a) q k * TauCeti.qPochhammer (c / b) q k *
              TauCeti.qPochhammerInf (c * q ^ k) q / TauCeti.qPochhammer q q k * w ^ k) /
            (TauCeti.qPochhammerInf z q * TauCeti.qPochhammerInf c q) =
          (TauCeti.qPochhammerInf w q / TauCeti.qPochhammerInf z q) *
            ((∑' k : ℕ, TauCeti.qPochhammer (c / a) q k * TauCeti.qPochhammer (c / b) q k *
              TauCeti.qPochhammerInf (c * q ^ k) q / TauCeti.qPochhammer q q k * w ^ k) /
              TauCeti.qPochhammerInf c q) by ring, ← tsum_div_const]
      congr 1; refine tsum_congr fun k ↦ ?_
      calc TauCeti.qPochhammer (c / a) q k * TauCeti.qPochhammer (c / b) q k *
            TauCeti.qPochhammerInf (c * q ^ k) q / TauCeti.qPochhammer q q k * w ^ k /
            TauCeti.qPochhammerInf c q
          = TauCeti.qPochhammer (c / a) q k * TauCeti.qPochhammer (c / b) q k *
              (TauCeti.qPochhammerInf (c * q ^ k) q / TauCeti.qPochhammerInf c q) /
              TauCeti.qPochhammer q q k * w ^ k := by ring
        _ = _ := by rw [qPochhammerInf_mul_div_self hq hne_c k]; ring
    exact hL1.symm.trans (hdiv.trans hR1)

private lemma qPochhammer_mul_qPochhammerInf_eq_tsum {a y q : ℂ} (hq : ‖q‖ < 1)
    (ha : ‖a‖ < 1) (n : ℕ) :
    TauCeti.qPochhammer a q n * TauCeti.qPochhammerInf (a * y * q ^ n) q =
      TauCeti.qPochhammerInf a q *
        ∑' m : ℕ, TauCeti.qPochhammer y q m / TauCeti.qPochhammer q q m * (a * q ^ n) ^ m := by
  have han : ‖a * q ^ n‖ < 1 := (norm_mul_pow_le hq a n).trans_lt ha
  rw [QCalculus.tsum_qBinomial y hq han, show y * (a * q ^ n) = a * y * q ^ n by ring,
    TauCeti.qPochhammerInf_eq_qPochhammer_mul hq a n]
  have hne := TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq han
  field_simp [hne]

private lemma sears_3phi2_mul_qPochhammerInf {a b c d x y q : ℂ} (hq : ‖q‖ < 1)
    (hb : b ≠ 0) (hc : c ≠ 0) (hd0 : d ≠ 0)
    (hx : ‖x‖ < 1) (hy : ‖y‖ < 1) (hrel : b * c * x = d * y)
    (hd : ∀ k : ℕ, d * q ^ k ≠ 1) :
    TauCeti.qPochhammerInf x q *
        (∑' n : ℕ, TauCeti.qPochhammer a q n * TauCeti.qPochhammer b q n *
          TauCeti.qPochhammer c q n * TauCeti.qPochhammerInf (a * y * q ^ n) q /
            (TauCeti.qPochhammer q q n * TauCeti.qPochhammer d q n) * x ^ n) =
      TauCeti.qPochhammerInf y q *
        (∑' k : ℕ, TauCeti.qPochhammer a q k * TauCeti.qPochhammer (d / b) q k *
          TauCeti.qPochhammer (d / c) q k * TauCeti.qPochhammerInf (a * x * q ^ k) q /
            (TauCeti.qPochhammer q q k * TauCeti.qPochhammer d q k) * y ^ k) := by
  have hne_q := TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq hq
  have hne_d := TauCeti.qPochhammerInf_ne_zero hq hd
  have hne_x := TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq hx
  have hne_y := TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq hy
  let F : ℂ → ℂ := fun u ↦ TauCeti.qPochhammerInf x q *
    ∑' n : ℕ, (TauCeti.qPochhammer u q n * TauCeti.qPochhammer b q n *
      TauCeti.qPochhammer c q n * TauCeti.qPochhammerInf (u * y * q ^ n) q /
        (TauCeti.qPochhammer q q n * TauCeti.qPochhammer d q n)) * x ^ n
  let G : ℂ → ℂ := fun u ↦ TauCeti.qPochhammerInf y q *
    ∑' k : ℕ, (TauCeti.qPochhammer u q k * TauCeti.qPochhammer (d / b) q k *
      TauCeti.qPochhammer (d / c) q k * TauCeti.qPochhammerInf (u * x * q ^ k) q /
        (TauCeti.qPochhammer q q k * TauCeti.qPochhammer d q k)) * y ^ k
  have hF_diff : Differentiable ℂ F := by
    refine (differentiable_const _).mul (differentiable_tsum_qSeries hx _ (fun n ↦ ?_) ?_)
    · refine (((((differentiable_qPochhammer_left q n).mul (differentiable_const _)).mul
        (differentiable_const _)).mul
        ((TauCeti.differentiable_qPochhammerInf_left hq).comp
          ((differentiable_id.mul (differentiable_const y)).mul
            (differentiable_const (q ^ n))))).div_const _)
    · intro R₀ hR₀
      let Cq := (1 + ‖q‖) * Real.exp (‖q‖ / (1 - ‖q‖)) / ‖TauCeti.qPochhammerInf q q‖
      let Cd := (1 + ‖d‖) * Real.exp (‖d‖ / (1 - ‖q‖)) / ‖TauCeti.qPochhammerInf d q‖
      refine ⟨Real.exp (R₀ / (1 - ‖q‖)) * Real.exp (‖b‖ / (1 - ‖q‖)) *
        Real.exp (‖c‖ / (1 - ‖q‖)) *
        ((1 + R₀ * ‖y‖) * Real.exp (R₀ * ‖y‖ / (1 - ‖q‖))) * (Cq * Cd),
        fun n u hu ↦ ?_⟩
      rw [div_eq_mul_inv, mul_inv, norm_mul, norm_mul, norm_mul, norm_mul, norm_mul]
      have h1 : ‖TauCeti.qPochhammer u q n‖ ≤ Real.exp (R₀ / (1 - ‖q‖)) :=
        (QCalculus.norm_qPochhammer_le_exp u hq n).trans <|
          Real.exp_le_exp.mpr (div_le_div_of_nonneg_right hu.le (sub_pos.mpr hq).le)
      have h2 := QCalculus.norm_qPochhammer_le_exp b hq n
      have h3 := QCalculus.norm_qPochhammer_le_exp c hq n
      have huy : ‖u * y‖ ≤ R₀ * ‖y‖ := by
        rw [norm_mul]; exact mul_le_mul_of_nonneg_right hu.le (norm_nonneg y)
      have h4 : ‖TauCeti.qPochhammerInf (u * y * q ^ n) q‖ ≤
          (1 + R₀ * ‖y‖) * Real.exp (R₀ * ‖y‖ / (1 - ‖q‖)) :=
        (norm_qPochhammerInf_mul_pow_le hq (u * y) n).trans <|
          mul_le_mul (by linarith)
            (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right huy (sub_pos.mpr hq).le))
            (Real.exp_nonneg _) (by positivity)
      have h5 := norm_inv_qPochhammer_le hq hne_q n
      have h6 := norm_inv_qPochhammer_le hq hne_d n
      have h56 : ‖(TauCeti.qPochhammer q q n)⁻¹‖ * ‖(TauCeti.qPochhammer d q n)⁻¹‖ ≤ Cq * Cd :=
        mul_le_mul h5 h6 (norm_nonneg _) (by dsimp only [Cq]; positivity)
      gcongr
  have hG_diff : Differentiable ℂ G := by
    refine (differentiable_const _).mul (differentiable_tsum_qSeries hy _ (fun k ↦ ?_) ?_)
    · refine (((((differentiable_qPochhammer_left q k).mul (differentiable_const _)).mul
        (differentiable_const _)).mul
        ((TauCeti.differentiable_qPochhammerInf_left hq).comp
          ((differentiable_id.mul (differentiable_const x)).mul
            (differentiable_const (q ^ k))))).div_const _)
    · intro R₀ hR₀
      let Cq := (1 + ‖q‖) * Real.exp (‖q‖ / (1 - ‖q‖)) / ‖TauCeti.qPochhammerInf q q‖
      let Cd := (1 + ‖d‖) * Real.exp (‖d‖ / (1 - ‖q‖)) / ‖TauCeti.qPochhammerInf d q‖
      refine ⟨Real.exp (R₀ / (1 - ‖q‖)) * Real.exp (‖d / b‖ / (1 - ‖q‖)) *
        Real.exp (‖d / c‖ / (1 - ‖q‖)) *
        ((1 + R₀ * ‖x‖) * Real.exp (R₀ * ‖x‖ / (1 - ‖q‖))) * (Cq * Cd),
        fun k u hu ↦ ?_⟩
      rw [div_eq_mul_inv, mul_inv, norm_mul, norm_mul, norm_mul, norm_mul, norm_mul]
      have h1 : ‖TauCeti.qPochhammer u q k‖ ≤ Real.exp (R₀ / (1 - ‖q‖)) :=
        (QCalculus.norm_qPochhammer_le_exp u hq k).trans <|
          Real.exp_le_exp.mpr (div_le_div_of_nonneg_right hu.le (sub_pos.mpr hq).le)
      have h2 := QCalculus.norm_qPochhammer_le_exp (d / b) hq k
      have h3 := QCalculus.norm_qPochhammer_le_exp (d / c) hq k
      have hux : ‖u * x‖ ≤ R₀ * ‖x‖ := by
        rw [norm_mul]; exact mul_le_mul_of_nonneg_right hu.le (norm_nonneg x)
      have h4 : ‖TauCeti.qPochhammerInf (u * x * q ^ k) q‖ ≤
          (1 + R₀ * ‖x‖) * Real.exp (R₀ * ‖x‖ / (1 - ‖q‖)) :=
        (norm_qPochhammerInf_mul_pow_le hq (u * x) k).trans <|
          mul_le_mul (by linarith)
            (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right hux (sub_pos.mpr hq).le))
            (Real.exp_nonneg _) (by positivity)
      have h5 := norm_inv_qPochhammer_le hq hne_q k
      have h6 := norm_inv_qPochhammer_le hq hne_d k
      have h56 : ‖(TauCeti.qPochhammer q q k)⁻¹‖ * ‖(TauCeti.qPochhammer d q k)⁻¹‖ ≤ Cq * Cd :=
        mul_le_mul h5 h6 (norm_nonneg _) (by dsimp only [Cq]; positivity)
      gcongr
  have hunit : ∀ u : ℂ, u ≠ 0 → ‖u‖ < 1 → F u = G u := fun u _ hu ↦ by
    let H₁ : ℕ → ℕ → ℂ := fun n m ↦
      (TauCeti.qPochhammer b q n * TauCeti.qPochhammer c q n /
        (TauCeti.qPochhammer q q n * TauCeti.qPochhammer d q n) * x ^ n) *
      (TauCeti.qPochhammer y q m / TauCeti.qPochhammer q q m * u ^ m) * q ^ (n * m)
    let H₂ : ℕ → ℕ → ℂ := fun m k ↦
      (TauCeti.qPochhammer x q m / TauCeti.qPochhammer q q m * u ^ m) *
      (TauCeti.qPochhammer (d / b) q k * TauCeti.qPochhammer (d / c) q k /
        (TauCeti.qPochhammer q q k * TauCeti.qPochhammer d q k) * y ^ k) * q ^ (m * k)
    have hH₁_sum : Summable (Function.uncurry H₁) := by
      have hprod := (QCalculus.summable_norm_phi21_term b c hq hx hd).mul_of_nonneg
        (QCalculus.summable_norm_qBinomial_term y hq hu)
        (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _)
      refine Summable.of_norm_bounded hprod fun p ↦ ?_
      dsimp only [Function.uncurry, H₁]
      rw [norm_mul, norm_mul, norm_pow]
      exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ (norm_nonneg q) hq.le)
    have hH₂_sum : Summable (Function.uncurry H₂) := by
      have hprod := (QCalculus.summable_norm_qBinomial_term x hq hu).mul_of_nonneg
        (QCalculus.summable_norm_phi21_term (d / b) (d / c) hq hy hd)
        (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _)
      refine Summable.of_norm_bounded hprod fun p ↦ ?_
      dsimp only [Function.uncurry, H₂]
      rw [norm_mul, norm_mul, norm_pow]
      exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ (norm_nonneg q) hq.le)
    have hF_eq : F u = TauCeti.qPochhammerInf x q * TauCeti.qPochhammerInf u q *
        ∑' n : ℕ, ∑' m : ℕ, H₁ n m := by
      dsimp only [F]
      rw [mul_assoc]
      congr 1
      rw [← tsum_mul_left]
      refine tsum_congr fun n ↦ ?_
      have hstep := qPochhammer_mul_qPochhammerInf_eq_tsum (y := y) hq hu n
      have hrew : (TauCeti.qPochhammer u q n * TauCeti.qPochhammer b q n *
            TauCeti.qPochhammer c q n * TauCeti.qPochhammerInf (u * y * q ^ n) q /
            (TauCeti.qPochhammer q q n * TauCeti.qPochhammer d q n)) * x ^ n =
          (TauCeti.qPochhammer b q n * TauCeti.qPochhammer c q n /
            (TauCeti.qPochhammer q q n * TauCeti.qPochhammer d q n) * x ^ n) *
          (TauCeti.qPochhammer u q n * TauCeti.qPochhammerInf (u * y * q ^ n) q) := by ring
      rw [hrew, hstep, mul_left_comm]
      congr 1
      rw [← tsum_mul_left]
      refine tsum_congr fun m ↦ ?_
      dsimp only [H₁]; rw [mul_pow, ← pow_mul]; ring
    have hG_eq : G u = TauCeti.qPochhammerInf y q * TauCeti.qPochhammerInf u q *
        ∑' k : ℕ, ∑' m : ℕ, H₂ m k := by
      dsimp only [G]
      rw [mul_assoc]
      congr 1
      rw [← tsum_mul_left]
      refine tsum_congr fun k ↦ ?_
      have hstep := qPochhammer_mul_qPochhammerInf_eq_tsum (y := x) hq hu k
      have hrew : (TauCeti.qPochhammer u q k * TauCeti.qPochhammer (d / b) q k *
            TauCeti.qPochhammer (d / c) q k * TauCeti.qPochhammerInf (u * x * q ^ k) q /
            (TauCeti.qPochhammer q q k * TauCeti.qPochhammer d q k)) * y ^ k =
          (TauCeti.qPochhammer (d / b) q k * TauCeti.qPochhammer (d / c) q k /
            (TauCeti.qPochhammer q q k * TauCeti.qPochhammer d q k) * y ^ k) *
          (TauCeti.qPochhammer u q k * TauCeti.qPochhammerInf (u * x * q ^ k) q) := by ring
      rw [hrew, hstep, mul_left_comm]
      congr 1
      rw [← tsum_mul_left]
      refine tsum_congr fun m ↦ ?_
      dsimp only [H₂]; rw [mul_pow, ← pow_mul, mul_comm k m]; ring
    have hmid : ∀ m : ℕ,
        TauCeti.qPochhammerInf x q * (∑' n : ℕ, H₁ n m) =
          TauCeti.qPochhammerInf y q * (∑' k : ℕ, H₂ m k) := fun m ↦ by
      have hxm : ‖x * q ^ m‖ < 1 := (norm_mul_pow_le hq x m).trans_lt hx
      have hym : ‖y * q ^ m‖ < 1 := (norm_mul_pow_le hq y m).trans_lt hy
      have hbcxm : b * c * (x * q ^ m) / d = y * q ^ m := by
        rw [← mul_assoc, hrel]; field_simp [hd0]
      have hheine := heine_third_transform hq hb hc hd0 hxm (hbcxm.symm ▸ hym) hd
      rw [hbcxm, QCalculus.phi21_eq_tsum, QCalculus.phi21_eq_tsum] at hheine
      have hH₁m : (∑' n : ℕ, H₁ n m) =
          (TauCeti.qPochhammer y q m / TauCeti.qPochhammer q q m * u ^ m) *
          (∑' n : ℕ, TauCeti.qPochhammer b q n * TauCeti.qPochhammer c q n /
            (TauCeti.qPochhammer q q n * TauCeti.qPochhammer d q n) * (x * q ^ m) ^ n) := by
        rw [← tsum_mul_left]
        refine tsum_congr fun n ↦ ?_
        dsimp only [H₁]; rw [mul_pow, ← pow_mul, mul_comm m n]; ring
      have hH₂m : (∑' k : ℕ, H₂ m k) =
          (TauCeti.qPochhammer x q m / TauCeti.qPochhammer q q m * u ^ m) *
          (∑' k : ℕ, TauCeti.qPochhammer (d / b) q k * TauCeti.qPochhammer (d / c) q k /
            (TauCeti.qPochhammer q q k * TauCeti.qPochhammer d q k) * (y * q ^ m) ^ k) := by
        rw [← tsum_mul_left]
        refine tsum_congr fun k ↦ ?_
        dsimp only [H₂]; rw [mul_pow, ← pow_mul]; ring
      rw [hH₁m, hH₂m, hheine]
      have hxm_ne := TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq hxm
      have hfx := TauCeti.qPochhammerInf_eq_qPochhammer_mul hq x m
      have hfy := TauCeti.qPochhammerInf_eq_qPochhammer_mul hq y m
      rw [hfx, hfy]
      field_simp [hxm_ne]
    rw [hF_eq, hG_eq, ← hH₁_sum.tsum_comm, hH₂_sum.tsum_comm]
    calc TauCeti.qPochhammerInf x q * TauCeti.qPochhammerInf u q *
            ∑' m : ℕ, ∑' n : ℕ, H₁ n m
        = TauCeti.qPochhammerInf u q *
            ∑' m : ℕ, TauCeti.qPochhammerInf x q * ∑' n : ℕ, H₁ n m := by
          rw [tsum_mul_left]; ring
      _ = TauCeti.qPochhammerInf u q *
            ∑' m : ℕ, TauCeti.qPochhammerInf y q * ∑' k : ℕ, H₂ m k := by
          congr 1; exact tsum_congr hmid
      _ = TauCeti.qPochhammerInf y q * TauCeti.qPochhammerInf u q *
            ∑' m : ℕ, ∑' k : ℕ, H₂ m k := by
          rw [tsum_mul_left]; ring
  exact eq_of_differentiable_eq_on_punctured_ball hF_diff hG_diff zero_lt_one hunit a

/-- Lemma 8 (`\eqref{eq:3phi2-1}`): Sears--Hall ${}_3\phi_2$ transformation (Gasper--Rahman (III.9))
over $\mathbb{C}$: for $\lVert q \rVert < 1$, $a, b, c \ne 0$, $\lVert de/(abc) \rVert < 1$,
$\lVert e / a \rVert < 1$, and nonvanishing denominators $d q^k, e q^k, (de/(bc)) q^k \ne 1$,
${}_3\phi_2(a, b, c; d, e; q, de/(abc)) = \frac{(e/a, de/(bc); q)_\infty}{(e, de/(abc); q)_\infty}
{}_3\phi_2(a, d/b, d/c; d, de/(bc); q, e/a)$. -/
theorem sears_3phi2_transform {a b c d e q : ℂ} (hq : ‖q‖ < 1)
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (hde : ‖d * e / (a * b * c)‖ < 1) (hea : ‖e / a‖ < 1)
    (hd : ∀ k : ℕ, d * q ^ k ≠ 1) (he : ∀ k : ℕ, e * q ^ k ≠ 1)
    (hdebc : ∀ k : ℕ, d * e / (b * c) * q ^ k ≠ 1) :
    QCalculus.phi32 a b c d e q (d * e / (a * b * c)) =
      (TauCeti.qPochhammerInf (e / a) q * TauCeti.qPochhammerInf (d * e / (b * c)) q) /
        (TauCeti.qPochhammerInf e q * TauCeti.qPochhammerInf (d * e / (a * b * c)) q) *
        QCalculus.phi32 a (d / b) (d / c) d (d * e / (b * c)) q (e / a) := by
  by_cases hd0 : d = 0
  · subst hd0
    simp only [zero_mul, zero_div, phi32_zero_right, TauCeti.qPochhammerInf_zero_left, mul_one]
    rw [QCalculus.phi32_eq_tsum]
    have hts : (∑' k : ℕ, TauCeti.qPochhammer a q k * TauCeti.qPochhammer 0 q k *
        TauCeti.qPochhammer 0 q k / (TauCeti.qPochhammer q q k *
          (TauCeti.qPochhammer 0 q k * TauCeti.qPochhammer 0 q k)) * (e / a) ^ k) =
        TauCeti.qPochhammerInf e q / TauCeti.qPochhammerInf (e / a) q := by
      have h := QCalculus.tsum_qBinomial a hq hea
      rw [show a * (e / a) = e by field_simp [ha]] at h
      rw [← h]
      refine tsum_congr fun k ↦ by simp
    rw [hts]
    have hne_e := TauCeti.qPochhammerInf_ne_zero hq he
    have hne_ea := TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq hea
    field_simp [hne_e, hne_ea]
  · set x : ℂ := d * e / (a * b * c)
    set y : ℂ := e / a
    have hrel : b * c * x = d * y := by dsimp only [x, y]; field_simp [ha, hb, hc]
    have hay : a * y = e := mul_div_cancel₀ e ha
    have hax : a * x = d * e / (b * c) := by dsimp only [x]; field_simp [ha, hb, hc]
    have hcore := sears_3phi2_mul_qPochhammerInf (a := a) hq hb hc hd0 hde hea hrel hd
    rw [hay, hax] at hcore
    have hne_e := TauCeti.qPochhammerInf_ne_zero hq he
    have hne_debc := TauCeti.qPochhammerInf_ne_zero hq hdebc
    have hne_x := TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq hde
    have hdiv := congrArg (· / (TauCeti.qPochhammerInf x q * TauCeti.qPochhammerInf e q)) hcore
    rw [QCalculus.phi32_eq_tsum, QCalculus.phi32_eq_tsum]
    have hL : TauCeti.qPochhammerInf x q *
        (∑' n : ℕ, TauCeti.qPochhammer a q n * TauCeti.qPochhammer b q n *
          TauCeti.qPochhammer c q n * TauCeti.qPochhammerInf (e * q ^ n) q /
          (TauCeti.qPochhammer q q n * TauCeti.qPochhammer d q n) * x ^ n) /
        (TauCeti.qPochhammerInf x q * TauCeti.qPochhammerInf e q) =
        ∑' n : ℕ, TauCeti.qPochhammer a q n * TauCeti.qPochhammer b q n *
          TauCeti.qPochhammer c q n / (TauCeti.qPochhammer q q n *
            (TauCeti.qPochhammer d q n * TauCeti.qPochhammer e q n)) * x ^ n := by
      rw [mul_div_mul_left _ _ hne_x, ← tsum_div_const]
      refine tsum_congr fun n ↦ ?_
      calc TauCeti.qPochhammer a q n * TauCeti.qPochhammer b q n * TauCeti.qPochhammer c q n *
            TauCeti.qPochhammerInf (e * q ^ n) q /
            (TauCeti.qPochhammer q q n * TauCeti.qPochhammer d q n) * x ^ n /
            TauCeti.qPochhammerInf e q
          = TauCeti.qPochhammer a q n * TauCeti.qPochhammer b q n * TauCeti.qPochhammer c q n *
              (TauCeti.qPochhammerInf (e * q ^ n) q / TauCeti.qPochhammerInf e q) /
              (TauCeti.qPochhammer q q n * TauCeti.qPochhammer d q n) * x ^ n := by ring
        _ = _ := by rw [qPochhammerInf_mul_div_self hq hne_e n]; ring
    have hR : TauCeti.qPochhammerInf y q *
        (∑' k : ℕ, TauCeti.qPochhammer a q k * TauCeti.qPochhammer (d / b) q k *
          TauCeti.qPochhammer (d / c) q k *
          TauCeti.qPochhammerInf (d * e / (b * c) * q ^ k) q /
          (TauCeti.qPochhammer q q k * TauCeti.qPochhammer d q k) * y ^ k) /
        (TauCeti.qPochhammerInf x q * TauCeti.qPochhammerInf e q) =
        (TauCeti.qPochhammerInf y q * TauCeti.qPochhammerInf (d * e / (b * c)) q) /
          (TauCeti.qPochhammerInf e q * TauCeti.qPochhammerInf x q) *
          ∑' k : ℕ, TauCeti.qPochhammer a q k * TauCeti.qPochhammer (d / b) q k *
            TauCeti.qPochhammer (d / c) q k / (TauCeti.qPochhammer q q k *
              (TauCeti.qPochhammer d q k * TauCeti.qPochhammer (d * e / (b * c)) q k)) *
            y ^ k := by
      have hfactor : ∀ k : ℕ, TauCeti.qPochhammerInf (d * e / (b * c) * q ^ k) q =
          TauCeti.qPochhammerInf (d * e / (b * c)) q *
            (TauCeti.qPochhammer (d * e / (b * c)) q k)⁻¹ := fun k ↦ by
        rw [← qPochhammerInf_mul_div_self hq hne_debc k, mul_div_cancel₀ _ hne_debc]
      calc TauCeti.qPochhammerInf y q *
            (∑' k : ℕ, TauCeti.qPochhammer a q k * TauCeti.qPochhammer (d / b) q k *
              TauCeti.qPochhammer (d / c) q k *
              TauCeti.qPochhammerInf (d * e / (b * c) * q ^ k) q /
              (TauCeti.qPochhammer q q k * TauCeti.qPochhammer d q k) * y ^ k) /
            (TauCeti.qPochhammerInf x q * TauCeti.qPochhammerInf e q)
          = TauCeti.qPochhammerInf y q /
              (TauCeti.qPochhammerInf x q * TauCeti.qPochhammerInf e q) *
              (∑' k : ℕ, TauCeti.qPochhammerInf (d * e / (b * c)) q *
                (TauCeti.qPochhammer a q k * TauCeti.qPochhammer (d / b) q k *
                  TauCeti.qPochhammer (d / c) q k / (TauCeti.qPochhammer q q k *
                    (TauCeti.qPochhammer d q k * TauCeti.qPochhammer (d * e / (b * c)) q k)) *
                  y ^ k)) := by
            rw [mul_div_right_comm]
            congr 1; refine tsum_congr fun k ↦ by rw [hfactor k]; ring
        _ = _ := by rw [tsum_mul_left]; ring
    exact hL.symm.trans (hdiv.trans hR)

private lemma qPochhammer_inv_mul_pow {τ q : ℂ} (hτ : τ ≠ 0) (n : ℕ) :
    TauCeti.qPochhammer τ⁻¹ q n * τ ^ n = ∏ j ∈ Finset.range n, (τ - q ^ j) := by
  have hpow : τ ^ n = ∏ _ ∈ Finset.range n, τ := by simp
  rw [TauCeti.qPochhammer_def, hpow, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  field_simp [hτ]

private lemma prod_sub_pow_zero (q : ℂ) (n : ℕ) :
    (∏ j ∈ Finset.range n, ((0 : ℂ) - q ^ j)) = (-1 : ℂ) ^ n * q ^ (Nat.choose n 2) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hch : (n + 1).choose 2 = n.choose 2 + n := by
      rw [Nat.choose_succ_succ' n 1, Nat.choose_one_right, add_comm]
    rw [Finset.prod_range_succ, ih, hch, pow_succ (-1 : ℂ) n, pow_add q]; ring

private lemma norm_prod_sub_pow_le {q : ℂ} (hq : ‖q‖ < 1) {r : ℝ} (hr : 0 < r) :
    ∃ C > (0 : ℝ), ∀ (τ : ℂ), ‖τ‖ ≤ r → ∀ n : ℕ,
      ‖∏ j ∈ Finset.range n, (τ - q ^ j)‖ ≤ C * (2 * r) ^ n := by
  obtain ⟨J, hJ⟩ := Filter.eventually_atTop.mp
    ((tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg q) hq).eventually (gt_mem_nhds hr))
  let M : ℝ := max 1 ((r + 1) / (2 * r))
  have hM1 : 1 ≤ M := le_max_left _ _
  refine ⟨M ^ J, by positivity, fun τ hτ n ↦ ?_⟩
  rw [norm_prod]
  have hle : ∀ j ∈ Finset.range n, ‖τ - q ^ j‖ ≤ (if j < J then M else 1) * (2 * r) := by
    intro j _
    have htri : ‖τ - q ^ j‖ ≤ r + ‖q‖ ^ j :=
      (norm_sub_le τ (q ^ j)).trans (by rw [norm_pow]; linarith)
    split_ifs with hj
    · have hq1 : ‖q‖ ^ j ≤ 1 := pow_le_one₀ (norm_nonneg q) hq.le
      have hMr : (r + 1) / (2 * r) ≤ M := le_max_right _ _
      calc ‖τ - q ^ j‖ ≤ r + 1 := by linarith
        _ = (r + 1) / (2 * r) * (2 * r) := by field_simp [hr.ne']
        _ ≤ M * (2 * r) := mul_le_mul_of_nonneg_right hMr (by linarith)
    · push Not at hj
      have hqj := (hJ j hj).le
      linarith
  calc (∏ j ∈ Finset.range n, ‖τ - q ^ j‖)
      ≤ ∏ j ∈ Finset.range n, ((if j < J then M else 1) * (2 * r)) :=
        Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) hle
    _ = (∏ j ∈ Finset.range n, if j < J then M else 1) * (2 * r) ^ n := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]
    _ ≤ M ^ J * (2 * r) ^ n := by
        refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg (by linarith) n)
        have hsub : ∏ j ∈ Finset.range n, (if j < J then M else 1) =
            ∏ j ∈ (Finset.range n).filter (· < J), M := by
          rw [Finset.prod_ite, Finset.prod_const_one, mul_one]
        rw [hsub, Finset.prod_const]
        have hcard : ((Finset.range n).filter (· < J)).card ≤ J := by
          calc ((Finset.range n).filter (· < J)).card
              ≤ (Finset.range J).card := Finset.card_le_card fun j hj ↦
                Finset.mem_range.mpr (Finset.mem_filter.mp hj).2
            _ = J := Finset.card_range J
        exact pow_le_pow_right₀ hM1 hcard

/-- Absolute summability of the confluent ${}_3\phi_2$ series for $\lVert q \rVert < 1$ and
arbitrary $b, c, d, e, w \in \mathbb{C}$ with nonvanishing denominator factors. -/
theorem summable_sears_3phi2_confluent {b c d e w q : ℂ} (hq : ‖q‖ < 1)
    (hd : ∀ k : ℕ, d * q ^ k ≠ 1) (he : ∀ k : ℕ, e * q ^ k ≠ 1) :
    Summable fun n : ℕ ↦
      (-1 : ℂ) ^ n * q ^ (Nat.choose n 2) *
        TauCeti.qPochhammer b q n * TauCeti.qPochhammer c q n * w ^ n /
          (TauCeti.qPochhammer q q n * TauCeti.qPochhammer d q n *
            TauCeti.qPochhammer e q n) := by
  have hne_d := TauCeti.qPochhammerInf_ne_zero hq hd
  have hne_e := TauCeti.qPochhammerInf_ne_zero hq he
  let C : ℝ := Real.exp (‖b‖ / (1 - ‖q‖)) * Real.exp (‖c‖ / (1 - ‖q‖)) *
    ((1 + ‖d‖) * Real.exp (‖d‖ / (1 - ‖q‖)) / ‖TauCeti.qPochhammerInf d q‖) *
    ((1 + ‖e‖) * Real.exp (‖e‖ / (1 - ‖q‖)) / ‖TauCeti.qPochhammerInf e q‖)
  refine Summable.of_norm_bounded
    ((QCalculus.summable_norm_euler_qPochhammerInf hq w).mul_left C) fun n ↦ ?_
  have hrew : (-1 : ℂ) ^ n * q ^ (Nat.choose n 2) *
      TauCeti.qPochhammer b q n * TauCeti.qPochhammer c q n * w ^ n /
        (TauCeti.qPochhammer q q n * TauCeti.qPochhammer d q n *
          TauCeti.qPochhammer e q n) =
      (TauCeti.qPochhammer b q n * TauCeti.qPochhammer c q n *
        (TauCeti.qPochhammer d q n)⁻¹ * (TauCeti.qPochhammer e q n)⁻¹) *
      ((-1 : ℂ) ^ n * q ^ (Nat.choose n 2) * w ^ n / TauCeti.qPochhammer q q n) := by ring
  rw [hrew, norm_mul, norm_mul, norm_mul, norm_mul]
  have h1 := QCalculus.norm_qPochhammer_le_exp b hq n
  have h2 := QCalculus.norm_qPochhammer_le_exp c hq n
  have h3 := norm_inv_qPochhammer_le hq hne_d n
  have h4 := norm_inv_qPochhammer_le hq hne_e n
  dsimp only [C]; gcongr

/-- Confluent limit of Sears--Hall's ${}_3\phi_2$ transformation (used in Theorem `\ref{th:VOA-1}`,
`main.tex:849--855, 868--874`), valid for all $b, c, d, e \in \mathbb{C}$ with
$\lVert q \rVert < 1$, $b, c \ne 0$, and nonvanishing denominator factors. -/
theorem sears_3phi2_confluent {b c d e q : ℂ} (hq : ‖q‖ < 1)
    (hb : b ≠ 0) (hc : c ≠ 0)
    (hd : ∀ k : ℕ, d * q ^ k ≠ 1) (he : ∀ k : ℕ, e * q ^ k ≠ 1)
    (hdebc : ∀ k : ℕ, d * e / (b * c) * q ^ k ≠ 1) :
    (∑' n : ℕ, (-1 : ℂ) ^ n * q ^ (Nat.choose n 2) *
        TauCeti.qPochhammer b q n * TauCeti.qPochhammer c q n * (d * e / (b * c)) ^ n /
          (TauCeti.qPochhammer q q n * TauCeti.qPochhammer d q n *
            TauCeti.qPochhammer e q n)) =
      (TauCeti.qPochhammerInf (d * e / (b * c)) q / TauCeti.qPochhammerInf e q) *
        ∑' n : ℕ, (-1 : ℂ) ^ n * q ^ (Nat.choose n 2) *
          TauCeti.qPochhammer (d / b) q n * TauCeti.qPochhammer (d / c) q n * e ^ n /
            (TauCeti.qPochhammer q q n * TauCeti.qPochhammer d q n *
              TauCeti.qPochhammer (d * e / (b * c)) q n) := by
  by_cases hd0 : d = 0
  · subst hd0
    simp only [zero_mul, zero_div, TauCeti.qPochhammerInf_zero_left]
    rw [tsum_eq_single 0]
    · simp only [pow_zero, Nat.choose_zero_succ, TauCeti.qPochhammer_zero, mul_one, div_one]
      have hts : (∑' n : ℕ, (-1 : ℂ) ^ n * q ^ (Nat.choose n 2) *
          TauCeti.qPochhammer 0 q n * TauCeti.qPochhammer 0 q n * e ^ n /
            (TauCeti.qPochhammer q q n * TauCeti.qPochhammer 0 q n *
              TauCeti.qPochhammer 0 q n)) = TauCeti.qPochhammerInf e q := by
        rw [← QCalculus.tsum_euler_qPochhammerInf hq e]
        refine tsum_congr fun n ↦ by simp
      rw [hts, one_div_mul_cancel (TauCeti.qPochhammerInf_ne_zero hq he)]
    · intro n hn; rw [zero_pow hn, mul_zero, zero_div]
  · set w : ℂ := d * e / (b * c)
    have hne_q := TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq hq
    have hne_d := TauCeti.qPochhammerInf_ne_zero hq hd
    have hne_e := TauCeti.qPochhammerInf_ne_zero hq he
    have hne_w := TauCeti.qPochhammerInf_ne_zero hq hdebc
    let r : ℝ := 1 / (4 * (1 + ‖w‖ + ‖e‖))
    have hr : 0 < r := by dsimp only [r]; positivity
    have h2rw : 2 * r * ‖w‖ ≤ 1 / 2 := by
      dsimp only [r]
      have hden : (0 : ℝ) < 1 + ‖w‖ + ‖e‖ := by positivity
      have hle : ‖w‖ ≤ 1 + ‖w‖ + ‖e‖ := by linarith [norm_nonneg e]
      calc 2 * (1 / (4 * (1 + ‖w‖ + ‖e‖))) * ‖w‖
          = (1 / 2) * (‖w‖ / (1 + ‖w‖ + ‖e‖)) := by field_simp; ring
        _ ≤ (1 / 2) * 1 := mul_le_mul_of_nonneg_left ((div_le_one hden).mpr hle) (by norm_num)
        _ = 1 / 2 := mul_one _
    have h2re : 2 * r * ‖e‖ ≤ 1 / 2 := by
      dsimp only [r]
      have hden : (0 : ℝ) < 1 + ‖w‖ + ‖e‖ := by positivity
      have hle : ‖e‖ ≤ 1 + ‖w‖ + ‖e‖ := by linarith [norm_nonneg w]
      calc 2 * (1 / (4 * (1 + ‖w‖ + ‖e‖))) * ‖e‖
          = (1 / 2) * (‖e‖ / (1 + ‖w‖ + ‖e‖)) := by field_simp; ring
        _ ≤ (1 / 2) * 1 := mul_le_mul_of_nonneg_left ((div_le_one hden).mpr hle) (by norm_num)
        _ = 1 / 2 := mul_one _
    obtain ⟨C₀, hC₀_pos, hC₀⟩ := norm_prod_sub_pow_le hq hr
    let τ : ℕ → ℂ := fun m ↦ (r : ℂ) / ((m : ℂ) + 1)
    have hτ_ne : ∀ m : ℕ, τ m ≠ 0 := fun m ↦ by
      dsimp only [τ]
      refine div_ne_zero (Complex.ofReal_ne_zero.mpr hr.ne') ?_
      exact_mod_cast (show (m : ℝ) + 1 ≠ 0 by positivity)
    have hτ_le : ∀ m : ℕ, ‖τ m‖ ≤ r := fun m ↦ by
      dsimp only [τ]
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hr.le,
        show ((m : ℂ) + 1) = (((m : ℝ) + 1 : ℝ) : ℂ) by push_cast; rfl,
        Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      exact div_le_self hr.le (by linarith [Nat.cast_nonneg (α := ℝ) m])
    have hτ_tend : Filter.Tendsto τ Filter.atTop (nhds 0) := by
      have hnat : Filter.Tendsto (fun m : ℕ ↦ ((m : ℝ) + 1)⁻¹) Filter.atTop (nhds 0) :=
        tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
      have hrew : (fun m : ℕ ↦ ‖τ m‖) = fun m : ℕ ↦ r * ((m : ℝ) + 1)⁻¹ := by
        funext m; dsimp only [τ]
        rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hr.le,
          show ((m : ℂ) + 1) = (((m : ℝ) + 1 : ℝ) : ℂ) by push_cast; rfl,
          Complex.norm_real, Real.norm_of_nonneg (by positivity), div_eq_mul_inv]
      rw [hrew]; simpa using hnat.const_mul r
    let FL : ℕ → ℕ → ℂ := fun m n ↦
      (∏ j ∈ Finset.range n, (τ m - q ^ j)) * TauCeti.qPochhammer b q n *
        TauCeti.qPochhammer c q n * TauCeti.qPochhammerInf (e * q ^ n) q /
          (TauCeti.qPochhammer q q n * TauCeti.qPochhammer d q n) * w ^ n
    let FR : ℕ → ℕ → ℂ := fun m k ↦
      (∏ j ∈ Finset.range k, (τ m - q ^ j)) * TauCeti.qPochhammer (d / b) q k *
        TauCeti.qPochhammer (d / c) q k * TauCeti.qPochhammerInf (w * q ^ k) q /
          (TauCeti.qPochhammer q q k * TauCeti.qPochhammer d q k) * e ^ k
    have hseq_eq : ∀ m : ℕ,
        TauCeti.qPochhammerInf (τ m * w) q * (∑' n : ℕ, FL m n) =
          TauCeti.qPochhammerInf (τ m * e) q * (∑' k : ℕ, FR m k) := fun m ↦ by
      have hxw : ‖τ m * w‖ < 1 := by
        rw [norm_mul]; linarith [mul_le_mul_of_nonneg_right (hτ_le m) (norm_nonneg w)]
      have hye : ‖τ m * e‖ < 1 := by
        rw [norm_mul]; linarith [mul_le_mul_of_nonneg_right (hτ_le m) (norm_nonneg e)]
      have hrel : b * c * (τ m * w) = d * (τ m * e) := by
        dsimp only [w]; field_simp [hb, hc]
      have hcore := sears_3phi2_mul_qPochhammerInf (a := (τ m)⁻¹) hq hb hc hd0 hxw hye hrel hd
      rw [show (τ m)⁻¹ * (τ m * e) = e by field_simp [hτ_ne m],
        show (τ m)⁻¹ * (τ m * w) = w by field_simp [hτ_ne m]] at hcore
      have hL_congr : (∑' n : ℕ, FL m n) =
          ∑' n : ℕ, TauCeti.qPochhammer (τ m)⁻¹ q n * TauCeti.qPochhammer b q n *
            TauCeti.qPochhammer c q n * TauCeti.qPochhammerInf (e * q ^ n) q /
              (TauCeti.qPochhammer q q n * TauCeti.qPochhammer d q n) * (τ m * w) ^ n :=
        tsum_congr fun n ↦ by
          dsimp only [FL]; rw [mul_pow, ← qPochhammer_inv_mul_pow (hτ_ne m) n]; ring
      have hR_congr : (∑' k : ℕ, FR m k) =
          ∑' k : ℕ, TauCeti.qPochhammer (τ m)⁻¹ q k * TauCeti.qPochhammer (d / b) q k *
            TauCeti.qPochhammer (d / c) q k * TauCeti.qPochhammerInf (w * q ^ k) q /
              (TauCeti.qPochhammer q q k * TauCeti.qPochhammer d q k) * (τ m * e) ^ k :=
        tsum_congr fun k ↦ by
          dsimp only [FR]; rw [mul_pow, ← qPochhammer_inv_mul_pow (hτ_ne m) k]; ring
      rw [hL_congr, hR_congr]; exact hcore
    let Cq := (1 + ‖q‖) * Real.exp (‖q‖ / (1 - ‖q‖)) / ‖TauCeti.qPochhammerInf q q‖
    let Cd := (1 + ‖d‖) * Real.exp (‖d‖ / (1 - ‖q‖)) / ‖TauCeti.qPochhammerInf d q‖
    let CL : ℝ := C₀ * Real.exp (‖b‖ / (1 - ‖q‖)) * Real.exp (‖c‖ / (1 - ‖q‖)) *
      ((1 + ‖e‖) * Real.exp (‖e‖ / (1 - ‖q‖))) * (Cq * Cd)
    let CR : ℝ := C₀ * Real.exp (‖d / b‖ / (1 - ‖q‖)) * Real.exp (‖d / c‖ / (1 - ‖q‖)) *
      ((1 + ‖w‖) * Real.exp (‖w‖ / (1 - ‖q‖))) * (Cq * Cd)
    have hlimL : Filter.Tendsto (fun m : ℕ ↦ ∑' n : ℕ, FL m n) Filter.atTop
        (nhds (∑' n : ℕ, (-1 : ℂ) ^ n * q ^ (Nat.choose n 2) *
          TauCeti.qPochhammer b q n * TauCeti.qPochhammer c q n *
          TauCeti.qPochhammerInf (e * q ^ n) q /
            (TauCeti.qPochhammer q q n * TauCeti.qPochhammer d q n) * w ^ n)) := by
      refine tendsto_tsum_of_dominated_convergence
        ((summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)).mul_left CL)
        (fun n ↦ ?_) (Filter.Eventually.of_forall fun m n ↦ ?_)
      · dsimp only [FL]
        have hprod : Filter.Tendsto (fun m : ℕ ↦ ∏ j ∈ Finset.range n, (τ m - q ^ j))
            Filter.atTop (nhds ((-1 : ℂ) ^ n * q ^ (Nat.choose n 2))) := by
          rw [← prod_sub_pow_zero q n]
          exact tendsto_finsetProd (Finset.range n) fun j _ ↦ hτ_tend.sub tendsto_const_nhds
        exact (((((hprod.mul_const _).mul_const _).mul_const _).div_const _).mul_const _)
      · dsimp only [FL]
        rw [div_eq_mul_inv, mul_inv, norm_mul, norm_mul, norm_mul, norm_mul, norm_mul, norm_mul,
          norm_pow]
        have h0 := hC₀ (τ m) (hτ_le m) n
        have h1 := QCalculus.norm_qPochhammer_le_exp b hq n
        have h2 := QCalculus.norm_qPochhammer_le_exp c hq n
        have h3 := norm_qPochhammerInf_mul_pow_le hq e n
        have h4 := norm_inv_qPochhammer_le hq hne_q n
        have h5 := norm_inv_qPochhammer_le hq hne_d n
        have h45 : ‖(TauCeti.qPochhammer q q n)⁻¹‖ * ‖(TauCeti.qPochhammer d q n)⁻¹‖ ≤ Cq * Cd :=
          mul_le_mul h4 h5 (norm_nonneg _) (by dsimp only [Cq]; positivity)
        have hpow : (2 * r) ^ n * ‖w‖ ^ n ≤ (1 / 2 : ℝ) ^ n := by
          rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) h2rw n
        calc ‖∏ j ∈ Finset.range n, (τ m - q ^ j)‖ * ‖TauCeti.qPochhammer b q n‖ *
              ‖TauCeti.qPochhammer c q n‖ * ‖TauCeti.qPochhammerInf (e * q ^ n) q‖ *
              (‖(TauCeti.qPochhammer q q n)⁻¹‖ * ‖(TauCeti.qPochhammer d q n)⁻¹‖) * ‖w‖ ^ n
            ≤ (C₀ * (2 * r) ^ n) * Real.exp (‖b‖ / (1 - ‖q‖)) * Real.exp (‖c‖ / (1 - ‖q‖)) *
              ((1 + ‖e‖) * Real.exp (‖e‖ / (1 - ‖q‖))) * (Cq * Cd) * ‖w‖ ^ n := by gcongr
          _ = CL * ((2 * r) ^ n * ‖w‖ ^ n) := by dsimp only [CL]; ring
          _ ≤ CL * (1 / 2 : ℝ) ^ n :=
            mul_le_mul_of_nonneg_left hpow (by dsimp only [CL, Cq, Cd]; positivity)
    have hlimR : Filter.Tendsto (fun m : ℕ ↦ ∑' k : ℕ, FR m k) Filter.atTop
        (nhds (∑' k : ℕ, (-1 : ℂ) ^ k * q ^ (Nat.choose k 2) *
          TauCeti.qPochhammer (d / b) q k * TauCeti.qPochhammer (d / c) q k *
          TauCeti.qPochhammerInf (w * q ^ k) q /
            (TauCeti.qPochhammer q q k * TauCeti.qPochhammer d q k) * e ^ k)) := by
      refine tendsto_tsum_of_dominated_convergence
        ((summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)).mul_left CR)
        (fun k ↦ ?_) (Filter.Eventually.of_forall fun m k ↦ ?_)
      · dsimp only [FR]
        have hprod : Filter.Tendsto (fun m : ℕ ↦ ∏ j ∈ Finset.range k, (τ m - q ^ j))
            Filter.atTop (nhds ((-1 : ℂ) ^ k * q ^ (Nat.choose k 2))) := by
          rw [← prod_sub_pow_zero q k]
          exact tendsto_finsetProd (Finset.range k) fun j _ ↦ hτ_tend.sub tendsto_const_nhds
        exact (((((hprod.mul_const _).mul_const _).mul_const _).div_const _).mul_const _)
      · dsimp only [FR]
        rw [div_eq_mul_inv, mul_inv, norm_mul, norm_mul, norm_mul, norm_mul, norm_mul, norm_mul,
          norm_pow]
        have h0 := hC₀ (τ m) (hτ_le m) k
        have h1 := QCalculus.norm_qPochhammer_le_exp (d / b) hq k
        have h2 := QCalculus.norm_qPochhammer_le_exp (d / c) hq k
        have h3 := norm_qPochhammerInf_mul_pow_le hq w k
        have h4 := norm_inv_qPochhammer_le hq hne_q k
        have h5 := norm_inv_qPochhammer_le hq hne_d k
        have h45 : ‖(TauCeti.qPochhammer q q k)⁻¹‖ * ‖(TauCeti.qPochhammer d q k)⁻¹‖ ≤ Cq * Cd :=
          mul_le_mul h4 h5 (norm_nonneg _) (by dsimp only [Cq]; positivity)
        have hpow : (2 * r) ^ k * ‖e‖ ^ k ≤ (1 / 2 : ℝ) ^ k := by
          rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) h2re k
        calc ‖∏ j ∈ Finset.range k, (τ m - q ^ j)‖ * ‖TauCeti.qPochhammer (d / b) q k‖ *
              ‖TauCeti.qPochhammer (d / c) q k‖ * ‖TauCeti.qPochhammerInf (w * q ^ k) q‖ *
              (‖(TauCeti.qPochhammer q q k)⁻¹‖ * ‖(TauCeti.qPochhammer d q k)⁻¹‖) * ‖e‖ ^ k
            ≤ (C₀ * (2 * r) ^ k) * Real.exp (‖d / b‖ / (1 - ‖q‖)) *
              Real.exp (‖d / c‖ / (1 - ‖q‖)) *
              ((1 + ‖w‖) * Real.exp (‖w‖ / (1 - ‖q‖))) * (Cq * Cd) * ‖e‖ ^ k := by gcongr
          _ = CR * ((2 * r) ^ k * ‖e‖ ^ k) := by dsimp only [CR]; ring
          _ ≤ CR * (1 / 2 : ℝ) ^ k :=
            mul_le_mul_of_nonneg_left hpow (by dsimp only [CR, Cq, Cd]; positivity)
    have hpreL : Filter.Tendsto (fun m : ℕ ↦ TauCeti.qPochhammerInf (τ m * w) q)
        Filter.atTop (nhds 1) :=
      TauCeti.tendsto_qPochhammerInf_of_tendsto_zero hq (by simpa using hτ_tend.mul_const w)
    have hpreR : Filter.Tendsto (fun m : ℕ ↦ TauCeti.qPochhammerInf (τ m * e) q)
        Filter.atTop (nhds 1) :=
      TauCeti.tendsto_qPochhammerInf_of_tendsto_zero hq (by simpa using hτ_tend.mul_const e)
    have heq_lim :
        (∑' n : ℕ, (-1 : ℂ) ^ n * q ^ (Nat.choose n 2) *
          TauCeti.qPochhammer b q n * TauCeti.qPochhammer c q n *
          TauCeti.qPochhammerInf (e * q ^ n) q /
            (TauCeti.qPochhammer q q n * TauCeti.qPochhammer d q n) * w ^ n) =
        ∑' k : ℕ, (-1 : ℂ) ^ k * q ^ (Nat.choose k 2) *
          TauCeti.qPochhammer (d / b) q k * TauCeti.qPochhammer (d / c) q k *
          TauCeti.qPochhammerInf (w * q ^ k) q /
            (TauCeti.qPochhammer q q k * TauCeti.qPochhammer d q k) * e ^ k := by
      have h1 := hpreL.mul hlimL
      have h2 := (hpreR.mul hlimR).congr fun m ↦ (hseq_eq m).symm
      rw [one_mul] at h1 h2
      exact tendsto_nhds_unique h1 h2
    have hdiv := congrArg (· / TauCeti.qPochhammerInf e q) heq_lim
    rw [← tsum_div_const] at hdiv
    have hL_final :
        (∑' n : ℕ, (-1 : ℂ) ^ n * q ^ (Nat.choose n 2) *
          TauCeti.qPochhammer b q n * TauCeti.qPochhammer c q n *
          TauCeti.qPochhammerInf (e * q ^ n) q /
            (TauCeti.qPochhammer q q n * TauCeti.qPochhammer d q n) * w ^ n /
          TauCeti.qPochhammerInf e q) =
        ∑' n : ℕ, (-1 : ℂ) ^ n * q ^ (Nat.choose n 2) *
          TauCeti.qPochhammer b q n * TauCeti.qPochhammer c q n * w ^ n /
            (TauCeti.qPochhammer q q n * TauCeti.qPochhammer d q n *
              TauCeti.qPochhammer e q n) := by
      refine tsum_congr fun n ↦ ?_
      calc (-1 : ℂ) ^ n * q ^ (Nat.choose n 2) * TauCeti.qPochhammer b q n *
            TauCeti.qPochhammer c q n * TauCeti.qPochhammerInf (e * q ^ n) q /
            (TauCeti.qPochhammer q q n * TauCeti.qPochhammer d q n) * w ^ n /
            TauCeti.qPochhammerInf e q
          = (-1 : ℂ) ^ n * q ^ (Nat.choose n 2) * TauCeti.qPochhammer b q n *
              TauCeti.qPochhammer c q n * w ^ n *
              (TauCeti.qPochhammerInf (e * q ^ n) q / TauCeti.qPochhammerInf e q) /
              (TauCeti.qPochhammer q q n * TauCeti.qPochhammer d q n) := by ring
        _ = _ := by rw [qPochhammerInf_mul_div_self hq hne_e n]; ring
    have hR_final :
        (∑' k : ℕ, (-1 : ℂ) ^ k * q ^ (Nat.choose k 2) *
          TauCeti.qPochhammer (d / b) q k * TauCeti.qPochhammer (d / c) q k *
          TauCeti.qPochhammerInf (w * q ^ k) q /
            (TauCeti.qPochhammer q q k * TauCeti.qPochhammer d q k) * e ^ k) /
          TauCeti.qPochhammerInf e q =
        (TauCeti.qPochhammerInf w q / TauCeti.qPochhammerInf e q) *
          ∑' k : ℕ, (-1 : ℂ) ^ k * q ^ (Nat.choose k 2) *
            TauCeti.qPochhammer (d / b) q k * TauCeti.qPochhammer (d / c) q k * e ^ k /
              (TauCeti.qPochhammer q q k * TauCeti.qPochhammer d q k *
                TauCeti.qPochhammer w q k) := by
      rw [← tsum_mul_left, ← tsum_div_const]
      refine tsum_congr fun k ↦ ?_
      have hfac : TauCeti.qPochhammerInf (w * q ^ k) q =
          TauCeti.qPochhammerInf w q * (TauCeti.qPochhammer w q k)⁻¹ := by
        rw [← qPochhammerInf_mul_div_self hq hne_w k, mul_div_cancel₀ _ hne_w]
      rw [hfac]; ring
    exact hL_final.symm.trans (hdiv.trans hR_final)

end SearsHall


end Papers.arxiv_2403_03464
