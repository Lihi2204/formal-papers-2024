module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Håkan Andréasson, Markus Kunze, Gerhard
   Rein, "Steady states of the spherically symmetric Vlasov-Poisson system as fixed points of a
   mass-preserving algorithm", arXiv:2412.01544 (arXiv:2412.01544v1),
   https://arxiv.org/abs/2412.01544. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_01544.Potential
public import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Basic.Real.ConjExponents
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import Mathlib.Topology.MetricSpace.Equicontinuity
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Continuity and Compactness of the Gravitational Potential Operator (`p > 3/2`)

This module formalizes the continuity and compactness of the gravitational potential operator
`L^p(B) → C(closedBall 0 1, ℝ)` for `p > 3/2` in Section 3 of Håkan Andréasson, Markus Kunze,
and Gerhard Rein, *Steady states of the spherically symmetric Vlasov-Poisson system as fixed
points of a mass-preserving algorithm* (`arXiv:2412.01544v1`), under standard Lean axioms:

1. Uniform `L^p(B)` supremum and Hölder modulus bounds (`norm_gravPotential_extendZeroLp_le`,
   `abs_gravPotential_extendZeroLp_sub_le`).
2. Global continuity of `gravPotential (extendZeroLp ρ)` on `ℝ³` and continuity of
   `potentialContinuousMap : L^p(B) → C(closedBall 0 1, ℝ)` (`continuous_potentialContinuousMap`).
3. Relative compactness of the image of any `L^p`-bounded subset `S ⊆ L^p(B)` in
   `C(closedBall 0 1, ℝ)` via Arzelà–Ascoli (`isCompact_closure_potentialContinuousMap_image`).

## Main declarations

* `Papers.«arxiv-2412.01544».norm_gravPotential_extendZeroLp_le`,
  `abs_gravPotential_extendZeroLp_sub_le`, `continuous_gravPotential_extendZeroLp`
* `Papers.«arxiv-2412.01544».potentialContinuousMap`, `continuous_potentialContinuousMap`,
  `isCompact_closure_potentialContinuousMap_image`

## Source correspondence

* `main.tex` (`arXiv:2412.01544v1`):
  * Section 3 (`\label{sect_T}`, lines 242–245): continuity and compactness of
    `D ∋ ρ ↦ U_ρ ∈ C(closedBall 0 1)` for `p > 3/2`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2412_01544

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-! ### 1. Uniform `L^p(B)` Bounds and Hölder Regularity (`p > 3/2`) -/

section HolderRegularity

/-- Scalar inverse Hölder inequality: for `a, b > 0` and `0 < α ≤ 1`,
`|a⁻¹ - b⁻¹| ≤ |a - b| ^ α * (a ^ (-1 - α) + b ^ (-1 - α))`. -/
private theorem abs_inv_sub_inv_le_rpow {a b α : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hα0 : 0 < α) (hα1 : α ≤ 1) :
    |a⁻¹ - b⁻¹| ≤ |a - b| ^ α * (a ^ (-1 - α) + b ^ (-1 - α)) := by
  have hab : |a⁻¹ - b⁻¹| = |b - a| / (a * b) := by
    rw [inv_sub_inv ha.ne' hb.ne', abs_div, abs_of_pos (mul_pos ha hb)]
  rw [hab, abs_sub_comm b a]
  have h1mα : 0 ≤ 1 - α := by linarith
  have hsplit : |a - b| = |a - b| ^ α * |a - b| ^ (1 - α) := by
    by_cases h0 : |a - b| = 0
    · simp [h0, hα0.ne']
    · rw [← Real.rpow_add (lt_of_le_of_ne (abs_nonneg _) (Ne.symm h0)), add_sub_cancel,
        Real.rpow_one]
  conv_lhs => rw [hsplit, mul_div_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg (abs_nonneg _) _)
  rcases le_total a b with hle | hge
  · have hdiff : |a - b| ≤ b := by
      rw [abs_of_nonpos (sub_nonpos.mpr hle)]; linarith
    have hpow : |a - b| ^ (1 - α) ≤ b ^ (1 - α) :=
      Real.rpow_le_rpow (abs_nonneg _) hdiff h1mα
    have hb_neg : b ^ (-α) ≤ a ^ (-α) :=
      Real.rpow_le_rpow_of_nonpos ha hle (by linarith)
    calc |a - b| ^ (1 - α) / (a * b)
        ≤ b ^ (1 - α) / (a * b) := div_le_div_of_nonneg_right hpow (mul_pos ha hb).le
      _ = a⁻¹ * b ^ (-α) := by
          have : b ^ (1 - α) = b * b ^ (-α) := by
            rw [sub_eq_add_neg, Real.rpow_add hb, Real.rpow_one]
          rw [this]
          field_simp [ha.ne', hb.ne']
      _ ≤ a⁻¹ * a ^ (-α) := mul_le_mul_of_nonneg_left hb_neg (inv_nonneg.mpr ha.le)
      _ = a ^ (-1 - α) := by
          rw [sub_eq_add_neg, Real.rpow_add ha, Real.rpow_neg_one]
      _ ≤ a ^ (-1 - α) + b ^ (-1 - α) :=
          le_add_of_nonneg_right (Real.rpow_nonneg hb.le _)
  · have hdiff : |a - b| ≤ a := by
      rw [abs_of_nonneg (sub_nonneg.mpr hge)]; linarith
    have hpow : |a - b| ^ (1 - α) ≤ a ^ (1 - α) :=
      Real.rpow_le_rpow (abs_nonneg _) hdiff h1mα
    have ha_neg : a ^ (-α) ≤ b ^ (-α) :=
      Real.rpow_le_rpow_of_nonpos hb hge (by linarith)
    calc |a - b| ^ (1 - α) / (a * b)
        ≤ a ^ (1 - α) / (a * b) := div_le_div_of_nonneg_right hpow (mul_pos ha hb).le
      _ = b⁻¹ * a ^ (-α) := by
          have : a ^ (1 - α) = a * a ^ (-α) := by
            rw [sub_eq_add_neg, Real.rpow_add ha, Real.rpow_one]
          rw [this]
          field_simp [ha.ne', hb.ne']
      _ ≤ b⁻¹ * b ^ (-α) := mul_le_mul_of_nonneg_left ha_neg (inv_nonneg.mpr hb.le)
      _ = b ^ (-1 - α) := by
          rw [sub_eq_add_neg, Real.rpow_add hb, Real.rpow_neg_one]
      _ ≤ a ^ (-1 - α) + b ^ (-1 - α) :=
          le_add_of_nonneg_left (Real.rpow_nonneg ha.le _)

private theorem one_le_of_three_halves_lt {p : ℝ≥0∞} (hp : (3 / 2 : ℝ≥0∞) < p) :
    (1 : ℝ≥0∞) ≤ p := by
  have h1 : (1 : ℝ≥0∞) ≤ 3 / 2 := by
    rw [ENNReal.le_div_iff_mul_le (Or.inl (by norm_num)) (Or.inl (by norm_num))]
    norm_num
  exact h1.trans hp.le

private theorem conjExponent_lt_three_of_three_halves_lt {p : ℝ≥0∞}
    (hp : (3 / 2 : ℝ≥0∞) < p) :
    p.HolderConjugate p.conjExponent ∧ 1 ≤ p.conjExponent ∧ p.conjExponent < 3 := by
  have hp_ge1 : (1 : ℝ≥0∞) ≤ p := one_le_of_three_halves_lt hp
  have hpq : p.HolderConjugate p.conjExponent := ENNReal.HolderConjugate.conjExponent hp_ge1
  refine ⟨hpq, hpq.symm.one_le, ?_⟩
  by_contra hge
  have h3le : (3 : ℝ≥0∞) ≤ p.conjExponent := not_lt.mp hge
  have hq_inv : (p.conjExponent)⁻¹ ≤ (3 : ℝ≥0∞)⁻¹ := ENNReal.inv_le_inv.mpr h3le
  have hp_inv : p⁻¹ < (3 / 2 : ℝ≥0∞)⁻¹ := ENNReal.inv_lt_inv.mpr hp
  have h32_inv : (3 / 2 : ℝ≥0∞)⁻¹ = 2 / 3 :=
    ENNReal.inv_div (Or.inl (by norm_num)) (Or.inl (by norm_num))
  rw [h32_inv] at hp_inv
  have hsum := hpq.inv_add_inv_eq_one
  have hlt1 : p⁻¹ + (p.conjExponent)⁻¹ < 2 / 3 + (3 : ℝ≥0∞)⁻¹ :=
    ENNReal.add_lt_add_of_lt_of_le (ENNReal.inv_ne_top.mpr hpq.symm.ne_zero) hp_inv hq_inv
  rw [hsum] at hlt1
  have h23 : (2 / 3 : ℝ≥0∞) + (3 : ℝ≥0∞)⁻¹ = 1 := by
    rw [div_eq_mul_inv]
    have hmul : (2 : ℝ≥0∞) * (3 : ℝ≥0∞)⁻¹ + 1 * (3 : ℝ≥0∞)⁻¹ = (2 + 1) * (3 : ℝ≥0∞)⁻¹ :=
      (add_mul _ _ _).symm
    simpa using (hmul.trans (by norm_num; exact ENNReal.mul_inv_cancel (by norm_num) (by norm_num)))
  exact lt_irrefl (1 : ℝ≥0∞) (h23 ▸ hlt1)

private theorem eLpNorm_mul_le_holder {p q : ℝ≥0∞} [hpq : p.HolderConjugate q]
    {μ : Measure E3} (f g : E3 → ℝ) :
    eLpNorm (fun y ↦ f y * g y) 1 μ ≤ eLpNorm f p μ * eLpNorm g q μ := by
  simpa only [ENNReal.coe_one, one_mul] using
    (MeasureTheory.eLpNorm_le_eLpNorm_mul_eLpNorm_of_pos (μ := μ) (f := f) (g := g)
      (p := p) (q := q) (r := 1) (· * ·) 1 continuous_mul
      (ae_of_all _ fun _ ↦ by simp) zero_lt_one)

private theorem eLpNorm_coeFn_eq_ofReal_norm {p : ℝ≥0∞} {μ : Measure E3}
    (ρ : Lp ℝ p μ) :
    eLpNorm (ρ : E3 → ℝ) p μ = ENNReal.ofReal ‖ρ‖ := by
  rw [Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top ρ)]

/-- Uniform `L^r(ball 0 1)` bound on `y ↦ ‖x - y‖ ^ (-γ)` for `0 ≤ γ`, `0 < r`, and `γ * r < 3`. -/
private theorem eLpNorm_rpow_norm_sub_ball_le {γ r : ℝ} (hγ : 0 ≤ γ) (hr : 0 < r)
    (hγr : γ * r < 3) :
    ∃ C : ℝ≥0, ∀ x : E3,
      eLpNorm (fun y : E3 ↦ ‖x - y‖ ^ (-γ)) (ENNReal.ofReal r)
        (volume.restrict (ball (0 : E3) 1)) ≤ C := by
  have h1m : -1 < 2 - γ * r := by linarith
  have hint_Ioo : IntegrableOn (fun s : ℝ ↦ s ^ (2 - γ * r)) (Set.Ioo 0 1) volume :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp
      (intervalIntegral.intervalIntegrable_rpow' h1m)
  have hrad_int : IntegrableOn (fun z : E3 ↦ ‖z‖ ^ (-(γ * r))) (ball (0 : E3) 1) volume := by
    refine (integrableOn_ball_radial_iff (φ := fun s : ℝ ↦ s ^ (-(γ * r))) (R := 1)).mpr ?_
    refine hint_Ioo.congr_fun (fun s hs ↦ ?_) measurableSet_Ioo
    have hs0 : 0 < s := hs.1
    dsimp only
    rw [← Real.rpow_natCast s 2, ← Real.rpow_add hs0]
    ring_nf
  set I0 : ℝ≥0∞ :=
    ENNReal.ofReal (∫ z in ball (0 : E3) 1, ‖z‖ ^ (-(γ * r))) + volume (ball (0 : E3) 1)
  have hI0_lt : I0 < ⊤ :=
    ENNReal.add_lt_top.mpr ⟨ENNReal.ofReal_lt_top, measure_ball_lt_top⟩
  refine ⟨(I0 ^ (1 / r)).toNNReal, fun x ↦ ?_⟩
  have hmeas : AEStronglyMeasurable (fun y : E3 ↦ ‖x - y‖ ^ (-γ))
      (volume.restrict (ball (0 : E3) 1)) :=
    ((measurable_const.sub measurable_id).norm.pow_const (-γ)).aestronglyMeasurable
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hr).ne'
      ENNReal.ofReal_ne_top hmeas,
    ENNReal.toReal_ofReal hr.le, ENNReal.coe_toNNReal (ENNReal.rpow_lt_top_of_nonneg
      (one_div_nonneg.mpr hr.le) hI0_lt.ne).ne]
  refine ENNReal.rpow_le_rpow ?_ (one_div_nonneg.mpr hr.le)
  have hrew : (fun y : E3 ↦ (‖‖x - y‖ ^ (-γ)‖ₑ) ^ r) =
      fun y : E3 ↦ ENNReal.ofReal (‖x - y‖ ^ (-(γ * r))) := by
    ext y
    rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _),
      ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _) hr.le,
      ← Real.rpow_mul (norm_nonneg _)]
    ring_nf
  simp_rw [hrew]
  have hcov : ball (0 : E3) 1 ⊆ ball x 1 ∪ (ball (0 : E3) 1 \ ball x 1) := by
    intro y hy
    by_cases hbx : y ∈ ball x 1
    · exact Or.inl hbx
    · exact Or.inr ⟨hy, hbx⟩
  calc ∫⁻ y in ball (0 : E3) 1, ENNReal.ofReal (‖x - y‖ ^ (-(γ * r)))
      ≤ ∫⁻ y in ball x 1 ∪ (ball (0 : E3) 1 \ ball x 1),
          ENNReal.ofReal (‖x - y‖ ^ (-(γ * r))) := lintegral_mono_set hcov
    _ ≤ (∫⁻ y in ball x 1, ENNReal.ofReal (‖x - y‖ ^ (-(γ * r)))) +
          ∫⁻ y in ball (0 : E3) 1 \ ball x 1, ENNReal.ofReal (‖x - y‖ ^ (-(γ * r))) :=
        lintegral_union_le _ _ _
    _ ≤ ENNReal.ofReal (∫ z in ball (0 : E3) 1, ‖z‖ ^ (-(γ * r))) + volume (ball (0 : E3) 1) := by
        refine add_le_add ?_ ?_
        · have hmp : MeasurePreserving (fun y : E3 ↦ y - x) volume volume :=
            measurePreserving_sub_right volume x
          have hpre : (fun y : E3 ↦ y - x) ⁻¹' ball (0 : E3) 1 = ball x 1 := by
            ext y; simp [dist_eq_norm]
          have hf_meas : Measurable (fun z : E3 ↦ ENNReal.ofReal (‖z‖ ^ (-(γ * r)))) :=
            (measurable_norm.pow_const _).ennreal_ofReal
          have hg_meas : Measurable (fun y : E3 ↦ y - x) := measurable_id.sub measurable_const
          have htrans : (∫⁻ y in ball x 1, ENNReal.ofReal (‖x - y‖ ^ (-(γ * r)))) =
              ∫⁻ z in ball (0 : E3) 1, ENNReal.ofReal (‖z‖ ^ (-(γ * r))) := by
            have hsymm : (fun y : E3 ↦ ENNReal.ofReal (‖x - y‖ ^ (-(γ * r)))) =
                fun y : E3 ↦ (fun z : E3 ↦ ENNReal.ofReal (‖z‖ ^ (-(γ * r)))) (y - x) := by
              ext y; dsimp only; rw [norm_sub_rev x y]
            rw [hsymm, ← hpre, ← setLIntegral_map measurableSet_ball hf_meas hg_meas, hmp.map_eq]
          rw [htrans, ← ofReal_integral_eq_lintegral_ofReal hrad_int
            (ae_of_all _ fun z ↦ Real.rpow_nonneg (norm_nonneg _) _)]
        · calc ∫⁻ y in ball (0 : E3) 1 \ ball x 1, ENNReal.ofReal (‖x - y‖ ^ (-(γ * r)))
              ≤ ∫⁻ _ in ball (0 : E3) 1 \ ball x 1, (1 : ℝ≥0∞) := by
                refine setLIntegral_mono' (measurableSet_ball.diff measurableSet_ball) fun y hy ↦ ?_
                have h1le : 1 ≤ ‖x - y‖ := by
                  rw [norm_sub_rev x y]
                  exact not_lt.mp (by simpa [dist_eq_norm] using hy.2)
                have hle1 : ‖x - y‖ ^ (-(γ * r)) ≤ 1 :=
                  Real.rpow_le_one_of_one_le_of_nonpos h1le (by nlinarith)
                exact ENNReal.ofReal_le_one.mpr hle1
            _ = volume (ball (0 : E3) 1 \ ball x 1) := by simp
            _ ≤ volume (ball (0 : E3) 1) := measure_mono sdiff_subset

/-- Integrability of `y ↦ (ρ : E3 → ℝ) y * ‖x - y‖⁻¹` on `ball 0 1` for `ρ ∈ L^p(B)` (`3/2 < p`). -/
private theorem integrableOn_mul_inv_norm_sub_ball {p : ℝ≥0∞} (hp : (3 / 2 : ℝ≥0∞) < p)
    (ρ : Lp ℝ p (volume.restrict (ball (0 : E3) 1))) (x : E3) :
    IntegrableOn (fun y : E3 ↦ (ρ : E3 → ℝ) y * ‖x - y‖⁻¹) (ball (0 : E3) 1) volume := by
  obtain ⟨hpq, hq_ge1, hq_lt3⟩ := conjExponent_lt_three_of_three_halves_lt hp
  let q : ℝ≥0∞ := p.conjExponent
  have hq_ne_top : q ≠ ⊤ := (hq_lt3.trans (by simp : (3 : ℝ≥0∞) < ⊤)).ne
  have hq_pos : 0 < q.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le hq_ge1).ne' hq_ne_top
  have hq_real_lt3 : q.toReal < 3 := by
    simpa using ENNReal.toReal_strict_mono (by simp : (3 : ℝ≥0∞) ≠ ⊤) hq_lt3
  obtain ⟨Cq, hCq⟩ := eLpNorm_rpow_norm_sub_ball_le zero_le_one hq_pos (by linarith)
  have hprod_meas : AEStronglyMeasurable (fun y : E3 ↦ (ρ : E3 → ℝ) y * ‖x - y‖⁻¹)
      (volume.restrict (ball (0 : E3) 1)) := (Lp.aestronglyMeasurable ρ).mul (by fun_prop)
  refine ⟨hprod_meas, ?_⟩
  rw [hasFiniteIntegral_def, ← eLpNorm_one_eq_lintegral_eNorm hprod_meas]
  calc eLpNorm (fun y : E3 ↦ (ρ : E3 → ℝ) y * ‖x - y‖⁻¹) 1
        (volume.restrict (ball (0 : E3) 1))
      ≤ eLpNorm (ρ : E3 → ℝ) p (volume.restrict (ball (0 : E3) 1)) *
          eLpNorm (fun y : E3 ↦ ‖x - y‖⁻¹) q (volume.restrict (ball (0 : E3) 1)) :=
        eLpNorm_mul_le_holder (hpq := hpq) _ _
    _ < ⊤ := ENNReal.mul_lt_top (Lp.eLpNorm_lt_top ρ) (by
        have hfun : (fun y : E3 ↦ ‖x - y‖⁻¹) = fun y : E3 ↦ ‖x - y‖ ^ (-(1 : ℝ)) := by
          ext y; rw [Real.rpow_neg_one]
        rw [hfun, ← ENNReal.ofReal_toReal hq_ne_top]
        exact lt_of_le_of_lt (hCq x) ENNReal.coe_lt_top)

/-- Uniform bound on `|U_ρ(x)|` for `ρ ∈ L^p(B)` with `3/2 < p`. -/
theorem norm_gravPotential_extendZeroLp_le {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : (3 / 2 : ℝ≥0∞) < p) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (ρ : Lp ℝ p (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1)))
        (x : EuclideanSpace ℝ (Fin 3)),
        |gravPotential (extendZeroLp ρ) x| ≤ C * ‖ρ‖ := by
  obtain ⟨hpq, hq_ge1, hq_lt3⟩ := conjExponent_lt_three_of_three_halves_lt hp
  let q : ℝ≥0∞ := p.conjExponent
  have hq_ne_top : q ≠ ⊤ := (hq_lt3.trans (by simp : (3 : ℝ≥0∞) < ⊤)).ne
  have hq_pos : 0 < q.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le hq_ge1).ne' hq_ne_top
  have hq_real_lt3 : q.toReal < 3 := by
    simpa using ENNReal.toReal_strict_mono (by simp : (3 : ℝ≥0∞) ≠ ⊤) hq_lt3
  obtain ⟨Cq, hCq⟩ := eLpNorm_rpow_norm_sub_ball_le zero_le_one hq_pos (by linarith)
  refine ⟨Cq, Cq.coe_nonneg, fun ρ x ↦ ?_⟩
  rw [gravPotential_def, abs_neg]
  have hball_eq : (∫ y : E3, extendZeroLp ρ y / ‖x - y‖) =
      ∫ y in ball (0 : E3) 1, (ρ : E3 → ℝ) y * ‖x - y‖⁻¹ := by
    rw [← integral_indicator measurableSet_ball]
    congr 1
    ext y
    by_cases hy : y ∈ ball (0 : E3) 1
    · rw [extendZeroLp_of_mem_ball ρ hy, Set.indicator_of_mem hy, div_eq_mul_inv]
    · rw [extendZeroLp_of_notMem_ball ρ hy, zero_div, Set.indicator_of_notMem hy]
  rw [hball_eq]
  have hkernel_norm :
      eLpNorm (fun y : E3 ↦ ‖x - y‖⁻¹) q (volume.restrict (ball (0 : E3) 1)) ≤ Cq := by
    have hfun : (fun y : E3 ↦ ‖x - y‖⁻¹) = fun y : E3 ↦ ‖x - y‖ ^ (-(1 : ℝ)) := by
      ext y; rw [Real.rpow_neg_one]
    rw [hfun, ← ENNReal.ofReal_toReal hq_ne_top]
    exact hCq x
  have hint_prod := integrableOn_mul_inv_norm_sub_ball hp ρ x
  have hlint_le :
      (∫⁻ y in ball (0 : E3) 1, ‖(ρ : E3 → ℝ) y * ‖x - y‖⁻¹‖ₑ) ≤
        ENNReal.ofReal (Cq * ‖ρ‖) := by
    rw [← eLpNorm_one_eq_lintegral_eNorm hint_prod.aestronglyMeasurable]
    calc eLpNorm (fun y : E3 ↦ (ρ : E3 → ℝ) y * ‖x - y‖⁻¹) 1
          (volume.restrict (ball (0 : E3) 1))
        ≤ eLpNorm (ρ : E3 → ℝ) p (volume.restrict (ball (0 : E3) 1)) *
            eLpNorm (fun y : E3 ↦ ‖x - y‖⁻¹) q (volume.restrict (ball (0 : E3) 1)) :=
          eLpNorm_mul_le_holder (hpq := hpq) _ _
      _ ≤ ENNReal.ofReal ‖ρ‖ * (Cq : ℝ≥0∞) := by
          rw [eLpNorm_coeFn_eq_ofReal_norm ρ]
          exact mul_le_mul_right hkernel_norm _
      _ = ENNReal.ofReal (Cq * ‖ρ‖) := by
          rw [mul_comm, ENNReal.ofReal_mul Cq.coe_nonneg, ENNReal.ofReal_coe_nnreal]
  calc |∫ y in ball (0 : E3) 1, (ρ : E3 → ℝ) y * ‖x - y‖⁻¹|
      ≤ ∫ y in ball (0 : E3) 1, ‖(ρ : E3 → ℝ) y * ‖x - y‖⁻¹‖ := by
        rw [← Real.norm_eq_abs]; exact norm_integral_le_integral_norm _
    _ = (∫⁻ y in ball (0 : E3) 1, ‖(ρ : E3 → ℝ) y * ‖x - y‖⁻¹‖ₑ).toReal := by
        rw [integral_norm_eq_lintegral_eNorm hint_prod.aestronglyMeasurable]
    _ ≤ (ENNReal.ofReal (Cq * ‖ρ‖)).toReal :=
        ENNReal.toReal_mono ENNReal.ofReal_ne_top hlint_le
    _ = Cq * ‖ρ‖ := ENNReal.toReal_ofReal (mul_nonneg Cq.coe_nonneg (norm_nonneg ρ))

/-- Uniform Hölder modulus of continuity for `U_ρ` when `ρ ∈ L^p(B)` with `3/2 < p`. -/
theorem abs_gravPotential_extendZeroLp_sub_le {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : (3 / 2 : ℝ≥0∞) < p) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ α : ℝ, 0 < α ∧
      ∀ (ρ : Lp ℝ p (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1)))
        (x₁ x₂ : EuclideanSpace ℝ (Fin 3)),
        |gravPotential (extendZeroLp ρ) x₁ - gravPotential (extendZeroLp ρ) x₂| ≤
          C * ‖ρ‖ * ‖x₁ - x₂‖ ^ α := by
  obtain ⟨hpq, hq_ge1, hq_lt3⟩ := conjExponent_lt_three_of_three_halves_lt hp
  let q : ℝ≥0∞ := p.conjExponent
  have hq_ne_top : q ≠ ⊤ := (hq_lt3.trans (by simp : (3 : ℝ≥0∞) < ⊤)).ne
  have hq_pos : 0 < q.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le hq_ge1).ne' hq_ne_top
  have hq_ge1_real : 1 ≤ q.toReal := by
    simpa using ENNReal.toReal_mono hq_ne_top hq_ge1
  have hq_real_lt3 : q.toReal < 3 := by
    simpa using ENNReal.toReal_strict_mono (by simp : (3 : ℝ≥0∞) ≠ ⊤) hq_lt3
  let α : ℝ := (3 / q.toReal - 1) / 2
  have hα0 : 0 < α := by
    have : 1 < 3 / q.toReal := (one_lt_div hq_pos).mpr hq_real_lt3
    dsimp [α]; linarith
  have hα1 : α ≤ 1 := by
    have : 3 / q.toReal ≤ 3 := (div_le_iff₀ hq_pos).mpr (by linarith)
    dsimp [α]; linarith
  have hγq : (1 + α) * q.toReal < 3 := by
    have : (1 + α) * q.toReal = (3 + q.toReal) / 2 := by
      dsimp [α]; field_simp [hq_pos.ne']; ring
    linarith
  obtain ⟨Cα, hCα⟩ := eLpNorm_rpow_norm_sub_ball_le (by linarith) hq_pos hγq
  refine ⟨2 * Cα, by positivity, α, hα0, fun ρ x₁ x₂ ↦ ?_⟩
  have hball_eq : ∀ x : E3, (∫ y : E3, extendZeroLp ρ y / ‖x - y‖) =
      ∫ y in ball (0 : E3) 1, (ρ : E3 → ℝ) y * ‖x - y‖⁻¹ := by
    intro x
    rw [← integral_indicator measurableSet_ball]
    congr 1
    ext y
    by_cases hy : y ∈ ball (0 : E3) 1
    · rw [extendZeroLp_of_mem_ball ρ hy, Set.indicator_of_mem hy, div_eq_mul_inv]
    · rw [extendZeroLp_of_notMem_ball ρ hy, zero_div, Set.indicator_of_notMem hy]
  have hint1 := integrableOn_mul_inv_norm_sub_ball hp ρ x₁
  have hint2 := integrableOn_mul_inv_norm_sub_ball hp ρ x₂
  rw [gravPotential_def, gravPotential_def, hball_eq x₁, hball_eq x₂, neg_sub_neg,
    ← integral_sub hint2 hint1]
  have hae_ne : ∀ᵐ y : E3 ∂(volume.restrict (ball (0 : E3) 1)), y ≠ x₁ ∧ y ≠ x₂ := by
    rw [ae_restrict_iff' measurableSet_ball]
    filter_upwards [compl_mem_ae_iff.mpr (measure_singleton x₁),
      compl_mem_ae_iff.mpr (measure_singleton x₂)] with y hy1 hy2 _
    exact ⟨hy1, hy2⟩
  let K : E3 → ℝ := fun y ↦ ‖x₁ - y‖ ^ (-1 - α) + ‖x₂ - y‖ ^ (-1 - α)
  have hK_norm : eLpNorm K q (volume.restrict (ball (0 : E3) 1)) ≤ 2 * Cα := by
    have hK1 : eLpNorm (fun y : E3 ↦ ‖x₁ - y‖ ^ (-1 - α)) q
        (volume.restrict (ball (0 : E3) 1)) ≤ Cα := by
      have : -1 - α = -(1 + α) := by ring
      rw [this, ← ENNReal.ofReal_toReal hq_ne_top]
      exact hCα x₁
    have hK2 : eLpNorm (fun y : E3 ↦ ‖x₂ - y‖ ^ (-1 - α)) q
        (volume.restrict (ball (0 : E3) 1)) ≤ Cα := by
      have : -1 - α = -(1 + α) := by ring
      rw [this, ← ENNReal.ofReal_toReal hq_ne_top]
      exact hCα x₂
    calc eLpNorm K q (volume.restrict (ball (0 : E3) 1))
        ≤ eLpNorm (fun y : E3 ↦ ‖x₁ - y‖ ^ (-1 - α)) q (volume.restrict (ball (0 : E3) 1)) +
            eLpNorm (fun y : E3 ↦ ‖x₂ - y‖ ^ (-1 - α)) q (volume.restrict (ball (0 : E3) 1)) :=
          eLpNorm_add_le hq_ge1
      _ ≤ (Cα : ℝ≥0∞) + Cα := add_le_add hK1 hK2
      _ = (2 * Cα : ℝ≥0∞) := by ring
  have hpt_ae : ∀ᵐ y : E3 ∂(volume.restrict (ball (0 : E3) 1)),
      ‖(ρ : E3 → ℝ) y * ‖x₂ - y‖⁻¹ - (ρ : E3 → ℝ) y * ‖x₁ - y‖⁻¹‖ₑ ≤
        ENNReal.ofReal (‖x₁ - x₂‖ ^ α) * (‖(ρ : E3 → ℝ) y‖ₑ * ‖K y‖ₑ) := by
    filter_upwards [hae_ne] with y ⟨hy1, hy2⟩
    have ha : 0 < ‖x₁ - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hy1.symm)
    have hb : 0 < ‖x₂ - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hy2.symm)
    have hdiff : |‖x₁ - y‖ - ‖x₂ - y‖| ≤ ‖x₁ - x₂‖ := by
      have h1 : ‖x₁ - y‖ - ‖x₂ - y‖ ≤ ‖x₁ - x₂‖ := by
        simpa [sub_sub_sub_cancel_right] using norm_sub_norm_le (x₁ - y) (x₂ - y)
      have h2 : ‖x₂ - y‖ - ‖x₁ - y‖ ≤ ‖x₁ - x₂‖ := by
        rw [norm_sub_rev x₁ x₂]
        simpa [sub_sub_sub_cancel_right] using norm_sub_norm_le (x₂ - y) (x₁ - y)
      exact abs_le.mpr ⟨by linarith, h1⟩
    have hinv_le : |‖x₁ - y‖⁻¹ - ‖x₂ - y‖⁻¹| ≤ ‖x₁ - x₂‖ ^ α * K y :=
      (abs_inv_sub_inv_le_rpow ha hb hα0 hα1).trans
        (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (abs_nonneg _) hdiff hα0.le)
          (add_nonneg (Real.rpow_nonneg ha.le _) (Real.rpow_nonneg hb.le _)))
    have hprod_le :
        |(ρ : E3 → ℝ) y * ‖x₂ - y‖⁻¹ - (ρ : E3 → ℝ) y * ‖x₁ - y‖⁻¹| ≤
          ‖x₁ - x₂‖ ^ α * (|(ρ : E3 → ℝ) y| * |K y|) := by
      have hfac : |(ρ : E3 → ℝ) y * ‖x₂ - y‖⁻¹ - (ρ : E3 → ℝ) y * ‖x₁ - y‖⁻¹| =
          |(ρ : E3 → ℝ) y| * |‖x₁ - y‖⁻¹ - ‖x₂ - y‖⁻¹| := by
        rw [← mul_sub, abs_mul, abs_sub_comm]
      rw [hfac, abs_of_nonneg (add_nonneg (Real.rpow_nonneg ha.le _) (Real.rpow_nonneg hb.le _))]
      calc |(ρ : E3 → ℝ) y| * |‖x₁ - y‖⁻¹ - ‖x₂ - y‖⁻¹|
          ≤ |(ρ : E3 → ℝ) y| * (‖x₁ - x₂‖ ^ α * K y) :=
            mul_le_mul_of_nonneg_left hinv_le (abs_nonneg _)
        _ = ‖x₁ - x₂‖ ^ α * (|(ρ : E3 → ℝ) y| * K y) := by ring
    simp only [Real.eNorm_eq_ofReal_abs]
    rw [← ENNReal.ofReal_mul (abs_nonneg _),
      ← ENNReal.ofReal_mul (Real.rpow_nonneg (norm_nonneg _) _)]
    exact ENNReal.ofReal_le_ofReal hprod_le
  have hρK_meas : AEStronglyMeasurable (fun y : E3 ↦ (ρ : E3 → ℝ) y * K y)
      (volume.restrict (ball (0 : E3) 1)) :=
    (Lp.aestronglyMeasurable ρ).mul (by dsimp [K]; fun_prop)
  have hlint_bound :
      (∫⁻ y in ball (0 : E3) 1,
        ‖(ρ : E3 → ℝ) y * ‖x₂ - y‖⁻¹ - (ρ : E3 → ℝ) y * ‖x₁ - y‖⁻¹‖ₑ) ≤
        ENNReal.ofReal (2 * Cα * ‖ρ‖ * ‖x₁ - x₂‖ ^ α) := by
    calc ∫⁻ y in ball (0 : E3) 1,
          ‖(ρ : E3 → ℝ) y * ‖x₂ - y‖⁻¹ - (ρ : E3 → ℝ) y * ‖x₁ - y‖⁻¹‖ₑ
        ≤ ∫⁻ y in ball (0 : E3) 1,
            ENNReal.ofReal (‖x₁ - x₂‖ ^ α) * (‖(ρ : E3 → ℝ) y‖ₑ * ‖K y‖ₑ) :=
          lintegral_mono_ae hpt_ae
      _ = ENNReal.ofReal (‖x₁ - x₂‖ ^ α) *
            eLpNorm (fun y : E3 ↦ (ρ : E3 → ℝ) y * K y) 1
              (volume.restrict (ball (0 : E3) 1)) := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
            eLpNorm_one_eq_lintegral_eNorm hρK_meas]
          simp_rw [eNorm_mul]
      _ ≤ ENNReal.ofReal (‖x₁ - x₂‖ ^ α) *
            (eLpNorm (ρ : E3 → ℝ) p (volume.restrict (ball (0 : E3) 1)) *
              eLpNorm K q (volume.restrict (ball (0 : E3) 1))) := by
          gcongr
          exact eLpNorm_mul_le_holder (hpq := hpq) _ _
      _ ≤ ENNReal.ofReal (‖x₁ - x₂‖ ^ α) * (ENNReal.ofReal ‖ρ‖ * (2 * Cα : ℝ≥0∞)) := by
          rw [eLpNorm_coeFn_eq_ofReal_norm ρ]
          gcongr
      _ = ENNReal.ofReal (2 * Cα * ‖ρ‖ * ‖x₁ - x₂‖ ^ α) := by
          have : (2 * Cα : ℝ≥0∞) = ENNReal.ofReal (2 * (Cα : ℝ)) := by
            rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat, ENNReal.ofReal_coe_nnreal]
          rw [this, ← ENNReal.ofReal_mul (norm_nonneg ρ),
            ← ENNReal.ofReal_mul (Real.rpow_nonneg (norm_nonneg _) _)]
          congr 1
          ring
  have hdiff_int : IntegrableOn
      (fun y : E3 ↦ (ρ : E3 → ℝ) y * ‖x₂ - y‖⁻¹ - (ρ : E3 → ℝ) y * ‖x₁ - y‖⁻¹)
      (ball (0 : E3) 1) volume := hint2.sub hint1
  have hrhs_nn : 0 ≤ 2 * (Cα : ℝ) * ‖ρ‖ * ‖x₁ - x₂‖ ^ α :=
    mul_nonneg (mul_nonneg (by positivity) (norm_nonneg ρ)) (Real.rpow_nonneg (norm_nonneg _) _)
  calc |∫ y in ball (0 : E3) 1,
        ((ρ : E3 → ℝ) y * ‖x₂ - y‖⁻¹ - (ρ : E3 → ℝ) y * ‖x₁ - y‖⁻¹)|
      ≤ ∫ y in ball (0 : E3) 1,
          ‖(ρ : E3 → ℝ) y * ‖x₂ - y‖⁻¹ - (ρ : E3 → ℝ) y * ‖x₁ - y‖⁻¹‖ := by
        rw [← Real.norm_eq_abs]; exact norm_integral_le_integral_norm _
    _ = (∫⁻ y in ball (0 : E3) 1,
          ‖(ρ : E3 → ℝ) y * ‖x₂ - y‖⁻¹ - (ρ : E3 → ℝ) y * ‖x₁ - y‖⁻¹‖ₑ).toReal := by
        rw [integral_norm_eq_lintegral_eNorm hdiff_int.aestronglyMeasurable]
    _ ≤ (ENNReal.ofReal (2 * Cα * ‖ρ‖ * ‖x₁ - x₂‖ ^ α)).toReal :=
        ENNReal.toReal_mono ENNReal.ofReal_ne_top hlint_bound
    _ = 2 * Cα * ‖ρ‖ * ‖x₁ - x₂‖ ^ α :=
        ENNReal.toReal_ofReal hrhs_nn

/-- Global continuity of `gravPotential (extendZeroLp ρ)` on `ℝ³` for `ρ ∈ L^p(B)` (`p > 3/2`). -/
theorem continuous_gravPotential_extendZeroLp {p : ℝ≥0∞} (hp : (3 / 2 : ℝ≥0∞) < p)
    (ρ : Lp ℝ p (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1))) :
    Continuous (gravPotential (extendZeroLp ρ)) := by
  have : Fact (1 ≤ p) := ⟨one_le_of_three_halves_lt hp⟩
  obtain ⟨C, hC, α, hα, hhol⟩ := abs_gravPotential_extendZeroLp_sub_le hp
  rw [Metric.continuous_iff]
  intro x ε hε
  by_cases hCρ : C * ‖ρ‖ = 0
  · refine ⟨1, zero_lt_one, fun x' _ ↦ ?_⟩
    rw [Real.dist_eq]
    calc |gravPotential (extendZeroLp ρ) x' - gravPotential (extendZeroLp ρ) x|
        ≤ C * ‖ρ‖ * ‖x' - x‖ ^ α := hhol ρ x' x
      _ = 0 := by rw [hCρ, zero_mul]
      _ < ε := hε
  · have hCρ_pos : 0 < C * ‖ρ‖ :=
      lt_of_le_of_ne (mul_nonneg hC (norm_nonneg ρ)) (Ne.symm hCρ)
    refine ⟨(ε / (C * ‖ρ‖)) ^ (1 / α), Real.rpow_pos_of_pos (div_pos hε hCρ_pos) _,
      fun x' hx' ↦ ?_⟩
    rw [Real.dist_eq]
    rw [dist_eq_norm] at hx'
    calc |gravPotential (extendZeroLp ρ) x' - gravPotential (extendZeroLp ρ) x|
        ≤ C * ‖ρ‖ * ‖x' - x‖ ^ α := hhol ρ x' x
      _ < C * ‖ρ‖ * ((ε / (C * ‖ρ‖)) ^ (1 / α)) ^ α := by
          gcongr
      _ = ε := by
          rw [← Real.rpow_mul (div_nonneg hε.le hCρ_pos.le), one_div_mul_cancel hα.ne',
            Real.rpow_one, mul_div_cancel₀ ε hCρ_pos.ne']

end HolderRegularity

/-! ### 2. Potential Operator `L^p(B) → C(closedBall 0 1, ℝ)` and Arzelà–Ascoli Compactness -/

section PotentialCompactness

/-- Restriction of `gravPotential (extendZeroLp ρ)` to the compact closed unit ball
`closedBall 0 1 ⊆ ℝ³` as a continuous function `C(closedBall 0 1, ℝ)` for `p > 3/2`. -/
def potentialContinuousMap {p : ℝ≥0∞} (hp : (3 / 2 : ℝ≥0∞) < p)
    (ρ : Lp ℝ p (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1))) :
    C(Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1, ℝ) :=
  ⟨fun x ↦ gravPotential (extendZeroLp ρ) x.1,
    (continuous_gravPotential_extendZeroLp hp ρ).comp continuous_subtype_val⟩

@[simp]
theorem potentialContinuousMap_apply {p : ℝ≥0∞} (hp : (3 / 2 : ℝ≥0∞) < p)
    (ρ : Lp ℝ p (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1)))
    (x : Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    potentialContinuousMap hp ρ x = gravPotential (extendZeroLp ρ) x.1 := rfl

/-- Linearity of `gravPotential (extendZeroLp ρ)` with respect to `ρ ∈ L^p(B)` (`3/2 < p`). -/
theorem gravPotential_extendZeroLp_sub {p : ℝ≥0∞} (hp : (3 / 2 : ℝ≥0∞) < p)
    (ρ₁ ρ₂ : Lp ℝ p (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1)))
    (x : EuclideanSpace ℝ (Fin 3)) :
    gravPotential (extendZeroLp (ρ₁ - ρ₂)) x =
      gravPotential (extendZeroLp ρ₁) x - gravPotential (extendZeroLp ρ₂) x := by
  have hint1 := integrableOn_mul_inv_norm_sub_ball hp ρ₁ x
  have hint2 := integrableOn_mul_inv_norm_sub_ball hp ρ₂ x
  have hball_eq : ∀ ρ : Lp ℝ p (volume.restrict (ball (0 : E3) 1)),
      gravPotential (extendZeroLp ρ) x =
        -∫ y in ball (0 : E3) 1, (ρ : E3 → ℝ) y * ‖x - y‖⁻¹ := by
    intro ρ
    rw [gravPotential_def, ← integral_indicator measurableSet_ball]
    congr 2
    ext y
    by_cases hy : y ∈ ball (0 : E3) 1
    · rw [extendZeroLp_of_mem_ball ρ hy, Set.indicator_of_mem hy, div_eq_mul_inv]
    · rw [extendZeroLp_of_notMem_ball ρ hy, zero_div, Set.indicator_of_notMem hy]
  have hneg_sub :
      (-∫ y in ball (0 : E3) 1, (ρ₁ : E3 → ℝ) y * ‖x - y‖⁻¹) -
        (-∫ y in ball (0 : E3) 1, (ρ₂ : E3 → ℝ) y * ‖x - y‖⁻¹) =
      -((∫ y in ball (0 : E3) 1, (ρ₁ : E3 → ℝ) y * ‖x - y‖⁻¹) -
        (∫ y in ball (0 : E3) 1, (ρ₂ : E3 → ℝ) y * ‖x - y‖⁻¹)) := by ring
  rw [hball_eq (ρ₁ - ρ₂), hball_eq ρ₁, hball_eq ρ₂, hneg_sub, ← integral_sub hint1 hint2]
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_sub ρ₁ ρ₂] with y hy
  simp only [Pi.sub_apply] at hy ⊢
  rw [hy]
  ring

/-- Continuity of the potential operator `L^p(B) → C(closedBall 0 1, ℝ)` for `p > 3/2`. -/
theorem continuous_potentialContinuousMap {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : (3 / 2 : ℝ≥0∞) < p) :
    Continuous (potentialContinuousMap hp) := by
  have : CompactSpace (Metric.closedBall (0 : E3) 1) :=
    isCompact_iff_compactSpace.mp (isCompact_closedBall 0 1)
  obtain ⟨C, hC, hbound⟩ := norm_gravPotential_extendZeroLp_le hp
  rw [Metric.continuous_iff]
  intro ρ₁ ε hε
  refine ⟨ε / (C + 1), div_pos hε (by linarith), fun ρ₂ hρ ↦ ?_⟩
  rw [ContinuousMap.dist_lt_iff hε]
  intro x
  rw [Real.dist_eq, potentialContinuousMap_apply, potentialContinuousMap_apply,
    ← gravPotential_extendZeroLp_sub hp ρ₂ ρ₁ x.1]
  calc |gravPotential (extendZeroLp (ρ₂ - ρ₁)) x.1|
      ≤ C * ‖ρ₂ - ρ₁‖ := hbound (ρ₂ - ρ₁) x.1
    _ ≤ (C + 1) * ‖ρ₂ - ρ₁‖ := by gcongr; linarith
    _ < (C + 1) * (ε / (C + 1)) := by
        gcongr
        simpa [dist_eq_norm] using hρ
    _ = ε := mul_div_cancel₀ ε (by linarith)

/-- **Relative compactness of `U_ρ` on `closedBall 0 1`** (`p > 3/2`): the image under
`potentialContinuousMap` of any `L^p`-bounded set `S` has compact closure in
`C(closedBall 0 1, ℝ)` (Arzelà–Ascoli). -/
theorem isCompact_closure_potentialContinuousMap_image {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : (3 / 2 : ℝ≥0∞) < p)
    {S : Set (Lp ℝ p (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1)))}
    (hS : Bornology.IsBounded S) :
    IsCompact (closure (potentialContinuousMap hp '' S)) := by
  have : CompactSpace (Metric.closedBall (0 : E3) 1) :=
    isCompact_iff_compactSpace.mp (isCompact_closedBall 0 1)
  obtain ⟨C₁, hC₁, hbound⟩ := norm_gravPotential_extendZeroLp_le hp
  obtain ⟨C₂, hC₂, α, hα, hhol⟩ := abs_gravPotential_extendZeroLp_sub_le hp
  obtain ⟨R₀, hR₀⟩ := hS.subset_closedBall 0
  set R : ℝ := max R₀ 0
  have hR_nonneg : 0 ≤ R := le_max_right _ _
  have hS_norm : ∀ ρ ∈ S, ‖ρ‖ ≤ R := fun ρ hρ ↦
    (by simpa [dist_eq_norm] using hR₀ hρ : ‖ρ‖ ≤ R₀).trans (le_max_left _ _)
  let e := ContinuousMap.isometryEquivBoundedOfCompact (Metric.closedBall (0 : E3) 1) ℝ
  set A : Set (BoundedContinuousFunction (Metric.closedBall (0 : E3) 1) ℝ) :=
    e '' (potentialContinuousMap hp '' S)
  have hA_in : ∀ (f : BoundedContinuousFunction (Metric.closedBall (0 : E3) 1) ℝ)
      (x : Metric.closedBall (0 : E3) 1),
      f ∈ A → f x ∈ Set.Icc (-(C₁ * R)) (C₁ * R) := by
    rintro _ x ⟨_, ⟨ρ, hρ, rfl⟩, rfl⟩
    exact abs_le.mp ((hbound ρ x.1).trans (mul_le_mul_of_nonneg_left (hS_norm ρ hρ) hC₁))
  have hA_ueq : UniformEquicontinuous ((↑) : A → Metric.closedBall (0 : E3) 1 → ℝ) := by
    rw [Metric.uniformEquicontinuous_iff]
    intro ε hε
    by_cases hCR : C₂ * R = 0
    · refine ⟨1, zero_lt_one, fun x₁ x₂ _ f ↦ ?_⟩
      rcases f with ⟨_, ⟨_, ⟨ρ, hρ, rfl⟩, rfl⟩⟩
      rw [Real.dist_eq]
      calc |gravPotential (extendZeroLp ρ) x₁.1 - gravPotential (extendZeroLp ρ) x₂.1|
          ≤ C₂ * ‖ρ‖ * ‖x₁.1 - x₂.1‖ ^ α := hhol ρ x₁.1 x₂.1
        _ ≤ C₂ * R * ‖x₁.1 - x₂.1‖ ^ α :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hS_norm ρ hρ) hC₂)
              (Real.rpow_nonneg (norm_nonneg _) _)
        _ = 0 := by rw [hCR, zero_mul]
        _ < ε := hε
    · have hCR_pos : 0 < C₂ * R := lt_of_le_of_ne (mul_nonneg hC₂ hR_nonneg) (Ne.symm hCR)
      refine ⟨(ε / (C₂ * R)) ^ (1 / α), Real.rpow_pos_of_pos (div_pos hε hCR_pos) _,
        fun x₁ x₂ hx f ↦ ?_⟩
      rcases f with ⟨_, ⟨_, ⟨ρ, hρ, rfl⟩, rfl⟩⟩
      rw [Real.dist_eq]
      have hx_norm : ‖x₁.1 - x₂.1‖ < (ε / (C₂ * R)) ^ (1 / α) := by
        simpa [Subtype.dist_eq, dist_eq_norm] using hx
      calc |gravPotential (extendZeroLp ρ) x₁.1 - gravPotential (extendZeroLp ρ) x₂.1|
          ≤ C₂ * ‖ρ‖ * ‖x₁.1 - x₂.1‖ ^ α := hhol ρ x₁.1 x₂.1
        _ ≤ C₂ * R * ‖x₁.1 - x₂.1‖ ^ α :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hS_norm ρ hρ) hC₂)
              (Real.rpow_nonneg (norm_nonneg _) _)
        _ < C₂ * R * ((ε / (C₂ * R)) ^ (1 / α)) ^ α := by gcongr
        _ = ε := by
            rw [← Real.rpow_mul (div_nonneg hε.le hCR_pos.le), one_div_mul_cancel hα.ne',
              Real.rpow_one, mul_div_cancel₀ ε hCR_pos.ne']
  have hcompA : IsCompact (closure A) :=
    BoundedContinuousFunction.arzela_ascoli (Set.Icc (-(C₁ * R)) (C₁ * R)) isCompact_Icc
      A hA_in hA_ueq.equicontinuous
  have himg : e.toHomeomorph.symm '' closure A = closure (potentialContinuousMap hp '' S) := by
    rw [e.toHomeomorph.symm.image_closure]
    dsimp [A]
    rw [← Set.image_comp]
    have hid : (⇑e.symm ∘ ⇑e) = id := funext fun g ↦ e.left_inv g
    rw [hid, Set.image_id]
  rw [← himg]
  exact hcompA.image e.toHomeomorph.symm.continuous

end PotentialCompactness

end Papers.arxiv_2412_01544
