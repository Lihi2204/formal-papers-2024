module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kazuo Aoki, Vincent Giovangigli, François
   Golse, Shingo Kosuge, "The Physisorbate-Layer Problem Arising in Kinetic Theory of
   Gas-Surface Interaction", arXiv:2404.09099v1, https://arxiv.org/abs/2404.09099v1. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_09099.Kernel

import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.Order.MonotoneConvergence

/-!
# Monotonicity, Existence, and Far-Field Limits for (HS-3)

This module proves Lemma 2 (monotonicity and Maxwellian upper bounds for the iteration sequences
`F_+^k`, `F_-^k`, `n^k`), passes to the monotone limits `FplusLim`, `FminusLim`, `nLim` to obtain
a solution of the transformed half-space problem (HS-3), and establishes the far-field limits as
`ζ → +∞` for fixed `ε > 0`.

## Main declarations

- `integrableOn_exp_neg_div_sqrt_shift`, `integral_exp_neg_div_sqrt_shift`: shifted Gamma(1/2)
  integral helper.
- `FplusIter_nonneg`, `FminusIter_nonneg`, `nIter_nonneg`, `FplusIter_le_bound`,
  `FminusIter_le_bound`, `nIter_le_bound`, `FplusIter_mono`, `FminusIter_mono`, `nIter_mono`,
  `lem_monoton`: Lemma 2 (monotonicity, non-negativity, and Maxwellian upper bounds).
- `FplusLim`, `FminusLim`, `nLim`: pointwise monotone limits of the Picard iterates.
- `FplusLim_eq_step`, `FminusLim_eq_step`, `nLim_eq_density`: fixed-point integral identities.
- `tendsto_FminusLim_atTop`, `tendsto_FplusLim_atTop`: far-field limits as `ζ → +∞`.
- `isSolutionHS3_lim`: existence of a solution `(FplusLim, FminusLim, nLim)` to (HS-3).
-/

public section

namespace Papers.arxiv_2404_09099

open MeasureTheory Set Filter Topology Real

/-! ### Shifted Gamma(1/2) integral helper -/

/-- Integrability of `ε ↦ exp(-ε) / √(2(ε - w))` on `(w, ∞)`. -/
lemma integrableOn_exp_neg_div_sqrt_shift (w : ℝ) :
    IntegrableOn (fun ε : ℝ => Real.exp (-ε) / Real.sqrt (2 * (ε - w))) (Ioi w) := by
  have hpre : (fun ε : ℝ => ε - w) ⁻¹' Ioi (0 : ℝ) = Ioi w := by
    ext ε; simp
  have hmp : MeasurePreserving (fun ε : ℝ => ε - w) (volume : Measure ℝ) volume :=
    measurePreserving_sub_right volume w
  have hemb : MeasurableEmbedding (fun ε : ℝ => ε - w) :=
    (MeasurableEquiv.subRight w).measurableEmbedding
  have hcomp : IntegrableOn (fun ε : ℝ => Real.exp (-(ε - w)) / Real.sqrt (ε - w)) (Ioi w) := by
    rw [← hpre]
    exact (hmp.integrableOn_comp_preimage hemb).mpr integrableOn_exp_neg_div_sqrt_Ioi
  have hscaled := hcomp.const_mul (Real.exp (-w) / Real.sqrt 2)
  refine IntegrableOn.congr_fun hscaled (fun ε _ => ?_) measurableSet_Ioi
  rw [Real.sqrt_mul zero_le_two, div_mul_div_comm, ← Real.exp_add]
  congr 1; congr 1; ring

/-- Shifted Gamma(1/2) integral identity:
`∫_w^∞ exp(-ε) / √(2(ε - w)) dε = √(π / 2) exp(-w)`. -/
lemma integral_exp_neg_div_sqrt_shift (w : ℝ) :
    ∫ ε in Ioi w, Real.exp (-ε) / Real.sqrt (2 * (ε - w)) =
      Real.sqrt (Real.pi / 2) * Real.exp (-w) := by
  have hrew : ∀ ε ∈ Ioi w,
      Real.exp (-ε) / Real.sqrt (2 * (ε - w)) =
        (Real.exp (-w) / Real.sqrt 2) * (Real.exp (-(ε - w)) / Real.sqrt (ε - w)) := fun ε _ => by
    rw [Real.sqrt_mul zero_le_two, div_mul_div_comm, ← Real.exp_add]
    congr 1; congr 1; ring
  rw [setIntegral_congr_fun measurableSet_Ioi hrew, integral_const_mul]
  have hpre : (fun ε : ℝ => ε - w) ⁻¹' Ioi (0 : ℝ) = Ioi w := by
    ext ε; simp
  have hmp : MeasurePreserving (fun ε : ℝ => ε - w) (volume : Measure ℝ) volume :=
    measurePreserving_sub_right volume w
  have hemb : MeasurableEmbedding (fun ε : ℝ => ε - w) :=
    (MeasurableEquiv.subRight w).measurableEmbedding
  have htrans : ∫ ε in Ioi w, Real.exp (-(ε - w)) / Real.sqrt (ε - w) =
      ∫ u in Ioi (0 : ℝ), Real.exp (-u) / Real.sqrt u := by
    rw [← hpre]
    exact hmp.setIntegral_preimage_emb hemb (fun u : ℝ => Real.exp (-u) / Real.sqrt u) (Ioi 0)
  rw [htrans, integral_exp_neg_div_sqrt_Ioi, Real.sqrt_div Real.pi_pos.le]
  ring

/-! ### One-step non-negativity, upper bounds, and monotonicity -/

private lemma bound_const_nonneg {A : ℝ} (hA : 0 ≤ A) (ε : ℝ) :
    0 ≤ A * Real.exp (-ε) / Real.sqrt (2 * Real.pi) := by
  positivity

private lemma n_mul_energyMaxwellian_le (P : Potential) {n : ℝ → ℝ} {A s ε : ℝ}
    (hn : n s ≤ A * Real.exp (-P.W s)) :
    n s * energyMaxwellian P s ε ≤ A * Real.exp (-ε) / Real.sqrt (2 * Real.pi) := by
  have hM := energyMaxwellian_pos P s ε
  refine (mul_le_mul_of_nonneg_right hn hM.le).trans_eq ?_
  rw [energyMaxwellian_def]
  have hexp : Real.exp (-P.W s) * Real.exp (-ε + P.W s) = Real.exp (-ε) := by
    rw [← Real.exp_add]; congr 1; ring
  calc A * Real.exp (-P.W s) * ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-ε + P.W s))
      = A * (Real.exp (-P.W s) * Real.exp (-ε + P.W s)) * (Real.sqrt (2 * Real.pi))⁻¹ := by ring
    _ = A * Real.exp (-ε) / Real.sqrt (2 * Real.pi) := by rw [hexp, div_eq_mul_inv]

private lemma FplusStep_nonneg_of_nonneg (P : Potential) (R : RelaxationTime) {Finf n : ℝ → ℝ}
    (hFinf_nn : ∀ ε > 0, 0 ≤ Finf (-Real.sqrt (2 * ε)))
    (hn_nn : ∀ s, 0 ≤ n s) (ζ ε : ℝ) :
    0 ≤ FplusStep P R Finf n ζ ε := by
  rw [FplusStep_def]
  refine add_nonneg ?_ ?_
  · split_ifs with h
    · exact mul_nonneg (mul_nonneg (θ_pos _ _ _ _ _).le (θInf_pos _ _ _ _).le) (hFinf_nn ε h.1)
    · exact le_rfl
  · exact setIntegral_nonneg measurableSet_Ioi fun s _ =>
      mul_nonneg (mul_nonneg (Kplus_nonneg P R ζ s ε) (hn_nn s)) (energyMaxwellian_pos P s ε).le

private lemma FminusStep_nonneg_of_nonneg (P : Potential) (R : RelaxationTime) {Finf n : ℝ → ℝ}
    (hFinf_nn : ∀ ε > 0, 0 ≤ Finf (-Real.sqrt (2 * ε)))
    (hn_nn : ∀ s, 0 ≤ n s) (ζ ε : ℝ) :
    0 ≤ FminusStep P R Finf n ζ ε := by
  rw [FminusStep_def]
  refine add_nonneg ?_ ?_
  · split_ifs with h
    · exact mul_nonneg (θInf_pos _ _ _ _).le (hFinf_nn ε h.1)
    · exact le_rfl
  · exact setIntegral_nonneg measurableSet_Ioi fun s _ =>
      mul_nonneg (mul_nonneg (Kminus_nonneg P R ζ s ε) (hn_nn s)) (energyMaxwellian_pos P s ε).le

private lemma FplusStep_le_bound_of_le (P : Potential) (R : RelaxationTime)
    {Finf n : ℝ → ℝ} {A : ℝ} (hA : 0 ≤ A)
    (hFinf_le : ∀ ε > 0, Finf (-Real.sqrt (2 * ε)) ≤ A * Real.exp (-ε) / Real.sqrt (2 * Real.pi))
    (hn_meas : Measurable n) (hn_nn : ∀ s, 0 ≤ n s)
    (hn_le : ∀ s, n s ≤ A * Real.exp (-P.W s)) (ζ ε : ℝ) :
    FplusStep P R Finf n ζ ε ≤ A * Real.exp (-ε) / Real.sqrt (2 * Real.pi) := by
  set M : ℝ := A * Real.exp (-ε) / Real.sqrt (2 * Real.pi)
  have hM_nn : 0 ≤ M := bound_const_nonneg hA ε
  by_cases hζ : 0 < ζ
  · by_cases hε : ε = 0
    · subst hε
      rw [FplusStep_def]
      have hnot1 : ¬ (0 < (0 : ℝ) ∧ P.ζa 0 ≤ ζ) := fun h => lt_irrefl 0 h.1
      have hnot2 : ¬ (P.WMin < (0 : ℝ) ∧ (0 : ℝ) < 0 ∧ P.ζa 0 ≤ ζ ∧ ζ ≤ P.ζb 0) :=
        fun h => lt_irrefl 0 h.2.1
      have hK0 : ∀ s, Kplus P R ζ s 0 = 0 := fun s => by
        simp only [Kplus_def, hnot1, hnot2, ↓reduceIte]
      have hint0 : (fun s => Kplus P R ζ s 0 * n s * energyMaxwellian P s 0) = fun _ => 0 := by
        ext s; simp [hK0 s]
      rw [hint0, integral_zero]; simp only [hnot1, ↓reduceIte, add_zero]; exact hM_nn
    · have hn_abs : ∀ s > 0, |n s| ≤ A * Real.exp (-P.W s) := fun s _ => by
        rw [abs_of_nonneg (hn_nn s)]; exact hn_le s
      have hint_lhs := integrableOn_Kplus_mul P R hn_meas hn_abs ζ ε
      have hint_rhs : IntegrableOn (fun s => Kplus P R ζ s ε * M) (Ioi 0) :=
        (integrableOn_Kplus P R ζ ε).mul_const M
      have hint_le : ∫ s in Ioi (0 : ℝ), Kplus P R ζ s ε * n s * energyMaxwellian P s ε ≤
          (∫ s in Ioi (0 : ℝ), Kplus P R ζ s ε) * M := by
        rw [← integral_mul_const]
        refine setIntegral_mono_on hint_lhs hint_rhs measurableSet_Ioi fun s _ => ?_
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (n_mul_energyMaxwellian_le P (hn_le s))
          (Kplus_nonneg P R ζ s ε)
      have hterm1 : (if 0 < ε ∧ P.ζa ε ≤ ζ then
          θ P R (P.ζa ε) ζ ε * θInf P R (P.ζa ε) ε * Finf (-Real.sqrt (2 * ε)) else 0) ≤
          (if 0 < ε ∧ P.ζa ε ≤ ζ then θ P R (P.ζa ε) ζ ε * θInf P R (P.ζa ε) ε else 0) * M := by
        split_ifs with h
        · exact mul_le_mul_of_nonneg_left (hFinf_le ε h.1)
            (mul_nonneg (θ_pos _ _ _ _ _).le (θInf_pos _ _ _ _).le)
        · simp
      rw [FplusStep_def]
      calc (if 0 < ε ∧ P.ζa ε ≤ ζ then
              θ P R (P.ζa ε) ζ ε * θInf P R (P.ζa ε) ε * Finf (-Real.sqrt (2 * ε)) else 0) +
            ∫ s in Ioi (0 : ℝ), Kplus P R ζ s ε * n s * energyMaxwellian P s ε
          ≤ (if 0 < ε ∧ P.ζa ε ≤ ζ then θ P R (P.ζa ε) ζ ε * θInf P R (P.ζa ε) ε else 0) * M +
            (∫ s in Ioi (0 : ℝ), Kplus P R ζ s ε) * M := add_le_add hterm1 hint_le
        _ = (if P.WMin < ε ∧ P.W ζ ≤ ε then 1 else 0) * M := by
            rw [integral_Kplus_eq P R hζ hε]; ring
        _ ≤ M := by split_ifs <;> linarith
  · rw [FplusStep_eq_zero_of_nonpos P R Finf n (not_lt.mp hζ) ε]; exact hM_nn

private lemma FminusStep_le_bound_of_le (P : Potential) (R : RelaxationTime)
    {Finf n : ℝ → ℝ} {A : ℝ} (hA : 0 ≤ A)
    (hFinf_le : ∀ ε > 0, Finf (-Real.sqrt (2 * ε)) ≤ A * Real.exp (-ε) / Real.sqrt (2 * Real.pi))
    (hn_meas : Measurable n) (hn_nn : ∀ s, 0 ≤ n s)
    (hn_le : ∀ s, n s ≤ A * Real.exp (-P.W s)) (ζ ε : ℝ) :
    FminusStep P R Finf n ζ ε ≤ A * Real.exp (-ε) / Real.sqrt (2 * Real.pi) := by
  set M : ℝ := A * Real.exp (-ε) / Real.sqrt (2 * Real.pi)
  have hM_nn : 0 ≤ M := bound_const_nonneg hA ε
  by_cases hζ : 0 < ζ
  · by_cases hε : ε = 0
    · subst hε
      rw [FminusStep_def]
      have hnot1 : ¬ (0 < (0 : ℝ) ∧ P.ζa 0 ≤ ζ) := fun h => lt_irrefl 0 h.1
      have hnot2 : ¬ (P.WMin < (0 : ℝ) ∧ (0 : ℝ) < 0 ∧ P.ζa 0 ≤ ζ ∧ ζ ≤ P.ζb 0) :=
        fun h => lt_irrefl 0 h.2.1
      have hK0 : ∀ s, Kminus P R ζ s 0 = 0 := fun s => by
        simp only [Kminus_def, hnot1, hnot2, ↓reduceIte]
      have hint0 : (fun s => Kminus P R ζ s 0 * n s * energyMaxwellian P s 0) = fun _ => 0 := by
        ext s; simp [hK0 s]
      rw [hint0, integral_zero]; simp only [hnot1, ↓reduceIte, add_zero]; exact hM_nn
    · have hn_abs : ∀ s > 0, |n s| ≤ A * Real.exp (-P.W s) := fun s _ => by
        rw [abs_of_nonneg (hn_nn s)]; exact hn_le s
      have hint_lhs := integrableOn_Kminus_mul P R hn_meas hn_abs ζ ε
      have hint_rhs : IntegrableOn (fun s => Kminus P R ζ s ε * M) (Ioi 0) :=
        (integrableOn_Kminus P R ζ ε).mul_const M
      have hint_le : ∫ s in Ioi (0 : ℝ), Kminus P R ζ s ε * n s * energyMaxwellian P s ε ≤
          (∫ s in Ioi (0 : ℝ), Kminus P R ζ s ε) * M := by
        rw [← integral_mul_const]
        refine setIntegral_mono_on hint_lhs hint_rhs measurableSet_Ioi fun s _ => ?_
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (n_mul_energyMaxwellian_le P (hn_le s))
          (Kminus_nonneg P R ζ s ε)
      have hterm1 : (if 0 < ε ∧ P.ζa ε ≤ ζ then
          θInf P R ζ ε * Finf (-Real.sqrt (2 * ε)) else 0) ≤
          (if 0 < ε ∧ P.ζa ε ≤ ζ then θInf P R ζ ε else 0) * M := by
        split_ifs with h
        · exact mul_le_mul_of_nonneg_left (hFinf_le ε h.1) (θInf_pos _ _ _ _).le
        · simp
      rw [FminusStep_def]
      calc (if 0 < ε ∧ P.ζa ε ≤ ζ then θInf P R ζ ε * Finf (-Real.sqrt (2 * ε)) else 0) +
            ∫ s in Ioi (0 : ℝ), Kminus P R ζ s ε * n s * energyMaxwellian P s ε
          ≤ (if 0 < ε ∧ P.ζa ε ≤ ζ then θInf P R ζ ε else 0) * M +
            (∫ s in Ioi (0 : ℝ), Kminus P R ζ s ε) * M := add_le_add hterm1 hint_le
        _ = (if P.WMin < ε ∧ P.W ζ ≤ ε then 1 else 0) * M := by
            rw [integral_Kminus_eq P R hζ hε]; ring
        _ ≤ M := by split_ifs <;> linarith
  · rw [FminusStep_eq_zero_of_nonpos P R Finf n (not_lt.mp hζ) ε]; exact hM_nn

private lemma integrableOn_density_integrand (P : Potential) {Fplus Fminus : ℝ → ℝ → ℝ}
    {A : ℝ}
    (hFp_meas : Measurable (Function.uncurry Fplus))
    (hFm_meas : Measurable (Function.uncurry Fminus))
    (hFp_nn : ∀ ζ ε, 0 ≤ Fplus ζ ε) (hFm_nn : ∀ ζ ε, 0 ≤ Fminus ζ ε)
    (hFp_le : ∀ ζ ε, Fplus ζ ε ≤ A * Real.exp (-ε) / Real.sqrt (2 * Real.pi))
    (hFm_le : ∀ ζ ε, Fminus ζ ε ≤ A * Real.exp (-ε) / Real.sqrt (2 * Real.pi))
    (ζ : ℝ) :
    IntegrableOn (fun ε => (Fminus ζ ε + Fplus ζ ε) / Real.sqrt (2 * (ε - P.W ζ)))
      (Ioi (P.W ζ)) := by
  set C : ℝ := 2 * A / Real.sqrt (2 * Real.pi)
  have hdom : IntegrableOn (fun ε => C * (Real.exp (-ε) / Real.sqrt (2 * (ε - P.W ζ))))
      (Ioi (P.W ζ)) :=
    (integrableOn_exp_neg_div_sqrt_shift (P.W ζ)).const_mul C
  have hmeas_p : Measurable (fun ε => Fplus ζ ε) :=
    hFp_meas.comp (measurable_const.prodMk measurable_id)
  have hmeas_m : Measurable (fun ε => Fminus ζ ε) :=
    hFm_meas.comp (measurable_const.prodMk measurable_id)
  have hmeas : Measurable (fun ε => (Fminus ζ ε + Fplus ζ ε) / Real.sqrt (2 * (ε - P.W ζ))) :=
    (hmeas_m.add hmeas_p).div (((measurable_id.sub measurable_const).const_mul 2).sqrt)
  refine hdom.mono' hmeas.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with ε hε
  have hnum_nn : 0 ≤ Fminus ζ ε + Fplus ζ ε := add_nonneg (hFm_nn ζ ε) (hFp_nn ζ ε)
  have hsqrt_nn : 0 ≤ Real.sqrt (2 * (ε - P.W ζ)) := Real.sqrt_nonneg _
  rw [Real.norm_of_nonneg (div_nonneg hnum_nn hsqrt_nn)]
  have hsum_le : Fminus ζ ε + Fplus ζ ε ≤ C * Real.exp (-ε) := by
    have h1 := add_le_add (hFm_le ζ ε) (hFp_le ζ ε)
    have h2 : A * Real.exp (-ε) / Real.sqrt (2 * Real.pi) +
        A * Real.exp (-ε) / Real.sqrt (2 * Real.pi) = C * Real.exp (-ε) := by
      simp only [C]; ring
    linarith
  calc (Fminus ζ ε + Fplus ζ ε) / Real.sqrt (2 * (ε - P.W ζ))
      ≤ (C * Real.exp (-ε)) / Real.sqrt (2 * (ε - P.W ζ)) :=
        div_le_div_of_nonneg_right hsum_le hsqrt_nn
    _ = C * (Real.exp (-ε) / Real.sqrt (2 * (ε - P.W ζ))) := mul_div_assoc _ _ _

private lemma densityOf_le_bound (P : Potential) {Fplus Fminus : ℝ → ℝ → ℝ}
    {A : ℝ}
    (hFp_meas : Measurable (Function.uncurry Fplus))
    (hFm_meas : Measurable (Function.uncurry Fminus))
    (hFp_nn : ∀ ζ ε, 0 ≤ Fplus ζ ε) (hFm_nn : ∀ ζ ε, 0 ≤ Fminus ζ ε)
    (hFp_le : ∀ ζ ε, Fplus ζ ε ≤ A * Real.exp (-ε) / Real.sqrt (2 * Real.pi))
    (hFm_le : ∀ ζ ε, Fminus ζ ε ≤ A * Real.exp (-ε) / Real.sqrt (2 * Real.pi))
    (ζ : ℝ) :
    densityOf P Fplus Fminus ζ ≤ A * Real.exp (-P.W ζ) := by
  set C : ℝ := 2 * A / Real.sqrt (2 * Real.pi)
  have hint_lhs := integrableOn_density_integrand P hFp_meas hFm_meas
    hFp_nn hFm_nn hFp_le hFm_le ζ
  have hint_rhs : IntegrableOn (fun ε => C * (Real.exp (-ε) / Real.sqrt (2 * (ε - P.W ζ))))
      (Ioi (P.W ζ)) :=
    (integrableOn_exp_neg_div_sqrt_shift (P.W ζ)).const_mul C
  rw [densityOf_def]
  have hle : ∫ ε in Ioi (P.W ζ), (Fminus ζ ε + Fplus ζ ε) / Real.sqrt (2 * (ε - P.W ζ)) ≤
      ∫ ε in Ioi (P.W ζ), C * (Real.exp (-ε) / Real.sqrt (2 * (ε - P.W ζ))) := by
    refine setIntegral_mono_on hint_lhs hint_rhs measurableSet_Ioi fun ε _ => ?_
    have hsum_le : Fminus ζ ε + Fplus ζ ε ≤ C * Real.exp (-ε) := by
      have h1 := add_le_add (hFm_le ζ ε) (hFp_le ζ ε)
      have h2 : A * Real.exp (-ε) / Real.sqrt (2 * Real.pi) +
          A * Real.exp (-ε) / Real.sqrt (2 * Real.pi) = C * Real.exp (-ε) := by
        simp only [C]; ring
      linarith
    calc (Fminus ζ ε + Fplus ζ ε) / Real.sqrt (2 * (ε - P.W ζ))
        ≤ (C * Real.exp (-ε)) / Real.sqrt (2 * (ε - P.W ζ)) :=
          div_le_div_of_nonneg_right hsum_le (Real.sqrt_nonneg _)
      _ = C * (Real.exp (-ε) / Real.sqrt (2 * (ε - P.W ζ))) := mul_div_assoc _ _ _
  refine hle.trans_eq ?_
  rw [integral_const_mul, integral_exp_neg_div_sqrt_shift (P.W ζ)]
  simp only [C]
  rw [Real.sqrt_mul zero_le_two, Real.sqrt_div Real.pi_pos.le]
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
  have hsq2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
  have hsqpi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  field_simp [hsq2, hsqpi]
  rw [h2]; ring

/-! ### Lemma 2: Non-negativity, upper bounds, and monotonicity of iterates -/

private lemma iter_nonneg_and_le (P : Potential) (R : RelaxationTime) {Finf : ℝ → ℝ} {A : ℝ}
    (hFinf_meas : Measurable Finf) (hA : 0 ≤ A)
    (hFinf : ∀ ε > 0, 0 ≤ Finf (-Real.sqrt (2 * ε)) ∧
      Finf (-Real.sqrt (2 * ε)) ≤ A * Real.exp (-ε) / Real.sqrt (2 * Real.pi)) :
    ∀ k : ℕ, (∀ ζ, 0 ≤ nIter P R Finf k ζ ∧ nIter P R Finf k ζ ≤ A * Real.exp (-P.W ζ)) ∧
      (∀ ζ ε, 0 ≤ FplusIter P R Finf k ζ ε ∧
        FplusIter P R Finf k ζ ε ≤ A * Real.exp (-ε) / Real.sqrt (2 * Real.pi)) ∧
      (∀ ζ ε, 0 ≤ FminusIter P R Finf k ζ ε ∧
        FminusIter P R Finf k ζ ε ≤ A * Real.exp (-ε) / Real.sqrt (2 * Real.pi))
  | 0 => ⟨fun ζ => ⟨by rw [nIter_zero], by rw [nIter_zero]; positivity⟩,
      fun ζ ε => ⟨by rw [FplusIter_zero], by rw [FplusIter_zero]; exact bound_const_nonneg hA ε⟩,
      fun ζ ε => ⟨by rw [FminusIter_zero], by rw [FminusIter_zero]; exact bound_const_nonneg hA ε⟩⟩
  | k + 1 => by
      obtain ⟨hnk, _, _⟩ := iter_nonneg_and_le P R hFinf_meas hA hFinf k
      have hn_meas := measurable_nIter P R hFinf_meas k
      have hFp_nn : ∀ ζ ε, 0 ≤ FplusIter P R Finf (k + 1) ζ ε := fun ζ ε => by
        rw [FplusIter_succ]
        exact FplusStep_nonneg_of_nonneg P R (fun ε hε => (hFinf ε hε).1)
          (fun s => (hnk s).1) ζ ε
      have hFm_nn : ∀ ζ ε, 0 ≤ FminusIter P R Finf (k + 1) ζ ε := fun ζ ε => by
        rw [FminusIter_succ]
        exact FminusStep_nonneg_of_nonneg P R (fun ε hε => (hFinf ε hε).1)
          (fun s => (hnk s).1) ζ ε
      have hFp_le : ∀ ζ ε, FplusIter P R Finf (k + 1) ζ ε ≤
          A * Real.exp (-ε) / Real.sqrt (2 * Real.pi) := fun ζ ε => by
        rw [FplusIter_succ]
        exact FplusStep_le_bound_of_le P R hA (fun ε hε => (hFinf ε hε).2)
          hn_meas (fun s => (hnk s).1) (fun s => (hnk s).2) ζ ε
      have hFm_le : ∀ ζ ε, FminusIter P R Finf (k + 1) ζ ε ≤
          A * Real.exp (-ε) / Real.sqrt (2 * Real.pi) := fun ζ ε => by
        rw [FminusIter_succ]
        exact FminusStep_le_bound_of_le P R hA (fun ε hε => (hFinf ε hε).2)
          hn_meas (fun s => (hnk s).1) (fun s => (hnk s).2) ζ ε
      refine ⟨fun ζ => ⟨?_, ?_⟩, fun ζ ε => ⟨hFp_nn ζ ε, hFp_le ζ ε⟩,
        fun ζ ε => ⟨hFm_nn ζ ε, hFm_le ζ ε⟩⟩
      · rw [nIter_succ, densityOf_def]
        exact setIntegral_nonneg measurableSet_Ioi fun ε _ =>
          div_nonneg (add_nonneg (by simpa [FminusIter_succ] using hFm_nn ζ ε)
            (by simpa [FplusIter_succ] using hFp_nn ζ ε)) (Real.sqrt_nonneg _)
      · rw [nIter_succ]
        exact densityOf_le_bound P (measurable_FplusStep P R hFinf_meas hn_meas)
          (measurable_FminusStep P R hFinf_meas hn_meas)
          (fun z e => by simpa [FplusIter_succ] using hFp_nn z e)
          (fun z e => by simpa [FminusIter_succ] using hFm_nn z e)
          (fun z e => by simpa [FplusIter_succ] using hFp_le z e)
          (fun z e => by simpa [FminusIter_succ] using hFm_le z e) ζ

/-- Non-negativity of the outgoing iterates `F_+^k(ζ, ε) ≥ 0`. -/
lemma FplusIter_nonneg (P : Potential) (R : RelaxationTime) {Finf : ℝ → ℝ} {A : ℝ}
    (hFinf_meas : Measurable Finf) (hA : 0 ≤ A)
    (hFinf : ∀ ε > 0, 0 ≤ Finf (-Real.sqrt (2 * ε)) ∧
      Finf (-Real.sqrt (2 * ε)) ≤ A * Real.exp (-ε) / Real.sqrt (2 * Real.pi))
    (k : ℕ) (ζ ε : ℝ) :
    0 ≤ FplusIter P R Finf k ζ ε :=
  ((iter_nonneg_and_le P R hFinf_meas hA hFinf k).2.1 ζ ε).1

/-- Non-negativity of the incoming iterates `F_-^k(ζ, ε) ≥ 0`. -/
lemma FminusIter_nonneg (P : Potential) (R : RelaxationTime) {Finf : ℝ → ℝ} {A : ℝ}
    (hFinf_meas : Measurable Finf) (hA : 0 ≤ A)
    (hFinf : ∀ ε > 0, 0 ≤ Finf (-Real.sqrt (2 * ε)) ∧
      Finf (-Real.sqrt (2 * ε)) ≤ A * Real.exp (-ε) / Real.sqrt (2 * Real.pi))
    (k : ℕ) (ζ ε : ℝ) :
    0 ≤ FminusIter P R Finf k ζ ε :=
  ((iter_nonneg_and_le P R hFinf_meas hA hFinf k).2.2 ζ ε).1

/-- Non-negativity of the density iterates `n^k(ζ) ≥ 0`. -/
lemma nIter_nonneg (P : Potential) (R : RelaxationTime) {Finf : ℝ → ℝ} {A : ℝ}
    (hFinf_meas : Measurable Finf) (hA : 0 ≤ A)
    (hFinf : ∀ ε > 0, 0 ≤ Finf (-Real.sqrt (2 * ε)) ∧
      Finf (-Real.sqrt (2 * ε)) ≤ A * Real.exp (-ε) / Real.sqrt (2 * Real.pi))
    (k : ℕ) (ζ : ℝ) :
    0 ≤ nIter P R Finf k ζ :=
  ((iter_nonneg_and_le P R hFinf_meas hA hFinf k).1 ζ).1

/-- Maxwellian upper bound `F_+^k(ζ, ε) ≤ A exp(-ε) / √(2π)`. -/
lemma FplusIter_le_bound (P : Potential) (R : RelaxationTime) {Finf : ℝ → ℝ} {A : ℝ}
    (hFinf_meas : Measurable Finf) (hA : 0 ≤ A)
    (hFinf : ∀ ε > 0, 0 ≤ Finf (-Real.sqrt (2 * ε)) ∧
      Finf (-Real.sqrt (2 * ε)) ≤ A * Real.exp (-ε) / Real.sqrt (2 * Real.pi))
    (k : ℕ) (ζ ε : ℝ) :
    FplusIter P R Finf k ζ ε ≤ A * Real.exp (-ε) / Real.sqrt (2 * Real.pi) :=
  ((iter_nonneg_and_le P R hFinf_meas hA hFinf k).2.1 ζ ε).2

/-- Maxwellian upper bound `F_-^k(ζ, ε) ≤ A exp(-ε) / √(2π)`. -/
lemma FminusIter_le_bound (P : Potential) (R : RelaxationTime) {Finf : ℝ → ℝ} {A : ℝ}
    (hFinf_meas : Measurable Finf) (hA : 0 ≤ A)
    (hFinf : ∀ ε > 0, 0 ≤ Finf (-Real.sqrt (2 * ε)) ∧
      Finf (-Real.sqrt (2 * ε)) ≤ A * Real.exp (-ε) / Real.sqrt (2 * Real.pi))
    (k : ℕ) (ζ ε : ℝ) :
    FminusIter P R Finf k ζ ε ≤ A * Real.exp (-ε) / Real.sqrt (2 * Real.pi) :=
  ((iter_nonneg_and_le P R hFinf_meas hA hFinf k).2.2 ζ ε).2

/-- Equilibrium density upper bound `n^k(ζ) ≤ A exp(-W(ζ))`. -/
lemma nIter_le_bound (P : Potential) (R : RelaxationTime) {Finf : ℝ → ℝ} {A : ℝ}
    (hFinf_meas : Measurable Finf) (hA : 0 ≤ A)
    (hFinf : ∀ ε > 0, 0 ≤ Finf (-Real.sqrt (2 * ε)) ∧
      Finf (-Real.sqrt (2 * ε)) ≤ A * Real.exp (-ε) / Real.sqrt (2 * Real.pi))
    (k : ℕ) (ζ : ℝ) :
    nIter P R Finf k ζ ≤ A * Real.exp (-P.W ζ) :=
  ((iter_nonneg_and_le P R hFinf_meas hA hFinf k).1 ζ).2

/-- Vanishing of `n^k(ζ)` for `ζ ≤ 0`. -/
lemma nIter_eq_zero_of_nonpos (P : Potential) (R : RelaxationTime) (Finf : ℝ → ℝ)
    (k : ℕ) {ζ : ℝ} (hζ : ζ ≤ 0) :
    nIter P R Finf k ζ = 0 := by
  cases k with
  | zero => exact nIter_zero P R Finf ζ
  | succ k =>
      rw [nIter_succ, densityOf_def]
      have h0 : (fun ε => (FminusStep P R Finf (nIter P R Finf k) ζ ε +
          FplusStep P R Finf (nIter P R Finf k) ζ ε) / Real.sqrt (2 * (ε - P.W ζ))) =
          fun _ => 0 := by
        ext ε
        rw [FminusStep_eq_zero_of_nonpos P R Finf _ hζ ε,
          FplusStep_eq_zero_of_nonpos P R Finf _ hζ ε]
        simp
      rw [h0, integral_zero]

private lemma FplusStep_mono_of_le (P : Potential) (R : RelaxationTime) (Finf : ℝ → ℝ)
    {n₁ n₂ : ℝ → ℝ} {A : ℝ}
    (hn1_meas : Measurable n₁) (hn2_meas : Measurable n₂)
    (hn1_bd : ∀ s > 0, |n₁ s| ≤ A * Real.exp (-P.W s))
    (hn2_bd : ∀ s > 0, |n₂ s| ≤ A * Real.exp (-P.W s))
    (hle : ∀ s > 0, n₁ s ≤ n₂ s) (ζ ε : ℝ) :
    FplusStep P R Finf n₁ ζ ε ≤ FplusStep P R Finf n₂ ζ ε := by
  rw [FplusStep_def, FplusStep_def]
  refine add_le_add le_rfl ?_
  refine setIntegral_mono_on (integrableOn_Kplus_mul P R hn1_meas hn1_bd ζ ε)
    (integrableOn_Kplus_mul P R hn2_meas hn2_bd ζ ε) measurableSet_Ioi fun s hs => ?_
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (hle s (mem_Ioi.mp hs)) (Kplus_nonneg P R ζ s ε))
    (energyMaxwellian_pos P s ε).le

private lemma FminusStep_mono_of_le (P : Potential) (R : RelaxationTime) (Finf : ℝ → ℝ)
    {n₁ n₂ : ℝ → ℝ} {A : ℝ}
    (hn1_meas : Measurable n₁) (hn2_meas : Measurable n₂)
    (hn1_bd : ∀ s > 0, |n₁ s| ≤ A * Real.exp (-P.W s))
    (hn2_bd : ∀ s > 0, |n₂ s| ≤ A * Real.exp (-P.W s))
    (hle : ∀ s > 0, n₁ s ≤ n₂ s) (ζ ε : ℝ) :
    FminusStep P R Finf n₁ ζ ε ≤ FminusStep P R Finf n₂ ζ ε := by
  rw [FminusStep_def, FminusStep_def]
  refine add_le_add le_rfl ?_
  refine setIntegral_mono_on (integrableOn_Kminus_mul P R hn1_meas hn1_bd ζ ε)
    (integrableOn_Kminus_mul P R hn2_meas hn2_bd ζ ε) measurableSet_Ioi fun s hs => ?_
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (hle s (mem_Ioi.mp hs)) (Kminus_nonneg P R ζ s ε))
    (energyMaxwellian_pos P s ε).le

private lemma nIter_le_succ (P : Potential) (R : RelaxationTime) {Finf : ℝ → ℝ} {A : ℝ}
    (hFinf_meas : Measurable Finf) (hA : 0 ≤ A)
    (hFinf : ∀ ε > 0, 0 ≤ Finf (-Real.sqrt (2 * ε)) ∧
      Finf (-Real.sqrt (2 * ε)) ≤ A * Real.exp (-ε) / Real.sqrt (2 * Real.pi)) :
    ∀ k : ℕ, ∀ ζ, nIter P R Finf k ζ ≤ nIter P R Finf (k + 1) ζ
  | 0, ζ => by
      rw [nIter_zero]
      exact nIter_nonneg P R hFinf_meas hA hFinf 1 ζ
  | k + 1, ζ => by
      have ih : ∀ s, nIter P R Finf k s ≤ nIter P R Finf (k + 1) s :=
        nIter_le_succ P R hFinf_meas hA hFinf k
      have habs : ∀ j s, 0 < s → |nIter P R Finf j s| ≤ A * Real.exp (-P.W s) := fun j s _ => by
        rw [abs_of_nonneg (nIter_nonneg P R hFinf_meas hA hFinf j s)]
        exact nIter_le_bound P R hFinf_meas hA hFinf j s
      have hFp_le : ∀ ε, FplusStep P R Finf (nIter P R Finf k) ζ ε ≤
          FplusStep P R Finf (nIter P R Finf (k + 1)) ζ ε := fun ε =>
        FplusStep_mono_of_le P R Finf (measurable_nIter P R hFinf_meas k)
          (measurable_nIter P R hFinf_meas (k + 1)) (habs k) (habs (k + 1)) (fun s _ => ih s) ζ ε
      have hFm_le : ∀ ε, FminusStep P R Finf (nIter P R Finf k) ζ ε ≤
          FminusStep P R Finf (nIter P R Finf (k + 1)) ζ ε := fun ε =>
        FminusStep_mono_of_le P R Finf (measurable_nIter P R hFinf_meas k)
          (measurable_nIter P R hFinf_meas (k + 1)) (habs k) (habs (k + 1)) (fun s _ => ih s) ζ ε
      have hint : ∀ j, IntegrableOn (fun ε =>
          (FminusStep P R Finf (nIter P R Finf j) ζ ε +
            FplusStep P R Finf (nIter P R Finf j) ζ ε) /
          Real.sqrt (2 * (ε - P.W ζ))) (Ioi (P.W ζ)) := fun j =>
        integrableOn_density_integrand P
          (measurable_FplusStep P R hFinf_meas (measurable_nIter P R hFinf_meas j))
          (measurable_FminusStep P R hFinf_meas (measurable_nIter P R hFinf_meas j))
          (fun z e => by simpa [FplusIter_succ] using
            FplusIter_nonneg P R hFinf_meas hA hFinf (j + 1) z e)
          (fun z e => by simpa [FminusIter_succ] using
            FminusIter_nonneg P R hFinf_meas hA hFinf (j + 1) z e)
          (fun z e => by simpa [FplusIter_succ] using
            FplusIter_le_bound P R hFinf_meas hA hFinf (j + 1) z e)
          (fun z e => by simpa [FminusIter_succ] using
            FminusIter_le_bound P R hFinf_meas hA hFinf (j + 1) z e) ζ
      rw [nIter_succ, nIter_succ, densityOf_def, densityOf_def]
      refine setIntegral_mono_on (hint k) (hint (k + 1)) measurableSet_Ioi fun ε _ => ?_
      exact div_le_div_of_nonneg_right (add_le_add (hFm_le ε) (hFp_le ε)) (Real.sqrt_nonneg _)

/-- Monotonicity of the density iterates: `k ≤ m → n^k(ζ) ≤ n^m(ζ)`. -/
lemma nIter_mono (P : Potential) (R : RelaxationTime) {Finf : ℝ → ℝ} {A : ℝ}
    (hFinf_meas : Measurable Finf) (hA : 0 ≤ A)
    (hFinf : ∀ ε > 0, 0 ≤ Finf (-Real.sqrt (2 * ε)) ∧
      Finf (-Real.sqrt (2 * ε)) ≤ A * Real.exp (-ε) / Real.sqrt (2 * Real.pi))
    {k m : ℕ} (hkm : k ≤ m) (ζ : ℝ) :
    nIter P R Finf k ζ ≤ nIter P R Finf m ζ :=
  monotone_nat_of_le_succ (fun j => nIter_le_succ P R hFinf_meas hA hFinf j ζ) hkm

/-- Monotonicity of the outgoing iterates: `k ≤ m → F_+^k(ζ, ε) ≤ F_+^m(ζ, ε)`. -/
lemma FplusIter_mono (P : Potential) (R : RelaxationTime) {Finf : ℝ → ℝ} {A : ℝ}
    (hFinf_meas : Measurable Finf) (hA : 0 ≤ A)
    (hFinf : ∀ ε > 0, 0 ≤ Finf (-Real.sqrt (2 * ε)) ∧
      Finf (-Real.sqrt (2 * ε)) ≤ A * Real.exp (-ε) / Real.sqrt (2 * Real.pi))
    {k m : ℕ} (hkm : k ≤ m) (ζ ε : ℝ) :
    FplusIter P R Finf k ζ ε ≤ FplusIter P R Finf m ζ ε := by
  refine monotone_nat_of_le_succ (f := fun j => FplusIter P R Finf j ζ ε) (fun j => ?_) hkm
  cases j with
  | zero =>
      rw [FplusIter_zero]
      exact FplusIter_nonneg P R hFinf_meas hA hFinf 1 ζ ε
  | succ j =>
      rw [FplusIter_succ, FplusIter_succ]
      have habs : ∀ i s, 0 < s → |nIter P R Finf i s| ≤ A * Real.exp (-P.W s) := fun i s _ => by
        rw [abs_of_nonneg (nIter_nonneg P R hFinf_meas hA hFinf i s)]
        exact nIter_le_bound P R hFinf_meas hA hFinf i s
      exact FplusStep_mono_of_le P R Finf (measurable_nIter P R hFinf_meas j)
        (measurable_nIter P R hFinf_meas (j + 1)) (habs j) (habs (j + 1))
        (fun s _ => nIter_le_succ P R hFinf_meas hA hFinf j s) ζ ε

/-- Monotonicity of the incoming iterates: `k ≤ m → F_-^k(ζ, ε) ≤ F_-^m(ζ, ε)`. -/
lemma FminusIter_mono (P : Potential) (R : RelaxationTime) {Finf : ℝ → ℝ} {A : ℝ}
    (hFinf_meas : Measurable Finf) (hA : 0 ≤ A)
    (hFinf : ∀ ε > 0, 0 ≤ Finf (-Real.sqrt (2 * ε)) ∧
      Finf (-Real.sqrt (2 * ε)) ≤ A * Real.exp (-ε) / Real.sqrt (2 * Real.pi))
    {k m : ℕ} (hkm : k ≤ m) (ζ ε : ℝ) :
    FminusIter P R Finf k ζ ε ≤ FminusIter P R Finf m ζ ε := by
  refine monotone_nat_of_le_succ (f := fun j => FminusIter P R Finf j ζ ε) (fun j => ?_) hkm
  cases j with
  | zero =>
      rw [FminusIter_zero]
      exact FminusIter_nonneg P R hFinf_meas hA hFinf 1 ζ ε
  | succ j =>
      rw [FminusIter_succ, FminusIter_succ]
      have habs : ∀ i s, 0 < s → |nIter P R Finf i s| ≤ A * Real.exp (-P.W s) := fun i s _ => by
        rw [abs_of_nonneg (nIter_nonneg P R hFinf_meas hA hFinf i s)]
        exact nIter_le_bound P R hFinf_meas hA hFinf i s
      exact FminusStep_mono_of_le P R Finf (measurable_nIter P R hFinf_meas j)
        (measurable_nIter P R hFinf_meas (j + 1)) (habs j) (habs (j + 1))
        (fun s _ => nIter_le_succ P R hFinf_meas hA hFinf j s) ζ ε

/-- Lemma 2 (`lem-monoton`): under `0 ≤ F_∞(-√(2ε)) ≤ A exp(-ε) / √(2π)`, the sequences
`F_+^k`, `F_-^k`, and `n^k` are non-negative, non-decreasing in `k`, and satisfy the uniform
Maxwellian bounds `F_±^k(ζ, ε) ≤ A exp(-ε) / √(2π)` and `n^k(ζ) ≤ A exp(-W(ζ))`. -/
theorem lem_monoton (P : Potential) (R : RelaxationTime) {Finf : ℝ → ℝ} {A : ℝ}
    (hFinf_meas : Measurable Finf) (hA : 0 ≤ A)
    (hFinf : ∀ ε > 0, 0 ≤ Finf (-Real.sqrt (2 * ε)) ∧
      Finf (-Real.sqrt (2 * ε)) ≤ A * Real.exp (-ε) / Real.sqrt (2 * Real.pi)) :
    (∀ k m, k ≤ m → ∀ ζ ε,
      0 ≤ FplusIter P R Finf k ζ ε ∧
      FplusIter P R Finf k ζ ε ≤ FplusIter P R Finf m ζ ε ∧
      FplusIter P R Finf m ζ ε ≤ A * Real.exp (-ε) / Real.sqrt (2 * Real.pi)) ∧
    (∀ k m, k ≤ m → ∀ ζ ε,
      0 ≤ FminusIter P R Finf k ζ ε ∧
      FminusIter P R Finf k ζ ε ≤ FminusIter P R Finf m ζ ε ∧
      FminusIter P R Finf m ζ ε ≤ A * Real.exp (-ε) / Real.sqrt (2 * Real.pi)) ∧
    (∀ k m, k ≤ m → ∀ ζ,
      0 ≤ nIter P R Finf k ζ ∧
      nIter P R Finf k ζ ≤ nIter P R Finf m ζ ∧
      nIter P R Finf m ζ ≤ A * Real.exp (-P.W ζ)) :=
  ⟨fun k m hkm ζ ε => ⟨FplusIter_nonneg P R hFinf_meas hA hFinf k ζ ε,
      FplusIter_mono P R hFinf_meas hA hFinf hkm ζ ε,
      FplusIter_le_bound P R hFinf_meas hA hFinf m ζ ε⟩,
    fun k m hkm ζ ε => ⟨FminusIter_nonneg P R hFinf_meas hA hFinf k ζ ε,
      FminusIter_mono P R hFinf_meas hA hFinf hkm ζ ε,
      FminusIter_le_bound P R hFinf_meas hA hFinf m ζ ε⟩,
    fun k m hkm ζ => ⟨nIter_nonneg P R hFinf_meas hA hFinf k ζ,
      nIter_mono P R hFinf_meas hA hFinf hkm ζ,
      nIter_le_bound P R hFinf_meas hA hFinf m ζ⟩⟩

/-! ### Monotone limits and fixed-point equations -/

/-- Monotone limit `F_+(ζ, ε) = sup_k F_+^k(ζ, ε)` of the outgoing iterates. -/
noncomputable def FplusLim (P : Potential) (R : RelaxationTime) (Finf : ℝ → ℝ) (ζ ε : ℝ) : ℝ :=
  ⨆ k, FplusIter P R Finf k ζ ε

/-- Monotone limit `F_-(ζ, ε) = sup_k F_-^k(ζ, ε)` of the incoming iterates. -/
noncomputable def FminusLim (P : Potential) (R : RelaxationTime) (Finf : ℝ → ℝ) (ζ ε : ℝ) : ℝ :=
  ⨆ k, FminusIter P R Finf k ζ ε

/-- Monotone limit `n(ζ) = sup_k n^k(ζ)` of the density iterates. -/
noncomputable def nLim (P : Potential) (R : RelaxationTime) (Finf : ℝ → ℝ) (ζ : ℝ) : ℝ :=
  ⨆ k, nIter P R Finf k ζ

lemma FplusLim_def (P : Potential) (R : RelaxationTime) (Finf : ℝ → ℝ) (ζ ε : ℝ) :
    FplusLim P R Finf ζ ε = ⨆ k, FplusIter P R Finf k ζ ε := by rw [FplusLim]

lemma FminusLim_def (P : Potential) (R : RelaxationTime) (Finf : ℝ → ℝ) (ζ ε : ℝ) :
    FminusLim P R Finf ζ ε = ⨆ k, FminusIter P R Finf k ζ ε := by rw [FminusLim]

lemma nLim_def (P : Potential) (R : RelaxationTime) (Finf : ℝ → ℝ) (ζ : ℝ) :
    nLim P R Finf ζ = ⨆ k, nIter P R Finf k ζ := by rw [nLim]

private lemma bddAbove_FplusIter (P : Potential) (R : RelaxationTime) {Finf : ℝ → ℝ} {A : ℝ}
    (hFinf_meas : Measurable Finf) (hA : 0 ≤ A)
    (hFinf : ∀ ε > 0, 0 ≤ Finf (-Real.sqrt (2 * ε)) ∧
      Finf (-Real.sqrt (2 * ε)) ≤ A * Real.exp (-ε) / Real.sqrt (2 * Real.pi))
    (ζ ε : ℝ) :
    BddAbove (range fun k => FplusIter P R Finf k ζ ε) :=
  ⟨A * Real.exp (-ε) / Real.sqrt (2 * Real.pi), by
    rintro _ ⟨k, rfl⟩
    exact FplusIter_le_bound P R hFinf_meas hA hFinf k ζ ε⟩

private lemma bddAbove_FminusIter (P : Potential) (R : RelaxationTime) {Finf : ℝ → ℝ} {A : ℝ}
    (hFinf_meas : Measurable Finf) (hA : 0 ≤ A)
    (hFinf : ∀ ε > 0, 0 ≤ Finf (-Real.sqrt (2 * ε)) ∧
      Finf (-Real.sqrt (2 * ε)) ≤ A * Real.exp (-ε) / Real.sqrt (2 * Real.pi))
    (ζ ε : ℝ) :
    BddAbove (range fun k => FminusIter P R Finf k ζ ε) :=
  ⟨A * Real.exp (-ε) / Real.sqrt (2 * Real.pi), by
    rintro _ ⟨k, rfl⟩
    exact FminusIter_le_bound P R hFinf_meas hA hFinf k ζ ε⟩

private lemma bddAbove_nIter (P : Potential) (R : RelaxationTime) {Finf : ℝ → ℝ} {A : ℝ}
    (hFinf_meas : Measurable Finf) (hA : 0 ≤ A)
    (hFinf : ∀ ε > 0, 0 ≤ Finf (-Real.sqrt (2 * ε)) ∧
      Finf (-Real.sqrt (2 * ε)) ≤ A * Real.exp (-ε) / Real.sqrt (2 * Real.pi))
    (ζ : ℝ) :
    BddAbove (range fun k => nIter P R Finf k ζ) :=
  ⟨A * Real.exp (-P.W ζ), by
    rintro _ ⟨k, rfl⟩
    exact nIter_le_bound P R hFinf_meas hA hFinf k ζ⟩

/-- Pointwise convergence `F_+^k(ζ, ε) → F_+(ζ, ε)` as `k → ∞`. -/
lemma tendsto_FplusIter (P : Potential) (R : RelaxationTime) {Finf : ℝ → ℝ} {A : ℝ}
    (hFinf_meas : Measurable Finf) (hA : 0 ≤ A)
    (hFinf : ∀ ε > 0, 0 ≤ Finf (-Real.sqrt (2 * ε)) ∧
      Finf (-Real.sqrt (2 * ε)) ≤ A * Real.exp (-ε) / Real.sqrt (2 * Real.pi))
    (ζ ε : ℝ) :
    Tendsto (fun k => FplusIter P R Finf k ζ ε) atTop (𝓝 (FplusLim P R Finf ζ ε)) := by
  rw [FplusLim_def]
  exact tendsto_atTop_ciSup (fun _ _ h => FplusIter_mono P R hFinf_meas hA hFinf h ζ ε)
    (bddAbove_FplusIter P R hFinf_meas hA hFinf ζ ε)

/-- Pointwise convergence `F_-^k(ζ, ε) → F_-(ζ, ε)` as `k → ∞`. -/
lemma tendsto_FminusIter (P : Potential) (R : RelaxationTime) {Finf : ℝ → ℝ} {A : ℝ}
    (hFinf_meas : Measurable Finf) (hA : 0 ≤ A)
    (hFinf : ∀ ε > 0, 0 ≤ Finf (-Real.sqrt (2 * ε)) ∧
      Finf (-Real.sqrt (2 * ε)) ≤ A * Real.exp (-ε) / Real.sqrt (2 * Real.pi))
    (ζ ε : ℝ) :
    Tendsto (fun k => FminusIter P R Finf k ζ ε) atTop (𝓝 (FminusLim P R Finf ζ ε)) := by
  rw [FminusLim_def]
  exact tendsto_atTop_ciSup (fun _ _ h => FminusIter_mono P R hFinf_meas hA hFinf h ζ ε)
    (bddAbove_FminusIter P R hFinf_meas hA hFinf ζ ε)

/-- Pointwise convergence `n^k(ζ) → n(ζ)` as `k → ∞`. -/
lemma tendsto_nIter (P : Potential) (R : RelaxationTime) {Finf : ℝ → ℝ} {A : ℝ}
    (hFinf_meas : Measurable Finf) (hA : 0 ≤ A)
    (hFinf : ∀ ε > 0, 0 ≤ Finf (-Real.sqrt (2 * ε)) ∧
      Finf (-Real.sqrt (2 * ε)) ≤ A * Real.exp (-ε) / Real.sqrt (2 * Real.pi))
    (ζ : ℝ) :
    Tendsto (fun k => nIter P R Finf k ζ) atTop (𝓝 (nLim P R Finf ζ)) := by
  rw [nLim_def]
  exact tendsto_atTop_ciSup (fun _ _ h => nIter_mono P R hFinf_meas hA hFinf h ζ)
    (bddAbove_nIter P R hFinf_meas hA hFinf ζ)

/-- Upper bound `F_+^k(ζ, ε) ≤ F_+(ζ, ε)` for every `k`. -/
lemma FplusIter_le_lim (P : Potential) (R : RelaxationTime) {Finf : ℝ → ℝ} {A : ℝ}
    (hFinf_meas : Measurable Finf) (hA : 0 ≤ A)
    (hFinf : ∀ ε > 0, 0 ≤ Finf (-Real.sqrt (2 * ε)) ∧
      Finf (-Real.sqrt (2 * ε)) ≤ A * Real.exp (-ε) / Real.sqrt (2 * Real.pi))
    (k : ℕ) (ζ ε : ℝ) :
    FplusIter P R Finf k ζ ε ≤ FplusLim P R Finf ζ ε := by
  rw [FplusLim_def]
  exact le_ciSup (bddAbove_FplusIter P R hFinf_meas hA hFinf ζ ε) k

/-- Upper bound `F_-^k(ζ, ε) ≤ F_-(ζ, ε)` for every `k`. -/
lemma FminusIter_le_lim (P : Potential) (R : RelaxationTime) {Finf : ℝ → ℝ} {A : ℝ}
    (hFinf_meas : Measurable Finf) (hA : 0 ≤ A)
    (hFinf : ∀ ε > 0, 0 ≤ Finf (-Real.sqrt (2 * ε)) ∧
      Finf (-Real.sqrt (2 * ε)) ≤ A * Real.exp (-ε) / Real.sqrt (2 * Real.pi))
    (k : ℕ) (ζ ε : ℝ) :
    FminusIter P R Finf k ζ ε ≤ FminusLim P R Finf ζ ε := by
  rw [FminusLim_def]
  exact le_ciSup (bddAbove_FminusIter P R hFinf_meas hA hFinf ζ ε) k

/-- Upper bound `n^k(ζ) ≤ n(ζ)` for every `k`. -/
lemma nIter_le_lim (P : Potential) (R : RelaxationTime) {Finf : ℝ → ℝ} {A : ℝ}
    (hFinf_meas : Measurable Finf) (hA : 0 ≤ A)
    (hFinf : ∀ ε > 0, 0 ≤ Finf (-Real.sqrt (2 * ε)) ∧
      Finf (-Real.sqrt (2 * ε)) ≤ A * Real.exp (-ε) / Real.sqrt (2 * Real.pi))
    (k : ℕ) (ζ : ℝ) :
    nIter P R Finf k ζ ≤ nLim P R Finf ζ := by
  rw [nLim_def]
  exact le_ciSup (bddAbove_nIter P R hFinf_meas hA hFinf ζ) k

/-- Non-negativity of the limit `F_+(ζ, ε) ≥ 0`. -/
lemma FplusLim_nonneg (P : Potential) (R : RelaxationTime) {Finf : ℝ → ℝ} {A : ℝ}
    (hFinf_meas : Measurable Finf) (hA : 0 ≤ A)
    (hFinf : ∀ ε > 0, 0 ≤ Finf (-Real.sqrt (2 * ε)) ∧
      Finf (-Real.sqrt (2 * ε)) ≤ A * Real.exp (-ε) / Real.sqrt (2 * Real.pi))
    (ζ ε : ℝ) :
    0 ≤ FplusLim P R Finf ζ ε := by
  simpa [FplusIter_zero] using FplusIter_le_lim P R hFinf_meas hA hFinf 0 ζ ε

/-- Non-negativity of the limit `F_-(ζ, ε) ≥ 0`. -/
lemma FminusLim_nonneg (P : Potential) (R : RelaxationTime) {Finf : ℝ → ℝ} {A : ℝ}
    (hFinf_meas : Measurable Finf) (hA : 0 ≤ A)
    (hFinf : ∀ ε > 0, 0 ≤ Finf (-Real.sqrt (2 * ε)) ∧
      Finf (-Real.sqrt (2 * ε)) ≤ A * Real.exp (-ε) / Real.sqrt (2 * Real.pi))
    (ζ ε : ℝ) :
    0 ≤ FminusLim P R Finf ζ ε := by
  simpa [FminusIter_zero] using FminusIter_le_lim P R hFinf_meas hA hFinf 0 ζ ε

/-- Non-negativity of the limit density `n(ζ) ≥ 0`. -/
lemma nLim_nonneg (P : Potential) (R : RelaxationTime) {Finf : ℝ → ℝ} {A : ℝ}
    (hFinf_meas : Measurable Finf) (hA : 0 ≤ A)
    (hFinf : ∀ ε > 0, 0 ≤ Finf (-Real.sqrt (2 * ε)) ∧
      Finf (-Real.sqrt (2 * ε)) ≤ A * Real.exp (-ε) / Real.sqrt (2 * Real.pi))
    (ζ : ℝ) :
    0 ≤ nLim P R Finf ζ := by
  simpa [nIter_zero] using nIter_le_lim P R hFinf_meas hA hFinf 0 ζ

/-- Maxwellian upper bound `F_+(ζ, ε) ≤ A exp(-ε) / √(2π)`. -/
lemma FplusLim_le_bound (P : Potential) (R : RelaxationTime) {Finf : ℝ → ℝ} {A : ℝ}
    (hFinf_meas : Measurable Finf) (hA : 0 ≤ A)
    (hFinf : ∀ ε > 0, 0 ≤ Finf (-Real.sqrt (2 * ε)) ∧
      Finf (-Real.sqrt (2 * ε)) ≤ A * Real.exp (-ε) / Real.sqrt (2 * Real.pi))
    (ζ ε : ℝ) :
    FplusLim P R Finf ζ ε ≤ A * Real.exp (-ε) / Real.sqrt (2 * Real.pi) := by
  rw [FplusLim_def]
  exact ciSup_le fun k => FplusIter_le_bound P R hFinf_meas hA hFinf k ζ ε

/-- Maxwellian upper bound `F_-(ζ, ε) ≤ A exp(-ε) / √(2π)`. -/
lemma FminusLim_le_bound (P : Potential) (R : RelaxationTime) {Finf : ℝ → ℝ} {A : ℝ}
    (hFinf_meas : Measurable Finf) (hA : 0 ≤ A)
    (hFinf : ∀ ε > 0, 0 ≤ Finf (-Real.sqrt (2 * ε)) ∧
      Finf (-Real.sqrt (2 * ε)) ≤ A * Real.exp (-ε) / Real.sqrt (2 * Real.pi))
    (ζ ε : ℝ) :
    FminusLim P R Finf ζ ε ≤ A * Real.exp (-ε) / Real.sqrt (2 * Real.pi) := by
  rw [FminusLim_def]
  exact ciSup_le fun k => FminusIter_le_bound P R hFinf_meas hA hFinf k ζ ε

/-- Equilibrium density upper bound `n(ζ) ≤ A exp(-W(ζ))`. -/
lemma nLim_le_bound (P : Potential) (R : RelaxationTime) {Finf : ℝ → ℝ} {A : ℝ}
    (hFinf_meas : Measurable Finf) (hA : 0 ≤ A)
    (hFinf : ∀ ε > 0, 0 ≤ Finf (-Real.sqrt (2 * ε)) ∧
      Finf (-Real.sqrt (2 * ε)) ≤ A * Real.exp (-ε) / Real.sqrt (2 * Real.pi))
    (ζ : ℝ) :
    nLim P R Finf ζ ≤ A * Real.exp (-P.W ζ) := by
  rw [nLim_def]
  exact ciSup_le fun k => nIter_le_bound P R hFinf_meas hA hFinf k ζ

/-- Vanishing of the limit density `n(ζ) = 0` for `ζ ≤ 0`. -/
lemma nLim_eq_zero_of_nonpos (P : Potential) (R : RelaxationTime) (Finf : ℝ → ℝ)
    {ζ : ℝ} (hζ : ζ ≤ 0) :
    nLim P R Finf ζ = 0 := by
  rw [nLim_def]
  simp [nIter_eq_zero_of_nonpos P R Finf _ hζ]

/-- Joint measurability of `FplusLim`. -/
lemma measurable_FplusLim (P : Potential) (R : RelaxationTime) {Finf : ℝ → ℝ}
    (hFinf_meas : Measurable Finf) :
    Measurable (Function.uncurry (FplusLim P R Finf)) := by
  have hfun : Function.uncurry (FplusLim P R Finf) =
      fun p => ⨆ k, Function.uncurry (FplusIter P R Finf k) p := by
    ext ⟨ζ, ε⟩; simp [FplusLim_def]
  rw [hfun]
  exact Measurable.iSup fun k => measurable_FplusIter P R hFinf_meas k

/-- Joint measurability of `FminusLim`. -/
lemma measurable_FminusLim (P : Potential) (R : RelaxationTime) {Finf : ℝ → ℝ}
    (hFinf_meas : Measurable Finf) :
    Measurable (Function.uncurry (FminusLim P R Finf)) := by
  have hfun : Function.uncurry (FminusLim P R Finf) =
      fun p => ⨆ k, Function.uncurry (FminusIter P R Finf k) p := by
    ext ⟨ζ, ε⟩; simp [FminusLim_def]
  rw [hfun]
  exact Measurable.iSup fun k => measurable_FminusIter P R hFinf_meas k

/-- Measurability of `nLim`. -/
lemma measurable_nLim (P : Potential) (R : RelaxationTime) {Finf : ℝ → ℝ}
    (hFinf_meas : Measurable Finf) :
    Measurable (nLim P R Finf) := by
  have hfun : nLim P R Finf = fun ζ => ⨆ k, nIter P R Finf k ζ := by
    ext ζ; exact nLim_def P R Finf ζ
  rw [hfun]
  exact Measurable.iSup fun k => measurable_nIter P R hFinf_meas k

/-- Fixed-point identity `F_+(ζ, ε) = FplusStep P R Finf n ζ ε` via dominated convergence. -/
lemma FplusLim_eq_step (P : Potential) (R : RelaxationTime) {Finf : ℝ → ℝ} {A : ℝ}
    (hFinf_meas : Measurable Finf) (hA : 0 ≤ A)
    (hFinf : ∀ ε > 0, 0 ≤ Finf (-Real.sqrt (2 * ε)) ∧
      Finf (-Real.sqrt (2 * ε)) ≤ A * Real.exp (-ε) / Real.sqrt (2 * Real.pi))
    (ζ ε : ℝ) :
    FplusLim P R Finf ζ ε = FplusStep P R Finf (nLim P R Finf) ζ ε := by
  have hlim_lhs : Tendsto (fun k => FplusIter P R Finf (k + 1) ζ ε) atTop
      (𝓝 (FplusLim P R Finf ζ ε)) :=
    (tendsto_FplusIter P R hFinf_meas hA hFinf ζ ε).comp (tendsto_add_atTop_nat 1)
  have hint_lim : Tendsto
      (fun k => ∫ s in Ioi (0 : ℝ),
        Kplus P R ζ s ε * nIter P R Finf k s * energyMaxwellian P s ε)
      atTop
      (𝓝 (∫ s in Ioi (0 : ℝ),
        Kplus P R ζ s ε * nLim P R Finf s * energyMaxwellian P s ε)) := by
    set M : ℝ := A * Real.exp (-ε) / Real.sqrt (2 * Real.pi)
    refine tendsto_integral_of_dominated_convergence (fun s => Kplus P R ζ s ε * M)
      (fun k => ?_) ((integrableOn_Kplus P R ζ ε).mul_const M) (fun k => ?_) ?_
    · have habs : ∀ s > 0, |nIter P R Finf k s| ≤ A * Real.exp (-P.W s) := fun s _ => by
        rw [abs_of_nonneg (nIter_nonneg P R hFinf_meas hA hFinf k s)]
        exact nIter_le_bound P R hFinf_meas hA hFinf k s
      exact (integrableOn_Kplus_mul P R (measurable_nIter P R hFinf_meas k) habs ζ ε)
        |>.aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s _
      have hnn : 0 ≤ Kplus P R ζ s ε * nIter P R Finf k s * energyMaxwellian P s ε :=
        mul_nonneg (mul_nonneg (Kplus_nonneg P R ζ s ε)
          (nIter_nonneg P R hFinf_meas hA hFinf k s)) (energyMaxwellian_pos P s ε).le
      rw [Real.norm_of_nonneg hnn, mul_assoc]
      exact mul_le_mul_of_nonneg_left
        (n_mul_energyMaxwellian_le P (nIter_le_bound P R hFinf_meas hA hFinf k s))
        (Kplus_nonneg P R ζ s ε)
    · filter_upwards with s
      exact ((tendsto_const_nhds.mul (tendsto_nIter P R hFinf_meas hA hFinf s)).mul
        tendsto_const_nhds)
  have hlim_rhs : Tendsto (fun k => FplusIter P R Finf (k + 1) ζ ε) atTop
      (𝓝 (FplusStep P R Finf (nLim P R Finf) ζ ε)) := by
    have hrew : (fun k => FplusIter P R Finf (k + 1) ζ ε) =
        fun k => (if 0 < ε ∧ P.ζa ε ≤ ζ then
            θ P R (P.ζa ε) ζ ε * θInf P R (P.ζa ε) ε * Finf (-Real.sqrt (2 * ε)) else 0) +
          ∫ s in Ioi (0 : ℝ), Kplus P R ζ s ε * nIter P R Finf k s * energyMaxwellian P s ε := by
      ext k; rw [FplusIter_succ, FplusStep_def]
    rw [hrew, FplusStep_def]
    exact tendsto_const_nhds.add hint_lim
  exact tendsto_nhds_unique hlim_lhs hlim_rhs

/-- Fixed-point identity `F_-(ζ, ε) = FminusStep P R Finf n ζ ε` via dominated convergence. -/
lemma FminusLim_eq_step (P : Potential) (R : RelaxationTime) {Finf : ℝ → ℝ} {A : ℝ}
    (hFinf_meas : Measurable Finf) (hA : 0 ≤ A)
    (hFinf : ∀ ε > 0, 0 ≤ Finf (-Real.sqrt (2 * ε)) ∧
      Finf (-Real.sqrt (2 * ε)) ≤ A * Real.exp (-ε) / Real.sqrt (2 * Real.pi))
    (ζ ε : ℝ) :
    FminusLim P R Finf ζ ε = FminusStep P R Finf (nLim P R Finf) ζ ε := by
  have hlim_lhs : Tendsto (fun k => FminusIter P R Finf (k + 1) ζ ε) atTop
      (𝓝 (FminusLim P R Finf ζ ε)) :=
    (tendsto_FminusIter P R hFinf_meas hA hFinf ζ ε).comp (tendsto_add_atTop_nat 1)
  have hint_lim : Tendsto
      (fun k => ∫ s in Ioi (0 : ℝ),
        Kminus P R ζ s ε * nIter P R Finf k s * energyMaxwellian P s ε)
      atTop
      (𝓝 (∫ s in Ioi (0 : ℝ),
        Kminus P R ζ s ε * nLim P R Finf s * energyMaxwellian P s ε)) := by
    set M : ℝ := A * Real.exp (-ε) / Real.sqrt (2 * Real.pi)
    refine tendsto_integral_of_dominated_convergence (fun s => Kminus P R ζ s ε * M)
      (fun k => ?_) ((integrableOn_Kminus P R ζ ε).mul_const M) (fun k => ?_) ?_
    · have habs : ∀ s > 0, |nIter P R Finf k s| ≤ A * Real.exp (-P.W s) := fun s _ => by
        rw [abs_of_nonneg (nIter_nonneg P R hFinf_meas hA hFinf k s)]
        exact nIter_le_bound P R hFinf_meas hA hFinf k s
      exact (integrableOn_Kminus_mul P R (measurable_nIter P R hFinf_meas k) habs ζ ε)
        |>.aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s _
      have hnn : 0 ≤ Kminus P R ζ s ε * nIter P R Finf k s * energyMaxwellian P s ε :=
        mul_nonneg (mul_nonneg (Kminus_nonneg P R ζ s ε)
          (nIter_nonneg P R hFinf_meas hA hFinf k s)) (energyMaxwellian_pos P s ε).le
      rw [Real.norm_of_nonneg hnn, mul_assoc]
      exact mul_le_mul_of_nonneg_left
        (n_mul_energyMaxwellian_le P (nIter_le_bound P R hFinf_meas hA hFinf k s))
        (Kminus_nonneg P R ζ s ε)
    · filter_upwards with s
      exact ((tendsto_const_nhds.mul (tendsto_nIter P R hFinf_meas hA hFinf s)).mul
        tendsto_const_nhds)
  have hlim_rhs : Tendsto (fun k => FminusIter P R Finf (k + 1) ζ ε) atTop
      (𝓝 (FminusStep P R Finf (nLim P R Finf) ζ ε)) := by
    have hrew : (fun k => FminusIter P R Finf (k + 1) ζ ε) =
        fun k => (if 0 < ε ∧ P.ζa ε ≤ ζ then
            θInf P R ζ ε * Finf (-Real.sqrt (2 * ε)) else 0) +
          ∫ s in Ioi (0 : ℝ), Kminus P R ζ s ε * nIter P R Finf k s * energyMaxwellian P s ε := by
      ext k; rw [FminusIter_succ, FminusStep_def]
    rw [hrew, FminusStep_def]
    exact tendsto_const_nhds.add hint_lim
  exact tendsto_nhds_unique hlim_lhs hlim_rhs

/-- Density fixed-point identity `n(ζ) = densityOf P F_+ F_- ζ` for all `ζ : ℝ`. -/
lemma nLim_eq_density (P : Potential) (R : RelaxationTime) {Finf : ℝ → ℝ} {A : ℝ}
    (hFinf_meas : Measurable Finf) (hA : 0 ≤ A)
    (hFinf : ∀ ε > 0, 0 ≤ Finf (-Real.sqrt (2 * ε)) ∧
      Finf (-Real.sqrt (2 * ε)) ≤ A * Real.exp (-ε) / Real.sqrt (2 * Real.pi))
    (ζ : ℝ) :
    nLim P R Finf ζ = densityOf P (FplusLim P R Finf) (FminusLim P R Finf) ζ := by
  have hlim_lhs : Tendsto (fun k => nIter P R Finf (k + 1) ζ) atTop (𝓝 (nLim P R Finf ζ)) :=
    (tendsto_nIter P R hFinf_meas hA hFinf ζ).comp (tendsto_add_atTop_nat 1)
  set C : ℝ := 2 * A / Real.sqrt (2 * Real.pi)
  have hlim_rhs : Tendsto (fun k => nIter P R Finf (k + 1) ζ) atTop
      (𝓝 (densityOf P (FplusLim P R Finf) (FminusLim P R Finf) ζ)) := by
    have hrew : (fun k => nIter P R Finf (k + 1) ζ) = fun k =>
        ∫ ε in Ioi (P.W ζ),
          (FminusIter P R Finf (k + 1) ζ ε + FplusIter P R Finf (k + 1) ζ ε) /
            Real.sqrt (2 * (ε - P.W ζ)) := by
      ext k; rw [nIter_succ, densityOf_def]
      refine setIntegral_congr_fun measurableSet_Ioi fun ε _ => ?_
      rw [FminusIter_succ, FplusIter_succ]
    rw [hrew, densityOf_def]
    refine tendsto_integral_of_dominated_convergence
      (fun ε => C * (Real.exp (-ε) / Real.sqrt (2 * (ε - P.W ζ))))
      (fun k => ?_)
      ((integrableOn_exp_neg_div_sqrt_shift (P.W ζ)).const_mul C)
      (fun k => ?_) ?_
    · exact (integrableOn_density_integrand P
        (measurable_FplusIter P R hFinf_meas (k + 1))
        (measurable_FminusIter P R hFinf_meas (k + 1))
        (FplusIter_nonneg P R hFinf_meas hA hFinf (k + 1))
        (FminusIter_nonneg P R hFinf_meas hA hFinf (k + 1))
        (FplusIter_le_bound P R hFinf_meas hA hFinf (k + 1))
        (FminusIter_le_bound P R hFinf_meas hA hFinf (k + 1)) ζ).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with ε _
      have hnn : 0 ≤ (FminusIter P R Finf (k + 1) ζ ε + FplusIter P R Finf (k + 1) ζ ε) /
          Real.sqrt (2 * (ε - P.W ζ)) :=
        div_nonneg (add_nonneg (FminusIter_nonneg P R hFinf_meas hA hFinf (k + 1) ζ ε)
          (FplusIter_nonneg P R hFinf_meas hA hFinf (k + 1) ζ ε)) (Real.sqrt_nonneg _)
      rw [Real.norm_of_nonneg hnn]
      have hsum : FminusIter P R Finf (k + 1) ζ ε + FplusIter P R Finf (k + 1) ζ ε ≤
          C * Real.exp (-ε) := by
        have h1 := add_le_add (FminusIter_le_bound P R hFinf_meas hA hFinf (k + 1) ζ ε)
          (FplusIter_le_bound P R hFinf_meas hA hFinf (k + 1) ζ ε)
        have h2 : A * Real.exp (-ε) / Real.sqrt (2 * Real.pi) +
            A * Real.exp (-ε) / Real.sqrt (2 * Real.pi) = C * Real.exp (-ε) := by
          simp only [C]; ring
        linarith
      calc (FminusIter P R Finf (k + 1) ζ ε + FplusIter P R Finf (k + 1) ζ ε) /
            Real.sqrt (2 * (ε - P.W ζ))
          ≤ (C * Real.exp (-ε)) / Real.sqrt (2 * (ε - P.W ζ)) :=
            div_le_div_of_nonneg_right hsum (Real.sqrt_nonneg _)
        _ = C * (Real.exp (-ε) / Real.sqrt (2 * (ε - P.W ζ))) := mul_div_assoc _ _ _
    · filter_upwards with ε
      have hFm := (tendsto_FminusIter P R hFinf_meas hA hFinf ζ ε).comp (tendsto_add_atTop_nat 1)
      have hFp := (tendsto_FplusIter P R hFinf_meas hA hFinf ζ ε).comp (tendsto_add_atTop_nat 1)
      exact (hFm.add hFp).div_const _
  exact tendsto_nhds_unique hlim_lhs hlim_rhs

/-! ### Far-field limits as `ζ → +∞` and existence for (HS-3) -/

private lemma integrableOn_indicator_μ_Ioi (P : Potential) (R : RelaxationTime) {ε : ℝ}
    (hε : 0 < ε) :
    IntegrableOn ((Ioi (P.ζa ε)).indicator (fun s => μ P R s ε)) (Ioi 0) := by
  have ha_pos := P.ζa_pos (lt_trans P.WMin_neg' hε).le
  rw [IntegrableOn, integrable_indicator_iff measurableSet_Ioi, IntegrableOn,
    Measure.restrict_restrict measurableSet_Ioi,
    inter_eq_self_of_subset_left (Ioi_subset_Ioi ha_pos.le)]
  exact integrableOn_μ_Ioi P R hε

/-- Far-field limit of the incoming distribution for fixed `ε > 0`:
`F_-(ζ, ε) → F_∞(-√(2ε))` as `ζ → +∞`. -/
theorem tendsto_FminusLim_atTop (P : Potential) (R : RelaxationTime) {Finf : ℝ → ℝ} {A : ℝ}
    (hFinf_meas : Measurable Finf) (hA : 0 ≤ A)
    (hFinf : ∀ ε > 0, 0 ≤ Finf (-Real.sqrt (2 * ε)) ∧
      Finf (-Real.sqrt (2 * ε)) ≤ A * Real.exp (-ε) / Real.sqrt (2 * Real.pi))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun ζ => FminusLim P R Finf ζ ε) atTop (𝓝 (Finf (-Real.sqrt (2 * ε)))) := by
  have ha_pos := P.ζa_pos (lt_trans P.WMin_neg' hε).le
  have hn_meas := measurable_nLim P R hFinf_meas
  have hn_abs : ∀ s > 0, |nLim P R Finf s| ≤ A * Real.exp (-P.W s) := fun s _ => by
    rw [abs_of_nonneg (nLim_nonneg P R hFinf_meas hA hFinf s)]
    exact nLim_le_bound P R hFinf_meas hA hFinf s
  set M : ℝ := A * Real.exp (-ε) / Real.sqrt (2 * Real.pi)
  have hM_nn : 0 ≤ M := bound_const_nonneg hA ε
  have hint_zero : Tendsto
      (fun ζ => ∫ s in Ioi (0 : ℝ),
        Kminus P R ζ s ε * nLim P R Finf s * energyMaxwellian P s ε)
      atTop (𝓝 0) := by
    have hbound : IntegrableOn
        (fun s => M * (Ioi (P.ζa ε)).indicator (fun t => μ P R t ε) s) (Ioi 0) :=
      (integrableOn_indicator_μ_Ioi P R hε).const_mul M
    have h_dct := tendsto_integral_filter_of_dominated_convergence
      (fun s => M * (Ioi (P.ζa ε)).indicator (fun t => μ P R t ε) s)
      (F := fun ζ s => Kminus P R ζ s ε * nLim P R Finf s * energyMaxwellian P s ε)
      (f := fun _ => (0 : ℝ))
      (l := atTop) (μ := volume.restrict (Ioi (0 : ℝ)))
      (Filter.Eventually.of_forall fun ζ =>
        (integrableOn_Kminus_mul P R hn_meas hn_abs ζ ε).aestronglyMeasurable)
      (by
        filter_upwards [eventually_ge_atTop (P.ζa ε)] with ζ hζ
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
        have hζ_nn : 0 ≤ ζ := le_trans ha_pos.le hζ
        have hnn : 0 ≤ Kminus P R ζ s ε * nLim P R Finf s * energyMaxwellian P s ε :=
          mul_nonneg (mul_nonneg (Kminus_nonneg P R ζ s ε)
            (nLim_nonneg P R hFinf_meas hA hFinf s)) (energyMaxwellian_pos P s ε).le
        rw [Real.norm_of_nonneg hnn, Kminus_of_pos P R hε hζ, indicator_apply]
        by_cases hzs : ζ < s
        · have hs_gt : P.ζa ε < s := lt_of_le_of_lt hζ hzs
          simp only [hzs, mem_Ioi.mpr hs_gt, ↓reduceIte]
          have hK_le : θ P R ζ s ε * μ P R s ε ≤ μ P R s ε :=
            mul_le_of_le_one_left (μ_nonneg P R (mem_Ioi.mp hs).le)
              (θ_le_one_of_le P R hzs.le hζ_nn)
          calc θ P R ζ s ε * μ P R s ε * nLim P R Finf s * energyMaxwellian P s ε
              = (θ P R ζ s ε * μ P R s ε) * (nLim P R Finf s * energyMaxwellian P s ε) := by ring
            _ ≤ μ P R s ε * M :=
                mul_le_mul hK_le
                  (n_mul_energyMaxwellian_le P (nLim_le_bound P R hFinf_meas hA hFinf s))
                  (mul_nonneg (nLim_nonneg P R hFinf_meas hA hFinf s)
                    (energyMaxwellian_pos P s ε).le)
                  (μ_nonneg P R (mem_Ioi.mp hs).le)
            _ = M * μ P R s ε := mul_comm _ _
        · simp only [hzs, ↓reduceIte, zero_mul]
          split_ifs
          · exact mul_nonneg hM_nn (μ_nonneg P R (mem_Ioi.mp hs).le)
          · simp)
      hbound
      (by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with s _
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [eventually_ge_atTop (max s (P.ζa ε))] with ζ hζ
        have hζa : P.ζa ε ≤ ζ := le_trans (le_max_right _ _) hζ
        have hnot : ¬ (ζ < s) := not_lt.mpr (le_trans (le_max_left _ _) hζ)
        simp [Kminus_of_pos P R hε hζa, hnot])
    simpa using h_dct
  have hev : ∀ᶠ ζ in atTop, FminusLim P R Finf ζ ε =
      θInf P R ζ ε * Finf (-Real.sqrt (2 * ε)) +
      ∫ s in Ioi (0 : ℝ), Kminus P R ζ s ε * nLim P R Finf s * energyMaxwellian P s ε := by
    filter_upwards [eventually_ge_atTop (P.ζa ε)] with ζ hζ
    rw [FminusLim_eq_step P R hFinf_meas hA hFinf ζ ε, FminusStep_def]
    simp only [hε, hζ, and_self, ↓reduceIte]
  refine Filter.Tendsto.congr' (hev.mono fun _ h => h.symm) ?_
  have h1 : Tendsto (fun ζ => θInf P R ζ ε * Finf (-Real.sqrt (2 * ε))) atTop
      (𝓝 (1 * Finf (-Real.sqrt (2 * ε)))) :=
    (tendsto_θInf_atTop P R hε).mul tendsto_const_nhds
  simpa using h1.add hint_zero

/-- Far-field limit of the outgoing distribution for fixed `ε > 0`. -/
theorem tendsto_FplusLim_atTop (P : Potential) (R : RelaxationTime) {Finf : ℝ → ℝ} {A : ℝ}
    (hFinf_meas : Measurable Finf) (hA : 0 ≤ A)
    (hFinf : ∀ ε > 0, 0 ≤ Finf (-Real.sqrt (2 * ε)) ∧
      Finf (-Real.sqrt (2 * ε)) ≤ A * Real.exp (-ε) / Real.sqrt (2 * Real.pi))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun ζ => FplusLim P R Finf ζ ε) atTop
      (𝓝 ((θInf P R (P.ζa ε) ε) ^ 2 * Finf (-Real.sqrt (2 * ε)) +
        ∫ s in Ioi (P.ζa ε),
          μ P R s ε * (θInf P R s ε + θInf P R (P.ζa ε) ε * θ P R (P.ζa ε) s ε) *
            nLim P R Finf s * energyMaxwellian P s ε)) := by
  have ha_pos := P.ζa_pos (lt_trans P.WMin_neg' hε).le
  have hn_meas := measurable_nLim P R hFinf_meas
  have hn_abs : ∀ s > 0, |nLim P R Finf s| ≤ A * Real.exp (-P.W s) := fun s _ => by
    rw [abs_of_nonneg (nLim_nonneg P R hFinf_meas hA hFinf s)]
    exact nLim_le_bound P R hFinf_meas hA hFinf s
  set M : ℝ := A * Real.exp (-ε) / Real.sqrt (2 * Real.pi)
  have hM_nn : 0 ≤ M := bound_const_nonneg hA ε
  let g : ℝ → ℝ := fun s =>
    μ P R s ε * (θInf P R s ε + θInf P R (P.ζa ε) ε * θ P R (P.ζa ε) s ε) *
      nLim P R Finf s * energyMaxwellian P s ε
  have hint_lim : Tendsto
      (fun ζ => ∫ s in Ioi (0 : ℝ),
        Kplus P R ζ s ε * nLim P R Finf s * energyMaxwellian P s ε)
      atTop (𝓝 (∫ s in Ioi (P.ζa ε), g s)) := by
    have hbound : IntegrableOn
        (fun s => (2 * M) * (Ioi (P.ζa ε)).indicator (fun t => μ P R t ε) s) (Ioi 0) :=
      (integrableOn_indicator_μ_Ioi P R hε).const_mul (2 * M)
    have h_dct := tendsto_integral_filter_of_dominated_convergence
      (fun s => (2 * M) * (Ioi (P.ζa ε)).indicator (fun t => μ P R t ε) s)
      (F := fun ζ s => Kplus P R ζ s ε * nLim P R Finf s * energyMaxwellian P s ε)
      (f := (Ioi (P.ζa ε)).indicator g)
      (l := atTop) (μ := volume.restrict (Ioi (0 : ℝ)))
      (Filter.Eventually.of_forall fun ζ =>
        (integrableOn_Kplus_mul P R hn_meas hn_abs ζ ε).aestronglyMeasurable)
      (by
        filter_upwards [eventually_ge_atTop (P.ζa ε)] with ζ hζ
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
        have hnn : 0 ≤ Kplus P R ζ s ε * nLim P R Finf s * energyMaxwellian P s ε :=
          mul_nonneg (mul_nonneg (Kplus_nonneg P R ζ s ε)
            (nLim_nonneg P R hFinf_meas hA hFinf s)) (energyMaxwellian_pos P s ε).le
        rw [Real.norm_of_nonneg hnn, Kplus_of_pos P R hε hζ, indicator_apply]
        by_cases hsa : P.ζa ε < s
        · simp only [hsa, mem_Ioi.mpr hsa, ↓reduceIte, true_and]
          have hμ_nn : 0 ≤ μ P R s ε := μ_nonneg P R (mem_Ioi.mp hs).le
          have h1 : θ P R (P.ζa ε) ζ ε * θ P R (P.ζa ε) s ε * μ P R s ε ≤ μ P R s ε := by
            have hθ1 : θ P R (P.ζa ε) ζ ε ≤ 1 := θ_le_one_of_le P R hζ ha_pos.le
            have hθ2 : θ P R (P.ζa ε) s ε ≤ 1 := θ_le_one_of_le P R hsa.le ha_pos.le
            have hprod : θ P R (P.ζa ε) ζ ε * θ P R (P.ζa ε) s ε ≤ 1 := by
              nlinarith [θ_pos P R (P.ζa ε) ζ ε, θ_pos P R (P.ζa ε) s ε]
            exact mul_le_of_le_one_left hμ_nn hprod
          have h2 : (if s < ζ then θ P R s ζ ε * μ P R s ε else 0) ≤ μ P R s ε := by
            split_ifs with hsz
            · exact mul_le_of_le_one_left hμ_nn
                (θ_le_one_of_le P R hsz.le (mem_Ioi.mp hs).le)
            · exact hμ_nn
          have hK_le : θ P R (P.ζa ε) ζ ε * θ P R (P.ζa ε) s ε * μ P R s ε +
              (if s < ζ then θ P R s ζ ε * μ P R s ε else 0) ≤ 2 * μ P R s ε := by linarith
          calc (θ P R (P.ζa ε) ζ ε * θ P R (P.ζa ε) s ε * μ P R s ε +
                (if s < ζ then θ P R s ζ ε * μ P R s ε else 0)) *
                nLim P R Finf s * energyMaxwellian P s ε
              = (θ P R (P.ζa ε) ζ ε * θ P R (P.ζa ε) s ε * μ P R s ε +
                  (if s < ζ then θ P R s ζ ε * μ P R s ε else 0)) *
                  (nLim P R Finf s * energyMaxwellian P s ε) := by ring
            _ ≤ (2 * μ P R s ε) * M :=
                mul_le_mul hK_le
                  (n_mul_energyMaxwellian_le P (nLim_le_bound P R hFinf_meas hA hFinf s))
                  (mul_nonneg (nLim_nonneg P R hFinf_meas hA hFinf s)
                    (energyMaxwellian_pos P s ε).le)
                  (by positivity)
            _ = (2 * M) * μ P R s ε := by ring
        · simp only [hsa, mem_Ioi, ↓reduceIte, false_and, add_zero, zero_mul, mul_zero, le_rfl])
      hbound
      (by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with s _
        rw [indicator_apply]
        by_cases hsa : P.ζa ε < s
        · simp only [mem_Ioi.mpr hsa, ↓reduceIte]
          have hK_lim : Tendsto (fun ζ => Kplus P R ζ s ε) atTop
              (𝓝 (μ P R s ε * (θInf P R s ε + θInf P R (P.ζa ε) ε * θ P R (P.ζa ε) s ε))) := by
            have hevK : ∀ᶠ ζ in atTop, Kplus P R ζ s ε =
                θ P R (P.ζa ε) ζ ε * θ P R (P.ζa ε) s ε * μ P R s ε +
                  θ P R s ζ ε * μ P R s ε := by
              filter_upwards [eventually_gt_atTop s] with ζ hζ
              rw [Kplus_of_pos P R hε (le_trans hsa.le hζ.le)]
              simp [hsa, hζ]
            refine Filter.Tendsto.congr' (hevK.mono fun _ h => h.symm) ?_
            have h1 := ((tendsto_θ_atTop P R hε le_rfl).mul
              (tendsto_const_nhds (x := θ P R (P.ζa ε) s ε))).mul
              (tendsto_const_nhds (x := μ P R s ε))
            have h2 := (tendsto_θ_atTop P R hε hsa.le).mul (tendsto_const_nhds (x := μ P R s ε))
            have hsum := h1.add h2
            have heq : θInf P R (P.ζa ε) ε * θ P R (P.ζa ε) s ε * μ P R s ε +
                θInf P R s ε * μ P R s ε =
                μ P R s ε * (θInf P R s ε + θInf P R (P.ζa ε) ε * θ P R (P.ζa ε) s ε) := by ring
            rwa [heq] at hsum
          exact (hK_lim.mul tendsto_const_nhds).mul tendsto_const_nhds
        · simp only [mem_Ioi, hsa, ↓reduceIte]
          refine tendsto_const_nhds.congr' ?_
          filter_upwards [eventually_ge_atTop (P.ζa ε)] with ζ hζ
          simp [Kplus_of_pos P R hε hζ, hsa])
    have hind : ∫ s in Ioi (0 : ℝ), (Ioi (P.ζa ε)).indicator g s = ∫ s in Ioi (P.ζa ε), g s := by
      rw [setIntegral_indicator measurableSet_Ioi,
        inter_eq_self_of_subset_right (Ioi_subset_Ioi ha_pos.le)]
    rwa [hind] at h_dct
  have hev : ∀ᶠ ζ in atTop, FplusLim P R Finf ζ ε =
      θ P R (P.ζa ε) ζ ε * θInf P R (P.ζa ε) ε * Finf (-Real.sqrt (2 * ε)) +
      ∫ s in Ioi (0 : ℝ), Kplus P R ζ s ε * nLim P R Finf s * energyMaxwellian P s ε := by
    filter_upwards [eventually_ge_atTop (P.ζa ε)] with ζ hζ
    rw [FplusLim_eq_step P R hFinf_meas hA hFinf ζ ε, FplusStep_def]
    simp only [hε, hζ, and_self, ↓reduceIte]
  refine Filter.Tendsto.congr' (hev.mono fun _ h => h.symm) ?_
  have h1 : Tendsto (fun ζ =>
      θ P R (P.ζa ε) ζ ε * θInf P R (P.ζa ε) ε * Finf (-Real.sqrt (2 * ε))) atTop
      (𝓝 ((θInf P R (P.ζa ε) ε) ^ 2 * Finf (-Real.sqrt (2 * ε)))) := by
    have h := ((tendsto_θ_atTop P R hε le_rfl).mul
      (tendsto_const_nhds (x := θInf P R (P.ζa ε) ε))).mul
      (tendsto_const_nhds (x := Finf (-Real.sqrt (2 * ε))))
    simpa [sq] using h
  exact h1.add hint_lim

/-- Existence of a solution `(FplusLim, FminusLim, nLim)` to the transformed half-space problem
(HS-3) under `0 ≤ F_∞(-√(2ε)) ≤ A exp(-ε) / √(2π)`. -/
theorem isSolutionHS3_lim (P : Potential) (R : RelaxationTime) {Finf : ℝ → ℝ} {A : ℝ}
    (hFinf_meas : Measurable Finf) (hA : 0 ≤ A)
    (hFinf : ∀ ε > 0, 0 ≤ Finf (-Real.sqrt (2 * ε)) ∧
      Finf (-Real.sqrt (2 * ε)) ≤ A * Real.exp (-ε) / Real.sqrt (2 * Real.pi)) :
    IsSolutionHS3 P R Finf (FplusLim P R Finf) (FminusLim P R Finf) (nLim P R Finf) := by
  have hn_meas := measurable_nLim P R hFinf_meas
  have hn_abs : ∀ s > 0, |nLim P R Finf s| ≤ A * Real.exp (-P.W s) := fun s _ => by
    rw [abs_of_nonneg (nLim_nonneg P R hFinf_meas hA hFinf s)]
    exact nLim_le_bound P R hFinf_meas hA hFinf s
  refine
    { measurable_Fplus := measurable_FplusLim P R hFinf_meas
      measurable_Fminus := measurable_FminusLim P R hFinf_meas
      measurable_n := hn_meas
      density_eq := fun ζ _ => by
        rw [nLim_eq_density P R hFinf_meas hA hFinf ζ, densityOf_def]
      mild_plus := fun ε hε_lo hε_ne ζ hζ hζ_hi => by
        rw [FplusLim_eq_step P R hFinf_meas hA hFinf ζ ε,
          FminusLim_eq_step P R hFinf_meas hA hFinf (P.ζa ε) ε]
        exact FplusStep_mild_eq P R Finf hn_meas hn_abs hε_lo hε_ne hζ hζ_hi
      mild_minus_pos := fun ε hε ζ hζ => by
        rw [FminusLim_eq_step P R hFinf_meas hA hFinf ζ ε]
        exact FminusStep_mild_pos_eq P R Finf (nLim P R Finf) hε hζ
      mild_minus_neg := fun ε hε_lo hε_hi ζ hζ => by
        rw [FminusLim_eq_step P R hFinf_meas hA hFinf ζ ε,
          FplusLim_eq_step P R hFinf_meas hA hFinf (P.ζb ε) ε]
        exact FminusStep_mild_neg_eq P R Finf hn_meas hn_abs hε_lo hε_hi hζ
      bc_ζa := fun ε hε_lo hε_ne => by
        rw [FplusLim_eq_step P R hFinf_meas hA hFinf (P.ζa ε) ε,
          FminusLim_eq_step P R hFinf_meas hA hFinf (P.ζa ε) ε]
        exact FplusStep_at_ζa P R Finf (nLim P R Finf) hε_lo hε_ne
      bc_ζb := fun ε hε_lo hε_hi => by
        rw [FminusLim_eq_step P R hFinf_meas hA hFinf (P.ζb ε) ε,
          FplusLim_eq_step P R hFinf_meas hA hFinf (P.ζb ε) ε]
        exact FminusStep_at_ζb P R Finf (nLim P R Finf) hε_lo hε_hi
      bc_inf := fun ε hε => tendsto_FminusLim_atTop P R hFinf_meas hA hFinf hε }

end Papers.arxiv_2404_09099

end
