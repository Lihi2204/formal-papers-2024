module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francisco Cirelli, Pablo Groisman, Ruojun
   Huang, Hernán Vivas, "Scaling Limit of the Kuramoto Model on Random Geometric Graphs",
   arXiv:2402.15311, https://arxiv.org/abs/2402.15311, DOI: https://doi.org/10.1137/24m1641518.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_15311.RandomGeometricGraph

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Data.Fintype.Pi
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Probability.Independence.Basic
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.MeasureTheory.Measure.Tail

/-!
# Spatial Discretization Error and Uniform Space-Time Tail Bound on the Torus RGG

Formalizes the spatial discretization error `rggDiscretizationErr` (`B(t, i)` in `\label{triangle}`)
comparing the discrete Kuramoto operator on the torus random geometric graph with the continuum
nonlocal integral operator, together with its uniform-in-space-and-time exponential concentration
bound `rggDiscretizationErr_sup_tail_bound`.

## Main declarations

- `rggDiscretizationErr`, `rggDiscretizationErr_def`: spatial discretization error `B(t, i)`.
- `rggDiscretizationErr_sup_tail_bound`: uniform-in-`(i, t)` exponential tail bound for
  `rggDiscretizationErr` over `i ∈ Fin n` and `t ∈ [0, T]`.

## Source correspondence (`main_black.tex`)

- Lines 1011--1014: `rggDiscretizationErr`, `rggDiscretizationErr_def`.
- Lines 1017--1110: `rggDiscretizationErr_sup_tail_bound`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Function MeasureTheory Metric ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2402_15311

/-! ### Discretization error `B(t, i)` and uniform tail bound (`lem:tail-bd`) -/

section DiscretizationTail

/-- Spatial discretization error $B(t, i)$ comparing the discrete Kuramoto
sum at `x i` with the continuum integral operator applied to `u : EuclideanSpace ℝ (Fin d) → ℝ`. -/
noncomputable def rggDiscretizationErr {n : ℕ} (d : ℕ) (K : EuclideanSpace ℝ (Fin d) → ℝ)
    (ε : ℝ) (x : Fin n → EuclideanSpace ℝ (Fin d)) (u : EuclideanSpace ℝ (Fin d) → ℝ)
    (i : Fin n) : ℝ :=
  kuramotoField (rggWeight K ε x) (fun j ↦ u (x j)) i -
    (unitBallVolume d * ε ^ (d + 2))⁻¹ *
      ∫ y, Real.sin (u y - u (x i)) * K (ε⁻¹ • (y - x i))

/-- Definitional expansion of `rggDiscretizationErr`. -/
theorem rggDiscretizationErr_def {n : ℕ} (d : ℕ) (K : EuclideanSpace ℝ (Fin d) → ℝ) (ε : ℝ)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (u : EuclideanSpace ℝ (Fin d) → ℝ) (i : Fin n) :
    rggDiscretizationErr d K ε x u i =
      kuramotoField (rggWeight K ε x) (fun j ↦ u (x j)) i -
        (unitBallVolume d * ε ^ (d + 2))⁻¹ *
          ∫ y, Real.sin (u y - u (x i)) * K (ε⁻¹ • (y - x i)) :=
  rfl

private lemma measurable_rggDiscretizationErr {n d : ℕ}
    {K : EuclideanSpace ℝ (Fin d) → ℝ} (hK : IsInteractionKernel K) {ε : ℝ}
    {L : ℝ} (hL : 0 ≤ L) {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf_lip : LipschitzWith ⟨L, hL⟩ f) (i : Fin n) :
    Measurable fun x : Fin n → EuclideanSpace ℝ (Fin d) ↦
      rggDiscretizationErr d K ε x f i := by
  have hf_meas : Measurable f := hf_lip.continuous.measurable
  have hterm1 : Measurable fun x : Fin n → EuclideanSpace ℝ (Fin d) ↦
      kuramotoField (rggWeight K ε x) (fun j ↦ f (x j)) i := by
    simp only [kuramotoField_apply, rggWeight_def]
    refine Finset.measurable_sum Finset.univ fun j _ ↦ ?_
    by_cases hji : j = i
    · simp [hji]
    · have hdeg_meas := measurable_rggDegree (n := n) (d := d) ε i
      have hcond : MeasurableSet {x : Fin n → EuclideanSpace ℝ (Fin d) |
          j = i ∨ rggDegree ε x i = 0} := by
        simp only [hji, false_or]
        exact hdeg_meas (measurableSet_singleton 0)
      have hpair : Measurable fun x : Fin n → EuclideanSpace ℝ (Fin d) ↦ (x i, x j) :=
        (measurable_pi_apply i).prodMk (measurable_pi_apply j)
      have hcopy_meas : Measurable fun x : Fin n → EuclideanSpace ℝ (Fin d) ↦
          closestCopy (x i) (x j) :=
        measurable_closestCopy.comp hpair
      have hK_meas : Measurable fun x : Fin n → EuclideanSpace ℝ (Fin d) ↦
          K (ε⁻¹ • (closestCopy (x i) (x j) - x i)) :=
        hK.measurable.comp ((hcopy_meas.sub (measurable_pi_apply i)).const_smul ε⁻¹)
      have hpref_meas : Measurable fun x : Fin n → EuclideanSpace ℝ (Fin d) ↦
          (ε ^ 2 * (rggDegree ε x i : ℝ))⁻¹ *
            K (ε⁻¹ • (closestCopy (x i) (x j) - x i)) :=
        ((measurable_const.mul (measurable_from_top.comp hdeg_meas)).inv).mul hK_meas
      have hite_meas : Measurable fun x : Fin n → EuclideanSpace ℝ (Fin d) ↦
          if j = i ∨ rggDegree ε x i = 0 then (0 : ℝ)
          else (ε ^ 2 * (rggDegree ε x i : ℝ))⁻¹ *
            K (ε⁻¹ • (closestCopy (x i) (x j) - x i)) :=
        Measurable.ite hcond measurable_const hpref_meas
      exact hite_meas.mul
        (Real.continuous_sin.measurable.comp
          ((hf_meas.comp (measurable_pi_apply j)).sub
            (hf_meas.comp (measurable_pi_apply i))))
  have hterm2 : Measurable fun x : Fin n → EuclideanSpace ℝ (Fin d) ↦
      (unitBallVolume d * ε ^ (d + 2))⁻¹ *
        ∫ y, Real.sin (f y - f (x i)) * K (ε⁻¹ • (y - x i)) := by
    refine measurable_const.mul ?_
    have hrew : (fun x : Fin n → EuclideanSpace ℝ (Fin d) ↦
        ∫ y, Real.sin (f y - f (x i)) * K (ε⁻¹ • (y - x i))) =
        fun x ↦ ∫ z, Real.sin (f (x i + z) - f (x i)) * K (ε⁻¹ • z) := by
      ext x
      have hmp : MeasurePreserving (MeasurableEquiv.addRight (x i)) volume volume :=
        measurePreserving_add_right volume (x i)
      rw [← hmp.integral_comp']
      congr 1; ext z; simp [add_comm]
    rw [hrew]
    have hjoint : Measurable fun p : (Fin n → EuclideanSpace ℝ (Fin d)) ×
        EuclideanSpace ℝ (Fin d) ↦
        Real.sin (f (p.1 i + p.2) - f (p.1 i)) * K (ε⁻¹ • p.2) := by
      have hsin : Measurable fun p : (Fin n → EuclideanSpace ℝ (Fin d)) ×
          EuclideanSpace ℝ (Fin d) ↦
          Real.sin (f (p.1 i + p.2) - f (p.1 i)) :=
        Real.continuous_sin.measurable.comp
          ((hf_meas.comp ((measurable_pi_apply i).comp measurable_fst |>.add measurable_snd)).sub
            (hf_meas.comp ((measurable_pi_apply i).comp measurable_fst)))
      have hK2 : Measurable fun p : (Fin n → EuclideanSpace ℝ (Fin d)) ×
          EuclideanSpace ℝ (Fin d) ↦ K (ε⁻¹ • p.2) :=
        hK.measurable.comp (measurable_snd.const_smul ε⁻¹)
      exact hsin.mul hK2
    exact (hjoint.stronglyMeasurable.integral_prod_right).measurable
  exact hterm1.sub hterm2

private lemma uniformTorusBoxMeasure_torusBall_lt_one {d : ℕ} (hd : 1 ≤ d)
    {x₀ : EuclideanSpace ℝ (Fin d)} (hx₀ : x₀ ∈ torusBox d) {ε : ℝ} (hε1 : ε < 1) :
    (uniformTorusBoxMeasure d).real (torusBall d x₀ ε) < 1 := by
  have : IsProbabilityMeasure (uniformTorusBoxMeasure d) :=
    isProbabilityMeasure_uniformTorusBoxMeasure d
  have hpi : (1 : ℝ) < Real.pi / 2 := by linarith [Real.pi_gt_three]
  let i₀ : Fin d := ⟨0, by omega⟩
  let x₁ : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 fun j : Fin d ↦
    if j = i₀ then
      (if x₀.ofLp i₀ ≤ Real.pi then x₀.ofLp i₀ + Real.pi / 2 else x₀.ofLp i₀ - Real.pi / 2)
    else Real.pi
  have hx₀_bounds := mem_torusBox_iff.mp hx₀
  have hx₁_open : ∀ j : Fin d, 0 < x₁.ofLp j ∧ x₁.ofLp j < 2 * Real.pi := by
    intro j
    by_cases hj : j = i₀
    · subst hj
      simp only [x₁, ↓reduceIte]
      have h0 := (hx₀_bounds i₀).1
      have h2 := (hx₀_bounds i₀).2
      split_ifs <;> constructor <;> linarith [Real.pi_pos]
    · simp only [x₁, hj, ↓reduceIte]
      exact ⟨Real.pi_pos, by linarith [Real.pi_pos]⟩
  have hx₁_dist : ε < dist (torusQuot d x₀) (torusQuot d x₁) := by
    rcases closestCopy_sub_eq_periodShift x₀ x₁ with ⟨m, hm⟩
    have hcoord : ε < |(closestCopy x₀ x₁ - x₀).ofLp i₀| := by
      have hval : (closestCopy x₀ x₁ - x₀).ofLp i₀ =
          (x₁.ofLp i₀ - x₀.ofLp i₀) + 2 * Real.pi * (m i₀ : ℝ) := by
        have h1 : closestCopy x₀ x₁ = x₁ + periodShift m := by rw [← hm, add_sub_cancel]
        rw [h1]
        simp only [PiLp.add_apply, PiLp.sub_apply, periodShift_apply]
        ring
      rw [hval]
      have hdiff_abs : |x₁.ofLp i₀ - x₀.ofLp i₀| = Real.pi / 2 := by
        simp only [x₁, ↓reduceIte]
        split_ifs
        · have hsub : x₀.ofLp i₀ + Real.pi / 2 - x₀.ofLp i₀ = Real.pi / 2 := by ring
          have hpos : 0 < Real.pi / 2 := by linarith [Real.pi_pos]
          rw [hsub]
          exact abs_of_pos hpos
        · have hsub : x₀.ofLp i₀ - Real.pi / 2 - x₀.ofLp i₀ = -(Real.pi / 2) := by ring
          have hneg : -(Real.pi / 2) < 0 := by linarith [Real.pi_pos]
          rw [hsub]
          exact (abs_of_neg hneg).trans (neg_neg _)
      have hdiff_le : -(Real.pi / 2) ≤ x₁.ofLp i₀ - x₀.ofLp i₀ ∧
          x₁.ofLp i₀ - x₀.ofLp i₀ ≤ Real.pi / 2 := abs_le.mp hdiff_abs.le
      rcases le_or_gt (m i₀) (-1) with hm_neg | hm_gt
      · have hm_real : (m i₀ : ℝ) ≤ -1 := by exact_mod_cast hm_neg
        have hlt : x₁.ofLp i₀ - x₀.ofLp i₀ + 2 * Real.pi * (m i₀ : ℝ) < -ε := by
          nlinarith [Real.pi_pos]
        exact lt_abs.mpr (Or.inr (by linarith))
      · rcases eq_or_lt_of_le (by omega : (0 : ℤ) ≤ m i₀) with hm0 | hm_pos
        · rw [← hm0, Int.cast_zero, mul_zero, add_zero, hdiff_abs]
          exact hε1.trans hpi
        · have hm_ge1 : (1 : ℤ) ≤ m i₀ := by omega
          have hm_real : (1 : ℝ) ≤ (m i₀ : ℝ) := by exact_mod_cast hm_ge1
          have hgt : ε < x₁.ofLp i₀ - x₀.ofLp i₀ + 2 * Real.pi * (m i₀ : ℝ) := by
            nlinarith [Real.pi_pos]
          exact lt_abs.mpr (Or.inl hgt)
    calc
      ε < |(closestCopy x₀ x₁ - x₀).ofLp i₀| := hcoord
      _ = ‖(closestCopy x₀ x₁ - x₀).ofLp i₀‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖closestCopy x₀ x₁ - x₀‖ := PiLp.norm_apply_le (closestCopy x₀ x₁ - x₀) i₀
      _ = ‖x₀ - closestCopy x₀ x₁‖ := norm_sub_rev _ _
      _ = dist (torusQuot d x₀) (torusQuot d x₁) := norm_sub_closestCopy_eq_dist x₀ x₁
  let U : Set (EuclideanSpace ℝ (Fin d)) :=
    {y | (∀ j : Fin d, 0 < y.ofLp j ∧ y.ofLp j < 2 * Real.pi) ∧
      ε < dist (torusQuot d x₀) (torusQuot d y)}
  have hU_open : IsOpen U := by
    have hbox_open : IsOpen {y : EuclideanSpace ℝ (Fin d) |
        ∀ j : Fin d, 0 < y.ofLp j ∧ y.ofLp j < 2 * Real.pi} := by
      have heq : {y : EuclideanSpace ℝ (Fin d) |
          ∀ j : Fin d, 0 < y.ofLp j ∧ y.ofLp j < 2 * Real.pi} =
          ⋂ j : Fin d, {y | 0 < y.ofLp j} ∩ {y | y.ofLp j < 2 * Real.pi} := by
        ext y; simp
      rw [heq]
      refine isOpen_iInter_of_finite fun j ↦ ?_
      have hj_cont : Continuous fun y : EuclideanSpace ℝ (Fin d) ↦ y.ofLp j :=
        PiLp.continuous_apply 2 _ j
      exact (isOpen_lt continuous_const hj_cont).inter (isOpen_lt hj_cont continuous_const)
    have hdist_cont : Continuous fun y : EuclideanSpace ℝ (Fin d) ↦
        dist (torusQuot d x₀) (torusQuot d y) :=
      ((continuous_torusQuot d).comp continuous_const).dist (continuous_torusQuot d)
    exact hbox_open.inter (isOpen_lt continuous_const hdist_cont)
  have hU_ne : U.Nonempty := ⟨x₁, hx₁_open, hx₁_dist⟩
  have hU_sub : U ⊆ (torusBall d x₀ ε)ᶜ ∩ torusBox d := by
    intro y hy
    refine ⟨?_, (mem_torusBox_iff.mpr fun j ↦ ⟨(hy.1 j).1.le, (hy.1 j).2.le⟩)⟩
    simp only [Set.mem_compl_iff, torusBall_def, Set.mem_ofPred_eq, not_lt]
    exact hy.2.le
  have hcompl_pos : 0 < (uniformTorusBoxMeasure d).real (torusBall d x₀ ε)ᶜ := by
    rw [measureReal_def, uniformTorusBoxMeasure_def, smul_apply, smul_eq_mul,
      Measure.restrict_apply' (measurableSet_torusBox d), ENNReal.toReal_mul]
    have hinv_pos : 0 < ((ENNReal.ofReal ((2 * Real.pi) ^ d))⁻¹).toReal := by
      rw [ENNReal.toReal_inv, ENNReal.toReal_ofReal (pow_nonneg Real.two_pi_pos.le d)]
      exact inv_pos.mpr (pow_pos Real.two_pi_pos d)
    have hvol_pos : 0 < (MeasureTheory.volume ((torusBall d x₀ ε)ᶜ ∩ torusBox d)).toReal := by
      have hne_top : MeasureTheory.volume ((torusBall d x₀ ε)ᶜ ∩ torusBox d) ≠ ⊤ :=
        ne_top_of_le_ne_top (by rw [volume_torusBox]; exact ENNReal.ofReal_ne_top)
          (measure_mono Set.inter_subset_right)
      exact ENNReal.toReal_pos
        ((hU_open.measure_pos volume hU_ne).trans_le (measure_mono hU_sub)).ne' hne_top
    exact mul_pos hinv_pos hvol_pos
  have hsum := probReal_compl_eq_one_sub (μ := uniformTorusBoxMeasure d)
    (measurableSet_torusBall d x₀ ε)
  linarith

private lemma single_copy_integrand_bound {d : ℕ}
    {K : EuclideanSpace ℝ (Fin d) → ℝ} {M : ℝ} (hMK : ∀ z, |K z| ≤ M)
    {L : ℝ} (hL : 0 ≤ L) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (hf_lip : LipschitzWith ⟨L, hL⟩ f)
    {ε : ℝ} (hε : 0 < ε) (x₀ z : EuclideanSpace ℝ (Fin d)) (hz : z ∈ Metric.ball x₀ ε) :
    |Real.sin (f z - f x₀) * K (ε⁻¹ • (z - x₀))| ≤ L * ε * M := by
  have hdist : dist z x₀ < ε := Metric.mem_ball.mp hz
  have hsin : |Real.sin (f z - f x₀)| ≤ L * ε := by
    calc
      |Real.sin (f z - f x₀)| ≤ |f z - f x₀| := Real.abs_sin_le_abs
      _ = dist (f z) (f x₀) := (Real.dist_eq _ _).symm
      _ ≤ (⟨L, hL⟩ : ℝ≥0) * dist z x₀ := hf_lip.dist_le_mul z x₀
      _ = L * dist z x₀ := rfl
      _ ≤ L * ε := mul_le_mul_of_nonneg_left hdist.le hL
  rw [abs_mul]
  exact mul_le_mul hsin (hMK _) (abs_nonneg _) (mul_nonneg hL hε.le)

private lemma rggDiscretizationErr_integral_eq_ball {d : ℕ} (hd : 1 ≤ d)
    {K : EuclideanSpace ℝ (Fin d) → ℝ} (hK : IsInteractionKernel K)
    {ε : ℝ} (hε : 0 < ε) (f : EuclideanSpace ℝ (Fin d) → ℝ) (hf_meas : Measurable f)
    (x₀ : EuclideanSpace ℝ (Fin d)) :
    (∫ y, Real.sin (f y - f x₀) * K (ε⁻¹ • (y - x₀))) =
      ∫ y in Metric.ball x₀ ε, Real.sin (f y - f x₀) * K (ε⁻¹ • (y - x₀)) := by
  have : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
  let g : EuclideanSpace ℝ (Fin d) → ℝ :=
    fun y ↦ Real.sin (f y - f x₀) * K (ε⁻¹ • (y - x₀))
  have hg_int : Integrable g volume := by
    refine (hK.integrable_rescaled x₀ hε).mono'
      (((Real.continuous_sin.measurable.comp (hf_meas.sub measurable_const)).mul
        (hK.measurable.comp
          ((measurable_id.sub measurable_const).const_smul ε⁻¹)))).aestronglyMeasurable
      (Eventually.of_forall fun y ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hK.nonneg _)]
    exact mul_le_of_le_one_left (hK.nonneg _) (Real.abs_sin_le_one _)
  have hcompl : ∫ y in (Metric.ball x₀ ε)ᶜ, g y = 0 := by
    refine setIntegral_eq_zero_of_ae_eq_zero ?_
    have hae_sp : ∀ᵐ y ∂volume, y ∉ Metric.sphere x₀ ε := by
      rw [ae_iff]
      simp only [not_not]
      exact Measure.addHaar_sphere volume x₀ ε
    filter_upwards [hae_sp] with y hy_sp hy_out
    have hge : ε ≤ ‖y - x₀‖ := by
      simpa [Metric.mem_ball, dist_eq_norm] using hy_out
    have hne : ‖y - x₀‖ ≠ ε := by
      simpa [Metric.mem_sphere, dist_eq_norm] using hy_sp
    have hgt : ε < ‖y - x₀‖ := lt_of_le_of_ne hge hne.symm
    have hnorm1 : 1 < ‖ε⁻¹ • (y - x₀)‖ := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hε.le)]
      exact (one_lt_inv_mul₀ hε).mpr hgt
    simp [g, hK.eq_zero_of_one_lt_norm hnorm1]
  have hadd := integral_add_compl (measurableSet_ball (x := x₀) (ε := ε)) hg_int
  rw [hcompl, add_zero] at hadd
  dsimp only [g] at hadd
  exact hadd.symm

private lemma fixed_time_point_tail_bound {n d : ℕ} (hd : 1 ≤ d) (hn : 2 ≤ n)
    {K : EuclideanSpace ℝ (Fin d) → ℝ} (hK : IsInteractionKernel K)
    {M : ℝ} (hM : 1 ≤ M) (hMK : ∀ z, |K z| ≤ M)
    {k : Fin d → ℤ} {L : ℝ} (hL : 1 ≤ L)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf_pp : IsPseudoPeriodicWith f k)
    (hf_lip : LipschitzWith ⟨L, (zero_le_one.trans hL)⟩ f)
    {ε r : ℝ} (hε : 0 < ε) (hε1 : ε < 1) (hr : 0 < r) (i : Fin n) :
    let c₀ : ℝ := min (unitBallVolume d / (8 * L ^ 2 * M ^ 2 * (2 * Real.pi) ^ d))
      (3 * unitBallVolume d / (56 * (2 * Real.pi) ^ d))
    (Measure.pi fun _ : Fin n ↦ uniformTorusBoxMeasure d).real
        {x | r ≤ |rggDiscretizationErr d K ε x f i|} ≤
      2 * (Real.exp (-c₀ * ε ^ (d + 2) * (n : ℝ) * r ^ 2) +
        Real.exp (-c₀ * ε ^ d * (n : ℝ))) := by
  intro c₀
  have hL0 : 0 ≤ L := zero_le_one.trans hL
  have hM0 : 0 ≤ M := zero_le_one.trans hM
  have hf_meas : Measurable f := hf_lip.continuous.measurable
  have : IsProbabilityMeasure (uniformTorusBoxMeasure d) :=
    isProbabilityMeasure_uniformTorusBoxMeasure d
  let μbox := uniformTorusBoxMeasure d
  let μpi := Measure.pi fun _ : Fin n ↦ μbox
  let ν := Measure.pi fun _ : {j : Fin n // j ≠ i} ↦ μbox
  let meqv := piSplitAtEquiv (d := d) i
  have hmeqv_mp : MeasurePreserving meqv μpi (μbox.prod ν) := measurePreserving_piSplitAtEquiv i
  let E : Set (Fin n → EuclideanSpace ℝ (Fin d)) :=
    {x | r ≤ |rggDiscretizationErr d K ε x f i|}
  have hE_meas : MeasurableSet E :=
    measurableSet_le measurable_const (measurable_rggDiscretizationErr hK hL0 hf_lip i).norm
  let E' : Set (EuclideanSpace ℝ (Fin d) × ({j : Fin n // j ≠ i} → EuclideanSpace ℝ (Fin d))) :=
    meqv.symm ⁻¹' E
  have hE'_meas : MeasurableSet E' := hE_meas.preimage meqv.symm.measurable
  have hE_eq : μpi.real E = (μbox.prod ν).real E' := by
    have hpre : meqv ⁻¹' E' = E := by ext x; simp [E']
    rw [← hpre, measureReal_def, hmeqv_mp.measure_preimage hE'_meas.nullMeasurableSet,
      ← measureReal_def]
  let p : ℝ := unitBallVolume d * ε ^ d / (2 * Real.pi) ^ d
  have hp_pos : 0 < p :=
    div_pos (mul_pos (unitBallVolume_pos d) (pow_pos hε d)) (pow_pos Real.two_pi_pos d)
  have hcard_ne : Fintype.card {j : Fin n // j ≠ i} = n - 1 := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]
  have hslice_bound : ∀ x₀ ∈ torusBox d,
      ν.real {w | (x₀, w) ∈ E'} ≤
        2 * (Real.exp (-c₀ * ε ^ (d + 2) * (n : ℝ) * r ^ 2) +
          Real.exp (-c₀ * ε ^ d * (n : ℝ))) := by
    intro x₀ hx₀
    let B₀ : Set (EuclideanSpace ℝ (Fin d)) := torusBall d x₀ ε
    have hB₀_meas : MeasurableSet B₀ := measurableSet_torusBall d x₀ ε
    have hB₀_real : μbox.real B₀ = p := uniformTorusBoxMeasure_real_torusBall hx₀ hε hε1
    have hB₀_lt1 : μbox.real B₀ < 1 := uniformTorusBoxMeasure_torusBall_lt_one hd hx₀ hε1
    have hB₀_pos : 0 < μbox B₀ := by
      rw [← ofReal_measureReal, hB₀_real]
      exact ENNReal.ofReal_pos.mpr hp_pos
    have hB₀c_real : μbox.real B₀ᶜ = 1 - p := by
      rw [probReal_compl_eq_one_sub hB₀_meas, hB₀_real]
    have hB₀c_pos : 0 < μbox B₀ᶜ := by
      rw [← ofReal_measureReal, hB₀c_real]
      exact ENNReal.ofReal_pos.mpr (sub_pos.mpr (hB₀_real ▸ hB₀_lt1))
    let φ : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦
      Real.sin (f (closestCopy x₀ y) - f x₀) * K (ε⁻¹ • (closestCopy x₀ y - x₀))
    have hφ_meas : Measurable φ := by
      have hcopy : Measurable fun y ↦ closestCopy x₀ y :=
        measurable_closestCopy.comp (measurable_const.prodMk measurable_id)
      exact (Real.continuous_sin.measurable.comp
        ((hf_meas.comp hcopy).sub measurable_const)).mul
        (hK.measurable.comp ((hcopy.sub measurable_const).const_smul ε⁻¹))
    have hφ_bdd : ∀ y ∈ B₀, |φ y| ≤ L * ε * M := by
      intro y hy
      have hball : closestCopy x₀ y ∈ Metric.ball x₀ ε := by
        rw [Metric.mem_ball, dist_comm, dist_eq_norm, norm_sub_closestCopy_eq_dist]
        exact hy
      exact single_copy_integrand_bound hMK hL0 f hf_lip hε x₀ (closestCopy x₀ y) hball
    let μcond : Measure (EuclideanSpace ℝ (Fin d)) := (μbox B₀)⁻¹ • (μbox.restrict B₀)
    have hμcond_prob : IsProbabilityMeasure μcond := by
      refine ⟨?_⟩
      rw [smul_apply, smul_eq_mul, Measure.restrict_apply_univ]
      exact ENNReal.inv_mul_cancel hB₀_pos.ne' (measure_ne_top μbox B₀)
    have hφ_mean : ∫ y, φ y ∂μcond =
        (unitBallVolume d * ε ^ d)⁻¹ *
          ∫ y, Real.sin (f y - f x₀) * K (ε⁻¹ • (y - x₀)) := by
      have h_int_box : ∫ y in torusBox d ∩ B₀, φ y =
          ∫ y, Real.sin (f y - f x₀) * K (ε⁻¹ • (y - x₀)) := by
        rw [rggDiscretizationErr_integral_eq_ball hd hK hε f hf_meas x₀]
        exact setIntegral_torusBall_closestCopy hx₀ hε hε1
          ((Real.continuous_sin.measurable.comp (hf_meas.sub measurable_const)).mul
            (hK.measurable.comp ((measurable_id.sub measurable_const).const_smul ε⁻¹)))
          (single_copy_integrand_bound hMK hL0 f hf_lip hε x₀)
      dsimp only [μcond, μbox]
      rw [integral_smul_measure, ENNReal.toReal_inv, ← measureReal_def, hB₀_real,
        uniformTorusBoxMeasure_def, Measure.restrict_smul, integral_smul_measure,
        Measure.restrict_restrict hB₀_meas, ENNReal.toReal_inv,
        ENNReal.toReal_ofReal (pow_nonneg Real.two_pi_pos.le d), Set.inter_comm B₀ (torusBox d),
        h_int_box]
      have hσ_ne : unitBallVolume d ≠ 0 := unitBallVolume_ne_zero d
      have hε_ne : (ε ^ d : ℝ) ≠ 0 := (pow_pos hε d).ne'
      have h2π_ne : ((2 * Real.pi) ^ d : ℝ) ≠ 0 := (pow_pos Real.two_pi_pos d).ne'
      dsimp only [p]
      simp only [smul_eq_mul]
      field_simp [hσ_ne, hε_ne, h2π_ne]
    let nbrSet : ({j : Fin n // j ≠ i} → EuclideanSpace ℝ (Fin d)) →
        Finset {j : Fin n // j ≠ i} := fun w ↦
      let _ : DecidablePred (fun j : {j : Fin n // j ≠ i} ↦ w j ∈ B₀) := Classical.decPred _
      Finset.univ.filter fun j ↦ w j ∈ B₀
    have hnbr_meas : Measurable nbrSet := by
      classical
      refine measurable_to_countable' fun S ↦ ?_
      have hpre : nbrSet ⁻¹' {S} =
          (⋂ j ∈ S, {w | w j ∈ B₀}) ∩ (⋂ j ∈ Sᶜ, {w | w j ∉ B₀}) := by
        ext w
        simp only [nbrSet, Set.mem_preimage, Set.mem_singleton_iff, Set.mem_inter_iff,
          Set.mem_iInter, Finset.ext_iff, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · intro hw
          refine ⟨fun j hj ↦ (hw j).mpr hj, fun j hj hmem ↦ ?_⟩
          exact (Finset.mem_compl.mp hj) ((hw j).mp hmem)
        · rintro ⟨h1, h2⟩ j
          refine ⟨fun hmem ↦ ?_, fun hj ↦ h1 j hj⟩
          by_contra hnot
          exact h2 j (Finset.mem_compl.mpr hnot) hmem
      rw [hpre]
      exact (MeasurableSet.biInter (Finset.countable_toSet S) fun j _ ↦
          hB₀_meas.preimage (measurable_pi_apply j)).inter
        (MeasurableSet.biInter (Finset.countable_toSet Sᶜ) fun j _ ↦
          (hB₀_meas.preimage (measurable_pi_apply j)).compl)
    let E_slice : Set ({j : Fin n // j ≠ i} → EuclideanSpace ℝ (Fin d)) :=
      {w | (x₀, w) ∈ E'}
    have hE_slice_meas : MeasurableSet E_slice :=
      hE'_meas.preimage (measurable_const.prodMk measurable_id)
    have hdecomp : E_slice =
        ⋃ S ∈ (Finset.univ : Finset (Finset {j : Fin n // j ≠ i})),
          (E_slice ∩ {w | nbrSet w = S}) := by
      ext w; simp
    rw [show {w | (x₀, w) ∈ E'} = E_slice from rfl, hdecomp]
    have hunion_le : ν.real (⋃ S ∈ (Finset.univ : Finset (Finset {j : Fin n // j ≠ i})),
        (E_slice ∩ {w | nbrSet w = S})) ≤
        ∑ S ∈ (Finset.univ : Finset (Finset {j : Fin n // j ≠ i})),
          ν.real (E_slice ∩ {w | nbrSet w = S}) :=
      measureReal_biUnion_finset_le _ _
    have hS_bound : ∀ S : Finset {j : Fin n // j ≠ i}, S.Nonempty →
        ν.real (E_slice ∩ {w | nbrSet w = S}) ≤
          ν.real {w | nbrSet w = S} *
            (2 * Real.exp (-(ε ^ 2 * (S.card : ℝ) * r ^ 2) / (2 * (L * M) ^ 2))) := by
      intro S hS_ne
      let A_S : {j : Fin n // j ≠ i} → Set (EuclideanSpace ℝ (Fin d)) :=
        fun j ↦ if j ∈ S then B₀ else B₀ᶜ
      have hA_meas : ∀ j, MeasurableSet (A_S j) := fun j ↦ by
        dsimp only [A_S]; split_ifs
        · exact hB₀_meas
        · exact hB₀_meas.compl
      have hbox_eq : {w : {j : Fin n // j ≠ i} → EuclideanSpace ℝ (Fin d) | nbrSet w = S} =
          Set.univ.pi A_S := by
        ext w
        simp only [nbrSet, Set.mem_ofPred_eq, Finset.ext_iff, Finset.mem_filter,
          Finset.mem_univ, true_and, Set.mem_pi, A_S]
        refine ⟨fun hw j _ ↦ ?_, fun hw j ↦ ?_⟩
        · by_cases hj : j ∈ S
          · simp [hj, (hw j).mpr hj]
          · simp [hj, mt (hw j).mp hj]
        · have hj := hw j trivial
          by_cases hjS : j ∈ S
          · simp only [hjS, ↓reduceIte] at hj
            exact iff_of_true hj hjS
          · simp only [hjS, ↓reduceIte, Set.mem_compl_iff] at hj
            exact iff_of_false hj hjS
      let ν_S : {j : Fin n // j ≠ i} → Measure (EuclideanSpace ℝ (Fin d)) :=
        fun j ↦ (μbox (A_S j))⁻¹ • (μbox.restrict (A_S j))
      have hν_S_prob : ∀ j, IsProbabilityMeasure (ν_S j) := fun j ↦ by
        refine ⟨?_⟩
        rw [smul_apply, smul_eq_mul, Measure.restrict_apply_univ]
        by_cases hj : j ∈ S
        · simp only [A_S, hj, ↓reduceIte]
          exact ENNReal.inv_mul_cancel hB₀_pos.ne' (measure_ne_top μbox B₀)
        · simp only [A_S, hj, ↓reduceIte]
          exact ENNReal.inv_mul_cancel hB₀c_pos.ne' (measure_ne_top μbox B₀ᶜ)
      let P_S := Measure.pi ν_S
      have hP_S_prob : IsProbabilityMeasure P_S := by
        refine ⟨?_⟩
        rw [Measure.pi_univ]
        exact Finset.prod_eq_one fun j _ ↦ (hν_S_prob j).measure_univ
      have hrest_eq : ν.restrict {w | nbrSet w = S} =
          (∏ j : {j : Fin n // j ≠ i}, μbox (A_S j)) • P_S := by
        rw [hbox_eq, Measure.restrict_pi_pi]
        refine Measure.pi_eq fun s _ ↦ ?_
        rw [smul_apply, smul_eq_mul, Measure.pi_pi, ← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun j _ ↦ ?_
        dsimp only [ν_S]
        rw [smul_apply, smul_eq_mul, ← mul_assoc]
        by_cases hj : j ∈ S
        · simp only [A_S, hj, ↓reduceIte]
          rw [ENNReal.mul_inv_cancel hB₀_pos.ne' (measure_ne_top μbox B₀), one_mul]
        · simp only [A_S, hj, ↓reduceIte]
          rw [ENNReal.mul_inv_cancel hB₀c_pos.ne' (measure_ne_top μbox B₀ᶜ), one_mul]
      have hnu_box_val : ν {w | nbrSet w = S} = ∏ j : {j : Fin n // j ≠ i}, μbox (A_S j) := by
        rw [hbox_eq, Measure.pi_pi]
      have hP_S_rest : P_S.restrict {w | nbrSet w = S} = P_S := by
        rw [hbox_eq, Measure.restrict_pi_pi]
        refine Measure.pi_eq fun s _ ↦ ?_
        rw [Measure.pi_pi]
        refine Finset.prod_congr rfl fun j _ ↦ ?_
        dsimp only [ν_S]
        rw [Measure.restrict_smul, Measure.restrict_restrict (hA_meas j), Set.inter_self]
      have hcond_factor : ν.real (E_slice ∩ {w | nbrSet w = S}) =
          ν.real {w | nbrSet w = S} * P_S.real (E_slice ∩ {w | nbrSet w = S}) := by
        have hPS_eq : P_S E_slice = P_S (E_slice ∩ {w | nbrSet w = S}) := by
          nth_rw 1 [← hP_S_rest]
          exact Measure.restrict_apply hE_slice_meas
        rw [measureReal_def, ← Measure.restrict_apply hE_slice_meas, hrest_eq, smul_apply,
          smul_eq_mul, ← hnu_box_val, ENNReal.toReal_mul, measureReal_def, measureReal_def,
          hPS_eq]
      let Y : {j : Fin n // j ≠ i} →
          ({j : Fin n // j ≠ i} → EuclideanSpace ℝ (Fin d)) → ℝ := fun j w ↦ φ (w j)
      have hY_indep : iIndepFun Y P_S :=
        iIndepFun_pi fun _ ↦ hφ_meas.aemeasurable
      have hY_meas : ∀ j ∈ S, AEMeasurable (Y j) P_S :=
        fun j _ ↦ (hφ_meas.comp (measurable_pi_apply j)).aemeasurable
      have hY_bdd : ∀ j ∈ S, ∀ᵐ w ∂P_S, |Y j w| ≤ L * ε * M := by
        intro j hj
        have hae_cond : ∀ᵐ y ∂μcond, y ∈ B₀ := by
          rw [ae_iff, smul_apply, smul_eq_mul, Measure.restrict_apply' hB₀_meas]
          have hempty : {y | y ∉ B₀} ∩ B₀ = ∅ := by ext y; simp
          rw [hempty, measure_empty, mul_zero]
        have hmp_j : MeasurePreserving (fun w : {k : Fin n // k ≠ i} → EuclideanSpace ℝ (Fin d) ↦
            w j) P_S μcond := by
          have h1 := measurePreserving_eval ν_S j
          have h2 : ν_S j = μcond := by simp [ν_S, A_S, hj, μcond]
          rwa [h2] at h1
        have hae_w : ∀ᵐ w ∂P_S, w j ∈ B₀ := hmp_j.quasiMeasurePreserving.ae hae_cond
        exact hae_w.mono fun w hw ↦ hφ_bdd (w j) hw
      have hY_exp : ∀ j ∈ S, ∫ w, Y j w ∂P_S = ∫ y, φ y ∂μcond := by
        intro j hj
        have hmp_j : MeasurePreserving (fun w : {k : Fin n // k ≠ i} → EuclideanSpace ℝ (Fin d) ↦
            w j) P_S μcond := by
          have h1 := measurePreserving_eval ν_S j
          have h2 : ν_S j = μcond := by simp [ν_S, A_S, hj, μcond]
          rwa [h2] at h1
        rw [← hmp_j.map_eq,
          integral_map (measurable_pi_apply j).aemeasurable hφ_meas.aestronglyMeasurable]
      have hM_pos : 0 < L * ε * M := by positivity
      have hδ_pos : 0 < ε ^ 2 * (S.card : ℝ) * r := by
        have hScard : (0 : ℝ) < S.card := Nat.cast_pos.mpr hS_ne.card_pos
        exact mul_pos (mul_pos (sq_pos_of_pos hε) hScard) hr
      have hhoeff := hoeffding_two_sided_bound_of_abs_le hY_indep hS_ne hY_meas hY_bdd hM_pos hδ_pos
      have hae_no_sphere : ∀ᵐ w ∂P_S,
          ∀ j : {k : Fin n // k ≠ i}, dist (torusQuot d x₀) (torusQuot d (w j)) ≠ ε := by
        rw [ae_all_iff]
        intro j
        have hmp_j : MeasurePreserving (fun w : {k : Fin n // k ≠ i} → EuclideanSpace ℝ (Fin d) ↦
            w j) P_S (ν_S j) := measurePreserving_eval ν_S j
        have hsp0 : (ν_S j) {y | dist (torusQuot d x₀) (torusQuot d y) = ε} = 0 := by
          dsimp only [ν_S]
          rw [smul_apply, smul_eq_mul, Measure.restrict_apply' (hA_meas j)]
          have hle : μbox ({y | dist (torusQuot d x₀) (torusQuot d y) = ε} ∩ A_S j) ≤
              μbox {y | dist (torusQuot d x₀) (torusQuot d y) = ε} :=
            measure_mono Set.inter_subset_left
          rw [le_antisymm
            (hle.trans (uniformTorusBoxMeasure_torusSphere_eq_zero hd x₀ ε).le) bot_le,
            mul_zero]
        have hpre : (fun w : {k : Fin n // k ≠ i} → EuclideanSpace ℝ (Fin d) ↦ w j) ⁻¹'
            {y | dist (torusQuot d x₀) (torusQuot d y) = ε} =
            {w | dist (torusQuot d x₀) (torusQuot d (w j)) = ε} := rfl
        rw [ae_iff]
        have hne_eq :
            {w : {k : Fin n // k ≠ i} → EuclideanSpace ℝ (Fin d) |
              ¬dist (torusQuot d x₀) (torusQuot d (w j)) ≠ ε} =
            {w | dist (torusQuot d x₀) (torusQuot d (w j)) = ε} := by ext w; simp
        rw [hne_eq, ← hpre]
        exact (hmp_j.measure_preimage
          ((measurableSet_eq_fun (((continuous_torusQuot d).comp continuous_const).dist
            (continuous_torusQuot d)).measurable measurable_const).nullMeasurableSet)).trans hsp0
      have hae_sub : ∀ᵐ w ∂P_S,
          w ∈ E_slice ∩ {w | nbrSet w = S} →
            w ∈ {w | ε ^ 2 * (S.card : ℝ) * r ≤ |∑ j ∈ S, (Y j w - ∫ w', Y j w' ∂P_S)|} := by
        filter_upwards [hae_no_sphere] with w hw_sp ⟨hw_E, hw_S⟩
        let x := meqv.symm (x₀, w)
        have hx_i : x i = x₀ := piSplitAtEquiv_symm_self i x₀ w
        have hx_ne : ∀ (j : Fin n) (hj : j ≠ i), x j = w ⟨j, hj⟩ :=
          fun j hj ↦ piSplitAtEquiv_symm_ne i x₀ w hj
        have h_dist_ne : ∀ j : Fin n, dist (torusQuot d (x i)) (torusQuot d (x j)) ≠ ε := by
          intro j
          by_cases hji : j = i
          · rw [hji, dist_self]; exact hε.ne
          · rw [hx_i, hx_ne j hji]; exact hw_sp ⟨j, hji⟩
        have hnbr_eq : rggNeighbors ε x i = S.map ⟨Subtype.val, Subtype.val_injective⟩ := by
          classical
          rw [← hw_S]
          exact rggNeighbors_piSplitAt_symm ε i x₀ w
        have hdeg_eq : rggDegree ε x i = S.card := by
          rw [rggDegree_def, hnbr_eq, Finset.card_map]
        have hkur_eq : kuramotoField (rggWeight K ε x) (fun j ↦ f (x j)) i =
            (ε ^ 2 * (S.card : ℝ))⁻¹ * ∑ j ∈ S, Y j w := by
          rw [kuramotoField_rggWeight_eq_of_dist_ne hK hε x (fun j ↦ f (x j)) i h_dist_ne,
            hdeg_eq, hnbr_eq, Finset.sum_map]
          congr 1
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          dsimp only [Y, φ]
          rw [Function.Embedding.coeFn_mk, hx_i, hx_ne j.1 j.2,
            hf_pp.sin_sub_closestCopy x₀ (w j)]
        have herr_eq : rggDiscretizationErr d K ε x f i =
            (ε ^ 2 * (S.card : ℝ))⁻¹ * ∑ j ∈ S, (Y j w - ∫ w', Y j w' ∂P_S) := by
          rw [rggDiscretizationErr_def, hkur_eq, hx_i]
          have hsum_exp : ∑ j ∈ S, (Y j w - ∫ w', Y j w' ∂P_S) =
              (∑ j ∈ S, Y j w) - (S.card : ℝ) * ∫ y, φ y ∂μcond := by
            rw [Finset.sum_sub_distrib, Finset.sum_congr rfl hY_exp, Finset.sum_const,
              nsmul_eq_mul]
          rw [hsum_exp, mul_sub, hφ_mean]
          have hScard : (S.card : ℝ) ≠ 0 := (Nat.cast_pos.mpr hS_ne.card_pos).ne'
          have hε2 : ε ^ 2 ≠ 0 := (pow_pos hε 2).ne'
          have hσ : unitBallVolume d ≠ 0 := unitBallVolume_ne_zero d
          have hεd : ε ^ d ≠ 0 := (pow_pos hε d).ne'
          have hεd2 : ε ^ (d + 2) = ε ^ 2 * ε ^ d := by ring
          rw [hεd2]
          field_simp [hScard, hε2, hσ, hεd]
        have hr_le : r ≤ |rggDiscretizationErr d K ε x f i| := hw_E
        have hdenom_pos : 0 < ε ^ 2 * (S.card : ℝ) := by
          have hScard : (0 : ℝ) < S.card := Nat.cast_pos.mpr hS_ne.card_pos
          exact mul_pos (sq_pos_of_pos hε) hScard
        rw [herr_eq, abs_mul, abs_of_pos (inv_pos.mpr hdenom_pos)] at hr_le
        have hmul := (le_inv_mul_iff₀ hdenom_pos).mp hr_le
        linarith
      have hP_le : P_S.real (E_slice ∩ {w | nbrSet w = S}) ≤
          2 * Real.exp (-(ε ^ 2 * (S.card : ℝ) * r ^ 2) / (2 * (L * M) ^ 2)) := by
        have h1 : P_S.real (E_slice ∩ {w | nbrSet w = S}) ≤
            P_S.real {w | ε ^ 2 * (S.card : ℝ) * r ≤ |∑ j ∈ S, (Y j w - ∫ w', Y j w' ∂P_S)|} := by
          rw [measureReal_def, measureReal_def]
          exact ENNReal.toReal_mono (measure_ne_top P_S _) (measure_mono_ae hae_sub)
        refine h1.trans (hhoeff.trans_eq ?_)
        congr 2
        have hScard : (S.card : ℝ) ≠ 0 := (Nat.cast_pos.mpr hS_ne.card_pos).ne'
        have hε_ne : ε ≠ 0 := hε.ne'
        have hL_ne : L ≠ 0 := (zero_lt_one.trans_le hL).ne'
        have hM_ne : M ≠ 0 := (zero_lt_one.trans_le hM).ne'
        field_simp [hScard, hε_ne, hL_ne, hM_ne]
      rw [hcond_factor]
      exact mul_le_mul_of_nonneg_left hP_le ENNReal.toReal_nonneg
    let S_low : Finset (Finset {j : Fin n // j ≠ i}) :=
      Finset.univ.filter fun S ↦ (S.card : ℝ) ≤ ((n - 1 : ℕ) : ℝ) * p / 2
    let S_high : Finset (Finset {j : Fin n // j ≠ i}) :=
      Finset.univ.filter fun S ↦ ¬((S.card : ℝ) ≤ ((n - 1 : ℕ) : ℝ) * p / 2)
    have hsplit_sum :
        (∑ S ∈ (Finset.univ : Finset (Finset {j : Fin n // j ≠ i})),
            ν.real (E_slice ∩ {w | nbrSet w = S})) =
          (∑ S ∈ S_low, ν.real (E_slice ∩ {w | nbrSet w = S})) +
            ∑ S ∈ S_high, ν.real (E_slice ∩ {w | nbrSet w = S}) :=
      (Finset.sum_filter_add_sum_filter_not _ _ _).symm
    have hlow_sum :
        (∑ S ∈ S_low, ν.real (E_slice ∩ {w | nbrSet w = S})) ≤
          Real.exp (-c₀ * ε ^ d * (n : ℝ)) := by
      have hterm_le : ∀ S ∈ S_low,
          ν.real (E_slice ∩ {w | nbrSet w = S}) ≤ ν.real {w | nbrSet w = S} :=
        fun S _ ↦ measureReal_mono Set.inter_subset_right
      have hsum_eq : (∑ S ∈ S_low, ν.real {w | nbrSet w = S}) =
          ν.real (⋃ S ∈ S_low, {w | nbrSet w = S}) := by
        rw [measureReal_biUnion_finset]
        · intro S₁ _ S₂ _ hne
          change Disjoint {w | nbrSet w = S₁} {w | nbrSet w = S₂}
          rw [Set.disjoint_iff]
          rintro w ⟨h1, h2⟩
          exact hne (h1.symm.trans h2)
        · intro S _
          exact hnbr_meas (measurableSet_singleton S)
      have hunion_sub : (⋃ S ∈ S_low, {w | nbrSet w = S}) ⊆
          {w | (rggDegree ε (meqv.symm (x₀, w)) i : ℝ) ≤ ((n - 1 : ℕ) : ℝ) * p / 2} := by
        intro w hw
        rcases Set.mem_iUnion₂.mp hw with ⟨S, hS, hwS⟩
        simp only [S_low, Finset.mem_filter, Finset.mem_univ, true_and] at hS
        have hdeg_S : rggDegree ε (meqv.symm (x₀, w)) i = S.card := by
          classical
          rw [rggDegree_def, rggNeighbors_piSplitAt_symm, Finset.card_map, ← hwS]
          dsimp only [nbrSet]
          congr 2
        simpa [hdeg_S] using hS
      have hlow_bern :
          ν.real {w | (rggDegree ε (meqv.symm (x₀, w)) i : ℝ) ≤ ((n - 1 : ℕ) : ℝ) * p / 2} ≤
            Real.exp (-(3 / 28 : ℝ) * ((n - 1 : ℕ) : ℝ) * p) := by
        let Y0 : {j : Fin n // j ≠ i} →
            ({j : Fin n // j ≠ i} → EuclideanSpace ℝ (Fin d)) → ℝ :=
          fun j w ↦ if dist (torusQuot d x₀) (torusQuot d (w j)) < ε then 1 else 0
        have hY0_meas1 : ∀ j : {j : Fin n // j ≠ i},
            Measurable fun z : EuclideanSpace ℝ (Fin d) ↦
              if dist (torusQuot d x₀) (torusQuot d z) < ε then (1 : ℝ) else 0 := fun _ ↦
          Measurable.ite (measurableSet_torusBall d x₀ ε) measurable_const measurable_const
        have hY0_indep : iIndepFun Y0 ν := iIndepFun_pi fun j ↦ (hY0_meas1 j).aemeasurable
        have hY0_meas : ∀ j ∈ (Finset.univ : Finset {j : Fin n // j ≠ i}), AEMeasurable (Y0 j) ν :=
          fun j _ ↦ ((hY0_meas1 j).comp (measurable_pi_apply j)).aemeasurable
        have hY0_bool : ∀ j ∈ (Finset.univ : Finset {j : Fin n // j ≠ i}),
            ∀ᵐ w ∂ν, Y0 j w = 0 ∨ Y0 j w = 1 := fun j _ ↦
          Eventually.of_forall fun w ↦ by dsimp only [Y0]; split_ifs <;> simp
        have hY0_mean : ∀ j ∈ (Finset.univ : Finset {j : Fin n // j ≠ i}),
            ∫ w, Y0 j w ∂ν = p := by
          intro j _
          rw [integral_eq_measureReal_one_of_ae_zero_or_one (hY0_meas j (Finset.mem_univ j))
            (hY0_bool j (Finset.mem_univ j))]
          have hev : {w : {k : Fin n // k ≠ i} → EuclideanSpace ℝ (Fin d) | Y0 j w = 1} =
              (fun w ↦ w j) ⁻¹' torusBall d x₀ ε := by
            ext w; simp [Y0, torusBall_def]
          rw [hev]
          have hmp_j : MeasurePreserving (fun w : {k : Fin n // k ≠ i} → EuclideanSpace ℝ (Fin d) ↦
              w j) ν μbox := measurePreserving_eval (fun _ ↦ μbox) j
          rw [measureReal_def, hmp_j.measure_preimage hB₀_meas.nullMeasurableSet, ← measureReal_def]
          exact hB₀_real
        have hcard_pos : 0 < (Finset.univ : Finset {j : Fin n // j ≠ i}).card := by
          rw [Finset.card_univ, hcard_ne]; omega
        have hs_ne : (Finset.univ : Finset {j : Fin n // j ≠ i}).Nonempty :=
          Finset.card_pos.mp hcard_pos
        have hbern :=
          bernstein_bernoulli_lower_tail hY0_indep hs_ne hY0_meas hY0_bool hY0_mean hp_pos
        have hcard_univ : ((Finset.univ : Finset {j : Fin n // j ≠ i}).card : ℝ) =
            ((n - 1 : ℕ) : ℝ) := by
          rw [Finset.card_univ, hcard_ne]
        rw [hcard_univ] at hbern
        have hdeg_eq : ∀ w : {k : Fin n // k ≠ i} → EuclideanSpace ℝ (Fin d),
            (rggDegree ε (meqv.symm (x₀, w)) i : ℝ) = ∑ j : {k : Fin n // k ≠ i}, Y0 j w := by
          intro w
          classical
          rw [rggDegree_def, rggNeighbors_piSplitAt_symm, Finset.card_map, Finset.card_filter,
            Nat.cast_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          dsimp only [Y0]; split_ifs <;> simp
        have hset_eq : {w | (rggDegree ε (meqv.symm (x₀, w)) i : ℝ) ≤ ((n - 1 : ℕ) : ℝ) * p / 2} =
            {w | ∑ j : {k : Fin n // k ≠ i}, Y0 j w ≤ ((n - 1 : ℕ) : ℝ) * p / 2} := by
          ext w; simp [hdeg_eq w]
        rw [hset_eq]
        exact hbern
      have hexp_le :
          Real.exp (-(3 / 28 : ℝ) * ((n - 1 : ℕ) : ℝ) * p) ≤
            Real.exp (-c₀ * ε ^ d * (n : ℝ)) := by
        refine Real.exp_le_exp.mpr ?_
        have hn_half : (n : ℝ) / 2 ≤ ((n - 1 : ℕ) : ℝ) := by
          have : (n : ℝ) ≤ 2 * ((n - 1 : ℕ) : ℝ) := by
            have : n ≤ 2 * (n - 1) := by omega
            exact_mod_cast this
          linarith
        have hc₀_le : c₀ ≤ 3 * unitBallVolume d / (56 * (2 * Real.pi) ^ d) := min_le_right _ _
        have h1 : c₀ * ε ^ d * (n : ℝ) ≤
            (3 * unitBallVolume d / (56 * (2 * Real.pi) ^ d)) * ε ^ d * (n : ℝ) := by
          gcongr
        have h2 : (3 * unitBallVolume d / (56 * (2 * Real.pi) ^ d)) * ε ^ d * (n : ℝ) ≤
            (3 / 28 : ℝ) * ((n - 1 : ℕ) : ℝ) * p := by
          dsimp only [p]
          have hmul : (3 * unitBallVolume d / (56 * (2 * Real.pi) ^ d)) * ε ^ d * (n : ℝ) =
              (3 / 28 : ℝ) * ((n : ℝ) / 2) * (unitBallVolume d * ε ^ d / (2 * Real.pi) ^ d) := by
            ring
          rw [hmul]
          gcongr
        linarith
      exact ((Finset.sum_le_sum hterm_le).trans_eq hsum_eq).trans
        ((measureReal_mono hunion_sub).trans (hlow_bern.trans hexp_le))
    have hhigh_sum :
        (∑ S ∈ S_high, ν.real (E_slice ∩ {w | nbrSet w = S})) ≤
          2 * Real.exp (-c₀ * ε ^ (d + 2) * (n : ℝ) * r ^ 2) := by
      have hterm_le : ∀ S ∈ S_high,
          ν.real (E_slice ∩ {w | nbrSet w = S}) ≤
            ν.real {w | nbrSet w = S} *
              (2 * Real.exp (-c₀ * ε ^ (d + 2) * (n : ℝ) * r ^ 2)) := by
        intro S hS
        simp only [S_high, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hS
        have hS_pos : 0 < S.card := by
          by_contra h0
          have h0' : (S.card : ℝ) = 0 := by simp [Nat.eq_zero_of_not_pos h0]
          have : 0 < ((n - 1 : ℕ) : ℝ) * p / 2 := by
            have : 0 < ((n - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
            positivity
          linarith
        have hexp_mono :
            2 * Real.exp (-(ε ^ 2 * (S.card : ℝ) * r ^ 2) / (2 * (L * M) ^ 2)) ≤
              2 * Real.exp (-c₀ * ε ^ (d + 2) * (n : ℝ) * r ^ 2) := by
          refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) zero_le_two
          have hn_half : (n : ℝ) / 2 ≤ ((n - 1 : ℕ) : ℝ) := by
            have : n ≤ 2 * (n - 1) := by omega
            have : (n : ℝ) ≤ 2 * ((n - 1 : ℕ) : ℝ) := by exact_mod_cast this
            linarith
          have hc₀_le : c₀ ≤ unitBallVolume d / (8 * L ^ 2 * M ^ 2 * (2 * Real.pi) ^ d) :=
            min_le_left _ _
          have h1 : c₀ * ε ^ (d + 2) * (n : ℝ) * r ^ 2 ≤
              (unitBallVolume d / (8 * L ^ 2 * M ^ 2 * (2 * Real.pi) ^ d)) *
                ε ^ (d + 2) * (n : ℝ) * r ^ 2 := by
            gcongr
          have h2 : (unitBallVolume d / (8 * L ^ 2 * M ^ 2 * (2 * Real.pi) ^ d)) *
              ε ^ (d + 2) * (n : ℝ) * r ^ 2 ≤
              (ε ^ 2 * (S.card : ℝ) * r ^ 2) / (2 * (L * M) ^ 2) := by
            have hL_ne : L ≠ 0 := (zero_lt_one.trans_le hL).ne'
            have hM_ne : M ≠ 0 := (zero_lt_one.trans_le hM).ne'
            have hε_ne : ε ≠ 0 := hε.ne'
            have h2π_ne : ((2 * Real.pi) ^ d : ℝ) ≠ 0 := (pow_pos Real.two_pi_pos d).ne'
            have hlow_S : ((n : ℝ) / 2) * p / 2 ≤ (S.card : ℝ) := by
              have : ((n : ℝ) / 2) * p / 2 ≤ ((n - 1 : ℕ) : ℝ) * p / 2 := by gcongr
              linarith
            have hS_bound_mul :
                (unitBallVolume d / (8 * L ^ 2 * M ^ 2 * (2 * Real.pi) ^ d)) *
                  ε ^ (d + 2) * (n : ℝ) * r ^ 2 =
                (ε ^ 2 * (((n : ℝ) / 2) * p / 2) * r ^ 2) / (2 * (L * M) ^ 2) := by
              dsimp only [p]
              have hεd2 : ε ^ (d + 2) = ε ^ d * ε ^ 2 := by ring
              rw [hεd2]
              field_simp [hL_ne, hM_ne, hε_ne, h2π_ne]
              ring
            rw [hS_bound_mul]
            exact div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlow_S (sq_nonneg ε))
                (sq_nonneg r))
              (by positivity)
          have hneg1 :
              -(ε ^ 2 * (S.card : ℝ) * r ^ 2) / (2 * (L * M) ^ 2) =
                -((ε ^ 2 * (S.card : ℝ) * r ^ 2) / (2 * (L * M) ^ 2)) :=
            neg_div _ _
          have hneg2 :
              -c₀ * ε ^ (d + 2) * (n : ℝ) * r ^ 2 =
                -(c₀ * ε ^ (d + 2) * (n : ℝ) * r ^ 2) := by
            ring
          rw [hneg1, hneg2]
          exact neg_le_neg (h1.trans h2)
        exact (hS_bound S (Finset.card_pos.mp hS_pos)).trans
          (mul_le_mul_of_nonneg_left hexp_mono ENNReal.toReal_nonneg)
      have hsum_probs : (∑ S ∈ S_high, ν.real {w | nbrSet w = S}) ≤ 1 := by
        have hsum_eq : (∑ S ∈ S_high, ν.real {w | nbrSet w = S}) =
            ν.real (⋃ S ∈ S_high, {w | nbrSet w = S}) := by
          rw [measureReal_biUnion_finset]
          · intro S₁ _ S₂ _ hne
            change Disjoint {w | nbrSet w = S₁} {w | nbrSet w = S₂}
            rw [Set.disjoint_iff]
            rintro w ⟨h1, h2⟩
            exact hne (h1.symm.trans h2)
          · intro S _
            exact hnbr_meas (measurableSet_singleton S)
        rw [hsum_eq, measureReal_def]
        exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one (μ := ν))
      calc
        ∑ S ∈ S_high, ν.real (E_slice ∩ {w | nbrSet w = S})
          ≤ ∑ S ∈ S_high, ν.real {w | nbrSet w = S} *
              (2 * Real.exp (-c₀ * ε ^ (d + 2) * (n : ℝ) * r ^ 2)) :=
            Finset.sum_le_sum hterm_le
        _ = (∑ S ∈ S_high, ν.real {w | nbrSet w = S}) *
              (2 * Real.exp (-c₀ * ε ^ (d + 2) * (n : ℝ) * r ^ 2)) :=
            (Finset.sum_mul _ _ _).symm
        _ ≤ 1 * (2 * Real.exp (-c₀ * ε ^ (d + 2) * (n : ℝ) * r ^ 2)) :=
            mul_le_mul_of_nonneg_right hsum_probs (by positivity)
        _ = 2 * Real.exp (-c₀ * ε ^ (d + 2) * (n : ℝ) * r ^ 2) := one_mul _
    calc
      ν.real (⋃ S ∈ (Finset.univ : Finset (Finset {j : Fin n // j ≠ i})),
          (E_slice ∩ {w | nbrSet w = S}))
        ≤ ∑ S ∈ (Finset.univ : Finset (Finset {j : Fin n // j ≠ i})),
            ν.real (E_slice ∩ {w | nbrSet w = S}) := hunion_le
      _ = (∑ S ∈ S_low, ν.real (E_slice ∩ {w | nbrSet w = S})) +
            ∑ S ∈ S_high, ν.real (E_slice ∩ {w | nbrSet w = S}) := hsplit_sum
      _ ≤ Real.exp (-c₀ * ε ^ d * (n : ℝ)) +
            2 * Real.exp (-c₀ * ε ^ (d + 2) * (n : ℝ) * r ^ 2) :=
          add_le_add hlow_sum hhigh_sum
      _ ≤ 2 * (Real.exp (-c₀ * ε ^ (d + 2) * (n : ℝ) * r ^ 2) +
            Real.exp (-c₀ * ε ^ d * (n : ℝ))) := by
          linarith [Real.exp_pos (-c₀ * ε ^ d * (n : ℝ))]
  rw [hE_eq, measureReal_def, Measure.prod_apply hE'_meas]
  have hle_lint : ∫⁻ x₀, ν (Prod.mk x₀ ⁻¹' E') ∂μbox ≤
      ENNReal.ofReal (2 * (Real.exp (-c₀ * ε ^ (d + 2) * (n : ℝ) * r ^ 2) +
        Real.exp (-c₀ * ε ^ d * (n : ℝ)))) := by
    have hae : ∀ᵐ x₀ ∂μbox, ν (Prod.mk x₀ ⁻¹' E') ≤
        ENNReal.ofReal (2 * (Real.exp (-c₀ * ε ^ (d + 2) * (n : ℝ) * r ^ 2) +
          Real.exp (-c₀ * ε ^ d * (n : ℝ)))) := by
      filter_upwards [uniformTorusBoxMeasure_ae_mem_torusBox d] with x₀ hx₀
      have hreal := hslice_bound x₀ hx₀
      have heq_pre : Prod.mk x₀ ⁻¹' E' = {w | (x₀, w) ∈ E'} := rfl
      rw [heq_pre, ← ofReal_measureReal]
      exact ENNReal.ofReal_le_ofReal hreal
    refine (lintegral_mono_ae hae).trans ?_
    rw [lintegral_const, measure_univ, mul_one]
  exact ENNReal.toReal_le_of_le_ofReal (by positivity) hle_lint

private lemma integrable_sin_mul_rescaled {d : ℕ}
    {K : EuclideanSpace ℝ (Fin d) → ℝ} (hK : IsInteractionKernel K) {ε : ℝ} (hε : 0 < ε)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf_meas : Measurable f)
    (x₀ : EuclideanSpace ℝ (Fin d)) :
    Integrable (fun y ↦ Real.sin (f y - f x₀) * K (ε⁻¹ • (y - x₀))) volume := by
  refine (hK.integrable_rescaled x₀ hε).mono'
    (((Real.continuous_sin.measurable.comp (hf_meas.sub measurable_const)).mul
      (hK.measurable.comp
        ((measurable_id.sub measurable_const).const_smul ε⁻¹)))).aestronglyMeasurable
    (Eventually.of_forall fun y ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hK.nonneg _)]
  exact mul_le_of_le_one_left (hK.nonneg _) (Real.abs_sin_le_one _)

private lemma abs_sin_sub_sin_of_time_lip {d : ℕ}
    {K : EuclideanSpace ℝ (Fin d) → ℝ} (hK : IsInteractionKernel K)
    {L : ℝ} (hL : 1 ≤ L) {ε η : ℝ} (hε : 0 < ε) (hη : 0 ≤ η)
    {f g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hfg : ∀ y, |f y - g y| ≤ L * kernelMoment K 1 * ε⁻¹ * η)
    (u v : EuclideanSpace ℝ (Fin d)) :
    |Real.sin (f u - f v) - Real.sin (g u - g v)| ≤
      2 * L * (unitBallVolume d)⁻¹ * ε⁻¹ * η := by
  have hL0 : 0 ≤ L := zero_le_one.trans hL
  have hκ1 : kernelMoment K 1 ≤ (unitBallVolume d)⁻¹ := hK.kernelMoment_le zero_le_one
  have hfg' : ∀ y, |f y - g y| ≤ L * (unitBallVolume d)⁻¹ * ε⁻¹ * η :=
    fun y ↦ (hfg y).trans (by gcongr)
  calc |Real.sin (f u - f v) - Real.sin (g u - g v)|
      ≤ |(f u - f v) - (g u - g v)| := Real.abs_sin_sub_sin_le _ _
    _ = |(f u - g u) - (f v - g v)| := by ring_nf
    _ ≤ |f u - g u| + |f v - g v| := abs_sub _ _
    _ ≤ L * (unitBallVolume d)⁻¹ * ε⁻¹ * η + L * (unitBallVolume d)⁻¹ * ε⁻¹ * η :=
        add_le_add (hfg' u) (hfg' v)
    _ = 2 * L * (unitBallVolume d)⁻¹ * ε⁻¹ * η := by ring

private lemma rggDiscretizationErr_integral_sub_le {d : ℕ}
    {K : EuclideanSpace ℝ (Fin d) → ℝ} (hK : IsInteractionKernel K)
    {L : ℝ} (hL : 1 ≤ L) {ε : ℝ} (hε : 0 < ε)
    {f g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf_lip : LipschitzWith ⟨L, (zero_le_one.trans hL)⟩ f)
    (hg_lip : LipschitzWith ⟨L, (zero_le_one.trans hL)⟩ g)
    {η : ℝ} (hη : 0 ≤ η) (hfg : ∀ y, |f y - g y| ≤ L * kernelMoment K 1 * ε⁻¹ * η)
    (x₀ : EuclideanSpace ℝ (Fin d)) :
    |(unitBallVolume d * ε ^ (d + 2))⁻¹ *
          (∫ y, Real.sin (f y - f x₀) * K (ε⁻¹ • (y - x₀))) -
        (unitBallVolume d * ε ^ (d + 2))⁻¹ *
          (∫ y, Real.sin (g y - g x₀) * K (ε⁻¹ • (y - x₀)))| ≤
      2 * L * (unitBallVolume d)⁻¹ * (unitBallVolume d)⁻¹ * ε⁻¹ * (η / ε ^ 2) := by
  have hσ_pos : 0 < unitBallVolume d := unitBallVolume_pos d
  have hf_int := integrable_sin_mul_rescaled hK hε hf_lip.continuous.measurable x₀
  have hg_int := integrable_sin_mul_rescaled hK hε hg_lip.continuous.measurable x₀
  rw [← mul_sub, abs_mul, abs_of_pos (inv_pos.mpr (by positivity)), ← integral_sub hf_int hg_int]
  have hnorm_le : |∫ y, (Real.sin (f y - f x₀) * K (ε⁻¹ • (y - x₀)) -
        Real.sin (g y - g x₀) * K (ε⁻¹ • (y - x₀)))| ≤
      (2 * L * (unitBallVolume d)⁻¹ * ε⁻¹ * η) * ε ^ d := by
    rw [← Real.norm_eq_abs]
    refine (norm_integral_le_integral_norm _).trans ((integral_mono (hf_int.sub hg_int).norm
      ((hK.integrable_rescaled x₀ hε).const_mul _) fun y ↦ ?_).trans_eq
      (by rw [integral_const_mul, hK.integral_rescaled x₀ hε]))
    rw [Real.norm_eq_abs, Pi.sub_apply, ← sub_mul, abs_mul, abs_of_nonneg (hK.nonneg _)]
    exact mul_le_mul_of_nonneg_right (abs_sin_sub_sin_of_time_lip hK hL hε hη hfg y x₀)
      (hK.nonneg _)
  calc (unitBallVolume d * ε ^ (d + 2))⁻¹ * _
      ≤ (unitBallVolume d * ε ^ (d + 2))⁻¹ * ((2 * L * (unitBallVolume d)⁻¹ * ε⁻¹ * η) * ε ^ d) :=
        mul_le_mul_of_nonneg_left hnorm_le (by positivity)
    _ = 2 * L * (unitBallVolume d)⁻¹ * (unitBallVolume d)⁻¹ * ε⁻¹ * (η / ε ^ 2) := by
        rw [show ε ^ (d + 2) = ε ^ d * ε ^ 2 by ring]
        field_simp [unitBallVolume_ne_zero d, hε.ne']

private lemma rggDiscretizationErr_time_lip {n d : ℕ}
    {K : EuclideanSpace ℝ (Fin d) → ℝ} (hK : IsInteractionKernel K)
    {M : ℝ} (hM : 1 ≤ M) (hMK : ∀ z, |K z| ≤ M)
    {k : Fin d → ℤ} {L : ℝ} (hL : 1 ≤ L) {ε : ℝ} (hε : 0 < ε)
    {f g : EuclideanSpace ℝ (Fin d) → ℝ}
    (_hf_pp : IsPseudoPeriodicWith f k) (_hg_pp : IsPseudoPeriodicWith g k)
    (hf_lip : LipschitzWith ⟨L, (zero_le_one.trans hL)⟩ f)
    (hg_lip : LipschitzWith ⟨L, (zero_le_one.trans hL)⟩ g)
    {η : ℝ} (hη : 0 ≤ η) (hfg : ∀ y, |f y - g y| ≤ L * kernelMoment K 1 * ε⁻¹ * η)
    {x : Fin n → EuclideanSpace ℝ (Fin d)} (i : Fin n)
    (h_ne : ∀ j : Fin n, dist (torusQuot d (x i)) (torusQuot d (x j)) ≠ ε) :
    |rggDiscretizationErr d K ε x f i - rggDiscretizationErr d K ε x g i| ≤
      2 * L * (unitBallVolume d)⁻¹ * (M + (unitBallVolume d)⁻¹) * ε⁻¹ * (η / ε ^ 2) := by
  have hL0 : 0 ≤ L := zero_le_one.trans hL
  have hM0 : 0 ≤ M := zero_le_one.trans hM
  have hσ_pos : 0 < unitBallVolume d := unitBallVolume_pos d
  have hdisc : |kuramotoField (rggWeight K ε x) (fun j ↦ f (x j)) i -
        kuramotoField (rggWeight K ε x) (fun j ↦ g (x j)) i| ≤
      2 * L * (unitBallVolume d)⁻¹ * M * ε⁻¹ * (η / ε ^ 2) := by
    rw [kuramotoField_rggWeight_eq_of_dist_ne hK hε x (fun j ↦ f (x j)) i h_ne,
      kuramotoField_rggWeight_eq_of_dist_ne hK hε x (fun j ↦ g (x j)) i h_ne]
    by_cases hdeg : rggDegree ε x i = 0
    · simp only [hdeg, CharP.cast_eq_zero, mul_zero, inv_zero, zero_mul, sub_self, abs_zero]
      positivity
    · have hdeg_pos : (0 : ℝ) < rggDegree ε x i := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hdeg)
      rw [← mul_sub, abs_mul, abs_of_pos (inv_pos.mpr (by positivity)), ← Finset.sum_sub_distrib]
      have hterm : ∀ j ∈ rggNeighbors ε x i,
          |Real.sin (f (x j) - f (x i)) * K (ε⁻¹ • (closestCopy (x i) (x j) - x i)) -
            Real.sin (g (x j) - g (x i)) * K (ε⁻¹ • (closestCopy (x i) (x j) - x i))| ≤
            2 * L * (unitBallVolume d)⁻¹ * ε⁻¹ * η * M := fun j _ ↦ by
        rw [← sub_mul, abs_mul]
        exact mul_le_mul (abs_sin_sub_sin_of_time_lip hK hL hε hη hfg (x j) (x i)) (hMK _)
          (abs_nonneg _) (by positivity)
      have hsum_le : |∑ j ∈ rggNeighbors ε x i,
          (Real.sin (f (x j) - f (x i)) * K (ε⁻¹ • (closestCopy (x i) (x j) - x i)) -
            Real.sin (g (x j) - g (x i)) * K (ε⁻¹ • (closestCopy (x i) (x j) - x i)))| ≤
          (rggDegree ε x i : ℝ) * (2 * L * (unitBallVolume d)⁻¹ * ε⁻¹ * η * M) :=
        (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum hterm).trans_eq
          (by simp [rggDegree_def, Finset.sum_const, nsmul_eq_mul]))
      calc (ε ^ 2 * (rggDegree ε x i : ℝ))⁻¹ * _
          ≤ (ε ^ 2 * (rggDegree ε x i : ℝ))⁻¹ *
              ((rggDegree ε x i : ℝ) * (2 * L * (unitBallVolume d)⁻¹ * ε⁻¹ * η * M)) :=
            mul_le_mul_of_nonneg_left hsum_le (by positivity)
        _ = 2 * L * (unitBallVolume d)⁻¹ * M * ε⁻¹ * (η / ε ^ 2) := by
            field_simp [hε.ne', hdeg_pos.ne']
  have hint_diff := rggDiscretizationErr_integral_sub_le hK hL hε hf_lip hg_lip hη hfg (x i)
  have hrew : rggDiscretizationErr d K ε x f i - rggDiscretizationErr d K ε x g i =
      (kuramotoField (rggWeight K ε x) (fun j ↦ f (x j)) i -
          kuramotoField (rggWeight K ε x) (fun j ↦ g (x j)) i) -
        ((unitBallVolume d * ε ^ (d + 2))⁻¹ *
            (∫ y, Real.sin (f y - f (x i)) * K (ε⁻¹ • (y - x i))) -
          (unitBallVolume d * ε ^ (d + 2))⁻¹ *
            (∫ y, Real.sin (g y - g (x i)) * K (ε⁻¹ • (y - x i)))) := by
    simp only [rggDiscretizationErr_def]; ring
  rw [hrew]
  calc _ ≤ 2 * L * (unitBallVolume d)⁻¹ * M * ε⁻¹ * (η / ε ^ 2) +
          2 * L * (unitBallVolume d)⁻¹ * (unitBallVolume d)⁻¹ * ε⁻¹ * (η / ε ^ 2) :=
        (abs_sub _ _).trans (add_le_add hdisc hint_diff)
    _ = 2 * L * (unitBallVolume d)⁻¹ * (M + (unitBallVolume d)⁻¹) * ε⁻¹ * (η / ε ^ 2) := by ring

private lemma continuousOn_rggDiscretizationErr {n d : ℕ}
    {K : EuclideanSpace ℝ (Fin d) → ℝ} (hK : IsInteractionKernel K)
    {L : ℝ} (hL : 1 ≤ L) {ε : ℝ} (hε : 0 < ε) {T : ℝ}
    {u : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hu_lip : ∀ t ∈ Set.Icc 0 T, LipschitzWith ⟨L, (zero_le_one.trans hL)⟩ (u t))
    (hu_time : ∀ t₁ ∈ Set.Icc 0 T, ∀ t₂ ∈ Set.Icc 0 T, ∀ y,
      |u t₁ y - u t₂ y| ≤ L * kernelMoment K 1 * ε⁻¹ * |t₁ - t₂|)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (i : Fin n) :
    ContinuousOn (fun t ↦ rggDiscretizationErr d K ε x (u t) i) (Set.Icc 0 T) := by
  have hσ_pos : 0 < unitBallVolume d := unitBallVolume_pos d
  have hu_y_cont : ∀ y, ContinuousOn (fun t ↦ u t y) (Set.Icc 0 T) := fun y ↦ by
    rw [Metric.continuousOn_iff]
    intro t₀ ht₀ r hr
    let Ct : ℝ := max (L * kernelMoment K 1 * ε⁻¹) 0 + 1
    have hCt_pos : 0 < Ct := by positivity
    refine ⟨r / Ct, div_pos hr hCt_pos, fun t ht hdist ↦ ?_⟩
    rw [Real.dist_eq] at hdist ⊢
    calc |u t y - u t₀ y| ≤ L * kernelMoment K 1 * ε⁻¹ * |t - t₀| := hu_time t ht t₀ ht₀ y
      _ ≤ Ct * |t - t₀| := mul_le_mul_of_nonneg_right
          ((le_max_left _ _).trans (le_add_of_nonneg_right zero_le_one)) (abs_nonneg _)
      _ < Ct * (r / Ct) := mul_lt_mul_of_pos_left hdist hCt_pos
      _ = r := mul_div_cancel₀ r hCt_pos.ne'
  have hterm1 : ContinuousOn (fun t ↦ kuramotoField (rggWeight K ε x) (fun j ↦ u t (x j)) i)
      (Set.Icc 0 T) := by
    simp only [kuramotoField_apply]
    refine Finset.induction_on Finset.univ continuousOn_const fun j s hj ih ↦ by
      simp only [Finset.sum_insert hj]
      exact (continuousOn_const.mul
        (Real.continuous_sin.comp_continuousOn ((hu_y_cont (x j)).sub (hu_y_cont (x i))))).add ih
  have hterm2 : ContinuousOn (fun t ↦ (unitBallVolume d * ε ^ (d + 2))⁻¹ *
      ∫ y, Real.sin (u t y - u t (x i)) * K (ε⁻¹ • (y - x i))) (Set.Icc 0 T) := by
    rw [Metric.continuousOn_iff]
    intro t₀ ht₀ r hr
    let Ci : ℝ := 2 * L * (unitBallVolume d)⁻¹ * (unitBallVolume d)⁻¹ * ε⁻¹ * (1 / ε ^ 2) + 1
    have hCi_pos : 0 < Ci := by positivity
    refine ⟨r / Ci, div_pos hr hCi_pos, fun t ht hdist ↦ ?_⟩
    rw [Real.dist_eq] at hdist ⊢
    have hint_le := rggDiscretizationErr_integral_sub_le hK hL hε (hu_lip t ht) (hu_lip t₀ ht₀)
      (abs_nonneg (t - t₀)) (fun y ↦ hu_time t ht t₀ ht₀ y) (x i)
    calc _ ≤ (2 * L * (unitBallVolume d)⁻¹ * (unitBallVolume d)⁻¹ * ε⁻¹ * (1 / ε ^ 2)) *
            |t - t₀| := by convert hint_le using 1; ring
      _ ≤ Ci * |t - t₀| :=
          mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (abs_nonneg _)
      _ < Ci * (r / Ci) := mul_lt_mul_of_pos_left hdist hCi_pos
      _ = r := mul_div_cancel₀ r hCi_pos.ne'
  exact hterm1.sub hterm2

private lemma measurableSet_exists_Icc_le_abs {α : Type*} [MeasurableSpace α]
    {T δ : ℝ} (hT : 0 < T) {g : α → ℝ → ℝ}
    (hg_meas : ∀ t ∈ Set.Icc 0 T, Measurable fun x ↦ g x t)
    (hg_cont : ∀ x, ContinuousOn (g x) (Set.Icc 0 T)) :
    MeasurableSet {x : α | ∃ t : Set.Icc 0 T, δ ≤ |g x t.1|} := by
  let gridPt : (k : ℕ) → Fin (k + 2) → ℝ := fun k m ↦ (m : ℝ) / ((k + 1 : ℕ) : ℝ) * T
  have hgrid_mem : ∀ (k : ℕ) (m : Fin (k + 2)), gridPt k m ∈ Set.Icc 0 T := fun k m ↦ by
    refine ⟨by positivity, ?_⟩
    have hm_le : (m : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_of_lt_succ m.isLt
    exact (mul_le_mul_of_nonneg_right (div_le_one_of_le₀ hm_le (Nat.cast_nonneg _)) hT.le).trans_eq
      (one_mul T)
  have hgrid_approx : ∀ (t : ℝ) (_ht : t ∈ Set.Icc 0 T) (k : ℕ),
      ∃ m : Fin (k + 2), dist (gridPt k m) t ≤ T / ((k + 1 : ℕ) : ℝ) := fun t ht k ↦ by
    let N : ℝ := ((k + 1 : ℕ) : ℝ)
    have hN_pos : 0 < N := Nat.cast_pos.mpr (Nat.succ_pos k)
    let m₀ : ℕ := Nat.floor (t / T * N)
    have hm₀_le : m₀ ≤ k + 1 := Nat.floor_le_of_le <|
      (mul_le_mul_of_nonneg_right (div_le_one_of_le₀ ht.2 hT.le) hN_pos.le).trans_eq (one_mul N)
    let m : Fin (k + 2) := ⟨m₀, Nat.lt_succ_of_le hm₀_le⟩
    refine ⟨m, ?_⟩
    have hfl_le : (m₀ : ℝ) ≤ t / T * N :=
      Nat.floor_le (mul_nonneg (div_nonneg ht.1 hT.le) hN_pos.le)
    have hlt_fl : t / T * N < (m₀ : ℝ) + 1 := Nat.lt_floor_add_one _
    have hlow : gridPt k m ≤ t := by
      dsimp only [gridPt, m]
      calc (m₀ : ℝ) / N * T ≤ (t / T * N) / N * T :=
            mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hfl_le hN_pos.le) hT.le
        _ = t := by field_simp [hT.ne', hN_pos.ne']
    have hhigh : t ≤ gridPt k m + T / N := by
      dsimp only [gridPt, m]
      have h1 : t < (((m₀ : ℝ) + 1) / N) * T := calc
        t = (t / T * N) / N * T := by field_simp [hT.ne', hN_pos.ne']
        _ < (((m₀ : ℝ) + 1) / N) * T :=
            mul_lt_mul_of_pos_right (div_lt_div_of_pos_right hlt_fl hN_pos) hT
      have h2 : (((m₀ : ℝ) + 1) / N) * T = (m₀ : ℝ) / N * T + T / N := by ring
      linarith
    rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hlow)]; linarith
  have heq_set : {x : α | ∃ t : Set.Icc 0 T, δ ≤ |g x t.1|} =
      ⋂ r : ℕ, ⋃ k : ℕ, ⋃ m : Fin (k + 2),
        {x : α | δ - 1 / ((r : ℝ) + 1) < |g x (gridPt k m)|} := by
    ext x; simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_iUnion]
    have hcont_abs : ContinuousOn (fun s ↦ |g x s|) (Set.Icc 0 T) := (hg_cont x).norm
    constructor
    · rintro ⟨⟨t, ht⟩, hδt⟩ r
      rcases Metric.continuousOn_iff.mp hcont_abs t ht (1 / ((r : ℝ) + 1)) (by positivity)
        with ⟨η, hη, hη_ball⟩
      rcases exists_nat_gt (T / η) with ⟨k, hk⟩
      have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos k)
      have hstep_lt : T / ((k + 1 : ℕ) : ℝ) < η := by
        have hT_lt : T < (k : ℝ) * η := (div_lt_iff₀ hη).mp hk
        have hk_lt : (k : ℝ) < ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.lt_succ_self k
        rw [div_lt_iff₀ hk1_pos]; nlinarith
      rcases hgrid_approx t ht k with ⟨m, hm⟩
      refine ⟨k, m, ?_⟩
      have hdist_val := hη_ball (gridPt k m) (hgrid_mem k m) (hm.trans_lt hstep_lt)
      rw [Real.dist_eq, abs_lt] at hdist_val; linarith
    · intro hx
      rcases isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr hT.le) hcont_abs with
        ⟨t_max, ht_max, hmax⟩
      refine ⟨⟨t_max, ht_max⟩, ?_⟩
      have hle_all : ∀ r : ℕ, δ - 1 / ((r : ℝ) + 1) ≤ |g x t_max| := fun r ↦ by
        rcases hx r with ⟨k, m, hm⟩; exact hm.le.trans (hmax (hgrid_mem k m))
      have htend : Tendsto (fun r : ℕ ↦ δ - 1 / ((r : ℝ) + 1)) atTop (𝓝 δ) := by
        simpa only [sub_zero] using
          (tendsto_const_nhds (x := δ)).sub tendsto_one_div_add_atTop_nhds_zero_nat
      exact le_of_tendsto htend (Eventually.of_forall hle_all)
  rw [heq_set]
  exact MeasurableSet.iInter fun r ↦ MeasurableSet.iUnion fun k ↦ MeasurableSet.iUnion fun m ↦
    measurableSet_lt measurable_const (hg_meas (gridPt k m) (hgrid_mem k m)).norm

private lemma uniform_grid_union_bound {n d : ℕ} (hd : 1 ≤ d) (hn : 2 ≤ n)
    {T : ℝ} (hT : 0 < T)
    {K : EuclideanSpace ℝ (Fin d) → ℝ} (hK : IsInteractionKernel K)
    {M : ℝ} (hM : 1 ≤ M) (hMK : ∀ z, |K z| ≤ M)
    {k : Fin d → ℤ} {L : ℝ} (hL : 1 ≤ L)
    {ε δ Δt : ℝ} (hε : 0 < ε) (hε1 : ε < 1) (hδ : 0 < δ) (hΔt : 0 < Δt)
    (hstep_err : 2 * L * (unitBallVolume d)⁻¹ * (M + (unitBallVolume d)⁻¹) * ε⁻¹ * (Δt / ε ^ 2) ≤
      δ / 2)
    {u : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hu_pp : ∀ t ∈ Set.Icc 0 T, IsPseudoPeriodicWith (u t) k)
    (hu_lip : ∀ t ∈ Set.Icc 0 T, LipschitzWith ⟨L, (zero_le_one.trans hL)⟩ (u t))
    (hu_time : ∀ t₁ ∈ Set.Icc 0 T, ∀ t₂ ∈ Set.Icc 0 T, ∀ y,
      |u t₁ y - u t₂ y| ≤ L * kernelMoment K 1 * ε⁻¹ * |t₁ - t₂|)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Fin n → Ω → EuclideanSpace ℝ (Fin d)}
    (h_indep : iIndepFun X P)
    (h_law : ∀ i : Fin n, Measure.map (X i) P = uniformTorusBoxMeasure d) :
    let c₀ : ℝ := min (unitBallVolume d / (8 * L ^ 2 * M ^ 2 * (2 * Real.pi) ^ d))
      (3 * unitBallVolume d / (56 * (2 * Real.pi) ^ d))
    P.real {ω | ∃ (i : Fin n) (t : Set.Icc 0 T),
        δ ≤ |rggDiscretizationErr d K ε (fun j ↦ X j ω) (u t.1) i|} ≤
      2 * ((Nat.ceil (T / Δt) : ℝ) + 1) * (n : ℝ) *
        (Real.exp (-(c₀ / 4) * ε ^ (d + 2) * (n : ℝ) * δ ^ 2) +
          Real.exp (-c₀ * ε ^ d * (n : ℝ))) := by
  intro c₀
  have hL0 : 0 ≤ L := zero_le_one.trans hL
  have : IsProbabilityMeasure P := h_indep.isProbabilityMeasure
  have : IsProbabilityMeasure (uniformTorusBoxMeasure d) :=
    isProbabilityMeasure_uniformTorusBoxMeasure d
  have hX_meas : ∀ i : Fin n, AEMeasurable (X i) P :=
    fun i ↦ aemeasurable_of_map_eq_uniform (h_law i)
  let μpi := Measure.pi fun _ : Fin n ↦ uniformTorusBoxMeasure d
  have hpi : Measure.map (fun ω j ↦ X j ω) P = μpi := map_iid_uniform h_indep h_law
  let E : Set (Fin n → EuclideanSpace ℝ (Fin d)) :=
    {x | ∃ (i : Fin n) (t : Set.Icc 0 T), δ ≤ |rggDiscretizationErr d K ε x (u t.1) i|}
  have hE_meas : MeasurableSet E := by
    have heq : E = ⋃ i : Fin n,
        {x | ∃ t : Set.Icc 0 T, δ ≤ |rggDiscretizationErr d K ε x (u t.1) i|} := by ext x; simp [E]
    rw [heq]
    exact MeasurableSet.iUnion fun i ↦ measurableSet_exists_Icc_le_abs hT
      (fun t ht ↦ measurable_rggDiscretizationErr hK hL0 (hu_lip t ht) i)
      (fun x ↦ continuousOn_rggDiscretizationErr hK hL hε hu_lip hu_time x i)
  have hE_eq : P.real {ω | ∃ (i : Fin n) (t : Set.Icc 0 T),
      δ ≤ |rggDiscretizationErr d K ε (fun j ↦ X j ω) (u t.1) i|} = μpi.real E := by
    change P.real ((fun ω j ↦ X j ω) ⁻¹' E) = μpi.real E
    rw [measureReal_def,
      ← Measure.map_apply_of_aemeasurable (aemeasurable_pi_iff.mpr hX_meas) hE_meas,
      hpi, ← measureReal_def]
  let M_grid : ℕ := Nat.ceil (T / Δt)
  let t_grid : Fin (M_grid + 1) → ℝ := fun m ↦ min T ((m : ℝ) * Δt)
  have ht_grid_mem : ∀ m : Fin (M_grid + 1), t_grid m ∈ Set.Icc 0 T := fun m ↦
    ⟨le_min hT.le (mul_nonneg (Nat.cast_nonneg _) hΔt.le), min_le_left _ _⟩
  have ht_grid_approx : ∀ t ∈ Set.Icc 0 T, ∃ m : Fin (M_grid + 1), |t - t_grid m| ≤ Δt :=
    fun t ht ↦ by
    let m₀ : ℕ := Nat.floor (t / Δt)
    have hm₀_le : m₀ ≤ M_grid :=
      Nat.floor_le_of_le ((div_le_div_of_nonneg_right ht.2 hΔt.le).trans (Nat.le_ceil _))
    let m : Fin (M_grid + 1) := ⟨m₀, Nat.lt_succ_of_le hm₀_le⟩
    refine ⟨m, ?_⟩
    have hm_le_t : (m₀ : ℝ) * Δt ≤ t :=
      (le_div_iff₀ hΔt).mp (Nat.floor_le (div_nonneg ht.1 hΔt.le))
    have ht_lt_m : t < ((m₀ : ℝ) + 1) * Δt := (div_lt_iff₀ hΔt).mp (Nat.lt_floor_add_one _)
    rw [show t_grid m = (m₀ : ℝ) * Δt from min_eq_right (hm_le_t.trans ht.2),
      abs_of_nonneg (sub_nonneg.mpr hm_le_t)]
    linarith
  have hae_no_coll : ∀ᵐ x ∂μpi,
      ∀ i j : Fin n, dist (torusQuot d (x i)) (torusQuot d (x j)) ≠ ε :=
    ae_dist_torusQuot_ne hd hε (iIndepFun_pi fun _ ↦ measurable_id.aemeasurable)
      (fun j ↦ (measurePreserving_eval (fun _ : Fin n ↦ uniformTorusBoxMeasure d) j).map_eq)
  let U_grid : Set (Fin n → EuclideanSpace ℝ (Fin d)) :=
    ⋃ p ∈ (Finset.univ : Finset (Fin (M_grid + 1) × Fin n)),
      {x | δ / 2 ≤ |rggDiscretizationErr d K ε x (u (t_grid p.1)) p.2|}
  have hE_sub_ae : E ≤ᵐ[μpi] U_grid := by
    have hσ_pos : 0 < unitBallVolume d := unitBallVolume_pos d
    filter_upwards [hae_no_coll] with x hx_ne ⟨i, ⟨t, ht⟩, hδ_le⟩
    rcases ht_grid_approx t ht with ⟨m, hm_dist⟩
    have hlip := rggDiscretizationErr_time_lip hK hM hMK hL hε
      (hu_pp t ht) (hu_pp (t_grid m) (ht_grid_mem m))
      (hu_lip t ht) (hu_lip (t_grid m) (ht_grid_mem m))
      (abs_nonneg (t - t_grid m)) (fun y ↦ hu_time t ht (t_grid m) (ht_grid_mem m) y) i (hx_ne i)
    have hstep_t : 2 * L * (unitBallVolume d)⁻¹ * (M + (unitBallVolume d)⁻¹) * ε⁻¹ *
        (|t - t_grid m| / ε ^ 2) ≤ δ / 2 :=
      (mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_right hm_dist (sq_nonneg ε)) (by positivity)).trans hstep_err
    have habs_diff : |rggDiscretizationErr d K ε x (u t) i| -
        |rggDiscretizationErr d K ε x (u (t_grid m)) i| ≤ δ / 2 :=
      (abs_sub_abs_le_abs_sub _ _).trans (hlip.trans hstep_t)
    refine Set.mem_iUnion₂.mpr ⟨(m, i), Finset.mem_univ _, ?_⟩
    rw [Set.mem_ofPred_eq]; linarith
  have h_term : ∀ p : Fin (M_grid + 1) × Fin n,
      μpi.real {x | δ / 2 ≤ |rggDiscretizationErr d K ε x (u (t_grid p.1)) p.2|} ≤
        2 * (Real.exp (-(c₀ / 4) * ε ^ (d + 2) * (n : ℝ) * δ ^ 2) +
          Real.exp (-c₀ * ε ^ d * (n : ℝ))) := fun ⟨m, i⟩ ↦
    (fixed_time_point_tail_bound hd hn hK hM hMK hL (hu_pp (t_grid m) (ht_grid_mem m))
      (hu_lip (t_grid m) (ht_grid_mem m)) hε hε1 (half_pos hδ) i).trans_eq (by
        dsimp only [c₀]; congr 2; ring)
  rw [hE_eq]
  have hE_le_U : μpi.real E ≤ μpi.real U_grid := by
    rw [measureReal_def, measureReal_def]
    exact ENNReal.toReal_mono (measure_ne_top μpi _) (measure_mono_ae hE_sub_ae)
  calc μpi.real E ≤ μpi.real U_grid := hE_le_U
    _ ≤ ∑ p ∈ (Finset.univ : Finset (Fin (M_grid + 1) × Fin n)),
          μpi.real {x | δ / 2 ≤ |rggDiscretizationErr d K ε x (u (t_grid p.1)) p.2|} :=
        measureReal_biUnion_finset_le _ _
    _ ≤ ∑ _p ∈ (Finset.univ : Finset (Fin (M_grid + 1) × Fin n)),
          2 * (Real.exp (-(c₀ / 4) * ε ^ (d + 2) * (n : ℝ) * δ ^ 2) +
            Real.exp (-c₀ * ε ^ d * (n : ℝ))) := Finset.sum_le_sum fun p _ ↦ h_term p
    _ = 2 * ((Nat.ceil (T / Δt) : ℝ) + 1) * (n : ℝ) *
          (Real.exp (-(c₀ / 4) * ε ^ (d + 2) * (n : ℝ) * δ ^ 2) +
            Real.exp (-c₀ * ε ^ d * (n : ℝ))) := by
        simp [Finset.sum_const, Fintype.card_prod, M_grid, nsmul_eq_mul]; ring

private lemma abs_rggDiscretizationErr_le {n d : ℕ}
    {K : EuclideanSpace ℝ (Fin d) → ℝ} (hK : IsInteractionKernel K)
    {M : ℝ} (hM : 1 ≤ M) (hMK : ∀ z, |K z| ≤ M)
    {k : Fin d → ℤ} {L : ℝ} (hL : 1 ≤ L) {ε : ℝ} (hε : 0 < ε)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf_pp : IsPseudoPeriodicWith f k)
    (hf_lip : LipschitzWith ⟨L, (zero_le_one.trans hL)⟩ f)
    {x : Fin n → EuclideanSpace ℝ (Fin d)} (i : Fin n)
    (h_ne : ∀ j : Fin n, dist (torusQuot d (x i)) (torusQuot d (x j)) ≠ ε) :
    |rggDiscretizationErr d K ε x f i| ≤ L * (M + (unitBallVolume d)⁻¹) * ε⁻¹ := by
  have hL0 : 0 ≤ L := zero_le_one.trans hL
  have hM0 : 0 ≤ M := zero_le_one.trans hM
  have hσ_pos : 0 < unitBallVolume d := unitBallVolume_pos d
  have hdisc : |kuramotoField (rggWeight K ε x) (fun j ↦ f (x j)) i| ≤ L * M * ε⁻¹ := by
    rw [kuramotoField_rggWeight_eq_of_dist_ne hK hε x (fun j ↦ f (x j)) i h_ne]
    by_cases hdeg : rggDegree ε x i = 0
    · simp only [hdeg, CharP.cast_eq_zero, mul_zero, inv_zero, zero_mul, abs_zero]; positivity
    · have hdeg_pos : (0 : ℝ) < rggDegree ε x i := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hdeg)
      rw [abs_mul, abs_of_pos (inv_pos.mpr (by positivity))]
      have hterm : ∀ j ∈ rggNeighbors ε x i,
          |Real.sin (f (x j) - f (x i)) * K (ε⁻¹ • (closestCopy (x i) (x j) - x i))| ≤
            L * ε * M := fun j hj ↦ by
        rw [← hf_pp.sin_sub_closestCopy (x i) (x j)]
        have hball : closestCopy (x i) (x j) ∈ Metric.ball (x i) ε := by
          rw [Metric.mem_ball, dist_comm, dist_eq_norm, norm_sub_closestCopy_eq_dist]
          exact (mem_rggNeighbors_iff.mp hj).2
        exact single_copy_integrand_bound hMK hL0 f hf_lip hε (x i) _ hball
      have hsum : |∑ j ∈ rggNeighbors ε x i,
          Real.sin (f (x j) - f (x i)) * K (ε⁻¹ • (closestCopy (x i) (x j) - x i))| ≤
          (rggDegree ε x i : ℝ) * (L * ε * M) :=
        (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum hterm).trans_eq
          (by simp [rggDegree_def, Finset.sum_const, nsmul_eq_mul]))
      calc (ε ^ 2 * (rggDegree ε x i : ℝ))⁻¹ * _
          ≤ (ε ^ 2 * (rggDegree ε x i : ℝ))⁻¹ * ((rggDegree ε x i : ℝ) * (L * ε * M)) :=
            mul_le_mul_of_nonneg_left hsum (by positivity)
        _ = L * M * ε⁻¹ := by field_simp [hε.ne', hdeg_pos.ne']
  have hint : |(unitBallVolume d * ε ^ (d + 2))⁻¹ *
      ∫ y, Real.sin (f y - f (x i)) * K (ε⁻¹ • (y - x i))| ≤ L * (unitBallVolume d)⁻¹ * ε⁻¹ := by
    have hf_int := integrable_sin_mul_rescaled hK hε hf_lip.continuous.measurable (x i)
    rw [abs_mul, abs_of_pos (inv_pos.mpr (by positivity))]
    have hnorm : |∫ y, Real.sin (f y - f (x i)) * K (ε⁻¹ • (y - x i))| ≤ (L * ε) * ε ^ d := by
      rw [← Real.norm_eq_abs]
      refine (norm_integral_le_integral_norm _).trans ((integral_mono hf_int.norm
        ((hK.integrable_rescaled (x i) hε).const_mul (L * ε)) fun y ↦ ?_).trans_eq
        (by rw [integral_const_mul, hK.integral_rescaled (x i) hε]))
      by_cases hy : ‖y - x i‖ ≤ ε
      · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hK.nonneg _)]
        refine mul_le_mul_of_nonneg_right ?_ (hK.nonneg _)
        calc |Real.sin (f y - f (x i))| ≤ |f y - f (x i)| := Real.abs_sin_le_abs
          _ = dist (f y) (f (x i)) := (Real.dist_eq _ _).symm
          _ ≤ L * dist y (x i) := hf_lip.dist_le_mul y (x i)
          _ = L * ‖y - x i‖ := by rw [dist_eq_norm]
          _ ≤ L * ε := mul_le_mul_of_nonneg_left hy hL0
      · have hnorm1 : 1 < ‖ε⁻¹ • (y - x i)‖ := by
          rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hε.le)]
          exact (one_lt_inv_mul₀ hε).mpr (lt_of_not_ge hy)
        simp [hK.eq_zero_of_one_lt_norm hnorm1]
    calc (unitBallVolume d * ε ^ (d + 2))⁻¹ * _
        ≤ (unitBallVolume d * ε ^ (d + 2))⁻¹ * ((L * ε) * ε ^ d) :=
          mul_le_mul_of_nonneg_left hnorm (by positivity)
      _ = L * (unitBallVolume d)⁻¹ * ε⁻¹ := by
          rw [show ε ^ (d + 2) = ε ^ d * ε ^ 2 by ring]
          field_simp [unitBallVolume_ne_zero d, hε.ne']
  rw [rggDiscretizationErr_def]
  calc |kuramotoField (rggWeight K ε x) (fun j ↦ f (x j)) i - _|
      ≤ L * M * ε⁻¹ + L * (unitBallVolume d)⁻¹ * ε⁻¹ := (abs_sub _ _).trans (add_le_add hdisc hint)
    _ = L * (M + (unitBallVolume d)⁻¹) * ε⁻¹ := by ring

/-- **Uniform-in-space-and-time discretization tail bound**: for `d ≥ 1`, `T > 0`, bounded
interaction kernel `K` (`|K z| ≤ M` with `M ≥ 1`), and spatial Lipschitz bound `L ≥ 1`, there
exist uniform constants `C, C' > 0` (independent of `n`, `ε`, `δ`, `k`, `u`, and the probability
space) such that for all `n`, `ε ∈ (0, 1)`, `δ > 0`, pseudo-periodic `u` with spatial Lipschitz
constant `L` and time-Lipschitz constant `L * kernelMoment K 1 * ε⁻¹`, and i.i.d. uniform torus
vertices `X`, the probability that `sup_{i, t ∈ [0, T]} |rggDiscretizationErr d K ε X (u t) i| ≥ δ`
is at most `C * n^3 * (exp (-C' * ε^(d + 2) * n * δ^2) + exp (-C' * ε^d * n))`. -/
theorem rggDiscretizationErr_sup_tail_bound {d : ℕ} (hd : 1 ≤ d)
    {T : ℝ} (hT : 0 < T)
    {K : EuclideanSpace ℝ (Fin d) → ℝ} (hK : IsInteractionKernel K)
    {M : ℝ} (hM : 1 ≤ M) (hMK : ∀ z, |K z| ≤ M)
    {L : ℝ} (hL : 1 ≤ L) :
    ∃ C C' : ℝ, 0 < C ∧ 0 < C' ∧
      ∀ {n : ℕ} {ε δ : ℝ}, ε ∈ Set.Ioo 0 1 → 0 < δ →
      ∀ {k : Fin d → ℤ} {u : ℝ → EuclideanSpace ℝ (Fin d) → ℝ},
        (∀ t ∈ Set.Icc 0 T, IsPseudoPeriodicWith (u t) k) →
        (∀ t ∈ Set.Icc 0 T, LipschitzWith ⟨L, (zero_le_one.trans hL)⟩ (u t)) →
        (∀ t₁ ∈ Set.Icc 0 T, ∀ t₂ ∈ Set.Icc 0 T, ∀ y,
          |u t₁ y - u t₂ y| ≤ L * kernelMoment K 1 * ε⁻¹ * |t₁ - t₂|) →
      ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
        {X : Fin n → Ω → EuclideanSpace ℝ (Fin d)},
        iIndepFun X P →
        (∀ i : Fin n, Measure.map (X i) P = uniformTorusBoxMeasure d) →
        P.real {ω | ∃ (i : Fin n) (t : Set.Icc 0 T),
            δ ≤ |rggDiscretizationErr d K ε (fun j ↦ X j ω) (u t.1) i|} ≤
          C * (n : ℝ) ^ 3 *
            (Real.exp (-C' * ε ^ (d + 2) * (n : ℝ) * δ ^ 2) +
              Real.exp (-C' * ε ^ d * (n : ℝ))) := by
  have hL_pos : 0 < L := zero_lt_one.trans_le hL
  have hM_pos : 0 < M := zero_lt_one.trans_le hM
  have hσ_pos : 0 < unitBallVolume d := unitBallVolume_pos d
  have h2π_pos : 0 < (2 * Real.pi) ^ d := pow_pos Real.two_pi_pos d
  let C_B : ℝ := L * (M + (unitBallVolume d)⁻¹)
  let A : ℝ := 4 * L * (unitBallVolume d)⁻¹ * (M + (unitBallVolume d)⁻¹)
  let c₀ : ℝ := min (unitBallVolume d / (8 * L ^ 2 * M ^ 2 * (2 * Real.pi) ^ d))
    (3 * unitBallVolume d / (56 * (2 * Real.pi) ^ d))
  have hCB_pos : 0 < C_B := by positivity
  have hA_pos : 0 < A := by positivity
  have hc₀_pos : 0 < c₀ := lt_min (by positivity) (by positivity)
  let C' : ℝ := c₀ / 4
  have hC'_pos : 0 < C' := by positivity
  let C : ℝ := max (max (Real.exp 1) (Real.exp C')) (2 * (A * T * C' ^ 2 * C_B ^ 3 + 2))
  have hC_pos : 0 < C := (Real.exp_pos 1).trans_le ((le_max_left _ _).trans (le_max_left _ _))
  refine ⟨C, C', hC_pos, hC'_pos, ?_⟩
  intro n ε δ ⟨hε, hε1⟩ hδ k u hu_pp hu_lip hu_time Ω _ P X h_indep h_law
  rcases Nat.lt_or_ge n 2 with hn_lt | hn
  · interval_cases n
    · have hE : {ω : Ω | ∃ (i : Fin 0) (t : Set.Icc 0 T),
          δ ≤ |rggDiscretizationErr d K ε (fun j ↦ X j ω) (u t.1) i|} = ∅ := by ext ω; simp
      rw [hE, measureReal_empty]; simp
    · have : Nonempty (Fin 1) := ⟨0⟩
      have : IsProbabilityMeasure P := h_indep.isProbabilityMeasure
      have hεd : ε ^ d ≤ 1 := pow_le_one₀ hε.le hε1.le
      have hexp : Real.exp (-C') ≤ Real.exp (-C' * ε ^ d * ((1 : ℕ) : ℝ)) :=
        Real.exp_le_exp.mpr (by simp only [Nat.cast_one, mul_one]; nlinarith)
      have h1 : Real.exp C' ≤ C * ((1 : ℕ) : ℝ) ^ 3 := by
        simp only [Nat.cast_one, one_pow, mul_one]
        exact (le_max_right (Real.exp 1) (Real.exp C')).trans (le_max_left _ _)
      have h2 : Real.exp (-C') ≤ Real.exp (-C' * ε ^ (d + 2) * ((1 : ℕ) : ℝ) * δ ^ 2) +
          Real.exp (-C' * ε ^ d * ((1 : ℕ) : ℝ)) :=
        hexp.trans (le_add_of_nonneg_left (Real.exp_pos _).le)
      calc P.real _ ≤ 1 := (measureReal_mono (Set.subset_univ _)).trans_eq
            (by rw [measureReal_def, measure_univ, ENNReal.toReal_one])
        _ = Real.exp C' * Real.exp (-C') := by rw [← Real.exp_add]; simp
        _ ≤ _ := mul_le_mul h1 h2 (Real.exp_pos _).le (by positivity)
  · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
    have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
    have : IsProbabilityMeasure P := h_indep.isProbabilityMeasure
    by_cases hδ_big : C_B * ε⁻¹ < δ
    · have hae : {ω : Ω | ∃ (i : Fin n) (t : Set.Icc 0 T),
          δ ≤ |rggDiscretizationErr d K ε (fun j ↦ X j ω) (u t.1) i|} ≤ᵐ[P] (∅ : Set Ω) := by
        filter_upwards [ae_dist_torusQuot_ne hd hε h_indep h_law] with ω hω ⟨i, t, hδ_le⟩
        exact not_lt.mpr hδ_le
          ((abs_rggDiscretizationErr_le hK hM hMK hL hε (hu_pp t.1 t.2) (hu_lip t.1 t.2) i
            (hω i)).trans_lt hδ_big)
      have hm0 : P {ω : Ω | ∃ (i : Fin n) (t : Set.Icc 0 T),
          δ ≤ |rggDiscretizationErr d K ε (fun j ↦ X j ω) (u t.1) i|} = 0 :=
        nonpos_iff_eq_zero.mp ((measure_mono_ae hae).trans_eq measure_empty)
      rw [measureReal_def, hm0, ENNReal.toReal_zero]; positivity
    · push Not at hδ_big
      by_cases hsmall : C' * ε ^ (d + 2) * (n : ℝ) * δ ^ 2 ≤ 1
      · have hC_ge : Real.exp 1 ≤ C * (n : ℝ) ^ 3 :=
          ((le_max_left _ _).trans (le_max_left _ _)).trans
            (le_mul_of_one_le_right hC_pos.le (one_le_pow₀ hn1))
        have hexp : Real.exp (-1) ≤ Real.exp (-C' * ε ^ (d + 2) * (n : ℝ) * δ ^ 2) +
            Real.exp (-C' * ε ^ d * (n : ℝ)) :=
          (Real.exp_le_exp.mpr (by linarith)).trans (le_add_of_nonneg_right (Real.exp_pos _).le)
        calc P.real _ ≤ 1 := (measureReal_mono (Set.subset_univ _)).trans_eq
              (by rw [measureReal_def, measure_univ, ENNReal.toReal_one])
          _ = Real.exp 1 * Real.exp (-1) := by rw [← Real.exp_add]; simp
          _ ≤ _ := mul_le_mul hC_ge hexp (Real.exp_pos _).le (by positivity)
      · push Not at hsmall
        have hεd_le : ε ^ d ≤ ε := by
          rw [show d = (d - 1) + 1 by omega, pow_add, pow_one]
          exact mul_le_of_le_one_left hε.le (pow_le_one₀ hε.le hε1.le)
        have hinv_lt : ε⁻¹ < C' * C_B ^ 2 * (n : ℝ) := by
          have h1 : 1 < C' * C_B ^ 2 * (n : ℝ) * ε := calc
            1 < C' * ε ^ (d + 2) * (n : ℝ) * δ ^ 2 := hsmall
            _ = C' * (ε ^ d * ε ^ 2) * (n : ℝ) * δ ^ 2 := by ring
            _ ≤ C' * (ε * ε ^ 2) * (n : ℝ) * (C_B * ε⁻¹) ^ 2 := by gcongr
            _ = C' * C_B ^ 2 * (n : ℝ) * ε := by field_simp [hε.ne']
          exact (inv_lt_iff_one_lt_mul₀' hε).mpr (by linarith)
        have hεd2_le : ε ^ (d + 2) ≤ ε ^ 3 := by
          rw [show d + 2 = (d - 1) + 3 by omega, pow_add]
          exact mul_le_of_le_one_left (by positivity) (pow_le_one₀ hε.le hε1.le)
        have h1_lt3 : 1 < C' * ε ^ 3 * (n : ℝ) * δ ^ 2 := hsmall.trans_le (by gcongr)
        have hfrac_le : 1 / (δ * ε ^ 3) ≤ C' ^ 2 * C_B ^ 3 * (n : ℝ) ^ 2 := by
          have h1 : 1 / (δ ^ 2 * ε ^ 3) ≤ C' * (n : ℝ) :=
            (div_le_iff₀ (by positivity)).mpr (by linarith)
          have hsq : (1 / (δ * ε ^ 3)) ^ 2 ≤ (C' ^ 2 * C_B ^ 3 * (n : ℝ) ^ 2) ^ 2 := calc
            (1 / (δ * ε ^ 3)) ^ 2 = (1 / (δ ^ 2 * ε ^ 3)) * (ε⁻¹) ^ 3 := by
              field_simp [hδ.ne', hε.ne']
            _ ≤ (C' * (n : ℝ)) * (C' * C_B ^ 2 * (n : ℝ)) ^ 3 := by gcongr
            _ = (C' ^ 2 * C_B ^ 3 * (n : ℝ) ^ 2) ^ 2 := by ring
          exact le_of_sq_le_sq hsq (by positivity)
        let Δt : ℝ := min (T + 1) (δ * ε ^ 3 / A)
        have hΔt_pos : 0 < Δt := lt_min (by linarith) (by positivity)
        have hstep_err : 2 * L * (unitBallVolume d)⁻¹ * (M + (unitBallVolume d)⁻¹) * ε⁻¹ *
            (Δt / ε ^ 2) ≤ δ / 2 := calc
          _ ≤ 2 * L * (unitBallVolume d)⁻¹ * (M + (unitBallVolume d)⁻¹) * ε⁻¹ *
              ((δ * ε ^ 3 / A) / ε ^ 2) := by gcongr; exact min_le_right _ _
          _ = δ / 2 := by
              dsimp only [A]
              have hMA : M + (unitBallVolume d)⁻¹ ≠ 0 :=
                (by positivity : 0 < M + (unitBallVolume d)⁻¹).ne'
              field_simp [hε.ne', hL_pos.ne', unitBallVolume_ne_zero d, hMA]; ring
        have hgrid := uniform_grid_union_bound hd hn hT hK hM hMK hL hε hε1 hδ hΔt_pos
          hstep_err hu_pp hu_lip hu_time h_indep h_law
        have hceil : (Nat.ceil (T / Δt) : ℝ) + 1 ≤
            (A * T * C' ^ 2 * C_B ^ 3 + 2) * (n : ℝ) ^ 2 := by
          have hcl : (Nat.ceil (T / Δt) : ℝ) ≤ T / Δt + 1 :=
            (Nat.ceil_lt_add_one (div_nonneg hT.le hΔt_pos.le)).le
          have hn2_ge : (4 : ℝ) ≤ (n : ℝ) ^ 2 := by
            nlinarith [show (2 : ℝ) ≤ n by exact_mod_cast hn]
          have hAT_nonneg : (0 : ℝ) ≤ A * T * C' ^ 2 * C_B ^ 3 * (n : ℝ) ^ 2 := by positivity
          rcases le_total (T + 1) (δ * ε ^ 3 / A) with hle | hge
          · have h1 : T / Δt ≤ 1 := by
              dsimp only [Δt]; rw [min_eq_left hle]
              exact div_le_one_of_le₀ (by linarith) (by linarith)
            linarith
          · have h1 : T / Δt = A * T * (1 / (δ * ε ^ 3)) := by
              dsimp only [Δt]; rw [min_eq_right hge]; field_simp [hδ.ne', hε.ne', hA_pos.ne']
            have h2 : T / Δt ≤ A * T * (C' ^ 2 * C_B ^ 3 * (n : ℝ) ^ 2) := by
              rw [h1]; exact mul_le_mul_of_nonneg_left hfrac_le (by positivity)
            linarith
        have hexp2 : Real.exp (-c₀ * ε ^ d * (n : ℝ)) ≤ Real.exp (-C' * ε ^ d * (n : ℝ)) := by
          refine Real.exp_le_exp.mpr ?_
          have : C' * ε ^ d * (n : ℝ) ≤ c₀ * ε ^ d * (n : ℝ) := by dsimp only [C']; gcongr; linarith
          linarith
        have hC_ge : 2 * (A * T * C' ^ 2 * C_B ^ 3 + 2) ≤ C := le_max_right _ _
        calc P.real _ ≤ 2 * ((Nat.ceil (T / Δt) : ℝ) + 1) * (n : ℝ) *
                (Real.exp (-(c₀ / 4) * ε ^ (d + 2) * (n : ℝ) * δ ^ 2) +
                  Real.exp (-c₀ * ε ^ d * (n : ℝ))) := hgrid
          _ ≤ 2 * ((A * T * C' ^ 2 * C_B ^ 3 + 2) * (n : ℝ) ^ 2) * (n : ℝ) *
                (Real.exp (-C' * ε ^ (d + 2) * (n : ℝ) * δ ^ 2) +
                  Real.exp (-C' * ε ^ d * (n : ℝ))) := by dsimp only [C']; gcongr
          _ = (2 * (A * T * C' ^ 2 * C_B ^ 3 + 2)) * (n : ℝ) ^ 3 *
                (Real.exp (-C' * ε ^ (d + 2) * (n : ℝ) * δ ^ 2) +
                  Real.exp (-C' * ε ^ d * (n : ℝ))) := by ring
          _ ≤ _ := by gcongr

end DiscretizationTail

end Papers.arxiv_2402_15311
