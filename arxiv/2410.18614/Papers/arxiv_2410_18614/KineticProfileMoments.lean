module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Haojie Hou, Xicheng Zhang, "Heat kernel
   estimates for nonlocal kinetic operators", arXiv:2410.18614,
   https://arxiv.org/abs/2410.18614. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2410_18614/README.md.
-/

public import Papers.arxiv_2410_18614.Defs

import Papers.arxiv_2410_18614.RadialAxialMoments
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.MeasureTheory.Group.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Weighted Moment Estimates for the Asymptotic Kinetic Profile $\mathcal{N}_\beta$

Formalization of the weighted spatial integrability dichotomy and moment equivalence for the
asymptotic kinetic profile $\mathcal{N}_\beta$ (Lemma 1.5, proved in Section 3) and the joint
phase-space moment integrability of
Remark 1.6 for Haojie Hou and Xicheng Zhang, *"Heat kernel estimates for nonlocal kinetic
operators"* (`arXiv:2410.18614`), proved in Lean with standard Lean axioms.

## Main declarations

* **Weighted spatial moment divergence (`q ≥ 2β - d`)**:
  `lintegral_norm_rpow_mul_kineticKernelN_eq_top` and
  `not_integrable_norm_rpow_mul_kineticKernelN` (`\label{AG6}`, re-exported from
  `Papers.arxiv_2410_18614.RadialAxialMoments`).
* **Weighted spatial moment integrability and asymptotic equivalence (`q < 2β - d`)**:
  `integrable_norm_rpow_mul_kineticKernelN` and
  `integral_norm_rpow_mul_kineticKernelN_asymp` (Lemma 1.5 / `\label{Le11}` /
  `\label{Ineq-in-remark2}`).
* **Joint phase-space moment integrability**: `integrable_weighted_kineticKernelN`
  (Remark 1.6).

## Source correspondence

* `Heat-Kernel-Estimate-11.18.tex`:
  * Section 1.2: Lemma 1.5 and
    Remark 1.6.
  * Section 3: Proof of Lemma 1.5 via orthogonal alignment and radial-axial decomposition.
-/

public section
noncomputable section

open Filter Function MeasureTheory Metric ProbabilityTheory Set
open scoped ENNReal NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2410_18614

open scoped Papers.arxiv_2410_18614

/-! ### Upper bound and full asymptotic equivalence (`q < 2 * β - d`) -/

private lemma integrable_region_H_bound {d : ℕ} (hd : 1 ≤ d) {β q : ℝ} (hβ : (d : ℝ) < β)
    (hq0 : 0 ≤ q) (hq : q < 2 * β - d) :
    ∃ C : ℝ, 0 < C ∧ ∀ v : EuclideanSpace ℝ (Fin d),
      Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦
        ‖x‖ ^ q * (1 + ‖phaseVec x v‖) ^ (-(1 + β)) * (1 + ‖x‖) ^ (1 - β)) volume ∧
      (∫ x : EuclideanSpace ℝ (Fin d),
        ‖x‖ ^ q * (1 + ‖phaseVec x v‖) ^ (-(1 + β)) * (1 + ‖x‖) ^ (1 - β)) ≤
          C * (1 + ‖v‖) ^ (q - β) := by
  have hdR : (1 : ℝ) ≤ d := Nat.one_le_cast.2 hd
  have hβ1 : 1 < β := lt_of_le_of_lt hdR hβ
  have hd1 : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by rw [Nat.cast_sub hd, Nat.cast_one]
  let β' : ℝ := min β ((d : ℝ) + q + 1 / 2)
  have hdβ' : (d : ℝ) < β' := lt_min hβ (by linarith)
  have hβ'le : β' ≤ β := min_le_left _ _
  have hβ'1 : 1 < β' := lt_of_le_of_lt hdR hdβ'
  let p_loc : ℝ := (d : ℝ) + q - β'
  have hp_loc : -1 < p_loc := by
    have : β' ≤ (d : ℝ) + q + 1 / 2 := min_le_right _ _
    dsimp [p_loc]; linarith
  have hp_loc1 : 0 < p_loc + 1 := by linarith
  let K : ℝ := (sphereSurfaceMeasure d).real univ
  have hK_pos : 0 < K := toSphere_real_univ_pos hd
  let C₀ : ℝ := (2 : ℝ) ^ (1 + β) * K *
    ((2 : ℝ) ^ |-(1 + β)| * (1 / (p_loc + 1) + 1 / (2 * β - d - q)))
  have hC₀_pos : 0 < C₀ := by
    have : 0 < 2 * β - d - q := by linarith
    dsimp [C₀]; positivity
  refine ⟨C₀, hC₀_pos, fun v ↦ ?_⟩
  let a : ℝ := 1 + ‖v‖
  have ha1 : 1 ≤ a := by dsimp [a]; linarith [norm_nonneg v]
  have ha0 : 0 < a := by linarith
  obtain ⟨hint_b, hint_rad_all, hrad_val⟩ := integrableOn_rpow_mul_add_mul_add_Ioi
    (α := ((d - 1 : ℕ) : ℝ) + q) (γ := -(1 + β)) (δ := 1 - β) (a := a) (b := 1)
    (by positivity) ha0 zero_lt_one (by linarith) (by linarith)
  have hIoc_le : ∫ r in Ioc (0 : ℝ) a, r ^ (((d - 1 : ℕ) : ℝ) + q) * (1 + r) ^ (1 - β) ≤
      a ^ (p_loc + 1) / (p_loc + 1) := by
    have h1 := integral_Ioc_rpow_mul_one_add_le (α := ((d - 1 : ℕ) : ℝ) + q) (δ := 1 - β)
      (δ' := 1 - β') ha0 (by linarith) (by linarith)
      (by dsimp [p_loc] at hp_loc; linarith) hint_b
    rwa [show ((d - 1 : ℕ) : ℝ) + q + (1 - β') = p_loc by dsimp [p_loc]; linarith] at h1
  have hint_rad' : IntegrableOn (fun r : ℝ ↦
      r ^ ((d - 1 : ℕ) : ℝ) * (r ^ q * (a + r) ^ (-(1 + β)) * (1 + r) ^ (1 - β)))
      (Ioi (0 : ℝ)) volume := by
    refine hint_rad_all.congr_fun (fun r hr ↦ ?_) measurableSet_Ioi
    dsimp only
    rw [Real.rpow_add (mem_Ioi.1 hr)]; ring
  obtain ⟨hint_base, hbase_eq⟩ := integral_radial_euclidean hd hint_rad'
  have hint_dom : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦
      (2 : ℝ) ^ (1 + β) * (‖x‖ ^ q * (a + ‖x‖) ^ (-(1 + β)) * (1 + ‖x‖) ^ (1 - β))) volume :=
    hint_base.const_mul _
  have hdom_pt : ∀ x : EuclideanSpace ℝ (Fin d),
      ‖x‖ ^ q * (1 + ‖phaseVec x v‖) ^ (-(1 + β)) * (1 + ‖x‖) ^ (1 - β) ≤
        (2 : ℝ) ^ (1 + β) * (‖x‖ ^ q * (a + ‖x‖) ^ (-(1 + β)) * (1 + ‖x‖) ^ (1 - β)) := by
    intro x
    have ha_le : a + ‖x‖ ≤ 2 * (1 + ‖phaseVec x v‖) := by
      have h1 : ‖x‖ ≤ ‖phaseVec x v‖ := by simpa using norm_phasePos_le (phaseVec x v)
      have h2 : ‖v‖ ≤ ‖phaseVec x v‖ := by simpa using norm_phaseVel_le (phaseVec x v)
      dsimp [a]; linarith
    have hpow : (1 + ‖phaseVec x v‖) ^ (-(1 + β)) ≤ (2 : ℝ) ^ (1 + β) * (a + ‖x‖) ^ (-(1 + β)) :=
      rpow_neg_le_const_mul (p := 1 + β) (hy := by dsimp [a]; positivity) zero_lt_two
        (by linarith) ha_le
    calc ‖x‖ ^ q * (1 + ‖phaseVec x v‖) ^ (-(1 + β)) * (1 + ‖x‖) ^ (1 - β)
        ≤ ‖x‖ ^ q * ((2 : ℝ) ^ (1 + β) * (a + ‖x‖) ^ (-(1 + β))) * (1 + ‖x‖) ^ (1 - β) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hpow (by positivity)) (by positivity)
      _ = (2 : ℝ) ^ (1 + β) * (‖x‖ ^ q * (a + ‖x‖) ^ (-(1 + β)) * (1 + ‖x‖) ^ (1 - β)) := by ring
  have hcont_f : Continuous (fun x : EuclideanSpace ℝ (Fin d) ↦
      ‖x‖ ^ q * (1 + ‖phaseVec x v‖) ^ (-(1 + β)) * (1 + ‖x‖) ^ (1 - β)) := by
    refine ((continuous_norm.rpow_const fun _ ↦ Or.inr hq0).mul ?_).mul
      (Continuous.rpow_const (continuous_const.add continuous_norm) fun x ↦
        Or.inl (add_pos_of_pos_of_nonneg zero_lt_one (norm_nonneg x)).ne')
    exact Continuous.rpow_const
      (continuous_const.add (Continuous.phaseVec continuous_id continuous_const).norm) fun x ↦
        Or.inl (add_pos_of_pos_of_nonneg zero_lt_one (norm_nonneg (phaseVec x v))).ne'
  have hint_f : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦
      ‖x‖ ^ q * (1 + ‖phaseVec x v‖) ^ (-(1 + β)) * (1 + ‖x‖) ^ (1 - β)) volume :=
    hint_dom.mono' hcont_f.aestronglyMeasurable (ae_of_all _ fun x ↦ by
      rw [Real.norm_of_nonneg (by positivity)]; exact hdom_pt x)
  have h1_le : (2 : ℝ) ^ |-(1 + β)| * a ^ (-(1 + β)) * (a ^ (p_loc + 1) / (p_loc + 1)) ≤
      (2 : ℝ) ^ |-(1 + β)| * (1 / (p_loc + 1)) * a ^ (q - β) := by
    have hpow : a ^ (-(1 + β)) * (a ^ (p_loc + 1) / (p_loc + 1)) ≤
        (1 / (p_loc + 1)) * a ^ (q - β) := by
      calc a ^ (-(1 + β)) * (a ^ (p_loc + 1) / (p_loc + 1))
          = (1 / (p_loc + 1)) * (a ^ (p_loc + 1) * a ^ (-(1 + β))) := by ring
        _ = (1 / (p_loc + 1)) * a ^ ((d : ℝ) + q - β - β') := by
            rw [← Real.rpow_add ha0]; congr 2; dsimp [p_loc]; ring
        _ ≤ (1 / (p_loc + 1)) * a ^ (q - β) :=
            mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow_of_exponent_le ha1 (by linarith))
              (one_div_nonneg.2 hp_loc1.le)
    calc (2 : ℝ) ^ |-(1 + β)| * a ^ (-(1 + β)) * (a ^ (p_loc + 1) / (p_loc + 1))
        = (2 : ℝ) ^ |-(1 + β)| * (a ^ (-(1 + β)) * (a ^ (p_loc + 1) / (p_loc + 1))) := by ring
      _ ≤ (2 : ℝ) ^ |-(1 + β)| * ((1 / (p_loc + 1)) * a ^ (q - β)) :=
          mul_le_mul_of_nonneg_left hpow (by positivity)
      _ = (2 : ℝ) ^ |-(1 + β)| * (1 / (p_loc + 1)) * a ^ (q - β) := by ring
  have h2_le : (2 : ℝ) ^ |-(1 + β)| *
      (1 / (-(((d - 1 : ℕ) : ℝ) + q + -(1 + β) + (1 - β) + 1))) *
      a ^ (((d - 1 : ℕ) : ℝ) + q + -(1 + β) + (1 - β) + 1) ≤
      (2 : ℝ) ^ |-(1 + β)| * (1 / (2 * β - d - q)) * a ^ (q - β) := by
    rw [show -(((d - 1 : ℕ) : ℝ) + q + -(1 + β) + (1 - β) + 1) = 2 * β - d - q by linarith,
      show ((d - 1 : ℕ) : ℝ) + q + -(1 + β) + (1 - β) + 1 = (d : ℝ) + q - 2 * β by linarith]
    have : 0 < 2 * β - d - q := by linarith
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le ha1 (by linarith)) (by positivity)
  have hrad_tot : ∫ r in Ioi (0 : ℝ),
      r ^ ((d - 1 : ℕ) : ℝ) * (r ^ q * (a + r) ^ (-(1 + β)) * (1 + r) ^ (1 - β)) ≤
      (2 : ℝ) ^ |-(1 + β)| * (1 / (p_loc + 1) + 1 / (2 * β - d - q)) * a ^ (q - β) := by
    have hcongr : ∫ r in Ioi (0 : ℝ),
        r ^ ((d - 1 : ℕ) : ℝ) * (r ^ q * (a + r) ^ (-(1 + β)) * (1 + r) ^ (1 - β)) =
        ∫ r in Ioi (0 : ℝ),
          r ^ (((d - 1 : ℕ) : ℝ) + q) * ((a + r) ^ (-(1 + β)) * (1 + r) ^ (1 - β)) :=
      setIntegral_congr_fun measurableSet_Ioi fun r hr ↦ by
        rw [Real.rpow_add (mem_Ioi.1 hr)]; ring
    rw [hcongr]
    calc ∫ r in Ioi (0 : ℝ), _ ≤ _ + _ := hrad_val
      _ ≤ (2 : ℝ) ^ |-(1 + β)| * a ^ (-(1 + β)) * (a ^ (p_loc + 1) / (p_loc + 1)) +
            (2 : ℝ) ^ |-(1 + β)| *
              (1 / (-(((d - 1 : ℕ) : ℝ) + q + -(1 + β) + (1 - β) + 1))) *
              a ^ (((d - 1 : ℕ) : ℝ) + q + -(1 + β) + (1 - β) + 1) :=
          add_le_add (mul_le_mul_of_nonneg_left hIoc_le (by positivity)) le_rfl
      _ ≤ (2 : ℝ) ^ |-(1 + β)| * (1 / (p_loc + 1)) * a ^ (q - β) +
            (2 : ℝ) ^ |-(1 + β)| * (1 / (2 * β - d - q)) * a ^ (q - β) := add_le_add h1_le h2_le
      _ = (2 : ℝ) ^ |-(1 + β)| * (1 / (p_loc + 1) + 1 / (2 * β - d - q)) * a ^ (q - β) := by ring
  refine ⟨hint_f, ?_⟩
  calc ∫ x : EuclideanSpace ℝ (Fin d),
        ‖x‖ ^ q * (1 + ‖phaseVec x v‖) ^ (-(1 + β)) * (1 + ‖x‖) ^ (1 - β)
      ≤ ∫ x : EuclideanSpace ℝ (Fin d),
          (2 : ℝ) ^ (1 + β) * (‖x‖ ^ q * (a + ‖x‖) ^ (-(1 + β)) * (1 + ‖x‖) ^ (1 - β)) :=
        integral_mono hint_f hint_dom hdom_pt
    _ = (2 : ℝ) ^ (1 + β) * (K * ∫ r in Ioi (0 : ℝ),
          r ^ ((d - 1 : ℕ) : ℝ) * (r ^ q * (a + r) ^ (-(1 + β)) * (1 + r) ^ (1 - β))) := by
        rw [integral_const_mul, hbase_eq]
    _ ≤ (2 : ℝ) ^ (1 + β) * (K * ((2 : ℝ) ^ |-(1 + β)| *
          (1 / (p_loc + 1) + 1 / (2 * β - d - q)) * a ^ (q - β))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hrad_tot hK_pos.le) (by positivity)
    _ = C₀ * a ^ (q - β) := by dsimp [C₀]; ring

private lemma integrable_region_K_bound {m : ℕ} {β q : ℝ} (hβ : ((m + 1 : ℕ) : ℝ) < β)
    (hq : q < 2 * β - ((m + 1 : ℕ) : ℝ)) :
    ∃ C : ℝ, 0 < C ∧ ∀ a : ℝ, 1 ≤ a →
      Integrable (fun y : EuclideanSpace ℝ (Fin m) ↦
        (a + ‖y‖) ^ (q - 1 - β) * (1 + ‖y‖) ^ (1 - β)) volume ∧
      a * (∫ y : EuclideanSpace ℝ (Fin m), (a + ‖y‖) ^ (q - 1 - β) * (1 + ‖y‖) ^ (1 - β)) ≤
        C * a ^ (q - β) := by
  have hβ1 : 1 < β := by push_cast at hβ; linarith
  cases m with
  | zero =>
    refine ⟨1, zero_lt_one, fun a ha1 ↦ ?_⟩
    have ha0 : 0 < a := by linarith
    have heq : (fun y : EuclideanSpace ℝ (Fin 0) ↦ (a + ‖y‖) ^ (q - 1 - β) * (1 + ‖y‖) ^ (1 - β)) =
        fun _ ↦ a ^ (q - 1 - β) := by ext y; rw [Subsingleton.eq_zero y]; simp
    rw [heq]
    refine ⟨integrableOn_univ.1 (integrableOn_const (by simp)), ?_⟩
    rw [integral_const, Measure.real, volume_euclidean_fin_zero_univ]
    simp only [ENNReal.toReal_one, one_smul, one_mul]
    exact (by rw [mul_rpow_self ha0]; ring_nf : a * a ^ (q - 1 - β) = a ^ (q - β)).le
  | succ k =>
    have hm : 1 ≤ k + 1 := Nat.succ_pos k
    have hk : ((k + 1 : ℕ) : ℝ) + 1 < β := by exact_mod_cast hβ
    have hq' : q < 2 * β - (((k + 1 : ℕ) : ℝ) + 1) := by exact_mod_cast hq
    let K : ℝ := (sphereSurfaceMeasure (k + 1)).real univ
    have hK_pos : 0 < K := toSphere_real_univ_pos hm
    let I_base : ℝ := 1 / ((k + 1 : ℕ) : ℝ) + 1 / (β - (((k + 1 : ℕ) : ℝ) + 1))
    have hI_pos : 0 < I_base := by
      have : 0 < β - (((k + 1 : ℕ) : ℝ) + 1) := by linarith
      dsimp [I_base]; positivity
    obtain ⟨hb_int, hb_val⟩ := integrableOn_rpow_mul_one_add_rpow_Ioi k hk
    rcases le_or_gt (q - 1 - β) 0 with hγ | hγ
    · refine ⟨K * I_base, mul_pos hK_pos hI_pos, fun a ha1 ↦ ?_⟩
      have ha0 : 0 < a := by linarith
      have hcont : ContinuousOn (fun r : ℝ ↦
          r ^ (k : ℝ) * ((a + r) ^ (q - 1 - β) * (1 + r) ^ (1 - β))) (Ioi (0 : ℝ)) :=
        (continuousOn_rpow_id_Ioi k).mul
          ((continuousOn_rpow_const_add_Ioi ha0.le (q - 1 - β)).mul
            (continuousOn_rpow_const_add_Ioi zero_le_one (1 - β)))
      have hpt_le : ∀ r ∈ Ioi (0 : ℝ),
          r ^ (k : ℝ) * ((a + r) ^ (q - 1 - β) * (1 + r) ^ (1 - β)) ≤
          a ^ (q - 1 - β) * (r ^ (k : ℝ) * (1 + r) ^ (1 - β)) := by
        intro r hr; have hr0 : 0 < r := mem_Ioi.1 hr
        calc r ^ (k : ℝ) * ((a + r) ^ (q - 1 - β) * (1 + r) ^ (1 - β))
            ≤ r ^ (k : ℝ) * (a ^ (q - 1 - β) * (1 + r) ^ (1 - β)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
                (Real.rpow_le_rpow_of_nonpos ha0 (by linarith) hγ) (by positivity)) (by positivity)
          _ = a ^ (q - 1 - β) * (r ^ (k : ℝ) * (1 + r) ^ (1 - β)) := by ring
      have hrad_all : IntegrableOn (fun r : ℝ ↦
          r ^ (k : ℝ) * ((a + r) ^ (q - 1 - β) * (1 + r) ^ (1 - β)))
          (Ioi (0 : ℝ)) volume := by
        refine (hb_int.const_mul (a ^ (q - 1 - β))).mono'
          (hcont.aestronglyMeasurable measurableSet_Ioi) ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
        have hr0 : 0 < r := mem_Ioi.1 hr
        rw [Real.norm_of_nonneg
          (mul_nonneg (Real.rpow_nonneg hr0.le _)
            (mul_nonneg (Real.rpow_nonneg (by linarith) _) (Real.rpow_nonneg (by linarith) _)))]
        exact hpt_le r hr
      obtain ⟨hint_y, hy_eq⟩ := integral_radial_euclidean hm hrad_all
      refine ⟨hint_y, ?_⟩
      have hrad_le : ∫ r in Ioi (0 : ℝ),
          r ^ (k : ℝ) * ((a + r) ^ (q - 1 - β) * (1 + r) ^ (1 - β)) ≤
          a ^ (q - 1 - β) * I_base := by
        calc ∫ r in Ioi (0 : ℝ), _
            ≤ ∫ r in Ioi (0 : ℝ), a ^ (q - 1 - β) * (r ^ (k : ℝ) * (1 + r) ^ (1 - β)) :=
              setIntegral_mono_on hrad_all (hb_int.const_mul _) measurableSet_Ioi hpt_le
          _ = a ^ (q - 1 - β) * ∫ r in Ioi (0 : ℝ), r ^ (k : ℝ) * (1 + r) ^ (1 - β) :=
              integral_const_mul _ _
          _ ≤ a ^ (q - 1 - β) * I_base := mul_le_mul_of_nonneg_left hb_val (by positivity)
      rw [hy_eq]
      calc a * (K * ∫ r in Ioi (0 : ℝ), _)
          ≤ a * (K * (a ^ (q - 1 - β) * I_base)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hrad_le hK_pos.le) ha0.le
        _ = (K * I_base) * (a * a ^ (q - 1 - β)) := by ring
        _ = (K * I_base) * a ^ (q - β) := by rw [mul_rpow_self ha0]; ring_nf
    · have hk2 : ((k + 1 : ℕ) : ℝ) + 2 < β := by linarith
      let C₂ : ℝ := K * (2 : ℝ) ^ |q - 1 - β| * (I_base + 1 / (2 * β - ((k + 1 : ℕ) : ℝ) - q))
      have hC₂_pos : 0 < C₂ := by
        have : 0 < 2 * β - ((k + 1 : ℕ) : ℝ) - q := by linarith
        dsimp [C₂]; positivity
      refine ⟨C₂, hC₂_pos, fun a ha1 ↦ ?_⟩
      have ha0 : 0 < a := by linarith
      have ha_pow_nn : 0 ≤ (2 : ℝ) ^ |q - 1 - β| * a ^ (q - 1 - β) :=
        mul_nonneg (by positivity) (Real.rpow_pos_of_pos ha0 _).le
      obtain ⟨_, hrad_all, hrad_val⟩ := integrableOn_rpow_mul_add_mul_add_Ioi
        (α := (k : ℝ)) (γ := q - 1 - β) (δ := 1 - β) (a := a) (b := 1)
        (by positivity) ha0 zero_lt_one (by linarith) (by push_cast at hq'; linarith)
      obtain ⟨hint_y, hy_eq⟩ := integral_radial_euclidean hm hrad_all
      refine ⟨hint_y, ?_⟩
      have hsub_base : ∫ r in Ioc (0 : ℝ) a, r ^ (k : ℝ) * (1 + r) ^ (1 - β) ≤ I_base :=
        (setIntegral_mono_set hb_int
          (ae_restrict_of_forall_mem measurableSet_Ioi fun r hr ↦ by
            have hr0 : 0 < r := mem_Ioi.1 hr; positivity)
          Ioc_subset_Ioi_self.eventuallySubset).trans hb_val
      have h2_le : (2 : ℝ) ^ |q - 1 - β| * (1 / (-((k : ℝ) + (q - 1 - β) + (1 - β) + 1))) *
          a ^ ((k : ℝ) + (q - 1 - β) + (1 - β) + 1) ≤
          (2 : ℝ) ^ |q - 1 - β| * (1 / (2 * β - ((k + 1 : ℕ) : ℝ) - q)) * a ^ (q - 1 - β) := by
        rw [show -((k : ℝ) + (q - 1 - β) + (1 - β) + 1) =
              2 * β - ((k + 1 : ℕ) : ℝ) - q by push_cast; ring,
          show (k : ℝ) + (q - 1 - β) + (1 - β) + 1 =
              ((k + 1 : ℕ) : ℝ) + q - 2 * β by push_cast; ring]
        have : 0 < 2 * β - ((k + 1 : ℕ) : ℝ) - q := by linarith
        exact mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_le ha1 (by linarith)) (by positivity)
      have hrad_tot : ∫ r in Ioi (0 : ℝ),
          r ^ (k : ℝ) * ((a + r) ^ (q - 1 - β) * (1 + r) ^ (1 - β)) ≤
          (2 : ℝ) ^ |q - 1 - β| * (I_base + 1 / (2 * β - ((k + 1 : ℕ) : ℝ) - q)) *
            a ^ (q - 1 - β) := by
        calc ∫ r in Ioi (0 : ℝ), _ ≤ _ + _ := hrad_val
          _ ≤ (2 : ℝ) ^ |q - 1 - β| * a ^ (q - 1 - β) * I_base +
                (2 : ℝ) ^ |q - 1 - β| * (1 / (-((k : ℝ) + (q - 1 - β) + (1 - β) + 1))) *
                  a ^ ((k : ℝ) + (q - 1 - β) + (1 - β) + 1) :=
              add_le_add (mul_le_mul_of_nonneg_left hsub_base ha_pow_nn) le_rfl
          _ ≤ (2 : ℝ) ^ |q - 1 - β| * a ^ (q - 1 - β) * I_base +
                (2 : ℝ) ^ |q - 1 - β| * (1 / (2 * β - ((k + 1 : ℕ) : ℝ) - q)) *
                  a ^ (q - 1 - β) := add_le_add_right h2_le _
          _ = (2 : ℝ) ^ |q - 1 - β| * (I_base + 1 / (2 * β - ((k + 1 : ℕ) : ℝ) - q)) *
                a ^ (q - 1 - β) := by ring
      rw [hy_eq]
      calc a * (K * ∫ r in Ioi (0 : ℝ), _)
          ≤ a * (K * ((2 : ℝ) ^ |q - 1 - β| *
              (I_base + 1 / (2 * β - ((k + 1 : ℕ) : ℝ) - q)) * a ^ (q - 1 - β))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hrad_tot hK_pos.le) ha0.le
        _ = C₂ * (a * a ^ (q - 1 - β)) := by dsimp [C₂]; ring
        _ = C₂ * a ^ (q - β) := by rw [mul_rpow_self ha0]; ring_nf

private lemma integrable_region_L_oneD {β q : ℝ} (hβ : 1 < β) (hq : q < 2 * β - 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ a : ℝ, 1 ≤ a →
      IntegrableOn (fun s : ℝ ↦ (a + s) ^ (q - 1 - β) * (1 + s) ^ (1 - β))
        (Ioi (0 : ℝ)) volume ∧
      (∫ s in Ioi (0 : ℝ), (a + s) ^ (q - 1 - β) * (1 + s) ^ (1 - β)) ≤
        C * a ^ (q - β) := by
  let C₀ : ℝ := (2 : ℝ) ^ |q - 1 - β| * (1 + 1 / (2 * β - 1 - q))
  have hC₀_pos : 0 < C₀ := by
    have : 0 < 2 * β - 1 - q := by linarith
    dsimp [C₀]; positivity
  refine ⟨C₀, hC₀_pos, fun a ha1 ↦ ?_⟩
  have ha0 : 0 < a := by linarith
  obtain ⟨hint_b, hint_all, hval⟩ := integrableOn_rpow_mul_add_mul_add_Ioi
    (α := 0) (γ := q - 1 - β) (δ := 1 - β) (a := a) (b := 1)
    le_rfl ha0 zero_lt_one (by linarith) (by linarith)
  simp only [Real.rpow_zero, one_mul, zero_add] at hint_b hint_all hval
  refine ⟨hint_all, ?_⟩
  have hIoc_le : ∫ s in Ioc (0 : ℝ) a, (1 + s) ^ (1 - β) ≤ a := by
    calc ∫ s in Ioc (0 : ℝ) a, (1 + s) ^ (1 - β)
        ≤ ∫ _ in Ioc (0 : ℝ) a, (1 : ℝ) :=
          setIntegral_mono_on hint_b (integrableOn_const (C := (1 : ℝ)) (by simp))
            measurableSet_Ioc fun s hs ↦
              Real.rpow_le_one_of_one_le_of_nonpos (by linarith [(mem_Ioc.1 hs).1]) (by linarith)
      _ = a := by
          rw [setIntegral_const, Real.volume_real_Ioc_of_le ha0.le, sub_zero, smul_eq_mul, mul_one]
  have h1_le : (2 : ℝ) ^ |q - 1 - β| * a ^ (q - 1 - β) *
      (∫ s in Ioc (0 : ℝ) a, (1 + s) ^ (1 - β)) ≤ (2 : ℝ) ^ |q - 1 - β| * a ^ (q - β) := by
    calc (2 : ℝ) ^ |q - 1 - β| * a ^ (q - 1 - β) * (∫ s in Ioc (0 : ℝ) a, (1 + s) ^ (1 - β))
        ≤ (2 : ℝ) ^ |q - 1 - β| * a ^ (q - 1 - β) * a :=
          mul_le_mul_of_nonneg_left hIoc_le (by positivity)
      _ = (2 : ℝ) ^ |q - 1 - β| * (a * a ^ (q - 1 - β)) := by ring
      _ = (2 : ℝ) ^ |q - 1 - β| * a ^ (q - β) := by rw [mul_rpow_self ha0]; ring_nf
  have h2_le : (2 : ℝ) ^ |q - 1 - β| * (1 / (-(q - 1 - β + (1 - β) + 1))) *
      a ^ (q - 1 - β + (1 - β) + 1) ≤
      (2 : ℝ) ^ |q - 1 - β| * (1 / (2 * β - 1 - q)) * a ^ (q - β) := by
    rw [show -(q - 1 - β + (1 - β) + 1) = 2 * β - 1 - q by ring,
      show q - 1 - β + (1 - β) + 1 = q + 1 - 2 * β by ring]
    have : 0 < 2 * β - 1 - q := by linarith
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le ha1 (by linarith)) (by positivity)
  calc ∫ s in Ioi (0 : ℝ), _ ≤ _ + _ := hval
    _ ≤ (2 : ℝ) ^ |q - 1 - β| * a ^ (q - β) +
          (2 : ℝ) ^ |q - 1 - β| * (1 / (2 * β - 1 - q)) * a ^ (q - β) := add_le_add h1_le h2_le
    _ = C₀ * a ^ (q - β) := by dsimp [C₀]; ring

private lemma integrable_y_region_L_first {k : ℕ} {β q : ℝ}
    (hk : ((k + 1 : ℕ) : ℝ) + 1 < β) (hq' : q < 2 * β - (((k + 1 : ℕ) : ℝ) + 1)) :
    ∃ C : ℝ, 0 < C ∧ ∀ a : ℝ, 1 ≤ a →
      Integrable (fun y : EuclideanSpace ℝ (Fin (k + 1)) ↦
        (a + ‖y‖) ^ (q - 1 - β) * (1 + ‖y‖) ^ (2 - β)) volume ∧
      (∫ y : EuclideanSpace ℝ (Fin (k + 1)),
        (a + ‖y‖) ^ (q - 1 - β) * (1 + ‖y‖) ^ (2 - β)) ≤ C * a ^ (q - β) := by
  have hm : 1 ≤ k + 1 := Nat.succ_pos k
  let K : ℝ := (sphereSurfaceMeasure (k + 1)).real univ
  have hK_pos : 0 < K := toSphere_real_univ_pos hm
  have hβ2 : 2 < β := by
    have : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := Nat.one_le_cast.2 hm; linarith
  let β' : ℝ := if β = ((k + 1 : ℕ) : ℝ) + 2 then β - 1 / 2 else β
  have hk' : ((k + 1 : ℕ) : ℝ) + 1 < β' := by dsimp [β']; split_ifs with h <;> linarith
  have hβ'2 : 2 < β' := by
    have : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := Nat.one_le_cast.2 hm; linarith
  have hβ'le : β' ≤ β := by dsimp [β']; split_ifs with h <;> linarith
  have hne : β' ≠ ((k + 1 : ℕ) : ℝ) + 2 := by
    intro h2; dsimp [β'] at h2
    split_ifs at h2 with h
    · linarith
    · exact h h2
  rcases lt_or_gt_of_ne hne with hlt_case | hgt_case
  · -- β' < k + 3: bound (1 + r)^(2 - β) ≤ r^(2 - β') on (0, a]
    let p_loc : ℝ := (k : ℝ) + (2 - β')
    have hp_loc : -1 < p_loc := by
      have : β' < ((k + 1 : ℕ) : ℝ) + 2 := hlt_case
      dsimp [p_loc]; push_cast at this; linarith
    have hp_loc1 : 0 < p_loc + 1 := by linarith
    let C₁ : ℝ := K * (2 : ℝ) ^ |q - 1 - β| *
      (1 / (p_loc + 1) + 1 / (2 * β - ((k + 1 : ℕ) : ℝ) - 1 - q))
    have hC₁_pos : 0 < C₁ := by
      have : 0 < 2 * β - ((k + 1 : ℕ) : ℝ) - 1 - q := by linarith
      dsimp [C₁]; positivity
    refine ⟨C₁, hC₁_pos, fun a ha1 ↦ ?_⟩
    have ha0 : 0 < a := by linarith
    have ha_pow_nn : 0 ≤ (2 : ℝ) ^ |q - 1 - β| * a ^ (q - 1 - β) :=
      mul_nonneg (by positivity) (Real.rpow_pos_of_pos ha0 _).le
    obtain ⟨hint_b, hrad_all, hrad_val⟩ := integrableOn_rpow_mul_add_mul_add_Ioi
      (α := (k : ℝ)) (γ := q - 1 - β) (δ := 2 - β) (a := a) (b := 1)
      (by positivity) ha0 zero_lt_one (by linarith) (by push_cast at hq'; linarith)
    obtain ⟨hint_y, hy_eq⟩ := integral_radial_euclidean hm hrad_all
    refine ⟨hint_y, ?_⟩
    have hIoc_le : ∫ r in Ioc (0 : ℝ) a, r ^ (k : ℝ) * (1 + r) ^ (2 - β) ≤
        a ^ (p_loc + 1) / (p_loc + 1) :=
      integral_Ioc_rpow_mul_one_add_le ha0 (by linarith) (by linarith) hp_loc hint_b
    have h1_le : (2 : ℝ) ^ |q - 1 - β| * a ^ (q - 1 - β) * (a ^ (p_loc + 1) / (p_loc + 1)) ≤
        (2 : ℝ) ^ |q - 1 - β| * (1 / (p_loc + 1)) * a ^ (q - β) := by
      have hexp_le : q - 1 - β + (p_loc + 1) ≤ q - β := by
        dsimp [p_loc]; push_cast at hk' ⊢; linarith
      have hpow : a ^ (q - 1 - β) * (a ^ (p_loc + 1) / (p_loc + 1)) ≤
          (1 / (p_loc + 1)) * a ^ (q - β) := by
        calc a ^ (q - 1 - β) * (a ^ (p_loc + 1) / (p_loc + 1))
            = (1 / (p_loc + 1)) * (a ^ (q - 1 - β) * a ^ (p_loc + 1)) := by ring
          _ = (1 / (p_loc + 1)) * a ^ (q - 1 - β + (p_loc + 1)) := by rw [← Real.rpow_add ha0]
          _ ≤ (1 / (p_loc + 1)) * a ^ (q - β) :=
              mul_le_mul_of_nonneg_left
                (Real.rpow_le_rpow_of_exponent_le ha1 hexp_le)
                (one_div_nonneg.2 hp_loc1.le)
      calc (2 : ℝ) ^ |q - 1 - β| * a ^ (q - 1 - β) * (a ^ (p_loc + 1) / (p_loc + 1))
          = (2 : ℝ) ^ |q - 1 - β| * (a ^ (q - 1 - β) * (a ^ (p_loc + 1) / (p_loc + 1))) := by ring
        _ ≤ (2 : ℝ) ^ |q - 1 - β| * ((1 / (p_loc + 1)) * a ^ (q - β)) :=
            mul_le_mul_of_nonneg_left hpow (by positivity)
        _ = (2 : ℝ) ^ |q - 1 - β| * (1 / (p_loc + 1)) * a ^ (q - β) := by ring
    have h2_le : (2 : ℝ) ^ |q - 1 - β| * (1 / (-((k : ℝ) + (q - 1 - β) + (2 - β) + 1))) *
        a ^ ((k : ℝ) + (q - 1 - β) + (2 - β) + 1) ≤
        (2 : ℝ) ^ |q - 1 - β| * (1 / (2 * β - ((k + 1 : ℕ) : ℝ) - 1 - q)) * a ^ (q - β) := by
      rw [show -((k : ℝ) + (q - 1 - β) + (2 - β) + 1) =
            2 * β - ((k + 1 : ℕ) : ℝ) - 1 - q by push_cast; ring,
        show (k : ℝ) + (q - 1 - β) + (2 - β) + 1 =
            ((k + 1 : ℕ) : ℝ) + 1 + q - 2 * β by push_cast; ring]
      have : 0 < 2 * β - ((k + 1 : ℕ) : ℝ) - 1 - q := by linarith
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le ha1 (by linarith)) (by positivity)
    have hrad_tot : ∫ r in Ioi (0 : ℝ),
        r ^ (k : ℝ) * ((a + r) ^ (q - 1 - β) * (1 + r) ^ (2 - β)) ≤
        (2 : ℝ) ^ |q - 1 - β| * (1 / (p_loc + 1) + 1 / (2 * β - ((k + 1 : ℕ) : ℝ) - 1 - q)) *
          a ^ (q - β) := by
      calc ∫ r in Ioi (0 : ℝ), _ ≤ _ + _ := hrad_val
        _ ≤ (2 : ℝ) ^ |q - 1 - β| * a ^ (q - 1 - β) * (a ^ (p_loc + 1) / (p_loc + 1)) +
              (2 : ℝ) ^ |q - 1 - β| * (1 / (-((k : ℝ) + (q - 1 - β) + (2 - β) + 1))) *
                a ^ ((k : ℝ) + (q - 1 - β) + (2 - β) + 1) :=
            add_le_add (mul_le_mul_of_nonneg_left hIoc_le ha_pow_nn) le_rfl
        _ ≤ (2 : ℝ) ^ |q - 1 - β| * (1 / (p_loc + 1)) * a ^ (q - β) +
              (2 : ℝ) ^ |q - 1 - β| * (1 / (2 * β - ((k + 1 : ℕ) : ℝ) - 1 - q)) *
                a ^ (q - β) := add_le_add h1_le h2_le
        _ = (2 : ℝ) ^ |q - 1 - β| *
              (1 / (p_loc + 1) + 1 / (2 * β - ((k + 1 : ℕ) : ℝ) - 1 - q)) * a ^ (q - β) := by ring
    rw [hy_eq]
    calc K * ∫ r in Ioi (0 : ℝ), _ ≤ K * ((2 : ℝ) ^ |q - 1 - β| *
          (1 / (p_loc + 1) + 1 / (2 * β - ((k + 1 : ℕ) : ℝ) - 1 - q)) * a ^ (q - β)) :=
          mul_le_mul_of_nonneg_left hrad_tot hK_pos.le
      _ = C₁ * a ^ (q - β) := by dsimp [C₁]; ring
  · -- β' > k + 3: r^(k + 2 - β') integrable on (0, ∞)
    let I_b' : ℝ := 1 / ((k + 1 : ℕ) : ℝ) + 1 / ((β' - 1) - (((k + 1 : ℕ) : ℝ) + 1))
    have hI_pos : 0 < I_b' := by
      have : 0 < (β' - 1) - (((k + 1 : ℕ) : ℝ) + 1) := by linarith
      dsimp [I_b']; positivity
    let C₁ : ℝ := K * (2 : ℝ) ^ |q - 1 - β| * (I_b' + 1 / (2 * β - ((k + 1 : ℕ) : ℝ) - 1 - q))
    have hC₁_pos : 0 < C₁ := by
      have : 0 < 2 * β - ((k + 1 : ℕ) : ℝ) - 1 - q := by linarith
      dsimp [C₁]; positivity
    refine ⟨C₁, hC₁_pos, fun a ha1 ↦ ?_⟩
    have ha0 : 0 < a := by linarith
    have ha_pow_nn : 0 ≤ (2 : ℝ) ^ |q - 1 - β| * a ^ (q - 1 - β) :=
      mul_nonneg (by positivity) (Real.rpow_pos_of_pos ha0 _).le
    obtain ⟨hb_int0, hb_val0⟩ :=
      integrableOn_rpow_mul_one_add_rpow_Ioi k (γ := β' - 1) (by linarith)
    have heq_fn : (fun r : ℝ ↦ r ^ (k : ℝ) * (1 + r) ^ (2 - β')) =
        fun r : ℝ ↦ r ^ (k : ℝ) * (1 + r) ^ (1 - (β' - 1)) := by
      ext r; congr 2; ring
    have hb_int :
        IntegrableOn (fun r : ℝ ↦ r ^ (k : ℝ) * (1 + r) ^ (2 - β')) (Ioi (0 : ℝ)) volume := by
      rw [heq_fn]; exact hb_int0
    have hb_val : ∫ r in Ioi (0 : ℝ), r ^ (k : ℝ) * (1 + r) ^ (2 - β') ≤ I_b' := by
      rw [heq_fn]; exact hb_val0
    obtain ⟨hint_b, hrad_all, hrad_val⟩ := integrableOn_rpow_mul_add_mul_add_Ioi
      (α := (k : ℝ)) (γ := q - 1 - β) (δ := 2 - β) (a := a) (b := 1)
      (by positivity) ha0 zero_lt_one (by linarith) (by push_cast at hq'; linarith)
    obtain ⟨hint_y, hy_eq⟩ := integral_radial_euclidean hm hrad_all
    refine ⟨hint_y, ?_⟩
    have hsub_b : ∫ r in Ioc (0 : ℝ) a, r ^ (k : ℝ) * (1 + r) ^ (2 - β) ≤ I_b' := by
      calc ∫ r in Ioc (0 : ℝ) a, r ^ (k : ℝ) * (1 + r) ^ (2 - β)
          ≤ ∫ r in Ioc (0 : ℝ) a, r ^ (k : ℝ) * (1 + r) ^ (2 - β') :=
            setIntegral_mono_on hint_b (hb_int.mono_set Ioc_subset_Ioi_self) measurableSet_Ioc
              fun r hr ↦ mul_le_mul_of_nonneg_left
                (Real.rpow_le_rpow_of_exponent_le (by linarith [(mem_Ioc.1 hr).1]) (by linarith))
                (Real.rpow_nonneg (mem_Ioc.1 hr).1.le _)
        _ ≤ ∫ r in Ioi (0 : ℝ), r ^ (k : ℝ) * (1 + r) ^ (2 - β') :=
            setIntegral_mono_set hb_int
              (ae_restrict_of_forall_mem measurableSet_Ioi fun r hr ↦ by
                have hr0 : 0 < r := mem_Ioi.1 hr; positivity)
              Ioc_subset_Ioi_self.eventuallySubset
        _ ≤ I_b' := hb_val
    have h2_le : (2 : ℝ) ^ |q - 1 - β| * (1 / (-((k : ℝ) + (q - 1 - β) + (2 - β) + 1))) *
        a ^ ((k : ℝ) + (q - 1 - β) + (2 - β) + 1) ≤
        (2 : ℝ) ^ |q - 1 - β| * (1 / (2 * β - ((k + 1 : ℕ) : ℝ) - 1 - q)) * a ^ (q - β) := by
      rw [show -((k : ℝ) + (q - 1 - β) + (2 - β) + 1) =
            2 * β - ((k + 1 : ℕ) : ℝ) - 1 - q by push_cast; ring,
        show (k : ℝ) + (q - 1 - β) + (2 - β) + 1 =
            ((k + 1 : ℕ) : ℝ) + 1 + q - 2 * β by push_cast; ring]
      have : 0 < 2 * β - ((k + 1 : ℕ) : ℝ) - 1 - q := by linarith
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le ha1 (by linarith)) (by positivity)
    have hrad_tot : ∫ r in Ioi (0 : ℝ),
        r ^ (k : ℝ) * ((a + r) ^ (q - 1 - β) * (1 + r) ^ (2 - β)) ≤
        (2 : ℝ) ^ |q - 1 - β| * (I_b' + 1 / (2 * β - ((k + 1 : ℕ) : ℝ) - 1 - q)) *
          a ^ (q - β) := by
      calc ∫ r in Ioi (0 : ℝ), _ ≤ _ + _ := hrad_val
        _ ≤ (2 : ℝ) ^ |q - 1 - β| * a ^ (q - 1 - β) * I_b' +
              (2 : ℝ) ^ |q - 1 - β| * (1 / (-((k : ℝ) + (q - 1 - β) + (2 - β) + 1))) *
                a ^ ((k : ℝ) + (q - 1 - β) + (2 - β) + 1) :=
            add_le_add (mul_le_mul_of_nonneg_left hsub_b ha_pow_nn) le_rfl
        _ ≤ (2 : ℝ) ^ |q - 1 - β| * a ^ (q - β) * I_b' +
              (2 : ℝ) ^ |q - 1 - β| * (1 / (2 * β - ((k + 1 : ℕ) : ℝ) - 1 - q)) *
                a ^ (q - β) :=
            add_le_add
              (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
                (Real.rpow_le_rpow_of_exponent_le ha1 (by linarith)) (by positivity)) hI_pos.le)
              h2_le
        _ = (2 : ℝ) ^ |q - 1 - β| * (I_b' + 1 / (2 * β - ((k + 1 : ℕ) : ℝ) - 1 - q)) *
              a ^ (q - β) := by ring
    rw [hy_eq]
    calc K * ∫ r in Ioi (0 : ℝ), _ ≤ K * ((2 : ℝ) ^ |q - 1 - β| *
          (I_b' + 1 / (2 * β - ((k + 1 : ℕ) : ℝ) - 1 - q)) * a ^ (q - β)) :=
          mul_le_mul_of_nonneg_left hrad_tot hK_pos.le
      _ = C₁ * a ^ (q - β) := by dsimp [C₁]; ring

private lemma integrable_region_L_bound {m : ℕ} {β q : ℝ} (hβ : ((m + 1 : ℕ) : ℝ) < β)
    (hq : q < 2 * β - ((m + 1 : ℕ) : ℝ)) :
    ∃ C : ℝ, 0 < C ∧ ∀ a : ℝ, 1 ≤ a →
      Integrable (fun p : ℝ × EuclideanSpace ℝ (Fin m) ↦
        (Ioi (0 : ℝ)).indicator (fun s ↦
          (a + s + ‖p.2‖) ^ (q - 1 - β) * (1 + s + ‖p.2‖) ^ (1 - β)) p.1)
        (volume.prod volume) ∧
      (∫ p : ℝ × EuclideanSpace ℝ (Fin m),
        (Ioi (0 : ℝ)).indicator (fun s ↦
          (a + s + ‖p.2‖) ^ (q - 1 - β) * (1 + s + ‖p.2‖) ^ (1 - β)) p.1) ≤
        C * a ^ (q - β) := by
  cases m with
  | zero =>
    have hβ' : 1 < β := by push_cast at hβ; linarith
    have hq' : q < 2 * β - 1 := by push_cast at hq; linarith
    obtain ⟨C₁, hC₁_pos, hC₁⟩ := integrable_region_L_oneD hβ' hq'
    refine ⟨C₁, hC₁_pos, fun a ha1 ↦ ?_⟩
    obtain ⟨hint_s, hle_s⟩ := hC₁ a ha1
    let g_s : ℝ → ℝ :=
      (Ioi (0 : ℝ)).indicator (fun s ↦ (a + s) ^ (q - 1 - β) * (1 + s) ^ (1 - β))
    have hint_ind : Integrable g_s volume := (integrable_indicator_iff measurableSet_Ioi).2 hint_s
    have hint_y : Integrable (fun _ : EuclideanSpace ℝ (Fin 0) ↦ (1 : ℝ)) volume :=
      integrableOn_univ.1 (integrableOn_const (by simp))
    have hprod_eq : (fun p : ℝ × EuclideanSpace ℝ (Fin 0) ↦
        (Ioi (0 : ℝ)).indicator (fun s ↦
          (a + s + ‖p.2‖) ^ (q - 1 - β) * (1 + s + ‖p.2‖) ^ (1 - β)) p.1) =
        fun p : ℝ × EuclideanSpace ℝ (Fin 0) ↦ g_s p.1 * 1 := by
      ext ⟨s, y⟩; rw [Subsingleton.eq_zero y]; simp [g_s]
    rw [hprod_eq]
    refine ⟨hint_ind.mul_prod hint_y, ?_⟩
    rw [Measure.volume_eq_prod, integral_prod_mul g_s
      (fun _ : EuclideanSpace ℝ (Fin 0) ↦ (1 : ℝ)),
      integral_const, Measure.real, volume_euclidean_fin_zero_univ]
    simp only [ENNReal.toReal_one, one_smul, mul_one, g_s, integral_indicator measurableSet_Ioi]
    exact hle_s
  | succ k =>
    have hm : 1 ≤ k + 1 := Nat.succ_pos k
    have hk : ((k + 1 : ℕ) : ℝ) + 1 < β := by exact_mod_cast hβ
    have hq' : q < 2 * β - (((k + 1 : ℕ) : ℝ) + 1) := by exact_mod_cast hq
    have hβ2 : 2 < β := by
      have : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := Nat.one_le_cast.2 hm; linarith
    obtain ⟨C₁, hC₁_pos, hC₁⟩ := integrable_y_region_L_first hk hq'
    have hqp2 : ((k + 1 : ℕ) : ℝ) + 0 - (2 * β - 1 - q) < 0 := by linarith
    obtain ⟨C₂, hC₂_pos, hC₂⟩ := integrable_norm_rpow_mul_add_euclidean hm (p := 2 * β - 1 - q)
      (q := 0) le_rfl hqp2
    let cA : ℝ := (2 : ℝ) ^ |q - 1 - β| / (β - 2)
    let cB : ℝ := (2 : ℝ) ^ |q - 1 - β| / (2 * β - 1 - q)
    have hcA_pos : 0 < cA := div_pos (by positivity) (by linarith)
    have hcB_pos : 0 < cB := div_pos (by positivity) (by linarith)
    refine ⟨cA * C₁ + cB * C₂, by positivity, fun a ha1 ↦ ?_⟩
    have ha0 : 0 < a := by linarith
    obtain ⟨hint_y1, hle_y1⟩ := hC₁ a ha1
    obtain ⟨hint_y2, hle_y2, _⟩ := hC₂ a ha1
    have hint_y2' : Integrable (fun y : EuclideanSpace ℝ (Fin (k + 1)) ↦
        (a + ‖y‖) ^ (q + 1 - 2 * β)) volume :=
      hint_y2.congr (ae_of_all _ fun y ↦ by
        simp [show -(2 * β - 1 - q) = q + 1 - 2 * β by ring])
    have h1d : ∀ y : EuclideanSpace ℝ (Fin (k + 1)),
        IntegrableOn (fun s : ℝ ↦
          (a + s + ‖y‖) ^ (q - 1 - β) * (1 + s + ‖y‖) ^ (1 - β)) (Ioi (0 : ℝ)) volume ∧
        (∫ s in Ioi (0 : ℝ), (a + s + ‖y‖) ^ (q - 1 - β) * (1 + s + ‖y‖) ^ (1 - β)) ≤
          cA * ((a + ‖y‖) ^ (q - 1 - β) * (1 + ‖y‖) ^ (2 - β)) +
          cB * (a + ‖y‖) ^ (q + 1 - 2 * β) := by
      intro y
      let A : ℝ := a + ‖y‖; let b : ℝ := 1 + ‖y‖
      have hA0 : 0 < A := by dsimp [A]; linarith [norm_nonneg y]
      have hb0 : 0 < b := by dsimp [b]; linarith [norm_nonneg y]
      have hfun_eq : (fun s : ℝ ↦ (a + s + ‖y‖) ^ (q - 1 - β) * (1 + s + ‖y‖) ^ (1 - β)) =
          fun s : ℝ ↦ (A + s) ^ (q - 1 - β) * (b + s) ^ (1 - β) := by ext s; dsimp [A, b]; ring_nf
      rw [hfun_eq]
      obtain ⟨_, hint_all, hval⟩ := integrableOn_rpow_mul_add_mul_add_Ioi
        (α := 0) (γ := q - 1 - β) (δ := 1 - β) (a := A) (b := b)
        le_rfl hA0 hb0 (by linarith) (by linarith)
      simp only [Real.rpow_zero, one_mul, zero_add] at hint_all hval
      refine ⟨hint_all, ?_⟩
      have hpre : (fun s : ℝ ↦ s + b) ⁻¹' Ioi b = Ioi (0 : ℝ) := by ext s; simp
      have hint_b_Ioi : IntegrableOn (fun s : ℝ ↦ (b + s) ^ (1 - β)) (Ioi (0 : ℝ)) volume := by
        have hcomp := ((measurePreserving_add_right volume b).integrableOn_comp_preimage
          (Homeomorph.addRight b).measurableEmbedding (f := fun u : ℝ ↦ u ^ (1 - β))
          (s := Ioi b)).2 (integrableOn_Ioi_rpow_exp (1 - β) b (by linarith) hb0)
        rw [hpre] at hcomp
        refine hcomp.congr_fun (fun s _ ↦ ?_) measurableSet_Ioi; simp [add_comm]
      have hsub_b : ∫ s in Ioc (0 : ℝ) A, (b + s) ^ (1 - β) ≤
          ∫ s in Ioi (0 : ℝ), (b + s) ^ (1 - β) :=
        setIntegral_mono_set hint_b_Ioi
          (ae_restrict_of_forall_mem measurableSet_Ioi fun s hs ↦
            Real.rpow_nonneg (by linarith [mem_Ioi.1 hs]) _) Ioc_subset_Ioi_self.eventuallySubset
      have hval_b : ∫ s in Ioi (0 : ℝ), (b + s) ^ (1 - β) = b ^ (2 - β) / (β - 2) := by
        have hsc : ∫ s in Ioi (0 : ℝ), (b + s) ^ (1 - β) = ∫ u in Ioi b, u ^ (1 - β) := by
          have h1 := (measurePreserving_add_right volume b).setIntegral_preimage_emb
            (Homeomorph.addRight b).measurableEmbedding (fun u : ℝ ↦ u ^ (1 - β)) (Ioi b)
          rw [hpre] at h1; simpa [add_comm] using h1
        rw [hsc, integral_Ioi_rpow_of_lt (show 1 - β < -1 by linarith) hb0,
          show 1 - β + 1 = -(β - 2) by ring, neg_div_neg_eq, show -(β - 2) = 2 - β by ring]
      have h1_le : ((2 : ℝ) ^ |q - 1 - β| * A ^ (q - 1 - β)) *
          ∫ s in Ioc (0 : ℝ) A, (b + s) ^ (1 - β) ≤ cA * (A ^ (q - 1 - β) * b ^ (2 - β)) := by
        calc ((2 : ℝ) ^ |q - 1 - β| * A ^ (q - 1 - β)) *
              ∫ s in Ioc (0 : ℝ) A, (b + s) ^ (1 - β)
            ≤ ((2 : ℝ) ^ |q - 1 - β| * A ^ (q - 1 - β)) * (b ^ (2 - β) / (β - 2)) :=
              mul_le_mul_of_nonneg_left (hsub_b.trans hval_b.le) (by positivity)
          _ = cA * (A ^ (q - 1 - β) * b ^ (2 - β)) := by dsimp [cA]; ring
      have h2_le : (2 : ℝ) ^ |q - 1 - β| * (1 / (-(q - 1 - β + (1 - β) + 1))) *
          A ^ (q - 1 - β + (1 - β) + 1) = cB * A ^ (q + 1 - 2 * β) := by
        rw [show -(q - 1 - β + (1 - β) + 1) = 2 * β - 1 - q by ring,
          show q - 1 - β + (1 - β) + 1 = q + 1 - 2 * β by ring]
        dsimp [cB]; ring
      calc ∫ s in Ioi (0 : ℝ), _ ≤ _ + _ := hval
        _ ≤ _ + _ := by rw [h2_le]; exact add_le_add h1_le le_rfl
    let F : EuclideanSpace ℝ (Fin (k + 1)) × ℝ → ℝ := fun q0 ↦
      (Ioi (0 : ℝ)).indicator (fun s ↦
        (a + s + ‖q0.1‖) ^ (q - 1 - β) * (1 + s + ‖q0.1‖) ^ (1 - β)) q0.2
    have hF_meas : Measurable F := by
      refine Measurable.indicator ?_ (measurableSet_Ioi.preimage measurable_snd)
      exact (((measurable_const.add measurable_snd).add
        (continuous_norm.measurable.comp measurable_fst)).pow_const _).mul
        (((measurable_const.add measurable_snd).add
          (continuous_norm.measurable.comp measurable_fst)).pow_const _)
    have hF_nn : ∀ q0, 0 ≤ F q0 := fun ⟨y, s⟩ ↦ by
      dsimp [F]; by_cases hs : s ∈ Ioi (0 : ℝ)
      · rw [indicator_of_mem hs]
        exact mul_nonneg (Real.rpow_nonneg (by linarith [norm_nonneg y, mem_Ioi.1 hs]) _)
          (Real.rpow_nonneg (by linarith [norm_nonneg y, mem_Ioi.1 hs]) _)
      · rw [indicator_of_notMem hs]
    let g1 : EuclideanSpace ℝ (Fin (k + 1)) → ℝ :=
      fun y ↦ cA * ((a + ‖y‖) ^ (q - 1 - β) * (1 + ‖y‖) ^ (2 - β))
    let g2 : EuclideanSpace ℝ (Fin (k + 1)) → ℝ :=
      fun y ↦ cB * (a + ‖y‖) ^ (q + 1 - 2 * β)
    have hdom_y : Integrable (fun y ↦ g1 y + g2 y) volume :=
      (hint_y1.const_mul cA).add (hint_y2'.const_mul cB)
    have hint_norm_s : Integrable (fun y : EuclideanSpace ℝ (Fin (k + 1)) ↦
        ∫ s : ℝ, ‖F (y, s)‖) volume := by
      refine hdom_y.mono'
        (hF_meas.norm.stronglyMeasurable.integral_prod_right').aestronglyMeasurable
        (ae_of_all _ fun y ↦ ?_)
      rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
      have heq : ∫ s : ℝ, ‖F (y, s)‖ = ∫ s in Ioi (0 : ℝ),
          (a + s + ‖y‖) ^ (q - 1 - β) * (1 + s + ‖y‖) ^ (1 - β) := by
        have h1 : (fun s : ℝ ↦ ‖F (y, s)‖) = fun s ↦ F (y, s) := by
          ext s; exact Real.norm_of_nonneg (hF_nn (y, s))
        rw [h1]; dsimp [F]; exact integral_indicator measurableSet_Ioi
      rw [heq]; exact (h1d y).2
    have hF_int : Integrable F (volume.prod volume) :=
      (integrable_prod_iff hF_meas.aestronglyMeasurable).2
        ⟨ae_of_all _ fun y ↦ (integrable_indicator_iff measurableSet_Ioi).2 (h1d y).1, hint_norm_s⟩
    have hswap_fun : (fun p : ℝ × EuclideanSpace ℝ (Fin (k + 1)) ↦
        (Ioi (0 : ℝ)).indicator (fun s ↦
          (a + s + ‖p.2‖) ^ (q - 1 - β) * (1 + s + ‖p.2‖) ^ (1 - β)) p.1) =
        fun p ↦ F (Prod.swap p) := rfl
    have hswap_int : Integrable (fun p : ℝ × EuclideanSpace ℝ (Fin (k + 1)) ↦
        (Ioi (0 : ℝ)).indicator (fun s ↦
          (a + s + ‖p.2‖) ^ (q - 1 - β) * (1 + s + ‖p.2‖) ^ (1 - β)) p.1)
        (volume.prod volume) := by
      rw [hswap_fun]
      exact (Measure.measurePreserving_swap.integrable_comp_emb
        MeasurableEquiv.prodComm.measurableEmbedding).2 hF_int
    refine ⟨hswap_int, ?_⟩
    rw [hswap_fun, Measure.volume_eq_prod, Measure.measurePreserving_swap.integral_comp
      MeasurableEquiv.prodComm.measurableEmbedding F, integral_prod F hF_int]
    have hmono_y : ∫ y : EuclideanSpace ℝ (Fin (k + 1)), ∫ s : ℝ, F (y, s) ≤
        (∫ y, g1 y) + ∫ y, g2 y := by
      calc ∫ y, ∫ s : ℝ, F (y, s) ≤ ∫ y, (g1 y + g2 y) :=
            integral_mono hF_int.integral_prod_left hdom_y fun y ↦ by
              have heq : ∫ s : ℝ, F (y, s) = ∫ s in Ioi (0 : ℝ),
                  (a + s + ‖y‖) ^ (q - 1 - β) * (1 + s + ‖y‖) ^ (1 - β) := by
                dsimp [F]; exact integral_indicator measurableSet_Ioi
              rw [heq]; exact (h1d y).2
        _ = (∫ y, g1 y) + ∫ y, g2 y :=
            integral_add (f := g1) (g := g2) (hint_y1.const_mul cA) (hint_y2'.const_mul cB)
    have hle_g1 : ∫ y, g1 y ≤ cA * (C₁ * a ^ (q - β)) := by
      dsimp [g1]; rw [integral_const_mul]; exact mul_le_mul_of_nonneg_left hle_y1 hcA_pos.le
    have hle_g2 : ∫ y, g2 y ≤ cB * (C₂ * a ^ (q - β)) := by
      dsimp [g2]; rw [integral_const_mul]
      have hcongr : ∫ y : EuclideanSpace ℝ (Fin (k + 1)), (a + ‖y‖) ^ (q + 1 - 2 * β) =
          ∫ y : EuclideanSpace ℝ (Fin (k + 1)), ‖y‖ ^ (0 : ℝ) * (a + ‖y‖) ^ (-(2 * β - 1 - q)) :=
        integral_congr_ae (ae_of_all _ fun y ↦ by
          simp [show -(2 * β - 1 - q) = q + 1 - 2 * β by ring])
      rw [hcongr]
      exact mul_le_mul_of_nonneg_left (hle_y2.trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le ha1 (by linarith)) hC₂_pos.le)) hcB_pos.le
    calc ∫ y : EuclideanSpace ℝ (Fin (k + 1)), ∫ s : ℝ, F (y, s)
        ≤ (∫ y, g1 y) + ∫ y, g2 y := hmono_y
      _ ≤ cA * (C₁ * a ^ (q - β)) + cB * (C₂ * a ^ (q - β)) := add_le_add hle_g1 hle_g2
      _ = (cA * C₁ + cB * C₂) * a ^ (q - β) := by ring

private lemma integral_norm_rpow_mul_kineticKernelN_upper {d : ℕ} (hd : 1 ≤ d) {β q : ℝ}
    (hβ : (d : ℝ) < β) (hq0 : 0 ≤ q) (hq : q < 2 * β - d) :
    ∃ C : ℝ, 0 < C ∧ ∀ v : EuclideanSpace ℝ (Fin d),
      Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦
        ‖x‖ ^ q * kineticKernelN β (phaseVec x v)) volume ∧
      (∫ x : EuclideanSpace ℝ (Fin d), ‖x‖ ^ q * kineticKernelN β (phaseVec x v)) ≤
        C * (1 + ‖v‖) ^ (q - β) := by
  rcases Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0) with ⟨m, rfl⟩
  have hβ1 : 1 < β := by push_cast at hβ; linarith
  obtain ⟨CH, hCH_pos, hCH⟩ := integrable_region_H_bound hd hβ hq0 hq
  obtain ⟨CK, hCK_pos, hCK⟩ := integrable_region_K_bound (m := m) hβ hq
  obtain ⟨CL, hCL_pos, hCL⟩ := integrable_region_L_bound (m := m) hβ hq
  let C_nz : ℝ := CH + (3 : ℝ) ^ (1 + β) * CK + (3 : ℝ) ^ (1 + β) * (2 : ℝ) ^ (β - 1) * CL
  have hC_nz_pos : 0 < C_nz := by dsimp [C_nz]; positivity
  refine ⟨C_nz, hC_nz_pos, fun v ↦ ?_⟩
  by_cases hv : v = 0
  · subst hv
    have heq : (fun x : EuclideanSpace ℝ (Fin (m + 1)) ↦
        ‖x‖ ^ q * kineticKernelN β (phaseVec x 0)) =
        fun x ↦ ‖x‖ ^ q * (1 + ‖phaseVec x 0‖) ^ (-(1 + β)) * (1 + ‖x‖) ^ (1 - β) := by
      ext x; simp [kineticKernelN_eq_piecewise, mul_assoc]
    rw [heq]; obtain ⟨hint0, hle0⟩ := hCH 0
    refine ⟨hint0, hle0.trans ?_⟩
    exact mul_le_mul_of_nonneg_right (by dsimp [C_nz]; linarith [show 0 < (3 : ℝ) ^ (1 + β) * CK +
      (3 : ℝ) ^ (1 + β) * (2 : ℝ) ^ (β - 1) * CL by positivity]) (by positivity)
  · obtain ⟨Q, hQ⟩ := exists_linearIsometryEquiv_e0_eq_unitDir hd hv
    have hQ0 : Q (EuclideanSpace.single (0 : Fin (m + 1)) 1) = unitDir v := hQ
    let a : ℝ := 1 + ‖v‖
    have ha1 : 1 ≤ a := by dsimp [a]; linarith [norm_nonneg v]
    have ha0 : 0 < a := by linarith
    have hv_pos : 0 < ‖v‖ := norm_pos_iff.2 hv
    have hv_eq : v = ‖v‖ • unitDir v := by
      rw [unitDir_def, smul_smul, mul_inv_cancel₀ hv_pos.ne', one_smul]
    let gH : ℝ × EuclideanSpace ℝ (Fin m) → ℝ := fun p ↦
      ‖Q ((eucSplitEquiv m).symm p)‖ ^ q *
        (1 + ‖phaseVec (Q ((eucSplitEquiv m).symm p)) v‖) ^ (-(1 + β)) *
        (1 + ‖Q ((eucSplitEquiv m).symm p)‖) ^ (1 - β)
    let fK1 : ℝ → ℝ := (Ioc (0 : ℝ) ‖v‖).indicator (fun _ ↦ (1 : ℝ))
    let fK2 : EuclideanSpace ℝ (Fin m) → ℝ :=
      fun y ↦ (a + ‖y‖) ^ (q - 1 - β) * (1 + ‖y‖) ^ (1 - β)
    let gK : ℝ × EuclideanSpace ℝ (Fin m) → ℝ := fun p ↦ (3 : ℝ) ^ (1 + β) * (fK1 p.1 * fK2 p.2)
    let fL0 : ℝ × EuclideanSpace ℝ (Fin m) → ℝ := fun p ↦
      (Ioi (0 : ℝ)).indicator (fun s ↦
        (a + s + ‖p.2‖) ^ (q - 1 - β) * (1 + s + ‖p.2‖) ^ (1 - β)) p.1
    let gL : ℝ × EuclideanSpace ℝ (Fin m) → ℝ :=
      fun p ↦ (3 : ℝ) ^ (1 + β) * (2 : ℝ) ^ (β - 1) * fL0 (p.1 - ‖v‖, p.2)
    have hint_gH : Integrable gH (volume.prod volume) := by
      rw [integrable_comp_eucSplitEquiv_symm_iff m
        (fun x ↦ ‖Q x‖ ^ q * (1 + ‖phaseVec (Q x) v‖) ^ (-(1 + β)) * (1 + ‖Q x‖) ^ (1 - β))]
      exact (Q.measurePreserving.integrable_comp_emb Q.toHomeomorph.measurableEmbedding).2 (hCH v).1
    have hint_gK : Integrable gK (volume.prod volume) := by
      have h1 : Integrable fK1 volume :=
        (integrable_indicator_iff measurableSet_Ioc).2 (integrableOn_const (by simp))
      exact (h1.mul_prod (hCK a ha1).1).const_mul _
    have hint_gL : Integrable gL (volume.prod volume) := by
      have htr : MeasurePreserving (fun p : ℝ × EuclideanSpace ℝ (Fin m) ↦ (p.1 - ‖v‖, p.2))
          (volume.prod volume) (volume.prod volume) :=
        (measurePreserving_sub_right volume ‖v‖).prod (MeasurePreserving.id volume)
      exact ((htr.integrable_comp_emb
        ((Homeomorph.subRight ‖v‖).prodCongr (Homeomorph.refl _)).measurableEmbedding).2
          (hCL a ha1).1).const_mul _
    let f_rot : ℝ × EuclideanSpace ℝ (Fin m) → ℝ := fun p ↦
      ‖Q ((eucSplitEquiv m).symm p)‖ ^ q *
        kineticKernelN β (phaseVec (Q ((eucSplitEquiv m).symm p)) v)
    have hpt : ∀ p : ℝ × EuclideanSpace ℝ (Fin m), f_rot p ≤ gH p + gK p + gL p := by
      rintro ⟨t, y⟩
      let w : EuclideanSpace ℝ (Fin (m + 1)) := (eucSplitEquiv m).symm (t, y)
      have hQw_norm : ‖Q w‖ = ‖w‖ := Q.norm_map w
      have hinner : ⟪Q w, v⟫ = ‖v‖ * t := by
        calc ⟪Q w, v⟫ = ⟪Q w, ‖v‖ • unitDir v⟫ := by rw [← hv_eq]
          _ = ‖v‖ * ⟪Q w, Q (EuclideanSpace.single (0 : Fin (m + 1)) 1)⟫ := by
              rw [inner_smul_right, hQ0]
          _ = ‖v‖ * ⟪w, EuclideanSpace.single (0 : Fin (m + 1)) 1⟫ := by rw [Q.inner_map_map]
          _ = ‖v‖ * t := by rw [inner_eucSplitEquiv_symm_e0]
      have hnonneg_all : 0 ≤ gH (t, y) ∧ 0 ≤ gK (t, y) ∧ 0 ≤ gL (t, y) := by
        refine ⟨by dsimp [gH]; positivity, ?_, ?_⟩
        · dsimp [gK, fK1, fK2]
          exact mul_nonneg (by positivity)
            (mul_nonneg (indicator_nonneg (fun _ _ ↦ zero_le_one) t) (by positivity))
        · dsimp [gL, fL0]
          exact mul_nonneg (by positivity)
            (indicator_nonneg (fun s hs ↦ by have := mem_Ioi.1 hs; positivity) (t - ‖v‖))
      dsimp only [f_rot]
      rw [kineticKernelN_eq_piecewise, phasePos_phaseVec, phaseVel_phaseVec, hinner]
      split_ifs with hcond0 hcondv
      · rw [← mul_assoc]
        change gH (t, y) ≤ gH (t, y) + gK (t, y) + gL (t, y)
        linarith [hnonneg_all.2.1, hnonneg_all.2.2]
      · have ht0 : 0 < t := by
          by_contra hle; push Not at hle
          exact hcond0 (mul_nonpos_of_nonneg_of_nonpos hv_pos.le hle)
        have htv : t ≤ ‖v‖ := by
          by_contra hgt; push Not at hgt
          have : ‖v‖ ^ 2 < ‖v‖ * t := by nlinarith
          linarith
        have hrad_eq : ‖Q w‖ ^ 2 - ⟪Q w, unitDir v⟫ ^ 2 = ‖y‖ ^ 2 := by
          rw [hQw_norm, ← hQ0, Q.inner_map_map, inner_eucSplitEquiv_symm_e0,
            norm_eucSplitEquiv_symm_sq]; ring
        rw [hrad_eq, Real.sqrt_sq (norm_nonneg y)]
        have hw_le : ‖w‖ ≤ a + ‖y‖ :=
          (norm_eucSplitEquiv_symm_le t y).trans (by rw [abs_of_pos ht0]; dsimp [a]; linarith)
        have hq_le : ‖Q w‖ ^ q ≤ (a + ‖y‖) ^ q := by
          rw [hQw_norm]; exact Real.rpow_le_rpow (norm_nonneg w) hw_le hq0
        have hz_ge : a + ‖y‖ ≤ 3 * (1 + ‖phaseVec (Q w) v‖) := by
          have hy_le : ‖y‖ ≤ ‖phaseVec (Q w) v‖ :=
            (norm_snd_le_norm_eucSplitEquiv_symm t y).trans
              (by rw [← hQw_norm]; simpa using norm_phasePos_le (phaseVec (Q w) v))
          have hv_le : ‖v‖ ≤ ‖phaseVec (Q w) v‖ := by
            simpa using norm_phaseVel_le (phaseVec (Q w) v)
          dsimp [a]; linarith
        have h1 : (1 + ‖phaseVec (Q w) v‖) ^ (-(1 + β)) ≤
            (3 : ℝ) ^ (1 + β) * (a + ‖y‖) ^ (-(1 + β)) :=
          rpow_neg_le_const_mul (p := 1 + β) (hy := by dsimp [a]; positivity) (by norm_num)
            (by linarith) hz_ge
        have hexp_K : (a + ‖y‖) ^ q * (a + ‖y‖) ^ (-(1 + β)) = (a + ‖y‖) ^ (q - 1 - β) := by
          rw [← Real.rpow_add (by linarith [norm_nonneg y])]; ring_nf
        have hgK_val : gK (t, y) =
            (3 : ℝ) ^ (1 + β) * ((a + ‖y‖) ^ (q - 1 - β) * (1 + ‖y‖) ^ (1 - β)) := by
          dsimp [gK, fK1, fK2]; rw [indicator_of_mem (⟨ht0, htv⟩ : t ∈ Ioc (0 : ℝ) ‖v‖), one_mul]
        have hle_K : ‖Q w‖ ^ q * ((1 + ‖phaseVec (Q w) v‖) ^ (-(1 + β)) *
            (1 + ‖y‖) ^ (1 - β)) ≤ gK (t, y) := by
          rw [hgK_val]
          calc ‖Q w‖ ^ q * ((1 + ‖phaseVec (Q w) v‖) ^ (-(1 + β)) * (1 + ‖y‖) ^ (1 - β))
              ≤ (a + ‖y‖) ^ q * (((3 : ℝ) ^ (1 + β) * (a + ‖y‖) ^ (-(1 + β))) *
                  (1 + ‖y‖) ^ (1 - β)) :=
                mul_le_mul hq_le (mul_le_mul_of_nonneg_right h1 (by positivity))
                  (by positivity) (by positivity)
            _ = (3 : ℝ) ^ (1 + β) * (((a + ‖y‖) ^ q * (a + ‖y‖) ^ (-(1 + β))) *
                  (1 + ‖y‖) ^ (1 - β)) := by ring
            _ = (3 : ℝ) ^ (1 + β) * ((a + ‖y‖) ^ (q - 1 - β) * (1 + ‖y‖) ^ (1 - β)) := by
                rw [hexp_K]
        linarith [hnonneg_all.1, hnonneg_all.2.2]
      · have htv : ‖v‖ < t := by by_contra hle; push Not at hle; exact hcondv (by nlinarith)
        have ht0 : 0 < t := lt_trans hv_pos htv
        let s : ℝ := t - ‖v‖
        have hs0 : 0 < s := by dsimp [s]; linarith
        have hw_le : ‖w‖ ≤ a + s + ‖y‖ :=
          (norm_eucSplitEquiv_symm_le t y).trans
            (by rw [abs_of_pos ht0]; dsimp [a, s]; linarith)
        have hq_le : ‖Q w‖ ^ q ≤ (a + s + ‖y‖) ^ q := by
          rw [hQw_norm]; exact Real.rpow_le_rpow (norm_nonneg w) hw_le hq0
        have hz_ge : a + s + ‖y‖ ≤ 3 * (1 + ‖phaseVec (Q w) v‖) := by
          have ht_le : t ≤ ‖phaseVec (Q w) v‖ :=
            (le_abs_self t).trans ((abs_le_norm_eucSplitEquiv_symm t y).trans
              (by rw [← hQw_norm]; simpa using norm_phasePos_le (phaseVec (Q w) v)))
          have hy_le : ‖y‖ ≤ ‖phaseVec (Q w) v‖ :=
            (norm_snd_le_norm_eucSplitEquiv_symm t y).trans
              (by rw [← hQw_norm]; simpa using norm_phasePos_le (phaseVec (Q w) v))
          have hv_le : ‖v‖ ≤ ‖phaseVec (Q w) v‖ := by
            simpa using norm_phaseVel_le (phaseVec (Q w) v)
          dsimp [a, s]; linarith
        have h1 : (1 + ‖phaseVec (Q w) v‖) ^ (-(1 + β)) ≤
            (3 : ℝ) ^ (1 + β) * (a + s + ‖y‖) ^ (-(1 + β)) :=
          rpow_neg_le_const_mul (p := 1 + β) (hy := by dsimp [a, s]; positivity) (by norm_num)
            (by linarith) hz_ge
        have hdiff_ge : 1 + s + ‖y‖ ≤ 2 * (1 + ‖Q w - v‖) := by
          have hsub_sq := norm_eucSplitEquiv_symm_sub_e0_sq t ‖v‖ y
          have hdiff_eq : ‖Q w - v‖ = ‖w - ‖v‖ • EuclideanSpace.single (0 : Fin (m + 1)) 1‖ := by
            conv_lhs => rw [hv_eq, ← hQ0]
            rw [← map_smul, ← map_sub, Q.norm_map]
          rw [hdiff_eq]
          have h1s : s ≤ ‖w - ‖v‖ • EuclideanSpace.single (0 : Fin (m + 1)) 1‖ := by
            refine le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) ?_
            change s ^ 2 ≤ ‖(eucSplitEquiv m).symm (t, y) -
              ‖v‖ • EuclideanSpace.single (0 : Fin (m + 1)) 1‖ ^ 2
            rw [hsub_sq]; dsimp [s]; nlinarith [sq_nonneg ‖y‖]
          have h1y : ‖y‖ ≤ ‖w - ‖v‖ • EuclideanSpace.single (0 : Fin (m + 1)) 1‖ := by
            refine le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) ?_
            change ‖y‖ ^ 2 ≤ ‖(eucSplitEquiv m).symm (t, y) -
              ‖v‖ • EuclideanSpace.single (0 : Fin (m + 1)) 1‖ ^ 2
            rw [hsub_sq]; nlinarith [sq_nonneg (t - ‖v‖)]
          linarith
        have h2 : (1 + ‖Q w - v‖) ^ (1 - β) ≤
            (2 : ℝ) ^ (β - 1) * (1 + s + ‖y‖) ^ (1 - β) := by
          have h0 := rpow_neg_le_const_mul (p := β - 1)
            (hy := by dsimp [s]; linarith [norm_nonneg y])
            (by norm_num : (0 : ℝ) < 2) (by linarith) hdiff_ge
          rwa [show -(β - 1) = 1 - β by ring] at h0
        have hexp_L : (a + s + ‖y‖) ^ q * (a + s + ‖y‖) ^ (-(1 + β)) =
            (a + s + ‖y‖) ^ (q - 1 - β) := by
          rw [← Real.rpow_add (by linarith [norm_nonneg y])]; ring_nf
        have hgL_val : gL (t, y) = (3 : ℝ) ^ (1 + β) * (2 : ℝ) ^ (β - 1) *
            ((a + s + ‖y‖) ^ (q - 1 - β) * (1 + s + ‖y‖) ^ (1 - β)) := by
          dsimp [gL, fL0]; rw [indicator_of_mem hs0]
        have hle_L : ‖Q w‖ ^ q * ((1 + ‖phaseVec (Q w) v‖) ^ (-(1 + β)) *
            (1 + ‖Q w - v‖) ^ (1 - β)) ≤ gL (t, y) := by
          rw [hgL_val]
          calc ‖Q w‖ ^ q * ((1 + ‖phaseVec (Q w) v‖) ^ (-(1 + β)) *
                  (1 + ‖Q w - v‖) ^ (1 - β))
              ≤ (a + s + ‖y‖) ^ q *
                  (((3 : ℝ) ^ (1 + β) * (a + s + ‖y‖) ^ (-(1 + β))) *
                  ((2 : ℝ) ^ (β - 1) * (1 + s + ‖y‖) ^ (1 - β))) :=
                mul_le_mul hq_le (mul_le_mul h1 h2 (by positivity) (by positivity))
                  (by positivity) (by positivity)
            _ = (3 : ℝ) ^ (1 + β) * (2 : ℝ) ^ (β - 1) *
                  (((a + s + ‖y‖) ^ q * (a + s + ‖y‖) ^ (-(1 + β))) *
                  (1 + s + ‖y‖) ^ (1 - β)) := by ring
            _ = (3 : ℝ) ^ (1 + β) * (2 : ℝ) ^ (β - 1) *
                  ((a + s + ‖y‖) ^ (q - 1 - β) * (1 + s + ‖y‖) ^ (1 - β)) := by rw [hexp_L]
        linarith [hnonneg_all.1, hnonneg_all.2.1]
    have hmeas_frot : AEStronglyMeasurable f_rot (volume.prod volume) :=
      ((measurable_norm_rpow_mul_kineticKernelN β q hq0 v).comp
        (Q.continuous.measurable.comp (eucSplitEquiv m).symm.measurable)).aestronglyMeasurable
    have hint_frot : Integrable f_rot (volume.prod volume) :=
      ((hint_gH.add hint_gK).add hint_gL).mono' hmeas_frot (ae_of_all _ fun p ↦ by
        rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (kineticKernelN_pos β _).le)]
        exact hpt p)
    have hint_x : Integrable (fun x : EuclideanSpace ℝ (Fin (m + 1)) ↦
        ‖x‖ ^ q * kineticKernelN β (phaseVec x v)) volume :=
      (Q.measurePreserving.integrable_comp_emb Q.toHomeomorph.measurableEmbedding).1
        ((integrable_comp_eucSplitEquiv_symm_iff m
          (fun x ↦ ‖Q x‖ ^ q * kineticKernelN β (phaseVec (Q x) v))).1 hint_frot)
    have hint_gH_val : ∫ p, gH p ≤ CH * a ^ (q - β) := by
      have heq : ∫ p, gH p = ∫ x : EuclideanSpace ℝ (Fin (m + 1)),
          ‖x‖ ^ q * (1 + ‖phaseVec x v‖) ^ (-(1 + β)) * (1 + ‖x‖) ^ (1 - β) := by
        rw [← integral_comp_linearIsometryEquiv Q, ← integral_comp_eucSplitEquiv_symm m]
      rw [heq]; exact (hCH v).2
    have hint_gK_val : ∫ p, gK p ≤ (3 : ℝ) ^ (1 + β) * CK * a ^ (q - β) := by
      dsimp [gK]
      rw [integral_const_mul, Measure.volume_eq_prod, integral_prod_mul fK1 fK2]
      have hfK1_val : ∫ t : ℝ, fK1 t = ‖v‖ := by
        dsimp [fK1]
        rw [integral_indicator measurableSet_Ioc, setIntegral_const,
          Real.volume_real_Ioc_of_le hv_pos.le, sub_zero, smul_eq_mul, mul_one]
      rw [hfK1_val]
      have hv_le_a : ‖v‖ ≤ a := by dsimp [a]; linarith
      calc (3 : ℝ) ^ (1 + β) * (‖v‖ * ∫ y, fK2 y)
          ≤ (3 : ℝ) ^ (1 + β) * (a * ∫ y, fK2 y) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hv_le_a
              (integral_nonneg fun y ↦ by dsimp [fK2]; positivity)) (by positivity)
        _ ≤ (3 : ℝ) ^ (1 + β) * (CK * a ^ (q - β)) :=
            mul_le_mul_of_nonneg_left (hCK a ha1).2 (by positivity)
        _ = (3 : ℝ) ^ (1 + β) * CK * a ^ (q - β) := by ring
    have hint_gL_val : ∫ p, gL p ≤ (3 : ℝ) ^ (1 + β) * (2 : ℝ) ^ (β - 1) * CL * a ^ (q - β) := by
      have htr : MeasurePreserving (fun p : ℝ × EuclideanSpace ℝ (Fin m) ↦ (p.1 - ‖v‖, p.2))
          (volume.prod volume) (volume.prod volume) :=
        (measurePreserving_sub_right volume ‖v‖).prod (MeasurePreserving.id volume)
      have htr_int : ∫ p : ℝ × EuclideanSpace ℝ (Fin m), fL0 (p.1 - ‖v‖, p.2) =
          ∫ p : ℝ × EuclideanSpace ℝ (Fin m), fL0 p :=
        htr.integral_comp
          ((Homeomorph.subRight ‖v‖).prodCongr (Homeomorph.refl _)).measurableEmbedding fL0
      dsimp [gL]; rw [integral_const_mul, htr_int]
      calc (3 : ℝ) ^ (1 + β) * (2 : ℝ) ^ (β - 1) * ∫ p, fL0 p
          ≤ (3 : ℝ) ^ (1 + β) * (2 : ℝ) ^ (β - 1) * (CL * a ^ (q - β)) :=
            mul_le_mul_of_nonneg_left (hCL a ha1).2 (by positivity)
        _ = (3 : ℝ) ^ (1 + β) * (2 : ℝ) ^ (β - 1) * CL * a ^ (q - β) := by ring
    refine ⟨hint_x, ?_⟩
    have hx_eq : ∫ x : EuclideanSpace ℝ (Fin (m + 1)),
        ‖x‖ ^ q * kineticKernelN β (phaseVec x v) = ∫ p, f_rot p := by
      rw [← integral_comp_linearIsometryEquiv Q, ← integral_comp_eucSplitEquiv_symm m]
    have hadd1 : ∫ p, (gH p + gK p + gL p) = (∫ p, (gH p + gK p)) + ∫ p, gL p :=
      integral_add (hint_gH.add hint_gK) hint_gL
    have hadd2 : ∫ p, (gH p + gK p) = (∫ p, gH p) + ∫ p, gK p :=
      integral_add hint_gH hint_gK
    rw [hx_eq]
    calc ∫ p, f_rot p ≤ ∫ p, (gH p + gK p + gL p) :=
          integral_mono hint_frot ((hint_gH.add hint_gK).add hint_gL) hpt
      _ = (∫ p, gH p) + (∫ p, gK p) + (∫ p, gL p) := by rw [hadd1, hadd2]
      _ ≤ CH * a ^ (q - β) + (3 : ℝ) ^ (1 + β) * CK * a ^ (q - β) +
            (3 : ℝ) ^ (1 + β) * (2 : ℝ) ^ (β - 1) * CL * a ^ (q - β) :=
          add_le_add (add_le_add hint_gH_val hint_gK_val) hint_gL_val
      _ = C_nz * a ^ (q - β) := by dsimp [C_nz]; ring

/-- **Lemma 1.5 (integrability regime)**: For $d \ge 1$,
$\beta > d$, and $0 \le q < 2\beta - d$, $x \mapsto \|x\|^q \mathcal{N}_\beta(x, v)$ is Lebesgue
integrable on $\mathbb{R}^d$ for every $v \in \mathbb{R}^d$. -/
theorem integrable_norm_rpow_mul_kineticKernelN {d : ℕ} (hd : 1 ≤ d) {β q : ℝ}
    (hβ : (d : ℝ) < β) (hq0 : 0 ≤ q) (hq : q < 2 * β - d) (v : EuclideanSpace ℝ (Fin d)) :
    Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦
      ‖x‖ ^ q * kineticKernelN β (phaseVec x v)) volume :=
  ((integral_norm_rpow_mul_kineticKernelN_upper hd hβ hq0 hq).choose_spec.2 v).1

/-- **Lemma 1.5 (sharp moment asymptotic)**: For
$d \ge 1$, $\beta > d$, and $0 \le q < 2\beta - d$, there exists $C \ge 1$ independent of
$v \in \mathbb{R}^d$ such that
$$C^{-1}(1 + \|v\|)^{q - \beta} \le \int_{\mathbb{R}^d} \|x\|^q \mathcal{N}_\beta(x, v)\,dx
\le C(1 + \|v\|)^{q - \beta}.$$ -/
theorem integral_norm_rpow_mul_kineticKernelN_asymp {d : ℕ} (hd : 1 ≤ d) {β q : ℝ}
    (hβ : (d : ℝ) < β) (hq0 : 0 ≤ q) (hq : q < 2 * β - d) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ v : EuclideanSpace ℝ (Fin d),
      C⁻¹ * (1 + ‖v‖) ^ (q - β) ≤
        ∫ x : EuclideanSpace ℝ (Fin d), ‖x‖ ^ q * kineticKernelN β (phaseVec x v) ∧
      ∫ x : EuclideanSpace ℝ (Fin d), ‖x‖ ^ q * kineticKernelN β (phaseVec x v) ≤
        C * (1 + ‖v‖) ^ (q - β) := by
  obtain ⟨c₁, hc₁_pos, hc₁⟩ := integral_norm_rpow_mul_kineticKernelN_lower_small hd hβ hq0
  obtain ⟨c₂, hc₂_pos, hc₂⟩ := integral_norm_rpow_mul_kineticKernelN_lower_large hd hβ hq0
  obtain ⟨C_up, hCup_pos, hCup⟩ := integral_norm_rpow_mul_kineticKernelN_upper hd hβ hq0 hq
  let c_low : ℝ := min c₁ c₂
  have hclow_pos : 0 < c_low := lt_min hc₁_pos hc₂_pos
  let C : ℝ := max 1 (max c_low⁻¹ C_up)
  refine ⟨C, le_max_left _ _, fun v ↦ ?_⟩
  obtain ⟨hint, hle_up⟩ := hCup v
  have hlow_v : c_low * (1 + ‖v‖) ^ (q - β) ≤
      ∫ x : EuclideanSpace ℝ (Fin d), ‖x‖ ^ q * kineticKernelN β (phaseVec x v) := by
    rcases le_or_gt ‖v‖ 2 with hv | hv
    · calc c_low * (1 + ‖v‖) ^ (q - β)
          ≤ c₁ * (1 + ‖v‖) ^ (q - β) :=
            mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)
        _ ≤ ∫ x, ‖x‖ ^ q * kineticKernelN β (phaseVec x v) := hc₁ v hv hint
    · calc c_low * (1 + ‖v‖) ^ (q - β)
          ≤ c₂ * (1 + ‖v‖) ^ (q - β) :=
            mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)
        _ ≤ ∫ x, ‖x‖ ^ q * kineticKernelN β (phaseVec x v) := hc₂ v hv hint
  have hC_inv : C⁻¹ ≤ c_low := by
    have h1 := inv_anti₀ (inv_pos.2 hclow_pos)
      ((le_max_left c_low⁻¹ C_up).trans (le_max_right 1 (max c_low⁻¹ C_up)))
    rwa [inv_inv] at h1
  have hC_up : C_up ≤ C :=
    (le_max_right c_low⁻¹ C_up).trans (le_max_right 1 (max c_low⁻¹ C_up))
  refine ⟨?_, ?_⟩
  · exact (mul_le_mul_of_nonneg_right hC_inv (by positivity)).trans hlow_v
  · exact hle_up.trans (mul_le_mul_of_nonneg_right hC_up (by positivity))

/-! ### Joint phase-space moment integrability (Remark 1.6) -/

/-- **Remark 1.6 (joint phase-space moment integrability)**: For $d \ge 1$, $0 < \alpha < 2$, and
$q_x, q_v \ge 0$ with $q_x < \alpha$, $q_v < \alpha$, and $q_x + q_v < \alpha$, the function
$(x, v) \mapsto \|x\|^{q_x} \|v\|^{q_v} \mathcal{N}_{d+\alpha}(x, v)$ is Lebesgue integrable on
$\mathbb{R}^d \times \mathbb{R}^d$. -/
theorem integrable_weighted_kineticKernelN {d : ℕ} (hd : 1 ≤ d) {α qx qv : ℝ}
    (hα0 : 0 < α) (hα2 : α < 2) (hqx0 : 0 ≤ qx) (hqv0 : 0 ≤ qv)
    (hqx : qx < α) (hqv : qv < α) (hqsum : qx + qv < α) :
    Integrable (fun z : PhaseSpace d ↦
      ‖phasePos z‖ ^ qx * ‖phaseVel z‖ ^ qv * kineticKernelN (d + α) z) volume := by
  have hmeas : Measurable (fun z : PhaseSpace d ↦
      ‖phasePos z‖ ^ qx * ‖phaseVel z‖ ^ qv * kineticKernelN (d + α) z) :=
    ((continuous_phasePos.norm.rpow_const fun _ ↦ Or.inr hqx0).measurable.mul
      (continuous_phaseVel.norm.rpow_const fun _ ↦ Or.inr hqv0).measurable).mul
      (measurable_kineticKernelN (d + α))
  rw [integrable_iff_lintegral_ofReal_lt_top hmeas.aestronglyMeasurable
    fun z ↦ mul_nonneg (by positivity) (kineticKernelN_pos (d + α) z).le]
  let β : ℝ := (d : ℝ) + α
  have hβ : (d : ℝ) < β := by dsimp [β]; linarith
  have hα_lt2 : α < 2 := hα2
  have hqv_lt : qv < α := hqv
  have hqx_lt : qx < 2 * β - d := by dsimp [β]; linarith [hα_lt2, hqv_lt]
  obtain ⟨C, hC_pos, hC⟩ := integral_norm_rpow_mul_kineticKernelN_asymp hd hβ hqx0 hqx_lt
  obtain ⟨Cv, hCv_pos, hCv⟩ := integrable_norm_rpow_mul_add_euclidean hd
    (p := β - qx) (q := qv) hqv0 (by dsimp [β]; linarith)
  obtain ⟨hint_v, _⟩ := hCv 1 le_rfl
  rw [lintegral_phaseSpace_eq (f := fun z : PhaseSpace d ↦
    ENNReal.ofReal (‖phasePos z‖ ^ qx * ‖phaseVel z‖ ^ qv * kineticKernelN β z))
    (ENNReal.measurable_ofReal.comp hmeas)]
  simp only [phasePos_phaseVec, phaseVel_phaseVec]
  have hprod_meas : Measurable (Function.uncurry
      (fun (x v : EuclideanSpace ℝ (Fin d)) ↦
        ENNReal.ofReal (‖x‖ ^ qx * ‖v‖ ^ qv * kineticKernelN β (phaseVec x v)))) :=
    ENNReal.measurable_ofReal.comp
      (((continuous_norm.rpow_const fun _ ↦ Or.inr hqx0).measurable.comp measurable_fst |>.mul
        ((continuous_norm.rpow_const fun _ ↦ Or.inr hqv0).measurable.comp measurable_snd)).mul
        ((measurable_kineticKernelN β).comp (Measurable.phaseVec measurable_fst measurable_snd)))
  change ∫⁻ x, ∫⁻ v, ENNReal.ofReal (‖x‖ ^ qx * ‖v‖ ^ qv * kineticKernelN β (phaseVec x v)) < ⊤
  rw [lintegral_lintegral_swap hprod_meas.aemeasurable]
  have hslice_le : ∀ v : EuclideanSpace ℝ (Fin d),
      (∫⁻ x : EuclideanSpace ℝ (Fin d),
        ENNReal.ofReal (‖x‖ ^ qx * ‖v‖ ^ qv * kineticKernelN β (phaseVec x v))) ≤
      ENNReal.ofReal C * ENNReal.ofReal (‖v‖ ^ qv * (1 + ‖v‖) ^ (-(β - qx))) := by
    intro v
    have hfac : (fun x : EuclideanSpace ℝ (Fin d) ↦
        ENNReal.ofReal (‖x‖ ^ qx * ‖v‖ ^ qv * kineticKernelN β (phaseVec x v))) =
        fun x ↦ ENNReal.ofReal (‖v‖ ^ qv) *
          ENNReal.ofReal (‖x‖ ^ qx * kineticKernelN β (phaseVec x v)) := by
      ext x; rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; ring
    have hslice_meas : Measurable (fun x : EuclideanSpace ℝ (Fin d) ↦
        ENNReal.ofReal (‖x‖ ^ qx * kineticKernelN β (phaseVec x v))) :=
      ENNReal.measurable_ofReal.comp (measurable_norm_rpow_mul_kineticKernelN β qx hqx0 v)
    rw [hfac, lintegral_const_mul _ hslice_meas]
    have hint_x := integrable_norm_rpow_mul_kineticKernelN hd hβ hqx0 hqx_lt v
    rw [← ofReal_integral_eq_lintegral_ofReal hint_x
      (ae_of_all _ fun x ↦ mul_nonneg (by positivity) (kineticKernelN_pos β _).le)]
    have hbound : ENNReal.ofReal (∫ x, ‖x‖ ^ qx * kineticKernelN β (phaseVec x v)) ≤
        ENNReal.ofReal (C * (1 + ‖v‖) ^ (qx - β)) :=
      ENNReal.ofReal_le_ofReal (hC v).2
    calc ENNReal.ofReal (‖v‖ ^ qv) *
          ENNReal.ofReal (∫ x, ‖x‖ ^ qx * kineticKernelN β (phaseVec x v))
        ≤ ENNReal.ofReal (‖v‖ ^ qv) * ENNReal.ofReal (C * (1 + ‖v‖) ^ (qx - β)) := by gcongr
      _ = ENNReal.ofReal C * ENNReal.ofReal (‖v‖ ^ qv * (1 + ‖v‖) ^ (-(β - qx))) := by
          rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
          congr 1; rw [show -(β - qx) = qx - β by ring]; ring
  have houter_meas : Measurable (fun v : EuclideanSpace ℝ (Fin d) ↦
      ENNReal.ofReal (‖v‖ ^ qv * (1 + ‖v‖) ^ (-(β - qx)))) :=
    ENNReal.measurable_ofReal.comp
      ((continuous_norm.rpow_const fun _ ↦ Or.inr hqv0).measurable.mul
        ((measurable_const.add continuous_norm.measurable).pow_const (-(β - qx))))
  calc ∫⁻ v : EuclideanSpace ℝ (Fin d), ∫⁻ x : EuclideanSpace ℝ (Fin d),
        ENNReal.ofReal (‖x‖ ^ qx * ‖v‖ ^ qv * kineticKernelN β (phaseVec x v))
      ≤ ∫⁻ v : EuclideanSpace ℝ (Fin d),
          ENNReal.ofReal C * ENNReal.ofReal (‖v‖ ^ qv * (1 + ‖v‖) ^ (-(β - qx))) :=
        lintegral_mono hslice_le
    _ = ENNReal.ofReal C * ∫⁻ v : EuclideanSpace ℝ (Fin d),
          ENNReal.ofReal (‖v‖ ^ qv * (1 + ‖v‖) ^ (-(β - qx))) :=
        lintegral_const_mul _ houter_meas
    _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hint_v.lintegral_lt_top

end Papers.arxiv_2410_18614
