module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Olivier Pironneau, "Numerical Simulation of
   Polarized Light and Temperature with a Refractive Interface", arXiv:2407.02108,
   https://arxiv.org/abs/2407.02108. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_02108.MonotoneFixedPoint

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.SpecificCodomains.Pi
import Mathlib.Tactic.FinCases

/-!
# Section 9.2 and Section 10 Joint Non-Vacuity Witnesses

Explicit non-vacuity and Section 10 physical-setup witnesses for the monotone operator and
fixed-point convergence theorems in `MonotoneConvergence.lean` and `MonotoneFixedPoint.lean`,
using standard Lean axioms:

1. `vrrteStep_monotoneConvergence_inhabited`: constructs a concrete stratified two-layer system
   with a genuine refractive discontinuity (`Y = 1`, `Z = 2`, `nMinus = 1`, `nPlus = 6 / 5`),
   positive absorption/scattering (`κ = 1 / 100`, `a_s = 1 / 2`, `β = 1 / 2`), positive Planck
   boundary inflows `I0 = IZ = rescaledPlanck ν 1 / 20`, and a nontrivial supersolution
   `(T_sup ≡ 2, I_sup ≡ rescaledPlanck ν 2 / 2)` satisfying **all** hypotheses of
   `vrrteIterate_increasing_converges` and `vrrteIterate_decreasing_converges` jointly.
2. `section10_vrrteStep_mono_witness`: instantiates `vrrteStep_nonneg` and `vrrteStep_mono` on
   the discontinuous Section 10 Case 3 ocean-atmosphere parameters (`ε = -0.3`,
   `ρ = stepDensity 10 (1 / 10) Y z`, `co2ModifiedKappa 0.5`, `paperScatteringAlbedo`,
   `case1Boundary`, `case2Boundary`).
-/

public section

namespace Papers.arxiv_2407_02108
noncomputable section

open Matrix MeasureTheory Filter
open scoped Topology Interval

/-! ### 1. Measurability and Branch Helpers for Concrete Witnesses -/

private lemma measurable_rescaledPlanck_const (T : ℝ) :
    Measurable fun ν ↦ rescaledPlanck ν T := by
  simp only [rescaledPlanck_def]
  by_cases hT : 0 < T
  · have heq : (fun ν ↦ if 0 < T ∧ 0 < ν then ν ^ 3 / (Real.exp (ν / T) - 1) else 0) =
        fun ν ↦ if 0 < ν then ν ^ 3 / (Real.exp (ν / T) - 1) else 0 := by
      ext ν; simp [hT]
    rw [heq]
    exact Measurable.ite measurableSet_Ioi (by fun_prop) measurable_const
  · simp [hT]

private lemma measurable_paperAbsorption2d :
    Measurable fun p : ℝ × ℝ ↦
      stepDensity 10 (1 / 10) 1 p.2 * co2ModifiedKappa 0.5 p.1 := by
  have hm1 : Measurable fun p : ℝ × ℝ ↦ stepDensity 10 (1 / 10) 1 p.2 := by
    simp only [stepDensity_def]
    exact Measurable.ite (measurableSet_le measurable_snd measurable_const)
      measurable_const measurable_const
  have hm2 : Measurable fun p : ℝ × ℝ ↦ co2ModifiedKappa 0.5 p.1 := by
    simp only [co2ModifiedKappa_def]
    exact Measurable.ite ((measurableSet_Icc.union measurableSet_Icc).preimage measurable_fst)
      measurable_const measurable_const
  exact hm1.mul hm2

private lemma measurable_paperScattering2d :
    Measurable fun p : ℝ × ℝ ↦
      paperScatteringAlbedo 0.7 0.3 0.4 0.8 0.6 1.5 p.2 p.1 := by
  simp only [paperScatteringAlbedo_def]
  have hm1 : Measurable fun p : ℝ × ℝ ↦
      if p.2 ∈ Set.Ioo (0.4 : ℝ) 0.8 then (0.7 : ℝ) else 0 :=
    Measurable.ite (measurableSet_Ioo.preimage measurable_snd) measurable_const measurable_const
  have hm2 : Measurable fun p : ℝ × ℝ ↦
      if (0.8 : ℝ) < p.2 ∧ p.1 ∈ Set.Ioo (0.6 : ℝ) 1.5 then
        (0.3 : ℝ) * (p.1 / 1.5) ^ 4 else 0 :=
    Measurable.ite ((measurableSet_lt measurable_const measurable_snd).inter
      (measurableSet_Ioo.preimage measurable_fst)) (by fun_prop) measurable_const
  exact hm1.add hm2

private lemma rescaledPlanck_one_le_half_two {ν : ℝ} (hν : 0 < ν) :
    rescaledPlanck ν 1 ≤ rescaledPlanck ν 2 / 2 := by
  rw [rescaledPlanck_apply, rescaledPlanck_apply]
  have h1 : (0 : ℝ) < 1 := one_pos
  have h2 : (0 : ℝ) < 2 := by norm_num
  simp only [h1, h2, hν, and_self, ↓reduceIte, div_one]
  have hexp_pos : 0 < Real.exp (ν / 2) - 1 :=
    sub_pos.mpr (Real.one_lt_exp_iff.mpr (by positivity))
  have hexp_ge : 2 ≤ Real.exp (ν / 2) + 1 := by
    linarith [Real.one_lt_exp_iff.mpr (by positivity : 0 < ν / 2)]
  have hfac : Real.exp ν - 1 = (Real.exp (ν / 2) - 1) * (Real.exp (ν / 2) + 1) := by
    have he : Real.exp ν = Real.exp (ν / 2) * Real.exp (ν / 2) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [he]; ring
  have hden_le : 2 * (Real.exp (ν / 2) - 1) ≤ Real.exp ν - 1 := by
    rw [hfac]; nlinarith [hexp_pos, hexp_ge]
  have hdiv : ν ^ 3 / (Real.exp ν - 1) ≤ ν ^ 3 / (2 * (Real.exp (ν / 2) - 1)) :=
    div_le_div_of_nonneg_left (pow_nonneg hν.le 3) (by positivity) hden_le
  exact hdiv.trans_eq (by field_simp)

private lemma integral_one_neg1_1 : ∫ _ in (-1 : ℝ)..1, (1 : ℝ) = 2 := by
  rw [intervalIntegral.integral_const, smul_eq_mul]; norm_num

private lemma integral_sq_neg1_1 : ∫ μ' in (-1 : ℝ)..1, μ' ^ 2 = 2 / 3 := by
  have hd : ∀ μ' ∈ Set.uIcc (-1 : ℝ) 1,
      HasDerivAt (fun x : ℝ ↦ x ^ 3 / 3) (μ' ^ 2) μ' := fun μ' _ ↦ by
    simpa using ((hasDerivAt_pow 3 μ').div_const 3).congr_deriv (by ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((continuous_pow 2).intervalIntegrable (-1) 1)]
  norm_num

private lemma witness_source_bounds {ν : ℝ} (_hν : 0 < ν) :
    let n : ℝ → ℝ := stepRefractiveIndex (1 / 5) 1
    let κ : ℝ → ℝ → ℝ := fun _ _ ↦ 1 / 100
    let a_s : ℝ → ℝ → ℝ := fun _ _ ↦ 1 / 2
    let β : ℝ → ℝ → ℝ := fun _ _ ↦ 1 / 2
    let T_sup : ℝ → ℝ := fun _ ↦ 2
    let I_sup : ℝ → ℝ → ℝ → Fin 2 → ℝ := fun ν _ _ _ ↦ rescaledPlanck ν 2 / 2
    let S := sourceFromState κ a_s β n T_sup I_sup ν
    (∀ y η j, 0 ≤ S y η j ∧ S y η j ≤ rescaledPlanck ν 2 / 200) ∧
      (∀ η, IntervalIntegrable (fun y ↦ S y η) volume 0 2) := by
  intro n κ a_s β T_sup I_sup S
  set B₂ : ℝ := rescaledPlanck ν 2
  have hB₂ : 0 ≤ B₂ := rescaledPlanck_nonneg ν 2
  have hi1 : IntervalIntegrable (fun _ : ℝ ↦ (1 : ℝ)) volume (-1) 1 := intervalIntegrable_const
  have hi2 : IntervalIntegrable (fun μ' : ℝ ↦ μ' ^ 2) volume (-1) 1 :=
    (continuous_pow 2).intervalIntegrable (-1) 1
  have hint_sq : ∫ μ' in (-1 : ℝ)..1, μ' ^ 2 = 2 / 3 := integral_sq_neg1_1
  have hint_one : ∫ _ in (-1 : ℝ)..1, (1 : ℝ) = 2 := integral_one_neg1_1
  have hJ1 (η : ℝ) : ∫ μ' in (-1 : ℝ)..1,
      ((2 * (1 - μ' ^ 2) * (1 - η ^ 2) + μ' ^ 2 * η ^ 2) * (B₂ / 2) +
        η ^ 2 * (B₂ / 2)) = (4 / 3 : ℝ) * B₂ := by
    have heq : (fun μ' : ℝ ↦
        ((2 * (1 - μ' ^ 2) * (1 - η ^ 2) + μ' ^ 2 * η ^ 2) * (B₂ / 2) + η ^ 2 * (B₂ / 2))) =
        fun μ' : ℝ ↦ ((2 - η ^ 2) * (B₂ / 2)) * 1 + ((3 * η ^ 2 - 2) * (B₂ / 2)) * μ' ^ 2 := by
      ext μ'; ring
    rw [heq, intervalIntegral.integral_add (hi1.const_mul _) (hi2.const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      hint_one, hint_sq]
    ring
  have hJ2 : ∫ _ in (-1 : ℝ)..1, (B₂ / 2 + B₂ / 2) = 2 * B₂ := by
    rw [intervalIntegral.integral_const, smul_eq_mul]; ring
  have hJ3 : ∫ μ' in (-1 : ℝ)..1, (μ' ^ 2 * (B₂ / 2) + B₂ / 2) = (4 / 3 : ℝ) * B₂ := by
    have heq : (fun μ' : ℝ ↦ μ' ^ 2 * (B₂ / 2) + B₂ / 2) =
        fun μ' : ℝ ↦ (B₂ / 2) * μ' ^ 2 + (B₂ / 2) * 1 := by ext μ'; ring
    rw [heq, intervalIntegral.integral_add (hi2.const_mul _) (hi1.const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      hint_sq, hint_one]
    ring
  have hS_eq (y η : ℝ) (j : Fin 2) :
      S y η j = (1 / 400 : ℝ) * B₂ + (1 / 400 : ℝ) * tildePlanck (n y) ν 2 := by
    fin_cases j <;> simp only [S, sourceFromState_apply, ilIrSource_apply, T_sup, I_sup,
      κ, a_s, β, scatteringCoeff_apply, absorptionCoeff_apply, Fin.reduceFinMk,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    · rw [hJ1 η, hJ2]; ring
    · rw [hJ3, hJ2]; ring
  have hn_ge1 (y : ℝ) : (1 : ℝ) ≤ n y := by
    dsimp [n]; rw [stepRefractiveIndex_apply]; split_ifs <;> norm_num
  have htb_bd (y : ℝ) : 0 ≤ tildePlanck (n y) ν 2 ∧ tildePlanck (n y) ν 2 ≤ B₂ := by
    rw [tildePlanck_apply]
    have hn2 : (1 : ℝ) ≤ (n y) ^ 2 := by nlinarith [hn_ge1 y]
    exact ⟨div_nonneg hB₂ (sq_nonneg _), div_le_self hB₂ hn2⟩
  refine ⟨fun y η j ↦ ?_, fun η ↦ ?_⟩
  · rw [hS_eq y η j]
    exact ⟨by linarith [(htb_bd y).1], by linarith [(htb_bd y).2]⟩
  · rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num : (0 : ℝ) ≤ 2)]
    have hm : ∀ j : Fin 2, Measurable fun y ↦ S y η j := fun j ↦ by
      have heq : (fun y ↦ S y η j) =
          fun y ↦ (1 / 400 : ℝ) * B₂ + (1 / 400 : ℝ) * (B₂ / (n y) ^ 2) := by
        ext y; rw [hS_eq y η j, tildePlanck_apply]
      rw [heq]
      have hnm : Measurable n := by
        dsimp [n]; simp only [stepRefractiveIndex_def]
        exact measurable_const.add (Measurable.ite
          (measurableSet_lt measurable_const measurable_id) measurable_const measurable_const)
      exact measurable_const.add (measurable_const.mul (measurable_const.div (hnm.pow_const 2)))
    refine integrable_pi_iff.mpr fun j ↦ IntegrableOn.of_bound measure_Ioc_lt_top
      (hm j).aestronglyMeasurable (B₂ / 200)
      (ae_restrict_of_forall_mem measurableSet_Ioc fun y _ ↦ ?_)
    rw [Real.norm_eq_abs, hS_eq y η j, abs_of_nonneg (by linarith [(htb_bd y).1])]
    linarith [(htb_bd y).2]

private lemma const_pcBranch_le {B V C : ℝ} {S : ℝ → ℝ → Fin 2 → ℝ} {I0 : ℝ → Fin 2 → ℝ}
    (left? : Bool) (_hB : 0 ≤ B) (_hV : 0 ≤ V) (_hV_le : V ≤ B / 2)
    {a b η : ℝ} (_ha : 0 ≤ a) (hab : a ≤ b) (hη : 0 < η)
    (hI0 : ∀ i, 0 ≤ I0 (if left? then -η else η) i ∧ I0 (if left? then -η else η) i ≤ V)
    (hS_int : IntervalIntegrable (fun y ↦ S y η) volume a b)
    (hS_bd : ∀ z' ∈ Set.Icc a b, ∀ i, 0 ≤ S z' η i ∧ S z' η i ≤ B / 200)
    (hC : Real.exp (-(b - a) / (100 * η)) * V +
      (B / 2) * (1 - Real.exp (-(b - a) / (100 * η))) ≤ C) (i : Fin 2) :
    (if left? then pcBranchBackward (fun _ ↦ 1 / 100) I0 S a b η i
      else pcBranchForward (fun _ ↦ 1 / 100) I0 S a b η i) ≤ C := by
  have heval_seg (p q : ℝ) : -∫ _ in p..q, (1 / 100 : ℝ) / η = -(q - p) / (100 * η) := by
    rw [intervalIntegral.integral_const, smul_eq_mul]; ring
  have hi : IntervalIntegrable (fun z' ↦ (Real.exp
      (-(if left? then ∫ y in a..z', (1 / 100 : ℝ) / η else ∫ y in z'..b, (1 / 100 : ℝ) / η)) •
        (if 0 < η then η⁻¹ • S z' η else 0))) volume a b := by
    have hcont : ContinuousOn (fun z' ↦ Real.exp (-(if left? then (z' - a) / (100 * η)
        else (b - z') / (100 * η)))) (Set.uIcc a b) := by
      cases left? <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> fun_prop
    refine ((hS_int.smul η⁻¹).continuousOn_smul hcont).congr_ae (ae_of_all _ fun z' ↦ ?_)
    cases left? <;> simp only [hη, ↓reduceIte, Bool.false_eq_true, heval_seg, neg_div] <;> rfl
  have hS_i : IntervalIntegrable (fun z' ↦ (Real.exp
      (-(if left? then ∫ y in a..z', (1 / 100 : ℝ) / η else ∫ y in z'..b, (1 / 100 : ℝ) / η)) •
        (if 0 < η then η⁻¹ • S z' η else 0)) i) volume a b :=
    intervalIntegrable_iff.mpr ((integrable_pi_iff.mp (intervalIntegrable_iff.mp hi)) i)
  have hint_dom : ∫ z' in a..b, (Real.exp (-(if left? then ∫ y in a..z', (1 / 100 : ℝ) / η
      else ∫ y in z'..b, (1 / 100 : ℝ) / η)) • (if 0 < η then η⁻¹ • S z' η else 0)) i ≤
      ∫ z' in a..b, Real.exp (-(if left? then z' - a else b - z') / (100 * η)) *
        η⁻¹ * (B / 200) := by
    refine intervalIntegral.integral_mono_on hab hS_i ?_ fun z' hz' ↦ ?_
    · have hc : Continuous fun z' ↦ Real.exp (-(if left? then z' - a else b - z') / (100 * η)) *
          η⁻¹ * (B / 200) := by
        cases left? <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> fun_prop
      exact hc.intervalIntegrable a b
    · simp only [hη, ↓reduceIte, Pi.smul_apply, smul_eq_mul]
      cases left?
      · simp only [Bool.false_eq_true, ↓reduceIte, intervalIntegral.integral_const, smul_eq_mul]
        have heq : -((b - z') * (1 / 100 / η)) = -(b - z') / (100 * η) := by ring
        rw [heq, mul_assoc]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (hS_bd z' hz' i).2 (inv_nonneg.mpr hη.le))
          (Real.exp_pos _).le
      · simp only [↓reduceIte, intervalIntegral.integral_const, smul_eq_mul]
        have heq : -((z' - a) * (1 / 100 / η)) = -(z' - a) / (100 * η) := by ring
        rw [heq, mul_assoc]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (hS_bd z' hz' i).2 (inv_nonneg.mpr hη.le))
          (Real.exp_pos _).le
  have hint_exact : ∫ z' in a..b, Real.exp (-(if left? then z' - a else b - z') / (100 * η)) *
      η⁻¹ * (B / 200) = (B / 2) * (1 - Real.exp (-(b - a) / (100 * η))) := by
    cases left?
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hc : Continuous fun z' ↦ Real.exp (-(b - z') / (100 * η)) * η⁻¹ * (B / 200) := by
        fun_prop
      have hd : ∀ z' ∈ Set.uIcc a b, HasDerivAt
          (fun t ↦ (B / 2) * Real.exp (-(b - t) / (100 * η)))
          (Real.exp (-(b - z') / (100 * η)) * η⁻¹ * (B / 200)) z' := fun z' _ ↦ by
        have hlin : HasDerivAt (fun t ↦ -(b - t) / (100 * η)) (1 / (100 * η)) z' := by
          simpa using (((hasDerivAt_id z').const_sub b).neg.div_const (100 * η)).congr_deriv
            (by ring)
        refine (hlin.exp.const_mul (B / 2)).congr_deriv ?_
        field_simp [hη.ne']; ring
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable a b)]
      simp only [sub_self, neg_zero, zero_div, Real.exp_zero, mul_one]; ring
    · simp only [↓reduceIte]
      have hc : Continuous fun z' ↦ Real.exp (-(z' - a) / (100 * η)) * η⁻¹ * (B / 200) := by
        fun_prop
      have hd : ∀ z' ∈ Set.uIcc a b, HasDerivAt
          (fun t ↦ -(B / 2) * Real.exp (-(t - a) / (100 * η)))
          (Real.exp (-(z' - a) / (100 * η)) * η⁻¹ * (B / 200)) z' := fun z' _ ↦ by
        have hlin : HasDerivAt (fun t ↦ -(t - a) / (100 * η)) (-1 / (100 * η)) z' := by
          simpa using (((hasDerivAt_id z').sub_const a).neg.div_const (100 * η)).congr_deriv
            (by ring)
        refine (hlin.exp.const_mul (-(B / 2))).congr_deriv ?_
        field_simp [hη.ne']; ring
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable a b)]
      simp only [sub_self, neg_zero, zero_div, Real.exp_zero, mul_one]; ring
  have hpi : (∫ z' in a..b, Real.exp (-(if left? then ∫ y in a..z', (1 / 100 : ℝ) / η
      else ∫ y in z'..b, (1 / 100 : ℝ) / η)) • (if 0 < η then η⁻¹ • S z' η else 0)) i =
      ∫ z' in a..b, (Real.exp (-(if left? then ∫ y in a..z', (1 / 100 : ℝ) / η
        else ∫ y in z'..b, (1 / 100 : ℝ) / η)) • (if 0 < η then η⁻¹ • S z' η else 0)) i := by
    let p := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) i
    exact (p.intervalIntegral_comp_comm hi).symm
  have hle_sum : Real.exp (-(b - a) / (100 * η)) * I0 (if left? then -η else η) i +
      ∫ z' in a..b, (Real.exp (-(if left? then ∫ y in a..z', (1 / 100 : ℝ) / η
        else ∫ y in z'..b, (1 / 100 : ℝ) / η)) • (if 0 < η then η⁻¹ • S z' η else 0)) i ≤ C := by
    have h1 :=
      mul_le_mul_of_nonneg_left (hI0 i).2 (Real.exp_pos (-(b - a) / (100 * η))).le
    have h2 := hint_dom.trans_eq hint_exact
    linarith
  cases left?
  · simp only [Bool.false_eq_true, ↓reduceIte, pcBranchForward_apply, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul] at hpi hle_sum ⊢
    rw [heval_seg a b, hpi]; exact hle_sum
  · simp only [↓reduceIte, pcBranchBackward_apply, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul] at hpi hle_sum ⊢
    rw [heval_seg a b, hpi]; exact hle_sum

private lemma witness_convex_comb_le_half {B : ℝ} {S : ℝ → ℝ → Fin 2 → ℝ} {I0 : ℝ → Fin 2 → ℝ}
    (left? : Bool) (hB : 0 ≤ B) {a b η : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hη : 0 < η)
    (hI0 : ∀ i, 0 ≤ I0 (if left? then -η else η) i ∧ I0 (if left? then -η else η) i ≤ B / 2)
    (hS_int : IntervalIntegrable (fun y ↦ S y η) volume a b)
    (hS_bd : ∀ z' ∈ Set.Icc a b, ∀ i, 0 ≤ S z' η i ∧ S z' η i ≤ B / 200) (i : Fin 2) :
    (if left? then pcBranchBackward (fun _ ↦ 1 / 100) I0 S a b η i
      else pcBranchForward (fun _ ↦ 1 / 100) I0 S a b η i) ≤ B / 2 := by
  refine const_pcBranch_le left? hB (by positivity) le_rfl ha hab hη hI0 hS_int hS_bd ?_ i
  have heq : Real.exp (-(b - a) / (100 * η)) * (B / 2) +
      (B / 2) * (1 - Real.exp (-(b - a) / (100 * η))) = B / 2 := by ring
  exact heq.le

private lemma witness_sharp_branch_le {B : ℝ} {S : ℝ → ℝ → Fin 2 → ℝ} {I0 : ℝ → Fin 2 → ℝ}
    (left? : Bool) (hB : 0 ≤ B) {a b η : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hba : b - a ≤ 1)
    (hη : 1 / 10 ≤ η)
    (hI0 : ∀ i, 0 ≤ I0 (if left? then -η else η) i ∧ I0 (if left? then -η else η) i ≤ B / 40)
    (hS_int : IntervalIntegrable (fun y ↦ S y η) volume a b)
    (hS_bd : ∀ z' ∈ Set.Icc a b, ∀ i, 0 ≤ S z' η i ∧ S z' η i ≤ B / 200) (i : Fin 2) :
    (if left? then pcBranchBackward (fun _ ↦ 1 / 100) I0 S a b η i
      else pcBranchForward (fun _ ↦ 1 / 100) I0 S a b η i) ≤ (3 / 40 : ℝ) * B := by
  have hη0 : 0 < η := by linarith
  refine const_pcBranch_le left? hB (by positivity) (by linarith) ha hab hη0 hI0 hS_int hS_bd ?_ i
  have hexp1 : Real.exp (-(b - a) / (100 * η)) ≤ 1 := by
    rw [Real.exp_le_one_iff]; exact div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
  have h1exp : 1 - Real.exp (-(b - a) / (100 * η)) ≤ 1 / 10 := by
    have hle : 1 - (b - a) / (100 * η) ≤ Real.exp (-(b - a) / (100 * η)) := by
      simpa only [neg_div, sub_eq_add_neg, add_comm] using
        Real.add_one_le_exp (-(b - a) / (100 * η))
    have hdiv : (b - a) / (100 * η) ≤ 1 / 10 := by
      rw [div_le_iff₀ (by positivity : 0 < 100 * η)]
      nlinarith
    linarith
  nlinarith

private noncomputable abbrev witnessIn (ν z μ : ℝ) : Fin 2 → ℝ :=
  nextIntensity 1 (6 / 5) 1 2 (fun _ _ ↦ 1 / 100) (fun _ _ ↦ 1 / 2) (fun _ _ ↦ 1 / 2)
    (stepRefractiveIndex (1 / 5) 1) (fun ν _ _ ↦ rescaledPlanck ν 1 / 20)
    (fun ν _ _ ↦ rescaledPlanck ν 1 / 20) (fun _ ↦ 2) (fun ν _ _ _ ↦ rescaledPlanck ν 2 / 2) ν z μ

private lemma witness_nextIntensity_bounds {ν z μ : ℝ}
    (hν : 0 < ν) (hz : z ∈ Set.Ioo (0 : ℝ) 1 ∪ Set.Ioo (1 : ℝ) 2)
    (hμ : μ ∈ Set.Icc (-1 : ℝ) 1) (i : Fin 2) :
    0 ≤ witnessIn ν z μ i ∧ witnessIn ν z μ i ≤ rescaledPlanck ν 2 / 2 ∧
      ((μ ∉ Set.Ioo (-1 / 10 : ℝ) (1 / 10) ∧ μ ∉ Set.Icc (0.55 : ℝ) 0.56) →
        witnessIn ν z μ i ≤ rescaledPlanck ν 2 / 8) := by
  let n : ℝ → ℝ := stepRefractiveIndex (1 / 5) 1
  let κ : ℝ → ℝ → ℝ := fun _ _ ↦ 1 / 100
  let a_s : ℝ → ℝ → ℝ := fun _ _ ↦ 1 / 2
  let β : ℝ → ℝ → ℝ := fun _ _ ↦ 1 / 2
  let I0 : ℝ → ℝ → Fin 2 → ℝ := fun ν _ _ ↦ rescaledPlanck ν 1 / 20
  let IZ : ℝ → ℝ → Fin 2 → ℝ := fun ν _ _ ↦ rescaledPlanck ν 1 / 20
  let T_sup : ℝ → ℝ := fun _ ↦ 2
  let I_sup : ℝ → ℝ → ℝ → Fin 2 → ℝ := fun ν _ _ _ ↦ rescaledPlanck ν 2 / 2
  set B₂ : ℝ := rescaledPlanck ν 2
  have hB₂ : 0 ≤ B₂ := rescaledPlanck_nonneg ν 2
  have hB₁_le : rescaledPlanck ν 1 / 20 ≤ B₂ / 40 := by
    linarith [rescaledPlanck_one_le_half_two hν]
  have hB₁_nn : 0 ≤ rescaledPlanck ν 1 / 20 := by
    exact div_nonneg (rescaledPlanck_nonneg ν 1) (by norm_num)
  have hB₁_half : rescaledPlanck ν 1 / 20 ≤ B₂ / 2 := by linarith
  obtain ⟨hS_bd, hS_int⟩ := witness_source_bounds hν
  have hn : (∀ y, y < 1 → n y = 1) ∧ (∀ y, 1 < y → n y = 6 / 5) :=
    ⟨fun y hy ↦ by
        dsimp [n]; rw [stepRefractiveIndex_apply, ite_eq_right (not_lt.mpr hy.le)]; norm_num,
     fun y hy ↦ by dsimp [n]; rw [stepRefractiveIndex_apply, ite_eq_left hy]; norm_num⟩
  have hκ_int : IntervalIntegrable (κ ν) volume 0 2 := intervalIntegrable_const
  have hS_int' : ∀ η, 0 < η → IntervalIntegrable
      (fun y ↦ sourceFromState κ a_s β n T_sup I_sup ν y η) volume 0 2 := fun η _ ↦ hS_int η
  have hS_bd_sub (a b : ℝ) (η : ℝ) (z' : ℝ) (_ : z' ∈ Set.Icc a b) (j : Fin 2) :
      0 ≤ sourceFromState κ a_s β n T_sup I_sup ν z' η j ∧
        sourceFromState κ a_s β n T_sup I_sup ν z' η j ≤ B₂ / 200 := hS_bd z' η j
  have hI0_le (η : ℝ) (j : Fin 2) : 0 ≤ I0 ν η j ∧ I0 ν η j ≤ B₂ / 40 :=
    ⟨hB₁_nn, hB₁_le⟩
  have hIZ_le (η : ℝ) (j : Fin 2) : 0 ≤ IZ ν (-η) j ∧ IZ ν (-η) j ≤ B₂ / 40 :=
    ⟨hB₁_nn, hB₁_le⟩
  have hI0_h (η : ℝ) (j : Fin 2) : 0 ≤ I0 ν η j ∧ I0 ν η j ≤ B₂ / 2 := ⟨hB₁_nn, hB₁_half⟩
  have hIZ_h (η : ℝ) (j : Fin 2) : 0 ≤ IZ ν (-η) j ∧ IZ ν (-η) j ≤ B₂ / 2 := ⟨hB₁_nn, hB₁_half⟩
  have hS_sub (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 2) (η : ℝ) :
      IntervalIntegrable (fun y ↦ sourceFromState κ a_s β n T_sup I_sup ν y η) volume a b :=
    (hS_int η).mono_set (by
      rw [Set.uIcc_of_le hab, Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 2)]
      exact Set.Icc_subset_Icc ha hb)
  have hIn_nn : 0 ≤ witnessIn ν z μ i := by
    by_cases hμ0 : μ = 0
    · subst hμ0
      simp [witnessIn, nextIntensity_apply, gensolCombined_apply]
    · simp only [witnessIn, nextIntensity_apply, hν, hz, hμ, and_self, ↓reduceIte]
      refine gensolCombined_fresnelJumpIlIr_nonneg (by norm_num) (by norm_num) hz
        (by norm_num) (by norm_num) hn hκ_int hS_int' (fun _ _ _ ↦ hB₁_nn)
        (fun _ _ _ ↦ hB₁_nn) (fun z' _ η _ j ↦ (hS_bd z' η j).1) hμ i
  have hfres_comb : ∀ {r η C : ℝ} {v w : Fin 2 → ℝ}, 0 < r → 0 < η → η ≤ 1 →
      (∀ j, 0 ≤ v j ∧ v j ≤ C) → (∀ j, 0 ≤ w j ∧ w j ≤ C) →
      ∀ j, 0 ≤ (fresnelXDiag r η *ᵥ v + fresnelYDiag r η *ᵥ w) j ∧
        (fresnelXDiag r η *ᵥ v + fresnelYDiag r η *ᵥ w) j ≤ C := by
    intro r η C v w hr hη0 hη1 hv hw j
    have hXnn := fresnelXDiag_entry_nonneg hr hη0 hη1 j j
    have hYnn := fresnelYDiag_entry_nonneg hr hη0 hη1 j j
    have hbal := fresnelDiag_energy_balance hr hη0 j
    have hm : (fresnelXDiag r η *ᵥ v + fresnelYDiag r η *ᵥ w) j =
        fresnelXDiag r η j j * v j + fresnelYDiag r η j j * w j := by
      fin_cases j <;> simp [Matrix.mulVec, dotProduct]
    rw [hm]
    refine ⟨add_nonneg (mul_nonneg hXnn (hv j).1) (mul_nonneg hYnn (hw j).1), ?_⟩
    calc fresnelXDiag r η j j * v j + fresnelYDiag r η j j * w j
        ≤ fresnelXDiag r η j j * C + fresnelYDiag r η j j * C := by
          gcongr; exacts [(hv j).2, (hw j).2]
      _ = C := by linear_combination C * hbal
  have hpc_fwd_zero : ∀ j, 0 ≤ pcBranchForward (fun _ ↦ 1 / 100) (I0 ν)
      (sourceFromState κ a_s β n T_sup I_sup ν) 0 1 0 j ∧
      pcBranchForward (fun _ ↦ 1 / 100) (I0 ν)
        (sourceFromState κ a_s β n T_sup I_sup ν) 0 1 0 j ≤ B₂ / 2 := fun j ↦ by
    rw [pcBranchForward_apply]; simp only [div_zero, intervalIntegral.integral_zero,
      neg_zero, Real.exp_zero, one_smul, lt_irrefl, ↓reduceIte, smul_zero,
      intervalIntegral.integral_zero, add_zero]
    exact hI0_h 0 j
  have hnested_le : ∀ (left? : Bool) {a b η : ℝ} {J : ℝ → Fin 2 → ℝ},
      0 ≤ a → a ≤ b → b - a ≤ 1 → 1 / 10 ≤ η →
      (∀ j, 0 ≤ J (if left? then -η else η) j ∧ J (if left? then -η else η) j ≤ (3 / 40 : ℝ) * B₂) →
      IntervalIntegrable (fun y ↦ sourceFromState κ a_s β n T_sup I_sup ν y η) volume a b →
      (if left? then pcBranchBackward (fun _ ↦ 1 / 100) J
          (sourceFromState κ a_s β n T_sup I_sup ν) a b η i
        else pcBranchForward (fun _ ↦ 1 / 100) J
          (sourceFromState κ a_s β n T_sup I_sup ν) a b η i) ≤ B₂ / 8 := by
    intro left? a b η J ha hab hba hη hJ hSint
    have hη0 : 0 < η := by linarith
    refine const_pcBranch_le left? hB₂ (by positivity) (by linarith) ha hab hη0 hJ hSint
      (hS_bd_sub a b η) ?_ i
    have hexp1 : Real.exp (-(b - a) / (100 * η)) ≤ 1 := by
      rw [Real.exp_le_one_iff]; exact div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
    have h1exp : 1 - Real.exp (-(b - a) / (100 * η)) ≤ 1 / 10 := by
      have hle : 1 - (b - a) / (100 * η) ≤ Real.exp (-(b - a) / (100 * η)) := by
        simpa only [neg_div, sub_eq_add_neg, add_comm] using
          Real.add_one_le_exp (-(b - a) / (100 * η))
      have hdiv : (b - a) / (100 * η) ≤ 1 / 10 := by
        rw [div_le_iff₀ (by positivity : 0 < 100 * η)]; nlinarith
      linarith
    nlinarith
  refine ⟨hIn_nn, ?_, ?_⟩
  · by_cases hμ0 : μ = 0
    · subst hμ0
      simp only [witnessIn, nextIntensity_apply, hν, hz, hμ, and_self, ↓reduceIte,
        gensolCombined_apply, lt_irrefl, ↓reduceIte, Pi.zero_apply]
      exact div_nonneg hB₂ (by norm_num)
    · have hc := gensolCombined_fresnelJumpIlIr_cancelled (I0 := I0 ν) (IZ := IZ ν)
        (S := sourceFromState κ a_s β n T_sup I_sup ν) (by norm_num) (by norm_num) hz
        (by norm_num) (by norm_num) hn hκ_int hS_int' hμ0
      dsimp only [κ] at hc
      simp only [witnessIn, nextIntensity_apply, hν, hz, hμ, and_self, ↓reduceIte]
      rcases hz with hzlt | hzgt
      · rcases lt_or_gt_of_ne hμ0 with hneg | hpos
        · simp only [hzlt.2, not_lt.mpr hneg.le, ↓reduceIte] at hc
          rw [hc]
          have hη : 0 < -μ := neg_pos.mpr hneg
          have hη1 : -μ ≤ 1 := by linarith [hμ.1]
          have hsn_pos : 0 < snellCos (1 / (6 / 5 : ℝ)) (-μ) := by
            rw [snellCos_apply, Real.sqrt_pos]; nlinarith [hμ.1, hneg]
          have hpf : ∀ j, 0 ≤ pcBranchForward (fun _ ↦ 1 / 100) (I0 ν)
              (sourceFromState κ a_s β n T_sup I_sup ν) 0 1 (-μ) j ∧
              pcBranchForward (fun _ ↦ 1 / 100) (I0 ν)
                (sourceFromState κ a_s β n T_sup I_sup ν) 0 1 (-μ) j ≤ B₂ / 2 := fun j ↦
            ⟨pcBranchForward_nonneg zero_le_one (fun _ ↦ hB₁_nn)
                (fun _ z' hz' k ↦ (hS_bd_sub 0 1 (-μ) z' hz' k).1) j,
              witness_convex_comb_le_half false hB₂ le_rfl (by norm_num) hη (hI0_h (-μ))
                (hS_sub 0 1 le_rfl (by norm_num) (by norm_num) (-μ)) (hS_bd_sub 0 1 (-μ)) j⟩
          have hpb : ∀ j, 0 ≤ pcBranchBackward (fun _ ↦ 1 / 100) (IZ ν)
              (sourceFromState κ a_s β n T_sup I_sup ν) 1 2 (snellCos (1 / (6 / 5)) (-μ)) j ∧
              pcBranchBackward (fun _ ↦ 1 / 100) (IZ ν)
                (sourceFromState κ a_s β n T_sup I_sup ν) 1 2 (snellCos (1 / (6 / 5)) (-μ)) j ≤
                B₂ / 2 := fun j ↦
            ⟨pcBranchBackward_nonneg (by norm_num) (fun _ ↦ hB₁_nn)
                (fun _ z' hz' k ↦ (hS_bd_sub 1 2 _ z' hz' k).1) j,
              witness_convex_comb_le_half true hB₂ (by norm_num) (by norm_num) hsn_pos
                (hIZ_h (snellCos (1 / (6 / 5)) (-μ)))
                (hS_sub 1 2 (by norm_num) (by norm_num) (by norm_num) _) (hS_bd_sub 1 2 _) j⟩
          set V := fresnelXDiag (1 / (6 / 5 : ℝ)) (-μ) *ᵥ
              pcBranchForward (fun _ ↦ 1 / 100) (I0 ν)
                (sourceFromState κ a_s β n T_sup I_sup ν) 0 1 (-μ) +
            fresnelYDiag (1 / (6 / 5 : ℝ)) (-μ) *ᵥ
              pcBranchBackward (fun _ ↦ 1 / 100) (IZ ν)
                (sourceFromState κ a_s β n T_sup I_sup ν) 1 2 (snellCos (1 / (6 / 5)) (-μ))
          have hV : ∀ j, 0 ≤ V j ∧ V j ≤ B₂ / 2 :=
            hfres_comb (by norm_num) hη hη1 hpf hpb
          have houter := witness_convex_comb_le_half true hB₂ hzlt.1.le hzlt.2.le hη
            (I0 := fun _ ↦ V) hV
            (hS_sub z 1 hzlt.1.le hzlt.2.le (by norm_num) (-μ)) (hS_bd_sub z 1 (-μ)) i
          simpa only [pcBranchBackward_apply, ↓reduceIte, hη] using houter
        · simp only [hzlt.2, hpos, ↓reduceIte] at hc
          rw [hc]
          exact witness_convex_comb_le_half false hB₂ le_rfl hzlt.1.le hpos (hI0_h μ)
            (hS_sub 0 z le_rfl hzlt.1.le (hzlt.2.le.trans (by norm_num : (1 : ℝ) ≤ 2)) μ)
            (hS_bd_sub 0 z μ) i
      · rcases lt_or_gt_of_ne hμ0 with hneg | hpos
        · simp only [not_lt.mpr hzgt.1.le, not_lt.mpr hneg.le, ↓reduceIte] at hc
          rw [hc]
          exact witness_convex_comb_le_half true hB₂ (by linarith [hzgt.1]) hzgt.2.le
            (neg_pos.mpr hneg) (hIZ_h (-μ))
            (hS_sub z 2 (by linarith [hzgt.1]) hzgt.2.le le_rfl (-μ)) (hS_bd_sub z 2 (-μ)) i
        · simp only [not_lt.mpr hzgt.1.le, hpos, ↓reduceIte] at hc
          rw [hc]
          have hpb : ∀ j, 0 ≤ pcBranchBackward (fun _ ↦ 1 / 100) (IZ ν)
              (sourceFromState κ a_s β n T_sup I_sup ν) 1 2 μ j ∧
              pcBranchBackward (fun _ ↦ 1 / 100) (IZ ν)
                (sourceFromState κ a_s β n T_sup I_sup ν) 1 2 μ j ≤ B₂ / 2 := fun j ↦
            ⟨pcBranchBackward_nonneg (by norm_num) (fun _ ↦ hB₁_nn)
                (fun _ z' hz' k ↦ (hS_bd_sub 1 2 μ z' hz' k).1) j,
              witness_convex_comb_le_half true hB₂ (by norm_num) (by norm_num) hpos (hIZ_h μ)
                (hS_sub 1 2 (by norm_num) (by norm_num) (by norm_num) μ) (hS_bd_sub 1 2 μ) j⟩
          have hV : ∀ j, 0 ≤ (fresnelXDiag ((6 / 5 : ℝ) / 1) μ *ᵥ
              pcBranchBackward (fun _ ↦ 1 / 100) (IZ ν)
                (sourceFromState κ a_s β n T_sup I_sup ν) 1 2 μ +
              fresnelYDiag ((6 / 5 : ℝ) / 1) μ *ᵥ
              pcBranchForward (fun _ ↦ 1 / 100) (I0 ν)
                (sourceFromState κ a_s β n T_sup I_sup ν) 0 1
                (snellCos ((6 / 5 : ℝ) / 1) μ)) j ∧
              (fresnelXDiag ((6 / 5 : ℝ) / 1) μ *ᵥ
              pcBranchBackward (fun _ ↦ 1 / 100) (IZ ν)
                (sourceFromState κ a_s β n T_sup I_sup ν) 1 2 μ +
              fresnelYDiag ((6 / 5 : ℝ) / 1) μ *ᵥ
              pcBranchForward (fun _ ↦ 1 / 100) (I0 ν)
                (sourceFromState κ a_s β n T_sup I_sup ν) 0 1
                (snellCos ((6 / 5 : ℝ) / 1) μ)) j ≤ B₂ / 2 := by
            by_cases hlt : μ < criticalCos (6 / 5)
            · obtain ⟨hX, hY⟩ := fresnelDiag_of_totalReflection (by norm_num : (1 : ℝ) < 6 / 5) hlt
              intro j; simp only [div_one, hX, hY, Matrix.one_mulVec, Matrix.zero_mulVec, add_zero]
              exact hpb j
            · have hge := not_lt.mp hlt
              have hpf : ∀ j, 0 ≤ pcBranchForward (fun _ ↦ 1 / 100) (I0 ν)
                  (sourceFromState κ a_s β n T_sup I_sup ν) 0 1 (snellCos (6 / 5) μ) j ∧
                  pcBranchForward (fun _ ↦ 1 / 100) (I0 ν)
                    (sourceFromState κ a_s β n T_sup I_sup ν) 0 1 (snellCos (6 / 5) μ) j ≤
                    B₂ / 2 := by
                rcases eq_or_lt_of_le hge with heq | hgt
                · have hsn0 : snellCos (6 / 5) μ = 0 := by
                    rw [← heq, snellCos_apply, criticalCos_apply,
                      Real.sq_sqrt (by norm_num : 0 ≤ 1 - 1 / (6 / 5 : ℝ) ^ 2)]
                    norm_num
                  simpa only [hsn0] using hpc_fwd_zero
                · have hsn_pos : 0 < snellCos (6 / 5) μ := by
                    rw [snellCos_apply, Real.sqrt_pos]
                    have hc0 : 0 ≤ criticalCos (6 / 5) := by
                      rw [criticalCos_apply]; exact Real.sqrt_nonneg _
                    have hsq : (criticalCos (6 / 5)) ^ 2 < μ ^ 2 := by nlinarith
                    rw [criticalCos_sq (by norm_num)] at hsq
                    nlinarith
                  intro j
                  exact ⟨pcBranchForward_nonneg zero_le_one (fun _ ↦ hB₁_nn)
                      (fun _ z' hz' k ↦ (hS_bd_sub 0 1 _ z' hz' k).1) j,
                    witness_convex_comb_le_half false hB₂ le_rfl (by norm_num) hsn_pos
                      (hI0_h _) (hS_sub 0 1 le_rfl (by norm_num) (by norm_num) _)
                      (hS_bd_sub 0 1 _) j⟩
              simpa only [div_one] using
                hfres_comb (by norm_num : (0 : ℝ) < 6 / 5) hpos hμ.2 hpb hpf
          set V := fresnelXDiag ((6 / 5 : ℝ) / 1) μ *ᵥ
              pcBranchBackward (fun _ ↦ 1 / 100) (IZ ν)
                (sourceFromState κ a_s β n T_sup I_sup ν) 1 2 μ +
            fresnelYDiag ((6 / 5 : ℝ) / 1) μ *ᵥ
              pcBranchForward (fun _ ↦ 1 / 100) (I0 ν)
                (sourceFromState κ a_s β n T_sup I_sup ν) 0 1 (snellCos ((6 / 5 : ℝ) / 1) μ)
          have houter := witness_convex_comb_le_half false hB₂ (by norm_num) hzgt.1.le hpos
            (I0 := fun _ ↦ V) hV (hS_sub 1 z (by norm_num) hzgt.1.le hzgt.2.le μ)
            (hS_bd_sub 1 z μ) i
          simpa only [pcBranchForward_apply, Bool.false_eq_true, ↓reduceIte, hpos] using houter
  · rintro ⟨hnotIoo, hnotIcc⟩
    by_cases hμ0 : μ = 0
    · subst hμ0; exfalso; exact hnotIoo (by norm_num)
    have hc := gensolCombined_fresnelJumpIlIr_cancelled (I0 := I0 ν) (IZ := IZ ν)
      (S := sourceFromState κ a_s β n T_sup I_sup ν) (by norm_num) (by norm_num) hz
      (by norm_num) (by norm_num) hn hκ_int hS_int' hμ0
    dsimp only [κ] at hc
    simp only [witnessIn, nextIntensity_apply, hν, hz, hμ, and_self, ↓reduceIte]
    rcases hz with hzlt | hzgt
    · rcases lt_or_gt_of_ne hμ0 with hneg | hpos
      · simp only [hzlt.2, not_lt.mpr hneg.le, ↓reduceIte] at hc
        rw [hc]
        have hη : 1 / 10 ≤ -μ := by
          rw [Set.mem_Ioo, not_and_or, not_lt] at hnotIoo
          rcases hnotIoo with hle | hge <;> linarith
        have hη1 : -μ ≤ 1 := by linarith [hμ.1]
        have hsn_ge : 1 / 10 ≤ snellCos (1 / (6 / 5 : ℝ)) (-μ) := by
          rw [snellCos_apply]; apply Real.le_sqrt_of_sq_le; nlinarith [hμ.1, hneg]
        have hpf : ∀ j, 0 ≤ pcBranchForward (fun _ ↦ 1 / 100) (I0 ν)
            (sourceFromState κ a_s β n T_sup I_sup ν) 0 1 (-μ) j ∧
            pcBranchForward (fun _ ↦ 1 / 100) (I0 ν)
              (sourceFromState κ a_s β n T_sup I_sup ν) 0 1 (-μ) j ≤ (3 / 40 : ℝ) * B₂ := fun j ↦
          ⟨pcBranchForward_nonneg zero_le_one (fun _ ↦ hB₁_nn)
              (fun _ z' hz' k ↦ (hS_bd_sub 0 1 (-μ) z' hz' k).1) j,
            witness_sharp_branch_le false hB₂ le_rfl (by norm_num) (by norm_num) hη (hI0_le (-μ))
              (hS_sub 0 1 le_rfl (by norm_num) (by norm_num) (-μ)) (hS_bd_sub 0 1 (-μ)) j⟩
        have hpb : ∀ j, 0 ≤ pcBranchBackward (fun _ ↦ 1 / 100) (IZ ν)
            (sourceFromState κ a_s β n T_sup I_sup ν) 1 2 (snellCos (1 / (6 / 5)) (-μ)) j ∧
            pcBranchBackward (fun _ ↦ 1 / 100) (IZ ν)
              (sourceFromState κ a_s β n T_sup I_sup ν) 1 2 (snellCos (1 / (6 / 5)) (-μ)) j ≤
              (3 / 40 : ℝ) * B₂ := fun j ↦
          ⟨pcBranchBackward_nonneg (by norm_num) (fun _ ↦ hB₁_nn)
              (fun _ z' hz' k ↦ (hS_bd_sub 1 2 _ z' hz' k).1) j,
            witness_sharp_branch_le true hB₂ (by norm_num) (by norm_num) (by norm_num) hsn_ge
              (hIZ_le _) (hS_sub 1 2 (by norm_num) (by norm_num) (by norm_num) _)
              (hS_bd_sub 1 2 _) j⟩
        set V := fresnelXDiag (1 / (6 / 5 : ℝ)) (-μ) *ᵥ
            pcBranchForward (fun _ ↦ 1 / 100) (I0 ν)
              (sourceFromState κ a_s β n T_sup I_sup ν) 0 1 (-μ) +
          fresnelYDiag (1 / (6 / 5 : ℝ)) (-μ) *ᵥ
            pcBranchBackward (fun _ ↦ 1 / 100) (IZ ν)
              (sourceFromState κ a_s β n T_sup I_sup ν) 1 2 (snellCos (1 / (6 / 5)) (-μ))
        have hV : ∀ j, 0 ≤ V j ∧ V j ≤ (3 / 40 : ℝ) * B₂ :=
          hfres_comb (by norm_num) (by linarith) hη1 hpf hpb
        have houter := hnested_le true hzlt.1.le hzlt.2.le (by linarith [hzlt.1]) hη
          (J := fun _ ↦ V) (fun _ ↦ hV _) (hS_sub z 1 hzlt.1.le hzlt.2.le (by norm_num) (-μ))
        simpa only [pcBranchBackward_apply, ↓reduceIte, show 0 < -μ by linarith] using houter
      · simp only [hzlt.2, hpos, ↓reduceIte] at hc
        rw [hc]
        have hη : 1 / 10 ≤ μ := by
          rw [Set.mem_Ioo, not_and_or, not_lt] at hnotIoo
          rcases hnotIoo with hle | hge <;> linarith
        exact (witness_sharp_branch_le false hB₂ le_rfl hzlt.1.le (by linarith [hzlt.2]) hη
          (hI0_le μ)
          (hS_sub 0 z le_rfl hzlt.1.le (hzlt.2.le.trans (by norm_num : (1 : ℝ) ≤ 2)) μ)
          (hS_bd_sub 0 z μ) i).trans (by linarith)
    · rcases lt_or_gt_of_ne hμ0 with hneg | hpos
      · simp only [not_lt.mpr hzgt.1.le, not_lt.mpr hneg.le, ↓reduceIte] at hc
        rw [hc]
        have hη : 1 / 10 ≤ -μ := by
          rw [Set.mem_Ioo, not_and_or, not_lt] at hnotIoo
          rcases hnotIoo with hle | hge <;> linarith
        exact (witness_sharp_branch_le true hB₂ (by linarith [hzgt.1]) hzgt.2.le
          (by linarith [hzgt.1, hzgt.2]) hη (hIZ_le (-μ))
          (hS_sub z 2 (by linarith [hzgt.1]) hzgt.2.le le_rfl (-μ))
          (hS_bd_sub z 2 (-μ)) i).trans (by linarith)
      · simp only [not_lt.mpr hzgt.1.le, hpos, ↓reduceIte] at hc
        rw [hc]
        have hη : 1 / 10 ≤ μ := by
          rw [Set.mem_Ioo, not_and_or, not_lt] at hnotIoo
          rcases hnotIoo with hle | hge <;> linarith
        have hpb : ∀ j, 0 ≤ pcBranchBackward (fun _ ↦ 1 / 100) (IZ ν)
            (sourceFromState κ a_s β n T_sup I_sup ν) 1 2 μ j ∧
            pcBranchBackward (fun _ ↦ 1 / 100) (IZ ν)
              (sourceFromState κ a_s β n T_sup I_sup ν) 1 2 μ j ≤ (3 / 40 : ℝ) * B₂ := fun j ↦
          ⟨pcBranchBackward_nonneg (by norm_num) (fun _ ↦ hB₁_nn)
              (fun _ z' hz' k ↦ (hS_bd_sub 1 2 μ z' hz' k).1) j,
            witness_sharp_branch_le true hB₂ (by norm_num) (by norm_num) (by norm_num) hη
              (hIZ_le μ) (hS_sub 1 2 (by norm_num) (by norm_num) (by norm_num) μ)
              (hS_bd_sub 1 2 μ) j⟩
        have hV : ∀ j, 0 ≤ (fresnelXDiag ((6 / 5 : ℝ) / 1) μ *ᵥ
            pcBranchBackward (fun _ ↦ 1 / 100) (IZ ν)
              (sourceFromState κ a_s β n T_sup I_sup ν) 1 2 μ +
            fresnelYDiag ((6 / 5 : ℝ) / 1) μ *ᵥ
            pcBranchForward (fun _ ↦ 1 / 100) (I0 ν)
              (sourceFromState κ a_s β n T_sup I_sup ν) 0 1
              (snellCos ((6 / 5 : ℝ) / 1) μ)) j ∧
            (fresnelXDiag ((6 / 5 : ℝ) / 1) μ *ᵥ
            pcBranchBackward (fun _ ↦ 1 / 100) (IZ ν)
              (sourceFromState κ a_s β n T_sup I_sup ν) 1 2 μ +
            fresnelYDiag ((6 / 5 : ℝ) / 1) μ *ᵥ
            pcBranchForward (fun _ ↦ 1 / 100) (I0 ν)
              (sourceFromState κ a_s β n T_sup I_sup ν) 0 1
              (snellCos ((6 / 5 : ℝ) / 1) μ)) j ≤ (3 / 40 : ℝ) * B₂ := by
          rw [Set.mem_Icc, not_and_or, not_le] at hnotIcc
          rcases hnotIcc with hlt55 | hgt56
          · have hcrit_lt : μ < criticalCos (6 / 5) :=
              hlt55.trans (by rw [criticalCos_apply, Real.lt_sqrt (by norm_num)]; norm_num)
            obtain ⟨hX, hY⟩ :=
              fresnelDiag_of_totalReflection (by norm_num : (1 : ℝ) < 6 / 5) hcrit_lt
            intro j; simp only [div_one, hX, hY, Matrix.one_mulVec, Matrix.zero_mulVec, add_zero]
            exact hpb j
          · have hsn_ge : 1 / 10 ≤ snellCos (6 / 5) μ := by
              rw [snellCos_apply]; apply Real.le_sqrt_of_sq_le
              have hsq : (0.56 : ℝ) ^ 2 ≤ μ ^ 2 := by nlinarith
              nlinarith
            have hpf : ∀ j, 0 ≤ pcBranchForward (fun _ ↦ 1 / 100) (I0 ν)
                (sourceFromState κ a_s β n T_sup I_sup ν) 0 1 (snellCos (6 / 5) μ) j ∧
                pcBranchForward (fun _ ↦ 1 / 100) (I0 ν)
                  (sourceFromState κ a_s β n T_sup I_sup ν) 0 1 (snellCos (6 / 5) μ) j ≤
                  (3 / 40 : ℝ) * B₂ := fun j ↦
              ⟨pcBranchForward_nonneg zero_le_one (fun _ ↦ hB₁_nn)
                  (fun _ z' hz' k ↦ (hS_bd_sub 0 1 _ z' hz' k).1) j,
                witness_sharp_branch_le false hB₂ le_rfl (by norm_num) (by norm_num) hsn_ge
                  (hI0_le _) (hS_sub 0 1 le_rfl (by norm_num) (by norm_num) _)
                  (hS_bd_sub 0 1 _) j⟩
            simpa only [div_one] using
              hfres_comb (by norm_num : (0 : ℝ) < 6 / 5) hpos hμ.2 hpb hpf
        set V := fresnelXDiag ((6 / 5 : ℝ) / 1) μ *ᵥ
            pcBranchBackward (fun _ ↦ 1 / 100) (IZ ν)
              (sourceFromState κ a_s β n T_sup I_sup ν) 1 2 μ +
          fresnelYDiag ((6 / 5 : ℝ) / 1) μ *ᵥ
            pcBranchForward (fun _ ↦ 1 / 100) (I0 ν)
              (sourceFromState κ a_s β n T_sup I_sup ν) 0 1 (snellCos ((6 / 5 : ℝ) / 1) μ)
        have houter := hnested_le false (by norm_num) hzgt.1.le (by linarith [hzgt.2]) hη
          (J := fun _ ↦ V) (fun _ ↦ hV _)
          (hS_sub 1 z (by norm_num) hzgt.1.le hzgt.2.le μ)
        simpa only [pcBranchForward_apply, Bool.false_eq_true, ↓reduceIte, hpos] using houter

private lemma measurable_witnessIn :
    Measurable fun p : ℝ × ℝ × ℝ ↦ witnessIn p.1 p.2.1 p.2.2 := by
  have hn_m : (∀ y, y < 1 → stepRefractiveIndex (1 / 5) 1 y = 1) ∧
      (∀ y, 1 < y → stepRefractiveIndex (1 / 5) 1 y = 6 / 5) :=
    ⟨fun y hy ↦ by rw [stepRefractiveIndex_apply, ite_eq_right (not_lt.mpr hy.le)]; norm_num,
     fun y hy ↦ by rw [stepRefractiveIndex_apply, ite_eq_left hy]; norm_num⟩
  have hI0_m : ∀ _ : Fin 2, Measurable (fun p : ℝ × ℝ ↦ rescaledPlanck p.1 1 / 20) := fun _ ↦
    (measurable_rescaledPlanck_const 1).comp measurable_fst |>.div_const 20
  have hIsup_m : Measurable (fun p : ℝ × ℝ × ℝ ↦ fun _ : Fin 2 ↦ rescaledPlanck p.1 2 / 2) :=
    measurable_pi_iff.mpr fun _ ↦
      (measurable_rescaledPlanck_const 2).comp measurable_fst |>.div_const 2
  exact measurable_nextIntensity (by norm_num : (0 : ℝ) < 1) (by norm_num : (1 : ℝ) < 2) hn_m
    measurable_const measurable_const measurable_const hI0_m hI0_m measurable_const hIsup_m

private lemma witnessIn_halfMoment_nonneg {ν z : ℝ} (hν : 0 < ν)
    (hz : z ∈ Set.Ioo (0 : ℝ) 1 ∪ Set.Ioo (1 : ℝ) 2) :
    IntervalIntegrable (witnessIn ν z) volume (-1) 1 ∧
      0 ≤ halfMoment (witnessIn ν z) 0 0 + halfMoment (witnessIn ν z) 0 1 := by
  have hcomp (j : Fin 2) : IntervalIntegrable (fun μ' ↦ witnessIn ν z μ' j) volume (-1) 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
    have hjm : Measurable fun μ' ↦ witnessIn ν z μ' j :=
      (measurable_pi_apply j).comp
        (measurable_witnessIn.comp
          (measurable_const.prodMk (measurable_const.prodMk measurable_id)))
    refine IntegrableOn.of_bound measure_Ioc_lt_top hjm.aestronglyMeasurable
      (rescaledPlanck ν 2 / 2) (ae_restrict_of_forall_mem measurableSet_Ioc fun μ' hμ' ↦ ?_)
    have hb := witness_nextIntensity_bounds hν hz ⟨hμ'.1.le, hμ'.2⟩ j
    rw [Real.norm_eq_abs, abs_of_nonneg hb.1]; exact hb.2.1
  have hInt : IntervalIntegrable (witnessIn ν z) volume (-1) 1 :=
    intervalIntegrable_iff.mpr <| integrable_pi_iff.mpr fun j ↦ intervalIntegrable_iff.mp (hcomp j)
  have hnn (μ' : ℝ) (hμ' : μ' ∈ Set.Icc (-1 : ℝ) 1) (j : Fin 2) : 0 ≤ witnessIn ν z μ' j :=
    (witness_nextIntensity_bounds hν hz hμ' j).1
  exact ⟨hInt, add_nonneg (halfMoment_nonneg ⟨0, rfl⟩ hnn 0)
    (halfMoment_nonneg ⟨0, rfl⟩ hnn 1)⟩

private lemma witness_halfMoment_bound {ν z : ℝ} (hν : 0 < ν)
    (hz : z ∈ Set.Ioo (0 : ℝ) 1 ∪ Set.Ioo (1 : ℝ) 2) :
    halfMoment (witnessIn ν z) 0 0 + halfMoment (witnessIn ν z) 0 1 ≤
      (263 / 800 : ℝ) * rescaledPlanck ν 2 := by
  set B₂ : ℝ := rescaledPlanck ν 2
  have hB₂ : 0 ≤ B₂ := rescaledPlanck_nonneg ν 2
  let A : Set ℝ := Set.Ioo (-1 / 10 : ℝ) (1 / 10)
  let C : Set ℝ := Set.Icc (0.55 : ℝ) 0.56
  let g : ℝ → ℝ := fun μ ↦ B₂ / 8 +
    Set.indicator A (fun _ ↦ 3 * B₂ / 8) μ + Set.indicator C (fun _ ↦ 3 * B₂ / 8) μ
  have hgA : IntervalIntegrable (Set.indicator A fun _ ↦ 3 * B₂ / 8) volume (-1) 1 :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num : (-1 : ℝ) ≤ 1)).mpr
      (((intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num : (-1 : ℝ) ≤ 1)).mp
        (intervalIntegrable_const (c := 3 * B₂ / 8))).indicator measurableSet_Ioo)
  have hgC : IntervalIntegrable (Set.indicator C fun _ ↦ 3 * B₂ / 8) volume (-1) 1 :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num : (-1 : ℝ) ≤ 1)).mpr
      (((intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num : (-1 : ℝ) ≤ 1)).mp
        (intervalIntegrable_const (c := 3 * B₂ / 8))).indicator measurableSet_Icc)
  have hg_int : IntervalIntegrable g volume (-1) 1 :=
    (intervalIntegrable_const.add hgA).add hgC
  have hint_A : ∫ μ in (-1 : ℝ)..1, Set.indicator A (fun _ ↦ 3 * B₂ / 8) μ =
      (1 / 5 : ℝ) * (3 * B₂ / 8) := by
    have hsub : Set.Ioc (-1 : ℝ) 1 ∩ A = A := Set.inter_eq_right.mpr
      fun μ (hμ : μ ∈ Set.Ioo (-1 / 10 : ℝ) (1 / 10)) ↦ ⟨by linarith [hμ.1], by linarith [hμ.2]⟩
    rw [intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
      MeasureTheory.setIntegral_indicator measurableSet_Ioo, hsub,
      MeasureTheory.setIntegral_const, Real.volume_real_Ioo, smul_eq_mul,
      max_eq_left (by norm_num)]
    ring
  have hint_C : ∫ μ in (-1 : ℝ)..1, Set.indicator C (fun _ ↦ 3 * B₂ / 8) μ =
      (1 / 100 : ℝ) * (3 * B₂ / 8) := by
    have hsub : Set.Ioc (-1 : ℝ) 1 ∩ C = C := Set.inter_eq_right.mpr
      fun μ (hμ : μ ∈ Set.Icc (0.55 : ℝ) 0.56) ↦ ⟨by linarith [hμ.1], by linarith [hμ.2]⟩
    rw [intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
      MeasureTheory.setIntegral_indicator measurableSet_Icc, hsub,
      MeasureTheory.setIntegral_const, Real.volume_real_Icc, smul_eq_mul,
      max_eq_left (by norm_num)]
    ring
  have hint_g : ∫ μ in (-1 : ℝ)..1, g μ = (263 / 800 : ℝ) * B₂ := by
    have hadd :=
      intervalIntegral.integral_add ((intervalIntegrable_const (c := B₂ / 8)).add hgA) hgC
    have hadd1 := intervalIntegral.integral_add (μ := volume) (a := -1) (b := 1)
      (f := fun _ ↦ B₂ / 8) (g := Set.indicator A (fun _ ↦ 3 * B₂ / 8))
      intervalIntegrable_const hgA
    change ∫ μ in (-1 : ℝ)..1, (B₂ / 8 + Set.indicator A (fun _ ↦ 3 * B₂ / 8) μ +
        Set.indicator C (fun _ ↦ 3 * B₂ / 8) μ) = _
    rw [hadd, hadd1, intervalIntegral.integral_const, smul_eq_mul, hint_A, hint_C]
    ring
  have hIint := (witnessIn_halfMoment_nonneg hν hz).1
  have hcomp (i : Fin 2) : halfMoment (witnessIn ν z) 0 i ≤ (263 / 1600 : ℝ) * B₂ := by
    have hf_int : IntervalIntegrable (fun μ ↦ witnessIn ν z μ i) volume (-1) 1 := by
      rw [intervalIntegrable_iff] at hIint ⊢; exact (integrable_pi_iff.mp hIint) i
    have hle_pt : ∀ μ ∈ Set.Icc (-1 : ℝ) 1, witnessIn ν z μ i ≤ g μ := fun μ hμ ↦ by
      have hbd := witness_nextIntensity_bounds hν hz hμ i
      dsimp [g]
      by_cases hA : μ ∈ A
      · have hindA : Set.indicator A (fun _ ↦ 3 * B₂ / 8) μ = 3 * B₂ / 8 :=
          Set.indicator_of_mem hA _
        have hindC : 0 ≤ Set.indicator C (fun _ ↦ 3 * B₂ / 8) μ :=
          Set.indicator_nonneg (fun _ _ ↦ by positivity) μ
        linarith [hbd.2.1]
      · by_cases hC : μ ∈ C
        · have hindC : Set.indicator C (fun _ ↦ 3 * B₂ / 8) μ = 3 * B₂ / 8 :=
            Set.indicator_of_mem hC _
          have hindA : 0 ≤ Set.indicator A (fun _ ↦ 3 * B₂ / 8) μ :=
            Set.indicator_nonneg (fun _ _ ↦ by positivity) μ
          linarith [hbd.2.1]
        · have hindA : 0 ≤ Set.indicator A (fun _ ↦ 3 * B₂ / 8) μ :=
            Set.indicator_nonneg (fun _ _ ↦ by positivity) μ
          have hindC : 0 ≤ Set.indicator C (fun _ ↦ 3 * B₂ / 8) μ :=
            Set.indicator_nonneg (fun _ _ ↦ by positivity) μ
          linarith [hbd.2.2 ⟨hA, hC⟩]
    have hmono := intervalIntegral.integral_mono_on (by norm_num : (-1 : ℝ) ≤ 1)
      hf_int hg_int hle_pt
    rw [hint_g] at hmono
    let p := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) i
    have hi0 : IntervalIntegrable (fun μ : ℝ ↦ (μ ^ 0) • witnessIn ν z μ) volume (-1) 1 := by
      simpa only [pow_zero, one_smul] using hIint
    have hhi : halfMoment (witnessIn ν z) 0 i =
        (1 / 2 : ℝ) * ∫ μ in (-1 : ℝ)..1, witnessIn ν z μ i := by
      rw [halfMoment_apply, Pi.smul_apply, smul_eq_mul,
        show (∫ μ in (-1 : ℝ)..1, (μ ^ 0) • witnessIn ν z μ) i =
          ∫ μ in (-1 : ℝ)..1, witnessIn ν z μ i from by
          simpa [p, pow_zero, one_smul] using (p.intervalIntegral_comp_comm hi0).symm]
    rw [hhi]; linarith
  linarith [hcomp 0, hcomp 1]

private lemma witness_rhs_le_div {ν z : ℝ} (hν : 0 < ν)
    (hz : z ∈ Set.Ioo (0 : ℝ) 1 ∪ Set.Ioo (1 : ℝ) 2) :
    (1 / 200 : ℝ) * (halfMoment (witnessIn ν z) 0 0 + halfMoment (witnessIn ν z) 0 1) ≤
      (1 / 200 : ℝ) / (stepRefractiveIndex (1 / 5) 1 z) ^ 2 * rescaledPlanck ν 2 := by
  have hnz_pos : 0 < stepRefractiveIndex (1 / 5) 1 z := by
    rw [stepRefractiveIndex_apply]; split_ifs <;> norm_num
  have hnz_le : stepRefractiveIndex (1 / 5) 1 z ≤ 6 / 5 := by
    rw [stepRefractiveIndex_apply]; split_ifs <;> norm_num
  have hn2_le : (stepRefractiveIndex (1 / 5) 1 z) ^ 2 ≤ (6 / 5 : ℝ) ^ 2 := by nlinarith
  have hfrac : (263 / 800 : ℝ) ≤ 1 / (stepRefractiveIndex (1 / 5) 1 z) ^ 2 := by
    rw [le_div_iff₀ (sq_pos_of_pos hnz_pos)]; nlinarith
  have hB2 := rescaledPlanck_nonneg ν 2
  have h1 : (263 / 800 : ℝ) * rescaledPlanck ν 2 ≤
      rescaledPlanck ν 2 / (stepRefractiveIndex (1 / 5) 1 z) ^ 2 := by
    calc (263 / 800 : ℝ) * rescaledPlanck ν 2
        ≤ (1 / (stepRefractiveIndex (1 / 5) 1 z) ^ 2) * rescaledPlanck ν 2 :=
          mul_le_mul_of_nonneg_right hfrac hB2
      _ = rescaledPlanck ν 2 / (stepRefractiveIndex (1 / 5) 1 z) ^ 2 := by ring
  calc (1 / 200 : ℝ) * (halfMoment (witnessIn ν z) 0 0 + halfMoment (witnessIn ν z) 0 1)
      ≤ (1 / 200 : ℝ) * ((263 / 800 : ℝ) * rescaledPlanck ν 2) :=
        mul_le_mul_of_nonneg_left (witness_halfMoment_bound hν hz) (by norm_num)
    _ ≤ (1 / 200 : ℝ) * (rescaledPlanck ν 2 / (stepRefractiveIndex (1 / 5) 1 z) ^ 2) :=
        mul_le_mul_of_nonneg_left h1 (by norm_num)
    _ = (1 / 200 : ℝ) / (stepRefractiveIndex (1 / 5) 1 z) ^ 2 * rescaledPlanck ν 2 := by ring

/-! ### 2. Public Joint Non-Vacuity Witnesses (Section 9.2 and Section 10) -/

/-- Joint non-vacuity witness for the Section 9.2 monotone convergence and fixed-point theorems
(`vrrteIterate_increasing_converges`, `vrrteIterate_decreasing_converges`) on a genuine
discontinuous two-layer slab (`Y = 1`, `Z = 2`, `nMinus = 1`, `nPlus = 6 / 5`), with nonzero
absorption/scattering, strictly positive Planck boundary inflows, and the concrete supersolution
`(T_sup ≡ 2, I_sup ≡ rescaledPlanck ν 2 / 2)`. -/
theorem vrrteStep_monotoneConvergence_inhabited :
    let n : ℝ → ℝ := stepRefractiveIndex (1 / 5) 1
    let κ : ℝ → ℝ → ℝ := fun _ _ ↦ 1 / 100
    let a_s : ℝ → ℝ → ℝ := fun _ _ ↦ 1 / 2
    let β : ℝ → ℝ → ℝ := fun _ _ ↦ 1 / 2
    let I0 : ℝ → ℝ → Fin 2 → ℝ := fun ν _ _ ↦ rescaledPlanck ν 1 / 20
    let IZ : ℝ → ℝ → Fin 2 → ℝ := fun ν _ _ ↦ rescaledPlanck ν 1 / 20
    let T_sup : ℝ → ℝ := fun _ ↦ 2
    let I_sup : ℝ → ℝ → ℝ → Fin 2 → ℝ := fun ν _ _ _ ↦ rescaledPlanck ν 2 / 2
    let sup := vrrteStep 1 (6 / 5) 1 2 κ a_s β n I0 IZ T_sup I_sup
    let inc := vrrteIterate 1 (6 / 5) 1 2 κ a_s β n I0 IZ (fun _ ↦ 0) (fun _ _ _ _ ↦ 0)
    let dec := vrrteIterate 1 (6 / 5) 1 2 κ a_s β n I0 IZ T_sup I_sup
    let T_inc : ℝ → ℝ := fun z ↦ ⨆ m, (inc m).1 z
    let I_inc : ℝ → ℝ → ℝ → Fin 2 → ℝ := fun ν z μ i ↦ ⨆ m, (inc m).2 ν z μ i
    let T_dec : ℝ → ℝ := fun z ↦ ⨅ m, (dec m).1 z
    let I_dec : ℝ → ℝ → ℝ → Fin 2 → ℝ := fun ν z μ i ↦ ⨅ m, (dec m).2 ν z μ i
    ((∀ z, sup.1 z ≤ T_sup z) ∧ (∀ ν z μ i, sup.2 ν z μ i ≤ I_sup ν z μ i)) ∧
      (∀ z, Tendsto (fun m ↦ (inc m).1 z) atTop (nhds (T_inc z))) ∧
      (∀ ν z μ, Tendsto (fun m ↦ (inc m).2 ν z μ) atTop (nhds (I_inc ν z μ))) ∧
      Measurable T_inc ∧ Measurable (fun p : ℝ × ℝ × ℝ ↦ I_inc p.1 p.2.1 p.2.2) ∧
      (∀ z, 0 ≤ T_inc z ∧ T_inc z ≤ T_sup z) ∧
      (∀ ν z μ i, 0 ≤ I_inc ν z μ i ∧ I_inc ν z μ i ≤ I_sup ν z μ i) ∧
      vrrteStep 1 (6 / 5) 1 2 κ a_s β n I0 IZ T_inc I_inc = (T_inc, I_inc) ∧
      (∀ z, Tendsto (fun m ↦ (dec m).1 z) atTop (nhds (T_dec z))) ∧
      (∀ ν z μ, Tendsto (fun m ↦ (dec m).2 ν z μ) atTop (nhds (I_dec ν z μ))) ∧
      Measurable T_dec ∧ Measurable (fun p : ℝ × ℝ × ℝ ↦ I_dec p.1 p.2.1 p.2.2) ∧
      (∀ z, T_inc z ≤ T_dec z ∧ T_dec z ≤ T_sup z) ∧
      (∀ ν z μ i, I_inc ν z μ i ≤ I_dec ν z μ i ∧ I_dec ν z μ i ≤ I_sup ν z μ i) ∧
      vrrteStep 1 (6 / 5) 1 2 κ a_s β n I0 IZ T_dec I_dec = (T_dec, I_dec) ∧
      (∀ T_star I_star, Measurable T_star →
        Measurable (fun p : ℝ × ℝ × ℝ ↦ I_star p.1 p.2.1 p.2.2) →
        (∀ z, 0 ≤ T_star z ∧ T_star z ≤ T_sup z) →
        (∀ ν z μ i, 0 ≤ I_star ν z μ i ∧ I_star ν z μ i ≤ I_sup ν z μ i) →
        vrrteStep 1 (6 / 5) 1 2 κ a_s β n I0 IZ T_star I_star = (T_star, I_star) →
        (∀ z, T_inc z ≤ T_star z ∧ T_star z ≤ T_dec z) ∧
          (∀ ν z μ i, I_inc ν z μ i ≤ I_star ν z μ i ∧ I_star ν z μ i ≤ I_dec ν z μ i)) := by
  intro n κ a_s β I0 IZ T_sup I_sup sup inc dec T_inc I_inc T_dec I_dec
  have hY : (0 : ℝ) < 1 := one_pos
  have hYZ : (1 : ℝ) < 2 := by norm_num
  have hnMinus : (0 : ℝ) < 1 := one_pos
  have hnPlus : (0 : ℝ) < 6 / 5 := by norm_num
  have hn : (∀ y, y < 1 → n y = 1) ∧ (∀ y, 1 < y → n y = 6 / 5) :=
    ⟨fun y hy ↦ by
        dsimp [n]; rw [stepRefractiveIndex_apply, ite_eq_right (not_lt.mpr hy.le)]; norm_num,
     fun y hy ↦ by dsimp [n]; rw [stepRefractiveIndex_apply, ite_eq_left hy]; norm_num⟩
  have hI0_m : ∀ i, Measurable (fun p : ℝ × ℝ ↦ I0 p.1 p.2 i) := fun _ ↦
    (measurable_rescaledPlanck_const 1).comp measurable_fst |>.div_const 20
  have hIsup_m : Measurable (fun p : ℝ × ℝ × ℝ ↦ I_sup p.1 p.2.1 p.2.2) :=
    measurable_pi_iff.mpr fun _ ↦
      (measurable_rescaledPlanck_const 2).comp measurable_fst |>.div_const 2
  have hκa_pos : ∀ z ∈ Set.Ioo (0 : ℝ) 1 ∪ Set.Ioo 1 2,
      0 < volume ({ν ∈ Set.Ioi (0 : ℝ) | 0 < absorptionCoeff (κ ν z) (a_s ν z)}) := by
    intro z _
    have hset : {ν ∈ Set.Ioi (0 : ℝ) | 0 < absorptionCoeff (κ ν z) (a_s ν z)} = Set.Ioi 0 := by
      ext ν; simp only [Set.mem_ofPred_eq, Set.mem_Ioi, κ, a_s, absorptionCoeff_apply]
      exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, by norm_num⟩⟩
    rw [hset, Real.volume_Ioi]; exact ENNReal.zero_lt_top
  have hCB_nn : ∀ ν ∈ Set.Ioi 0, 0 ≤ rescaledPlanck ν 1 / 20 := fun ν _ ↦
    div_nonneg (rescaledPlanck_nonneg ν 1) (by norm_num)
  have hCB_int : IntegrableOn (fun ν ↦ rescaledPlanck ν 1 / 20) (Set.Ioi 0) :=
    (integrableOn_rescaledPlanck_Ioi 1).div_const 20
  have hMI_nn : ∀ ν ∈ Set.Ioi 0, 0 ≤ rescaledPlanck ν 2 / 2 := fun ν _ ↦
    div_nonneg (rescaledPlanck_nonneg ν 2) (by norm_num)
  have hMI_int : IntegrableOn (fun ν ↦ rescaledPlanck ν 2 / 2) (Set.Ioi 0) :=
    (integrableOn_rescaledPlanck_Ioi 2).div_const 2
  have hsup_I : ∀ ν z μ i, sup.2 ν z μ i ≤ I_sup ν z μ i := fun ν z μ i ↦ by
    dsimp [sup]; rw [vrrteStep_apply]; dsimp only
    by_cases hp : 0 < ν ∧ z ∈ Set.Ioo (0 : ℝ) 1 ∪ Set.Ioo (1 : ℝ) 2 ∧ μ ∈ Set.Icc (-1 : ℝ) 1
    · exact (witness_nextIntensity_bounds hp.1 hp.2.1 hp.2.2 i).2.1
    · rw [nextIntensity_apply, ite_eq_right hp]
      exact div_nonneg (rescaledPlanck_nonneg ν 2) (by norm_num)
  have hsup_T : ∀ z, sup.1 z ≤ T_sup z := fun z ↦ by
    dsimp [sup]; rw [vrrteStep_apply]; dsimp only; rw [nextTempIoi_apply]
    by_cases hz : z ∈ Set.Ioo (0 : ℝ) 1 ∪ Set.Ioo (1 : ℝ) 2
    · simp only [hz, ↓reduceIte]
      have hka_eq : ∀ ν, absorptionCoeff (κ ν z) (a_s ν z) = 1 / 200 := fun _ ↦ by
        simp [κ, a_s, absorptionCoeff_apply]; norm_num
      let ka_div : ℝ → ℝ := fun _ ↦ (1 / 200 : ℝ) / (n z) ^ 2
      have hnz_pos : 0 < (n z) ^ 2 := sq_pos_of_ne_zero fun h0 ↦ by
        dsimp [n] at h0; rw [stepRefractiveIndex_apply] at h0; split_ifs at h0 <;> norm_num at h0
      have hka_nn : ∀ ν ∈ Set.Ioi (0 : ℝ), 0 ≤ ka_div ν := fun _ _ ↦ by positivity
      have hka_pos : 0 < volume ({ν ∈ Set.Ioi (0 : ℝ) | 0 < ka_div ν}) := by
        have hpos1 : (0 : ℝ) < (1 / 200 : ℝ) / (n z) ^ 2 := div_pos (by norm_num) hnz_pos
        have hset : {ν ∈ Set.Ioi (0 : ℝ) | 0 < ka_div ν} = Set.Ioi 0 := by
          ext ν; simp only [Set.mem_ofPred_eq, Set.mem_Ioi, ka_div]
          exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, hpos1⟩⟩
        rw [hset, Real.volume_Ioi]; exact ENNReal.zero_lt_top
      have h_int : ∀ T' : ℝ, 0 ≤ T' →
          IntegrableOn (fun ν ↦ ka_div ν * rescaledPlanck ν T') (Set.Ioi (0 : ℝ)) := fun T' _ ↦
        (integrableOn_rescaledPlanck_Ioi T').const_mul _
      have hrhs_nn : 0 ≤ ∫ ν in Set.Ioi (0 : ℝ), absorptionCoeff (κ ν z) (a_s ν z) *
          (halfMoment (witnessIn ν z) 0 0 + halfMoment (witnessIn ν z) 0 1) :=
        setIntegral_nonneg measurableSet_Ioi fun ν hν ↦
          mul_nonneg (by rw [hka_eq ν]; norm_num) (witnessIn_halfMoment_nonneg hν hz).2
      have hka_div_eq : (fun ν ↦ absorptionCoeff (κ ν z) (a_s ν z) / (n z) ^ 2) = ka_div :=
        funext fun ν ↦ by simp only [hka_eq ν, ka_div]
      have h_in_eq (ν : ℝ) :
          nextIntensity 1 (6 / 5) 1 2 κ a_s β n I0 IZ T_sup I_sup ν z = witnessIn ν z := rfl
      rw [hka_div_eq]; simp_rw [h_in_eq]
      have hspec := solveTempEqIoi_spec hka_nn hka_pos h_int hrhs_nn
      refine temp_le_of_planckIoi_le hka_nn hka_pos hspec.1 (by norm_num)
        (h_int _ hspec.1) (h_int 2 (by norm_num)) ?_
      rw [hspec.2]
      have hdom_int : IntegrableOn (fun ν ↦ ka_div ν * rescaledPlanck ν 2) (Set.Ioi 0) :=
        h_int 2 (by norm_num)
      have hrhs_meas : AEStronglyMeasurable (fun ν ↦ absorptionCoeff (κ ν z) (a_s ν z) *
          (halfMoment (witnessIn ν z) 0 0 + halfMoment (witnessIn ν z) 0 1))
          (volume.restrict (Set.Ioi 0)) := by
        have hhm : Measurable fun ν ↦
            halfMoment (witnessIn ν z) 0 0 + halfMoment (witnessIn ν z) 0 1 := by
          have hint0 : Measurable fun ν ↦ ∫ μ' in (-1 : ℝ)..1, (μ' ^ 0) • witnessIn ν z μ' := by
            simp_rw [intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
            refine StronglyMeasurable.measurable <| StronglyMeasurable.integral_prod_right <|
              Measurable.stronglyMeasurable <| (measurable_snd.pow_const 0).smul <|
                measurable_witnessIn.comp
                  (measurable_fst.prodMk (measurable_const.prodMk measurable_snd))
          have h0 : Measurable fun ν ↦ halfMoment (witnessIn ν z) 0 := by
            have heq : (fun ν ↦ halfMoment (witnessIn ν z) 0) =
                fun ν ↦ (1 / 2 : ℝ) • ∫ μ' in (-1 : ℝ)..1, (μ' ^ 0) • witnessIn ν z μ' :=
              funext fun ν ↦ halfMoment_apply _ 0
            rw [heq]; exact (measurable_const (a := (1 / 2 : ℝ))).smul hint0
          exact ((measurable_pi_apply 0).comp h0).add ((measurable_pi_apply 1).comp h0)
        have heq : (fun ν ↦ absorptionCoeff (κ ν z) (a_s ν z) *
            (halfMoment (witnessIn ν z) 0 0 + halfMoment (witnessIn ν z) 0 1)) =
            fun ν ↦ (1 / 200 : ℝ) *
              (halfMoment (witnessIn ν z) 0 0 + halfMoment (witnessIn ν z) 0 1) :=
          funext fun ν ↦ by rw [hka_eq ν]
        rw [heq]; exact (measurable_const.mul hhm).aestronglyMeasurable
      have hrhs_int : IntegrableOn (fun ν ↦ absorptionCoeff (κ ν z) (a_s ν z) *
          (halfMoment (witnessIn ν z) 0 0 + halfMoment (witnessIn ν z) 0 1)) (Set.Ioi 0) := by
        refine hdom_int.mono' hrhs_meas (ae_restrict_of_forall_mem measurableSet_Ioi fun ν hν ↦ ?_)
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by rw [hka_eq ν]; norm_num)
          (witnessIn_halfMoment_nonneg hν hz).2), hka_eq ν]
        exact witness_rhs_le_div hν hz
      rw [planckEmissionIoi_apply]; dsimp only [T_sup]
      refine setIntegral_mono_on hrhs_int hdom_int measurableSet_Ioi fun ν hν ↦ ?_
      rw [hka_eq ν]; exact witness_rhs_le_div hν hz
    · simp only [hz, ↓reduceIte]; norm_num
  have hsup : (∀ z, sup.1 z ≤ T_sup z) ∧ (∀ ν z μ i, sup.2 ν z μ i ≤ I_sup ν z μ i) :=
    ⟨hsup_T, hsup_I⟩
  have hinc := vrrteIterate_increasing_converges (κ₀ := 1 / 100) (κ₁ := 1 / 100) (T_max := 2)
    (CB := fun ν ↦ rescaledPlanck ν 1 / 20) (M_I := fun ν ↦ rescaledPlanck ν 2 / 2)
    hY hYZ hnMinus hnPlus hn measurable_const measurable_const measurable_const hI0_m hI0_m
    measurable_const hIsup_m (by norm_num) (fun _ _ _ _ ↦ ⟨le_rfl, le_rfl⟩)
    (fun _ _ _ _ ↦ ⟨by norm_num, by norm_num⟩) (fun _ _ _ _ ↦ ⟨by norm_num, by norm_num⟩)
    hκa_pos hCB_nn (fun ν hν _ _ _ ↦ hCB_nn ν hν) (fun ν hν _ _ _ ↦ hCB_nn ν hν)
    (fun _ _ _ _ _ ↦ le_rfl) (fun _ _ _ _ _ ↦ le_rfl) hCB_int (fun _ ↦ by norm_num)
    (fun _ _ ↦ le_rfl) hMI_nn (fun ν _ _ _ ↦ div_nonneg (rescaledPlanck_nonneg ν 2) (by norm_num))
    (fun _ _ _ _ _ _ _ ↦ le_rfl) hMI_int hsup
  have hdec := vrrteIterate_decreasing_converges (κ₀ := 1 / 100) (κ₁ := 1 / 100) (T_max := 2)
    (CB := fun ν ↦ rescaledPlanck ν 1 / 20) (M_I := fun ν ↦ rescaledPlanck ν 2 / 2)
    hY hYZ hnMinus hnPlus hn measurable_const measurable_const measurable_const hI0_m hI0_m
    measurable_const hIsup_m (by norm_num) (fun _ _ _ _ ↦ ⟨le_rfl, le_rfl⟩)
    (fun _ _ _ _ ↦ ⟨by norm_num, by norm_num⟩) (fun _ _ _ _ ↦ ⟨by norm_num, by norm_num⟩)
    hκa_pos hCB_nn (fun ν hν _ _ _ ↦ hCB_nn ν hν) (fun ν hν _ _ _ ↦ hCB_nn ν hν)
    (fun _ _ _ _ _ ↦ le_rfl) (fun _ _ _ _ _ ↦ le_rfl) hCB_int (fun _ ↦ by norm_num)
    (fun _ _ ↦ le_rfl) hMI_nn (fun ν _ _ _ ↦ div_nonneg (rescaledPlanck_nonneg ν 2) (by norm_num))
    (fun _ _ _ _ _ _ _ ↦ le_rfl) hMI_int hsup
  exact ⟨hsup, hinc.1, hinc.2.1, hinc.2.2.1, hinc.2.2.2.1, hinc.2.2.2.2.1, hinc.2.2.2.2.2.1,
    hinc.2.2.2.2.2.2, hdec.1, hdec.2.1, hdec.2.2.1, hdec.2.2.2.1, hdec.2.2.2.2.1, hdec.2.2.2.2.2.1,
    hdec.2.2.2.2.2.2.1, hdec.2.2.2.2.2.2.2⟩

/-- Joint instantiation of `vrrteStep_nonneg` and `vrrteStep_mono` on the Section 10 Case 3
discontinuous ocean-atmosphere model (`Y = 1`, `Z = 10`, `ε = -0.3`, `ρ₁ = 10`, `ρ₂ = 1 / 10`,
`co2ModifiedKappa 0.5`, `paperScatteringAlbedo`, `case1Boundary`, `case2Boundary`). -/
theorem section10_vrrteStep_mono_witness
    {T_max : ℝ} {M_I : ℝ → ℝ} {T₁ T₂ : ℝ → ℝ} {I₁ I₂ : ℝ → ℝ → ℝ → Fin 2 → ℝ}
    (hT1_m : Measurable T₁) (hT2_m : Measurable T₂)
    (hI1_m : Measurable (fun p : ℝ × ℝ × ℝ ↦ I₁ p.1 p.2.1 p.2.2))
    (hI2_m : Measurable (fun p : ℝ × ℝ × ℝ ↦ I₂ p.1 p.2.1 p.2.2))
    (hT1_b : ∀ z ∈ Set.Ioo (0 : ℝ) 1 ∪ Set.Ioo 1 10, T₁ z ≤ T_max)
    (hT2_b : ∀ z ∈ Set.Ioo (0 : ℝ) 1 ∪ Set.Ioo 1 10, T₂ z ≤ T_max)
    (hMI_nn : ∀ ν ∈ Set.Ioi (0 : ℝ), 0 ≤ M_I ν)
    (hI1_nn : ∀ ν ∈ Set.Ioi (0 : ℝ), ∀ z ∈ Set.Ioo (0 : ℝ) 1 ∪ Set.Ioo 1 10,
      ∀ μ ∈ Set.Icc (-1 : ℝ) 1, ∀ i, 0 ≤ I₁ ν z μ i)
    (hI2_nn : ∀ ν ∈ Set.Ioi (0 : ℝ), ∀ z ∈ Set.Ioo (0 : ℝ) 1 ∪ Set.Ioo 1 10,
      ∀ μ ∈ Set.Icc (-1 : ℝ) 1, ∀ i, 0 ≤ I₂ ν z μ i)
    (hI1_b : ∀ ν ∈ Set.Ioi (0 : ℝ), ∀ z ∈ Set.Ioo (0 : ℝ) 1 ∪ Set.Ioo 1 10,
      ∀ μ ∈ Set.Icc (-1 : ℝ) 1, ∀ i, I₁ ν z μ i ≤ M_I ν)
    (hI2_b : ∀ ν ∈ Set.Ioi (0 : ℝ), ∀ z ∈ Set.Ioo (0 : ℝ) 1 ∪ Set.Ioo 1 10,
      ∀ μ ∈ Set.Icc (-1 : ℝ) 1, ∀ i, I₂ ν z μ i ≤ M_I ν)
    (hMI_int : IntegrableOn M_I (Set.Ioi 0))
    (hT_le : ∀ z ∈ Set.Ioo (0 : ℝ) 1 ∪ Set.Ioo 1 10, T₁ z ≤ T₂ z)
    (hI_le : ∀ ν ∈ Set.Ioi (0 : ℝ), ∀ z ∈ Set.Ioo (0 : ℝ) 1 ∪ Set.Ioo 1 10,
      ∀ μ ∈ Set.Icc (-1 : ℝ) 1, ∀ i, I₁ ν z μ i ≤ I₂ ν z μ i) :
    let n : ℝ → ℝ := stepRefractiveIndex (-0.3) 1
    let κ : ℝ → ℝ → ℝ := fun ν z ↦ stepDensity 10 (1 / 10) 1 z * co2ModifiedKappa 0.5 ν
    let a_s : ℝ → ℝ → ℝ := fun ν z ↦ paperScatteringAlbedo 0.7 0.3 0.4 0.8 0.6 1.5 z ν
    let β : ℝ → ℝ → ℝ := fun _ _ ↦ 1
    let I0 : ℝ → ℝ → Fin 2 → ℝ := fun ν μ _ ↦ (case2Boundary ν μ).1 / 2
    let IZ : ℝ → ℝ → Fin 2 → ℝ := fun ν μ _ ↦ (case1Boundary ν (-μ)).2 / 2
    let st₁ := vrrteStep 1 0.7 1 10 κ a_s β n I0 IZ T₁ I₁
    let st₂ := vrrteStep 1 0.7 1 10 κ a_s β n I0 IZ T₂ I₂
    ((∀ z, 0 ≤ st₁.1 z) ∧ (∀ ν z μ i, 0 ≤ st₁.2 ν z μ i)) ∧
      ((∀ z, st₁.1 z ≤ st₂.1 z) ∧ (∀ ν z μ i, st₁.2 ν z μ i ≤ st₂.2 ν z μ i)) := by
  intro n κ a_s β I0 IZ st₁ st₂
  have hY : (0 : ℝ) < 1 := one_pos
  have hYZ : (1 : ℝ) < 10 := by norm_num
  have hnMinus : (0 : ℝ) < 1 := one_pos
  have hnPlus : (0 : ℝ) < 0.7 := by norm_num
  have hn : (∀ y, y < 1 → n y = 1) ∧ (∀ y, 1 < y → n y = 0.7) :=
    ⟨fun y hy ↦ by
        dsimp [n]; rw [stepRefractiveIndex_apply, ite_eq_right (not_lt.mpr hy.le)]; norm_num,
     fun y hy ↦ by dsimp [n]; rw [stepRefractiveIndex_apply, ite_eq_left hy]; norm_num⟩
  have hκ_m : Measurable (Function.uncurry κ) := measurable_paperAbsorption2d
  have ha_m : Measurable (Function.uncurry a_s) := measurable_paperScattering2d
  have hI0_m : ∀ i, Measurable (fun p : ℝ × ℝ ↦ I0 p.1 p.2 i) := fun _ ↦ by
    simpa only [I0, case2Boundary_apply, Function.comp_apply, Pi.mul_apply] using
      ((((measurable_rescaledPlanck_const _).comp measurable_fst).const_mul _).mul
        measurable_snd).div_const 2
  have hIZ_m : ∀ i, Measurable (fun p : ℝ × ℝ ↦ IZ p.1 p.2 i) := fun _ ↦ by
    simpa only [IZ, case1Boundary_apply, Function.comp_apply, Pi.mul_apply, Pi.neg_apply] using
      ((((measurable_rescaledPlanck_const _).comp measurable_fst).const_mul _).mul
        measurable_snd.neg).div_const 2
  have hκ_b : ∀ ν ∈ Set.Ioi (0 : ℝ), ∀ z ∈ Set.Icc (0 : ℝ) 10, κ ν z ∈ Set.Icc (0.05 : ℝ) 12 := by
    intro ν _ z _
    have hρ : stepDensity 10 (1 / 10) 1 z ∈ Set.Icc (1 / 10 : ℝ) 10 := by
      rw [stepDensity_apply]; split_ifs <;> constructor <;> norm_num
    have hk := co2ModifiedKappa_half_mem_Icc ν
    exact ⟨by dsimp [κ]; nlinarith [hρ.1, hk.1],
      (mul_le_mul hρ.2 hk.2 (by linarith [hk.1]) (by norm_num)).trans (by norm_num)⟩
  have ha_b : ∀ ν ∈ Set.Ioi (0 : ℝ), ∀ z ∈ Set.Ioo (0 : ℝ) 1 ∪ Set.Ioo 1 10,
      a_s ν z ∈ Set.Icc (0 : ℝ) 1 := fun ν _ z _ ↦
    ⟨(paperScatteringAlbedo_paper_mem_Ico z ν).1, (paperScatteringAlbedo_paper_mem_Ico z ν).2.le⟩
  have hκa_pos : ∀ z ∈ Set.Ioo (0 : ℝ) 1 ∪ Set.Ioo 1 10,
      0 < volume ({ν ∈ Set.Ioi (0 : ℝ) | 0 < absorptionCoeff (κ ν z) (a_s ν z)}) := by
    intro z hz
    have hset : {ν ∈ Set.Ioi (0 : ℝ) | 0 < absorptionCoeff (κ ν z) (a_s ν z)} = Set.Ioi 0 := by
      ext ν; simp only [Set.mem_ofPred_eq, Set.mem_Ioi, and_iff_left_iff_imp]
      intro hν
      rw [absorptionCoeff_apply]
      have hk := (hκ_b ν hν z
        (by rcases hz with h | h <;> exact ⟨by linarith [h.1], by linarith [h.2]⟩)).1
      exact mul_pos (by linarith) (sub_pos.mpr (paperScatteringAlbedo_paper_mem_Ico z ν).2)
    rw [hset, Real.volume_Ioi]; exact ENNReal.zero_lt_top
  let CB : ℝ → ℝ := fun ν ↦ 2.5 * rescaledPlanck ν (300 / 4798) +
    (2e-5 : ℝ) * rescaledPlanck ν (5700 / 4798)
  have hCB_nn : ∀ ν ∈ Set.Ioi (0 : ℝ), 0 ≤ CB ν := fun ν _ ↦
    add_nonneg (mul_nonneg (by norm_num) (rescaledPlanck_nonneg _ _))
      (mul_nonneg (by norm_num) (rescaledPlanck_nonneg _ _))
  have hCB_int : IntegrableOn CB (Set.Ioi 0) :=
    ((integrableOn_rescaledPlanck_Ioi _).const_mul _).add
      ((integrableOn_rescaledPlanck_Ioi _).const_mul _)
  have hI0_nn : ∀ ν ∈ Set.Ioi (0 : ℝ), ∀ μ ∈ Set.Icc (0 : ℝ) 1, ∀ i, 0 ≤ I0 ν μ i :=
    fun ν _ μ hμ _ ↦ div_nonneg (case2Boundary_nonneg ν hμ.1).1 (by norm_num)
  have hIZ_nn : ∀ ν ∈ Set.Ioi (0 : ℝ), ∀ μ ∈ Set.Icc (-1 : ℝ) 0, ∀ i, 0 ≤ IZ ν μ i :=
    fun ν _ μ hμ _ ↦ div_nonneg (case1Boundary_nonneg ν (neg_nonneg.mpr hμ.2)).2 (by norm_num)
  have hI0_abs : ∀ ν ∈ Set.Ioi (0 : ℝ), ∀ μ ∈ Set.Icc (0 : ℝ) 1, ∀ i, |I0 ν μ i| ≤ CB ν := by
    intro ν hν μ hμ i
    rw [abs_of_nonneg (hI0_nn ν hν μ hμ i)]
    dsimp [I0, CB]; rw [case2Boundary_apply]
    have hB := rescaledPlanck_nonneg ν (300 / 4798)
    have hS := rescaledPlanck_nonneg ν (5700 / 4798)
    nlinarith [hμ.1, hμ.2]
  have hIZ_abs : ∀ ν ∈ Set.Ioi (0 : ℝ), ∀ μ ∈ Set.Icc (-1 : ℝ) 0, ∀ i, |IZ ν μ i| ≤ CB ν := by
    intro ν hν μ hμ i
    rw [abs_of_nonneg (hIZ_nn ν hν μ hμ i)]
    dsimp [IZ, CB]; rw [case1Boundary_apply]
    have hB := rescaledPlanck_nonneg ν (300 / 4798)
    have hS := rescaledPlanck_nonneg ν (5700 / 4798)
    nlinarith [hμ.1, hμ.2]
  have hI1_abs : ∀ ν ∈ Set.Ioi (0 : ℝ), ∀ z ∈ Set.Ioo (0 : ℝ) 1 ∪ Set.Ioo 1 10,
      ∀ μ ∈ Set.Icc (-1 : ℝ) 1, ∀ i, |I₁ ν z μ i| ≤ M_I ν := fun ν hν z hz μ hμ i ↦ by
    rw [abs_of_nonneg (hI1_nn ν hν z hz μ hμ i)]
    exact hI1_b ν hν z hz μ hμ i
  have hI2_abs : ∀ ν ∈ Set.Ioi (0 : ℝ), ∀ z ∈ Set.Ioo (0 : ℝ) 1 ∪ Set.Ioo 1 10,
      ∀ μ ∈ Set.Icc (-1 : ℝ) 1, ∀ i, |I₂ ν z μ i| ≤ M_I ν := fun ν hν z hz μ hμ i ↦ by
    rw [abs_of_nonneg (hI2_nn ν hν z hz μ hμ i)]
    exact hI2_b ν hν z hz μ hμ i
  have hnn := vrrteStep_nonneg (κ₁ := 12) hY hYZ hnMinus hnPlus hn hκ_m ha_m measurable_const
    hT1_m hI1_m (fun ν hν z hz ↦ ⟨by linarith [(hκ_b ν hν z hz).1], (hκ_b ν hν z hz).2⟩) ha_b
    (fun _ _ _ _ ↦ ⟨zero_le_one, le_rfl⟩) hI0_nn hIZ_nn hT1_b hMI_nn
    (fun ν hν z hz μ hμ i ↦ ⟨hI1_nn ν hν z hz μ hμ i, hI1_b ν hν z hz μ hμ i⟩)
  have hmono := vrrteStep_mono (κ₀ := 0.05) (κ₁ := 12) hY hYZ hnMinus hnPlus hn hκ_m ha_m
    measurable_const hI0_m hIZ_m hT1_m hT2_m hI1_m hI2_m (by norm_num) hκ_b ha_b
    (fun _ _ _ _ ↦ ⟨zero_le_one, le_rfl⟩) hκa_pos hCB_nn hI0_abs hIZ_abs hCB_int hT1_b hT2_b
    hMI_nn hI1_abs hI2_abs hMI_int hT_le hI_le
  exact ⟨hnn, hmono⟩

end
end Papers.arxiv_2407_02108
