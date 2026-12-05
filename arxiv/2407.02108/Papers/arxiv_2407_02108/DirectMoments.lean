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

public import Papers.arxiv_2407_02108.KernelIntegrability

import Mathlib.MeasureTheory.SpecificCodomains.Pi

/-!
# Direct Characteristic Solution and Moment System (Section 8)

Formalization of the direct (no-jump) characteristic propagator `gensolDirect`, its decomposition
from `gensolCombined`, its `[-1, 1]` integrability, and its volume-kernel moment identity on
piecewise-constant refractive media for Olivier Pironneau, *"Numerical Simulation of Polarized
Light and Temperature with a Refractive Interface"* (`arXiv:2407.02108`), using standard Lean
axioms.
-/

public section

namespace Papers.arxiv_2407_02108
noncomputable section

open Matrix MeasureTheory Filter
open scoped Topology Interval

private lemma eval_intervalIntegral_fin2 {f : ℝ → Fin 2 → ℝ} {a b : ℝ}
    (hf : IntervalIntegrable f volume a b) (i : Fin 2) :
    (∫ x in a..b, f x) i = ∫ x in a..b, f x i := by
  let p := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) i
  simpa [p] using (p.intervalIntegral_comp_comm hf).symm

private lemma intervalIntegrable_fin2_iff {f : ℝ → Fin 2 → ℝ} {a b : ℝ} :
    IntervalIntegrable f volume a b ↔
      ∀ i : Fin 2, IntervalIntegrable (fun x ↦ f x i) volume a b := by
  simp only [intervalIntegrable_iff]; exact integrable_pi_iff

private lemma mono_Icc_kappa {κ : ℝ → ℝ} {a b p q : ℝ} (hab : a ≤ b)
    (hκ : IntervalIntegrable κ volume a b) (hp : p ∈ Set.Icc a b) (hq : q ∈ Set.Icc a b) :
    IntervalIntegrable κ volume p q :=
  hκ.mono_set (Set.uIcc_subset_uIcc (by rwa [Set.uIcc_of_le hab]) (by rwa [Set.uIcc_of_le hab]))

private lemma aesm_intervalIntegrable_of_bdd {f : ℝ → ℝ} {a b C : ℝ} (hab : a ≤ b)
    (hm : AEStronglyMeasurable f (volume.restrict (Set.Ioc a b)))
    (hb : ∀ x ∈ Set.Ioc a b, |f x| ≤ C) : IntervalIntegrable f volume a b := by
  have hio := Measure.integrableOn_of_bounded (μ := volume.restrict (Set.Ioc a b)) (s := Set.univ)
    (by simp [Real.volume_Ioc]) hm (M := C) (by
      rw [Measure.restrict_univ]; filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
      rw [Real.norm_eq_abs]; exact hb x hx)
  rw [IntegrableOn, Measure.restrict_univ] at hio
  exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mpr hio

private lemma intervalIntegrable_fin2_of_bounded {f : ℝ → Fin 2 → ℝ} {a b C : ℝ} (hab : a ≤ b)
    (hm : ∀ i, AEStronglyMeasurable (fun x ↦ f x i) (volume.restrict (Set.Ioc a b)))
    (hb : ∀ x ∈ Set.Ioc a b, ∀ i, |f x i| ≤ C) : IntervalIntegrable f volume a b :=
  intervalIntegrable_fin2_iff.mpr fun i ↦
    aesm_intervalIntegrable_of_bdd hab (hm i) fun x hx ↦ hb x hx i

private lemma continuous_snellCos (r : ℝ) : Continuous (snellCos r) := by
  rw [show snellCos r = fun μ ↦ Real.sqrt (1 - r ^ 2 * (1 - μ ^ 2)) from
    funext (snellCos_apply r)]
  fun_prop

private lemma snellCos_mem_Icc_zero_one {r μ : ℝ} (hμ : μ ∈ Set.Icc (-1 : ℝ) 1) :
    snellCos r μ ∈ Set.Icc (0 : ℝ) 1 := by
  refine ⟨snellCos_nonneg r μ, ?_⟩; rw [snellCos_apply, Real.sqrt_le_one]
  nlinarith [sq_nonneg r, show 0 ≤ 1 - μ ^ 2 by nlinarith [hμ.1, hμ.2] ]

private lemma aesm_exp_div_fn (κ η : ℝ → ℝ) (c d : ℝ) (hη : Measurable η) :
    AEStronglyMeasurable (fun μ : ℝ ↦ Real.exp (-∫ y in c..d, κ y / η μ))
      (volume.restrict (Set.Ioc 0 1)) := by
  rw [show (fun μ : ℝ ↦ Real.exp (-∫ y in c..d, κ y / η μ)) =
      fun μ : ℝ ↦ Real.exp (-(∫ y in c..d, κ y) / η μ) from
    funext fun μ ↦ by rw [intervalIntegral.integral_div, neg_div] ]
  exact (Real.continuous_exp.measurable.comp (measurable_const.div hη)).aestronglyMeasurable

private lemma abs_exp_div_fn_le_one {κ : ℝ → ℝ} {c d η : ℝ} (hcd : c ≤ d)
    (hκ : ∀ y ∈ Set.Icc c d, 0 ≤ κ y) (hη : 0 ≤ η) :
    |Real.exp (-∫ y in c..d, κ y / η)| ≤ 1 := by
  rw [abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff, neg_nonpos]
  exact intervalIntegral.integral_nonneg hcd fun y hy ↦ div_nonneg (hκ y hy) hη

private lemma integral_split_symm_fin2 {f : ℝ → Fin 2 → ℝ}
    (h1 : IntervalIntegrable (fun μ ↦ f (-μ)) volume 0 1)
    (h2 : IntervalIntegrable f volume 0 1) :
    IntervalIntegrable f volume (-1) 1 ∧
      ∫ μ in (-1 : ℝ)..1, f μ = (∫ μ in (0 : ℝ)..1, f (-μ)) + ∫ μ in (0 : ℝ)..1, f μ := by
  have hneg : IntervalIntegrable f volume (-1) 0 := (IntervalIntegrable.iff_comp_neg (f := f)).mpr
    (by simpa only [neg_neg, neg_zero] using h1.symm)
  refine ⟨hneg.trans h2, ?_⟩
  rw [← intervalIntegral.integral_add_adjacent_intervals hneg h2]
  congr 1
  have hc := (intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := (1 : ℝ)) f).symm
  simpa only [neg_zero] using hc

private lemma direct_bd_integrable {e η : ℝ → ℝ} {v : ℝ → Fin 2 → ℝ} {CB : ℝ} (k : ℕ)
    (hem : AEStronglyMeasurable e (volume.restrict (Set.Ioc 0 1)))
    (heb : ∀ μ ∈ Set.Ioc (0 : ℝ) 1, |e μ| ≤ 1) (hηc : Continuous η)
    (hηr : ∀ μ ∈ Set.Ioc (0 : ℝ) 1, ∀ i, |v (η μ) i| ≤ CB)
    (hvm : ∀ i, Measurable (fun x ↦ v x i)) :
    IntervalIntegrable (fun μ ↦ μ ^ k • (e μ • v (η μ))) volume 0 1 := by
  refine intervalIntegrable_fin2_of_bounded zero_le_one (C := CB)
    (fun i ↦ ((continuous_pow k).aestronglyMeasurable.mul
      (hem.mul ((hvm i).comp hηc.measurable).aestronglyMeasurable)).congr
        (ae_of_all _ fun _ ↦ by simp [smul_eq_mul]))
    fun μ hμ i ↦ ?_
  have hp : |μ ^ k| ≤ 1 := by
    rw [abs_of_nonneg (pow_nonneg hμ.1.le k)]; exact pow_le_one₀ hμ.1.le hμ.2
  have hCB : 0 ≤ CB := (abs_nonneg _).trans (hηr μ hμ i)
  simp only [Pi.smul_apply, smul_eq_mul, abs_mul, ← mul_assoc]
  exact (mul_le_mul (mul_le_mul hp (heb μ hμ) (abs_nonneg _) zero_le_one) (hηr μ hμ i)
    (abs_nonneg _) (by norm_num)).trans_eq (by ring)

private lemma bd_prod_integrable {κ : ℝ → ℝ} {v : ℝ → Fin 2 → ℝ} {a b c d : ℝ} (k : ℕ)
    (sgn r CB : ℝ) (hab : a ≤ b) (hcd : c ≤ d) (hκ1 : ∀ y ∈ Set.Icc a b, 0 ≤ κ y)
    (hκ2 : ∀ y ∈ Set.Icc c d, 0 ≤ κ y) (hvm : ∀ i, Measurable (fun x ↦ v x i))
    (hvb : ∀ μ ∈ Set.Ioc (0 : ℝ) 1, ∀ i, |v (sgn * snellCos r μ) i| ≤ CB) :
    IntervalIntegrable (fun μ ↦ μ ^ k • ((Real.exp (-∫ y in a..b, κ y / μ) *
      Real.exp (-∫ y in c..d, κ y / snellCos r μ)) • v (sgn * snellCos r μ))) volume 0 1 :=
  direct_bd_integrable k ((aesm_exp_div_fn κ id a b measurable_id).mul
      (aesm_exp_div_fn κ (snellCos r) c d (continuous_snellCos r).measurable))
    (fun μ hμ ↦ (abs_mul _ _).trans_le ((mul_le_mul (abs_exp_div_fn_le_one hab hκ1 hμ.1.le)
      (abs_exp_div_fn_le_one hcd hκ2 (snellCos_nonneg r μ)) (abs_nonneg _)
      zero_le_one).trans_eq (one_mul 1)))
    (continuous_const.mul (continuous_snellCos r)) hvb hvm

private lemma congr_vol_fin2 (g : ℝ → Fin 2 → ℝ) {f : ℝ → Fin 2 → ℝ}
    (hf : IntervalIntegrable f volume 0 1) (hfg : ∀ μ ∈ Set.Ioc (0 : ℝ) 1, f μ = g μ) :
    IntervalIntegrable g volume 0 1 ∧ ∫ μ in (0 : ℝ)..1, g μ = ∫ μ in (0 : ℝ)..1, f μ := by
  refine ⟨hf.congr_ae ?_, ?_⟩
  · filter_upwards [ae_restrict_mem measurableSet_uIoc] with μ hμ
    rw [Set.uIoc_of_le zero_le_one] at hμ; exact hfg μ hμ
  · rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one]
    exact setIntegral_congr_fun measurableSet_Ioc fun μ hμ ↦ (hfg μ hμ).symm

private lemma direct_piece_general {Z κ₀ CS a b z : ℝ} {κ n η e_s : ℝ → ℝ}
    {S0 S2 : ℝ → Fin 2 → ℝ} {S : ℝ → ℝ → Fin 2 → ℝ} (left? : Bool) (k : ℕ) (h0Z : 0 ≤ Z)
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ Z) (hκ₀ : 0 < κ₀)
    (hκ_lb : ∀ y ∈ Set.Icc 0 Z, κ₀ ≤ κ y) (hκ_int : IntervalIntegrable κ volume 0 Z)
    (hη_cont : Continuous η) (hη_mem : ∀ μ ∈ Set.Ioc (0 : ℝ) 1, η μ ∈ Set.Icc (0 : ℝ) 1)
    (he_m : AEStronglyMeasurable e_s (volume.restrict (Set.Ioc 0 1)))
    (he_b : ∀ μ ∈ Set.Ioc (0 : ℝ) 1, |e_s μ| ≤ 1)
    (hpsi : ∀ μ ∈ Set.Ioo (0 : ℝ) 1, ∀ z' ∈ Set.Ioo a b,
      psiKernel κ n z μ z' = if left? then attenuation κ n z μ z z' else attenuation κ n z μ z' z)
    (hatt_pt : ∀ μ ∈ Set.Ioc (0 : ℝ) 1, ∀ z' ∈ Set.Ioo a b,
      (if left? then attenuation κ n z μ z z' else attenuation κ n z μ z' z) =
        e_s μ * Real.exp (-(if left? then ∫ y in a..z', κ y else ∫ y in z'..b, κ y) / η μ))
    (hcs_pt : ∀ μ ∈ Set.Ioc (0 : ℝ) 1, ∀ z' ∈ Set.Ioo a b, charSnellCos n z μ z' = η μ)
    (hS : ∀ z' ∈ Set.Icc 0 Z, ∀ μ', S z' μ' = S0 z' + (μ' ^ 2) • S2 z')
    (hS0_m : ∀ j, AEStronglyMeasurable (fun z' ↦ S0 z' j) (volume.restrict (Set.Ioc 0 Z)))
    (hS2_m : ∀ j, AEStronglyMeasurable (fun z' ↦ S2 z' j) (volume.restrict (Set.Ioc 0 Z)))
    (hS_b : ∀ z' ∈ Set.Ioc 0 Z, ∀ j, |S0 z' j| ≤ CS ∧ |S2 z' j| ≤ CS) (hCS : 0 ≤ CS) :
    let att : ℝ → ℝ → ℝ := fun μ z' ↦
      if left? then attenuation κ n z μ z z' else attenuation κ n z μ z' z
    IntervalIntegrable (fun μ ↦ μ ^ k • ∫ z' in a..b, att μ z' • charSource n S z μ z') volume 0 1 ∧
      IntervalIntegrable (fun z' ↦ directKernel κ n k (-1) z z' • S0 z' +
        directKernel κ n k 1 z z' • S2 z') volume a b ∧
      ∫ μ in (0 : ℝ)..1, μ ^ k • ∫ z' in a..b, att μ z' • charSource n S z μ z' =
        ∫ z' in a..b, (directKernel κ n k (-1) z z' • S0 z' +
          directKernel κ n k 1 z z' • S2 z') ∧
      (∀ μ ∈ Set.Ioc (0 : ℝ) 1,
        IntervalIntegrable (fun z' ↦ att μ z' • charSource n S z μ z') volume a b) := by
  intro att
  have hκ_ab := mono_Icc_kappa h0Z hκ_int ⟨ha, hab.trans hb⟩ ⟨ha.trans hab, hb⟩
  have hκ_nn : ∀ y ∈ Set.Icc a b, 0 ≤ κ y := fun y hy ↦
    hκ₀.le.trans (hκ_lb y ⟨ha.trans hy.1, hy.2.trans hb⟩)
  have hS0m : ∀ j, AEStronglyMeasurable (fun z' ↦ S0 z' j) (volume.restrict (Set.Ioc a b)) :=
    fun j ↦ (hS0_m j).mono_measure (Measure.restrict_mono (Set.Ioc_subset_Ioc ha hb) le_rfl)
  have hS2m : ∀ j, AEStronglyMeasurable (fun z' ↦ S2 z' j) (volume.restrict (Set.Ioc a b)) :=
    fun j ↦ (hS2_m j).mono_measure (Measure.restrict_mono (Set.Ioc_subset_Ioc ha hb) le_rfl)
  have hφ_m : AEStronglyMeasurable (fun μ ↦ μ ^ k * e_s μ) (volume.restrict (Set.Ioc 0 1)) :=
    (continuous_pow k).aestronglyMeasurable.mul he_m
  have hφ_b : ∀ μ ∈ Set.Ioc (0 : ℝ) 1, |μ ^ k * e_s μ| ≤ 1 := fun μ hμ ↦
    (abs_mul _ _).trans_le ((mul_le_mul (show |μ ^ k| ≤ 1 by
      rw [abs_of_nonneg (pow_nonneg hμ.1.le k)]; exact pow_le_one₀ hμ.1.le hμ.2)
      (he_b μ hμ) (abs_nonneg _) zero_le_one).trans_eq (one_mul 1))
  have hbr := directBranch_fubini (S := S) (S0 := S0) (S2 := S2) left? hab hκ₀
    (fun y hy ↦ hκ_lb y ⟨ha.trans hy.1, hy.2.trans hb⟩) hκ_ab hη_cont hη_mem hφ_m hφ_b
    (fun z' hz' ↦ hS z' ⟨ha.trans hz'.1, hz'.2.trans hb⟩) hS0m hS2m
    (fun z' hz' ↦ hS_b z' ⟨ha.trans_lt hz'.1, hz'.2.trans hb⟩) hCS
  have hdk : ∀ p : ℤ, ∀ z' ∈ Set.Ioo a b, (∫ μ in (0 : ℝ)..1, (μ ^ k * e_s μ) *
      (if 0 < η μ then Real.exp (-(if left? then ∫ y in a..z', κ y else ∫ y in z'..b, κ y) /
        η μ) * η μ ^ p else 0)) = directKernel κ n k p z z' := fun p z' hz' ↦ by
    rw [directKernel_apply]
    refine intervalIntegral.integral_congr_Ioo_of_le zero_le_one fun μ hμ ↦ ?_
    rw [hpsi μ hμ z' hz', hatt_pt μ ⟨hμ.1, hμ.2.le⟩ z' hz', hcs_pt μ ⟨hμ.1, hμ.2.le⟩ z' hz']
    split_ifs <;> ring
  have hsrc_pt : ∀ μ ∈ Set.Ioc (0 : ℝ) 1, ∀ z' ∈ Set.Ioo a b, e_s μ •
      (Real.exp (-(if left? then ∫ y in a..z', κ y else ∫ y in z'..b, κ y) / η μ) •
        (if 0 < η μ then (η μ)⁻¹ • S z' (η μ) else 0)) =
      att μ z' • charSource n S z μ z' := fun μ hμ z' hz' ↦ by
    dsimp [att]; rw [hatt_pt μ hμ z' hz', charSource_apply, hcs_pt μ hμ z' hz']
    simp [smul_smul, mul_assoc]
  have hvol := congr_vol_fin2
    (fun μ ↦ μ ^ k • ∫ z' in a..b, att μ z' • charSource n S z μ z') hbr.1 fun μ hμ ↦ by
    rw [mul_smul]; congr 1; rw [← intervalIntegral.integral_smul]
    exact intervalIntegral.integral_congr_Ioo_of_le hab (hsrc_pt μ hμ)
  have hdk_int : IntervalIntegrable (fun z' ↦ directKernel κ n k (-1) z z' • S0 z' +
      directKernel κ n k 1 z z' • S2 z') volume a b :=
    hbr.2.1.congr_uIoo fun z' hz' ↦ by
      rw [Set.uIoo_of_le hab] at hz'; dsimp only; rw [hdk (-1) z' hz', hdk 1 z' hz']
  refine ⟨hvol.1, hdk_int, ?_, fun μ hμ ↦ ?_⟩
  · rw [hvol.2, hbr.2.2]
    exact intervalIntegral.integral_congr_Ioo_of_le hab fun z' hz' ↦ by
      dsimp only; rw [hdk (-1) z' hz', hdk 1 z' hz']
  · exact ((intervalIntegrable_pcBranch_src (S := S) (S0 := S0) (S2 := S2) (c := η μ)
      left? hab hκ_nn hκ_ab (fun z' hz' ↦ hS z' ⟨ha.trans hz'.1, hz'.2.trans hb⟩) hS0m hS2m
      fun z' hz' ↦ hS_b z' ⟨ha.trans_lt hz'.1, hz'.2.trans hb⟩).smul (e_s μ)).congr_uIoo
      fun z' hz' ↦ hsrc_pt μ hμ z' (by rwa [Set.uIoo_of_le hab] at hz')

/-! ### 1. Direct Characteristic Solution -/

/-- Direct (non-interface) characteristic solution, i.e., `gensolCombined` with zero jump
`Δ = 0`. -/
def gensolDirect (κ n : ℝ → ℝ) (I0 IZ : ℝ → Fin 2 → ℝ) (S : ℝ → ℝ → Fin 2 → ℝ)
    (Z z μ : ℝ) : Fin 2 → ℝ :=
  if 0 < μ then attenuation κ n z μ 0 z • I0 (charAngle n z μ 0) +
    ∫ z' in (0 : ℝ)..z, attenuation κ n z μ z' z • charSource n S z μ z'
  else if μ < 0 then attenuation κ n z μ z Z • IZ (charAngle n z μ Z) +
    ∫ z' in z..Z, attenuation κ n z μ z z' • charSource n S z μ z'
  else 0

/-- Definitional unfolding of `gensolDirect`. -/
theorem gensolDirect_def : gensolDirect = fun κ n I0 IZ S Z z μ ↦
    if 0 < μ then attenuation κ n z μ 0 z • I0 (charAngle n z μ 0) +
      ∫ z' in (0 : ℝ)..z, attenuation κ n z μ z' z • charSource n S z μ z'
    else if μ < 0 then attenuation κ n z μ z Z • IZ (charAngle n z μ Z) +
      ∫ z' in z..Z, attenuation κ n z μ z z' • charSource n S z μ z'
    else 0 := (rfl)

/-- Evaluation formula for `gensolDirect`. -/
@[simp, grind =] theorem gensolDirect_apply (κ n : ℝ → ℝ) (I0 IZ : ℝ → Fin 2 → ℝ)
    (S : ℝ → ℝ → Fin 2 → ℝ) (Z z μ : ℝ) :
    gensolDirect κ n I0 IZ S Z z μ =
      if 0 < μ then attenuation κ n z μ 0 z • I0 (charAngle n z μ 0) +
        ∫ z' in (0 : ℝ)..z, attenuation κ n z μ z' z • charSource n S z μ z'
      else if μ < 0 then attenuation κ n z μ z Z • IZ (charAngle n z μ Z) +
        ∫ z' in z..Z, attenuation κ n z μ z z' • charSource n S z μ z'
      else 0 := (rfl)

/-- Splitting `gensolCombined` into `gensolDirect` plus the attenuated Fresnel interface jump. -/
theorem gensolCombined_eq_gensolDirect_add_jump (κ n : ℝ → ℝ) (I0 IZ : ℝ → Fin 2 → ℝ)
    (S Δ : ℝ → ℝ → Fin 2 → ℝ) (Y Z z μ : ℝ) :
    gensolCombined κ n I0 IZ S Δ Y Z z μ = gensolDirect κ n I0 IZ S Z z μ +
      (if Y < z ∧ 0 < μ then attenuation κ n z μ Y z
       else if z < Y ∧ μ < 0 then -attenuation κ n z μ z Y else 0) • Δ z μ := by
  rw [gensolCombined_apply, gensolDirect_apply]
  rcases lt_trichotomy μ 0 with hneg | rfl | hpos
  · simp only [not_lt.mpr hneg.le, hneg, and_false, and_true, ↓reduceIte]
    split_ifs <;> simp [sub_eq_add_neg, neg_smul]
  · simp
  · simp only [hpos, and_true, not_lt.mpr hpos.le, and_false, ↓reduceIte]
    split_ifs <;> simp

/-! ### 2. Direct Moment System and Integrability -/

/-- Full integrability and direct-kernel moment identity for `gensolDirect` on piecewise-constant
refractive layers, also certifying slicewise source integrability on `(0, z)` and `(z, Z)`. -/
theorem gensolDirect_moment_system {Y Z κ₀ CB CS : ℝ} {κ n : ℝ → ℝ} {I0 IZ S0 S2 : ℝ → Fin 2 → ℝ}
    {S : ℝ → ℝ → Fin 2 → ℝ} {nMinus nPlus : ℝ} {k : ℕ} {z : ℝ} (hY : 0 < Y) (hYZ : Y < Z)
    (hz : z ∈ Set.Ioo 0 Y ∪ Set.Ioo Y Z) (hnMinus : 0 < nMinus) (hnPlus : 0 < nPlus)
    (hn : (∀ y, y < Y → n y = nMinus) ∧ (∀ y, Y < y → n y = nPlus)) (hk : Even k)
    (hκ₀ : 0 < κ₀) (hκ_lb : ∀ y ∈ Set.Icc 0 Z, κ₀ ≤ κ y) (hκ_int : IntervalIntegrable κ volume 0 Z)
    (hI0_meas : ∀ i, Measurable (fun μ ↦ I0 μ i)) (hIZ_meas : ∀ i, Measurable (fun μ ↦ IZ μ i))
    (hI0_bdd : ∀ μ ∈ Set.Icc (0 : ℝ) 1, ∀ i, |I0 μ i| ≤ CB)
    (hIZ_bdd : ∀ μ ∈ Set.Icc (-1 : ℝ) 0, ∀ i, |IZ μ i| ≤ CB)
    (hS : ∀ z' ∈ Set.Icc 0 Z, ∀ μ', S z' μ' = S0 z' + (μ' ^ 2) • S2 z')
    (hS0_meas : ∀ j, AEStronglyMeasurable (fun z' ↦ S0 z' j) (volume.restrict (Set.Ioc 0 Z)))
    (hS2_meas : ∀ j, AEStronglyMeasurable (fun z' ↦ S2 z' j) (volume.restrict (Set.Ioc 0 Z)))
    (hS_bdd : ∀ z' ∈ Set.Ioc 0 Z, ∀ j, |S0 z' j| ≤ CS ∧ |S2 z' j| ≤ CS) :
    IntervalIntegrable (fun μ ↦ μ ^ k • gensolDirect κ n I0 IZ S Z z μ) volume (-1) 1 ∧
      IntervalIntegrable (fun z' ↦ directKernel κ n k (-1) z z' • S0 z' +
        directKernel κ n k 1 z z' • S2 z') volume 0 Z ∧
      ∫ μ in (-1 : ℝ)..1, μ ^ k • gensolDirect κ n I0 IZ S Z z μ =
        directBoundaryMoment κ n I0 IZ Z k z + ∫ z' in (0 : ℝ)..Z,
          (directKernel κ n k (-1) z z' • S0 z' + directKernel κ n k 1 z z' • S2 z') ∧
      (∀ μ ∈ Set.Ioc (0 : ℝ) 1,
        IntervalIntegrable (fun z' ↦ attenuation κ n z μ z' z • charSource n S z μ z') volume 0 z ∧
        IntervalIntegrable (fun z' ↦ attenuation κ n z μ z z' • charSource n S z μ z')
          volume z Z) := by
  have h0Z : (0 : ℝ) ≤ Z := (hY.trans hYZ).le
  have hCS : 0 ≤ CS := (abs_nonneg _).trans (hS_bdd Y ⟨hY, hYZ.le⟩ 0).1
  have hκ_nn : ∀ y ∈ Set.Icc 0 Z, 0 ≤ κ y := fun y hy ↦ hκ₀.le.trans (hκ_lb y hy)
  have hsame {a b : ℝ} (left? : Bool) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ Z)
      (hle : if left? then a = z else b = z) (hnz : n z ≠ 0)
      (hn_eq : ∀ y ∈ Set.Ioo a b, n y = n z) :=
    direct_piece_general (e_s := fun _ ↦ 1) (η := id) left? k h0Z ha hab hb hκ₀ hκ_lb hκ_int
      continuous_id (fun _ hμ ↦ ⟨hμ.1.le, hμ.2⟩) aestronglyMeasurable_const (fun _ _ ↦ by norm_num)
      (fun _ _ z' hz' ↦ by
        cases left? <;> simp only [Bool.false_eq_true, ↓reduceIte] at hle ⊢
        · rw [psiKernel_apply, ite_eq_left_iff.mpr fun h ↦ absurd (hle ▸ hz'.2) h]
        · have hgt : z < z' := hle ▸ hz'.1
          rw [psiKernel_apply, ite_eq_right_iff.mpr fun h ↦ absurd hgt h.asymm,
            ite_eq_left_iff.mpr fun h ↦ absurd hgt h])
      (fun μ hμ z' hz' ↦ by
        cases left? <;> simp only [Bool.false_eq_true, ↓reduceIte] at hle ⊢
        · rw [attenuation_apply, one_mul, neg_div]; congr 2
          calc ∫ y in z'..z, κ y / charSnellCos n z μ y
              = ∫ y in z'..z, κ y / μ :=
                  intervalIntegral.integral_congr_Ioo_of_le (hle ▸ hz'.2.le) fun y hy ↦ by
                    rw [charSnellCos_eq_abs_of_eq (hn_eq y ⟨hz'.1.trans hy.1, hle ▸ hy.2⟩) hnz,
                      abs_of_pos hμ.1]
            _ = (∫ y in z'..b, κ y) / μ := by rw [hle, intervalIntegral.integral_div]
        · rw [attenuation_apply, one_mul, neg_div]; congr 2
          calc ∫ y in z..z', κ y / charSnellCos n z μ y
              = ∫ y in z..z', κ y / μ :=
                  intervalIntegral.integral_congr_Ioo_of_le (hle ▸ hz'.1.le) fun y hy ↦ by
                    rw [charSnellCos_eq_abs_of_eq (hn_eq y ⟨hle ▸ hy.1, hy.2.trans hz'.2⟩) hnz,
                      abs_of_pos hμ.1]
            _ = (∫ y in a..z', κ y) / μ := by rw [hle, intervalIntegral.integral_div])
      (fun μ hμ z' hz' ↦ by
        rw [charSnellCos_eq_abs_of_eq (hn_eq z' hz') hnz, abs_of_pos hμ.1]; rfl)
      hS hS0_meas hS2_meas hS_bdd hCS
  have hcross {a b c r : ℝ} (left? : Bool) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ Z)
      (hzI : z ∈ Set.Icc 0 Z) (hcI : c ∈ Set.Icc 0 Z)
      (hord : if left? then z < a ∧ c = a else b < z ∧ c = b)
      (hκ_div : ∀ μ ∈ Set.Ioc (0 : ℝ) 1,
        IntervalIntegrable (fun y ↦ κ y / charSnellCos n z μ y) volume 0 Z)
      (hatt_s : ∀ μ ∈ Set.Ioc (0 : ℝ) 1, (if left? then attenuation κ n z μ z c
        else attenuation κ n z μ c z) = Real.exp (-(if left? then ∫ y in z..c, κ y / μ
        else ∫ y in c..z, κ y / μ)))
      (hatt_c : ∀ μ ∈ Set.Ioc (0 : ℝ) 1, ∀ z' ∈ Set.Ioo a b,
        (if left? then attenuation κ n z μ c z' else attenuation κ n z μ z' c) =
          Real.exp (-(if left? then ∫ y in c..z', κ y / snellCos r μ
          else ∫ y in z'..c, κ y / snellCos r μ)))
      (hcs_c : ∀ μ ∈ Set.Ioc (0 : ℝ) 1, ∀ z' ∈ Set.Ioo a b, charSnellCos n z μ z' = snellCos r μ) :=
    direct_piece_general (e_s := fun μ ↦ Real.exp (-(if left? then ∫ y in z..c, κ y / μ
      else ∫ y in c..z, κ y / μ))) (η := snellCos r) left? k h0Z ha hab hb hκ₀ hκ_lb hκ_int
      (continuous_snellCos r) (fun _ hμ ↦ snellCos_mem_Icc_zero_one ⟨by linarith [hμ.1], hμ.2⟩)
      (by cases left? <;> simp only [Bool.false_eq_true, ↓reduceIte] <;>
        exact aesm_exp_div_fn κ id _ _ measurable_id)
      (fun μ hμ ↦ by
        cases left? <;> simp only [Bool.false_eq_true, ↓reduceIte] at hord ⊢
        · exact abs_exp_div_fn_le_one (hord.2 ▸ hord.1.le)
            (fun y hy ↦ hκ_nn y ⟨hcI.1.trans hy.1, hy.2.trans hzI.2⟩) hμ.1.le
        · exact abs_exp_div_fn_le_one (hord.2 ▸ hord.1.le)
            (fun y hy ↦ hκ_nn y ⟨hzI.1.trans hy.1, hy.2.trans hcI.2⟩) hμ.1.le)
      (fun _ _ z' hz' ↦ by
        cases left? <;> simp only [Bool.false_eq_true, ↓reduceIte] at hord ⊢
        · rw [psiKernel_apply, ite_eq_left_iff.mpr fun h ↦ absurd (hz'.2.trans hord.1) h]
        · have hgt : z < z' := hord.1.trans hz'.1
          rw [psiKernel_apply, ite_eq_right_iff.mpr fun h ↦ absurd hgt h.asymm,
            ite_eq_left_iff.mpr fun h ↦ absurd hgt h])
      (fun μ hμ z' hz' ↦ by
        have hz'm : z' ∈ Set.Icc 0 Z := ⟨(ha.trans_lt hz'.1).le, hz'.2.le.trans hb⟩
        have hdiv := hκ_div μ hμ
        cases left? <;> simp only [Bool.false_eq_true, ↓reduceIte] at hord ⊢
        · have hatt := attenuation_mul (mono_Icc_kappa h0Z hdiv hz'm hcI)
            (mono_Icc_kappa h0Z hdiv hcI hzI)
          have h1 := hatt_s μ hμ; have h2 := hatt_c μ hμ z' hz'
          simp only [Bool.false_eq_true, ↓reduceIte] at h1 h2
          rw [← hatt, mul_comm, h1, h2, hord.2]
          simp only [intervalIntegral.integral_div, neg_div]
        · have hatt := attenuation_mul (mono_Icc_kappa h0Z hdiv hzI hcI)
            (mono_Icc_kappa h0Z hdiv hcI hz'm)
          have h1 := hatt_s μ hμ; have h2 := hatt_c μ hμ z' hz'
          simp only [↓reduceIte] at h1 h2
          rw [← hatt, h1, h2, hord.2]; simp only [intervalIntegral.integral_div, neg_div])
      hcs_c hS hS0_meas hS2_meas hS_bdd hCS
  have hfinish (hbd0 : IntervalIntegrable
        (fun μ ↦ μ ^ k • (attenuation κ n z μ 0 z • I0 (charAngle n z μ 0))) volume 0 1)
      (hbdZ : IntervalIntegrable
        (fun μ ↦ μ ^ k • (attenuation κ n z μ z Z • IZ (charAngle n z (-μ) Z))) volume 0 1)
      (hvp : IntervalIntegrable (fun μ ↦ μ ^ k •
        ∫ z' in (0 : ℝ)..z, attenuation κ n z μ z' z • charSource n S z μ z') volume 0 1 ∧
        ∫ μ in (0 : ℝ)..1, μ ^ k •
          ∫ z' in (0 : ℝ)..z, attenuation κ n z μ z' z • charSource n S z μ z' =
        ∫ z' in (0 : ℝ)..z, (directKernel κ n k (-1) z z' • S0 z' +
          directKernel κ n k 1 z z' • S2 z'))
      (hvn : IntervalIntegrable (fun μ ↦ μ ^ k •
        ∫ z' in z..Z, attenuation κ n z μ z z' • charSource n S z μ z') volume 0 1 ∧
        ∫ μ in (0 : ℝ)..1, μ ^ k •
          ∫ z' in z..Z, attenuation κ n z μ z z' • charSource n S z μ z' =
        ∫ z' in z..Z, (directKernel κ n k (-1) z z' • S0 z' +
          directKernel κ n k 1 z z' • S2 z'))
      (h0 : IntervalIntegrable (fun z' ↦ directKernel κ n k (-1) z z' • S0 z' +
        directKernel κ n k 1 z z' • S2 z') volume 0 z)
      (h1 : IntervalIntegrable (fun z' ↦ directKernel κ n k (-1) z z' • S0 z' +
        directKernel κ n k 1 z z' • S2 z') volume z Z)
      (hsl : ∀ μ ∈ Set.Ioc (0 : ℝ) 1,
        IntervalIntegrable (fun z' ↦ attenuation κ n z μ z' z • charSource n S z μ z') volume 0 z ∧
        IntervalIntegrable (fun z' ↦ attenuation κ n z μ z z' • charSource n S z μ z')
          volume z Z) :
      IntervalIntegrable (fun μ ↦ μ ^ k • gensolDirect κ n I0 IZ S Z z μ) volume (-1) 1 ∧
        IntervalIntegrable (fun z' ↦ directKernel κ n k (-1) z z' • S0 z' +
          directKernel κ n k 1 z z' • S2 z') volume 0 Z ∧
        ∫ μ in (-1 : ℝ)..1, μ ^ k • gensolDirect κ n I0 IZ S Z z μ =
          directBoundaryMoment κ n I0 IZ Z k z + ∫ z' in (0 : ℝ)..Z,
            (directKernel κ n k (-1) z z' • S0 z' + directKernel κ n k 1 z z' • S2 z') ∧
        (∀ μ ∈ Set.Ioc (0 : ℝ) 1,
          IntervalIntegrable (fun z' ↦ attenuation κ n z μ z' z • charSource n S z μ z')
            volume 0 z ∧
          IntervalIntegrable (fun z' ↦ attenuation κ n z μ z z' • charSource n S z μ z')
            volume z Z) := by
    have hpos := congr_vol_fin2 (fun μ ↦ μ ^ k • gensolDirect κ n I0 IZ S Z z μ)
      (hbd0.add hvp.1) fun μ hμ ↦ by simp [gensolDirect_apply, hμ.1, smul_add]
    have hneg := congr_vol_fin2 (fun μ ↦ (-μ) ^ k • gensolDirect κ n I0 IZ S Z z (-μ))
      (hbdZ.add hvn.1) fun μ hμ ↦ by
      have hnegμ : -μ < 0 := neg_lt_zero.mpr hμ.1
      simp only [gensolDirect_apply, not_lt.mpr hnegμ.le, hnegμ, ↓reduceIte, hk.neg_pow,
        smul_add, attenuation_neg_mu]
      congr 2; exact intervalIntegral.integral_congr fun z' _ ↦ by rw [charSource_neg_mu]
    have hsp := integral_split_symm_fin2 hneg.1 hpos.1
    refine ⟨hsp.1, h0.trans h1, ?_, hsl⟩
    rw [hsp.2, hneg.2, hpos.2, intervalIntegral.integral_add hbdZ hvn.1,
      intervalIntegral.integral_add hbd0 hvp.1, hvp.2, hvn.2]
    have hdb : directBoundaryMoment κ n I0 IZ Z k z =
        (∫ μ in (0 : ℝ)..1, μ ^ k • (attenuation κ n z μ 0 z • I0 (charAngle n z μ 0))) +
        (∫ μ in (0 : ℝ)..1, μ ^ k • (attenuation κ n z μ z Z • IZ (charAngle n z (-μ) Z))) := by
      rw [directBoundaryMoment_apply, ← intervalIntegral.integral_add hbd0 hbdZ]
      exact intervalIntegral.integral_congr fun μ _ ↦ by simp [smul_add]
    rw [hdb, ← intervalIntegral.integral_add_adjacent_intervals h0 h1]; abel
  rcases hz with hzlt | hzgt
  · have h0z : (0 : ℝ) ≤ z := hzlt.1.le; have hzY : z ≤ Y := hzlt.2.le
    have hzZ : z ≤ Z := (hzlt.2.trans hYZ).le
    have hnz : n z ≠ 0 := by rw [hn.1 z hzlt.2]; exact hnMinus.ne'
    have hκ_div : ∀ μ ∈ Set.Ioc (0 : ℝ) 1,
        IntervalIntegrable (fun y ↦ κ y / charSnellCos n z μ y) volume 0 Z := fun μ hμ ↦
      intervalIntegrable_div_charSnellCos_pc hY hYZ hκ_int
        (fun y hy ↦ by
          rw [charSnellCos_eq_abs_of_eq ((hn.1 y hy).trans (hn.1 z hzlt.2).symm) hnz,
            abs_of_pos hμ.1])
        (fun y hy ↦ by rw [charSnellCos_apply, hn.1 z hzlt.2, hn.2 y hy])
    have hbd0 := (congr_vol_fin2
        (fun μ ↦ μ ^ k • (attenuation κ n z μ 0 z • I0 (charAngle n z μ 0)))
        (bd_prod_integrable k 1 1 CB h0z le_rfl (fun y hy ↦ hκ_nn y ⟨hy.1, hy.2.trans hzZ⟩)
          (fun y hy ↦ hκ_nn y ⟨hy.1, hy.2.trans h0Z⟩) hI0_meas fun μ hμ i ↦ by
            rw [one_mul, snellCos_one hμ.1.le]; exact hI0_bdd _ ⟨hμ.1.le, hμ.2⟩ i)
        fun μ hμ ↦ by
          rw [attenuation_pc_same h0z hμ.1 hnz
              (fun y hy ↦ (hn.1 y (hy.2.trans hzlt.2)).trans (hn.1 z hzlt.2).symm),
            charAngle_eq_of_eq ((hn.1 0 hY).trans (hn.1 z hzlt.2).symm) hnz,
            intervalIntegral.integral_same, neg_zero, Real.exp_zero, mul_one, one_mul,
            snellCos_one hμ.1.le]).1
    have hbdZ := (congr_vol_fin2
        (fun μ ↦ μ ^ k • (attenuation κ n z μ z Z • IZ (charAngle n z (-μ) Z)))
        (bd_prod_integrable k (-1) (nMinus / nPlus) CB hzY hYZ.le
          (fun y hy ↦ hκ_nn y ⟨h0z.trans hy.1, hy.2.trans hYZ.le⟩)
          (fun y hy ↦ hκ_nn y ⟨hY.le.trans hy.1, hy.2⟩) hIZ_meas fun μ hμ i ↦ by
            have hm := snellCos_mem_Icc_zero_one (r := nMinus / nPlus)
              ⟨by linarith [hμ.1], hμ.2⟩
            rw [neg_one_mul]
            exact hIZ_bdd _ ⟨neg_le_neg hm.2, neg_nonpos.mpr hm.1⟩ i) fun μ hμ ↦ by
      have hnegμ : -μ < 0 := neg_lt_zero.mpr hμ.1
      rw [← attenuation_mul (mono_Icc_kappa h0Z (hκ_div μ hμ) ⟨h0z, hzZ⟩ ⟨hY.le, hYZ.le⟩)
          (mono_Icc_kappa h0Z (hκ_div μ hμ) ⟨hY.le, hYZ.le⟩ ⟨h0Z, le_rfl⟩),
        attenuation_pc_same hzY hμ.1 hnz (fun y hy ↦ (hn.1 y hy.2).trans (hn.1 z hzlt.2).symm),
        attenuation_pc_cross hYZ.le (hn.1 z hzlt.2) (fun y hy ↦ hn.2 y hy.1),
        charAngle_of_neg hnegμ, charSnellCos_neg_mu, charSnellCos_apply, hn.1 z hzlt.2,
        hn.2 Z hYZ, neg_one_mul]).1
    have hp0z := hsame false le_rfl h0z hzZ rfl hnz
      fun y hy ↦ (hn.1 y (hy.2.trans hzlt.2)).trans (hn.1 z hzlt.2).symm
    have hpzY := hsame true h0z hzY hYZ.le rfl hnz
      fun y hy ↦ (hn.1 y hy.2).trans (hn.1 z hzlt.2).symm
    have hpYZ := hcross (r := nMinus / nPlus) true hY.le hYZ.le le_rfl ⟨h0z, hzZ⟩ ⟨hY.le, hYZ.le⟩
      ⟨hzlt.2, rfl⟩ hκ_div
      (fun μ hμ ↦ attenuation_pc_same hzY hμ.1 hnz
        (fun y hy ↦ (hn.1 y hy.2).trans (hn.1 z hzlt.2).symm))
      (fun μ _ z' hz' ↦ attenuation_pc_cross hz'.1.le (hn.1 z hzlt.2) fun y hy ↦ hn.2 y hy.1)
      (fun _ _ z' hz' ↦ by rw [charSnellCos_apply, hn.1 z hzlt.2, hn.2 z' hz'.1])
    have hvol_neg := congr_vol_fin2 (fun μ ↦ μ ^ k •
        ∫ z' in z..Z, attenuation κ n z μ z z' • charSource n S z μ z') (hpzY.1.add hpYZ.1)
        fun μ hμ ↦ by
      have h1 := hpzY.2.2.2 μ hμ; have h2 := hpYZ.2.2.2 μ hμ
      dsimp only at h1 h2 ⊢; simp only [↓reduceIte] at h1 h2 ⊢
      rw [← intervalIntegral.integral_add_adjacent_intervals h1 h2, smul_add]
    exact hfinish hbd0 hbdZ ⟨hp0z.1, hp0z.2.2.1⟩ ⟨hvol_neg.1, by
      rw [hvol_neg.2, intervalIntegral.integral_add hpzY.1 hpYZ.1, hpzY.2.2.1, hpYZ.2.2.1,
        intervalIntegral.integral_add_adjacent_intervals hpzY.2.1 hpYZ.2.1]⟩
      hp0z.2.1 (hpzY.2.1.trans hpYZ.2.1) fun μ hμ ↦ ⟨hp0z.2.2.2 μ hμ,
        (hpzY.2.2.2 μ hμ).trans (hpYZ.2.2.2 μ hμ)⟩
  · have hYz : Y ≤ z := hzgt.1.le; have hzZ : z ≤ Z := hzgt.2.le
    have h0z : (0 : ℝ) ≤ z := hY.le.trans hYz
    have hnz : n z ≠ 0 := by rw [hn.2 z hzgt.1]; exact hnPlus.ne'
    have hκ_div : ∀ μ ∈ Set.Ioc (0 : ℝ) 1,
        IntervalIntegrable (fun y ↦ κ y / charSnellCos n z μ y) volume 0 Z := fun μ hμ ↦
      intervalIntegrable_div_charSnellCos_pc hY hYZ hκ_int
        (fun y hy ↦ by rw [charSnellCos_apply, hn.2 z hzgt.1, hn.1 y hy])
        (fun y hy ↦ by
          rw [charSnellCos_eq_abs_of_eq ((hn.2 y hy).trans (hn.2 z hzgt.1).symm) hnz,
            abs_of_pos hμ.1])
    have hbd0 := (congr_vol_fin2
        (fun μ ↦ μ ^ k • (attenuation κ n z μ 0 z • I0 (charAngle n z μ 0)))
        (bd_prod_integrable k 1 (nPlus / nMinus) CB hYz hY.le
          (fun y hy ↦ hκ_nn y ⟨hY.le.trans hy.1, hy.2.trans hzZ⟩)
          (fun y hy ↦ hκ_nn y ⟨hy.1, hy.2.trans hYZ.le⟩) hI0_meas fun μ hμ i ↦ by
            rw [one_mul]
            exact hI0_bdd _ (snellCos_mem_Icc_zero_one (r := nPlus / nMinus)
              ⟨by linarith [hμ.1], hμ.2⟩) i)
        fun μ hμ ↦ by
          rw [← attenuation_mul (mono_Icc_kappa h0Z (hκ_div μ hμ) ⟨le_rfl, h0Z⟩ ⟨hY.le, hYZ.le⟩)
              (mono_Icc_kappa h0Z (hκ_div μ hμ) ⟨hY.le, hYZ.le⟩ ⟨h0z, hzZ⟩),
            attenuation_pc_cross hY.le (hn.2 z hzgt.1) (fun y hy ↦ hn.1 y hy.2),
            attenuation_pc_same hYz hμ.1 hnz (fun y hy ↦ (hn.2 y hy.1).trans (hn.2 z hzgt.1).symm),
            mul_comm (Real.exp (-∫ y in Y..z, κ y / μ)), charAngle_of_nonneg hμ.1.le,
            charSnellCos_apply, hn.2 z hzgt.1, hn.1 0 hY, one_mul]).1
    have hbdZ := (congr_vol_fin2
        (fun μ ↦ μ ^ k • (attenuation κ n z μ z Z • IZ (charAngle n z (-μ) Z)))
        (bd_prod_integrable k (-1) 1 CB hzZ le_rfl (fun y hy ↦ hκ_nn y ⟨h0z.trans hy.1, hy.2⟩)
          (fun y hy ↦ hκ_nn y ⟨hy.1, hy.2.trans h0Z⟩) hIZ_meas fun μ hμ i ↦ by
            rw [neg_one_mul, snellCos_one hμ.1.le]
            exact hIZ_bdd _ ⟨by linarith [hμ.2], by linarith [hμ.1]⟩ i) fun μ hμ ↦ by
          have hnegμ : -μ < 0 := neg_lt_zero.mpr hμ.1
          rw [attenuation_pc_same hzZ hμ.1 hnz
              (fun y hy ↦ (hn.2 y (hzgt.1.trans hy.1)).trans (hn.2 z hzgt.1).symm),
            charAngle_of_neg hnegμ, charSnellCos_neg_mu,
            charSnellCos_eq_abs_of_eq ((hn.2 Z hYZ).trans (hn.2 z hzgt.1).symm) hnz,
            abs_of_pos hμ.1, intervalIntegral.integral_same, neg_zero, Real.exp_zero, mul_one,
            neg_one_mul, snellCos_one hμ.1.le]).1
    have hp0Y := hcross (r := nPlus / nMinus) false le_rfl hY.le hYZ.le ⟨h0z, hzZ⟩ ⟨hY.le, hYZ.le⟩
      ⟨hzgt.1, rfl⟩ hκ_div
      (fun μ hμ ↦ attenuation_pc_same hYz hμ.1 hnz
        (fun y hy ↦ (hn.2 y hy.1).trans (hn.2 z hzgt.1).symm))
      (fun μ _ z' hz' ↦ attenuation_pc_cross hz'.2.le (hn.2 z hzgt.1) fun y hy ↦ hn.1 y hy.2)
      (fun _ _ z' hz' ↦ by rw [charSnellCos_apply, hn.2 z hzgt.1, hn.1 z' hz'.2])
    have hpYz := hsame false hY.le hYz hzZ rfl hnz
      fun y hy ↦ (hn.2 y hy.1).trans (hn.2 z hzgt.1).symm
    have hpzZ := hsame true h0z hzZ le_rfl rfl hnz
      fun y hy ↦ (hn.2 y (hzgt.1.trans hy.1)).trans (hn.2 z hzgt.1).symm
    have hvol_pos := congr_vol_fin2 (fun μ ↦ μ ^ k •
        ∫ z' in (0 : ℝ)..z, attenuation κ n z μ z' z • charSource n S z μ z') (hp0Y.1.add hpYz.1)
        fun μ hμ ↦ by
      have h1 := hp0Y.2.2.2 μ hμ; have h2 := hpYz.2.2.2 μ hμ
      dsimp only at h1 h2 ⊢; simp only [Bool.false_eq_true, ↓reduceIte] at h1 h2 ⊢
      rw [← intervalIntegral.integral_add_adjacent_intervals h1 h2, smul_add]
    exact hfinish hbd0 hbdZ ⟨hvol_pos.1, by
      rw [hvol_pos.2, intervalIntegral.integral_add hp0Y.1 hpYz.1, hp0Y.2.2.1, hpYz.2.2.1,
        intervalIntegral.integral_add_adjacent_intervals hp0Y.2.1 hpYz.2.1]⟩
      ⟨hpzZ.1, hpzZ.2.2.1⟩ (hp0Y.2.1.trans hpYz.2.1) hpzZ.2.1 fun μ hμ ↦
        ⟨(hp0Y.2.2.2 μ hμ).trans (hpYz.2.2.2 μ hμ), hpzZ.2.2.2 μ hμ⟩

/-- Integrability of `gensolDirect κ n I0 IZ S Z z` on `[-1, 1]` for a piecewise-constant
refractive index. -/
theorem gensolDirect_intervalIntegrable {Y Z κ₀ CB CS : ℝ} {κ n : ℝ → ℝ}
    {I0 IZ S0 S2 : ℝ → Fin 2 → ℝ} {S : ℝ → ℝ → Fin 2 → ℝ} {nMinus nPlus z : ℝ}
    (hY : 0 < Y) (hYZ : Y < Z) (hz : z ∈ Set.Ioo 0 Y ∪ Set.Ioo Y Z) (hnMinus : 0 < nMinus)
    (hnPlus : 0 < nPlus) (hn : (∀ y, y < Y → n y = nMinus) ∧ (∀ y, Y < y → n y = nPlus))
    (hκ₀ : 0 < κ₀) (hκ_lb : ∀ y ∈ Set.Icc 0 Z, κ₀ ≤ κ y) (hκ_int : IntervalIntegrable κ volume 0 Z)
    (hI0_meas : ∀ i, Measurable (fun μ ↦ I0 μ i)) (hIZ_meas : ∀ i, Measurable (fun μ ↦ IZ μ i))
    (hI0_bdd : ∀ μ ∈ Set.Icc (0 : ℝ) 1, ∀ i, |I0 μ i| ≤ CB)
    (hIZ_bdd : ∀ μ ∈ Set.Icc (-1 : ℝ) 0, ∀ i, |IZ μ i| ≤ CB)
    (hS : ∀ z' ∈ Set.Icc 0 Z, ∀ μ', S z' μ' = S0 z' + (μ' ^ 2) • S2 z')
    (hS0_meas : ∀ j, AEStronglyMeasurable (fun z' ↦ S0 z' j) (volume.restrict (Set.Ioc 0 Z)))
    (hS2_meas : ∀ j, AEStronglyMeasurable (fun z' ↦ S2 z' j) (volume.restrict (Set.Ioc 0 Z)))
    (hS_bdd : ∀ z' ∈ Set.Ioc 0 Z, ∀ j, |S0 z' j| ≤ CS ∧ |S2 z' j| ≤ CS) :
    IntervalIntegrable (gensolDirect κ n I0 IZ S Z z) volume (-1) 1 := by
  simpa only [pow_zero, one_smul] using (gensolDirect_moment_system (k := 0) hY hYZ hz
    hnMinus hnPlus
    hn Even.zero hκ₀ hκ_lb hκ_int hI0_meas hIZ_meas hI0_bdd hIZ_bdd hS hS0_meas hS2_meas hS_bdd).1

/-- Direct half-moment integral identity for piecewise-constant `n` and even `k`. -/
theorem halfMoment_gensolDirect_eq {Y Z κ₀ CB CS : ℝ} {κ n : ℝ → ℝ}
    {I0 IZ S0 S2 : ℝ → Fin 2 → ℝ} {S : ℝ → ℝ → Fin 2 → ℝ} {nMinus nPlus : ℝ} {k : ℕ} {z : ℝ}
    (hY : 0 < Y) (hYZ : Y < Z) (hz : z ∈ Set.Ioo 0 Y ∪ Set.Ioo Y Z) (hnMinus : 0 < nMinus)
    (hnPlus : 0 < nPlus) (hn : (∀ y, y < Y → n y = nMinus) ∧ (∀ y, Y < y → n y = nPlus))
    (hk : Even k) (hκ₀ : 0 < κ₀) (hκ_lb : ∀ y ∈ Set.Icc 0 Z, κ₀ ≤ κ y)
    (hκ_int : IntervalIntegrable κ volume 0 Z)
    (hI0_meas : ∀ i, Measurable (fun μ ↦ I0 μ i)) (hIZ_meas : ∀ i, Measurable (fun μ ↦ IZ μ i))
    (hI0_bdd : ∀ μ ∈ Set.Icc (0 : ℝ) 1, ∀ i, |I0 μ i| ≤ CB)
    (hIZ_bdd : ∀ μ ∈ Set.Icc (-1 : ℝ) 0, ∀ i, |IZ μ i| ≤ CB)
    (hS : ∀ z' ∈ Set.Icc 0 Z, ∀ μ', S z' μ' = S0 z' + (μ' ^ 2) • S2 z')
    (hS0_meas : ∀ j, AEStronglyMeasurable (fun z' ↦ S0 z' j) (volume.restrict (Set.Ioc 0 Z)))
    (hS2_meas : ∀ j, AEStronglyMeasurable (fun z' ↦ S2 z' j) (volume.restrict (Set.Ioc 0 Z)))
    (hS_bdd : ∀ z' ∈ Set.Ioc 0 Z, ∀ j, |S0 z' j| ≤ CS ∧ |S2 z' j| ≤ CS) :
    halfMoment (gensolDirect κ n I0 IZ S Z z) k =
      (1 / 2 : ℝ) • directBoundaryMoment κ n I0 IZ Z k z +
      (1 / 2 : ℝ) • ∫ z' in (0 : ℝ)..Z,
        (directKernel κ n k (-1) z z' • S0 z' + directKernel κ n k 1 z z' • S2 z') := by
  rw [halfMoment_apply, (gensolDirect_moment_system hY hYZ hz hnMinus hnPlus hn hk hκ₀ hκ_lb
    hκ_int hI0_meas hIZ_meas hI0_bdd hIZ_bdd hS hS0_meas hS2_meas hS_bdd).2.2.1, smul_add]

end
end Papers.arxiv_2407_02108
