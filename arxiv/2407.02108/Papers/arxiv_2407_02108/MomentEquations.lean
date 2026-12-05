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

public import Papers.arxiv_2407_02108.DirectMoments

import Mathlib.MeasureTheory.SpecificCodomains.Pi
import Mathlib.Tactic.FinCases

/-!
# Moment Integral Equations with Fresnel Interface Jump (Sections 8 & 9.1)

Formalization of the full coupled Fresnel moment integral equations (`\eqref{J0}`, `K_k`,
`\eqref{JKp}`) and the Section 9.1 "Important Observation" (`NotesVRRTE3.tex:863-947, 987-989`) for
Olivier Pironneau, *"Numerical Simulation of Polarized Light and Temperature with a Refractive
Interface"* (`arXiv:2407.02108`), using standard Lean axioms:

1. Piecewise-constant `IntervalIntegrable` certificates for `fresnelMomentKernel`, `pcJumpGeneral`,
   and `gensolCombined` on `[-1, 1]` and `[0, Z]`.
2. General half-moment identity `halfMoment_gensolCombined_general_eq`, repaired `[I, Q]^T` moment
   equations `halfMoment_gensolCombined_iq_eq` (including `directBoundaryMoment`, `eta^(-1)` for
   `S_0`, and `eta^1` for `S_2`), and decoupled `[I_l, I_r]^T` equations
   `halfMoment_gensolCombined_ilIr_eq`.
3. Basis transport under `ilIrToIQMatrix`: `ilIrToIQMatrix_mulVec_gensolCombined` and
   `halfMoment_gensolCombined_ilIrToIQ`.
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

private lemma mono_Icc_kappa {κ : ℝ → ℝ} {a b p q : ℝ} (hab : a ≤ b)
    (hκ : IntervalIntegrable κ volume a b) (hp : p ∈ Set.Icc a b) (hq : q ∈ Set.Icc a b) :
    IntervalIntegrable κ volume p q :=
  hκ.mono_set (Set.uIcc_subset_uIcc (by rwa [Set.uIcc_of_le hab]) (by rwa [Set.uIcc_of_le hab]))

private lemma continuous_snellCos (r : ℝ) : Continuous (snellCos r) := by
  rw [show snellCos r = fun μ ↦ Real.sqrt (1 - r ^ 2 * (1 - μ ^ 2)) from
    funext (snellCos_apply r)]
  fun_prop

private lemma snellCos_mem_Icc_zero_one {r μ : ℝ} (hμ : μ ∈ Set.Icc (-1 : ℝ) 1) :
    snellCos r μ ∈ Set.Icc (0 : ℝ) 1 := by
  refine ⟨snellCos_nonneg r μ, ?_⟩; rw [snellCos_apply, Real.sqrt_le_one]
  nlinarith [sq_nonneg r, show 0 ≤ 1 - μ ^ 2 by nlinarith [hμ.1, hμ.2] ]

private lemma aesm_exp_div_fn {κ η : ℝ → ℝ} (c d : ℝ) (hη : Measurable η) :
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

private lemma sub_one_aesm {M : ℝ → Matrix (Fin 2) (Fin 2) ℝ}
    (hM : ∀ i j, AEStronglyMeasurable (fun μ ↦ M μ i j) (volume.restrict (Set.Ioc 0 1))) :
    ∀ i j, AEStronglyMeasurable (fun μ ↦ (M μ - 1) i j) (volume.restrict (Set.Ioc 0 1)) :=
  fun i j ↦ (hM i j).sub aestronglyMeasurable_const

private lemma sub_one_bdd {M : ℝ → Matrix (Fin 2) (Fin 2) ℝ} {CM : ℝ}
    (hM : ∀ μ ∈ Set.Ioc (0 : ℝ) 1, ∀ i j, |M μ i j| ≤ CM) :
    ∀ μ ∈ Set.Ioc (0 : ℝ) 1, ∀ i j, |(M μ - 1) i j| ≤ CM + 1 := fun μ hμ i j ↦ by
  have h1 : |(1 : Matrix (Fin 2) (Fin 2) ℝ) i j| ≤ 1 := by
    simp only [Matrix.one_apply]; split_ifs <;> norm_num
  exact (abs_sub _ _).trans (add_le_add (hM μ hμ i j) h1)

private lemma fresnelMomentKernel_src_int {Xpm Ypm Xmp Ymp : ℝ → Matrix (Fin 2) (Fin 2) ℝ}
    {nMinus nPlus Y Z κ₀ CM CS : ℝ} {κ : ℝ → ℝ} {S0 S2 : ℝ → Fin 2 → ℝ} {k : ℕ} {z : ℝ}
    (hY : 0 < Y) (hYZ : Y < Z) (hz : z ∈ Set.Ioo 0 Y ∪ Set.Ioo Y Z) (hκ₀ : 0 < κ₀)
    (hκ_lb : ∀ y ∈ Set.Icc 0 Z, κ₀ ≤ κ y) (hκ_int : IntervalIntegrable κ volume 0 Z)
    (hXpm_m : ∀ i j, AEStronglyMeasurable (fun μ ↦ Xpm μ i j) (volume.restrict (Set.Ioc 0 1)))
    (hYpm_m : ∀ i j, AEStronglyMeasurable (fun μ ↦ Ypm μ i j) (volume.restrict (Set.Ioc 0 1)))
    (hXmp_m : ∀ i j, AEStronglyMeasurable (fun μ ↦ Xmp μ i j) (volume.restrict (Set.Ioc 0 1)))
    (hYmp_m : ∀ i j, AEStronglyMeasurable (fun μ ↦ Ymp μ i j) (volume.restrict (Set.Ioc 0 1)))
    (hXpm_b : ∀ μ ∈ Set.Ioc (0 : ℝ) 1, ∀ i j, |Xpm μ i j| ≤ CM)
    (hYpm_b : ∀ μ ∈ Set.Ioc (0 : ℝ) 1, ∀ i j, |Ypm μ i j| ≤ CM)
    (hXmp_b : ∀ μ ∈ Set.Ioc (0 : ℝ) 1, ∀ i j, |Xmp μ i j| ≤ CM)
    (hYmp_b : ∀ μ ∈ Set.Ioc (0 : ℝ) 1, ∀ i j, |Ymp μ i j| ≤ CM)
    (hS0_m : ∀ j, AEStronglyMeasurable (fun z' ↦ S0 z' j) (volume.restrict (Set.Ioc 0 Z)))
    (hS2_m : ∀ j, AEStronglyMeasurable (fun z' ↦ S2 z' j) (volume.restrict (Set.Ioc 0 Z)))
    (hS_b : ∀ z' ∈ Set.Ioc 0 Z, ∀ j, |S0 z' j| ≤ CS ∧ |S2 z' j| ≤ CS) :
    let Zk := fresnelMomentKernel Xpm Ypm Xmp Ymp nMinus nPlus κ Y Z k
    IntervalIntegrable (fun z' ↦ Zk (-1) z z' *ᵥ S0 z' + Zk 1 z z' *ᵥ S2 z') volume 0 Z := by
  intro Zk
  have h0Z : (0 : ℝ) ≤ Z := (hY.trans hYZ).le
  have hCS : 0 ≤ CS := (abs_nonneg _).trans (hS_b Y ⟨hY, hYZ.le⟩ 0).1
  have hκ_nn : ∀ y ∈ Set.Icc 0 Z, 0 ≤ κ y := fun y hy ↦ hκ₀.le.trans (hκ_lb y hy)
  have hpiece {a b c d CM' : ℝ} (left? : Bool) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ Z)
      (hcd : c ≤ d) (hc : 0 ≤ c) (hd : d ≤ Z) {η : ℝ → ℝ} (hη_c : Continuous η)
      (hη_m : ∀ μ ∈ Set.Ioc (0 : ℝ) 1, η μ ∈ Set.Icc (0 : ℝ) 1)
      {M : ℝ → Matrix (Fin 2) (Fin 2) ℝ}
      (hM_m : ∀ i j, AEStronglyMeasurable (fun μ ↦ M μ i j) (volume.restrict (Set.Ioc 0 1)))
      (hM_b : ∀ μ ∈ Set.Ioc (0 : ℝ) 1, ∀ i j, |M μ i j| ≤ CM')
      (heq : ∀ p : ℤ, ∀ z' ∈ Set.Ioo a b, ∀ i j, Zk p z z' i j = ∫ μ in (0 : ℝ)..1,
        (μ ^ k * Real.exp (-∫ y in c..d, κ y / μ)) * (if 0 < η μ then
          Real.exp (-(if left? then ∫ y in a..z', κ y else ∫ y in z'..b, κ y) / η μ) *
          η μ ^ p else 0) * M μ i j) :
      IntervalIntegrable (fun z' ↦ Zk (-1) z z' *ᵥ S0 z' + Zk 1 z z' *ᵥ S2 z') volume a b := by
    have he_m : AEStronglyMeasurable (fun μ ↦ μ ^ k * Real.exp (-∫ y in c..d, κ y / μ))
        (volume.restrict (Set.Ioc 0 1)) :=
      (continuous_pow k).aestronglyMeasurable.mul (aesm_exp_div_fn c d measurable_id)
    have he_b : ∀ μ ∈ Set.Ioc (0 : ℝ) 1, |μ ^ k * Real.exp (-∫ y in c..d, κ y / μ)| ≤ 1 :=
      fun μ hμ ↦ (abs_mul _ _).trans_le ((mul_le_mul (show |μ ^ k| ≤ 1 by
        rw [abs_of_nonneg (pow_nonneg hμ.1.le k)]; exact pow_le_one₀ hμ.1.le hμ.2)
        (abs_exp_div_fn_le_one hcd (fun y hy ↦ hκ_nn y ⟨hc.trans hy.1, hy.2.trans hd⟩) hμ.1.le)
        (abs_nonneg _) zero_le_one).trans_eq (one_mul 1))
    have hκ_ab := mono_Icc_kappa h0Z hκ_int ⟨ha, hab.trans hb⟩ ⟨ha.trans hab, hb⟩
    have hk0 := snellExpKernel_mulVec_intervalIntegrable (p := -1) left? hab hκ₀ (Or.inl rfl)
      (fun y hy ↦ hκ_lb y ⟨ha.trans hy.1, hy.2.trans hb⟩) hκ_ab hη_c hη_m he_m he_b hM_m hM_b
      (fun j ↦ (hS0_m j).mono_measure (Measure.restrict_mono (Set.Ioc_subset_Ioc ha hb) le_rfl))
      (fun z' hz' j ↦ (hS_b z' ⟨ha.trans_lt hz'.1, hz'.2.trans hb⟩ j).1) hCS
    have hk1 := snellExpKernel_mulVec_intervalIntegrable (p := 1) left? hab hκ₀ (Or.inr rfl)
      (fun y hy ↦ hκ_lb y ⟨ha.trans hy.1, hy.2.trans hb⟩) hκ_ab hη_c hη_m he_m he_b hM_m hM_b
      (fun j ↦ (hS2_m j).mono_measure (Measure.restrict_mono (Set.Ioc_subset_Ioc ha hb) le_rfl))
      (fun z' hz' j ↦ (hS_b z' ⟨ha.trans_lt hz'.1, hz'.2.trans hb⟩ j).2) hCS
    exact (hk0.add hk1).congr_uIoo fun z' hz' ↦ by
      rw [Set.uIoo_of_le hab] at hz'
      have hm (p : ℤ) : (Matrix.of fun i j ↦ ∫ μ in (0 : ℝ)..1,
          (μ ^ k * Real.exp (-∫ y in c..d, κ y / μ)) * (if 0 < η μ then Real.exp
            (-(if left? then ∫ y in a..z', κ y else ∫ y in z'..b, κ y) / η μ) * η μ ^ p else 0) *
            M μ i j) = Zk p z z' := by ext i j; rw [Matrix.of_apply, heq p z' hz' i j]
      dsimp only; rw [hm (-1), hm 1]
  rcases hz with hzlt | hzgt
  · refine (hpiece false le_rfl hY.le hYZ.le hzlt.2.le hzlt.1.le hYZ.le continuous_id
      (fun _ hμ ↦ ⟨hμ.1.le, hμ.2⟩) hXmp_m hXmp_b fun p z' hz' i j ↦ by
        simp only [Zk, fresnelMomentKernel_apply, not_lt.mpr hzlt.2.le, hzlt.2, hz'.2,
          ↓reduceIte, id_eq]
        refine intervalIntegral.integral_congr_Ioo_of_le zero_le_one fun μ hμ ↦ ?_
        simp only [hμ.1, ↓reduceIte, Bool.false_eq_true, intervalIntegral.integral_div, neg_div]
        ring).trans
      (hpiece true hY.le hYZ.le le_rfl hzlt.2.le hzlt.1.le hYZ.le
        (continuous_snellCos (nMinus / nPlus))
        (fun _ hμ ↦ snellCos_mem_Icc_zero_one ⟨by linarith [hμ.1], hμ.2⟩)
        (sub_one_aesm hYmp_m) (sub_one_bdd hYmp_b) fun p z' hz' i j ↦ by
          simp only [Zk, fresnelMomentKernel_apply, not_lt.mpr hzlt.2.le, hzlt.2,
            not_lt.mpr hz'.1.le, hz'.1, ↓reduceIte]
          refine intervalIntegral.integral_congr fun μ _ ↦ ?_
          by_cases hη : 0 < snellCos (nMinus / nPlus) μ
          · simp only [hη, ↓reduceIte, intervalIntegral.integral_div, neg_div]; ring
          · simp only [hη, ↓reduceIte, mul_zero, zero_mul])
  · refine (hpiece false le_rfl hY.le hYZ.le hzgt.1.le hY.le hzgt.2.le
      (continuous_snellCos (nPlus / nMinus))
      (fun _ hμ ↦ snellCos_mem_Icc_zero_one ⟨by linarith [hμ.1], hμ.2⟩)
      (sub_one_aesm hYpm_m) (sub_one_bdd hYpm_b) fun p z' hz' i j ↦ by
        simp only [Zk, fresnelMomentKernel_apply, hzgt.1, not_lt.mpr hz'.2.le, hz'.2,
          ↓reduceIte, Bool.false_eq_true]
        refine intervalIntegral.integral_congr fun μ _ ↦ ?_
        by_cases hη : 0 < snellCos (nPlus / nMinus) μ
        · simp only [hη, ↓reduceIte, intervalIntegral.integral_div, neg_div]
          ring
        · simp only [hη, ↓reduceIte, mul_zero, zero_mul]).trans
      (hpiece true hY.le hYZ.le le_rfl hzgt.1.le hY.le hzgt.2.le continuous_id
        (fun _ hμ ↦ ⟨hμ.1.le, hμ.2⟩) hXpm_m hXpm_b fun p z' hz' i j ↦ by
          simp only [Zk, fresnelMomentKernel_apply, hzgt.1, hz'.1, ↓reduceIte, id_eq]
          refine intervalIntegral.integral_congr_Ioo_of_le zero_le_one fun μ hμ ↦ ?_
          simp only [hμ.1, ↓reduceIte, intervalIntegral.integral_div, neg_div]; ring)

private lemma pcJumpGeneral_int {Xpm Ypm Xmp Ymp : ℝ → Matrix (Fin 2) (Fin 2) ℝ}
    {nMinus nPlus Y Z κ₀ CM CB CS : ℝ} {κ n : ℝ → ℝ} {I0 IZ S0 S2 : ℝ → Fin 2 → ℝ}
    {S : ℝ → ℝ → Fin 2 → ℝ} {z : ℝ} (hY : 0 < Y) (hYZ : Y < Z)
    (hz : z ∈ Set.Ioo 0 Y ∪ Set.Ioo Y Z) (hnMinus : 0 < nMinus) (hnPlus : 0 < nPlus)
    (hn : (∀ y, y < Y → n y = nMinus) ∧ (∀ y, Y < y → n y = nPlus)) (hκ₀ : 0 < κ₀)
    (hκ_lb : ∀ y ∈ Set.Icc 0 Z, κ₀ ≤ κ y) (hκ_int : IntervalIntegrable κ volume 0 Z)
    (hXpm_m : ∀ i j, AEStronglyMeasurable (fun μ ↦ Xpm μ i j) (volume.restrict (Set.Ioc 0 1)))
    (hYpm_m : ∀ i j, AEStronglyMeasurable (fun μ ↦ Ypm μ i j) (volume.restrict (Set.Ioc 0 1)))
    (hXmp_m : ∀ i j, AEStronglyMeasurable (fun μ ↦ Xmp μ i j) (volume.restrict (Set.Ioc 0 1)))
    (hYmp_m : ∀ i j, AEStronglyMeasurable (fun μ ↦ Ymp μ i j) (volume.restrict (Set.Ioc 0 1)))
    (hXpm_b : ∀ μ ∈ Set.Ioc (0 : ℝ) 1, ∀ i j, |Xpm μ i j| ≤ CM)
    (hYpm_b : ∀ μ ∈ Set.Ioc (0 : ℝ) 1, ∀ i j, |Ypm μ i j| ≤ CM)
    (hXmp_b : ∀ μ ∈ Set.Ioc (0 : ℝ) 1, ∀ i j, |Xmp μ i j| ≤ CM)
    (hYmp_b : ∀ μ ∈ Set.Ioc (0 : ℝ) 1, ∀ i j, |Ymp μ i j| ≤ CM)
    (hI0_m : ∀ i, Measurable (fun μ ↦ I0 μ i)) (hIZ_m : ∀ i, Measurable (fun μ ↦ IZ μ i))
    (hI0_b : ∀ μ ∈ Set.Icc (0 : ℝ) 1, ∀ i, |I0 μ i| ≤ CB)
    (hIZ_b : ∀ μ ∈ Set.Icc (-1 : ℝ) 0, ∀ i, |IZ μ i| ≤ CB)
    (hS : ∀ z' ∈ Set.Icc 0 Z, ∀ μ', S z' μ' = S0 z' + (μ' ^ 2) • S2 z')
    (hS0_m : ∀ j, AEStronglyMeasurable (fun z' ↦ S0 z' j) (volume.restrict (Set.Ioc 0 Z)))
    (hS2_m : ∀ j, AEStronglyMeasurable (fun z' ↦ S2 z' j) (volume.restrict (Set.Ioc 0 Z)))
    (hS_b : ∀ z' ∈ Set.Ioc 0 Z, ∀ j, |S0 z' j| ≤ CS ∧ |S2 z' j| ≤ CS) :
    let Δ := pcJumpGeneral Xpm Ypm Xmp Ymp κ I0 IZ S nMinus nPlus Y Z
    IntervalIntegrable (fun μ ↦ (if Y < z ∧ 0 < μ then attenuation κ n z μ Y z
      else if z < Y ∧ μ < 0 then -attenuation κ n z μ z Y else 0) • Δ μ) volume (-1) 1 := by
  intro Δ
  have h0Z : (0 : ℝ) ≤ Z := (hY.trans hYZ).le
  have hCS : 0 ≤ CS := (abs_nonneg _).trans (hS_b Y ⟨hY, hYZ.le⟩ 0).1
  have hκ_nn : ∀ y ∈ Set.Icc 0 Z, 0 ≤ κ y := fun y hy ↦ hκ₀.le.trans (hκ_lb y hy)
  have hκ0Y := mono_Icc_kappa h0Z hκ_int ⟨le_rfl, h0Z⟩ ⟨hY.le, hYZ.le⟩
  have hκYZ := mono_Icc_kappa h0Z hκ_int ⟨hY.le, hYZ.le⟩ ⟨h0Z, le_rfl⟩
  have hS0m0Y (j : Fin 2) :=
    (hS0_m j).mono_measure (Measure.restrict_mono (Set.Ioc_subset_Ioc_right hYZ.le) le_rfl)
  have hS2m0Y (j : Fin 2) :=
    (hS2_m j).mono_measure (Measure.restrict_mono (Set.Ioc_subset_Ioc_right hYZ.le) le_rfl)
  have hS0mYZ (j : Fin 2) :=
    (hS0_m j).mono_measure (Measure.restrict_mono (Set.Ioc_subset_Ioc_left hY.le) le_rfl)
  have hS2mYZ (j : Fin 2) :=
    (hS2_m j).mono_measure (Measure.restrict_mono (Set.Ioc_subset_Ioc_left hY.le) le_rfl)
  let f : ℝ → Fin 2 → ℝ := fun μ ↦ (if Y < z ∧ 0 < μ then attenuation κ n z μ Y z
    else if z < Y ∧ μ < 0 then -attenuation κ n z μ z Y else 0) • Δ μ
  rcases hz with hzlt | hzgt
  · have hz_int : IntervalIntegrable f volume 0 1 :=
      (IntervalIntegrable.zero :
        IntervalIntegrable (fun _ : ℝ ↦ (0 : Fin 2 → ℝ)) volume 0 1).congr_uIoo
          fun μ hμ ↦ by
            rw [Set.uIoo_of_le zero_le_one] at hμ
            simp [f, not_lt.mpr hzlt.2.le, not_lt.mpr hμ.1.le]
    have he_m := aesm_exp_div_fn (κ := κ) (η := id) z Y measurable_id
    have he_b : ∀ μ ∈ Set.Ioc (0 : ℝ) 1, |Real.exp (-∫ y in z..Y, κ y / μ)| ≤ 1 := fun μ hμ ↦
      abs_exp_div_fn_le_one hzlt.2.le
        (fun y hy ↦ hκ_nn y ⟨hzlt.1.le.trans hy.1, hy.2.trans hYZ.le⟩) hμ.1.le
    have hb1 := pcBranch_mulVec_intervalIntegrable (S := S) (S0 := S0) (S2 := S2) false hY.le hκ₀
      (fun y hy ↦ hκ_lb y ⟨hy.1, hy.2.trans hYZ.le⟩) hκ0Y continuous_id
      (fun _ hμ ↦ ⟨hμ.1.le, hμ.2⟩) he_m he_b hXmp_m hXmp_b hI0_m
      (fun μ hμ i ↦ by simpa using hI0_b μ hμ i) (fun z' hz' ↦ hS z' ⟨hz'.1, hz'.2.trans hYZ.le⟩)
      hS0m0Y hS2m0Y (fun z' hz' ↦ hS_b z' ⟨hz'.1, hz'.2.trans hYZ.le⟩) hCS
    have hb2 := pcBranch_mulVec_intervalIntegrable (S := S) (S0 := S0) (S2 := S2) true hYZ.le hκ₀
      (fun y hy ↦ hκ_lb y ⟨hY.le.trans hy.1, hy.2⟩) hκYZ (continuous_snellCos (nMinus / nPlus))
      (fun _ hμ ↦ snellCos_mem_Icc_zero_one ⟨by linarith [hμ.1], hμ.2⟩) he_m he_b
      (sub_one_aesm hYmp_m) (sub_one_bdd hYmp_b) hIZ_m
      (fun μ hμ i ↦ by simpa using hIZ_b (-μ) ⟨neg_le_neg hμ.2, neg_nonpos.mpr hμ.1⟩ i)
      (fun z' hz' ↦ hS z' ⟨hY.le.trans hz'.1, hz'.2⟩) hS0mYZ hS2mYZ
      (fun z' hz' ↦ hS_b z' ⟨hY.trans hz'.1, hz'.2⟩) hCS
    have hneg : IntervalIntegrable (fun μ ↦ f (-μ)) volume 0 1 := (hb1.add hb2).congr_uIoo
      fun μ hμ ↦ by
        rw [Set.uIoo_of_le zero_le_one] at hμ
        have hnz : n z ≠ 0 := by rw [hn.1 z hzlt.2]; exact hnMinus.ne'
        have hatt := attenuation_pc_same (κ := κ) hzlt.2.le hμ.1 hnz
          fun y hy ↦ (hn.1 y hy.2).trans (hn.1 z hzlt.2).symm
        simp only [f, not_lt.mpr (neg_lt_zero.mpr hμ.1).le, and_false, hzlt.2,
          neg_lt_zero.mpr hμ.1, and_self, ↓reduceIte, neg_smul, smul_neg, neg_neg,
          attenuation_neg_mu, hatt, Δ, pcJumpGeneral_apply, id_eq, eq_self, Bool.false_eq_true,
          smul_add]; abel
    exact (integral_split_symm_fin2 hneg hz_int).1
  · have hz_int : IntervalIntegrable (fun μ ↦ f (-μ)) volume 0 1 :=
      (IntervalIntegrable.zero :
        IntervalIntegrable (fun _ : ℝ ↦ (0 : Fin 2 → ℝ)) volume 0 1).congr_uIoo
          fun μ hμ ↦ by
            rw [Set.uIoo_of_le zero_le_one] at hμ
            simp [f, not_lt.mpr hzgt.1.le, not_lt.mpr (neg_lt_zero.mpr hμ.1).le]
    have he_m := aesm_exp_div_fn (κ := κ) (η := id) Y z measurable_id
    have he_b : ∀ μ ∈ Set.Ioc (0 : ℝ) 1, |Real.exp (-∫ y in Y..z, κ y / μ)| ≤ 1 := fun μ hμ ↦
      abs_exp_div_fn_le_one hzgt.1.le
        (fun y hy ↦ hκ_nn y ⟨hY.le.trans hy.1, hy.2.trans hzgt.2.le⟩) hμ.1.le
    have hb1 := pcBranch_mulVec_intervalIntegrable (S := S) (S0 := S0) (S2 := S2) true hYZ.le hκ₀
      (fun y hy ↦ hκ_lb y ⟨hY.le.trans hy.1, hy.2⟩) hκYZ continuous_id
      (fun _ hμ ↦ ⟨hμ.1.le, hμ.2⟩) he_m he_b hXpm_m hXpm_b hIZ_m
      (fun μ hμ i ↦ by simpa using hIZ_b (-μ) ⟨neg_le_neg hμ.2, neg_nonpos.mpr hμ.1⟩ i)
      (fun z' hz' ↦ hS z' ⟨hY.le.trans hz'.1, hz'.2⟩) hS0mYZ hS2mYZ
      (fun z' hz' ↦ hS_b z' ⟨hY.trans hz'.1, hz'.2⟩) hCS
    have hb2 := pcBranch_mulVec_intervalIntegrable (S := S) (S0 := S0) (S2 := S2) false hY.le hκ₀
      (fun y hy ↦ hκ_lb y ⟨hy.1, hy.2.trans hYZ.le⟩) hκ0Y (continuous_snellCos (nPlus / nMinus))
      (fun _ hμ ↦ snellCos_mem_Icc_zero_one ⟨by linarith [hμ.1], hμ.2⟩) he_m he_b
      (sub_one_aesm hYpm_m) (sub_one_bdd hYpm_b) hI0_m
      (fun μ hμ i ↦ by simpa using hI0_b μ hμ i) (fun z' hz' ↦ hS z' ⟨hz'.1, hz'.2.trans hYZ.le⟩)
      hS0m0Y hS2m0Y (fun z' hz' ↦ hS_b z' ⟨hz'.1, hz'.2.trans hYZ.le⟩) hCS
    have hpos : IntervalIntegrable f volume 0 1 := (hb1.add hb2).congr_uIoo fun μ hμ ↦ by
      rw [Set.uIoo_of_le zero_le_one] at hμ
      have hnz : n z ≠ 0 := by rw [hn.2 z hzgt.1]; exact hnPlus.ne'
      have hatt := attenuation_pc_same (κ := κ) hzgt.1.le hμ.1 hnz
        fun y hy ↦ (hn.2 y hy.1).trans (hn.2 z hzgt.1).symm
      simp only [f, hzgt.1, hμ.1, and_self, ↓reduceIte, hatt, Δ, pcJumpGeneral_apply, id_eq,
        eq_self, Bool.false_eq_true, smul_add]
    exact (integral_split_symm_fin2 hz_int hpos).1

/-- Integrability of `gensolCombined` on `[-1, 1]` with jump `pcJumpGeneral`. -/
theorem gensolCombined_intervalIntegrable {Xpm Ypm Xmp Ymp : ℝ → Matrix (Fin 2) (Fin 2) ℝ}
    {Y Z κ₀ CM CB CS : ℝ} {κ n : ℝ → ℝ} {I0 IZ S0 S2 : ℝ → Fin 2 → ℝ}
    {S : ℝ → ℝ → Fin 2 → ℝ} {nMinus nPlus z : ℝ}
    (hY : 0 < Y) (hYZ : Y < Z) (hz : z ∈ Set.Ioo 0 Y ∪ Set.Ioo Y Z)
    (hnMinus : 0 < nMinus) (hnPlus : 0 < nPlus)
    (hn : (∀ y, y < Y → n y = nMinus) ∧ (∀ y, Y < y → n y = nPlus))
    (hκ₀ : 0 < κ₀) (hκ_lb : ∀ y ∈ Set.Icc 0 Z, κ₀ ≤ κ y) (hκ_int : IntervalIntegrable κ volume 0 Z)
    (hXpm_m : ∀ i j, AEStronglyMeasurable (fun μ ↦ Xpm μ i j) (volume.restrict (Set.Ioc 0 1)))
    (hYpm_m : ∀ i j, AEStronglyMeasurable (fun μ ↦ Ypm μ i j) (volume.restrict (Set.Ioc 0 1)))
    (hXmp_m : ∀ i j, AEStronglyMeasurable (fun μ ↦ Xmp μ i j) (volume.restrict (Set.Ioc 0 1)))
    (hYmp_m : ∀ i j, AEStronglyMeasurable (fun μ ↦ Ymp μ i j) (volume.restrict (Set.Ioc 0 1)))
    (hXpm_b : ∀ μ ∈ Set.Ioc (0 : ℝ) 1, ∀ i j, |Xpm μ i j| ≤ CM)
    (hYpm_b : ∀ μ ∈ Set.Ioc (0 : ℝ) 1, ∀ i j, |Ypm μ i j| ≤ CM)
    (hXmp_b : ∀ μ ∈ Set.Ioc (0 : ℝ) 1, ∀ i j, |Xmp μ i j| ≤ CM)
    (hYmp_b : ∀ μ ∈ Set.Ioc (0 : ℝ) 1, ∀ i j, |Ymp μ i j| ≤ CM)
    (hI0_m : ∀ i, Measurable (fun μ ↦ I0 μ i)) (hIZ_m : ∀ i, Measurable (fun μ ↦ IZ μ i))
    (hI0_b : ∀ μ ∈ Set.Icc (0 : ℝ) 1, ∀ i, |I0 μ i| ≤ CB)
    (hIZ_b : ∀ μ ∈ Set.Icc (-1 : ℝ) 0, ∀ i, |IZ μ i| ≤ CB)
    (hS : ∀ z' ∈ Set.Icc 0 Z, ∀ μ', S z' μ' = S0 z' + (μ' ^ 2) • S2 z')
    (hS0_m : ∀ j, AEStronglyMeasurable (fun z' ↦ S0 z' j) (volume.restrict (Set.Ioc 0 Z)))
    (hS2_m : ∀ j, AEStronglyMeasurable (fun z' ↦ S2 z' j) (volume.restrict (Set.Ioc 0 Z)))
    (hS_b : ∀ z' ∈ Set.Ioc 0 Z, ∀ j, |S0 z' j| ≤ CS ∧ |S2 z' j| ≤ CS) :
    let Δ := pcJumpGeneral Xpm Ypm Xmp Ymp κ I0 IZ S nMinus nPlus Y Z
    IntervalIntegrable (gensolCombined κ n I0 IZ S (fun _ μ ↦ Δ μ) Y Z z) volume (-1) 1 := by
  have hd := gensolDirect_intervalIntegrable hY hYZ hz hnMinus hnPlus hn hκ₀ hκ_lb hκ_int
    hI0_m hIZ_m hI0_b hIZ_b hS hS0_m hS2_m hS_b
  have hj := pcJumpGeneral_int hY hYZ hz hnMinus hnPlus hn hκ₀ hκ_lb hκ_int hXpm_m hYpm_m
    hXmp_m hYmp_m hXpm_b hYpm_b hXmp_b hYmp_b hI0_m hIZ_m hI0_b hIZ_b hS hS0_m hS2_m hS_b
  exact (hd.add hj).congr_ae (ae_of_all _ fun μ ↦
    (gensolCombined_eq_gensolDirect_add_jump κ n I0 IZ S
      (fun _ ν ↦ pcJumpGeneral Xpm Ypm Xmp Ymp κ I0 IZ S nMinus nPlus Y Z ν) Y Z z μ).symm)

/-- General half-moment integral representation for `gensolCombined` with `pcJumpGeneral`. -/
theorem halfMoment_gensolCombined_general_eq {Xpm Ypm Xmp Ymp : ℝ → Matrix (Fin 2) (Fin 2) ℝ}
    {Y Z κ₀ CM CB CS : ℝ} {κ n : ℝ → ℝ} {I0 IZ S0 S2 : ℝ → Fin 2 → ℝ}
    {S : ℝ → ℝ → Fin 2 → ℝ} {nMinus nPlus : ℝ} {k : ℕ} {z : ℝ}
    (hY : 0 < Y) (hYZ : Y < Z) (hz : z ∈ Set.Ioo 0 Y ∪ Set.Ioo Y Z)
    (hnMinus : 0 < nMinus) (hnPlus : 0 < nPlus)
    (hn : (∀ y, y < Y → n y = nMinus) ∧ (∀ y, Y < y → n y = nPlus)) (hk : Even k)
    (hκ₀ : 0 < κ₀) (hκ_lb : ∀ y ∈ Set.Icc 0 Z, κ₀ ≤ κ y) (hκ_int : IntervalIntegrable κ volume 0 Z)
    (hXpm_m : ∀ i j, AEStronglyMeasurable (fun μ ↦ Xpm μ i j) (volume.restrict (Set.Ioc 0 1)))
    (hYpm_m : ∀ i j, AEStronglyMeasurable (fun μ ↦ Ypm μ i j) (volume.restrict (Set.Ioc 0 1)))
    (hXmp_m : ∀ i j, AEStronglyMeasurable (fun μ ↦ Xmp μ i j) (volume.restrict (Set.Ioc 0 1)))
    (hYmp_m : ∀ i j, AEStronglyMeasurable (fun μ ↦ Ymp μ i j) (volume.restrict (Set.Ioc 0 1)))
    (hXpm_b : ∀ μ ∈ Set.Ioc (0 : ℝ) 1, ∀ i j, |Xpm μ i j| ≤ CM)
    (hYpm_b : ∀ μ ∈ Set.Ioc (0 : ℝ) 1, ∀ i j, |Ypm μ i j| ≤ CM)
    (hXmp_b : ∀ μ ∈ Set.Ioc (0 : ℝ) 1, ∀ i j, |Xmp μ i j| ≤ CM)
    (hYmp_b : ∀ μ ∈ Set.Ioc (0 : ℝ) 1, ∀ i j, |Ymp μ i j| ≤ CM)
    (hI0_m : ∀ i, Measurable (fun μ ↦ I0 μ i)) (hIZ_m : ∀ i, Measurable (fun μ ↦ IZ μ i))
    (hI0_b : ∀ μ ∈ Set.Icc (0 : ℝ) 1, ∀ i, |I0 μ i| ≤ CB)
    (hIZ_b : ∀ μ ∈ Set.Icc (-1 : ℝ) 0, ∀ i, |IZ μ i| ≤ CB)
    (hS : ∀ z' ∈ Set.Icc 0 Z, ∀ μ', S z' μ' = S0 z' + (μ' ^ 2) • S2 z')
    (hS0_m : ∀ j, AEStronglyMeasurable (fun z' ↦ S0 z' j) (volume.restrict (Set.Ioc 0 Z)))
    (hS2_m : ∀ j, AEStronglyMeasurable (fun z' ↦ S2 z' j) (volume.restrict (Set.Ioc 0 Z)))
    (hS_b : ∀ z' ∈ Set.Ioc 0 Z, ∀ j, |S0 z' j| ≤ CS ∧ |S2 z' j| ≤ CS) :
    let Δ := pcJumpGeneral Xpm Ypm Xmp Ymp κ I0 IZ S nMinus nPlus Y Z
    let Zk := fresnelMomentKernel Xpm Ypm Xmp Ymp nMinus nPlus κ Y Z k
    halfMoment (gensolCombined κ n I0 IZ S (fun _ μ ↦ Δ μ) Y Z z) k =
      (1 / 2 : ℝ) • (directBoundaryMoment κ n I0 IZ Z k z +
        fresnelBoundaryMoment Xpm Ypm Xmp Ymp nMinus nPlus κ I0 IZ Y Z k z) +
      (1 / 2 : ℝ) • ∫ z' in (0 : ℝ)..Z,
        ((directKernel κ n k (-1) z z' • S0 z' + Zk (-1) z z' *ᵥ S0 z') +
         (directKernel κ n k 1 z z' • S2 z' + Zk 1 z z' *ᵥ S2 z')) := by
  intro Δ Zk
  have hd_core := gensolDirect_moment_system hY hYZ hz hnMinus hnPlus hn hk hκ₀ hκ_lb hκ_int
    hI0_m hIZ_m hI0_b hIZ_b hS hS0_m hS2_m hS_b
  have hd_int := gensolDirect_intervalIntegrable hY hYZ hz hnMinus hnPlus hn hκ₀ hκ_lb hκ_int
    hI0_m hIZ_m hI0_b hIZ_b hS hS0_m hS2_m hS_b
  have hj_int := pcJumpGeneral_int hY hYZ hz hnMinus hnPlus hn hκ₀ hκ_lb hκ_int hXpm_m hYpm_m
    hXmp_m hYmp_m hXpm_b hYpm_b hXmp_b hYmp_b hI0_m hIZ_m hI0_b hIZ_b hS hS0_m hS2_m hS_b
  have hzk_int := fresnelMomentKernel_src_int (nMinus := nMinus) (nPlus := nPlus) (k := k)
    hY hYZ hz hκ₀ hκ_lb hκ_int hXpm_m hYpm_m hXmp_m hYmp_m hXpm_b hYpm_b hXmp_b hYmp_b
    hS0_m hS2_m hS_b
  dsimp only at hzk_int
  have hsplit : gensolCombined κ n I0 IZ S (fun _ μ ↦ Δ μ) Y Z z = fun μ ↦
      gensolDirect κ n I0 IZ S Z z μ + (if Y < z ∧ 0 < μ then attenuation κ n z μ Y z
        else if z < Y ∧ μ < 0 then -attenuation κ n z μ z Y else 0) • Δ μ :=
    funext (gensolCombined_eq_gensolDirect_add_jump κ n I0 IZ S _ Y Z z)
  have hj_eq := integral_moment_delta_eq hY hYZ hz hnMinus hnPlus hn hk hκ₀ hκ_lb hκ_int hXpm_m
    hYpm_m hXmp_m hYmp_m hXpm_b hYpm_b hXmp_b hYmp_b hI0_m hIZ_m hI0_b hIZ_b hS hS0_m hS2_m hS_b
  rw [hsplit, halfMoment_add k hd_int hj_int,
    halfMoment_gensolDirect_eq hY hYZ hz hnMinus hnPlus hn hk hκ₀ hκ_lb hκ_int hI0_m hIZ_m
      hI0_b hIZ_b hS hS0_m hS2_m hS_b,
    halfMoment_apply _ k, hj_eq, smul_add, add_add_add_comm, ← smul_add, ← smul_add,
    ← intervalIntegral.integral_add hd_core.2.1 hzk_int]
  congr 2; refine intervalIntegral.integral_congr fun z' _ ↦ ?_
  dsimp only [Zk]; abel

/-- Repaired `[I, Q]^T` moment integral equations `\eqref{J0}` and `K_k` (L866-L887), including
`directBoundaryMoment` and using `directKernel` and `fresnelMomentKernel` with `p = -1, 1`. -/
theorem halfMoment_gensolCombined_iq_eq {Y Z κ₀ CB CS : ℝ} {κ n : ℝ → ℝ}
    {I0 IZ S0 S2 : ℝ → Fin 2 → ℝ} {S : ℝ → ℝ → Fin 2 → ℝ} {nMinus nPlus : ℝ} {k : ℕ} {z : ℝ}
    (hY : 0 < Y) (hYZ : Y < Z) (hz : z ∈ Set.Ioo 0 Y ∪ Set.Ioo Y Z)
    (hnMinus : 0 < nMinus) (hnPlus : 0 < nPlus)
    (hn : (∀ y, y < Y → n y = nMinus) ∧ (∀ y, Y < y → n y = nPlus)) (hk : Even k)
    (hκ₀ : 0 < κ₀) (hκ_lb : ∀ y ∈ Set.Icc 0 Z, κ₀ ≤ κ y) (hκ_int : IntervalIntegrable κ volume 0 Z)
    (hI0_m : ∀ i, Measurable (fun μ ↦ I0 μ i)) (hIZ_m : ∀ i, Measurable (fun μ ↦ IZ μ i))
    (hI0_b : ∀ μ ∈ Set.Icc (0 : ℝ) 1, ∀ i, |I0 μ i| ≤ CB)
    (hIZ_b : ∀ μ ∈ Set.Icc (-1 : ℝ) 0, ∀ i, |IZ μ i| ≤ CB)
    (hS : ∀ z' ∈ Set.Icc 0 Z, ∀ μ', S z' μ' = S0 z' + (μ' ^ 2) • S2 z')
    (hS0_m : ∀ j, AEStronglyMeasurable (fun z' ↦ S0 z' j) (volume.restrict (Set.Ioc 0 Z)))
    (hS2_m : ∀ j, AEStronglyMeasurable (fun z' ↦ S2 z' j) (volume.restrict (Set.Ioc 0 Z)))
    (hS_b : ∀ z' ∈ Set.Ioc 0 Z, ∀ j, |S0 z' j| ≤ CS ∧ |S2 z' j| ≤ CS) :
    let Xpm := fresnelX2 (nPlus / nMinus); let Ypm := fresnelY2 (nPlus / nMinus)
    let Xmp := fresnelX2 (nMinus / nPlus); let Ymp := fresnelY2 (nMinus / nPlus)
    let Δ := pcJumpGeneral Xpm Ypm Xmp Ymp κ I0 IZ S nMinus nPlus Y Z
    let Zk := fresnelMomentKernel Xpm Ypm Xmp Ymp nMinus nPlus κ Y Z k
    let α := fresnelBoundaryMoment Xpm Ypm Xmp Ymp nMinus nPlus κ I0 IZ Y Z k z
    let d0 := directBoundaryMoment κ n I0 IZ Z k z
    let Iiq := gensolCombined κ n I0 IZ S (fun _ μ ↦ Δ μ) Y Z z
    halfMoment Iiq k 0 = (1 / 2 : ℝ) * (d0 0 + α 0) + (1 / 2 : ℝ) * ∫ z' in (0 : ℝ)..Z,
        ((directKernel κ n k (-1) z z' + Zk (-1) z z' 0 0) * S0 z' 0 + Zk (-1) z z' 0 1 * S0 z' 1 +
          ((directKernel κ n k 1 z z' + Zk 1 z z' 0 0) * S2 z' 0 + Zk 1 z z' 0 1 * S2 z' 1)) ∧
      halfMoment Iiq k 1 = (1 / 2 : ℝ) * (d0 1 + α 1) + (1 / 2 : ℝ) * ∫ z' in (0 : ℝ)..Z,
        ((directKernel κ n k (-1) z z' + Zk (-1) z z' 1 1) * S0 z' 1 + Zk (-1) z z' 1 0 * S0 z' 0 +
          ((directKernel κ n k 1 z z' + Zk 1 z z' 1 1) * S2 z' 1 + Zk 1 z z' 1 0 * S2 z' 0)) := by
  intro Xpm Ypm Xmp Ymp Δ Zk α d0 Iiq
  have hpm : 0 < nPlus / nMinus := div_pos hnPlus hnMinus
  have hmp : 0 < nMinus / nPlus := div_pos hnMinus hnPlus
  have hmx1 : ∀ i j, AEStronglyMeasurable (fun μ ↦ Xpm μ i j) (volume.restrict (Set.Ioc 0 1)) :=
    fun i j ↦ (measurable_fresnelX2 _ i j).aestronglyMeasurable
  have hmy1 : ∀ i j, AEStronglyMeasurable (fun μ ↦ Ypm μ i j) (volume.restrict (Set.Ioc 0 1)) :=
    fun i j ↦ (measurable_fresnelY2 _ i j).aestronglyMeasurable
  have hmx2 : ∀ i j, AEStronglyMeasurable (fun μ ↦ Xmp μ i j) (volume.restrict (Set.Ioc 0 1)) :=
    fun i j ↦ (measurable_fresnelX2 _ i j).aestronglyMeasurable
  have hmy2 : ∀ i j, AEStronglyMeasurable (fun μ ↦ Ymp μ i j) (volume.restrict (Set.Ioc 0 1)) :=
    fun i j ↦ (measurable_fresnelY2 _ i j).aestronglyMeasurable
  have heq := halfMoment_gensolCombined_general_eq hY hYZ hz hnMinus hnPlus hn hk hκ₀ hκ_lb
    hκ_int hmx1 hmy1 hmx2 hmy2 (fun _ hμ ↦ fresnelX2_abs_le_one hpm hμ)
    (fun _ hμ ↦ fresnelY2_abs_le_one hpm hμ) (fun _ hμ ↦ fresnelX2_abs_le_one hmp hμ)
    (fun _ hμ ↦ fresnelY2_abs_le_one hmp hμ) hI0_m hIZ_m hI0_b hIZ_b hS hS0_m hS2_m hS_b
  have hpc := (gensolDirect_moment_system hY hYZ hz hnMinus hnPlus hn hk hκ₀ hκ_lb hκ_int
    hI0_m hIZ_m hI0_b hIZ_b hS hS0_m hS2_m hS_b).2.1
  have hint := hpc.add (fresnelMomentKernel_src_int (nMinus := nMinus) (nPlus := nPlus) (k := k)
    hY hYZ hz hκ₀ hκ_lb hκ_int hmx1 hmy1 hmx2 hmy2 (fun _ hμ ↦ fresnelX2_abs_le_one hpm hμ)
    (fun _ hμ ↦ fresnelY2_abs_le_one hpm hμ) (fun _ hμ ↦ fresnelX2_abs_le_one hmp hμ)
    (fun _ hμ ↦ fresnelY2_abs_le_one hmp hμ) hS0_m hS2_m hS_b)
  dsimp only at heq
  have hint' : IntervalIntegrable (fun z' ↦ (directKernel κ n k (-1) z z' • S0 z' +
      fresnelMomentKernel Xpm Ypm Xmp Ymp nMinus nPlus κ Y Z k (-1) z z' *ᵥ S0 z') +
      (directKernel κ n k 1 z z' • S2 z' +
        fresnelMomentKernel Xpm Ypm Xmp Ymp nMinus nPlus κ Y Z k 1 z z' *ᵥ S2 z')) volume 0 Z :=
    hint.congr_ae (ae_of_all _ fun z' ↦ by dsimp only; abel)
  constructor <;> [have hv := congr_fun heq 0; have hv := congr_fun heq 1] <;>
    (simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      eval_intervalIntegral_fin2 hint'] at hv; rw [hv]; congr 2;
     refine intervalIntegral.integral_congr fun z' _ ↦ ?_;
     simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring)

/-- Decoupled `[I_l, I_r]^T` moment equations `\eqref{JKp}` (L929-L945) and Section 9.1 "Important
Observation" (L987-L989): `halfMoment` of `gensolCombined` with `fresnelJumpIlIr` satisfies the
decoupled `[J'_k, K'_k]` integral representation. -/
theorem halfMoment_gensolCombined_ilIr_eq {Y Z κ₀ CB CS : ℝ} {κ n : ℝ → ℝ}
    {I0 IZ S0 S2 : ℝ → Fin 2 → ℝ} {S : ℝ → ℝ → Fin 2 → ℝ} {nMinus nPlus : ℝ} {k : ℕ} {z : ℝ}
    (hY : 0 < Y) (hYZ : Y < Z) (hz : z ∈ Set.Ioo 0 Y ∪ Set.Ioo Y Z)
    (hnMinus : 0 < nMinus) (hnPlus : 0 < nPlus)
    (hn : (∀ y, y < Y → n y = nMinus) ∧ (∀ y, Y < y → n y = nPlus)) (hk : Even k)
    (hκ₀ : 0 < κ₀) (hκ_lb : ∀ y ∈ Set.Icc 0 Z, κ₀ ≤ κ y) (hκ_int : IntervalIntegrable κ volume 0 Z)
    (hI0_m : ∀ i, Measurable (fun μ ↦ I0 μ i)) (hIZ_m : ∀ i, Measurable (fun μ ↦ IZ μ i))
    (hI0_b : ∀ μ ∈ Set.Icc (0 : ℝ) 1, ∀ i, |I0 μ i| ≤ CB)
    (hIZ_b : ∀ μ ∈ Set.Icc (-1 : ℝ) 0, ∀ i, |IZ μ i| ≤ CB)
    (hS : ∀ z' ∈ Set.Icc 0 Z, ∀ μ', S z' μ' = S0 z' + (μ' ^ 2) • S2 z')
    (hS0_m : ∀ j, AEStronglyMeasurable (fun z' ↦ S0 z' j) (volume.restrict (Set.Ioc 0 Z)))
    (hS2_m : ∀ j, AEStronglyMeasurable (fun z' ↦ S2 z' j) (volume.restrict (Set.Ioc 0 Z)))
    (hS_b : ∀ z' ∈ Set.Ioc 0 Z, ∀ j, |S0 z' j| ≤ CS ∧ |S2 z' j| ≤ CS) :
    let Xpm := fresnelXDiag (nPlus / nMinus); let Ypm := fresnelYDiag (nPlus / nMinus)
    let Xmp := fresnelXDiag (nMinus / nPlus); let Ymp := fresnelYDiag (nMinus / nPlus)
    let Zk' := fresnelMomentKernel Xpm Ypm Xmp Ymp nMinus nPlus κ Y Z k
    let α' := fresnelBoundaryMoment Xpm Ypm Xmp Ymp nMinus nPlus κ I0 IZ Y Z k z
    let d0 := directBoundaryMoment κ n I0 IZ Z k z
    let IilIr := gensolCombined κ n I0 IZ S (fresnelJumpIlIr nMinus nPlus κ I0 IZ S Y Z) Y Z z
    ∀ i : Fin 2, halfMoment IilIr k i = (1 / 2 : ℝ) * (d0 i + α' i) +
      (1 / 2 : ℝ) * ∫ z' in (0 : ℝ)..Z,
        ((directKernel κ n k (-1) z z' + Zk' (-1) z z' i i) * S0 z' i +
         (directKernel κ n k 1 z z' + Zk' 1 z z' i i) * S2 z' i) := by
  intro Xpm Ypm Xmp Ymp Zk' α' d0 IilIr i
  have hpm : 0 < nPlus / nMinus := div_pos hnPlus hnMinus
  have hmp : 0 < nMinus / nPlus := div_pos hnMinus hnPlus
  have hmx1 : ∀ a b, AEStronglyMeasurable (fun μ ↦ Xpm μ a b) (volume.restrict (Set.Ioc 0 1)) :=
    fun a b ↦ (measurable_fresnelXDiag _ a b).aestronglyMeasurable
  have hmy1 : ∀ a b, AEStronglyMeasurable (fun μ ↦ Ypm μ a b) (volume.restrict (Set.Ioc 0 1)) :=
    fun a b ↦ (measurable_fresnelYDiag _ a b).aestronglyMeasurable
  have hmx2 : ∀ a b, AEStronglyMeasurable (fun μ ↦ Xmp μ a b) (volume.restrict (Set.Ioc 0 1)) :=
    fun a b ↦ (measurable_fresnelXDiag _ a b).aestronglyMeasurable
  have hmy2 : ∀ a b, AEStronglyMeasurable (fun μ ↦ Ymp μ a b) (volume.restrict (Set.Ioc 0 1)) :=
    fun a b ↦ (measurable_fresnelYDiag _ a b).aestronglyMeasurable
  have heq := halfMoment_gensolCombined_general_eq hY hYZ hz hnMinus hnPlus hn hk hκ₀ hκ_lb
    hκ_int hmx1 hmy1 hmx2 hmy2 (fun _ hμ ↦ fresnelXDiag_abs_le_one hpm hμ)
    (fun _ hμ ↦ fresnelYDiag_abs_le_one hpm hμ) (fun _ hμ ↦ fresnelXDiag_abs_le_one hmp hμ)
    (fun _ hμ ↦ fresnelYDiag_abs_le_one hmp hμ) hI0_m hIZ_m hI0_b hIZ_b hS hS0_m hS2_m hS_b
  have hpc : (fun _ μ ↦ pcJumpGeneral Xpm Ypm Xmp Ymp κ I0 IZ S nMinus nPlus Y Z μ) =
      fresnelJumpIlIr nMinus nPlus κ I0 IZ S Y Z :=
    funext fun x ↦ funext fun μ ↦
      pcJumpGeneral_diag_eq_fresnelJumpIlIr nMinus nPlus κ I0 IZ S Y Z x μ
  dsimp only at heq; rw [hpc] at heq
  have hdm := (gensolDirect_moment_system hY hYZ hz hnMinus hnPlus hn hk hκ₀ hκ_lb hκ_int
    hI0_m hIZ_m hI0_b hIZ_b hS hS0_m hS2_m hS_b).2.1
  have hint := hdm.add (fresnelMomentKernel_src_int (nMinus := nMinus) (nPlus := nPlus) (k := k)
    hY hYZ hz hκ₀ hκ_lb hκ_int hmx1 hmy1 hmx2 hmy2 (fun _ hμ ↦ fresnelXDiag_abs_le_one hpm hμ)
    (fun _ hμ ↦ fresnelYDiag_abs_le_one hpm hμ) (fun _ hμ ↦ fresnelXDiag_abs_le_one hmp hμ)
    (fun _ hμ ↦ fresnelYDiag_abs_le_one hmp hμ) hS0_m hS2_m hS_b)
  have hint' : IntervalIntegrable (fun z' ↦ (directKernel κ n k (-1) z z' • S0 z' +
      fresnelMomentKernel Xpm Ypm Xmp Ymp nMinus nPlus κ Y Z k (-1) z z' *ᵥ S0 z') +
      (directKernel κ n k 1 z z' • S2 z' +
        fresnelMomentKernel Xpm Ypm Xmp Ymp nMinus nPlus κ Y Z k 1 z z' *ᵥ S2 z')) volume 0 Z :=
    hint.congr_ae (ae_of_all _ fun z' ↦ by dsimp only; abel)
  have hv := congr_fun heq i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, eval_intervalIntegral_fin2 hint'] at hv
  rw [hv]; congr 2; refine intervalIntegral.integral_congr fun z' _ ↦ ?_
  have hoff (p : ℤ) {a b : Fin 2} (hab : a ≠ b) :
      fresnelMomentKernel Xpm Ypm Xmp Ymp nMinus nPlus κ Y Z k p z z' a b = 0 :=
    fresnelMomentKernel_diag_off_diag (fun _ _ _ h ↦ fresnelXDiag_off_diag h)
      (fun _ _ _ h ↦ fresnelYDiag_off_diag h) (fun _ _ _ h ↦ fresnelXDiag_off_diag h)
      (fun _ _ _ h ↦ fresnelYDiag_off_diag h) nMinus nPlus κ Y Z k p z z' hab
  dsimp only [Zk']
  have hi : i = 0 ∨ i = 1 := by omega
  rcases hi with rfl | rfl
  · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      hoff (-1) (by decide : (0 : Fin 2) ≠ 1), hoff 1 (by decide : (0 : Fin 2) ≠ 1)]; ring
  · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      hoff (-1) (by decide : (1 : Fin 2) ≠ 0), hoff 1 (by decide : (1 : Fin 2) ≠ 0)]; ring

/-- Pointwise basis transport of `gensolCombined` from `[I_l, I_r]^T` (with `fresnelJumpIlIr`)
to `[I, Q]^T` (with `fresnelX2, fresnelY2`) on `μ ∈ [-1, 1]`. -/
theorem ilIrToIQMatrix_mulVec_gensolCombined {Y Z κ₀ CB CS : ℝ} {κ n : ℝ → ℝ}
    {I0' IZ' S0' S2' : ℝ → Fin 2 → ℝ} {S' : ℝ → ℝ → Fin 2 → ℝ} {nMinus nPlus z μ : ℝ}
    (hY : 0 < Y) (hYZ : Y < Z) (hz : z ∈ Set.Ioo 0 Y ∪ Set.Ioo Y Z)
    (hnMinus : 0 < nMinus) (hnPlus : 0 < nPlus)
    (hn : (∀ y, y < Y → n y = nMinus) ∧ (∀ y, Y < y → n y = nPlus))
    (hκ₀ : 0 < κ₀) (hκ_lb : ∀ y ∈ Set.Icc 0 Z, κ₀ ≤ κ y) (hκ_int : IntervalIntegrable κ volume 0 Z)
    (hI0_m : ∀ i, Measurable (fun μ ↦ I0' μ i)) (hIZ_m : ∀ i, Measurable (fun μ ↦ IZ' μ i))
    (hI0_b : ∀ μ ∈ Set.Icc (0 : ℝ) 1, ∀ i, |I0' μ i| ≤ CB)
    (hIZ_b : ∀ μ ∈ Set.Icc (-1 : ℝ) 0, ∀ i, |IZ' μ i| ≤ CB)
    (hS' : ∀ z' ∈ Set.Icc 0 Z, ∀ μ', S' z' μ' = S0' z' + (μ' ^ 2) • S2' z')
    (hS0_m : ∀ j, AEStronglyMeasurable (fun z' ↦ S0' z' j) (volume.restrict (Set.Ioc 0 Z)))
    (hS2_m : ∀ j, AEStronglyMeasurable (fun z' ↦ S2' z' j) (volume.restrict (Set.Ioc 0 Z)))
    (hS_b : ∀ z' ∈ Set.Ioc 0 Z, ∀ j, |S0' z' j| ≤ CS ∧ |S2' z' j| ≤ CS)
    (hμ : μ ∈ Set.Icc (-1 : ℝ) 1) :
    let I0 := fun ν ↦ ilIrToIQMatrix *ᵥ I0' ν
    let IZ := fun ν ↦ ilIrToIQMatrix *ᵥ IZ' ν
    let S := fun z' μ' ↦ ilIrToIQMatrix *ᵥ S' z' μ'
    let Δ := pcJumpGeneral (fresnelX2 (nPlus / nMinus)) (fresnelY2 (nPlus / nMinus))
      (fresnelX2 (nMinus / nPlus)) (fresnelY2 (nMinus / nPlus)) κ I0 IZ S nMinus nPlus Y Z
    ilIrToIQMatrix *ᵥ gensolCombined κ n I0' IZ' S'
        (fresnelJumpIlIr nMinus nPlus κ I0' IZ' S' Y Z) Y Z z μ =
      gensolCombined κ n I0 IZ S (fun _ ν ↦ Δ ν) Y Z z μ := by
  intro I0 IZ S Δ
  let L := (Matrix.mulVecLin ilIrToIQMatrix).toContinuousLinearMap
  have h0Z : (0 : ℝ) ≤ Z := (hY.trans hYZ).le
  have hκ_nn : ∀ y ∈ Set.Icc 0 Z, 0 ≤ κ y := fun y hy ↦ hκ₀.le.trans (hκ_lb y hy)
  have hX (r ν : ℝ) (v : Fin 2 → ℝ) :
      fresnelX2 r ν *ᵥ (ilIrToIQMatrix *ᵥ v) = ilIrToIQMatrix *ᵥ (fresnelXDiag r ν *ᵥ v) := by
    calc fresnelX2 r ν *ᵥ (ilIrToIQMatrix *ᵥ v)
        = ((1 * fresnelX2 r ν) * ilIrToIQMatrix) *ᵥ v := by rw [one_mul, Matrix.mulVec_mulVec]
      _ = ((ilIrToIQMatrix * iqToIlIrMatrix * fresnelX2 r ν) * ilIrToIQMatrix) *ᵥ v := by
          rw [ilIrToIQMatrix_mul_iqToIlIrMatrix]
      _ = ilIrToIQMatrix *ᵥ ((iqToIlIrMatrix * fresnelX2 r ν * ilIrToIQMatrix) *ᵥ v) := by
          simp only [Matrix.mul_assoc, Matrix.mulVec_mulVec]
      _ = ilIrToIQMatrix *ᵥ (fresnelXDiag r ν *ᵥ v) := by
          rw [iqToIlIrMatrix_mul_fresnelX2_mul_ilIrToIQMatrix]
  have hY' (r ν : ℝ) (v : Fin 2 → ℝ) :
      fresnelY2 r ν *ᵥ (ilIrToIQMatrix *ᵥ v) = ilIrToIQMatrix *ᵥ (fresnelYDiag r ν *ᵥ v) := by
    calc fresnelY2 r ν *ᵥ (ilIrToIQMatrix *ᵥ v)
        = ((1 * fresnelY2 r ν) * ilIrToIQMatrix) *ᵥ v := by rw [one_mul, Matrix.mulVec_mulVec]
      _ = ((ilIrToIQMatrix * iqToIlIrMatrix * fresnelY2 r ν) * ilIrToIQMatrix) *ᵥ v := by
          rw [ilIrToIQMatrix_mul_iqToIlIrMatrix]
      _ = ilIrToIQMatrix *ᵥ ((iqToIlIrMatrix * fresnelY2 r ν * ilIrToIQMatrix) *ᵥ v) := by
          simp only [Matrix.mul_assoc, Matrix.mulVec_mulVec]
      _ = ilIrToIQMatrix *ᵥ (fresnelYDiag r ν *ᵥ v) := by
          rw [iqToIlIrMatrix_mul_fresnelY2_mul_ilIrToIQMatrix]
  have hbr (left? : Bool) (v : ℝ → Fin 2 → ℝ) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ Z)
      (ν : ℝ) :
      ilIrToIQMatrix *ᵥ (if left? then pcBranchBackward κ v S' a b ν else
        pcBranchForward κ v S' a b ν) =
      if left? then pcBranchBackward κ (fun x ↦ ilIrToIQMatrix *ᵥ v x) S a b ν
      else pcBranchForward κ (fun x ↦ ilIrToIQMatrix *ᵥ v x) S a b ν := by
    have hκ_ab := mono_Icc_kappa h0Z hκ_int ⟨ha, hab.trans hb⟩ ⟨ha.trans hab, hb⟩
    have hκ_nn_ab : ∀ y ∈ Set.Icc a b, 0 ≤ κ y :=
      fun y hy ↦ hκ_nn y ⟨ha.trans hy.1, hy.2.trans hb⟩
    have hS0m := fun j ↦
      (hS0_m j).mono_measure (Measure.restrict_mono (Set.Ioc_subset_Ioc ha hb) le_rfl)
    have hS2m := fun j ↦
      (hS2_m j).mono_measure (Measure.restrict_mono (Set.Ioc_subset_Ioc ha hb) le_rfl)
    simpa only [S] using pcBranch_mulVec_comm ilIrToIQMatrix left? hab hκ_nn_ab hκ_ab
      (fun z' hz' ↦ hS' z' ⟨ha.trans hz'.1, hz'.2.trans hb⟩) hS0m hS2m
      (fun z' hz' ↦ hS_b z' ⟨ha.trans_lt hz'.1, hz'.2.trans hb⟩) ν
  have hbr_fwd (ν : ℝ) :
      ilIrToIQMatrix *ᵥ pcBranchForward κ I0' S' 0 Y ν = pcBranchForward κ I0 S 0 Y ν := by
    simpa [I0] using hbr false I0' le_rfl hY.le hYZ.le ν
  have hbr_bwd (ν : ℝ) :
      ilIrToIQMatrix *ᵥ pcBranchBackward κ IZ' S' Y Z ν = pcBranchBackward κ IZ S Y Z ν := by
    simpa [IZ] using hbr true IZ' hY.le hYZ.le le_rfl ν
  have hjump (ν : ℝ) :
      ilIrToIQMatrix *ᵥ fresnelJumpIlIr nMinus nPlus κ I0' IZ' S' Y Z z ν = Δ ν := by
    rcases lt_trichotomy ν 0 with hnν | rfl | hposν
    · simp only [fresnelJumpIlIr_apply, Δ, pcJumpGeneral_apply, not_lt.mpr hnν.le, hnν, ↓reduceIte,
        Matrix.mulVec_sub, Matrix.sub_mulVec, Matrix.one_mulVec]
      rw [← hbr_fwd (-ν), ← hbr_bwd (snellCos (nMinus / nPlus) (-ν)), ← hX, ← hY']; abel
    · simp [fresnelJumpIlIr_apply, Δ, pcJumpGeneral_apply]
    · simp only [fresnelJumpIlIr_apply, Δ, pcJumpGeneral_apply, hposν, ↓reduceIte,
        Matrix.mulVec_sub, Matrix.mulVec_add, Matrix.sub_mulVec, Matrix.one_mulVec]
      rw [← hbr_bwd ν, ← hbr_fwd (snellCos (nPlus / nMinus) ν), ← hX, ← hY']; abel
  have hL_src (ν z' : ℝ) : L (charSource n S' z ν z') = charSource n S z ν z' := by
    change ilIrToIQMatrix *ᵥ charSource n S' z ν z' = charSource n S z ν z'
    rw [charSource_apply, charSource_apply]
    split_ifs
    · simp [Matrix.mulVec_smul, S]
    · simp
  have hcore := (gensolDirect_moment_system (k := 0) hY hYZ hz hnMinus hnPlus hn Even.zero hκ₀ hκ_lb
    hκ_int hI0_m hIZ_m hI0_b hIZ_b hS' hS0_m hS2_m hS_b).2.2.2
  rcases lt_trichotomy μ 0 with hneg | rfl | hpos
  · have hi := (hcore (-μ) ⟨neg_pos.mpr hneg, by linarith [hμ.1]⟩).2
    have hi' : IntervalIntegrable (fun z' ↦ attenuation κ n z μ z z' • charSource n S' z μ z')
        volume z Z := hi.congr_ae (ae_of_all _ fun z' ↦ by
      dsimp only; rw [attenuation_neg_mu, charSource_neg_mu])
    simp only [gensolCombined_apply, not_lt.mpr hneg.le, hneg, ↓reduceIte]
    change L (_ - _) = _; rw [map_sub, map_add, map_smul, ← L.intervalIntegral_comp_comm hi']
    congr 1
    · congr 1; refine intervalIntegral.integral_congr fun z' _ ↦ ?_
      rw [map_smul]; congr 1; exact hL_src μ z'
    · by_cases hlt : z < Y
      · simp only [hlt, ↓reduceIte, map_smul]; congr 1; exact hjump μ
      · simp [hlt]
  · simp [gensolCombined_apply]
  · have hi := (hcore μ ⟨hpos, hμ.2⟩).1
    simp only [gensolCombined_apply, hpos, ↓reduceIte]
    change L (_ + _) = _; rw [map_add, map_add, map_smul, ← L.intervalIntegral_comp_comm hi]
    congr 1
    · congr 1; refine intervalIntegral.integral_congr fun z' _ ↦ ?_
      rw [map_smul]; congr 1; exact hL_src μ z'
    · by_cases hlt : Y < z
      · simp only [hlt, ↓reduceIte, map_smul]; congr 1; exact hjump μ
      · simp [hlt]

/-- Basis transport of moment integral equations: transporting `[I_l, I_r]^T` via `ilIrToIQMatrix`
agrees with `halfMoment` of the `[I, Q]^T` `gensolCombined` solution. -/
theorem halfMoment_gensolCombined_ilIrToIQ {Y Z κ₀ CB CS : ℝ} {κ n : ℝ → ℝ}
    {I0' IZ' S0' S2' : ℝ → Fin 2 → ℝ} {S' : ℝ → ℝ → Fin 2 → ℝ} {nMinus nPlus : ℝ}
    {k : ℕ} {z : ℝ}
    (hY : 0 < Y) (hYZ : Y < Z) (hz : z ∈ Set.Ioo 0 Y ∪ Set.Ioo Y Z)
    (hnMinus : 0 < nMinus) (hnPlus : 0 < nPlus)
    (hn : (∀ y, y < Y → n y = nMinus) ∧ (∀ y, Y < y → n y = nPlus))
    (hκ₀ : 0 < κ₀) (hκ_lb : ∀ y ∈ Set.Icc 0 Z, κ₀ ≤ κ y) (hκ_int : IntervalIntegrable κ volume 0 Z)
    (hI0_m : ∀ i, Measurable (fun μ ↦ I0' μ i)) (hIZ_m : ∀ i, Measurable (fun μ ↦ IZ' μ i))
    (hI0_b : ∀ μ ∈ Set.Icc (0 : ℝ) 1, ∀ i, |I0' μ i| ≤ CB)
    (hIZ_b : ∀ μ ∈ Set.Icc (-1 : ℝ) 0, ∀ i, |IZ' μ i| ≤ CB)
    (hS' : ∀ z' ∈ Set.Icc 0 Z, ∀ μ', S' z' μ' = S0' z' + (μ' ^ 2) • S2' z')
    (hS0_m : ∀ j, AEStronglyMeasurable (fun z' ↦ S0' z' j) (volume.restrict (Set.Ioc 0 Z)))
    (hS2_m : ∀ j, AEStronglyMeasurable (fun z' ↦ S2' z' j) (volume.restrict (Set.Ioc 0 Z)))
    (hS_b : ∀ z' ∈ Set.Ioc 0 Z, ∀ j, |S0' z' j| ≤ CS ∧ |S2' z' j| ≤ CS) :
    let I0 := fun ν ↦ ilIrToIQMatrix *ᵥ I0' ν
    let IZ := fun ν ↦ ilIrToIQMatrix *ᵥ IZ' ν
    let S := fun z' μ' ↦ ilIrToIQMatrix *ᵥ S' z' μ'
    let Δ := pcJumpGeneral (fresnelX2 (nPlus / nMinus)) (fresnelY2 (nPlus / nMinus))
      (fresnelX2 (nMinus / nPlus)) (fresnelY2 (nMinus / nPlus)) κ I0 IZ S nMinus nPlus Y Z
    halfMoment (gensolCombined κ n I0 IZ S (fun _ μ ↦ Δ μ) Y Z z) k = ilIrToIQMatrix *ᵥ
      halfMoment (gensolCombined κ n I0' IZ' S'
        (fresnelJumpIlIr nMinus nPlus κ I0' IZ' S' Y Z) Y Z z) k := by
  intro I0 IZ S Δ
  have hpm : 0 < nPlus / nMinus := div_pos hnPlus hnMinus
  have hmp : 0 < nMinus / nPlus := div_pos hnMinus hnPlus
  have hi := gensolCombined_intervalIntegrable
    (Xpm := fresnelXDiag (nPlus / nMinus)) (Ypm := fresnelYDiag (nPlus / nMinus))
    (Xmp := fresnelXDiag (nMinus / nPlus)) (Ymp := fresnelYDiag (nMinus / nPlus))
    hY hYZ hz hnMinus hnPlus hn hκ₀ hκ_lb hκ_int
    (fun i j ↦ (measurable_fresnelXDiag _ i j).aestronglyMeasurable)
    (fun i j ↦ (measurable_fresnelYDiag _ i j).aestronglyMeasurable)
    (fun i j ↦ (measurable_fresnelXDiag _ i j).aestronglyMeasurable)
    (fun i j ↦ (measurable_fresnelYDiag _ i j).aestronglyMeasurable)
    (fun _ hμ ↦ fresnelXDiag_abs_le_one hpm hμ) (fun _ hμ ↦ fresnelYDiag_abs_le_one hpm hμ)
    (fun _ hμ ↦ fresnelXDiag_abs_le_one hmp hμ) (fun _ hμ ↦ fresnelYDiag_abs_le_one hmp hμ)
    hI0_m hIZ_m hI0_b hIZ_b hS' hS0_m hS2_m hS_b
  have hpc : (fun _ μ ↦ pcJumpGeneral (fresnelXDiag (nPlus / nMinus))
      (fresnelYDiag (nPlus / nMinus)) (fresnelXDiag (nMinus / nPlus))
      (fresnelYDiag (nMinus / nPlus)) κ I0' IZ' S' nMinus nPlus Y Z μ) =
      fresnelJumpIlIr nMinus nPlus κ I0' IZ' S' Y Z :=
    funext fun x ↦ funext fun μ ↦
      pcJumpGeneral_diag_eq_fresnelJumpIlIr nMinus nPlus κ I0' IZ' S' Y Z x μ
  dsimp only at hi; rw [hpc] at hi
  rw [← halfMoment_ilIrToIQ k hi, halfMoment_apply, halfMoment_apply]
  congr 1; refine intervalIntegral.integral_congr fun μ hμ ↦ ?_
  rw [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hμ
  rw [ilIrToIQMatrix_mulVec_gensolCombined hY hYZ hz hnMinus hnPlus hn hκ₀ hκ_lb hκ_int
    hI0_m hIZ_m hI0_b hIZ_b hS' hS0_m hS2_m hS_b hμ]

end
end Papers.arxiv_2407_02108
