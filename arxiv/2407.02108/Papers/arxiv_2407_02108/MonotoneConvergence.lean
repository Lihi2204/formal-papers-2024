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

public import Papers.arxiv_2407_02108.MonotoneOperator

import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.SpecificCodomains.Pi
import Mathlib.Tactic.FinCases
import Mathlib.Topology.Order.MonotoneConvergence

/-!
# Monotone Fixed-Point Convergence of the Coupled VRRTE Iteration (Section 9.2)

Formalization of Section 9.2 (`NotesVRRTE3.tex:994-1068`) of Olivier Pironneau, *"Numerical
Simulation of Polarized Light and Temperature with a Refractive Interface"* (`arXiv:2407.02108`),
using standard Lean axioms:

1. Nonnegativity (`vrrteStep_nonneg`), monotonicity (`vrrteStep_mono`), and upper supersolution
   invariance (`vrrteStep_le_supersol`) of `vrrteStep`.
2. Monotone increasing iterates from `(0, 0)` below a supersolution, monotone decreasing
   iterates from a supersolution `(T_sup, I_sup)`, and sandwich ordering between lower and upper
   iterates (`vrrteIterate_increasing`, `vrrteIterate_decreasing`, `vrrteIterate_sandwich`;
   pointwise convergence, fixed-point equations, and physical witnesses continue in
   `MonotoneFixedPoint`).
-/

public section

namespace Papers.arxiv_2407_02108
noncomputable section

open Matrix MeasureTheory Filter
open scoped Topology Interval

/-! ### 1. Private Helpers: Monotonicity, Masking, Bounds, and Integrability -/

private lemma eval_intervalIntegral_fin2 {f : ℝ → Fin 2 → ℝ} {a b : ℝ}
    (hf : IntervalIntegrable f volume a b) (i : Fin 2) :
    (∫ x in a..b, f x) i = ∫ x in a..b, f x i := by
  let p := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) i
  simpa [p] using (p.intervalIntegral_comp_comm hf).symm

private lemma intervalIntegrable_fin2_iff {f : ℝ → Fin 2 → ℝ} {a b : ℝ} :
    IntervalIntegrable f volume a b ↔
      ∀ i : Fin 2, IntervalIntegrable (fun x ↦ f x i) volume a b := by
  simp only [intervalIntegrable_iff]; exact integrable_pi_iff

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

private lemma Ioo_union_subset_Icc {Y Z : ℝ} (hY : 0 < Y) (hYZ : Y < Z) {z : ℝ}
    (hz : z ∈ Set.Ioo 0 Y ∪ Set.Ioo Y Z) : z ∈ Set.Icc 0 Z := by
  rcases hz with hlt | hgt
  · exact ⟨hlt.1.le, (hlt.2.trans hYZ).le⟩
  · exact ⟨(hY.trans hgt.1).le, hgt.2.le⟩

private lemma measurable_piecewise_index {n : ℝ → ℝ} {nMinus nPlus Y : ℝ}
    (hn : (∀ y, y < Y → n y = nMinus) ∧ (∀ y, Y < y → n y = nPlus)) : Measurable n := by
  have heq : n = fun y ↦ if y < Y then nMinus else if Y < y then nPlus else n Y := by
    ext y; rcases lt_trichotomy y Y with hlt | rfl | hgt
    · simp [hlt, hn.1 y hlt]
    · simp
    · simp [not_lt.mpr hgt.le, hgt, hn.2 y hgt]
  rw [heq]
  exact Measurable.ite (measurableSet_lt measurable_id measurable_const) measurable_const
    (Measurable.ite (measurableSet_lt measurable_const measurable_id) measurable_const
      measurable_const)

private lemma measurable_halfMoment_apply {I : ℝ → ℝ → ℝ → Fin 2 → ℝ}
    (hI : Measurable fun p : ℝ × ℝ × ℝ ↦ I p.1 p.2.1 p.2.2) (k : ℕ) :
    Measurable fun p : ℝ × ℝ ↦ halfMoment (I p.1 p.2) k := by
  have hmem : Measurable fun q : (ℝ × ℝ) × ℝ ↦ q.2 ^ k • I q.1.1 q.1.2 q.2 :=
    (measurable_snd.pow_const k).smul
      (hI.comp (measurable_fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd)))
  have hint : Measurable fun p : ℝ × ℝ ↦ ∫ μ' in (-1 : ℝ)..1, μ' ^ k • I p.1 p.2 μ' := by
    simp_rw [intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
    exact hmem.stronglyMeasurable.integral_prod_right.measurable
  have heq : (fun p : ℝ × ℝ ↦ halfMoment (I p.1 p.2) k) =
      fun p : ℝ × ℝ ↦ (1 / 2 : ℝ) • ∫ μ' in (-1 : ℝ)..1, μ' ^ k • I p.1 p.2 μ' :=
    funext fun p ↦ halfMoment_apply (I p.1 p.2) k
  rw [heq]; exact (measurable_const (a := (1 / 2 : ℝ))).smul hint

private lemma rescaledPlanck_mono_temp {ν T₁ T₂ : ℝ} (hν : 0 < ν) (hT : T₁ ≤ T₂) :
    rescaledPlanck ν T₁ ≤ rescaledPlanck ν T₂ := by
  by_cases h1 : T₁ ≤ 0
  · rw [rescaledPlanck_nonpos_temp h1]; exact rescaledPlanck_nonneg ν T₂
  · have h1pos : (0 : ℝ) ≤ T₁ := (not_le.mp h1).le
    exact (strictMonoOn_rescaledPlanck_temp hν).monotoneOn h1pos (h1pos.trans hT) hT

private lemma tildePlanck_mono_temp {n ν T₁ T₂ : ℝ} (hν : 0 < ν) (hT : T₁ ≤ T₂) :
    tildePlanck n ν T₁ ≤ tildePlanck n ν T₂ := by
  simp only [tildePlanck_apply]
  exact div_le_div_of_nonneg_right (rescaledPlanck_mono_temp hν hT) (sq_nonneg n)

private lemma solveTempEqIoi_of_neg {κ_a : ℝ → ℝ} {rhs : ℝ}
    (hκ_nn : ∀ ν ∈ Set.Ioi (0 : ℝ), 0 ≤ κ_a ν) (hrhs : rhs < 0) :
    solveTempEqIoi κ_a rhs = 0 := by
  have hemp : {T : ℝ | 0 ≤ T ∧ planckEmissionIoi κ_a T = rhs} = ∅ := by
    ext T; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
    intro _ heq
    linarith [planckEmissionIoi_nonneg hκ_nn T]
  rw [solveTempEqIoi_apply, hemp, Real.sInf_empty]

private lemma solveTempEqIoi_mono_all {κ_a : ℝ → ℝ} {rhs₁ rhs₂ : ℝ}
    (hκ_nn : ∀ ν ∈ Set.Ioi (0 : ℝ), 0 ≤ κ_a ν)
    (hκ_pos : 0 < volume ({ν ∈ Set.Ioi (0 : ℝ) | 0 < κ_a ν}))
    (h_int : ∀ T : ℝ, 0 ≤ T →
      IntegrableOn (fun ν ↦ κ_a ν * rescaledPlanck ν T) (Set.Ioi (0 : ℝ)))
    (hle : rhs₁ ≤ rhs₂) :
    solveTempEqIoi κ_a rhs₁ ≤ solveTempEqIoi κ_a rhs₂ := by
  by_cases h1 : 0 ≤ rhs₁
  · exact solveTempEqIoi_mono hκ_nn hκ_pos h_int h1 hle
  · rw [solveTempEqIoi_of_neg hκ_nn (not_le.mp h1)]; exact solveTempEqIoi_nonneg _ _

private lemma ae_mem_Ioo_union_of_Icc (Y Z : ℝ) :
    ∀ᵐ z' ∂volume, z' ∈ Set.Icc 0 Z → z' ∈ Set.Ioo 0 Y ∪ Set.Ioo Y Z := by
  have hnull : volume ({0, Y, Z} : Set ℝ) = 0 :=
    ({0, Y, Z} : Set ℝ).toFinite.measure_zero volume
  have hae : ∀ᵐ z' ∂volume, z' ∉ ({0, Y, Z} : Set ℝ) := by
    refine mem_ae_iff.mpr ?_
    have hcomp : ({x : ℝ | x ∉ ({0, Y, Z} : Set ℝ)}ᶜ) = {0, Y, Z} := by
      ext x
      simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_not]
    rw [hcomp]; exact hnull
  filter_upwards [hae] with z' hz' hIcc
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hz'
  rcases lt_trichotomy z' Y with hlt | hEq | hgt
  · exact Or.inl ⟨lt_of_le_of_ne hIcc.1 (Ne.symm hz'.1), hlt⟩
  · exact absurd hEq hz'.2.1
  · exact Or.inr ⟨hgt, lt_of_le_of_ne hIcc.2 hz'.2.2⟩

private def maskSrc (Y Z : ℝ) (S : ℝ → ℝ → Fin 2 → ℝ) (z' ν : ℝ) : Fin 2 → ℝ :=
  if z' ∈ Set.Ioo 0 Y ∪ Set.Ioo Y Z then S z' ν else 0

private lemma pcBranchForward_congr_mask {Y Z : ℝ} {κ : ℝ → ℝ} {I0 : ℝ → Fin 2 → ℝ}
    {S : ℝ → ℝ → Fin 2 → ℝ} {a b ν : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ Z) :
    pcBranchForward κ I0 (maskSrc Y Z S) a b ν = pcBranchForward κ I0 S a b ν := by
  simp only [pcBranchForward_apply]; congr 1
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [ae_mem_Ioo_union_of_Icc Y Z] with z' hz' hmem
  rw [Set.uIoc_of_le hab] at hmem
  have hmem' := hz' ⟨ha.trans hmem.1.le, hmem.2.trans hb⟩
  simp only [maskSrc, hmem', ↓reduceIte]

private lemma pcBranchBackward_congr_mask {Y Z : ℝ} {κ : ℝ → ℝ} {IZ : ℝ → Fin 2 → ℝ}
    {S : ℝ → ℝ → Fin 2 → ℝ} {a b ν : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ Z) :
    pcBranchBackward κ IZ (maskSrc Y Z S) a b ν = pcBranchBackward κ IZ S a b ν := by
  simp only [pcBranchBackward_apply]; congr 1
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [ae_mem_Ioo_union_of_Icc Y Z] with z' hz' hmem
  rw [Set.uIoc_of_le hab] at hmem
  have hmem' := hz' ⟨ha.trans hmem.1.le, hmem.2.trans hb⟩
  simp only [maskSrc, hmem', ↓reduceIte]

private lemma fresnelJumpIlIr_congr_mask {nMinus nPlus Y Z : ℝ} {κ : ℝ → ℝ}
    {I0 IZ : ℝ → Fin 2 → ℝ} {S : ℝ → ℝ → Fin 2 → ℝ} {z μ : ℝ} (hY : 0 < Y) (hYZ : Y < Z) :
    fresnelJumpIlIr nMinus nPlus κ I0 IZ (maskSrc Y Z S) Y Z z μ =
      fresnelJumpIlIr nMinus nPlus κ I0 IZ S Y Z z μ := by
  simp only [fresnelJumpIlIr_apply]
  simp_rw [pcBranchForward_congr_mask le_rfl hY.le hYZ.le,
    pcBranchBackward_congr_mask hY.le hYZ.le le_rfl]

private lemma gensolCombined_fresnelJumpIlIr_congr_mask {nMinus nPlus Y Z : ℝ} {κ n : ℝ → ℝ}
    {I0 IZ : ℝ → Fin 2 → ℝ} {S : ℝ → ℝ → Fin 2 → ℝ} {z μ : ℝ}
    (hY : 0 < Y) (hYZ : Y < Z) (hz : z ∈ Set.Icc 0 Z) :
    gensolCombined κ n I0 IZ (maskSrc Y Z S)
        (fresnelJumpIlIr nMinus nPlus κ I0 IZ (maskSrc Y Z S) Y Z) Y Z z μ =
      gensolCombined κ n I0 IZ S
        (fresnelJumpIlIr nMinus nPlus κ I0 IZ S Y Z) Y Z z μ := by
  simp only [gensolCombined_apply, fresnelJumpIlIr_congr_mask hY hYZ]
  rcases lt_trichotomy μ 0 with hneg | rfl | hpos
  · simp only [not_lt.mpr hneg.le, hneg, ↓reduceIte]
    have hint : ∫ z' in z..Z, attenuation κ n z μ z z' •
          charSource n (maskSrc Y Z S) z μ z' =
        ∫ z' in z..Z, attenuation κ n z μ z z' • charSource n S z μ z' := by
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards [ae_mem_Ioo_union_of_Icc Y Z] with z' hz' hmem
      rw [Set.uIoc_of_le hz.2] at hmem
      have hmem' := hz' ⟨hz.1.trans hmem.1.le, hmem.2⟩
      simp only [charSource_apply, maskSrc, hmem', ↓reduceIte]
    rw [hint]
  · simp
  · simp only [hpos, ↓reduceIte]
    have hint : ∫ z' in (0 : ℝ)..z, attenuation κ n z μ z' z •
          charSource n (maskSrc Y Z S) z μ z' =
        ∫ z' in (0 : ℝ)..z, attenuation κ n z μ z' z • charSource n S z μ z' := by
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards [ae_mem_Ioo_union_of_Icc Y Z] with z' hz' hmem
      rw [Set.uIoc_of_le hz.1] at hmem
      have hmem' := hz' ⟨hmem.1.le, hmem.2.trans hz.2⟩
      simp only [charSource_apply, maskSrc, hmem', ↓reduceIte]
    rw [hint]

private lemma intervalIntegrable_I_of_bd {I : ℝ → ℝ → ℝ → Fin 2 → ℝ} {ν z' M : ℝ}
    (hI_m : Measurable fun p : ℝ × ℝ × ℝ ↦ I p.1 p.2.1 p.2.2)
    (hI_b : ∀ μ' ∈ Set.Icc (-1 : ℝ) 1, ∀ j, |I ν z' μ' j| ≤ M) :
    IntervalIntegrable (I ν z') volume (-1) 1 :=
  intervalIntegrable_fin2_of_bounded (by norm_num : (-1 : ℝ) ≤ 1)
    (fun j ↦ ((measurable_pi_apply j).comp (hI_m.comp
      (measurable_const.prodMk (measurable_const.prodMk measurable_id)))).aestronglyMeasurable)
    fun μ' hμ' j ↦ hI_b μ' (Set.Ioc_subset_Icc_self hμ') j

private lemma sourceFromState_abs_le_any {Y Z nMinus nPlus κ₁ M T_max : ℝ}
    {κ a_s β : ℝ → ℝ → ℝ} {n T : ℝ → ℝ} {I : ℝ → ℝ → ℝ → Fin 2 → ℝ} {ν z' η : ℝ}
    (hnMinus : 0 < nMinus) (hnPlus : 0 < nPlus)
    (hn : (∀ y, y < Y → n y = nMinus) ∧ (∀ y, Y < y → n y = nPlus))
    (hν : 0 < ν) (hz' : z' ∈ Set.Ioo 0 Y ∪ Set.Ioo Y Z)
    (hκ_nn : 0 ≤ κ ν z') (hκ_le : κ ν z' ≤ κ₁)
    (ha : a_s ν z' ∈ Set.Icc 0 1) (hβ : β ν z' ∈ Set.Icc 0 1)
    (hT : T z' ≤ T_max) (hI_int : IntervalIntegrable (I ν z') volume (-1) 1)
    (hM : 0 ≤ M) (hI_bd : ∀ μ' ∈ Set.Icc (-1 : ℝ) 1, ∀ j, |I ν z' μ' j| ≤ M) (i : Fin 2) :
    |sourceFromState κ a_s β n T I ν z' η i| ≤
      3 * (1 + η ^ 2) * κ₁ * (M + rescaledPlanck ν T_max / (min nMinus nPlus) ^ 2) := by
  have hκ₁ : 0 ≤ κ₁ := hκ_nn.trans hκ_le
  have hks_nn : 0 ≤ scatteringCoeff (κ ν z') (a_s ν z') := by
    rw [scatteringCoeff_apply]; exact mul_nonneg hκ_nn ha.1
  have hks_le : scatteringCoeff (κ ν z') (a_s ν z') ≤ κ₁ := by
    rw [scatteringCoeff_apply]; exact (mul_le_of_le_one_right hκ_nn ha.2).trans hκ_le
  have hka_nn : 0 ≤ absorptionCoeff (κ ν z') (a_s ν z') := by
    rw [absorptionCoeff_apply]; exact mul_nonneg hκ_nn (sub_nonneg.mpr ha.2)
  have hka_le : absorptionCoeff (κ ν z') (a_s ν z') ≤ κ₁ := by
    rw [absorptionCoeff_apply]
    exact (mul_le_of_le_one_right hκ_nn (sub_le_self 1 ha.1)).trans hκ_le
  have hnmin_pos : 0 < min nMinus nPlus := lt_min hnMinus hnPlus
  have hnmin_le : min nMinus nPlus ≤ n z' := by
    rcases hz' with hlt | hgt
    · rw [hn.1 z' hlt.2]; exact min_le_left _ _
    · rw [hn.2 z' hgt.1]; exact min_le_right _ _
  have hB_bd : |tildePlanck (n z') ν (T z')| ≤
      rescaledPlanck ν T_max / (min nMinus nPlus) ^ 2 := by
    have hnn : 0 ≤ tildePlanck (n z') ν (T z') := by
      rw [tildePlanck_apply]; exact div_nonneg (rescaledPlanck_nonneg _ _) (sq_nonneg _)
    rw [abs_of_nonneg hnn, tildePlanck_apply]
    exact (div_le_div_of_nonneg_right (rescaledPlanck_mono_temp hν hT) (sq_nonneg _)).trans
      (div_le_div_of_nonneg_left (rescaledPlanck_nonneg _ _) (sq_pos_of_pos hnmin_pos)
        (pow_le_pow_left₀ hnmin_pos.le hnmin_le 2))
  have hIl : IntervalIntegrable (fun μ' ↦ I ν z' μ' 0) volume (-1) 1 :=
    (intervalIntegrable_fin2_iff.mp hI_int) 0
  have hIr : IntervalIntegrable (fun μ' ↦ I ν z' μ' 1) volume (-1) 1 :=
    (intervalIntegrable_fin2_iff.mp hI_int) 1
  have hIl2 : IntervalIntegrable (fun μ' ↦ μ' ^ 2 * I ν z' μ' 0) volume (-1) 1 :=
    hIl.continuousOn_mul ((continuous_pow 2).continuousOn)
  have hint_bd (f : ℝ → ℝ) (hf : IntervalIntegrable f volume (-1) 1) (C : ℝ) (hC : 0 ≤ C)
      (hb : ∀ μ' ∈ Set.Icc (-1 : ℝ) 1, |f μ'| ≤ C) : |∫ μ' in (-1 : ℝ)..1, f μ'| ≤ 2 * C := by
    have h1 : |∫ μ' in (-1 : ℝ)..1, f μ'| ≤ ∫ μ' in (-1 : ℝ)..1, |f μ'| := by
      simpa only [Real.norm_eq_abs] using
        intervalIntegral.norm_integral_le_integral_norm (a := (-1 : ℝ)) (b := 1) (f := f)
          (by norm_num)
    have h2 : ∫ μ' in (-1 : ℝ)..1, |f μ'| ≤ ∫ _ in (-1 : ℝ)..1, C :=
      intervalIntegral.integral_mono_on (by norm_num) hf.norm intervalIntegrable_const hb
    rw [intervalIntegral.integral_const, smul_eq_mul,
      show (1 : ℝ) - (-1) = 2 by norm_num] at h2
    exact h1.trans h2
  have hb2 : |∫ μ' in (-1 : ℝ)..1, (I ν z' μ' 0 + I ν z' μ' 1)| ≤ 4 * M :=
    (hint_bd _ (hIl.add hIr) (2 * M) (by positivity) fun μ' hμ' ↦
      (abs_add_le _ _).trans (by linarith [hI_bd μ' hμ' 0, hI_bd μ' hμ' 1])).trans_eq (by ring)
  have h1β : 0 ≤ 1 - β ν z' := sub_nonneg.mpr hβ.2
  have hβ0 : 0 ≤ β ν z' := hβ.1
  have hη2 : 0 ≤ η ^ 2 := sq_nonneg η
  have hB0 : 0 ≤ rescaledPlanck ν T_max / (min nMinus nPlus) ^ 2 :=
    div_nonneg (rescaledPlanck_nonneg _ _) (sq_nonneg _)
  fin_cases i
  · have hw : Continuous fun μ' : ℝ ↦ (2 * (1 - μ' ^ 2) * (1 - η ^ 2) + μ' ^ 2 * η ^ 2) := by
      fun_prop
    have hb1 : |∫ μ' in (-1 : ℝ)..1,
        ((2 * (1 - μ' ^ 2) * (1 - η ^ 2) + μ' ^ 2 * η ^ 2) * I ν z' μ' 0 +
          η ^ 2 * I ν z' μ' 1)| ≤ 8 * (1 + η ^ 2) * M := by
      refine (hint_bd _ ((hIl.continuousOn_mul hw.continuousOn).add (hIr.const_mul _))
        (4 * (1 + η ^ 2) * M) (by positivity) fun μ' hμ' ↦ ?_).trans_eq (by ring)
      have hμ'2 : 0 ≤ 1 - μ' ^ 2 := by nlinarith [hμ'.1, hμ'.2]
      have hμ'2_le : 1 - μ' ^ 2 ≤ 1 := by nlinarith
      have hμ'sq : μ' ^ 2 ≤ 1 := by nlinarith [hμ'.1, hμ'.2]
      have hwt : |2 * (1 - μ' ^ 2) * (1 - η ^ 2) + μ' ^ 2 * η ^ 2| ≤ 3 * (1 + η ^ 2) := by
        rw [abs_le]; constructor <;> nlinarith
      calc |((2 * (1 - μ' ^ 2) * (1 - η ^ 2) + μ' ^ 2 * η ^ 2) * I ν z' μ' 0 +
            η ^ 2 * I ν z' μ' 1)|
          ≤ |2 * (1 - μ' ^ 2) * (1 - η ^ 2) + μ' ^ 2 * η ^ 2| * |I ν z' μ' 0| +
            |η ^ 2| * |I ν z' μ' 1| := by
              refine (abs_add_le _ _).trans ?_; rw [abs_mul, abs_mul]
        _ ≤ (3 * (1 + η ^ 2)) * M + (1 + η ^ 2) * M := by
              rw [abs_of_nonneg hη2]
              gcongr
              · exact hI_bd μ' hμ' 0
              · linarith
              · exact hI_bd μ' hμ' 1
        _ = 4 * (1 + η ^ 2) * M := by ring
    simp only [sourceFromState_apply, ilIrSource_apply]
    refine (abs_add_le _ _).trans ?_
    refine (add_le_add (abs_add_le _ _) le_rfl).trans ?_
    rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 3 * β ν z' *
      scatteringCoeff (κ ν z') (a_s ν z') / 8),
      abs_of_nonneg (by positivity : 0 ≤ (1 - β ν z') *
        scatteringCoeff (κ ν z') (a_s ν z') / 4),
      abs_of_nonneg (by positivity : 0 ≤ absorptionCoeff (κ ν z') (a_s ν z') / 2)]
    calc (3 * β ν z' * scatteringCoeff (κ ν z') (a_s ν z') / 8) * |∫ μ' in (-1 : ℝ)..1,
          ((2 * (1 - μ' ^ 2) * (1 - η ^ 2) + μ' ^ 2 * η ^ 2) * I ν z' μ' 0 +
            η ^ 2 * I ν z' μ' 1)| +
          ((1 - β ν z') * scatteringCoeff (κ ν z') (a_s ν z') / 4) *
            |∫ μ' in (-1 : ℝ)..1, (I ν z' μ' 0 + I ν z' μ' 1)| +
          (absorptionCoeff (κ ν z') (a_s ν z') / 2) * |tildePlanck (n z') ν (T z')|
        ≤ (3 * β ν z' * scatteringCoeff (κ ν z') (a_s ν z') / 8) * (8 * (1 + η ^ 2) * M) +
          ((1 - β ν z') * scatteringCoeff (κ ν z') (a_s ν z') / 4) * (4 * M) +
          (absorptionCoeff (κ ν z') (a_s ν z') / 2) *
            (rescaledPlanck ν T_max / (min nMinus nPlus) ^ 2) := by gcongr
      _ ≤ (3 * β ν z' * κ₁ / 8) * (8 * (1 + η ^ 2) * M) +
          ((1 - β ν z') * κ₁ / 4) * (4 * (1 + η ^ 2) * M) +
          (κ₁ / 2) * (rescaledPlanck ν T_max / (min nMinus nPlus) ^ 2) := by
            gcongr; linarith
      _ = (2 * β ν z' + 1) * (1 + η ^ 2) * κ₁ * M +
          (κ₁ / 2) * (rescaledPlanck ν T_max / (min nMinus nPlus) ^ 2) := by ring
      _ ≤ 3 * (1 + η ^ 2) * κ₁ * (M + rescaledPlanck ν T_max / (min nMinus nPlus) ^ 2) := by
            have h2b : 2 * β ν z' + 1 ≤ 3 := by linarith [hβ.2]
            have hm1 : 0 ≤ (1 + η ^ 2) * κ₁ * M := by positivity
            have hm2 : 0 ≤ κ₁ * (rescaledPlanck ν T_max / (min nMinus nPlus) ^ 2) := by positivity
            nlinarith
  · have hb3 : |∫ μ' in (-1 : ℝ)..1, (μ' ^ 2 * I ν z' μ' 0 + I ν z' μ' 1)| ≤ 4 * M := by
      refine (hint_bd _ (hIl2.add hIr) (2 * M) (by positivity) fun μ' hμ' ↦ ?_).trans_eq (by ring)
      have hμ'sq : μ' ^ 2 ≤ 1 := by nlinarith [hμ'.1, hμ'.2]
      calc |μ' ^ 2 * I ν z' μ' 0 + I ν z' μ' 1|
          ≤ |μ' ^ 2| * |I ν z' μ' 0| + |I ν z' μ' 1| := by
            refine (abs_add_le _ _).trans ?_; rw [abs_mul]
        _ ≤ 1 * M + M := by
            rw [abs_of_nonneg (sq_nonneg μ')]; gcongr
            · exact hI_bd μ' hμ' 0
            · exact hI_bd μ' hμ' 1
        _ = 2 * M := by ring
    simp only [sourceFromState_apply, ilIrSource_apply]
    refine (abs_add_le _ _).trans ?_
    refine (add_le_add (abs_add_le _ _) le_rfl).trans ?_
    rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 3 * β ν z' *
      scatteringCoeff (κ ν z') (a_s ν z') / 8),
      abs_of_nonneg (by positivity : 0 ≤ (1 - β ν z') *
        scatteringCoeff (κ ν z') (a_s ν z') / 4),
      abs_of_nonneg (by positivity : 0 ≤ absorptionCoeff (κ ν z') (a_s ν z') / 2)]
    calc (3 * β ν z' * scatteringCoeff (κ ν z') (a_s ν z') / 8) *
          |∫ μ' in (-1 : ℝ)..1, (μ' ^ 2 * I ν z' μ' 0 + I ν z' μ' 1)| +
          ((1 - β ν z') * scatteringCoeff (κ ν z') (a_s ν z') / 4) *
            |∫ μ' in (-1 : ℝ)..1, (I ν z' μ' 0 + I ν z' μ' 1)| +
          (absorptionCoeff (κ ν z') (a_s ν z') / 2) * |tildePlanck (n z') ν (T z')|
        ≤ (3 * β ν z' * κ₁ / 8) * (4 * M) + ((1 - β ν z') * κ₁ / 4) * (4 * M) +
          (κ₁ / 2) * (rescaledPlanck ν T_max / (min nMinus nPlus) ^ 2) := by gcongr
      _ = (β ν z' / 2 + 1) * κ₁ * M +
          (κ₁ / 2) * (rescaledPlanck ν T_max / (min nMinus nPlus) ^ 2) := by ring
      _ ≤ 3 * (1 + η ^ 2) * κ₁ * (M + rescaledPlanck ν T_max / (min nMinus nPlus) ^ 2) := by
          have hb : β ν z' / 2 + 1 ≤ 3 * (1 + η ^ 2) := by nlinarith [hβ.2]
          have hc : (1 : ℝ) / 2 ≤ 3 * (1 + η ^ 2) := by nlinarith
          have hm1 : 0 ≤ κ₁ * M := mul_nonneg hκ₁ hM
          have hm2 : 0 ≤ κ₁ * (rescaledPlanck ν T_max / (min nMinus nPlus) ^ 2) := by positivity
          nlinarith

private lemma sourceFromState_abs_le {Y Z nMinus nPlus κ₁ M T_max : ℝ}
    {κ a_s β : ℝ → ℝ → ℝ} {n T : ℝ → ℝ} {I : ℝ → ℝ → ℝ → Fin 2 → ℝ} {ν z' η : ℝ}
    (hnMinus : 0 < nMinus) (hnPlus : 0 < nPlus)
    (hn : (∀ y, y < Y → n y = nMinus) ∧ (∀ y, Y < y → n y = nPlus))
    (hν : 0 < ν) (hz' : z' ∈ Set.Ioo 0 Y ∪ Set.Ioo Y Z) (hη : η ∈ Set.Icc (-1 : ℝ) 1)
    (hκ_nn : 0 ≤ κ ν z') (hκ_le : κ ν z' ≤ κ₁)
    (ha : a_s ν z' ∈ Set.Icc 0 1) (hβ : β ν z' ∈ Set.Icc 0 1)
    (hT : T z' ≤ T_max) (hI_int : IntervalIntegrable (I ν z') volume (-1) 1)
    (hM : 0 ≤ M) (hI_bd : ∀ μ' ∈ Set.Icc (-1 : ℝ) 1, ∀ j, |I ν z' μ' j| ≤ M) (i : Fin 2) :
    |sourceFromState κ a_s β n T I ν z' η i| ≤
      6 * κ₁ * (M + rescaledPlanck ν T_max / (min nMinus nPlus) ^ 2) := by
  refine (sourceFromState_abs_le_any hnMinus hnPlus hn hν hz' hκ_nn hκ_le ha hβ hT hI_int hM
    hI_bd i).trans ?_
  have hη2 : η ^ 2 ≤ 1 := by nlinarith [hη.1, hη.2]
  have hκ₁ : 0 ≤ κ₁ := hκ_nn.trans hκ_le
  have hB0 : 0 ≤ rescaledPlanck ν T_max / (min nMinus nPlus) ^ 2 :=
    div_nonneg (rescaledPlanck_nonneg _ _) (sq_nonneg _)
  have hm : 0 ≤ κ₁ * (M + rescaledPlanck ν T_max / (min nMinus nPlus) ^ 2) :=
    mul_nonneg hκ₁ (add_nonneg hM hB0)
  nlinarith

private lemma intervalIntegrable_mask_sourceFromState {nMinus nPlus Y Z κ₁ M T_max : ℝ}
    {κ a_s β : ℝ → ℝ → ℝ} {n T : ℝ → ℝ} {I : ℝ → ℝ → ℝ → Fin 2 → ℝ} {ν : ℝ}
    (hY : 0 < Y) (hYZ : Y < Z) (hnMinus : 0 < nMinus) (hnPlus : 0 < nPlus)
    (hn : (∀ y, y < Y → n y = nMinus) ∧ (∀ y, Y < y → n y = nPlus))
    (hκ_m : Measurable (Function.uncurry κ)) (ha_m : Measurable (Function.uncurry a_s))
    (hβ_m : Measurable (Function.uncurry β)) (hT_m : Measurable T)
    (hI_m : Measurable (fun p : ℝ × ℝ × ℝ ↦ I p.1 p.2.1 p.2.2))
    (hν : 0 < ν) (hκ_b : ∀ z' ∈ Set.Icc 0 Z, 0 ≤ κ ν z' ∧ κ ν z' ≤ κ₁)
    (ha_b : ∀ z' ∈ Set.Ioo 0 Y ∪ Set.Ioo Y Z, a_s ν z' ∈ Set.Icc 0 1)
    (hβ_b : ∀ z' ∈ Set.Ioo 0 Y ∪ Set.Ioo Y Z, β ν z' ∈ Set.Icc 0 1)
    (hT_b : ∀ z' ∈ Set.Ioo 0 Y ∪ Set.Ioo Y Z, T z' ≤ T_max)
    (hM : 0 ≤ M) (hI_b : ∀ z' ∈ Set.Ioo 0 Y ∪ Set.Ioo Y Z,
      ∀ μ' ∈ Set.Icc (-1 : ℝ) 1, ∀ j, |I ν z' μ' j| ≤ M) :
    ∀ η, 0 < η → IntervalIntegrable
      (fun z' ↦ maskSrc Y Z (fun y μ' ↦ sourceFromState κ a_s β n T I ν y μ') z' η)
      volume 0 Z := by
  intro η hη
  have hS_m := measurable_sourceFromState hκ_m ha_m hβ_m (measurable_piecewise_index hn) hT_m hI_m
  have h0Z : (0 : ℝ) ≤ Z := (hY.trans hYZ).le
  refine intervalIntegrable_fin2_of_bounded h0Z
    (C := 3 * (1 + η ^ 2) * κ₁ * (M + rescaledPlanck ν T_max / (min nMinus nPlus) ^ 2)) ?_ ?_
  · intro i
    have hm0 : Measurable fun z' ↦ (if z' ∈ Set.Ioo 0 Y ∪ Set.Ioo Y Z then
        sourceFromState κ a_s β n T I ν z' η else 0) i :=
      (measurable_pi_apply i).comp (Measurable.ite (measurableSet_Ioo.union measurableSet_Ioo)
        (hS_m.comp (measurable_const.prodMk (measurable_id.prodMk measurable_const)))
        measurable_const)
    have heq : (fun z' ↦
          maskSrc Y Z (fun y μ' ↦ sourceFromState κ a_s β n T I ν y μ') z' η i) =
        fun z' ↦ (if z' ∈ Set.Ioo 0 Y ∪ Set.Ioo Y Z then
          sourceFromState κ a_s β n T I ν z' η else 0) i :=
      funext fun z' ↦ by by_cases h : z' ∈ Set.Ioo 0 Y ∪ Set.Ioo Y Z <;> simp [maskSrc, h]
    exact (heq ▸ hm0).aestronglyMeasurable
  · intro z' _ i
    by_cases hz' : z' ∈ Set.Ioo 0 Y ∪ Set.Ioo Y Z
    · simp only [maskSrc, hz', ↓reduceIte]
      have hzI := Ioo_union_subset_Icc hY hYZ hz'
      exact sourceFromState_abs_le_any hnMinus hnPlus hn hν hz' (hκ_b z' hzI).1
        (hκ_b z' hzI).2 (ha_b z' hz') (hβ_b z' hz') (hT_b z' hz')
        (intervalIntegrable_I_of_bd hI_m (hI_b z' hz')) hM (hI_b z' hz') i
    · simp only [maskSrc, hz', ↓reduceIte, Pi.zero_apply, abs_zero]
      have hκ₁ : 0 ≤ κ₁ := (hκ_b 0 ⟨le_rfl, h0Z⟩).1.trans (hκ_b 0 ⟨le_rfl, h0Z⟩).2
      have hB0 : 0 ≤ rescaledPlanck ν T_max / (min nMinus nPlus) ^ 2 :=
        div_nonneg (rescaledPlanck_nonneg _ _) (sq_nonneg _)
      positivity

private lemma intervalIntegrable_kappa_of_bdd {κ : ℝ → ℝ} {Z κ₁ : ℝ} (h0Z : 0 ≤ Z)
    (hκ_m : Measurable κ) (hκ_b : ∀ z ∈ Set.Icc 0 Z, 0 ≤ κ z ∧ κ z ≤ κ₁) :
    IntervalIntegrable κ volume 0 Z := by
  refine aesm_intervalIntegrable_of_bdd (C := κ₁) h0Z hκ_m.aestronglyMeasurable fun z hz ↦ ?_
  have hz' := Set.Ioc_subset_Icc_self hz
  rw [abs_of_nonneg (hκ_b z hz').1]
  exact (hκ_b z hz').2

private lemma nextIntensity_abs_le {nMinus nPlus Y Z κ₀ κ₁ M T_max CB : ℝ}
    {κ a_s β : ℝ → ℝ → ℝ} {n : ℝ → ℝ} {I0 IZ : ℝ → ℝ → Fin 2 → ℝ}
    {T : ℝ → ℝ} {I : ℝ → ℝ → ℝ → Fin 2 → ℝ} {ν z μ : ℝ}
    (hY : 0 < Y) (hYZ : Y < Z) (hnMinus : 0 < nMinus) (hnPlus : 0 < nPlus)
    (hn : (∀ y, y < Y → n y = nMinus) ∧ (∀ y, Y < y → n y = nPlus))
    (hκ_m : Measurable (Function.uncurry κ)) (ha_m : Measurable (Function.uncurry a_s))
    (hβ_m : Measurable (Function.uncurry β)) (hT_m : Measurable T)
    (hI_m : Measurable (fun p : ℝ × ℝ × ℝ ↦ I p.1 p.2.1 p.2.2))
    (hν : 0 < ν) (hκ₀ : 0 < κ₀) (hκ_b : ∀ y ∈ Set.Icc 0 Z, κ ν y ∈ Set.Icc κ₀ κ₁)
    (ha_b : ∀ z' ∈ Set.Ioo 0 Y ∪ Set.Ioo Y Z, a_s ν z' ∈ Set.Icc 0 1)
    (hβ_b : ∀ z' ∈ Set.Ioo 0 Y ∪ Set.Ioo Y Z, β ν z' ∈ Set.Icc 0 1)
    (hCB : 0 ≤ CB) (hI0_b : ∀ μ' ∈ Set.Icc (0 : ℝ) 1, ∀ j, |I0 ν μ' j| ≤ CB)
    (hIZ_b : ∀ μ' ∈ Set.Icc (-1 : ℝ) 0, ∀ j, |IZ ν μ' j| ≤ CB)
    (hT_b : ∀ z' ∈ Set.Ioo 0 Y ∪ Set.Ioo Y Z, T z' ≤ T_max)
    (hM : 0 ≤ M) (hI_b : ∀ z' ∈ Set.Ioo 0 Y ∪ Set.Ioo Y Z,
      ∀ μ' ∈ Set.Icc (-1 : ℝ) 1, ∀ j, |I ν z' μ' j| ≤ M) (i : Fin 2) :
    |nextIntensity nMinus nPlus Y Z κ a_s β n I0 IZ T I ν z μ i| ≤
      CB + 2 * (6 * κ₁ * (M + rescaledPlanck ν T_max / (min nMinus nPlus) ^ 2)) / κ₀ := by
  have h0Z : (0 : ℝ) ≤ Z := (hY.trans hYZ).le
  have hκ₁ : 0 ≤ κ₁ := hκ₀.le.trans ((hκ_b 0 ⟨le_rfl, h0Z⟩).1.trans (hκ_b 0 ⟨le_rfl, h0Z⟩).2)
  set CS : ℝ := 6 * κ₁ * (M + rescaledPlanck ν T_max / (min nMinus nPlus) ^ 2)
  have hCS : 0 ≤ CS := mul_nonneg (mul_nonneg (by norm_num) hκ₁)
    (add_nonneg hM (div_nonneg (rescaledPlanck_nonneg _ _) (sq_nonneg _)))
  by_cases hp : z ∈ Set.Ioo 0 Y ∪ Set.Ioo Y Z ∧ μ ∈ Set.Icc (-1 : ℝ) 1
  · have hzI := Ioo_union_subset_Icc hY hYZ hp.1
    have hκ_int : IntervalIntegrable (κ ν) volume 0 Z := intervalIntegrable_kappa_of_bdd
      h0Z (hκ_m.comp (measurable_const.prodMk measurable_id))
      fun y hy ↦ ⟨hκ₀.le.trans (hκ_b y hy).1, (hκ_b y hy).2⟩
    have hS_int := intervalIntegrable_mask_sourceFromState hY hYZ hnMinus hnPlus hn hκ_m ha_m
      hβ_m hT_m hI_m hν (fun y hy ↦ ⟨hκ₀.le.trans (hκ_b y hy).1, (hκ_b y hy).2⟩) ha_b hβ_b
      hT_b hM hI_b
    have hS_b : ∀ z' ∈ Set.Icc 0 Z, ∀ η ∈ Set.Ioc (0 : ℝ) 1, ∀ j,
        |maskSrc Y Z (fun y μ' ↦ sourceFromState κ a_s β n T I ν y μ') z' η j| ≤ CS := by
      intro z' _ η hη j
      by_cases hz' : z' ∈ Set.Ioo 0 Y ∪ Set.Ioo Y Z
      · simp only [maskSrc, hz', ↓reduceIte]
        have hz'I := Ioo_union_subset_Icc hY hYZ hz'
        exact sourceFromState_abs_le hnMinus hnPlus hn hν hz' ⟨by linarith [hη.1], hη.2⟩
          (hκ₀.le.trans (hκ_b z' hz'I).1) (hκ_b z' hz'I).2 (ha_b z' hz') (hβ_b z' hz')
          (hT_b z' hz') (intervalIntegrable_I_of_bd hI_m (hI_b z' hz')) hM (hI_b z' hz') j
      · simp only [maskSrc, hz', ↓reduceIte, Pi.zero_apply, abs_zero]; exact hCS
    simp only [nextIntensity_apply, hν, hp.1, hp.2, and_self, ↓reduceIte]
    rw [← gensolCombined_fresnelJumpIlIr_congr_mask hY hYZ hzI]
    exact gensolCombined_fresnelJumpIlIr_le hY hYZ hp.1 hnMinus hnPlus hn hκ₀
      (fun y hy ↦ (hκ_b y hy).1) hκ_int hS_int hCB hCS hI0_b hIZ_b hS_b hp.2 i
  · have hnp : ¬ (0 < ν ∧ z ∈ Set.Ioo 0 Y ∪ Set.Ioo Y Z ∧ μ ∈ Set.Icc (-1 : ℝ) 1) :=
      fun h ↦ hp h.2
    simp only [nextIntensity_apply, hnp, ↓reduceIte, Pi.zero_apply, abs_zero]
    positivity

private lemma integrableOn_nextTemp_integrand {nMinus nPlus Y Z κ₀ κ₁ T_max : ℝ}
    {CB M_I : ℝ → ℝ} {κ a_s β : ℝ → ℝ → ℝ} {n : ℝ → ℝ} {I0 IZ : ℝ → ℝ → Fin 2 → ℝ}
    {T : ℝ → ℝ} {I : ℝ → ℝ → ℝ → Fin 2 → ℝ} {z : ℝ}
    (hY : 0 < Y) (hYZ : Y < Z) (hnMinus : 0 < nMinus) (hnPlus : 0 < nPlus)
    (hn : (∀ y, y < Y → n y = nMinus) ∧ (∀ y, Y < y → n y = nPlus))
    (hκ_m : Measurable (Function.uncurry κ)) (ha_m : Measurable (Function.uncurry a_s))
    (hβ_m : Measurable (Function.uncurry β))
    (hI0_m : ∀ i, Measurable (fun p : ℝ × ℝ ↦ I0 p.1 p.2 i))
    (hIZ_m : ∀ i, Measurable (fun p : ℝ × ℝ ↦ IZ p.1 p.2 i))
    (hT_m : Measurable T) (hI_m : Measurable (fun p : ℝ × ℝ × ℝ ↦ I p.1 p.2.1 p.2.2))
    (hκ₀ : 0 < κ₀) (hκ_b : ∀ ν ∈ Set.Ioi 0, ∀ y ∈ Set.Icc 0 Z, κ ν y ∈ Set.Icc κ₀ κ₁)
    (ha_b : ∀ ν ∈ Set.Ioi 0, ∀ z' ∈ Set.Ioo 0 Y ∪ Set.Ioo Y Z, a_s ν z' ∈ Set.Icc 0 1)
    (hβ_b : ∀ ν ∈ Set.Ioi 0, ∀ z' ∈ Set.Ioo 0 Y ∪ Set.Ioo Y Z, β ν z' ∈ Set.Icc 0 1)
    (hCB_nn : ∀ ν ∈ Set.Ioi 0, 0 ≤ CB ν)
    (hI0_b : ∀ ν ∈ Set.Ioi 0, ∀ μ' ∈ Set.Icc (0 : ℝ) 1, ∀ j, |I0 ν μ' j| ≤ CB ν)
    (hIZ_b : ∀ ν ∈ Set.Ioi 0, ∀ μ' ∈ Set.Icc (-1 : ℝ) 0, ∀ j, |IZ ν μ' j| ≤ CB ν)
    (hCB_int : IntegrableOn CB (Set.Ioi 0))
    (hT_b : ∀ z' ∈ Set.Ioo 0 Y ∪ Set.Ioo Y Z, T z' ≤ T_max)
    (hMI_nn : ∀ ν ∈ Set.Ioi 0, 0 ≤ M_I ν)
    (hI_b : ∀ ν ∈ Set.Ioi 0, ∀ z' ∈ Set.Ioo 0 Y ∪ Set.Ioo Y Z,
      ∀ μ' ∈ Set.Icc (-1 : ℝ) 1, ∀ j, |I ν z' μ' j| ≤ M_I ν)
    (hMI_int : IntegrableOn M_I (Set.Ioi 0))
    (hz : z ∈ Set.Ioo 0 Y ∪ Set.Ioo Y Z) :
    let I_next := nextIntensity nMinus nPlus Y Z κ a_s β n I0 IZ T I
    IntegrableOn (fun ν ↦ absorptionCoeff (κ ν z) (a_s ν z) *
      (halfMoment (I_next ν z) 0 0 + halfMoment (I_next ν z) 0 1)) (Set.Ioi 0) := by
  intro I_next
  have h0Z : (0 : ℝ) ≤ Z := (hY.trans hYZ).le
  have hκ₁ : 0 ≤ κ₁ := hκ₀.le.trans ((hκ_b 1 one_pos 0 ⟨le_rfl, h0Z⟩).1.trans
    (hκ_b 1 one_pos 0 ⟨le_rfl, h0Z⟩).2)
  have hInext_m : Measurable fun p : ℝ × ℝ × ℝ ↦ I_next p.1 p.2.1 p.2.2 :=
    measurable_nextIntensity hY hYZ hn hκ_m ha_m hβ_m hI0_m hIZ_m hT_m hI_m
  have hhm_m : Measurable fun ν ↦ halfMoment (I_next ν z) 0 0 + halfMoment (I_next ν z) 0 1 :=
    (((measurable_pi_apply 0).comp (measurable_halfMoment_apply hInext_m 0)).add
      ((measurable_pi_apply 1).comp (measurable_halfMoment_apply hInext_m 0))).comp
        (measurable_id.prodMk measurable_const)
  have hka_m : Measurable fun ν ↦ absorptionCoeff (κ ν z) (a_s ν z) := by
    simp only [absorptionCoeff_def]
    exact (hκ_m.comp (measurable_id.prodMk measurable_const)).mul
      (measurable_const.sub (ha_m.comp (measurable_id.prodMk measurable_const)))
  set dom : ℝ → ℝ := fun ν ↦ 2 * κ₁ * (CB ν +
    2 * (6 * κ₁ * (M_I ν + rescaledPlanck ν T_max / (min nMinus nPlus) ^ 2)) / κ₀)
  have hdom_int : IntegrableOn dom (Set.Ioi 0) :=
    ((hCB_int.add (((hMI_int.add ((integrableOn_rescaledPlanck_Ioi T_max).div_const
      ((min nMinus nPlus) ^ 2))).const_mul (6 * κ₁)).const_mul 2 |>.div_const κ₀)).const_mul
      (2 * κ₁))
  refine hdom_int.mono' (hka_m.mul hhm_m).aestronglyMeasurable ?_
  refine ae_restrict_of_forall_mem measurableSet_Ioi fun ν hν ↦ ?_
  set Bν : ℝ := CB ν +
    2 * (6 * κ₁ * (M_I ν + rescaledPlanck ν T_max / (min nMinus nPlus) ^ 2)) / κ₀
  have hIn_m : Measurable fun p : ℝ × ℝ × ℝ ↦ I_next p.1 p.2.1 p.2.2 := hInext_m
  have hIn_b : ∀ μ' ∈ Set.Icc (-1 : ℝ) 1, ∀ j, |I_next ν z μ' j| ≤ Bν := fun μ' _ j ↦
    nextIntensity_abs_le hY hYZ hnMinus hnPlus hn hκ_m ha_m hβ_m hT_m hI_m hν hκ₀
      (hκ_b ν hν) (ha_b ν hν) (hβ_b ν hν) (hCB_nn ν hν) (hI0_b ν hν) (hIZ_b ν hν)
      hT_b (hMI_nn ν hν) (hI_b ν hν) j
  have hIn_int : IntervalIntegrable (I_next ν z) volume (-1) 1 :=
    intervalIntegrable_I_of_bd hIn_m hIn_b
  have hhm_b (j : Fin 2) : |halfMoment (I_next ν z) 0 j| ≤ Bν := by
    rw [halfMoment_apply, Pi.smul_apply, smul_eq_mul,
      eval_intervalIntegral_fin2 (hIn_int.continuousOn_smul ((continuous_pow 0).continuousOn)) j]
    simp only [pow_zero, Pi.smul_apply, smul_eq_mul, one_mul, abs_mul,
      abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    have h1 : |∫ μ' in (-1 : ℝ)..1, I_next ν z μ' j| ≤ ∫ μ' in (-1 : ℝ)..1, |I_next ν z μ' j| := by
      simpa only [Real.norm_eq_abs] using
        intervalIntegral.norm_integral_le_integral_norm (a := (-1 : ℝ)) (b := 1)
          (f := fun μ' ↦ I_next ν z μ' j) (by norm_num)
    have h2 : ∫ μ' in (-1 : ℝ)..1, |I_next ν z μ' j| ≤ ∫ _ in (-1 : ℝ)..1, Bν :=
      intervalIntegral.integral_mono_on (by norm_num)
        ((intervalIntegrable_fin2_iff.mp hIn_int) j).norm intervalIntegrable_const
        fun μ' hμ' ↦ hIn_b μ' hμ' j
    have hle : |∫ μ' in (-1 : ℝ)..1, I_next ν z μ' j| ≤ 2 * Bν := by
      rw [intervalIntegral.integral_const, smul_eq_mul,
        show (1 : ℝ) - (-1) = 2 by norm_num] at h2
      exact h1.trans h2
    linarith
  have hzI := Ioo_union_subset_Icc hY hYZ hz
  have hka_nn : 0 ≤ absorptionCoeff (κ ν z) (a_s ν z) := by
    rw [absorptionCoeff_apply]
    exact mul_nonneg (hκ₀.le.trans (hκ_b ν hν z hzI).1) (sub_nonneg.mpr (ha_b ν hν z hz).2)
  have hka_le : absorptionCoeff (κ ν z) (a_s ν z) ≤ κ₁ := by
    rw [absorptionCoeff_apply]
    exact (mul_le_of_le_one_right (hκ₀.le.trans (hκ_b ν hν z hzI).1)
      (sub_le_self 1 (ha_b ν hν z hz).1)).trans (hκ_b ν hν z hzI).2
  have hsum : |halfMoment (I_next ν z) 0 0 + halfMoment (I_next ν z) 0 1| ≤ 2 * Bν :=
    (abs_add_le _ _).trans (by linarith [hhm_b 0, hhm_b 1])
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hka_nn]
  exact (mul_le_mul hka_le hsum (abs_nonneg _) hκ₁).trans_eq (by dsimp [dom, Bν]; ring)

/-! ### 2. Operator Nonnegativity, Monotonicity, and Supersolution Invariance -/

/-- Nonnegativity of `vrrteStep` everywhere when boundary inflows and state intensities are
nonnegative. -/
theorem vrrteStep_nonneg {nMinus nPlus Y Z κ₁ T_max : ℝ} {M_I : ℝ → ℝ}
    {κ a_s β : ℝ → ℝ → ℝ} {n : ℝ → ℝ} {I0 IZ : ℝ → ℝ → Fin 2 → ℝ}
    {T : ℝ → ℝ} {I : ℝ → ℝ → ℝ → Fin 2 → ℝ}
    (hY : 0 < Y) (hYZ : Y < Z) (hnMinus : 0 < nMinus) (hnPlus : 0 < nPlus)
    (hn : (∀ y, y < Y → n y = nMinus) ∧ (∀ y, Y < y → n y = nPlus))
    (hκ_m : Measurable (Function.uncurry κ)) (ha_m : Measurable (Function.uncurry a_s))
    (hβ_m : Measurable (Function.uncurry β)) (hT_m : Measurable T)
    (hI_m : Measurable (fun p : ℝ × ℝ × ℝ ↦ I p.1 p.2.1 p.2.2))
    (hκ_b : ∀ ν ∈ Set.Ioi 0, ∀ z ∈ Set.Icc 0 Z, 0 ≤ κ ν z ∧ κ ν z ≤ κ₁)
    (ha_b : ∀ ν ∈ Set.Ioi 0, ∀ z ∈ Set.Ioo 0 Y ∪ Set.Ioo Y Z, a_s ν z ∈ Set.Icc 0 1)
    (hβ_b : ∀ ν ∈ Set.Ioi 0, ∀ z ∈ Set.Ioo 0 Y ∪ Set.Ioo Y Z, β ν z ∈ Set.Icc 0 1)
    (hI0_nn : ∀ ν ∈ Set.Ioi 0, ∀ μ ∈ Set.Icc (0 : ℝ) 1, ∀ i, 0 ≤ I0 ν μ i)
    (hIZ_nn : ∀ ν ∈ Set.Ioi 0, ∀ μ ∈ Set.Icc (-1 : ℝ) 0, ∀ i, 0 ≤ IZ ν μ i)
    (hT_b : ∀ z ∈ Set.Ioo 0 Y ∪ Set.Ioo Y Z, T z ≤ T_max)
    (hMI_nn : ∀ ν ∈ Set.Ioi 0, 0 ≤ M_I ν)
    (hI_b : ∀ ν ∈ Set.Ioi 0, ∀ z ∈ Set.Ioo 0 Y ∪ Set.Ioo Y Z,
      ∀ μ ∈ Set.Icc (-1 : ℝ) 1, ∀ i, 0 ≤ I ν z μ i ∧ I ν z μ i ≤ M_I ν) :
    let st := vrrteStep nMinus nPlus Y Z κ a_s β n I0 IZ T I
    (∀ z, 0 ≤ st.1 z) ∧ (∀ ν z μ i, 0 ≤ st.2 ν z μ i) := by
  intro st; constructor
  · intro z; dsimp [st]; rw [vrrteStep_apply]; dsimp only; rw [nextTempIoi_apply]; split_ifs
    · exact solveTempEqIoi_nonneg _ _
    · exact le_rfl
  · intro ν z μ i; dsimp [st]; rw [vrrteStep_apply]; dsimp only; rw [nextIntensity_apply]
    by_cases hp : 0 < ν ∧ z ∈ Set.Ioo 0 Y ∪ Set.Ioo Y Z ∧ μ ∈ Set.Icc (-1 : ℝ) 1
    · have h0Z : (0 : ℝ) ≤ Z := (hY.trans hYZ).le
      have hzI := Ioo_union_subset_Icc hY hYZ hp.2.1
      have hκ_int := intervalIntegrable_kappa_of_bdd h0Z
        (hκ_m.comp (measurable_const.prodMk measurable_id)) (hκ_b ν hp.1)
      have hI_abs : ∀ z' ∈ Set.Ioo 0 Y ∪ Set.Ioo Y Z,
          ∀ μ' ∈ Set.Icc (-1 : ℝ) 1, ∀ j, |I ν z' μ' j| ≤ M_I ν := fun z' hz' μ' hμ' j ↦ by
        rw [abs_of_nonneg (hI_b ν hp.1 z' hz' μ' hμ' j).1]
        exact (hI_b ν hp.1 z' hz' μ' hμ' j).2
      have hS_int := intervalIntegrable_mask_sourceFromState hY hYZ hnMinus hnPlus hn hκ_m ha_m
        hβ_m hT_m hI_m hp.1 (hκ_b ν hp.1) (ha_b ν hp.1) (hβ_b ν hp.1) hT_b
        (hMI_nn ν hp.1) hI_abs
      have hS_nn : ∀ z' ∈ Set.Icc 0 Z, ∀ η ∈ Set.Ioc (0 : ℝ) 1, ∀ j,
          0 ≤ maskSrc Y Z (fun y μ' ↦ sourceFromState κ a_s β n T I ν y μ') z' η j := by
        intro z' _ η hη j
        by_cases hz' : z' ∈ Set.Ioo 0 Y ∪ Set.Ioo Y Z
        · simp only [maskSrc, hz', ↓reduceIte, sourceFromState_apply]
          have hz'I := Ioo_union_subset_Icc hY hYZ hz'
          refine ilIrSource_nonneg (hκ_b ν hp.1 z' hz'I).1 (ha_b ν hp.1 z' hz')
            (hβ_b ν hp.1 z' hz') ?_ (fun μ' hμ' ↦ (hI_b ν hp.1 z' hz' μ' hμ' 0).1)
            (fun μ' hμ' ↦ (hI_b ν hp.1 z' hz' μ' hμ' 1).1) ⟨by linarith [hη.1], hη.2⟩ j
          rw [tildePlanck_apply]; exact div_nonneg (rescaledPlanck_nonneg _ _) (sq_nonneg _)
        · simp only [maskSrc, hz', ↓reduceIte, Pi.zero_apply, le_rfl]
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hp h]
      rw [← gensolCombined_fresnelJumpIlIr_congr_mask hY hYZ hzI]
      exact gensolCombined_fresnelJumpIlIr_nonneg hY hYZ hp.2.1 hnMinus hnPlus hn hκ_int hS_int
        (hI0_nn ν hp.1) (hIZ_nn ν hp.1) hS_nn hp.2.2 i
    · simp only [hp, ↓reduceIte, Pi.zero_apply, le_rfl]

/-- Monotonicity of `vrrteStep` in `(T, I)` (`NotesVRRTE3.tex:1035-1060`). -/
theorem vrrteStep_mono {nMinus nPlus Y Z κ₀ κ₁ T_max : ℝ} {CB M_I : ℝ → ℝ}
    {κ a_s β : ℝ → ℝ → ℝ} {n : ℝ → ℝ} {I0 IZ : ℝ → ℝ → Fin 2 → ℝ}
    {T₁ T₂ : ℝ → ℝ} {I₁ I₂ : ℝ → ℝ → ℝ → Fin 2 → ℝ}
    (hY : 0 < Y) (hYZ : Y < Z) (hnMinus : 0 < nMinus) (hnPlus : 0 < nPlus)
    (hn : (∀ y, y < Y → n y = nMinus) ∧ (∀ y, Y < y → n y = nPlus))
    (hκ_m : Measurable (Function.uncurry κ)) (ha_m : Measurable (Function.uncurry a_s))
    (hβ_m : Measurable (Function.uncurry β))
    (hI0_m : ∀ i, Measurable (fun p : ℝ × ℝ ↦ I0 p.1 p.2 i))
    (hIZ_m : ∀ i, Measurable (fun p : ℝ × ℝ ↦ IZ p.1 p.2 i))
    (hT1_m : Measurable T₁) (hT2_m : Measurable T₂)
    (hI1_m : Measurable (fun p : ℝ × ℝ × ℝ ↦ I₁ p.1 p.2.1 p.2.2))
    (hI2_m : Measurable (fun p : ℝ × ℝ × ℝ ↦ I₂ p.1 p.2.1 p.2.2))
    (hκ₀ : 0 < κ₀) (hκ_b : ∀ ν ∈ Set.Ioi 0, ∀ z ∈ Set.Icc 0 Z, κ ν z ∈ Set.Icc κ₀ κ₁)
    (ha_b : ∀ ν ∈ Set.Ioi 0, ∀ z ∈ Set.Ioo 0 Y ∪ Set.Ioo Y Z, a_s ν z ∈ Set.Icc 0 1)
    (hβ_b : ∀ ν ∈ Set.Ioi 0, ∀ z ∈ Set.Ioo 0 Y ∪ Set.Ioo Y Z, β ν z ∈ Set.Icc 0 1)
    (hκa_pos : ∀ z ∈ Set.Ioo 0 Y ∪ Set.Ioo Y Z,
      0 < volume ({ν ∈ Set.Ioi (0 : ℝ) | 0 < absorptionCoeff (κ ν z) (a_s ν z)}))
    (hCB_nn : ∀ ν ∈ Set.Ioi 0, 0 ≤ CB ν)
    (hI0_b : ∀ ν ∈ Set.Ioi 0, ∀ μ ∈ Set.Icc (0 : ℝ) 1, ∀ i, |I0 ν μ i| ≤ CB ν)
    (hIZ_b : ∀ ν ∈ Set.Ioi 0, ∀ μ ∈ Set.Icc (-1 : ℝ) 0, ∀ i, |IZ ν μ i| ≤ CB ν)
    (hCB_int : IntegrableOn CB (Set.Ioi 0))
    (hT1_b : ∀ z ∈ Set.Ioo 0 Y ∪ Set.Ioo Y Z, T₁ z ≤ T_max)
    (hT2_b : ∀ z ∈ Set.Ioo 0 Y ∪ Set.Ioo Y Z, T₂ z ≤ T_max)
    (hMI_nn : ∀ ν ∈ Set.Ioi 0, 0 ≤ M_I ν)
    (hI1_b : ∀ ν ∈ Set.Ioi 0, ∀ z ∈ Set.Ioo 0 Y ∪ Set.Ioo Y Z,
      ∀ μ ∈ Set.Icc (-1 : ℝ) 1, ∀ i, |I₁ ν z μ i| ≤ M_I ν)
    (hI2_b : ∀ ν ∈ Set.Ioi 0, ∀ z ∈ Set.Ioo 0 Y ∪ Set.Ioo Y Z,
      ∀ μ ∈ Set.Icc (-1 : ℝ) 1, ∀ i, |I₂ ν z μ i| ≤ M_I ν)
    (hMI_int : IntegrableOn M_I (Set.Ioi 0))
    (hT_le : ∀ z ∈ Set.Ioo 0 Y ∪ Set.Ioo Y Z, T₁ z ≤ T₂ z)
    (hI_le : ∀ ν ∈ Set.Ioi 0, ∀ z ∈ Set.Ioo 0 Y ∪ Set.Ioo Y Z,
      ∀ μ ∈ Set.Icc (-1 : ℝ) 1, ∀ i, I₁ ν z μ i ≤ I₂ ν z μ i) :
    let st₁ := vrrteStep nMinus nPlus Y Z κ a_s β n I0 IZ T₁ I₁
    let st₂ := vrrteStep nMinus nPlus Y Z κ a_s β n I0 IZ T₂ I₂
    (∀ z, st₁.1 z ≤ st₂.1 z) ∧ (∀ ν z μ i, st₁.2 ν z μ i ≤ st₂.2 ν z μ i) := by
  intro st₁ st₂
  have h0Z : (0 : ℝ) ≤ Z := (hY.trans hYZ).le
  have hκ₁ : 0 ≤ κ₁ := hκ₀.le.trans ((hκ_b 1 one_pos 0 ⟨le_rfl, h0Z⟩).1.trans
    (hκ_b 1 one_pos 0 ⟨le_rfl, h0Z⟩).2)
  have hI_mono : ∀ ν z μ i, st₁.2 ν z μ i ≤ st₂.2 ν z μ i := by
    intro ν z μ i; dsimp [st₁, st₂]; rw [vrrteStep_apply, vrrteStep_apply]
    simp only [nextIntensity_apply]
    by_cases hp : 0 < ν ∧ z ∈ Set.Ioo 0 Y ∪ Set.Ioo Y Z ∧ μ ∈ Set.Icc (-1 : ℝ) 1
    · have hzI := Ioo_union_subset_Icc hY hYZ hp.2.1
      have hκ_int : IntervalIntegrable (κ ν) volume 0 Z := intervalIntegrable_kappa_of_bdd h0Z
        (hκ_m.comp (measurable_const.prodMk measurable_id))
        fun y hy ↦ ⟨hκ₀.le.trans (hκ_b ν hp.1 y hy).1, (hκ_b ν hp.1 y hy).2⟩
      have hS1_int := intervalIntegrable_mask_sourceFromState hY hYZ hnMinus hnPlus hn hκ_m ha_m
        hβ_m hT1_m hI1_m hp.1 (fun y hy ↦ ⟨hκ₀.le.trans (hκ_b ν hp.1 y hy).1, (hκ_b ν hp.1 y hy).2⟩)
        (ha_b ν hp.1) (hβ_b ν hp.1) hT1_b (hMI_nn ν hp.1) (hI1_b ν hp.1)
      have hS2_int := intervalIntegrable_mask_sourceFromState hY hYZ hnMinus hnPlus hn hκ_m ha_m
        hβ_m hT2_m hI2_m hp.1 (fun y hy ↦ ⟨hκ₀.le.trans (hκ_b ν hp.1 y hy).1, (hκ_b ν hp.1 y hy).2⟩)
        (ha_b ν hp.1) (hβ_b ν hp.1) hT2_b (hMI_nn ν hp.1) (hI2_b ν hp.1)
      have hS_le : ∀ z' ∈ Set.Icc 0 Z, ∀ η ∈ Set.Ioc (0 : ℝ) 1, ∀ j,
          maskSrc Y Z (fun y μ' ↦ sourceFromState κ a_s β n T₁ I₁ ν y μ') z' η j ≤
            maskSrc Y Z (fun y μ' ↦ sourceFromState κ a_s β n T₂ I₂ ν y μ') z' η j := by
        intro z' _ η hη j
        by_cases hz' : z' ∈ Set.Ioo 0 Y ∪ Set.Ioo Y Z
        · simp only [maskSrc, hz', ↓reduceIte, sourceFromState_apply]
          have hz'I := Ioo_union_subset_Icc hY hYZ hz'
          have h1 := intervalIntegrable_I_of_bd hI1_m (hI1_b ν hp.1 z' hz')
          have h2 := intervalIntegrable_I_of_bd hI2_m (hI2_b ν hp.1 z' hz')
          exact ilIrSource_mono (hκ₀.le.trans (hκ_b ν hp.1 z' hz'I).1) (ha_b ν hp.1 z' hz')
            (hβ_b ν hp.1 z' hz') (tildePlanck_mono_temp hp.1 (hT_le z' hz'))
            ((intervalIntegrable_fin2_iff.mp h1) 0) ((intervalIntegrable_fin2_iff.mp h2) 0)
            ((intervalIntegrable_fin2_iff.mp h1) 1) ((intervalIntegrable_fin2_iff.mp h2) 1)
            (fun μ' hμ' ↦ hI_le ν hp.1 z' hz' μ' hμ' 0)
            (fun μ' hμ' ↦ hI_le ν hp.1 z' hz' μ' hμ' 1) ⟨by linarith [hη.1], hη.2⟩ j
        · simp only [maskSrc, hz', ↓reduceIte, le_rfl]
      simp only [hp]
      conv_lhs => rw [← gensolCombined_fresnelJumpIlIr_congr_mask hY hYZ hzI]
      conv_rhs => rw [← gensolCombined_fresnelJumpIlIr_congr_mask hY hYZ hzI]
      exact gensolCombined_fresnelJumpIlIr_mono hY hYZ hp.2.1 hnMinus hnPlus hn hκ_int hS1_int
        hS2_int (fun _ _ _ ↦ le_rfl) (fun _ _ _ ↦ le_rfl) hS_le hp.2.2 i
    · simp only [hp, ↓reduceIte, le_rfl]
  refine ⟨fun z ↦ ?_, hI_mono⟩
  dsimp [st₁, st₂]; rw [vrrteStep_apply, vrrteStep_apply]; dsimp only
  rw [nextTempIoi_apply, nextTempIoi_apply]
  by_cases hz : z ∈ Set.Ioo 0 Y ∪ Set.Ioo Y Z
  · have hzI := Ioo_union_subset_Icc hY hYZ hz
    have hnz : n z ≠ 0 := by
      rcases hz with hlt | hgt
      · rw [hn.1 z hlt.2]; exact hnMinus.ne'
      · rw [hn.2 z hgt.1]; exact hnPlus.ne'
    have hn2 : 0 < (n z) ^ 2 := sq_pos_of_ne_zero hnz
    have hka_nn : ∀ ν ∈ Set.Ioi (0 : ℝ),
        0 ≤ absorptionCoeff (κ ν z) (a_s ν z) / (n z) ^ 2 := fun ν hν ↦ by
      rw [absorptionCoeff_apply]
      exact div_nonneg (mul_nonneg (hκ₀.le.trans (hκ_b ν hν z hzI).1)
        (sub_nonneg.mpr (ha_b ν hν z hz).2)) hn2.le
    have hsup : {ν ∈ Set.Ioi (0 : ℝ) | 0 < absorptionCoeff (κ ν z) (a_s ν z) / (n z) ^ 2} =
        {ν ∈ Set.Ioi (0 : ℝ) | 0 < absorptionCoeff (κ ν z) (a_s ν z)} := by
      ext ν; simp only [Set.mem_ofPred_eq, Set.mem_Ioi, div_pos_iff_of_pos_right hn2]
    have hka_m : AEStronglyMeasurable (fun ν ↦ absorptionCoeff (κ ν z) (a_s ν z) / (n z) ^ 2)
        (volume.restrict (Set.Ioi 0)) := by
      have hm : Measurable fun ν ↦ absorptionCoeff (κ ν z) (a_s ν z) / (n z) ^ 2 := by
        simp only [absorptionCoeff_def]
        exact ((hκ_m.comp (measurable_id.prodMk measurable_const)).mul
          (measurable_const.sub (ha_m.comp (measurable_id.prodMk measurable_const)))).div_const _
      exact hm.aestronglyMeasurable
    have hka_bd : ∀ᵐ ν ∂volume.restrict (Set.Ioi 0),
        |absorptionCoeff (κ ν z) (a_s ν z) / (n z) ^ 2| ≤ κ₁ / (n z) ^ 2 := by
      refine ae_restrict_of_forall_mem measurableSet_Ioi fun ν hν ↦ ?_
      rw [abs_of_nonneg (hka_nn ν hν), absorptionCoeff_apply]
      refine div_le_div_of_nonneg_right ((mul_le_of_le_one_right
        (hκ₀.le.trans (hκ_b ν hν z hzI).1) (sub_le_self 1 (ha_b ν hν z hz).1)).trans
        (hκ_b ν hν z hzI).2) hn2.le
    have hint_div : ∀ T' : ℝ, 0 ≤ T' → IntegrableOn
        (fun ν ↦ (absorptionCoeff (κ ν z) (a_s ν z) / (n z) ^ 2) * rescaledPlanck ν T')
        (Set.Ioi 0) := fun T' _ ↦
      integrableOn_mul_rescaledPlanck_Ioi_of_bound hka_m hka_bd T'
    have hIn1_m := measurable_nextIntensity hY hYZ hn hκ_m ha_m hβ_m hI0_m hIZ_m hT1_m hI1_m
    have hIn2_m := measurable_nextIntensity hY hYZ hn hκ_m ha_m hβ_m hI0_m hIZ_m hT2_m hI2_m
    have hrhs1_int := integrableOn_nextTemp_integrand hY hYZ hnMinus hnPlus hn hκ_m ha_m hβ_m
      hI0_m hIZ_m hT1_m hI1_m hκ₀ hκ_b ha_b hβ_b hCB_nn hI0_b hIZ_b hCB_int hT1_b hMI_nn hI1_b
      hMI_int hz
    have hrhs2_int := integrableOn_nextTemp_integrand hY hYZ hnMinus hnPlus hn hκ_m ha_m hβ_m
      hI0_m hIZ_m hT2_m hI2_m hκ₀ hκ_b ha_b hβ_b hCB_nn hI0_b hIZ_b hCB_int hT2_b hMI_nn hI2_b
      hMI_int hz
    have hst1_eq : st₁.2 = nextIntensity nMinus nPlus Y Z κ a_s β n I0 IZ T₁ I₁ := by
      simp only [st₁, vrrteStep_apply]
    have hst2_eq : st₂.2 = nextIntensity nMinus nPlus Y Z κ a_s β n I0 IZ T₂ I₂ := by
      simp only [st₂, vrrteStep_apply]
    have hrhs_le : (∫ ν in Set.Ioi (0 : ℝ), absorptionCoeff (κ ν z) (a_s ν z) *
          (halfMoment (nextIntensity nMinus nPlus Y Z κ a_s β n I0 IZ T₁ I₁ ν z) 0 0 +
            halfMoment (nextIntensity nMinus nPlus Y Z κ a_s β n I0 IZ T₁ I₁ ν z) 0 1)) ≤
        ∫ ν in Set.Ioi (0 : ℝ), absorptionCoeff (κ ν z) (a_s ν z) *
          (halfMoment (nextIntensity nMinus nPlus Y Z κ a_s β n I0 IZ T₂ I₂ ν z) 0 0 +
            halfMoment (nextIntensity nMinus nPlus Y Z κ a_s β n I0 IZ T₂ I₂ ν z) 0 1) := by
      refine setIntegral_mono_on hrhs1_int hrhs2_int measurableSet_Ioi fun ν hν ↦ ?_
      have hB1 : ∀ μ' ∈ Set.Icc (-1 : ℝ) 1, ∀ j,
          |nextIntensity nMinus nPlus Y Z κ a_s β n I0 IZ T₁ I₁ ν z μ' j| ≤ CB ν +
            2 * (6 * κ₁ * (M_I ν + rescaledPlanck ν T_max / (min nMinus nPlus) ^ 2)) / κ₀ :=
        fun μ' _ j ↦ nextIntensity_abs_le hY hYZ hnMinus hnPlus hn hκ_m ha_m hβ_m hT1_m hI1_m
          hν hκ₀ (hκ_b ν hν) (ha_b ν hν) (hβ_b ν hν) (hCB_nn ν hν) (hI0_b ν hν) (hIZ_b ν hν)
          hT1_b (hMI_nn ν hν) (hI1_b ν hν) j
      have hB2 : ∀ μ' ∈ Set.Icc (-1 : ℝ) 1, ∀ j,
          |nextIntensity nMinus nPlus Y Z κ a_s β n I0 IZ T₂ I₂ ν z μ' j| ≤ CB ν +
            2 * (6 * κ₁ * (M_I ν + rescaledPlanck ν T_max / (min nMinus nPlus) ^ 2)) / κ₀ :=
        fun μ' _ j ↦ nextIntensity_abs_le hY hYZ hnMinus hnPlus hn hκ_m ha_m hβ_m hT2_m hI2_m
          hν hκ₀ (hκ_b ν hν) (ha_b ν hν) (hβ_b ν hν) (hCB_nn ν hν) (hI0_b ν hν) (hIZ_b ν hν)
          hT2_b (hMI_nn ν hν) (hI2_b ν hν) j
      have h1int := intervalIntegrable_I_of_bd hIn1_m hB1
      have h2int := intervalIntegrable_I_of_bd hIn2_m hB2
      have hka0 : 0 ≤ absorptionCoeff (κ ν z) (a_s ν z) := by
        rw [absorptionCoeff_apply]
        exact mul_nonneg (hκ₀.le.trans (hκ_b ν hν z hzI).1) (sub_nonneg.mpr (ha_b ν hν z hz).2)
      have hI_le' : ∀ μ' j,
          nextIntensity nMinus nPlus Y Z κ a_s β n I0 IZ T₁ I₁ ν z μ' j ≤
            nextIntensity nMinus nPlus Y Z κ a_s β n I0 IZ T₂ I₂ ν z μ' j :=
        fun μ' j ↦ by simpa only [← hst1_eq, ← hst2_eq] using hI_mono ν z μ' j
      refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) hka0
      · exact halfMoment_mono ⟨0, rfl⟩ h1int h2int (fun μ' _ j ↦ hI_le' μ' j) 0
      · exact halfMoment_mono ⟨0, rfl⟩ h1int h2int (fun μ' _ j ↦ hI_le' μ' j) 1
    simp only [hz, ↓reduceIte]
    exact solveTempEqIoi_mono_all hka_nn (hsup ▸ hκa_pos z hz) hint_div hrhs_le
  · simp only [hz, ↓reduceIte, le_rfl]

/-- Upper supersolution invariance: if `(T, I) ≤ (T_sup, I_sup)` and
`vrrteStep T_sup I_sup ≤ (T_sup, I_sup)`, then `vrrteStep T I ≤ (T_sup, I_sup)`. -/
theorem vrrteStep_le_supersol {nMinus nPlus Y Z κ₀ κ₁ T_max : ℝ} {CB M_I : ℝ → ℝ}
    {κ a_s β : ℝ → ℝ → ℝ} {n : ℝ → ℝ} {I0 IZ : ℝ → ℝ → Fin 2 → ℝ}
    {T T_sup : ℝ → ℝ} {I I_sup : ℝ → ℝ → ℝ → Fin 2 → ℝ}
    (hY : 0 < Y) (hYZ : Y < Z) (hnMinus : 0 < nMinus) (hnPlus : 0 < nPlus)
    (hn : (∀ y, y < Y → n y = nMinus) ∧ (∀ y, Y < y → n y = nPlus))
    (hκ_m : Measurable (Function.uncurry κ)) (ha_m : Measurable (Function.uncurry a_s))
    (hβ_m : Measurable (Function.uncurry β))
    (hI0_m : ∀ i, Measurable (fun p : ℝ × ℝ ↦ I0 p.1 p.2 i))
    (hIZ_m : ∀ i, Measurable (fun p : ℝ × ℝ ↦ IZ p.1 p.2 i))
    (hT_m : Measurable T) (hTsup_m : Measurable T_sup)
    (hI_m : Measurable (fun p : ℝ × ℝ × ℝ ↦ I p.1 p.2.1 p.2.2))
    (hIsup_m : Measurable (fun p : ℝ × ℝ × ℝ ↦ I_sup p.1 p.2.1 p.2.2))
    (hκ₀ : 0 < κ₀) (hκ_b : ∀ ν ∈ Set.Ioi 0, ∀ z ∈ Set.Icc 0 Z, κ ν z ∈ Set.Icc κ₀ κ₁)
    (ha_b : ∀ ν ∈ Set.Ioi 0, ∀ z ∈ Set.Ioo 0 Y ∪ Set.Ioo Y Z, a_s ν z ∈ Set.Icc 0 1)
    (hβ_b : ∀ ν ∈ Set.Ioi 0, ∀ z ∈ Set.Ioo 0 Y ∪ Set.Ioo Y Z, β ν z ∈ Set.Icc 0 1)
    (hκa_pos : ∀ z ∈ Set.Ioo 0 Y ∪ Set.Ioo Y Z,
      0 < volume ({ν ∈ Set.Ioi (0 : ℝ) | 0 < absorptionCoeff (κ ν z) (a_s ν z)}))
    (hCB_nn : ∀ ν ∈ Set.Ioi 0, 0 ≤ CB ν)
    (hI0_b : ∀ ν ∈ Set.Ioi 0, ∀ μ ∈ Set.Icc (0 : ℝ) 1, ∀ i, |I0 ν μ i| ≤ CB ν)
    (hIZ_b : ∀ ν ∈ Set.Ioi 0, ∀ μ ∈ Set.Icc (-1 : ℝ) 0, ∀ i, |IZ ν μ i| ≤ CB ν)
    (hCB_int : IntegrableOn CB (Set.Ioi 0))
    (hT_b : ∀ z ∈ Set.Ioo 0 Y ∪ Set.Ioo Y Z, T z ≤ T_max)
    (hTsup_b : ∀ z ∈ Set.Ioo 0 Y ∪ Set.Ioo Y Z, T_sup z ≤ T_max)
    (hMI_nn : ∀ ν ∈ Set.Ioi 0, 0 ≤ M_I ν)
    (hI_b : ∀ ν ∈ Set.Ioi 0, ∀ z ∈ Set.Ioo 0 Y ∪ Set.Ioo Y Z,
      ∀ μ ∈ Set.Icc (-1 : ℝ) 1, ∀ i, |I ν z μ i| ≤ M_I ν)
    (hIsup_b : ∀ ν ∈ Set.Ioi 0, ∀ z ∈ Set.Ioo 0 Y ∪ Set.Ioo Y Z,
      ∀ μ ∈ Set.Icc (-1 : ℝ) 1, ∀ i, |I_sup ν z μ i| ≤ M_I ν)
    (hMI_int : IntegrableOn M_I (Set.Ioi 0))
    (hT_le : ∀ z ∈ Set.Ioo 0 Y ∪ Set.Ioo Y Z, T z ≤ T_sup z)
    (hI_le : ∀ ν ∈ Set.Ioi 0, ∀ z ∈ Set.Ioo 0 Y ∪ Set.Ioo Y Z,
      ∀ μ ∈ Set.Icc (-1 : ℝ) 1, ∀ i, I ν z μ i ≤ I_sup ν z μ i)
    (hsup : let sup := vrrteStep nMinus nPlus Y Z κ a_s β n I0 IZ T_sup I_sup
      (∀ z, sup.1 z ≤ T_sup z) ∧ (∀ ν z μ i, sup.2 ν z μ i ≤ I_sup ν z μ i)) :
    let st := vrrteStep nMinus nPlus Y Z κ a_s β n I0 IZ T I
    (∀ z, st.1 z ≤ T_sup z) ∧ (∀ ν z μ i, st.2 ν z μ i ≤ I_sup ν z μ i) := by
  have hm := vrrteStep_mono hY hYZ hnMinus hnPlus hn hκ_m ha_m hβ_m hI0_m hIZ_m hT_m hTsup_m
    hI_m hIsup_m hκ₀ hκ_b ha_b hβ_b hκa_pos hCB_nn hI0_b hIZ_b hCB_int hT_b hTsup_b hMI_nn hI_b
    hIsup_b hMI_int hT_le hI_le
  exact ⟨fun z ↦ (hm.1 z).trans (hsup.1 z), fun ν z μ i ↦ (hm.2 ν z μ i).trans (hsup.2 ν z μ i)⟩

/-! ### 3. Monotone Iterates and Sandwich Ordering -/

private lemma h_int_from_bounds {Y Z κ₀ κ₁ : ℝ} {κ a_s : ℝ → ℝ → ℝ}
    (hY : 0 < Y) (hYZ : Y < Z) (hκ_m : Measurable (Function.uncurry κ))
    (ha_m : Measurable (Function.uncurry a_s)) (hκ₀ : 0 < κ₀)
    (hκ_b : ∀ ν ∈ Set.Ioi 0, ∀ z ∈ Set.Icc 0 Z, κ ν z ∈ Set.Icc κ₀ κ₁)
    (ha_b : ∀ ν ∈ Set.Ioi 0, ∀ z ∈ Set.Ioo 0 Y ∪ Set.Ioo Y Z, a_s ν z ∈ Set.Icc 0 1) :
    ∀ z ∈ Set.Ioo 0 Y ∪ Set.Ioo Y Z, ∀ T' : ℝ, 0 ≤ T' →
      IntegrableOn (fun ν ↦ absorptionCoeff (κ ν z) (a_s ν z) * rescaledPlanck ν T')
        (Set.Ioi (0 : ℝ)) := by
  intro z hz T' _
  have hzI := Ioo_union_subset_Icc hY hYZ hz
  have hm : Measurable fun ν ↦ absorptionCoeff (κ ν z) (a_s ν z) := by
    simp only [absorptionCoeff_def]
    exact (hκ_m.comp (measurable_id.prodMk measurable_const)).mul
      (measurable_const.sub (ha_m.comp (measurable_id.prodMk measurable_const)))
  refine integrableOn_mul_rescaledPlanck_Ioi_of_bound (C := κ₁) hm.aestronglyMeasurable ?_ T'
  refine ae_restrict_of_forall_mem measurableSet_Ioi fun ν hν ↦ ?_
  rw [absorptionCoeff_apply, abs_of_nonneg (mul_nonneg (hκ₀.le.trans (hκ_b ν hν z hzI).1)
    (sub_nonneg.mpr (ha_b ν hν z hz).2))]
  exact (mul_le_of_le_one_right (hκ₀.le.trans (hκ_b ν hν z hzI).1)
    (sub_le_self 1 (ha_b ν hν z hz).1)).trans (hκ_b ν hν z hzI).2

private lemma vrrteIterate_invariant_core {nMinus nPlus Y Z κ₀ κ₁ T_max : ℝ} {CB M_I : ℝ → ℝ}
    {κ a_s β : ℝ → ℝ → ℝ} {n : ℝ → ℝ} {I0 IZ : ℝ → ℝ → Fin 2 → ℝ}
    {T₀ T_sup : ℝ → ℝ} {I₀ I_sup : ℝ → ℝ → ℝ → Fin 2 → ℝ}
    (hY : 0 < Y) (hYZ : Y < Z) (hnMinus : 0 < nMinus) (hnPlus : 0 < nPlus)
    (hn : (∀ y, y < Y → n y = nMinus) ∧ (∀ y, Y < y → n y = nPlus))
    (hκ_m : Measurable (Function.uncurry κ)) (ha_m : Measurable (Function.uncurry a_s))
    (hβ_m : Measurable (Function.uncurry β))
    (hI0_m : ∀ i, Measurable (fun p : ℝ × ℝ ↦ I0 p.1 p.2 i))
    (hIZ_m : ∀ i, Measurable (fun p : ℝ × ℝ ↦ IZ p.1 p.2 i))
    (hT0_m : Measurable T₀) (hTsup_m : Measurable T_sup)
    (hI0_s_m : Measurable (fun p : ℝ × ℝ × ℝ ↦ I₀ p.1 p.2.1 p.2.2))
    (hIsup_m : Measurable (fun p : ℝ × ℝ × ℝ ↦ I_sup p.1 p.2.1 p.2.2))
    (hκ₀ : 0 < κ₀) (hκ_b : ∀ ν ∈ Set.Ioi 0, ∀ z ∈ Set.Icc 0 Z, κ ν z ∈ Set.Icc κ₀ κ₁)
    (ha_b : ∀ ν ∈ Set.Ioi 0, ∀ z ∈ Set.Ioo 0 Y ∪ Set.Ioo Y Z, a_s ν z ∈ Set.Icc 0 1)
    (hβ_b : ∀ ν ∈ Set.Ioi 0, ∀ z ∈ Set.Ioo 0 Y ∪ Set.Ioo Y Z, β ν z ∈ Set.Icc 0 1)
    (hκa_pos : ∀ z ∈ Set.Ioo 0 Y ∪ Set.Ioo Y Z,
      0 < volume ({ν ∈ Set.Ioi (0 : ℝ) | 0 < absorptionCoeff (κ ν z) (a_s ν z)}))
    (hCB_nn : ∀ ν ∈ Set.Ioi 0, 0 ≤ CB ν)
    (hI0_nn : ∀ ν ∈ Set.Ioi 0, ∀ μ ∈ Set.Icc (0 : ℝ) 1, ∀ i, 0 ≤ I0 ν μ i)
    (hIZ_nn : ∀ ν ∈ Set.Ioi 0, ∀ μ ∈ Set.Icc (-1 : ℝ) 0, ∀ i, 0 ≤ IZ ν μ i)
    (hI0_b : ∀ ν ∈ Set.Ioi 0, ∀ μ ∈ Set.Icc (0 : ℝ) 1, ∀ i, I0 ν μ i ≤ CB ν)
    (hIZ_b : ∀ ν ∈ Set.Ioi 0, ∀ μ ∈ Set.Icc (-1 : ℝ) 0, ∀ i, IZ ν μ i ≤ CB ν)
    (hCB_int : IntegrableOn CB (Set.Ioi 0))
    (hT0_nn : ∀ z, 0 ≤ T₀ z) (hI0_s_nn : ∀ ν z μ i, 0 ≤ I₀ ν z μ i)
    (hT0_le : ∀ z, T₀ z ≤ T_sup z) (hI0_s_le : ∀ ν z μ i, I₀ ν z μ i ≤ I_sup ν z μ i)
    (hTsup_b : ∀ z ∈ Set.Ioo 0 Y ∪ Set.Ioo Y Z, T_sup z ≤ T_max)
    (hMI_nn : ∀ ν ∈ Set.Ioi 0, 0 ≤ M_I ν)
    (hIsup_nn : ∀ ν z μ i, 0 ≤ I_sup ν z μ i)
    (hIsup_b : ∀ ν ∈ Set.Ioi 0, ∀ z ∈ Set.Ioo 0 Y ∪ Set.Ioo Y Z,
      ∀ μ ∈ Set.Icc (-1 : ℝ) 1, ∀ i, I_sup ν z μ i ≤ M_I ν)
    (hMI_int : IntegrableOn M_I (Set.Ioi 0))
    (hsup : let sup := vrrteStep nMinus nPlus Y Z κ a_s β n I0 IZ T_sup I_sup
      (∀ z, sup.1 z ≤ T_sup z) ∧ (∀ ν z μ i, sup.2 ν z μ i ≤ I_sup ν z μ i)) (m : ℕ) :
    let seq := vrrteIterate nMinus nPlus Y Z κ a_s β n I0 IZ T₀ I₀
    (Measurable (seq m).1 ∧ Measurable (fun p : ℝ × ℝ × ℝ ↦ (seq m).2 p.1 p.2.1 p.2.2)) ∧
      ((∀ z, 0 ≤ (seq m).1 z) ∧ (∀ ν z μ i, 0 ≤ (seq m).2 ν z μ i)) ∧
      ((∀ z, (seq m).1 z ≤ T_sup z) ∧ (∀ ν z μ i, (seq m).2 ν z μ i ≤ I_sup ν z μ i)) := by
  intro seq
  have hI0_abs : ∀ ν ∈ Set.Ioi 0, ∀ μ ∈ Set.Icc (0 : ℝ) 1, ∀ i, |I0 ν μ i| ≤ CB ν :=
    fun ν hν μ hμ i ↦ (abs_of_nonneg (hI0_nn ν hν μ hμ i)).trans_le (hI0_b ν hν μ hμ i)
  have hIZ_abs : ∀ ν ∈ Set.Ioi 0, ∀ μ ∈ Set.Icc (-1 : ℝ) 0, ∀ i, |IZ ν μ i| ≤ CB ν :=
    fun ν hν μ hμ i ↦ (abs_of_nonneg (hIZ_nn ν hν μ hμ i)).trans_le (hIZ_b ν hν μ hμ i)
  have hIsup_abs : ∀ ν ∈ Set.Ioi 0, ∀ z ∈ Set.Ioo 0 Y ∪ Set.Ioo Y Z,
      ∀ μ ∈ Set.Icc (-1 : ℝ) 1, ∀ i, |I_sup ν z μ i| ≤ M_I ν :=
    fun ν hν z hz μ hμ i ↦ (abs_of_nonneg (hIsup_nn ν z μ i)).trans_le (hIsup_b ν hν z hz μ hμ i)
  have hκa_nn : ∀ z ∈ Set.Ioo 0 Y ∪ Set.Ioo Y Z,
      ∀ ν ∈ Set.Ioi (0 : ℝ), 0 ≤ absorptionCoeff (κ ν z) (a_s ν z) := fun z hz ν hν ↦ by
    rw [absorptionCoeff_apply]
    exact mul_nonneg (hκ₀.le.trans (hκ_b ν hν z (Ioo_union_subset_Icc hY hYZ hz)).1)
      (sub_nonneg.mpr (ha_b ν hν z hz).2)
  have h_int := h_int_from_bounds hY hYZ hκ_m ha_m hκ₀ hκ_b ha_b
  induction m with
  | zero =>
    simp only [seq, vrrteIterate_zero]
    exact ⟨⟨hT0_m, hI0_s_m⟩, ⟨hT0_nn, hI0_s_nn⟩, ⟨hT0_le, hI0_s_le⟩⟩
  | succ m ih =>
    rcases ih with ⟨⟨hTm, hIm⟩, ⟨hTnn, hInn⟩, ⟨hTle, hIle⟩⟩
    have hm := vrrteStep_measurable hY hYZ hnMinus hnPlus hn hκ_m ha_m hβ_m hI0_m hIZ_m
      hκa_nn hκa_pos h_int hTm hIm
    have hIabs : ∀ ν ∈ Set.Ioi 0, ∀ z ∈ Set.Ioo 0 Y ∪ Set.Ioo Y Z,
        ∀ μ ∈ Set.Icc (-1 : ℝ) 1, ∀ i, |(seq m).2 ν z μ i| ≤ M_I ν :=
      fun ν hν z hz μ hμ i ↦ (abs_of_nonneg (hInn ν z μ i)).trans_le
        ((hIle ν z μ i).trans (hIsup_b ν hν z hz μ hμ i))
    have hTb : ∀ z ∈ Set.Ioo 0 Y ∪ Set.Ioo Y Z, (seq m).1 z ≤ T_max :=
      fun z hz ↦ (hTle z).trans (hTsup_b z hz)
    have hnn := vrrteStep_nonneg hY hYZ hnMinus hnPlus hn hκ_m ha_m hβ_m hTm hIm
      (fun ν hν z hzI ↦ ⟨hκ₀.le.trans (hκ_b ν hν z hzI).1, (hκ_b ν hν z hzI).2⟩)
      ha_b hβ_b hI0_nn hIZ_nn hTb hMI_nn
      fun ν hν z hz μ hμ i ↦ ⟨hInn ν z μ i, (hIle ν z μ i).trans (hIsup_b ν hν z hz μ hμ i)⟩
    have hbd := vrrteStep_le_supersol hY hYZ hnMinus hnPlus hn hκ_m ha_m hβ_m hI0_m hIZ_m
      hTm hTsup_m hIm hIsup_m hκ₀ hκ_b ha_b hβ_b hκa_pos hCB_nn hI0_abs hIZ_abs hCB_int
      hTb hTsup_b hMI_nn hIabs hIsup_abs hMI_int (fun z _ ↦ hTle z)
      (fun ν _ z _ μ _ i ↦ hIle ν z μ i) hsup
    simpa only [seq, vrrteIterate_succ] using ⟨hm, hnn, hbd⟩

/-- Starting from `(0, 0)` below a nonnegative measurable supersolution `(T_sup, I_sup)`,
`vrrteIterate` stays measurable, nonnegative, pointwise nondecreasing in `m`, and bounded above by
`(T_sup, I_sup)`. -/
theorem vrrteIterate_increasing {nMinus nPlus Y Z κ₀ κ₁ T_max : ℝ} {CB M_I : ℝ → ℝ}
    {κ a_s β : ℝ → ℝ → ℝ} {n : ℝ → ℝ} {I0 IZ : ℝ → ℝ → Fin 2 → ℝ}
    {T_sup : ℝ → ℝ} {I_sup : ℝ → ℝ → ℝ → Fin 2 → ℝ}
    (hY : 0 < Y) (hYZ : Y < Z) (hnMinus : 0 < nMinus) (hnPlus : 0 < nPlus)
    (hn : (∀ y, y < Y → n y = nMinus) ∧ (∀ y, Y < y → n y = nPlus))
    (hκ_m : Measurable (Function.uncurry κ)) (ha_m : Measurable (Function.uncurry a_s))
    (hβ_m : Measurable (Function.uncurry β))
    (hI0_m : ∀ i, Measurable (fun p : ℝ × ℝ ↦ I0 p.1 p.2 i))
    (hIZ_m : ∀ i, Measurable (fun p : ℝ × ℝ ↦ IZ p.1 p.2 i))
    (hTsup_m : Measurable T_sup)
    (hIsup_m : Measurable (fun p : ℝ × ℝ × ℝ ↦ I_sup p.1 p.2.1 p.2.2))
    (hκ₀ : 0 < κ₀) (hκ_b : ∀ ν ∈ Set.Ioi 0, ∀ z ∈ Set.Icc 0 Z, κ ν z ∈ Set.Icc κ₀ κ₁)
    (ha_b : ∀ ν ∈ Set.Ioi 0, ∀ z ∈ Set.Ioo 0 Y ∪ Set.Ioo Y Z, a_s ν z ∈ Set.Icc 0 1)
    (hβ_b : ∀ ν ∈ Set.Ioi 0, ∀ z ∈ Set.Ioo 0 Y ∪ Set.Ioo Y Z, β ν z ∈ Set.Icc 0 1)
    (hκa_pos : ∀ z ∈ Set.Ioo 0 Y ∪ Set.Ioo Y Z,
      0 < volume ({ν ∈ Set.Ioi (0 : ℝ) | 0 < absorptionCoeff (κ ν z) (a_s ν z)}))
    (hCB_nn : ∀ ν ∈ Set.Ioi 0, 0 ≤ CB ν)
    (hI0_nn : ∀ ν ∈ Set.Ioi 0, ∀ μ ∈ Set.Icc (0 : ℝ) 1, ∀ i, 0 ≤ I0 ν μ i)
    (hIZ_nn : ∀ ν ∈ Set.Ioi 0, ∀ μ ∈ Set.Icc (-1 : ℝ) 0, ∀ i, 0 ≤ IZ ν μ i)
    (hI0_b : ∀ ν ∈ Set.Ioi 0, ∀ μ ∈ Set.Icc (0 : ℝ) 1, ∀ i, I0 ν μ i ≤ CB ν)
    (hIZ_b : ∀ ν ∈ Set.Ioi 0, ∀ μ ∈ Set.Icc (-1 : ℝ) 0, ∀ i, IZ ν μ i ≤ CB ν)
    (hCB_int : IntegrableOn CB (Set.Ioi 0))
    (hTsup_nn : ∀ z, 0 ≤ T_sup z)
    (hTsup_b : ∀ z ∈ Set.Ioo 0 Y ∪ Set.Ioo Y Z, T_sup z ≤ T_max)
    (hMI_nn : ∀ ν ∈ Set.Ioi 0, 0 ≤ M_I ν)
    (hIsup_nn : ∀ ν z μ i, 0 ≤ I_sup ν z μ i)
    (hIsup_b : ∀ ν ∈ Set.Ioi 0, ∀ z ∈ Set.Ioo 0 Y ∪ Set.Ioo Y Z,
      ∀ μ ∈ Set.Icc (-1 : ℝ) 1, ∀ i, I_sup ν z μ i ≤ M_I ν)
    (hMI_int : IntegrableOn M_I (Set.Ioi 0))
    (hsup : let sup := vrrteStep nMinus nPlus Y Z κ a_s β n I0 IZ T_sup I_sup
      (∀ z, sup.1 z ≤ T_sup z) ∧ (∀ ν z μ i, sup.2 ν z μ i ≤ I_sup ν z μ i)) :
    let seq := vrrteIterate nMinus nPlus Y Z κ a_s β n I0 IZ (fun _ ↦ 0) (fun _ _ _ _ ↦ 0)
    (∀ m, Measurable (seq m).1 ∧ Measurable (fun p : ℝ × ℝ × ℝ ↦ (seq m).2 p.1 p.2.1 p.2.2)) ∧
      (∀ m, (∀ z, 0 ≤ (seq m).1 z) ∧ (∀ ν z μ i, 0 ≤ (seq m).2 ν z μ i)) ∧
      (∀ m, (∀ z, (seq m).1 z ≤ T_sup z) ∧ (∀ ν z μ i, (seq m).2 ν z μ i ≤ I_sup ν z μ i)) ∧
      (∀ m, (∀ z, (seq m).1 z ≤ (seq (m + 1)).1 z) ∧
        (∀ ν z μ i, (seq m).2 ν z μ i ≤ (seq (m + 1)).2 ν z μ i)) := by
  intro seq
  have hI0_abs : ∀ ν ∈ Set.Ioi 0, ∀ μ ∈ Set.Icc (0 : ℝ) 1, ∀ i, |I0 ν μ i| ≤ CB ν :=
    fun ν hν μ hμ i ↦ (abs_of_nonneg (hI0_nn ν hν μ hμ i)).trans_le (hI0_b ν hν μ hμ i)
  have hIZ_abs : ∀ ν ∈ Set.Ioi 0, ∀ μ ∈ Set.Icc (-1 : ℝ) 0, ∀ i, |IZ ν μ i| ≤ CB ν :=
    fun ν hν μ hμ i ↦ (abs_of_nonneg (hIZ_nn ν hν μ hμ i)).trans_le (hIZ_b ν hν μ hμ i)
  have hcore := vrrteIterate_invariant_core hY hYZ hnMinus hnPlus hn hκ_m ha_m hβ_m hI0_m hIZ_m
    measurable_const hTsup_m measurable_const hIsup_m hκ₀ hκ_b ha_b hβ_b hκa_pos hCB_nn hI0_nn
    hIZ_nn hI0_b hIZ_b hCB_int (fun _ ↦ le_rfl) (fun _ _ _ _ ↦ le_rfl) hTsup_nn hIsup_nn
    hTsup_b hMI_nn hIsup_nn hIsup_b hMI_int hsup
  refine ⟨fun m ↦ (hcore m).1, fun m ↦ (hcore m).2.1, fun m ↦ (hcore m).2.2, fun m ↦ ?_⟩
  induction m with
  | zero =>
    simp only [seq, vrrteIterate_zero]
    exact ⟨fun z ↦ (hcore 1).2.1.1 z, fun ν z μ i ↦ (hcore 1).2.1.2 ν z μ i⟩
  | succ m ih =>
    rcases hcore m with ⟨⟨hTm, hIm⟩, ⟨_, hInn⟩, ⟨hTle, hIle⟩⟩
    rcases hcore (m + 1) with ⟨⟨hTm1, hIm1⟩, ⟨_, hInn1⟩, ⟨hTle1, hIle1⟩⟩
    have hIabs : ∀ ν ∈ Set.Ioi 0, ∀ z ∈ Set.Ioo 0 Y ∪ Set.Ioo Y Z,
        ∀ μ ∈ Set.Icc (-1 : ℝ) 1, ∀ i, |(seq m).2 ν z μ i| ≤ M_I ν :=
      fun ν hν z hz μ hμ i ↦ (abs_of_nonneg (hInn ν z μ i)).trans_le
        ((hIle ν z μ i).trans (hIsup_b ν hν z hz μ hμ i))
    have hIabs1 : ∀ ν ∈ Set.Ioi 0, ∀ z ∈ Set.Ioo 0 Y ∪ Set.Ioo Y Z,
        ∀ μ ∈ Set.Icc (-1 : ℝ) 1, ∀ i, |(seq (m + 1)).2 ν z μ i| ≤ M_I ν :=
      fun ν hν z hz μ hμ i ↦ (abs_of_nonneg (hInn1 ν z μ i)).trans_le
        ((hIle1 ν z μ i).trans (hIsup_b ν hν z hz μ hμ i))
    simpa only [seq, vrrteIterate_succ] using
      vrrteStep_mono hY hYZ hnMinus hnPlus hn hκ_m ha_m hβ_m hI0_m hIZ_m hTm hTm1 hIm hIm1
        hκ₀ hκ_b ha_b hβ_b hκa_pos hCB_nn hI0_abs hIZ_abs hCB_int
        (fun z hz ↦ (hTle z).trans (hTsup_b z hz))
        (fun z hz ↦ (hTle1 z).trans (hTsup_b z hz)) hMI_nn hIabs hIabs1 hMI_int
        (fun z _ ↦ ih.1 z) (fun ν _ z _ μ _ i ↦ ih.2 ν z μ i)

/-- Starting from a nonnegative measurable supersolution `(T_sup, I_sup)`, `vrrteIterate` stays
measurable, nonnegative, bounded above by `(T_sup, I_sup)`, and pointwise nonincreasing in `m`. -/
theorem vrrteIterate_decreasing {nMinus nPlus Y Z κ₀ κ₁ T_max : ℝ} {CB M_I : ℝ → ℝ}
    {κ a_s β : ℝ → ℝ → ℝ} {n : ℝ → ℝ} {I0 IZ : ℝ → ℝ → Fin 2 → ℝ}
    {T_sup : ℝ → ℝ} {I_sup : ℝ → ℝ → ℝ → Fin 2 → ℝ}
    (hY : 0 < Y) (hYZ : Y < Z) (hnMinus : 0 < nMinus) (hnPlus : 0 < nPlus)
    (hn : (∀ y, y < Y → n y = nMinus) ∧ (∀ y, Y < y → n y = nPlus))
    (hκ_m : Measurable (Function.uncurry κ)) (ha_m : Measurable (Function.uncurry a_s))
    (hβ_m : Measurable (Function.uncurry β))
    (hI0_m : ∀ i, Measurable (fun p : ℝ × ℝ ↦ I0 p.1 p.2 i))
    (hIZ_m : ∀ i, Measurable (fun p : ℝ × ℝ ↦ IZ p.1 p.2 i))
    (hTsup_m : Measurable T_sup)
    (hIsup_m : Measurable (fun p : ℝ × ℝ × ℝ ↦ I_sup p.1 p.2.1 p.2.2))
    (hκ₀ : 0 < κ₀) (hκ_b : ∀ ν ∈ Set.Ioi 0, ∀ z ∈ Set.Icc 0 Z, κ ν z ∈ Set.Icc κ₀ κ₁)
    (ha_b : ∀ ν ∈ Set.Ioi 0, ∀ z ∈ Set.Ioo 0 Y ∪ Set.Ioo Y Z, a_s ν z ∈ Set.Icc 0 1)
    (hβ_b : ∀ ν ∈ Set.Ioi 0, ∀ z ∈ Set.Ioo 0 Y ∪ Set.Ioo Y Z, β ν z ∈ Set.Icc 0 1)
    (hκa_pos : ∀ z ∈ Set.Ioo 0 Y ∪ Set.Ioo Y Z,
      0 < volume ({ν ∈ Set.Ioi (0 : ℝ) | 0 < absorptionCoeff (κ ν z) (a_s ν z)}))
    (hCB_nn : ∀ ν ∈ Set.Ioi 0, 0 ≤ CB ν)
    (hI0_nn : ∀ ν ∈ Set.Ioi 0, ∀ μ ∈ Set.Icc (0 : ℝ) 1, ∀ i, 0 ≤ I0 ν μ i)
    (hIZ_nn : ∀ ν ∈ Set.Ioi 0, ∀ μ ∈ Set.Icc (-1 : ℝ) 0, ∀ i, 0 ≤ IZ ν μ i)
    (hI0_b : ∀ ν ∈ Set.Ioi 0, ∀ μ ∈ Set.Icc (0 : ℝ) 1, ∀ i, I0 ν μ i ≤ CB ν)
    (hIZ_b : ∀ ν ∈ Set.Ioi 0, ∀ μ ∈ Set.Icc (-1 : ℝ) 0, ∀ i, IZ ν μ i ≤ CB ν)
    (hCB_int : IntegrableOn CB (Set.Ioi 0))
    (hTsup_nn : ∀ z, 0 ≤ T_sup z)
    (hTsup_b : ∀ z ∈ Set.Ioo 0 Y ∪ Set.Ioo Y Z, T_sup z ≤ T_max)
    (hMI_nn : ∀ ν ∈ Set.Ioi 0, 0 ≤ M_I ν)
    (hIsup_nn : ∀ ν z μ i, 0 ≤ I_sup ν z μ i)
    (hIsup_b : ∀ ν ∈ Set.Ioi 0, ∀ z ∈ Set.Ioo 0 Y ∪ Set.Ioo Y Z,
      ∀ μ ∈ Set.Icc (-1 : ℝ) 1, ∀ i, I_sup ν z μ i ≤ M_I ν)
    (hMI_int : IntegrableOn M_I (Set.Ioi 0))
    (hsup : let sup := vrrteStep nMinus nPlus Y Z κ a_s β n I0 IZ T_sup I_sup
      (∀ z, sup.1 z ≤ T_sup z) ∧ (∀ ν z μ i, sup.2 ν z μ i ≤ I_sup ν z μ i)) :
    let seq := vrrteIterate nMinus nPlus Y Z κ a_s β n I0 IZ T_sup I_sup
    (∀ m, Measurable (seq m).1 ∧ Measurable (fun p : ℝ × ℝ × ℝ ↦ (seq m).2 p.1 p.2.1 p.2.2)) ∧
      (∀ m, (∀ z, 0 ≤ (seq m).1 z) ∧ (∀ ν z μ i, 0 ≤ (seq m).2 ν z μ i)) ∧
      (∀ m, (∀ z, (seq m).1 z ≤ T_sup z) ∧ (∀ ν z μ i, (seq m).2 ν z μ i ≤ I_sup ν z μ i)) ∧
      (∀ m, (∀ z, (seq (m + 1)).1 z ≤ (seq m).1 z) ∧
        (∀ ν z μ i, (seq (m + 1)).2 ν z μ i ≤ (seq m).2 ν z μ i)) := by
  intro seq
  have hI0_abs : ∀ ν ∈ Set.Ioi 0, ∀ μ ∈ Set.Icc (0 : ℝ) 1, ∀ i, |I0 ν μ i| ≤ CB ν :=
    fun ν hν μ hμ i ↦ (abs_of_nonneg (hI0_nn ν hν μ hμ i)).trans_le (hI0_b ν hν μ hμ i)
  have hIZ_abs : ∀ ν ∈ Set.Ioi 0, ∀ μ ∈ Set.Icc (-1 : ℝ) 0, ∀ i, |IZ ν μ i| ≤ CB ν :=
    fun ν hν μ hμ i ↦ (abs_of_nonneg (hIZ_nn ν hν μ hμ i)).trans_le (hIZ_b ν hν μ hμ i)
  have hcore := vrrteIterate_invariant_core hY hYZ hnMinus hnPlus hn hκ_m ha_m hβ_m hI0_m hIZ_m
    hTsup_m hTsup_m hIsup_m hIsup_m hκ₀ hκ_b ha_b hβ_b hκa_pos hCB_nn hI0_nn hIZ_nn hI0_b
    hIZ_b hCB_int hTsup_nn hIsup_nn (fun _ ↦ le_rfl) (fun _ _ _ _ ↦ le_rfl) hTsup_b hMI_nn
    hIsup_nn hIsup_b hMI_int hsup
  refine ⟨fun m ↦ (hcore m).1, fun m ↦ (hcore m).2.1, fun m ↦ (hcore m).2.2, fun m ↦ ?_⟩
  induction m with
  | zero =>
    simp only [seq, vrrteIterate_succ, vrrteIterate_zero]
    exact hsup
  | succ m ih =>
    rcases hcore m with ⟨⟨hTm, hIm⟩, ⟨_, hInn⟩, ⟨hTle, hIle⟩⟩
    rcases hcore (m + 1) with ⟨⟨hTm1, hIm1⟩, ⟨_, hInn1⟩, ⟨hTle1, hIle1⟩⟩
    have hIabs : ∀ ν ∈ Set.Ioi 0, ∀ z ∈ Set.Ioo 0 Y ∪ Set.Ioo Y Z,
        ∀ μ ∈ Set.Icc (-1 : ℝ) 1, ∀ i, |(seq m).2 ν z μ i| ≤ M_I ν :=
      fun ν hν z hz μ hμ i ↦ (abs_of_nonneg (hInn ν z μ i)).trans_le
        ((hIle ν z μ i).trans (hIsup_b ν hν z hz μ hμ i))
    have hIabs1 : ∀ ν ∈ Set.Ioi 0, ∀ z ∈ Set.Ioo 0 Y ∪ Set.Ioo Y Z,
        ∀ μ ∈ Set.Icc (-1 : ℝ) 1, ∀ i, |(seq (m + 1)).2 ν z μ i| ≤ M_I ν :=
      fun ν hν z hz μ hμ i ↦ (abs_of_nonneg (hInn1 ν z μ i)).trans_le
        ((hIle1 ν z μ i).trans (hIsup_b ν hν z hz μ hμ i))
    simpa only [seq, vrrteIterate_succ] using
      vrrteStep_mono hY hYZ hnMinus hnPlus hn hκ_m ha_m hβ_m hI0_m hIZ_m hTm1 hTm hIm1 hIm
        hκ₀ hκ_b ha_b hβ_b hκa_pos hCB_nn hI0_abs hIZ_abs hCB_int
        (fun z hz ↦ (hTle1 z).trans (hTsup_b z hz))
        (fun z hz ↦ (hTle z).trans (hTsup_b z hz)) hMI_nn hIabs1 hIabs hMI_int
        (fun z _ ↦ ih.1 z) (fun ν _ z _ μ _ i ↦ ih.2 ν z μ i)

/-- Sandwich ordering between the increasing iterates from `(0, 0)` and the decreasing iterates
from a supersolution `(T_sup, I_sup)`. -/
theorem vrrteIterate_sandwich {nMinus nPlus Y Z κ₀ κ₁ T_max : ℝ} {CB M_I : ℝ → ℝ}
    {κ a_s β : ℝ → ℝ → ℝ} {n : ℝ → ℝ} {I0 IZ : ℝ → ℝ → Fin 2 → ℝ}
    {T_sup : ℝ → ℝ} {I_sup : ℝ → ℝ → ℝ → Fin 2 → ℝ}
    (hY : 0 < Y) (hYZ : Y < Z) (hnMinus : 0 < nMinus) (hnPlus : 0 < nPlus)
    (hn : (∀ y, y < Y → n y = nMinus) ∧ (∀ y, Y < y → n y = nPlus))
    (hκ_m : Measurable (Function.uncurry κ)) (ha_m : Measurable (Function.uncurry a_s))
    (hβ_m : Measurable (Function.uncurry β))
    (hI0_m : ∀ i, Measurable (fun p : ℝ × ℝ ↦ I0 p.1 p.2 i))
    (hIZ_m : ∀ i, Measurable (fun p : ℝ × ℝ ↦ IZ p.1 p.2 i))
    (hTsup_m : Measurable T_sup)
    (hIsup_m : Measurable (fun p : ℝ × ℝ × ℝ ↦ I_sup p.1 p.2.1 p.2.2))
    (hκ₀ : 0 < κ₀) (hκ_b : ∀ ν ∈ Set.Ioi 0, ∀ z ∈ Set.Icc 0 Z, κ ν z ∈ Set.Icc κ₀ κ₁)
    (ha_b : ∀ ν ∈ Set.Ioi 0, ∀ z ∈ Set.Ioo 0 Y ∪ Set.Ioo Y Z, a_s ν z ∈ Set.Icc 0 1)
    (hβ_b : ∀ ν ∈ Set.Ioi 0, ∀ z ∈ Set.Ioo 0 Y ∪ Set.Ioo Y Z, β ν z ∈ Set.Icc 0 1)
    (hκa_pos : ∀ z ∈ Set.Ioo 0 Y ∪ Set.Ioo Y Z,
      0 < volume ({ν ∈ Set.Ioi (0 : ℝ) | 0 < absorptionCoeff (κ ν z) (a_s ν z)}))
    (hCB_nn : ∀ ν ∈ Set.Ioi 0, 0 ≤ CB ν)
    (hI0_nn : ∀ ν ∈ Set.Ioi 0, ∀ μ ∈ Set.Icc (0 : ℝ) 1, ∀ i, 0 ≤ I0 ν μ i)
    (hIZ_nn : ∀ ν ∈ Set.Ioi 0, ∀ μ ∈ Set.Icc (-1 : ℝ) 0, ∀ i, 0 ≤ IZ ν μ i)
    (hI0_b : ∀ ν ∈ Set.Ioi 0, ∀ μ ∈ Set.Icc (0 : ℝ) 1, ∀ i, I0 ν μ i ≤ CB ν)
    (hIZ_b : ∀ ν ∈ Set.Ioi 0, ∀ μ ∈ Set.Icc (-1 : ℝ) 0, ∀ i, IZ ν μ i ≤ CB ν)
    (hCB_int : IntegrableOn CB (Set.Ioi 0))
    (hTsup_nn : ∀ z, 0 ≤ T_sup z)
    (hTsup_b : ∀ z ∈ Set.Ioo 0 Y ∪ Set.Ioo Y Z, T_sup z ≤ T_max)
    (hMI_nn : ∀ ν ∈ Set.Ioi 0, 0 ≤ M_I ν)
    (hIsup_nn : ∀ ν z μ i, 0 ≤ I_sup ν z μ i)
    (hIsup_b : ∀ ν ∈ Set.Ioi 0, ∀ z ∈ Set.Ioo 0 Y ∪ Set.Ioo Y Z,
      ∀ μ ∈ Set.Icc (-1 : ℝ) 1, ∀ i, I_sup ν z μ i ≤ M_I ν)
    (hMI_int : IntegrableOn M_I (Set.Ioi 0))
    (hsup : let sup := vrrteStep nMinus nPlus Y Z κ a_s β n I0 IZ T_sup I_sup
      (∀ z, sup.1 z ≤ T_sup z) ∧ (∀ ν z μ i, sup.2 ν z μ i ≤ I_sup ν z μ i)) (m : ℕ) :
    let inc := vrrteIterate nMinus nPlus Y Z κ a_s β n I0 IZ (fun _ ↦ 0) (fun _ _ _ _ ↦ 0)
    let dec := vrrteIterate nMinus nPlus Y Z κ a_s β n I0 IZ T_sup I_sup
    (∀ z, (inc m).1 z ≤ (dec m).1 z) ∧ (∀ ν z μ i, (inc m).2 ν z μ i ≤ (dec m).2 ν z μ i) := by
  intro inc dec
  have hinc := vrrteIterate_increasing hY hYZ hnMinus hnPlus hn hκ_m ha_m hβ_m hI0_m hIZ_m
    hTsup_m hIsup_m hκ₀ hκ_b ha_b hβ_b hκa_pos hCB_nn hI0_nn hIZ_nn hI0_b hIZ_b hCB_int hTsup_nn
    hTsup_b hMI_nn hIsup_nn hIsup_b hMI_int hsup
  have hdec := vrrteIterate_decreasing hY hYZ hnMinus hnPlus hn hκ_m ha_m hβ_m hI0_m hIZ_m
    hTsup_m hIsup_m hκ₀ hκ_b ha_b hβ_b hκa_pos hCB_nn hI0_nn hIZ_nn hI0_b hIZ_b hCB_int hTsup_nn
    hTsup_b hMI_nn hIsup_nn hIsup_b hMI_int hsup
  have hI0_abs : ∀ ν ∈ Set.Ioi 0, ∀ μ ∈ Set.Icc (0 : ℝ) 1, ∀ i, |I0 ν μ i| ≤ CB ν :=
    fun ν hν μ hμ i ↦ (abs_of_nonneg (hI0_nn ν hν μ hμ i)).trans_le (hI0_b ν hν μ hμ i)
  have hIZ_abs : ∀ ν ∈ Set.Ioi 0, ∀ μ ∈ Set.Icc (-1 : ℝ) 0, ∀ i, |IZ ν μ i| ≤ CB ν :=
    fun ν hν μ hμ i ↦ (abs_of_nonneg (hIZ_nn ν hν μ hμ i)).trans_le (hIZ_b ν hν μ hμ i)
  induction m with
  | zero =>
    simp only [inc, dec, vrrteIterate_zero]
    exact ⟨hTsup_nn, hIsup_nn⟩
  | succ m ih =>
    have hIabs1 : ∀ ν ∈ Set.Ioi 0, ∀ z ∈ Set.Ioo 0 Y ∪ Set.Ioo Y Z,
        ∀ μ ∈ Set.Icc (-1 : ℝ) 1, ∀ i, |(inc m).2 ν z μ i| ≤ M_I ν :=
      fun ν hν z hz μ hμ i ↦ (abs_of_nonneg ((hinc.2.1 m).2 ν z μ i)).trans_le
        (((hinc.2.2.1 m).2 ν z μ i).trans (hIsup_b ν hν z hz μ hμ i))
    have hIabs2 : ∀ ν ∈ Set.Ioi 0, ∀ z ∈ Set.Ioo 0 Y ∪ Set.Ioo Y Z,
        ∀ μ ∈ Set.Icc (-1 : ℝ) 1, ∀ i, |(dec m).2 ν z μ i| ≤ M_I ν :=
      fun ν hν z hz μ hμ i ↦ (abs_of_nonneg ((hdec.2.1 m).2 ν z μ i)).trans_le
        (((hdec.2.2.1 m).2 ν z μ i).trans (hIsup_b ν hν z hz μ hμ i))
    simpa only [inc, dec, vrrteIterate_succ] using
      vrrteStep_mono hY hYZ hnMinus hnPlus hn hκ_m ha_m hβ_m hI0_m hIZ_m
        (hinc.1 m).1 (hdec.1 m).1 (hinc.1 m).2 (hdec.1 m).2 hκ₀ hκ_b ha_b hβ_b hκa_pos
        hCB_nn hI0_abs hIZ_abs hCB_int
        (fun z hz ↦ ((hinc.2.2.1 m).1 z).trans (hTsup_b z hz))
        (fun z hz ↦ ((hdec.2.2.1 m).1 z).trans (hTsup_b z hz))
        hMI_nn hIabs1 hIabs2 hMI_int (fun z _ ↦ ih.1 z) (fun ν _ z _ μ _ i ↦ ih.2 ν z μ i)


end
end Papers.arxiv_2407_02108
