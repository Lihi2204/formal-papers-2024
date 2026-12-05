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

public import Papers.arxiv_2407_02108.MonotoneConvergence

import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.SpecificCodomains.Pi
import Mathlib.Tactic.FinCases
import Mathlib.Topology.Order.MonotoneConvergence

/-!
# Pointwise Fixed-Point Convergence of the Coupled VRRTE Iteration (Section 9.2)

Continuation of `Papers/arxiv_2407_02108/MonotoneConvergence.lean` for Section 9.2
(`NotesVRRTE3.tex:1055-1067`) of Olivier Pironneau, *"Numerical Simulation of Polarized Light and
Temperature with a Refractive Interface"* (`arXiv:2407.02108`), using standard Lean axioms:

1. Pointwise convergence of the monotone increasing iteration from `(0, 0)` below a supersolution
   `(T_sup, I_sup)` to the minimal nonnegative measurable fixed point `(T_inc, I_inc)`
   (`vrrteIterate_increasing_converges`).
2. Pointwise convergence of the monotone decreasing iteration from `(T_sup, I_sup)` to the maximal
   fixed point `(T_dec, I_dec)` below `(T_sup, I_sup)`, sandwiching every nonnegative measurable
   fixed point `(T*, I*) ≤ (T_sup, I_sup)` between `(T_inc, I_inc)` and `(T_dec, I_dec)`
   (`vrrteIterate_decreasing_converges`).
-/

public section

namespace Papers.arxiv_2407_02108
noncomputable section

open Matrix MeasureTheory Filter
open scoped Topology Interval

/-! ### 1. Private Masking, Measurability, and Integrability Helpers -/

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


/-! ### 2. Pointwise Convergence to Fixed Points (`NotesVRRTE3.tex:1055-1067`) -/

private lemma tendsto_sourceFromState {M : ℝ}
    {κ a_s β : ℝ → ℝ → ℝ} {n : ℝ → ℝ} {Tm : ℕ → ℝ → ℝ} {T_lim : ℝ → ℝ}
    {Im : ℕ → ℝ → ℝ → ℝ → Fin 2 → ℝ} {I_lim : ℝ → ℝ → ℝ → Fin 2 → ℝ} {ν z' : ℝ}
    (hν : 0 < ν) (_hnz : n z' ≠ 0)
    (_hM : 0 ≤ M) (hTm_nn : ∀ m, 0 ≤ Tm m z')
    (hTm_lim : Tendsto (fun m ↦ Tm m z') atTop (nhds (T_lim z')))
    (hIm_m : ∀ m, Measurable (fun p : ℝ × ℝ × ℝ ↦ Im m p.1 p.2.1 p.2.2))
    (hIm_bd : ∀ m, ∀ μ' ∈ Set.Icc (-1 : ℝ) 1, ∀ j, |Im m ν z' μ' j| ≤ M)
    (hIm_lim : ∀ μ' ∈ Set.Icc (-1 : ℝ) 1, ∀ j,
      Tendsto (fun m ↦ Im m ν z' μ' j) atTop (nhds (I_lim ν z' μ' j))) (η : ℝ) :
    Tendsto (fun m ↦ sourceFromState κ a_s β n (Tm m) (Im m) ν z' η) atTop
      (nhds (sourceFromState κ a_s β n T_lim I_lim ν z' η)) := by
  have hdc (c0 c1 : ℝ → ℝ) (hc0 : Continuous c0) (hc1 : Continuous c1) (C : ℝ)
      (hC : ∀ m, ∀ μ' ∈ Set.Icc (-1 : ℝ) 1,
        |c0 μ' * Im m ν z' μ' 0 + c1 μ' * Im m ν z' μ' 1| ≤ C) :
      Tendsto (fun m ↦ ∫ μ' in (-1 : ℝ)..1,
          (c0 μ' * Im m ν z' μ' 0 + c1 μ' * Im m ν z' μ' 1)) atTop
        (nhds (∫ μ' in (-1 : ℝ)..1, (c0 μ' * I_lim ν z' μ' 0 + c1 μ' * I_lim ν z' μ' 1))) := by
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ ↦ C)
      (Eventually.of_forall fun m ↦ ?_) (Eventually.of_forall fun m ↦ ?_)
      intervalIntegrable_const ?_
    · have hm0 : Measurable fun μ' ↦ Im m ν z' μ' 0 := (measurable_pi_apply 0).comp
        ((hIm_m m).comp (measurable_const.prodMk (measurable_const.prodMk measurable_id)))
      have hm1 : Measurable fun μ' ↦ Im m ν z' μ' 1 := (measurable_pi_apply 1).comp
        ((hIm_m m).comp (measurable_const.prodMk (measurable_const.prodMk measurable_id)))
      exact ((hc0.measurable.mul hm0).add (hc1.measurable.mul hm1)).aestronglyMeasurable
    · refine ae_of_all _ fun μ' hμ' ↦ ?_
      rw [Set.uIoc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hμ'
      rw [Real.norm_eq_abs]; exact hC m μ' (Set.Ioc_subset_Icc_self hμ')
    · refine ae_of_all _ fun μ' hμ' ↦ ?_
      rw [Set.uIoc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hμ'
      have hμ := Set.Ioc_subset_Icc_self hμ'
      exact (tendsto_const_nhds.mul (hIm_lim μ' hμ 0)).add
        (tendsto_const_nhds.mul (hIm_lim μ' hμ 1))
  have hJ1 : Tendsto (fun m ↦ ∫ μ' in (-1 : ℝ)..1,
      ((2 * (1 - μ' ^ 2) * (1 - η ^ 2) + μ' ^ 2 * η ^ 2) * Im m ν z' μ' 0 +
        η ^ 2 * Im m ν z' μ' 1)) atTop
      (nhds (∫ μ' in (-1 : ℝ)..1,
        ((2 * (1 - μ' ^ 2) * (1 - η ^ 2) + μ' ^ 2 * η ^ 2) * I_lim ν z' μ' 0 +
          η ^ 2 * I_lim ν z' μ' 1))) := by
    refine hdc _ _ (by fun_prop) continuous_const (4 * (1 + η ^ 2) * M) fun m μ' hμ' ↦ ?_
    have hμ'2 : 0 ≤ 1 - μ' ^ 2 := by nlinarith [hμ'.1, hμ'.2]
    have hμ'sq : μ' ^ 2 ≤ 1 := by nlinarith [hμ'.1, hμ'.2]
    have hwt : |2 * (1 - μ' ^ 2) * (1 - η ^ 2) + μ' ^ 2 * η ^ 2| ≤ 3 * (1 + η ^ 2) := by
      rw [abs_le]; constructor <;> nlinarith [sq_nonneg η]
    have h0 := hIm_bd m μ' hμ' 0
    have h1 := hIm_bd m μ' hμ' 1
    calc |((2 * (1 - μ' ^ 2) * (1 - η ^ 2) + μ' ^ 2 * η ^ 2) * Im m ν z' μ' 0 +
          η ^ 2 * Im m ν z' μ' 1)|
        ≤ |2 * (1 - μ' ^ 2) * (1 - η ^ 2) + μ' ^ 2 * η ^ 2| * |Im m ν z' μ' 0| +
          |η ^ 2| * |Im m ν z' μ' 1| := by
            refine (abs_add_le _ _).trans ?_; rw [abs_mul, abs_mul]
      _ ≤ (3 * (1 + η ^ 2)) * M + (1 + η ^ 2) * M := by
            rw [abs_of_nonneg (sq_nonneg η)]
            gcongr; linarith
      _ = 4 * (1 + η ^ 2) * M := by ring
  have hJ2 : Tendsto (fun m ↦ ∫ μ' in (-1 : ℝ)..1, (Im m ν z' μ' 0 + Im m ν z' μ' 1)) atTop
      (nhds (∫ μ' in (-1 : ℝ)..1, (I_lim ν z' μ' 0 + I_lim ν z' μ' 1))) := by
    simpa only [one_mul] using hdc (fun _ ↦ 1) (fun _ ↦ 1) continuous_const continuous_const
      (2 * M) fun m μ' hμ' ↦ by
      simpa only [one_mul] using ((abs_add_le _ _).trans
        (add_le_add (hIm_bd m μ' hμ' 0) (hIm_bd m μ' hμ' 1))).trans_eq (two_mul M).symm
  have hJ3 : Tendsto (fun m ↦ ∫ μ' in (-1 : ℝ)..1,
      (μ' ^ 2 * Im m ν z' μ' 0 + Im m ν z' μ' 1)) atTop
      (nhds (∫ μ' in (-1 : ℝ)..1, (μ' ^ 2 * I_lim ν z' μ' 0 + I_lim ν z' μ' 1))) := by
    simpa only [one_mul] using hdc (fun μ' ↦ μ' ^ 2) (fun _ ↦ 1) (continuous_pow 2)
      continuous_const (2 * M) fun m μ' hμ' ↦ by
      have hμ'sq : μ' ^ 2 ≤ 1 := by nlinarith [hμ'.1, hμ'.2]
      calc |μ' ^ 2 * Im m ν z' μ' 0 + 1 * Im m ν z' μ' 1|
          ≤ |μ' ^ 2| * |Im m ν z' μ' 0| + |Im m ν z' μ' 1| := by
            rw [one_mul]; refine (abs_add_le _ _).trans ?_; rw [abs_mul]
        _ ≤ 1 * M + M := by
            rw [abs_of_nonneg (sq_nonneg μ')]; gcongr
            · exact hIm_bd m μ' hμ' 0
            · exact hIm_bd m μ' hμ' 1
        _ = 2 * M := by ring
  have hTlim_nn : 0 ≤ T_lim z' := ge_of_tendsto hTm_lim (Eventually.of_forall hTm_nn)
  have hB : Tendsto (fun m ↦ tildePlanck (n z') ν (Tm m z')) atTop
      (nhds (tildePlanck (n z') ν (T_lim z'))) := by
    simp only [tildePlanck_apply]
    have hc := (continuousOn_rescaledPlanck_temp hν (T_lim z') hTlim_nn).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hTm_lim
        (Eventually.of_forall hTm_nn))
    exact hc.div_const ((n z') ^ 2)
  refine tendsto_pi_nhds.mpr fun i ↦ ?_
  fin_cases i <;> simp only [sourceFromState_apply, ilIrSource_apply, Fin.reduceFinMk,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  · exact (((tendsto_const_nhds.mul hJ1).add (tendsto_const_nhds.mul hJ2)).add
      (tendsto_const_nhds.mul hB))
  · exact (((tendsto_const_nhds.mul hJ3).add (tendsto_const_nhds.mul hJ2)).add
      (tendsto_const_nhds.mul hB))

private lemma tendsto_pcBranch (left? : Bool) {Y Z a b CS : ℝ} {κ : ℝ → ℝ}
    {B : ℝ → Fin 2 → ℝ} {Sm : ℕ → ℝ → ℝ → Fin 2 → ℝ} {S_lim : ℝ → ℝ → Fin 2 → ℝ}
    (hY : 0 < Y) (hYZ : Y < Z) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ Z)
    (hκ_int : IntervalIntegrable κ volume 0 Z) (hκ_nn : ∀ y ∈ Set.Icc 0 Z, 0 ≤ κ y) (hCS : 0 ≤ CS)
    (hSm_int : ∀ m η, 0 < η → IntervalIntegrable (fun z' ↦ maskSrc Y Z (Sm m) z' η) volume 0 Z)
    (hSm_bd : ∀ m, ∀ z' ∈ Set.Ioo 0 Y ∪ Set.Ioo Y Z,
      ∀ η ∈ Set.Ioc (0 : ℝ) 1, ∀ j, |Sm m z' η j| ≤ CS)
    (hSm_lim : ∀ z' ∈ Set.Ioo 0 Y ∪ Set.Ioo Y Z, ∀ η ∈ Set.Ioc (0 : ℝ) 1,
      Tendsto (fun m ↦ Sm m z' η) atTop (nhds (S_lim z' η)))
    {η : ℝ} (hη1 : η ≤ 1) :
    Tendsto (fun m ↦ if left? then pcBranchBackward κ B (Sm m) a b η
        else pcBranchForward κ B (Sm m) a b η) atTop
      (nhds (if left? then pcBranchBackward κ B S_lim a b η
        else pcBranchForward κ B S_lim a b η)) := by
  by_cases hη : 0 < η
  · have h0Z : (0 : ℝ) ≤ Z := (hY.trans hYZ).le
    have hsub : Set.uIcc a b ⊆ Set.uIcc 0 Z := by
      rw [Set.uIcc_of_le hab, Set.uIcc_of_le h0Z]; exact Set.Icc_subset_Icc ha hb
    have hκ_ab : IntervalIntegrable (fun y ↦ κ y / η) volume a b :=
      (hκ_int.mono_set hsub).div_const η
    have hprim := intervalIntegral.continuousOn_primitive_interval' hκ_ab
      (by rw [Set.uIcc_of_le hab]; exact Set.left_mem_Icc.mpr hab)
    rw [Set.uIcc_of_le hab] at hprim
    let K : ℝ → ℝ := fun z' ↦ if left? then ∫ y in a..z', κ y / η else ∫ y in z'..b, κ y / η
    have hK_cont : ContinuousOn K (Set.Icc a b) := by
      cases left?
      · refine ((continuousOn_const (c := ∫ y in a..b, κ y / η)).sub hprim).congr fun z' hz' ↦ ?_
        have hsub_az : Set.uIcc a z' ⊆ Set.uIcc a b := Set.uIcc_subset_uIcc
          (by rw [Set.uIcc_of_le hab]; exact Set.left_mem_Icc.mpr hab)
          (by rw [Set.uIcc_of_le hab]; exact hz')
        have hsub_zb : Set.uIcc z' b ⊆ Set.uIcc a b := Set.uIcc_subset_uIcc
          (by rw [Set.uIcc_of_le hab]; exact hz')
          (by rw [Set.uIcc_of_le hab]; exact Set.right_mem_Icc.mpr hab)
        have hadj := intervalIntegral.integral_add_adjacent_intervals
          (hκ_ab.mono_set hsub_az) (hκ_ab.mono_set hsub_zb)
        simp only [K, Bool.false_eq_true, ↓reduceIte, Pi.sub_apply]; linarith
      · exact hprim.congr fun z' _ ↦ by simp [K]
    have hexp_cont : ContinuousOn (fun z' ↦ Real.exp (-K z')) (Set.uIcc a b) := by
      rw [Set.uIcc_of_le hab]; exact Real.continuous_exp.comp_continuousOn hK_cont.neg
    have hint_lim : Tendsto (fun m ↦ ∫ z' in a..b,
          Real.exp (-K z') • (η⁻¹ • maskSrc Y Z (Sm m) z' η)) atTop
        (nhds (∫ z' in a..b, Real.exp (-K z') • (η⁻¹ • maskSrc Y Z S_lim z' η))) := by
      refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
        (fun _ ↦ η⁻¹ * CS) (Eventually.of_forall fun m ↦ ?_) (Eventually.of_forall fun m ↦ ?_)
        intervalIntegrable_const ?_
      · have hSm_ab := ((hSm_int m η hη).mono_set hsub).smul η⁻¹ |>.continuousOn_smul hexp_cont
        rw [intervalIntegrable_iff] at hSm_ab
        exact hSm_ab.aestronglyMeasurable
      · refine ae_of_all _ fun z' hz' ↦ ?_
        rw [Set.uIoc_of_le hab] at hz'
        have hKnn : 0 ≤ K z' := by
          cases left? <;> simp only [K, Bool.false_eq_true, ↓reduceIte]
          · exact intervalIntegral.integral_nonneg hz'.2 fun y hy ↦
              div_nonneg (hκ_nn y ⟨(ha.trans hz'.1.le).trans hy.1, hy.2.trans hb⟩) hη.le
          · exact intervalIntegral.integral_nonneg hz'.1.le fun y hy ↦
              div_nonneg (hκ_nn y ⟨ha.trans hy.1, hy.2.trans (hz'.2.trans hb)⟩) hη.le
        have hexp1 : Real.exp (-K z') ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hKnn)
        refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i ↦ ?_
        simp only [Pi.smul_apply, smul_eq_mul, Real.norm_eq_abs, abs_mul,
          abs_of_pos (Real.exp_pos _), abs_of_pos (inv_pos.mpr hη)]
        have hmb : |maskSrc Y Z (Sm m) z' η i| ≤ CS := by
          by_cases hz'' : z' ∈ Set.Ioo 0 Y ∪ Set.Ioo Y Z
          · simp only [maskSrc, hz'', ↓reduceIte]
            exact hSm_bd m z' hz'' η ⟨hη, hη1⟩ i
          · simp only [maskSrc, hz'', ↓reduceIte, Pi.zero_apply, abs_zero]; exact hCS
        calc Real.exp (-K z') * (η⁻¹ * |maskSrc Y Z (Sm m) z' η i|)
            ≤ 1 * (η⁻¹ * CS) := by gcongr
          _ = η⁻¹ * CS := one_mul _
      · filter_upwards [ae_mem_Ioo_union_of_Icc Y Z] with z' hz' hmem
        rw [Set.uIoc_of_le hab] at hmem
        have hmem' := hz' ⟨ha.trans hmem.1.le, hmem.2.trans hb⟩
        simp only [maskSrc, hmem', ↓reduceIte]
        exact tendsto_const_nhds.smul (tendsto_const_nhds.smul (hSm_lim z' hmem' η ⟨hη, hη1⟩))
    cases left?
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have heq_m : (fun m ↦ pcBranchForward κ B (Sm m) a b η) = fun m ↦
          Real.exp (-∫ y in a..b, κ y / η) • B η +
            ∫ z' in a..b, Real.exp (-K z') • (η⁻¹ • maskSrc Y Z (Sm m) z' η) := by
        funext m
        rw [← pcBranchForward_congr_mask (Y := Y) ha hab hb, pcBranchForward_apply]
        simp only [K, Bool.false_eq_true, ↓reduceIte, hη]
      have heq_l : pcBranchForward κ B S_lim a b η =
          Real.exp (-∫ y in a..b, κ y / η) • B η +
            ∫ z' in a..b, Real.exp (-K z') • (η⁻¹ • maskSrc Y Z S_lim z' η) := by
        rw [← pcBranchForward_congr_mask (Y := Y) ha hab hb, pcBranchForward_apply]
        simp only [K, Bool.false_eq_true, ↓reduceIte, hη]
      rw [heq_m, heq_l]; exact tendsto_const_nhds.add hint_lim
    · simp only [↓reduceIte]
      have heq_m : (fun m ↦ pcBranchBackward κ B (Sm m) a b η) = fun m ↦
          Real.exp (-∫ y in a..b, κ y / η) • B (-η) +
            ∫ z' in a..b, Real.exp (-K z') • (η⁻¹ • maskSrc Y Z (Sm m) z' η) := by
        funext m
        rw [← pcBranchBackward_congr_mask (Y := Y) ha hab hb, pcBranchBackward_apply]
        simp only [K, ↓reduceIte, hη]
      have heq_l : pcBranchBackward κ B S_lim a b η =
          Real.exp (-∫ y in a..b, κ y / η) • B (-η) +
            ∫ z' in a..b, Real.exp (-K z') • (η⁻¹ • maskSrc Y Z S_lim z' η) := by
        rw [← pcBranchBackward_congr_mask (Y := Y) ha hab hb, pcBranchBackward_apply]
        simp only [K, ↓reduceIte, hη]
      rw [heq_m, heq_l]; exact tendsto_const_nhds.add hint_lim
  · cases left? <;> simp only [Bool.false_eq_true, ↓reduceIte, pcBranchForward_apply,
      pcBranchBackward_apply, hη, smul_zero, intervalIntegral.integral_zero, add_zero,
      tendsto_const_nhds]

private lemma tendsto_mulVec_const (M : Matrix (Fin 2) (Fin 2) ℝ) {v : ℕ → Fin 2 → ℝ}
    {v₀ : Fin 2 → ℝ} (hv : Tendsto v atTop (nhds v₀)) :
    Tendsto (fun m ↦ M *ᵥ v m) atTop (nhds (M *ᵥ v₀)) := by
  refine tendsto_pi_nhds.mpr fun i ↦ ?_
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  exact (tendsto_const_nhds.mul ((tendsto_pi_nhds.mp hv) 0)).add
    (tendsto_const_nhds.mul ((tendsto_pi_nhds.mp hv) 1))

private lemma tendsto_nextIntensity {nMinus nPlus Y Z κ₁ T_max : ℝ} {M_I : ℝ → ℝ}
    {κ a_s β : ℝ → ℝ → ℝ} {n : ℝ → ℝ} {I0 IZ : ℝ → ℝ → Fin 2 → ℝ}
    {Tm : ℕ → ℝ → ℝ} {T_lim : ℝ → ℝ}
    {Im : ℕ → ℝ → ℝ → ℝ → Fin 2 → ℝ} {I_lim : ℝ → ℝ → ℝ → Fin 2 → ℝ}
    (hY : 0 < Y) (hYZ : Y < Z) (hnMinus : 0 < nMinus) (hnPlus : 0 < nPlus)
    (hn : (∀ y, y < Y → n y = nMinus) ∧ (∀ y, Y < y → n y = nPlus))
    (hκ_m : Measurable (Function.uncurry κ)) (ha_m : Measurable (Function.uncurry a_s))
    (hβ_m : Measurable (Function.uncurry β))
    (hTm_m : ∀ m, Measurable (Tm m))
    (hIm_m : ∀ m, Measurable (fun p : ℝ × ℝ × ℝ ↦ Im m p.1 p.2.1 p.2.2))
    (hκ_b : ∀ ν ∈ Set.Ioi 0, ∀ z ∈ Set.Icc 0 Z, 0 ≤ κ ν z ∧ κ ν z ≤ κ₁)
    (ha_b : ∀ ν ∈ Set.Ioi 0, ∀ z ∈ Set.Ioo 0 Y ∪ Set.Ioo Y Z, a_s ν z ∈ Set.Icc 0 1)
    (hβ_b : ∀ ν ∈ Set.Ioi 0, ∀ z ∈ Set.Ioo 0 Y ∪ Set.Ioo Y Z, β ν z ∈ Set.Icc 0 1)
    (hTm_nn : ∀ m, ∀ z, 0 ≤ Tm m z)
    (hTm_bd : ∀ m, ∀ z ∈ Set.Ioo 0 Y ∪ Set.Ioo Y Z, Tm m z ≤ T_max)
    (hMI_nn : ∀ ν ∈ Set.Ioi 0, 0 ≤ M_I ν)
    (hIm_bd : ∀ m, ∀ ν ∈ Set.Ioi 0, ∀ z ∈ Set.Ioo 0 Y ∪ Set.Ioo Y Z,
      ∀ μ ∈ Set.Icc (-1 : ℝ) 1, ∀ i, |Im m ν z μ i| ≤ M_I ν)
    (hT_lim : ∀ z, Tendsto (fun m ↦ Tm m z) atTop (nhds (T_lim z)))
    (hI_lim : ∀ ν z μ, Tendsto (fun m ↦ Im m ν z μ) atTop (nhds (I_lim ν z μ)))
    (ν z μ : ℝ) :
    Tendsto (fun m ↦ nextIntensity nMinus nPlus Y Z κ a_s β n I0 IZ (Tm m) (Im m) ν z μ)
      atTop (nhds (nextIntensity nMinus nPlus Y Z κ a_s β n I0 IZ T_lim I_lim ν z μ)) := by
  by_cases hp : 0 < ν ∧ z ∈ Set.Ioo 0 Y ∪ Set.Ioo Y Z ∧ μ ∈ Set.Icc (-1 : ℝ) 1
  · rcases hp with ⟨hν, hz, hμ⟩
    by_cases hμ0 : μ = 0
    · subst hμ0; simp [nextIntensity_apply, gensolCombined_apply]
    have h0Z : (0 : ℝ) ≤ Z := (hY.trans hYZ).le
    have hzI := Ioo_union_subset_Icc hY hYZ hz
    have hT_m_lim : Measurable T_lim :=
      measurable_of_tendsto_metrizable hTm_m (tendsto_pi_nhds.mpr hT_lim)
    have hI_m_lim : Measurable fun p : ℝ × ℝ × ℝ ↦ I_lim p.1 p.2.1 p.2.2 :=
      measurable_of_tendsto_metrizable hIm_m (tendsto_pi_nhds.mpr fun p ↦ hI_lim p.1 p.2.1 p.2.2)
    have hT_bd_lim : ∀ z' ∈ Set.Ioo 0 Y ∪ Set.Ioo Y Z, T_lim z' ≤ T_max := fun z' hz' ↦
      le_of_tendsto (hT_lim z') (Eventually.of_forall fun m ↦ hTm_bd m z' hz')
    have hI_bd_lim : ∀ z' ∈ Set.Ioo 0 Y ∪ Set.Ioo Y Z, ∀ μ' ∈ Set.Icc (-1 : ℝ) 1, ∀ j,
        |I_lim ν z' μ' j| ≤ M_I ν := fun z' hz' μ' hμ' j ↦
      le_of_tendsto ((tendsto_pi_nhds.mp (hI_lim ν z' μ') j).abs)
        (Eventually.of_forall fun m ↦ hIm_bd m ν hν z' hz' μ' hμ' j)
    have hκ_int : IntervalIntegrable (κ ν) volume 0 Z := intervalIntegrable_kappa_of_bdd h0Z
      (hκ_m.comp (measurable_const.prodMk measurable_id)) (hκ_b ν hν)
    let Sm : ℕ → ℝ → ℝ → Fin 2 → ℝ := fun m ↦ sourceFromState κ a_s β n (Tm m) (Im m) ν
    let S_lim : ℝ → ℝ → Fin 2 → ℝ := sourceFromState κ a_s β n T_lim I_lim ν
    have hSm_int : ∀ m η, 0 < η → IntervalIntegrable (fun z' ↦ maskSrc Y Z (Sm m) z' η)
        volume 0 Z := fun m ↦ intervalIntegrable_mask_sourceFromState hY hYZ hnMinus hnPlus hn
      hκ_m ha_m hβ_m (hTm_m m) (hIm_m m) hν (hκ_b ν hν) (ha_b ν hν) (hβ_b ν hν)
      (hTm_bd m) (hMI_nn ν hν) (hIm_bd m ν hν)
    have hSlim_int : ∀ η, 0 < η → IntervalIntegrable (fun z' ↦ maskSrc Y Z S_lim z' η)
        volume 0 Z := intervalIntegrable_mask_sourceFromState hY hYZ hnMinus hnPlus hn
      hκ_m ha_m hβ_m hT_m_lim hI_m_lim hν (hκ_b ν hν) (ha_b ν hν) (hβ_b ν hν)
      hT_bd_lim (hMI_nn ν hν) hI_bd_lim
    have hκ₁ : 0 ≤ κ₁ := (hκ_b ν hν 0 ⟨le_rfl, h0Z⟩).1.trans (hκ_b ν hν 0 ⟨le_rfl, h0Z⟩).2
    let CS : ℝ := 6 * κ₁ * (M_I ν + rescaledPlanck ν T_max / (min nMinus nPlus) ^ 2)
    have hCS : 0 ≤ CS := mul_nonneg (mul_nonneg (by norm_num) hκ₁)
      (add_nonneg (hMI_nn ν hν) (div_nonneg (rescaledPlanck_nonneg _ _) (sq_nonneg _)))
    have hSm_bd : ∀ m, ∀ z' ∈ Set.Ioo 0 Y ∪ Set.Ioo Y Z,
        ∀ η ∈ Set.Ioc (0 : ℝ) 1, ∀ j, |Sm m z' η j| ≤ CS := fun m z' hz' η hη j ↦
      sourceFromState_abs_le hnMinus hnPlus hn hν hz' ⟨by linarith [hη.1], hη.2⟩
        (hκ_b ν hν z' (Ioo_union_subset_Icc hY hYZ hz')).1
        (hκ_b ν hν z' (Ioo_union_subset_Icc hY hYZ hz')).2 (ha_b ν hν z' hz')
        (hβ_b ν hν z' hz') (hTm_bd m z' hz')
        (intervalIntegrable_I_of_bd (hIm_m m) (hIm_bd m ν hν z' hz'))
        (hMI_nn ν hν) (hIm_bd m ν hν z' hz') j
    have hSm_lim : ∀ z' ∈ Set.Ioo 0 Y ∪ Set.Ioo Y Z, ∀ η ∈ Set.Ioc (0 : ℝ) 1,
        Tendsto (fun m ↦ Sm m z' η) atTop (nhds (S_lim z' η)) := fun z' hz' η _ ↦ by
      have hnz' : n z' ≠ 0 := by
        rcases hz' with h1 | h2
        · rw [hn.1 z' h1.2]; exact hnMinus.ne'
        · rw [hn.2 z' h2.1]; exact hnPlus.ne'
      exact tendsto_sourceFromState hν hnz' (hMI_nn ν hν) (fun m ↦ hTm_nn m z')
        (hT_lim z') hIm_m (fun m μ' hμ' j ↦ hIm_bd m ν hν z' hz' μ' hμ' j)
        (fun μ' hμ' j ↦ tendsto_pi_nhds.mp (hI_lim ν z' μ') j) η
    have hbr (left? : Bool) (B : ℝ → Fin 2 → ℝ) (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b)
        (hb : b ≤ Z) (η : ℝ) (hη1 : η ≤ 1) :=
      tendsto_pcBranch left? hY hYZ ha hab hb hκ_int (fun y hy ↦ (hκ_b ν hν y hy).1) hCS
        hSm_int hSm_bd hSm_lim (B := B) hη1
    have hc_m := fun m ↦ gensolCombined_fresnelJumpIlIr_cancelled (I0 := I0 ν) (IZ := IZ ν)
      (S := maskSrc Y Z (Sm m)) hY hYZ hz hnMinus hnPlus hn hκ_int (hSm_int m) hμ0
    have hc_l := gensolCombined_fresnelJumpIlIr_cancelled (I0 := I0 ν) (IZ := IZ ν)
      (S := maskSrc Y Z S_lim) hY hYZ hz hnMinus hnPlus hn hκ_int hSlim_int hμ0
    have heq_m (m : ℕ) : nextIntensity nMinus nPlus Y Z κ a_s β n I0 IZ (Tm m) (Im m) ν z μ =
        gensolCombined (κ ν) n (I0 ν) (IZ ν) (maskSrc Y Z (Sm m))
          (fresnelJumpIlIr nMinus nPlus (κ ν) (I0 ν) (IZ ν) (maskSrc Y Z (Sm m)) Y Z)
          Y Z z μ := by
      simp only [nextIntensity_apply, hν, hz, hμ, and_self, ↓reduceIte]
      exact (gensolCombined_fresnelJumpIlIr_congr_mask hY hYZ hzI).symm
    have heq_l : nextIntensity nMinus nPlus Y Z κ a_s β n I0 IZ T_lim I_lim ν z μ =
        gensolCombined (κ ν) n (I0 ν) (IZ ν) (maskSrc Y Z S_lim)
          (fresnelJumpIlIr nMinus nPlus (κ ν) (I0 ν) (IZ ν) (maskSrc Y Z S_lim) Y Z)
          Y Z z μ := by
      simp only [nextIntensity_apply, hν, hz, hμ, and_self, ↓reduceIte]
      exact (gensolCombined_fresnelJumpIlIr_congr_mask hY hYZ hzI).symm
    simp_rw [heq_m]; rw [heq_l]
    rcases hz with hzlt | hzgt
    · rcases lt_or_gt_of_ne hμ0 with hneg | hpos
      · have hloc := hbr true (fun _ ↦ 0) z Y hzlt.1.le hzlt.2.le hYZ.le (-μ) (by linarith [hμ.1])
        have hloc_m (m : ℕ) : pcBranchBackward (κ ν) (fun _ ↦ 0) (Sm m) z Y (-μ) =
            ∫ z' in z..Y, Real.exp (-∫ y in z..z', κ ν y / (-μ)) •
              ((-μ)⁻¹ • maskSrc Y Z (Sm m) z' (-μ)) := by
          rw [← pcBranchBackward_congr_mask (Y := Y) hzlt.1.le hzlt.2.le hYZ.le,
            pcBranchBackward_apply]
          simp [neg_pos.mpr hneg]
        have hloc_l : pcBranchBackward (κ ν) (fun _ ↦ 0) S_lim z Y (-μ) =
            ∫ z' in z..Y, Real.exp (-∫ y in z..z', κ ν y / (-μ)) •
              ((-μ)⁻¹ • maskSrc Y Z S_lim z' (-μ)) := by
          rw [← pcBranchBackward_congr_mask (Y := Y) hzlt.1.le hzlt.2.le hYZ.le,
            pcBranchBackward_apply]
          simp [neg_pos.mpr hneg]
        have hpc1 := hbr false (I0 ν) 0 Y le_rfl hY.le hYZ.le (-μ) (by linarith [hμ.1])
        have hsn_le : snellCos (nMinus / nPlus) (-μ) ≤ 1 := by
          have h0 : 0 ≤ 1 - (-μ) ^ 2 := by nlinarith [hμ.1, hμ.2]
          rw [snellCos_apply, Real.sqrt_le_one]
          linarith [mul_nonneg (sq_nonneg (nMinus / nPlus)) h0]
        have hpc2 := hbr true (IZ ν) Y Z hY.le hYZ.le le_rfl (snellCos (nMinus / nPlus) (-μ)) hsn_le
        simp only [Bool.false_eq_true, ↓reduceIte] at hloc hpc1 hpc2
        dsimp only at hc_m hc_l
        simp only [hzlt.2, not_lt.mpr hneg.le, ↓reduceIte,
          pcBranchForward_congr_mask (Y := Y) le_rfl hY.le hYZ.le,
          pcBranchBackward_congr_mask (Y := Y) hY.le hYZ.le le_rfl] at hc_m hc_l
        simp_rw [hc_m]; rw [hc_l]
        simp_rw [← hloc_m, ← hloc_l]
        exact (tendsto_const_nhds.smul
          ((tendsto_mulVec_const _ hpc1).add (tendsto_mulVec_const _ hpc2))).add hloc
      · dsimp only at hc_m hc_l
        simp only [hzlt.2, hpos, ↓reduceIte] at hc_m hc_l
        simp_rw [hc_m]; rw [hc_l]
        have hpc := hbr false (I0 ν) 0 z le_rfl hzlt.1.le (hzlt.2.trans hYZ).le μ hμ.2
        simp only [Bool.false_eq_true, ↓reduceIte] at hpc
        simpa only [pcBranchForward_congr_mask (Y := Y) le_rfl hzlt.1.le (hzlt.2.trans hYZ).le]
          using hpc
    · rcases lt_or_gt_of_ne hμ0 with hneg | hpos
      · dsimp only at hc_m hc_l
        simp only [not_lt.mpr hzgt.1.le, not_lt.mpr hneg.le, ↓reduceIte] at hc_m hc_l
        simp_rw [hc_m]; rw [hc_l]
        have hpc := hbr true (IZ ν) z Z (hY.trans hzgt.1).le hzgt.2.le le_rfl (-μ)
          (by linarith [hμ.1])
        simp only [↓reduceIte] at hpc
        simpa only [pcBranchBackward_congr_mask (Y := Y) (hY.trans hzgt.1).le hzgt.2.le le_rfl]
          using hpc
      · have hloc := hbr false (fun _ ↦ 0) Y z hY.le hzgt.1.le hzgt.2.le μ hμ.2
        have hloc_m (m : ℕ) : pcBranchForward (κ ν) (fun _ ↦ 0) (Sm m) Y z μ =
            ∫ z' in Y..z, Real.exp (-∫ y in z'..z, κ ν y / μ) •
              (μ⁻¹ • maskSrc Y Z (Sm m) z' μ) := by
          rw [← pcBranchForward_congr_mask (Y := Y) hY.le hzgt.1.le hzgt.2.le,
            pcBranchForward_apply]
          simp [hpos]
        have hloc_l : pcBranchForward (κ ν) (fun _ ↦ 0) S_lim Y z μ =
            ∫ z' in Y..z, Real.exp (-∫ y in z'..z, κ ν y / μ) •
              (μ⁻¹ • maskSrc Y Z S_lim z' μ) := by
          rw [← pcBranchForward_congr_mask (Y := Y) hY.le hzgt.1.le hzgt.2.le,
            pcBranchForward_apply]
          simp [hpos]
        have hpc1 := hbr true (IZ ν) Y Z hY.le hYZ.le le_rfl μ hμ.2
        have hsn_le : snellCos (nPlus / nMinus) μ ≤ 1 := by
          have h0 : 0 ≤ 1 - μ ^ 2 := by nlinarith [hμ.1, hμ.2]
          rw [snellCos_apply, Real.sqrt_le_one]
          linarith [mul_nonneg (sq_nonneg (nPlus / nMinus)) h0]
        have hpc2 := hbr false (I0 ν) 0 Y le_rfl hY.le hYZ.le (snellCos (nPlus / nMinus) μ) hsn_le
        simp only [Bool.false_eq_true, ↓reduceIte] at hloc hpc1 hpc2
        dsimp only at hc_m hc_l
        simp only [not_lt.mpr hzgt.1.le, hpos, ↓reduceIte,
          pcBranchBackward_congr_mask (Y := Y) hY.le hYZ.le le_rfl,
          pcBranchForward_congr_mask (Y := Y) le_rfl hY.le hYZ.le] at hc_m hc_l
        simp_rw [hc_m]; rw [hc_l]
        simp_rw [← hloc_m, ← hloc_l]
        exact (tendsto_const_nhds.smul
          ((tendsto_mulVec_const _ hpc1).add (tendsto_mulVec_const _ hpc2))).add hloc
  · simp_rw [nextIntensity_apply, ite_eq_right hp]
    exact tendsto_const_nhds

private lemma vrrteStep_fixedPoint_of_tendsto {nMinus nPlus Y Z κ₀ κ₁ T_max : ℝ} {M_I : ℝ → ℝ}
    {κ a_s β : ℝ → ℝ → ℝ} {n : ℝ → ℝ} {I0 IZ : ℝ → ℝ → Fin 2 → ℝ}
    {seq : ℕ → (ℝ → ℝ) × (ℝ → ℝ → ℝ → Fin 2 → ℝ)}
    {T_lim : ℝ → ℝ} {I_lim : ℝ → ℝ → ℝ → Fin 2 → ℝ}
    (hY : 0 < Y) (hYZ : Y < Z) (hnMinus : 0 < nMinus) (hnPlus : 0 < nPlus)
    (hn : (∀ y, y < Y → n y = nMinus) ∧ (∀ y, Y < y → n y = nPlus))
    (hκ_m : Measurable (Function.uncurry κ)) (ha_m : Measurable (Function.uncurry a_s))
    (hβ_m : Measurable (Function.uncurry β))
    (hκ₀ : 0 < κ₀) (hκ_b : ∀ ν ∈ Set.Ioi 0, ∀ z ∈ Set.Icc 0 Z, κ ν z ∈ Set.Icc κ₀ κ₁)
    (ha_b : ∀ ν ∈ Set.Ioi 0, ∀ z ∈ Set.Ioo 0 Y ∪ Set.Ioo Y Z, a_s ν z ∈ Set.Icc 0 1)
    (hβ_b : ∀ ν ∈ Set.Ioi 0, ∀ z ∈ Set.Ioo 0 Y ∪ Set.Ioo Y Z, β ν z ∈ Set.Icc 0 1)
    (hκa_pos : ∀ z ∈ Set.Ioo 0 Y ∪ Set.Ioo Y Z,
      0 < volume ({ν ∈ Set.Ioi (0 : ℝ) | 0 < absorptionCoeff (κ ν z) (a_s ν z)}))
    (hMI_nn : ∀ ν ∈ Set.Ioi 0, 0 ≤ M_I ν)
    (hMI_int : IntegrableOn M_I (Set.Ioi 0))
    (hseq_step : ∀ m, seq (m + 1) = vrrteStep nMinus nPlus Y Z κ a_s β n I0 IZ (seq m).1 (seq m).2)
    (hseq_m : ∀ m, Measurable (seq m).1 ∧
      Measurable (fun p : ℝ × ℝ × ℝ ↦ (seq m).2 p.1 p.2.1 p.2.2))
    (hseq_nn : ∀ m, (∀ z, 0 ≤ (seq m).1 z) ∧ (∀ ν z μ i, 0 ≤ (seq m).2 ν z μ i))
    (hseq_Tbd : ∀ m, ∀ z ∈ Set.Ioo 0 Y ∪ Set.Ioo Y Z, (seq m).1 z ≤ T_max)
    (hseq_Ibd : ∀ m, ∀ ν ∈ Set.Ioi 0, ∀ z ∈ Set.Ioo 0 Y ∪ Set.Ioo Y Z,
      ∀ μ ∈ Set.Icc (-1 : ℝ) 1, ∀ i, (seq m).2 ν z μ i ≤ M_I ν)
    (hT_lim : ∀ z, Tendsto (fun m ↦ (seq m).1 z) atTop (nhds (T_lim z)))
    (hI_lim : ∀ ν z μ, Tendsto (fun m ↦ (seq m).2 ν z μ) atTop (nhds (I_lim ν z μ))) :
    Measurable T_lim ∧ Measurable (fun p : ℝ × ℝ × ℝ ↦ I_lim p.1 p.2.1 p.2.2) ∧
      (∀ z, 0 ≤ T_lim z) ∧ (∀ ν z μ i, 0 ≤ I_lim ν z μ i) ∧
      vrrteStep nMinus nPlus Y Z κ a_s β n I0 IZ T_lim I_lim = (T_lim, I_lim) := by
  have h0Z : (0 : ℝ) ≤ Z := (hY.trans hYZ).le
  have hκ₁ : 0 ≤ κ₁ := hκ₀.le.trans ((hκ_b 1 one_pos 0 ⟨le_rfl, h0Z⟩).1.trans
    (hκ_b 1 one_pos 0 ⟨le_rfl, h0Z⟩).2)
  have hT_m : Measurable T_lim :=
    measurable_of_tendsto_metrizable (fun m ↦ (hseq_m m).1) (tendsto_pi_nhds.mpr hT_lim)
  have hI_m : Measurable fun p : ℝ × ℝ × ℝ ↦ I_lim p.1 p.2.1 p.2.2 :=
    measurable_of_tendsto_metrizable (fun m ↦ (hseq_m m).2)
      (tendsto_pi_nhds.mpr fun p ↦ hI_lim p.1 p.2.1 p.2.2)
  have hT_nn : ∀ z, 0 ≤ T_lim z := fun z ↦
    ge_of_tendsto (hT_lim z) (Eventually.of_forall fun m ↦ (hseq_nn m).1 z)
  have hI_nn : ∀ ν z μ i, 0 ≤ I_lim ν z μ i := fun ν z μ i ↦
    ge_of_tendsto (tendsto_pi_nhds.mp (hI_lim ν z μ) i)
      (Eventually.of_forall fun m ↦ (hseq_nn m).2 ν z μ i)
  have hI_abs : ∀ m, ∀ ν ∈ Set.Ioi 0, ∀ z ∈ Set.Ioo 0 Y ∪ Set.Ioo Y Z,
      ∀ μ ∈ Set.Icc (-1 : ℝ) 1, ∀ i, |(seq m).2 ν z μ i| ≤ M_I ν := fun m ν hν z hz μ hμ i ↦
    (abs_of_nonneg ((hseq_nn m).2 ν z μ i)).trans_le (hseq_Ibd m ν hν z hz μ hμ i)
  have hI_lim_abs : ∀ ν ∈ Set.Ioi 0, ∀ z ∈ Set.Ioo 0 Y ∪ Set.Ioo Y Z,
      ∀ μ ∈ Set.Icc (-1 : ℝ) 1, ∀ i, |I_lim ν z μ i| ≤ M_I ν := fun ν hν z hz μ hμ i ↦
    (abs_of_nonneg (hI_nn ν z μ i)).trans_le (le_of_tendsto
      (tendsto_pi_nhds.mp (hI_lim ν z μ) i)
      (Eventually.of_forall fun m ↦ hseq_Ibd m ν hν z hz μ hμ i))
  have hI_fix : nextIntensity nMinus nPlus Y Z κ a_s β n I0 IZ T_lim I_lim = I_lim := by
    funext ν z μ
    have ht1 : Tendsto (fun m ↦ nextIntensity nMinus nPlus Y Z κ a_s β n I0 IZ
        (seq m).1 (seq m).2 ν z μ) atTop
        (nhds (nextIntensity nMinus nPlus Y Z κ a_s β n I0 IZ T_lim I_lim ν z μ)) :=
      tendsto_nextIntensity hY hYZ hnMinus hnPlus hn hκ_m ha_m hβ_m (fun m ↦ (hseq_m m).1)
        (fun m ↦ (hseq_m m).2) (fun ν hν y hy ↦ ⟨hκ₀.le.trans (hκ_b ν hν y hy).1,
          (hκ_b ν hν y hy).2⟩) ha_b hβ_b (fun m z' ↦ (hseq_nn m).1 z') hseq_Tbd hMI_nn hI_abs
        hT_lim hI_lim ν z μ
    have ht2 : Tendsto (fun m ↦ nextIntensity nMinus nPlus Y Z κ a_s β n I0 IZ
        (seq m).1 (seq m).2 ν z μ) atTop (nhds (I_lim ν z μ)) := by
      have hshift : (fun m ↦ nextIntensity nMinus nPlus Y Z κ a_s β n I0 IZ
          (seq m).1 (seq m).2 ν z μ) = fun m ↦ (seq (m + 1)).2 ν z μ := by
        funext m; rw [hseq_step m, vrrteStep_apply]
      rw [hshift]
      exact (hI_lim ν z μ).comp (tendsto_add_atTop_nat 1)
    exact tendsto_nhds_unique ht1 ht2
  have hT_fix : nextTempIoi Y Z κ a_s n I_lim = T_lim := by
    funext z; rw [nextTempIoi_apply]
    by_cases hz : z ∈ Set.Ioo 0 Y ∪ Set.Ioo Y Z
    · have hzI := Ioo_union_subset_Icc hY hYZ hz
      have hnz : n z ≠ 0 := by
        rcases hz with hlt | hgt
        · rw [hn.1 z hlt.2]; exact hnMinus.ne'
        · rw [hn.2 z hgt.1]; exact hnPlus.ne'
      have hn2 : 0 < (n z) ^ 2 := sq_pos_of_ne_zero hnz
      let κ_div : ℝ → ℝ := fun ν ↦ absorptionCoeff (κ ν z) (a_s ν z) / (n z) ^ 2
      have hka_nn : ∀ ν ∈ Set.Ioi (0 : ℝ), 0 ≤ κ_div ν := fun ν hν ↦ by
        simp only [κ_div, absorptionCoeff_apply]
        exact div_nonneg (mul_nonneg (hκ₀.le.trans (hκ_b ν hν z hzI).1)
          (sub_nonneg.mpr (ha_b ν hν z hz).2)) hn2.le
      have hsup : {ν ∈ Set.Ioi (0 : ℝ) | 0 < κ_div ν} =
          {ν ∈ Set.Ioi (0 : ℝ) | 0 < absorptionCoeff (κ ν z) (a_s ν z)} := by
        ext ν; simp only [Set.mem_ofPred_eq, Set.mem_Ioi, κ_div, div_pos_iff_of_pos_right hn2]
      have hka_m : Measurable fun ν ↦ absorptionCoeff (κ ν z) (a_s ν z) := by
        simp only [absorptionCoeff_def]
        exact (hκ_m.comp (measurable_id.prodMk measurable_const)).mul
          (measurable_const.sub (ha_m.comp (measurable_id.prodMk measurable_const)))
      have hka_bd : ∀ᵐ ν ∂volume.restrict (Set.Ioi 0), |κ_div ν| ≤ κ₁ / (n z) ^ 2 := by
        refine ae_restrict_of_forall_mem measurableSet_Ioi fun ν hν ↦ ?_
        rw [abs_of_nonneg (hka_nn ν hν)]; simp only [κ_div, absorptionCoeff_apply]
        exact div_le_div_of_nonneg_right ((mul_le_of_le_one_right
          (hκ₀.le.trans (hκ_b ν hν z hzI).1) (sub_le_self 1 (ha_b ν hν z hz).1)).trans
          (hκ_b ν hν z hzI).2) hn2.le
      have hint_div : ∀ T' : ℝ, 0 ≤ T' →
          IntegrableOn (fun ν ↦ κ_div ν * rescaledPlanck ν T') (Set.Ioi 0) := fun T' _ ↦
        integrableOn_mul_rescaledPlanck_Ioi_of_bound (hka_m.div_const _).aestronglyMeasurable
          hka_bd T'
      let rhs : (ℝ → ℝ → ℝ → Fin 2 → ℝ) → ℝ := fun J ↦ ∫ ν in Set.Ioi (0 : ℝ),
        absorptionCoeff (κ ν z) (a_s ν z) * (halfMoment (J ν z) 0 0 + halfMoment (J ν z) 0 1)
      have hrhs_m : ∀ m, (seq (m + 1)).1 z = solveTempEqIoi κ_div (rhs (seq (m + 1)).2) := by
        intro m; rw [hseq_step m, vrrteStep_apply]; dsimp only
        rw [nextTempIoi_apply]; simp [hz, κ_div, rhs]
      have hrhs_nn : ∀ J : ℝ → ℝ → ℝ → Fin 2 → ℝ, (∀ ν z μ i, 0 ≤ J ν z μ i) → 0 ≤ rhs J :=
        fun J hJ ↦ setIntegral_nonneg measurableSet_Ioi fun ν hν ↦ by
          refine mul_nonneg ?_ (add_nonneg
            (halfMoment_nonneg ⟨0, rfl⟩ (fun μ' _ i ↦ hJ ν z μ' i) 0)
            (halfMoment_nonneg ⟨0, rfl⟩ (fun μ' _ i ↦ hJ ν z μ' i) 1))
          rw [absorptionCoeff_apply]
          exact mul_nonneg (hκ₀.le.trans (hκ_b ν hν z hzI).1) (sub_nonneg.mpr (ha_b ν hν z hz).2)
      have hpl_m : ∀ m, planckEmissionIoi κ_div ((seq (m + 1)).1 z) = rhs (seq (m + 1)).2 := by
        intro m; rw [hrhs_m m]
        exact (solveTempEqIoi_spec hka_nn (hsup ▸ hκa_pos z hz) hint_div
          (hrhs_nn _ (hseq_nn (m + 1)).2)).2
      have hpl_lim : Tendsto (fun m ↦ planckEmissionIoi κ_div ((seq (m + 1)).1 z)) atTop
          (nhds (planckEmissionIoi κ_div (T_lim z))) :=
        ((continuousOn_planckEmissionIoi hka_nn hint_div (T_lim z) (hT_nn z)).tendsto.comp
          (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
            ((hT_lim z).comp (tendsto_add_atTop_nat 1))
            (Eventually.of_forall fun m ↦ (hseq_nn (m + 1)).1 z)))
      have hrhs_lim : Tendsto (fun m ↦ rhs (seq (m + 1)).2) atTop (nhds (rhs I_lim)) := by
        refine MeasureTheory.tendsto_integral_of_dominated_convergence
          (fun ν ↦ 2 * κ₁ * M_I ν) (fun m ↦ ?_) (hMI_int.const_mul (2 * κ₁))
          (fun m ↦ ?_) ?_
        · have hhm_m : Measurable fun ν ↦ halfMoment ((seq (m + 1)).2 ν z) 0 0 +
              halfMoment ((seq (m + 1)).2 ν z) 0 1 :=
            (((measurable_pi_apply 0).comp (measurable_halfMoment_apply (hseq_m (m + 1)).2 0)).add
              ((measurable_pi_apply 1).comp (measurable_halfMoment_apply
                (hseq_m (m + 1)).2 0))).comp (measurable_id.prodMk measurable_const)
          exact (hka_m.mul hhm_m).aestronglyMeasurable
        · refine ae_restrict_of_forall_mem measurableSet_Ioi fun ν hν ↦ ?_
          have hJ_int := intervalIntegrable_I_of_bd (hseq_m (m + 1)).2
            (fun μ' hμ' j ↦ hI_abs (m + 1) ν hν z hz μ' hμ' j)
          have hhm_b (j : Fin 2) : |halfMoment ((seq (m + 1)).2 ν z) 0 j| ≤ M_I ν := by
            rw [halfMoment_apply, Pi.smul_apply, smul_eq_mul,
              eval_intervalIntegral_fin2
                (hJ_int.continuousOn_smul ((continuous_pow 0).continuousOn)) j]
            simp only [pow_zero, Pi.smul_apply, smul_eq_mul, one_mul, abs_mul,
              abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
            have h1 : |∫ μ' in (-1 : ℝ)..1, (seq (m + 1)).2 ν z μ' j| ≤
                ∫ μ' in (-1 : ℝ)..1, |(seq (m + 1)).2 ν z μ' j| := by
              simpa only [Real.norm_eq_abs] using intervalIntegral.norm_integral_le_integral_norm
                (a := (-1 : ℝ)) (b := 1) (f := fun μ' ↦ (seq (m + 1)).2 ν z μ' j) (by norm_num)
            have h2 : ∫ μ' in (-1 : ℝ)..1, |(seq (m + 1)).2 ν z μ' j| ≤
                ∫ _ in (-1 : ℝ)..1, M_I ν :=
              intervalIntegral.integral_mono_on (by norm_num)
                ((intervalIntegrable_fin2_iff.mp hJ_int) j).norm intervalIntegrable_const
                fun μ' hμ' ↦ hI_abs (m + 1) ν hν z hz μ' hμ' j
            rw [intervalIntegral.integral_const, smul_eq_mul,
              show (1 : ℝ) - (-1) = 2 by norm_num] at h2
            linarith
          have hka_le : absorptionCoeff (κ ν z) (a_s ν z) ≤ κ₁ := by
            rw [absorptionCoeff_apply]
            exact (mul_le_of_le_one_right (hκ₀.le.trans (hκ_b ν hν z hzI).1)
              (sub_le_self 1 (ha_b ν hν z hz).1)).trans (hκ_b ν hν z hzI).2
          have hka0 : 0 ≤ absorptionCoeff (κ ν z) (a_s ν z) := by
            rw [absorptionCoeff_apply]
            exact mul_nonneg (hκ₀.le.trans (hκ_b ν hν z hzI).1) (sub_nonneg.mpr (ha_b ν hν z hz).2)
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hka0]
          have hsum := (abs_add_le _ _).trans (add_le_add (hhm_b 0) (hhm_b 1))
          exact (mul_le_mul hka_le hsum (abs_nonneg _) hκ₁).trans_eq (by ring)
        · refine ae_restrict_of_forall_mem measurableSet_Ioi fun ν hν ↦ ?_
          have hhm_j (j : Fin 2) : Tendsto (fun m ↦ halfMoment ((seq (m + 1)).2 ν z) 0 j)
              atTop (nhds (halfMoment (I_lim ν z) 0 j)) := by
            have hi : Tendsto (fun m ↦ ∫ μ' in (-1 : ℝ)..1, (seq (m + 1)).2 ν z μ' j) atTop
                (nhds (∫ μ' in (-1 : ℝ)..1, I_lim ν z μ' j)) := by
              refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
                (fun _ ↦ M_I ν) (Eventually.of_forall fun m ↦ ?_) (Eventually.of_forall fun m ↦ ?_)
                intervalIntegrable_const (ae_of_all _ fun μ' hμ' ↦ ?_)
              · exact ((measurable_pi_apply j).comp ((hseq_m (m + 1)).2.comp
                  (measurable_const.prodMk
                    (measurable_const.prodMk measurable_id)))).aestronglyMeasurable
              · refine ae_of_all _ fun μ' hμ' ↦ ?_
                rw [Set.uIoc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hμ'
                rw [Real.norm_eq_abs]
                exact hI_abs (m + 1) ν hν z hz μ' (Set.Ioc_subset_Icc_self hμ') j
              · exact (tendsto_pi_nhds.mp (hI_lim ν z μ') j).comp (tendsto_add_atTop_nat 1)
            have heq_m (m : ℕ) : halfMoment ((seq (m + 1)).2 ν z) 0 j =
                (1 / 2 : ℝ) * ∫ μ' in (-1 : ℝ)..1, (seq (m + 1)).2 ν z μ' j := by
              have hJ_int := intervalIntegrable_I_of_bd (hseq_m (m + 1)).2
                (fun μ' hμ' k ↦ hI_abs (m + 1) ν hν z hz μ' hμ' k)
              rw [halfMoment_apply, Pi.smul_apply, smul_eq_mul,
                eval_intervalIntegral_fin2
                  (hJ_int.continuousOn_smul ((continuous_pow 0).continuousOn)) j]
              simp
            have heq_l : halfMoment (I_lim ν z) 0 j =
                (1 / 2 : ℝ) * ∫ μ' in (-1 : ℝ)..1, I_lim ν z μ' j := by
              have hJ_int := intervalIntegrable_I_of_bd hI_m
                (fun μ' hμ' k ↦ hI_lim_abs ν hν z hz μ' hμ' k)
              rw [halfMoment_apply, Pi.smul_apply, smul_eq_mul,
                eval_intervalIntegral_fin2
                  (hJ_int.continuousOn_smul ((continuous_pow 0).continuousOn)) j]
              simp
            simp_rw [heq_m]; rw [heq_l]; exact tendsto_const_nhds.mul hi
          exact tendsto_const_nhds.mul ((hhm_j 0).add (hhm_j 1))
      have hpl_eq : planckEmissionIoi κ_div (T_lim z) = rhs I_lim :=
        tendsto_nhds_unique (by simpa only [hpl_m] using hpl_lim) hrhs_lim
      simp only [hz, ↓reduceIte]
      exact (solveTempEqIoi_eq_iff hka_nn (hsup ▸ hκa_pos z hz) hint_div
        (hrhs_nn I_lim hI_nn) (hT_nn z)).mpr hpl_eq
    · simp only [hz, ↓reduceIte]
      have hz0 : (fun m ↦ (seq (m + 1)).1 z) = fun _ ↦ 0 := funext fun m ↦ by
        rw [hseq_step m, vrrteStep_apply]; dsimp only
        rw [nextTempIoi_apply, ite_eq_right hz]
      exact (tendsto_nhds_unique ((hT_lim z).comp (tendsto_add_atTop_nat 1))
        (by simpa only [Function.comp_def, hz0] using
          (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ (0 : ℝ)) atTop (nhds 0)))).symm
  refine ⟨hT_m, hI_m, hT_nn, hI_nn, ?_⟩
  rw [vrrteStep_apply, hI_fix, hT_fix]

/-- Monotone increasing convergence from `(0, 0)` below a supersolution `(T_sup, I_sup)` to the
minimal nonnegative measurable fixed point `(T_inc, I_inc)` of `vrrteStep`. -/
theorem vrrteIterate_increasing_converges {nMinus nPlus Y Z κ₀ κ₁ T_max : ℝ} {CB M_I : ℝ → ℝ}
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
    let inc := vrrteIterate nMinus nPlus Y Z κ a_s β n I0 IZ (fun _ ↦ 0) (fun _ _ _ _ ↦ 0)
    let T_inc : ℝ → ℝ := fun z ↦ ⨆ m, (inc m).1 z
    let I_inc : ℝ → ℝ → ℝ → Fin 2 → ℝ := fun ν z μ i ↦ ⨆ m, (inc m).2 ν z μ i
    (∀ z, Tendsto (fun m ↦ (inc m).1 z) atTop (nhds (T_inc z))) ∧
      (∀ ν z μ, Tendsto (fun m ↦ (inc m).2 ν z μ) atTop (nhds (I_inc ν z μ))) ∧
      Measurable T_inc ∧ Measurable (fun p : ℝ × ℝ × ℝ ↦ I_inc p.1 p.2.1 p.2.2) ∧
      (∀ z, 0 ≤ T_inc z ∧ T_inc z ≤ T_sup z) ∧
      (∀ ν z μ i, 0 ≤ I_inc ν z μ i ∧ I_inc ν z μ i ≤ I_sup ν z μ i) ∧
      vrrteStep nMinus nPlus Y Z κ a_s β n I0 IZ T_inc I_inc = (T_inc, I_inc) := by
  intro inc T_inc I_inc
  have hinc := vrrteIterate_increasing hY hYZ hnMinus hnPlus hn hκ_m ha_m hβ_m hI0_m hIZ_m
    hTsup_m hIsup_m hκ₀ hκ_b ha_b hβ_b hκa_pos hCB_nn hI0_nn hIZ_nn hI0_b hIZ_b hCB_int hTsup_nn
    hTsup_b hMI_nn hIsup_nn hIsup_b hMI_int hsup
  have hT_lim : ∀ z, Tendsto (fun m ↦ (inc m).1 z) atTop (nhds (T_inc z)) := fun z ↦
    tendsto_atTop_ciSup (monotone_nat_of_le_succ fun m ↦ (hinc.2.2.2 m).1 z)
      ⟨T_sup z, Set.forall_mem_range.mpr fun m ↦ (hinc.2.2.1 m).1 z⟩
  have hI_lim : ∀ ν z μ, Tendsto (fun m ↦ (inc m).2 ν z μ) atTop (nhds (I_inc ν z μ)) :=
    fun ν z μ ↦ tendsto_pi_nhds.mpr fun i ↦ tendsto_atTop_ciSup
      (monotone_nat_of_le_succ fun m ↦ (hinc.2.2.2 m).2 ν z μ i)
      ⟨I_sup ν z μ i, Set.forall_mem_range.mpr fun m ↦ (hinc.2.2.1 m).2 ν z μ i⟩
  have hfp := vrrteStep_fixedPoint_of_tendsto hY hYZ hnMinus hnPlus hn hκ_m ha_m hβ_m
    hκ₀ hκ_b ha_b hβ_b hκa_pos hMI_nn hMI_int
    (fun m ↦ vrrteIterate_succ _ _ _ _ _ _ _ _ _ _ _ _ m) hinc.1 hinc.2.1
    (fun m z hz ↦ ((hinc.2.2.1 m).1 z).trans (hTsup_b z hz))
    (fun m ν hν z hz μ hμ i ↦ ((hinc.2.2.1 m).2 ν z μ i).trans (hIsup_b ν hν z hz μ hμ i))
    hT_lim hI_lim
  refine ⟨hT_lim, hI_lim, hfp.1, hfp.2.1, fun z ↦ ⟨hfp.2.2.1 z, ?_⟩,
    fun ν z μ i ↦ ⟨hfp.2.2.2.1 ν z μ i, ?_⟩, hfp.2.2.2.2⟩
  · exact le_of_tendsto (hT_lim z) (Eventually.of_forall fun m ↦ (hinc.2.2.1 m).1 z)
  · exact le_of_tendsto (tendsto_pi_nhds.mp (hI_lim ν z μ) i)
      (Eventually.of_forall fun m ↦ (hinc.2.2.1 m).2 ν z μ i)

/-- Monotone decreasing convergence from a supersolution `(T_sup, I_sup)` to the maximal fixed
point `(T_dec, I_dec)` below `(T_sup, I_sup)`, sandwiching every nonnegative fixed point
`(T*, I*) ≤ (T_sup, I_sup)` between `(T_inc, I_inc)` and `(T_dec, I_dec)`. -/
theorem vrrteIterate_decreasing_converges {nMinus nPlus Y Z κ₀ κ₁ T_max : ℝ} {CB M_I : ℝ → ℝ}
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
    let inc := vrrteIterate nMinus nPlus Y Z κ a_s β n I0 IZ (fun _ ↦ 0) (fun _ _ _ _ ↦ 0)
    let dec := vrrteIterate nMinus nPlus Y Z κ a_s β n I0 IZ T_sup I_sup
    let T_inc : ℝ → ℝ := fun z ↦ ⨆ m, (inc m).1 z
    let I_inc : ℝ → ℝ → ℝ → Fin 2 → ℝ := fun ν z μ i ↦ ⨆ m, (inc m).2 ν z μ i
    let T_dec : ℝ → ℝ := fun z ↦ ⨅ m, (dec m).1 z
    let I_dec : ℝ → ℝ → ℝ → Fin 2 → ℝ := fun ν z μ i ↦ ⨅ m, (dec m).2 ν z μ i
    (∀ z, Tendsto (fun m ↦ (dec m).1 z) atTop (nhds (T_dec z))) ∧
      (∀ ν z μ, Tendsto (fun m ↦ (dec m).2 ν z μ) atTop (nhds (I_dec ν z μ))) ∧
      Measurable T_dec ∧ Measurable (fun p : ℝ × ℝ × ℝ ↦ I_dec p.1 p.2.1 p.2.2) ∧
      (∀ z, T_inc z ≤ T_dec z ∧ T_dec z ≤ T_sup z) ∧
      (∀ ν z μ i, I_inc ν z μ i ≤ I_dec ν z μ i ∧ I_dec ν z μ i ≤ I_sup ν z μ i) ∧
      vrrteStep nMinus nPlus Y Z κ a_s β n I0 IZ T_dec I_dec = (T_dec, I_dec) ∧
      (∀ T_star I_star, Measurable T_star →
        Measurable (fun p : ℝ × ℝ × ℝ ↦ I_star p.1 p.2.1 p.2.2) →
        (∀ z, 0 ≤ T_star z ∧ T_star z ≤ T_sup z) →
        (∀ ν z μ i, 0 ≤ I_star ν z μ i ∧ I_star ν z μ i ≤ I_sup ν z μ i) →
        vrrteStep nMinus nPlus Y Z κ a_s β n I0 IZ T_star I_star = (T_star, I_star) →
        (∀ z, T_inc z ≤ T_star z ∧ T_star z ≤ T_dec z) ∧
          (∀ ν z μ i, I_inc ν z μ i ≤ I_star ν z μ i ∧ I_star ν z μ i ≤ I_dec ν z μ i)) := by
  intro inc dec T_inc I_inc T_dec I_dec
  have hinc_c := vrrteIterate_increasing_converges hY hYZ hnMinus hnPlus hn hκ_m ha_m hβ_m hI0_m
    hIZ_m hTsup_m hIsup_m hκ₀ hκ_b ha_b hβ_b hκa_pos hCB_nn hI0_nn hIZ_nn hI0_b hIZ_b hCB_int
    hTsup_nn hTsup_b hMI_nn hIsup_nn hIsup_b hMI_int hsup
  have hdec := vrrteIterate_decreasing hY hYZ hnMinus hnPlus hn hκ_m ha_m hβ_m hI0_m hIZ_m
    hTsup_m hIsup_m hκ₀ hκ_b ha_b hβ_b hκa_pos hCB_nn hI0_nn hIZ_nn hI0_b hIZ_b hCB_int hTsup_nn
    hTsup_b hMI_nn hIsup_nn hIsup_b hMI_int hsup
  have hI0_abs : ∀ ν ∈ Set.Ioi 0, ∀ μ ∈ Set.Icc (0 : ℝ) 1, ∀ i, |I0 ν μ i| ≤ CB ν :=
    fun ν hν μ hμ i ↦ (abs_of_nonneg (hI0_nn ν hν μ hμ i)).trans_le (hI0_b ν hν μ hμ i)
  have hIZ_abs : ∀ ν ∈ Set.Ioi 0, ∀ μ ∈ Set.Icc (-1 : ℝ) 0, ∀ i, |IZ ν μ i| ≤ CB ν :=
    fun ν hν μ hμ i ↦ (abs_of_nonneg (hIZ_nn ν hν μ hμ i)).trans_le (hIZ_b ν hν μ hμ i)
  have hT_lim : ∀ z, Tendsto (fun m ↦ (dec m).1 z) atTop (nhds (T_dec z)) := fun z ↦
    tendsto_atTop_ciInf (antitone_nat_of_succ_le fun m ↦ (hdec.2.2.2 m).1 z)
      ⟨0, Set.forall_mem_range.mpr fun m ↦ (hdec.2.1 m).1 z⟩
  have hI_lim : ∀ ν z μ, Tendsto (fun m ↦ (dec m).2 ν z μ) atTop (nhds (I_dec ν z μ)) :=
    fun ν z μ ↦ tendsto_pi_nhds.mpr fun i ↦ tendsto_atTop_ciInf
      (antitone_nat_of_succ_le fun m ↦ (hdec.2.2.2 m).2 ν z μ i)
      ⟨0, Set.forall_mem_range.mpr fun m ↦ (hdec.2.1 m).2 ν z μ i⟩
  have hfp := vrrteStep_fixedPoint_of_tendsto hY hYZ hnMinus hnPlus hn hκ_m ha_m hβ_m
    hκ₀ hκ_b ha_b hβ_b hκa_pos hMI_nn hMI_int
    (fun m ↦ vrrteIterate_succ _ _ _ _ _ _ _ _ _ _ _ _ m) hdec.1 hdec.2.1
    (fun m z hz ↦ ((hdec.2.2.1 m).1 z).trans (hTsup_b z hz))
    (fun m ν hν z hz μ hμ i ↦ ((hdec.2.2.1 m).2 ν z μ i).trans (hIsup_b ν hν z hz μ hμ i))
    hT_lim hI_lim
  have hsand (m : ℕ) := vrrteIterate_sandwich hY hYZ hnMinus hnPlus hn hκ_m ha_m hβ_m hI0_m hIZ_m
    hTsup_m hIsup_m hκ₀ hκ_b ha_b hβ_b hκa_pos hCB_nn hI0_nn hIZ_nn hI0_b hIZ_b hCB_int hTsup_nn
    hTsup_b hMI_nn hIsup_nn hIsup_b hMI_int hsup m
  refine ⟨hT_lim, hI_lim, hfp.1, hfp.2.1, fun z ↦ ⟨?_, ?_⟩, fun ν z μ i ↦ ⟨?_, ?_⟩, hfp.2.2.2.2,
    ?_⟩
  · exact le_of_tendsto_of_tendsto (hinc_c.1 z) (hT_lim z)
      (Eventually.of_forall fun m ↦ (hsand m).1 z)
  · exact le_of_tendsto (hT_lim z) (Eventually.of_forall fun m ↦ (hdec.2.2.1 m).1 z)
  · exact le_of_tendsto_of_tendsto (tendsto_pi_nhds.mp (hinc_c.2.1 ν z μ) i)
      (tendsto_pi_nhds.mp (hI_lim ν z μ) i) (Eventually.of_forall fun m ↦ (hsand m).2 ν z μ i)
  · exact le_of_tendsto (tendsto_pi_nhds.mp (hI_lim ν z μ) i)
      (Eventually.of_forall fun m ↦ (hdec.2.2.1 m).2 ν z μ i)
  · intro T_star I_star hTs_m hIs_m hTs_b hIs_b hfix
    have hstar_step : let st := vrrteStep nMinus nPlus Y Z κ a_s β n I0 IZ T_star I_star
        (∀ z, st.1 z ≤ T_star z) ∧ (∀ ν z μ i, st.2 ν z μ i ≤ I_star ν z μ i) := by
      intro st; rw [show st = (T_star, I_star) from hfix]
      exact ⟨fun _ ↦ le_rfl, fun _ _ _ _ ↦ le_rfl⟩
    have hs_inc := vrrteIterate_sandwich hY hYZ hnMinus hnPlus hn hκ_m ha_m hβ_m hI0_m hIZ_m
      hTs_m hIs_m hκ₀ hκ_b ha_b hβ_b hκa_pos hCB_nn hI0_nn hIZ_nn hI0_b hIZ_b hCB_int
      (fun z ↦ (hTs_b z).1) (fun z hz ↦ (hTs_b z).2.trans (hTsup_b z hz)) hMI_nn
      (fun ν z μ i ↦ (hIs_b ν z μ i).1)
      (fun ν hν z hz μ hμ i ↦ (hIs_b ν z μ i).2.trans (hIsup_b ν hν z hz μ hμ i))
      hMI_int hstar_step
    have hinc_star : (∀ z, T_inc z ≤ T_star z) ∧ (∀ ν z μ i, I_inc ν z μ i ≤ I_star ν z μ i) := by
      have hfix_it (m : ℕ) : vrrteIterate nMinus nPlus Y Z κ a_s β n I0 IZ T_star I_star m =
          (T_star, I_star) := by
        induction m with
        | zero => rw [vrrteIterate_zero]
        | succ m ih => rw [vrrteIterate_succ, ih]; exact hfix
      refine ⟨fun z ↦ le_of_tendsto (hinc_c.1 z) (Eventually.of_forall fun m ↦ ?_),
        fun ν z μ i ↦ le_of_tendsto (tendsto_pi_nhds.mp (hinc_c.2.1 ν z μ) i)
          (Eventually.of_forall fun m ↦ ?_)⟩
      · simpa only [hfix_it m] using (hs_inc m).1 z
      · simpa only [hfix_it m] using (hs_inc m).2 ν z μ i
    have hstar_dec : ∀ m, (∀ z, T_star z ≤ (dec m).1 z) ∧
        (∀ ν z μ i, I_star ν z μ i ≤ (dec m).2 ν z μ i) := by
      intro m; induction m with
      | zero =>
        simp only [dec, vrrteIterate_zero]
        exact ⟨fun z ↦ (hTs_b z).2, fun ν z μ i ↦ (hIs_b ν z μ i).2⟩
      | succ m ih =>
        have hIabs_s : ∀ ν ∈ Set.Ioi 0, ∀ z ∈ Set.Ioo 0 Y ∪ Set.Ioo Y Z,
            ∀ μ ∈ Set.Icc (-1 : ℝ) 1, ∀ i, |I_star ν z μ i| ≤ M_I ν := fun ν hν z hz μ hμ i ↦
          (abs_of_nonneg (hIs_b ν z μ i).1).trans_le
            ((hIs_b ν z μ i).2.trans (hIsup_b ν hν z hz μ hμ i))
        have hIabs_d : ∀ ν ∈ Set.Ioi 0, ∀ z ∈ Set.Ioo 0 Y ∪ Set.Ioo Y Z,
            ∀ μ ∈ Set.Icc (-1 : ℝ) 1, ∀ i, |(dec m).2 ν z μ i| ≤ M_I ν := fun ν hν z hz μ hμ i ↦
          (abs_of_nonneg ((hdec.2.1 m).2 ν z μ i)).trans_le
            (((hdec.2.2.1 m).2 ν z μ i).trans (hIsup_b ν hν z hz μ hμ i))
        have hm := vrrteStep_mono hY hYZ hnMinus hnPlus hn hκ_m ha_m hβ_m hI0_m hIZ_m
          hTs_m (hdec.1 m).1 hIs_m (hdec.1 m).2 hκ₀ hκ_b ha_b hβ_b hκa_pos hCB_nn hI0_abs
          hIZ_abs hCB_int (fun z hz ↦ (hTs_b z).2.trans (hTsup_b z hz))
          (fun z hz ↦ ((hdec.2.2.1 m).1 z).trans (hTsup_b z hz)) hMI_nn hIabs_s hIabs_d
          hMI_int (fun z _ ↦ ih.1 z) (fun ν _ z _ μ _ i ↦ ih.2 ν z μ i)
        simpa only [dec, vrrteIterate_succ, hfix] using hm
    exact ⟨fun z ↦ ⟨hinc_star.1 z, ge_of_tendsto (hT_lim z)
        (Eventually.of_forall fun m ↦ (hstar_dec m).1 z)⟩,
      fun ν z μ i ↦ ⟨hinc_star.2 ν z μ i, ge_of_tendsto (tendsto_pi_nhds.mp (hI_lim ν z μ) i)
        (Eventually.of_forall fun m ↦ (hstar_dec m).2 ν z μ i)⟩⟩

end
end Papers.arxiv_2407_02108
