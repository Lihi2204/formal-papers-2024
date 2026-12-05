/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David J. Aldous, Madelyn Cruz, Shi Feng,
   "Markov chains and mappings of distributions on compact spaces II: Numerics and Conjectures",
   arXiv:2403.18153, https://arxiv.org/abs/2403.18153. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Constructions.UnitInterval
public import Papers.arxiv_2403_18153.SymmetryFixedPoints
public import Papers.arxiv_2403_18153.UnitIntervalDensityFactor

import Mathlib.MeasureTheory.Measure.WithDensity
import Papers.arxiv_2403_18153.UnitIntervalFixedPoints

/-!
# Non-Existence of Invariant Densities and Non-Atomic Invariant Distributions on $[0, 1]$

Formalizes the rigorous non-existence results of Section 7.3 for
`nearestStationary` ($\pi_{j,k}$) on `unitInterval` ($[0, 1]$) under standard Lean axioms,
building on `unitIntervalDensityFactor` from
`Papers.arxiv_2403_18153.UnitIntervalDensityFactor`:

* **Diagonal case `no_nonatomic_invariant_unitInterval_of_eq`**: for every $k \ge 2$, no
  non-atomic (`NullSingletonClass`) probability measure on $[0, 1]$ is $\pi_{k,k}$-invariant.
* **Sub-threshold regime `no_nonatomic_invariant_unitInterval_of_factor_le_two`**: for
  $1 \le j < k$ with $k \ge 2$ and `unitIntervalDensityFactor j k ≤ 2`, no non-atomic probability
  measure on $[0, 1]$ is $\pi_{j,k}$-invariant.
* **Density corollary `no_invariant_density_unitInterval`**: no Lebesgue probability density on
  $[0, 1]$ is $\pi_{j,k}$-invariant whenever $j = k$ or `unitIntervalDensityFactor j k ≤ 2`.

## Main declarations

* `Papers.arxiv_2403_18153.no_nonatomic_invariant_unitInterval_of_eq`: non-existence of
  non-atomic $\pi_{k,k}$-invariant probability measures on `unitInterval` for $k \ge 2$.
* `Papers.arxiv_2403_18153.no_nonatomic_invariant_unitInterval_of_factor_le_two`: non-existence
  of non-atomic $\pi_{j,k}$-invariant probability measures on `unitInterval` when $1 \le j < k$,
  $k \ge 2$, and `unitIntervalDensityFactor j k ≤ 2`.
* `Papers.arxiv_2403_18153.isProbabilityMeasure_withDensity_unitInterval`,
  `Papers.arxiv_2403_18153.nullSingletonClass_withDensity_unitInterval`,
  `Papers.arxiv_2403_18153.no_invariant_density_unitInterval`: non-existence of
  $\pi_{j,k}$-invariant probability densities on `unitInterval` whenever $j = k$ or
  `unitIntervalDensityFactor j k ≤ 2`.

## Source correspondence

* `mappings_long.tex` (`arXiv:2403.18153`), Section 7.3
  (`\label{sec:rig}`, lines 1143–1154).

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2403_18153

open MeasureTheory Set Filter Topology ProbabilityTheory Finset
open scoped ENNReal NNReal ProbabilityTheory

section SupportAndSymmetry

private lemma sInf_mem_support_unit (θ : ProbabilityMeasure unitInterval) :
    sInf (Measure.support (θ : Measure unitInterval)) ∈
      Measure.support (θ : Measure unitInterval) :=
  Measure.isClosed_support.csInf_mem (Measure.nonempty_support (IsProbabilityMeasure.ne_zero _))
    (OrderBot.bddBelow _)

private lemma sSup_mem_support_unit (θ : ProbabilityMeasure unitInterval) :
    sSup (Measure.support (θ : Measure unitInterval)) ∈
      Measure.support (θ : Measure unitInterval) :=
  Measure.isClosed_support.csSup_mem (Measure.nonempty_support (IsProbabilityMeasure.ne_zero _))
    (OrderTop.bddAbove _)

private lemma measure_Icc_compl_support_eq_zero (θ : ProbabilityMeasure unitInterval) :
    (θ : Measure unitInterval)
        (Set.Icc (sInf (Measure.support (θ : Measure unitInterval)))
          (sSup (Measure.support (θ : Measure unitInterval))))ᶜ = 0 :=
  measure_mono_null (Set.compl_subset_compl.mpr fun _ hx ↦
    ⟨csInf_le (OrderBot.bddBelow _) hx, le_csSup (OrderTop.bddAbove _) hx⟩)
    Measure.measure_compl_support

private lemma measureReal_Icc_support_eq_one (θ : ProbabilityMeasure unitInterval) :
    (θ : Measure unitInterval).real
        (Set.Icc (sInf (Measure.support (θ : Measure unitInterval)))
          (sSup (Measure.support (θ : Measure unitInterval)))) = 1 := by
  have huniv : (θ : Measure unitInterval)
      (Set.Icc (sInf (Measure.support (θ : Measure unitInterval)))
        (sSup (Measure.support (θ : Measure unitInterval)))) = 1 := by
    have hadd := measure_add_measure_compl (μ := (θ : Measure unitInterval))
      (s := Set.Icc (sInf (Measure.support (θ : Measure unitInterval)))
        (sSup (Measure.support (θ : Measure unitInterval)))) measurableSet_Icc
    rwa [measure_Icc_compl_support_eq_zero θ, add_zero, measure_univ] at hadd
  rw [measureReal_def, huniv, ENNReal.toReal_one]

private lemma measure_Ico_pos_of_sInf_lt_unit (θ : ProbabilityMeasure unitInterval)
    {x : unitInterval} (hx : sInf (Measure.support (θ : Measure unitInterval)) < x) :
    0 < (θ : Measure unitInterval)
      (Set.Ico (sInf (Measure.support (θ : Measure unitInterval))) x) := by
  have hopen : 0 < (θ : Measure unitInterval) (Set.Iio x) :=
    (Measure.mem_support_iff_forall _).mp (sInf_mem_support_unit θ) _ (isOpen_Iio.mem_nhds hx)
  have hsub : Set.Iio x ⊆
      Set.Ico (sInf (Measure.support (θ : Measure unitInterval))) x ∪
        (Set.Icc (sInf (Measure.support (θ : Measure unitInterval)))
          (sSup (Measure.support (θ : Measure unitInterval))))ᶜ := fun y hy ↦ by
    by_cases hc : y ∈ Set.Icc (sInf (Measure.support (θ : Measure unitInterval)))
        (sSup (Measure.support (θ : Measure unitInterval)))
    · exact Or.inl ⟨hc.1, hy⟩
    · exact Or.inr hc
  exact hopen.trans_le ((measure_mono hsub).trans ((measure_union_le _ _).trans
    (by rw [measure_Icc_compl_support_eq_zero θ, add_zero])))

private lemma sInf_lt_sSup_of_nullSingleton (θ : ProbabilityMeasure unitInterval)
    [NullSingletonClass (θ : Measure unitInterval)] :
    sInf (Measure.support (θ : Measure unitInterval)) <
      sSup (Measure.support (θ : Measure unitInterval)) := by
  have hle : sInf (Measure.support (θ : Measure unitInterval)) ≤
      sSup (Measure.support (θ : Measure unitInterval)) :=
    le_csSup (OrderTop.bddAbove _) (sInf_mem_support_unit θ)
  refine lt_of_le_of_ne hle fun heq ↦ ?_
  have h1 := measureReal_Icc_support_eq_one θ
  rw [← heq, Set.Icc_self, measureReal_def, measure_singleton, ENNReal.toReal_zero] at h1
  norm_num at h1

private lemma isometry_unitIntervalSymm : Isometry unitInterval.symm :=
  Isometry.of_dist_eq fun x y ↦ by
    simp only [Subtype.dist_eq, Real.dist_eq, unitInterval.coe_symm_eq]
    rw [show (1 - (x : ℝ)) - (1 - (y : ℝ)) = -((x : ℝ) - (y : ℝ)) by ring, abs_neg]

private lemma nullSingletonClass_map_symm (θ : ProbabilityMeasure unitInterval)
    [NullSingletonClass (θ : Measure unitInterval)] :
    NullSingletonClass
      ((θ.map unitInterval.symm : ProbabilityMeasure unitInterval) : Measure unitInterval) := by
  refine ⟨fun x ↦ ?_⟩
  rw [ProbabilityMeasure.toMeasure_map,
    Measure.map_apply isometry_unitIntervalSymm.continuous.measurable (measurableSet_singleton x)]
  have hpre : unitInterval.symm ⁻¹' {x} = {unitInterval.symm x} := by
    ext z
    simp only [Set.mem_preimage, Set.mem_singleton_iff]
    exact ⟨fun h ↦ by rw [← h, unitInterval.symm_symm], fun h ↦ by rw [h, unitInterval.symm_symm]⟩
  rw [hpre, measure_singleton]

private lemma support_map_symm (θ : ProbabilityMeasure unitInterval) :
    Measure.support ((θ.map unitInterval.symm : ProbabilityMeasure unitInterval) :
      Measure unitInterval) =
      unitInterval.symm '' Measure.support (θ : Measure unitInterval) := by
  have hr_cont : Continuous unitInterval.symm := isometry_unitIntervalSymm.continuous
  ext y
  rw [ProbabilityMeasure.toMeasure_map, Measure.support_eq_forall_isOpen,
    Measure.support_eq_forall_isOpen]
  refine ⟨fun hy ↦ ⟨unitInterval.symm y, fun U hUy hUo ↦ ?_, unitInterval.symm_symm y⟩,
    fun ⟨x, hx, hxy⟩ V hyV hVo ↦ ?_⟩
  · have hpos := hy (unitInterval.symm ⁻¹' U) hUy (hUo.preimage hr_cont)
    rw [Measure.map_apply hr_cont.measurable (hUo.preimage hr_cont).measurableSet] at hpos
    have hpre : unitInterval.symm ⁻¹' (unitInterval.symm ⁻¹' U) = U := by ext z; simp
    rwa [hpre] at hpos
  · rw [Measure.map_apply hr_cont.measurable hVo.measurableSet]
    exact hx (unitInterval.symm ⁻¹' V) (by simpa [hxy] using hyV) (hVo.preimage hr_cont)

private lemma sInf_support_map_symm (θ : ProbabilityMeasure unitInterval) :
    sInf (Measure.support ((θ.map unitInterval.symm : ProbabilityMeasure unitInterval) :
      Measure unitInterval)) =
      unitInterval.symm (sSup (Measure.support (θ : Measure unitInterval))) := by
  rw [support_map_symm]
  apply le_antisymm
  · exact csInf_le (OrderBot.bddBelow _) ⟨_, sSup_mem_support_unit θ, rfl⟩
  · refine le_csInf ⟨_, ⟨_, sSup_mem_support_unit θ, rfl⟩⟩ ?_
    rintro _ ⟨x, hx, rfl⟩
    change 1 - ((sSup (Measure.support (θ : Measure unitInterval)) : unitInterval) : ℝ) ≤
      1 - (x : ℝ)
    linarith [Subtype.coe_le_coe.mpr (le_csSup (OrderTop.bddAbove _) hx)]

private lemma sSup_support_map_symm (θ : ProbabilityMeasure unitInterval) :
    sSup (Measure.support ((θ.map unitInterval.symm : ProbabilityMeasure unitInterval) :
      Measure unitInterval)) =
      unitInterval.symm (sInf (Measure.support (θ : Measure unitInterval))) := by
  rw [support_map_symm]
  apply le_antisymm
  · refine csSup_le ⟨_, ⟨_, sInf_mem_support_unit θ, rfl⟩⟩ ?_
    rintro _ ⟨x, hx, rfl⟩
    change 1 - (x : ℝ) ≤
      1 - ((sInf (Measure.support (θ : Measure unitInterval)) : unitInterval) : ℝ)
    linarith [Subtype.coe_le_coe.mpr (csInf_le (OrderBot.bddBelow _) hx)]
  · exact le_csSup (OrderTop.bddAbove _) ⟨_, sInf_mem_support_unit θ, rfl⟩

private def supportMid (θ : ProbabilityMeasure unitInterval) : unitInterval :=
  ⟨((sInf (Measure.support (θ : Measure unitInterval)) : unitInterval) : ℝ) / 2 +
      ((sSup (Measure.support (θ : Measure unitInterval)) : unitInterval) : ℝ) / 2,
    by linarith [(sInf (Measure.support (θ : Measure unitInterval))).2.1,
      (sSup (Measure.support (θ : Measure unitInterval))).2.1],
    by linarith [(sInf (Measure.support (θ : Measure unitInterval))).2.2,
      (sSup (Measure.support (θ : Measure unitInterval))).2.2]⟩

private lemma supportMid_coe (θ : ProbabilityMeasure unitInterval) :
    (supportMid θ : ℝ) =
      (((sInf (Measure.support (θ : Measure unitInterval)) : unitInterval) : ℝ) +
        ((sSup (Measure.support (θ : Measure unitInterval)) : unitInterval) : ℝ)) / 2 := by
  change ((sInf (Measure.support (θ : Measure unitInterval)) : unitInterval) : ℝ) / 2 +
    ((sSup (Measure.support (θ : Measure unitInterval)) : unitInterval) : ℝ) / 2 = _
  ring

private lemma supportMid_map_symm (θ : ProbabilityMeasure unitInterval) :
    supportMid (θ.map unitInterval.symm) = unitInterval.symm (supportMid θ) := by
  apply Subtype.ext
  rw [supportMid_coe, sInf_support_map_symm θ, sSup_support_map_symm θ,
    unitInterval.coe_symm_eq, unitInterval.coe_symm_eq, unitInterval.coe_symm_eq, supportMid_coe]
  ring

private lemma tendsto_measureReal_Icc_of_antitone (μ : Measure unitInterval) [IsFiniteMeasure μ]
    (a x₀ : unitInterval) {xSeq : ℕ → unitInterval} (hanti : Antitone xSeq)
    (hge : ∀ n : ℕ, x₀ ≤ xSeq n)
    (htend : Tendsto (fun n : ℕ ↦ (xSeq n : ℝ)) atTop (𝓝 (x₀ : ℝ))) :
    Tendsto (fun n : ℕ ↦ μ.real (Set.Icc a (xSeq n))) atTop (𝓝 (μ.real (Set.Icc a x₀))) := by
  have hinter : (⋂ n : ℕ, Set.Icc a (xSeq n)) = Set.Icc a x₀ := by
    ext z
    simp only [Set.mem_iInter, Set.mem_Icc]
    refine ⟨fun hz ↦ ⟨(hz 0).1, ?_⟩, fun ⟨ha, hzx⟩ n ↦ ⟨ha, hzx.trans (hge n)⟩⟩
    have hle : (z : ℝ) ≤ (x₀ : ℝ) :=
      ge_of_tendsto' htend fun n ↦ Subtype.coe_le_coe.mpr (hz n).2
    exact Subtype.coe_le_coe.mp hle
  have hm : Tendsto (fun n : ℕ ↦ μ (Set.Icc a (xSeq n))) atTop (𝓝 (μ (Set.Icc a x₀))) := by
    rw [← hinter]
    exact tendsto_measure_iInter_atTop (fun _ ↦ measurableSet_Icc.nullMeasurableSet)
      (fun m n hmn ↦ Set.Icc_subset_Icc_right (hanti hmn)) ⟨0, measure_ne_top _ _⟩
  exact (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp hm

private lemma tendsto_measureReal_Ioc_of_antitone (μ : Measure unitInterval) [IsFiniteMeasure μ]
    (x₀ b : unitInterval) {xSeq : ℕ → unitInterval} (hanti : Antitone xSeq)
    (hgt : ∀ n : ℕ, x₀ < xSeq n)
    (htend : Tendsto (fun n : ℕ ↦ (xSeq n : ℝ)) atTop (𝓝 (x₀ : ℝ))) :
    Tendsto (fun n : ℕ ↦ μ.real (Set.Ioc (xSeq n) b)) atTop (𝓝 (μ.real (Set.Ioc x₀ b))) := by
  have hunion : (⋃ n : ℕ, Set.Ioc (xSeq n) b) = Set.Ioc x₀ b := by
    ext z
    simp only [Set.mem_iUnion, Set.mem_Ioc]
    refine ⟨fun ⟨n, hxz, hzb⟩ ↦ ⟨(hgt n).trans hxz, hzb⟩, fun ⟨hxz, hzb⟩ ↦ ?_⟩
    obtain ⟨n, hn⟩ := (htend.eventually_lt_const (Subtype.coe_lt_coe.mpr hxz)).exists
    exact ⟨n, Subtype.coe_lt_coe.mp hn, hzb⟩
  have hm : Tendsto (fun n : ℕ ↦ μ (Set.Ioc (xSeq n) b)) atTop (𝓝 (μ (Set.Ioc x₀ b))) := by
    rw [← hunion]
    exact tendsto_measure_iUnion_atTop fun m n hmn ↦ Set.Ioc_subset_Ioc_left (hanti hmn)
  exact (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp hm

private lemma measureReal_Icc_mid_add_Ioc_mid_eq_one (θ : ProbabilityMeasure unitInterval) :
    (θ : Measure unitInterval).real
        (Set.Icc (sInf (Measure.support (θ : Measure unitInterval))) (supportMid θ)) +
      (θ : Measure unitInterval).real
        (Set.Ioc (supportMid θ) (sSup (Measure.support (θ : Measure unitInterval)))) = 1 := by
  let a := sInf (Measure.support (θ : Measure unitInterval))
  let b := sSup (Measure.support (θ : Measure unitInterval))
  let m := supportMid θ
  have hab : (a : ℝ) ≤ (b : ℝ) := le_csSup (OrderTop.bddAbove _) (sInf_mem_support_unit θ)
  have ham : a ≤ m := Subtype.coe_le_coe.mp (by rw [supportMid_coe θ]; linarith)
  have hmb : m ≤ b := Subtype.coe_le_coe.mp (by rw [supportMid_coe θ]; linarith)
  have hdisj : Disjoint (Set.Icc a m) (Set.Ioc m b) :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦ h2.1.not_ge h1.2
  rw [← measureReal_union hdisj measurableSet_Ioc, Set.Icc_union_Ioc_eq_Icc ham hmb]
  exact measureReal_Icc_support_eq_one θ

private lemma measureReal_Icc_mid_add_Icc_mid_eq_one (θ : ProbabilityMeasure unitInterval)
    [NullSingletonClass (θ : Measure unitInterval)] :
    (θ : Measure unitInterval).real
        (Set.Icc (sInf (Measure.support (θ : Measure unitInterval))) (supportMid θ)) +
      (θ : Measure unitInterval).real
        (Set.Icc (supportMid θ) (sSup (Measure.support (θ : Measure unitInterval)))) = 1 := by
  let a := sInf (Measure.support (θ : Measure unitInterval))
  let b := sSup (Measure.support (θ : Measure unitInterval))
  let m := supportMid θ
  have hab : (a : ℝ) ≤ (b : ℝ) := le_csSup (OrderTop.bddAbove _) (sInf_mem_support_unit θ)
  have hmb : m ≤ b := Subtype.coe_le_coe.mp (by dsimp [m]; rw [supportMid_coe θ]; linarith)
  have hset : ({m} : Set unitInterval) ∪ Set.Ioc m b = Set.Icc m b := by
    ext z
    simp only [Set.mem_union, Set.mem_singleton_iff, Set.mem_Ioc, Set.mem_Icc]
    exact ⟨fun h ↦ h.elim (fun hz ↦ ⟨hz.ge, hz ▸ hmb⟩) (fun ⟨h1, h2⟩ ↦ ⟨h1.le, h2⟩),
      fun ⟨h1, h2⟩ ↦ (eq_or_lt_of_le h1).elim (fun heq ↦ Or.inl heq.symm)
        (fun hlt ↦ Or.inr ⟨hlt, h2⟩)⟩
  have hreal_eq : (θ : Measure unitInterval).real (Set.Icc m b) =
      (θ : Measure unitInterval).real (Set.Ioc m b) := by
    have hdisj : Disjoint ({m} : Set unitInterval) (Set.Ioc m b) :=
      Set.disjoint_singleton_left.mpr fun hm ↦ hm.1.false
    rw [← hset, measureReal_union hdisj measurableSet_Ioc, measureReal_def, measure_singleton,
      ENNReal.toReal_zero, zero_add]
  rw [hreal_eq]
  exact measureReal_Icc_mid_add_Ioc_mid_eq_one θ

private def endpointSeq {a b : unitInterval} (hab : a < b) (d : ℕ) (hd : 2 ≤ d)
    (n : ℕ) : unitInterval :=
  ⟨(a : ℝ) + ((b : ℝ) - (a : ℝ)) / (n + d : ℝ),
    by have hab_r : (a : ℝ) < (b : ℝ) := hab
       have hd_r : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
       have hpos : 0 < ((b : ℝ) - (a : ℝ)) / (n + d : ℝ) := div_pos (by linarith) (by positivity)
       linarith [a.2.1],
    by have hab_r : (a : ℝ) < (b : ℝ) := hab
       have hd_r : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
       have hdiv : ((b : ℝ) - (a : ℝ)) / (n + d : ℝ) ≤ (b : ℝ) - (a : ℝ) :=
         div_le_self (by linarith) (by linarith [show (0 : ℝ) ≤ n by positivity])
       linarith [b.2.2]⟩

private lemma lt_endpointSeq {a b : unitInterval} (hab : a < b) (d : ℕ) (hd : 2 ≤ d) (n : ℕ) :
    a < endpointSeq hab d hd n :=
  Subtype.coe_lt_coe.mp (by
    change (a : ℝ) < (a : ℝ) + ((b : ℝ) - (a : ℝ)) / (n + d : ℝ)
    have hab_r : (a : ℝ) < (b : ℝ) := hab
    have hd_r : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    have hpos : 0 < ((b : ℝ) - (a : ℝ)) / (n + d : ℝ) := div_pos (by linarith) (by positivity)
    linarith)

private lemma endpointSeq_lt {a b : unitInterval} (hab : a < b) (d : ℕ) (hd : 2 ≤ d) (n : ℕ) :
    endpointSeq hab d hd n < b :=
  Subtype.coe_lt_coe.mp (by
    change (a : ℝ) + ((b : ℝ) - (a : ℝ)) / (n + d : ℝ) < (b : ℝ)
    have hab_r : (a : ℝ) < (b : ℝ) := hab
    have hd_r : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    have hdiv : ((b : ℝ) - (a : ℝ)) / (n + d : ℝ) < (b : ℝ) - (a : ℝ) :=
      div_lt_self (by linarith) (by linarith [show (0 : ℝ) ≤ n by positivity])
    linarith)

private lemma endpointSeq_antitone {a b : unitInterval} (hab : a < b) (d : ℕ) (hd : 2 ≤ d) :
    Antitone (endpointSeq hab d hd) := fun r s hrs ↦
  Subtype.coe_le_coe.mp (by
    dsimp only [endpointSeq]
    have hab_r : (a : ℝ) < (b : ℝ) := hab
    have hd_r : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    have hrs_r : (r : ℝ) ≤ (s : ℝ) := by exact_mod_cast hrs
    have hpos : (0 : ℝ) < (r : ℝ) + (d : ℝ) := by positivity
    have hle_den : (r : ℝ) + (d : ℝ) ≤ (s : ℝ) + (d : ℝ) := by linarith
    have hle := div_le_div_of_nonneg_left (by linarith : 0 ≤ (b : ℝ) - (a : ℝ)) hpos hle_den
    linarith)

private lemma tendsto_endpointSeq {a b : unitInterval} (hab : a < b) (d : ℕ) (hd : 2 ≤ d) :
    Tendsto (fun n : ℕ ↦ (endpointSeq hab d hd n : ℝ)) atTop (𝓝 (a : ℝ)) := by
  have hdiv : Tendsto (fun n : ℕ ↦ ((b : ℝ) - (a : ℝ)) / ((n + d : ℕ) : ℝ)) atTop (𝓝 0) :=
    (tendsto_const_div_atTop_nhds_zero_nat ((b : ℝ) - (a : ℝ))).comp (tendsto_add_atTop_nat d)
  have hadd := tendsto_const_nhds (x := (a : ℝ)) |>.add hdiv
  rw [add_zero] at hadd
  refine hadd.congr fun n ↦ ?_
  dsimp only [endpointSeq]
  push_cast
  rfl

private lemma null_compl_univ_pi_Icc_support (θ : ProbabilityMeasure unitInterval) (k : ℕ) :
    (Measure.pi fun _ : Fin k ↦ (θ : Measure unitInterval))
      (Set.univ.pi fun _ : Fin k ↦
        Set.Icc (sInf (Measure.support (θ : Measure unitInterval)))
          (sSup (Measure.support (θ : Measure unitInterval))))ᶜ = 0 := by
  have hsub : (Set.univ.pi fun _ : Fin k ↦
      Set.Icc (sInf (Measure.support (θ : Measure unitInterval)))
        (sSup (Measure.support (θ : Measure unitInterval))))ᶜ ⊆
      ⋃ i : Fin k, Function.eval i ⁻¹'
        (Set.Icc (sInf (Measure.support (θ : Measure unitInterval)))
          (sSup (Measure.support (θ : Measure unitInterval))))ᶜ := by
    intro y hy
    simp only [Set.mem_compl_iff, Set.mem_pi, Set.mem_univ, true_implies] at hy
    push Not at hy; obtain ⟨i, hi⟩ := hy; exact Set.mem_iUnion.mpr ⟨i, hi⟩
  refine measure_mono_null hsub (measure_iUnion_null fun i ↦ ?_)
  have hmp := MeasureTheory.measurePreserving_eval (fun _ : Fin k ↦ (θ : Measure unitInterval)) i
  rw [hmp.measure_preimage measurableSet_Icc.compl.nullMeasurableSet]
  exact measure_Icc_compl_support_eq_zero θ

private lemma not_isOmnipresent_of_nullSingletonClass (θ : ProbabilityMeasure unitInterval)
    [NullSingletonClass (θ : Measure unitInterval)] : ¬IsOmnipresent θ := by
  rw [isOmnipresent_iff]
  rintro (⟨s, rfl⟩ | ⟨s₁, s₂, rfl⟩)
  · have h : (diracProb s : Measure unitInterval) {s} = 0 := measure_singleton s
    simp [Measure.dirac_apply' _ (measurableSet_singleton s)] at h
  · have h : (twoPointProb s₁ s₂ : Measure unitInterval) {s₁} = 0 := measure_singleton s₁
    simp only [coe_twoPointProb, smul_apply, add_apply, smul_eq_mul,
      Measure.dirac_apply' _ (measurableSet_singleton s₁), Set.mem_singleton_iff,
      Set.indicator_of_mem, Pi.one_apply] at h
    have hpos : (2 : ℝ≥0∞)⁻¹ * (1 + ({s₁} : Set unitInterval).indicator 1 s₂) ≠ 0 :=
      mul_ne_zero (ENNReal.inv_ne_zero.mpr ENNReal.ofNat_ne_top)
        (add_pos_iff.mpr (Or.inl one_pos)).ne'
    exact hpos h

private lemma nearestStationary_map_symm (θ : ProbabilityMeasure unitInterval) {j k : ℕ}
    (hj1 : 1 ≤ j) (hjk : j ≤ k) (hk : 2 ≤ k) (hinv : nearestStationary θ j k = θ) :
    nearestStationary (θ.map unitInterval.symm) j k = θ.map unitInterval.symm := by
  refine (eq_nearestStationary_of_invariant (θ.map unitInterval.symm) hj1 hjk hk ?_).symm
  rw [Kernel.Invariant, ProbabilityMeasure.toMeasure_map]
  have hr_meas : Measurable unitInterval.symm := isometry_unitIntervalSymm.continuous.measurable
  have hpi : (θ : Measure unitInterval).bind (nearestKernel θ j k) =
      (θ : Measure unitInterval) := by
    have h := (nearestStationary_invariant θ hj1 hjk hk).def
    rwa [hinv] at h
  calc
    ((θ : Measure unitInterval).map unitInterval.symm).bind
        (nearestKernel (θ.map unitInterval.symm) j k)
      = (θ : Measure unitInterval).bind
          fun s ↦ nearestKernel (θ.map unitInterval.symm) j k (unitInterval.symm s) :=
        Measure.bind_map hr_meas.aemeasurable (Kernel.aemeasurable _)
    _ = (θ : Measure unitInterval).bind
          fun s ↦ (nearestKernel θ j k s).map unitInterval.symm := by
        simp_rw [← nearestKernel_map_of_isometry_to isometry_unitIntervalSymm rfl j k]
    _ = ((θ : Measure unitInterval).bind (nearestKernel θ j k)).map unitInterval.symm :=
        (Measure.map_bind (Kernel.aemeasurable _) hr_meas.aemeasurable).symm
    _ = (θ : Measure unitInterval).map unitInterval.symm := by rw [hpi]

private lemma measureReal_eq_integral_nearestKernel_of_invariant
    (θ : ProbabilityMeasure unitInterval) {j k : ℕ} (hj1 : 1 ≤ j) (hjk : j ≤ k) (hk : 2 ≤ k)
    (hinv : nearestStationary θ j k = θ) {A : Set unitInterval} (hA : MeasurableSet A) :
    (θ : Measure unitInterval).real A =
      ∫ s, (nearestKernel θ j k s).real A ∂(θ : Measure unitInterval) := by
  have hpi : (θ : Measure unitInterval).bind (nearestKernel θ j k) =
      (θ : Measure unitInterval) := by
    have h := (nearestStationary_invariant θ hj1 hjk hk).def
    rwa [hinv] at h
  have hbind : (θ : Measure unitInterval) A =
      ∫⁻ s, nearestKernel θ j k s A ∂(θ : Measure unitInterval) := by
    conv_lhs => rw [← hpi, Measure.bind_apply hA (Kernel.aemeasurable _)]
  have hlt : ∀ᵐ s ∂(θ : Measure unitInterval), nearestKernel θ j k s A < ⊤ :=
    Eventually.of_forall fun s ↦ measure_lt_top (nearestKernel θ j k s) A
  rw [measureReal_def, hbind,
    ← integral_toReal ((nearestKernel θ j k).measurable_coe hA).aemeasurable hlt]
  rfl

private lemma integrable_nearestKernel_real (θ : ProbabilityMeasure unitInterval) (j k : ℕ)
    {A : Set unitInterval} (hA : MeasurableSet A) :
    Integrable (fun s ↦ (nearestKernel θ j k s).real A) (θ : Measure unitInterval) :=
  Integrable.of_mem_Icc 0 1 ((nearestKernel θ j k).measurable_coe hA).ennreal_toReal.aemeasurable
    (Eventually.of_forall fun s ↦ ⟨measureReal_nonneg,
      (measureReal_mono (Set.subset_univ A)).trans_eq (by simp)⟩)

private lemma nearestKernel_real_le_mul (θ : ProbabilityMeasure unitInterval) {j k : ℕ}
    (hj1 : 1 ≤ j) (hjk : j ≤ k) (s : unitInterval) {A : Set unitInterval} (hA : MeasurableSet A) :
    (nearestKernel θ j k s).real A ≤ (k : ℝ) * (θ : Measure unitInterval).real A := by
  have hle := nearestKernel_le_mul (θ := θ) hj1 hjk s hA
  have hne : (k : ℝ≥0∞) * (θ : Measure unitInterval) A ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.natCast_ne_top k) (measure_ne_top _ _)
  have htr := ENNReal.toReal_mono hne hle
  rwa [ENNReal.toReal_mul, ENNReal.toReal_natCast, ← measureReal_def, ← measureReal_def] at htr

private lemma dist_lt_dist_of_lt_two_mul_sub {x s b y₁ y₂ : unitInterval}
    (hsb : s ≤ b) (hxsb : (x : ℝ) < 2 * (s : ℝ) - (b : ℝ))
    (hy₁ : y₁ ≤ x) (hy₂_gt : x < y₂) (hy₂_le : y₂ ≤ b) :
    dist s y₂ < dist s y₁ := by
  have hy₁_real : (y₁ : ℝ) ≤ (x : ℝ) := hy₁
  have hs_real : (s : ℝ) ≤ (b : ℝ) := hsb
  have hy₁s : (y₁ : ℝ) < (s : ℝ) := by linarith
  have hd₁ : dist s y₁ = (s : ℝ) - (y₁ : ℝ) := by
    rw [Subtype.dist_eq, Real.dist_eq, abs_of_pos (by linarith)]
  rw [hd₁, Subtype.dist_eq, Real.dist_eq, abs_lt]
  have hy₂_gt_real : (x : ℝ) < (y₂ : ℝ) := hy₂_gt
  have hy₂_le_real : (y₂ : ℝ) ≤ (b : ℝ) := hy₂_le
  constructor <;> linarith

private lemma measure_pi_pair_eq (μ : Measure unitInterval) [IsProbabilityMeasure μ] {k : ℕ}
    {i₁ i₂ : Fin k} (hne : i₁ ≠ i₂) (B₁ B₂ : Set unitInterval) :
    (Measure.pi fun _ : Fin k ↦ μ) {y : Fin k → unitInterval | y i₁ ∈ B₁ ∧ y i₂ ∈ B₂} =
      μ B₁ * μ B₂ := by
  let S : Fin k → Set unitInterval :=
    fun i ↦ if i = i₁ then B₁ else if i = i₂ then B₂ else Set.univ
  have hset : {y : Fin k → unitInterval | y i₁ ∈ B₁ ∧ y i₂ ∈ B₂} = Set.univ.pi S := by
    ext y
    simp only [Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, true_implies]
    refine ⟨fun ⟨h1, h2⟩ i ↦ ?_, fun h ↦ ⟨?_, ?_⟩⟩
    · dsimp [S]; split_ifs with h₁ h₂
      · exact h₁ ▸ h1
      · exact h₂ ▸ h2
      · exact Set.mem_univ _
    · simpa [S] using h i₁
    · simpa [S, hne.symm] using h i₂
  rw [hset, Measure.pi_pi]
  rw [← Finset.mul_prod_erase Finset.univ (fun i ↦ μ (S i)) (Finset.mem_univ i₁)]
  have hi₂_mem : i₂ ∈ Finset.univ.erase i₁ := Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ i₂⟩
  rw [← Finset.mul_prod_erase (Finset.univ.erase i₁) (fun i ↦ μ (S i)) hi₂_mem]
  have hS1 : S i₁ = B₁ := by simp [S]
  have hS2 : S i₂ = B₂ := by simp [S, hne.symm]
  have hrest : ∏ i ∈ (Finset.univ.erase i₁).erase i₂, μ (S i) = 1 := by
    refine Finset.prod_eq_one fun i hi ↦ ?_
    have hi2 : i ≠ i₂ := (Finset.mem_erase.mp hi).1
    have hi1 : i ≠ i₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
    simp [S, hi1, hi2]
  rw [hS1, hS2, hrest, mul_one]

private lemma measureReal_pi_pair_union_le (μ : Measure unitInterval) [IsProbabilityMeasure μ]
    {k : ℕ} (hk : 1 ≤ k) (B₁ B₂ : Set unitInterval) :
    (Measure.pi fun _ : Fin k ↦ μ).real
        (⋃ (i₁ : Fin k) (i₂ ∈ Finset.univ.erase i₁),
          {y : Fin k → unitInterval | y i₁ ∈ B₁ ∧ y i₂ ∈ B₂}) ≤
      (k : ℝ) * ((k : ℝ) - 1) * (μ.real B₁ * μ.real B₂) := by
  let πμ : Measure (Fin k → unitInterval) := Measure.pi fun _ : Fin k ↦ μ
  have hle1 : πμ (⋃ (i₁ : Fin k), ⋃ i₂ ∈ Finset.univ.erase i₁,
        {y : Fin k → unitInterval | y i₁ ∈ B₁ ∧ y i₂ ∈ B₂}) ≤
      ∑ i₁ : Fin k, πμ (⋃ i₂ ∈ Finset.univ.erase i₁,
        {y : Fin k → unitInterval | y i₁ ∈ B₁ ∧ y i₂ ∈ B₂}) := by
    have huni : (⋃ (i₁ : Fin k), ⋃ i₂ ∈ Finset.univ.erase i₁,
          {y : Fin k → unitInterval | y i₁ ∈ B₁ ∧ y i₂ ∈ B₂}) =
        ⋃ i₁ ∈ Finset.univ, ⋃ i₂ ∈ Finset.univ.erase i₁,
          {y : Fin k → unitInterval | y i₁ ∈ B₁ ∧ y i₂ ∈ B₂} := by
      ext y; simp
    rw [huni]
    exact measure_biUnion_finset_le Finset.univ fun i₁ ↦
      ⋃ i₂ ∈ Finset.univ.erase i₁, {y : Fin k → unitInterval | y i₁ ∈ B₁ ∧ y i₂ ∈ B₂}
  have hle2 : ∑ i₁ : Fin k, πμ (⋃ i₂ ∈ Finset.univ.erase i₁,
        {y : Fin k → unitInterval | y i₁ ∈ B₁ ∧ y i₂ ∈ B₂}) ≤
      (k : ℝ≥0∞) * ((k - 1 : ℕ) : ℝ≥0∞) * (μ B₁ * μ B₂) := by
    calc
      ∑ i₁ : Fin k, πμ (⋃ i₂ ∈ Finset.univ.erase i₁,
          {y : Fin k → unitInterval | y i₁ ∈ B₁ ∧ y i₂ ∈ B₂})
        ≤ ∑ i₁ : Fin k, ∑ i₂ ∈ Finset.univ.erase i₁,
            πμ {y : Fin k → unitInterval | y i₁ ∈ B₁ ∧ y i₂ ∈ B₂} :=
          Finset.sum_le_sum fun i₁ _ ↦ measure_biUnion_finset_le (Finset.univ.erase i₁) _
      _ = ∑ i₁ : Fin k, ∑ _i₂ ∈ Finset.univ.erase i₁, μ B₁ * μ B₂ := by
          refine Finset.sum_congr rfl fun i₁ _ ↦ Finset.sum_congr rfl fun i₂ hi₂ ↦ ?_
          exact measure_pi_pair_eq μ (Finset.mem_erase.mp hi₂).1.symm B₁ B₂
      _ = ∑ _i₁ : Fin k, ((k - 1 : ℕ) : ℝ≥0∞) * (μ B₁ * μ B₂) := by
          refine Finset.sum_congr rfl fun i₁ _ ↦ ?_
          rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i₁), Finset.card_fin,
            nsmul_eq_mul]
      _ = (k : ℝ≥0∞) * ((k - 1 : ℕ) : ℝ≥0∞) * (μ B₁ * μ B₂) := by
          rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_assoc]
  have hne : (k : ℝ≥0∞) * ((k - 1 : ℕ) : ℝ≥0∞) * (μ B₁ * μ B₂) ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (ENNReal.natCast_ne_top _))
      (ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _))
  have htr := ENNReal.toReal_mono hne (hle1.trans hle2)
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_natCast, ENNReal.toReal_natCast, Nat.cast_sub hk, Nat.cast_one] at htr
  simpa only [← measureReal_def] using htr

private lemma measure_pi_fiber_eq (μ : Measure unitInterval) [IsProbabilityMeasure μ] {k : ℕ}
    (i₀ : Fin k) (S : Finset (Fin k)) (hS : S ⊆ Finset.univ.erase i₀)
    (A C F : Set unitInterval) :
    (Measure.pi fun _ : Fin k ↦ μ)
        {y : Fin k → unitInterval |
          y i₀ ∈ A ∧ (∀ i ∈ S, y i ∈ C) ∧ (∀ i ∈ Finset.univ.erase i₀ \ S, y i ∈ F)} =
      μ A * (μ C) ^ S.card * (μ F) ^ (k - 1 - S.card) := by
  let T : Fin k → Set unitInterval :=
    fun i ↦ if i = i₀ then A else if i ∈ S then C else F
  have hi₀S : i₀ ∉ S := fun hi₀ ↦ (Finset.mem_erase.mp (hS hi₀)).1 rfl
  have hset : {y : Fin k → unitInterval |
      y i₀ ∈ A ∧ (∀ i ∈ S, y i ∈ C) ∧ (∀ i ∈ Finset.univ.erase i₀ \ S, y i ∈ F)} =
      Set.univ.pi T := by
    ext y
    simp only [Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, true_implies]
    refine ⟨fun ⟨hA, hC, hF⟩ i ↦ ?_, fun h ↦ ⟨?_, fun i hi ↦ ?_, fun i hi ↦ ?_⟩⟩
    · dsimp [T]; split_ifs with hi₀ hiS
      · exact hi₀ ▸ hA
      · exact hC i hiS
      · exact hF i (Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hi₀, Finset.mem_univ i⟩, hiS⟩)
    · simpa [T] using h i₀
    · have hne : i ≠ i₀ := fun heq ↦ hi₀S (heq ▸ hi)
      simpa [T, hne, hi] using h i
    · have hi' := Finset.mem_sdiff.mp hi
      have hne : i ≠ i₀ := (Finset.mem_erase.mp hi'.1).1
      simpa [T, hne, hi'.2] using h i
  rw [hset, Measure.pi_pi]
  rw [← Finset.mul_prod_erase Finset.univ (fun i ↦ μ (T i)) (Finset.mem_univ i₀)]
  have hT₀ : T i₀ = A := by simp [T]
  have hprod_erase : ∏ i ∈ Finset.univ.erase i₀, μ (T i) =
      (μ C) ^ S.card * (μ F) ^ (k - 1 - S.card) := by
    rw [← Finset.prod_sdiff hS]
    have hprodC : ∏ i ∈ S, μ (T i) = (μ C) ^ S.card := by
      have hc : ∀ i ∈ S, μ (T i) = μ C := fun i hi ↦ by
        have hne : i ≠ i₀ := fun heq ↦ hi₀S (heq ▸ hi)
        simp [T, hne, hi]
      rw [Finset.prod_congr rfl hc, Finset.prod_const]
    have hprodF : ∏ i ∈ Finset.univ.erase i₀ \ S, μ (T i) = (μ F) ^ (k - 1 - S.card) := by
      have hf : ∀ i ∈ Finset.univ.erase i₀ \ S, μ (T i) = μ F := fun i hi ↦ by
        have hi' := Finset.mem_sdiff.mp hi
        have hne : i ≠ i₀ := (Finset.mem_erase.mp hi'.1).1
        simp [T, hne, hi'.2]
      rw [Finset.prod_congr rfl hf, Finset.prod_const, Finset.card_sdiff_of_subset hS,
        Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_fin]
    rw [hprodF, hprodC, mul_comm]
  rw [hT₀, hprod_erase, mul_assoc]

private lemma nearestKernel_le_measure_pi_of_step_zero (θ : ProbabilityMeasure unitInterval)
    {j k : ℕ} (hj1 : 1 ≤ j) (hjk : j ≤ k) (s : unitInterval)
    {A : Set unitInterval} (hA : MeasurableSet A)
    {U : Set (Fin k → unitInterval)} (hU : MeasurableSet U)
    (hzero : ∀ y : Fin k → unitInterval, y ∉ U → ∀ i ∈ tieGroup s y j, y i ∉ A) :
    nearestKernel θ j k s A ≤ (Measure.pi fun _ : Fin k ↦ (θ : Measure unitInterval)) U := by
  rw [nearestKernel_apply_of_le hj1 hjk s hA, ← lintegral_indicator_one hU]
  refine lintegral_mono fun y ↦ ?_
  by_cases hy : y ∈ U
  · rw [Set.indicator_of_mem hy, Pi.one_apply]
    have hsum : ∑ i ∈ tieGroup s y j, A.indicator (1 : unitInterval → ℝ≥0∞) (y i) ≤
        ((tieGroup s y j).card : ℝ≥0∞) := by
      calc
        ∑ i ∈ tieGroup s y j, A.indicator (1 : unitInterval → ℝ≥0∞) (y i)
          ≤ ∑ _i ∈ tieGroup s y j, (1 : ℝ≥0∞) :=
            Finset.sum_le_sum fun i _ ↦ Set.indicator_apply_le' (fun _ ↦ le_rfl)
              (fun _ ↦ zero_le_one)
        _ = ((tieGroup s y j).card : ℝ≥0∞) := by simp [nsmul_eq_mul]
    have hpos : ((tieGroup s y j).card : ℝ≥0∞) ≠ 0 := by
      exact_mod_cast (tieGroup_nonempty s y hj1 hjk).card_pos.ne'
    calc
      ((tieGroup s y j).card : ℝ≥0∞)⁻¹ * ∑ i ∈ tieGroup s y j, A.indicator 1 (y i)
        ≤ ((tieGroup s y j).card : ℝ≥0∞)⁻¹ * ((tieGroup s y j).card : ℝ≥0∞) := by gcongr
      _ = 1 := ENNReal.inv_mul_cancel hpos (ENNReal.natCast_ne_top _)
  · rw [Set.indicator_of_notMem hy]
    have hsum0 : ∑ i ∈ tieGroup s y j, A.indicator (1 : unitInterval → ℝ≥0∞) (y i) = 0 :=
      Finset.sum_eq_zero fun i hi ↦ Set.indicator_of_notMem (hzero y hy i hi) 1
    simp [hsum0]

end SupportAndSymmetry

section DiagonalNonExistence

private lemma not_invariant_eq_of_le_half_Icc (θ : ProbabilityMeasure unitInterval)
    [NullSingletonClass (θ : Measure unitInterval)] {k : ℕ} (hk3 : 3 ≤ k)
    (hmid : (1 / 2 : ℝ) ≤ (θ : Measure unitInterval).real
      (Set.Icc (supportMid θ) (sSup (Measure.support (θ : Measure unitInterval))))) :
    nearestStationary θ k k ≠ θ := by
  intro hinv
  let μ : Measure unitInterval := (θ : Measure unitInterval)
  let a := sInf (Measure.support μ)
  let b := sSup (Measure.support μ)
  have hab : a < b := sInf_lt_sSup_of_nullSingleton θ
  have hab_real : (a : ℝ) < (b : ℝ) := hab
  let m := supportMid θ
  have ham : a < m := Subtype.coe_lt_coe.mp (by rw [supportMid_coe θ]; linarith)
  have hmb : m < b := Subtype.coe_lt_coe.mp (by rw [supportMid_coe θ]; linarith)
  have hIoc_mid : (1 / 2 : ℝ) ≤ μ.real (Set.Ioc m b) := by
    have hset : ({m} : Set unitInterval) ∪ Set.Ioc m b = Set.Icc m b := by
      ext z
      simp only [Set.mem_union, Set.mem_singleton_iff, Set.mem_Ioc, Set.mem_Icc]
      exact ⟨fun h ↦ h.elim (fun hz ↦ ⟨hz.ge, hz ▸ hmb.le⟩) (fun ⟨h1, h2⟩ ↦ ⟨h1.le, h2⟩),
        fun ⟨h1, h2⟩ ↦ (eq_or_lt_of_le h1).elim (fun heq ↦ Or.inl heq.symm)
          (fun hlt ↦ Or.inr ⟨hlt, h2⟩)⟩
    have hdisj : Disjoint ({m} : Set unitInterval) (Set.Ioc m b) :=
      Set.disjoint_singleton_left.mpr fun hm ↦ hm.1.false
    have heq : μ.real (Set.Icc m b) = μ.real (Set.Ioc m b) := by
      rw [← hset, measureReal_union hdisj measurableSet_Ioc, measureReal_def, measure_singleton,
        ENNReal.toReal_zero, zero_add]
    exact heq ▸ hmid
  let mSeq : ℕ → unitInterval := endpointSeq hmb 2 (by omega)
  have hm_measure := tendsto_measureReal_Ioc_of_antitone μ m b
    (endpointSeq_antitone hmb 2 (by omega)) (lt_endpointSeq hmb 2 (by omega))
    (tendsto_endpointSeq hmb 2 (by omega))
  obtain ⟨N₀, hN₀⟩ := (hm_measure.eventually_const_lt
    (by linarith : (5 / 12 : ℝ) < μ.real (Set.Ioc m b))).exists
  let m' : unitInterval := mSeq N₀
  have hm_lt_m' : m < m' := lt_endpointSeq hmb 2 (by omega) N₀
  have hIoc_m' : (5 / 12 : ℝ) < μ.real (Set.Ioc m' b) := hN₀
  let xSeq : ℕ → unitInterval := endpointSeq hab 3 (by omega)
  let A : ℕ → Set unitInterval := fun n ↦ Set.Icc a (xSeq n)
  let qSeq : ℕ → ℝ := fun n ↦ μ.real (A n)
  have hq_pos : ∀ n : ℕ, 0 < qSeq n := fun n ↦ by
    have hlt := lt_endpointSeq hab 3 (by omega) n
    have hpos : 0 < μ (A n) :=
      (measure_Ico_pos_of_sInf_lt_unit θ hlt).trans_le (measure_mono Set.Ico_subset_Icc_self)
    exact ENNReal.toReal_pos hpos.ne' (measure_ne_top _ _)
  have hq_tend : Tendsto qSeq atTop (𝓝 0) := by
    have hm := tendsto_measureReal_Icc_of_antitone μ a a
      (endpointSeq_antitone hab 3 (by omega)) (fun n ↦ (lt_endpointSeq hab 3 (by omega) n).le)
      (tendsto_endpointSeq hab 3 (by omega))
    have ha0 : μ.real (Set.Icc a a) = 0 := by
      rw [Set.Icc_self, measureReal_def, measure_singleton, ENNReal.toReal_zero]
    rwa [ha0] at hm
  have ha_lt_mid' : (a : ℝ) < 2 * (m' : ℝ) - (b : ℝ) := by
    have hm_real : (m : ℝ) = ((a : ℝ) + (b : ℝ)) / 2 := supportMid_coe θ
    have hm_lt_real : (m : ℝ) < (m' : ℝ) := hm_lt_m'
    linarith
  have hEv : ∀ᶠ n in atTop, (xSeq n : ℝ) < 2 * (m' : ℝ) - (b : ℝ) :=
    (tendsto_endpointSeq hab 3 (by omega)).eventually_lt_const ha_lt_mid'
  have hbound : ∀ᶠ n in atTop,
      (1 : ℝ) ≥ μ.real (Set.Ioc m' b) * ∑ r ∈ Finset.range k, (1 - qSeq n) ^ r := by
    refine hEv.mono fun n hn ↦ ?_
    let πθ : Measure (Fin k → unitInterval) := Measure.pi fun _ : Fin k ↦ μ
    let P₁ : Set (Fin k → unitInterval) := Set.univ.pi fun _ ↦ Set.Icc a b
    let P₂ : Set (Fin k → unitInterval) := Set.univ.pi fun _ ↦ Set.Ioc (xSeq n) b
    let E : Set (Fin k → unitInterval) := P₁ \ P₂
    have hP₂_sub : P₂ ⊆ P₁ := fun y hy i hi ↦
      ⟨(lt_endpointSeq hab 3 (by omega) n).le.trans (hy i hi).1.le, (hy i hi).2⟩
    have hP₁_meas : MeasurableSet P₁ := MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc
    have hP₂_meas : MeasurableSet P₂ := MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioc
    have hE_meas : MeasurableSet E := hP₁_meas.diff hP₂_meas
    have hP₁_one : μ (Set.Icc a b) = 1 := by
      have hadd := measure_add_measure_compl (μ := μ) (s := Set.Icc a b) measurableSet_Icc
      rwa [measure_Icc_compl_support_eq_zero θ, add_zero, measure_univ] at hadd
    have hP₁_pi : πθ P₁ = 1 := by
      dsimp [P₁, πθ]
      rw [Measure.pi_pi, Finset.prod_const, hP₁_one, one_pow]
    have hIoc_real : μ.real (Set.Ioc (xSeq n) b) = 1 - qSeq n := by
      have hlt_b : xSeq n < b := endpointSeq_lt hab 3 (by omega) n
      have hgt_a : a < xSeq n := lt_endpointSeq hab 3 (by omega) n
      have hunion : Set.Icc a (xSeq n) ∪ Set.Ioc (xSeq n) b = Set.Icc a b :=
        Set.Icc_union_Ioc_eq_Icc hgt_a.le hlt_b.le
      have hdisj : Disjoint (Set.Icc a (xSeq n)) (Set.Ioc (xSeq n) b) :=
        Set.disjoint_left.mpr fun _ h1 h2 ↦ h2.1.not_ge h1.2
      have hadd := measureReal_union (μ := μ) hdisj measurableSet_Ioc
      rw [hunion, measureReal_Icc_support_eq_one θ] at hadd
      change 1 = qSeq n + μ.real (Set.Ioc (xSeq n) b) at hadd
      linarith
    have hP₂_real : πθ.real P₂ = (1 - qSeq n) ^ k := by
      rw [measureReal_def]
      change (πθ (Set.univ.pi fun _ ↦ Set.Ioc (xSeq n) b)).toReal = _
      rw [Measure.pi_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
        ENNReal.toReal_pow, ← measureReal_def, hIoc_real]
    have hE_real : πθ.real E = 1 - (1 - qSeq n) ^ k := by
      rw [measureReal_sdiff hP₂_sub hP₂_meas (measure_ne_top _ _), measureReal_def, hP₁_pi,
        ENNReal.toReal_one, hP₂_real]
    have hker_ge : ∀ s ∈ Set.Ioc m' b,
        1 - (1 - qSeq n) ^ k ≤ (nearestKernel θ k k s).real (A n) := by
      intro s hs
      have hs_gt : (m' : ℝ) < (s : ℝ) := hs.1
      have hxs : (xSeq n : ℝ) < 2 * (s : ℝ) - (b : ℝ) := by linarith
      have hstep_ge : πθ E ≤ nearestKernel θ k k s (A n) := by
        rw [nearestKernel_apply_of_le (by omega) le_rfl s measurableSet_Icc]
        calc
          πθ E = ∫⁻ _ in E, (1 : ℝ≥0∞) ∂πθ := by rw [setLIntegral_one]
          _ ≤ ∫⁻ y in E, ((tieGroup s y k).card : ℝ≥0∞)⁻¹ *
                ∑ i ∈ tieGroup s y k, (A n).indicator 1 (y i) ∂πθ := by
              refine setLIntegral_mono_ae' hE_meas (Eventually.of_forall fun y hy ↦ ?_)
              have hyP₁ : ∀ i : Fin k, y i ∈ Set.Icc a b := fun i ↦ hy.1 i (Set.mem_univ i)
              have hyNotP₂ : ∃ i₀ : Fin k, y i₀ ∉ Set.Ioc (xSeq n) b := by
                by_contra hnone
                push Not at hnone
                exact hy.2 fun i _ ↦ hnone i
              obtain ⟨i₀, hi₀_not⟩ := hyNotP₂
              have hi₀_le : y i₀ ≤ xSeq n := by
                by_contra hgt
                exact hi₀_not ⟨not_le.mp hgt, (hyP₁ i₀).2⟩
              have hall_in : ∀ i ∈ tieGroup s y k, y i ∈ A n := by
                intro i hi
                by_contra hi_not
                have hi_gt : xSeq n < y i := not_le.mp fun hle ↦ hi_not ⟨(hyP₁ i).1, hle⟩
                have hdist : dist s (y i) < dist s (y i₀) :=
                  dist_lt_dist_of_lt_two_mul_sub hs.2 hxs hi₀_le hi_gt (hyP₁ i).2
                have hsub :
                    (Finset.univ.filter fun m : Fin k ↦ dist s (y m) < dist s (y i)) ∪
                      (Finset.univ.filter fun m : Fin k ↦ dist s (y m) = dist s (y i)) ⊆
                      Finset.univ.erase i₀ := by
                  intro m hm
                  refine Finset.mem_erase.mpr ⟨fun hmi ↦ ?_, Finset.mem_univ m⟩
                  rw [hmi] at hm
                  simp only [Finset.mem_union, Finset.mem_filter] at hm
                  rcases hm with ⟨_, hlt⟩ | ⟨_, heq⟩
                  · exact hdist.not_gt hlt
                  · exact hdist.ne heq.symm
                have hdisj : Disjoint
                    (Finset.univ.filter fun m : Fin k ↦ dist s (y m) < dist s (y i))
                    (Finset.univ.filter fun m : Fin k ↦ dist s (y m) = dist s (y i)) := by
                  rw [Finset.disjoint_filter]
                  intro m _ hm1 hm2
                  exact hm1.ne hm2
                have hcard_le : closerCount s y i + tieCount s y i ≤ k - 1 := by
                  rw [closerCount_def, tieCount_def, ← Finset.card_union_of_disjoint hdisj]
                  exact (Finset.card_le_card hsub).trans
                    (by rw [Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_fin])
                have htie := (mem_tieGroup.mp hi).2
                omega
              have hsum : ∑ i ∈ tieGroup s y k,
                    (A n).indicator (1 : unitInterval → ℝ≥0∞) (y i) =
                  ((tieGroup s y k).card : ℝ≥0∞) := by
                have h1 : ∀ i ∈ tieGroup s y k,
                    (A n).indicator (1 : unitInterval → ℝ≥0∞) (y i) = 1 := fun i hi ↦
                  Set.indicator_of_mem (hall_in i hi) 1
                rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, mul_one]
              have hpos : ((tieGroup s y k).card : ℝ≥0∞) ≠ 0 := by
                exact_mod_cast (tieGroup_nonempty s y (by omega) le_rfl).card_pos.ne'
              rw [hsum, ENNReal.inv_mul_cancel hpos (ENNReal.natCast_ne_top _)]
          _ ≤ ∫⁻ y : Fin k → unitInterval, ((tieGroup s y k).card : ℝ≥0∞)⁻¹ *
                ∑ i ∈ tieGroup s y k, (A n).indicator 1 (y i) ∂πθ :=
              setLIntegral_le_lintegral _ _
      have htr := ENNReal.toReal_mono (measure_ne_top _ _) hstep_ge
      rwa [← measureReal_def, ← measureReal_def, hE_real] at htr
    have hint_eq : qSeq n = ∫ s, (nearestKernel θ k k s).real (A n) ∂μ :=
      measureReal_eq_integral_nearestKernel_of_invariant θ (by omega) le_rfl (by omega) hinv
        measurableSet_Icc
    have hint_ge_set : ∫ s in Set.Ioc m' b, (nearestKernel θ k k s).real (A n) ∂μ ≤ qSeq n := by
      rw [hint_eq]
      exact setIntegral_le_integral (integrable_nearestKernel_real θ k k measurableSet_Icc)
        (Eventually.of_forall fun _ ↦ measureReal_nonneg)
    have hconst_le : μ.real (Set.Ioc m' b) * (1 - (1 - qSeq n) ^ k) ≤
        ∫ s in Set.Ioc m' b, (nearestKernel θ k k s).real (A n) ∂μ := by
      simpa only [smul_eq_mul] using setIntegral_ge_of_const_le measurableSet_Ioc
        (measure_ne_top _ _) hker_ge
        (integrable_nearestKernel_real θ k k measurableSet_Icc).integrableOn
    have hgeom : (∑ r ∈ Finset.range k, (1 - qSeq n) ^ r) * qSeq n = 1 - (1 - qSeq n) ^ k := by
      simpa only [sub_sub_cancel] using geom_sum_mul_neg (1 - qSeq n) k
    have hmul_le : μ.real (Set.Ioc m' b) * (∑ r ∈ Finset.range k, (1 - qSeq n) ^ r) * qSeq n ≤
        1 * qSeq n := by
      calc
        μ.real (Set.Ioc m' b) * (∑ r ∈ Finset.range k, (1 - qSeq n) ^ r) * qSeq n
          = μ.real (Set.Ioc m' b) * ((∑ r ∈ Finset.range k, (1 - qSeq n) ^ r) * qSeq n) := by ring
        _ = μ.real (Set.Ioc m' b) * (1 - (1 - qSeq n) ^ k) := by rw [hgeom]
        _ ≤ qSeq n := hconst_le.trans hint_ge_set
        _ = 1 * qSeq n := (one_mul _).symm
    exact le_of_mul_le_mul_right hmul_le (hq_pos n)
  have htend_sum : Tendsto (fun n : ℕ ↦ ∑ r ∈ Finset.range k, (1 - qSeq n) ^ r) atTop
      (𝓝 (∑ _r ∈ Finset.range k, (1 : ℝ))) := by
    induction Finset.range k using Finset.induction_on with
    | empty => simp
    | @insert r s hr ih =>
      simp only [Finset.sum_insert hr]
      simpa only [sub_zero, one_pow] using
        (((tendsto_const_nhds (x := (1 : ℝ))).sub hq_tend).pow r).add ih
  have htend_lim : Tendsto (fun n : ℕ ↦ μ.real (Set.Ioc m' b) *
      ∑ r ∈ Finset.range k, (1 - qSeq n) ^ r) atTop (𝓝 (μ.real (Set.Ioc m' b) * (k : ℝ))) := by
    simpa only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] using
      tendsto_const_nhds.mul htend_sum
  have hlim_le : μ.real (Set.Ioc m' b) * (k : ℝ) ≤ 1 :=
    le_of_tendsto htend_lim (hbound.mono fun _ hn ↦ hn)
  have hk_real : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk3
  have hgt : (1 : ℝ) < μ.real (Set.Ioc m' b) * (k : ℝ) := by
    have hdiv : (1 : ℝ) / (k : ℝ) < μ.real (Set.Ioc m' b) := by
      have h13 : (1 : ℝ) / (k : ℝ) ≤ 1 / 3 := one_div_le_one_div_of_le (by norm_num) hk_real
      linarith
    exact (div_lt_iff₀ (by linarith : (0 : ℝ) < (k : ℝ))).mp hdiv
  linarith

/-- For every `k ≥ 2`, there is no non-atomic (`NullSingletonClass`) $\pi_{k,k}$-invariant
probability measure on `unitInterval`. -/
theorem no_nonatomic_invariant_unitInterval_of_eq (θ : ProbabilityMeasure unitInterval)
    [NullSingletonClass (θ : Measure unitInterval)] {k : ℕ} (hk : 2 ≤ k) :
    nearestStationary θ k k ≠ θ := by
  by_cases hk2 : k = 2
  · subst hk2
    exact (unitInterval_no_nonOmnipresent_invariant θ
      (not_isOmnipresent_of_nullSingletonClass θ)).2
  · have hk3 : 3 ≤ k := by omega
    let μ : Measure unitInterval := (θ : Measure unitInterval)
    let a := sInf (Measure.support μ)
    let b := sSup (Measure.support μ)
    let m := supportMid θ
    by_cases hmid : (1 / 2 : ℝ) ≤ μ.real (Set.Icc m b)
    · exact not_invariant_eq_of_le_half_Icc θ hk3 hmid
    · have hsum := measureReal_Icc_mid_add_Icc_mid_eq_one θ
      change μ.real (Set.Icc a m) + μ.real (Set.Icc m b) = 1 at hsum
      have hleft : (1 / 2 : ℝ) ≤ μ.real (Set.Icc a m) := by linarith
      intro hinv
      let θ' : ProbabilityMeasure unitInterval := θ.map unitInterval.symm
      have _ : NullSingletonClass (θ' : Measure unitInterval) := nullSingletonClass_map_symm θ
      have hinv' : nearestStationary θ' k k = θ' :=
        nearestStationary_map_symm θ (by omega) le_rfl hk hinv
      let b' := sSup (Measure.support (θ' : Measure unitInterval))
      let m' := supportMid θ'
      have hpre : unitInterval.symm ⁻¹' Set.Icc m' b' = Set.Icc a m := by
        ext z
        dsimp only [m', b', θ']
        rw [supportMid_map_symm θ, sSup_support_map_symm θ]
        simp only [Set.mem_preimage, Set.mem_Icc, ← Subtype.coe_le_coe, unitInterval.coe_symm_eq]
        constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith
      have hmid' : (1 / 2 : ℝ) ≤ (θ' : Measure unitInterval).real (Set.Icc m' b') := by
        rw [measureReal_def, ProbabilityMeasure.toMeasure_map,
          Measure.map_apply isometry_unitIntervalSymm.continuous.measurable measurableSet_Icc,
          hpre, ← measureReal_def]
        exact hleft
      exact not_invariant_eq_of_le_half_Icc θ' hk3 hmid' hinv'

end DiagonalNonExistence

section SubThresholdNonExistence

private lemma not_invariant_factor_of_left_le_half (θ : ProbabilityMeasure unitInterval)
    [NullSingletonClass (θ : Measure unitInterval)] {j k : ℕ} (hj1 : 1 < j) (hjk : j < k)
    (hfac : unitIntervalDensityFactor j k < 2)
    (hmid : (θ : Measure unitInterval).real
      (Set.Icc (sInf (Measure.support (θ : Measure unitInterval))) (supportMid θ)) ≤
        (1 / 2 : ℝ)) :
    nearestStationary θ j k ≠ θ := by
  intro hinv
  have hj1_le : 1 ≤ j := by omega
  have hjk_le : j ≤ k := by omega
  have hk3 : 3 ≤ k := by omega
  have hk2 : 2 ≤ k := by omega
  let M : ℝ := unitIntervalDensityFactor j k
  have hM_nn : 0 ≤ M := unitIntervalDensityFactor_nonneg hj1_le hjk_le hk2
  have hM_lt : M < 2 := hfac
  let μ : Measure unitInterval := (θ : Measure unitInterval)
  let a := sInf (Measure.support μ)
  let b := sSup (Measure.support μ)
  have hab : a < b := sInf_lt_sSup_of_nullSingleton θ
  have hab_real : (a : ℝ) < (b : ℝ) := hab
  let m := supportMid θ
  let xSeq : ℕ → unitInterval := endpointSeq hab 3 (by omega)
  let A : ℕ → Set unitInterval := fun n ↦ Set.Icc a (xSeq n)
  let qSeq : ℕ → ℝ := fun n ↦ μ.real (A n)
  have hq_pos : ∀ n : ℕ, 0 < qSeq n := fun n ↦ by
    have hlt := lt_endpointSeq hab 3 (by omega) n
    have hpos : 0 < μ (A n) :=
      (measure_Ico_pos_of_sInf_lt_unit θ hlt).trans_le (measure_mono Set.Ico_subset_Icc_self)
    exact ENNReal.toReal_pos hpos.ne' (measure_ne_top _ _)
  have hq_tend : Tendsto qSeq atTop (𝓝 0) := by
    have hm := tendsto_measureReal_Icc_of_antitone μ a a
      (endpointSeq_antitone hab 3 (by omega)) (fun n ↦ (lt_endpointSeq hab 3 (by omega) n).le)
      (tendsto_endpointSeq hab 3 (by omega))
    have ha0 : μ.real (Set.Icc a a) = 0 := by
      rw [Set.Icc_self, measureReal_def, measure_singleton, ENNReal.toReal_zero]
    rwa [ha0] at hm
  let f : ℕ → unitInterval → ℝ := fun n s ↦ (nearestKernel θ j k s).real (A n) / qSeq n
  have hf_meas : ∀ n : ℕ, Measurable (f n) := fun n ↦
    ((nearestKernel θ j k).measurable_coe measurableSet_Icc).ennreal_toReal.div_const (qSeq n)
  have hf_nonneg : ∀ n s, 0 ≤ f n s := fun n s ↦ div_nonneg measureReal_nonneg (hq_pos n).le
  have hf_le_k : ∀ n s, f n s ≤ (k : ℝ) := fun n s ↦ by
    have hle : (nearestKernel θ j k s).real (A n) ≤ (k : ℝ) * qSeq n :=
      nearestKernel_real_le_mul θ hj1_le hjk_le s measurableSet_Icc
    exact (div_le_iff₀ (hq_pos n)).mpr hle
  have hf_int : ∀ n : ℕ, ∫ s, f n s ∂μ = 1 := fun n ↦ by
    rw [integral_div,
      ← measureReal_eq_integral_nearestKernel_of_invariant θ hj1_le hjk_le hk2 hinv
        measurableSet_Icc]
    exact div_self (hq_pos n).ne'
  let B : ℕ → unitInterval → Set unitInterval := fun n s ↦
    {z : unitInterval | (s : ℝ) - (xSeq n : ℝ) ≤ dist s z ∧ dist s z ≤ (s : ℝ) - (a : ℝ)}
  let δ : ℕ → unitInterval → ℝ := fun n s ↦ μ.real (B n s)
  have hB_meas : ∀ n s, MeasurableSet (B n s) := fun n s ↦ by
    have h1 : MeasurableSet {z : unitInterval | (s : ℝ) - (xSeq n : ℝ) ≤ dist s z} :=
      (isClosed_le continuous_const (continuous_const.dist continuous_id)).measurableSet
    have h2 : MeasurableSet {z : unitInterval | dist s z ≤ (s : ℝ) - (a : ℝ)} :=
      (isClosed_le (continuous_const.dist continuous_id) continuous_const).measurableSet
    exact h1.inter h2
  have hδ_meas : ∀ n : ℕ, Measurable (δ n) := fun n ↦ by
    let U₁ : Set (unitInterval × unitInterval) :=
      {p | (p.1 : ℝ) - (xSeq n : ℝ) ≤ dist p.1 p.2}
    let U₂ : Set (unitInterval × unitInterval) :=
      {p | dist p.1 p.2 ≤ (p.1 : ℝ) - (a : ℝ)}
    let U : Set (unitInterval × unitInterval) := U₁ ∩ U₂
    have hU₁_closed : IsClosed U₁ :=
      isClosed_le ((continuous_subtype_val.comp continuous_fst).sub continuous_const)
        (continuous_fst.dist continuous_snd)
    have hU₂_closed : IsClosed U₂ :=
      isClosed_le (continuous_fst.dist continuous_snd)
        ((continuous_subtype_val.comp continuous_fst).sub continuous_const)
    have hU_closed : IsClosed U := hU₁_closed.inter hU₂_closed
    have hlin : Measurable fun s : unitInterval ↦
        ∫⁻ z : unitInterval, U.indicator (1 : unitInterval × unitInterval → ℝ≥0∞) (s, z) ∂μ :=
      (measurable_const.indicator hU_closed.measurableSet).lintegral_prod_right'
    have heq : (fun s : unitInterval ↦ μ (B n s)) = fun s : unitInterval ↦
        ∫⁻ z : unitInterval, U.indicator (1 : unitInterval × unitInterval → ℝ≥0∞) (s, z) ∂μ := by
      ext s
      rw [← lintegral_indicator_one (hB_meas n s)]
      refine lintegral_congr fun z ↦ ?_
      by_cases hz : z ∈ B n s
      · have hp : (s, z) ∈ U := hz
        simp [hz, hp]
      · have hp : (s, z) ∉ U := hz
        simp [hz, hp]
    rw [← heq] at hlin
    exact hlin.ennreal_toReal
  have hδ_tend : ∀ s ∈ Set.Ioc a m, Tendsto (fun n : ℕ ↦ δ n s) atTop (𝓝 0) := by
    intro s hs
    have has : (a : ℝ) < (s : ℝ) := hs.1
    have hanti : Antitone fun n : ℕ ↦ B n s := fun r t hrt z hz ↦ by
      have hxle : (xSeq t : ℝ) ≤ (xSeq r : ℝ) := endpointSeq_antitone hab 3 (by omega) hrt
      exact ⟨by linarith [hz.1], hz.2⟩
    have hinter_sub : (⋂ n : ℕ, B n s) ⊆
        Subtype.val ⁻¹' ({(a : ℝ), 2 * (s : ℝ) - (a : ℝ)} : Set ℝ) := by
      intro z hz
      rw [Set.mem_iInter] at hz
      have hge : (s : ℝ) - (a : ℝ) ≤ dist s z :=
        le_of_tendsto (tendsto_const_nhds.sub (tendsto_endpointSeq hab 3 (by omega)))
          (Eventually.of_forall fun n ↦ (hz n).1)
      have heq : dist s z = (s : ℝ) - (a : ℝ) := le_antisymm (hz 0).2 hge
      rw [Subtype.dist_eq, Real.dist_eq] at heq
      simp only [Set.mem_preimage, Set.mem_insert_iff, Set.mem_singleton_iff]
      rcases abs_eq (by linarith : (0 : ℝ) ≤ (s : ℝ) - (a : ℝ)) |>.mp heq with h | h
      · left; linarith
      · right; linarith
    have hfin :
        (Subtype.val ⁻¹' ({(a : ℝ), 2 * (s : ℝ) - (a : ℝ)} : Set ℝ) : Set unitInterval).Finite :=
      Set.Finite.preimage Subtype.val_injective.injOn (Set.toFinite _)
    have hnull : μ (⋂ n : ℕ, B n s) = 0 := measure_mono_null hinter_sub (hfin.measure_zero _)
    have hm : Tendsto (fun n : ℕ ↦ μ (B n s)) atTop (𝓝 (μ (⋂ n : ℕ, B n s))) :=
      tendsto_measure_iInter_atTop (fun n ↦ (hB_meas n s).nullMeasurableSet) hanti
        ⟨0, measure_ne_top _ _⟩
    rw [hnull] at hm
    simpa only [ENNReal.toReal_zero, Function.comp_def, ← measureReal_def] using
      (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hm
  have hf_right_bound : ∀ s ∈ Set.Ioc m b, ∀ᶠ n in atTop,
      f n s ≤ (k : ℝ) * ((k : ℝ) - 1) * qSeq n := by
    intro s hs
    have ha_lt_2sb : (a : ℝ) < 2 * (s : ℝ) - (b : ℝ) := by
      have hms : (m : ℝ) < (s : ℝ) := hs.1
      have hm_eq : (m : ℝ) = ((a : ℝ) + (b : ℝ)) / 2 := supportMid_coe θ
      linarith
    refine ((tendsto_endpointSeq hab 3 (by omega)).eventually_lt_const ha_lt_2sb).mono
      fun n hn ↦ ?_
    let πθ : Measure (Fin k → unitInterval) := Measure.pi fun _ : Fin k ↦ μ
    let E₁ : Set (Fin k → unitInterval) := (Set.univ.pi fun _ ↦ Set.Icc a b)ᶜ
    let P₂ : Set (Fin k → unitInterval) := ⋃ (i₁ : Fin k) (i₂ ∈ Finset.univ.erase i₁),
      {y : Fin k → unitInterval | y i₁ ∈ A n ∧ y i₂ ∈ A n}
    have hE₁_meas : MeasurableSet E₁ := (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc).compl
    have hP₂_meas : MeasurableSet P₂ :=
      MeasurableSet.iUnion fun i₁ ↦
        Finset.measurableSet_biUnion (Finset.univ.erase i₁) fun i₂ _ ↦
          (measurableSet_Icc.preimage (measurable_pi_apply i₁)).inter
            (measurableSet_Icc.preimage (measurable_pi_apply i₂))
    have hker_le : nearestKernel θ j k s (A n) ≤ πθ (E₁ ∪ P₂) := by
      refine nearestKernel_le_measure_pi_of_step_zero θ hj1_le hjk_le s measurableSet_Icc
        (hE₁_meas.union hP₂_meas) fun y hy i₀ hi₀_tie hi₀_mem ↦ ?_
      have hy_supp : ∀ i : Fin k, y i ∈ Set.Icc a b := by
        by_contra hnot
        exact hy (Or.inl fun h ↦ hnot fun i ↦ h i (Set.mem_univ i))
      have hy_not_P₂ : y ∉ P₂ := fun hp ↦ hy (Or.inr hp)
      have hother : ∀ i : Fin k, i ≠ i₀ → y i ∈ Set.Ioc (xSeq n) b := fun i hne ↦ by
        have hi_notA : y i ∉ A n := fun hiA ↦
          hy_not_P₂ (Set.mem_iUnion.mpr ⟨i₀, Set.mem_biUnion
            (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ i⟩) ⟨hi₀_mem, hiA⟩⟩)
        exact ⟨not_le.mp fun hle ↦ hi_notA ⟨(hy_supp i).1, hle⟩, (hy_supp i).2⟩
      have hcloser : Finset.univ.erase i₀ ⊆
          Finset.univ.filter (fun i : Fin k ↦ dist s (y i) < dist s (y i₀)) := by
        intro i hi
        have hne : i ≠ i₀ := (Finset.mem_erase.mp hi).1
        have hi_oc := hother i hne
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ i, ?_⟩
        exact dist_lt_dist_of_lt_two_mul_sub hs.2 hn hi₀_mem.2 hi_oc.1 hi_oc.2
      have hcard_ge : k - 1 ≤ closerCount s y i₀ := by
        rw [closerCount_def]
        calc
          k - 1 = (Finset.univ.erase i₀).card := by
              rw [Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_fin]
          _ ≤ #{i : Fin k | dist s (y i) < dist s (y i₀)} := Finset.card_le_card hcloser
      have htie_lt := (mem_tieGroup.mp hi₀_tie).1
      omega
    have hE₁_zero : πθ E₁ = 0 := null_compl_univ_pi_Icc_support θ k
    have hle_P₂ : πθ (E₁ ∪ P₂) ≤ πθ P₂ :=
      (measure_union_le E₁ P₂).trans_eq (by rw [hE₁_zero, zero_add])
    have hreal_le : (nearestKernel θ j k s).real (A n) ≤ πθ.real P₂ := by
      have htr := ENNReal.toReal_mono (measure_ne_top _ _) (hker_le.trans hle_P₂)
      rwa [← measureReal_def, ← measureReal_def] at htr
    have hP₂_bound := measureReal_pi_pair_union_le μ (by omega : 1 ≤ k) (A n) (A n)
    change πθ.real P₂ ≤ (k : ℝ) * ((k : ℝ) - 1) * (qSeq n * qSeq n) at hP₂_bound
    have hmul_le : (nearestKernel θ j k s).real (A n) ≤
        ((k : ℝ) * ((k : ℝ) - 1) * qSeq n) * qSeq n := by
      linarith [hreal_le, hP₂_bound, show (k : ℝ) * ((k : ℝ) - 1) * (qSeq n * qSeq n) =
        ((k : ℝ) * ((k : ℝ) - 1) * qSeq n) * qSeq n by ring]
    exact (div_le_iff₀ (hq_pos n)).mpr hmul_le
  have hf_left_bound : ∀ n : ℕ, ∀ s ∈ Set.Ioc a m, xSeq n < s →
      f n s ≤ M + (k : ℝ) * ((k : ℝ) - 1) * (qSeq n + δ n s) := by
    intro n s _ hxs
    let πθ : Measure (Fin k → unitInterval) := Measure.pi fun _ : Fin k ↦ μ
    let C : Set unitInterval :=
      {z : unitInterval | z ∈ Set.Ioc (xSeq n) b ∧ dist s z < (s : ℝ) - (xSeq n : ℝ)}
    let F : Set unitInterval :=
      {z : unitInterval | z ∈ Set.Ioc (xSeq n) b ∧ (s : ℝ) - (a : ℝ) < dist s z}
    have hC_meas : MeasurableSet C :=
      measurableSet_Ioc.inter (isOpen_lt (continuous_const.dist continuous_id)
        continuous_const).measurableSet
    have hF_meas : MeasurableSet F :=
      measurableSet_Ioc.inter (isOpen_lt continuous_const
        (continuous_const.dist continuous_id)).measurableSet
    let E₁ : Set (Fin k → unitInterval) := (Set.univ.pi fun _ ↦ Set.Icc a b)ᶜ
    let P₂ : Set (Fin k → unitInterval) := ⋃ (i₁ : Fin k) (i₂ ∈ Finset.univ.erase i₁),
      {y : Fin k → unitInterval | y i₁ ∈ A n ∧ y i₂ ∈ A n}
    let P_B : Set (Fin k → unitInterval) := ⋃ (i₁ : Fin k) (i₂ ∈ Finset.univ.erase i₁),
      {y : Fin k → unitInterval | y i₁ ∈ A n ∧ y i₂ ∈ B n s}
    let G_fiber : Fin k → Finset (Fin k) → Set (Fin k → unitInterval) := fun i₀ S ↦
      {y : Fin k → unitInterval |
        y i₀ ∈ A n ∧ (∀ i ∈ S, y i ∈ C) ∧ (∀ i ∈ Finset.univ.erase i₀ \ S, y i ∈ F)}
    let G : Set (Fin k → unitInterval) := ⋃ (i₀ : Fin k)
      (S ∈ (Finset.univ.erase i₀).powersetCard (j - 1)), G_fiber i₀ S
    have hE₁_meas : MeasurableSet E₁ := (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc).compl
    have hP₂_meas : MeasurableSet P₂ :=
      MeasurableSet.iUnion fun i₁ ↦
        Finset.measurableSet_biUnion (Finset.univ.erase i₁) fun i₂ _ ↦
          (measurableSet_Icc.preimage (measurable_pi_apply i₁)).inter
            (measurableSet_Icc.preimage (measurable_pi_apply i₂))
    have hP_B_meas : MeasurableSet P_B :=
      MeasurableSet.iUnion fun i₁ ↦
        Finset.measurableSet_biUnion (Finset.univ.erase i₁) fun i₂ _ ↦
          (measurableSet_Icc.preimage (measurable_pi_apply i₁)).inter
            ((hB_meas n s).preimage (measurable_pi_apply i₂))
    have hG_fiber_meas : ∀ i₀ S, MeasurableSet (G_fiber i₀ S) := fun i₀ S ↦ by
      have heq : G_fiber i₀ S =
          ((fun y : Fin k → unitInterval ↦ y i₀) ⁻¹' A n) ∩
            ((⋂ i ∈ S, (fun y : Fin k → unitInterval ↦ y i) ⁻¹' C) ∩
              (⋂ i ∈ Finset.univ.erase i₀ \ S,
                (fun y : Fin k → unitInterval ↦ y i) ⁻¹' F)) := by
        ext y; simp [G_fiber]
      rw [heq]
      refine (measurableSet_Icc.preimage (measurable_pi_apply i₀)).inter ?_
      exact (Finset.measurableSet_biInter S fun i _ ↦
          hC_meas.preimage (measurable_pi_apply i)).inter
        (Finset.measurableSet_biInter (Finset.univ.erase i₀ \ S) fun i _ ↦
          hF_meas.preimage (measurable_pi_apply i))
    have hG_meas : MeasurableSet G :=
      MeasurableSet.iUnion fun i₀ ↦
        Finset.measurableSet_biUnion ((Finset.univ.erase i₀).powersetCard (j - 1))
          fun S _ ↦ hG_fiber_meas i₀ S
    have hker_le : nearestKernel θ j k s (A n) ≤ πθ (E₁ ∪ P₂ ∪ P_B ∪ G) := by
      refine nearestKernel_le_measure_pi_of_step_zero θ hj1_le hjk_le s measurableSet_Icc
        (((hE₁_meas.union hP₂_meas).union hP_B_meas).union hG_meas)
        fun y hy i₀ hi₀_tie hi₀_mem ↦ ?_
      have hy_supp : ∀ i : Fin k, y i ∈ Set.Icc a b := by
        by_contra hnot
        exact hy (Or.inl (Or.inl (Or.inl fun h ↦ hnot fun i ↦ h i (Set.mem_univ i))))
      have hy_not_P₂ : y ∉ P₂ := fun hp ↦ hy (Or.inl (Or.inl (Or.inr hp)))
      have hy_not_PB : y ∉ P_B := fun hp ↦ hy (Or.inl (Or.inr hp))
      have hy_not_G : y ∉ G := fun hp ↦ hy (Or.inr hp)
      have hother_CF : ∀ i ∈ Finset.univ.erase i₀, y i ∈ C ∨ y i ∈ F := fun i hi ↦ by
        have hi_notA : y i ∉ A n := fun hiA ↦
          hy_not_P₂ (Set.mem_iUnion.mpr ⟨i₀, Set.mem_biUnion hi ⟨hi₀_mem, hiA⟩⟩)
        have hi_oc : y i ∈ Set.Ioc (xSeq n) b :=
          ⟨not_le.mp fun hle ↦ hi_notA ⟨(hy_supp i).1, hle⟩, (hy_supp i).2⟩
        have hi_notB : y i ∉ B n s := fun hiB ↦
          hy_not_PB (Set.mem_iUnion.mpr ⟨i₀, Set.mem_biUnion hi ⟨hi₀_mem, hiB⟩⟩)
        by_cases hlt : dist s (y i) < (s : ℝ) - (xSeq n : ℝ)
        · exact Or.inl ⟨hi_oc, hlt⟩
        · have hle1 : (s : ℝ) - (xSeq n : ℝ) ≤ dist s (y i) := not_lt.mp hlt
          have hgt : (s : ℝ) - (a : ℝ) < dist s (y i) :=
            not_le.mp fun hle2 ↦ hi_notB ⟨hle1, hle2⟩
          exact Or.inr ⟨hi_oc, hgt⟩
      have hdist_i₀ : (s : ℝ) - (xSeq n : ℝ) ≤ dist s (y i₀) ∧
          dist s (y i₀) ≤ (s : ℝ) - (a : ℝ) := by
        have h1 : (a : ℝ) ≤ (y i₀ : ℝ) := hi₀_mem.1
        have h2 : (y i₀ : ℝ) ≤ (xSeq n : ℝ) := hi₀_mem.2
        have h3 : (xSeq n : ℝ) < (s : ℝ) := hxs
        rw [Subtype.dist_eq, Real.dist_eq, abs_of_pos (by linarith)]
        constructor <;> linarith
      have htie_one : tieCount s y i₀ = 1 := by
        rw [tieCount_def, Finset.card_eq_one]
        refine ⟨i₀, ?_⟩
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        refine ⟨fun heq ↦ ?_, fun h ↦ h ▸ rfl⟩
        by_contra hne
        rcases hother_CF i (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ i⟩) with hiC | hiF
        · linarith [hiC.2, hdist_i₀.1]
        · linarith [hiF.2, hdist_i₀.2]
      let S : Finset (Fin k) := (Finset.univ.erase i₀).filter fun i ↦ y i ∈ C
      have hcloser_eq : closerCount s y i₀ = S.card := by
        rw [closerCount_def]
        congr 1
        ext i
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
        refine ⟨fun hlt ↦ ?_, fun ⟨⟨_, _⟩, hiC⟩ ↦ ?_⟩
        · have hne : i ≠ i₀ := fun heq ↦ by rw [heq] at hlt; exact lt_irrefl _ hlt
          refine ⟨⟨hne, trivial⟩, ?_⟩
          rcases hother_CF i (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ i⟩) with hiC | hiF
          · exact hiC
          · exfalso; linarith [hiF.2, hdist_i₀.2, hlt]
        · linarith [hiC.2, hdist_i₀.1]
      have htie_cond := mem_tieGroup.mp hi₀_tie
      rw [hcloser_eq, htie_one] at htie_cond
      have hScard : S.card = j - 1 := by omega
      have hS_mem : S ∈ (Finset.univ.erase i₀).powersetCard (j - 1) :=
        Finset.mem_powersetCard.mpr ⟨Finset.filter_subset _ _, hScard⟩
      have hy_F : ∀ i ∈ Finset.univ.erase i₀ \ S, y i ∈ F := fun i hi ↦ by
        have hi' := Finset.mem_sdiff.mp hi
        have hi_notC : y i ∉ C := fun hiC ↦ hi'.2 (Finset.mem_filter.mpr ⟨hi'.1, hiC⟩)
        exact (hother_CF i hi'.1).resolve_left hi_notC
      exact hy_not_G (Set.mem_iUnion.mpr ⟨i₀, Set.mem_biUnion hS_mem ⟨hi₀_mem,
        fun i hi ↦ (Finset.mem_filter.mp hi).2, hy_F⟩⟩)
    have hE₁_zero : πθ E₁ = 0 := null_compl_univ_pi_Icc_support θ k
    have hle_sum : πθ (E₁ ∪ P₂ ∪ P_B ∪ G) ≤ πθ P₂ + πθ P_B + πθ G := by
      have h1 : πθ (E₁ ∪ P₂ ∪ P_B ∪ G) ≤ πθ (E₁ ∪ P₂ ∪ P_B) + πθ G := measure_union_le _ _
      have h2 : πθ (E₁ ∪ P₂ ∪ P_B) ≤ πθ (E₁ ∪ P₂) + πθ P_B := measure_union_le _ _
      have h3 : πθ (E₁ ∪ P₂) ≤ πθ P₂ :=
        (measure_union_le E₁ P₂).trans_eq (by rw [hE₁_zero, zero_add])
      exact h1.trans (add_le_add_left (h2.trans (add_le_add_left h3 _)) _)
    have hreal_sum : (nearestKernel θ j k s).real (A n) ≤
        πθ.real P₂ + πθ.real P_B + πθ.real G := by
      have hne1 : πθ P₂ + πθ P_B + πθ G ≠ ⊤ :=
        ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr
          ⟨measure_ne_top _ _, measure_ne_top _ _⟩, measure_ne_top _ _⟩
      have htr := ENNReal.toReal_mono hne1 (hker_le.trans hle_sum)
      rw [ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _, measure_ne_top _ _⟩)
        (measure_ne_top _ _), ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)]
        at htr
      simpa only [← measureReal_def] using htr
    have hP₂_bound := measureReal_pi_pair_union_le μ (by omega : 1 ≤ k) (A n) (A n)
    have hPB_bound := measureReal_pi_pair_union_le μ (by omega : 1 ≤ k) (A n) (B n s)
    let u : ℝ := μ.real C
    let v : ℝ := μ.real F
    have hu0 : 0 ≤ u := measureReal_nonneg
    have hv0 : 0 ≤ v := measureReal_nonneg
    have hdisj_CF : Disjoint C F := Set.disjoint_left.mpr fun z hzC hzF ↦ by
      have hlt_a : (a : ℝ) < (xSeq n : ℝ) := lt_endpointSeq hab 3 (by omega) n
      linarith [hzC.2, hzF.2]
    have huv_le : u + v ≤ 1 := by
      rw [show u + v = μ.real (C ∪ F) from (measureReal_union hdisj_CF hF_meas).symm]
      exact (measureReal_mono (Set.subset_univ _)).trans_eq (by simp [μ])
    have hu1 : u ≤ 1 := by linarith
    have hv_le : v ≤ 1 - u := by linarith
    have hG_bound : πθ.real G ≤ M * qSeq n := by
      have hG_le : πθ G ≤ ∑ i₀ : Fin k, ∑ S ∈ (Finset.univ.erase i₀).powersetCard (j - 1),
          πθ (G_fiber i₀ S) := by
        have hG_eq_uni : G = ⋃ i₀ ∈ (Finset.univ : Finset (Fin k)),
            ⋃ S ∈ (Finset.univ.erase i₀).powersetCard (j - 1), G_fiber i₀ S := by
          ext y
          simp only [G, Set.mem_iUnion, exists_prop, Finset.mem_univ, true_and]
        rw [hG_eq_uni]
        exact (measure_biUnion_finset_le Finset.univ fun i₀ ↦
            ⋃ S ∈ (Finset.univ.erase i₀).powersetCard (j - 1), G_fiber i₀ S).trans
          (Finset.sum_le_sum fun i₀ _ ↦
            measure_biUnion_finset_le
              ((Finset.univ.erase i₀).powersetCard (j - 1)) (G_fiber i₀))
      have hG_eq : ∑ i₀ : Fin k, ∑ S ∈ (Finset.univ.erase i₀).powersetCard (j - 1),
            πθ (G_fiber i₀ S) =
          (k : ℝ≥0∞) * (Nat.choose (k - 1) (j - 1) : ℝ≥0∞) *
            (μ (A n) * (μ C) ^ (j - 1) * (μ F) ^ (k - j)) := by
        have hterm : ∀ i₀ : Fin k, ∀ S ∈ (Finset.univ.erase i₀).powersetCard (j - 1),
            πθ (G_fiber i₀ S) = μ (A n) * (μ C) ^ (j - 1) * (μ F) ^ (k - j) := by
          intro i₀ S hS
          obtain ⟨hS_sub, hS_card⟩ := Finset.mem_powersetCard.mp hS
          rw [measure_pi_fiber_eq μ i₀ S hS_sub (A n) C F, hS_card,
            show k - 1 - (j - 1) = k - j by omega]
        calc
          ∑ i₀ : Fin k, ∑ S ∈ (Finset.univ.erase i₀).powersetCard (j - 1), πθ (G_fiber i₀ S)
            = ∑ i₀ : Fin k, ∑ _S ∈ (Finset.univ.erase i₀).powersetCard (j - 1),
                μ (A n) * (μ C) ^ (j - 1) * (μ F) ^ (k - j) :=
              Finset.sum_congr rfl fun i₀ _ ↦ Finset.sum_congr rfl fun S hS ↦ hterm i₀ S hS
          _ = ∑ i₀ : Fin k, (Nat.choose (k - 1) (j - 1) : ℝ≥0∞) *
                (μ (A n) * (μ C) ^ (j - 1) * (μ F) ^ (k - j)) := by
              refine Finset.sum_congr rfl fun i₀ _ ↦ ?_
              rw [Finset.sum_const, Finset.card_powersetCard,
                Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_fin, nsmul_eq_mul]
          _ = (k : ℝ≥0∞) * (Nat.choose (k - 1) (j - 1) : ℝ≥0∞) *
                (μ (A n) * (μ C) ^ (j - 1) * (μ F) ^ (k - j)) := by
              rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; ring
      rw [hG_eq] at hG_le
      have hne_rhs : (k : ℝ≥0∞) * (Nat.choose (k - 1) (j - 1) : ℝ≥0∞) *
          (μ (A n) * (μ C) ^ (j - 1) * (μ F) ^ (k - j)) ≠ ⊤ :=
        ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _)
          (ENNReal.natCast_ne_top _))
          (ENNReal.mul_ne_top (ENNReal.mul_ne_top (measure_ne_top _ _)
            (ENNReal.pow_ne_top (measure_ne_top _ _)))
            (ENNReal.pow_ne_top (measure_ne_top _ _)))
      have htr := ENNReal.toReal_mono hne_rhs hG_le
      simp only [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_natCast,
        ← measureReal_def] at htr
      change πθ.real G ≤ (k : ℝ) * (Nat.choose (k - 1) (j - 1) : ℝ) *
        (qSeq n * u ^ (j - 1) * v ^ (k - j)) at htr
      have hpow_le : v ^ (k - j) ≤ (1 - u) ^ (k - j) := pow_le_pow_left₀ hv0 hv_le _
      have hext := pow_mul_one_sub_pow_le_extremal hj1_le hjk_le hk2 hu0 hu1
      have hcoef := multinomial_coef_eq_mul_choose hj1_le hjk_le
      have hM_eq : (k : ℝ) * (Nat.choose (k - 1) (j - 1) : ℝ) *
          (u ^ (j - 1) * (1 - u) ^ (k - j)) ≤ M := by
        have hnn : 0 ≤ (k : ℝ) * (Nat.choose (k - 1) (j - 1) : ℝ) := by positivity
        calc
          (k : ℝ) * (Nat.choose (k - 1) (j - 1) : ℝ) * (u ^ (j - 1) * (1 - u) ^ (k - j))
            ≤ (k : ℝ) * (Nat.choose (k - 1) (j - 1) : ℝ) *
                ((j - 1 : ℝ) ^ (j - 1) * (k - j : ℝ) ^ (k - j) / (k - 1 : ℝ) ^ (k - 1)) :=
              mul_le_mul_of_nonneg_left hext hnn
          _ = M := by
              dsimp [M]
              rw [unitIntervalDensityFactor_def, hcoef]
      have hrew : (k : ℝ) * (Nat.choose (k - 1) (j - 1) : ℝ) *
            (qSeq n * u ^ (j - 1) * v ^ (k - j)) =
          ((k : ℝ) * (Nat.choose (k - 1) (j - 1) : ℝ) *
            (u ^ (j - 1) * v ^ (k - j))) * qSeq n := by ring
      have hmono : (k : ℝ) * (Nat.choose (k - 1) (j - 1) : ℝ) *
          (u ^ (j - 1) * v ^ (k - j)) ≤ M := by
        have hnn : 0 ≤ (k : ℝ) * (Nat.choose (k - 1) (j - 1) : ℝ) := by positivity
        have hu_nn : 0 ≤ u ^ (j - 1) := pow_nonneg hu0 _
        calc
          (k : ℝ) * (Nat.choose (k - 1) (j - 1) : ℝ) * (u ^ (j - 1) * v ^ (k - j))
            ≤ (k : ℝ) * (Nat.choose (k - 1) (j - 1) : ℝ) *
                (u ^ (j - 1) * (1 - u) ^ (k - j)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpow_le hu_nn) hnn
          _ ≤ M := hM_eq
      rw [hrew] at htr
      exact htr.trans (mul_le_mul_of_nonneg_right hmono (hq_pos n).le)
    have hmul_le : (nearestKernel θ j k s).real (A n) ≤
        (M + (k : ℝ) * ((k : ℝ) - 1) * (qSeq n + δ n s)) * qSeq n := by
      change πθ.real P₂ ≤ (k : ℝ) * ((k : ℝ) - 1) * (qSeq n * qSeq n) at hP₂_bound
      change πθ.real P_B ≤ (k : ℝ) * ((k : ℝ) - 1) * (qSeq n * δ n s) at hPB_bound
      linarith [hreal_sum, hP₂_bound, hPB_bound, hG_bound,
        show (M + (k : ℝ) * ((k : ℝ) - 1) * (qSeq n + δ n s)) * qSeq n =
          (k : ℝ) * ((k : ℝ) - 1) * (qSeq n * qSeq n) +
            (k : ℝ) * ((k : ℝ) - 1) * (qSeq n * δ n s) + M * qSeq n by ring]
    exact (div_le_iff₀ (hq_pos n)).mpr hmul_le
  let h : ℕ → unitInterval → ℝ := fun n s ↦
    if s ∈ Set.Ioc a m then
      if xSeq n < s then min (k : ℝ) (M + (k : ℝ) * ((k : ℝ) - 1) * (qSeq n + δ n s)) else (k : ℝ)
    else
      f n s
  have hh_meas : ∀ n : ℕ, AEStronglyMeasurable (h n) μ := fun n ↦ by
    have hm1 : Measurable fun s ↦
        min (k : ℝ) (M + (k : ℝ) * ((k : ℝ) - 1) * (qSeq n + δ n s)) :=
      measurable_const.min
        (measurable_const.add (measurable_const.mul (measurable_const.add (hδ_meas n))))
    have hm2 : Measurable fun s ↦
        if xSeq n < s then min (k : ℝ) (M + (k : ℝ) * ((k : ℝ) - 1) * (qSeq n + δ n s))
        else (k : ℝ) :=
      hm1.ite measurableSet_Ioi measurable_const
    exact (hm2.ite measurableSet_Ioc (hf_meas n)).stronglyMeasurable.aestronglyMeasurable
  have hh_ge_f : ∀ n s, f n s ≤ h n s := fun n s ↦ by
    dsimp only [h]
    split_ifs with hs hxs
    · exact le_min (hf_le_k n s) (hf_left_bound n s hs hxs)
    · exact hf_le_k n s
    · exact le_rfl
  have hh_nonneg : ∀ n s, 0 ≤ h n s := fun n s ↦ (hf_nonneg n s).trans (hh_ge_f n s)
  have hh_le_k : ∀ n s, h n s ≤ (k : ℝ) := fun n s ↦ by
    dsimp only [h]
    split_ifs with hs hxs
    · exact min_le_left _ _
    · exact le_rfl
    · exact hf_le_k n s
  have hh_bound : ∀ n : ℕ, ∀ᵐ s ∂μ, ‖h n s‖ ≤ (k : ℝ) := fun n ↦
    Eventually.of_forall fun s ↦ by
      rw [Real.norm_of_nonneg (hh_nonneg n s)]
      exact hh_le_k n s
  let hLim : unitInterval → ℝ := (Set.Ioc a m).indicator (fun _ ↦ M)
  have hM_le_k : M ≤ (k : ℝ) := by
    have hk_real : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk3
    linarith
  have hh_tend : ∀ᵐ s ∂μ, Tendsto (fun n : ℕ ↦ h n s) atTop (𝓝 (hLim s)) := by
    have ha_null : μ {a} = 0 := measure_singleton a
    have hc_null : μ (Set.Icc a b)ᶜ = 0 := measure_Icc_compl_support_eq_zero θ
    have hae : ∀ᵐ s ∂μ, s ∈ Set.Ioc a b := by
      rw [ae_iff]
      refine measure_mono_null (fun s hs ↦ ?_) (measure_union_null ha_null hc_null)
      by_cases ha : s = a
      · left; exact ha
      · right; intro hcc
        exact hs ⟨lt_of_le_of_ne hcc.1 (Ne.symm ha), hcc.2⟩
    refine hae.mono fun s hs_ab ↦ ?_
    by_cases hsm : s ≤ m
    · have hs_am : s ∈ Set.Ioc a m := ⟨hs_ab.1, hsm⟩
      have hlim_eq : hLim s = M := Set.indicator_of_mem hs_am _
      rw [hlim_eq]
      have hev_lt : ∀ᶠ n in atTop, xSeq n < s :=
        ((tendsto_endpointSeq hab 3 (by omega)).eventually_lt_const
          (Subtype.coe_lt_coe.mpr hs_ab.1)).mono fun _ hn ↦ Subtype.coe_lt_coe.mp hn
      have hcongr : (fun n : ℕ ↦ min (k : ℝ) (M + (k : ℝ) * ((k : ℝ) - 1) * (qSeq n + δ n s)))
          =ᶠ[atTop] fun n : ℕ ↦ h n s :=
        hev_lt.mono fun n hn ↦ by simp only [h, hs_am, ↓reduceIte, hn]
      refine Tendsto.congr' hcongr ?_
      have ht_inner : Tendsto (fun n : ℕ ↦
          M + (k : ℝ) * ((k : ℝ) - 1) * (qSeq n + δ n s)) atTop (𝓝 M) := by
        simpa using tendsto_const_nhds.add
          (tendsto_const_nhds.mul (hq_tend.add (hδ_tend s hs_am)))
      simpa only [min_eq_right hM_le_k] using
        (tendsto_const_nhds (x := (k : ℝ))).min ht_inner
    · have hs_mb : s ∈ Set.Ioc m b := ⟨not_le.mp hsm, hs_ab.2⟩
      have hs_not_am : s ∉ Set.Ioc a m := fun hmem ↦ hsm hmem.2
      have hlim_eq : hLim s = 0 := Set.indicator_of_notMem hs_not_am _
      rw [hlim_eq]
      have hcongr : (fun n : ℕ ↦ f n s) =ᶠ[atTop] fun n : ℕ ↦ h n s :=
        Eventually.of_forall fun n ↦ by simp only [h, hs_not_am, ↓reduceIte]
      refine Tendsto.congr' hcongr ?_
      have hprod_tend : Tendsto (fun n : ℕ ↦ (k : ℝ) * ((k : ℝ) - 1) * qSeq n) atTop (𝓝 0) := by
        simpa using tendsto_const_nhds.mul hq_tend
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hprod_tend
        (Eventually.of_forall fun n ↦ hf_nonneg n s) (hf_right_bound s hs_mb)
  have htend_int : Tendsto (fun n : ℕ ↦ ∫ s, h n s ∂μ) atTop (𝓝 (∫ s, hLim s ∂μ)) :=
    tendsto_integral_of_dominated_convergence (fun _ ↦ (k : ℝ)) hh_meas (integrable_const _)
      hh_bound hh_tend
  have hint_ge_one : ∀ n : ℕ, 1 ≤ ∫ s, h n s ∂μ := fun n ↦ by
    have hf_intable : Integrable (f n) μ :=
      Integrable.of_mem_Icc 0 (k : ℝ) (hf_meas n).aemeasurable
        (Eventually.of_forall fun s ↦ ⟨hf_nonneg n s, hf_le_k n s⟩)
    have hh_intable : Integrable (h n) μ :=
      Integrable.of_mem_Icc 0 (k : ℝ) (hh_meas n).aemeasurable
        (Eventually.of_forall fun s ↦ ⟨hh_nonneg n s, hh_le_k n s⟩)
    calc
      (1 : ℝ) = ∫ s, f n s ∂μ := (hf_int n).symm
      _ ≤ ∫ s, h n s ∂μ := integral_mono hf_intable hh_intable (hh_ge_f n)
  have hlim_ge_one : 1 ≤ ∫ s, hLim s ∂μ :=
    le_of_tendsto_of_tendsto' tendsto_const_nhds htend_int hint_ge_one
  have hlim_val : ∫ s, hLim s ∂μ = μ.real (Set.Ioc a m) * M := by
    rw [integral_indicator measurableSet_Ioc, setIntegral_const, smul_eq_mul]
  have hIoc_le : μ.real (Set.Ioc a m) ≤ 1 / 2 :=
    (measureReal_mono Set.Ioc_subset_Icc_self).trans hmid
  have hlt_one : μ.real (Set.Ioc a m) * M < 1 := by
    calc
      μ.real (Set.Ioc a m) * M ≤ (1 / 2 : ℝ) * M := mul_le_mul_of_nonneg_right hIoc_le hM_nn
      _ < (1 / 2 : ℝ) * 2 := by linarith
      _ = 1 := by norm_num
  linarith

/-- Whenever `1 ≤ j < k`, `2 ≤ k`, and `unitIntervalDensityFactor j k ≤ 2`, there is no
non-atomic (`NullSingletonClass`) $\pi_{j,k}$-invariant probability measure on `unitInterval`. -/
theorem no_nonatomic_invariant_unitInterval_of_factor_le_two
    (θ : ProbabilityMeasure unitInterval) [NullSingletonClass (θ : Measure unitInterval)]
    {j k : ℕ} (hj1 : 1 ≤ j) (hjk : j < k) (hk : 2 ≤ k)
    (hfac : unitIntervalDensityFactor j k ≤ 2) :
    nearestStationary θ j k ≠ θ := by
  by_cases hj_eq1 : j = 1
  · subst hj_eq1
    rw [unitIntervalDensityFactor_one hk] at hfac
    have hk_le2 : k ≤ 2 := by
      have : (k : ℝ) ≤ 2 := hfac
      exact_mod_cast this
    have hk2 : k = 2 := by omega
    subst hk2
    exact (unitInterval_no_nonOmnipresent_invariant θ
      (not_isOmnipresent_of_nullSingletonClass θ)).1
  · have hj_gt1 : 1 < j := by omega
    have hlt_two : unitIntervalDensityFactor j k < 2 :=
      unitIntervalDensityFactor_lt_two_of_le_two hj_gt1 hjk hfac
    let μ : Measure unitInterval := (θ : Measure unitInterval)
    let a := sInf (Measure.support μ)
    let b := sSup (Measure.support μ)
    let m := supportMid θ
    by_cases hmid : μ.real (Set.Icc a m) ≤ (1 / 2 : ℝ)
    · exact not_invariant_factor_of_left_le_half θ hj_gt1 hjk hlt_two hmid
    · have hsum := measureReal_Icc_mid_add_Icc_mid_eq_one θ
      change μ.real (Set.Icc a m) + μ.real (Set.Icc m b) = 1 at hsum
      have hright : μ.real (Set.Icc m b) ≤ (1 / 2 : ℝ) := by linarith
      intro hinv
      let θ' : ProbabilityMeasure unitInterval := θ.map unitInterval.symm
      have _ : NullSingletonClass (θ' : Measure unitInterval) := nullSingletonClass_map_symm θ
      have hinv' : nearestStationary θ' j k = θ' :=
        nearestStationary_map_symm θ hj1 hjk.le hk hinv
      let a' := sInf (Measure.support (θ' : Measure unitInterval))
      let m' := supportMid θ'
      have hpre : unitInterval.symm ⁻¹' Set.Icc a' m' = Set.Icc m b := by
        ext z
        dsimp only [a', m', θ']
        rw [sInf_support_map_symm θ, supportMid_map_symm θ]
        simp only [Set.mem_preimage, Set.mem_Icc, ← Subtype.coe_le_coe, unitInterval.coe_symm_eq]
        constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith
      have hmid' : (θ' : Measure unitInterval).real (Set.Icc a' m') ≤ (1 / 2 : ℝ) := by
        rw [measureReal_def, ProbabilityMeasure.toMeasure_map,
          Measure.map_apply isometry_unitIntervalSymm.continuous.measurable measurableSet_Icc,
          hpre, ← measureReal_def]
        exact hright
      exact not_invariant_factor_of_left_le_half θ' hj_gt1 hjk hlt_two hmid' hinv'

end SubThresholdNonExistence

section DensityCorollaries

/-- Any Lebesgue density `f : unitInterval → ℝ≥0∞` integrating to `1` defines a probability
measure `(volume : Measure unitInterval).withDensity f`. -/
theorem isProbabilityMeasure_withDensity_unitInterval (f : unitInterval → ℝ≥0∞)
    (hf : ∫⁻ t : unitInterval, f t ∂volume = 1) :
    IsProbabilityMeasure ((volume : Measure unitInterval).withDensity f) :=
  ⟨by rw [withDensity_apply f MeasurableSet.univ, setLIntegral_univ, hf]⟩

/-- Any measure `(volume : Measure unitInterval).withDensity f` has zero mass on singletons. -/
theorem nullSingletonClass_withDensity_unitInterval (f : unitInterval → ℝ≥0∞) :
    NullSingletonClass ((volume : Measure unitInterval).withDensity f) :=
  ⟨fun x ↦ withDensity_absolutelyContinuous volume f (measure_singleton x)⟩

/-- No Lebesgue probability density on `unitInterval` is invariant under $\pi_{j,k}$ whenever
`j = k` or `unitIntervalDensityFactor j k ≤ 2` (`Section 7.3`). -/
theorem no_invariant_density_unitInterval (f : unitInterval → ℝ≥0∞)
    (hf : ∫⁻ t : unitInterval, f t ∂volume = 1) {j k : ℕ} (hj1 : 1 ≤ j) (hjk : j ≤ k)
    (hk : 2 ≤ k) (hcrit : j = k ∨ unitIntervalDensityFactor j k ≤ 2) :
    nearestStationary
        ⟨(volume : Measure unitInterval).withDensity f,
          isProbabilityMeasure_withDensity_unitInterval f hf⟩ j k ≠
      ⟨(volume : Measure unitInterval).withDensity f,
        isProbabilityMeasure_withDensity_unitInterval f hf⟩ := by
  let θ : ProbabilityMeasure unitInterval :=
    ⟨(volume : Measure unitInterval).withDensity f,
      isProbabilityMeasure_withDensity_unitInterval f hf⟩
  have _ : NullSingletonClass (θ : Measure unitInterval) :=
    nullSingletonClass_withDensity_unitInterval f
  rcases eq_or_lt_of_le hjk with rfl | hj_lt
  · exact no_nonatomic_invariant_unitInterval_of_eq θ hk
  · rcases hcrit with heq | hfac
    · omega
    · exact no_nonatomic_invariant_unitInterval_of_factor_le_two θ hj1 hj_lt hk hfac

end DensityCorollaries

end Papers.arxiv_2403_18153
