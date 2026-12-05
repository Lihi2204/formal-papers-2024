module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bohan Zhou, "Connections between Bressan's
   Mixing Conjecture, the Branched Optimal Transport and Combinatorial Optimization",
   arXiv:2403.02433, https://arxiv.org/abs/2403.02433. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Bressan's 1D Mixing Lower Bound and Monge Formulation

Formalization of Sections 2 and 3 (`Bressan.tex` and `OT.tex`) of Bohan Zhou (`arXiv:2403.02433`),
covering binary book-shifting densities on `[0, 1]`, elementary transpositions, the Monge
flow-map formulation, and Bressan's `C(κ) |log ε|` mixing lower bound under standard Lean axioms.

## Main declarations
- `IsBinaryDensity`, `densityMass`, `terminalDensity`: binary densities on `[0, 1]` and sorted
  terminal profile.
- `IsElementaryStep`, `elementaryCost`, `elementaryMap`: elementary book-shifting transposition,
  its cost `a + b`, measure preservation, density pushforward, and indicator cost identity.
- `SortingStep`, `SortingPlan`, `SortingPlan.mongeCost_eq_totalCost`: finite sorting plans and
  equality of the Monge functional with the cumulative elementary transposition cost.
- `IsKappaMixed`, `bressanLowerConstant`, `bressan_one_dim_lower_bound`,
  `monge_sorting_lower_bound`: geometric `κ`-mixing at scale `ε` and Bressan's 1D lower bound.

## Source correspondence
- `Bressan.tex` (`\label{sec: Bressan1D}`, `\eqref{eq: rho_change}`, `\eqref{eq:geomixscale2}`,
  `\label{lem: 1Dlemma}`, `\eqref{eq:bressan1d}`).
- `OT.tex` (`\label{sec: OT}`, `\eqref{eq: ele_map}`, `\eqref{eq: Bressan_cost}`,
  `\label{pb: Monge}`, `\eqref{eq: Monge}`).
-/

public section

open MeasureTheory Set

namespace Papers.arxiv_2403_02433

/-! ### Binary densities and terminal configuration -/

/-- A measurable density on `ℝ` taking values in `{0, 1}` on `[0, 1]`, representing black (`0`)
and white (`1`) books. -/
@[expose] def IsBinaryDensity (ρ : ℝ → ℝ) : Prop :=
  Measurable ρ ∧ ∀ x ∈ Set.Icc (0 : ℝ) 1, ρ x = 0 ∨ ρ x = 1

/-- Total white mass `∫ x in (0 : ℝ)..1, ρ x` of a density `ρ` on `[0, 1]`. -/
@[expose] noncomputable def densityMass (ρ : ℝ → ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..1, ρ x

theorem densityMass_def (ρ : ℝ → ℝ) : densityMass ρ = ∫ x in (0 : ℝ)..1, ρ x :=
  rfl

/-- Sorted terminal density with black books on `(0, 1 - m)` and white books on `(1 - m, 1)`. -/
@[expose] noncomputable def terminalDensity (m : ℝ) (x : ℝ) : ℝ :=
  if 1 - m < x ∧ x < 1 then 1 else 0

@[simp]
theorem terminalDensity_apply (m x : ℝ) :
    terminalDensity m x = if 1 - m < x ∧ x < 1 then 1 else 0 :=
  rfl

/-- `terminalDensity m` is a binary density for every `m : ℝ`. -/
theorem terminalDensity_isBinaryDensity (m : ℝ) : IsBinaryDensity (terminalDensity m) := by
  refine ⟨?_, fun x _ ↦ ?_⟩
  · exact Measurable.ite ((measurableSet_Ioi (a := 1 - m)).inter (measurableSet_Iio (a := 1)))
      measurable_const measurable_const
  · simp only [terminalDensity_apply]
    split_ifs <;> simp

private lemma intervalIntegral_eq_measureReal_of_ae {f : ℝ → ℝ} {S : Set ℝ} {u v : ℝ}
    (huv : u ≤ v) (hS : MeasurableSet S) (hsub : S ⊆ Set.Icc u v)
    (hae : f =ᵐ[volume.restrict (Set.Ioc u v)] Set.indicator S (fun _ ↦ (1 : ℝ))) :
    (∫ x in u..v, f x) = volume.real S := by
  rw [intervalIntegral.integral_of_le huv, integral_congr_ae hae, integral_indicator hS,
    integral_const, Measure.restrict_restrict hS]
  have hinter : S ∩ Set.Ioc u v = S \ {u} := by
    ext x
    simp only [mem_inter_iff, mem_Ioc, mem_sdiff, mem_singleton_iff]
    refine ⟨fun ⟨hx, h0, _⟩ ↦ ⟨hx, ne_of_gt h0⟩, fun ⟨hx, h0⟩ ↦ ?_⟩
    have hxIcc := hsub hx
    exact ⟨hx, lt_of_le_of_ne hxIcc.1 (Ne.symm h0), hxIcc.2⟩
  rw [hinter]
  simp only [smul_eq_mul, mul_one, measureReal_def]
  rw [Measure.restrict_apply_univ, measure_sdiff_null (measure_singleton u)]

private lemma volume_restrict_Ioc_indicator_one {S : Set ℝ} (hS : MeasurableSet S)
    (hsub : S ⊆ Set.Icc (0 : ℝ) 1) :
    (∫ x in (0 : ℝ)..1, Set.indicator S (fun _ ↦ (1 : ℝ)) x) = volume.real S :=
  intervalIntegral_eq_measureReal_of_ae zero_le_one hS hsub Filter.EventuallyEq.rfl

/-- For `0 ≤ m ≤ 1`, the white mass of `terminalDensity m` equals `m`. -/
theorem densityMass_terminalDensity {m : ℝ} (hm0 : 0 ≤ m) (hm1 : m ≤ 1) :
    densityMass (terminalDensity m) = m := by
  rw [densityMass_def]
  have hfun : terminalDensity m = Set.indicator (Set.Ioo (1 - m) 1) (fun _ ↦ (1 : ℝ)) := by
    ext x
    simp [terminalDensity_apply, Set.indicator_apply]
  have hsub : Set.Ioo (1 - m) 1 ⊆ Set.Icc (0 : ℝ) 1 := fun _ hx ↦ ⟨by linarith [hx.1], hx.2.le⟩
  rw [hfun, volume_restrict_Ioc_indicator_one measurableSet_Ioo hsub,
    measureReal_def, Real.volume_Ioo, ENNReal.toReal_ofReal (by linarith : 0 ≤ 1 - (1 - m))]
  ring

/-! ### Elementary book-shifting transposition -/

/-- `IsElementaryStep ρ ρ' y a b` holds when `ρ'` is obtained from `ρ` by transposing the white
interval `(y, y + a)` with the adjacent black interval `(y + a, y + a + b)` inside `[0, 1]`. -/
@[expose] def IsElementaryStep (ρ ρ' : ℝ → ℝ) (y a b : ℝ) : Prop :=
  0 ≤ y ∧ 0 < a ∧ 0 < b ∧ y + a + b ≤ 1 ∧
    (∀ x ∈ Set.Ioo y (y + a), ρ x = 1) ∧
    (∀ x ∈ Set.Ioo (y + a) (y + a + b), ρ x = 0) ∧
    (∀ x ∈ Set.Ioo y (y + b), ρ' x = 0) ∧
    (∀ x ∈ Set.Ioo (y + b) (y + a + b), ρ' x = 1) ∧
    (∀ x, x < y ∨ y + a + b < x → ρ' x = ρ x)

/-- Cost `a + b` of an elementary transposition of blocks of lengths `a` and `b`. -/
@[expose] def elementaryCost (a b : ℝ) : ℝ :=
  a + b

@[simp]
theorem elementaryCost_apply (a b : ℝ) : elementaryCost a b = a + b :=
  rfl

private lemma intervalIntegral_indicator_Ioo_of_subset {u v : ℝ} (hu0 : 0 ≤ u) (huv : u ≤ v)
    (hv1 : v ≤ 1) :
    (∫ x in (0 : ℝ)..1, Set.indicator (Set.Ioo u v) (fun _ ↦ (1 : ℝ)) x) = v - u := by
  rw [volume_restrict_Ioc_indicator_one measurableSet_Ioo
    (fun _ hx ↦ ⟨hu0.trans hx.1.le, hx.2.le.trans hv1⟩), measureReal_def, Real.volume_Ioo,
    ENNReal.toReal_ofReal (sub_nonneg.mpr huv)]

private lemma elementaryStep_diff_ae {ρ ρ' : ℝ → ℝ} {y a b : ℝ}
    (h : IsElementaryStep ρ ρ' y a b) :
    (fun x ↦ ρ' x - ρ x) =ᵐ[volume]
      (fun x ↦ Set.indicator (Set.Ioo (y + b) (y + a + b)) (fun _ ↦ (1 : ℝ)) x -
        Set.indicator (Set.Ioo y (y + a)) (fun _ ↦ (1 : ℝ)) x) := by
  rcases h with ⟨_, ha, hb, _, hρ1, hρ0, hρ'0, hρ'1, hout⟩
  rw [Filter.EventuallyEq, ae_iff]
  refine measure_mono_null (fun x hx ↦ ?_)
    (Set.Finite.measure_zero (by simp : ({y, y + a, y + b, y + a + b} : Set ℝ).Finite) volume)
  by_contra hnot
  simp only [mem_insert_iff, mem_singleton_iff, not_or] at hnot
  rcases hnot with ⟨hxy, hxya, hxyb, hxyab⟩
  apply hx
  by_cases hlt : x < y
  · rw [hout x (Or.inl hlt)]
    simp only [Set.indicator_apply, Set.mem_Ioo]
    split_ifs <;> grind
  push Not at hlt
  have hyx : y < x := lt_of_le_of_ne hlt (Ne.symm hxy)
  by_cases hgt : y + a + b < x
  · rw [hout x (Or.inr hgt)]
    simp only [Set.indicator_apply, Set.mem_Ioo]
    split_ifs <;> grind
  push Not at hgt
  have hxyab' : x < y + a + b := lt_of_le_of_ne hgt hxyab
  have hρx : ρ x = Set.indicator (Set.Ioo y (y + a)) (fun _ ↦ (1 : ℝ)) x := by
    rcases lt_trichotomy x (y + a) with h1 | rfl | h2
    · rw [hρ1 x ⟨hyx, h1⟩]; simp only [Set.indicator_apply, Set.mem_Ioo]; split_ifs <;> grind
    · exact absurd rfl hxya
    · rw [hρ0 x ⟨h2, hxyab'⟩]; simp only [Set.indicator_apply, Set.mem_Ioo]; split_ifs <;> grind
  have hρ'x : ρ' x = Set.indicator (Set.Ioo (y + b) (y + a + b)) (fun _ ↦ (1 : ℝ)) x := by
    rcases lt_trichotomy x (y + b) with h1 | rfl | h2
    · rw [hρ'0 x ⟨hyx, h1⟩]; simp only [Set.indicator_apply, Set.mem_Ioo]; split_ifs <;> grind
    · exact absurd rfl hxyb
    · rw [hρ'1 x ⟨h2, hxyab'⟩]; simp only [Set.indicator_apply, Set.mem_Ioo]; split_ifs <;> grind
  rw [hρ'x, hρx]

/-- Every elementary transposition preserves total white mass on `[0, 1]`. -/
theorem IsElementaryStep.densityMass_eq {ρ ρ' : ℝ → ℝ} {y a b : ℝ}
    (h : IsElementaryStep ρ ρ' y a b) :
    densityMass ρ' = densityMass ρ := by
  have hae := elementaryStep_diff_ae h
  rcases h with ⟨hy, ha, hb, hyab, _⟩
  have hint_ind1 : IntervalIntegrable
      (Set.indicator (Set.Ioo (y + b) (y + a + b)) (fun _ ↦ (1 : ℝ))) volume 0 1 :=
    (integrableOn_const (hs := by simp)).indicator measurableSet_Ioo |>.intervalIntegrable
  have hint_ind2 : IntervalIntegrable
      (Set.indicator (Set.Ioo y (y + a)) (fun _ ↦ (1 : ℝ))) volume 0 1 :=
    (integrableOn_const (hs := by simp)).indicator measurableSet_Ioo |>.intervalIntegrable
  have hint_diff : IntervalIntegrable (fun x ↦ ρ' x - ρ x) volume 0 1 :=
    (hint_ind1.sub hint_ind2).congr_ae (ae_restrict_of_ae hae.symm)
  have hzero : (∫ x in (0 : ℝ)..1, (ρ' x - ρ x)) = 0 := by
    rw [intervalIntegral.integral_congr_ae (hae.mono fun _ hx _ ↦ hx),
      intervalIntegral.integral_sub hint_ind1 hint_ind2,
      intervalIntegral_indicator_Ioo_of_subset (by linarith) (by linarith) hyab,
      intervalIntegral_indicator_Ioo_of_subset hy (by linarith) (by linarith)]
    ring
  rw [densityMass_def, densityMass_def]
  by_cases hρ : IntervalIntegrable ρ volume 0 1
  · have hρ' : IntervalIntegrable ρ' volume 0 1 := by
      have heq : ρ' = fun x ↦ ρ x + (ρ' x - ρ x) := by ext x; ring
      rw [heq]; exact hρ.add hint_diff
    linarith [intervalIntegral.integral_sub hρ' hρ]
  · have hρ' : ¬ IntervalIntegrable ρ' volume 0 1 := by
      intro hρ'; apply hρ
      have heq : ρ = fun x ↦ ρ' x - (ρ' x - ρ x) := by ext x; ring
      rw [heq]; exact hρ'.sub hint_diff
    rw [intervalIntegral.integral_undef hρ', intervalIntegral.integral_undef hρ]

/-! ### Elementary transposition flow map -/

/-- Piecewise translation flow map associated to an elementary step `(y, a, b)`. -/
@[expose] noncomputable def elementaryMap (ρ : ℝ → ℝ) (y a b : ℝ) (x : ℝ) : ℝ :=
  if y < x ∧ x < y + a ∧ ρ x = 1 then x + b
  else if y + a < x ∧ x < y + a + b ∧ ρ x = 0 then x - a
  else x

@[simp]
theorem elementaryMap_apply (ρ : ℝ → ℝ) (y a b x : ℝ) :
    elementaryMap ρ y a b x =
      if y < x ∧ x < y + a ∧ ρ x = 1 then x + b
      else if y + a < x ∧ x < y + a + b ∧ ρ x = 0 then x - a
      else x :=
  rfl

private lemma elementaryMap_eq_piecewise {ρ ρ' : ℝ → ℝ} {y a b : ℝ}
    (h : IsElementaryStep ρ ρ' y a b) (x : ℝ) :
    elementaryMap ρ y a b x =
      if y < x ∧ x < y + a then x + b
      else if y + a < x ∧ x < y + a + b then x - a
      else x := by
  rcases h with ⟨_, ha, hb, _, hρ1, hρ0, _⟩
  simp only [elementaryMap_apply]
  split_ifs <;> grind

private lemma elementaryMap_measurable {ρ ρ' : ℝ → ℝ} {y a b : ℝ}
    (h : IsElementaryStep ρ ρ' y a b) :
    Measurable (elementaryMap ρ y a b) := by
  have heq : elementaryMap ρ y a b =
      fun x ↦ if y < x ∧ x < y + a then x + b
        else if y + a < x ∧ x < y + a + b then x - a
        else x := funext (elementaryMap_eq_piecewise h)
  rw [heq]
  refine Measurable.ite ((measurableSet_Ioi (a := y)).inter (measurableSet_Iio (a := y + a)))
    (measurable_id.add measurable_const) ?_
  exact Measurable.ite
    ((measurableSet_Ioi (a := y + a)).inter (measurableSet_Iio (a := y + a + b)))
    (measurable_id.sub measurable_const) measurable_id

/-- The elementary transposition flow map preserves Lebesgue measure on `ℝ`. -/
theorem elementaryMap_measurePreserving {ρ ρ' : ℝ → ℝ} {y a b : ℝ}
    (h : IsElementaryStep ρ ρ' y a b) :
    MeasurePreserving (elementaryMap ρ y a b) volume volume := by
  have hm := elementaryMap_measurable h
  refine ⟨hm, Measure.ext fun s hs ↦ ?_⟩
  rw [Measure.map_apply hm hs]
  have hpiece := elementaryMap_eq_piecewise h
  rcases h with ⟨_, ha, hb, _⟩
  let T := elementaryMap ρ y a b
  let A1 := Set.Ioo y (y + a)
  let A2 := Set.Ioo (y + a) (y + a + b)
  let A3 := {x : ℝ | x < y ∨ y + a + b < x}
  let B1 := Set.Ioo (y + b) (y + a + b)
  let B2 := Set.Ioo y (y + b)
  have hA_null : volume (A1 ∪ A2 ∪ A3)ᶜ = 0 := by
    refine measure_mono_null (fun x hx ↦ ?_)
      (Set.Finite.measure_zero (by simp : ({y, y + a, y + a + b} : Set ℝ).Finite) volume)
    simp only [A1, A2, A3, mem_compl_iff, mem_union, mem_Ioo, mem_ofPred_eq, not_or, not_and,
      not_lt, mem_insert_iff, mem_singleton_iff] at hx ⊢
    rcases hx with ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩
    by_cases e1 : x = y; · exact Or.inl e1
    by_cases e2 : x = y + a; · exact Or.inr (Or.inl e2)
    have hgt1 : y < x := lt_of_le_of_ne h3 (Ne.symm e1)
    have hgt2 : y + a < x := lt_of_le_of_ne (h1 hgt1) (Ne.symm e2)
    exact Or.inr (Or.inr (le_antisymm h4 (h2 hgt2)))
  have hB_null : volume (B1 ∪ B2 ∪ A3)ᶜ = 0 := by
    refine measure_mono_null (fun x hx ↦ ?_)
      (Set.Finite.measure_zero (by simp : ({y, y + b, y + a + b} : Set ℝ).Finite) volume)
    simp only [B1, B2, A3, mem_compl_iff, mem_union, mem_Ioo, mem_ofPred_eq, not_or, not_and,
      not_lt, mem_insert_iff, mem_singleton_iff] at hx ⊢
    rcases hx with ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩
    by_cases e1 : x = y; · exact Or.inl e1
    by_cases e2 : x = y + b; · exact Or.inr (Or.inl e2)
    have hgt1 : y < x := lt_of_le_of_ne h3 (Ne.symm e1)
    have hgt2 : y + b < x := lt_of_le_of_ne (h2 hgt1) (Ne.symm e2)
    exact Or.inr (Or.inr (le_antisymm h4 (h1 hgt2)))
  have hA1_eq : T ⁻¹' s ∩ A1 = (fun x ↦ x + b) ⁻¹' (s ∩ B1) := by
    ext x
    simp only [T, mem_inter_iff, mem_preimage, A1, B1, mem_Ioo, hpiece x]; split_ifs <;> grind
  have hA2_eq : T ⁻¹' s ∩ A2 = (fun x ↦ x - a) ⁻¹' (s ∩ B2) := by
    ext x
    simp only [T, mem_inter_iff, mem_preimage, A2, B2, mem_Ioo, hpiece x]; split_ifs <;> grind
  have hA3_eq : T ⁻¹' s ∩ A3 = s ∩ A3 := by
    ext x
    simp only [T, mem_inter_iff, mem_preimage, A3, mem_ofPred_eq, hpiece x]; split_ifs <;> grind
  have hsplitL : T ⁻¹' s = (T ⁻¹' s ∩ A1) ∪ (T ⁻¹' s ∩ A2) ∪ (T ⁻¹' s ∩ A3) ∪
      (T ⁻¹' s \ (A1 ∪ A2 ∪ A3)) := by
    ext x; simp only [mem_union, mem_inter_iff, mem_sdiff]; tauto
  have hsplitR : s = (s ∩ B1) ∪ (s ∩ B2) ∪ (s ∩ A3) ∪ (s \ (B1 ∪ B2 ∪ A3)) := by
    ext x; simp only [mem_union, mem_inter_iff, mem_sdiff]; tauto
  have hmA : MeasurableSet (A1 ∪ A2 ∪ A3) :=
    (measurableSet_Ioo.union measurableSet_Ioo).union (measurableSet_Iio.union measurableSet_Ioi)
  have hmB : MeasurableSet (B1 ∪ B2 ∪ A3) :=
    (measurableSet_Ioo.union measurableSet_Ioo).union (measurableSet_Iio.union measurableSet_Ioi)
  have hdA12 : Disjoint (T ⁻¹' s ∩ A1) (T ⁻¹' s ∩ A2) :=
    (Set.disjoint_left.mpr fun _ h1 h2 ↦ by linarith [h1.2, h2.1]).mono
      inter_subset_right inter_subset_right
  have hdA123 : Disjoint (T ⁻¹' s ∩ A1 ∪ T ⁻¹' s ∩ A2) (T ⁻¹' s ∩ A3) := by
    rw [← inter_union_distrib_left]
    exact (Set.disjoint_left.mpr fun _ h1 h2 ↦ by
      rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> linarith [h1.1, h1.2]).mono
      inter_subset_right inter_subset_right
  have hdA4 : Disjoint (T ⁻¹' s ∩ A1 ∪ T ⁻¹' s ∩ A2 ∪ T ⁻¹' s ∩ A3)
      (T ⁻¹' s \ (A1 ∪ A2 ∪ A3)) :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦ by
      simp only [mem_union, mem_inter_iff, mem_sdiff] at h1 h2; tauto
  have hdB12 : Disjoint (s ∩ B1) (s ∩ B2) :=
    (Set.disjoint_left.mpr fun _ h1 h2 ↦ by linarith [h1.1, h2.2]).mono
      inter_subset_right inter_subset_right
  have hdB123 : Disjoint (s ∩ B1 ∪ s ∩ B2) (s ∩ A3) := by
    rw [← inter_union_distrib_left]
    exact (Set.disjoint_left.mpr fun _ h1 h2 ↦ by
      rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> linarith [h1.1, h1.2]).mono
      inter_subset_right inter_subset_right
  have hdB4 : Disjoint (s ∩ B1 ∪ s ∩ B2 ∪ s ∩ A3) (s \ (B1 ∪ B2 ∪ A3)) :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦ by
      simp only [mem_union, mem_inter_iff, mem_sdiff] at h1 h2; tauto
  have hA4_null : volume (T ⁻¹' s \ (A1 ∪ A2 ∪ A3)) = 0 :=
    measure_mono_null (fun _ hx ↦ hx.2) hA_null
  have hB4_null : volume (s \ (B1 ∪ B2 ∪ A3)) = 0 :=
    measure_mono_null (fun _ hx ↦ hx.2) hB_null
  rw [hsplitL, measure_union hdA4 ((hm hs).diff hmA),
    measure_union hdA123 ((hm hs).inter (measurableSet_Iio.union measurableSet_Ioi)),
    measure_union hdA12 ((hm hs).inter measurableSet_Ioo), hA1_eq, hA2_eq, hA3_eq, hA4_null]
  simp only [sub_eq_add_neg]
  rw [measure_preimage_add_right, measure_preimage_add_right]
  conv_rhs =>
    rw [hsplitR, measure_union hdB4 (hs.diff hmB),
      measure_union hdB123 (hs.inter (measurableSet_Iio.union measurableSet_Ioi)),
      measure_union hdB12 (hs.inter measurableSet_Ioo), hB4_null]

/-- Pushing `ρ` forward along `elementaryMap ρ y a b` recovers `ρ'` almost everywhere. -/
theorem elementaryMap_pushforward_density {ρ ρ' : ℝ → ℝ} {y a b : ℝ}
    (h : IsElementaryStep ρ ρ' y a b) :
    ρ' ∘ elementaryMap ρ y a b =ᵐ[volume] ρ := by
  have hpiece := elementaryMap_eq_piecewise h
  rcases h with ⟨_, ha, hb, _, hρ1, hρ0, hρ'0, hρ'1, hout⟩
  rw [Filter.EventuallyEq, ae_iff]
  refine measure_mono_null (fun x hx ↦ ?_)
    (Set.Finite.measure_zero (by simp : ({y, y + a, y + a + b} : Set ℝ).Finite) volume)
  by_contra hnot
  simp only [mem_insert_iff, mem_singleton_iff, not_or] at hnot
  rcases hnot with ⟨hxy, hxya, hxyab⟩
  apply hx
  simp only [Function.comp_apply, hpiece x]
  split_ifs with h1 h2
  · rw [hρ'1 (x + b) ⟨by linarith, by linarith⟩, hρ1 x h1]
  · rw [hρ'0 (x - a) ⟨by linarith, by linarith⟩, hρ0 x h2]
  · have hcases : x < y ∨ y + a + b < x := by
      by_cases hlt : x < y; · exact Or.inl hlt
      have hyx : y < x := lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hxy)
      have hya : y + a < x := lt_of_le_of_ne (by linarith [not_and.mp h1 hyx]) (Ne.symm hxya)
      exact Or.inr (lt_of_le_of_ne (by linarith [not_and.mp h2 hya]) (Ne.symm hxyab))
    exact hout x hcases

/-- The indicator integral of points moved by `elementaryMap` equals `elementaryCost a b`. -/
theorem integral_indicator_elementaryMap_ne {ρ ρ' : ℝ → ℝ} {y a b : ℝ}
    (h : IsElementaryStep ρ ρ' y a b) :
    (∫ x in (0 : ℝ)..1,
      Set.indicator {z | z ≠ elementaryMap ρ y a b z} (fun _ ↦ (1 : ℝ)) x) =
        elementaryCost a b := by
  have hpiece := elementaryMap_eq_piecewise h
  rcases h with ⟨hy, ha, hb, hyab, _⟩
  have hset : {z | z ≠ elementaryMap ρ y a b z} =
      Set.Ioo y (y + a) ∪ Set.Ioo (y + a) (y + a + b) := by
    ext z
    simp only [mem_ofPred_eq, ne_eq, hpiece z, mem_union, mem_Ioo]
    split_ifs with h1 h2
    · exact ⟨fun _ ↦ Or.inl h1, fun _ ↦ by linarith⟩
    · exact ⟨fun _ ↦ Or.inr h2, fun _ ↦ by linarith⟩
    · exact ⟨fun hz ↦ absurd rfl hz, fun hz ↦ by rcases hz with hz | hz <;> contradiction⟩
  have hsub : Set.Ioo y (y + a) ∪ Set.Ioo (y + a) (y + a + b) ⊆ Set.Icc (0 : ℝ) 1 := by
    rintro z (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> exact ⟨by linarith, by linarith⟩
  have hdisj : Disjoint (Set.Ioo y (y + a)) (Set.Ioo (y + a) (y + a + b)) :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦ by linarith [h1.2, h2.1]
  rw [hset, elementaryCost_apply,
    volume_restrict_Ioc_indicator_one (measurableSet_Ioo.union measurableSet_Ioo) hsub,
    measureReal_def, measure_union hdisj measurableSet_Ioo,
    ENNReal.toReal_add (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)
      (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top),
    Real.volume_Ioo, Real.volume_Ioo,
    ENNReal.toReal_ofReal (by linarith : 0 ≤ (y + a) - y),
    ENNReal.toReal_ofReal (by linarith : 0 ≤ (y + a + b) - (y + a))]
  ring

/-! ### Sorting plans and Monge formulation -/

/-- A single elementary book-shifting step from `ρ₀` to `ρ₁` on `(y, y + a + b)`. -/
structure SortingStep where
  /-- Initial density before the step. -/
  ρ₀ : ℝ → ℝ
  /-- Resulting density after the step. -/
  ρ₁ : ℝ → ℝ
  /-- Left endpoint of the active interval. -/
  y : ℝ
  /-- Length of the white block shifted right. -/
  a : ℝ
  /-- Length of the black block shifted left. -/
  b : ℝ
  /-- Proof that `(ρ₀, ρ₁, y, a, b)` is a valid elementary transposition. -/
  step : IsElementaryStep ρ₀ ρ₁ y a b

/-- Elementary cost `a + b` of a `SortingStep`. -/
@[expose] def SortingStep.cost (s : SortingStep) : ℝ :=
  elementaryCost s.a s.b

/-- Elementary transposition flow map of a `SortingStep`. -/
@[expose] noncomputable def SortingStep.flowMap (s : SortingStep) : ℝ → ℝ :=
  elementaryMap s.ρ₀ s.y s.a s.b

/-- Inductive validity of a chained list of elementary steps starting from `ρ`, asserting that
each intermediate density is binary and consecutive steps match endpoints. -/
@[expose] def ValidSteps : (ℝ → ℝ) → List SortingStep → Prop
  | ρ, [] => IsBinaryDensity ρ
  | ρ, s :: rest => IsBinaryDensity ρ ∧ s.ρ₀ = ρ ∧ ValidSteps s.ρ₁ rest

/-- Terminal density produced after applying a list of steps starting from `ρ`. -/
@[expose] def terminalOfSteps : (ℝ → ℝ) → List SortingStep → (ℝ → ℝ)
  | ρ, [] => ρ
  | _, s :: rest => terminalOfSteps s.ρ₁ rest

/-- A finite sequence of elementary transpositions starting from `ρ₀`, maintaining binary
densities at every intermediate stage and ending a.e. on `[0, 1]` at `terminalDensity`. -/
structure SortingPlan (ρ₀ : ℝ → ℝ) where
  /-- Ordered list of elementary transposition steps. -/
  steps : List SortingStep
  /-- Chaining and intermediate binary-density validity. -/
  valid : ValidSteps ρ₀ steps
  /-- Almost-everywhere agreement on `[0, 1]` with the sorted terminal profile. -/
  terminal_ae :
    terminalOfSteps ρ₀ steps =ᵐ[volume.restrict (Set.Icc (0 : ℝ) 1)]
      terminalDensity (densityMass ρ₀)

/-- Total elementary cost `∑ (a_i + b_i)` of a sorting plan. -/
@[expose] def SortingPlan.totalCost {ρ₀ : ℝ → ℝ} (plan : SortingPlan ρ₀) : ℝ :=
  (plan.steps.map SortingStep.cost).sum

/-- Cumulative flow map `T_k ∘ ⋯ ∘ T_1 ∘ id` after `k` steps of `plan` (clamped for `k ≥ n`). -/
@[expose] noncomputable def SortingPlan.compositeMap {ρ₀ : ℝ → ℝ} (plan : SortingPlan ρ₀) :
    ℕ → ℝ → ℝ
  | 0 => id
  | k + 1 =>
      if h : k < plan.steps.length then
        (plan.steps[k]).flowMap ∘ plan.compositeMap k
      else
        plan.compositeMap k

/-- Monge transport cost `∑_{i=0}^{n-1} ∫_0^1 1_{T^{(i)}(x) ≠ T^{(i+1)}(x)} dx`. -/
@[expose] noncomputable def SortingPlan.mongeCost {ρ₀ : ℝ → ℝ} (plan : SortingPlan ρ₀) : ℝ :=
  ∑ i ∈ Finset.range plan.steps.length,
    ∫ x in (0 : ℝ)..1,
      Set.indicator {z | plan.compositeMap i z ≠ plan.compositeMap (i + 1) z}
        (fun _ ↦ (1 : ℝ)) x

private lemma compositeMap_measurePreserving {ρ₀ : ℝ → ℝ} (plan : SortingPlan ρ₀) (k : ℕ) :
    MeasurePreserving (plan.compositeMap k) volume volume := by
  induction k with
  | zero => exact MeasurePreserving.id volume
  | succ k ih =>
      simp only [SortingPlan.compositeMap]
      split_ifs with hk
      · exact (elementaryMap_measurePreserving (plan.steps[k]).step).comp ih
      · exact ih

private lemma elementaryMap_preimage_Icc {ρ ρ' : ℝ → ℝ} {y a b : ℝ}
    (h : IsElementaryStep ρ ρ' y a b) :
    (elementaryMap ρ y a b) ⁻¹' Set.Icc (0 : ℝ) 1 = Set.Icc (0 : ℝ) 1 := by
  have hpiece := elementaryMap_eq_piecewise h
  rcases h with ⟨hy, ha, hb, hyab, _⟩
  ext x
  simp only [mem_preimage, mem_Icc, hpiece x]
  split_ifs with h1 h2
  · exact ⟨fun _ ↦ ⟨by linarith, by linarith⟩, fun _ ↦ ⟨by linarith, by linarith⟩⟩
  · exact ⟨fun _ ↦ ⟨by linarith, by linarith⟩, fun _ ↦ ⟨by linarith, by linarith⟩⟩
  · exact Iff.rfl

private lemma compositeMap_preimage_Icc {ρ₀ : ℝ → ℝ} (plan : SortingPlan ρ₀) (k : ℕ) :
    (plan.compositeMap k) ⁻¹' Set.Icc (0 : ℝ) 1 = Set.Icc (0 : ℝ) 1 := by
  induction k with
  | zero => rfl
  | succ k ih =>
      simp only [SortingPlan.compositeMap]
      split_ifs with hk
      · rw [Set.preimage_comp, SortingStep.flowMap,
          elementaryMap_preimage_Icc (plan.steps[k]).step, ih]
      · exact ih

private lemma list_sum_map_eq_sum_range {α : Type*} (l : List α) (f : α → ℝ) :
    (l.map f).sum = ∑ i ∈ Finset.range l.length, (l.map f).getD i 0 := by
  induction l with
  | nil => simp
  | cons a rest ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons, Finset.sum_range_succ']
      rw [ih, add_comm]
      rfl

/-- The Monge functional along `plan.compositeMap` equals `plan.totalCost`. -/
theorem SortingPlan.mongeCost_eq_totalCost {ρ₀ : ℝ → ℝ} (plan : SortingPlan ρ₀) :
    plan.mongeCost = plan.totalCost := by
  unfold SortingPlan.mongeCost SortingPlan.totalCost
  rw [list_sum_map_eq_sum_range]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hil : i < plan.steps.length := Finset.mem_range.mp hi
  have hget : (plan.steps.map SortingStep.cost).getD i 0 = (plan.steps[i]).cost := by
    simp [List.getD_eq_getElem?_getD, hil]
  rw [hget]
  let s := plan.steps[i]
  have hm_ne : MeasurableSet {w : ℝ | w ≠ s.flowMap w} :=
    (measurableSet_eq_fun measurable_id (elementaryMap_measurable s.step)).compl
  have hm_pre : MeasurableSet ((plan.compositeMap i) ⁻¹' {w : ℝ | w ≠ s.flowMap w}) :=
    (compositeMap_measurePreserving plan i).measurable hm_ne
  have hsub_ne : {w : ℝ | w ≠ s.flowMap w} ⊆ Set.Icc (0 : ℝ) 1 := by
    intro w hw
    have hpiece := elementaryMap_eq_piecewise s.step w
    rcases s.step with ⟨hy, ha, hb, hyab, _⟩
    simp only [mem_ofPred_eq, ne_eq, SortingStep.flowMap, hpiece] at hw
    split_ifs at hw with h1 h2
    · exact ⟨by linarith, by linarith⟩
    · exact ⟨by linarith, by linarith⟩
    · exact absurd rfl hw
  have hsub_pre : (plan.compositeMap i) ⁻¹' {w : ℝ | w ≠ s.flowMap w} ⊆ Set.Icc (0 : ℝ) 1 := by
    rw [← compositeMap_preimage_Icc plan i]
    exact Set.preimage_mono hsub_ne
  have hset : {z | plan.compositeMap i z ≠ plan.compositeMap (i + 1) z} =
      (plan.compositeMap i) ⁻¹' {w | w ≠ s.flowMap w} := by
    ext z
    simp [SortingPlan.compositeMap, hil, s]
  rw [hset, volume_restrict_Ioc_indicator_one hm_pre hsub_pre, measureReal_def,
    (compositeMap_measurePreserving plan i).measure_preimage hm_ne.nullMeasurableSet,
    ← measureReal_def, ← volume_restrict_Ioc_indicator_one hm_ne hsub_ne]
  exact integral_indicator_elementaryMap_ne s.step

/-! ### Geometric `κ`-mixing and Bressan's 1D lower bound -/

/-- A binary density `ρ₀` is geometrically `κ`-mixed at scale `ε` when every subinterval
`[y, y + ε] ⊆ [0, 1]` has white mass between `κ * ε` and `(1 - κ) * ε`. -/
@[expose] def IsKappaMixed (ρ₀ : ℝ → ℝ) (κ ε : ℝ) : Prop :=
  0 < κ ∧ κ < 1 ∧ 0 < ε ∧ ε ≤ 1 ∧
    ∀ y ∈ Set.Icc (0 : ℝ) (1 - ε),
      κ * ε ≤ (∫ x in y..(y + ε), ρ₀ x) ∧ (∫ x in y..(y + ε), ρ₀ x) ≤ (1 - κ) * ε

@[simp] theorem isKappaMixed_iff (ρ₀ : ℝ → ℝ) (κ ε : ℝ) :
    IsKappaMixed ρ₀ κ ε ↔ 0 < κ ∧ κ < 1 ∧ 0 < ε ∧ ε ≤ 1 ∧ ∀ y ∈ Set.Icc (0 : ℝ) (1 - ε),
      κ * ε ≤ (∫ x in y..(y + ε), ρ₀ x) ∧ (∫ x in y..(y + ε), ρ₀ x) ≤ (1 - κ) * ε := Iff.rfl

/-- Bressan's 1D mixing constant `κ ^ 3 / (24 * Real.log 2)`. -/
@[expose] noncomputable def bressanLowerConstant (κ : ℝ) : ℝ :=
  κ ^ 3 / (24 * Real.log 2)

theorem bressanLowerConstant_def (κ : ℝ) :
    bressanLowerConstant κ = κ ^ 3 / (24 * Real.log 2) :=
  rfl

/-- `bressanLowerConstant κ` is strictly positive whenever `0 < κ`. -/
theorem bressanLowerConstant_pos {κ : ℝ} (hκ : 0 < κ) : 0 < bressanLowerConstant κ := by
  rw [bressanLowerConstant_def]
  exact div_pos (pow_pos hκ 3) (mul_pos (by norm_num) (Real.log_pos one_lt_two))

private noncomputable def densityAt {ρ₀ : ℝ → ℝ} (plan : SortingPlan ρ₀) (k : ℕ) : ℝ → ℝ :=
  if h : k < plan.steps.length then (plan.steps[k]).ρ₀ else terminalOfSteps ρ₀ plan.steps

private lemma densityAt_of_steps : ∀ (steps : List SortingStep) (ρ₀ : ℝ → ℝ)
    (_ : ValidSteps ρ₀ steps) (k : ℕ),
    (if h : k < steps.length then (steps[k]).ρ₀ else terminalOfSteps ρ₀ steps) =
      match k, steps with
      | 0, _ => ρ₀
      | k + 1, s :: rest =>
          if h : k < rest.length then (rest[k]).ρ₀ else terminalOfSteps s.ρ₁ rest
      | _ + 1, [] => ρ₀
  | [], ρ₀, _, 0 => rfl
  | [], ρ₀, _, _ + 1 => rfl
  | s :: rest, ρ₀, hval, 0 => by simp [hval.2.1]
  | s :: rest, ρ₀, hval, k + 1 => by simp [terminalOfSteps]

private lemma densityAt_succ_of_steps : ∀ (steps : List SortingStep) (ρ₀ : ℝ → ℝ)
    (_ : ValidSteps ρ₀ steps) (k : ℕ) (hk : k < steps.length),
    (steps[k]).ρ₁ =
      (if h : k + 1 < steps.length then (steps[k + 1]).ρ₀ else terminalOfSteps ρ₀ steps)
  | [], _, _, _, hk => absurd hk (Nat.not_lt_zero _)
  | s :: rest, ρ₀, hval, 0, _ => by
      cases rest with
      | nil => simp [terminalOfSteps]
      | cons s2 rest2 => simp [hval.2.2.2.1]
  | s :: rest, ρ₀, hval, k + 1, hk => by
      have hk' : k < rest.length := Nat.lt_of_succ_lt_succ hk
      simpa [terminalOfSteps] using densityAt_succ_of_steps rest s.ρ₁ hval.2.2 k hk'

private lemma densityAt_zero {ρ₀ : ℝ → ℝ} (plan : SortingPlan ρ₀) :
    densityAt plan 0 = ρ₀ := by
  unfold densityAt
  have h := densityAt_of_steps plan.steps ρ₀ plan.valid 0
  cases hsteps : plan.steps <;> simp_all

private lemma densityAt_succ {ρ₀ : ℝ → ℝ} (plan : SortingPlan ρ₀) {k : ℕ}
    (hk : k < plan.steps.length) :
    (plan.steps[k]).ρ₁ = densityAt plan (k + 1) := by
  unfold densityAt
  exact densityAt_succ_of_steps plan.steps ρ₀ plan.valid k hk

private lemma compositeMap_pushforward_density {ρ₀ : ℝ → ℝ} (plan : SortingPlan ρ₀) (k : ℕ)
    (hk : k ≤ plan.steps.length) :
    densityAt plan k ∘ plan.compositeMap k =ᵐ[volume] ρ₀ := by
  induction k with
  | zero => rw [densityAt_zero]; rfl
  | succ k ih =>
      have hklt : k < plan.steps.length := Nat.lt_of_succ_le hk
      have hcomp_step :
          densityAt plan (k + 1) ∘ (plan.steps[k]).flowMap =ᵐ[volume] densityAt plan k := by
        rw [← densityAt_succ plan hklt]
        have hdk : densityAt plan k = (plan.steps[k]).ρ₀ := by simp [densityAt, hklt]
        rw [hdk]
        exact elementaryMap_pushforward_density (plan.steps[k]).step
      have hpre :=
        (compositeMap_measurePreserving plan k).quasiMeasurePreserving.ae_eq_comp hcomp_step
      have hmap : plan.compositeMap (k + 1) = (plan.steps[k]).flowMap ∘ plan.compositeMap k := by
        simp [SortingPlan.compositeMap, hklt]
      rw [hmap, ← Function.comp_assoc]
      exact hpre.trans (ih hklt.le)

private lemma eventually_all_finset_mem {ι : Type*} (s : Finset ι) {p : ι → ℝ → Prop}
    (hp : ∀ i ∈ s, ∀ᵐ x ∂volume, p i x) :
    ∀ᵐ x ∂volume, ∀ i ∈ s, p i x := by
  classical
  induction s using Finset.induction_on with
  | empty => exact Filter.Eventually.of_forall fun _ _ h ↦ absurd h (Finset.notMem_empty _)
  | insert a s _ ih =>
      have h1 := hp a (Finset.mem_insert_self a s)
      have h2 := ih fun i hi ↦ hp i (Finset.mem_insert_of_mem hi)
      filter_upwards [h1, h2] with x hxa hxs i hi
      rcases Finset.mem_insert.mp hi with rfl | his
      · exact hxa
      · exact hxs i his

private lemma stepEndpoints_null {ρ₀ : ℝ → ℝ} (plan : SortingPlan ρ₀) (k : ℕ) :
    ∀ᵐ x ∂volume, ∀ (i : ℕ) (hi : i < plan.steps.length),
      let s := plan.steps[i]
      plan.compositeMap k x ∉ ({s.y, s.y + s.a, s.y + s.b, s.y + s.a + s.b} : Set ℝ) := by
  have hall : ∀ i ∈ Finset.range plan.steps.length, ∀ᵐ x ∂volume,
      if h : i < plan.steps.length then
        let s := plan.steps[i]
        plan.compositeMap k x ∉ ({s.y, s.y + s.a, s.y + s.b, s.y + s.a + s.b} : Set ℝ)
      else True := by
    intro i hi
    have hil : i < plan.steps.length := Finset.mem_range.mp hi
    simp only [hil, ↓reduceDIte]
    let s := plan.steps[i]
    have hpre : volume ((plan.compositeMap k) ⁻¹'
        ({s.y, s.y + s.a, s.y + s.b, s.y + s.a + s.b} : Set ℝ)) = 0 := by
      rw [(compositeMap_measurePreserving plan k).measure_preimage
        (Set.Finite.measurableSet (by simp)).nullMeasurableSet,
        Set.Finite.measure_zero (by simp) volume]
    rw [ae_iff]
    exact measure_mono_null (fun x hx ↦ by simp only [mem_ofPred_eq, not_not] at hx; exact hx) hpre
  filter_upwards [eventually_all_finset_mem (Finset.range plan.steps.length) hall] with x hx i hi
  have hxi := hx i (Finset.mem_range.mpr hi)
  simpa only [hi, ↓reduceDIte] using hxi

private lemma compositeMap_ae_invariants {ρ₀ : ℝ → ℝ} (plan : SortingPlan ρ₀) :
    ∀ᵐ x ∂volume,
      (∀ k ≤ plan.steps.length,
        (ρ₀ x = 1 → x ≤ plan.compositeMap k x) ∧
        (ρ₀ x = 0 → plan.compositeMap k x ≤ x)) ∧
      (∀ (k : ℕ) (hk : k < plan.steps.length),
        (plan.steps[k]).ρ₀ (plan.compositeMap k x) = ρ₀ x) ∧
      (∀ k ≤ plan.steps.length, ∀ (i : ℕ) (hi : i < plan.steps.length),
        let s := plan.steps[i]
        plan.compositeMap k x ∉ ({s.y, s.y + s.a, s.y + s.b, s.y + s.a + s.b} : Set ℝ)) ∧
      (x ∈ Set.Icc (0 : ℝ) 1 →
        (ρ₀ x = 1 → 1 - densityMass ρ₀ < plan.compositeMap plan.steps.length x) ∧
        (ρ₀ x = 0 → plan.compositeMap plan.steps.length x < 1 - densityMass ρ₀)) := by
  let n := plan.steps.length
  have hdens : ∀ᵐ x ∂volume, ∀ k ∈ Finset.range (n + 1),
      densityAt plan k (plan.compositeMap k x) = ρ₀ x := by
    refine eventually_all_finset_mem (Finset.range (n + 1)) fun k hk ↦ ?_
    exact compositeMap_pushforward_density plan k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))
  have hend : ∀ᵐ x ∂volume, ∀ k ∈ Finset.range (n + 1),
      ∀ (i : ℕ) (hi : i < plan.steps.length),
        let s := plan.steps[i]
        plan.compositeMap k x ∉ ({s.y, s.y + s.a, s.y + s.b, s.y + s.a + s.b} : Set ℝ) := by
    refine eventually_all_finset_mem (Finset.range (n + 1)) fun k _ ↦ ?_
    exact stepEndpoints_null plan k
  have hterm_pull :
      terminalOfSteps ρ₀ plan.steps ∘ plan.compositeMap n =ᵐ[volume.restrict (Set.Icc (0 : ℝ) 1)]
        terminalDensity (densityMass ρ₀) ∘ plan.compositeMap n := by
    have hmp : MeasurePreserving (plan.compositeMap n)
        (volume.restrict (Set.Icc (0 : ℝ) 1)) (volume.restrict (Set.Icc (0 : ℝ) 1)) := by
      refine ⟨(compositeMap_measurePreserving plan n).measurable, Measure.ext fun s hs ↦ ?_⟩
      have hpre_inter : plan.compositeMap n ⁻¹' (s ∩ Set.Icc (0 : ℝ) 1) =
          plan.compositeMap n ⁻¹' s ∩ Set.Icc (0 : ℝ) 1 := by
        rw [Set.preimage_inter, compositeMap_preimage_Icc plan n]
      rw [Measure.map_apply (compositeMap_measurePreserving plan n).measurable hs,
        Measure.restrict_apply ((compositeMap_measurePreserving plan n).measurable hs),
        Measure.restrict_apply hs, ← hpre_inter,
        (compositeMap_measurePreserving plan n).measure_preimage
          (hs.inter measurableSet_Icc).nullMeasurableSet]
    exact hmp.quasiMeasurePreserving.ae_eq_comp plan.terminal_ae
  have hterm_bdry : volume ((plan.compositeMap n) ⁻¹'
      ({0, 1 - densityMass ρ₀, 1} : Set ℝ)) = 0 := by
    rw [(compositeMap_measurePreserving plan n).measure_preimage
      (Set.Finite.measurableSet (by simp)).nullMeasurableSet]
    exact Set.Finite.measure_zero (by simp) volume
  have hterm_ae : ∀ᵐ x ∂volume, x ∈ Set.Icc (0 : ℝ) 1 →
      terminalOfSteps ρ₀ plan.steps (plan.compositeMap n x) =
        terminalDensity (densityMass ρ₀) (plan.compositeMap n x) ∧
      plan.compositeMap n x ∉ ({0, 1 - densityMass ρ₀, 1} : Set ℝ) := by
    have h1 := ae_imp_of_ae_restrict hterm_pull
    have h2 : ∀ᵐ x ∂volume, plan.compositeMap n x ∉ ({0, 1 - densityMass ρ₀, 1} : Set ℝ) := by
      rw [ae_iff]
      refine measure_mono_null (fun x hx ↦ ?_) hterm_bdry
      simp only [mem_ofPred_eq, not_not] at hx
      exact hx
    filter_upwards [h1, h2] with x hx1 hx2 hxIcc
    exact ⟨hx1 hxIcc, hx2⟩
  filter_upwards [hdens, hend, hterm_ae] with x hdx hex htx
  have hdk_all : ∀ (k : ℕ) (hk : k < plan.steps.length),
      (plan.steps[k]).ρ₀ (plan.compositeMap k x) = ρ₀ x := by
    intro k hklt
    have h := hdx k (Finset.mem_range.mpr (Nat.lt_succ_of_lt hklt))
    simp only [densityAt, hklt, ↓reduceDIte] at h
    exact h
  refine ⟨?_, hdk_all, ?_, ?_⟩
  · intro k hk
    induction k with
    | zero => simp [SortingPlan.compositeMap]
    | succ k ih =>
        have hklt : k < n := Nat.lt_of_succ_le hk
        have hklt' : k < plan.steps.length := hklt
        rcases ih hklt.le with ⟨ih1, ih0⟩
        have hstep_map : plan.compositeMap (k + 1) x =
            (plan.steps[k]).flowMap (plan.compositeMap k x) := by
          simp [SortingPlan.compositeMap, hklt']
        have hdk := hdk_all k hklt'
        rcases (plan.steps[k]).step with ⟨_, ha, hb, _⟩
        refine ⟨fun h1 ↦ ?_, fun h0 ↦ ?_⟩
        · have hih := ih1 h1
          rw [hstep_map]; simp only [SortingStep.flowMap, elementaryMap_apply, hdk, h1]
          split_ifs <;> linarith
        · have hih := ih0 h0
          rw [hstep_map]; simp only [SortingStep.flowMap, elementaryMap_apply, hdk, h0]
          split_ifs <;> linarith
  · intro k hk i hi
    exact hex k (Finset.mem_range.mpr (Nat.lt_succ_iff.mpr hk)) i hi
  · intro hxIcc
    rcases htx hxIcc with ⟨heq, hnb⟩
    have hdn : terminalOfSteps ρ₀ plan.steps (plan.compositeMap n x) = ρ₀ x := by
      have h := hdx n (Finset.mem_range.mpr (Nat.lt_succ_self n))
      simpa [densityAt, n] using h
    have hphi_Icc : plan.compositeMap n x ∈ Set.Icc (0 : ℝ) 1 := by
      rw [← compositeMap_preimage_Icc plan n] at hxIcc
      exact hxIcc
    simp only [mem_insert_iff, mem_singleton_iff, not_or] at hnb
    refine ⟨fun h1 ↦ ?_, fun h0 ↦ ?_⟩
    · have htd : terminalDensity (densityMass ρ₀) (plan.compositeMap n x) = 1 := by
        rw [← heq, hdn, h1]
      simp only [terminalDensity_apply] at htd
      split_ifs at htd with hc
      · exact hc.1
      · norm_num at htd
    · have htd : terminalDensity (densityMass ρ₀) (plan.compositeMap n x) = 0 := by
        rw [← heq, hdn, h0]
      simp only [terminalDensity_apply] at htd
      split_ifs at htd with hc
      · norm_num at htd
      · by_contra hle
        push Not at hle
        exact hc ⟨lt_of_le_of_ne hle (Ne.symm hnb.2.1), lt_of_le_of_ne hphi_Icc.2 hnb.2.2⟩

private lemma binary_intervalIntegrable {ρ₀ : ℝ → ℝ} (hρ₀ : IsBinaryDensity ρ₀) {u v : ℝ}
    (hu0 : 0 ≤ u) (huv : u ≤ v) (hv1 : v ≤ 1) :
    IntervalIntegrable ρ₀ volume u v := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le huv]
  refine IntegrableOn.mono_set ?_ (Set.Ioc_subset_Icc_self.trans (Set.Icc_subset_Icc hu0 hv1))
  refine (integrableOn_const (hs := measure_Icc_lt_top.ne) (C := (1 : ℝ))).mono'
    hρ₀.1.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
  rcases hρ₀.2 x hx with h0 | h1
  · simp [h0]
  · simp [h1]

private lemma mixing_block_bounds {ρ₀ : ℝ → ℝ} {κ ε : ℝ} (hρ₀ : IsBinaryDensity ρ₀)
    (hmix : IsKappaMixed ρ₀ κ ε) {u : ℝ} {N : ℕ} (hu0 : 0 ≤ u) (huN : u + (N : ℝ) * ε ≤ 1) :
    κ * ((N : ℝ) * ε) ≤ (∫ x in u..(u + (N : ℝ) * ε), ρ₀ x) ∧
      κ * ((N : ℝ) * ε) ≤ (∫ x in u..(u + (N : ℝ) * ε), (1 - ρ₀ x)) := by
  rcases hmix with ⟨hκ0, hκ1, hε0, _, hblock⟩
  induction N with
  | zero => simp
  | succ N ih =>
      have huN' : u + (N : ℝ) * ε ≤ 1 := by
        have : (N : ℝ) * ε ≤ ((N + 1 : ℕ) : ℝ) * ε := by push_cast; nlinarith
        linarith
      rcases ih huN' with ⟨ih1, ih0⟩
      let mid := u + (N : ℝ) * ε
      let top := u + ((N + 1 : ℕ) : ℝ) * ε
      have htop : top = mid + ε := by simp only [top, mid]; push_cast; ring
      have hmid_mem : mid ∈ Set.Icc (0 : ℝ) (1 - ε) := by
        refine ⟨by positivity, ?_⟩
        linarith [show mid + ε ≤ 1 by rw [← htop]; exact huN]
      rcases hblock mid hmid_mem with ⟨hb1, hb0⟩
      have hint1 := binary_intervalIntegrable hρ₀ hu0 (le_add_of_nonneg_right (by positivity)) huN'
      have hint2 := binary_intervalIntegrable hρ₀ (by positivity)
        (by linarith : mid ≤ mid + ε) (by linarith [hmid_mem.2])
      have hadj : (∫ x in u..top, ρ₀ x) =
          (∫ x in u..mid, ρ₀ x) + (∫ x in mid..(mid + ε), ρ₀ x) := by
        rw [htop]; exact (intervalIntegral.integral_add_adjacent_intervals hint1 hint2).symm
      have hadj0 : (∫ x in u..top, (1 - ρ₀ x)) =
          (∫ x in u..mid, (1 - ρ₀ x)) + (∫ x in mid..(mid + ε), (1 - ρ₀ x)) := by
        rw [htop]
        exact (intervalIntegral.integral_add_adjacent_intervals
          (intervalIntegrable_const.sub hint1) (intervalIntegrable_const.sub hint2)).symm
      have hb0' : κ * ε ≤ ∫ x in mid..(mid + ε), (1 - ρ₀ x) := by
        rw [intervalIntegral.integral_sub intervalIntegrable_const hint2,
          intervalIntegral.integral_const, smul_eq_mul, mul_one]
        linarith
      have hcast : ((N + 1 : ℕ) : ℝ) * ε = (N : ℝ) * ε + ε := by push_cast; ring
      refine ⟨?_, ?_⟩
      · rw [hadj, hcast]; linarith
      · rw [hadj0, hcast]; linarith

private lemma exists_crossing_step (f g : ℕ → ℝ) (n : ℕ) (h0 : f 0 < g 0) (hn : g n < f n) :
    ∃ i ∈ Finset.range n, f i ≤ g i ∧ g (i + 1) < f (i + 1) := by
  induction n with
  | zero => linarith
  | succ n ih =>
      by_cases hmid : g n < f n
      · rcases ih hmid with ⟨i, hi, h1, h2⟩
        exact ⟨i, Finset.mem_range.mpr (Nat.lt_succ_of_lt (Finset.mem_range.mp hi)), h1, h2⟩
      · push Not at hmid
        exact ⟨n, Finset.mem_range.mpr (Nat.lt_succ_self n), hmid, hn⟩

private noncomputable def stepBlockOverlap (s : SortingStep) (B : Set ℝ) : ℝ :=
  volume.real (Set.Ioo s.y (s.y + s.a) ∩ B) *
    volume.real (Set.Ioo (s.y + s.a) (s.y + s.a + s.b) ∩ B)

private noncomputable def stepOverlapAt {ρ₀ : ℝ → ℝ} (plan : SortingPlan ρ₀) (i : ℕ)
    (B : Set ℝ) : ℝ :=
  if h : i < plan.steps.length then stepBlockOverlap (plan.steps[i]) B else 0

private noncomputable def stepScaleTerm {ρ₀ : ℝ → ℝ} (plan : SortingPlan ρ₀) (i : ℕ)
    (r : ℝ) : ℝ :=
  if h : i < plan.steps.length then
    (min (elementaryCost (plan.steps[i]).a (plan.steps[i]).b) (2 * r)) ^ 2 / (4 * r)
  else 0

private noncomputable def dyadicBlock (q : ℕ) (r : ℝ) : Set ℝ :=
  Set.Icc (2 * (q : ℝ) * r) (2 * ((q + 1 : ℕ) : ℝ) * r)

private lemma volume_inter_Ioo_ne_top (a b : ℝ) (S : Set ℝ) :
    volume (Set.Ioo a b ∩ S) ≠ ⊤ :=
  ne_top_of_le_ne_top (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)
    (measure_mono inter_subset_left)

private lemma binary_subinterval_measure_ge (P : ℝ → Prop) {g : ℝ → ℝ} {a b m : ℝ}
    (hp_meas : MeasurableSet {x | P x}) (hab : a ≤ b) (ha0 : 0 ≤ a) (hb1 : b ≤ 1)
    (hg_bin : ∀ x ∈ Set.Icc (0 : ℝ) 1, (g x = 0 ∧ ¬P x) ∨ (g x = 1 ∧ P x))
    (hm : m ≤ ∫ x in a..b, g x) :
    ENNReal.ofReal m ≤ volume (Set.Ioo a b ∩ {x | P x}) := by
  let S : Set ℝ := Set.Ioo a b ∩ {x | P x}
  have hae : g =ᵐ[volume.restrict (Set.Ioc a b)] Set.indicator S (fun _ ↦ (1 : ℝ)) := by
    rw [Filter.EventuallyEq, ae_iff, Measure.restrict_apply' measurableSet_Ioc]
    have hsub : {x | g x ≠ Set.indicator S (fun _ ↦ (1 : ℝ)) x} ∩ Set.Ioc a b ⊆
        ({a, b} : Set ℝ) := by
      intro x hx
      by_contra hnot
      simp only [mem_insert_iff, mem_singleton_iff, not_or] at hnot
      apply hx.1
      have hxIoo : x ∈ Set.Ioo a b := ⟨hx.2.1, lt_of_le_of_ne hx.2.2 hnot.2⟩
      rcases hg_bin x ⟨ha0.trans hx.2.1.le, hx.2.2.trans hb1⟩ with ⟨h0, hnP⟩ | ⟨h1, hP⟩
      · rw [h0, Set.indicator_of_notMem (fun (h : x ∈ Set.Ioo a b ∩ {x | P x}) ↦ hnP h.2)]
      · rw [h1, Set.indicator_of_mem (⟨hxIoo, hP⟩ : x ∈ Set.Ioo a b ∩ {x | P x})]
    exact measure_mono_null hsub (Set.Finite.measure_zero (by simp) volume)
  have hint := intervalIntegral_eq_measureReal_of_ae hab (measurableSet_Ioo.inter hp_meas)
    (fun _ hx ↦ ⟨hx.1.1.le, hx.1.2.le⟩) hae
  rw [← ENNReal.ofReal_toReal (volume_inter_Ioo_ne_top a b _)]
  exact ENNReal.ofReal_le_ofReal (by rw [← measureReal_def, ← hint]; exact hm)

private lemma single_block_crossing_bound {ρ₀ : ℝ → ℝ} {κ u r : ℝ} (hρ₀ : IsBinaryDensity ρ₀)
    (hκ0 : 0 < κ) (hu0 : 0 ≤ u) (hr0 : 0 < r) (hur1 : u + 2 * r ≤ 1)
    (hW_mass : κ * r ≤ ∫ x in u..(u + r), ρ₀ x)
    (hK_mass : κ * r ≤ ∫ x in (u + r)..(u + 2 * r), (1 - ρ₀ x))
    (plan : SortingPlan ρ₀) :
    (κ * r) ^ 2 ≤ ∑ i ∈ Finset.range plan.steps.length,
      stepOverlapAt plan i (Set.Icc u (u + 2 * r)) := by
  let n := plan.steps.length
  let B := Set.Icc u (u + 2 * r)
  let α (i : ℕ) : ℝ :=
    if h : i < n then
      volume.real (Set.Ioo (plan.steps[i]).y ((plan.steps[i]).y + (plan.steps[i]).a) ∩ B)
    else 0
  let β (i : ℕ) : ℝ :=
    if h : i < n then
      volume.real (Set.Ioo ((plan.steps[i]).y + (plan.steps[i]).a)
        ((plan.steps[i]).y + (plan.steps[i]).a + (plan.steps[i]).b) ∩ B)
    else 0
  have hgoal_eq : (∑ i ∈ Finset.range plan.steps.length, stepOverlapAt plan i B) =
      ∑ i ∈ Finset.range n, α i * β i := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hil : i < n := Finset.mem_range.mp hi
    simp only [stepOverlapAt, stepBlockOverlap, α, β, show i < plan.steps.length from hil, hil,
      ↓reduceDIte]
  rw [hgoal_eq]
  let Good := {x : ℝ |
    (∀ k ≤ n, (ρ₀ x = 1 → x ≤ plan.compositeMap k x) ∧
      (ρ₀ x = 0 → plan.compositeMap k x ≤ x)) ∧
    (∀ (k : ℕ) (hk : k < n), (plan.steps[k]).ρ₀ (plan.compositeMap k x) = ρ₀ x) ∧
    (∀ k ≤ n, ∀ (i : ℕ) (hi : i < n),
      let s := plan.steps[i]
      plan.compositeMap k x ∉ ({s.y, s.y + s.a, s.y + s.b, s.y + s.a + s.b} : Set ℝ)) ∧
    (x ∈ Set.Icc (0 : ℝ) 1 →
      (ρ₀ x = 1 → 1 - densityMass ρ₀ < plan.compositeMap n x) ∧
      (ρ₀ x = 0 → plan.compositeMap n x < 1 - densityMass ρ₀))}
  have hGood_ae : ∀ᵐ x ∂volume, x ∈ Good := compositeMap_ae_invariants plan
  let W0 := Set.Ioo u (u + r) ∩ {x : ℝ | ρ₀ x = 1}
  let K0 := Set.Ioo (u + r) (u + 2 * r) ∩ {y : ℝ | ρ₀ y = 0}
  let W := W0 ∩ Good
  let K := K0 ∩ Good
  have hW_vol : ENNReal.ofReal (κ * r) ≤ volume W := by
    have hae_eq : volume W = volume W0 := measure_congr (by
      filter_upwards [hGood_ae] with x hx; exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, hx⟩⟩)
    rw [hae_eq]
    exact binary_subinterval_measure_ge (fun x ↦ ρ₀ x = 1) (hρ₀.1 (measurableSet_singleton 1))
      (by linarith) hu0 (by linarith)
      (fun x hx ↦ (hρ₀.2 x hx).imp (fun h0 ↦ ⟨h0, by rw [h0]; norm_num⟩) (fun h1 ↦ ⟨h1, h1⟩))
      hW_mass
  have hK_vol : ENNReal.ofReal (κ * r) ≤ volume K := by
    have hae_eq : volume K = volume K0 := measure_congr (by
      filter_upwards [hGood_ae] with y hy; exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, hy⟩⟩)
    rw [hae_eq]
    exact binary_subinterval_measure_ge (fun y ↦ ρ₀ y = 0) (hρ₀.1 (measurableSet_singleton 0))
      (by linarith) (by linarith) hur1
      (fun y hy ↦ (hρ₀.2 y hy).symm.imp
        (fun h1 ↦ ⟨by rw [h1]; norm_num, by rw [h1]; norm_num⟩)
        (fun h0 ↦ ⟨by rw [h0]; norm_num, h0⟩))
      hK_mass
  let E (i : ℕ) : Set (ℝ × ℝ) :=
    if h : i < n then
      let s := plan.steps[i]
      ((plan.compositeMap i) ⁻¹' (Set.Ioo s.y (s.y + s.a) ∩ B)) ×ˢ
        ((plan.compositeMap i) ⁻¹' (Set.Ioo (s.y + s.a) (s.y + s.a + s.b) ∩ B))
    else ∅
  have hcover : W ×ˢ K ⊆ ⋃ i ∈ Finset.range n, E i := by
    rintro ⟨x, y⟩ ⟨⟨⟨hxIoo, hx1⟩, hxGood⟩, ⟨⟨hyIoo, hy0⟩, hyGood⟩⟩
    have hxIcc : x ∈ Set.Icc (0 : ℝ) 1 := ⟨hu0.trans hxIoo.1.le, (by linarith [hxIoo.2])⟩
    have hyIcc : y ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hyIoo.1], hyIoo.2.le.trans hur1⟩
    have h0 : plan.compositeMap 0 x < plan.compositeMap 0 y := by
      simp only [SortingPlan.compositeMap, id_eq]
      linarith [hxIoo.2, hyIoo.1]
    have hn_cross : plan.compositeMap n y < plan.compositeMap n x :=
      lt_trans ((hyGood.2.2.2 hyIcc).2 hy0) ((hxGood.2.2.2 hxIcc).1 hx1)
    rcases exists_crossing_step (fun k ↦ plan.compositeMap k x) (fun k ↦ plan.compositeMap k y)
      n h0 hn_cross with ⟨i, hi, hle, hgt⟩
    have hil : i < n := Finset.mem_range.mp hi
    let s := plan.steps[i]
    have hstep_x : plan.compositeMap (i + 1) x = s.flowMap (plan.compositeMap i x) := by
      simp [SortingPlan.compositeMap, show i < plan.steps.length from hil, s]
    have hstep_y : plan.compositeMap (i + 1) y = s.flowMap (plan.compositeMap i y) := by
      simp [SortingPlan.compositeMap, show i < plan.steps.length from hil, s]
    have hpiece := elementaryMap_eq_piecewise s.step
    rcases s.step with ⟨_, ha, hb, _, hρ1, hρ0, _⟩
    have hx_in : plan.compositeMap i x ∈ Set.Ioo s.y (s.y + s.a) := by
      by_contra hnot
      have hx_not_black : plan.compositeMap i x ∉ Set.Ioo (s.y + s.a) (s.y + s.a + s.b) := by
        intro hmem
        have h0' := hρ0 _ hmem
        have h1' := hxGood.2.1 i hil
        simp only [s] at h0'
        rw [h1', hx1] at h0'
        norm_num at h0'
      have hne := hxGood.2.2.1 i hil.le i hil
      simp only [mem_insert_iff, mem_singleton_iff, not_or] at hne
      have hout : plan.compositeMap i x < s.y ∨ s.y + s.a + s.b < plan.compositeMap i x := by
        by_cases hlt : plan.compositeMap i x < s.y; · exact Or.inl hlt
        have h1 : s.y < plan.compositeMap i x := lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hne.1)
        have h2 : s.y + s.a ≤ plan.compositeMap i x := not_lt.mp fun hlt2 ↦ hnot ⟨h1, hlt2⟩
        have h3 : s.y + s.a < plan.compositeMap i x := lt_of_le_of_ne h2 (Ne.symm hne.2.1)
        have h4 : s.y + s.a + s.b ≤ plan.compositeMap i x :=
          not_lt.mp fun hlt2 ↦ hx_not_black ⟨h3, hlt2⟩
        exact Or.inr (lt_of_le_of_ne h4 (Ne.symm hne.2.2.2))
      have hfx : plan.compositeMap (i + 1) x = plan.compositeMap i x := by
        rw [hstep_x, SortingStep.flowMap, hpiece]
        split_ifs with c1 c2
        · exact absurd c1 hnot
        · exact absurd c2 hx_not_black
        · rfl
      rw [hfx, hstep_y, SortingStep.flowMap, hpiece] at hgt
      split_ifs at hgt with c1 c2
      · rcases hout with hlt | hgt_b <;> linarith
      · rcases hout with hlt | hgt_b <;> linarith
      · linarith
    have hy_in : plan.compositeMap i y ∈ Set.Ioo (s.y + s.a) (s.y + s.a + s.b) := by
      by_contra hnot
      have hy_not_white : plan.compositeMap i y ∉ Set.Ioo s.y (s.y + s.a) := by
        intro hmem
        have h1' := hρ1 _ hmem
        have h0' := hyGood.2.1 i hil
        simp only [s] at h1'
        rw [h0', hy0] at h1'
        norm_num at h1'
      have hne := hyGood.2.2.1 i hil.le i hil
      simp only [mem_insert_iff, mem_singleton_iff, not_or] at hne
      have hout : plan.compositeMap i y < s.y ∨ s.y + s.a + s.b < plan.compositeMap i y := by
        by_cases hlt : plan.compositeMap i y < s.y; · exact Or.inl hlt
        have h1 : s.y < plan.compositeMap i y := lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hne.1)
        have h2 : s.y + s.a ≤ plan.compositeMap i y :=
          not_lt.mp fun hlt2 ↦ hy_not_white ⟨h1, hlt2⟩
        have h3 : s.y + s.a < plan.compositeMap i y := lt_of_le_of_ne h2 (Ne.symm hne.2.1)
        have h4 : s.y + s.a + s.b ≤ plan.compositeMap i y := not_lt.mp fun hlt2 ↦ hnot ⟨h3, hlt2⟩
        exact Or.inr (lt_of_le_of_ne h4 (Ne.symm hne.2.2.2))
      have hfy : plan.compositeMap (i + 1) y = plan.compositeMap i y := by
        rw [hstep_y, SortingStep.flowMap, hpiece]
        split_ifs with c1 c2
        · exact absurd c1 hy_not_white
        · exact absurd c2 hnot
        · rfl
      rw [hfy, hstep_x, SortingStep.flowMap, hpiece] at hgt
      split_ifs at hgt with c1 c2
      · rcases hout with hlt | hgt_b <;> linarith
      · rcases hout with hlt | hgt_b <;> linarith
      · linarith
    have hxB : plan.compositeMap i x ∈ B :=
      ⟨le_trans hxIoo.1.le ((hxGood.1 i hil.le).1 hx1),
       le_trans (le_trans hle ((hyGood.1 i hil.le).2 hy0)) hyIoo.2.le⟩
    have hyB : plan.compositeMap i y ∈ B :=
      ⟨le_trans (le_trans hxIoo.1.le ((hxGood.1 i hil.le).1 hx1)) hle,
       le_trans ((hyGood.1 i hil.le).2 hy0) hyIoo.2.le⟩
    refine Set.mem_biUnion (Finset.mem_coe.mpr hi) ?_
    simp only [E, hil, ↓reduceDIte]
    exact ⟨⟨hx_in, hxB⟩, ⟨hy_in, hyB⟩⟩
  have hprod : ENNReal.ofReal ((κ * r) ^ 2) ≤ (volume.prod volume) (W ×ˢ K) := by
    rw [Measure.prod_prod, sq, ENNReal.ofReal_mul (by positivity)]
    exact mul_le_mul' hW_vol hK_vol
  have hsum_le : (volume.prod volume) (W ×ˢ K) ≤
      ∑ i ∈ Finset.range n, ENNReal.ofReal (α i) * ENNReal.ofReal (β i) := by
    refine le_trans (measure_mono hcover) (le_trans (measure_biUnion_finset_le _ _) ?_)
    refine Finset.sum_le_sum fun i hi ↦ ?_
    have hil : i < n := Finset.mem_range.mp hi
    let s := plan.steps[i]
    have hm1 : MeasurableSet (Set.Ioo s.y (s.y + s.a) ∩ B) :=
      measurableSet_Ioo.inter measurableSet_Icc
    have hm2 : MeasurableSet (Set.Ioo (s.y + s.a) (s.y + s.a + s.b) ∩ B) :=
      measurableSet_Ioo.inter measurableSet_Icc
    have hp1 := (compositeMap_measurePreserving plan i).measure_preimage hm1.nullMeasurableSet
    have hp2 := (compositeMap_measurePreserving plan i).measure_preimage hm2.nullMeasurableSet
    simp only [E, α, β, hil, ↓reduceDIte, Measure.prod_prod]
    rw [hp1, hp2, measureReal_def, measureReal_def,
      ENNReal.ofReal_toReal (volume_inter_Ioo_ne_top _ _ _),
      ENNReal.ofReal_toReal (volume_inter_Ioo_ne_top _ _ _)]
  have hfin : (∑ i ∈ Finset.range n, ENNReal.ofReal (α i) * ENNReal.ofReal (β i)) ≠ ⊤ := by
    rw [ENNReal.sum_ne_top]
    intro _ _
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  have hreal := ENNReal.toReal_mono hfin (le_trans hprod hsum_le)
  rw [ENNReal.toReal_ofReal (sq_nonneg _), ENNReal.toReal_sum] at hreal
  · refine le_trans hreal (Finset.sum_le_sum fun i _ ↦ ?_)
    have hα0 : 0 ≤ α i := by
      simp only [α]; split_ifs <;> first | exact measureReal_nonneg | exact le_rfl
    have hβ0 : 0 ≤ β i := by
      simp only [β]; split_ifs <;> first | exact measureReal_nonneg | exact le_rfl
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hα0, ENNReal.toReal_ofReal hβ0]
  · intro _ _
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top

private lemma geom_half_sum_le_two (M : ℕ) :
    (∑ d ∈ Finset.range M, (1 / 2 : ℝ) ^ d) ≤ 2 := by
  induction M with
  | zero => norm_num
  | succ M ih =>
      rw [Finset.sum_range_succ']
      have hshift : (∑ k ∈ Finset.range M, (1 / 2 : ℝ) ^ (k + 1)) =
          (1 / 2 : ℝ) * (∑ k ∈ Finset.range M, (1 / 2 : ℝ) ^ k) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ by ring
      rw [pow_zero, hshift]; linarith

private lemma dyadic_geom_sum_bound {ε Δ : ℝ} (hε0 : 0 < ε) (hΔ0 : 0 ≤ Δ) (J : ℕ) :
    (∑ j ∈ Finset.range J,
      (min Δ (2 * ((2 ^ j : ℝ) * ε))) ^ 2 / ((2 ^ j : ℝ) * ε)) ≤ 6 * Δ := by
  let t (j : ℕ) : ℝ := (2 ^ j : ℝ) * ε
  have ht_pos : ∀ j : ℕ, 0 < t j := fun j ↦ by simp only [t]; positivity
  by_cases hΔ : Δ = 0
  · subst hΔ
    have hmin0 : ∀ j : ℕ, min (0 : ℝ) (2 * t j) = 0 := fun j ↦ min_eq_left (by positivity)
    simp [t, hmin0]
  have hΔpos : 0 < Δ := lt_of_le_of_ne hΔ0 (Ne.symm hΔ)
  let S1 := (Finset.range J).filter (fun j ↦ t j < Δ)
  let S2 := (Finset.range J).filter (fun j ↦ Δ ≤ t j)
  have hsplit : (∑ j ∈ Finset.range J, (min Δ (2 * t j)) ^ 2 / t j) =
      (∑ j ∈ S1, (min Δ (2 * t j)) ^ 2 / t j) + (∑ j ∈ S2, (min Δ (2 * t j)) ^ 2 / t j) := by
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.range J) (fun j ↦ t j < Δ)]
    simp [S1, S2, not_lt]
  have hS2_bound : ∀ (k0 : ℕ), (∀ j ∈ S2, k0 ≤ j) → Δ ≤ t k0 →
      (∑ j ∈ S2, (min Δ (2 * t j)) ^ 2 / t j) ≤ 2 * (Δ ^ 2 / t k0) := by
    intro k0 hk0_le hk0_ge
    have hsub : S2 ⊆ Finset.Ico k0 J := fun j hj ↦
      Finset.mem_Ico.mpr ⟨hk0_le j hj, Finset.mem_range.mp (Finset.mem_filter.mp hj).1⟩
    have hrk0 : 0 < t k0 := ht_pos k0
    calc (∑ j ∈ S2, (min Δ (2 * t j)) ^ 2 / t j)
        ≤ ∑ j ∈ S2, Δ ^ 2 / t j := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          have hmin : min Δ (2 * t j) ≤ Δ := min_le_left _ _
          have hmin0 : 0 ≤ min Δ (2 * t j) := le_min hΔ0 (by positivity)
          exact div_le_div_of_nonneg_right (by nlinarith) (ht_pos j).le
      _ ≤ ∑ j ∈ Finset.Ico k0 J, Δ ^ 2 / t j :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity
      _ = ∑ d ∈ Finset.range (J - k0), Δ ^ 2 / t (k0 + d) := by rw [Finset.sum_Ico_eq_sum_range]
      _ ≤ ∑ d ∈ Finset.range (J - k0), (Δ ^ 2 / t k0) * ((1 / 2 : ℝ) ^ d) := by
          refine Finset.sum_le_sum fun d _ ↦ ?_
          have hpow : t (k0 + d) = t k0 * (2 : ℝ) ^ d := by simp only [t, pow_add]; ring
          have hhalf : ((1 / 2 : ℝ) ^ d) * (2 : ℝ) ^ d = 1 := by rw [← mul_pow]; norm_num
          rw [hpow, div_le_iff₀ (by positivity)]
          calc Δ ^ 2 = (Δ ^ 2 / t k0) * t k0 := (div_mul_cancel₀ _ hrk0.ne').symm
            _ ≤ (Δ ^ 2 / t k0) * (1 / 2 : ℝ) ^ d * (t k0 * (2 : ℝ) ^ d) :=
                le_of_eq (by linear_combination -(Δ ^ 2 / t k0) * t k0 * hhalf)
      _ = (Δ ^ 2 / t k0) * (∑ d ∈ Finset.range (J - k0), (1 / 2 : ℝ) ^ d) := by
          rw [← Finset.mul_sum]
      _ ≤ 2 * (Δ ^ 2 / t k0) := by
          have := mul_le_mul_of_nonneg_left (geom_half_sum_le_two (J - k0))
            (by positivity : 0 ≤ Δ ^ 2 / t k0)
          linarith
  change (∑ j ∈ Finset.range J, (min Δ (2 * t j)) ^ 2 / t j) ≤ 6 * Δ
  rw [hsplit]
  by_cases hne : S1.Nonempty
  · let m := S1.max' hne
    have hm_mem : m ∈ S1 := Finset.max'_mem S1 hne
    have hm_lt : t m < Δ := (Finset.mem_filter.mp hm_mem).2
    have hrm0 : 0 < t m := ht_pos m
    have hquad : Δ ≤ 2 * t m → 2 * t m + Δ ^ 2 / t m ≤ 3 * Δ := fun h ↦ by
      rw [add_div' _ _ _ hrm0.ne', div_le_iff₀ hrm0]; nlinarith
    have hS1_er : (∑ j ∈ S1.erase m, (min Δ (2 * t j)) ^ 2 / t j) ≤ 4 * t m := by
      have hsub : S1.erase m ⊆ Finset.range m := fun j hj ↦ by
        rcases Finset.mem_erase.mp hj with ⟨hne_m, hjS1⟩
        exact Finset.mem_range.mpr (lt_of_le_of_ne (Finset.le_max' S1 j hjS1) hne_m)
      calc (∑ j ∈ S1.erase m, (min Δ (2 * t j)) ^ 2 / t j)
          ≤ ∑ j ∈ S1.erase m, 4 * t j := by
            refine Finset.sum_le_sum fun j _ ↦ ?_
            have hmin : min Δ (2 * t j) ≤ 2 * t j := min_le_right _ _
            have hmin0 : 0 ≤ min Δ (2 * t j) := le_min hΔ0 (by positivity)
            rw [div_le_iff₀ (ht_pos j)]; nlinarith
        _ ≤ ∑ j ∈ Finset.range m, 4 * t j :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity
        _ = 4 * ε * (∑ j ∈ Finset.range m, (2 : ℝ) ^ j) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ by simp only [t]; ring
        _ ≤ 4 * t m := by
            have hgeom : (∑ j ∈ Finset.range m, (2 : ℝ) ^ j) ≤ (2 : ℝ) ^ m := by
              induction m with
              | zero => norm_num
              | succ m ihm =>
                  rw [Finset.sum_range_succ]
                  have hp : (2 : ℝ) ^ (m + 1) = 2 * (2 : ℝ) ^ m := by ring
                  linarith
            have hmul := mul_le_mul_of_nonneg_left hgeom (by positivity : 0 ≤ 4 * ε)
            have hrm_eq : 4 * ε * (2 : ℝ) ^ m = 4 * t m := by simp only [t]; ring
            linarith
    have hS1 : (∑ j ∈ S1, (min Δ (2 * t j)) ^ 2 / t j) ≤ 4 * t m + Δ ^ 2 / t m := by
      rw [← Finset.add_sum_erase S1 _ hm_mem]
      have hm_term : (min Δ (2 * t m)) ^ 2 / t m ≤ Δ ^ 2 / t m := by
        have hmin : min Δ (2 * t m) ≤ Δ := min_le_left _ _
        have hmin0 : 0 ≤ min Δ (2 * t m) := le_min hΔ0 (by positivity)
        exact div_le_div_of_nonneg_right (by nlinarith) hrm0.le
      linarith
    by_cases hS2_ne : S2.Nonempty
    · have hk0_le : ∀ j ∈ S2, m + 1 ≤ j := by
        intro j hj
        have hj_ge : Δ ≤ t j := (Finset.mem_filter.mp hj).2
        by_contra hlt; push Not at hlt
        have hpow_le : (2 ^ j : ℝ) ≤ (2 ^ m : ℝ) :=
          pow_le_pow_right₀ (by norm_num) (Nat.lt_succ_iff.mp hlt)
        have : t j ≤ t m := mul_le_mul_of_nonneg_right hpow_le hε0.le
        linarith
      have hS2_min_ge : Δ ≤ t (m + 1) := by
        let k0 := S2.min' hS2_ne
        have hk0_mem : k0 ∈ S2 := Finset.min'_mem S2 hS2_ne
        have hk0_ltJ : k0 < J := Finset.mem_range.mp (Finset.mem_filter.mp hk0_mem).1
        have hm1_le : m + 1 ≤ k0 := hk0_le k0 hk0_mem
        by_contra hlt; push Not at hlt
        have hm1_S1 : m + 1 ∈ S1 :=
          Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (lt_of_le_of_lt hm1_le hk0_ltJ), hlt⟩
        linarith [Finset.le_max' S1 (m + 1) hm1_S1]
      have hp : t (m + 1) = 2 * t m := by simp only [t, pow_succ]; ring
      have hS2 := hS2_bound (m + 1) hk0_le hS2_min_ge
      rw [hp] at hS2 hS2_min_ge
      have hhalf2 : 2 * (Δ ^ 2 / (2 * t m)) = Δ ^ 2 / t m := by ring
      have := hquad hS2_min_ge
      linarith
    · rw [Finset.not_nonempty_iff_eq_empty.mp hS2_ne, Finset.sum_empty, add_zero]
      by_cases h2rm : Δ ≤ 2 * t m
      · have := hquad h2rm; linarith
      · push Not at h2rm
        rw [← Finset.add_sum_erase S1 _ hm_mem]
        have hm_term : (min Δ (2 * t m)) ^ 2 / t m ≤ 4 * t m := by
          have hmin : min Δ (2 * t m) ≤ 2 * t m := min_le_right _ _
          have hmin0 : 0 ≤ min Δ (2 * t m) := le_min hΔ0 (by positivity)
          rw [div_le_iff₀ hrm0]; nlinarith
        linarith
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty, zero_add]
    by_cases hJ0 : J = 0
    · subst hJ0; have hS2_empty : S2 = ∅ := by simp [S2]
      rw [hS2_empty, Finset.sum_empty]; positivity
    have h0_not : 0 ∉ S1 := by rw [Finset.not_nonempty_iff_eq_empty.mp hne]; simp
    simp only [S1, Finset.mem_filter, Finset.mem_range, Nat.pos_of_ne_zero hJ0, true_and,
      not_lt] at h0_not
    have hS2 := hS2_bound 0 (fun _ _ ↦ Nat.zero_le _) h0_not
    have h0_eq : t 0 = ε := by simp [t]
    rw [h0_eq] at hS2 h0_not
    have hdiv_le : Δ ^ 2 / ε ≤ Δ := by rw [div_le_iff₀ hε0]; nlinarith
    linarith

private lemma log_dyadic_count_bound {κ ε : ℝ} (hκ0 : 0 < κ) (hκ1 : κ < 1) (hε0 : 0 < ε)
    (hε : ε ≤ κ / 4) {J : ℕ} (hJ1 : 1 ≤ J) (hJgt : κ / 4 < (2 ^ J : ℝ) * ε) :
    bressanLowerConstant κ * |Real.log ε| ≤ (κ ^ 2 / 6) * (J : ℝ) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hε_lt1 : ε < 1 := by linarith
  have habs : |Real.log ε| = Real.log (1 / ε) := by
    rw [abs_of_neg (Real.log_neg hε0 hε_lt1), Real.log_div one_ne_zero hε0.ne', Real.log_one,
      zero_sub]
  rw [bressanLowerConstant_def, habs]
  have hJreal : (1 : ℝ) ≤ (J : ℝ) := Nat.one_le_cast.mpr hJ1
  have hsuff : κ * Real.log (1 / ε) ≤ 4 * Real.log 2 * (J : ℝ) := by
    by_cases hsmall : ε ≤ (κ / 4) ^ 2
    · have hpow : 1 / ε < (2 : ℝ) ^ (2 * J) := by
        have h1 : (κ / 4) ^ 2 < ((2 ^ J : ℝ) * ε) ^ 2 := by nlinarith
        have hp : ((2 ^ J : ℝ) * ε) ^ 2 = ((2 : ℝ) ^ (2 * J) * ε) * ε := by
          rw [mul_pow, ← pow_mul]; ring
        exact (div_lt_iff₀ hε0).mpr (by nlinarith)
      have hlog_lt : Real.log (1 / ε) < (2 * (J : ℝ)) * Real.log 2 := by
        have h := Real.log_lt_log (by positivity) hpow
        rw [Real.log_pow] at h; push_cast at h; exact h
      have hprod_nonneg : 0 ≤ (1 - κ) * ((J : ℝ) * Real.log 2) :=
        mul_nonneg (sub_nonneg.mpr hκ1.le) (by positivity)
      nlinarith
    · push Not at hsmall
      have h1_lt : 1 / ε < (4 / κ) ^ 2 := by
        rw [div_lt_iff₀ hε0]
        have h4 : (4 / κ) ^ 2 * ε = (16 / κ ^ 2) * ε := by ring
        have h5 : (κ / 4) ^ 2 * (16 / κ ^ 2) = 1 := by field_simp; norm_num
        rw [h4]; nlinarith
      have hlog_lt : Real.log (1 / ε) < 2 * Real.log (4 / κ) := by
        have h := Real.log_lt_log (by positivity) h1_lt
        rw [Real.log_pow] at h; push_cast at h; exact h
      have hlog_κ : κ * Real.log (4 / κ) ≤ 2 * Real.log 2 := by
        have h4_eq : 4 / κ = 4 * (1 / κ) := by ring
        rw [h4_eq, Real.log_mul (by norm_num) (by positivity)]
        have hlog_inv : Real.log (1 / κ) ≤ 1 / κ - 1 := Real.log_le_sub_one_of_pos (by positivity)
        have hlog4 : Real.log 4 = 2 * Real.log 2 := by
          have h42 : (4 : ℝ) = 2 ^ 2 := by norm_num
          rw [h42, Real.log_pow]; norm_num
        have hexp1 : Real.exp 1 ≤ 4 := by
          have hhalf : -(1 / 2 : ℝ) + 1 ≤ Real.exp (-(1 / 2 : ℝ)) := Real.add_one_le_exp (-(1 / 2))
          rw [Real.exp_neg] at hhalf
          have hinv : (Real.exp (1 / 2 : ℝ))⁻¹ ≥ 1 / 2 := by linarith
          have hhalf2 : Real.exp (1 / 2 : ℝ) ≤ 2 := by
            have ha := inv_anti₀ (by norm_num : (0 : ℝ) < 1 / 2) hinv
            rw [inv_inv] at ha; linarith
          have he1 : Real.exp 1 = (Real.exp (1 / 2 : ℝ)) ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
          rw [he1]; nlinarith [Real.exp_pos (1 / 2 : ℝ)]
        have hlog4_ge1 : 1 ≤ Real.log 4 := (Real.le_log_iff_exp_le (by norm_num)).mpr hexp1
        have hκ_inv : κ * (1 / κ - 1) = 1 - κ := by field_simp
        nlinarith
      nlinarith
  have hmul : κ ^ 2 * (κ * Real.log (1 / ε)) ≤ κ ^ 2 * (4 * Real.log 2 * (J : ℝ)) :=
    mul_le_mul_of_nonneg_left hsuff (sq_nonneg κ)
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]; linarith

private lemma nat_lt_two_pow (n : ℕ) : (n : ℝ) < (2 : ℝ) ^ n := by
  induction n with
  | zero => norm_num
  | succ n ih =>
      have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ n := one_le_pow₀ (by norm_num)
      have hp : (2 : ℝ) ^ (n + 1) = 2 * (2 : ℝ) ^ n := by ring
      push_cast
      linarith

private lemma exists_minimal_two_pow_gt (B : ℝ) :
    ∃ J : ℕ, B < (2 : ℝ) ^ J ∧ ∀ j < J, (2 : ℝ) ^ j ≤ B := by
  classical
  have hex : ∃ J : ℕ, B < (2 : ℝ) ^ J := by
    rcases exists_nat_gt B with ⟨n, hn⟩
    exact ⟨n, lt_trans hn (nat_lt_two_pow n)⟩
  refine ⟨Nat.find hex, Nat.find_spec hex, fun j hj ↦ ?_⟩
  have hnot := Nat.find_min hex hj
  push Not at hnot
  exact hnot

private lemma step_dyadic_overlap_sum_le (s : SortingStep) {r : ℝ} (hr0 : 0 < r) (M : ℕ) :
    (∑ q ∈ Finset.range M, stepBlockOverlap s (dyadicBlock q r)) ≤
      (min (elementaryCost s.a s.b) (2 * r)) ^ 2 / 4 := by
  rcases s.step with ⟨_, ha, hb, _⟩
  let P : ℕ → Prop := fun q ↦
    2 * (q : ℝ) * r < s.y + s.a ∧ s.y + s.a < 2 * ((q + 1 : ℕ) : ℝ) * r
  have hterm_q : ∀ q ∈ Finset.range M,
      stepBlockOverlap s (dyadicBlock q r) ≤
        if P q then (min (elementaryCost s.a s.b) (2 * r)) ^ 2 / 4 else 0 := by
    intro q _
    let uq := 2 * (q : ℝ) * r
    let wq := 2 * ((q + 1 : ℕ) : ℝ) * r
    let B := dyadicBlock q r
    let A := Set.Ioo s.y (s.y + s.a) ∩ B
    let C := Set.Ioo (s.y + s.a) (s.y + s.a + s.b) ∩ B
    dsimp only [stepBlockOverlap, P]
    split_ifs with hmid
    · have hdisj : Disjoint A C :=
        (Set.disjoint_left.mpr fun _ h1 h2 ↦ by linarith [h1.2, h2.1]).mono
          inter_subset_left inter_subset_left
      have hsub1 : A ∪ C ⊆ Set.Ioo s.y (s.y + s.a + s.b) := by
        rintro z (⟨hz, _⟩ | ⟨hz, _⟩) <;> exact ⟨by linarith [hz.1], by linarith [hz.2]⟩
      have hsub2 : A ∪ C ⊆ B := Set.union_subset inter_subset_right inter_subset_right
      have hsum_ab : volume.real A + volume.real C ≤ min (elementaryCost s.a s.b) (2 * r) := by
        have hunion : volume.real (A ∪ C) = volume.real A + volume.real C := by
          rw [measureReal_def, measure_union hdisj (measurableSet_Ioo.inter measurableSet_Icc),
            ENNReal.toReal_add (volume_inter_Ioo_ne_top _ _ _) (volume_inter_Ioo_ne_top _ _ _)]
          rfl
        rw [← hunion]
        refine le_min ?_ ?_
        · calc volume.real (A ∪ C) ≤ volume.real (Set.Ioo s.y (s.y + s.a + s.b)) :=
                measureReal_mono hsub1 (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)
            _ = elementaryCost s.a s.b := by
                rw [elementaryCost_apply, measureReal_def, Real.volume_Ioo,
                  ENNReal.toReal_ofReal (by linarith)]
                ring
        · calc volume.real (A ∪ C) ≤ volume.real B := measureReal_mono hsub2
                (by simp only [B, dyadicBlock, Real.volume_Icc]; exact ENNReal.ofReal_ne_top)
            _ = 2 * r := by
                simp only [B, dyadicBlock, measureReal_def, Real.volume_Icc]
                rw [ENNReal.toReal_ofReal (by push_cast; nlinarith)]
                push_cast; ring
      have hα0 : 0 ≤ volume.real A := measureReal_nonneg
      have hβ0 : 0 ≤ volume.real C := measureReal_nonneg
      have hsq := sq_nonneg (volume.real A - volume.real C)
      nlinarith
    · push Not at hmid
      by_cases hle_u : s.y + s.a ≤ uq
      · have hemp : Set.Ioo s.y (s.y + s.a) ∩ dyadicBlock q r = ∅ := by
          ext z; simp only [mem_inter_iff, mem_Ioo, dyadicBlock, mem_Icc,
            mem_empty_iff_false, iff_false, not_and]; intro h12 h3; linarith [h12.2]
        simp [hemp]
      · push Not at hle_u
        have hge_w : wq ≤ s.y + s.a := hmid hle_u
        have hemp : Set.Ioo (s.y + s.a) (s.y + s.a + s.b) ∩ dyadicBlock q r = ∅ := by
          ext z; simp only [mem_inter_iff, mem_Ioo, dyadicBlock, mem_Icc,
            mem_empty_iff_false, iff_false, not_and]; intro h12 _; linarith [h12.1]
        simp [hemp]
  have hcard : ((Finset.range M).filter P).card ≤ 1 := by
    rw [Finset.card_le_one]
    intro q1 hq1 q2 hq2
    rcases (Finset.mem_filter.mp hq1).2 with ⟨ha1, hb1⟩
    rcases (Finset.mem_filter.mp hq2).2 with ⟨ha2, hb2⟩
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hq12 : ((q1 + 1 : ℕ) : ℝ) ≤ (q2 : ℝ) := Nat.cast_le.mpr hlt; nlinarith
    · have hq21 : ((q2 + 1 : ℕ) : ℝ) ≤ (q1 : ℝ) := Nat.cast_le.mpr hgt; nlinarith
  calc ∑ q ∈ Finset.range M, stepBlockOverlap s (dyadicBlock q r)
      ≤ ∑ q ∈ Finset.range M, if P q then (min (elementaryCost s.a s.b) (2 * r)) ^ 2 / 4 else 0 :=
        Finset.sum_le_sum hterm_q
    _ ≤ (min (elementaryCost s.a s.b) (2 * r)) ^ 2 / 4 := by
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        have hc_nonneg : 0 ≤ (min (elementaryCost s.a s.b) (2 * r)) ^ 2 / 4 := by positivity
        have hcard_real : (((Finset.range M).filter P).card : ℝ) ≤ 1 := Nat.cast_le_one.mpr hcard
        nlinarith

/-- Bressan's 1D mixing lower bound (`lem: 1Dlemma`, `\eqref{eq:bressan1d}`): any sorting plan for
a `κ`-mixed binary density at scale `ε ≤ κ / 4` has cumulative elementary cost at least
`bressanLowerConstant κ * |Real.log ε|`. -/
theorem bressan_one_dim_lower_bound {ρ₀ : ℝ → ℝ} {κ ε : ℝ}
    (hρ₀ : IsBinaryDensity ρ₀) (hmix : IsKappaMixed ρ₀ κ ε) (hε : ε ≤ κ / 4)
    (plan : SortingPlan ρ₀) :
    bressanLowerConstant κ * |Real.log ε| ≤ plan.totalCost := by
  rcases hmix with ⟨hκ0, hκ1, hε0, hε1, hblock⟩
  have hmix_full : IsKappaMixed ρ₀ κ ε := ⟨hκ0, hκ1, hε0, hε1, hblock⟩
  rcases exists_minimal_two_pow_gt (κ / (4 * ε)) with ⟨J, hJgt_div, hJmin⟩
  have hJgt : κ / 4 < (2 ^ J : ℝ) * ε := by
    refine (div_lt_iff₀ hε0).mp ?_; rw [div_div]; exact hJgt_div
  have hJ1 : 1 ≤ J := by
    by_contra h0; simp only [not_le, Nat.lt_one_iff] at h0
    rw [h0, pow_zero, one_mul] at hJgt; linarith
  have hscale : ∀ j ∈ Finset.range J,
      κ ^ 2 / 4 ≤ ∑ i ∈ Finset.range plan.steps.length,
        stepScaleTerm plan i ((2 ^ j : ℝ) * ε) := by
    intro j hj
    have hjlt : j < J := Finset.mem_range.mp hj
    have hr_le : (2 ^ j : ℝ) * ε ≤ κ / 4 := by
      refine (le_div_iff₀ hε0).mp ?_; rw [div_div]; exact hJmin j hjlt
    let r := (2 ^ j : ℝ) * ε
    have hr0 : 0 < r := by positivity
    let M : ℕ := ⌊1 / (2 * r)⌋₊
    have hM_le : (2 * r) * (M : ℝ) ≤ 1 := by
      have hfl : (M : ℝ) ≤ 1 / (2 * r) := Nat.floor_le (by positivity)
      have hmul := (le_div_iff₀ (by positivity : 0 < 2 * r)).mp hfl
      linarith
    have hM_gt : 1 / 2 < (2 * r) * (M : ℝ) := by
      have h2 := (div_lt_iff₀ (by positivity : 0 < 2 * r)).mp (Nat.lt_floor_add_one (1 / (2 * r)))
      linarith
    have hq_bound : ∀ q ∈ Finset.range M,
        (κ * r) ^ 2 ≤ ∑ i ∈ Finset.range plan.steps.length,
          stepOverlapAt plan i (dyadicBlock q r) := by
      intro q hq
      have hqlt : q < M := Finset.mem_range.mp hq
      let u := 2 * (q : ℝ) * r
      have hu0 : 0 ≤ u := by positivity
      have hu2r : u + 2 * r ≤ 1 := by
        have hq1 : ((q + 1 : ℕ) : ℝ) ≤ (M : ℝ) := Nat.cast_le.mpr hqlt
        have heq : u + 2 * r = (2 * r) * ((q + 1 : ℕ) : ℝ) := by simp only [u]; push_cast; ring
        rw [heq]; nlinarith
      have hr_cast : ((2 ^ j : ℕ) : ℝ) * ε = r := by simp [r]
      have hW_mass : κ * r ≤ ∫ x in u..(u + r), ρ₀ x := by
        have h := (mixing_block_bounds (N := 2 ^ j) hρ₀ hmix_full hu0
          (by rw [hr_cast]; linarith)).1
        rwa [hr_cast] at h
      have hK_mass : κ * r ≤ ∫ x in (u + r)..(u + 2 * r), (1 - ρ₀ x) := by
        have h := (mixing_block_bounds (u := u + r) (N := 2 ^ j) hρ₀ hmix_full (by positivity)
          (by rw [hr_cast]; linarith)).2
        rw [hr_cast] at h
        have h2r : u + r + r = u + 2 * r := by ring
        rwa [h2r] at h
      have hB_eq : dyadicBlock q r = Set.Icc u (u + 2 * r) := by
        simp only [dyadicBlock, u]; push_cast; ring_nf
      simpa only [hB_eq] using single_block_crossing_bound hρ₀ hκ0 hu0 hr0 hu2r hW_mass hK_mass plan
    have hsum_q : (M : ℝ) * (κ * r) ^ 2 ≤
        ∑ i ∈ Finset.range plan.steps.length, stepScaleTerm plan i r * r := by
      calc (M : ℝ) * (κ * r) ^ 2
          = ∑ _q ∈ Finset.range M, (κ * r) ^ 2 := by simp
        _ ≤ ∑ q ∈ Finset.range M, ∑ i ∈ Finset.range plan.steps.length,
              stepOverlapAt plan i (dyadicBlock q r) := Finset.sum_le_sum hq_bound
        _ = ∑ i ∈ Finset.range plan.steps.length, ∑ q ∈ Finset.range M,
              stepOverlapAt plan i (dyadicBlock q r) := Finset.sum_comm
        _ ≤ ∑ i ∈ Finset.range plan.steps.length, stepScaleTerm plan i r * r := by
            refine Finset.sum_le_sum fun i hi ↦ ?_
            have hil : i < plan.steps.length := Finset.mem_range.mp hi
            simp only [stepOverlapAt, stepScaleTerm, hil, ↓reduceDIte]
            have hdiv_r_eq :
                (min (elementaryCost (plan.steps[i]).a (plan.steps[i]).b) (2 * r)) ^ 2 /
                  (4 * r) * r =
                (min (elementaryCost (plan.steps[i]).a (plan.steps[i]).b) (2 * r)) ^ 2 / 4 := by
              rw [← div_div, div_mul_cancel₀ _ hr0.ne']
            rw [hdiv_r_eq]
            exact step_dyadic_overlap_sum_le (plan.steps[i]) hr0 M
    have hdiv_r := div_le_div_of_nonneg_right hsum_q hr0.le
    rw [Finset.sum_div] at hdiv_r
    have hlhs : κ ^ 2 / 4 ≤ (M : ℝ) * (κ * r) ^ 2 / r := by
      have hMr : 1 / 4 ≤ (M : ℝ) * r := by linarith
      have hsimp : (M : ℝ) * (κ * r) ^ 2 / r = ((M : ℝ) * r) * κ ^ 2 := by field_simp
      rw [hsimp]; nlinarith [sq_nonneg κ]
    refine le_trans hlhs (le_trans hdiv_r (Finset.sum_le_sum fun i _ ↦ ?_))
    rw [mul_div_cancel_right₀ _ hr0.ne']
  have hsum_j := Finset.sum_le_sum hscale
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Finset.sum_comm] at hsum_j
  have hcost_bound : (J : ℝ) * (κ ^ 2 / 4) ≤ (3 / 2 : ℝ) * plan.totalCost := by
    refine le_trans hsum_j ?_
    unfold SortingPlan.totalCost
    rw [list_sum_map_eq_sum_range, Finset.mul_sum]
    refine Finset.sum_le_sum fun i hi ↦ ?_
    have hil : i < plan.steps.length := Finset.mem_range.mp hi
    have hget : (plan.steps.map SortingStep.cost).getD i 0 =
        elementaryCost (plan.steps[i]).a (plan.steps[i]).b := by
      simp [List.getD_eq_getElem?_getD, hil, SortingStep.cost]
    rw [hget]
    rcases (plan.steps[i]).step with ⟨_, ha, hb, _⟩
    have hΔ0 : 0 ≤ elementaryCost (plan.steps[i]).a (plan.steps[i]).b := by
      simp [elementaryCost_apply]; linarith
    have hgeom := dyadic_geom_sum_bound hε0 hΔ0 J
    have hdiv4_sum : (∑ j ∈ Finset.range J, stepScaleTerm plan i ((2 ^ j : ℝ) * ε)) =
        (1 / 4 : ℝ) * ∑ j ∈ Finset.range J,
          (min (elementaryCost (plan.steps[i]).a (plan.steps[i]).b)
            (2 * ((2 ^ j : ℝ) * ε))) ^ 2 / ((2 ^ j : ℝ) * ε) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [stepScaleTerm, hil, ↓reduceDIte]
      ring
    rw [hdiv4_sum]; linarith
  have hcost_ge : (κ ^ 2 / 6) * (J : ℝ) ≤ plan.totalCost := by linarith
  exact le_trans (log_dyadic_count_bound hκ0 hκ1 hε0 hε hJ1 hJgt) hcost_ge

/-- Monge formulation lower bound (`pb: Monge`, `\eqref{eq: Monge}`): any sorting plan for a
`κ`-mixed binary density at scale `ε ≤ κ / 4` has Monge transport cost at least
`bressanLowerConstant κ * |Real.log ε|`. -/
theorem monge_sorting_lower_bound {ρ₀ : ℝ → ℝ} {κ ε : ℝ} (hρ₀ : IsBinaryDensity ρ₀)
    (hmix : IsKappaMixed ρ₀ κ ε) (hε : ε ≤ κ / 4) (plan : SortingPlan ρ₀) :
    bressanLowerConstant κ * |Real.log ε| ≤ plan.mongeCost := by
  rw [plan.mongeCost_eq_totalCost]; exact bressan_one_dim_lower_bound hρ₀ hmix hε plan

end Papers.arxiv_2403_02433
