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

public import Papers.arxiv_2403_18153.UnitInterval

import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FinCases

/-!
# Fixed Points on the Unit Interval: Theorem `P:0122`

Formalizes the classification of $\pi_{1,2}$- and $\pi_{2,2}$-invariant probability distributions
on `unitInterval` ($[0, 1]$) under standard Lean axioms:

* **Endpoint atoms** (`sInf_atom_pos_of_invariant_one_two`,
  `sSup_atom_pos_of_invariant_one_two`): any non-Dirac $\pi_{1,2}$-invariant probability measure
  on `unitInterval` assigns strictly positive mass to both endpoints `sInf (support θ)` and
  `sSup (support θ)`.
* **Non-existence of non-omnipresent $\pi_{1,2}$ / $\pi_{2,2}$ fixed points
  (Theorem `\ref{P:0122}`)** (`unitInterval_invariant_one_two_iff_omnipresent`,
  `unitInterval_invariant_two_two_iff_omnipresent`, `unitInterval_no_nonOmnipresent_invariant`):
  a probability distribution on `unitInterval` is invariant under $\pi_{1,2}$ (equivalently
  $\pi_{2,2}$) if and only if it is omnipresent (`IsOmnipresent θ`).

## Source correspondence

* `mappings_long.tex` (`arXiv:2403.18153`), Section 7.3
  (Theorem `\ref{P:0122}`, lines 1137–1141).

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2403_18153

open MeasureTheory Set Filter Topology ProbabilityTheory Finset
open scoped ENNReal NNReal ProbabilityTheory

section TheoremP0122

private lemma tieGroup_finTwo_of_lt {S : Type*} [PseudoMetricSpace S] (s y₁ y₂ : S)
    (h : dist s y₁ < dist s y₂) : tieGroup s ![y₁, y₂] 1 = {0} := by
  ext i; fin_cases i
  · refine iff_of_true ?_ (Finset.mem_singleton_self _)
    rw [mem_tieGroup, closerCount_def, tieCount_def, Finset.card_filter, Finset.card_filter,
      Fin.sum_univ_two, Fin.sum_univ_two]; simp [h.not_gt]
  · refine iff_of_false ?_ (by decide)
    rw [mem_tieGroup, closerCount_def, tieCount_def, Finset.card_filter, Finset.card_filter,
      Fin.sum_univ_two, Fin.sum_univ_two]; simp [h]

private lemma tieGroup_finTwo_of_gt {S : Type*} [PseudoMetricSpace S] (s y₁ y₂ : S)
    (h : dist s y₂ < dist s y₁) : tieGroup s ![y₁, y₂] 1 = {1} := by
  ext i; fin_cases i
  · refine iff_of_false ?_ (by decide)
    rw [mem_tieGroup, closerCount_def, tieCount_def, Finset.card_filter, Finset.card_filter,
      Fin.sum_univ_two, Fin.sum_univ_two]; simp [h]
  · refine iff_of_true ?_ (Finset.mem_singleton_self _)
    rw [mem_tieGroup, closerCount_def, tieCount_def, Finset.card_filter, Finset.card_filter,
      Fin.sum_univ_two, Fin.sum_univ_two]; simp [h.not_gt]

private lemma tieGroup_finTwo_of_eq {S : Type*} [PseudoMetricSpace S] (s y₁ y₂ : S)
    (h : dist s y₁ = dist s y₂) : tieGroup s ![y₁, y₂] 1 = Finset.univ := by
  ext i
  suffices i ∈ tieGroup s ![y₁, y₂] 1 by simp [this]
  rw [mem_tieGroup, closerCount_def, tieCount_def, Finset.card_filter, Finset.card_filter,
    Fin.sum_univ_two, Fin.sum_univ_two]
  fin_cases i <;> simp [h]

private def pairStepProb (A : Set unitInterval) (s y₁ y₂ : unitInterval) : ℝ :=
  if dist s y₁ < dist s y₂ then A.indicator 1 y₁
  else if dist s y₂ < dist s y₁ then A.indicator 1 y₂
  else (A.indicator 1 y₁ + A.indicator 1 y₂) / 2

private lemma pairStepProb_nonneg (A : Set unitInterval) (s y₁ y₂ : unitInterval) :
    0 ≤ pairStepProb A s y₁ y₂ := by
  dsimp [pairStepProb]
  have h1 : 0 ≤ A.indicator (1 : unitInterval → ℝ) y₁ :=
    Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _
  have h2 : 0 ≤ A.indicator (1 : unitInterval → ℝ) y₂ :=
    Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _
  split_ifs <;> linarith

private lemma pairStepProb_le_one (A : Set unitInterval) (s y₁ y₂ : unitInterval) :
    pairStepProb A s y₁ y₂ ≤ 1 := by
  dsimp [pairStepProb]
  have h1 : A.indicator (1 : unitInterval → ℝ) y₁ ≤ 1 := by by_cases h : y₁ ∈ A <;> simp [h]
  have h2 : A.indicator (1 : unitInterval → ℝ) y₂ ≤ 1 := by by_cases h : y₂ ∈ A <;> simp [h]
  split_ifs <;> linarith

private lemma pairStepProb_swap (A : Set unitInterval) (s y₁ y₂ : unitInterval) :
    pairStepProb A s y₂ y₁ = pairStepProb A s y₁ y₂ := by
  dsimp [pairStepProb]
  rcases lt_trichotomy (dist s y₁) (dist s y₂) with hlt | heq | hgt
  · simp [hlt, hlt.not_gt]
  · simp [heq, add_comm]
  · simp [hgt, hgt.not_gt]

private lemma ofReal_pairStepProb_eq (A : Set unitInterval) (s y₁ y₂ : unitInterval) :
    ENNReal.ofReal (pairStepProb A s y₁ y₂) =
      ((tieGroup s ![y₁, y₂] 1).card : ℝ≥0∞)⁻¹ *
        ∑ i ∈ tieGroup s ![y₁, y₂] 1, A.indicator 1 (![y₁, y₂] i) := by
  dsimp [pairStepProb]
  rcases lt_trichotomy (dist s y₁) (dist s y₂) with hlt | heq | hgt
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hlt h), tieGroup_finTwo_of_lt s y₁ y₂ hlt]
    by_cases h : y₁ ∈ A <;> simp [h]
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h heq.not_lt),
      ite_eq_right_iff.mpr (fun h ↦ absurd h heq.symm.not_lt),
      tieGroup_finTwo_of_eq s y₁ y₂ heq, Finset.card_univ, Fintype.card_fin, Fin.sum_univ_two]
    by_cases h1 : y₁ ∈ A <;> by_cases h2 : y₂ ∈ A
    · simp only [Set.indicator_of_mem h1, Set.indicator_of_mem h2, Pi.one_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, add_self_div_two, ENNReal.ofReal_one,
        Nat.cast_ofNat]
      rw [one_add_one_eq_two, ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top]
    · simp [h1, h2, ENNReal.ofReal_inv_of_pos]
    · simp [h1, h2, ENNReal.ofReal_inv_of_pos]
    · simp [h1, h2]
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hgt.not_gt),
      ite_eq_left_iff.mpr (fun h ↦ absurd hgt h), tieGroup_finTwo_of_gt s y₁ y₂ hgt]
    by_cases h : y₂ ∈ A <;> simp [h]

private lemma measurable_pairStepProb {A : Set unitInterval} (hA : MeasurableSet A) :
    Measurable fun q : unitInterval × (unitInterval × unitInterval) ↦
      pairStepProb A q.1 q.2.1 q.2.2 := by
  have hd1 : Measurable fun q : unitInterval × (unitInterval × unitInterval) ↦ dist q.1 q.2.1 :=
    (continuous_fst.dist (continuous_fst.comp continuous_snd)).measurable
  have hd2 : Measurable fun q : unitInterval × (unitInterval × unitInterval) ↦ dist q.1 q.2.2 :=
    (continuous_fst.dist (continuous_snd.comp continuous_snd)).measurable
  have hi1 : Measurable fun q : unitInterval × (unitInterval × unitInterval) ↦
      A.indicator (1 : unitInterval → ℝ) q.2.1 :=
    (measurable_const.indicator hA).comp (measurable_fst.comp measurable_snd)
  have hi2 : Measurable fun q : unitInterval × (unitInterval × unitInterval) ↦
      A.indicator (1 : unitInterval → ℝ) q.2.2 :=
    (measurable_const.indicator hA).comp (measurable_snd.comp measurable_snd)
  exact Measurable.ite (measurableSet_lt hd1 hd2) hi1
    (Measurable.ite (measurableSet_lt hd2 hd1) hi2 ((hi1.add hi2).div_const 2))

private lemma integrable_pairStepProb_comp {α : Type*} [MeasurableSpace α]
    (ν : Measure α) [IsFiniteMeasure ν] {A : Set unitInterval} (hA : MeasurableSet A)
    {φ : α → unitInterval × (unitInterval × unitInterval)} (hφ : Measurable φ) :
    Integrable (fun x ↦ pairStepProb A (φ x).1 (φ x).2.1 (φ x).2.2) ν :=
  Integrable.of_bound
    ((measurable_pairStepProb hA).comp hφ).stronglyMeasurable.aestronglyMeasurable 1
    (Eventually.of_forall fun x ↦ by
      rw [Real.norm_of_nonneg (pairStepProb_nonneg A _ _ _)]
      exact pairStepProb_le_one A _ _ _)

private lemma integrable_setIntegral_pairStepProb (μ : Measure unitInterval)
    [IsProbabilityMeasure μ] {A S : Set unitInterval} (hA : MeasurableSet A)
    (hS : MeasurableSet S) (c : unitInterval) :
    Integrable (fun s ↦ ∫ y₂ in S, pairStepProb A s c y₂ ∂μ) μ := by
  have hm : StronglyMeasurable fun s ↦ ∫ y₂ in S, pairStepProb A s c y₂ ∂μ :=
    ((measurable_pairStepProb hA).comp
      (measurable_fst.prodMk
        (measurable_const.prodMk measurable_snd))).stronglyMeasurable.integral_prod_right'
  refine Integrable.of_bound hm.aestronglyMeasurable 1 (Eventually.of_forall fun s ↦ ?_)
  have hnn : 0 ≤ ∫ y₂ in S, pairStepProb A s c y₂ ∂μ :=
    setIntegral_nonneg hS fun _ _ ↦ pairStepProb_nonneg _ _ _ _
  rw [Real.norm_of_nonneg hnn]
  have hint := integrable_pairStepProb_comp μ hA
    (measurable_const.prodMk (measurable_const.prodMk measurable_id)) (φ := fun y₂ ↦ (s, c, y₂))
  calc ∫ y₂ in S, pairStepProb A s c y₂ ∂μ
    _ ≤ ∫ _ in S, (1 : ℝ) ∂μ := setIntegral_mono_on hint.integrableOn
        (integrable_const _).integrableOn hS fun _ _ ↦ pairStepProb_le_one _ _ _ _
    _ ≤ 1 := by
        rw [setIntegral_const, smul_eq_mul, mul_one, measureReal_def, ← ENNReal.toReal_one]
        exact ENNReal.toReal_mono ENNReal.one_ne_top prob_le_one

private lemma nearestKernel_one_two_real_eq (θ : ProbabilityMeasure unitInterval)
    {A : Set unitInterval} (hA : MeasurableSet A) (s : unitInterval) :
    (nearestKernel θ 1 2 s).real A =
      (θ : Measure unitInterval).real A ^ 2 +
        2 * ∫ p in A ×ˢ Aᶜ, pairStepProb A s p.1 p.2
          ∂((θ : Measure unitInterval).prod (θ : Measure unitInterval)) := by
  let μ : Measure unitInterval := (θ : Measure unitInterval)
  let μ₂ : Measure (unitInterval × unitInterval) := μ.prod μ
  have hmeas_s : Measurable fun p : unitInterval × unitInterval ↦ pairStepProb A s p.1 p.2 :=
    (measurable_pairStepProb hA).comp measurable_prodMk_left
  have hint_s : Integrable (fun p : unitInterval × unitInterval ↦ pairStepProb A s p.1 p.2) μ₂ :=
    integrable_pairStepProb_comp μ₂ hA measurable_prodMk_left
  have hker : nearestKernel θ 1 2 s A =
      ∫⁻ p : unitInterval × unitInterval, ENNReal.ofReal (pairStepProb A s p.1 p.2) ∂μ₂ := by
    rw [nearestKernel_apply_of_le (by decide) (by decide) s hA]
    have hmp := measurePreserving_finTwoArrow μ
    dsimp [μ₂]
    rw [← hmp.map_eq, lintegral_map hmeas_s.ennreal_ofReal MeasurableEquiv.finTwoArrow.measurable]
    refine lintegral_congr fun y ↦ ?_
    have hy : ![y 0, y 1] = y := by ext i; fin_cases i <;> rfl
    symm
    change ENNReal.ofReal (pairStepProb A s (y 0) (y 1)) = _
    rw [ofReal_pairStepProb_eq, hy]
  have hreal_int : (nearestKernel θ 1 2 s).real A =
      ∫ p : unitInterval × unitInterval, pairStepProb A s p.1 p.2 ∂μ₂ := by
    rw [measureReal_def, hker, ← ofReal_integral_eq_lintegral_ofReal hint_s
      (Eventually.of_forall fun p ↦ pairStepProb_nonneg A s p.1 p.2), ENNReal.toReal_ofReal]
    exact integral_nonneg fun p ↦ pairStepProb_nonneg A s p.1 p.2
  rw [hreal_int]
  let f : unitInterval × unitInterval → ℝ := fun p ↦ pairStepProb A s p.1 p.2
  let S₁ := A ×ˢ A; let S₂ := A ×ˢ Aᶜ; let S₃ := Aᶜ ×ˢ A; let S₄ := Aᶜ ×ˢ Aᶜ
  have hS₁ : MeasurableSet S₁ := hA.prod hA
  have hS₂ : MeasurableSet S₂ := hA.prod hA.compl
  have hS₃ : MeasurableSet S₃ := hA.compl.prod hA
  have hS₄ : MeasurableSet S₄ := hA.compl.prod hA.compl
  have hsplit : ∀ p : unitInterval × unitInterval,
      f p = S₁.indicator f p + S₂.indicator f p + S₃.indicator f p + S₄.indicator f p := by
    intro ⟨y₁, y₂⟩
    by_cases h1 : y₁ ∈ A <;> by_cases h2 : y₂ ∈ A <;> simp [S₁, S₂, S₃, S₄, h1, h2]
  have hi1 : Integrable (S₁.indicator f) μ₂ := hint_s.indicator hS₁
  have hi2 : Integrable (S₂.indicator f) μ₂ := hint_s.indicator hS₂
  have hi3 : Integrable (S₃.indicator f) μ₂ := hint_s.indicator hS₃
  have hi4 : Integrable (S₄.indicator f) μ₂ := hint_s.indicator hS₄
  have hsum_int : ∫ p, f p ∂μ₂ =
      ∫ p, S₁.indicator f p ∂μ₂ + ∫ p, S₂.indicator f p ∂μ₂ +
        ∫ p, S₃.indicator f p ∂μ₂ + ∫ p, S₄.indicator f p ∂μ₂ := by
    calc ∫ p, f p ∂μ₂
      _ = ∫ p, S₁.indicator f p + S₂.indicator f p + S₃.indicator f p +
            S₄.indicator f p ∂μ₂ := integral_congr_ae (Eventually.of_forall hsplit)
      _ = _ := by
          have hi12 : Integrable (fun p ↦ S₁.indicator f p + S₂.indicator f p) μ₂ := hi1.add hi2
          have hi123 : Integrable
              (fun p ↦ S₁.indicator f p + S₂.indicator f p + S₃.indicator f p) μ₂ :=
            hi12.add hi3
          rw [integral_add hi123 hi4, integral_add hi12 hi3, integral_add hi1 hi2]
  have hval1 : ∫ p, S₁.indicator f p ∂μ₂ = μ.real A ^ 2 := by
    rw [integral_indicator hS₁]
    have hconst : ∫ p in S₁, f p ∂μ₂ = ∫ _ in S₁, (1 : ℝ) ∂μ₂ :=
      setIntegral_congr_fun hS₁ fun p hp ↦ by
        rw [Set.mem_prod] at hp
        dsimp [f, pairStepProb]
        split_ifs
        · simp [hp.1]
        · simp [hp.2]
        · simp [hp.1, hp.2]
    rw [hconst, setIntegral_const, smul_eq_mul, mul_one, measureReal_def, Measure.prod_prod,
      ENNReal.toReal_mul, ← sq]; rfl
  have hval4 : ∫ p, S₄.indicator f p ∂μ₂ = 0 := by
    rw [integral_indicator hS₄]
    exact setIntegral_eq_zero_of_forall_eq_zero fun p hp ↦ by
      rw [Set.mem_prod, Set.mem_compl_iff, Set.mem_compl_iff] at hp
      dsimp [f, pairStepProb]
      split_ifs
      · simp [hp.1]
      · simp [hp.2]
      · simp [hp.1, hp.2]
  have hval3 : ∫ p, S₃.indicator f p ∂μ₂ = ∫ p in S₂, f p ∂μ₂ := by
    have hmp : MeasurePreserving Prod.swap μ₂ μ₂ := Measure.measurePreserving_swap
    conv_lhs => rw [← hmp.map_eq, integral_map measurable_swap.aemeasurable
      (hi3.aestronglyMeasurable.mono_ac (by rw [hmp.map_eq]))]
    rw [← integral_indicator hS₂]
    refine integral_congr_ae (Eventually.of_forall fun p ↦ ?_)
    dsimp only [f]
    have hmem : p.swap ∈ S₃ ↔ p ∈ S₂ := by simp [S₂, S₃, and_comm]
    by_cases hp : p ∈ S₂
    · rw [Set.indicator_of_mem (hmem.mpr hp), Set.indicator_of_mem hp]
      exact pairStepProb_swap A s p.1 p.2
    · rw [Set.indicator_of_notMem (mt hmem.mp hp), Set.indicator_of_notMem hp]
  rw [hsum_int, hval1, hval4, add_zero, integral_indicator hS₂, hval3]; ring

private lemma bind_nearestKernel_one_two_real_eq (θ : ProbabilityMeasure unitInterval)
    {A : Set unitInterval} (hA : MeasurableSet A) :
    ((θ : Measure unitInterval).bind (nearestKernel θ 1 2)).real A =
      (θ : Measure unitInterval).real A ^ 2 +
        2 * ∫ s, ∫ p in A ×ˢ Aᶜ, pairStepProb A s p.1 p.2
          ∂((θ : Measure unitInterval).prod (θ : Measure unitInterval))
          ∂(θ : Measure unitInterval) := by
  let μ : Measure unitInterval := (θ : Measure unitInterval)
  let g : unitInterval → ℝ := fun s ↦ ∫ p in A ×ˢ Aᶜ, pairStepProb A s p.1 p.2 ∂(μ.prod μ)
  have hmeas_ker : Measurable fun s ↦ (nearestKernel θ 1 2 s).real A :=
    ((nearestKernel θ 1 2).measurable_coe hA).ennreal_toReal
  have hint_ker : Integrable (fun s ↦ (nearestKernel θ 1 2 s).real A) μ :=
    Integrable.of_bound hmeas_ker.stronglyMeasurable.aestronglyMeasurable 1
      (Eventually.of_forall fun s ↦ by
        rw [Real.norm_of_nonneg measureReal_nonneg, measureReal_def, ← ENNReal.toReal_one]
        exact ENNReal.toReal_mono ENNReal.one_ne_top prob_le_one)
  have hint_g : Integrable g μ := by
    have hg_eq : g = fun s ↦ ((nearestKernel θ 1 2 s).real A - μ.real A ^ 2) / 2 := by
      ext s; rw [nearestKernel_one_two_real_eq θ hA s]; dsimp [g]; ring
    rw [hg_eq]; exact (hint_ker.sub (integrable_const _)).div_const 2
  have hbind : (μ.bind (nearestKernel θ 1 2)).real A =
      ∫ s, (nearestKernel θ 1 2 s).real A ∂μ := by
    rw [measureReal_def, Measure.bind_apply hA (Kernel.aemeasurable _)]
    have hlint : ∫⁻ s, nearestKernel θ 1 2 s A ∂μ =
        ∫⁻ s, ENNReal.ofReal ((nearestKernel θ 1 2 s).real A) ∂μ :=
      lintegral_congr fun s ↦ (ofReal_measureReal).symm
    rw [hlint, ← ofReal_integral_eq_lintegral_ofReal hint_ker
        (Eventually.of_forall fun _ ↦ measureReal_nonneg),
      ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ measureReal_nonneg)]
  have hint_eq : ∫ s, (nearestKernel θ 1 2 s).real A ∂μ = ∫ s, (μ.real A ^ 2 + 2 * g s) ∂μ :=
    integral_congr_ae (Eventually.of_forall fun s ↦ nearestKernel_one_two_real_eq θ hA s)
  rw [hbind, hint_eq, integral_add (integrable_const _) (hint_g.const_mul 2),
    integral_const, smul_eq_mul, probReal_univ, one_mul, integral_const_mul]

/-- Any non-Dirac $\pi_{1,2}$-invariant probability measure on `unitInterval` assigns strictly
positive mass to the left endpoint `sInf (Measure.support θ)`. -/
theorem sInf_atom_pos_of_invariant_one_two (θ : ProbabilityMeasure unitInterval)
    (h12 : nearestStationary θ 1 2 = θ)
    (hab : sInf (Measure.support (θ : Measure unitInterval)) <
      sSup (Measure.support (θ : Measure unitInterval))) :
    0 < (θ : Measure unitInterval) {sInf (Measure.support (θ : Measure unitInterval))} := by
  let μ : Measure unitInterval := (θ : Measure unitInterval)
  let a := sInf (Measure.support μ); let b := sSup (Measure.support μ)
  change a < b at hab
  by_contra hzero
  have ha0 : μ {a} = 0 := le_bot_iff.mp (not_lt.mp hzero)
  have hinv : μ.bind (nearestKernel θ 1 2) = μ := by
    simpa only [h12] using
      (nearestStationary_invariant θ (j := 1) (k := 2) (by decide) (by decide) (by decide)).def
  have hμ_le_one : ∀ S : Set unitInterval, μ.real S ≤ 1 := fun S ↦ by
    rw [measureReal_def, ← ENNReal.toReal_one]
    exact ENNReal.toReal_mono ENNReal.one_ne_top prob_le_one
  let xSeq : ℕ → unitInterval := fun n ↦
    ⟨(a : ℝ) + ((b : ℝ) - (a : ℝ)) / ((n : ℝ) + 3),
      by have := a.2.1; have : (0 : ℝ) < b - a := sub_pos.mpr hab; positivity,
      by have hdiv : ((b : ℝ) - a) / ((n : ℝ) + 3) ≤ b - a :=
           div_le_self (sub_nonneg.mpr hab.le) (by linarith)
         linarith [b.2.2]⟩
  have hx_gt : ∀ n : ℕ, a < xSeq n := fun n ↦ by
    change (a : ℝ) < (a : ℝ) + ((b : ℝ) - a) / ((n : ℝ) + 3)
    have : (0 : ℝ) < b - a := sub_pos.mpr hab
    have : (0 : ℝ) < ((b : ℝ) - a) / ((n : ℝ) + 3) := by positivity
    linarith
  have hx_le_mid : ∀ n : ℕ, (xSeq n : ℝ) ≤ ((a : ℝ) + (b : ℝ)) / 2 := fun n ↦ by
    change (a : ℝ) + ((b : ℝ) - a) / ((n : ℝ) + 3) ≤ ((a : ℝ) + (b : ℝ)) / 2
    have := div_le_div_of_nonneg_left (sub_nonneg.mpr (Subtype.coe_le_coe.mpr hab.le))
      (by norm_num) (by linarith : (2 : ℝ) ≤ n + 3)
    linarith
  have hx_anti : Antitone xSeq := fun m n hmn ↦ by
    change (a : ℝ) + ((b : ℝ) - a) / ((n : ℝ) + 3) ≤ (a : ℝ) + ((b : ℝ) - a) / ((m : ℝ) + 3)
    have hle : (m : ℝ) + 3 ≤ (n : ℝ) + 3 := by exact_mod_cast Nat.add_le_add_right hmn 3
    linarith [div_le_div_of_nonneg_left (sub_nonneg.mpr (Subtype.coe_le_coe.mpr hab.le))
      (by positivity : (0 : ℝ) < m + 3) hle]
  let m₀ : unitInterval := ⟨((a : ℝ) + 3 * (b : ℝ)) / 4,
    by linarith [a.2.1, b.2.1], by linarith [a.2.2, b.2.2]⟩
  have hm₀_lt : m₀ < b := by
    change ((a : ℝ) + 3 * (b : ℝ)) / 4 < (b : ℝ); linarith [show (a : ℝ) < b from hab]
  let J₀ := Set.Ioc m₀ b; let c : ℝ := μ.real J₀
  have hc_pos : 0 < c :=
    ENNReal.toReal_pos (measure_Ioc_pos_of_lt_sSup θ hm₀_lt).ne' (measure_ne_top _ _)
  have hcompl := measure_Icc_compl_sInf_sSup_eq_zero θ
  have hIcc_ae : (Set.Icc a b : Set unitInterval) =ᵐ[μ] Set.univ := ae_eq_univ.mpr hcompl
  have hstep : ∀ n : ℕ, c ^ 2 ≤ μ.real (Set.Icc a (xSeq n)) := fun n ↦ by
    let x := xSeq n; let A := Set.Icc a x; let B := Set.Ioc x b; let q : ℝ := μ.real A
    have hq_pos : 0 < q := ENNReal.toReal_pos ((measure_Ico_pos_of_sInf_lt θ (hx_gt n)).trans_le
      (measure_mono Set.Ico_subset_Icc_self)).ne' (measure_ne_top _ _)
    have hA_meas : MeasurableSet A := measurableSet_Icc
    have hB_meas : MeasurableSet B := measurableSet_Ioc
    have hAB_disj : Disjoint A B := Set.disjoint_left.mpr fun z hz1 hz2 ↦ hz2.1.not_ge hz1.2
    have hAB_union : A ∪ B = Set.Icc a b := by
      ext z; simp only [A, B, Set.mem_union, Set.mem_Icc, Set.mem_Ioc]
      have hxb : (x : ℝ) < b := by linarith [hx_le_mid n, show (a : ℝ) < b from hab]
      exact ⟨fun h ↦ h.elim (fun ⟨ha, hx⟩ ↦ ⟨ha, hx.trans hxb.le⟩)
          (fun ⟨hx, hb⟩ ↦ ⟨(hx_gt n).le.trans hx.le, hb⟩),
        fun ⟨ha, hb⟩ ↦ if hzx : z ≤ x then Or.inl ⟨ha, hzx⟩ else Or.inr ⟨lt_of_not_ge hzx, hb⟩⟩
    have hAc_ae : (Aᶜ : Set unitInterval) =ᵐ[μ] B := by
      rw [ae_eq_set]
      refine ⟨measure_mono_null (fun z hz ↦ fun hzI ↦ ?_) hcompl,
        measure_mono_null (fun z hz ↦ ?_) measure_empty⟩
      · rcases hAB_union ▸ hzI with hzA | hzB
        · exact hz.1 hzA
        · exact hz.2 hzB
      · exact hAB_disj.notMem_of_mem_right hz.1 (not_not.mp hz.2)
    have hB_real : μ.real B = 1 - q := by
      have hu := measureReal_union hAB_disj hB_meas (μ := μ)
      rw [hAB_union, measureReal_Icc_sInf_sSup_eq_one] at hu; linarith
    have hbind_eq := bind_nearestKernel_one_two_real_eq θ hA_meas
    rw [hinv] at hbind_eq
    let g : unitInterval → ℝ := fun s ↦ ∫ p in A ×ˢ Aᶜ, pairStepProb A s p.1 p.2 ∂(μ.prod μ)
    have hg_int : Integrable g μ := by
      have hsub : g = fun s ↦ ((nearestKernel θ 1 2 s).real A - μ.real A ^ 2) / 2 := by
        ext s; rw [nearestKernel_one_two_real_eq θ hA_meas s]; dsimp [g]; ring
      rw [hsub]
      have hmeas_k : Measurable fun s ↦ (nearestKernel θ 1 2 s).real A :=
        ((nearestKernel θ 1 2).measurable_coe hA_meas).ennreal_toReal
      refine ((Integrable.of_bound hmeas_k.stronglyMeasurable.aestronglyMeasurable 1
        (Eventually.of_forall fun s ↦ ?_)).sub (integrable_const _)).div_const 2
      rw [Real.norm_of_nonneg measureReal_nonneg, measureReal_def, ← ENNReal.toReal_one]
      exact ENNReal.toReal_mono ENNReal.one_ne_top prob_le_one
    have houter_split : ∫ s, g s ∂μ = ∫ s in A, g s ∂μ + ∫ s in B, g s ∂μ := by
      rw [← setIntegral_univ (f := g) (μ := μ), ← setIntegral_congr_set hIcc_ae,
        ← hAB_union, setIntegral_union hAB_disj hB_meas hg_int.integrableOn hg_int.integrableOn]
    have hprod_Ac_ae : (A ×ˢ Aᶜ : Set (unitInterval × unitInterval)) =ᵐ[μ.prod μ] A ×ˢ B := by
      rw [ae_eq_set]
      constructor
      · have hsub : (A ×ˢ Aᶜ : Set (unitInterval × unitInterval)) \ (A ×ˢ B) ⊆
            Set.univ ×ˢ (Aᶜ \ B) := fun ⟨_, y₂⟩ ⟨h1, h2⟩ ↦ ⟨trivial, h1.2, fun hy ↦ h2 ⟨h1.1, hy⟩⟩
        refine measure_mono_null hsub ?_
        rw [Measure.prod_prod, (ae_eq_set.mp hAc_ae).1, mul_zero]
      · have hsub : (A ×ˢ B : Set (unitInterval × unitInterval)) \ (A ×ˢ Aᶜ) ⊆
            Set.univ ×ˢ (B \ Aᶜ) := fun ⟨_, y₂⟩ ⟨h1, h2⟩ ↦ ⟨trivial, h1.2, fun hy ↦ h2 ⟨h1.1, hy⟩⟩
        refine measure_mono_null hsub ?_
        rw [Measure.prod_prod, (ae_eq_set.mp hAc_ae).2, mul_zero]
    have hprod_Ac : (μ.prod μ).restrict (A ×ˢ Aᶜ) = (μ.prod μ).restrict (A ×ˢ B) :=
      Measure.restrict_congr_set hprod_Ac_ae
    have hg_A : ∫ s in A, g s ∂μ ≤ q ^ 2 * (1 - q) := by
      have hpt : ∀ s ∈ A, g s ≤ q * (1 - q) := fun s _ ↦ by
        dsimp [g]; rw [hprod_Ac]
        calc ∫ p in A ×ˢ B, pairStepProb A s p.1 p.2 ∂(μ.prod μ)
          _ ≤ ∫ _ in A ×ˢ B, (1 : ℝ) ∂(μ.prod μ) :=
              setIntegral_mono_on (integrable_pairStepProb_comp (μ.prod μ) hA_meas
                  measurable_prodMk_left (φ := fun p ↦ (s, p))).integrableOn
                (integrable_const _).integrableOn (hA_meas.prod hB_meas)
                fun p _ ↦ pairStepProb_le_one A s p.1 p.2
          _ = q * (1 - q) := by
              rw [setIntegral_const, smul_eq_mul, mul_one, measureReal_def, Measure.prod_prod,
                ENNReal.toReal_mul]; change μ.real A * μ.real B = _; rw [hB_real]
      calc ∫ s in A, g s ∂μ
        _ ≤ ∫ _ in A, (q * (1 - q)) ∂μ :=
            setIntegral_mono_on hg_int.integrableOn (integrable_const _).integrableOn hA_meas hpt
        _ = q ^ 2 * (1 - q) := by
            rw [setIntegral_const, smul_eq_mul]; change q * (q * (1 - q)) = _; ring
    have hJ₀_meas : MeasurableSet J₀ := measurableSet_Ioc
    have hJ₀_sub_B : J₀ ⊆ B := fun z hz ↦ ⟨by
      change (x : ℝ) < (z : ℝ); linarith [hx_le_mid n, show ((a : ℝ) + 3 * b) / 4 < z from hz.1,
        show (a : ℝ) < b from hab], hz.2⟩
    have hpair_le_one : ∀ y₁ ∈ A, ∀ s ∈ B, ∀ y₂ ∈ B,
        pairStepProb A s y₁ y₂ + pairStepProb A y₂ y₁ s ≤ 1 := by
      intro y₁ hy₁ s hs y₂ hy₂
      have hs_nA : s ∉ A := fun h ↦ hs.1.not_ge h.2
      have hy₂_nA : y₂ ∉ A := fun h ↦ hy₂.1.not_ge h.2
      have hy₁_le : (y₁ : ℝ) ≤ x := Subtype.coe_le_coe.mpr hy₁.2
      have hxs : (x : ℝ) < s := hs.1; have hxy₂ : (x : ℝ) < y₂ := hy₂.1
      rcases le_or_gt s y₂ with hsy | hys
      · have hsy' : (s : ℝ) ≤ y₂ := Subtype.coe_le_coe.mpr hsy
        have hdist : dist y₂ s < dist y₂ y₁ := by
          rw [Subtype.dist_eq, Real.dist_eq, Subtype.dist_eq, Real.dist_eq,
            abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; linarith
        have hz : pairStepProb A y₂ y₁ s = 0 := by
          dsimp [pairStepProb]
          rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hdist.not_gt),
            ite_eq_left_iff.mpr (fun h ↦ absurd hdist h), Set.indicator_of_notMem hs_nA]
        linarith [pairStepProb_le_one A s y₁ y₂]
      · have hys' : (y₂ : ℝ) < s := hys
        have hdist : dist s y₂ < dist s y₁ := by
          rw [Subtype.dist_eq, Real.dist_eq, Subtype.dist_eq, Real.dist_eq,
            abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; linarith
        have hz : pairStepProb A s y₁ y₂ = 0 := by
          dsimp [pairStepProb]
          rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hdist.not_gt),
            ite_eq_left_iff.mpr (fun h ↦ absurd hdist h), Set.indicator_of_notMem hy₂_nA]
        linarith [pairStepProb_le_one A y₂ y₁ s]
    have hpair_zero_J₀ : ∀ y₁ ∈ A, ∀ s ∈ J₀, ∀ y₂ ∈ J₀,
        pairStepProb A s y₁ y₂ + pairStepProb A y₂ y₁ s = 0 := by
      intro y₁ hy₁ s hs y₂ hy₂
      have hsB := hJ₀_sub_B hs; have hy₂B := hJ₀_sub_B hy₂
      have hs_nA : s ∉ A := fun h ↦ hsB.1.not_ge h.2
      have hy₂_nA : y₂ ∉ A := fun h ↦ hy₂B.1.not_ge h.2
      have hy₁_le : (y₁ : ℝ) ≤ ((a : ℝ) + b) / 2 :=
        (Subtype.coe_le_coe.mpr hy₁.2).trans (hx_le_mid n)
      have hs1 : ((a : ℝ) + 3 * b) / 4 < s := hs.1; have hs2 : (s : ℝ) ≤ b := hs.2
      have hy1 : ((a : ℝ) + 3 * b) / 4 < y₂ := hy₂.1; have hy2 : (y₂ : ℝ) ≤ b := hy₂.2
      have hd_sy₂ : dist s y₂ < ((b : ℝ) - a) / 4 := by
        rw [Subtype.dist_eq, Real.dist_eq, abs_lt]; constructor <;> linarith
      have hd_sy₁ : ((b : ℝ) - a) / 4 < dist s y₁ := by
        rw [Subtype.dist_eq, Real.dist_eq, abs_of_nonneg (by linarith)]; linarith
      have hd_y₂y₁ : ((b : ℝ) - a) / 4 < dist y₂ y₁ := by
        rw [Subtype.dist_eq, Real.dist_eq, abs_of_nonneg (by linarith)]; linarith
      have h1 := hd_sy₂.trans hd_sy₁; have h2 := (dist_comm y₂ s ▸ hd_sy₂).trans hd_y₂y₁
      have hz1 : pairStepProb A s y₁ y₂ = 0 := by
        dsimp [pairStepProb]
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h1.not_gt),
          ite_eq_left_iff.mpr (fun h ↦ absurd h1 h), Set.indicator_of_notMem hy₂_nA]
      have hz2 : pairStepProb A y₂ y₁ s = 0 := by
        dsimp [pairStepProb]
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h2.not_gt),
          ite_eq_left_iff.mpr (fun h ↦ absurd h2 h), Set.indicator_of_notMem hs_nA]
      rw [hz1, hz2, add_zero]
    have h_int_B_eq : ∫ s in B, g s ∂μ =
        ∫ y₁ in A, (∫ p in B ×ˢ B, pairStepProb A p.1 y₁ p.2 ∂(μ.prod μ)) ∂μ := by
      have h1 : ∀ s : unitInterval, g s =
          ∫ y₁ in A, (∫ y₂ in B, pairStepProb A s y₁ y₂ ∂μ) ∂μ := fun s ↦ by
        dsimp [g]; rw [hprod_Ac]
        exact setIntegral_prod (fun p : unitInterval × unitInterval ↦ pairStepProb A s p.1 p.2)
          (integrable_pairStepProb_comp (μ.prod μ) hA_meas measurable_prodMk_left
            (φ := fun p ↦ (s, p))).integrableOn
      have h2 : ∫ s in B, (∫ y₁ in A, (∫ y₂ in B, pairStepProb A s y₁ y₂ ∂μ) ∂μ) ∂μ =
          ∫ y₁ in A, (∫ s in B, (∫ y₂ in B, pairStepProb A s y₁ y₂ ∂μ) ∂μ) ∂μ := by
        have h_uc : StronglyMeasurable
            (Function.uncurry
              fun s y₁ : unitInterval ↦ ∫ y₂ in B, pairStepProb A s y₁ y₂ ∂μ) := by
          change StronglyMeasurable fun p : unitInterval × unitInterval ↦
            ∫ y₂ in B, pairStepProb A p.1 p.2 y₂ ∂μ
          exact ((measurable_pairStepProb hA_meas).comp
            ((measurable_fst.comp measurable_fst).prodMk
              ((measurable_snd.comp measurable_fst).prodMk
                measurable_snd))).stronglyMeasurable.integral_prod_right'
        refine integral_integral_swap (Integrable.of_bound h_uc.aestronglyMeasurable 1
          (Eventually.of_forall fun p ↦ ?_))
        have hnn : 0 ≤ ∫ y₂ in B, pairStepProb A p.1 p.2 y₂ ∂μ :=
          setIntegral_nonneg hB_meas fun _ _ ↦ pairStepProb_nonneg _ _ _ _
        simp only [Function.uncurry, Real.norm_eq_abs, abs_of_nonneg hnn]
        calc ∫ y₂ in B, pairStepProb A p.1 p.2 y₂ ∂μ
          _ ≤ ∫ _ in B, (1 : ℝ) ∂μ := setIntegral_mono_on (integrable_pairStepProb_comp μ hA_meas
                (measurable_const.prodMk (measurable_const.prodMk measurable_id))
                (φ := fun y₂ ↦ (p.1, p.2, y₂))).integrableOn
              (integrable_const _).integrableOn hB_meas fun _ _ ↦ pairStepProb_le_one _ _ _ _
          _ ≤ 1 := by rw [setIntegral_const, smul_eq_mul, mul_one]; exact hμ_le_one B
      simp_rw [h1]; rw [h2]
      refine setIntegral_congr_fun hA_meas fun y₁ _ ↦ ?_
      exact (setIntegral_prod (fun p : unitInterval × unitInterval ↦ pairStepProb A p.1 y₁ p.2)
        (integrable_pairStepProb_comp (μ.prod μ) hA_meas
          (measurable_fst.prodMk (measurable_const.prodMk measurable_snd))
          (φ := fun p ↦ (p.1, y₁, p.2))).integrableOn).symm
    have h_inner_bound : ∀ y₁ ∈ A,
        ∫ p in B ×ˢ B, (pairStepProb A p.1 y₁ p.2 + pairStepProb A p.2 y₁ p.1) ∂(μ.prod μ) ≤
          (1 - q) ^ 2 - c ^ 2 := by
      intro y₁ hy₁
      let D : Set (unitInterval × unitInterval) := (B ×ˢ B) \ (J₀ ×ˢ J₀)
      have hD_meas : MeasurableSet D := (hB_meas.prod hB_meas).diff (hJ₀_meas.prod hJ₀_meas)
      have hi1 := (integrable_pairStepProb_comp (μ.prod μ) hA_meas
        (measurable_fst.prodMk (measurable_const.prodMk measurable_snd))
        (φ := fun p ↦ (p.1, y₁, p.2))).add (integrable_pairStepProb_comp (μ.prod μ) hA_meas
        (measurable_snd.prodMk (measurable_const.prodMk measurable_fst))
        (φ := fun p ↦ (p.2, y₁, p.1)))
      have hi2 : IntegrableOn (D.indicator (1 : unitInterval × unitInterval → ℝ))
          (B ×ˢ B) (μ.prod μ) := ((integrable_const (1 : ℝ)).indicator hD_meas).integrableOn
      have hpt : ∀ p ∈ B ×ˢ B, pairStepProb A p.1 y₁ p.2 + pairStepProb A p.2 y₁ p.1 ≤
            D.indicator (1 : unitInterval × unitInterval → ℝ) p := fun p hp ↦ by
        rw [Set.mem_prod] at hp
        by_cases hpJ : p ∈ J₀ ×ˢ J₀
        · have hpD : p ∉ D := fun h ↦ ((Set.mem_sdiff p).mp h).2 hpJ
          rw [Set.mem_prod] at hpJ
          rw [Set.indicator_of_notMem hpD, hpair_zero_J₀ y₁ hy₁ p.1 hpJ.1 p.2 hpJ.2]
        · have hpD : p ∈ D := (Set.mem_sdiff p).mpr ⟨Set.mem_prod.mpr hp, hpJ⟩
          rw [Set.indicator_of_mem hpD, Pi.one_apply]
          exact hpair_le_one y₁ hy₁ p.1 hp.1 p.2 hp.2
      calc ∫ p in B ×ˢ B, (pairStepProb A p.1 y₁ p.2 + pairStepProb A p.2 y₁ p.1) ∂(μ.prod μ)
        _ ≤ ∫ p in B ×ˢ B, D.indicator (1 : unitInterval × unitInterval → ℝ) p ∂(μ.prod μ) :=
            setIntegral_mono_on hi1.integrableOn hi2 (hB_meas.prod hB_meas) hpt
        _ = (μ.prod μ).real D := by
            rw [← integral_indicator (hB_meas.prod hB_meas), Set.indicator_indicator,
              Set.inter_eq_right.mpr Set.sdiff_subset, integral_indicator_one hD_meas]
        _ = (μ.prod μ).real (B ×ˢ B) - (μ.prod μ).real (J₀ ×ˢ J₀) :=
            measureReal_sdiff (Set.prod_mono hJ₀_sub_B hJ₀_sub_B) (hJ₀_meas.prod hJ₀_meas)
        _ = (1 - q) ^ 2 - c ^ 2 := by
            rw [measureReal_def, Measure.prod_prod, ENNReal.toReal_mul, ← sq,
              measureReal_def, Measure.prod_prod, ENNReal.toReal_mul, ← sq]
            change μ.real B ^ 2 - μ.real J₀ ^ 2 = _; rw [hB_real]
    have hg_B : 2 * ∫ s in B, g s ∂μ ≤ q * ((1 - q) ^ 2 - c ^ 2) := by
      have h_single : ∀ y₁ ∈ A,
          ∫ p in B ×ˢ B, pairStepProb A p.1 y₁ p.2 ∂(μ.prod μ) ≤ ((1 - q) ^ 2 - c ^ 2) / 2 := by
        intro y₁ hy₁
        have hpre : Prod.swap ⁻¹' (B ×ˢ B) = B ×ˢ B := by ext ⟨_, _⟩; simp
        have hswap := (Measure.measurePreserving_swap (μ := μ) (ν := μ)).setIntegral_preimage_emb
          MeasurableEquiv.prodComm.measurableEmbedding
          (fun p : unitInterval × unitInterval ↦ pairStepProb A p.1 y₁ p.2) (B ×ˢ B)
        rw [hpre] at hswap
        have hi_a := (integrable_pairStepProb_comp (μ.prod μ) hA_meas
          (measurable_fst.prodMk (measurable_const.prodMk measurable_snd))
          (φ := fun p ↦ (p.1, y₁, p.2))).integrableOn (s := B ×ˢ B)
        have hi_b := (integrable_pairStepProb_comp (μ.prod μ) hA_meas
          (measurable_snd.prodMk (measurable_const.prodMk measurable_fst))
          (φ := fun p ↦ (p.2, y₁, p.1))).integrableOn (s := B ×ˢ B)
        have hsum : 2 * ∫ p in B ×ˢ B, pairStepProb A p.1 y₁ p.2 ∂(μ.prod μ) =
            ∫ p in B ×ˢ B,
              (pairStepProb A p.1 y₁ p.2 + pairStepProb A p.2 y₁ p.1) ∂(μ.prod μ) := by
          rw [two_mul]; conv_lhs => arg 2; rw [← hswap]
          exact (integral_add hi_a hi_b).symm
        linarith [h_inner_bound y₁ hy₁]
      have h_sint : IntegrableOn (fun y₁ : unitInterval ↦
          ∫ p in B ×ˢ B, pairStepProb A p.1 y₁ p.2 ∂(μ.prod μ)) A μ := by
        have hm : StronglyMeasurable
            fun y₁ ↦ ∫ p in B ×ˢ B, pairStepProb A p.1 y₁ p.2 ∂(μ.prod μ) :=
          ((measurable_pairStepProb hA_meas).comp ((measurable_fst.comp measurable_snd).prodMk
            (measurable_fst.prodMk
              (measurable_snd.comp measurable_snd)))).stronglyMeasurable.integral_prod_right'
        refine (Integrable.of_bound hm.aestronglyMeasurable 1
          (Eventually.of_forall fun y₁ ↦ ?_)).integrableOn
        have hnn : 0 ≤ ∫ p in B ×ˢ B, pairStepProb A p.1 y₁ p.2 ∂(μ.prod μ) :=
          setIntegral_nonneg (hB_meas.prod hB_meas) fun _ _ ↦ pairStepProb_nonneg _ _ _ _
        rw [Real.norm_of_nonneg hnn]
        calc ∫ p in B ×ˢ B, pairStepProb A p.1 y₁ p.2 ∂(μ.prod μ)
          _ ≤ ∫ _ in B ×ˢ B, (1 : ℝ) ∂(μ.prod μ) := setIntegral_mono_on
              (integrable_pairStepProb_comp (μ.prod μ) hA_meas
                (measurable_fst.prodMk (measurable_const.prodMk measurable_snd))
                (φ := fun p ↦ (p.1, y₁, p.2))).integrableOn
              (integrable_const _).integrableOn (hB_meas.prod hB_meas)
              fun _ _ ↦ pairStepProb_le_one _ _ _ _
          _ ≤ 1 := by
              rw [setIntegral_const, smul_eq_mul, mul_one, measureReal_def, Measure.prod_prod,
                ENNReal.toReal_mul]
              exact (mul_le_mul (hμ_le_one B) (hμ_le_one B) measureReal_nonneg
                zero_le_one).trans_eq (one_mul 1)
      calc 2 * ∫ s in B, g s ∂μ
        _ = 2 * ∫ y₁ in A, (∫ p in B ×ˢ B, pairStepProb A p.1 y₁ p.2 ∂(μ.prod μ)) ∂μ := by
            rw [h_int_B_eq]
        _ ≤ 2 * ∫ _ in A, (((1 - q) ^ 2 - c ^ 2) / 2) ∂μ := by
            linarith [setIntegral_mono_on h_sint
              (integrable_const _).integrableOn hA_meas h_single]
        _ = q * ((1 - q) ^ 2 - c ^ 2) := by rw [setIntegral_const, smul_eq_mul]; ring
    change q = q ^ 2 + 2 * ∫ s, g s ∂μ at hbind_eq
    rw [houter_split] at hbind_eq
    have hq_ineq : q ≤ q * (1 + q - q ^ 2 - c ^ 2) := by linarith [hg_A, hg_B]
    have h1_le : 1 ≤ 1 + q - q ^ 2 - c ^ 2 :=
      (mul_le_mul_iff_of_pos_left hq_pos).mp (by simpa only [mul_one] using hq_ineq)
    nlinarith [sq_nonneg q]
  have hinter_eq : (⋂ n : ℕ, Set.Icc a (xSeq n)) = {a} := by
    ext z; simp only [Set.mem_iInter, Set.mem_Icc, Set.mem_singleton_iff]
    refine ⟨fun hz ↦ le_antisymm ?_ (hz 0).1, fun hza n ↦ ⟨hza.ge, hza ▸ (hx_gt n).le⟩⟩
    have htend : Tendsto (fun n : ℕ ↦ (a : ℝ) + ((b : ℝ) - a) / ((n : ℝ) + 3))
        atTop (𝓝 (a : ℝ)) := by
      have h0 : Tendsto (fun n : ℕ ↦ ((b : ℝ) - a) / ((n : ℝ) + 3)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      simpa using tendsto_const_nhds.add h0
    exact Subtype.coe_le_coe.mp (le_of_tendsto_of_tendsto tendsto_const_nhds htend
      (Eventually.of_forall fun n ↦ (hz n).2))
  have htend_meas : Tendsto (fun n : ℕ ↦ μ (Set.Icc a (xSeq n))) atTop (𝓝 0) := by
    have h := tendsto_measure_iInter_atTop (s := fun n ↦ Set.Icc a (xSeq n))
      (fun _ ↦ measurableSet_Icc.nullMeasurableSet)
      (fun _ _ hmn ↦ Set.Icc_subset_Icc_right (hx_anti hmn)) ⟨0, measure_ne_top μ _⟩
    rwa [hinter_eq, ha0] at h
  have hc2_le : c ^ 2 ≤ 0 := le_of_tendsto_of_tendsto tendsto_const_nhds
    ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp htend_meas) (Eventually.of_forall hstep)
  nlinarith [sq_pos_of_pos hc_pos]

private lemma nearestStationary_map_of_isometry_to {S' S : Type*} [PseudoMetricSpace S']
    [PseudoMetricSpace S] [SecondCountableTopology S'] [SecondCountableTopology S]
    [MeasurableSpace S'] [MeasurableSpace S] [BorelSpace S'] [BorelSpace S]
    {θ' : ProbabilityMeasure S'} {θ : ProbabilityMeasure S} {ι : S' → S}
    (hι : Isometry ι) (hmap : θ'.map ι = θ) (j k : ℕ) :
    (nearestStationary θ' j k).map ι = nearestStationary θ j k := by
  by_cases h : 1 ≤ j ∧ j ≤ k ∧ 2 ≤ k
  · refine eq_nearestStationary_of_invariant θ h.1 h.2.1 h.2.2 ?_
    rw [Kernel.Invariant, ProbabilityMeasure.toMeasure_map]
    have hpi : (nearestStationary θ' j k : Measure S').bind (nearestKernel θ' j k) =
        nearestStationary θ' j k := (nearestStationary_invariant θ' h.1 h.2.1 h.2.2).def
    calc ((nearestStationary θ' j k : Measure S').map ι).bind (nearestKernel θ j k)
      _ = (nearestStationary θ' j k : Measure S').bind fun s ↦ nearestKernel θ j k (ι s) :=
          Measure.bind_map hι.continuous.aemeasurable (Kernel.aemeasurable _)
      _ = (nearestStationary θ' j k : Measure S').bind fun s ↦
          (nearestKernel θ' j k s).map ι := by
          simp_rw [nearestKernel_map_of_isometry_to hι hmap j k]
      _ = ((nearestStationary θ' j k : Measure S').bind (nearestKernel θ' j k)).map ι :=
          (Measure.map_bind (Kernel.aemeasurable _) hι.continuous.aemeasurable).symm
      _ = (nearestStationary θ' j k : Measure S').map ι := by rw [hpi]
  · rw [nearestStationary_of_not θ h, nearestStationary_of_not θ' h, hmap]

private lemma unitIntervalReflect_map_invol (θ : ProbabilityMeasure unitInterval) :
    (θ.map unitIntervalReflect).map unitIntervalReflect = θ := by
  apply ProbabilityMeasure.toMeasure_injective
  have hmeas : Measurable unitIntervalReflect :=
    isometry_unitIntervalReflect.continuous.measurable
  rw [ProbabilityMeasure.toMeasure_map, ProbabilityMeasure.toMeasure_map,
    Measure.map_map hmeas hmeas, show unitIntervalReflect ∘ unitIntervalReflect = id from
      funext unitIntervalReflect_symm, Measure.map_id]

private lemma isOmnipresent_map_unitIntervalReflect {θ : ProbabilityMeasure unitInterval}
    (hθ : IsOmnipresent (θ.map unitIntervalReflect)) : IsOmnipresent θ := by
  rw [isOmnipresent_iff] at hθ ⊢
  rw [← unitIntervalReflect_map_invol θ]
  have hmeas : Measurable unitIntervalReflect :=
    isometry_unitIntervalReflect.continuous.measurable
  rcases hθ with ⟨s, hs⟩ | ⟨s₁, s₂, hs⟩
  · refine Or.inl ⟨unitIntervalReflect s, ?_⟩
    rw [hs]; apply ProbabilityMeasure.toMeasure_injective
    rw [ProbabilityMeasure.toMeasure_map, coe_diracProb, coe_diracProb, Measure.map_dirac' hmeas]
  · refine Or.inr ⟨unitIntervalReflect s₁, unitIntervalReflect s₂, ?_⟩
    rw [hs]; apply ProbabilityMeasure.toMeasure_injective
    rw [ProbabilityMeasure.toMeasure_map, coe_twoPointProb, coe_twoPointProb,
      Measure.map_smul _ hmeas.aemeasurable, Measure.map_add _ _ hmeas,
      Measure.map_dirac' hmeas, Measure.map_dirac' hmeas]

private lemma lt_unitIntervalReflect_iff (x y : unitInterval) :
    unitIntervalReflect x < unitIntervalReflect y ↔ y < x := by
  rw [← Subtype.coe_lt_coe, ← Subtype.coe_lt_coe,
    coe_unitIntervalReflect, coe_unitIntervalReflect]
  constructor <;> intro h <;> linarith

private lemma singleton_map_unitIntervalReflect (θ : ProbabilityMeasure unitInterval)
    (x : unitInterval) :
    ((θ.map unitIntervalReflect : ProbabilityMeasure unitInterval) : Measure unitInterval)
        {unitIntervalReflect x} =
      (θ : Measure unitInterval) {x} := by
  have hmeas : Measurable unitIntervalReflect :=
    isometry_unitIntervalReflect.continuous.measurable
  rw [ProbabilityMeasure.toMeasure_map, Measure.map_apply hmeas (measurableSet_singleton _)]
  have hpre : unitIntervalReflect ⁻¹' {unitIntervalReflect x} = {x} := by
    ext z; simp only [Set.mem_preimage, Set.mem_singleton_iff]
    exact ⟨fun h ↦ by simpa using congrArg unitIntervalReflect h, fun h ↦ congrArg _ h⟩
  rw [hpre]

/-- Any non-Dirac $\pi_{1,2}$-invariant probability measure on `unitInterval` assigns strictly
positive mass to the right endpoint `sSup (Measure.support θ)`. -/
theorem sSup_atom_pos_of_invariant_one_two (θ : ProbabilityMeasure unitInterval)
    (h12 : nearestStationary θ 1 2 = θ)
    (hab : sInf (Measure.support (θ : Measure unitInterval)) <
      sSup (Measure.support (θ : Measure unitInterval))) :
    0 < (θ : Measure unitInterval) {sSup (Measure.support (θ : Measure unitInterval))} := by
  let θ' := θ.map unitIntervalReflect
  have h12' : nearestStationary θ' 1 2 = θ' := by
    rw [← nearestStationary_map_of_isometry_to isometry_unitIntervalReflect rfl 1 2, h12]
  have hab' : sInf (Measure.support (θ' : Measure unitInterval)) <
      sSup (Measure.support (θ' : Measure unitInterval)) := by
    rw [sInf_support_map_unitIntervalReflect, sSup_support_map_unitIntervalReflect,
      lt_unitIntervalReflect_iff]
    exact hab
  have hpos' := sInf_atom_pos_of_invariant_one_two θ' h12' hab'
  rwa [sInf_support_map_unitIntervalReflect, singleton_map_unitIntervalReflect] at hpos'

private lemma endpoint_step_identity (θ : ProbabilityMeasure unitInterval)
    (h12 : nearestStationary θ 1 2 = θ) {c d : unitInterval} {I : Set unitInterval}
    (hI_meas : MeasurableSet I) (hc_ne : c ≠ d) (hc_not_I : c ∉ I) (hd_not_I : d ∉ I)
    (hc_pos : 0 < (θ : Measure unitInterval).real {c})
    (hcompl : (θ : Measure unitInterval) (({c} ∪ I) ∪ {d})ᶜ = 0)
    (h_dc : ∀ y ∈ I, dist d y < dist d c) :
    1 = 3 * (θ : Measure unitInterval).real {c} - 2 * (θ : Measure unitInterval).real {c} ^ 2 +
      2 * (∫ s in I, ∫ y₂ in I, pairStepProb {c} s c y₂
        ∂(θ : Measure unitInterval) ∂(θ : Measure unitInterval)) +
      2 * (θ : Measure unitInterval).real {d} *
        ∫ s in I, pairStepProb {c} s c d ∂(θ : Measure unitInterval) := by
  let μ : Measure unitInterval := (θ : Measure unitInterval)
  have hc_meas : MeasurableSet ({c} : Set unitInterval) := measurableSet_singleton c
  have hd_meas : MeasurableSet ({d} : Set unitInterval) := measurableSet_singleton d
  have hc_disj_I : Disjoint ({c} : Set unitInterval) I :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦ hc_not_I (Set.mem_singleton_iff.mp h1 ▸ h2)
  have hcI_disj_d : Disjoint ({c} ∪ I) ({d} : Set unitInterval) :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦ by
      rw [Set.mem_singleton_iff.mp h2] at h1
      exact h1.elim (fun h ↦ hc_ne h.symm) hd_not_I
  have hI_disj_d : Disjoint I {d} :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦ hd_not_I (Set.mem_singleton_iff.mp h2 ▸ h1)
  have hsupp_ae : (({c} ∪ I) ∪ {d} : Set unitInterval) =ᵐ[μ] Set.univ := ae_eq_univ.mpr hcompl
  have hCc_ae : (({c} : Set unitInterval)ᶜ : Set unitInterval) =ᵐ[μ] I ∪ {d} := by
    rw [ae_eq_set]
    have hsub1 : ({c} : Set unitInterval)ᶜ \ (I ∪ {d}) ⊆ (({c} ∪ I) ∪ {d})ᶜ := by
      intro z hz hS
      rw [Set.mem_sdiff, Set.mem_compl_iff, Set.mem_union] at hz
      rcases hS with (hz1 | hz2) | hz3
      · exact hz.1 hz1
      · exact hz.2 (Or.inl hz2)
      · exact hz.2 (Or.inr hz3)
    have hsub2 : (I ∪ {d}) \ ({c} : Set unitInterval)ᶜ ⊆ ∅ := by
      intro z hz
      rw [Set.mem_sdiff, Set.mem_compl_iff, not_not, Set.mem_singleton_iff] at hz
      rcases hz.1 with hzI | hzd
      · exact hc_not_I (hz.2 ▸ hzI)
      · exact hc_ne (hz.2 ▸ Set.mem_singleton_iff.mp hzd)
    exact ⟨measure_mono_null hsub1 hcompl, measure_mono_null hsub2 measure_empty⟩
  have hprod_ae :
      (({c} : Set unitInterval) ×ˢ ({c} : Set unitInterval)ᶜ : Set (unitInterval × unitInterval))
        =ᵐ[μ.prod μ] {c} ×ˢ (I ∪ {d}) := by
    rw [ae_eq_set]
    constructor
    · have hsub : (({c} : Set unitInterval) ×ˢ ({c} : Set unitInterval)ᶜ) \ ({c} ×ˢ (I ∪ {d})) ⊆
          Set.univ ×ˢ (({c} : Set unitInterval)ᶜ \ (I ∪ {d})) :=
        fun ⟨_, _⟩ ⟨h1, h2⟩ ↦ ⟨trivial, h1.2, fun hy ↦ h2 ⟨h1.1, hy⟩⟩
      exact measure_mono_null hsub (by rw [Measure.prod_prod, (ae_eq_set.mp hCc_ae).1, mul_zero])
    · have hsub : ({c} ×ˢ (I ∪ {d})) \ (({c} : Set unitInterval) ×ˢ ({c} : Set unitInterval)ᶜ) ⊆
          Set.univ ×ˢ ((I ∪ {d}) \ ({c} : Set unitInterval)ᶜ) :=
        fun ⟨_, _⟩ ⟨h1, h2⟩ ↦ ⟨trivial, h1.2, fun hy ↦ h2 ⟨h1.1, hy⟩⟩
      exact measure_mono_null hsub (by rw [Measure.prod_prod, (ae_eq_set.mp hCc_ae).2, mul_zero])
  have hsum_real : μ.real {c} + μ.real I + μ.real {d} = 1 := by
    have huniv : μ.real (({c} ∪ I) ∪ {d}) = 1 := by
      have ha := measure_add_measure_compl ((hc_meas.union hI_meas).union hd_meas) (μ := μ)
      rw [hcompl, add_zero, measure_univ] at ha
      rw [measureReal_def, ha, ENNReal.toReal_one]
    rwa [measureReal_union (μ := μ) hcI_disj_d hd_meas,
      measureReal_union (μ := μ) hc_disj_I hI_meas] at huniv
  let g : unitInterval → ℝ := fun s ↦
    (∫ y₂ in I, pairStepProb {c} s c y₂ ∂μ) + μ.real {d} * pairStepProb {c} s c d
  have hG_eq : ∀ s : unitInterval,
      ∫ p in ({c} : Set unitInterval) ×ˢ ({c} : Set unitInterval)ᶜ,
        pairStepProb {c} s p.1 p.2 ∂(μ.prod μ) = μ.real {c} * g s := fun s ↦ by
    rw [Measure.restrict_congr_set hprod_ae,
      setIntegral_prod (fun p : unitInterval × unitInterval ↦ pairStepProb {c} s p.1 p.2)
        (integrable_pairStepProb_comp (μ.prod μ) hc_meas measurable_prodMk_left
          (φ := fun p ↦ (s, p))).integrableOn]
    have hf : IntegrableOn (fun y₂ ↦ pairStepProb {c} s c y₂) (I ∪ {d}) μ :=
      (integrable_pairStepProb_comp μ hc_meas
        (measurable_const.prodMk (measurable_const.prodMk measurable_id))
        (φ := fun y₂ ↦ (s, c, y₂))).integrableOn
    have hi : ∀ x ∈ ({c} : Set unitInterval),
        (∫ y₂ in I ∪ {d}, pairStepProb {c} s x y₂ ∂μ) = g s := fun x hx ↦ by
      rw [Set.mem_singleton_iff.mp hx,
        setIntegral_union hI_disj_d hd_meas (hf.mono_set Set.subset_union_left)
          (hf.mono_set Set.subset_union_right),
        Measure.restrict_singleton, integral_smul_measure, integral_dirac,
        smul_eq_mul, ← measureReal_def]
    rw [setIntegral_congr_fun hc_meas hi, setIntegral_const, smul_eq_mul]
  have hg_int : Integrable g μ := by
    refine (integrable_setIntegral_pairStepProb μ hc_meas hI_meas c).add ?_
    exact (integrable_pairStepProb_comp μ hc_meas
      (measurable_id.prodMk (measurable_const.prodMk measurable_const))
      (φ := fun s ↦ (s, c, d))).const_mul _
  have hg_c : g c = 1 - μ.real {c} := by
    have h1 : ∀ y₂ ∈ I, pairStepProb {c} c c y₂ = 1 := fun y₂ hy₂ ↦ by
      have hne : c ≠ y₂ := fun h ↦ hc_not_I (h ▸ hy₂)
      have hlt : dist c c < dist c y₂ := by simpa [dist_pos] using hne
      dsimp [pairStepProb]; rw [ite_eq_left_iff.mpr (fun h ↦ absurd hlt h)]; simp
    have h2 : pairStepProb {c} c c d = 1 := by
      have hlt : dist c c < dist c d := by simpa [dist_pos] using hc_ne
      dsimp [pairStepProb]; rw [ite_eq_left_iff.mpr (fun h ↦ absurd hlt h)]; simp
    have hInt : ∫ y₂ in I, pairStepProb {c} c c y₂ ∂μ = μ.real I := by
      calc ∫ y₂ in I, pairStepProb {c} c c y₂ ∂μ
        _ = ∫ _ in I, (1 : ℝ) ∂μ := setIntegral_congr_fun hI_meas h1
        _ = μ.real I := by rw [setIntegral_const, smul_eq_mul, mul_one]
    dsimp [g]; rw [hInt, h2]; linarith
  have hg_d : g d = 0 := by
    have h1 : ∀ y₂ ∈ I, pairStepProb {c} d c y₂ = 0 := fun y₂ hy₂ ↦ by
      have hlt := h_dc y₂ hy₂
      have hnot : y₂ ∉ ({c} : Set unitInterval) :=
        fun h ↦ hc_not_I (Set.mem_singleton_iff.mp h ▸ hy₂)
      dsimp [pairStepProb]
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hlt.not_gt),
        ite_eq_left_iff.mpr (fun h ↦ absurd hlt h), Set.indicator_of_notMem hnot]
    have h2 : pairStepProb {c} d c d = 0 := by
      have hlt : dist d d < dist d c := by simpa [dist_pos] using hc_ne.symm
      have hnot : d ∉ ({c} : Set unitInterval) := fun h ↦ hc_ne (Set.mem_singleton_iff.mp h).symm
      dsimp [pairStepProb]
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hlt.not_gt),
        ite_eq_left_iff.mpr (fun h ↦ absurd hlt h), Set.indicator_of_notMem hnot]
    dsimp [g]; rw [setIntegral_eq_zero_of_forall_eq_zero h1, h2, mul_zero, add_zero]
  have hsplit : ∫ s, g s ∂μ =
      μ.real {c} * g c + (∫ s in I, g s ∂μ) + μ.real {d} * g d := by
    rw [← setIntegral_univ (f := g) (μ := μ), ← setIntegral_congr_set hsupp_ae,
      setIntegral_union hcI_disj_d hd_meas hg_int.integrableOn hg_int.integrableOn,
      setIntegral_union hc_disj_I hI_meas hg_int.integrableOn hg_int.integrableOn,
      Measure.restrict_singleton, integral_smul_measure, integral_dirac,
      Measure.restrict_singleton, integral_smul_measure, integral_dirac,
      smul_eq_mul, smul_eq_mul, ← measureReal_def, ← measureReal_def]
  have hsplit_I : ∫ s in I, g s ∂μ =
      (∫ s in I, ∫ y₂ in I, pairStepProb {c} s c y₂ ∂μ ∂μ) +
        μ.real {d} * ∫ s in I, pairStepProb {c} s c d ∂μ := by
    have hi1 := (integrable_setIntegral_pairStepProb μ hc_meas hI_meas c).integrableOn (s := I)
    have hi2 := ((integrable_pairStepProb_comp μ hc_meas
      (measurable_id.prodMk (measurable_const.prodMk measurable_const))
      (φ := fun s ↦ (s, c, d))).const_mul (μ.real {d})).integrableOn (s := I)
    rw [integral_add hi1 hi2, integral_const_mul]
  have hinv : μ.bind (nearestKernel θ 1 2) = μ := by
    simpa only [h12] using
      (nearestStationary_invariant θ (j := 1) (k := 2) (by decide) (by decide) (by decide)).def
  have hbind_eq := bind_nearestKernel_one_two_real_eq θ hc_meas
  rw [hinv] at hbind_eq
  change μ.real {c} = μ.real {c} ^ 2 +
    2 * ∫ s, ∫ p in ({c} : Set unitInterval) ×ˢ ({c} : Set unitInterval)ᶜ,
      pairStepProb {c} s p.1 p.2 ∂(μ.prod μ) ∂μ at hbind_eq
  simp_rw [hG_eq] at hbind_eq
  rw [integral_const_mul, hsplit, hg_c, hg_d, mul_zero, add_zero, hsplit_I] at hbind_eq
  have heq' : μ.real {c} * 1 = μ.real {c} * (μ.real {c} + 2 * (μ.real {c} * (1 - μ.real {c}) +
      ((∫ s in I, ∫ y₂ in I, pairStepProb {c} s c y₂ ∂μ ∂μ) +
        μ.real {d} * ∫ s in I, pairStepProb {c} s c d ∂μ))) := by linarith
  linarith [mul_left_cancel₀ hc_pos.ne' heq']

private lemma two_mul_prod_self_le (μ : Measure unitInterval) [IsProbabilityMeasure μ]
    {S : Set unitInterval} (hS : MeasurableSet S) (h : unitInterval → unitInterval → ℝ)
    (hh_int : Integrable (fun p : unitInterval × unitInterval ↦ h p.1 p.2) (μ.prod μ))
    (hh_le : ∀ s ∈ S, ∀ y₂ ∈ S, h s y₂ + h y₂ s ≤ 1) :
    2 * ∫ p in S ×ˢ S, h p.1 p.2 ∂(μ.prod μ) ≤ μ.real S ^ 2 := by
  have hpre : Prod.swap ⁻¹' (S ×ˢ S) = S ×ˢ S := by ext ⟨_, _⟩; simp
  have hswap := (Measure.measurePreserving_swap (μ := μ) (ν := μ)).setIntegral_preimage_emb
    MeasurableEquiv.prodComm.measurableEmbedding
    (fun p : unitInterval × unitInterval ↦ h p.1 p.2) (S ×ˢ S)
  rw [hpre] at hswap
  have hsw : IntegrableOn (fun p : unitInterval × unitInterval ↦ h p.2 p.1)
      (S ×ˢ S) (μ.prod μ) :=
    (((Measure.measurePreserving_swap (μ := μ) (ν := μ)).integrable_comp_emb
      MeasurableEquiv.prodComm.measurableEmbedding
      (g := fun p : unitInterval × unitInterval ↦ h p.1 p.2)).mpr hh_int).integrableOn
  calc 2 * ∫ p in S ×ˢ S, h p.1 p.2 ∂(μ.prod μ)
    _ = ∫ p in S ×ˢ S, h p.1 p.2 ∂(μ.prod μ) + ∫ p in S ×ˢ S, h p.2 p.1 ∂(μ.prod μ) := by
        have hswap' : ∫ p in S ×ˢ S, h p.2 p.1 ∂(μ.prod μ) =
            ∫ p in S ×ˢ S, h p.1 p.2 ∂(μ.prod μ) := hswap
        rw [two_mul, hswap']
    _ = ∫ p in S ×ˢ S, (h p.1 p.2 + h p.2 p.1) ∂(μ.prod μ) :=
        (integral_add hh_int.integrableOn hsw).symm
    _ ≤ ∫ _ in S ×ˢ S, (1 : ℝ) ∂(μ.prod μ) :=
        setIntegral_mono_on (hh_int.integrableOn.add hsw)
          (integrable_const _).integrableOn (hS.prod hS) fun p hp ↦ hh_le p.1 hp.1 p.2 hp.2
    _ = μ.real S ^ 2 := by
        rw [setIntegral_const, smul_eq_mul, mul_one, measureReal_def, Measure.prod_prod,
          ENNReal.toReal_mul, ← sq]; rfl

private lemma interior_pairStepProb_sum_bound (μ : Measure unitInterval) [IsProbabilityMeasure μ]
    {a b : unitInterval} (hab : a < b) :
    2 * (∫ s in Set.Ioo a b, ∫ y₂ in Set.Ioo a b, pairStepProb {a} s a y₂ ∂μ ∂μ) +
      2 * (∫ s in Set.Ioo a b, ∫ y₂ in Set.Ioo a b, pairStepProb {b} s b y₂ ∂μ ∂μ) ≤
        3 / 2 * μ.real (Set.Ioo a b) ^ 2 := by
  let I := Set.Ioo a b
  have hI_meas : MeasurableSet I := measurableSet_Ioo
  have ha_meas : MeasurableSet ({a} : Set unitInterval) := measurableSet_singleton a
  have hb_meas : MeasurableSet ({b} : Set unitInterval) := measurableSet_singleton b
  let h : unitInterval → unitInterval → ℝ := fun s y₂ ↦
    pairStepProb {a} s a y₂ + pairStepProb {b} s b y₂
  let m : unitInterval := ⟨((a : ℝ) + (b : ℝ)) / 2,
    by linarith [a.2.1, b.2.1], by linarith [a.2.2, b.2.2]⟩
  have ham : a < m := by change (a : ℝ) < ((a : ℝ) + b) / 2; linarith [show (a : ℝ) < b from hab]
  have hmb : m < b := by change ((a : ℝ) + b) / 2 < (b : ℝ); linarith [show (a : ℝ) < b from hab]
  let L := Set.Ioo a m; let R := Set.Ico m b
  have hL_meas : MeasurableSet L := measurableSet_Ioo
  have hR_meas : MeasurableSet R := measurableSet_Ico
  have hLR_disj : Disjoint L R := Set.disjoint_left.mpr fun _ h1 h2 ↦ h2.1.not_gt h1.2
  have hLR_union : L ∪ R = I := by
    ext z; simp only [L, R, I, Set.mem_union, Set.mem_Ioo, Set.mem_Ico]
    exact ⟨fun hz ↦ hz.elim (fun ⟨h1, h2⟩ ↦ ⟨h1, h2.trans hmb⟩)
        (fun ⟨h1, h2⟩ ↦ ⟨ham.trans_le h1, h2⟩),
      fun ⟨h1, h2⟩ ↦ if hz : z < m then Or.inl ⟨h1, hz⟩ else Or.inr ⟨not_lt.mp hz, h2⟩⟩
  let r₁ := μ.real L; let r₂ := μ.real R
  have hr₁₂_sum : r₁ + r₂ = μ.real I := by
    have hu := measureReal_union hLR_disj hR_meas (μ := μ)
    rw [hLR_union] at hu
    exact hu.symm
  have hh_int : Integrable (fun p : unitInterval × unitInterval ↦ h p.1 p.2) (μ.prod μ) :=
    (integrable_pairStepProb_comp (μ.prod μ) ha_meas
      (measurable_fst.prodMk (measurable_const.prodMk measurable_snd))
      (φ := fun p ↦ (p.1, a, p.2))).add
      (integrable_pairStepProb_comp (μ.prod μ) hb_meas
        (measurable_fst.prodMk (measurable_const.prodMk measurable_snd))
        (φ := fun p ↦ (p.1, b, p.2)))
  have hh_le_one : ∀ s ∈ I, ∀ y₂ ∈ I, h s y₂ ≤ 1 := fun s hs y₂ hy₂ ↦ by
    have hna : y₂ ∉ ({a} : Set unitInterval) :=
      fun ha ↦ (Set.mem_singleton_iff.mp ha ▸ hy₂.1).ne rfl
    have hnb : y₂ ∉ ({b} : Set unitInterval) :=
      fun hb ↦ (Set.mem_singleton_iff.mp hb ▸ hy₂.2).ne rfl
    rcases le_or_gt y₂ s with hys | hsy
    · have hd : dist s y₂ < dist s a := by
        rw [Subtype.dist_eq, Real.dist_eq, Subtype.dist_eq, Real.dist_eq,
          abs_of_nonneg (sub_nonneg.mpr (Subtype.coe_le_coe.mpr hys)),
          abs_of_nonneg (sub_nonneg.mpr (Subtype.coe_le_coe.mpr hs.1.le))]
        linarith [show (a : ℝ) < y₂ from hy₂.1]
      have hz : pairStepProb {a} s a y₂ = 0 := by
        dsimp [pairStepProb]; rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hd.not_gt),
          ite_eq_left_iff.mpr (fun h ↦ absurd hd h), Set.indicator_of_notMem hna]
      dsimp [h]; rw [hz, zero_add]; exact pairStepProb_le_one {b} s b y₂
    · have hd : dist s y₂ < dist s b := by
        rw [Subtype.dist_eq, Real.dist_eq, Subtype.dist_eq, Real.dist_eq,
          abs_sub_comm (s : ℝ) y₂, abs_sub_comm (s : ℝ) b,
          abs_of_nonneg (sub_nonneg.mpr (Subtype.coe_le_coe.mpr hsy.le)),
          abs_of_nonneg (sub_nonneg.mpr (Subtype.coe_le_coe.mpr hs.2.le))]
        linarith [show (y₂ : ℝ) < b from hy₂.2]
      have hz : pairStepProb {b} s b y₂ = 0 := by
        dsimp [pairStepProb]; rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hd.not_gt),
          ite_eq_left_iff.mpr (fun h ↦ absurd hd h), Set.indicator_of_notMem hnb]
      dsimp [h]; rw [hz, add_zero]; exact pairStepProb_le_one {a} s a y₂
  have hh_L : 2 * ∫ p in L ×ˢ L, h p.1 p.2 ∂(μ.prod μ) ≤ r₁ ^ 2 := by
    refine two_mul_prod_self_le μ hL_meas h hh_int fun s hs y₂ hy₂ ↦ ?_
    have hb_z : ∀ u ∈ L, ∀ v ∈ L, pairStepProb {b} u b v = 0 := fun u hu v hv ↦ by
      have hvn : v ∉ ({b} : Set unitInterval) := fun h ↦
        (Set.mem_singleton_iff.mp h ▸ hv.2.trans hmb).ne rfl
      have hd : dist u v < dist u b := by
        rw [Subtype.dist_eq, Real.dist_eq, Subtype.dist_eq, Real.dist_eq,
          abs_sub_comm (u : ℝ) b,
          abs_of_nonneg (sub_nonneg.mpr (Subtype.coe_le_coe.mpr (hu.2.le.trans hmb.le))), abs_lt]
        have : (a : ℝ) < u := hu.1; have : (a : ℝ) < v := hv.1
        have : (u : ℝ) < ((a : ℝ) + b) / 2 := hu.2; have : (v : ℝ) < ((a : ℝ) + b) / 2 := hv.2
        constructor <;> linarith
      dsimp [pairStepProb]; rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hd.not_gt),
        ite_eq_left_iff.mpr (fun h ↦ absurd hd h), Set.indicator_of_notMem hvn]
    have hna : ∀ u ∈ L, u ∉ ({a} : Set unitInterval) := fun u hu h ↦
      (Set.mem_singleton_iff.mp h ▸ hu.1).ne rfl
    dsimp [h]; rw [hb_z s hs y₂ hy₂, hb_z y₂ hy₂ s hs, add_zero, add_zero]
    rcases lt_trichotomy s y₂ with hlt | rfl | hgt
    · have hd : dist y₂ s < dist y₂ a := by
        rw [Subtype.dist_eq, Real.dist_eq, Subtype.dist_eq, Real.dist_eq,
          abs_of_nonneg (sub_nonneg.mpr (Subtype.coe_le_coe.mpr hlt.le)),
          abs_of_nonneg (sub_nonneg.mpr (Subtype.coe_le_coe.mpr hy₂.1.le))]
        linarith [show (a : ℝ) < s from hs.1]
      have hz : pairStepProb {a} y₂ a s = 0 := by
        dsimp [pairStepProb]; rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hd.not_gt),
          ite_eq_left_iff.mpr (fun h ↦ absurd hd h), Set.indicator_of_notMem (hna s hs)]
      linarith [pairStepProb_le_one {a} s a y₂]
    · have hd : dist s s < dist s a := by simpa [dist_pos] using hs.1.ne'
      have hz : pairStepProb {a} s a s = 0 := by
        dsimp [pairStepProb]; rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hd.not_gt),
          ite_eq_left_iff.mpr (fun h ↦ absurd hd h), Set.indicator_of_notMem (hna s hs)]
      linarith
    · have hd : dist s y₂ < dist s a := by
        rw [Subtype.dist_eq, Real.dist_eq, Subtype.dist_eq, Real.dist_eq,
          abs_of_nonneg (sub_nonneg.mpr (Subtype.coe_le_coe.mpr hgt.le)),
          abs_of_nonneg (sub_nonneg.mpr (Subtype.coe_le_coe.mpr hs.1.le))]
        linarith [show (a : ℝ) < y₂ from hy₂.1]
      have hz : pairStepProb {a} s a y₂ = 0 := by
        dsimp [pairStepProb]; rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hd.not_gt),
          ite_eq_left_iff.mpr (fun h ↦ absurd hd h), Set.indicator_of_notMem (hna y₂ hy₂)]
      linarith [pairStepProb_le_one {a} y₂ a s]
  have hh_R : 2 * ∫ p in R ×ˢ R, h p.1 p.2 ∂(μ.prod μ) ≤ r₂ ^ 2 := by
    refine two_mul_prod_self_le μ hR_meas h hh_int fun s hs y₂ hy₂ ↦ ?_
    have ha_z : ∀ u ∈ R, ∀ v ∈ R, pairStepProb {a} u a v = 0 := fun u hu v hv ↦ by
      have hvn : v ∉ ({a} : Set unitInterval) := fun h ↦
        (Set.mem_singleton_iff.mp h ▸ ham.trans_le hv.1).ne rfl
      have hd : dist u v < dist u a := by
        rw [Subtype.dist_eq, Real.dist_eq, Subtype.dist_eq, Real.dist_eq,
          abs_of_nonneg (sub_nonneg.mpr (Subtype.coe_le_coe.mpr (ham.le.trans hu.1))), abs_lt]
        have : ((a : ℝ) + b) / 2 ≤ u := hu.1; have : ((a : ℝ) + b) / 2 ≤ v := hv.1
        have : (u : ℝ) < b := hu.2; have : (v : ℝ) < b := hv.2
        constructor <;> linarith
      dsimp [pairStepProb]; rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hd.not_gt),
        ite_eq_left_iff.mpr (fun h ↦ absurd hd h), Set.indicator_of_notMem hvn]
    have hnb : ∀ u ∈ R, u ∉ ({b} : Set unitInterval) := fun u hu h ↦
      (Set.mem_singleton_iff.mp h ▸ hu.2).ne rfl
    dsimp [h]; rw [ha_z s hs y₂ hy₂, ha_z y₂ hy₂ s hs, zero_add, zero_add]
    rcases lt_trichotomy s y₂ with hlt | rfl | hgt
    · have hd : dist s y₂ < dist s b := by
        rw [Subtype.dist_eq, Real.dist_eq, Subtype.dist_eq, Real.dist_eq,
          abs_sub_comm (s : ℝ) y₂, abs_sub_comm (s : ℝ) b,
          abs_of_nonneg (sub_nonneg.mpr (Subtype.coe_le_coe.mpr hlt.le)),
          abs_of_nonneg (sub_nonneg.mpr (Subtype.coe_le_coe.mpr hs.2.le))]
        linarith [show (y₂ : ℝ) < b from hy₂.2]
      have hz : pairStepProb {b} s b y₂ = 0 := by
        dsimp [pairStepProb]; rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hd.not_gt),
          ite_eq_left_iff.mpr (fun h ↦ absurd hd h), Set.indicator_of_notMem (hnb y₂ hy₂)]
      linarith [pairStepProb_le_one {b} y₂ b s]
    · have hd : dist s s < dist s b := by simpa [dist_pos] using hs.2.ne
      have hz : pairStepProb {b} s b s = 0 := by
        dsimp [pairStepProb]; rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hd.not_gt),
          ite_eq_left_iff.mpr (fun h ↦ absurd hd h), Set.indicator_of_notMem (hnb s hs)]
      linarith
    · have hd : dist y₂ s < dist y₂ b := by
        rw [Subtype.dist_eq, Real.dist_eq, Subtype.dist_eq, Real.dist_eq,
          abs_sub_comm (y₂ : ℝ) s, abs_sub_comm (y₂ : ℝ) b,
          abs_of_nonneg (sub_nonneg.mpr (Subtype.coe_le_coe.mpr hgt.le)),
          abs_of_nonneg (sub_nonneg.mpr (Subtype.coe_le_coe.mpr hy₂.2.le))]
        linarith [show (s : ℝ) < b from hs.2]
      have hz : pairStepProb {b} y₂ b s = 0 := by
        dsimp [pairStepProb]; rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hd.not_gt),
          ite_eq_left_iff.mpr (fun h ↦ absurd hd h), Set.indicator_of_notMem (hnb s hs)]
      linarith [pairStepProb_le_one {b} s b y₂]
  have hh_LR : ∫ p in L ×ˢ R, h p.1 p.2 ∂(μ.prod μ) ≤ r₁ * r₂ := by
    calc ∫ p in L ×ˢ R, h p.1 p.2 ∂(μ.prod μ)
      _ ≤ ∫ _ in L ×ˢ R, (1 : ℝ) ∂(μ.prod μ) :=
          setIntegral_mono_on hh_int.integrableOn (integrable_const _).integrableOn
            (hL_meas.prod hR_meas) fun p hp ↦
            hh_le_one p.1 (hLR_union ▸ Or.inl hp.1) p.2 (hLR_union ▸ Or.inr hp.2)
      _ = r₁ * r₂ := by
          rw [setIntegral_const, smul_eq_mul, mul_one, measureReal_def, Measure.prod_prod,
            ENNReal.toReal_mul]; rfl
  have hh_RL : ∫ p in R ×ˢ L, h p.1 p.2 ∂(μ.prod μ) ≤ r₂ * r₁ := by
    calc ∫ p in R ×ˢ L, h p.1 p.2 ∂(μ.prod μ)
      _ ≤ ∫ _ in R ×ˢ L, (1 : ℝ) ∂(μ.prod μ) :=
          setIntegral_mono_on hh_int.integrableOn (integrable_const _).integrableOn
            (hR_meas.prod hL_meas) fun p hp ↦
            hh_le_one p.1 (hLR_union ▸ Or.inr hp.1) p.2 (hLR_union ▸ Or.inl hp.2)
      _ = r₂ * r₁ := by
          rw [setIntegral_const, smul_eq_mul, mul_one, measureReal_def, Measure.prod_prod,
            ENNReal.toReal_mul]; rfl
  have hsum_split :
      ∫ s in I, ∫ y₂ in I, pairStepProb {a} s a y₂ ∂μ ∂μ +
        ∫ s in I, ∫ y₂ in I, pairStepProb {b} s b y₂ ∂μ ∂μ =
      ∫ p in L ×ˢ L, h p.1 p.2 ∂(μ.prod μ) + ∫ p in R ×ˢ R, h p.1 p.2 ∂(μ.prod μ) +
        ∫ p in L ×ˢ R, h p.1 p.2 ∂(μ.prod μ) + ∫ p in R ×ˢ L, h p.1 p.2 ∂(μ.prod μ) := by
    have hsum_s : ∫ s in I, ∫ y₂ in I, pairStepProb {a} s a y₂ ∂μ ∂μ +
          ∫ s in I, ∫ y₂ in I, pairStepProb {b} s b y₂ ∂μ ∂μ =
        ∫ s in I, ∫ y₂ in I, h s y₂ ∂μ ∂μ := by
      rw [← integral_add (integrable_setIntegral_pairStepProb μ ha_meas hI_meas a).integrableOn
        (integrable_setIntegral_pairStepProb μ hb_meas hI_meas b).integrableOn]
      refine setIntegral_congr_fun hI_meas fun s _ ↦ (integral_add
        (integrable_pairStepProb_comp μ ha_meas
          (measurable_const.prodMk (measurable_const.prodMk measurable_id))
          (φ := fun y₂ ↦ (s, a, y₂))).integrableOn
        (integrable_pairStepProb_comp μ hb_meas
          (measurable_const.prodMk (measurable_const.prodMk measurable_id))
          (φ := fun y₂ ↦ (s, b, y₂))).integrableOn).symm
    have hprod_split : I ×ˢ I = ((L ×ˢ L) ∪ (R ×ˢ R)) ∪ ((L ×ˢ R) ∪ (R ×ˢ L)) := by
      ext ⟨x, y⟩; simp only [← hLR_union, Set.mem_prod, Set.mem_union]; tauto
    have hd1 : Disjoint (L ×ˢ L) (R ×ˢ R) :=
      Set.disjoint_left.mpr fun _ h1 h2 ↦ hLR_disj.notMem_of_mem_left h1.1 h2.1
    have hd2 : Disjoint (L ×ˢ R) (R ×ˢ L) :=
      Set.disjoint_left.mpr fun _ h1 h2 ↦ hLR_disj.notMem_of_mem_left h1.1 h2.1
    have hd3 : Disjoint ((L ×ˢ L) ∪ (R ×ˢ R)) ((L ×ˢ R) ∪ (R ×ˢ L)) := by
      refine Set.disjoint_left.mpr fun _ h1 h2 ↦ ?_
      rcases h1 with ⟨h11, h12⟩ | ⟨h11, h12⟩ <;> rcases h2 with ⟨h21, h22⟩ | ⟨h21, h22⟩
      · exact hLR_disj.notMem_of_mem_left h12 h22
      · exact hLR_disj.notMem_of_mem_left h11 h21
      · exact hLR_disj.notMem_of_mem_left h21 h11
      · exact hLR_disj.notMem_of_mem_left h22 h12
    rw [hsum_s, ← setIntegral_prod (fun p : unitInterval × unitInterval ↦ h p.1 p.2)
        hh_int.integrableOn, hprod_split,
      setIntegral_union hd3 ((hL_meas.prod hR_meas).union (hR_meas.prod hL_meas))
        hh_int.integrableOn hh_int.integrableOn,
      setIntegral_union hd1 (hR_meas.prod hR_meas) hh_int.integrableOn hh_int.integrableOn,
      setIntegral_union hd2 (hR_meas.prod hL_meas) hh_int.integrableOn hh_int.integrableOn]
    ring
  have hbound : 2 * (∫ s in I, ∫ y₂ in I, pairStepProb {a} s a y₂ ∂μ ∂μ +
      ∫ s in I, ∫ y₂ in I, pairStepProb {b} s b y₂ ∂μ ∂μ) ≤ r₁ ^ 2 + r₂ ^ 2 + 4 * (r₁ * r₂) := by
    rw [hsum_split]; linarith [hh_L, hh_R, hh_LR, hh_RL]
  dsimp only [I] at hbound hr₁₂_sum
  have hquad : r₁ ^ 2 + r₂ ^ 2 + 4 * (r₁ * r₂) =
      3 / 2 * (r₁ + r₂) ^ 2 - (r₁ - r₂) ^ 2 / 2 := by ring
  rw [hr₁₂_sum] at hquad
  linarith [sq_nonneg (r₁ - r₂)]

private lemma isOmnipresent_of_invariant_one_two_le (θ : ProbabilityMeasure unitInterval)
    (h12 : nearestStationary θ 1 2 = θ)
    (hab : sInf (Measure.support (θ : Measure unitInterval)) <
      sSup (Measure.support (θ : Measure unitInterval)))
    (hpb_le : (θ : Measure unitInterval).real
        {sSup (Measure.support (θ : Measure unitInterval))} ≤
      (θ : Measure unitInterval).real {sInf (Measure.support (θ : Measure unitInterval))}) :
    IsOmnipresent θ := by
  let μ : Measure unitInterval := (θ : Measure unitInterval)
  let a := sInf (Measure.support μ); let b := sSup (Measure.support μ)
  change a < b at hab
  let pa : ℝ := μ.real {a}; let pb : ℝ := μ.real {b}
  have hpa_pos : 0 < pa :=
    ENNReal.toReal_pos (sInf_atom_pos_of_invariant_one_two θ h12 hab).ne' (measure_ne_top _ _)
  have hpb_pos : 0 < pb :=
    ENNReal.toReal_pos (sSup_atom_pos_of_invariant_one_two θ h12 hab).ne' (measure_ne_top _ _)
  change pb ≤ pa at hpb_le
  let I := Set.Ioo a b; let r : ℝ := μ.real I
  have hcompl := measure_Icc_compl_sInf_sSup_eq_zero θ
  have ha_meas : MeasurableSet ({a} : Set unitInterval) := measurableSet_singleton a
  have hI_meas : MeasurableSet I := measurableSet_Ioo
  have hb_meas : MeasurableSet ({b} : Set unitInterval) := measurableSet_singleton b
  have ha_compl : μ (({a} ∪ I) ∪ {b})ᶜ = 0 := by
    rwa [show ({a} ∪ I) ∪ {b} = Set.Icc a b by
      ext z; simp only [I, Set.mem_union, Set.mem_singleton_iff, Set.mem_Ioo, Set.mem_Icc]
      constructor
      · rintro ((rfl | ⟨h1, h2⟩) | rfl)
        · exact ⟨le_rfl, hab.le⟩
        · exact ⟨h1.le, h2.le⟩
        · exact ⟨hab.le, le_rfl⟩
      · rintro ⟨h1, h2⟩
        rcases eq_or_lt_of_le h1 with rfl | h1'
        · exact Or.inl (Or.inl rfl)
        · rcases eq_or_lt_of_le h2 with rfl | h2'
          · exact Or.inr rfl
          · exact Or.inl (Or.inr ⟨h1', h2'⟩)]
  have hb_compl : μ (({b} ∪ I) ∪ {a})ᶜ = 0 := by
    have : ({b} ∪ I) ∪ {a} = ({a} ∪ I) ∪ {b} := by ext z; simp only [Set.mem_union]; tauto
    rwa [this]
  have hr_sum : pa + r + pb = 1 := by
    have ha_disj : Disjoint ({a} : Set unitInterval) I :=
      Set.disjoint_left.mpr fun _ h1 h2 ↦ (Set.mem_singleton_iff.mp h1 ▸ h2.1).ne rfl
    have haI_disj : Disjoint ({a} ∪ I) ({b} : Set unitInterval) :=
      Set.disjoint_left.mpr fun _ h1 h2 ↦ by
        rw [Set.mem_singleton_iff.mp h2] at h1
        exact h1.elim (fun h ↦ hab.ne (Set.mem_singleton_iff.mp h).symm) (fun h ↦ h.2.ne rfl)
    have h1 := measureReal_union haI_disj hb_meas (μ := μ)
    have h2 := measureReal_union ha_disj hI_meas (μ := μ)
    have huniv : μ (({a} ∪ I) ∪ {b}) = 1 := by
      have ha := measure_add_measure_compl ((ha_meas.union hI_meas).union hb_meas) (μ := μ)
      rwa [ha_compl, add_zero, measure_univ] at ha
    rw [measureReal_def, huniv, ENNReal.toReal_one] at h1; linarith
  have ha_step := endpoint_step_identity θ h12 hI_meas hab.ne (fun h ↦ h.1.ne rfl)
    (fun h ↦ h.2.ne rfl) hpa_pos ha_compl fun y hy ↦ by
      rw [Subtype.dist_eq, Real.dist_eq, Subtype.dist_eq, Real.dist_eq,
        abs_of_nonneg (sub_nonneg.mpr (Subtype.coe_le_coe.mpr hy.2.le)),
        abs_of_nonneg (sub_nonneg.mpr (Subtype.coe_le_coe.mpr hab.le))]
      linarith [show (a : ℝ) < y from hy.1]
  have hb_step := endpoint_step_identity θ h12 hI_meas hab.ne.symm (fun h ↦ h.2.ne rfl)
    (fun h ↦ h.1.ne rfl) hpb_pos hb_compl fun y hy ↦ by
      rw [Subtype.dist_eq, Real.dist_eq, Subtype.dist_eq, Real.dist_eq,
        abs_sub_comm (a : ℝ) y, abs_sub_comm (a : ℝ) b,
        abs_of_nonneg (sub_nonneg.mpr (Subtype.coe_le_coe.mpr hy.1.le)),
        abs_of_nonneg (sub_nonneg.mpr (Subtype.coe_le_coe.mpr hab.le))]
      linarith [show (y : ℝ) < b from hy.2]
  let α := ∫ s in I, pairStepProb {a} s a b ∂μ; let β := ∫ s in I, pairStepProb {b} s b a ∂μ
  have hα_nn : 0 ≤ α := setIntegral_nonneg hI_meas fun _ _ ↦ pairStepProb_nonneg _ _ _ _
  have hαβ_sum : α + β = r := by
    have hpt : ∀ s ∈ I, pairStepProb {a} s a b + pairStepProb {b} s b a = 1 := fun s _ ↦ by
      have han : a ∉ ({b} : Set unitInterval) := fun h ↦ hab.ne (Set.mem_singleton_iff.mp h)
      have hbn : b ∉ ({a} : Set unitInterval) := fun h ↦ hab.ne (Set.mem_singleton_iff.mp h).symm
      dsimp [pairStepProb]
      rcases lt_trichotomy (dist s a) (dist s b) with hlt | heq | hgt
      · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hlt h),
          ite_eq_right_iff.mpr (fun h ↦ absurd h hlt.not_gt),
          ite_eq_left_iff.mpr (fun h ↦ absurd hlt h)]; simp [han]
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h heq.not_lt),
          ite_eq_right_iff.mpr (fun h ↦ absurd h heq.symm.not_lt),
          ite_eq_right_iff.mpr (fun h ↦ absurd h heq.symm.not_lt),
          ite_eq_right_iff.mpr (fun h ↦ absurd h heq.not_lt)]; simp [han, hbn]; ring
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hgt.not_gt),
          ite_eq_left_iff.mpr (fun h ↦ absurd hgt h),
          ite_eq_left_iff.mpr (fun h ↦ absurd hgt h)]; simp [hbn]
    rw [← integral_add (integrable_pairStepProb_comp μ ha_meas
        (measurable_id.prodMk (measurable_const.prodMk measurable_const))
        (φ := fun s ↦ (s, a, b))).integrableOn
      (integrable_pairStepProb_comp μ hb_meas
        (measurable_id.prodMk (measurable_const.prodMk measurable_const))
        (φ := fun s ↦ (s, b, a))).integrableOn,
      setIntegral_congr_fun hI_meas hpt, setIntegral_const, smul_eq_mul, mul_one]
  have hcross_le : 2 * pb * α + 2 * pa * β ≤ 2 * pa * r := by
    have : 2 * pb * α ≤ 2 * pa * α := by nlinarith
    rw [← hαβ_sum, mul_add]
    linarith
  have hinterior_le := interior_pairStepProb_sum_bound μ hab
  have hr_zero : r = 0 ∧ pa = pb := by
    change 1 = 3 * pa - 2 * pa ^ 2 +
      2 * ∫ s in I, ∫ y₂ in I, pairStepProb {a} s a y₂ ∂μ ∂μ + 2 * pb * α at ha_step
    change 1 = 3 * pb - 2 * pb ^ 2 +
      2 * ∫ s in I, ∫ y₂ in I, pairStepProb {b} s b y₂ ∂μ ∂μ + 2 * pa * β at hb_step
    change 2 * ∫ s in I, ∫ y₂ in I, pairStepProb {a} s a y₂ ∂μ ∂μ +
        2 * ∫ s in I, ∫ y₂ in I, pairStepProb {b} s b y₂ ∂μ ∂μ ≤
      3 / 2 * r ^ 2 at hinterior_le
    have hsum : 2 ≤ 3 * (pa + pb) - 2 * (pa ^ 2 + pb ^ 2) + 2 * pa * r + 3 / 2 * r ^ 2 := by
      linarith
    have hid : 3 * (pa + pb) - 2 * (pa ^ 2 + pb ^ 2) + 2 * pa * r + 3 / 2 * r ^ 2 =
        2 - (pa - pb - r / 2) ^ 2 - r ^ 2 / 4 := by
      have hpb : pb = 1 - r - pa := by linarith
      rw [hpb]; ring
    rw [hid] at hsum
    have hr2 : r ^ 2 = 0 := by linarith [sq_nonneg (pa - pb - r / 2), sq_nonneg r]
    have hsq : (pa - pb - r / 2) ^ 2 = 0 := by
      linarith [sq_nonneg (pa - pb - r / 2), sq_nonneg r]
    have hr0 : r = 0 := sq_eq_zero_iff.mp hr2
    exact ⟨hr0, by linarith [sq_eq_zero_iff.mp hsq]⟩
  have hpa_half : pa = 1 / 2 := by linarith
  have hpb_half : pb = 1 / 2 := by linarith
  have hI_zero : μ I = 0 :=
    (ENNReal.toReal_eq_zero_iff (μ I)).mp hr_zero.1 |>.resolve_right (measure_ne_top _ _)
  have hμ_ab : μ ({a, b} : Set unitInterval)ᶜ = 0 := by
    have hsub : ({a, b} : Set unitInterval)ᶜ ⊆ I ∪ (Set.Icc a b)ᶜ := fun z hz ↦ by
      by_cases hIcc : z ∈ Set.Icc a b
      · exact Or.inl ⟨lt_of_le_of_ne hIcc.1 (fun h ↦ hz (Or.inl h.symm)),
          lt_of_le_of_ne hIcc.2 (fun h ↦ hz (Or.inr h))⟩
      · exact Or.inr hIcc
    exact measure_mono_null hsub (measure_union_null hI_zero hcompl)
  rw [isOmnipresent_iff]
  refine Or.inr ⟨a, b, ProbabilityMeasure.toMeasure_injective ?_⟩
  rw [coe_twoPointProb]
  ext A hA
  have hA_split : μ A = μ (A ∩ {a, b}) := by
    have hadd := measure_inter_add_sdiff A
      (Set.toFinite ({a, b} : Set unitInterval)).measurableSet (μ := μ)
    rw [← hadd, measure_mono_null (fun _ hx ↦ ((Set.mem_sdiff _).mp hx).2) hμ_ab, add_zero]
  have ha_eq : μ {a} = (2 : ℝ≥0∞)⁻¹ := by
    rw [← ofReal_measureReal (μ := μ) (s := {a})]
    change ENNReal.ofReal pa = (2 : ℝ≥0∞)⁻¹
    rw [hpa_half, one_div, ENNReal.ofReal_inv_of_pos (by norm_num), ENNReal.ofReal_ofNat]
  have hb_eq : μ {b} = (2 : ℝ≥0∞)⁻¹ := by
    rw [← ofReal_measureReal (μ := μ) (s := {b})]
    change ENNReal.ofReal pb = (2 : ℝ≥0∞)⁻¹
    rw [hpb_half, one_div, ENNReal.ofReal_inv_of_pos (by norm_num), ENNReal.ofReal_ofNat]
  rw [hA_split,
    show A ∩ {a, b} = (A ∩ {a}) ∪ (A ∩ {b}) by
      ext z; simp only [Set.mem_inter_iff, Set.mem_union, Set.mem_insert_iff,
        Set.mem_singleton_iff]; tauto,
    measure_union (Set.disjoint_singleton.mpr hab.ne |>.mono
      Set.inter_subset_right Set.inter_subset_right) (hA.inter hb_meas)]
  simp only [smul_apply, add_apply, smul_eq_mul, Measure.dirac_apply' _ hA]
  by_cases haA : a ∈ A <;> by_cases hbA : b ∈ A <;> simp [haA, hbA, ha_eq, hb_eq, mul_add]

/-- A probability measure on `unitInterval` is invariant under $\pi_{1,2}$ if and only if it is
omnipresent (Theorem `\ref{P:0122}` of `mappings_long.tex`). -/
theorem unitInterval_invariant_one_two_iff_omnipresent (θ : ProbabilityMeasure unitInterval) :
    nearestStationary θ 1 2 = θ ↔ IsOmnipresent θ := by
  refine ⟨fun h12 ↦ ?_, fun homni ↦ homni.nearestStationary_eq 1 2⟩
  rcases eq_or_lt_of_le (sInf_le_sSup_support θ) with heq | hlt
  · exact isOmnipresent_iff.mpr (Or.inl ⟨_, eq_diracProb_of_sInf_eq_sSup θ heq⟩)
  · by_cases hle :
        (θ : Measure unitInterval).real {sSup (Measure.support (θ : Measure unitInterval))} ≤
          (θ : Measure unitInterval).real {sInf (Measure.support (θ : Measure unitInterval))}
    · exact isOmnipresent_of_invariant_one_two_le θ h12 hlt hle
    · let θ' := θ.map unitIntervalReflect
      have h12' : nearestStationary θ' 1 2 = θ' := by
        rw [← nearestStationary_map_of_isometry_to isometry_unitIntervalReflect rfl 1 2, h12]
      have hlt' : sInf (Measure.support (θ' : Measure unitInterval)) <
          sSup (Measure.support (θ' : Measure unitInterval)) := by
        rw [sInf_support_map_unitIntervalReflect, sSup_support_map_unitIntervalReflect,
          lt_unitIntervalReflect_iff]
        exact hlt
      have hle' :
          (θ' : Measure unitInterval).real
              {sSup (Measure.support (θ' : Measure unitInterval))} ≤
            (θ' : Measure unitInterval).real
              {sInf (Measure.support (θ' : Measure unitInterval))} := by
        rw [sInf_support_map_unitIntervalReflect, sSup_support_map_unitIntervalReflect,
          measureReal_def, singleton_map_unitIntervalReflect,
          measureReal_def, singleton_map_unitIntervalReflect]
        exact (not_le.mp hle).le
      exact isOmnipresent_map_unitIntervalReflect
        (isOmnipresent_of_invariant_one_two_le θ' h12' hlt' hle')

/-- A probability measure on `unitInterval` is invariant under $\pi_{2,2}$ if and only if it is
omnipresent (Theorem `\ref{P:0122}` of `mappings_long.tex`). -/
theorem unitInterval_invariant_two_two_iff_omnipresent (θ : ProbabilityMeasure unitInterval) :
    nearestStationary θ 2 2 = θ ↔ IsOmnipresent θ :=
  (nearestStationary_one_two_eq_iff_two_two θ).symm.trans
    (unitInterval_invariant_one_two_iff_omnipresent θ)

/-- There are no $\pi_{1,2}$- or $\pi_{2,2}$-invariant distributions on `unitInterval` other than
the omnipresent ones (Theorem `\ref{P:0122}` of `mappings_long.tex`). -/
theorem unitInterval_no_nonOmnipresent_invariant (θ : ProbabilityMeasure unitInterval)
    (hnot : ¬IsOmnipresent θ) :
    nearestStationary θ 1 2 ≠ θ ∧ nearestStationary θ 2 2 ≠ θ :=
  ⟨mt (unitInterval_invariant_one_two_iff_omnipresent θ).mp hnot,
    mt (unitInterval_invariant_two_two_iff_omnipresent θ).mp hnot⟩

end TheoremP0122

end Papers.arxiv_2403_18153
