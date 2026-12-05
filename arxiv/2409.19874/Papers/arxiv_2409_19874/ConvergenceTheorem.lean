module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Takashi Kamihigashi, John Stachurski,
   "Quantitative convergence rates for stochastically monotone Markov chains", arXiv:2409.19874,
   https://arxiv.org/abs/2409.19874, DOI: https://doi.org/10.1017/jpr.2025.10055. Original paper
   copyright (c) 2024-2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_19874.MaximalCouplingKernel
public import Papers.arxiv_2409_19874.Drift

import Mathlib.Data.ENat.Basic

/-!
# Quantitative Convergence Rates (`arXiv:2409.19874`, Section 3)

Formalizes Section 3 (`Convergence Rates`, Theorem 3.1 and Equation (8)) of
Takashi Kamihigashi and John Stachurski, *Quantitative convergence rates for stochastically
monotone Markov chains* (`arXiv:2409.19874`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2409_19874.smallSetOrderMixEps`: the small-set order-mixing constant `ε`
  (Equation (8)), defined as `inf {α(Q x, Q x') | (x, x') ∈ C × C}` when `C` is nonempty
  and `1` when `C` is empty.
* `Papers.arxiv_2409_19874.orderCouplingTime`: the order coupling time
  `τ = inf {t : ℕ | (Z t ω).1 ≤ (Z t ω).2}` in `ℕ∞`.
* `Papers.arxiv_2409_19874.IsMaximalOrderMarkovCoupling.measure_orderGraph_eq_one_of_le`,
  `Papers.arxiv_2409_19874.ae_le_of_orderCouplingTime_le`: absorbing property of the order
  graph `orderGraph X` under a `≤`-maximal Markov coupling of a stochastically monotone kernel.
* `Papers.arxiv_2409_19874.visitTime`,
  `Papers.arxiv_2409_19874.prob_orderCouplingTime_gt_and_le_prevVisitCount_le`: successive
  visit times to `C × C` and the inductive `(1 - ε) ^ j` tail bound on `{τ > t, N_{t-1} ≥ j}`.
* `Papers.arxiv_2409_19874.kolmogorovMetric_iterLeftMarkovOp_le`,
  `Papers.arxiv_2409_19874.kolmogorovMetric_iterLeftMarkovOp_le_ennreal`: **Theorem 3.1**
  in both Bochner-real and `ENNReal` (`ennrealDriftH`) forms.

## Source correspondence

* `ocb2.tex` Section 3 (`Convergence Rates`), Theorem 3.1 and Equation (8).
-/

public section

noncomputable section

namespace Papers.arxiv_2409_19874

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal ProbabilityTheory

/-! ### Small-Set Order-Mixing Constant (Equation (8)) -/

section SmallSetOrderMixEps

variable {X : Type*} [MeasurableSpace X] [Preorder X]

/-- Small-set order-mixing constant `ε = inf {α(Q x, Q x') | (x, x') ∈ C ×ˢ C}`
(Equation (8)), taking the `[0, 1]`-lattice supremum value `1` when `C` is empty. -/
def smallSetOrderMixEps (Q : Kernel X X) (C : Set X) : ℝ :=
  @ite ℝ C.Nonempty (Classical.propDecidable _)
    (sInf ((fun p : X × X ↦ partialStochDom (Q p.1) (Q p.2)) '' (C ×ˢ C))) 1

/-- Definitional unfolding of `smallSetOrderMixEps`. -/
theorem smallSetOrderMixEps_def (Q : Kernel X X) (C : Set X) :
    smallSetOrderMixEps Q C =
      @ite ℝ C.Nonempty (Classical.propDecidable _)
        (sInf ((fun p : X × X ↦ partialStochDom (Q p.1) (Q p.2)) '' (C ×ˢ C))) 1 := by rfl

/-- When `C` is nonempty, `smallSetOrderMixEps Q C` equals the infimum over `C ×ˢ C`. -/
theorem smallSetOrderMixEps_eq_sInf (Q : Kernel X X) {C : Set X} (hC : C.Nonempty) :
    smallSetOrderMixEps Q C =
      sInf ((fun p : X × X ↦ partialStochDom (Q p.1) (Q p.2)) '' (C ×ˢ C)) := by
  classical
  rw [smallSetOrderMixEps_def]
  exact ite_eq_left_iff.mpr fun h ↦ absurd hC h

/-- For an empty small set, `smallSetOrderMixEps Q ∅ = 1`. -/
@[simp]
theorem smallSetOrderMixEps_empty (Q : Kernel X X) :
    smallSetOrderMixEps Q (∅ : Set X) = 1 := by
  classical
  rw [smallSetOrderMixEps_def]
  exact ite_eq_right_iff.mpr fun h ↦ absurd h not_nonempty_empty

/-- When `C` is not nonempty, `smallSetOrderMixEps Q C = 1`. -/
theorem smallSetOrderMixEps_eq_one_of_not_nonempty (Q : Kernel X X) {C : Set X}
    (hC : ¬ C.Nonempty) : smallSetOrderMixEps Q C = 1 := by
  classical
  rw [smallSetOrderMixEps_def]
  exact ite_eq_right_iff.mpr fun h ↦ absurd h hC

/-- Nonnegativity of `smallSetOrderMixEps Q C`. -/
theorem smallSetOrderMixEps_nonneg (Q : Kernel X X) (C : Set X) :
    0 ≤ smallSetOrderMixEps Q C := by
  by_cases hC : C.Nonempty
  · rw [smallSetOrderMixEps_eq_sInf Q hC]
    refine Real.sInf_nonneg ?_
    rintro r ⟨p, -, rfl⟩
    exact partialStochDom_nonneg (Q p.1) (Q p.2)
  · rw [smallSetOrderMixEps_eq_one_of_not_nonempty Q hC]
    exact zero_le_one

/-- Upper bound `smallSetOrderMixEps Q C ≤ 1` for a Markov kernel `Q`. -/
theorem smallSetOrderMixEps_le_one (Q : Kernel X X) [IsMarkovKernel Q] (C : Set X) :
    smallSetOrderMixEps Q C ≤ 1 := by
  by_cases hC : C.Nonempty
  · obtain ⟨x, hx⟩ := hC
    rw [smallSetOrderMixEps_eq_sInf Q ⟨x, hx⟩]
    have hbdd :
        BddBelow ((fun p : X × X ↦ partialStochDom (Q p.1) (Q p.2)) '' (C ×ˢ C)) := by
      refine ⟨0, ?_⟩
      rintro r ⟨p, -, rfl⟩
      exact partialStochDom_nonneg (Q p.1) (Q p.2)
    exact (csInf_le hbdd ⟨(x, x), ⟨hx, hx⟩, rfl⟩).trans (partialStochDom_le_one (Q x) (Q x))
  · rw [smallSetOrderMixEps_eq_one_of_not_nonempty Q hC]

/-- Lower bound `smallSetOrderMixEps Q C ≤ partialStochDom (Q p.1) (Q p.2)` on `C ×ˢ C`. -/
theorem smallSetOrderMixEps_le_partialStochDom (Q : Kernel X X) (C : Set X) {p : X × X}
    (hp : p ∈ C ×ˢ C) : smallSetOrderMixEps Q C ≤ partialStochDom (Q p.1) (Q p.2) := by
  rw [smallSetOrderMixEps_eq_sInf Q ⟨p.1, hp.1⟩]
  refine csInf_le ⟨0, ?_⟩ ⟨p, hp, rfl⟩
  rintro r ⟨q, -, rfl⟩
  exact partialStochDom_nonneg (Q q.1) (Q q.2)

/-- Lower-bound introduction rule for `smallSetOrderMixEps Q C`. -/
theorem le_smallSetOrderMixEps (Q : Kernel X X) (C : Set X) {c : ℝ} (hc1 : c ≤ 1)
    (hc : ∀ p ∈ C ×ˢ C, c ≤ partialStochDom (Q p.1) (Q p.2)) :
    c ≤ smallSetOrderMixEps Q C := by
  by_cases hC : C.Nonempty
  · rw [smallSetOrderMixEps_eq_sInf Q hC]
    refine le_csInf ((hC.prod hC).image _) ?_
    rintro r ⟨p, hp, rfl⟩
    exact hc p hp
  · rw [smallSetOrderMixEps_eq_one_of_not_nonempty Q hC]
    exact hc1

/-- Nonnegativity of `1 - smallSetOrderMixEps Q C` for a Markov kernel `Q`. -/
theorem one_sub_smallSetOrderMixEps_nonneg (Q : Kernel X X) [IsMarkovKernel Q] (C : Set X) :
    0 ≤ 1 - smallSetOrderMixEps Q C :=
  sub_nonneg.mpr (smallSetOrderMixEps_le_one Q C)

end SmallSetOrderMixEps

/-! ### Order Coupling Time and Absorbing Property of `orderGraph` -/

section OrderCouplingTime

private lemma enat_lt_sInf_image_iff {S : Set ℕ} {t : ℕ} :
    (t : ℕ∞) < sInf ((↑) '' S : Set ℕ∞) ↔ ∀ m ≤ t, m ∉ S := by
  refine ⟨fun hlt m hm hmem ↦ ?_, fun hnot ↦ ?_⟩
  · have hle : sInf ((↑) '' S : Set ℕ∞) ≤ (m : ℕ∞) := sInf_le ⟨m, hmem, rfl⟩
    exact not_lt_of_ge (hle.trans (Nat.cast_le.mpr hm)) hlt
  · have hle : ((t + 1 : ℕ) : ℕ∞) ≤ sInf ((↑) '' S : Set ℕ∞) := by
      refine le_sInf ?_
      rintro x ⟨n, hn, rfl⟩
      exact Nat.cast_le.mpr (Nat.succ_le_of_lt (lt_of_not_ge fun hnt ↦ hnot n hnt hn))
    exact lt_of_lt_of_le (Nat.cast_lt.mpr (Nat.lt_succ_self t)) hle

private lemma enat_sInf_image_eq_coe_iff {S : Set ℕ} {m : ℕ} :
    sInf ((↑) '' S : Set ℕ∞) = (m : ℕ∞) ↔ m ∈ S ∧ ∀ n < m, n ∉ S := by
  refine ⟨fun heq ↦ ?_, fun ⟨hm, hlt⟩ ↦ ?_⟩
  · have hnot : ∀ n < m, n ∉ S := fun n hnm hn ↦ by
      have hle : sInf ((↑) '' S : Set ℕ∞) ≤ (n : ℕ∞) := sInf_le ⟨n, hn, rfl⟩
      rw [heq] at hle
      exact not_lt_of_ge (Nat.cast_le.mp hle) hnm
    refine ⟨?_, hnot⟩
    by_contra hm_not
    have hle : ((m + 1 : ℕ) : ℕ∞) ≤ sInf ((↑) '' S : Set ℕ∞) := by
      refine le_sInf ?_
      rintro x ⟨n, hn, rfl⟩
      rcases lt_trichotomy n m with hnm | rfl | hmn
      · exact absurd hn (hnot n hnm)
      · exact absurd hn hm_not
      · exact Nat.cast_le.mpr (Nat.succ_le_of_lt hmn)
    rw [heq] at hle
    exact Nat.not_succ_le_self m (Nat.cast_le.mp hle)
  · refine le_antisymm (sInf_le ⟨m, hm, rfl⟩) (le_sInf ?_)
    rintro x ⟨n, hn, rfl⟩
    exact Nat.cast_le.mpr (le_of_not_gt fun hnm ↦ hlt n hnm hn)

/-- Order coupling time `τ = inf {t : ℕ | (Z t ω).1 ≤ (Z t ω).2}` in `ℕ∞`. -/
def orderCouplingTime {Ω X : Type*} [Preorder X] (Z : ℕ → Ω → X × X) (ω : Ω) : ℕ∞ :=
  sInf ((↑) '' {t : ℕ | (Z t ω).1 ≤ (Z t ω).2})

/-- Definitional unfolding of `orderCouplingTime`. -/
theorem orderCouplingTime_def {Ω X : Type*} [Preorder X] (Z : ℕ → Ω → X × X) :
    orderCouplingTime Z = fun ω ↦ sInf ((↑) '' {t : ℕ | (Z t ω).1 ≤ (Z t ω).2}) := by rfl

/-- Pointwise evaluation of `orderCouplingTime`. -/
theorem orderCouplingTime_apply {Ω X : Type*} [Preorder X] (Z : ℕ → Ω → X × X) (ω : Ω) :
    orderCouplingTime Z ω = sInf ((↑) '' {t : ℕ | (Z t ω).1 ≤ (Z t ω).2}) := by rfl

/-- Characterization of `(t : ℕ∞) < orderCouplingTime Z ω`. -/
theorem orderCouplingTime_gt_iff {Ω X : Type*} [Preorder X] (Z : ℕ → Ω → X × X) (t : ℕ) (ω : Ω) :
    (t : ℕ∞) < orderCouplingTime Z ω ↔ ∀ m ≤ t, ¬ (Z m ω).1 ≤ (Z m ω).2 := by
  rw [orderCouplingTime_apply]
  exact enat_lt_sInf_image_iff

/-- Characterization of `orderCouplingTime Z ω ≤ (t : ℕ∞)`. -/
theorem orderCouplingTime_le_iff {Ω X : Type*} [Preorder X] (Z : ℕ → Ω → X × X) (t : ℕ) (ω : Ω) :
    orderCouplingTime Z ω ≤ (t : ℕ∞) ↔ ∃ m ≤ t, (Z m ω).1 ≤ (Z m ω).2 := by
  rw [← not_lt, orderCouplingTime_gt_iff]
  push Not
  rfl

/-- Upper bound on `orderCouplingTime` from an ordered state at time `t`. -/
theorem orderCouplingTime_le_of_le {Ω X : Type*} [Preorder X] {Z : ℕ → Ω → X × X} {t : ℕ} {ω : Ω}
    (h : (Z t ω).1 ≤ (Z t ω).2) : orderCouplingTime Z ω ≤ (t : ℕ∞) :=
  (orderCouplingTime_le_iff Z t ω).mpr ⟨t, le_rfl, h⟩

/-- Characterization of `orderCouplingTime Z ω = 0`. -/
@[simp]
theorem orderCouplingTime_eq_zero_iff {Ω X : Type*} [Preorder X] (Z : ℕ → Ω → X × X) (ω : Ω) :
    orderCouplingTime Z ω = 0 ↔ (Z 0 ω).1 ≤ (Z 0 ω).2 := by
  rw [← le_zero_iff]
  change orderCouplingTime Z ω ≤ ((0 : ℕ) : ℕ∞) ↔ _
  rw [orderCouplingTime_le_iff]
  simp

/-- `ℱ t`-measurability of `{ω | (t : ℕ∞) < orderCouplingTime Z ω}`. -/
theorem measurableSet_orderCouplingTime_gt {Ω X : Type*} {mΩ : MeasurableSpace Ω}
    [MeasurableSpace X] [Preorder X] {ℱ : Filtration ℕ mΩ} {Z : ℕ → Ω → X × X}
    (hZ : Adapted ℱ Z) (hG : MeasurableSet (orderGraph X)) (t : ℕ) :
    MeasurableSet[ℱ t] {ω | (t : ℕ∞) < orderCouplingTime Z ω} := by
  have heq : {ω | (t : ℕ∞) < orderCouplingTime Z ω} =
      ⋂ m ∈ Finset.range (t + 1), (Z m) ⁻¹' (orderGraph X)ᶜ := by
    ext ω
    simp only [mem_ofPred_eq, orderCouplingTime_gt_iff, mem_iInter, mem_preimage,
      mem_compl_iff, mem_orderGraph_iff, Finset.mem_range, Nat.lt_succ_iff]
  rw [heq]
  refine MeasurableSet.biInter (Finset.range (t + 1)).countable_toSet fun m hm ↦ ?_
  exact hG.compl.preimage
    ((hZ m).mono (ℱ.mono (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm))) le_rfl)

/-- Under a stochastically monotone kernel `Q`, any `≤`-maximal Markov coupling `hatQ` assigns
real mass `1` to `orderGraph X` whenever `p.1 ≤ p.2`. -/
theorem IsMaximalOrderMarkovCoupling.measureReal_orderGraph_eq_one_of_le {X : Type*}
    [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]
    [PartialOrder X] [OrderClosedTopology X]
    {Q : Kernel X X} [IsMarkovKernel Q] {hatQ : Kernel (X × X) (X × X)}
    (hQ : IsStochasticallyMonotoneKernel Q) (hmax : IsMaximalOrderMarkovCoupling Q hatQ)
    {p : X × X} (hp : p.1 ≤ p.2) :
    (hatQ p).real (orderGraph X) = 1 := by
  rw [hmax.measureReal_orderGraph_eq p]
  exact partialStochDom_eq_one_of_stochDom (isStochasticallyMonotoneKernel_iff.mp hQ hp)

/-- Under a stochastically monotone kernel `Q`, any `≤`-maximal Markov coupling `hatQ` assigns
mass `1` to `orderGraph X` whenever `p.1 ≤ p.2` (absorbing property). -/
theorem IsMaximalOrderMarkovCoupling.measure_orderGraph_eq_one_of_le {X : Type*}
    [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]
    [PartialOrder X] [OrderClosedTopology X]
    {Q : Kernel X X} [IsMarkovKernel Q] {hatQ : Kernel (X × X) (X × X)}
    (hQ : IsStochasticallyMonotoneKernel Q) (hmax : IsMaximalOrderMarkovCoupling Q hatQ)
    {p : X × X} (hp : p.1 ≤ p.2) :
    hatQ p (orderGraph X) = 1 := by
  have := hmax.isMarkovCoupling.isMarkovKernel
  have hreal := hmax.measureReal_orderGraph_eq_one_of_le hQ hp
  rw [measureReal_def] at hreal
  exact (ENNReal.toReal_eq_one_iff (hatQ p (orderGraph X))).mp hreal

/-- Under a stochastically monotone kernel `Q`, any `≤`-maximal Markov coupling `hatQ` assigns
real mass `0` to `(orderGraph X)ᶜ` whenever `p.1 ≤ p.2`. -/
theorem IsMaximalOrderMarkovCoupling.measureReal_compl_orderGraph_eq_zero_of_le {X : Type*}
    [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]
    [PartialOrder X] [OrderClosedTopology X]
    {Q : Kernel X X} [IsMarkovKernel Q] {hatQ : Kernel (X × X) (X × X)}
    (hQ : IsStochasticallyMonotoneKernel Q) (hmax : IsMaximalOrderMarkovCoupling Q hatQ)
    {p : X × X} (hp : p.1 ≤ p.2) :
    (hatQ p).real (orderGraph X)ᶜ = 0 := by
  have := hmax.isMarkovCoupling.isMarkovKernel
  rw [probReal_compl_eq_one_sub measurableSet_orderGraph,
    hmax.measureReal_orderGraph_eq_one_of_le hQ hp, sub_self]

/-- On a `Markov-(hatQ, ν)` trajectory, `orderCouplingTime Z ω ≤ t` implies
`(Z t ω).1 ≤ (Z t ω).2` almost everywhere. -/
theorem ae_le_of_orderCouplingTime_le {Ω X : Type*} {mΩ : MeasurableSpace Ω}
    [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]
    [PartialOrder X] [OrderClosedTopology X]
    {P : Measure Ω} {ℱ : Filtration ℕ mΩ} {Z : ℕ → Ω → X × X}
    {Q : Kernel X X} [IsMarkovKernel Q] {hatQ : Kernel (X × X) (X × X)}
    {ν : Measure (X × X)} (hQ : IsStochasticallyMonotoneKernel Q)
    (hmax : IsMaximalOrderMarkovCoupling Q hatQ) (hZ : IsMarkovProcess P ℱ Z hatQ ν) :
    ∀ t : ℕ, ∀ᵐ ω ∂P, orderCouplingTime Z ω ≤ (t : ℕ∞) → (Z t ω).1 ≤ (Z t ω).2 := by
  have := hZ.isProbabilityMeasure
  have := hmax.isMarkovCoupling.isMarkovKernel
  have hstep : ∀ m : ℕ, ∀ᵐ ω ∂P, (Z m ω).1 ≤ (Z m ω).2 → (Z (m + 1) ω).1 ≤ (Z (m + 1) ω).2 := by
    intro m
    let A : Set Ω := (Z m) ⁻¹' orderGraph X
    have hA : MeasurableSet[ℱ m] A := measurableSet_orderGraph.preimage (hZ.adapted m)
    let f : X × X → ℝ := (orderGraph X)ᶜ.indicator (1 : X × X → ℝ)
    have hf_meas : Measurable f := measurable_const.indicator measurableSet_orderGraph.compl
    have hf_bdd : ∀ q, |f q| ≤ 1 := fun q ↦ by
      dsimp only [f]
      by_cases hq : q ∈ (orderGraph X)ᶜ <;> simp [hq]
    have hset := hZ.setIntegral_succ_eq m hf_meas hf_bdd hA
    have hlhs : ∫ ω in A, f (Z (m + 1) ω) ∂P =
        P.real (A ∩ (Z (m + 1)) ⁻¹' (orderGraph X)ᶜ) := by
      have heq : (fun ω ↦ f (Z (m + 1) ω)) =
          ((Z (m + 1)) ⁻¹' (orderGraph X)ᶜ).indicator (1 : Ω → ℝ) := by
        ext ω
        dsimp only [f]
        by_cases hω : Z (m + 1) ω ∈ (orderGraph X)ᶜ
        · rw [indicator_of_mem hω, indicator_of_mem (show ω ∈ (Z (m + 1)) ⁻¹' (orderGraph X)ᶜ
            from hω)]; rfl
        · rw [indicator_of_notMem hω, indicator_of_notMem (show ω ∉
            (Z (m + 1)) ⁻¹' (orderGraph X)ᶜ from hω)]
      have hmeas_S : MeasurableSet ((Z (m + 1)) ⁻¹' (orderGraph X)ᶜ) :=
        measurableSet_orderGraph.compl.preimage (hZ.measurable (m + 1))
      rw [heq, setIntegral_indicator hmeas_S]
      simp only [Pi.one_apply, setIntegral_const, smul_eq_mul, mul_one]
    have hrhs : ∫ ω in A, rightMarkovOp hatQ f (Z m ω) ∂P = 0 := by
      refine setIntegral_eq_zero_of_forall_eq_zero fun ω hω ↦ ?_
      have hle : (Z m ω).1 ≤ (Z m ω).2 := mem_orderGraph_iff.mp hω
      rw [rightMarkovOp_def]
      dsimp only [f]
      rw [integral_indicator_one measurableSet_orderGraph.compl]
      exact hmax.measureReal_compl_orderGraph_eq_zero_of_le hQ hle
    have hzero : P.real (A ∩ (Z (m + 1)) ⁻¹' (orderGraph X)ᶜ) = 0 := by
      rw [← hlhs, hset, hrhs]
    have hnull : P (A ∩ (Z (m + 1)) ⁻¹' (orderGraph X)ᶜ) = 0 :=
      (measureReal_eq_zero_iff (measure_ne_top P _)).mp hzero
    rw [ae_iff]
    convert hnull using 2
    ext ω
    simp [A, mem_orderGraph_iff]
  have hall : ∀ᵐ ω ∂P, ∀ m : ℕ, (Z m ω).1 ≤ (Z m ω).2 → (Z (m + 1) ω).1 ≤ (Z (m + 1) ω).2 :=
    ae_all_iff.mpr hstep
  intro t
  filter_upwards [hall] with ω hω hτ
  obtain ⟨m, hm_le, hm⟩ := (orderCouplingTime_le_iff Z t ω).mp hτ
  refine Nat.le_induction hm (fun k _ ih ↦ hω k ih) t hm_le

end OrderCouplingTime

/-! ### Successive Visit Times and the `(1 - ε)^j` Coupling Bound -/

section VisitTimeBound

/-- Time `J_k` of the `k`-th visit of `Z` to `C ×ˢ C` in `ℕ∞`. -/
def visitTime {Ω X : Type*} (C : Set X) (Z : ℕ → Ω → X × X) (k : ℕ) (ω : Ω) : ℕ∞ :=
  sInf ((↑) '' {m : ℕ | k ≤ visitCount C Z m ω})

/-- Definitional unfolding of `visitTime`. -/
theorem visitTime_def {Ω X : Type*} (C : Set X) (Z : ℕ → Ω → X × X) :
    visitTime C Z = fun k ω ↦ sInf ((↑) '' {m : ℕ | k ≤ visitCount C Z m ω}) := by rfl

/-- Pointwise evaluation of `visitTime`. -/
theorem visitTime_apply {Ω X : Type*} (C : Set X) (Z : ℕ → Ω → X × X) (k : ℕ) (ω : Ω) :
    visitTime C Z k ω = sInf ((↑) '' {m : ℕ | k ≤ visitCount C Z m ω}) := by rfl

/-- Zeroth visit time vanishes identically. -/
@[simp]
theorem visitTime_zero {Ω X : Type*} (C : Set X) (Z : ℕ → Ω → X × X) (ω : Ω) :
    visitTime C Z 0 ω = 0 := by
  rw [visitTime_apply]
  exact le_antisymm (sInf_le ⟨0, Nat.zero_le _, rfl⟩) bot_le

/-- Monotonicity of `m ↦ visitCount C Z m ω`. -/
theorem visitCount_mono {Ω X : Type*} (C : Set X) (Z : ℕ → Ω → X × X) (ω : Ω) :
    Monotone (fun m ↦ visitCount C Z m ω) :=
  monotone_nat_of_le_succ fun n ↦ by
    rw [← prevVisitCount_succ]
    exact prevVisitCount_le_visitCount C Z (n + 1) ω

/-- Upper bound `visitTime C Z k ω ≤ (m : ℕ∞)` when `k ≤ visitCount C Z m ω`. -/
theorem visitTime_le_of_le {Ω X : Type*} {C : Set X} {Z : ℕ → Ω → X × X} {k m : ℕ} {ω : Ω}
    (h : k ≤ visitCount C Z m ω) : visitTime C Z k ω ≤ (m : ℕ∞) := by
  rw [visitTime_apply]
  exact sInf_le ⟨m, h, rfl⟩

/-- Exact characterization of `visitTime C Z (k + 1) ω = (m : ℕ∞)`. -/
theorem visitTime_succ_eq_iff {Ω X : Type*} (C : Set X) (Z : ℕ → Ω → X × X) (k m : ℕ) (ω : Ω) :
    visitTime C Z (k + 1) ω = (m : ℕ∞) ↔ prevVisitCount C Z m ω = k ∧ Z m ω ∈ C ×ˢ C := by
  rw [visitTime_apply, enat_sInf_image_eq_coe_iff]
  refine ⟨fun ⟨hm, hlt⟩ ↦ ?_, fun ⟨hprev, hmem⟩ ↦ ?_⟩
  · change k + 1 ≤ visitCount C Z m ω at hm
    cases m with
    | zero =>
      have h0 : visitCount C Z 0 ω ≤ 1 := visitCount_le_add_one C Z 0 ω
      have hk0 : k = 0 := by omega
      subst hk0
      refine ⟨prevVisitCount_zero C Z ω, ?_⟩
      by_contra hnot
      have hvc := visitCount_eq_prevVisitCount_of_notMem hnot
      rw [prevVisitCount_zero] at hvc
      omega
    | succ m' =>
      have hm'_lt : m' ∉ {n : ℕ | k + 1 ≤ visitCount C Z n ω} := hlt m' (Nat.lt_succ_self m')
      change ¬ (k + 1 ≤ visitCount C Z m' ω) at hm'_lt
      rw [not_le, ← prevVisitCount_succ C Z m' ω] at hm'_lt
      by_cases hmem : Z (m' + 1) ω ∈ C ×ˢ C
      · have hvc := visitCount_eq_prevVisitCount_add_one_of_mem hmem
        rw [hvc] at hm
        exact ⟨by omega, hmem⟩
      · have hvc := visitCount_eq_prevVisitCount_of_notMem hmem
        rw [hvc] at hm
        omega
  · refine ⟨?_, fun n hnm ↦ ?_⟩
    · change k + 1 ≤ visitCount C Z m ω
      rw [visitCount_eq_prevVisitCount_add_one_of_mem hmem, hprev]
    · change ¬ (k + 1 ≤ visitCount C Z n ω)
      cases m with
      | zero => exact absurd hnm (Nat.not_lt_zero n)
      | succ m' =>
        have hle : n ≤ m' := Nat.lt_succ_iff.mp hnm
        have hmono : visitCount C Z n ω ≤ visitCount C Z m' ω := visitCount_mono C Z ω hle
        rw [← prevVisitCount_succ C Z m' ω, hprev] at hmono
        exact Nat.not_le_of_gt (Nat.lt_succ_of_le hmono)

/-- `ℱ m`-measurability of `{ω | visitTime C Z (k + 1) ω = (m : ℕ∞)}`. -/
theorem measurableSet_visitTime_succ_eq {Ω X : Type*} {mΩ : MeasurableSpace Ω}
    [MeasurableSpace X] {ℱ : Filtration ℕ mΩ} {C : Set X} (hC : MeasurableSet C)
    {Z : ℕ → Ω → X × X} (hZ : Adapted ℱ Z) (k m : ℕ) :
    MeasurableSet[ℱ m] {ω | visitTime C Z (k + 1) ω = (m : ℕ∞)} := by
  have heq : {ω | visitTime C Z (k + 1) ω = (m : ℕ∞)} =
      {ω | prevVisitCount C Z m ω = k} ∩ (Z m) ⁻¹' (C ×ˢ C) := by
    ext ω
    simp only [mem_ofPred_eq, mem_inter_iff, mem_preimage, visitTime_succ_eq_iff]
  rw [heq]
  exact ((measurable_prevVisitCount hC hZ m) (measurableSet_singleton k)).inter
    ((hC.prod hC).preimage (hZ m))

private lemma lt_of_visitTime_succ_eq {Ω X : Type*} {C : Set X} {Z : ℕ → Ω → X × X}
    {i k r m : ℕ} {ω : Ω} (hik : i < k)
    (hi : visitTime C Z (i + 1) ω = (r : ℕ∞))
    (hk : visitTime C Z (k + 1) ω = (m : ℕ∞)) : r < m := by
  obtain ⟨hprev_r, hmem_r⟩ := (visitTime_succ_eq_iff C Z i r ω).mp hi
  obtain ⟨hprev_m, hmem_m⟩ := (visitTime_succ_eq_iff C Z k m ω).mp hk
  have hvc_r : visitCount C Z r ω = i + 1 := by
    rw [visitCount_eq_prevVisitCount_add_one_of_mem hmem_r, hprev_r]
  have hvc_m : visitCount C Z m ω = k + 1 := by
    rw [visitCount_eq_prevVisitCount_add_one_of_mem hmem_m, hprev_m]
  by_contra hmr
  have hle : visitCount C Z m ω ≤ visitCount C Z r ω := visitCount_mono C Z ω (not_lt.mp hmr)
  rw [hvc_m, hvc_r] at hle
  omega

private lemma exists_lt_visitTime_of_le_prevVisitCount {Ω X : Type*} {C : Set X}
    {Z : ℕ → Ω → X × X} {k t : ℕ} {ω : Ω} (hk : 1 ≤ k) (hle : k ≤ prevVisitCount C Z t ω) :
    ∃ m ∈ Finset.range t, visitTime C Z k ω = (m : ℕ∞) := by
  have ht0 : t ≠ 0 := by
    rintro rfl
    rw [prevVisitCount_zero] at hle
    omega
  obtain ⟨t', rfl⟩ := Nat.exists_eq_succ_of_ne_zero ht0
  rw [prevVisitCount_succ] at hle
  have hvt_le : visitTime C Z k ω ≤ (t' : ℕ∞) := visitTime_le_of_le hle
  have hvt_lt : visitTime C Z k ω < (t' + 1 : ℕ∞) :=
    lt_of_le_of_lt hvt_le (Nat.cast_lt.mpr (Nat.lt_succ_self t'))
  have hne_top : visitTime C Z k ω ≠ ⊤ := ne_top_of_lt hvt_lt
  obtain ⟨m, hm⟩ := WithTop.ne_top_iff_exists.mp hne_top
  refine ⟨m, Finset.mem_range.mpr ?_, hm.symm⟩
  rw [← hm] at hvt_lt
  exact Nat.cast_lt.mp hvt_lt

/-- **Visit-time inductive bound**: under a `≤`-maximal Markov coupling `hatQ` of `Q`,
`P.real {ω | (t : ℕ∞) < orderCouplingTime Z ω ∧ j ≤ prevVisitCount C Z t ω} ≤ (1 - ε) ^ j`
for all `t, j : ℕ`. -/
theorem prob_orderCouplingTime_gt_and_le_prevVisitCount_le
    {Ω X : Type*} {mΩ : MeasurableSpace Ω}
    [TopologicalSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
    [Preorder X] [OrderClosedTopology X]
    {P : Measure Ω} {ℱ : Filtration ℕ mΩ} {Z : ℕ → Ω → X × X}
    {Q : Kernel X X} [IsMarkovKernel Q] {hatQ : Kernel (X × X) (X × X)} {ν : Measure (X × X)}
    (hmax : IsMaximalOrderMarkovCoupling Q hatQ) (hZ : IsMarkovProcess P ℱ Z hatQ ν)
    {C : Set X} (hC : MeasurableSet C) (t j : ℕ) :
    P.real {ω | (t : ℕ∞) < orderCouplingTime Z ω ∧ j ≤ prevVisitCount C Z t ω} ≤
      (1 - smallSetOrderMixEps Q C) ^ j := by
  have := hZ.isProbabilityMeasure
  have := hmax.isMarkovCoupling.isMarkovKernel
  let E : ℕ → Set Ω := fun m ↦ {ω | ¬ (Z (m + 1) ω).1 ≤ (Z (m + 1) ω).2}
  let A : ℕ → Set Ω := fun k ↦
    ⋂ i ∈ Finset.range k,
      {ω | ∃ m ∈ Finset.range t, visitTime C Z (i + 1) ω = (m : ℕ∞) ∧ ω ∈ E m}
  have hE_meas : ∀ m, MeasurableSet[ℱ (m + 1)] (E m) := fun m ↦
    measurableSet_orderGraph.compl.preimage (hZ.adapted (m + 1))
  have hA_bound : ∀ k : ℕ, P.real (A k) ≤ (1 - smallSetOrderMixEps Q C) ^ k := by
    intro k
    induction k with
    | zero =>
      have hA0 : A 0 = Set.univ := by simp [A]
      rw [hA0, probReal_univ, pow_zero]
    | succ k ih =>
      let B : ℕ → Set Ω := fun m ↦ A k ∩ {ω | visitTime C Z (k + 1) ω = (m : ℕ∞)}
      have hA_succ : A (k + 1) = ⋃ m ∈ Finset.range t, B m ∩ E m := by
        ext ω
        simp only [A, B, Finset.mem_range, mem_iInter, mem_iUnion, mem_inter_iff, mem_ofPred_eq]
        refine ⟨fun h ↦ ?_, fun ⟨m, hm, ⟨hAk, hvt⟩, hEm⟩ i hi ↦ ?_⟩
        · obtain ⟨m, hm, hvt, hEm⟩ := h k (Nat.lt_succ_self k)
          exact ⟨m, hm, ⟨fun i hi ↦ h i (Nat.lt_trans hi (Nat.lt_succ_self k)), hvt⟩, hEm⟩
        · rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hik | rfl
          · exact hAk i hik
          · exact ⟨m, hm, hvt, hEm⟩
      have hB_disj : Set.PairwiseDisjoint (Finset.range t : Set ℕ) B := by
        intro m₁ _ m₂ _ hne
        refine Set.disjoint_left.mpr fun ω h1 h2 ↦ hne ?_
        exact Nat.cast_injective (h1.2.symm.trans h2.2)
      have hBE_disj : Set.PairwiseDisjoint (Finset.range t : Set ℕ) (fun m ↦ B m ∩ E m) :=
        fun m₁ hm₁ m₂ hm₂ hne ↦ (hB_disj hm₁ hm₂ hne).mono inter_subset_left inter_subset_left
      have hB_meas : ∀ m ∈ Finset.range t, MeasurableSet[ℱ m] (B m) := fun m _ ↦ by
        have hBm_eq : B m =
            (⋂ i ∈ Finset.range k, ⋃ r ∈ Finset.range (min t m),
              ({ω | visitTime C Z (i + 1) ω = (r : ℕ∞)} ∩ E r)) ∩
              {ω | visitTime C Z (k + 1) ω = (m : ℕ∞)} := by
          ext ω
          simp only [B, A, mem_inter_iff, mem_iInter, mem_iUnion, Finset.mem_range,
            mem_ofPred_eq, lt_min_iff]
          refine ⟨fun ⟨hAk, hvt⟩ ↦ ⟨fun i hi ↦ ?_, hvt⟩,
            fun ⟨hAk, hvt⟩ ↦ ⟨fun i hi ↦ ?_, hvt⟩⟩
          · obtain ⟨r, hrt, hvr, hEr⟩ := hAk i hi
            exact ⟨r, ⟨hrt, lt_of_visitTime_succ_eq hi hvr hvt⟩, hvr, hEr⟩
          · obtain ⟨r, ⟨hrt, _⟩, hvr, hEr⟩ := hAk i hi
            exact ⟨r, hrt, hvr, hEr⟩
        rw [hBm_eq]
        refine (MeasurableSet.biInter (Finset.range k).countable_toSet fun i _ ↦ ?_).inter
          (measurableSet_visitTime_succ_eq hC hZ.adapted k m)
        refine MeasurableSet.biUnion (Finset.range (min t m)).countable_toSet fun r hr ↦ ?_
        have hrm : r < m := (lt_min_iff.mp (Finset.mem_range.mp hr)).2
        have h1 : MeasurableSet[ℱ m] {ω | visitTime C Z (i + 1) ω = (r : ℕ∞)} :=
          ℱ.mono hrm.le _ (measurableSet_visitTime_succ_eq hC hZ.adapted i r)
        have h2 : MeasurableSet[ℱ m] (E r) := ℱ.mono (Nat.succ_le_of_lt hrm) _ (hE_meas r)
        exact h1.inter h2
      have hB_step : ∀ m ∈ Finset.range t,
          P.real (B m ∩ E m) ≤ (1 - smallSetOrderMixEps Q C) * P.real (B m) := fun m hm ↦ by
        have hBm := hB_meas m hm
        let f : X × X → ℝ := (orderGraph X)ᶜ.indicator (1 : X × X → ℝ)
        have hf_meas : Measurable f := measurable_const.indicator measurableSet_orderGraph.compl
        have hf_bdd : ∀ q, |f q| ≤ 1 := fun q ↦ by
          dsimp only [f]
          by_cases hq : q ∈ (orderGraph X)ᶜ <;> simp [hq]
        have hset := hZ.setIntegral_succ_eq m hf_meas hf_bdd hBm
        have hlhs : ∫ ω in B m, f (Z (m + 1) ω) ∂P = P.real (B m ∩ E m) := by
          have heq : (fun ω ↦ f (Z (m + 1) ω)) = (E m).indicator (1 : Ω → ℝ) := by
            ext ω
            dsimp only [f, E]
            by_cases hω : ¬ (Z (m + 1) ω).1 ≤ (Z (m + 1) ω).2 <;> simp [hω, mem_orderGraph_iff]
          rw [heq, setIntegral_indicator (ℱ.le (m + 1) _ (hE_meas m))]
          simp only [Pi.one_apply, setIntegral_const, smul_eq_mul, mul_one]
        have hpt : ∀ ω ∈ B m, rightMarkovOp hatQ f (Z m ω) ≤ 1 - smallSetOrderMixEps Q C := by
          intro ω hω
          have hmem_C : Z m ω ∈ C ×ˢ C := ((visitTime_succ_eq_iff C Z k m ω).mp hω.2).2
          rw [rightMarkovOp_def]
          dsimp only [f]
          rw [integral_indicator_one measurableSet_orderGraph.compl,
            probReal_compl_eq_one_sub measurableSet_orderGraph,
            hmax.measureReal_orderGraph_eq (Z m ω)]
          exact sub_le_sub_left (smallSetOrderMixEps_le_partialStochDom Q C hmem_C) 1
        have hQ_int : Integrable (fun ω ↦ rightMarkovOp hatQ f (Z m ω)) P := by
          refine .of_bound
            ((hf_meas.stronglyMeasurable.integral_kernel.measurable).comp
              (hZ.measurable m)).aestronglyMeasurable 1 (.of_forall fun ω ↦ ?_)
          rw [Real.norm_eq_abs, rightMarkovOp_def]
          dsimp only [f]
          rw [integral_indicator_one measurableSet_orderGraph.compl,
            abs_of_nonneg measureReal_nonneg]
          exact (measureReal_mono (subset_univ _)).trans_eq probReal_univ
        calc P.real (B m ∩ E m)
            = ∫ ω in B m, rightMarkovOp hatQ f (Z m ω) ∂P := hlhs.symm.trans hset
          _ ≤ ∫ _ in B m, (1 - smallSetOrderMixEps Q C) ∂P :=
              setIntegral_mono_on hQ_int.integrableOn (integrable_const _).integrableOn
                (ℱ.le m _ hBm) hpt
          _ = (1 - smallSetOrderMixEps Q C) * P.real (B m) := by
              rw [setIntegral_const, smul_eq_mul, mul_comm]
      have hBE_meas : ∀ m ∈ Finset.range t, MeasurableSet (B m ∩ E m) := fun m hm ↦
        (ℱ.le m _ (hB_meas m hm)).inter (ℱ.le (m + 1) _ (hE_meas m))
      have hB_sub : (⋃ m ∈ Finset.range t, B m) ⊆ A k := by
        intro ω hω
        rw [mem_iUnion₂] at hω
        exact hω.choose_spec.2.1
      have h1eps_nn : 0 ≤ 1 - smallSetOrderMixEps Q C := one_sub_smallSetOrderMixEps_nonneg Q C
      calc P.real (A (k + 1))
          = P.real (⋃ m ∈ Finset.range t, B m ∩ E m) := by rw [hA_succ]
        _ = ∑ m ∈ Finset.range t, P.real (B m ∩ E m) :=
            measureReal_biUnion_finset hBE_disj hBE_meas
        _ ≤ ∑ m ∈ Finset.range t, (1 - smallSetOrderMixEps Q C) * P.real (B m) :=
            Finset.sum_le_sum hB_step
        _ = (1 - smallSetOrderMixEps Q C) * ∑ m ∈ Finset.range t, P.real (B m) := by
            rw [← Finset.mul_sum]
        _ = (1 - smallSetOrderMixEps Q C) * P.real (⋃ m ∈ Finset.range t, B m) := by
            rw [measureReal_biUnion_finset hB_disj fun m hm ↦ ℱ.le m _ (hB_meas m hm)]
        _ ≤ (1 - smallSetOrderMixEps Q C) * P.real (A k) :=
            mul_le_mul_of_nonneg_left (measureReal_mono hB_sub) h1eps_nn
        _ ≤ (1 - smallSetOrderMixEps Q C) * (1 - smallSetOrderMixEps Q C) ^ k :=
            mul_le_mul_of_nonneg_left ih h1eps_nn
        _ = (1 - smallSetOrderMixEps Q C) ^ (k + 1) := (pow_succ' _ k).symm
  have hsub : {ω | (t : ℕ∞) < orderCouplingTime Z ω ∧ j ≤ prevVisitCount C Z t ω} ⊆ A j := by
    intro ω ⟨hτ, hj⟩
    simp only [A, Finset.mem_range, mem_iInter, mem_ofPred_eq]
    intro i hij
    have hi_le : i + 1 ≤ prevVisitCount C Z t ω := (Nat.succ_le_of_lt hij).trans hj
    obtain ⟨m, hm, hvt⟩ := exists_lt_visitTime_of_le_prevVisitCount (Nat.succ_pos i) hi_le
    refine ⟨m, Finset.mem_range.mp hm, hvt, ?_⟩
    have hm1 : m + 1 ≤ t := Nat.succ_le_of_lt (Finset.mem_range.mp hm)
    exact (orderCouplingTime_gt_iff Z t ω).mp hτ (m + 1) hm1
  exact (measureReal_mono hsub).trans (hA_bound j)

end VisitTimeBound

/-! ### Theorem 3.1: Quantitative Convergence Rates -/

section ConvergenceTheorem

private lemma integral_iterLeftMarkovOp_sub_le {X : Type*}
    [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]
    [PartialOrder X] [OrderClosedTopology X]
    (Q : Kernel X X) [IsMarkovKernel Q] (hQ : IsStochasticallyMonotoneKernel Q)
    {V : X → ℝ} {lam beta d : ℝ} (hV : IsGeometricDrift Q V lam beta) (hd : 1 ≤ d)
    (μ μ' : Measure X) [IsProbabilityMeasure μ] [IsProbabilityMeasure μ']
    (hμ : Integrable V μ) (hμ' : Integrable V μ') (j t : ℕ)
    {h : X → ℝ} (hh_mono : Monotone h) (hh_meas : Measurable h)
    (hh_bdd : ∀ x, 0 ≤ h x ∧ h x ≤ 1) :
    ∫ x, h x ∂(iterLeftMarkovOp μ Q t) - ∫ x, h x ∂(iterLeftMarkovOp μ' Q t) ≤
      (1 - smallSetOrderMixEps Q (driftSmallSet V d)) ^ j +
        driftGamma lam beta d ^ t * d ^ ((j : ℤ) - 1) * driftH V μ μ' := by
  obtain ⟨hatQ, P, hmax, hproc, hlaw₁, hlaw₂⟩ := exists_coupled_markov_trajectory Q μ μ'
  have := hproc.isProbabilityMeasure
  let Z : ℕ → (ℕ → X × X) → X × X := fun s ω ↦ ω s
  let C : Set X := driftSmallSet V d
  have hC_meas : MeasurableSet C := measurableSet_driftSmallSet hV.measurable d
  have hnot_le_meas : MeasurableSet {ω : ℕ → X × X | ¬ (Z t ω).1 ≤ (Z t ω).2} :=
    measurableSet_orderGraph.compl.preimage (hproc.measurable t)
  have h1 : ∫ x, h x ∂(iterLeftMarkovOp μ Q t) - ∫ x, h x ∂(iterLeftMarkovOp μ' Q t) ≤
      P.real {ω | ¬ (Z t ω).1 ≤ (Z t ω).2} :=
    integral_sub_integral_le_measureReal_not_le_of_hasLaw (hlaw₁ t) (hlaw₂ t) hnot_le_meas
      hh_mono hh_meas hh_bdd
  have h2 : P.real {ω | ¬ (Z t ω).1 ≤ (Z t ω).2} ≤
      P.real {ω | (t : ℕ∞) < orderCouplingTime Z ω} := by
    have hae := ae_le_of_orderCouplingTime_le hQ hmax hproc t
    have hmono : ∀ᵐ ω ∂P, ω ∈ {ω | ¬ (Z t ω).1 ≤ (Z t ω).2} →
        ω ∈ {ω | (t : ℕ∞) < orderCouplingTime Z ω} :=
      hae.mono fun ω hω hnot ↦ by
        rw [mem_ofPred_eq, ← not_le]
        exact fun hle ↦ hnot (hω hle)
    rw [measureReal_def, measureReal_def]
    exact ENNReal.toReal_mono (measure_ne_top P _) (measure_mono_ae hmono)
  have hsplit : {ω | (t : ℕ∞) < orderCouplingTime Z ω} ⊆
      {ω | prevVisitCount C Z t ω < j} ∪
        {ω | (t : ℕ∞) < orderCouplingTime Z ω ∧ j ≤ prevVisitCount C Z t ω} := by
    intro ω hω
    rcases lt_or_ge (prevVisitCount C Z t ω) j with hlt | hge
    · exact Or.inl hlt
    · exact Or.inr ⟨hω, hge⟩
  have h3 : P.real {ω | (t : ℕ∞) < orderCouplingTime Z ω} ≤
      P.real {ω | prevVisitCount C Z t ω < j} +
        P.real {ω | (t : ℕ∞) < orderCouplingTime Z ω ∧ j ≤ prevVisitCount C Z t ω} :=
    (measureReal_mono hsplit).trans (measureReal_union_le _ _)
  have h4 := prob_prevVisitCount_lt_le hV hmax.isMarkovCoupling hproc hμ hμ' hd t j
  have h5 := prob_orderCouplingTime_gt_and_le_prevVisitCount_le hmax hproc hC_meas t j
  linarith

/-- **Theorem 3.1**: quantitative Kolmogorov-metric convergence rate for
stochastically monotone Markov chains satisfying geometric drift with `1 ≤ d`,
`κ(μ Q^t, μ' Q^t) ≤ (1 - ε) ^ j + γ ^ t * d ^ (j - 1) * H(μ, μ')`. -/
theorem kolmogorovMetric_iterLeftMarkovOp_le {X : Type*}
    [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]
    [PartialOrder X] [OrderClosedTopology X]
    (Q : Kernel X X) [IsMarkovKernel Q] (hQ : IsStochasticallyMonotoneKernel Q)
    {V : X → ℝ} {lam beta d : ℝ} (hV : IsGeometricDrift Q V lam beta) (hd : 1 ≤ d)
    (μ μ' : Measure X) [IsProbabilityMeasure μ] [IsProbabilityMeasure μ']
    (hμ : Integrable V μ) (hμ' : Integrable V μ') (j t : ℕ) :
    kolmogorovMetric (iterLeftMarkovOp μ Q t) (iterLeftMarkovOp μ' Q t) ≤
      (1 - smallSetOrderMixEps Q (driftSmallSet V d)) ^ j +
        driftGamma lam beta d ^ t * d ^ ((j : ℤ) - 1) * driftH V μ μ' := by
  refine kolmogorovMetric_le_of_forall_abs_integral_sub_le fun h hh_mono hh_meas hh_bdd ↦ ?_
  have h1 := integral_iterLeftMarkovOp_sub_le Q hQ hV hd μ μ' hμ hμ' j t hh_mono hh_meas hh_bdd
  have h2 := integral_iterLeftMarkovOp_sub_le Q hQ hV hd μ' μ hμ' hμ j t hh_mono hh_meas hh_bdd
  rw [driftH_comm V μ' μ] at h2
  exact abs_sub_le_iff.mpr ⟨h1, h2⟩

/-- Extended-nonnegative **Theorem 3.1**: valid for all probability measures `μ`
and `μ'` without integrability hypotheses on `V`, with `ennrealDriftH V μ μ'`. -/
theorem kolmogorovMetric_iterLeftMarkovOp_le_ennreal {X : Type*}
    [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]
    [PartialOrder X] [OrderClosedTopology X]
    (Q : Kernel X X) [IsMarkovKernel Q] (hQ : IsStochasticallyMonotoneKernel Q)
    {V : X → ℝ} {lam beta d : ℝ} (hV : IsGeometricDrift Q V lam beta) (hd : 1 ≤ d)
    (μ μ' : Measure X) [IsProbabilityMeasure μ] [IsProbabilityMeasure μ'] (j t : ℕ) :
    ENNReal.ofReal (kolmogorovMetric (iterLeftMarkovOp μ Q t) (iterLeftMarkovOp μ' Q t)) ≤
      ENNReal.ofReal ((1 - smallSetOrderMixEps Q (driftSmallSet V d)) ^ j) +
        ENNReal.ofReal (driftGamma lam beta d ^ t * d ^ ((j : ℤ) - 1)) *
          ennrealDriftH V μ μ' := by
  have hX_ne : Nonempty X := by
    by_contra hempty
    have hemp : (Set.univ : Set X) = ∅ := Set.eq_empty_of_forall_notMem fun x _ ↦ hempty ⟨x⟩
    have h1 : μ Set.univ = 1 := measure_univ
    rw [hemp, measure_empty] at h1
    exact zero_ne_one h1
  have hγ_pos : 0 < driftGamma lam beta d := hV.driftGamma_pos hd
  have hcoeff_pos : 0 < driftGamma lam beta d ^ t * d ^ ((j : ℤ) - 1) :=
    mul_pos (pow_pos hγ_pos t) (zpow_pos (zero_lt_one.trans_le hd) _)
  by_cases hμ : Integrable V μ ∧ Integrable V μ'
  · have hV_nn : ∀ x, 0 ≤ V x := fun x ↦ zero_le_one.trans (hV.one_le x)
    have hpow_nn : 0 ≤ (1 - smallSetOrderMixEps Q (driftSmallSet V d)) ^ j :=
      pow_nonneg (one_sub_smallSetOrderMixEps_nonneg Q _) j
    have hmul_nn : 0 ≤ driftGamma lam beta d ^ t * d ^ ((j : ℤ) - 1) * driftH V μ μ' :=
      mul_nonneg hcoeff_pos.le (driftH_nonneg hV_nn μ μ')
    rw [ennrealDriftH_eq_ofReal_driftH hV_nn hμ.1 hμ.2, ← ENNReal.ofReal_mul hcoeff_pos.le,
      ← ENNReal.ofReal_add hpow_nn hmul_nn]
    exact ENNReal.ofReal_le_ofReal
      (kolmogorovMetric_iterLeftMarkovOp_le Q hQ hV hd μ μ' hμ.1 hμ.2 j t)
  · rw [ennrealDriftH_eq_top_of_not_integrable hV.measurable
        (fun x ↦ zero_le_one.trans (hV.one_le x)) (not_and_or.mp hμ),
      ENNReal.mul_top (ENNReal.ofReal_pos.mpr hcoeff_pos).ne', add_top]
    exact le_top

end ConvergenceTheorem

end Papers.arxiv_2409_19874
