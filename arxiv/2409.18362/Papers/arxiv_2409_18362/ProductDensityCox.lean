module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xinlong Du, Harsha Honnappa, "Renewal
   Processes Represented as Doubly Stochastic Poisson Processes", arXiv:2409.18362,
   https://arxiv.org/abs/2409.18362v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.RandomMeasure.CoxProcess
public import Papers.arxiv_2409_18362.IntensityCharacterization
public import TauCeti.MeasureTheory.Measure.NNReal
public import TauCeti.Probability.Renewal.ArrivalMeasure

import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Consecutive-Arrival Cylinder Events and Small-Interval Cox Product Densities (Section 3)

This module defines the small-interval consecutive-arrival cylinder event
`consecutiveIntervalEvent`, the delayed (or stationary) renewal arrival measure
`delayedRenewalMeasure`, and proves the small-interval limit connecting any directed Cox process
`ProbabilityTheory.IsCoxProcess` with bounded nonnegative right-continuous intensity `Λ` to the
Section 3 DSPP `n`-point product density `dsppProductDensity` (Eq. `\label{dspp}` of `main.tex`).

## Main declarations

* `Papers.arxiv_2409_18362.consecutiveIntervalEvent`, `consecutiveIntervalEvent_def`,
  `measurableSet_consecutiveIntervalEvent`
* `Papers.arxiv_2409_18362.delayedRenewalMeasure`, `delayedRenewalMeasure_def`,
  `measurable_delayedRenewalMeasure`, `delayedRenewalMeasure_eq_dirac_add_map`,
  `delayedRenewalMeasure_head_tail_eq`
* `Papers.arxiv_2409_18362.tendsto_cox_consecutiveIntervalEvent_eq_dsppProductDensity`

## Source correspondence

* Section 3 (Eq. `\label{dspp}`) of `main.tex`.

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Real TauCeti TauCeti.Probability
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2409_18362

/-! ### Consecutive-arrival cylinder events and delayed renewal point measures -/

section Definitions

/-- Consecutive-arrival small-interval cylinder set on `Measure ℝ≥0`: at least one point in each
window `(x_i, x_i + h]` (`i : Fin n`) and zero points in each gap `(x_j + h, x_{j+1}]`
(`j : Fin (n - 1)`). -/
def consecutiveIntervalEvent {n : ℕ} (x : Fin n → ℝ≥0) (h : ℝ≥0) : Set (Measure ℝ≥0) :=
  {ξ : Measure ℝ≥0 |
    (∀ i : Fin n, ξ (Set.Ioc (x i) (x i + h)) ≠ 0) ∧
    (∀ j : Fin (n - 1),
      ξ (Set.Ioc (x ⟨j.1, by omega⟩ + h) (x ⟨j.1 + 1, by omega⟩)) = 0)}

/-- Defining equation for `consecutiveIntervalEvent`. -/
theorem consecutiveIntervalEvent_def {n : ℕ} (x : Fin n → ℝ≥0) (h : ℝ≥0) :
    consecutiveIntervalEvent x h =
      {ξ : Measure ℝ≥0 |
        (∀ i : Fin n, ξ (Set.Ioc (x i) (x i + h)) ≠ 0) ∧
        (∀ j : Fin (n - 1),
          ξ (Set.Ioc (x ⟨j.1, by omega⟩ + h) (x ⟨j.1 + 1, by omega⟩)) = 0)} := by
  unfold consecutiveIntervalEvent; rfl

/-- Giry measurability of `consecutiveIntervalEvent x h`. -/
theorem measurableSet_consecutiveIntervalEvent {n : ℕ} (x : Fin n → ℝ≥0) (h : ℝ≥0) :
    MeasurableSet (consecutiveIntervalEvent x h) := by
  have heq : consecutiveIntervalEvent x h =
      (⋂ i : Fin n, {ξ : Measure ℝ≥0 | ξ (Set.Ioc (x i) (x i + h)) ≠ 0}) ∩
      (⋂ j : Fin (n - 1),
        {ξ : Measure ℝ≥0 |
          ξ (Set.Ioc (x ⟨j.1, by omega⟩ + h) (x ⟨j.1 + 1, by omega⟩)) = 0}) := by
    ext ξ; simp [consecutiveIntervalEvent]
  rw [heq]
  refine (MeasurableSet.iInter fun i ↦ ?_).inter (MeasurableSet.iInter fun j ↦ ?_)
  · exact (measurableSet_eq_fun (Measure.measurable_coe measurableSet_Ioc) measurable_const).compl
  · exact measurableSet_eq_fun (Measure.measurable_coe measurableSet_Ioc) measurable_const

/-- Delayed (or stationary) renewal arrival measure on `ℝ≥0` with initial residual arrival time
`Y₀` followed by inter-arrival increments `W 0, W 1, …`: places unit Dirac masses at
`Y₀ ω + arrival W m ω` for all `m : ℕ`. -/
def delayedRenewalMeasure {Ω : Type*} (Y₀ : Ω → ℝ≥0) (W : ℕ → Ω → ℝ≥0) (ω : Ω) : Measure ℝ≥0 :=
  Measure.sum fun m : ℕ ↦ Measure.dirac (Y₀ ω + TauCeti.Probability.arrival W m ω)

/-- Defining equation for `delayedRenewalMeasure`. -/
theorem delayedRenewalMeasure_def {Ω : Type*} (Y₀ : Ω → ℝ≥0) (W : ℕ → Ω → ℝ≥0) (ω : Ω) :
    delayedRenewalMeasure Y₀ W ω =
      Measure.sum fun m : ℕ ↦ Measure.dirac (Y₀ ω + TauCeti.Probability.arrival W m ω) := by
  unfold delayedRenewalMeasure; rfl

/-- Giry measurability of `delayedRenewalMeasure Y₀ W`. -/
@[fun_prop]
theorem measurable_delayedRenewalMeasure {Ω : Type*} [MeasurableSpace Ω] {Y₀ : Ω → ℝ≥0}
    {W : ℕ → Ω → ℝ≥0} (hY₀ : Measurable Y₀) (hW : ∀ m, Measurable (W m)) :
    Measurable (delayedRenewalMeasure Y₀ W) := by
  have hm_arr : ∀ m : ℕ, Measurable (fun ω ↦ Y₀ ω + TauCeti.Probability.arrival W m ω) := fun m ↦ by
    have harr : Measurable (TauCeti.Probability.arrival W m) := by
      rw [funext (TauCeti.Probability.arrival_def W m)]
      exact Finset.measurable_sum _ fun i _ ↦ hW i
    exact hY₀.add harr
  have hm_seq : Measurable fun (ω : Ω) (m : ℕ) ↦
      Measure.dirac (Y₀ ω + TauCeti.Probability.arrival W m ω) :=
    Measurable.of_eval fun m ↦ Measure.measurable_dirac.comp (hm_arr m)
  exact Measure.measurable_sum.comp hm_seq

/-- `delayedRenewalMeasure Y₀ W ω` decomposes into the initial arrival `Measure.dirac (Y₀ ω)` plus
the `Y₀ ω`-shifted ordinary renewal arrival measure `TauCeti.Probability.renewalArrivalMeasure W`.
-/
theorem delayedRenewalMeasure_eq_dirac_add_map {Ω : Type*} (Y₀ : Ω → ℝ≥0) (W : ℕ → Ω → ℝ≥0)
    (ω : Ω) :
    delayedRenewalMeasure Y₀ W ω =
      Measure.dirac (Y₀ ω) +
        (TauCeti.Probability.renewalArrivalMeasure W ω).map (fun s ↦ Y₀ ω + s) := by
  ext s hs
  rw [delayedRenewalMeasure_def, Measure.sum_apply _ hs, add_apply,
    Measure.map_apply (by fun_prop) hs, TauCeti.Probability.renewalArrivalMeasure_def,
    Measure.sum_apply _ (hs.preimage (by fun_prop)),
    tsum_eq_zero_add' CompleteLattice.summable]
  simp only [TauCeti.Probability.arrival_zero, add_zero]
  congr 1
  refine tsum_congr fun m ↦ ?_
  rw [Measure.dirac_apply' _ (hs.preimage (by fun_prop)), Measure.dirac_apply' _ hs]
  rfl

/-- When `Y₀ = W 0` and the subsequent increments are `fun m ω ↦ W (m + 1) ω`,
`delayedRenewalMeasure` recovers `TauCeti.Probability.renewalArrivalMeasure W` identically. -/
@[simp]
theorem delayedRenewalMeasure_head_tail_eq {Ω : Type*} (W : ℕ → Ω → ℝ≥0) (ω : Ω) :
    delayedRenewalMeasure (W 0) (fun m ω' ↦ W (m + 1) ω') ω =
      TauCeti.Probability.renewalArrivalMeasure W ω := by
  rw [delayedRenewalMeasure_def, TauCeti.Probability.renewalArrivalMeasure_def]
  congr 1
  ext m : 1
  congr 1
  rw [TauCeti.Probability.arrival_def, TauCeti.Probability.arrival_def, Finset.sum_range_succ']
  exact add_comm _ _

end Definitions

/-! ### Small-interval Cox product density limit -/

section CoxProductDensity

private lemma finset_prod_one_sub {ι : Type*} (s : Finset ι) (a : ι → ℝ) :
    ∏ i ∈ s, (1 - a i) = ∑ t ∈ s.powerset, (-1 : ℝ) ^ t.card * ∏ i ∈ t, a i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih =>
    rw [Finset.prod_insert hx, ih, Finset.sum_powerset_insert hx, Finset.mul_sum]
    have hsplit : ∀ t ∈ s.powerset,
        (1 - a x) * ((-1 : ℝ) ^ t.card * ∏ i ∈ t, a i) =
          ((-1 : ℝ) ^ t.card * ∏ i ∈ t, a i) +
            ((-1 : ℝ) ^ (insert x t).card * ∏ i ∈ insert x t, a i) := by
      intro t ht
      have hxt : x ∉ t := fun hmem ↦ hx (Finset.mem_powerset.mp ht hmem)
      rw [Finset.card_insert_of_notMem hxt, Finset.prod_insert hxt, pow_succ]
      ring
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl hsplit

private lemma finset_prod_le_one' {ι : Type*} (s : Finset ι) {f : ι → ℝ}
    (hf0 : ∀ i ∈ s, 0 ≤ f i) (hf1 : ∀ i ∈ s, f i ≤ 1) :
    ∏ i ∈ s, f i ≤ 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have hprod0 : 0 ≤ ∏ i ∈ s, f i :=
      Finset.prod_nonneg fun i hi ↦ hf0 i (Finset.mem_insert_of_mem hi)
    calc f a * ∏ i ∈ s, f i
        ≤ 1 * 1 := mul_le_mul (hf1 a (Finset.mem_insert_self a s))
          (ih (fun i hi ↦ hf0 i (Finset.mem_insert_of_mem hi))
            (fun i hi ↦ hf1 i (Finset.mem_insert_of_mem hi))) hprod0 zero_le_one
      _ = 1 := mul_one 1

private lemma finset_prod_le_const_pow {ι : Type*} (s : Finset ι) {f : ι → ℝ} {M : ℝ}
    (hM : 0 ≤ M) (hf0 : ∀ i ∈ s, 0 ≤ f i) (hfM : ∀ i ∈ s, f i ≤ M) :
    ∏ i ∈ s, f i ≤ M ^ s.card := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, pow_succ']
    have hprod0 : 0 ≤ ∏ i ∈ s, f i :=
      Finset.prod_nonneg fun i hi ↦ hf0 i (Finset.mem_insert_of_mem hi)
    exact mul_le_mul (hfM a (Finset.mem_insert_self a s))
      (ih (fun i hi ↦ hf0 i (Finset.mem_insert_of_mem hi))
        (fun i hi ↦ hfM i (Finset.mem_insert_of_mem hi))) hprod0 hM

private lemma tendsto_finset_prod_nhds {α ι : Type*} {l : Filter α} (s : Finset ι)
    {g : α → ι → ℝ} {c : ι → ℝ}
    (hg : ∀ i ∈ s, Tendsto (fun a ↦ g a i) l (𝓝 (c i))) :
    Tendsto (fun a ↦ ∏ i ∈ s, g a i) l (𝓝 (∏ i ∈ s, c i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | @insert x s hx ih =>
    simp_rw [Finset.prod_insert hx]
    exact (hg x (Finset.mem_insert_self x s)).mul
      (ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi))

private lemma integrable_finset_sum_real {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (s : Finset ι) {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun ω ↦ ∑ i ∈ s, f i ω) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hpt : (fun ω ↦ ∑ i ∈ insert a s, f i ω) = fun ω ↦ f a ω + ∑ i ∈ s, f i ω := by
      ext ω; exact Finset.sum_insert ha
    rw [hpt]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum_real {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (s : Finset ι) {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    (∫ ω, ∑ i ∈ s, f i ω ∂μ) = ∑ i ∈ s, ∫ ω, f i ω ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hsum_int : Integrable (fun ω ↦ ∑ i ∈ s, f i ω) μ :=
      integrable_finset_sum_real s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hpt : (fun ω ↦ ∑ i ∈ insert a s, f i ω) = fun ω ↦ f a ω + ∑ i ∈ s, f i ω := by
      ext ω; exact Finset.sum_insert ha
    rw [hpt, integral_add (hf a (Finset.mem_insert_self a s)) hsum_int,
      Finset.sum_insert ha, ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))]

lemma withDensity_nnvolume_Ioc_eq {g : ℝ → ℝ} (hg_meas : Measurable g)
    {M : ℝ} (_ : 0 ≤ M) (hg_nonneg : ∀ s, 0 ≤ g s) (hg_le : ∀ s, g s ≤ M) (a b : ℝ≥0) :
    (TauCeti.nnvolume.withDensity fun t : ℝ≥0 ↦ ENNReal.ofReal (g (t : ℝ))) (Set.Ioc a b) =
      ENNReal.ofReal (∫ s in Set.Ioc (a : ℝ) (b : ℝ), g s) := by
  rw [withDensity_apply _ measurableSet_Ioc, ← lintegral_indicator measurableSet_Ioc]
  have hfn : ∀ t : ℝ≥0,
      (Set.Ioc a b).indicator (fun t' : ℝ≥0 ↦ ENNReal.ofReal (g (t' : ℝ))) t =
        (Set.Ioc (a : ℝ) (b : ℝ)).indicator (fun s : ℝ ↦ ENNReal.ofReal (g s)) (t : ℝ) := by
    intro t
    by_cases ht : t ∈ Set.Ioc a b
    · have ht_r : (t : ℝ) ∈ Set.Ioc (a : ℝ) (b : ℝ) := by exact_mod_cast ht
      simp [ht, ht_r]
    · have ht_r : (t : ℝ) ∉ Set.Ioc (a : ℝ) (b : ℝ) := by exact_mod_cast ht
      simp [ht, ht_r]
  have hmap := lintegral_map (μ := TauCeti.nnvolume)
    (f := (Set.Ioc (a : ℝ) (b : ℝ)).indicator fun s : ℝ ↦ ENNReal.ofReal (g s))
    ((ENNReal.measurable_ofReal.comp hg_meas).indicator measurableSet_Ioc)
    measurable_coe_nnreal_real
  rw [lintegral_congr hfn, ← hmap, TauCeti.map_coe_nnvolume,
    lintegral_indicator measurableSet_Ioc, Measure.restrict_restrict measurableSet_Ioc]
  have hinter : Set.Ioc (a : ℝ) (b : ℝ) ∩ Set.Ici 0 = Set.Ioc (a : ℝ) (b : ℝ) :=
    Set.inter_eq_left.mpr fun s hs ↦ a.coe_nonneg.trans hs.1.le
  rw [hinter]
  have hint : IntegrableOn g (Set.Ioc (a : ℝ) (b : ℝ)) volume := by
    refine (integrableOn_const (C := M) (by simp)).mono' hg_meas.aestronglyMeasurable ?_
    refine ae_of_all _ fun s ↦ ?_
    rw [Real.norm_of_nonneg (hg_nonneg s)]
    exact hg_le s
  rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun s ↦ hg_nonneg s)]

private lemma cox_measureReal_consecutiveIntervalEvent {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {N : Ω → Measure ℝ≥0} {Λ : ℝ → Ω → ℝ}
    (hΛ_meas : Measurable (Function.uncurry Λ))
    {M : ℝ} (hM : 0 ≤ M) (hΛ_nonneg : ∀ s ω, 0 ≤ Λ s ω) (hΛ_le : ∀ s ω, Λ s ω ≤ M)
    (hCox : IsCoxProcess P N
      (fun ω ↦ TauCeti.nnvolume.withDensity fun t : ℝ≥0 ↦ ENNReal.ofReal (Λ (t : ℝ) ω)))
    {n : ℕ} {x : Fin n → ℝ≥0} {h : ℝ≥0}
    (hsep : ∀ j : Fin (n - 1), x ⟨j.1, by omega⟩ + h ≤ x ⟨j.1 + 1, by omega⟩) :
    P.real {ω | N ω ∈ consecutiveIntervalEvent x h} =
      ∫ ω, (∏ i : Fin n,
          (1 - Real.exp (-∫ s in Set.Ioc (x i : ℝ) ((x i + h : ℝ≥0) : ℝ), Λ s ω))) *
        (∏ j : Fin (n - 1),
          Real.exp (-∫ s in Set.Ioc ((x ⟨j.1, by omega⟩ + h : ℝ≥0) : ℝ)
            (x ⟨j.1 + 1, by omega⟩ : ℝ), Λ s ω)) ∂P := by
  classical
  let _ := hCox.isProbabilityMeasure
  let μ_dir : Ω → Measure ℝ≥0 := fun ω ↦
    TauCeti.nnvolume.withDensity fun t : ℝ≥0 ↦ ENNReal.ofReal (Λ (t : ℝ) ω)
  let A : Fin n → Set ℝ≥0 := fun i ↦ Set.Ioc (x i) (x i + h)
  let B : Fin (n - 1) → Set ℝ≥0 := fun j ↦
    Set.Ioc (x ⟨j.1, by omega⟩ + h) (x ⟨j.1 + 1, by omega⟩)
  let BU : Set ℝ≥0 := ⋃ j : Fin (n - 1), B j
  have hmono_x : Monotone x := by
    intro i₁ i₂ hle
    have hrec : ∀ k : ℕ, (hk : i₁.1 + k < n) → x i₁ ≤ x ⟨i₁.1 + k, hk⟩ := by
      intro k
      induction k with
      | zero => intro _; exact le_rfl
      | succ k ih =>
        intro hk
        have hk' : i₁.1 + k < n := by omega
        have hj := hsep ⟨i₁.1 + k, by omega⟩
        exact (ih hk').trans (le_self_add.trans hj)
    have hi₂_eq : (⟨i₁.1 + (i₂.1 - i₁.1), by omega⟩ : Fin n) = i₂ := by
      ext; dsimp; exact Nat.add_sub_of_le hle
    simpa [hi₂_eq] using hrec (i₂.1 - i₁.1) (by omega)
  have hA_disj : Pairwise (Function.onFun Disjoint A) := by
    intro i₁ i₂ hne
    rw [Function.onFun, Set.disjoint_left]
    intro u hu₁ hu₂
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · have h1 : x i₁ + h ≤ x ⟨i₁.1 + 1, by omega⟩ := hsep ⟨i₁.1, by omega⟩
      have h2 : x ⟨i₁.1 + 1, by omega⟩ ≤ x i₂ :=
        hmono_x (Fin.le_def.mpr (Nat.succ_le_of_lt hlt))
      exact not_lt_of_ge (hu₁.2.trans (h1.trans h2)) hu₂.1
    · have h1 : x i₂ + h ≤ x ⟨i₂.1 + 1, by omega⟩ := hsep ⟨i₂.1, by omega⟩
      have h2 : x ⟨i₂.1 + 1, by omega⟩ ≤ x i₁ :=
        hmono_x (Fin.le_def.mpr (Nat.succ_le_of_lt hgt))
      exact not_lt_of_ge (hu₂.2.trans (h1.trans h2)) hu₁.1
  have hB_disj : Pairwise (Function.onFun Disjoint B) := by
    intro j₁ j₂ hne
    rw [Function.onFun, Set.disjoint_left]
    intro u hu₁ hu₂
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · have h1 : x ⟨j₁.1 + 1, by omega⟩ ≤ x ⟨j₂.1, by omega⟩ :=
        hmono_x (Fin.le_def.mpr (Nat.succ_le_of_lt hlt))
      exact not_lt_of_ge (hu₁.2.trans (h1.trans le_self_add)) hu₂.1
    · have h1 : x ⟨j₂.1 + 1, by omega⟩ ≤ x ⟨j₁.1, by omega⟩ :=
        hmono_x (Fin.le_def.mpr (Nat.succ_le_of_lt hgt))
      exact not_lt_of_ge (hu₂.2.trans (h1.trans le_self_add)) hu₁.1
  have hAB_disj : ∀ (i : Fin n) (j : Fin (n - 1)), Disjoint (A i) (B j) := by
    intro i j
    rw [Set.disjoint_left]
    intro u huA huB
    by_cases hij : i.1 ≤ j.1
    · have h1 : x i ≤ x ⟨j.1, by omega⟩ := hmono_x (Fin.le_def.mpr hij)
      exact not_lt_of_ge (huA.2.trans (add_le_add h1 le_rfl)) huB.1
    · have hj1 : j.1 + 1 ≤ i.1 := Nat.succ_le_of_lt (not_le.mp hij)
      have h1 : x ⟨j.1 + 1, by omega⟩ ≤ x i := hmono_x (Fin.le_def.mpr hj1)
      exact not_lt_of_ge (huB.2.trans h1) huA.1
  have hBU_meas : MeasurableSet BU := MeasurableSet.iUnion fun _ ↦ measurableSet_Ioc
  let ES : Finset (Fin n) → Set ℝ≥0 := fun S ↦ (⋃ i ∈ S, A i) ∪ BU
  have hES_meas : ∀ S, MeasurableSet (ES S) := fun S ↦
    (S.measurableSet_biUnion fun _ _ ↦ measurableSet_Ioc).union hBU_meas
  let indC : Ω → ℝ := ({ω' | N ω' ∈ consecutiveIntervalEvent x h}).indicator (fun _ ↦ 1)
  let indA : Fin n → Ω → ℝ := fun i ↦ ({ω' | N ω' (A i) = 0}).indicator (fun _ ↦ 1)
  let indBU : Ω → ℝ := ({ω' | N ω' BU = 0}).indicator (fun _ ↦ 1)
  let indES : Finset (Fin n) → Ω → ℝ := fun S ↦ ({ω' | N ω' (ES S) = 0}).indicator (fun _ ↦ 1)
  have hpt_ind : ∀ ω : Ω, indC ω =
      ∑ S ∈ (Finset.univ : Finset (Fin n)).powerset, (-1 : ℝ) ^ S.card * indES S ω := by
    intro ω
    have hlhs : indC ω = (∏ i ∈ (Finset.univ : Finset (Fin n)), (1 - indA i ω)) * indBU ω := by
      by_cases hBU0 : N ω BU = 0
      · have hB_all : ∀ j : Fin (n - 1), N ω (B j) = 0 := measure_iUnion_null_iff.mp hBU0
        have hBU_val : indBU ω = 1 := Set.indicator_of_mem hBU0 _
        rw [hBU_val, mul_one]
        by_cases hA_all : ∀ i : Fin n, N ω (A i) ≠ 0
        · have hmemC : ω ∈ {ω' | N ω' ∈ consecutiveIntervalEvent x h} := by
            rw [Set.mem_ofPred_eq, consecutiveIntervalEvent_def, Set.mem_ofPred_eq]
            exact ⟨hA_all, hB_all⟩
          rw [show indC ω = 1 from Set.indicator_of_mem hmemC _]
          symm
          refine Finset.prod_eq_one fun i _ ↦ ?_
          have hA_val : indA i ω = 0 := Set.indicator_of_notMem (hA_all i) _
          rw [hA_val, sub_zero]
        · have hnotC : ω ∉ {ω' | N ω' ∈ consecutiveIntervalEvent x h} := by
            rw [Set.mem_ofPred_eq, consecutiveIntervalEvent_def, Set.mem_ofPred_eq]
            exact fun hc ↦ hA_all hc.1
          rw [show indC ω = 0 from Set.indicator_of_notMem hnotC _]
          push Not at hA_all
          obtain ⟨i₀, hi₀⟩ := hA_all
          symm
          refine Finset.prod_eq_zero (Finset.mem_univ i₀) ?_
          have hA_val : indA i₀ ω = 1 := Set.indicator_of_mem hi₀ _
          rw [hA_val, sub_self]
      · have hB_not : ¬ ∀ j : Fin (n - 1), N ω (B j) = 0 :=
          fun hall ↦ hBU0 (measure_iUnion_null_iff.mpr hall)
        have hnotC : ω ∉ {ω' | N ω' ∈ consecutiveIntervalEvent x h} := by
          rw [Set.mem_ofPred_eq, consecutiveIntervalEvent_def, Set.mem_ofPred_eq]
          exact fun hc ↦ hB_not hc.2
        have hC_val : indC ω = 0 := Set.indicator_of_notMem hnotC _
        have hBU_val : indBU ω = 0 := Set.indicator_of_notMem hBU0 _
        rw [hC_val, hBU_val, mul_zero]
    rw [hlhs, finset_prod_one_sub, Finset.sum_mul]
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    rw [mul_assoc]
    congr 1
    by_cases hES0 : N ω (ES S) = 0
    · have h1 : N ω (⋃ i ∈ S, A i) = 0 ∧ N ω BU = 0 := measure_union_null_iff.mp hES0
      have h2 : ∀ i ∈ S, N ω (A i) = 0 := (measure_biUnion_null_iff S.countable_toSet).mp h1.1
      have hES_val : indES S ω = 1 := Set.indicator_of_mem hES0 _
      have hBU_val : indBU ω = 1 := Set.indicator_of_mem h1.2 _
      rw [hES_val, hBU_val, mul_one]
      exact Finset.prod_eq_one fun i hi ↦ Set.indicator_of_mem (h2 i hi) _
    · have hES_val : indES S ω = 0 := Set.indicator_of_notMem hES0 _
      rw [hES_val]
      by_cases hBU0 : N ω BU = 0
      · have hnot : ¬ ∀ i ∈ S, N ω (A i) = 0 := fun hall ↦
          hES0 (measure_union_null_iff.mpr
            ⟨(measure_biUnion_null_iff S.countable_toSet).mpr hall, hBU0⟩)
        push Not at hnot
        obtain ⟨i₀, hi₀S, hi₀⟩ := hnot
        have h0 : ∏ i ∈ S, indA i ω = 0 :=
          Finset.prod_eq_zero hi₀S (Set.indicator_of_notMem hi₀ _)
        rw [h0, zero_mul]
      · have hBU_val : indBU ω = 0 := Set.indicator_of_notMem hBU0 _
        rw [hBU_val, mul_zero]
  have hm_consec : MeasurableSet {ω | N ω ∈ consecutiveIntervalEvent x h} :=
    (measurableSet_consecutiveIntervalEvent x h).preimage hCox.measurable_left
  have hm_void : ∀ S, MeasurableSet {ω | N ω (ES S) = 0} := fun S ↦
    (measurableSet_eq_fun (Measure.measurable_coe (hES_meas S)) measurable_const).preimage
      hCox.measurable_left
  have hint_sum : P.real {ω | N ω ∈ consecutiveIntervalEvent x h} =
      ∑ S ∈ (Finset.univ : Finset (Fin n)).powerset,
        (-1 : ℝ) ^ S.card * P.real {ω | N ω (ES S) = 0} := by
    have h1 : P.real {ω | N ω ∈ consecutiveIntervalEvent x h} = ∫ ω, indC ω ∂P := by
      change P.real _ = ∫ ω, ({ω' | _}).indicator (fun _ ↦ (1 : ℝ)) ω ∂P
      rw [integral_indicator_const _ hm_consec, smul_eq_mul, mul_one]
    rw [h1, integral_congr_ae (ae_of_all _ hpt_ind),
      integral_finset_sum_real _ fun S _ ↦
        ((integrable_indicator_iff (hm_void S)).mpr
          (integrableOn_const (measure_ne_top P _))).const_mul _]
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    rw [integral_const_mul]
    congr 1
    rw [integral_indicator_const _ (hm_void S), smul_eq_mul, mul_one]
  rw [hint_sum]
  have hΛ_slice_meas : ∀ ω, Measurable (fun s ↦ Λ s ω) := fun ω ↦
    hΛ_meas.comp (measurable_id.prodMk measurable_const)
  have hμA : ∀ ω (i : Fin n), μ_dir ω (A i) =
      ENNReal.ofReal (∫ s in Set.Ioc (x i : ℝ) ((x i + h : ℝ≥0) : ℝ), Λ s ω) := fun ω i ↦
    withDensity_nnvolume_Ioc_eq (hΛ_slice_meas ω) hM (fun s ↦ hΛ_nonneg s ω)
      (fun s ↦ hΛ_le s ω) (x i) (x i + h)
  have hμB : ∀ ω (j : Fin (n - 1)), μ_dir ω (B j) =
      ENNReal.ofReal (∫ s in Set.Ioc ((x ⟨j.1, by omega⟩ + h : ℝ≥0) : ℝ)
        (x ⟨j.1 + 1, by omega⟩ : ℝ), Λ s ω) := fun ω j ↦
    withDensity_nnvolume_Ioc_eq (hΛ_slice_meas ω) hM (fun s ↦ hΛ_nonneg s ω)
      (fun s ↦ hΛ_le s ω) (x ⟨j.1, by omega⟩ + h) (x ⟨j.1 + 1, by omega⟩)
  have hvoid_eq : ∀ S : Finset (Fin n),
      P.real {ω | N ω (ES S) = 0} =
        ∫ ω, (∏ i ∈ S,
            Real.exp (-∫ s in Set.Ioc (x i : ℝ) ((x i + h : ℝ≥0) : ℝ), Λ s ω)) *
          (∏ j : Fin (n - 1),
            Real.exp (-∫ s in Set.Ioc ((x ⟨j.1, by omega⟩ + h : ℝ≥0) : ℝ)
              (x ⟨j.1 + 1, by omega⟩ : ℝ), Λ s ω)) ∂P := by
    intro S
    have hv := hCox.voidProb_eq (hES_meas S)
    have hdisj_U_BU : Disjoint (⋃ i ∈ S, A i) BU := by
      rw [Set.disjoint_left]
      intro u huA huB
      simp only [Set.mem_iUnion, BU] at huA huB
      obtain ⟨i, _, hi⟩ := huA
      obtain ⟨j, hj⟩ := huB
      exact Set.disjoint_left.mp (hAB_disj i j) hi hj
    have hμES : ∀ ω, μ_dir ω (ES S) =
        ENNReal.ofReal ((∑ i ∈ S, ∫ s in Set.Ioc (x i : ℝ) ((x i + h : ℝ≥0) : ℝ), Λ s ω) +
          ∑ j : Fin (n - 1), ∫ s in Set.Ioc ((x ⟨j.1, by omega⟩ + h : ℝ≥0) : ℝ)
            (x ⟨j.1 + 1, by omega⟩ : ℝ), Λ s ω) := by
      intro ω
      rw [measure_union hdisj_U_BU hBU_meas,
        measure_biUnion_finset (fun i _ i' _ hii' ↦ hA_disj hii') (fun _ _ ↦ measurableSet_Ioc),
        measure_iUnion hB_disj (fun _ ↦ measurableSet_Ioc), tsum_fintype]
      simp_rw [hμA ω, hμB ω]
      have hnnA : ∀ i ∈ S, 0 ≤ ∫ s in Set.Ioc (x i : ℝ) ((x i + h : ℝ≥0) : ℝ), Λ s ω :=
        fun i _ ↦ setIntegral_nonneg measurableSet_Ioc fun s _ ↦ hΛ_nonneg s ω
      have hnnB : ∀ j ∈ (Finset.univ : Finset (Fin (n - 1))),
          0 ≤ ∫ s in Set.Ioc ((x ⟨j.1, by omega⟩ + h : ℝ≥0) : ℝ)
            (x ⟨j.1 + 1, by omega⟩ : ℝ), Λ s ω :=
        fun j _ ↦ setIntegral_nonneg measurableSet_Ioc fun s _ ↦ hΛ_nonneg s ω
      rw [← ENNReal.ofReal_sum_of_nonneg hnnA, ← ENNReal.ofReal_sum_of_nonneg hnnB,
        ← ENNReal.ofReal_add (Finset.sum_nonneg hnnA) (Finset.sum_nonneg hnnB)]
    let gS : Ω → ℝ := fun ω ↦
      (∏ i ∈ S, Real.exp (-∫ s in Set.Ioc (x i : ℝ) ((x i + h : ℝ≥0) : ℝ), Λ s ω)) *
      (∏ j : Fin (n - 1), Real.exp (-∫ s in Set.Ioc ((x ⟨j.1, by omega⟩ + h : ℝ≥0) : ℝ)
        (x ⟨j.1 + 1, by omega⟩ : ℝ), Λ s ω))
    have hgS_meas : Measurable gS := by
      refine (Finset.measurable_prod S fun _ _ ↦ ?_).mul
        (Finset.measurable_prod Finset.univ fun _ _ ↦ ?_)
      · exact Real.measurable_exp.comp (Measurable.neg
          (hΛ_meas.stronglyMeasurable.integral_prod_left.measurable))
      · exact Real.measurable_exp.comp (Measurable.neg
          (hΛ_meas.stronglyMeasurable.integral_prod_left.measurable))
    have hgS_int : Integrable gS P := by
      refine (integrable_const (1 : ℝ)).mono' hgS_meas.aestronglyMeasurable (ae_of_all _ fun ω ↦ ?_)
      have hnn : 0 ≤ gS ω := mul_nonneg (Finset.prod_nonneg fun _ _ ↦ (Real.exp_pos _).le)
        (Finset.prod_nonneg fun _ _ ↦ (Real.exp_pos _).le)
      rw [Real.norm_of_nonneg hnn]
      have hle1 : ∏ i ∈ S, Real.exp (-∫ s in Set.Ioc (x i : ℝ) ((x i + h : ℝ≥0) : ℝ), Λ s ω) ≤ 1 :=
        finset_prod_le_one' S (fun _ _ ↦ (Real.exp_pos _).le) fun _ _ ↦ by
          rw [Real.exp_le_one_iff, neg_nonpos]
          exact setIntegral_nonneg measurableSet_Ioc fun s _ ↦ hΛ_nonneg s ω
      have hle2 : ∏ j : Fin (n - 1), Real.exp (-∫ s in Set.Ioc
          ((x ⟨j.1, by omega⟩ + h : ℝ≥0) : ℝ) (x ⟨j.1 + 1, by omega⟩ : ℝ), Λ s ω) ≤ 1 :=
        finset_prod_le_one' Finset.univ (fun _ _ ↦ (Real.exp_pos _).le) fun _ _ ↦ by
          rw [Real.exp_le_one_iff, neg_nonpos]
          exact setIntegral_nonneg measurableSet_Ioc fun s _ ↦ hΛ_nonneg s ω
      calc gS ω ≤ 1 * 1 :=
            mul_le_mul hle1 hle2 (Finset.prod_nonneg fun _ _ ↦ (Real.exp_pos _).le) zero_le_one
        _ = 1 := mul_one 1
    have hpt_exp : ∀ ω, (ENNReal.expNeg (μ_dir ω (ES S)) : ℝ≥0∞) = ENNReal.ofReal (gS ω) := by
      intro ω
      rw [hμES ω]
      have hsum_nn : 0 ≤ (∑ i ∈ S, ∫ s in Set.Ioc (x i : ℝ) ((x i + h : ℝ≥0) : ℝ), Λ s ω) +
          ∑ j : Fin (n - 1), ∫ s in Set.Ioc ((x ⟨j.1, by omega⟩ + h : ℝ≥0) : ℝ)
            (x ⟨j.1 + 1, by omega⟩ : ℝ), Λ s ω :=
        add_nonneg (Finset.sum_nonneg fun _ _ ↦
            setIntegral_nonneg measurableSet_Ioc fun s _ ↦ hΛ_nonneg s ω)
          (Finset.sum_nonneg fun _ _ ↦
            setIntegral_nonneg measurableSet_Ioc fun s _ ↦ hΛ_nonneg s ω)
      rw [ENNReal.ofReal, ENNReal.expNeg_coe, Real.coe_toNNReal _ hsum_nn]
      have heq_real :
          Real.exp (-((∑ i ∈ S, ∫ s in Set.Ioc (x i : ℝ) ((x i + h : ℝ≥0) : ℝ), Λ s ω) +
            ∑ j : Fin (n - 1), ∫ s in Set.Ioc ((x ⟨j.1, by omega⟩ + h : ℝ≥0) : ℝ)
              (x ⟨j.1 + 1, by omega⟩ : ℝ), Λ s ω)) = gS ω := by
        dsimp only [gS]
        rw [neg_add, Real.exp_add, ← Real.exp_sum, ← Real.exp_sum, Finset.sum_neg_distrib,
          Finset.sum_neg_distrib]
      change ENNReal.ofReal (Real.exp _) = ENNReal.ofReal (gS ω)
      rw [heq_real]
    have hvoid_prob : P.voidProb N (ES S) = P {ω | N ω (ES S) = 0} := by
      rw [← Measure.laplaceFunctional_indicator_top hCox.measurable_left (hES_meas S),
        Measure.voidProb_eq_laplaceFunctional_indicator_top hCox.measurable_left (hES_meas S)]
    rw [Measure.real, ← hvoid_prob, hv, lintegral_congr hpt_exp,
      ← ofReal_integral_eq_lintegral_ofReal hgS_int
        (ae_of_all _ fun _ ↦ mul_nonneg (Finset.prod_nonneg fun _ _ ↦ (Real.exp_pos _).le)
          (Finset.prod_nonneg fun _ _ ↦ (Real.exp_pos _).le)),
      ENNReal.toReal_ofReal (integral_nonneg fun _ ↦
        mul_nonneg (Finset.prod_nonneg fun _ _ ↦ (Real.exp_pos _).le)
          (Finset.prod_nonneg fun _ _ ↦ (Real.exp_pos _).le))]
  simp_rw [hvoid_eq]
  have hint_term : ∀ S ∈ (Finset.univ : Finset (Fin n)).powerset,
      Integrable (fun ω ↦ (-1 : ℝ) ^ S.card *
        ((∏ i ∈ S, Real.exp (-∫ s in Set.Ioc (x i : ℝ) ((x i + h : ℝ≥0) : ℝ), Λ s ω)) *
        (∏ j : Fin (n - 1), Real.exp (-∫ s in Set.Ioc ((x ⟨j.1, by omega⟩ + h : ℝ≥0) : ℝ)
          (x ⟨j.1 + 1, by omega⟩ : ℝ), Λ s ω)))) P := by
    intro S _
    refine Integrable.const_mul ?_ _
    refine (integrable_const (1 : ℝ)).mono' ?_ (ae_of_all _ fun ω ↦ ?_)
    · refine ((Finset.measurable_prod S fun _ _ ↦
        Real.measurable_exp.comp (Measurable.neg
          (hΛ_meas.stronglyMeasurable.integral_prod_left.measurable))).mul
        (Finset.measurable_prod Finset.univ fun _ _ ↦
          Real.measurable_exp.comp (Measurable.neg
            (hΛ_meas.stronglyMeasurable.integral_prod_left.measurable)))).aestronglyMeasurable
    · rw [Real.norm_of_nonneg (mul_nonneg (Finset.prod_nonneg fun _ _ ↦ (Real.exp_pos _).le)
        (Finset.prod_nonneg fun _ _ ↦ (Real.exp_pos _).le))]
      have hle1 :
          (∏ i ∈ S, Real.exp (-∫ s in Set.Ioc (x i : ℝ) ((x i + h : ℝ≥0) : ℝ), Λ s ω)) ≤ 1 :=
        finset_prod_le_one' S (fun _ _ ↦ (Real.exp_pos _).le) fun i _ ↦
          Real.exp_le_one_iff.mpr
            (neg_nonpos.mpr (setIntegral_nonneg measurableSet_Ioc fun s _ ↦ hΛ_nonneg s ω))
      have hle2 :
          (∏ j : Fin (n - 1), Real.exp (-∫ s in Set.Ioc ((x ⟨j.1, by omega⟩ + h : ℝ≥0) : ℝ)
            (x ⟨j.1 + 1, by omega⟩ : ℝ), Λ s ω)) ≤ 1 :=
        finset_prod_le_one' Finset.univ (fun _ _ ↦ (Real.exp_pos _).le) fun j _ ↦
          Real.exp_le_one_iff.mpr
            (neg_nonpos.mpr (setIntegral_nonneg measurableSet_Ioc fun s _ ↦ hΛ_nonneg s ω))
      calc _ ≤ 1 * 1 :=
            mul_le_mul hle1 hle2 (Finset.prod_nonneg fun _ _ ↦ (Real.exp_pos _).le) zero_le_one
        _ = 1 := mul_one 1
  have hpull : (∑ S ∈ (Finset.univ : Finset (Fin n)).powerset,
      (-1 : ℝ) ^ S.card * ∫ ω,
        (∏ i ∈ S, Real.exp (-∫ s in Set.Ioc (x i : ℝ) ((x i + h : ℝ≥0) : ℝ), Λ s ω)) *
        (∏ j : Fin (n - 1), Real.exp (-∫ s in Set.Ioc ((x ⟨j.1, by omega⟩ + h : ℝ≥0) : ℝ)
          (x ⟨j.1 + 1, by omega⟩ : ℝ), Λ s ω)) ∂P) =
      ∫ ω, ∑ S ∈ (Finset.univ : Finset (Fin n)).powerset,
        (-1 : ℝ) ^ S.card *
          ((∏ i ∈ S, Real.exp (-∫ s in Set.Ioc (x i : ℝ) ((x i + h : ℝ≥0) : ℝ), Λ s ω)) *
          (∏ j : Fin (n - 1), Real.exp (-∫ s in Set.Ioc ((x ⟨j.1, by omega⟩ + h : ℝ≥0) : ℝ)
            (x ⟨j.1 + 1, by omega⟩ : ℝ), Λ s ω))) ∂P := by
    rw [integral_finset_sum_real _ hint_term]
    refine Finset.sum_congr rfl fun S _ ↦ (integral_const_mul _ _).symm
  rw [hpull]
  refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
  simp_rw [← mul_assoc]
  rw [← Finset.sum_mul, ← finset_prod_one_sub]

private lemma tendsto_setIntegral_Ioc_div_nhdsGT {g : ℝ → ℝ} (hg_meas : Measurable g)
    {M : ℝ} (_hM : 0 ≤ M) (hg_nonneg : ∀ s, 0 ≤ g s) (hg_le : ∀ s, g s ≤ M)
    (a : ℝ≥0) (hrc : ContinuousWithinAt g (Set.Ici (a : ℝ)) (a : ℝ)) :
    Tendsto (fun h : ℝ≥0 ↦ (∫ s in Set.Ioc (a : ℝ) ((a + h : ℝ≥0) : ℝ), g s) / (h : ℝ))
      (𝓝[>] 0) (𝓝 (g (a : ℝ))) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousWithinAt_iff.mp hrc (ε / 2) (half_pos hε)
  have hev : ∀ᶠ h : ℝ≥0 in 𝓝[>] 0, h < Real.toNNReal δ :=
    eventually_nhdsWithin_of_eventually_nhds (Iio_mem_nhds (Real.toNNReal_pos.mpr hδ_pos))
  filter_upwards [eventually_mem_nhdsWithin, hev] with h (hh_pos : (0 : ℝ≥0) < h) hh_lt
  have hh_real : (0 : ℝ) < (h : ℝ) := NNReal.coe_pos.mpr hh_pos
  have hh_δ : (h : ℝ) < δ := by
    have h1 := NNReal.coe_lt_coe.mpr hh_lt
    rwa [Real.coe_toNNReal δ hδ_pos.le] at h1
  have hint_g : IntegrableOn g (Set.Ioc (a : ℝ) ((a + h : ℝ≥0) : ℝ)) volume := by
    refine (integrableOn_const (C := M) (by simp)).mono' hg_meas.aestronglyMeasurable
      (ae_of_all _ fun s ↦ ?_)
    rw [Real.norm_of_nonneg (hg_nonneg s)]
    exact hg_le s
  have hvol : volume.real (Set.Ioc (a : ℝ) ((a + h : ℝ≥0) : ℝ)) = (h : ℝ) := by
    rw [Measure.real, Real.volume_Ioc, NNReal.coe_add, add_sub_cancel_left,
      ENNReal.toReal_ofReal hh_real.le]
  have hconst : (∫ _ in Set.Ioc (a : ℝ) ((a + h : ℝ≥0) : ℝ), g (a : ℝ)) / (h : ℝ) = g (a : ℝ) := by
    rw [setIntegral_const, hvol, smul_eq_mul, mul_comm, mul_div_cancel_right₀ _ hh_real.ne']
  rw [Real.dist_eq, ← hconst, ← sub_div,
    ← integral_sub hint_g (integrableOn_const (by simp)),
    abs_div, abs_of_pos hh_real]
  have hbd : |∫ s in Set.Ioc (a : ℝ) ((a + h : ℝ≥0) : ℝ), (g s - g (a : ℝ))| ≤
      (ε / 2) * (h : ℝ) := by
    calc |∫ s in Set.Ioc (a : ℝ) ((a + h : ℝ≥0) : ℝ), (g s - g (a : ℝ))|
        ≤ ∫ s in Set.Ioc (a : ℝ) ((a + h : ℝ≥0) : ℝ), |g s - g (a : ℝ)| := by
          simpa only [Real.norm_eq_abs] using
            norm_integral_le_integral_norm fun s ↦ g s - g (a : ℝ)
      _ ≤ ∫ _ in Set.Ioc (a : ℝ) ((a + h : ℝ≥0) : ℝ), (ε / 2) := by
          refine setIntegral_mono_on
            ((hint_g.sub (integrableOn_const (by simp))).abs)
            (integrableOn_const (by simp)) measurableSet_Ioc fun s hs ↦ ?_
          have hs_ici : s ∈ Set.Ici (a : ℝ) := Set.mem_Ici.mpr hs.1.le
          have hs_dist : dist s (a : ℝ) < δ := by
            rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hs.1.le)]
            have h2 : s ≤ (a : ℝ) + (h : ℝ) := by simpa [NNReal.coe_add] using hs.2
            linarith
          exact (hδ hs_ici hs_dist).le
      _ = (ε / 2) * (h : ℝ) := by
          rw [setIntegral_const, hvol, smul_eq_mul, mul_comm]
  calc |∫ s in Set.Ioc (a : ℝ) ((a + h : ℝ≥0) : ℝ), (g s - g (a : ℝ))| / (h : ℝ)
      ≤ ((ε / 2) * (h : ℝ)) / (h : ℝ) := div_le_div_of_nonneg_right hbd hh_real.le
    _ = ε / 2 := mul_div_cancel_right₀ _ hh_real.ne'
    _ < ε := half_lt_self hε

/-- Small-interval Cox product density theorem (Eq. `\label{dspp}` of `main.tex`): for a directed
Cox process `IsCoxProcess P N` with bounded nonnegative intensity `Λ` that is almost surely
right-continuous at `x 0 < x 1 < ⋯ < x (n - 1)`,
`P.real {ω | N ω ∈ consecutiveIntervalEvent x h} / h^n → dsppProductDensity P Λ x` as `h → 0⁺`. -/
theorem tendsto_cox_consecutiveIntervalEvent_eq_dsppProductDensity
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {N : Ω → Measure ℝ≥0} {Λ : ℝ → Ω → ℝ}
    (hΛ_meas : Measurable (Function.uncurry Λ))
    {M : ℝ} (hM : 0 ≤ M) (hΛ_nonneg : ∀ s ω, 0 ≤ Λ s ω) (hΛ_le : ∀ s ω, Λ s ω ≤ M)
    (hCox : IsCoxProcess P N
      (fun ω ↦ TauCeti.nnvolume.withDensity fun t : ℝ≥0 ↦ ENNReal.ofReal (Λ (t : ℝ) ω)))
    {n : ℕ} {x : Fin n → ℝ≥0} (hx : StrictMono x)
    (hΛ_rc : ∀ i : Fin n, ∀ᵐ ω ∂P,
      ContinuousWithinAt (fun s ↦ Λ s ω) (Set.Ici (x i : ℝ)) (x i : ℝ)) :
    Tendsto (fun h : ℝ≥0 ↦
      P.real {ω | N ω ∈ consecutiveIntervalEvent x h} / (h : ℝ) ^ n)
      (𝓝[>] 0) (𝓝 (dsppProductDensity P Λ (fun i ↦ (x i : ℝ)))) := by
  let _ := hCox.isProbabilityMeasure
  have hex_δ : ∃ δ : ℝ≥0, 0 < δ ∧
      ∀ j : Fin (n - 1), x ⟨j.1, by omega⟩ + δ ≤ x ⟨j.1 + 1, by omega⟩ := by
    by_cases hn : n ≤ 1
    · exact ⟨1, zero_lt_one, fun j ↦ False.elim (by have := j.2; omega)⟩
    · have hn2 : 2 ≤ n := by omega
      let gaps : Finset ℝ≥0 := Finset.univ.image
        (fun j : Fin (n - 1) ↦ x ⟨j.1 + 1, by omega⟩ - x ⟨j.1, by omega⟩)
      have hne : gaps.Nonempty := Finset.Nonempty.image ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ _
      let δ := gaps.min' hne
      have hδ_pos : 0 < δ := by
        obtain ⟨j, _, hj_eq⟩ := Finset.mem_image.mp (Finset.min'_mem gaps hne)
        dsimp only [δ]
        rw [← hj_eq]
        exact tsub_pos_of_lt (hx (show (⟨j.1, by omega⟩ : Fin n) < ⟨j.1 + 1, by omega⟩ by
          simp [Fin.lt_def]))
      refine ⟨δ, hδ_pos, fun j ↦ ?_⟩
      have hle : δ ≤ x ⟨j.1 + 1, by omega⟩ - x ⟨j.1, by omega⟩ :=
        Finset.min'_le gaps _ (Finset.mem_image_of_mem _ (Finset.mem_univ j))
      have hlt : x ⟨j.1, by omega⟩ ≤ x ⟨j.1 + 1, by omega⟩ :=
        (hx (show (⟨j.1, by omega⟩ : Fin n) < ⟨j.1 + 1, by omega⟩ by simp [Fin.lt_def])).le
      exact add_le_of_le_tsub_left_of_le hlt hle
  obtain ⟨δ, hδ_pos, hδ_sep⟩ := hex_δ
  let Φ : ℝ≥0 → Ω → ℝ := fun h ω ↦
    if h = 0 then 0 else
      (∏ i : Fin n,
        (1 - Real.exp (-∫ s in Set.Ioc (x i : ℝ) ((x i + h : ℝ≥0) : ℝ), Λ s ω)) / (h : ℝ)) *
      (∏ j : Fin (n - 1),
        Real.exp (-∫ s in Set.Ioc ((x ⟨j.1, by omega⟩ + h : ℝ≥0) : ℝ)
          (x ⟨j.1 + 1, by omega⟩ : ℝ), Λ s ω))
  have hΛ_slice_meas : ∀ ω, Measurable (fun s ↦ Λ s ω) := fun ω ↦
    hΛ_meas.comp (measurable_id.prodMk measurable_const)
  have hΦ_meas : ∀ h : ℝ≥0, AEStronglyMeasurable (Φ h) P := by
    intro h
    by_cases hh : h = 0
    · simp [Φ, hh, aestronglyMeasurable_const]
    · have hm : Measurable (Φ h) := by
        simp only [Φ, ite_eq_right hh]
        refine (Finset.measurable_prod Finset.univ fun _ _ ↦ ?_).mul
          (Finset.measurable_prod Finset.univ fun _ _ ↦ ?_)
        · exact (measurable_const.sub (Real.measurable_exp.comp (Measurable.neg
            (hΛ_meas.stronglyMeasurable.integral_prod_left.measurable)))).div measurable_const
        · exact Real.measurable_exp.comp (Measurable.neg
            (hΛ_meas.stronglyMeasurable.integral_prod_left.measurable))
      exact hm.aestronglyMeasurable
  have hΦ_bound : ∀ᶠ h : ℝ≥0 in 𝓝[>] 0, ∀ᵐ ω ∂P, ‖Φ h ω‖ ≤ M ^ n := by
    filter_upwards [eventually_mem_nhdsWithin] with h (hh_pos : (0 : ℝ≥0) < h)
    refine ae_of_all _ fun ω ↦ ?_
    have hh_ne : h ≠ 0 := hh_pos.ne'
    have hh_real : (0 : ℝ) < (h : ℝ) := NNReal.coe_pos.mpr hh_pos
    dsimp only [Φ]
    rw [ite_eq_right hh_ne]
    have hterm_nn : ∀ i : Fin n,
        0 ≤ (1 - Real.exp (-∫ s in Set.Ioc (x i : ℝ) ((x i + h : ℝ≥0) : ℝ), Λ s ω)) / (h : ℝ) := by
      intro i
      refine div_nonneg ?_ hh_real.le
      rw [sub_nonneg, Real.exp_le_one_iff, neg_nonpos]
      exact setIntegral_nonneg measurableSet_Ioc fun s _ ↦ hΛ_nonneg s ω
    have hterm_le : ∀ i : Fin n,
        (1 - Real.exp (-∫ s in Set.Ioc (x i : ℝ) ((x i + h : ℝ≥0) : ℝ), Λ s ω)) / (h : ℝ) ≤ M := by
      intro i
      have hint_i : IntegrableOn (fun s ↦ Λ s ω)
          (Set.Ioc (x i : ℝ) ((x i + h : ℝ≥0) : ℝ)) volume := by
        refine (integrableOn_const (C := M) (by simp)).mono'
          (hΛ_slice_meas ω).aestronglyMeasurable (ae_of_all _ fun s ↦ ?_)
        rw [Real.norm_of_nonneg (hΛ_nonneg s ω)]
        exact hΛ_le s ω
      have h1 : 1 - Real.exp (-∫ s in Set.Ioc (x i : ℝ) ((x i + h : ℝ≥0) : ℝ), Λ s ω) ≤
          ∫ s in Set.Ioc (x i : ℝ) ((x i + h : ℝ≥0) : ℝ), Λ s ω := by
        linarith [Real.add_one_le_exp (-∫ s in Set.Ioc (x i : ℝ) ((x i + h : ℝ≥0) : ℝ), Λ s ω)]
      have h2 : ∫ s in Set.Ioc (x i : ℝ) ((x i + h : ℝ≥0) : ℝ), Λ s ω ≤ M * (h : ℝ) := by
        calc ∫ s in Set.Ioc (x i : ℝ) ((x i + h : ℝ≥0) : ℝ), Λ s ω
            ≤ ∫ _ in Set.Ioc (x i : ℝ) ((x i + h : ℝ≥0) : ℝ), M :=
              setIntegral_mono_on hint_i (integrableOn_const (by simp)) measurableSet_Ioc
                fun s _ ↦ hΛ_le s ω
          _ = M * (h : ℝ) := by
              rw [setIntegral_const, Measure.real, Real.volume_Ioc, NNReal.coe_add,
                add_sub_cancel_left, ENNReal.toReal_ofReal hh_real.le, smul_eq_mul, mul_comm]
      exact (div_le_iff₀ hh_real).mpr (h1.trans h2)
    have hp1_nn : 0 ≤ ∏ i : Fin n,
        (1 - Real.exp (-∫ s in Set.Ioc (x i : ℝ) ((x i + h : ℝ≥0) : ℝ), Λ s ω)) / (h : ℝ) :=
      Finset.prod_nonneg fun i _ ↦ hterm_nn i
    have hp2_nn : 0 ≤ ∏ j : Fin (n - 1),
        Real.exp (-∫ s in Set.Ioc ((x ⟨j.1, by omega⟩ + h : ℝ≥0) : ℝ)
          (x ⟨j.1 + 1, by omega⟩ : ℝ), Λ s ω) :=
      Finset.prod_nonneg fun _ _ ↦ (Real.exp_pos _).le
    rw [Real.norm_of_nonneg (mul_nonneg hp1_nn hp2_nn)]
    have hp1_le : ∏ i : Fin n,
        (1 - Real.exp (-∫ s in Set.Ioc (x i : ℝ) ((x i + h : ℝ≥0) : ℝ), Λ s ω)) / (h : ℝ) ≤
        M ^ n := by
      simpa using finset_prod_le_const_pow (Finset.univ : Finset (Fin n)) hM
        (fun i _ ↦ hterm_nn i) (fun i _ ↦ hterm_le i)
    have hp2_le : ∏ j : Fin (n - 1),
        Real.exp (-∫ s in Set.Ioc ((x ⟨j.1, by omega⟩ + h : ℝ≥0) : ℝ)
          (x ⟨j.1 + 1, by omega⟩ : ℝ), Λ s ω) ≤ 1 :=
      finset_prod_le_one' Finset.univ (fun _ _ ↦ (Real.exp_pos _).le) fun _ _ ↦ by
        rw [Real.exp_le_one_iff, neg_nonpos]
        exact setIntegral_nonneg measurableSet_Ioc fun s _ ↦ hΛ_nonneg s ω
    calc _ ≤ M ^ n * 1 := mul_le_mul hp1_le hp2_le hp2_nn (pow_nonneg hM n)
      _ = M ^ n := mul_one _
  have hrc_all : ∀ᵐ ω ∂P, ∀ i : Fin n,
      ContinuousWithinAt (fun s ↦ Λ s ω) (Set.Ici (x i : ℝ)) (x i : ℝ) :=
    ae_all_iff.mpr hΛ_rc
  have hΦ_lim : ∀ᵐ ω ∂P, Tendsto (fun h : ℝ≥0 ↦ Φ h ω) (𝓝[>] 0)
      (𝓝 ((∏ i : Fin n, Λ (x i : ℝ) ω) *
        (∏ j : Fin (n - 1),
          Real.exp (-∫ s in Set.Ioc (x ⟨j.1, by omega⟩ : ℝ) (x ⟨j.1 + 1, by omega⟩ : ℝ),
            Λ s ω)))) := by
    filter_upwards [hrc_all] with ω hrc_ω
    have hp1_lim : Tendsto (fun h : ℝ≥0 ↦ ∏ i ∈ (Finset.univ : Finset (Fin n)),
        (1 - Real.exp (-∫ s in Set.Ioc (x i : ℝ) ((x i + h : ℝ≥0) : ℝ), Λ s ω)) / (h : ℝ))
        (𝓝[>] 0) (𝓝 (∏ i ∈ (Finset.univ : Finset (Fin n)), Λ (x i : ℝ) ω)) := by
      refine tendsto_finset_prod_nhds Finset.univ fun i _ ↦ ?_
      let m_fn : ℝ≥0 → ℝ := fun h ↦ ∫ s in Set.Ioc (x i : ℝ) ((x i + h : ℝ≥0) : ℝ), Λ s ω
      have hm_div : Tendsto (fun h : ℝ≥0 ↦ m_fn h / (h : ℝ)) (𝓝[>] 0) (𝓝 (Λ (x i : ℝ) ω)) :=
        tendsto_setIntegral_Ioc_div_nhdsGT (hΛ_slice_meas ω) hM (fun s ↦ hΛ_nonneg s ω)
          (fun s ↦ hΛ_le s ω) (x i) (hrc_ω i)
      have hm_zero : Tendsto m_fn (𝓝[>] 0) (𝓝 0) := by
        have hmul : Tendsto (fun h : ℝ≥0 ↦ (m_fn h / (h : ℝ)) * (h : ℝ)) (𝓝[>] 0)
            (𝓝 (Λ (x i : ℝ) ω * 0)) :=
          hm_div.mul (NNReal.continuous_coe.continuousWithinAt.tendsto.mono_left
            (nhdsWithin_mono 0 fun _ hy ↦ hy))
        rw [mul_zero] at hmul
        refine hmul.congr' ?_
        filter_upwards [eventually_mem_nhdsWithin] with h (hh : (0 : ℝ≥0) < h)
        exact div_mul_cancel₀ _ (NNReal.coe_pos.mpr hh).ne'
      have hlow : Tendsto (fun h : ℝ≥0 ↦ (m_fn h / (h : ℝ)) * Real.exp (-m_fn h)) (𝓝[>] 0)
          (𝓝 (Λ (x i : ℝ) ω * Real.exp (-0))) :=
        hm_div.mul (Real.continuous_exp.continuousAt.tendsto.comp hm_zero.neg)
      rw [neg_zero, Real.exp_zero, mul_one] at hlow
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hm_div ?_ ?_
      · filter_upwards [eventually_mem_nhdsWithin] with h (hh : (0 : ℝ≥0) < h)
        have hh_real : (0 : ℝ) < (h : ℝ) := NNReal.coe_pos.mpr hh
        rw [div_mul_eq_mul_div]
        refine div_le_div_of_nonneg_right ?_ hh_real.le
        have h1 := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (m_fn h))
          (Real.exp_pos (-m_fn h)).le
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at h1
        linarith
      · filter_upwards [eventually_mem_nhdsWithin] with h (hh : (0 : ℝ≥0) < h)
        refine div_le_div_of_nonneg_right ?_ (NNReal.coe_pos.mpr hh).le
        linarith [Real.add_one_le_exp (-m_fn h)]
    have hp2_lim : Tendsto (fun h : ℝ≥0 ↦ ∏ j ∈ (Finset.univ : Finset (Fin (n - 1))),
        Real.exp (-∫ s in Set.Ioc ((x ⟨j.1, by omega⟩ + h : ℝ≥0) : ℝ)
          (x ⟨j.1 + 1, by omega⟩ : ℝ), Λ s ω))
        (𝓝[>] 0)
        (𝓝 (∏ j ∈ (Finset.univ : Finset (Fin (n - 1))),
          Real.exp (-∫ s in Set.Ioc (x ⟨j.1, by omega⟩ : ℝ)
            (x ⟨j.1 + 1, by omega⟩ : ℝ), Λ s ω))) := by
      refine tendsto_finset_prod_nhds Finset.univ fun j _ ↦ ?_
      refine Real.continuous_exp.continuousAt.tendsto.comp (Tendsto.neg ?_)
      have hev_lt : ∀ᶠ h : ℝ≥0 in 𝓝[>] 0, h < δ :=
        eventually_nhdsWithin_of_eventually_nhds (Iio_mem_nhds hδ_pos)
      have hhead : Tendsto
          (fun h : ℝ≥0 ↦ ∫ s in Set.Ioc (x ⟨j.1, by omega⟩ : ℝ)
            ((x ⟨j.1, by omega⟩ + h : ℝ≥0) : ℝ), Λ s ω) (𝓝[>] 0) (𝓝 0) := by
        have h1 := tendsto_setIntegral_Ioc_div_nhdsGT (hΛ_slice_meas ω) hM
          (fun s ↦ hΛ_nonneg s ω) (fun s ↦ hΛ_le s ω) (x ⟨j.1, by omega⟩)
          (hrc_ω ⟨j.1, by omega⟩)
        have h2 := h1.mul (NNReal.continuous_coe.continuousWithinAt.tendsto.mono_left
          (nhdsWithin_mono 0 fun _ hy ↦ hy))
        rw [NNReal.coe_zero, mul_zero] at h2
        refine h2.congr' ?_
        filter_upwards [eventually_mem_nhdsWithin] with h (hh : (0 : ℝ≥0) < h)
        exact div_mul_cancel₀ _ (NNReal.coe_pos.mpr hh).ne'
      have hsub := tendsto_const_nhds (x := ∫ s in Set.Ioc (x ⟨j.1, by omega⟩ : ℝ)
        (x ⟨j.1 + 1, by omega⟩ : ℝ), Λ s ω).sub hhead
      rw [sub_zero] at hsub
      refine hsub.congr' ?_
      filter_upwards [eventually_mem_nhdsWithin, hev_lt] with h (_ : 0 < h) hh_δ
      have hle_j : (x ⟨j.1, by omega⟩ + h : ℝ≥0) ≤ x ⟨j.1 + 1, by omega⟩ :=
        (add_le_add le_rfl hh_δ.le).trans (hδ_sep j)
      have hunion : Set.Ioc (x ⟨j.1, by omega⟩ : ℝ) (x ⟨j.1 + 1, by omega⟩ : ℝ) =
          Set.Ioc (x ⟨j.1, by omega⟩ : ℝ) ((x ⟨j.1, by omega⟩ + h : ℝ≥0) : ℝ) ∪
          Set.Ioc ((x ⟨j.1, by omega⟩ + h : ℝ≥0) : ℝ) (x ⟨j.1 + 1, by omega⟩ : ℝ) :=
        (Set.Ioc_union_Ioc_eq_Ioc (by simp) (by exact_mod_cast hle_j)).symm
      have hdisj : Disjoint
          (Set.Ioc (x ⟨j.1, by omega⟩ : ℝ) ((x ⟨j.1, by omega⟩ + h : ℝ≥0) : ℝ))
          (Set.Ioc ((x ⟨j.1, by omega⟩ + h : ℝ≥0) : ℝ) (x ⟨j.1 + 1, by omega⟩ : ℝ)) :=
        Set.Ioc_disjoint_Ioc_of_le le_rfl
      have hint1 : IntegrableOn (fun s ↦ Λ s ω)
          (Set.Ioc (x ⟨j.1, by omega⟩ : ℝ) ((x ⟨j.1, by omega⟩ + h : ℝ≥0) : ℝ)) volume :=
        (integrableOn_const (C := M) (by simp)).mono' (hΛ_slice_meas ω).aestronglyMeasurable
          (ae_of_all _ fun s ↦ by rw [Real.norm_of_nonneg (hΛ_nonneg s ω)]; exact hΛ_le s ω)
      have hint2 : IntegrableOn (fun s ↦ Λ s ω)
          (Set.Ioc ((x ⟨j.1, by omega⟩ + h : ℝ≥0) : ℝ) (x ⟨j.1 + 1, by omega⟩ : ℝ)) volume :=
        (integrableOn_const (C := M) (by simp)).mono' (hΛ_slice_meas ω).aestronglyMeasurable
          (ae_of_all _ fun s ↦ by rw [Real.norm_of_nonneg (hΛ_nonneg s ω)]; exact hΛ_le s ω)
      rw [hunion, setIntegral_union hdisj measurableSet_Ioc hint1 hint2]
      ring
    refine (hp1_lim.mul hp2_lim).congr' ?_
    filter_upwards [eventually_mem_nhdsWithin] with h (hh : (0 : ℝ≥0) < h)
    simp [Φ, hh.ne']
  have hdct := tendsto_integral_filter_of_dominated_convergence (fun _ ↦ M ^ n)
    (Eventually.of_forall hΦ_meas) hΦ_bound (integrable_const _) hΦ_lim
  refine hdct.congr' ?_
  have hev_lt : ∀ᶠ h : ℝ≥0 in 𝓝[>] 0, h < δ :=
    eventually_nhdsWithin_of_eventually_nhds (Iio_mem_nhds hδ_pos)
  filter_upwards [eventually_mem_nhdsWithin, hev_lt] with h (hh_pos : (0 : ℝ≥0) < h) hh_δ
  have hsep : ∀ j : Fin (n - 1), x ⟨j.1, by omega⟩ + h ≤ x ⟨j.1 + 1, by omega⟩ := fun j ↦
    (add_le_add le_rfl hh_δ.le).trans (hδ_sep j)
  rw [cox_measureReal_consecutiveIntervalEvent hΛ_meas hM hΛ_nonneg hΛ_le hCox hsep,
    ← integral_div]
  refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
  dsimp only [Φ]
  rw [ite_eq_right hh_pos.ne', Finset.prod_div_distrib, Finset.prod_const, Finset.card_fin,
    div_mul_eq_mul_div]

end CoxProductDensity

end Papers.arxiv_2409_18362

end

end
