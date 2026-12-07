module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joshua Brakensiek, Venkatesan Guruswami,
   "Redundancy Is All You Need (for CSP Sparsification)", arXiv:2411.03451 (v2),
   https://arxiv.org/abs/2411.03451. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2411_03451.Defs
public import PaperLib.Probability.Concentration.MultiplicativeChernoff

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Probability.Distributions.Bernoulli.Basic

/-!
# Chernoff Bounds and Warmup Code/CSP Sparsifier

Formalization of §2.4 (Chernoff bounds) and §3 (Warmup: a simple sparsifier) of `arXiv:2411.03451v2`
(*Redundancy Is All You Need (for CSP Sparsification)* by Joshua Brakensiek and Venkatesan
Guruswami), proved under standard Lean axioms.

## Main results

- `chernoff_lower_tail`, `chernoff_upper_tail`, `chernoff_bernoulli_bounds` (§2.4, Theorem 2.11):
  multiplicative lower- and upper-tail Chernoff bounds for mutually independent Bernoulli random
  variables.
- `chernoff_card_subsample_gt_half`, `chernoff_card_subsample_gt_half_const` (§2.4, Lemma 2.12):
  tail bound `Pr[|S| > m / 2] ≤ exp(-m / 30)` for independent subsampling with inclusion
  probabilities `≤ 1 / 3`.
- `chernoff_hamming_subsample` (§2.4, Lemma 2.13): concentration of
  `p⁻¹ * Ham(c|_{S_p}) + Ham(c|_T)` around `Ham(c)` within `[1 - ε, 1 + ε]` with failure
  probability `< 2 * exp(-ε^2 * Ham(c) * p / 3)`.
- `card_codeSupp_codeLe_le` (§3, Lemma 3.3): `|supp(C_{≤ d})| ≤ d * NRD(C)` via minimal hitting
  sets.
- `isCodeSparsifier_lift_split`: reusable 1-step subsampling weight-composition lemma lifting an
  `ε'`-sparsifier on `S` and an `ε₀`-balanced partition `(I, S)` to an `ε`-sparsifier.
- `sprCode_le_warmup`, `sprCode_warmup_bound`, `sprCSP_warmup_bound` (§3, Theorem 3.1 & Remark):
  `SPR(C, ε) ≤ 36 * NRD(C) * log_2(4|C|) * log_2^3(2m) / ε^2` and the CSP sparsity corollary.
-/

public section

namespace Papers.arxiv_2411_03451

open Finset MeasureTheory ProbabilityTheory Real
open scoped BigOperators ENNReal ProbabilityTheory unitInterval

/-! ### Section 1: Chernoff Bounds (§2.4) -/

section ChernoffBounds

private lemma ae_mem_Icc_of_hasLaw_bernoulli {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    {X : Ω → ℝ} {p : unitInterval} (hX : HasLaw X Ber((1 : ℝ), 0, p) μ) :
    ∀ᵐ ω ∂μ, X ω ∈ Set.Icc (0 : ℝ) 1 := by
  have hm : Measurable (fun x : ℝ ↦ x ∈ Set.Icc (0 : ℝ) 1) :=
    measurableSet_setOfPred.mp isClosed_Icc.measurableSet
  rw [hX.ae_iff hm, ae_iff]
  exact bernoulliMeasure_apply_of_notMem_of_notMem p isClosed_Icc.measurableSet.compl
    (by simp) (by simp)

/-- Lower-tail multiplicative Chernoff bound for mutually independent Bernoulli(`p`) random
variables `X : ι → Ω → ℝ` on a finite index type `ι` (`Theorem 2.11`, lower tail). -/
theorem chernoff_lower_tail {Ω ι : Type*} [Fintype ι] {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} {X : ι → Ω → ℝ} {p : unitInterval} {δ : ℝ}
    (h_indep : iIndepFun X μ) (h_law : ∀ i, HasLaw (X i) Ber((1 : ℝ), 0, p) μ)
    (hδ : 0 < δ) :
    μ.real {ω | ∑ i : ι, X i ω < (1 - δ) * (p : ℝ) * (Fintype.card ι : ℝ)} ≤
      Real.exp (-δ ^ 2 * (Fintype.card ι : ℝ) * (p : ℝ) / 2) := by
  have : IsProbabilityMeasure μ := h_indep.isProbabilityMeasure
  have hX : ∀ i ∈ (Finset.univ : Finset ι), AEMeasurable (X i) μ := fun i _ ↦ (h_law i).aemeasurable
  have h01 : ∀ i ∈ (Finset.univ : Finset ι), ∀ᵐ ω ∂μ, X i ω ∈ Set.Icc (0 : ℝ) 1 := fun i _ ↦
    ae_mem_Icc_of_hasLaw_bernoulli (h_law i)
  have hsum_int : (∑ i ∈ (Finset.univ : Finset ι), μ[X i]) = (p : ℝ) * (Fintype.card ι : ℝ) := by
    have hcoord : ∀ i : ι, μ[X i] = (p : ℝ) := fun i ↦
      TauCeti.Probability.integral_of_hasLaw_bernoulliMeasure (h_law i)
    simp [hcoord, mul_comm]
  have hmono : μ.real {ω | ∑ i : ι, X i ω < (1 - δ) * (p : ℝ) * (Fintype.card ι : ℝ)} ≤
      μ.real {ω | ∑ i ∈ Finset.univ, X i ω ≤ (1 - δ) * ((p : ℝ) * (Fintype.card ι : ℝ))} :=
    measureReal_mono fun ω hω ↦ by simp only [Set.mem_ofPred_eq] at hω ⊢; linarith
  have hbound := h_indep.measureReal_sum_le_one_sub_mul_le_exp hX h01 hδ.le
  rw [hsum_int] at hbound
  refine hmono.trans (hbound.trans (Real.exp_le_exp.mpr ?_))
  have halg : -(p : ℝ) * (Fintype.card ι : ℝ) * δ ^ 2 / 2 =
      -δ ^ 2 * (Fintype.card ι : ℝ) * (p : ℝ) / 2 := by ring
  linarith

/-- Upper-tail multiplicative Chernoff bound for mutually independent Bernoulli(`p`) random
variables `X : ι → Ω → ℝ` on a finite index type `ι` (`Theorem 2.11`, upper tail). -/
theorem chernoff_upper_tail {Ω ι : Type*} [Fintype ι] {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} {X : ι → Ω → ℝ} {p : unitInterval} {δ : ℝ}
    (h_indep : iIndepFun X μ) (h_law : ∀ i, HasLaw (X i) Ber((1 : ℝ), 0, p) μ)
    (hδ : 0 < δ) :
    μ.real {ω | (1 + δ) * (p : ℝ) * (Fintype.card ι : ℝ) < ∑ i : ι, X i ω} ≤
      Real.exp (-δ ^ 2 * (Fintype.card ι : ℝ) * (p : ℝ) / (2 + δ)) := by
  have : IsProbabilityMeasure μ := h_indep.isProbabilityMeasure
  have hX : ∀ i ∈ (Finset.univ : Finset ι), AEMeasurable (X i) μ := fun i _ ↦ (h_law i).aemeasurable
  have h01 : ∀ i ∈ (Finset.univ : Finset ι), ∀ᵐ ω ∂μ, X i ω ∈ Set.Icc (0 : ℝ) 1 := fun i _ ↦
    ae_mem_Icc_of_hasLaw_bernoulli (h_law i)
  have hsum_int : (∑ i ∈ (Finset.univ : Finset ι), μ[X i]) = (p : ℝ) * (Fintype.card ι : ℝ) := by
    have hcoord : ∀ i : ι, μ[X i] = (p : ℝ) := fun i ↦
      TauCeti.Probability.integral_of_hasLaw_bernoulliMeasure (h_law i)
    simp [hcoord, mul_comm]
  have hmono : μ.real {ω | (1 + δ) * (p : ℝ) * (Fintype.card ι : ℝ) < ∑ i : ι, X i ω} ≤
      μ.real {ω | (1 + δ) * ((p : ℝ) * (Fintype.card ι : ℝ)) ≤ ∑ i ∈ Finset.univ, X i ω} :=
    measureReal_mono fun ω hω ↦ by simp only [Set.mem_ofPred_eq] at hω ⊢; linarith
  have hbound := h_indep.measureReal_sum_ge_one_add_mul_le_exp hX h01 hδ.le
  rw [hsum_int] at hbound
  refine hmono.trans (hbound.trans (Real.exp_le_exp.mpr ?_))
  set m : ℝ := (p : ℝ) * (Fintype.card ι : ℝ)
  have hm : 0 ≤ m := mul_nonneg (unitInterval.nonneg p) (Nat.cast_nonneg _)
  have hdiv : m * δ ^ 2 / (2 + δ) ≤ m * δ ^ 2 / (2 + 2 * δ / 3) :=
    div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
  have halg1 : -m * δ ^ 2 / (2 + 2 * δ / 3) = -(m * δ ^ 2 / (2 + 2 * δ / 3)) := by ring
  have halg2 : -δ ^ 2 * (Fintype.card ι : ℝ) * (p : ℝ) / (2 + δ) =
      -(m * δ ^ 2 / (2 + δ)) := by simp only [m]; ring
  linarith

/-- Combined multiplicative Chernoff lower- and upper-tail bounds for mutually independent
Bernoulli(`p`) random variables (`Theorem 2.11`). -/
theorem chernoff_bernoulli_bounds {Ω ι : Type*} [Fintype ι] {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} {X : ι → Ω → ℝ} {p : unitInterval} {δ : ℝ}
    (h_indep : iIndepFun X μ) (h_law : ∀ i, HasLaw (X i) Ber((1 : ℝ), 0, p) μ)
    (hδ : 0 < δ) :
    μ.real {ω | ∑ i : ι, X i ω < (1 - δ) * (p : ℝ) * (Fintype.card ι : ℝ)} ≤
        Real.exp (-δ ^ 2 * (Fintype.card ι : ℝ) * (p : ℝ) / 2) ∧
      μ.real {ω | (1 + δ) * (p : ℝ) * (Fintype.card ι : ℝ) < ∑ i : ι, X i ω} ≤
        Real.exp (-δ ^ 2 * (Fintype.card ι : ℝ) * (p : ℝ) / (2 + δ)) :=
  ⟨chernoff_lower_tail h_indep h_law hδ, chernoff_upper_tail h_indep h_law hδ⟩

/-- Probability-`1/3` point in `unitInterval`. -/
@[expose] noncomputable def oneThirdUnit : unitInterval := ⟨1 / 3, by constructor <;> norm_num⟩

@[simp] theorem coe_oneThirdUnit : (oneThirdUnit : ℝ) = 1 / 3 := rfl

/-- Bernoulli product space for independent coordinate inclusion on `ι` with probabilities `p`. -/
@[expose] noncomputable def coordBernoulliMeasure (ι : Type*) [Fintype ι] (p : ι → unitInterval) :
    Measure (ι → Bool) :=
  Measure.pi fun i ↦ Ber(true, false, p i)

instance (ι : Type*) [Fintype ι] (p : ι → unitInterval) :
    IsProbabilityMeasure (coordBernoulliMeasure ι p) := by
  dsimp only [coordBernoulliMeasure]; infer_instance

/-- Subset `{i | ω i = true}` sampled by indicator vector `ω : ι → Bool`. -/
@[expose] def sampledSubset {ι : Type*} [Fintype ι] (ω : ι → Bool) : Finset ι :=
  Finset.univ.filter fun i ↦ ω i = true

@[simp] theorem mem_sampledSubset {ι : Type*} [Fintype ι] {ω : ι → Bool} {i : ι} :
    i ∈ sampledSubset ω ↔ ω i = true := by
  simp [sampledSubset]

private lemma card_sampledSubset_eq_sum {ι : Type*} [Fintype ι] (ω : ι → Bool) :
    (#(sampledSubset ω) : ℝ) = ∑ i : ι, if ω i then (1 : ℝ) else 0 := by
  rw [sampledSubset, sum_boole]

private lemma hasLaw_boolToReal_bernoulli (p : unitInterval) :
    HasLaw (fun b : Bool ↦ if b then (1 : ℝ) else 0) Ber((1 : ℝ), 0, p) Ber(true, false, p) :=
  ⟨Measurable.of_discrete.aemeasurable, by simp⟩

private lemma iIndepFun_boolToReal_coordBernoulli {ι : Type*} [Fintype ι]
    (p : ι → unitInterval) :
    iIndepFun (fun (i : ι) (ω : ι → Bool) ↦ if ω i then (1 : ℝ) else 0)
      (coordBernoulliMeasure ι p) := by
  have hi : iIndepFun (fun (i : ι) (ω : ι → Bool) ↦ ω i) (coordBernoulliMeasure ι p) :=
    iIndepFun_pi fun _ ↦ aemeasurable_id
  simpa [Function.comp_def] using
    hi.comp (fun _ (b : Bool) ↦ if b then (1 : ℝ) else 0) (fun _ ↦ Measurable.of_discrete)

private lemma hasLaw_boolToReal_eval {ι : Type*} [Fintype ι] (p : ι → unitInterval) (i : ι) :
    HasLaw (fun ω : ι → Bool ↦ if ω i then (1 : ℝ) else 0) Ber((1 : ℝ), 0, p i)
      (coordBernoulliMeasure ι p) :=
  (hasLaw_boolToReal_bernoulli (p i)).comp
    ((measurePreserving_eval (fun j ↦ Ber(true, false, p j)) i).hasLaw)

private lemma coordBernoulli_singleton_measure {ι : Type*} [Fintype ι]
    (p : ι → unitInterval) (ω : ι → Bool) :
    (coordBernoulliMeasure ι p) {ω} = ∏ i : ι, (Ber(true, false, p i)) {ω i} := by
  classical
  have hpi : ({ω} : Set (ι → Bool)) = Set.univ.pi fun i ↦ {ω i} := by ext x; simp [funext_iff]
  rw [hpi, coordBernoulliMeasure, Measure.pi_pi]

private lemma coordBernoulli_real_eq_sum {m : ℕ}
    (p : Fin m → unitInterval) (S : Finset (Fin m → Bool)) :
    (coordBernoulliMeasure (Fin m) p).real (↑S : Set (Fin m → Bool)) =
      ∑ ω : Fin m → Bool, if ω ∈ S then ∏ i : Fin m, (Ber(true, false, p i)).real {ω i} else 0 := by
  have hA : (↑S : Set (Fin m → Bool)) = ⋃ ω ∈ S, ({ω} : Set (Fin m → Bool)) := by ext x; simp
  have hdisj : (↑S : Set (Fin m → Bool)).PairwiseDisjoint
      (fun ω : Fin m → Bool ↦ ({ω} : Set (Fin m → Bool))) :=
    fun _ _ _ _ hne ↦ Set.disjoint_singleton.mpr hne
  rw [hA, measureReal_biUnion_finset hdisj (fun _ _ ↦ measurableSet_singleton _),
    ← Finset.sum_filter]
  refine Finset.sum_congr (by ext ω; simp) fun ω _ ↦ ?_
  rw [measureReal_def, coordBernoulli_singleton_measure, ENNReal.toReal_prod]; rfl

private lemma bool_bernoulli_prob_eq (p : unitInterval) (b : Bool) :
    (Ber(true, false, p)).real {b} = if b then (p : ℝ) else 1 - (p : ℝ) := by
  cases b
  · exact bernoulliMeasure_real_apply_of_notMem_of_mem p
      (measurableSet_singleton false) (by simp) rfl
  · exact bernoulliMeasure_real_apply_of_mem_of_notMem p
      (measurableSet_singleton true) rfl (by simp)

private lemma coordBernoulli_single_coord_mono {m : ℕ}
    (p q : Fin m → unitInterval) (j : Fin m) (hpq : (p j : ℝ) ≤ q j)
    (hother : ∀ i ≠ j, p i = q i) (t : ℝ) :
    (coordBernoulliMeasure (Fin m) p).real {ω | t < (#(sampledSubset ω) : ℝ)} ≤
      (coordBernoulliMeasure (Fin m) q).real {ω | t < (#(sampledSubset ω) : ℝ)} := by
  classical
  let S : Finset (Fin m → Bool) := Finset.univ.filter fun ω ↦ t < (#(sampledSubset ω) : ℝ)
  have hS : {ω : Fin m → Bool | t < (#(sampledSubset ω) : ℝ)} = (↑S : Set (Fin m → Bool)) := by
    ext ω; simp [S]
  rw [hS, coordBernoulli_real_eq_sum, coordBernoulli_real_eq_sum]
  let rest : (Fin m → Bool) → ℝ := fun ω ↦
    ∏ i ∈ Finset.univ.erase j, (Ber(true, false, p i)).real {ω i}
  have hrest_eq : ∀ ω : Fin m → Bool,
      ∏ i ∈ Finset.univ.erase j, (Ber(true, false, q i)).real {ω i} = rest ω := fun ω ↦
    Finset.prod_congr rfl fun i hi ↦ by rw [hother i (Finset.ne_of_mem_erase hi)]
  have hrest_nn : ∀ ω : Fin m → Bool, 0 ≤ rest ω := fun ω ↦
    Finset.prod_nonneg fun i _ ↦ measureReal_nonneg
  let e : (Fin m → Bool) ≃ Bool × ({i : Fin m // i ≠ j} → Bool) :=
    { toFun := fun ω ↦ (ω j, fun i ↦ ω i.1)
      invFun := fun ⟨b, ω'⟩ i ↦ if h : i = j then b else ω' ⟨i, h⟩
      left_inv := fun ω ↦ funext fun i ↦ by dsimp only; split_ifs with h <;> [rw [h]; rfl]
      right_inv := fun ⟨b, ω'⟩ ↦ by ext i <;> [simp; simp [i.2]] }
  have hsplit : ∀ (r : Fin m → unitInterval),
      (∑ ω : Fin m → Bool, if ω ∈ S then
        ∏ i : Fin m, (Ber(true, false, r i)).real {ω i} else 0) =
      ∑ ω' : {i : Fin m // i ≠ j} → Bool,
        let ωT : Fin m → Bool := fun i ↦ if h : i = j then true else ω' ⟨i, h⟩
        let ωF : Fin m → Bool := fun i ↦ if h : i = j then false else ω' ⟨i, h⟩
        (if t < (#(sampledSubset ωT) : ℝ) then
          (r j : ℝ) * ∏ i ∈ Finset.univ.erase j, (Ber(true, false, r i)).real {ωT i} else 0) +
        (if t < (#(sampledSubset ωF) : ℝ) then
          (1 - (r j : ℝ)) * ∏ i ∈ Finset.univ.erase j, (Ber(true, false, r i)).real {ωF i}
        else 0) := by
    intro r
    have h1 : (∑ ω : Fin m → Bool, if ω ∈ S then
          ∏ i : Fin m, (Ber(true, false, r i)).real {ω i} else 0) =
        ∑ x : Bool × ({i : Fin m // i ≠ j} → Bool),
          if t < (#(sampledSubset (e.symm x)) : ℝ) then
            ∏ i : Fin m, (Ber(true, false, r i)).real {e.symm x i} else 0 :=
      Fintype.sum_equiv e _ _ fun ω ↦ by
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, e.symm_apply_apply]
    rw [h1, Fintype.sum_prod_type, Fintype.sum_bool, Finset.sum_add_distrib]
    refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun ω' _ ↦ ?_)
      (Finset.sum_congr rfl fun ω' _ ↦ ?_)
    · change (if t < (#(sampledSubset (fun i ↦ if h : i = j then true else ω' ⟨i, h⟩)) : ℝ)
        then ∏ i : Fin m, (Ber(true, false, r i)).real
          {(fun i ↦ if h : i = j then true else ω' ⟨i, h⟩) i} else 0) = _
      split_ifs <;> [rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]; rfl]
      simp [bool_bernoulli_prob_eq]
    · change (if t < (#(sampledSubset (fun i ↦ if h : i = j then false else ω' ⟨i, h⟩)) : ℝ)
        then ∏ i : Fin m, (Ber(true, false, r i)).real
          {(fun i ↦ if h : i = j then false else ω' ⟨i, h⟩) i} else 0) = _
      split_ifs <;> [rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]; rfl]
      simp [bool_bernoulli_prob_eq]
  rw [hsplit p, hsplit q]
  refine Finset.sum_le_sum fun ω' _ ↦ ?_
  dsimp only
  set ωT : Fin m → Bool := fun i ↦ if h : i = j then true else ω' ⟨i, h⟩
  set ωF : Fin m → Bool := fun i ↦ if h : i = j then false else ω' ⟨i, h⟩
  have hsub_le : sampledSubset ωF ⊆ sampledSubset ωT := fun i hi ↦ by
    rw [mem_sampledSubset] at hi ⊢
    by_cases h : i = j <;> [simp [ωF, h] at hi; simpa [ωF, ωT, h] using hi]
  have hcard_le : (#(sampledSubset ωF) : ℝ) ≤ (#(sampledSubset ωT) : ℝ) :=
    Nat.cast_le.mpr (Finset.card_le_card hsub_le)
  have hrest_TF : rest ωT = rest ωF := Finset.prod_congr rfl fun i hi ↦ by
    simp [ωT, ωF, Finset.ne_of_mem_erase hi]
  have hlhs_eq : (if t < (#(sampledSubset ωT) : ℝ) then
        (p j : ℝ) * ∏ i ∈ Finset.univ.erase j, (Ber(true, false, p i)).real {ωT i} else 0) +
      (if t < (#(sampledSubset ωF) : ℝ) then
        (1 - (p j : ℝ)) * ∏ i ∈ Finset.univ.erase j, (Ber(true, false, p i)).real {ωF i}
      else 0) =
      (if t < (#(sampledSubset ωT) : ℝ) then (p j : ℝ) * rest ωF else 0) +
      (if t < (#(sampledSubset ωF) : ℝ) then (1 - (p j : ℝ)) * rest ωF else 0) := by
    rw [show (∏ i ∈ Finset.univ.erase j, (Ber(true, false, p i)).real {ωT i}) = rest ωT from rfl,
      show (∏ i ∈ Finset.univ.erase j, (Ber(true, false, p i)).real {ωF i}) = rest ωF from rfl,
      hrest_TF]
  have hrhs_eq : (if t < (#(sampledSubset ωT) : ℝ) then
        (q j : ℝ) * ∏ i ∈ Finset.univ.erase j, (Ber(true, false, q i)).real {ωT i} else 0) +
      (if t < (#(sampledSubset ωF) : ℝ) then
        (1 - (q j : ℝ)) * ∏ i ∈ Finset.univ.erase j, (Ber(true, false, q i)).real {ωF i}
      else 0) =
      (if t < (#(sampledSubset ωT) : ℝ) then (q j : ℝ) * rest ωF else 0) +
      (if t < (#(sampledSubset ωF) : ℝ) then (1 - (q j : ℝ)) * rest ωF else 0) := by
    rw [hrest_eq ωT, hrest_eq ωF, hrest_TF]
  rw [hlhs_eq, hrhs_eq]
  have hnn : 0 ≤ rest ωF := hrest_nn ωF
  by_cases hF : t < (#(sampledSubset ωF) : ℝ)
  · have hT : t < (#(sampledSubset ωT) : ℝ) := lt_of_lt_of_le hF hcard_le
    simp only [hT, hF, ↓reduceIte]; nlinarith
  · by_cases hT : t < (#(sampledSubset ωT) : ℝ)
    · simp only [hT, hF, ↓reduceIte, add_zero]; exact mul_le_mul_of_nonneg_right hpq hnn
    · simp [hT, hF]

/-- Coupling bound: given any injection `f : ι ↪ Fin m` with `(p i : ℝ) ≤ q (f i)` for all `i`,
the tail `Pr[t < |sampledSubset|]` under `coordBernoulliMeasure ι p` is at most that under
`coordBernoulliMeasure (Fin m) q`. This single lemma handles both coordinate permutation and
zero-padding from `S ⊆ [m]`. -/
private lemma coordBernoulli_card_gt_mono_inj {ι : Type*} [Fintype ι] {m : ℕ}
    (f : ι ↪ Fin m) (p : ι → unitInterval) (q : Fin m → unitInterval)
    (hpq : ∀ i, (p i : ℝ) ≤ q (f i)) (t : ℝ) :
    (coordBernoulliMeasure ι p).real {ω | t < (#(sampledSubset ω) : ℝ)} ≤
      (coordBernoulliMeasure (Fin m) q).real {ω | t < (#(sampledSubset ω) : ℝ)} := by
  classical
  let k := Fintype.card ι
  let e : ι ≃ Fin k := Fintype.equivFin ι
  let q_pad : Fin m → unitInterval := fun j ↦
    if h : ∃ i : ι, f i = j then p h.choose else 0
  let lift : (ι → Bool) → (Fin m → Bool) := fun ω j ↦
    if h : ∃ i : ι, f i = j then ω h.choose else false
  have hlift_apply : ∀ (ω : ι → Bool) (i : ι), lift ω (f i) = ω i := fun ω i ↦ by
    have h : ∃ i' : ι, f i' = f i := ⟨i, rfl⟩
    have hch : h.choose = i := f.injective h.choose_spec
    simp only [lift, h, ↓reduceDIte, hch]
  have hpad_apply : ∀ i : ι, q_pad (f i) = p i := fun i ↦ by
    have h : ∃ i' : ι, f i' = f i := ⟨i, rfl⟩
    have hch : h.choose = i := f.injective h.choose_spec
    simp only [q_pad, h, ↓reduceDIte, hch]
  have hcard_lift : ∀ ω : ι → Bool, #(sampledSubset (lift ω)) = #(sampledSubset ω) := fun ω ↦
    card_bij (fun j hj ↦ (by
      rw [mem_sampledSubset] at hj
      by_contra hnot
      simp [lift, hnot] at hj : ∃ i : ι, f i = j).choose)
      (fun j hj ↦ by
        rw [mem_sampledSubset] at hj ⊢
        have hex : ∃ i : ι, f i = j := by by_contra hnot; simp [lift, hnot] at hj
        simpa [lift, hex] using hj)
      (fun j₁ hj₁ j₂ hj₂ hEq ↦ by
        rw [mem_sampledSubset] at hj₁ hj₂
        have h1 : ∃ i : ι, f i = j₁ := by by_contra hnot; simp [lift, hnot] at hj₁
        have h2 : ∃ i : ι, f i = j₂ := by by_contra hnot; simp [lift, hnot] at hj₂
        calc j₁ = f h1.choose := h1.choose_spec.symm
          _ = f h2.choose := congrArg f hEq
          _ = j₂ := h2.choose_spec)
      (fun i hi ↦ ⟨f i, by rw [mem_sampledSubset] at hi ⊢; rw [hlift_apply, hi], by
        have h : ∃ i' : ι, f i' = f i := ⟨i, rfl⟩
        exact f.injective h.choose_spec⟩)
  have hmeas_lift : ∀ ω : ι → Bool,
      (coordBernoulliMeasure (Fin m) q_pad) {lift ω} = (coordBernoulliMeasure ι p) {ω} := by
    intro ω
    rw [coordBernoulli_singleton_measure, coordBernoulli_singleton_measure]
    let g : Fin m → ENNReal := fun j ↦ (Ber(true, false, q_pad j)) {lift ω j}
    have hsplit : (∏ j : Fin m, g j) =
        (∏ j ∈ Finset.univ.filter (fun j : Fin m ↦ ∃ i : ι, f i = j), g j) *
        (∏ j ∈ Finset.univ.filter (fun j : Fin m ↦ ¬ ∃ i : ι, f i = j), g j) :=
      (Finset.prod_filter_mul_prod_filter_not Finset.univ (fun j : Fin m ↦ ∃ i : ι, f i = j) g).symm
    have htail : (∏ j ∈ Finset.univ.filter (fun j : Fin m ↦ ¬ ∃ i : ι, f i = j), g j) = 1 :=
      Finset.prod_eq_one fun j hj ↦ by
        have hnot : ¬ ∃ i : ι, f i = j := (mem_filter.mp hj).2
        simp [g, q_pad, lift, hnot]
    have hhead : (∏ j ∈ Finset.univ.filter (fun j : Fin m ↦ ∃ i : ι, f i = j), g j) =
        ∏ i : ι, (Ber(true, false, p i)) {ω i} :=
      Finset.prod_bij (fun j hj ↦ (mem_filter.mp hj).2.choose) (fun _ _ ↦ mem_univ _)
        (fun j₁ hj₁ j₂ hj₂ hEq ↦
          ((mem_filter.mp hj₁).2.choose_spec.symm.trans (congrArg f hEq)).trans
            (mem_filter.mp hj₂).2.choose_spec)
        (fun i _ ↦ ⟨f i, mem_filter.mpr ⟨mem_univ _, ⟨i, rfl⟩⟩, by
          have h : ∃ i' : ι, f i' = f i := ⟨i, rfl⟩; exact f.injective h.choose_spec⟩)
        (fun j hj ↦ by
          have hex := (mem_filter.mp hj).2
          simp [g, q_pad, lift, hex])
    exact hsplit.trans (by rw [htail, mul_one, hhead])
  have hzero_nonlift : ∀ ω' : Fin m → Bool, (∀ ω : ι → Bool, lift ω ≠ ω') →
      (coordBernoulliMeasure (Fin m) q_pad) {ω'} = 0 := by
    intro ω' hnot
    have hex : ∃ j : Fin m, (¬ ∃ i : ι, f i = j) ∧ ω' j = true := by
      by_contra hall; push Not at hall
      apply hnot (fun i ↦ ω' (f i))
      ext j
      by_cases hj : ∃ i : ι, f i = j
      · simp [lift, hj, hj.choose_spec]
      · have hnt : ω' j ≠ true := hall j (not_exists.mp hj)
        simp [lift, hj, Bool.eq_false_iff.mpr hnt]
    obtain ⟨j₀, hj₀_not, hj₀_true⟩ := hex
    rw [coordBernoulli_singleton_measure]
    refine Finset.prod_eq_zero (mem_univ j₀) ?_
    simp [q_pad, hj₀_not, hj₀_true]
  let A₁ : Finset (ι → Bool) :=
    @Finset.univ (ι → Bool) (Fintype.ofFinite _) |>.filter fun ω ↦ t < (#(sampledSubset ω) : ℝ)
  let A₂ : Finset (Fin m → Bool) := Finset.univ.filter fun ω' ↦ t < (#(sampledSubset ω') : ℝ)
  have hA₁ : {ω : ι → Bool | t < (#(sampledSubset ω) : ℝ)} = ⋃ ω ∈ A₁, ({ω} : Set (ι → Bool)) := by
    ext ω; simp [A₁]
  have hA₂ : {ω' : Fin m → Bool | t < (#(sampledSubset ω') : ℝ)} =
      ⋃ ω' ∈ A₂, ({ω'} : Set (Fin m → Bool)) := by
    ext ω'; simp [A₂]
  have hdisj₁ : (↑A₁ : Set (ι → Bool)).PairwiseDisjoint (fun ω ↦ ({ω} : Set (ι → Bool))) :=
    fun _ _ _ _ hne ↦ Set.disjoint_singleton.mpr hne
  have hdisj₂ : (↑A₂ : Set (Fin m → Bool)).PairwiseDisjoint
      (fun ω' ↦ ({ω'} : Set (Fin m → Bool))) :=
    fun _ _ _ _ hne ↦ Set.disjoint_singleton.mpr hne
  have hbridge : (coordBernoulliMeasure ι p).real {ω | t < (#(sampledSubset ω) : ℝ)} =
      (coordBernoulliMeasure (Fin m) q_pad).real {ω' | t < (#(sampledSubset ω') : ℝ)} := by
    rw [hA₁, hA₂, measureReal_biUnion_finset hdisj₁ (fun _ _ ↦ measurableSet_singleton _),
      measureReal_biUnion_finset hdisj₂ (fun _ _ ↦ measurableSet_singleton _)]
    rw [← Finset.sum_filter_add_sum_filter_not A₂ (fun ω' ↦ ∃ ω : ι → Bool, lift ω = ω')]
    have hzero : (∑ ω' ∈ A₂.filter (fun ω' ↦ ¬ ∃ ω : ι → Bool, lift ω = ω'),
        (coordBernoulliMeasure (Fin m) q_pad).real {ω'}) = 0 :=
      sum_eq_zero fun ω' hω' ↦ by
        have hnot := (mem_filter.mp hω').2; push Not at hnot
        simp [measureReal_def, hzero_nonlift ω' hnot]
    rw [hzero, add_zero]
    refine Finset.sum_bij (fun ω _ ↦ lift ω) (fun ω hω ↦ ?_) ?_ ?_ (fun ω _ ↦ ?_)
    · rw [@Finset.mem_filter] at hω ⊢
      exact ⟨mem_filter.mpr ⟨mem_univ _, by simpa [hcard_lift] using hω.2⟩, ⟨ω, rfl⟩⟩
    · intro ω₁ _ ω₂ _ hEq
      ext i
      simpa [hlift_apply] using congrFun hEq (f i)
    · intro ω' hω'
      rw [mem_filter] at hω'; obtain ⟨ω, rfl⟩ := hω'.2
      refine ⟨ω, ?_, rfl⟩
      rw [@Finset.mem_filter]
      exact ⟨@Finset.mem_univ _ (Fintype.ofFinite _) _,
        by simpa [hcard_lift] using (mem_filter.mp hω'.1).2⟩
    · simp [measureReal_def, hmeas_lift]
  have hpq_pad : ∀ j : Fin m, (q_pad j : ℝ) ≤ q j := fun j ↦ by
    dsimp only [q_pad]
    split_ifs with h
    · simpa [h.choose_spec] using hpq h.choose
    · exact unitInterval.nonneg (q j)
  have hstep : ∀ s ≤ m,
      (coordBernoulliMeasure (Fin m) q_pad).real {ω | t < (#(sampledSubset ω) : ℝ)} ≤
      (coordBernoulliMeasure (Fin m) fun j : Fin m ↦
        if j.1 < s then q j else q_pad j).real {ω | t < (#(sampledSubset ω) : ℝ)} := by
    intro s hs
    induction s with
    | zero => simp only [Nat.not_lt_zero, ↓reduceIte]; exact le_rfl
    | succ s ih =>
      refine (ih (Nat.le_of_succ_le hs)).trans ?_
      let j₀ : Fin m := ⟨s, hs⟩
      let r₁ : Fin m → unitInterval := fun j ↦ if j.1 < s then q j else q_pad j
      let r₂ : Fin m → unitInterval := fun j ↦ if j.1 < s + 1 then q j else q_pad j
      refine coordBernoulli_single_coord_mono r₁ r₂ j₀ (by simp [r₁, r₂, j₀, hpq_pad j₀]) ?_ t
      intro j hj
      have hjne : j.1 ≠ s := fun h ↦ hj (Fin.ext h)
      have hlt_iff : j.1 < s + 1 ↔ j.1 < s := by omega
      simp only [r₁, r₂, hlt_iff]
  rw [hbridge]
  simpa [Fin.is_lt] using hstep m le_rfl

/-- **Lemma 2.12 (`lem:chernoff-small`)**: if each coordinate of a finite type `ι` of size `m` is
sampled independently with probability `p i ≤ 1 / 3`, then `Pr[|S| > m / 2] ≤ exp(-m / 30)`. -/
theorem chernoff_card_subsample_gt_half {ι : Type*} [Fintype ι] (p : ι → unitInterval)
    (hp : ∀ i, (p i : ℝ) ≤ 1 / 3) :
    (coordBernoulliMeasure ι p).real {ω | (Fintype.card ι : ℝ) / 2 < (#(sampledSubset ω) : ℝ)} ≤
      Real.exp (-(Fintype.card ι : ℝ) / 30) := by
  have hmono := coordBernoulli_card_gt_mono_inj (Fintype.equivFin ι).toEmbedding p
    (fun _ ↦ oneThirdUnit) (fun i ↦ hp i) ((Fintype.card ι : ℝ) / 2)
  refine hmono.trans ?_
  let m := Fintype.card ι
  let μ := coordBernoulliMeasure (Fin m) (fun _ ↦ oneThirdUnit)
  let X : Fin m → (Fin m → Bool) → ℝ := fun i ω ↦ if ω i then (1 : ℝ) else 0
  have hup := chernoff_upper_tail
    (iIndepFun_boolToReal_coordBernoulli (fun _ : Fin m ↦ oneThirdUnit))
    (hasLaw_boolToReal_eval _) (by norm_num : (0 : ℝ) < 1 / 2)
  have hset : {ω : Fin m → Bool | (m : ℝ) / 2 < (#(sampledSubset ω) : ℝ)} =
      {ω : Fin m → Bool | (1 + (1 / 2 : ℝ)) * (oneThirdUnit : ℝ) * (Fintype.card (Fin m) : ℝ) <
        ∑ i : Fin m, X i ω} := by
    ext ω
    simp only [Set.mem_ofPred_eq, coe_oneThirdUnit, Fintype.card_fin]
    rw [card_sampledSubset_eq_sum]
    have hmul : (1 + (1 / 2 : ℝ)) * (1 / 3 : ℝ) * (m : ℝ) = (m : ℝ) / 2 := by ring
    rw [hmul]
  rw [hset]
  refine hup.trans_eq ?_
  congr 1; simp only [coe_oneThirdUnit, Fintype.card_fin]; ring

/-- Uniform `p = 1/3` specialization of Lemma 2.12 (`lem:chernoff-small`). -/
theorem chernoff_card_subsample_gt_half_const {ι : Type*} [Fintype ι] :
    (coordBernoulliMeasure ι (fun _ ↦ oneThirdUnit)).real
        {ω | (Fintype.card ι : ℝ) / 2 < (#(sampledSubset ω) : ℝ)} ≤
      Real.exp (-(Fintype.card ι : ℝ) / 30) :=
  chernoff_card_subsample_gt_half (fun _ ↦ oneThirdUnit) fun _ ↦ le_rfl

/-- Coordinate inclusion measure for subsampling a subset `S ⊆ ι` independently with probability
`p ∈ unitInterval` (taking `ω : S → Bool`). -/
@[expose] noncomputable def subsetBernoulliMeasure {ι : Type*} (S : Finset ι) (p : unitInterval) :
    Measure (S → Bool) :=
  coordBernoulliMeasure S (fun _ ↦ p)

instance {ι : Type*} (S : Finset ι) (p : unitInterval) :
    IsProbabilityMeasure (subsetBernoulliMeasure S p) := by
  dsimp only [subsetBernoulliMeasure]; infer_instance

private lemma hammingWeight_punctureWord_split {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S T : Finset ι} (hdisj : Disjoint S T) (huniv : S ∪ T = Finset.univ) (c : ι → Bool) :
    hammingWeight c = hammingWeight (punctureWord S c) + hammingWeight (punctureWord T c) := by
  have hbij : ∀ A : Finset ι, hammingWeight (punctureWord A c) = #(A.filter fun i ↦ c i = true) :=
    fun A ↦ by
      rw [hammingWeight_def]
      exact card_bij (fun i _ ↦ i.1) (fun i hi ↦ mem_filter.mpr ⟨i.2, (mem_filter.mp hi).2⟩)
        (fun _ _ _ _ h ↦ Subtype.ext h)
        fun i hi ↦ ⟨⟨i, (mem_filter.mp hi).1⟩,
          mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hi).2⟩, rfl⟩
  rw [hbij S, hbij T, hammingWeight_def,
    ← card_union_of_disjoint (Disjoint.mono (filter_subset _ _) (filter_subset _ _) hdisj)]
  congr 1; ext i; simp [← huniv, mem_union, mem_filter]; tauto

/-- **Lemma 2.13 (`lem:chernoff-ham`)**: given a partition `S ∪ T = Finset.univ` (`Disjoint S T`),
`p ∈ (0, 1]`, independent Bernoulli(`p`) subsampling `S_p ⊆ S`, codeword `c : ι → Bool`, and
`ε ∈ (0, 1)`, the probability that `p⁻¹ * Ham(c|_{S_p}) + Ham(c|_T)` falls outside
`[1 - ε, 1 + ε] * Ham(c)` is strictly less than `2 * exp(-ε^2 * Ham(c) * p / 3)`. -/
theorem chernoff_hamming_subsample {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S T : Finset ι} (hdisj : Disjoint S T) (huniv : S ∪ T = Finset.univ)
    {p : unitInterval} (hp : 0 < (p : ℝ)) (c : ι → Bool) {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1) :
    (subsetBernoulliMeasure S p).real {ω |
      let w := (p : ℝ)⁻¹ * (hammingWeight (punctureWord (sampledSubset ω)
        (punctureWord S c)) : ℝ) + (hammingWeight (punctureWord T c) : ℝ)
      w < (1 - ε) * (hammingWeight c : ℝ) ∨ (1 + ε) * (hammingWeight c : ℝ) < w} <
      2 * Real.exp (-ε ^ 2 * (hammingWeight c : ℝ) * (p : ℝ) / 3) := by
  classical
  let wS : ℕ := hammingWeight (punctureWord S c)
  let wT : ℕ := hammingWeight (punctureWord T c)
  have hham_split : hammingWeight c = wS + wT :=
    hammingWeight_punctureWord_split hdisj huniv c
  have hsub_eq : ∀ ω : S → Bool,
      (hammingWeight (punctureWord (sampledSubset ω) (punctureWord S c)) : ℝ) =
      ∑ i ∈ codewordSupp (punctureWord S c), if ω i then (1 : ℝ) else 0 := by
    intro ω
    have hcard : hammingWeight (punctureWord (sampledSubset ω) (punctureWord S c)) =
        #((codewordSupp (punctureWord S c)).filter fun i ↦ ω i = true) := by
      rw [hammingWeight_def]
      refine card_bij (fun x _ ↦ x.1) (fun x hx ↦ ?_) (fun _ _ _ _ h ↦ Subtype.ext h)
        fun i hi ↦ ?_
      · rw [mem_filter] at hx ⊢; rw [mem_codewordSupp, punctureWord_apply]
        exact ⟨hx.2, mem_sampledSubset.mp x.2⟩
      · rw [mem_filter, mem_codewordSupp] at hi
        exact ⟨⟨i, mem_sampledSubset.mpr hi.2⟩, mem_filter.mpr ⟨mem_univ _, hi.1⟩, rfl⟩
    rw [hcard, sum_boole]
  by_cases hwS : wS = 0
  · have hwT : hammingWeight c = wT := by omega
    have hsub0 : ∀ ω : S → Bool,
        hammingWeight (punctureWord (sampledSubset ω) (punctureWord S c)) = 0 := fun ω ↦ by
      have hfilt : codewordSupp (punctureWord S c) = ∅ := card_eq_zero.mp hwS
      exact_mod_cast (by rw [hsub_eq ω, hfilt, sum_empty] :
        (hammingWeight (punctureWord (sampledSubset ω) (punctureWord S c)) : ℝ) = 0)
    have hempty : {ω : S → Bool |
        let w := (p : ℝ)⁻¹ * (hammingWeight (punctureWord (sampledSubset ω)
          (punctureWord S c)) : ℝ) + (hammingWeight (punctureWord T c) : ℝ)
        w < (1 - ε) * (hammingWeight c : ℝ) ∨ (1 + ε) * (hammingWeight c : ℝ) < w} = ∅ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rw [hsub0 ω, Nat.cast_zero, mul_zero, zero_add]
      change ¬ ((wT : ℝ) < (1 - ε) * (hammingWeight c : ℝ) ∨
        (1 + ε) * (hammingWeight c : ℝ) < (wT : ℝ))
      rw [hwT]
      have hwT_nn : (0 : ℝ) ≤ wT := Nat.cast_nonneg wT
      push Not; exact ⟨by nlinarith, by nlinarith⟩
    rw [hempty, measureReal_empty]; positivity
  · have hwS_pos : 0 < wS := Nat.pos_of_ne_zero hwS
    have hwS_real : (0 : ℝ) < wS := Nat.cast_pos.mpr hwS_pos
    have hham_real : (hammingWeight c : ℝ) = wS + wT := by exact_mod_cast hham_split
    let ι' := {i : S // i ∈ codewordSupp (punctureWord S c)}
    have hcard_ι' : Fintype.card ι' = wS := Fintype.card_coe _
    let X : ι' → (S → Bool) → ℝ := fun i ω ↦ if ω i.1 then (1 : ℝ) else 0
    have h_indep : iIndepFun X (subsetBernoulliMeasure S p) :=
      (iIndepFun_boolToReal_coordBernoulli _).precomp Subtype.val_injective
    have h_law : ∀ i : ι', HasLaw (X i) Ber((1 : ℝ), 0, p) (subsetBernoulliMeasure S p) :=
      fun i ↦ hasLaw_boolToReal_eval (fun _ : S ↦ p) i.1
    let δ : ℝ := ε * (hammingWeight c : ℝ) / (wS : ℝ)
    have hε_le_δ : ε ≤ δ := by
      dsimp only [δ]; rw [le_div_iff₀ hwS_real, hham_real]
      have : (0 : ℝ) ≤ wT := Nat.cast_nonneg wT; nlinarith
    have hδ_pos : 0 < δ := lt_of_lt_of_le hε0 hε_le_δ
    have hlo := chernoff_lower_tail h_indep h_law hδ_pos
    have hhi := chernoff_upper_tail h_indep h_law hδ_pos
    have hsum_eq : ∀ ω : S → Bool,
        (hammingWeight (punctureWord (sampledSubset ω) (punctureWord S c)) : ℝ) =
        ∑ i : ι', X i ω := fun ω ↦ by
      rw [hsub_eq ω]
      exact (Finset.sum_coe_sort (codewordSupp (punctureWord S c))
        fun i ↦ if ω i then (1 : ℝ) else 0).symm
    have hδ_mul : δ * (wS : ℝ) = ε * (hammingWeight c : ℝ) := by
      dsimp only [δ]; field_simp [hwS_real.ne']
    have hiff : ∀ ω : S → Bool,
        ((p : ℝ)⁻¹ * (hammingWeight (punctureWord (sampledSubset ω)
          (punctureWord S c)) : ℝ) + (hammingWeight (punctureWord T c) : ℝ) <
          (1 - ε) * (hammingWeight c : ℝ) ↔
          ∑ i : ι', X i ω < (1 - δ) * (p : ℝ) * (Fintype.card ι' : ℝ)) ∧
        ((1 + ε) * (hammingWeight c : ℝ) <
          (p : ℝ)⁻¹ * (hammingWeight (punctureWord (sampledSubset ω)
          (punctureWord S c)) : ℝ) + (hammingWeight (punctureWord T c) : ℝ) ↔
          (1 + δ) * (p : ℝ) * (Fintype.card ι' : ℝ) < ∑ i : ι', X i ω) := by
      intro ω
      rw [hsum_eq ω, hcard_ι']
      change ((p : ℝ)⁻¹ * (∑ i : ι', X i ω) + (wT : ℝ) < (1 - ε) * (hammingWeight c : ℝ) ↔ _) ∧
        ((1 + ε) * (hammingWeight c : ℝ) < (p : ℝ)⁻¹ * (∑ i : ι', X i ω) + (wT : ℝ) ↔ _)
      have heq1 : (1 - ε) * (hammingWeight c : ℝ) - (wT : ℝ) = (1 - δ) * (wS : ℝ) := by
        dsimp only [δ]; rw [hham_real]; field_simp [hwS_real.ne']; ring
      have heq2 : (1 + ε) * (hammingWeight c : ℝ) - (wT : ℝ) = (1 + δ) * (wS : ℝ) := by
        dsimp only [δ]; rw [hham_real]; field_simp [hwS_real.ne']; ring
      constructor <;> constructor <;> intro h
      · have h2 := mul_lt_mul_of_pos_left (show (p : ℝ)⁻¹ * (∑ i : ι', X i ω) < (1 - δ) * (wS : ℝ)
          by linarith) hp
        have h3 : (p : ℝ) * ((p : ℝ)⁻¹ * ∑ i : ι', X i ω) = ∑ i : ι', X i ω := by
          field_simp [hp.ne']
        linarith
      · have h1 := mul_lt_mul_of_pos_left h (inv_pos.mpr hp)
        have h2 : (p : ℝ)⁻¹ * ((1 - δ) * (p : ℝ) * (wS : ℝ)) = (1 - δ) * (wS : ℝ) := by
          field_simp [hp.ne']
        linarith
      · have h2 := mul_lt_mul_of_pos_left (show (1 + δ) * (wS : ℝ) < (p : ℝ)⁻¹ * (∑ i : ι', X i ω)
          by linarith) hp
        have h3 : (p : ℝ) * ((p : ℝ)⁻¹ * ∑ i : ι', X i ω) = ∑ i : ι', X i ω := by
          field_simp [hp.ne']
        linarith
      · have h1 := mul_lt_mul_of_pos_left h (inv_pos.mpr hp)
        have h2 : (p : ℝ)⁻¹ * ((1 + δ) * (p : ℝ) * (wS : ℝ)) = (1 + δ) * (wS : ℝ) := by
          field_simp [hp.ne']
        linarith
    have hunion : {ω : S → Bool |
        let w := (p : ℝ)⁻¹ * (hammingWeight (punctureWord (sampledSubset ω)
          (punctureWord S c)) : ℝ) + (hammingWeight (punctureWord T c) : ℝ)
        w < (1 - ε) * (hammingWeight c : ℝ) ∨ (1 + ε) * (hammingWeight c : ℝ) < w} =
        {ω : S → Bool | ∑ i : ι', X i ω < (1 - δ) * (p : ℝ) * (Fintype.card ι' : ℝ)} ∪
        {ω : S → Bool | (1 + δ) * (p : ℝ) * (Fintype.card ι' : ℝ) < ∑ i : ι', X i ω} := by
      ext ω; simp only [Set.mem_union, Set.mem_ofPred_eq]; exact or_congr (hiff ω).1 (hiff ω).2
    rw [hunion]
    have hadd : (subsetBernoulliMeasure S p).real
        ({ω : S → Bool | ∑ i : ι', X i ω < (1 - δ) * (p : ℝ) * (Fintype.card ι' : ℝ)} ∪
          {ω : S → Bool | (1 + δ) * (p : ℝ) * (Fintype.card ι' : ℝ) < ∑ i : ι', X i ω}) ≤
        (subsetBernoulliMeasure S p).real
          {ω : S → Bool | ∑ i : ι', X i ω < (1 - δ) * (p : ℝ) * (Fintype.card ι' : ℝ)} +
        (subsetBernoulliMeasure S p).real
          {ω : S → Bool | (1 + δ) * (p : ℝ) * (Fintype.card ι' : ℝ) < ∑ i : ι', X i ω} :=
      measureReal_union_le _ _
    have hrate1 : ε ^ 2 * (hammingWeight c : ℝ) * (p : ℝ) / 3 <
        δ ^ 2 * (Fintype.card ι' : ℝ) * (p : ℝ) / 2 := by
      rw [hcard_ι']
      have h1 : ε ^ 2 * (hammingWeight c : ℝ) ≤ δ ^ 2 * (wS : ℝ) := by
        calc ε ^ 2 * (hammingWeight c : ℝ) = ε * (ε * (hammingWeight c : ℝ)) := by ring
          _ ≤ δ * (δ * (wS : ℝ)) :=
              mul_le_mul hε_le_δ (by rw [hδ_mul]) (by positivity) (by positivity)
          _ = δ ^ 2 * (wS : ℝ) := by ring
      have hpos : 0 < ε ^ 2 * (hammingWeight c : ℝ) * (p : ℝ) := by
        have : (0 : ℝ) < hammingWeight c := by
          rw [hham_real]; linarith [Nat.cast_nonneg (α := ℝ) wT]
        positivity
      nlinarith [mul_le_mul_of_nonneg_right h1 hp.le]
    have hrate2 : ε ^ 2 * (hammingWeight c : ℝ) * (p : ℝ) / 3 <
        δ ^ 2 * (Fintype.card ι' : ℝ) * (p : ℝ) / (2 + δ) := by
      rw [hcard_ι']
      have h2_lt : ε ^ 2 * (wS + wT : ℝ) * (2 + δ) < 3 * δ ^ 2 * (wS : ℝ) := by
        have hdiff : 3 * δ ^ 2 * (wS : ℝ) - ε ^ 2 * (wS + wT : ℝ) * (2 + δ) =
            ε ^ 2 * (wS + wT : ℝ) * ((wS + wT : ℝ) / (wS : ℝ) * (3 - ε) - 2) := by
          dsimp only [δ]; rw [hham_real]; field_simp [hwS_real.ne']; ring
        have hratio : 1 ≤ (wS + wT : ℝ) / (wS : ℝ) :=
          (one_le_div hwS_real).mpr (by linarith [Nat.cast_nonneg (α := ℝ) wT])
        have hgt0 : 0 < (wS + wT : ℝ) / (wS : ℝ) * (3 - ε) - 2 := by nlinarith
        have hmul_pos : 0 < ε ^ 2 * (wS + wT : ℝ) * ((wS + wT : ℝ) / (wS : ℝ) * (3 - ε) - 2) := by
          have : 0 < wS + wT := by omega
          positivity
        linarith
      have h2' : ε ^ 2 * (hammingWeight c : ℝ) * (2 + δ) < 3 * (δ ^ 2 * (wS : ℝ)) := by
        rw [hham_real]; linarith
      have h3' := mul_lt_mul_of_pos_right h2' hp
      rw [div_lt_div_iff₀ (by positivity) (by positivity)]; linarith
    have hexp1 : Real.exp (-δ ^ 2 * (Fintype.card ι' : ℝ) * (p : ℝ) / 2) <
        Real.exp (-ε ^ 2 * (hammingWeight c : ℝ) * (p : ℝ) / 3) :=
      Real.exp_lt_exp.mpr (by linarith)
    have hexp2 : Real.exp (-δ ^ 2 * (Fintype.card ι' : ℝ) * (p : ℝ) / (2 + δ)) <
        Real.exp (-ε ^ 2 * (hammingWeight c : ℝ) * (p : ℝ) / 3) :=
      Real.exp_lt_exp.mpr (by
        have hneg1 : -(δ ^ 2 * (Fintype.card ι' : ℝ) * (p : ℝ) / (2 + δ)) =
            -δ ^ 2 * (Fintype.card ι' : ℝ) * (p : ℝ) / (2 + δ) := by ring
        have hneg2 : -(ε ^ 2 * (hammingWeight c : ℝ) * (p : ℝ) / 3) =
            -ε ^ 2 * (hammingWeight c : ℝ) * (p : ℝ) / 3 := by ring
        linarith)
    linarith

end ChernoffBounds

/-! ### Section 2: Warmup Simple Sparsifier (§3) -/

section WarmupSparsifier

/-- **Lemma 3.3 (`lem:NRD-supp-bound`)**: for every Boolean code `C : Finset (ι → Bool)` and every
`d : ℕ`, `|supp(C_{≤ d})| ≤ d * NRD(C)`. -/
theorem card_codeSupp_codeLe_le {ι : Type*} [Fintype ι]
    (C : Finset (ι → Bool)) : ∀ d : ℕ, #(codeSupp (codeLe C d)) ≤ d * nrdCode C
  | 0 => by
    classical
    have hempty : codeSupp (codeLe C 0) = ∅ := by
      ext i
      simp only [mem_codeSupp, mem_codeLe, Finset.notMem_empty, iff_false, not_exists, not_and]
      intro c ⟨_, hwt⟩
      simp [hammingWeight_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hwt)]
    simp [hempty]
  | d + 1 => by
    classical
    let nz : Finset (ι → Bool) := C.filter fun c ↦ c ≠ (fun _ ↦ false)
    let isHit (J : Finset ι) : Prop := ∀ c ∈ nz, (codewordSupp c ∩ J).Nonempty
    have h_univ_hit : isHit Finset.univ := fun c hc ↦ by
      have hne : c ≠ (fun _ ↦ false) := (mem_filter.mp hc).2
      have hwt : hammingWeight c ≠ 0 := fun h0 ↦ hne (hammingWeight_eq_zero_iff.mp h0)
      obtain ⟨i, hi⟩ := card_pos.mp (Nat.pos_of_ne_zero hwt)
      exact ⟨i, mem_inter.mpr ⟨hi, mem_univ i⟩⟩
    let hits : Finset (Finset ι) := Finset.univ.powerset.filter fun J ↦ isHit J
    obtain ⟨J, hJ_mem, hJ_min⟩ := exists_min_image hits Finset.card
      ⟨Finset.univ, mem_filter.mpr ⟨mem_powerset.mpr Subset.rfl, h_univ_hit⟩⟩
    have hJ_hit : isHit J := (mem_filter.mp hJ_mem).2
    have hJ_nr : IsNonRedundantCode C J := by
      intro i hi; by_contra hnot; push Not at hnot
      have h_erase_hit : isHit (J.erase i) := fun c hc ↦ by
        obtain ⟨j, hj⟩ := hJ_hit c hc
        rw [mem_inter, mem_codewordSupp] at hj
        by_cases hji : j = i
        · subst hji
          obtain ⟨i', hi', hneq⟩ := hnot c (mem_filter.mp hc).1
          rcases hneq with ⟨ht, hne⟩ | ⟨hf, rfl⟩
          · exact ⟨i', mem_inter.mpr ⟨mem_codewordSupp.mpr ht, mem_erase.mpr ⟨hne, hi'⟩⟩⟩
          · exact absurd hj.1 hf
        · exact ⟨j, mem_inter.mpr ⟨mem_codewordSupp.mpr hj.1, mem_erase.mpr ⟨hji, hj.2⟩⟩⟩
      have hcard_le := hJ_min (J.erase i)
        (mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _), h_erase_hit⟩)
      have hcard_lt := card_erase_lt_of_mem hi
      omega
    have h_punct_sub : punctureCode Jᶜ (codeLe C (d + 1)) ⊆ codeLe (punctureCode Jᶜ C) d := by
      intro c' hc'
      obtain ⟨c, hc, rfl⟩ := mem_punctureCode.mp hc'
      rw [mem_codeLe] at hc ⊢
      refine ⟨mem_punctureCode.mpr ⟨c, hc.1, rfl⟩, ?_⟩
      by_cases hcz : c = (fun _ ↦ false)
      · subst hcz; rw [show punctureWord Jᶜ (fun _ : ι ↦ false) = (fun _ ↦ false) from rfl,
          hammingWeight_zero]; exact Nat.zero_le d
      · obtain ⟨i₀, hi₀⟩ := hJ_hit c (mem_filter.mpr ⟨hc.1, hcz⟩)
        have hcard_split : hammingWeight c =
            hammingWeight (punctureWord Jᶜ c) + #(codewordSupp c ∩ J) := by
          have h1 : hammingWeight (punctureWord Jᶜ c) = #(codewordSupp c \ J) := by
            rw [hammingWeight_def]
            exact card_bij (fun x _ ↦ x.1)
              (fun x hx ↦ mem_sdiff.mpr ⟨mem_codewordSupp.mpr (mem_filter.mp hx).2,
                mem_compl.mp x.2⟩)
              (fun _ _ _ _ h ↦ Subtype.ext h)
              fun x hx ↦ ⟨⟨x, mem_compl.mpr (mem_sdiff.mp hx).2⟩,
                mem_filter.mpr ⟨mem_univ _,
                  by rw [punctureWord_apply]; exact mem_codewordSupp.mp (mem_sdiff.mp hx).1⟩, rfl⟩
          rw [h1, hammingWeight_def, ← codewordSupp_def]
          exact (card_sdiff_add_card_inter (codewordSupp c) J).symm
        have hi₀_pos : 1 ≤ #(codewordSupp c ∩ J) := card_pos.mpr ⟨i₀, hi₀⟩
        omega
    have ih := card_codeSupp_codeLe_le (punctureCode Jᶜ C) d
    have hsupp_sub : codeSupp (codeLe C (d + 1)) ⊆
        J ∪ (codeSupp (codeLe (punctureCode Jᶜ C) d)).image Subtype.val := fun i hi ↦ by
      obtain ⟨c, hc, hci⟩ := mem_codeSupp.mp hi
      by_cases hiJ : i ∈ J
      · exact mem_union_left _ hiJ
      · exact mem_union_right _ (mem_image.mpr ⟨⟨i, mem_compl.mpr hiJ⟩,
          mem_codeSupp.mpr ⟨punctureWord Jᶜ c,
            h_punct_sub (mem_punctureCode.mpr ⟨c, hc, rfl⟩), hci⟩,
          rfl⟩)
    have hcard_supp : #(codeSupp (codeLe C (d + 1))) ≤
        #J + #(codeSupp (codeLe (punctureCode Jᶜ C) d)) :=
      (card_le_card hsupp_sub).trans
        ((card_union_le _ _).trans (Nat.add_le_add_left card_image_le _))
    calc #(codeSupp (codeLe C (d + 1)))
        ≤ #J + #(codeSupp (codeLe (punctureCode Jᶜ C) d)) := hcard_supp
      _ ≤ nrdCode C + d * nrdCode (punctureCode Jᶜ C) := Nat.add_le_add hJ_nr.card_le_nrdCode ih
      _ ≤ nrdCode C + d * nrdCode C :=
          Nat.add_le_add_left (Nat.mul_le_mul_left d (nrdCode_punctureCode_le Jᶜ C)) _
      _ = (d + 1) * nrdCode C := by ring

/-- Reusable 1-step subsampling weight-composition lemma: if `J` and `S` are disjoint coordinate
subsets such that the `1`-on-`J` and `p⁻¹`-on-`S` weighting is an `ε₀`-sparsifier of `C`, and
`w' : S → ℝ` is an `ε'`-sparsifier of `punctureCode S C` with `ε₀ + ε' + ε₀ * ε' ≤ ε`, then
`w̃ i := if i ∈ J then 1 else if h : i ∈ S then p⁻¹ * w' ⟨i, h⟩ else 0` is an `ε`-sparsifier of
`C` with `weightSuppCard w̃ ≤ weightSuppCard w' + #J`. -/
theorem isCodeSparsifier_lift_split {ι : Type*} [Fintype ι] [DecidableEq ι]
    (C : Finset (ι → Bool)) {J S : Finset ι} (hdisj : Disjoint J S)
    {p ε₀ ε' ε : ℝ} (hp : 0 < p) (hε₀ : 0 ≤ ε₀) (hε' : 0 ≤ ε') (hε'1 : ε' ≤ 1)
    (hcompose : ε₀ + ε' + ε₀ * ε' ≤ ε)
    (hsplit : ∀ c ∈ C,
      (1 - ε₀) * (hammingWeight c : ℝ) ≤
        p⁻¹ * (hammingWeight (punctureWord S c) : ℝ) + (hammingWeight (punctureWord J c) : ℝ) ∧
      p⁻¹ * (hammingWeight (punctureWord S c) : ℝ) + (hammingWeight (punctureWord J c) : ℝ) ≤
        (1 + ε₀) * (hammingWeight c : ℝ))
    {w' : S → ℝ} (hw' : IsCodeSparsifier (punctureCode S C) ε' w') :
    let wtilde : ι → ℝ := fun i ↦ if i ∈ J then 1 else if h : i ∈ S then p⁻¹ * w' ⟨i, h⟩ else 0
    IsCodeSparsifier C ε wtilde ∧ weightSuppCard wtilde ≤ weightSuppCard w' + #J := by
  classical
  intro wtilde
  have hp_inv_nn : 0 ≤ p⁻¹ := (inv_pos.mpr hp).le
  have hwtilde_nn : ∀ i, 0 ≤ wtilde i := fun i ↦ by
    dsimp only [wtilde]
    split_ifs with hi hs
    · exact zero_le_one
    · exact mul_nonneg hp_inv_nn (hw'.1 ⟨i, hs⟩)
    · exact le_rfl
  have hinner_eq : ∀ c : ι → Bool, codeInner wtilde c =
      p⁻¹ * codeInner w' (punctureWord S c) + (hammingWeight (punctureWord J c) : ℝ) := by
    intro c
    rw [codeInner_def, codeInner_def, hammingWeight_def]
    have hsplit_univ : (Finset.univ : Finset ι) = J ∪ (S ∪ (Finset.univ \ (J ∪ S))) := by
      ext i; simp only [mem_univ, mem_union, mem_sdiff, true_iff]; tauto
    have hdisj_JS : Disjoint J (S ∪ (Finset.univ \ (J ∪ S))) :=
      disjoint_union_right.mpr ⟨hdisj, Finset.disjoint_left.mpr fun i hiJ hiR ↦
        (mem_sdiff.mp hiR).2 (mem_union_left S hiJ)⟩
    have hdisj_SR : Disjoint S (Finset.univ \ (J ∪ S)) := Finset.disjoint_left.mpr fun i hiS hiR ↦
      (mem_sdiff.mp hiR).2 (mem_union_right J hiS)
    rw [hsplit_univ, sum_union hdisj_JS, sum_union hdisj_SR]
    have hsumJ : ∑ i ∈ J, (if c i then wtilde i else 0) =
        (#((Finset.univ : Finset J).filter fun i ↦ punctureWord J c i = true) : ℝ) := by
      have hcongr : ∑ i ∈ J, (if c i then wtilde i else 0) =
          ∑ i ∈ J, (if c i then (1 : ℝ) else 0) :=
        sum_congr rfl fun i hi ↦ by by_cases hci : c i = true <;> simp [wtilde, hi, hci]
      rw [hcongr, sum_boole]
      congr 1
      refine card_bij (fun i hi ↦ ⟨i, (mem_filter.mp hi).1⟩)
        (fun i hi ↦ mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hi).2⟩)
        (fun _ _ _ _ h ↦ congrArg Subtype.val h)
        fun i hi ↦ ⟨i.1, mem_filter.mpr ⟨i.2, (mem_filter.mp hi).2⟩, rfl⟩
    have hsumS : ∑ i ∈ S, (if c i then wtilde i else 0) =
        p⁻¹ * ∑ i : S, if punctureWord S c i then w' i else 0 := by
      rw [mul_sum, ← Finset.sum_attach S]
      refine sum_congr rfl fun i _ ↦ ?_
      have hiJ : i.1 ∉ J := Disjoint.notMem_of_mem_right_finset hdisj i.2
      by_cases hci : c i.1 = true <;> simp [wtilde, hiJ, i.2, hci]
    have hsumR : ∑ i ∈ Finset.univ \ (J ∪ S), (if c i then wtilde i else 0) = 0 :=
      sum_eq_zero fun i hi ↦ by
        have hnot : ¬ (i ∈ J ∨ i ∈ S) := fun h ↦ (mem_sdiff.mp hi).2 (mem_union.mpr h)
        obtain ⟨hiJ, hiS⟩ := not_or.mp hnot
        by_cases hci : c i = true
        · simp [wtilde, hiJ, hiS, hci]
        · simp [hci]
    rw [hsumJ, hsumS, hsumR, add_zero, add_comm]
  have hcode : IsCodeSparsifier C ε wtilde := by
    refine ⟨hwtilde_nn, fun c hc ↦ ?_⟩
    rw [hinner_eq c]
    have hw'_bounds := hw'.2 (punctureWord S c) (mem_punctureCode.mpr ⟨c, hc, rfl⟩)
    have hsplit_c := hsplit c hc
    have h_S_nn : 0 ≤ (hammingWeight (punctureWord S c) : ℝ) := Nat.cast_nonneg _
    have h_J_nn : 0 ≤ (hammingWeight (punctureWord J c) : ℝ) := Nat.cast_nonneg _
    have h_c_nn : 0 ≤ (hammingWeight c : ℝ) := Nat.cast_nonneg _
    have h_lo_step : (1 - ε') * (p⁻¹ * (hammingWeight (punctureWord S c) : ℝ) +
          (hammingWeight (punctureWord J c) : ℝ)) ≤
        p⁻¹ * codeInner w' (punctureWord S c) + (hammingWeight (punctureWord J c) : ℝ) := by
      have hm : (1 - ε') * (hammingWeight (punctureWord J c) : ℝ) ≤
          (hammingWeight (punctureWord J c) : ℝ) := by nlinarith
      nlinarith [mul_le_mul_of_nonneg_left hw'_bounds.1 hp_inv_nn]
    have h_hi_step : p⁻¹ * codeInner w' (punctureWord S c) +
          (hammingWeight (punctureWord J c) : ℝ) ≤
        (1 + ε') * (p⁻¹ * (hammingWeight (punctureWord S c) : ℝ) +
          (hammingWeight (punctureWord J c) : ℝ)) := by
      have hm : (hammingWeight (punctureWord J c) : ℝ) ≤
          (1 + ε') * (hammingWeight (punctureWord J c) : ℝ) := by nlinarith
      nlinarith [mul_le_mul_of_nonneg_left hw'_bounds.2 hp_inv_nn]
    have h1 : (1 - ε) * (hammingWeight c : ℝ) ≤
        (1 - ε') * ((1 - ε₀) * (hammingWeight c : ℝ)) := by
      have hmul : (1 - ε) ≤ (1 - ε') * (1 - ε₀) := by nlinarith
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_right hmul h_c_nn
    have h2 : (1 + ε') * ((1 + ε₀) * (hammingWeight c : ℝ)) ≤
        (1 + ε) * (hammingWeight c : ℝ) := by
      have hmul : (1 + ε') * (1 + ε₀) ≤ (1 + ε) := by nlinarith
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_right hmul h_c_nn
    constructor
    · have hlo_s := mul_le_mul_of_nonneg_left hsplit_c.1 (sub_nonneg.mpr hε'1); linarith
    · have hhi_s := mul_le_mul_of_nonneg_left hsplit_c.2 (by linarith : 0 ≤ 1 + ε'); linarith
  have hsupp_le : weightSuppCard wtilde ≤ weightSuppCard w' + #J := by
    rw [weightSuppCard_def, weightSuppCard_def]
    have hsub : Finset.univ.filter (fun i : ι ↦ wtilde i ≠ 0) ⊆
        J ∪ ((Finset.univ.filter fun i : S ↦ w' i ≠ 0).image Subtype.val) := fun i hi ↦ by
      rw [mem_filter] at hi
      by_cases hiJ : i ∈ J
      · exact mem_union_left _ hiJ
      · by_cases hiS : i ∈ S
        · exact mem_union_right _ (mem_image.mpr ⟨⟨i, hiS⟩, mem_filter.mpr ⟨mem_univ _,
            fun h0 ↦ hi.2 (by simp [wtilde, hiJ, hiS, h0])⟩, rfl⟩)
        · exact absurd (by simp [wtilde, hiJ, hiS]) hi.2
    refine (card_le_card hsub).trans ((card_union_le _ _).trans ?_)
    rw [add_comm]; exact Nat.add_le_add_right card_image_le _
  exact ⟨hcode, hsupp_le⟩

private lemma two_exp_neg_logb_le {C_card : ℕ} (hC : 1 ≤ C_card) :
    2 * Real.exp (-Real.logb 2 (4 * (C_card : ℝ))) ≤ 1 / (2 * (C_card : ℝ)) := by
  have hC_ge1 : (1 : ℝ) ≤ C_card := Nat.one_le_cast.mpr hC
  have h4C_ge1 : (1 : ℝ) ≤ 4 * (C_card : ℝ) := by linarith
  have hlog2_pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_le1 : Real.log 2 ≤ 1 := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hlog_ge : Real.log (4 * (C_card : ℝ)) ≤ Real.logb 2 (4 * (C_card : ℝ)) := by
    rw [Real.logb]; exact le_div_self (Real.log_nonneg h4C_ge1) hlog2_pos hlog2_le1
  calc 2 * Real.exp (-Real.logb 2 (4 * (C_card : ℝ)))
      ≤ 2 * Real.exp (-Real.log (4 * (C_card : ℝ))) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg hlog_ge)) (by norm_num)
    _ = 2 * (4 * (C_card : ℝ))⁻¹ := by rw [Real.exp_neg, Real.exp_log (by positivity)]
    _ = 1 / (2 * (C_card : ℝ)) := by ring

private lemma hammingWeight_punctureWord_of_subset {ι : Type*} [Fintype ι] {U : Finset ι}
    {c : ι → Bool} (hsub : codewordSupp c ⊆ U) :
    hammingWeight (punctureWord U c) = hammingWeight c := by
  rw [hammingWeight_def, hammingWeight_def]
  exact card_bij (fun x _ ↦ x.1) (fun x hx ↦ mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hx).2⟩)
    (fun _ _ _ _ h ↦ Subtype.ext h)
    fun i hi ↦ ⟨⟨i, hsub (mem_codewordSupp.mpr (mem_filter.mp hi).2)⟩,
      mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hi).2⟩, rfl⟩

private lemma hammingWeight_punctureWord_subset_eq {ι : Type*} [DecidableEq ι]
    {U : Finset ι} (A : Finset U) (B : Finset ι) (hB : B = A.image Subtype.val) (c : ι → Bool) :
    hammingWeight (punctureWord A (punctureWord U c)) = hammingWeight (punctureWord B c) := by
  subst hB
  rw [hammingWeight_def, hammingWeight_def]
  refine card_bij (fun x _ ↦ ⟨x.1.1, mem_image_of_mem Subtype.val x.2⟩)
    (fun x hx ↦ mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hx).2⟩)
    (fun a _ b _ h ↦ by cases a with | mk a ha => cases b with | mk b hb => simp_all)
    fun y hy ↦ ?_
  obtain ⟨x, hxA, hx_eq⟩ := mem_image.mp y.2
  refine ⟨⟨x, hxA⟩, mem_filter.mpr ⟨mem_univ _, ?_⟩, Subtype.ext hx_eq⟩
  have h2 := (mem_filter.mp hy).2
  rw [punctureWord_apply] at h2
  rw [punctureWord_apply, punctureWord_apply, hx_eq]
  exact h2

private lemma warmup_sprCode_aux.{u} : ∀ m : ℕ, ∀ {ι : Type u} [Fintype ι]
    (C : Finset (ι → Bool)), C.Nonempty → #(codeSupp C) ≤ m → 0 < m → ∀ {ε : ℝ}, 0 < ε → ε < 1 →
      (sprCode C ε : ℝ) ≤ 36 * (nrdCode C : ℝ) * Real.logb 2 (4 * (#C : ℝ)) *
        (Real.logb 2 (2 * (m : ℝ))) ^ 3 / ε ^ 2 := by
  intro m_outer
  induction m_outer using Nat.strong_induction_on with
  | ind m ih_strong =>
    intro ι _ C hC_ne hsupp_le hm_pos ε hε0 hε1
    classical
    have hm_real : (1 : ℝ) ≤ m := Nat.one_le_cast.mpr hm_pos
    have hC_pos : 1 ≤ #C := card_pos.mpr hC_ne
    have h4C_ge4 : (4 : ℝ) ≤ 4 * (#C : ℝ) := by
      have : (1 : ℝ) ≤ #C := Nat.one_le_cast.mpr hC_pos; linarith
    have hlog4C_ge2 : (2 : ℝ) ≤ Real.logb 2 (4 * (#C : ℝ)) := by
      have h2 : Real.logb 2 (4 : ℝ) = 2 := by
        rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.logb_pow,
          Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
        simp
      calc (2 : ℝ) = Real.logb 2 (4 : ℝ) := h2.symm
        _ ≤ Real.logb 2 (4 * (#C : ℝ)) :=
            Real.logb_le_logb_of_le (by norm_num) (by norm_num) h4C_ge4
    have hlog2m_ge1 : (1 : ℝ) ≤ Real.logb 2 (2 * (m : ℝ)) := by
      rw [← Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
      exact Real.logb_le_logb_of_le (by norm_num) (by norm_num) (by linarith)
    by_cases hnrd0 : nrdCode C = 0
    · have hw0 : IsCodeSparsifier C ε (fun _ ↦ 0) := ⟨fun _ ↦ le_rfl, fun c hc ↦ by
        rw [nrdCode_eq_zero_iff.mp hnrd0 c hc, hammingWeight_zero, codeInner_zero_left]; simp⟩
      have hspr0 : sprCode C ε = 0 :=
        Nat.eq_zero_of_le_zero ((sprCode_le_of_isCodeSparsifier hw0).trans_eq weightSuppCard_zero)
      rw [hspr0, hnrd0, Nat.cast_zero, mul_zero, zero_mul, zero_mul, zero_div]
    · have hnrd_real : (1 : ℝ) ≤ nrdCode C := Nat.one_le_cast.mpr (Nat.pos_of_ne_zero hnrd0)
      by_cases hm36 : m ≤ 36
      · have hspr_le_supp : sprCode C ε ≤ #(codeSupp C) := by
          let w : ι → ℝ := fun i ↦ if i ∈ codeSupp C then 1 else 0
          have hw : IsCodeSparsifier C ε w := ⟨fun i ↦ by dsimp only [w]; split_ifs <;> norm_num,
            fun c hc ↦ by
              have hinner : codeInner w c = (hammingWeight c : ℝ) := by
                rw [codeInner_def, hammingWeight_def, ← sum_boole]
                refine sum_congr rfl fun i _ ↦ ?_
                by_cases hci : c i = true
                · have hi_supp : i ∈ codeSupp C := mem_codeSupp.mpr ⟨c, hc, hci⟩
                  simp only [w, hci, hi_supp, ↓reduceIte]
                · simp [hci]
              rw [hinner]; have : (0 : ℝ) ≤ hammingWeight c := Nat.cast_nonneg _
              constructor <;> nlinarith⟩
          have hcard_w : weightSuppCard w = #(codeSupp C) := by
            rw [weightSuppCard_def]; congr 1; ext i; simp [w]
          exact (sprCode_le_of_isCodeSparsifier hw).trans_eq hcard_w
        have hspr_le_36 : (sprCode C ε : ℝ) ≤ 36 :=
          Nat.cast_le.mpr (hspr_le_supp.trans (hsupp_le.trans hm36))
        have h1 : (1 : ℝ) ≤ (Real.logb 2 (2 * (m : ℝ))) ^ 3 :=
          one_le_pow₀ hlog2m_ge1
        have hnum : 36 ≤ 36 * (nrdCode C : ℝ) * Real.logb 2 (4 * (#C : ℝ)) *
            (Real.logb 2 (2 * (m : ℝ))) ^ 3 := by
          calc (36 : ℝ) ≤ 36 * 1 * 2 * 1 := by norm_num
            _ ≤ 36 * (nrdCode C : ℝ) * Real.logb 2 (4 * (#C : ℝ)) *
                (Real.logb 2 (2 * (m : ℝ))) ^ 3 := by gcongr
        have hden : ε ^ 2 ≤ 1 := by nlinarith
        refine hspr_le_36.trans ?_
        rw [le_div_iff₀ (sq_pos_of_pos hε0)]
        nlinarith
      · push Not at hm36
        have hm_ge37 : 37 ≤ m := hm36
        let U := codeSupp C
        let ε₀ : ℝ := ε / (2 * Real.logb 2 (2 * (m : ℝ)))
        have hε₀_pos : 0 < ε₀ := by dsimp only [ε₀]; positivity
        have hε₀_lt : ε₀ < ε / 2 := by
          have hm2 : (2 : ℝ) < m := by
            have : (37 : ℝ) ≤ m := by exact_mod_cast hm_ge37
            linarith
          have hlog_gt1 : 1 < Real.logb 2 (2 * (m : ℝ)) := by
            rw [← Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
            exact Real.logb_lt_logb (by norm_num) (by norm_num) (by linarith)
          dsimp only [ε₀]; rw [div_lt_div_iff₀ (by positivity) (by positivity)]; nlinarith
        have hε₀_lt1 : ε₀ < 1 := by linarith
        let d₀_real : ℝ := 9 * Real.logb 2 (4 * (#C : ℝ)) / ε₀ ^ 2
        let d₀ : ℕ := Nat.floor d₀_real
        let T : Finset ι := codeSupp (codeLe C d₀)
        let S : Finset ι := U \ T
        have hT_sub_U : T ⊆ U := codeSupp_mono (codeLe_subset C d₀)
        have hdisj_TS : Disjoint T S := disjoint_sdiff_self_right
        have hTS_eq_U : T ∪ S = U := union_sdiff_of_subset hT_sub_U
        let T_U : Finset U := U.attach.filter fun i ↦ i.1 ∈ T
        let S_U : Finset U := U.attach.filter fun i ↦ i.1 ∈ S
        have hdisj_U : Disjoint S_U T_U := Finset.disjoint_left.mpr fun x hxS hxT ↦
          (Disjoint.notMem_of_mem_left_finset hdisj_TS (mem_filter.mp hxT).2) (mem_filter.mp hxS).2
        have huniv_U : S_U ∪ T_U = Finset.univ := by
          ext x
          simp only [mem_union, mem_univ, iff_true]
          have hx : x.1 ∈ T ∪ S := by rw [hTS_eq_U]; exact x.2
          rcases mem_union.mp hx with hT | hS
          · exact Or.inr (mem_filter.mpr ⟨mem_attach _ _, hT⟩)
          · exact Or.inl (mem_filter.mpr ⟨mem_attach _ _, hS⟩)
        let μ : Measure (S_U → Bool) := subsetBernoulliMeasure S_U oneThirdUnit
        let badSize : Set (S_U → Bool) := {ω | (m : ℝ) / 2 < (#(sampledSubset ω) : ℝ)}
        let badCode (c : ι → Bool) : Set (S_U → Bool) :=
          {ω | let cU := punctureWord U c
            let w := (oneThirdUnit : ℝ)⁻¹ * (hammingWeight (punctureWord (sampledSubset ω)
              (punctureWord S_U cU)) : ℝ) + (hammingWeight (punctureWord T_U cU) : ℝ)
            w < (1 - ε₀) * (hammingWeight cU : ℝ) ∨ (1 + ε₀) * (hammingWeight cU : ℝ) < w}
        let badUnion : Set (S_U → Bool) := badSize ∪ ⋃ c ∈ C, badCode c
        have hprob_size : μ.real badSize < 1 / 2 := by
          have hU_le : Fintype.card U ≤ m := by simpa [Fintype.card_coe] using hsupp_le
          let f_pad : S_U ↪ Fin m :=
            ⟨fun x ↦ Fin.castLE hU_le ((Fintype.equivFin U) x.1), fun x₁ x₂ h ↦
              Subtype.ext ((Fintype.equivFin U).injective (Fin.castLE_injective hU_le h))⟩
          have hcher : μ.real badSize ≤ Real.exp (-(m : ℝ) / 30) :=
            (coordBernoulli_card_gt_mono_inj f_pad (fun _ ↦ oneThirdUnit)
              (fun _ : Fin m ↦ oneThirdUnit) (fun _ ↦ le_rfl) ((m : ℝ) / 2)).trans
              (by simpa only [Fintype.card_fin] using
                chernoff_card_subsample_gt_half_const (ι := Fin m))
          have hexp : Real.exp (-(m : ℝ) / 30) < 1 / 2 := by
            have h37 : (37 : ℝ) ≤ m := by exact_mod_cast hm_ge37
            have hlog2 : Real.log 2 ≤ 1 := by
              linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
            calc Real.exp (-(m : ℝ) / 30) < Real.exp (-Real.log 2) :=
                  Real.exp_lt_exp.mpr (by linarith)
              _ = 1 / 2 := by rw [Real.exp_neg, Real.exp_log (by norm_num), one_div]
          exact hcher.trans_lt hexp
        have hprob_code : ∀ c ∈ C, μ.real (badCode c) < 1 / (2 * (#C : ℝ)) := by
          intro c hc
          let cU := punctureWord U c
          have hham_cU : hammingWeight cU = hammingWeight c :=
            hammingWeight_punctureWord_of_subset fun i hi ↦
              mem_codeSupp.mpr ⟨c, hc, mem_codewordSupp.mp hi⟩
          by_cases hwt_le : hammingWeight c ≤ d₀
          · have hsub_T : codewordSupp c ⊆ T := fun i hi ↦
              mem_codeSupp.mpr ⟨c, mem_codeLe.mpr ⟨hc, hwt_le⟩, mem_codewordSupp.mp hi⟩
            have hwS0 : hammingWeight (punctureWord S_U cU) = 0 := by
              rw [hammingWeight_eq_zero_iff]; ext x; by_contra hx
              have hxt : c x.1.1 = true := by simpa [cU] using hx
              exact (Disjoint.notMem_of_mem_left_finset hdisj_TS
                (hsub_T (mem_codewordSupp.mpr hxt))) (mem_filter.mp x.2).2
            have hwT_eq : hammingWeight (punctureWord T_U cU) = hammingWeight cU := by
              rw [hammingWeight_def, hammingWeight_def]
              exact card_bij (fun x _ ↦ x.1)
                (fun x hx ↦ mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hx).2⟩)
                (fun _ _ _ _ h ↦ Subtype.ext h)
                fun i hi ↦ ⟨⟨i, mem_filter.mpr ⟨mem_attach _ _,
                  hsub_T (mem_codewordSupp.mpr (mem_filter.mp hi).2)⟩⟩,
                  mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hi).2⟩, rfl⟩
            have hbad_empty : badCode c = ∅ := by
              ext ω; simp only [badCode, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
              have hsub0 : hammingWeight
                  (punctureWord (sampledSubset ω) (punctureWord S_U cU)) = 0 := by
                rw [hammingWeight_eq_zero_iff]; ext x
                simpa [cU] using congrFun (hammingWeight_eq_zero_iff.mp hwS0) x.1
              rw [hsub0, hwT_eq, Nat.cast_zero, mul_zero, zero_add]
              have : (0 : ℝ) ≤ hammingWeight cU := Nat.cast_nonneg _
              push Not; exact ⟨by nlinarith, by nlinarith⟩
            rw [hbad_empty, measureReal_empty]; positivity
          · push Not at hwt_le
            have hd0_lt : d₀_real < (hammingWeight c : ℝ) := by
              have h1 : (d₀ : ℝ) + 1 ≤ hammingWeight c := by exact_mod_cast hwt_le
              linarith [Nat.lt_floor_add_one d₀_real]
            have hcher := chernoff_hamming_subsample hdisj_U huniv_U
              (by norm_num : (0 : ℝ) < oneThirdUnit) cU hε₀_pos hε₀_lt1
            have hbound_lt : 2 * Real.exp (-ε₀ ^ 2 * (hammingWeight cU : ℝ) *
                (oneThirdUnit : ℝ) / 3) < 2 * Real.exp (-Real.logb 2 (4 * (#C : ℝ))) := by
              refine mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr ?_) (by norm_num)
              rw [hham_cU, coe_oneThirdUnit]
              have heq_log : ε₀ ^ 2 * d₀_real * (1 / 3 : ℝ) / 3 = Real.logb 2 (4 * (#C : ℝ)) := by
                dsimp only [d₀_real]; field_simp [hε₀_pos.ne']; ring
              have : 0 < ε₀ ^ 2 * (1 / 3 : ℝ) / 3 := by positivity
              nlinarith
            exact hcher.trans (hbound_lt.trans_le (two_exp_neg_logb_le hC_pos))
        have hprob_union : μ.real badUnion < 1 := by
          have h1 : μ.real badUnion ≤ μ.real badSize + ∑ c ∈ C, μ.real (badCode c) := by
            refine (measureReal_union_le badSize _).trans ?_
            gcongr
            exact measureReal_biUnion_finset_le C badCode
          have hsum_lt : (∑ c ∈ C, μ.real (badCode c)) < 1 / 2 :=
            calc (∑ c ∈ C, μ.real (badCode c))
                < ∑ _c ∈ C, (1 / (2 * (#C : ℝ))) := Finset.sum_lt_sum_of_nonempty hC_ne hprob_code
              _ = 1 / 2 := by
                have hcard_pos : (0 : ℝ) < #C := Nat.cast_pos.mpr hC_pos
                simp; field_simp [hcard_pos.ne']
          linarith
        have hgood_nonempty : (badUnionᶜ : Set (S_U → Bool)).Nonempty := by
          by_contra hempty
          rw [Set.not_nonempty_iff_eq_empty, Set.compl_empty_iff] at hempty
          have h1 : μ.real badUnion = 1 := by rw [hempty, probReal_univ]
          linarith
        obtain ⟨ω, hω⟩ := hgood_nonempty
        rw [Set.mem_compl_iff] at hω
        have hω_size : (#(sampledSubset ω) : ℝ) ≤ (m : ℝ) / 2 := by
          by_contra hlt; push Not at hlt; exact hω (Set.mem_union_left _ hlt)
        let S' : Finset ι := (sampledSubset ω).image fun x ↦ x.1.1
        have hS'_sub_S : S' ⊆ S := fun i hi ↦ by
          obtain ⟨x, _, rfl⟩ := mem_image.mp hi; exact (mem_filter.mp x.2).2
        have hS'_card : #S' ≤ m / 2 := by
          have h2 : (2 : ℝ) * (#S' : ℝ) ≤ m := by
            have := (Nat.cast_le.mpr (card_image_le (f := fun x : S_U ↦ x.1.1)
              (s := sampledSubset ω))).trans hω_size
            linarith
          have : 2 * #S' ≤ m := by exact_mod_cast h2
          omega
        have hT_image : T = T_U.image Subtype.val := by
          ext i
          simp only [T_U, mem_image, mem_filter, mem_attach, true_and, Subtype.exists]
          exact ⟨fun hi ↦ ⟨i, hT_sub_U hi, hi, rfl⟩, fun ⟨_, _, hi, hEq⟩ ↦ hEq ▸ hi⟩
        have hsplit_ι : ∀ c ∈ C,
            (1 - ε₀) * (hammingWeight c : ℝ) ≤
              3 * (hammingWeight (punctureWord S' c) : ℝ) + (hammingWeight (punctureWord T c) : ℝ) ∧
            3 * (hammingWeight (punctureWord S' c) : ℝ) + (hammingWeight (punctureWord T c) : ℝ) ≤
              (1 + ε₀) * (hammingWeight c : ℝ) := by
          intro c hc
          have hnot_bad : ω ∉ badCode c := fun hbad ↦
            hω (Set.mem_union_right _ (Set.mem_biUnion hc hbad))
          simp only [badCode, Set.mem_ofPred_eq, not_or, not_lt] at hnot_bad
          have hham_cU : hammingWeight (punctureWord U c) = hammingWeight c :=
            hammingWeight_punctureWord_of_subset fun i hi ↦
              mem_codeSupp.mpr ⟨c, hc, mem_codewordSupp.mp hi⟩
          let S'_U : Finset U := (sampledSubset ω).image Subtype.val
          have hS'_eq : S' = S'_U.image Subtype.val := by
            simp [S', S'_U, image_image, Function.comp_def]
          have hS_eq : hammingWeight (punctureWord (sampledSubset ω)
              (punctureWord S_U (punctureWord U c))) = hammingWeight (punctureWord S' c) :=
            (hammingWeight_punctureWord_subset_eq (sampledSubset ω) S'_U rfl
              (punctureWord U c)).trans (hammingWeight_punctureWord_subset_eq S'_U S' hS'_eq c)
          have hT_eq := hammingWeight_punctureWord_subset_eq T_U T hT_image c
          have h3 : (oneThirdUnit : ℝ)⁻¹ = 3 := by norm_num [coe_oneThirdUnit]
          rwa [hham_cU, h3, hS_eq, hT_eq] at hnot_bad
        let C' : Finset (S' → Bool) := punctureCode S' C
        have hC'_ne : C'.Nonempty :=
          let ⟨c, hc⟩ := hC_ne; ⟨punctureWord S' c, mem_punctureCode.mpr ⟨c, hc, rfl⟩⟩
        let ε' : ℝ := ε - 2 * ε₀
        have hε'_pos : 0 < ε' := by dsimp only [ε']; linarith
        have hε'_lt1 : ε' < 1 := by dsimp only [ε']; linarith
        have hcompose : ε₀ + ε' + ε₀ * ε' ≤ ε := by
          dsimp only [ε']; have : 0 ≤ ε₀ := hε₀_pos.le; nlinarith
        let m' := m / 2
        have hm'_lt : m' < m := Nat.div_lt_self hm_pos (by norm_num)
        have hsupp_C' : #(codeSupp C') ≤ m' :=
          (card_le_univ (codeSupp C')).trans_eq (Fintype.card_coe S') |>.trans hS'_card
        have hw'_ex : ∃ w' : S' → ℝ, IsCodeSparsifier C' ε' w' ∧
            (weightSuppCard w' : ℝ) ≤ 36 * (nrdCode C' : ℝ) * Real.logb 2 (4 * (#C' : ℝ)) *
              (Real.logb 2 (2 * (m' : ℝ))) ^ 3 / ε' ^ 2 := by
          rcases Nat.eq_zero_or_pos m' with hm'0 | hm'_pos
          · have hS'_empty : S' = ∅ := card_eq_zero.mp (by omega)
            refine ⟨fun _ ↦ 0, ⟨fun _ ↦ le_rfl, fun c' _ ↦ ?_⟩, ?_⟩
            · have hwt0 : hammingWeight c' = 0 := Nat.eq_zero_of_le_zero
                ((hammingWeight_le_card c').trans_eq
                  (by rw [Fintype.card_coe, hS'_empty, card_empty]))
              rw [hwt0, codeInner_zero_left]; simp
            · rw [weightSuppCard_zero, Nat.cast_zero, show 2 * (m' : ℝ) = 0 by simp [hm'0],
                Real.logb_zero, zero_pow (by norm_num), mul_zero, zero_div]
          · obtain ⟨w', hw', hcard_w'⟩ := exists_isCodeSparsifier_eq_sprCode C' hε'_pos.le
            have hih := ih_strong m' hm'_lt C' hC'_ne hsupp_C' hm'_pos hε'_pos hε'_lt1
            exact ⟨w', hw', by rwa [hcard_w']⟩
        obtain ⟨w', hw', hsupp_w'⟩ := hw'_ex
        have hlift := isCodeSparsifier_lift_split C (hdisj_TS.mono_right hS'_sub_S)
          (by norm_num : (0 : ℝ) < 1 / 3) hε₀_pos.le hε'_pos.le hε'_lt1.le hcompose
          (by simpa using hsplit_ι) hw'
        have hspr_le : (sprCode C ε : ℝ) ≤ (weightSuppCard w' : ℝ) + (#T : ℝ) := by
          exact_mod_cast (sprCode_le_of_isCodeSparsifier hlift.1).trans hlift.2
        have hd₀_nn : 0 ≤ d₀_real := by dsimp only [d₀_real]; positivity
        have hT_bound : (#T : ℝ) ≤ d₀_real * (nrdCode C : ℝ) := by
          calc (#T : ℝ) ≤ ((d₀ * nrdCode C : ℕ) : ℝ) :=
                Nat.cast_le.mpr (card_codeSupp_codeLe_le C d₀)
            _ = (d₀ : ℝ) * (nrdCode C : ℝ) := by push_cast; rfl
            _ ≤ d₀_real * (nrdCode C : ℝ) :=
                mul_le_mul_of_nonneg_right (Nat.floor_le hd₀_nn) (Nat.cast_nonneg _)
        have hT_rhs : d₀_real * (nrdCode C : ℝ) =
            36 * (nrdCode C : ℝ) * Real.logb 2 (4 * (#C : ℝ)) *
              (Real.logb 2 (2 * (m : ℝ))) ^ 2 / ε ^ 2 := by
          dsimp only [d₀_real, ε₀]; field_simp [hε0.ne']; ring
        have hlogm'_nn : 0 ≤ Real.logb 2 (2 * (m' : ℝ)) := by
          rcases Nat.eq_zero_or_pos m' with hm'0 | hm'_pos
          · rw [show 2 * (m' : ℝ) = 0 by simp [hm'0], Real.logb_zero]
          · have : (1 : ℝ) ≤ m' := Nat.one_le_cast.mpr hm'_pos
            exact Real.logb_nonneg (by norm_num) (by linarith)
        have hlogm'_bound : (Real.logb 2 (2 * (m' : ℝ))) ^ 3 ≤ (Real.logb 2 (m : ℝ)) ^ 3 := by
          rcases Nat.eq_zero_or_pos m' with hm'0 | hm'_pos
          · rw [show 2 * (m' : ℝ) = 0 by simp [hm'0], Real.logb_zero, zero_pow (by norm_num)]
            exact pow_nonneg (Real.logb_nonneg (by norm_num) hm_real) 3
          · have hm'1 : (1 : ℝ) ≤ m' := Nat.one_le_cast.mpr hm'_pos
            have hm'_le : 2 * (m' : ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.mul_div_le m 2
            exact pow_le_pow_left₀ hlogm'_nn
              (Real.logb_le_logb_of_le (by norm_num) (by linarith) hm'_le) 3
        have hlog2m_eq : Real.logb 2 (2 * (m : ℝ)) = Real.logb 2 (m : ℝ) + 1 := by
          rw [Real.logb_mul (by norm_num) (by linarith),
            Real.logb_self_eq_one (by norm_num), add_comm]
        have hlogm_pos : 0 < Real.logb 2 (m : ℝ) := by
          have : (37 : ℝ) ≤ m := by exact_mod_cast hm_ge37
          exact Real.logb_pos (by norm_num) (by linarith)
        have hε'_eq : ε' = ε * (Real.logb 2 (m : ℝ) / Real.logb 2 (2 * (m : ℝ))) := by
          dsimp only [ε', ε₀]; rw [hlog2m_eq]
          have hden : Real.logb 2 (m : ℝ) + 1 ≠ 0 := by linarith
          field_simp [hden]; ring
        have hw'_final : (weightSuppCard w' : ℝ) ≤
            36 * (nrdCode C : ℝ) * Real.logb 2 (4 * (#C : ℝ)) *
              (Real.logb 2 (2 * (m : ℝ))) ^ 2 * Real.logb 2 (m : ℝ) / ε ^ 2 := by
          have hC'_pos : (1 : ℝ) ≤ #C' := Nat.one_le_cast.mpr (card_pos.mpr hC'_ne)
          have hC'_pos_mul : (0 : ℝ) < 4 * (#C' : ℝ) := by linarith
          have hC'_le_C : 4 * (#C' : ℝ) ≤ 4 * (#C : ℝ) := by
            have hle : (#C' : ℝ) ≤ (#C : ℝ) := by exact_mod_cast card_punctureCode_le S' C
            linarith
          have hlogC' : Real.logb 2 (4 * (#C' : ℝ)) ≤ Real.logb 2 (4 * (#C : ℝ)) :=
            Real.logb_le_logb_of_le (by norm_num) hC'_pos_mul hC'_le_C
          have hnrd_C' : (nrdCode C' : ℝ) ≤ (nrdCode C : ℝ) := by
            exact_mod_cast nrdCode_punctureCode_le S' C
          have hlogC'_nn : 0 ≤ Real.logb 2 (4 * (#C' : ℝ)) :=
            Real.logb_nonneg (by norm_num) (by linarith)
          have hlogm'_pow_nn : 0 ≤ (Real.logb 2 (2 * (m' : ℝ))) ^ 3 := pow_nonneg hlogm'_nn 3
          have hnum_le : 36 * (nrdCode C' : ℝ) * Real.logb 2 (4 * (#C' : ℝ)) *
                (Real.logb 2 (2 * (m' : ℝ))) ^ 3 ≤
              36 * (nrdCode C : ℝ) * Real.logb 2 (4 * (#C : ℝ)) * (Real.logb 2 (m : ℝ)) ^ 3 := by
            gcongr
          refine hsupp_w'.trans ((div_le_div_of_nonneg_right hnum_le (sq_nonneg ε')).trans_eq ?_)
          rw [hε'_eq]
          have hden1 : Real.logb 2 (2 * (m : ℝ)) ≠ 0 := by linarith
          field_simp [hε0.ne', hden1, hlogm_pos.ne']
        calc (sprCode C ε : ℝ)
            ≤ (weightSuppCard w' : ℝ) + (#T : ℝ) := hspr_le
          _ ≤ 36 * (nrdCode C : ℝ) * Real.logb 2 (4 * (#C : ℝ)) *
                (Real.logb 2 (2 * (m : ℝ))) ^ 2 * Real.logb 2 (m : ℝ) / ε ^ 2 +
              36 * (nrdCode C : ℝ) * Real.logb 2 (4 * (#C : ℝ)) *
                (Real.logb 2 (2 * (m : ℝ))) ^ 2 / ε ^ 2 :=
              add_le_add hw'_final (hT_bound.trans_eq hT_rhs)
          _ = 36 * (nrdCode C : ℝ) * Real.logb 2 (4 * (#C : ℝ)) *
                (Real.logb 2 (2 * (m : ℝ))) ^ 2 * (Real.logb 2 (m : ℝ) + 1) / ε ^ 2 := by ring
          _ = 36 * (nrdCode C : ℝ) * Real.logb 2 (4 * (#C : ℝ)) *
                (Real.logb 2 (2 * (m : ℝ))) ^ 3 / ε ^ 2 := by rw [← hlog2m_eq]; ring

/-- **Theorem 3.1 (`thm:nrd-spr-warmup`, precise inequality)**: for any nonempty code
`C : Finset (ι → Bool)` on a coordinate type of positive cardinality `m = Fintype.card ι > 0` and
any `ε ∈ (0, 1)`, `SPR(C, ε) ≤ 36 * NRD(C) * log_2(4|C|) * log_2^3(2m) / ε^2`. -/
theorem sprCode_le_warmup {ι : Type*} [Fintype ι]
    (C : Finset (ι → Bool)) (hC : C.Nonempty) (hm : 0 < Fintype.card ι)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    (sprCode C ε : ℝ) ≤ 36 * (nrdCode C : ℝ) * Real.logb 2 (4 * (#C : ℝ)) *
      (Real.logb 2 (2 * (Fintype.card ι : ℝ))) ^ 3 / ε ^ 2 :=
  warmup_sprCode_aux (Fintype.card ι) C hC (card_le_univ _) hm hε0 hε1

/-- **Theorem 3.1 (`thm:nrd-spr-warmup`, asymptotic bound)**: there exists `K > 0` such that for
every nonempty code `C : Finset (Fin m → Bool)` with `m > 0` and every `ε ∈ (0, 1)`,
`SPR(C, ε) ≤ K * NRD(C) * log_2(4|C|) * log_2^3(2m) / ε^2`. -/
theorem sprCode_warmup_bound :
    ∃ K : ℝ, 0 < K ∧ ∀ (m : ℕ) (C : Finset (Fin m → Bool)), C.Nonempty → 0 < m →
      ∀ ε : ℝ, 0 < ε → ε < 1 →
        (sprCode C ε : ℝ) ≤ K * (nrdCode C : ℝ) * Real.logb 2 (4 * (#C : ℝ)) *
          (Real.logb 2 (2 * (m : ℝ))) ^ 3 / ε ^ 2 :=
  ⟨36, by norm_num, fun m C hC hm ε hε0 hε1 ↦ by
    simpa only [Fintype.card_fin] using sprCode_le_warmup C hC (by simpa using hm) hε0 hε1⟩

/-- **Section 3 Remark (CSP Warmup Sparsifier)**: for every predicate `R ⊆ D^r` on a finite domain
`D` with `2 ≤ |D|`, `r ≥ 1`, `n ≥ 1`, and `ε ∈ (0, 1)`,
`SPR(R, n, ε) ≤ 36 * n * NRD(Rᶜ, n) * log_2(4|D|) * (r * log_2(2n))^3 / ε^2`. -/
theorem sprCSP_warmup_bound {r n : ℕ} {D : Type*} [Fintype D]
    (R : Set (Fin r → D)) (hr : 1 ≤ r) (hn : 1 ≤ n) (hD : 2 ≤ Fintype.card D)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    (sprCSP R n ε : ℝ) ≤ 36 * (n : ℝ) * (nrdCSP Rᶜ n : ℝ) * Real.logb 2 (4 * (Fintype.card D : ℝ)) *
      ((r : ℝ) * Real.logb 2 (2 * (n : ℝ))) ^ 3 / ε ^ 2 := by
  classical
  rw [sprCSP_def]
  obtain ⟨Ψ, -, hsup⟩ := exists_mem_eq_sup (Finset.univ : Finset (Finset (Fin r → Fin n)))
    ⟨∅, mem_univ ∅⟩ (fun Ψ ↦ sprCSPInstance R Ψ ε)
  rw [hsup, sprCSPInstance_eq_sprCode_satCode]
  have hn_real : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
  have hD_real : (2 : ℝ) ≤ Fintype.card D := Nat.ofNat_le_cast.mpr hD
  have hlogD_nn : 0 ≤ Real.logb 2 (4 * (Fintype.card D : ℝ)) :=
    Real.logb_nonneg (by norm_num) (by linarith)
  have hlog2n_nn : 0 ≤ Real.logb 2 (2 * (n : ℝ)) :=
    Real.logb_nonneg (by norm_num) (by linarith)
  by_cases hΨ : Ψ.Nonempty
  · have hm_pos : 0 < Fintype.card Ψ := by rw [Fintype.card_coe]; exact card_pos.mpr hΨ
    have hC_ne : (satCode R Ψ).Nonempty := ⟨satCodeword R Ψ (fun _ ↦ (Fintype.equivFin D).symm
      ⟨0, by omega⟩), mem_satCode.mpr ⟨_, rfl⟩⟩
    have hspr := sprCode_le_warmup (satCode R Ψ) hC_ne hm_pos hε0 hε1
    have hnrd_le : (nrdCode (satCode R Ψ) : ℝ) ≤ (nrdCSP Rᶜ n : ℝ) := by
      rw [← nrdCSPInstance_compl_eq_nrdCode_satCode R Ψ, nrdCSP_eq_sup_nrdCSPInstance]
      exact_mod_cast le_sup (f := nrdCSPInstance Rᶜ) (mem_univ Ψ)
    have hcard_C : #(satCode R Ψ) ≤ (Fintype.card D) ^ n := by
      rw [satCode_def]; exact card_image_le.trans (by simp)
    have hlogC_le : Real.logb 2 (4 * (#(satCode R Ψ) : ℝ)) ≤
        (n : ℝ) * Real.logb 2 (4 * (Fintype.card D : ℝ)) := by
      have hpow4 : (4 : ℝ) ≤ (4 : ℝ) ^ n := by
        simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 4) hn
      have h4C_le : 4 * (#(satCode R Ψ) : ℝ) ≤ (4 * (Fintype.card D : ℝ)) ^ n := by
        have h1 : (#(satCode R Ψ) : ℝ) ≤ (Fintype.card D : ℝ) ^ n := by exact_mod_cast hcard_C
        calc 4 * (#(satCode R Ψ) : ℝ) ≤ 4 * (Fintype.card D : ℝ) ^ n := by linarith
          _ ≤ (4 : ℝ) ^ n * (Fintype.card D : ℝ) ^ n :=
              mul_le_mul_of_nonneg_right hpow4 (pow_nonneg (Nat.cast_nonneg _) n)
          _ = (4 * (Fintype.card D : ℝ)) ^ n := (mul_pow 4 (Fintype.card D : ℝ) n).symm
      have hC_pos : (0 : ℝ) < #(satCode R Ψ) := Nat.cast_pos.mpr (card_pos.mpr hC_ne)
      exact (Real.logb_le_logb_of_le (by norm_num) (by positivity) h4C_le).trans_eq
        (Real.logb_pow 2 (4 * (Fintype.card D : ℝ)) n)
    have hlogm_le : (Real.logb 2 (2 * (Fintype.card Ψ : ℝ))) ^ 3 ≤
        ((r : ℝ) * Real.logb 2 (2 * (n : ℝ))) ^ 3 := by
      have hpow2 : (2 : ℝ) ≤ (2 : ℝ) ^ r := by
        simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hr
      have hm_le_nr : (Fintype.card Ψ : ℝ) ≤ (n : ℝ) ^ r := by
        rw [Fintype.card_coe]; exact_mod_cast (by simpa using card_le_univ Ψ)
      have h2m_le : 2 * (Fintype.card Ψ : ℝ) ≤ (2 * (n : ℝ)) ^ r := by
        calc 2 * (Fintype.card Ψ : ℝ) ≤ 2 * (n : ℝ) ^ r := by linarith
          _ ≤ (2 : ℝ) ^ r * (n : ℝ) ^ r :=
              mul_le_mul_of_nonneg_right hpow2 (pow_nonneg (Nat.cast_nonneg _) r)
          _ = (2 * (n : ℝ)) ^ r := (mul_pow 2 (n : ℝ) r).symm
      have hm_real_pos : (0 : ℝ) < Fintype.card Ψ := Nat.cast_pos.mpr hm_pos
      have hlog1 : Real.logb 2 (2 * (Fintype.card Ψ : ℝ)) ≤
          (r : ℝ) * Real.logb 2 (2 * (n : ℝ)) :=
        (Real.logb_le_logb_of_le (by norm_num) (by positivity) h2m_le).trans_eq
          (Real.logb_pow 2 (2 * (n : ℝ)) r)
      have hlog_nn : 0 ≤ Real.logb 2 (2 * (Fintype.card Ψ : ℝ)) :=
        Real.logb_nonneg (by norm_num) (by
          have : (1 : ℝ) ≤ Fintype.card Ψ := Nat.one_le_cast.mpr hm_pos; linarith)
      exact pow_le_pow_left₀ hlog_nn hlog1 3
    have hlogC_nn : 0 ≤ Real.logb 2 (4 * (#(satCode R Ψ) : ℝ)) :=
      Real.logb_nonneg (by norm_num) (by
        have : (1 : ℝ) ≤ #(satCode R Ψ) := Nat.one_le_cast.mpr (card_pos.mpr hC_ne); linarith)
    have hlogm_nn : 0 ≤ (Real.logb 2 (2 * (Fintype.card Ψ : ℝ))) ^ 3 :=
      pow_nonneg (Real.logb_nonneg (by norm_num) (by
        have : (1 : ℝ) ≤ Fintype.card Ψ := Nat.one_le_cast.mpr hm_pos; linarith)) 3
    refine hspr.trans (div_le_div_of_nonneg_right ?_ (sq_nonneg ε))
    have h1 : 36 * (nrdCode (satCode R Ψ) : ℝ) * Real.logb 2 (4 * (#(satCode R Ψ) : ℝ)) ≤
        36 * (n : ℝ) * (nrdCSP Rᶜ n : ℝ) * Real.logb 2 (4 * (Fintype.card D : ℝ)) := by
      have ha : 36 * (nrdCode (satCode R Ψ) : ℝ) ≤ 36 * (nrdCSP Rᶜ n : ℝ) := by linarith
      have hb := mul_le_mul ha hlogC_le hlogC_nn (by positivity)
      linarith
    exact mul_le_mul h1 hlogm_le hlogm_nn (by positivity)
  · rw [not_nonempty_iff_eq_empty.mp hΨ]
    have h0 : sprCode (satCode R (∅ : Finset (Fin r → Fin n))) ε = 0 := by
      simpa using sprCode_le_card (satCode R (∅ : Finset (Fin r → Fin n))) ε
    rw [h0, Nat.cast_zero]
    have hnrd_nn : (0 : ℝ) ≤ nrdCSP Rᶜ n := Nat.cast_nonneg _
    have hr_nn : (0 : ℝ) ≤ r := Nat.cast_nonneg r
    positivity

end WarmupSparsifier

end Papers.arxiv_2411_03451
