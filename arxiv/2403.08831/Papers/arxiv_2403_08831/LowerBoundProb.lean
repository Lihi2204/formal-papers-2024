module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Ishaq Aden-Ali, Mikael Møller Høgsgaard,
Kasper Green Larsen, Nikita Zhivotovskiy, "Majority-of-Three: The Simplest Optimal Learner?",
arXiv:2403.08831 (v1), https://arxiv.org/abs/2403.08831v1. Original paper copyright (c) 2024
the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Probability.Concentration.GeometricSum
public import Papers.arxiv_2403_08831.LowerBoundClass

import Mathlib.Analysis.Complex.ExponentialBounds
import TauCeti.MeasureTheory.Constructions.Pi

/-!
# Coupon-Collector Geometric Coupling and Lower Bound for Simon's Majority-of-Three

Probabilistic coupon-collector recurrence coupling, Janson geometric-sum lower-tail estimates, and
the high-probability $\Omega((d / n) \log(\log(n / d)))$ generalization error lower bound for
Simon's prefix Majority-of-Three learner under standard Lean axioms:

1. **Exact coupon-collector recurrence coupling**: for any probability space $(\Omega, P)$ and
   $R$ pairwise-disjoint measurable cells $B_a$ of equal measure $P(B_a) = q > 0$, exact identity
   equating $\Pr_{S \sim P^m}[\text{hit} \ge R - d + 1]$ with
   $\Pr[\sum_{t = 0}^{R - d} Y_t \le m]$ for independent $Y_t \sim \mathrm{Geom}_1((R - t) q)$,
   and deduced empty-cell lower bound
   $\Pr_{S \sim P^m}[\text{empty} \ge d] \ge \Pr[\sum_{t = 0}^{R - d - 1} Y_t \ge m]$.
2. **Geometric-sum concentration for coarse and fine empty-interval events**: concrete parameter
   `lowerBoundConst`, harmonic-sum bounds, and Janson lower tails at $\lambda = 1/4$ establishing
   $\Pr[|L_2(S_1)| = d] \ge \sqrt{2/3}$, $\Pr[E_2 \mid E_1] \ge \sqrt{2/3}$, and
   $\Pr[|L_1(S_1, S_2)| = d] \ge 2/3$.
3. **Suboptimality of Simon's Majority-of-Three**: explicit-witness and existential formulations
   of the $\Omega((d / n) \log(\log(n / d)))$ PAC error lower bound with probability at least
   $2/3$ for $6 \mid n$, in both total-sample-size-$n$ ($S_i \sim P^{n / 3}$) and
   sub-sample-size-$n$ ($S_i \sim P^n$) conventions, with `truncLog` for all $1 \le d \le n$ and
   with `Real.logb 2` for $2 d < n$.

## Main declarations

- `couponStageParam`, `hitCells`, `emptyCells`, `mul_cell_prob_le_one`,
  `coupon_collector_hit_ge_eq_geom_sum_le`, `coupon_collector_empty_ge_eq_geom_sum_gt`,
  `coupon_collector_empty_ge_geom_sum`.
- `lowerBoundConst`, `eventE1`, `eventE2`, `coupon_geom_sum_ge_sqrt_two_thirds_of_bounds`,
  `fine_coupon_geom_sum_ge_sqrt_two_thirds`, `coarse_coupon_geom_sum_ge_sqrt_two_thirds`,
  `prob_card_L2Set_ge_sqrt_two_thirds`, `cond_prob_eventE2_given_eventE1_ge_sqrt_two_thirds`,
  `prob_card_L1Set_appendSample_ge_two_thirds`.
- `lowerBoundRateConst`, `rate_lowerBound_totalSample_truncLog`,
  `rate_lowerBound_subSample_truncLog`,
  `simonMajOfThree_badIntervalERM_lowerBound_totalSample_truncLog`,
  `simonMajOfThree_badIntervalERM_lowerBound_totalSample_log2`,
  `simonMajOfThree_badIntervalERM_lowerBound_subSample_truncLog`,
  `simonMajOfThree_badIntervalERM_lowerBound_subSample_log2`,
  `simon_majority_lower_bound_totalSample_truncLog`, `simon_majority_lower_bound_totalSample`,
  `simon_majority_lower_bound_truncLog`, `simon_majority_lower_bound`.

## Source correspondence

- `\label{thm:lowerbound}` (`intro.tex:104-110`, `lowerbound.tex:10, 80-121`):
  `coupon_collector_empty_ge_geom_sum`, `prob_card_L2Set_ge_sqrt_two_thirds`,
  `cond_prob_eventE2_given_eventE1_ge_sqrt_two_thirds`,
  `prob_card_L1Set_appendSample_ge_two_thirds`, `simon_majority_lower_bound_totalSample_truncLog`,
  `simon_majority_lower_bound_totalSample`, `simon_majority_lower_bound_truncLog`,
  `simon_majority_lower_bound`.
- `\label{app:proof_sum_geometric}`,
  `\label{eq:coup12}` (`AppendixB.tex:1-40`): `lowerBoundConst`,
  `coupon_geom_sum_ge_sqrt_two_thirds_of_bounds`, `fine_coupon_geom_sum_ge_sqrt_two_thirds`,
  `coarse_coupon_geom_sum_ge_sqrt_two_thirds`.
-/

public section
noncomputable section

namespace Papers.arxiv_2403_08831

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal ProbabilityTheory Topology

/-! ### 1. Exact Coupon-Collector Recurrence Coupling -/

/-- Success probability parameter $((R - t) q) \in [0, 1]$ for stage $t$ of a coupon-collector
process over $R$ disjoint cells of equal probability $q \ge 0$ with $R q \le 1$. -/
def couponStageParam (R : ℕ) (q : ℝ) (hq0 : 0 ≤ q) (hRq : (R : ℝ) * q ≤ 1) (t : ℕ) :
    unitInterval :=
  ⟨((R - t : ℕ) : ℝ) * q, ⟨mul_nonneg (Nat.cast_nonneg _) hq0,
    (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le R t) hq0).trans hRq⟩⟩

theorem couponStageParam_def (R : ℕ) (q : ℝ) (hq0 : 0 ≤ q) (hRq : (R : ℝ) * q ≤ 1) (t : ℕ) :
    couponStageParam R q hq0 hRq t = ⟨((R - t : ℕ) : ℝ) * q, ⟨mul_nonneg (Nat.cast_nonneg _) hq0,
      (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le R t) hq0).trans hRq⟩⟩ := by rfl

@[simp, grind =] theorem coe_couponStageParam (R : ℕ) (q : ℝ) (hq0 : 0 ≤ q)
    (hRq : (R : ℝ) * q ≤ 1) (t : ℕ) :
    ((couponStageParam R q hq0 hRq t : unitInterval) : ℝ) = ((R - t : ℕ) : ℝ) * q := by rfl

theorem couponStageParam_ne_zero {R : ℕ} {q : ℝ} (hq : 0 < q) (hRq : (R : ℝ) * q ≤ 1) {t : ℕ}
    (ht : t < R) : couponStageParam R q hq.le hRq t ≠ 0 := fun h0 ↦ by
  have hval : ((R - t : ℕ) : ℝ) * q = 0 := congrArg Subtype.val h0
  linarith [mul_pos (Nat.cast_pos.mpr (Nat.sub_pos_of_lt ht)) hq]

/-- Distinct cells $a \in \mathrm{Fin}\,R$ hit by at least one draw of $S$. -/
def hitCells {Ω : Type*} {R m : ℕ} (B : Fin R → Set Ω) (S : Fin m → Ω) : Finset (Fin R) :=
  @Finset.filter (Fin R) (fun a ↦ ∃ r : Fin m, S r ∈ B a) (Classical.decPred _) Finset.univ

theorem hitCells_def {Ω : Type*} {R m : ℕ} (B : Fin R → Set Ω) (S : Fin m → Ω) :
    hitCells B S = @Finset.filter (Fin R) (fun a ↦ ∃ r : Fin m, S r ∈ B a) (Classical.decPred _)
      Finset.univ := by rfl

@[simp, grind =] theorem mem_hitCells_iff {Ω : Type*} {R m : ℕ} {B : Fin R → Set Ω}
    {S : Fin m → Ω} {a : Fin R} : a ∈ hitCells B S ↔ ∃ r : Fin m, S r ∈ B a := by
  rw [hitCells_def, @Finset.mem_filter]; simp

/-- Distinct cells $a \in \mathrm{Fin}\,R$ left empty by all draws of $S$. -/
def emptyCells {Ω : Type*} {R m : ℕ} (B : Fin R → Set Ω) (S : Fin m → Ω) : Finset (Fin R) :=
  @Finset.filter (Fin R) (fun a ↦ ∀ r : Fin m, S r ∉ B a) (Classical.decPred _) Finset.univ

theorem emptyCells_def {Ω : Type*} {R m : ℕ} (B : Fin R → Set Ω) (S : Fin m → Ω) :
    emptyCells B S = @Finset.filter (Fin R) (fun a ↦ ∀ r : Fin m, S r ∉ B a) (Classical.decPred _)
      Finset.univ := by rfl

@[simp, grind =] theorem mem_emptyCells_iff {Ω : Type*} {R m : ℕ} {B : Fin R → Set Ω}
    {S : Fin m → Ω} {a : Fin R} : a ∈ emptyCells B S ↔ ∀ r : Fin m, S r ∉ B a := by
  rw [emptyCells_def, @Finset.mem_filter]; simp

/-- Total probability bound $R q \le 1$ for $R$ pairwise-disjoint measurable cells of equal
measure $q$. -/
theorem mul_cell_prob_le_one {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {R : ℕ} (B : Fin R → Set Ω)
    (hB_meas : ∀ a : Fin R, MeasurableSet (B a))
    (hB_disj : (Set.univ : Set (Fin R)).PairwiseDisjoint B) {q : ℝ}
    (hB_prob : ∀ a : Fin R, P.real (B a) = q) : (R : ℝ) * q ≤ 1 := by
  have hdisj : ((Finset.univ : Finset (Fin R)) : Set (Fin R)).PairwiseDisjoint B :=
    fun a _ b _ hab ↦ hB_disj trivial trivial hab
  have hsum : P.real (⋃ a ∈ (Finset.univ : Finset (Fin R)), B a) = (R : ℝ) * q := by
    rw [Measure.real, measure_biUnion_finset hdisj (fun a _ ↦ hB_meas a),
      ENNReal.toReal_sum (fun a _ ↦ measure_ne_top P (B a)),
      Finset.sum_congr rfl (f := fun a ↦ (P (B a)).toReal) (fun a _ ↦ hB_prob a),
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [← hsum]; exact (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ

section CouponCollectorCoupling

private lemma pi_finCons_real_apply {α : Type*} [MeasurableSpace α] (μ₀ : Measure α)
    [IsProbabilityMeasure μ₀] {s : ℕ} (ν : Fin s → Measure α) [∀ j, IsProbabilityMeasure (ν j)]
    {E : Set (Fin (s + 1) → α)} (hE : MeasurableSet E) :
    (Measure.pi (@Fin.cons s (fun _ ↦ Measure α) μ₀ ν)).real E =
      (μ₀.prod (Measure.pi ν)).real
        {p : α × (Fin s → α) | @Fin.cons s (fun _ ↦ α) p.1 p.2 ∈ E} := by
  let μ : Fin (s + 1) → Measure α := @Fin.cons s (fun _ ↦ Measure α) μ₀ ν
  let _ : ∀ i : Fin (s + 1), IsProbabilityMeasure (μ i) :=
    Fin.cases (by simpa [μ] using ‹IsProbabilityMeasure μ₀›)
      (fun j ↦ by simpa [μ] using inferInstanceAs (IsProbabilityMeasure (ν j)))
  let consPair : α × (Fin s → α) → Fin (s + 1) → α := fun p ↦ @Fin.cons s (fun _ ↦ α) p.1 p.2
  have hfun : ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (s + 1) ↦ α) 0).symm :
      α × (Fin s → α) → Fin (s + 1) → α) = consPair := by
    ext p i; rw [MeasurableEquiv.piFinSuccAbove_zero_symm_apply_eq_cons]
  have hdom : (μ 0).prod (Measure.pi fun j : Fin s ↦ μ (Fin.succAbove 0 j)) =
      μ₀.prod (Measure.pi ν) := by simp only [μ, Fin.cons_zero, Fin.succAbove_zero, Fin.cons_succ]
  have hmap : (μ₀.prod (Measure.pi ν)).map consPair = Measure.pi μ := by
    have hm := (measurePreserving_piFinSuccAbove μ 0).symm.map_eq; rwa [hfun, hdom] at hm
  have hmeas : Measurable consPair :=
    hfun ▸ (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (s + 1) ↦ α) 0).symm.measurable
  change (Measure.pi μ).real E = _; rw [← hmap, map_measureReal_apply hmeas hE]; rfl

private def hitOutsideFinset {Ω : Type*} {R : ℕ} (B : Fin R → Set Ω) (U : Finset (Fin R))
    {k : ℕ} (S : Fin k → Ω) : Finset (Fin R) :=
  @Finset.filter (Fin R) (fun a ↦ a ∉ U ∧ ∃ r : Fin k, S r ∈ B a) (Classical.decPred _)
    Finset.univ

private lemma mem_hitOutsideFinset_iff {Ω : Type*} {R : ℕ} (B : Fin R → Set Ω)
    (U : Finset (Fin R)) {k : ℕ} (S : Fin k → Ω) (a : Fin R) :
    a ∈ hitOutsideFinset B U S ↔ a ∉ U ∧ ∃ r : Fin k, S r ∈ B a := by
  dsimp [hitOutsideFinset]; rw [@Finset.mem_filter]; simp

private def hitMoreEvent {Ω : Type*} {R : ℕ} (B : Fin R → Set Ω) (K : ℕ) (U : Finset (Fin R))
    (k : ℕ) : Set (Fin k → Ω) :=
  {S : Fin k → Ω | K + 1 - U.card ≤ (hitOutsideFinset B U S).card}

private lemma measurableSet_hitMoreEvent {Ω : Type*} [MeasurableSpace Ω] {R : ℕ}
    (B : Fin R → Set Ω) (hB_meas : ∀ a : Fin R, MeasurableSet (B a)) (K : ℕ)
    (U : Finset (Fin R)) (k : ℕ) : MeasurableSet (hitMoreEvent B K U k) := by
  classical
  have hmem : ∀ a : Fin R, MeasurableSet {S : Fin k → Ω | a ∈ hitOutsideFinset B U S} :=
    fun a ↦ by
      by_cases ha : a ∈ U
      · rw [show {S : Fin k → Ω | a ∈ hitOutsideFinset B U S} = ∅ by
          ext S; simp [mem_hitOutsideFinset_iff, ha]]; exact MeasurableSet.empty
      · rw [show {S : Fin k → Ω | a ∈ hitOutsideFinset B U S} =
            ⋃ r : Fin k, (fun S : Fin k → Ω ↦ S r) ⁻¹' B a by
          ext S; simp [mem_hitOutsideFinset_iff, ha]]
        exact MeasurableSet.iUnion fun r ↦ (measurable_pi_apply r) (hB_meas a)
  have heq : hitMoreEvent B K U k = ⋃ t : {t : Finset (Fin R) // K + 1 - U.card ≤ t.card},
      ⋂ a : Fin R, if a ∈ t.1 then {S | a ∈ hitOutsideFinset B U S}
        else {S | a ∉ hitOutsideFinset B U S} := by
    ext S; simp only [hitMoreEvent, Set.mem_ofPred_eq, mem_iUnion, mem_iInter]
    refine ⟨fun hc ↦ ⟨⟨hitOutsideFinset B U S, hc⟩,
      fun a ↦ by split_ifs with ha <;> exact ha⟩, ?_⟩
    rintro ⟨⟨t, ht⟩, hall⟩; suffices hitOutsideFinset B U S = t by rwa [this]
    ext a; specialize hall a; by_cases ha : a ∈ t
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd ha h] at hall; exact ⟨fun _ ↦ ha, fun _ ↦ hall⟩
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h ha] at hall
      exact ⟨fun h ↦ absurd h hall, fun h ↦ absurd h ha⟩
  rw [heq]; refine MeasurableSet.iUnion fun _ ↦ MeasurableSet.iInter fun a ↦ ?_
  split_ifs
  · exact hmem a
  · exact (hmem a).compl

private lemma hitOutsideFinset_cons_of_miss {Ω : Type*} {R : ℕ} (B : Fin R → Set Ω)
    (U : Finset (Fin R)) {k : ℕ} {x : Ω} (hx : ∀ a : Fin R, a ∉ U → x ∉ B a) (S' : Fin k → Ω) :
    hitOutsideFinset B U (Fin.cons x S') = hitOutsideFinset B U S' := by
  ext a; simp only [mem_hitOutsideFinset_iff, Fin.exists_fin_succ, Fin.cons_zero, Fin.cons_succ]
  exact and_congr_right fun haU ↦ ⟨fun h ↦ h.resolve_left (hx a haU), Or.inr⟩

private lemma hitOutsideFinset_cons_of_hit {Ω : Type*} {R : ℕ} (B : Fin R → Set Ω)
    (hB_disj : (Set.univ : Set (Fin R)).PairwiseDisjoint B) (U : Finset (Fin R)) {a₀ : Fin R}
    (ha₀ : a₀ ∉ U) {k : ℕ} {x : Ω} (hx : x ∈ B a₀) (S' : Fin k → Ω) :
    hitOutsideFinset B U (Fin.cons x S') = insert a₀ (hitOutsideFinset B (insert a₀ U) S') := by
  ext a; simp only [mem_hitOutsideFinset_iff, Finset.mem_insert, Fin.exists_fin_succ,
    Fin.cons_zero, Fin.cons_succ]
  by_cases ha : a = a₀
  · subst ha; simp [ha₀, hx]
  · have hxna : x ∉ B a := fun hxa ↦
      Set.disjoint_left.mp (hB_disj trivial trivial (Ne.symm ha)) hx hxa
    simp [ha, hxna]

private lemma sample_hitMore_step {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {R : ℕ} (B : Fin R → Set Ω) (hB_meas : ∀ a, MeasurableSet (B a))
    (hB_disj : (Set.univ : Set (Fin R)).PairwiseDisjoint B) {q : ℝ}
    (hB_prob : ∀ a, P.real (B a) = q) {K : ℕ} {U : Finset (Fin R)} (hU : U.card ≤ K) (k : ℕ) :
    (iidSampleMeasure P (k + 1)).real (hitMoreEvent B K U (k + 1)) =
      (1 - ((R - U.card : ℕ) : ℝ) * q) * (iidSampleMeasure P k).real (hitMoreEvent B K U k) +
        ∑ a₀ ∈ Finset.univ \ U,
          q * (iidSampleMeasure P k).real (hitMoreEvent B K (insert a₀ U) k) := by
  have hcons : @Fin.cons k (fun _ ↦ Measure Ω) P (fun _ ↦ P) = fun _ : Fin (k + 1) ↦ P := by
    ext i; exact Fin.cases rfl (fun _ ↦ rfl) i
  rw [iidSampleMeasure_def, ← hcons, pi_finCons_real_apply P (fun _ : Fin k ↦ P)
    (measurableSet_hitMoreEvent B hB_meas K U (k + 1)), ← iidSampleMeasure_def P k]
  let rem : Finset (Fin R) := Finset.univ \ U
  let unionRem : Set Ω := ⋃ a₀ ∈ rem, B a₀
  have hrem_disj : (rem : Set (Fin R)).PairwiseDisjoint B :=
    fun a _ b _ h ↦ hB_disj trivial trivial h
  have hunion_meas : MeasurableSet unionRem :=
    Finset.measurableSet_biUnion rem fun a _ ↦ hB_meas a
  have hmiss_prob : P.real unionRemᶜ = 1 - ((R - U.card : ℕ) : ℝ) * q := by
    rw [probReal_compl_eq_one_sub hunion_meas, Measure.real,
      measure_biUnion_finset hrem_disj (fun a _ ↦ hB_meas a),
      ENNReal.toReal_sum (fun a _ ↦ measure_ne_top P (B a)),
      Finset.sum_congr rfl (f := fun a ↦ (P (B a)).toReal) (fun a _ ↦ hB_prob a),
      Finset.sum_const, show rem.card = R - U.card by
        simp [rem, Finset.card_sdiff_of_subset (Finset.subset_univ U)], nsmul_eq_mul]
  let W_miss : Set (Ω × (Fin k → Ω)) := unionRemᶜ ×ˢ hitMoreEvent B K U k
  let W_hit (a₀ : Fin R) : Set (Ω × (Fin k → Ω)) := B a₀ ×ˢ hitMoreEvent B K (insert a₀ U) k
  have hdecomp :
      {p : Ω × (Fin k → Ω) | @Fin.cons k (fun _ ↦ Ω) p.1 p.2 ∈ hitMoreEvent B K U (k + 1)} =
        W_miss ∪ ⋃ a₀ ∈ rem, W_hit a₀ := by
    ext ⟨x, S'⟩; simp only [Set.mem_ofPred_eq, mem_union, mem_iUnion, Set.mem_prod, W_miss, W_hit]
    by_cases hx : x ∈ unionRem
    · obtain ⟨a₀, ha₀_rem, hxa₀⟩ := Set.mem_iUnion₂.mp hx
      have ha₀U : a₀ ∉ U := (Finset.mem_sdiff.mp ha₀_rem).2
      have hout := hitOutsideFinset_cons_of_hit B hB_disj U ha₀U hxa₀ S'
      have ha₀_out : a₀ ∉ hitOutsideFinset B (insert a₀ U) S' := fun hm ↦
        ((mem_hitOutsideFinset_iff B (insert a₀ U) S' a₀).mp hm).1 (Finset.mem_insert_self a₀ U)
      have hiff : Fin.cons x S' ∈ hitMoreEvent B K U (k + 1) ↔
          S' ∈ hitMoreEvent B K (insert a₀ U) k := by
        simp only [hitMoreEvent, Set.mem_ofPred_eq, hout, Finset.card_insert_of_notMem ha₀_out,
          Finset.card_insert_of_notMem ha₀U]; omega
      rw [hiff]; refine ⟨fun hS' ↦ Or.inr ⟨a₀, ha₀_rem, hxa₀, hS'⟩, ?_⟩
      rintro (⟨hxm, _⟩ | ⟨a₁, _, hxa₁, hS'⟩); · exact absurd hx hxm
      obtain rfl : a₁ = a₀ := by
        by_contra hne; exact Set.disjoint_left.mp (hB_disj trivial trivial hne) hxa₁ hxa₀
      exact hS'
    · have hout := hitOutsideFinset_cons_of_miss B U
        (fun a haU hxa ↦ hx (mem_biUnion (Finset.mem_sdiff.mpr ⟨Finset.mem_univ a, haU⟩) hxa)) S'
      rw [show (Fin.cons x S' ∈ hitMoreEvent B K U (k + 1) ↔ S' ∈ hitMoreEvent B K U k) by
        simp only [hitMoreEvent, Set.mem_ofPred_eq, hout]]
      exact ⟨fun hS' ↦ Or.inl ⟨hx, hS'⟩,
        fun h ↦ h.elim And.right fun ⟨a₁, ha₁, hxa₁, _⟩ ↦ absurd (mem_biUnion ha₁ hxa₁) hx⟩
  have hW_meas : ∀ a₀ ∈ rem, MeasurableSet (W_hit a₀) := fun a₀ _ ↦
    (hB_meas a₀).prod (measurableSet_hitMoreEvent B hB_meas K (insert a₀ U) k)
  have hW_disj : (rem : Set (Fin R)).PairwiseDisjoint W_hit := fun a₁ _ a₂ _ hne ↦
    Set.disjoint_left.mpr fun p hp₁ hp₂ ↦
      Set.disjoint_left.mp (hB_disj trivial trivial hne) hp₁.1 hp₂.1
  have hdisj_top : Disjoint W_miss (⋃ a₀ ∈ rem, W_hit a₀) := Set.disjoint_left.mpr fun p hp₁ hp₂ ↦
    let ⟨a₀, ha₀, hpa₀, _⟩ := Set.mem_iUnion₂.mp hp₂; hp₁.1 (mem_biUnion ha₀ hpa₀)
  let ν := iidSampleMeasure P k
  have hprod : ∀ {A : Set Ω} {C : Set (Fin k → Ω)},
      (P.prod ν).real (A ×ˢ C) = P.real A * ν.real C := fun {A C} ↦ by
    rw [Measure.real, Measure.prod_prod, ENNReal.toReal_mul, ← Measure.real, ← Measure.real]
  rw [hdecomp, measureReal_union hdisj_top (Finset.measurableSet_biUnion rem hW_meas)
    (measure_ne_top _ _) (measure_ne_top _ _), hprod, hmiss_prob]
  congr 1
  rw [Measure.real, measure_biUnion_finset hW_disj hW_meas,
    ENNReal.toReal_sum (fun a₀ _ ↦ measure_ne_top (P.prod ν) (W_hit a₀))]
  refine Finset.sum_congr rfl fun a₀ _ ↦ ?_
  change (P.prod ν).real (B a₀ ×ˢ hitMoreEvent B K (insert a₀ U) k) = _; rw [hprod, hB_prob a₀]

private def stagePiMeasure (R : ℕ) (q : ℝ) (hq0 : 0 ≤ q) (hRq : (R : ℝ) * q ≤ 1)
    (c s : ℕ) : Measure (Fin s → ℕ) :=
  Measure.pi fun j : Fin s ↦ shiftedGeometricMeasure (couponStageParam R q hq0 hRq (c + j.val))

private instance instIsProbStagePiMeasure (R : ℕ) (q : ℝ) (hq0 : 0 ≤ q)
    (hRq : (R : ℝ) * q ≤ 1) (c s : ℕ) :
    IsProbabilityMeasure (stagePiMeasure R q hq0 hRq c s) := by
  dsimp [stagePiMeasure]; infer_instance

private lemma restrict_ge_two_shiftedGeometricMeasure {p₀ : unitInterval} (hp₀ : p₀ ≠ 0) :
    (shiftedGeometricMeasure p₀).restrict {n : ℕ | 2 ≤ n} =
      ENNReal.ofReal (1 - (p₀ : ℝ)) • ((shiftedGeometricMeasure p₀).map Nat.succ) := by
  refine Measure.ext_of_singleton fun m ↦ ?_
  rw [Measure.restrict_apply (measurableSet_singleton m), smul_apply, smul_eq_mul,
    Measure.map_apply Measurable.of_discrete (measurableSet_singleton m)]
  rcases m with _ | _ | r
  · rw [show ({0} : Set ℕ) ∩ {n : ℕ | 2 ≤ n} = ∅ by ext n; simp,
      show Nat.succ ⁻¹' ({0} : Set ℕ) = ∅ by ext n; simp, measure_empty, mul_zero]
  · rw [show ({1} : Set ℕ) ∩ {n : ℕ | 2 ≤ n} = ∅ by ext n; simp,
      show Nat.succ ⁻¹' ({1} : Set ℕ) = {0} by ext n; simp [Nat.succ_eq_add_one],
      measure_empty, shiftedGeometricMeasure_singleton_zero, mul_zero]
  · rw [show ({r + 2} : Set ℕ) ∩ {n : ℕ | 2 ≤ n} = {r + 2} by ext n; simp,
      show Nat.succ ⁻¹' ({r + 2} : Set ℕ) = {r + 1} by ext n; simp [Nat.succ_eq_add_one],
      shiftedGeometricMeasure_singleton hp₀ (r + 1), shiftedGeometricMeasure_singleton hp₀ r,
      ← ENNReal.ofReal_mul (sub_nonneg.mpr p₀.2.2)]; congr 1; ring

private lemma geom_sum_step {R : ℕ} {q : ℝ} (hq : 0 < q) (hRq : (R : ℝ) * q ≤ 1)
    {c : ℕ} (hc : c < R) (s k : ℕ) :
    (stagePiMeasure R q hq.le hRq c (s + 1)).real {w | ∑ j : Fin (s + 1), w j ≤ k + 1} =
      (1 - ((R - c : ℕ) : ℝ) * q) *
          (stagePiMeasure R q hq.le hRq c (s + 1)).real {w | ∑ j : Fin (s + 1), w j ≤ k} +
        (((R - c : ℕ) : ℝ) * q) *
          (stagePiMeasure R q hq.le hRq (c + 1) s).real {w | ∑ j : Fin s, w j ≤ k} := by
  let p₀ : unitInterval := couponStageParam R q hq.le hRq c
  have hp₀ : p₀ ≠ 0 := couponStageParam_ne_zero hq hRq hc
  let μ₀ : Measure ℕ := shiftedGeometricMeasure p₀
  let ν : Fin s → Measure ℕ :=
    fun j ↦ shiftedGeometricMeasure (couponStageParam R q hq.le hRq (c + 1 + j.val))
  have hpi_eq : stagePiMeasure R q hq.le hRq c (s + 1) =
      Measure.pi (@Fin.cons s (fun _ ↦ Measure ℕ) μ₀ ν) := by
    dsimp [stagePiMeasure]; congr 1; ext j; refine Fin.cases (by simp [μ₀, p₀]) (fun j' ↦ ?_) j
    simp only [Fin.cons_succ, ν,
      show c + 1 + j'.val = c + j'.succ.val by simp [Fin.val_succ]; omega]
  let E := fun m : ℕ ↦ {w : Fin (s + 1) → ℕ | ∑ j : Fin (s + 1), w j ≤ m}
  let T := fun m : ℕ ↦ {p : ℕ × (Fin s → ℕ) | p.1 + ∑ j : Fin s, p.2 j ≤ m}
  have hpre_eq : ∀ m, {p : ℕ × (Fin s → ℕ) | @Fin.cons s (fun _ ↦ ℕ) p.1 p.2 ∈ E m} = T m :=
    fun m ↦ by ext ⟨n, w'⟩; simp [E, T, Fin.sum_univ_succ]
  change (stagePiMeasure R q hq.le hRq c (s + 1)).real (E (k + 1)) =
    (1 - ((R - c : ℕ) : ℝ) * q) * (stagePiMeasure R q hq.le hRq c (s + 1)).real (E k) + _
  rw [hpi_eq, pi_finCons_real_apply μ₀ ν MeasurableSet.of_discrete, hpre_eq (k + 1), ← hpi_eq]
  let A₀ : Set (ℕ × (Fin s → ℕ)) := ({0} : Set ℕ) ×ˢ {w' | ∑ j : Fin s, w' j ≤ k + 1}
  let A₁ : Set (ℕ × (Fin s → ℕ)) := ({1} : Set ℕ) ×ˢ {w' | ∑ j : Fin s, w' j ≤ k}
  let A₂ : Set (ℕ × (Fin s → ℕ)) := ({n : ℕ | 2 ≤ n} ×ˢ Set.univ) ∩ T (k + 1)
  have hpart : T (k + 1) = (A₀ ∪ A₁) ∪ A₂ := by
    ext ⟨n, w'⟩; simp only [T, A₀, A₁, A₂, mem_union, mem_inter_iff, Set.mem_prod,
      mem_singleton_iff, mem_univ, and_true, Set.mem_ofPred_eq]
    rcases n with _ | _ | r <;> simp; omega
  have hdisj01 : Disjoint A₀ A₁ :=
    Set.disjoint_left.mpr fun p hp0 hp1 ↦ by simp [A₀, A₁] at hp0 hp1; omega
  have hdisj012 : Disjoint (A₀ ∪ A₁) A₂ := Set.disjoint_left.mpr fun p hp01 hp2 ↦ by
    rcases hp01 with hp0 | hp0 <;> (simp [A₀, A₁, A₂] at hp0 hp2; omega)
  have hA₀ : (μ₀.prod (Measure.pi ν)).real A₀ = 0 := by
    rw [Measure.real, Measure.prod_prod, shiftedGeometricMeasure_singleton_zero, zero_mul,
      ENNReal.toReal_zero]
  have hA₁ : (μ₀.prod (Measure.pi ν)).real A₁ = (((R - c : ℕ) : ℝ) * q) *
      (stagePiMeasure R q hq.le hRq (c + 1) s).real {w | ∑ j : Fin s, w j ≤ k} := by
    rw [Measure.real, Measure.prod_prod, ENNReal.toReal_mul, ← Measure.real, ← Measure.real]
    have h1 := shiftedGeometricMeasure_real_singleton hp₀ 0
    simp only [zero_add, pow_zero, one_mul, p₀, coe_couponStageParam] at h1; rw [h1]; rfl
  have hA₂ : (μ₀.prod (Measure.pi ν)).real A₂ =
      (1 - ((R - c : ℕ) : ℝ) * q) * (stagePiMeasure R q hq.le hRq c (s + 1)).real (E k) := by
    have hrest : (μ₀.prod (Measure.pi ν)) A₂ =
        ((μ₀.restrict {n : ℕ | 2 ≤ n}).prod (Measure.pi ν)) (T (k + 1)) := by
      rw [Measure.restrict_prod_eq_prod_univ, Measure.restrict_apply MeasurableSet.of_discrete,
        Set.inter_comm]
    rw [Measure.real, hrest, restrict_ge_two_shiftedGeometricMeasure hp₀, Measure.prod_smul_left,
      smul_apply, smul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (sub_nonneg.mpr p₀.2.2)]
    have hmap_prod : ((μ₀.map Nat.succ).prod (Measure.pi ν)) (T (k + 1)) =
        (μ₀.prod (Measure.pi ν)) (T k) := by
      rw [← Measure.map_id (μ := Measure.pi ν),
        Measure.map_prod_map _ _ (Measurable.of_discrete (f := Nat.succ)) measurable_id,
        Measure.map_id, Measure.map_apply (Measurable.of_discrete.prodMap measurable_id)
          MeasurableSet.of_discrete]
      congr 1; ext ⟨n, w'⟩; simp only [Set.mem_preimage, Prod.map_apply, id_eq, T,
        Set.mem_ofPred_eq, Nat.succ_eq_add_one]; omega
    rw [hmap_prod, ← Measure.real, ← hpre_eq k,
      ← pi_finCons_real_apply μ₀ ν MeasurableSet.of_discrete, ← hpi_eq]; rfl
  rw [hpart, measureReal_union hdisj012 MeasurableSet.of_discrete (measure_ne_top _ _)
    (measure_ne_top _ _), measureReal_union hdisj01 MeasurableSet.of_discrete (measure_ne_top _ _)
    (measure_ne_top _ _), hA₀, zero_add, hA₁, hA₂, add_comm]

private lemma coupon_recurrence_eq {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {R : ℕ} (B : Fin R → Set Ω) (hB_meas : ∀ a, MeasurableSet (B a))
    (hB_disj : (Set.univ : Set (Fin R)).PairwiseDisjoint B) {q : ℝ} (hq : 0 < q)
    (hB_prob : ∀ a, P.real (B a) = q) {K : ℕ} (hKR : K < R) :
    ∀ (k : ℕ) (U : Finset (Fin R)) (s : ℕ), U.card + s = K + 1 →
      (iidSampleMeasure P k).real (hitMoreEvent B K U k) =
        (stagePiMeasure R q hq.le (mul_cell_prob_le_one P B hB_meas hB_disj hB_prob)
          U.card s).real {w : Fin s → ℕ | ∑ j : Fin s, w j ≤ k} := by
  have hRq := mul_cell_prob_le_one P B hB_meas hB_disj hB_prob
  intro k; induction k with
  | zero =>
    intro U s hUs; rcases s with _ | s'
    · rw [show hitMoreEvent B K U 0 = Set.univ by
          ext S; simp [hitMoreEvent, show K + 1 - U.card = 0 by omega],
        show {w : Fin 0 → ℕ | ∑ j : Fin 0, w j ≤ 0} = Set.univ by ext w; simp,
        probReal_univ, probReal_univ]
    · have hempty_hit : hitMoreEvent B K U 0 = ∅ := by
        ext S; have h0 : hitOutsideFinset B U S = ∅ := by ext a; simp [mem_hitOutsideFinset_iff]
        simp only [hitMoreEvent, Set.mem_ofPred_eq, h0, Finset.card_empty, mem_empty_iff_false,
          iff_false]; omega
      have hzero_geom : (stagePiMeasure R q hq.le hRq U.card (s' + 1))
          {w : Fin (s' + 1) → ℕ | ∑ j : Fin (s' + 1), w j ≤ 0} = 0 := by
        refine measure_mono_null (t := {w : Fin (s' + 1) → ℕ | w 0 = 0}) (fun w hw ↦ ?_) ?_
        · simp only [Set.mem_ofPred_eq, Nat.le_zero, Finset.sum_eq_zero_iff] at hw ⊢
          exact hw 0 (Finset.mem_univ 0)
        · have hmp := measurePreserving_eval (fun j : Fin (s' + 1) ↦ shiftedGeometricMeasure
              (couponStageParam R q hq.le hRq (U.card + j.val))) 0
          dsimp only [stagePiMeasure]
          rw [show {w : Fin (s' + 1) → ℕ | w 0 = 0} = Function.eval 0 ⁻¹' ({0} : Set ℕ) from rfl,
            hmp.measure_preimage MeasurableSet.of_discrete.nullMeasurableSet]
          exact shiftedGeometricMeasure_singleton_zero _
      rw [hempty_hit, measureReal_empty, Measure.real, hzero_geom, ENNReal.toReal_zero]
  | succ k' ih =>
    intro U s hUs; rcases s with _ | s'
    · rw [show hitMoreEvent B K U (k' + 1) = Set.univ by
          ext S; simp [hitMoreEvent, show K + 1 - U.card = 0 by omega],
        show {w : Fin 0 → ℕ | ∑ j : Fin 0, w j ≤ k' + 1} = Set.univ by ext w; simp,
        probReal_univ, probReal_univ]
    · have hU_le : U.card ≤ K := by omega
      rw [sample_hitMore_step P B hB_meas hB_disj hB_prob hU_le k',
        geom_sum_step hq hRq (lt_of_le_of_lt hU_le hKR) s' k', ih U (s' + 1) hUs]; congr 1
      have hterm : ∀ a₀ ∈ Finset.univ \ U,
          q * (iidSampleMeasure P k').real (hitMoreEvent B K (insert a₀ U) k') =
            q * (stagePiMeasure R q hq.le hRq (U.card + 1) s').real
              {w : Fin s' → ℕ | ∑ j : Fin s', w j ≤ k'} := fun a₀ ha₀ ↦ by
        have ha₀U : a₀ ∉ U := (Finset.mem_sdiff.mp ha₀).2
        rw [ih (insert a₀ U) s' (by rw [Finset.card_insert_of_notMem ha₀U]; omega),
          Finset.card_insert_of_notMem ha₀U]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const,
        Finset.card_sdiff_of_subset (Finset.subset_univ U), Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_assoc]

/-- **Exact Coupon-Collector Hit-Count Identity**: for $R$ pairwise-disjoint measurable cells
$B_a \subseteq \Omega$ of equal measure $P(B_a) = q > 0$ and $1 \le d \le R$, the probability that
$m$ i.i.d. draws from $P$ hit at least $R - d + 1$ distinct cells equals the probability that the
sum of $R - d + 1$ independent 1-based geometric random variables with parameters $((R - t) q)$ is
at most $m$. -/
theorem coupon_collector_hit_ge_eq_geom_sum_le {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {R d : ℕ} (hd : 1 ≤ d) (hdR : d ≤ R) (B : Fin R → Set Ω)
    (hB_meas : ∀ a : Fin R, MeasurableSet (B a))
    (hB_disj : (Set.univ : Set (Fin R)).PairwiseDisjoint B) {q : ℝ} (hq : 0 < q)
    (hB_prob : ∀ a : Fin R, P.real (B a) = q) (m : ℕ) :
    (iidSampleMeasure P m).real {S : Fin m → Ω | R - d + 1 ≤ (hitCells B S).card} =
      (Measure.pi fun t : Fin (R - d + 1) ↦ shiftedGeometricMeasure
        (couponStageParam R q hq.le
          (mul_cell_prob_le_one P B hB_meas hB_disj hB_prob) t.val)).real
        {ω : Fin (R - d + 1) → ℕ | ∑ t : Fin (R - d + 1), ω t ≤ m} := by
  have hrec := coupon_recurrence_eq P B hB_meas hB_disj hq hB_prob (by omega : R - d < R) m ∅
    (R - d + 1) (by simp)
  have hev : hitMoreEvent B (R - d) ∅ m = {S : Fin m → Ω | R - d + 1 ≤ (hitCells B S).card} := by
    ext S; have hfin : hitOutsideFinset B ∅ S = hitCells B S := by
      ext a; simp [mem_hitOutsideFinset_iff, mem_hitCells_iff]
    simp [hitMoreEvent, hfin]
  have hmeas_eq : stagePiMeasure R q hq.le (mul_cell_prob_le_one P B hB_meas hB_disj hB_prob)
      (∅ : Finset (Fin R)).card (R - d + 1) = Measure.pi fun t : Fin (R - d + 1) ↦
        shiftedGeometricMeasure (couponStageParam R q hq.le
          (mul_cell_prob_le_one P B hB_meas hB_disj hB_prob) t.val) := by simp [stagePiMeasure]
  rwa [hev, hmeas_eq] at hrec

/-- **Exact Coupon-Collector Empty-Cell Identity**: under the hypotheses of
`coupon_collector_hit_ge_eq_geom_sum_le`, the probability that $m$ i.i.d. draws leave at least $d$
cells empty equals $\Pr[\sum_{t = 0}^{R - d} Y_t \ge m + 1]$. -/
theorem coupon_collector_empty_ge_eq_geom_sum_gt {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {R d : ℕ} (hd : 1 ≤ d) (hdR : d ≤ R) (B : Fin R → Set Ω)
    (hB_meas : ∀ a : Fin R, MeasurableSet (B a))
    (hB_disj : (Set.univ : Set (Fin R)).PairwiseDisjoint B) {q : ℝ} (hq : 0 < q)
    (hB_prob : ∀ a : Fin R, P.real (B a) = q) (m : ℕ) :
    (iidSampleMeasure P m).real {S : Fin m → Ω | d ≤ (emptyCells B S).card} =
      (Measure.pi fun t : Fin (R - d + 1) ↦ shiftedGeometricMeasure
        (couponStageParam R q hq.le
          (mul_cell_prob_le_one P B hB_meas hB_disj hB_prob) t.val)).real
        {ω : Fin (R - d + 1) → ℕ | m + 1 ≤ ∑ t : Fin (R - d + 1), ω t} := by
  classical
  have hcompl_S : {S : Fin m → Ω | d ≤ (emptyCells B S).card} =
      ({S : Fin m → Ω | R - d + 1 ≤ (hitCells B S).card})ᶜ := by
    ext S; simp only [Set.mem_ofPred_eq, Set.mem_compl_iff]
    have hcard_sum : (emptyCells B S).card + (hitCells B S).card = R := by
      rw [show emptyCells B S = (Finset.univ : Finset (Fin R)).filter (fun a ↦ ∀ r, S r ∉ B a) by
          ext a; simp [mem_emptyCells_iff],
        show hitCells B S = (Finset.univ : Finset (Fin R)).filter (fun a ↦ ¬ ∀ r, S r ∉ B a) by
          ext a; simp [mem_hitCells_iff]]
      simpa using Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin R)))
        (fun a : Fin R ↦ ∀ r : Fin m, S r ∉ B a)
    omega
  have hhit_meas : MeasurableSet {S : Fin m → Ω | R - d + 1 ≤ (hitCells B S).card} := by
    rw [show {S : Fin m → Ω | R - d + 1 ≤ (hitCells B S).card} = hitMoreEvent B (R - d) ∅ m by
      ext S; have hfin : hitOutsideFinset B ∅ S = hitCells B S := by
        ext a; simp [mem_hitOutsideFinset_iff, mem_hitCells_iff]
      simp [hitMoreEvent, hfin]]
    exact measurableSet_hitMoreEvent B hB_meas (R - d) ∅ m
  rw [hcompl_S, probReal_compl_eq_one_sub hhit_meas,
    coupon_collector_hit_ge_eq_geom_sum_le P hd hdR B hB_meas hB_disj hq hB_prob m,
    show {ω : Fin (R - d + 1) → ℕ | m + 1 ≤ ∑ t, ω t} =
      ({ω : Fin (R - d + 1) → ℕ | ∑ t, ω t ≤ m})ᶜ by
        ext ω; simp only [Set.mem_ofPred_eq, Set.mem_compl_iff]; omega,
    probReal_compl_eq_one_sub MeasurableSet.of_discrete]

/-- **Coupon-Collector Empty-Cell Lower Bound**: for $1 \le d \le R$ and $R$ pairwise-disjoint
measurable cells $B_a \subseteq \Omega$ of equal measure $P(B_a) = q > 0$, the probability that
$m$ i.i.d. draws from $P$ leave at least $d$ cells empty is at least the probability that the sum
of the first $R - d$ independent 1-based geometric stage variables is at least $m$. -/
theorem coupon_collector_empty_ge_geom_sum {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {R d : ℕ} (hd : 1 ≤ d) (hdR : d ≤ R) (B : Fin R → Set Ω)
    (hB_meas : ∀ a : Fin R, MeasurableSet (B a))
    (hB_disj : (Set.univ : Set (Fin R)).PairwiseDisjoint B) {q : ℝ} (hq : 0 < q)
    (hB_prob : ∀ a : Fin R, P.real (B a) = q) (m : ℕ) :
    (Measure.pi fun t : Fin (R - d) ↦ shiftedGeometricMeasure
      (couponStageParam R q hq.le (mul_cell_prob_le_one P B hB_meas hB_disj hB_prob) t.val)).real
        {w : Fin (R - d) → ℕ | m ≤ ∑ t : Fin (R - d), w t} ≤
      (iidSampleMeasure P m).real {S : Fin m → Ω | d ≤ (emptyCells B S).card} := by
  let hRq := mul_cell_prob_le_one P B hB_meas hB_disj hB_prob
  let K := R - d
  let μ_full : Measure (Fin (K + 1) → ℕ) := Measure.pi fun t : Fin (K + 1) ↦
    shiftedGeometricMeasure (couponStageParam R q hq.le hRq t.val)
  let μ_init : Measure (Fin K → ℕ) := Measure.pi fun t : Fin K ↦
    shiftedGeometricMeasure (couponStageParam R q hq.le hRq t.val)
  rw [coupon_collector_empty_ge_eq_geom_sum_gt P hd hdR B hB_meas hB_disj hq hB_prob m]
  have hmp : MeasurePreserving (fun ω : Fin (K + 1) → ℕ ↦ fun j : Fin K ↦ ω (Fin.castSuccEmb j))
      μ_full μ_init := TauCeti.measurePreserving_pi_comp_embedding
    (fun t : Fin (K + 1) ↦ shiftedGeometricMeasure (couponStageParam R q hq.le hRq t.val))
    Fin.castSuccEmb
  have hpull : μ_init.real {w : Fin K → ℕ | m ≤ ∑ t : Fin K, w t} =
      μ_full.real {ω : Fin (K + 1) → ℕ | m ≤ ∑ t : Fin K, ω t.castSucc} := by
    rw [Measure.real, ← hmp.measure_preimage MeasurableSet.of_discrete.nullMeasurableSet,
      ← Measure.real]; rfl
  have hnull : μ_full {ω : Fin (K + 1) → ℕ | ω (Fin.last K) = 0} = 0 := by
    have hmp_last := measurePreserving_eval
      (fun t : Fin (K + 1) ↦ shiftedGeometricMeasure (couponStageParam R q hq.le hRq t.val))
      (Fin.last K)
    rw [show {ω : Fin (K + 1) → ℕ | ω (Fin.last K) = 0} =
        Function.eval (Fin.last K) ⁻¹' ({0} : Set ℕ) from rfl,
      hmp_last.measure_preimage MeasurableSet.of_discrete.nullMeasurableSet]
    exact shiftedGeometricMeasure_singleton_zero _
  have hcongr : {ω : Fin (K + 1) → ℕ | m ≤ ∑ t : Fin K, ω t.castSucc} =ᵐ[μ_full]
      {ω : Fin (K + 1) → ℕ | m ≤ ∑ t : Fin K, ω t.castSucc ∧ 1 ≤ ω (Fin.last K)} := by
    have hae : ∀ᵐ ω ∂μ_full, 1 ≤ ω (Fin.last K) := by
      rw [ae_iff]; convert hnull using 2; ext ω; simp [Nat.one_le_iff_ne_zero]
    filter_upwards [hae] with ω hω; simp [hω]
  rw [hpull, measureReal_congr hcongr]; refine measureReal_mono fun ω hω ↦ ?_
  change m ≤ ∑ t : Fin K, ω t.castSucc ∧ 1 ≤ ω (Fin.last K) at hω
  change m + 1 ≤ ∑ t : Fin (K + 1), ω t; rw [Fin.sum_univ_castSucc]; omega

end CouponCollectorCoupling

/-! ### 2. Universal Constant, Harmonic Bounds, and Janson Concentration for $E_1$ and $E_2$ -/

/-- Concrete universal constant $C := 3 e^{64} > 0$ parameterizing `badIntervalERM C d`. -/
def lowerBoundConst : ℝ := 3 * Real.exp 64

theorem lowerBoundConst_def : lowerBoundConst = 3 * Real.exp 64 := by rfl

theorem lowerBoundConst_pos : 0 < lowerBoundConst := by rw [lowerBoundConst_def]; positivity

section AnalyticAndJansonHelpers

private lemma log_lt_sqrt {x : ℝ} (hx : 0 < x) : Real.log x < √x := by
  have hsq : 0 < √x := Real.sqrt_pos.mpr hx
  have h1 : Real.log (√x) = Real.log 2 + Real.log (√x / 2) := by
    rw [← Real.log_mul two_ne_zero (by positivity)]; ring_nf
  have h2 : Real.log (√x / 2) ≤ √x / 2 - 1 := Real.log_le_sub_one_of_pos (by positivity)
  have h3 : Real.log x = 2 * Real.log (√x) := by rw [Real.log_sqrt hx.le]; ring
  linarith [Real.log_two_lt_d9]

private lemma sqrt_le_div_log {x : ℝ} (hx : 1 < x) : √x ≤ x / Real.log x := by
  rw [le_div_iff₀ (Real.log_pos hx)]
  calc √x * Real.log x ≤ √x * √x :=
        mul_le_mul_of_nonneg_left (log_lt_sqrt (zero_lt_one.trans hx)).le (Real.sqrt_nonneg x)
    _ = x := Real.mul_self_sqrt (zero_lt_one.trans hx).le

private lemma exp_two_lt_eight : Real.exp 2 < 8 := by
  have h1 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
  have h2 : Real.exp 1 < 2.8 := Real.exp_one_lt_d9.trans (by norm_num)
  nlinarith [Real.exp_pos 1]

private lemma ceil_le_two_mul {x : ℝ} (hx : 1 ≤ x) : (⌈x⌉₊ : ℝ) ≤ 2 * x := by
  linarith [Nat.ceil_lt_add_one (zero_le_one.trans hx)]

private lemma harmonic_tail_ge_log_succ (d K : ℕ) :
    Real.log (((d + K : ℕ) + 1 : ℝ) / ((d : ℝ) + 1)) ≤
      ∑ j ∈ Finset.range K, (1 / ((d + 1 + j : ℕ) : ℝ)) := by
  induction K with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ]
    let a : ℝ := ((d + 1 + k : ℕ) : ℝ)
    have ha_pos : 0 < a := by dsimp [a]; positivity
    have hd1 : (0 : ℝ) < (d : ℝ) + 1 := by positivity
    have hstep : Real.log ((a + 1) / a) ≤ 1 / a := by
      rw [show (a + 1) / a = 1 + 1 / a by field_simp [ha_pos.ne']]
      linarith [Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + 1 / a)]
    have hlog_eq : Real.log (((d + (k + 1) : ℕ) + 1 : ℝ) / ((d : ℝ) + 1)) =
        Real.log (((d + k : ℕ) + 1 : ℝ) / ((d : ℝ) + 1)) + Real.log ((a + 1) / a) := by
      rw [show (((d + k : ℕ) + 1 : ℝ)) = a by dsimp [a]; push_cast; ring,
        show (((d + (k + 1) : ℕ) + 1 : ℝ)) = a + 1 by dsimp [a]; push_cast; ring,
        ← Real.log_mul (div_pos ha_pos hd1).ne' (div_pos (by positivity) ha_pos).ne']
      congr 1; field_simp [ha_pos.ne', hd1.ne']
    rw [hlog_eq]; exact add_le_add ih hstep

private lemma sum_fin_inv_sub_ge_log {d R : ℕ} (hd : 1 ≤ d) (h2d : 2 * d ≤ R) :
    Real.log ((R : ℝ) / (2 * (d : ℝ))) ≤ ∑ t : Fin (R - d), (1 / ((R - t.val : ℕ) : ℝ)) := by
  let K := R - d
  have hrev : (∑ t : Fin K, (1 / ((R - t.val : ℕ) : ℝ))) =
      ∑ j ∈ Finset.range K, (1 / ((d + 1 + j : ℕ) : ℝ)) := by
    rw [← Fin.sum_univ_eq_sum_range (fun j ↦ 1 / ((d + 1 + j : ℕ) : ℝ)) K]
    refine Fintype.sum_equiv Fin.revPerm (fun t : Fin K ↦ 1 / ((R - t.val : ℕ) : ℝ))
      (fun j : Fin K ↦ 1 / ((d + 1 + j.val : ℕ) : ℝ)) fun t ↦ ?_
    have hval : R - t.val = d + 1 + (Fin.revPerm t).val := by
      change R - t.val = d + 1 + t.rev.val; rw [Fin.val_rev]; have := t.isLt; omega
    rw [hval]
  have hdK : d + K = R := by omega
  have hR_pos : (0 : ℝ) < (R : ℝ) := Nat.cast_pos.mpr (by omega)
  have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
  have hlog_mono : Real.log ((R : ℝ) / (2 * (d : ℝ))) ≤
      Real.log (((d + K : ℕ) + 1 : ℝ) / ((d : ℝ) + 1)) := by
    rw [hdK]; refine Real.log_le_log (by positivity) ?_
    have h2d_ge : (d : ℝ) + 1 ≤ 2 * (d : ℝ) := by exact_mod_cast (by omega : d + 1 ≤ 2 * d)
    exact (div_le_div_of_nonneg_left hR_pos.le (by positivity) h2d_ge).trans
      (div_le_div_of_nonneg_right (by linarith) (by positivity))
  rw [hrev]; exact hlog_mono.trans (harmonic_tail_ge_log_succ d K)

private lemma exp_neg_two_le_one_sixth : Real.exp (-2 : ℝ) ≤ 1 / 6 := by
  rw [Real.exp_neg, one_div, inv_le_inv₀ (Real.exp_pos 2) (by norm_num)]
  have h1 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
  linarith [Real.exp_one_gt_d9, show (0 : ℝ) ≤ (Real.exp 1 - 2.7) ^ 2 by positivity]

private lemma sqrt_two_thirds_le_five_sixths : √((2 : ℝ) / 3) ≤ 5 / 6 := by
  rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 5 / 6)]; exact Real.sqrt_le_sqrt (by norm_num)

/-- Specialization of Janson's geometric-sum lower-tail inequality at $\lambda = 1 / 4$: whenever
$M = \sum_t 1 / p_t \ge 4 m$ and $p^\star M \ge 4$ with $0 < p^\star \le p_t$, the sum is at least
$m$ with probability at least $5 / 6 \ge \sqrt{2 / 3}$. -/
theorem coupon_geom_sum_ge_sqrt_two_thirds_of_bounds {K m : ℕ} (p : Fin K → unitInterval)
    {p_star : ℝ} (hp_star : 0 < p_star) (hp_le : ∀ t : Fin K, p_star ≤ (p t : ℝ))
    (hM_ge : 4 * (m : ℝ) ≤ ∑ t : Fin K, (1 / (p t : ℝ)))
    (hpM_ge : 4 ≤ p_star * ∑ t : Fin K, (1 / (p t : ℝ))) :
    5 / 6 ≤ (Measure.pi fun t : Fin K ↦ shiftedGeometricMeasure (p t)).real
        {ω : Fin K → ℕ | m ≤ ∑ t : Fin K, ω t} ∧
      √((2 : ℝ) / 3) ≤ (Measure.pi fun t : Fin K ↦ shiftedGeometricMeasure (p t)).real
        {ω : Fin K → ℕ | m ≤ ∑ t : Fin K, ω t} := by
  let μ := Measure.pi fun t : Fin K ↦ shiftedGeometricMeasure (p t)
  let M : ℝ := ∑ t : Fin K, (1 / (p t : ℝ))
  have hsub_le : {ω : Fin K → ℕ | ∑ t : Fin K, (ω t : ℝ) ≤ (m : ℝ)} ⊆
      {ω : Fin K → ℕ | ∑ t : Fin K, (ω t : ℝ) ≤ (1 / 4 : ℝ) * M} := fun ω hω ↦ by
    simp only [Set.mem_ofPred_eq] at hω ⊢; linarith
  have hjanson := pi_shiftedGeometricMeasure_real_sum_le_mul_le_exp p hp_star hp_le
    (by norm_num : (0 : ℝ) < 1 / 4) (by norm_num : (1 / 4 : ℝ) ≤ 1)
  have hrate : (1 / 2 : ℝ) ≤ (1 / 4 : ℝ) - 1 - Real.log (1 / 4 : ℝ) := by
    rw [show (1 / 4 : ℝ) = ((2 : ℝ) ^ (2 : ℕ))⁻¹ by norm_num, Real.log_inv, Real.log_pow]
    linarith [Real.log_two_gt_d9]
  have hexp_le : Real.exp (-p_star * M * ((1 / 4 : ℝ) - 1 - Real.log (1 / 4 : ℝ))) ≤
      Real.exp (-2 : ℝ) := Real.exp_le_exp.mpr (by nlinarith)
  have htail_le : μ.real {ω : Fin K → ℕ | ∑ t : Fin K, (ω t : ℝ) ≤ (m : ℝ)} ≤ 1 / 6 :=
    (((measureReal_mono hsub_le).trans hjanson).trans hexp_le).trans exp_neg_two_le_one_sixth
  have hcompl_sub : ({ω : Fin K → ℕ | ∑ t : Fin K, (ω t : ℝ) ≤ (m : ℝ)})ᶜ ⊆
      {ω : Fin K → ℕ | m ≤ ∑ t : Fin K, ω t} := fun ω hω ↦ by
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le] at hω ⊢
    rw [← Nat.cast_sum] at hω; exact le_of_lt (Nat.cast_lt.mp hω)
  have hge56 : 5 / 6 ≤ μ.real {ω : Fin K → ℕ | m ≤ ∑ t : Fin K, ω t} := by
    have hc := measureReal_mono (μ := μ) hcompl_sub
    rw [probReal_compl_eq_one_sub MeasurableSet.of_discrete] at hc; linarith
  exact ⟨hge56, sqrt_two_thirds_le_five_sixths.trans hge56⟩

private lemma coupon_stage_geom_sum_ge_sqrt_two_thirds {R d m : ℕ} (hd : 1 ≤ d) (h2d : 2 * d ≤ R)
    {q : ℝ} (hq : 0 < q) (hRq : (R : ℝ) * q ≤ 1)
    (hmean : 4 * (m : ℝ) ≤ (1 / q) * Real.log ((R : ℝ) / (2 * (d : ℝ))))
    (hlog2 : 2 ≤ Real.log ((R : ℝ) / (2 * (d : ℝ)))) :
    √((2 : ℝ) / 3) ≤
      (Measure.pi fun t : Fin (R - d) ↦
        shiftedGeometricMeasure (couponStageParam R q hq.le hRq t.val)).real
        {ω : Fin (R - d) → ℕ | m ≤ ∑ t : Fin (R - d), ω t} := by
  let p : Fin (R - d) → unitInterval := fun t ↦ couponStageParam R q hq.le hRq t.val
  let p_star : ℝ := ((d + 1 : ℕ) : ℝ) * q
  have hp_star_pos : 0 < p_star := by dsimp [p_star]; positivity
  have hp_le : ∀ t : Fin (R - d), p_star ≤ (p t : ℝ) := fun t ↦ by
    dsimp [p, p_star]; rw [coe_couponStageParam]
    exact mul_le_mul_of_nonneg_right
      (by exact_mod_cast (by have := t.isLt; omega : d + 1 ≤ R - t.val)) hq.le
  have hM_eq : (∑ t : Fin (R - d), (1 / (p t : ℝ))) =
      (1 / q) * ∑ t : Fin (R - d), (1 / ((R - t.val : ℕ) : ℝ)) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun t _ ↦ ?_
    have hsub_pos : (0 : ℝ) < ((R - t.val : ℕ) : ℝ) := Nat.cast_pos.mpr (by have := t.isLt; omega)
    dsimp [p]; rw [coe_couponStageParam]; field_simp [hq.ne', hsub_pos.ne']
  have hM_ge_log : (1 / q) * Real.log ((R : ℝ) / (2 * (d : ℝ))) ≤
      ∑ t : Fin (R - d), (1 / (p t : ℝ)) := by
    rw [hM_eq]; exact mul_le_mul_of_nonneg_left (sum_fin_inv_sub_ge_log hd h2d) (by positivity)
  have hp_star_ge : 2 * q ≤ p_star :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : 2 ≤ d + 1)) hq.le
  have hpM_ge_4 : 4 ≤ p_star * ∑ t : Fin (R - d), (1 / (p t : ℝ)) :=
    calc (4 : ℝ) ≤ 2 * Real.log ((R : ℝ) / (2 * (d : ℝ))) := by linarith
      _ = (2 * q) * ((1 / q) * Real.log ((R : ℝ) / (2 * (d : ℝ)))) := by field_simp [hq.ne']
      _ ≤ p_star * ∑ t : Fin (R - d), (1 / (p t : ℝ)) :=
        mul_le_mul hp_star_ge hM_ge_log (by positivity) hp_star_pos.le
  exact (coupon_geom_sum_ge_sqrt_two_thirds_of_bounds p hp_star_pos hp_le
    (hmean.trans hM_ge_log) hpM_ge_4).2

private lemma partition_scale_bounds {d m : ℕ} (hd : 1 ≤ d) (hm : 1 ≤ m) (hd_le : d ≤ 3 * m) :
    let u := 2 * lowerBoundConst * (m : ℝ) / (d : ℝ)
    let L := Real.log u
    let m₁ := m1Count lowerBoundConst d (m + m)
    let m₂ := m2Count lowerBoundConst d (m + m)
    64 < L ∧ 8 < √L ∧ 0 < Real.log L ∧ 4 * d ≤ m₁ ∧ 16 ≤ m₂ ∧
      (2 * lowerBoundConst * (m : ℝ) / L) ≤ (m₁ : ℝ) ∧
      (m₁ : ℝ) ≤ 4 * lowerBoundConst * (m : ℝ) / L ∧
      (8 * lowerBoundConst * (m : ℝ) / Real.log L) ≤ (m₁ : ℝ) * (m₂ : ℝ) ∧
      (m₁ : ℝ) * (m₂ : ℝ) ≤ 16 * lowerBoundConst * (m : ℝ) / Real.log L ∧
      √L ≤ (m₂ : ℝ) / 2 := by
  dsimp only; set C := lowerBoundConst; set u := 2 * C * (m : ℝ) / (d : ℝ); set L := Real.log u
  set m₁ := m1Count C d (m + m); set m₂ := m2Count C d (m + m)
  have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
  have hd_le_r : (d : ℝ) ≤ 3 * (m : ℝ) := by exact_mod_cast hd_le
  have hu_ge : 2 * Real.exp 64 ≤ u := by
    dsimp [u, C]; rw [lowerBoundConst_def, le_div_iff₀ hd_pos]; nlinarith [Real.exp_pos 64]
  have hu_gt_e64 : Real.exp 64 < u := by linarith [Real.exp_pos 64]
  have hu_gt1 : 1 < u := by linarith [Real.one_le_exp (by norm_num : (0 : ℝ) ≤ 64)]
  have hL_gt64 : 64 < L := by
    dsimp [L]; rw [← Real.log_exp 64]; exact Real.log_lt_log (Real.exp_pos 64) hu_gt_e64
  have hsqrtL_gt8 : 8 < √L := by
    have h8 : (8 : ℝ) = √(64 : ℝ) := by
      rw [show (64 : ℝ) = (8 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [h8]; exact Real.sqrt_lt_sqrt (by norm_num) hL_gt64
  have hlogL_pos : 0 < Real.log L := Real.log_pos (by linarith)
  have hu_eq : C * ((m + m : ℕ) : ℝ) / (d : ℝ) = u := by dsimp [u]; push_cast; ring
  have hm₁_eq : m₁ = ⌈2 * C * (m : ℝ) / L⌉₊ := by
    dsimp [m₁, L]; rw [m1Count_def, hu_eq]; congr 1; push_cast; ring
  have hu_div_L : Real.exp 32 ≤ u / L := by
    have hsq64 : √(Real.exp 64) = Real.exp 32 := by
      rw [show (64 : ℝ) = 32 + 32 by norm_num, Real.exp_add,
        Real.sqrt_mul_self (Real.exp_pos 32).le]
    exact (hsq64 ▸ Real.sqrt_le_sqrt hu_gt_e64.le).trans (sqrt_le_div_log hu_gt1)
  have he32_gt4 : (4 : ℝ) ≤ Real.exp 32 := by
    have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have h4 : (4 : ℝ) ≤ Real.exp 2 := by
      rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]; nlinarith
    exact h4.trans (Real.exp_le_exp.mpr (by norm_num))
  have harg₁_ge4d : 4 * (d : ℝ) ≤ 2 * C * (m : ℝ) / L := by
    rw [show 2 * C * (m : ℝ) / L = (d : ℝ) * (u / L) by
      dsimp [u]; field_simp [hd_pos.ne', (by linarith : (0 : ℝ) < L).ne']]
    have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    nlinarith [he32_gt4.trans hu_div_L]
  have hm₁_ge_real : 2 * C * (m : ℝ) / L ≤ (m₁ : ℝ) := hm₁_eq ▸ Nat.le_ceil _
  have hm₁_ge4d : 4 * d ≤ m₁ := by exact_mod_cast harg₁_ge4d.trans hm₁_ge_real
  have hm₁_pos : (0 : ℝ) < (m₁ : ℝ) := Nat.cast_pos.mpr (by omega)
  have hm₁_le_real : (m₁ : ℝ) ≤ 4 * C * (m : ℝ) / L := by
    have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    rw [hm₁_eq]
    exact (ceil_le_two_mul (by linarith : 1 ≤ 2 * C * (m : ℝ) / L)).trans_eq (by ring)
  have hm₂_eq : m₂ = ⌈8 * C * (m : ℝ) / ((m₁ : ℝ) * Real.log L)⌉₊ := by
    dsimp [m₂, L, m₁]; rw [m2Count_def, hu_eq]; congr 1; push_cast; ring
  have harg₂_ge : 2 * √L ≤ 8 * C * (m : ℝ) / ((m₁ : ℝ) * Real.log L) := by
    have hL_pos : 0 < L := by linarith
    have hstep : 2 * (L / Real.log L) ≤ 8 * C * (m : ℝ) / ((m₁ : ℝ) * Real.log L) := by
      rw [le_div_iff₀ (mul_pos hm₁_pos hlogL_pos)]
      calc 2 * (L / Real.log L) * ((m₁ : ℝ) * Real.log L) = 2 * L * (m₁ : ℝ) := by
            field_simp [hlogL_pos.ne']
        _ ≤ 2 * L * (4 * C * (m : ℝ) / L) := mul_le_mul_of_nonneg_left hm₁_le_real (by positivity)
        _ = 8 * C * (m : ℝ) := by field_simp [hL_pos.ne']; ring
    linarith [sqrt_le_div_log (by linarith : 1 < L)]
  have hm₂_ge_real : 8 * C * (m : ℝ) / ((m₁ : ℝ) * Real.log L) ≤ (m₂ : ℝ) :=
    hm₂_eq ▸ Nat.le_ceil _
  have hm₂_ge16 : 16 ≤ m₂ := by exact_mod_cast (show (16 : ℝ) ≤ (m₂ : ℝ) by linarith)
  have hm₁m₂_ge : 8 * C * (m : ℝ) / Real.log L ≤ (m₁ : ℝ) * (m₂ : ℝ) := by
    have := mul_le_mul_of_nonneg_left hm₂_ge_real hm₁_pos.le
    rwa [show (m₁ : ℝ) * (8 * C * (m : ℝ) / ((m₁ : ℝ) * Real.log L)) =
      8 * C * (m : ℝ) / Real.log L by field_simp [hm₁_pos.ne']] at this
  have hm₂_le_real : (m₂ : ℝ) ≤ 16 * C * (m : ℝ) / ((m₁ : ℝ) * Real.log L) := by
    rw [hm₂_eq]
    exact (ceil_le_two_mul
      (by linarith : 1 ≤ 8 * C * (m : ℝ) / ((m₁ : ℝ) * Real.log L))).trans_eq (by ring)
  have hm₁m₂_le : (m₁ : ℝ) * (m₂ : ℝ) ≤ 16 * C * (m : ℝ) / Real.log L := by
    have := mul_le_mul_of_nonneg_left hm₂_le_real hm₁_pos.le
    rwa [show (m₁ : ℝ) * (16 * C * (m : ℝ) / ((m₁ : ℝ) * Real.log L)) =
      16 * C * (m : ℝ) / Real.log L by field_simp [hm₁_pos.ne']] at this
  exact ⟨hL_gt64, hsqrtL_gt8, hlogL_pos, hm₁_ge4d, hm₂_ge16, hm₁_ge_real, hm₁_le_real,
    hm₁m₂_ge, hm₁m₂_le, by linarith⟩

end AnalyticAndJansonHelpers

/-- **Fine-Partition Geometric-Sum Concentration**: for $1 \le d$, $1 \le m$, and $d \le 3 m$ with
$C = \mathrm{lowerBoundConst}$, $m_1 = m_1(C, d, 2m)$, and $m_2 = m_2(C, d, 2m)$, the sum of
$m_2 d - d$ independent 1-based geometric random variables with parameters
$(m_2 d - t) / (m_1 m_2)$ is at least $m$ with probability at least $\sqrt{2 / 3}$. -/
theorem fine_coupon_geom_sum_ge_sqrt_two_thirds {d m : ℕ} (hd : 1 ≤ d) (hm : 1 ≤ m)
    (hd_le : d ≤ 3 * m) (hq0 : 0 ≤ 1 / ((m1Count lowerBoundConst d (m + m) : ℝ) *
      (m2Count lowerBoundConst d (m + m) : ℝ)))
    (hRq : ((m2Count lowerBoundConst d (m + m) * d : ℕ) : ℝ) *
      (1 / ((m1Count lowerBoundConst d (m + m) : ℝ) *
        (m2Count lowerBoundConst d (m + m) : ℝ))) ≤ 1) :
    √((2 : ℝ) / 3) ≤
      (Measure.pi fun t : Fin (m2Count lowerBoundConst d (m + m) * d - d) ↦
        shiftedGeometricMeasure (couponStageParam (m2Count lowerBoundConst d (m + m) * d)
          (1 / ((m1Count lowerBoundConst d (m + m) : ℝ) *
            (m2Count lowerBoundConst d (m + m) : ℝ)))
          hq0 hRq t.val)).real
        {ω | m ≤ ∑ t : Fin (m2Count lowerBoundConst d (m + m) * d - d), ω t} := by
  obtain ⟨hL_gt64, hsqrtL_gt8, hlogL_pos, hm₁_ge4d, hm₂_ge16, _, _, hm₁m₂_ge, _, hm₂_half_ge⟩ :=
    partition_scale_bounds hd hm hd_le
  set m₁ := m1Count lowerBoundConst d (m + m); set m₂ := m2Count lowerBoundConst d (m + m)
  set L := Real.log (2 * lowerBoundConst * (m : ℝ) / (d : ℝ))
  have hm₁_pos : (0 : ℝ) < (m₁ : ℝ) := Nat.cast_pos.mpr (by omega)
  have hm₂_pos : (0 : ℝ) < (m₂ : ℝ) := by positivity
  have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
  have hprod_pos : 0 < (m₁ : ℝ) * (m₂ : ℝ) := mul_pos hm₁_pos hm₂_pos
  have hratio : ((m₂ * d : ℕ) : ℝ) / (2 * (d : ℝ)) = (m₂ : ℝ) / 2 := by
    push_cast; field_simp [hd_pos.ne']
  have hlog_half : (1 / 2 : ℝ) * Real.log L ≤ Real.log ((m₂ : ℝ) / 2) := by
    have h1 := Real.log_le_log (by linarith : 0 < √L) hm₂_half_ge
    rw [Real.log_sqrt (by linarith)] at h1; linarith
  have hlog_two : 2 ≤ Real.log ((m₂ : ℝ) / 2) := by
    have he2 : Real.exp 2 ≤ (m₂ : ℝ) / 2 := by linarith [exp_two_lt_eight]
    have h := Real.log_le_log (Real.exp_pos 2) he2; rwa [Real.log_exp] at h
  have hC_ge1 : (1 : ℝ) ≤ lowerBoundConst := by
    rw [lowerBoundConst_def]; linarith [Real.one_le_exp (by norm_num : (0 : ℝ) ≤ 64)]
  refine coupon_stage_geom_sum_ge_sqrt_two_thirds hd (by nlinarith)
    (one_div_pos.mpr hprod_pos) hRq ?_ (by rwa [hratio])
  rw [one_div_one_div, hratio]
  calc 4 * (m : ℝ) ≤ 4 * lowerBoundConst * (m : ℝ) := by nlinarith
    _ = (8 * lowerBoundConst * (m : ℝ) / Real.log L) * ((1 / 2 : ℝ) * Real.log L) := by
      field_simp [hlogL_pos.ne']; ring
    _ ≤ ((m₁ : ℝ) * (m₂ : ℝ)) * Real.log ((m₂ : ℝ) / 2) :=
      mul_le_mul hm₁m₂_ge hlog_half (by positivity) hprod_pos.le

/-- **Coarse-Partition Geometric-Sum Concentration**: for $1 \le d$, $1 \le m$, and $d \le 3 m$
with $C = \mathrm{lowerBoundConst}$ and $m_3 = m_3(C, d, m)$, the sum of $m_3 - d$ independent
1-based geometric random variables with parameters $(m_3 - t) / m_3$ is at least $m$ with
probability at least $\sqrt{2 / 3}$. -/
theorem coarse_coupon_geom_sum_ge_sqrt_two_thirds {d m : ℕ} (hd : 1 ≤ d) (hm : 1 ≤ m)
    (hd_le : d ≤ 3 * m) (hq0 : 0 ≤ 1 / (m3Count lowerBoundConst d m : ℝ))
    (hRq : (m3Count lowerBoundConst d m : ℝ) * (1 / (m3Count lowerBoundConst d m : ℝ)) ≤ 1) :
    √((2 : ℝ) / 3) ≤
      (Measure.pi fun t : Fin (m3Count lowerBoundConst d m - d) ↦
        shiftedGeometricMeasure (couponStageParam (m3Count lowerBoundConst d m)
          (1 / (m3Count lowerBoundConst d m : ℝ)) hq0 hRq t.val)).real
        {ω | m ≤ ∑ t : Fin (m3Count lowerBoundConst d m - d), ω t} := by
  obtain ⟨hL_gt64, _, _, hm₁_ge4d, _, hm₁_ge_real, _, _, _, _⟩ :=
    partition_scale_bounds hd hm hd_le
  set m₃ := m3Count lowerBoundConst d m; set u := 2 * lowerBoundConst * (m : ℝ) / (d : ℝ)
  set L := Real.log u
  have hm₃_ge4d : 4 * d ≤ m₃ := by dsimp [m₃]; rwa [m3Count_eq_m1Count_add_self]
  have hm₃_pos : (0 : ℝ) < (m₃ : ℝ) := Nat.cast_pos.mpr (by omega)
  have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
  have hL_pos : 0 < L := by linarith
  have hm₃_ge_real : 2 * lowerBoundConst * (m : ℝ) / L ≤ (m₃ : ℝ) := by
    dsimp [m₃]; rwa [m3Count_eq_m1Count_add_self]
  have hu_pos : 0 < u := by dsimp [u]; have := lowerBoundConst_pos; positivity
  have hu_gt1 : 1 < u := by by_contra hle; linarith [Real.log_nonpos hu_pos.le (not_lt.mp hle)]
  have hratio_ge : √u / 2 ≤ (m₃ : ℝ) / (2 * (d : ℝ)) := by
    have hdiv : u / (2 * L) ≤ (m₃ : ℝ) / (2 * (d : ℝ)) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity),
        show u * (2 * (d : ℝ)) = 2 * (2 * lowerBoundConst * (m : ℝ)) by
          dsimp [u]; field_simp [hd_pos.ne']]
      have hmul := mul_le_mul_of_nonneg_right hm₃_ge_real (by positivity : 0 ≤ 2 * L)
      rwa [show (2 * lowerBoundConst * (m : ℝ) / L) * (2 * L) =
        2 * (2 * lowerBoundConst * (m : ℝ)) by field_simp [hL_pos.ne']] at hmul
    exact ((div_le_div_of_nonneg_right (sqrt_le_div_log hu_gt1) (by norm_num)).trans_eq
      (by ring : (u / L) / 2 = u / (2 * L))).trans hdiv
  have hlog_ratio_ge : L / 4 ≤ Real.log ((m₃ : ℝ) / (2 * (d : ℝ))) := by
    have hsqrt_pos : 0 < √u := Real.sqrt_pos.mpr hu_pos
    have h1 := Real.log_le_log (by positivity) hratio_ge
    rw [Real.log_div hsqrt_pos.ne' two_ne_zero, Real.log_sqrt hu_pos.le] at h1
    change Real.log u / 4 ≤ _; linarith [Real.log_two_lt_d9]
  have hC_ge8 : (8 : ℝ) ≤ lowerBoundConst := by
    rw [lowerBoundConst_def]
    have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have h4 : (4 : ℝ) ≤ Real.exp 2 := by
      rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]; nlinarith
    linarith [Real.exp_le_exp.mpr (by norm_num : (2 : ℝ) ≤ 64)]
  refine coupon_stage_geom_sum_ge_sqrt_two_thirds hd (by omega) (one_div_pos.mpr hm₃_pos) hRq ?_
    (by linarith)
  rw [one_div_one_div]
  calc 4 * (m : ℝ) ≤ (lowerBoundConst / 2) * (m : ℝ) := by nlinarith
    _ = (2 * lowerBoundConst * (m : ℝ) / L) * (L / 4) := by field_simp [hL_pos.ne']; ring
    _ ≤ (m₃ : ℝ) * Real.log ((m₃ : ℝ) / (2 * (d : ℝ))) :=
      mul_le_mul hm₃_ge_real hlog_ratio_ge (by positivity) hm₃_pos.le

/-- Event $E_1 := \{(S_1, S_2) \in [0, 1]^m \times [0, 1]^m \mid |L_2(C, d, S_1)| = d\}$. -/
def eventE1 (C : ℝ) (d m : ℕ) : Set ((Fin m → UnitInterval01) × (Fin m → UnitInterval01)) :=
  {p | (L2Set C d p.1).card = d}

theorem eventE1_def (C : ℝ) (d m : ℕ) : eventE1 C d m = {p | (L2Set C d p.1).card = d} := by rfl

@[simp, grind =] theorem mem_eventE1_iff {C : ℝ} {d m : ℕ}
    {p : (Fin m → UnitInterval01) × (Fin m → UnitInterval01)} :
    p ∈ eventE1 C d m ↔ (L2Set C d p.1).card = d := Iff.rfl

theorem measurableSet_eventE1 (C : ℝ) (d m : ℕ) : MeasurableSet (eventE1 C d m) :=
  ((measurable_card_L2Set C d m).comp measurable_fst) (measurableSet_singleton d)

/-- Event $E_2 := \{(S_1, S_2) \mid |L_1(C, d, (S_1, S_2))| = d\}$ on
$[0, 1]^m \times [0, 1]^m$. -/
def eventE2 (C : ℝ) (d m : ℕ) : Set ((Fin m → UnitInterval01) × (Fin m → UnitInterval01)) :=
  {p | (L1Set C d (appendSample p.1 p.2)).card = d}

theorem eventE2_def (C : ℝ) (d m : ℕ) :
    eventE2 C d m = {p | (L1Set C d (appendSample p.1 p.2)).card = d} := by rfl

@[simp, grind =] theorem mem_eventE2_iff {C : ℝ} {d m : ℕ}
    {p : (Fin m → UnitInterval01) × (Fin m → UnitInterval01)} :
    p ∈ eventE2 C d m ↔ (L1Set C d (appendSample p.1 p.2)).card = d := Iff.rfl

theorem measurableSet_eventE2 (C : ℝ) (d m : ℕ) : MeasurableSet (eventE2 C d m) :=
  ((measurable_card_L1Set C d (m + m)).comp (measurable_appendSample m m))
    (measurableSet_singleton d)

/-- For $1 \le d$, $1 \le m$, and $d \le 3 m$, the first sample $S_1 \sim P^m$ satisfies
$|L_2(\mathrm{lowerBoundConst}, d, S_1)| = d$ with probability at least $\sqrt{2 / 3}$. -/
theorem prob_card_L2Set_ge_sqrt_two_thirds {d m : ℕ} (hd : 1 ≤ d) (hm : 1 ≤ m)
    (hd_le : d ≤ 3 * m) :
    √((2 : ℝ) / 3) ≤
      (iidSampleMeasure uniform01 m).real
        {S₁ : Fin m → UnitInterval01 | (L2Set lowerBoundConst d S₁).card = d} := by
  set m₃ := m3Count lowerBoundConst d m
  obtain ⟨_, _, _, hm₁_ge4d, _, _, _, _, _, _⟩ := partition_scale_bounds hd hm hd_le
  have hm₃_ge4d : 4 * d ≤ m₃ := by dsimp [m₃]; rwa [m3Count_eq_m1Count_add_self]
  have hq : 0 < 1 / (m₃ : ℝ) := one_div_pos.mpr (Nat.cast_pos.mpr (by omega))
  have hcoup := coupon_collector_empty_ge_geom_sum uniform01 hd (by omega) (coarseInterval m₃)
    (measurableSet_coarseInterval m₃) (pairwiseDisjoint_coarseInterval m₃) hq
    (uniform01_real_coarseInterval m₃) m
  have hgeom := coarse_coupon_geom_sum_ge_sqrt_two_thirds hd hm hd_le hq.le
    (mul_cell_prob_le_one uniform01 (coarseInterval m₃) (measurableSet_coarseInterval m₃)
      (pairwiseDisjoint_coarseInterval m₃) (uniform01_real_coarseInterval m₃))
  rw [show {S₁ : Fin m → UnitInterval01 | (L2Set lowerBoundConst d S₁).card = d} =
      {S₁ | d ≤ (emptyCells (coarseInterval m₃) S₁).card} by
    ext S₁; simp only [Set.mem_ofPred_eq, card_L2Set_eq_iff]
    rw [show emptyJFullSample lowerBoundConst d S₁ = emptyCells (coarseInterval m₃) S₁ by
      ext a; simp [mem_emptyJFullSample_iff, mem_emptyCells_iff, m₃]]]
  exact hgeom.trans hcoup

private lemma fiber_card_L1Set_ge_sqrt_two_thirds {d m : ℕ} (hd : 1 ≤ d) (hm : 1 ≤ m)
    (hd_le : d ≤ 3 * m) {S₁ : Fin m → UnitInterval01}
    (hS₁ : (L2Set lowerBoundConst d S₁).card = d) :
    √((2 : ℝ) / 3) ≤ (iidSampleMeasure uniform01 m).real
      {S₂ | (L1Set lowerBoundConst d (appendSample S₁ S₂)).card = d} := by
  set m₁ := m1Count lowerBoundConst d (m + m); set m₂ := m2Count lowerBoundConst d (m + m)
  obtain ⟨_, _, _, hm₁_ge4d, hm₂_ge16, _, _, _, _, _⟩ := partition_scale_bounds hd hm hd_le
  let Psel : Finset (Fin m₁ × Fin m₂) :=
    L1CoarseSet lowerBoundConst d (appendSample S₁ S₁) ×ˢ (Finset.univ : Finset (Fin m₂))
  have hL1_indep : ∀ S₂ : Fin m → UnitInterval01,
      L1CoarseSet lowerBoundConst d (appendSample S₁ S₂) =
        L1CoarseSet lowerBoundConst d (appendSample S₁ S₁) := fun S₂ ↦ by
    rw [L1CoarseSet_appendSample_eq_map_L2Set, L1CoarseSet_appendSample_eq_map_L2Set]
  have hPsel_card : Psel.card = m₂ * d := by
    dsimp [Psel]; rw [Finset.card_product, card_L1CoarseSet_appendSample, hS₁, Finset.card_univ,
      Fintype.card_fin, Nat.mul_comm]
  let e : Fin (m₂ * d) ≃ {p // p ∈ Psel} := (finCongr hPsel_card.symm).trans Psel.equivFin.symm
  let B : Fin (m₂ * d) → Set UnitInterval01 := fun a ↦ fineSubinterval m₁ m₂ (e a).1
  have hB_meas : ∀ a, MeasurableSet (B a) := fun a ↦ measurableSet_fineSubinterval m₁ m₂ (e a).1
  have hB_disj : (Set.univ : Set (Fin (m₂ * d))).PairwiseDisjoint B := fun a₁ _ a₂ _ hne ↦
    pairwiseDisjoint_fineSubinterval m₁ m₂ trivial trivial
      fun h ↦ hne (e.injective (Subtype.ext h))
  have hq : 0 < 1 / ((m₁ : ℝ) * (m₂ : ℝ)) :=
    one_div_pos.mpr (mul_pos (Nat.cast_pos.mpr (by omega)) (by positivity))
  have hB_prob : ∀ a, uniform01.real (B a) = 1 / ((m₁ : ℝ) * (m₂ : ℝ)) :=
    fun a ↦ uniform01_real_fineSubinterval m₁ m₂ (e a).1
  have hcoup := coupon_collector_empty_ge_geom_sum uniform01 hd (by nlinarith) B hB_meas hB_disj
    hq hB_prob m
  have hgeom := fine_coupon_geom_sum_ge_sqrt_two_thirds hd hm hd_le hq.le
    (mul_cell_prob_le_one uniform01 B hB_meas hB_disj hB_prob)
  have hev :
      {S₂ : Fin m → UnitInterval01 | (L1Set lowerBoundConst d (appendSample S₁ S₂)).card = d} =
        {S₂ | d ≤ (emptyCells B S₂).card} := by
    ext S₂; simp only [Set.mem_ofPred_eq, card_L1Set_eq_iff]
    let emb : Fin (m₂ * d) ↪ Fin m₁ × Fin m₂ :=
      ⟨fun a ↦ (e a).1, fun a₁ a₂ h ↦ e.injective (Subtype.ext h)⟩
    have himg : emptyFineSecondHalf lowerBoundConst d (appendSample S₁ S₂) =
        (emptyCells B S₂).map emb := by
      ext p; simp only [mem_emptyFineSecondHalf_appendSample_iff, hL1_indep S₂, Finset.mem_map,
        mem_emptyCells_iff, emb, B]
      refine ⟨fun ⟨hp1, hp2⟩ ↦ ?_, fun ⟨a, ha, hp⟩ ↦ hp ▸ ⟨(Finset.mem_product.mp (e a).2).1, ha⟩⟩
      have hp_mem : p ∈ Psel := Finset.mem_product.mpr ⟨hp1, Finset.mem_univ p.2⟩
      let a := e.symm ⟨p, hp_mem⟩
      have ha : (e a).1 = p := congrArg Subtype.val (e.apply_symm_apply ⟨p, hp_mem⟩)
      exact ⟨a, by rwa [ha], ha⟩
    rw [himg, Finset.card_map]
  rw [hev]; exact hgeom.trans hcoup

/-- **Conditional Coupon-Collector Bound**: for $1 \le d$, $1 \le m$, and $d \le 3 m$, conditioned
on $E_1$ under $P^m \times P^m$, the event $E_2$ holds with conditional probability at least
$\sqrt{2 / 3}$. -/
theorem cond_prob_eventE2_given_eventE1_ge_sqrt_two_thirds {d m : ℕ} (hd : 1 ≤ d) (hm : 1 ≤ m)
    (hd_le : d ≤ 3 * m) :
    √((2 : ℝ) / 3) ≤
      (ProbabilityTheory.cond
        ((iidSampleMeasure uniform01 m).prod (iidSampleMeasure uniform01 m))
        (eventE1 lowerBoundConst d m)).real (eventE2 lowerBoundConst d m) := by
  classical
  let μ₁ := iidSampleMeasure uniform01 m; let μ₂ := μ₁.prod μ₁
  let E₁_base : Set (Fin m → UnitInterval01) := {S₁ | (L2Set lowerBoundConst d S₁).card = d}
  have hE₁_base_meas : MeasurableSet E₁_base :=
    (measurable_card_L2Set lowerBoundConst d m) (measurableSet_singleton d)
  have hE₁_prob_eq : μ₂.real (eventE1 lowerBoundConst d m) = μ₁.real E₁_base := by
    rw [show eventE1 lowerBoundConst d m = E₁_base ×ˢ Set.univ by
        ext p; simp [eventE1_def, E₁_base],
      Measure.real, Measure.prod_prod, measure_univ, mul_one, ← Measure.real]
  have hE₁_pos : 0 < μ₁.real E₁_base :=
    (Real.sqrt_pos.mpr (by norm_num)).trans_le (prob_card_L2Set_ge_sqrt_two_thirds hd hm hd_le)
  have hinter_meas : MeasurableSet (eventE1 lowerBoundConst d m ∩ eventE2 lowerBoundConst d m) :=
    (measurableSet_eventE1 lowerBoundConst d m).inter (measurableSet_eventE2 lowerBoundConst d m)
  have hlintegral : ENNReal.ofReal (√((2 : ℝ) / 3)) * μ₁ E₁_base ≤
      μ₂ (eventE1 lowerBoundConst d m ∩ eventE2 lowerBoundConst d m) := by
    rw [Measure.prod_apply hinter_meas, ← lintegral_indicator_const hE₁_base_meas]
    refine lintegral_mono fun S₁ ↦ ?_
    by_cases hS₁ : S₁ ∈ E₁_base
    · rw [Set.indicator_of_mem hS₁,
        show Prod.mk S₁ ⁻¹' (eventE1 lowerBoundConst d m ∩ eventE2 lowerBoundConst d m) =
          {S₂ | (L1Set lowerBoundConst d (appendSample S₁ S₂)).card = d} by
          ext S₂; simp [mem_eventE1_iff, mem_eventE2_iff,
            show (L2Set lowerBoundConst d S₁).card = d from hS₁]]
      exact (ENNReal.ofReal_le_ofReal
        (fiber_card_L1Set_ge_sqrt_two_thirds hd hm hd_le hS₁)).trans_eq
        (ENNReal.ofReal_toReal (measure_ne_top μ₁ _))
    · simp [Set.indicator_of_notMem hS₁]
  have htoReal := ENNReal.toReal_mono (measure_ne_top μ₂ _) hlintegral
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.sqrt_nonneg _), ← Measure.real,
    ← Measure.real] at htoReal
  rwa [cond_real_apply μ₂ (measurableSet_eventE1 lowerBoundConst d m), hE₁_prob_eq,
    le_div_iff₀ hE₁_pos]

/-- **High-Probability Lower Bound on $|L_1(S_1, S_2)| = d$**: for $1 \le d$, $1 \le m$, and
$d \le 3 m$, independent samples $(S_1, S_2) \sim P^m \times P^m$ from `uniform01` satisfy
$|L_1(\mathrm{lowerBoundConst}, d, (S_1, S_2))| = d$ with probability at least $2 / 3$. -/
theorem prob_card_L1Set_appendSample_ge_two_thirds {d m : ℕ} (hd : 1 ≤ d) (hm : 1 ≤ m)
    (hd_le : d ≤ 3 * m) :
    2 / 3 ≤ ((iidSampleMeasure uniform01 m).prod (iidSampleMeasure uniform01 m)).real
      (eventE2 lowerBoundConst d m) := by
  let μ₁ := iidSampleMeasure uniform01 m; let μ₂ := μ₁.prod μ₁
  have hE₁_eq : μ₂.real (eventE1 lowerBoundConst d m) =
      μ₁.real {S₁ : Fin m → UnitInterval01 | (L2Set lowerBoundConst d S₁).card = d} := by
    rw [show eventE1 lowerBoundConst d m =
        {S₁ | (L2Set lowerBoundConst d S₁).card = d} ×ˢ Set.univ by ext p; simp [eventE1_def],
      Measure.real, Measure.prod_prod, measure_univ, mul_one, ← Measure.real]
  have hmul_eq : (ProbabilityTheory.cond μ₂ (eventE1 lowerBoundConst d m)).real
      (eventE2 lowerBoundConst d m) * μ₂.real (eventE1 lowerBoundConst d m) =
      μ₂.real (eventE1 lowerBoundConst d m ∩ eventE2 lowerBoundConst d m) := by
    have h := congrArg ENNReal.toReal
      (cond_mul_eq_inter (measurableSet_eventE1 lowerBoundConst d m)
        (eventE2 lowerBoundConst d m) μ₂)
    rwa [ENNReal.toReal_mul, ← Measure.real, ← Measure.real] at h
  calc (2 : ℝ) / 3 = √((2 : ℝ) / 3) * √((2 : ℝ) / 3) := (Real.mul_self_sqrt (by norm_num)).symm
    _ ≤ (ProbabilityTheory.cond μ₂ (eventE1 lowerBoundConst d m)).real
          (eventE2 lowerBoundConst d m) * μ₂.real (eventE1 lowerBoundConst d m) :=
      mul_le_mul (cond_prob_eventE2_given_eventE1_ge_sqrt_two_thirds hd hm hd_le)
        (hE₁_eq.symm ▸ prob_card_L2Set_ge_sqrt_two_thirds hd hm hd_le)
        (Real.sqrt_nonneg _) measureReal_nonneg
    _ = μ₂.real (eventE1 lowerBoundConst d m ∩ eventE2 lowerBoundConst d m) := hmul_eq
    _ ≤ μ₂.real (eventE2 lowerBoundConst d m) := measureReal_mono Set.inter_subset_right

/-! ### 3. Generalization Error Lower Bound for Simon's Majority-of-Three -/

/-- Universal constant $c := 1 / (64\,\mathrm{lowerBoundConst}) > 0$ in the PAC error lower bound
for Simon's Majority-of-Three learner. -/
def lowerBoundRateConst : ℝ := 1 / (64 * lowerBoundConst)

theorem lowerBoundRateConst_def : lowerBoundRateConst = 1 / (64 * lowerBoundConst) := by rfl

theorem lowerBoundRateConst_pos : 0 < lowerBoundRateConst := by
  rw [lowerBoundRateConst_def]; have := lowerBoundConst_pos; positivity

section RateAndTripleHelpers

private lemma truncLog_iter_le_four_mul_log_log {x : ℝ} (hx : 1 ≤ x) :
    (1 / 4 : ℝ) * truncLog (truncLog x) ≤ Real.log (Real.log (Real.exp 64 * x)) := by
  have hx_pos : 0 < x := zero_lt_one.trans_le hx
  have hlogx_nonneg : 0 ≤ Real.log x := Real.log_nonneg hx
  rw [Real.log_mul (Real.exp_pos 64).ne' hx_pos.ne', Real.log_exp]
  by_cases htl : truncLog x ≤ 4
  · rw [truncLog_eq_two_of_le_four (truncLog_pos x).le htl]
    have he1 : Real.exp 1 ≤ 64 + Real.log x := by linarith [Real.exp_one_lt_d9]
    have hlog1 := Real.log_le_log (Real.exp_pos 1) he1
    rw [Real.log_exp] at hlog1; linarith
  · push Not at htl
    have hlogb_eq : truncLog x = Real.logb 2 x := by
      have hdef := truncLog_def x
      have hgt2 : 2 ≤ Real.logb 2 x := by
        by_contra hlt; rw [hdef, max_eq_left (le_of_not_ge hlt)] at htl; linarith
      rw [hdef, max_eq_right hgt2]
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
    have hhalf_lt : (1 / 2 : ℝ) * truncLog x ≤ 64 + Real.log x := by
      have h2 : Real.log 2 * truncLog x = Real.log x := by
        rw [hlogb_eq, Real.logb, mul_div_cancel₀ _ hlog2_pos.ne']
      nlinarith [Real.log_two_gt_d9]
    have hlog_ge := Real.log_le_log (by linarith : 0 < (1 / 2 : ℝ) * truncLog x) hhalf_lt
    have hlhs_eq : Real.log ((1 / 2 : ℝ) * truncLog x) =
        Real.log 2 * (truncLog (truncLog x) - 1) := by
      rw [Real.log_mul (by norm_num) (by linarith), show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num,
        Real.log_inv, truncLog_eq_logb_of_four_le htl.le, Real.logb]
      field_simp [hlog2_pos.ne']; ring
    nlinarith [two_le_truncLog (truncLog x), Real.log_two_gt_d9]

private lemma logb_two_iter_le_truncLog_iter {x : ℝ} (hx : 2 < x) :
    Real.logb 2 (Real.logb 2 x) ≤ truncLog (truncLog x) := by
  have hpos : 0 < Real.logb 2 x :=
    (Real.logb_self_eq_one one_lt_two ▸
      Real.logb_lt_logb one_lt_two (by norm_num : (0 : ℝ) < 2) hx).trans' zero_lt_one
  exact (Real.logb_le_logb_of_le one_lt_two hpos (logb_two_le_truncLog x)).trans
    (logb_two_le_truncLog (truncLog x))

private lemma div_m1_m2_ge_log_log {d m : ℕ} (hd : 1 ≤ d) (hm : 1 ≤ m) (hd3m : d ≤ 3 * m) :
    (d : ℝ) * Real.log (Real.log (2 * lowerBoundConst * (m : ℝ) / (d : ℝ))) /
        (16 * lowerBoundConst * (m : ℝ)) ≤
      (d : ℝ) / ((m1Count lowerBoundConst d (m + m) : ℝ) *
        (m2Count lowerBoundConst d (m + m) : ℝ)) := by
  obtain ⟨_, _, _, hm₁_ge4d, hm₂_ge16, _, _, _, hm₁m₂_le, _⟩ := partition_scale_bounds hd hm hd3m
  have hprod_pos : 0 < (m1Count lowerBoundConst d (m + m) : ℝ) *
      (m2Count lowerBoundConst d (m + m) : ℝ) :=
    mul_pos (Nat.cast_pos.mpr (by omega)) (by positivity)
  have hdiv := div_le_div_of_nonneg_left (Nat.cast_nonneg d) hprod_pos hm₁m₂_le
  rwa [div_div_eq_mul_div] at hdiv

private lemma rate_lowerBound_of_scale {n m d : ℕ} (hd : 1 ≤ d) (hdn : d ≤ n) (hm : 1 ≤ m)
    (hd3m : d ≤ 3 * m) (hnm : n ≤ 6 * m) :
    ((n : ℝ) / (m : ℝ)) * lowerBoundRateConst *
        (((d : ℝ) / (n : ℝ)) * truncLog (truncLog ((n : ℝ) / (d : ℝ)))) ≤
      (d : ℝ) / ((m1Count lowerBoundConst d (m + m) : ℝ) *
        (m2Count lowerBoundConst d (m + m) : ℝ)) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (le_trans hd hdn)
  have hC_pos : 0 < lowerBoundConst := lowerBoundConst_pos
  have hx_ge1 : 1 ≤ (n : ℝ) / (d : ℝ) := (one_le_div hd_pos).mpr (by exact_mod_cast hdn)
  have hu_ge : Real.exp 64 * ((n : ℝ) / (d : ℝ)) ≤ 2 * lowerBoundConst * (m : ℝ) / (d : ℝ) := by
    rw [lowerBoundConst_def, ← mul_div_assoc]; refine div_le_div_of_nonneg_right ?_ hd_pos.le
    have hnm_r : (n : ℝ) ≤ 6 * (m : ℝ) := by exact_mod_cast hnm
    nlinarith [Real.exp_pos 64]
  have he64x_gt1 : 1 < Real.exp 64 * ((n : ℝ) / (d : ℝ)) := by
    have : (2 : ℝ) ≤ Real.exp 64 := by
      linarith [Real.exp_one_gt_d9, Real.exp_le_exp.mpr (by norm_num : (1 : ℝ) ≤ 64)]
    nlinarith
  have hlogL_ge : (1 / 4 : ℝ) * truncLog (truncLog ((n : ℝ) / (d : ℝ))) ≤
      Real.log (Real.log (2 * lowerBoundConst * (m : ℝ) / (d : ℝ))) :=
    (truncLog_iter_le_four_mul_log_log hx_ge1).trans
      (Real.log_le_log (Real.log_pos he64x_gt1)
        (Real.log_le_log (zero_lt_one.trans he64x_gt1) hu_ge))
  calc ((n : ℝ) / (m : ℝ)) * lowerBoundRateConst *
          (((d : ℝ) / (n : ℝ)) * truncLog (truncLog ((n : ℝ) / (d : ℝ))))
        = ((d : ℝ) / (16 * lowerBoundConst * (m : ℝ))) *
            ((1 / 4 : ℝ) * truncLog (truncLog ((n : ℝ) / (d : ℝ)))) := by
          rw [lowerBoundRateConst_def]; field_simp [hC_pos.ne', hm_pos.ne', hn_pos.ne']; ring
    _ ≤ ((d : ℝ) / (16 * lowerBoundConst * (m : ℝ))) *
          Real.log (Real.log (2 * lowerBoundConst * (m : ℝ) / (d : ℝ))) :=
      mul_le_mul_of_nonneg_left hlogL_ge (by positivity)
    _ = (d : ℝ) * Real.log (Real.log (2 * lowerBoundConst * (m : ℝ) / (d : ℝ))) /
          (16 * lowerBoundConst * (m : ℝ)) := by ring
    _ ≤ (d : ℝ) / ((m1Count lowerBoundConst d (m + m) : ℝ) *
          (m2Count lowerBoundConst d (m + m) : ℝ)) := div_m1_m2_ge_log_log hd hm hd3m

/-- Deterministic rate lower bound in the total-sample-size-$n$ scaling ($m = n / 3$, $6 \mid n$,
$1 \le d \le n$). -/
theorem rate_lowerBound_totalSample_truncLog {n d : ℕ} (hn6 : 6 ∣ n) (hd : 1 ≤ d)
    (hdn : d ≤ n) :
    3 * lowerBoundRateConst *
        (((d : ℝ) / (n : ℝ)) * truncLog (truncLog ((n : ℝ) / (d : ℝ)))) ≤
      (d : ℝ) / ((m1Count lowerBoundConst d (n / 3 + n / 3) : ℝ) *
        (m2Count lowerBoundConst d (n / 3 + n / 3) : ℝ)) := by
  have hm_pos : (0 : ℝ) < ((n / 3 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have h3 : (n : ℝ) / ((n / 3 : ℕ) : ℝ) = 3 := by
    rw [div_eq_iff hm_pos.ne']; exact_mod_cast (by omega : n = 3 * (n / 3))
  simpa [h3] using rate_lowerBound_of_scale hd hdn (m := n / 3) (by omega) (by omega) (by omega)

/-- Deterministic rate lower bound in the sub-sample-size-$n$ scaling ($m = n$,
$1 \le d \le n$). -/
theorem rate_lowerBound_subSample_truncLog {n d : ℕ} (hd : 1 ≤ d) (hdn : d ≤ n) :
    lowerBoundRateConst *
        (((d : ℝ) / (n : ℝ)) * truncLog (truncLog ((n : ℝ) / (d : ℝ)))) ≤
      (d : ℝ) / ((m1Count lowerBoundConst d (n + n) : ℝ) *
        (m2Count lowerBoundConst d (n + n) : ℝ)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (le_trans hd hdn)
  simpa [div_self hn_pos.ne'] using
    rate_lowerBound_of_scale hd hdn (le_trans hd hdn) (by omega) (by omega)

private lemma prod3_lift_first_two {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] (μ : Measure α) [IsProbabilityMeasure μ] (ν : Measure β)
    [IsProbabilityMeasure ν] (τ : Measure γ) [IsProbabilityMeasure τ] {A : Set (α × β)}
    (hA : MeasurableSet A) :
    (μ.prod (ν.prod τ)).real {S : α × β × γ | (S.1, S.2.1) ∈ A} = (μ.prod ν).real A := by
  rw [show {S : α × β × γ | (S.1, S.2.1) ∈ A} =
        (MeasurableEquiv.prodAssoc).symm ⁻¹' (A ×ˢ Set.univ) by
      ext ⟨a, b, c⟩; simp [MeasurableEquiv.prodAssoc, Equiv.prodAssoc],
    Measure.real, ← Measure.prodAssoc_prod, Measure.map_apply MeasurableEquiv.prodAssoc.measurable
      (MeasurableEquiv.prodAssoc.symm.measurable (hA.prod MeasurableSet.univ)),
    show MeasurableEquiv.prodAssoc ⁻¹'
        ((MeasurableEquiv.prodAssoc).symm ⁻¹' (A ×ˢ (Set.univ : Set γ))) = A ×ˢ Set.univ by
      ext ⟨⟨a, b⟩, c⟩; simp,
    Measure.prod_prod, measure_univ, mul_one, ← Measure.real]

private lemma badIntervalERM_lowerBound_of_rate {m d : ℕ} (hd : 1 ≤ d) (hm : 1 ≤ m)
    (hd3m : d ≤ 3 * m) {B : ℝ}
    (hB : B ≤ (d : ℝ) / ((m1Count lowerBoundConst d (m + m) : ℝ) *
      (m2Count lowerBoundConst d (m + m) : ℝ))) :
    2 / 3 ≤ ((iidSampleMeasure uniform01 m).prod
        ((iidSampleMeasure uniform01 m).prod (iidSampleMeasure uniform01 m))).real
      {S : (Fin m → UnitInterval01) × (Fin m → UnitInterval01) × (Fin m → UnitInterval01) |
        B ≤ pacError uniform01 zeroTarget
          (simonMajOfThree (badIntervalERM lowerBoundConst d) zeroTarget S.1 S.2.1 S.2.2)} := by
  have hprob := prob_card_L1Set_appendSample_ge_two_thirds hd hm hd3m
  rw [← prod3_lift_first_two (iidSampleMeasure uniform01 m) (iidSampleMeasure uniform01 m)
    (iidSampleMeasure uniform01 m) (measurableSet_eventE2 lowerBoundConst d m)] at hprob
  refine hprob.trans (measureReal_mono fun S hS ↦ ?_)
  simp only [Set.mem_ofPred_eq, mem_eventE2_iff] at hS ⊢
  exact hB.trans
    (pacError_simonMajOfThree_badIntervalERM_ge_of_card_eq lowerBoundConst d hS S.2.2)

private lemma mul_logb_le_mul_truncLog {n d : ℕ} (hd : 1 ≤ d) (hdn : 2 * d < n) {κ : ℝ}
    (hκ : 0 ≤ κ) :
    κ * (((d : ℝ) / (n : ℝ)) * Real.logb 2 (Real.logb 2 ((n : ℝ) / (d : ℝ)))) ≤
      κ * (((d : ℝ) / (n : ℝ)) * truncLog (truncLog ((n : ℝ) / (d : ℝ)))) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
  have hgt2 : 2 < (n : ℝ) / (d : ℝ) := (lt_div_iff₀ hd_pos).mpr (by exact_mod_cast hdn)
  rw [← mul_assoc, ← mul_assoc]
  exact mul_le_mul_of_nonneg_left (logb_two_iter_le_truncLog_iter hgt2) (by positivity)

end RateAndTripleHelpers

/-- **Explicit-Witness Lower Bound for Simon's Majority-of-Three (Total Sample Size $n$,
`truncLog`)**: on $S_1, S_2, S_3 \sim P^{n / 3}$ from `uniform01` ($6 \mid n$, $1 \le d \le n$),
`simonMajOfThree (badIntervalERM lowerBoundConst d) zeroTarget` incurs PAC error at least
$3\,\mathrm{lowerBoundRateConst}\,(d / n)\,\mathrm{truncLog}(\mathrm{truncLog}(n / d))$ with
probability at least $2 / 3$. -/
theorem simonMajOfThree_badIntervalERM_lowerBound_totalSample_truncLog {n d : ℕ} (hn6 : 6 ∣ n)
    (hd : 1 ≤ d) (hdn : d ≤ n) :
    2 / 3 ≤ ((iidSampleMeasure uniform01 (n / 3)).prod
        ((iidSampleMeasure uniform01 (n / 3)).prod (iidSampleMeasure uniform01 (n / 3)))).real
      {S | 3 * lowerBoundRateConst *
            (((d : ℝ) / (n : ℝ)) * truncLog (truncLog ((n : ℝ) / (d : ℝ)))) ≤
          pacError uniform01 zeroTarget
            (simonMajOfThree (badIntervalERM lowerBoundConst d) zeroTarget S.1 S.2.1 S.2.2)} :=
  badIntervalERM_lowerBound_of_rate hd (by omega) (by omega)
    (rate_lowerBound_totalSample_truncLog hn6 hd hdn)

/-- **Explicit-Witness Lower Bound for Simon's Majority-of-Three (Total Sample Size $n$,
`Real.logb 2`)**: base-$2$ logarithm companion to
`simonMajOfThree_badIntervalERM_lowerBound_totalSample_truncLog` in the regime $2 d < n$ where
both nested base-$2$ logarithms are strictly positive. -/
theorem simonMajOfThree_badIntervalERM_lowerBound_totalSample_log2 {n d : ℕ} (hn6 : 6 ∣ n)
    (hd : 1 ≤ d) (hdn : 2 * d < n) :
    2 / 3 ≤ ((iidSampleMeasure uniform01 (n / 3)).prod
        ((iidSampleMeasure uniform01 (n / 3)).prod (iidSampleMeasure uniform01 (n / 3)))).real
      {S | 3 * lowerBoundRateConst *
            (((d : ℝ) / (n : ℝ)) * Real.logb 2 (Real.logb 2 ((n : ℝ) / (d : ℝ)))) ≤
          pacError uniform01 zeroTarget
            (simonMajOfThree (badIntervalERM lowerBoundConst d) zeroTarget S.1 S.2.1 S.2.2)} :=
  badIntervalERM_lowerBound_of_rate hd (by omega) (by omega)
    ((mul_logb_le_mul_truncLog hd hdn (by linarith [lowerBoundRateConst_pos])).trans
      (rate_lowerBound_totalSample_truncLog hn6 hd (by omega)))

/-- **Explicit-Witness Lower Bound for Simon's Majority-of-Three (Sub-Sample Size $n$,
`truncLog`)**: on $S_1, S_2, S_3 \sim P^n$ from `uniform01` ($1 \le d \le n$),
`simonMajOfThree (badIntervalERM lowerBoundConst d) zeroTarget` incurs PAC error at least
$\mathrm{lowerBoundRateConst}\,(d / n)\,\mathrm{truncLog}(\mathrm{truncLog}(n / d))$ with
probability at least $2 / 3$. -/
theorem simonMajOfThree_badIntervalERM_lowerBound_subSample_truncLog {n d : ℕ} (hd : 1 ≤ d)
    (hdn : d ≤ n) :
    2 / 3 ≤ ((iidSampleMeasure uniform01 n).prod
        ((iidSampleMeasure uniform01 n).prod (iidSampleMeasure uniform01 n))).real
      {S | lowerBoundRateConst * (((d : ℝ) / (n : ℝ)) * truncLog (truncLog ((n : ℝ) / (d : ℝ)))) ≤
          pacError uniform01 zeroTarget
            (simonMajOfThree (badIntervalERM lowerBoundConst d) zeroTarget S.1 S.2.1 S.2.2)} :=
  badIntervalERM_lowerBound_of_rate hd (le_trans hd hdn) (by omega)
    (rate_lowerBound_subSample_truncLog hd hdn)

/-- **Explicit-Witness Lower Bound for Simon's Majority-of-Three (Sub-Sample Size $n$,
`Real.logb 2`)**: base-$2$ logarithm companion to
`simonMajOfThree_badIntervalERM_lowerBound_subSample_truncLog` in the regime $2 d < n$ where both
nested base-$2$ logarithms are strictly positive. -/
theorem simonMajOfThree_badIntervalERM_lowerBound_subSample_log2 {n d : ℕ} (hd : 1 ≤ d)
    (hdn : 2 * d < n) :
    2 / 3 ≤ ((iidSampleMeasure uniform01 n).prod
        ((iidSampleMeasure uniform01 n).prod (iidSampleMeasure uniform01 n))).real
      {S | lowerBoundRateConst *
            (((d : ℝ) / (n : ℝ)) * Real.logb 2 (Real.logb 2 ((n : ℝ) / (d : ℝ)))) ≤
          pacError uniform01 zeroTarget
            (simonMajOfThree (badIntervalERM lowerBoundConst d) zeroTarget S.1 S.2.1 S.2.2)} :=
  badIntervalERM_lowerBound_of_rate hd (by omega) (by omega)
    ((mul_logb_le_mul_truncLog hd hdn lowerBoundRateConst_pos.le).trans
      (rate_lowerBound_subSample_truncLog hd (by omega)))

/-- **Lower Bound for Simon's Majority-of-Three (Total Sample Size $n$, `truncLog`)**: there
exists a universal constant $c > 0$ such that for every sample size $n$ divisible by $6$ and
every $1 \le d \le n$, there exist $\mathcal{F} \subseteq \{0, 1\}^{[0, 1]}$ of exact VC
dimension $4 d$, a probability distribution $P$ on $[0, 1]$, a target $f^\star \in \mathcal{F}$,
and an ERM learner $\widehat{f}$ for $\mathcal{F}$ whose prefix Majority-of-Three vote on three
equal pieces $S_1, S_2, S_3 \sim P^{n / 3}$ incurs PAC error at least
$c\,(d / n)\,\mathrm{truncLog}(\mathrm{truncLog}(n / d))$ with probability at least $2 / 3$. -/
theorem simon_majority_lower_bound_totalSample_truncLog :
    ∃ c : ℝ, 0 < c ∧ ∀ ⦃n d : ℕ⦄, 6 ∣ n → 1 ≤ d → d ≤ n →
      ∃ (ℱ : Set (UnitInterval01 → Bool)) (P : Measure UnitInterval01)
        (_ : IsProbabilityMeasure P) (f_star : UnitInterval01 → Bool)
        (f_hat : Learner UnitInterval01),
        HasVCDimFun ℱ (4 * d) ∧ f_star ∈ ℱ ∧ IsERM ℱ f_hat ∧
        2 / 3 ≤ ((iidSampleMeasure P (n / 3)).prod
            ((iidSampleMeasure P (n / 3)).prod (iidSampleMeasure P (n / 3)))).real
          {S | c * (((d : ℝ) / (n : ℝ)) * truncLog (truncLog ((n : ℝ) / (d : ℝ)))) ≤
              pacError P f_star (simonMajOfThree f_hat f_star S.1 S.2.1 S.2.2)} :=
  ⟨3 * lowerBoundRateConst, by linarith [lowerBoundRateConst_pos], fun _ d hn6 hd hdn ↦
    ⟨unionOfIocClass d, uniform01, inferInstance, zeroTarget, badIntervalERM lowerBoundConst d,
      hasVCDimFun_unionOfIocClass d, zeroTarget_mem_unionOfIocClass d,
      isERM_badIntervalERM lowerBoundConst d,
      simonMajOfThree_badIntervalERM_lowerBound_totalSample_truncLog hn6 hd hdn⟩⟩

/-- **Lower Bound for Simon's Majority-of-Three (Total Sample Size $n$, `Real.logb 2`)**: base-$2$
logarithm companion to `simon_majority_lower_bound_totalSample_truncLog` in the regime $2 d < n$
where both nested base-$2$ logarithms are strictly positive. -/
theorem simon_majority_lower_bound_totalSample :
    ∃ c : ℝ, 0 < c ∧ ∀ ⦃n d : ℕ⦄, 6 ∣ n → 1 ≤ d → 2 * d < n →
      ∃ (ℱ : Set (UnitInterval01 → Bool)) (P : Measure UnitInterval01)
        (_ : IsProbabilityMeasure P) (f_star : UnitInterval01 → Bool)
        (f_hat : Learner UnitInterval01),
        HasVCDimFun ℱ (4 * d) ∧ f_star ∈ ℱ ∧ IsERM ℱ f_hat ∧
        2 / 3 ≤ ((iidSampleMeasure P (n / 3)).prod
            ((iidSampleMeasure P (n / 3)).prod (iidSampleMeasure P (n / 3)))).real
          {S | c * (((d : ℝ) / (n : ℝ)) * Real.logb 2 (Real.logb 2 ((n : ℝ) / (d : ℝ)))) ≤
              pacError P f_star (simonMajOfThree f_hat f_star S.1 S.2.1 S.2.2)} :=
  ⟨3 * lowerBoundRateConst, by linarith [lowerBoundRateConst_pos], fun _ d hn6 hd hdn ↦
    ⟨unionOfIocClass d, uniform01, inferInstance, zeroTarget, badIntervalERM lowerBoundConst d,
      hasVCDimFun_unionOfIocClass d, zeroTarget_mem_unionOfIocClass d,
      isERM_badIntervalERM lowerBoundConst d,
      simonMajOfThree_badIntervalERM_lowerBound_totalSample_log2 hn6 hd hdn⟩⟩

/-- **Lower Bound for Simon's Majority-of-Three (Sub-Sample Size $n$, `truncLog`)**: there exists
a universal constant $c > 0$ such that for every $n$ divisible by $6$ and every $1 \le d \le n$,
there exist $\mathcal{F} \subseteq \{0, 1\}^{[0, 1]}$ of exact VC dimension $4 d$, a probability
distribution $P$ on $[0, 1]$, a target $f^\star \in \mathcal{F}$, and an ERM learner $\widehat{f}$
for $\mathcal{F}$ whose prefix Majority-of-Three vote on i.i.d. samples $S_1, S_2, S_3 \sim P^n$
incurs PAC error at least $c\,(d / n)\,\mathrm{truncLog}(\mathrm{truncLog}(n / d))$ with
probability at least $2 / 3$. -/
theorem simon_majority_lower_bound_truncLog :
    ∃ c : ℝ, 0 < c ∧ ∀ ⦃n d : ℕ⦄, 6 ∣ n → 1 ≤ d → d ≤ n →
      ∃ (ℱ : Set (UnitInterval01 → Bool)) (P : Measure UnitInterval01)
        (_ : IsProbabilityMeasure P) (f_star : UnitInterval01 → Bool)
        (f_hat : Learner UnitInterval01),
        HasVCDimFun ℱ (4 * d) ∧ f_star ∈ ℱ ∧ IsERM ℱ f_hat ∧
        2 / 3 ≤ ((iidSampleMeasure P n).prod
            ((iidSampleMeasure P n).prod (iidSampleMeasure P n))).real
          {S | c * (((d : ℝ) / (n : ℝ)) * truncLog (truncLog ((n : ℝ) / (d : ℝ)))) ≤
              pacError P f_star (simonMajOfThree f_hat f_star S.1 S.2.1 S.2.2)} :=
  ⟨lowerBoundRateConst, lowerBoundRateConst_pos, fun _ d _ hd hdn ↦
    ⟨unionOfIocClass d, uniform01, inferInstance, zeroTarget, badIntervalERM lowerBoundConst d,
      hasVCDimFun_unionOfIocClass d, zeroTarget_mem_unionOfIocClass d,
      isERM_badIntervalERM lowerBoundConst d,
      simonMajOfThree_badIntervalERM_lowerBound_subSample_truncLog hd hdn⟩⟩

/-- **Lower Bound for Simon's Majority-of-Three (Sub-Sample Size $n$, `Real.logb 2`)**:
sub-sample-size-$n$ formulation on $S_1, S_2, S_3 \sim P^n$ with base-$2$ iterated logarithm in
the regime $2 d < n$ where both nested base-$2$ logarithms are strictly positive. -/
theorem simon_majority_lower_bound :
    ∃ c : ℝ, 0 < c ∧ ∀ ⦃n d : ℕ⦄, 6 ∣ n → 1 ≤ d → 2 * d < n →
      ∃ (ℱ : Set (UnitInterval01 → Bool)) (P : Measure UnitInterval01)
        (_ : IsProbabilityMeasure P) (f_star : UnitInterval01 → Bool)
        (f_hat : Learner UnitInterval01),
        HasVCDimFun ℱ (4 * d) ∧ f_star ∈ ℱ ∧ IsERM ℱ f_hat ∧
        2 / 3 ≤ ((iidSampleMeasure P n).prod
            ((iidSampleMeasure P n).prod (iidSampleMeasure P n))).real
          {S | c * (((d : ℝ) / (n : ℝ)) * Real.logb 2 (Real.logb 2 ((n : ℝ) / (d : ℝ)))) ≤
              pacError P f_star (simonMajOfThree f_hat f_star S.1 S.2.1 S.2.2)} :=
  ⟨lowerBoundRateConst, lowerBoundRateConst_pos, fun _ d _ hd hdn ↦
    ⟨unionOfIocClass d, uniform01, inferInstance, zeroTarget, badIntervalERM lowerBoundConst d,
      hasVCDimFun_unionOfIocClass d, zeroTarget_mem_unionOfIocClass d,
      isERM_badIntervalERM lowerBoundConst d,
      simonMajOfThree_badIntervalERM_lowerBound_subSample_log2 hd hdn⟩⟩

end Papers.arxiv_2403_08831
