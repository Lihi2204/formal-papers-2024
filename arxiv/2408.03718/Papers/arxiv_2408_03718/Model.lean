module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hsin-Lun Li, "A straightforward proof of
   the critical value in the Hegselmann-Krause model: up to one-half", arXiv:2408.03718,
   https://arxiv.org/abs/2408.03718. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Synchronous Hegselmann-Krause Model: Dynamics, Matching, and Order Preservation

Formalizes the synchronous one-dimensional Hegselmann-Krause opinion dynamics model, the
opinion graph, the uniform initial distribution on `[0, 1]^n`, the positive/negative coefficient
matching lemma, and order preservation under synchronous updates.

## Main declarations

- `Papers.arxiv_2408_03718.neighborSet`: confidence-interval neighborhood `N_i(x)`.
- `Papers.arxiv_2408_03718.hkStep`: synchronous Hegselmann-Krause update operator.
- `Papers.arxiv_2408_03718.hkOrbit`: discrete-time trajectory `t ↦ x(t)`.
- `Papers.arxiv_2408_03718.opinionGraph`: simple graph connecting agents within distance `ε`.
- `Papers.arxiv_2408_03718.IsConsensus`, `Papers.arxiv_2408_03718.AchievesConsensus`:
  static and finite-time consensus predicates.
- `Papers.arxiv_2408_03718.uniformUnitMeasure`, `Papers.arxiv_2408_03718.uniformOpinionMeasure`:
  canonical Lebesgue restriction on `[0, 1]` and its `n`-fold i.i.d. product measure.
- `Papers.arxiv_2408_03718.exists_nonneg_matching_sum`: Lemma 2 (`main.tex:101`).
- `Papers.arxiv_2408_03718.hkStep_le_of_le`, `Papers.arxiv_2408_03718.hkOrbit_le_of_le`:
  Lemma 3 (order-preserving, `main.tex:109`).

## Source correspondence

- `main.tex`: Section 1 (Introduction, `main.tex:79`), Lemma 2 (`main.tex:101`),
  and Lemma 3 (order-preserving, `main.tex:109`) (`arXiv:2408.03718v1`).

## Formalization Notes

None for the declarations in this module.
-/

public section

namespace Papers.arxiv_2408_03718

open MeasureTheory

section GraphAndConsensus

variable {ι : Type*}

/-- The opinion graph `𝒢(x)` on `ι` whose edges join distinct agents `i ≠ j` with
`|x i - x j| ≤ ε`. -/
def opinionGraph (ε : ℝ) (x : ι → ℝ) : SimpleGraph ι where
  Adj i j := i ≠ j ∧ |x i - x j| ≤ ε
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, by simpa [abs_sub_comm] using h.2⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Adjacency characterization for `opinionGraph`. -/
@[simp]
theorem opinionGraph_adj {ε : ℝ} {x : ι → ℝ} {i j : ι} :
    (opinionGraph ε x).Adj i j ↔ i ≠ j ∧ |x i - x j| ≤ ε := by
  unfold opinionGraph
  rfl

/-- Static consensus predicate: all agents hold the exact same opinion. -/
def IsConsensus (x : ι → ℝ) : Prop :=
  ∀ i j : ι, x i = x j

/-- Unfolding characterization of `IsConsensus`. -/
theorem isConsensus_iff {x : ι → ℝ} : IsConsensus x ↔ ∀ i j : ι, x i = x j := by
  unfold IsConsensus
  rfl

end GraphAndConsensus

section Dynamics

variable {ι : Type*} [Fintype ι]

/-- The confidence-threshold neighborhood `N_i(x) = {j | |x i - x j| ≤ ε}` of agent `i`. -/
noncomputable def neighborSet (ε : ℝ) (x : ι → ℝ) (i : ι) : Finset ι := by
  classical
  exact Finset.univ.filter fun j ↦ |x i - x j| ≤ ε

/-- Characterization of membership in `neighborSet ε x i`. -/
@[simp]
theorem mem_neighborSet {ε : ℝ} {x : ι → ℝ} {i j : ι} :
    j ∈ neighborSet ε x i ↔ |x i - x j| ≤ ε := by
  classical
  unfold neighborSet
  simp

/-- Symmetry of membership in `neighborSet`. -/
theorem mem_neighborSet_comm {ε : ℝ} {x : ι → ℝ} {i j : ι} :
    j ∈ neighborSet ε x i ↔ i ∈ neighborSet ε x j := by
  simp [abs_sub_comm]

/-- Every agent lies in its own neighborhood whenever `0 ≤ ε`. -/
theorem self_mem_neighborSet {ε : ℝ} (hε : 0 ≤ ε) (x : ι → ℝ) (i : ι) :
    i ∈ neighborSet ε x i := by
  simpa using hε

/-- Every agent's neighborhood is nonempty when `0 ≤ ε`. -/
theorem neighborSet_nonempty {ε : ℝ} (hε : 0 ≤ ε) (x : ι → ℝ) (i : ι) :
    (neighborSet ε x i).Nonempty :=
  ⟨i, self_mem_neighborSet hε x i⟩

/-- Every agent's neighborhood has strictly positive cardinality when `0 ≤ ε`. -/
theorem card_neighborSet_pos {ε : ℝ} (hε : 0 ≤ ε) (x : ι → ℝ) (i : ι) :
    0 < (neighborSet ε x i).card :=
  (neighborSet_nonempty hε x i).card_pos

/-- One step of the synchronous Hegselmann-Krause opinion dynamics:
`x_i' = (1 / |N_i(x)|) * ∑ j ∈ N_i(x), x_j`. -/
noncomputable def hkStep (ε : ℝ) (x : ι → ℝ) (i : ι) : ℝ :=
  (∑ j ∈ neighborSet ε x i, x j) / (neighborSet ε x i).card

/-- Unfolding formula for `hkStep`. -/
theorem hkStep_def (ε : ℝ) (x : ι → ℝ) (i : ι) :
    hkStep ε x i = (∑ j ∈ neighborSet ε x i, x j) / (neighborSet ε x i).card := by
  unfold hkStep
  rfl

/-- Discrete-time trajectory `t ↦ x(t)` generated by iterating `hkStep ε` from `x₀`. -/
noncomputable def hkOrbit (ε : ℝ) (x₀ : ι → ℝ) (t : ℕ) : ι → ℝ :=
  (hkStep ε)^[t] x₀

/-- Initial state `hkOrbit ε x₀ 0 = x₀`. -/
@[simp]
theorem hkOrbit_zero (ε : ℝ) (x₀ : ι → ℝ) : hkOrbit ε x₀ 0 = x₀ := by
  unfold hkOrbit
  rfl

/-- Step recurrence `hkOrbit ε x₀ (t + 1) = hkStep ε (hkOrbit ε x₀ t)`. -/
@[simp]
theorem hkOrbit_succ (ε : ℝ) (x₀ : ι → ℝ) (t : ℕ) :
    hkOrbit ε x₀ (t + 1) = hkStep ε (hkOrbit ε x₀ t) := by
  unfold hkOrbit
  exact Function.iterate_succ_apply' (hkStep ε) t x₀

/-- Semigroup property `hkOrbit ε x₀ (s + t) = hkOrbit ε (hkOrbit ε x₀ s) t`. -/
theorem hkOrbit_add (ε : ℝ) (x₀ : ι → ℝ) (s t : ℕ) :
    hkOrbit ε x₀ (s + t) = hkOrbit ε (hkOrbit ε x₀ s) t := by
  unfold hkOrbit
  rw [add_comm s t, Function.iterate_add_apply]

/-- Finite-time consensus predicate: the synchronous trajectory reaches a consensus state
at some time `T : ℕ`. -/
def AchievesConsensus (ε : ℝ) (x₀ : ι → ℝ) : Prop :=
  ∃ T : ℕ, IsConsensus (hkOrbit ε x₀ T)

/-- Unfolding characterization of `AchievesConsensus`. -/
theorem achievesConsensus_iff {ε : ℝ} {x₀ : ι → ℝ} :
    AchievesConsensus ε x₀ ↔ ∃ T : ℕ, IsConsensus (hkOrbit ε x₀ T) := by
  unfold AchievesConsensus
  rfl

/-- If `x` is already in consensus and `0 ≤ ε`, then `hkStep ε x = x`. -/
theorem hkStep_of_isConsensus {ε : ℝ} (hε : 0 ≤ ε) {x : ι → ℝ} (hx : IsConsensus x) :
    hkStep ε x = x := by
  rw [isConsensus_iff] at hx
  ext i
  have hsum : ∑ j ∈ neighborSet ε x i, x j = ∑ _j ∈ neighborSet ε x i, x i :=
    Finset.sum_congr rfl fun j _ ↦ hx j i
  have hcard : ((neighborSet ε x i).card : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (card_neighborSet_pos hε x i).ne'
  rw [hkStep_def, hsum, Finset.sum_const, nsmul_eq_mul, mul_div_cancel_left₀ _ hcard]

/-- Once consensus is achieved at time `T`, it persists for all `t ≥ T`. -/
theorem isConsensus_hkOrbit_of_le {ε : ℝ} (hε : 0 ≤ ε) {x₀ : ι → ℝ} {T t : ℕ}
    (hT : IsConsensus (hkOrbit ε x₀ T)) (hTt : T ≤ t) :
    IsConsensus (hkOrbit ε x₀ t) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hTt
  induction k with
  | zero => simpa using hT
  | succ k ih =>
    have hprev := ih (Nat.le_add_right T k)
    rw [← Nat.add_assoc, hkOrbit_succ, hkStep_of_isConsensus hε hprev]
    exact hprev

/-- Convex hull invariance: if `x j ∈ [a, b]` for all `j` and `0 ≤ ε`,
then `hkStep ε x i ∈ [a, b]`. -/
theorem hkStep_mem_Icc {ε a b : ℝ} (hε : 0 ≤ ε) {x : ι → ℝ}
    (hx : ∀ j, x j ∈ Set.Icc a b) (i : ι) :
    hkStep ε x i ∈ Set.Icc a b := by
  have hcard_pos : (0 : ℝ) < (neighborSet ε x i).card :=
    Nat.cast_pos.mpr (card_neighborSet_pos hε x i)
  rw [hkStep_def, Set.mem_Icc]
  constructor
  · rw [le_div_iff₀ hcard_pos]
    calc
      a * (neighborSet ε x i).card = ∑ _j ∈ neighborSet ε x i, a := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
      _ ≤ ∑ j ∈ neighborSet ε x i, x j :=
        Finset.sum_le_sum fun j _ ↦ (hx j).1
  · rw [div_le_iff₀ hcard_pos]
    calc
      ∑ j ∈ neighborSet ε x i, x j ≤ ∑ _j ∈ neighborSet ε x i, b :=
        Finset.sum_le_sum fun j _ ↦ (hx j).2
      _ = b * (neighborSet ε x i).card := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_comm]

/-- Unit-interval invariance along orbits: if `x₀ j ∈ [0, 1]` for all `j` and `0 ≤ ε`,
then `hkOrbit ε x₀ t i ∈ [0, 1]` for all `t` and `i`. -/
theorem hkOrbit_mem_Icc_zero_one {ε : ℝ} (hε : 0 ≤ ε) {x₀ : ι → ℝ}
    (hx₀ : ∀ j, x₀ j ∈ Set.Icc (0 : ℝ) 1) (t : ℕ) (i : ι) :
    hkOrbit ε x₀ t i ∈ Set.Icc (0 : ℝ) 1 := by
  induction t generalizing i with
  | zero => exact hx₀ i
  | succ t ih =>
    rw [hkOrbit_succ]
    exact hkStep_mem_Icc hε ih i

end Dynamics

section ProbabilitySpace

/-- The uniform probability measure on `[0, 1]`, realized as Lebesgue measure restricted
to `Set.Icc 0 1`. -/
noncomputable def uniformUnitMeasure : Measure ℝ :=
  volume.restrict (Set.Icc (0 : ℝ) 1)

/-- Unfolding formula for `uniformUnitMeasure`. -/
theorem uniformUnitMeasure_def :
    uniformUnitMeasure = volume.restrict (Set.Icc (0 : ℝ) 1) := by
  unfold uniformUnitMeasure
  rfl

/-- `uniformUnitMeasure` is a probability measure. -/
instance instIsProbabilityMeasureUniformUnitMeasure :
    IsProbabilityMeasure uniformUnitMeasure := by
  refine ⟨?_⟩
  rw [uniformUnitMeasure_def]
  simp

/-- The joint distribution of `n` i.i.d. `Uniform([0, 1])` initial opinions on `Fin n → ℝ`. -/
noncomputable def uniformOpinionMeasure (n : ℕ) : Measure (Fin n → ℝ) :=
  Measure.pi fun _ : Fin n ↦ uniformUnitMeasure

/-- Unfolding formula for `uniformOpinionMeasure`. -/
theorem uniformOpinionMeasure_def (n : ℕ) :
    uniformOpinionMeasure n = Measure.pi fun _ : Fin n ↦ uniformUnitMeasure := by
  unfold uniformOpinionMeasure
  rfl

/-- `uniformOpinionMeasure n` is a probability measure for every `n : ℕ`. -/
instance instIsProbabilityMeasureUniformOpinionMeasure (n : ℕ) :
    IsProbabilityMeasure (uniformOpinionMeasure n) := by
  rw [uniformOpinionMeasure_def]
  infer_instance

end ProbabilitySpace

section MatchingLemma

/-- **Lemma 2 (`main.tex:101`)**: Given real coefficients `λ_i` summing to `0` and vectors
`x_i` in a real vector space `V`, there exist nonnegative weights `c (j, k) ≥ 0` on pairs
`(j, k) ∈ ι × ι` supported on `{j | 0 < lam j} × {k | lam k < 0}` such that
`∑ i, λ i • x i = ∑ p : ι × ι, c p • (x p.1 - x p.2)` and
`∑ p : ι × ι, c p = ∑ j ∈ Finset.univ.filter (fun j ↦ 0 ≤ lam j), lam j`. -/
theorem exists_nonneg_matching_sum {ι V : Type*} [Fintype ι] [AddCommGroup V] [Module ℝ V]
    (lam : ι → ℝ) (hsum : ∑ i : ι, lam i = 0) (x : ι → V) :
    ∃ c : ι × ι → ℝ,
      (∀ p : ι × ι, 0 ≤ c p) ∧
      (∀ p : ι × ι, 0 < c p → 0 < lam p.1 ∧ lam p.2 < 0) ∧
      (∑ i : ι, lam i • x i = ∑ p : ι × ι, c p • (x p.1 - x p.2)) ∧
      (∑ p : ι × ι, c p = ∑ j ∈ Finset.univ.filter (fun j ↦ 0 ≤ lam j), lam j) := by
  classical
  let posPart : ι → ℝ := fun i ↦ max (lam i) 0
  let negPart : ι → ℝ := fun i ↦ max (-lam i) 0
  let P : ℝ := ∑ j : ι, posPart j
  have hpos_nonneg : ∀ i, 0 ≤ posPart i := fun i ↦ le_max_right _ _
  have hneg_nonneg : ∀ i, 0 ≤ negPart i := fun i ↦ le_max_right _ _
  have hdecomp : ∀ i, posPart i - negPart i = lam i := by
    intro i
    dsimp [posPart, negPart]
    rcases le_total (lam i) 0 with h | h
    · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h)]
      ring
    · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h)]
      ring
  have hP_pos_eq : P = ∑ j ∈ Finset.univ.filter (fun j ↦ 0 ≤ lam j), lam j := by
    have hsplit : P = (∑ j ∈ Finset.univ.filter (fun j ↦ 0 ≤ lam j), posPart j) +
        (∑ j ∈ Finset.univ.filter (fun j ↦ ¬ 0 ≤ lam j), posPart j) :=
      (Finset.sum_filter_add_sum_filter_not Finset.univ (fun j ↦ 0 ≤ lam j) posPart).symm
    have h1 : ∑ j ∈ Finset.univ.filter (fun j ↦ 0 ≤ lam j), posPart j =
        ∑ j ∈ Finset.univ.filter (fun j ↦ 0 ≤ lam j), lam j := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      exact max_eq_left (Finset.mem_filter.mp hj).2
    have h2 : ∑ j ∈ Finset.univ.filter (fun j ↦ ¬ 0 ≤ lam j), posPart j = 0 := by
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      exact max_eq_right (le_of_not_ge (Finset.mem_filter.mp hj).2)
    linarith
  have hP_neg : ∑ k : ι, negPart k = P := by
    have hdiff : ∑ i : ι, (posPart i - negPart i) = 0 := by
      simpa [hdecomp] using hsum
    rw [Finset.sum_sub_distrib] at hdiff
    linarith
  by_cases hP0 : P = 0
  · refine ⟨fun _ ↦ 0, fun _ ↦ le_rfl, fun _ h ↦ absurd h (lt_irrefl 0), ?_, ?_⟩
    · have hlam0 : ∀ i, lam i = 0 := by
        intro i
        have hp0 : posPart i = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ hpos_nonneg j).mp hP0 i (Finset.mem_univ i)
        have hn0 : negPart i = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ hneg_nonneg j).mp (hP_neg.trans hP0)
            i (Finset.mem_univ i)
        linarith [hdecomp i]
      simp [hlam0]
    · simp [← hP_pos_eq, hP0]
  · refine ⟨fun p ↦ posPart p.1 * negPart p.2 / P, ?_, ?_, ?_, ?_⟩
    · intro p
      exact div_nonneg (mul_nonneg (hpos_nonneg p.1) (hneg_nonneg p.2))
        (Finset.sum_nonneg fun j _ ↦ hpos_nonneg j)
    · intro p hp
      have hprod_pos : 0 < posPart p.1 * negPart p.2 := by
        by_contra hle
        push Not at hle
        have hzero : posPart p.1 * negPart p.2 = 0 :=
          le_antisymm hle (mul_nonneg (hpos_nonneg p.1) (hneg_nonneg p.2))
        simp [hzero] at hp
      have hpos1 : 0 < posPart p.1 := by
        by_contra hle
        push Not at hle
        have h0 : posPart p.1 = 0 := le_antisymm hle (hpos_nonneg p.1)
        simp [h0] at hprod_pos
      have hneg2 : 0 < negPart p.2 := by
        by_contra hle
        push Not at hle
        have h0 : negPart p.2 = 0 := le_antisymm hle (hneg_nonneg p.2)
        simp [h0] at hprod_pos
      refine ⟨?_, ?_⟩
      · by_contra hle
        push Not at hle
        have h0 : posPart p.1 = 0 := max_eq_right hle
        linarith
      · by_contra hge
        push Not at hge
        have h0 : negPart p.2 = 0 := max_eq_right (by linarith)
        linarith
    · rw [Fintype.sum_prod_type]
      have hterm : ∀ j : ι, ∑ k : ι, (posPart j * negPart k / P) • (x j - x k) =
          posPart j • x j - ∑ k : ι, (posPart j * negPart k / P) • x k := by
        intro j
        simp_rw [smul_sub]
        rw [Finset.sum_sub_distrib]
        congr 1
        rw [← Finset.sum_smul]
        congr 1
        calc
          ∑ k : ι, posPart j * negPart k / P =
              (posPart j * ∑ k : ι, negPart k) / P := by
            simp only [div_eq_mul_inv, ← Finset.sum_mul, ← Finset.mul_sum, mul_assoc]
          _ = (posPart j * P) / P := by rw [hP_neg]
          _ = posPart j := mul_div_cancel_right₀ _ hP0
      simp_rw [hterm, Finset.sum_sub_distrib]
      rw [Finset.sum_comm]
      have hterm2 : ∀ k : ι, ∑ j : ι, (posPart j * negPart k / P) • x k = negPart k • x k := by
        intro k
        rw [← Finset.sum_smul]
        congr 1
        calc
          ∑ j : ι, posPart j * negPart k / P =
              ((∑ j : ι, posPart j) * negPart k) / P := by
            simp_rw [div_eq_mul_inv, Finset.sum_mul]
          _ = (P * negPart k) / P := rfl
          _ = negPart k := mul_div_cancel_left₀ _ hP0
      simp_rw [hterm2, ← Finset.sum_sub_distrib, ← sub_smul, hdecomp]
    · rw [Fintype.sum_prod_type, ← hP_pos_eq]
      calc
        ∑ j : ι, ∑ k : ι, posPart j * negPart k / P =
            ∑ j : ι, (posPart j * ∑ k : ι, negPart k) / P := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          simp only [div_eq_mul_inv, ← Finset.sum_mul, ← Finset.mul_sum, mul_assoc]
        _ = ∑ j : ι, posPart j := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [hP_neg, mul_div_cancel_right₀ _ hP0]
        _ = P := rfl

/-- Specialization of `exists_nonneg_matching_sum` to Euclidean space `ℝ^d`
(`EuclideanSpace ℝ (Fin d)`), matching Lemma 2 (`main.tex:101`). -/
theorem exists_nonneg_matching_sum_euclidean {n d : ℕ}
    (lam : Fin n → ℝ) (hsum : ∑ i : Fin n, lam i = 0) (x : Fin n → EuclideanSpace ℝ (Fin d)) :
    ∃ c : Fin n × Fin n → ℝ,
      (∀ p : Fin n × Fin n, 0 ≤ c p) ∧
      (∀ p : Fin n × Fin n, 0 < c p → 0 < lam p.1 ∧ lam p.2 < 0) ∧
      (∑ i : Fin n, lam i • x i = ∑ p : Fin n × Fin n, c p • (x p.1 - x p.2)) ∧
      (∑ p : Fin n × Fin n, c p = ∑ j ∈ Finset.univ.filter (fun j ↦ 0 ≤ lam j), lam j) :=
  exists_nonneg_matching_sum lam hsum x

end MatchingLemma

section OrderPreserving

variable {ι : Type*} [Fintype ι]

/-- Claim 1 in Lemma 3 (`main.tex:123`): if `x i ≤ x j`, `q ∈ N_i(x)`, and
`p ∈ N_j(x) \ N_i(x)`, then `x q < x p`. -/
theorem lt_of_mem_neighborSet_of_mem_sdiff {ε : ℝ} {x : ι → ℝ} {i j p q : ι}
    (hij : x i ≤ x j) (hq : q ∈ neighborSet ε x i)
    (hpj : p ∈ neighborSet ε x j) (hpi : p ∉ neighborSet ε x i) :
    x q < x p := by
  rw [mem_neighborSet, abs_le] at hq hpj
  rw [mem_neighborSet, not_le] at hpi
  have h1 : x i + ε < x p := by
    rcases lt_abs.mp hpi with h | h <;> linarith
  linarith

/-- Claim 2 in Lemma 3 (`main.tex:124`): if `x i ≤ x j`, `q ∈ N_i(x) \ N_j(x)`, and
`p ∈ N_j(x)`, then `x q < x p`. -/
theorem lt_of_mem_sdiff_of_mem_neighborSet {ε : ℝ} {x : ι → ℝ} {i j p q : ι}
    (hij : x i ≤ x j) (hqi : q ∈ neighborSet ε x i) (hqj : q ∉ neighborSet ε x j)
    (hp : p ∈ neighborSet ε x j) :
    x q < x p := by
  rw [mem_neighborSet, abs_le] at hqi hp
  rw [mem_neighborSet, not_le] at hqj
  have h1 : x q < x j - ε := by
    rcases lt_abs.mp hqj with h | h <;> linarith
  linarith

/-- **Lemma 3 (order-preserving, `main.tex:109`)**: The synchronous Hegselmann-Krause step preserves
the ordering of opinions: if `x i ≤ x j` and `0 ≤ ε`, then `hkStep ε x i ≤ hkStep ε x j`. -/
theorem hkStep_le_of_le {ε : ℝ} (hε : 0 ≤ ε) {x : ι → ℝ} {i j : ι} (hij : x i ≤ x j) :
    hkStep ε x i ≤ hkStep ε x j := by
  classical
  let Ni := neighborSet ε x i
  let Nj := neighborSet ε x j
  have hNi_pos : (0 : ℝ) < Ni.card := Nat.cast_pos.mpr (card_neighborSet_pos hε x i)
  have hNj_pos : (0 : ℝ) < Nj.card := Nat.cast_pos.mpr (card_neighborSet_pos hε x j)
  let lam : ι → ℝ := fun k ↦
    (if k ∈ Nj then (1 : ℝ) / Nj.card else 0) - (if k ∈ Ni then (1 : ℝ) / Ni.card else 0)
  have hsum_lam : ∑ k : ι, lam k = 0 := by
    simp only [lam, Finset.sum_sub_distrib, Finset.sum_ite_mem, Finset.univ_inter,
      Finset.sum_const, nsmul_eq_mul, mul_one_div, div_self hNj_pos.ne', div_self hNi_pos.ne',
      sub_self]
  have hdiff_eq : hkStep ε x j - hkStep ε x i = ∑ k : ι, lam k • x k := by
    rw [hkStep_def, hkStep_def]
    simp only [lam, smul_eq_mul, sub_mul, ite_mul, zero_mul,
      Finset.sum_sub_distrib, Finset.sum_ite_mem, Finset.univ_inter, div_eq_mul_inv]
    congr 1
    · rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ ↦ by ring
    · rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ ↦ by ring
  obtain ⟨c, hc_nonneg, hc_supp, hc_match, _⟩ := exists_nonneg_matching_sum lam hsum_lam x
  have hnonneg : 0 ≤ hkStep ε x j - hkStep ε x i := by
    rw [hdiff_eq, hc_match]
    refine Finset.sum_nonneg fun p _ ↦ ?_
    by_cases hcp : c p = 0
    · simp [hcp]
    · have hcp_pos : 0 < c p := lt_of_le_of_ne (hc_nonneg p) (Ne.symm hcp)
      obtain ⟨hlam_pos, hlam_neg⟩ := hc_supp p hcp_pos
      have hp1_mem : p.1 ∈ Nj := by
        by_contra hnot
        have : lam p.1 ≤ 0 := by
          simp only [lam, hnot, ↓reduceIte, zero_sub, Left.neg_nonpos_iff]
          split_ifs <;> positivity
        linarith
      have hp2_mem : p.2 ∈ Ni := by
        by_contra hnot
        have : 0 ≤ lam p.2 := by
          simp only [lam, hnot, ↓reduceIte, sub_zero]
          split_ifs <;> positivity
        linarith
      have hlt : x p.2 < x p.1 := by
        by_cases hp1_Ni : p.1 ∈ Ni
        · have hp2_not_Nj : p.2 ∉ Nj := by
            intro hp2_Nj
            have h1_lt : (1 : ℝ) / Ni.card < (1 : ℝ) / Nj.card := by
              have h := hlam_pos
              simp only [lam, hp1_mem, hp1_Ni, ↓reduceIte, sub_pos] at h
              exact h
            have h2_neg : (1 : ℝ) / Nj.card - (1 : ℝ) / Ni.card < 0 := by
              have h := hlam_neg
              simp only [lam, hp2_Nj, hp2_mem, ↓reduceIte] at h
              exact h
            linarith
          exact lt_of_mem_sdiff_of_mem_neighborSet hij hp2_mem hp2_not_Nj hp1_mem
        · exact lt_of_mem_neighborSet_of_mem_sdiff hij hp2_mem hp1_mem hp1_Ni
      rw [smul_eq_mul]
      exact mul_nonneg (hc_nonneg p) (sub_nonneg.mpr hlt.le)
  linarith

/-- Iterated order preservation: if `x₀ i ≤ x₀ j` and `0 ≤ ε`, then
`hkOrbit ε x₀ t i ≤ hkOrbit ε x₀ t j` for every time `t : ℕ`. -/
theorem hkOrbit_le_of_le {ε : ℝ} (hε : 0 ≤ ε) {x₀ : ι → ℝ} {i j : ι}
    (hij : x₀ i ≤ x₀ j) (t : ℕ) :
    hkOrbit ε x₀ t i ≤ hkOrbit ε x₀ t j := by
  induction t with
  | zero => exact hij
  | succ t ih =>
    simpa using hkStep_le_of_le hε ih

end OrderPreserving

end Papers.arxiv_2408_03718
