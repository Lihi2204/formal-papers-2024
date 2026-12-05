module

/- Source paper attribution (adapted work):
   Adapted from: Harvey Diamond, Mark Kon, and Louise Raphael,
   "Asymptotics of the Minimal Feedback Arc Set in Erdős-Rényi Graphs",
   arXiv:2401.04187 (v1), https://arxiv.org/abs/2401.04187.
   Copyright (c) 2024 Harvey Diamond, Mark Kon, Louise Raphael.
   Licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   legalcode: https://creativecommons.org/licenses/by/4.0/legalcode),
   provided without warranties (Section 5 of CC BY 4.0).
   Modifications: AI-generated Lean 4 formalization adapted from the source preprint;
   no endorsement by the original authors is implied.
-/

public import PaperLib.Probability.Combinatorics.BinomialRandomDigraph
public import Papers.arxiv_2401_04187.ConcentrationLemmas

import TauCeti.Probability.Distributions.Bernoulli.Basic

/-!
# Asymptotics of the Minimal Feedback Arc Set for Fixed Probability

This module formalizes Sections 1–2 of Harvey Diamond, Mark Kon, and Louise Raphael,
*Asymptotics of the Minimal Feedback Arc Set in Erdős–Rényi Graphs* (`arXiv:2401.04187v1`),
modeling directed Erdős–Rényi random graphs `D(n, p)` via `Digraph.binomialRandomMeasure (Fin n) p`
and feedback arc parameters via `Digraph.feedbackArcNumber` and `Digraph.maxForwardArcCount`:

1. **Forward-to-backward ratio events (`Papers.arxiv_2401_04187.rawRatioEvent`,
   `Papers.arxiv_2401_04187.fasRatioEvent`, `Papers.arxiv_2401_04187.fasOptimalRatioEvent`)**:
   the fixed-order ratio event `r * Y ≤ X` (`E_r`), the extremal FAS ratio event `r * Y^* ≤ X^*`,
   the optimal-order loopless event `E^*_r`, measurability, division/zero-denominator equivalences,
   the inclusion `E^*_r ⊆ E_r`, and permutation-witness characterization on loopless digraphs.
2. **Factorial permutation bound
   (`Papers.arxiv_2401_04187.measureReal_fasRatioEvent_le_factorial_mul`)**:
   the union bound over all `n!` vertex permutations relating `fasRatioEvent` to `rawRatioEvent`.
3. **Hoeffding tail bound and fixed-probability asymptotics
   (`Papers.arxiv_2401_04187.measureReal_rawRatioEvent_le_hoeffding`,
   `Papers.arxiv_2401_04187.tendsto_measureReal_fasRatioEvent_zero_of_fixed`)**:
   exponential upper bound on `rawRatioEvent n (1 + ε)` via Hoeffding's inequality applied to the
   upper- and lower-triangular Bernoulli arc indicators, and convergence to `0` of the extremal FAS
   ratio event probability as `n → ∞` for fixed `0 < p < 1` and `0 < ε`.

## Main declarations

- `Papers.arxiv_2401_04187.rawRatioEvent`, `Papers.arxiv_2401_04187.rawRatioEvent_def`,
  `Papers.arxiv_2401_04187.mem_rawRatioEvent_iff`,
  `Papers.arxiv_2401_04187.mem_rawRatioEvent_iff_sub_nonneg`,
  `Papers.arxiv_2401_04187.mem_rawRatioEvent_of_backwardArcCount_eq_zero`,
  `Papers.arxiv_2401_04187.mem_rawRatioEvent_iff_div_of_pos`,
  `Papers.arxiv_2401_04187.measurableSet_rawRatioEvent`
- `Papers.arxiv_2401_04187.fasRatioEvent`, `Papers.arxiv_2401_04187.fasRatioEvent_def`,
  `Papers.arxiv_2401_04187.mem_fasRatioEvent_iff`,
  `Papers.arxiv_2401_04187.mem_fasRatioEvent_iff_sub_nonneg`,
  `Papers.arxiv_2401_04187.mem_fasRatioEvent_of_feedbackArcNumber_eq_zero`,
  `Papers.arxiv_2401_04187.mem_fasRatioEvent_iff_div_of_pos`,
  `Papers.arxiv_2401_04187.measurableSet_fasRatioEvent`
- `Papers.arxiv_2401_04187.fasOptimalRatioEvent`,
  `Papers.arxiv_2401_04187.fasOptimalRatioEvent_def`,
  `Papers.arxiv_2401_04187.mem_fasOptimalRatioEvent_iff`,
  `Papers.arxiv_2401_04187.measurableSet_fasOptimalRatioEvent`,
  `Papers.arxiv_2401_04187.fasOptimalRatioEvent_subset_rawRatioEvent`,
  `Papers.arxiv_2401_04187.IsLoopless.mem_fasRatioEvent_iff_exists_perm`
- `Papers.arxiv_2401_04187.measureReal_fasRatioEvent_le_factorial_mul`
- `Papers.arxiv_2401_04187.measureReal_rawRatioEvent_le_hoeffding`
- `Papers.arxiv_2401_04187.tendsto_measureReal_fasRatioEvent_zero_of_fixed`

## Source correspondence

- `feedback_arc_set_arxiv.tex` (`arXiv:2401.04187v1`):
  - Section 2, Equation (1): `Papers.arxiv_2401_04187.rawRatioEvent`.
  - Section 2, Equation (2): `Papers.arxiv_2401_04187.fasRatioEvent`,
    `Papers.arxiv_2401_04187.fasOptimalRatioEvent`,
    `Papers.arxiv_2401_04187.fasOptimalRatioEvent_subset_rawRatioEvent`.
  - Section 2, Lemma 2.1: `Papers.arxiv_2401_04187.measureReal_fasRatioEvent_le_factorial_mul`.
  - Section 2, Equation (3): `Papers.arxiv_2401_04187.measureReal_rawRatioEvent_le_hoeffding`.
  - Section 2, Theorem 2.3:
    `Papers.arxiv_2401_04187.tendsto_measureReal_fasRatioEvent_zero_of_fixed`.
-/

@[expose] public section

namespace Papers.arxiv_2401_04187

open Digraph MeasureTheory ProbabilityTheory
open scoped Finset Nat unitInterval

/-! ### 1. Forward-to-Backward Ratio Events -/

section RatioEvents

private lemma finite_digraph_fin (n : ℕ) : Finite (Digraph (Fin n)) :=
  Finite.of_injective (fun D : Digraph (Fin n) ↦ D.Adj) fun D₁ D₂ h ↦ by
    ext u v
    exact iff_of_eq (congrFun (congrFun h u) v)

/-- The event on `Digraph (Fin n)` where the forward-to-backward arc ratio relative to the
identity ordering is at least `r`, expressed as `r * Y ≤ X` so that `Y = 0` is always included. -/
def rawRatioEvent (n : ℕ) (r : ℝ) : Set (Digraph (Fin n)) :=
  {D : Digraph (Fin n) | r * (D.backwardArcCount id : ℝ) ≤ (D.forwardArcCount id : ℝ)}

/-- Definitional unfolding of `Digraph.rawRatioEvent`. -/
theorem rawRatioEvent_def (n : ℕ) (r : ℝ) :
    rawRatioEvent n r =
      {D : Digraph (Fin n) | r * (D.backwardArcCount id : ℝ) ≤ (D.forwardArcCount id : ℝ)} :=
  rfl

/-- Membership characterization for `Digraph.rawRatioEvent`. -/
@[simp, grind =]
theorem mem_rawRatioEvent_iff {n : ℕ} {r : ℝ} {D : Digraph (Fin n)} :
    D ∈ rawRatioEvent n r ↔ r * (D.backwardArcCount id : ℝ) ≤ (D.forwardArcCount id : ℝ) :=
  .rfl

/-- Difference form of membership in `Digraph.rawRatioEvent`: `0 ≤ X - r * Y`. -/
theorem mem_rawRatioEvent_iff_sub_nonneg {n : ℕ} {r : ℝ} {D : Digraph (Fin n)} :
    D ∈ rawRatioEvent n r ↔ 0 ≤ (D.forwardArcCount id : ℝ) - r * (D.backwardArcCount id : ℝ) :=
  sub_nonneg.symm

/-- Any digraph on `Fin n` with zero backward arcs relative to `id` belongs to `rawRatioEvent n r`.
-/
theorem mem_rawRatioEvent_of_backwardArcCount_eq_zero {n : ℕ} {r : ℝ} {D : Digraph (Fin n)}
    (h : D.backwardArcCount id = 0) : D ∈ rawRatioEvent n r := by
  simp [h]

/-- Ratio characterization of `Digraph.rawRatioEvent` when `D.backwardArcCount id` is positive. -/
theorem mem_rawRatioEvent_iff_div_of_pos {n : ℕ} {r : ℝ} {D : Digraph (Fin n)}
    (h : 0 < D.backwardArcCount id) :
    D ∈ rawRatioEvent n r ↔ r ≤ (D.forwardArcCount id : ℝ) / (D.backwardArcCount id : ℝ) := by
  rw [mem_rawRatioEvent_iff, le_div_iff₀ (Nat.cast_pos.mpr h)]

/-- The event `rawRatioEvent n r` is measurable on `Digraph (Fin n)`. -/
theorem measurableSet_rawRatioEvent (n : ℕ) (r : ℝ) : MeasurableSet (rawRatioEvent n r) := by
  rw [rawRatioEvent_def]
  exact measurableSet_le
    ((Measurable.of_discrete.comp (measurable_backwardArcCount_id (Fin n))).const_mul r)
    (Measurable.of_discrete.comp (measurable_forwardArcCount_id (Fin n)))

/-- The event on `Digraph (Fin n)` where the extremal ratio of maximum forward arcs to feedback
arc number is at least `r`, expressed as `r * Y^* ≤ X^*` so that `Y^* = 0` is always included. -/
def fasRatioEvent (n : ℕ) (r : ℝ) : Set (Digraph (Fin n)) :=
  {D : Digraph (Fin n) | r * (D.feedbackArcNumber : ℝ) ≤ (D.maxForwardArcCount : ℝ)}

/-- Definitional unfolding of `Digraph.fasRatioEvent`. -/
theorem fasRatioEvent_def (n : ℕ) (r : ℝ) :
    fasRatioEvent n r =
      {D : Digraph (Fin n) | r * (D.feedbackArcNumber : ℝ) ≤ (D.maxForwardArcCount : ℝ)} :=
  rfl

/-- Membership characterization for `Digraph.fasRatioEvent`. -/
@[simp, grind =]
theorem mem_fasRatioEvent_iff {n : ℕ} {r : ℝ} {D : Digraph (Fin n)} :
    D ∈ fasRatioEvent n r ↔ r * (D.feedbackArcNumber : ℝ) ≤ (D.maxForwardArcCount : ℝ) :=
  .rfl

/-- Difference form of membership in `Digraph.fasRatioEvent`: `0 ≤ X^* - r * Y^*`. -/
theorem mem_fasRatioEvent_iff_sub_nonneg {n : ℕ} {r : ℝ} {D : Digraph (Fin n)} :
    D ∈ fasRatioEvent n r ↔ 0 ≤ (D.maxForwardArcCount : ℝ) - r * (D.feedbackArcNumber : ℝ) :=
  sub_nonneg.symm

/-- Any digraph on `Fin n` with feedback arc number zero belongs to `fasRatioEvent n r`. -/
theorem mem_fasRatioEvent_of_feedbackArcNumber_eq_zero {n : ℕ} {r : ℝ} {D : Digraph (Fin n)}
    (h : D.feedbackArcNumber = 0) : D ∈ fasRatioEvent n r := by
  simp [h]

/-- Ratio characterization of `Digraph.fasRatioEvent` when `D.feedbackArcNumber` is positive. -/
theorem mem_fasRatioEvent_iff_div_of_pos {n : ℕ} {r : ℝ} {D : Digraph (Fin n)}
    (h : 0 < D.feedbackArcNumber) :
    D ∈ fasRatioEvent n r ↔ r ≤ (D.maxForwardArcCount : ℝ) / (D.feedbackArcNumber : ℝ) := by
  rw [mem_fasRatioEvent_iff, le_div_iff₀ (Nat.cast_pos.mpr h)]

/-- The event `fasRatioEvent n r` is measurable on `Digraph (Fin n)`. -/
theorem measurableSet_fasRatioEvent (n : ℕ) (r : ℝ) : MeasurableSet (fasRatioEvent n r) := by
  have hfin : Finite (Digraph (Fin n)) := finite_digraph_fin n
  exact (Set.toFinite _).measurableSet

/-- The event of loopless digraphs on `Fin n` that are already in an optimal feedback-arc-set
identity ordering and satisfy `r * D.feedbackArcNumber ≤ D.maxForwardArcCount`. -/
def fasOptimalRatioEvent (n : ℕ) (r : ℝ) : Set (Digraph (Fin n)) :=
  {D : Digraph (Fin n) |
    D.IsLoopless ∧ D.backwardArcCount id = D.feedbackArcNumber ∧ D ∈ fasRatioEvent n r}

/-- Definitional unfolding of `Digraph.fasOptimalRatioEvent`. -/
theorem fasOptimalRatioEvent_def (n : ℕ) (r : ℝ) :
    fasOptimalRatioEvent n r =
      {D : Digraph (Fin n) |
        D.IsLoopless ∧ D.backwardArcCount id = D.feedbackArcNumber ∧ D ∈ fasRatioEvent n r} :=
  rfl

/-- Membership characterization for `Digraph.fasOptimalRatioEvent`. -/
@[simp, grind =]
theorem mem_fasOptimalRatioEvent_iff {n : ℕ} {r : ℝ} {D : Digraph (Fin n)} :
    D ∈ fasOptimalRatioEvent n r ↔
      D.IsLoopless ∧ D.backwardArcCount id = D.feedbackArcNumber ∧ D ∈ fasRatioEvent n r :=
  .rfl

/-- The event `fasOptimalRatioEvent n r` is measurable on `Digraph (Fin n)`. -/
theorem measurableSet_fasOptimalRatioEvent (n : ℕ) (r : ℝ) :
    MeasurableSet (fasOptimalRatioEvent n r) := by
  have hfin : Finite (Digraph (Fin n)) := finite_digraph_fin n
  exact (Set.toFinite _).measurableSet

/-- Any loopless digraph in an optimal feedback-arc-set ordering with extremal ratio at least `r`
also lies in `rawRatioEvent n r`. -/
theorem fasOptimalRatioEvent_subset_rawRatioEvent (n : ℕ) (r : ℝ) :
    fasOptimalRatioEvent n r ⊆ rawRatioEvent n r := by
  intro D hD
  rcases mem_fasOptimalRatioEvent_iff.mp hD with ⟨hloop, hback, hfas⟩
  have hfwd : D.forwardArcCount id = D.maxForwardArcCount :=
    hloop.forwardArcCount_eq_maxForwardArcCount_of_backwardArcCount_eq Function.injective_id hback
  rw [mem_rawRatioEvent_iff, hfwd, hback]
  exact mem_fasRatioEvent_iff.mp hfas

/-- A loopless digraph `D` on `Fin n` lies in `fasRatioEvent n r` if and only if some vertex
permutation `π` attains `D.feedbackArcNumber` and sends `D` into `rawRatioEvent n r`. -/
theorem IsLoopless.mem_fasRatioEvent_iff_exists_perm {n : ℕ} {r : ℝ} {D : Digraph (Fin n)}
    (hD : D.IsLoopless) :
    D ∈ fasRatioEvent n r ↔
      ∃ π : Equiv.Perm (Fin n),
        D.backwardArcCount π = D.feedbackArcNumber ∧ D.mapEquiv π ∈ rawRatioEvent n r := by
  constructor
  · intro hfas
    obtain ⟨π, hfwd, hback⟩ := hD.exists_perm_forwardArcCount_and_backwardArcCount
    refine ⟨π, hback, ?_⟩
    rw [mem_rawRatioEvent_iff, forwardArcCount_mapEquiv_id, backwardArcCount_mapEquiv_id,
      hfwd, hback]
    exact mem_fasRatioEvent_iff.mp hfas
  · rintro ⟨π, hback, hraw⟩
    have hfwd : D.forwardArcCount π = D.maxForwardArcCount :=
      hD.forwardArcCount_eq_maxForwardArcCount_of_backwardArcCount_eq π.injective hback
    rw [mem_rawRatioEvent_iff, forwardArcCount_mapEquiv_id, backwardArcCount_mapEquiv_id,
      hfwd, hback] at hraw
    exact mem_fasRatioEvent_iff.mpr hraw

end RatioEvents

/-! ### 2. Permutation Union Bound for Extremal Ratio Events -/

section PermutationBound

/-- Under `binomialRandomMeasure (Fin n) p`, the probability of `fasRatioEvent n r` is at most
`n !` times the probability of `rawRatioEvent n r`. -/
theorem measureReal_fasRatioEvent_le_factorial_mul (n : ℕ) (p : unitInterval) (r : ℝ) :
    (binomialRandomMeasure (Fin n) p).real (fasRatioEvent n r) ≤
      (n ! : ℝ) * (binomialRandomMeasure (Fin n) p).real (rawRatioEvent n r) := by
  set μ := binomialRandomMeasure (Fin n) p
  have hnull_eq : μ {D : Digraph (Fin n) | D.IsLoopless}ᶜ = 0 :=
    ae_iff.mp (ae_isLoopless_binomialRandomMeasure p)
  have hnull : μ.real {D : Digraph (Fin n) | D.IsLoopless}ᶜ = 0 := by
    rw [measureReal_def, hnull_eq, ENNReal.toReal_zero]
  have hsub_loopless :
      fasRatioEvent n r ⊆
        (fasRatioEvent n r ∩ {D : Digraph (Fin n) | D.IsLoopless}) ∪
          {D : Digraph (Fin n) | D.IsLoopless}ᶜ := by
    intro D hD
    by_cases hloop : D.IsLoopless
    · exact Or.inl ⟨hD, hloop⟩
    · exact Or.inr hloop
  have hle_inter :
      μ.real (fasRatioEvent n r) ≤
        μ.real (fasRatioEvent n r ∩ {D : Digraph (Fin n) | D.IsLoopless}) := by
    calc
      μ.real (fasRatioEvent n r)
        ≤ μ.real ((fasRatioEvent n r ∩ {D : Digraph (Fin n) | D.IsLoopless}) ∪
            {D : Digraph (Fin n) | D.IsLoopless}ᶜ) :=
          measureReal_mono hsub_loopless (measure_ne_top μ _)
      _ ≤ μ.real (fasRatioEvent n r ∩ {D : Digraph (Fin n) | D.IsLoopless}) +
            μ.real {D : Digraph (Fin n) | D.IsLoopless}ᶜ :=
          measureReal_union_le _ _
      _ = μ.real (fasRatioEvent n r ∩ {D : Digraph (Fin n) | D.IsLoopless}) := by
          rw [hnull, add_zero]
  have hsub_union :
      fasRatioEvent n r ∩ {D : Digraph (Fin n) | D.IsLoopless} ⊆
        ⋃ π ∈ (Finset.univ : Finset (Equiv.Perm (Fin n))),
          (fun D : Digraph (Fin n) ↦ D.mapEquiv π) ⁻¹' rawRatioEvent n r := by
    rintro D ⟨hfas, hloop⟩
    obtain ⟨π, -, hraw⟩ := (IsLoopless.mem_fasRatioEvent_iff_exists_perm hloop).mp hfas
    exact Set.mem_biUnion (Finset.mem_univ π) hraw
  have hle_sum :
      μ.real (fasRatioEvent n r ∩ {D : Digraph (Fin n) | D.IsLoopless}) ≤
        ∑ π ∈ (Finset.univ : Finset (Equiv.Perm (Fin n))),
          μ.real ((fun D : Digraph (Fin n) ↦ D.mapEquiv π) ⁻¹' rawRatioEvent n r) :=
    (measureReal_mono hsub_union (measure_ne_top μ _)).trans (measureReal_biUnion_finset_le _ _)
  have hterm : ∀ π : Equiv.Perm (Fin n),
      μ.real ((fun D : Digraph (Fin n) ↦ D.mapEquiv π) ⁻¹' rawRatioEvent n r) =
        μ.real (rawRatioEvent n r) := fun π ↦ by
    rw [measureReal_def,
      ← Measure.map_apply (measurable_mapEquiv π) (measurableSet_rawRatioEvent n r),
      map_mapEquiv_perm_binomialRandomMeasure, ← measureReal_def]
  calc
    μ.real (fasRatioEvent n r)
      ≤ μ.real (fasRatioEvent n r ∩ {D : Digraph (Fin n) | D.IsLoopless}) := hle_inter
    _ ≤ ∑ π ∈ (Finset.univ : Finset (Equiv.Perm (Fin n))),
          μ.real ((fun D : Digraph (Fin n) ↦ D.mapEquiv π) ⁻¹' rawRatioEvent n r) := hle_sum
    _ = ∑ _π ∈ (Finset.univ : Finset (Equiv.Perm (Fin n))), μ.real (rawRatioEvent n r) :=
          Finset.sum_congr rfl fun π _ ↦ hterm π
    _ = (n ! : ℝ) * μ.real (rawRatioEvent n r) := by
          simp [Finset.sum_const, nsmul_eq_mul, Fintype.card_perm]

end PermutationBound

/-! ### 3. Hoeffding Bound and Fixed-Probability Asymptotics -/

section FixedProbabilityAsymptotics

private lemma measureReal_forwardArcCount_ge_le_exp (n : ℕ) (p : unitInterval) {δ : ℝ}
    (hδ : 0 ≤ δ) (hKpos : (0 : ℝ) < (n.choose 2 : ℝ)) :
    (binomialRandomMeasure (Fin n) p).real
        {D : Digraph (Fin n) | (n.choose 2 : ℝ) * (p : ℝ) * (1 + δ) ≤ (D.forwardArcCount id : ℝ)} ≤
      Real.exp (-(p : ℝ) ^ 2 * δ ^ 2 * (n.choose 2 : ℝ)) := by
  set μ := binomialRandomMeasure (Fin n) p
  let ιUp := upperTriangularPairs (Fin n)
  let fUp : ιUp → {e : Fin n × Fin n // e.1 ≠ e.2} := fun e ↦
    ⟨e.1, ne_of_lt (mem_upperTriangularPairs_iff.mp e.2)⟩
  have hfUp_inj : Function.Injective fUp := fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h)
  have hIndUp : iIndepFun (fun (e : ιUp) (D : Digraph (Fin n)) ↦ arcIndicator e.1 D) μ :=
    (iIndepFun_arcIndicator (Fin n) p).precomp hfUp_inj
  have hMeasUp : ∀ e ∈ (Finset.univ : Finset ιUp),
      AEMeasurable (fun D : Digraph (Fin n) ↦ arcIndicator e.1 D) μ := fun e _ ↦
    (measurable_arcIndicator e.1).aemeasurable
  have hBddUp : ∀ e ∈ (Finset.univ : Finset ιUp),
      ∀ᵐ D ∂μ, arcIndicator e.1 D ∈ Set.Icc (0 : ℝ) 1 := fun e _ ↦
    ae_of_all μ (arcIndicator_mem_Icc e.1)
  have ht_nonneg : 0 ≤ (n.choose 2 : ℝ) * (p : ℝ) * δ :=
    mul_nonneg (mul_nonneg hKpos.le unitInterval.nonneg') hδ
  have hHoeff := hoeffding_inequality_sum
    (a := fun _ : ιUp ↦ (0 : ℝ)) (b := fun _ : ιUp ↦ (1 : ℝ))
    (s := Finset.univ) hIndUp hMeasUp hBddUp ht_nonneg
  have hsum_X : ∀ D : Digraph (Fin n),
      ∑ e ∈ (Finset.univ : Finset ιUp), arcIndicator e.1 D = (D.forwardArcCount id : ℝ) := by
    intro D
    rw [Finset.sum_coe_sort (upperTriangularPairs (Fin n)) (fun e ↦ arcIndicator e D),
      cast_forwardArcCount_id_eq_sum_arcIndicator]
  have hmean_e : ∀ e : ιUp, μ[fun D : Digraph (Fin n) ↦ arcIndicator e.1 D] = (p : ℝ) :=
    fun e ↦ TauCeti.Probability.integral_of_hasLaw_bernoulliMeasure
      (hasLaw_arcIndicator_bernoulli p (ne_of_lt (mem_upperTriangularPairs_iff.mp e.2)))
  have hcard : #ιUp = n.choose 2 := by
    rw [card_upperTriangularPairs, Fintype.card_fin]
  have hsum_mean :
      ∑ e ∈ (Finset.univ : Finset ιUp), μ[fun D : Digraph (Fin n) ↦ arcIndicator e.1 D] =
        (n.choose 2 : ℝ) * (p : ℝ) := by
    simp [hmean_e, hcard]
  have hsum_var :
      ∑ _e ∈ (Finset.univ : Finset ιUp), ((1 : ℝ) - 0) ^ 2 = (n.choose 2 : ℝ) := by
    simp [hcard]
  have hset_eq :
      {D : Digraph (Fin n) |
          (n.choose 2 : ℝ) * (p : ℝ) * δ ≤
            ∑ e ∈ (Finset.univ : Finset ιUp), arcIndicator e.1 D -
              ∑ e ∈ (Finset.univ : Finset ιUp), μ[fun D : Digraph (Fin n) ↦ arcIndicator e.1 D]} =
        {D : Digraph (Fin n) |
          (n.choose 2 : ℝ) * (p : ℝ) * (1 + δ) ≤ (D.forwardArcCount id : ℝ)} := by
    ext D
    simp only [Set.mem_ofPred_eq, hsum_X, hsum_mean]
    constructor <;> intro h <;> linarith
  have hexp_le :
      -2 * ((n.choose 2 : ℝ) * (p : ℝ) * δ) ^ 2 /
          ∑ _e ∈ (Finset.univ : Finset ιUp), ((1 : ℝ) - 0) ^ 2 ≤
        -(p : ℝ) ^ 2 * δ ^ 2 * (n.choose 2 : ℝ) := by
    rw [hsum_var]
    have hEq :
        -2 * ((n.choose 2 : ℝ) * (p : ℝ) * δ) ^ 2 / (n.choose 2 : ℝ) =
          -2 * ((p : ℝ) ^ 2 * δ ^ 2 * (n.choose 2 : ℝ)) := by
      field_simp [hKpos.ne']
    rw [hEq]
    have hnonneg : 0 ≤ (p : ℝ) ^ 2 * δ ^ 2 * (n.choose 2 : ℝ) := by positivity
    linarith
  rw [hset_eq] at hHoeff
  exact hHoeff.trans (Real.exp_le_exp.mpr hexp_le)

private lemma measureReal_backwardArcCount_le_le_exp (n : ℕ) (p : unitInterval) {δ : ℝ}
    (hδ : 0 ≤ δ) (hKpos : (0 : ℝ) < (n.choose 2 : ℝ)) :
    (binomialRandomMeasure (Fin n) p).real
        {D : Digraph (Fin n) |
          (D.backwardArcCount id : ℝ) ≤ (n.choose 2 : ℝ) * (p : ℝ) * (1 - δ)} ≤
      Real.exp (-(p : ℝ) ^ 2 * δ ^ 2 * (n.choose 2 : ℝ)) := by
  set μ := binomialRandomMeasure (Fin n) p
  let ιLo := lowerTriangularPairs (Fin n)
  let fLo : ιLo → {e : Fin n × Fin n // e.1 ≠ e.2} := fun e ↦
    ⟨e.1, ne_of_gt (mem_lowerTriangularPairs_iff.mp e.2)⟩
  have hfLo_inj : Function.Injective fLo := fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h)
  have hIndLo : iIndepFun (fun (e : ιLo) (D : Digraph (Fin n)) ↦ -arcIndicator e.1 D) μ :=
    ((iIndepFun_arcIndicator (Fin n) p).precomp hfLo_inj).comp
      (fun _ ↦ Neg.neg) (fun _ ↦ measurable_neg)
  have hMeasLo : ∀ e ∈ (Finset.univ : Finset ιLo),
      AEMeasurable (fun D : Digraph (Fin n) ↦ -arcIndicator e.1 D) μ := fun e _ ↦
    (measurable_arcIndicator e.1).neg.aemeasurable
  have hBddLo : ∀ e ∈ (Finset.univ : Finset ιLo),
      ∀ᵐ D ∂μ, -arcIndicator e.1 D ∈ Set.Icc (-1 : ℝ) 0 := fun e _ ↦ by
    filter_upwards [ae_of_all μ (arcIndicator_mem_Icc e.1)] with D hD
    exact ⟨by linarith [hD.2], by linarith [hD.1]⟩
  have ht_nonneg : 0 ≤ (n.choose 2 : ℝ) * (p : ℝ) * δ :=
    mul_nonneg (mul_nonneg hKpos.le unitInterval.nonneg') hδ
  have hHoeff := hoeffding_inequality_sum
    (a := fun _ : ιLo ↦ (-1 : ℝ)) (b := fun _ : ιLo ↦ (0 : ℝ))
    (s := Finset.univ) hIndLo hMeasLo hBddLo ht_nonneg
  have hsum_Y : ∀ D : Digraph (Fin n),
      ∑ e ∈ (Finset.univ : Finset ιLo), -arcIndicator e.1 D = -(D.backwardArcCount id : ℝ) := by
    intro D
    rw [Finset.sum_neg_distrib,
      Finset.sum_coe_sort (lowerTriangularPairs (Fin n)) (fun e ↦ arcIndicator e D),
      cast_backwardArcCount_id_eq_sum_arcIndicator]
  have hmean_e : ∀ e : ιLo, μ[fun D : Digraph (Fin n) ↦ -arcIndicator e.1 D] = -(p : ℝ) := by
    intro e
    rw [integral_neg]
    congr 1
    exact TauCeti.Probability.integral_of_hasLaw_bernoulliMeasure
      (hasLaw_arcIndicator_bernoulli p (ne_of_gt (mem_lowerTriangularPairs_iff.mp e.2)))
  have hcard : #ιLo = n.choose 2 := by
    rw [card_lowerTriangularPairs, Fintype.card_fin]
  have hsum_mean :
      ∑ e ∈ (Finset.univ : Finset ιLo), μ[fun D : Digraph (Fin n) ↦ -arcIndicator e.1 D] =
        -((n.choose 2 : ℝ) * (p : ℝ)) := by
    simp [hmean_e, hcard]
  have hsum_var :
      ∑ _e ∈ (Finset.univ : Finset ιLo), ((0 : ℝ) - (-1)) ^ 2 = (n.choose 2 : ℝ) := by
    simp [hcard]
  have hset_eq :
      {D : Digraph (Fin n) |
          (n.choose 2 : ℝ) * (p : ℝ) * δ ≤
            ∑ e ∈ (Finset.univ : Finset ιLo), -arcIndicator e.1 D -
              ∑ e ∈ (Finset.univ : Finset ιLo), μ[fun D : Digraph (Fin n) ↦ -arcIndicator e.1 D]} =
        {D : Digraph (Fin n) |
          (D.backwardArcCount id : ℝ) ≤ (n.choose 2 : ℝ) * (p : ℝ) * (1 - δ)} := by
    ext D
    simp only [Set.mem_ofPred_eq, hsum_Y, hsum_mean]
    constructor <;> intro h <;> linarith
  have hexp_le :
      -2 * ((n.choose 2 : ℝ) * (p : ℝ) * δ) ^ 2 /
          ∑ _e ∈ (Finset.univ : Finset ιLo), ((0 : ℝ) - (-1)) ^ 2 ≤
        -(p : ℝ) ^ 2 * δ ^ 2 * (n.choose 2 : ℝ) := by
    rw [hsum_var]
    have hEq :
        -2 * ((n.choose 2 : ℝ) * (p : ℝ) * δ) ^ 2 / (n.choose 2 : ℝ) =
          -2 * ((p : ℝ) ^ 2 * δ ^ 2 * (n.choose 2 : ℝ)) := by
      field_simp [hKpos.ne']
    rw [hEq]
    have hnonneg : 0 ≤ (p : ℝ) ^ 2 * δ ^ 2 * (n.choose 2 : ℝ) := by positivity
    linarith
  rw [hset_eq] at hHoeff
  exact hHoeff.trans (Real.exp_le_exp.mpr hexp_le)

/-- **Hoeffding tail bound for the raw forward-to-backward arc ratio**: for any `n : ℕ`,
`0 < p < 1`, and `ε > 0`, the probability of `rawRatioEvent n (1 + ε)` under
`binomialRandomMeasure (Fin n) p` is at most
`2 * Real.exp (-(p : ℝ) ^ 2 * (ε / (2 + ε)) ^ 2 * (n.choose 2 : ℝ))`. -/
theorem measureReal_rawRatioEvent_le_hoeffding (n : ℕ) {p : unitInterval}
    (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) {ε : ℝ} (hε : 0 < ε) :
    (binomialRandomMeasure (Fin n) p).real (rawRatioEvent n (1 + ε)) ≤
      2 * Real.exp (-(p : ℝ) ^ 2 * (ε / (2 + ε)) ^ 2 * (n.choose 2 : ℝ)) := by
  set μ := binomialRandomMeasure (Fin n) p
  by_cases hK : n.choose 2 = 0
  · have hprob : μ.real (rawRatioEvent n (1 + ε)) ≤ 1 := by
      simpa [measureReal_def] using
        ENNReal.toReal_mono ENNReal.one_ne_top (prob_le_one : μ (rawRatioEvent n (1 + ε)) ≤ 1)
    rw [hK, Nat.cast_zero, mul_zero, Real.exp_zero, mul_one]
    linarith
  · have hKpos : (0 : ℝ) < (n.choose 2 : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hK)
    set δ : ℝ := ε / (2 + ε)
    have hδpos : 0 < δ := div_pos hε (by linarith)
    have hsub :
        rawRatioEvent n (1 + ε) ⊆
          {D : Digraph (Fin n) |
              (n.choose 2 : ℝ) * (p : ℝ) * (1 + δ) ≤ (D.forwardArcCount id : ℝ)} ∪
            {D : Digraph (Fin n) |
              (D.backwardArcCount id : ℝ) ≤ (n.choose 2 : ℝ) * (p : ℝ) * (1 - δ)} := by
      intro D hD
      rw [mem_rawRatioEvent_iff] at hD
      by_contra hnot
      simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_le] at hnot
      have hmul :
          (1 + ε) * ((n.choose 2 : ℝ) * (p : ℝ) * (1 - δ)) <
            (1 + ε) * (D.backwardArcCount id : ℝ) :=
        mul_lt_mul_of_pos_left hnot.2 (by linarith)
      have hid : (1 + ε) * (1 - δ) = 1 + δ := by
        dsimp only [δ]
        field_simp [show 2 + ε ≠ 0 by linarith]
        ring
      have hmul_eq :
          (1 + ε) * ((n.choose 2 : ℝ) * (p : ℝ) * (1 - δ)) =
            (n.choose 2 : ℝ) * (p : ℝ) * (1 + δ) := by
        calc
          (1 + ε) * ((n.choose 2 : ℝ) * (p : ℝ) * (1 - δ))
            = (n.choose 2 : ℝ) * (p : ℝ) * ((1 + ε) * (1 - δ)) := by ring
          _ = (n.choose 2 : ℝ) * (p : ℝ) * (1 + δ) := by rw [hid]
      linarith
    have h1 := measureReal_forwardArcCount_ge_le_exp n p hδpos.le hKpos
    have h2 := measureReal_backwardArcCount_le_le_exp n p hδpos.le hKpos
    calc
      μ.real (rawRatioEvent n (1 + ε))
        ≤ μ.real ({D : Digraph (Fin n) |
              (n.choose 2 : ℝ) * (p : ℝ) * (1 + δ) ≤ (D.forwardArcCount id : ℝ)} ∪
            {D : Digraph (Fin n) |
              (D.backwardArcCount id : ℝ) ≤ (n.choose 2 : ℝ) * (p : ℝ) * (1 - δ)}) :=
          measureReal_mono hsub (measure_ne_top μ _)
      _ ≤ μ.real {D : Digraph (Fin n) |
              (n.choose 2 : ℝ) * (p : ℝ) * (1 + δ) ≤ (D.forwardArcCount id : ℝ)} +
            μ.real {D : Digraph (Fin n) |
              (D.backwardArcCount id : ℝ) ≤ (n.choose 2 : ℝ) * (p : ℝ) * (1 - δ)} :=
          measureReal_union_le _ _
      _ ≤ Real.exp (-(p : ℝ) ^ 2 * δ ^ 2 * (n.choose 2 : ℝ)) +
            Real.exp (-(p : ℝ) ^ 2 * δ ^ 2 * (n.choose 2 : ℝ)) := add_le_add h1 h2
      _ = 2 * Real.exp (-(p : ℝ) ^ 2 * δ ^ 2 * (n.choose 2 : ℝ)) := by ring

/-- **Fixed-probability FAS ratio asymptotics**: for any fixed arc probability `0 < p < 1` and
`ε > 0`, the probability that the extremal forward-to-feedback arc ratio in `binomialRandomMeasure
(Fin n) p` is at least `1 + ε` tends to `0` as `n → ∞`. -/
theorem tendsto_measureReal_fasRatioEvent_zero_of_fixed {p : unitInterval}
    (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) {ε : ℝ} (hε : 0 < ε) :
    Filter.Tendsto
      (fun n : ℕ ↦ (binomialRandomMeasure (Fin n) p).real (fasRatioEvent n (1 + ε)))
      Filter.atTop (nhds 0) := by
  set c : ℝ := (p : ℝ) ^ 2 * (ε / (2 + ε)) ^ 2
  have hc_pos : 0 < c := by positivity
  have hlog_div :
      Filter.Tendsto (fun n : ℕ ↦ Real.log (n : ℝ) / (n : ℝ)) Filter.atTop (nhds 0) := by
    have hreal :
        Filter.Tendsto (fun x : ℝ ↦ Real.log x / x) Filter.atTop (nhds 0) := by
      simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
    exact hreal.comp tendsto_natCast_atTop_atTop
  have hlog_ev : ∀ᶠ n : ℕ in Filter.atTop, Real.log (n : ℝ) / (n : ℝ) ≤ c / 4 :=
    hlog_div.eventually (ge_mem_nhds (by positivity))
  have h_upper :
      Filter.Tendsto (fun n : ℕ ↦ 2 * Real.exp (c / 2 - (c / 4) * (n : ℝ)))
        Filter.atTop (nhds 0) := by
    have hlin :
        Filter.Tendsto (fun n : ℕ ↦ c / 2 - (c / 4) * (n : ℝ)) Filter.atTop Filter.atBot := by
      have hmul :
          Filter.Tendsto (fun n : ℕ ↦ (-(c / 4)) * (n : ℝ)) Filter.atTop Filter.atBot :=
        tendsto_natCast_atTop_atTop.const_mul_atTop_of_neg
          (neg_lt_zero.mpr (by positivity))
      simpa [sub_eq_add_neg] using
        (tendsto_const_nhds (x := c / 2) (f := Filter.atTop)).add_atBot hmul
    simpa using (Real.tendsto_exp_atBot.comp hlin).const_mul 2
  have h_ev_le :
      ∀ᶠ n : ℕ in Filter.atTop,
        (binomialRandomMeasure (Fin n) p).real (fasRatioEvent n (1 + ε)) ≤
          2 * Real.exp (c / 2 - (c / 4) * (n : ℝ)) := by
    filter_upwards [Filter.eventually_ge_atTop (4 : ℕ), hlog_ev] with n hn4 hlogn
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
    have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
    have hlem21 := measureReal_fasRatioEvent_le_factorial_mul n p (1 + ε)
    have hhoeff :
        (binomialRandomMeasure (Fin n) p).real (rawRatioEvent n (1 + ε)) ≤
          2 * Real.exp (-c * (n.choose 2 : ℝ)) := by
      simpa [c, neg_mul] using measureReal_rawRatioEvent_le_hoeffding n hp0 hp1 hε
    have hfact_le : ((n)! : ℝ) ≤ (n : ℝ) ^ n := by exact_mod_cast Nat.factorial_le_pow n
    have hpow_eq : (n : ℝ) ^ n = Real.exp ((n : ℝ) * Real.log (n : ℝ)) := by
      rw [← Real.exp_log (pow_pos hn_pos n), Real.log_pow]
    have hchoose : (n.choose 2 : ℝ) = (n : ℝ) * ((n : ℝ) - 1) / 2 := by
      have h2 := congrArg (Nat.cast (R := ℝ)) (two_mul_choose_two_eq n)
      have hsub1 : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
      push_cast [hsub1] at h2
      linarith
    have hlog_mul : Real.log (n : ℝ) ≤ (c / 4) * (n : ℝ) := (div_le_iff₀ hn_pos).mp hlogn
    have hexp_bound :
        (n : ℝ) * Real.log (n : ℝ) - c * (n.choose 2 : ℝ) ≤ c / 2 - (c / 4) * (n : ℝ) := by
      rw [hchoose]
      have h1 : (n : ℝ) * Real.log (n : ℝ) ≤ (n : ℝ) * ((c / 4) * (n : ℝ)) :=
        mul_le_mul_of_nonneg_left hlog_mul hn_pos.le
      have h2 :
          (n : ℝ) * ((c / 4) * (n : ℝ)) - c * ((n : ℝ) * ((n : ℝ) - 1) / 2) =
            (n : ℝ) * (c / 2 - (c / 4) * (n : ℝ)) := by
        ring
      have h4 : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn4
      have hneg : c / 2 - (c / 4) * (n : ℝ) ≤ 0 := by
        have h4le : (c / 4) * 4 ≤ (c / 4) * (n : ℝ) := mul_le_mul_of_nonneg_left h4 (by positivity)
        linarith
      have h3 : (n : ℝ) * (c / 2 - (c / 4) * (n : ℝ)) ≤ 1 * (c / 2 - (c / 4) * (n : ℝ)) :=
        mul_le_mul_of_nonpos_right hn1 hneg
      linarith
    calc
      (binomialRandomMeasure (Fin n) p).real (fasRatioEvent n (1 + ε))
        ≤ ((n)! : ℝ) * (binomialRandomMeasure (Fin n) p).real (rawRatioEvent n (1 + ε)) := hlem21
      _ ≤ ((n)! : ℝ) * (2 * Real.exp (-c * (n.choose 2 : ℝ))) :=
            mul_le_mul_of_nonneg_left hhoeff (Nat.cast_nonneg _)
      _ ≤ Real.exp ((n : ℝ) * Real.log (n : ℝ)) * (2 * Real.exp (-c * (n.choose 2 : ℝ))) := by
            gcongr
            exact hfact_le.trans_eq hpow_eq
      _ = 2 * Real.exp ((n : ℝ) * Real.log (n : ℝ) - c * (n.choose 2 : ℝ)) := by
            rw [mul_left_comm, ← Real.exp_add, sub_eq_add_neg, neg_mul]
      _ ≤ 2 * Real.exp (c / 2 - (c / 4) * (n : ℝ)) := by
            gcongr
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h_upper
    (Filter.Eventually.of_forall fun _ ↦ measureReal_nonneg) h_ev_le

end FixedProbabilityAsymptotics

end Papers.arxiv_2401_04187
