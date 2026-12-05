module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Harvey Diamond, Mark Kon, Louise Raphael,
   "Asymptotic Lower Bounds for the Feedback Arc Set Problem in Random Graphs",
   arXiv:2409.16443, https://arxiv.org/abs/2409.16443, DOI:
   https://doi.org/10.61091/jcmcc128-17. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Probability.Moments.SubGaussian
public import Papers.arxiv_2409_16443.Formulation

import TauCeti.Probability.Distributions.Bernoulli.Basic
import TauCeti.Probability.Distributions.Binomial.Basic

/-!
# Basic Probabilistic Inequalities (Lemma 2.1, Theorem 2.2, and Equation (1))

This module formalizes the probabilistic inequalities in Section 2 and the beginning of Section 3
of Harvey Diamond, Mark Kon, and Louise Raphael, *Asymptotic Lower Bounds for the Feedback Arc Set
Problem in Random Graphs* (`arXiv:2409.16443`):

1. **Feedback arc set events and permutation union decomposition** (`fasLeEvent`,
   `rawBackwardLeEvent`, `mem_fasLeEvent_iff_exists_perm_of_isLoopless`,
   `fasLeEvent_inter_isLoopless_eq_iUnion`):
   defines `E^* = {D | Y^*(D) ≤ k}` (`fasLeEvent`) and `{D | Y(D) ≤ k}` (`rawBackwardLeEvent`)
   and proves the set identity `E^* = E = ⋃_π {D | Y(D.mapEquiv π) ≤ k}` on loopless digraphs from
   the proof of Lemma 2.1.
2. **Factorial permutation union bound (Lemma 2.1)** (`measureReal_fasLeEvent_le_factorial_mul`):
   proves `Pr(Y^* ≤ k) ≤ n! * Pr(Y ≤ k)` under `orientedErdosRenyiMeasure n M`.
3. **Hoeffding left-tail bound (Theorem 2.2 and Section 2 Remark)**
   (`hoeffding_inequality_sum_le`, `binomial_half_measureReal_le_exp`,
   `measureReal_rawBackwardLeEvent_le_exp`,
   `measureReal_backwardArcCount_sub_half_le_neg_mul_sqrt`):
   derives Hoeffding's left-tail inequality for sums of independent bounded random variables,
   applies it to `Y ~ Bin(M, 1 / 2)` to establish `Pr(Y ≤ M (1 / 2 - t)) ≤ exp (-2 M t^2)` for
   `t ≥ 0` (Theorem 2.2), and deduces the normal-scale tail inequality
   `Pr(Y - M / 2 ≤ -s √(M / 4)) ≤ exp (-s^2 / 2)`.
4. **Combined factorial-exponential bound (Section 3, Equation (1))**
   (`measureReal_fasLeEvent_le_factorial_mul_exp`):
   combines Lemma 2.1 and Theorem 2.2 to obtain
   `Pr(Y^* ≤ M (1 / 2 - t)) ≤ n! * exp (-2 M t^2)` for `t ≥ 0`.

## Main declarations

- `Papers.arxiv_2409_16443.fasLeEvent`, `Papers.arxiv_2409_16443.rawBackwardLeEvent`
- `Papers.arxiv_2409_16443.mem_fasLeEvent_iff_exists_perm_of_isLoopless`
- `Papers.arxiv_2409_16443.fasLeEvent_inter_isLoopless_eq_iUnion`
- `Papers.arxiv_2409_16443.measureReal_fasLeEvent_le_factorial_mul`
- `Papers.arxiv_2409_16443.hoeffding_inequality_sum_le`
- `Papers.arxiv_2409_16443.binomial_half_measureReal_le_exp`
- `Papers.arxiv_2409_16443.measureReal_rawBackwardLeEvent_le_exp`
- `Papers.arxiv_2409_16443.measureReal_backwardArcCount_sub_half_le_neg_mul_sqrt`
- `Papers.arxiv_2409_16443.measureReal_fasLeEvent_le_factorial_mul_exp`

## Source correspondence

- `main.tex` (`arXiv:2409.16443`, `Publication Date: 2025-07-09`):
  - Section 2, Lemma 2.1 (`L138–146`): `fasLeEvent`, `rawBackwardLeEvent`,
    `mem_fasLeEvent_iff_exists_perm_of_isLoopless`, `fasLeEvent_inter_isLoopless_eq_iUnion`,
    `measureReal_fasLeEvent_le_factorial_mul`.
  - Section 2, Theorem 2.2 (`L154–168`): `hoeffding_inequality_sum_le`,
    `binomial_half_measureReal_le_exp`, `measureReal_rawBackwardLeEvent_le_exp`.
  - Section 2, Remark (`L171–179`): `measureReal_backwardArcCount_sub_half_le_neg_mul_sqrt`.
  - Section 3, Equation (1) (`L186–188`): `measureReal_fasLeEvent_le_factorial_mul_exp`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2409_16443

open Digraph MeasureTheory ProbabilityTheory
open scoped ENNReal Finset Nat NNReal unitInterval

/-! ### 1. Feedback Arc Set Events and Permutation Union Decomposition -/

section EventsAndPermutationBound

private lemma finite_digraph_fin (n : ℕ) : Finite (Digraph (Fin n)) :=
  Finite.of_injective (fun D : Digraph (Fin n) ↦ D.Adj) fun D₁ D₂ h ↦ by
    ext u v
    exact iff_of_eq (congrFun (congrFun h u) v)

/-- The event `E^* = {D | Y^*(D) ≤ k}` on `Digraph (Fin n)` where the minimum feedback arc set has
size at most `k`. -/
def fasLeEvent (n : ℕ) (k : ℝ) : Set (Digraph (Fin n)) :=
  {D : Digraph (Fin n) | (D.feedbackArcNumber : ℝ) ≤ k}

/-- Definitional unfolding of `fasLeEvent`. -/
lemma fasLeEvent_def (n : ℕ) (k : ℝ) :
    fasLeEvent n k = {D : Digraph (Fin n) | (D.feedbackArcNumber : ℝ) ≤ k} := by
  rfl

/-- Membership characterization for `fasLeEvent`. -/
@[simp, grind =]
theorem mem_fasLeEvent_iff {n : ℕ} {k : ℝ} {D : Digraph (Fin n)} :
    D ∈ fasLeEvent n k ↔ (D.feedbackArcNumber : ℝ) ≤ k := by
  rfl

/-- The event `{D | Y(D) ≤ k}` on `Digraph (Fin n)` where the number of arcs below the diagonal in
the identity vertex ordering is at most `k`. -/
def rawBackwardLeEvent (n : ℕ) (k : ℝ) : Set (Digraph (Fin n)) :=
  {D : Digraph (Fin n) | (D.backwardArcCount id : ℝ) ≤ k}

/-- Definitional unfolding of `rawBackwardLeEvent`. -/
lemma rawBackwardLeEvent_def (n : ℕ) (k : ℝ) :
    rawBackwardLeEvent n k = {D : Digraph (Fin n) | (D.backwardArcCount id : ℝ) ≤ k} := by
  rfl

/-- Membership characterization for `rawBackwardLeEvent`. -/
@[simp, grind =]
theorem mem_rawBackwardLeEvent_iff {n : ℕ} {k : ℝ} {D : Digraph (Fin n)} :
    D ∈ rawBackwardLeEvent n k ↔ (D.backwardArcCount id : ℝ) ≤ k := by
  rfl

/-- The event `fasLeEvent n k` is measurable on `Digraph (Fin n)`. -/
theorem measurableSet_fasLeEvent (n : ℕ) (k : ℝ) : MeasurableSet (fasLeEvent n k) := by
  have : Finite (Digraph (Fin n)) := finite_digraph_fin n
  exact (Set.toFinite _).measurableSet

/-- The event `rawBackwardLeEvent n k` is measurable on `Digraph (Fin n)`. -/
theorem measurableSet_rawBackwardLeEvent (n : ℕ) (k : ℝ) :
    MeasurableSet (rawBackwardLeEvent n k) := by
  have : Finite (Digraph (Fin n)) := finite_digraph_fin n
  exact (Set.toFinite _).measurableSet

/-- On a loopless digraph `D` on `Fin n`, `Y^*(D) ≤ k` holds if and only if some vertex permutation
`π` produces at most `k` backward arcs (`Y(Pᵀ A P) ≤ k`). -/
theorem mem_fasLeEvent_iff_exists_perm_of_isLoopless {n : ℕ} {k : ℝ} {D : Digraph (Fin n)}
    (hD : D.IsLoopless) :
    D ∈ fasLeEvent n k ↔
      ∃ π : Equiv.Perm (Fin n), D.mapEquiv π ∈ rawBackwardLeEvent n k := by
  constructor
  · intro hk
    obtain ⟨π, hπ⟩ := hD.exists_perm_backwardArcCount_eq_feedbackArcNumber
    refine ⟨π, ?_⟩
    rw [mem_rawBackwardLeEvent_iff, backwardArcCount_mapEquiv_id, hπ]
    exact mem_fasLeEvent_iff.mp hk
  · rintro ⟨π, hπ⟩
    rw [mem_rawBackwardLeEvent_iff, backwardArcCount_mapEquiv_id] at hπ
    have hle : (D.feedbackArcNumber : ℝ) ≤ (D.backwardArcCount π : ℝ) := by
      exact_mod_cast hD.feedbackArcNumber_le_backwardArcCount_of_injective π.injective
    exact mem_fasLeEvent_iff.mpr (hle.trans hπ)

/-- **Set equality `E^* = E` from the proof of Lemma 2.1**: on loopless digraphs on `Fin n`, the
set `E^* = {D | Y^*(D) ≤ k}` coincides with the union over all `n!` vertex permutations `π` of the
permuted sets `{D | Y(D.mapEquiv π) ≤ k}`. -/
theorem fasLeEvent_inter_isLoopless_eq_iUnion (n : ℕ) (k : ℝ) :
    fasLeEvent n k ∩ {D : Digraph (Fin n) | D.IsLoopless} =
      (⋃ π : Equiv.Perm (Fin n),
        (fun D : Digraph (Fin n) ↦ D.mapEquiv π) ⁻¹' rawBackwardLeEvent n k) ∩
        {D : Digraph (Fin n) | D.IsLoopless} := by
  ext D
  simp only [Set.mem_inter_iff, Set.mem_iUnion, Set.mem_preimage, Set.mem_ofPred_eq]
  exact and_congr_left fun hD ↦ mem_fasLeEvent_iff_exists_perm_of_isLoopless hD

/-- **Lemma 2.1 (`main.tex:138–146`)**: under the random oriented
graph construction `orientedErdosRenyiMeasure n M`,
`Pr(Y^* ≤ k) ≤ n! * Pr(Y ≤ k)`. -/
theorem measureReal_fasLeEvent_le_factorial_mul (n M : ℕ) (k : ℝ) :
    (orientedErdosRenyiMeasure n M).real (fasLeEvent n k) ≤
      (n ! : ℝ) * (orientedErdosRenyiMeasure n M).real (rawBackwardLeEvent n k) := by
  set μ := orientedErdosRenyiMeasure n M
  have hnull_eq : μ {D : Digraph (Fin n) | D.IsLoopless}ᶜ = 0 :=
    ae_iff.mp (ae_isLoopless_orientedErdosRenyiMeasure n M)
  have hnull : μ.real {D : Digraph (Fin n) | D.IsLoopless}ᶜ = 0 := by
    rw [measureReal_def, hnull_eq, ENNReal.toReal_zero]
  have hsub_loopless :
      fasLeEvent n k ⊆
        (fasLeEvent n k ∩ {D : Digraph (Fin n) | D.IsLoopless}) ∪
          {D : Digraph (Fin n) | D.IsLoopless}ᶜ := by
    intro D hD
    by_cases hloop : D.IsLoopless
    · exact Or.inl ⟨hD, hloop⟩
    · exact Or.inr hloop
  have hle_inter :
      μ.real (fasLeEvent n k) ≤
        μ.real (fasLeEvent n k ∩ {D : Digraph (Fin n) | D.IsLoopless}) := by
    calc
      μ.real (fasLeEvent n k)
        ≤ μ.real ((fasLeEvent n k ∩ {D : Digraph (Fin n) | D.IsLoopless}) ∪
            {D : Digraph (Fin n) | D.IsLoopless}ᶜ) :=
          measureReal_mono hsub_loopless (measure_ne_top μ _)
      _ ≤ μ.real (fasLeEvent n k ∩ {D : Digraph (Fin n) | D.IsLoopless}) +
            μ.real {D : Digraph (Fin n) | D.IsLoopless}ᶜ :=
          measureReal_union_le _ _
      _ = μ.real (fasLeEvent n k ∩ {D : Digraph (Fin n) | D.IsLoopless}) := by
          rw [hnull, add_zero]
  have hsub_union :
      fasLeEvent n k ∩ {D : Digraph (Fin n) | D.IsLoopless} ⊆
        ⋃ π ∈ (Finset.univ : Finset (Equiv.Perm (Fin n))),
          (fun D : Digraph (Fin n) ↦ D.mapEquiv π) ⁻¹' rawBackwardLeEvent n k := by
    rw [fasLeEvent_inter_isLoopless_eq_iUnion]
    rintro D ⟨hU, -⟩
    rcases Set.mem_iUnion.mp hU with ⟨π, hπ⟩
    exact Set.mem_biUnion (Finset.mem_univ π) hπ
  have hle_sum :
      μ.real (fasLeEvent n k ∩ {D : Digraph (Fin n) | D.IsLoopless}) ≤
        ∑ π ∈ (Finset.univ : Finset (Equiv.Perm (Fin n))),
          μ.real ((fun D : Digraph (Fin n) ↦ D.mapEquiv π) ⁻¹' rawBackwardLeEvent n k) :=
    (measureReal_mono hsub_union (measure_ne_top μ _)).trans (measureReal_biUnion_finset_le _ _)
  have hterm : ∀ π : Equiv.Perm (Fin n),
      μ.real ((fun D : Digraph (Fin n) ↦ D.mapEquiv π) ⁻¹' rawBackwardLeEvent n k) =
        μ.real (rawBackwardLeEvent n k) := fun π ↦ by
    rw [measureReal_def,
      ← Measure.map_apply (measurable_mapEquiv π) (measurableSet_rawBackwardLeEvent n k),
      map_mapEquiv_perm_orientedErdosRenyiMeasure, ← measureReal_def]
  calc
    μ.real (fasLeEvent n k)
      ≤ μ.real (fasLeEvent n k ∩ {D : Digraph (Fin n) | D.IsLoopless}) := hle_inter
    _ ≤ ∑ π ∈ (Finset.univ : Finset (Equiv.Perm (Fin n))),
          μ.real ((fun D : Digraph (Fin n) ↦ D.mapEquiv π) ⁻¹' rawBackwardLeEvent n k) := hle_sum
    _ = ∑ _π ∈ (Finset.univ : Finset (Equiv.Perm (Fin n))), μ.real (rawBackwardLeEvent n k) :=
          Finset.sum_congr rfl fun π _ ↦ hterm π
    _ = (n ! : ℝ) * μ.real (rawBackwardLeEvent n k) := by
          simp [Finset.sum_const, nsmul_eq_mul, Fintype.card_perm]

end EventsAndPermutationBound

/-! ### 2. Hoeffding Left-Tail Bound (Theorem 2.2, Section 2 Remark, and Equation (1)) -/

section HoeffdingAndBinomialBounds

/-- **Hoeffding's left-tail inequality (Section 2, `L160–163`)**: if `(X i)` is a mutually
independent family on a measure space `(Ω, μ)` and for each `i ∈ s`, `X i` is a.e. measurable and
takes values in `[a i, b i]` almost surely, then for every `t ≥ 0`,
`μ.real {ω | ∑ i ∈ s, X i ω - ∑ i ∈ s, μ[X i] ≤ -t} ≤
  Real.exp (-2 * t ^ 2 / ∑ i ∈ s, (b i - a i) ^ 2)`. -/
theorem hoeffding_inequality_sum_le {Ω ι : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} {X : ι → Ω → ℝ} {a b : ι → ℝ} {s : Finset ι} {t : ℝ}
    (h_indep : iIndepFun X μ) (h_meas : ∀ i ∈ s, AEMeasurable (X i) μ)
    (h_bdd : ∀ i ∈ s, ∀ᵐ ω ∂μ, X i ω ∈ Set.Icc (a i) (b i)) (ht : 0 ≤ t) :
    μ.real {ω | ∑ i ∈ s, X i ω - ∑ i ∈ s, μ[X i] ≤ -t} ≤
      Real.exp (-2 * t ^ 2 / ∑ i ∈ s, (b i - a i) ^ 2) := by
  have : IsProbabilityMeasure μ := h_indep.isProbabilityMeasure
  let c : ι → ℝ≥0 := fun i ↦ (‖(-a i) - (-b i)‖₊ / 2) ^ 2
  have hY_indep : iIndepFun (fun i ω ↦ -X i ω - μ[fun ω' ↦ -X i ω']) μ := by
    simpa [Function.comp_def] using
      h_indep.comp (fun i (x : ℝ) ↦ -x - μ[fun ω' ↦ -X i ω'])
        (fun _ ↦ measurable_id.neg.sub_const _)
  have hY_subG : ∀ i ∈ s,
      HasSubgaussianMGF (fun ω ↦ -X i ω - μ[fun ω' ↦ -X i ω']) (c i) μ := by
    intro i hi
    refine hasSubgaussianMGF_of_mem_Icc (h_meas i hi).neg ?_
    filter_upwards [h_bdd i hi] with ω hω
    exact ⟨neg_le_neg hω.2, neg_le_neg hω.1⟩
  have hbound := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun hY_indep hY_subG ht
  have hset : {ω | t ≤ ∑ i ∈ s, (-X i ω - μ[fun ω' ↦ -X i ω'])} =
      {ω | ∑ i ∈ s, X i ω - ∑ i ∈ s, μ[X i] ≤ -t} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Finset.sum_sub_distrib, Finset.sum_neg_distrib, integral_neg]
    constructor <;> intro h <;> linarith
  have hsum : (∑ i ∈ s, (c i : ℝ)) = (∑ i ∈ s, (b i - a i) ^ 2) / 4 := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun i _hi ↦ ?_
    simp only [c, NNReal.coe_pow, NNReal.coe_div, NNReal.coe_ofNat, coe_nnNorm,
      Real.norm_eq_abs, div_pow, sq_abs]
    ring
  have hexp : -t ^ 2 / (2 * ∑ i ∈ s, (c i : ℝ)) =
      -2 * t ^ 2 / ∑ i ∈ s, (b i - a i) ^ 2 := by
    rw [hsum]
    have hhalf : 2 * ((∑ i ∈ s, (b i - a i) ^ 2) / 4) =
        (∑ i ∈ s, (b i - a i) ^ 2) / 2 := by ring
    rw [hhalf, div_div_eq_mul_div]
    ring
  rw [hset, NNReal.coe_sum, hexp] at hbound
  exact hbound

/-- **Binomial left-tail Hoeffding bound (Section 2, `L164–166`)**: for `Y ~ Bin(M, 1 / 2)` and any
`t ≥ 0`,
`Pr(Y ≤ M (1 / 2 - t)) ≤ Real.exp (-2 * M * t ^ 2)`. -/
theorem binomial_half_measureReal_le_exp (M : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    (ProbabilityTheory.binomial M halfUnitInterval).real
      {k : ℕ | (k : ℝ) ≤ (M : ℝ) * (1 / 2 - t)} ≤
      Real.exp (-2 * (M : ℝ) * t ^ 2) := by
  by_cases hM0 : M = 0
  · subst hM0
    have hprob :
        (ProbabilityTheory.binomial 0 halfUnitInterval).real
          {k : ℕ | (k : ℝ) ≤ (0 : ℕ) * (1 / 2 - t)} ≤ 1 := by
      simpa [measureReal_def] using
        ENNReal.toReal_mono ENNReal.one_ne_top prob_le_one
    exact hprob.trans_eq (by simp)
  · have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hM0)
    let ν : Measure ℕ := Ber((1 : ℕ), 0, halfUnitInterval)
    let μ : Measure (Fin M → ℕ) := Measure.pi fun _ : Fin M ↦ ν
    have hIndNat : iIndepFun (fun (i : Fin M) (ω : Fin M → ℕ) ↦ ω i) μ :=
      iIndepFun_pi fun _ ↦ measurable_id.aemeasurable
    have hLawNat : ∀ i : Fin M,
        HasLaw (fun ω : Fin M → ℕ ↦ ω i) Ber((1 : ℕ), 0, halfUnitInterval) μ :=
      fun i ↦ (MeasureTheory.measurePreserving_eval (fun _ : Fin M ↦ ν) i).hasLaw
    have hSumLaw :
        HasLaw (fun ω : Fin M → ℕ ↦ ∑ i : Fin M, ω i)
          (ProbabilityTheory.binomial M halfUnitInterval) μ := by
      simpa [Fintype.card_fin] using
        TauCeti.Probability.iIndepFun.hasLaw_sum_bernoulli hIndNat hLawNat
    have hIndReal : iIndepFun (fun (i : Fin M) (ω : Fin M → ℕ) ↦ (ω i : ℝ)) μ :=
      hIndNat.comp (fun _ ↦ (Nat.cast : ℕ → ℝ)) (fun _ ↦ Measurable.of_discrete)
    have hLawReal : ∀ i : Fin M,
        HasLaw (fun ω : Fin M → ℕ ↦ (ω i : ℝ)) Ber((1 : ℝ), 0, halfUnitInterval) μ := fun i ↦
      (TauCeti.Probability.hasLaw_natCast_bernoulliMeasure halfUnitInterval).comp (hLawNat i)
    have hMeasReal : ∀ i ∈ (Finset.univ : Finset (Fin M)),
        AEMeasurable (fun ω : Fin M → ℕ ↦ (ω i : ℝ)) μ :=
      fun i _ ↦ (hLawReal i).aemeasurable
    have hBddReal : ∀ i ∈ (Finset.univ : Finset (Fin M)),
        ∀ᵐ ω ∂μ, (ω i : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by
      intro i _
      have hLawBin : HasLaw (fun ω : Fin M → ℕ ↦ ω i)
          (ProbabilityTheory.binomial 1 halfUnitInterval) μ := by
        rw [ProbabilityTheory.binomial_one_eq_bernoulliMeasure]
        exact hLawNat i
      filter_upwards [ProbabilityTheory.ae_le_of_hasLaw_binomial hLawBin] with ω hω
      exact ⟨Nat.cast_nonneg _, by exact_mod_cast hω⟩
    have hMeanReal : ∀ i : Fin M, μ[fun ω : Fin M → ℕ ↦ (ω i : ℝ)] = 1 / 2 := fun i ↦ by
      rw [TauCeti.Probability.integral_of_hasLaw_bernoulliMeasure (hLawReal i),
        coe_halfUnitInterval]
    have hMt_nonneg : 0 ≤ (M : ℝ) * t := mul_nonneg hMpos.le ht
    have hHoeff := hoeffding_inequality_sum_le
      (a := fun _ : Fin M ↦ (0 : ℝ)) (b := fun _ : Fin M ↦ (1 : ℝ))
      (s := Finset.univ) hIndReal hMeasReal hBddReal hMt_nonneg
    have hprob_eq :
        (ProbabilityTheory.binomial M halfUnitInterval).real
            {k : ℕ | (k : ℝ) ≤ (M : ℝ) * (1 / 2 - t)} =
          μ.real {ω : Fin M → ℕ |
            ∑ i : Fin M, (ω i : ℝ) - ∑ i : Fin M, μ[fun ω' : Fin M → ℕ ↦ (ω' i : ℝ)] ≤
              -((M : ℝ) * t)} := by
      rw [measureReal_def, measureReal_def, ← hSumLaw.map_eq,
        Measure.map_apply Measurable.of_discrete MeasurableSet.of_discrete]
      congr 2
      ext ω
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, hMeanReal, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_sum]
      constructor <;> intro h <;> linarith
    have hexp_eq :
        -2 * ((M : ℝ) * t) ^ 2 / ∑ _i : Fin M, ((1 : ℝ) - 0) ^ 2 =
          -2 * (M : ℝ) * t ^ 2 := by
      have hsum : (∑ _i : Fin M, ((1 : ℝ) - 0) ^ 2) = (M : ℝ) := by simp
      rw [hsum]
      field_simp [hMpos.ne']
    rw [hprob_eq]
    exact hHoeff.trans_eq (by rw [hexp_eq])

/-- **Theorem 2.2 (`main.tex:154–168`)**: under the random oriented
graph construction `orientedErdosRenyiMeasure n M`, for any `t ≥ 0`,
`Pr(Y ≤ M (1 / 2 - t)) ≤ Real.exp (-2 * M * t ^ 2)`. -/
theorem measureReal_rawBackwardLeEvent_le_exp (n M : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    (orientedErdosRenyiMeasure n M).real
      (rawBackwardLeEvent n ((M : ℝ) * (1 / 2 - t))) ≤
      Real.exp (-2 * (M : ℝ) * t ^ 2) := by
  by_cases hM : M ≤ n.choose 2
  · have hLaw := hasLaw_backwardArcCount_orientedErdosRenyiMeasure hM
    have hEq :
        (orientedErdosRenyiMeasure n M).real
            (rawBackwardLeEvent n ((M : ℝ) * (1 / 2 - t))) =
          (ProbabilityTheory.binomial M halfUnitInterval).real
            {k : ℕ | (k : ℝ) ≤ (M : ℝ) * (1 / 2 - t)} := by
      rw [measureReal_def, measureReal_def, ← hLaw.map_eq,
        Measure.map_apply (measurable_backwardArcCount_id (Fin n)) MeasurableSet.of_discrete]
      rfl
    rw [hEq]
    exact binomial_half_measureReal_le_exp M ht
  · rw [orientedErdosRenyiMeasure_of_gt (lt_of_not_ge hM), measureReal_zero, Pi.zero_apply]
    exact (Real.exp_pos _).le

/-- **Section 2 Remark (`main.tex:175–177`)**: on the normal-scale
deviation `t = s / √(4 M)` (with `0 < M` and `0 ≤ s`), Theorem 2.2 yields
`Pr(Y - M / 2 ≤ -s √(M / 4)) ≤ Real.exp (-s ^ 2 / 2)`. -/
theorem measureReal_backwardArcCount_sub_half_le_neg_mul_sqrt (n : ℕ) {M : ℕ}
    (hM : 0 < M) {s : ℝ} (hs : 0 ≤ s) :
    (orientedErdosRenyiMeasure n M).real
      {D : Digraph (Fin n) |
        (D.backwardArcCount id : ℝ) - (M : ℝ) / 2 ≤ -s * Real.sqrt ((M : ℝ) / 4)} ≤
      Real.exp (-s ^ 2 / 2) := by
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  set t : ℝ := s / Real.sqrt (4 * (M : ℝ))
  have ht : 0 ≤ t := div_nonneg hs (Real.sqrt_nonneg _)
  have hsqrt4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hset :
      {D : Digraph (Fin n) |
          (D.backwardArcCount id : ℝ) - (M : ℝ) / 2 ≤ -s * Real.sqrt ((M : ℝ) / 4)} =
        rawBackwardLeEvent n ((M : ℝ) * (1 / 2 - t)) := by
    ext D
    simp only [Set.mem_ofPred_eq, mem_rawBackwardLeEvent_iff]
    have hmul : (M : ℝ) * t = s * Real.sqrt ((M : ℝ) / 4) := by
      dsimp only [t]
      rw [Real.sqrt_mul (by norm_num), Real.sqrt_div hMpos.le, hsqrt4]
      have hsqrt_ne : Real.sqrt (M : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hMpos).ne'
      have hsq : Real.sqrt (M : ℝ) * Real.sqrt (M : ℝ) = (M : ℝ) := Real.mul_self_sqrt hMpos.le
      calc
        (M : ℝ) * (s / (2 * Real.sqrt (M : ℝ)))
          = (Real.sqrt (M : ℝ) * Real.sqrt (M : ℝ)) * (s / (2 * Real.sqrt (M : ℝ))) := by rw [hsq]
        _ = s * (Real.sqrt (M : ℝ) / 2) := by
          field_simp [hsqrt_ne]
    constructor <;> intro h <;> linarith
  have hexp : -2 * (M : ℝ) * t ^ 2 = -s ^ 2 / 2 := by
    dsimp only [t]
    rw [div_pow, Real.sq_sqrt (by positivity)]
    field_simp [hMpos.ne']
    ring
  rw [hset, ← hexp]
  exact measureReal_rawBackwardLeEvent_le_exp n M ht

/-- **Equation (1) (`main.tex:186–188`)**: combining Lemma 2.1 and
Theorem 2.2 gives
`Pr(Y^* ≤ M (1 / 2 - t)) ≤ n! * Real.exp (-2 * M * t ^ 2)` for every `t ≥ 0`. -/
theorem measureReal_fasLeEvent_le_factorial_mul_exp (n M : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    (orientedErdosRenyiMeasure n M).real
      (fasLeEvent n ((M : ℝ) * (1 / 2 - t))) ≤
      (n ! : ℝ) * Real.exp (-2 * (M : ℝ) * t ^ 2) :=
  (measureReal_fasLeEvent_le_factorial_mul n M ((M : ℝ) * (1 / 2 - t))).trans
    (mul_le_mul_of_nonneg_left (measureReal_rawBackwardLeEvent_le_exp n M ht) (Nat.cast_nonneg _))

end HoeffdingAndBinomialBounds

end Papers.arxiv_2409_16443
