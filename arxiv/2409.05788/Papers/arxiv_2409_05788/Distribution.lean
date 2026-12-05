module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrew V. Sills, "A refinement of the
   multinomial distribution with application", arXiv:2409.05788,
   https://arxiv.org/abs/2409.05788, DOI: https://doi.org/10.1007/978-3-031-69706-7_9. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_05788.Inversions
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import TauCeti.Probability.Distributions.Multinomial.Marginal
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Refined Multinomial Distribution, Marginals, Conditional Law, and Homogeneity Index

This module formalizes the probabilistic core and application of Andrew V. Sills, *A Refinement of
the Multinomial Distribution with Application* (`arXiv:2409.05788`), covering:

* **Section 2.2** (Eq. (2.1) and Remark 2.1): `refinedMultinomialWeight`,
  `hasSum_refinedMultinomialWeight`, `refinedMultinomialPMF`, `refinedMultinomialPMF_apply`,
  `refinedMultinomialPMF_eq_zero_of_maxInversions_lt`, `refinedMultinomialPMF_eq_zero_of_bound_lt`,
  and `refinedMultinomialMeasure` for $(\mathbf{Y}, I)$ where $\mathbf{Y} \sim \mathrm{Mult}(n; p)$
  and $I$ counts inversions in the outcome sequence.
* **Section 2.4** (Eq. (2.7)): `map_fst_refinedMultinomialMeasure`
  ($\mathbf{Y} \sim \mathrm{Mult}(n; p)$), `map_coord_refinedMultinomialMeasure`
  ($Y_j \sim \mathrm{Bin}(n, p_j)$), `jointMarginal_eq_sum`, `jointMarginal_eq_of_k_eq_two`, and
  `jointMarginal_eq_380_counterexample`.
* **Section 4.1** (Eqs. (4.1) and (4.2)): `invMarginalPMF`,
  `invMarginalPMF_apply`, `uniformSimplex`, `invMarginalPMF_uniform_apply`, and
  `invMarginalPMF_uniform_zero` ($P(I = 0) = \binom{n+k-1}{n}/k^n$).
* **Section 5** (Eqs. (5.1) and (5.2)): `condInvPMF`,
  `condInvPMF_apply`, `refinedMultinomialPMF_eq_mul_condInvPMF`, `condInvExpectation`, and
  `condInvExpectation_eq` ($E(I \mid \mathbf{Y} = \mathbf{y}) = \frac{1}{2} \sum_{i < j} y_i y_j$).
* **Section 6** (Eqs. (6.1) and (6.2), and the unnumbered display for $H$):
  `homogeneityIndex`, `homogeneityIndex_zero`, `homogeneityIndex_maxInversions`,
  `homogeneityIndex_mem_Icc`, `condHomogeneityExpectation_eq_zero`, and the 60-roll fair-die
  application (`dieSixty_*`).

## Formalization notes

* Section 2.4, Eq. (2.7): the paper states
  $P(Y_j = y_j, I = i) = \mathrm{inv}(y_j, n - y_j; i) p_j^{y_j} (1 - p_j)^{n - y_j}$ for
  general $k$. This holds for $k = 2$ (`jointMarginal_eq_of_k_eq_two`) but fails for $k \ge 3$
  because the remaining $n - y_j$ outcomes belong to $k - 1 \ge 2$ distinct categories and
  contribute internal inversions; `jointMarginal_eq_sum` gives the exact formula and
  `jointMarginal_eq_380_counterexample` exhibits an explicit counterexample for $n = k = 3$.
-/

@[expose] public section

namespace Papers.arxiv_2409_05788

open scoped ENNReal Finset ProbabilityTheory

section CombinatorialHelpers

private lemma maxInversions_le_sq_sum {k : ℕ} (y : Fin k → ℕ) :
    maxInversions y ≤ (∑ r : Fin k, y r) ^ 2 := by
  have h := two_mul_maxInversions_add_sum_sq y
  omega

private lemma card_inversions_rev_both {k n : ℕ} (w : Fin n → Fin k) :
    #(Finset.univ.inversions (fun t : Fin n ↦ Fin.rev (w (Fin.rev t)))) =
      #(Finset.univ.inversions w) := by
  refine Finset.card_nbij (fun p : Fin n × Fin n ↦ (Fin.rev p.2, Fin.rev p.1)) ?_ ?_ ?_
  · rintro ⟨a, b⟩ hp
    rw [Finset.mem_coe, Finset.mem_inversions] at hp ⊢
    exact ⟨Finset.mem_univ _, Finset.mem_univ _, Fin.rev_lt_rev.mpr hp.2.2.1,
      Fin.rev_lt_rev.mp hp.2.2.2⟩
  · rintro ⟨a₁, b₁⟩ _ ⟨a₂, b₂⟩ _ h
    simp only [Prod.mk.injEq, Fin.rev_inj] at h
    exact Prod.ext h.2 h.1
  · rintro ⟨c, d⟩ hcd
    rw [Finset.mem_coe, Finset.mem_inversions] at hcd
    refine ⟨(Fin.rev d, Fin.rev c), ?_, by simp⟩
    rw [Finset.mem_coe, Finset.mem_inversions]
    exact ⟨Finset.mem_univ _, Finset.mem_univ _, by simpa using Fin.rev_lt_rev.mpr hcd.2.2.1,
      by simpa using Fin.rev_lt_rev.mpr hcd.2.2.2⟩

private lemma card_filter_rev_both {k m₁ m₂ : ℕ} (hm : m₁ = m₂) (w : Fin m₂ → Fin k) (r : Fin k) :
    #{t : Fin m₁ | Fin.rev (w (Fin.rev (Fin.cast hm t))) = r} =
      #{s : Fin m₂ | w s = Fin.rev r} := by
  refine Finset.card_nbij (fun t ↦ Fin.rev (Fin.cast hm t)) ?_ ?_ ?_
  · intro t ht
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
    have h' := congrArg Fin.rev ht
    simpa using h'
  · intro t₁ _ t₂ _ h
    exact Fin.cast_injective hm (Fin.rev_injective h)
  · intro s hs
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hs
    refine ⟨Fin.cast hm.symm (Fin.rev s), ?_, by simp⟩
    simp [hs]

private lemma invCount_comp_rev {k : ℕ} (y : Fin k → ℕ) (i : ℕ) :
    invCount (y ∘ Fin.rev) i = invCount y i := by
  have hsum : ∑ r : Fin k, (y ∘ Fin.rev) r = ∑ r : Fin k, y r :=
    Equiv.sum_comp Fin.revPerm y
  have hsum' : ∑ r : Fin k, y r.rev = ∑ r : Fin k, y r := hsum
  let fwd : (Fin (∑ r, y r) → Fin k) → (Fin (∑ r, (y ∘ Fin.rev) r) → Fin k) :=
    fun w t ↦ Fin.rev (w (Fin.rev (Fin.cast hsum t)))
  let bwd : (Fin (∑ r, (y ∘ Fin.rev) r) → Fin k) → (Fin (∑ r, y r) → Fin k) :=
    fun u s ↦ Fin.rev (u (Fin.rev (Fin.cast hsum.symm s)))
  have hcast_invs : ∀ (m₁ m₂ : ℕ) (hm : m₁ = m₂) (u : Fin m₂ → Fin k),
      #(Finset.univ.inversions (u ∘ Fin.cast hm)) = #(Finset.univ.inversions u) := by
    intro m₁ m₂ hm u; subst hm; rfl
  symm
  refine Finset.card_nbij' fwd bwd ?_ ?_ ?_ ?_
  · intro w hw
    simp only [Finset.mem_coe, Finset.mem_filter, mem_multisetPerms_iff] at hw ⊢
    refine ⟨fun r ↦ ?_, ?_⟩
    · rw [card_filter_rev_both hsum w r, hw.1 (Fin.rev r)]; rfl
    · have hcomp : fwd w =
          (fun t : Fin (∑ r, y r) ↦ Fin.rev (w (Fin.rev t))) ∘ Fin.cast hsum := rfl
      rw [hcomp, hcast_invs, card_inversions_rev_both, hw.2]
  · intro u hu
    simp only [Finset.mem_coe, Finset.mem_filter, mem_multisetPerms_iff] at hu ⊢
    refine ⟨fun r ↦ ?_, ?_⟩
    · rw [card_filter_rev_both hsum.symm u r, hu.1 (Fin.rev r)]; simp [Function.comp_apply]
    · have hcomp : bwd u =
          (fun t : Fin (∑ r, (y ∘ Fin.rev) r) ↦ Fin.rev (u (Fin.rev t))) ∘
            Fin.cast hsum.symm := rfl
      rw [hcomp, hcast_invs, card_inversions_rev_both, hu.2]
  · intro w _
    funext s
    simp only [fwd, bwd, Fin.rev_rev]
    exact congrArg w (Fin.ext (by have := s.isLt; simp; omega))
  · intro u _
    funext t
    simp only [fwd, bwd, Fin.rev_rev]
    exact congrArg u (Fin.ext (by have := t.isLt; simp; omega))

end CombinatorialHelpers

section JointDistribution

/-- The joint probability mass weight of $(\mathbf{Y}, I)$ at `x = (y, i)` (Section 2.2,
Eq. (2.1)): $\mathrm{inv}(y_1, \dots, y_k; i)\, p_1^{y_1} \cdots p_k^{y_k}$ when
`y ∈ weakCompFinset k n`, and `0` otherwise. -/
noncomputable def refinedMultinomialWeight (n : ℕ) {k : ℕ}
    (p : Convexity.StdSimplex NNReal (Fin k)) (x : (Fin k → ℕ) × ℕ) : ℝ≥0∞ :=
  if x.1 ∈ weakCompFinset k n then
    (invCount x.1 x.2 : ℝ≥0∞) * ∏ r : Fin k, (p.weights r : ℝ≥0∞) ^ x.1 r
  else 0

/-- The joint weights of $(\mathbf{Y}, I)$ sum to $1$ over all `(y, i) : (Fin k → ℕ) × ℕ`
(Section 2.2). -/
theorem hasSum_refinedMultinomialWeight (n : ℕ) {k : ℕ}
    (p : Convexity.StdSimplex NNReal (Fin k)) :
    HasSum (refinedMultinomialWeight n p) 1 := by
  let S : Finset ((Fin k → ℕ) × ℕ) := (weakCompFinset k n) ×ˢ Finset.range (n ^ 2 + 1)
  have hzero : ∀ x : (Fin k → ℕ) × ℕ, x ∉ S → refinedMultinomialWeight n p x = 0 := by
    intro x hx
    simp only [S, Finset.mem_product, Finset.mem_range, not_and_or, not_lt] at hx
    rcases hx with hy | hi
    · simp [refinedMultinomialWeight, hy]
    · by_cases hy : x.1 ∈ weakCompFinset k n
      · have hmax : maxInversions x.1 < x.2 := by
          have hle := maxInversions_le_sq_sum x.1; rw [mem_weakCompFinset_iff.mp hy] at hle; omega
        simp [refinedMultinomialWeight, hy, invCount_eq_zero_of_maxInversions_lt x.1 hmax]
      · simp [refinedMultinomialWeight, hy]
  suffices hsum : ∑ x ∈ S, refinedMultinomialWeight n p x = 1 from
    hsum ▸ hasSum_sum_of_ne_finset_zero hzero
  simp only [S, Finset.sum_product, refinedMultinomialWeight]
  calc (∑ y ∈ weakCompFinset k n, ∑ i ∈ Finset.range (n ^ 2 + 1),
        if y ∈ weakCompFinset k n then
          (invCount y i : ℝ≥0∞) * ∏ r : Fin k, (p.weights r : ℝ≥0∞) ^ y r
        else 0)
      = ∑ y ∈ weakCompFinset k n,
          (∑ i ∈ Finset.range (n ^ 2 + 1), (invCount y i : ℝ≥0∞)) *
            ∏ r : Fin k, (p.weights r : ℝ≥0∞) ^ y r :=
        Finset.sum_congr rfl fun y hy ↦ by simp only [hy, ↓reduceIte, Finset.sum_mul]
    _ = ∑ y ∈ weakCompFinset k n, TauCeti.Probability.multinomialWeight p.weights y := by
        refine Finset.sum_congr rfl fun y hy ↦ ?_
        have hle : maxInversions y + 1 ≤ n ^ 2 + 1 := by
          have h1 := maxInversions_le_sq_sum y; rw [mem_weakCompFinset_iff.mp hy] at h1; omega
        have hrange : (∑ i ∈ Finset.range (n ^ 2 + 1), (invCount y i : ℝ≥0∞)) =
            ∑ i ∈ Finset.range (maxInversions y + 1), (invCount y i : ℝ≥0∞) := by
          refine (Finset.sum_subset (Finset.range_mono hle) fun i _ hi ↦ ?_).symm
          have hlt : maxInversions y < i :=
            Nat.lt_of_succ_le (not_lt.mp (Finset.mem_range.not.mp hi))
          simp [invCount_eq_zero_of_maxInversions_lt y hlt]
        rw [hrange, ← Nat.cast_sum, sum_invCount y, TauCeti.Probability.multinomialWeight_def]
    _ = 1 := by
        rw [weakCompFinset_def]
        convert TauCeti.Probability.sum_multinomialWeight_eq_one n p

/-- The refined multinomial distribution on `(Fin k → ℕ) × ℕ` (Section 2.2, Eq. (2.1)),
giving the joint probability mass function of the cell counts $\mathbf{Y}$ and the inversion
count $I$. -/
noncomputable def refinedMultinomialPMF (n : ℕ) {k : ℕ}
    (p : Convexity.StdSimplex NNReal (Fin k)) : PMF ((Fin k → ℕ) × ℕ) :=
  ⟨refinedMultinomialWeight n p, hasSum_refinedMultinomialWeight n p⟩

/-- Pointwise evaluation of `refinedMultinomialPMF` (Section 2.2, Eq. (2.1)). -/
@[simp]
theorem refinedMultinomialPMF_apply (n : ℕ) {k : ℕ}
    (p : Convexity.StdSimplex NNReal (Fin k)) (x : (Fin k → ℕ) × ℕ) :
    refinedMultinomialPMF n p x =
      if ∑ r : Fin k, x.1 r = n then
        (invCount x.1 x.2 : ℝ≥0∞) * ∏ r : Fin k, (p.weights r : ℝ≥0∞) ^ x.1 r
      else 0 := by
  change refinedMultinomialWeight n p x = _
  rw [refinedMultinomialWeight]
  simp

/-- For a fixed count vector `y`, `refinedMultinomialPMF n p (y, i) = 0` whenever
$i > \sum_{r < s} y_r y_s$. -/
theorem refinedMultinomialPMF_eq_zero_of_maxInversions_lt (n : ℕ) {k : ℕ}
    (p : Convexity.StdSimplex NNReal (Fin k)) (y : Fin k → ℕ) {i : ℕ}
    (hi : maxInversions y < i) :
    refinedMultinomialPMF n p (y, i) = 0 := by
  simp [invCount_eq_zero_of_maxInversions_lt y hi]

/-- Section 2.2, Remark 2.1: for $k \ge 1$, `refinedMultinomialPMF n p (y, i) = 0` whenever
$i > \lfloor (k - 1) n^2 / (2 k) \rfloor$. -/
theorem refinedMultinomialPMF_eq_zero_of_bound_lt (n : ℕ) {k : ℕ} (hk : 1 ≤ k)
    (p : Convexity.StdSimplex NNReal (Fin k)) (y : Fin k → ℕ) {i : ℕ}
    (hi : (k - 1) * n ^ 2 / (2 * k) < i) :
    refinedMultinomialPMF n p (y, i) = 0 := by
  by_cases hy : ∑ r : Fin k, y r = n
  · have hmax : maxInversions y < i := by
      have hle := maxInversions_le_mul_sq_div hk y
      rw [hy] at hle
      omega
    exact refinedMultinomialPMF_eq_zero_of_maxInversions_lt n p y hmax
  · simp [hy]

/-- The probability measure on `(Fin k → ℕ) × ℕ` induced by `refinedMultinomialPMF n p`. -/
noncomputable def refinedMultinomialMeasure (n : ℕ) {k : ℕ}
    (p : Convexity.StdSimplex NNReal (Fin k)) :
    MeasureTheory.Measure ((Fin k → ℕ) × ℕ) :=
  (refinedMultinomialPMF n p).toMeasure

/-- `refinedMultinomialMeasure n p` is a probability measure. -/
instance instIsProbabilityMeasureRefinedMultinomialMeasure (n : ℕ) {k : ℕ}
    (p : Convexity.StdSimplex NNReal (Fin k)) :
    MeasureTheory.IsProbabilityMeasure (refinedMultinomialMeasure n p) :=
  PMF.toMeasure.isProbabilityMeasure (refinedMultinomialPMF n p)

end JointDistribution

section Marginals

/-- The first marginal of `refinedMultinomialMeasure n p` is the classical multinomial law
`TauCeti.Probability.multinomialMeasure n p` (Section 2.4). -/
theorem map_fst_refinedMultinomialMeasure (n : ℕ) {k : ℕ}
    (p : Convexity.StdSimplex NNReal (Fin k)) :
    (refinedMultinomialMeasure n p).map Prod.fst =
      TauCeti.Probability.multinomialMeasure n p := by
  classical
  rw [refinedMultinomialMeasure, PMF.toMeasure_map (f := Prod.fst) (refinedMultinomialPMF n p)
    measurable_fst]
  apply MeasureTheory.Measure.ext_of_singleton
  intro y
  rw [PMF.toMeasure_apply_singleton _ y (measurableSet_singleton y),
    TauCeti.Probability.multinomialMeasure_singleton, PMF.map_apply]
  have htsum : (∑' x : (Fin k → ℕ) × ℕ,
        if y = x.1 then refinedMultinomialPMF n p x else 0) =
      ∑ x ∈ ({y} : Finset (Fin k → ℕ)) ×ˢ Finset.range (maxInversions y + 1),
        if y = x.1 then refinedMultinomialPMF n p x else 0 := by
    refine tsum_eq_sum fun x hx ↦ ?_
    simp only [Finset.mem_product, Finset.mem_singleton, Finset.mem_range, not_and_or,
      not_lt] at hx
    rcases hx with hy | hi
    · simp [Ne.symm hy]
    · split_ifs with hy
      · subst hy; exact refinedMultinomialPMF_eq_zero_of_maxInversions_lt n p x.1 (by omega)
      · rfl
  convert htsum.trans ?_ using 1
  · refine tsum_congr fun x ↦ by split_ifs <;> rfl
  · rw [Finset.sum_product, Finset.sum_singleton]
    simp only [↓reduceIte, refinedMultinomialPMF_apply]
    split_ifs with hy
    · rw [← Finset.sum_mul, ← Nat.cast_sum, sum_invCount y,
        TauCeti.Probability.multinomialWeight_def]
    · simp

/-- Each coordinate marginal $Y_j$ of `refinedMultinomialMeasure n p` has the binomial law
$\mathrm{Bin}(n, p_j)$ (Section 2.4). -/
theorem map_coord_refinedMultinomialMeasure (n : ℕ) {k : ℕ}
    (p : Convexity.StdSimplex NNReal (Fin k)) (j : Fin k) :
    (refinedMultinomialMeasure n p).map (fun x ↦ x.1 j) =
      Bin(n, p.multinomialCellProbability j) := by
  have hcomp : (fun x : (Fin k → ℕ) × ℕ ↦ x.1 j) = (fun y : Fin k → ℕ ↦ y j) ∘ Prod.fst := rfl
  rw [hcomp, ← MeasureTheory.Measure.map_map (by fun_prop) measurable_fst,
    map_fst_refinedMultinomialMeasure, TauCeti.Probability.map_eval_multinomialMeasure]

/-- Exact joint marginal probability $P(Y_j = m, I = i)$ for general $k$: the sum of
$\mathrm{inv}(y_1, \dots, y_k; i) \prod_{r=1}^k p_r^{y_r}$ over all weak $k$-compositions $y$ of
$n$ with $y_j = m$. -/
theorem jointMarginal_eq_sum (n : ℕ) {k : ℕ}
    (p : Convexity.StdSimplex NNReal (Fin k)) (j : Fin k) (m i : ℕ) :
    ((refinedMultinomialPMF n p).map (fun x ↦ (x.1 j, x.2))) (m, i) =
      ∑ y ∈ (weakCompFinset k n).filter (fun y ↦ y j = m),
        (invCount y i : ℝ≥0∞) * ∏ r : Fin k, (p.weights r : ℝ≥0∞) ^ y r := by
  classical
  rw [PMF.map_apply]
  have htsum : (∑' x : (Fin k → ℕ) × ℕ,
        if (m, i) = (x.1 j, x.2) then refinedMultinomialPMF n p x else 0) =
      ∑ x ∈ (weakCompFinset k n) ×ˢ ({i} : Finset ℕ),
        if (m, i) = (x.1 j, x.2) then refinedMultinomialPMF n p x else 0 := by
    refine tsum_eq_sum fun x hx ↦ ?_
    simp only [Finset.mem_product, mem_weakCompFinset_iff, Finset.mem_singleton, not_and_or] at hx
    rcases hx with hy | hi
    · simp [hy]
    · simp [Ne.symm hi]
  convert htsum.trans ?_ using 1
  · refine tsum_congr fun x ↦ by split_ifs <;> rfl
  · simp only [Finset.sum_product, Finset.sum_singleton, Finset.sum_filter]
    refine Finset.sum_congr rfl fun y hy ↦ ?_
    have hy' : ∑ r : Fin k, y r = n := mem_weakCompFinset_iff.mp hy
    by_cases hym : y j = m <;> simp [hym, hy', Ne.symm]

/-- When $k = 2$, the joint marginal $P(Y_j = m, I = i)$ for $m \le n$ simplifies to
$\mathrm{inv}(m, n - m; i)\, p_j^m (1 - p_j)^{n - m}$ (repaired form of Section 2.4,
Eq. (2.7)). -/
theorem jointMarginal_eq_of_k_eq_two (n : ℕ)
    (p : Convexity.StdSimplex NNReal (Fin 2)) (j : Fin 2) {m : ℕ} (hm : m ≤ n) (i : ℕ) :
    ((refinedMultinomialPMF n p).map (fun x ↦ (x.1 j, x.2))) (m, i) =
      (invCount (![m, n - m] : Fin 2 → ℕ) i : ℝ≥0∞) *
        (p.weights j : ℝ≥0∞) ^ m * ((1 - p.weights j : NNReal) : ℝ≥0∞) ^ (n - m) := by
  rw [jointMarginal_eq_sum]
  have htot : p.weights 0 + p.weights 1 = 1 := p.total_fin_two
  fin_cases j
  · dsimp only [Fin.zero_eta]
    have hfilt : (weakCompFinset 2 n).filter (fun y ↦ y 0 = m) = {![m, n - m]} := by
      ext y
      simp only [Finset.mem_filter, mem_weakCompFinset_iff, Fin.sum_univ_two, Finset.mem_singleton]
      refine ⟨fun ⟨hsum, hy0⟩ ↦ ?_, fun h ↦ by subst h; simp [Nat.add_sub_of_le hm]⟩
      ext r; fin_cases r
      · exact hy0
      · dsimp only [Fin.mk_one]; change y 1 = n - m; omega
    have hp1 : p.weights 1 = 1 - p.weights 0 := eq_tsub_of_add_eq (by simp [add_comm, htot])
    rw [hfilt, Finset.sum_singleton, Fin.prod_univ_two]; simp [hp1, mul_assoc]
  · dsimp only [Fin.mk_one]
    have hfilt : (weakCompFinset 2 n).filter (fun y ↦ y 1 = m) = {![n - m, m]} := by
      ext y
      simp only [Finset.mem_filter, mem_weakCompFinset_iff, Fin.sum_univ_two, Finset.mem_singleton]
      refine ⟨fun ⟨hsum, hy1⟩ ↦ ?_, fun h ↦ by subst h; simp [Nat.sub_add_cancel hm]⟩
      ext r; fin_cases r
      · dsimp only [Fin.zero_eta]; change y 0 = n - m; omega
      · exact hy1
    have hp0 : p.weights 0 = 1 - p.weights 1 := eq_tsub_of_add_eq htot
    have hrev_eq : (![n - m, m] : Fin 2 → ℕ) = (![m, n - m] : Fin 2 → ℕ) ∘ Fin.rev := by
      ext r; fin_cases r <;> rfl
    have hinv_eq : invCount (![n - m, m] : Fin 2 → ℕ) i = invCount (![m, n - m] : Fin 2 → ℕ) i := by
      rw [hrev_eq, invCount_comp_rev]
    rw [hfilt, Finset.sum_singleton, Fin.prod_univ_two, hinv_eq]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, hp0]; ring

/-- The uniform probability vector `(1 / k, ..., 1 / k)` on `Fin k` for `1 ≤ k`. -/
noncomputable def uniformSimplex {k : ℕ} (hk : 1 ≤ k) :
    Convexity.StdSimplex NNReal (Fin k) where
  weights := Finsupp.equivFunOnFinite.symm fun _ : Fin k ↦ (1 : NNReal) / (k : NNReal)
  nonneg _ := bot_le
  total := by
    rw [Finsupp.sum_fintype _ _ (by simp)]
    have hk0 : (k : NNReal) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    simp [Finsupp.equivFunOnFinite, mul_inv_cancel₀ hk0]

/-- Each cell of `uniformSimplex hk` has weight `1 / k`. -/
theorem uniformSimplex_weights {k : ℕ} (hk : 1 ≤ k) (r : Fin k) :
    (uniformSimplex hk).weights r = (1 : NNReal) / (k : NNReal) := by
  simp [uniformSimplex, Finsupp.equivFunOnFinite]

/-- Counterexample to Section 2.4, Eq. (2.7) for $n = k = 3$ and uniform
$p = (1/3, 1/3, 1/3)$:
$P(Y_0 = 1, I = 0) = 1/9 \ne 4/27 = \mathrm{inv}(1, 2; 0) p_0 (1 - p_0)^2$. -/
theorem jointMarginal_eq_380_counterexample :
    ∃ (p : Convexity.StdSimplex NNReal (Fin 3)),
      ((refinedMultinomialPMF 3 p).map (fun x ↦ (x.1 0, x.2))) (1, 0) ≠
        (invCount (![1, 2] : Fin 2 → ℕ) 0 : ℝ≥0∞) *
          (p.weights 0 : ℝ≥0∞) ^ 1 * ((1 - p.weights 0 : NNReal) : ℝ≥0∞) ^ 2 := by
  let p := uniformSimplex (by decide : 1 ≤ 3)
  refine ⟨p, ?_⟩
  rw [jointMarginal_eq_sum]
  have hw : ∀ r : Fin 3, (p.weights r : ℝ≥0∞) = (((1 / 3 : NNReal)) : ℝ≥0∞) := fun r ↦
    congrArg ((↑) : NNReal → ℝ≥0∞) (uniformSimplex_weights (by decide : 1 ≤ 3) r)
  have hlhs : (∑ y ∈ (weakCompFinset 3 3).filter (fun y ↦ y 0 = 1),
        (invCount y 0 : ℝ≥0∞) * ∏ r : Fin 3, (p.weights r : ℝ≥0∞) ^ y r) =
      (((1 / 9 : NNReal)) : ℝ≥0∞) := by
    have hterm : ∀ y ∈ (weakCompFinset 3 3).filter (fun y ↦ y 0 = 1),
        (invCount y 0 : ℝ≥0∞) * ∏ r : Fin 3, (p.weights r : ℝ≥0∞) ^ y r =
        ((((1 / 3 : NNReal) ^ 3 : NNReal)) : ℝ≥0∞) := by
      intro y hy
      have hy3 : ∑ r : Fin 3, y r = 3 := mem_weakCompFinset_iff.mp (Finset.mem_filter.mp hy).1
      simp only [invCount_zero y, Nat.cast_one, one_mul, hw, Finset.prod_pow_eq_pow_sum, hy3,
        ENNReal.coe_pow]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
    have hcard : #((weakCompFinset 3 3).filter (fun y ↦ y 0 = 1)) = 3 := by decide
    have hnn : (3 : NNReal) * (1 / 3 : NNReal) ^ 3 = 1 / 9 := by
      rw [← NNReal.coe_inj]; push_cast; norm_num
    have h3 : (3 : ℝ≥0∞) = ((3 : NNReal) : ℝ≥0∞) := rfl
    rw [hcard, Nat.cast_ofNat, h3, ← ENNReal.coe_mul, hnn]
  have hrhs : (invCount (![1, 2] : Fin 2 → ℕ) 0 : ℝ≥0∞) *
        (p.weights 0 : ℝ≥0∞) ^ 1 * ((1 - p.weights 0 : NNReal) : ℝ≥0∞) ^ 2 =
      (((4 / 27 : NNReal)) : ℝ≥0∞) := by
    have hnn : (1 / 3 : NNReal) ^ 1 * (1 - (1 / 3 : NNReal)) ^ 2 = 4 / 27 := by
      have hle : (1 / 3 : NNReal) ≤ 1 := by rw [← NNReal.coe_le_coe]; push_cast; norm_num
      rw [← NNReal.coe_inj]
      simp only [NNReal.coe_mul, NNReal.coe_pow, NNReal.coe_sub hle, NNReal.coe_one,
        NNReal.coe_div, NNReal.coe_ofNat]
      norm_num
    have hw0 : p.weights 0 = 1 / 3 := uniformSimplex_weights (by decide : 1 ≤ 3) 0
    simp only [invCount_zero, Nat.cast_one, one_mul, hw0, ← ENNReal.coe_pow, ← ENNReal.coe_mul, hnn]
  rw [hlhs, hrhs]
  exact ENNReal.coe_ne_coe.mpr (by norm_num)

end Marginals

section MarginalI

/-- The marginal probability mass function of the inversion count $I$
(Section 4.1, Eq. (4.1)). -/
noncomputable def invMarginalPMF (n : ℕ) {k : ℕ}
    (p : Convexity.StdSimplex NNReal (Fin k)) : PMF ℕ :=
  (refinedMultinomialPMF n p).map Prod.snd

/-- Pointwise evaluation of `invMarginalPMF` (Section 4.1, Eq. (4.1)):
$P(I = i) = \sum_{y \in \mathscr{C}_k(n)} \mathrm{inv}(y_1, \dots, y_k; i)\,
p_1^{y_1} \cdots p_k^{y_k}$. -/
theorem invMarginalPMF_apply (n : ℕ) {k : ℕ}
    (p : Convexity.StdSimplex NNReal (Fin k)) (i : ℕ) :
    invMarginalPMF n p i =
      ∑ y ∈ weakCompFinset k n,
        (invCount y i : ℝ≥0∞) * ∏ r : Fin k, (p.weights r : ℝ≥0∞) ^ y r := by
  classical
  rw [invMarginalPMF, PMF.map_apply]
  have htsum : (∑' x : (Fin k → ℕ) × ℕ,
        if i = x.2 then refinedMultinomialPMF n p x else 0) =
      ∑ x ∈ (weakCompFinset k n) ×ˢ ({i} : Finset ℕ),
        if i = x.2 then refinedMultinomialPMF n p x else 0 := by
    refine tsum_eq_sum fun x hx ↦ ?_
    simp only [Finset.mem_product, mem_weakCompFinset_iff, Finset.mem_singleton, not_and_or] at hx
    rcases hx with hy | hi
    · simp [hy]
    · simp [Ne.symm hi]
  convert htsum.trans ?_ using 1
  · refine tsum_congr fun x ↦ by split_ifs <;> rfl
  · simp only [Finset.sum_product, Finset.sum_singleton]
    refine Finset.sum_congr rfl fun y hy ↦ ?_
    have hy' : ∑ r : Fin k, y r = n := mem_weakCompFinset_iff.mp hy
    simp [hy']

/-- Equiprobable specialization of `invMarginalPMF` (Section 4.1, Eq. (4.2)): when
$p_1 = \cdots = p_k = 1/k$ ($k \ge 1$),
$P(I = i) = \frac{1}{k^n} \sum_{y \in \mathscr{C}_k(n)} \mathrm{inv}(y_1, \dots, y_k; i)$. -/
theorem invMarginalPMF_uniform_apply {k : ℕ} (hk : 1 ≤ k) (n i : ℕ) :
    invMarginalPMF n (uniformSimplex hk) i =
      (∑ y ∈ weakCompFinset k n, (invCount y i : ℝ≥0∞)) / (k : ℝ≥0∞) ^ n := by
  rw [invMarginalPMF_apply]
  have hw : ∀ r : Fin k, ((uniformSimplex hk).weights r : ℝ≥0∞) = (k : ℝ≥0∞)⁻¹ := by
    intro r
    rw [uniformSimplex_weights, one_div, ENNReal.coe_inv (Nat.cast_ne_zero.mpr (by omega)),
      ENNReal.coe_natCast]
  calc
    (∑ y ∈ weakCompFinset k n,
        (invCount y i : ℝ≥0∞) *
          ∏ r : Fin k, ((uniformSimplex hk).weights r : ℝ≥0∞) ^ y r)
      = ∑ y ∈ weakCompFinset k n, (invCount y i : ℝ≥0∞) * ((k : ℝ≥0∞) ^ n)⁻¹ := by
        refine Finset.sum_congr rfl fun y hy ↦ ?_
        have hy' : ∑ r : Fin k, y r = n := mem_weakCompFinset_iff.mp hy
        simp only [hw, Finset.prod_pow_eq_pow_sum, hy', ENNReal.inv_pow]
    _ = (∑ y ∈ weakCompFinset k n, (invCount y i : ℝ≥0∞)) / (k : ℝ≥0∞) ^ n := by
        rw [← Finset.sum_mul, div_eq_mul_inv]

/-- Probability of zero inversions under uniform cell probabilities (Section 4.1):
$P(I = 0) = \frac{1}{k^n} \binom{n + k - 1}{n}$ for $k \ge 1$. -/
theorem invMarginalPMF_uniform_zero {k : ℕ} (hk : 1 ≤ k) (n : ℕ) :
    invMarginalPMF n (uniformSimplex hk) 0 =
      (((n + k - 1).choose n : ℕ) : ℝ≥0∞) / (k : ℝ≥0∞) ^ n := by
  rw [invMarginalPMF_uniform_apply hk n 0]
  have hsum : (∑ y ∈ weakCompFinset k n, (invCount y 0 : ℝ≥0∞)) =
      (((n + k - 1).choose n : ℕ) : ℝ≥0∞) := by
    simp only [invCount_zero, Nat.cast_one, Finset.sum_const, nsmul_eq_mul, mul_one,
      card_weakCompFinset hk n]
    have hchoose : (n + k - 1).choose (k - 1) = (n + k - 1).choose n := by
      have hsub : (n + k - 1) - n = k - 1 := by omega
      rw [← hsub]
      exact Nat.choose_symm (by omega)
    rw [hchoose]
  rw [hsum]

/-- Marginal probability `invMarginalPMF n p i` vanishes for
$i > \lfloor (k - 1) n^2 / (2 k) \rfloor$ and $k \ge 1$ (Section 4.1). -/
theorem invMarginalPMF_eq_zero_of_bound_lt (n : ℕ) {k : ℕ} (hk : 1 ≤ k)
    (p : Convexity.StdSimplex NNReal (Fin k)) {i : ℕ}
    (hi : (k - 1) * n ^ 2 / (2 * k) < i) :
    invMarginalPMF n p i = 0 := by
  rw [invMarginalPMF_apply]
  refine Finset.sum_eq_zero fun y hy ↦ ?_
  have hmax : maxInversions y < i := by
    have hle := maxInversions_le_mul_sq_div hk y
    rw [mem_weakCompFinset_iff.mp hy] at hle
    omega
  simp [invCount_eq_zero_of_maxInversions_lt y hmax]

end MarginalI

section ConditionalDistribution

/-- The conditional probability mass function of the inversion count $I$ given cell counts
$\mathbf{Y} = \mathbf{y}$ (Section 5, Eq. (5.1)):
$P(I = i \mid \mathbf{Y} = \mathbf{y}) = \mathrm{inv}(y_1, \dots, y_k; i) /
\binom{y_1 + \cdots + y_k}{y_1, \dots, y_k}$. -/
noncomputable def condInvPMF {k : ℕ} (y : Fin k → ℕ) : PMF ℕ :=
  ⟨fun i ↦ (invCount y i : ℝ≥0∞) / (Nat.multinomial Finset.univ y : ℝ≥0∞), by
    have hpos : (Nat.multinomial Finset.univ y : ℝ≥0∞) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.multinomial_pos Finset.univ y))
    have htop : (Nat.multinomial Finset.univ y : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
    have hsum : (∑ i ∈ Finset.range (maxInversions y + 1),
        (invCount y i : ℝ≥0∞) / (Nat.multinomial Finset.univ y : ℝ≥0∞)) = 1 := by
      simp_rw [div_eq_mul_inv]
      rw [← Finset.sum_mul, ← Nat.cast_sum, sum_invCount y, ← div_eq_mul_inv,
        ENNReal.div_self hpos htop]
    refine hsum ▸ hasSum_sum_of_ne_finset_zero fun i hi ↦ ?_
    have hlt : maxInversions y < i :=
      Nat.lt_of_succ_le (not_lt.mp (Finset.mem_range.not.mp hi))
    rw [invCount_eq_zero_of_maxInversions_lt y hlt, Nat.cast_zero, ENNReal.zero_div]⟩

/-- Pointwise formula for `condInvPMF` (Section 5, Eq. (5.1)). -/
theorem condInvPMF_apply {k : ℕ} (y : Fin k → ℕ) (i : ℕ) :
    condInvPMF y i = (invCount y i : ℝ≥0∞) / (Nat.multinomial Finset.univ y : ℝ≥0∞) := rfl

/-- Conditional probability `condInvPMF y i` vanishes for $i > \sum_{1 \le r < s \le k} y_r y_s$
(Section 5). -/
theorem condInvPMF_eq_zero_of_maxInversions_lt {k : ℕ} (y : Fin k → ℕ) {i : ℕ}
    (hi : maxInversions y < i) : condInvPMF y i = 0 := by
  rw [condInvPMF_apply, invCount_eq_zero_of_maxInversions_lt y hi, Nat.cast_zero, ENNReal.zero_div]

/-- Factorization of the joint PMF into the multinomial marginal and the conditional inversion PMF
for `y ∈ weakCompFinset k n`. -/
theorem refinedMultinomialPMF_eq_mul_condInvPMF {n k : ℕ}
    (p : Convexity.StdSimplex NNReal (Fin k)) {y : Fin k → ℕ}
    (hy : y ∈ weakCompFinset k n) (i : ℕ) :
    refinedMultinomialPMF n p (y, i) =
      TauCeti.Probability.multinomialWeight p.weights y * condInvPMF y i := by
  have hy' : ∑ r : Fin k, y r = n := mem_weakCompFinset_iff.mp hy
  have hpos : (Nat.multinomial Finset.univ y : ℝ≥0∞) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.multinomial_pos Finset.univ y))
  have htop : (Nat.multinomial Finset.univ y : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  simp only [refinedMultinomialPMF_apply, hy', ↓reduceIte, condInvPMF_apply,
    TauCeti.Probability.multinomialWeight_def]
  calc
    (invCount y i : ℝ≥0∞) * ∏ r : Fin k, (p.weights r : ℝ≥0∞) ^ y r
      = ((Nat.multinomial Finset.univ y : ℝ≥0∞) *
            ((invCount y i : ℝ≥0∞) / (Nat.multinomial Finset.univ y : ℝ≥0∞))) *
          ∏ r : Fin k, (p.weights r : ℝ≥0∞) ^ y r := by
        rw [ENNReal.mul_div_cancel hpos htop]
    _ = ((Nat.multinomial Finset.univ y : ℝ≥0∞) *
            ∏ r : Fin k, (p.weights r : ℝ≥0∞) ^ y r) *
          ((invCount y i : ℝ≥0∞) / (Nat.multinomial Finset.univ y : ℝ≥0∞)) := by
        ring

private lemma rev_mem_multisetPerms {k : ℕ} {y : Fin k → ℕ} {w : Fin (∑ r, y r) → Fin k}
    (hw : w ∈ multisetPerms y) : w ∘ Fin.rev ∈ multisetPerms y := by
  simp only [mem_multisetPerms_iff] at hw ⊢
  intro r
  have heq : (Finset.univ.filter fun a : Fin (∑ r, y r) ↦ (w ∘ Fin.rev) a = r) =
      (Finset.univ.filter fun b : Fin (∑ r, y r) ↦ w b = r).image Fin.rev := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply, Finset.mem_image]
    exact ⟨fun h ↦ ⟨Fin.rev a, by simpa using h, Fin.rev_rev a⟩,
      fun ⟨b, hb, hba⟩ ↦ by subst hba; simpa using hb⟩
  rw [heq, Finset.card_image_of_injective _ Fin.rev_injective, hw r]

private lemma card_inversions_add_rev {k : ℕ} {y : Fin k → ℕ} {w : Fin (∑ r, y r) → Fin k}
    (hw : w ∈ multisetPerms y) :
    #(Finset.univ.inversions w) + #(Finset.univ.inversions (w ∘ Fin.rev)) = maxInversions y := by
  let N := ∑ r : Fin k, y r
  let D : Finset (Fin N × Fin N) :=
    (Finset.univ ×ˢ Finset.univ).filter fun p ↦ p.1 < p.2 ∧ w p.1 ≠ w p.2
  let D₂ : Finset (Fin N × Fin N) :=
    (Finset.univ ×ˢ Finset.univ).filter fun p ↦ p.1 < p.2 ∧ w p.1 < w p.2
  have hpart : D = Finset.univ.inversions w ∪ D₂ := by
    ext ⟨a, b⟩
    simp only [D, D₂, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and,
      Finset.mem_union, Finset.mem_inversions]
    rcases lt_trichotomy (w a) (w b) with hlt | heq | hgt
    · exact ⟨fun h ↦ Or.inr ⟨h.1, hlt⟩, fun _ ↦ ⟨by tauto, ne_of_lt hlt⟩⟩
    · simp [heq]
    · exact ⟨fun h ↦ Or.inl ⟨h.1, hgt⟩, fun _ ↦ ⟨by tauto, ne_of_gt hgt⟩⟩
  have hdisj : Disjoint (Finset.univ.inversions w) D₂ := by
    rw [Finset.disjoint_left]; intro ⟨a, b⟩ h₁ h₂
    rw [Finset.mem_inversions] at h₁; simp only [D₂, Finset.mem_filter] at h₂
    exact lt_asymm h₁.2.2.2 h₂.2.2
  have hrev_card : #D₂ = #(Finset.univ.inversions (w ∘ Fin.rev)) := by
    refine Finset.card_nbij (fun p : Fin N × Fin N ↦ (Fin.rev p.2, Fin.rev p.1)) ?_ ?_ ?_
    · rintro ⟨a, b⟩ hp
      simp only [D₂, Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_univ,
        true_and] at hp
      rw [Finset.mem_coe, Finset.mem_inversions]
      exact ⟨Finset.mem_univ _, Finset.mem_univ _, Fin.rev_lt_rev.mpr hp.1, by simpa using hp.2⟩
    · rintro ⟨a₁, b₁⟩ _ ⟨a₂, b₂⟩ _ h
      simp only [Prod.mk.injEq, Fin.rev_inj] at h; exact Prod.ext h.2 h.1
    · rintro ⟨c, d⟩ hcd
      rw [Finset.mem_coe, Finset.mem_inversions] at hcd
      refine ⟨(Fin.rev d, Fin.rev c), ?_, by simp⟩
      simp only [D₂, Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_univ,
        true_and]
      exact ⟨by simpa using Fin.rev_lt_rev.mpr hcd.2.2.1, by simpa using hcd.2.2.2⟩
  have hD_card : #D = maxInversions y := by
    let E : Finset (Fin N × Fin N) :=
      (Finset.univ ×ˢ Finset.univ).filter fun p ↦ w p.1 = w p.2
    let D' : Finset (Fin N × Fin N) :=
      (Finset.univ ×ˢ Finset.univ).filter fun p ↦ p.2 < p.1 ∧ w p.1 ≠ w p.2
    have hall : (Finset.univ ×ˢ Finset.univ : Finset (Fin N × Fin N)) = (D ∪ D') ∪ E := by
      ext ⟨a, b⟩
      simp only [D, D', E, Finset.mem_product, Finset.mem_univ, true_and, Finset.mem_union,
        Finset.mem_filter]
      by_cases hwab : w a = w b
      · exact ⟨fun _ ↦ Or.inr hwab, fun _ ↦ trivial⟩
      · rcases lt_trichotomy a b with hlt | rfl | hgt
        · exact ⟨fun _ ↦ Or.inl (Or.inl ⟨hlt, hwab⟩), fun _ ↦ trivial⟩
        · exact absurd rfl hwab
        · exact ⟨fun _ ↦ Or.inl (Or.inr ⟨hgt, hwab⟩), fun _ ↦ trivial⟩
    have hdisj₁ : Disjoint D D' := by
      rw [Finset.disjoint_left]; intro ⟨a, b⟩ h₁ h₂
      simp only [D, D', Finset.mem_filter] at h₁ h₂; exact lt_asymm h₁.2.1 h₂.2.1
    have hdisj₂ : Disjoint (D ∪ D') E := by
      rw [Finset.disjoint_left]; intro ⟨a, b⟩ h₁ h₂
      simp only [E, Finset.mem_filter] at h₂
      rcases Finset.mem_union.mp h₁ with h | h <;> simp only [D, D', Finset.mem_filter] at h
      · exact h.2.2 h₂.2
      · exact h.2.2 h₂.2
    have hD'_card : #D' = #D := by
      refine Finset.card_nbij Prod.swap ?_ (fun _ _ _ _ h ↦ Prod.swap_injective h) ?_
      · rintro ⟨a, b⟩ h
        simp only [D, D', Finset.mem_coe, Finset.mem_filter, Finset.mem_product,
          Finset.mem_univ, true_and] at h ⊢; exact ⟨h.1, Ne.symm h.2⟩
      · rintro ⟨a, b⟩ h
        simp only [D, Finset.mem_coe, Finset.mem_filter, Finset.mem_product,
          Finset.mem_univ, true_and] at h
        refine ⟨(b, a), ?_, rfl⟩; simp [D', h.1, Ne.symm h.2]
    have hE_card : #E = ∑ r : Fin k, y r ^ 2 := by
      rw [Finset.card_eq_sum_card_fiberwise (f := fun p : Fin N × Fin N ↦ w p.1)
        (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      have hfib : {p ∈ E | w p.1 = r} =
          (Finset.univ.filter fun a : Fin N ↦ w a = r) ×ˢ
            (Finset.univ.filter fun b : Fin N ↦ w b = r) := by
        ext ⟨a, b⟩; simp only [E, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and]
        exact ⟨fun ⟨hab, har⟩ ↦ ⟨har, hab ▸ har⟩, fun ⟨har, hbr⟩ ↦ ⟨har.trans hbr.symm, har⟩⟩
      rw [hfib, Finset.card_product, mem_multisetPerms_iff.mp hw r, sq]
    have htot := congrArg Finset.card hall
    simp only [Finset.card_product, Finset.card_univ, Fintype.card_fin N, ← sq,
      Finset.card_union_of_disjoint hdisj₂, Finset.card_union_of_disjoint hdisj₁,
      hD'_card, hE_card, ← two_mul] at htot
    have h2 := two_mul_maxInversions_add_sum_sq y
    change N ^ 2 = 2 * #D + ∑ r : Fin k, y r ^ 2 at htot
    change 2 * maxInversions y + ∑ r : Fin k, y r ^ 2 = N ^ 2 at h2; omega
  rw [hpart, Finset.card_union_of_disjoint hdisj, hrev_card] at hD_card; exact hD_card

/-- The conditional expectation $E(I \mid \mathbf{Y} = \mathbf{y}) =
\sum_{i=0}^{M} i\, P(I = i \mid \mathbf{Y} = \mathbf{y})$. -/
noncomputable def condInvExpectation {k : ℕ} (y : Fin k → ℕ) : ℝ :=
  ∑ i ∈ Finset.range (maxInversions y + 1), (i : ℝ) * (condInvPMF y i).toReal

/-- Conditional expectation formula (Section 5, Eq. (5.2)):
$E(I \mid \mathbf{Y} = \mathbf{y}) = \frac{1}{2} \sum_{1 \le i < j \le k} y_i y_j$. -/
theorem condInvExpectation_eq {k : ℕ} (y : Fin k → ℕ) :
    condInvExpectation y = (1 / 2 : ℝ) * (maxInversions y : ℝ) := by
  have hfib : (∑ i ∈ Finset.range (maxInversions y + 1), i * invCount y i) =
      ∑ w ∈ multisetPerms y, #(Finset.univ.inversions w) := by
    have h1 : (∑ i ∈ Finset.range (maxInversions y + 1), i * invCount y i) =
        ∑ i ∈ Finset.range (maxInversions y + 1),
          ∑ w ∈ multisetPerms y with #(Finset.univ.inversions w) = i,
            #(Finset.univ.inversions w) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have h2 : (∑ w ∈ multisetPerms y with #(Finset.univ.inversions w) = i,
            #(Finset.univ.inversions w)) =
          ∑ _w ∈ multisetPerms y with #(Finset.univ.inversions _w) = i, i :=
        Finset.sum_congr rfl fun w hw ↦ (Finset.mem_filter.mp hw).2
      rw [h2, Finset.sum_const, smul_eq_mul, mul_comm, invCount_def]
    rw [h1, Finset.sum_fiberwise_of_maps_to]
    exact fun w hw ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (card_inversions_le_maxInversions hw))
  have hrev_sum : (∑ w ∈ multisetPerms y, #(Finset.univ.inversions (w ∘ Fin.rev))) =
      ∑ w ∈ multisetPerms y, #(Finset.univ.inversions w) := by
    refine Finset.sum_nbij (fun w ↦ w ∘ Fin.rev) (fun _ hw ↦ rev_mem_multisetPerms hw)
      (fun _ _ _ _ h ↦ by funext a; simpa using congrFun h (Fin.rev a))
      (fun u hu ↦ ⟨u ∘ Fin.rev, rev_mem_multisetPerms hu, by funext a; simp⟩) (fun _ _ ↦ rfl)
  have h2sum : 2 * (∑ i ∈ Finset.range (maxInversions y + 1), i * invCount y i) =
      Nat.multinomial Finset.univ y * maxInversions y := by
    calc 2 * (∑ i ∈ Finset.range (maxInversions y + 1), i * invCount y i)
        = (∑ w ∈ multisetPerms y, #(Finset.univ.inversions w)) +
            ∑ w ∈ multisetPerms y, #(Finset.univ.inversions (w ∘ Fin.rev)) := by
          rw [hfib, hrev_sum, two_mul]
      _ = ∑ w ∈ multisetPerms y,
            (#(Finset.univ.inversions w) + #(Finset.univ.inversions (w ∘ Fin.rev))) := by
          rw [← Finset.sum_add_distrib]
      _ = ∑ _w ∈ multisetPerms y, maxInversions y :=
          Finset.sum_congr rfl fun _ hw ↦ card_inversions_add_rev hw
      _ = Nat.multinomial Finset.univ y * maxInversions y := by
          rw [Finset.sum_const, smul_eq_mul, card_multisetPerms y]
  have hm_ne : (Nat.multinomial Finset.univ y : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.multinomial_pos Finset.univ y))
  have hcast : 2 * (∑ i ∈ Finset.range (maxInversions y + 1), (i : ℝ) * (invCount y i : ℝ)) =
      (Nat.multinomial Finset.univ y : ℝ) * (maxInversions y : ℝ) := by exact_mod_cast h2sum
  simp only [condInvExpectation, condInvPMF_apply, ENNReal.toReal_div, ENNReal.toReal_natCast,
    ← mul_div_assoc, ← Finset.sum_div]
  field_simp [hm_ne]; linarith

end ConditionalDistribution

section HomogeneityApplication

/-- The normalized homogeneity index $H = 1 - \frac{2 I}{\sum_{1 \le i < j \le k} y_i y_j}$
(Section 6, unnumbered display). -/
noncomputable def homogeneityIndex {k : ℕ} (y : Fin k → ℕ) (i : ℕ) : ℝ :=
  1 - 2 * (i : ℝ) / (maxInversions y : ℝ)

/-- At $I = 0$ (the sorted sequence Eq. (6.1)), the homogeneity index equals $1$
(Section 6). -/
theorem homogeneityIndex_zero {k : ℕ} (y : Fin k → ℕ) :
    homogeneityIndex y 0 = 1 := by
  simp [homogeneityIndex]

/-- At $I = \sum_{i < j} y_i y_j > 0$ (the reverse-sorted sequence Eq. (6.2)), the
homogeneity index equals $-1$ (Section 6). -/
theorem homogeneityIndex_maxInversions {k : ℕ} {y : Fin k → ℕ} (hy : 0 < maxInversions y) :
    homogeneityIndex y (maxInversions y) = -1 := by
  have hne : (maxInversions y : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hy)
  simp only [homogeneityIndex]
  field_simp [hne]
  ring

/-- For $0 \le i \le \sum_{r < s} y_r y_s$ with $\sum_{r < s} y_r y_s > 0$, the homogeneity index
lies in $[-1, 1]$ (Section 6). -/
theorem homogeneityIndex_mem_Icc {k : ℕ} {y : Fin k → ℕ} (hy : 0 < maxInversions y)
    {i : ℕ} (hi : i ≤ maxInversions y) :
    homogeneityIndex y i ∈ Set.Icc (-1) 1 := by
  have hpos : (0 : ℝ) < (maxInversions y : ℝ) := Nat.cast_pos.mpr hy
  have hle : (i : ℝ) ≤ (maxInversions y : ℝ) := Nat.cast_le.mpr hi
  simp only [homogeneityIndex, Set.mem_Icc]
  constructor
  · rw [le_sub_iff_add_le, add_comm, ← le_sub_iff_add_le, div_le_iff₀ hpos]
    linarith
  · rw [sub_le_self_iff]
    positivity

/-- The conditional expectation of the homogeneity index $H$ given $\mathbf{Y} = \mathbf{y}$
vanishes whenever $\sum_{i < j} y_i y_j > 0$ (Section 6). -/
theorem condHomogeneityExpectation_eq_zero {k : ℕ} {y : Fin k → ℕ} (hy : 0 < maxInversions y) :
    ∑ i ∈ Finset.range (maxInversions y + 1),
      homogeneityIndex y i * (condInvPMF y i).toReal = 0 := by
  have hM : (maxInversions y : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hy)
  have hm_ne : (Nat.multinomial Finset.univ y : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.multinomial_pos Finset.univ y))
  have hpmf_sum : (∑ i ∈ Finset.range (maxInversions y + 1), (condInvPMF y i).toReal) = 1 := by
    have htoReal : (∑ i ∈ Finset.range (maxInversions y + 1), (condInvPMF y i).toReal) =
        ∑ i ∈ Finset.range (maxInversions y + 1),
          (invCount y i : ℝ) / (Nat.multinomial Finset.univ y : ℝ) := by
      simp only [condInvPMF_apply, ENNReal.toReal_div, ENNReal.toReal_natCast]
    rw [htoReal, ← Finset.sum_div, ← Nat.cast_sum, sum_invCount y, div_self hm_ne]
  have hsplit : (∑ i ∈ Finset.range (maxInversions y + 1),
        homogeneityIndex y i * (condInvPMF y i).toReal) =
      (∑ i ∈ Finset.range (maxInversions y + 1), (condInvPMF y i).toReal) -
        (2 / (maxInversions y : ℝ)) * condInvExpectation y := by
    simp only [homogeneityIndex, sub_mul, one_mul, Finset.sum_sub_distrib, condInvExpectation,
      Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  rw [hsplit, hpmf_sum, condInvExpectation_eq]
  field_simp [hM]
  ring

/-- In the 60-roll fair-die example with $\mathbf{y} = (10, 10, 10, 10, 10, 10)$, the maximum
possible number of inversions is $1500$ (Section 6). -/
theorem dieSixty_maxInversions : maxInversions (fun _ : Fin 6 ↦ 10) = 1500 := by
  decide

/-- In the 60-roll fair-die example with $\mathbf{y} = (10, 10, 10, 10, 10, 10)$, the conditional
expected number of inversions is $750$ (Section 6). -/
theorem dieSixty_condExpectation : condInvExpectation (fun _ : Fin 6 ↦ 10) = 750 := by
  rw [condInvExpectation_eq, dieSixty_maxInversions]
  norm_num

/-- In the 60-roll fair-die example, the nondecreasing sequence Eq. (6.1) ($I = 0$) has
homogeneity index $H = 1$ (Section 6). -/
theorem dieSixty_homogeneity_forw : homogeneityIndex (fun _ : Fin 6 ↦ 10) 0 = 1 :=
  homogeneityIndex_zero _

/-- In the 60-roll fair-die example, the nonincreasing sequence Eq. (6.2) ($I = 1500$)
has homogeneity index $H = -1$ (Section 6). -/
theorem dieSixty_homogeneity_backw : homogeneityIndex (fun _ : Fin 6 ↦ 10) 1500 = -1 := by
  rw [← dieSixty_maxInversions]
  exact homogeneityIndex_maxInversions (by rw [dieSixty_maxInversions]; decide)

end HomogeneityApplication

end Papers.arxiv_2409_05788
