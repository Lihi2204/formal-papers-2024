module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Li Wan, Wenyi Zhang, "Approaching Maximum
   Likelihood Decoding Performance via Reshuffling ORBGRAND", arXiv:2401.15946 (v1),
   https://arxiv.org/abs/2401.15946v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Fin.Tuple.Sort
public import Papers.arxiv_2401_15946.ChannelModel

/-!
# GRAND Ordering Policies, Search Problem Formulation, and Expected Query Count

This module formalizes GRAND ordering policies, reliability-metric sorting, GRAND decoding (full
and truncated), the idealized search problem of Section III.A,
Theorem 1, and Lemma 1 of `arXiv:2401.15946v1`.

## Main declarations

* `Papers.arxiv_2401_15946.PatternTable`: Bijective enumeration `Fin (2 ^ n) ≃ (Fin n → ZMod 2)`
  of all candidate error patterns `e(1), ..., e(2^n)`.
* `Papers.arxiv_2401_15946.OrderingPolicy`: Channel-output-dependent query permutation
  `π : (Fin n → ℝ) → Equiv.Perm (Fin (2 ^ n))`.
* `Papers.arxiv_2401_15946.IsMeasurablePolicy`: Borel measurability of every level set
  `{y | π y = σ₀}` of an ordering policy `π`.
* `Papers.arxiv_2401_15946.IsReliabilityOrdered` and
  `Papers.arxiv_2401_15946.reliabilityPolicy`: Ascending reliability ordering induced by a
  reliability vector `γ(y)`.
* `Papers.arxiv_2401_15946.grandDecode` and `Papers.arxiv_2401_15946.grandDecodeTrunc`:
  Sequential GRAND decoding and `T`-truncated GRAND decoding.
* `Papers.arxiv_2401_15946.searchQueryStep` and `Papers.arxiv_2401_15946.searchQueries`:
  Unique query step `t` with `θ(y) + e(π(y)(t)) = w` and 1-based query count.
* `Papers.arxiv_2401_15946.posteriorQueryProb`, `Papers.arxiv_2401_15946.expectedPosterior`,
  and `Papers.arxiv_2401_15946.expectedQueries`: Posterior query probabilities `s_t`, their
  expectations `𝔼_Y[S_t]`, and expected query count `Q`.
* `Papers.arxiv_2401_15946.expectedQueries_eq_sum`: Theorem 1,
  `Q = ∑ t, (t + 1) 𝔼_Y[S_t]`.
* `Papers.arxiv_2401_15946.posteriorQueryProb_uniform_eq_prod`: Lemma 1,
  product formula for `s_t` under i.i.d. uniform codeword bits.

## Source correspondence

* Section II.B, Section III.A, Theorem 1, and Lemma 1 of Li Wan and Wenyi Zhang, *Approaching
  Maximum Likelihood Decoding Performance via Reshuffling ORBGRAND*, `arXiv:2401.15946v1`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2401_15946

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

/-- Bijective enumeration `e : Fin (2 ^ n) ≃ 𝔽₂ⁿ` of all `2^n` binary error patterns. -/
abbrev PatternTable (n : ℕ) : Type := Fin (2 ^ n) ≃ (Fin n → ZMod 2)

/-- Canonical enumeration of `𝔽₂ⁿ` by `Fin (2 ^ n)`. -/
noncomputable def defaultPatternTable (n : ℕ) : PatternTable n :=
  (Fintype.equivFinOfCardEq (by simp [Fintype.card_fin])).symm

/-- An ordering policy `π` assigns to each channel output `y ∈ ℝⁿ` a permutation of query indices
`Fin (2 ^ n)`, so that query step `t` tests error pattern `e (π y t)`. -/
abbrev OrderingPolicy (n : ℕ) : Type := (Fin n → ℝ) → Equiv.Perm (Fin (2 ^ n))

/-- Borel measurability of an ordering policy `π`: every level set `{y | π y = σ₀}` is Borel
measurable in `ℝⁿ`. -/
def IsMeasurablePolicy {n : ℕ} (π : OrderingPolicy n) : Prop :=
  ∀ σ₀ : Equiv.Perm (Fin (2 ^ n)), MeasurableSet {y : Fin n → ℝ | π y = σ₀}

theorem isMeasurablePolicy_def {n : ℕ} (π : OrderingPolicy n) :
    IsMeasurablePolicy π ↔
      ∀ σ₀ : Equiv.Perm (Fin (2 ^ n)), MeasurableSet {y : Fin n → ℝ | π y = σ₀} := by
  simp [IsMeasurablePolicy]

theorem IsMeasurablePolicy.comp_perm {n : ℕ} {π : OrderingPolicy n} (hπ : IsMeasurablePolicy π)
    (τ : Equiv.Perm (Fin (2 ^ n))) : IsMeasurablePolicy (fun y ↦ π y * τ) := by
  intro σ₀
  have heq : {y : Fin n → ℝ | π y * τ = σ₀} = {y : Fin n → ℝ | π y = σ₀ * τ⁻¹} := by
    ext y
    simp [eq_mul_inv_iff_mul_eq]
  rw [heq]
  exact hπ (σ₀ * τ⁻¹)

/-- Accumulated reliability weight `∑_{i : e_i = 1} γ_i` of an error pattern `e ∈ 𝔽₂ⁿ`. -/
def patternReliability {n : ℕ} (γ : Fin n → ℝ) (e : Fin n → ZMod 2) : ℝ :=
  ∑ i : Fin n, if e i = 1 then γ i else 0

theorem patternReliability_def {n : ℕ} (γ : Fin n → ℝ) (e : Fin n → ZMod 2) :
    patternReliability γ e = ∑ i : Fin n, if e i = 1 then γ i else 0 := by
  simp [patternReliability]

/-- Predicate asserting that ordering policy `π` sorts candidate error patterns in ascending
order of accumulated reliability `∑_{i : e_i = 1} γ_i(y)` for every `y ∈ ℝⁿ`. -/
def IsReliabilityOrdered {n : ℕ} (e : PatternTable n)
    (γ : (Fin n → ℝ) → Fin n → ℝ) (π : OrderingPolicy n) : Prop :=
  ∀ (y : Fin n → ℝ) (t₁ t₂ : Fin (2 ^ n)),
    t₁ ≤ t₂ → patternReliability (γ y) (e (π y t₁)) ≤ patternReliability (γ y) (e (π y t₂))

theorem isReliabilityOrdered_def {n : ℕ} (e : PatternTable n)
    (γ : (Fin n → ℝ) → Fin n → ℝ) (π : OrderingPolicy n) :
    IsReliabilityOrdered e γ π ↔
      ∀ (y : Fin n → ℝ) (t₁ t₂ : Fin (2 ^ n)),
        t₁ ≤ t₂ →
          patternReliability (γ y) (e (π y t₁)) ≤ patternReliability (γ y) (e (π y t₂)) := by
  simp [IsReliabilityOrdered]

/-- Constructive ordering policy sorting error patterns in ascending order of accumulated
reliability `γ(y)` via `Tuple.sort`. -/
noncomputable def reliabilityPolicy {n : ℕ} (e : PatternTable n)
    (γ : (Fin n → ℝ) → Fin n → ℝ) : OrderingPolicy n :=
  fun y ↦ Tuple.sort (fun k : Fin (2 ^ n) ↦ patternReliability (γ y) (e k))

theorem reliabilityPolicy_apply {n : ℕ} (e : PatternTable n)
    (γ : (Fin n → ℝ) → Fin n → ℝ) (y : Fin n → ℝ) :
    reliabilityPolicy e γ y =
      Tuple.sort (fun k : Fin (2 ^ n) ↦ patternReliability (γ y) (e k)) := by
  simp [reliabilityPolicy]

theorem isReliabilityOrdered_reliabilityPolicy {n : ℕ} (e : PatternTable n)
    (γ : (Fin n → ℝ) → Fin n → ℝ) :
    IsReliabilityOrdered e γ (reliabilityPolicy e γ) := by
  intro y t₁ t₂ ht
  rw [reliabilityPolicy_apply]
  exact Tuple.monotone_sort (fun k : Fin (2 ^ n) ↦ patternReliability (γ y) (e k)) ht

/-- Full GRAND decoder: returns `θ(y) + e(π(y)(t))` for the first `t : Fin (2 ^ n)` landing in
code `C`, defaulting to `θ(y)` if `C` is empty. -/
noncomputable def grandDecode {n : ℕ} (C : BlockCode n)
    (e : PatternTable n) (π : OrderingPolicy n) (y : Fin n → ℝ) : Fin n → ZMod 2 := by
  classical
  exact if h : ∃ k : ℕ, ∃ hk : k < 2 ^ n, hardDecisionVec y + e (π y ⟨k, hk⟩) ∈ C then
    hardDecisionVec y + e (π y ⟨Nat.find h, (Nat.find_spec h).1⟩)
  else
    hardDecisionVec y

/-- Truncated GRAND decoder permitting at most `T` queries (`t.val < T`), returning `none` when
no codeword is found within `T` queries. -/
noncomputable def grandDecodeTrunc {n : ℕ} (C : BlockCode n)
    (e : PatternTable n) (π : OrderingPolicy n) (T : ℕ) (y : Fin n → ℝ) :
    Option (Fin n → ZMod 2) := by
  classical
  exact if h : ∃ k : ℕ, ∃ hk : k < 2 ^ n, k < T ∧ hardDecisionVec y + e (π y ⟨k, hk⟩) ∈ C then
    some (hardDecisionVec y + e (π y ⟨Nat.find h, (Nat.find_spec h).1⟩))
  else
    none

theorem grandDecode_mem_of_nonempty {n : ℕ} {C : BlockCode n}
    (hC : C.Nonempty) (e : PatternTable n) (π : OrderingPolicy n) (y : Fin n → ℝ) :
    grandDecode C e π y ∈ C := by
  classical
  obtain ⟨c, hc⟩ := hC
  let t₀ : Fin (2 ^ n) := (π y).symm (e.symm (hardDecisionVec y + c))
  have hex : ∃ k : ℕ, ∃ hk : k < 2 ^ n, hardDecisionVec y + e (π y ⟨k, hk⟩) ∈ C := by
    refine ⟨t₀.val, t₀.isLt, ?_⟩
    simp only [Fin.eta, t₀, Equiv.apply_symm_apply]
    have hinv : hardDecisionVec y + (hardDecisionVec y + c) = c := by
      ext i
      have h2 : hardDecisionVec y i + hardDecisionVec y i = 0 := CharTwo.add_self_eq_zero _
      calc hardDecisionVec y i + (hardDecisionVec y i + c i)
          = (hardDecisionVec y i + hardDecisionVec y i) + c i := by rw [add_assoc]
        _ = c i := by rw [h2, zero_add]
    rw [hinv]
    exact hc
  unfold grandDecode
  rw [dite_eq_left hex]
  exact (Nat.find_spec hex).2

theorem grandDecode_linearCode_mem {n : ℕ} (C : TauCeti.LinearCode (ZMod 2) (Fin n))
    (e : PatternTable n) (π : OrderingPolicy n) (y : Fin n → ℝ) :
    grandDecode (LinearCode.toBlockCode C) e π y ∈ C := by
  rw [← mem_linearCode_toBlockCode]
  exact grandDecode_mem_of_nonempty ⟨0, by simp [C.zero_mem]⟩ e π y

/-- The unique zero-based query step `t : Fin (2 ^ n)` at which the searcher encounters the
transmitted codeword `w`, i.e., `θ(y) + e(π(y)(t)) = w`. -/
noncomputable def searchQueryStep {n : ℕ} (e : PatternTable n) (π : OrderingPolicy n)
    (w : Fin n → ZMod 2) (y : Fin n → ℝ) : Fin (2 ^ n) :=
  (π y).symm (e.symm (hardDecisionVec y + w))

theorem searchQueryStep_def {n : ℕ} (e : PatternTable n) (π : OrderingPolicy n)
    (w : Fin n → ZMod 2) (y : Fin n → ℝ) :
    searchQueryStep e π w y = (π y).symm (e.symm (hardDecisionVec y + w)) := by
  simp [searchQueryStep]

/-- Uniqueness property from Section III.A:
`θ(y) + e(π(y)(t)) = w` holds if and only if `t = searchQueryStep e π w y`. -/
theorem hardDecisionVec_add_eq_iff_eq_searchQueryStep {n : ℕ} (e : PatternTable n)
    (π : OrderingPolicy n) (w : Fin n → ZMod 2) (y : Fin n → ℝ) (t : Fin (2 ^ n)) :
    hardDecisionVec y + e (π y t) = w ↔ t = searchQueryStep e π w y := by
  rw [searchQueryStep_def]
  constructor
  · intro h
    apply (π y).injective
    apply e.injective
    simp only [Equiv.apply_symm_apply]
    rw [← h]
    ext i
    have h2 : hardDecisionVec y i + hardDecisionVec y i = 0 := CharTwo.add_self_eq_zero _
    simp only [Pi.add_apply]
    calc e (π y t) i
        = (hardDecisionVec y i + hardDecisionVec y i) + e (π y t) i := by rw [h2, zero_add]
      _ = hardDecisionVec y i + (hardDecisionVec y i + e (π y t) i) := by rw [add_assoc]
  · rintro rfl
    simp only [Equiv.apply_symm_apply]
    ext i
    have h2 : hardDecisionVec y i + hardDecisionVec y i = 0 := CharTwo.add_self_eq_zero _
    simp only [Pi.add_apply]
    calc hardDecisionVec y i + (hardDecisionVec y i + w i)
        = (hardDecisionVec y i + hardDecisionVec y i) + w i := by rw [add_assoc]
      _ = w i := by rw [h2, zero_add]

/-- 1-based number of queries conducted before the searcher stops at `w` given observation `y`. -/
noncomputable def searchQueries {n : ℕ} (e : PatternTable n) (π : OrderingPolicy n)
    (w : Fin n → ZMod 2) (y : Fin n → ℝ) : ℝ :=
  (searchQueryStep e π w y : ℝ) + 1

theorem searchQueries_def {n : ℕ} (e : PatternTable n) (π : OrderingPolicy n)
    (w : Fin n → ZMod 2) (y : Fin n → ℝ) :
    searchQueries e π w y = (searchQueryStep e π w y : ℝ) + 1 := by
  simp [searchQueries]

theorem searchQueries_eq_sum_indicator {n : ℕ} (e : PatternTable n) (π : OrderingPolicy n)
    (w : Fin n → ZMod 2) (y : Fin n → ℝ) :
    searchQueries e π w y =
      ∑ t : Fin (2 ^ n), ((t : ℝ) + 1) *
        if hardDecisionVec y + e (π y t) = w then 1 else 0 := by
  rw [searchQueries_def]
  have h_eq : ∀ t : Fin (2 ^ n),
      (((t : ℝ) + 1) * if hardDecisionVec y + e (π y t) = w then 1 else 0) =
        if t = searchQueryStep e π w y then (t : ℝ) + 1 else 0 := by
    intro t
    by_cases ht : t = searchQueryStep e π w y
    · have ht' : hardDecisionVec y + e (π y t) = w :=
        (hardDecisionVec_add_eq_iff_eq_searchQueryStep e π w y t).mpr ht
      simp only [ite_eq_left_iff.mpr fun h ↦ absurd ht' h,
        ite_eq_left_iff.mpr fun h ↦ absurd ht h, mul_one]
    · have ht' : ¬ hardDecisionVec y + e (π y t) = w :=
        mt (hardDecisionVec_add_eq_iff_eq_searchQueryStep e π w y t).mp ht
      simp only [ite_eq_right_iff.mpr fun h ↦ absurd h ht',
        ite_eq_right_iff.mpr fun h ↦ absurd h ht, mul_zero]
  simp_rw [h_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- Equation `\label{eq:ML}`: posterior probability `s_t` that the transmitted codeword equals
`θ(y) + e(π(y)(t))` conditioned on `Y = y`. -/
noncomputable def posteriorQueryProb {n : ℕ} (prior : PMF (Fin n → ZMod 2)) (σ : ℝ)
    (e : PatternTable n) (π : OrderingPolicy n) (y : Fin n → ℝ) (t : Fin (2 ^ n)) : ℝ :=
  vecPosterior prior σ (hardDecisionVec y + e (π y t)) y

theorem posteriorQueryProb_def {n : ℕ} (prior : PMF (Fin n → ZMod 2)) (σ : ℝ)
    (e : PatternTable n) (π : OrderingPolicy n) (y : Fin n → ℝ) (t : Fin (2 ^ n)) :
    posteriorQueryProb prior σ e π y t =
      vecPosterior prior σ (hardDecisionVec y + e (π y t)) y := by
  simp [posteriorQueryProb]

theorem posteriorQueryProb_nonneg {n : ℕ} (prior : PMF (Fin n → ZMod 2)) {σ : ℝ} (hσ : 0 < σ)
    (e : PatternTable n) (π : OrderingPolicy n) (y : Fin n → ℝ) (t : Fin (2 ^ n)) :
    0 ≤ posteriorQueryProb prior σ e π y t := by
  rw [posteriorQueryProb_def, vecPosterior_def]
  exact div_nonneg
    (mul_nonneg ENNReal.toReal_nonneg (awgnVecDensity_pos hσ _ y).le)
    (outputDensity_pos prior hσ y).le

theorem sum_posteriorQueryProb {n : ℕ} (prior : PMF (Fin n → ZMod 2)) {σ : ℝ} (hσ : 0 < σ)
    (e : PatternTable n) (π : OrderingPolicy n) (y : Fin n → ℝ) :
    ∑ t : Fin (2 ^ n), posteriorQueryProb prior σ e π y t = 1 := by
  simp_rw [posteriorQueryProb_def]
  have hbij : Function.Bijective (fun t : Fin (2 ^ n) ↦ hardDecisionVec y + e (π y t)) := by
    refine ⟨fun t₁ t₂ h ↦ ?_, fun w ↦ ⟨searchQueryStep e π w y,
      (hardDecisionVec_add_eq_iff_eq_searchQueryStep e π w y _).mpr rfl⟩⟩
    have h1 := (hardDecisionVec_add_eq_iff_eq_searchQueryStep e π
      (hardDecisionVec y + e (π y t₂)) y t₁).mp h
    have h2 := (hardDecisionVec_add_eq_iff_eq_searchQueryStep e π
      (hardDecisionVec y + e (π y t₂)) y t₂).mp rfl
    exact h1.trans h2.symm
  rw [Fintype.sum_bijective _ hbij (fun t ↦ vecPosterior prior σ (hardDecisionVec y + e (π y t)) y)
    (fun w ↦ vecPosterior prior σ w y) (fun _ ↦ rfl)]
  exact sum_vecPosterior prior hσ y

theorem posteriorQueryProb_le_one {n : ℕ} (prior : PMF (Fin n → ZMod 2)) {σ : ℝ} (hσ : 0 < σ)
    (e : PatternTable n) (π : OrderingPolicy n) (y : Fin n → ℝ) (t : Fin (2 ^ n)) :
    posteriorQueryProb prior σ e π y t ≤ 1 := by
  calc posteriorQueryProb prior σ e π y t
      ≤ ∑ s : Fin (2 ^ n), posteriorQueryProb prior σ e π y s :=
        Finset.single_le_sum
          (fun s _ ↦ posteriorQueryProb_nonneg prior hσ e π y s) (Finset.mem_univ t)
    _ = 1 := sum_posteriorQueryProb prior hσ e π y

/-- Ensemble expectation `𝔼_Y[S_t]` of the `t`-th posterior query probability. -/
noncomputable def expectedPosterior {n : ℕ} (prior : PMF (Fin n → ZMod 2)) (σ : ℝ)
    (e : PatternTable n) (π : OrderingPolicy n) (t : Fin (2 ^ n)) : ℝ :=
  ∫ y, posteriorQueryProb prior σ e π y t ∂outputMeasure prior σ

theorem expectedPosterior_def {n : ℕ} (prior : PMF (Fin n → ZMod 2)) (σ : ℝ)
    (e : PatternTable n) (π : OrderingPolicy n) (t : Fin (2 ^ n)) :
    expectedPosterior prior σ e π t =
      ∫ y, posteriorQueryProb prior σ e π y t ∂outputMeasure prior σ := by
  simp [expectedPosterior]

/-- Expected number of queries `Q = 𝔼_{(W, Y)}[searchQueries]` before the searcher stops. -/
noncomputable def expectedQueries {n : ℕ} (prior : PMF (Fin n → ZMod 2)) (σ : ℝ)
    (e : PatternTable n) (π : OrderingPolicy n) : ℝ :=
  ∫ p, searchQueries e π p.1 p.2 ∂jointMeasure prior σ

theorem expectedQueries_def {n : ℕ} (prior : PMF (Fin n → ZMod 2)) (σ : ℝ)
    (e : PatternTable n) (π : OrderingPolicy n) :
    expectedQueries prior σ e π = ∫ p, searchQueries e π p.1 p.2 ∂jointMeasure prior σ := by
  simp [expectedQueries]

private theorem measurable_of_finite_comp_policy {n : ℕ} {α : Type*} [MeasurableSpace α]
    {π : OrderingPolicy n} (hπ : IsMeasurablePolicy π)
    (f : Equiv.Perm (Fin (2 ^ n)) → α) : Measurable (fun y ↦ f (π y)) := by
  classical
  intro s _
  have heq : (fun y ↦ f (π y)) ⁻¹' s =
      ⋃ σ₀ ∈ Finset.univ.filter (fun σ₀ : Equiv.Perm (Fin (2 ^ n)) ↦ f σ₀ ∈ s),
        {y : Fin n → ℝ | π y = σ₀} := by
    ext y
    simp
  rw [heq]
  exact Finset.measurableSet_biUnion _ fun σ₀ _ ↦ hπ σ₀

private theorem measurable_searchQueries {n : ℕ} (e : PatternTable n)
    {π : OrderingPolicy n} (hπ : IsMeasurablePolicy π) (w : Fin n → ZMod 2) :
    Measurable (searchQueries e π w) := by
  let : MeasurableSpace (Equiv.Perm (Fin (2 ^ n))) := ⊤
  have : MeasurableSingletonClass (Equiv.Perm (Fin (2 ^ n))) := ⟨fun _ ↦ trivial⟩
  have h1 : Measurable (fun y : Fin n → ℝ ↦
      (e.symm (hardDecisionVec y + w), π y)) :=
    ((measurable_of_finite _).comp ((measurable_hardDecisionVec n).add measurable_const)).prodMk
      (measurable_of_finite_comp_policy hπ id)
  have h2 : Measurable (fun p : Fin (2 ^ n) × Equiv.Perm (Fin (2 ^ n)) ↦
      ((p.2.symm p.1 : Fin (2 ^ n)) : ℝ) + 1) :=
    measurable_of_finite _
  have heq : searchQueries e π w =
      (fun p : Fin (2 ^ n) × Equiv.Perm (Fin (2 ^ n)) ↦
        ((p.2.symm p.1 : Fin (2 ^ n)) : ℝ) + 1) ∘
      (fun y : Fin n → ℝ ↦ (e.symm (hardDecisionVec y + w), π y)) := by
    ext y
    simp [searchQueries_def, searchQueryStep_def]
  rw [heq]
  exact h2.comp h1

/-- Borel measurability of `y ↦ posteriorQueryProb prior σ e π y t` when `π` is measurable. -/
theorem measurable_posteriorQueryProb {n : ℕ} (prior : PMF (Fin n → ZMod 2))
    (σ : ℝ) (e : PatternTable n) {π : OrderingPolicy n} (hπ : IsMeasurablePolicy π)
    (t : Fin (2 ^ n)) : Measurable (fun y ↦ posteriorQueryProb prior σ e π y t) := by
  have h_pat : Measurable (fun y : Fin n → ℝ ↦ hardDecisionVec y + e (π y t)) :=
    (measurable_hardDecisionVec n).add
      (measurable_of_finite_comp_policy hπ fun σ₀ ↦ e (σ₀ t))
  have h_eval : Measurable (fun p : (Fin n → ZMod 2) × (Fin n → ℝ) ↦
      vecPosterior prior σ p.1 p.2) :=
    measurable_from_prod_countable_right (measurable_vecPosterior prior σ)
  have heq : (fun y ↦ posteriorQueryProb prior σ e π y t) =
      (fun p : (Fin n → ZMod 2) × (Fin n → ℝ) ↦ vecPosterior prior σ p.1 p.2) ∘
      (fun y : Fin n → ℝ ↦ (hardDecisionVec y + e (π y t), y)) := by
    ext y
    simp [posteriorQueryProb_def]
  rw [heq]
  exact h_eval.comp (h_pat.prodMk measurable_id)

private theorem integral_finset_sum_search {α ι : Type*} [MeasurableSpace α]
    {μ : Measure α} (s : Finset ι) {f : ι → α → ℝ}
    (hf : ∀ i ∈ s, Integrable (f i) μ) :
    (∫ x, ∑ i ∈ s, f i x ∂μ) = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    have ha_int : Integrable (f a) μ := hf a (Finset.mem_insert_self a s)
    have hs_int : Integrable (fun x ↦ ∑ i ∈ s, f i x) μ := by
      have hsub : ∀ i ∈ s, Integrable (f i) μ := fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
      clear ih ha ha_int hf
      induction s using Finset.induction_on with
      | empty => simp
      | @insert b t hb ih2 =>
        simp only [Finset.sum_insert hb]
        exact (hsub b (Finset.mem_insert_self b t)).add
          (ih2 fun z hz ↦ hsub z (Finset.mem_insert_of_mem hz))
    rw [integral_add ha_int hs_int, ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

/-- **Theorem 1**:
For the search problem, the expected number of queries before the searcher stops is
`Q = ∑ t : Fin (2 ^ n), (t + 1) 𝔼_Y[S_t]`. -/
theorem expectedQueries_eq_sum {n : ℕ} (prior : PMF (Fin n → ZMod 2))
    {σ : ℝ} (hσ : 0 < σ) (e : PatternTable n) {π : OrderingPolicy n}
    (hπ : IsMeasurablePolicy π) :
    expectedQueries prior σ e π =
      ∑ t : Fin (2 ^ n), ((t : ℝ) + 1) * expectedPosterior prior σ e π t := by
  have h_int_w : ∀ w : Fin n → ZMod 2,
      Integrable (searchQueries e π w) (awgnVecMeasure σ w) := by
    intro w
    refine Integrable.of_bound (measurable_searchQueries e hπ w).aestronglyMeasurable
      (2 ^ n : ℝ) (Filter.Eventually.of_forall fun y ↦ ?_)
    rw [Real.norm_eq_abs, searchQueries_def, abs_of_nonneg (by positivity)]
    have hlt_nat : (searchQueryStep e π w y : ℕ) + 1 ≤ 2 ^ n :=
      Nat.succ_le_of_lt (searchQueryStep e π w y).isLt
    have hlt_real : (((searchQueryStep e π w y : ℕ) + 1 : ℕ) : ℝ) ≤ ((2 ^ n : ℕ) : ℝ) :=
      Nat.cast_le.mpr hlt_nat
    push_cast at hlt_real
    exact hlt_real
  have h_int_post : ∀ t : Fin (2 ^ n),
      Integrable (fun y ↦ ((t : ℝ) + 1) * posteriorQueryProb prior σ e π y t)
        (outputMeasure prior σ) := by
    intro t
    refine Integrable.of_bound
      ((measurable_const.mul (measurable_posteriorQueryProb prior σ e hπ t)).aestronglyMeasurable)
      ((t : ℝ) + 1) (Filter.Eventually.of_forall fun y ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity),
      abs_of_nonneg (posteriorQueryProb_nonneg prior hσ e π y t)]
    exact mul_le_of_le_one_right (by positivity) (posteriorQueryProb_le_one prior hσ e π y t)
  rw [expectedQueries_def,
    integral_jointMeasure_eq_integral_posterior prior hσ (searchQueries e π)
      (measurable_searchQueries e hπ) h_int_w]
  have h_inner : ∀ y : Fin n → ℝ,
      (∑ w : Fin n → ZMod 2, vecPosterior prior σ w y * searchQueries e π w y) =
        ∑ t : Fin (2 ^ n), ((t : ℝ) + 1) * posteriorQueryProb prior σ e π y t := by
    intro y
    simp_rw [searchQueries_eq_sum_indicator, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    have h_term : ∀ w : Fin n → ZMod 2,
        (vecPosterior prior σ w y *
          (((t : ℝ) + 1) * if hardDecisionVec y + e (π y t) = w then 1 else 0)) =
          if w = hardDecisionVec y + e (π y t) then
            ((t : ℝ) + 1) * posteriorQueryProb prior σ e π y t
          else 0 := by
      intro w
      by_cases hw : w = hardDecisionVec y + e (π y t)
      · subst hw
        simp [posteriorQueryProb_def, mul_comm]
      · have hw' : ¬ hardDecisionVec y + e (π y t) = w := Ne.symm hw
        simp [hw, hw']
    simp_rw [h_term, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  simp_rw [h_inner]
  rw [integral_finset_sum_search Finset.univ (fun t _ ↦ h_int_post t)]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [integral_const_mul, expectedPosterior_def]

/-- **Lemma 1**:
When `[W_1, ..., W_n]` are i.i.d. uniform bits on `𝔽₂`, given channel output `y`, the posterior
probability `s_t` is `∏_{i : e_i(π(y)(t)) = 1} (1 / (1 + exp(|ℓ_i|))) *
∏_{i : e_i(π(y)(t)) = 0} (exp(|ℓ_i|) / (1 + exp(|ℓ_i|)))`. -/
theorem posteriorQueryProb_uniform_eq_prod {n : ℕ} {σ : ℝ} (hσ : 0 < σ)
    (e : PatternTable n) (π : OrderingPolicy n) (y : Fin n → ℝ) (t : Fin (2 ^ n)) :
    posteriorQueryProb (PMF.uniformFintype (Fin n → ZMod 2)) σ e π y t =
      (∏ i ∈ Finset.univ.filter (fun i : Fin n ↦ e (π y t) i = 1),
        1 / (1 + Real.exp |llr σ (y i)|)) *
      (∏ i ∈ Finset.univ.filter (fun i : Fin n ↦ e (π y t) i = 0),
        Real.exp |llr σ (y i)| / (1 + Real.exp |llr σ (y i)|)) := by
  classical
  rw [posteriorQueryProb_def, vecPosterior_uniform_eq_prod hσ]
  have h_split :
      (∏ i : Fin n, bitPosterior σ ((hardDecisionVec y + e (π y t)) i) (y i)) =
        (∏ i ∈ Finset.univ.filter (fun i : Fin n ↦ e (π y t) i = 1),
          bitPosterior σ ((hardDecisionVec y + e (π y t)) i) (y i)) *
        (∏ i ∈ Finset.univ.filter (fun i : Fin n ↦ e (π y t) i ≠ 1),
          bitPosterior σ ((hardDecisionVec y + e (π y t)) i) (y i)) := by
    exact (Finset.prod_filter_mul_prod_filter_not Finset.univ
      (fun i : Fin n ↦ e (π y t) i = 1)
      (fun i ↦ bitPosterior σ ((hardDecisionVec y + e (π y t)) i) (y i))).symm
  have h_filt0 :
      Finset.univ.filter (fun i : Fin n ↦ e (π y t) i ≠ 1) =
        Finset.univ.filter (fun i : Fin n ↦ e (π y t) i = 0) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    generalize e (π y t) i = b
    fin_cases b
    · exact iff_of_true (fun h ↦ zero_ne_one h) rfl
    · exact iff_of_false (fun h ↦ h rfl) (fun h ↦ zero_ne_one h.symm)
  rw [h_split, h_filt0]
  congr 1
  · refine Finset.prod_congr rfl fun i hi ↦ ?_
    have hi1 : e (π y t) i = 1 := (Finset.mem_filter.mp hi).2
    simp only [Pi.add_apply, hardDecisionVec_apply, hi1]
    exact bitPosterior_ne_hardDecision hσ (y i)
  · refine Finset.prod_congr rfl fun i hi ↦ ?_
    have hi0 : e (π y t) i = 0 := (Finset.mem_filter.mp hi).2
    simp only [Pi.add_apply, hardDecisionVec_apply, hi0, add_zero]
    exact bitPosterior_eq_hardDecision hσ (y i)

end Papers.arxiv_2401_15946
