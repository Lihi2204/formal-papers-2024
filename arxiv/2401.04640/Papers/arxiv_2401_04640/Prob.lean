module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Flavia Chorobura, Ion Necoara, "Coordinate
   descent methods beyond smoothness and separability", arXiv:2401.04640,
   https://arxiv.org/abs/2401.04640. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.Probability.ConditionalExpectation
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Stochastic Coordinate Sampling Engine

This module provides the probability-space infrastructure for randomized (accelerated and relative)
block coordinate descent algorithms in Chorobura and Necoara, *Coordinate descent methods beyond
smoothness and separability* (`arXiv:2401.04640`).

## Main declarations

- `IsCoordSampler`: i.i.d. discrete coordinate sequence `idx : ℕ → Ω → Fin N` with law `prob`
  on a probability space `(Ω, μ)`.
- `exists_coordSampler`: canonical product-measure construction via `Measure.infinitePi`.
- `detIterate`, `randIterate`: deterministic trajectory from a coordinate tape and its random
  realization.
- `integrable_comp_randIterate`, `stronglyMeasurable_comp_randIterate`: automatic integrability
  and strong measurability of any real-valued observable of `randIterate`.
- `integral_comp_randIterate_succ`: one-step tower expectation identity.
- `condExp_comp_randIterate_succ_filtration`, `condExp_comp_randIterate_succ_state`: exact
  conditional expectation identities for the Markov step.
- `IsEpochCoordSampler`, `exists_epochCoordSampler`, `epochIterate`,
  `integral_comp_epochIterate_succ`: 2D independent coordinate array and epoch-level expectation
  identity for restarted coordinate descent (Algorithm 3).

## Source correspondence

- `Revision1-COAP.tex`, Sections 4–5 (`eq:probability`,
  `probabilities`, Algorithms 1–4).

## Formalization Notes

- None.
-/

@[expose] public section

namespace Papers.arxiv_2401_04640

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal

/-- An i.i.d. sequence of discrete coordinate indices `idx : ℕ → Ω → Fin N` with marginal
probabilities `prob : Fin N → ℝ` on a probability space `(Ω, μ)`. -/
structure IsCoordSampler {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
    (μ : Measure Ω) (idx : ℕ → Ω → Fin N) (prob : Fin N → ℝ) : Prop where
  /-- `μ` is a probability measure. -/
  isProb : IsProbabilityMeasure μ
  /-- Each random coordinate index is measurable. -/
  measurable : ∀ k, Measurable (idx k)
  /-- The sequence of coordinate indices is mutually independent. -/
  indep : iIndepFun idx μ
  /-- Probabilities are nonnegative. -/
  prob_nonneg : ∀ j, 0 ≤ prob j
  /-- Probabilities sum to one. -/
  sum_prob : ∑ j : Fin N, prob j = 1
  /-- Marginal law of each coordinate draw. -/
  law : ∀ k j, μ {ω | idx k ω = j} = ENNReal.ofReal (prob j)

/-- Canonical existence of an i.i.d. coordinate sampler on `ℕ → Fin N` via `Measure.infinitePi`. -/
theorem exists_coordSampler {N : ℕ} {prob : Fin N → ℝ}
    (hnn : ∀ j, 0 ≤ prob j) (hsum : ∑ j : Fin N, prob j = 1) :
    ∃ (μ : Measure (ℕ → Fin N)), IsCoordSampler μ (fun k ω ↦ ω k) prob := by
  have hsum_enn : ∑ j : Fin N, ENNReal.ofReal (prob j) = 1 := by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun j _ ↦ hnn j), hsum, ENNReal.ofReal_one]
  let p : PMF (Fin N) := PMF.ofFintype (fun j ↦ ENNReal.ofReal (prob j)) hsum_enn
  let ν : Measure (Fin N) := p.toMeasure
  have : IsProbabilityMeasure ν := PMF.toMeasure.isProbabilityMeasure p
  let μ : Measure (ℕ → Fin N) := Measure.infinitePi (fun _ : ℕ ↦ ν)
  refine ⟨μ, ⟨inferInstance, fun k ↦ measurable_pi_apply k, ?_, hnn, hsum, fun k j ↦ ?_⟩⟩
  · simpa using (iIndepFun_infinitePi (P := fun _ : ℕ ↦ ν) (X := fun _ ↦ id)
      (fun _ ↦ measurable_id))
  · have hmap : μ.map (fun ω : ℕ → Fin N ↦ ω k) = ν :=
      Measure.infinitePi_map_eval (fun _ : ℕ ↦ ν) k
    have hmeas : MeasurableSet ({j} : Set (Fin N)) := measurableSet_singleton j
    have h1 : μ {ω : ℕ → Fin N | ω k = j} = ν {j} := by
      have hpre : (fun ω : ℕ → Fin N ↦ ω k) ⁻¹' {j} = {ω : ℕ → Fin N | ω k = j} := rfl
      rw [← hpre, ← Measure.map_apply (measurable_pi_apply k) hmeas, hmap]
    rw [h1, PMF.toMeasure_apply_singleton p j hmeas]
    simp [p]

/-- Deterministic trajectory of a Markov-style update `step : S → Fin N → S` driven by a finite
coordinate tape `t : Fin k → Fin N`. -/
def detIterate {S : Type*} {N : ℕ} (step : S → Fin N → S) (s₀ : S) :
    ∀ (k : ℕ), (Fin k → Fin N) → S
  | 0, _ => s₀
  | k + 1, t => step (detIterate step s₀ k (fun m ↦ t m.castSucc)) (t (Fin.last k))

/-- Random trajectory `s_{k+1}(ω) = step (s_k(ω)) (idx k ω)` starting from `s₀`. -/
def randIterate {Ω S : Type*} {N : ℕ} (step : S → Fin N → S) (s₀ : S)
    (idx : ℕ → Ω → Fin N) : ℕ → Ω → S
  | 0, _ => s₀
  | k + 1, ω => step (randIterate step s₀ idx k ω) (idx k ω)

@[simp]
lemma randIterate_zero {Ω S : Type*} {N : ℕ} (step : S → Fin N → S) (s₀ : S)
    (idx : ℕ → Ω → Fin N) (ω : Ω) : randIterate step s₀ idx 0 ω = s₀ := rfl

@[simp]
lemma randIterate_succ {Ω S : Type*} {N : ℕ} (step : S → Fin N → S) (s₀ : S)
    (idx : ℕ → Ω → Fin N) (k : ℕ) (ω : Ω) :
    randIterate step s₀ idx (k + 1) ω = step (randIterate step s₀ idx k ω) (idx k ω) := rfl

lemma randIterate_eq_detIterate {Ω S : Type*} {N : ℕ} (step : S → Fin N → S) (s₀ : S)
    (idx : ℕ → Ω → Fin N) :
    ∀ k ω, randIterate step s₀ idx k ω = detIterate step s₀ k (fun m : Fin k ↦ idx m.1 ω)
  | 0, _ => rfl
  | k + 1, ω => by
      simp only [randIterate_succ, detIterate, Fin.val_castSucc, Fin.val_last]
      rw [randIterate_eq_detIterate step s₀ idx k ω]

/-- Cylinder event `{ω | ∀ m : Fin k, idx m ω = t m}`. -/
def coordCyl {Ω : Type*} {N : ℕ} (idx : ℕ → Ω → Fin N) (k : ℕ) (t : Fin k → Fin N) : Set Ω :=
  {ω | ∀ m : Fin k, idx m.1 ω = t m}

lemma measurableSet_coordCyl {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
    {idx : ℕ → Ω → Fin N} (hmeas : ∀ k, Measurable (idx k)) (k : ℕ) (t : Fin k → Fin N) :
    MeasurableSet (coordCyl idx k t) := by
  have heq : coordCyl idx k t = ⋂ m : Fin k, (idx m.1) ⁻¹' {t m} := by
    ext ω; simp [coordCyl]
  rw [heq]
  exact MeasurableSet.iInter fun m ↦ (hmeas m.1) (measurableSet_singleton _)

lemma measure_coordCyl {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
    {μ : Measure Ω} {idx : ℕ → Ω → Fin N} {prob : Fin N → ℝ}
    (hs : IsCoordSampler μ idx prob) (k : ℕ) (t : Fin k → Fin N) :
    μ (coordCyl idx k t) = ∏ m : Fin k, ENNReal.ofReal (prob (t m)) := by
  have hind := (iIndepFun_iff_measure_inter_preimage_eq_mul).mp hs.indep
  let s : Finset ℕ := Finset.range k
  let sets : ℕ → Set (Fin N) := fun i ↦ if h : i < k then {t ⟨i, h⟩} else Set.univ
  have hsets : ∀ i ∈ s, MeasurableSet (sets i) := fun i hi ↦ by
    simp only [sets, Finset.mem_range.mp hi, ↓reduceDIte]
    exact measurableSet_singleton _
  have hcyl : coordCyl idx k t = ⋂ i ∈ s, (idx i) ⁻¹' (sets i) := by
    ext ω
    simp only [coordCyl, Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_preimage, s, Finset.mem_range]
    constructor
    · intro h i hi
      simp only [sets, hi, ↓reduceDIte, Set.mem_singleton_iff]
      exact h ⟨i, hi⟩
    · intro h ⟨i, hi⟩
      have h' := h i hi
      simp only [sets, hi, ↓reduceDIte, Set.mem_singleton_iff] at h'
      exact h'
  rw [hcyl, hind s hsets]
  rw [← Fin.prod_univ_eq_prod_range (fun i ↦ μ (idx i ⁻¹' sets i)) k]
  refine Finset.prod_congr rfl fun m _ ↦ ?_
  simp only [sets, m.isLt, ↓reduceDIte]
  exact hs.law m.1 (t m)

/-- Real-valued measure of a cylinder event. -/
lemma measureReal_coordCyl {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
    {μ : Measure Ω} {idx : ℕ → Ω → Fin N} {prob : Fin N → ℝ}
    (hs : IsCoordSampler μ idx prob) (k : ℕ) (t : Fin k → Fin N) :
    μ.real (coordCyl idx k t) = ∏ m : Fin k, prob (t m) := by
  rw [Measure.real, measure_coordCyl hs k t,
    ← ENNReal.ofReal_prod_of_nonneg (fun m _ ↦ hs.prob_nonneg (t m)),
    ENNReal.toReal_ofReal (Finset.prod_nonneg fun m _ ↦ hs.prob_nonneg (t m))]

/-- Decomposition of any function of `(idx 0 ω, ..., idx (k - 1) ω)` as a finite sum of
cylinder indicators. -/
lemma fun_eq_sum_indicator_coordCyl {Ω : Type*} {N : ℕ} (idx : ℕ → Ω → Fin N) (k : ℕ)
    (F : (Fin k → Fin N) → ℝ) (ω : Ω) :
    F (fun m : Fin k ↦ idx m.1 ω) =
      ∑ t : Fin k → Fin N, (coordCyl idx k t).indicator (fun _ ↦ F t) ω := by
  let t₀ : Fin k → Fin N := fun m ↦ idx m.1 ω
  rw [Finset.sum_eq_single t₀]
  · rw [Set.indicator_of_mem (fun _ ↦ rfl)]
  · intro t _ hne
    rw [Set.indicator_of_notMem]
    intro hmem
    exact hne (funext fun m ↦ (hmem m).symm)
  · intro h; exact absurd (Finset.mem_univ t₀) h

private lemma comp_randIterate_eq_sum_indicator {Ω S : Type*} {N : ℕ}
    (step : S → Fin N → S) (s₀ : S) (idx : ℕ → Ω → Fin N) (g : S → ℝ) (k : ℕ) :
    (fun ω ↦ g (randIterate step s₀ idx k ω)) =
      fun ω ↦ ∑ t : Fin k → Fin N,
        (coordCyl idx k t).indicator (fun _ ↦ g (detIterate step s₀ k t)) ω := by
  ext ω
  rw [randIterate_eq_detIterate]
  exact fun_eq_sum_indicator_coordCyl idx k (fun t ↦ g (detIterate step s₀ k t)) ω

/-- Every observable `ω ↦ g (randIterate step s₀ idx k ω)` is strongly measurable. -/
theorem stronglyMeasurable_comp_randIterate {Ω S : Type*} [MeasurableSpace Ω] {N : ℕ}
    {idx : ℕ → Ω → Fin N} (hmeas : ∀ k, Measurable (idx k))
    (step : S → Fin N → S) (s₀ : S) (g : S → ℝ) (k : ℕ) :
    StronglyMeasurable (fun ω ↦ g (randIterate step s₀ idx k ω)) := by
  rw [comp_randIterate_eq_sum_indicator]
  have hsum := Finset.stronglyMeasurable_sum (Finset.univ : Finset (Fin k → Fin N)) fun t _ ↦
    (stronglyMeasurable_const (b := g (detIterate step s₀ k t))).indicator
      (measurableSet_coordCyl hmeas k t)
  convert hsum using 1
  ext ω
  simp only [Finset.sum_apply]

/-- Every observable `ω ↦ g (randIterate step s₀ idx k ω)` is integrable under `μ`. -/
theorem integrable_comp_randIterate {Ω S : Type*} [MeasurableSpace Ω] {N : ℕ}
    {μ : Measure Ω} {idx : ℕ → Ω → Fin N} {prob : Fin N → ℝ}
    (hs : IsCoordSampler μ idx prob)
    (step : S → Fin N → S) (s₀ : S) (g : S → ℝ) (k : ℕ) :
    Integrable (fun ω ↦ g (randIterate step s₀ idx k ω)) μ := by
  have := hs.isProb
  rw [comp_randIterate_eq_sum_indicator]
  exact integrable_finsetSum Finset.univ fun t _ ↦
    (integrable_const _).indicator (measurableSet_coordCyl hs.measurable k t)

/-- Exact finite-sum formula for `∫ ω, g (randIterate step s₀ idx k ω) ∂μ`. -/
theorem integral_comp_randIterate {Ω S : Type*} [MeasurableSpace Ω] {N : ℕ}
    {μ : Measure Ω} {idx : ℕ → Ω → Fin N} {prob : Fin N → ℝ}
    (hs : IsCoordSampler μ idx prob)
    (step : S → Fin N → S) (s₀ : S) (g : S → ℝ) (k : ℕ) :
    ∫ ω, g (randIterate step s₀ idx k ω) ∂μ =
      ∑ t : Fin k → Fin N, (∏ m : Fin k, prob (t m)) * g (detIterate step s₀ k t) := by
  have := hs.isProb
  rw [comp_randIterate_eq_sum_indicator, integral_finsetSum]
  · refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [integral_indicator_const _ (measurableSet_coordCyl hs.measurable k t), smul_eq_mul,
      measureReal_coordCyl hs k t]
  · intro t _
    exact (integrable_const _).indicator (measurableSet_coordCyl hs.measurable k t)

/-- One-step tower expectation identity:
`𝔼[g(s_{k+1})] = 𝔼[∑_j prob j * g(step s_k j)]`. -/
theorem integral_comp_randIterate_succ {Ω S : Type*} [MeasurableSpace Ω] {N : ℕ}
    {μ : Measure Ω} {idx : ℕ → Ω → Fin N} {prob : Fin N → ℝ}
    (hs : IsCoordSampler μ idx prob)
    (step : S → Fin N → S) (s₀ : S) (g : S → ℝ) (k : ℕ) :
    ∫ ω, g (randIterate step s₀ idx (k + 1) ω) ∂μ =
      ∫ ω, (∑ j : Fin N, prob j * g (step (randIterate step s₀ idx k ω) j)) ∂μ := by
  rw [integral_comp_randIterate hs step s₀ g (k + 1),
    integral_comp_randIterate hs step s₀ (fun s ↦ ∑ j : Fin N, prob j * g (step s j)) k]
  let e : (Fin (k + 1) → Fin N) ≃ (Fin k → Fin N) × Fin N :=
    { toFun := fun t ↦ (fun m ↦ t m.castSucc, t (Fin.last k))
      invFun := fun p ↦ Fin.snoc p.1 p.2
      left_inv := fun t ↦ by
        ext m
        refine Fin.lastCases ?_ (fun i ↦ ?_) m
        · simp
        · simp
      right_inv := fun ⟨t, j⟩ ↦ by
        ext m
        · simp
        · simp }
  rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [e, Equiv.coe_fn_symm_mk, detIterate, Fin.snoc_castSucc, Fin.snoc_last,
    Fin.prod_univ_castSucc]
  ring

/-- Natural filtration `ℱ_k = σ(idx 0, ..., idx (k - 1))` generated by the first `k` coordinate
draws. -/
@[instance_reducible]
def coordFiltration {Ω : Type*} {N : ℕ} (idx : ℕ → Ω → Fin N) (k : ℕ) : MeasurableSpace Ω :=
  ⨆ m : Fin k, MeasurableSpace.comap (idx m.1) inferInstance

lemma coordFiltration_le {Ω : Type*} [mΩ : MeasurableSpace Ω] {N : ℕ}
    {idx : ℕ → Ω → Fin N} (hmeas : ∀ k, Measurable (idx k)) (k : ℕ) :
    coordFiltration idx k ≤ mΩ :=
  iSup_le fun m ↦ (hmeas m.1).comap_le

lemma measurableSet_coordCyl_filtration {Ω : Type*} {N : ℕ}
    (idx : ℕ → Ω → Fin N) (k : ℕ) (t : Fin k → Fin N) :
    MeasurableSet[coordFiltration idx k] (coordCyl idx k t) := by
  have heq : coordCyl idx k t = ⋂ m : Fin k, (idx m.1) ⁻¹' {t m} := by
    ext ω; simp [coordCyl]
  rw [heq]
  refine MeasurableSet.iInter fun m ↦ ?_
  have hle : MeasurableSpace.comap (idx m.1) inferInstance ≤ coordFiltration idx k :=
    le_iSup (fun r : Fin k ↦ MeasurableSpace.comap (idx r.1) inferInstance) m
  exact hle _ ⟨{t m}, measurableSet_singleton _, rfl⟩

/-- Exact conditional expectation of `g(s_{k+1})` given the natural filtration `ℱ_k`. -/
theorem condExp_comp_randIterate_succ_filtration {Ω S : Type*} [mΩ : MeasurableSpace Ω] {N : ℕ}
    {μ : Measure Ω} {idx : ℕ → Ω → Fin N} {prob : Fin N → ℝ}
    (hs : IsCoordSampler μ idx prob)
    (step : S → Fin N → S) (s₀ : S) (g : S → ℝ) (k : ℕ) :
    μ[fun ω ↦ g (randIterate step s₀ idx (k + 1) ω) | coordFiltration idx k] =ᵐ[μ]
      fun ω ↦ ∑ j : Fin N, prob j * g (step (randIterate step s₀ idx k ω) j) := by
  have := hs.isProb
  have hle : coordFiltration idx k ≤ mΩ := coordFiltration_le hs.measurable k
  have : SigmaFinite (μ.trim hle) := isFiniteMeasure_trim hle |>.toSigmaFinite
  let rhs : Ω → ℝ := fun ω ↦ ∑ j : Fin N, prob j * g (step (randIterate step s₀ idx k ω) j)
  have hrhs_meas : StronglyMeasurable[coordFiltration idx k] rhs := by
    have heq : rhs = fun ω ↦ ∑ t : Fin k → Fin N,
        (coordCyl idx k t).indicator
          (fun _ ↦ ∑ j : Fin N, prob j * g (step (detIterate step s₀ k t) j)) ω := by
      ext ω
      simp only [rhs, randIterate_eq_detIterate]
      exact fun_eq_sum_indicator_coordCyl idx k
        (fun t ↦ ∑ j : Fin N, prob j * g (step (detIterate step s₀ k t) j)) ω
    rw [heq]
    have hsum := Finset.stronglyMeasurable_sum (Finset.univ : Finset (Fin k → Fin N)) fun t _ ↦
      (stronglyMeasurable_const
        (b := ∑ j : Fin N, prob j * g (step (detIterate step s₀ k t) j))).indicator
        (measurableSet_coordCyl_filtration idx k t)
    convert hsum using 1
    ext ω
    simp only [Finset.sum_apply]
  have hrhs_int : Integrable rhs μ :=
    integrable_comp_randIterate hs step s₀ (fun s ↦ ∑ j : Fin N, prob j * g (step s j)) k
  refine (ae_eq_condExp_of_forall_setIntegral_eq hle
    (integrable_comp_randIterate hs step s₀ g (k + 1))
    (fun _ _ _ ↦ hrhs_int.integrableOn) (fun s hs_meas _ ↦ ?_)
    hrhs_meas.aestronglyMeasurable).symm
  have hind_k : Indep (MeasurableSpace.comap (idx k) inferInstance) (coordFiltration idx k) μ := by
    have hdisj : Disjoint ({k} : Set ℕ) (Set.Iio k) := by
      simp [Set.disjoint_singleton_left]
    have h1 := ProbabilityTheory.indep_iSup_of_disjoint
      (fun i ↦ (hs.measurable i).comap_le) hs.indep hdisj
    have hleft : (⨆ i ∈ ({k} : Set ℕ), MeasurableSpace.comap (idx i) inferInstance) =
        MeasurableSpace.comap (idx k) inferInstance := by simp
    have hright : (⨆ i ∈ Set.Iio k, MeasurableSpace.comap (idx i) inferInstance) =
        coordFiltration idx k := by
      apply le_antisymm
      · refine iSup₂_le fun i hi ↦ ?_
        exact le_iSup (fun m : Fin k ↦ MeasurableSpace.comap (idx m.1) inferInstance) ⟨i, hi⟩
      · refine iSup_le fun m ↦ ?_
        exact le_iSup₂ (f := fun i (_ : i ∈ Set.Iio k) ↦
          MeasurableSpace.comap (idx i) inferInstance) m.1 m.2
    rwa [hleft, hright] at h1
  have hlhs_eq : (fun ω ↦ g (randIterate step s₀ idx (k + 1) ω)) =
      fun ω ↦ ∑ t : Fin k → Fin N, ∑ j : Fin N,
        (coordCyl idx k t ∩ (idx k) ⁻¹' {j}).indicator
          (fun _ ↦ g (step (detIterate step s₀ k t) j)) ω := by
    ext ω
    rw [randIterate_succ, randIterate_eq_detIterate]
    let t₀ : Fin k → Fin N := fun m ↦ idx m.1 ω
    let j₀ : Fin N := idx k ω
    rw [Finset.sum_eq_single t₀]
    · rw [Finset.sum_eq_single j₀]
      · rw [Set.indicator_of_mem (show ω ∈ coordCyl idx k t₀ ∩ (idx k) ⁻¹' {j₀} from
          ⟨fun _ ↦ rfl, rfl⟩)]
      · intro j _ hj
        rw [Set.indicator_of_notMem]
        intro ⟨_, h2⟩; exact hj h2.symm
      · intro h; exact absurd (Finset.mem_univ j₀) h
    · intro t _ ht
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      rw [Set.indicator_of_notMem]
      intro ⟨h1, _⟩; exact ht (funext fun m ↦ (h1 m).symm)
    · intro h; exact absurd (Finset.mem_univ t₀) h
  have hrhs_eq : rhs =
      fun ω ↦ ∑ t : Fin k → Fin N, ∑ j : Fin N,
        (coordCyl idx k t).indicator
          (fun _ ↦ prob j * g (step (detIterate step s₀ k t) j)) ω := by
    ext ω
    simp only [rhs, randIterate_eq_detIterate]
    rw [fun_eq_sum_indicator_coordCyl idx k
      (fun t ↦ ∑ j : Fin N, prob j * g (step (detIterate step s₀ k t) j)) ω]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    by_cases hmem : ω ∈ coordCyl idx k t
    · simp [Set.indicator_of_mem hmem]
    · simp [Set.indicator_of_notMem hmem]
  rw [hrhs_eq, hlhs_eq]
  rw [integral_finsetSum _ (fun t _ ↦ integrable_finsetSum _ fun j _ ↦
    ((integrable_const _).indicator (measurableSet_coordCyl hs.measurable k t)).integrableOn)]
  rw [integral_finsetSum _ (fun t _ ↦ integrable_finsetSum _ fun j _ ↦
    ((integrable_const _).indicator
      ((measurableSet_coordCyl hs.measurable k t).inter
        (hs.measurable k (measurableSet_singleton j)))).integrableOn)]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [integral_finsetSum _ (fun j _ ↦
    ((integrable_const _).indicator (measurableSet_coordCyl hs.measurable k t)).integrableOn)]
  rw [integral_finsetSum _ (fun j _ ↦
    ((integrable_const _).indicator
      ((measurableSet_coordCyl hs.measurable k t).inter
        (hs.measurable k (measurableSet_singleton j)))).integrableOn)]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hAt : MeasurableSet[coordFiltration idx k] (coordCyl idx k t ∩ s) :=
    (measurableSet_coordCyl_filtration idx k t).inter hs_meas
  have hBj : MeasurableSet[MeasurableSpace.comap (idx k) inferInstance] ((idx k) ⁻¹' {j}) :=
    ⟨{j}, measurableSet_singleton j, rfl⟩
  have hind_mul : μ ((idx k) ⁻¹' {j} ∩ (coordCyl idx k t ∩ s)) =
      μ ((idx k) ⁻¹' {j}) * μ (coordCyl idx k t ∩ s) :=
    (hind_k.indepSet_of_measurableSet hBj hAt).measure_inter_eq_mul
  have hreal_mul : μ.real ((coordCyl idx k t ∩ (idx k) ⁻¹' {j}) ∩ s) =
      prob j * μ.real (coordCyl idx k t ∩ s) := by
    have hset : (coordCyl idx k t ∩ (idx k) ⁻¹' {j}) ∩ s =
        (idx k) ⁻¹' {j} ∩ (coordCyl idx k t ∩ s) := by
      ext ω; simp only [Set.mem_inter_iff]; tauto
    rw [Measure.real, hset, hind_mul, ENNReal.toReal_mul]
    have hlaw : (μ ((idx k) ⁻¹' {j})).toReal = prob j := by
      have hpre : (idx k) ⁻¹' {j} = {ω | idx k ω = j} := rfl
      rw [hpre, hs.law k j, ENNReal.toReal_ofReal (hs.prob_nonneg j)]
    rw [hlaw]; rfl
  rw [setIntegral_indicator (measurableSet_coordCyl hs.measurable k t),
    setIntegral_indicator ((measurableSet_coordCyl hs.measurable k t).inter
      (hs.measurable k (measurableSet_singleton j))),
    setIntegral_const, setIntegral_const, smul_eq_mul, smul_eq_mul]
  have hcomm : s ∩ (coordCyl idx k t ∩ (idx k) ⁻¹' {j}) =
      (coordCyl idx k t ∩ (idx k) ⁻¹' {j}) ∩ s := Set.inter_comm _ _
  have hcomm2 : s ∩ coordCyl idx k t = coordCyl idx k t ∩ s := Set.inter_comm _ _
  rw [hcomm, hcomm2, hreal_mul]
  ring

@[instance_reducible]
private def stateSigma {Ω S : Type*} {N : ℕ} (step : S → Fin N → S) (s₀ : S)
    (idx : ℕ → Ω → Fin N) (k : ℕ) : MeasurableSpace Ω :=
  MeasurableSpace.comap (randIterate step s₀ idx k) ⊤

/-- Conditional expectation of `g(s_{k+1})` given the current iterate `s_k`. -/
theorem condExp_comp_randIterate_succ_state {Ω S : Type*} [mΩ : MeasurableSpace Ω] {N : ℕ}
    {μ : Measure Ω} {idx : ℕ → Ω → Fin N} {prob : Fin N → ℝ}
    (hs : IsCoordSampler μ idx prob)
    (step : S → Fin N → S) (s₀ : S) (g : S → ℝ) (k : ℕ) :
    μ[fun ω ↦ g (randIterate step s₀ idx (k + 1) ω) |
        MeasurableSpace.comap (randIterate step s₀ idx k) ⊤] =ᵐ[μ]
      fun ω ↦ ∑ j : Fin N, prob j * g (step (randIterate step s₀ idx k ω) j) := by
  have := hs.isProb
  change μ[fun ω ↦ g (randIterate step s₀ idx (k + 1) ω) | stateSigma step s₀ idx k] =ᵐ[μ] _
  have hmS_le_F : stateSigma step s₀ idx k ≤ coordFiltration idx k := by
    rintro _ ⟨A, _, rfl⟩
    have hpre : (randIterate step s₀ idx k) ⁻¹' A =
        ⋃ t ∈ {t : Fin k → Fin N | detIterate step s₀ k t ∈ A}, coordCyl idx k t := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_ofPred_eq, coordCyl]
      constructor
      · intro hA
        refine ⟨fun m ↦ idx m.1 ω, ?_, fun _ ↦ rfl⟩
        rwa [← randIterate_eq_detIterate]
      · rintro ⟨t, ht, hω⟩
        rw [randIterate_eq_detIterate]
        have hteq : (fun m : Fin k ↦ idx m.1 ω) = t := funext hω
        rwa [hteq]
    rw [hpre]
    exact MeasurableSet.biUnion (Set.to_countable _) fun t _ ↦
      measurableSet_coordCyl_filtration idx k t
  have hF_le : coordFiltration idx k ≤ mΩ := coordFiltration_le hs.measurable k
  have hmS_le : stateSigma step s₀ idx k ≤ mΩ := hmS_le_F.trans hF_le
  have : SigmaFinite (μ.trim hF_le) := isFiniteMeasure_trim hF_le |>.toSigmaFinite
  have : SigmaFinite (μ.trim hmS_le) := isFiniteMeasure_trim hmS_le |>.toSigmaFinite
  let rhs : Ω → ℝ := fun ω ↦ ∑ j : Fin N, prob j * g (step (randIterate step s₀ idx k ω) j)
  have hrhs_meas : StronglyMeasurable[stateSigma step s₀ idx k] rhs := by
    have hcomp : rhs = (fun s : S ↦ ∑ j : Fin N, prob j * g (step s j)) ∘
        (randIterate step s₀ idx k) := rfl
    rw [hcomp]
    have h1 : @Measurable S ℝ ⊤ _ (fun s : S ↦ ∑ j : Fin N, prob j * g (step s j)) :=
      fun _ _ ↦ trivial
    have h2 : @Measurable Ω S (stateSigma step s₀ idx k) ⊤ (randIterate step s₀ idx k) :=
      comap_measurable _
    exact (h1.comp h2).stronglyMeasurable
  calc μ[fun ω ↦ g (randIterate step s₀ idx (k + 1) ω) | stateSigma step s₀ idx k]
      =ᵐ[μ] μ[μ[fun ω ↦ g (randIterate step s₀ idx (k + 1) ω) | coordFiltration idx k] |
          stateSigma step s₀ idx k] :=
        (condExp_condExp_of_le hmS_le_F hF_le).symm
    _ =ᵐ[μ] μ[rhs | stateSigma step s₀ idx k] :=
        condExp_congr_ae (condExp_comp_randIterate_succ_filtration hs step s₀ g k)
    _ =ᵐ[μ] rhs := by
        rw [condExp_of_stronglyMeasurable hmS_le hrhs_meas
          (integrable_comp_randIterate hs step s₀ (fun s ↦ ∑ j : Fin N, prob j * g (step s j)) k)]

/-- A 2D i.i.d. array of coordinate draws `idx : ℕ → ℕ → Ω → Fin N` with independent epochs
`r : ℕ` and steps `k : ℕ`, used for restarted coordinate descent (Algorithm 3). -/
structure IsEpochCoordSampler {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
    (μ : Measure Ω) (idx : ℕ → ℕ → Ω → Fin N) (prob : Fin N → ℝ) : Prop where
  /-- `μ` is a probability measure. -/
  isProb : IsProbabilityMeasure μ
  /-- Each random coordinate draw is measurable. -/
  measurable : ∀ r k, Measurable (idx r k)
  /-- All `(r, k)` draws are mutually independent across epochs and iterations. -/
  indep : iIndepFun (fun p : ℕ × ℕ ↦ idx p.1 p.2) μ
  /-- Probabilities are nonnegative. -/
  prob_nonneg : ∀ j, 0 ≤ prob j
  /-- Probabilities sum to one. -/
  sum_prob : ∑ j : Fin N, prob j = 1
  /-- Marginal law of each coordinate draw. -/
  law : ∀ r k j, μ {ω | idx r k ω = j} = ENNReal.ofReal (prob j)

/-- Canonical existence of a 2D i.i.d. epoch coordinate sampler on `(ℕ × ℕ) → Fin N`. -/
theorem exists_epochCoordSampler {N : ℕ} {prob : Fin N → ℝ}
    (hnn : ∀ j, 0 ≤ prob j) (hsum : ∑ j : Fin N, prob j = 1) :
    ∃ (μ : Measure (ℕ × ℕ → Fin N)),
      IsEpochCoordSampler μ (fun r k ω ↦ ω (r, k)) prob := by
  have hsum_enn : ∑ j : Fin N, ENNReal.ofReal (prob j) = 1 := by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun j _ ↦ hnn j), hsum, ENNReal.ofReal_one]
  let p : PMF (Fin N) := PMF.ofFintype (fun j ↦ ENNReal.ofReal (prob j)) hsum_enn
  let ν : Measure (Fin N) := p.toMeasure
  have : IsProbabilityMeasure ν := PMF.toMeasure.isProbabilityMeasure p
  let μ : Measure (ℕ × ℕ → Fin N) := Measure.infinitePi (fun _ : ℕ × ℕ ↦ ν)
  refine ⟨μ, ⟨inferInstance, fun r k ↦ measurable_pi_apply (r, k), ?_, hnn, hsum, fun r k j ↦ ?_⟩⟩
  · simpa using (iIndepFun_infinitePi (P := fun _ : ℕ × ℕ ↦ ν) (X := fun _ ↦ id)
      (fun _ ↦ measurable_id))
  · have hmap : μ.map (fun ω : ℕ × ℕ → Fin N ↦ ω (r, k)) = ν :=
      Measure.infinitePi_map_eval (fun _ : ℕ × ℕ ↦ ν) (r, k)
    have hmeas : MeasurableSet ({j} : Set (Fin N)) := measurableSet_singleton j
    have h1 : μ {ω : ℕ × ℕ → Fin N | ω (r, k) = j} = ν {j} := by
      have hpre : (fun ω : ℕ × ℕ → Fin N ↦ ω (r, k)) ⁻¹' {j} =
          {ω : ℕ × ℕ → Fin N | ω (r, k) = j} := rfl
      rw [← hpre, ← Measure.map_apply (measurable_pi_apply (r, k)) hmeas, hmap]
    rw [h1, PMF.toMeasure_apply_singleton p j hmeas]
    simp [p]

/-- Each fixed epoch `r` of an `IsEpochCoordSampler` is a 1D `IsCoordSampler`. -/
lemma IsEpochCoordSampler.epochSampler {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
    {μ : Measure Ω} {idx : ℕ → ℕ → Ω → Fin N} {prob : Fin N → ℝ}
    (hs : IsEpochCoordSampler μ idx prob) (r : ℕ) :
    IsCoordSampler μ (idx r) prob where
  isProb := hs.isProb
  measurable := hs.measurable r
  indep := hs.indep.precomp (g := fun k : ℕ ↦ (r, k)) (fun _ _ h ↦ (Prod.mk.inj h).2)
  prob_nonneg := hs.prob_nonneg
  sum_prob := hs.sum_prob
  law := hs.law r

/-- Multi-epoch random trajectory: at epoch `r`, applies `detEpoch (K r)` to the current state
using the first `K r` draws of epoch `r`. -/
def epochIterate {Ω S : Type*} {N : ℕ} (detEpoch : ∀ K : ℕ, S → (Fin K → Fin N) → S)
    (K : ℕ → ℕ) (s₀ : S) (idx : ℕ → ℕ → Ω → Fin N) : ℕ → Ω → S
  | 0, _ => s₀
  | r + 1, ω => detEpoch (K r) (epochIterate detEpoch K s₀ idx r ω) (fun m ↦ idx r m.1 ω)

@[simp]
lemma epochIterate_zero {Ω S : Type*} {N : ℕ} (detEpoch : ∀ K : ℕ, S → (Fin K → Fin N) → S)
    (K : ℕ → ℕ) (s₀ : S) (idx : ℕ → ℕ → Ω → Fin N) (ω : Ω) :
    epochIterate detEpoch K s₀ idx 0 ω = s₀ := rfl

@[simp]
lemma epochIterate_succ {Ω S : Type*} {N : ℕ} (detEpoch : ∀ K : ℕ, S → (Fin K → Fin N) → S)
    (K : ℕ → ℕ) (s₀ : S) (idx : ℕ → ℕ → Ω → Fin N) (r : ℕ) (ω : Ω) :
    epochIterate detEpoch K s₀ idx (r + 1) ω =
      detEpoch (K r) (epochIterate detEpoch K s₀ idx r ω) (fun m ↦ idx r m.1 ω) := rfl

/-- Deterministic multi-epoch trajectory driven by tapes `T : ∀ m : Fin r, Fin (K m) → Fin N`. -/
def detEpochIterate {S : Type*} {N : ℕ} (detEpoch : ∀ K : ℕ, S → (Fin K → Fin N) → S)
    (K : ℕ → ℕ) (s₀ : S) : ∀ r : ℕ, (∀ m : Fin r, Fin (K m.1) → Fin N) → S
  | 0, _ => s₀
  | r + 1, T => detEpoch (K r)
      (detEpochIterate detEpoch K s₀ r (fun m ↦ T m.castSucc)) (T (Fin.last r))

lemma epochIterate_eq_detEpochIterate {Ω S : Type*} {N : ℕ}
    (detEpoch : ∀ K : ℕ, S → (Fin K → Fin N) → S) (K : ℕ → ℕ) (s₀ : S)
    (idx : ℕ → ℕ → Ω → Fin N) :
    ∀ r ω, epochIterate detEpoch K s₀ idx r ω =
      detEpochIterate detEpoch K s₀ r (fun m j ↦ idx m.1 j.1 ω)
  | 0, _ => rfl
  | r + 1, ω => by
      simp only [epochIterate_succ, detEpochIterate, Fin.val_castSucc, Fin.val_last]
      rw [epochIterate_eq_detEpochIterate detEpoch K s₀ idx r ω]

/-- Multi-epoch cylinder event. -/
def epochCyl {Ω : Type*} {N : ℕ} (idx : ℕ → ℕ → Ω → Fin N) (K : ℕ → ℕ) (r : ℕ)
    (T : ∀ m : Fin r, Fin (K m.1) → Fin N) : Set Ω :=
  {ω | ∀ (m : Fin r) (j : Fin (K m.1)), idx m.1 j.1 ω = T m j}

lemma measurableSet_epochCyl {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
    {idx : ℕ → ℕ → Ω → Fin N} (hmeas : ∀ r k, Measurable (idx r k)) (K : ℕ → ℕ) (r : ℕ)
    (T : ∀ m : Fin r, Fin (K m.1) → Fin N) :
    MeasurableSet (epochCyl idx K r T) := by
  have heq : epochCyl idx K r T =
      ⋂ m : Fin r, ⋂ j : Fin (K m.1), (idx m.1 j.1) ⁻¹' {T m j} := by
    ext ω; simp [epochCyl]
  rw [heq]
  exact MeasurableSet.iInter fun m ↦ MeasurableSet.iInter fun j ↦
    (hmeas m.1 j.1) (measurableSet_singleton _)

lemma measureReal_epochCyl {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
    {μ : Measure Ω} {idx : ℕ → ℕ → Ω → Fin N} {prob : Fin N → ℝ}
    (hs : IsEpochCoordSampler μ idx prob) (K : ℕ → ℕ) (r : ℕ)
    (T : ∀ m : Fin r, Fin (K m.1) → Fin N) :
    μ.real (epochCyl idx K r T) =
      ∏ m : Fin r, ∏ j : Fin (K m.1), prob (T m j) := by
  have hind := (iIndepFun_iff_measure_inter_preimage_eq_mul).mp hs.indep
  let s : Finset (ℕ × ℕ) := (Finset.univ : Finset (Fin r)).biUnion fun m ↦
    (Finset.univ : Finset (Fin (K m.1))).image fun j ↦ (m.1, j.1)
  let sets : ℕ × ℕ → Set (Fin N) := fun p ↦
    if hm : p.1 < r then
      if hj : p.2 < K p.1 then {T ⟨p.1, hm⟩ ⟨p.2, hj⟩} else Set.univ
    else Set.univ
  have hsets : ∀ p ∈ s, MeasurableSet (sets p) := fun p hp ↦ by
    simp only [s, Finset.mem_biUnion, Finset.mem_univ, Finset.mem_image, true_and] at hp
    rcases hp with ⟨m, j, rfl⟩
    simp only [sets, m.isLt, j.isLt, ↓reduceDIte]
    exact measurableSet_singleton _
  have hcyl : epochCyl idx K r T = ⋂ p ∈ s, (idx p.1 p.2) ⁻¹' (sets p) := by
    ext ω
    simp only [epochCyl, Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_preimage, s,
      Finset.mem_biUnion, Finset.mem_univ, Finset.mem_image, true_and]
    constructor
    · intro h p ⟨m, j, hp⟩
      subst hp
      simp only [sets, m.isLt, j.isLt, ↓reduceDIte, Set.mem_singleton_iff]
      exact h m j
    · intro h m j
      have h' := h (m.1, j.1) ⟨m, j, rfl⟩
      simp only [sets, m.isLt, j.isLt, ↓reduceDIte, Set.mem_singleton_iff] at h'
      exact h'
  have hmeas_eq : μ (epochCyl idx K r T) =
      ∏ m : Fin r, ∏ j : Fin (K m.1), ENNReal.ofReal (prob (T m j)) := by
    rw [hcyl, hind s hsets]
    rw [Finset.prod_biUnion]
    · refine Finset.prod_congr rfl fun m _ ↦ ?_
      rw [Finset.prod_image]
      · refine Finset.prod_congr rfl fun j _ ↦ ?_
        simp only [sets, m.isLt, j.isLt, ↓reduceDIte]
        exact hs.law m.1 j.1 (T m j)
      · intro j₁ _ j₂ _ h
        exact Fin.ext (Prod.mk.inj h).2
    · intro m₁ _ m₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro p hp₁ hp₂
      simp only [Finset.mem_image, Finset.mem_univ, true_and] at hp₁ hp₂
      rcases hp₁ with ⟨j₁, rfl⟩
      rcases hp₂ with ⟨j₂, h2⟩
      exact hne (Fin.ext (Prod.mk.inj h2).1.symm)
  rw [Measure.real, hmeas_eq]
  have hprod_nn : ∀ m : Fin r, 0 ≤ ∏ j : Fin (K m.1), prob (T m j) := fun m ↦
    Finset.prod_nonneg fun j _ ↦ hs.prob_nonneg (T m j)
  have hinner : ∀ m : Fin r,
      ∏ j : Fin (K m.1), ENNReal.ofReal (prob (T m j)) =
        ENNReal.ofReal (∏ j : Fin (K m.1), prob (T m j)) := fun m ↦
    (ENNReal.ofReal_prod_of_nonneg (fun j _ ↦ hs.prob_nonneg (T m j))).symm
  simp_rw [hinner]
  rw [← ENNReal.ofReal_prod_of_nonneg (fun m _ ↦ hprod_nn m),
    ENNReal.toReal_ofReal (Finset.prod_nonneg fun m _ ↦ hprod_nn m)]

/-- Integrability of any observable of `epochIterate`. -/
theorem integrable_comp_epochIterate {Ω S : Type*} [MeasurableSpace Ω] {N : ℕ}
    {μ : Measure Ω} {idx : ℕ → ℕ → Ω → Fin N} {prob : Fin N → ℝ}
    (hs : IsEpochCoordSampler μ idx prob)
    (detEpoch : ∀ K : ℕ, S → (Fin K → Fin N) → S) (K : ℕ → ℕ) (s₀ : S) (g : S → ℝ) (r : ℕ) :
    Integrable (fun ω ↦ g (epochIterate detEpoch K s₀ idx r ω)) μ := by
  have := hs.isProb
  have heq : (fun ω ↦ g (epochIterate detEpoch K s₀ idx r ω)) =
      fun ω ↦ ∑ T : (∀ m : Fin r, Fin (K m.1) → Fin N),
        (epochCyl idx K r T).indicator (fun _ ↦ g (detEpochIterate detEpoch K s₀ r T)) ω := by
    ext ω
    rw [epochIterate_eq_detEpochIterate]
    let T₀ : ∀ m : Fin r, Fin (K m.1) → Fin N := fun m j ↦ idx m.1 j.1 ω
    rw [Finset.sum_eq_single T₀]
    · rw [Set.indicator_of_mem (fun _ _ ↦ rfl)]
    · intro T _ hne
      rw [Set.indicator_of_notMem]
      intro hmem
      exact hne (funext fun m ↦ funext fun j ↦ (hmem m j).symm)
    · intro h; exact absurd (Finset.mem_univ T₀) h
  rw [heq]
  exact integrable_finsetSum Finset.univ fun T _ ↦
    (integrable_const _).indicator (measurableSet_epochCyl hs.measurable K r T)

/-- Finite-sum expectation formula for `epochIterate`. -/
theorem integral_comp_epochIterate {Ω S : Type*} [MeasurableSpace Ω] {N : ℕ}
    {μ : Measure Ω} {idx : ℕ → ℕ → Ω → Fin N} {prob : Fin N → ℝ}
    (hs : IsEpochCoordSampler μ idx prob)
    (detEpoch : ∀ K : ℕ, S → (Fin K → Fin N) → S) (K : ℕ → ℕ) (s₀ : S) (g : S → ℝ) (r : ℕ) :
    ∫ ω, g (epochIterate detEpoch K s₀ idx r ω) ∂μ =
      ∑ T : (∀ m : Fin r, Fin (K m.1) → Fin N),
        (∏ m : Fin r, ∏ j : Fin (K m.1), prob (T m j)) *
          g (detEpochIterate detEpoch K s₀ r T) := by
  have := hs.isProb
  have heq : (fun ω ↦ g (epochIterate detEpoch K s₀ idx r ω)) =
      fun ω ↦ ∑ T : (∀ m : Fin r, Fin (K m.1) → Fin N),
        (epochCyl idx K r T).indicator (fun _ ↦ g (detEpochIterate detEpoch K s₀ r T)) ω := by
    ext ω
    rw [epochIterate_eq_detEpochIterate]
    let T₀ : ∀ m : Fin r, Fin (K m.1) → Fin N := fun m j ↦ idx m.1 j.1 ω
    rw [Finset.sum_eq_single T₀]
    · rw [Set.indicator_of_mem (fun _ _ ↦ rfl)]
    · intro T _ hne
      rw [Set.indicator_of_notMem]
      intro hmem
      exact hne (funext fun m ↦ funext fun j ↦ (hmem m j).symm)
    · intro h; exact absurd (Finset.mem_univ T₀) h
  rw [heq, integral_finsetSum]
  · refine Finset.sum_congr rfl fun T _ ↦ ?_
    rw [integral_indicator_const _ (measurableSet_epochCyl hs.measurable K r T), smul_eq_mul,
      measureReal_epochCyl hs K r T]
  · intro T _
    exact (integrable_const _).indicator (measurableSet_epochCyl hs.measurable K r T)

/-- One-epoch tower expectation identity for restarted algorithms (Algorithm 3):
`𝔼[g(s̃_{r+1})] = 𝔼[∑_{t : Fin (K r) → Fin N} (∏_j prob (t j)) * g(detEpoch (K r) s̃_r t)]`. -/
theorem integral_comp_epochIterate_succ {Ω S : Type*} [MeasurableSpace Ω] {N : ℕ}
    {μ : Measure Ω} {idx : ℕ → ℕ → Ω → Fin N} {prob : Fin N → ℝ}
    (hs : IsEpochCoordSampler μ idx prob)
    (detEpoch : ∀ K : ℕ, S → (Fin K → Fin N) → S) (K : ℕ → ℕ) (s₀ : S) (g : S → ℝ) (r : ℕ) :
    ∫ ω, g (epochIterate detEpoch K s₀ idx (r + 1) ω) ∂μ =
      ∫ ω, (∑ t : Fin (K r) → Fin N,
        (∏ j : Fin (K r), prob (t j)) *
          g (detEpoch (K r) (epochIterate detEpoch K s₀ idx r ω) t)) ∂μ := by
  rw [integral_comp_epochIterate hs detEpoch K s₀ g (r + 1),
    integral_comp_epochIterate hs detEpoch K s₀
      (fun s ↦ ∑ t : Fin (K r) → Fin N,
        (∏ j : Fin (K r), prob (t j)) * g (detEpoch (K r) s t)) r]
  let e : (∀ m : Fin (r + 1), Fin (K m.1) → Fin N) ≃
      (∀ m : Fin r, Fin (K m.1) → Fin N) × (Fin (K r) → Fin N) :=
    { toFun := fun T ↦ (fun m ↦ T m.castSucc, T (Fin.last r))
      invFun := fun p m ↦
        Fin.lastCases (motive := fun m : Fin (r + 1) ↦ Fin (K m.1) → Fin N) p.2 p.1 m
      left_inv := fun T ↦ by
        funext m
        refine Fin.lastCases ?_ (fun i ↦ ?_) m
        · simp
        · simp
      right_inv := fun ⟨T, t⟩ ↦ by
        ext m j
        · simp
        · simp }
  rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun T _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  simp only [e, Equiv.coe_fn_symm_mk, detEpochIterate, Fin.lastCases_castSucc, Fin.lastCases_last,
    Fin.prod_univ_castSucc, Fin.val_castSucc, Fin.val_last]
  ring

end Papers.arxiv_2401_04640
