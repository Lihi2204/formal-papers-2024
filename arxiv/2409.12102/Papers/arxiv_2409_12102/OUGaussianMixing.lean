module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vivek Kaushik, "Cyclicity Analysis of the
   Ornstein-Uhlenbeck Process", arXiv:2409.12102v1, https://arxiv.org/abs/2409.12102. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
public import Papers.arxiv_2409_12102.BirkhoffAndMartingaleSLLN

import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.PiSystem
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import TauCeti.Probability.Distributions.Gaussian.Continuity
import TauCeti.Probability.Moments.Covariance

/-!
# Path-Space Strong Mixing, Shift-Ergodicity, and Birkhoff SLLN for Stationary Gaussian Processes

This module establishes the path-space ergodic bridge connecting Chapter 2, Theorem 2.4
(Birkhoff's Ergodic Theorem), Chapter 3, Theorem 3.6 (ergodicity of stationary Ornstein–Uhlenbeck
processes), and Chapter 3, Theorem 3.7 (strong law of large numbers for the OU lead process) of
Vivek Kaushik, *Cyclicity Analysis of the Ornstein-Uhlenbeck Process* (`arXiv:2409.12102v1`):

1. **Canonical continuous path-space semiflow**: defines the time-shift semiflow
   `ouPathShift s : C(ℝ≥0, Fin N → ℝ) → C(ℝ≥0, Fin N → ℝ)` (`ouPathShift s γ t = γ (s + t)`) and
   proves the semiflow identities (`ouPathShift 0 = id`, `ouPathShift (s + t) = ouPathShift s ∘
   ouPathShift t`) and joint Borel measurability `Measurable (Function.uncurry ouPathShift)`.
2. **Stationary Gaussian strong mixing and shift-ergodicity**: for any centered, covariance-
   stationary Gaussian process `X : ℝ≥0 → Ω → (Fin N → ℝ)` with continuous sample paths and
   vanishing cross-covariances as lag `h → ∞`, proves that the pushforward path law `μ = P.map φ`
   on `C(ℝ≥0, Fin N → ℝ)` is shift-invariant (`MeasurePreserving (ouPathShift s) μ μ`), strongly
   mixing (`μ (A ∩ ouPathShift h ⁻¹' B) → μ A * μ B` for all Borel sets `A, B`), and therefore an
   ergodic semiflow (`IsErgodicSemiflow ouPathShift μ`).
3. **Birkhoff empirical second-moment SLLN pullback**: pulls back the path-space Birkhoff ergodic
   theorem to `(Ω, P)` (both for everywhere-continuous and almost-surely continuous realizations),
   yielding `t⁻¹ * ∫ s in 0..t, X s.toNNReal ω i * X s.toNNReal ω j → ∫ ω', X 0 ω' i * X 0 ω' j ∂P`
   `P`-almost surely.

## Main declarations

- **Canonical path-space shift**: `ouPathShift`, `ouPathShift_def`, `ouPathShift_apply`,
  `ouPathShift_zero`, `ouPathShift_add`, `measurable_uncurry_ouPathShift`,
  `ouPathMap`, `ouPathMap_def`, `ouPathMap_apply`, `measurable_ouPathMap`.
- **Strong mixing & ergodicity**: `measurePreserving_ouPathShift_of_stationary_gaussian`,
  `strongMixing_ouPathShift_of_stationary_gaussian`,
  `isErgodicSemiflow_ouPathShift_of_stationary_gaussian`.
- **Birkhoff pullback**: `ae_tendsto_inv_mul_integral_outer_of_stationary_gaussian`,
  `ae_tendsto_inv_mul_integral_outer_of_ae_continuous_stationary_gaussian`.

## Source correspondence

Corresponds to `Chapter3/ch3-ouprocess.tex` (`arXiv:2409.12102v1`,
§3.2 Theorem 3.6 `\label{thm: OU Process Ergodicity}` and §3.3 Theorem 3.7
`\label{thm: Lead Process Law of Large Numbers Identity}`).

## Formalization notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2409_12102

open scoped BigOperators BoundedContinuousFunction ComplexConjugate ENNReal InnerProductSpace
  Matrix NNReal Topology
open Complex Filter Matrix MeasureTheory ProbabilityTheory Set Topology

/-! ### 1. Canonical Path-Space Time-Shift Semiflow -/

section PathSpaceShift

/-- Time-shift semiflow `θ_s(γ)(t) = γ(s + t)` on the canonical continuous path space
`C(ℝ≥0, Fin N → ℝ)`. -/
@[expose] def ouPathShift {N : ℕ} (s : ℝ≥0) (γ : C(ℝ≥0, Fin N → ℝ)) :
    C(ℝ≥0, Fin N → ℝ) where
  toFun t := γ (s + t)
  continuous_toFun := γ.continuous.comp (continuous_const.add continuous_id)

/-- Definitional unfolding of `ouPathShift`. -/
theorem ouPathShift_def {N : ℕ} (s : ℝ≥0) (γ : C(ℝ≥0, Fin N → ℝ)) :
    ouPathShift s γ =
      ⟨fun t ↦ γ (s + t), γ.continuous.comp (continuous_const.add continuous_id)⟩ := rfl

/-- Pointwise evaluation of `ouPathShift`. -/
@[simp, grind =]
theorem ouPathShift_apply {N : ℕ} (s : ℝ≥0) (γ : C(ℝ≥0, Fin N → ℝ)) (t : ℝ≥0) :
    ouPathShift s γ t = γ (s + t) := rfl

/-- Zero time-shift is the identity on `C(ℝ≥0, Fin N → ℝ)`. -/
@[simp]
theorem ouPathShift_zero {N : ℕ} : ouPathShift (N := N) 0 = id := by
  ext γ t
  simp

/-- Additive semigroup law `ouPathShift (s + t) = ouPathShift s ∘ ouPathShift t`. -/
theorem ouPathShift_add {N : ℕ} (s t : ℝ≥0) :
    ouPathShift (N := N) (s + t) = ouPathShift s ∘ ouPathShift t := by
  ext γ u i
  simp only [Function.comp_apply, ouPathShift_apply, add_assoc, add_left_comm]

/-- Joint Borel measurability of `(s, γ) ↦ ouPathShift s γ`. -/
theorem measurable_uncurry_ouPathShift {N : ℕ} :
    Measurable (Function.uncurry (ouPathShift (N := N))) := by
  rw [ContinuousMap.measurable_iff_eval]
  intro t
  have hcont : Continuous fun p : ℝ≥0 × C(ℝ≥0, Fin N → ℝ) ↦ p.2 (p.1 + t) :=
    continuous_eval.comp (continuous_snd.prodMk (continuous_fst.add continuous_const))
  exact hcont.measurable

/-- Canonical path-space realization `ω ↦ (t ↦ X t ω)` into `C(ℝ≥0, Fin N → ℝ)` for a
continuous-path process `X : ℝ≥0 → Ω → (Fin N → ℝ)`. -/
@[expose] def ouPathMap {Ω : Type*} {N : ℕ} (X : ℝ≥0 → Ω → (Fin N → ℝ))
    (hX_cont : ∀ ω, Continuous (fun t ↦ X t ω)) (ω : Ω) : C(ℝ≥0, Fin N → ℝ) where
  toFun t := X t ω
  continuous_toFun := hX_cont ω

/-- Definitional unfolding of `ouPathMap`. -/
theorem ouPathMap_def {Ω : Type*} {N : ℕ} (X : ℝ≥0 → Ω → (Fin N → ℝ))
    (hX_cont : ∀ ω, Continuous (fun t ↦ X t ω)) (ω : Ω) :
    ouPathMap X hX_cont ω = ⟨fun t ↦ X t ω, hX_cont ω⟩ := rfl

/-- Pointwise evaluation of `ouPathMap`. -/
@[simp, grind =]
theorem ouPathMap_apply {Ω : Type*} {N : ℕ} (X : ℝ≥0 → Ω → (Fin N → ℝ))
    (hX_cont : ∀ ω, Continuous (fun t ↦ X t ω)) (ω : Ω) (t : ℝ≥0) :
    ouPathMap X hX_cont ω t = X t ω := rfl

/-- Borel measurability of `ouPathMap` whenever every marginal `X t` is measurable. -/
theorem measurable_ouPathMap {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
    {X : ℝ≥0 → Ω → (Fin N → ℝ)} (hX_meas : ∀ t : ℝ≥0, Measurable (X t))
    (hX_cont : ∀ ω, Continuous (fun t ↦ X t ω)) :
    Measurable (ouPathMap X hX_cont) := by
  rw [ContinuousMap.measurable_iff_eval]
  exact hX_meas

end PathSpaceShift

/-! ### 2. Finite-Dimensional Gaussian Laws and Asymptotic Covariance Decoupling -/

section GaussianCylinderMixing

private def finsetEval {N : ℕ} (I : Finset ℝ≥0) (γ : C(ℝ≥0, Fin N → ℝ)) :
    I → Fin N → ℝ :=
  fun i ↦ γ i.1

private lemma continuous_finsetEval {N : ℕ} (I : Finset ℝ≥0) :
    Continuous (finsetEval (N := N) I) :=
  continuous_pi fun _ ↦ continuous_eval.comp (continuous_id.prodMk continuous_const)

private lemma measurable_finsetEval {N : ℕ} (I : Finset ℝ≥0) :
    Measurable (finsetEval (N := N) I) :=
  (continuous_finsetEval I).measurable

private def pathCylinders (N : ℕ) : Set (Set C(ℝ≥0, Fin N → ℝ)) :=
  {E | ∃ (I : Finset ℝ≥0) (S : Set (I → Fin N → ℝ)),
    MeasurableSet S ∧ E = (finsetEval I) ⁻¹' S}

private lemma empty_mem_pathCylinders (N : ℕ) : (∅ : Set C(ℝ≥0, Fin N → ℝ)) ∈ pathCylinders N :=
  ⟨∅, ∅, MeasurableSet.empty, rfl⟩

private lemma compl_mem_pathCylinders {N : ℕ} {E : Set C(ℝ≥0, Fin N → ℝ)}
    (hE : E ∈ pathCylinders N) : Eᶜ ∈ pathCylinders N := by
  obtain ⟨I, S, hS, rfl⟩ := hE
  exact ⟨I, Sᶜ, hS.compl, rfl⟩

private lemma isPiSystem_pathCylinders (N : ℕ) : IsPiSystem (pathCylinders N) := by
  rintro E₁ ⟨I₁, S₁, hS₁, rfl⟩ E₂ ⟨I₂, S₂, hS₂, rfl⟩ _
  classical
  let I := I₁ ∪ I₂
  let r₁ : (I → Fin N → ℝ) → (I₁ → Fin N → ℝ) :=
    fun y i ↦ y ⟨i.1, Finset.mem_union_left _ i.2⟩
  let r₂ : (I → Fin N → ℝ) → (I₂ → Fin N → ℝ) :=
    fun y i ↦ y ⟨i.1, Finset.mem_union_right _ i.2⟩
  have hr₁ : Measurable r₁ := Measurable.of_eval fun _ ↦ measurable_pi_apply _
  have hr₂ : Measurable r₂ := Measurable.of_eval fun _ ↦ measurable_pi_apply _
  refine ⟨I, (r₁ ⁻¹' S₁) ∩ (r₂ ⁻¹' S₂), (hS₁.preimage hr₁).inter (hS₂.preimage hr₂), ?_⟩
  ext γ; rfl

private lemma union_mem_pathCylinders {N : ℕ} {E₁ E₂ : Set C(ℝ≥0, Fin N → ℝ)}
    (hE₁ : E₁ ∈ pathCylinders N) (hE₂ : E₂ ∈ pathCylinders N) :
    E₁ ∪ E₂ ∈ pathCylinders N := by
  rw [← compl_compl (E₁ ∪ E₂), Set.compl_union]
  by_cases hne : (E₁ᶜ ∩ E₂ᶜ).Nonempty
  · exact compl_mem_pathCylinders
      (isPiSystem_pathCylinders N E₁ᶜ (compl_mem_pathCylinders hE₁)
        E₂ᶜ (compl_mem_pathCylinders hE₂) hne)
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, compl_empty]
    have huniv : (Set.univ : Set C(ℝ≥0, Fin N → ℝ)) = (∅ : Set C(ℝ≥0, Fin N → ℝ))ᶜ :=
      compl_empty.symm
    rw [huniv]
    exact compl_mem_pathCylinders (empty_mem_pathCylinders N)

private lemma biUnion_finset_mem_pathCylinders {N : ℕ} (K : Finset ℕ)
    (E : ℕ → Set C(ℝ≥0, Fin N → ℝ)) (hE : ∀ k ∈ K, E k ∈ pathCylinders N) :
    (⋃ k ∈ K, E k) ∈ pathCylinders N := by
  classical
  induction K using Finset.induction_on with
  | empty => simpa using empty_mem_pathCylinders N
  | insert a s ha ih =>
    rw [Finset.set_biUnion_insert]
    exact union_mem_pathCylinders (hE a (Finset.mem_insert_self a s))
      (ih fun k hk ↦ hE k (Finset.mem_insert_of_mem hk))

private lemma measurableSpace_continuousMap_eq_generateFrom_pathCylinders (N : ℕ) :
    (inferInstance : MeasurableSpace C(ℝ≥0, Fin N → ℝ)) =
      MeasurableSpace.generateFrom (pathCylinders N) := by
  refine le_antisymm ?_ ?_
  · rw [ContinuousMap.measurableSpace_eq_iSup_comap_eval]
    refine iSup_le fun t E hE ↦ ?_
    rw [MeasurableSpace.measurableSet_comap] at hE
    obtain ⟨U, hU, hEq⟩ := hE
    subst hEq
    exact MeasurableSpace.measurableSet_generateFrom
      ⟨{t}, {y | y ⟨t, Finset.mem_singleton_self t⟩ ∈ U},
        hU.preimage (measurable_pi_apply _), rfl⟩
  · refine MeasurableSpace.generateFrom_le ?_
    rintro _ ⟨I, S, hS, rfl⟩
    exact hS.preimage (measurable_finsetEval I)

private def coordToEuclid (ι : Type*) [Fintype ι] {N : ℕ} :
    (ι → Fin N → ℝ) ≃L[ℝ] EuclideanSpace ℝ (ι × Fin N) where
  toFun x := WithLp.toLp 2 fun q : ι × Fin N ↦ x q.1 q.2
  invFun z i k := z.ofLp (i, k)
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  continuous_toFun :=
    (WithLp.linearEquiv 2 ℝ (ι × Fin N → ℝ)).symm.toContinuousLinearEquiv.continuous.comp
      (continuous_pi fun q ↦ (continuous_apply q.2).comp (continuous_apply q.1))
  continuous_invFun := continuous_pi fun i ↦ continuous_pi fun k ↦
    (continuous_apply (i, k)).comp
      (WithLp.linearEquiv 2 ℝ (ι × Fin N → ℝ)).toContinuousLinearEquiv.continuous

private def splitCoordToEuclid {I J : Type*} [Fintype I] [Fintype J] {N : ℕ} :
    ((I → Fin N → ℝ) × (J → Fin N → ℝ)) ≃L[ℝ]
      EuclideanSpace ℝ ((I × Fin N) ⊕ (J × Fin N)) where
  toFun p := WithLp.toLp 2
    (Sum.elim (fun q : I × Fin N ↦ p.1 q.1 q.2) (fun q : J × Fin N ↦ p.2 q.1 q.2))
  invFun z := (fun i k ↦ z.ofLp (Sum.inl (i, k)), fun j k ↦ z.ofLp (Sum.inr (j, k)))
  left_inv p := by ext <;> rfl
  right_inv z := by ext α; rcases α with ⟨i, k⟩ | ⟨j, k⟩ <;> rfl
  map_add' p₁ p₂ := by ext α; rcases α with ⟨i, k⟩ | ⟨j, k⟩ <;> rfl
  map_smul' c p := by ext α; rcases α with ⟨i, k⟩ | ⟨j, k⟩ <;> rfl
  continuous_toFun :=
    (WithLp.linearEquiv 2 ℝ
      ((I × Fin N) ⊕ (J × Fin N) → ℝ)).symm.toContinuousLinearEquiv.continuous.comp
      (continuous_pi fun α ↦ by
        rcases α with ⟨i, k⟩ | ⟨j, k⟩
        · exact (continuous_apply k).comp ((continuous_apply i).comp continuous_fst)
        · exact (continuous_apply k).comp ((continuous_apply j).comp continuous_snd))
  continuous_invFun :=
    (continuous_pi fun i ↦ continuous_pi fun k ↦
      (continuous_apply (Sum.inl (i, k))).comp
        (WithLp.linearEquiv 2 ℝ _).toContinuousLinearEquiv.continuous).prodMk
    (continuous_pi fun j ↦ continuous_pi fun k ↦
      (continuous_apply (Sum.inr (j, k))).comp
        (WithLp.linearEquiv 2 ℝ _).toContinuousLinearEquiv.continuous)

private lemma inner_coordToEuclid {ι : Type*} [Fintype ι] {N : ℕ}
    (ξ : EuclideanSpace ℝ (ι × Fin N)) (x : ι → Fin N → ℝ) :
    inner ℝ ξ (coordToEuclid ι x) = ∑ i : ι, ∑ k : Fin N, ξ.ofLp (i, k) * x i k := by
  rw [PiLp.inner_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
  change inner ℝ (ξ.ofLp (i, k)) (x i k) = ξ.ofLp (i, k) * x i k
  simp [mul_comm]

private lemma integrable_finset_sum_apply {Ω κ : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} (s : Finset κ) (f : κ → Ω → ℝ)
    (hf : ∀ i ∈ s, Integrable (f i) P) :
    Integrable (fun ω ↦ ∑ i ∈ s, f i ω) P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    have heq : (fun ω ↦ ∑ i ∈ insert a t, f i ω) = fun ω ↦ f a ω + ∑ i ∈ t, f i ω := by
      ext ω; simp [Finset.sum_insert ha]
    rw [heq]
    exact (hf a (Finset.mem_insert_self a t)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum_apply {Ω κ : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} (s : Finset κ) (f : κ → Ω → ℝ)
    (hf : ∀ i ∈ s, Integrable (f i) P) :
    ∫ ω, (∑ i ∈ s, f i ω) ∂P = ∑ i ∈ s, ∫ ω, f i ω ∂P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    simp only [Finset.sum_insert ha]
    rw [integral_add (hf a (Finset.mem_insert_self a t))
      (integrable_finset_sum_apply t f fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma integrable_fintype_sum_double {Ω α β : Type*} [MeasurableSpace Ω]
    [Fintype α] [Fintype β] {P : Measure Ω} (f : α → β → Ω → ℝ)
    (hf : ∀ a b, Integrable (f a b) P) :
    Integrable (fun ω ↦ ∑ a : α, ∑ b : β, f a b ω) P :=
  integrable_finset_sum_apply _ _ fun a _ ↦ integrable_finset_sum_apply _ _ fun b _ ↦ hf a b

private lemma integral_fintype_sum_double {Ω α β : Type*} [MeasurableSpace Ω]
    [Fintype α] [Fintype β] {P : Measure Ω} (f : α → β → Ω → ℝ)
    (hf : ∀ a b, Integrable (f a b) P) :
    ∫ ω, (∑ a : α, ∑ b : β, f a b ω) ∂P = ∑ a : α, ∑ b : β, ∫ ω, f a b ω ∂P := by
  rw [integral_finset_sum_apply _ _ fun a _ ↦
    integrable_finset_sum_apply _ _ fun b _ ↦ hf a b]
  exact Finset.sum_congr rfl fun a _ ↦ integral_finset_sum_apply _ _ fun b _ ↦ hf a b

private lemma memLp_two_finset_sum_apply {Ω κ : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} (s : Finset κ) (f : κ → Ω → ℝ)
    (hf : ∀ i ∈ s, MemLp (f i) 2 P) :
    MemLp (fun ω ↦ ∑ i ∈ s, f i ω) 2 P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    have heq : (fun ω ↦ ∑ i ∈ insert a t, f i ω) = fun ω ↦ f a ω + ∑ i ∈ t, f i ω := by
      ext ω; simp [Finset.sum_insert ha]
    rw [heq]
    exact (hf a (Finset.mem_insert_self a t)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma hasGaussianLaw_eval_sum {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
    {X : ℝ≥0 → Ω → (Fin N → ℝ)} {P : Measure Ω} (hX_gauss : IsGaussianProcess X P)
    {ι : Type*} [Finite ι] (τ : ι → ℝ≥0) :
    HasGaussianLaw (fun ω (i : ι) ↦ X (τ i) ω) P := by
  classical
  have := Fintype.ofFinite ι
  let I : Finset ℝ≥0 := Finset.univ.image τ
  let L : (I → Fin N → ℝ) →L[ℝ] (ι → Fin N → ℝ) :=
    { toFun := fun f i ↦ f ⟨τ i, Finset.mem_image_of_mem τ (Finset.mem_univ i)⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      cont := continuous_pi fun i ↦ continuous_apply _ }
  exact (hX_gauss.hasGaussianLaw I).map_fun L

private lemma integral_linear_comb_zero {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
    {X : ℝ≥0 → Ω → (Fin N → ℝ)} {P : Measure Ω}
    (hX_gauss : IsGaussianProcess X P) (hX_mean : ∀ t i, ∫ ω, X t ω i ∂P = 0)
    {ι : Type*} [Fintype ι] (τ : ι → ℝ≥0) (c : ι → Fin N → ℝ) :
    ∫ ω, (∑ i : ι, ∑ k : Fin N, c i k * X (τ i) ω k) ∂P = 0 := by
  have hint (i : ι) (k : Fin N) : Integrable (fun ω ↦ c i k * X (τ i) ω k) P :=
    (((hX_gauss.hasGaussianLaw_eval (τ i)).map_fun
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ ℝ) k)).integrable).const_mul _
  rw [integral_fintype_sum_double _ hint]
  exact Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun k _ ↦ by
    rw [integral_const_mul, hX_mean (τ i) k, mul_zero]

private lemma variance_linear_comb_eq {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
    {X : ℝ≥0 → Ω → (Fin N → ℝ)} {P : Measure Ω} [IsProbabilityMeasure P]
    (hX_gauss : IsGaussianProcess X P) (hX_mean : ∀ t i, ∫ ω, X t ω i ∂P = 0)
    {ι : Type*} [Fintype ι] (τ : ι → ℝ≥0) (c : ι → Fin N → ℝ) :
    Var[fun ω ↦ ∑ i : ι, ∑ k : Fin N, c i k * X (τ i) ω k; P] =
      ∑ i : ι, ∑ k : Fin N, ∑ j : ι, ∑ l : Fin N,
        c i k * c j l * cov[fun ω ↦ X (τ i) ω k, fun ω ↦ X (τ j) ω l; P] := by
  let Z : Ω → ℝ := fun ω ↦ ∑ i : ι, ∑ k : Fin N, c i k * X (τ i) ω k
  have hcoord_mem (t : ℝ≥0) (k : Fin N) : MemLp (fun ω ↦ X t ω k) 2 P :=
    ((hX_gauss.hasGaussianLaw_eval t).map_fun
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ ℝ) k)).memLp_two
  have hZ_mem : MemLp Z 2 P :=
    memLp_two_finset_sum_apply _ _ fun i _ ↦
      memLp_two_finset_sum_apply _ _ fun k _ ↦ (hcoord_mem (τ i) k).const_mul _
  rw [variance_eq_integral hZ_mem.aemeasurable]
  have hZ_mean : ∫ ω, Z ω ∂P = 0 := integral_linear_comb_zero hX_gauss hX_mean τ c
  rw [hZ_mean]
  simp only [sub_zero, sq]
  have hexp (ω : Ω) : Z ω * Z ω =
      ∑ i : ι, ∑ k : Fin N, ∑ j : ι, ∑ l : Fin N,
        c i k * c j l * (X (τ i) ω k * X (τ j) ω l) := by
    simp only [Z, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦
      Finset.sum_congr rfl fun l _ ↦ by ring
  simp_rw [hexp]
  have hint_term (i : ι) (k : Fin N) (j : ι) (l : Fin N) :
      Integrable (fun ω ↦ c i k * c j l * (X (τ i) ω k * X (τ j) ω l)) P :=
    ((hcoord_mem (τ i) k).integrable_mul (hcoord_mem (τ j) l)).const_mul _
  rw [integral_fintype_sum_double _ fun i k ↦ integrable_fintype_sum_double _ (hint_term i k)]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
  rw [integral_fintype_sum_double _ (hint_term i k)]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
  rw [integral_const_mul, covariance_eq_sub (hcoord_mem (τ i) k) (hcoord_mem (τ j) l)]
  simp [hX_mean (τ i) k, hX_mean (τ j) l]

/-- **Shift invariance on path space**: for a centered, covariance-stationary continuous-path
Gaussian process `X` on `(Ω, P)`, every time shift `ouPathShift s` preserves the path law
`μ = P.map (ouPathMap X hX_cont)`. -/
theorem measurePreserving_ouPathShift_of_stationary_gaussian
    {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
    {X : ℝ≥0 → Ω → (Fin N → ℝ)} {P : Measure Ω}
    (hX_meas : ∀ t : ℝ≥0, Measurable (X t))
    (hX_cont : ∀ ω, Continuous (fun t ↦ X t ω))
    (hX_gauss : IsGaussianProcess X P)
    (hX_mean : ∀ t i, ∫ ω, X t ω i ∂P = 0)
    (hX_stat : ∀ s t h i j,
      cov[fun ω ↦ X (s + h) ω i, fun ω ↦ X (t + h) ω j; P] =
        cov[fun ω ↦ X s ω i, fun ω ↦ X t ω j; P])
    (s : ℝ≥0) :
    MeasurePreserving (ouPathShift s)
      (P.map (ouPathMap X hX_cont)) (P.map (ouPathMap X hX_cont)) := by
  have : IsProbabilityMeasure P := hX_gauss.isProbabilityMeasure
  let φ := ouPathMap X hX_cont
  have hφ : Measurable φ := measurable_ouPathMap hX_meas hX_cont
  have hs_meas : Measurable (ouPathShift (N := N) s) :=
    measurable_uncurry_ouPathShift.comp (measurable_const.prodMk measurable_id)
  refine ⟨hs_meas, ?_⟩
  rw [Measure.map_map hs_meas hφ]
  have : IsFiniteMeasure (P.map (ouPathShift s ∘ φ)) := inferInstance
  have : IsFiniteMeasure (P.map φ) := inferInstance
  refine MeasureTheory.ext_of_generate_finite (pathCylinders N)
    (measurableSpace_continuousMap_eq_generateFrom_pathCylinders N)
    (isPiSystem_pathCylinders N) ?_ ?_
  · rintro _ ⟨I, S, hS, rfl⟩
    rw [Measure.map_apply (hs_meas.comp hφ) (hS.preimage (measurable_finsetEval I)),
      Measure.map_apply hφ (hS.preimage (measurable_finsetEval I)),
      ← Set.preimage_comp, ← Set.preimage_comp]
    let Y₁ : Ω → (I → Fin N → ℝ) := fun ω (i : I) ↦ X (s + i.1) ω
    let Y₂ : Ω → (I → Fin N → ℝ) := fun ω (i : I) ↦ X i.1 ω
    have hY₁ : HasGaussianLaw Y₁ P := hasGaussianLaw_eval_sum hX_gauss (fun i : I ↦ s + i.1)
    have hY₂ : HasGaussianLaw Y₂ P := hasGaussianLaw_eval_sum hX_gauss (fun i : I ↦ i.1)
    have hlaw : P.map Y₁ = P.map Y₂ := by
      refine Measure.ext_of_charFunDual (funext fun L ↦ ?_)
      rw [hY₁.charFunDual_map_eq L, hY₂.charFunDual_map_eq L]
      let c : I → Fin N → ℝ := fun i k ↦ L (Pi.single i (Pi.single k 1))
      have hL_expand (y : I → Fin N → ℝ) : L y = ∑ i : I, ∑ k : Fin N, c i k * y i k := by
        have hy : y = ∑ i : I, ∑ k : Fin N, y i k • Pi.single i (Pi.single k (1 : ℝ)) := by
          ext j l
          rw [Finset.sum_apply, Finset.sum_apply,
            Finset.sum_eq_single j
              (fun i _ hi ↦ by
                rw [Finset.sum_apply]
                simp [Pi.single_eq_of_ne hi.symm])
              (fun h ↦ absurd (Finset.mem_univ j) h),
            Finset.sum_apply]
          simp [Pi.single_apply]
        conv_lhs => rw [hy]
        simp [map_sum, map_smul, c, mul_comm]
      have hcomp1 : (L ∘ Y₁) = fun ω ↦ ∑ i : I, ∑ k : Fin N, c i k * X (s + i.1) ω k :=
        funext fun ω ↦ hL_expand (Y₁ ω)
      have hcomp2 : (L ∘ Y₂) = fun ω ↦ ∑ i : I, ∑ k : Fin N, c i k * X i.1 ω k :=
        funext fun ω ↦ hL_expand (Y₂ ω)
      rw [hcomp1, hcomp2, integral_linear_comb_zero hX_gauss hX_mean _ c,
        integral_linear_comb_zero hX_gauss hX_mean _ c,
        variance_linear_comb_eq hX_gauss hX_mean _ c,
        variance_linear_comb_eq hX_gauss hX_mean _ c]
      refine congrArg
        (fun x : ℝ ↦ Complex.exp (Complex.ofReal 0 * Complex.I - Complex.ofReal x / 2)) ?_
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦
        Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
      congr 1
      simpa only [add_comm s] using hX_stat i.1 j.1 s k l
    have hY₁_meas : Measurable Y₁ := Measurable.of_eval fun i ↦ hX_meas (s + i.1)
    have hY₂_meas : Measurable Y₂ := Measurable.of_eval fun i ↦ hX_meas i.1
    change P (Y₁ ⁻¹' S) = P (Y₂ ⁻¹' S)
    rw [← Measure.map_apply hY₁_meas hS, ← Measure.map_apply hY₂_meas hS, hlaw]
  · rw [Measure.map_apply (hs_meas.comp hφ) MeasurableSet.univ,
      Measure.map_apply hφ MeasurableSet.univ]
    simp

private lemma strongMixing_cylinder_functions {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
    {X : ℝ≥0 → Ω → (Fin N → ℝ)} {P : Measure Ω}
    (hX_meas : ∀ t : ℝ≥0, Measurable (X t))
    (hX_cont : ∀ ω, Continuous (fun t ↦ X t ω))
    (hX_gauss : IsGaussianProcess X P)
    (hX_mean : ∀ t i, ∫ ω, X t ω i ∂P = 0)
    (hX_stat : ∀ s t h i j,
      cov[fun ω ↦ X (s + h) ω i, fun ω ↦ X (t + h) ω j; P] =
        cov[fun ω ↦ X s ω i, fun ω ↦ X t ω j; P])
    (hX_decay : ∀ s t i j,
      Tendsto (fun h : ℝ≥0 ↦ cov[fun ω ↦ X s ω i, fun ω ↦ X (t + h) ω j; P]) atTop (𝓝 0))
    (I J : Finset ℝ≥0) (f : (I → Fin N → ℝ) →ᵇ ℝ) (g : (J → Fin N → ℝ) →ᵇ ℝ) :
    Tendsto
      (fun h : ℝ≥0 ↦
        ∫ γ, f (finsetEval I γ) * g (finsetEval J (ouPathShift h γ))
          ∂(P.map (ouPathMap X hX_cont)))
      atTop
      (𝓝 ((∫ γ, f (finsetEval I γ) ∂(P.map (ouPathMap X hX_cont))) *
        (∫ γ, g (finsetEval J γ) ∂(P.map (ouPathMap X hX_cont))))) := by
  have : IsProbabilityMeasure P := hX_gauss.isProbabilityMeasure
  let φ := ouPathMap X hX_cont
  have hφ : Measurable φ := measurable_ouPathMap hX_meas hX_cont
  let ι := (I × Fin N) ⊕ (J × Fin N)
  let Z : ℝ≥0 → Ω → EuclideanSpace ℝ ι := fun h ω ↦
    splitCoordToEuclid ((fun i : I ↦ X i.1 ω), (fun j : J ↦ X (h + j.1) ω))
  have hZ_gauss (h : ℝ≥0) : HasGaussianLaw (Z h) P := by
    let τ : ι → ℝ≥0 := fun α ↦ match α with
      | Sum.inl p => p.1.1
      | Sum.inr q => h + q.1.1
    let L : (ι → Fin N → ℝ) →L[ℝ] EuclideanSpace ℝ ι :=
      { toFun := fun y ↦ WithLp.toLp 2 fun α : ι ↦ match α with
          | Sum.inl p => y (Sum.inl p) p.2
          | Sum.inr q => y (Sum.inr q) q.2
        map_add' := fun _ _ ↦ by ext α; rcases α with ⟨i, k⟩ | ⟨j, k⟩ <;> rfl
        map_smul' := fun _ _ ↦ by ext α; rcases α with ⟨i, k⟩ | ⟨j, k⟩ <;> rfl
        cont :=
          (WithLp.linearEquiv 2 ℝ (ι → ℝ)).symm.toContinuousLinearEquiv.continuous.comp
            (continuous_pi fun α ↦ by
              rcases α with ⟨i, k⟩ | ⟨j, k⟩ <;>
                exact (continuous_apply _).comp (continuous_apply _)) }
    have hZY : Z h = L ∘ (fun ω (α : ι) ↦ X (τ α) ω) := by
      ext ω α; rcases α with ⟨i, k⟩ | ⟨j, k⟩ <;> rfl
    rw [hZY]
    exact (hasGaussianLaw_eval_sum hX_gauss τ).map L
  let C : ℝ≥0 → Matrix ι ι ℝ := fun h ↦ Matrix.of fun α β ↦ match α, β with
    | Sum.inl p, Sum.inl p' => cov[fun ω ↦ X p.1.1 ω p.2, fun ω ↦ X p'.1.1 ω p'.2; P]
    | Sum.inl p, Sum.inr q' => cov[fun ω ↦ X p.1.1 ω p.2, fun ω ↦ X (h + q'.1.1) ω q'.2; P]
    | Sum.inr q, Sum.inl p' => cov[fun ω ↦ X (h + q.1.1) ω q.2, fun ω ↦ X p'.1.1 ω p'.2; P]
    | Sum.inr q, Sum.inr q' => cov[fun ω ↦ X q.1.1 ω q.2, fun ω ↦ X q'.1.1 ω q'.2; P]
  let C_inf : Matrix ι ι ℝ := Matrix.of fun α β ↦ match α, β with
    | Sum.inl p, Sum.inl p' => cov[fun ω ↦ X p.1.1 ω p.2, fun ω ↦ X p'.1.1 ω p'.2; P]
    | Sum.inl _, Sum.inr _ => 0
    | Sum.inr _, Sum.inl _ => 0
    | Sum.inr q, Sum.inr q' => cov[fun ω ↦ X q.1.1 ω q.2, fun ω ↦ X q'.1.1 ω q'.2; P]
  have hC_symm (h : ℝ≥0) : (C h).IsSymm := by
    ext α β
    rcases α with ⟨i, k⟩ | ⟨j, k⟩ <;> rcases β with ⟨i', k'⟩ | ⟨j', k'⟩ <;>
      simp [C, covariance_comm]
  have hC_inf_symm : C_inf.IsSymm := by
    ext α β
    rcases α with ⟨i, k⟩ | ⟨j, k⟩ <;> rcases β with ⟨i', k'⟩ | ⟨j', k'⟩ <;>
      simp [C_inf, covariance_comm]
  have hC_entry (h : ℝ≥0) (α β : ι) :
      C h α β = cov[fun ω ↦ (Z h ω).ofLp α, fun ω ↦ (Z h ω).ofLp β; P] := by
    rcases α with ⟨i, k⟩ | ⟨j, k⟩ <;> rcases β with ⟨i', k'⟩ | ⟨j', k'⟩ <;>
      simp only [C, Matrix.of_apply]
    · rfl
    · rfl
    · rfl
    · change cov[fun ω ↦ X j.1 ω k, fun ω ↦ X j'.1 ω k'; P] =
        cov[fun ω ↦ X (h + j.1) ω k, fun ω ↦ X (h + j'.1) ω k'; P]
      rw [add_comm h j.1, add_comm h j'.1]
      exact (hX_stat j.1 j'.1 h k k').symm
  have hZ_coord_mem (h : ℝ≥0) (α : ι) : MemLp (fun ω ↦ (Z h ω).ofLp α) 2 P := by
    rcases α with ⟨i, k⟩ | ⟨j, k⟩
    · exact ((hX_gauss.hasGaussianLaw_eval i.1).map_fun
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ ℝ) k)).memLp_two
    · exact ((hX_gauss.hasGaussianLaw_eval (h + j.1)).map_fun
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ ℝ) k)).memLp_two
  have hZ_coord_mean (h : ℝ≥0) (α : ι) : ∫ ω, (Z h ω).ofLp α ∂P = 0 := by
    rcases α with ⟨i, k⟩ | ⟨j, k⟩
    · exact hX_mean i.1 k
    · exact hX_mean (h + j.1) k
  have hC_psd (h : ℝ≥0) : (C h).PosSemidef := by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨by simpa [Matrix.IsHermitian] using (hC_symm h).eq, fun v ↦ ?_⟩
    rw [star_trivial]
    have hquad : v ⬝ᵥ (C h *ᵥ v) = ∫ ω, (∑ α : ι, v α * (Z h ω).ofLp α) ^ 2 ∂P := by
      simp only [dotProduct, Matrix.mulVec, sq]
      simp_rw [Finset.sum_mul_sum]
      simp only [Finset.mul_sum]
      have hint (α β : ι) :
          Integrable (fun ω ↦ v α * (Z h ω).ofLp α * (v β * (Z h ω).ofLp β)) P := by
        refine (((hZ_coord_mem h α).integrable_mul (hZ_coord_mem h β)).const_mul
          (v α * v β)).congr (Eventually.of_forall fun ω ↦ ?_)
        dsimp only [Pi.mul_apply]; ring
      rw [integral_fintype_sum_double _ hint]
      refine Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun β _ ↦ ?_
      have hterm : (fun ω ↦ v α * (Z h ω).ofLp α * (v β * (Z h ω).ofLp β)) =
          fun ω ↦ (v α * v β) * ((Z h ω).ofLp α * (Z h ω).ofLp β) := funext fun ω ↦ by ring
      rw [hterm, integral_const_mul, hC_entry h α β,
        covariance_eq_sub (hZ_coord_mem h α) (hZ_coord_mem h β)]
      simp only [hZ_coord_mean h α, hZ_coord_mean h β, Pi.mul_apply, mul_zero, sub_zero]
      ring
    rw [hquad]
    exact integral_nonneg fun ω ↦ sq_nonneg _
  have hC_tendsto : Tendsto C atTop (𝓝 C_inf) := by
    refine tendsto_pi_nhds.mpr fun α ↦ tendsto_pi_nhds.mpr fun β ↦ ?_
    rcases α with ⟨i, k⟩ | ⟨j, k⟩ <;> rcases β with ⟨i', k'⟩ | ⟨j', k'⟩ <;>
      dsimp only [C, C_inf, Matrix.of_apply]
    · exact tendsto_const_nhds
    · have heq : (fun h : ℝ≥0 ↦ cov[fun ω ↦ X i.1 ω k, fun ω ↦ X (h + j'.1) ω k'; P]) =
          fun h : ℝ≥0 ↦ cov[fun ω ↦ X i.1 ω k, fun ω ↦ X (j'.1 + h) ω k'; P] :=
        funext fun h ↦ by rw [add_comm]
      rw [heq]; exact hX_decay i.1 j'.1 k k'
    · have heq : (fun h : ℝ≥0 ↦ cov[fun ω ↦ X (h + j.1) ω k, fun ω ↦ X i'.1 ω k'; P]) =
          fun h : ℝ≥0 ↦ cov[fun ω ↦ X i'.1 ω k', fun ω ↦ X (j.1 + h) ω k; P] :=
        funext fun h ↦ by rw [covariance_comm, add_comm h j.1]
      rw [heq]; exact hX_decay i'.1 j.1 k' k
    · exact tendsto_const_nhds
  have hC_inf_psd : C_inf.PosSemidef := by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨by simpa [Matrix.IsHermitian] using hC_inf_symm.eq, fun v ↦ ?_⟩
    rw [star_trivial]
    have hcont : Continuous fun M : Matrix ι ι ℝ ↦ ∑ α : ι, v α * ∑ β : ι, M α β * v β := by
      fun_prop
    exact ge_of_tendsto' ((hcont.tendsto C_inf).comp hC_tendsto) fun h ↦ by
      have hp := (Matrix.posSemidef_iff_dotProduct_mulVec.mp (hC_psd h)).2 v
      simpa only [Function.comp_apply, star_trivial, dotProduct, Matrix.mulVec] using hp
  have hZ_law (h : ℝ≥0) : P.map (Z h) = multivariateGaussian 0 (C h) := by
    have : IsFiniteMeasure (P.map (Z h)) := inferInstance
    refine Measure.ext_of_charFun (funext fun ξ ↦ ?_)
    rw [(hZ_gauss h).charFun_map_eq ξ, charFun_multivariateGaussian (hC_psd h) ξ]
    have hexp (ω : Ω) : inner ℝ ξ (Z h ω) = ∑ α : ι, ξ.ofLp α * (Z h ω).ofLp α := by
      simp [PiLp.inner_apply, mul_comm]
    have hmean_ξ : P[fun ω ↦ inner ℝ ξ (Z h ω)] = 0 := by
      simp_rw [hexp]
      rw [integral_finset_sum_apply _ _ fun α _ ↦
        ((hZ_coord_mem h α).integrable (by norm_num)).const_mul _]
      exact Finset.sum_eq_zero fun α _ ↦ by
        rw [integral_const_mul, hZ_coord_mean h α, mul_zero]
    have hvar_ξ : Var[fun ω ↦ inner ℝ ξ (Z h ω); P] = ξ.ofLp ⬝ᵥ (C h *ᵥ ξ.ofLp) := by
      have hmem_ξ : MemLp (fun ω ↦ ∑ α : ι, ξ.ofLp α * (Z h ω).ofLp α) 2 P :=
        memLp_two_finset_sum_apply _ _ fun α _ ↦ (hZ_coord_mem h α).const_mul _
      have hm0 : ∫ ω, ∑ α : ι, ξ.ofLp α * (Z h ω).ofLp α ∂P = 0 := by
        simpa only [hexp] using hmean_ξ
      simp_rw [hexp]
      rw [variance_eq_integral hmem_ξ.aemeasurable, hm0]
      simp only [sub_zero, sq, dotProduct, Matrix.mulVec]
      simp_rw [Finset.sum_mul_sum]
      simp only [Finset.mul_sum]
      have hint (α β : ι) :
          Integrable (fun ω ↦ ξ.ofLp α * (Z h ω).ofLp α * (ξ.ofLp β * (Z h ω).ofLp β)) P := by
        refine (((hZ_coord_mem h α).integrable_mul (hZ_coord_mem h β)).const_mul
          (ξ.ofLp α * ξ.ofLp β)).congr (Eventually.of_forall fun ω ↦ ?_)
        dsimp only [Pi.mul_apply]; ring
      rw [integral_fintype_sum_double _ hint]
      refine Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun β _ ↦ ?_
      have hterm : (fun ω ↦ ξ.ofLp α * (Z h ω).ofLp α * (ξ.ofLp β * (Z h ω).ofLp β)) =
          fun ω ↦ (ξ.ofLp α * ξ.ofLp β) * ((Z h ω).ofLp α * (Z h ω).ofLp β) :=
        funext fun ω ↦ by ring
      rw [hterm, integral_const_mul, hC_entry h α β,
        covariance_eq_sub (hZ_coord_mem h α) (hZ_coord_mem h β)]
      simp only [hZ_coord_mean h α, hZ_coord_mean h β, Pi.mul_apply, mul_zero, sub_zero]
      ring
    simp [hmean_ξ, hvar_ξ, sub_eq_neg_add]
  have hweak : Tendsto
      (fun h : ℝ≥0 ↦ (multivariateGaussian 0 (C h)).toProbabilityMeasure)
      atTop (𝓝 (multivariateGaussian 0 C_inf).toProbabilityMeasure) := by
    let C_sub : ℝ≥0 → {M : Matrix ι ι ℝ // M.PosSemidef} := fun h ↦ ⟨C h, hC_psd h⟩
    have hpair : Tendsto (fun h : ℝ≥0 ↦ ((0 : EuclideanSpace ℝ ι), C_sub h))
        atTop (𝓝 (0, ⟨C_inf, hC_inf_psd⟩)) :=
      tendsto_const_nhds.prodMk_nhds (tendsto_subtype_rng.mpr hC_tendsto)
    simpa only [Function.comp_def] using
      ((TauCeti.Probability.continuous_multivariateGaussian (ι := ι)).tendsto
        (0, ⟨C_inf, hC_inf_psd⟩)).comp hpair
  let Ψ : EuclideanSpace ℝ ι →ᵇ ℝ :=
    { toFun := fun z ↦ f (splitCoordToEuclid.symm z).1 * g (splitCoordToEuclid.symm z).2
      continuous_toFun :=
        (f.continuous.comp (continuous_fst.comp splitCoordToEuclid.symm.continuous)).mul
          (g.continuous.comp (continuous_snd.comp splitCoordToEuclid.symm.continuous))
      map_bounded' := ⟨2 * (‖f‖ * ‖g‖), fun z₁ z₂ ↦ by
        have hb (z : EuclideanSpace ℝ ι) :
            ‖f (splitCoordToEuclid.symm z).1 * g (splitCoordToEuclid.symm z).2‖ ≤ ‖f‖ * ‖g‖ := by
          rw [norm_mul]
          exact mul_le_mul (f.norm_coe_le_norm _) (g.norm_coe_le_norm _)
            (norm_nonneg _) (norm_nonneg _)
        exact (dist_le_norm_add_norm _ _).trans (by linarith [hb z₁, hb z₂])⟩ }
  have hint_lim := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hweak) Ψ
  have hZ_int (h : ℝ≥0) :
      ∫ z, Ψ z ∂(multivariateGaussian 0 (C h)) =
        ∫ γ, f (finsetEval I γ) * g (finsetEval J (ouPathShift h γ)) ∂(P.map φ) := by
    have hZ_meas : Measurable (Z h) :=
      splitCoordToEuclid.continuous.measurable.comp
        ((Measurable.of_eval fun i : I ↦ hX_meas i.1).prodMk
          (Measurable.of_eval fun j : J ↦ hX_meas (h + j.1)))
    have hfg_cont : Continuous fun γ : C(ℝ≥0, Fin N → ℝ) ↦
        f (finsetEval I γ) * g (finsetEval J (ouPathShift h γ)) :=
      (f.continuous.comp (continuous_finsetEval I)).mul
        (g.continuous.comp ((continuous_finsetEval J).comp
          (ContinuousMap.continuous_precomp
            ⟨fun t : ℝ≥0 ↦ h + t, continuous_const.add continuous_id⟩)))
    calc ∫ z, Ψ z ∂(multivariateGaussian 0 (C h))
      _ = ∫ z, (Ψ : EuclideanSpace ℝ ι → ℝ) z ∂(P.map (Z h)) := by rw [← hZ_law h]
      _ = ∫ ω, Ψ (Z h ω) ∂P := integral_map hZ_meas.aemeasurable Ψ.continuous.aestronglyMeasurable
      _ = ∫ ω, (fun γ ↦ f (finsetEval I γ) * g (finsetEval J (ouPathShift h γ))) (φ ω) ∂P := by
          refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
          rfl
      _ = ∫ γ, f (finsetEval I γ) * g (finsetEval J (ouPathShift h γ)) ∂(P.map φ) :=
          (integral_map hφ.aemeasurable hfg_cont.aestronglyMeasurable).symm
  have h_inf_eq :
      ∫ z, Ψ z ∂(multivariateGaussian 0 C_inf) =
        (∫ γ, f (finsetEval I γ) ∂(P.map φ)) * (∫ γ, g (finsetEval J γ) ∂(P.map φ)) := by
    let μI : Measure (I → Fin N → ℝ) := P.map (fun ω (i : I) ↦ X i.1 ω)
    let μJ : Measure (J → Fin N → ℝ) := P.map (fun ω (j : J) ↦ X j.1 ω)
    have hμI_meas : Measurable (fun ω (i : I) ↦ X i.1 ω) :=
      Measurable.of_eval fun i ↦ hX_meas i.1
    have hμJ_meas : Measurable (fun ω (j : J) ↦ X j.1 ω) :=
      Measurable.of_eval fun j ↦ hX_meas j.1
    have : IsProbabilityMeasure μI := inferInstance
    have : IsProbabilityMeasure μJ := inferInstance
    let ν_prod : Measure (EuclideanSpace ℝ ι) := (μI.prod μJ).map splitCoordToEuclid
    have : IsFiniteMeasure ν_prod := inferInstance
    have hlaw_inf : multivariateGaussian 0 C_inf = ν_prod := by
      refine Measure.ext_of_charFun (funext fun ξ ↦ ?_)
      rw [charFun_multivariateGaussian hC_inf_psd ξ, charFun_apply]
      have hmap_cf :
          ∫ x, Complex.exp (Complex.ofReal (inner ℝ x ξ) * Complex.I) ∂ν_prod =
            ∫ p, Complex.exp (Complex.ofReal (inner ℝ (splitCoordToEuclid p) ξ) * Complex.I)
              ∂(μI.prod μJ) :=
        integral_map splitCoordToEuclid.continuous.measurable.aemeasurable
          (Complex.continuous_exp.comp
            ((Complex.continuous_ofReal.comp (continuous_id.inner continuous_const)).mul
              continuous_const)).aestronglyMeasurable
      rw [hmap_cf]
      let ξI : EuclideanSpace ℝ (I × Fin N) := WithLp.toLp 2 fun p ↦ ξ.ofLp (Sum.inl p)
      let ξJ : EuclideanSpace ℝ (J × Fin N) := WithLp.toLp 2 fun q ↦ ξ.ofLp (Sum.inr q)
      have hsplit_inner (x : I → Fin N → ℝ) (y : J → Fin N → ℝ) :
          inner ℝ (splitCoordToEuclid (x, y)) ξ =
            inner ℝ (coordToEuclid I x) ξI + inner ℝ (coordToEuclid J y) ξJ := by
        simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fintype.sum_sum_type,
          splitCoordToEuclid, coordToEuclid, ξI, ξJ]
        rfl
      have hexp_prod (p : (I → Fin N → ℝ) × (J → Fin N → ℝ)) :
          Complex.exp (Complex.ofReal (inner ℝ (splitCoordToEuclid p) ξ) * Complex.I) =
            Complex.exp (Complex.ofReal (inner ℝ (coordToEuclid I p.1) ξI) * Complex.I) *
              Complex.exp (Complex.ofReal (inner ℝ (coordToEuclid J p.2) ξJ) * Complex.I) := by
        rw [hsplit_inner, Complex.ofReal_add, add_mul, Complex.exp_add]
      simp_rw [hexp_prod]
      have hint_prod :
          Integrable (fun p : (I → Fin N → ℝ) × (J → Fin N → ℝ) ↦
            Complex.exp (Complex.ofReal (inner ℝ (coordToEuclid I p.1) ξI) * Complex.I) *
              Complex.exp (Complex.ofReal (inner ℝ (coordToEuclid J p.2) ξJ) * Complex.I))
            (μI.prod μJ) := by
        refine Integrable.of_bound (Continuous.aestronglyMeasurable (by fun_prop)) 1
          (Eventually.of_forall fun p ↦ ?_)
        rw [norm_mul, Complex.norm_exp, Complex.norm_exp]
        simp [mul_comm]
      have hprod_int :
          ∫ p : (I → Fin N → ℝ) × (J → Fin N → ℝ),
            Complex.exp (Complex.ofReal (inner ℝ (coordToEuclid I p.1) ξI) * Complex.I) *
              Complex.exp (Complex.ofReal (inner ℝ (coordToEuclid J p.2) ξJ) * Complex.I)
            ∂(μI.prod μJ) =
          (∫ x, Complex.exp (Complex.ofReal (inner ℝ (coordToEuclid I x) ξI) * Complex.I) ∂μI) *
            (∫ y, Complex.exp (Complex.ofReal (inner ℝ (coordToEuclid J y) ξJ) * Complex.I)
              ∂μJ) := by
        rw [MeasureTheory.integral_prod _ hint_prod]
        simp_rw [integral_const_mul]
        rw [integral_mul_const]
      have hcf_cont (κ : Type) [Fintype κ] (ζ : EuclideanSpace ℝ (κ × Fin N)) :
          Continuous fun x : EuclideanSpace ℝ (κ × Fin N) ↦
            Complex.exp (Complex.ofReal (inner ℝ x ζ) * Complex.I) := by
        fun_prop
      have hcf_I :
          ∫ x, Complex.exp (Complex.ofReal (inner ℝ (coordToEuclid I x) ξI) * Complex.I) ∂μI =
            charFun (μI.map (coordToEuclid I)) ξI := by
        rw [charFun_apply, integral_map (coordToEuclid I).continuous.measurable.aemeasurable
          (hcf_cont I ξI).aestronglyMeasurable]
      have hcf_J :
          ∫ y, Complex.exp (Complex.ofReal (inner ℝ (coordToEuclid J y) ξJ) * Complex.I) ∂μJ =
            charFun (μJ.map (coordToEuclid J)) ξJ := by
        rw [charFun_apply, integral_map (coordToEuclid J).continuous.measurable.aemeasurable
          (hcf_cont J ξJ).aestronglyMeasurable]
      rw [hprod_int, hcf_I, hcf_J]
      have hG_I : HasGaussianLaw (fun ω ↦ coordToEuclid I (fun i : I ↦ X i.1 ω)) P :=
        (hasGaussianLaw_eval_sum hX_gauss (fun i : I ↦ i.1)).map
          (coordToEuclid I).toContinuousLinearMap
      have hG_J : HasGaussianLaw (fun ω ↦ coordToEuclid J (fun j : J ↦ X j.1 ω)) P :=
        (hasGaussianLaw_eval_sum hX_gauss (fun j : J ↦ j.1)).map
          (coordToEuclid J).toContinuousLinearMap
      rw [Measure.map_map (coordToEuclid I).continuous.measurable hμI_meas,
        Measure.map_map (coordToEuclid J).continuous.measurable hμJ_meas,
        show (⇑(coordToEuclid I) ∘ fun ω (i : I) ↦ X i.1 ω) =
          (fun ω ↦ coordToEuclid I (fun i : I ↦ X i.1 ω)) from rfl,
        show (⇑(coordToEuclid J) ∘ fun ω (j : J) ↦ X j.1 ω) =
          (fun ω ↦ coordToEuclid J (fun j : J ↦ X j.1 ω)) from rfl,
        hG_I.charFun_map_eq ξI, hG_J.charFun_map_eq ξJ]
      have hmean_sub {κ : Type} [Fintype κ] (τ : κ → ℝ≥0)
          (ζ : EuclideanSpace ℝ (κ × Fin N)) :
          P[fun ω ↦ inner ℝ ζ (coordToEuclid κ (fun i : κ ↦ X (τ i) ω))] = 0 := by
        simp_rw [inner_coordToEuclid]
        exact integral_linear_comb_zero hX_gauss hX_mean τ _
      have hvar_sub {κ : Type} [Fintype κ] (τ : κ → ℝ≥0)
          (ζ : EuclideanSpace ℝ (κ × Fin N)) :
          Var[fun ω ↦ inner ℝ ζ (coordToEuclid κ (fun i : κ ↦ X (τ i) ω)); P] =
            ∑ p : κ × Fin N, ∑ p' : κ × Fin N,
              ζ.ofLp p * ζ.ofLp p' *
                cov[fun ω ↦ X (τ p.1) ω p.2, fun ω ↦ X (τ p'.1) ω p'.2; P] := by
        simp_rw [inner_coordToEuclid]
        rw [variance_linear_comb_eq hX_gauss hX_mean τ _]
        simp [Fintype.sum_prod_type]
      rw [hmean_sub (fun i : I ↦ i.1) ξI, hmean_sub (fun j : J ↦ j.1) ξJ,
        hvar_sub (fun i : I ↦ i.1) ξI, hvar_sub (fun j : J ↦ j.1) ξJ, ← Complex.exp_add]
      simp only [inner_zero_right, Complex.ofReal_zero, zero_mul, zero_sub]
      congr 1
      have hquad_inf : ξ.ofLp ⬝ᵥ (C_inf *ᵥ ξ.ofLp) =
          (∑ p : I × Fin N, ∑ p' : I × Fin N,
            ξ.ofLp (Sum.inl p) * ξ.ofLp (Sum.inl p') *
              cov[fun ω ↦ X p.1.1 ω p.2, fun ω ↦ X p'.1.1 ω p'.2; P]) +
          (∑ q : J × Fin N, ∑ q' : J × Fin N,
            ξ.ofLp (Sum.inr q) * ξ.ofLp (Sum.inr q') *
              cov[fun ω ↦ X q.1.1 ω q.2, fun ω ↦ X q'.1.1 ω q'.2; P]) := by
        dsimp only [ι]
        simp only [dotProduct, Matrix.mulVec, Fintype.sum_sum_type, C_inf, Matrix.of_apply,
          zero_mul, Finset.sum_const_zero, add_zero, zero_add, Finset.mul_sum]
        congr 1 <;> refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring
      have hquadC : ((ξ.ofLp ⬝ᵥ (C_inf *ᵥ ξ.ofLp) : ℝ) : ℂ) =
          ((∑ p : I × Fin N, ∑ p' : I × Fin N,
            ξ.ofLp (Sum.inl p) * ξ.ofLp (Sum.inl p') *
              cov[fun ω ↦ X p.1.1 ω p.2, fun ω ↦ X p'.1.1 ω p'.2; P] : ℝ) : ℂ) +
          ((∑ q : J × Fin N, ∑ q' : J × Fin N,
            ξ.ofLp (Sum.inr q) * ξ.ofLp (Sum.inr q') *
              cov[fun ω ↦ X q.1.1 ω q.2, fun ω ↦ X q'.1.1 ω q'.2; P] : ℝ) : ℂ) := by
        exact_mod_cast hquad_inf
      linear_combination -hquadC / 2
    rw [hlaw_inf, integral_map splitCoordToEuclid.continuous.measurable.aemeasurable
      Ψ.continuous.aestronglyMeasurable]
    have hΨ_prod (p : (I → Fin N → ℝ) × (J → Fin N → ℝ)) :
        Ψ (splitCoordToEuclid p) = f p.1 * g p.2 := by
      simp [Ψ, ContinuousLinearEquiv.symm_apply_apply]
    simp_rw [hΨ_prod]
    rw [integral_prod_mul]
    have h_eqI : (∫ x, f x ∂μI) = ∫ γ, f (finsetEval I γ) ∂(P.map φ) := by
      change (∫ x, f x ∂μI) = ∫ γ, (f ∘ finsetEval I) γ ∂(P.map φ)
      rw [integral_map hφ.aemeasurable
        (f.continuous.comp (continuous_finsetEval I)).aestronglyMeasurable,
        integral_map hμI_meas.aemeasurable f.continuous.aestronglyMeasurable]
      rfl
    have h_eqJ : (∫ y, g y ∂μJ) = ∫ γ, g (finsetEval J γ) ∂(P.map φ) := by
      change (∫ y, g y ∂μJ) = ∫ γ, (g ∘ finsetEval J) γ ∂(P.map φ)
      rw [integral_map hφ.aemeasurable
        (g.continuous.comp (continuous_finsetEval J)).aestronglyMeasurable,
        integral_map hμJ_meas.aemeasurable g.continuous.aestronglyMeasurable]
      rfl
    rw [h_eqI, h_eqJ]
  simpa only [Measure.coe_toProbabilityMeasure, hZ_int, h_inf_eq] using hint_lim

end GaussianCylinderMixing

/-! ### 3. Strong Mixing, Shift-Ergodicity, and Birkhoff SLLN Pullback -/

section StrongMixingAndBirkhoff

private lemma abs_sub_le_three (a b c d : ℝ) :
    |a - d| ≤ |a - b| + |b - c| + |c - d| := by
  have h1 : a - d = (a - b) + ((b - c) + (c - d)) := by ring
  rw [h1]
  linarith [abs_add_le (a - b) ((b - c) + (c - d)), abs_add_le (b - c) (c - d)]

private lemma strongMixing_pathCylinders {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
    {X : ℝ≥0 → Ω → (Fin N → ℝ)} {P : Measure Ω}
    (hX_meas : ∀ t : ℝ≥0, Measurable (X t))
    (hX_cont : ∀ ω, Continuous (fun t ↦ X t ω))
    (hX_gauss : IsGaussianProcess X P)
    (hX_mean : ∀ t i, ∫ ω, X t ω i ∂P = 0)
    (hX_stat : ∀ s t h i j,
      cov[fun ω ↦ X (s + h) ω i, fun ω ↦ X (t + h) ω j; P] =
        cov[fun ω ↦ X s ω i, fun ω ↦ X t ω j; P])
    (hX_decay : ∀ s t i j,
      Tendsto (fun h : ℝ≥0 ↦ cov[fun ω ↦ X s ω i, fun ω ↦ X (t + h) ω j; P]) atTop (𝓝 0))
    {E₁ E₂ : Set C(ℝ≥0, Fin N → ℝ)} (hE₁ : E₁ ∈ pathCylinders N) (hE₂ : E₂ ∈ pathCylinders N) :
    Tendsto (fun h : ℝ≥0 ↦ (P.map (ouPathMap X hX_cont)).real (E₁ ∩ ouPathShift h ⁻¹' E₂))
      atTop (𝓝 ((P.map (ouPathMap X hX_cont)).real E₁ *
        (P.map (ouPathMap X hX_cont)).real E₂)) := by
  have : IsProbabilityMeasure P := hX_gauss.isProbabilityMeasure
  let μ := P.map (ouPathMap X hX_cont)
  have hφ : Measurable (ouPathMap X hX_cont) := measurable_ouPathMap hX_meas hX_cont
  have : IsProbabilityMeasure μ := inferInstance
  have hmp := measurePreserving_ouPathShift_of_stationary_gaussian hX_meas hX_cont hX_gauss
    hX_mean hX_stat
  obtain ⟨I, S₁, hS₁, rfl⟩ := hE₁
  obtain ⟨J, S₂, hS₂, rfl⟩ := hE₂
  let νI : Measure (I → Fin N → ℝ) := μ.map (finsetEval I)
  let νJ : Measure (J → Fin N → ℝ) := μ.map (finsetEval J)
  have : IsProbabilityMeasure νI := inferInstance
  have : IsProbabilityMeasure νJ := inferInstance
  let f₁ : (I → Fin N → ℝ) → ℝ := S₁.indicator 1
  let f₂ : (J → Fin N → ℝ) → ℝ := S₂.indicator 1
  have hf₁_int : Integrable f₁ νI := (integrable_const (1 : ℝ)).indicator hS₁
  have hf₂_int : Integrable f₂ νJ := (integrable_const (1 : ℝ)).indicator hS₂
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨g₁, hg₁_supp, hg₁_err, hg₁_cont, -⟩ :=
    hf₁_int.exists_hasCompactSupport_integral_sub_le (by positivity : 0 < ε / 5)
  obtain ⟨M₁, hM₁⟩ := hg₁_supp.exists_bound_of_continuous hg₁_cont
  let M₁' := max M₁ 1
  have hM₁'_pos : 0 < M₁' := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  obtain ⟨g₂, hg₂_supp, hg₂_err, hg₂_cont, -⟩ :=
    hf₂_int.exists_hasCompactSupport_integral_sub_le (by positivity : 0 < ε / (5 * M₁'))
  obtain ⟨M₂, hM₂⟩ := hg₂_supp.exists_bound_of_continuous hg₂_cont
  let B₁ : (I → Fin N → ℝ) →ᵇ ℝ :=
    ⟨⟨g₁, hg₁_cont⟩, ⟨2 * M₁, fun x y ↦
      (dist_le_norm_add_norm _ _).trans (by linarith [hM₁ x, hM₁ y])⟩⟩
  let B₂ : (J → Fin N → ℝ) →ᵇ ℝ :=
    ⟨⟨g₂, hg₂_cont⟩, ⟨2 * M₂, fun x y ↦
      (dist_le_norm_add_norm _ _).trans (by linarith [hM₂ x, hM₂ y])⟩⟩
  obtain ⟨H, hH⟩ := Metric.tendsto_atTop.mp
    (strongMixing_cylinder_functions hX_meas hX_cont hX_gauss hX_mean hX_stat hX_decay I J B₁ B₂)
    (ε / 5) (by positivity)
  have hf₁_le1 (x : I → Fin N → ℝ) : |f₁ x| ≤ 1 := by
    by_cases hx : x ∈ S₁ <;> simp [f₁, hx]
  have hf₂_le1 (y : J → Fin N → ℝ) : |f₂ y| ≤ 1 := by
    by_cases hy : y ∈ S₂ <;> simp [f₂, hy]
  have hB₁_le (x : I → Fin N → ℝ) : |B₁ x| ≤ M₁' := (hM₁ x).trans (le_max_left _ _)
  have herr_I : ∫ γ, |f₁ (finsetEval I γ) - B₁ (finsetEval I γ)| ∂μ ≤ ε / 5 := by
    have hmap : ∫ γ, |f₁ (finsetEval I γ) - B₁ (finsetEval I γ)| ∂μ = ∫ x, |f₁ x - B₁ x| ∂νI :=
      (integral_map (measurable_finsetEval I).aemeasurable
        (hf₁_int.aestronglyMeasurable.sub B₁.continuous.aestronglyMeasurable).norm).symm
    rw [hmap]; simpa [Real.norm_eq_abs, B₁] using hg₁_err
  have herr_J : ∫ γ, |f₂ (finsetEval J γ) - B₂ (finsetEval J γ)| ∂μ ≤ ε / (5 * M₁') := by
    have hmap : ∫ γ, |f₂ (finsetEval J γ) - B₂ (finsetEval J γ)| ∂μ = ∫ y, |f₂ y - B₂ y| ∂νJ :=
      (integral_map (measurable_finsetEval J).aemeasurable
        (hf₂_int.aestronglyMeasurable.sub B₂.continuous.aestronglyMeasurable).norm).symm
    rw [hmap]; simpa [Real.norm_eq_abs, B₂] using hg₂_err
  have hint_f₁ : Integrable (fun γ ↦ f₁ (finsetEval I γ)) μ :=
    hf₁_int.comp_measurable (measurable_finsetEval I)
  have hint_f₂ : Integrable (fun γ ↦ f₂ (finsetEval J γ)) μ :=
    hf₂_int.comp_measurable (measurable_finsetEval J)
  have hint_B₁ : Integrable (fun γ ↦ B₁ (finsetEval I γ)) μ :=
    Integrable.of_bound (B₁.continuous.comp (continuous_finsetEval I)).aestronglyMeasurable
      M₁' (Eventually.of_forall fun γ ↦ hB₁_le _)
  have hint_B₂ : Integrable (fun γ ↦ B₂ (finsetEval J γ)) μ :=
    Integrable.of_bound (B₂.continuous.comp (continuous_finsetEval J)).aestronglyMeasurable
      M₂ (Eventually.of_forall fun γ ↦ hM₂ _)
  have hprod_err :
      |(∫ γ, f₁ (finsetEval I γ) ∂μ) * (∫ γ, f₂ (finsetEval J γ) ∂μ) -
        (∫ γ, B₁ (finsetEval I γ) ∂μ) * (∫ γ, B₂ (finsetEval J γ) ∂μ)| ≤ 2 * (ε / 5) := by
    have hid :
        (∫ γ, f₁ (finsetEval I γ) ∂μ) * (∫ γ, f₂ (finsetEval J γ) ∂μ) -
          (∫ γ, B₁ (finsetEval I γ) ∂μ) * (∫ γ, B₂ (finsetEval J γ) ∂μ) =
        (∫ γ, f₁ (finsetEval I γ) - B₁ (finsetEval I γ) ∂μ) * (∫ γ, f₂ (finsetEval J γ) ∂μ) +
          (∫ γ, B₁ (finsetEval I γ) ∂μ) * (∫ γ, f₂ (finsetEval J γ) - B₂ (finsetEval J γ) ∂μ) := by
      rw [integral_sub hint_f₁ hint_B₁, integral_sub hint_f₂ hint_B₂]; ring
    rw [hid]
    have h_int_f₂ : |∫ γ, f₂ (finsetEval J γ) ∂μ| ≤ 1 :=
      abs_integral_le_integral_abs.trans
        ((integral_mono hint_f₂.abs (integrable_const 1) fun γ ↦ hf₂_le1 _).trans (by simp))
    have h_int_B₁ : |∫ γ, B₁ (finsetEval I γ) ∂μ| ≤ M₁' :=
      abs_integral_le_integral_abs.trans
        ((integral_mono hint_B₁.abs (integrable_const M₁') fun γ ↦ hB₁_le _).trans (by simp))
    have ht1 :
        |(∫ γ, f₁ (finsetEval I γ) - B₁ (finsetEval I γ) ∂μ) * (∫ γ, f₂ (finsetEval J γ) ∂μ)| ≤
          ε / 5 := by
      rw [abs_mul]
      exact (mul_le_mul abs_integral_le_integral_abs h_int_f₂ (abs_nonneg _)
        (integral_nonneg fun _ ↦ abs_nonneg _)).trans (by linarith)
    have ht2 :
        |(∫ γ, B₁ (finsetEval I γ) ∂μ) * (∫ γ, f₂ (finsetEval J γ) - B₂ (finsetEval J γ) ∂μ)| ≤
          ε / 5 := by
      rw [abs_mul]
      calc |∫ γ, B₁ (finsetEval I γ) ∂μ| * |∫ γ, f₂ (finsetEval J γ) - B₂ (finsetEval J γ) ∂μ|
        ≤ M₁' * (∫ γ, |f₂ (finsetEval J γ) - B₂ (finsetEval J γ)| ∂μ) :=
          mul_le_mul h_int_B₁ abs_integral_le_integral_abs (abs_nonneg _) (le_of_lt hM₁'_pos)
        _ ≤ M₁' * (ε / (5 * M₁')) := mul_le_mul_of_nonneg_left herr_J (le_of_lt hM₁'_pos)
        _ = ε / 5 := by field_simp [hM₁'_pos.ne']
    linarith [abs_add_le
      ((∫ γ, f₁ (finsetEval I γ) - B₁ (finsetEval I γ) ∂μ) * (∫ γ, f₂ (finsetEval J γ) ∂μ))
      ((∫ γ, B₁ (finsetEval I γ) ∂μ) * (∫ γ, f₂ (finsetEval J γ) - B₂ (finsetEval J γ) ∂μ))]
  refine ⟨H, fun h hh ↦ ?_⟩
  have hs_meas : Measurable (ouPathShift (N := N) h) :=
    measurable_uncurry_ouPathShift.comp (measurable_const.prodMk measurable_id)
  have hs_cont : Continuous (ouPathShift (N := N) h) :=
    ContinuousMap.continuous_precomp ⟨fun t : ℝ≥0 ↦ h + t, continuous_const.add continuous_id⟩
  have h_meas_int : μ.real ((finsetEval I ⁻¹' S₁) ∩ ouPathShift h ⁻¹' (finsetEval J ⁻¹' S₂)) =
      ∫ γ, f₁ (finsetEval I γ) * f₂ (finsetEval J (ouPathShift h γ)) ∂μ := by
    have hset : ((finsetEval I ⁻¹' S₁) ∩ ouPathShift h ⁻¹' (finsetEval J ⁻¹' S₂)).indicator 1 =
        fun γ ↦ f₁ (finsetEval I γ) * f₂ (finsetEval J (ouPathShift h γ)) := by
      ext γ
      by_cases h1 : finsetEval I γ ∈ S₁ <;> by_cases h2 : finsetEval J (ouPathShift h γ) ∈ S₂ <;>
        simp [f₁, f₂, h1, h2]
    rw [← integral_indicator_one
      ((hS₁.preimage (measurable_finsetEval I)).inter
        ((hS₂.preimage (measurable_finsetEval J)).preimage hs_meas)), hset]
  have hf₁_μ : μ.real (finsetEval I ⁻¹' S₁) = ∫ γ, f₁ (finsetEval I γ) ∂μ := by
    rw [← integral_indicator_one (hS₁.preimage (measurable_finsetEval I))]
    rfl
  have hf₂_μ : μ.real (finsetEval J ⁻¹' S₂) = ∫ γ, f₂ (finsetEval J γ) ∂μ := by
    rw [← integral_indicator_one (hS₂.preimage (measurable_finsetEval J))]
    rfl
  have hdiff1 : |∫ γ, f₁ (finsetEval I γ) * f₂ (finsetEval J (ouPathShift h γ)) ∂μ -
      ∫ γ, B₁ (finsetEval I γ) * B₂ (finsetEval J (ouPathShift h γ)) ∂μ| ≤ 2 * (ε / 5) := by
    have hmap_J_shift : μ.map (finsetEval J ∘ ouPathShift h) = νJ := by
      rw [← Measure.map_map (measurable_finsetEval J) hs_meas, (hmp h).map_eq]
    have hintA :
        Integrable (fun γ ↦ f₁ (finsetEval I γ) * f₂ (finsetEval J (ouPathShift h γ))) μ := by
      have hf₂_shift : Integrable (fun γ ↦ f₂ (finsetEval J (ouPathShift h γ))) μ :=
        (by rwa [hmap_J_shift] :
          Integrable f₂ (μ.map (finsetEval J ∘ ouPathShift h))).comp_measurable
          ((continuous_finsetEval J).comp hs_cont).measurable
      refine Integrable.of_bound
        (hint_f₁.aestronglyMeasurable.mul hf₂_shift.aestronglyMeasurable)
        1 (Eventually.of_forall fun γ ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul]
      exact (mul_le_mul (hf₁_le1 _) (hf₂_le1 _) (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)
    have hintB :
        Integrable (fun γ ↦ B₁ (finsetEval I γ) * B₂ (finsetEval J (ouPathShift h γ))) μ := by
      refine Integrable.of_bound
        ((B₁.continuous.comp (continuous_finsetEval I)).mul
          (B₂.continuous.comp ((continuous_finsetEval J).comp hs_cont))).aestronglyMeasurable
        (M₁' * M₂) (Eventually.of_forall fun γ ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul (hB₁_le _) (hM₂ _) (abs_nonneg _) (le_of_lt hM₁'_pos)
    rw [← integral_sub hintA hintB]
    have hint_diff_I : Integrable (fun γ ↦ |f₁ (finsetEval I γ) - B₁ (finsetEval I γ)|) μ :=
      (hint_f₁.sub hint_B₁).abs
    have hνJ_diff : Integrable (fun y ↦ |f₂ y - B₂ y|) νJ :=
      (hf₂_int.sub (Integrable.of_bound B₂.continuous.aestronglyMeasurable
        M₂ (Eventually.of_forall fun y ↦ hM₂ y))).abs
    have hint_diff_J :
        Integrable (fun γ ↦ M₁' * |f₂ (finsetEval J (ouPathShift h γ)) -
          B₂ (finsetEval J (ouPathShift h γ))|) μ :=
      ((by rwa [hmap_J_shift] :
        Integrable (fun y ↦ |f₂ y - B₂ y|) (μ.map (finsetEval J ∘ ouPathShift h))).comp_measurable
        ((continuous_finsetEval J).comp hs_cont).measurable).const_mul M₁'
    have hshift_err :
        ∫ γ, M₁' * |f₂ (finsetEval J (ouPathShift h γ)) - B₂ (finsetEval J (ouPathShift h γ))| ∂μ ≤
          ε / 5 := by
      have hmap_eq :
          ∫ γ, |f₂ (finsetEval J (ouPathShift h γ)) - B₂ (finsetEval J (ouPathShift h γ))| ∂μ =
            ∫ y, |f₂ y - B₂ y| ∂νJ := by
        rw [← hmap_J_shift]
        exact (integral_map ((continuous_finsetEval J).comp hs_cont).measurable.aemeasurable
          (by rw [hmap_J_shift]; exact hνJ_diff.aestronglyMeasurable)).symm
      rw [integral_const_mul, hmap_eq]
      calc M₁' * ∫ y, |f₂ y - B₂ y| ∂νJ
        ≤ M₁' * (ε / (5 * M₁')) := by
            have herr_J' : ∫ y, |f₂ y - B₂ y| ∂νJ ≤ ε / (5 * M₁') := by
              simpa [Real.norm_eq_abs, B₂] using hg₂_err
            exact mul_le_mul_of_nonneg_left herr_J' (le_of_lt hM₁'_pos)
        _ = ε / 5 := by field_simp [hM₁'_pos.ne']
    calc |∫ γ, (f₁ (finsetEval I γ) * f₂ (finsetEval J (ouPathShift h γ)) -
            B₁ (finsetEval I γ) * B₂ (finsetEval J (ouPathShift h γ))) ∂μ|
      ≤ ∫ γ, |f₁ (finsetEval I γ) * f₂ (finsetEval J (ouPathShift h γ)) -
            B₁ (finsetEval I γ) * B₂ (finsetEval J (ouPathShift h γ))| ∂μ :=
          abs_integral_le_integral_abs
      _ ≤ ∫ γ, (|f₁ (finsetEval I γ) - B₁ (finsetEval I γ)| +
            M₁' * |f₂ (finsetEval J (ouPathShift h γ)) -
              B₂ (finsetEval J (ouPathShift h γ))|) ∂μ := by
          refine integral_mono (hintA.sub hintB).abs (hint_diff_I.add hint_diff_J) fun γ ↦ ?_
          have hid : f₁ (finsetEval I γ) * f₂ (finsetEval J (ouPathShift h γ)) -
              B₁ (finsetEval I γ) * B₂ (finsetEval J (ouPathShift h γ)) =
              (f₁ (finsetEval I γ) - B₁ (finsetEval I γ)) * f₂ (finsetEval J (ouPathShift h γ)) +
                B₁ (finsetEval I γ) *
                  (f₂ (finsetEval J (ouPathShift h γ)) - B₂ (finsetEval J (ouPathShift h γ))) := by
            ring
          rw [hid]
          refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
          · rw [abs_mul]
            simpa using mul_le_mul_of_nonneg_left (hf₂_le1 _) (abs_nonneg _)
          · rw [abs_mul]
            exact mul_le_mul_of_nonneg_right (hB₁_le _) (abs_nonneg _)
      _ = (∫ γ, |f₁ (finsetEval I γ) - B₁ (finsetEval I γ)| ∂μ) +
            (∫ γ, M₁' * |f₂ (finsetEval J (ouPathShift h γ)) -
              B₂ (finsetEval J (ouPathShift h γ))| ∂μ) := integral_add hint_diff_I hint_diff_J
      _ ≤ 2 * (ε / 5) := by linarith
  have hmid :
      |∫ γ, B₁ (finsetEval I γ) * B₂ (finsetEval J (ouPathShift h γ)) ∂μ -
        (∫ γ, B₁ (finsetEval I γ) ∂μ) * (∫ γ, B₂ (finsetEval J γ) ∂μ)| < ε / 5 := by
    simpa only [Real.dist_eq] using hH h hh
  rw [Real.dist_eq, h_meas_int, hf₁_μ, hf₂_μ]
  have htri := abs_sub_le_three
    (∫ γ, f₁ (finsetEval I γ) * f₂ (finsetEval J (ouPathShift h γ)) ∂μ)
    (∫ γ, B₁ (finsetEval I γ) * B₂ (finsetEval J (ouPathShift h γ)) ∂μ)
    ((∫ γ, B₁ (finsetEval I γ) ∂μ) * (∫ γ, B₂ (finsetEval J γ) ∂μ))
    ((∫ γ, f₁ (finsetEval I γ) ∂μ) * (∫ γ, f₂ (finsetEval J γ) ∂μ))
  rw [abs_sub_comm ((∫ γ, B₁ (finsetEval I γ) ∂μ) * (∫ γ, B₂ (finsetEval J γ) ∂μ))] at htri
  linarith

private lemma exists_pathCylinder_symmDiff_le {N : ℕ}
    (μ : Measure C(ℝ≥0, Fin N → ℝ)) [IsProbabilityMeasure μ]
    {A : Set C(ℝ≥0, Fin N → ℝ)} (hA : MeasurableSet A) {ε : ℝ} (hε : 0 < ε) :
    ∃ E ∈ pathCylinders N, μ.real (symmDiff A E) ≤ ε := by
  suffices h : ∀ s : Set C(ℝ≥0, Fin N → ℝ), MeasurableSet s →
      ∀ δ : ℝ, 0 < δ → ∃ E ∈ pathCylinders N, μ.real (symmDiff s E) ≤ δ from
    h A hA ε hε
  intro s hs
  refine MeasurableSpace.induction_on_inter
    (C := fun s _ ↦ ∀ δ : ℝ, 0 < δ → ∃ E ∈ pathCylinders N, μ.real (symmDiff s E) ≤ δ)
    (measurableSpace_continuousMap_eq_generateFrom_pathCylinders N) (isPiSystem_pathCylinders N)
    ?_ ?_ ?_ ?_ s hs
  · intro δ hδ
    exact ⟨∅, empty_mem_pathCylinders N, by simp [hδ.le]⟩
  · intro E hE δ hδ
    exact ⟨E, hE, by simp [hδ.le]⟩
  · intro B _ ih δ hδ
    obtain ⟨E, hE, hle⟩ := ih δ hδ
    have hcompl : symmDiff Bᶜ Eᶜ = symmDiff B E := by
      ext γ; simp [symmDiff]; tauto
    exact ⟨Eᶜ, compl_mem_pathCylinders hE, by rwa [hcompl]⟩
  · intro f hdisj hf_meas ih δ hδ
    have hprob_le (S : Set C(ℝ≥0, Fin N → ℝ)) : μ.real S ≤ 1 :=
      (measureReal_mono (Set.subset_univ S)).trans_eq (by simp [measureReal_def])
    have hsum_le : ∀ u : Finset ℕ, ∑ n ∈ u, μ.real (f n) ≤ 1 := by
      intro u
      rw [← measureReal_biUnion_finset (fun i _ j _ hij ↦ hdisj hij) (fun n _ ↦ hf_meas n)]
      exact hprob_le _
    have hsumm : Summable (fun n : ℕ ↦ μ.real (f n)) :=
      summable_of_sum_le (fun _ ↦ measureReal_nonneg) hsum_le
    obtain ⟨K, hK⟩ := Metric.tendsto_atTop.mp
      ((hasSum_iff_tendsto_nat_of_nonneg (fun _ ↦ measureReal_nonneg) _).mp hsumm.hasSum)
      (δ / 2) (by positivity)
    have hK_tail : μ.real ((⋃ n, f n) \ (⋃ n ∈ Finset.range K, f n)) ≤ δ / 2 := by
      have htot : μ.real (⋃ n, f n) = ∑' n, μ.real (f n) := by
        rw [measureReal_def, measure_iUnion hdisj hf_meas,
          ENNReal.tsum_toReal_eq fun n ↦ measure_ne_top μ _]
        rfl
      have hfin : μ.real (⋃ n ∈ Finset.range K, f n) = ∑ n ∈ Finset.range K, μ.real (f n) :=
        measureReal_biUnion_finset (fun i _ j _ hij ↦ hdisj hij) (fun n _ ↦ hf_meas n)
      have hsub : (⋃ n ∈ Finset.range K, f n) ⊆ ⋃ n, f n :=
        iUnion₂_subset fun n _ ↦ subset_iUnion f n
      rw [measureReal_sdiff hsub
        (MeasurableSet.biUnion (Finset.range K).countable_toSet fun n _ ↦ hf_meas n), htot, hfin]
      have hd := hK K le_rfl
      rw [Real.dist_eq, abs_sub_comm] at hd
      exact (le_abs_self _).trans hd.le
    have hpos_step : 0 < (δ / 2) / ((K : ℝ) + 1) := by positivity
    choose E hE_mem hE_err using fun n : ℕ ↦ ih n ((δ / 2) / ((K : ℝ) + 1)) hpos_step
    refine ⟨⋃ n ∈ Finset.range K, E n,
      biUnion_finset_mem_pathCylinders (Finset.range K) E fun n _ ↦ hE_mem n, ?_⟩
    have hcov : symmDiff (⋃ n, f n) (⋃ n ∈ Finset.range K, E n) ⊆
        ((⋃ n, f n) \ (⋃ n ∈ Finset.range K, f n)) ∪
          (⋃ n ∈ Finset.range K, symmDiff (f n) (E n)) := by
      intro γ hγ
      rcases hγ with ⟨h_in, h_not⟩ | ⟨h_in, h_not⟩
      · by_cases h_in_K : γ ∈ ⋃ n ∈ Finset.range K, f n
        · right
          simp only [mem_iUnion, exists_prop] at h_in_K h_not ⊢
          obtain ⟨n, hnK, hfn⟩ := h_in_K
          exact ⟨n, hnK, Or.inl ⟨hfn, fun hEn ↦ h_not ⟨n, hnK, hEn⟩⟩⟩
        · exact Or.inl ⟨h_in, h_in_K⟩
      · right
        simp only [mem_iUnion, exists_prop] at h_in h_not ⊢
        obtain ⟨n, hnK, hEn⟩ := h_in
        exact ⟨n, hnK, Or.inr ⟨hEn, fun hfn ↦ h_not ⟨n, hfn⟩⟩⟩
    have hfin_err : μ.real (⋃ n ∈ Finset.range K, symmDiff (f n) (E n)) ≤ δ / 2 := by
      calc μ.real (⋃ n ∈ Finset.range K, symmDiff (f n) (E n))
        ≤ ∑ n ∈ Finset.range K, μ.real (symmDiff (f n) (E n)) := measureReal_biUnion_finset_le _ _
        _ ≤ ∑ _ ∈ Finset.range K, ((δ / 2) / ((K : ℝ) + 1)) :=
          Finset.sum_le_sum fun n _ ↦ hE_err n
        _ = (K : ℝ) * ((δ / 2) / ((K : ℝ) + 1)) := by simp
        _ ≤ δ / 2 := by
          calc (K : ℝ) * ((δ / 2) / ((K : ℝ) + 1))
            ≤ ((K : ℝ) + 1) * ((δ / 2) / ((K : ℝ) + 1)) :=
              mul_le_mul_of_nonneg_right (by linarith) (by positivity)
            _ = δ / 2 := mul_div_cancel₀ _ (by positivity)
    calc μ.real (symmDiff (⋃ n, f n) (⋃ n ∈ Finset.range K, E n))
      ≤ μ.real (((⋃ n, f n) \ (⋃ n ∈ Finset.range K, f n)) ∪
          (⋃ n ∈ Finset.range K, symmDiff (f n) (E n))) := measureReal_mono hcov
      _ ≤ μ.real ((⋃ n, f n) \ (⋃ n ∈ Finset.range K, f n)) +
          μ.real (⋃ n ∈ Finset.range K, symmDiff (f n) (E n)) := measureReal_union_le _ _
      _ ≤ δ := by linarith

/-- **Strong mixing on canonical path space (Chapter 3, Theorem 3.6)**: for any centered,
covariance-stationary continuous-path Gaussian process `X` on `(Ω, P)` with vanishing
cross-covariances as lag `h → ∞`, the time-shift semiflow `ouPathShift` is strongly mixing on
`C(ℝ≥0, Fin N → ℝ)` under `μ = P.map (ouPathMap X hX_cont)`. -/
theorem strongMixing_ouPathShift_of_stationary_gaussian
    {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
    {X : ℝ≥0 → Ω → (Fin N → ℝ)} {P : Measure Ω}
    (hX_meas : ∀ t : ℝ≥0, Measurable (X t))
    (hX_cont : ∀ ω, Continuous (fun t ↦ X t ω))
    (hX_gauss : IsGaussianProcess X P)
    (hX_mean : ∀ t i, ∫ ω, X t ω i ∂P = 0)
    (hX_stat : ∀ s t h i j,
      cov[fun ω ↦ X (s + h) ω i, fun ω ↦ X (t + h) ω j; P] =
        cov[fun ω ↦ X s ω i, fun ω ↦ X t ω j; P])
    (hX_decay : ∀ s t i j,
      Tendsto (fun h : ℝ≥0 ↦ cov[fun ω ↦ X s ω i, fun ω ↦ X (t + h) ω j; P]) atTop (𝓝 0))
    {A B : Set C(ℝ≥0, Fin N → ℝ)} (hA : MeasurableSet A) (hB : MeasurableSet B) :
    Tendsto
      (fun h : ℝ≥0 ↦
        (P.map (ouPathMap X hX_cont)) (A ∩ ouPathShift h ⁻¹' B))
      atTop
      (𝓝 ((P.map (ouPathMap X hX_cont)) A * (P.map (ouPathMap X hX_cont)) B)) := by
  have : IsProbabilityMeasure P := hX_gauss.isProbabilityMeasure
  let μ := P.map (ouPathMap X hX_cont)
  have hφ : Measurable (ouPathMap X hX_cont) := measurable_ouPathMap hX_meas hX_cont
  have : IsProbabilityMeasure μ := inferInstance
  have hmp := measurePreserving_ouPathShift_of_stationary_gaussian hX_meas hX_cont hX_gauss
    hX_mean hX_stat
  have hprob_le (S : Set C(ℝ≥0, Fin N → ℝ)) : μ.real S ≤ 1 :=
    (measureReal_mono (Set.subset_univ S)).trans_eq (by simp [measureReal_def])
  have hreal_tendsto :
      Tendsto (fun h : ℝ≥0 ↦ μ.real (A ∩ ouPathShift h ⁻¹' B)) atTop (𝓝 (μ.real A * μ.real B)) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨E₁, hE₁, hA_err⟩ := exists_pathCylinder_symmDiff_le μ hA (by positivity : 0 < ε / 5)
    obtain ⟨E₂, hE₂, hB_err⟩ := exists_pathCylinder_symmDiff_le μ hB (by positivity : 0 < ε / 5)
    have hE₁_meas : MeasurableSet E₁ := by
      obtain ⟨I, S₁, hS₁, rfl⟩ := hE₁; exact hS₁.preimage (measurable_finsetEval I)
    have hE₂_meas : MeasurableSet E₂ := by
      obtain ⟨J, S₂, hS₂, rfl⟩ := hE₂; exact hS₂.preimage (measurable_finsetEval J)
    obtain ⟨H, hH⟩ := Metric.tendsto_atTop.mp
      (strongMixing_pathCylinders hX_meas hX_cont hX_gauss hX_mean hX_stat hX_decay hE₁ hE₂)
      (ε / 5) (by positivity)
    refine ⟨H, fun h hh ↦ ?_⟩
    have hinter_sub :
        symmDiff (A ∩ ouPathShift h ⁻¹' B) (E₁ ∩ ouPathShift h ⁻¹' E₂) ⊆
          symmDiff A E₁ ∪ ouPathShift h ⁻¹' symmDiff B E₂ := by
      intro γ hγ
      rcases hγ with ⟨⟨h1, h2⟩, hn⟩ | ⟨⟨h1, h2⟩, hn⟩
      · by_cases hE₁γ : γ ∈ E₁
        · exact Or.inr (Or.inl ⟨h2, fun hE₂γ ↦ hn ⟨hE₁γ, hE₂γ⟩⟩)
        · exact Or.inl (Or.inl ⟨h1, hE₁γ⟩)
      · by_cases hAγ : γ ∈ A
        · exact Or.inr (Or.inr ⟨h2, fun hBγ ↦ hn ⟨hAγ, hBγ⟩⟩)
        · exact Or.inl (Or.inr ⟨h1, hAγ⟩)
    have h_inter_err :
        |μ.real (A ∩ ouPathShift h ⁻¹' B) - μ.real (E₁ ∩ ouPathShift h ⁻¹' E₂)| ≤
          2 * (ε / 5) := by
      have h1 : |μ.real (A ∩ ouPathShift h ⁻¹' B) - μ.real (E₁ ∩ ouPathShift h ⁻¹' E₂)| ≤
          μ.real (symmDiff (A ∩ ouPathShift h ⁻¹' B) (E₁ ∩ ouPathShift h ⁻¹' E₂)) :=
        abs_measureReal_sub_le_measureReal_symmDiff
          (hA.inter (hB.preimage (hmp h).measurable)).nullMeasurableSet
          (hE₁_meas.inter (hE₂_meas.preimage (hmp h).measurable)).nullMeasurableSet
      have h2 : μ.real (ouPathShift h ⁻¹' symmDiff B E₂) = μ.real (symmDiff B E₂) := by
        rw [measureReal_def, measureReal_def,
          (hmp h).measure_preimage (hB.symmDiff hE₂_meas).nullMeasurableSet]
      calc |μ.real (A ∩ ouPathShift h ⁻¹' B) - μ.real (E₁ ∩ ouPathShift h ⁻¹' E₂)|
        ≤ μ.real (symmDiff A E₁ ∪ ouPathShift h ⁻¹' symmDiff B E₂) :=
            h1.trans (measureReal_mono hinter_sub)
        _ ≤ μ.real (symmDiff A E₁) + μ.real (ouPathShift h ⁻¹' symmDiff B E₂) :=
            measureReal_union_le _ _
        _ ≤ 2 * (ε / 5) := by linarith
    have h_prod_err : |μ.real E₁ * μ.real E₂ - μ.real A * μ.real B| ≤ 2 * (ε / 5) := by
      have hid : μ.real E₁ * μ.real E₂ - μ.real A * μ.real B =
          (μ.real E₁ - μ.real A) * μ.real E₂ + μ.real A * (μ.real E₂ - μ.real B) := by ring
      rw [hid]
      have hAE₁ := abs_measureReal_sub_le_measureReal_symmDiff
        (hA.nullMeasurableSet (μ := μ)) (hE₁_meas.nullMeasurableSet (μ := μ))
      have hBE₂ := abs_measureReal_sub_le_measureReal_symmDiff
        (hB.nullMeasurableSet (μ := μ)) (hE₂_meas.nullMeasurableSet (μ := μ))
      have ht1 : |(μ.real E₁ - μ.real A) * μ.real E₂| ≤ ε / 5 := by
        rw [abs_mul, abs_of_nonneg (measureReal_nonneg (μ := μ)), abs_sub_comm]
        have hm := mul_le_mul hAE₁ (hprob_le E₂) (measureReal_nonneg (μ := μ)) (by positivity)
        linarith
      have ht2 : |μ.real A * (μ.real E₂ - μ.real B)| ≤ ε / 5 := by
        rw [abs_mul, abs_of_nonneg (measureReal_nonneg (μ := μ)), abs_sub_comm]
        have hm := mul_le_mul (hprob_le A) hBE₂ (abs_nonneg _) zero_le_one
        linarith
      linarith [abs_add_le ((μ.real E₁ - μ.real A) * μ.real E₂)
        (μ.real A * (μ.real E₂ - μ.real B))]
    have hmid :
        |μ.real (E₁ ∩ ouPathShift h ⁻¹' E₂) - μ.real E₁ * μ.real E₂| < ε / 5 := by
      simpa only [Real.dist_eq] using hH h hh
    rw [Real.dist_eq]
    have htri := abs_sub_le_three
      (μ.real (A ∩ ouPathShift h ⁻¹' B))
      (μ.real (E₁ ∩ ouPathShift h ⁻¹' E₂))
      (μ.real E₁ * μ.real E₂)
      (μ.real A * μ.real B)
    linarith
  have h_ofReal := ENNReal.continuous_ofReal.continuousAt.tendsto.comp hreal_tendsto
  have h_lhs : (fun h : ℝ≥0 ↦ ENNReal.ofReal (μ.real (A ∩ ouPathShift h ⁻¹' B))) =
      fun h : ℝ≥0 ↦ μ (A ∩ ouPathShift h ⁻¹' B) :=
    funext fun h ↦ ENNReal.ofReal_toReal (measure_ne_top μ _)
  have h_rhs : ENNReal.ofReal (μ.real A * μ.real B) = μ A * μ B := by
    rw [measureReal_def, measureReal_def, ENNReal.ofReal_mul ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal (measure_ne_top μ _), ENNReal.ofReal_toReal (measure_ne_top μ _)]
  rwa [Function.comp_def, h_lhs, h_rhs] at h_ofReal

/-- **Path-space shift ergodicity (Chapter 3, Theorem 3.6)**: for any centered, covariance-
stationary continuous-path Gaussian process `X` on `(Ω, P)` with vanishing cross-covariances as
lag `h → ∞`, the time-shift semiflow `ouPathShift` is ergodic on
`(C(ℝ≥0, Fin N → ℝ), P.map (ouPathMap X hX_cont))`. -/
theorem isErgodicSemiflow_ouPathShift_of_stationary_gaussian
    {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
    {X : ℝ≥0 → Ω → (Fin N → ℝ)} {P : Measure Ω}
    (hX_meas : ∀ t : ℝ≥0, Measurable (X t))
    (hX_cont : ∀ ω, Continuous (fun t ↦ X t ω))
    (hX_gauss : IsGaussianProcess X P)
    (hX_mean : ∀ t i, ∫ ω, X t ω i ∂P = 0)
    (hX_stat : ∀ s t h i j,
      cov[fun ω ↦ X (s + h) ω i, fun ω ↦ X (t + h) ω j; P] =
        cov[fun ω ↦ X s ω i, fun ω ↦ X t ω j; P])
    (hX_decay : ∀ s t i j,
      Tendsto (fun h : ℝ≥0 ↦ cov[fun ω ↦ X s ω i, fun ω ↦ X (t + h) ω j; P]) atTop (𝓝 0)) :
    IsErgodicSemiflow (ouPathShift (N := N)) (P.map (ouPathMap X hX_cont)) := by
  have : IsProbabilityMeasure P := hX_gauss.isProbabilityMeasure
  have hφ : Measurable (ouPathMap X hX_cont) := measurable_ouPathMap hX_meas hX_cont
  have : IsProbabilityMeasure (P.map (ouPathMap X hX_cont)) := inferInstance
  exact IsErgodicSemiflow.of_strong_mixing
    ouPathShift_zero
    ouPathShift_add
    measurable_uncurry_ouPathShift
    (measurePreserving_ouPathShift_of_stationary_gaussian hX_meas hX_cont hX_gauss hX_mean hX_stat)
    (fun s hs ↦ strongMixing_ouPathShift_of_stationary_gaussian hX_meas hX_cont hX_gauss
      hX_mean hX_stat hX_decay hs hs)

/-- **Birkhoff SLLN pullback for continuous-path stationary Gaussian processes**: for any centered,
covariance-stationary continuous-path Gaussian process `X` with vanishing cross-covariances at
infinity, the empirical second-moment matrix entries
`t⁻¹ * ∫ s in 0..t, X s.toNNReal ω i * X s.toNNReal ω j` converge `P`-almost surely to
`∫ ω', X 0 ω' i * X 0 ω' j ∂P`. -/
theorem ae_tendsto_inv_mul_integral_outer_of_stationary_gaussian
    {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
    {X : ℝ≥0 → Ω → (Fin N → ℝ)} {P : Measure Ω}
    (hX_meas : ∀ t : ℝ≥0, Measurable (X t))
    (hX_cont : ∀ ω, Continuous (fun t ↦ X t ω))
    (hX_gauss : IsGaussianProcess X P)
    (hX_mean : ∀ t i, ∫ ω, X t ω i ∂P = 0)
    (hX_stat : ∀ s t h i j,
      cov[fun ω ↦ X (s + h) ω i, fun ω ↦ X (t + h) ω j; P] =
        cov[fun ω ↦ X s ω i, fun ω ↦ X t ω j; P])
    (hX_decay : ∀ s t i j,
      Tendsto (fun h : ℝ≥0 ↦ cov[fun ω ↦ X s ω i, fun ω ↦ X (t + h) ω j; P]) atTop (𝓝 0)) :
    ∀ᵐ ω ∂P, ∀ i j : Fin N,
      Tendsto
        (fun t : ℝ ↦ t⁻¹ * ∫ s in (0 : ℝ)..t, X s.toNNReal ω i * X s.toNNReal ω j)
        atTop (𝓝 (∫ ω', X 0 ω' i * X 0 ω' j ∂P)) := by
  have : IsProbabilityMeasure P := hX_gauss.isProbabilityMeasure
  let φ := ouPathMap X hX_cont
  have hφ : Measurable φ := measurable_ouPathMap hX_meas hX_cont
  let μ := P.map φ
  have : IsProbabilityMeasure μ := inferInstance
  have herg := isErgodicSemiflow_ouPathShift_of_stationary_gaussian hX_meas hX_cont hX_gauss
    hX_mean hX_stat hX_decay
  have hx2 : ∀ i : Fin N, MemLp (fun γ : C(ℝ≥0, Fin N → ℝ) ↦ γ 0 i) 2 μ := by
    intro i
    have hev_meas : Measurable (fun γ : C(ℝ≥0, Fin N → ℝ) ↦ γ 0 i) :=
      (measurable_pi_apply i).comp (ContinuousMap.measurable_eval 0)
    rw [memLp_map_measure_iff hev_meas.aestronglyMeasurable hφ.aemeasurable]
    exact ((hX_gauss.hasGaussianLaw_eval 0).map_fun
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ ℝ) i)).memLp_two
  have hbirk := birkhoff_ergodic_process_outer herg
    (x := fun (t : ℝ≥0) (γ : C(ℝ≥0, Fin N → ℝ)) ↦ γ t) (fun _ _ _ ↦ rfl) hx2
  let Bad : Set C(ℝ≥0, Fin N → ℝ) :=
    {γ | ¬ ∀ i j : Fin N,
      Tendsto (fun t : ℝ ↦ t⁻¹ * ∫ s in (0 : ℝ)..t, γ s.toNNReal i * γ s.toNNReal j)
        atTop (𝓝 (∫ γ', γ' 0 i * γ' 0 j ∂μ))}
  obtain ⟨N_set, hBad_sub, hN_meas, hN_zero⟩ :=
    exists_measurable_superset_of_null (ae_iff.mp hbirk)
  have hP_null : P (φ ⁻¹' N_set) = 0 := by
    rw [← Measure.map_apply hφ hN_meas]
    exact hN_zero
  have h_mom (i j : Fin N) :
      ∫ γ', γ' 0 i * γ' 0 j ∂μ = ∫ ω', X 0 ω' i * X 0 ω' j ∂P := by
    have hprod_meas : Measurable (fun γ : C(ℝ≥0, Fin N → ℝ) ↦ γ 0 i * γ 0 j) :=
      ((measurable_pi_apply i).comp (ContinuousMap.measurable_eval 0)).mul
        ((measurable_pi_apply j).comp (ContinuousMap.measurable_eval 0))
    rw [integral_map hφ.aemeasurable hprod_meas.aestronglyMeasurable]
    rfl
  rw [ae_iff]
  refine measure_mono_null (fun ω hω ↦ hBad_sub ?_) hP_null
  change ¬ ∀ i j : Fin N,
    Tendsto (fun t : ℝ ↦ t⁻¹ * ∫ s in (0 : ℝ)..t, X s.toNNReal ω i * X s.toNNReal ω j)
      atTop (𝓝 (∫ γ', γ' 0 i * γ' 0 j ∂μ))
  simp_rw [h_mom]
  exact hω

/-- **Birkhoff SLLN pullback for almost-surely continuous stationary Gaussian processes**:
extends `ae_tendsto_inv_mul_integral_outer_of_stationary_gaussian` to processes satisfying
`∀ᵐ ω ∂P, Continuous (fun t ↦ X t ω)` by modifying sample paths on a null set. -/
theorem ae_tendsto_inv_mul_integral_outer_of_ae_continuous_stationary_gaussian
    {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
    {X : ℝ≥0 → Ω → (Fin N → ℝ)} {P : Measure Ω}
    (hX_meas : ∀ t : ℝ≥0, Measurable (X t))
    (hX_ae_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ X t ω))
    (hX_gauss : IsGaussianProcess X P)
    (hX_mean : ∀ t i, ∫ ω, X t ω i ∂P = 0)
    (hX_stat : ∀ s t h i j,
      cov[fun ω ↦ X (s + h) ω i, fun ω ↦ X (t + h) ω j; P] =
        cov[fun ω ↦ X s ω i, fun ω ↦ X t ω j; P])
    (hX_decay : ∀ s t i j,
      Tendsto (fun h : ℝ≥0 ↦ cov[fun ω ↦ X s ω i, fun ω ↦ X (t + h) ω j; P]) atTop (𝓝 0)) :
    ∀ᵐ ω ∂P, ∀ i j : Fin N,
      Tendsto
        (fun t : ℝ ↦ t⁻¹ * ∫ s in (0 : ℝ)..t, X s.toNNReal ω i * X s.toNNReal ω j)
        atTop (𝓝 (∫ ω', X 0 ω' i * X 0 ω' j ∂P)) := by
  classical
  obtain ⟨E, hE_sub, hE_meas, hE_zero⟩ :=
    exists_measurable_superset_of_null (ae_iff.mp hX_ae_cont)
  let X' : ℝ≥0 → Ω → (Fin N → ℝ) := fun t ω ↦ if ω ∈ E then 0 else X t ω
  have hX'_meas : ∀ t : ℝ≥0, Measurable (X' t) := fun t ↦
    Measurable.ite hE_meas measurable_const (hX_meas t)
  have hX'_cont : ∀ ω, Continuous (fun t ↦ X' t ω) := fun ω ↦ by
    by_cases hω : ω ∈ E
    · simp only [X', hω, ↓reduceIte]; exact continuous_const
    · simp only [X', hω, ↓reduceIte]; by_contra hnc; exact hω (hE_sub hnc)
  have hXX' : ∀ t : ℝ≥0, X t =ᵐ[P] X' t := fun t ↦ by
    change ∀ᵐ ω ∂P, X t ω = X' t ω
    rw [ae_iff]
    refine measure_mono_null (fun ω hω ↦ ?_) hE_zero
    by_contra hnotE
    exact hω (by simp [X', hnotE])
  have hcov_eq (s t : ℝ≥0) (i j : Fin N) :
      cov[fun ω ↦ X' s ω i, fun ω ↦ X' t ω j; P] =
        cov[fun ω ↦ X s ω i, fun ω ↦ X t ω j; P] :=
    TauCeti.covariance_congr_ae ((hXX' s).symm.mono fun _ e ↦ congrFun e i)
      ((hXX' t).symm.mono fun _ e ↦ congrFun e j)
  have hX'_mean (t : ℝ≥0) (i : Fin N) : ∫ ω, X' t ω i ∂P = 0 := by
    rw [← hX_mean t i]
    exact integral_congr_ae ((hXX' t).symm.mono fun _ h ↦ congrFun h i)
  have hbirk' := ae_tendsto_inv_mul_integral_outer_of_stationary_gaussian
    hX'_meas hX'_cont (hX_gauss.congr hXX') hX'_mean
    (fun s t h i j ↦ by rw [hcov_eq, hcov_eq, hX_stat])
    (fun s t i j ↦ by
      have hc : (fun h : ℝ≥0 ↦ cov[fun ω ↦ X' s ω i, fun ω ↦ X' (t + h) ω j; P]) =
          fun h : ℝ≥0 ↦ cov[fun ω ↦ X s ω i, fun ω ↦ X (t + h) ω j; P] :=
        funext fun h ↦ hcov_eq s (t + h) i j
      rw [hc]; exact hX_decay s t i j)
  have hnotE : ∀ᵐ ω ∂P, ω ∉ E := ae_iff.mpr (by simpa using hE_zero)
  filter_upwards [hbirk', hnotE] with ω hω_lim hωE i j
  have h_eq_path :
      (fun t : ℝ ↦ t⁻¹ * ∫ s in (0 : ℝ)..t, X s.toNNReal ω i * X s.toNNReal ω j) =
      (fun t : ℝ ↦ t⁻¹ * ∫ s in (0 : ℝ)..t, X' s.toNNReal ω i * X' s.toNNReal ω j) := by
    ext t; simp [X', hωE]
  have h_eq_mom : (∫ ω', X 0 ω' i * X 0 ω' j ∂P) = ∫ ω', X' 0 ω' i * X' 0 ω' j ∂P :=
    integral_congr_ae ((hXX' 0).mono fun _ e ↦ by dsimp only; rw [e])
  rw [h_eq_path, h_eq_mom]
  exact hω_lim i j

end StrongMixingAndBirkhoff

end Papers.arxiv_2409_12102
