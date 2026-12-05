module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Milad Sefidgaran, Abdellatif Zaidi, Piotr
   Krasnowski, "Minimum Description Length and Generalization Guarantees for Representation
   Learning", arXiv:2402.03254 (v1), https://arxiv.org/abs/2402.03254. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Fintype.Perm
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Probability.Kernel.Basic
public import Mathlib.Probability.Kernel.Composition.MeasureCompProd
public import Mathlib.Probability.ProbabilityMassFunction.Basic
public import Mathlib.Probability.UniformOn
public import PaperLib.InformationTheory.KullbackLeibler.MutualInformation

import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.MeasureTheory.Integral.Bochner.L1
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.FiniteMeasurePi
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.Probability.Kernel.Composition.MapComap
import Mathlib.Probability.ProbabilityMassFunction.Constructions
import TauCeti.InformationTheory.KullbackLeibler.ChainRule
import TauCeti.MeasureTheory.Measure.ProductKernel

/-!
# Symmetric Conditional Priors, Supervised Learning Models, and Block-Coding Compressibility

Foundational definitions and measure-theoretic infrastructure for minimum description length (MDL)
and generalization guarantees in supervised classification and representation learning, proved in
standard Lean axioms on arbitrary feature, latent, and hypothesis measurable spaces without
topological or standard-Borel assumptions.

## Main declarations

* `Papers.arxiv_2402_03254.idx₁` (`idx₁_def`), `Papers.arxiv_2402_03254.idx₂` (`idx₂_def`),
  `Papers.arxiv_2402_03254.concatVec`, `Papers.arxiv_2402_03254.permuteVec`,
  `Papers.arxiv_2402_03254.map_concatVec_prod_pi`,
  `Papers.arxiv_2402_03254.map_permuteVec_pi_const`: indexing, concatenation, and coordinate
  permutations of $2n$-vectors and product-measure preservation.
* `Papers.arxiv_2402_03254.IsTypeISymmetric`, `Papers.arxiv_2402_03254.IsTypeIISymmetric`,
  `Papers.arxiv_2402_03254.IsTypeIIISymmetric`, `Papers.arxiv_2402_03254.typeIPriorSet`,
  `Papers.arxiv_2402_03254.typeIIPriorSet`, `Papers.arxiv_2402_03254.symmetrizeTypeI`,
  `Papers.arxiv_2402_03254.symmetrizeTypeII`: Type-I, Type-II, and Type-III symmetric conditional
  priors and finite-group Markov-kernel symmetrizations.
* `Papers.arxiv_2402_03254.predLoss`, `Papers.arxiv_2402_03254.empiricalRisk`,
  `Papers.arxiv_2402_03254.populationRisk`, `Papers.arxiv_2402_03254.genError`,
  `Papers.arxiv_2402_03254.predVecKernel`, `Papers.arxiv_2402_03254.condPredKernel`,
  `Papers.arxiv_2402_03254.condMutualInfoJ`, `Papers.arxiv_2402_03254.condMutualInfoT`,
  `Papers.arxiv_2402_03254.twoStepPred`, `Papers.arxiv_2402_03254.encVecKernel`,
  `Papers.arxiv_2402_03254.decVecKernel`: single-step and two-step risks, $2n$-fold kernels,
  exact discrete-label disintegration, and conditional mutual informations.
* `Papers.arxiv_2402_03254.IsLosslessAchievableRate`,
  `Papers.arxiv_2402_03254.IsLossyAchievableRate`: lossless and lossy $m$-block compressibility.

## Source correspondence

* `\label{def:symPriors}` in `main.tex`: symmetric conditional
  priors (`IsTypeISymmetric`, `IsTypeIISymmetric`, `IsTypeIIISymmetric`, `symmetrizeTypeI`,
  `symmetrizeTypeII`).
* `\label{def:loss}` and `\label{sec:RepLearning}` in `main.tex`:
  single-step and two-step risks, `condPredKernel`, `condMutualInfoJ`, `condMutualInfoT`, and
  `predVecKernel_twoStepPred`.
* `\label{sec:compFrame}` and `\label{sec:appCompFrame}` in
  `main.tex`: `IsLosslessAchievableRate`, `IsLossyAchievableRate`.

## Formalization notes

None.
-/

public section
noncomputable section

open MeasureTheory ProbabilityTheory InformationTheory Set
open scoped ENNReal NNReal

namespace Papers.arxiv_2402_03254

/-! ### 1. `2n`-Vector Indexing, Concatenation, and Permutations -/

/-- Embedding of the first half `Fin n` into `Fin (2 * n)` as `i ↦ i`. -/
def idx₁ (n : ℕ) (i : Fin n) : Fin (2 * n) := ⟨i.1, by omega⟩
theorem idx₁_def (n : ℕ) (i : Fin n) : idx₁ n i = ⟨i.1, by omega⟩ := by rfl
/-- Embedding of the second half `Fin n` into `Fin (2 * n)` as `i ↦ i + n`. -/
def idx₂ (n : ℕ) (i : Fin n) : Fin (2 * n) := ⟨i.1 + n, by omega⟩
theorem idx₂_def (n : ℕ) (i : Fin n) : idx₂ n i = ⟨i.1 + n, by omega⟩ := by rfl
@[simp, grind =] theorem val_idx₁ (n : ℕ) (i : Fin n) : (idx₁ n i).1 = i.1 := by rfl
@[simp, grind =] theorem val_idx₂ (n : ℕ) (i : Fin n) : (idx₂ n i).1 = i.1 + n := by rfl

theorem idx₁_injective (n : ℕ) : Function.Injective (idx₁ n) := fun _ _ h ↦
  Fin.ext (by simpa using congrArg Fin.val h)
@[simp, grind =] theorem idx₁_inj {n : ℕ} {i j : Fin n} : idx₁ n i = idx₁ n j ↔ i = j :=
  (idx₁_injective n).eq_iff
theorem idx₂_injective (n : ℕ) : Function.Injective (idx₂ n) := fun i j h ↦ by
  have hv : i.1 + n = j.1 + n := by simpa using congrArg Fin.val h
  exact Fin.ext (by omega)
@[simp, grind =] theorem idx₂_inj {n : ℕ} {i j : Fin n} : idx₂ n i = idx₂ n j ↔ i = j :=
  (idx₂_injective n).eq_iff
theorem idx₁_ne_idx₂ {n : ℕ} (i j : Fin n) : idx₁ n i ≠ idx₂ n j := fun h ↦ by
  have hv : i.1 = j.1 + n := by simpa using congrArg Fin.val h
  omega
theorem idx₂_ne_idx₁ {n : ℕ} (i j : Fin n) : idx₂ n i ≠ idx₁ n j := (idx₁_ne_idx₂ j i).symm
/-- Every index in `Fin (2 * n)` belongs to `idx₁ n` or `idx₂ n`. -/
theorem eq_idx₁_or_eq_idx₂ {n : ℕ} (k : Fin (2 * n)) :
    (∃ i : Fin n, k = idx₁ n i) ∨ (∃ i : Fin n, k = idx₂ n i) := by
  by_cases hk : k.1 < n
  · exact Or.inl ⟨⟨k.1, hk⟩, Fin.ext (by simp)⟩
  · exact Or.inr ⟨⟨k.1 - n, by omega⟩, Fin.ext (by simp; omega)⟩
private def sumFinEquiv (n : ℕ) : Fin n ⊕ Fin n ≃ Fin (2 * n) where
  toFun := Sum.elim (idx₁ n) (idx₂ n)
  invFun k := if h : k.1 < n then Sum.inl ⟨k.1, h⟩ else Sum.inr ⟨k.1 - n, by omega⟩
  left_inv x := by
    rcases x with i | i <;> dsimp <;> split_ifs with h
    · rfl
    · simp at h
    · simp at h
    · congr 1; exact Fin.ext (by simp)
  right_inv k := by
    dsimp; split_ifs with h
    · exact Fin.ext (by simp)
    · exact Fin.ext (by simp; omega)

section ConcatPerm
variable {n m : ℕ} {α : Type*}

/-- Concatenation of two `n`-vectors `u, u' : Fin n → α` into `Fin (2 * n) → α`. -/
def concatVec (u u' : Fin n → α) : Fin (2 * n) → α :=
  fun k ↦ if h : k.1 < n then u ⟨k.1, h⟩ else u' ⟨k.1 - n, by omega⟩
theorem concatVec_def (u u' : Fin n → α) (k : Fin (2 * n)) :
    concatVec u u' k = if h : k.1 < n then u ⟨k.1, h⟩ else u' ⟨k.1 - n, by omega⟩ := by rfl
/-- First `n` coordinates of a `2n`-vector. -/
def firstHalf (v : Fin (2 * n) → α) : Fin n → α := fun i ↦ v (idx₁ n i)
theorem firstHalf_def (v : Fin (2 * n) → α) : firstHalf v = fun i ↦ v (idx₁ n i) := by rfl
/-- Last `n` coordinates of a `2n`-vector. -/
def secondHalf (v : Fin (2 * n) → α) : Fin n → α := fun i ↦ v (idx₂ n i)
theorem secondHalf_def (v : Fin (2 * n) → α) : secondHalf v = fun i ↦ v (idx₂ n i) := by rfl
@[simp, grind =] theorem firstHalf_apply (v : Fin (2 * n) → α) (i : Fin n) :
    firstHalf v i = v (idx₁ n i) := by rfl
@[simp, grind =] theorem secondHalf_apply (v : Fin (2 * n) → α) (i : Fin n) :
    secondHalf v i = v (idx₂ n i) := by rfl

@[simp, grind =] theorem concatVec_idx₁ (u u' : Fin n → α) (i : Fin n) :
    concatVec u u' (idx₁ n i) = u i := by
  rw [concatVec_def]; split_ifs with h
  · rfl
  · simp at h
@[simp, grind =] theorem concatVec_idx₂ (u u' : Fin n → α) (i : Fin n) :
    concatVec u u' (idx₂ n i) = u' i := by
  rw [concatVec_def]; split_ifs with h
  · simp at h
  · congr 1; exact Fin.ext (by simp)
@[simp, grind =] theorem firstHalf_concatVec (u u' : Fin n → α) :
    firstHalf (concatVec u u') = u := by ext i; simp
@[simp, grind =] theorem secondHalf_concatVec (u u' : Fin n → α) :
    secondHalf (concatVec u u') = u' := by ext i; simp
@[simp, grind =] theorem concatVec_firstHalf_secondHalf (v : Fin (2 * n) → α) :
    concatVec (firstHalf v) (secondHalf v) = v := by
  ext k; rcases eq_idx₁_or_eq_idx₂ k with ⟨i, rfl⟩ | ⟨i, rfl⟩ <;> simp
theorem concatVec_const (a : α) :
    concatVec (fun _ : Fin n ↦ a) (fun _ : Fin n ↦ a) = fun _ : Fin (2 * n) ↦ a := by
  ext k; rcases eq_idx₁_or_eq_idx₂ k with ⟨i, rfl⟩ | ⟨i, rfl⟩ <;> simp

@[fun_prop] theorem measurable_concatVec [MeasurableSpace α] :
    Measurable fun p : (Fin n → α) × (Fin n → α) ↦ concatVec p.1 p.2 := by
  rw [measurable_pi_iff]; intro k; rcases eq_idx₁_or_eq_idx₂ k with ⟨i, rfl⟩ | ⟨i, rfl⟩
  · rw [show (fun p : (Fin n → α) × (Fin n → α) ↦ concatVec p.1 p.2 (idx₁ n i)) =
        fun p ↦ p.1 i by ext p; simp]; exact (measurable_pi_apply i).comp measurable_fst
  · rw [show (fun p : (Fin n → α) × (Fin n → α) ↦ concatVec p.1 p.2 (idx₂ n i)) =
        fun p ↦ p.2 i by ext p; simp]; exact (measurable_pi_apply i).comp measurable_snd
@[fun_prop] theorem measurable_firstHalf [MeasurableSpace α] :
    Measurable (firstHalf : (Fin (2 * n) → α) → (Fin n → α)) :=
  measurable_pi_iff.mpr fun i ↦ measurable_pi_apply (idx₁ n i)
@[fun_prop] theorem measurable_secondHalf [MeasurableSpace α] :
    Measurable (secondHalf : (Fin (2 * n) → α) → (Fin n → α)) :=
  measurable_pi_iff.mpr fun i ↦ measurable_pi_apply (idx₂ n i)

/-- Measurable equivalence between pairs of `n`-vectors and `2n`-vectors via concatenation. -/
def concatMeasurableEquiv (n : ℕ) (α : Type*) [MeasurableSpace α] :
    ((Fin n → α) × (Fin n → α)) ≃ᵐ (Fin (2 * n) → α) where
  toFun p := concatVec p.1 p.2
  invFun v := (firstHalf v, secondHalf v)
  left_inv p := by simp
  right_inv v := by simp
  measurable_toFun := measurable_concatVec
  measurable_invFun := measurable_firstHalf.prodMk measurable_secondHalf
@[simp, grind =] theorem concatMeasurableEquiv_apply (n : ℕ) (α : Type*) [MeasurableSpace α]
    (p : (Fin n → α) × (Fin n → α)) : concatMeasurableEquiv n α p = concatVec p.1 p.2 := by rfl
@[simp, grind =] theorem concatMeasurableEquiv_symm_apply (n : ℕ) (α : Type*) [MeasurableSpace α]
    (v : Fin (2 * n) → α) : (concatMeasurableEquiv n α).symm v = (firstHalf v, secondHalf v) := by
  rfl

theorem map_concatVec_pi_prod_pi [MeasurableSpace α] (μ₁ μ₂ : Fin n → Measure α)
    [∀ i, SigmaFinite (μ₁ i)] [∀ i, SigmaFinite (μ₂ i)] :
    ((Measure.pi μ₁).prod (Measure.pi μ₂)).map (fun p ↦ concatVec p.1 p.2) =
      Measure.pi (concatVec μ₁ μ₂) := by
  have : ∀ k, SigmaFinite (concatVec μ₁ μ₂ k) := fun k ↦ by
    rcases eq_idx₁_or_eq_idx₂ k with ⟨i, rfl⟩ | ⟨i, rfl⟩
    · rw [concatVec_idx₁]; infer_instance
    · rw [concatVec_idx₂]; infer_instance
  refine (Measure.pi_eq fun s hs ↦ ?_).symm
  rw [Measure.map_apply measurable_concatVec (MeasurableSet.univ_pi hs)]
  have hpre : (fun p : (Fin n → α) × (Fin n → α) ↦ concatVec p.1 p.2) ⁻¹' Set.univ.pi s =
      (Set.univ.pi fun i ↦ s (idx₁ n i)) ×ˢ (Set.univ.pi fun i ↦ s (idx₂ n i)) := by
    ext ⟨u, u'⟩; simp only [mem_preimage, mem_univ_pi, mem_prod]
    exact ⟨fun h ↦ ⟨fun i ↦ by simpa using h (idx₁ n i), fun i ↦ by simpa using h (idx₂ n i)⟩,
      fun ⟨h1, h2⟩ k ↦ by rcases eq_idx₁_or_eq_idx₂ k with ⟨i, rfl⟩ | ⟨i, rfl⟩ <;> simp [h1, h2]⟩
  rw [hpre, Measure.prod_prod, Measure.pi_pi, Measure.pi_pi,
    ← Equiv.prod_comp (sumFinEquiv n) (fun k ↦ concatVec μ₁ μ₂ k (s k)), Fintype.prod_sum_type]
  simp [sumFinEquiv]

/-- Concatenating two independent i.i.d. `n`-sample product measures yields `ν^{⊗ 2n}`. -/
theorem map_concatVec_prod_pi [MeasurableSpace α] (ν : Measure α) [SigmaFinite ν] :
    ((Measure.pi fun _ : Fin n ↦ ν).prod (Measure.pi fun _ : Fin n ↦ ν)).map
        (fun p ↦ concatVec p.1 p.2) = Measure.pi fun _ : Fin (2 * n) ↦ ν := by
  rw [map_concatVec_pi_prod_pi, concatVec_const]

/-- Reindexing an `m`-vector along `π : Equiv.Perm (Fin m)`, sending `i ↦ v (π i)`. -/
def permuteVec (π : Equiv.Perm (Fin m)) (v : Fin m → α) : Fin m → α := fun i ↦ v (π i)
theorem permuteVec_def (π : Equiv.Perm (Fin m)) (v : Fin m → α) :
    permuteVec π v = fun i ↦ v (π i) := by rfl
@[simp, grind =] theorem permuteVec_apply (π : Equiv.Perm (Fin m)) (v : Fin m → α) (i : Fin m) :
    permuteVec π v i = v (π i) := by rfl
@[simp, grind =] theorem permuteVec_one (v : Fin m → α) :
    permuteVec (1 : Equiv.Perm (Fin m)) v = v := by rfl
@[simp, grind =] theorem permuteVec_mul (σ π : Equiv.Perm (Fin m)) (v : Fin m → α) :
    permuteVec σ (permuteVec π v) = permuteVec (π * σ) v := by rfl
@[grind =] theorem permuteVec_inv_self (π : Equiv.Perm (Fin m)) (v : Fin m → α) :
    permuteVec π⁻¹ (permuteVec π v) = v := by ext i; simp
@[grind =] theorem permuteVec_self_inv (π : Equiv.Perm (Fin m)) (v : Fin m → α) :
    permuteVec π (permuteVec π⁻¹ v) = v := by ext i; simp
@[fun_prop] theorem measurable_permuteVec [MeasurableSpace α] (π : Equiv.Perm (Fin m)) :
    Measurable (permuteVec π : (Fin m → α) → (Fin m → α)) :=
  measurable_pi_iff.mpr fun i ↦ measurable_pi_apply (π i)

/-- Measurable equivalence induced on `Fin m → α` by `π : Equiv.Perm (Fin m)`. -/
def permuteMeasurableEquiv (α : Type*) [MeasurableSpace α] (π : Equiv.Perm (Fin m)) :
    (Fin m → α) ≃ᵐ (Fin m → α) where
  toFun := permuteVec π
  invFun := permuteVec π⁻¹
  left_inv := permuteVec_inv_self π
  right_inv := permuteVec_self_inv π
@[simp, grind =] theorem permuteMeasurableEquiv_apply (α : Type*) [MeasurableSpace α]
    (π : Equiv.Perm (Fin m)) (v : Fin m → α) : permuteMeasurableEquiv α π v = permuteVec π v := by
  rfl
@[simp, grind =] theorem permuteMeasurableEquiv_symm_apply (α : Type*) [MeasurableSpace α]
    (π : Equiv.Perm (Fin m)) (v : Fin m → α) :
    (permuteMeasurableEquiv α π).symm v = permuteVec π⁻¹ v := by rfl

theorem map_permuteVec_pi [MeasurableSpace α] (μ : Fin m → Measure α) [∀ i, SigmaFinite (μ i)]
    (π : Equiv.Perm (Fin m)) : (Measure.pi μ).map (permuteVec π) = Measure.pi (permuteVec π μ) := by
  have : ∀ i, SigmaFinite (permuteVec π μ i) := fun i ↦ by rw [permuteVec_apply]; infer_instance
  refine (Measure.pi_eq fun s hs ↦ ?_).symm
  rw [Measure.map_apply (measurable_permuteVec π) (MeasurableSet.univ_pi hs)]
  have hpre : permuteVec π ⁻¹' Set.univ.pi s = Set.univ.pi (fun j ↦ s (π⁻¹ j)) := by
    ext v; simp only [mem_preimage, mem_univ_pi, permuteVec_apply]
    exact ⟨fun h j ↦ by simpa using h (π⁻¹ j), fun h i ↦ by simpa using h (π i)⟩
  rw [hpre, Measure.pi_pi, ← Equiv.prod_comp π (fun j ↦ μ j (s (π⁻¹ j)))]; simp

/-- An i.i.d. product measure is invariant under arbitrary coordinate permutations. -/
theorem map_permuteVec_pi_const [MeasurableSpace α] (ν : Measure α) [SigmaFinite ν]
    (π : Equiv.Perm (Fin m)) :
    (Measure.pi fun _ : Fin m ↦ ν).map (permuteVec π) = Measure.pi fun _ : Fin m ↦ ν := by
  have h : permuteVec π (fun _ : Fin m ↦ ν) = fun _ : Fin m ↦ ν := by ext; simp
  rw [map_permuteVec_pi, h]

end ConcatPerm

/-! ### 2. Type-I, Type-II, and Type-III Symmetric Conditional Priors -/

section SymPriors
variable {n : ℕ} {U V Z : Type*} [MeasurableSpace U] [MeasurableSpace V] [MeasurableSpace Z]

/-- A permutation of `Fin (2 * n)` is Type-I if it preserves every pair `{idx₁ n i, idx₂ n i}`. -/
def IsTypeIPerm (π : Equiv.Perm (Fin (2 * n))) : Prop :=
  ∀ i : Fin n, ({π (idx₁ n i), π (idx₂ n i)} : Set (Fin (2 * n))) = {idx₁ n i, idx₂ n i}
theorem isTypeIPerm_def (π : Equiv.Perm (Fin (2 * n))) : IsTypeIPerm π ↔
    ∀ i : Fin n, ({π (idx₁ n i), π (idx₂ n i)} : Set (Fin (2 * n))) = {idx₁ n i, idx₂ n i} :=
  Iff.rfl
@[simp, grind =] theorem isTypeIPerm_one : IsTypeIPerm (1 : Equiv.Perm (Fin (2 * n))) := fun _ ↦ rfl

theorem IsTypeIPerm.apply_cases {π : Equiv.Perm (Fin (2 * n))} (hπ : IsTypeIPerm π) (i : Fin n) :
    (π (idx₁ n i) = idx₁ n i ∧ π (idx₂ n i) = idx₂ n i) ∨
      (π (idx₁ n i) = idx₂ n i ∧ π (idx₂ n i) = idx₁ n i) := by
  have h1 : π (idx₁ n i) ∈ ({idx₁ n i, idx₂ n i} : Set (Fin (2 * n))) := by rw [← hπ i]; simp
  have h2 : π (idx₂ n i) ∈ ({idx₁ n i, idx₂ n i} : Set (Fin (2 * n))) := by rw [← hπ i]; simp
  have hne : π (idx₁ n i) ≠ π (idx₂ n i) := π.injective.ne (idx₁_ne_idx₂ i i)
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
  · exact absurd (h1.trans h2.symm) hne
  · exact Or.inl ⟨h1, h2⟩
  · exact Or.inr ⟨h1, h2⟩
  · exact absurd (h1.trans h2.symm) hne

theorem IsTypeIPerm.mul {π σ : Equiv.Perm (Fin (2 * n))}
    (hπ : IsTypeIPerm π) (hσ : IsTypeIPerm σ) : IsTypeIPerm (π * σ) := fun i ↦ by
  rcases hσ.apply_cases i with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, h1, h2, hπ i]
  · rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, h1, h2, Set.pair_comm, hπ i]

theorem IsTypeIPerm.inv {π : Equiv.Perm (Fin (2 * n))} (hπ : IsTypeIPerm π) : IsTypeIPerm π⁻¹ := by
  intro i; rcases hπ.apply_cases i with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [π.injective (by simp [h1] : π (π⁻¹ (idx₁ n i)) = π (idx₁ n i)),
      π.injective (by simp [h2] : π (π⁻¹ (idx₂ n i)) = π (idx₂ n i))]
  · rw [π.injective (by simp [h2] : π (π⁻¹ (idx₁ n i)) = π (idx₂ n i)),
      π.injective (by simp [h1] : π (π⁻¹ (idx₂ n i)) = π (idx₁ n i)), Set.pair_comm]

private def swapFun (j : Fin n → Bool) : Fin (2 * n) → Fin (2 * n) :=
  concatVec (fun i ↦ if j i then idx₂ n i else idx₁ n i)
    (fun i ↦ if j i then idx₁ n i else idx₂ n i)
private lemma swapFun_involutive (j : Fin n → Bool) : Function.Involutive (swapFun j) := fun k ↦ by
  rcases eq_idx₁_or_eq_idx₂ k with ⟨i, rfl⟩ | ⟨i, rfl⟩ <;> cases h : j i <;> simp [swapFun, h]

/-- Coordinatewise pair-swap permutation parametrized by `j : Fin n → Bool`. -/
def swapPerm (j : Fin n → Bool) : Equiv.Perm (Fin (2 * n)) :=
  ⟨swapFun j, swapFun j, swapFun_involutive j, swapFun_involutive j⟩
@[simp, grind =] theorem swapPerm_idx₁ (j : Fin n → Bool) (i : Fin n) :
    swapPerm j (idx₁ n i) = if j i then idx₂ n i else idx₁ n i := by
  change swapFun j (idx₁ n i) = _; exact concatVec_idx₁ _ _ i
@[simp, grind =] theorem swapPerm_idx₂ (j : Fin n → Bool) (i : Fin n) :
    swapPerm j (idx₂ n i) = if j i then idx₁ n i else idx₂ n i := by
  change swapFun j (idx₂ n i) = _; exact concatVec_idx₂ _ _ i
@[simp, grind =] theorem swapPerm_false :
    swapPerm (fun _ : Fin n ↦ false) = (1 : Equiv.Perm (Fin (2 * n))) := by
  ext k; rcases eq_idx₁_or_eq_idx₂ k with ⟨i, rfl⟩ | ⟨i, rfl⟩ <;> simp
@[simp, grind =] theorem swapPerm_apply_self (j : Fin n → Bool) (k : Fin (2 * n)) :
    swapPerm j (swapPerm j k) = k := swapFun_involutive j k
@[simp, grind =] theorem swapPerm_mul_self (j : Fin n → Bool) : swapPerm j * swapPerm j = 1 := by
  ext k; simp
@[simp, grind =] theorem swapPerm_inv (j : Fin n → Bool) : (swapPerm j)⁻¹ = swapPerm j := by rfl
theorem swapPerm_mul_swapPerm (j₁ j₂ : Fin n → Bool) :
    swapPerm j₁ * swapPerm j₂ = swapPerm (fun i ↦ bne (j₁ i) (j₂ i)) := by
  ext k; rcases eq_idx₁_or_eq_idx₂ k with ⟨i, rfl⟩ | ⟨i, rfl⟩ <;>
    cases h1 : j₁ i <;> cases h2 : j₂ i <;> simp [h1, h2]
theorem isTypeIPerm_swapPerm (j : Fin n → Bool) : IsTypeIPerm (swapPerm j) := fun i ↦ by
  cases h : j i <;> simp [h, Set.pair_comm]

/-- Bijection between `Fin n → Bool` and the subgroup of Type-I permutations of `Fin (2 * n)`. -/
def swapPermEquiv (n : ℕ) : (Fin n → Bool) ≃ {π : Equiv.Perm (Fin (2 * n)) // IsTypeIPerm π} where
  toFun j := ⟨swapPerm j, isTypeIPerm_swapPerm j⟩
  invFun π i := decide (π.1 (idx₁ n i) = idx₂ n i)
  left_inv j := by ext i; cases h : j i <;> simp [h, idx₁_ne_idx₂]
  right_inv := fun ⟨π, hπ⟩ ↦ by
    ext k; rcases eq_idx₁_or_eq_idx₂ k with ⟨i, rfl⟩ | ⟨i, rfl⟩ <;>
      rcases hπ.apply_cases i with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [h1, h2, idx₁_ne_idx₂]
@[simp, grind =] theorem swapPermEquiv_apply_coe (j : Fin n → Bool) :
    ((swapPermEquiv n j) : Equiv.Perm (Fin (2 * n))) = swapPerm j := by rfl

/-- Type-I symmetry of a conditional prior kernel `Q`: equivariance under Type-I permutations. -/
def IsTypeISymmetric (Q : Kernel (Fin (2 * n) → V) (Fin (2 * n) → U)) : Prop :=
  ∀ π : Equiv.Perm (Fin (2 * n)), IsTypeIPerm π →
    ∀ v : Fin (2 * n) → V, (Q v).map (permuteVec π) = Q (permuteVec π v)
theorem isTypeISymmetric_def (Q : Kernel (Fin (2 * n) → V) (Fin (2 * n) → U)) :
    IsTypeISymmetric Q ↔ ∀ π : Equiv.Perm (Fin (2 * n)), IsTypeIPerm π →
      ∀ v : Fin (2 * n) → V, (Q v).map (permuteVec π) = Q (permuteVec π v) := Iff.rfl

theorem isTypeISymmetric_iff_swapPerm {Q : Kernel (Fin (2 * n) → V) (Fin (2 * n) → U)} :
    IsTypeISymmetric Q ↔ ∀ (j : Fin n → Bool) (v : Fin (2 * n) → V),
      (Q v).map (permuteVec (swapPerm j)) = Q (permuteVec (swapPerm j) v) := by
  refine ⟨fun h j v ↦ h (swapPerm j) (isTypeIPerm_swapPerm j) v, fun h π hπ v ↦ ?_⟩
  let j := (swapPermEquiv n).symm ⟨π, hπ⟩
  have hj : swapPerm j = π := by
    have h0 := congrArg Subtype.val ((swapPermEquiv n).apply_symm_apply ⟨π, hπ⟩)
    rwa [swapPermEquiv_apply_coe] at h0
  rw [← hj]; exact h j v

/-- Type-II symmetry of a conditional prior kernel `Q`: equivariance under all permutations. -/
def IsTypeIISymmetric (Q : Kernel (Fin (2 * n) → V) (Fin (2 * n) → U)) : Prop :=
  ∀ (π : Equiv.Perm (Fin (2 * n))) (v : Fin (2 * n) → V),
    (Q v).map (permuteVec π) = Q (permuteVec π v)
theorem isTypeIISymmetric_def (Q : Kernel (Fin (2 * n) → V) (Fin (2 * n) → U)) :
    IsTypeIISymmetric Q ↔ ∀ (π : Equiv.Perm (Fin (2 * n))) (v : Fin (2 * n) → V),
      (Q v).map (permuteVec π) = Q (permuteVec π v) := Iff.rfl
/-- Type-III symmetry of `Q`: invariance under permutations preserving `v`. -/
def IsTypeIIISymmetric (Q : Kernel ((Fin (2 * n) → V) × Z) (Fin (2 * n) → U)) : Prop :=
  ∀ (π : Equiv.Perm (Fin (2 * n))) (v : Fin (2 * n) → V) (z : Z),
    (∀ i : Fin (2 * n), v i = v (π i)) → (Q (v, z)).map (permuteVec π) = Q (v, z)
theorem isTypeIIISymmetric_def (Q : Kernel ((Fin (2 * n) → V) × Z) (Fin (2 * n) → U)) :
    IsTypeIIISymmetric Q ↔ ∀ (π : Equiv.Perm (Fin (2 * n))) (v : Fin (2 * n) → V) (z : Z),
      (∀ i : Fin (2 * n), v i = v (π i)) → (Q (v, z)).map (permuteVec π) = Q (v, z) := Iff.rfl
variable (n U V) in
/-- The class $\mathcal{Q}_i$ of Type-I symmetric Markov conditional priors. -/
def typeIPriorSet : Set (Kernel (Fin (2 * n) → V) (Fin (2 * n) → U)) :=
  {Q | IsMarkovKernel Q ∧ IsTypeISymmetric Q}
variable (n U V) in
theorem typeIPriorSet_def :
    typeIPriorSet n U V = {Q | IsMarkovKernel Q ∧ IsTypeISymmetric Q} := by rfl
@[simp, grind =] theorem mem_typeIPriorSet {Q : Kernel (Fin (2 * n) → V) (Fin (2 * n) → U)} :
    Q ∈ typeIPriorSet n U V ↔ IsMarkovKernel Q ∧ IsTypeISymmetric Q := Iff.rfl
variable (n U V) in
/-- The class $\mathcal{Q}_{ii}$ of Type-II symmetric Markov conditional priors. -/
def typeIIPriorSet : Set (Kernel (Fin (2 * n) → V) (Fin (2 * n) → U)) :=
  {Q | IsMarkovKernel Q ∧ IsTypeIISymmetric Q}
variable (n U V) in
theorem typeIIPriorSet_def :
    typeIIPriorSet n U V = {Q | IsMarkovKernel Q ∧ IsTypeIISymmetric Q} := by rfl
@[simp, grind =] theorem mem_typeIIPriorSet {Q : Kernel (Fin (2 * n) → V) (Fin (2 * n) → U)} :
    Q ∈ typeIIPriorSet n U V ↔ IsMarkovKernel Q ∧ IsTypeIISymmetric Q := Iff.rfl
theorem IsTypeIISymmetric.isTypeISymmetric {Q : Kernel (Fin (2 * n) → V) (Fin (2 * n) → U)}
    (hQ : IsTypeIISymmetric Q) : IsTypeISymmetric Q := fun π _ v ↦ hQ π v
theorem typeIIPriorSet_subset_typeIPriorSet : typeIIPriorSet n U V ⊆ typeIPriorSet n U V :=
  fun _ ⟨hM, hII⟩ ↦ ⟨hM, hII.isTypeISymmetric⟩
variable (n V) in
/-- Constant i.i.d. product prior `v ↦ Q₀^{⊗ 2n}` on `Fin (2 * n) → U`. -/
def constPiPrior (Q₀ : Measure U) : Kernel (Fin (2 * n) → V) (Fin (2 * n) → U) :=
  Kernel.const (Fin (2 * n) → V) (Measure.pi fun _ : Fin (2 * n) ↦ Q₀)
variable (n V) in
@[simp, grind =] theorem constPiPrior_apply (Q₀ : Measure U) (v : Fin (2 * n) → V) :
    constPiPrior n V Q₀ v = Measure.pi fun _ : Fin (2 * n) ↦ Q₀ := by rfl
instance (Q₀ : Measure U) [IsProbabilityMeasure Q₀] : IsMarkovKernel (constPiPrior n V Q₀) := by
  dsimp [constPiPrior]; infer_instance
theorem isTypeIISymmetric_constPiPrior (Q₀ : Measure U) [SigmaFinite Q₀] :
    IsTypeIISymmetric (constPiPrior n V Q₀) :=
  fun π _ ↦ by simp only [constPiPrior_apply]; exact map_permuteVec_pi_const Q₀ π
/-- Finite-group symmetrization of `K` over the `2^n` Type-I pair-swap permutations. -/
def symmetrizeTypeI (K : Kernel (Fin (2 * n) → V) (Fin (2 * n) → U)) :
    Kernel (Fin (2 * n) → V) (Fin (2 * n) → U) where
  toFun v := ((2 : ℝ≥0∞) ^ n)⁻¹ •
    ∑ j : Fin n → Bool, (K (permuteVec (swapPerm j) v)).map (permuteVec (swapPerm j))
  measurable' := Measure.measurable_of_measurable_coe _ fun s hs ↦ by
    rw [show (fun v ↦ (((2 : ℝ≥0∞) ^ n)⁻¹ •
        ∑ j : Fin n → Bool, (K (permuteVec (swapPerm j) v)).map (permuteVec (swapPerm j))) s) =
        fun v ↦ ((2 : ℝ≥0∞) ^ n)⁻¹ * ∑ j : Fin n → Bool,
          K (permuteVec (swapPerm j) v) (permuteVec (swapPerm j) ⁻¹' s) by
      ext v; simp [smul_apply, sum_apply, Measure.map_apply (measurable_permuteVec _) hs]]
    exact measurable_const.mul (Finset.measurable_sum _ fun j _ ↦
      (K.measurable_coe (measurable_permuteVec _ hs)).comp (measurable_permuteVec _))
@[simp, grind =] theorem symmetrizeTypeI_apply (K : Kernel (Fin (2 * n) → V) (Fin (2 * n) → U))
    (v : Fin (2 * n) → V) : symmetrizeTypeI K v = ((2 : ℝ≥0∞) ^ n)⁻¹ •
      ∑ j : Fin n → Bool, (K (permuteVec (swapPerm j) v)).map (permuteVec (swapPerm j)) := by rfl
instance (K : Kernel (Fin (2 * n) → V) (Fin (2 * n) → U)) [IsMarkovKernel K] :
    IsMarkovKernel (symmetrizeTypeI K) where
  isProbabilityMeasure v := ⟨by
    simp only [symmetrizeTypeI_apply, smul_apply, sum_apply, smul_eq_mul,
      Measure.map_apply (measurable_permuteVec _) MeasurableSet.univ, preimage_univ, measure_univ,
      Finset.sum_const, Finset.card_univ, Fintype.card_pi, Fintype.card_bool, Finset.prod_const,
      Fintype.card_fin, nsmul_eq_mul, mul_one, Nat.cast_pow, Nat.cast_ofNat]
    exact ENNReal.inv_mul_cancel (pow_ne_zero n two_ne_zero)
      (ENNReal.pow_ne_top ENNReal.ofNat_ne_top)⟩

theorem isTypeISymmetric_symmetrizeTypeI (K : Kernel (Fin (2 * n) → V) (Fin (2 * n) → U)) :
    IsTypeISymmetric (symmetrizeTypeI K) := by
  rw [isTypeISymmetric_iff_swapPerm]; intro j₀ v; refine Measure.ext fun s hs ↦ ?_
  rw [Measure.map_apply (measurable_permuteVec _) hs]
  simp only [symmetrizeTypeI_apply, smul_apply, sum_apply, smul_eq_mul]; congr 1
  let e : (Fin n → Bool) ≃ (Fin n → Bool) :=
    { toFun := fun j i ↦ bne (j i) (j₀ i), invFun := fun j i ↦ bne (j i) (j₀ i)
      left_inv := fun j ↦ by ext i; dsimp; cases j i <;> cases j₀ i <;> rfl
      right_inv := fun j ↦ by ext i; dsimp; cases j i <;> cases j₀ i <;> rfl }
  rw [← Equiv.sum_comp e]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Measure.map_apply (measurable_permuteVec _) (measurable_permuteVec _ hs),
    Measure.map_apply (measurable_permuteVec _) hs]
  have h1 : permuteVec (swapPerm j) (permuteVec (swapPerm j₀) v) =
      permuteVec (swapPerm (e j)) v := by
    rw [permuteVec_mul, swapPerm_mul_swapPerm]
    congr 2; ext i; dsimp [e]; cases j i <;> cases j₀ i <;> rfl
  have h2 : permuteVec (swapPerm (e j)) ⁻¹' (permuteVec (swapPerm j₀) ⁻¹' s) =
      permuteVec (swapPerm j) ⁻¹' s := by
    ext u; simp only [mem_preimage, permuteVec_mul, swapPerm_mul_swapPerm]
    rw [show swapPerm (fun i ↦ bne (e j i) (j₀ i)) = swapPerm j by
      congr 1; ext i; dsimp [e]; cases j i <;> cases j₀ i <;> rfl]
  rw [h1, h2]

@[simp] theorem symmetrizeTypeI_eq_self {Q : Kernel (Fin (2 * n) → V) (Fin (2 * n) → U)}
    (hQ : IsTypeISymmetric Q) : symmetrizeTypeI Q = Q := by
  ext v s hs; simp only [symmetrizeTypeI_apply, smul_apply, sum_apply, smul_eq_mul]
  have hterm : ∀ j : Fin n → Bool,
      ((Q (permuteVec (swapPerm j) v)).map (permuteVec (swapPerm j))) s = Q v s := fun j ↦ by
    rw [← hQ (swapPerm j) (isTypeIPerm_swapPerm j) v,
      Measure.map_map (measurable_permuteVec _) (measurable_permuteVec _),
      show (permuteVec (swapPerm j) : (Fin (2 * n) → U) → Fin (2 * n) → U) ∘
        permuteVec (swapPerm j) = id by ext u k; simp, Measure.map_id]
  simp only [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_pi, Fintype.card_bool,
    Finset.prod_const, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat, ← mul_assoc]
  rw [ENNReal.inv_mul_cancel (pow_ne_zero n two_ne_zero)
    (ENNReal.pow_ne_top ENNReal.ofNat_ne_top), one_mul]

/-- Finite-group symmetrization of `K` over all `(2 * n)!` permutations of `Fin (2 * n)`. -/
def symmetrizeTypeII (K : Kernel (Fin (2 * n) → V) (Fin (2 * n) → U)) :
    Kernel (Fin (2 * n) → V) (Fin (2 * n) → U) where
  toFun v := ((Fintype.card (Equiv.Perm (Fin (2 * n))) : ℝ≥0∞))⁻¹ •
    ∑ π : Equiv.Perm (Fin (2 * n)), (K (permuteVec π v)).map (permuteVec π⁻¹)
  measurable' := Measure.measurable_of_measurable_coe _ fun s hs ↦ by
    rw [show (fun v ↦ (((Fintype.card (Equiv.Perm (Fin (2 * n))) : ℝ≥0∞))⁻¹ •
        ∑ π : Equiv.Perm (Fin (2 * n)), (K (permuteVec π v)).map (permuteVec π⁻¹)) s) =
        fun v ↦ ((Fintype.card (Equiv.Perm (Fin (2 * n))) : ℝ≥0∞))⁻¹ *
          ∑ π : Equiv.Perm (Fin (2 * n)), K (permuteVec π v) (permuteVec π⁻¹ ⁻¹' s) by
      ext v; simp [smul_apply, sum_apply, Measure.map_apply (measurable_permuteVec _) hs]]
    exact measurable_const.mul (Finset.measurable_sum _ fun π _ ↦
      (K.measurable_coe (measurable_permuteVec _ hs)).comp (measurable_permuteVec _))
@[simp, grind =] theorem symmetrizeTypeII_apply (K : Kernel (Fin (2 * n) → V) (Fin (2 * n) → U))
    (v : Fin (2 * n) → V) : symmetrizeTypeII K v =
      ((Fintype.card (Equiv.Perm (Fin (2 * n))) : ℝ≥0∞))⁻¹ •
        ∑ π : Equiv.Perm (Fin (2 * n)), (K (permuteVec π v)).map (permuteVec π⁻¹) := by rfl
instance (K : Kernel (Fin (2 * n) → V) (Fin (2 * n) → U)) [IsMarkovKernel K] :
    IsMarkovKernel (symmetrizeTypeII K) where
  isProbabilityMeasure v := ⟨by
    simp only [symmetrizeTypeII_apply, smul_apply, sum_apply, smul_eq_mul,
      Measure.map_apply (measurable_permuteVec _) MeasurableSet.univ, preimage_univ, measure_univ,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    exact ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
      (ENNReal.natCast_ne_top _)⟩

theorem isTypeIISymmetric_symmetrizeTypeII (K : Kernel (Fin (2 * n) → V) (Fin (2 * n) → U)) :
    IsTypeIISymmetric (symmetrizeTypeII K) := by
  intro σ v; refine Measure.ext fun s hs ↦ ?_
  rw [Measure.map_apply (measurable_permuteVec _) hs]
  simp only [symmetrizeTypeII_apply, smul_apply, sum_apply, smul_eq_mul]; congr 1
  rw [← Equiv.sum_comp (Equiv.mulLeft σ)]; refine Finset.sum_congr rfl fun π _ ↦ ?_
  dsimp; rw [Measure.map_apply (measurable_permuteVec _) (measurable_permuteVec _ hs),
    Measure.map_apply (measurable_permuteVec _) hs, permuteVec_mul,
    show permuteVec (σ * π)⁻¹ ⁻¹' (permuteVec σ ⁻¹' s) = permuteVec π⁻¹ ⁻¹' s by
      ext u; simp [permuteVec_mul, mul_inv_rev]]

@[simp] theorem symmetrizeTypeII_eq_self {Q : Kernel (Fin (2 * n) → V) (Fin (2 * n) → U)}
    (hQ : IsTypeIISymmetric Q) : symmetrizeTypeII Q = Q := by
  ext v s hs; simp only [symmetrizeTypeII_apply, smul_apply, sum_apply, smul_eq_mul]
  have hterm : ∀ π : Equiv.Perm (Fin (2 * n)),
      ((Q (permuteVec π v)).map (permuteVec π⁻¹)) s = Q v s := fun π ↦ by
    rw [← hQ π v, Measure.map_map (measurable_permuteVec _) (measurable_permuteVec _),
      show (permuteVec π⁻¹ : (Fin (2 * n) → U) → Fin (2 * n) → U) ∘ permuteVec π = id by
        ext u k; simp, Measure.map_id]
  simp only [hterm, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc]
  rw [ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
    (ENNReal.natCast_ne_top _), one_mul]

end SymPriors

/-! ### 3. Single-Step and Two-Step Supervised Learning Models -/

private def vecProductKernel {A B C : Type*} {m : ℕ} [MeasurableSpace A] [MeasurableSpace B]
    [MeasurableSpace C] (κ : Kernel (A × C) B) [IsMarkovKernel κ] :
    Kernel ((Fin m → A) × C) (Fin m → B) where
  toFun p := Measure.pi fun i : Fin m ↦ κ (p.1 i, p.2)
  measurable' := by
    let ν : Fin m → (Fin m → A) × C → ProbabilityMeasure B :=
      fun i p ↦ ⟨κ (p.1 i, p.2), inferInstance⟩
    have hm := TauCeti.MeasureTheory.measurable_probabilityMeasure_pi_toMeasure ν
      fun i ↦ (κ.measurable.comp (by fun_prop)).subtype_mk
    rwa [show (fun ω : (Fin m → A) × C ↦ (ProbabilityMeasure.pi fun i ↦ ν i ω).toMeasure) =
      fun p ↦ Measure.pi fun i ↦ κ (p.1 i, p.2) from
        funext fun _ ↦ ProbabilityMeasure.toMeasure_pi _] at hm

section LearningModels
variable {X W U We Wd Ω : Type*} {n K : ℕ}
  [MeasurableSpace X] [MeasurableSpace W] [MeasurableSpace U]
  [MeasurableSpace We] [MeasurableSpace Wd] [MeasurableSpace Ω]

/-- Expected 0-1 classification loss $\ell(z, w)$ of a stochastic predictor `pred` on `z = (x, y)`.
-/
def predLoss (pred : Kernel (X × W) (Fin K)) (z : X × Fin K) (w : W) : ℝ :=
  ∫ yhat : Fin K, (if z.2 ≠ yhat then (1 : ℝ) else 0) ∂(pred (z.1, w))
theorem predLoss_def (pred : Kernel (X × W) (Fin K)) (z : X × Fin K) (w : W) :
    predLoss pred z w = ∫ yhat : Fin K, (if z.2 ≠ yhat then (1 : ℝ) else 0) ∂(pred (z.1, w)) := by
  rfl
theorem predLoss_eq_measureReal_compl (pred : Kernel (X × W) (Fin K))
    (z : X × Fin K) (w : W) : predLoss pred z w = (pred (z.1, w)).real ({z.2}ᶜ) := by
  rw [predLoss_def, show (fun yhat : Fin K ↦ if z.2 ≠ yhat then (1 : ℝ) else 0) =
      ({z.2}ᶜ : Set (Fin K)).indicator (fun _ ↦ (1 : ℝ)) by ext; simp [Set.indicator, eq_comm],
    integral_indicator_const _ (MeasurableSet.of_discrete), smul_eq_mul, mul_one]
theorem predLoss_nonneg (pred : Kernel (X × W) (Fin K)) (z : X × Fin K) (w : W) :
    0 ≤ predLoss pred z w := integral_nonneg fun _ ↦ by split_ifs <;> norm_num
theorem predLoss_le_one (pred : Kernel (X × W) (Fin K)) [IsMarkovKernel pred]
    (z : X × Fin K) (w : W) : predLoss pred z w ≤ 1 :=
  (predLoss_eq_measureReal_compl pred z w).trans_le
    ((measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ)
@[fun_prop] theorem measurable_predLoss (pred : Kernel (X × W) (Fin K)) [IsMarkovKernel pred] :
    Measurable fun zw : (X × Fin K) × W ↦ predLoss pred zw.1 zw.2 := by
  rw [show (fun zw : (X × Fin K) × W ↦ predLoss pred zw.1 zw.2) = fun zw ↦ ∑ yhat : Fin K,
      (pred (zw.1.1, zw.2)).real {yhat} * (if zw.1.2 ≠ yhat then (1 : ℝ) else 0) by
    ext zw; rw [predLoss_def, integral_fintype Integrable.of_finite]; simp [smul_eq_mul]]
  refine Finset.measurable_sum _ fun yhat _ ↦ (ENNReal.measurable_toReal.comp
    ((pred.measurable_coe (measurableSet_singleton yhat)).comp (by fun_prop))).mul
      ((measurable_of_countable fun y : Fin K ↦ if y ≠ yhat then (1 : ℝ) else 0).comp
        measurable_fst.snd)

/-- Product measure $\mu^{\otimes n}$ of an i.i.d. dataset of size `n`. -/
def sampleMeasure {Z : Type*} [MeasurableSpace Z] (μ : Measure Z) (n : ℕ) : Measure (Fin n → Z) :=
  Measure.pi fun _ : Fin n ↦ μ
theorem sampleMeasure_def {Z : Type*} [MeasurableSpace Z] (μ : Measure Z) (n : ℕ) :
    sampleMeasure μ n = Measure.pi fun _ : Fin n ↦ μ := by rfl
instance {Z : Type*} [MeasurableSpace Z] (μ : Measure Z) [IsProbabilityMeasure μ] (n : ℕ) :
    IsProbabilityMeasure (sampleMeasure μ n) := by dsimp [sampleMeasure]; infer_instance

/-- Empirical risk $\hat{\mathcal{L}}(s, w) = \frac{1}{n} \sum_{i=1}^n \ell(z_i, w)$. -/
def empiricalRisk (pred : Kernel (X × W) (Fin K)) (s : Fin n → X × Fin K) (w : W) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i : Fin n, predLoss pred (s i) w
theorem empiricalRisk_def (pred : Kernel (X × W) (Fin K)) (s : Fin n → X × Fin K) (w : W) :
    empiricalRisk pred s w = (n : ℝ)⁻¹ * ∑ i : Fin n, predLoss pred (s i) w := by rfl
/-- Population risk $\mathcal{L}(w) = \mathbb{E}_{Z \sim \mu}[\ell(Z, w)]$. -/
def populationRisk (μ : Measure (X × Fin K)) (pred : Kernel (X × W) (Fin K)) (w : W) : ℝ :=
  ∫ z, predLoss pred z w ∂μ
theorem populationRisk_def (μ : Measure (X × Fin K)) (pred : Kernel (X × W) (Fin K)) (w : W) :
    populationRisk μ pred w = ∫ z, predLoss pred z w ∂μ := by rfl
/-- Generalization error $\mathrm{gen}(s, w) = \mathcal{L}(w) - \hat{\mathcal{L}}(s, w)$. -/
def genError (μ : Measure (X × Fin K)) (pred : Kernel (X × W) (Fin K))
    (s : Fin n → X × Fin K) (w : W) : ℝ := populationRisk μ pred w - empiricalRisk pred s w
theorem genError_def (μ : Measure (X × Fin K)) (pred : Kernel (X × W) (Fin K))
    (s : Fin n → X × Fin K) (w : W) :
    genError μ pred s w = populationRisk μ pred w - empiricalRisk pred s w := by rfl

theorem empiricalRisk_nonneg (pred : Kernel (X × W) (Fin K)) (s : Fin n → X × Fin K) (w : W) :
    0 ≤ empiricalRisk pred s w :=
  mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n))
    (Finset.sum_nonneg fun i _ ↦ predLoss_nonneg pred (s i) w)
theorem empiricalRisk_le_one (pred : Kernel (X × W) (Fin K)) [IsMarkovKernel pred]
    (s : Fin n → X × Fin K) (w : W) : empiricalRisk pred s w ≤ 1 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [empiricalRisk]
  · rw [empiricalRisk_def]
    exact (mul_le_mul_of_nonneg_left
      ((Finset.sum_le_sum fun i _ ↦ predLoss_le_one pred (s i) w).trans_eq (by simp))
      (inv_nonneg.mpr (Nat.cast_nonneg n))).trans_eq (inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hn.ne'))
theorem integrable_predLoss (μ : Measure (X × Fin K)) [IsFiniteMeasure μ]
    (pred : Kernel (X × W) (Fin K)) [IsMarkovKernel pred] (w : W) :
    Integrable (fun z ↦ predLoss pred z w) μ :=
  Integrable.mono' (integrable_const (1 : ℝ)) (Measurable.aestronglyMeasurable (by fun_prop))
    (Filter.Eventually.of_forall fun z ↦ by
      rw [Real.norm_of_nonneg (predLoss_nonneg pred z w)]; exact predLoss_le_one pred z w)
theorem populationRisk_nonneg (μ : Measure (X × Fin K)) (pred : Kernel (X × W) (Fin K)) (w : W) :
    0 ≤ populationRisk μ pred w := integral_nonneg fun z ↦ predLoss_nonneg pred z w
theorem populationRisk_le_one (μ : Measure (X × Fin K)) [IsProbabilityMeasure μ]
    (pred : Kernel (X × W) (Fin K)) [IsMarkovKernel pred] (w : W) :
    populationRisk μ pred w ≤ 1 :=
  (integral_mono (integrable_predLoss μ pred w) (integrable_const 1)
    fun z ↦ predLoss_le_one pred z w).trans_eq (by simp)
theorem abs_genError_le_one (μ : Measure (X × Fin K)) [IsProbabilityMeasure μ]
    (pred : Kernel (X × W) (Fin K)) [IsMarkovKernel pred] (s : Fin n → X × Fin K) (w : W) :
    |genError μ pred s w| ≤ 1 := by
  rw [genError_def, abs_le]
  exact ⟨by linarith [populationRisk_nonneg μ pred w, empiricalRisk_le_one pred s w],
    by linarith [populationRisk_le_one μ pred w, empiricalRisk_nonneg pred s w]⟩

@[fun_prop] theorem measurable_empiricalRisk (pred : Kernel (X × W) (Fin K)) [IsMarkovKernel pred] :
    Measurable fun sw : (Fin n → X × Fin K) × W ↦ empiricalRisk pred sw.1 sw.2 := by
  rw [show (fun sw : (Fin n → X × Fin K) × W ↦ empiricalRisk pred sw.1 sw.2) =
      fun sw ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, predLoss pred (sw.1 i) sw.2 by ext; rfl]
  fun_prop
@[fun_prop] theorem measurable_populationRisk (μ : Measure (X × Fin K)) [SigmaFinite μ]
    (pred : Kernel (X × W) (Fin K)) [IsMarkovKernel pred] : Measurable (populationRisk μ pred) :=
  ((measurable_predLoss pred).stronglyMeasurable.integral_prod_left' (μ := μ)).measurable
@[fun_prop] theorem measurable_genError (μ : Measure (X × Fin K)) [SigmaFinite μ]
    (pred : Kernel (X × W) (Fin K)) [IsMarkovKernel pred] :
    Measurable fun sw : (Fin n → X × Fin K) × W ↦ genError μ pred sw.1 sw.2 :=
  ((measurable_populationRisk μ pred).comp measurable_snd).sub (measurable_empiricalRisk pred)

theorem integrable_empiricalRisk {P : Measure Ω} [IsFiniteMeasure P]
    (pred : Kernel (X × W) (Fin K)) [IsMarkovKernel pred]
    {fs : Ω → Fin n → X × Fin K} {fw : Ω → W} (hs : Measurable fs) (hw : Measurable fw) :
    Integrable (fun ω ↦ empiricalRisk pred (fs ω) (fw ω)) P :=
  Integrable.mono' (integrable_const (1 : ℝ)) (Measurable.aestronglyMeasurable (by fun_prop))
    (Filter.Eventually.of_forall fun _ ↦ by
      rw [Real.norm_of_nonneg (empiricalRisk_nonneg pred _ _)]; exact empiricalRisk_le_one pred _ _)
theorem integrable_populationRisk {P : Measure Ω} [IsFiniteMeasure P] (μ : Measure (X × Fin K))
    [IsProbabilityMeasure μ] (pred : Kernel (X × W) (Fin K)) [IsMarkovKernel pred]
    {fw : Ω → W} (hw : Measurable fw) :
    Integrable (fun ω ↦ populationRisk μ pred (fw ω)) P :=
  Integrable.mono' (integrable_const (1 : ℝ)) (Measurable.aestronglyMeasurable (by fun_prop))
    (Filter.Eventually.of_forall fun _ ↦ by
      rw [Real.norm_of_nonneg (populationRisk_nonneg μ pred _)]
      exact populationRisk_le_one μ pred _)
theorem integrable_genError {P : Measure Ω} [IsFiniteMeasure P] (μ : Measure (X × Fin K))
    [IsProbabilityMeasure μ] (pred : Kernel (X × W) (Fin K)) [IsMarkovKernel pred]
    {fs : Ω → Fin n → X × Fin K} {fw : Ω → W} (hs : Measurable fs) (hw : Measurable fw) :
    Integrable (fun ω ↦ genError μ pred (fs ω) (fw ω)) P :=
  (integrable_populationRisk μ pred hw).sub (integrable_empiricalRisk pred hs hw)

/-- For `0 < n`, expected empirical risk over `sampleMeasure μ n` equals population risk. -/
theorem integral_empiricalRisk_eq_populationRisk (μ : Measure (X × Fin K)) [IsProbabilityMeasure μ]
    (pred : Kernel (X × W) (Fin K)) [IsMarkovKernel pred] (hn : 0 < n) (w : W) :
    ∫ s, empiricalRisk pred s w ∂(sampleMeasure μ n) = populationRisk μ pred w := by
  simp_rw [empiricalRisk_def]
  have hint : ∀ i ∈ (Finset.univ : Finset (Fin n)),
      Integrable (fun s : Fin n → X × Fin K ↦ predLoss pred (s i) w) (sampleMeasure μ n) :=
    fun i _ ↦ Integrable.mono' (integrable_const (1 : ℝ))
      (Measurable.aestronglyMeasurable (by fun_prop)) (Filter.Eventually.of_forall fun s ↦ by
        rw [Real.norm_of_nonneg (predLoss_nonneg pred (s i) w)]; exact predLoss_le_one pred (s i) w)
  rw [integral_const_mul, integral_finsetSum Finset.univ hint]
  have coord : ∀ i : Fin n,
      ∫ s, predLoss pred (s i) w ∂(sampleMeasure μ n) = populationRisk μ pred w := fun i ↦ by
    have hmp := MeasureTheory.measurePreserving_eval (fun _ : Fin n ↦ μ) i
    have hm := integral_map (μ := Measure.pi fun _ : Fin n ↦ μ) (φ := Function.eval i)
      (f := fun z : X × Fin K ↦ predLoss pred z w) (measurable_pi_apply i).aemeasurable
      (Measurable.aestronglyMeasurable (by fun_prop))
    rw [hmp.map_eq] at hm; rw [sampleMeasure_def, populationRisk_def]; exact hm.symm
  simp only [coord, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc]
  rw [inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hn.ne'), one_mul]

/-- The $2n$-fold conditional prediction kernel $P_{\hat{Y}|X, W}^{\otimes 2n}$. -/
def predVecKernel (pred : Kernel (X × W) (Fin K)) [IsMarkovKernel pred] :
    Kernel ((Fin (2 * n) → X) × W) (Fin (2 * n) → Fin K) := vecProductKernel pred
@[simp, grind =] theorem predVecKernel_apply (pred : Kernel (X × W) (Fin K)) [IsMarkovKernel pred]
    (x2n : Fin (2 * n) → X) (w : W) :
    predVecKernel pred (x2n, w) = Measure.pi fun i : Fin (2 * n) ↦ pred (x2n i, w) := by rfl
instance (pred : Kernel (X × W) (Fin K)) [IsMarkovKernel pred] :
    IsMarkovKernel (predVecKernel (n := n) pred) :=
  ⟨fun _ ↦ by rw [predVecKernel_apply]; infer_instance⟩
theorem map_permuteVec_predVecKernel (pred : Kernel (X × W) (Fin K)) [IsMarkovKernel pred]
    (π : Equiv.Perm (Fin (2 * n))) (x2n : Fin (2 * n) → X) (w : W) :
    (predVecKernel pred (x2n, w)).map (permuteVec π) =
      predVecKernel pred (permuteVec π x2n, w) := by
  simp only [predVecKernel_apply]; exact map_permuteVec_pi (fun i ↦ pred (x2n i, w)) π

/-- Empirical-risk difference between `s'` and `s` as an expectation under `predVecKernel`. -/
theorem empiricalRisk_sub_eq_integral_predVecKernel (pred : Kernel (X × W) (Fin K))
    [IsMarkovKernel pred] (s s' : Fin n → X × Fin K) (w : W) :
    empiricalRisk pred s' w - empiricalRisk pred s w =
      ∫ yhat2n, (n : ℝ)⁻¹ * ∑ i : Fin n,
        ((if (s' i).2 ≠ yhat2n (idx₂ n i) then (1 : ℝ) else 0) -
          (if (s i).2 ≠ yhat2n (idx₁ n i) then (1 : ℝ) else 0))
        ∂(predVecKernel pred (concatVec (fun i ↦ (s i).1) (fun i ↦ (s' i).1), w)) := by
  let μ2n : Fin (2 * n) → Measure (Fin K) :=
    fun k ↦ pred (concatVec (fun i ↦ (s i).1) (fun i ↦ (s' i).1) k, w)
  change empiricalRisk pred s' w - empiricalRisk pred s w =
    ∫ yhat2n, (n : ℝ)⁻¹ * ∑ i : Fin n, _ ∂(Measure.pi μ2n)
  rw [integral_const_mul, integral_finsetSum Finset.univ fun _ _ ↦ Integrable.of_finite]
  have coord (k : Fin (2 * n)) (y₀ : Fin K) :
      ∫ a, (if y₀ ≠ a k then (1 : ℝ) else 0) ∂(Measure.pi μ2n) =
        ∫ yhat, (if y₀ ≠ yhat then (1 : ℝ) else 0) ∂(μ2n k) := by
    have hmp := MeasureTheory.measurePreserving_eval μ2n k
    have hm := integral_map (μ := Measure.pi μ2n) (φ := Function.eval k)
      (f := fun yhat : Fin K ↦ if y₀ ≠ yhat then (1 : ℝ) else 0)
      (measurable_pi_apply _).aemeasurable Integrable.of_finite.aestronglyMeasurable
    rw [hmp.map_eq] at hm; exact hm.symm
  have hterm : ∀ i : Fin n, ∫ yhat2n : Fin (2 * n) → Fin K,
      ((if (s' i).2 ≠ yhat2n (idx₂ n i) then (1 : ℝ) else 0) -
        (if (s i).2 ≠ yhat2n (idx₁ n i) then (1 : ℝ) else 0)) ∂(Measure.pi μ2n) =
      predLoss pred (s' i) w - predLoss pred (s i) w := fun i ↦ by
    rw [integral_sub Integrable.of_finite Integrable.of_finite, coord, coord]
    simp [μ2n, predLoss_def]
  simp only [hterm, Finset.sum_sub_distrib, mul_sub, empiricalRisk_def]

/-- Joint training-sample and model law $P_{S, W} = \mu^{\otimes n} \otimes_{\mathrm{m}} P_{W|S}$.
-/
def trainModelMeasure (μ : Measure (X × Fin K)) (alg : Kernel (Fin n → X × Fin K) W) :
    Measure ((Fin n → X × Fin K) × W) := sampleMeasure μ n ⊗ₘ alg
theorem trainModelMeasure_def (μ : Measure (X × Fin K)) (alg : Kernel (Fin n → X × Fin K) W) :
    trainModelMeasure μ alg = sampleMeasure μ n ⊗ₘ alg := by rfl
instance (μ : Measure (X × Fin K)) [IsProbabilityMeasure μ]
    (alg : Kernel (Fin n → X × Fin K) W) [IsMarkovKernel alg] :
    IsProbabilityMeasure (trainModelMeasure μ alg) := by dsimp [trainModelMeasure]; infer_instance

/-- Joint ghost-sample, training-sample, and model law $P_{S'} \otimes P_{S, W}$. -/
def ghostTrainModelMeasure (μ : Measure (X × Fin K)) (alg : Kernel (Fin n → X × Fin K) W) :
    Measure ((Fin n → X × Fin K) × ((Fin n → X × Fin K) × W)) :=
  (sampleMeasure μ n).prod (trainModelMeasure μ alg)
theorem ghostTrainModelMeasure_def (μ : Measure (X × Fin K)) (alg : Kernel (Fin n → X × Fin K) W) :
    ghostTrainModelMeasure μ alg = (sampleMeasure μ n).prod (trainModelMeasure μ alg) := by rfl
instance (μ : Measure (X × Fin K)) [IsProbabilityMeasure μ]
    (alg : Kernel (Fin n → X × Fin K) W) [IsMarkovKernel alg] :
    IsProbabilityMeasure (ghostTrainModelMeasure μ alg) := by
  dsimp [ghostTrainModelMeasure]; infer_instance

theorem integral_genError_eq_integral_empiricalRisk_sub (μ : Measure (X × Fin K))
    [IsProbabilityMeasure μ] (alg : Kernel (Fin n → X × Fin K) W) [IsMarkovKernel alg]
    (pred : Kernel (X × W) (Fin K)) [IsMarkovKernel pred] (hn : 0 < n) :
    ∫ sw, genError μ pred sw.1 sw.2 ∂(trainModelMeasure μ alg) =
      ∫ q, (empiricalRisk pred q.1 q.2.2 - empiricalRisk pred q.2.1 q.2.2)
        ∂(ghostTrainModelMeasure μ alg) := by
  have hi : Integrable (fun q : (Fin n → X × Fin K) × ((Fin n → X × Fin K) × W) ↦
      empiricalRisk pred q.1 q.2.2 - empiricalRisk pred q.2.1 q.2.2)
      ((sampleMeasure μ n).prod (trainModelMeasure μ alg)) :=
    (integrable_empiricalRisk pred measurable_fst measurable_snd.snd).sub
      (integrable_empiricalRisk pred measurable_snd.fst measurable_snd.snd)
  rw [ghostTrainModelMeasure_def, integral_prod_symm _ hi]
  refine integral_congr_ae (Filter.Eventually.of_forall fun sw ↦ ?_)
  dsimp
  have hs1 : Integrable (fun x : Fin n → X × Fin K ↦ empiricalRisk pred x sw.2)
      (sampleMeasure μ n) := integrable_empiricalRisk pred measurable_id measurable_const
  rw [integral_sub hs1 (integrable_const _), integral_empiricalRisk_eq_populationRisk μ pred hn
    sw.2, integral_const, probReal_univ, smul_eq_mul, one_mul, genError_def]

/-- Feature marginal $\mu_X$ of $\mu$ on `X`. -/
def featureMarginal {Y : Type*} [MeasurableSpace Y] (μ : Measure (X × Y)) : Measure X :=
  μ.map Prod.fst
theorem featureMarginal_def {Y : Type*} [MeasurableSpace Y] (μ : Measure (X × Y)) :
    featureMarginal μ = μ.map Prod.fst := by rfl
instance {Y : Type*} [MeasurableSpace Y] (μ : Measure (X × Y)) [IsProbabilityMeasure μ] :
    IsProbabilityMeasure (featureMarginal μ) := by dsimp [featureMarginal]; infer_instance
/-- Label marginal $\mu_Y$ of $\mu$ on `Fin K`. -/
def labelMarginal (μ : Measure (X × Fin K)) : Measure (Fin K) := μ.map Prod.snd
theorem labelMarginal_def (μ : Measure (X × Fin K)) : labelMarginal μ = μ.map Prod.snd := by rfl
instance (μ : Measure (X × Fin K)) [IsProbabilityMeasure μ] :
    IsProbabilityMeasure (labelMarginal μ) := by dsimp [labelMarginal]; infer_instance
/-- Product label measure $\mu_Y^{\otimes m}$ on `Fin m → Fin K`. -/
def labelVecMeasure (μ : Measure (X × Fin K)) (m : ℕ) : Measure (Fin m → Fin K) :=
  Measure.pi fun _ : Fin m ↦ labelMarginal μ
theorem labelVecMeasure_def (μ : Measure (X × Fin K)) (m : ℕ) :
    labelVecMeasure μ m = Measure.pi fun _ : Fin m ↦ labelMarginal μ := by rfl
instance (μ : Measure (X × Fin K)) [IsProbabilityMeasure μ] (m : ℕ) :
    IsProbabilityMeasure (labelVecMeasure μ m) := by dsimp [labelVecMeasure]; infer_instance

/-- Conditional feature probability measure $P_{X|Y=y}$ on `X`. -/
def condFeatureGivenLabel (μ : Measure (X × Fin K)) (y : Fin K) : Measure X := by
  classical
  exact if μ (Set.univ ×ˢ {y}) ≠ 0 then (ProbabilityTheory.cond μ (Set.univ ×ˢ {y})).map Prod.fst
    else μ.map Prod.fst
theorem condFeatureGivenLabel_def (μ : Measure (X × Fin K)) (y : Fin K) :
    condFeatureGivenLabel μ y = if μ (Set.univ ×ˢ {y}) ≠ 0 then
      (ProbabilityTheory.cond μ (Set.univ ×ˢ {y})).map Prod.fst else μ.map Prod.fst := by
  classical rfl
instance (μ : Measure (X × Fin K)) [IsProbabilityMeasure μ] (y : Fin K) :
    IsProbabilityMeasure (condFeatureGivenLabel μ y) := by
  classical rw [condFeatureGivenLabel_def]; split_ifs with h
  · have := ProbabilityTheory.cond_isProbabilityMeasure h; infer_instance
  · infer_instance

private lemma sum_condFeatureGivenLabel_pair (μ : Measure (X × Fin K)) [IsProbabilityMeasure μ]
    {E : Set (X × Fin K)} (hE : MeasurableSet E) :
    ∑ y : Fin K, ((condFeatureGivenLabel μ y).map (fun x ↦ (x, y))) E * labelMarginal μ {y} =
      μ E := by
  classical
  have hterm : ∀ y : Fin K,
      ((condFeatureGivenLabel μ y).map (fun x ↦ (x, y))) E * labelMarginal μ {y} =
        μ ((Set.univ ×ˢ {y}) ∩ E) := fun y ↦ by
    have hmarg : labelMarginal μ {y} = μ (Set.univ ×ˢ {y}) := by
      rw [labelMarginal_def, Measure.map_apply measurable_snd (measurableSet_singleton y)]
      congr 1; ext ⟨x, y'⟩; simp
    have hpair : Measurable (fun x : X ↦ (x, y)) := by fun_prop
    rw [hmarg, Measure.map_apply hpair hE, condFeatureGivenLabel_def]; split_ifs with hy
    · have hpre : Prod.fst ⁻¹' ((fun x : X ↦ (x, y)) ⁻¹' E) ∩ (Set.univ ×ˢ {y}) =
          (Set.univ ×ˢ {y}) ∩ E := by
        ext ⟨x, y'⟩
        simp only [mem_inter_iff, mem_preimage, mem_prod, mem_univ, mem_singleton_iff, true_and]
        exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h2, h2 ▸ h1⟩, fun ⟨h2, h1⟩ ↦ ⟨h2.symm ▸ h1, h2⟩⟩
      rw [Measure.map_apply measurable_fst (hpair hE),
        ProbabilityTheory.cond_apply (MeasurableSet.univ.prod (measurableSet_singleton y)),
        Set.inter_comm (Set.univ ×ˢ {y}), hpre, mul_comm, ← mul_assoc,
        ENNReal.mul_inv_cancel hy (measure_ne_top μ _), one_mul]
    · push Not at hy
      rw [hy, mul_zero, le_antisymm ((measure_mono Set.inter_subset_left).trans hy.le) zero_le]
  simp_rw [hterm]
  rw [← measure_biUnion_finset (fun y₁ _ y₂ _ hne ↦ Disjoint.mono Set.inter_subset_left
      Set.inter_subset_left (Set.disjoint_left.mpr fun ⟨_, y⟩ hy₁ hy₂ ↦
        hne (by simpa using hy₁.2.symm.trans hy₂.2)))
    (fun y _ ↦ (MeasurableSet.univ.prod (measurableSet_singleton y)).inter hE)]
  congr 1; ext ⟨x, y⟩; simp

/-- Conditional `n`-sample distribution $P_{S \mid Y^n = y}$ on `Fin n → X × Fin K`. -/
def sMeasureGivenY (μ : Measure (X × Fin K)) (y : Fin n → Fin K) : Measure (Fin n → X × Fin K) :=
  Measure.pi fun i : Fin n ↦ (condFeatureGivenLabel μ (y i)).map (fun x ↦ (x, y i))
theorem sMeasureGivenY_def (μ : Measure (X × Fin K)) (y : Fin n → Fin K) : sMeasureGivenY μ y =
    Measure.pi fun i : Fin n ↦ (condFeatureGivenLabel μ (y i)).map (fun x ↦ (x, y i)) := by rfl
instance (μ : Measure (X × Fin K)) [IsProbabilityMeasure μ] (y : Fin n → Fin K) :
    IsProbabilityMeasure (sMeasureGivenY μ y) := by dsimp [sMeasureGivenY]; infer_instance
/-- Conditional `n`-feature distribution $P_{X'^n \mid Y'^n = y'}$ on `Fin n → X`. -/
def x'MeasureGivenY (μ : Measure (X × Fin K)) (y' : Fin n → Fin K) : Measure (Fin n → X) :=
  Measure.pi fun i : Fin n ↦ condFeatureGivenLabel μ (y' i)
theorem x'MeasureGivenY_def (μ : Measure (X × Fin K)) (y' : Fin n → Fin K) :
    x'MeasureGivenY μ y' = Measure.pi fun i : Fin n ↦ condFeatureGivenLabel μ (y' i) := by rfl
instance (μ : Measure (X × Fin K)) [IsProbabilityMeasure μ] (y' : Fin n → Fin K) :
    IsProbabilityMeasure (x'MeasureGivenY μ y') := by dsimp [x'MeasureGivenY]; infer_instance

private lemma map_pair_x'MeasureGivenY (μ : Measure (X × Fin K)) [IsProbabilityMeasure μ]
    (y : Fin n → Fin K) :
    (x'MeasureGivenY μ y).map (fun xvec i ↦ (xvec i, y i)) = sMeasureGivenY μ y := by
  rw [sMeasureGivenY_def]; refine (Measure.pi_eq fun E hE ↦ ?_).symm
  rw [Measure.map_apply (by fun_prop) (MeasurableSet.univ_pi hE),
    show (fun xvec : Fin n → X ↦ fun i : Fin n ↦ (xvec i, y i)) ⁻¹' Set.univ.pi E =
      Set.univ.pi (fun i ↦ (fun x : X ↦ (x, y i)) ⁻¹' E i) by ext; simp,
    x'MeasureGivenY_def, Measure.pi_pi]
  exact Finset.prod_congr rfl fun i _ ↦ (Measure.map_apply (by fun_prop) (hE i)).symm
private lemma map_fst_sMeasureGivenY (μ : Measure (X × Fin K)) [IsProbabilityMeasure μ]
    (y' : Fin n → Fin K) :
    (sMeasureGivenY μ y').map (fun s' i ↦ (s' i).1) = x'MeasureGivenY μ y' := by
  rw [← map_pair_x'MeasureGivenY μ y', Measure.map_map (by fun_prop) (by fun_prop)]
  exact Measure.map_id
private lemma bind_labelVecMeasure_sMeasureGivenY (μ : Measure (X × Fin K))
    [IsProbabilityMeasure μ] :
    (labelVecMeasure μ n).bind (sMeasureGivenY μ) = sampleMeasure μ n := by
  rw [sampleMeasure_def]; refine (Measure.pi_eq fun E hE ↦ ?_).symm
  rw [Measure.bind_apply (MeasurableSet.univ_pi hE) (measurable_of_countable _).aemeasurable,
    lintegral_fintype]
  have hval : ∀ y : Fin n → Fin K, sMeasureGivenY μ y (Set.univ.pi E) * labelVecMeasure μ n {y} =
      ∏ i : Fin n, (((condFeatureGivenLabel μ (y i)).map (fun x ↦ (x, y i))) (E i) *
        labelMarginal μ {y i}) := fun y ↦ by
    rw [sMeasureGivenY_def, Measure.pi_pi, labelVecMeasure_def,
      show ({y} : Set (Fin n → Fin K)) = Set.univ.pi (fun i ↦ {y i}) by ext; simp [funext_iff],
      Measure.pi_pi, ← Finset.prod_mul_distrib]
  simp_rw [hval]
  rw [← Fintype.prod_sum (fun (i : Fin n) (y₀ : Fin K) ↦
    ((condFeatureGivenLabel μ y₀).map (fun x ↦ (x, y₀))) (E i) * labelMarginal μ {y₀})]
  exact Finset.prod_congr rfl fun i _ ↦ sum_condFeatureGivenLabel_pair μ (hE i)

/-- Extension of `τ : Equiv.Perm (Fin n)` fixing `firstHalf` and permuting `secondHalf` by `τ`. -/
def liftSecondHalfPerm (τ : Equiv.Perm (Fin n)) : Equiv.Perm (Fin (2 * n)) :=
  (sumFinEquiv n).symm.trans (((Equiv.refl (Fin n)).sumCongr τ).trans (sumFinEquiv n))
@[simp, grind =] theorem liftSecondHalfPerm_idx₁ (τ : Equiv.Perm (Fin n)) (i : Fin n) :
    liftSecondHalfPerm τ (idx₁ n i) = idx₁ n i := by
  change sumFinEquiv n ((Equiv.refl (Fin n)).sumCongr τ ((sumFinEquiv n).symm (idx₁ n i))) = _
  rw [show (sumFinEquiv n).symm (idx₁ n i) = Sum.inl i from (sumFinEquiv n).symm_apply_eq.mpr rfl]
  rfl
@[simp, grind =] theorem liftSecondHalfPerm_idx₂ (τ : Equiv.Perm (Fin n)) (i : Fin n) :
    liftSecondHalfPerm τ (idx₂ n i) = idx₂ n (τ i) := by
  change sumFinEquiv n ((Equiv.refl (Fin n)).sumCongr τ ((sumFinEquiv n).symm (idx₂ n i))) = _
  rw [show (sumFinEquiv n).symm (idx₂ n i) = Sum.inr i from (sumFinEquiv n).symm_apply_eq.mpr rfl]
  rfl
@[simp, grind =] theorem liftSecondHalfPerm_one :
    liftSecondHalfPerm (1 : Equiv.Perm (Fin n)) = 1 := by
  ext k; rcases eq_idx₁_or_eq_idx₂ k with ⟨i, rfl⟩ | ⟨i, rfl⟩ <;> simp
@[simp, grind =] theorem liftSecondHalfPerm_mul (τ₁ τ₂ : Equiv.Perm (Fin n)) :
    liftSecondHalfPerm τ₁ * liftSecondHalfPerm τ₂ = liftSecondHalfPerm (τ₁ * τ₂) := by
  ext k; rcases eq_idx₁_or_eq_idx₂ k with ⟨i, rfl⟩ | ⟨i, rfl⟩ <;> simp
@[simp, grind =] theorem liftSecondHalfPerm_inv (τ : Equiv.Perm (Fin n)) :
    (liftSecondHalfPerm τ)⁻¹ = liftSecondHalfPerm τ⁻¹ := by
  apply Equiv.ext; intro k; apply (liftSecondHalfPerm τ).injective
  rcases eq_idx₁_or_eq_idx₂ k with ⟨i, rfl⟩ | ⟨i, rfl⟩ <;> simp
@[simp, grind =] theorem firstHalf_permuteVec_liftSecondHalfPerm {α : Type*}
    (τ : Equiv.Perm (Fin n)) (v : Fin (2 * n) → α) :
    firstHalf (permuteVec (liftSecondHalfPerm τ) v) = firstHalf v := by ext i; simp
@[simp, grind =] theorem secondHalf_permuteVec_liftSecondHalfPerm {α : Type*}
    (τ : Equiv.Perm (Fin n)) (v : Fin (2 * n) → α) :
    secondHalf (permuteVec (liftSecondHalfPerm τ) v) = permuteVec τ (secondHalf v) := by
  ext i; simp
@[simp, grind =] theorem permuteVec_liftSecondHalfPerm_concatVec {α : Type*}
    (τ : Equiv.Perm (Fin n)) (u u' : Fin n → α) :
    permuteVec (liftSecondHalfPerm τ) (concatVec u u') = concatVec u (permuteVec τ u') := by
  ext k; rcases eq_idx₁_or_eq_idx₂ k with ⟨i, rfl⟩ | ⟨i, rfl⟩ <;> simp

/-- Uniform probability distribution $\mathrm{Bern}(1/2)^{\otimes n}$ on `Fin n → Bool`. -/
@[expose] def uniformJMeasure (n : ℕ) : Measure (Fin n → Bool) := ProbabilityTheory.uniformOn univ
theorem uniformJMeasure_def (n : ℕ) : uniformJMeasure n = ProbabilityTheory.uniformOn univ := rfl
instance (n : ℕ) : IsProbabilityMeasure (uniformJMeasure n) := by
  dsimp [uniformJMeasure]; infer_instance
/-- Canonical extension of `T : Fin n ↪ Fin (2 * n)` to `Equiv.Perm (Fin (2 * n))`. -/
def extendEmbeddingPerm (T : Fin n ↪ Fin (2 * n)) : Equiv.Perm (Fin (2 * n)) := by
  let S : Finset (Fin (2 * n)) := Finset.univ.map T
  have hcard : Sᶜ.card = n := by
    rw [Finset.card_compl, Fintype.card_fin, Finset.card_map, Finset.card_univ, Fintype.card_fin]
    omega
  let cIso := Sᶜ.orderIsoOfFin hcard
  let f : Fin (2 * n) → Fin (2 * n) := concatVec T (fun i ↦ (cIso i).1)
  refine Equiv.ofBijective f (Finite.injective_iff_bijective.mp fun k₁ k₂ heq ↦ ?_)
  rcases eq_idx₁_or_eq_idx₂ k₁ with ⟨i, rfl⟩ | ⟨i, rfl⟩ <;>
    rcases eq_idx₁_or_eq_idx₂ k₂ with ⟨j, rfl⟩ | ⟨j, rfl⟩
  · simp only [f, concatVec_idx₁] at heq; rw [T.injective heq]
  · simp only [f, concatVec_idx₁, concatVec_idx₂] at heq
    exact absurd (heq ▸ Finset.mem_map.mpr ⟨i, Finset.mem_univ i, rfl⟩)
      (Finset.mem_compl.mp (cIso j).2)
  · simp only [f, concatVec_idx₁, concatVec_idx₂] at heq
    exact absurd (heq.symm ▸ Finset.mem_map.mpr ⟨j, Finset.mem_univ j, rfl⟩)
      (Finset.mem_compl.mp (cIso i).2)
  · simp only [f, concatVec_idx₂] at heq; rw [cIso.injective (Subtype.ext heq)]
@[simp, grind =] theorem extendEmbeddingPerm_idx₁ (T : Fin n ↪ Fin (2 * n)) (i : Fin n) :
    extendEmbeddingPerm T (idx₁ n i) = T i := by simp [extendEmbeddingPerm]
private lemma ge_of_fix_idx₁ (ρ : Equiv.Perm (Fin (2 * n)))
    (hρ : ∀ i : Fin n, ρ (idx₁ n i) = idx₁ n i) (i : Fin n) : n ≤ (ρ (idx₂ n i)).1 := by
  by_contra hlt; push Not at hlt
  exact idx₂_ne_idx₁ i ⟨(ρ (idx₂ n i)).1, hlt⟩ (ρ.injective (by rw [hρ]; exact Fin.ext rfl))
private def extractSecondHalfPerm (σ : Equiv.Perm (Fin (2 * n)))
    (hσ : ∀ i : Fin n, σ (idx₁ n i) = idx₁ n i) : Equiv.Perm (Fin n) where
  toFun i := ⟨(σ (idx₂ n i)).1 - n, by have := (σ (idx₂ n i)).2; omega⟩
  invFun i := ⟨(σ.symm (idx₂ n i)).1 - n, by have := (σ.symm (idx₂ n i)).2; omega⟩
  left_inv i := by
    have h1 := ge_of_fix_idx₁ σ hσ i
    apply Fin.ext; dsimp
    rw [show idx₂ n ⟨(σ (idx₂ n i)).1 - n, by have := (σ (idx₂ n i)).2; omega⟩ = σ (idx₂ n i) from
      Fin.ext (by simp; omega), σ.symm_apply_apply, val_idx₂]; omega
  right_inv i := by
    have h1 := ge_of_fix_idx₁ σ⁻¹ (fun j ↦ σ.injective (by simp [hσ j])) i
    change n ≤ (σ.symm (idx₂ n i)).1 at h1; apply Fin.ext; dsimp
    rw [show idx₂ n ⟨(σ.symm (idx₂ n i)).1 - n, by have := (σ.symm (idx₂ n i)).2; omega⟩ =
      σ.symm (idx₂ n i) from Fin.ext (by simp; omega), σ.apply_symm_apply, val_idx₂]; omega
private lemma liftSecondHalfPerm_extractSecondHalfPerm (σ : Equiv.Perm (Fin (2 * n)))
    (hσ : ∀ i : Fin n, σ (idx₁ n i) = idx₁ n i) :
    liftSecondHalfPerm (extractSecondHalfPerm σ hσ) = σ := by
  apply Equiv.ext; intro k; rcases eq_idx₁_or_eq_idx₂ k with ⟨i, rfl⟩ | ⟨i, rfl⟩
  · simp [hσ i]
  · have := ge_of_fix_idx₁ σ hσ i; apply Fin.ext; simp [extractSecondHalfPerm]; omega
/-- Uniform probability measure on `{f : Fin n → Fin (2 * n) // Function.Injective f}`. -/
@[expose] def uniformTMeasure (n : ℕ) : Measure {f : Fin n → Fin (2 * n) // Function.Injective f} :=
  ProbabilityTheory.uniformOn univ
theorem uniformTMeasure_def (n : ℕ) : uniformTMeasure n = ProbabilityTheory.uniformOn univ := rfl
instance (n : ℕ) : IsProbabilityMeasure (uniformTMeasure n) := by
  have : Nonempty {f : Fin n → Fin (2 * n) // Function.Injective f} := ⟨⟨idx₁ n, idx₁_injective n⟩⟩
  dsimp [uniformTMeasure]; infer_instance

/-- Exact label-conditioned prediction kernel $P_{\hat{Y}^n, \hat{Y}'^n \mid Y^n, Y'^n}$. -/
def condPredKernel (μ : Measure (X × Fin K)) (alg : Kernel (Fin n → X × Fin K) W)
    (pred : Kernel (X × W) (Fin K)) [IsMarkovKernel pred] :
    Kernel (Fin (2 * n) → Fin K) (Fin (2 * n) → Fin K) where
  toFun y2n := ((x'MeasureGivenY μ (secondHalf y2n)).prod
      ((sMeasureGivenY μ (firstHalf y2n)) ⊗ₘ alg)).bind
    fun p ↦ predVecKernel pred (concatVec (fun i ↦ (p.2.1 i).1) p.1, p.2.2)
  measurable' := measurable_of_countable _
@[simp, grind =] theorem condPredKernel_apply (μ : Measure (X × Fin K))
    (alg : Kernel (Fin n → X × Fin K) W) (pred : Kernel (X × W) (Fin K)) [IsMarkovKernel pred]
    (y2n : Fin (2 * n) → Fin K) :
    condPredKernel μ alg pred y2n = ((x'MeasureGivenY μ (secondHalf y2n)).prod
        ((sMeasureGivenY μ (firstHalf y2n)) ⊗ₘ alg)).bind
      fun p ↦ predVecKernel pred (concatVec (fun i ↦ (p.2.1 i).1) p.1, p.2.2) := by rfl
private lemma measurable_condPred_bind_arg (pred : Kernel (X × W) (Fin K)) [IsMarkovKernel pred] :
    Measurable fun p : (Fin n → X) × ((Fin n → X × Fin K) × W) ↦
      predVecKernel pred (concatVec (fun i ↦ (p.2.1 i).1) p.1, p.2.2) :=
  (predVecKernel pred).measurable.comp (by fun_prop)
instance (μ : Measure (X × Fin K)) [IsProbabilityMeasure μ]
    (alg : Kernel (Fin n → X × Fin K) W) [IsMarkovKernel alg]
    (pred : Kernel (X × W) (Fin K)) [IsMarkovKernel pred] :
    IsMarkovKernel (condPredKernel μ alg pred) where
  isProbabilityMeasure y2n := by
    rw [condPredKernel_apply]
    exact isProbabilityMeasure_bind (measurable_condPred_bind_arg pred).aemeasurable
      (Filter.Eventually.of_forall fun _ ↦ inferInstance)

/-- Exact disintegration identity for `(labelVecMeasure μ (2 * n)) ⊗ₘ (condPredKernel μ alg pred)`.
-/
theorem compProd_condPredKernel_eq (μ : Measure (X × Fin K)) [IsProbabilityMeasure μ]
    (alg : Kernel (Fin n → X × Fin K) W) [IsMarkovKernel alg]
    (pred : Kernel (X × W) (Fin K)) [IsMarkovKernel pred] :
    labelVecMeasure μ (2 * n) ⊗ₘ condPredKernel μ alg pred =
      (ghostTrainModelMeasure μ alg).bind fun q ↦
        (predVecKernel pred (concatVec (fun i ↦ (q.2.1 i).1) (fun i ↦ (q.1 i).1), q.2.2)).map
          fun yhat2n ↦ (concatVec (fun i ↦ (q.2.1 i).2) (fun i ↦ (q.1 i).2), yhat2n) := by
  let projX : (Fin n → X × Fin K) × ((Fin n → X × Fin K) × W) → (Fin (2 * n) → X) × W :=
    fun q ↦ (concatVec (fun i ↦ (q.2.1 i).1) (fun i ↦ (q.1 i).1), q.2.2)
  let projY : (Fin n → X × Fin K) × ((Fin n → X × Fin K) × W) → Fin (2 * n) → Fin K :=
    fun q ↦ concatVec (fun i ↦ (q.2.1 i).2) (fun i ↦ (q.1 i).2)
  let κX : Kernel ((Fin n → X × Fin K) × ((Fin n → X × Fin K) × W)) (Fin (2 * n) → Fin K) :=
    (predVecKernel pred).comap projX (by fun_prop)
  have : IsMarkovKernel κX := ⟨fun _ ↦ by rw [Kernel.comap_apply]; infer_instance⟩
  have hmBind_coe : ∀ {S : Set ((Fin (2 * n) → Fin K) × (Fin (2 * n) → Fin K))}, MeasurableSet S →
      Measurable fun q ↦ ((predVecKernel pred (projX q)).map (fun yhat2n ↦ (projY q, yhat2n))) S :=
    fun {S} hS ↦ by
      rw [show (fun q ↦ ((predVecKernel pred (projX q)).map (fun yhat2n ↦ (projY q, yhat2n))) S)
          = fun q ↦ ∫⁻ yhat2n, (S.indicator (fun _ ↦ (1 : ℝ≥0∞)) (projY q, yhat2n)) ∂(κX q) by
        ext q; have hp : Measurable fun yhat2n : Fin (2 * n) → Fin K ↦ (projY q, yhat2n) := by
          fun_prop
        rw [Measure.map_apply hp hS, Kernel.comap_apply, lintegral_indicator_const_comp hp hS,
          one_mul]]
      exact Measurable.lintegral_kernel_prod_right
        ((measurable_const (a := (1 : ℝ≥0∞))).indicator (hS.preimage (by fun_prop)))
  have hmBind : Measurable fun q ↦
      (predVecKernel pred (projX q)).map (fun yhat2n ↦ (projY q, yhat2n)) :=
    Measure.measurable_of_measurable_coe _ fun _ hS ↦ hmBind_coe hS
  ext S hS; rw [Measure.compProd_apply hS, Measure.bind_apply hS hmBind.aemeasurable]
  have h2n : labelVecMeasure μ (2 * n) =
      ((labelVecMeasure μ n).prod (labelVecMeasure μ n)).map (fun yy' ↦ concatVec yy'.2 yy'.1) := by
    change labelVecMeasure μ (2 * n) = ((labelVecMeasure μ n).prod (labelVecMeasure μ n)).map
      ((fun p ↦ concatVec p.1 p.2) ∘ Prod.swap)
    rw [← Measure.map_map measurable_concatVec measurable_swap, Measure.prod_swap,
      labelVecMeasure_def, labelVecMeasure_def, map_concatVec_prod_pi]
  have hbind2 : (labelVecMeasure μ n).bind (fun y ↦ (sMeasureGivenY μ y) ⊗ₘ alg) =
      trainModelMeasure μ alg := by
    rw [trainModelMeasure_def, ← bind_labelVecMeasure_sMeasureGivenY μ]
    have : IsProbabilityMeasure ((labelVecMeasure μ n).bind (sMeasureGivenY μ)) :=
      isProbabilityMeasure_bind (measurable_of_countable _).aemeasurable
        (Filter.Eventually.of_forall fun _ ↦ inferInstance)
    ext B hB
    rw [Measure.compProd_apply hB, Measure.bind_apply hB (measurable_of_countable _).aemeasurable,
      Measure.lintegral_bind (measurable_of_countable _).aemeasurable
        (alg.measurable_kernel_prodMk_left hB).aemeasurable]
    exact lintegral_congr fun y ↦ (Measure.compProd_apply (μ := sMeasureGivenY μ y) (κ := alg) hB)
  have hghost : ghostTrainModelMeasure μ alg =
      ((labelVecMeasure μ n).prod (labelVecMeasure μ n)).bind
        fun yy' ↦ (sMeasureGivenY μ yy'.1).prod ((sMeasureGivenY μ yy'.2) ⊗ₘ alg) := by
    have : IsProbabilityMeasure (((labelVecMeasure μ n).prod (labelVecMeasure μ n)).bind
        fun yy' ↦ (sMeasureGivenY μ yy'.1).prod ((sMeasureGivenY μ yy'.2) ⊗ₘ alg)) :=
      isProbabilityMeasure_bind (measurable_of_countable _).aemeasurable
        (Filter.Eventually.of_forall fun _ ↦ inferInstance)
    rw [ghostTrainModelMeasure_def]; refine Measure.prod_eq fun B₁ B₂ hB₁ hB₂ ↦ ?_
    rw [Measure.bind_apply (hB₁.prod hB₂) (measurable_of_countable _).aemeasurable,
      lintegral_fintype, Fintype.sum_prod_type]
    have hps : ∀ y' y : Fin n → Fin K,
        ((labelVecMeasure μ n).prod (labelVecMeasure μ n)) {(y', y)} =
          labelVecMeasure μ n {y'} * labelVecMeasure μ n {y} := fun y' y ↦ by
      rw [show ({(y', y)} : Set _) = {y'} ×ˢ {y} by ext; simp [Prod.ext_iff], Measure.prod_prod]
    have hsplit : (∑ y' : Fin n → Fin K, ∑ y : Fin n → Fin K,
        ((sMeasureGivenY μ y').prod ((sMeasureGivenY μ y) ⊗ₘ alg)) (B₁ ×ˢ B₂) *
          ((labelVecMeasure μ n).prod (labelVecMeasure μ n)) {(y', y)}) =
        (∑ y' : Fin n → Fin K, sMeasureGivenY μ y' B₁ * labelVecMeasure μ n {y'}) *
          (∑ y : Fin n → Fin K, ((sMeasureGivenY μ y) ⊗ₘ alg) B₂ * labelVecMeasure μ n {y}) := by
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun y' _ ↦ ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun y _ ↦ ?_
      rw [Measure.prod_prod, hps]; ac_rfl
    rw [hsplit, ← lintegral_fintype, ← lintegral_fintype,
      ← Measure.bind_apply hB₁ (measurable_of_countable _).aemeasurable,
      ← Measure.bind_apply hB₂ (measurable_of_countable _).aemeasurable,
      bind_labelVecMeasure_sMeasureGivenY μ, hbind2]
  rw [h2n, lintegral_map (measurable_of_countable _) (measurable_of_countable _), hghost,
    Measure.lintegral_bind (measurable_of_countable _).aemeasurable (hmBind_coe hS).aemeasurable]
  refine lintegral_congr fun ⟨y', y⟩ ↦ ?_; dsimp
  rw [condPredKernel_apply, firstHalf_concatVec, secondHalf_concatVec,
    ← map_fst_sMeasureGivenY μ y',
    Measure.bind_apply (measurable_prodMk_left hS) (measurable_condPred_bind_arg pred).aemeasurable]
  have hf : Measurable (fun s' : Fin n → X × Fin K ↦ fun i : Fin n ↦ (s' i).1) := by fun_prop
  have hprod : ((sMeasureGivenY μ y').map (fun s' i ↦ (s' i).1)).prod
      ((sMeasureGivenY μ y) ⊗ₘ alg) =
      ((sMeasureGivenY μ y').prod ((sMeasureGivenY μ y) ⊗ₘ alg)).map
        (Prod.map (fun s' i ↦ (s' i).1) id) := by
    simpa only [Measure.map_id] using Measure.map_prod_map (sMeasureGivenY μ y')
      ((sMeasureGivenY μ y) ⊗ₘ alg) hf measurable_id
  let gMap : (Fin n → X) × ((Fin n → X × Fin K) × W) → ℝ≥0∞ := fun a ↦
    predVecKernel pred (concatVec (fun i ↦ (a.2.1 i).1) a.1, a.2.2) (Prod.mk (concatVec y y') ⁻¹' S)
  have hgMap : Measurable gMap :=
    ((predVecKernel pred).measurable_coe (measurable_prodMk_left hS)).comp (by fun_prop)
  rw [hprod, lintegral_map (f := gMap) hgMap (hf.prodMap measurable_id)]
  have hae_lbl : ∀ y₀ : Fin n → Fin K, ∀ᵐ s ∂sMeasureGivenY μ y₀, (fun i ↦ (s i).2) = y₀ := by
    intro y₀
    have hmPair : Measurable (fun xvec : Fin n → X ↦ fun i : Fin n ↦ (xvec i, y₀ i)) := by fun_prop
    have hmSnd : Measurable (fun s : Fin n → X × Fin K ↦ fun i : Fin n ↦ (s i).2) := by fun_prop
    rw [ae_iff, ← map_pair_x'MeasureGivenY μ y₀,
      show {s : Fin n → X × Fin K | ¬(fun i ↦ (s i).2) = y₀} =
        ((fun s : Fin n → X × Fin K ↦ fun i ↦ (s i).2) ⁻¹' {y₀})ᶜ by ext s; simp,
      Measure.map_apply hmPair ((measurableSet_singleton y₀).preimage hmSnd).compl,
      show (fun xvec : Fin n → X ↦ fun i : Fin n ↦ (xvec i, y₀ i)) ⁻¹'
        ((fun s : Fin n → X × Fin K ↦ fun i ↦ (s i).2) ⁻¹' {y₀})ᶜ = ∅ by ext xvec; simp,
      measure_empty]
  have hae2 : ∀ᵐ sw ∂(sMeasureGivenY μ y) ⊗ₘ alg, (fun i ↦ (sw.1 i).2) = y := by
    have h := hae_lbl y; rw [← Measure.fst_compProd (sMeasureGivenY μ y) alg] at h
    exact ae_of_ae_map measurable_fst.aemeasurable h
  refine lintegral_congr_ae ?_
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (hae_lbl y'),
    Measure.quasiMeasurePreserving_snd.ae hae2] with q hq1 hq2
  dsimp [gMap, Prod.map]
  rw [Measure.map_apply (by fun_prop) hS,
    show projY q = concatVec y y' by dsimp [projY]; rw [hq2, hq1]]

/-- `condPredKernel` is equivariant under arbitrary permutations of `secondHalf`. -/
theorem map_liftSecondHalfPerm_condPredKernel (μ : Measure (X × Fin K)) [IsProbabilityMeasure μ]
    (alg : Kernel (Fin n → X × Fin K) W)
    (pred : Kernel (X × W) (Fin K)) [IsMarkovKernel pred]
    (τ : Equiv.Perm (Fin n)) (y2n : Fin (2 * n) → Fin K) :
    (condPredKernel μ alg pred y2n).map (permuteVec (liftSecondHalfPerm τ)) =
      condPredKernel μ alg pred (permuteVec (liftSecondHalfPerm τ) y2n) := by
  rw [condPredKernel_apply, condPredKernel_apply, firstHalf_permuteVec_liftSecondHalfPerm,
    secondHalf_permuteVec_liftSecondHalfPerm, Measure.map_bind
      (measurable_condPred_bind_arg pred).aemeasurable (measurable_permuteVec _).aemeasurable]
  have hx' : x'MeasureGivenY μ (permuteVec τ (secondHalf y2n)) =
      (x'MeasureGivenY μ (secondHalf y2n)).map (permuteVec τ) := by
    rw [x'MeasureGivenY_def, x'MeasureGivenY_def]
    exact (map_permuteVec_pi (fun i ↦ condFeatureGivenLabel μ (secondHalf y2n i)) τ).symm
  have hprod : ((x'MeasureGivenY μ (secondHalf y2n)).map (permuteVec τ)).prod
      ((sMeasureGivenY μ (firstHalf y2n)) ⊗ₘ alg) =
      ((x'MeasureGivenY μ (secondHalf y2n)).prod ((sMeasureGivenY μ (firstHalf y2n)) ⊗ₘ alg)).map
        (Prod.map (permuteVec τ) id) := by
    simpa only [Measure.map_id] using Measure.map_prod_map (x'MeasureGivenY μ (secondHalf y2n))
      ((sMeasureGivenY μ (firstHalf y2n)) ⊗ₘ alg) (measurable_permuteVec τ) measurable_id
  rw [hx', hprod, Measure.bind_map ((measurable_permuteVec τ).prodMap measurable_id).aemeasurable
    (measurable_condPred_bind_arg pred).aemeasurable]
  refine Measure.bind_congr_right (Filter.Eventually.of_forall fun p ↦ ?_)
  dsimp [Prod.map]; rw [map_permuteVec_predVecKernel, permuteVec_liftSecondHalfPerm_concatVec]

/-- Conditional mutual information $I(\mathbf{J}; \hat{Y}^{2n} \mid Y^{2n})$. -/
def condMutualInfoJ (μ : Measure (X × Fin K)) (alg : Kernel (Fin n → X × Fin K) W)
    (pred : Kernel (X × W) (Fin K)) [IsMarkovKernel pred] : ℝ≥0∞ :=
  ∫⁻ y2n, InformationTheory.mutualInfo (uniformJMeasure n ⊗ₘ
    (⟨fun j ↦ (condPredKernel μ alg pred (permuteVec (swapPerm j) y2n)).map
        (permuteVec (swapPerm j)), measurable_of_countable _⟩ :
      Kernel (Fin n → Bool) (Fin (2 * n) → Fin K))) ∂(labelVecMeasure μ (2 * n))
theorem condMutualInfoJ_def (μ : Measure (X × Fin K)) (alg : Kernel (Fin n → X × Fin K) W)
    (pred : Kernel (X × W) (Fin K)) [IsMarkovKernel pred] : condMutualInfoJ μ alg pred =
    ∫⁻ y2n, InformationTheory.mutualInfo (uniformJMeasure n ⊗ₘ
      (⟨fun j ↦ (condPredKernel μ alg pred (permuteVec (swapPerm j) y2n)).map
          (permuteVec (swapPerm j)), measurable_of_countable _⟩ :
        Kernel (Fin n → Bool) (Fin (2 * n) → Fin K))) ∂(labelVecMeasure μ (2 * n)) := by rfl
/-- Conditional law of rearranged predictions $\hat{Y}^{2n}$ given $Y^{2n}$ and `T`. -/
def condPredGivenT (μ : Measure (X × Fin K)) (alg : Kernel (Fin n → X × Fin K) W)
    (pred : Kernel (X × W) (Fin K)) [IsMarkovKernel pred]
    (T : Fin n ↪ Fin (2 * n)) (y2n : Fin (2 * n) → Fin K) : Measure (Fin (2 * n) → Fin K) :=
  (condPredKernel μ alg pred (permuteVec (extendEmbeddingPerm T) y2n)).map
    (permuteVec (extendEmbeddingPerm T)⁻¹)
theorem condPredGivenT_def (μ : Measure (X × Fin K)) (alg : Kernel (Fin n → X × Fin K) W)
    (pred : Kernel (X × W) (Fin K)) [IsMarkovKernel pred]
    (T : Fin n ↪ Fin (2 * n)) (y2n : Fin (2 * n) → Fin K) : condPredGivenT μ alg pred T y2n =
    (condPredKernel μ alg pred (permuteVec (extendEmbeddingPerm T) y2n)).map
      (permuteVec (extendEmbeddingPerm T)⁻¹) := by rfl

/-- `condPredGivenT` is independent of how the complement `(Set.range T)ᶜ` is ordered. -/
theorem condPredGivenT_eq_of_perm (μ : Measure (X × Fin K)) [IsProbabilityMeasure μ]
    (alg : Kernel (Fin n → X × Fin K) W)
    (pred : Kernel (X × W) (Fin K)) [IsMarkovKernel pred]
    (T : Fin n ↪ Fin (2 * n)) (π : Equiv.Perm (Fin (2 * n)))
    (hπ : ∀ i : Fin n, π (idx₁ n i) = T i) (y2n : Fin (2 * n) → Fin K) :
    (condPredKernel μ alg pred (permuteVec π y2n)).map (permuteVec π⁻¹) =
      condPredGivenT μ alg pred T y2n := by
  have hfix : ∀ i : Fin n, ((extendEmbeddingPerm T)⁻¹ * π) (idx₁ n i) = idx₁ n i := fun i ↦
    (extendEmbeddingPerm T).injective (by simp [hπ i])
  let τ := extractSecondHalfPerm ((extendEmbeddingPerm T)⁻¹ * π) hfix
  rw [show π = extendEmbeddingPerm T * liftSecondHalfPerm τ by
      rw [liftSecondHalfPerm_extractSecondHalfPerm, mul_inv_cancel_left],
    mul_inv_rev, ← permuteVec_mul, ← map_liftSecondHalfPerm_condPredKernel,
    Measure.map_map (measurable_permuteVec _) (measurable_permuteVec _)]
  rw [show (permuteVec ((liftSecondHalfPerm τ)⁻¹ * (extendEmbeddingPerm T)⁻¹) :
      (Fin (2 * n) → Fin K) → Fin (2 * n) → Fin K) ∘ permuteVec (liftSecondHalfPerm τ) =
      permuteVec (extendEmbeddingPerm T)⁻¹ by
    ext u k
    have hc : (liftSecondHalfPerm τ) (((liftSecondHalfPerm τ)⁻¹ * (extendEmbeddingPerm T)⁻¹) k) =
        (extendEmbeddingPerm T)⁻¹ k := by
      rw [Equiv.Perm.mul_apply, ← Equiv.Perm.mul_apply, mul_inv_cancel, Equiv.Perm.one_apply]
    simp only [Function.comp_apply, permuteVec_apply, hc], condPredGivenT_def]

/-- Conditional mutual information $I(\mathbf{T}; \hat{Y}^{2n} \mid Y^{2n})$. -/
def condMutualInfoT (μ : Measure (X × Fin K)) (alg : Kernel (Fin n → X × Fin K) W)
    (pred : Kernel (X × W) (Fin K)) [IsMarkovKernel pred] : ℝ≥0∞ :=
  ∫⁻ y2n, InformationTheory.mutualInfo (uniformTMeasure n ⊗ₘ
    (⟨fun t ↦ condPredGivenT μ alg pred ⟨t.1, t.2⟩ y2n, measurable_of_countable _⟩ :
      Kernel {f : Fin n → Fin (2 * n) // Function.Injective f} (Fin (2 * n) → Fin K)))
    ∂(labelVecMeasure μ (2 * n))
theorem condMutualInfoT_def (μ : Measure (X × Fin K)) (alg : Kernel (Fin n → X × Fin K) W)
    (pred : Kernel (X × W) (Fin K)) [IsMarkovKernel pred] : condMutualInfoT μ alg pred =
    ∫⁻ y2n, InformationTheory.mutualInfo (uniformTMeasure n ⊗ₘ
      (⟨fun t ↦ condPredGivenT μ alg pred ⟨t.1, t.2⟩ y2n, measurable_of_countable _⟩ :
        Kernel {f : Fin n → Fin (2 * n) // Function.Injective f} (Fin (2 * n) → Fin K)))
      ∂(labelVecMeasure μ (2 * n)) := by rfl

/-- Averaging `condPredGivenT` over `uniformTMeasure n` gives `symmetrizeTypeII (condPredKernel)`.
-/
theorem bind_uniformTMeasure_condPredGivenT (μ : Measure (X × Fin K)) [IsProbabilityMeasure μ]
    (alg : Kernel (Fin n → X × Fin K) W)
    (pred : Kernel (X × W) (Fin K)) [IsMarkovKernel pred] (y2n : Fin (2 * n) → Fin K) :
    (uniformTMeasure n).bind (fun t ↦ condPredGivenT μ alg pred ⟨t.1, t.2⟩ y2n) =
      symmetrizeTypeII (condPredKernel μ alg pred) y2n := by
  have : Nonempty {f : Fin n → Fin (2 * n) // Function.Injective f} := ⟨⟨idx₁ n, idx₁_injective n⟩⟩
  let e : {f : Fin n → Fin (2 * n) // Function.Injective f} × Equiv.Perm (Fin n) ≃
      Equiv.Perm (Fin (2 * n)) :=
    { toFun := fun ⟨t, τ⟩ ↦ extendEmbeddingPerm ⟨t.1, t.2⟩ * liftSecondHalfPerm τ
      invFun := fun π ↦
        let t : {f : Fin n → Fin (2 * n) // Function.Injective f} :=
          ⟨fun i ↦ π (idx₁ n i), π.injective.comp (idx₁_injective n)⟩
        ⟨t, extractSecondHalfPerm ((extendEmbeddingPerm ⟨t.1, t.2⟩)⁻¹ * π) fun i ↦
          (extendEmbeddingPerm ⟨t.1, t.2⟩).injective (by simp [t])⟩
      left_inv := fun ⟨t, τ⟩ ↦ by
        dsimp; refine Prod.ext (by ext i; simp) (Equiv.ext fun i ↦ Fin.ext ?_)
        simp [extractSecondHalfPerm]
      right_inv := fun π ↦ by
        dsimp; rw [liftSecondHalfPerm_extractSecondHalfPerm, mul_inv_cancel_left] }
  ext s hs; rw [Measure.bind_apply hs (measurable_of_countable _).aemeasurable, lintegral_fintype,
    symmetrizeTypeII_apply]
  simp only [smul_apply, sum_apply, smul_eq_mul, ← Equiv.sum_comp e, Fintype.sum_prod_type]
  have hsing : ∀ t : {f : Fin n → Fin (2 * n) // Function.Injective f}, uniformTMeasure n {t} =
      (Fintype.card {f : Fin n → Fin (2 * n) // Function.Injective f} : ℝ≥0∞)⁻¹ := fun t ↦ by
    rw [uniformTMeasure, ProbabilityTheory.uniformOn_univ,
      Measure.count_singleton' (measurableSet_singleton t), one_div]
  have hfiber : ∀ (t : {f : Fin n → Fin (2 * n) // Function.Injective f}) (τ : Equiv.Perm (Fin n)),
      ((condPredKernel μ alg pred (permuteVec (e (t, τ)) y2n)).map (permuteVec (e (t, τ))⁻¹)) s =
        condPredGivenT μ alg pred ⟨t.1, t.2⟩ y2n s := fun t τ ↦
    congrArg (· s) (condPredGivenT_eq_of_perm μ alg pred ⟨t.1, t.2⟩ (e (t, τ))
      (fun i ↦ by simp [e]) y2n)
  simp_rw [hsing, hfiber, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.sum_mul,
    ← Finset.mul_sum]
  let cT : ℝ≥0∞ := Fintype.card {f : Fin n → Fin (2 * n) // Function.Injective f}
  let cP : ℝ≥0∞ := Fintype.card (Equiv.Perm (Fin n))
  have hc1 : cT ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hc2 : cP ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  set Ssum := ∑ x : {f : Fin n → Fin (2 * n) // Function.Injective f},
    condPredGivenT μ alg pred ⟨x.1, x.2⟩ y2n s
  change Ssum * cT⁻¹ = (Fintype.card (Equiv.Perm (Fin (2 * n))) : ℝ≥0∞)⁻¹ * (cP * Ssum)
  rw [show (Fintype.card (Equiv.Perm (Fin (2 * n))) : ℝ≥0∞) = cT * cP by
      dsimp [cT, cP]; rw [← Nat.cast_mul, ← Fintype.card_prod, Fintype.card_congr e],
    ENNReal.mul_inv (Or.inl hc1) (Or.inl (ENNReal.natCast_ne_top _))]
  calc Ssum * cT⁻¹ = cT⁻¹ * ((cP⁻¹ * cP) * Ssum) := by
        rw [ENNReal.inv_mul_cancel hc2 (ENNReal.natCast_ne_top _), one_mul, mul_comm]
    _ = (cT⁻¹ * cP⁻¹) * (cP * Ssum) := by ac_rfl

/-- Two-step composite prediction kernel $P_{\hat{Y}|X, W}$ from `enc` and `dec`. -/
def twoStepPred (enc : Kernel (X × We) U) [IsMarkovKernel enc]
    (dec : Kernel (U × Wd) (Fin K)) : Kernel (X × (We × Wd)) (Fin K) where
  toFun p := (enc (p.1, p.2.1)).bind (fun u ↦ dec (u, p.2.2))
  measurable' := Measure.measurable_of_measurable_coe _ fun s hs ↦ by
    let κ : Kernel (X × (We × Wd)) U := enc.comap (fun p ↦ (p.1, p.2.1)) (by fun_prop)
    have : IsMarkovKernel κ := ⟨fun _ ↦ by rw [Kernel.comap_apply]; infer_instance⟩
    rw [show (fun p : X × (We × Wd) ↦ ((enc (p.1, p.2.1)).bind (fun u ↦ dec (u, p.2.2))) s) =
        fun p ↦ ∫⁻ u, dec (u, p.2.2) s ∂(κ p) by
      ext p; rw [Measure.bind_apply hs (Measurable.aemeasurable (by fun_prop))]; rfl]
    exact Measurable.lintegral_kernel_prod_right
      ((dec.measurable_coe hs).comp (measurable_snd.prodMk measurable_fst.snd.snd))
@[simp, grind =] theorem twoStepPred_apply (enc : Kernel (X × We) U) [IsMarkovKernel enc]
    (dec : Kernel (U × Wd) (Fin K)) (x : X) (we : We) (wd : Wd) :
    twoStepPred enc dec (x, (we, wd)) = (enc (x, we)).bind (fun u ↦ dec (u, wd)) := by rfl
instance (enc : Kernel (X × We) U) [IsMarkovKernel enc]
    (dec : Kernel (U × Wd) (Fin K)) [IsMarkovKernel dec] :
    IsMarkovKernel (twoStepPred enc dec) where
  isProbabilityMeasure _ := isProbabilityMeasure_bind (Measurable.aemeasurable (by fun_prop))
    (Filter.Eventually.of_forall fun _ ↦ inferInstance)

/-- Pointwise loss in the two-step encoder-decoder model. -/
def twoStepLoss (enc : Kernel (X × We) U) [IsMarkovKernel enc] (dec : Kernel (U × Wd) (Fin K))
    (z : X × Fin K) (w : We × Wd) : ℝ := predLoss (twoStepPred enc dec) z w
/-- Empirical risk in the two-step encoder-decoder model. -/
def twoStepEmpiricalRisk (enc : Kernel (X × We) U) [IsMarkovKernel enc]
    (dec : Kernel (U × Wd) (Fin K)) (s : Fin n → X × Fin K) (w : We × Wd) : ℝ :=
  empiricalRisk (twoStepPred enc dec) s w
/-- Population risk in the two-step encoder-decoder model. -/
def twoStepPopulationRisk (μ : Measure (X × Fin K)) (enc : Kernel (X × We) U) [IsMarkovKernel enc]
    (dec : Kernel (U × Wd) (Fin K)) (w : We × Wd) : ℝ := populationRisk μ (twoStepPred enc dec) w
/-- Generalization error in the two-step encoder-decoder model. -/
def twoStepGenError (μ : Measure (X × Fin K)) (enc : Kernel (X × We) U) [IsMarkovKernel enc]
    (dec : Kernel (U × Wd) (Fin K)) (s : Fin n → X × Fin K) (w : We × Wd) : ℝ :=
  genError μ (twoStepPred enc dec) s w
@[simp, grind =] theorem twoStepLoss_eq_predLoss (enc : Kernel (X × We) U) [IsMarkovKernel enc]
    (dec : Kernel (U × Wd) (Fin K)) (z : X × Fin K) (w : We × Wd) :
    twoStepLoss enc dec z w = predLoss (twoStepPred enc dec) z w := by rfl
@[simp, grind =] theorem twoStepEmpiricalRisk_eq_empiricalRisk (enc : Kernel (X × We) U)
    [IsMarkovKernel enc] (dec : Kernel (U × Wd) (Fin K)) (s : Fin n → X × Fin K) (w : We × Wd) :
    twoStepEmpiricalRisk enc dec s w = empiricalRisk (twoStepPred enc dec) s w := by rfl
@[simp, grind =] theorem twoStepPopulationRisk_eq_populationRisk (μ : Measure (X × Fin K))
    (enc : Kernel (X × We) U) [IsMarkovKernel enc] (dec : Kernel (U × Wd) (Fin K)) (w : We × Wd) :
    twoStepPopulationRisk μ enc dec w = populationRisk μ (twoStepPred enc dec) w := by rfl
@[simp, grind =] theorem twoStepGenError_eq_genError (μ : Measure (X × Fin K))
    (enc : Kernel (X × We) U) [IsMarkovKernel enc] (dec : Kernel (U × Wd) (Fin K))
    (s : Fin n → X × Fin K) (w : We × Wd) :
    twoStepGenError μ enc dec s w = genError μ (twoStepPred enc dec) s w := by rfl

/-- The $2n$-fold encoder kernel $P_{U|X, W_e}^{\otimes 2n}$. -/
def encVecKernel (enc : Kernel (X × We) U) [IsMarkovKernel enc] :
    Kernel ((Fin (2 * n) → X) × We) (Fin (2 * n) → U) := vecProductKernel enc
@[simp, grind =] theorem encVecKernel_apply (enc : Kernel (X × We) U) [IsMarkovKernel enc]
    (x2n : Fin (2 * n) → X) (we : We) :
    encVecKernel enc (x2n, we) = Measure.pi fun i : Fin (2 * n) ↦ enc (x2n i, we) := by rfl
instance (enc : Kernel (X × We) U) [IsMarkovKernel enc] :
    IsMarkovKernel (encVecKernel (n := n) enc) :=
  ⟨fun _ ↦ by rw [encVecKernel_apply]; infer_instance⟩
/-- The $2n$-fold decoder kernel $P_{\hat{Y}|U, W_d}^{\otimes 2n}$. -/
def decVecKernel (dec : Kernel (U × Wd) (Fin K)) [IsMarkovKernel dec] :
    Kernel ((Fin (2 * n) → U) × Wd) (Fin (2 * n) → Fin K) := predVecKernel dec
@[simp, grind =] theorem decVecKernel_apply (dec : Kernel (U × Wd) (Fin K)) [IsMarkovKernel dec]
    (u2n : Fin (2 * n) → U) (wd : Wd) :
    decVecKernel dec (u2n, wd) = Measure.pi fun i : Fin (2 * n) ↦ dec (u2n i, wd) := by rfl
instance (dec : Kernel (U × Wd) (Fin K)) [IsMarkovKernel dec] :
    IsMarkovKernel (decVecKernel (n := n) dec) := by dsimp [decVecKernel]; infer_instance

/-- Factorization of `predVecKernel (twoStepPred enc dec)` into `encVecKernel` and `decVecKernel`.
-/
theorem predVecKernel_twoStepPred (enc : Kernel (X × We) U) [IsMarkovKernel enc]
    (dec : Kernel (U × Wd) (Fin K)) [IsMarkovKernel dec]
    (x2n : Fin (2 * n) → X) (we : We) (wd : Wd) :
    predVecKernel (twoStepPred enc dec) (x2n, (we, wd)) =
      (encVecKernel enc (x2n, we)).bind (fun u2n ↦ decVecKernel dec (u2n, wd)) := by
  have hm : Measurable (fun u2n : Fin (2 * n) → U ↦ decVecKernel dec (u2n, wd)) :=
    (decVecKernel dec).measurable.comp (by fun_prop)
  rw [predVecKernel_apply]; refine Measure.pi_eq fun s hs ↦ ?_
  rw [Measure.bind_apply (MeasurableSet.univ_pi hs) hm.aemeasurable]
  simp_rw [decVecKernel_apply, Measure.pi_pi, encVecKernel_apply]
  have hindep : ProbabilityTheory.iIndepFun (fun i (u2n : Fin (2 * n) → U) ↦ dec (u2n i, wd) (s i))
      (Measure.pi fun i : Fin (2 * n) ↦ enc (x2n i, we)) :=
    ProbabilityTheory.iIndepFun_pi (X := fun i (u : U) ↦ dec (u, wd) (s i)) fun i ↦
      ((dec.measurable_coe (hs i)).comp (measurable_id.prodMk measurable_const)).aemeasurable
  rw [ProbabilityTheory.lintegral_prod_eq_prod_lintegral_of_indepFun Finset.univ _ hindep
    fun i ↦ (dec.measurable_coe (hs i)).comp ((measurable_pi_apply i).prodMk measurable_const)]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  have hmp := MeasureTheory.measurePreserving_eval (fun j : Fin (2 * n) ↦ enc (x2n j, we)) i
  have hl := lintegral_map (μ := Measure.pi fun j : Fin (2 * n) ↦ enc (x2n j, we))
    (f := fun u : U ↦ dec (u, wd) (s i)) (g := Function.eval i)
    ((dec.measurable_coe (hs i)).comp (measurable_id.prodMk measurable_const))
    (measurable_pi_apply i)
  rw [hmp.map_eq] at hl
  rw [twoStepPred_apply, Measure.bind_apply (hs i) (Measurable.aemeasurable (by fun_prop))]
  exact hl.symm

end LearningModels

/-! ### 4. Block-Coding Compressibility Definitions -/

section BlockCoding
variable {X W : Type*} {n K : ℕ} [MeasurableSpace X] [MeasurableSpace W]

/-- Outcome of a single rearranged `2n`-sample block: $(\mathfrak{Y}^{2n}, \hat{\mathfrak{Y}}^{2n},
\pi)$. -/
abbrev BlockOutcome (n K : ℕ) :=
  (Fin (2 * n) → Fin K) × (Fin (2 * n) → Fin K) × (Fin (2 * n) → Fin (2 * n))

/-- Uniform Type-I rearrangement PMF over `swapPerm j` for `j : Fin n → Bool`. -/
def typeIRearrPMF (n : ℕ) : PMF (Equiv.Perm (Fin (2 * n))) :=
  (PMF.ofFintype (fun _ : Fin n → Bool ↦ ((2 : ℝ≥0∞) ^ n)⁻¹) (by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_pi, Fintype.card_bool,
      Finset.prod_const, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
    exact ENNReal.mul_inv_cancel (pow_ne_zero n two_ne_zero)
      (ENNReal.pow_ne_top ENNReal.ofNat_ne_top))).map swapPerm
/-- Uniform Type-II rearrangement PMF over `Equiv.Perm (Fin (2 * n))`. -/
def typeIIRearrPMF (n : ℕ) : PMF (Equiv.Perm (Fin (2 * n))) :=
  PMF.ofFintype (fun _ : Equiv.Perm (Fin (2 * n)) ↦
    (Fintype.card (Equiv.Perm (Fin (2 * n))) : ℝ≥0∞)⁻¹) (by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      exact ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
        (ENNReal.natCast_ne_top _))

/-- Empirical block distortion between $\hat{\mathfrak{Y}}^{2mn}$ and codeword `c` across `m`
blocks. -/
def blockDistortion {m : ℕ} (ω : Fin m → BlockOutcome n K)
    (c : Fin m → Fin (2 * n) → Fin K) : ℝ :=
  ((m : ℝ) * (n : ℝ))⁻¹ * ∑ b : Fin m, ∑ i : Fin n,
    (((if (ω b).1 ((ω b).2.2 (idx₂ n i)) ≠ (ω b).2.1 ((ω b).2.2 (idx₂ n i)) then (1 : ℝ) else 0) -
        (if (ω b).1 ((ω b).2.2 (idx₁ n i)) ≠ (ω b).2.1 ((ω b).2.2 (idx₁ n i)) then (1 : ℝ)
          else 0)) -
      ((if (ω b).1 ((ω b).2.2 (idx₂ n i)) ≠ c b ((ω b).2.2 (idx₂ n i)) then (1 : ℝ) else 0) -
        (if (ω b).1 ((ω b).2.2 (idx₁ n i)) ≠ c b ((ω b).2.2 (idx₁ n i)) then (1 : ℝ) else 0)))
@[simp, grind =] theorem blockDistortion_self {m : ℕ} (ω : Fin m → BlockOutcome n K) :
    blockDistortion ω (fun b ↦ (ω b).2.1) = 0 := by simp [blockDistortion]

/-- Law of a single rearranged block $(\mathfrak{Y}^{2n}, \hat{\mathfrak{Y}}^{2n}, \pi)$. -/
def singleBlockMeasure (μ : Measure (X × Fin K)) (alg : Kernel (Fin n → X × Fin K) W)
    (pred : Kernel (X × W) (Fin K)) [IsMarkovKernel pred]
    (rearr : PMF (Equiv.Perm (Fin (2 * n)))) : Measure (BlockOutcome n K) :=
  ∑ π : Equiv.Perm (Fin (2 * n)), rearr π •
    ((labelVecMeasure μ (2 * n) ⊗ₘ condPredKernel μ alg pred).map
      fun yyhat ↦ (permuteVec π⁻¹ yyhat.1, permuteVec π⁻¹ yyhat.2, (π : Fin (2 * n) → Fin (2 * n))))
instance (μ : Measure (X × Fin K)) [IsProbabilityMeasure μ] (alg : Kernel (Fin n → X × Fin K) W)
    [IsMarkovKernel alg] (pred : Kernel (X × W) (Fin K)) [IsMarkovKernel pred]
    (rearr : PMF (Equiv.Perm (Fin (2 * n)))) :
    IsProbabilityMeasure (singleBlockMeasure μ alg pred rearr) := ⟨by
  simp only [singleBlockMeasure, sum_apply, smul_apply, smul_eq_mul,
    Measure.map_apply (measurable_of_countable _) MeasurableSet.univ, preimage_univ, measure_univ,
    mul_one]; simpa [tsum_fintype] using rearr.tsum_coe⟩
/-- Product law of `m` i.i.d. rearranged blocks $(\mathfrak{Y}^{2mn}, \hat{\mathfrak{Y}}^{2mn},
\pi^m)$. -/
def blockCodingMeasure (μ : Measure (X × Fin K)) (alg : Kernel (Fin n → X × Fin K) W)
    (pred : Kernel (X × W) (Fin K)) [IsMarkovKernel pred]
    (rearr : PMF (Equiv.Perm (Fin (2 * n)))) (m : ℕ) : Measure (Fin m → BlockOutcome n K) :=
  Measure.pi fun _ : Fin m ↦ singleBlockMeasure μ alg pred rearr
instance (μ : Measure (X × Fin K)) [IsProbabilityMeasure μ] (alg : Kernel (Fin n → X × Fin K) W)
    [IsMarkovKernel alg] (pred : Kernel (X × W) (Fin K)) [IsMarkovKernel pred]
    (rearr : PMF (Equiv.Perm (Fin (2 * n)))) (m : ℕ) :
    IsProbabilityMeasure (blockCodingMeasure μ alg pred rearr m) := by
  dsimp [blockCodingMeasure]; infer_instance

/-- Fixed-size lossless achievable compression rate $R \ge 0$ (in nats per block). -/
def IsLosslessAchievableRate (μ : Measure (X × Fin K)) (alg : Kernel (Fin n → X × Fin K) W)
    (pred : Kernel (X × W) (Fin K)) [IsMarkovKernel pred]
    (rearr : PMF (Equiv.Perm (Fin (2 * n)))) (R : ℝ) : Prop :=
  0 ≤ R ∧ ∃ (C : ∀ m : ℕ, Finset (Fin m → Fin (2 * n) → Fin K)) (δ : ℕ → ℝ),
    (∀ m : ℕ, 0 < m → ((C m).card : ℝ) ≤ Real.exp ((m : ℝ) * R)) ∧
    Filter.Tendsto δ Filter.atTop (nhds 0) ∧ (∀ m : ℕ, 0 < m →
      1 - δ m ≤ (blockCodingMeasure μ alg pred rearr m).real {ω | (fun b ↦ (ω b).2.1) ∈ C m})
theorem isLosslessAchievableRate_def (μ : Measure (X × Fin K)) (alg : Kernel (Fin n → X × Fin K) W)
    (pred : Kernel (X × W) (Fin K)) [IsMarkovKernel pred]
    (rearr : PMF (Equiv.Perm (Fin (2 * n)))) (R : ℝ) : IsLosslessAchievableRate μ alg pred rearr R ↔
      0 ≤ R ∧ ∃ (C : ∀ m : ℕ, Finset (Fin m → Fin (2 * n) → Fin K)) (δ : ℕ → ℝ),
        (∀ m : ℕ, 0 < m → ((C m).card : ℝ) ≤ Real.exp ((m : ℝ) * R)) ∧
        Filter.Tendsto δ Filter.atTop (nhds 0) ∧ (∀ m : ℕ, 0 < m →
          1 - δ m ≤ (blockCodingMeasure μ alg pred rearr m).real
            {ω | (fun b ↦ (ω b).2.1) ∈ C m}) := Iff.rfl
/-- Fixed-size lossy achievable compression rate $R \ge 0$ at distortion threshold $\varepsilon$. -/
def IsLossyAchievableRate (μ : Measure (X × Fin K)) (alg : Kernel (Fin n → X × Fin K) W)
    (pred : Kernel (X × W) (Fin K)) [IsMarkovKernel pred]
    (rearr : PMF (Equiv.Perm (Fin (2 * n)))) (ε R : ℝ) : Prop :=
  0 ≤ R ∧ ∃ (C : ∀ m : ℕ, Finset (Fin m → Fin (2 * n) → Fin K)) (δ : ℕ → ℝ),
    (∀ m : ℕ, 0 < m → ((C m).card : ℝ) ≤ Real.exp ((m : ℝ) * R)) ∧
    Filter.Tendsto δ Filter.atTop (nhds 0) ∧ (∀ m : ℕ, 0 < m →
      1 - δ m ≤ (blockCodingMeasure μ alg pred rearr m).real
        {ω | ∃ c ∈ C m, blockDistortion ω c < ε})
theorem isLossyAchievableRate_def (μ : Measure (X × Fin K)) (alg : Kernel (Fin n → X × Fin K) W)
    (pred : Kernel (X × W) (Fin K)) [IsMarkovKernel pred]
    (rearr : PMF (Equiv.Perm (Fin (2 * n)))) (ε R : ℝ) :
    IsLossyAchievableRate μ alg pred rearr ε R ↔
      0 ≤ R ∧ ∃ (C : ∀ m : ℕ, Finset (Fin m → Fin (2 * n) → Fin K)) (δ : ℕ → ℝ),
        (∀ m : ℕ, 0 < m → ((C m).card : ℝ) ≤ Real.exp ((m : ℝ) * R)) ∧
        Filter.Tendsto δ Filter.atTop (nhds 0) ∧ (∀ m : ℕ, 0 < m →
          1 - δ m ≤ (blockCodingMeasure μ alg pred rearr m).real
            {ω | ∃ c ∈ C m, blockDistortion ω c < ε}) := Iff.rfl

theorem IsLosslessAchievableRate.mono {μ : Measure (X × Fin K)}
    {alg : Kernel (Fin n → X × Fin K) W} {pred : Kernel (X × W) (Fin K)} [IsMarkovKernel pred]
    {rearr : PMF (Equiv.Perm (Fin (2 * n)))} {R₁ R₂ : ℝ}
    (h : IsLosslessAchievableRate μ alg pred rearr R₁) (hR : R₁ ≤ R₂) :
    IsLosslessAchievableRate μ alg pred rearr R₂ := by
  obtain ⟨hR₁, C, δ, hcard, htend, hcov⟩ := h
  refine ⟨hR₁.trans hR, C, δ, fun m hm ↦ (hcard m hm).trans
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hR (Nat.cast_nonneg m))), htend, hcov⟩
theorem IsLossyAchievableRate.mono {μ : Measure (X × Fin K)} [IsProbabilityMeasure μ]
    {alg : Kernel (Fin n → X × Fin K) W} [IsMarkovKernel alg] {pred : Kernel (X × W) (Fin K)}
    [IsMarkovKernel pred] {rearr : PMF (Equiv.Perm (Fin (2 * n)))} {ε₁ ε₂ R₁ R₂ : ℝ}
    (h : IsLossyAchievableRate μ alg pred rearr ε₁ R₁) (hε : ε₁ ≤ ε₂) (hR : R₁ ≤ R₂) :
    IsLossyAchievableRate μ alg pred rearr ε₂ R₂ := by
  obtain ⟨hR₁, C, δ, hcard, htend, hcov⟩ := h
  refine ⟨hR₁.trans hR, C, δ, fun m hm ↦ (hcard m hm).trans (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_left hR (Nat.cast_nonneg m))), htend, fun m hm ↦
      (hcov m hm).trans (measureReal_mono fun ω ⟨c, hc, hd⟩ ↦ ⟨c, hc, hd.trans_le hε⟩)⟩
theorem IsLosslessAchievableRate.isLossyAchievableRate {μ : Measure (X × Fin K)}
    [IsProbabilityMeasure μ] {alg : Kernel (Fin n → X × Fin K) W} [IsMarkovKernel alg]
    {pred : Kernel (X × W) (Fin K)} [IsMarkovKernel pred]
    {rearr : PMF (Equiv.Perm (Fin (2 * n)))} {R ε : ℝ}
    (h : IsLosslessAchievableRate μ alg pred rearr R) (hε : 0 < ε) :
    IsLossyAchievableRate μ alg pred rearr ε R := by
  obtain ⟨hR, C, δ, hcard, htend, hcov⟩ := h
  exact ⟨hR, C, δ, hcard, htend, fun m hm ↦ (hcov m hm).trans (measureReal_mono fun ω hω ↦
    ⟨fun b ↦ (ω b).2.1, hω, by simpa using hε⟩)⟩
end BlockCoding
end Papers.arxiv_2402_03254
