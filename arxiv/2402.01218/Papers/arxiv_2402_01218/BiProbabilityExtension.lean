module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Davide Lonigro, Fattah Sakuldee, Łukasz
   Cywiński, Dariusz Chruściński, Piotr Szańkowski, "Double or nothing: a Kolmogorov extension
   theorem for multitime (bi)probabilities in quantum mechanics", arXiv:2402.01218 (v1),
   https://arxiv.org/abs/2402.01218, DOI: https://doi.org/10.22331/q-2024-08-27-1447. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.MeasureTheory.Measure.Count
public import Mathlib.MeasureTheory.VectorMeasure.WithDensity
public import Mathlib.Order.Fin.Basic
public import Mathlib.Topology.UniformSpace.UniformConvergence
public import Papers.arxiv_2402_01218.ComplexMeasureFoundations
public import Papers.arxiv_2402_01218.QuantumBiProbabilities

import Mathlib.Data.Finset.Sort
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.MeasurableSpace.Embedding
import Mathlib.MeasureTheory.VectorMeasure.SetIntegral
import Mathlib.MeasureTheory.VectorMeasure.WithDensityVec
import Papers.arxiv_2402_01218.ComplexKolmogorov
import TauCeti.MeasureTheory.VectorMeasure.WithDensity

/-!
# Kolmogorov Extension Theorem for Multitime Bi-Probabilities

This module formalizes the abstract multitime bi-probability extension theorem, discrete
finite-dimensional bi-measures, decoherence functionals, grade-2 quantum measures, and the
master-average uniform limit characterization from Lonigro, Sakuldee, Cywiński, Chruściński, and
Szańkowski, *Double or nothing: a Kolmogorov extension theorem for multitime (bi)probabilities in
quantum mechanics* (`arXiv:2402.01218v1`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2402_01218.IsBiConsistentFamily`,
  `Papers.arxiv_2402_01218.IsBiConsistentFamily.sum_eq_sum`,
  `Papers.arxiv_2402_01218.IsUniformlyBoundedBiProbFamily`,
  `Papers.arxiv_2402_01218.biProbL1Norm_eq_one_of_nonneg_of_sum_eq_one`,
  `Papers.arxiv_2402_01218.isUniformlyBoundedBiProbFamily_of_nonneg_of_sum_eq_one`:
  bi-consistency, uniform `ℓ¹` boundedness, constant total mass, and unit `ℓ¹` norm for normalized
  nonnegative families.
* `Papers.arxiv_2402_01218.biProbAverage`, `Papers.arxiv_2402_01218.norm_biProbAverage_le`,
  `Papers.arxiv_2402_01218.IsBiConsistentFamily.biProbAverage_comp`,
  `Papers.arxiv_2402_01218.IsBiConsistentFamily.norm_biProbAverage_sub_le`:
  finite-tuple expectation functional, `ℓ¹` bound, refinement invariance, and Cauchy estimate.
* `Papers.arxiv_2402_01218.discreteBiMeasure`,
  `Papers.arxiv_2402_01218.integral_discreteBiMeasure`,
  `Papers.arxiv_2402_01218.discreteBiMeasure_variation_univ_eq`,
  `Papers.arxiv_2402_01218.discreteBiMeasure_decoherence_nonneg`,
  `Papers.arxiv_2402_01218.posSemidef_discreteBiMeasure_matrix`,
  `Papers.arxiv_2402_01218.diagQuantumMeasure`,
  `Papers.arxiv_2402_01218.diagQuantumMeasure_union_three`,
  `Papers.arxiv_2402_01218.exists_diagQuantumMeasure_not_additive`:
  discrete complex bi-measures, decoherence positive semidefiniteness, and grade-2 additivity.
* `Papers.arxiv_2402_01218.biProbability_extension_theorem`,
  `Papers.arxiv_2402_01218.biProbability_extension_integral_delta`,
  `Papers.arxiv_2402_01218.biProbability_extension_theorem_integral`,
  `Papers.arxiv_2402_01218.biProbability_extension_integral_comp`,
  `Papers.arxiv_2402_01218.biProbability_extension_tendsto_average`,
  `Papers.arxiv_2402_01218.biProbability_extension_univ_eq`,
  `Papers.arxiv_2402_01218.biProbability_extension_variation_le`,
  `Papers.arxiv_2402_01218.biProbability_extension_positive`,
  `Papers.arxiv_2402_01218.restrictTrajPair`,
  `Papers.arxiv_2402_01218.biProbability_extension_map_restrictTrajPair`:
  master complex measure on `(I → Ω) × (I → Ω)`, Kronecker-delta integral formula, uniform-limit
  master average, total mass, variation bound, positivity preservation, and sub-index restriction.

## Source correspondence

* Assumption 2.1 and positive
  probability remark (`manuscript.tex:213-214`) ↔ `IsBiConsistentFamily`,
  `IsUniformlyBoundedBiProbFamily`, `biProbL1Norm_eq_one_of_nonneg_of_sum_eq_one`,
  `isUniformlyBoundedBiProbFamily_of_nonneg_of_sum_eq_one`.
* Theorem 2.2
  and Section 2 proof equations ↔ `biProbAverage`,
  `IsBiConsistentFamily.biProbAverage_comp`, `IsBiConsistentFamily.norm_biProbAverage_sub_le`,
  `biProbability_extension_theorem`, `biProbability_extension_integral_delta`,
  `biProbability_extension_theorem_integral`, `biProbability_extension_tendsto_average`.
* Remark A.9 ↔ `discreteBiMeasure`, `discreteBiMeasure_prod`,
  `integral_discreteBiMeasure`, `discreteBiMeasure_variation_univ_eq`,
  `posSemidef_discreteBiMeasure_matrix`, `diagQuantumMeasure`, `diagQuantumMeasure_union_three`,
  `exists_diagQuantumMeasure_not_additive`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2402_01218

open Filter MeasureTheory Set Topology
open scoped ComplexOrder ENNReal NNReal

section BiConsistentFamilies

/-- A family of complex bi-probability kernels indexed by strictly increasing finite tuples
`t : Fin (n + 1) ↪o I` is bi-consistent if summing both trajectory arguments independently over any
coordinate `j` recovers the kernel on the `(n + 1)`-tuple obtained by omitting `t j`. -/
def IsBiConsistentFamily {I Ω : Type*} [LinearOrder I] [Fintype Ω]
    (B : ∀ (n : ℕ), (Fin (n + 1) ↪o I) → (Fin (n + 1) → Ω) → (Fin (n + 1) → Ω) → ℂ) : Prop :=
  ∀ (n : ℕ) (t : Fin (n + 2) ↪o I) (j : Fin (n + 2)) (fPlus fMinus : Fin (n + 1) → Ω),
    ∑ a : Ω, ∑ b : Ω, B (n + 1) t (Fin.insertNth j a fPlus) (Fin.insertNth j b fMinus) =
      B n (j.succAboveOrderEmb.trans t) fPlus fMinus

/-- Definitional unfolding of `IsBiConsistentFamily`. -/
theorem isBiConsistentFamily_def {I Ω : Type*} [LinearOrder I] [Fintype Ω]
    (B : ∀ (n : ℕ), (Fin (n + 1) ↪o I) → (Fin (n + 1) → Ω) → (Fin (n + 1) → Ω) → ℂ) :
    IsBiConsistentFamily B =
      ∀ (n : ℕ) (t : Fin (n + 2) ↪o I) (j : Fin (n + 2)) (fPlus fMinus : Fin (n + 1) → Ω),
        ∑ a : Ω, ∑ b : Ω, B (n + 1) t (Fin.insertNth j a fPlus) (Fin.insertNth j b fMinus) =
          B n (j.succAboveOrderEmb.trans t) fPlus fMinus := by rfl

/-- Characterization of `IsBiConsistentFamily`. -/
@[simp, grind =]
theorem isBiConsistentFamily_iff {I Ω : Type*} [LinearOrder I] [Fintype Ω]
    {B : ∀ (n : ℕ), (Fin (n + 1) ↪o I) → (Fin (n + 1) → Ω) → (Fin (n + 1) → Ω) → ℂ} :
    IsBiConsistentFamily B ↔
      ∀ (n : ℕ) (t : Fin (n + 2) ↪o I) (j : Fin (n + 2)) (fPlus fMinus : Fin (n + 1) → Ω),
        ∑ a : Ω, ∑ b : Ω, B (n + 1) t (Fin.insertNth j a fPlus) (Fin.insertNth j b fMinus) =
          B n (j.succAboveOrderEmb.trans t) fPlus fMinus := by rfl

/-- A family of complex bi-probability kernels is uniformly bounded if its `ℓ¹` norms are bounded
above uniformly over all finite ordered tuples in `I`. -/
def IsUniformlyBoundedBiProbFamily {I Ω : Type*} [LinearOrder I] [Fintype Ω]
    (B : ∀ (n : ℕ), (Fin (n + 1) ↪o I) → (Fin (n + 1) → Ω) → (Fin (n + 1) → Ω) → ℂ) : Prop :=
  BddAbove { r : ℝ | ∃ (n : ℕ) (t : Fin (n + 1) ↪o I), r = biProbL1Norm (B n t) }

/-- Definitional unfolding of `IsUniformlyBoundedBiProbFamily`. -/
theorem isUniformlyBoundedBiProbFamily_def {I Ω : Type*} [LinearOrder I] [Fintype Ω]
    (B : ∀ (n : ℕ), (Fin (n + 1) ↪o I) → (Fin (n + 1) → Ω) → (Fin (n + 1) → Ω) → ℂ) :
    IsUniformlyBoundedBiProbFamily B =
      BddAbove { r : ℝ | ∃ (n : ℕ) (t : Fin (n + 1) ↪o I), r = biProbL1Norm (B n t) } := by rfl

/-- Explicit upper-bound characterization of `IsUniformlyBoundedBiProbFamily`. -/
@[simp]
theorem isUniformlyBoundedBiProbFamily_iff {I Ω : Type*} [LinearOrder I] [Fintype Ω]
    {B : ∀ (n : ℕ), (Fin (n + 1) ↪o I) → (Fin (n + 1) → Ω) → (Fin (n + 1) → Ω) → ℂ} :
    IsUniformlyBoundedBiProbFamily B ↔
      ∃ C : ℝ, ∀ (n : ℕ) (t : Fin (n + 1) ↪o I), biProbL1Norm (B n t) ≤ C := by
  refine ⟨fun ⟨C, hC⟩ ↦ ⟨C, fun n t ↦ hC ⟨n, t, rfl⟩⟩, fun ⟨C, hC⟩ ↦ ⟨C, ?_⟩⟩
  rintro r ⟨n, t, rfl⟩; exact hC n t

/-- Any nonnegative normalized bi-probability kernel has `ℓ¹` norm equal to `1`. -/
theorem biProbL1Norm_eq_one_of_nonneg_of_sum_eq_one {Ω : Type*} [Fintype Ω] {n : ℕ}
    {B : (Fin n → Ω) → (Fin n → Ω) → ℂ} (hnn : ∀ fPlus fMinus, 0 ≤ B fPlus fMinus)
    (hsum : ∑ fPlus : Fin n → Ω, ∑ fMinus : Fin n → Ω, B fPlus fMinus = 1) :
    biProbL1Norm B = 1 := by
  have hnorm : ∀ fPlus fMinus, ‖B fPlus fMinus‖ = (B fPlus fMinus).re := fun fPlus fMinus ↦ by
    obtain ⟨hre, him⟩ := Complex.nonneg_iff.mp (hnn fPlus fMinus)
    have hEq : B fPlus fMinus = ((B fPlus fMinus).re : ℂ) := Complex.ext rfl (by simp [him])
    conv_lhs => rw [hEq]
    rw [Complex.norm_real, Real.norm_of_nonneg hre]
  rw [biProbL1Norm_def]; simp_rw [hnorm, ← Complex.re_sum]; rw [hsum, Complex.one_re]

/-- Any family of nonnegative normalized bi-probability kernels is uniformly bounded. -/
theorem isUniformlyBoundedBiProbFamily_of_nonneg_of_sum_eq_one {I Ω : Type*}
    [LinearOrder I] [Fintype Ω]
    {B : ∀ (n : ℕ), (Fin (n + 1) ↪o I) → (Fin (n + 1) → Ω) → (Fin (n + 1) → Ω) → ℂ}
    (hnn : ∀ n t fPlus fMinus, 0 ≤ B n t fPlus fMinus)
    (hsum : ∀ n t, ∑ fPlus : Fin (n + 1) → Ω, ∑ fMinus : Fin (n + 1) → Ω,
      B n t fPlus fMinus = 1) :
    IsUniformlyBoundedBiProbFamily B :=
  isUniformlyBoundedBiProbFamily_iff.mpr ⟨1, fun n t ↦
    (biProbL1Norm_eq_one_of_nonneg_of_sum_eq_one (hnn n t) (hsum n t)).le⟩

/-- Restriction of a bi-consistent family along an order embedding `ι : J ↪o I` remains
bi-consistent. -/
theorem IsBiConsistentFamily.comp_orderEmbedding {I J Ω : Type*}
    [LinearOrder I] [LinearOrder J] [Fintype Ω]
    {B : ∀ (n : ℕ), (Fin (n + 1) ↪o I) → (Fin (n + 1) → Ω) → (Fin (n + 1) → Ω) → ℂ}
    (hbc : IsBiConsistentFamily B) (ι : J ↪o I) :
    IsBiConsistentFamily (fun n (t : Fin (n + 1) ↪o J) ↦ B n (t.trans ι)) :=
  fun n t j fPlus fMinus ↦ hbc n (t.trans ι) j fPlus fMinus

/-- Restriction of a uniformly bounded bi-probability family along an order embedding `ι : J ↪o I`
remains uniformly bounded. -/
theorem IsUniformlyBoundedBiProbFamily.comp_orderEmbedding {I J Ω : Type*}
    [LinearOrder I] [LinearOrder J] [Fintype Ω]
    {B : ∀ (n : ℕ), (Fin (n + 1) ↪o I) → (Fin (n + 1) → Ω) → (Fin (n + 1) → Ω) → ℂ}
    (hbdd : IsUniformlyBoundedBiProbFamily B) (ι : J ↪o I) :
    IsUniformlyBoundedBiProbFamily (fun n (t : Fin (n + 1) ↪o J) ↦ B n (t.trans ι)) := by
  obtain ⟨C, hC⟩ := isUniformlyBoundedBiProbFamily_iff.mp hbdd
  exact isUniformlyBoundedBiProbFamily_iff.mpr ⟨C, fun n t ↦ hC n (t.trans ι)⟩

end BiConsistentFamilies

section BiProbAverage

/-- Finite-tuple expectation functional pairing a bi-probability kernel `B` with a complex
observable `X` on `(Fin n → Ω) × (Fin n → Ω)`. -/
def biProbAverage {Ω : Type*} [Fintype Ω] {n : ℕ}
    (B X : (Fin n → Ω) → (Fin n → Ω) → ℂ) : ℂ :=
  ∑ fPlus : Fin n → Ω, ∑ fMinus : Fin n → Ω, B fPlus fMinus * X fPlus fMinus

/-- Definitional unfolding of `biProbAverage`. -/
theorem biProbAverage_def {Ω : Type*} [Fintype Ω] {n : ℕ}
    (B X : (Fin n → Ω) → (Fin n → Ω) → ℂ) :
    biProbAverage B X =
      ∑ fPlus : Fin n → Ω, ∑ fMinus : Fin n → Ω, B fPlus fMinus * X fPlus fMinus := by rfl

/-- Evaluation of `biProbAverage` on the zero observable vanishes. -/
@[simp]
theorem biProbAverage_zero {Ω : Type*} [Fintype Ω] {n : ℕ}
    (B : (Fin n → Ω) → (Fin n → Ω) → ℂ) :
    biProbAverage B 0 = 0 := by simp [biProbAverage_def]

/-- Additivity of `biProbAverage` in the observable argument. -/
@[simp]
theorem biProbAverage_add {Ω : Type*} [Fintype Ω] {n : ℕ}
    (B X Y : (Fin n → Ω) → (Fin n → Ω) → ℂ) :
    biProbAverage B (X + Y) = biProbAverage B X + biProbAverage B Y := by
  simp only [biProbAverage_def, Pi.add_apply, mul_add, Finset.sum_add_distrib]

/-- Subtraction linearity of `biProbAverage` in the observable argument. -/
@[simp]
theorem biProbAverage_sub {Ω : Type*} [Fintype Ω] {n : ℕ}
    (B X Y : (Fin n → Ω) → (Fin n → Ω) → ℂ) :
    biProbAverage B (X - Y) = biProbAverage B X - biProbAverage B Y := by
  simp only [biProbAverage_def, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]

/-- Complex scalar homogeneity of `biProbAverage` in the observable argument. -/
@[simp]
theorem biProbAverage_smul {Ω : Type*} [Fintype Ω] {n : ℕ}
    (B : (Fin n → Ω) → (Fin n → Ω) → ℂ) (c : ℂ) (X : (Fin n → Ω) → (Fin n → Ω) → ℂ) :
    biProbAverage B (c • X) = c * biProbAverage B X := by
  rw [biProbAverage_def, biProbAverage_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun fPlus _ ↦ ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun fMinus _ ↦ by simp only [Pi.smul_apply, smul_eq_mul]; ring

/-- Supremum-`ℓ¹` bound for `biProbAverage`: if `‖X f⁺ f⁻‖ ≤ M` pointwise, then
`‖biProbAverage B X‖ ≤ M * biProbL1Norm B`. -/
theorem norm_biProbAverage_le {Ω : Type*} [Fintype Ω] {n : ℕ}
    (B : (Fin n → Ω) → (Fin n → Ω) → ℂ) {X : (Fin n → Ω) → (Fin n → Ω) → ℂ} {M : ℝ}
    (hX : ∀ fPlus fMinus, ‖X fPlus fMinus‖ ≤ M) :
    ‖biProbAverage B X‖ ≤ M * biProbL1Norm B := by
  rw [biProbAverage_def, biProbL1Norm_def]
  calc
    ‖∑ fPlus : Fin n → Ω, ∑ fMinus : Fin n → Ω, B fPlus fMinus * X fPlus fMinus‖
        ≤ ∑ fPlus : Fin n → Ω, ∑ fMinus : Fin n → Ω, ‖B fPlus fMinus * X fPlus fMinus‖ :=
      (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ ↦ norm_sum_le _ _)
    _ = ∑ fPlus : Fin n → Ω, ∑ fMinus : Fin n → Ω, ‖B fPlus fMinus‖ * ‖X fPlus fMinus‖ := by
      simp_rw [norm_mul]
    _ ≤ ∑ fPlus : Fin n → Ω, ∑ fMinus : Fin n → Ω, ‖B fPlus fMinus‖ * M :=
      Finset.sum_le_sum fun fPlus _ ↦ Finset.sum_le_sum fun fMinus _ ↦
        mul_le_mul_of_nonneg_left (hX fPlus fMinus) (norm_nonneg _)
    _ = M * ∑ fPlus : Fin n → Ω, ∑ fMinus : Fin n → Ω, ‖B fPlus fMinus‖ := by
      simp_rw [← Finset.sum_mul, mul_comm]

private lemma sum_insertNth_reindex {Ω β : Type*} [Fintype Ω] [AddCommMonoid β] {k : ℕ}
    (j : Fin (k + 1)) (F : (Fin (k + 1) → Ω) → β) :
    ∑ g : Fin (k + 1) → Ω, F g = ∑ f : Fin k → Ω, ∑ a : Ω, F (Fin.insertNth j a f) := by
  let e : Ω × (Fin k → Ω) ≃ (Fin (k + 1) → Ω) := j.insertNthEquiv (fun _ ↦ Ω)
  rw [← Equiv.sum_comp e F, Fintype.sum_prod_type, Finset.sum_comm]; rfl

private lemma orderEmbedding_fin_self_apply {m : ℕ} (ι : Fin m ↪o Fin m) (i : Fin m) :
    ι i = i := by
  have hle : ∀ k : ℕ, (hk : k < m) → k ≤ (ι ⟨k, hk⟩).val := fun k ↦ by
    induction k with
    | zero => intro _; exact Nat.zero_le _
    | succ k ih =>
      intro hk
      have hlt : (ι ⟨k, Nat.lt_of_succ_lt hk⟩).val < (ι ⟨k + 1, hk⟩).val :=
        ι.strictMono (Fin.mk_lt_mk.mpr (Nat.lt_succ_self k))
      exact Nat.succ_le_of_lt (lt_of_le_of_lt (ih (Nat.lt_of_succ_lt hk)) hlt)
  have hsum : ∑ x : Fin m, (ι x).val = ∑ x : Fin m, x.val :=
    Fintype.sum_bijective ι (Finite.injective_iff_bijective.mp ι.injective) _ _ (fun _ ↦ rfl)
  have heq := (Finset.sum_eq_sum_iff_of_le (s := Finset.univ)
    (fun x _ ↦ hle x.val x.isLt)).mp hsum.symm
  exact Fin.ext (heq i (Finset.mem_univ i)).symm

private lemma biProbAverage_succAbove_step {I Ω : Type*} [LinearOrder I] [Fintype Ω]
    {B : ∀ (n : ℕ), (Fin (n + 1) ↪o I) → (Fin (n + 1) → Ω) → (Fin (n + 1) → Ω) → ℂ}
    (hbc : IsBiConsistentFamily B) {k : ℕ} (t : Fin (k + 2) ↪o I) (j : Fin (k + 2))
    (X : (Fin (k + 1) → Ω) → (Fin (k + 1) → Ω) → ℂ) :
    biProbAverage (B k (j.succAboveOrderEmb.trans t)) X =
      biProbAverage (B (k + 1) t)
        (fun gPlus gMinus ↦ X (gPlus ∘ j.succAbove) (gMinus ∘ j.succAbove)) := by
  have hcomp : ∀ (a : Ω) (f : Fin (k + 1) → Ω),
      (Fin.insertNth j a f) ∘ j.succAbove = f := fun a f ↦
    funext fun i ↦ Fin.insertNth_apply_succAbove (α := fun _ ↦ Ω) j a f i
  rw [biProbAverage_def, biProbAverage_def]
  conv_rhs => rw [sum_insertNth_reindex j]
  simp_rw [sum_insertNth_reindex j, hcomp]
  refine Finset.sum_congr rfl fun fPlus _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun fMinus _ ↦ ?_
  rw [← hbc k t j fPlus fMinus, Finset.sum_mul]
  exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_mul _ _ _

/-- Refinement compatibility of `biProbAverage`: for any bi-consistent family `B`, pulling an
observable `X` back along an order embedding `ι : Fin (m + 1) ↪o Fin (n + 1)` leaves its
expectation unchanged. -/
theorem IsBiConsistentFamily.biProbAverage_comp {I Ω : Type*} [LinearOrder I] [Fintype Ω]
    {B : ∀ (n : ℕ), (Fin (n + 1) ↪o I) → (Fin (n + 1) → Ω) → (Fin (n + 1) → Ω) → ℂ}
    (hbc : IsBiConsistentFamily B) {m n : ℕ} (ι : Fin (m + 1) ↪o Fin (n + 1))
    (t : Fin (n + 1) ↪o I) (X : (Fin (m + 1) → Ω) → (Fin (m + 1) → Ω) → ℂ) :
    biProbAverage (B m (ι.trans t)) X =
      biProbAverage (B n t) (fun fPlus fMinus ↦ X (fPlus ∘ ι) (fMinus ∘ ι)) := by
  induction n generalizing m with
  | zero =>
    have hm : m = 0 := by simpa using Fintype.card_le_of_injective ι ι.injective
    subst hm
    have ht : ι.trans t = t :=
      DFunLike.coe_injective (funext fun i ↦ congrArg t (orderEmbedding_fin_self_apply ι i))
    have hc : ∀ f : Fin 1 → Ω, f ∘ ι = f := fun f ↦
      funext fun i ↦ congrArg f (orderEmbedding_fin_self_apply ι i)
    simp_rw [ht, hc]
  | succ k ih =>
    by_cases hsurj : Function.Surjective ι
    · have hm : m = k + 1 := by
        simpa using Fintype.card_of_bijective (⟨ι.injective, hsurj⟩ : Function.Bijective ι)
      subst hm
      have ht : ι.trans t = t :=
        DFunLike.coe_injective (funext fun i ↦ congrArg t (orderEmbedding_fin_self_apply ι i))
      have hc : ∀ f : Fin (k + 2) → Ω, f ∘ ι = f := fun f ↦
        funext fun i ↦ congrArg f (orderEmbedding_fin_self_apply ι i)
      simp_rw [ht, hc]
    · simp only [Function.Surjective, not_forall, not_exists] at hsurj
      obtain ⟨j, hj⟩ := hsurj
      choose g hg using fun i : Fin (m + 1) ↦ Fin.exists_succAbove_eq (hj i)
      let ι' : Fin (m + 1) ↪o Fin (k + 1) := OrderEmbedding.ofMapLEIff g fun a b ↦ by
        rw [← Fin.succAbove_le_succAbove_iff (p := j), hg a, hg b, ι.le_iff_le]
      have hι : ι = ι'.trans j.succAboveOrderEmb :=
        DFunLike.coe_injective (funext fun i ↦ (hg i).symm)
      have hassoc : (ι'.trans j.succAboveOrderEmb).trans t =
          ι'.trans (j.succAboveOrderEmb.trans t) := DFunLike.coe_injective rfl
      rw [hι, hassoc, ih ι' (j.succAboveOrderEmb.trans t),
        biProbAverage_succAbove_step hbc t j]; rfl

private lemma exists_common_orderEmbedding {I : Type*} [LinearOrder I] {n₁ n₂ : ℕ}
    (t₁ : Fin (n₁ + 1) ↪o I) (t₂ : Fin (n₂ + 1) ↪o I) :
    ∃ (N : ℕ) (t : Fin (N + 1) ↪o I)
      (ι₁ : Fin (n₁ + 1) ↪o Fin (N + 1)) (ι₂ : Fin (n₂ + 1) ↪o Fin (N + 1)),
      ι₁.trans t = t₁ ∧ ι₂.trans t = t₂ := by
  let S : Finset I := Finset.univ.image t₁ ∪ Finset.univ.image t₂
  have hpos : 0 < S.card := Finset.card_pos.mpr
    ⟨t₁ 0, Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ 0))⟩
  let N : ℕ := S.card - 1
  have hS : S.card = N + 1 := (Nat.sub_add_cancel hpos).symm
  let t : Fin (N + 1) ↪o I := S.orderEmbOfFin hS
  have hfactor : ∀ {m : ℕ} (u : Fin m ↪o I), (∀ i, u i ∈ S) →
      ∃ ι : Fin m ↪o Fin (N + 1), ι.trans t = u := fun u hu ↦ by
    have hmem : ∀ i, ∃ j : Fin (N + 1), t j = u i := fun i ↦ by
      have hi : u i ∈ Set.range t := by rw [Finset.range_orderEmbOfFin]; exact hu i
      exact hi
    choose g hg using hmem
    exact ⟨OrderEmbedding.ofMapLEIff g fun a b ↦ by rw [← t.le_iff_le, hg a, hg b, u.le_iff_le],
      DFunLike.coe_injective (funext hg)⟩
  obtain ⟨ι₁, hι₁⟩ := hfactor t₁ fun i ↦
    Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
  obtain ⟨ι₂, hι₂⟩ := hfactor t₂ fun i ↦
    Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
  exact ⟨N, t, ι₁, ι₂, hι₁, hι₂⟩

/-- Constant total mass of a bi-consistent family across any two ordered tuples `t₁` and `t₂`. -/
theorem IsBiConsistentFamily.sum_eq_sum {I Ω : Type*} [LinearOrder I] [Fintype Ω]
    {B : ∀ (n : ℕ), (Fin (n + 1) ↪o I) → (Fin (n + 1) → Ω) → (Fin (n + 1) → Ω) → ℂ}
    (hbc : IsBiConsistentFamily B) {n₁ n₂ : ℕ}
    (t₁ : Fin (n₁ + 1) ↪o I) (t₂ : Fin (n₂ + 1) ↪o I) :
    ∑ fPlus : Fin (n₁ + 1) → Ω, ∑ fMinus : Fin (n₁ + 1) → Ω, B n₁ t₁ fPlus fMinus =
      ∑ fPlus : Fin (n₂ + 1) → Ω, ∑ fMinus : Fin (n₂ + 1) → Ω, B n₂ t₂ fPlus fMinus := by
  obtain ⟨N, t, ι₁, ι₂, rfl, rfl⟩ := exists_common_orderEmbedding t₁ t₂
  have h₁ := hbc.biProbAverage_comp ι₁ t (fun _ _ ↦ (1 : ℂ))
  have h₂ := hbc.biProbAverage_comp ι₂ t (fun _ _ ↦ (1 : ℂ))
  simpa only [biProbAverage_def, mul_one] using h₁.trans h₂.symm

/-- Two-tuple Cauchy estimate for `biProbAverage`: if `B` is bi-consistent with `ℓ¹` norm bounded
by `C`, and two observables `X₁`, `X₂` on ordered tuples `t₁`, `t₂` differ by at most `ε ≥ 0` along
every trajectory pair in `(I → Ω) × (I → Ω)`, then their expectations differ by at most `C * ε`. -/
theorem IsBiConsistentFamily.norm_biProbAverage_sub_le {I Ω : Type*} [LinearOrder I] [Fintype Ω]
    {B : ∀ (n : ℕ), (Fin (n + 1) ↪o I) → (Fin (n + 1) → Ω) → (Fin (n + 1) → Ω) → ℂ}
    (hbc : IsBiConsistentFamily B) {C : ℝ}
    (hC : ∀ (n : ℕ) (t : Fin (n + 1) ↪o I), biProbL1Norm (B n t) ≤ C)
    {n₁ n₂ : ℕ} {t₁ : Fin (n₁ + 1) ↪o I} {t₂ : Fin (n₂ + 1) ↪o I}
    {X₁ : (Fin (n₁ + 1) → Ω) → (Fin (n₁ + 1) → Ω) → ℂ}
    {X₂ : (Fin (n₂ + 1) → Ω) → (Fin (n₂ + 1) → Ω) → ℂ} {ε : ℝ} (hε : 0 ≤ ε)
    (hX : ∀ p : (I → Ω) × (I → Ω), ‖X₁ (p.1 ∘ t₁) (p.2 ∘ t₁) - X₂ (p.1 ∘ t₂) (p.2 ∘ t₂)‖ ≤ ε) :
    ‖biProbAverage (B n₁ t₁) X₁ - biProbAverage (B n₂ t₂) X₂‖ ≤ C * ε := by
  classical
  obtain ⟨N, t, ι₁, ι₂, rfl, rfl⟩ := exists_common_orderEmbedding t₁ t₂
  rw [hbc.biProbAverage_comp ι₁ t X₁, hbc.biProbAverage_comp ι₂ t X₂, ← biProbAverage_sub]
  refine (norm_biProbAverage_le (B N t) (M := ε) fun fPlus fMinus ↦ ?_).trans ?_
  · let extTraj (f : Fin (N + 1) → Ω) (s : I) : Ω :=
      if hs : ∃ j : Fin (N + 1), t j = s then f hs.choose else f 0
    have hext : ∀ f : Fin (N + 1) → Ω, extTraj f ∘ t = f := fun f ↦ funext fun j ↦ by
      have hj : ∃ k : Fin (N + 1), t k = t j := ⟨j, rfl⟩
      dsimp [extTraj]; simp only [hj, ↓reduceDIte]
      exact congrArg f (t.injective hj.choose_spec)
    have hcomp : ∀ (f : Fin (N + 1) → Ω) {m : ℕ} (ι : Fin (m + 1) ↪o Fin (N + 1)),
        f ∘ ι = extTraj f ∘ (ι.trans t) := fun f _ ι ↦ by
      conv_lhs => rw [← hext f]
      rfl
    simpa only [Pi.sub_apply, hcomp fPlus ι₁, hcomp fMinus ι₁,
      hcomp fPlus ι₂, hcomp fMinus ι₂] using hX (extTraj fPlus, extTraj fMinus)
  · rw [mul_comm]; exact mul_le_mul_of_nonneg_right (hC N t) hε

end BiProbAverage

section DiscreteBiMeasuresAndGrade2

private lemma measurableSet_of_finite_measurableSingleton {α : Type*} [Finite α]
    [MeasurableSpace α] [MeasurableSingletonClass α] (A : Set α) : MeasurableSet A :=
  A.toFinite.measurableSet

private lemma integral_count_fintype_complex {α : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (f : α → ℂ) :
    ∫ x, f x ∂(Measure.count : Measure α) = ∑ x : α, f x := by
  rw [integral_fintype Integrable.of_finite]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [measureReal_def, Measure.count_singleton, ENNReal.toReal_one, one_smul]

/-- Discrete complex bi-measure on `(Fin n → Ω) × (Fin n → Ω)` induced by a bi-probability kernel
`B`. -/
def discreteBiMeasure {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (B : (Fin n → Ω) → (Fin n → Ω) → ℂ) :
    ComplexMeasure ((Fin n → Ω) × (Fin n → Ω)) :=
  Measure.count.withDensityᵥ (fun p ↦ B p.1 p.2)

/-- Definitional unfolding of `discreteBiMeasure`. -/
theorem discreteBiMeasure_def {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (B : (Fin n → Ω) → (Fin n → Ω) → ℂ) :
    discreteBiMeasure B = Measure.count.withDensityᵥ (fun p ↦ B p.1 p.2) := by rfl

/-- Evaluation of `discreteBiMeasure` on any subset `A` sums `B p.1 p.2` over all pairs `p ∈ A`. -/
@[simp]
theorem discreteBiMeasure_apply {Ω : Type*} [Fintype Ω] [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] {n : ℕ} (B : (Fin n → Ω) → (Fin n → Ω) → ℂ)
    (A : Set ((Fin n → Ω) × (Fin n → Ω))) [DecidablePred (· ∈ A)] :
    discreteBiMeasure B A = ∑ p ∈ Finset.univ.filter (· ∈ A), B p.1 p.2 := by
  have hA : MeasurableSet A := measurableSet_of_finite_measurableSingleton A
  rw [discreteBiMeasure_def, withDensityᵥ_apply Integrable.of_finite hA,
    ← integral_indicator hA, integral_count_fintype_complex, Finset.sum_filter]
  exact Finset.sum_congr rfl fun p _ ↦ by by_cases hp : p ∈ A <;> simp [hp]

/-- Product-set evaluation of `discreteBiMeasure` on `APlus ×ˢ AMinus`. -/
theorem discreteBiMeasure_prod {Ω : Type*} [Fintype Ω] [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] {n : ℕ} (B : (Fin n → Ω) → (Fin n → Ω) → ℂ)
    (APlus AMinus : Set (Fin n → Ω)) [DecidablePred (· ∈ APlus)] [DecidablePred (· ∈ AMinus)] :
    discreteBiMeasure B (APlus ×ˢ AMinus) =
      ∑ fPlus ∈ Finset.univ.filter (· ∈ APlus),
        ∑ fMinus ∈ Finset.univ.filter (· ∈ AMinus), B fPlus fMinus := by
  classical
  rw [discreteBiMeasure_apply, Finset.sum_filter, Fintype.sum_prod_type]
  simp_rw [Finset.sum_filter]
  exact Finset.sum_congr rfl fun fPlus _ ↦ by by_cases hp : fPlus ∈ APlus <;> simp [hp, mem_prod]

/-- Singleton evaluation of `discreteBiMeasure` recovers the point value `B fPlus fMinus`. -/
theorem discreteBiMeasure_singleton {Ω : Type*} [Finite Ω] [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] {n : ℕ} (B : (Fin n → Ω) → (Fin n → Ω) → ℂ)
    (fPlus fMinus : Fin n → Ω) :
    discreteBiMeasure B {(fPlus, fMinus)} = B fPlus fMinus := by
  classical
  let _ : Fintype Ω := Fintype.ofFinite Ω
  rw [discreteBiMeasure_apply, Finset.sum_filter, Finset.sum_eq_single (fPlus, fMinus)]
  · simp
  · intro p _ hp; simp [hp]
  · intro h; exact False.elim (h (Finset.mem_univ _))

/-- Integration against `discreteBiMeasure B` equals the finite sum `biProbAverage B`. -/
theorem integral_discreteBiMeasure {Ω : Type*} [Fintype Ω] [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] {n : ℕ} (B : (Fin n → Ω) → (Fin n → Ω) → ℂ)
    (X : ((Fin n → Ω) × (Fin n → Ω)) → ℂ) :
    ∫ᵛ p, X p ∂[ContinuousLinearMap.mul ℝ ℂ; discreteBiMeasure B] =
      biProbAverage B (fun fPlus fMinus ↦ X (fPlus, fMinus)) := by
  have : IsFiniteMeasure (Measure.count.withDensityᵥ (fun p : (Fin n → Ω) × (Fin n → Ω) ↦
      B p.1 p.2)).variation := VectorMeasure.isFiniteMeasure_variation _
  rw [discreteBiMeasure_def,
    VectorMeasure.integral_withDensityᵥ (ContinuousLinearMap.mul ℝ ℂ)
      Integrable.of_finite Integrable.of_finite,
    integral_count_fintype_complex, Fintype.sum_prod_type, biProbAverage_def]
  exact Finset.sum_congr rfl fun fPlus _ ↦ Finset.sum_congr rfl fun fMinus _ ↦
    mul_comm (X (fPlus, fMinus)) (B fPlus fMinus)

/-- The total variation of `discreteBiMeasure B` on `Set.univ` equals `biProbL1Norm B`. -/
theorem discreteBiMeasure_variation_univ_eq {Ω : Type*} [Fintype Ω] [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] {n : ℕ} (B : (Fin n → Ω) → (Fin n → Ω) → ℂ) :
    (discreteBiMeasure B).variation.real Set.univ = biProbL1Norm B := by
  rw [discreteBiMeasure_def, Measure.variation_withDensityᵥ Integrable.of_finite,
    measureReal_def, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    lintegral_fintype]
  have hcount : ∀ p : (Fin n → Ω) × (Fin n → Ω),
      ‖B p.1 p.2‖ₑ * Measure.count {p} = ENNReal.ofReal ‖B p.1 p.2‖ := fun p ↦ by
    rw [Measure.count_singleton, mul_one, eNorm_eq_nnNorm, ENNReal.coe_nnreal_eq, coe_nnNorm]
  simp_rw [hcount]
  rw [ENNReal.toReal_sum (fun _ _ ↦ ENNReal.ofReal_ne_top)]
  simp_rw [ENNReal.toReal_ofReal (norm_nonneg _)]
  rw [Fintype.sum_prod_type, biProbL1Norm_def]

private lemma star_eq_of_sesquilinear_nonneg {α : Type*} [Fintype α] {B : α → α → ℂ}
    (hpsd : ∀ Z : α → ℂ, 0 ≤ ∑ u : α, ∑ v : α, Z u * B u v * star (Z v)) (a b : α) :
    star (B b a) = B a b := by
  classical
  let H : α → α → ℂ := fun u v ↦ B u v - star (B v u)
  have hstar_im : ∀ w : ℂ, w.im = 0 → star w = w := fun w hw ↦
    Complex.ext rfl (by rw [Complex.star_def, Complex.conj_im, hw, neg_zero])
  have hQ : ∀ Z : α → ℂ, ∑ u : α, ∑ v : α, Z u * H u v * star (Z v) = 0 := fun Z ↦ by
    have hstar_self := hstar_im _ (Complex.nonneg_iff.mp (hpsd Z)).2.symm
    have hstar_sum : star (∑ u : α, ∑ v : α, Z u * B u v * star (Z v)) =
        ∑ u : α, ∑ v : α, Z u * star (B v u) * star (Z v) := by
      simp only [star_sum, star_mul, star_star]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    have hsub : ∑ u : α, ∑ v : α, Z u * H u v * star (Z v) =
        (∑ u : α, ∑ v : α, Z u * B u v * star (Z v)) -
          star (∑ u : α, ∑ v : α, Z u * B u v * star (Z v)) := by
      rw [hstar_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun v _ ↦ by dsimp [H]; ring
    rw [hsub, hstar_self, sub_self]
  have hdiag : ∀ x : α, H x x = 0 := fun x ↦ by
    have hx := hQ (fun u ↦ if u = x then 1 else 0)
    rw [Finset.sum_eq_single x] at hx
    · rw [Finset.sum_eq_single x] at hx
      · simpa using hx
      · intro v _ hv; simp [hv]
      · intro h; exact False.elim (h (Finset.mem_univ x))
    · intro u _ hu; simp [hu]
    · intro h; exact False.elim (h (Finset.mem_univ x))
  have hH_zero : H a b = 0 := by
    by_cases hab : a = b
    · subst hab; exact hdiag a
    · have hba : b ≠ a := Ne.symm hab
      let pair : Finset α := {a, b}
      have hpair : ∀ c : ℂ, H a b * star c + c * H b a = 0 := fun c ↦ by
        let Z : α → ℂ := fun u ↦ if u = a then 1 else if u = b then c else 0
        have hout : ∀ u ∉ pair, Z u = 0 := fun u hu ↦ by
          have hua : u ≠ a := fun h ↦ hu (by simp [pair, h])
          have hub : u ≠ b := fun h ↦ hu (by simp [pair, h])
          simp [Z, hua, hub]
        have hs1 : ∑ u : α, ∑ v : α, Z u * H u v * star (Z v) =
            ∑ u ∈ pair, ∑ v ∈ pair, Z u * H u v * star (Z v) := by
          rw [← Finset.sum_subset (Finset.subset_univ pair)]
          · refine Finset.sum_congr rfl fun u _ ↦ ?_
            rw [← Finset.sum_subset (Finset.subset_univ pair)]
            intro v _ hv; simp [hout v hv]
          · intro u _ hu; simp [hout u hu]
        have hval := hQ Z; rw [hs1] at hval
        simpa [pair, Finset.sum_pair hab, Z, hba, hdiag a, hdiag b] using hval
      have h1 : H a b + H b a = 0 := by simpa using hpair 1
      have hI : H a b * (-Complex.I) + Complex.I * H b a = 0 := by simpa using hpair Complex.I
      have h2 : H a b - H b a = 0 := by
        have hmul : Complex.I * (H a b * (-Complex.I) + Complex.I * H b a) = 0 := by
          rw [hI, mul_zero]
        have hring : Complex.I * (H a b * (-Complex.I) + Complex.I * H b a) = H a b - H b a := by
          calc Complex.I * (H a b * (-Complex.I) + Complex.I * H b a)
              = -(Complex.I * Complex.I) * H a b + (Complex.I * Complex.I) * H b a := by ring
            _ = H a b - H b a := by rw [Complex.I_mul_I]; ring
        rwa [hring] at hmul
      have htwo : (2 : ℂ) * H a b = 0 := by
        calc (2 : ℂ) * H a b = (H a b + H b a) + (H a b - H b a) := by ring
          _ = 0 := by rw [h1, h2, add_zero]
      exact (mul_eq_zero.mp htwo).resolve_left two_ne_zero
  exact (sub_eq_zero.mp hH_zero).symm

/-- Decoherence functional nonnegativity: if a bi-probability kernel `B` is positive semidefinite
against all complex test functions, then for every finite collection of events `A : κ → Set _` and
weights `c : κ → ℂ`, the quadratic form of `discreteBiMeasure B (A j ×ˢ A k)` is nonnegative. -/
theorem discreteBiMeasure_decoherence_nonneg {Ω κ : Type*} [Fintype Ω] [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] [Fintype κ] {n : ℕ} {B : (Fin n → Ω) → (Fin n → Ω) → ℂ}
    (hpsd : ∀ Z : (Fin n → Ω) → ℂ,
      0 ≤ ∑ fPlus : Fin n → Ω, ∑ fMinus : Fin n → Ω,
        Z fPlus * B fPlus fMinus * star (Z fMinus))
    (A : κ → Set (Fin n → Ω)) (c : κ → ℂ) :
    0 ≤ ∑ j : κ, ∑ k : κ, c j * discreteBiMeasure B (A j ×ˢ A k) * star (c k) := by
  classical
  let Z : (Fin n → Ω) → ℂ := fun f ↦ ∑ j : κ, if f ∈ A j then c j else 0
  have hEq :
      ∑ fPlus : Fin n → Ω, ∑ fMinus : Fin n → Ω, Z fPlus * B fPlus fMinus * star (Z fMinus) =
        ∑ j : κ, ∑ k : κ, c j * discreteBiMeasure B (A j ×ˢ A k) * star (c k) := by
    have hexp : ∀ fPlus fMinus : Fin n → Ω,
        Z fPlus * B fPlus fMinus * star (Z fMinus) =
          ∑ j : κ, ∑ k : κ, (if fPlus ∈ A j then c j else 0) * B fPlus fMinus *
            (if fMinus ∈ A k then star (c k) else 0) := fun fPlus fMinus ↦ by
      change (∑ j : κ, if fPlus ∈ A j then c j else 0) * B fPlus fMinus *
        star (∑ k : κ, if fMinus ∈ A k then c k else 0) = _
      rw [star_sum, Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ ↦ by by_cases hm : fMinus ∈ A k <;> simp [hm]
    simp_rw [hexp]
    conv_lhs => arg 2; ext fPlus; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    conv_lhs => arg 2; ext fPlus; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [discreteBiMeasure_prod, Finset.sum_filter, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun fPlus _ ↦ ?_
    by_cases hp : fPlus ∈ A j
    · simp only [hp, ↓reduceIte]; rw [Finset.sum_filter, Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun fMinus _ ↦ by by_cases hm : fMinus ∈ A k <;> simp [hm]
    · simp [hp]
  rw [← hEq]; exact hpsd Z

/-- Positive semidefiniteness of the decoherence matrix `(discreteBiMeasure B (A j ×ˢ A k))_{j,k}`
associated with any family of events `A : κ → Set (Fin n → Ω)`. -/
theorem posSemidef_discreteBiMeasure_matrix {Ω κ : Type*} [Fintype Ω] [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] {n : ℕ} {B : (Fin n → Ω) → (Fin n → Ω) → ℂ}
    (hpsd : ∀ Z : (Fin n → Ω) → ℂ,
      0 ≤ ∑ fPlus : Fin n → Ω, ∑ fMinus : Fin n → Ω,
        Z fPlus * B fPlus fMinus * star (Z fMinus))
    (A : κ → Set (Fin n → Ω)) :
    (Matrix.of fun j k : κ ↦ discreteBiMeasure B (A j ×ˢ A k)).PosSemidef := by
  classical
  refine ⟨?_, fun x ↦ ?_⟩
  · ext j k
    change star (discreteBiMeasure B (A k ×ˢ A j)) = discreteBiMeasure B (A j ×ˢ A k)
    rw [discreteBiMeasure_prod, discreteBiMeasure_prod, star_sum]
    simp_rw [star_sum, star_eq_of_sesquilinear_nonneg hpsd]; exact Finset.sum_comm
  · have hquad := discreteBiMeasure_decoherence_nonneg hpsd
      (fun j : x.support ↦ A j.1) (fun j : x.support ↦ star (x j.1))
    have hsum :
        (x.sum fun j xj ↦ x.sum fun k xk ↦
          star xj * (Matrix.of fun a b : κ ↦ discreteBiMeasure B (A a ×ˢ A b)) j k * xk) =
        ∑ j : x.support, ∑ k : x.support,
          star (x j.1) * discreteBiMeasure B (A j.1 ×ˢ A k.1) * star (star (x k.1)) := by
      simp only [Finsupp.sum, Matrix.of_apply, star_star]
      rw [← Finset.sum_coe_sort x.support]
      exact Finset.sum_congr rfl fun j _ ↦ (Finset.sum_coe_sort x.support _).symm
    rwa [hsum]

/-- Diagonal grade-2 quantum measure `μ(A) := ν(A ×ˢ A)` associated with a complex measure `ν` on a
product space `α × α`. -/
def diagQuantumMeasure {α : Type*} [MeasurableSpace α]
    (ν : ComplexMeasure (α × α)) (A : Set α) : ℂ :=
  ν (A ×ˢ A)

/-- Definitional unfolding of `diagQuantumMeasure`. -/
theorem diagQuantumMeasure_def {α : Type*} [MeasurableSpace α] (ν : ComplexMeasure (α × α)) :
    diagQuantumMeasure ν = fun A ↦ ν (A ×ˢ A) := by rfl

/-- Evaluation of `diagQuantumMeasure` on a set `A`. -/
@[simp]
theorem diagQuantumMeasure_apply {α : Type*} [MeasurableSpace α]
    (ν : ComplexMeasure (α × α)) (A : Set α) :
    diagQuantumMeasure ν A = ν (A ×ˢ A) := by rfl

/-- For any positive semidefinite bi-probability kernel `B`, the diagonal quantum measure
`diagQuantumMeasure (discreteBiMeasure B)` takes nonnegative real values on all sets. -/
theorem diagQuantumMeasure_discreteBiMeasure_nonneg {Ω : Type*} [Fintype Ω] [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] {n : ℕ} {B : (Fin n → Ω) → (Fin n → Ω) → ℂ}
    (hpsd : ∀ Z : (Fin n → Ω) → ℂ,
      0 ≤ ∑ fPlus : Fin n → Ω, ∑ fMinus : Fin n → Ω,
        Z fPlus * B fPlus fMinus * star (Z fMinus))
    (A : Set (Fin n → Ω)) :
    0 ≤ diagQuantumMeasure (discreteBiMeasure B) A := by
  simpa using discreteBiMeasure_decoherence_nonneg hpsd (fun _ : Unit ↦ A) (fun _ ↦ 1)

private lemma complexMeasure_union_prod {α : Type*} [MeasurableSpace α]
    (ν : ComplexMeasure (α × α)) {A₁ A₂ B : Set α}
    (hA₁ : MeasurableSet A₁) (hA₂ : MeasurableSet A₂) (hB : MeasurableSet B)
    (hd : Disjoint A₁ A₂) :
    ν ((A₁ ∪ A₂) ×ˢ B) = ν (A₁ ×ˢ B) + ν (A₂ ×ˢ B) := by
  have hdisj : Disjoint (A₁ ×ˢ B) (A₂ ×ˢ B) :=
    Set.disjoint_left.mpr fun p hp₁ hp₂ ↦ Set.disjoint_left.mp hd hp₁.1 hp₂.1
  rw [Set.union_prod, VectorMeasure.of_union hdisj (hA₁.prod hB) (hA₂.prod hB)]

private lemma complexMeasure_prod_union {α : Type*} [MeasurableSpace α]
    (ν : ComplexMeasure (α × α)) {A B₁ B₂ : Set α}
    (hA : MeasurableSet A) (hB₁ : MeasurableSet B₁) (hB₂ : MeasurableSet B₂)
    (hd : Disjoint B₁ B₂) :
    ν (A ×ˢ (B₁ ∪ B₂)) = ν (A ×ˢ B₁) + ν (A ×ˢ B₂) := by
  have hdisj : Disjoint (A ×ˢ B₁) (A ×ˢ B₂) :=
    Set.disjoint_left.mpr fun p hp₁ hp₂ ↦ Set.disjoint_left.mp hd hp₁.2 hp₂.2
  rw [Set.prod_union, VectorMeasure.of_union hdisj (hA.prod hB₁) (hA.prod hB₂)]

/-- Grade-2 (Sorkin) additivity of `diagQuantumMeasure`: for any complex measure `ν` on `α × α` and
any three pairwise disjoint measurable sets `A₁`, `A₂`, `A₃`, the diagonal value on `A₁ ∪ A₂ ∪ A₃`
equals the sum over pairwise unions minus the sum over individual sets. -/
theorem diagQuantumMeasure_union_three {α : Type*} [MeasurableSpace α]
    (ν : ComplexMeasure (α × α)) {A₁ A₂ A₃ : Set α}
    (h₁ : MeasurableSet A₁) (h₂ : MeasurableSet A₂) (h₃ : MeasurableSet A₃)
    (hd₁₂ : Disjoint A₁ A₂) (hd₂₃ : Disjoint A₂ A₃) (hd₁₃ : Disjoint A₁ A₃) :
    diagQuantumMeasure ν (A₁ ∪ A₂ ∪ A₃) =
      diagQuantumMeasure ν (A₁ ∪ A₂) + diagQuantumMeasure ν (A₂ ∪ A₃) +
        diagQuantumMeasure ν (A₁ ∪ A₃) -
        diagQuantumMeasure ν A₁ - diagQuantumMeasure ν A₂ - diagQuantumMeasure ν A₃ := by
  have hd₁₂_₃ : Disjoint (A₁ ∪ A₂) A₃ := hd₁₃.union_left hd₂₃
  simp only [diagQuantumMeasure_apply]
  rw [complexMeasure_union_prod ν (h₁.union h₂) h₃ (h₁.union h₂ |>.union h₃) hd₁₂_₃,
    complexMeasure_prod_union ν (h₁.union h₂) (h₁.union h₂) h₃ hd₁₂_₃,
    complexMeasure_prod_union ν h₃ (h₁.union h₂) h₃ hd₁₂_₃,
    complexMeasure_union_prod ν h₁ h₂ h₃ hd₁₂, complexMeasure_prod_union ν h₃ h₁ h₂ hd₁₂,
    complexMeasure_union_prod ν h₁ h₂ (h₁.union h₂) hd₁₂,
    complexMeasure_prod_union ν h₁ h₁ h₂ hd₁₂, complexMeasure_prod_union ν h₂ h₁ h₂ hd₁₂,
    complexMeasure_union_prod ν h₂ h₃ (h₂.union h₃) hd₂₃,
    complexMeasure_prod_union ν h₂ h₂ h₃ hd₂₃, complexMeasure_prod_union ν h₃ h₂ h₃ hd₂₃,
    complexMeasure_union_prod ν h₁ h₃ (h₁.union h₃) hd₁₃,
    complexMeasure_prod_union ν h₁ h₁ h₃ hd₁₃, complexMeasure_prod_union ν h₃ h₁ h₃ hd₁₃]
  ring

/-- Ordinary finite additivity fails for diagonal quantum measures: there exist a normalized
positive semidefinite bi-probability kernel on `Fin 1 → Bool` and disjoint events whose diagonal
quantum measure of the union differs from the sum of their individual diagonal quantum measures. -/
theorem exists_diagQuantumMeasure_not_additive :
    ∃ (B : (Fin 1 → Bool) → (Fin 1 → Bool) → ℂ) (A₁ A₂ : Set (Fin 1 → Bool)),
      (∑ fPlus : Fin 1 → Bool, ∑ fMinus : Fin 1 → Bool, B fPlus fMinus = 1) ∧
      (∀ Z : (Fin 1 → Bool) → ℂ,
        0 ≤ ∑ fPlus : Fin 1 → Bool, ∑ fMinus : Fin 1 → Bool,
          Z fPlus * B fPlus fMinus * star (Z fMinus)) ∧
      Disjoint A₁ A₂ ∧
      diagQuantumMeasure (discreteBiMeasure B) (A₁ ∪ A₂) ≠
        diagQuantumMeasure (discreteBiMeasure B) A₁ +
          diagQuantumMeasure (discreteBiMeasure B) A₂ := by
  let B : (Fin 1 → Bool) → (Fin 1 → Bool) → ℂ := fun _ _ ↦ (1 / 4 : ℂ)
  let fTrue : Fin 1 → Bool := fun _ ↦ true
  let fFalse : Fin 1 → Bool := fun _ ↦ false
  have hne_tf : fTrue ≠ fFalse := fun h ↦ Bool.noConfusion (congrFun h 0)
  have huniv : (Finset.univ : Finset (Fin 1 → Bool)) = {fTrue, fFalse} := by
    ext f; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    cases h0 : f 0
    · right; ext i; rw [Subsingleton.elim i 0]; exact h0
    · left; ext i; rw [Subsingleton.elim i 0]; exact h0
  refine ⟨B, {fTrue}, {fFalse}, ?_, ?_, Set.disjoint_singleton.mpr hne_tf, ?_⟩
  · simp [B, huniv, Finset.sum_pair hne_tf]; norm_num
  · intro Z
    have hmul : (∑ fPlus : Fin 1 → Bool, ∑ fMinus : Fin 1 → Bool,
        Z fPlus * B fPlus fMinus * star (Z fMinus)) =
        (((‖∑ f : Fin 1 → Bool, Z f‖ ^ 2 / 4 : ℝ) : ℂ)) := by
      have h1 : (∑ fPlus : Fin 1 → Bool, ∑ fMinus : Fin 1 → Bool,
          Z fPlus * B fPlus fMinus * star (Z fMinus)) =
          (1 / 4 : ℂ) * ((∑ f : Fin 1 → Bool, Z f) * star (∑ f : Fin 1 → Bool, Z f)) := by
        rw [star_sum, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun fPlus _ ↦ ?_
        rw [Finset.mul_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun fMinus _ ↦ by dsimp [B]; ring
      rw [h1, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; ring
    rw [hmul]; exact Complex.zero_le_real.mpr (by positivity)
  · simp only [diagQuantumMeasure_apply]
    have hA1 : discreteBiMeasure B ({fTrue} ×ˢ {fTrue}) = (1 / 4 : ℂ) := by
      rw [Set.singleton_prod_singleton, discreteBiMeasure_singleton]
    have hA2 : discreteBiMeasure B ({fFalse} ×ˢ {fFalse}) = (1 / 4 : ℂ) := by
      rw [Set.singleton_prod_singleton, discreteBiMeasure_singleton]
    have hU : ({fTrue} ∪ {fFalse} : Set (Fin 1 → Bool)) = Set.univ := by
      ext f
      have hf : f ∈ (Finset.univ : Finset (Fin 1 → Bool)) := Finset.mem_univ f
      rw [huniv, Finset.mem_insert, Finset.mem_singleton] at hf
      simp only [Set.mem_union, Set.mem_singleton_iff, Set.mem_univ, iff_true]; exact hf
    have hA12 : discreteBiMeasure B (({fTrue} ∪ {fFalse}) ×ˢ ({fTrue} ∪ {fFalse})) = 1 := by
      classical
      rw [hU, discreteBiMeasure_prod]; simp [huniv, Finset.sum_pair hne_tf, B]; norm_num
    rw [hA12, hA1, hA2]; norm_num

end DiscreteBiMeasuresAndGrade2

section BiProbabilityExtensionTheorem

private structure DiscreteCompact (α : Type*) where
  val : α

private def discreteCompactEquiv (α : Type*) : DiscreteCompact α ≃ α :=
  ⟨DiscreteCompact.val, DiscreteCompact.mk, fun ⟨_⟩ ↦ rfl, fun _ ↦ rfl⟩

private instance instFintypeDiscreteCompact {α : Type*} [Fintype α] :
    Fintype (DiscreteCompact α) :=
  Fintype.ofEquiv α (discreteCompactEquiv α).symm

private instance instMetricSpaceDiscreteCompact (α : Type*) : MetricSpace (DiscreteCompact α) where
  dist x y := @ite ℝ (x = y) (Classical.propDecidable (x = y)) 0 1
  dist_self x := by simp
  dist_comm x y := by classical by_cases h : x = y <;> simp [h, eq_comm]
  dist_triangle x y z := by
    classical by_cases hxy : x = y <;> by_cases hyz : y = z <;> by_cases hxz : x = z <;> simp_all
  edist_dist x y := by classical by_cases h : x = y <;> simp [h]
  eq_of_dist_eq_zero {x y} h := by classical by_contra hne; simp [hne] at h

private instance instDiscreteTopologyDiscreteCompact (α : Type*) :
    DiscreteTopology (DiscreteCompact α) := by
  classical
  rw [discreteTopology_iff_singleton_mem_nhds]; intro x; rw [Metric.mem_nhds_iff]
  refine ⟨1 / 2, by norm_num, fun y hy ↦ ?_⟩
  rw [Metric.mem_ball] at hy
  change @ite ℝ (y = x) (Classical.propDecidable (y = x)) 0 1 < 1 / 2 at hy
  rw [Set.mem_singleton_iff]; by_contra hne; simp [hne] at hy; linarith

private instance instCompactSpaceDiscreteCompact {α : Type*} [Finite α] :
    CompactSpace (DiscreteCompact α) := by
  have : Finite (DiscreteCompact α) := Finite.of_equiv α (discreteCompactEquiv α).symm
  exact Finite.compactSpace

private instance instMeasurableSpaceDiscreteCompact (α : Type*) :
    MeasurableSpace (DiscreteCompact α) := borel (DiscreteCompact α)

private instance instBorelSpaceDiscreteCompact (α : Type*) :
    BorelSpace (DiscreteCompact α) := ⟨rfl⟩

private instance instMeasurableSingletonClassDiscreteCompact (α : Type*) :
    MeasurableSingletonClass (DiscreteCompact α) :=
  ⟨fun x ↦ isClosed_discrete {x} |>.measurableSet⟩

private def discreteCompactPairMeasEquiv {Ω : Type*} [Finite Ω] [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] : DiscreteCompact (Ω × Ω) ≃ᵐ Ω × Ω where
  toEquiv := discreteCompactEquiv (Ω × Ω)
  measurable_toFun := fun _ _ ↦ (isOpen_discrete _).measurableSet
  measurable_invFun := fun s _ ↦ measurableSet_of_finite_measurableSingleton (_ ⁻¹' s)

private def trajPairMeasEquiv (I : Type*) {Ω : Type*} [Finite Ω] [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] : (I → DiscreteCompact (Ω × Ω)) ≃ᵐ (I → Ω) × (I → Ω) :=
  (MeasurableEquiv.piCongrRight fun _ : I ↦ discreteCompactPairMeasEquiv).trans
    (MeasurableEquiv.arrowProdEquivProdArrow Ω Ω I)

@[simp]
private lemma trajPairMeasEquiv_apply {I Ω : Type*} [Finite Ω] [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] (f : I → DiscreteCompact (Ω × Ω)) :
    trajPairMeasEquiv I f = (fun r ↦ (f r).val.1, fun r ↦ (f r).val.2) := rfl

@[simp]
private lemma trajPairMeasEquiv_symm_apply {I Ω : Type*} [Finite Ω] [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] (p : (I → Ω) × (I → Ω)) (r : I) :
    (trajPairMeasEquiv I).symm p r = ⟨(p.1 r, p.2 r)⟩ := rfl

private lemma card_image_embedding {I : Type*} [LinearOrder I] {m : ℕ} (s : Fin m ↪ I) :
    (Finset.univ.image s).card = m := by
  rw [Finset.card_image_of_injective _ s.injective, Finset.card_fin]

private def sortedTuple {I : Type*} [LinearOrder I] {m : ℕ} (s : Fin m ↪ I) : Fin m ↪o I :=
  (Finset.univ.image s).orderEmbOfFin (card_image_embedding s)

private lemma exists_sortedTuple_eq {I : Type*} [LinearOrder I] {m : ℕ}
    (s : Fin m ↪ I) (i : Fin m) : ∃ j : Fin m, sortedTuple s j = s i := by
  have hi : s i ∈ Set.range (sortedTuple s) := by
    rw [sortedTuple, Finset.range_orderEmbOfFin]
    exact Finset.mem_image_of_mem _ (Finset.mem_univ i)
  exact hi

private def sortingPerm {I : Type*} [LinearOrder I] {m : ℕ} (s : Fin m ↪ I) :
    Equiv.Perm (Fin m) :=
  Equiv.ofBijective (fun i ↦ (exists_sortedTuple_eq s i).choose)
    (Finite.injective_iff_bijective.mp fun a b hab ↦
      s.injective (by
        rw [← (exists_sortedTuple_eq s a).choose_spec,
          ← (exists_sortedTuple_eq s b).choose_spec, hab]))

private lemma sortedTuple_sortingPerm {I : Type*} [LinearOrder I] {m : ℕ}
    (s : Fin m ↪ I) (i : Fin m) : sortedTuple s (sortingPerm s i) = s i :=
  (exists_sortedTuple_eq s i).choose_spec

private lemma sortedTuple_of_orderEmbedding {I : Type*} [LinearOrder I] {m : ℕ}
    (t : Fin m ↪o I) : sortedTuple t.toEmbedding = t :=
  DFunLike.coe_injective
    (Finset.orderEmbOfFin_unique (card_image_embedding t.toEmbedding)
      (fun i ↦ Finset.mem_image_of_mem _ (Finset.mem_univ i)) t.strictMono).symm

private lemma sortingPerm_of_orderEmbedding {I : Type*} [LinearOrder I] {m : ℕ}
    (t : Fin m ↪o I) : sortingPerm t.toEmbedding = Equiv.refl (Fin m) := by
  refine Equiv.ext fun i ↦ t.injective ?_
  have h := sortedTuple_sortingPerm t.toEmbedding i
  rwa [sortedTuple_of_orderEmbedding] at h

private def liftedBiKernel {I Ω : Type*} [LinearOrder I]
    (B : ∀ (n : ℕ), (Fin (n + 1) ↪o I) → (Fin (n + 1) → Ω) → (Fin (n + 1) → Ω) → ℂ)
    (n : ℕ) (s : Fin (n + 1) ↪ I) (y : Fin (n + 1) → DiscreteCompact (Ω × Ω)) : ℂ :=
  B n (sortedTuple s)
    (fun j ↦ (y ((sortingPerm s).symm j)).val.1)
    (fun j ↦ (y ((sortingPerm s).symm j)).val.2)

private def liftedBiMeasureFamily {I Ω : Type*} [LinearOrder I]
    (B : ∀ (n : ℕ), (Fin (n + 1) ↪o I) → (Fin (n + 1) → Ω) → (Fin (n + 1) → Ω) → ℂ)
    (n : ℕ) (s : Fin (n + 1) ↪ I) :
    ComplexMeasure (Fin (n + 1) → DiscreteCompact (Ω × Ω)) :=
  Measure.count.withDensityᵥ (liftedBiKernel B n s)

private lemma liftedBiMeasureFamily_apply {I Ω : Type*} [LinearOrder I] [Fintype Ω]
    (B : ∀ (n : ℕ), (Fin (n + 1) ↪o I) → (Fin (n + 1) → Ω) → (Fin (n + 1) → Ω) → ℂ)
    (n : ℕ) (s : Fin (n + 1) ↪ I) (A : Set (Fin (n + 1) → DiscreteCompact (Ω × Ω)))
    [DecidablePred (· ∈ A)] :
    liftedBiMeasureFamily B n s A = ∑ y ∈ Finset.univ.filter (· ∈ A), liftedBiKernel B n s y := by
  have hA : MeasurableSet A := measurableSet_of_finite_measurableSingleton A
  rw [liftedBiMeasureFamily, withDensityᵥ_apply Integrable.of_finite hA,
    ← integral_indicator hA, integral_count_fintype_complex, Finset.sum_filter]
  exact Finset.sum_congr rfl fun y _ ↦ by by_cases hy : y ∈ A <;> simp [hy]

private lemma liftedBiKernel_perm {I Ω : Type*} [LinearOrder I]
    (B : ∀ (n : ℕ), (Fin (n + 1) ↪o I) → (Fin (n + 1) → Ω) → (Fin (n + 1) → Ω) → ℂ)
    (n : ℕ) (s : Fin (n + 1) ↪ I) (σ : Equiv.Perm (Fin (n + 1)))
    (y : Fin (n + 1) → DiscreteCompact (Ω × Ω)) :
    liftedBiKernel B n (σ.toEmbedding.trans s) (fun i ↦ y (σ i)) = liftedBiKernel B n s y := by
  have himg : Finset.univ.image (σ.toEmbedding.trans s) = Finset.univ.image s := by
    ext x; simp only [Finset.mem_image, Finset.mem_univ, true_and, Function.Embedding.trans_apply,
      Equiv.toEmbedding_apply]
    exact ⟨fun ⟨i, hi⟩ ↦ ⟨σ i, hi⟩, fun ⟨j, hj⟩ ↦ ⟨σ.symm j, by simpa using hj⟩⟩
  have hsort : sortedTuple (σ.toEmbedding.trans s) = sortedTuple s :=
    DFunLike.coe_injective <| Finset.orderEmbOfFin_unique (card_image_embedding s)
      (fun i ↦ by rw [← himg]; exact Finset.orderEmbOfFin_mem _ _ i)
      (sortedTuple (σ.toEmbedding.trans s)).strictMono
  have hperm_fwd : ∀ i : Fin (n + 1),
      sortingPerm (σ.toEmbedding.trans s) i = sortingPerm s (σ i) := fun i ↦ by
    apply (sortedTuple s).injective
    have h1 := sortedTuple_sortingPerm (σ.toEmbedding.trans s) i
    rw [hsort] at h1
    exact h1.trans (sortedTuple_sortingPerm s (σ i)).symm
  have hperm : ∀ j : Fin (n + 1),
      σ ((sortingPerm (σ.toEmbedding.trans s)).symm j) = (sortingPerm s).symm j := fun j ↦ by
    apply (sortingPerm s).injective
    rw [← hperm_fwd ((sortingPerm (σ.toEmbedding.trans s)).symm j),
      Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  dsimp [liftedBiKernel]; rw [hsort]; simp_rw [hperm]

private lemma isConsistent_liftedBiMeasureFamily {I Ω : Type*} [LinearOrder I] [Fintype Ω]
    {B : ∀ (n : ℕ), (Fin (n + 1) ↪o I) → (Fin (n + 1) → Ω) → (Fin (n + 1) → Ω) → ℂ}
    (hbc : IsBiConsistentFamily B) :
    IsConsistentComplexFamily (M := fun _ : I ↦ DiscreteCompact (Ω × Ω))
      (liftedBiMeasureFamily B) := by
  classical
  rw [isConsistentComplexFamily_iff]
  refine ⟨fun n s σ A _ ↦ ?_, fun n s A _ ↦ ?_⟩
  · rw [liftedBiMeasureFamily_apply, liftedBiMeasureFamily_apply]
    let e : (Fin (n + 1) → DiscreteCompact (Ω × Ω)) ≃
        (Fin (n + 1) → DiscreteCompact (Ω × Ω)) := Equiv.arrowCongr σ.symm (Equiv.refl _)
    have he_apply : ∀ y i, e y i = y (σ i) := fun _ _ ↦ by simp [e, Equiv.arrowCongr]
    simp_rw [Finset.sum_filter]
    conv_rhs => rw [← Equiv.sum_comp e]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    have hmem : e y ∈ Set.univ.pi (fun i ↦ A (σ i)) ↔ y ∈ Set.univ.pi A := by
      simp only [Set.mem_univ_pi, he_apply]
      exact ⟨fun h j ↦ by simpa using h (σ.symm j), fun h i ↦ h (σ i)⟩
    by_cases hy : y ∈ Set.univ.pi A
    · have hey : e y ∈ Set.univ.pi (fun i ↦ A (σ i)) := hmem.mpr hy
      simp only [hy, hey, ↓reduceIte]; rw [funext (he_apply y), liftedBiKernel_perm]
    · have hey : e y ∉ Set.univ.pi (fun i ↦ A (σ i)) := fun h ↦ hy (hmem.mp h)
      simp [hy, hey]
  · rw [liftedBiMeasureFamily_apply, liftedBiMeasureFamily_apply]
    let s₀ : Fin (n + 1) ↪ I := Fin.castSuccEmb.trans s
    let j : Fin (n + 2) := sortingPerm s (Fin.last (n + 1))
    have hsort : j.succAboveOrderEmb.trans (sortedTuple s) = sortedTuple s₀ := by
      refine DFunLike.coe_injective (Finset.orderEmbOfFin_unique (card_image_embedding s₀)
        ?_ ((sortedTuple s).strictMono.comp j.succAboveOrderEmb.strictMono))
      intro k
      have hne_last : (sortingPerm s).symm (j.succAbove k) ≠ Fin.last (n + 1) := fun h ↦
        Fin.succAbove_ne j k (by simpa [j] using congrArg (sortingPerm s) h)
      obtain ⟨i, hi⟩ := Fin.exists_castSucc_eq.mpr hne_last
      have hs : sortedTuple s (j.succAbove k) = s₀ i := by
        have h1 := sortedTuple_sortingPerm s ((sortingPerm s).symm (j.succAbove k))
        rw [Equiv.apply_symm_apply] at h1; rw [h1, ← hi]; rfl
      change sortedTuple s (j.succAbove k) ∈ _
      exact hs ▸ Finset.mem_image_of_mem _ (Finset.mem_univ i)
    have hperm_succ : ∀ k : Fin (n + 1),
        (sortingPerm s).symm (j.succAbove k) = ((sortingPerm s₀).symm k).castSucc := fun k ↦ by
      apply s.injective
      have h0 := sortedTuple_sortingPerm s ((sortingPerm s).symm (j.succAbove k))
      rw [Equiv.apply_symm_apply] at h0
      have h1 : sortedTuple s (j.succAbove k) = sortedTuple s₀ k := by rw [← hsort]; rfl
      have h2 := sortedTuple_sortingPerm s₀ ((sortingPerm s₀).symm k)
      rw [Equiv.apply_symm_apply] at h2
      exact h0.symm.trans (h1.trans h2)
    have hperm_j : (sortingPerm s).symm j = Fin.last (n + 1) :=
      (sortingPerm s).symm_apply_apply (Fin.last (n + 1))
    let snocEquiv : DiscreteCompact (Ω × Ω) × (Fin (n + 1) → DiscreteCompact (Ω × Ω)) ≃
        (Fin (n + 2) → DiscreteCompact (Ω × Ω)) :=
      Fin.snocEquiv (fun _ ↦ DiscreteCompact (Ω × Ω))
    simp_rw [Finset.sum_filter]
    rw [← Equiv.sum_comp snocEquiv, Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun y₀ _ ↦ ?_
    have hcast : ∀ w : DiscreteCompact (Ω × Ω),
        snocEquiv (w, y₀) ∈ (fun y (i : Fin (n + 1)) ↦ y i.castSucc) ⁻¹' A ↔ y₀ ∈ A := fun w ↦ by
      have hw : (fun i : Fin (n + 1) ↦ (snocEquiv (w, y₀)) i.castSucc) = y₀ :=
        funext fun i ↦ Fin.snoc_castSucc (α := fun _ ↦ DiscreteCompact (Ω × Ω)) w y₀ i
      simp [Set.mem_preimage, hw]
    by_cases hy₀ : y₀ ∈ A
    · have hsum_w :
          (∑ w : DiscreteCompact (Ω × Ω),
            if snocEquiv (w, y₀) ∈ (fun y (i : Fin (n + 1)) ↦ y i.castSucc) ⁻¹' A then
              liftedBiKernel B (n + 1) s (snocEquiv (w, y₀)) else 0) =
          ∑ w : DiscreteCompact (Ω × Ω), liftedBiKernel B (n + 1) s (snocEquiv (w, y₀)) :=
        Finset.sum_congr rfl fun w _ ↦ by simp [(hcast w).mpr hy₀]
      simp only [hy₀, ↓reduceIte]; rw [hsum_w,
        ← Equiv.sum_comp (discreteCompactEquiv (Ω × Ω)).symm, Fintype.sum_prod_type]
      let fPlus : Fin (n + 1) → Ω := fun k ↦ (y₀ ((sortingPerm s₀).symm k)).val.1
      let fMinus : Fin (n + 1) → Ω := fun k ↦ (y₀ ((sortingPerm s₀).symm k)).val.2
      have hval : ∀ q : Ω × Ω,
          (fun r : Fin (n + 2) ↦ (snocEquiv (⟨q⟩, y₀) ((sortingPerm s).symm r)).val) =
            Fin.insertNth j q (fun k ↦ (y₀ ((sortingPerm s₀).symm k)).val) :=
        fun q ↦ funext fun r ↦ by
          by_cases hr : r = j
          · subst hr
            change (Fin.snoc (α := fun _ ↦ DiscreteCompact (Ω × Ω)) y₀ ⟨q⟩
              ((sortingPerm s).symm j)).val = _
            rw [hperm_j, Fin.snoc_last, j.insertNth_apply_same]
          · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hr
            change (Fin.snoc (α := fun _ ↦ DiscreteCompact (Ω × Ω)) y₀ ⟨q⟩
              ((sortingPerm s).symm (j.succAbove k))).val = _
            rw [hperm_succ k, Fin.snoc_castSucc,
              Fin.insertNth_apply_succAbove (α := fun _ ↦ Ω × Ω)]
      have hsum :
          (∑ a : Ω, ∑ b : Ω, liftedBiKernel B (n + 1) s (snocEquiv (⟨(a, b)⟩, y₀))) =
            B n (j.succAboveOrderEmb.trans (sortedTuple s)) fPlus fMinus := by
        rw [← hbc n (sortedTuple s) j fPlus fMinus]
        refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
        dsimp [liftedBiKernel]
        have h1 : (fun r ↦ (snocEquiv (⟨(a, b)⟩, y₀) ((sortingPerm s).symm r)).val.1) =
            Fin.insertNth j a fPlus := funext fun r ↦ by
          have hr := congrArg Prod.fst (congrFun (hval (a, b)) r)
          by_cases h : r = j
          · subst h; simpa [Fin.insertNth_apply_same] using hr
          · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq h
            simpa [Fin.insertNth_apply_succAbove (α := fun _ ↦ Ω),
              Fin.insertNth_apply_succAbove (α := fun _ ↦ Ω × Ω)] using hr
        have h2 : (fun r ↦ (snocEquiv (⟨(a, b)⟩, y₀) ((sortingPerm s).symm r)).val.2) =
            Fin.insertNth j b fMinus := funext fun r ↦ by
          have hr := congrArg Prod.snd (congrFun (hval (a, b)) r)
          by_cases h : r = j
          · subst h; simpa [Fin.insertNth_apply_same] using hr
          · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq h
            simpa [Fin.insertNth_apply_succAbove (α := fun _ ↦ Ω),
              Fin.insertNth_apply_succAbove (α := fun _ ↦ Ω × Ω)] using hr
        rw [h1, h2]
      change liftedBiKernel B n s₀ y₀ =
        ∑ a : Ω, ∑ b : Ω, liftedBiKernel B (n + 1) s (snocEquiv (⟨(a, b)⟩, y₀))
      rw [hsum]; dsimp [liftedBiKernel]; rw [hsort]
    · simp only [hy₀, ↓reduceIte]
      exact (Finset.sum_eq_zero fun w _ ↦ by simp [mt (hcast w).mp hy₀]).symm

private lemma liftedBiMeasureFamily_variation_univ {I Ω : Type*} [LinearOrder I] [Fintype Ω]
    (B : ∀ (n : ℕ), (Fin (n + 1) ↪o I) → (Fin (n + 1) → Ω) → (Fin (n + 1) → Ω) → ℂ)
    (n : ℕ) (s : Fin (n + 1) ↪ I) :
    (liftedBiMeasureFamily B n s).variation.real Set.univ =
      biProbL1Norm (B n (sortedTuple s)) := by
  rw [liftedBiMeasureFamily, Measure.variation_withDensityᵥ Integrable.of_finite,
    measureReal_def, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    lintegral_fintype]
  have hcount : ∀ y : Fin (n + 1) → DiscreteCompact (Ω × Ω),
      ‖liftedBiKernel B n s y‖ₑ * Measure.count {y} =
        ENNReal.ofReal ‖liftedBiKernel B n s y‖ := fun y ↦ by
    rw [Measure.count_singleton, mul_one, eNorm_eq_nnNorm, ENNReal.coe_nnreal_eq, coe_nnNorm]
  simp_rw [hcount]
  rw [ENNReal.toReal_sum (fun _ _ ↦ ENNReal.ofReal_ne_top)]
  simp_rw [ENNReal.toReal_ofReal (norm_nonneg _)]
  let e : (Fin (n + 1) → DiscreteCompact (Ω × Ω)) ≃ (Fin (n + 1) → Ω) × (Fin (n + 1) → Ω) :=
    (Equiv.arrowCongr (sortingPerm s) (discreteCompactEquiv (Ω × Ω))).trans
      (Equiv.arrowProdEquivProdArrow (Fin (n + 1)) (fun _ ↦ Ω) (fun _ ↦ Ω))
  have he : ∀ y, ‖liftedBiKernel B n s y‖ = ‖B n (sortedTuple s) (e y).1 (e y).2‖ := fun _ ↦ rfl
  simp_rw [he]
  rw [Equiv.sum_comp e (fun q ↦ ‖B n (sortedTuple s) q.1 q.2‖), Fintype.sum_prod_type,
    biProbL1Norm_def]

private lemma measurableSet_trajPairCylinder {I Ω : Type*} [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] {m : ℕ} (t : Fin m → I) (fPlus fMinus : Fin m → Ω) :
    MeasurableSet
      { p : (I → Ω) × (I → Ω) | ∀ j : Fin m, p.1 (t j) = fPlus j ∧ p.2 (t j) = fMinus j } := by
  have hEq : { p : (I → Ω) × (I → Ω) | ∀ j : Fin m, p.1 (t j) = fPlus j ∧ p.2 (t j) = fMinus j } =
      ⋂ j : Fin m, ((fun p : (I → Ω) × (I → Ω) ↦ p.1 (t j)) ⁻¹' {fPlus j}) ∩
        ((fun p : (I → Ω) × (I → Ω) ↦ p.2 (t j)) ⁻¹' {fMinus j}) := by ext p; simp
  rw [hEq]
  exact MeasurableSet.iInter fun j ↦
    (((measurable_pi_apply (t j)).comp measurable_fst) (measurableSet_singleton _)).inter
      (((measurable_pi_apply (t j)).comp measurable_snd) (measurableSet_singleton _))

private lemma vectorMeasure_biUnion_finset {α β : Type*} [MeasurableSpace β]
    (ν : ComplexMeasure β) (F : Finset α) {S : α → Set β} (hmeas : ∀ a ∈ F, MeasurableSet (S a))
    (hdisj : ∀ a ∈ F, ∀ b ∈ F, a ≠ b → Disjoint (S a) (S b)) :
    ν (⋃ a ∈ F, S a) = ∑ a ∈ F, ν (S a) := by
  classical
  induction F using Finset.induction_on with
  | empty => simp
  | insert a₀ G ha₀ ih =>
    have hmeas_G : MeasurableSet (⋃ a ∈ G, S a) :=
      G.measurableSet_biUnion fun a ha ↦ hmeas a (Finset.mem_insert_of_mem ha)
    have hdisj_a₀ : Disjoint (S a₀) (⋃ a ∈ G, S a) := Set.disjoint_iUnion₂_right.mpr fun a ha ↦
      hdisj a₀ (Finset.mem_insert_self a₀ G) a (Finset.mem_insert_of_mem ha) (fun h ↦ ha₀ (h ▸ ha))
    rw [Finset.set_biUnion_insert,
      VectorMeasure.of_union hdisj_a₀ (hmeas a₀ (Finset.mem_insert_self a₀ G)) hmeas_G,
      Finset.sum_insert ha₀, ih (fun a ha ↦ hmeas a (Finset.mem_insert_of_mem ha))
        (fun a ha b hb ↦ hdisj a (Finset.mem_insert_of_mem ha) b (Finset.mem_insert_of_mem hb))]

private lemma complexMeasure_trajPair_eq_of_cylinder_eq {I Ω : Type*}
    [LinearOrder I] [Nonempty I] [Finite Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    {ℬ₁ ℬ₂ : ComplexMeasure ((I → Ω) × (I → Ω))}
    (h : ∀ (n : ℕ) (t : Fin (n + 1) ↪o I) (fPlus fMinus : Fin (n + 1) → Ω),
      ℬ₁ { p : (I → Ω) × (I → Ω) |
        ∀ j : Fin (n + 1), p.1 (t j) = fPlus j ∧ p.2 (t j) = fMinus j } =
      ℬ₂ { p : (I → Ω) × (I → Ω) |
        ∀ j : Fin (n + 1), p.1 (t j) = fPlus j ∧ p.2 (t j) = fMinus j }) : ℬ₁ = ℬ₂ := by
  classical
  let _ : Fintype Ω := Fintype.ofFinite Ω
  let e := trajPairMeasEquiv I (Ω := Ω)
  let ν₁ : ComplexMeasure (I → DiscreteCompact (Ω × Ω)) := ℬ₁.map e.symm
  let ν₂ : ComplexMeasure (I → DiscreteCompact (Ω × Ω)) := ℬ₂.map e.symm
  have hmap_inv : ∀ ℬ : ComplexMeasure ((I → Ω) × (I → Ω)), (ℬ.map e.symm).map e = ℬ := fun ℬ ↦ by
    ext S hS
    rw [VectorMeasure.map_apply _ e.measurable hS,
      VectorMeasure.map_apply _ e.symm.measurable (e.measurable hS)]
    exact congrArg ℬ (by ext p; simp)
  have hν_eq : ν₁ = ν₂ := by
    refine complexMeasure_pi_eq_of_cylinder_eq fun n s A _ ↦ ?_
    have hsingle : ∀ y : Fin (n + 1) → DiscreteCompact (Ω × Ω),
        ν₁ (coordProj s ⁻¹' {y}) = ν₂ (coordProj s ⁻¹' {y}) := fun y ↦ by
      let t : Fin (n + 1) ↪o I := sortedTuple s
      let σ : Equiv.Perm (Fin (n + 1)) := sortingPerm s
      have hmc : MeasurableSet (coordProj (M := fun _ : I ↦ DiscreteCompact (Ω × Ω)) s ⁻¹' {y}) :=
        measurable_coordProj s (measurableSet_singleton y)
      rw [VectorMeasure.map_apply _ e.symm.measurable hmc,
        VectorMeasure.map_apply _ e.symm.measurable hmc]
      have hpre : e.symm ⁻¹' (coordProj (M := fun _ : I ↦ DiscreteCompact (Ω × Ω)) s ⁻¹' {y}) =
          { p : (I → Ω) × (I → Ω) | ∀ j : Fin (n + 1),
            p.1 (t j) = (y (σ.symm j)).val.1 ∧ p.2 (t j) = (y (σ.symm j)).val.2 } := by
        ext ⟨gPlus, gMinus⟩; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_ofPred]
        refine ⟨fun hy j ↦ ?_, fun hp ↦ ?_⟩
        · have hj := congrFun hy (σ.symm j)
          rw [coordProj_apply, trajPairMeasEquiv_symm_apply] at hj
          have hts := sortedTuple_sortingPerm s (σ.symm j)
          rw [Equiv.apply_symm_apply] at hts; rw [← hts] at hj
          exact ⟨congrArg (Prod.fst ∘ DiscreteCompact.val) hj,
            congrArg (Prod.snd ∘ DiscreteCompact.val) hj⟩
        · ext i; rw [coordProj_apply, trajPairMeasEquiv_symm_apply]
          have hi := hp (σ i); rw [Equiv.symm_apply_apply, sortedTuple_sortingPerm s i] at hi
          rcases hyi : y i with ⟨⟨a, b⟩⟩; rw [hyi] at hi
          exact congrArg DiscreteCompact.mk (Prod.ext hi.1 hi.2)
      rw [hpre]; exact h n t _ _
    have hdecomp : coordProj (M := fun _ : I ↦ DiscreteCompact (Ω × Ω)) s ⁻¹' A =
        ⋃ y ∈ Finset.univ.filter (· ∈ A),
          coordProj (M := fun _ : I ↦ DiscreteCompact (Ω × Ω)) s ⁻¹' {y} := by ext f; simp
    have hmc : ∀ y : Fin (n + 1) → DiscreteCompact (Ω × Ω),
        MeasurableSet (coordProj (M := fun _ : I ↦ DiscreteCompact (Ω × Ω)) s ⁻¹' {y}) :=
      fun y ↦ measurable_coordProj s (measurableSet_singleton y)
    rw [hdecomp,
      vectorMeasure_biUnion_finset ν₁ _ (fun y _ ↦ hmc y)
        (fun _ _ _ _ hne ↦ Set.disjoint_left.mpr fun _ hf₁ hf₂ ↦ hne (hf₁.symm.trans hf₂)),
      vectorMeasure_biUnion_finset ν₂ _ (fun y _ ↦ hmc y)
        (fun _ _ _ _ hne ↦ Set.disjoint_left.mpr fun _ hf₁ hf₂ ↦ hne (hf₁.symm.trans hf₂))]
    exact Finset.sum_congr rfl fun y _ ↦ hsingle y
  rw [← hmap_inv ℬ₁, ← hmap_inv ℬ₂]; exact congrArg (fun μ ↦ μ.map e) hν_eq

private lemma exists_kolmogorov_lift_extension {I Ω : Type*}
    [LinearOrder I] [Nonempty I] [Fintype Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    {B : ∀ (n : ℕ), (Fin (n + 1) ↪o I) → (Fin (n + 1) → Ω) → (Fin (n + 1) → Ω) → ℂ}
    (hbc : IsBiConsistentFamily B) (hbdd : IsUniformlyBoundedBiProbFamily B) :
    ∃ ν : ComplexMeasure (I → DiscreteCompact (Ω × Ω)),
      (∀ (n : ℕ) (s : Fin (n + 1) ↪ I) (A : Set (Fin (n + 1) → DiscreteCompact (Ω × Ω))),
        MeasurableSet A → liftedBiMeasureFamily B n s A = ν (coordProj s ⁻¹' A)) ∧
      (∀ (n : ℕ) (t : Fin (n + 1) ↪o I) (fPlus fMinus : Fin (n + 1) → Ω),
        (ν.map (trajPairMeasEquiv I)) { p : (I → Ω) × (I → Ω) |
          ∀ j : Fin (n + 1), p.1 (t j) = fPlus j ∧ p.2 (t j) = fMinus j } =
          B n t fPlus fMinus) := by
  classical
  obtain ⟨C, hC⟩ := isUniformlyBoundedBiProbFamily_iff.mp hbdd
  have hcons := isConsistent_liftedBiMeasureFamily hbc
  have hvar : HasUniformlyBoundedVariation (M := fun _ : I ↦ DiscreteCompact (Ω × Ω))
      (liftedBiMeasureFamily B) :=
    hasUniformlyBoundedVariation_iff (M := fun _ : I ↦ DiscreteCompact (Ω × Ω)).mpr
      ⟨C, fun n s ↦ by rw [liftedBiMeasureFamily_variation_univ]; exact hC n (sortedTuple s)⟩
  obtain ⟨ν, hν, _⟩ := kolmogorov_extension_complex (M := fun _ : I ↦ DiscreteCompact (Ω × Ω))
    (liftedBiMeasureFamily B) hcons hvar
  refine ⟨ν, hν, fun n t fPlus fMinus ↦ ?_⟩
  let e := trajPairMeasEquiv I (Ω := Ω)
  let y₀ : Fin (n + 1) → DiscreteCompact (Ω × Ω) := fun j ↦ ⟨(fPlus j, fMinus j)⟩
  rw [VectorMeasure.map_apply _ e.measurable (measurableSet_trajPairCylinder t fPlus fMinus)]
  have hpre : e ⁻¹' { p : (I → Ω) × (I → Ω) |
        ∀ j : Fin (n + 1), p.1 (t j) = fPlus j ∧ p.2 (t j) = fMinus j } =
      coordProj (M := fun _ : I ↦ DiscreteCompact (Ω × Ω)) t.toEmbedding ⁻¹' {y₀} := by
    ext f; simp only [mem_preimage, mem_ofPred, mem_singleton_iff, e, trajPairMeasEquiv_apply]
    refine ⟨fun hf ↦ ?_, fun hf j ↦ ?_⟩
    · ext j; rw [coordProj_apply]; have hj := hf j
      rcases hfj : f (t j) with ⟨⟨a, b⟩⟩; rw [hfj] at hj
      exact congrArg DiscreteCompact.mk (Prod.ext hj.1 hj.2)
    · have hj := congrFun hf j; rw [coordProj_apply] at hj
      change f (t j) = y₀ j at hj; rw [hj]; exact ⟨rfl, rfl⟩
  rw [hpre, ← hν n t.toEmbedding {y₀} (measurableSet_singleton y₀),
    liftedBiMeasureFamily_apply, Finset.sum_filter, Finset.sum_eq_single y₀]
  · simp only [Set.mem_singleton_iff, ↓reduceIte]; dsimp [liftedBiKernel]
    rw [sortedTuple_of_orderEmbedding, sortingPerm_of_orderEmbedding]; rfl
  · intro y _ hy; simp [hy]
  · intro h; exact False.elim (h (Finset.mem_univ y₀))

/-- Kolmogorov extension theorem for multitime bi-probabilities: every bi-consistent and uniformly
bounded family of bi-probability kernels on a nonempty linearly ordered index set `I` and finite
outcome space `Ω` extends uniquely to a complex measure on `(I → Ω) × (I → Ω)`. -/
theorem biProbability_extension_theorem {I Ω : Type*}
    [LinearOrder I] [Nonempty I] [Fintype Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    (B : ∀ (n : ℕ), (Fin (n + 1) ↪o I) → (Fin (n + 1) → Ω) → (Fin (n + 1) → Ω) → ℂ)
    (hbc : IsBiConsistentFamily B) (hbdd : IsUniformlyBoundedBiProbFamily B) :
    ∃! ℬ : ComplexMeasure ((I → Ω) × (I → Ω)),
      ∀ (n : ℕ) (t : Fin (n + 1) ↪o I) (fPlus fMinus : Fin (n + 1) → Ω),
        ℬ { p : (I → Ω) × (I → Ω) |
          ∀ j : Fin (n + 1), p.1 (t j) = fPlus j ∧ p.2 (t j) = fMinus j } = B n t fPlus fMinus := by
  obtain ⟨ν, _, hcyl⟩ := exists_kolmogorov_lift_extension hbc hbdd
  exact ⟨ν.map (trajPairMeasEquiv I), hcyl, fun ℬ' hℬ' ↦
    complexMeasure_trajPair_eq_of_cylinder_eq fun n t fPlus fMinus ↦
      (hℬ' n t fPlus fMinus).trans (hcyl n t fPlus fMinus).symm⟩

private lemma integral_delta_prod_eq_apply {I Ω : Type*} [DecidableEq Ω] [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] (ℬ : ComplexMeasure ((I → Ω) × (I → Ω)))
    {m : ℕ} (t : Fin m → I) (fPlus fMinus : Fin m → Ω) :
    ∫ᵛ p, (∏ j : Fin m, (if p.1 (t j) = fPlus j then (1 : ℂ) else 0) *
        (if p.2 (t j) = fMinus j then (1 : ℂ) else 0)) ∂[ContinuousLinearMap.mul ℝ ℂ; ℬ] =
      ℬ { p : (I → Ω) × (I → Ω) | ∀ j : Fin m, p.1 (t j) = fPlus j ∧ p.2 (t j) = fMinus j } := by
  let S : Set ((I → Ω) × (I → Ω)) :=
    { p : (I → Ω) × (I → Ω) | ∀ j : Fin m, p.1 (t j) = fPlus j ∧ p.2 (t j) = fMinus j }
  have hfun : (fun p : (I → Ω) × (I → Ω) ↦ ∏ j : Fin m,
      (if p.1 (t j) = fPlus j then (1 : ℂ) else 0) *
        (if p.2 (t j) = fMinus j then (1 : ℂ) else 0)) = S.indicator (fun _ ↦ (1 : ℂ)) :=
    funext fun p ↦ by
      by_cases hp : p ∈ S
      · rw [Set.indicator_of_mem hp]
        exact Finset.prod_eq_one fun j _ ↦ by obtain ⟨h1, h2⟩ := hp j; simp [h1, h2]
      · rw [Set.indicator_of_notMem hp]; simp only [S, Set.mem_ofPred, not_forall] at hp
        obtain ⟨j₀, hj₀⟩ := hp; refine Finset.prod_eq_zero (Finset.mem_univ j₀) ?_
        by_cases h1 : p.1 (t j₀) = fPlus j₀
        · have h2 : p.2 (t j₀) ≠ fMinus j₀ := fun h2 ↦ hj₀ ⟨h1, h2⟩
          simp [h1, h2]
        · simp [h1]
  rw [hfun]; exact complexMeasure_integral_indicator_one ℬ (measurableSet_trajPairCylinder t _ _)

/-- Kronecker-delta cylinder integral formula: integrating the finite product of coordinatewise
Kronecker deltas against any extending measure `ℬ` recovers `B n t fPlus fMinus`. -/
theorem biProbability_extension_integral_delta {I Ω : Type*} [LinearOrder I] [DecidableEq Ω]
    [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    {B : ∀ (n : ℕ), (Fin (n + 1) ↪o I) → (Fin (n + 1) → Ω) → (Fin (n + 1) → Ω) → ℂ}
    {ℬ : ComplexMeasure ((I → Ω) × (I → Ω))}
    (hℬ : ∀ (n : ℕ) (t : Fin (n + 1) ↪o I) (fPlus fMinus : Fin (n + 1) → Ω),
      ℬ { p : (I → Ω) × (I → Ω) |
        ∀ j : Fin (n + 1), p.1 (t j) = fPlus j ∧ p.2 (t j) = fMinus j } = B n t fPlus fMinus)
    (n : ℕ) (t : Fin (n + 1) ↪o I) (fPlus fMinus : Fin (n + 1) → Ω) :
    ∫ᵛ p, (∏ j : Fin (n + 1), (if p.1 (t j) = fPlus j then (1 : ℂ) else 0) *
        (if p.2 (t j) = fMinus j then (1 : ℂ) else 0)) ∂[ContinuousLinearMap.mul ℝ ℂ; ℬ] =
      B n t fPlus fMinus :=
  (integral_delta_prod_eq_apply ℬ t fPlus fMinus).trans (hℬ n t fPlus fMinus)

/-- Integral-form Kolmogorov extension theorem for multitime bi-probabilities: there exists a
unique complex measure `ℬ` on `(I → Ω) × (I → Ω)` whose integrals against products of coordinate
Kronecker deltas equal `B n t fPlus fMinus`. -/
theorem biProbability_extension_theorem_integral {I Ω : Type*}
    [LinearOrder I] [Nonempty I] [Fintype Ω] [DecidableEq Ω]
    [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    (B : ∀ (n : ℕ), (Fin (n + 1) ↪o I) → (Fin (n + 1) → Ω) → (Fin (n + 1) → Ω) → ℂ)
    (hbc : IsBiConsistentFamily B) (hbdd : IsUniformlyBoundedBiProbFamily B) :
    ∃! ℬ : ComplexMeasure ((I → Ω) × (I → Ω)),
      ∀ (n : ℕ) (t : Fin (n + 1) ↪o I) (fPlus fMinus : Fin (n + 1) → Ω),
        ∫ᵛ p, (∏ j : Fin (n + 1), (if p.1 (t j) = fPlus j then (1 : ℂ) else 0) *
            (if p.2 (t j) = fMinus j then (1 : ℂ) else 0)) ∂[ContinuousLinearMap.mul ℝ ℂ; ℬ] =
          B n t fPlus fMinus := by
  simp_rw [integral_delta_prod_eq_apply]; exact biProbability_extension_theorem B hbc hbdd

private lemma cylinder_indicator_sum_eq {I Ω : Type*} [Fintype Ω] {n : ℕ}
    (t : Fin (n + 1) → I) (X : (Fin (n + 1) → Ω) → (Fin (n + 1) → Ω) → ℂ) :
    (fun p : (I → Ω) × (I → Ω) ↦ X (p.1 ∘ t) (p.2 ∘ t)) =
      fun p ↦ ∑ q : (Fin (n + 1) → Ω) × (Fin (n + 1) → Ω), Set.indicator
        { r : (I → Ω) × (I → Ω) | ∀ j : Fin (n + 1), r.1 (t j) = q.1 j ∧ r.2 (t j) = q.2 j }
        (fun _ ↦ (X q.1 q.2 : ℂ)) p := by
  funext p; symm; rw [Finset.sum_eq_single (p.1 ∘ t, p.2 ∘ t)]
  · exact Set.indicator_of_mem (fun _ ↦ ⟨rfl, rfl⟩) _
  · rintro ⟨gPlus, gMinus⟩ _ hne
    exact Set.indicator_of_notMem (fun hp ↦ hne
      (Prod.ext (funext fun j ↦ (hp j).1.symm) (funext fun j ↦ (hp j).2.symm))) _
  · intro h; exact False.elim (h (Finset.mem_univ _))

private lemma integrable_cylinder_comp {I Ω : Type*} [Finite Ω] [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] (ℬ : ComplexMeasure ((I → Ω) × (I → Ω)))
    {n : ℕ} (t : Fin (n + 1) → I) (X : (Fin (n + 1) → Ω) → (Fin (n + 1) → Ω) → ℂ) :
    ℬ.Integrable (fun p : (I → Ω) × (I → Ω) ↦ X (p.1 ∘ t) (p.2 ∘ t)) := by
  let _ : Fintype Ω := Fintype.ofFinite Ω
  have : IsFiniteMeasure ℬ.variation := VectorMeasure.isFiniteMeasure_variation ℬ
  rw [cylinder_indicator_sum_eq t X]
  exact VectorMeasure.Integrable.fun_finsetSum Finset.univ fun q _ ↦
    (integrable_indicator_iff (measurableSet_trajPairCylinder t q.1 q.2)).mpr integrableOn_const

/-- Integrating any finite-coordinate observable `p ↦ X (p.1 ∘ t) (p.2 ∘ t)` against an extending
complex measure `ℬ` yields the finite-tuple expectation `biProbAverage (B n t) X`. -/
theorem biProbability_extension_integral_comp {I Ω : Type*} [LinearOrder I] [Fintype Ω]
    [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    {B : ∀ (n : ℕ), (Fin (n + 1) ↪o I) → (Fin (n + 1) → Ω) → (Fin (n + 1) → Ω) → ℂ}
    {ℬ : ComplexMeasure ((I → Ω) × (I → Ω))}
    (hℬ : ∀ (n : ℕ) (t : Fin (n + 1) ↪o I) (fPlus fMinus : Fin (n + 1) → Ω),
      ℬ { p : (I → Ω) × (I → Ω) |
        ∀ j : Fin (n + 1), p.1 (t j) = fPlus j ∧ p.2 (t j) = fMinus j } = B n t fPlus fMinus)
    (n : ℕ) (t : Fin (n + 1) ↪o I) (X : (Fin (n + 1) → Ω) → (Fin (n + 1) → Ω) → ℂ) :
    ∫ᵛ p, X (p.1 ∘ t) (p.2 ∘ t) ∂[ContinuousLinearMap.mul ℝ ℂ; ℬ] = biProbAverage (B n t) X := by
  have : IsFiniteMeasure ℬ.variation := VectorMeasure.isFiniteMeasure_variation ℬ
  have hint : ∀ q ∈ (Finset.univ : Finset ((Fin (n + 1) → Ω) × (Fin (n + 1) → Ω))),
      ℬ.Integrable (({ r : (I → Ω) × (I → Ω) |
        ∀ j : Fin (n + 1), r.1 (t j) = q.1 j ∧ r.2 (t j) = q.2 j }).indicator
          (fun _ ↦ X q.1 q.2)) := fun q _ ↦
    (integrable_indicator_iff (measurableSet_trajPairCylinder t q.1 q.2)).mpr integrableOn_const
  rw [cylinder_indicator_sum_eq t X, VectorMeasure.integral_finsetSum Finset.univ hint,
    Fintype.sum_prod_type, biProbAverage_def]
  refine Finset.sum_congr rfl fun fPlus _ ↦ Finset.sum_congr rfl fun fMinus _ ↦ ?_
  have hind := VectorMeasure.integral_indicator_const (μ := ℬ)
    (B := ContinuousLinearMap.mul ℝ ℂ) (X fPlus fMinus)
    (measurableSet_trajPairCylinder t fPlus fMinus)
  rw [hind, ContinuousLinearMap.mul_apply', hℬ n t fPlus fMinus, mul_comm]

/-- Master average uniform-limit identity: if a sequence of finite-tuple observables `X_seq k` on
ordered tuples `t_seq k` converges uniformly on `(I → Ω) × (I → Ω)` to `𝒳`, then their finite-tuple
averages `biProbAverage (B (n_seq k) (t_seq k)) (X_seq k)` converge to the master integral of `𝒳`
against `ℬ`. -/
theorem biProbability_extension_tendsto_average {I Ω : Type*} [LinearOrder I] [Fintype Ω]
    [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    {B : ∀ (n : ℕ), (Fin (n + 1) ↪o I) → (Fin (n + 1) → Ω) → (Fin (n + 1) → Ω) → ℂ}
    {ℬ : ComplexMeasure ((I → Ω) × (I → Ω))}
    (hℬ : ∀ (n : ℕ) (t : Fin (n + 1) ↪o I) (fPlus fMinus : Fin (n + 1) → Ω),
      ℬ { p : (I → Ω) × (I → Ω) |
        ∀ j : Fin (n + 1), p.1 (t j) = fPlus j ∧ p.2 (t j) = fMinus j } = B n t fPlus fMinus)
    {n_seq : ℕ → ℕ} {t_seq : ∀ k, Fin (n_seq k + 1) ↪o I}
    {X_seq : ∀ k, (Fin (n_seq k + 1) → Ω) → (Fin (n_seq k + 1) → Ω) → ℂ}
    {𝒳 : ((I → Ω) × (I → Ω)) → ℂ}
    (hunif : TendstoUniformly
      (fun k (p : (I → Ω) × (I → Ω)) ↦ X_seq k (p.1 ∘ t_seq k) (p.2 ∘ t_seq k)) 𝒳 Filter.atTop) :
    Filter.Tendsto (fun k ↦ biProbAverage (B (n_seq k) (t_seq k)) (X_seq k))
      Filter.atTop (nhds (∫ᵛ p, 𝒳 p ∂[ContinuousLinearMap.mul ℝ ℂ; ℬ])) := by
  have : IsFiniteMeasure ℬ.variation := VectorMeasure.isFiniteMeasure_variation ℬ
  let F : ℕ → ((I → Ω) × (I → Ω)) → ℂ := fun k p ↦ X_seq k (p.1 ∘ t_seq k) (p.2 ∘ t_seq k)
  have hF_int : ∀ k, ℬ.Integrable (F k) := fun k ↦ integrable_cylinder_comp ℬ (t_seq k) (X_seq k)
  have h𝒳_aesm : AEStronglyMeasurable 𝒳 ℬ.variation :=
    aestronglyMeasurable_of_tendsto_ae Filter.atTop (fun k ↦ (hF_int k).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun p ↦ hunif.tendsto_at p)
  obtain ⟨k₀, hk₀⟩ := (Metric.tendstoUniformly_iff.mp hunif 1 zero_lt_one).exists
  have h𝒳_int : ℬ.Integrable 𝒳 := by
    refine Integrable.mono' ((hF_int k₀).norm.add (integrable_const (1 : ℝ))) h𝒳_aesm
      (Filter.Eventually.of_forall fun p ↦ ?_)
    dsimp only [Pi.add_apply]
    have hp : ‖𝒳 p - F k₀ p‖ < 1 := by simpa [dist_eq_norm] using hk₀ p
    linarith [norm_sub_norm_le (𝒳 p) (F k₀ p)]
  rw [Metric.tendsto_nhds]; intro ε hε
  let V : ℝ := ℬ.variation.real Set.univ + 1
  have hV_pos : 0 < V := add_pos_of_nonneg_of_pos measureReal_nonneg zero_lt_one
  have hδ_pos : 0 < ε / V := div_pos hε hV_pos
  filter_upwards [Metric.tendstoUniformly_iff.mp hunif (ε / V) hδ_pos] with k hk
  rw [← biProbability_extension_integral_comp hℬ (n_seq k) (t_seq k) (X_seq k),
    dist_eq_norm, ← VectorMeasure.integral_fun_sub (hF_int k) h𝒳_int]
  have hpt : ∀ p, ‖F k p - 𝒳 p‖ ≤ ε / V := fun p ↦ by
    have hp := hk p; rw [dist_eq_norm, norm_sub_rev] at hp; exact hp.le
  calc
    ‖∫ᵛ p, F k p - 𝒳 p ∂[ContinuousLinearMap.mul ℝ ℂ; ℬ]‖
        ≤ ∫ p, ‖F k p - 𝒳 p‖ ∂ℬ.variation := norm_complexMeasure_integral_le ℬ _
    _ ≤ ∫ _ : (I → Ω) × (I → Ω), ε / V ∂ℬ.variation :=
      integral_mono ((hF_int k).sub h𝒳_int).norm (integrable_const _) hpt
    _ = (ε / V) * ℬ.variation.real Set.univ := by
      rw [MeasureTheory.integral_const, smul_eq_mul, mul_comm]
    _ < (ε / V) * V := mul_lt_mul_of_pos_left (by dsimp [V]; linarith) hδ_pos
    _ = ε := div_mul_cancel₀ ε hV_pos.ne'

/-- The total measure `ℬ Set.univ` of any extending measure equals the total finite-tuple sum on
every ordered tuple `t`. -/
theorem biProbability_extension_univ_eq {I Ω : Type*} [LinearOrder I] [Fintype Ω]
    [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    {B : ∀ (n : ℕ), (Fin (n + 1) ↪o I) → (Fin (n + 1) → Ω) → (Fin (n + 1) → Ω) → ℂ}
    {ℬ : ComplexMeasure ((I → Ω) × (I → Ω))}
    (hℬ : ∀ (n : ℕ) (t : Fin (n + 1) ↪o I) (fPlus fMinus : Fin (n + 1) → Ω),
      ℬ { p : (I → Ω) × (I → Ω) |
        ∀ j : Fin (n + 1), p.1 (t j) = fPlus j ∧ p.2 (t j) = fMinus j } = B n t fPlus fMinus)
    (n : ℕ) (t : Fin (n + 1) ↪o I) :
    ℬ Set.univ = ∑ fPlus : Fin (n + 1) → Ω, ∑ fMinus : Fin (n + 1) → Ω, B n t fPlus fMinus := by
  have : IsFiniteMeasure ℬ.variation := VectorMeasure.isFiniteMeasure_variation ℬ
  have h1 := biProbability_extension_integral_comp hℬ n t (fun _ _ ↦ (1 : ℂ))
  rw [VectorMeasure.integral_const, ContinuousLinearMap.mul_apply', one_mul] at h1
  simpa only [biProbAverage_def, mul_one] using h1

private lemma complexMeasure_map_variation_real_univ_le {α β : Type*}
    [MeasurableSpace α] [MeasurableSpace β] (ν : ComplexMeasure α) {f : α → β} (hf : Measurable f) :
    (ν.map f).variation.real Set.univ ≤ ν.variation.real Set.univ := by
  have : IsFiniteMeasure ν.variation := VectorMeasure.isFiniteMeasure_variation ν
  have hle_meas : (ν.map f).variation ≤ ν.variation.map f :=
    VectorMeasure.variation_le_of_forall_eNorm_le (μ := ν.map f) (m := ν.variation.map f)
      fun E hE ↦ by
        rw [ν.map_apply hf hE, Measure.map_apply hf hE]
        exact VectorMeasure.eNorm_measure_le_variation ν (f ⁻¹' E)
  have huniv : (ν.map f).variation Set.univ ≤ ν.variation Set.univ :=
    (hle_meas Set.univ).trans_eq (by rw [Measure.map_apply hf MeasurableSet.univ, preimage_univ])
  rw [measureReal_def, measureReal_def]
  exact ENNReal.toReal_mono (measure_ne_top ν.variation Set.univ) huniv

/-- Total variation bound for the bi-probability extension: if every finite-tuple `ℓ¹` norm of `B`
is bounded by `C`, then the extending complex measure `ℬ` has total variation at most `C`. -/
theorem biProbability_extension_variation_le {I Ω : Type*}
    [LinearOrder I] [Nonempty I] [Fintype Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    {B : ∀ (n : ℕ), (Fin (n + 1) ↪o I) → (Fin (n + 1) → Ω) → (Fin (n + 1) → Ω) → ℂ}
    (hbc : IsBiConsistentFamily B) {C : ℝ}
    (hC : ∀ (n : ℕ) (t : Fin (n + 1) ↪o I), biProbL1Norm (B n t) ≤ C)
    {ℬ : ComplexMeasure ((I → Ω) × (I → Ω))}
    (hℬ : ∀ (n : ℕ) (t : Fin (n + 1) ↪o I) (fPlus fMinus : Fin (n + 1) → Ω),
      ℬ { p : (I → Ω) × (I → Ω) |
        ∀ j : Fin (n + 1), p.1 (t j) = fPlus j ∧ p.2 (t j) = fMinus j } = B n t fPlus fMinus) :
    ℬ.variation.real Set.univ ≤ C := by
  obtain ⟨ν, hν, hcyl⟩ := exists_kolmogorov_lift_extension hbc
    (isUniformlyBoundedBiProbFamily_iff.mpr ⟨C, hC⟩)
  have hEq : ℬ = ν.map (trajPairMeasEquiv I) :=
    complexMeasure_trajPair_eq_of_cylinder_eq fun n t fPlus fMinus ↦
      (hℬ n t fPlus fMinus).trans (hcyl n t fPlus fMinus).symm
  have hν_var : ν.variation.real Set.univ ≤ C :=
    kolmogorov_extension_complex_variation_le (M := fun _ : I ↦ DiscreteCompact (Ω × Ω))
      (isConsistent_liftedBiMeasureFamily hbc)
      (fun n s ↦ by rw [liftedBiMeasureFamily_variation_univ]; exact hC n (sortedTuple s)) hν
  rw [hEq]
  exact (complexMeasure_map_variation_real_univ_le ν (trajPairMeasEquiv I).measurable).trans hν_var

/-- Positivity preservation for the bi-probability extension: if all finite-tuple values of `B` are
nonnegative, then the extending complex measure `ℬ` is positive. -/
theorem biProbability_extension_positive {I Ω : Type*}
    [LinearOrder I] [Nonempty I] [Fintype Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    {B : ∀ (n : ℕ), (Fin (n + 1) ↪o I) → (Fin (n + 1) → Ω) → (Fin (n + 1) → Ω) → ℂ}
    (hbc : IsBiConsistentFamily B) (hbdd : IsUniformlyBoundedBiProbFamily B)
    (hpos : ∀ n t fPlus fMinus, 0 ≤ B n t fPlus fMinus)
    {ℬ : ComplexMeasure ((I → Ω) × (I → Ω))}
    (hℬ : ∀ (n : ℕ) (t : Fin (n + 1) ↪o I) (fPlus fMinus : Fin (n + 1) → Ω),
      ℬ { p : (I → Ω) × (I → Ω) |
        ∀ j : Fin (n + 1), p.1 (t j) = fPlus j ∧ p.2 (t j) = fMinus j } = B n t fPlus fMinus) :
    IsPositiveComplexMeasure ℬ := by
  classical
  obtain ⟨ν, hν, hcyl⟩ := exists_kolmogorov_lift_extension hbc hbdd
  have hEq : ℬ = ν.map (trajPairMeasEquiv I) :=
    complexMeasure_trajPair_eq_of_cylinder_eq fun n t fPlus fMinus ↦
      (hℬ n t fPlus fMinus).trans (hcyl n t fPlus fMinus).symm
  have hpos_fam : ∀ (n : ℕ) (s : Fin (n + 1) ↪ I),
      IsPositiveComplexMeasure (liftedBiMeasureFamily B n s) := fun n s ↦ by
    rw [isPositiveComplexMeasure_iff]; intro A _; rw [liftedBiMeasureFamily_apply]
    exact Finset.sum_nonneg fun y _ ↦ hpos n (sortedTuple s) _ _
  have hν_pos : IsPositiveComplexMeasure ν :=
    kolmogorov_extension_complex_positive (M := fun _ : I ↦ DiscreteCompact (Ω × Ω))
      (isConsistent_liftedBiMeasureFamily hbc)
      (hasUniformlyBoundedVariation_iff (M := fun _ : I ↦ DiscreteCompact (Ω × Ω)).mpr <| by
        obtain ⟨C, hC⟩ := isUniformlyBoundedBiProbFamily_iff.mp hbdd
        exact ⟨C, fun n s ↦ by
          rw [liftedBiMeasureFamily_variation_univ]; exact hC n (sortedTuple s)⟩) hpos_fam hν
  rw [hEq, isPositiveComplexMeasure_iff]; intro S hS
  rw [VectorMeasure.map_apply _ (trajPairMeasEquiv I).measurable hS]
  exact isPositiveComplexMeasure_iff.mp hν_pos _ ((trajPairMeasEquiv I).measurable hS)

/-- Restriction of a trajectory pair in `(I → Ω) × (I → Ω)` along an order embedding `ι : J ↪o I`
into `(J → Ω) × (J → Ω)`. -/
def restrictTrajPair {I J Ω : Type*} [Preorder I] [Preorder J]
    (ι : J ↪o I) (p : (I → Ω) × (I → Ω)) : (J → Ω) × (J → Ω) := (p.1 ∘ ι, p.2 ∘ ι)

/-- Definitional unfolding of `restrictTrajPair`. -/
theorem restrictTrajPair_def {I J Ω : Type*} [Preorder I] [Preorder J] (ι : J ↪o I) :
    restrictTrajPair (Ω := Ω) ι = fun p ↦ (p.1 ∘ ι, p.2 ∘ ι) := by rfl

/-- Evaluation of `restrictTrajPair` on a trajectory pair `p`. -/
@[simp]
theorem restrictTrajPair_apply {I J Ω : Type*} [Preorder I] [Preorder J]
    (ι : J ↪o I) (p : (I → Ω) × (I → Ω)) : restrictTrajPair ι p = (p.1 ∘ ι, p.2 ∘ ι) := by rfl

/-- Product-`σ`-algebra measurability of `restrictTrajPair ι`. -/
theorem measurable_restrictTrajPair {I J Ω : Type*} [Preorder I] [Preorder J]
    [MeasurableSpace Ω] (ι : J ↪o I) : Measurable (restrictTrajPair (Ω := Ω) ι) :=
  (Measurable.of_eval fun s ↦ (measurable_pi_apply (ι s)).comp measurable_fst).prodMk
    (Measurable.of_eval fun s ↦ (measurable_pi_apply (ι s)).comp measurable_snd)

/-- Sub-index pushforward compatibility: if `ℬ_I` extends `B` on `I` and `ℬ_J` extends the
restricted family `fun n t ↦ B n (t.trans ι)` along `ι : J ↪o I` on a nonempty linearly ordered
index set `J`, then `ℬ_I.map (restrictTrajPair ι) = ℬ_J`. -/
theorem biProbability_extension_map_restrictTrajPair {I J Ω : Type*}
    [LinearOrder I] [LinearOrder J] [Nonempty J]
    [Finite Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    {B : ∀ (n : ℕ), (Fin (n + 1) ↪o I) → (Fin (n + 1) → Ω) → (Fin (n + 1) → Ω) → ℂ}
    (ι : J ↪o I) {ℬ_I : ComplexMeasure ((I → Ω) × (I → Ω))}
    (hℬ_I : ∀ (n : ℕ) (t : Fin (n + 1) ↪o I) (fPlus fMinus : Fin (n + 1) → Ω),
      ℬ_I { p : (I → Ω) × (I → Ω) |
        ∀ j : Fin (n + 1), p.1 (t j) = fPlus j ∧ p.2 (t j) = fMinus j } = B n t fPlus fMinus)
    {ℬ_J : ComplexMeasure ((J → Ω) × (J → Ω))}
    (hℬ_J : ∀ (n : ℕ) (t : Fin (n + 1) ↪o J) (fPlus fMinus : Fin (n + 1) → Ω),
      ℬ_J { p : (J → Ω) × (J → Ω) |
        ∀ j : Fin (n + 1), p.1 (t j) = fPlus j ∧ p.2 (t j) = fMinus j } =
        B n (t.trans ι) fPlus fMinus) :
    ℬ_I.map (restrictTrajPair ι) = ℬ_J := by
  refine complexMeasure_trajPair_eq_of_cylinder_eq fun n t fPlus fMinus ↦ ?_
  rw [VectorMeasure.map_apply _ (measurable_restrictTrajPair ι)
    (measurableSet_trajPairCylinder t fPlus fMinus)]
  exact (hℬ_I n (t.trans ι) fPlus fMinus).trans (hℬ_J n t fPlus fMinus).symm

end BiProbabilityExtensionTheorem

end Papers.arxiv_2402_01218
