module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chiranjib Mukherjee, Konstantin Recke,
   "Coarse embeddability, $L^1$-compression and Percolations on General Graphs",
   arXiv:2406.04222, https://arxiv.org/abs/2406.04222. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2406_04222.Defs

import Mathlib.MeasureTheory.Constructions.Cylinders
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.AddContent
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Order.Disjointed
import Mathlib.Topology.Metrizable.Urysohn
import TauCeti.MeasureTheory.Measure.Portmanteau
import TauCeti.MeasureTheory.Measure.Prokhorov

/-!
# Measure Definite Kernels, Two-Point Functions, and Universal Wall Structures

General kernel theory, percolation two-point kernel properties, and universal wall-space measure
constructions for `arXiv:2406.04222v4` ("Coarse embeddability, $L^1$-compression and Percolations
on General Graphs" by Chiranjib Mukherjee and Konstantin Recke), proved under standard Lean axioms.

## Main declarations
- `IsMeasureDefiniteKernel.zero`, `IsMeasureDefiniteKernel.smul`, `IsMeasureDefiniteKernel.add`,
  `IsMeasureDefiniteKernel.finset_sum`, `IsMeasureDefiniteKernel.comp`,
  `isMeasureDefiniteKernel_cutMetric`, `IsMeasureDefiniteKernel.isL1Kernel`,
  `IsMeasureDefiniteKernel.isCondNegDefKernel`.
- `prop_L1_MD`, `isMeasureDefiniteKernel_iff_isL1Kernel`, `lemma_CSV`, `prop_MD_PW_convergence`,
  `lemma_TPF_PD`, `lemma_TPF_MD`, `lemma_TPF_MD_compl`.

## Source correspondence
- `General_percolation.tex` (`20 October, 2026`):
  - `\label{prop-L1-MD}`: `prop_L1_MD`, `isMeasureDefiniteKernel_iff_isL1Kernel`.
  - `\label{prop-MD-PW-convergence}`: `prop_MD_PW_convergence`.
  - `\label{lemma-TPF-PD}`: `lemma_TPF_PD`.
  - `\label{lemma-TPF-MD}`: `lemma_TPF_MD`, `lemma_TPF_MD_compl`.
  - `\label{lemma-CSV}`: `lemma_CSV`, `lemma_CSV_of_isMeasureDefiniteKernel`,
    `lemma_CSV_of_isL1Kernel`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set TopologicalSpace
open scoped ComplexOrder ENNReal NNReal Topology

namespace Papers.arxiv_2406_04222

universe u

/-! ### 1. Convex Cone, Cut Metrics, and $L^1$ / CND Bridges for Measure Definite Kernels -/

section MeasureDefiniteCone

/-- Every measure definite kernel is pointwise nonnegative. -/
theorem IsMeasureDefiniteKernel.nonneg {X : Type u} {k : X → X → ℝ}
    (hk : IsMeasureDefiniteKernel k) (x y : X) : 0 ≤ k x y := by
  obtain ⟨_, _, _, _, _, hS⟩ := isMeasureDefiniteKernel_iff.mp hk; exact (hS x y).1

/-- Every measure definite kernel vanishes on the diagonal. -/
theorem IsMeasureDefiniteKernel.diag_zero {X : Type u} {k : X → X → ℝ}
    (hk : IsMeasureDefiniteKernel k) (x : X) : k x x = 0 := by
  obtain ⟨_, _, _, _, _, hS⟩ := isMeasureDefiniteKernel_iff.mp hk
  have h0 := (hS x x).2
  simp only [symmDiff_self, bot_eq_empty, measure_empty, ENNReal.ofReal_eq_zero] at h0
  exact le_antisymm h0 (hS x x).1

/-- Every measure definite kernel is symmetric. -/
theorem IsMeasureDefiniteKernel.symm {X : Type u} {k : X → X → ℝ}
    (hk : IsMeasureDefiniteKernel k) (x y : X) : k x y = k y x := by
  obtain ⟨_, _, _, S, _, hS⟩ := isMeasureDefiniteKernel_iff.mp hk
  refine (ENNReal.ofReal_eq_ofReal_iff (hS x y).1 (hS y x).1).mp ?_
  rw [(hS x y).2, (hS y x).2, symmDiff_comm]

/-- Every measure definite kernel satisfies the triangle inequality. -/
theorem IsMeasureDefiniteKernel.triangle {X : Type u} {k : X → X → ℝ}
    (hk : IsMeasureDefiniteKernel k) (x y z : X) : k x z ≤ k x y + k y z := by
  obtain ⟨_, _, μ, S, _, hS⟩ := isMeasureDefiniteKernel_iff.mp hk
  refine (ENNReal.ofReal_le_ofReal_iff (add_nonneg (hS x y).1 (hS y z).1)).mp ?_
  rw [ENNReal.ofReal_add (hS x y).1 (hS y z).1, (hS x z).2, (hS x y).2, (hS y z).2]
  exact (measure_mono (symmDiff_triangle (S x) (S y) (S z))).trans (measure_union_le _ _)

/-- The identically zero kernel is measure definite. -/
theorem IsMeasureDefiniteKernel.zero {X : Type u} : IsMeasureDefiniteKernel (0 : X → X → ℝ) :=
  IsMeasureDefiniteKernel.of_measure (0 : Measure Unit) (fun _ ↦ ∅)
    (fun _ ↦ MeasurableSet.empty) (fun _ _ ↦ le_rfl) (fun _ _ ↦ by simp)

/-- Nonnegative scalar multiples of measure definite kernels are measure definite. -/
theorem IsMeasureDefiniteKernel.smul {X : Type u} {k : X → X → ℝ}
    (hk : IsMeasureDefiniteKernel k) {c : ℝ} (hc : 0 ≤ c) :
    IsMeasureDefiniteKernel (fun x y ↦ c * k x y) := by
  obtain ⟨Ω, mΩ, μ, S, hmS, hS⟩ := isMeasureDefiniteKernel_iff.mp hk
  refine isMeasureDefiniteKernel_iff.mpr ⟨Ω, mΩ, ENNReal.ofReal c • μ, S, hmS, fun x y ↦
    ⟨mul_nonneg hc (hS x y).1, ?_⟩⟩
  rw [smul_apply, smul_eq_mul, ENNReal.ofReal_mul hc, (hS x y).2]

/-- The sum of two measure definite kernels is measure definite via the disjoint union of their
underlying measure spaces. -/
theorem IsMeasureDefiniteKernel.add {X : Type u} {k₁ k₂ : X → X → ℝ}
    (hk₁ : IsMeasureDefiniteKernel k₁) (hk₂ : IsMeasureDefiniteKernel k₂) :
    IsMeasureDefiniteKernel (fun x y ↦ k₁ x y + k₂ x y) := by
  obtain ⟨Ω₁, _, μ₁, S₁, hmS₁, hS₁⟩ := isMeasureDefiniteKernel_iff.mp hk₁
  obtain ⟨Ω₂, _, μ₂, S₂, hmS₂, hS₂⟩ := isMeasureDefiniteKernel_iff.mp hk₂
  let μ₀ : Measure (Ω₁ ⊕ Ω₂) := μ₁.map Sum.inl + μ₂.map Sum.inr
  let S₀ : X → Set (Ω₁ ⊕ Ω₂) := fun x ↦ {z | Sum.elim (· ∈ S₁ x) (· ∈ S₂ x) z}
  have hmS₀ : ∀ x, MeasurableSet (S₀ x) := fun x ↦ by
    have heq : S₀ x = Sum.inl '' S₁ x ∪ Sum.inr '' S₂ x := by ext (ω₁ | ω₂) <;> simp [S₀]
    rw [heq]
    exact (measurableSet_inl_image.mpr (hmS₁ x)).union (measurableSet_inr_image.mpr (hmS₂ x))
  refine isMeasureDefiniteKernel_iff.mpr ⟨Ω₁ ⊕ Ω₂, inferInstance, μ₀, S₀, hmS₀, fun x y ↦
    ⟨add_nonneg (hS₁ x y).1 (hS₂ x y).1, ?_⟩⟩
  have hms : MeasurableSet (symmDiff (S₀ x) (S₀ y)) := (hmS₀ x).symmDiff (hmS₀ y)
  have hinl : Sum.inl ⁻¹' symmDiff (S₀ x) (S₀ y) = symmDiff (S₁ x) (S₁ y) := by rfl
  have hinr : Sum.inr ⁻¹' symmDiff (S₀ x) (S₀ y) = symmDiff (S₂ x) (S₂ y) := by rfl
  rw [ENNReal.ofReal_add (hS₁ x y).1 (hS₂ x y).1, (hS₁ x y).2, (hS₂ x y).2]
  dsimp only [μ₀]
  rw [add_apply, Measure.map_apply measurable_inl hms,
    Measure.map_apply measurable_inr hms, hinl, hinr]

/-- Finite sums of measure definite kernels are measure definite. -/
theorem IsMeasureDefiniteKernel.finset_sum {X : Type u} {ι : Type*} (s : Finset ι)
    {k : ι → X → X → ℝ} (hk : ∀ i ∈ s, IsMeasureDefiniteKernel (k i)) :
    IsMeasureDefiniteKernel (fun x y ↦ ∑ i ∈ s, k i x y) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have h0 : (fun x y : X ↦ ∑ i ∈ (∅ : Finset ι), k i x y) = (0 : X → X → ℝ) := by ext; simp
    exact h0 ▸ IsMeasureDefiniteKernel.zero
  | insert a t hat ih =>
    have hsum : (fun x y ↦ ∑ i ∈ insert a t, k i x y) = fun x y ↦ k a x y + ∑ i ∈ t, k i x y := by
      ext x y; exact Finset.sum_insert hat
    rw [hsum]
    exact (hk a (Finset.mem_insert_self a t)).add
      (ih fun i hi ↦ hk i (Finset.mem_insert_of_mem hi))

/-- Pullback of a measure definite kernel along an arbitrary map is measure definite. -/
theorem IsMeasureDefiniteKernel.comp {X : Type u} {Y : Type*} {k : X → X → ℝ}
    (hk : IsMeasureDefiniteKernel k) (g : Y → X) :
    IsMeasureDefiniteKernel (fun y₁ y₂ : Y ↦ k (g y₁) (g y₂)) := by
  obtain ⟨Ω, _, μ, S, hmS, hS⟩ := isMeasureDefiniteKernel_iff.mp hk
  exact IsMeasureDefiniteKernel.of_measure μ (fun y ↦ S (g y)) (fun y ↦ hmS (g y))
    (fun y₁ y₂ ↦ (hS (g y₁) (g y₂)).1) (fun y₁ y₂ ↦ (hS (g y₁) (g y₂)).2)

/-- Every elementary cut metric $|\mathbf{1}_A(x) - \mathbf{1}_A(y)|$ is measure definite. -/
theorem isMeasureDefiniteKernel_cutMetric {X : Type u} (A : Set X) :
    IsMeasureDefiniteKernel
      (fun x y : X ↦ |A.indicator (fun _ ↦ (1 : ℝ)) x - A.indicator (fun _ ↦ (1 : ℝ)) y|) := by
  refine IsMeasureDefiniteKernel.of_measure (Measure.dirac ())
    (fun x : X ↦ {ω : Unit | x ∈ A}) (fun _ ↦ trivial) (fun _ _ ↦ abs_nonneg _) (fun x y ↦ ?_)
  by_cases hx : x ∈ A <;> by_cases hy : y ∈ A <;> simp [hx, hy, Set.symmDiff_def]

/-- Every measure definite kernel is an $L^1$-kernel via centered indicator differences
$\mathbf{1}_{S_x} - \mathbf{1}_{S_{x_0}} \in L^1(\Omega, \mu)$. -/
theorem IsMeasureDefiniteKernel.isL1Kernel {X : Type u} {k : X → X → ℝ}
    (hk : IsMeasureDefiniteKernel k) : IsL1Kernel k := by
  rcases isEmpty_or_nonempty X with hX | hX
  · exact IsL1Kernel.of_lp (0 : Measure Unit) isEmptyElim (fun x ↦ isEmptyElim x)
  · obtain ⟨x₀⟩ := hX
    obtain ⟨Ω, mΩ, μ, S, hmS, hS⟩ := isMeasureDefiniteKernel_iff.mp hk
    have hsub₁ : ∀ x, S x \ S x₀ ⊆ symmDiff (S x) (S x₀) :=
      fun x ↦ by rw [Set.symmDiff_def]; exact Set.subset_union_left
    have hsub₂ : ∀ x, S x₀ \ S x ⊆ symmDiff (S x) (S x₀) :=
      fun x ↦ by rw [Set.symmDiff_def]; exact Set.subset_union_right
    have hfin₁ : ∀ x : X, μ (S x \ S x₀) ≠ ⊤ := fun x ↦
      ((measure_mono (hsub₁ x)).trans_lt ((hS x x₀).2 ▸ ENNReal.ofReal_lt_top)).ne
    have hfin₂ : ∀ x : X, μ (S x₀ \ S x) ≠ ⊤ := fun x ↦
      ((measure_mono (hsub₂ x)).trans_lt ((hS x x₀).2 ▸ ENNReal.ofReal_lt_top)).ne
    let f : X → Lp ℝ 1 μ := fun x ↦
      indicatorConstLp 1 ((hmS x).diff (hmS x₀)) (hfin₁ x) (1 : ℝ) -
        indicatorConstLp 1 ((hmS x₀).diff (hmS x)) (hfin₂ x) (1 : ℝ)
    refine isL1Kernel_iff.mpr ⟨Ω, mΩ, μ, f, fun x y ↦ ?_⟩
    have hae_x : ∀ z : X, (f z : Ω → ℝ) =ᵐ[μ]
        fun ω ↦ (S z).indicator (fun _ ↦ (1 : ℝ)) ω - (S x₀).indicator (fun _ ↦ (1 : ℝ)) ω := by
      intro z
      filter_upwards [Lp.coeFn_sub
          (indicatorConstLp 1 ((hmS z).diff (hmS x₀)) (hfin₁ z) (1 : ℝ))
          (indicatorConstLp 1 ((hmS x₀).diff (hmS z)) (hfin₂ z) (1 : ℝ)),
        indicatorConstLp_coeFn (p := 1) (hs := (hmS z).diff (hmS x₀))
          (hμs := hfin₁ z) (c := (1 : ℝ)),
        indicatorConstLp_coeFn (p := 1) (hs := (hmS x₀).diff (hmS z))
          (hμs := hfin₂ z) (c := (1 : ℝ))] with ω hsub h₁ h₂
      rw [hsub, Pi.sub_apply, h₁, h₂]
      by_cases hz : ω ∈ S z <;> by_cases hz₀ : ω ∈ S x₀ <;> simp [hz, hz₀]
    have hae_diff : ((f x - f y : Lp ℝ 1 μ) : Ω → ℝ) =ᵐ[μ]
        fun ω ↦ (S x).indicator (fun _ ↦ (1 : ℝ)) ω - (S y).indicator (fun _ ↦ (1 : ℝ)) ω := by
      filter_upwards [Lp.coeFn_sub (f x) (f y), hae_x x, hae_x y] with ω hsub hx hy
      rw [hsub, Pi.sub_apply, hx, hy]; ring
    have hasm : AEStronglyMeasurable
        (fun ω ↦ (S x).indicator (fun _ ↦ (1 : ℝ)) ω - (S y).indicator (fun _ ↦ (1 : ℝ)) ω) μ :=
      ((measurable_const.indicator (hmS x)).sub
        (measurable_const.indicator (hmS y))).aestronglyMeasurable
    have hel : eLpNorm (f x - f y) 1 μ = ENNReal.ofReal (k x y) := by
      rw [eLpNorm_congr_ae hae_diff, eLpNorm_one_eq_lintegral_eNorm hasm, (hS x y).2,
        ← lintegral_indicator_one ((hmS x).symmDiff (hmS y))]
      refine lintegral_congr fun ω ↦ ?_
      by_cases hx : ω ∈ S x <;> by_cases hy : ω ∈ S y <;> simp [hx, hy, Set.symmDiff_def]
    rw [Lp.norm_def, hel, ENNReal.toReal_ofReal (hS x y).1]

private lemma sum_mul_sq_sub_eq_neg {n : ℕ} (a u : Fin n → ℝ) (ha : ∑ i, a i = 0) :
    ∑ i, ∑ j, a i * a j * (u i - u j) ^ 2 = -2 * (∑ i, a i * u i) ^ 2 := by
  have hexp : ∀ i j, a i * a j * (u i - u j) ^ 2 =
      (a i * u i ^ 2) * a j + a i * (a j * u j ^ 2) - 2 * ((a i * u i) * (a j * u j)) :=
    fun _ _ ↦ by ring
  simp_rw [hexp, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ha, mul_zero,
    Finset.sum_const_zero, zero_add]
  have h2 : ∑ i : Fin n, a i * ∑ j : Fin n, a j * u j ^ 2 = 0 := by
    rw [← Finset.sum_mul, ha, zero_mul]
  rw [h2, zero_sub, ← Finset.sum_mul]; ring

/-- Every measure definite kernel is conditionally negative definite. -/
theorem IsMeasureDefiniteKernel.isCondNegDefKernel {X : Type u} {k : X → X → ℝ}
    (hk : IsMeasureDefiniteKernel k) : IsCondNegDefKernel k := by
  refine isCondNegDefKernel_iff.mpr ⟨hk.nonneg, hk.diag_zero, hk.symm, fun n x a ha ↦ ?_⟩
  obtain ⟨Ω, _, μ, S, hmS, hS⟩ := isMeasureDefiniteKernel_iff.mp hk
  let U : Set Ω := ⋃ i ∈ (Finset.univ : Finset (Fin n)),
    ⋃ j ∈ (Finset.univ : Finset (Fin n)), symmDiff (S (x i)) (S (x j))
  have hUfin : μ U < ⊤ :=
    (measure_biUnion_finset_le _ _).trans_lt (ENNReal.sum_lt_top.mpr fun i _ ↦
      (measure_biUnion_finset_le _ _).trans_lt (ENNReal.sum_lt_top.mpr fun j _ ↦
        (hS (x i) (x j)).2 ▸ ENNReal.ofReal_lt_top))
  let ν : Measure Ω := μ.restrict U
  have hνfin : IsFiniteMeasure ν := ⟨by rw [Measure.restrict_apply_univ]; exact hUfin⟩
  let g (i : Fin n) (ω : Ω) : ℝ := (S (x i)).indicator (fun _ ↦ (1 : ℝ)) ω
  have hsq : ∀ i j : Fin n, (fun ω ↦ (g i ω - g j ω) ^ 2) =
      (symmDiff (S (x i)) (S (x j))).indicator (fun _ ↦ (1 : ℝ)) := fun i j ↦ by
    ext ω; by_cases hi : ω ∈ S (x i) <;> by_cases hj : ω ∈ S (x j) <;>
      simp [g, hi, hj, Set.symmDiff_def]
  have hk_int : ∀ i j : Fin n, k (x i) (x j) = ∫ ω, (g i ω - g j ω) ^ 2 ∂ν := fun i j ↦ by
    have hsub : symmDiff (S (x i)) (S (x j)) ⊆ U := fun ω hω ↦
      Set.mem_biUnion (Finset.mem_univ i) (Set.mem_biUnion (Finset.mem_univ j) hω)
    rw [hsq, integral_indicator_const (1 : ℝ) ((hmS (x i)).symmDiff (hmS (x j))), smul_eq_mul,
      mul_one, measureReal_def, Measure.restrict_apply ((hmS (x i)).symmDiff (hmS (x j))),
      Set.inter_eq_left.mpr hsub, ← (hS (x i) (x j)).2, ENNReal.toReal_ofReal (hS (x i) (x j)).1]
  have hint_ij : ∀ i j : Fin n, Integrable (fun ω ↦ a i * a j * (g i ω - g j ω) ^ 2) ν :=
    fun i j ↦ (hsq i j ▸ (integrable_const (1 : ℝ)).indicator
      ((hmS (x i)).symmDiff (hmS (x j)))).const_mul (a i * a j)
  have hsum_int : ∑ i, ∑ j, ∫ ω, a i * a j * (g i ω - g j ω) ^ 2 ∂ν =
      ∫ ω, (∑ i, ∑ j, a i * a j * (g i ω - g j ω) ^ 2) ∂ν := by
    rw [← Finset.sum_congr rfl fun i _ ↦ integral_finsetSum Finset.univ fun j _ ↦ hint_ij i j]
    exact (integral_finsetSum Finset.univ fun i _ ↦
      integrable_finsetSum Finset.univ fun j _ ↦ hint_ij i j).symm
  calc ∑ i, ∑ j, a i * a j * k (x i) (x j)
      = ∑ i, ∑ j, ∫ ω, a i * a j * (g i ω - g j ω) ^ 2 ∂ν :=
        Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
          rw [hk_int i j, integral_const_mul]
    _ = ∫ ω, (∑ i, ∑ j, a i * a j * (g i ω - g j ω) ^ 2) ∂ν := hsum_int
    _ = ∫ ω, (-2 * (∑ i, a i * g i ω) ^ 2) ∂ν :=
        integral_congr_ae (Filter.Eventually.of_forall fun ω ↦
          sum_mul_sq_sub_eq_neg a (fun i ↦ g i ω) ha)
    _ ≤ 0 := integral_nonpos fun ω ↦ by
        change -2 * (∑ i, a i * g i ω) ^ 2 ≤ 0
        nlinarith [sq_nonneg (∑ i, a i * g i ω)]

end MeasureDefiniteCone

/-! ### 2. Equivalence of $L^1$-Kernels and Measure Definite Kernels -/

section L1Equivalence

private lemma symmDiff_Iio_eq_Ico (a b : ℝ) :
    symmDiff (Set.Iio a) (Set.Iio b) = Set.Ico (min a b) (max a b) := by
  ext t; simp only [Set.mem_symmDiff, Set.mem_Iio, Set.mem_Ico, not_lt]
  rcases le_total a b with h | h
  · rw [min_eq_left h, max_eq_right h]
    exact ⟨fun h' ↦ h'.elim (fun ⟨h1, h2⟩ ↦ by linarith) fun ⟨h1, h2⟩ ↦ ⟨h2, h1⟩,
      fun ⟨h1, h2⟩ ↦ Or.inr ⟨h2, h1⟩⟩
  · rw [min_eq_right h, max_eq_left h]
    exact ⟨fun h' ↦ h'.elim (fun ⟨h1, h2⟩ ↦ ⟨h2, h1⟩) fun ⟨h1, h2⟩ ↦ by linarith,
      fun ⟨h1, h2⟩ ↦ Or.inl ⟨h2, h1⟩⟩

/-- Every $L^1$-kernel on a countable set admits a $\sigma$-finite measure-definite
representation on a product space with Lebesgue measure. -/
theorem IsL1Kernel.exists_sigmaFinite_measure {X : Type u} [Countable X] {k : X → X → ℝ}
    (hk : IsL1Kernel k) :
    ∃ (Ω : Type u) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : SigmaFinite μ) (S : X → Set Ω),
      (∀ x, MeasurableSet (S x)) ∧
        ∀ x y : X, 0 ≤ k x y ∧ ENNReal.ofReal (k x y) = μ (symmDiff (S x) (S y)) := by
  rcases isEmpty_or_nonempty X with hX | hX
  · obtain ⟨Y, mY, _, _, _⟩ := isL1Kernel_iff.mp hk
    exact ⟨Y, mY, 0, inferInstance, isEmptyElim, isEmptyElim, isEmptyElim⟩
  · obtain ⟨Y, mY, ν, f, hfk⟩ := isL1Kernel_iff.mp hk
    have hfm : ∀ x : X, AEMeasurable (f x) ν := fun x ↦ (Lp.aestronglyMeasurable (f x)).aemeasurable
    let g : X → Y → ℝ := fun x ↦ (hfm x).mk (f x)
    have hgm : ∀ x : X, Measurable (g x) := fun x ↦ (hfm x).measurable_mk
    have hg_int : ∀ x : X, Integrable (g x) ν :=
      fun x ↦ (L1.integrable_coeFn (f x)).congr (hfm x).ae_eq_mk
    let A (x : X) (n : ℕ) : Set Y := {y : Y | ((n + 1 : ℕ) : ℝ)⁻¹ ≤ |g x y|}
    have hAm : ∀ x n, MeasurableSet (A x n) :=
      fun x _ ↦ measurableSet_Ici.preimage (continuous_abs.measurable.comp (hgm x))
    have hAfin : ∀ x n, ν (A x n) < ⊤ := fun x n ↦ by
      let c : ℝ≥0∞ := ENNReal.ofReal ((n + 1 : ℕ) : ℝ)⁻¹
      have hc0 : c ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr (by positivity)
      have hle : c * ν (A x n) ≤ ∫⁻ y, ‖g x y‖ₑ ∂ν :=
        (setLIntegral_const (A x n) c).symm.trans_le <|
          (setLIntegral_mono' (hAm x n) fun y hy ↦ by
            rw [Real.eNorm_eq_ofReal_abs]; exact ENNReal.ofReal_le_ofReal hy).trans
          (lintegral_mono' Measure.restrict_le_self le_rfl)
      by_contra htop
      exact (hle.trans_lt (hg_int x).2).ne ((not_lt_top_iff.mp htop) ▸ ENNReal.mul_top hc0)
    let Y₀ : Set Y := ⋃ p : X × ℕ, A p.1 p.2
    have hY₀m : MeasurableSet Y₀ := MeasurableSet.iUnion fun p ↦ hAm p.1 p.2
    let ν₀ : Measure Y := ν.restrict Y₀
    obtain ⟨e, he⟩ := exists_surjective_nat (X × ℕ)
    have hσ : SigmaFinite ν₀ := ⟨⟨{
      set := fun m ↦ A (e m).1 (e m).2 ∪ Y₀ᶜ
      set_mem := fun _ ↦ trivial
      finite := fun m ↦ by
        rw [Measure.restrict_apply ((hAm _ _).union hY₀m.compl), Set.union_inter_distrib_right,
          Set.compl_inter_self, Set.union_empty]
        exact (measure_mono Set.inter_subset_left).trans_lt (hAfin _ _)
      spanning := by
        ext y; simp only [Set.mem_iUnion, Set.mem_union, Set.mem_compl_iff, Set.mem_univ, iff_true]
        by_cases hy : y ∈ Y₀
        · obtain ⟨p, hp⟩ := Set.mem_iUnion.mp hy; obtain ⟨m, rfl⟩ := he p; exact ⟨m, Or.inl hp⟩
        · exact ⟨0, Or.inr hy⟩ }⟩⟩
    have hg0 : ∀ y, y ∉ Y₀ → ∀ x : X, g x y = 0 := fun y hy x ↦ by
      have hlt : ∀ n : ℕ, |g x y| < ((n + 1 : ℕ) : ℝ)⁻¹ := fun n ↦
        lt_of_not_ge fun hge ↦ hy (Set.mem_iUnion.mpr ⟨(x, n), hge⟩)
      refine abs_eq_zero.mp (le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_) (abs_nonneg _))
      obtain ⟨n, hn⟩ := exists_nat_gt ε⁻¹
      have hinv : ((n + 1 : ℕ) : ℝ)⁻¹ < ε := (inv_lt_comm₀ (by positivity) hε).mpr
        (hn.trans (by exact_mod_cast Nat.lt_succ_self n))
      linarith [hlt n]
    let μ' : Measure (Y × ℝ) := ν₀.prod (volume : Measure ℝ)
    let T : X → Set (Y × ℝ) := fun x ↦ {p : Y × ℝ | p.2 < g x p.1}
    have hTm : ∀ x : X, MeasurableSet (T x) :=
      fun x ↦ measurableSet_lt measurable_snd ((hgm x).comp measurable_fst)
    refine ⟨Y × ℝ, inferInstance, μ', inferInstance, T, hTm, fun x y ↦
      ⟨by rw [hfk x y]; exact norm_nonneg _, ?_⟩⟩
    rw [Measure.prod_apply ((hTm x).symmDiff (hTm y))]
    have hslice : ∀ z : Y, (volume : Measure ℝ) (Prod.mk z ⁻¹' symmDiff (T x) (T y)) =
        ENNReal.ofReal |g x z - g y z| := fun z ↦ by
      have hpre : Prod.mk z ⁻¹' symmDiff (T x) (T y) =
          symmDiff (Set.Iio (g x z)) (Set.Iio (g y z)) := by rfl
      rw [hpre, symmDiff_Iio_eq_Ico, Real.volume_Ico]; congr 1
      rcases le_total (g x z) (g y z) with hle | hle
      · rw [max_eq_right hle, min_eq_left hle, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle)]
      · rw [max_eq_left hle, min_eq_right hle, abs_of_nonneg (sub_nonneg.mpr hle)]
    simp_rw [hslice]
    have hrest : ∫⁻ z, ENNReal.ofReal |g x z - g y z| ∂ν₀ = ∫⁻ z, ‖g x z - g y z‖ₑ ∂ν := by
      rw [← lintegral_indicator hY₀m]; refine lintegral_congr fun z ↦ ?_
      by_cases hz : z ∈ Y₀ <;> simp [hz, Real.eNorm_eq_ofReal_abs, hg0 z]
    have hae : ((f x - f y : Lp ℝ 1 ν) : Y → ℝ) =ᵐ[ν] g x - g y := by
      filter_upwards [Lp.coeFn_sub (f x) (f y), (hfm x).ae_eq_mk, (hfm y).ae_eq_mk]
        with z hsub hx hy
      rw [hsub, Pi.sub_apply, Pi.sub_apply, hx, hy]
    have hel : eLpNorm (f x - f y) 1 ν = ∫⁻ z, ‖g x z - g y z‖ₑ ∂ν := by
      rw [eLpNorm_congr_ae hae]
      exact eLpNorm_one_eq_lintegral_eNorm ((hgm x).sub (hgm y)).aestronglyMeasurable
    rw [hrest, ← hel, hfk x y, Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top _)]

/-- Every $L^1$-kernel on a countable set is measure definite. -/
theorem prop_L1_MD {X : Type u} [Countable X] {k : X → X → ℝ}
    (hk : IsL1Kernel k) : IsMeasureDefiniteKernel k := by
  obtain ⟨Ω, mΩ, μ, _, S, hmS, hS⟩ := hk.exists_sigmaFinite_measure
  exact isMeasureDefiniteKernel_iff.mpr ⟨Ω, mΩ, μ, S, hmS, hS⟩

/-- Over a countable set, measure definite kernels and $L^1$-kernels coincide. -/
theorem isMeasureDefiniteKernel_iff_isL1Kernel {X : Type u} [Countable X] {k : X → X → ℝ} :
    IsMeasureDefiniteKernel k ↔ IsL1Kernel k :=
  ⟨IsMeasureDefiniteKernel.isL1Kernel, prop_L1_MD⟩

end L1Equivalence

/-! ### 3. Universal Wall-Space Structures Associated to Measure Definite and $L^1$-Kernels -/

section WallSpaceCSV

/-- Over a countable set $X$, `WallSpace X` carries the Borel $\sigma$-algebra. -/
theorem borelSpace_wallSpace (X : Type u) [Countable X] : BorelSpace (WallSpace X) := inferInstance

/-- Over a countable set $X$, `WallSpace X` is pseudometrizable. -/
theorem pseudoMetrizableSpace_wallSpace (X : Type u) [Countable X] :
    PseudoMetrizableSpace (WallSpace X) :=
  (Topology.IsEmbedding.subtypeVal :
    Topology.IsEmbedding (Subtype.val : WallSpace X → X → Bool)).isInducing.pseudoMetrizableSpace

/-- Over a countable set $X$, `WallSpace X` is $\sigma$-compact. -/
theorem sigmaCompactSpace_wallSpace (X : Type u) [Countable X] :
    SigmaCompactSpace (WallSpace X) := by
  refine SigmaCompactSpace.mk ?_; rw [← iUnion_symmDiff_wallCut (X := X)]
  exact isSigmaCompact_iUnion _ fun p ↦ (isCompact_symmDiff_wallCut p.1 p.2).isSigmaCompact

/-- Every measure definite kernel or $L^1$-kernel on a countable set $X$ is represented by a
regular, $\sigma$-finite, locally finite Borel measure on `WallSpace X`. -/
theorem lemma_CSV {X : Type u} [Countable X] {k : X → X → ℝ}
    (hk : IsMeasureDefiniteKernel k ∨ IsL1Kernel k) :
    ∃ μ : Measure (WallSpace X), Measure.Regular μ ∧ SigmaFinite μ ∧ IsLocallyFiniteMeasure μ ∧
      ∀ x y : X, 0 ≤ k x y ∧ ENNReal.ofReal (k x y) = μ (symmDiff (wallCut x) (wallCut y)) := by
  classical
  obtain ⟨Ω, _, ν, T, hmT, hT⟩ := isMeasureDefiniteKernel_iff.mp (hk.elim id prop_L1_MD)
  let Ω₀ : Set Ω := ⋃ p : X × X, symmDiff (T p.1) (T p.2)
  have hΩ₀m : MeasurableSet Ω₀ := MeasurableSet.iUnion fun p ↦ (hmT p.1).symmDiff (hmT p.2)
  let ν₀ : Measure Ω₀ := ν.comap (Subtype.val : Ω₀ → Ω)
  have hc_nontriv : ∀ ω : Ω₀,
      (fun z : X ↦ decide (ω.1 ∈ T z)) ≠ (fun _ ↦ false) ∧
      (fun z : X ↦ decide (ω.1 ∈ T z)) ≠ (fun _ ↦ true) := fun ⟨ω, hω⟩ ↦ by
    obtain ⟨⟨x, y⟩, ⟨hx, hy⟩ | ⟨hy, hx⟩⟩ := Set.mem_iUnion.mp hω
    · exact ⟨fun h ↦ by simpa [hx] using congrFun h x, fun h ↦ by simpa [hy] using congrFun h y⟩
    · exact ⟨fun h ↦ by simpa [hy] using congrFun h y, fun h ↦ by simpa [hx] using congrFun h x⟩
  let φ : Ω₀ → WallSpace X := fun ω ↦ ⟨fun z ↦ decide (ω.1 ∈ T z), hc_nontriv ω⟩
  have hφm : Measurable φ := by
    refine Measurable.subtype_mk (measurable_pi_iff.mpr fun z ↦ ?_)
    rw [show (fun ω : Ω₀ ↦ decide (ω.1 ∈ T z)) = fun ω ↦ if ω.1 ∈ T z then true else false by
      ext; simp]
    exact Measurable.ite ((hmT z).preimage measurable_subtype_coe)
      measurable_const measurable_const
  let μ : Measure (WallSpace X) := ν₀.map φ
  have hμ_apply : ∀ x y : X, μ (symmDiff (wallCut x) (wallCut y)) = ENNReal.ofReal (k x y) := by
    intro x y
    have hms : MeasurableSet (symmDiff (wallCut x) (wallCut y)) :=
      (measurableSet_wallCut x).symmDiff (measurableSet_wallCut y)
    rw [Measure.map_apply hφm hms, (MeasurableEmbedding.subtype_coe hΩ₀m).comap_apply, (hT x y).2]
    congr 1; ext ω; constructor
    · rintro ⟨⟨ω', _⟩, hpre, rfl⟩
      simpa only [Set.mem_preimage, Set.mem_symmDiff, Set.mem_sdiff, mem_wallCut, φ,
        decide_eq_true_eq] using hpre
    · intro hxy
      exact ⟨⟨ω, Set.mem_iUnion.mpr ⟨(x, y), hxy⟩⟩,
        by simpa only [Set.mem_preimage, Set.mem_symmDiff, Set.mem_sdiff, mem_wallCut, φ,
          decide_eq_true_eq] using hxy, rfl⟩
  have hpm : PseudoMetrizableSpace (WallSpace X) := pseudoMetrizableSpace_wallSpace X
  have hσc : SigmaCompactSpace (WallSpace X) := sigmaCompactSpace_wallSpace X
  have hloc : IsLocallyFiniteMeasure μ := ⟨fun c ↦ by
    obtain ⟨⟨x, y⟩, hc⟩ := Set.mem_iUnion.mp (iUnion_symmDiff_wallCut (X := X) ▸ Set.mem_univ c)
    exact ⟨symmDiff (wallCut x) (wallCut y), (isClopen_symmDiff_wallCut x y).isOpen.mem_nhds hc,
      (hμ_apply x y).symm ▸ ENNReal.ofReal_lt_top⟩⟩
  exact ⟨μ, inferInstance, inferInstance, hloc, fun x y ↦ ⟨(hT x y).1, (hμ_apply x y).symm⟩⟩

/-- Convenience specialization of `lemma_CSV` for measure definite kernels, including the real
`.toReal` evaluation identity. -/
theorem lemma_CSV_of_isMeasureDefiniteKernel {X : Type u} [Countable X] {k : X → X → ℝ}
    (hk : IsMeasureDefiniteKernel k) :
    ∃ μ : Measure (WallSpace X), Measure.Regular μ ∧ SigmaFinite μ ∧ IsLocallyFiniteMeasure μ ∧
      (∀ x y : X, 0 ≤ k x y ∧ ENNReal.ofReal (k x y) = μ (symmDiff (wallCut x) (wallCut y))) ∧
      ∀ x y : X, (μ (symmDiff (wallCut x) (wallCut y))).toReal = k x y := by
  obtain ⟨μ, hreg, hσ, hloc, hμ⟩ := lemma_CSV (Or.inl hk)
  exact ⟨μ, hreg, hσ, hloc, hμ, fun x y ↦ by rw [← (hμ x y).2, ENNReal.toReal_ofReal (hμ x y).1]⟩

/-- Convenience specialization of `lemma_CSV` for $L^1$-kernels, including the real `.toReal`
evaluation identity. -/
theorem lemma_CSV_of_isL1Kernel {X : Type u} [Countable X] {k : X → X → ℝ}
    (hk : IsL1Kernel k) :
    ∃ μ : Measure (WallSpace X), Measure.Regular μ ∧ SigmaFinite μ ∧ IsLocallyFiniteMeasure μ ∧
      (∀ x y : X, 0 ≤ k x y ∧ ENNReal.ofReal (k x y) = μ (symmDiff (wallCut x) (wallCut y))) ∧
      ∀ x y : X, (μ (symmDiff (wallCut x) (wallCut y))).toReal = k x y :=
  lemma_CSV_of_isMeasureDefiniteKernel (prop_L1_MD hk)

end WallSpaceCSV

/-! ### 4. Closure of Measure Definite Kernels under Pointwise Convergence -/

section PointwiseConvergence

private lemma tendsto_finsetSum_ennreal {ι α : Type*} {l : Filter α} (s : Finset ι)
    {f : ι → α → ℝ≥0∞} {g : ι → ℝ≥0∞} (hf : ∀ i ∈ s, Filter.Tendsto (f i) l (𝓝 (g i))) :
    Filter.Tendsto (fun a ↦ ∑ i ∈ s, f i a) l (𝓝 (∑ i ∈ s, g i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [tendsto_const_nhds]
  | insert i t hit ih =>
    simp_rw [Finset.sum_insert hit]
    exact (hf i (Finset.mem_insert_self i t)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

/-- Over a countable set $X$, the class of measure definite kernels is closed under pointwise
convergence. -/
theorem prop_MD_PW_convergence {X : Type u} [Countable X] {k_seq : ℕ → X → X → ℝ}
    {k : X → X → ℝ} (hk_seq : ∀ n, IsMeasureDefiniteKernel (k_seq n))
    (hlim : ∀ x y : X, Filter.Tendsto (fun n ↦ k_seq n x y) Filter.atTop (𝓝 (k x y))) :
    IsMeasureDefiniteKernel k := by
  have hk0 : ∀ x y : X, 0 ≤ k x y := fun x y ↦
    ge_of_tendsto (hlim x y) (Filter.Eventually.of_forall fun n ↦ (hk_seq n).nonneg x y)
  by_cases hsub : Subsingleton X
  · have hk_eq : k = 0 := by
      ext x y; change k x y = 0; obtain rfl : x = y := hsub.elim x y
      exact tendsto_nhds_unique (hlim x x)
        (by simpa only [(hk_seq _).diag_zero x] using (tendsto_const_nhds (x := (0 : ℝ))))
    exact hk_eq ▸ IsMeasureDefiniteKernel.zero
  · have hpm : PseudoMetrizableSpace (WallSpace X) := pseudoMetrizableSpace_wallSpace X
    have hnt : Nontrivial X := not_subsingleton_iff_nontrivial.mp hsub
    have hne : Nonempty (X × X) := inferInstance
    obtain ⟨e, he⟩ := exists_surjective_nat (X × X)
    let U : ℕ → Set (WallSpace X) := fun m ↦ symmDiff (wallCut (e m).1) (wallCut (e m).2)
    let T : ℕ → Set (WallSpace X) := disjointed U
    have hU_clopen : ∀ m, IsClopen (U m) := fun m ↦ isClopen_symmDiff_wallCut (e m).1 (e m).2
    have hT_clopen : ∀ m, IsClopen (T m) :=
      fun m ↦ disjointedRec (fun _ j ht ↦ ht.diff (hU_clopen j)) (hU_clopen m)
    have hT_comp : ∀ m, IsCompact (T m) := fun m ↦
      (isCompact_symmDiff_wallCut (e m).1 (e m).2).of_isClosed_subset
        (hT_clopen m).isClosed (disjointed_le U m)
    have hT_meas : ∀ m, MeasurableSet (T m) := fun m ↦ (hT_clopen m).isOpen.measurableSet
    have hT_disj : Pairwise (Function.onFun Disjoint T) := disjoint_disjointed U
    have hU_sub_T : ∀ m₀ : ℕ, U m₀ ⊆ ⋃ m ∈ Finset.range (m₀ + 1), T m := fun m₀ c hc ↦ by
      have hps : c ∈ partialSups T m₀ := by
        rw [partialSups_disjointed]; exact le_partialSups U m₀ hc
      rw [partialSups_eq_biSup] at hps; obtain ⟨m, hm, hcm⟩ := Set.mem_iUnion₂.mp hps
      exact Set.mem_biUnion (Finset.mem_range.mpr (Nat.lt_succ_of_le hm)) hcm
    have hT_disj_U : ∀ {m m₀ : ℕ}, m₀ < m → Disjoint (T m) (U m₀) := fun {m m₀} hlt ↦
      Set.disjoint_left.mpr fun c hcm hcU ↦ by
        obtain ⟨j, hj, hcj⟩ := Set.mem_iUnion₂.mp (hU_sub_T m₀ hcU)
        exact Set.disjoint_left.mp
          (hT_disj (Nat.lt_of_lt_of_le (Finset.mem_range.mp hj) hlt).ne') hcm hcj
    choose μ_seq hμ_seq using fun n ↦ lemma_CSV (Or.inl (hk_seq n))
    have hν_fin : ∀ m n : ℕ, IsFiniteMeasure ((μ_seq n).restrict (T m)) := fun m n ↦ ⟨by
      rw [Measure.restrict_apply_univ]; exact (measure_mono (disjointed_le U m)).trans_lt
        (((hμ_seq n).2.2.2 (e m).1 (e m).2).2 ▸ ENNReal.ofReal_lt_top)⟩
    let ν (m n : ℕ) : FiniteMeasure (WallSpace X) := ⟨(μ_seq n).restrict (T m), hν_fin m n⟩
    obtain ⟨ℱ, hℱ⟩ := Ultrafilter.exists_le (Filter.atTop : Filter ℕ)
    have hex_lim : ∀ m : ℕ, ∃ μ_m : FiniteMeasure (WallSpace X),
        (μ_m : Measure (WallSpace X)) (T m)ᶜ = 0 ∧ Filter.Tendsto (ν m) ℱ (𝓝 μ_m) := fun m ↦ by
      have hev_lt : ∀ᶠ n in (ℱ : Filter ℕ), k_seq n (e m).1 (e m).2 < k (e m).1 (e m).2 + 1 :=
        hℱ ((hlim (e m).1 (e m).2).eventually (gt_mem_nhds (by linarith)))
      refine TauCeti.exists_tendsto_finiteMeasure_of_eventually_measure_compl_eq_zero
        (hT_comp m) (C := k (e m).1 (e m).2 + 1) (hev_lt.mono fun n hn ↦ ⟨?_, ?_⟩)
      · change ((μ_seq n).restrict (T m)) (T m)ᶜ = 0
        rw [Measure.restrict_apply (hT_meas m).compl, Set.compl_inter_self, measure_empty]
      · change ((μ_seq n).restrict (T m)).real Set.univ ≤ k (e m).1 (e m).2 + 1
        rw [measureReal_def, Measure.restrict_apply_univ]
        have hle : μ_seq n (T m) ≤ ENNReal.ofReal (k_seq n (e m).1 (e m).2) :=
          ((hμ_seq n).2.2.2 (e m).1 (e m).2).2 ▸ measure_mono (disjointed_le U m)
        exact ((ENNReal.toReal_mono ENNReal.ofReal_ne_top hle).trans_eq
          (ENNReal.toReal_ofReal ((hk_seq n).nonneg _ _))).trans hn.le
    choose μ_lim hμ_lim using hex_lim
    let μ : Measure (WallSpace X) := Measure.sum fun m : ℕ ↦ (μ_lim m : Measure (WallSpace X))
    refine IsMeasureDefiniteKernel.of_measure μ wallCut measurableSet_wallCut hk0 fun x y ↦ ?_
    obtain ⟨m₀, hm₀⟩ := he (x, y)
    have hUm₀ : symmDiff (wallCut x) (wallCut y) = U m₀ := by simp [U, hm₀]
    have hμ_sum : μ (U m₀) =
        ∑ m ∈ Finset.range (m₀ + 1), (μ_lim m : Measure (WallSpace X)) (U m₀) := by
      rw [Measure.sum_apply _ (hU_clopen m₀).isOpen.measurableSet]
      refine tsum_eq_sum fun m hm ↦ measure_mono_null (Disjoint.subset_compl_left
        (hT_disj_U (Nat.lt_of_not_ge fun hle ↦
          hm (Finset.mem_range.mpr (Nat.lt_succ_of_le hle))))) (hμ_lim m).1
    have hseq_sum : ∀ n : ℕ, ENNReal.ofReal (k_seq n x y) =
        ∑ m ∈ Finset.range (m₀ + 1), (ν m n : Measure (WallSpace X)) (U m₀) := fun n ↦ by
      have hk_eq : ENNReal.ofReal (k_seq n x y) = μ_seq n (U m₀) := by
        simpa only [U, hm₀] using ((hμ_seq n).2.2.2 x y).2
      have hpart : U m₀ = ⋃ m ∈ Finset.range (m₀ + 1), U m₀ ∩ T m := by
        ext c; simp only [Set.mem_iUnion, Set.mem_inter_iff, exists_prop]
        refine ⟨fun hc ↦ ?_, fun ⟨_, _, hc, _⟩ ↦ hc⟩
        obtain ⟨m, hm, hcm⟩ := Set.mem_iUnion₂.mp (hU_sub_T m₀ hc); exact ⟨m, hm, hc, hcm⟩
      have hdisj : (Finset.range (m₀ + 1) : Set ℕ).PairwiseDisjoint (fun m ↦ U m₀ ∩ T m) :=
        fun m₁ _ m₂ _ hne ↦ (hT_disj hne).mono Set.inter_subset_right Set.inter_subset_right
      rw [hk_eq]; conv_lhs => rw [hpart]
      rw [measure_biUnion_finset hdisj
        (fun m _ ↦ (hU_clopen m₀).isOpen.measurableSet.inter (hT_meas m))]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      change μ_seq n (U m₀ ∩ T m) = ((μ_seq n).restrict (T m)) (U m₀)
      rw [Measure.restrict_apply (hU_clopen m₀).isOpen.measurableSet]
    have htend_rhs : Filter.Tendsto
        (fun n ↦ ∑ m ∈ Finset.range (m₀ + 1), (ν m n : Measure (WallSpace X)) (U m₀))
        ℱ (𝓝 (∑ m ∈ Finset.range (m₀ + 1), (μ_lim m : Measure (WallSpace X)) (U m₀))) :=
      tendsto_finsetSum_ennreal _ fun m _ ↦
        MeasureTheory.FiniteMeasure.tendsto_measure_of_null_frontier_of_tendsto (hμ_lim m).2
          (by rw [(hU_clopen m₀).frontier_eq, measure_empty])
    have htend_lhs : Filter.Tendsto
        (fun n ↦ ENNReal.ofReal (k_seq n x y)) ℱ (𝓝 (ENNReal.ofReal (k x y))) :=
      (ENNReal.continuous_ofReal.tendsto _).comp ((hlim x y).mono_left hℱ)
    simp_rw [← hseq_sum] at htend_rhs
    rw [hUm₀, hμ_sum]; exact tendsto_nhds_unique htend_lhs htend_rhs

end PointwiseConvergence

/-! ### 5. Percolation Two-Point Functions: Positive Definiteness and Measure Definiteness -/

section PercolationTwoPoint

private def validBridge {V : Type u} {G : SimpleGraph V} (G_Dc : SimpleGraph V)
    (endpoints : Sym2 V → Bool → V × V) (D : Set G.edgeSet) :
    List (D × Bool) → V → V → Prop
  | [], a, b => G_Dc.Reachable a b
  | head :: tail, a, b =>
      G_Dc.Reachable a (endpoints head.1.1.1 head.2).1 ∧
        validBridge G_Dc endpoints D tail (endpoints head.1.1.1 head.2).2 b

private lemma exists_finset_open_hull_equiv {V : Type u} (G : SimpleGraph V)
    (P : Measure (G.edgeSet → Bool)) (F : Finset V) :
    ∃ A : F → F → Set (G.edgeSet → Bool),
      (∀ x y : F, MeasurableSet (A x y)) ∧
      (∀ x y : F, P (A x y) = P (G.bondConnEvent x.1 y.1)) ∧
      (∀ (x : F) (ω : G.edgeSet → Bool), ω ∈ A x x) ∧
      (∀ (x y : F) (ω : G.edgeSet → Bool), ω ∈ A x y → ω ∈ A y x) ∧
      (∀ (x y z : F) (ω : G.edgeSet → Bool), ω ∈ A x y → ω ∈ A y z → ω ∈ A x z) := by
  classical
  let H (x y : F) : Set (G.edgeSet → Bool) := toMeasurable P (G.bondConnEvent x.1 y.1)
  have hHm : ∀ x y : F, MeasurableSet (H x y) := fun _ _ ↦ measurableSet_toMeasurable P _
  have hHP : ∀ x y : F, P (H x y) = P (G.bondConnEvent x.1 y.1) :=
    fun _ _ ↦ measure_toMeasurable _
  have hH_sub : ∀ x y : F, G.bondConnEvent x.1 y.1 ⊆ H x y :=
    fun _ _ ↦ subset_toMeasurable P _
  choose I t hI_cnt hH_eq using fun p : F × F ↦
    (hHm p.1 p.2).eq_preimage_restrict_countable
  let D : Set G.edgeSet := ⋃ p : F × F, I p
  have hD_cnt : D.Countable := Set.countable_iUnion hI_cnt
  have _ : Countable D := hD_cnt.to_subtype
  let G_Dc : SimpleGraph V := G.bondOpenGraph (fun e ↦ decide (e ∉ D))
  let endpoints : Sym2 V → Bool → V × V := fun s b ↦ if b then s.out else s.out.swap
  have hend_sym : ∀ (s : Sym2 V) (b : Bool), s((endpoints s b).1, (endpoints s b).2) = s := by
    intro s b; cases b
    · simp only [endpoints, Bool.false_eq_true, ↓reduceIte, Prod.fst_swap, Prod.snd_swap,
        Sym2.eq_swap]
      exact s.out_eq
    · exact s.out_eq
  have hend_exists : ∀ (s : Sym2 V) {a b : V}, s(a, b) = s →
      ∃ dir : Bool, endpoints s dir = (a, b) := by
    intro s a b hab
    have hmem := Sym2.eq_iff.mp (s.out_eq.trans hab.symm)
    rcases hmem with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨true, by simp only [endpoints, ↓reduceIte]; exact Prod.ext h1 h2⟩
    · exact ⟨false, by simp only [endpoints, Bool.false_eq_true, ↓reduceIte]; exact Prod.ext h2 h1⟩
  have hvalid_prepend : ∀ {L : List (D × Bool)} {a₁ a₂ b : V},
      G_Dc.Reachable a₁ a₂ → validBridge G_Dc endpoints D L a₂ b →
        validBridge G_Dc endpoints D L a₁ b := by
    intro L
    induction L with
    | nil => intro _ _ _ h12 h2b; exact h12.trans h2b
    | cons _ _ _ =>
      intro _ _ _ h12 ⟨h2p, hrest⟩
      exact ⟨h12.trans h2p, hrest⟩
  let ωPlus : (G.edgeSet → Bool) → (G.edgeSet → Bool) :=
    fun ω e ↦ if e ∈ D then ω e else true
  have hreach_iff : ∀ (ω : G.edgeSet → Bool) (a b : V),
      (G.bondOpenGraph (ωPlus ω)).Reachable a b ↔
      ∃ L : List (D × Bool), validBridge G_Dc endpoints D L a b ∧
        ∀ x ∈ L, ω x.1.1 = true := by
    intro ω a b
    constructor
    · rintro ⟨w⟩
      induction w with
      | nil => exact ⟨[], SimpleGraph.Reachable.refl _, fun _ h ↦ by cases h⟩
      | @cons a c d hadj _ ih =>
        obtain ⟨L', hV', hO'⟩ := ih
        obtain ⟨hadjG, hopen⟩ := (G.bondOpenGraph_adj (ωPlus ω) a c).mp hadj
        let e : G.edgeSet := ⟨s(a, c), G.mem_edgeSet.mpr hadjG⟩
        by_cases heD : e ∈ D
        · obtain ⟨dir, hdir⟩ := hend_exists e.1 rfl
          have hωe : ω e = true := by
            have h' : ωPlus ω e = true := hopen
            dsimp only [ωPlus] at h'
            simpa only [heD, ↓reduceIte] using h'
          have hvb : validBridge G_Dc endpoints D ((⟨e, heD⟩, dir) :: L') a d := by
            change G_Dc.Reachable a (endpoints e.1 dir).1 ∧
              validBridge G_Dc endpoints D L' (endpoints e.1 dir).2 d
            rw [congrArg Prod.fst hdir, congrArg Prod.snd hdir]
            exact ⟨SimpleGraph.Reachable.refl a, hV'⟩
          refine ⟨(⟨e, heD⟩, dir) :: L', hvb, fun x hx ↦ ?_⟩
          rcases List.mem_cons.mp hx with rfl | hx'
          · exact hωe
          · exact hO' x hx'
        · have hadjDc : G_Dc.Adj a c :=
            (G.bondOpenGraph_adj _ a c).mpr ⟨hadjG, decide_eq_true heD⟩
          exact ⟨L', hvalid_prepend hadjDc.reachable hV', hO'⟩
    · rintro ⟨L, hV, hO⟩
      induction L generalizing a with
      | nil =>
        refine SimpleGraph.Reachable.mono (G := G_Dc) (fun x y hadj ↦ ?_) hV
        obtain ⟨hadjG, hnotD⟩ := (G.bondOpenGraph_adj _ x y).mp hadj
        rw [decide_eq_true_eq] at hnotD
        exact (G.bondOpenGraph_adj _ x y).mpr ⟨hadjG, by simp [ωPlus, hnotD]⟩
      | cons head tail ih =>
        obtain ⟨h1, h2⟩ := hV
        have hstep1 :
            (G.bondOpenGraph (ωPlus ω)).Reachable a (endpoints head.1.1.1 head.2).1 := by
          refine SimpleGraph.Reachable.mono (G := G_Dc) (fun x y hadj ↦ ?_) h1
          obtain ⟨hadjG, hnotD⟩ := (G.bondOpenGraph_adj _ x y).mp hadj
          rw [decide_eq_true_eq] at hnotD
          exact (G.bondOpenGraph_adj _ x y).mpr ⟨hadjG, by simp [ωPlus, hnotD]⟩
        have hadjG : G.Adj (endpoints head.1.1.1 head.2).1 (endpoints head.1.1.1 head.2).2 := by
          have hm := head.1.1.2
          rw [← hend_sym head.1.1.1 head.2] at hm
          exact G.mem_edgeSet.mp hm
        have hstep2 : (G.bondOpenGraph (ωPlus ω)).Adj
            (endpoints head.1.1.1 head.2).1 (endpoints head.1.1.1 head.2).2 := by
          refine (G.bondOpenGraph_adj _ _ _).mpr ⟨hadjG, ?_⟩
          have hs_eq : (⟨s((endpoints head.1.1.1 head.2).1, (endpoints head.1.1.1 head.2).2),
              G.mem_edgeSet.mpr hadjG⟩ : G.edgeSet) = head.1.1 :=
            Subtype.ext (hend_sym head.1.1.1 head.2)
          rw [hs_eq]
          dsimp only [ωPlus]
          split_ifs <;> simp [hO head List.mem_cons_self]
        have hstep3 := ih (endpoints head.1.1.1 head.2).2 h2
          fun x hx ↦ hO x (List.mem_cons_of_mem _ hx)
        exact hstep1.trans (hstep2.reachable.trans hstep3)
  let A (x y : F) : Set (G.edgeSet → Bool) := {ω | (G.bondOpenGraph (ωPlus ω)).Reachable x.1 y.1}
  have hAm : ∀ x y : F, MeasurableSet (A x y) := fun x y ↦ by
    have hA_eq : A x y =
        ⋃ L : {L : List (D × Bool) // validBridge G_Dc endpoints D L x.1 y.1},
          ⋂ z ∈ L.1, {ω : G.edgeSet → Bool | ω z.1.1 = true} := by
      ext ω
      simp only [A, Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_iInter, Subtype.exists]
      refine (hreach_iff ω x.1 y.1).trans ⟨?_, ?_⟩
      · rintro ⟨L, hV, hO⟩; exact ⟨L, hV, fun z hzL ↦ hO z hzL⟩
      · rintro ⟨L, hV, hO⟩; exact ⟨L, hV, fun z hzL ↦ hO z hzL⟩
    rw [hA_eq]
    refine MeasurableSet.iUnion fun L ↦ MeasurableSet.biInter (Set.to_countable _) fun z _ ↦ ?_
    exact (measurableSet_singleton true).preimage (measurable_pi_apply z.1.1)
  have hC_sub_A : ∀ x y : F, G.bondConnEvent x.1 y.1 ⊆ A x y := fun x y ω hω ↦ by
    refine SimpleGraph.Reachable.mono (G := G.bondOpenGraph ω) (fun u v hadj ↦ ?_)
      ((G.mem_bondConnEvent x.1 y.1 ω).mp hω)
    obtain ⟨hGuv, hopen⟩ := (G.bondOpenGraph_adj ω u v).mp hadj
    refine (G.bondOpenGraph_adj (ωPlus ω) u v).mpr ⟨hGuv, ?_⟩
    dsimp only [ωPlus]; split_ifs <;> simp [hopen]
  have hA_sub_H : ∀ x y : F, A x y ⊆ H x y := fun x y ω hω ↦ by
    have hω_plus_in : ωPlus ω ∈ H x y :=
      hH_sub x y ((G.mem_bondConnEvent x.1 y.1 (ωPlus ω)).mpr hω)
    have hI_sub : I (x, y) ⊆ D := Set.subset_iUnion I (x, y)
    have hrestr : (I (x, y)).domRestrict (ωPlus ω) = (I (x, y)).domRestrict ω := by
      ext ⟨e, he⟩
      simp only [Set.domRestrict_apply, ωPlus]
      split_ifs with h
      · rfl
      · exact False.elim (h (hI_sub he))
    have h1 := hH_eq (x, y)
    have hp1 : (I (x, y)).domRestrict (ωPlus ω) ∈ t (x, y) := by
      rwa [← Set.mem_preimage, ← h1]
    have hp2 : (I (x, y)).domRestrict ω ∈ t (x, y) := by rwa [← hrestr]
    have hp3 : ω ∈ (I (x, y)).domRestrict ⁻¹' t (x, y) := hp2
    rwa [← h1] at hp3
  have hAP : ∀ x y : F, P (A x y) = P (G.bondConnEvent x.1 y.1) := fun x y ↦
    le_antisymm ((measure_mono (hA_sub_H x y)).trans_eq (hHP x y)) (measure_mono (hC_sub_A x y))
  exact ⟨A, hAm, hAP,
    fun _ _ ↦ SimpleGraph.Reachable.refl _,
    fun _ _ _ h ↦ h.symm,
    fun _ _ _ _ h1 h2 ↦ h1.trans h2⟩

/-- For any general bond percolation $P$ on an arbitrary graph $G$, `twoPointFun G P` is a
normalized positive definite kernel. -/
theorem lemma_TPF_PD {V : Type u} (G : SimpleGraph V)
    (P : Measure (G.edgeSet → Bool)) [IsProbabilityMeasure P] :
    IsNormalizedKernel (twoPointFun G P) ∧ IsPosDefKernel (twoPointFun G P) := by
  classical
  refine ⟨isNormalizedKernel_iff.mpr (twoPointFun_self G P), isPosDefKernel_iff.mpr fun n v a ↦ ?_⟩
  let F : Finset V := Finset.univ.image v
  have hv_mem : ∀ i : Fin n, v i ∈ F := fun i ↦ Finset.mem_image_of_mem v (Finset.mem_univ i)
  obtain ⟨A, hAm, hAP, hArefl, hAsymm, hAtrans⟩ := exists_finset_open_hull_equiv G P F
  let v' (i : Fin n) : F := ⟨v i, hv_mem i⟩
  let ind (i j : Fin n) (ω : G.edgeSet → Bool) : ℂ :=
    (A (v' i) (v' j)).indicator (fun _ ↦ (1 : ℂ)) ω
  let Fsum (ω : G.edgeSet → Bool) : ℂ := ∑ i, ∑ j, star (a i) * a j * ind i j ω
  have hpt : ∀ ω, 0 ≤ (Fsum ω).re ∧ (Fsum ω).im = 0 := fun ω ↦ by
    let C (i : Fin n) : Finset (Fin n) := Finset.univ.filter fun j ↦ ω ∈ A (v' i) (v' j)
    let cls : Finset (Finset (Fin n)) := Finset.univ.image C
    have hdisj : (cls : Set (Finset (Fin n))).PairwiseDisjoint id := by
      rintro s₁ hs₁ s₂ hs₂ hne
      obtain ⟨i₁, -, rfl⟩ := Finset.mem_image.mp hs₁
      obtain ⟨i₂, -, rfl⟩ := Finset.mem_image.mp hs₂
      refine Finset.disjoint_left.mpr fun k hk₁ hk₂ ↦ hne ?_
      have hr₁ := (Finset.mem_filter.mp hk₁).2
      have hr₂ := (Finset.mem_filter.mp hk₂).2
      ext j; simp only [C, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h ↦ hAtrans _ _ _ ω hr₂ (hAtrans _ _ _ ω (hAsymm _ _ ω hr₁) h),
        fun h ↦ hAtrans _ _ _ ω hr₁ (hAtrans _ _ _ ω (hAsymm _ _ ω hr₂) h)⟩
    have hunion : cls.biUnion id = Finset.univ := by
      ext i; simp only [cls, C, Finset.mem_biUnion, Finset.mem_image, Finset.mem_univ, true_and,
        id_eq, exists_exists_eq_and, Finset.mem_filter, iff_true]
      exact ⟨i, hArefl (v' i) ω⟩
    have hF_eq : Fsum ω = ((∑ s ∈ cls, ‖∑ j ∈ s, a j‖ ^ 2 : ℝ) : ℂ) := by
      have hbi :=
        Finset.sum_biUnion (f := fun i ↦ ∑ j : Fin n, star (a i) * a j * ind i j ω) hdisj
      rw [hunion] at hbi; dsimp only [Fsum]; rw [hbi]; push_cast
      refine Finset.sum_congr rfl fun s hs ↦ ?_
      obtain ⟨i₀, -, rfl⟩ := Finset.mem_image.mp hs; dsimp only [id]
      have hinner : ∀ i ∈ C i₀, ∑ j : Fin n, star (a i) * a j * ind i j ω =
          ∑ j ∈ C i₀, star (a i) * a j := fun i hi ↦ by
        have hri := (Finset.mem_filter.mp hi).2
        have hflt : (Finset.univ.filter fun j ↦ ω ∈ A (v' i) (v' j)) = C i₀ := by
          ext j; simp only [C, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨fun h ↦ hAtrans _ _ _ ω hri h,
            fun h ↦ hAtrans _ _ _ ω (hAsymm _ _ ω hri) h⟩
        rw [← hflt, Finset.sum_filter]; refine Finset.sum_congr rfl fun j _ ↦ ?_
        by_cases hj : ω ∈ A (v' i) (v' j) <;> simp [ind, hj]
      rw [Finset.sum_congr rfl hinner]
      have hsq_c : ∑ i ∈ C i₀, ∑ j ∈ C i₀, star (a i) * a j =
          star (∑ i ∈ C i₀, a i) * (∑ j ∈ C i₀, a j) := by
        rw [star_sum, Finset.sum_mul]
        exact Finset.sum_congr rfl fun i _ ↦ (Finset.mul_sum _ _ _).symm
      rw [hsq_c, RCLike.star_def, RCLike.conj_mul]; norm_cast
    rw [hF_eq, Complex.ofReal_re, Complex.ofReal_im]
    exact ⟨Finset.sum_nonneg fun _ _ ↦ sq_nonneg _, rfl⟩
  have hint_ij : ∀ i j : Fin n, Integrable (fun ω ↦ star (a i) * a j * ind i j ω) P :=
    fun i j ↦ ((integrable_const (1 : ℂ)).indicator (hAm (v' i) (v' j))).const_mul
      (star (a i) * a j)
  have hint_F : Integrable Fsum P := integrable_finsetSum Finset.univ fun i _ ↦
    integrable_finsetSum Finset.univ fun j _ ↦ hint_ij i j
  have h_eval : ∫ ω, Fsum ω ∂P =
      ∑ i, ∑ j, star (a i) * a j * (twoPointFun G P (v i) (v j) : ℂ) := by
    dsimp only [Fsum]
    rw [integral_finsetSum Finset.univ fun i _ ↦
      integrable_finsetSum Finset.univ fun j _ ↦ hint_ij i j]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [integral_finsetSum Finset.univ fun j _ ↦ hint_ij i j]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [integral_const_mul, twoPointFun_def]; congr 1; dsimp only [ind]
    rw [integral_indicator_const (1 : ℂ) (hAm (v' i) (v' j)),
      Complex.real_smul, mul_one, measureReal_def, hAP (v' i) (v' j)]
    rfl
  rw [← h_eval, Complex.nonneg_iff]; refine ⟨?_, ?_⟩
  · rw [← RCLike.re_eq_complex_re, ← integral_re hint_F]; exact integral_nonneg fun ω ↦ (hpt ω).1
  · rw [← RCLike.im_eq_complex_im, ← integral_im hint_F]
    exact (integral_eq_zero_of_ae (Filter.Eventually.of_forall fun ω ↦ (hpt ω).2)).symm

private def wallCylRing (V : Type u) : Set (Set (V → Bool)) :=
  {U | ∃ (J : Finset V) (S : Set (J → Bool)),
    (fun _ : J ↦ false) ∉ S ∧ (fun _ : J ↦ true) ∉ S ∧ U = cylinder J S}

private lemma empty_mem_wallCylRing (V : Type u) : ∅ ∈ wallCylRing V :=
  ⟨∅, ∅, id, id, (cylinder_empty ∅).symm⟩

private lemma isClopen_mem_wallCylRing {V : Type u} {U : Set (V → Bool)}
    (hU : U ∈ wallCylRing V) : IsClopen U := by
  obtain ⟨J, S, _, _, rfl⟩ := hU
  have hcont : Continuous (J.restrict : (V → Bool) → (J → Bool)) :=
    continuous_pi fun j ↦ continuous_apply j.1
  exact (isClopen_discrete S).preimage hcont

private lemma isSetRing_wallCylRing (V : Type u) : IsSetRing (wallCylRing V) := by
  classical
  refine ⟨empty_mem_wallCylRing V, ?_, ?_⟩
  · rintro U₁ U₂ ⟨J₁, S₁, hF₁, hT₁, rfl⟩ ⟨J₂, S₂, hF₂, hT₂, rfl⟩
    let r₁ : (↥(J₁ ∪ J₂) → Bool) → (↥J₁ → Bool) :=
      Finset.restrict₂ (π := fun _ : V ↦ Bool) Finset.subset_union_left
    let r₂ : (↥(J₁ ∪ J₂) → Bool) → (↥J₂ → Bool) :=
      Finset.restrict₂ (π := fun _ : V ↦ Bool) Finset.subset_union_right
    refine ⟨J₁ ∪ J₂, (r₁ ⁻¹' S₁) ∪ (r₂ ⁻¹' S₂),
      fun h ↦ h.elim hF₁ hF₂, fun h ↦ h.elim hT₁ hT₂, ?_⟩
    rw [union_cylinder]
  · rintro U₁ U₂ ⟨J₁, S₁, hF₁, hT₁, rfl⟩ ⟨J₂, S₂, hF₂, hT₂, rfl⟩
    let r₁ : (↥(J₁ ∪ J₂) → Bool) → (↥J₁ → Bool) :=
      Finset.restrict₂ (π := fun _ : V ↦ Bool) Finset.subset_union_left
    let r₂ : (↥(J₁ ∪ J₂) → Bool) → (↥J₂ → Bool) :=
      Finset.restrict₂ (π := fun _ : V ↦ Bool) Finset.subset_union_right
    refine ⟨J₁ ∪ J₂, (r₁ ⁻¹' S₁) \ (r₂ ⁻¹' S₂),
      fun h ↦ hF₁ h.1, fun h ↦ hT₁ h.1, ?_⟩
    ext ξ
    simp only [Set.mem_sdiff, mem_cylinder, Set.mem_preimage, r₁, r₂]
    rfl

private lemma symmDiff_mem_wallCylRing {V : Type u} (u v : V) :
    symmDiff {ξ : V → Bool | ξ u = true} {ξ : V → Bool | ξ v = true} ∈ wallCylRing V := by
  classical
  by_cases huv : u = v
  · subst huv; simp only [symmDiff_self, Set.bot_eq_empty]; exact empty_mem_wallCylRing V
  · refine ⟨{u, v}, {η : ({u, v} : Finset V) → Bool |
        η ⟨u, Finset.mem_insert_self u {v}⟩ ≠
          η ⟨v, Finset.mem_insert_of_mem (Finset.mem_singleton_self v)⟩},
      by simp, by simp, ?_⟩
    ext ξ
    simp only [mem_cylinder, Set.mem_ofPred_eq, Finset.restrict_def, Set.mem_symmDiff]
    cases ξ u <;> cases ξ v <;> simp

private lemma exists_finset_wallMeasure_cluster {V : Type u} (G : SimpleGraph V)
    (P : Measure (G.edgeSet → Bool)) [IsProbabilityMeasure P] (F : Finset V) :
    ∃ ν : Measure (V → Bool),
      (∀ (J : Finset V) (S : Set (J → Bool)),
        (fun _ : J ↦ false) ∉ S → ν (cylinder J S) ≤ (J.card : ℝ≥0∞)) ∧
      (∀ u ∈ F, ∀ v ∈ F,
        ν (symmDiff {ξ : V → Bool | ξ u = true} {ξ : V → Bool | ξ v = true}) =
          ENNReal.ofReal (2 * (1 - twoPointFun G P u v))) := by
  classical
  obtain ⟨A, hAm, hAP, hArefl, hAsymm, hAtrans⟩ := exists_finset_open_hull_equiv G P F
  let n : ℕ := Fintype.card F
  obtain ⟨e⟩ := Fintype.truncEquivFin F
  let ψ : Fin n → (G.edgeSet → Bool) → (V → Bool) := fun i ω v ↦
    if hv : v ∈ F then
      decide ((∀ j : Fin n, j < i → ω ∉ A (e.symm i) (e.symm j)) ∧
        ω ∈ A (e.symm i) ⟨v, hv⟩)
    else false
  have hψm : ∀ i : Fin n, Measurable (ψ i) := fun i ↦ by
    refine measurable_pi_iff.mpr fun v ↦ ?_
    by_cases hv : v ∈ F
    · have hS : MeasurableSet
          ((⋂ j ∈ {j : Fin n | j < i}, (A (e.symm i) (e.symm j))ᶜ) ∩
            A (e.symm i) ⟨v, hv⟩) :=
        (MeasurableSet.biInter (Set.to_countable _) fun j _ ↦ (hAm _ _).compl).inter (hAm _ _)
      have heq : (fun ω ↦ ψ i ω v) = fun ω ↦
          if ω ∈ (⋂ j ∈ {j : Fin n | j < i}, (A (e.symm i) (e.symm j))ᶜ) ∩
              A (e.symm i) ⟨v, hv⟩
          then true else false := by
        ext ω; simp [ψ, hv]
      rw [heq]
      exact Measurable.ite hS measurable_const measurable_const
    · have heq : (fun ω ↦ ψ i ω v) = fun _ ↦ false := by ext ω; simp [ψ, hv]
      rw [heq]
      exact measurable_const
  let ν : Measure (V → Bool) := Measure.sum fun i : Fin n ↦ P.map (ψ i)
  have hψ_inj : ∀ (ω : G.edgeSet → Bool) (v : V) (i₁ i₂ : Fin n),
      ψ i₁ ω v = true → ψ i₂ ω v = true → i₁ = i₂ := by
    intro ω v i₁ i₂ h₁ h₂
    by_cases hv : v ∈ F
    · simp only [ψ, hv, ↓reduceDIte, decide_eq_true_eq] at h₁ h₂
      rcases lt_trichotomy i₁ i₂ with hlt | rfl | hgt
      · exfalso
        exact h₂.1 i₁ hlt (hAtrans _ _ _ ω h₂.2 (hAsymm _ _ ω h₁.2))
      · rfl
      · exfalso
        exact h₁.1 i₂ hgt (hAtrans _ _ _ ω h₁.2 (hAsymm _ _ ω h₂.2))
    · simp [ψ, hv] at h₁
  have hψ_exists : ∀ (ω : G.edgeSet → Bool) {v : V}, v ∈ F →
      ∃ i : Fin n, ψ i ω v = true := by
    intro ω v hv
    let S_j : Finset (Fin n) := Finset.univ.filter fun j : Fin n ↦ ω ∈ A (e.symm j) ⟨v, hv⟩
    have hS_ne : S_j.Nonempty := ⟨e ⟨v, hv⟩, Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, by simpa using hArefl ⟨v, hv⟩ ω⟩⟩
    let i₀ : Fin n := S_j.min' hS_ne
    refine ⟨i₀, ?_⟩
    simp only [ψ, hv, ↓reduceDIte, decide_eq_true_eq]
    refine ⟨fun j hji hAj ↦ ?_, (Finset.mem_filter.mp (Finset.min'_mem S_j hS_ne)).2⟩
    have hj_mem : j ∈ S_j := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      hAtrans (e.symm j) (e.symm i₀) ⟨v, hv⟩ ω (hAsymm _ _ ω hAj)
        (Finset.mem_filter.mp (Finset.min'_mem S_j hS_ne)).2⟩
    exact (Finset.min'_le S_j j hj_mem).not_gt hji
  have hcyl_meas : ∀ (J : Finset V) (S : Set (J → Bool)), MeasurableSet (cylinder J S) :=
    fun J _ ↦ MeasurableSet.cylinder (α := fun _ : V ↦ Bool) J .of_discrete
  refine ⟨ν, ?_, ?_⟩
  · intro J S hFS
    have hν_sum : ν (cylinder J S) = ∑ i : Fin n, P (ψ i ⁻¹' cylinder J S) := by
      rw [Measure.sum_apply _ (hcyl_meas J S), tsum_fintype]
      exact Finset.sum_congr rfl fun i _ ↦ Measure.map_apply (hψm i) (hcyl_meas J S)
    rw [hν_sum]
    have hlint : ∑ i : Fin n, P (ψ i ⁻¹' cylinder J S) =
        ∫⁻ ω, ∑ i : Fin n, (ψ i ⁻¹' cylinder J S).indicator 1 ω ∂P := by
      have hts : ∫⁻ ω, ∑ i : Fin n, (ψ i ⁻¹' cylinder J S).indicator
            (1 : (G.edgeSet → Bool) → ℝ≥0∞) ω ∂P =
          ∑ i : Fin n, ∫⁻ ω, (ψ i ⁻¹' cylinder J S).indicator 1 ω ∂P := by
        rw [← tsum_fintype (L := SummationFilter.unconditional _)]
        simp_rw [← tsum_fintype (L := SummationFilter.unconditional _)]
        exact lintegral_tsum fun i ↦
          (measurable_one.indicator ((hψm i) (hcyl_meas J S))).aemeasurable
      rw [hts]
      exact Finset.sum_congr rfl fun i _ ↦ (lintegral_indicator_one ((hψm i) (hcyl_meas J S))).symm
    rw [hlint]
    have hcard_le : ∀ ω, (∑ i : Fin n, (ψ i ⁻¹' cylinder J S).indicator
        (1 : (G.edgeSet → Bool) → ℝ≥0∞) ω) ≤ (J.card : ℝ≥0∞) := fun ω ↦ by
      let T : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ ψ i ω ∈ cylinder J S
      have hT_le : T.card ≤ J.card := by
        have hinj : ∀ i : T, ∃ j : J, ψ i.1 ω j.1 = true := fun i ↦ by
          have hmem := (Finset.mem_filter.mp i.2).2
          rw [mem_cylinder] at hmem
          by_contra hno
          push Not at hno
          have hfalse : J.restrict (ψ i.1 ω) = fun _ : J ↦ false := by
            ext ⟨j, hj⟩; exact Bool.eq_false_iff.mpr (hno ⟨j, hj⟩)
          rw [hfalse] at hmem
          exact hFS hmem
        choose f hf using hinj
        have hf_inj : Function.Injective f := fun i₁ i₂ heq ↦
          Subtype.ext (hψ_inj ω (f i₁).1 i₁.1 i₂.1 (hf i₁) (heq ▸ hf i₂))
        simpa only [Fintype.card_coe] using Fintype.card_le_of_injective f hf_inj
      calc ∑ i : Fin n, (ψ i ⁻¹' cylinder J S).indicator (1 : (G.edgeSet → Bool) → ℝ≥0∞) ω
          = (T.card : ℝ≥0∞) := by
            simp only [Set.indicator_apply, Set.mem_preimage, Pi.one_apply, T]
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
        _ ≤ (J.card : ℝ≥0∞) := Nat.cast_le.mpr hT_le
    calc ∫⁻ ω, ∑ i : Fin n, (ψ i ⁻¹' cylinder J S).indicator 1 ω ∂P
        ≤ ∫⁻ _ : G.edgeSet → Bool, (J.card : ℝ≥0∞) ∂P := lintegral_mono hcard_le
      _ = (J.card : ℝ≥0∞) := by rw [lintegral_const, measure_univ, mul_one]
  · intro u hu v hv
    let U : Set (V → Bool) := symmDiff {ξ : V → Bool | ξ u = true} {ξ : V → Bool | ξ v = true}
    have hUm : MeasurableSet U :=
      ((measurableSet_singleton true).preimage (measurable_pi_apply u)).symmDiff
        ((measurableSet_singleton true).preimage (measurable_pi_apply v))
    have hν_sum : ν U = ∑ i : Fin n, P (ψ i ⁻¹' U) := by
      rw [Measure.sum_apply _ hUm, tsum_fintype]
      exact Finset.sum_congr rfl fun i _ ↦ Measure.map_apply (hψm i) hUm
    have hsplit : ∀ i : Fin n,
        ψ i ⁻¹' U = {ω | ψ i ω u = true ∧ ψ i ω v = false} ∪
          {ω | ψ i ω u = false ∧ ψ i ω v = true} := fun i ↦ by
      ext ω; simp only [U, Set.mem_preimage, Set.mem_symmDiff, Set.mem_ofPred_eq, Set.mem_union]
      cases ψ i ω u <;> cases ψ i ω v <;> simp
    have hdisj_lr : ∀ i : Fin n,
        Disjoint {ω : G.edgeSet → Bool | ψ i ω u = true ∧ ψ i ω v = false}
          {ω : G.edgeSet → Bool | ψ i ω u = false ∧ ψ i ω v = true} := fun i ↦
      Set.disjoint_left.mpr fun ω h₁ h₂ ↦ Bool.false_ne_true (h₂.1.symm.trans h₁.1)
    have hmeas_tf : ∀ (x y : V) (i : Fin n),
        MeasurableSet {ω : G.edgeSet → Bool | ψ i ω x = true ∧ ψ i ω y = false} :=
      fun x y i ↦
        ((measurableSet_singleton true).preimage ((measurable_pi_apply x).comp (hψm i))).inter
          ((measurableSet_singleton false).preimage ((measurable_pi_apply y).comp (hψm i)))
    have hUnion_tf : ∀ {x y : V} (hx : x ∈ F) (hy : y ∈ F),
        (⋃ i : Fin n, {ω : G.edgeSet → Bool | ψ i ω x = true ∧ ψ i ω y = false}) =
          (A ⟨x, hx⟩ ⟨y, hy⟩)ᶜ := by
      intro x y hx hy
      ext ω; simp only [Set.mem_iUnion, Set.mem_ofPred_eq, Set.mem_compl_iff]
      constructor
      · rintro ⟨i, hix, hiy⟩ hA
        have hix' : (∀ j < i, ω ∉ A (e.symm i) (e.symm j)) ∧ ω ∈ A (e.symm i) ⟨x, hx⟩ := by
          simpa only [ψ, hx, ↓reduceDIte, decide_eq_true_eq] using hix
        have hiy' : ψ i ω y = false := hiy
        simp only [ψ, hy, ↓reduceDIte, decide_eq_false_iff_not] at hiy'
        exact hiy' ⟨hix'.1, hAtrans _ _ _ ω hix'.2 hA⟩
      · intro hnA
        obtain ⟨i, hix⟩ := hψ_exists ω hx
        refine ⟨i, hix, ?_⟩
        by_contra hiy
        have hiy_t : ψ i ω y = true := Bool.eq_true_of_not_eq_false hiy
        have hix' : (∀ j < i, ω ∉ A (e.symm i) (e.symm j)) ∧ ω ∈ A (e.symm i) ⟨x, hx⟩ := by
          simpa only [ψ, hx, ↓reduceDIte, decide_eq_true_eq] using hix
        have hiy' : (∀ j < i, ω ∉ A (e.symm i) (e.symm j)) ∧ ω ∈ A (e.symm i) ⟨y, hy⟩ := by
          simpa only [ψ, hy, ↓reduceDIte, decide_eq_true_eq] using hiy_t
        exact hnA (hAtrans _ _ _ ω (hAsymm _ _ ω hix'.2) hiy'.2)
    have hdisj_i : ∀ (x y : V),
        Pairwise (fun i₁ i₂ : Fin n ↦
          Disjoint {ω : G.edgeSet → Bool | ψ i₁ ω x = true ∧ ψ i₁ ω y = false}
            {ω : G.edgeSet → Bool | ψ i₂ ω x = true ∧ ψ i₂ ω y = false}) :=
      fun x y i₁ i₂ hne ↦ Set.disjoint_left.mpr fun ω h₁ h₂ ↦
        hne (hψ_inj ω x i₁ i₂ h₁.1 h₂.1)
    have hsum_tf : ∀ {x y : V} (hx : x ∈ F) (hy : y ∈ F),
        (∑ i : Fin n, P {ω : G.edgeSet → Bool | ψ i ω x = true ∧ ψ i ω y = false}) =
          P (A ⟨x, hx⟩ ⟨y, hy⟩)ᶜ := by
      intro x y hx hy
      rw [← tsum_fintype (L := SummationFilter.unconditional _),
        ← measure_iUnion (hdisj_i x y) (fun i ↦ hmeas_tf x y i), hUnion_tf hx hy]
    have hν_eq : ν U = P (A ⟨u, hu⟩ ⟨v, hv⟩)ᶜ + P (A ⟨v, hv⟩ ⟨u, hu⟩)ᶜ := by
      rw [hν_sum]
      have hterm : ∀ i : Fin n, P (ψ i ⁻¹' U) =
          P {ω | ψ i ω u = true ∧ ψ i ω v = false} +
          P {ω | ψ i ω v = true ∧ ψ i ω u = false} := fun i ↦ by
        have hswap : {ω : G.edgeSet → Bool | ψ i ω u = false ∧ ψ i ω v = true} =
            {ω | ψ i ω v = true ∧ ψ i ω u = false} := by
          ext ω; exact and_comm
        rw [hsplit i, hswap, measure_union (by rw [← hswap]; exact hdisj_lr i) (hmeas_tf v u i)]
      simp_rw [hterm, Finset.sum_add_distrib, hsum_tf hu hv, hsum_tf hv hu]
    have hAc_val : ∀ x y : F,
        P (A x y)ᶜ = ENNReal.ofReal (1 - P.real (G.bondConnEvent x.1 y.1)) := fun x y ↦ by
      rw [measure_compl (hAm x y) (measure_ne_top P _), measure_univ, hAP x y]
      have h1 : (1 : ℝ≥0∞) = ENNReal.ofReal 1 := ENNReal.ofReal_one.symm
      have h2 : P (G.bondConnEvent x.1 y.1) = ENNReal.ofReal (P.real (G.bondConnEvent x.1 y.1)) :=
        (ENNReal.ofReal_toReal (measure_ne_top P _)).symm
      rw [h1, h2, ← ENNReal.ofReal_sub 1 measureReal_nonneg]
    rw [hν_eq, hAc_val ⟨u, hu⟩ ⟨v, hv⟩, hAc_val ⟨v, hv⟩ ⟨u, hu⟩,
      twoPointFun_def, bondConnEvent_comm,
      ← ENNReal.ofReal_add (sub_nonneg.mpr measureReal_le_one) (sub_nonneg.mpr measureReal_le_one)]
    congr 1; ring

/-- For any general bond percolation $P$ on an arbitrary graph $G$, the disconnection kernel
$1 - \tau(u, v)$ is measure definite. -/
theorem lemma_TPF_MD {V : Type u} (G : SimpleGraph V)
    (P : Measure (G.edgeSet → Bool)) [IsProbabilityMeasure P] :
    IsMeasureDefiniteKernel (fun u v : V ↦ 1 - twoPointFun G P u v) := by
  classical
  rcases isEmpty_or_nonempty V with hV | ⟨⟨v₀⟩⟩
  · have h0 : (fun u v : V ↦ 1 - twoPointFun G P u v) = (0 : V → V → ℝ) := by
      ext x; exact isEmptyElim x
    exact h0 ▸ IsMeasureDefiniteKernel.zero
  · choose ν hν_bd hν_symm using fun F : Finset V ↦ exists_finset_wallMeasure_cluster G P F
    obtain ⟨𝒰, h𝒰⟩ := Ultrafilter.exists_le (Filter.atTop : Filter (Finset V))
    let wallBound (U : Set (V → Bool)) : ℕ :=
      if hU : U ∈ wallCylRing V then hU.choose.card else 0
    have hν_enn_le : ∀ (U : Set (V → Bool)) (F : Finset V),
        U ∈ wallCylRing V → ν F U ≤ (wallBound U : ℝ≥0∞) := by
      intro U F hU
      have hbd := hν_bd F hU.choose hU.choose_spec.choose hU.choose_spec.choose_spec.1
      rw [← hU.choose_spec.choose_spec.2.2] at hbd
      have hwb : wallBound U = hU.choose.card := by simp [wallBound, hU]
      rwa [hwb]
    have hν_real_bd : ∀ (U : Set (V → Bool)) (F : Finset V),
        U ∈ wallCylRing V → (ν F U).toReal ∈ Set.Icc (0 : ℝ) (wallBound U : ℝ) :=
      fun U F hU ↦ ⟨ENNReal.toReal_nonneg,
        (ENNReal.toReal_mono (ENNReal.natCast_ne_top _) (hν_enn_le U F hU)).trans_eq
          (ENNReal.toReal_natCast _)⟩
    let mFun (U : Set (V → Bool)) : ℝ≥0∞ :=
      if U ∈ wallCylRing V then ENNReal.ofReal (𝒰.limUnder fun F ↦ (ν F U).toReal) else 0
    have hm_tendsto : ∀ {U : Set (V → Bool)}, U ∈ wallCylRing V →
        Tendsto (fun F ↦ (ν F U).toReal) 𝒰 (𝓝 (𝒰.limUnder fun F ↦ (ν F U).toReal)) := by
      intro U hU
      let 𝒱 : Ultrafilter ℝ := 𝒰.map fun F ↦ (ν F U).toReal
      obtain ⟨x, _, hx⟩ :=
        (isCompact_Icc (a := (0 : ℝ)) (b := (wallBound U : ℝ))).ultrafilter_le_nhds 𝒱 (by
          rw [Filter.le_principal_iff]
          change (fun F ↦ (ν F U).toReal) ⁻¹' Set.Icc 0 (wallBound U : ℝ) ∈ 𝒰
          exact Filter.Eventually.of_forall fun F ↦ hν_real_bd U F hU)
      have hx' : Tendsto (fun F ↦ (ν F U).toReal) 𝒰 (𝓝 x) := hx
      exact hx'.limUnder_eq ▸ hx'
    have hm_ofReal : ∀ {U : Set (V → Bool)}, U ∈ wallCylRing V →
        0 ≤ 𝒰.limUnder fun F ↦ (ν F U).toReal := fun {U} hU ↦
      ge_of_tendsto (hm_tendsto hU) (Eventually.of_forall fun _ ↦ ENNReal.toReal_nonneg)
    have hm_empty : mFun ∅ = 0 := by
      have hem := empty_mem_wallCylRing V
      simp only [mFun, hem, ↓reduceIte, ENNReal.ofReal_eq_zero]
      have h0 : (fun F : Finset V ↦ (ν F ∅).toReal) = 0 := by ext F; simp
      rw [h0]
      exact (tendsto_const_nhds (x := (0 : ℝ))).limUnder_eq.le
    have hm_add : ∀ {s t : Set (V → Bool)},
        s ∈ wallCylRing V → t ∈ wallCylRing V → Disjoint s t →
          mFun (s ∪ t) = mFun s + mFun t := by
      intro s t hs ht hdisj
      have hst : s ∪ t ∈ wallCylRing V := (isSetRing_wallCylRing V).union_mem hs ht
      have htm : MeasurableSet t := by
        obtain ⟨J, S, _, _, rfl⟩ := ht
        exact MeasurableSet.cylinder (α := fun _ : V ↦ Bool) J .of_discrete
      have heq_fn : (fun F ↦ (ν F (s ∪ t)).toReal) =
          fun F ↦ (ν F s).toReal + (ν F t).toReal := by
        ext F
        rw [measure_union hdisj htm]
        exact ENNReal.toReal_add ((hν_enn_le s F hs).trans_lt (ENNReal.natCast_lt_top _)).ne
          ((hν_enn_le t F ht).trans_lt (ENNReal.natCast_lt_top _)).ne
      have hlim_sum : Tendsto (fun F ↦ (ν F (s ∪ t)).toReal) 𝒰
          (𝓝 ((𝒰.limUnder fun F ↦ (ν F s).toReal) +
              (𝒰.limUnder fun F ↦ (ν F t).toReal))) := by
        rw [heq_fn]
        exact (hm_tendsto hs).add (hm_tendsto ht)
      have heq_lim := tendsto_nhds_unique (hm_tendsto hst) hlim_sum
      simp only [mFun, hst, hs, ht, ↓reduceIte, heq_lim]
      exact ENNReal.ofReal_add (hm_ofReal hs) (hm_ofReal ht)
    let m : AddContent ℝ≥0∞ (wallCylRing V) :=
      (isSetRing_wallCylRing V).addContent_of_union mFun hm_empty hm_add
    have hm_sigma : m.IsSigmaSubadditive := by
      intro f hf hfU
      have hcomp_u : IsCompact (⋃ i, f i) := (isClopen_mem_wallCylRing hfU).isClosed.isCompact
      have hopen_f : ∀ i, IsOpen (f i) := fun i ↦ (isClopen_mem_wallCylRing (hf i)).isOpen
      obtain ⟨s, hs⟩ := hcomp_u.elim_finite_subcover f hopen_f Set.Subset.rfl
      have hcov : ⋃ i, f i = ⋃ i ∈ s, f i :=
        le_antisymm hs (Set.iUnion₂_subset fun i _ ↦ Set.subset_iUnion f i)
      calc m (⋃ i, f i) = m (⋃ i ∈ s, f i) := by rw [hcov]
        _ ≤ ∑ i ∈ s, m (f i) := addContent_biUnion_le (isSetRing_wallCylRing V) fun i _ ↦ hf i
        _ ≤ ∑' i, m (f i) := sum_le_tsum s
    let _ : MeasurableSpace (V → Bool) := MeasurableSpace.generateFrom (wallCylRing V)
    let μ : Measure (V → Bool) :=
      (1 / 2 : ℝ≥0∞) • m.measure (isSetRing_wallCylRing V).isSetSemiring le_rfl hm_sigma
    let S (u : V) : Set (V → Bool) :=
      symmDiff {ξ : V → Bool | ξ u = true} {ξ : V → Bool | ξ v₀ = true}
    have hSm : ∀ u : V, MeasurableSet (S u) := fun u ↦
      MeasurableSpace.measurableSet_generateFrom (symmDiff_mem_wallCylRing u v₀)
    refine IsMeasureDefiniteKernel.of_measure μ S hSm
      (fun u v ↦ sub_nonneg.mpr (twoPointFun_le_one G P u v))
      fun u v ↦ ?_
    have hsymm_eq : symmDiff (S u) (S v) =
        symmDiff {ξ : V → Bool | ξ u = true} {ξ : V → Bool | ξ v = true} := by
      dsimp only [S]
      ext ξ
      simp only [Set.mem_symmDiff]
      by_cases h1 : ξ u = true <;> by_cases h2 : ξ v = true <;> by_cases h0 : ξ v₀ = true <;>
        simp [h1, h2, h0]
    have hcyl_mem : symmDiff {ξ : V → Bool | ξ u = true} {ξ : V → Bool | ξ v = true} ∈
        wallCylRing V := symmDiff_mem_wallCylRing u v
    rw [hsymm_eq]
    simp only [μ, smul_apply, smul_eq_mul]
    rw [AddContent.measure_eq m (isSetRing_wallCylRing V).isSetSemiring rfl hm_sigma hcyl_mem]
    have hU_ev : ∀ᶠ F in (𝒰 : Filter (Finset V)), (ν F (symmDiff {ξ : V → Bool | ξ u = true}
        {ξ : V → Bool | ξ v = true})).toReal =
        2 * (1 - twoPointFun G P u v) := by
      have hev : ∀ᶠ F : Finset V in Filter.atTop, u ∈ F ∧ v ∈ F :=
        Filter.eventually_atTop.mpr ⟨{u, v}, fun F hF ↦ ⟨hF (Finset.mem_insert_self u {v}),
          hF (Finset.mem_insert_of_mem (Finset.mem_singleton_self v))⟩⟩
      exact (Filter.Eventually.filter_mono h𝒰 hev).mono fun F ⟨huF, hvF⟩ ↦ by
        rw [hν_symm F u huF v hvF,
          ENNReal.toReal_ofReal (mul_nonneg zero_le_two
            (sub_nonneg.mpr (twoPointFun_le_one G P u v)))]
    have hlim_val : ((𝒰 : Filter (Finset V)).limUnder fun F ↦
        (ν F (symmDiff {ξ : V → Bool | ξ u = true} {ξ : V → Bool | ξ v = true})).toReal) =
        2 * (1 - twoPointFun G P u v) :=
      ((tendsto_const_nhds (x := 2 * (1 - twoPointFun G P u v))).congr'
        (hU_ev.mono fun _ h ↦ h.symm)).limUnder_eq
    change ENNReal.ofReal (1 - twoPointFun G P u v) =
      (1 / 2 : ℝ≥0∞) * mFun (symmDiff {ξ : V → Bool | ξ u = true} {ξ : V → Bool | ξ v = true})
    simp only [mFun, hcyl_mem, ↓reduceIte, hlim_val]
    have h2 : (1 / 2 : ℝ≥0∞) = ENNReal.ofReal (1 / 2) := by
      rw [ENNReal.ofReal_div_of_pos zero_lt_two]; simp
    rw [h2, ← ENNReal.ofReal_mul (by norm_num)]
    congr 1; ring

/-- Complement-event form of `lemma_TPF_MD`: $(u, v) \mapsto 1 - P.real(\{u \leftrightarrow v\})$
(which equals $P(\{u \not\leftrightarrow v\})$ when `G.bondConnEvent u v` is measurable) is a
measure definite kernel for every general bond percolation $P$ on an arbitrary graph $G$. -/
theorem lemma_TPF_MD_compl {V : Type u} (G : SimpleGraph V)
    (P : Measure (G.edgeSet → Bool)) [IsProbabilityMeasure P] :
    IsMeasureDefiniteKernel (fun u v : V ↦ 1 - P.real (G.bondConnEvent u v)) := by
  have heq : (fun u v : V ↦ 1 - P.real (G.bondConnEvent u v)) =
      fun u v : V ↦ 1 - twoPointFun G P u v := by
    ext u v; rw [twoPointFun_def]
  exact heq ▸ lemma_TPF_MD G P

end PercolationTwoPoint

end Papers.arxiv_2406_04222
