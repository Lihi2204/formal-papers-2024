module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christopher Cebra, Alexander Strang, "The
   Almost Sure Evolution of Hierarchy Among Similar Competitors", arXiv:2402.06005 (v1),
   https://arxiv.org/abs/2402.06005. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_06005.Defs

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Moments.Variance
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Continuous Helmholtz–Hodge Decomposition and Lemma 1

This module establishes the continuous Helmholtz–Hodge decomposition (HHD) of skew-symmetric
performance functions (with slice conditional-expectation helpers
`hhdCyclicResidual_integral_right_of_integrable` and
`hhdCyclicResidual_integral_left_of_integrable`), Lemma 1 (`lemma1_hhd_rho_epsilon`,
`lemma1_quadratic_centered`), the 1D quadratic transitivity theorem
(`quad_1d_perfectly_transitive`), and the source erratum counterexamples
(`lemma1_linear_rating_counterexample`, `strong_transitivity_order_counterexample`) from Cebra and
Strang (`arXiv:2402.06005v1`, `main.tex:152-194, 1347, 1397`), together with shared `Measure.pi` /
`L²` helpers (`memLp_uncurry_of_bound`) reused downstream.
-/

public section

namespace Papers.arxiv_2402_06005

open Filter MeasureTheory ProbabilityTheory SimpleGraph Topology
open scoped BigOperators InnerProductSpace Matrix Matrix.Norms.Frobenius NNReal ENNReal

section MeasureHelpers

private lemma measurePreserving_precomp_emb {V : Type*} [Fintype V] {k : ℕ}
    {Ω : Type*} [MeasurableSpace Ω] (π : Measure Ω) [IsProbabilityMeasure π] (ι : Fin k ↪ V) :
    MeasurePreserving (fun (X : V → Ω) (i : Fin k) ↦ X (ι i))
      (Measure.pi fun _ : V ↦ π) (Measure.pi fun _ : Fin k ↦ π) := by
  classical
  have hmeas : Measurable (fun (X : V → Ω) (i : Fin k) ↦ X (ι i)) :=
    measurable_pi_iff.mpr fun i ↦ measurable_pi_apply (ι i)
  refine ⟨hmeas, (Measure.pi_eq fun s hs ↦ ?_).symm⟩
  rw [Measure.map_apply hmeas (.univ_pi hs)]
  let t : V → Set Ω := fun v ↦ ⋂ (i : Fin k) (_ : ι i = v), s i
  have hpre : (fun (X : V → Ω) (i : Fin k) ↦ X (ι i)) ⁻¹' (Set.univ.pi s) = Set.univ.pi t := by
    ext X; simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_const, Set.mem_iInter, t]
    exact ⟨fun h _ i hi ↦ hi ▸ h i, fun h i ↦ h (ι i) i rfl⟩
  rw [hpre, Measure.pi_pi, ← Finset.prod_sdiff (Finset.subset_univ (Finset.univ.image ι)),
    Finset.prod_image (fun a _ b _ hab ↦ ι.injective hab), Finset.prod_eq_one fun v hv ↦ by
      simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_image, true_and, not_exists] at hv
      rw [show t v = Set.univ from by ext x; simp [t, hv], measure_univ], one_mul]
  exact Finset.prod_congr rfl fun i _ ↦ by
    rw [show t (ι i) = s i from by
      ext x; simp only [t, Set.mem_iInter]
      exact ⟨fun h ↦ h i rfl, fun hx j hj ↦ (ι.injective hj).symm ▸ hx⟩]

lemma measurePreserving_pair_of_ne {V : Type*} [Fintype V] {Ω : Type*} [MeasurableSpace Ω]
    (π : Measure Ω) [IsProbabilityMeasure π] {u v : V} (huv : u ≠ v) :
    MeasurePreserving (fun X : V → Ω ↦ (X u, X v)) (Measure.pi fun _ : V ↦ π) (π.prod π) := by
  convert (measurePreserving_finTwoArrow π).comp (measurePreserving_precomp_emb π
    ⟨![u, v], fun i j h ↦ by fin_cases i <;> fin_cases j <;> simp_all⟩) using 1
  funext X; rfl

lemma measurePreserving_triple_of_ne {V : Type*} [Fintype V] {Ω : Type*} [MeasurableSpace Ω]
    (π : Measure Ω) [IsProbabilityMeasure π] {u v w : V} (huv : u ≠ v) (huw : u ≠ w)
    (hvw : v ≠ w) : MeasurePreserving (fun X : V → Ω ↦ ![X u, X v, X w])
      (Measure.pi fun _ : V ↦ π) (Measure.pi fun _ : Fin 3 ↦ π) := by
  have hmp := measurePreserving_precomp_emb π
    ⟨![u, v, w], fun i j h ↦ by fin_cases i <;> fin_cases j <;> simp_all [Ne.symm]⟩
  convert hmp using 1; ext X i; fin_cases i <;> rfl

private lemma integral_measurePreserving {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} {φ : α → β} (hφ : MeasurePreserving φ μ ν)
    {g : β → ℝ} (hg : AEStronglyMeasurable g ν) : ∫ a, g (φ a) ∂μ = ∫ b, g b ∂ν := by
  rw [← hφ.map_eq] at hg ⊢; exact (integral_map hφ.measurable.aemeasurable hg).symm

lemma integral_finTwo_eq_prod {Ω : Type*} [MeasurableSpace Ω] (π : Measure Ω)
    [IsProbabilityMeasure π] (k : Ω → Ω → ℝ) :
    ∫ p : Fin 2 → Ω, k (p 0) (p 1) ∂(Measure.pi fun _ : Fin 2 ↦ π) =
      ∫ z : Ω × Ω, k z.1 z.2 ∂(π.prod π) :=
  (measurePreserving_finTwoArrow π).integral_comp' (fun z : Ω × Ω ↦ k z.1 z.2)

lemma integral_finTwo_eq_iter {Ω : Type*} [MeasurableSpace Ω] (π : Measure Ω)
    [IsProbabilityMeasure π] (k : Ω → Ω → ℝ)
    (hk : Integrable (fun z : Ω × Ω ↦ k z.1 z.2) (π.prod π)) :
    ∫ p : Fin 2 → Ω, k (p 0) (p 1) ∂(Measure.pi fun _ : Fin 2 ↦ π) = ∫ x, ∫ y, k x y ∂π ∂π :=
  (integral_finTwo_eq_prod π k).trans (integral_prod (Function.uncurry k) hk)

private lemma integral_finThree_eq_iter {Ω : Type*} [MeasurableSpace Ω] (π : Measure Ω)
    [IsProbabilityMeasure π] (g : Ω → Ω → Ω → ℝ)
    (hg : Integrable (fun z : Ω × (Fin 2 → Ω) ↦ g z.1 (z.2 0) (z.2 1))
      (π.prod (Measure.pi fun _ : Fin 2 ↦ π))) :
    ∫ p : Fin 3 → Ω, g (p 0) (p 1) (p 2) ∂(Measure.pi fun _ : Fin 3 ↦ π) =
      ∫ x, ∫ yw : Fin 2 → Ω, g x (yw 0) (yw 1) ∂(Measure.pi fun _ : Fin 2 ↦ π) ∂π := by
  have hmp := measurePreserving_piFinSuccAbove (fun _ : Fin 3 ↦ π) 0
  have h0 : (fun p : Fin 3 → Ω ↦ g (p 0) (p 1) (p 2)) =
      fun p ↦ g ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 ↦ Ω) 0 p).1)
        (((MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 ↦ Ω) 0 p).2) 0)
        (((MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 ↦ Ω) 0 p).2) 1) := rfl
  rw [h0, hmp.integral_comp' (fun z : Ω × (Fin 2 → Ω) ↦ g z.1 (z.2 0) (z.2 1))]
  exact integral_prod _ hg

lemma memLp_sub_prod {Ω : Type*} [MeasurableSpace Ω] (π : Measure Ω) [IsProbabilityMeasure π]
    {u : Ω → ℝ} (hu : MemLp u 2 π) : MemLp (fun z : Ω × Ω ↦ u z.1 - u z.2) 2 (π.prod π) :=
  (hu.comp_fst π).sub (hu.comp_snd π)

lemma memLp_uncurry_of_bound {Ω : Type*} [MeasurableSpace Ω] (π : Measure Ω)
    [IsProbabilityMeasure π] {f : Ω → Ω → ℝ} (hf_meas : Measurable (Function.uncurry f))
    (B : ℝ) (hB : ∀ x y, |f x y| ≤ B) : MemLp (Function.uncurry f) 2 (π.prod π) :=
  MemLp.of_bound hf_meas.stronglyMeasurable.aestronglyMeasurable B
    (Eventually.of_forall fun z ↦ by simpa [Function.uncurry, Real.norm_eq_abs] using hB z.1 z.2)

lemma integral_diff_sq_eq_two_variance {Ω : Type*} [MeasurableSpace Ω] {π : Measure Ω}
    [IsProbabilityMeasure π] {u : Ω → ℝ} (hu : MemLp u 2 π) :
    ∫ z : Ω × Ω, (u z.1 - u z.2) ^ 2 ∂(π.prod π) = 2 * variance u π := by
  have hu1 : Integrable (fun z : Ω × Ω ↦ u z.1 ^ 2) (π.prod π) := (hu.comp_fst π).integrable_sq
  have hu2 : Integrable (fun z : Ω × Ω ↦ u z.2 ^ 2) (π.prod π) := (hu.comp_snd π).integrable_sq
  have hu12 : Integrable (fun z : Ω × Ω ↦ 2 * (u z.1 * u z.2)) (π.prod π) :=
    ((hu.comp_fst π).integrable_mul (hu.comp_snd π)).const_mul 2
  have hsub : Integrable (fun z : Ω × Ω ↦ u z.1 ^ 2 - 2 * (u z.1 * u z.2)) (π.prod π) :=
    hu1.sub hu12
  rw [show (fun z : Ω × Ω ↦ (u z.1 - u z.2) ^ 2) =
      fun z ↦ (u z.1 ^ 2 - 2 * (u z.1 * u z.2)) + u z.2 ^ 2 from funext fun _ ↦ by ring,
    integral_add hsub hu2, integral_sub hu1 hu12, integral_const_mul, integral_prod_mul,
    integral_prod _ hu1, integral_prod_symm _ hu2]
  simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]
  rw [variance_eq_sub hu]; simp only [Pi.pow_apply]; ring

end MeasureHelpers

section Lemma1HHD

/-- The HHD marginal rating `r(x) = E_Y[f(x, Y)]` belongs to `L²(π)` when `f ∈ L²(π × π)`. -/
theorem hhdMarginalRating_memLp {Ω : Type*} [MeasurableSpace Ω] {π : Measure Ω}
    [IsProbabilityMeasure π] {f : Ω → Ω → ℝ}
    (hf_mem : MemLp (Function.uncurry f) 2 (π.prod π)) : MemLp (hhdMarginalRating π f) 2 π := by
  have hf_int := hf_mem.integrable one_le_two; have hf_sq := hf_mem.integrable_sq
  have hmeas : AEStronglyMeasurable (hhdMarginalRating π f) π := by
    rw [show hhdMarginalRating π f = fun x ↦ ∫ y, f x y ∂π from funext (hhdMarginalRating_def π f)]
    exact hf_mem.aestronglyMeasurable.integral_prod_right'
  refine (memLp_two_iff_integrable_sq hmeas).mpr
    (Integrable.mono' hf_sq.integral_prod_left (hmeas.pow 2) ?_)
  filter_upwards [hf_sq.prod_right_ae, hf_int.prod_right_ae] with x hsqx hintx
  have hmemx : MemLp (fun y ↦ f x y) 2 π :=
    (memLp_two_iff_integrable_sq hintx.aestronglyMeasurable).mpr hsqx
  have hvar := variance_nonneg (fun y ↦ f x y) π; rw [variance_eq_sub hmemx] at hvar
  change 0 ≤ (∫ y, f x y ^ 2 ∂π) - (∫ y, f x y ∂π) ^ 2 at hvar
  change |hhdMarginalRating π f x ^ 2| ≤ ∫ y, f x y ^ 2 ∂π
  rw [abs_of_nonneg (sq_nonneg _), hhdMarginalRating_def]; linarith

/-- For skew-symmetric `f ∈ L²(π × π)`, the HHD marginal rating has mean zero: `E[r(X)] = 0`. -/
theorem hhdMarginalRating_integral_eq_zero {Ω : Type*} [MeasurableSpace Ω] {π : Measure Ω}
    [IsProbabilityMeasure π] {f : Ω → Ω → ℝ} (hf_skew : IsSkewSymmetric f)
    (hf_mem : MemLp (Function.uncurry f) 2 (π.prod π)) :
    ∫ x, hhdMarginalRating π f x ∂π = 0 := by
  have hf_int := hf_mem.integrable one_le_two
  have h1 : ∫ x, hhdMarginalRating π f x ∂π = ∫ z : Ω × Ω, f z.1 z.2 ∂(π.prod π) := by
    simp_rw [hhdMarginalRating_def]; exact (integral_prod (Function.uncurry f) hf_int).symm
  have h2 : ∫ z : Ω × Ω, f z.1 z.2 ∂(π.prod π) = ∫ y, ∫ x, f x y ∂π ∂π :=
    integral_prod_symm (Function.uncurry f) hf_int
  have h3 : ∫ y, ∫ x, f x y ∂π ∂π = - ∫ y, hhdMarginalRating π f y ∂π := by
    rw [← integral_neg]; refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
    dsimp only; rw [show (fun x ↦ f x y) = fun x ↦ -f y x from funext fun x ↦
      hf_skew.neg_swap y x, integral_neg, hhdMarginalRating_def]
  linarith

/-- Skew-symmetry is preserved by the HHD cyclic residual `h(x, y) = f(x, y) - (r(x) - r(y))`. -/
theorem hhdCyclicResidual_isSkewSymmetric {Ω : Type*} [MeasurableSpace Ω] {π : Measure Ω}
    {f : Ω → Ω → ℝ} (hf_skew : IsSkewSymmetric f) : IsSkewSymmetric (hhdCyclicResidual π f) :=
  isSkewSymmetric_iff.mpr fun x y ↦ by simp only [hhdCyclicResidual_def, hf_skew.neg_swap x y]; ring

/-- The HHD cyclic residual belongs to `L²(π × π)` whenever `f ∈ L²(π × π)`. -/
theorem hhdCyclicResidual_memLp {Ω : Type*} [MeasurableSpace Ω] {π : Measure Ω}
    [IsProbabilityMeasure π] {f : Ω → Ω → ℝ}
    (hf_mem : MemLp (Function.uncurry f) 2 (π.prod π)) :
    MemLp (Function.uncurry (hhdCyclicResidual π f)) 2 (π.prod π) := by
  rw [show Function.uncurry (hhdCyclicResidual π f) = fun z : Ω × Ω ↦ Function.uncurry f z -
      (hhdMarginalRating π f z.1 - hhdMarginalRating π f z.2) from
    funext fun z ↦ hhdCyclicResidual_def π f z.1 z.2]
  exact hf_mem.sub (memLp_sub_prod π (hhdMarginalRating_memLp hf_mem))

/-- For every `x` whose row slice `y ↦ f x y` is `π`-integrable, the cyclic residual slice
`y ↦ hhdCyclicResidual π f x y` is `π`-integrable and satisfies `E_Y[h(x, Y)] = 0`. -/
theorem hhdCyclicResidual_integral_right_of_integrable {Ω : Type*} [MeasurableSpace Ω]
    {π : Measure Ω} [IsProbabilityMeasure π] {f : Ω → Ω → ℝ} (hf_skew : IsSkewSymmetric f)
    (hf_mem : MemLp (Function.uncurry f) 2 (π.prod π)) {x : Ω}
    (hfx : Integrable (fun y ↦ f x y) π) :
    Integrable (fun y ↦ hhdCyclicResidual π f x y) π ∧
      ∫ y, hhdCyclicResidual π f x y ∂π = 0 := by
  have hr_int := (hhdMarginalRating_memLp hf_mem).integrable one_le_two
  have hsub : Integrable (fun y ↦ hhdMarginalRating π f x - hhdMarginalRating π f y) π :=
    (integrable_const _).sub hr_int
  simp_rw [hhdCyclicResidual_def]
  refine ⟨hfx.sub hsub, ?_⟩
  rw [integral_sub hfx hsub, integral_sub (integrable_const _) hr_int, integral_const,
    probReal_univ, one_smul, hhdMarginalRating_integral_eq_zero hf_skew hf_mem,
    ← hhdMarginalRating_def]
  ring

/-- For every `y` whose column slice `x ↦ f x y` is `π`-integrable, the cyclic residual slice
`x ↦ hhdCyclicResidual π f x y` is `π`-integrable and satisfies `E_X[h(X, y)] = 0`. -/
theorem hhdCyclicResidual_integral_left_of_integrable {Ω : Type*} [MeasurableSpace Ω]
    {π : Measure Ω} [IsProbabilityMeasure π] {f : Ω → Ω → ℝ} (hf_skew : IsSkewSymmetric f)
    (hf_mem : MemLp (Function.uncurry f) 2 (π.prod π)) {y : Ω}
    (hfy : Integrable (fun x ↦ f x y) π) :
    Integrable (fun x ↦ hhdCyclicResidual π f x y) π ∧
      ∫ x, hhdCyclicResidual π f x y ∂π = 0 := by
  have hfy' : Integrable (fun x ↦ f y x) π := by
    rw [show (fun x ↦ f y x) = fun x ↦ -f x y from funext fun x ↦ hf_skew.neg_swap x y]
    exact hfy.neg
  obtain ⟨hint, heq⟩ := hhdCyclicResidual_integral_right_of_integrable hf_skew hf_mem hfy'
  rw [show (fun x ↦ hhdCyclicResidual π f x y) = fun x ↦ -hhdCyclicResidual π f y x from
    funext fun x ↦ (hhdCyclicResidual_isSkewSymmetric (π := π) hf_skew).neg_swap y x]
  exact ⟨hint.neg, by rw [integral_neg, heq, neg_zero]⟩

/-- The cyclic residual has zero conditional expectation along its second coordinate:
`E_Y[h(x, Y)] = 0` for `π`-almost every `x`. -/
theorem hhdCyclicResidual_integral_right {Ω : Type*} [MeasurableSpace Ω] {π : Measure Ω}
    [IsProbabilityMeasure π] {f : Ω → Ω → ℝ} (hf_skew : IsSkewSymmetric f)
    (hf_mem : MemLp (Function.uncurry f) 2 (π.prod π)) :
    ∀ᵐ x ∂π, ∫ y, hhdCyclicResidual π f x y ∂π = 0 :=
  ((hf_mem.integrable one_le_two).prod_right_ae).mono fun _ hx ↦
    (hhdCyclicResidual_integral_right_of_integrable hf_skew hf_mem hx).2

/-- The cyclic residual has zero conditional expectation along its first coordinate:
`E_X[h(X, y)] = 0` for `π`-almost every `y`. -/
theorem hhdCyclicResidual_integral_left {Ω : Type*} [MeasurableSpace Ω] {π : Measure Ω}
    [IsProbabilityMeasure π] {f : Ω → Ω → ℝ} (hf_skew : IsSkewSymmetric f)
    (hf_mem : MemLp (Function.uncurry f) 2 (π.prod π)) :
    ∀ᵐ y ∂π, ∫ x, hhdCyclicResidual π f x y ∂π = 0 :=
  ((hf_mem.integrable one_le_two).prod_left_ae).mono fun _ hy ↦
    (hhdCyclicResidual_integral_left_of_integrable hf_skew hf_mem hy).2

private lemma hhd_cross_integral_zero {Ω : Type*} [MeasurableSpace Ω] {π : Measure Ω}
    [IsProbabilityMeasure π] {f : Ω → Ω → ℝ} (hf_skew : IsSkewSymmetric f)
    (hf_mem : MemLp (Function.uncurry f) 2 (π.prod π)) :
    ∫ z : Ω × Ω, (hhdMarginalRating π f z.1 - hhdMarginalRating π f z.2) *
      hhdCyclicResidual π f z.1 z.2 ∂(π.prod π) = 0 := by
  have hr := hhdMarginalRating_memLp hf_mem; have hh := hhdCyclicResidual_memLp hf_mem
  have h1 : Integrable (fun z : Ω × Ω ↦ hhdMarginalRating π f z.1 *
      hhdCyclicResidual π f z.1 z.2) (π.prod π) := (hr.comp_fst π).integrable_mul hh
  have h2 : Integrable (fun z : Ω × Ω ↦ hhdMarginalRating π f z.2 *
      hhdCyclicResidual π f z.1 z.2) (π.prod π) := (hr.comp_snd π).integrable_mul hh
  rw [show (fun z : Ω × Ω ↦ (hhdMarginalRating π f z.1 - hhdMarginalRating π f z.2) *
      hhdCyclicResidual π f z.1 z.2) = fun z : Ω × Ω ↦ hhdMarginalRating π f z.1 *
        hhdCyclicResidual π f z.1 z.2 - hhdMarginalRating π f z.2 *
        hhdCyclicResidual π f z.1 z.2 from funext fun _ ↦ by ring, integral_sub h1 h2]
  have hi1 : ∫ z : Ω × Ω, hhdMarginalRating π f z.1 * hhdCyclicResidual π f z.1 z.2
      ∂(π.prod π) = 0 := by
    rw [integral_prod _ h1]
    refine integral_eq_zero_of_ae ((hhdCyclicResidual_integral_right hf_skew hf_mem).mono
      fun x hx ↦ ?_)
    simp only [Pi.zero_apply]
    rw [integral_const_mul, hx, mul_zero]
  have hi2 : ∫ z : Ω × Ω, hhdMarginalRating π f z.2 * hhdCyclicResidual π f z.1 z.2
      ∂(π.prod π) = 0 := by
    rw [integral_prod_symm _ h2]
    refine integral_eq_zero_of_ae ((hhdCyclicResidual_integral_left hf_skew hf_mem).mono
      fun y hy ↦ ?_)
    simp only [Pi.zero_apply]
    rw [integral_const_mul, hy, mul_zero]
  rw [hi1, hi2, sub_zero]

/-- Continuous HHD Pythagorean identity:
`E[f(X, Y)^2] = 2 Var[r(X)] + E[h(X, Y)^2]`. -/
theorem hhd_variance_decomposition {Ω : Type*} [MeasurableSpace Ω] {π : Measure Ω}
    [IsProbabilityMeasure π] {f : Ω → Ω → ℝ} (hf_skew : IsSkewSymmetric f)
    (hf_mem : MemLp (Function.uncurry f) 2 (π.prod π)) :
    ∫ p : Fin 2 → Ω, f (p 0) (p 1) ^ 2 ∂(Measure.pi fun _ : Fin 2 ↦ π) =
      2 * variance (hhdMarginalRating π f) π +
        ∫ p : Fin 2 → Ω, hhdCyclicResidual π f (p 0) (p 1) ^ 2
          ∂(Measure.pi fun _ : Fin 2 ↦ π) := by
  have hr := hhdMarginalRating_memLp hf_mem; have hh := hhdCyclicResidual_memLp hf_mem
  have hdiff := memLp_sub_prod π hr
  have h1 : Integrable (fun z : Ω × Ω ↦
      (hhdMarginalRating π f z.1 - hhdMarginalRating π f z.2) ^ 2) (π.prod π) :=
    hdiff.integrable_sq
  have h2 : Integrable (fun z : Ω × Ω ↦ 2 * ((hhdMarginalRating π f z.1 -
      hhdMarginalRating π f z.2) * hhdCyclicResidual π f z.1 z.2)) (π.prod π) :=
    (hdiff.integrable_mul hh).const_mul 2
  have h3 : Integrable (fun z : Ω × Ω ↦ hhdCyclicResidual π f z.1 z.2 ^ 2) (π.prod π) :=
    hh.integrable_sq
  have h12 : Integrable (fun z : Ω × Ω ↦ (hhdMarginalRating π f z.1 -
      hhdMarginalRating π f z.2) ^ 2 + 2 * ((hhdMarginalRating π f z.1 -
      hhdMarginalRating π f z.2) * hhdCyclicResidual π f z.1 z.2)) (π.prod π) := h1.add h2
  rw [integral_finTwo_eq_prod π (fun x y ↦ f x y ^ 2),
    integral_finTwo_eq_prod π (fun x y ↦ hhdCyclicResidual π f x y ^ 2),
    show (fun z : Ω × Ω ↦ f z.1 z.2 ^ 2) = fun z : Ω × Ω ↦
      ((hhdMarginalRating π f z.1 - hhdMarginalRating π f z.2) ^ 2 +
        2 * ((hhdMarginalRating π f z.1 - hhdMarginalRating π f z.2) *
          hhdCyclicResidual π f z.1 z.2)) + hhdCyclicResidual π f z.1 z.2 ^ 2 from by
      ext z; simp only [hhdCyclicResidual_def]; ring,
    integral_add h12 h3, integral_add h1 h2, integral_const_mul,
    hhd_cross_integral_zero hf_skew hf_mem, integral_diff_sq_eq_two_variance hr]; ring

/-- For i.i.d. `X, Y, W ~ π`, `E[f(X, Y) f(X, W)] = Var[r(X)]`. -/
theorem advantageCorrelation_num_eq_variance {Ω : Type*} [MeasurableSpace Ω] {π : Measure Ω}
    [IsProbabilityMeasure π] {f : Ω → Ω → ℝ} (hf_skew : IsSkewSymmetric f)
    (hf_mem : MemLp (Function.uncurry f) 2 (π.prod π)) :
    ∫ p : Fin 3 → Ω, f (p 0) (p 1) * f (p 0) (p 2) ∂(Measure.pi fun _ : Fin 3 ↦ π) =
      variance (hhdMarginalRating π f) π := by
  have hr := hhdMarginalRating_memLp hf_mem
  have hp1 := hf_mem.comp_measurePreserving
    (measurePreserving_pair_of_ne π (by decide : (0 : Fin 3) ≠ 1))
  have hp2 := hf_mem.comp_measurePreserving
    (measurePreserving_pair_of_ne π (by decide : (0 : Fin 3) ≠ 2))
  have hint_prod : Integrable (fun z : Ω × (Fin 2 → Ω) ↦ f z.1 (z.2 0) * f z.1 (z.2 1))
      (π.prod (Measure.pi fun _ : Fin 2 ↦ π)) :=
    ((measurePreserving_piFinSuccAbove (fun _ : Fin 3 ↦ π) 0).integrable_comp_emb
      (MeasurableEquiv.piFinSuccAbove _ 0).measurableEmbedding).mp (hp1.integrable_mul hp2)
  rw [integral_finThree_eq_iter π (fun x y w ↦ f x y * f x w) hint_prod]
  have hinner : (fun x ↦ ∫ yw : Fin 2 → Ω, f x (yw 0) * f x (yw 1)
      ∂(Measure.pi fun _ : Fin 2 ↦ π)) = fun x ↦ hhdMarginalRating π f x ^ 2 := funext fun x ↦ by
    rw [integral_finTwo_eq_prod π (fun y w ↦ f x y * f x w), integral_prod_mul]
    simp_rw [hhdMarginalRating_def, sq]
  rw [hinner, variance_of_integral_eq_zero hr.aemeasurable
    (hhdMarginalRating_integral_eq_zero hf_skew hf_mem)]

/-- Universal bounds on the pairwise advantage correlation: `0 ≤ ρ ≤ 1/2` (`main.tex:154`). -/
theorem advantageCorrelation_bounds {Ω : Type*} [MeasurableSpace Ω] {π : Measure Ω}
    [IsProbabilityMeasure π] {f : Ω → Ω → ℝ} (hf_skew : IsSkewSymmetric f)
    (hf_mem : MemLp (Function.uncurry f) 2 (π.prod π)) :
    0 ≤ advantageCorrelation π f ∧ advantageCorrelation π f ≤ 1 / 2 := by
  rw [advantageCorrelation_def, advantageCorrelation_num_eq_variance hf_skew hf_mem,
    hhd_variance_decomposition hf_skew hf_mem]
  have hv := variance_nonneg (hhdMarginalRating π f) π
  have hh : 0 ≤ ∫ p : Fin 2 → Ω, hhdCyclicResidual π f (p 0) (p 1) ^ 2
      ∂(Measure.pi fun _ : Fin 2 ↦ π) := integral_nonneg fun _ ↦ sq_nonneg _
  refine ⟨div_nonneg hv (by linarith), ?_⟩
  rcases eq_or_lt_of_le hv with h0 | hpos
  · rw [← h0, zero_div]; norm_num
  · exact (div_le_div_of_nonneg_left hv (by positivity) (le_add_of_nonneg_right hh)).trans_eq
      (by field_simp [hpos.ne'])

/-- The advantage correlation `ρ` equals the Pearson correlation
`Cov(f(X, Y), f(X, W)) / Var(f(X, Y))` (`main.tex:154`). -/
theorem advantageCorrelation_eq_pearson {Ω : Type*} [MeasurableSpace Ω] {π : Measure Ω}
    [IsProbabilityMeasure π] {f : Ω → Ω → ℝ} (hf_skew : IsSkewSymmetric f)
    (hf_mem : MemLp (Function.uncurry f) 2 (π.prod π)) :
    advantageCorrelation π f =
      cov[fun p : Fin 3 → Ω ↦ f (p 0) (p 1), fun p ↦ f (p 0) (p 2); Measure.pi fun _ ↦ π] /
        variance (fun p : Fin 3 → Ω ↦ f (p 0) (p 1)) (Measure.pi fun _ ↦ π) := by
  have hp1 : MemLp (fun p : Fin 3 → Ω ↦ f (p 0) (p 1)) 2 (Measure.pi fun _ ↦ π) :=
    hf_mem.comp_measurePreserving (measurePreserving_pair_of_ne (V := Fin 3) π (by decide))
  have hp2 : MemLp (fun p : Fin 3 → Ω ↦ f (p 0) (p 2)) 2 (Measure.pi fun _ ↦ π) :=
    hf_mem.comp_measurePreserving (measurePreserving_pair_of_ne (V := Fin 3) π (by decide))
  have hmean : ∀ {i j : Fin 3}, i ≠ j →
      ∫ p : Fin 3 → Ω, f (p i) (p j) ∂(Measure.pi fun _ ↦ π) = 0 := fun {i j} hij ↦ by
    have h1 := integral_measurePreserving (measurePreserving_pair_of_ne (V := Fin 3) π hij)
      hf_mem.aestronglyMeasurable
    have h2 : ∫ z : Ω × Ω, Function.uncurry f z ∂(π.prod π) = ∫ x, hhdMarginalRating π f x ∂π := by
      simpa only [Function.uncurry_apply_pair, hhdMarginalRating_def] using
        integral_prod (Function.uncurry f) (hf_mem.integrable one_le_two)
    exact h1.trans (h2.trans (hhdMarginalRating_integral_eq_zero hf_skew hf_mem))
  have hcov : cov[fun p : Fin 3 → Ω ↦ f (p 0) (p 1), fun p ↦ f (p 0) (p 2);
      Measure.pi fun _ ↦ π] =
      ∫ p : Fin 3 → Ω, f (p 0) (p 1) * f (p 0) (p 2) ∂(Measure.pi fun _ ↦ π) := by
    rw [covariance_eq_sub hp1 hp2, hmean (by decide), hmean (by decide), mul_zero, sub_zero]; rfl
  have hvar : variance (fun p : Fin 3 → Ω ↦ f (p 0) (p 1)) (Measure.pi fun _ ↦ π) =
      ∫ p : Fin 2 → Ω, f (p 0) (p 1) ^ 2 ∂(Measure.pi fun _ ↦ π) := by
    rw [variance_of_integral_eq_zero hp1.aemeasurable (hmean (by decide)),
      integral_finTwo_eq_prod π (fun x y ↦ f x y ^ 2)]
    exact integral_measurePreserving
      (measurePreserving_pair_of_ne (V := Fin 3) π (by decide : (0 : Fin 3) ≠ 1))
      (hf_mem.integrable_sq.aestronglyMeasurable)
  rw [advantageCorrelation_def, hcov, hvar]

/-- Multiplicative form of Lemma 1: `(1 + ε) * ρ = 1 / 2` whenever `Var[r(X)] > 0`. -/
theorem lemma1_hhd_rho_epsilon_mul {Ω : Type*} [MeasurableSpace Ω] {π : Measure Ω}
    [IsProbabilityMeasure π] {f : Ω → Ω → ℝ} (hf_skew : IsSkewSymmetric f)
    (hf_mem : MemLp (Function.uncurry f) 2 (π.prod π))
    (hvar : 0 < variance (hhdMarginalRating π f) π) :
    (1 + momentRatioEpsilon π f) * advantageCorrelation π f = 1 / 2 := by
  rw [advantageCorrelation_def, momentRatioEpsilon_def,
    advantageCorrelation_num_eq_variance hf_skew hf_mem,
    hhd_variance_decomposition hf_skew hf_mem]
  have hh : 0 ≤ ∫ p : Fin 2 → Ω, hhdCyclicResidual π f (p 0) (p 1) ^ 2
      ∂(Measure.pi fun _ : Fin 2 ↦ π) := integral_nonneg fun _ ↦ sq_nonneg _
  have hden : 0 < 2 * variance (hhdMarginalRating π f) π +
      ∫ p : Fin 2 → Ω, hhdCyclicResidual π f (p 0) (p 1) ^ 2
        ∂(Measure.pi fun _ : Fin 2 ↦ π) := by linarith
  field_simp [hvar.ne', hden.ne']

/-- Lemma 1 (general continuous HHD form, `main.tex:175-176`):
`ρ = (1/2) / (1 + ε)` whenever `Var[r(X)] > 0`. -/
theorem lemma1_hhd_rho_epsilon {Ω : Type*} [MeasurableSpace Ω] {π : Measure Ω}
    [IsProbabilityMeasure π] {f : Ω → Ω → ℝ} (hf_skew : IsSkewSymmetric f)
    (hf_mem : MemLp (Function.uncurry f) 2 (π.prod π))
    (hvar : 0 < variance (hhdMarginalRating π f) π) :
    advantageCorrelation π f = (1 / 2 : ℝ) / (1 + momentRatioEpsilon π f) := by
  have heps : 0 ≤ momentRatioEpsilon π f := by
    rw [momentRatioEpsilon_def]
    exact div_nonneg (integral_nonneg fun _ ↦ sq_nonneg _) (by linarith)
  exact eq_div_of_mul_eq (by linarith)
    ((mul_comm _ _).trans (lemma1_hhd_rho_epsilon_mul hf_skew hf_mem hvar))

end Lemma1HHD

section QuadraticLemma1

lemma inner_toEuclideanLin_eq_transpose {T : ℕ} (A : Matrix (Fin T) (Fin T) ℝ)
    (x y : EuclideanSpace ℝ (Fin T)) :
    ⟪x, A.toEuclideanLin y⟫_ℝ = ⟪Aᵀ.toEuclideanLin x, y⟫_ℝ := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toLpLin_apply,
    Matrix.mulVec, dotProduct, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [Matrix.transpose_apply]; ring

lemma frobenius_norm_sq_real {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℝ) :
    ‖A‖ ^ 2 = ∑ i, ∑ j, A i j ^ 2 := by
  rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow,
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity)]
  simp only [Real.norm_eq_abs, Real.rpow_two, sq_abs]

lemma norm_toEuclideanLin_le_frobenius {T : ℕ} (A : Matrix (Fin T) (Fin T) ℝ)
    (x : EuclideanSpace ℝ (Fin T)) : ‖A.toEuclideanLin x‖ ≤ ‖A‖ * ‖x‖ := by
  have hsq : ‖A.toEuclideanLin x‖ ^ 2 ≤ (‖A‖ * ‖x‖) ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, mul_pow, frobenius_norm_sq_real, PiLp.norm_sq_eq_of_L2,
      Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Real.norm_eq_abs, sq_abs,
      WithLp.ofLp_toLp]
    exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j ↦ A i j) (fun j ↦ x j)
  exact le_of_sq_le_sq hsq (mul_nonneg (norm_nonneg A) (norm_nonneg x))

lemma abs_inner_toEuclideanLin_le {T : ℕ} (B : Matrix (Fin T) (Fin T) ℝ)
    (u v : EuclideanSpace ℝ (Fin T)) : |⟪u, B.toEuclideanLin v⟫_ℝ| ≤ ‖B‖ * (‖u‖ * ‖v‖) := by
  calc |⟪u, B.toEuclideanLin v⟫_ℝ|
      ≤ ‖u‖ * ‖B.toEuclideanLin v‖ := abs_real_inner_le_norm _ _
    _ ≤ ‖u‖ * (‖B‖ * ‖v‖) := mul_le_mul_of_nonneg_left
        (norm_toEuclideanLin_le_frobenius B v) (norm_nonneg u)
    _ = ‖B‖ * (‖u‖ * ‖v‖) := by ring

lemma frob_inner_cov_le_norm {T : ℕ} (Hxy S : Matrix (Fin T) (Fin T) ℝ) :
    ⟪Hxy * S, S * Hxy⟫_ℝ ≤ ‖Hxy‖ ^ 2 * ‖S‖ ^ 2 := by
  have h1 := abs_real_inner_le_norm (Hxy * S) (S * Hxy)
  have h2 := Matrix.frobenius_norm_mul Hxy S; have h3 := Matrix.frobenius_norm_mul S Hxy
  have h4 := mul_le_mul h2 h3 (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  exact (le_abs_self _).trans (h1.trans (h4.trans_eq (by ring)))

lemma abs_localQuadraticModel_grad_zero_le {T : ℕ} (z : EuclideanSpace ℝ (Fin T))
    (Hxx Hxy : Matrix (Fin T) (Fin T) ℝ) (x y : EuclideanSpace ℝ (Fin T)) :
    |localQuadraticModel z 0 Hxx Hxy x y| ≤
      ((1 / 2 : ℝ) * ‖Hxx‖ + ‖Hxy‖) * (‖x - z‖ ^ 2 + ‖y - z‖ ^ 2) := by
  simp only [localQuadraticModel_def, inner_zero_left, zero_add]
  have hq1 : |⟪x - z, Hxx.toEuclideanLin (x - z)⟫_ℝ| ≤ ‖Hxx‖ * ‖x - z‖ ^ 2 := by
    simpa [sq] using abs_inner_toEuclideanLin_le Hxx (x - z) (x - z)
  have hq2 : |⟪y - z, Hxx.toEuclideanLin (y - z)⟫_ℝ| ≤ ‖Hxx‖ * ‖y - z‖ ^ 2 := by
    simpa [sq] using abs_inner_toEuclideanLin_le Hxx (y - z) (y - z)
  have hq12 := abs_inner_toEuclideanLin_le Hxy (x - z) (y - z)
  have hmul : ‖x - z‖ * ‖y - z‖ ≤ ‖x - z‖ ^ 2 + ‖y - z‖ ^ 2 := by
    nlinarith only [sq_nonneg (‖x - z‖ - ‖y - z‖)]
  have h1 := abs_add_le ((1 / 2 : ℝ) * ⟪x - z, Hxx.toEuclideanLin (x - z)⟫_ℝ -
    (1 / 2 : ℝ) * ⟪y - z, Hxx.toEuclideanLin (y - z)⟫_ℝ) ⟪x - z, Hxy.toEuclideanLin (y - z)⟫_ℝ
  have h2 := abs_sub ((1 / 2 : ℝ) * ⟪x - z, Hxx.toEuclideanLin (x - z)⟫_ℝ)
    ((1 / 2 : ℝ) * ⟪y - z, Hxx.toEuclideanLin (y - z)⟫_ℝ)
  simp only [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)] at h1 h2
  nlinarith only [h1, h2, hq1, hq2, hq12, hmul, norm_nonneg Hxx, norm_nonneg Hxy]

/-- The local quadratic model around `z` is skew-symmetric whenever `Hxyᵀ = -Hxy`. -/
theorem localQuadraticModel_isSkewSymmetric {T : ℕ} (z g : EuclideanSpace ℝ (Fin T))
    {Hxx Hxy : Matrix (Fin T) (Fin T) ℝ} (hHxy : Hxyᵀ = -Hxy) :
    IsSkewSymmetric (localQuadraticModel z g Hxx Hxy) := by
  rw [isSkewSymmetric_iff]; intro x y; simp only [localQuadraticModel_def]
  have hswap : ⟪y - z, Hxy.toEuclideanLin (x - z)⟫_ℝ = -⟪x - z, Hxy.toEuclideanLin (y - z)⟫_ℝ := by
    rw [inner_toEuclideanLin_eq_transpose, hHxy, map_neg, LinearMap.neg_apply, inner_neg_left,
      real_inner_comm]
  have hg : ⟪g, x - y⟫_ℝ = -⟪g, y - x⟫_ℝ := by rw [← inner_neg_right, neg_sub]
  linarith

private lemma continuous_localQuadraticModel {T : ℕ} (z g : EuclideanSpace ℝ (Fin T))
    (Hxx Hxy : Matrix (Fin T) (Fin T) ℝ) :
    Continuous (Function.uncurry (localQuadraticModel z g Hxx Hxy)) := by
  rw [show Function.uncurry (localQuadraticModel z g Hxx Hxy) = fun q ↦
      ⟪g, q.1 - q.2⟫_ℝ + (1 / 2 : ℝ) *
        ⟪q.1 - z, (LinearMap.toContinuousLinearMap Hxx.toEuclideanLin) (q.1 - z)⟫_ℝ -
        (1 / 2 : ℝ) *
        ⟪q.2 - z, (LinearMap.toContinuousLinearMap Hxx.toEuclideanLin) (q.2 - z)⟫_ℝ +
        ⟪q.1 - z, (LinearMap.toContinuousLinearMap Hxy.toEuclideanLin) (q.2 - z)⟫_ℝ from
    funext fun q ↦ localQuadraticModel_def z g Hxx Hxy q.1 q.2]; fun_prop

lemma memLp_sq_norm_sub_of_memLp4 {T : ℕ} (π : Measure (EuclideanSpace ℝ (Fin T)))
    [IsFiniteMeasure π] (hπ : MemLp id 4 π) (z : EuclideanSpace ℝ (Fin T)) :
    MemLp (fun x : EuclideanSpace ℝ (Fin T) ↦ ‖x - z‖ ^ 2) 2 π := by
  have hc : MemLp (fun x : EuclideanSpace ℝ (Fin T) ↦ x - z) 4 π := hπ.sub (memLp_const z)
  have hlt : ∫⁻ x, ‖x - z‖ₑ ^ (4 : ℝ) ∂π < ∞ :=
    lintegral_rpow_eNorm_lt_top_of_eLpNorm_lt_top (by norm_num) (by norm_num) hc.eLpNorm_lt_top
  have hmeas : AEStronglyMeasurable (fun x : EuclideanSpace ℝ (Fin T) ↦ ‖x - z‖ ^ 2) π :=
    hc.aestronglyMeasurable.norm.pow 2
  rw [MemLp, eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top (by norm_num) (by norm_num) hmeas]
  refine lt_of_le_of_lt (lintegral_mono fun x ↦ ?_) hlt
  rw [eNorm_pow, eNorm_norm, ENNReal.toReal_ofNat, ← ENNReal.rpow_natCast _ 2, ← ENNReal.rpow_mul]
  norm_num

lemma memLp_inner_sub {T : ℕ} {π : Measure (EuclideanSpace ℝ (Fin T))}
    [IsProbabilityMeasure π] (hπ : MemLp id 2 π) (g z : EuclideanSpace ℝ (Fin T)) :
    MemLp (fun x ↦ ⟪g, x - z⟫_ℝ) 2 π :=
  ((hπ.sub (memLp_const z)).norm.const_mul ‖g‖).mono (by fun_prop) (Eventually.of_forall fun x ↦ by
    simpa [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (norm_nonneg g) (norm_nonneg (x - z)))]
      using abs_real_inner_le_norm g (x - z))

lemma memLp_quadForm_sub {T : ℕ} {π : Measure (EuclideanSpace ℝ (Fin T))}
    [IsProbabilityMeasure π] (hπ4 : MemLp id 4 π) (z : EuclideanSpace ℝ (Fin T))
    (Hxx : Matrix (Fin T) (Fin T) ℝ) :
    MemLp (fun x ↦ (1 / 2 : ℝ) * ⟪x - z, Hxx.toEuclideanLin (x - z)⟫_ℝ) 2 π := by
  refine ((memLp_sq_norm_sub_of_memLp4 π hπ4 z).const_mul ((1 / 2 : ℝ) * ‖Hxx‖)).mono
    (by fun_prop) (Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (by positivity : 0 ≤ (1 / 2 : ℝ) * ‖Hxx‖ * ‖x - z‖ ^ 2),
    abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  calc (1 / 2 : ℝ) * |⟪x - z, Hxx.toEuclideanLin (x - z)⟫_ℝ|
      ≤ (1 / 2 : ℝ) * (‖Hxx‖ * (‖x - z‖ * ‖x - z‖)) := by
        gcongr; exact abs_inner_toEuclideanLin_le Hxx (x - z) (x - z)
    _ = _ := by ring

lemma integral_inner_sub_zero {T : ℕ} {π : Measure (EuclideanSpace ℝ (Fin T))}
    [IsProbabilityMeasure π] (hπ : MemLp id 2 π) {z : EuclideanSpace ℝ (Fin T)}
    (hm : ∫ x, x ∂π = z) (g : EuclideanSpace ℝ (Fin T)) : ∫ x, ⟪g, x - z⟫_ℝ ∂π = 0 := by
  have hc : Integrable (fun x : EuclideanSpace ℝ (Fin T) ↦ x - z) π :=
    (hπ.sub (memLp_const z)).integrable one_le_two
  have hz : ∫ x, x - z ∂π = 0 := by
    rw [integral_sub (f := fun x ↦ x) (hπ.integrable one_le_two) (integrable_const z), hm,
      integral_const, probReal_univ, one_smul, sub_self]
  have hcomp := (innerSL ℝ g).integral_comp_comm hc
  change ∫ x, ⟪g, x - z⟫_ℝ ∂π = (innerSL ℝ g) (∫ x, x - z ∂π) at hcomp
  rw [hcomp, hz, map_zero]

lemma localQuadraticModel_memLp {T : ℕ} {π : Measure (EuclideanSpace ℝ (Fin T))}
    [IsProbabilityMeasure π] (hπ4 : MemLp id 4 π) (z g : EuclideanSpace ℝ (Fin T))
    (Hxx Hxy : Matrix (Fin T) (Fin T) ℝ) :
    MemLp (Function.uncurry (localQuadraticModel z g Hxx Hxy)) 2 (π.prod π) := by
  have hsq := memLp_sq_norm_sub_of_memLp4 π hπ4 z
  have hc2 : MemLp (fun x : EuclideanSpace ℝ (Fin T) ↦ x - z) 2 π :=
    (hπ4.mono_exponent (by norm_num)).sub (memLp_const z)
  let B : EuclideanSpace ℝ (Fin T) × EuclideanSpace ℝ (Fin T) → ℝ := fun q ↦
    ‖g‖ * (‖q.1 - z‖ + ‖q.2 - z‖) +
      ((1 / 2 : ℝ) * ‖Hxx‖ + ‖Hxy‖) * (‖q.1 - z‖ ^ 2 + ‖q.2 - z‖ ^ 2)
  have hB : MemLp B 2 (π.prod π) := (((hc2.norm.comp_fst π).add (hc2.norm.comp_snd π)).const_mul
    _).add (((hsq.comp_fst π).add (hsq.comp_snd π)).const_mul _)
  refine hB.mono (continuous_localQuadraticModel z g Hxx Hxy).aestronglyMeasurable
    (Eventually.of_forall fun q ↦ ?_)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by dsimp [B]; positivity : 0 ≤ B q)]
  have htri : ‖q.1 - q.2‖ ≤ ‖q.1 - z‖ + ‖q.2 - z‖ :=
    (show q.1 - q.2 = (q.1 - z) - (q.2 - z) by abel) ▸ norm_sub_le _ _
  have hg1 := (abs_real_inner_le_norm g (q.1 - q.2)).trans
    (mul_le_mul_of_nonneg_left htri (norm_nonneg _))
  have h0 : localQuadraticModel z g Hxx Hxy q.1 q.2 =
      ⟪g, q.1 - q.2⟫_ℝ + localQuadraticModel z 0 Hxx Hxy q.1 q.2 := by
    simp only [localQuadraticModel_def, inner_zero_left, zero_add]; ring
  rw [Function.uncurry_apply_pair, h0]
  exact (abs_add_le _ _).trans
    (add_le_add hg1 (abs_localQuadraticModel_grad_zero_le z Hxx Hxy q.1 q.2))

private lemma integrable_quad_form {T : ℕ} {π : Measure (EuclideanSpace ℝ (Fin T))}
    [IsProbabilityMeasure π] (hπ : MemLp id 2 π) (z : EuclideanSpace ℝ (Fin T))
    (B : Matrix (Fin T) (Fin T) ℝ) :
    Integrable (fun x : EuclideanSpace ℝ (Fin T) ↦ ⟪x - z, B.toEuclideanLin (x - z)⟫_ℝ) π := by
  have hc := hπ.sub (memLp_const z)
  have hdom := ((memLp_two_iff_integrable_sq_norm hc.aestronglyMeasurable).mp hc).const_mul ‖B‖
  refine Integrable.mono' hdom (by fun_prop) (Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs]; simpa [sq] using abs_inner_toEuclideanLin_le B (x - z) (x - z)

private lemma integrable_localQuadratic_rating {T : ℕ}
    {π : Measure (EuclideanSpace ℝ (Fin T))} [IsProbabilityMeasure π] (hπ : MemLp id 2 π)
    (z g : EuclideanSpace ℝ (Fin T)) (Hxx : Matrix (Fin T) (Fin T) ℝ) :
    Integrable (fun x ↦ ⟪g, x - z⟫_ℝ + (1 / 2 : ℝ) * ⟪x - z, Hxx.toEuclideanLin (x - z)⟫_ℝ) π :=
  (((innerSL ℝ g).integrable_comp ((hπ.sub (memLp_const z)).integrable one_le_two)).congr
    (Eventually.of_forall fun _ ↦ rfl)).add ((integrable_quad_form hπ z Hxx).const_mul (1 / 2))

lemma integral_inner_covMatrix_apply {T : ℕ}
    {π : Measure (EuclideanSpace ℝ (Fin T))} [IsProbabilityMeasure π] (hπ : MemLp id 2 π)
    {z : EuclideanSpace ℝ (Fin T)} (hmean : ∫ y, y ∂π = z) (w : EuclideanSpace ℝ (Fin T)) :
    ∫ y, ⟪w, y - z⟫_ℝ ^ 2 ∂π = ⟪w, (TauCeti.covMatrix π).toEuclideanLin w⟫_ℝ := by
  rw [← TauCeti.covarianceBilin_eq_covMatrix π hπ w w, covarianceBilin_apply hπ]
  simp [id_eq, hmean, sq]

lemma integral_norm_sub_sq_le_cov {T : ℕ}
    {π : Measure (EuclideanSpace ℝ (Fin T))} [IsProbabilityMeasure π] (hπ : MemLp id 2 π)
    {z : EuclideanSpace ℝ (Fin T)} (hmean : ∫ x, x ∂π = z) :
    ∫ x, ‖x - z‖ ^ 2 ∂π ≤ (T : ℝ) * ‖TauCeti.covMatrix π‖ := by
  rw [TauCeti.integral_norm_sub_sq_eq_norm_integral_sub_sq_add_trace_covMatrix π hπ z, hmean,
    sub_self, norm_zero, sq, zero_mul, zero_add, Matrix.trace]
  calc ∑ i : Fin T, (TauCeti.covMatrix π).diag i
      = ∑ i : Fin T, ⟪EuclideanSpace.single i (1 : ℝ),
          (TauCeti.covMatrix π).toEuclideanLin (EuclideanSpace.single i (1 : ℝ))⟫_ℝ :=
        Finset.sum_congr rfl fun i _ ↦ by rw [PiLp.inner_apply]; simp [Matrix.toLpLin_apply]
    _ ≤ ∑ _i : Fin T, ‖TauCeti.covMatrix π‖ := Finset.sum_le_sum fun i _ ↦ by
        have h := abs_inner_toEuclideanLin_le (TauCeti.covMatrix π)
          (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single i (1 : ℝ))
        have h1 : ‖EuclideanSpace.single i (1 : ℝ)‖ = 1 := by
          rw [EuclideanSpace.single, PiLp.norm_single, Real.norm_eq_abs, abs_one]
        rw [h1, mul_one, mul_one] at h; exact (le_abs_self _).trans h
    _ = (T : ℝ) * ‖TauCeti.covMatrix π‖ := by simp

lemma integral_quad_cyclic_eq_frobenius_inner {T : ℕ}
    {π : Measure (EuclideanSpace ℝ (Fin T))} [IsProbabilityMeasure π] (hπ : MemLp id 2 π)
    {z : EuclideanSpace ℝ (Fin T)} (hmean : ∫ y, y ∂π = z) (Hxy : Matrix (Fin T) (Fin T) ℝ) :
    ∫ p : Fin 2 → EuclideanSpace ℝ (Fin T),
      ⟪p 0 - z, Hxy.toEuclideanLin (p 1 - z)⟫_ℝ ^ 2 ∂(Measure.pi fun _ ↦ π) =
      ⟪Hxy * TauCeti.covMatrix π, TauCeti.covMatrix π * Hxy⟫_ℝ := by
  have hc := hπ.sub (memLp_const z)
  have hsq_int : Integrable (fun q : EuclideanSpace ℝ (Fin T) × EuclideanSpace ℝ (Fin T) ↦
      ⟪q.1 - z, Hxy.toEuclideanLin (q.2 - z)⟫_ℝ ^ 2) (π.prod π) := by
    have hdom := (((memLp_two_iff_integrable_sq_norm hc.aestronglyMeasurable).mp hc).mul_prod
      ((memLp_two_iff_integrable_sq_norm hc.aestronglyMeasurable).mp hc)).const_mul (‖Hxy‖ ^ 2)
    refine Integrable.mono' hdom (by fun_prop) (Eventually.of_forall fun q ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
    calc |⟪q.1 - z, Hxy.toEuclideanLin (q.2 - z)⟫_ℝ| ^ 2
        ≤ (‖Hxy‖ * (‖q.1 - z‖ * ‖q.2 - z‖)) ^ 2 := by
          gcongr; exact abs_inner_toEuclideanLin_le Hxy (q.1 - z) (q.2 - z)
      _ = _ := by dsimp only [Pi.sub_apply, id_eq]; ring
  rw [integral_finTwo_eq_iter π (fun x y ↦ ⟪x - z, Hxy.toEuclideanLin (y - z)⟫_ℝ ^ 2) hsq_int]
  have hmul_lin : ∀ (A B : Matrix (Fin T) (Fin T) ℝ) (v : EuclideanSpace ℝ (Fin T)),
      (A * B).toEuclideanLin v = A.toEuclideanLin (B.toEuclideanLin v) := fun A B v ↦ by
    ext i; exact (congrFun (Matrix.mulVec_mulVec v.ofLp A B) i).symm
  have hinner : (fun x ↦ ∫ y, ⟪x - z, Hxy.toEuclideanLin (y - z)⟫_ℝ ^ 2 ∂π) = fun x ↦
      ⟪(Hxy * TauCeti.covMatrix π * Hxyᵀ).toEuclideanLin (x - z), x - z⟫_ℝ := funext fun x ↦ by
    simp_rw [inner_toEuclideanLin_eq_transpose Hxy (x - z)]
    rw [integral_inner_covMatrix_apply hπ hmean (Hxyᵀ.toEuclideanLin (x - z)),
      ← inner_toEuclideanLin_eq_transpose Hxy (x - z) _, real_inner_comm, hmul_lin, hmul_lin]
  have hcovT : (TauCeti.covMatrix π)ᵀ = TauCeti.covMatrix π := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using (TauCeti.isHermitian_covMatrix π).eq
  rw [hinner, ← hmean,
    TauCeti.integral_inner_toEuclideanLin_sub_integral_eq_trace_mul_covMatrix π hπ _,
    Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
    Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul, hcovT,
    Matrix.mul_assoc Hxy, Matrix.mul_assoc Hxy, Matrix.trace_mul_comm Hxy]
  simp only [Matrix.mul_assoc]

/-- Lemma 1 specialization to centered `localQuadraticModel` (`main.tex:172-192`). -/
theorem lemma1_quadratic_centered {T : ℕ} {π : Measure (EuclideanSpace ℝ (Fin T))}
    [IsProbabilityMeasure π] (hπ : MemLp id 2 π) {z : EuclideanSpace ℝ (Fin T)}
    (hmean : ∫ y, y ∂π = z) (g : EuclideanSpace ℝ (Fin T))
    {Hxx Hxy : Matrix (Fin T) (Fin T) ℝ} (_hHxx : Hxx.IsSymm) (hHxy : Hxyᵀ = -Hxy) :
    let f := localQuadraticModel z g Hxx Hxy
    let r₂ := fun x : EuclideanSpace ℝ (Fin T) ↦
      ⟪g, x - z⟫_ℝ + (1 / 2 : ℝ) * ⟪x - z, Hxx.toEuclideanLin (x - z)⟫_ℝ
    IsSkewSymmetric f ∧ (∀ x, hhdMarginalRating π f x = r₂ x - ∫ y, r₂ y ∂π) ∧
      (∀ x y, hhdCyclicResidual π f x y = ⟪x - z, Hxy.toEuclideanLin (y - z)⟫_ℝ) ∧
      ∫ p : Fin 2 → EuclideanSpace ℝ (Fin T),
        hhdCyclicResidual π f (p 0) (p 1) ^ 2 ∂(Measure.pi fun _ ↦ π) =
        ⟪Hxy * TauCeti.covMatrix π, TauCeti.covMatrix π * Hxy⟫_ℝ := by
  intro f r₂
  have hr₂_int := integrable_localQuadratic_rating hπ z g Hxx
  have hc_int : Integrable (fun u : EuclideanSpace ℝ (Fin T) ↦ u - z) π :=
    (hπ.sub (memLp_const z)).integrable one_le_two
  have hzero : ∫ y, (y - z) ∂π = 0 := by
    rw [integral_sub (f := fun y ↦ y) (hπ.integrable one_le_two) (integrable_const z), hmean,
      integral_const, probReal_univ, one_smul, sub_self]
  let L : EuclideanSpace ℝ (Fin T) → EuclideanSpace ℝ (Fin T) →L[ℝ] ℝ := fun w ↦
    (innerSL ℝ (w - z)).comp (LinearMap.toContinuousLinearMap Hxy.toEuclideanLin)
  have hr_eval : ∀ w, hhdMarginalRating π f w = r₂ w - ∫ u, r₂ u ∂π := fun w ↦ by
    have hf_eq : (fun u ↦ f w u) = fun u ↦ (r₂ w - r₂ u) + L w (u - z) := by
      ext u; change f w u = (r₂ w - r₂ u) + ⟪w - z, Hxy.toEuclideanLin (u - z)⟫_ℝ
      simp only [f, r₂, localQuadraticModel_def, inner_sub_right]; ring
    have hsub : Integrable (fun u ↦ r₂ w - r₂ u) π := (integrable_const (r₂ w)).sub hr₂_int
    have h0 : ∫ u, L w (u - z) ∂π = 0 := by rw [(L w).integral_comp_comm hc_int, hzero, map_zero]
    rw [hhdMarginalRating_def, hf_eq, integral_add hsub ((L w).integrable_comp hc_int), h0,
      add_zero, integral_sub (integrable_const _) hr₂_int, integral_const, probReal_univ, one_smul]
  have hh_eval : ∀ x y, hhdCyclicResidual π f x y = ⟪x - z, Hxy.toEuclideanLin (y - z)⟫_ℝ :=
    fun x y ↦ by simp only [hhdCyclicResidual_def, hr_eval x, hr_eval y, f, r₂,
      localQuadraticModel_def, inner_sub_right]; ring
  refine ⟨localQuadraticModel_isSkewSymmetric z g hHxy, hr_eval, hh_eval, ?_⟩
  simp_rw [hh_eval]; exact integral_quad_cyclic_eq_frobenius_inner hπ hmean Hxy

/-- Lemma 1 `(ρ, ε)` identities for centered `localQuadraticModel` when `Var[r(X)] > 0`. -/
theorem lemma1_quadratic_centered_rho_epsilon {T : ℕ}
    {π : Measure (EuclideanSpace ℝ (Fin T))} [IsProbabilityMeasure π] (hπ4 : MemLp id 4 π)
    {z : EuclideanSpace ℝ (Fin T)} (hmean : ∫ y, y ∂π = z) (g : EuclideanSpace ℝ (Fin T))
    {Hxx Hxy : Matrix (Fin T) (Fin T) ℝ} (hHxx : Hxx.IsSymm) (hHxy : Hxyᵀ = -Hxy)
    (hvar : 0 < variance (hhdMarginalRating π (localQuadraticModel z g Hxx Hxy)) π) :
    let f := localQuadraticModel z g Hxx Hxy
    advantageCorrelation π f = (1 / 2 : ℝ) / (1 + momentRatioEpsilon π f) ∧
      momentRatioEpsilon π f =
        ⟪Hxy * TauCeti.covMatrix π, TauCeti.covMatrix π * Hxy⟫_ℝ /
          (2 * variance (hhdMarginalRating π f) π) := by
  intro f
  have hquad := lemma1_quadratic_centered (hπ4.mono_exponent (by norm_num)) hmean g hHxx hHxy
  refine ⟨lemma1_hhd_rho_epsilon hquad.1 (localQuadraticModel_memLp hπ4 z g Hxx Hxy) hvar, ?_⟩
  rw [momentRatioEpsilon_def, hquad.2.2.2]

/-- Any 1-trait (`T = 1`) quadratic performance function has zero cross-Hessian `Hxy = 0`, zero
cyclic residual everywhere, is perfectly transitive on any graph `G`, and satisfies `ε = 0`
(`main.tex:1347, 1397`). -/
theorem quad_1d_perfectly_transitive {V : Type*} (G : SimpleGraph V)
    (X : V → EuclideanSpace ℝ (Fin 1))
    {π : Measure (EuclideanSpace ℝ (Fin 1))} [IsProbabilityMeasure π]
    (hπ : MemLp id 2 π) (z g : EuclideanSpace ℝ (Fin 1))
    {Hxx Hxy : Matrix (Fin 1) (Fin 1) ℝ} (hHxy : Hxyᵀ = -Hxy) :
    let f := localQuadraticModel z g Hxx Hxy
    Hxy = 0 ∧ (∀ x y, hhdCyclicResidual π f x y = 0) ∧
      IsPerfectlyTransitiveNetwork G X f ∧ momentRatioEpsilon π f = 0 := by
  intro f
  have hHxy0 : Hxy = 0 := by
    ext i j; fin_cases i; fin_cases j
    have h00 := congrFun (congrFun hHxy 0) 0
    simp only [Matrix.transpose_apply, Matrix.neg_apply] at h00; change Hxy 0 0 = 0; linarith
  let r₂ : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦
    ⟪g, x - z⟫_ℝ + (1 / 2 : ℝ) * ⟪x - z, Hxx.toEuclideanLin (x - z)⟫_ℝ
  have hr₂_int := integrable_localQuadratic_rating hπ z g Hxx
  have hf_eq : ∀ x y, f x y = r₂ x - r₂ y := fun x y ↦ by
    simp only [f, r₂, localQuadraticModel_def, hHxy0, Matrix.toLpLin_apply, Matrix.zero_mulVec,
      inner_sub_right]
    have h0 : ⟪x - z, (WithLp.toLp 2 (0 : Fin 1 → ℝ))⟫_ℝ = 0 := by simp
    change _ + ⟪x - z, (WithLp.toLp 2 (0 : Fin 1 → ℝ))⟫_ℝ = _; rw [h0]; ring
  have hr_eval : ∀ x, hhdMarginalRating π f x = r₂ x - ∫ y, r₂ y ∂π := fun x ↦ by
    rw [hhdMarginalRating_def]; simp_rw [hf_eq x]
    rw [integral_sub (integrable_const _) hr₂_int, integral_const, probReal_univ, one_smul]
  have hh_eval : ∀ x y, hhdCyclicResidual π f x y = 0 := fun x y ↦ by
    simp only [hhdCyclicResidual_def, hf_eq x y, hr_eval x, hr_eval y]; ring
  exact ⟨hHxy0, hh_eval,
    (isPerfectlyTransitiveNetwork_iff G X f).mpr ⟨r₂, fun i j _ ↦ hf_eq (X i) (X j)⟩,
    by simp [momentRatioEpsilon_def, hh_eval]⟩

/-- Erratum counterexample for `main.tex:166-176`: replacing the HHD marginal rating `r(x)` with a
linear local rating `r_lin(x) = x` invalidates `ρ = (1/2) / (1 + ε)` for quadratic `f`. -/
theorem lemma1_linear_rating_counterexample :
    let π : Measure ℝ := (4 : ℝ≥0∞)⁻¹ • Measure.dirac (-1) +
      (2 : ℝ≥0∞)⁻¹ • Measure.dirac 0 + (4 : ℝ≥0∞)⁻¹ • Measure.dirac 1
    let f : ℝ → ℝ → ℝ := fun x y ↦ (x + x ^ 2) - (y + y ^ 2)
    let r_lin : ℝ → ℝ := fun x ↦ x
    let h_lin : ℝ → ℝ → ℝ := fun x y ↦ f x y - (r_lin x - r_lin y)
    let ε_lin : ℝ := (∫ p : Fin 2 → ℝ, h_lin (p 0) (p 1) ^ 2 ∂(Measure.pi fun _ ↦ π)) /
      (2 * variance r_lin π)
    IsProbabilityMeasure π ∧ IsSkewSymmetric f ∧ advantageCorrelation π f = 1 / 2 ∧
      (∫ p : Fin 2 → ℝ, h_lin (p 0) (p 1) ^ 2 ∂(Measure.pi fun _ ↦ π)) ≠ 0 ∧
      (1 / 2 : ℝ) / (1 + ε_lin) ≠ advantageCorrelation π f := by
  intro π f r_lin h_lin ε_lin
  have hprob : IsProbabilityMeasure π := ⟨by
    simp only [π, FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
      measure_univ, mul_one]
    rw [show (4 : ℝ≥0∞)⁻¹ = ((4⁻¹ : ℝ≥0) : ℝ≥0∞) by simp,
      show (2 : ℝ≥0∞)⁻¹ = ((2⁻¹ : ℝ≥0) : ℝ≥0∞) by simp,
      ← ENNReal.coe_add, ← ENNReal.coe_add, ENNReal.coe_eq_one]; norm_num⟩
  have hskew : IsSkewSymmetric f := isSkewSymmetric_iff.mpr fun x y ↦ by simp only [f]; ring
  have hint_pi : ∀ g : ℝ → ℝ, ∫ x, g x ∂π = (1 / 4 : ℝ) * g (-1) + (1 / 2 : ℝ) * g 0 +
      (1 / 4 : ℝ) * g 1 := fun g ↦ by
    have hsm : ∀ a : ℝ, Integrable g (Measure.dirac a) := fun a ↦ integrable_dirac (by simp)
    rw [show π = _ from rfl, integral_add_measure (((hsm (-1)).smul_measure (by simp)).add_measure
      ((hsm 0).smul_measure (by simp))) ((hsm 1).smul_measure (by simp)), integral_add_measure
      ((hsm (-1)).smul_measure (by simp)) ((hsm 0).smul_measure (by simp)), integral_smul_measure,
      integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac, integral_dirac]
    simp only [ENNReal.toReal_inv, ENNReal.toReal_ofNat]; ring
  have hmem_pi : ∀ u : ℝ → ℝ, Measurable u → MemLp u 2 π := fun u hu ↦
    (memLp_two_iff_integrable_sq hu.stronglyMeasurable.aestronglyMeasurable).mpr
      ((((integrable_dirac (by simp)).smul_measure (by simp)).add_measure
        ((integrable_dirac (by simp)).smul_measure (by simp))).add_measure
        ((integrable_dirac (by simp)).smul_measure (by simp)))
  have hmem_f : MemLp (Function.uncurry f) 2 (π.prod π) :=
    ((hmem_pi (fun x : ℝ ↦ x + x ^ 2) (by fun_prop)).comp_fst π).sub
      ((hmem_pi (fun x : ℝ ↦ x + x ^ 2) (by fun_prop)).comp_snd π)
  have hr_eval : ∀ x, hhdMarginalRating π f x = x + x ^ 2 - 1 / 2 := fun x ↦ by
    rw [hhdMarginalRating_def, hint_pi]; simp only [f]; ring
  have hh_eval : ∀ x y, hhdCyclicResidual π f x y = 0 := fun x y ↦ by
    simp only [hhdCyclicResidual_def, hr_eval x, hr_eval y, f]; ring
  have hvar_r : variance (hhdMarginalRating π f) π = 3 / 4 := by
    rw [variance_eq_sub (hhdMarginalRating_memLp hmem_f),
      show ∫ x, hhdMarginalRating π f x ∂π = 0 from by simp_rw [hr_eval, hint_pi]; norm_num]
    simp only [Pi.pow_apply, hr_eval, hint_pi]; norm_num
  have hrho : advantageCorrelation π f = 1 / 2 := by
    rw [lemma1_hhd_rho_epsilon hskew hmem_f (by linarith),
      show momentRatioEpsilon π f = 0 from by simp [momentRatioEpsilon_def, hh_eval]]; norm_num
  have hhlin_int : ∫ p : Fin 2 → ℝ, h_lin (p 0) (p 1) ^ 2 ∂(Measure.pi fun _ ↦ π) = 1 / 2 := by
    have hm : MemLp (fun z : ℝ × ℝ ↦ h_lin z.1 z.2) 2 (π.prod π) := by
      rw [show (fun z : ℝ × ℝ ↦ h_lin z.1 z.2) = fun z ↦ z.1 ^ 2 - z.2 ^ 2 from
        funext fun z ↦ by simp only [h_lin, f, r_lin]; ring]
      exact ((hmem_pi (fun x : ℝ ↦ x ^ 2) (by fun_prop)).comp_fst π).sub
        ((hmem_pi (fun x : ℝ ↦ x ^ 2) (by fun_prop)).comp_snd π)
    rw [integral_finTwo_eq_iter π (fun x y ↦ h_lin x y ^ 2) hm.integrable_sq]
    simp only [h_lin, f, r_lin]; simp_rw [hint_pi]; norm_num
  have hvar_lin : variance r_lin π = 1 / 2 := by
    rw [variance_eq_sub (hmem_pi r_lin measurable_id)]; simp only [Pi.pow_apply, r_lin, hint_pi]
    norm_num
  refine ⟨hprob, hskew, hrho, by rw [hhlin_int]; norm_num, ?_⟩
  simp only [ε_lin, hhlin_int, hvar_lin, hrho]; norm_num

/-- Erratum counterexample for `main.tex:152`: on `Fin 3` with `f(x, y) = x - y`, `X = ![0, 1, 2]`,
and improving chain `s = ![0, 1, 2]`, the literal ordering `m ↦ f(X(s 0), X(s m))` is strictly
decreasing (`0 > -1 > -2`), while `IsStrongTransitiveNetwork` holds. -/
theorem strong_transitivity_order_counterexample :
    let G : SimpleGraph (Fin 3) := ⊤
    let X : Fin 3 → ℝ := ![0, 1, 2]
    let f : ℝ → ℝ → ℝ := fun x y ↦ x - y
    let s : Fin 3 → Fin 3 := ![0, 1, 2]
    IsSkewSymmetric f ∧ IsPerfectlyTransitiveNetwork G X f ∧
      (∀ m : Fin 2, (competitiveDigraph G X f).Adj (s m.castSucc) (s m.succ)) ∧
      (∀ m : Fin 2, f (X (s 0)) (X (s m.succ)) < f (X (s 0)) (X (s m.castSucc))) ∧
      IsStrongTransitiveNetwork G X f := by
  intro G X f s
  refine ⟨isSkewSymmetric_iff.mpr fun x y ↦ by simp [f],
    (isPerfectlyTransitiveNetwork_iff G X f).mpr ⟨id, fun _ _ _ ↦ rfl⟩,
    fun m ↦ by rw [competitiveDigraph_adj]; fin_cases m <;> norm_num [G, X, f, s],
    fun m ↦ by fin_cases m <;> norm_num [X, f, s], ?_⟩
  rw [isStrongTransitiveNetwork_def]; intro n t ht m
  have hm := ht m; rw [competitiveDigraph_adj] at hm
  change X (t m.castSucc) - X (t 0) ≤ X (t m.succ) - X (t 0); linarith [hm.2]

end QuadraticLemma1

end Papers.arxiv_2402_06005
