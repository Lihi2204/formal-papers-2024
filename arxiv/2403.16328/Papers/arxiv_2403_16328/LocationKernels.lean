module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joydeep Chowdhury, Subhajit Dutta, Marc G.
   Genton, "Uniform-over-dimension convergence with application to location tests for
   high-dimensional data", arXiv:2403.16328, https://arxiv.org/abs/2403.16328. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Function.L2Space
public import Papers.arxiv_2403_16328.MultiSampleSetup

import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.MetricSpace.Basic

/-!
# Linear and Spatial Sign Location-Test Kernels

This module formalizes the two concrete antisymmetric location-test kernels analyzed in Section 3
of `arXiv:2403.16328` — the linear difference kernel `h(x, y) = x - y` and the spatial sign kernel
`h(x, y) = (x - y) / ‖x - y‖` — together with their Hoeffding remainder properties, moment bounds,
and strict alternative separation under location shifts under standard Lean axioms.

## Main declarations

* `pairKernelMean_shiftedMeasure`: translation representation of `pairKernelMean` under
  `shiftedMeasure ν₀ (a k)`.
* `linearKernel`: linear difference kernel `x - y`, with `isAntisymmetricKernel_linearKernel`,
  `pairKernelMean_linearKernel`, `condKernelLeft_linearKernel`, `condKernelRight_linearKernel`,
  `degenerateKernel_linearKernel_eq_zero`, `pairKernelMean_shifted_linearKernel`, and
  `exists_ne_zero_linearKernel_under_alt`.
* `spatialSignKernel`: spatial sign kernel `(x - y) / ‖x - y‖` (`0` on `x = y`), with
  `isAntisymmetricKernel_spatialSignKernel`, `norm_spatialSignKernel_le_one`,
  `memLp_spatialSignKernel`, `norm_degenerateKernel_spatialSignKernel_le`,
  `spatialSignKernel_symm_inner_nonneg`, `spatialSignKernel_inner_pos`,
  `spatialSignKernel_shifted_integral_ne_zero`, and `exists_ne_zero_spatialSignKernel_under_alt`.

## Source correspondence

Formalizes the linear difference and spatial sign kernel properties and alternative-hypothesis
separation conditions in Section `\label{sec:multisample}` of `arXiv:2403.16328`.

## Formalization Notes

None for the kernel identities; `spatialSignKernel_inner_pos` and
`exists_ne_zero_spatialSignKernel_under_alt` establish strict separation for every Borel
probability measure `ν₀` on `EuclideanSpace ℝ (Fin p)` without requiring any affine-subspace
support condition.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2403_16328

/-! ### 1. Shifted-Measure Pairwise Expectations -/

section ShiftedExpectation

/-- Product translation `(z.1, z.2) ↦ (b₁ + z.1, b₂ + z.2)` is measure-preserving from
`ν₀.prod ν₀` onto `(shiftedMeasure ν₀ b₁).prod (shiftedMeasure ν₀ b₂)`. -/
theorem measurePreserving_shifted_prod {p : ℕ}
    (ν₀ : Measure (EuclideanSpace ℝ (Fin p))) [IsProbabilityMeasure ν₀]
    (b₁ b₂ : EuclideanSpace ℝ (Fin p)) :
    MeasurePreserving
      (fun z : EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin p) ↦ (b₁ + z.1, b₂ + z.2))
      (ν₀.prod ν₀) ((shiftedMeasure ν₀ b₁).prod (shiftedMeasure ν₀ b₂)) := by
  have hmp : ∀ b : EuclideanSpace ℝ (Fin p),
      MeasurePreserving (fun x : EuclideanSpace ℝ (Fin p) ↦ b + x) ν₀ (shiftedMeasure ν₀ b) :=
    fun b ↦ ⟨(continuous_const.add continuous_id).measurable, by
      rw [shiftedMeasure_def, show (fun x ↦ b + x) = (· + b) from funext fun x ↦ add_comm b x]⟩
  exact (hmp b₁).prod (hmp b₂)

/-- Pairwise kernel expectation under shifted measures `shiftedMeasure ν₀ (a r)` expressed as an
integral over `ν₀.prod ν₀`. -/
theorem pairKernelMean_shiftedMeasure {p K : ℕ}
    (ν₀ : Measure (EuclideanSpace ℝ (Fin p))) [IsProbabilityMeasure ν₀]
    (a : Fin K → EuclideanSpace ℝ (Fin p))
    (h : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p))
    (k l : Fin K) :
    pairKernelMean (fun r ↦ shiftedMeasure ν₀ (a r)) h k l =
      ∫ z : EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin p),
        h (a k + z.1) (a l + z.2) ∂(ν₀.prod ν₀) := by
  rw [pairKernelMean_def]
  let φ := Homeomorph.addLeft ((a k, a l) :
    EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin p))
  have hmp : MeasurePreserving φ (ν₀.prod ν₀)
      ((shiftedMeasure ν₀ (a k)).prod (shiftedMeasure ν₀ (a l))) :=
    measurePreserving_shifted_prod ν₀ (a k) (a l)
  exact (hmp.integral_comp φ.measurableEmbedding (fun w ↦ h w.1 w.2)).symm

end ShiftedExpectation

/-! ### 2. Linear Difference Kernel (`h(x, y) = x - y`) -/

section LinearKernel

/-- Linear difference two-sample kernel `linearKernel x y = x - y`. -/
def linearKernel {p : ℕ} (x y : EuclideanSpace ℝ (Fin p)) : EuclideanSpace ℝ (Fin p) :=
  x - y

/-- Definitional unfolding of `linearKernel`. -/
theorem linearKernel_def {p : ℕ} (x y : EuclideanSpace ℝ (Fin p)) :
    linearKernel x y = x - y := by rfl

/-- Measurability of `linearKernel` on the product space. -/
@[fun_prop]
theorem measurable_linearKernel {p : ℕ} :
    Measurable (fun z : EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin p) ↦
      linearKernel z.1 z.2) :=
  (continuous_fst.sub continuous_snd).measurable

/-- `linearKernel` is antisymmetric. -/
theorem isAntisymmetricKernel_linearKernel {p : ℕ} :
    IsAntisymmetricKernel (@linearKernel p) := by
  rw [isAntisymmetricKernel_def]; intro x y; rw [linearKernel_def, linearKernel_def, neg_sub]

/-- `L^q` integrability of `linearKernel` on `μ₁.prod μ₂` when both marginals have finite `q`-th
moment. -/
theorem memLp_linearKernel {p : ℕ} {q : ℝ≥0∞}
    {μ₁ μ₂ : Measure (EuclideanSpace ℝ (Fin p))} [IsFiniteMeasure μ₁] [IsFiniteMeasure μ₂]
    (h₁ : MemLp id q μ₁) (h₂ : MemLp id q μ₂) :
    MemLp (fun z : EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin p) ↦ linearKernel z.1 z.2)
      q (μ₁.prod μ₂) :=
  (h₁.comp_fst μ₂).sub (h₂.comp_snd μ₁)

/-- Pairwise kernel expectation of `linearKernel` equals the difference of group means. -/
theorem pairKernelMean_linearKernel {p K : ℕ}
    {ν : Fin K → Measure (EuclideanSpace ℝ (Fin p))} [∀ k, IsProbabilityMeasure (ν k)]
    (hν : ∀ k, Integrable id (ν k)) (k l : Fin K) :
    pairKernelMean ν linearKernel k l = (∫ x, x ∂(ν k)) - ∫ y, y ∂(ν l) := by
  rw [pairKernelMean_def]; simp_rw [linearKernel_def]
  have h1 : Integrable (fun z : EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin p) ↦ z.1)
      ((ν k).prod (ν l)) := (hν k).comp_fst (ν l)
  have h2 : Integrable (fun z : EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin p) ↦ z.2)
      ((ν k).prod (ν l)) := (hν l).comp_snd (ν k)
  rw [integral_sub h1 h2, integral_prod _ h1, integral_prod _ h2]
  simp [integral_const, probReal_univ]

/-- Centered kernel of `linearKernel` equals `(x - E[X_k]) - (y - E[X_l])`. -/
theorem centeredKernel_linearKernel {p K : ℕ}
    {ν : Fin K → Measure (EuclideanSpace ℝ (Fin p))} [∀ k, IsProbabilityMeasure (ν k)]
    (hν : ∀ k, Integrable id (ν k)) (k l : Fin K) (x y : EuclideanSpace ℝ (Fin p)) :
    centeredKernel ν linearKernel k l x y =
      (x - ∫ x', x' ∂(ν k)) - (y - ∫ y', y' ∂(ν l)) := by
  rw [centeredKernel_def, linearKernel_def, pairKernelMean_linearKernel hν k l]; abel

/-- Left conditional expectation `condKernelLeft` for `linearKernel` equals `x - E[X_k]`. -/
theorem condKernelLeft_linearKernel {p K : ℕ}
    {ν : Fin K → Measure (EuclideanSpace ℝ (Fin p))} [∀ k, IsProbabilityMeasure (ν k)]
    (hν : ∀ k, Integrable id (ν k)) (k l : Fin K) (x : EuclideanSpace ℝ (Fin p)) :
    condKernelLeft ν linearKernel k l x = x - ∫ x', x' ∂(ν k) := by
  rw [condKernelLeft_def]; simp_rw [centeredKernel_linearKernel hν k l x]
  have hl_id : Integrable (fun y : EuclideanSpace ℝ (Fin p) ↦ y) (ν l) := hν l
  have hy : Integrable (fun y : EuclideanSpace ℝ (Fin p) ↦ y - ∫ x', x' ∂(ν l)) (ν l) :=
    hl_id.sub (integrable_const _)
  rw [integral_sub (integrable_const _) hy, integral_const, probReal_univ, one_smul,
    integral_sub hl_id (integrable_const _), integral_const, probReal_univ, one_smul,
    sub_self, sub_zero]

/-- Right conditional expectation `condKernelRight` for `linearKernel` equals `-(y - E[X_l])`. -/
theorem condKernelRight_linearKernel {p K : ℕ}
    {ν : Fin K → Measure (EuclideanSpace ℝ (Fin p))} [∀ k, IsProbabilityMeasure (ν k)]
    (hν : ∀ k, Integrable id (ν k)) (k l : Fin K) (y : EuclideanSpace ℝ (Fin p)) :
    condKernelRight ν linearKernel k l y = -(y - ∫ y', y' ∂(ν l)) := by
  rw [condKernelRight_eq_neg_condKernelLeft ν isAntisymmetricKernel_linearKernel k l y,
    condKernelLeft_linearKernel hν l k y]

/-- The degenerate Hoeffding remainder kernel of `linearKernel` vanishes identically everywhere. -/
theorem degenerateKernel_linearKernel_eq_zero {p K : ℕ}
    {ν : Fin K → Measure (EuclideanSpace ℝ (Fin p))} [∀ k, IsProbabilityMeasure (ν k)]
    (hν : ∀ k, Integrable id (ν k)) (k l : Fin K) (x y : EuclideanSpace ℝ (Fin p)) :
    degenerateKernel ν linearKernel k l x y = 0 := by
  rw [degenerateKernel_def, centeredKernel_linearKernel hν k l x y,
    condKernelLeft_linearKernel hν k l x, condKernelRight_linearKernel hν k l y]; abel

/-- The finite-sample U-statistic remainder of `linearKernel` vanishes identically everywhere. -/
theorem uStatRemainder_linearKernel_eq_zero {p K : ℕ} (nk : Fin K → ℕ)
    {ν : Fin K → Measure (EuclideanSpace ℝ (Fin p))} [∀ k, IsProbabilityMeasure (ν k)]
    (hν : ∀ k, Integrable id (ν k)) (Y : MultiSampleSpace p K nk) (k l : Fin K) :
    uStatRemainder nk ν linearKernel Y k l = 0 := by
  rw [uStatRemainder_def]
  simp_rw [degenerateKernel_linearKernel_eq_zero hν k l, Finset.sum_const_zero, smul_zero]

/-- Under location shifts `shiftedMeasure ν₀ (a r)` of an integrable base measure `ν₀`,
`pairKernelMean` for `linearKernel` equals `a k - a l`. -/
theorem pairKernelMean_shifted_linearKernel {p K : ℕ}
    {ν₀ : Measure (EuclideanSpace ℝ (Fin p))} [IsProbabilityMeasure ν₀]
    (hν₀ : Integrable id ν₀) (a : Fin K → EuclideanSpace ℝ (Fin p)) (k l : Fin K) :
    pairKernelMean (fun r ↦ shiftedMeasure ν₀ (a r)) linearKernel k l = a k - a l := by
  rw [pairKernelMean_shiftedMeasure]
  have hpt : (fun z : EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin p) ↦
      linearKernel (a k + z.1) (a l + z.2)) = fun z ↦ (a k - a l) + (z.1 - z.2) := by
    ext z u; simp [linearKernel_def]; ring
  have h1 : Integrable (fun z : EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin p) ↦ z.1)
      (ν₀.prod ν₀) := hν₀.comp_fst ν₀
  have h2 : Integrable (fun z : EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin p) ↦ z.2)
      (ν₀.prod ν₀) := hν₀.comp_snd ν₀
  have h12 : Integrable (fun z : EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin p) ↦ z.1 - z.2)
      (ν₀.prod ν₀) := h1.sub h2
  rw [hpt, integral_add (integrable_const _) h12, integral_const, probReal_univ, one_smul,
    integral_sub h1 h2, integral_prod _ h1, integral_prod _ h2]
  simp [integral_const, probReal_univ]

/-- Weighted sum of shifted `linearKernel` pairwise means equals `a k - ∑ l, lam l • a l` when
`∑ l, lam l = 1`. -/
theorem weighted_sum_pairKernelMean_shifted_linearKernel {p K : ℕ}
    {ν₀ : Measure (EuclideanSpace ℝ (Fin p))} [IsProbabilityMeasure ν₀]
    (hν₀ : Integrable id ν₀) (a : Fin K → EuclideanSpace ℝ (Fin p))
    {lam : Fin K → ℝ} (hsum : ∑ l : Fin K, lam l = 1) (k : Fin K) :
    ∑ l : Fin K, lam l • pairKernelMean (fun r ↦ shiftedMeasure ν₀ (a r)) linearKernel k l =
      a k - ∑ l : Fin K, lam l • a l := by
  simp_rw [pairKernelMean_shifted_linearKernel hν₀ a k, smul_sub, Finset.sum_sub_distrib,
    ← Finset.sum_smul, hsum, one_smul]

/-- Weighted variance identity for shifted `linearKernel` asymptotic expectations when
`∑ l, lam l = 1`. -/
theorem sum_lam_norm_sq_pairKernelMean_shifted_linearKernel {p K : ℕ}
    {ν₀ : Measure (EuclideanSpace ℝ (Fin p))} [IsProbabilityMeasure ν₀]
    (hν₀ : Integrable id ν₀) (a : Fin K → EuclideanSpace ℝ (Fin p))
    {lam : Fin K → ℝ} (hsum : ∑ l : Fin K, lam l = 1) :
    ∑ k : Fin K, lam k *
        ‖∑ l : Fin K, lam l •
          pairKernelMean (fun r ↦ shiftedMeasure ν₀ (a r)) linearKernel k l‖ ^ 2 =
      (1 / 2 : ℝ) * ∑ k : Fin K, ∑ l : Fin K, lam k * lam l * ‖a k - a l‖ ^ 2 := by
  set abar : EuclideanSpace ℝ (Fin p) := ∑ s : Fin K, lam s • a s
  set d : Fin K → EuclideanSpace ℝ (Fin p) := fun k ↦ a k - abar
  simp_rw [weighted_sum_pairKernelMean_shifted_linearKernel hν₀ a hsum]
  change ∑ k : Fin K, lam k * ‖d k‖ ^ 2 = _
  have hdiff : ∀ k l : Fin K, a k - a l = d k - d l := fun k l ↦ by dsimp [d]; abel
  have hd_sum : ∑ k : Fin K, lam k • d k = 0 := by
    dsimp [d]
    simp_rw [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hsum, one_smul]
    exact sub_self abar
  have hexp : ∑ k : Fin K, ∑ l : Fin K, lam k * lam l * ‖a k - a l‖ ^ 2 =
      2 * ∑ k : Fin K, lam k * ‖d k‖ ^ 2 := by
    simp_rw [hdiff, norm_sub_sq_real]
    have h1 : (∑ k : Fin K, ∑ l : Fin K,
        lam k * lam l * (‖d k‖ ^ 2 - 2 * ⟪d k, d l⟫ + ‖d l‖ ^ 2)) =
        (∑ k : Fin K, ∑ l : Fin K, lam k * lam l * ‖d k‖ ^ 2) -
        2 * (∑ k : Fin K, ∑ l : Fin K, lam k * lam l * ⟪d k, d l⟫) +
        (∑ k : Fin K, ∑ l : Fin K, lam k * lam l * ‖d l‖ ^ 2) := by
      simp_rw [mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.mul_sum]
      congr 2; exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring
    have hs1 : ∑ k : Fin K, ∑ l : Fin K, lam k * lam l * ‖d k‖ ^ 2 =
        ∑ k : Fin K, lam k * ‖d k‖ ^ 2 := Finset.sum_congr rfl fun k _ ↦ by
      rw [show (∑ l : Fin K, lam k * lam l * ‖d k‖ ^ 2) =
        (∑ l : Fin K, lam l) * (lam k * ‖d k‖ ^ 2) by
        rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring, hsum, one_mul]
    have hs2 : ∑ k : Fin K, ∑ l : Fin K, lam k * lam l * ‖d l‖ ^ 2 =
        ∑ l : Fin K, lam l * ‖d l‖ ^ 2 := by
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [show (∑ k : Fin K, lam k * lam l * ‖d l‖ ^ 2) =
        (∑ k : Fin K, lam k) * (lam l * ‖d l‖ ^ 2) by
        rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring, hsum, one_mul]
    have hcross : ∑ k : Fin K, ∑ l : Fin K, lam k * lam l * ⟪d k, d l⟫ = 0 := by
      have hin : ⟪∑ k : Fin K, lam k • d k, ∑ l : Fin K, lam l • d l⟫ =
          ∑ k : Fin K, ∑ l : Fin K, lam k * lam l * ⟪d k, d l⟫ := by
        simp_rw [sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right, mul_assoc]
      rw [← hin, hd_sum, inner_zero_left]
    rw [h1, hs1, hs2, hcross]; ring
  rw [hexp]; ring

/-- Pairwise squared-norm bound on `pairKernelMean` for shifted `linearKernel` in terms of the sum
of squared group-drift norms. -/
theorem norm_pairKernelMean_shifted_linearKernel_sq_le {p K : ℕ}
    {ν₀ : Measure (EuclideanSpace ℝ (Fin p))} [IsProbabilityMeasure ν₀]
    (hν₀ : Integrable id ν₀) (a : Fin K → EuclideanSpace ℝ (Fin p))
    {lam : Fin K → ℝ} (hsum : ∑ s : Fin K, lam s = 1) (k l : Fin K) :
    ‖pairKernelMean (fun r ↦ shiftedMeasure ν₀ (a r)) linearKernel k l‖ ^ 2 ≤
      2 * ∑ r : Fin K,
        ‖∑ s : Fin K, lam s •
          pairKernelMean (fun q ↦ shiftedMeasure ν₀ (a q)) linearKernel r s‖ ^ 2 := by
  set d : Fin K → EuclideanSpace ℝ (Fin p) := fun r ↦
    ∑ s : Fin K, lam s • pairKernelMean (fun q ↦ shiftedMeasure ν₀ (a q)) linearKernel r s
  by_cases hkl : k = l
  · subst hkl
    rw [pairKernelMean_shifted_linearKernel hν₀ a k k, sub_self, norm_zero, zero_pow two_ne_zero]
    exact mul_nonneg zero_le_two (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  · have hdiff : pairKernelMean (fun r ↦ shiftedMeasure ν₀ (a r)) linearKernel k l = d k - d l := by
      dsimp [d]
      rw [pairKernelMean_shifted_linearKernel hν₀ a k l,
        weighted_sum_pairKernelMean_shifted_linearKernel hν₀ a hsum k,
        weighted_sum_pairKernelMean_shifted_linearKernel hν₀ a hsum l]; abel
    have hpara : ‖d k - d l‖ ^ 2 ≤ 2 * (‖d k‖ ^ 2 + ‖d l‖ ^ 2) := by
      linarith [sq_nonneg ‖d k + d l‖, parallelogram_law_with_norm ℝ (d k) (d l)]
    have hpair_le : ‖d k‖ ^ 2 + ‖d l‖ ^ 2 ≤ ∑ r : Fin K, ‖d r‖ ^ 2 := by
      calc ‖d k‖ ^ 2 + ‖d l‖ ^ 2
        _ = ∑ r ∈ ({k, l} : Finset (Fin K)), ‖d r‖ ^ 2 :=
            (Finset.sum_pair (f := fun r ↦ ‖d r‖ ^ 2) hkl).symm
        _ ≤ ∑ r : Fin K, ‖d r‖ ^ 2 :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ ↦ sq_nonneg _
    rw [hdiff]
    exact hpara.trans (mul_le_mul_of_nonneg_left hpair_le zero_le_two)

/-- Weighted-sum bound on `‖pairKernelMean ... linearKernel k l‖²` when `∀ r, c ≤ lam r`. -/
theorem norm_pairKernelMean_shifted_linearKernel_sq_le_weighted {p K : ℕ}
    {ν₀ : Measure (EuclideanSpace ℝ (Fin p))} [IsProbabilityMeasure ν₀]
    (hν₀ : Integrable id ν₀) (a : Fin K → EuclideanSpace ℝ (Fin p))
    {lam : Fin K → ℝ} {c : ℝ} (hc : 0 < c) (hlam_ge : ∀ r, c ≤ lam r)
    (hsum : ∑ s : Fin K, lam s = 1) (k l : Fin K) :
    ‖pairKernelMean (fun r ↦ shiftedMeasure ν₀ (a r)) linearKernel k l‖ ^ 2 ≤
      2 * c⁻¹ * ∑ r : Fin K, lam r *
        ‖∑ s : Fin K, lam s •
          pairKernelMean (fun q ↦ shiftedMeasure ν₀ (a q)) linearKernel r s‖ ^ 2 := by
  refine (norm_pairKernelMean_shifted_linearKernel_sq_le hν₀ a hsum k l).trans ?_
  have hle : c * ∑ r : Fin K, ‖∑ s : Fin K, lam s •
      pairKernelMean (fun q ↦ shiftedMeasure ν₀ (a q)) linearKernel r s‖ ^ 2 ≤
      ∑ r : Fin K, lam r * ‖∑ s : Fin K, lam s •
        pairKernelMean (fun q ↦ shiftedMeasure ν₀ (a q)) linearKernel r s‖ ^ 2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun r _ ↦ mul_le_mul_of_nonneg_right (hlam_ge r) (sq_nonneg _)
  have h2 := mul_le_mul_of_nonneg_left hle (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2)
    (inv_nonneg.mpr hc.le))
  rwa [← mul_assoc, mul_assoc (2 : ℝ) c⁻¹ c, inv_mul_cancel₀ hc.ne', mul_one] at h2

/-- Under the alternative `¬ NullLocationHyp ν₀ a` and positive weights summing to `1`, at least
one group has a nonzero asymptotic `linearKernel` rank expectation. -/
theorem exists_ne_zero_linearKernel_under_alt {p K : ℕ}
    {ν₀ : Measure (EuclideanSpace ℝ (Fin p))} [IsProbabilityMeasure ν₀]
    (hν₀ : Integrable id ν₀) {a : Fin K → EuclideanSpace ℝ (Fin p)}
    {lam : Fin K → ℝ} (hlam_pos : ∀ k, 0 < lam k) (hsum : ∑ k : Fin K, lam k = 1)
    (halt : ¬ NullLocationHyp ν₀ a) :
    ∃ k : Fin K,
      ∑ l : Fin K, lam l •
        pairKernelMean (fun r ↦ shiftedMeasure ν₀ (a r)) linearKernel k l ≠ 0 := by
  rw [nullLocationHyp_def] at halt; push Not at halt
  obtain ⟨k₀, l₀, hne⟩ := halt
  have hpos_rhs : 0 < (1 / 2 : ℝ) * ∑ k : Fin K, ∑ l : Fin K, lam k * lam l * ‖a k - a l‖ ^ 2 := by
    refine mul_pos (by norm_num) (Finset.sum_pos'
      (fun k _ ↦ Finset.sum_nonneg fun l _ ↦
        mul_nonneg (mul_nonneg (hlam_pos k).le (hlam_pos l).le) (sq_nonneg _))
      ⟨k₀, Finset.mem_univ k₀, Finset.sum_pos'
        (fun l _ ↦ mul_nonneg (mul_nonneg (hlam_pos k₀).le (hlam_pos l).le) (sq_nonneg _))
        ⟨l₀, Finset.mem_univ l₀, mul_pos (mul_pos (hlam_pos k₀) (hlam_pos l₀))
          (pow_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne)) 2)⟩⟩)
  rw [← sum_lam_norm_sq_pairKernelMean_shifted_linearKernel hν₀ a hsum] at hpos_rhs
  by_contra hall; push Not at hall
  simp_rw [hall, norm_zero, zero_pow two_ne_zero, mul_zero, Finset.sum_const_zero] at hpos_rhs
  exact lt_irrefl 0 hpos_rhs

end LinearKernel

/-! ### 3. Spatial Sign Kernel (`h(x, y) = (x - y) / ‖x - y‖`) -/

section SpatialSignKernel

/-- Spatial sign two-sample kernel `(x - y) / ‖x - y‖` with `0` on the diagonal `x = y`. -/
def spatialSignKernel {p : ℕ} (x y : EuclideanSpace ℝ (Fin p)) : EuclideanSpace ℝ (Fin p) :=
  if x = y then 0 else ‖x - y‖⁻¹ • (x - y)

/-- Definitional unfolding of `spatialSignKernel`. -/
theorem spatialSignKernel_def {p : ℕ} (x y : EuclideanSpace ℝ (Fin p)) :
    spatialSignKernel x y = if x = y then 0 else ‖x - y‖⁻¹ • (x - y) := by rfl

@[simp]
theorem spatialSignKernel_self {p : ℕ} (x : EuclideanSpace ℝ (Fin p)) :
    spatialSignKernel x x = 0 := by
  rw [spatialSignKernel_def]; split_ifs with h <;> [rfl; exact absurd rfl h]

private lemma spatialSignKernel_eq_inv_norm_smul {p : ℕ} (x y : EuclideanSpace ℝ (Fin p)) :
    spatialSignKernel x y = ‖x - y‖⁻¹ • (x - y) := by
  rw [spatialSignKernel_def]; split_ifs with h <;> simp [h]

/-- Translation invariance `spatialSignKernel x y = spatialSignKernel (x - y) 0`. -/
theorem spatialSignKernel_sub_eq {p : ℕ} (x y : EuclideanSpace ℝ (Fin p)) :
    spatialSignKernel x y = spatialSignKernel (x - y) 0 := by
  rw [spatialSignKernel_eq_inv_norm_smul, spatialSignKernel_eq_inv_norm_smul, sub_zero]

/-- `spatialSignKernel` is antisymmetric. -/
theorem isAntisymmetricKernel_spatialSignKernel {p : ℕ} :
    IsAntisymmetricKernel (@spatialSignKernel p) := by
  rw [isAntisymmetricKernel_def]; intro x y
  rw [spatialSignKernel_eq_inv_norm_smul, spatialSignKernel_eq_inv_norm_smul,
    norm_sub_rev y x, ← smul_neg, neg_sub]

/-- Off the diagonal `x ≠ y`, `spatialSignKernel x y` has unit Euclidean norm. -/
theorem norm_spatialSignKernel_eq_one_of_ne {p : ℕ} {x y : EuclideanSpace ℝ (Fin p)}
    (hxy : x ≠ y) :
    ‖spatialSignKernel x y‖ = 1 := by
  rw [spatialSignKernel_eq_inv_norm_smul, norm_smul,
    Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hxy))]

/-- Uniform norm bound `‖spatialSignKernel x y‖ ≤ 1` for all `x, y`. -/
theorem norm_spatialSignKernel_le_one {p : ℕ} (x y : EuclideanSpace ℝ (Fin p)) :
    ‖spatialSignKernel x y‖ ≤ 1 := by
  by_cases hxy : x = y
  · subst hxy; simp
  · exact (norm_spatialSignKernel_eq_one_of_ne hxy).le

/-- Borel measurability of `spatialSignKernel` on the product space. -/
@[fun_prop]
theorem measurable_spatialSignKernel {p : ℕ} :
    Measurable (fun z : EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin p) ↦
      spatialSignKernel z.1 z.2) := by
  simp_rw [spatialSignKernel_eq_inv_norm_smul]
  exact ((continuous_fst.sub continuous_snd).norm.measurable.inv).smul
    (continuous_fst.sub continuous_snd).measurable

/-- Because `spatialSignKernel` is bounded by `1`, it belongs to `L^q(μ₁ × μ₂)` for every
`q : ℝ≥0∞` and all finite measures `μ₁, μ₂` without any moment assumptions. -/
theorem memLp_spatialSignKernel {p : ℕ}
    (μ₁ μ₂ : Measure (EuclideanSpace ℝ (Fin p))) [IsFiniteMeasure μ₁] [IsFiniteMeasure μ₂]
    (q : ℝ≥0∞) :
    MemLp (fun z : EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin p) ↦
      spatialSignKernel z.1 z.2) q (μ₁.prod μ₂) :=
  MemLp.of_bound measurable_spatialSignKernel.aestronglyMeasurable 1
    (Eventually.of_forall fun z ↦ norm_spatialSignKernel_le_one z.1 z.2)

/-- Uniform bound `‖pairKernelMean ν spatialSignKernel k l‖ ≤ 1` under probability measures. -/
theorem norm_pairKernelMean_spatialSignKernel_le_one {p K : ℕ}
    (ν : Fin K → Measure (EuclideanSpace ℝ (Fin p))) [∀ k, IsProbabilityMeasure (ν k)]
    (k l : Fin K) :
    ‖pairKernelMean ν spatialSignKernel k l‖ ≤ 1 := by
  rw [pairKernelMean_def]
  have hb := norm_integral_le_of_norm_le_const (μ := (ν k).prod (ν l)) (C := 1)
    (Eventually.of_forall fun z ↦ norm_spatialSignKernel_le_one z.1 z.2)
  simpa [probReal_univ] using hb

/-- Pointwise bound `‖degenerateKernel ν spatialSignKernel k l x y‖ ≤ 4`. -/
theorem norm_degenerateKernel_spatialSignKernel_le {p K : ℕ}
    (ν : Fin K → Measure (EuclideanSpace ℝ (Fin p))) [∀ k, IsProbabilityMeasure (ν k)]
    (k l : Fin K) (x y : EuclideanSpace ℝ (Fin p)) :
    ‖degenerateKernel ν spatialSignKernel k l x y‖ ≤ 4 := by
  have hint_l : Integrable (fun y' ↦ spatialSignKernel x y') (ν l) :=
    memLp_one_iff_integrable.mp <| MemLp.of_bound
      (measurable_spatialSignKernel.comp
        (measurable_const.prodMk measurable_id)).aestronglyMeasurable
      1 (Eventually.of_forall fun y' ↦ norm_spatialSignKernel_le_one x y')
  have hint_r : Integrable (fun x' ↦ spatialSignKernel x' y) (ν k) :=
    memLp_one_iff_integrable.mp <| MemLp.of_bound
      (measurable_spatialSignKernel.comp
        (measurable_id.prodMk measurable_const)).aestronglyMeasurable
      1 (Eventually.of_forall fun x' ↦ norm_spatialSignKernel_le_one x' y)
  have hl_eq : condKernelLeft ν spatialSignKernel k l x =
      (∫ y', spatialSignKernel x y' ∂(ν l)) - pairKernelMean ν spatialSignKernel k l := by
    rw [condKernelLeft_def]; simp_rw [centeredKernel_def]
    rw [integral_sub hint_l (integrable_const _), integral_const, probReal_univ, one_smul]
  have hr_eq : condKernelRight ν spatialSignKernel k l y =
      (∫ x', spatialSignKernel x' y ∂(ν k)) - pairKernelMean ν spatialSignKernel k l := by
    rw [condKernelRight_def]; simp_rw [centeredKernel_def]
    rw [integral_sub hint_r (integrable_const _), integral_const, probReal_univ, one_smul]
  have hdeg : degenerateKernel ν spatialSignKernel k l x y =
      (spatialSignKernel x y - ∫ y', spatialSignKernel x y' ∂(ν l)) +
        (pairKernelMean ν spatialSignKernel k l - ∫ x', spatialSignKernel x' y ∂(ν k)) := by
    rw [degenerateKernel_def, centeredKernel_def, hl_eq, hr_eq]; abel
  have hb1 : ‖∫ y', spatialSignKernel x y' ∂(ν l)‖ ≤ 1 := by
    have hb := norm_integral_le_of_norm_le_const (μ := ν l) (C := 1)
      (Eventually.of_forall fun y' ↦ norm_spatialSignKernel_le_one x y')
    simpa [probReal_univ] using hb
  have hb2 : ‖∫ x', spatialSignKernel x' y ∂(ν k)‖ ≤ 1 := by
    have hb := norm_integral_le_of_norm_le_const (μ := ν k) (C := 1)
      (Eventually.of_forall fun x' ↦ norm_spatialSignKernel_le_one x' y)
    simpa [probReal_univ] using hb
  have hb3 := norm_spatialSignKernel_le_one x y
  have hb4 := norm_pairKernelMean_spatialSignKernel_le_one ν k l
  rw [hdeg]
  calc ‖(spatialSignKernel x y - ∫ y', spatialSignKernel x y' ∂(ν l)) +
        (pairKernelMean ν spatialSignKernel k l - ∫ x', spatialSignKernel x' y ∂(ν k))‖
    _ ≤ (‖spatialSignKernel x y‖ + ‖∫ y', spatialSignKernel x y' ∂(ν l)‖) +
        (‖pairKernelMean ν spatialSignKernel k l‖ + ‖∫ x', spatialSignKernel x' y ∂(ν k)‖) :=
      (norm_add_le _ _).trans (add_le_add (norm_sub_le _ _) (norm_sub_le _ _))
    _ ≤ 4 := by linarith

/-- Uniform second-moment bound `∫ ‖degenerateKernel ν spatialSignKernel k l‖² ≤ 16`. -/
theorem integral_norm_sq_degenerateKernel_spatialSignKernel_le {p K : ℕ}
    (ν : Fin K → Measure (EuclideanSpace ℝ (Fin p))) [∀ k, IsProbabilityMeasure (ν k)]
    (k l : Fin K) :
    ∫ z : EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin p),
      ‖degenerateKernel ν spatialSignKernel k l z.1 z.2‖ ^ 2 ∂((ν k).prod (ν l)) ≤ 16 := by
  have hle : ∀ z : EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin p),
      ‖‖degenerateKernel ν spatialSignKernel k l z.1 z.2‖ ^ 2‖ ≤ 16 := fun z ↦ by
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    nlinarith [norm_degenerateKernel_spatialSignKernel_le ν k l z.1 z.2,
      norm_nonneg (degenerateKernel ν spatialSignKernel k l z.1 z.2)]
  have hb := norm_integral_le_of_norm_le_const (μ := (ν k).prod (ν l)) (C := 16) (ae_of_all _ hle)
  exact (le_abs_self _).trans (by simpa [probReal_univ] using hb)

/-- Exact pointwise nonnegativity of the symmetrized spatial-sign inner product
`⟪spatialSignKernel (u + w) 0 + spatialSignKernel (u - w) 0, u⟫ ≥ 0` for all `u, w`. -/
theorem spatialSignKernel_symm_inner_nonneg {p : ℕ} (u w : EuclideanSpace ℝ (Fin p)) :
    0 ≤ ⟪spatialSignKernel (u + w) 0 + spatialSignKernel (u - w) 0, u⟫ := by
  by_cases hu : u = 0
  · subst hu; simp
  have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu
  by_cases hp : u + w = 0
  · rw [eq_neg_of_add_eq_zero_right hp, add_neg_cancel, spatialSignKernel_self, zero_add,
      show u - -u = (2 : ℝ) • u by rw [sub_neg_eq_add, two_smul],
      spatialSignKernel_eq_inv_norm_smul, sub_zero, norm_smul, Real.norm_of_nonneg zero_le_two,
      real_inner_smul_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
    positivity
  by_cases hm : u - w = 0
  · rw [(sub_eq_zero.mp hm).symm, sub_self, spatialSignKernel_self, add_zero,
      show u + u = (2 : ℝ) • u from (two_smul ℝ u).symm,
      spatialSignKernel_eq_inv_norm_smul, sub_zero, norm_smul, Real.norm_of_nonneg zero_le_two,
      real_inner_smul_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
    positivity
  rw [inner_add_left, spatialSignKernel_eq_inv_norm_smul, spatialSignKernel_eq_inv_norm_smul,
    sub_zero, sub_zero, real_inner_smul_left, real_inner_smul_left,
    inner_add_left, inner_sub_left, real_inner_self_eq_norm_sq]
  set rp : ℝ := ‖u + w‖; set rm : ℝ := ‖u - w‖
  set b : ℝ := ‖u‖ ^ 2; set a : ℝ := ⟪w, u⟫; set c : ℝ := ‖w‖ ^ 2
  have hrp_pos : 0 < rp := norm_pos_iff.mpr hp
  have hrm_pos : 0 < rm := norm_pos_iff.mpr hm
  have hrp_sq : rp ^ 2 = b + 2 * a + c := by
    dsimp [rp, b, a, c]; rw [norm_add_sq_real, real_inner_comm u w]
  have hrm_sq : rm ^ 2 = b - 2 * a + c := by
    dsimp [rm, b, a, c]; rw [norm_sub_sq_real, real_inner_comm u w]
  have hcs : a ^ 2 ≤ b * c := by
    dsimp [a, b, c]
    have h2 : |⟪w, u⟫| ^ 2 ≤ (‖w‖ * ‖u‖) ^ 2 :=
      pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm w u) 2
    rw [sq_abs] at h2; nlinarith
  rw [show rp⁻¹ * (b + a) + rm⁻¹ * (b - a) = ((b + a) * rm + (b - a) * rp) / (rp * rm) by
    field_simp [hrp_pos.ne', hrm_pos.ne']]
  refine div_nonneg ?_ (mul_pos hrp_pos hrm_pos).le
  by_cases ha_top : b < a
  · have ha_pos : 0 < a := (sq_pos_of_pos hu_pos).trans ha_top
    have hid : ((a + b) * rm) ^ 2 - ((a - b) * rp) ^ 2 = 4 * a * (b * c - a ^ 2) := by
      rw [mul_pow, mul_pow, hrm_sq, hrp_sq]; ring
    have hle : (a - b) * rp ≤ (a + b) * rm := by
      nlinarith [mul_nonneg (sub_nonneg.mpr ha_top.le) hrp_pos.le,
        mul_pos (add_pos ha_pos (sq_pos_of_pos hu_pos)) hrm_pos]
    linarith
  · by_cases ha_bot : a < -b
    · have hna_pos : 0 < -a := by linarith [sq_pos_of_pos hu_pos]
      have hid : ((-a + b) * rp) ^ 2 - ((-a - b) * rm) ^ 2 = 4 * (-a) * (b * c - a ^ 2) := by
        rw [mul_pow, mul_pow, hrp_sq, hrm_sq]; ring
      have hle : (-a - b) * rm ≤ (-a + b) * rp := by
        nlinarith [mul_nonneg (by linarith : 0 ≤ -a - b) hrm_pos.le,
          mul_pos (add_pos hna_pos (sq_pos_of_pos hu_pos)) hrp_pos]
      linarith
    · push Not at ha_top ha_bot
      have hba1 : 0 ≤ b + a := by linarith
      have hba2 : 0 ≤ b - a := by linarith
      positivity

/-- Strict lower bound `‖u‖ ≤ ⟪spatialSignKernel (u + w) 0 + spatialSignKernel (u - w) 0, u⟫`
whenever `‖w‖ < ‖u‖`. -/
theorem spatialSignKernel_symm_inner_ge_norm_of_lt {p : ℕ}
    {u w : EuclideanSpace ℝ (Fin p)} (hw : ‖w‖ < ‖u‖) :
    ‖u‖ ≤ ⟪spatialSignKernel (u + w) 0 + spatialSignKernel (u - w) 0, u⟫ := by
  have hu_pos : 0 < ‖u‖ := (norm_nonneg w).trans_lt hw
  have hrp_pos : 0 < ‖u + w‖ := by
    have h1 := norm_sub_norm_le u (-w); rw [sub_neg_eq_add, norm_neg] at h1; linarith
  have hrm_pos : 0 < ‖u - w‖ := by linarith [norm_sub_norm_le u w]
  have hrp_lt : ‖u + w‖ ≤ 2 * ‖u‖ := by linarith [norm_add_le u w]
  have hrm_lt : ‖u - w‖ ≤ 2 * ‖u‖ := by linarith [norm_sub_le u w]
  have habs := abs_lt.mp <| calc |⟪w, u⟫| ≤ ‖w‖ * ‖u‖ := abs_real_inner_le_norm w u
    _ < ‖u‖ * ‖u‖ := mul_lt_mul_of_pos_right hw hu_pos
    _ = ‖u‖ ^ 2 := (sq ‖u‖).symm
  rw [inner_add_left, spatialSignKernel_eq_inv_norm_smul, spatialSignKernel_eq_inv_norm_smul,
    sub_zero, sub_zero, real_inner_smul_left, real_inner_smul_left,
    inner_add_left, inner_sub_left, real_inner_self_eq_norm_sq]
  have hsum_ge : (2 * ‖u‖)⁻¹ * (‖u‖ ^ 2 + ⟪w, u⟫) + (2 * ‖u‖)⁻¹ * (‖u‖ ^ 2 - ⟪w, u⟫) ≤
      ‖u + w‖⁻¹ * (‖u‖ ^ 2 + ⟪w, u⟫) + ‖u - w‖⁻¹ * (‖u‖ ^ 2 - ⟪w, u⟫) :=
    add_le_add (mul_le_mul_of_nonneg_right (inv_anti₀ hrp_pos hrp_lt) (by linarith))
      (mul_le_mul_of_nonneg_right (inv_anti₀ hrm_pos hrm_lt) (by linarith))
  have hlhs : (2 * ‖u‖)⁻¹ * (‖u‖ ^ 2 + ⟪w, u⟫) + (2 * ‖u‖)⁻¹ * (‖u‖ ^ 2 - ⟪w, u⟫) = ‖u‖ := by
    field_simp [hu_pos.ne']; ring
  linarith

private lemma exists_ball_measure_pos {p : ℕ}
    (ν₀ : Measure (EuclideanSpace ℝ (Fin p))) [IsProbabilityMeasure ν₀] {r : ℝ} (hr : 0 < r) :
    ∃ x₀ : EuclideanSpace ℝ (Fin p), 0 < ν₀.real (Metric.ball x₀ r) := by
  let s := TopologicalSpace.denseSeq (EuclideanSpace ℝ (Fin p))
  have hcov : (⋃ n : ℕ, Metric.ball (s n) r) = Set.univ := Set.ext fun x ↦ by
    simp only [Set.mem_iUnion, Metric.mem_ball, Set.mem_univ, iff_true]
    exact (TopologicalSpace.denseRange_denseSeq _).exists_dist_lt x hr
  have hnot : ¬ ∀ n : ℕ, ν₀ (Metric.ball (s n) r) = 0 := fun hall ↦ by
    have hu := measure_iUnion_null hall; rw [hcov, measure_univ] at hu; exact one_ne_zero hu
  push Not at hnot; obtain ⟨n, hn⟩ := hnot
  exact ⟨s n, ENNReal.toReal_pos hn (measure_ne_top ν₀ _)⟩

private lemma two_mul_spatialSignKernel_inner_eq {p : ℕ}
    (ν₀ : Measure (EuclideanSpace ℝ (Fin p))) [IsProbabilityMeasure ν₀]
    (b₁ b₂ : EuclideanSpace ℝ (Fin p)) :
    2 * ⟪∫ z : EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin p),
          spatialSignKernel (b₁ + z.1) (b₂ + z.2) ∂(ν₀.prod ν₀), b₁ - b₂⟫ =
      ∫ z : EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin p),
        ⟪spatialSignKernel ((b₁ - b₂) + (z.1 - z.2)) 0 +
          spatialSignKernel ((b₁ - b₂) - (z.1 - z.2)) 0, b₁ - b₂⟫ ∂(ν₀.prod ν₀) := by
  set u := b₁ - b₂
  let f₁ : EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p) :=
    fun z ↦ spatialSignKernel (b₁ + z.1) (b₂ + z.2)
  let f₂ : EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p) :=
    fun z ↦ spatialSignKernel (b₁ + z.2) (b₂ + z.1)
  have hf₁_int : Integrable f₁ (ν₀.prod ν₀) := memLp_one_iff_integrable.mp <| MemLp.of_bound
    (measurable_spatialSignKernel.comp
      ((continuous_const.add continuous_fst).prodMk
        (continuous_const.add continuous_snd)).measurable).aestronglyMeasurable
    1 (Eventually.of_forall fun _ ↦ norm_spatialSignKernel_le_one _ _)
  have hf₂_int : Integrable f₂ (ν₀.prod ν₀) := hf₁_int.swap
  have hswap : ∫ z, f₂ z ∂(ν₀.prod ν₀) = ∫ z, f₁ z ∂(ν₀.prod ν₀) := integral_prod_swap f₁
  have hf₁_eq : ∀ z, f₁ z = spatialSignKernel (u + (z.1 - z.2)) 0 := fun z ↦ by
    dsimp [f₁, u]; rw [spatialSignKernel_sub_eq]; congr 1; abel
  have hf₂_eq : ∀ z, f₂ z = spatialSignKernel (u - (z.1 - z.2)) 0 := fun z ↦ by
    dsimp [f₂, u]; rw [spatialSignKernel_sub_eq]; congr 1; abel
  simp_rw [← hf₁_eq, ← hf₂_eq]
  have hin : (fun z ↦ ⟪f₁ z + f₂ z, u⟫) = fun z ↦ (innerSL ℝ u) ((f₁ + f₂) z) :=
    funext fun z ↦ real_inner_comm u (f₁ z + f₂ z)
  rw [hin, (innerSL ℝ u).integral_comp_comm (hf₁_int.add hf₂_int),
    integral_add' hf₁_int hf₂_int, hswap]
  change 2 * ⟪∫ z, f₁ z ∂(ν₀.prod ν₀), u⟫ =
    ⟪u, (∫ z, f₁ z ∂(ν₀.prod ν₀)) + ∫ z, f₁ z ∂(ν₀.prod ν₀)⟫
  rw [inner_add_right, real_inner_comm u]; ring

/-- Nonnegativity of `⟪E[spatialSignKernel(b₁ + X, b₂ + Y)], b₁ - b₂⟫` for every probability
measure `ν₀` and all shifts `b₁, b₂`. -/
theorem spatialSignKernel_inner_nonneg {p : ℕ}
    (ν₀ : Measure (EuclideanSpace ℝ (Fin p))) [IsProbabilityMeasure ν₀]
    (b₁ b₂ : EuclideanSpace ℝ (Fin p)) :
    0 ≤ ⟪∫ z : EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin p),
          spatialSignKernel (b₁ + z.1) (b₂ + z.2) ∂(ν₀.prod ν₀), b₁ - b₂⟫ := by
  have hnn : 0 ≤ ∫ z : EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin p),
      ⟪spatialSignKernel ((b₁ - b₂) + (z.1 - z.2)) 0 +
        spatialSignKernel ((b₁ - b₂) - (z.1 - z.2)) 0, b₁ - b₂⟫ ∂(ν₀.prod ν₀) :=
    integral_nonneg fun z ↦ spatialSignKernel_symm_inner_nonneg (b₁ - b₂) (z.1 - z.2)
  linarith [two_mul_spatialSignKernel_inner_eq ν₀ b₁ b₂]

/-- Strict positivity `0 < ⟪E[spatialSignKernel(b₁ + X, b₂ + Y)], b₁ - b₂⟫` for every Borel
probability measure `ν₀` on `EuclideanSpace ℝ (Fin p)` and every distinct pair `b₁ ≠ b₂`. -/
theorem spatialSignKernel_inner_pos {p : ℕ}
    (ν₀ : Measure (EuclideanSpace ℝ (Fin p))) [IsProbabilityMeasure ν₀]
    {b₁ b₂ : EuclideanSpace ℝ (Fin p)} (hb : b₁ ≠ b₂) :
    0 < ⟪∫ z : EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin p),
          spatialSignKernel (b₁ + z.1) (b₂ + z.2) ∂(ν₀.prod ν₀), b₁ - b₂⟫ := by
  set u := b₁ - b₂
  have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hb)
  obtain ⟨x₀, hx₀⟩ := exists_ball_measure_pos ν₀ (half_pos hu_pos)
  let B := Metric.ball x₀ (‖u‖ / 2) ×ˢ Metric.ball x₀ (‖u‖ / 2)
  have hB_meas : MeasurableSet B :=
    Metric.isOpen_ball.measurableSet.prod Metric.isOpen_ball.measurableSet
  have hB_pos : 0 < (ν₀.prod ν₀).real B := by
    rw [measureReal_def, Measure.prod_prod, ENNReal.toReal_mul]; exact mul_pos hx₀ hx₀
  let g : EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin p) → ℝ :=
    fun z ↦ ⟪spatialSignKernel (u + (z.1 - z.2)) 0 + spatialSignKernel (u - (z.1 - z.2)) 0, u⟫
  have hg_meas : Measurable g := by
    have hm1 : Measurable (fun z : EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin p) ↦
        spatialSignKernel (u + (z.1 - z.2)) 0) :=
      measurable_spatialSignKernel.comp
        ((continuous_const.add (continuous_fst.sub continuous_snd)).prodMk
          continuous_const).measurable
    have hm2 : Measurable (fun z : EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin p) ↦
        spatialSignKernel (u - (z.1 - z.2)) 0) :=
      measurable_spatialSignKernel.comp
        ((continuous_const.sub (continuous_fst.sub continuous_snd)).prodMk
          continuous_const).measurable
    exact (continuous_id.inner continuous_const).measurable.comp (hm1.add hm2)
  have hg_int : Integrable g (ν₀.prod ν₀) := memLp_one_iff_integrable.mp <|
    MemLp.of_bound hg_meas.aestronglyMeasurable (2 * ‖u‖) (Eventually.of_forall fun z ↦ by
      rw [Real.norm_of_nonneg (spatialSignKernel_symm_inner_nonneg u (z.1 - z.2))]
      calc g z ≤ (‖spatialSignKernel (u + (z.1 - z.2)) 0‖ +
              ‖spatialSignKernel (u - (z.1 - z.2)) 0‖) * ‖u‖ :=
            (real_inner_le_norm _ _).trans
              (mul_le_mul_of_nonneg_right (norm_add_le _ _) hu_pos.le)
        _ ≤ (1 + 1) * ‖u‖ := mul_le_mul_of_nonneg_right
            (add_le_add (norm_spatialSignKernel_le_one _ _) (norm_spatialSignKernel_le_one _ _))
            hu_pos.le
        _ = 2 * ‖u‖ := by ring)
  have hg_ge : ∀ z ∈ B, ‖u‖ ≤ g z := by
    rintro ⟨x, y⟩ ⟨hx, hy⟩; rw [Metric.mem_ball] at hx hy
    refine spatialSignKernel_symm_inner_ge_norm_of_lt ?_
    rw [← dist_eq_norm]
    calc dist x y ≤ dist x x₀ + dist x₀ y := dist_triangle x x₀ y
      _ = dist x x₀ + dist y x₀ := by rw [dist_comm x₀ y]
      _ < ‖u‖ / 2 + ‖u‖ / 2 := add_lt_add hx hy
      _ = ‖u‖ := add_halves ‖u‖
  have hset_le : ∫ _z in B, (‖u‖ : ℝ) ∂(ν₀.prod ν₀) ≤ ∫ z in B, g z ∂(ν₀.prod ν₀) :=
    setIntegral_mono_on (integrableOn_const (measure_ne_top _ _)) hg_int.integrableOn hB_meas hg_ge
  have hB_le : ∫ z in B, g z ∂(ν₀.prod ν₀) ≤ ∫ z, g z ∂(ν₀.prod ν₀) :=
    setIntegral_le_integral hg_int (Eventually.of_forall fun z ↦
      spatialSignKernel_symm_inner_nonneg u (z.1 - z.2))
  rw [setIntegral_const, smul_eq_mul] at hset_le
  linarith [(mul_pos hB_pos hu_pos).trans_le (hset_le.trans hB_le),
    two_mul_spatialSignKernel_inner_eq ν₀ b₁ b₂]

/-- Pairwise location-separation property of `spatialSignKernel`: for every Borel probability
measure `ν₀` on `EuclideanSpace ℝ (Fin p)` and every `b₁ ≠ b₂`,
`∫ spatialSignKernel(b₁ + z.1, b₂ + z.2) d(ν₀ × ν₀) ≠ 0`. -/
theorem spatialSignKernel_shifted_integral_ne_zero {p : ℕ}
    (ν₀ : Measure (EuclideanSpace ℝ (Fin p))) [IsProbabilityMeasure ν₀]
    {b₁ b₂ : EuclideanSpace ℝ (Fin p)} (hb : b₁ ≠ b₂) :
    ∫ z : EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin p),
      spatialSignKernel (b₁ + z.1) (b₂ + z.2) ∂(ν₀.prod ν₀) ≠ 0 := fun hzero ↦ by
  have hpos := spatialSignKernel_inner_pos ν₀ hb
  rw [hzero, inner_zero_left] at hpos; exact lt_irrefl 0 hpos

/-- Under the alternative `¬ NullLocationHyp ν₀ a` and positive group weights `∀ k, 0 < lam k`,
at least one group has a nonzero asymptotic `spatialSignKernel` rank expectation, unconditionally
for every Borel probability measure `ν₀`. -/
theorem exists_ne_zero_spatialSignKernel_under_alt {p K : ℕ}
    (ν₀ : Measure (EuclideanSpace ℝ (Fin p))) [IsProbabilityMeasure ν₀]
    {a : Fin K → EuclideanSpace ℝ (Fin p)} {lam : Fin K → ℝ}
    (hlam_pos : ∀ k, 0 < lam k) (halt : ¬ NullLocationHyp ν₀ a) :
    ∃ k : Fin K,
      ∑ l : Fin K, lam l •
        pairKernelMean (fun r ↦ shiftedMeasure ν₀ (a r)) spatialSignKernel k l ≠ 0 := by
  set ν : Fin K → Measure (EuclideanSpace ℝ (Fin p)) := fun r ↦ shiftedMeasure ν₀ (a r)
  rw [nullLocationHyp_def] at halt; push Not at halt
  obtain ⟨k₀, l₀, hne⟩ := halt
  have hid : ∑ k : Fin K, lam k *
        ⟪∑ l : Fin K, lam l • pairKernelMean ν spatialSignKernel k l, a k⟫ =
      (1 / 2 : ℝ) * ∑ k : Fin K, ∑ l : Fin K,
        lam k * lam l * ⟪pairKernelMean ν spatialSignKernel k l, a k - a l⟫ := by
    have h1 : ∑ k : Fin K, lam k *
        ⟪∑ l : Fin K, lam l • pairKernelMean ν spatialSignKernel k l, a k⟫ =
        ∑ k : Fin K, ∑ l : Fin K, lam k * lam l *
          ⟪pairKernelMean ν spatialSignKernel k l, a k⟫ :=
      Finset.sum_congr rfl fun k _ ↦ by
        rw [sum_inner, Finset.mul_sum]
        exact Finset.sum_congr rfl fun l _ ↦ by rw [real_inner_smul_left, mul_assoc]
    have h2 : ∑ k : Fin K, ∑ l : Fin K, lam k * lam l *
        ⟪pairKernelMean ν spatialSignKernel k l, a l⟫ =
        -(∑ k : Fin K, ∑ l : Fin K, lam k * lam l *
          ⟪pairKernelMean ν spatialSignKernel k l, a k⟫) := by
      calc ∑ k : Fin K, ∑ l : Fin K, lam k * lam l *
            ⟪pairKernelMean ν spatialSignKernel k l, a l⟫
        _ = ∑ k : Fin K, ∑ l : Fin K, lam l * lam k *
            ⟪pairKernelMean ν spatialSignKernel l k, a k⟫ := Finset.sum_comm
        _ = ∑ k : Fin K, ∑ l : Fin K,
            -(lam k * lam l * ⟪pairKernelMean ν spatialSignKernel k l, a k⟫) :=
          Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ by
            rw [pairKernelMean_swap ν isAntisymmetricKernel_spatialSignKernel l k, inner_neg_left]
            ring
        _ = _ := by simp_rw [Finset.sum_neg_distrib]
    have h3 : ∑ k : Fin K, ∑ l : Fin K,
        lam k * lam l * ⟪pairKernelMean ν spatialSignKernel k l, a k - a l⟫ =
        (∑ k : Fin K, ∑ l : Fin K, lam k * lam l *
          ⟪pairKernelMean ν spatialSignKernel k l, a k⟫) -
        (∑ k : Fin K, ∑ l : Fin K, lam k * lam l *
          ⟪pairKernelMean ν spatialSignKernel k l, a l⟫) := by
      simp_rw [inner_sub_right, mul_sub, Finset.sum_sub_distrib]
    linarith
  have hterm_nn : ∀ k l : Fin K,
      0 ≤ lam k * lam l * ⟪pairKernelMean ν spatialSignKernel k l, a k - a l⟫ := fun k l ↦ by
    refine mul_nonneg (mul_nonneg (hlam_pos k).le (hlam_pos l).le) ?_
    rw [pairKernelMean_shiftedMeasure]; exact spatialSignKernel_inner_nonneg ν₀ (a k) (a l)
  have hterm_pos :
      0 < lam k₀ * lam l₀ * ⟪pairKernelMean ν spatialSignKernel k₀ l₀, a k₀ - a l₀⟫ := by
    refine mul_pos (mul_pos (hlam_pos k₀) (hlam_pos l₀)) ?_
    rw [pairKernelMean_shiftedMeasure]; exact spatialSignKernel_inner_pos ν₀ hne
  have hpos_rhs : 0 < (1 / 2 : ℝ) * ∑ k : Fin K, ∑ l : Fin K,
      lam k * lam l * ⟪pairKernelMean ν spatialSignKernel k l, a k - a l⟫ :=
    mul_pos (by norm_num) (Finset.sum_pos' (fun k _ ↦ Finset.sum_nonneg fun l _ ↦ hterm_nn k l)
      ⟨k₀, Finset.mem_univ k₀, Finset.sum_pos' (fun l _ ↦ hterm_nn k₀ l)
        ⟨l₀, Finset.mem_univ l₀, hterm_pos⟩⟩)
  rw [← hid] at hpos_rhs
  by_contra hall; push Not at hall
  simp_rw [hall, inner_zero_left, mul_zero, Finset.sum_const_zero] at hpos_rhs
  exact lt_irrefl 0 hpos_rhs

end SpatialSignKernel

end Papers.arxiv_2403_16328
