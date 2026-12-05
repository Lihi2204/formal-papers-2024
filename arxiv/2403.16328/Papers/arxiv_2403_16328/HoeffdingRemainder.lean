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

public import Mathlib.MeasureTheory.Function.L2Space
public import Papers.arxiv_2403_16328.MultiSampleSetup

import Mathlib.Analysis.Convex.Integral
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Independence.Integration

/-!
# Degenerate U-Statistic Orthogonality and Remainder Bounds

This module establishes the zero-conditional-expectation identities, `L²` integrability, pairwise
orthogonality, and exact finite-sample `L²` norm formula and upper bound for the degenerate
Hoeffding U-statistic remainder in the multi-sample kernel location test of `arXiv:2403.16328`
under standard Lean axioms.

## Main declarations

* `integral_condKernelLeft_eq_zero`, `integral_condKernelRight_eq_zero`,
  `integral_degenerateKernel_right_eq_zero`, `integral_degenerateKernel_left_eq_zero`: zero mean
  and zero conditional expectation properties.
* `memLp_condKernelLeft`, `memLp_condKernelRight`, `memLp_degenerateKernel`: `L²` integrability of
  conditional and degenerate kernel components via Jensen's inequality.
* `integral_inner_degenerateKernel_eq_zero_of_ne`: pairwise orthogonality of `degenerateKernel`
  evaluations across distinct observation pairs.
* `integral_norm_sq_weighted_uStatRemainder`, `integral_norm_sq_weighted_uStatRemainder_le`: exact
  finite-sample `L²` norm formula and uniform `O(n⁻¹)` upper bound for the weighted U-statistic
  remainder.

## Source correspondence

Formalizes the conditional expectation, pairwise orthogonality, and `L²` remainder steps in the
proof of `\label{thm:1}` (`\eqref{thm1:eqcond}`, `\eqref{thm1:eqinner}`, `\eqref{thm1:negliexpe}`)
from `arXiv:2403.16328`.

## Formalization Notes

None for the finite-sample `L²` identity; uniform-over-`p` asymptotic negligibility after dividing
by `√(2 * ∑ γ_{p,i}²)` requires uniform control of `E[‖degenerateKernel‖²] / √(2 * ∑ γ_{p,i}²)`
(see `TestCounterexamples.lean` and `MultiSampleLimit.lean`).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2403_16328

section HoeffdingRemainder

/-- Left conditional expectation of `centeredKernel` integrates to zero under `ν k`. -/
theorem integral_condKernelLeft_eq_zero {p K : ℕ}
    {ν : Fin K → Measure (EuclideanSpace ℝ (Fin p))} [∀ k, IsProbabilityMeasure (ν k)]
    {h : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)}
    (hh_int : ∀ k l, Integrable (fun z : EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin p) ↦
      h z.1 z.2) ((ν k).prod (ν l)))
    (k l : Fin K) :
    ∫ x, condKernelLeft ν h k l x ∂(ν k) = 0 := by
  have hc_int : Integrable (fun z : EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin p) ↦
      centeredKernel ν h k l z.1 z.2) ((ν k).prod (ν l)) := by
    simp_rw [centeredKernel_def]
    exact (hh_int k l).sub (integrable_const _)
  simp only [condKernelLeft_def]
  rw [← integral_prod _ hc_int]
  simp only [centeredKernel_def]
  rw [integral_sub (hh_int k l) (integrable_const _), integral_const, probReal_univ, one_smul,
    pairKernelMean_def, sub_self]

/-- Right conditional expectation of `centeredKernel` integrates to zero under `ν l`. -/
theorem integral_condKernelRight_eq_zero {p K : ℕ}
    {ν : Fin K → Measure (EuclideanSpace ℝ (Fin p))} [∀ k, IsProbabilityMeasure (ν k)]
    {h : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)}
    (hh_int : ∀ k l, Integrable (fun z : EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin p) ↦
      h z.1 z.2) ((ν k).prod (ν l)))
    (k l : Fin K) :
    ∫ y, condKernelRight ν h k l y ∂(ν l) = 0 := by
  have hc_int : Integrable (fun z : EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin p) ↦
      centeredKernel ν h k l z.1 z.2) ((ν k).prod (ν l)) := by
    simp_rw [centeredKernel_def]
    exact (hh_int k l).sub (integrable_const _)
  simp only [condKernelRight_def]
  rw [← integral_prod_symm _ hc_int]
  simp only [centeredKernel_def]
  rw [integral_sub (hh_int k l) (integrable_const _), integral_const, probReal_univ, one_smul,
    pairKernelMean_def, sub_self]

/-- Zero conditional expectation on the right slot for `degenerateKernel`. -/
theorem integral_degenerateKernel_right_eq_zero {p K : ℕ}
    {ν : Fin K → Measure (EuclideanSpace ℝ (Fin p))} [∀ k, IsProbabilityMeasure (ν k)]
    {h : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)}
    (hh_int : ∀ k l, Integrable (fun z : EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin p) ↦
      h z.1 z.2) ((ν k).prod (ν l)))
    (k l : Fin K) :
    ∀ᵐ x ∂(ν k), ∫ y, degenerateKernel ν h k l x y ∂(ν l) = 0 := by
  have hc_int : Integrable (fun z : EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin p) ↦
      centeredKernel ν h k l z.1 z.2) ((ν k).prod (ν l)) := by
    simp_rw [centeredKernel_def]
    exact (hh_int k l).sub (integrable_const _)
  have hright_int : Integrable (condKernelRight ν h k l) (ν l) := by
    rw [show condKernelRight ν h k l = fun y ↦ ∫ x, centeredKernel ν h k l x y ∂(ν k) from
      funext (condKernelRight_def ν h k l)]
    exact hc_int.integral_prod_right
  filter_upwards [hc_int.prod_right_ae] with x hx
  simp_rw [degenerateKernel_def]
  have h1 : ∫ y, (centeredKernel ν h k l x y - condKernelLeft ν h k l x) -
      condKernelRight ν h k l y ∂(ν l) =
      (∫ y, centeredKernel ν h k l x y - condKernelLeft ν h k l x ∂(ν l)) -
        ∫ y, condKernelRight ν h k l y ∂(ν l) :=
    integral_sub (f := fun y ↦ centeredKernel ν h k l x y - condKernelLeft ν h k l x)
      (g := condKernelRight ν h k l) (hx.sub (integrable_const _)) hright_int
  have h2 : ∫ y, centeredKernel ν h k l x y - condKernelLeft ν h k l x ∂(ν l) =
      (∫ y, centeredKernel ν h k l x y ∂(ν l)) -
        ∫ _y, condKernelLeft ν h k l x ∂(ν l) :=
    integral_sub (f := fun y ↦ centeredKernel ν h k l x y)
      (g := fun _ ↦ condKernelLeft ν h k l x) hx (integrable_const _)
  rw [h1, h2, integral_const, probReal_univ, one_smul, ← condKernelLeft_def,
    sub_self, zero_sub, integral_condKernelRight_eq_zero hh_int k l, neg_zero]

/-- Zero conditional expectation on the left slot for `degenerateKernel`. -/
theorem integral_degenerateKernel_left_eq_zero {p K : ℕ}
    {ν : Fin K → Measure (EuclideanSpace ℝ (Fin p))} [∀ k, IsProbabilityMeasure (ν k)]
    {h : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)}
    (hh_int : ∀ k l, Integrable (fun z : EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin p) ↦
      h z.1 z.2) ((ν k).prod (ν l)))
    (k l : Fin K) :
    ∀ᵐ y ∂(ν l), ∫ x, degenerateKernel ν h k l x y ∂(ν k) = 0 := by
  have hc_int : Integrable (fun z : EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin p) ↦
      centeredKernel ν h k l z.1 z.2) ((ν k).prod (ν l)) := by
    simp_rw [centeredKernel_def]
    exact (hh_int k l).sub (integrable_const _)
  have hleft_int : Integrable (condKernelLeft ν h k l) (ν k) := by
    rw [show condKernelLeft ν h k l = fun x ↦ ∫ y, centeredKernel ν h k l x y ∂(ν l) from
      funext (condKernelLeft_def ν h k l)]
    exact hc_int.integral_prod_left
  filter_upwards [hc_int.prod_left_ae] with y hy
  have hpt : (fun x ↦ degenerateKernel ν h k l x y) =
      fun x ↦ (centeredKernel ν h k l x y - condKernelRight ν h k l y) -
        condKernelLeft ν h k l x := by
    ext x r; simp [degenerateKernel_def]; abel
  have h1 : ∫ x, (centeredKernel ν h k l x y - condKernelRight ν h k l y) -
      condKernelLeft ν h k l x ∂(ν k) =
      (∫ x, centeredKernel ν h k l x y - condKernelRight ν h k l y ∂(ν k)) -
        ∫ x, condKernelLeft ν h k l x ∂(ν k) :=
    integral_sub (f := fun x ↦ centeredKernel ν h k l x y - condKernelRight ν h k l y)
      (g := condKernelLeft ν h k l) (hy.sub (integrable_const _)) hleft_int
  have h2 : ∫ x, centeredKernel ν h k l x y - condKernelRight ν h k l y ∂(ν k) =
      (∫ x, centeredKernel ν h k l x y ∂(ν k)) -
        ∫ _x, condKernelRight ν h k l y ∂(ν k) :=
    integral_sub (f := fun x ↦ centeredKernel ν h k l x y)
      (g := fun _ ↦ condKernelRight ν h k l y) hy (integrable_const _)
  rw [hpt, h1, h2, integral_const, probReal_univ, one_smul, ← condKernelRight_def,
    sub_self, zero_sub, integral_condKernelLeft_eq_zero hh_int k l, neg_zero]

/-- `L²` integrability of `condKernelLeft ν h k l` under `ν k` when `h ∈ L²(ν k × ν l)`. -/
theorem memLp_condKernelLeft {p K : ℕ}
    {ν : Fin K → Measure (EuclideanSpace ℝ (Fin p))} [∀ k, IsProbabilityMeasure (ν k)]
    {h : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)}
    (hh_mem : ∀ k l, MemLp (fun z : EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin p) ↦
      h z.1 z.2) 2 ((ν k).prod (ν l))) (k l : Fin K) :
    MemLp (condKernelLeft ν h k l) 2 (ν k) := by
  have hc_mem : MemLp (fun z : EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin p) ↦
      centeredKernel ν h k l z.1 z.2) 2 ((ν k).prod (ν l)) := by
    simp_rw [centeredKernel_def]
    exact (hh_mem k l).sub (memLp_const _)
  have hc_int : Integrable (fun z : EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin p) ↦
      centeredKernel ν h k l z.1 z.2) ((ν k).prod (ν l)) := hc_mem.integrable one_le_two
  have hc_sq : Integrable (fun z : EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin p) ↦
      ‖centeredKernel ν h k l z.1 z.2‖ ^ 2) ((ν k).prod (ν l)) :=
    (memLp_two_iff_integrable_sq_norm hc_mem.aestronglyMeasurable).1 hc_mem
  have hmeas : AEStronglyMeasurable (condKernelLeft ν h k l) (ν k) := by
    rw [show condKernelLeft ν h k l = fun x ↦ ∫ y, centeredKernel ν h k l x y ∂(ν l) from
      funext (condKernelLeft_def ν h k l)]
    exact hc_int.aestronglyMeasurable.integral_prod_right'
  rw [memLp_two_iff_integrable_sq_norm hmeas]
  refine (hc_sq.integral_prod_left).mono' (hmeas.norm.pow 2) ?_
  filter_upwards [hc_sq.prod_right_ae, hc_int.prod_right_ae] with x hx_sq hx_int
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  have hnorm_sq : ‖condKernelLeft ν h k l x‖ ^ 2 ≤
      (∫ y, ‖centeredKernel ν h k l x y‖ ∂(ν l)) ^ 2 := by
    rw [condKernelLeft_def]
    refine sq_le_sq' ?_ (norm_integral_le_integral_norm _)
    have h1 := norm_nonneg (∫ y, centeredKernel ν h k l x y ∂(ν l))
    have h2 : 0 ≤ ∫ y, ‖centeredKernel ν h k l x y‖ ∂(ν l) :=
      integral_nonneg fun _ ↦ norm_nonneg _
    linarith
  have hjensen : (∫ y, ‖centeredKernel ν h k l x y‖ ∂(ν l)) ^ 2 ≤
      ∫ y, ‖centeredKernel ν h k l x y‖ ^ 2 ∂(ν l) := by
    have hconv : ConvexOn ℝ univ (fun t : ℝ ↦ t ^ 2) := Even.convexOn_pow (by decide)
    have hmap := hconv.map_integral_le (continuous_pow 2).continuousOn isClosed_univ
      (Eventually.of_forall fun _ ↦ Set.mem_univ _) hx_int.norm hx_sq
    simpa only [Function.comp_def] using hmap
  exact hnorm_sq.trans hjensen

/-- `L²` integrability of `condKernelRight ν h k l` under `ν l` when `h ∈ L²(ν k × ν l)`. -/
theorem memLp_condKernelRight {p K : ℕ}
    {ν : Fin K → Measure (EuclideanSpace ℝ (Fin p))} [∀ k, IsProbabilityMeasure (ν k)]
    {h : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)}
    (hh_mem : ∀ k l, MemLp (fun z : EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin p) ↦
      h z.1 z.2) 2 ((ν k).prod (ν l))) (k l : Fin K) :
    MemLp (condKernelRight ν h k l) 2 (ν l) := by
  have hc_mem : MemLp (fun z : EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin p) ↦
      centeredKernel ν h k l z.1 z.2) 2 ((ν k).prod (ν l)) := by
    simp_rw [centeredKernel_def]
    exact (hh_mem k l).sub (memLp_const _)
  have hc_int : Integrable (fun z : EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin p) ↦
      centeredKernel ν h k l z.1 z.2) ((ν k).prod (ν l)) := hc_mem.integrable one_le_two
  have hc_sq : Integrable (fun z : EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin p) ↦
      ‖centeredKernel ν h k l z.1 z.2‖ ^ 2) ((ν k).prod (ν l)) :=
    (memLp_two_iff_integrable_sq_norm hc_mem.aestronglyMeasurable).1 hc_mem
  have hmeas : AEStronglyMeasurable (condKernelRight ν h k l) (ν l) := by
    rw [show condKernelRight ν h k l = fun y ↦ ∫ x, centeredKernel ν h k l x y ∂(ν k) from
      funext (condKernelRight_def ν h k l)]
    exact hc_int.swap.aestronglyMeasurable.integral_prod_right'
  rw [memLp_two_iff_integrable_sq_norm hmeas]
  refine (hc_sq.integral_prod_right).mono' (hmeas.norm.pow 2) ?_
  filter_upwards [hc_sq.prod_left_ae, hc_int.prod_left_ae] with y hy_sq hy_int
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  have hnorm_sq : ‖condKernelRight ν h k l y‖ ^ 2 ≤
      (∫ x, ‖centeredKernel ν h k l x y‖ ∂(ν k)) ^ 2 := by
    rw [condKernelRight_def]
    refine sq_le_sq' ?_ (norm_integral_le_integral_norm _)
    have h1 := norm_nonneg (∫ x, centeredKernel ν h k l x y ∂(ν k))
    have h2 : 0 ≤ ∫ x, ‖centeredKernel ν h k l x y‖ ∂(ν k) :=
      integral_nonneg fun _ ↦ norm_nonneg _
    linarith
  have hjensen : (∫ x, ‖centeredKernel ν h k l x y‖ ∂(ν k)) ^ 2 ≤
      ∫ x, ‖centeredKernel ν h k l x y‖ ^ 2 ∂(ν k) := by
    have hconv : ConvexOn ℝ univ (fun t : ℝ ↦ t ^ 2) := Even.convexOn_pow (by decide)
    have hmap := hconv.map_integral_le (continuous_pow 2).continuousOn isClosed_univ
      (Eventually.of_forall fun _ ↦ Set.mem_univ _) hy_int.norm hy_sq
    simpa only [Function.comp_def] using hmap
  exact hnorm_sq.trans hjensen

/-- `L²` integrability of `degenerateKernel ν h k l` on `(ν k).prod (ν l)`. -/
theorem memLp_degenerateKernel {p K : ℕ}
    {ν : Fin K → Measure (EuclideanSpace ℝ (Fin p))} [∀ k, IsProbabilityMeasure (ν k)]
    {h : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)}
    (hh_mem : ∀ k l, MemLp (fun z : EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin p) ↦
      h z.1 z.2) 2 ((ν k).prod (ν l))) (k l : Fin K) :
    MemLp (fun z : EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin p) ↦
      degenerateKernel ν h k l z.1 z.2) 2 ((ν k).prod (ν l)) := by
  have hc : MemLp (fun z : EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin p) ↦
      centeredKernel ν h k l z.1 z.2) 2 ((ν k).prod (ν l)) := by
    simp_rw [centeredKernel_def]
    exact (hh_mem k l).sub (memLp_const _)
  have hl : MemLp (fun z : EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin p) ↦
      condKernelLeft ν h k l z.1) 2 ((ν k).prod (ν l)) :=
    (memLp_condKernelLeft hh_mem k l).comp_fst (ν l)
  have hr : MemLp (fun z : EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin p) ↦
      condKernelRight ν h k l z.2) 2 ((ν k).prod (ν l)) :=
    (memLp_condKernelRight hh_mem k l).comp_snd (ν k)
  simp_rw [degenerateKernel_def]
  exact (hc.sub hl).sub hr

private lemma memLp_degenerateKernel_sample {p K : ℕ} {nk : Fin K → ℕ}
    {ν : Fin K → Measure (EuclideanSpace ℝ (Fin p))} [∀ k, IsProbabilityMeasure (ν k)]
    {h : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)}
    (hh_mem : ∀ k l, MemLp (fun z : EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin p) ↦
      h z.1 z.2) 2 ((ν k).prod (ν l)))
    (hh_anti : IsAntisymmetricKernel h) (k l : Fin K) (i : Fin (nk k)) (j : Fin (nk l)) :
    MemLp (fun Y : MultiSampleSpace p K nk ↦ degenerateKernel ν h k l (Y k i) (Y l j))
      2 (multiSampleMeasure nk ν) := by
  by_cases hEq : (⟨k, i⟩ : Σ r, Fin (nk r)) = ⟨l, j⟩
  · have hkl : k = l := congrArg Sigma.fst hEq
    subst hkl
    have hij : i = j := by simpa using hEq
    subst hij
    have h0 : (fun Y : MultiSampleSpace p K nk ↦ degenerateKernel ν h k k (Y k i) (Y k i)) =
        fun _ ↦ 0 := by
      ext Y r
      have hswap := degenerateKernel_swap ν hh_anti k k (Y k i) (Y k i)
      have h2 : (2 : ℝ) • degenerateKernel ν h k k (Y k i) (Y k i) = 0 := by
        rw [two_smul]
        conv_lhs => rhs; rw [hswap]
        exact add_neg_cancel _
      have hz : degenerateKernel ν h k k (Y k i) (Y k i) = 0 :=
        (smul_eq_zero.mp h2).resolve_left (by norm_num)
      simp [hz]
    rw [h0]
    exact memLp_const (0 : EuclideanSpace ℝ (Fin p))
  · have hmp := measurePreserving_pair_sample (nk := nk) (ν := ν)
      (idx₁ := ⟨k, i⟩) (idx₂ := ⟨l, j⟩) hEq
    have hcomp := (memLp_degenerateKernel hh_mem k l).comp_measurePreserving hmp
    simpa [Function.comp_def] using hcomp

private lemma integrable_inner_sample_pair {p K : ℕ} {nk : Fin K → ℕ}
    {ν : Fin K → Measure (EuclideanSpace ℝ (Fin p))} [∀ k, IsProbabilityMeasure (ν k)]
    {h : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)}
    (hh_mem : ∀ k l, MemLp (fun z : EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin p) ↦
      h z.1 z.2) 2 ((ν k).prod (ν l)))
    (hh_anti : IsAntisymmetricKernel h)
    (k₁ l₁ k₂ l₂ : Fin K) (i₁ : Fin (nk k₁)) (j₁ : Fin (nk l₁))
    (i₂ : Fin (nk k₂)) (j₂ : Fin (nk l₂)) :
    Integrable (fun Y : MultiSampleSpace p K nk ↦
        ⟪degenerateKernel ν h k₁ l₁ (Y k₁ i₁) (Y l₁ j₁),
          degenerateKernel ν h k₂ l₂ (Y k₂ i₂) (Y l₂ j₂)⟫)
      (multiSampleMeasure nk ν) := by
  have hm1 := memLp_degenerateKernel_sample hh_mem hh_anti k₁ l₁ i₁ j₁
  have hm2 := memLp_degenerateKernel_sample hh_mem hh_anti k₂ l₂ i₂ j₂
  have hnorm : Integrable (fun Y : MultiSampleSpace p K nk ↦
      ‖degenerateKernel ν h k₁ l₁ (Y k₁ i₁) (Y l₁ j₁)‖ *
      ‖degenerateKernel ν h k₂ l₂ (Y k₂ i₂) (Y l₂ j₂)‖) (multiSampleMeasure nk ν) :=
    (hm1.norm).integrable_mul (hm2.norm)
  refine hnorm.mono' (hm1.aestronglyMeasurable.inner hm2.aestronglyMeasurable) ?_
  filter_upwards with Y
  rw [Real.norm_eq_abs]
  exact abs_real_inner_le_norm _ _

/-- Pairwise orthogonality of `degenerateKernel` evaluations across distinct index pairs on the
multi-sample product space, proved by isolating an unshared coordinate and applying Fubini plus
zero conditional expectation. -/
theorem integral_inner_degenerateKernel_eq_zero_of_ne {p K : ℕ} {nk : Fin K → ℕ}
    {ν : Fin K → Measure (EuclideanSpace ℝ (Fin p))} [∀ k, IsProbabilityMeasure (ν k)]
    {h : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)}
    (hh_mem : ∀ k l, MemLp (fun z : EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin p) ↦
      h z.1 z.2) 2 ((ν k).prod (ν l)))
    (hh_anti : IsAntisymmetricKernel h)
    {k : Fin K} {l₁ l₂ : Fin K} (hl₁ : l₁ ≠ k) (hl₂ : l₂ ≠ k)
    {i₁ j₁ : Fin (nk k)} {i₂ : Fin (nk l₁)} {j₂ : Fin (nk l₂)}
    (hne : (i₁, l₁, (i₂ : ℕ)) ≠ (j₁, l₂, (j₂ : ℕ))) :
    ∫ Y : MultiSampleSpace p K nk,
        ⟪degenerateKernel ν h k l₁ (Y k i₁) (Y l₁ i₂),
          degenerateKernel ν h k l₂ (Y k j₁) (Y l₂ j₂)⟫
      ∂(multiSampleMeasure nk ν) = 0 := by
  have hh_int : ∀ a b, Integrable (fun z : EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin p) ↦
      h z.1 z.2) ((ν a).prod (ν b)) := fun a b ↦ (hh_mem a b).integrable one_le_two
  let a₁ : Σ r : Fin K, Fin (nk r) := ⟨k, i₁⟩
  let a₂ : Σ r : Fin K, Fin (nk r) := ⟨l₁, i₂⟩
  let b₁ : Σ r : Fin K, Fin (nk r) := ⟨k, j₁⟩
  let b₂ : Σ r : Fin K, Fin (nk r) := ⟨l₂, j₂⟩
  have ha_ne : a₁ ≠ a₂ := fun hEq ↦ hl₁ (congrArg Sigma.fst hEq).symm
  let μσ : Measure ((idx : Σ r : Fin K, Fin (nk r)) → EuclideanSpace ℝ (Fin p)) :=
    Measure.pi fun idx ↦ ν idx.1
  let e_inv := (MeasurableEquiv.piCurry (fun (r : Fin K) (_ : Fin (nk r)) ↦
    EuclideanSpace ℝ (Fin p))).symm
  have hmp_e : MeasurePreserving e_inv (multiSampleMeasure nk ν) μσ :=
    measurePreserving_uncurry_multiSample
  have hortho_left : ∀ (idx₀ idx₁ : Σ r : Fin K, Fin (nk r))
      (f : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p))
      (G : ((idx : Σ r : Fin K, Fin (nk r)) → EuclideanSpace ℝ (Fin p)) →
        EuclideanSpace ℝ (Fin p)),
      idx₀ ≠ idx₁ →
      (∀ ω₁ ω₂ : (idx : Σ r, Fin (nk r)) → EuclideanSpace ℝ (Fin p),
        (∀ idx ≠ idx₀, ω₁ idx = ω₂ idx) → G ω₁ = G ω₂) →
      Integrable (fun ω ↦ ⟪f (ω idx₀) (ω idx₁), G ω⟫) μσ →
      MemLp (fun z : EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin p) ↦ f z.1 z.2)
        2 ((ν idx₀.1).prod (ν idx₁.1)) →
      (∀ᵐ y ∂(ν idx₁.1), ∫ x, f x y ∂(ν idx₀.1) = 0) →
      ∫ ω, ⟪f (ω idx₀) (ω idx₁), G ω⟫ ∂μσ = 0 := by
    intro idx₀ idx₁ f G hne₀₁ hG_indep h_int hf_mem hf_zero
    let μ_compl : Measure ({idx : Σ r, Fin (nk r) // idx ≠ idx₀} → EuclideanSpace ℝ (Fin p)) :=
      Measure.pi fun idx ↦ ν idx.1.1
    let _ : IsProbabilityMeasure μ_compl := inferInstance
    let e_φ : (EuclideanSpace ℝ (Fin p) ×
        ({idx : Σ r, Fin (nk r) // idx ≠ idx₀} → EuclideanSpace ℝ (Fin p))) ≃ᵐ
        ((idx : Σ r, Fin (nk r)) → EuclideanSpace ℝ (Fin p)) :=
      { toFun := fun z idx ↦ if hidx : idx = idx₀ then z.1 else z.2 ⟨idx, hidx⟩
        invFun := fun ω ↦ (ω idx₀, fun idx ↦ ω idx.1)
        left_inv := fun ⟨x, yc⟩ ↦ Prod.ext (by simp) (funext fun ⟨idx, hidx⟩ ↦ by simp [hidx])
        right_inv := fun ω ↦ funext fun idx ↦ by
          by_cases hidx : idx = idx₀
          · subst hidx; simp
          · simp [hidx]
        measurable_toFun := measurable_pi_iff.mpr fun idx ↦ by
          by_cases hidx : idx = idx₀
          · subst hidx
            simpa [Function.comp_def] using measurable_fst
          · simpa [hidx, Function.comp_def] using
              (measurable_pi_apply (⟨idx, hidx⟩ : {idx : Σ r, Fin (nk r) // idx ≠ idx₀})).comp
                measurable_snd
        measurable_invFun := (measurable_pi_apply idx₀).prodMk
          (measurable_pi_iff.mpr fun idx ↦ measurable_pi_apply idx.1) }
    have hmp_φ : MeasurePreserving e_φ ((ν idx₀.1).prod μ_compl) μσ := by
      refine ⟨e_φ.measurable, (Measure.pi_eq fun s _ ↦ ?_).symm⟩
      rw [e_φ.measurableEmbedding.map_apply]
      have hpre : e_φ ⁻¹' (Set.univ.pi s) =
          s idx₀ ×ˢ Set.univ.pi (fun idx : {idx : Σ r, Fin (nk r) // idx ≠ idx₀} ↦ s idx.1) := by
        ext ⟨x, yc⟩
        simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left, Set.mem_prod, e_φ,
          MeasurableEquiv.coe_mk, Equiv.coe_fn_mk]
        exact ⟨fun h ↦ ⟨by simpa using h idx₀, fun ⟨idx, hidx⟩ ↦ by simpa [hidx] using h idx⟩,
          fun ⟨hx, hyc⟩ idx ↦ by
            by_cases hidx : idx = idx₀
            · subst hidx; simpa using hx
            · simpa [hidx] using hyc ⟨idx, hidx⟩⟩
      rw [hpre, Measure.prod_prod, Measure.pi_pi]
      rw [← Finset.mul_prod_erase Finset.univ (fun idx ↦ ν idx.1 (s idx)) (Finset.mem_univ idx₀)]
      congr 1
      exact Finset.prod_bij (fun (idx : {idx // idx ≠ idx₀}) _ ↦ idx.1)
        (fun idx _ ↦ Finset.mem_erase.mpr ⟨idx.2, Finset.mem_univ _⟩)
        (fun _ _ _ _ h ↦ Subtype.ext h)
        (fun idx hidx ↦ ⟨⟨idx, (Finset.mem_erase.mp hidx).1⟩, Finset.mem_univ _, rfl⟩)
        (fun _ _ ↦ rfl)
    rw [← hmp_φ.integral_comp' (fun ω ↦ ⟪f (ω idx₀) (ω idx₁), G ω⟫)]
    have hint_φ : Integrable (fun z ↦ ⟪f ((e_φ z) idx₀) ((e_φ z) idx₁), G (e_φ z)⟫)
        ((ν idx₀.1).prod μ_compl) :=
      hmp_φ.integrable_comp_of_integrable h_int
    have hpt_eq : (fun z : EuclideanSpace ℝ (Fin p) ×
          ({idx : Σ r, Fin (nk r) // idx ≠ idx₀} → EuclideanSpace ℝ (Fin p)) ↦
          ⟪f ((e_φ z) idx₀) ((e_φ z) idx₁), G (e_φ z)⟫) =
        fun z ↦ ⟪f z.1 (z.2 ⟨idx₁, hne₀₁.symm⟩),
          G (fun idx ↦ if hidx : idx = idx₀ then 0 else z.2 ⟨idx, hidx⟩)⟫ := by
      ext ⟨x, yc⟩
      have h1 : e_φ (x, yc) idx₀ = x := by simp [e_φ]
      have h2 : e_φ (x, yc) idx₁ = yc ⟨idx₁, hne₀₁.symm⟩ := by simp [e_φ, hne₀₁.symm]
      have h3 : G (e_φ (x, yc)) =
          G (fun idx ↦ if hidx : idx = idx₀ then 0 else yc ⟨idx, hidx⟩) := by
        apply hG_indep
        intro idx hidx
        simp [e_φ, hidx]
      rw [h1, h2, h3]
    rw [hpt_eq] at hint_φ ⊢
    rw [integral_prod_symm _ hint_φ]
    refine integral_eq_zero_of_ae ?_
    have hmp_idx1 : MeasurePreserving
        (fun yc : {idx // idx ≠ idx₀} → EuclideanSpace ℝ (Fin p) ↦ yc ⟨idx₁, hne₀₁.symm⟩)
        μ_compl (ν idx₁.1) :=
      measurePreserving_eval (fun idx : {idx // idx ≠ idx₀} ↦ ν idx.1.1) ⟨idx₁, hne₀₁.symm⟩
    have hae1 : ∀ᵐ yc ∂μ_compl,
        ∫ x, f x (yc ⟨idx₁, hne₀₁.symm⟩) ∂(ν idx₀.1) = 0 :=
      hmp_idx1.quasiMeasurePreserving.ae hf_zero
    have hae2 : ∀ᵐ yc ∂μ_compl,
        Integrable (fun x ↦ f x (yc ⟨idx₁, hne₀₁.symm⟩)) (ν idx₀.1) := by
      have hf_int_prod : Integrable (fun z : EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin p) ↦
          f z.1 z.2) ((ν idx₀.1).prod (ν idx₁.1)) := hf_mem.integrable one_le_two
      exact hmp_idx1.quasiMeasurePreserving.ae hf_int_prod.prod_left_ae
    filter_upwards [hae1, hae2] with yc hyc_zero hyc_int
    let g_const := G (fun idx ↦ if hidx : idx = idx₀ then 0 else yc ⟨idx, hidx⟩)
    rw [Pi.zero_apply, show (fun x ↦ ⟪f x (yc ⟨idx₁, hne₀₁.symm⟩), g_const⟫) =
        fun x ↦ (innerSL ℝ g_const) (f x (yc ⟨idx₁, hne₀₁.symm⟩)) from
        funext fun x ↦ real_inner_comm g_const _,
      (innerSL ℝ g_const).integral_comp_comm hyc_int, hyc_zero, map_zero]
  let F_main : ((idx : Σ r : Fin K, Fin (nk r)) → EuclideanSpace ℝ (Fin p)) → ℝ :=
    fun ω ↦ ⟪degenerateKernel ν h k l₁ (ω a₁) (ω a₂),
      degenerateKernel ν h k l₂ (ω b₁) (ω b₂)⟫
  have hmain_int : Integrable F_main μσ := by
    have h := integrable_inner_sample_pair hh_mem hh_anti k l₁ k l₂ i₁ i₂ j₁ j₂
    change Integrable (F_main ∘ e_inv) (multiSampleMeasure nk ν) at h
    exact (hmp_e.integrable_comp_emb e_inv.measurableEmbedding).mp h
  have heq_main : ∫ Y : MultiSampleSpace p K nk,
        ⟪degenerateKernel ν h k l₁ (Y k i₁) (Y l₁ i₂),
          degenerateKernel ν h k l₂ (Y k j₁) (Y l₂ j₂)⟫
      ∂(multiSampleMeasure nk ν) = ∫ ω, F_main ω ∂μσ := by
    change ∫ Y, F_main (e_inv Y) ∂(multiSampleMeasure nk ν) = ∫ ω, F_main ω ∂μσ
    exact hmp_e.integral_comp' F_main
  rw [heq_main]
  by_cases ha₂_mem : a₂ = b₁ ∨ a₂ = b₂
  · rcases ha₂_mem with ha₂b₁ | ha₂b₂
    · exact absurd (congrArg Sigma.fst ha₂b₁) hl₁
    · have hll : l₁ = l₂ := congrArg Sigma.fst ha₂b₂
      subst hll
      have hij₂ : i₂ = j₂ := by simpa [a₂, b₂] using ha₂b₂
      subst hij₂
      have hij₁ : i₁ ≠ j₁ := fun hEq ↦ hne (by subst hEq; rfl)
      have ha₁_nb₁ : a₁ ≠ b₁ := fun hEq ↦ hij₁ (by simpa [a₁, b₁] using hEq)
      have ha₁_nb₂ : a₁ ≠ b₂ := fun hEq ↦ hl₁ (congrArg Sigma.fst hEq).symm
      exact hortho_left a₁ a₂ (degenerateKernel ν h k l₁)
        (fun ω ↦ degenerateKernel ν h k l₁ (ω b₁) (ω b₂))
        ha_ne
        (fun ω₁ ω₂ hω ↦ by rw [hω b₁ ha₁_nb₁.symm, hω b₂ ha₁_nb₂.symm])
        hmain_int (memLp_degenerateKernel hh_mem k l₁)
        (integral_degenerateKernel_left_eq_zero hh_int k l₁)
  · push Not at ha₂_mem
    have hpt : F_main = fun ω ↦ -⟪degenerateKernel ν h l₁ k (ω a₂) (ω a₁),
        degenerateKernel ν h k l₂ (ω b₁) (ω b₂)⟫ := by
      ext ω
      dsimp only [F_main]
      rw [degenerateKernel_swap ν hh_anti k l₁ (ω a₁) (ω a₂), inner_neg_left]
    have hneg_int : Integrable (fun ω ↦ ⟪degenerateKernel ν h l₁ k (ω a₂) (ω a₁),
        degenerateKernel ν h k l₂ (ω b₁) (ω b₂)⟫) μσ := by
      simpa [← neg_neg (F_main _), hpt] using hmain_int.neg
    rw [hpt, integral_neg, neg_eq_zero]
    exact hortho_left a₂ a₁ (degenerateKernel ν h l₁ k)
      (fun ω ↦ degenerateKernel ν h k l₂ (ω b₁) (ω b₂))
      ha_ne.symm
      (fun ω₁ ω₂ hω ↦ by rw [hω b₁ ha₂_mem.1.symm, hω b₂ ha₂_mem.2.symm])
      hneg_int (memLp_degenerateKernel hh_mem l₁ k)
      (integral_degenerateKernel_left_eq_zero hh_int l₁ k)

/-- Exact finite-sample `L²` norm formula for the weighted degenerate U-statistic remainder
`√(nk k) • (N⁻¹ ∑ l, nk l • G_{p,k,l})`. -/
theorem integral_norm_sq_weighted_uStatRemainder {p K : ℕ} {nk : Fin K → ℕ}
    (hnk : ∀ k, 0 < nk k) {ν : Fin K → Measure (EuclideanSpace ℝ (Fin p))}
    [∀ k, IsProbabilityMeasure (ν k)]
    {h : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)}
    (hh_mem : ∀ k l, MemLp (fun z : EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin p) ↦
      h z.1 z.2) 2 ((ν k).prod (ν l)))
    (hh_anti : IsAntisymmetricKernel h) (k : Fin K) :
    ∫ Y : MultiSampleSpace p K nk,
        ‖√(nk k : ℝ) • (((∑ r : Fin K, nk r : ℕ) : ℝ)⁻¹ •
          ∑ l : Fin K, (nk l : ℝ) • uStatRemainder nk ν h Y k l)‖ ^ 2
      ∂(multiSampleMeasure nk ν) =
      ((∑ r : Fin K, nk r : ℕ) : ℝ)⁻¹ *
        ∑ l ∈ Finset.univ.erase k,
          ((nk l : ℝ) / ((∑ r : Fin K, nk r : ℕ) : ℝ)) *
            ∫ z : EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin p),
              ‖degenerateKernel ν h k l z.1 z.2‖ ^ 2 ∂((ν k).prod (ν l)) := by
  set N : ℝ := ((∑ r : Fin K, nk r : ℕ) : ℝ)
  have hnk_pos : ∀ r, (0 : ℝ) < nk r := fun r ↦ Nat.cast_pos.mpr (hnk r)
  have hN_pos : 0 < N := by
    change 0 < ((∑ r : Fin K, nk r : ℕ) : ℝ)
    have hsum_pos : 0 < ∑ r : Fin K, nk r :=
      Finset.sum_pos (fun r _ ↦ hnk r) ⟨k, Finset.mem_univ k⟩
    exact Nat.cast_pos.mpr hsum_pos
  have hsum_expand : ∀ Y : MultiSampleSpace p K nk,
      √(nk k : ℝ) • (N⁻¹ • ∑ l : Fin K, (nk l : ℝ) • uStatRemainder nk ν h Y k l) =
        (√(nk k : ℝ) * N⁻¹ * (nk k : ℝ)⁻¹) •
          ∑ l ∈ Finset.univ.erase k, ∑ i : Fin (nk k), ∑ j : Fin (nk l),
            degenerateKernel ν h k l (Y k i) (Y l j) := by
    intro Y
    rw [← Finset.add_sum_erase Finset.univ (fun l ↦ (nk l : ℝ) • uStatRemainder nk ν h Y k l)
      (Finset.mem_univ k), uStatRemainder_self_eq_zero nk ν hh_anti Y k, smul_zero, zero_add]
    simp only [uStatRemainder_def, smul_smul, Finset.smul_sum]
    refine Finset.sum_congr rfl fun l _ ↦
      Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    congr 1
    field_simp [(hnk_pos k).ne', (hnk_pos l).ne', hN_pos.ne']
  have hpt_sq : ∀ Y : MultiSampleSpace p K nk,
      ‖√(nk k : ℝ) • (N⁻¹ • ∑ l : Fin K, (nk l : ℝ) • uStatRemainder nk ν h Y k l)‖ ^ 2 =
        (N ^ 2 * (nk k : ℝ))⁻¹ *
          ∑ l₁ ∈ Finset.univ.erase k, ∑ l₂ ∈ Finset.univ.erase k,
            ∑ i₁ : Fin (nk k), ∑ j₁ : Fin (nk k),
              ∑ i₂ : Fin (nk l₁), ∑ j₂ : Fin (nk l₂),
                ⟪degenerateKernel ν h k l₁ (Y k i₁) (Y l₁ i₂),
                  degenerateKernel ν h k l₂ (Y k j₁) (Y l₂ j₂)⟫ := by
    intro Y
    rw [hsum_expand Y, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, ← real_inner_self_eq_norm_sq]
    have hcoeff : (√(nk k : ℝ) * N⁻¹ * (nk k : ℝ)⁻¹) ^ 2 = (N ^ 2 * (nk k : ℝ))⁻¹ := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (hnk_pos k).le]
      field_simp [(hnk_pos k).ne', hN_pos.ne']
    rw [hcoeff]
    congr 1
    simp_rw [sum_inner, inner_sum]
    refine Finset.sum_congr rfl fun l₁ _ ↦ ?_
    simp_rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ.erase k)]
    refine Finset.sum_congr rfl fun l₂ _ ↦ Finset.sum_congr rfl fun i₁ _ ↦ ?_
    exact Finset.sum_comm
  simp_rw [hpt_sq]
  rw [integral_const_mul]
  have hint_inner := fun l₁ l₂ (i₁ j₁ : Fin (nk k)) (i₂ : Fin (nk l₁)) (j₂ : Fin (nk l₂)) ↦
    integrable_inner_sample_pair (nk := nk) hh_mem hh_anti k l₁ k l₂ i₁ i₂ j₁ j₂
  rw [integral_finsetSum (Finset.univ.erase k) fun l₁ _ ↦
    integrable_finsetSum (Finset.univ.erase k) fun l₂ _ ↦
    integrable_finsetSum (Finset.univ : Finset (Fin (nk k))) fun i₁ _ ↦
    integrable_finsetSum (Finset.univ : Finset (Fin (nk k))) fun j₁ _ ↦
    integrable_finsetSum (Finset.univ : Finset (Fin (nk l₁))) fun i₂ _ ↦
    integrable_finsetSum (Finset.univ : Finset (Fin (nk l₂))) fun j₂ _ ↦
    hint_inner l₁ l₂ i₁ j₁ i₂ j₂]
  have hsum_push :
      ∑ l₁ ∈ Finset.univ.erase k,
        ∫ Y : MultiSampleSpace p K nk,
          ∑ l₂ ∈ Finset.univ.erase k, ∑ i₁ : Fin (nk k), ∑ j₁ : Fin (nk k),
            ∑ i₂ : Fin (nk l₁), ∑ j₂ : Fin (nk l₂),
              ⟪degenerateKernel ν h k l₁ (Y k i₁) (Y l₁ i₂),
                degenerateKernel ν h k l₂ (Y k j₁) (Y l₂ j₂)⟫
          ∂(multiSampleMeasure nk ν) =
      ∑ l₁ ∈ Finset.univ.erase k, ∑ l₂ ∈ Finset.univ.erase k,
        ∑ i₁ : Fin (nk k), ∑ j₁ : Fin (nk k),
          ∑ i₂ : Fin (nk l₁), ∑ j₂ : Fin (nk l₂),
            ∫ Y : MultiSampleSpace p K nk,
              ⟪degenerateKernel ν h k l₁ (Y k i₁) (Y l₁ i₂),
                degenerateKernel ν h k l₂ (Y k j₁) (Y l₂ j₂)⟫
            ∂(multiSampleMeasure nk ν) := by
    refine Finset.sum_congr rfl fun l₁ _ ↦ ?_
    rw [integral_finsetSum (Finset.univ.erase k) fun l₂ _ ↦
      integrable_finsetSum (Finset.univ : Finset (Fin (nk k))) fun i₁ _ ↦
      integrable_finsetSum (Finset.univ : Finset (Fin (nk k))) fun j₁ _ ↦
      integrable_finsetSum (Finset.univ : Finset (Fin (nk l₁))) fun i₂ _ ↦
      integrable_finsetSum (Finset.univ : Finset (Fin (nk l₂))) fun j₂ _ ↦
      hint_inner l₁ l₂ i₁ j₁ i₂ j₂]
    refine Finset.sum_congr rfl fun l₂ _ ↦ ?_
    rw [integral_finsetSum (Finset.univ : Finset (Fin (nk k))) fun i₁ _ ↦
      integrable_finsetSum (Finset.univ : Finset (Fin (nk k))) fun j₁ _ ↦
      integrable_finsetSum (Finset.univ : Finset (Fin (nk l₁))) fun i₂ _ ↦
      integrable_finsetSum (Finset.univ : Finset (Fin (nk l₂))) fun j₂ _ ↦
      hint_inner l₁ l₂ i₁ j₁ i₂ j₂]
    refine Finset.sum_congr rfl fun i₁ _ ↦ ?_
    rw [integral_finsetSum (Finset.univ : Finset (Fin (nk k))) fun j₁ _ ↦
      integrable_finsetSum (Finset.univ : Finset (Fin (nk l₁))) fun i₂ _ ↦
      integrable_finsetSum (Finset.univ : Finset (Fin (nk l₂))) fun j₂ _ ↦
      hint_inner l₁ l₂ i₁ j₁ i₂ j₂]
    refine Finset.sum_congr rfl fun j₁ _ ↦ ?_
    rw [integral_finsetSum (Finset.univ : Finset (Fin (nk l₁))) fun i₂ _ ↦
      integrable_finsetSum (Finset.univ : Finset (Fin (nk l₂))) fun j₂ _ ↦
      hint_inner l₁ l₂ i₁ j₁ i₂ j₂]
    refine Finset.sum_congr rfl fun i₂ _ ↦ ?_
    exact integral_finsetSum (Finset.univ : Finset (Fin (nk l₂))) fun j₂ _ ↦
      hint_inner l₁ l₂ i₁ j₁ i₂ j₂
  rw [hsum_push]
  have hsum_reduce :
      ∑ l₁ ∈ Finset.univ.erase k, ∑ l₂ ∈ Finset.univ.erase k,
        ∑ i₁ : Fin (nk k), ∑ j₁ : Fin (nk k),
          ∑ i₂ : Fin (nk l₁), ∑ j₂ : Fin (nk l₂),
            ∫ Y : MultiSampleSpace p K nk,
              ⟪degenerateKernel ν h k l₁ (Y k i₁) (Y l₁ i₂),
                degenerateKernel ν h k l₂ (Y k j₁) (Y l₂ j₂)⟫
            ∂(multiSampleMeasure nk ν) =
      ∑ l ∈ Finset.univ.erase k, (nk k : ℝ) * (nk l : ℝ) *
        ∫ z : EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin p),
          ‖degenerateKernel ν h k l z.1 z.2‖ ^ 2 ∂((ν k).prod (ν l)) := by
    refine Finset.sum_congr rfl fun l₁ hl₁ ↦ ?_
    have hl₁_ne : l₁ ≠ k := Finset.ne_of_mem_erase hl₁
    rw [Finset.sum_eq_single_of_mem l₁ hl₁]
    · have hdiag_i₁ : ∀ i₁ : Fin (nk k), ∑ j₁ : Fin (nk k),
          ∑ i₂ : Fin (nk l₁), ∑ j₂ : Fin (nk l₁),
            ∫ Y : MultiSampleSpace p K nk,
              ⟪degenerateKernel ν h k l₁ (Y k i₁) (Y l₁ i₂),
                degenerateKernel ν h k l₁ (Y k j₁) (Y l₁ j₂)⟫
            ∂(multiSampleMeasure nk ν) =
          (nk l₁ : ℝ) *
            ∫ z : EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin p),
              ‖degenerateKernel ν h k l₁ z.1 z.2‖ ^ 2 ∂((ν k).prod (ν l₁)) := by
        intro i₁
        rw [Finset.sum_eq_single_of_mem i₁ (Finset.mem_univ i₁)]
        · have hdiag_i₂ : ∀ i₂ : Fin (nk l₁), ∑ j₂ : Fin (nk l₁),
              ∫ Y : MultiSampleSpace p K nk,
                ⟪degenerateKernel ν h k l₁ (Y k i₁) (Y l₁ i₂),
                  degenerateKernel ν h k l₁ (Y k i₁) (Y l₁ j₂)⟫
              ∂(multiSampleMeasure nk ν) =
              ∫ z : EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin p),
                ‖degenerateKernel ν h k l₁ z.1 z.2‖ ^ 2 ∂((ν k).prod (ν l₁)) := by
            intro i₂
            rw [Finset.sum_eq_single_of_mem i₂ (Finset.mem_univ i₂)]
            · simp_rw [real_inner_self_eq_norm_sq]
              have hmp := measurePreserving_pair_sample (nk := nk) (ν := ν)
                (idx₁ := ⟨k, i₁⟩) (idx₂ := ⟨l₁, i₂⟩)
                (fun hEq ↦ hl₁_ne (congrArg Sigma.fst hEq).symm)
              have hmeas : AEStronglyMeasurable
                  (fun z : EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin p) ↦
                    ‖degenerateKernel ν h k l₁ z.1 z.2‖ ^ 2)
                  ((ν k).prod (ν l₁)) :=
                ((memLp_degenerateKernel hh_mem k l₁).aestronglyMeasurable.norm.pow 2)
              rw [← hmp.map_eq] at hmeas
              rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable hmeas]
            · intro j₂ _ hj₂
              exact integral_inner_degenerateKernel_eq_zero_of_ne hh_mem hh_anti hl₁_ne hl₁_ne
                (fun hEq ↦ hj₂ (Fin.ext (by simpa using hEq.symm)))
          simp_rw [hdiag_i₂, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        · intro j₁ _ hj₁
          refine Finset.sum_eq_zero fun i₂ _ ↦ Finset.sum_eq_zero fun j₂ _ ↦ ?_
          exact integral_inner_degenerateKernel_eq_zero_of_ne hh_mem hh_anti hl₁_ne hl₁_ne
            (fun hEq ↦ hj₁ (congrArg Prod.fst hEq).symm)
      simp_rw [hdiag_i₁, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        mul_assoc]
    · intro l₂ hl₂ hl₂₁
      have hl₂_ne : l₂ ≠ k := Finset.ne_of_mem_erase hl₂
      refine Finset.sum_eq_zero fun i₁ _ ↦ Finset.sum_eq_zero fun j₁ _ ↦
        Finset.sum_eq_zero fun i₂ _ ↦ Finset.sum_eq_zero fun j₂ _ ↦ ?_
      exact integral_inner_degenerateKernel_eq_zero_of_ne hh_mem hh_anti hl₁_ne hl₂_ne
        (fun hEq ↦ hl₂₁ (congrArg Prod.fst (congrArg Prod.snd hEq)).symm)
  rw [hsum_reduce, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  have hnk_ne : (nk k : ℝ) ≠ 0 := (hnk_pos k).ne'
  have hN_ne : N ≠ 0 := hN_pos.ne'
  field_simp [hnk_ne, hN_ne]

/-- Uniform `L²` upper bound on the weighted degenerate U-statistic remainder when each
off-diagonal second moment `E[‖h̄_{k,l}‖²]` is at most `M`. -/
theorem integral_norm_sq_weighted_uStatRemainder_le {p K : ℕ} {nk : Fin K → ℕ}
    (hnk : ∀ k, 0 < nk k) {ν : Fin K → Measure (EuclideanSpace ℝ (Fin p))}
    [∀ k, IsProbabilityMeasure (ν k)]
    {h : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)}
    (hh_mem : ∀ k l, MemLp (fun z : EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin p) ↦
      h z.1 z.2) 2 ((ν k).prod (ν l)))
    (hh_anti : IsAntisymmetricKernel h) (k : Fin K) {M : ℝ} (hM : 0 ≤ M)
    (hle : ∀ l ≠ k, ∫ z : EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin p),
      ‖degenerateKernel ν h k l z.1 z.2‖ ^ 2 ∂((ν k).prod (ν l)) ≤ M) :
    ∫ Y : MultiSampleSpace p K nk,
        ‖√(nk k : ℝ) • (((∑ r : Fin K, nk r : ℕ) : ℝ)⁻¹ •
          ∑ l : Fin K, (nk l : ℝ) • uStatRemainder nk ν h Y k l)‖ ^ 2
      ∂(multiSampleMeasure nk ν) ≤
      ((∑ r : Fin K, nk r : ℕ) : ℝ)⁻¹ * M := by
  rw [integral_norm_sq_weighted_uStatRemainder hnk hh_mem hh_anti k]
  set N : ℝ := ((∑ r : Fin K, nk r : ℕ) : ℝ)
  have hN_nonneg : 0 ≤ N := Nat.cast_nonneg _
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hN_nonneg)
  calc ∑ l ∈ Finset.univ.erase k, ((nk l : ℝ) / N) *
        ∫ z : EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin p),
          ‖degenerateKernel ν h k l z.1 z.2‖ ^ 2 ∂((ν k).prod (ν l))
    _ ≤ ∑ l ∈ Finset.univ.erase k, ((nk l : ℝ) / N) * M := by
      refine Finset.sum_le_sum fun l hl ↦ ?_
      exact mul_le_mul_of_nonneg_left (hle l (Finset.ne_of_mem_erase hl))
        (div_nonneg (Nat.cast_nonneg _) hN_nonneg)
    _ = (∑ l ∈ Finset.univ.erase k, (nk l : ℝ) / N) * M := (Finset.sum_mul _ _ _).symm
    _ ≤ 1 * M := by
      refine mul_le_mul_of_nonneg_right ?_ hM
      rw [← Finset.sum_div]
      refine div_le_one_of_le₀ ?_ hN_nonneg
      have hsub : Finset.sum (Finset.univ.erase k) (fun l : Fin K ↦ (nk l : ℝ)) ≤
          Finset.sum (Finset.univ : Finset (Fin K)) (fun l : Fin K ↦ (nk l : ℝ)) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset k Finset.univ)
          (fun _ _ _ ↦ Nat.cast_nonneg _)
      simpa only [N, Nat.cast_sum] using hsub
    _ = M := one_mul M

/-- Square-integrability of the weighted degenerate U-statistic remainder on
`MultiSampleSpace p K nk`. -/
theorem integrable_norm_sq_weighted_uStatRemainder {p K : ℕ} {nk : Fin K → ℕ}
    {ν : Fin K → Measure (EuclideanSpace ℝ (Fin p))} [∀ k, IsProbabilityMeasure (ν k)]
    {h : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)}
    (hh_mem : ∀ k l, MemLp (fun z : EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin p) ↦
      h z.1 z.2) 2 ((ν k).prod (ν l)))
    (hh_anti : IsAntisymmetricKernel h) (k : Fin K) :
    Integrable (fun Y : MultiSampleSpace p K nk ↦
        ‖√(nk k : ℝ) • (((∑ r : Fin K, nk r : ℕ) : ℝ)⁻¹ •
          ∑ l : Fin K, (nk l : ℝ) • uStatRemainder nk ν h Y k l)‖ ^ 2)
      (multiSampleMeasure nk ν) := by
  have hm_rem : ∀ l : Fin K,
      MemLp (fun Y : MultiSampleSpace p K nk ↦ (nk l : ℝ) • uStatRemainder nk ν h Y k l)
        2 (multiSampleMeasure nk ν) := fun l ↦ by
    simp_rw [uStatRemainder_def]
    have hm_i : ∀ i : Fin (nk k),
        MemLp (fun Y : MultiSampleSpace p K nk ↦
          ∑ j : Fin (nk l), degenerateKernel ν h k l (Y k i) (Y l j))
          2 (multiSampleMeasure nk ν) := fun i ↦
      (memLp_finsetSum' (Finset.univ : Finset (Fin (nk l))) fun j _ ↦
        memLp_degenerateKernel_sample hh_mem hh_anti k l i j).ae_eq
        (Eventually.of_forall fun Y ↦ by simp [Finset.sum_apply])
    have hm_ij : MemLp (fun Y : MultiSampleSpace p K nk ↦
        ∑ i : Fin (nk k), ∑ j : Fin (nk l), degenerateKernel ν h k l (Y k i) (Y l j))
        2 (multiSampleMeasure nk ν) :=
      (memLp_finsetSum' (Finset.univ : Finset (Fin (nk k))) fun i _ ↦ hm_i i).ae_eq
        (Eventually.of_forall fun Y ↦ by simp [Finset.sum_apply])
    exact (hm_ij.const_smul (((nk k : ℝ) * (nk l : ℝ))⁻¹)).const_smul (nk l : ℝ)
  have hm_sum : MemLp (fun Y : MultiSampleSpace p K nk ↦
      ∑ l : Fin K, (nk l : ℝ) • uStatRemainder nk ν h Y k l)
      2 (multiSampleMeasure nk ν) :=
    (memLp_finsetSum' (Finset.univ : Finset (Fin K)) fun l _ ↦ hm_rem l).ae_eq
      (Eventually.of_forall fun Y ↦ by simp [Finset.sum_apply])
  have hm := (hm_sum.const_smul (((∑ r : Fin K, nk r : ℕ) : ℝ)⁻¹)).const_smul (√(nk k : ℝ))
  exact (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).1 hm

end HoeffdingRemainder

end Papers.arxiv_2403_16328
