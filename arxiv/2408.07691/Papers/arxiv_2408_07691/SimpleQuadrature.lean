module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrew Horning, Adam R. Gerlach, "A family
   of high-order accurate contour integral methods for strongly continuous semigroups",
   arXiv:2408.07691, https://arxiv.org/abs/2408.07691. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2408_07691.BromwichInversion
public import PaperLib.NumericalAnalysis.Approximation.BanachStripTrapezoidal

import PaperLib.Analysis.SpecialFunctions.ArctanResolvent
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Second-Order Regularized Trapezoidal Quadrature Scheme and Error Bounds

This module formalizes the simple second-order rational regularizer
$r(z) = (\delta + a - z)^{-2}$ ($a > 0$), the $2N + 1$-point trapezoidal quadrature approximation
(`simpleTrapezoidalApprox`), the discretization and truncation error decomposition
(`simpleDiscretizationError`, `simpleTruncationError`), and the explicit error bounds of
Theorem 2 (`simple_trap_rule_error`) of Horning--Gerlach.

## Main declarations

* `Papers.arxiv_2408_07691.simpleRegularizer`: second-order rational regularizer
  $r(z) = (\delta + a - z)^{-2}$.
* `Papers.arxiv_2408_07691.simpleRegularizerInvOp`: operator inverse
  $r(A)^{-1} = (\delta + a - A)^2$ on $D(A^2)$.
* `Papers.arxiv_2408_07691.simpleTrapezoidalApprox`: $(2N+1)$-node trapezoidal approximation on
  $\mathrm{Re}\,z = \delta$ with spacing $h$.
* `Papers.arxiv_2408_07691.simpleInfiniteTrapSum`: infinite trapezoidal series $S_h(t;\delta)$ on
  $\mathrm{Re}\,z = \delta$.
* `Papers.arxiv_2408_07691.simpleDiscretizationError`,
  `Papers.arxiv_2408_07691.simpleTruncationError`: discretization and truncation error norms.
* `Papers.arxiv_2408_07691.simple_trap_rule_error`: explicit discretization and truncation
  error bounds for $x \in D(A^2)$ with $\sigma = \min(\delta, a)$ (Theorem 2).

## Source correspondence

`sn-article.tex` (`arXiv:2408.07691`):
* Section 3.1, Equations (7)--(8):
  `simpleRegularizer`, `simpleRegularizerInvOp`, `simpleTrapezoidalApprox`.
* Section 3.1, Theorem 2, and Section 5: `simpleInfiniteTrapSum`,
  `simpleDiscretizationError`, `simpleTruncationError`, `simple_trap_rule_error`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Set Topology
open scoped Interval
open TauCeti.Semigroups

namespace Papers.arxiv_2408_07691

private lemma differentiableOn_finset_prod {ι : Type*} (s : Finset ι)
    (f : ι → ℂ → ℂ) {U : Set ℂ} (hf : ∀ i ∈ s, DifferentiableOn ℂ (f i) U) :
    DifferentiableOn ℂ (fun z ↦ ∏ i ∈ s, f i z) U := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have h1 : DifferentiableOn ℂ (f a) U := hf a (Finset.mem_insert_self a s)
    have h2 : DifferentiableOn ℂ (fun z ↦ ∏ i ∈ s, f i z) U :=
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hprod : (fun z ↦ ∏ i ∈ insert a s, f i z) = fun z ↦ f a z * ∏ i ∈ s, f i z :=
      funext fun z ↦ Finset.prod_insert ha
    rw [hprod]
    exact h1.mul h2

section EvenTailIntegral

/-- Left-endpoint Riemann upper bound on the symmetric tail of an even nonnegative function that
is continuous and antitone on $[0, \infty)$. -/
theorem even_antitone_tsum_tail_le {φ : ℝ → ℝ} (hcont : Continuous φ)
    (hnonneg : ∀ s : ℝ, 0 ≤ φ s) (heven : ∀ s : ℝ, φ (-s) = φ s)
    (hantitone : AntitoneOn φ (Set.Ici 0)) (hint : IntegrableOn φ (Set.Ioi 0))
    {h : ℝ} (hh : 0 < h) (N : ℕ) :
    Summable (fun k : ℤ ↦ φ (h * (k : ℝ))) ∧
      (∑' k : ℤ, φ (h * (k : ℝ))) -
          ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), φ (h * (k : ℝ)) ≤
        (2 / h) * ∫ s in Set.Ioi (h * (N : ℝ)), φ s := by
  have h_step : ∀ k : ℕ,
      φ (h * ((k + 1 : ℕ) : ℝ)) ≤ (1 / h) * ∫ s in (h * (k : ℝ))..(h * ((k + 1 : ℕ) : ℝ)), φ s := by
    intro k
    have hle : h * (k : ℝ) ≤ h * ((k + 1 : ℕ) : ℝ) := by
      push_cast; nlinarith
    have hmono : ∫ _s in (h * (k : ℝ))..(h * ((k + 1 : ℕ) : ℝ)), φ (h * ((k + 1 : ℕ) : ℝ)) ≤
        ∫ s in (h * (k : ℝ))..(h * ((k + 1 : ℕ) : ℝ)), φ s := by
      refine intervalIntegral.integral_mono_on hle (intervalIntegrable_const)
        (hcont.intervalIntegrable _ _) fun s hs ↦ ?_
      refine hantitone ?_ ?_ hs.2
      · rw [mem_Ici]; exact le_trans (by positivity) hs.1
      · rw [mem_Ici]; positivity
    rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
    have hdiff : h * ((k + 1 : ℕ) : ℝ) - h * (k : ℝ) = h := by push_cast; ring
    rw [hdiff] at hmono
    rw [one_div, inv_mul_eq_div, le_div_iff₀ hh]
    linarith
  have h_partial : ∀ (M_idx K : ℕ),
      ∑ j ∈ Finset.range K, φ (h * ((M_idx + 1 + j : ℕ) : ℝ)) ≤
        (1 / h) * ∫ s in Set.Ioi (h * (M_idx : ℝ)), φ s := by
    intro M_idx K
    have h_tele : ∀ K : ℕ,
        ∑ j ∈ Finset.range K, φ (h * ((M_idx + 1 + j : ℕ) : ℝ)) ≤
          (1 / h) * ∫ s in (h * (M_idx : ℝ))..(h * ((M_idx + K : ℕ) : ℝ)), φ s := by
      intro K
      induction K with
      | zero => simp
      | succ K ih =>
        rw [Finset.sum_range_succ]
        have h_next := h_step (M_idx + K)
        have h_adj : (∫ s in (h * (M_idx : ℝ))..(h * ((M_idx + K : ℕ) : ℝ)), φ s) +
            (∫ s in (h * ((M_idx + K : ℕ) : ℝ))..(h * ((M_idx + K + 1 : ℕ) : ℝ)), φ s) =
            ∫ s in (h * (M_idx : ℝ))..(h * ((M_idx + (K + 1) : ℕ) : ℝ)), φ s := by
          have heq : M_idx + K + 1 = M_idx + (K + 1) := by omega
          rw [heq]
          exact intervalIntegral.integral_add_adjacent_intervals
            (hcont.intervalIntegrable _ _) (hcont.intervalIntegrable _ _)
        have heq1 : M_idx + 1 + K = M_idx + K + 1 := by omega
        rw [heq1]
        exact (add_le_add ih h_next).trans_eq (by rw [← mul_add, h_adj])
    refine (h_tele K).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    have hle_K : h * (M_idx : ℝ) ≤ h * ((M_idx + K : ℕ) : ℝ) := by
      push_cast; nlinarith
    rw [intervalIntegral.integral_of_le hle_K]
    refine setIntegral_mono_set (hint.mono_set (Ioi_subset_Ioi (by positivity)))
      (Eventually.of_forall fun s ↦ hnonneg s)
      (Eventually.of_forall fun s hs ↦ mem_Ioi.mpr hs.1)
  have h_sum_shift : ∀ M_idx : ℕ,
      Summable (fun j : ℕ ↦ φ (h * ((M_idx + 1 + j : ℕ) : ℝ))) ∧
        ∑' j : ℕ, φ (h * ((M_idx + 1 + j : ℕ) : ℝ)) ≤
          (1 / h) * ∫ s in Set.Ioi (h * (M_idx : ℝ)), φ s := by
    intro M_idx
    have hs : Summable (fun j : ℕ ↦ φ (h * ((M_idx + 1 + j : ℕ) : ℝ))) :=
      summable_of_sum_range_le (fun j ↦ hnonneg _) (h_partial M_idx)
    exact ⟨hs, hs.tsum_le_of_sum_range_le (h_partial M_idx)⟩
  have h_sum_nat : Summable (fun k : ℕ ↦ φ (h * (k : ℝ))) := by
    rw [← summable_nat_add_iff 1]
    simpa [Nat.add_comm] using (h_sum_shift 0).1
  have h_sum_int : Summable (fun k : ℤ ↦ φ (h * (k : ℝ))) := by
    rw [summable_int_iff_summable_nat_and_neg]
    refine ⟨h_sum_nat, ?_⟩
    exact h_sum_nat.congr fun k ↦ by
      rw [Int.cast_neg, Int.cast_natCast, mul_neg, heven]
  refine ⟨h_sum_int, ?_⟩
  have h_tsum_split : (∑' k : ℤ, φ (h * (k : ℝ))) =
      (∑' k : ℕ, φ (h * (k : ℝ))) + ∑' k : ℕ, φ (h * ((k + 1 : ℕ) : ℝ)) := by
    have h_neg1 : Summable (fun k : ℕ ↦ φ (h * ((-(k + 1 : ℤ) : ℤ) : ℝ))) := by
      have heq : (fun k : ℕ ↦ φ (h * ((-(k + 1 : ℤ) : ℤ) : ℝ))) =
          fun k : ℕ ↦ φ (h * ((0 + 1 + k : ℕ) : ℝ)) := by
        ext k
        have harg : h * ((-(k + 1 : ℤ) : ℤ) : ℝ) = -(h * ((0 + 1 + k : ℕ) : ℝ)) := by
          push_cast; ring
        rw [harg, heven]
      rw [heq]
      exact (h_sum_shift 0).1
    have h_pos_neg := tsum_of_nat_of_neg_add_one
      (f := fun k : ℤ ↦ φ (h * (k : ℝ))) h_sum_nat h_neg1
    rw [h_pos_neg]
    congr 1
    refine tsum_congr fun k ↦ ?_
    rw [← heven]
    congr 1
    push_cast
    ring
  have h_fin_split : (∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), φ (h * (k : ℝ))) =
      (∑ k ∈ Finset.range (N + 1), φ (h * (k : ℝ))) +
        ∑ k ∈ Finset.range N, φ (h * ((k + 1 : ℕ) : ℝ)) := by
    have h_disj : Disjoint
        ((Finset.range (N + 1)).image (fun k : ℕ ↦ (k : ℤ)))
        ((Finset.range N).image (fun k : ℕ ↦ -((k + 1 : ℕ) : ℤ))) := by
      rw [Finset.disjoint_left]
      intro z hz1 hz2
      rcases Finset.mem_image.mp hz1 with ⟨a, _, rfl⟩
      rcases Finset.mem_image.mp hz2 with ⟨b, _, hb⟩
      omega
    have h_union : Finset.Icc (-(N : ℤ)) (N : ℤ) =
        ((Finset.range (N + 1)).image (fun k : ℕ ↦ (k : ℤ))) ∪
          ((Finset.range N).image (fun k : ℕ ↦ -((k + 1 : ℕ) : ℤ))) := by
      ext z
      simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_image, Finset.mem_range]
      constructor
      · intro ⟨h1, h2⟩
        rcases le_or_gt 0 z with hz | hz
        · lift z to ℕ using hz
          left; refine ⟨z, by omega, rfl⟩
        · right
          refine ⟨(-z - 1).toNat, by omega, by omega⟩
      · rintro (⟨a, ha, rfl⟩ | ⟨b, hb, rfl⟩) <;> omega
    rw [h_union, Finset.sum_union h_disj,
      Finset.sum_image (fun a _ b _ hab ↦ by omega),
      Finset.sum_image (fun a _ b _ hab ↦ by omega)]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← heven]
    congr 1
    push_cast
    ring
  have h_tail1 : (∑' k : ℕ, φ (h * (k : ℝ))) -
      ∑ k ∈ Finset.range (N + 1), φ (h * (k : ℝ)) =
      ∑' j : ℕ, φ (h * ((N + 1 + j : ℕ) : ℝ)) := by
    rw [← h_sum_nat.sum_add_tsum_nat_add (N + 1)]
    have heq : (∑' j : ℕ, φ (h * ((j + (N + 1) : ℕ) : ℝ))) =
        ∑' j : ℕ, φ (h * ((N + 1 + j : ℕ) : ℝ)) := by
      congr 1; ext j; rw [Nat.add_comm]
    rw [heq]; ring
  have h_sum_nat1 : Summable (fun k : ℕ ↦ φ (h * ((k + 1 : ℕ) : ℝ))) := by
    simpa [Nat.add_comm] using (h_sum_shift 0).1
  have h_tail2 : (∑' k : ℕ, φ (h * ((k + 1 : ℕ) : ℝ))) -
      ∑ k ∈ Finset.range N, φ (h * ((k + 1 : ℕ) : ℝ)) =
      ∑' j : ℕ, φ (h * ((N + 1 + j : ℕ) : ℝ)) := by
    have hsplit_N := (h_sum_nat1.sum_add_tsum_nat_add N).symm
    have h_tsum_eq : (∑' j : ℕ, φ (h * ((((j + N) + 1 : ℕ)) : ℝ))) =
        ∑' j : ℕ, φ (h * ((N + 1 + j : ℕ) : ℝ)) := by
      refine tsum_congr fun j ↦ ?_
      congr 2; push_cast; ring
    rw [← h_tsum_eq]
    linarith [hsplit_N]
  have h_diff_eq : (∑' k : ℤ, φ (h * (k : ℝ))) -
      ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), φ (h * (k : ℝ)) =
      2 * ∑' j : ℕ, φ (h * ((N + 1 + j : ℕ) : ℝ)) := by
    rw [h_tsum_split, h_fin_split]
    linarith [h_tail1, h_tail2]
  have h_bound := (h_sum_shift N).2
  calc (∑' k : ℤ, φ (h * (k : ℝ))) -
        ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), φ (h * (k : ℝ))
      = 2 * ∑' j : ℕ, φ (h * ((N + 1 + j : ℕ) : ℝ)) := h_diff_eq
    _ ≤ 2 * ((1 / h) * ∫ s in Set.Ioi (h * (N : ℝ)), φ s) :=
        mul_le_mul_of_nonneg_left h_bound zero_le_two
    _ = (2 / h) * ∫ s in Set.Ioi (h * (N : ℝ)), φ s := by ring

end EvenTailIntegral

section SimpleScheme

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]

/-- Second-order rational regularizer $r(z) = (\delta + a - z)^{-2}$ ($a > 0$). -/
@[expose] def simpleRegularizer (δ a : ℝ) : ℂ → ℂ :=
  poleRegularizer (fun _ : Fin 2 ↦ ((δ + a : ℝ) : ℂ))

/-- Operator inverse $r(A)^{-1} = (\delta + a - A)^2$ acting on $D(A^2)$. -/
@[expose] def simpleRegularizerInvOp (A : X →ₗ.[ℂ] X) (δ a : ℝ) (x : A.domainPow 2) : X :=
  polePolyInvOp A (fun _ : Fin 2 ↦ ((δ + a : ℝ) : ℂ)) x

theorem simpleRegularizerInvOp_def (A : X →ₗ.[ℂ] X) (δ a : ℝ) (x : A.domainPow 2) :
    simpleRegularizerInvOp A δ a x =
      polePolyInvOp A (fun _ : Fin 2 ↦ ((δ + a : ℝ) : ℂ)) x := rfl

/-- $(2N + 1)$-node trapezoidal approximation to $\exp(At)x$ using the second-order regularizer
$r(z) = (\delta + a - z)^{-2}$ on $\mathrm{Re}\,z = \delta$ with spacing $h$. -/
def simpleTrapezoidalApprox (A : X →ₗ.[ℂ] X) (δ a h : ℝ) (N : ℕ) (t : ℝ)
    (x : A.domainPow 2) : X :=
  ((h / (2 * Real.pi) : ℝ)) •
    ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
      regBromwichIntegrand A (simpleRegularizer δ a) t (simpleRegularizerInvOp A δ a x)
        ((δ : ℂ) + ((h * (k : ℝ) : ℝ) : ℂ) * Complex.I)

/-- Infinite trapezoidal quadrature series $S_h(t; \delta)$ for the second-order regularizer
$r(z) = (\delta + a - z)^{-2}$. -/
def simpleInfiniteTrapSum (A : X →ₗ.[ℂ] X) (δ a h t : ℝ)
    (x : A.domainPow 2) : X :=
  (h : ℂ) •
    ∑' k : ℤ,
      regBromwichStripIntegrand A (simpleRegularizer δ a) δ t (simpleRegularizerInvOp A δ a x)
        ((h * (k : ℝ) : ℝ) : ℂ)

/-- Discretization error $\|K(t)x - S_h(t; \delta)\|$ of the second-order scheme. -/
def simpleDiscretizationError (S : StronglyContinuousSemigroup X)
    (hS : S.IsComplexLinear) (δ a h t : ℝ) (x : (S.complexGenerator hS).domainPow 2) : ℝ :=
  ‖S.realOperator t (x : X) - simpleInfiniteTrapSum (S.complexGenerator hS) δ a h t x‖

/-- Truncation error $\|S_h(t; \delta) - S_h^N(t; \delta)\|$ of the second-order scheme. -/
def simpleTruncationError (A : X →ₗ.[ℂ] X) (δ a h : ℝ) (N : ℕ) (t : ℝ)
    (x : A.domainPow 2) : ℝ :=
  ‖simpleInfiniteTrapSum A δ a h t x - simpleTrapezoidalApprox A δ a h N t x‖

private lemma norm_simpleRegularizer_vert (δ a u v : ℝ) :
    ‖simpleRegularizer δ a (((δ - u : ℝ) : ℂ) + (v : ℂ) * Complex.I)‖ =
      ((a + u) ^ 2 + v ^ 2)⁻¹ := by
  rw [simpleRegularizer, poleRegularizer_const, norm_pow, norm_inv, inv_pow,
    ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp only [sub_re, ofReal_re, add_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
    sub_self, add_zero, sub_im, zero_sub, add_im, zero_add, mul_im]
  congr 1
  ring

/-- **Error bounds for the second-order trapezoidal scheme** (Theorem 2 of Horning--Gerlach):
for $\delta > 0$, $a > 0$, $h > 0$, $t > 0$, $N \in \mathbb{N}$,
and $x \in D(A^2)$, with $\sigma = \min(\delta, a)$:
$$E_{\rm D} \le \frac{M e^{\delta t}}{\delta a}
\left[\frac{4 e^{\sigma t / 2}}{e^{\sigma \pi / h} - 1}\right] \|(\delta + a - A)^2 x\|,
\qquad
E_{\rm T} \le \frac{M e^{\delta t}}{\delta a}
\left[\frac{1}{2} - \frac{1}{\pi}\arctan\!\left(\frac{h N}{a}\right)\right]
\|(\delta + a - A)^2 x\|.$$ -/
theorem simple_trap_rule_error [CompleteSpace X]
    (S : StronglyContinuousSemigroup X) (hS : S.IsComplexLinear)
    {M : ℝ} (hb : S.HasGrowthBound 0 M) {δ a h t : ℝ} (hδ : 0 < δ) (ha : 0 < a) (hh : 0 < h)
    (ht : 0 < t) (N : ℕ) (x : (S.complexGenerator hS).domainPow 2) :
    simpleDiscretizationError S hS δ a h t x ≤
        (M * Real.exp (δ * t) / (δ * a)) *
          (4 * Real.exp (min δ a * t / 2) / (Real.exp (min δ a * Real.pi / h) - 1)) *
          ‖simpleRegularizerInvOp (S.complexGenerator hS) δ a x‖ ∧
      simpleTruncationError (S.complexGenerator hS) δ a h N t x ≤
        (M * Real.exp (δ * t) / (δ * a)) *
          (1 / 2 - Real.arctan (h * (N : ℝ) / a) / Real.pi) *
          ‖simpleRegularizerInvOp (S.complexGenerator hS) δ a x‖ ∧
      ‖S.realOperator t (x : X) -
          simpleTrapezoidalApprox (S.complexGenerator hS) δ a h N t x‖ ≤
        simpleDiscretizationError S hS δ a h t x +
          simpleTruncationError (S.complexGenerator hS) δ a h N t x := by
  let A := S.complexGenerator hS
  let y := simpleRegularizerInvOp A δ a x
  let σ : ℝ := min δ a
  have hσ_pos : 0 < σ := lt_min hδ ha
  have hσ_le_δ : σ ≤ δ := min_le_left δ a
  have hσ_le_a : σ ≤ a := min_le_right δ a
  let d : ℝ := σ / 2
  have hd_pos : 0 < d := by positivity
  have hd_lt_δ : d < δ := by dsimp [d]; linarith
  have hM0 : 0 ≤ M := le_trans zero_le_one hb.one_le
  -- 1. Strip holomorphy and uniform L¹ bound on |Im w| < σ / 2
  have hr_diff : DifferentiableOn ℂ (simpleRegularizer δ a)
      {z : ℂ | δ - d < z.re ∧ z.re < δ + d} := by
    dsimp [simpleRegularizer]
    refine differentiableOn_finset_prod Finset.univ _ fun _ _ ↦ ?_
    refine ((differentiable_const _).sub differentiable_id).differentiableOn.inv fun z hz heq ↦ ?_
    have hre := congrArg Complex.re heq
    simp only [sub_re, ofReal_re, zero_re] at hre
    have hd_lt_a : d < a := by dsimp [d]; linarith
    linarith [hz.2]
  have hr_int : ∀ b ∈ Set.Ioo (-d) d,
      Integrable (fun s : ℝ ↦ simpleRegularizer δ a (((δ - b : ℝ) : ℂ) + (s : ℂ) * Complex.I)) := by
    intro b hb_mem
    have hbd_a : d ≤ a := by dsimp [d]; linarith
    have hab_pos : 0 < a + b := by linarith [hb_mem.1]
    have hcont : Continuous
        (fun s : ℝ ↦ simpleRegularizer δ a (((δ - b : ℝ) : ℂ) + (s : ℂ) * Complex.I)) := by
      have h_eq : (fun s : ℝ ↦ simpleRegularizer δ a (((δ - b : ℝ) : ℂ) + (s : ℂ) * Complex.I)) =
          fun s : ℝ ↦ (((δ + a : ℝ) : ℂ) - (((δ - b : ℝ) : ℂ) + (s : ℂ) * Complex.I))⁻¹ ^ 2 := by
        ext s; rw [simpleRegularizer, poleRegularizer_const]
      rw [h_eq]
      refine ((continuous_const.sub (continuous_const.add
        (Complex.continuous_ofReal.mul continuous_const))).inv₀ fun s heq ↦ ?_).pow 2
      have hre := congrArg Complex.re heq; simp at hre; linarith
    have hint_div : Integrable (fun s : ℝ ↦ ((a + b)⁻¹ ^ 2) * (1 + (s / (a + b)) ^ 2)⁻¹) :=
      (integrable_inv_one_add_sq.comp_div hab_pos.ne').const_mul ((a + b)⁻¹ ^ 2)
    refine hint_div.mono' hcont.aestronglyMeasurable (Eventually.of_forall fun s ↦ ?_)
    rw [norm_simpleRegularizer_vert]
    have hsq : (a + b) ^ 2 + s ^ 2 = (a + b) ^ 2 * (1 + (s / (a + b)) ^ 2) := by
      field_simp [hab_pos.ne']
    rw [hsq, mul_inv, ← inv_pow]
  have hr_L1 : ∀ b ∈ Set.Ioo (-d) d,
      ∫ s : ℝ, ‖simpleRegularizer δ a (((δ - b : ℝ) : ℂ) + (s : ℂ) * Complex.I)‖ ≤
        2 * Real.pi / a := by
    intro b hb_mem
    have hd_half_a : d ≤ a / 2 := by dsimp [d]; linarith
    have hab_pos : 0 < a + b := by linarith [hb_mem.1]
    have ha_half : a / 2 ≤ a + b := by linarith [hb_mem.1]
    have heq : (fun s : ℝ ↦ ‖simpleRegularizer δ a (((δ - b : ℝ) : ℂ) + (s : ℂ) * Complex.I)‖) =
        fun s : ℝ ↦ 1 / (s ^ 2 + (a + b) ^ 2) := by
      ext s; rw [norm_simpleRegularizer_vert, one_div, add_comm]
    rw [heq]
    have hfull : Integrable (fun s : ℝ ↦ 1 / (s ^ 2 + (a + b) ^ 2)) := by
      have h0 := (hr_int b hb_mem).norm
      refine h0.congr (Eventually.of_forall fun s ↦ ?_)
      exact congrFun heq s
    have hfull_eq : (∫ s : ℝ, 1 / (s ^ 2 + (a + b) ^ 2)) = Real.pi / (a + b) := by
      rw [← integral_add_compl measurableSet_Ioi hfull, compl_Ioi]
      · have hIic : (∫ s in Iic (0 : ℝ), 1 / (s ^ 2 + (a + b) ^ 2)) =
            ∫ s in Ioi (0 : ℝ), 1 / (s ^ 2 + (a + b) ^ 2) := by
          have h := integral_comp_neg_Ioi (0 : ℝ) (fun s : ℝ ↦ 1 / (s ^ 2 + (a + b) ^ 2))
          simpa using h.symm
        rw [hIic, ← two_mul, Real.setIntegral_Ioi_one_div_sq_add_sq hab_pos]
        simp only [Real.arctan_zero, zero_div]
        ring
    rw [hfull_eq]
    calc Real.pi / (a + b) ≤ Real.pi / (a / 2) :=
          div_le_div_of_nonneg_left Real.pi_pos.le (by positivity) ha_half
      _ = 2 * Real.pi / a := by field_simp [ha.ne']
  obtain ⟨hf_diff, hf_int, hf_L1⟩ :=
    strip_int_bound_of_width S hS hb (t := t) hd_lt_δ (simpleRegularizer δ a) hr_diff hr_int hr_L1 y
  let C_f : ℝ :=
    (2 * M / δ) * (Real.exp (δ * t) * Real.exp (σ * t / 2) / (2 * Real.pi)) *
      (2 * Real.pi / a) * ‖y‖
  have hf_L1_unif : ∀ b ∈ Set.Ioo (-d) d,
      ∫ s : ℝ, ‖regBromwichStripIntegrand A (simpleRegularizer δ a) δ t y
        ((s : ℂ) + (b : ℂ) * Complex.I)‖ ≤ C_f := by
    intro b hb_mem
    have hd_half : d ≤ δ / 2 := by dsimp [d]; linarith
    have hδb_lo : δ / 2 ≤ δ - b := by linarith [hb_mem.2]
    have hδb_hi : δ - b ≤ δ + σ / 2 := by dsimp [d] at hb_mem; linarith [hb_mem.1]
    have hfrac : M / (δ - b) ≤ 2 * M / δ := by
      calc M / (δ - b) ≤ M / (δ / 2) := div_le_div_of_nonneg_left hM0 (by positivity) hδb_lo
        _ = 2 * M / δ := by field_simp [hδ.ne']
    have hexp : Real.exp (t * (δ - b)) / (2 * Real.pi) ≤
        Real.exp (δ * t) * Real.exp (σ * t / 2) / (2 * Real.pi) := by
      rw [← Real.exp_add]
      exact div_le_div_of_nonneg_right (Real.exp_le_exp.mpr (by nlinarith)) (by positivity)
    refine (hf_L1 b hb_mem).trans ?_
    dsimp [C_f]
    have hmul1 := mul_le_mul hfrac hexp (by positivity) (by positivity)
    have hmul2 := mul_le_mul_of_nonneg_right hmul1 (by positivity : 0 ≤ 2 * Real.pi / a)
    exact mul_le_mul_of_nonneg_right hmul2 (norm_nonneg y)
  have hf_decay : ∀ b₀ ∈ Set.Ioo 0 d, ∀ ε > 0, ∃ R : ℝ,
      ∀ s : ℝ, R ≤ |s| → ∀ b ∈ Set.Icc (-b₀) b₀,
        ‖regBromwichStripIntegrand A (simpleRegularizer δ a) δ t y
          ((s : ℂ) + (b : ℂ) * Complex.I)‖ ≤ ε := by
    intro b₀ hb₀ ε hε
    let K₀ : ℝ := (2 * Real.pi)⁻¹ * (Real.exp (t * (δ + b₀)) * ((M / (δ - b₀)) * ‖y‖))
    have hδb₀_pos : 0 < δ - b₀ := by linarith [hb₀.2, hd_lt_δ]
    have hK₀_nonneg : 0 ≤ K₀ := by positivity
    refine ⟨Real.sqrt (K₀ / ε) + 1, fun s hs b hb_cc ↦ ?_⟩
    have hs_pos : 0 < |s| := lt_of_lt_of_le (by positivity) hs
    have hsq_gt : K₀ / ε < s ^ 2 := by
      have h1 : Real.sqrt (K₀ / ε) < |s| := by linarith
      have h2 : (Real.sqrt (K₀ / ε)) ^ 2 < |s| ^ 2 :=
        pow_lt_pow_left₀ h1 (Real.sqrt_nonneg _) two_ne_zero
      rwa [Real.sq_sqrt (div_nonneg hK₀_nonneg hε.le), sq_abs] at h2
    have hK₀_le : K₀ ≤ ε * s ^ 2 := by
      have h' : K₀ < s ^ 2 * ε := (div_lt_iff₀ hε).mp hsq_gt
      linarith
    have h_shift : (δ : ℂ) + Complex.I * ((s : ℂ) + (b : ℂ) * Complex.I) =
        ((δ - b : ℝ) : ℂ) + (s : ℂ) * Complex.I := by
      apply Complex.ext <;> simp; ring
    simp only [regBromwichStripIntegrand_apply, regBromwichIntegrand_apply]
    rw [h_shift, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), norm_smul, norm_smul,
      Complex.norm_exp, show ((t : ℂ) * (((δ - b : ℝ) : ℂ) + (s : ℂ) * Complex.I)).re = t * (δ - b)
        by simp, norm_simpleRegularizer_vert]
    have hres_le : ‖A.resolvent (((δ - b : ℝ) : ℂ) + (s : ℂ) * Complex.I) y‖ ≤
        (M / (δ - b₀)) * ‖y‖ := by
      have hδb_ge : δ - b₀ ≤ δ - b := by linarith [hb_cc.2]
      refine (A.resolvent _).le_of_opNorm_le ?_ y
      have h1 := S.norm_resolvent_complexGenerator_le hS hb
        (lambda := ((δ - b : ℝ) : ℂ) + (s : ℂ) * Complex.I)
        (by simpa using hδb₀_pos.trans_le hδb_ge)
      simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
        add_zero, sub_zero] at h1
      exact h1.trans (div_le_div_of_nonneg_left hM0 hδb₀_pos hδb_ge)
    have hexp_le : Real.exp (t * (δ - b)) ≤ Real.exp (t * (δ + b₀)) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by linarith [hb_cc.1]) ht.le)
    have hinv_le : ((a + b) ^ 2 + s ^ 2)⁻¹ ≤ (s ^ 2)⁻¹ :=
      inv_anti₀ (sq_pos_of_ne_zero (abs_pos.mp hs_pos)) (by linarith [sq_nonneg (a + b)])
    calc (2 * Real.pi)⁻¹ *
          (((a + b) ^ 2 + s ^ 2)⁻¹ *
            (Real.exp (t * (δ - b)) * ‖A.resolvent (((δ - b : ℝ) : ℂ) + (s : ℂ) * Complex.I) y‖))
        ≤ (2 * Real.pi)⁻¹ *
            ((s ^ 2)⁻¹ * (Real.exp (t * (δ + b₀)) * ((M / (δ - b₀)) * ‖y‖))) := by
          gcongr
      _ = K₀ * (s ^ 2)⁻¹ := by dsimp [K₀]; ring
      _ ≤ (ε * s ^ 2) * (s ^ 2)⁻¹ := mul_le_mul_of_nonneg_right hK₀_le (by positivity)
      _ = ε := mul_inv_cancel_right₀ (sq_pos_of_ne_zero (abs_pos.mp hs_pos)).ne' ε
  have h_inv_id : regBromwichIntegral A (simpleRegularizer δ a) δ t y =
      S.realOperator t (x : X) :=
    regBromwichIntegral_poleRegularizer_eq_realOperator S hS hb hδ ht (le_refl 2)
      (fun _ : Fin 2 ↦ ((δ + a : ℝ) : ℂ)) (fun _ ↦ by simp [ha]) x
  have h_disc : simpleDiscretizationError S hS δ a h t x ≤
      (M * Real.exp (δ * t) / (δ * a)) *
        (4 * Real.exp (min δ a * t / 2) / (Real.exp (min δ a * Real.pi / h) - 1)) * ‖y‖ := by
    dsimp [simpleDiscretizationError, simpleInfiniteTrapSum]
    rw [← h_inv_id, regBromwichIntegral_eq_integral_strip]
    have h_quad := Approximation.banach_integral_sub_tsum_le_of_strip hd_pos hh hf_diff hf_int
      hf_L1_unif hf_decay
    refine h_quad.trans_eq ?_
    have h2d : 2 * Real.pi * d / h = min δ a * Real.pi / h := by
      dsimp [d, σ]; ring
    rw [h2d]
    dsimp [C_f, σ]
    have hexp_c : Real.exp (t * min δ a / 2) = Real.exp (min δ a * t / 2) := by
      congr 1; ring
    have hexp_d : Real.exp (Real.pi * min δ a / h) = Real.exp (min δ a * Real.pi / h) := by
      congr 1; ring
    field_simp [hδ.ne', ha.ne', Real.pi_ne_zero]
    ring
  -- 2. Truncation error bound via even antitone tail integral
  let C_T : ℝ := (2 * Real.pi)⁻¹ * (Real.exp (δ * t) * ((M / δ) * ‖y‖))
  have hC_T_nonneg : 0 ≤ C_T := by positivity
  let φ : ℝ → ℝ := fun s ↦ 1 / (s ^ 2 + a ^ 2)
  have hφ_cont : Continuous φ :=
    continuous_const.div ((continuous_id.pow 2).add continuous_const) fun s ↦ by positivity
  have hφ_nonneg : ∀ s : ℝ, 0 ≤ φ s := fun s ↦ by positivity
  have hφ_even : ∀ s : ℝ, φ (-s) = φ s := fun s ↦ by dsimp [φ]; ring
  have hφ_anti : AntitoneOn φ (Set.Ici 0) := by
    intro u hu v hv huv
    dsimp [φ]
    exact one_div_le_one_div_of_le (by positivity) (by nlinarith [mem_Ici.mp hu, mem_Ici.mp hv])
  have hφ_int : IntegrableOn φ (Set.Ioi 0) := by
    have hfull : Integrable (fun s : ℝ ↦ 1 / (s ^ 2 + a ^ 2)) := by
      have h0 := (hr_int 0 ⟨by linarith, hd_pos⟩).norm
      refine h0.congr (Eventually.of_forall fun s ↦ ?_)
      dsimp only
      have hnorm := norm_simpleRegularizer_vert δ a 0 s
      rw [hnorm, add_zero, one_div, add_comm]
    exact hfull.integrableOn
  obtain ⟨hφ_sum, hφ_tail⟩ :=
    even_antitone_tsum_tail_le hφ_cont hφ_nonneg hφ_even hφ_anti hφ_int hh N
  have h_pt_slice : ∀ s : ℝ,
      ‖regBromwichStripIntegrand A (simpleRegularizer δ a) δ t y (s : ℂ)‖ ≤ C_T * φ s := by
    intro s
    rw [regBromwichStripIntegrand_ofReal]
    simp only [regBromwichIntegrand_apply]
    dsimp only [φ]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), norm_smul, norm_smul,
      Complex.norm_exp, show ((t : ℂ) * ((δ : ℂ) + (s : ℂ) * Complex.I)).re = t * δ by simp,
      mul_comm t δ]
    have h_norm_r : ‖simpleRegularizer δ a ((δ : ℂ) + (s : ℂ) * Complex.I)‖ =
        1 / (s ^ 2 + a ^ 2) := by
      have hnorm := norm_simpleRegularizer_vert δ a 0 s
      rw [sub_zero] at hnorm
      rw [hnorm, add_zero, one_div, add_comm]
    rw [h_norm_r]
    have hres_le : ‖A.resolvent ((δ : ℂ) + (s : ℂ) * Complex.I) y‖ ≤ (M / δ) * ‖y‖ := by
      refine (A.resolvent _).le_of_opNorm_le ?_ y
      simpa using S.norm_resolvent_complexGenerator_le hS hb
        (lambda := (δ : ℂ) + (s : ℂ) * Complex.I) (by simpa using hδ)
    have h1 := mul_le_mul_of_nonneg_left hres_le (Real.exp_pos (δ * t)).le
    have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 1 / (s ^ 2 + a ^ 2))
    have h3 := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ (2 * Real.pi)⁻¹)
    refine h3.trans_eq ?_
    dsimp [C_T]; ring
  have h_summable_X : Summable (fun k : ℤ ↦
      regBromwichStripIntegrand A (simpleRegularizer δ a) δ t y ((h * (k : ℝ) : ℝ) : ℂ)) :=
    Summable.of_norm_bounded (Summable.mul_left C_T hφ_sum) fun k ↦ h_pt_slice (h * (k : ℝ))
  have h_trunc : simpleTruncationError A δ a h N t x ≤
      (M * Real.exp (δ * t) / (δ * a)) *
        (1 / 2 - Real.arctan (h * (N : ℝ) / a) / Real.pi) * ‖y‖ := by
    dsimp [simpleTruncationError, simpleInfiniteTrapSum, simpleTrapezoidalApprox]
    have h_fin_eq : ((h / (2 * Real.pi) : ℝ)) •
        ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
          regBromwichIntegrand A (simpleRegularizer δ a) t y
            ((δ : ℂ) + ((h * (k : ℝ) : ℝ) : ℂ) * Complex.I) =
        (h : ℂ) • ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
          regBromwichStripIntegrand A (simpleRegularizer δ a) δ t y ((h * (k : ℝ) : ℝ) : ℂ) := by
      rw [Finset.smul_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [regBromwichStripIntegrand_ofReal, Complex.coe_smul, smul_smul]
      congr 1
    rw [h_fin_eq, Complex.coe_smul, ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos hh]
    have h_diff_norm :
        ‖(∑' k : ℤ, regBromwichStripIntegrand A (simpleRegularizer δ a) δ t y
            ((h * (k : ℝ) : ℝ) : ℂ)) -
          ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
            regBromwichStripIntegrand A (simpleRegularizer δ a) δ t y
              ((h * (k : ℝ) : ℝ) : ℂ)‖ ≤
        C_T * ((∑' k : ℤ, φ (h * (k : ℝ))) -
          ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), φ (h * (k : ℝ))) := by
      have h_lhs_eq :
          (∑' k : ℤ, regBromwichStripIntegrand A (simpleRegularizer δ a) δ t y
            ((h * (k : ℝ) : ℝ) : ℂ)) -
          ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
            regBromwichStripIntegrand A (simpleRegularizer δ a) δ t y
              ((h * (k : ℝ) : ℝ) : ℂ) =
          ∑' k : ↥((Finset.Icc (-(N : ℤ)) (N : ℤ) : Set ℤ)ᶜ),
            regBromwichStripIntegrand A (simpleRegularizer δ a) δ t y
              ((h * ((k : ℤ) : ℝ) : ℝ) : ℂ) :=
        sub_eq_of_eq_add' (h_summable_X.sum_add_tsum_compl).symm
      have h_real_sum : Summable (fun k : ℤ ↦ C_T * φ (h * (k : ℝ))) :=
        Summable.mul_left C_T hφ_sum
      have h_rhs_eq :
          C_T * ((∑' k : ℤ, φ (h * (k : ℝ))) -
            ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), φ (h * (k : ℝ))) =
          ∑' k : ↥((Finset.Icc (-(N : ℤ)) (N : ℤ) : Set ℤ)ᶜ),
            C_T * φ (h * ((k : ℤ) : ℝ)) := by
        rw [mul_sub, ← Summable.tsum_mul_left C_T hφ_sum, Finset.mul_sum]
        exact sub_eq_of_eq_add' (h_real_sum.sum_add_tsum_compl).symm
      rw [h_lhs_eq, h_rhs_eq]
      have h_sub_rhs : Summable (fun k : ↥((Finset.Icc (-(N : ℤ)) (N : ℤ) : Set ℤ)ᶜ) ↦
          C_T * φ (h * ((k : ℤ) : ℝ))) :=
        h_real_sum.subtype _
      have h_sub_norm : Summable (fun k : ↥((Finset.Icc (-(N : ℤ)) (N : ℤ) : Set ℤ)ᶜ) ↦
          ‖regBromwichStripIntegrand A (simpleRegularizer δ a) δ t y
            ((h * ((k : ℤ) : ℝ) : ℝ) : ℂ)‖) :=
        h_sub_rhs.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
          (fun k ↦ h_pt_slice (h * ((k : ℤ) : ℝ)))
      exact (norm_tsum_le_tsum_norm h_sub_norm).trans
        (h_sub_norm.tsum_le_tsum (fun k ↦ h_pt_slice (h * ((k : ℤ) : ℝ))) h_sub_rhs)
    have h_int_tail : (∫ s in Set.Ioi (h * (N : ℝ)), φ s) =
        Real.pi / (2 * a) - Real.arctan (h * (N : ℝ) / a) / a := by
      have hsplit : Ioi (0 : ℝ) = Ioc 0 (h * (N : ℝ)) ∪ Ioi (h * (N : ℝ)) :=
        (Ioc_union_Ioi_eq_Ioi (by positivity)).symm
      have hadd : (∫ s in Ioi (0 : ℝ), φ s) =
          (∫ s in Ioc 0 (h * (N : ℝ)), φ s) + ∫ s in Ioi (h * (N : ℝ)), φ s := by
        rw [hsplit, setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
          (hφ_int.mono_set Ioc_subset_Ioi_self)
          (hφ_int.mono_set (Ioi_subset_Ioi (by positivity)))]
      rw [← intervalIntegral.integral_of_le (by positivity),
        Real.setIntegral_Ioi_one_div_sq_add_sq ha] at hadd
      simp only [Real.arctan_zero, zero_div, sub_zero] at hadd
      have h_iv : (∫ s in (0 : ℝ)..(h * (N : ℝ)), φ s) = Real.arctan (h * (N : ℝ) / a) / a := by
        have h_base := Real.intervalIntegral_sq_div_sq_add_sq ha.ne' 0 (h * (N : ℝ))
        have h_scaled := congrArg (fun v : ℝ ↦ v / a ^ 2) h_base
        simp only [Real.arctan_zero, zero_div, sub_zero] at h_scaled
        have h_lhs : (∫ η in (0 : ℝ)..(h * (N : ℝ)), a ^ 2 / (η ^ 2 + a ^ 2)) / a ^ 2 =
            ∫ s in (0 : ℝ)..(h * (N : ℝ)), φ s := by
          rw [← intervalIntegral.integral_div]
          refine intervalIntegral.integral_congr fun η _ ↦ ?_
          dsimp [φ]
          field_simp [ha.ne']
        rw [h_lhs] at h_scaled
        refine h_scaled.trans ?_
        field_simp [ha.ne']
      rw [h_iv, div_div] at hadd
      linarith
    calc h * ‖(∑' k : ℤ, regBromwichStripIntegrand A (simpleRegularizer δ a) δ t y
            ((h * (k : ℝ) : ℝ) : ℂ)) -
          ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
            regBromwichStripIntegrand A (simpleRegularizer δ a) δ t y
              ((h * (k : ℝ) : ℝ) : ℂ)‖
        ≤ h * (C_T * ((∑' k : ℤ, φ (h * (k : ℝ))) -
            ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), φ (h * (k : ℝ)))) :=
          mul_le_mul_of_nonneg_left h_diff_norm hh.le
      _ ≤ h * (C_T * ((2 / h) * ∫ s in Set.Ioi (h * (N : ℝ)), φ s)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hφ_tail hC_T_nonneg) hh.le
      _ = (M * Real.exp (δ * t) / (δ * a)) *
            (1 / 2 - Real.arctan (h * (N : ℝ) / a) / Real.pi) * ‖y‖ := by
          rw [h_int_tail]
          dsimp [C_T]
          field_simp [hh.ne', hδ.ne', ha.ne', Real.pi_ne_zero]
  refine ⟨h_disc, h_trunc, ?_⟩
  exact norm_sub_le_norm_sub_add_norm_sub _ _ _

end SimpleScheme

end Papers.arxiv_2408_07691

end
