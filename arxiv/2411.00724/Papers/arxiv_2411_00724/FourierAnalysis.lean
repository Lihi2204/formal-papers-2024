module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Valentina Bucur and Bakhtier Vasiev, "Formation of stationary periodic patterns in a model of two
competing populations with chemotaxis", arXiv:2411.00724 (v1), https://arxiv.org/abs/2411.00724v1.
Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2411_00724.FourierProjections

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Analytical Fourier–Galerkin Projections and Periodic Witness (`arXiv:2411.00724`)

This module proves that the algebraic first-species positive-mode Galerkin residual
`galerkinMode₁` equals the exact cosine-mode integral projection of `chemotaxisSpatial₁` on
`0..L`, establishes the bidirectional (`↔`) `M`-mode Fourier–Galerkin truncation equivalence, and
constructs an explicit non-constant periodic Galerkin witness under positive parameters
(`arXiv:2411.00724v1`):

1. **First-species chemotaxis integral-projection equivalence (`\eqref{Fsimeqs_twosp}`)**:
   - `integral_chemotaxisSpatial₁_mul_cos_eq_galerkin`: exact `cos(m k x)` projection (`1 ≤ m ≤ M`)
     using trigonometric product-to-sum identities and integration of the chemotaxis flux.
2. **Bidirectional Galerkin equivalence and periodic witness**:
   - `galerkin_iff_cosineCoeff_eq_zero`: bidirectional equivalence (`↔`) between vanishing of the
     `0 ≤ m ≤ M` cosine projections (`cosineCoeff₀`, `cosineCoeff`) of `chemotaxisSpatial₁`,
     `chemotaxisSpatial₂`, and `chemotaxisSpatial₃` on truncated cosine expansions and satisfaction
     of `βᵢ = chemicalFourierCoeff L γ i` together with all `2 M + 2` Galerkin mode equations.
   - `isStationaryChemotaxis_cosineSeries_implies_galerkin`: every `M`-term cosine stationary PDE
     solution satisfies `βᵢ = chemicalFourierCoeff L γ i` (`0 ≤ i ≤ M`) and all `2 M + 2`
     Galerkin mode equations.
   - `galerkin_nonconst_periodic_witness`: explicit non-constant (`α 1 ≠ 0`, `γ 1 ≠ 0`, strictly
     positive profiles `u(x) > 0, v(x) > 0`) periodic Galerkin solution at `M = 1` under strictly
     positive weak-competition parameters (`0 < D₁, D₂, r₁, r₂, b₁, b₂, L`, `χ < 0`).

## Main declarations

* `Papers.arxiv_2411_00724.integral_chemotaxisSpatial₁_mul_cos_eq_galerkin`,
  `Papers.arxiv_2411_00724.galerkin_iff_cosineCoeff_eq_zero`,
  `Papers.arxiv_2411_00724.isStationaryChemotaxis_cosineSeries_implies_galerkin`,
  `Papers.arxiv_2411_00724.galerkin_nonconst_periodic_witness`.

## Source correspondence

Read against `manuscript_arxiv.tex` (`arXiv:2411.00724v1`):
- Section 4, Eqs. `\eqref{Fseriessystem}` and `\eqref{Fsimeqs_twosp}` (lines 400–445):
  `integral_chemotaxisSpatial₁_mul_cos_eq_galerkin`,
  `galerkin_iff_cosineCoeff_eq_zero`,
  `isStationaryChemotaxis_cosineSeries_implies_galerkin`,
  `galerkin_nonconst_periodic_witness`.

## Formalization Notes

See `README.md#formalization-notes` and `Papers/arxiv_2411_00724/GalerkinErrata.lean` for
compiling positive-parameter counterexamples separating exact PDE projections from printed
discrepancies in Section 4 Eq. `\eqref{Fsimeqs_twosp}`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2411_00724

open MeasureTheory intervalIntegral

/-! ### 1. Proof that `galerkinMode*` Equals the Exact PDE Integral Projections -/

private lemma integral_cos_sq_freq {L : ℝ} (i : ℕ) :
    ∫ x in (0 : ℝ)..L,
        Real.cos ((i : ℝ) * (Real.pi / L) * x) * Real.cos ((i : ℝ) * (Real.pi / L) * x) =
      if i = 0 then L else L / 2 := by
  have hfun : (fun x ↦ Real.cos ((i : ℝ) * (Real.pi / L) * x) *
      Real.cos ((i : ℝ) * (Real.pi / L) * x)) =
      fun x ↦ Real.cos ((i : ℝ) * Real.pi * (x - 0) / (L - 0)) ^ 2 := by
    funext x
    rw [← sq, show (i : ℝ) * (Real.pi / L) * x = (i : ℝ) * Real.pi * (x - 0) / (L - 0) by ring]
  rw [hfun, TauCeti.integral_cos_sq]
  simp

private lemma integral_cos_mul_cos_freq {L : ℝ} {i j : ℕ} (hij : i ≠ j) :
    ∫ x in (0 : ℝ)..L,
        Real.cos ((i : ℝ) * (Real.pi / L) * x) * Real.cos ((j : ℝ) * (Real.pi / L) * x) = 0 := by
  have hfun : (fun x ↦ Real.cos ((i : ℝ) * (Real.pi / L) * x) *
      Real.cos ((j : ℝ) * (Real.pi / L) * x)) =
      fun x ↦ Real.cos ((i : ℝ) * Real.pi * (x - 0) / (L - 0)) *
        Real.cos ((j : ℝ) * Real.pi * (x - 0) / (L - 0)) := by
    funext x
    simp only [show ∀ n : ℕ, (n : ℝ) * (Real.pi / L) * x = (n : ℝ) * Real.pi * (x - 0) / (L - 0)
      from fun _ ↦ by ring]
  rw [hfun]
  exact TauCeti.integral_cos_mul_cos_eq_zero hij

private lemma integral_cos_prod_eq_zero_if (L : ℝ) (a b : ℕ) :
    ∫ x in (0 : ℝ)..L,
        Real.cos ((a : ℝ) * (Real.pi / L) * x) * Real.cos ((b : ℝ) * (Real.pi / L) * x) =
      if a = b then (if a = 0 then L else L / 2) else 0 := by
  by_cases hab : a = b
  · subst hab
    simp only [↓reduceIte, integral_cos_sq_freq]
  · simp only [hab, ↓reduceIte, integral_cos_mul_cos_freq hab]

private lemma integral_cos_deriv_cos_sin_mul_cos {L : ℝ} (hL : L ≠ 0) (i j m : ℕ)
    (hm : 0 < m) :
    (2 / L) * ∫ x in (0 : ℝ)..L,
        (j : ℝ) * (Real.pi / L) *
          deriv (fun y ↦ Real.cos ((i : ℝ) * (Real.pi / L) * y) *
            Real.sin ((j : ℝ) * (Real.pi / L) * y)) x *
          Real.cos ((m : ℝ) * (Real.pi / L) * x) =
      ((Real.pi / L) ^ 2 * (m : ℝ) / 2) *
        ((if i + j = m then (j : ℝ) else 0) +
         (if i < j ∧ j - i = m then (j : ℝ) else 0) +
         (if j ≤ i ∧ i - j = m then -(j : ℝ) else 0)) := by
  set k : ℝ := Real.pi / L
  have hk_def : Real.pi / L = k := rfl
  have hderiv : ∀ x : ℝ,
      deriv (fun y ↦ Real.cos ((i : ℝ) * k * y) * Real.sin ((j : ℝ) * k * y)) x =
        (if j ≤ i then
          ((i + j : ℕ) : ℝ) * k / 2 * Real.cos (((i + j : ℕ) : ℝ) * k * x) +
          ((j : ℝ) - i) * k / 2 * Real.cos (((i - j : ℕ) : ℝ) * k * x)
        else
          ((i + j : ℕ) : ℝ) * k / 2 * Real.cos (((i + j : ℕ) : ℝ) * k * x) +
          ((j - i : ℕ) : ℝ) * k / 2 * Real.cos (((j - i : ℕ) : ℝ) * k * x)) := by
    intro x
    have hc : HasDerivAt (fun y ↦ Real.cos ((i : ℝ) * k * y))
        (-((i : ℝ) * k * Real.sin ((i : ℝ) * k * x))) x := by
      have hm1 : HasDerivAt (fun y ↦ (i : ℝ) * k * y) ((i : ℝ) * k) x := by
        simpa only [mul_one] using (hasDerivAt_id' x).const_mul ((i : ℝ) * k)
      exact hm1.cos.congr_deriv (by ring)
    have hs : HasDerivAt (fun y ↦ Real.sin ((j : ℝ) * k * y))
        ((j : ℝ) * k * Real.cos ((j : ℝ) * k * x)) x := by
      have hm2 : HasDerivAt (fun y ↦ (j : ℝ) * k * y) ((j : ℝ) * k) x := by
        simpa only [mul_one] using (hasDerivAt_id' x).const_mul ((j : ℝ) * k)
      exact hm2.sin.congr_deriv (by ring)
    have hmul : HasDerivAt (fun y ↦ Real.cos ((i : ℝ) * k * y) * Real.sin ((j : ℝ) * k * y))
        (-((i : ℝ) * k * Real.sin ((i : ℝ) * k * x)) * Real.sin ((j : ℝ) * k * x) +
          Real.cos ((i : ℝ) * k * x) * ((j : ℝ) * k * Real.cos ((j : ℝ) * k * x))) x :=
      hc.mul hs
    rw [hmul.deriv]
    have hcos_add : Real.cos (((i + j : ℕ) : ℝ) * k * x) =
        Real.cos ((i : ℝ) * k * x) * Real.cos ((j : ℝ) * k * x) -
          Real.sin ((i : ℝ) * k * x) * Real.sin ((j : ℝ) * k * x) := by
      rw [show (((i + j : ℕ) : ℝ) * k * x) = (i : ℝ) * k * x + (j : ℝ) * k * x by
        push_cast; ring, Real.cos_add]
    by_cases hji : j ≤ i
    · have hcos_sub : Real.cos (((i - j : ℕ) : ℝ) * k * x) =
          Real.cos ((i : ℝ) * k * x) * Real.cos ((j : ℝ) * k * x) +
            Real.sin ((i : ℝ) * k * x) * Real.sin ((j : ℝ) * k * x) := by
        rw [show (((i - j : ℕ) : ℝ) * k * x) = (i : ℝ) * k * x - (j : ℝ) * k * x by
          rw [Nat.cast_sub hji]; ring, Real.cos_sub]
      simp only [hji, ↓reduceIte]
      rw [hcos_add, hcos_sub]
      push_cast
      ring
    · have hij : i ≤ j := Nat.le_of_not_ge hji
      have hcos_sub : Real.cos (((j - i : ℕ) : ℝ) * k * x) =
          Real.cos ((j : ℝ) * k * x) * Real.cos ((i : ℝ) * k * x) +
            Real.sin ((j : ℝ) * k * x) * Real.sin ((i : ℝ) * k * x) := by
        rw [show (((j - i : ℕ) : ℝ) * k * x) = (j : ℝ) * k * x - (i : ℝ) * k * x by
          rw [Nat.cast_sub hij]; ring, Real.cos_sub]
      simp only [hji, ↓reduceIte]
      rw [hcos_add, hcos_sub, Nat.cast_sub hij]
      push_cast
      ring
  change (2 / L) * ∫ x in (0 : ℝ)..L,
      (j : ℝ) * k *
        deriv (fun y ↦ Real.cos ((i : ℝ) * k * y) * Real.sin ((j : ℝ) * k * y)) x *
        Real.cos ((m : ℝ) * k * x) =
    (k ^ 2 * (m : ℝ) / 2) *
      ((if i + j = m then (j : ℝ) else 0) +
       (if i < j ∧ j - i = m then (j : ℝ) else 0) +
       (if j ≤ i ∧ i - j = m then -(j : ℝ) else 0))
  by_cases hji : j ≤ i
  · have hfun : (fun x ↦
        (j : ℝ) * k *
          deriv (fun y ↦ Real.cos ((i : ℝ) * k * y) * Real.sin ((j : ℝ) * k * y)) x *
          Real.cos ((m : ℝ) * k * x)) =
        fun x ↦
          ((j : ℝ) * ((i + j : ℕ) : ℝ) * k ^ 2 / 2) *
            (Real.cos (((i + j : ℕ) : ℝ) * k * x) * Real.cos ((m : ℝ) * k * x)) +
          ((j : ℝ) * ((j : ℝ) - i) * k ^ 2 / 2) *
            (Real.cos (((i - j : ℕ) : ℝ) * k * x) * Real.cos ((m : ℝ) * k * x)) := by
      funext x
      rw [hderiv x]
      simp only [hji, ↓reduceIte]
      ring
    rw [hfun, intervalIntegral.integral_add, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul]
    · have hI1 := integral_cos_prod_eq_zero_if L (i + j) m
      have hI2 := integral_cos_prod_eq_zero_if L (i - j) m
      change ∫ x in (0 : ℝ)..L, Real.cos (((i + j : ℕ) : ℝ) * k * x) *
          Real.cos ((m : ℝ) * k * x) = _ at hI1
      change ∫ x in (0 : ℝ)..L, Real.cos (((i - j : ℕ) : ℝ) * k * x) *
          Real.cos ((m : ℝ) * k * x) = _ at hI2
      rw [hI1, hI2]
      have hnot : ¬ (i < j) := by omega
      simp only [hji, true_and, hnot, false_and, ↓reduceIte, add_zero]
      by_cases h1 : i + j = m <;> by_cases h2 : i - j = m
      · have hj0 : j = 0 := by omega
        subst hj0; simp
      · simp only [h1, h2, hm.ne', ↓reduceIte, mul_zero, add_zero]
        field_simp [hL]
      · simp only [h1, h2, hm.ne', ↓reduceIte, mul_zero, zero_add]
        have hcast : (i : ℝ) - j = m := by rw [← Nat.cast_sub hji]; exact_mod_cast h2
        have hneg : (j : ℝ) - i = -m := by linarith
        rw [hneg]
        field_simp [hL]
      · simp [h1, h2]
    · exact ((Real.continuous_cos.comp (by fun_prop)).mul
        (Real.continuous_cos.comp (by fun_prop))).intervalIntegrable _ _ |>.const_mul _
    · exact ((Real.continuous_cos.comp (by fun_prop)).mul
        (Real.continuous_cos.comp (by fun_prop))).intervalIntegrable _ _ |>.const_mul _
  · have hij : i < j := lt_of_not_ge hji
    have hfun : (fun x ↦
        (j : ℝ) * k *
          deriv (fun y ↦ Real.cos ((i : ℝ) * k * y) * Real.sin ((j : ℝ) * k * y)) x *
          Real.cos ((m : ℝ) * k * x)) =
        fun x ↦
          ((j : ℝ) * ((i + j : ℕ) : ℝ) * k ^ 2 / 2) *
            (Real.cos (((i + j : ℕ) : ℝ) * k * x) * Real.cos ((m : ℝ) * k * x)) +
          ((j : ℝ) * ((j - i : ℕ) : ℝ) * k ^ 2 / 2) *
            (Real.cos (((j - i : ℕ) : ℝ) * k * x) * Real.cos ((m : ℝ) * k * x)) := by
      funext x
      rw [hderiv x]
      simp only [hji, ↓reduceIte]
      ring
    rw [hfun, intervalIntegral.integral_add, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul]
    · have hI1 := integral_cos_prod_eq_zero_if L (i + j) m
      have hI2 := integral_cos_prod_eq_zero_if L (j - i) m
      change ∫ x in (0 : ℝ)..L, Real.cos (((i + j : ℕ) : ℝ) * k * x) *
          Real.cos ((m : ℝ) * k * x) = _ at hI1
      change ∫ x in (0 : ℝ)..L, Real.cos (((j - i : ℕ) : ℝ) * k * x) *
          Real.cos ((m : ℝ) * k * x) = _ at hI2
      rw [hI1, hI2]
      simp only [hji, false_and, hij, true_and, ↓reduceIte, add_zero]
      by_cases h1 : i + j = m <;> by_cases h2 : j - i = m
      · have hi0 : i = 0 := by omega
        subst hi0
        have hjm : j = m := by omega
        subst hjm
        simp only [zero_add, Nat.sub_zero, ↓reduceIte, hm.ne']
        field_simp [hL]
      · simp only [h1, h2, hm.ne', ↓reduceIte, mul_zero, add_zero]
        field_simp [hL]
      · simp only [h1, h2, hm.ne', ↓reduceIte, mul_zero, zero_add]
        field_simp [hL]
      · simp [h1, h2]
    · exact ((Real.continuous_cos.comp (by fun_prop)).mul
        (Real.continuous_cos.comp (by fun_prop))).intervalIntegrable _ _ |>.const_mul _
    · exact ((Real.continuous_cos.comp (by fun_prop)).mul
        (Real.continuous_cos.comp (by fun_prop))).intervalIntegrable _ _ |>.const_mul _

private lemma deriv_sum_cos_sin {L : ℝ} (M : ℕ) (α β : ℕ → ℝ) (x : ℝ) :
    deriv (fun y ↦ cosineSeries L M α y *
      ∑ j ∈ Finset.range (M + 1),
        (j : ℝ) * (Real.pi / L) * β j * Real.sin ((j : ℝ) * (Real.pi / L) * y)) x =
      ∑ i ∈ Finset.range (M + 1), ∑ j ∈ Finset.range (M + 1),
        (α i * β j) * ((j : ℝ) * (Real.pi / L) *
          deriv (fun y ↦ Real.cos ((i : ℝ) * (Real.pi / L) * y) *
            Real.sin ((j : ℝ) * (Real.pi / L) * y)) x) := by
  have hfun : (fun y ↦ cosineSeries L M α y *
      ∑ j ∈ Finset.range (M + 1),
        (j : ℝ) * (Real.pi / L) * β j * Real.sin ((j : ℝ) * (Real.pi / L) * y)) =
      fun y ↦ ∑ i ∈ Finset.range (M + 1), ∑ j ∈ Finset.range (M + 1),
        (α i * β j) * ((j : ℝ) * (Real.pi / L) *
          (Real.cos ((i : ℝ) * (Real.pi / L) * y) *
            Real.sin ((j : ℝ) * (Real.pi / L) * y))) := by
    funext y
    rw [cosineSeries_def]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  rw [hfun]
  have hterm : ∀ i ∈ Finset.range (M + 1),
      HasDerivAt
        (fun y ↦ ∑ j ∈ Finset.range (M + 1),
          (α i * β j) * ((j : ℝ) * (Real.pi / L) *
            (Real.cos ((i : ℝ) * (Real.pi / L) * y) *
              Real.sin ((j : ℝ) * (Real.pi / L) * y))))
        (∑ j ∈ Finset.range (M + 1),
          (α i * β j) * ((j : ℝ) * (Real.pi / L) *
            deriv (fun y ↦ Real.cos ((i : ℝ) * (Real.pi / L) * y) *
              Real.sin ((j : ℝ) * (Real.pi / L) * y)) x)) x := by
    intro i _
    refine HasDerivAt.fun_sum fun j _ ↦ ?_
    have hdiff : Differentiable ℝ (fun y ↦
        Real.cos ((i : ℝ) * (Real.pi / L) * y) *
          Real.sin ((j : ℝ) * (Real.pi / L) * y)) :=
      (Real.differentiable_cos.comp (by fun_prop)).mul (Real.differentiable_sin.comp (by fun_prop))
    exact ((hdiff x).hasDerivAt.const_mul ((j : ℝ) * (Real.pi / L))).const_mul (α i * β j)
  exact (HasDerivAt.fun_sum hterm).deriv

private lemma integral_cos_diffusion_proj {L : ℝ} (hL : L ≠ 0) (D : ℝ) (M m : ℕ)
    (hm : 0 < m) (hmM : m ≤ M) (c : ℕ → ℝ) :
    (2 / L) * ∫ x in (0 : ℝ)..L,
        (-D * ∑ i ∈ Finset.range (M + 1),
          ((i : ℝ) * (Real.pi / L)) ^ 2 * c i *
            (Real.cos ((i : ℝ) * (Real.pi / L) * x) *
              Real.cos ((m : ℝ) * (Real.pi / L) * x))) =
      -((m : ℝ) ^ 2) * D * c m * (Real.pi / L) ^ 2 := by
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_finsetSum]
  · have hm_mem : m ∈ Finset.range (M + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hmM)
    rw [Finset.sum_eq_single m]
    · rw [intervalIntegral.integral_const_mul, integral_cos_sq_freq]
      simp only [hm.ne', ↓reduceIte]
      field_simp [hL]
    · intro i _ him
      rw [intervalIntegral.integral_const_mul, integral_cos_mul_cos_freq him, mul_zero]
    · exact fun hnot ↦ absurd hm_mem hnot
  · intro i _
    exact ((Real.continuous_cos.comp (by fun_prop)).mul
      (Real.continuous_cos.comp (by fun_prop))).intervalIntegrable _ _ |>.const_mul _

/-- **Exact positive-mode Galerkin equivalence (`u`)**: for `L ≠ 0`, `1 ≤ m ≤ M`, and chemical
coefficients `β i = chemicalFourierCoeff L γ i`, projecting `chemotaxisSpatial₁` against
`(2 / L) * cos (m π x / L)` over `0..L` equals `galerkinMode₁ D₁ χ r₁ b₁ L M m α γ`. -/
theorem integral_chemotaxisSpatial₁_mul_cos_eq_galerkin {L : ℝ} (hL : L ≠ 0) (D₁ χ r₁ b₁ : ℝ)
    (M m : ℕ) (hm : 0 < m) (hmM : m ≤ M) (α γ : ℕ → ℝ) :
    (2 / L) * ∫ x in (0 : ℝ)..L,
        chemotaxisSpatial₁ D₁ χ r₁ b₁
          (cosineSeries L M α) (cosineSeries L M γ)
          (cosineSeries L M (chemicalFourierCoeff L γ)) x *
          Real.cos ((m : ℝ) * (Real.pi / L) * x) =
      galerkinMode₁ D₁ χ r₁ b₁ L M m α γ := by
  set β := chemicalFourierCoeff L γ
  set k := Real.pi / L
  have hfun : (fun x ↦ chemotaxisSpatial₁ D₁ χ r₁ b₁
      (cosineSeries L M α) (cosineSeries L M γ) (cosineSeries L M β) x *
      Real.cos ((m : ℝ) * k * x)) =
      fun x ↦
        (-D₁ * ∑ i ∈ Finset.range (M + 1),
          ((i : ℝ) * k) ^ 2 * α i * (Real.cos ((i : ℝ) * k * x) * Real.cos ((m : ℝ) * k * x))) +
        χ * deriv (fun y ↦ cosineSeries L M α y *
          ∑ i ∈ Finset.range (M + 1),
            (i : ℝ) * k * β i * Real.sin ((i : ℝ) * k * y)) x * Real.cos ((m : ℝ) * k * x) +
        (r₁ * (cosineSeries L M α x * Real.cos ((m : ℝ) * k * x)) -
          r₁ * (cosineSeries L M α x * cosineSeries L M α x * Real.cos ((m : ℝ) * k * x)) -
          r₁ * b₁ *
            (cosineSeries L M α x * cosineSeries L M γ x * Real.cos ((m : ℝ) * k * x))) := by
    funext x
    rw [chemotaxisSpatial₁_cosineSeries]
    have hsum :
        (-D₁ * ∑ i ∈ Finset.range (M + 1),
            ((i : ℝ) * k) ^ 2 * α i * Real.cos ((i : ℝ) * k * x)) *
          Real.cos ((m : ℝ) * k * x) =
        -D₁ * ∑ i ∈ Finset.range (M + 1),
          ((i : ℝ) * k) ^ 2 * α i *
            (Real.cos ((i : ℝ) * k * x) * Real.cos ((m : ℝ) * k * x)) := by
      rw [Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      ring
    rw [add_mul, add_mul, hsum]
    ring
  have hdiff_proj := integral_cos_diffusion_proj hL D₁ M m hm hmM α
  have hflux_proj :
      (2 / L) * ∫ x in (0 : ℝ)..L,
        χ * deriv (fun y ↦ cosineSeries L M α y *
          ∑ i ∈ Finset.range (M + 1),
            (i : ℝ) * k * β i * Real.sin ((i : ℝ) * k * y)) x * Real.cos ((m : ℝ) * k * x) =
        χ * k ^ 2 *
          ((m : ℝ) ^ 2 * α 0 * β m +
            ((m : ℝ) / 2) * ∑ i ∈ Finset.Ico 1 m, ((m - i : ℕ) : ℝ) * α i * β (m - i) +
            ((m : ℝ) / 2) * ∑ i ∈ Finset.Ico 1 (M + 1 - m), ((i + m : ℕ) : ℝ) * α i * β (i + m) -
            ((m : ℝ) / 2) * ∑ i ∈ Finset.Ico (m + 1) (M + 1),
              ((i - m : ℕ) : ℝ) * α i * β (i - m)) := by
    have hfun' : (fun x ↦
        χ * deriv (fun y ↦ cosineSeries L M α y *
          ∑ i ∈ Finset.range (M + 1),
            (i : ℝ) * k * β i * Real.sin ((i : ℝ) * k * y)) x * Real.cos ((m : ℝ) * k * x)) =
        fun x ↦ χ * ∑ i ∈ Finset.range (M + 1), ∑ j ∈ Finset.range (M + 1),
          (α i * β j) * ((j : ℝ) * k *
            deriv (fun y ↦ Real.cos ((i : ℝ) * k * y) * Real.sin ((j : ℝ) * k * y)) x *
            Real.cos ((m : ℝ) * k * x)) := by
      funext x
      have hd := deriv_sum_cos_sin (L := L) M α β x
      change deriv (fun y ↦ cosineSeries L M α y *
        ∑ j ∈ Finset.range (M + 1), (j : ℝ) * k * β j * Real.sin ((j : ℝ) * k * y)) x =
        ∑ i ∈ Finset.range (M + 1), ∑ j ∈ Finset.range (M + 1), (α i * β j) * ((j : ℝ) * k *
          deriv (fun y ↦ Real.cos ((i : ℝ) * k * y) * Real.sin ((j : ℝ) * k * y)) x) at hd
      rw [hd]
      have hsub : (∑ i ∈ Finset.range (M + 1), ∑ j ∈ Finset.range (M + 1),
          (α i * β j) * ((j : ℝ) * k *
            deriv (fun y ↦ Real.cos ((i : ℝ) * k * y) * Real.sin ((j : ℝ) * k * y)) x)) *
          Real.cos ((m : ℝ) * k * x) =
          ∑ i ∈ Finset.range (M + 1), ∑ j ∈ Finset.range (M + 1),
            (α i * β j) * ((j : ℝ) * k *
              deriv (fun y ↦ Real.cos ((i : ℝ) * k * y) * Real.sin ((j : ℝ) * k * y)) x *
              Real.cos ((m : ℝ) * k * x)) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        ring
      rw [← hsub]; ring
    have hint_cont : ∀ i j : ℕ, Continuous
        (fun x ↦ (α i * β j) * ((j : ℝ) * k *
          deriv (fun y ↦ Real.cos ((i : ℝ) * k * y) * Real.sin ((j : ℝ) * k * y)) x *
          Real.cos ((m : ℝ) * k * x))) := fun i j ↦ by
      have hd : ContDiff ℝ 1 (fun y ↦ Real.cos ((i : ℝ) * k * y) * Real.sin ((j : ℝ) * k * y)) :=
        (Real.contDiff_cos.comp (contDiff_const.mul contDiff_id)).mul
          (Real.contDiff_sin.comp (contDiff_const.mul contDiff_id))
      exact (((hd.continuous_deriv le_rfl).const_mul ((j : ℝ) * k)).mul
        (Real.continuous_cos.comp (by fun_prop))).const_mul (α i * β j)
    have hint_single : ∀ i j : ℕ, IntervalIntegrable
        (fun x ↦ (α i * β j) * ((j : ℝ) * k *
          deriv (fun y ↦ Real.cos ((i : ℝ) * k * y) * Real.sin ((j : ℝ) * k * y)) x *
          Real.cos ((m : ℝ) * k * x))) volume 0 L :=
      fun i j ↦ (hint_cont i j).intervalIntegrable 0 L
    rw [hfun', intervalIntegral.integral_const_mul, intervalIntegral.integral_finsetSum]
    · have hinner : ∀ i ∈ Finset.range (M + 1),
          (2 / L) * ∫ x in (0 : ℝ)..L, ∑ j ∈ Finset.range (M + 1),
            (α i * β j) * ((j : ℝ) * k *
              deriv (fun y ↦ Real.cos ((i : ℝ) * k * y) * Real.sin ((j : ℝ) * k * y)) x *
              Real.cos ((m : ℝ) * k * x)) =
          (k ^ 2 * (m : ℝ) / 2) * ∑ j ∈ Finset.range (M + 1),
            (α i * β j) *
              ((if i + j = m then (j : ℝ) else 0) +
               (if i < j ∧ j - i = m then (j : ℝ) else 0) +
               (if j ≤ i ∧ i - j = m then -(j : ℝ) else 0)) := by
        intro i _
        rw [intervalIntegral.integral_finsetSum (fun j _ ↦ hint_single i j),
          Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [intervalIntegral.integral_const_mul]
        have hI := integral_cos_deriv_cos_sin_mul_cos hL i j m hm
        change (2 / L) * ∫ x in (0 : ℝ)..L, (j : ℝ) * k *
            deriv (fun y ↦ Real.cos ((i : ℝ) * k * y) * Real.sin ((j : ℝ) * k * y)) x *
            Real.cos ((m : ℝ) * k * x) = _ at hI
        calc
          (2 / L) * ((α i * β j) * ∫ x in (0 : ℝ)..L, (j : ℝ) * k *
              deriv (fun y ↦ Real.cos ((i : ℝ) * k * y) * Real.sin ((j : ℝ) * k * y)) x *
              Real.cos ((m : ℝ) * k * x))
            = (α i * β j) * ((2 / L) * ∫ x in (0 : ℝ)..L, (j : ℝ) * k *
                deriv (fun y ↦ Real.cos ((i : ℝ) * k * y) * Real.sin ((j : ℝ) * k * y)) x *
                Real.cos ((m : ℝ) * k * x)) := by ring
          _ = (α i * β j) * ((k ^ 2 * (m : ℝ) / 2) * _) := by rw [hI]
          _ = _ := by ring
      have hfactor : (2 / L) * (χ * ∑ i ∈ Finset.range (M + 1),
            ∫ x in (0 : ℝ)..L, ∑ j ∈ Finset.range (M + 1),
              (α i * β j) * ((j : ℝ) * k *
                deriv (fun y ↦ Real.cos ((i : ℝ) * k * y) * Real.sin ((j : ℝ) * k * y)) x *
                Real.cos ((m : ℝ) * k * x))) =
          χ * ∑ i ∈ Finset.range (M + 1),
            (2 / L) * ∫ x in (0 : ℝ)..L, ∑ j ∈ Finset.range (M + 1),
              (α i * β j) * ((j : ℝ) * k *
                deriv (fun y ↦ Real.cos ((i : ℝ) * k * y) * Real.sin ((j : ℝ) * k * y)) x *
                Real.cos ((m : ℝ) * k * x)) := by
        rw [← mul_assoc, mul_comm (2 / L) χ, mul_assoc, Finset.mul_sum]
      rw [hfactor, Finset.sum_congr rfl hinner, ← Finset.mul_sum]
      have hsplit :
          ∑ i ∈ Finset.range (M + 1), ∑ j ∈ Finset.range (M + 1),
            (α i * β j) *
              ((if i + j = m then (j : ℝ) else 0) +
               (if i < j ∧ j - i = m then (j : ℝ) else 0) +
               (if j ≤ i ∧ i - j = m then -(j : ℝ) else 0)) =
          (∑ i ∈ Finset.range (M + 1), ∑ j ∈ Finset.range (M + 1),
            if i + j = m then (j : ℝ) * α i * β j else 0) +
          (∑ i ∈ Finset.range (M + 1), ∑ j ∈ Finset.range (M + 1),
            if i < j ∧ j - i = m then (j : ℝ) * α i * β j else 0) -
          (∑ i ∈ Finset.range (M + 1), ∑ j ∈ Finset.range (M + 1),
            if j ≤ i ∧ i - j = m then (j : ℝ) * α i * β j else 0) := by
        have hterm2 : ∀ i j : ℕ,
            (α i * β j) *
              ((if i + j = m then (j : ℝ) else 0) +
               (if i < j ∧ j - i = m then (j : ℝ) else 0) +
               (if j ≤ i ∧ i - j = m then -(j : ℝ) else 0)) =
              (if i + j = m then (j : ℝ) * α i * β j else 0) +
              (if i < j ∧ j - i = m then (j : ℝ) * α i * β j else 0) -
              (if j ≤ i ∧ i - j = m then (j : ℝ) * α i * β j else 0) := by
          intro i j; split_ifs <;> ring
        simp_rw [hterm2, Finset.sum_sub_distrib, Finset.sum_add_distrib]
      rw [hsplit]
      have hS1 :
          (∑ i ∈ Finset.range (M + 1), ∑ j ∈ Finset.range (M + 1),
            if i + j = m then (j : ℝ) * α i * β j else 0) =
          (m : ℝ) * α 0 * β m +
            ∑ i ∈ Finset.Ico 1 m, ((m - i : ℕ) : ℝ) * α i * β (m - i) := by
        have hinner : ∀ i ∈ Finset.range (M + 1),
            (∑ j ∈ Finset.range (M + 1), if i + j = m then (j : ℝ) * α i * β j else 0) =
              if i ≤ m then ((m - i : ℕ) : ℝ) * α i * β (m - i) else 0 := by
          intro i _
          by_cases him : i ≤ m
          · simp only [him, ↓reduceIte]
            rw [Finset.sum_eq_single (m - i)]
            · simp [show i + (m - i) = m by omega]
            · intro j _ hj; simp only [ite_eq_right_iff]; intro h; omega
            · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
          · simp only [him, ↓reduceIte]
            exact Finset.sum_eq_zero fun j _ ↦ by
              simp only [ite_eq_right_iff]; intro h; omega
        rw [Finset.sum_congr rfl hinner, ← Finset.sum_filter]
        have hflt :
            Finset.filter (fun i ↦ i ≤ m) (Finset.range (M + 1)) = Finset.range (m + 1) := by
          ext i; simp only [Finset.mem_filter, Finset.mem_range]; omega
        rw [hflt, Finset.sum_range_succ, Nat.sub_self, Nat.cast_zero, zero_mul, zero_mul, add_zero]
        have hpos : Finset.range m = insert 0 (Finset.Ico 1 m) := by
          ext i; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
        rw [hpos, Finset.sum_insert (by simp), Nat.sub_zero]
      have hS2 :
          (∑ i ∈ Finset.range (M + 1), ∑ j ∈ Finset.range (M + 1),
            if i < j ∧ j - i = m then (j : ℝ) * α i * β j else 0) =
          (m : ℝ) * α 0 * β m +
            ∑ i ∈ Finset.Ico 1 (M + 1 - m), ((i + m : ℕ) : ℝ) * α i * β (i + m) := by
        have hinner : ∀ i ∈ Finset.range (M + 1),
            (∑ j ∈ Finset.range (M + 1),
              if i < j ∧ j - i = m then (j : ℝ) * α i * β j else 0) =
              if i ≤ M - m then ((i + m : ℕ) : ℝ) * α i * β (i + m) else 0 := by
          intro i _
          by_cases him : i ≤ M - m
          · simp only [him, ↓reduceIte]
            rw [Finset.sum_eq_single (i + m)]
            · simp [hm]
            · intro j _ hj; simp only [ite_eq_right_iff]; rintro ⟨_, _⟩; omega
            · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
          · simp only [him, ↓reduceIte]
            exact Finset.sum_eq_zero fun j hj ↦ by
              rw [Finset.mem_range] at hj
              simp only [ite_eq_right_iff]; rintro ⟨_, _⟩; omega
        rw [Finset.sum_congr rfl hinner, ← Finset.sum_filter]
        have hflt : Finset.filter (fun i ↦ i ≤ M - m) (Finset.range (M + 1)) =
            Finset.range (M + 1 - m) := by
          ext i; simp only [Finset.mem_filter, Finset.mem_range]; omega
        have hpos : Finset.range (M + 1 - m) = insert 0 (Finset.Ico 1 (M + 1 - m)) := by
          ext i; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
        rw [hflt, hpos, Finset.sum_insert (by simp), zero_add]
      have hS3 :
          (∑ i ∈ Finset.range (M + 1), ∑ j ∈ Finset.range (M + 1),
            if j ≤ i ∧ i - j = m then (j : ℝ) * α i * β j else 0) =
          ∑ i ∈ Finset.Ico (m + 1) (M + 1), ((i - m : ℕ) : ℝ) * α i * β (i - m) := by
        have hinner : ∀ i ∈ Finset.range (M + 1),
            (∑ j ∈ Finset.range (M + 1),
              if j ≤ i ∧ i - j = m then (j : ℝ) * α i * β j else 0) =
              if m ≤ i then ((i - m : ℕ) : ℝ) * α i * β (i - m) else 0 := by
          intro i hi
          rw [Finset.mem_range] at hi
          by_cases hmi : m ≤ i
          · simp only [hmi, ↓reduceIte]
            rw [Finset.sum_eq_single (i - m)]
            · simp [show i - m ≤ i by omega, show i - (i - m) = m by omega]
            · intro j _ hj; simp only [ite_eq_right_iff]; rintro ⟨_, _⟩; omega
            · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
          · simp only [hmi, ↓reduceIte]
            exact Finset.sum_eq_zero fun j _ ↦ by
              simp only [ite_eq_right_iff]; rintro ⟨_, _⟩; omega
        rw [Finset.sum_congr rfl hinner, ← Finset.sum_filter]
        have hflt : Finset.filter (fun i ↦ m ≤ i) (Finset.range (M + 1)) =
            Finset.Ico m (M + 1) := by
          ext i; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; omega
        have hsplit_ico : Finset.Ico m (M + 1) = insert m (Finset.Ico (m + 1) (M + 1)) := by
          ext i; simp only [Finset.mem_insert, Finset.mem_Ico]; omega
        rw [hflt, hsplit_ico, Finset.sum_insert (by simp), Nat.sub_self, Nat.cast_zero, zero_mul,
          zero_mul, zero_add]
      rw [hS1, hS2, hS3]; ring
    · exact fun i _ ↦ (continuous_finsetSum _ fun j _ ↦ hint_cont i j).intervalIntegrable 0 L
  have hcU := continuous_cosineSeries L M α
  have hcV := continuous_cosineSeries L M γ
  have hcos_m : Continuous (fun x ↦ Real.cos ((m : ℝ) * k * x)) :=
    Real.continuous_cos.comp (by fun_prop)
  have h1 : IntervalIntegrable (fun x ↦ -D₁ * ∑ i ∈ Finset.range (M + 1),
      ((i : ℝ) * k) ^ 2 * α i * (Real.cos ((i : ℝ) * k * x) * Real.cos ((m : ℝ) * k * x)))
      volume 0 L :=
    (continuous_finsetSum _ fun i _ ↦
      continuous_const.mul ((Real.continuous_cos.comp (by fun_prop)).mul hcos_m)).const_mul (-D₁)
      |>.intervalIntegrable _ _
  have h2 : IntervalIntegrable (fun x ↦ χ * deriv (fun y ↦ cosineSeries L M α y *
      ∑ i ∈ Finset.range (M + 1), (i : ℝ) * k * β i * Real.sin ((i : ℝ) * k * y)) x *
      Real.cos ((m : ℝ) * k * x)) volume 0 L :=
    (((contDiff_cosineSeries L M α 2).mul (ContDiff.sum fun i _ ↦
      contDiff_const.mul
        (Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)))).continuous_deriv
      one_le_two |>.const_mul χ |>.mul hcos_m).intervalIntegrable _ _
  have h3a : IntervalIntegrable (fun x ↦ r₁ * (cosineSeries L M α x * Real.cos ((m : ℝ) * k * x)))
      volume 0 L := ((hcU.mul hcos_m).const_mul r₁).intervalIntegrable _ _
  have h3b : IntervalIntegrable
      (fun x ↦ r₁ * (cosineSeries L M α x * cosineSeries L M α x * Real.cos ((m : ℝ) * k * x)))
      volume 0 L := (((hcU.mul hcU).mul hcos_m).const_mul r₁).intervalIntegrable _ _
  have h3c : IntervalIntegrable
      (fun x ↦ r₁ * b₁ * (cosineSeries L M α x * cosineSeries L M γ x * Real.cos ((m : ℝ) * k * x)))
      volume 0 L := (((hcU.mul hcV).mul hcos_m).const_mul (r₁ * b₁)).intervalIntegrable _ _
  rw [hfun, intervalIntegral.integral_add (h1.add h2) ((h3a.sub h3b).sub h3c),
    intervalIntegral.integral_add h1 h2, intervalIntegral.integral_sub (h3a.sub h3b) h3c,
    intervalIntegral.integral_sub h3a h3b, mul_add, mul_add, mul_sub, mul_sub]
  have hu_m : (2 / L) * ∫ x in (0 : ℝ)..L, cosineSeries L M α x * Real.cos ((m : ℝ) * k * x) =
      α m := by
    have h := cosineCoeff_cosineSeries hL M m hm α
    simp only [hmM, ↓reduceIte, cosineCoeff_def] at h
    simpa [k, div_eq_mul_inv, mul_assoc, mul_comm, mul_left_comm] using h
  have huu_m := integral_cos_bilinear_mode hL M m hm hmM α α
  have huv_m := integral_cos_bilinear_mode hL M m hm hmM α γ
  rw [hdiff_proj, hflux_proj]
  have h1a : (2 / L) * ∫ x in (0 : ℝ)..L,
      r₁ * (cosineSeries L M α x * Real.cos ((m : ℝ) * k * x)) = r₁ * α m := by
    rw [intervalIntegral.integral_const_mul, ← mul_assoc, mul_comm (2 / L) r₁, mul_assoc, hu_m]
  have h1b : (2 / L) * ∫ x in (0 : ℝ)..L,
      r₁ * (cosineSeries L M α x * cosineSeries L M α x * Real.cos ((m : ℝ) * k * x)) =
      r₁ * (2 * α 0 * α m + (1 / 2) * ∑ i ∈ Finset.Ico 1 m, α i * α (m - i) +
        ∑ i ∈ Finset.Ico 1 (M + 1 - m), α i * α (i + m)) := by
    rw [intervalIntegral.integral_const_mul, ← mul_assoc, mul_comm (2 / L) r₁, mul_assoc, huu_m]
    have hsum_dbl :
        (1 / 2) * ∑ i ∈ Finset.Ico 1 (M + 1 - m), (α i * α (i + m) + α (i + m) * α i) =
          ∑ i ∈ Finset.Ico 1 (M + 1 - m), α i * α (i + m) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_; ring
    rw [show r₁ * (α 0 * α m + α m * α 0 + (1 / 2) * ∑ i ∈ Finset.Ico 1 m, α i * α (m - i) +
          (1 / 2) * ∑ i ∈ Finset.Ico 1 (M + 1 - m), (α i * α (i + m) + α (i + m) * α i)) =
        r₁ * (2 * α 0 * α m + (1 / 2) * ∑ i ∈ Finset.Ico 1 m, α i * α (m - i) +
          (1 / 2) * ∑ i ∈ Finset.Ico 1 (M + 1 - m), (α i * α (i + m) + α (i + m) * α i)) by ring,
      hsum_dbl]
  have h1c : (2 / L) * ∫ x in (0 : ℝ)..L,
      r₁ * b₁ * (cosineSeries L M α x * cosineSeries L M γ x * Real.cos ((m : ℝ) * k * x)) =
      r₁ * b₁ * (α 0 * γ m + α m * γ 0 +
        (1 / 2) * ∑ i ∈ Finset.Ico 1 m, α i * γ (m - i) +
        (1 / 2) * ∑ i ∈ Finset.Ico 1 (M + 1 - m), (α i * γ (i + m) + α (i + m) * γ i)) := by
    rw [intervalIntegral.integral_const_mul, ← mul_assoc, mul_comm (2 / L) (r₁ * b₁), mul_assoc,
      huv_m]
  rw [h1a, h1b, h1c, galerkinMode₁_def]
  ring

private lemma cosineCoeffs_spatial₃_zero_iff {L : ℝ} (hL : 0 < L) (M : ℕ) (γ β : ℕ → ℝ) :
    (cosineCoeff₀ L (chemotaxisSpatial₃ (cosineSeries L M γ) (cosineSeries L M β)) = 0 ∧
      ∀ m : ℕ, 0 < m → m ≤ M →
        cosineCoeff L (chemotaxisSpatial₃ (cosineSeries L M γ) (cosineSeries L M β)) m = 0) ↔
      ∀ i ≤ M, β i = chemicalFourierCoeff L γ i := by
  let res : ℕ → ℝ := fun i ↦ γ i - (1 + ((i : ℝ) * (Real.pi / L)) ^ 2) * β i
  have hfun : chemotaxisSpatial₃ (cosineSeries L M γ) (cosineSeries L M β) =
      cosineSeries L M res := by
    funext x
    rw [chemotaxisSpatial₃_cosineSeries, cosineSeries_def]
  rw [hfun]
  have h0 : cosineCoeff₀ L (cosineSeries L M res) = res 0 := cosineCoeff₀_cosineSeries hL.ne' M res
  have hm_eq : ∀ m : ℕ, 0 < m → m ≤ M →
      cosineCoeff L (cosineSeries L M res) m = res m := by
    intro m hm hmM
    simpa [hmM] using cosineCoeff_cosineSeries hL.ne' M m hm res
  constructor
  · rintro ⟨hc0, hcm⟩ i hi
    have hri : res i = 0 := by
      by_cases hi0 : i = 0
      · subst hi0; rwa [← h0]
      · have hipos : 0 < i := Nat.pos_of_ne_zero hi0
        rw [← hm_eq i hipos hi]
        exact hcm i hipos hi
    have hpos : 0 < 1 + ((i : ℝ) * (Real.pi / L)) ^ 2 := by positivity
    rw [chemicalFourierCoeff_def]
    dsimp [res] at hri
    exact eq_div_of_mul_eq hpos.ne' (by linarith)
  · intro hbeta
    have hri : ∀ i ≤ M, res i = 0 := by
      intro i hi
      dsimp [res]
      have hpos : 0 < 1 + ((i : ℝ) * (Real.pi / L)) ^ 2 := by positivity
      rw [hbeta i hi, chemicalFourierCoeff_def, mul_div_cancel₀ _ hpos.ne', sub_self]
    refine ⟨?_, ?_⟩
    · rw [h0]
      exact hri 0 (Nat.zero_le M)
    · intro m hm hmM
      rw [hm_eq m hm hmM]
      exact hri m hmM

/-- **Bidirectional `M`-mode Fourier–Galerkin truncation equivalence**: for `0 < L`, `r₁ ≠ 0`,
and `r₂ ≠ 0`, the `0 ≤ m ≤ M` Fourier cosine projections (`cosineCoeff₀`, `cosineCoeff`) of the
stationary competition-chemotaxis PDE operators on `(cosineSeries L M α, cosineSeries L M γ,
cosineSeries L M β)` all vanish if and only if `β i = chemicalFourierCoeff L γ i` for all `i ≤ M`
and all `2 M + 2` Galerkin mode residuals (`galerkinMode₀₁`, `galerkinMode₀₂`, and
`galerkinMode₁`/`galerkinMode₂` for `1 ≤ m ≤ M`) vanish. -/
theorem galerkin_iff_cosineCoeff_eq_zero {D₁ D₂ χ r₁ r₂ b₁ b₂ L : ℝ}
    (hL : 0 < L) (hr₁ : r₁ ≠ 0) (hr₂ : r₂ ≠ 0) (M : ℕ) (α γ β : ℕ → ℝ) :
    (let u := cosineSeries L M α
     let v := cosineSeries L M γ
     let c := cosineSeries L M β
     cosineCoeff₀ L (chemotaxisSpatial₁ D₁ χ r₁ b₁ u v c) = 0 ∧
     cosineCoeff₀ L (chemotaxisSpatial₂ D₂ r₂ b₂ u v) = 0 ∧
     cosineCoeff₀ L (chemotaxisSpatial₃ v c) = 0 ∧
     ∀ m : ℕ, 0 < m → m ≤ M →
       cosineCoeff L (chemotaxisSpatial₁ D₁ χ r₁ b₁ u v c) m = 0 ∧
       cosineCoeff L (chemotaxisSpatial₂ D₂ r₂ b₂ u v) m = 0 ∧
       cosineCoeff L (chemotaxisSpatial₃ v c) m = 0) ↔
      (∀ i ≤ M, β i = chemicalFourierCoeff L γ i) ∧
        galerkinMode₀₁ b₁ M α γ = 0 ∧
        galerkinMode₀₂ b₂ M α γ = 0 ∧
        ∀ m : ℕ, 0 < m → m ≤ M →
          galerkinMode₁ D₁ χ r₁ b₁ L M m α γ = 0 ∧
          galerkinMode₂ D₂ r₂ b₂ L M m α γ = 0 := by
  dsimp only
  have hc_fun : (∀ i ≤ M, β i = chemicalFourierCoeff L γ i) →
      cosineSeries L M β = cosineSeries L M (chemicalFourierCoeff L γ) := by
    intro hbeta
    funext x
    rw [cosineSeries_def, cosineSeries_def]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [hbeta i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))]
  have h01 :
      cosineCoeff₀ L (chemotaxisSpatial₁ D₁ χ r₁ b₁
          (cosineSeries L M α) (cosineSeries L M γ) (cosineSeries L M β)) = 0 ↔
        galerkinMode₀₁ b₁ M α γ = 0 := by
    rw [cosineCoeff₀_def, integral_chemotaxisSpatial₁_zero_eq_galerkin hL.ne', mul_eq_zero]
    exact ⟨fun h ↦ h.resolve_left hr₁, fun h ↦ Or.inr h⟩
  have h02 :
      cosineCoeff₀ L (chemotaxisSpatial₂ D₂ r₂ b₂
          (cosineSeries L M α) (cosineSeries L M γ)) = 0 ↔
        galerkinMode₀₂ b₂ M α γ = 0 := by
    rw [cosineCoeff₀_def, integral_chemotaxisSpatial₂_zero_eq_galerkin hL.ne', mul_eq_zero]
    exact ⟨fun h ↦ h.resolve_left hr₂, fun h ↦ Or.inr h⟩
  have hm2 : ∀ m : ℕ, 0 < m → m ≤ M →
      (cosineCoeff L (chemotaxisSpatial₂ D₂ r₂ b₂
          (cosineSeries L M α) (cosineSeries L M γ)) m = 0 ↔
        galerkinMode₂ D₂ r₂ b₂ L M m α γ = 0) := by
    intro m hm hmM
    rw [cosineCoeff_def]
    have heq := integral_chemotaxisSpatial₂_mul_cos_eq_galerkin hL.ne' D₂ r₂ b₂ M m hm hmM α γ
    simp_rw [show ∀ x : ℝ, (m : ℝ) * Real.pi * x / L = (m : ℝ) * (Real.pi / L) * x from
      fun x ↦ by ring]
    rw [heq]
  have hm1_of : (∀ i ≤ M, β i = chemicalFourierCoeff L γ i) →
      ∀ m : ℕ, 0 < m → m ≤ M →
        (cosineCoeff L (chemotaxisSpatial₁ D₁ χ r₁ b₁
            (cosineSeries L M α) (cosineSeries L M γ) (cosineSeries L M β)) m = 0 ↔
          galerkinMode₁ D₁ χ r₁ b₁ L M m α γ = 0) := by
    intro hbeta m hm hmM
    rw [hc_fun hbeta, cosineCoeff_def]
    have heq := integral_chemotaxisSpatial₁_mul_cos_eq_galerkin hL.ne' D₁ χ r₁ b₁ M m hm hmM α γ
    simp_rw [show ∀ x : ℝ, (m : ℝ) * Real.pi * x / L = (m : ℝ) * (Real.pi / L) * x from
      fun x ↦ by ring]
    rw [heq]
  constructor
  · rintro ⟨hc10, hc20, hc30, hcm⟩
    have hbeta : ∀ i ≤ M, β i = chemicalFourierCoeff L γ i :=
      (cosineCoeffs_spatial₃_zero_iff hL M γ β).mp ⟨hc30, fun m hm hmM ↦ (hcm m hm hmM).2.2⟩
    refine ⟨hbeta, h01.mp hc10, h02.mp hc20, fun m hm hmM ↦ ?_⟩
    exact ⟨(hm1_of hbeta m hm hmM).mp (hcm m hm hmM).1, (hm2 m hm hmM).mp (hcm m hm hmM).2.1⟩
  · rintro ⟨hbeta, hg01, hg02, hgm⟩
    have hc3 := (cosineCoeffs_spatial₃_zero_iff hL M γ β).mpr hbeta
    refine ⟨h01.mpr hg01, h02.mpr hg02, hc3.1, fun m hm hmM ↦ ?_⟩
    exact ⟨(hm1_of hbeta m hm hmM).mpr (hgm m hm hmM).1,
      (hm2 m hm hmM).mpr (hgm m hm hmM).2, hc3.2 m hm hmM⟩

/-- **Full stationary-to-Galerkin theorem**: if `(cosineSeries L M α, cosineSeries L M γ,
cosineSeries L M β)` is a stationary solution of the competition-chemotaxis PDE on `(0, L)` with
`r₁ ≠ 0` and `r₂ ≠ 0`, then `β i = chemicalFourierCoeff L γ i` for all `i ≤ M`, and all `2 M + 2`
Galerkin equations `galerkinMode₀₁ = 0`, `galerkinMode₀₂ = 0`, and
`galerkinMode₁ m = galerkinMode₂ m = 0` (`1 ≤ m ≤ M`) vanish. -/
theorem isStationaryChemotaxis_cosineSeries_implies_galerkin
    {D₁ D₂ χ r₁ r₂ b₁ b₂ L : ℝ} {M : ℕ} {α γ β : ℕ → ℝ}
    (hr₁ : r₁ ≠ 0) (hr₂ : r₂ ≠ 0)
    (hstat : IsStationaryChemotaxis D₁ D₂ χ r₁ r₂ b₁ b₂ L
      (cosineSeries L M α) (cosineSeries L M γ) (cosineSeries L M β)) :
    (∀ i ≤ M, β i = chemicalFourierCoeff L γ i) ∧
      galerkinMode₀₁ b₁ M α γ = 0 ∧
      galerkinMode₀₂ b₂ M α γ = 0 ∧
      (∀ m : ℕ, 0 < m → m ≤ M →
        galerkinMode₁ D₁ χ r₁ b₁ L M m α γ = 0 ∧
        galerkinMode₂ D₂ r₂ b₂ L M m α γ = 0) := by
  rw [isStationaryChemotaxis_iff] at hstat
  rcases hstat with ⟨hL, _, hpde, _⟩
  have hint_zero : ∀ g : ℝ → ℝ, (∀ x ∈ Set.Ioo 0 L, g x = 0) →
      ∫ x in (0 : ℝ)..L, g x = 0 := by
    intro g hg
    rw [intervalIntegral.integral_of_le hL.le, setIntegral_congr_set Ioo_ae_eq_Ioc.symm]
    exact setIntegral_eq_zero_of_forall_eq_zero hg
  refine (galerkin_iff_cosineCoeff_eq_zero hL hr₁ hr₂ M α γ β).mp ?_
  refine ⟨?_, ?_, ?_, fun m _ _ ↦ ⟨?_, ?_, ?_⟩⟩
  · rw [cosineCoeff₀_def, hint_zero _ fun x hx ↦ (hpde x hx).1, mul_zero]
  · rw [cosineCoeff₀_def, hint_zero _ fun x hx ↦ (hpde x hx).2.1, mul_zero]
  · rw [cosineCoeff₀_def, hint_zero _ fun x hx ↦ (hpde x hx).2.2, mul_zero]
  · rw [cosineCoeff_def, hint_zero _ fun x hx ↦ by rw [(hpde x hx).1, zero_mul], mul_zero]
  · rw [cosineCoeff_def, hint_zero _ fun x hx ↦ by rw [(hpde x hx).2.1, zero_mul], mul_zero]
  · rw [cosineCoeff_def, hint_zero _ fun x hx ↦ by rw [(hpde x hx).2.2, zero_mul], mul_zero]

/-- **Non-constant positive-density periodic Galerkin witness (`M = 1`)**: under strictly positive
weak-competition parameters (`D₁ = 1`, `D₂ = 161 / 760`, `r₁ = r₂ = 1`, `b₁ = 14 / 19 < 1`,
`b₂ = 73 / 76 < 1`, `L = π`) and chemorepulsion (`χ = -283 / 38 < 0`), the non-constant
`1`-mode cosine profiles `u(x) = 4/5 + (1/5) cos x` (`α 1 = 1/5 ≠ 0`),
`v(x) = 1/4 - (1/10) cos x` (`γ 1 = -1/10 ≠ 0`), and `c(x) = 1/4 - (1/20) cos x`
(`β i = chemicalFourierCoeff π γ i`) remain strictly positive everywhere on `ℝ` and satisfy the
complete `2 M + 2 = 4` Galerkin truncation system (hence all `0 ≤ m ≤ 1` cosine projections of the
stationary PDE vanish). -/
theorem galerkin_nonconst_periodic_witness :
    let α : ℕ → ℝ := fun i ↦ if i = 0 then 4 / 5 else if i = 1 then 1 / 5 else 0
    let γ : ℕ → ℝ := fun i ↦ if i = 0 then 1 / 4 else if i = 1 then -(1 / 10) else 0
    let β : ℕ → ℝ := chemicalFourierCoeff Real.pi γ
    let b₁ : ℝ := 14 / 19
    let b₂ : ℝ := 73 / 76
    let D₂ : ℝ := 161 / 760
    let χ : ℝ := -(283 / 38)
    (0 < (1 : ℝ) ∧ 0 < D₂ ∧ 0 < (1 : ℝ) ∧ 0 < b₁ ∧ b₁ < 1 ∧ 0 < b₂ ∧ b₂ < 1 ∧ χ < 0 ∧
      0 < Real.pi) ∧
    (α 1 ≠ 0 ∧ γ 1 ≠ 0) ∧
    (∀ x : ℝ, 0 < cosineSeries Real.pi 1 α x ∧ 0 < cosineSeries Real.pi 1 γ x) ∧
    (∀ i ≤ 1, β i = chemicalFourierCoeff Real.pi γ i) ∧
    galerkinMode₀₁ b₁ 1 α γ = 0 ∧
    galerkinMode₀₂ b₂ 1 α γ = 0 ∧
    (∀ m : ℕ, 0 < m → m ≤ 1 →
      galerkinMode₁ 1 χ 1 b₁ Real.pi 1 m α γ = 0 ∧
      galerkinMode₂ D₂ 1 b₂ Real.pi 1 m α γ = 0) := by
  intro α γ β b₁ b₂ D₂ χ
  have hpi : 0 < Real.pi := Real.pi_pos
  have hpos_params : 0 < (1 : ℝ) ∧ 0 < D₂ ∧ 0 < (1 : ℝ) ∧ 0 < b₁ ∧ b₁ < 1 ∧
      0 < b₂ ∧ b₂ < 1 ∧ χ < 0 ∧ 0 < Real.pi := by
    refine ⟨one_pos, by norm_num [D₂], one_pos, by norm_num [b₁], by norm_num [b₁],
      by norm_num [b₂], by norm_num [b₂], by norm_num [χ], hpi⟩
  have hnonconst : α 1 ≠ 0 ∧ γ 1 ≠ 0 := by norm_num [α, γ]
  have hpos_prof : ∀ x : ℝ,
      0 < cosineSeries Real.pi 1 α x ∧ 0 < cosineSeries Real.pi 1 γ x := by
    intro x
    have hcos_ge : -1 ≤ Real.cos x := Real.neg_one_le_cos x
    have hcos_le : Real.cos x ≤ 1 := Real.cos_le_one x
    have hpi_div : Real.pi / Real.pi = 1 := div_self hpi.ne'
    have hu : cosineSeries Real.pi 1 α x = 4 / 5 + (1 / 5) * Real.cos x := by
      rw [cosineSeries_def]
      norm_num [Finset.sum_range_succ, α, hpi_div]
    have hv : cosineSeries Real.pi 1 γ x = 1 / 4 - (1 / 10) * Real.cos x := by
      rw [cosineSeries_def]
      norm_num [Finset.sum_range_succ, γ, hpi_div]
      ring
    rw [hu, hv]
    exact ⟨by linarith, by linarith⟩
  have h01 : galerkinMode₀₁ b₁ 1 α γ = 0 := by
    rw [galerkinMode₀₁_def]
    have hico : Finset.Ico 1 2 = {1} := by decide
    rw [hico, Finset.sum_singleton]
    norm_num [α, γ, b₁]
  have h02 : galerkinMode₀₂ b₂ 1 α γ = 0 := by
    rw [galerkinMode₀₂_def]
    have hico : Finset.Ico 1 2 = {1} := by decide
    rw [hico, Finset.sum_singleton]
    norm_num [α, γ, b₂]
  have h1 : galerkinMode₁ 1 χ 1 b₁ Real.pi 1 1 α γ = 0 := by
    rw [galerkinMode₁_one 1 χ 1 b₁ Real.pi (le_refl 1)]
    have hico1 : Finset.Ico 1 1 = ∅ := Finset.Ico_self 1
    have hico2 : Finset.Ico 2 2 = ∅ := Finset.Ico_self 2
    have hpi_div : Real.pi / Real.pi = 1 := div_self hpi.ne'
    have hbeta1 : chemicalFourierCoeff Real.pi γ 1 = -(1 / 20) := by
      rw [chemicalFourierCoeff_def, hpi_div]
      norm_num [γ]
    rw [hico1, hico2, hpi_div, hbeta1]
    simp only [Finset.sum_empty]
    norm_num [α, γ, b₁, χ]
  have h2 : galerkinMode₂ D₂ 1 b₂ Real.pi 1 1 α γ = 0 := by
    rw [galerkinMode₂_one D₂ 1 b₂ Real.pi (le_refl 1)]
    have hico1 : Finset.Ico 1 1 = ∅ := Finset.Ico_self 1
    have hpi_div : Real.pi / Real.pi = 1 := div_self hpi.ne'
    rw [hico1, hpi_div]
    simp only [Finset.sum_empty]
    norm_num [α, γ, b₂, D₂]
  refine ⟨hpos_params, hnonconst, hpos_prof, fun _ _ ↦ rfl, h01, h02, fun m hm hmM ↦ ?_⟩
  have hm1 : m = 1 := by omega
  subst hm1
  exact ⟨h1, h2⟩

end Papers.arxiv_2411_00724
