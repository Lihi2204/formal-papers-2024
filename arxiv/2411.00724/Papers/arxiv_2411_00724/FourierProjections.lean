module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Valentina Bucur and Bakhtier Vasiev, "Formation of stationary periodic patterns in a model of two
competing populations with chemotaxis", arXiv:2411.00724 (v1), https://arxiv.org/abs/2411.00724v1.
Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2411_00724.GalerkinSystem

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Cosine Bilinear Projections and Zero-Mode / Second-Species Galerkin Integrals (`arXiv:2411.00724`)

This module proves the bilinear cosine-series projection identities on `0..L` together with the
exact PDE cosine-mode integral equivalences for the zero modes (`galerkinMode₀₁`, `galerkinMode₀₂`)
and the second-species positive modes (`galerkinMode₂`) in Section 4 of Bucur–Vasiev
(`arXiv:2411.00724v1`):

1. **Bilinear cosine-series integral projections**:
   - `integral_cos_bilinear_zero`: `(1 / L) * ∫₀^L (cosineSeries L M f) (cosineSeries L M g)`
     evaluated via orthogonality.
   - `integral_cos_bilinear_mode`: `(2 / L) * ∫₀^L (cosineSeries L M f) (cosineSeries L M g) *
     cos (m π x / L)` evaluated via product-to-sum identities (`1 ≤ m ≤ M`).
2. **Exact PDE integral-projection equivalences (`\eqref{Fsimeqs_twosp}`)**:
   - `integral_chemotaxisSpatial₁_zero_eq_galerkin`,
     `integral_chemotaxisSpatial₂_zero_eq_galerkin`: exact `cos(0)` projections over `0..L`.
   - `integral_chemotaxisSpatial₂_mul_cos_eq_galerkin`: exact `cos(m k x)` projection for
     `chemotaxisSpatial₂` (`1 ≤ m ≤ M`).

## Main declarations

* `Papers.arxiv_2411_00724.integral_cos_bilinear_zero`,
  `Papers.arxiv_2411_00724.integral_cos_bilinear_mode`,
  `Papers.arxiv_2411_00724.integral_chemotaxisSpatial₁_zero_eq_galerkin`,
  `Papers.arxiv_2411_00724.integral_chemotaxisSpatial₂_zero_eq_galerkin`,
  `Papers.arxiv_2411_00724.integral_chemotaxisSpatial₂_mul_cos_eq_galerkin`.

## Source correspondence

Read against `manuscript_arxiv.tex` (`arXiv:2411.00724v1`):
- Section 4, Eqs. `\eqref{Fseriessystem}` and `\eqref{Fsimeqs_twosp}` (lines 400–445):
  `integral_cos_bilinear_zero`, `integral_cos_bilinear_mode`,
  `integral_chemotaxisSpatial₁_zero_eq_galerkin`,
  `integral_chemotaxisSpatial₂_zero_eq_galerkin`,
  `integral_chemotaxisSpatial₂_mul_cos_eq_galerkin`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2411_00724

open MeasureTheory intervalIntegral

/-! ### 1. Bilinear Cosine-Series Projections -/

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

private lemma integral_cos_triple_eq (L : ℝ) (i j m : ℕ) :
    ∫ x in (0 : ℝ)..L,
        Real.cos ((i : ℝ) * (Real.pi / L) * x) * Real.cos ((j : ℝ) * (Real.pi / L) * x) *
          Real.cos ((m : ℝ) * (Real.pi / L) * x) =
      (1 / 2) *
        ((∫ x in (0 : ℝ)..L,
          Real.cos (((i + j : ℕ) : ℝ) * (Real.pi / L) * x) *
            Real.cos ((m : ℝ) * (Real.pi / L) * x)) +
         (∫ x in (0 : ℝ)..L,
          Real.cos (((if j ≤ i then i - j else j - i : ℕ) : ℝ) * (Real.pi / L) * x) *
            Real.cos ((m : ℝ) * (Real.pi / L) * x))) := by
  have htrig : ∀ x : ℝ,
      Real.cos ((i : ℝ) * (Real.pi / L) * x) * Real.cos ((j : ℝ) * (Real.pi / L) * x) =
        (1 / 2) *
          (Real.cos (((i + j : ℕ) : ℝ) * (Real.pi / L) * x) +
           Real.cos (((if j ≤ i then i - j else j - i : ℕ) : ℝ) * (Real.pi / L) * x)) := by
    intro x
    set k : ℝ := Real.pi / L
    have hadd : Real.cos (((i + j : ℕ) : ℝ) * k * x) =
        Real.cos ((i : ℝ) * k * x) * Real.cos ((j : ℝ) * k * x) -
          Real.sin ((i : ℝ) * k * x) * Real.sin ((j : ℝ) * k * x) := by
      rw [show (((i + j : ℕ) : ℝ) * k * x) = (i : ℝ) * k * x + (j : ℝ) * k * x by
        push_cast; ring, Real.cos_add]
    have hsub :
        Real.cos (((if j ≤ i then i - j else j - i : ℕ) : ℝ) * k * x) =
          Real.cos ((i : ℝ) * k * x) * Real.cos ((j : ℝ) * k * x) +
            Real.sin ((i : ℝ) * k * x) * Real.sin ((j : ℝ) * k * x) := by
      by_cases hji : j ≤ i
      · simp only [hji, ↓reduceIte]
        rw [show (((i - j : ℕ) : ℝ) * k * x) = (i : ℝ) * k * x - (j : ℝ) * k * x by
          rw [Nat.cast_sub hji]; ring, Real.cos_sub]
      · have hij : i ≤ j := Nat.le_of_not_ge hji
        simp only [hji, ↓reduceIte]
        rw [show (((j - i : ℕ) : ℝ) * k * x) = (j : ℝ) * k * x - (i : ℝ) * k * x by
          rw [Nat.cast_sub hij]; ring, Real.cos_sub]
        ring
    rw [hadd, hsub]
    ring
  have hfun : (fun x ↦
      Real.cos ((i : ℝ) * (Real.pi / L) * x) * Real.cos ((j : ℝ) * (Real.pi / L) * x) *
        Real.cos ((m : ℝ) * (Real.pi / L) * x)) =
      fun x ↦ (1 / 2) *
        (Real.cos (((i + j : ℕ) : ℝ) * (Real.pi / L) * x) *
          Real.cos ((m : ℝ) * (Real.pi / L) * x) +
         Real.cos (((if j ≤ i then i - j else j - i : ℕ) : ℝ) * (Real.pi / L) * x) *
          Real.cos ((m : ℝ) * (Real.pi / L) * x)) := by
    funext x
    rw [htrig x]
    ring
  rw [hfun, intervalIntegral.integral_const_mul, intervalIntegral.integral_add]
  · exact ((Real.continuous_cos.comp (by fun_prop)).mul
      (Real.continuous_cos.comp (by fun_prop))).intervalIntegrable _ _
  · exact ((Real.continuous_cos.comp (by fun_prop)).mul
      (Real.continuous_cos.comp (by fun_prop))).intervalIntegrable _ _

private lemma integral_cos_prod_eq_zero_if (L : ℝ) (a b : ℕ) :
    ∫ x in (0 : ℝ)..L,
        Real.cos ((a : ℝ) * (Real.pi / L) * x) * Real.cos ((b : ℝ) * (Real.pi / L) * x) =
      if a = b then (if a = 0 then L else L / 2) else 0 := by
  by_cases hab : a = b
  · subst hab
    simp only [↓reduceIte, integral_cos_sq_freq]
  · simp only [hab, ↓reduceIte, integral_cos_mul_cos_freq hab]

private lemma integral_cos_triple_zero {L : ℝ} (hL : L ≠ 0) (i j : ℕ) :
    (1 / L) * ∫ x in (0 : ℝ)..L,
        Real.cos ((i : ℝ) * (Real.pi / L) * x) * Real.cos ((j : ℝ) * (Real.pi / L) * x) =
      if i = j then (if i = 0 then 1 else 1 / 2) else 0 := by
  rw [integral_cos_prod_eq_zero_if L i j]
  split_ifs <;> simp_all [mul_comm, div_eq_mul_inv]

/-- Zero-mode average `(1 / L) * ∫₀^L (cosineSeries L M f x * cosineSeries L M g x)` on `0..L`
for `L ≠ 0`. -/
theorem integral_cos_bilinear_zero {L : ℝ} (hL : L ≠ 0) (M : ℕ) (f g : ℕ → ℝ) :
    (1 / L) * ∫ x in (0 : ℝ)..L, cosineSeries L M f x * cosineSeries L M g x =
      f 0 * g 0 + ∑ i ∈ Finset.Ico 1 (M + 1), f i * g i / 2 := by
  have hfun : (fun x ↦ cosineSeries L M f x * cosineSeries L M g x) =
      fun x ↦ ∑ i ∈ Finset.range (M + 1), ∑ j ∈ Finset.range (M + 1),
        (f i * g j) *
          (Real.cos ((i : ℝ) * (Real.pi / L) * x) * Real.cos ((j : ℝ) * (Real.pi / L) * x)) := by
    funext x
    rw [cosineSeries_def, cosineSeries_def, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  rw [hfun, intervalIntegral.integral_finsetSum, Finset.mul_sum]
  · have hinner : ∀ i ∈ Finset.range (M + 1),
        (1 / L) * (∫ x in (0 : ℝ)..L, ∑ j ∈ Finset.range (M + 1),
          (f i * g j) *
            (Real.cos ((i : ℝ) * (Real.pi / L) * x) * Real.cos ((j : ℝ) * (Real.pi / L) * x))) =
          f i * g i * (if i = 0 then 1 else 1 / 2) := by
      intro i hi
      rw [intervalIntegral.integral_finsetSum]
      · rw [Finset.sum_eq_single i]
        · rw [intervalIntegral.integral_const_mul]
          have h1 := integral_cos_triple_zero hL i i
          simp only [↓reduceIte] at h1
          calc
            (1 / L) * ((f i * g i) * ∫ x in (0 : ℝ)..L,
                Real.cos ((i : ℝ) * (Real.pi / L) * x) *
                  Real.cos ((i : ℝ) * (Real.pi / L) * x))
              = (f i * g i) * ((1 / L) * ∫ x in (0 : ℝ)..L,
                  Real.cos ((i : ℝ) * (Real.pi / L) * x) *
                    Real.cos ((i : ℝ) * (Real.pi / L) * x)) := by ring
            _ = f i * g i * (if i = 0 then 1 else 1 / 2) := by rw [h1]
        · intro j _ hji
          rw [intervalIntegral.integral_const_mul, integral_cos_mul_cos_freq hji.symm, mul_zero]
        · intro hnot; exact absurd hi hnot
      · intro j _
        exact ((Real.continuous_cos.comp (by fun_prop)).mul
          (Real.continuous_cos.comp (by fun_prop))).intervalIntegrable _ _ |>.const_mul _
    rw [Finset.sum_congr rfl hinner]
    have hsplit : Finset.range (M + 1) = insert 0 (Finset.Ico 1 (M + 1)) := by
      ext i
      simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]
      omega
    rw [hsplit, Finset.sum_insert (by simp)]
    simp only [↓reduceIte, mul_one]
    congr 1
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hi0 : i ≠ 0 := by have := (Finset.mem_Ico.mp hi).1; omega
    simp [hi0, div_eq_mul_inv]
  · intro i _
    exact (continuous_finsetSum _ fun j _ ↦
      ((Real.continuous_cos.comp (by fun_prop)).mul
        (Real.continuous_cos.comp (by fun_prop))).const_mul _).intervalIntegrable _ _

private lemma integral_cos_prod_eq_pos (L : ℝ) {a m : ℕ} (hm : 0 < m) :
    ∫ x in (0 : ℝ)..L,
        Real.cos ((a : ℝ) * (Real.pi / L) * x) * Real.cos ((m : ℝ) * (Real.pi / L) * x) =
      if a = m then L / 2 else 0 := by
  rw [integral_cos_prod_eq_zero_if]
  by_cases ham : a = m
  · subst ham; simp [hm.ne']
  · simp [ham]

/-- Positive-mode projection `(2 / L) * ∫₀^L (cosineSeries L M f * cosineSeries L M g) *
cos (m π x / L)` on `0..L` for `L ≠ 0` and `1 ≤ m ≤ M`. -/
theorem integral_cos_bilinear_mode {L : ℝ} (hL : L ≠ 0) (M m : ℕ)
    (hm : 0 < m) (hmM : m ≤ M) (f g : ℕ → ℝ) :
    (2 / L) * ∫ x in (0 : ℝ)..L,
        cosineSeries L M f x * cosineSeries L M g x * Real.cos ((m : ℝ) * (Real.pi / L) * x) =
      f 0 * g m + f m * g 0 +
        (1 / 2) * ∑ i ∈ Finset.Ico 1 m, f i * g (m - i) +
        (1 / 2) * ∑ i ∈ Finset.Ico 1 (M + 1 - m), (f i * g (i + m) + f (i + m) * g i) := by
  have hfun : (fun x ↦ cosineSeries L M f x * cosineSeries L M g x *
      Real.cos ((m : ℝ) * (Real.pi / L) * x)) =
      fun x ↦ ∑ i ∈ Finset.range (M + 1), ∑ j ∈ Finset.range (M + 1),
        (f i * g j) *
          (Real.cos ((i : ℝ) * (Real.pi / L) * x) * Real.cos ((j : ℝ) * (Real.pi / L) * x) *
            Real.cos ((m : ℝ) * (Real.pi / L) * x)) := by
    funext x
    rw [cosineSeries_def, cosineSeries_def, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  rw [hfun, intervalIntegral.integral_finsetSum, Finset.mul_sum]
  · have hterm : ∀ i ∈ Finset.range (M + 1),
        (2 / L) * ∫ x in (0 : ℝ)..L, ∑ j ∈ Finset.range (M + 1),
          (f i * g j) *
            (Real.cos ((i : ℝ) * (Real.pi / L) * x) * Real.cos ((j : ℝ) * (Real.pi / L) * x) *
              Real.cos ((m : ℝ) * (Real.pi / L) * x)) =
          ∑ j ∈ Finset.range (M + 1),
            (f i * g j) *
              (1 / 2 *
                ((if i + j = m then (1 : ℝ) else 0) +
                 (if j ≤ i ∧ i - j = m then (1 : ℝ) else 0) +
                 (if i < j ∧ j - i = m then (1 : ℝ) else 0))) := by
      intro i _
      have hite (P : Prop) [Decidable P] :
          (if P then L / 2 else 0) = (L / 2) * (if P then (1 : ℝ) else 0) := by
        split_ifs <;> ring
      rw [intervalIntegral.integral_finsetSum, Finset.mul_sum]
      · refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [intervalIntegral.integral_const_mul, integral_cos_triple_eq L i j m,
          integral_cos_prod_eq_pos L hm]
        by_cases hji : j ≤ i
        · simp only [hji, ↓reduceIte, integral_cos_prod_eq_pos L hm,
            true_and, show ¬ (i < j) by omega, false_and, add_zero]
          rw [hite (i + j = m), hite (i - j = m)]
          field_simp [hL]
        · have hij : i < j := lt_of_not_ge hji
          simp only [hji, ↓reduceIte, integral_cos_prod_eq_pos L hm,
            false_and, hij, true_and]
          rw [hite (i + j = m), hite (j - i = m)]
          field_simp [hL]
          ring
      · intro j _
        exact ((Real.continuous_cos.comp (by fun_prop)).mul
          (Real.continuous_cos.comp (by fun_prop))).mul
          (Real.continuous_cos.comp (by fun_prop)) |>.intervalIntegrable _ _ |>.const_mul _
    rw [Finset.sum_congr rfl hterm]
    have hsplit1 :
        ∑ i ∈ Finset.range (M + 1), ∑ j ∈ Finset.range (M + 1),
          (f i * g j) *
            (1 / 2 *
              ((if i + j = m then (1 : ℝ) else 0) +
               (if j ≤ i ∧ i - j = m then (1 : ℝ) else 0) +
               (if i < j ∧ j - i = m then (1 : ℝ) else 0))) =
        (1 / 2) * (∑ i ∈ Finset.range (M + 1), ∑ j ∈ Finset.range (M + 1),
          if i + j = m then f i * g j else 0) +
        (1 / 2) * (∑ i ∈ Finset.range (M + 1), ∑ j ∈ Finset.range (M + 1),
          if j ≤ i ∧ i - j = m then f i * g j else 0) +
        (1 / 2) * (∑ i ∈ Finset.range (M + 1), ∑ j ∈ Finset.range (M + 1),
          if i < j ∧ j - i = m then f i * g j else 0) := by
      have hterm1 : ∀ i j : ℕ,
          (f i * g j) *
            (1 / 2 *
              ((if i + j = m then (1 : ℝ) else 0) +
               (if j ≤ i ∧ i - j = m then (1 : ℝ) else 0) +
               (if i < j ∧ j - i = m then (1 : ℝ) else 0))) =
            ((1 / 2) * (if i + j = m then f i * g j else 0) +
             (1 / 2) * (if j ≤ i ∧ i - j = m then f i * g j else 0)) +
            (1 / 2) * (if i < j ∧ j - i = m then f i * g j else 0) := by
        intro i j
        split_ifs <;> ring
      simp_rw [hterm1, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [hsplit1]
    have hS1 :
        (∑ i ∈ Finset.range (M + 1), ∑ j ∈ Finset.range (M + 1),
          if i + j = m then f i * g j else 0) =
        f 0 * g m + f m * g 0 + ∑ i ∈ Finset.Ico 1 m, f i * g (m - i) := by
      have hinner : ∀ i ∈ Finset.range (M + 1),
          (∑ j ∈ Finset.range (M + 1), if i + j = m then f i * g j else 0) =
            if i ≤ m then f i * g (m - i) else 0 := by
        intro i _
        by_cases him : i ≤ m
        · simp only [him, ↓reduceIte]
          rw [Finset.sum_eq_single (m - i)]
          · simp [show i + (m - i) = m by omega]
          · intro j _ hj; simp only [ite_eq_right_iff]; intro h; omega
          · intro hnot; exfalso; apply hnot; rw [Finset.mem_range]; omega
        · simp only [him, ↓reduceIte]
          exact Finset.sum_eq_zero fun j _ ↦ by
            simp only [ite_eq_right_iff]; intro h; omega
      rw [Finset.sum_congr rfl hinner]
      have hrange :
          (∑ i ∈ Finset.range (M + 1), if i ≤ m then f i * g (m - i) else 0) =
          ∑ i ∈ Finset.range (m + 1), f i * g (m - i) := by
        rw [← Finset.sum_filter]
        have hflt :
            Finset.filter (fun i ↦ i ≤ m) (Finset.range (M + 1)) = Finset.range (m + 1) := by
          ext i; simp only [Finset.mem_filter, Finset.mem_range]; omega
        rw [hflt]
      rw [hrange, Finset.sum_range_succ, Nat.sub_self]
      have hpos : Finset.range m = insert 0 (Finset.Ico 1 m) := by
        ext i; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
      rw [hpos, Finset.sum_insert (by simp), Nat.sub_zero]
      ring
    have hS2 :
        (∑ i ∈ Finset.range (M + 1), ∑ j ∈ Finset.range (M + 1),
          if j ≤ i ∧ i - j = m then f i * g j else 0) =
        f m * g 0 + ∑ i ∈ Finset.Ico 1 (M + 1 - m), f (i + m) * g i := by
      rw [Finset.sum_comm]
      have hinner : ∀ j ∈ Finset.range (M + 1),
          (∑ i ∈ Finset.range (M + 1), if j ≤ i ∧ i - j = m then f i * g j else 0) =
            if j ≤ M - m then f (j + m) * g j else 0 := by
        intro j _
        by_cases hjm : j ≤ M - m
        · simp only [hjm, ↓reduceIte]
          rw [Finset.sum_eq_single (j + m)]
          · simp
          · intro i _ hi; simp only [ite_eq_right_iff]; rintro ⟨_, _⟩; omega
          · intro hnot; exfalso; apply hnot; rw [Finset.mem_range]; omega
        · simp only [hjm, ↓reduceIte]
          exact Finset.sum_eq_zero fun i hi ↦ by
            rw [Finset.mem_range] at hi
            simp only [ite_eq_right_iff]; rintro ⟨_, _⟩; omega
      rw [Finset.sum_congr rfl hinner, ← Finset.sum_filter]
      have hflt : Finset.filter (fun j ↦ j ≤ M - m) (Finset.range (M + 1)) =
          Finset.range (M + 1 - m) := by
        ext j; simp only [Finset.mem_filter, Finset.mem_range]; omega
      rw [hflt]
      have hpos : Finset.range (M + 1 - m) = insert 0 (Finset.Ico 1 (M + 1 - m)) := by
        ext j; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
      rw [hpos, Finset.sum_insert (by simp), zero_add]
    have hS3 :
        (∑ i ∈ Finset.range (M + 1), ∑ j ∈ Finset.range (M + 1),
          if i < j ∧ j - i = m then f i * g j else 0) =
        f 0 * g m + ∑ i ∈ Finset.Ico 1 (M + 1 - m), f i * g (i + m) := by
      have hinner : ∀ i ∈ Finset.range (M + 1),
          (∑ j ∈ Finset.range (M + 1), if i < j ∧ j - i = m then f i * g j else 0) =
            if i ≤ M - m then f i * g (i + m) else 0 := by
        intro i _
        by_cases him : i ≤ M - m
        · simp only [him, ↓reduceIte]
          rw [Finset.sum_eq_single (i + m)]
          · simp [hm]
          · intro j _ hj; simp only [ite_eq_right_iff]; rintro ⟨_, _⟩; omega
          · intro hnot; exfalso; apply hnot; rw [Finset.mem_range]; omega
        · simp only [him, ↓reduceIte]
          exact Finset.sum_eq_zero fun j hj ↦ by
            rw [Finset.mem_range] at hj
            simp only [ite_eq_right_iff]; rintro ⟨_, _⟩; omega
      rw [Finset.sum_congr rfl hinner, ← Finset.sum_filter]
      have hflt : Finset.filter (fun i ↦ i ≤ M - m) (Finset.range (M + 1)) =
          Finset.range (M + 1 - m) := by
        ext i; simp only [Finset.mem_filter, Finset.mem_range]; omega
      rw [hflt]
      have hpos : Finset.range (M + 1 - m) = insert 0 (Finset.Ico 1 (M + 1 - m)) := by
        ext i; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
      rw [hpos, Finset.sum_insert (by simp), zero_add]
    rw [hS1, hS2, hS3, Finset.sum_add_distrib]
    have hcomm :
        ∑ x ∈ Finset.Ico 1 (M + 1 - m), f x * g (x + m) +
          ∑ x ∈ Finset.Ico 1 (M + 1 - m), f (x + m) * g x =
        ∑ x ∈ Finset.Ico 1 (M + 1 - m), f (x + m) * g x +
          ∑ x ∈ Finset.Ico 1 (M + 1 - m), f x * g (x + m) :=
      add_comm _ _
    linarith
  · intro i _
    exact (continuous_finsetSum _ fun j _ ↦
      (((Real.continuous_cos.comp (by fun_prop)).mul
        (Real.continuous_cos.comp (by fun_prop))).mul
        (Real.continuous_cos.comp (by fun_prop))).const_mul _).intervalIntegrable _ _

/-! ### 2. Zero-Mode and Second-Species PDE Projection Equivalences -/

/-- **Exact zeroth-mode Galerkin equivalence (`u`)**: for `L ≠ 0`, integrating
`chemotaxisSpatial₁` over `0..L` (normalized by `1 / L`) equals `r₁ * galerkinMode₀₁ b₁ M α γ`. -/
theorem integral_chemotaxisSpatial₁_zero_eq_galerkin {L : ℝ} (hL : L ≠ 0) (D₁ χ r₁ b₁ : ℝ)
    (M : ℕ) (α γ β : ℕ → ℝ) :
    (1 / L) * ∫ x in (0 : ℝ)..L,
        chemotaxisSpatial₁ D₁ χ r₁ b₁
          (cosineSeries L M α) (cosineSeries L M γ) (cosineSeries L M β) x =
      r₁ * galerkinMode₀₁ b₁ M α γ := by
  have hfun : (fun x ↦ chemotaxisSpatial₁ D₁ χ r₁ b₁
      (cosineSeries L M α) (cosineSeries L M γ) (cosineSeries L M β) x) =
      fun x ↦
        (-D₁ * ∑ i ∈ Finset.range (M + 1),
            ((i : ℝ) * (Real.pi / L)) ^ 2 * α i * Real.cos ((i : ℝ) * (Real.pi / L) * x)) +
        χ * deriv (fun y ↦ cosineSeries L M α y *
          ∑ i ∈ Finset.range (M + 1),
            (i : ℝ) * (Real.pi / L) * β i * Real.sin ((i : ℝ) * (Real.pi / L) * y)) x +
        (r₁ * cosineSeries L M α x - r₁ * (cosineSeries L M α x * cosineSeries L M α x) -
          r₁ * b₁ * (cosineSeries L M α x * cosineSeries L M γ x)) := by
    funext x
    rw [chemotaxisSpatial₁_cosineSeries]
    ring
  have hF_deriv : ∀ x : ℝ,
      HasDerivAt (fun y ↦ cosineSeries L M α y *
        ∑ i ∈ Finset.range (M + 1),
          (i : ℝ) * (Real.pi / L) * β i * Real.sin ((i : ℝ) * (Real.pi / L) * y))
        (deriv (fun y ↦ cosineSeries L M α y *
          ∑ i ∈ Finset.range (M + 1),
            (i : ℝ) * (Real.pi / L) * β i * Real.sin ((i : ℝ) * (Real.pi / L) * y)) x) x := by
    intro x
    have hdiff : Differentiable ℝ (fun y ↦ cosineSeries L M α y *
        ∑ i ∈ Finset.range (M + 1),
          (i : ℝ) * (Real.pi / L) * β i * Real.sin ((i : ℝ) * (Real.pi / L) * y)) := by
      refine (contDiff_cosineSeries L M α 1).differentiable one_ne_zero |>.mul ?_
      exact Differentiable.fun_sum fun i _ ↦
        (Differentiable.const_mul (Real.differentiable_sin.comp (by fun_prop)) _)
    exact (hdiff x).hasDerivAt
  have hflux_int :
      ∫ x in (0 : ℝ)..L,
        deriv (fun y ↦ cosineSeries L M α y *
          ∑ i ∈ Finset.range (M + 1),
            (i : ℝ) * (Real.pi / L) * β i * Real.sin ((i : ℝ) * (Real.pi / L) * y)) x = 0 := by
    let G : ℝ → ℝ := fun y ↦ cosineSeries L M α y *
      ∑ i ∈ Finset.range (M + 1),
        (i : ℝ) * (Real.pi / L) * β i * Real.sin ((i : ℝ) * (Real.pi / L) * y)
    have hG_cd : ContDiff ℝ 2 G :=
      (contDiff_cosineSeries L M α 2).mul
        (ContDiff.sum fun i _ ↦
          contDiff_const.mul (Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)))
    have hG_int : IntervalIntegrable (deriv G) volume 0 L :=
      (hG_cd.continuous_deriv one_le_two).intervalIntegrable 0 L
    have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hF_deriv x) hG_int
    rw [hint]
    have h0 : ∑ i ∈ Finset.range (M + 1),
        (i : ℝ) * (Real.pi / L) * β i * Real.sin ((i : ℝ) * (Real.pi / L) * 0) = 0 := by
      simp
    have hLsin : ∑ i ∈ Finset.range (M + 1),
        (i : ℝ) * (Real.pi / L) * β i * Real.sin ((i : ℝ) * (Real.pi / L) * L) = 0 := by
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      have harg : (i : ℝ) * (Real.pi / L) * L = (i : ℝ) * Real.pi := by field_simp [hL]
      rw [harg, Real.sin_nat_mul_pi, mul_zero]
    rw [h0, hLsin, mul_zero, mul_zero, sub_self]
  have hdiff_int :
      ∫ x in (0 : ℝ)..L,
        ∑ i ∈ Finset.range (M + 1),
          ((i : ℝ) * (Real.pi / L)) ^ 2 * α i * Real.cos ((i : ℝ) * (Real.pi / L) * x) = 0 := by
    rw [intervalIntegral.integral_finsetSum]
    · refine Finset.sum_eq_zero fun i _ ↦ ?_
      by_cases hi : i = 0
      · subst hi; simp
      · have horth := integral_cos_mul_cos_freq (L := L) hi
        simp only [Nat.cast_zero, zero_mul, Real.cos_zero, mul_one] at horth
        rw [intervalIntegral.integral_const_mul, horth, mul_zero]
    · intro i _
      exact (Real.continuous_cos.comp (by fun_prop)).intervalIntegrable _ _ |>.const_mul _
  have hcU := continuous_cosineSeries L M α
  have hcV := continuous_cosineSeries L M γ
  have h1 : IntervalIntegrable (fun x ↦ -D₁ * ∑ i ∈ Finset.range (M + 1),
      ((i : ℝ) * (Real.pi / L)) ^ 2 * α i * Real.cos ((i : ℝ) * (Real.pi / L) * x)) volume 0 L :=
    (continuous_finsetSum _ fun i _ ↦
      continuous_const.mul (Real.continuous_cos.comp (by fun_prop))).const_mul (-D₁)
      |>.intervalIntegrable _ _
  have h2 : IntervalIntegrable (fun x ↦ χ * deriv (fun y ↦ cosineSeries L M α y *
      ∑ i ∈ Finset.range (M + 1),
        (i : ℝ) * (Real.pi / L) * β i * Real.sin ((i : ℝ) * (Real.pi / L) * y)) x) volume 0 L :=
    ((contDiff_cosineSeries L M α 2).mul (ContDiff.sum fun i _ ↦
      contDiff_const.mul
        (Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)))).continuous_deriv
      one_le_two |>.const_mul χ |>.intervalIntegrable _ _
  have h3a : IntervalIntegrable (fun x ↦ r₁ * cosineSeries L M α x) volume 0 L :=
    (hcU.const_mul r₁).intervalIntegrable _ _
  have h3b : IntervalIntegrable (fun x ↦ r₁ * (cosineSeries L M α x * cosineSeries L M α x))
      volume 0 L := ((hcU.mul hcU).const_mul r₁).intervalIntegrable _ _
  have h3c : IntervalIntegrable
      (fun x ↦ r₁ * b₁ * (cosineSeries L M α x * cosineSeries L M γ x)) volume 0 L :=
    ((hcU.mul hcV).const_mul (r₁ * b₁)).intervalIntegrable _ _
  rw [hfun, intervalIntegral.integral_add (h1.add h2) ((h3a.sub h3b).sub h3c),
    intervalIntegral.integral_add h1 h2, intervalIntegral.integral_sub (h3a.sub h3b) h3c,
    intervalIntegral.integral_sub h3a h3b, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    hdiff_int, hflux_int]
  have hu0 : (1 / L) * ∫ x in (0 : ℝ)..L, cosineSeries L M α x = α 0 := by
    simpa [cosineCoeff₀_def] using cosineCoeff₀_cosineSeries hL M α
  have hu2 := integral_cos_bilinear_zero hL M α α
  have huv := integral_cos_bilinear_zero hL M α γ
  have hdist :
      (1 / L) * (-D₁ * 0 + χ * 0 +
          (((r₁ * ∫ x in (0 : ℝ)..L, cosineSeries L M α x) -
              r₁ * ∫ x in (0 : ℝ)..L, cosineSeries L M α x * cosineSeries L M α x) -
            r₁ * b₁ * ∫ x in (0 : ℝ)..L, cosineSeries L M α x * cosineSeries L M γ x)) =
        r₁ * ((1 / L) * ∫ x in (0 : ℝ)..L, cosineSeries L M α x) -
          r₁ * ((1 / L) * ∫ x in (0 : ℝ)..L, cosineSeries L M α x * cosineSeries L M α x) -
          r₁ * b₁ * ((1 / L) * ∫ x in (0 : ℝ)..L, cosineSeries L M α x * cosineSeries L M γ x) := by
    ring
  rw [hdist, hu0, hu2, huv, galerkinMode₀₁_def]
  simp only [← sq]
  ring

/-- **Exact zeroth-mode Galerkin equivalence (`v`)**: for `L ≠ 0`, integrating
`chemotaxisSpatial₂` over `0..L` (normalized by `1 / L`) equals `r₂ * galerkinMode₀₂ b₂ M α γ`. -/
theorem integral_chemotaxisSpatial₂_zero_eq_galerkin {L : ℝ} (hL : L ≠ 0) (D₂ r₂ b₂ : ℝ)
    (M : ℕ) (α γ : ℕ → ℝ) :
    (1 / L) * ∫ x in (0 : ℝ)..L,
        chemotaxisSpatial₂ D₂ r₂ b₂ (cosineSeries L M α) (cosineSeries L M γ) x =
      r₂ * galerkinMode₀₂ b₂ M α γ := by
  have hfun : (fun x ↦ chemotaxisSpatial₂ D₂ r₂ b₂ (cosineSeries L M α) (cosineSeries L M γ) x) =
      fun x ↦
        (-D₂ * ∑ i ∈ Finset.range (M + 1),
            ((i : ℝ) * (Real.pi / L)) ^ 2 * γ i * Real.cos ((i : ℝ) * (Real.pi / L) * x)) +
        (r₂ * cosineSeries L M γ x - r₂ * (cosineSeries L M γ x * cosineSeries L M γ x) -
          r₂ * b₂ * (cosineSeries L M α x * cosineSeries L M γ x)) := by
    funext x
    rw [chemotaxisSpatial₂_cosineSeries]
    ring
  have hdiff_int :
      ∫ x in (0 : ℝ)..L,
        ∑ i ∈ Finset.range (M + 1),
          ((i : ℝ) * (Real.pi / L)) ^ 2 * γ i * Real.cos ((i : ℝ) * (Real.pi / L) * x) = 0 := by
    rw [intervalIntegral.integral_finsetSum]
    · refine Finset.sum_eq_zero fun i _ ↦ ?_
      by_cases hi : i = 0
      · subst hi; simp
      · have horth := integral_cos_mul_cos_freq (L := L) hi
        simp only [Nat.cast_zero, zero_mul, Real.cos_zero, mul_one] at horth
        rw [intervalIntegral.integral_const_mul, horth, mul_zero]
    · intro i _
      exact (Real.continuous_cos.comp (by fun_prop)).intervalIntegrable _ _ |>.const_mul _
  have hcU := continuous_cosineSeries L M α
  have hcV := continuous_cosineSeries L M γ
  have h1 : IntervalIntegrable (fun x ↦ -D₂ * ∑ i ∈ Finset.range (M + 1),
      ((i : ℝ) * (Real.pi / L)) ^ 2 * γ i * Real.cos ((i : ℝ) * (Real.pi / L) * x)) volume 0 L :=
    (continuous_finsetSum _ fun i _ ↦
      continuous_const.mul (Real.continuous_cos.comp (by fun_prop))).const_mul (-D₂)
      |>.intervalIntegrable _ _
  have h3a : IntervalIntegrable (fun x ↦ r₂ * cosineSeries L M γ x) volume 0 L :=
    (hcV.const_mul r₂).intervalIntegrable _ _
  have h3b : IntervalIntegrable (fun x ↦ r₂ * (cosineSeries L M γ x * cosineSeries L M γ x))
      volume 0 L := ((hcV.mul hcV).const_mul r₂).intervalIntegrable _ _
  have h3c : IntervalIntegrable
      (fun x ↦ r₂ * b₂ * (cosineSeries L M α x * cosineSeries L M γ x)) volume 0 L :=
    ((hcU.mul hcV).const_mul (r₂ * b₂)).intervalIntegrable _ _
  rw [hfun, intervalIntegral.integral_add h1 ((h3a.sub h3b).sub h3c),
    intervalIntegral.integral_sub (h3a.sub h3b) h3c, intervalIntegral.integral_sub h3a h3b,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, hdiff_int]
  have hv0 : (1 / L) * ∫ x in (0 : ℝ)..L, cosineSeries L M γ x = γ 0 := by
    simpa [cosineCoeff₀_def] using cosineCoeff₀_cosineSeries hL M γ
  have hv2 := integral_cos_bilinear_zero hL M γ γ
  have huv := integral_cos_bilinear_zero hL M α γ
  have hdist :
      (1 / L) * (-D₂ * 0 +
          (((r₂ * ∫ x in (0 : ℝ)..L, cosineSeries L M γ x) -
              r₂ * ∫ x in (0 : ℝ)..L, cosineSeries L M γ x * cosineSeries L M γ x) -
            r₂ * b₂ * ∫ x in (0 : ℝ)..L, cosineSeries L M α x * cosineSeries L M γ x)) =
        r₂ * ((1 / L) * ∫ x in (0 : ℝ)..L, cosineSeries L M γ x) -
          r₂ * ((1 / L) * ∫ x in (0 : ℝ)..L, cosineSeries L M γ x * cosineSeries L M γ x) -
          r₂ * b₂ * ((1 / L) * ∫ x in (0 : ℝ)..L, cosineSeries L M α x * cosineSeries L M γ x) := by
    ring
  rw [hdist, hv0, hv2, huv, galerkinMode₀₂_def]
  simp only [← sq]
  ring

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

/-- **Exact positive-mode Galerkin equivalence (`v`)**: for `L ≠ 0` and `1 ≤ m ≤ M`, projecting
`chemotaxisSpatial₂` against `(2 / L) * cos (m π x / L)` over `0..L` equals
`galerkinMode₂ D₂ r₂ b₂ L M m α γ`. -/
theorem integral_chemotaxisSpatial₂_mul_cos_eq_galerkin {L : ℝ} (hL : L ≠ 0) (D₂ r₂ b₂ : ℝ)
    (M m : ℕ) (hm : 0 < m) (hmM : m ≤ M) (α γ : ℕ → ℝ) :
    (2 / L) * ∫ x in (0 : ℝ)..L,
        chemotaxisSpatial₂ D₂ r₂ b₂ (cosineSeries L M α) (cosineSeries L M γ) x *
          Real.cos ((m : ℝ) * (Real.pi / L) * x) =
      galerkinMode₂ D₂ r₂ b₂ L M m α γ := by
  set k := Real.pi / L
  have hfun : (fun x ↦ chemotaxisSpatial₂ D₂ r₂ b₂
      (cosineSeries L M α) (cosineSeries L M γ) x * Real.cos ((m : ℝ) * k * x)) =
      fun x ↦
        (-D₂ * ∑ i ∈ Finset.range (M + 1),
          ((i : ℝ) * k) ^ 2 * γ i * (Real.cos ((i : ℝ) * k * x) * Real.cos ((m : ℝ) * k * x))) +
        (r₂ * (cosineSeries L M γ x * Real.cos ((m : ℝ) * k * x)) -
          r₂ * (cosineSeries L M γ x * cosineSeries L M γ x * Real.cos ((m : ℝ) * k * x)) -
          r₂ * b₂ *
            (cosineSeries L M α x * cosineSeries L M γ x * Real.cos ((m : ℝ) * k * x))) := by
    funext x
    rw [chemotaxisSpatial₂_cosineSeries]
    have hsum :
        (-D₂ * ∑ i ∈ Finset.range (M + 1),
            ((i : ℝ) * k) ^ 2 * γ i * Real.cos ((i : ℝ) * k * x)) *
          Real.cos ((m : ℝ) * k * x) =
        -D₂ * ∑ i ∈ Finset.range (M + 1),
          ((i : ℝ) * k) ^ 2 * γ i *
            (Real.cos ((i : ℝ) * k * x) * Real.cos ((m : ℝ) * k * x)) := by
      rw [Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      ring
    rw [add_mul, hsum]; ring
  have hdiff_proj := integral_cos_diffusion_proj hL D₂ M m hm hmM γ
  have hcU := continuous_cosineSeries L M α
  have hcV := continuous_cosineSeries L M γ
  have hcos_m : Continuous (fun x ↦ Real.cos ((m : ℝ) * k * x)) :=
    Real.continuous_cos.comp (by fun_prop)
  have h1 : IntervalIntegrable (fun x ↦ -D₂ * ∑ i ∈ Finset.range (M + 1),
      ((i : ℝ) * k) ^ 2 * γ i * (Real.cos ((i : ℝ) * k * x) * Real.cos ((m : ℝ) * k * x)))
      volume 0 L :=
    (continuous_finsetSum _ fun i _ ↦
      continuous_const.mul ((Real.continuous_cos.comp (by fun_prop)).mul hcos_m)).const_mul (-D₂)
      |>.intervalIntegrable _ _
  have h3a : IntervalIntegrable (fun x ↦ r₂ * (cosineSeries L M γ x * Real.cos ((m : ℝ) * k * x)))
      volume 0 L := ((hcV.mul hcos_m).const_mul r₂).intervalIntegrable _ _
  have h3b : IntervalIntegrable
      (fun x ↦ r₂ * (cosineSeries L M γ x * cosineSeries L M γ x * Real.cos ((m : ℝ) * k * x)))
      volume 0 L := (((hcV.mul hcV).mul hcos_m).const_mul r₂).intervalIntegrable _ _
  have h3c : IntervalIntegrable
      (fun x ↦ r₂ * b₂ * (cosineSeries L M α x * cosineSeries L M γ x * Real.cos ((m : ℝ) * k * x)))
      volume 0 L := (((hcU.mul hcV).mul hcos_m).const_mul (r₂ * b₂)).intervalIntegrable _ _
  rw [hfun, intervalIntegral.integral_add h1 ((h3a.sub h3b).sub h3c),
    intervalIntegral.integral_sub (h3a.sub h3b) h3c, intervalIntegral.integral_sub h3a h3b,
    mul_add, mul_sub, mul_sub]
  have hv_m : (2 / L) * ∫ x in (0 : ℝ)..L, cosineSeries L M γ x * Real.cos ((m : ℝ) * k * x) =
      γ m := by
    have h := cosineCoeff_cosineSeries hL M m hm γ
    simp only [hmM, ↓reduceIte, cosineCoeff_def] at h
    simpa [k, div_eq_mul_inv, mul_assoc, mul_comm, mul_left_comm] using h
  have hvv_m := integral_cos_bilinear_mode hL M m hm hmM γ γ
  have huv_m := integral_cos_bilinear_mode hL M m hm hmM α γ
  rw [hdiff_proj]
  have h1a : (2 / L) * ∫ x in (0 : ℝ)..L,
      r₂ * (cosineSeries L M γ x * Real.cos ((m : ℝ) * k * x)) = r₂ * γ m := by
    rw [intervalIntegral.integral_const_mul, ← mul_assoc, mul_comm (2 / L) r₂, mul_assoc, hv_m]
  have h1b : (2 / L) * ∫ x in (0 : ℝ)..L,
      r₂ * (cosineSeries L M γ x * cosineSeries L M γ x * Real.cos ((m : ℝ) * k * x)) =
      r₂ * (2 * γ 0 * γ m + (1 / 2) * ∑ i ∈ Finset.Ico 1 m, γ i * γ (m - i) +
        ∑ i ∈ Finset.Ico 1 (M + 1 - m), γ i * γ (i + m)) := by
    rw [intervalIntegral.integral_const_mul, ← mul_assoc, mul_comm (2 / L) r₂, mul_assoc, hvv_m]
    have hsum_dbl :
        (1 / 2) * ∑ i ∈ Finset.Ico 1 (M + 1 - m), (γ i * γ (i + m) + γ (i + m) * γ i) =
          ∑ i ∈ Finset.Ico 1 (M + 1 - m), γ i * γ (i + m) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_; ring
    rw [show r₂ * (γ 0 * γ m + γ m * γ 0 + (1 / 2) * ∑ i ∈ Finset.Ico 1 m, γ i * γ (m - i) +
          (1 / 2) * ∑ i ∈ Finset.Ico 1 (M + 1 - m), (γ i * γ (i + m) + γ (i + m) * γ i)) =
        r₂ * (2 * γ 0 * γ m + (1 / 2) * ∑ i ∈ Finset.Ico 1 m, γ i * γ (m - i) +
          (1 / 2) * ∑ i ∈ Finset.Ico 1 (M + 1 - m), (γ i * γ (i + m) + γ (i + m) * γ i)) by ring,
      hsum_dbl]
  have h1c : (2 / L) * ∫ x in (0 : ℝ)..L,
      r₂ * b₂ * (cosineSeries L M α x * cosineSeries L M γ x * Real.cos ((m : ℝ) * k * x)) =
      r₂ * b₂ * (α 0 * γ m + α m * γ 0 +
        (1 / 2) * ∑ i ∈ Finset.Ico 1 m, α i * γ (m - i) +
        (1 / 2) * ∑ i ∈ Finset.Ico 1 (M + 1 - m), (α i * γ (i + m) + α (i + m) * γ i)) := by
    rw [intervalIntegral.integral_const_mul, ← mul_assoc, mul_comm (2 / L) (r₂ * b₂), mul_assoc,
      huv_m]
  rw [h1a, h1b, h1c, galerkinMode₂_def]
  ring

end Papers.arxiv_2411_00724
