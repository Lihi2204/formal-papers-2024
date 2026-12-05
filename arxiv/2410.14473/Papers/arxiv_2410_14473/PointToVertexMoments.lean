module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cristian Cobeli, Alexandru Zaharescu,
   "Super-regular polytopes in cyclotomic hypercubes", arXiv:2410.14473 (arXiv:2410.14473v1),
   https://arxiv.org/abs/2410.14473. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_14473.NormalizedDistance

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Point-to-Vertex Distance Moments in Cyclotomic Hypercubes

This module computes the first and second moments of the squared normalized cyclotomic distance from
an arbitrary point $\alpha \in \mathbb{Q}(\omega)$ to the vertices $\mathcal{V}(p, N)$ of the
origin-centered cyclotomic hypercube $\mathscr{B}(p, N)$, along with the vertex-coordinate
cancellation identities and the $O(p^{-1})$ bound on the second moment.

## Main declarations

- `Papers.«arxiv-2410.14473».avgSqDistToVertices`,
  `Papers.«arxiv-2410.14473».avgSqDistToVertices_def`: average normalized squared distance
  $A_{p,N}(\alpha, \mathcal{V})$ from $\alpha$ to $\mathcal{V}(p, N)$.
- `Papers.«arxiv-2410.14473».sum_vertexCoords_linear`,
  `Papers.«arxiv-2410.14473».sum_vertexCoords_quadratic`,
  `Papers.«arxiv-2410.14473».sum_vertexCoords_quadratic_sum`,
  `Papers.«arxiv-2410.14473».sum_vertexCoords_cubic`,
  `Papers.«arxiv-2410.14473».sum_vertexCoords_quartic`: polynomial cancellation sums over vertex
  coordinates $\{-N, N\}^{p-1}$.
- `Papers.«arxiv-2410.14473».avgSqDistToVertices_eq`: exact formula for
  $A_{p,N}(\alpha, \mathcal{V})$.
- `Papers.«arxiv-2410.14473».secondMomentToVertices`,
  `Papers.«arxiv-2410.14473».secondMomentToVertices_def`,
  `Papers.«arxiv-2410.14473».secondMomentToVertices_nonneg`,
  `Papers.«arxiv-2410.14473».secondMomentToVertices_eq_fourth_sub_sq`: second moment
  $M_{p,N}(\alpha, \mathcal{V})$ about the mean and its variance expansion.
- `Papers.«arxiv-2410.14473».secondMomentToVertices_eq`,
  `Papers.«arxiv-2410.14473».secondMomentToVertices_eq_boxDiameter`: exact closed-form formulas for
  $M_{p,N}(\alpha, \mathcal{V})$.
- `Papers.«arxiv-2410.14473».secondMomentToVertices_le_of_euclideanNorm_sq_le`,
  `Papers.«arxiv-2410.14473».secondMomentToVertices_le`: uniform bound
  $0 \le M_{p,N}(\alpha, \mathcal{V}) \le 3 / p$ for odd primes $p$ whenever
  $\|\boldsymbol{\alpha}\|_E^2 \le N^2 p$ (and in particular for $\alpha \in \mathscr{B}(p, N)$).

## Source correspondence

Formalizes Section 3 (`\label{SectionAMalphaV}`, `LemmaAverage`, `\label{eqAverageLA}`,
`\label{eqRemark1}`, `\label{eqRemark2}`, `\label{eqRemark22}`, `\label{eqRemark3}`,
`\label{eqRemark4}`, `Lemma2Moment`, `\label{eqAverageL2M}`, and `\label{eqMbound}`) of
`arXiv:2410.14473v1`.
-/

public section

namespace Papers.arxiv_2410_14473

open scoped BigOperators

/-! ### Average normalized squared distance to vertices -/

/-- The average normalized squared distance $A_{p,N}(\alpha, \mathcal{V})$ from
$\alpha \in \mathbb{Q}(\omega)$ to the vertices $\mathcal{V}(p, N)$ of $\mathscr{B}(p, N)$. -/
noncomputable def avgSqDistToVertices {p : ℕ} (hp : p.Prime) (N : ℕ)
    (α : cyclotomicSubfield p) : ℝ :=
  (((cyclotomicVertices p N).card : ℝ)⁻¹) *
    ∑ x ∈ cyclotomicVertices p N, (normalizedDist hp N α x) ^ 2

/-- Unfolding identity for `avgSqDistToVertices`. -/
theorem avgSqDistToVertices_def {p : ℕ} (hp : p.Prime) (N : ℕ)
    (α : cyclotomicSubfield p) :
    avgSqDistToVertices hp N α =
      (((cyclotomicVertices p N).card : ℝ)⁻¹) *
        ∑ x ∈ cyclotomicVertices p N, (normalizedDist hp N α x) ^ 2 := by rfl

/-! ### Coordinate cancellation sums over hypercube vertices -/

private lemma mem_vertexCoords_iff {p N : ℕ} {x : Fin (p - 1) → ℤ} :
    x ∈ vertexCoords p N ↔ ∀ j, x j = -(N : ℤ) ∨ x j = (N : ℤ) := by
  rw [vertexCoords_def, Fintype.mem_piFinset]
  simp only [Finset.mem_insert, Finset.mem_singleton]

private lemma update_neg_mem_vertexCoords {p N : ℕ} {x : Fin (p - 1) → ℤ}
    (hx : x ∈ vertexCoords p N) (j : Fin (p - 1)) :
    Function.update x j (-x j) ∈ vertexCoords p N := by
  rw [mem_vertexCoords_iff] at hx ⊢
  intro i
  by_cases hi : i = j
  · subst hi
    simp only [Function.update_self]
    rcases hx i with h | h <;> rw [h] <;> simp
  · simp only [Function.update_of_ne hi]
    exact hx i

private lemma vertexCoords_sq {p N : ℕ} {x : Fin (p - 1) → ℤ}
    (hx : x ∈ vertexCoords p N) (j : Fin (p - 1)) :
    (x j : ℝ) ^ 2 = (N : ℝ) ^ 2 := by
  rcases mem_vertexCoords_iff.mp hx j with h | h <;> rw [h] <;> push_cast <;> ring

private lemma sum_vertexCoords_eq_zero_of_update_neg {p N : ℕ} (j : Fin (p - 1))
    (f : (Fin (p - 1) → ℤ) → ℝ)
    (hf : ∀ x ∈ vertexCoords p N, f (Function.update x j (-x j)) = -f x) :
    ∑ x ∈ vertexCoords p N, f x = 0 := by
  refine Finset.sum_involution (fun x _ ↦ Function.update x j (-x j))
    (fun x hx ↦ by rw [hf x hx, add_neg_cancel])
    (fun x hx hfx hEq ↦ hfx (by
      have h := congr_arg f hEq
      rw [hf x hx] at h
      linarith))
    (fun x hx ↦ update_neg_mem_vertexCoords hx j)
    (fun x _ ↦ by
      ext i
      by_cases hi : i = j
      · subst hi; simp
      · simp [hi])

private lemma sum_vertexCoords_single (p N : ℕ) (j : Fin (p - 1)) :
    ∑ x ∈ vertexCoords p N, (x j : ℝ) = 0 :=
  sum_vertexCoords_eq_zero_of_update_neg j _ fun x _ ↦ by simp

private lemma sum_vertexCoords_mul2 (p N : ℕ) (j k : Fin (p - 1)) :
    ∑ x ∈ vertexCoords p N, (x j : ℝ) * (x k : ℝ) =
      if j = k then ((vertexCoords p N).card : ℝ) * (N : ℝ) ^ 2 else 0 := by
  split_ifs with hjk
  · subst hjk
    calc ∑ x ∈ vertexCoords p N, (x j : ℝ) * (x j : ℝ)
        = ∑ x ∈ vertexCoords p N, (N : ℝ) ^ 2 :=
          Finset.sum_congr rfl fun x hx ↦ by rw [← sq, vertexCoords_sq hx j]
      _ = ((vertexCoords p N).card : ℝ) * (N : ℝ) ^ 2 := by
          rw [Finset.sum_const, nsmul_eq_mul]
  · exact sum_vertexCoords_eq_zero_of_update_neg j _ fun x _ ↦ by
      simp [Function.update_of_ne (Ne.symm hjk)]

private lemma sum_vertexCoords_mul3 (p N : ℕ) (j m n : Fin (p - 1)) :
    ∑ x ∈ vertexCoords p N, (x j : ℝ) * (x m : ℝ) * (x n : ℝ) = 0 := by
  by_cases hjm : j = m
  · subst hjm
    by_cases hjn : j = n
    · subst hjn
      exact sum_vertexCoords_eq_zero_of_update_neg j _ fun x _ ↦ by simp
    · exact sum_vertexCoords_eq_zero_of_update_neg n _ fun x _ ↦ by simp [hjn]
  · by_cases hjn : j = n
    · subst hjn
      exact sum_vertexCoords_eq_zero_of_update_neg m _ fun x _ ↦ by simp [hjm]
    · exact sum_vertexCoords_eq_zero_of_update_neg j _ fun x _ ↦ by
        simp [Ne.symm hjm, Ne.symm hjn]

private lemma sum_vertexCoords_bilinear (p N : ℕ) (a b : Fin (p - 1) → ℝ) :
    ∑ x ∈ vertexCoords p N, (∑ j, a j * (x j : ℝ)) * (∑ k, b k * (x k : ℝ)) =
      ((vertexCoords p N).card : ℝ) * (N : ℝ) ^ 2 * ∑ j, a j * b j := by
  have hexp : ∀ x : Fin (p - 1) → ℤ,
      (∑ j, a j * (x j : ℝ)) * (∑ k, b k * (x k : ℝ)) =
        ∑ j, ∑ k, a j * b k * ((x j : ℝ) * (x k : ℝ)) := fun x ↦ by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  simp_rw [hexp]
  rw [Finset.sum_comm]
  calc ∑ j : Fin (p - 1), ∑ x ∈ vertexCoords p N, ∑ k : Fin (p - 1),
          a j * b k * ((x j : ℝ) * (x k : ℝ))
      = ∑ j : Fin (p - 1), ∑ k : Fin (p - 1),
          a j * b k * ∑ x ∈ vertexCoords p N, (x j : ℝ) * (x k : ℝ) := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun k _ ↦ (Finset.mul_sum _ _ _).symm
    _ = ∑ j : Fin (p - 1), ∑ k : Fin (p - 1),
          if j = k then a j * b k * (((vertexCoords p N).card : ℝ) * (N : ℝ) ^ 2) else 0 := by
        refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
        rw [sum_vertexCoords_mul2]; split_ifs <;> ring
    _ = ∑ j : Fin (p - 1), a j * b j * (((vertexCoords p N).card : ℝ) * (N : ℝ) ^ 2) :=
        Finset.sum_congr rfl fun j _ ↦ by simp [Finset.sum_ite_eq]
    _ = ((vertexCoords p N).card : ℝ) * (N : ℝ) ^ 2 * ∑ j, a j * b j := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ ↦ by ring

private lemma sum_vertexCoords_weighted_cubic (p N : ℕ) (a : Fin (p - 1) → ℝ) :
    ∑ x ∈ vertexCoords p N, (∑ j, a j * (x j : ℝ)) * (∑ m, (x m : ℝ)) ^ 2 = 0 := by
  have hexp : ∀ x : Fin (p - 1) → ℤ,
      (∑ j, a j * (x j : ℝ)) * (∑ m, (x m : ℝ)) ^ 2 =
        ∑ j, ∑ m, ∑ n, a j * ((x j : ℝ) * (x m : ℝ) * (x n : ℝ)) := fun x ↦ by
    calc (∑ j, a j * (x j : ℝ)) * (∑ m, (x m : ℝ)) ^ 2
        = (∑ j, a j * (x j : ℝ)) * (∑ m, (x m : ℝ)) * (∑ n, (x n : ℝ)) := by
          rw [sq, ← mul_assoc]
      _ = (∑ j, ∑ m, (a j * (x j : ℝ)) * (x m : ℝ)) * (∑ n, (x n : ℝ)) := by
          refine congr_arg (· * ∑ n, (x n : ℝ)) ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Finset.mul_sum]
      _ = ∑ j, ∑ m, ∑ n, a j * ((x j : ℝ) * (x m : ℝ) * (x n : ℝ)) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun m _ ↦ ?_
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun n _ ↦ by ring
  simp_rw [hexp]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun m _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun n _ ↦ ?_
  rw [← Finset.mul_sum, sum_vertexCoords_mul3, mul_zero]

private lemma sum_vertexCoords_mul4_offdiag (p N : ℕ) {j k m n : Fin (p - 1)}
    (hjk : j ≠ k) (hmn : m ≠ n) :
    ∑ x ∈ vertexCoords p N, (x j : ℝ) * (x k : ℝ) * (x m : ℝ) * (x n : ℝ) =
      if (m = j ∧ n = k) ∨ (m = k ∧ n = j) then ((vertexCoords p N).card : ℝ) * (N : ℝ) ^ 4
      else 0 := by
  split_ifs with h
  · rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · calc ∑ x ∈ vertexCoords p N, (x m : ℝ) * (x n : ℝ) * (x m : ℝ) * (x n : ℝ)
          = ∑ x ∈ vertexCoords p N, (N : ℝ) ^ 4 := by
            refine Finset.sum_congr rfl fun x hx ↦ ?_
            have hm := vertexCoords_sq hx m
            have hn := vertexCoords_sq hx n
            calc (x m : ℝ) * (x n : ℝ) * (x m : ℝ) * (x n : ℝ)
                = (x m : ℝ) ^ 2 * (x n : ℝ) ^ 2 := by ring
              _ = (N : ℝ) ^ 4 := by rw [hm, hn]; ring
        _ = ((vertexCoords p N).card : ℝ) * (N : ℝ) ^ 4 := by
            rw [Finset.sum_const, nsmul_eq_mul]
    · calc ∑ x ∈ vertexCoords p N, (x n : ℝ) * (x m : ℝ) * (x m : ℝ) * (x n : ℝ)
          = ∑ x ∈ vertexCoords p N, (N : ℝ) ^ 4 := by
            refine Finset.sum_congr rfl fun x hx ↦ ?_
            have hm := vertexCoords_sq hx m
            have hn := vertexCoords_sq hx n
            calc (x n : ℝ) * (x m : ℝ) * (x m : ℝ) * (x n : ℝ)
                = (x m : ℝ) ^ 2 * (x n : ℝ) ^ 2 := by ring
              _ = (N : ℝ) ^ 4 := by rw [hm, hn]; ring
        _ = ((vertexCoords p N).card : ℝ) * (N : ℝ) ^ 4 := by
            rw [Finset.sum_const, nsmul_eq_mul]
  · push Not at h
    by_cases hmj : m = j
    · have hnk : n ≠ k := h.1 hmj
      have hnj : n ≠ j := hmj ▸ hmn.symm
      exact sum_vertexCoords_eq_zero_of_update_neg n _ fun x _ ↦ by
        simp [hnj.symm, hnk.symm, hmn]
    · by_cases hmk : m = k
      · have hnj : n ≠ j := h.2 hmk
        have hnk : n ≠ k := hmk ▸ hmn.symm
        exact sum_vertexCoords_eq_zero_of_update_neg n _ fun x _ ↦ by
          simp [hnj.symm, hnk.symm, hmn]
      · exact sum_vertexCoords_eq_zero_of_update_neg m _ fun x _ ↦ by
          simp [Ne.symm hmj, Ne.symm hmk, hmn.symm]

private lemma sum_vertexCoords_offdiag_sq {p : ℕ} (hp : p.Prime) (N : ℕ) :
    ∑ x ∈ vertexCoords p N,
        (∑ j : Fin (p - 1), ∑ k ∈ Finset.univ.erase j, (x j : ℝ) * (x k : ℝ)) ^ 2 =
      ((vertexCoords p N).card : ℝ) * (N : ℝ) ^ 4 * 2 * ((p : ℝ) - 1) * ((p : ℝ) - 2) := by
  have hexp : ∀ x : Fin (p - 1) → ℤ,
      (∑ j : Fin (p - 1), ∑ k ∈ Finset.univ.erase j, (x j : ℝ) * (x k : ℝ)) ^ 2 =
        ∑ j : Fin (p - 1), ∑ k ∈ Finset.univ.erase j,
          ∑ m : Fin (p - 1), ∑ n ∈ Finset.univ.erase m,
            (x j : ℝ) * (x k : ℝ) * (x m : ℝ) * (x n : ℝ) := fun x ↦ by
    rw [sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun n _ ↦ by ring
  simp_rw [hexp]
  rw [Finset.sum_comm]
  have hswap : ∀ j : Fin (p - 1),
      (∑ x ∈ vertexCoords p N, ∑ k ∈ Finset.univ.erase j,
          ∑ m : Fin (p - 1), ∑ n ∈ Finset.univ.erase m,
            (x j : ℝ) * (x k : ℝ) * (x m : ℝ) * (x n : ℝ)) =
        ∑ k ∈ Finset.univ.erase j, ∑ m : Fin (p - 1), ∑ n ∈ Finset.univ.erase m,
          ∑ x ∈ vertexCoords p N, (x j : ℝ) * (x k : ℝ) * (x m : ℝ) * (x n : ℝ) := fun j ↦ by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    exact Finset.sum_comm
  simp_rw [hswap]
  have hinner : ∀ j : Fin (p - 1), ∀ k ∈ Finset.univ.erase j,
      ∑ m : Fin (p - 1), ∑ n ∈ Finset.univ.erase m,
        (∑ x ∈ vertexCoords p N, (x j : ℝ) * (x k : ℝ) * (x m : ℝ) * (x n : ℝ)) =
      2 * (((vertexCoords p N).card : ℝ) * (N : ℝ) ^ 4) := fun j k hk ↦ by
    have hjk : j ≠ k := (Finset.mem_erase.mp hk).1.symm
    have hsplit : ∀ m : Fin (p - 1), ∀ n ∈ Finset.univ.erase m,
        ∑ x ∈ vertexCoords p N, (x j : ℝ) * (x k : ℝ) * (x m : ℝ) * (x n : ℝ) =
        (if m = j then if n = k then ((vertexCoords p N).card : ℝ) * (N : ℝ) ^ 4 else 0 else 0) +
        (if m = k then if n = j then ((vertexCoords p N).card : ℝ) * (N : ℝ) ^ 4 else 0
          else 0) := fun m n hn ↦ by
      have hmn : m ≠ n := (Finset.mem_erase.mp hn).1.symm
      rw [sum_vertexCoords_mul4_offdiag p N hjk hmn]
      by_cases h1 : m = j
      · subst h1
        by_cases h2 : n = k <;> simp [h2, hjk]
      · by_cases h3 : m = k
        · subst h3
          by_cases h4 : n = j <;> simp [h4, hjk.symm]
        · simp [h1, h3]
    calc ∑ m : Fin (p - 1), ∑ n ∈ Finset.univ.erase m,
            ∑ x ∈ vertexCoords p N, (x j : ℝ) * (x k : ℝ) * (x m : ℝ) * (x n : ℝ)
        = ∑ m : Fin (p - 1), ∑ n ∈ Finset.univ.erase m,
            ((if m = j then if n = k then ((vertexCoords p N).card : ℝ) * (N : ℝ) ^ 4 else 0
              else 0) +
              (if m = k then if n = j then ((vertexCoords p N).card : ℝ) * (N : ℝ) ^ 4 else 0
              else 0)) :=
          Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun n hn ↦ hsplit m n hn
      _ = (∑ m : Fin (p - 1), if m = j then
              ∑ n ∈ Finset.univ.erase m,
                (if n = k then ((vertexCoords p N).card : ℝ) * (N : ℝ) ^ 4 else 0) else 0) +
            (∑ m : Fin (p - 1), if m = k then
              ∑ n ∈ Finset.univ.erase m,
                (if n = j then ((vertexCoords p N).card : ℝ) * (N : ℝ) ^ 4 else 0) else 0) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun m _ ↦ ?_
          rw [Finset.sum_add_distrib]
          congr 1 <;> by_cases hm : m = j <;> by_cases hm' : m = k <;> simp [hm, hm']
      _ = ((vertexCoords p N).card : ℝ) * (N : ℝ) ^ 4 +
            ((vertexCoords p N).card : ℝ) * (N : ℝ) ^ 4 := by
          simp [hjk, hjk.symm]
      _ = 2 * (((vertexCoords p N).card : ℝ) * (N : ℝ) ^ 4) := by ring
  calc ∑ j : Fin (p - 1), ∑ k ∈ Finset.univ.erase j,
          ∑ m : Fin (p - 1), ∑ n ∈ Finset.univ.erase m,
            ∑ x ∈ vertexCoords p N, (x j : ℝ) * (x k : ℝ) * (x m : ℝ) * (x n : ℝ)
      = ∑ j : Fin (p - 1), ∑ k ∈ Finset.univ.erase j,
          2 * (((vertexCoords p N).card : ℝ) * (N : ℝ) ^ 4) :=
        Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k hk ↦ hinner j k hk
    _ = ((p - 1 : ℕ) : ℝ) * ((p - 2 : ℕ) : ℝ) *
          (2 * (((vertexCoords p N).card : ℝ) * (N : ℝ) ^ 4)) := by
        have hcard_er : ∀ j : Fin (p - 1),
            ((Finset.univ : Finset (Fin (p - 1))).erase j).card = p - 2 := fun j ↦ by
          rw [Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ, Fintype.card_fin]
          omega
        simp only [Finset.sum_const, hcard_er, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin]
        ring
    _ = ((vertexCoords p N).card : ℝ) * (N : ℝ) ^ 4 * 2 * ((p : ℝ) - 1) * ((p : ℝ) - 2) := by
        have hp2 : 2 ≤ p := hp.two_le
        rw [Nat.cast_sub hp.pos, Nat.cast_sub hp2]
        push_cast; ring

/-- Linear coordinate cancellation over hypercube vertices:
$\sum_{x \in \mathcal{V}} \sum_{j=1}^{p-1} a_j x_j = 0$. -/
theorem sum_vertexCoords_linear (p N : ℕ) (a : Fin (p - 1) → ℝ) :
    ∑ x ∈ vertexCoords p N, ∑ j, a j * (x j : ℝ) = 0 := by
  rw [Finset.sum_comm]
  exact Finset.sum_eq_zero fun j _ ↦ by
    rw [← Finset.mul_sum, sum_vertexCoords_single, mul_zero]

/-- Quadratic coordinate cancellation over hypercube vertices:
$\sum_{x \in \mathcal{V}} \sum_{j,k} a_j a_k x_j x_k =
\#\mathcal{V} \cdot N^2 \sum_{j=1}^{p-1} a_j^2$. -/
theorem sum_vertexCoords_quadratic (p N : ℕ) (a : Fin (p - 1) → ℝ) :
    ∑ x ∈ vertexCoords p N, ∑ j, ∑ k, a j * a k * (x j : ℝ) * (x k : ℝ) =
      ((vertexCoords p N).card : ℝ) * (N : ℝ) ^ 2 * ∑ j, (a j) ^ 2 := by
  have h := sum_vertexCoords_bilinear p N a a
  have hcongr : ∀ x : Fin (p - 1) → ℤ,
      (∑ j, ∑ k, a j * a k * (x j : ℝ) * (x k : ℝ)) =
        (∑ j, a j * (x j : ℝ)) * (∑ k, a k * (x k : ℝ)) := fun x ↦ by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  simp_rw [hcongr, h, sq]

/-- Double quadratic coordinate cancellation over hypercube vertices:
$\sum_{x \in \mathcal{V}} \sum_{j,k,m,n} a_j a_k x_m x_n =
\#\mathcal{V} \cdot N^2 (p - 1) \left(\sum_{j=1}^{p-1} a_j\right)^2$. -/
theorem sum_vertexCoords_quadratic_sum (p N : ℕ) (a : Fin (p - 1) → ℝ) :
    ∑ x ∈ vertexCoords p N, ∑ j, ∑ k, ∑ m, ∑ n, a j * a k * (x m : ℝ) * (x n : ℝ) =
      ((vertexCoords p N).card : ℝ) * (N : ℝ) ^ 2 * ((p : ℝ) - 1) * (∑ j, a j) ^ 2 := by
  have hpull : ∀ x : Fin (p - 1) → ℤ,
      ∑ j, ∑ k, ∑ m, ∑ n, a j * a k * (x m : ℝ) * (x n : ℝ) =
        (∑ j, a j) ^ 2 * ((∑ m, (1 : ℝ) * (x m : ℝ)) * (∑ n, (1 : ℝ) * (x n : ℝ))) := fun x ↦ by
    calc ∑ j, ∑ k, ∑ m, ∑ n, a j * a k * (x m : ℝ) * (x n : ℝ)
        = ∑ j, ∑ k, (a j * a k) * ∑ m, ∑ n, (x m : ℝ) * (x n : ℝ) := by
          refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun m _ ↦ ?_
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun n _ ↦ by ring
      _ = (∑ j, a j) ^ 2 * ∑ m, ∑ n, (x m : ℝ) * (x n : ℝ) := by
          rw [sq]
          conv_rhs => lhs; rw [Finset.sum_mul]
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          conv_rhs => lhs; rw [Finset.mul_sum]
          rw [Finset.sum_mul]
      _ = (∑ j, a j) ^ 2 * ((∑ m, (1 : ℝ) * (x m : ℝ)) * (∑ n, (1 : ℝ) * (x n : ℝ))) := by
          congr 1
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun m _ ↦ ?_
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun n _ ↦ by ring
  simp_rw [hpull]
  rw [← Finset.mul_sum, sum_vertexCoords_bilinear]
  simp only [mul_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  by_cases hp0 : p = 0
  · subst hp0; simp
  · rw [Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr hp0), Nat.cast_one]; ring

/-- Cubic coordinate cancellation over hypercube vertices:
$\sum_{x \in \mathcal{V}} \sum_{j,m,n} x_j x_m x_n = 0$. -/
theorem sum_vertexCoords_cubic (p N : ℕ) :
    ∑ x ∈ vertexCoords p N, ∑ j, ∑ m, ∑ n, (x j : ℝ) * (x m : ℝ) * (x n : ℝ) = 0 := by
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun m _ ↦ ?_
  rw [Finset.sum_comm]
  exact Finset.sum_eq_zero fun n _ ↦ sum_vertexCoords_mul3 p N j m n

/-- Quartic coordinate sum over hypercube vertices:
$\sum_{x \in \mathcal{V}} \left(\sum_{j=1}^{p-1} x_j\right)^4 =
\#\mathcal{V} \cdot N^4 (p - 1)(3p - 5)$. -/
theorem sum_vertexCoords_quartic {p : ℕ} (hp : p.Prime) (N : ℕ) :
    ∑ x ∈ vertexCoords p N, (∑ j, (x j : ℝ)) ^ 4 =
      ((vertexCoords p N).card : ℝ) * (N : ℝ) ^ 4 * ((p : ℝ) - 1) * (3 * (p : ℝ) - 5) := by
  let S : (Fin (p - 1) → ℤ) → ℝ := fun x ↦
    ∑ j : Fin (p - 1), ∑ k ∈ Finset.univ.erase j, (x j : ℝ) * (x k : ℝ)
  have hsq : ∀ x ∈ vertexCoords p N,
      (∑ j : Fin (p - 1), (x j : ℝ)) ^ 2 = ((p : ℝ) - 1) * (N : ℝ) ^ 2 + S x := fun x hx ↦ by
    calc (∑ j : Fin (p - 1), (x j : ℝ)) ^ 2
        = ∑ j : Fin (p - 1), ∑ k : Fin (p - 1), (x j : ℝ) * (x k : ℝ) := by
          rw [sq, Finset.sum_mul]
          exact Finset.sum_congr rfl fun j _ ↦ Finset.mul_sum _ _ _
      _ = ∑ j : Fin (p - 1),
            ((x j : ℝ) ^ 2 + ∑ k ∈ Finset.univ.erase j, (x j : ℝ) * (x k : ℝ)) := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j), sq]
      _ = (∑ _j : Fin (p - 1), (N : ℝ) ^ 2) + S x := by
          rw [Finset.sum_add_distrib]
          congr 1
          exact Finset.sum_congr rfl fun j _ ↦ vertexCoords_sq hx j
      _ = ((p : ℝ) - 1) * (N : ℝ) ^ 2 + S x := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            Nat.cast_sub hp.pos, Nat.cast_one]
  have h4 : ∀ x ∈ vertexCoords p N,
      (∑ j : Fin (p - 1), (x j : ℝ)) ^ 4 = (((p : ℝ) - 1) * (N : ℝ) ^ 2) ^ 2 +
        2 * ((p : ℝ) - 1) * (N : ℝ) ^ 2 * S x + (S x) ^ 2 := fun x hx ↦ by
    rw [show (∑ j : Fin (p - 1), (x j : ℝ)) ^ 4 = ((∑ j : Fin (p - 1), (x j : ℝ)) ^ 2) ^ 2
      by ring, hsq x hx]
    ring
  have hS1 : ∑ x ∈ vertexCoords p N, S x = 0 := by
    simp only [S]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    have hkj : j ≠ k := (Finset.mem_erase.mp hk).1.symm
    simp [sum_vertexCoords_mul2, hkj]
  have hS2 : ∑ x ∈ vertexCoords p N, (S x) ^ 2 =
      ((vertexCoords p N).card : ℝ) * (N : ℝ) ^ 4 * 2 * ((p : ℝ) - 1) * ((p : ℝ) - 2) :=
    sum_vertexCoords_offdiag_sq hp N
  calc ∑ x ∈ vertexCoords p N, (∑ j, (x j : ℝ)) ^ 4
      = ∑ x ∈ vertexCoords p N, ((((p : ℝ) - 1) * (N : ℝ) ^ 2) ^ 2 +
          2 * ((p : ℝ) - 1) * (N : ℝ) ^ 2 * S x + (S x) ^ 2) :=
        Finset.sum_congr rfl fun x hx ↦ h4 x hx
    _ = ((vertexCoords p N).card : ℝ) * (((p : ℝ) - 1) * (N : ℝ) ^ 2) ^ 2 +
          2 * ((p : ℝ) - 1) * (N : ℝ) ^ 2 * (∑ x ∈ vertexCoords p N, S x) +
          ∑ x ∈ vertexCoords p N, (S x) ^ 2 := by
        simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
    _ = ((vertexCoords p N).card : ℝ) * (N : ℝ) ^ 4 * ((p : ℝ) - 1) * (3 * (p : ℝ) - 5) := by
        rw [hS1, hS2]
        ring

/-! ### Exact formula for the first moment `avgSqDistToVertices` -/

private lemma denom_sq_eq {p : ℕ} (hp : p.Prime) (N : ℕ) :
    (2 * (N : ℝ) * (p : ℝ) * Real.sqrt ((p : ℝ) - 1)) ^ 2 =
      4 * (N : ℝ) ^ 2 * (p : ℝ) ^ 2 * ((p : ℝ) - 1) := by
  have hp1 : (0 : ℝ) ≤ (p : ℝ) - 1 := by
    have : (1 : ℝ) ≤ p := by exact_mod_cast hp.pos
    linarith
  rw [mul_pow, Real.sq_sqrt hp1]
  ring

private lemma denom_sq_pos {p : ℕ} (hp : p.Prime) {N : ℕ} (hN : 1 ≤ N) :
    0 < 4 * (N : ℝ) ^ 2 * (p : ℝ) ^ 2 * ((p : ℝ) - 1) := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hN
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hp1 : (0 : ℝ) < (p : ℝ) - 1 := by
    have : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
    linarith
  positivity

private lemma normalizedDist_sq_vertex_mul_denom {p : ℕ} (hp : p.Prime) {N : ℕ} (hN : 1 ≤ N)
    (α : cyclotomicSubfield p) {x : Fin (p - 1) → ℤ} (hx : x ∈ vertexCoords p N) :
    (4 * (N : ℝ) ^ 2 * (p : ℝ) ^ 2 * ((p : ℝ) - 1)) *
        (normalizedDist hp N α (fromIntCoords p x)) ^ 2 =
      (p : ℝ) ^ 2 * ((euclideanNorm hp α) ^ 2 + ((p : ℝ) - 1) * (N : ℝ) ^ 2 -
        2 * ∑ j : Fin (p - 1), (coords hp α j : ℝ) * (x j : ℝ)) -
      ((p : ℝ) + 1) * ((Algebra.trace ℚ (cyclotomicSubfield p) α : ℝ) +
        ∑ j : Fin (p - 1), (x j : ℝ)) ^ 2 := by
  have hden : (4 * (N : ℝ) ^ 2 * (p : ℝ) ^ 2 * ((p : ℝ) - 1)) ≠ 0 :=
    (denom_sq_pos hp hN).ne'
  rw [normalizedDist_sq_eq_coords hp N α (fromIntCoords p x), mul_div_cancel₀ _ hden]
  have hE : (euclideanNorm hp (fromIntCoords p x - α)) ^ 2 =
      (euclideanNorm hp α) ^ 2 + ((p : ℝ) - 1) * (N : ℝ) ^ 2 -
        2 * ∑ j : Fin (p - 1), (coords hp α j : ℝ) * (x j : ℝ) := by
    rw [euclideanNorm_sq]
    have hterm : ∀ j : Fin (p - 1),
        (coords hp (fromIntCoords p x - α) j : ℝ) ^ 2 =
          (coords hp α j : ℝ) ^ 2 - 2 * (coords hp α j : ℝ) * (x j : ℝ) + (N : ℝ) ^ 2 :=
      fun j ↦ by
        rw [coords_sub hp, Pi.sub_apply, coords_fromIntCoords hp]
        push_cast
        have hx2 := vertexCoords_sq hx j
        calc ((x j : ℝ) - (coords hp α j : ℝ)) ^ 2
            = (coords hp α j : ℝ) ^ 2 - 2 * (coords hp α j : ℝ) * (x j : ℝ) + (x j : ℝ) ^ 2 := by
              ring
          _ = (coords hp α j : ℝ) ^ 2 - 2 * (coords hp α j : ℝ) * (x j : ℝ) + (N : ℝ) ^ 2 := by
              rw [hx2]
    calc ∑ j : Fin (p - 1), (coords hp (fromIntCoords p x - α) j : ℝ) ^ 2
        = ∑ j : Fin (p - 1),
            ((coords hp α j : ℝ) ^ 2 - 2 * (coords hp α j : ℝ) * (x j : ℝ) + (N : ℝ) ^ 2) :=
          Finset.sum_congr rfl fun j _ ↦ hterm j
      _ = (∑ j : Fin (p - 1), (coords hp α j : ℝ) ^ 2) -
            2 * (∑ j : Fin (p - 1), (coords hp α j : ℝ) * (x j : ℝ)) +
            ((p : ℝ) - 1) * (N : ℝ) ^ 2 := by
          simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
            Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub hp.pos, Nat.cast_one,
            mul_assoc, ← Finset.mul_sum]
      _ = (euclideanNorm hp α) ^ 2 + ((p : ℝ) - 1) * (N : ℝ) ^ 2 -
            2 * ∑ j : Fin (p - 1), (coords hp α j : ℝ) * (x j : ℝ) := by
          rw [euclideanNorm_sq]; ring
  have htr : (Algebra.trace ℚ (cyclotomicSubfield p) (fromIntCoords p x - α) : ℝ) ^ 2 =
      ((Algebra.trace ℚ (cyclotomicSubfield p) α : ℝ) + ∑ j : Fin (p - 1), (x j : ℝ)) ^ 2 := by
    rw [trace_eq_neg_sum_coords hp (fromIntCoords p x - α), trace_eq_neg_sum_coords hp α]
    have hsum : (∑ j : Fin (p - 1), (coords hp (fromIntCoords p x - α) j : ℝ)) =
        (∑ j : Fin (p - 1), (x j : ℝ)) - ∑ j : Fin (p - 1), (coords hp α j : ℝ) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [coords_sub hp, Pi.sub_apply, coords_fromIntCoords hp]
      push_cast; ring
    push_cast
    rw [hsum]
    ring
  rw [hE, htr]

private lemma avgSqDistToVertices_mul_denom {p : ℕ} (hp : p.Prime) {N : ℕ} (hN : 1 ≤ N)
    (α : cyclotomicSubfield p) :
    (4 * (N : ℝ) ^ 2 * (p : ℝ) ^ 2 * ((p : ℝ) - 1)) * avgSqDistToVertices hp N α =
      (p : ℝ) ^ 2 * (euclideanNorm hp α) ^ 2 -
        ((p : ℝ) + 1) * (Algebra.trace ℚ (cyclotomicSubfield p) α : ℝ) ^ 2 +
        ((p : ℝ) ^ 2 - (p : ℝ) - 1) * ((p : ℝ) - 1) * (N : ℝ) ^ 2 := by
  let D2 : ℝ := 4 * (N : ℝ) ^ 2 * (p : ℝ) ^ 2 * ((p : ℝ) - 1)
  let a : Fin (p - 1) → ℝ := fun j ↦ (coords hp α j : ℝ)
  let t : ℝ := (Algebra.trace ℚ (cyclotomicSubfield p) α : ℝ)
  have hcard_eq : (cyclotomicVertices p N).card = (vertexCoords p N).card := by
    rw [card_cyclotomicVertices hp hN, card_vertexCoords p hN]
  have hcard_ne : ((vertexCoords p N).card : ℝ) ≠ 0 := by
    rw [card_vertexCoords p hN]
    positivity
  have hsum_v : D2 * ∑ x ∈ cyclotomicVertices p N, (normalizedDist hp N α x) ^ 2 =
      ((vertexCoords p N).card : ℝ) * ((p : ℝ) ^ 2 * (euclideanNorm hp α) ^ 2 -
        ((p : ℝ) + 1) * t ^ 2 +
        ((p : ℝ) ^ 2 - (p : ℝ) - 1) * ((p : ℝ) - 1) * (N : ℝ) ^ 2) := by
    rw [sum_cyclotomicVertices hp N, Finset.mul_sum]
    calc ∑ x ∈ vertexCoords p N, D2 * (normalizedDist hp N α (fromIntCoords p x)) ^ 2
        = ∑ x ∈ vertexCoords p N,
            (((p : ℝ) ^ 2 * (euclideanNorm hp α) ^ 2 - ((p : ℝ) + 1) * t ^ 2 +
                (p : ℝ) ^ 2 * ((p : ℝ) - 1) * (N : ℝ) ^ 2) -
              2 * (p : ℝ) ^ 2 * (∑ j, a j * (x j : ℝ)) -
              2 * ((p : ℝ) + 1) * t * (∑ j, (1 : ℝ) * (x j : ℝ)) -
              ((p : ℝ) + 1) * ((∑ j, (1 : ℝ) * (x j : ℝ)) * (∑ k, (1 : ℝ) * (x k : ℝ)))) := by
          refine Finset.sum_congr rfl fun x hx ↦ ?_
          rw [normalizedDist_sq_vertex_mul_denom hp hN α hx]
          simp only [one_mul, a, t]
          ring
      _ = ((vertexCoords p N).card : ℝ) *
            ((p : ℝ) ^ 2 * (euclideanNorm hp α) ^ 2 - ((p : ℝ) + 1) * t ^ 2 +
              (p : ℝ) ^ 2 * ((p : ℝ) - 1) * (N : ℝ) ^ 2) -
            2 * (p : ℝ) ^ 2 * (∑ x ∈ vertexCoords p N, ∑ j, a j * (x j : ℝ)) -
            2 * ((p : ℝ) + 1) * t * (∑ x ∈ vertexCoords p N, ∑ j, (1 : ℝ) * (x j : ℝ)) -
            ((p : ℝ) + 1) * (∑ x ∈ vertexCoords p N,
              (∑ j, (1 : ℝ) * (x j : ℝ)) * (∑ k, (1 : ℝ) * (x k : ℝ))) := by
          simp only [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
      _ = ((vertexCoords p N).card : ℝ) * ((p : ℝ) ^ 2 * (euclideanNorm hp α) ^ 2 -
            ((p : ℝ) + 1) * t ^ 2 +
            ((p : ℝ) ^ 2 - (p : ℝ) - 1) * ((p : ℝ) - 1) * (N : ℝ) ^ 2) := by
          rw [sum_vertexCoords_linear, sum_vertexCoords_linear, sum_vertexCoords_bilinear]
          simp only [mul_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            Nat.cast_sub hp.pos, Nat.cast_one]
          ring
  rw [avgSqDistToVertices_def, hcard_eq]
  calc D2 * ((((vertexCoords p N).card : ℝ)⁻¹) *
          ∑ x ∈ cyclotomicVertices p N, (normalizedDist hp N α x) ^ 2)
      = (((vertexCoords p N).card : ℝ)⁻¹) *
          (D2 * ∑ x ∈ cyclotomicVertices p N, (normalizedDist hp N α x) ^ 2) := by ring
    _ = ((p : ℝ) ^ 2 * (euclideanNorm hp α) ^ 2 - ((p : ℝ) + 1) * t ^ 2 +
          ((p : ℝ) ^ 2 - (p : ℝ) - 1) * ((p : ℝ) - 1) * (N : ℝ) ^ 2) := by
        rw [hsum_v]
        field_simp [hcard_ne]

/-- Exact formula for the average normalized squared distance from $\alpha \in \mathbb{Q}(\omega)$
to the vertices $\mathcal{V}(p, N)$:
$A_{p,N}(\alpha, \mathcal{V}) = \mathfrak{d}_{p,N}(0, \alpha)^2 + \frac{1}{4} - \frac{1}{4p} -
\frac{1}{4p^2}$. -/
theorem avgSqDistToVertices_eq {p : ℕ} (hp : p.Prime) {N : ℕ} (hN : 1 ≤ N)
    (α : cyclotomicSubfield p) :
    avgSqDistToVertices hp N α =
      (normalizedDist hp N 0 α) ^ 2 + 1 / 4 - 1 / (4 * (p : ℝ)) - 1 / (4 * (p : ℝ) ^ 2) := by
  have hden : (4 * (N : ℝ) ^ 2 * (p : ℝ) ^ 2 * ((p : ℝ) - 1)) ≠ 0 :=
    (denom_sq_pos hp hN).ne'
  have hp_ne : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hN_ne : (N : ℝ) ≠ 0 := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hN).ne'
  have hp1_ne : (p : ℝ) - 1 ≠ 0 := by
    have : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
    linarith
  have h0 := normalizedDist_sq_eq_coords hp N 0 α
  rw [sub_zero] at h0
  rw [← mul_right_inj' hden, avgSqDistToVertices_mul_denom hp hN α]
  conv_rhs => rw [mul_sub, mul_sub, mul_add, h0, mul_div_cancel₀ _ hden]
  field_simp [hp_ne, hN_ne, hp1_ne]
  ring

/-! ### Second moment about the mean and its uniform bound -/

/-- The second moment $M_{p,N}(\alpha, \mathcal{V})$ about the mean of the squared normalized
distances from $\alpha \in \mathbb{Q}(\omega)$ to the vertices $\mathcal{V}(p, N)$. -/
noncomputable def secondMomentToVertices {p : ℕ} (hp : p.Prime) (N : ℕ)
    (α : cyclotomicSubfield p) : ℝ :=
  (((cyclotomicVertices p N).card : ℝ)⁻¹) *
    ∑ x ∈ cyclotomicVertices p N,
      ((normalizedDist hp N α x) ^ 2 - avgSqDistToVertices hp N α) ^ 2

/-- Unfolding identity for `secondMomentToVertices`. -/
theorem secondMomentToVertices_def {p : ℕ} (hp : p.Prime) (N : ℕ)
    (α : cyclotomicSubfield p) :
    secondMomentToVertices hp N α =
      (((cyclotomicVertices p N).card : ℝ)⁻¹) *
        ∑ x ∈ cyclotomicVertices p N,
          ((normalizedDist hp N α x) ^ 2 - avgSqDistToVertices hp N α) ^ 2 := by rfl

/-- The second moment about the mean is nonnegative. -/
theorem secondMomentToVertices_nonneg {p : ℕ} (hp : p.Prime) (N : ℕ)
    (α : cyclotomicSubfield p) : 0 ≤ secondMomentToVertices hp N α := by
  rw [secondMomentToVertices_def]
  exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Variance identity for the second moment about the mean:
$M_{p,N}(\alpha, \mathcal{V}) = \frac{1}{\#\mathcal{V}} \sum_{x \in \mathcal{V}}
\mathfrak{d}_{p,N}(\alpha, x)^4 - A_{p,N}(\alpha, \mathcal{V})^2$. -/
theorem secondMomentToVertices_eq_fourth_sub_sq {p : ℕ} (hp : p.Prime) (N : ℕ)
    (α : cyclotomicSubfield p) :
    secondMomentToVertices hp N α =
      (((cyclotomicVertices p N).card : ℝ)⁻¹) *
        (∑ x ∈ cyclotomicVertices p N, (normalizedDist hp N α x) ^ 4) -
        (avgSqDistToVertices hp N α) ^ 2 := by
  set V := cyclotomicVertices p N
  set A := avgSqDistToVertices hp N α
  have hcard : (V.card : ℝ) ≠ 0 := by
    exact_mod_cast (cyclotomicVertices_nonempty p N).card_pos.ne'
  have hsum : ∑ x ∈ V, ((normalizedDist hp N α x) ^ 2 - A) ^ 2 =
      (∑ x ∈ V, (normalizedDist hp N α x) ^ 4) -
        2 * A * (∑ x ∈ V, (normalizedDist hp N α x) ^ 2) + (V.card : ℝ) * A ^ 2 := by
    calc ∑ x ∈ V, ((normalizedDist hp N α x) ^ 2 - A) ^ 2
        = ∑ x ∈ V, ((normalizedDist hp N α x) ^ 4 -
            2 * A * (normalizedDist hp N α x) ^ 2 + A ^ 2) :=
          Finset.sum_congr rfl fun x _ ↦ by ring
      _ = (∑ x ∈ V, (normalizedDist hp N α x) ^ 4) -
            2 * A * (∑ x ∈ V, (normalizedDist hp N α x) ^ 2) + (V.card : ℝ) * A ^ 2 := by
          simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
            Finset.sum_const, nsmul_eq_mul]
  have hA : ∑ x ∈ V, (normalizedDist hp N α x) ^ 2 = (V.card : ℝ) * A := by
    have hdef : A = ((V.card : ℝ)⁻¹) * ∑ x ∈ V, (normalizedDist hp N α x) ^ 2 :=
      avgSqDistToVertices_def hp N α
    rw [hdef]
    field_simp [hcard]
  rw [secondMomentToVertices_def]
  change ((V.card : ℝ)⁻¹) * ∑ x ∈ V, ((normalizedDist hp N α x) ^ 2 - A) ^ 2 =
    ((V.card : ℝ)⁻¹) * (∑ x ∈ V, (normalizedDist hp N α x) ^ 4) - A ^ 2
  rw [hsum, hA]
  field_simp [hcard]
  ring

/-- Exact closed-form formula for the second moment $M_{p,N}(\alpha, \mathcal{V})$ about the mean
of the squared normalized distances from $\alpha \in \mathbb{Q}(\omega)$ to $\mathcal{V}(p, N)$. -/
theorem secondMomentToVertices_eq {p : ℕ} (hp : p.Prime) {N : ℕ} (hN : 1 ≤ N)
    (α : cyclotomicSubfield p) :
    secondMomentToVertices hp N α =
      (2 * (N : ℝ) ^ 2 / (2 * (N : ℝ) * (p : ℝ) * Real.sqrt ((p : ℝ) - 1)) ^ 4) *
        (((N : ℝ) ^ 2 + 2 * (euclideanNorm hp α) ^ 2) * (p : ℝ) ^ 4 -
          ((N : ℝ) ^ 2 + 2 * (Algebra.trace ℚ (cyclotomicSubfield p) α : ℝ) ^ 2) * (p : ℝ) ^ 3 -
          (3 * (N : ℝ) ^ 2 + 2 * (Algebra.trace ℚ (cyclotomicSubfield p) α : ℝ) ^ 2) *
            (p : ℝ) ^ 2 +
          ((N : ℝ) ^ 2 - 2 * (Algebra.trace ℚ (cyclotomicSubfield p) α : ℝ) ^ 2) * (p : ℝ) +
          2 * ((N : ℝ) ^ 2 - (Algebra.trace ℚ (cyclotomicSubfield p) α : ℝ) ^ 2)) := by
  let D2 : ℝ := 4 * (N : ℝ) ^ 2 * (p : ℝ) ^ 2 * ((p : ℝ) - 1)
  let a : Fin (p - 1) → ℝ := fun j ↦ (coords hp α j : ℝ)
  let t : ℝ := (Algebra.trace ℚ (cyclotomicSubfield p) α : ℝ)
  let L : (Fin (p - 1) → ℤ) → ℝ := fun x ↦ ∑ j : Fin (p - 1), a j * (x j : ℝ)
  let T : (Fin (p - 1) → ℤ) → ℝ := fun x ↦ ∑ j : Fin (p - 1), (x j : ℝ)
  let V : (Fin (p - 1) → ℤ) → ℝ := fun x ↦ -2 * (p : ℝ) ^ 2 * L x - 2 * ((p : ℝ) + 1) * t * T x
  let U : (Fin (p - 1) → ℤ) → ℝ := fun x ↦ (T x) ^ 2 - ((p : ℝ) - 1) * (N : ℝ) ^ 2
  have hD2_ne : D2 ≠ 0 := (denom_sq_pos hp hN).ne'
  have hD4 : (2 * (N : ℝ) * (p : ℝ) * Real.sqrt ((p : ℝ) - 1)) ^ 4 = D2 ^ 2 := by
    calc (2 * (N : ℝ) * (p : ℝ) * Real.sqrt ((p : ℝ) - 1)) ^ 4
        = ((2 * (N : ℝ) * (p : ℝ) * Real.sqrt ((p : ℝ) - 1)) ^ 2) ^ 2 := by ring
      _ = D2 ^ 2 := by rw [denom_sq_eq hp N]
  have hcard_eq : (cyclotomicVertices p N).card = (vertexCoords p N).card := by
    rw [card_cyclotomicVertices hp hN, card_vertexCoords p hN]
  have hcard_ne : ((vertexCoords p N).card : ℝ) ≠ 0 := by
    rw [card_vertexCoords p hN]
    positivity
  have hdiff : ∀ x ∈ vertexCoords p N,
      D2 * ((normalizedDist hp N α (fromIntCoords p x)) ^ 2 - avgSqDistToVertices hp N α) =
        V x - ((p : ℝ) + 1) * U x := fun x hx ↦ by
    rw [mul_sub, normalizedDist_sq_vertex_mul_denom hp hN α hx,
      avgSqDistToVertices_mul_denom hp hN α]
    simp only [V, U, L, T, a, t]
    ring
  have hsum_a : ∑ j : Fin (p - 1), a j = -t := by
    rw [show t = (Algebra.trace ℚ (cyclotomicSubfield p) α : ℝ) from rfl,
      trace_eq_neg_sum_coords hp α]
    push_cast; ring
  have hsum_a2 : ∑ j : Fin (p - 1), a j ^ 2 = (euclideanNorm hp α) ^ 2 := by
    rw [euclideanNorm_sq]
  have hL2 : ∑ x ∈ vertexCoords p N, (L x) ^ 2 =
      ((vertexCoords p N).card : ℝ) * (N : ℝ) ^ 2 * (euclideanNorm hp α) ^ 2 := by
    simp only [L, sq]
    rw [sum_vertexCoords_bilinear]
    simp only [← sq, hsum_a2]
  have hLT : ∑ x ∈ vertexCoords p N, L x * T x =
      ((vertexCoords p N).card : ℝ) * (N : ℝ) ^ 2 * (-t) := by
    have hT : ∀ x, T x = ∑ k : Fin (p - 1), (1 : ℝ) * (x k : ℝ) := fun x ↦ by
      simp [T]
    simp_rw [L, hT]
    rw [sum_vertexCoords_bilinear]
    simp only [mul_one, hsum_a]
  have hT2 : ∑ x ∈ vertexCoords p N, (T x) ^ 2 =
      ((vertexCoords p N).card : ℝ) * (N : ℝ) ^ 2 * ((p : ℝ) - 1) := by
    have hT : ∀ x, T x = ∑ k : Fin (p - 1), (1 : ℝ) * (x k : ℝ) := fun x ↦ by
      simp [T]
    simp_rw [sq, hT]
    rw [sum_vertexCoords_bilinear]
    simp only [mul_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Nat.cast_sub hp.pos, Nat.cast_one]
    ring
  have hV2 : ∑ x ∈ vertexCoords p N, (V x) ^ 2 =
      ((vertexCoords p N).card : ℝ) * (4 * (N : ℝ) ^ 2 * (p : ℝ) ^ 4 * (euclideanNorm hp α) ^ 2 -
        4 * (N : ℝ) ^ 2 * ((p : ℝ) + 1) * ((p : ℝ) ^ 2 + 1) * t ^ 2) := by
    have hVexp : ∀ x, (V x) ^ 2 =
        4 * (p : ℝ) ^ 4 * (L x) ^ 2 + 8 * (p : ℝ) ^ 2 * ((p : ℝ) + 1) * t * (L x * T x) +
          4 * ((p : ℝ) + 1) ^ 2 * t ^ 2 * (T x) ^ 2 := fun x ↦ by
      simp only [V]; ring
    simp_rw [hVexp]
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, hL2, hLT, hT2]
    ring
  have hU2 : ∑ x ∈ vertexCoords p N, (U x) ^ 2 =
      ((vertexCoords p N).card : ℝ) *
        (2 * (N : ℝ) ^ 4 * ((p : ℝ) - 1) * ((p : ℝ) - 2)) := by
    have hUexp : ∀ x, (U x) ^ 2 =
        (T x) ^ 4 - 2 * ((p : ℝ) - 1) * (N : ℝ) ^ 2 * (T x) ^ 2 +
          (((p : ℝ) - 1) * (N : ℝ) ^ 2) ^ 2 := fun x ↦ by
      simp only [U]; ring
    simp_rw [hUexp]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_const, nsmul_eq_mul]
    rw [show ∑ x ∈ vertexCoords p N, (T x) ^ 4 =
        ((vertexCoords p N).card : ℝ) * (N : ℝ) ^ 4 * ((p : ℝ) - 1) * (3 * (p : ℝ) - 5) from
      sum_vertexCoords_quartic hp N, hT2]
    ring
  have hVU : ∑ x ∈ vertexCoords p N, V x * U x = 0 := by
    have hVUexp : ∀ x, V x * U x =
        -2 * (p : ℝ) ^ 2 * (L x * (T x) ^ 2) +
          2 * (p : ℝ) ^ 2 * ((p : ℝ) - 1) * (N : ℝ) ^ 2 * L x -
          2 * ((p : ℝ) + 1) * t * (T x) ^ 3 +
          2 * ((p : ℝ) + 1) * ((p : ℝ) - 1) * (N : ℝ) ^ 2 * t * T x := fun x ↦ by
      simp only [V, U]; ring
    have hLT2 : ∑ x ∈ vertexCoords p N, L x * (T x) ^ 2 = 0 :=
      sum_vertexCoords_weighted_cubic p N a
    have hT3 : ∑ x ∈ vertexCoords p N, (T x) ^ 3 = 0 := by
      have h1 : ∀ x, (T x) ^ 3 = (∑ j : Fin (p - 1), (1 : ℝ) * (x j : ℝ)) * (T x) ^ 2 :=
        fun x ↦ by simp [T]; ring
      simp_rw [h1]
      exact sum_vertexCoords_weighted_cubic p N (fun _ ↦ 1)
    have hL1 : ∑ x ∈ vertexCoords p N, L x = 0 := sum_vertexCoords_linear p N a
    have hT1 : ∑ x ∈ vertexCoords p N, T x = 0 := by
      simpa [T] using sum_vertexCoords_linear p N (fun _ ↦ 1)
    simp_rw [hVUexp]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      hLT2, hL1, hT3, hT1]
    ring
  have hM : D2 ^ 2 * secondMomentToVertices hp N α =
      2 * (N : ℝ) ^ 2 *
        (((N : ℝ) ^ 2 + 2 * (euclideanNorm hp α) ^ 2) * (p : ℝ) ^ 4 -
          ((N : ℝ) ^ 2 + 2 * t ^ 2) * (p : ℝ) ^ 3 -
          (3 * (N : ℝ) ^ 2 + 2 * t ^ 2) * (p : ℝ) ^ 2 +
          ((N : ℝ) ^ 2 - 2 * t ^ 2) * (p : ℝ) +
          2 * ((N : ℝ) ^ 2 - t ^ 2)) := by
    rw [secondMomentToVertices_def, hcard_eq]
    calc D2 ^ 2 * ((((vertexCoords p N).card : ℝ)⁻¹) *
            ∑ x ∈ cyclotomicVertices p N,
              ((normalizedDist hp N α x) ^ 2 - avgSqDistToVertices hp N α) ^ 2)
        = (((vertexCoords p N).card : ℝ)⁻¹) *
            ∑ x ∈ vertexCoords p N,
              (D2 * ((normalizedDist hp N α (fromIntCoords p x)) ^ 2 -
                avgSqDistToVertices hp N α)) ^ 2 := by
          rw [sum_cyclotomicVertices hp N, mul_left_comm, Finset.mul_sum]
          congr 1
          exact Finset.sum_congr rfl fun x _ ↦ by ring
      _ = (((vertexCoords p N).card : ℝ)⁻¹) *
            ∑ x ∈ vertexCoords p N, ((V x) ^ 2 - 2 * ((p : ℝ) + 1) * (V x * U x) +
              ((p : ℝ) + 1) ^ 2 * (U x) ^ 2) := by
          congr 1
          refine Finset.sum_congr rfl fun x hx ↦ ?_
          rw [hdiff x hx]; ring
      _ = (((vertexCoords p N).card : ℝ)⁻¹) *
            ((∑ x ∈ vertexCoords p N, (V x) ^ 2) -
              2 * ((p : ℝ) + 1) * (∑ x ∈ vertexCoords p N, V x * U x) +
              ((p : ℝ) + 1) ^ 2 * (∑ x ∈ vertexCoords p N, (U x) ^ 2)) := by
          simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
      _ = 2 * (N : ℝ) ^ 2 *
            (((N : ℝ) ^ 2 + 2 * (euclideanNorm hp α) ^ 2) * (p : ℝ) ^ 4 -
              ((N : ℝ) ^ 2 + 2 * t ^ 2) * (p : ℝ) ^ 3 -
              (3 * (N : ℝ) ^ 2 + 2 * t ^ 2) * (p : ℝ) ^ 2 +
              ((N : ℝ) ^ 2 - 2 * t ^ 2) * (p : ℝ) +
              2 * ((N : ℝ) ^ 2 - t ^ 2)) := by
          rw [hV2, hVU, hU2]
          field_simp [hcard_ne]
          ring
  rw [hD4, ← mul_right_inj' (pow_ne_zero 2 hD2_ne), hM]
  dsimp only [t]
  field_simp [hD2_ne]

/-- Exact closed-form formula for $M_{p,N}(\alpha, \mathcal{V})$ for odd primes $p$ written in
terms of $D = \mathrm{diam}(\mathscr{B}(p, N))$. -/
theorem secondMomentToVertices_eq_boxDiameter {p : ℕ} (hp : p.Prime) (hodd : Odd p)
    {N : ℕ} (hN : 1 ≤ N) (α : cyclotomicSubfield p) :
    secondMomentToVertices hp N α =
      (2 * (N : ℝ) ^ 2 / (boxDiameter hp N) ^ 4) *
        (((N : ℝ) ^ 2 + 2 * (euclideanNorm hp α) ^ 2) * (p : ℝ) ^ 4 -
          ((N : ℝ) ^ 2 + 2 * (Algebra.trace ℚ (cyclotomicSubfield p) α : ℝ) ^ 2) * (p : ℝ) ^ 3 -
          (3 * (N : ℝ) ^ 2 + 2 * (Algebra.trace ℚ (cyclotomicSubfield p) α : ℝ) ^ 2) *
            (p : ℝ) ^ 2 +
          ((N : ℝ) ^ 2 - 2 * (Algebra.trace ℚ (cyclotomicSubfield p) α : ℝ) ^ 2) * (p : ℝ) +
          2 * ((N : ℝ) ^ 2 - (Algebra.trace ℚ (cyclotomicSubfield p) α : ℝ) ^ 2)) := by
  rw [boxDiameter_eq hp hodd N, secondMomentToVertices_eq hp hN α]

/-- For an odd prime $p$, $N \ge 1$, and any $\alpha \in \mathbb{Q}(\omega)$ satisfying
$\|\boldsymbol{\alpha}\|_E^2 \le N^2 p$, the second moment about the mean satisfies
$0 \le M_{p,N}(\alpha, \mathcal{V}) \le 3 / p$. -/
theorem secondMomentToVertices_le_of_euclideanNorm_sq_le {p : ℕ} (hp : p.Prime) (hodd : Odd p)
    {N : ℕ} (hN : 1 ≤ N) {α : cyclotomicSubfield p}
    (hE : (euclideanNorm hp α) ^ 2 ≤ (N : ℝ) ^ 2 * (p : ℝ)) :
    0 ≤ secondMomentToVertices hp N α ∧ secondMomentToVertices hp N α ≤ 3 / (p : ℝ) := by
  refine ⟨secondMomentToVertices_nonneg hp N α, ?_⟩
  rw [secondMomentToVertices_eq hp hN α]
  have hp3_nat : 3 ≤ p := by
    obtain ⟨k, hk⟩ := hodd
    have := hp.two_le
    omega
  have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp3_nat
  have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hN
  have hD4_eq : (2 * (N : ℝ) * (p : ℝ) * Real.sqrt ((p : ℝ) - 1)) ^ 4 =
      16 * (N : ℝ) ^ 4 * (p : ℝ) ^ 4 * ((p : ℝ) - 1) ^ 2 := by
    calc (2 * (N : ℝ) * (p : ℝ) * Real.sqrt ((p : ℝ) - 1)) ^ 4
        = ((2 * (N : ℝ) * (p : ℝ) * Real.sqrt ((p : ℝ) - 1)) ^ 2) ^ 2 := by ring
      _ = (4 * (N : ℝ) ^ 2 * (p : ℝ) ^ 2 * ((p : ℝ) - 1)) ^ 2 := by rw [denom_sq_eq hp N]
      _ = 16 * (N : ℝ) ^ 4 * (p : ℝ) ^ 4 * ((p : ℝ) - 1) ^ 2 := by ring
  have hD4_pos : 0 < 16 * (N : ℝ) ^ 4 * (p : ℝ) ^ 4 * ((p : ℝ) - 1) ^ 2 := by
    have hp1 : (0 : ℝ) < (p : ℝ) - 1 := by linarith
    positivity
  have hT2 : 0 ≤ (Algebra.trace ℚ (cyclotomicSubfield p) α : ℝ) ^ 2 := sq_nonneg _
  have hnum_le :
      ((N : ℝ) ^ 2 + 2 * (euclideanNorm hp α) ^ 2) * (p : ℝ) ^ 4 -
        ((N : ℝ) ^ 2 + 2 * (Algebra.trace ℚ (cyclotomicSubfield p) α : ℝ) ^ 2) * (p : ℝ) ^ 3 -
        (3 * (N : ℝ) ^ 2 + 2 * (Algebra.trace ℚ (cyclotomicSubfield p) α : ℝ) ^ 2) * (p : ℝ) ^ 2 +
        ((N : ℝ) ^ 2 - 2 * (Algebra.trace ℚ (cyclotomicSubfield p) α : ℝ) ^ 2) * (p : ℝ) +
        2 * ((N : ℝ) ^ 2 - (Algebra.trace ℚ (cyclotomicSubfield p) α : ℝ) ^ 2) ≤
      (N : ℝ) ^ 2 * (2 * (p : ℝ) ^ 5 + (p : ℝ) ^ 4 - (p : ℝ) ^ 3 - 3 * (p : ℝ) ^ 2 +
        (p : ℝ) + 2) := by
    nlinarith [pow_pos hp_pos 4, pow_pos hp_pos 3, sq_nonneg (p : ℝ)]
  have hstep1 :
      (2 * (N : ℝ) ^ 2 / (2 * (N : ℝ) * (p : ℝ) * Real.sqrt ((p : ℝ) - 1)) ^ 4) *
        (((N : ℝ) ^ 2 + 2 * (euclideanNorm hp α) ^ 2) * (p : ℝ) ^ 4 -
          ((N : ℝ) ^ 2 + 2 * (Algebra.trace ℚ (cyclotomicSubfield p) α : ℝ) ^ 2) * (p : ℝ) ^ 3 -
          (3 * (N : ℝ) ^ 2 + 2 * (Algebra.trace ℚ (cyclotomicSubfield p) α : ℝ) ^ 2) *
            (p : ℝ) ^ 2 +
          ((N : ℝ) ^ 2 - 2 * (Algebra.trace ℚ (cyclotomicSubfield p) α : ℝ) ^ 2) * (p : ℝ) +
          2 * ((N : ℝ) ^ 2 - (Algebra.trace ℚ (cyclotomicSubfield p) α : ℝ) ^ 2)) ≤
      (2 * (p : ℝ) ^ 5 + (p : ℝ) ^ 4 - (p : ℝ) ^ 3 - 3 * (p : ℝ) ^ 2 + (p : ℝ) + 2) /
        (8 * (p : ℝ) ^ 4 * ((p : ℝ) - 1) ^ 2) := by
    rw [hD4_eq]
    have hcoeff_nonneg :
        0 ≤ 2 * (N : ℝ) ^ 2 / (16 * (N : ℝ) ^ 4 * (p : ℝ) ^ 4 * ((p : ℝ) - 1) ^ 2) :=
      div_nonneg (by positivity) hD4_pos.le
    refine (mul_le_mul_of_nonneg_left hnum_le hcoeff_nonneg).trans_eq ?_
    have hp1_ne : (p : ℝ) - 1 ≠ 0 := by linarith
    field_simp [hN_pos.ne', hp_pos.ne', hp1_ne]
    ring
  have hden8_pos : 0 < 8 * (p : ℝ) ^ 4 * ((p : ℝ) - 1) ^ 2 := by
    have hp1 : (0 : ℝ) < (p : ℝ) - 1 := by linarith
    positivity
  have hpoly : (2 * (p : ℝ) ^ 5 + (p : ℝ) ^ 4 - (p : ℝ) ^ 3 - 3 * (p : ℝ) ^ 2 + (p : ℝ) + 2) *
      (p : ℝ) ≤ 3 * (8 * (p : ℝ) ^ 4 * ((p : ℝ) - 1) ^ 2) := by
    set q : ℝ := (p : ℝ) - 3
    have hq : 0 ≤ q := by linarith
    have hdiff_eq : 3 * (8 * (p : ℝ) ^ 4 * ((p : ℝ) - 1) ^ 2) -
        (2 * (p : ℝ) ^ 5 + (p : ℝ) ^ 4 - (p : ℝ) ^ 3 - 3 * (p : ℝ) ^ 2 + (p : ℝ) + 2) *
          (p : ℝ) =
        (q + 3) * ((q + 3) ^ 3 * (22 * q ^ 2 + 83 * q + 76) +
          (3 * q ^ 2 + 17 * q + 22)) := by
      have hpq : (p : ℝ) = q + 3 := by ring
      rw [hpq]
      ring
    linarith [show 0 ≤ (q + 3) * ((q + 3) ^ 3 * (22 * q ^ 2 + 83 * q + 76) +
      (3 * q ^ 2 + 17 * q + 22)) by positivity]
  exact hstep1.trans ((div_le_div_iff₀ hden8_pos hp_pos).mpr hpoly)

/-- For an odd prime $p$, $N \ge 1$, and any $\alpha \in \mathscr{B}(p, N)$, the second moment
about the mean satisfies $0 \le M_{p,N}(\alpha, \mathcal{V}) \le 3 / p$. -/
theorem secondMomentToVertices_le {p : ℕ} (hp : p.Prime) (hodd : Odd p) {N : ℕ} (hN : 1 ≤ N)
    {α : cyclotomicSubfield p} (hα : α ∈ cyclotomicBox p N) :
    0 ≤ secondMomentToVertices hp N α ∧ secondMomentToVertices hp N α ≤ 3 / (p : ℝ) := by
  refine secondMomentToVertices_le_of_euclideanNorm_sq_le hp hodd hN ?_
  calc (euclideanNorm hp α) ^ 2
      ≤ ((p : ℝ) - 1) * (N : ℝ) ^ 2 := euclideanNorm_sq_le_of_mem_box hp hα
    _ ≤ (N : ℝ) ^ 2 * (p : ℝ) := by nlinarith [sq_nonneg (N : ℝ)]

end Papers.arxiv_2410_14473
