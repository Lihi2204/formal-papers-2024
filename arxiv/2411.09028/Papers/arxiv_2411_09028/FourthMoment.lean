module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jon Harrison, Clare Pruss, "Circulant
   graphs as an example of discrete quantum unique ergodicity", arXiv:2411.09028 (v2),
   https://arxiv.org/abs/2411.09028. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_09028.ComplexDQUE
public import Papers.arxiv_2411_09028.Spectra

import Mathlib.Data.Nat.Prime.Basic

/-!
# Discrete Fourth-Moment Parseval Bound for Prime-Order 4-Regular Circulant Eigenbases

This module proves the uniform non-equidistribution witness theorem
`exists_non_dque_witness_at_prime` needed to cover varying generator pairs `(a₁ n, a₂ n)` in
Theorem 2 of Harrison and Pruss
(`arXiv:2411.09028v2`), even when infinitely many primes `n ∈ 𝒜` satisfy `n ∣ a₁(n)^2 + a₂(n)^2`
(multiplicity-`4` eigenspaces).

For any prime `n ≥ 7`, any regular `4`-regular circulant generator pair `![a₁, a₂]`, and any real
orthonormal adjacency eigenbasis `B` of `C_n(a₁, a₂)`:
1. Since `λ₀ = 4` has multiplicity `1` (all solutions of `λ_k = 4` satisfy `k = 0`), some
   basis vector `B i` is orthogonal to the constant mode `v₀` and hence lies in at most two `2D`
   real Fourier sectors (`k` or `j, k` with `n ∣ j^2 + k^2`).
2. Expanding `X(v) = n |B i v|^2` in primitive `n`-th roots of unity yields `2` or `8` distinct
   nonzero frequencies modulo `n`, so discrete Parseval gives a uniform lower bound
   `1 / 2 ≤ (1 / n) ∑_v (X(v) - 1)^2` alongside `0 ≤ X(v) ≤ 4`.
3. Averaging over subsets of size `k = ⌊n / 2⌋` produces a vertex subset `S` of cardinality `n / 2`
   with `|quantumVertexMass (B i) S - (n / 2) / n| ≥ 1 / 28`.

## Source correspondence

- `LMPdraft1.tex` (`arXiv:2411.09028v2`):
  - Section 1 (`\label{thm: circulant graph no real DQUE}`, lines 185-191): supporting uniform
    non-DQUE witness theorem `exists_non_dque_witness_at_prime` used when `a₁, a₂` vary with `n`.

## Formalization notes

None in this module; see `Papers/arxiv_2411_09028/README.md` (`## Formalization Notes`).
-/

public section

namespace Papers.arxiv_2411_09028

open Finset Function
open scoped BigOperators InnerProductSpace Matrix

section FourthMomentParseval

private lemma prime_reg_two_odd_ge_five {n a₁ a₂ : ℕ} (hn : n.Prime)
    (ha : IsRegularCirculantGenerators n ![a₁, a₂]) : Odd n ∧ 5 ≤ n := by
  obtain ⟨hmono, hbd⟩ := (isRegularCirculantGenerators_iff n ![a₁, a₂]).mp ha
  have ha1 : 1 ≤ a₁ := (hbd 0).1
  have ha12 : a₁ < a₂ := hmono (by decide : (0 : Fin 2) < 1)
  have ha2n : 2 * a₂ < n := (hbd 1).2
  have hn5 : 5 ≤ n := by omega
  exact ⟨hn.odd_of_ne_two (by omega), hn5⟩

private lemma zmod_natCast_ne_zero_of_pos_lt {n t : ℕ} (ht1 : 1 ≤ t) (htn : t < n) :
    (t : ZMod n) ≠ 0 := by
  rw [Ne, ZMod.natCast_eq_zero_iff]
  exact fun h ↦ absurd (Nat.le_of_dvd ht1 h) (by omega)

private lemma zmod_sq_eq_neg_distinct_freqs {n : ℕ} (hn : n.Prime) (hn7 : 7 ≤ n)
    {j k : Fin n} (hj1 : 1 ≤ j.val) (hk1 : 1 ≤ k.val) (hjk : n ∣ j.val ^ 2 + k.val ^ 2) :
    let zj : ZMod n := (j.val : ZMod n)
    let zk : ZMod n := (k.val : ZMod n)
    zj ≠ 0 ∧ zk ≠ 0 ∧ zj ≠ zk ∧ zj ≠ -zk ∧
      ({2 * zj, -(2 * zj), 2 * zk, -(2 * zk),
          zj + zk, -(zj + zk), zj - zk, -(zj - zk)} : Finset (ZMod n)).card = 8 ∧
      (0 : ZMod n) ∉ ({2 * zj, -(2 * zj), 2 * zk, -(2 * zk),
          zj + zk, -(zj + zk), zj - zk, -(zj - zk)} : Finset (ZMod n)) := by
  have : Fact n.Prime := ⟨hn⟩
  intro zj zk
  have hnz_2 : (2 : ZMod n) ≠ 0 := by
    simpa using zmod_natCast_ne_zero_of_pos_lt (n := n) (t := 2) (by decide) (by omega)
  have hnz_4 : (4 : ZMod n) ≠ 0 := by
    simpa using zmod_natCast_ne_zero_of_pos_lt (n := n) (t := 4) (by decide) (by omega)
  have hnz_5 : (5 : ZMod n) ≠ 0 := by
    simpa using zmod_natCast_ne_zero_of_pos_lt (n := n) (t := 5) (by decide) (by omega)
  have hnz_j : zj ≠ 0 := zmod_natCast_ne_zero_of_pos_lt hj1 j.isLt
  have hnz_k : zk ≠ 0 := zmod_natCast_ne_zero_of_pos_lt hk1 k.isLt
  have hsq : zj ^ 2 + zk ^ 2 = 0 := by
    have hm := (ZMod.natCast_eq_zero_iff (j.val ^ 2 + k.val ^ 2) n).mpr hjk
    simpa [zj, zk] using hm
  have hne_jk : zj ≠ zk := fun heq ↦ by
    have h2 : (2 : ZMod n) * zj ^ 2 = 0 := by
      calc (2 : ZMod n) * zj ^ 2 = zj ^ 2 + zj ^ 2 := by ring
        _ = zj ^ 2 + zk ^ 2 := by rw [← heq]
        _ = 0 := hsq
    exact hnz_j (sq_eq_zero_iff.mp ((mul_eq_zero.mp h2).resolve_left hnz_2))
  have hne_neg_jk : zj ≠ -zk := fun heq ↦ by
    have h2 : (2 : ZMod n) * zj ^ 2 = 0 := by
      calc (2 : ZMod n) * zj ^ 2 = zj ^ 2 + (-zj) ^ 2 := by ring
        _ = zj ^ 2 + zk ^ 2 := by rw [heq, neg_neg]
        _ = 0 := hsq
    exact hnz_j (sq_eq_zero_iff.mp ((mul_eq_zero.mp h2).resolve_left hnz_2))
  have hsum_ne : zj + zk ≠ 0 := fun h ↦ hne_neg_jk (eq_neg_of_add_eq_zero_left h)
  have hdiff_ne : zj - zk ≠ 0 := fun h ↦ hne_jk (sub_eq_zero.mp h)
  have h2_mul_ne : ∀ x : ZMod n, x ≠ 0 → 2 * x ≠ 0 := fun x hx ↦ mul_ne_zero hnz_2 hx
  have hneg_ne : ∀ x : ZMod n, x ≠ 0 → x ≠ -x := fun x hx heq ↦ by
    have h2x : (2 : ZMod n) * x = 0 := by linear_combination heq
    exact hx ((mul_eq_zero.mp h2x).resolve_left hnz_2)
  have h2j_ne_2k : ∀ ε₁ ε₂ : ℤ, (ε₁ = 1 ∨ ε₁ = -1) → (ε₂ = 1 ∨ ε₂ = -1) →
      (ε₁ : ZMod n) * (2 * zj) ≠ (ε₂ : ZMod n) * (2 * zk) := fun ε₁ ε₂ h1 h2 heq ↦ by
    have hsq2 : (2 * zj) ^ 2 = (2 * zk) ^ 2 := by
      calc (2 * zj) ^ 2 = ((ε₁ : ZMod n) * (2 * zj)) ^ 2 := by rcases h1 with rfl | rfl <;> ring
        _ = ((ε₂ : ZMod n) * (2 * zk)) ^ 2 := by rw [heq]
        _ = (2 * zk) ^ 2 := by rcases h2 with rfl | rfl <;> ring
    have hdiff : (4 : ZMod n) * (zj ^ 2 - zk ^ 2) = 0 := by linear_combination hsq2
    have h0 : zj ^ 2 - zk ^ 2 = 0 := (mul_eq_zero.mp hdiff).resolve_left hnz_4
    have h2 : (2 : ZMod n) * zj ^ 2 = 0 := by linear_combination h0 + hsq
    exact hnz_j (sq_eq_zero_iff.mp ((mul_eq_zero.mp h2).resolve_left hnz_2))
  have h2_ne_sd_aux : ∀ {x y : ZMod n} (_ : x ≠ 0) (_ : y ≠ 0) (hxy : x ^ 2 + y ^ 2 = 0)
      (ε₁ ε₂ s : ℤ), (ε₁ = 1 ∨ ε₁ = -1) → (ε₂ = 1 ∨ ε₂ = -1) → (s = 1 ∨ s = -1) →
      (ε₁ : ZMod n) * (2 * x) ≠ (ε₂ : ZMod n) * (x + (s : ZMod n) * y) := by
    intro x y hx _ hxy ε₁ ε₂ s h1 h2 hs heq
    have hsq2 : (2 * x) ^ 2 = (x + (s : ZMod n) * y) ^ 2 := by
      calc (2 * x) ^ 2 = ((ε₁ : ZMod n) * (2 * x)) ^ 2 := by rcases h1 with rfl | rfl <;> ring
        _ = ((ε₂ : ZMod n) * (x + (s : ZMod n) * y)) ^ 2 := by rw [heq]
        _ = (x + (s : ZMod n) * y) ^ 2 := by rcases h2 with rfl | rfl <;> ring
    have hs2 : (s : ZMod n) ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
    have hmul : (2 : ZMod n) * x * (2 * x - (s : ZMod n) * y) = 0 := by
      calc (2 : ZMod n) * x * (2 * x - (s : ZMod n) * y)
          = (2 * x) ^ 2 - (x + (s : ZMod n) * y) ^ 2 +
              (x ^ 2 + (s : ZMod n) ^ 2 * y ^ 2) := by ring
        _ = 0 := by rw [hsq2, hs2, one_mul, hxy]; ring
    have hlin : 2 * x = (s : ZMod n) * y :=
      sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left (mul_ne_zero hnz_2 hx))
    have h5 : (5 : ZMod n) * x ^ 2 = 0 := by
      calc (5 : ZMod n) * x ^ 2 = (2 * x) ^ 2 + x ^ 2 := by ring
        _ = ((s : ZMod n) * y) ^ 2 + x ^ 2 := by rw [hlin]
        _ = (s : ZMod n) ^ 2 * y ^ 2 + x ^ 2 := by ring
        _ = x ^ 2 + y ^ 2 := by rw [hs2, one_mul, add_comm]
        _ = 0 := hxy
    exact hx (sq_eq_zero_iff.mp ((mul_eq_zero.mp h5).resolve_left hnz_5))
  have h2j_ne_sumdiff : ∀ ε₁ ε₂ s : ℤ,
      (ε₁ = 1 ∨ ε₁ = -1) → (ε₂ = 1 ∨ ε₂ = -1) → (s = 1 ∨ s = -1) →
      (ε₁ : ZMod n) * (2 * zj) ≠ (ε₂ : ZMod n) * (zj + (s : ZMod n) * zk) :=
    fun ε₁ ε₂ s ↦ h2_ne_sd_aux hnz_j hnz_k hsq ε₁ ε₂ s
  have h2k_ne_sumdiff : ∀ ε₁ ε₂ s : ℤ,
      (ε₁ = 1 ∨ ε₁ = -1) → (ε₂ = 1 ∨ ε₂ = -1) → (s = 1 ∨ s = -1) →
      (ε₁ : ZMod n) * (2 * zk) ≠ (ε₂ : ZMod n) * (zj + (s : ZMod n) * zk) := by
    intro ε₁ ε₂ s h1 h2 hs heq
    apply h2_ne_sd_aux hnz_k hnz_j (by linear_combination hsq) ε₁ (ε₂ * s) s h1
      (by rcases h2 with rfl | rfl <;> rcases hs with rfl | rfl <;> simp) hs
    calc (ε₁ : ZMod n) * (2 * zk) = (ε₂ : ZMod n) * (zj + (s : ZMod n) * zk) := heq
      _ = ((ε₂ * s : ℤ) : ZMod n) * (zk + (s : ZMod n) * zj) := by
          rcases hs with rfl | rfl <;> push_cast <;> ring
  have hsum_ne_diff : ∀ ε₁ ε₂ : ℤ, (ε₁ = 1 ∨ ε₁ = -1) → (ε₂ = 1 ∨ ε₂ = -1) →
      (ε₁ : ZMod n) * (zj + zk) ≠ (ε₂ : ZMod n) * (zj - zk) := fun ε₁ ε₂ h1 h2 heq ↦ by
    have hsq2 : (zj + zk) ^ 2 = (zj - zk) ^ 2 := by
      calc (zj + zk) ^ 2 = ((ε₁ : ZMod n) * (zj + zk)) ^ 2 := by rcases h1 with rfl | rfl <;> ring
        _ = ((ε₂ : ZMod n) * (zj - zk)) ^ 2 := by rw [heq]
        _ = (zj - zk) ^ 2 := by rcases h2 with rfl | rfl <;> ring
    have h4 : (4 : ZMod n) * zj * zk = 0 := by linear_combination hsq2
    exact hnz_k ((mul_eq_zero.mp h4).resolve_left (mul_ne_zero hnz_4 hnz_j))
  let base : Fin 4 → ZMod n := ![2 * zj, 2 * zk, zj + zk, zj - zk]
  have hbase_ne0 : ∀ q : Fin 4, base q ≠ 0 := fun q ↦ by
    fin_cases q <;> dsimp [base]
    · exact h2_mul_ne zj hnz_j
    · exact h2_mul_ne zk hnz_k
    · exact hsum_ne
    · exact hdiff_ne
  have hbase_pair : ∀ (p q : Fin 4) (ε₁ ε₂ : ℤ),
      p < q → (ε₁ = 1 ∨ ε₁ = -1) → (ε₂ = 1 ∨ ε₂ = -1) →
      (ε₁ : ZMod n) * base p ≠ (ε₂ : ZMod n) * base q := by
    intro p q ε₁ ε₂ hpq h1 h2
    fin_cases p <;> fin_cases q <;> dsimp [base]
    · exact absurd hpq (by decide)
    · exact h2j_ne_2k ε₁ ε₂ h1 h2
    · simpa using h2j_ne_sumdiff ε₁ ε₂ 1 h1 h2 (Or.inl rfl)
    · simpa [sub_eq_add_neg] using h2j_ne_sumdiff ε₁ ε₂ (-1) h1 h2 (Or.inr rfl)
    · exact absurd hpq (by decide)
    · exact absurd hpq (by decide)
    · simpa using h2k_ne_sumdiff ε₁ ε₂ 1 h1 h2 (Or.inl rfl)
    · simpa [sub_eq_add_neg] using h2k_ne_sumdiff ε₁ ε₂ (-1) h1 h2 (Or.inr rfl)
    · exact absurd hpq (by decide)
    · exact absurd hpq (by decide)
    · exact absurd hpq (by decide)
    · exact hsum_ne_diff ε₁ ε₂ h1 h2
    · exact absurd hpq (by decide)
    · exact absurd hpq (by decide)
    · exact absurd hpq (by decide)
    · exact absurd hpq (by decide)
  let f : Fin 8 → ZMod n :=
    ![2 * zj, -(2 * zj), 2 * zk, -(2 * zk), zj + zk, -(zj + zk), zj - zk, -(zj - zk)]
  let idx : Fin 8 → Fin 4 := ![0, 0, 1, 1, 2, 2, 3, 3]
  let sgn : Fin 8 → ℤ := ![1, -1, 1, -1, 1, -1, 1, -1]
  have hf_eq : ∀ r : Fin 8, f r = (sgn r : ZMod n) * base (idx r) := fun r ↦ by
    fin_cases r <;> simp [f, sgn, idx, base]
  have hsgn_pm : ∀ r : Fin 8, sgn r = 1 ∨ sgn r = -1 := fun r ↦ by
    fin_cases r <;> simp [sgn]
  have hf_ne0 : ∀ r : Fin 8, f r ≠ 0 := fun r ↦ by
    rw [hf_eq]
    rcases hsgn_pm r with h | h <;> rw [h]
    · simpa using hbase_ne0 (idx r)
    · simpa using neg_ne_zero.mpr (hbase_ne0 (idx r))
  have hf_inj : Function.Injective f := by
    intro a b hab
    by_contra hne
    rw [hf_eq a, hf_eq b] at hab
    rcases lt_trichotomy (idx a) (idx b) with hlt | heq | hgt
    · exact absurd hab (hbase_pair (idx a) (idx b) (sgn a) (sgn b) hlt (hsgn_pm a) (hsgn_pm b))
    · have hs_neg : sgn a = -sgn b := by
        fin_cases a <;> fin_cases b <;> revert hne heq <;> decide
      have hneg : (sgn a : ZMod n) = -(sgn b : ZMod n) := by
        rw [hs_neg, Int.cast_neg]
      have hdiff0 : (2 : ZMod n) * ((sgn a : ZMod n) * base (idx a)) = 0 := by
        have h' : (sgn a : ZMod n) * base (idx a) = -((sgn a : ZMod n) * base (idx a)) := by
          calc (sgn a : ZMod n) * base (idx a) = (sgn b : ZMod n) * base (idx b) := hab
            _ = -((sgn a : ZMod n) * base (idx a)) := by rw [← heq, hneg]; ring
        linear_combination h'
      have hprod0 := (mul_eq_zero.mp hdiff0).resolve_left hnz_2
      rw [← hf_eq a] at hprod0
      exact hf_ne0 a hprod0
    · exact absurd hab.symm
        (hbase_pair (idx b) (idx a) (sgn b) (sgn a) hgt (hsgn_pm b) (hsgn_pm a))
  have hS_eq : ({2 * zj, -(2 * zj), 2 * zk, -(2 * zk),
      zj + zk, -(zj + zk), zj - zk, -(zj - zk)} : Finset (ZMod n)) = Finset.univ.image f := by
    ext z
    rw [Finset.mem_image]
    simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_univ, true_and]
    constructor
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨2, rfl⟩
      · exact ⟨3, rfl⟩
      · exact ⟨4, rfl⟩
      · exact ⟨5, rfl⟩
      · exact ⟨6, rfl⟩
      · exact ⟨7, rfl⟩
    · rintro ⟨r, rfl⟩
      fin_cases r <;> simp [f]
  refine ⟨hnz_j, hnz_k, hne_jk, hne_neg_jk, ?_, ?_⟩
  · rw [hS_eq, Finset.card_image_of_injective _ hf_inj, Finset.card_fin]
  · rw [hS_eq, Finset.mem_image]; rintro ⟨r, _, hr⟩; exact hf_ne0 r hr

private lemma real_four_sector_of_eigenvector {n a₁ a₂ : ℕ} (hn : n.Prime)
    (ha : IsRegularCirculantGenerators n ![a₁, a₂])
    {ψ : EuclideanSpace ℝ (Fin n)} (hψ_norm : ‖ψ‖ = 1) {θ : ℝ}
    (hψ_eig : have : NeZero n := ⟨hn.ne_zero⟩
      (circulantGraphFin n ![a₁, a₂]).adjMatrix ℝ *ᵥ ⇑ψ = θ • ⇑ψ)
    (hψ_perp0 : inner ℝ (SimpleGraph.cycleFourierBasis n ⟨0, hn.pos⟩) ψ = 0) :
    ∃ (j k : Fin n), 1 ≤ j.val ∧ 2 * j.val < n ∧ 1 ≤ k.val ∧ 2 * k.val < n ∧
      j ≠ k ∧
      ∃ (zj zk : ℂ),
        (zk = 0 ∨ n ∣ j.val ^ 2 + k.val ^ 2) ∧
        ‖zj‖ ^ 2 + ‖zk‖ ^ 2 = (1 / 2 : ℝ) ∧
        ∀ v : Fin n,
          ((Real.sqrt (n : ℝ) * ψ v : ℝ) : ℂ) =
            (zj * (complexFourierOmega n) ^ ((j.val : ℤ) * (v.val : ℤ)) +
             starRingEnd ℂ zj * (complexFourierOmega n) ^ (-((j.val : ℤ) * (v.val : ℤ)))) +
            (zk * (complexFourierOmega n) ^ ((k.val : ℤ) * (v.val : ℤ)) +
             starRingEnd ℂ zk *
               (complexFourierOmega n) ^ (-((k.val : ℤ) * (v.val : ℤ)))) := by
  have : NeZero n := ⟨hn.ne_zero⟩
  obtain ⟨hodd, hn5⟩ := prime_reg_two_odd_ge_five hn ha
  let F := SimpleGraph.cycleFourierBasis n
  have hAx : Matrix.toEuclideanLin ((circulantGraphFin n ![a₁, a₂]).adjMatrix ℝ) ψ = θ • ψ := by
    ext x; simpa [Matrix.toLpLin_apply] using congrFun hψ_eig x
  have hcoeff_zero : ∀ r : Fin n, circulantAdjEigenvalue n ![a₁, a₂] r.val ≠ θ →
      F.repr ψ r = 0 := fun r hne ↦ by
    have heig := adjMatrix_circulantGraphFin_mulVec_cycleFourierBasis ha r
    have h1 : inner ℝ (F r) (Matrix.toEuclideanLin
        ((circulantGraphFin n ![a₁, a₂]).adjMatrix ℝ) ψ) =
        circulantAdjEigenvalue n ![a₁, a₂] r.val * F.repr ψ r := by
      rw [F.repr_apply_apply]
      simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, Matrix.toLpLin_apply]
      rw [dotProduct_comm,
        ← ((circulantGraphFin n ![a₁, a₂]).isSymm_adjMatrix (α := ℝ)).dotProduct_mulVec_comm,
        heig, dotProduct_smul, smul_eq_mul,
        mul_comm (circulantAdjEigenvalue n ![a₁, a₂] r.val), dotProduct_comm]
    have h2 : inner ℝ (F r) (θ • ψ) = θ * F.repr ψ r := by
      rw [inner_smul_right, F.repr_apply_apply]
    rw [hAx, h2] at h1
    by_contra h0; exact hne (mul_right_cancel₀ h0 h1.symm)
  have hcoeff_ex : ∃ r₀ : Fin n, F.repr ψ r₀ ≠ 0 := by
    by_contra hnone; push Not at hnone
    have h0 : ψ = 0 := by
      rw [← F.sum_repr' ψ]
      simp_rw [← F.repr_apply_apply, hnone, zero_smul, Finset.sum_const_zero]
    rw [h0, norm_zero] at hψ_norm; exact one_ne_zero hψ_norm.symm
  obtain ⟨r₀, hr₀⟩ := hcoeff_ex
  have hr₀_ne0 : r₀.val ≠ 0 := fun h0 ↦ by
    have : r₀ = ⟨0, hn.pos⟩ := Fin.ext h0
    rw [this, F.repr_apply_apply] at hr₀
    exact hr₀ hψ_perp0
  let j0 : ℕ := SimpleGraph.cycleFourierFreq n r₀
  have hj0_1 : 1 ≤ j0 := by
    change 1 ≤ SimpleGraph.cycleFourierFreq n r₀
    rw [SimpleGraph.cycleFourierFreq_apply]
    have := r₀.isLt; split_ifs <;> omega
  have hj0_2 : 2 * j0 < n := by
    change 2 * SimpleGraph.cycleFourierFreq n r₀ < n
    rw [SimpleGraph.cycleFourierFreq_apply]
    have := r₀.isLt; obtain ⟨m, hm⟩ := hodd; split_ifs <;> omega
  let j : Fin n := ⟨j0, by omega⟩
  have hj1 : 1 ≤ j.val := hj0_1
  have hj2 : 2 * j.val < n := hj0_2
  have hθ_eq : circulantAdjEigenvalue n ![a₁, a₂] j.val = θ := by
    have h1 : circulantAdjEigenvalue n ![a₁, a₂] r₀.val = θ :=
      by_contra fun hne ↦ hr₀ (hcoeff_zero r₀ hne)
    rwa [← circulantAdjEigenvalue_cycleFourierFreq ![a₁, a₂] r₀] at h1
  have hfreq_class : ∀ r : Fin n, F.repr ψ r ≠ 0 →
      1 ≤ SimpleGraph.cycleFourierFreq n r ∧ 2 * SimpleGraph.cycleFourierFreq n r < n ∧
      (SimpleGraph.cycleFourierFreq n r = j.val ∨
        (n ∣ a₁ ^ 2 + a₂ ^ 2 ∧ n ∣ SimpleGraph.cycleFourierFreq n r ^ 2 + j.val ^ 2)) := by
    intro r hr
    have hreig : circulantAdjEigenvalue n ![a₁, a₂] r.val = θ :=
      by_contra fun hne ↦ hr (hcoeff_zero r hne)
    have hreq : circulantAdjEigenvalue n ![a₁, a₂] (SimpleGraph.cycleFourierFreq n r) =
        circulantAdjEigenvalue n ![a₁, a₂] j.val := by
      rw [circulantAdjEigenvalue_cycleFourierFreq, hreig, hθ_eq]
    have hr_ne0 : r.val ≠ 0 := fun h0 ↦ by
      have : r = ⟨0, hn.pos⟩ := Fin.ext h0
      rw [this, F.repr_apply_apply] at hr
      exact hr hψ_perp0
    have hfr_1 : 1 ≤ SimpleGraph.cycleFourierFreq n r := by
      rw [SimpleGraph.cycleFourierFreq_apply]; have := r.isLt; split_ifs <;> omega
    have hfr_2 : 2 * SimpleGraph.cycleFourierFreq n r < n := by
      rw [SimpleGraph.cycleFourierFreq_apply]; have := r.isLt; obtain ⟨m, hm⟩ := hodd
      split_ifs <;> omega
    refine ⟨hfr_1, hfr_2, ?_⟩
    rcases (fourRegEigenvalue_eq_iff_of_prime hn ha).mp hreq with hsub | hadd | hdvd
    · left
      have : SimpleGraph.cycleFourierFreq n r < n := by omega
      have : j.val < n := j.isLt
      obtain ⟨q, hq⟩ := hsub
      have hq0 : q = 0 := by by_contra hq0; rcases lt_or_gt_of_ne hq0 with _ | _ <;> nlinarith
      subst hq0; omega
    · exfalso
      obtain ⟨q, hq⟩ := hadd
      have hpos_sum : 0 < (SimpleGraph.cycleFourierFreq n r : ℤ) + (j.val : ℤ) := by
        exact_mod_cast (by omega : 0 < SimpleGraph.cycleFourierFreq n r + j.val)
      have hlt_sum : (SimpleGraph.cycleFourierFreq n r : ℤ) + (j.val : ℤ) < (n : ℤ) := by
        exact_mod_cast (by omega : SimpleGraph.cycleFourierFreq n r + j.val < n)
      rcases le_or_gt q 0 with hq0 | hq1 <;> nlinarith
    · right; exact hdvd
  have hcos_sin : ∀ (q : ℕ) (hq1 : 1 ≤ q) (hq2 : 2 * q < n) (c_q s_q : ℝ) (zq : ℂ) (v : Fin n),
      zq = ((c_q - Complex.I * s_q) / Real.sqrt 2 : ℂ) →
      (Real.sqrt (n : ℝ) * (c_q * F ⟨q, by omega⟩ v + s_q * F ⟨n - q, by omega⟩ v) : ℂ) =
        zq * (complexFourierOmega n) ^ ((q : ℤ) * (v.val : ℤ)) +
          starRingEnd ℂ zq * (complexFourierOmega n) ^ (-((q : ℤ) * (v.val : ℤ))) := by
    intro q hq1 hq2 c_q s_q zq v hzq
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn.pos
    have hFc : F ⟨q, by omega⟩ v = Real.sqrt (2 / (n : ℝ)) *
        Real.cos (2 * Real.pi * (q : ℝ) * (v.val : ℝ) / (n : ℝ)) := by
      dsimp [F]
      rw [SimpleGraph.cycleFourierBasis_apply]
      simp only [show q ≠ 0 by omega, show 2 * q ≠ n by omega, or_self, ↓reduceIte,
        PiLp.smul_apply, smul_eq_mul, SimpleGraph.cycleFourierVec_apply,
        show 2 * q ≤ n by omega, SimpleGraph.cycleCosVec_apply]
    have hFs : F ⟨n - q, by omega⟩ v = Real.sqrt (2 / (n : ℝ)) *
        Real.sin (2 * Real.pi * (q : ℝ) * (v.val : ℝ) / (n : ℝ)) := by
      dsimp [F]
      rw [SimpleGraph.cycleFourierBasis_apply]
      simp only [show n - q ≠ 0 by omega, show 2 * (n - q) ≠ n by omega, or_self, ↓reduceIte,
        PiLp.smul_apply, smul_eq_mul, SimpleGraph.cycleFourierVec_apply,
        show ¬ 2 * (n - q) ≤ n by omega, show n - (n - q) = q by omega,
        SimpleGraph.cycleSinVec_apply]
    have hsqn : Real.sqrt (n : ℝ) * Real.sqrt (2 / (n : ℝ)) = Real.sqrt 2 := by
      rw [Real.sqrt_div (by positivity), mul_div_cancel₀ _ (Real.sqrt_ne_zero'.mpr hn_pos)]
    have hreal : Real.sqrt (n : ℝ) * (c_q * F ⟨q, by omega⟩ v + s_q * F ⟨n - q, by omega⟩ v) =
        Real.sqrt 2 * (c_q * Real.cos (2 * Real.pi * (q : ℝ) * (v.val : ℝ) / (n : ℝ)) +
          s_q * Real.sin (2 * Real.pi * (q : ℝ) * (v.val : ℝ) / (n : ℝ))) := by
      rw [hFc, hFs]
      calc Real.sqrt (n : ℝ) * (c_q * (Real.sqrt (2 / (n : ℝ)) *
              Real.cos (2 * Real.pi * (q : ℝ) * (v.val : ℝ) / (n : ℝ))) +
            s_q * (Real.sqrt (2 / (n : ℝ)) *
              Real.sin (2 * Real.pi * (q : ℝ) * (v.val : ℝ) / (n : ℝ))))
          = (Real.sqrt (n : ℝ) * Real.sqrt (2 / (n : ℝ))) *
              (c_q * Real.cos (2 * Real.pi * (q : ℝ) * (v.val : ℝ) / (n : ℝ)) +
                s_q * Real.sin (2 * Real.pi * (q : ℝ) * (v.val : ℝ) / (n : ℝ))) := by ring
        _ = Real.sqrt 2 *
              (c_q * Real.cos (2 * Real.pi * (q : ℝ) * (v.val : ℝ) / (n : ℝ)) +
                s_q * Real.sin (2 * Real.pi * (q : ℝ) * (v.val : ℝ) / (n : ℝ))) := by rw [hsqn]
    set α : ℝ := 2 * Real.pi * (q : ℝ) * (v.val : ℝ) / (n : ℝ)
    have hωp : (complexFourierOmega n) ^ ((q : ℤ) * (v.val : ℤ)) =
        Complex.exp ((α : ℂ) * Complex.I) := by
      rw [complexFourierOmega_zpow]; congr 1; dsimp [α]; push_cast; ring
    have hωn : (complexFourierOmega n) ^ (-((q : ℤ) * (v.val : ℤ))) =
        Complex.exp (((-α : ℝ) : ℂ) * Complex.I) := by
      rw [complexFourierOmega_zpow]; congr 1; dsimp [α]; push_cast; ring
    have hconj : starRingEnd ℂ zq = ((c_q + Complex.I * s_q) / Real.sqrt 2 : ℂ) := by
      rw [hzq]; simp [map_div₀, Complex.conj_ofReal]
    have hreal_c : (Real.sqrt (n : ℝ) * (c_q * F ⟨q, by omega⟩ v + s_q * F ⟨n - q, by omega⟩ v) :
        ℂ) = (Real.sqrt 2 : ℂ) * (c_q * Real.cos α + s_q * Real.sin α) := by
      have hr' := congrArg (fun x : ℝ ↦ (x : ℂ)) hreal
      simpa [α] using hr'
    rw [hreal_c, hconj, hzq, hωp, hωn, Complex.exp_mul_I, Complex.exp_mul_I]
    push_cast
    rw [Complex.cos_neg, Complex.sin_neg, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    have hrt2 : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
      rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
    have hne2 : (Real.sqrt 2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
    field_simp [hne2]
    rw [hrt2]
    ring_nf
    rw [Complex.I_sq]
    ring
  have hnorm_z : ∀ c_q s_q : ℝ,
      ‖((c_q - Complex.I * s_q) / Real.sqrt 2 : ℂ)‖ ^ 2 = (c_q ^ 2 + s_q ^ 2) / 2 :=
    fun c_q s_q ↦ by
    rw [norm_div, div_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs,
      Real.sq_sqrt (by norm_num)]
    have hnum : ‖(c_q : ℂ) - Complex.I * (s_q : ℂ)‖ ^ 2 = c_q ^ 2 + s_q ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp [Complex.mul_re, Complex.mul_im]; ring
    rw [hnum]
  by_cases hex2 : ∃ r₁ : Fin n, F.repr ψ r₁ ≠ 0 ∧ SimpleGraph.cycleFourierFreq n r₁ ≠ j.val
  · obtain ⟨r₁, hr₁, hr₁_ne⟩ := hex2
    obtain ⟨hk1, hk2, hcl⟩ := hfreq_class r₁ hr₁
    have hjk_dvd : n ∣ j.val ^ 2 + SimpleGraph.cycleFourierFreq n r₁ ^ 2 := by
      rcases hcl with heq | ⟨_, h⟩
      · exact absurd heq hr₁_ne
      · rwa [add_comm] at h
    let k : Fin n := ⟨SimpleGraph.cycleFourierFreq n r₁, by omega⟩
    have hk1' : 1 ≤ k.val := hk1
    have hk2' : 2 * k.val < n := hk2
    have hkj_ne : j ≠ k := fun h ↦ hr₁_ne (congrArg Fin.val h).symm
    have hall : ∀ r : Fin n, F.repr ψ r ≠ 0 →
        SimpleGraph.cycleFourierFreq n r = j.val ∨
          SimpleGraph.cycleFourierFreq n r = k.val := fun r hr ↦ by
      obtain ⟨hf1, hf2, hcl'⟩ := hfreq_class r hr
      rcases hcl' with heq | ⟨_, hdvd⟩
      · exact Or.inl heq
      · right
        have : Fact n.Prime := ⟨hn⟩
        have hsq : ((SimpleGraph.cycleFourierFreq n r : ZMod n)) ^ 2 = ((k.val : ZMod n)) ^ 2 := by
          have h1 :
              ((SimpleGraph.cycleFourierFreq n r : ZMod n)) ^ 2 + (j.val : ZMod n) ^ 2 = 0 := by
            have := (ZMod.natCast_eq_zero_iff _ n).mpr hdvd; simpa using this
          have h2 : (k.val : ZMod n) ^ 2 + (j.val : ZMod n) ^ 2 = 0 := by
            have := (ZMod.natCast_eq_zero_iff _ n).mpr hjk_dvd
            dsimp [k]; simpa [add_comm] using this
          linear_combination h1 - h2
        rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with hpos | hneg
        · have hsub : (n : ℤ) ∣ (SimpleGraph.cycleFourierFreq n r : ℤ) - (k.val : ℤ) :=
            (ZMod.intCast_zmod_eq_zero_iff_dvd _ n).mp (by push_cast; exact sub_eq_zero.mpr hpos)
          obtain ⟨q, hq⟩ := hsub
          have hq0 : q = 0 := by
            by_contra hq0; rcases lt_or_gt_of_ne hq0 with _ | _ <;> nlinarith [k.isLt]
          subst hq0; omega
        · exfalso
          have hadd : (n : ℤ) ∣ (SimpleGraph.cycleFourierFreq n r : ℤ) + (k.val : ℤ) :=
            (ZMod.intCast_zmod_eq_zero_iff_dvd _ n).mp
              (by push_cast; exact add_eq_zero_iff_eq_neg.mpr hneg)
          obtain ⟨q, hq⟩ := hadd
          have hpos_sum : 0 < (SimpleGraph.cycleFourierFreq n r : ℤ) + (k.val : ℤ) := by
            exact_mod_cast (by omega : 0 < SimpleGraph.cycleFourierFreq n r + k.val)
          have hlt_sum : (SimpleGraph.cycleFourierFreq n r : ℤ) + (k.val : ℤ) < (n : ℤ) := by
            exact_mod_cast (by omega : SimpleGraph.cycleFourierFreq n r + k.val < n)
          rcases le_or_gt q 0 with hq0 | hq1 <;> nlinarith
    let j' : Fin n := ⟨n - j.val, Nat.sub_lt hn.pos hj1⟩
    let k' : Fin n := ⟨n - k.val, Nat.sub_lt hn.pos hk1'⟩
    let cj := F.repr ψ j; let sj := F.repr ψ j'
    let ck := F.repr ψ k; let sk := F.repr ψ k'
    have hjk_val : j.val ≠ k.val := fun h ↦ hkj_ne (Fin.ext h)
    have hj_ne_j' : j ≠ j' := fun h ↦ by
      have hv := congrArg Fin.val h; change j.val = n - j.val at hv; omega
    have hk_ne_k' : k ≠ k' := fun h ↦ by
      have hv := congrArg Fin.val h; change k.val = n - k.val at hv; omega
    have hj_ne_k' : j ≠ k' := fun h ↦ by
      have hv := congrArg Fin.val h; change j.val = n - k.val at hv; omega
    have hj'_ne_k : j' ≠ k := fun h ↦ by
      have hv := congrArg Fin.val h; change n - j.val = k.val at hv; omega
    have hj'_ne_k' : j' ≠ k' := fun h ↦ by
      have hv := congrArg Fin.val h; change n - j.val = n - k.val at hv; omega
    have hmem_S4 : ∀ r : Fin n, F.repr ψ r ≠ 0 → r = j ∨ r = j' ∨ r = k ∨ r = k' := by
      intro r hr
      rcases hall r hr with hj_eq | hk_eq
      · rw [SimpleGraph.cycleFourierFreq_apply] at hj_eq
        split_ifs at hj_eq
        · exact Or.inl (Fin.ext hj_eq)
        · right; left; exact Fin.ext (by dsimp [j']; omega)
      · rw [SimpleGraph.cycleFourierFreq_apply] at hk_eq
        split_ifs at hk_eq
        · right; right; left; exact Fin.ext hk_eq
        · right; right; right; exact Fin.ext (by dsimp [k']; omega)
    have hsum_4 : ∀ (g : Fin n → ℝ) (hg : ∀ r, r ∉ ({j, j', k, k'} : Finset (Fin n)) → g r = 0),
        ∑ r : Fin n, g r = g j + g j' + g k + g k' := fun g hg ↦ by
      rw [← Finset.sum_subset (Finset.subset_univ ({j, j', k, k'} : Finset (Fin n)))
        (fun r _ hr ↦ hg r hr)]
      rw [Finset.sum_insert (by simp [hj_ne_j', hkj_ne, hj_ne_k']),
        Finset.sum_insert (by simp [hj'_ne_k, hj'_ne_k']), Finset.sum_pair hk_ne_k']
      ring
    have hnorm_sq_repr : cj ^ 2 + sj ^ 2 + ck ^ 2 + sk ^ 2 = 1 := by
      have hsum : ∑ r : Fin n, (F.repr ψ r) ^ 2 = 1 := by
        have h := EuclideanSpace.norm_sq_eq (F.repr ψ)
        rw [LinearIsometryEquiv.norm_map, hψ_norm, one_pow] at h
        simpa [Real.norm_eq_abs, sq_abs] using h.symm
      rw [← hsum]
      symm
      exact hsum_4 (fun r ↦ (F.repr ψ r) ^ 2) fun r hr ↦ by
        have hz : F.repr ψ r = 0 := by_contra fun hnz ↦ hr <| by
          rcases hmem_S4 r hnz with rfl | rfl | rfl | rfl <;> simp
        rw [hz, sq, zero_mul]
    let zj : ℂ := ((cj - Complex.I * sj) / Real.sqrt 2 : ℂ)
    let zk : ℂ := ((ck - Complex.I * sk) / Real.sqrt 2 : ℂ)
    refine ⟨j, k, hj1, hj2, hk1', hk2', hkj_ne, zj, zk, Or.inr hjk_dvd, ?_, ?_⟩
    · rw [hnorm_z cj sj, hnorm_z ck sk]; linarith
    · intro v
      have hrepr := congrFun (congrArg WithLp.ofLp (F.sum_repr' ψ)) v
      simp only [WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
        ← F.repr_apply_apply] at hrepr
      rw [hsum_4 (fun r ↦ F.repr ψ r * F r v) fun r hr ↦ by
        have hz : F.repr ψ r = 0 := by_contra fun hnz ↦ hr <| by
          rcases hmem_S4 r hnz with rfl | rfl | rfl | rfl <;> simp
        rw [hz, zero_mul]] at hrepr
      have h1 := hcos_sin j.val hj1 hj2 cj sj zj v rfl
      have h2 := hcos_sin k.val hk1' hk2' ck sk zk v rfl
      have hjf1 : (⟨j.val, by omega⟩ : Fin n) = j := Fin.ext rfl
      have hjf2 : (⟨n - j.val, by omega⟩ : Fin n) = j' := Fin.ext rfl
      have hkf1 : (⟨k.val, by omega⟩ : Fin n) = k := Fin.ext rfl
      have hkf2 : (⟨n - k.val, by omega⟩ : Fin n) = k' := Fin.ext rfl
      rw [hjf1, hjf2] at h1; rw [hkf1, hkf2] at h2
      rw [← hrepr]; push_cast
      linear_combination h1 + h2
  · push Not at hex2
    let j' : Fin n := ⟨n - j.val, Nat.sub_lt hn.pos hj1⟩
    let cj := F.repr ψ j; let sj := F.repr ψ j'
    have hj_ne : j ≠ j' := fun h ↦ by
      have := congrArg Fin.val h; change j.val = n - j.val at this; omega
    have hmem_S2 : ∀ r : Fin n, F.repr ψ r ≠ 0 → r = j ∨ r = j' := fun r hr ↦ by
      have hj_eq := hex2 r hr
      rw [SimpleGraph.cycleFourierFreq_apply] at hj_eq
      split_ifs at hj_eq
      · exact Or.inl (Fin.ext hj_eq)
      · exact Or.inr (Fin.ext (by dsimp [j']; omega))
    have hnorm_sq : cj ^ 2 + sj ^ 2 = 1 := by
      have hsum : ∑ r : Fin n, (F.repr ψ r) ^ 2 = 1 := by
        have h := EuclideanSpace.norm_sq_eq (F.repr ψ)
        rw [LinearIsometryEquiv.norm_map, hψ_norm, one_pow] at h
        simpa [Real.norm_eq_abs, sq_abs] using h.symm
      rw [← hsum]
      have hsub : ∀ r ∈ Finset.univ, r ∉ ({j, j'} : Finset (Fin n)) → (F.repr ψ r) ^ 2 = 0 :=
        fun r _ hr ↦ by
          have hz : F.repr ψ r = 0 := by_contra fun hnz ↦ hr <| by
            rcases hmem_S2 r hnz with rfl | rfl <;> simp
          rw [hz, sq, zero_mul]
      rw [← Finset.sum_subset (Finset.subset_univ ({j, j'} : Finset (Fin n))) hsub,
        Finset.sum_pair hj_ne]
    let k0 : ℕ := if j.val = 1 then 2 else 1
    let k : Fin n := ⟨k0, by dsimp [k0]; split_ifs <;> omega⟩
    have hkj_ne : j ≠ k := fun h ↦ by
      have := congrArg Fin.val h; dsimp [k, k0] at this; split_ifs at this <;> omega
    have hk1 : 1 ≤ k.val := by dsimp [k, k0]; split_ifs <;> omega
    have hk2 : 2 * k.val < n := by dsimp [k, k0]; split_ifs <;> omega
    let zj : ℂ := ((cj - Complex.I * sj) / Real.sqrt 2 : ℂ)
    refine ⟨j, k, hj1, hj2, hk1, hk2, hkj_ne, zj, 0, Or.inl rfl, ?_, ?_⟩
    · rw [norm_zero, zero_pow (by decide), add_zero, hnorm_z cj sj, hnorm_sq, one_div]
    · intro v
      have hrepr := congrFun (congrArg WithLp.ofLp (F.sum_repr' ψ)) v
      simp only [WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
        ← F.repr_apply_apply] at hrepr
      have hsub : ∀ r ∈ Finset.univ, r ∉ ({j, j'} : Finset (Fin n)) →
          F.repr ψ r * F r v = 0 := fun r _ hr ↦ by
        have hz : F.repr ψ r = 0 := by_contra fun hnz ↦ hr <| by
          rcases hmem_S2 r hnz with rfl | rfl <;> simp
        rw [hz, zero_mul]
      rw [← Finset.sum_subset (Finset.subset_univ ({j, j'} : Finset (Fin n))) hsub,
        Finset.sum_pair hj_ne] at hrepr
      have h1 := hcos_sin j.val hj1 hj2 cj sj zj v rfl
      have hjf1 : (⟨j.val, by omega⟩ : Fin n) = j := Fin.ext rfl
      have hjf2 : (⟨n - j.val, by omega⟩ : Fin n) = j' := Fin.ext rfl
      rw [hjf1, hjf2] at h1
      rw [← hrepr]; push_cast
      calc (Real.sqrt n : ℂ) * ((F.repr ψ j : ℂ) * (F j v : ℂ) +
              (F.repr ψ j' : ℂ) * (F j' v : ℂ))
          = (Real.sqrt n : ℂ) * ((cj : ℂ) * (F j v : ℂ) + (sj : ℂ) * (F j' v : ℂ)) := rfl
        _ = zj * complexFourierOmega n ^ ((j.val : ℤ) * (v.val : ℤ)) +
              starRingEnd ℂ zj * complexFourierOmega n ^ (-((j.val : ℤ) * (v.val : ℤ))) := h1
        _ = _ := by simp only [zero_mul, map_zero, add_zero]

private lemma parseval_trig_fourth_moment {n : ℕ} (hn : n.Prime) (hn7 : 7 ≤ n)
    {j k : Fin n} (hj1 : 1 ≤ j.val) (hk1 : 1 ≤ k.val)
    (zj zk : ℂ) (hrel : zk = 0 ∨ n ∣ j.val ^ 2 + k.val ^ 2)
    (hsum_norm : ‖zj‖ ^ 2 + ‖zk‖ ^ 2 = (1 / 2 : ℝ))
    (X : Fin n → ℝ)
    (hX : ∀ v : Fin n, (X v : ℂ) =
      ((zj * (complexFourierOmega n) ^ ((j.val : ℤ) * (v.val : ℤ)) +
        starRingEnd ℂ zj * (complexFourierOmega n) ^ (-((j.val : ℤ) * (v.val : ℤ)))) +
       (zk * (complexFourierOmega n) ^ ((k.val : ℤ) * (v.val : ℤ)) +
        starRingEnd ℂ zk * (complexFourierOmega n) ^ (-((k.val : ℤ) * (v.val : ℤ))))) ^ 2) :
    (1 / 2 : ℝ) ≤ (1 / (n : ℝ)) * ∑ v : Fin n, (X v - 1) ^ 2 ∧
    ∀ v : Fin n, 0 ≤ X v ∧ X v ≤ 4 := by
  have : NeZero n := ⟨hn.ne_zero⟩
  have : Fact n.Prime := ⟨hn⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn.pos
  let ω := complexFourierOmega n
  have hω : IsPrimitiveRoot ω n := isPrimitiveRoot_complexFourierOmega hn.ne_zero
  have hωn : ω ^ n = 1 := hω.pow_eq_one
  have hω_ne : ω ≠ 0 := complexFourierOmega_ne_zero n
  have hsum_char : ∀ r : ZMod n,
      ∑ v : Fin n, ω ^ ((r.val : ℤ) * (v.val : ℤ)) = if r = 0 then (n : ℂ) else 0 := fun r ↦ by
    by_cases hr : r = 0
    · subst hr; simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    · simp only [ite_eq_right hr]
      have hgeom : ∑ v : Fin n, (ω ^ r.val) ^ (v.val) = 0 := by
        rw [Fin.sum_univ_eq_sum_range (fun v ↦ (ω ^ r.val) ^ v)]
        have hr_pos : 0 < r.val := Nat.pos_of_ne_zero fun h0 ↦ hr <| by
          have := ZMod.natCast_zmod_val r; rw [h0, Nat.cast_zero] at this; exact this.symm
        have hne1 : ω ^ r.val ≠ 1 := hω.pow_ne_one_of_pos_of_lt hr_pos.ne' (ZMod.val_lt r)
        have hpow : (ω ^ r.val) ^ n = 1 := by rw [← pow_mul, mul_comm, pow_mul, hωn, one_pow]
        rw [geom_sum_eq hne1, hpow, sub_self, zero_div]
      rw [← hgeom]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      rw [zpow_mul, zpow_natCast, zpow_natCast]
  have hX_bnd : ∀ v : Fin n, 0 ≤ X v ∧ X v ≤ 4 := fun v ↦ by
    let ψ_v : ℂ := (zj * ω ^ ((j.val : ℤ) * (v.val : ℤ)) +
        starRingEnd ℂ zj * ω ^ (-((j.val : ℤ) * (v.val : ℤ)))) +
      (zk * ω ^ ((k.val : ℤ) * (v.val : ℤ)) +
        starRingEnd ℂ zk * ω ^ (-((k.val : ℤ) * (v.val : ℤ))))
    have hstar_ω : ∀ e : ℤ, starRingEnd ℂ (ω ^ e) = ω ^ (-e) := fun e ↦ by
      rw [map_zpow₀, ← Complex.star_def]
      have hconj : star ω = ω⁻¹ := eq_inv_of_mul_eq_one_left (star_complexFourierOmega_mul_self n)
      rw [hconj, inv_zpow, zpow_neg]
    have hre_z : ∀ (z : ℂ) (e : ℤ),
        z * ω ^ e + starRingEnd ℂ z * ω ^ (-e) = 2 * ((z * ω ^ e).re : ℂ) := fun z e ↦ by
      rw [← hstar_ω e, ← map_mul, Complex.add_conj]; push_cast; ring
    have hψ_real : ∃ r : ℝ, ψ_v = (r : ℂ) := by
      dsimp [ψ_v]; rw [hre_z zj _, hre_z zk _]
      refine ⟨2 * (zj * ω ^ ((j.val : ℤ) * (v.val : ℤ))).re +
        2 * (zk * ω ^ ((k.val : ℤ) * (v.val : ℤ))).re, ?_⟩
      push_cast; ring
    obtain ⟨r, hr⟩ := hψ_real
    have hX_eq : X v = r ^ 2 := by
      have hc : (X v : ℂ) = ((r ^ 2 : ℝ) : ℂ) := by
        rw [hX v]; change ψ_v ^ 2 = _; rw [hr]; push_cast; rfl
      exact Complex.ofReal_injective hc
    have hnorm_ω : ∀ e : ℤ, ‖ω ^ e‖ = 1 := fun e ↦ by
      rw [norm_zpow, norm_complexFourierOmega, one_zpow]
    have hr_abs : |r| ≤ 2 * (‖zj‖ + ‖zk‖) := by
      have hnorm_r : |r| = ‖(r : ℂ)‖ := (Complex.norm_real r).symm
      rw [hnorm_r, ← hr]; dsimp [ψ_v]
      calc ‖(zj * ω ^ ((j.val : ℤ) * (v.val : ℤ)) +
              starRingEnd ℂ zj * ω ^ (-((j.val : ℤ) * (v.val : ℤ)))) +
            (zk * ω ^ ((k.val : ℤ) * (v.val : ℤ)) +
              starRingEnd ℂ zk * ω ^ (-((k.val : ℤ) * (v.val : ℤ))))‖
          ≤ (‖zj * ω ^ ((j.val : ℤ) * (v.val : ℤ))‖ +
              ‖starRingEnd ℂ zj * ω ^ (-((j.val : ℤ) * (v.val : ℤ)))‖) +
            (‖zk * ω ^ ((k.val : ℤ) * (v.val : ℤ))‖ +
              ‖starRingEnd ℂ zk * ω ^ (-((k.val : ℤ) * (v.val : ℤ)))‖) := by
              refine (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) (norm_add_le _ _))
        _ = 2 * (‖zj‖ + ‖zk‖) := by
              simp only [norm_mul, hnorm_ω, mul_one, Complex.norm_conj]; ring
    have hr_sq : r ^ 2 ≤ 4 := by
      calc r ^ 2 = |r| ^ 2 := (sq_abs r).symm
        _ ≤ (2 * (‖zj‖ + ‖zk‖)) ^ 2 := by gcongr
        _ = 4 * (‖zj‖ + ‖zk‖) ^ 2 := by ring
        _ ≤ 4 * (2 * (‖zj‖ ^ 2 + ‖zk‖ ^ 2)) := by nlinarith [sq_nonneg (‖zj‖ - ‖zk‖)]
        _ = 4 := by linarith
    exact ⟨hX_eq ▸ sq_nonneg r, hX_eq ▸ hr_sq⟩
  have hω_zpow_zmod : ∀ (a : ℤ) (v : Fin n),
      ω ^ (a * (v.val : ℤ)) = ω ^ (((a : ZMod n).val : ℤ) * (v.val : ℤ)) := fun a v ↦ by
    obtain ⟨q, hq⟩ : (n : ℤ) ∣ a - ((a : ZMod n).val : ℤ) := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast; simp
    have heq : a = ((a : ZMod n).val : ℤ) + (n : ℤ) * q := by linarith
    have hexp : a * (v.val : ℤ) =
        ((a : ZMod n).val : ℤ) * (v.val : ℤ) + (q * (v.val : ℤ)) * (n : ℤ) := by
      conv_lhs => rw [heq]
      ring
    calc ω ^ (a * (v.val : ℤ))
        = ω ^ (((a : ZMod n).val : ℤ) * (v.val : ℤ) + (q * (v.val : ℤ)) * (n : ℤ)) := by
            rw [hexp]
      _ = ω ^ (((a : ZMod n).val : ℤ) * (v.val : ℤ)) *
            (ω ^ (n : ℤ)) ^ (q * (v.val : ℤ)) := by
            rw [zpow_add₀ hω_ne]; congr 1; rw [mul_comm (q * (v.val : ℤ)) (n : ℤ), zpow_mul]
      _ = ω ^ (((a : ZMod n).val : ℤ) * (v.val : ℤ)) := by
            rw [zpow_natCast, hωn, one_zpow, mul_one]
  have hparseval : ∀ {m : ℕ} (r : Fin m → ZMod n) (hr_inj : Function.Injective r)
      (c : Fin m → ℂ) (f : Fin n → ℝ)
      (hf : ∀ v : Fin n, (f v : ℂ) = ∑ t : Fin m, c t * ω ^ (((r t).val : ℤ) * (v.val : ℤ))),
      ∑ v : Fin n, f v ^ 2 = (n : ℝ) * ∑ t : Fin m, ‖c t‖ ^ 2 := by
    intro m r hr_inj c f hf
    have hconj_sum : ∀ v : Fin n, (f v : ℂ) =
        ∑ t : Fin m, starRingEnd ℂ (c t) * ω ^ ((-((r t).val : ℤ)) * (v.val : ℤ)) := fun v ↦ by
      have hre := congrArg (starRingEnd ℂ) (hf v)
      rw [Complex.conj_ofReal, map_sum] at hre
      rw [hre]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      rw [map_mul, map_zpow₀]
      congr 1
      have hconj : starRingEnd ℂ ω = ω⁻¹ :=
        eq_inv_of_mul_eq_one_left (starRingEnd_complexFourierOmega_mul_self n)
      rw [hconj, inv_zpow, ← zpow_neg, neg_mul]
    have hC : ((∑ v : Fin n, f v ^ 2 : ℝ) : ℂ) =
        ((n : ℝ) * ∑ t : Fin m, ‖c t‖ ^ 2 : ℝ) := by
      push_cast
      calc ∑ v : Fin n, (f v : ℂ) ^ 2
          = ∑ v : Fin n, (∑ s : Fin m, c s * ω ^ (((r s).val : ℤ) * (v.val : ℤ))) *
              (∑ t : Fin m, starRingEnd ℂ (c t) * ω ^ ((-((r t).val : ℤ)) * (v.val : ℤ))) := by
              refine Finset.sum_congr rfl fun v _ ↦ by rw [sq, ← hf v, ← hconj_sum v]
        _ = ∑ s : Fin m, ∑ t : Fin m, c s * starRingEnd ℂ (c t) *
              ∑ v : Fin n, ω ^ ((((r s - r t).val : ℤ)) * (v.val : ℤ)) := by
              simp_rw [Finset.sum_mul, Finset.mul_sum]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun s _ ↦ ?_
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun t _ ↦ ?_
              refine Finset.sum_congr rfl fun v _ ↦ ?_
              have he : ω ^ (((r s).val : ℤ) * (v.val : ℤ)) *
                  ω ^ ((-((r t).val : ℤ)) * (v.val : ℤ)) =
                  ω ^ (((r s - r t).val : ℤ) * (v.val : ℤ)) := by
                rw [← zpow_add₀ hω_ne, ← add_mul, hω_zpow_zmod]
                congr 2; simp [sub_eq_add_neg]
              calc c s * ω ^ (((r s).val : ℤ) * (v.val : ℤ)) *
                    (starRingEnd ℂ (c t) * ω ^ ((-((r t).val : ℤ)) * (v.val : ℤ)))
                  = c s * starRingEnd ℂ (c t) * (ω ^ (((r s).val : ℤ) * (v.val : ℤ)) *
                      ω ^ ((-((r t).val : ℤ)) * (v.val : ℤ))) := by ring
                _ = _ := by rw [he]
        _ = ∑ s : Fin m, ∑ t : Fin m, c s * starRingEnd ℂ (c t) *
              (if r s - r t = 0 then (n : ℂ) else 0) := by
              refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun t _ ↦ by
                rw [hsum_char (r s - r t)]
        _ = ∑ s : Fin m, c s * starRingEnd ℂ (c s) * (n : ℂ) := by
              refine Finset.sum_congr rfl fun s _ ↦ ?_
              calc ∑ t : Fin m, c s * starRingEnd ℂ (c t) *
                      (if r s - r t = 0 then (n : ℂ) else 0)
                  = c s * starRingEnd ℂ (c s) * (if r s - r s = 0 then (n : ℂ) else 0) := by
                      refine Finset.sum_eq_single s (fun t _ hts ↦ ?_)
                        (fun h ↦ absurd (Finset.mem_univ _) h)
                      have hne : r s - r t ≠ 0 := fun h0 ↦ hts (hr_inj (sub_eq_zero.mp h0)).symm
                      rw [ite_eq_right hne, mul_zero]
                _ = c s * starRingEnd ℂ (c s) * (n : ℂ) := by simp
        _ = (n : ℂ) * ∑ t : Fin m, ((‖c t‖ : ℂ) ^ 2) := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun t _ ↦ ?_
              rw [Complex.mul_conj', mul_comm]
    exact Complex.ofReal_injective hC
  have hz_norm_sq : ∀ z : ℂ, z * starRingEnd ℂ z = ((‖z‖ ^ 2 : ℝ) : ℂ) := fun z ↦ by
    simpa using Complex.mul_conj' z
  have h4_ne_zmod : (4 : ZMod n) ≠ 0 := by
    simpa using zmod_natCast_ne_zero_of_pos_lt (n := n) (t := 4) (by decide) (by omega)
  rcases hrel with rfl | hjk_dvd
  · have hnorm_zj : ‖zj‖ ^ 2 = 1 / 2 := by simpa using hsum_norm
    let zj_bar := starRingEnd ℂ zj
    let zj_zmod : ZMod n := (j.val : ZMod n)
    have hzj_ne0 : zj_zmod ≠ 0 := zmod_natCast_ne_zero_of_pos_lt hj1 j.isLt
    let r2 : Fin 2 → ZMod n := ![2 * zj_zmod, -(2 * zj_zmod)]
    have hr2_inj : Function.Injective r2 := fun a b hab ↦ by
      fin_cases a <;> fin_cases b <;> dsimp [r2] at hab
      · rfl
      · exfalso
        have h4 : (4 : ZMod n) * zj_zmod = 0 := by linear_combination hab
        exact hzj_ne0 ((mul_eq_zero.mp h4).resolve_left h4_ne_zmod)
      · exfalso
        have h4 : (4 : ZMod n) * zj_zmod = 0 := by linear_combination -hab
        exact hzj_ne0 ((mul_eq_zero.mp h4).resolve_left h4_ne_zmod)
      · rfl
    let c2 : Fin 2 → ℂ := ![zj ^ 2, zj_bar ^ 2]
    have hX_exp : ∀ v : Fin n, ((X v - 1 : ℝ) : ℂ) =
        ∑ t : Fin 2, c2 t * ω ^ (((r2 t).val : ℤ) * (v.val : ℤ)) := fun v ↦ by
      have hv := hX v
      simp only [zero_mul, zpow_neg, map_zero, add_zero] at hv
      have hω1 : (ω ^ ((j.val : ℤ) * (v.val : ℤ))) ^ 2 =
          ω ^ (((((2 * zj_zmod : ZMod n).val : ℤ))) * (v.val : ℤ)) := by
        rw [← zpow_natCast, ← zpow_mul, show ((j.val : ℤ) * (v.val : ℤ)) * (2 : ℕ) =
          (2 * (j.val : ℤ)) * (v.val : ℤ) by push_cast; ring, hω_zpow_zmod]
        congr 1; push_cast [zj_zmod]; ring
      have hω2 : (ω ^ (-((j.val : ℤ) * (v.val : ℤ)))) ^ 2 =
          ω ^ ((((((-(2 * zj_zmod) : ZMod n).val : ℤ))) * (v.val : ℤ))) := by
        rw [← zpow_natCast, ← zpow_mul, show (-((j.val : ℤ) * (v.val : ℤ))) * (2 : ℕ) =
          (-(2 * (j.val : ℤ))) * (v.val : ℤ) by push_cast; ring, hω_zpow_zmod]
        congr 1; push_cast [zj_zmod]; ring
      have hmid : zj * ω ^ ((j.val : ℤ) * (v.val : ℤ)) *
            (zj_bar * ω ^ (-((j.val : ℤ) * (v.val : ℤ)))) = ((1 / 2 : ℝ) : ℂ) := by
        calc zj * ω ^ ((j.val : ℤ) * (v.val : ℤ)) *
              (zj_bar * ω ^ (-((j.val : ℤ) * (v.val : ℤ))))
            = (zj * zj_bar) * (ω ^ ((j.val : ℤ) * (v.val : ℤ)) *
                ω ^ (-((j.val : ℤ) * (v.val : ℤ)))) := by ring
          _ = ((‖zj‖ ^ 2 : ℝ) : ℂ) * 1 := by
                rw [hz_norm_sq zj, ← zpow_add₀ hω_ne, add_neg_cancel, zpow_zero]
          _ = ((1 / 2 : ℝ) : ℂ) := by rw [hnorm_zj, mul_one]
      rw [Complex.ofReal_sub, Complex.ofReal_one, hv]
      simp only [Fin.sum_univ_two, r2, c2, Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [← hω1, ← hω2]
      calc (zj * ω ^ ((j.val : ℤ) * (v.val : ℤ)) +
              zj_bar * (ω ^ ((j.val : ℤ) * (v.val : ℤ)))⁻¹) ^ 2 - 1
          = zj ^ 2 * (ω ^ ((j.val : ℤ) * (v.val : ℤ))) ^ 2 +
              zj_bar ^ 2 * (ω ^ (-((j.val : ℤ) * (v.val : ℤ)))) ^ 2 +
              2 * (zj * ω ^ ((j.val : ℤ) * (v.val : ℤ)) *
                (zj_bar * ω ^ (-((j.val : ℤ) * (v.val : ℤ))))) - 1 := by
              rw [← zpow_neg]; ring
        _ = _ := by rw [hmid]; push_cast; ring
    have hp := hparseval r2 hr2_inj c2 (fun v ↦ X v - 1) hX_exp
    have hnorm_sum : ∑ t : Fin 2, ‖c2 t‖ ^ 2 = 1 / 2 := by
      simp only [Fin.sum_univ_two, c2, Matrix.cons_val_zero, Matrix.cons_val_one,
        norm_pow, zj_bar, Complex.norm_conj]
      rw [show (‖zj‖ ^ 2) ^ 2 = (1 / 2 : ℝ) ^ 2 by rw [hnorm_zj]]
      norm_num
    rw [hp, hnorm_sum, ← mul_assoc, one_div_mul_cancel hn_pos.ne', one_mul]
    exact ⟨le_rfl, hX_bnd⟩
  · obtain ⟨_, _, _, _, hcard8, _⟩ :=
      zmod_sq_eq_neg_distinct_freqs hn hn7 hj1 hk1 hjk_dvd
    let zj_zmod : ZMod n := (j.val : ZMod n)
    let zk_zmod : ZMod n := (k.val : ZMod n)
    let zj_bar := starRingEnd ℂ zj
    let zk_bar := starRingEnd ℂ zk
    let r8 : Fin 8 → ZMod n :=
      ![2 * zj_zmod, -(2 * zj_zmod), 2 * zk_zmod, -(2 * zk_zmod),
        zj_zmod + zk_zmod, -(zj_zmod + zk_zmod), zj_zmod - zk_zmod, -(zj_zmod - zk_zmod)]
    have hS8_eq : ({2 * zj_zmod, -(2 * zj_zmod), 2 * zk_zmod, -(2 * zk_zmod),
        zj_zmod + zk_zmod, -(zj_zmod + zk_zmod), zj_zmod - zk_zmod,
        -(zj_zmod - zk_zmod)} : Finset (ZMod n)) = Finset.univ.image r8 := by
      ext z
      simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_image, Finset.mem_univ,
        true_and, Fin.exists_fin_succ, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_succ,
        IsEmpty.exists_iff, or_false, r8]
      constructor <;> rintro (h | h | h | h | h | h | h | h) <;>
        first | exact Or.inl h.symm | exact Or.inr (Or.inl h.symm) |
          exact Or.inr (Or.inr (Or.inl h.symm)) |
          exact Or.inr (Or.inr (Or.inr (Or.inl h.symm))) |
          exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h.symm)))) |
          exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h.symm))))) |
          exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h.symm)))))) |
          exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h.symm))))))
    have hr8_inj : Function.Injective r8 := by
      have hcard_img : (Finset.univ.image r8).card = (Finset.univ : Finset (Fin 8)).card := by
        rw [← hS8_eq, hcard8, Finset.card_fin]
      exact fun a b hab ↦ Finset.card_image_iff.mp hcard_img
        (Finset.mem_univ a) (Finset.mem_univ b) hab
    let c8 : Fin 8 → ℂ :=
      ![zj ^ 2, zj_bar ^ 2, zk ^ 2, zk_bar ^ 2,
        2 * zj * zk, 2 * zj_bar * zk_bar, 2 * zj * zk_bar, 2 * zj_bar * zk]
    have hX_exp : ∀ v : Fin n, ((X v - 1 : ℝ) : ℂ) =
        ∑ t : Fin 8, c8 t * ω ^ (((r8 t).val : ℤ) * (v.val : ℤ)) := fun v ↦ by
      let ej := ω ^ ((j.val : ℤ) * (v.val : ℤ))
      let ej' := ω ^ (-((j.val : ℤ) * (v.val : ℤ)))
      let ek := ω ^ ((k.val : ℤ) * (v.val : ℤ))
      let ek' := ω ^ (-((k.val : ℤ) * (v.val : ℤ)))
      have hej : ej * ej' = 1 := by
        dsimp [ej, ej']; rw [← zpow_add₀ hω_ne, add_neg_cancel, zpow_zero]
      have hek : ek * ek' = 1 := by
        dsimp [ek, ek']; rw [← zpow_add₀ hω_ne, add_neg_cancel, zpow_zero]
      have hconst : (2 : ℂ) * (zj * zj_bar) + (2 : ℂ) * (zk * zk_bar) = 1 := by
        rw [hz_norm_sq zj, hz_norm_sq zk]
        norm_cast; linarith
      have hw0 : ej ^ 2 = ω ^ (((r8 0).val : ℤ) * (v.val : ℤ)) := by
        dsimp [ej, r8]; rw [← zpow_natCast, ← zpow_mul,
          show ((j.val : ℤ) * (v.val : ℤ)) * (2 : ℕ) = (2 * (j.val : ℤ)) * (v.val : ℤ) by
            push_cast; ring, hω_zpow_zmod]
        congr 1; push_cast [zj_zmod]; ring
      have hw1 : ej' ^ 2 = ω ^ (((r8 1).val : ℤ) * (v.val : ℤ)) := by
        dsimp [ej', r8]; rw [← zpow_natCast, ← zpow_mul,
          show (-((j.val : ℤ) * (v.val : ℤ))) * (2 : ℕ) = (-(2 * (j.val : ℤ))) * (v.val : ℤ) by
            push_cast; ring, hω_zpow_zmod]
        congr 1; push_cast [zj_zmod]; ring
      have hw2 : ek ^ 2 = ω ^ (((r8 2).val : ℤ) * (v.val : ℤ)) := by
        dsimp [ek, r8]; rw [← zpow_natCast, ← zpow_mul,
          show ((k.val : ℤ) * (v.val : ℤ)) * (2 : ℕ) = (2 * (k.val : ℤ)) * (v.val : ℤ) by
            push_cast; ring, hω_zpow_zmod]
        congr 1; push_cast [zk_zmod]; ring
      have hw3 : ek' ^ 2 = ω ^ (((r8 3).val : ℤ) * (v.val : ℤ)) := by
        dsimp [ek', r8]; rw [← zpow_natCast, ← zpow_mul,
          show (-((k.val : ℤ) * (v.val : ℤ))) * (2 : ℕ) = (-(2 * (k.val : ℤ))) * (v.val : ℤ) by
            push_cast; ring, hω_zpow_zmod]
        congr 1; push_cast [zk_zmod]; ring
      have hw4 : ej * ek = ω ^ (((r8 4).val : ℤ) * (v.val : ℤ)) := by
        dsimp [ej, ek, r8]; rw [← zpow_add₀ hω_ne,
          show (j.val : ℤ) * (v.val : ℤ) + (k.val : ℤ) * (v.val : ℤ) =
            ((j.val : ℤ) + (k.val : ℤ)) * (v.val : ℤ) by ring, hω_zpow_zmod]
        congr 1; push_cast [zj_zmod, zk_zmod]; ring
      have hw5 : ej' * ek' = ω ^ (((r8 5).val : ℤ) * (v.val : ℤ)) := by
        dsimp [ej', ek', r8]; rw [← zpow_add₀ hω_ne,
          show -((j.val : ℤ) * (v.val : ℤ)) + -((k.val : ℤ) * (v.val : ℤ)) =
            (-((j.val : ℤ) + (k.val : ℤ))) * (v.val : ℤ) by ring, hω_zpow_zmod]
        congr 1; push_cast [zj_zmod, zk_zmod]; ring
      have hw6 : ej * ek' = ω ^ (((r8 6).val : ℤ) * (v.val : ℤ)) := by
        dsimp [ej, ek', r8]; rw [← zpow_add₀ hω_ne,
          show (j.val : ℤ) * (v.val : ℤ) + -((k.val : ℤ) * (v.val : ℤ)) =
            ((j.val : ℤ) - (k.val : ℤ)) * (v.val : ℤ) by ring, hω_zpow_zmod]
        congr 1; push_cast [zj_zmod, zk_zmod]; ring
      have hw7 : ej' * ek = ω ^ (((r8 7).val : ℤ) * (v.val : ℤ)) := by
        dsimp [ej', ek, r8]; rw [← zpow_add₀ hω_ne,
          show -((j.val : ℤ) * (v.val : ℤ)) + (k.val : ℤ) * (v.val : ℤ) =
            (-((j.val : ℤ) - (k.val : ℤ))) * (v.val : ℤ) by ring, hω_zpow_zmod]
        congr 1; push_cast [zj_zmod, zk_zmod]; ring
      rw [Complex.ofReal_sub, Complex.ofReal_one, hX v]
      change ((zj * ej + zj_bar * ej') + (zk * ek + zk_bar * ek')) ^ 2 - 1 = _
      rw [Fin.sum_univ_eight]
      simp only [c8, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      rw [← hw0, ← hw1, ← hw2, ← hw3, ← hw4, ← hw5, ← hw6, ← hw7]
      calc ((zj * ej + zj_bar * ej') + (zk * ek + zk_bar * ek')) ^ 2 - 1
          = zj ^ 2 * ej ^ 2 + zj_bar ^ 2 * ej' ^ 2 + zk ^ 2 * ek ^ 2 + zk_bar ^ 2 * ek' ^ 2 +
              (2 * zj * zk) * (ej * ek) + (2 * zj_bar * zk_bar) * (ej' * ek') +
              (2 * zj * zk_bar) * (ej * ek') + (2 * zj_bar * zk) * (ej' * ek) +
              (2 * (zj * zj_bar) * (ej * ej') + 2 * (zk * zk_bar) * (ek * ek') - 1) := by ring
        _ = zj ^ 2 * ej ^ 2 + zj_bar ^ 2 * ej' ^ 2 + zk ^ 2 * ek ^ 2 + zk_bar ^ 2 * ek' ^ 2 +
              2 * zj * zk * (ej * ek) + 2 * zj_bar * zk_bar * (ej' * ek') +
              2 * zj * zk_bar * (ej * ek') + 2 * zj_bar * zk * (ej' * ek) := by
              rw [hej, hek, mul_one, mul_one, hconst, sub_self, add_zero]
        _ = _ := by ring
    have hp := hparseval r8 hr8_inj c8 (fun v ↦ X v - 1) hX_exp
    have hnorm_sum : ∑ t : Fin 8, ‖c8 t‖ ^ 2 =
        2 * (‖zj‖ ^ 2) ^ 2 + 2 * (‖zk‖ ^ 2) ^ 2 + 16 * (‖zj‖ ^ 2 * ‖zk‖ ^ 2) := by
      rw [Fin.sum_univ_eight]
      simp only [c8, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        norm_mul, norm_pow, Complex.norm_ofNat, zj_bar, zk_bar, Complex.norm_conj]
      ring
    have hmin : (1 / 2 : ℝ) ≤
        2 * (‖zj‖ ^ 2) ^ 2 + 2 * (‖zk‖ ^ 2) ^ 2 + 16 * (‖zj‖ ^ 2 * ‖zk‖ ^ 2) := by
      let u : ℝ := ‖zj‖ ^ 2
      let w : ℝ := ‖zk‖ ^ 2
      have hu : 0 ≤ u := sq_nonneg _
      have hw : 0 ≤ w := sq_nonneg _
      have hsq : 0 ≤ u * w := mul_nonneg hu hw
      have hid : 2 * u ^ 2 + 2 * w ^ 2 + 16 * (u * w) = 2 * (u + w) ^ 2 + 12 * (u * w) := by ring
      change (1 / 2 : ℝ) ≤ 2 * u ^ 2 + 2 * w ^ 2 + 16 * (u * w)
      rw [hid, hsum_norm]
      linarith
    rw [hp, hnorm_sum, ← mul_assoc, one_div_mul_cancel hn_pos.ne', one_mul]
    exact ⟨hmin, hX_bnd⟩

private lemma exists_subset_card_eq_sum_ge {α : Type*}
    (A : Finset α) {k : ℕ} (hk1 : 1 ≤ k) (hkA : k ≤ A.card) (f : α → ℝ) :
    ∃ T ∈ A.powersetCard k, (k : ℝ) * (∑ x ∈ A, f x) ≤ (A.card : ℝ) * (∑ x ∈ T, f x) := by
  classical
  have hsum_id : ∑ T ∈ A.powersetCard k, ∑ x ∈ T, f x =
      (Nat.choose (A.card - 1) (k - 1) : ℝ) * ∑ x ∈ A, f x := by
    calc ∑ T ∈ A.powersetCard k, ∑ x ∈ T, f x
        = ∑ T ∈ A.powersetCard k, ∑ x ∈ A, (if x ∈ T then f x else 0) := by
            refine Finset.sum_congr rfl fun T hT ↦ ?_
            rw [← Finset.sum_filter, Finset.filter_mem_eq_inter,
              Finset.inter_eq_right.mpr (Finset.mem_powersetCard.mp hT).1]
      _ = ∑ x ∈ A, ∑ T ∈ A.powersetCard k, (if x ∈ T then f x else 0) := Finset.sum_comm
      _ = ∑ x ∈ A, ((Nat.choose (A.card - 1) (k - 1) : ℝ) * f x) := by
            refine Finset.sum_congr rfl fun x hx ↦ ?_
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
            congr 1
            have hcard : ((A.powersetCard k).filter (x ∈ ·)).card =
                Nat.choose (A.card - 1) (k - 1) := by
              have hsub : {x} ⊆ A := Finset.singleton_subset_iff.mpr hx
              have h1 : ({x} : Finset α).card ≤ k := by simpa using hk1
              have hfilt := Finset.card_filter_powersetCard_subset {x} A k hsub h1
              simpa [Finset.singleton_subset_iff] using hfilt
            exact_mod_cast hcard
      _ = (Nat.choose (A.card - 1) (k - 1) : ℝ) * ∑ x ∈ A, f x := by rw [← Finset.mul_sum]
  have hcomb : (A.card : ℝ) * (Nat.choose (A.card - 1) (k - 1) : ℝ) =
      (k : ℝ) * (Nat.choose A.card k : ℝ) := by
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : A.card ≠ 0)
    obtain ⟨r, hr⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    rw [hm, hr]
    exact_mod_cast (Nat.add_one_mul_choose_eq m r).trans (mul_comm _ _)
  have hne : (A.powersetCard k).Nonempty := Finset.powersetCard_nonempty.mpr hkA
  by_contra hnone; push Not at hnone
  have hlt : ∑ T ∈ A.powersetCard k, ((A.card : ℝ) * ∑ x ∈ T, f x) <
      ∑ T ∈ A.powersetCard k, ((k : ℝ) * ∑ x ∈ A, f x) :=
    Finset.sum_lt_sum_of_nonempty hne fun T hT ↦ hnone T hT
  rw [← Finset.mul_sum, hsum_id, Finset.sum_const, Finset.card_powersetCard, nsmul_eq_mul] at hlt
  have heq : (A.card : ℝ) * ((Nat.choose (A.card - 1) (k - 1) : ℝ) * ∑ x ∈ A, f x) =
      ((Nat.choose A.card k : ℝ) * ((k : ℝ) * ∑ x ∈ A, f x)) := by
    calc (A.card : ℝ) * ((Nat.choose (A.card - 1) (k - 1) : ℝ) * ∑ x ∈ A, f x)
        = ((A.card : ℝ) * (Nat.choose (A.card - 1) (k - 1) : ℝ)) * ∑ x ∈ A, f x := by ring
      _ = ((k : ℝ) * (Nat.choose A.card k : ℝ)) * ∑ x ∈ A, f x := by rw [hcomb]
      _ = (Nat.choose A.card k : ℝ) * ((k : ℝ) * ∑ x ∈ A, f x) := by ring
  linarith

private lemma exists_non_equidistributed_subset {n : ℕ} (hn7 : 7 ≤ n)
    (X : Fin n → ℝ) (hsum : ∑ v : Fin n, X v = (n : ℝ))
    (hvar : (1 / 2 : ℝ) ≤ (1 / (n : ℝ)) * ∑ v : Fin n, (X v - 1) ^ 2)
    (hbnd : ∀ v : Fin n, 0 ≤ X v ∧ X v ≤ 4) :
    ∃ S : Finset (Fin n), S.card = n / 2 ∧
      (1 / 28 : ℝ) ≤ |(1 / (n : ℝ)) * ∑ v ∈ S, X v - ((n / 2 : ℕ) : ℝ) / (n : ℝ)| := by
  classical
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  let A_pos : Finset (Fin n) := Finset.univ.filter fun v ↦ 1 < X v
  let A_neg : Finset (Fin n) := Finset.univ.filter fun v ↦ X v ≤ 1
  have hsum_abs_ge : (n : ℝ) / 6 ≤ ∑ v : Fin n, |X v - 1| := by
    have hsq : ∑ v : Fin n, (X v - 1) ^ 2 ≤ 3 * ∑ v : Fin n, |X v - 1| := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun v _ ↦ ?_
      have h3 : |X v - 1| ≤ 3 := by
        obtain ⟨h0, h4⟩ := hbnd v
        rw [abs_le]; constructor <;> linarith
      calc (X v - 1) ^ 2 = |X v - 1| * |X v - 1| := by rw [← sq, sq_abs]
        _ ≤ 3 * |X v - 1| := mul_le_mul_of_nonneg_right h3 (abs_nonneg _)
    have hvar' : (n : ℝ) / 2 ≤ ∑ v : Fin n, (X v - 1) ^ 2 := by
      have h1 := mul_le_mul_of_nonneg_left hvar hn_pos.le
      rw [← mul_assoc, mul_one_div_cancel hn_pos.ne', one_mul] at h1
      linarith
    linarith
  have hdiff_zero : ∑ v : Fin n, (X v - 1) = 0 := by
    rw [Finset.sum_sub_distrib, hsum, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one, sub_self]
  have hAn : A_neg = Finset.univ.filter (fun v ↦ ¬ (1 < X v)) := by
    ext v; simp [A_neg, not_lt]
  have hpart_abs : ∑ v : Fin n, |X v - 1| =
      (∑ v ∈ A_pos, (X v - 1)) + ∑ v ∈ A_neg, (1 - X v) := by
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin n))
      (fun v ↦ 1 < X v) (fun v ↦ |X v - 1|), ← hAn]
    congr 1
    · refine Finset.sum_congr rfl fun v hv ↦ ?_
      exact abs_of_pos (sub_pos.mpr (Finset.mem_filter.mp hv).2)
    · refine Finset.sum_congr rfl fun v hv ↦ ?_
      rw [abs_of_nonpos (sub_nonpos.mpr (Finset.mem_filter.mp hv).2)]; ring
  have hpart_zero : (∑ v ∈ A_pos, (X v - 1)) - ∑ v ∈ A_neg, (1 - X v) = 0 := by
    have hsplit := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin n))
      (fun v ↦ 1 < X v) (fun v ↦ X v - 1)
    rw [hdiff_zero, ← hAn] at hsplit
    have hneg : ∑ v ∈ A_neg, (1 - X v) = -∑ v ∈ A_neg, (X v - 1) := by
      rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun v _ ↦ by ring
    linarith
  have hpos_ge : (n : ℝ) / 12 ≤ ∑ v ∈ A_pos, (X v - 1) := by linarith
  have hneg_ge : (n : ℝ) / 12 ≤ ∑ v ∈ A_neg, (1 - X v) := by linarith
  have hcard_sum : A_pos.card + A_neg.card = n := by
    rw [hAn, Finset.card_filter_add_card_filter_not, Finset.card_univ, Fintype.card_fin]
  let k : ℕ := n / 2
  have hk1 : 1 ≤ k := by dsimp [k]; omega
  have hk_ge : (n : ℝ) * 3 / 7 ≤ (k : ℝ) := by
    have : 7 * k ≥ 3 * n := by dsimp [k]; omega
    have hR : (3 : ℝ) * (n : ℝ) ≤ 7 * (k : ℝ) := by exact_mod_cast this
    linarith
  have hsubset_lower : ∀ (A : Finset (Fin n)) (g : Fin n → ℝ),
      k ≤ A.card → (n : ℝ) / 12 ≤ ∑ v ∈ A, g v →
      ∃ S : Finset (Fin n), S.card = k ∧ (n : ℝ) / 28 ≤ ∑ v ∈ S, g v := by
    intro A g hkA hsumA
    obtain ⟨S, hS_mem, hS_ge⟩ := exists_subset_card_eq_sum_ge A hk1 hkA g
    obtain ⟨_, hScard⟩ := Finset.mem_powersetCard.mp hS_mem
    have hA_le_n : (A.card : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast (Finset.card_le_univ A).trans_eq (Fintype.card_fin n)
    have hA_pos : (0 : ℝ) < (A.card : ℝ) := by exact_mod_cast (by omega : 0 < A.card)
    have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    have hsum_nn : 0 ≤ ∑ v ∈ A, g v := le_trans (by positivity) hsumA
    have hS_nn : 0 ≤ ∑ v ∈ S, g v :=
      nonneg_of_mul_nonneg_right ((mul_nonneg hk_nn hsum_nn).trans hS_ge) hA_pos
    have h1 : (n : ℝ) * ((n : ℝ) / 28) ≤ (A.card : ℝ) * ∑ v ∈ S, g v := by
      have hmul1 : ((n : ℝ) * 3 / 7) * ((n : ℝ) / 12) ≤ (k : ℝ) * ((n : ℝ) / 12) :=
        mul_le_mul_of_nonneg_right hk_ge (by positivity)
      have hmul2 : (k : ℝ) * ((n : ℝ) / 12) ≤ (k : ℝ) * ∑ v ∈ A, g v :=
        mul_le_mul_of_nonneg_left hsumA hk_nn
      linarith
    have h2 : (A.card : ℝ) * ∑ v ∈ S, g v ≤ (n : ℝ) * ∑ v ∈ S, g v :=
      mul_le_mul_of_nonneg_right hA_le_n hS_nn
    exact ⟨S, hScard, le_of_mul_le_mul_left (h1.trans h2) hn_pos⟩
  rcases le_or_gt k A_pos.card with hA_pos | hA_pos_lt
  · obtain ⟨S, hScard, hS_lower⟩ := hsubset_lower A_pos (fun v ↦ X v - 1) hA_pos hpos_ge
    refine ⟨S, hScard, ?_⟩
    rw [show (1 / (n : ℝ)) * ∑ v ∈ S, X v - ((k : ℕ) : ℝ) / (n : ℝ) =
        (1 / (n : ℝ)) * ∑ v ∈ S, (X v - 1) by
      rw [Finset.sum_sub_distrib, Finset.sum_const, hScard, nsmul_eq_mul, mul_one]; ring]
    refine le_trans ?_ (le_abs_self _)
    have h4 := mul_le_mul_of_nonneg_left hS_lower (by positivity : 0 ≤ 1 / (n : ℝ))
    rwa [show (1 / (n : ℝ)) * ((n : ℝ) / 28) = (1 / 28 : ℝ) by field_simp [hn_pos.ne']] at h4
  · have hA_neg : k ≤ A_neg.card := by dsimp [k] at *; omega
    obtain ⟨S, hScard, hS_lower⟩ := hsubset_lower A_neg (fun v ↦ 1 - X v) hA_neg hneg_ge
    refine ⟨S, hScard, ?_⟩
    rw [show (1 / (n : ℝ)) * ∑ v ∈ S, X v - ((k : ℕ) : ℝ) / (n : ℝ) =
        -((1 / (n : ℝ)) * ∑ v ∈ S, (1 - X v)) by
      rw [Finset.sum_sub_distrib, Finset.sum_const, hScard, nsmul_eq_mul, mul_one]; ring,
      abs_neg]
    refine le_trans ?_ (le_abs_self _)
    have h4 := mul_le_mul_of_nonneg_left hS_lower (by positivity : 0 ≤ 1 / (n : ℝ))
    rwa [show (1 / (n : ℝ)) * ((n : ℝ) / 28) = (1 / 28 : ℝ) by field_simp [hn_pos.ne']] at h4

/-- Uniform non-equidistribution witness for any prime `n ≥ 7`, any regular `4`-regular circulant
generator pair `![a₁, a₂]`, and any real orthonormal adjacency eigenbasis `B` of `C_n(a₁, a₂)`:
there exist a basis index `i : ι` and a vertex subset `S` of cardinality `n / 2` with
`|quantumVertexMass (B i) S - (n / 2) / n| ≥ 1 / 28`. -/
theorem exists_non_dque_witness_at_prime {n a₁ a₂ : ℕ} (hn : n.Prime) (hn7 : 7 ≤ n)
    (ha : IsRegularCirculantGenerators n ![a₁, a₂])
    {ι : Type*} [Fintype ι] (B : OrthonormalBasis ι ℝ (EuclideanSpace ℝ (Fin n)))
    (hB : have : NeZero n := ⟨hn.ne_zero⟩
      IsAdjEigenbasis ℝ (circulantGraphFin n ![a₁, a₂]) B) :
    ∃ (i : ι) (S : Finset (Fin n)), S.card = n / 2 ∧
      (1 / 28 : ℝ) ≤ |quantumVertexMass (B i) S - ((n / 2 : ℕ) : ℝ) / (n : ℝ)| := by
  classical
  have : NeZero n := ⟨hn.ne_zero⟩
  let v₀ : EuclideanSpace ℝ (Fin n) := SimpleGraph.cycleFourierBasis n ⟨0, hn.pos⟩
  have hcard_ι : Fintype.card ι = n := by
    rw [← Module.finrank_eq_card_basis B.toBasis, finrank_euclideanSpace_fin]
  have hex_perp : ∃ i : ι, inner ℝ v₀ (B i) = 0 := by
    by_contra hnone; push Not at hnone
    have hB_eig : ∀ i : ι, ∃ θ : ℝ,
        (circulantGraphFin n ![a₁, a₂]).adjMatrix ℝ *ᵥ ⇑(B i) = θ • ⇑(B i) :=
      (isAdjEigenbasis_iff ℝ _ B).mp hB
    have hv₀_eig : (circulantGraphFin n ![a₁, a₂]).adjMatrix ℝ *ᵥ ⇑v₀ = (4 : ℝ) • ⇑v₀ := by
      have h0 := adjMatrix_circulantGraphFin_mulVec_cycleFourierBasis ha ⟨0, hn.pos⟩
      have hc0 : circulantAdjEigenvalue n ![a₁, a₂] (⟨0, hn.pos⟩ : Fin n).val = 4 := by norm_num
      change (circulantGraphFin n ![a₁, a₂]).adjMatrix ℝ *ᵥ ⇑v₀ = _ at h0
      rwa [hc0] at h0
    have hBi_eig_4 : ∀ i : ι, (circulantGraphFin n ![a₁, a₂]).adjMatrix ℝ *ᵥ ⇑(B i) =
        (4 : ℝ) • ⇑(B i) := fun i ↦ by
      obtain ⟨θ, hθ⟩ := hB_eig i
      have hAx : Matrix.toEuclideanLin ((circulantGraphFin n ![a₁, a₂]).adjMatrix ℝ) (B i) =
          θ • B i := by ext x; simpa [Matrix.toLpLin_apply] using congrFun hθ x
      have h1 : inner ℝ v₀
          (Matrix.toEuclideanLin ((circulantGraphFin n ![a₁, a₂]).adjMatrix ℝ) (B i)) =
          4 * inner ℝ v₀ (B i) := by
        simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, Matrix.toLpLin_apply]
        rw [dotProduct_comm,
          ← ((circulantGraphFin n ![a₁, a₂]).isSymm_adjMatrix (α := ℝ)).dotProduct_mulVec_comm,
          hv₀_eig, dotProduct_smul, smul_eq_mul, mul_comm (4 : ℝ), dotProduct_comm]
      have h2 : inner ℝ v₀ (θ • B i) = θ * inner ℝ v₀ (B i) := by rw [inner_smul_right]
      rw [hAx, h2] at h1
      have hθ4 : θ = 4 := mul_right_cancel₀ (hnone i) h1
      rwa [hθ4] at hθ
    have hfinrank_le : Fintype.card ι ≤
        Module.finrank ℝ ((circulantGraphFin n ![a₁, a₂]).adjEuclideanEigenspace 4) := by
      let v : ι → (circulantGraphFin n ![a₁, a₂]).adjEuclideanEigenspace 4 := fun i ↦
        ⟨B i, ((circulantGraphFin n ![a₁, a₂]).mem_adjEuclideanEigenspace_iff 4 (B i)).mpr
          (hBi_eig_4 i)⟩
      have hv_lin : LinearIndependent ℝ v := LinearIndependent.of_comp
        ((circulantGraphFin n ![a₁, a₂]).adjEuclideanEigenspace 4).subtype
        B.orthonormal.linearIndependent
      simpa using hv_lin.fintype_card_le_finrank
    have h4_eq1 :
        Module.finrank ℝ ((circulantGraphFin n ![a₁, a₂]).adjEuclideanEigenspace 4) = 1 := by
      rw [finrank_adjEuclideanEigenspace_circulantGraphFin ha]
      have hfilt : (Finset.univ.filter fun k : Fin n ↦
          circulantAdjEigenvalue n ![a₁, a₂] k.val = 4) = {⟨0, hn.pos⟩} := by
        ext k
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor
        · intro hk
          rw [show (4 : ℝ) = circulantAdjEigenvalue n ![a₁, a₂] 0 by norm_num] at hk
          rcases (fourRegEigenvalue_eq_iff_of_prime hn ha).mp hk with hsub | hadd | ⟨_, hjk⟩
          · obtain ⟨q, hq⟩ := hsub
            simp only [Nat.cast_zero, sub_zero] at hq
            have hlt : (k.val : ℤ) < (n : ℤ) := by exact_mod_cast k.isLt
            have hnn : (0 : ℤ) ≤ (k.val : ℤ) := by positivity
            have hpos : (0 : ℤ) < (n : ℤ) := by exact_mod_cast hn.pos
            rcases lt_trichotomy q 0 with hq_neg | rfl | hq_pos
            · have : q ≤ -1 := by omega
              nlinarith
            · exact Fin.ext (by dsimp; omega)
            · have : 1 ≤ q := by omega
              nlinarith
          · obtain ⟨q, hq⟩ := hadd
            simp only [Nat.cast_zero, add_zero] at hq
            have hlt : (k.val : ℤ) < (n : ℤ) := by exact_mod_cast k.isLt
            have hnn : (0 : ℤ) ≤ (k.val : ℤ) := by positivity
            have hpos : (0 : ℤ) < (n : ℤ) := by exact_mod_cast hn.pos
            rcases lt_trichotomy q 0 with hq_neg | rfl | hq_pos
            · have : q ≤ -1 := by omega
              nlinarith
            · exact Fin.ext (by dsimp; omega)
            · have : 1 ≤ q := by omega
              nlinarith
          · simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero] at hjk
            exact Fin.ext (Nat.eq_zero_of_dvd_of_lt (hn.dvd_of_dvd_pow hjk) k.isLt)
        · intro hk; rw [hk]; norm_num
      rw [hfilt, Finset.card_singleton]
    omega
  obtain ⟨i, hi_perp⟩ := hex_perp
  obtain ⟨θ, hθ⟩ := (isAdjEigenbasis_iff ℝ _ B).mp hB i
  obtain ⟨j, k, hj1, _, hk1, _, _, zj, zk, hrel, hsum_norm, hψ_exp⟩ :=
    real_four_sector_of_eigenvector hn ha (B.orthonormal.1 i) hθ hi_perp
  let X : Fin n → ℝ := fun v ↦ (n : ℝ) * ‖B i v‖ ^ 2
  have hsum_X : ∑ v : Fin n, X v = (n : ℝ) := by
    dsimp [X]; rw [← Finset.mul_sum]
    have h1 : ∑ v : Fin n, ‖B i v‖ ^ 2 = 1 := by
      have h := EuclideanSpace.norm_sq_eq (B i)
      rw [B.orthonormal.1 i, one_pow] at h
      exact h.symm
    change (n : ℝ) * ∑ v : Fin n, ‖B i v‖ ^ 2 = (n : ℝ)
    rw [h1, mul_one]
  have hX_exp : ∀ v : Fin n, (X v : ℂ) =
      ((zj * (complexFourierOmega n) ^ ((j.val : ℤ) * (v.val : ℤ)) +
        starRingEnd ℂ zj * (complexFourierOmega n) ^ (-((j.val : ℤ) * (v.val : ℤ)))) +
       (zk * (complexFourierOmega n) ^ ((k.val : ℤ) * (v.val : ℤ)) +
        starRingEnd ℂ zk *
          (complexFourierOmega n) ^ (-((k.val : ℤ) * (v.val : ℤ))))) ^ 2 := fun v ↦ by
    have hv := hψ_exp v
    have hsq : ((X v : ℝ) : ℂ) = ((Real.sqrt (n : ℝ) * B i v : ℝ) : ℂ) ^ 2 := by
      rw [← Complex.ofReal_pow]
      congr 1
      dsimp [X]
      rw [sq_abs, mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
    rw [hsq, hv]
  obtain ⟨hvar, hbnd⟩ := parseval_trig_fourth_moment hn hn7 hj1 hk1 zj zk hrel
    hsum_norm X hX_exp
  obtain ⟨S, hScard, hSdiff⟩ := exists_non_equidistributed_subset hn7 X hsum_X hvar hbnd
  refine ⟨i, S, hScard, ?_⟩
  have hmass_eq : quantumVertexMass (B i) S = (1 / (n : ℝ)) * ∑ v ∈ S, X v := by
    rw [quantumVertexMass_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    dsimp [X]
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne_zero
    field_simp [hn_ne]
  rwa [hmass_eq]

end FourthMomentParseval

end Papers.arxiv_2411_09028
