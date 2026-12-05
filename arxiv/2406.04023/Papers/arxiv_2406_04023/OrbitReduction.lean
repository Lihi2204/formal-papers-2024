module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bela Bajnok, "Orbits of the hyperoctahedral
   group as Euclidean designs", arXiv:2406.04023, https://arxiv.org/abs/2406.04023. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_04023.OrbitSums
public import Papers.arxiv_2406_04023.TheoremFJ

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Symmetry Invariance on $\mathcal{I}_k^n$ and Proposition `\ref{BBBB}`

Formalizes coordinate sign-reflection and permutation invariance of sums over generalized regular
hyperoctahedra $\mathcal{I}_k^n$ together with Proposition `\ref{BBBB}` (proved via Theorem
`\ref{FJ}`) of Section 3 of Béla Bajnok, *Orbits of the hyperoctahedral group as Euclidean designs*
(`arXiv:2406.04023v1`, lines 632–647):

1. **Odd-monomial cancellation and coordinate-permutation invariance on $\mathcal{I}_k^n$**:
   `sum_genHyperoctahedron_monomial_of_odd`, `sum_genHyperoctahedron_of_odd_deg`, and
   `sum_genHyperoctahedron_permCoord`.
2. **Proposition `\ref{BBBB}` (`prop_BBBB_three_design`, `prop_BBBB_not_nine_design`)**:
   Every weighted union of generalized regular hyperoctahedra $(\mathcal{X}(J), w)$ is a
   Euclidean $3$-design, and for $n \ge 2$ and nonempty $J \subseteq \{1, \dots, n\}$ is never
   a Euclidean $9$-design.

## Main declarations

* `Papers.«arxiv-2406.04023».sum_genHyperoctahedron_monomial_of_odd`,
  `Papers.«arxiv-2406.04023».sum_genHyperoctahedron_of_odd_deg`,
  `Papers.«arxiv-2406.04023».sum_genHyperoctahedron_permCoord`
* `Papers.«arxiv-2406.04023».prop_BBBB_three_design`,
  `Papers.«arxiv-2406.04023».prop_BBBB_not_nine_design`

## Source correspondence

* `main.tex`:
  * Section 3 (lines 632–647, Proposition `\ref{BBBB}`):
    `sum_genHyperoctahedron_monomial_of_odd`, `sum_genHyperoctahedron_of_odd_deg`,
    `sum_genHyperoctahedron_permCoord`, `prop_BBBB_three_design`, `prop_BBBB_not_nine_design`.

## Formalization notes

None.
-/

@[expose] public section

open Finset MvPolynomial TauCeti
open scoped Matrix RealInnerProductSpace

namespace Papers.arxiv_2406_04023

/-! ### 1. Sign-Reflection and Coordinate-Permutation Invariance on $\mathcal{I}_k^n$ -/

private noncomputable def negCoord {n : ℕ} (i : Fin n) (x : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) :=
  (EuclideanSpace.equiv (Fin n) ℝ).symm fun j ↦ if j = i then -x j else x j

@[simp]
private lemma negCoord_apply {n : ℕ} (i : Fin n) (x : EuclideanSpace ℝ (Fin n)) (j : Fin n) :
    negCoord i x j = if j = i then -x j else x j := rfl

private lemma negCoord_involutive {n : ℕ} (i : Fin n) (x : EuclideanSpace ℝ (Fin n)) :
    negCoord i (negCoord i x) = x := by
  ext j
  simp only [negCoord_apply]
  split_ifs <;> ring

private lemma negCoord_mem_genHyperoctahedron {n k : ℕ} (i : Fin n)
    (x : EuclideanSpace ℝ (Fin n)) :
    negCoord i x ∈ genHyperoctahedron n k ↔ x ∈ genHyperoctahedron n k := by
  rw [mem_genHyperoctahedron_iff, mem_genHyperoctahedron_iff]
  have hsupp : (Finset.univ.filter fun j ↦ negCoord i x j ≠ 0) =
      Finset.univ.filter fun j ↦ x j ≠ 0 := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, negCoord_apply]
    split_ifs <;> simp
  rw [hsupp]
  refine and_congr_left' ⟨fun h j ↦ ?_, fun h j ↦ ?_⟩
  · have hj := h j
    simp only [negCoord_apply] at hj
    by_cases hji : j = i
    · subst hji; simp only [↓reduceIte] at hj; rcases hj with h1 | h1 | h1 <;> grind
    · simpa [hji] using hj
  · simp only [negCoord_apply]
    by_cases hji : j = i
    · subst hji; simp only [↓reduceIte]; rcases h j with h1 | h1 | h1 <;> grind
    · simpa [hji] using h j

/-- Any monomial containing at least one coordinate with odd exponent sums to zero over
`genHyperoctahedron n k`. -/
theorem sum_genHyperoctahedron_monomial_of_odd {n k : ℕ} (i : Fin n) {m : Fin n →₀ ℕ}
    (c : ℝ) (hm : m i % 2 = 1) :
    ∑ x ∈ genHyperoctahedron n k, evalVec (monomial m c) x = 0 := by
  have heval : ∀ x : EuclideanSpace ℝ (Fin n),
      evalVec (monomial m c) (negCoord i x) = - evalVec (monomial m c) x := by
    intro x
    rw [evalVec_def, evalVec_def, eval_monomial, eval_monomial, Finsupp.prod, Finsupp.prod]
    have hprod : (∏ j ∈ m.support, (negCoord i x) j ^ m j) = - ∏ j ∈ m.support, x j ^ m j := by
      by_cases hi : i ∈ m.support
      · rw [← Finset.mul_prod_erase _ _ hi, ← Finset.mul_prod_erase _ _ hi]
        have h1 : (negCoord i x) i ^ m i = - x i ^ m i := by
          simp only [negCoord_apply, ↓reduceIte]
          rw [neg_pow, Odd.neg_one_pow (Nat.odd_iff.mpr hm), neg_one_mul]
        have h2 : ∏ j ∈ m.support.erase i, (negCoord i x) j ^ m j =
            ∏ j ∈ m.support.erase i, x j ^ m j := by
          refine Finset.prod_congr rfl fun j hj ↦ ?_
          have hji : j ≠ i := (Finset.mem_erase.mp hj).1
          simp [hji]
        rw [h1, h2, neg_mul]
      · have hmi : m i = 0 := Finsupp.notMem_support_iff.mp hi
        omega
    rw [hprod, mul_neg]
  have hbij : ∑ x ∈ genHyperoctahedron n k, evalVec (monomial m c) (negCoord i x) =
      ∑ x ∈ genHyperoctahedron n k, evalVec (monomial m c) x := by
    refine Finset.sum_bij (fun x _ ↦ negCoord i x)
      (fun x hx ↦ (negCoord_mem_genHyperoctahedron i x).mpr hx)
      (fun x₁ _ x₂ _ h ↦ by
        have := congrArg (negCoord i) h
        simpa [negCoord_involutive] using this)
      (fun y hy ↦ ⟨negCoord i y, (negCoord_mem_genHyperoctahedron i y).mpr hy,
        negCoord_involutive i y⟩)
      (fun _ _ ↦ rfl)
  simp_rw [heval, Finset.sum_neg_distrib] at hbij
  linarith

/-- Every homogeneous polynomial of odd degree sums to zero over `genHyperoctahedron n k`. -/
theorem sum_genHyperoctahedron_of_odd_deg {n k d : ℕ} (hd : d % 2 = 1)
    {f : MvPolynomial (Fin n) ℝ} (hf : f.IsHomogeneous d) :
    ∑ x ∈ genHyperoctahedron n k, evalVec f x = 0 := by
  rw [f.as_sum]
  simp only [evalVec_def, map_sum, Finset.sum_comm (s := genHyperoctahedron n k)]
  refine Finset.sum_eq_zero fun m hm ↦ ?_
  have hdeg : ∑ i : Fin n, m i = d := by
    have h := hf (Finsupp.mem_support_iff.mp hm)
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using h
  have hodd : ∃ i : Fin n, m i % 2 = 1 := by
    by_contra hall
    push Not at hall
    have hev : ∀ i : Fin n, m i % 2 = 0 := fun i ↦ by have := hall i; omega
    have hsum_even : (∑ i : Fin n, m i) % 2 = 0 := by
      rw [Finset.sum_nat_mod]
      simp [hev]
    omega
  rcases hodd with ⟨i, hi⟩
  simpa [evalVec_def] using sum_genHyperoctahedron_monomial_of_odd (k := k) i (f.coeff m) hi

private noncomputable def permCoord {n : ℕ} (σ : Equiv.Perm (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  (EuclideanSpace.equiv (Fin n) ℝ).symm fun i ↦ x (σ i)

@[simp]
private lemma permCoord_apply {n : ℕ} (σ : Equiv.Perm (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    permCoord σ x i = x (σ i) := rfl

private lemma permCoord_mem_genHyperoctahedron {n k : ℕ} (σ : Equiv.Perm (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) :
    permCoord σ x ∈ genHyperoctahedron n k ↔ x ∈ genHyperoctahedron n k := by
  rw [mem_genHyperoctahedron_iff, mem_genHyperoctahedron_iff]
  have hcard : (Finset.univ.filter fun i ↦ permCoord σ x i ≠ 0).card =
      (Finset.univ.filter fun i ↦ x i ≠ 0).card := by
    refine Finset.card_bij (fun i _ ↦ σ i)
      (fun i hi ↦ by
        rw [Finset.mem_filter] at hi ⊢
        exact ⟨Finset.mem_univ _, hi.2⟩)
      (fun i₁ _ i₂ _ h ↦ σ.injective h)
      (fun i hi ↦ ⟨σ.symm i, by
        rw [Finset.mem_filter] at hi ⊢
        exact ⟨Finset.mem_univ _, by simpa using hi.2⟩, by simp⟩)
  rw [hcard]
  refine and_congr_left' ⟨fun h i ↦ ?_, fun h i ↦ ?_⟩
  · simpa using h (σ.symm i)
  · simpa using h (σ i)

/-- Sums of monomials over `genHyperoctahedron n k` are invariant under coordinate permutations
$\sigma \in S_n$. -/
theorem sum_genHyperoctahedron_permCoord {n k : ℕ} (σ : Equiv.Perm (Fin n))
    (m : Fin n →₀ ℕ) :
    ∑ x ∈ genHyperoctahedron n k, evalVec (monomial (m.mapDomain σ) 1) x =
      ∑ x ∈ genHyperoctahedron n k, evalVec (monomial m 1) x := by
  refine Finset.sum_bij (fun x _ ↦ permCoord σ x)
    (fun x hx ↦ (permCoord_mem_genHyperoctahedron σ x).mpr hx)
    (fun x₁ _ x₂ _ h ↦ by
      ext i
      have hi := congrFun (congrArg (EuclideanSpace.equiv (Fin n) ℝ) h) (σ.symm i)
      simpa using hi)
    (fun y hy ↦ ⟨permCoord σ.symm y, (permCoord_mem_genHyperoctahedron σ.symm y).mpr hy, by
      ext i; simp⟩)
    (fun x _ ↦ ?_)
  rw [evalVec_def, evalVec_def, eval_monomial, eval_monomial, one_mul, one_mul]
  have hsupp : (m.mapDomain σ).support = m.support.image σ := by
    ext j
    simp only [Finsupp.mem_support_iff, Finset.mem_image, ne_eq]
    refine ⟨fun hj ↦ ?_, ?_⟩
    · by_contra hnot
      push Not at hnot
      apply hj
      rw [Finsupp.mapDomain, Finsupp.sum_apply, Finsupp.sum]
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      have hne : σ i ≠ j := fun h ↦ hnot i (Finsupp.mem_support_iff.mp hi) h
      simp [hne]
    · rintro ⟨i, hi, rfl⟩
      simp only [Finsupp.mapDomain_equiv_apply, Equiv.symm_apply_apply]
      exact hi
  rw [Finsupp.prod, Finsupp.prod, hsupp, Finset.prod_image (fun a _ b _ h ↦ σ.injective h)]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  simp only [Finsupp.mapDomain_equiv_apply, Equiv.symm_apply_apply, permCoord_apply]

/-! ### 2. General $3$-Design Property and Non-Existence of $9$-Designs -/

/-- Every weighted union of generalized regular hyperoctahedra $(\mathcal{X}(J), w)$ is a
Euclidean $3$-design for any $J \subseteq \{1,\dots,n\}$, positive radii $r_k > 0$, and positive
weights $w_k > 0$. -/
theorem prop_BBBB_three_design {n : ℕ} (hn : 1 ≤ n) {J : Finset ℕ}
    (hJ : ∀ k ∈ J, 1 ≤ k ∧ k ≤ n) {r w : ℕ → ℝ} (hr : ∀ k ∈ J, 0 < r k)
    (hw : ∀ k ∈ J, 0 < w k) :
    IsEuclideanDesign (hyperoctUnion n J r) (orbitWeight n J r w) 3 := by
  have hfs : IsFullySymmetricDesign (hyperoctUnion n J r) (orbitWeight n J r w) :=
    isFullySymmetricDesign_hyperoctUnion (fun k hk ↦ (hJ k hk).1) hr
  rw [(isEuclideanDesign_iff_of_fullySymmetric hn hfs).1]
  refine ⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · rcases Finset.mem_biUnion.mp hx with ⟨k, hk, hxk⟩
    rcases Finset.mem_image.mp hxk with ⟨y, hy, rfl⟩
    intro h0
    have hnorm := norm_scaled_of_mem_genHyperoctahedron (hJ k hk).1 (hr k hk) hy
    rw [h0, norm_zero] at hnorm
    linarith [hr k hk]
  · rcases Finset.mem_biUnion.mp hx with ⟨k, hk, hxk⟩
    rcases Finset.mem_image.mp hxk with ⟨y, hy, rfl⟩
    rw [orbitWeight_apply_of_mem (fun j hj ↦ (hJ j hj).1) hr hk hy]
    exact hw k hk

/-- For $n \ge 2$ and nonempty $J \subseteq \{1, \dots, n\}$, there are no positive radii $r_k > 0$
and positive weights $w_k > 0$ for which $(\mathcal{X}(J), w)$ is a Euclidean $9$-design. -/
theorem prop_BBBB_not_nine_design {n : ℕ} (hn : 2 ≤ n) {J : Finset ℕ} (hJne : J.Nonempty)
    (hJ : ∀ k ∈ J, 1 ≤ k ∧ k ≤ n) {r w : ℕ → ℝ} (hr : ∀ k ∈ J, 0 < r k)
    (hw : ∀ k ∈ J, 0 < w k) :
    ¬ IsEuclideanDesign (hyperoctUnion n J r) (orbitWeight n J r w) 9 := by
  intro hdes
  have hfs : IsFullySymmetricDesign (hyperoctUnion n J r) (orbitWeight n J r w) :=
    isFullySymmetricDesign_hyperoctUnion (fun k hk ↦ (hJ k hk).1) hr
  have hmom := ((isEuclideanDesign_iff_of_fullySymmetric (by omega) hfs).2.2.2.mp
    hdes).2.2.2.2.1
  simp_rw [evalCanonical_of_le hn] at hmom
  have hsum := sum_hyperoctUnion_polyF82 hn hJ hr (w := w) (canonicalMonoEmb n 2 hn)
  rw [hsum] at hmom
  have hpos : 0 < ∑ k ∈ J, w k * (r k ^ 8 / (k : ℝ) ^ 4) *
      (2 ^ k * (2 * (Nat.choose (n - 1) (k - 1) : ℝ) +
        if 2 ≤ k then 14 * (Nat.choose (n - 2) (k - 2) : ℝ) else 0)) := by
    refine Finset.sum_pos (fun k hk ↦ ?_) hJne
    have hk1 : 1 ≤ k := (hJ k hk).1
    have hwk : 0 < w k := hw k hk
    have hrk : 0 < r k := hr k hk
    have hkpos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
    have hf82 := sum_genHyperoctahedron_polyF82_pos hn hk1 (hJ k hk).2 (canonicalMonoEmb n 2 hn)
    rw [sum_genHyperoctahedron_polyF82 hn hk1] at hf82
    positivity
  linarith

end Papers.arxiv_2406_04023
