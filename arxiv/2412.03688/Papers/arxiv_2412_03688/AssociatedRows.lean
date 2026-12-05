module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Y. Chapovskyi, O. Kozachok, A. Petravchuk,
   "Decomposition of matrices from $SL_ 2(K[x, y])$", arXiv:2412.03688 (v1),
   https://arxiv.org/abs/2412.03688. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (CC BY 4.0 Section 5; see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2412_03688.UnimodularRows

import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import TauCeti.RingTheory.MvPolynomial.Homogeneous

/-!
# Associated Unimodular Rows and Homogeneous Component Formulas over `K[x, y]`

This module formalizes Section 4 (*Formulas for associated rows*) of Chapovskyi, Kozachok, and
Petravchuk, *Decomposition of matrices from `SL_2(K[x, y])`* (`arXiv:2412.03688v1`).

## Main declarations

* `Papers.«arxiv-2412.03688».exists_associated_pair_eq_add`: uniqueness of the associated Bézout
  row `(-Q, P)` up to `(-λ * f, -λ * g)` (equivalently `(P', Q') = (P, Q) + (-λ * g, λ * f)`) over
  any commutative ring.
* `Papers.«arxiv-2412.03688».errata_not_associated_pair_eq_add_PQ`: counterexample on nonconstant
  degree-`2` polynomials over `K[x, y]` refuting the typographical shift `(-λ * Q, λ * P)` on line
  265 of `main.tex`.
* `Papers.«arxiv-2412.03688».homogeneousComponent_mul`: Cauchy convolution formula for
  `homogeneousComponent k` of a polynomial product.
* `Papers.«arxiv-2412.03688».totalDegree_eq_of_mul_add_mul_eq_one`: equality
  `P.totalDegree = Q.totalDegree` whenever `P * f + Q * g = 1` and
  `1 ≤ f.totalDegree = g.totalDegree`.
* `Papers.«arxiv-2412.03688».exists_homogeneous_associated_row_formula_of_isGCD`,
  `Papers.«arxiv-2412.03688».exists_homogeneous_associated_row_formula`: homogeneous component
  formulas for the associated row `(-Q, P)` in terms of homogeneous components of `f` and `g` with
  shared homogeneous coefficients `α₀, ..., αₘ`.
* `Papers.«arxiv-2412.03688».associated_row_formula_witness`: explicit non-vacuity witness on
  `f = x^2`, `g = x * y + 1`, `P = y^2`, `Q = 1 - x * y`.

## Source correspondence

* Section 4 (`main.tex`, lines 264–274):
  `exists_associated_pair_eq_add`, `errata_not_associated_pair_eq_add_PQ`,
  `totalDegree_eq_of_mul_add_mul_eq_one`.
* Theorem 2 (`\label{th2}`, equation `(\star)`, lines 275–314):
  `exists_homogeneous_associated_row_formula_of_isGCD`,
  `exists_homogeneous_associated_row_formula`,
  `associated_row_formula_witness`.
-/

public section

namespace Papers.arxiv_2412_03688

open MvPolynomial

/-! ## Uniqueness of associated Bézout rows -/

section AssociatedRowUniqueness

variable {R : Type*} [CommRing R]

/-- Any two Bézout complements `(P, Q)` and `(P', Q')` for a unimodular pair `(f, g)` over a
commutative ring satisfy `P' = P - λ * g` and `Q' = Q + λ * f` (equivalently
`(-Q', P') = (-Q - λ * f, P - λ * g)`) for `λ = P * Q' - P' * Q`. -/
theorem exists_associated_pair_eq_add {f g P Q P' Q' : R}
    (h : P * f + Q * g = 1) (h' : P' * f + Q' * g = 1) :
    ∃ l : R,
      P' = P + (-l * g) ∧ Q' = Q + l * f ∧ (-Q' : R) = -Q + (-l * f) := by
  refine ⟨P * Q' - P' * Q, ?_, ?_, ?_⟩
  · calc P' = P' * (P * f + Q * g) - P * (P' * f + Q' * g) + P := by rw [h, h']; ring
      _ = P + (-(P * Q' - P' * Q) * g) := by ring
  · calc Q' = Q' * (P * f + Q * g) - Q * (P' * f + Q' * g) + Q := by rw [h, h']; ring
      _ = Q + (P * Q' - P' * Q) * f := by ring
  · calc (-Q' : R) = -(Q' * (P * f + Q * g) - Q * (P' * f + Q' * g) + Q) := by rw [h, h']; ring
      _ = -Q + (-(P * Q' - P' * Q) * f) := by ring

/-- On nonconstant degree-`2` polynomials `f = x^2`, `g = x * y + 1`, `P = y^2`, `Q = 1 - x * y`,
`P' = y^2 - x * y - 1`, and `Q' = 1 - x * y + x^2` over `K[x, y]` for any field `K`, both `(P, Q)`
and `(P', Q')` satisfy `P * f + Q * g = 1`, yet no `λ : K[x, y]` satisfies
`(-Q', P') = (-Q - λ * Q, P + λ * P)`. -/
theorem errata_not_associated_pair_eq_add_PQ {K : Type*} [Field K] :
    let f : MvPolynomial (Fin 2) K := X 0 ^ 2
    let g : MvPolynomial (Fin 2) K := X 0 * X 1 + 1
    let P : MvPolynomial (Fin 2) K := X 1 ^ 2
    let Q : MvPolynomial (Fin 2) K := 1 - X 0 * X 1
    let P' : MvPolynomial (Fin 2) K := X 1 ^ 2 - X 0 * X 1 - 1
    let Q' : MvPolynomial (Fin 2) K := 1 - X 0 * X 1 + X 0 ^ 2
    P * f + Q * g = 1 ∧ P' * f + Q' * g = 1 ∧
      ¬ ∃ l : MvPolynomial (Fin 2) K, -Q' = -Q + (-l * Q) ∧ P' = P + l * P := by
  intro f g P Q P' Q'
  refine ⟨by dsimp [f, g, P, Q]; ring, by dsimp [f, g, P', Q']; ring, ?_⟩
  rintro ⟨l, -, h2⟩
  have heval := congrArg (aeval (0 : Fin 2 → K)) h2
  simp [P, P'] at heval

end AssociatedRowUniqueness

/-! ## Homogeneous component calculus for products and degree balance -/

section HomogeneousCalculus

/-- Cauchy convolution formula for the degree-`k` homogeneous component of `p * q`. -/
theorem homogeneousComponent_mul {σ R : Type*} [CommSemiring R]
    (p q : MvPolynomial σ R) (k : ℕ) :
    homogeneousComponent k (p * q) =
      ∑ i ∈ Finset.range (k + 1), homogeneousComponent i p * homogeneousComponent (k - i) q := by
  classical
  have hterm : ∀ i j : ℕ,
      homogeneousComponent k (homogeneousComponent i p * homogeneousComponent j q) =
        if i + j = k then homogeneousComponent i p * homogeneousComponent j q else 0 := by
    intro i j
    have hij : (homogeneousComponent i p * homogeneousComponent j q).IsHomogeneous (i + j) :=
      (homogeneousComponent_isHomogeneous i p).mul (homogeneousComponent_isHomogeneous j q)
    rw [homogeneousComponent_of_mem hij]
    by_cases h : k = i + j
    · rw [ite_eq_left_iff.mpr fun h' ↦ absurd h h',
        ite_eq_left_iff.mpr fun h' ↦ absurd h.symm h']
    · rw [ite_eq_right_iff.mpr fun h' ↦ absurd h' h,
        ite_eq_right_iff.mpr fun h' ↦ absurd h'.symm h]
  conv_lhs =>
    rw [← sum_homogeneousComponent p, ← sum_homogeneousComponent q, Finset.sum_mul, map_sum]
  simp only [Finset.mul_sum, map_sum, hterm]
  have hp_zero : ∀ i, p.totalDegree < i → homogeneousComponent i p = 0 := fun i hi ↦
    homogeneousComponent_eq_zero i p hi
  have hq_zero : ∀ j, q.totalDegree < j → homogeneousComponent j q = 0 := fun j hj ↦
    homogeneousComponent_eq_zero j q hj
  have hinner : ∀ i : ℕ,
      (∑ j ∈ Finset.range (q.totalDegree + 1),
        if i + j = k then homogeneousComponent i p * homogeneousComponent j q else 0) =
      if i ≤ k then homogeneousComponent i p * homogeneousComponent (k - i) q else 0 := by
    intro i
    by_cases hik : i ≤ k
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hik h]
      by_cases hkq : k - i < q.totalDegree + 1
      · rw [Finset.sum_eq_single (k - i)]
        · rw [ite_eq_left_iff.mpr fun h ↦ absurd (Nat.add_sub_of_le hik) h]
        · intro j _ hne
          rw [ite_eq_right_iff.mpr fun h ↦ absurd (by omega) hne]
        · intro hnot
          exact absurd (Finset.mem_range.mpr hkq) hnot
      · have hq0 : homogeneousComponent (k - i) q = 0 := hq_zero (k - i) (by omega)
        rw [hq0, mul_zero]
        refine Finset.sum_eq_zero fun j hj ↦ ?_
        have hj_lt : j < q.totalDegree + 1 := Finset.mem_range.mp hj
        rw [ite_eq_right_iff.mpr fun h ↦ by omega]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hik]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      rw [ite_eq_right_iff.mpr fun h ↦ by omega]
  simp_rw [hinner]
  have houter : ∀ N : ℕ, k < N →
      (∑ i ∈ Finset.range N,
        if i ≤ k then homogeneousComponent i p * homogeneousComponent (k - i) q else 0) =
      ∑ i ∈ Finset.range (k + 1), homogeneousComponent i p * homogeneousComponent (k - i) q := by
    intro N hN
    rw [← Finset.sum_filter]
    have hfilt : (Finset.range N).filter (fun i ↦ i ≤ k) = Finset.range (k + 1) := by
      ext i; simp only [Finset.mem_filter, Finset.mem_range]; omega
    rw [hfilt]
  by_cases hkp : k < p.totalDegree + 1
  · exact houter (p.totalDegree + 1) hkp
  · rw [Finset.sum_ite_of_true (fun i hi ↦ by have := Finset.mem_range.mp hi; omega)]
    have hsplit : k + 1 = (p.totalDegree + 1) + ((k + 1) - (p.totalDegree + 1)) := by omega
    conv_rhs => rw [hsplit, Finset.sum_range_add]
    have htail :
        (∑ x ∈ Finset.range ((k + 1) - (p.totalDegree + 1)),
          homogeneousComponent (p.totalDegree + 1 + x) p *
            homogeneousComponent (k - (p.totalDegree + 1 + x)) q) = 0 := by
      refine Finset.sum_eq_zero fun x _ ↦ ?_
      rw [hp_zero (p.totalDegree + 1 + x) (by omega), zero_mul]
    rw [htail, add_zero]

private lemma homogeneousComponent_mul_top {σ K : Type*} [CommRing K]
    (p q : MvPolynomial σ K) :
    homogeneousComponent (p.totalDegree + q.totalDegree) (p * q) =
      homogeneousComponent p.totalDegree p * homogeneousComponent q.totalDegree q := by
  rw [homogeneousComponent_mul, Finset.sum_eq_single p.totalDegree]
  · rw [Nat.add_sub_cancel_left]
  · intro i hi hne
    have hi_lt : i < p.totalDegree + q.totalDegree + 1 := Finset.mem_range.mp hi
    rcases lt_trichotomy i p.totalDegree with hilt | heqi | higt
    · rw [homogeneousComponent_eq_zero (p.totalDegree + q.totalDegree - i) q (by omega),
        mul_zero]
    · exact absurd heqi hne
    · rw [homogeneousComponent_eq_zero i p higt, zero_mul]
  · intro hnot
    exact absurd (Finset.mem_range.mpr (by omega)) hnot

/-- If `P * f + Q * g = 1` over a field `K` with `1 ≤ f.totalDegree` and
`g.totalDegree = f.totalDegree`, then `P.totalDegree = Q.totalDegree`. -/
theorem totalDegree_eq_of_mul_add_mul_eq_one {K : Type*} [Field K]
    {f g P Q : MvPolynomial (Fin 2) K}
    (hf : 1 ≤ f.totalDegree) (hfg : g.totalDegree = f.totalDegree)
    (hPQ : P * f + Q * g = 1) : P.totalDegree = Q.totalDegree := by
  have hf0 : f ≠ 0 := by rintro rfl; simp at hf
  have hg0 : g ≠ 0 := by rintro rfl; simp at hfg; omega
  have hP0 : P ≠ 0 := by
    rintro rfl
    rw [zero_mul, zero_add] at hPQ
    have hQ0 : Q ≠ 0 := left_ne_zero_of_mul (hPQ ▸ one_ne_zero)
    have hd := congrArg totalDegree hPQ
    rw [totalDegree_mul_of_isDomain hQ0 hg0, totalDegree_one, hfg] at hd
    omega
  have hQ0 : Q ≠ 0 := by
    rintro rfl
    rw [zero_mul, add_zero] at hPQ
    have hd := congrArg totalDegree hPQ
    rw [totalDegree_mul_of_isDomain hP0 hf0, totalDegree_one] at hd
    omega
  have hfn0 : homogeneousComponent f.totalDegree f ≠ 0 :=
    homogeneousComponent_totalDegree_ne_zero f hf0
  have hgn0 : homogeneousComponent g.totalDegree g ≠ 0 :=
    homogeneousComponent_totalDegree_ne_zero g hg0
  have hPm0 : homogeneousComponent P.totalDegree P ≠ 0 :=
    homogeneousComponent_totalDegree_ne_zero P hP0
  have hQm0 : homogeneousComponent Q.totalDegree Q ≠ 0 :=
    homogeneousComponent_totalDegree_ne_zero Q hQ0
  have hcomp_one : ∀ d : ℕ, 0 < d → homogeneousComponent d (1 : MvPolynomial (Fin 2) K) = 0 :=
    fun d hd ↦ homogeneousComponent_eq_zero d 1 (by rw [totalDegree_one]; exact hd)
  rcases lt_trichotomy P.totalDegree Q.totalDegree with hlt | heq | hgt
  · exfalso
    have hcomp := congrArg (homogeneousComponent (Q.totalDegree + g.totalDegree)) hPQ
    have hPf_deg : (P * f).totalDegree < Q.totalDegree + g.totalDegree :=
      (totalDegree_mul P f).trans_lt (by omega)
    rw [map_add, hcomp_one _ (by omega), homogeneousComponent_eq_zero _ _ hPf_deg, zero_add,
      homogeneousComponent_mul_top] at hcomp
    exact mul_ne_zero hQm0 hgn0 hcomp
  · exact heq
  · exfalso
    have hcomp := congrArg (homogeneousComponent (P.totalDegree + f.totalDegree)) hPQ
    have hQg_deg : (Q * g).totalDegree < P.totalDegree + f.totalDegree :=
      (totalDegree_mul Q g).trans_lt (by omega)
    rw [map_add, hcomp_one _ (by omega), homogeneousComponent_eq_zero _ _ hQg_deg, add_zero,
      homogeneousComponent_mul_top] at hcomp
    exact mul_ne_zero hPm0 hfn0 hcomp

end HomogeneousCalculus

/-! ## Homogeneous component formulas for associated rows -/

section AssociatedRowFormula

private lemma isHomogeneous_of_mul_right_exact {σ K : Type*} [Field K]
    {a b c : MvPolynomial σ K} {da db : ℕ}
    (ha : a.IsHomogeneous da) (hb : b.IsHomogeneous db) (hb0 : b ≠ 0) (habc : a = c * b) :
    c.IsHomogeneous (da - db) := by
  classical
  rcases eq_or_ne c 0 with rfl | hc0
  · exact isHomogeneous_zero _ _ _
  · have ha0 : a ≠ 0 := habc ▸ mul_ne_zero hc0 hb0
    have hc_hom : c.IsHomogeneous c.totalDegree := (habc ▸ ha).of_mul_left hb0
    have hdeg_a : a.totalDegree = da := ha.totalDegree ha0
    have hdeg_b : b.IsHomogeneous db := hb
    have hdeg_eq : da = c.totalDegree + db := by
      rw [← hdeg_a, ← hdeg_b.totalDegree hb0, habc, totalDegree_mul_of_isDomain hc0 hb0]
    have hsub : c.totalDegree = da - db := by omega
    rwa [← hsub]

private lemma sum_anti_symm_Icc {M : Type*} [AddCommGroup M] (N : ℕ)
    (a : ℕ → ℕ → M) (hdiag : ∀ k, a k k = 0) (hswap : ∀ j k, a j k = -a k j) :
    ∑ k ∈ Finset.Icc 1 N, ∑ j ∈ Finset.Icc 1 N, a j k = 0 := by
  induction N with
  | zero => simp
  | succ N ih =>
    have hsplit : Finset.Icc 1 (N + 1) = insert (N + 1) (Finset.Icc 1 N) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot : N + 1 ∉ Finset.Icc 1 N := by simp [Finset.mem_Icc]
    rw [hsplit]
    simp only [Finset.sum_insert hnot]
    rw [hdiag (N + 1), zero_add]
    have hinner :
        (∑ k ∈ Finset.Icc 1 N, (a (N + 1) k + ∑ j ∈ Finset.Icc 1 N, a j k)) =
          (∑ k ∈ Finset.Icc 1 N, a (N + 1) k) +
            ∑ k ∈ Finset.Icc 1 N, ∑ j ∈ Finset.Icc 1 N, a j k :=
      Finset.sum_add_distrib
    rw [hinner, ih, add_zero, ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    rw [hswap k (N + 1), neg_add_cancel]

private lemma homogeneousComponent_mul_add_mul_eq_zero {K : Type*} [Field K]
    {f g P Q : MvPolynomial (Fin 2) K}
    (hf : 1 ≤ f.totalDegree) (hfg : g.totalDegree = f.totalDegree)
    (hPQ : P * f + Q * g = 1) (i : ℕ) (hi : i ≤ P.totalDegree) :
    ∑ k ∈ Finset.range (min i f.totalDegree + 1),
      (homogeneousComponent (P.totalDegree - i + k) P *
        homogeneousComponent (f.totalDegree - k) f +
      homogeneousComponent (P.totalDegree - i + k) Q *
        homogeneousComponent (f.totalDegree - k) g) = 0 := by
  set n := f.totalDegree
  set m := P.totalDegree
  have hmQ : m = Q.totalDegree := totalDegree_eq_of_mul_add_mul_eq_one hf hfg hPQ
  have hcomp_one : homogeneousComponent (m + n - i) (1 : MvPolynomial (Fin 2) K) = 0 :=
    homogeneousComponent_eq_zero (m + n - i) 1 (by rw [totalDegree_one]; omega)
  have h0 : homogeneousComponent (m + n - i) (P * f + Q * g) = 0 := by
    rw [hPQ]; exact hcomp_one
  rw [map_add, homogeneousComponent_mul, homogeneousComponent_mul, ← Finset.sum_add_distrib] at h0
  have hzero_hi : ∀ r ∈ Finset.range (m + n - i + 1), r ∉ Finset.Icc (m - i) (m - i + min i n) →
      homogeneousComponent r P * homogeneousComponent (m + n - i - r) f +
        homogeneousComponent r Q * homogeneousComponent (m + n - i - r) g = 0 := by
    intro r hr hrnot
    have hr_le : r ≤ m + n - i := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    simp only [Finset.mem_Icc, not_and, not_le] at hrnot
    rcases lt_or_ge r (m - i) with hr_lt | hr_ge
    · have hf_gt : f.totalDegree < m + n - i - r := by omega
      have hg_gt : g.totalDegree < m + n - i - r := by omega
      rw [homogeneousComponent_eq_zero _ f hf_gt, homogeneousComponent_eq_zero _ g hg_gt,
        mul_zero, mul_zero, add_zero]
    · have hr_gt : m - i + min i n < r := hrnot hr_ge
      rcases le_or_gt (min i n) n with hmin_le | hmin_gt
      · have hr_gt_m : m < r := by omega
        have hP0 : homogeneousComponent r P = 0 := homogeneousComponent_eq_zero r P hr_gt_m
        have hQ0 : homogeneousComponent r Q = 0 :=
          homogeneousComponent_eq_zero r Q (by omega)
        rw [hP0, hQ0, zero_mul, zero_mul, add_zero]
      · omega
  have hsub : Finset.Icc (m - i) (m - i + min i n) ⊆ Finset.range (m + n - i + 1) := by
    intro r hr
    rw [Finset.mem_Icc] at hr
    rw [Finset.mem_range]
    omega
  rw [← Finset.sum_subset hsub hzero_hi] at h0
  rw [← h0]
  refine Finset.sum_bij (fun k _ ↦ m - i + k) ?_ ?_ ?_ ?_
  · intro k hk
    rw [Finset.mem_range] at hk
    rw [Finset.mem_Icc]
    omega
  · intro k₁ _ k₂ _ heq; omega
  · intro r hr
    rw [Finset.mem_Icc] at hr
    refine ⟨r - (m - i), Finset.mem_range.mpr (by omega), by omega⟩
  · intro k hk
    have hk_le : k ≤ min i n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hsub_eq : m + n - i - (m - i + k) = n - k := by omega
    rw [hsub_eq]

/-- Given a Bézout relation `P * f + Q * g = 1` over `K[x, y]` with `1 ≤ f.totalDegree`,
`g.totalDegree = f.totalDegree = n`, `m = P.totalDegree` (so `Q.totalDegree = m`), and any greatest
common divisor `φ` of the top homogeneous components `fₙ` and `gₙ`, there exist homogeneous
polynomials `α₀, ..., αₘ` (explicitly of homogeneous degree
`m + φ.totalDegree - n + i * (φ.totalDegree - 1)`)
such that for every `i ≤ m`,
`φ ^ (i + 1) * P_{m - i} = ∑ j ∈ range (min i n + 1), φ ^ j * α (i - j) * g_{n - j}` and
`-φ ^ (i + 1) * Q_{m - i} = ∑ j ∈ range (min i n + 1), φ ^ j * α (i - j) * f_{n - j}`. -/
theorem exists_homogeneous_associated_row_formula_of_isGCD {K : Type*} [Field K]
    {f g P Q φ : MvPolynomial (Fin 2) K}
    (hf : 1 ≤ f.totalDegree) (hfg : g.totalDegree = f.totalDegree)
    (hPQ : P * f + Q * g = 1)
    (hφf : φ ∣ homogeneousComponent f.totalDegree f)
    (hφg : φ ∣ homogeneousComponent g.totalDegree g)
    (hmax : ∀ d,
      d ∣ homogeneousComponent f.totalDegree f →
      d ∣ homogeneousComponent g.totalDegree g → d ∣ φ) :
    ∃ α : ℕ → MvPolynomial (Fin 2) K,
      (∀ i ≤ P.totalDegree,
        (α i).IsHomogeneous (P.totalDegree + φ.totalDegree - f.totalDegree +
          i * (φ.totalDegree - 1))) ∧
      ∀ i ≤ P.totalDegree,
        φ ^ (i + 1) * homogeneousComponent (P.totalDegree - i) P =
          ∑ j ∈ Finset.range (min i f.totalDegree + 1),
            φ ^ j * α (i - j) * homogeneousComponent (f.totalDegree - j) g ∧
        -(φ ^ (i + 1) * homogeneousComponent (P.totalDegree - i) Q) =
          ∑ j ∈ Finset.range (min i f.totalDegree + 1),
            φ ^ j * α (i - j) * homogeneousComponent (f.totalDegree - j) f := by
  classical
  set n := f.totalDegree
  set m := P.totalDegree
  have hf0 : f ≠ 0 := by rintro rfl; dsimp only [n] at hf; rw [totalDegree_zero] at hf; omega
  have hg0 : g ≠ 0 := by rintro rfl; dsimp only [n] at hfg; rw [totalDegree_zero] at hfg; omega
  have hP0 : P ≠ 0 := by
    rintro rfl
    rw [zero_mul, zero_add] at hPQ
    have hQ0 : Q ≠ 0 := left_ne_zero_of_mul (hPQ ▸ one_ne_zero)
    have hd := congrArg totalDegree hPQ
    rw [totalDegree_mul_of_isDomain hQ0 hg0, totalDegree_one, hfg] at hd
    omega
  set fn := homogeneousComponent n f
  set gn := homogeneousComponent n g
  have hfn0 : fn ≠ 0 := homogeneousComponent_totalDegree_ne_zero f hf0
  have hgn0 : gn ≠ 0 := by
    simpa [gn, n, hfg] using homogeneousComponent_totalDegree_ne_zero g hg0
  have hfn_hom : fn.IsHomogeneous n := homogeneousComponent_isHomogeneous n f
  have hgn_hom : gn.IsHomogeneous n := homogeneousComponent_isHomogeneous n g
  have huni : Module.IsUnimodular (MvPolynomial (Fin 2) K) ![f, g] :=
    isUnimodular_pair_iff.mpr ⟨P, Q, hPQ⟩
  have hφ_deg1 : 1 ≤ φ.totalDegree := by
    refine one_le_totalDegree_of_isGCD_homogeneousComponent huni hf (by omega) hφf ?_ ?_
    · simpa [hfg] using hφg
    · intro d hdf hdg
      exact hmax d hdf (by simpa [hfg] using hdg)
  have hφ0 : φ ≠ 0 := by rintro rfl; simp at hφ_deg1
  obtain ⟨h₁, hfn_eq⟩ := hφf
  obtain ⟨h₂, hgn_eq⟩ := by simpa [hfg] using hφg
  have hh₁0 : h₁ ≠ 0 := right_ne_zero_of_mul (hfn_eq ▸ hfn0)
  have hh₂0 : h₂ ≠ 0 := right_ne_zero_of_mul (by rw [← hgn_eq]; exact hgn0)
  have hh_ne : h₁ ≠ 0 ∨ h₂ ≠ 0 := Or.inl hh₁0
  have hrel : IsRelPrime h₁ h₂ := fun d hd₁ hd₂ ↦ by
    have hdφ : φ * d ∣ φ * 1 := by
      simpa only [mul_one] using
        hmax (φ * d) (hfn_eq ▸ mul_dvd_mul_left φ hd₁) (by
          rw [hfg]; exact hgn_eq ▸ mul_dvd_mul_left φ hd₂)
    exact isUnit_iff_dvd_one.mpr ((mul_dvd_mul_iff_left hφ0).mp hdφ)
  have hφ_hom : φ.IsHomogeneous φ.totalDegree := (hfn_eq ▸ hfn_hom).of_mul_left hh₁0
  have hh₁_hom : h₁.IsHomogeneous (n - φ.totalDegree) :=
    isHomogeneous_of_mul_right_exact hfn_hom hφ_hom hφ0 (by rw [hfn_eq, mul_comm])
  have hh₂_hom : h₂.IsHomogeneous (n - φ.totalDegree) :=
    isHomogeneous_of_mul_right_exact hgn_hom hφ_hom hφ0 (by
      change gn = h₂ * φ; rw [mul_comm]; exact hgn_eq)
  have hφ_deg_le : φ.totalDegree ≤ n := by
    have hd := congrArg totalDegree hfn_eq
    rw [hfn_hom.totalDegree hfn0, totalDegree_mul_of_isDomain hφ0 hh₁0] at hd
    omega
  have hmφ_ge_n : n ≤ m + φ.totalDegree := by
    have hcomp := homogeneousComponent_mul_add_mul_eq_zero hf hfg hPQ 0 (Nat.zero_le m)
    simp only [Nat.sub_zero] at hcomp
    rw [min_eq_left (Nat.zero_le n), zero_add, Finset.sum_range_one] at hcomp
    have htop0 : homogeneousComponent m P * (φ * h₁) +
        homogeneousComponent m Q * (φ * h₂) = 0 := by
      simpa [fn, gn, ← hfn_eq, ← hgn_eq] using hcomp
    have htop0' : (homogeneousComponent m P * h₁ + homogeneousComponent m Q * h₂) * φ = 0 := by
      linear_combination htop0
    have htop_red : homogeneousComponent m P * h₁ + homogeneousComponent m Q * h₂ = 0 :=
      (mul_eq_zero.mp htop0').resolve_right hφ0
    obtain ⟨α₀, hP_eq, _⟩ := exists_eq_mul_of_relPrime_of_mul_add_mul_eq_zero hh_ne hrel htop_red
    have hPm0 : homogeneousComponent m P ≠ 0 := homogeneousComponent_totalDegree_ne_zero P hP0
    have hα₀0 : α₀ ≠ 0 := left_ne_zero_of_mul (hP_eq ▸ hPm0)
    have hα₀_hom : α₀.IsHomogeneous α₀.totalDegree :=
      (hP_eq ▸ homogeneousComponent_isHomogeneous m P).of_mul_left hh₂0
    have hd := congrArg totalDegree hP_eq
    rw [(homogeneousComponent_isHomogeneous m P).totalDegree hPm0,
      totalDegree_mul_of_isDomain hα₀0 hh₂0, hh₂_hom.totalDegree hh₂0] at hd
    omega
  have hstep : ∀ i : ℕ, i ≤ m →
      ∀ (α_prev : ℕ → MvPolynomial (Fin 2) K),
      (∀ r, r < i →
        (α_prev r).IsHomogeneous (m + φ.totalDegree - n + r * (φ.totalDegree - 1))) →
      (∀ r, r < i →
        φ ^ (r + 1) * homogeneousComponent (m - r) P =
          ∑ j ∈ Finset.range (min r n + 1),
            φ ^ j * α_prev (r - j) * homogeneousComponent (n - j) g ∧
        -(φ ^ (r + 1) * homogeneousComponent (m - r) Q) =
          ∑ j ∈ Finset.range (min r n + 1),
            φ ^ j * α_prev (r - j) * homogeneousComponent (n - j) f) →
      ∃ αi : MvPolynomial (Fin 2) K,
        αi.IsHomogeneous (m + φ.totalDegree - n + i * (φ.totalDegree - 1)) ∧
        φ ^ (i + 1) * homogeneousComponent (m - i) P =
          (∑ j ∈ Finset.Icc 1 (min i n),
            φ ^ j * α_prev (i - j) * homogeneousComponent (n - j) g) + αi * gn ∧
        -(φ ^ (i + 1) * homogeneousComponent (m - i) Q) =
          (∑ j ∈ Finset.Icc 1 (min i n),
            φ ^ j * α_prev (i - j) * homogeneousComponent (n - j) f) + αi * fn := by
    intro i hi α_prev hα_hom hα_eq
    let S_g : MvPolynomial (Fin 2) K :=
      ∑ k ∈ Finset.Icc 1 (min i n),
        φ ^ (k - 1) * α_prev (i - k) * homogeneousComponent (n - k) g
    let S_f : MvPolynomial (Fin 2) K :=
      ∑ k ∈ Finset.Icc 1 (min i n),
        φ ^ (k - 1) * α_prev (i - k) * homogeneousComponent (n - k) f
    let A' : MvPolynomial (Fin 2) K := φ ^ i * homogeneousComponent (m - i) P - S_g
    let B' : MvPolynomial (Fin 2) K := φ ^ i * homogeneousComponent (m - i) Q + S_f
    have hcomp := homogeneousComponent_mul_add_mul_eq_zero hf hfg hPQ i hi
    have hmul_eq : φ ^ (i + 1) *
        (∑ k ∈ Finset.range (min i n + 1),
          (homogeneousComponent (m - i + k) P * homogeneousComponent (n - k) f +
           homogeneousComponent (m - i + k) Q * homogeneousComponent (n - k) g)) = 0 := by
      rw [hcomp, mul_zero]
    rw [Finset.mul_sum] at hmul_eq
    have hsplit_range : ∀ F : ℕ → MvPolynomial (Fin 2) K,
        ∑ k ∈ Finset.range (min i n + 1), F k = F 0 + ∑ k ∈ Finset.Icc 1 (min i n), F k := by
      intro F
      have hIcc : Finset.range (min i n + 1) = insert 0 (Finset.Icc 1 (min i n)) := by
        ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
      rw [hIcc, Finset.sum_insert (by simp [Finset.mem_Icc])]
    rw [hsplit_range] at hmul_eq
    have hterm0 :
        φ ^ (i + 1) * (homogeneousComponent (m - i + 0) P * homogeneousComponent (n - 0) f +
          homogeneousComponent (m - i + 0) Q * homogeneousComponent (n - 0) g) =
        φ ^ (i + 1) * homogeneousComponent (m - i) P * fn +
          φ ^ (i + 1) * homogeneousComponent (m - i) Q * gn := by
      simp only [add_zero, Nat.sub_zero, fn, gn]
      ring
    have hterm_k : ∀ k ∈ Finset.Icc 1 (min i n),
        φ ^ (i + 1) * (homogeneousComponent (m - i + k) P * homogeneousComponent (n - k) f +
          homogeneousComponent (m - i + k) Q * homogeneousComponent (n - k) g) =
        φ ^ k * (φ ^ (i - k + 1) * homogeneousComponent (m - (i - k)) P) *
            homogeneousComponent (n - k) f +
          φ ^ k * (φ ^ (i - k + 1) * homogeneousComponent (m - (i - k)) Q) *
            homogeneousComponent (n - k) g := by
      intro k hk
      rw [Finset.mem_Icc] at hk
      have hsub_m : m - i + k = m - (i - k) := by omega
      have hpow : φ ^ (i + 1) = φ ^ k * φ ^ (i - k + 1) := by
        rw [← pow_add]; congr 1; omega
      rw [hsub_m, hpow]
      ring
    rw [hterm0, Finset.sum_congr rfl hterm_k] at hmul_eq
    have hsub_ih : ∀ k ∈ Finset.Icc 1 (min i n),
        φ ^ k * (φ ^ (i - k + 1) * homogeneousComponent (m - (i - k)) P) *
            homogeneousComponent (n - k) f +
          φ ^ k * (φ ^ (i - k + 1) * homogeneousComponent (m - (i - k)) Q) *
            homogeneousComponent (n - k) g =
        φ ^ k *
          ((∑ j ∈ Finset.range (min (i - k) n + 1),
            φ ^ j * α_prev (i - k - j) * homogeneousComponent (n - j) g) *
              homogeneousComponent (n - k) f -
          (∑ j ∈ Finset.range (min (i - k) n + 1),
            φ ^ j * α_prev (i - k - j) * homogeneousComponent (n - j) f) *
              homogeneousComponent (n - k) g) := by
      intro k hk
      rw [Finset.mem_Icc] at hk
      obtain ⟨hP_ih, hQ_ih⟩ := hα_eq (i - k) (by omega)
      have hQ_pos : φ ^ (i - k + 1) * homogeneousComponent (m - (i - k)) Q =
          -(∑ j ∈ Finset.range (min (i - k) n + 1),
            φ ^ j * α_prev (i - k - j) * homogeneousComponent (n - j) f) := by
        linear_combination -hQ_ih
      rw [hP_ih, hQ_pos]
      ring
    rw [Finset.sum_congr rfl hsub_ih] at hmul_eq
    have hsplit_inner : ∀ k ∈ Finset.Icc 1 (min i n),
        φ ^ k *
          ((∑ j ∈ Finset.range (min (i - k) n + 1),
            φ ^ j * α_prev (i - k - j) * homogeneousComponent (n - j) g) *
              homogeneousComponent (n - k) f -
          (∑ j ∈ Finset.range (min (i - k) n + 1),
            φ ^ j * α_prev (i - k - j) * homogeneousComponent (n - j) f) *
              homogeneousComponent (n - k) g) =
        (φ ^ k * α_prev (i - k) * homogeneousComponent (n - k) f * gn -
         φ ^ k * α_prev (i - k) * homogeneousComponent (n - k) g * fn) +
        ∑ j ∈ Finset.Icc 1 (min i n),
          if j + k ≤ i then
            φ ^ (j + k) * α_prev (i - (j + k)) *
              (homogeneousComponent (n - j) g * homogeneousComponent (n - k) f -
               homogeneousComponent (n - j) f * homogeneousComponent (n - k) g)
          else 0 := by
      intro k hk
      rw [Finset.mem_Icc] at hk
      have hrange_split : ∀ F : ℕ → MvPolynomial (Fin 2) K,
          ∑ j ∈ Finset.range (min (i - k) n + 1), F j =
            F 0 + ∑ j ∈ Finset.Icc 1 (min (i - k) n), F j := by
        intro F
        have hIcc : Finset.range (min (i - k) n + 1) = insert 0 (Finset.Icc 1 (min (i - k) n)) := by
          ext j; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
        rw [hIcc, Finset.sum_insert (by simp [Finset.mem_Icc])]
      have hIcc_filter : ∀ G : ℕ → MvPolynomial (Fin 2) K,
          ∑ j ∈ Finset.Icc 1 (min (i - k) n), G j =
            ∑ j ∈ Finset.Icc 1 (min i n), if j + k ≤ i then G j else 0 := by
        intro G
        rw [← Finset.sum_filter]
        have hfilt : (Finset.Icc 1 (min i n)).filter (fun j ↦ j + k ≤ i) =
            Finset.Icc 1 (min (i - k) n) := by
          ext j; simp only [Finset.mem_filter, Finset.mem_Icc]; omega
        rw [hfilt]
      let Gg : ℕ → MvPolynomial (Fin 2) K := fun j ↦
        φ ^ j * α_prev (i - k - j) * homogeneousComponent (n - j) g
      let Gf : ℕ → MvPolynomial (Fin 2) K := fun j ↦
        φ ^ j * α_prev (i - k - j) * homogeneousComponent (n - j) f
      rw [hrange_split Gg, hrange_split Gf]
      have hGg0 : Gg 0 = α_prev (i - k) * gn := by simp [Gg, gn]
      have hGf0 : Gf 0 = α_prev (i - k) * fn := by simp [Gf, fn]
      rw [hGg0, hGf0]
      have hsub_sum :
          φ ^ k * (((α_prev (i - k) * gn + ∑ j ∈ Finset.Icc 1 (min (i - k) n), Gg j) *
            homogeneousComponent (n - k) f) -
            ((α_prev (i - k) * fn + ∑ j ∈ Finset.Icc 1 (min (i - k) n), Gf j) *
              homogeneousComponent (n - k) g)) =
          (φ ^ k * α_prev (i - k) * homogeneousComponent (n - k) f * gn -
            φ ^ k * α_prev (i - k) * homogeneousComponent (n - k) g * fn) +
          ∑ j ∈ Finset.Icc 1 (min (i - k) n),
            φ ^ k * (Gg j * homogeneousComponent (n - k) f -
              Gf j * homogeneousComponent (n - k) g) := by
        rw [add_mul, add_mul, Finset.sum_mul, Finset.sum_mul]
        have hdist :
            φ ^ k * ((α_prev (i - k) * gn * homogeneousComponent (n - k) f +
              ∑ j ∈ Finset.Icc 1 (min (i - k) n), Gg j * homogeneousComponent (n - k) f) -
              (α_prev (i - k) * fn * homogeneousComponent (n - k) g +
              ∑ j ∈ Finset.Icc 1 (min (i - k) n), Gf j * homogeneousComponent (n - k) g)) =
            (φ ^ k * α_prev (i - k) * homogeneousComponent (n - k) f * gn -
              φ ^ k * α_prev (i - k) * homogeneousComponent (n - k) g * fn) +
            ((∑ j ∈ Finset.Icc 1 (min (i - k) n), φ ^ k * (Gg j * homogeneousComponent (n - k) f)) -
              ∑ j ∈ Finset.Icc 1 (min (i - k) n),
                φ ^ k * (Gf j * homogeneousComponent (n - k) g)) := by
          rw [mul_sub, mul_add, mul_add, Finset.mul_sum, Finset.mul_sum]
          ring
        rw [hdist, ← Finset.sum_sub_distrib]
        congr 1
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        ring
      rw [hsub_sum]
      congr 1
      rw [hIcc_filter]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases hjk : j + k ≤ i
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd hjk h, ite_eq_left_iff.mpr fun h ↦ absurd hjk h]
        have hsub_idx : i - k - j = i - (j + k) := by omega
        have hpow_jk : φ ^ (j + k) = φ ^ k * φ ^ j := by rw [pow_add, mul_comm]
        simp_rw [Gg, Gf, hsub_idx, hpow_jk]
        ring
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hjk,
          ite_eq_right_iff.mpr fun h ↦ absurd h hjk]
    rw [Finset.sum_congr rfl hsplit_inner, Finset.sum_add_distrib] at hmul_eq
    have hdouble_zero :
        (∑ k ∈ Finset.Icc 1 (min i n), ∑ j ∈ Finset.Icc 1 (min i n),
          if j + k ≤ i then
            φ ^ (j + k) * α_prev (i - (j + k)) *
              (homogeneousComponent (n - j) g * homogeneousComponent (n - k) f -
               homogeneousComponent (n - j) f * homogeneousComponent (n - k) g)
          else 0) = 0 := by
      let term : ℕ → ℕ → MvPolynomial (Fin 2) K := fun j k ↦
        if j + k ≤ i then
          φ ^ (j + k) * α_prev (i - (j + k)) *
            (homogeneousComponent (n - j) g * homogeneousComponent (n - k) f -
             homogeneousComponent (n - j) f * homogeneousComponent (n - k) g)
        else 0
      change (∑ k ∈ Finset.Icc 1 (min i n), ∑ j ∈ Finset.Icc 1 (min i n), term j k) = 0
      refine sum_anti_symm_Icc (min i n) term ?_ ?_
      · intro k
        by_cases hk : k + k ≤ i
        · simp only [term, ite_eq_left_iff.mpr fun h ↦ absurd hk h]
          ring
        · simp [term, hk]
      · intro j k
        by_cases hjk : j + k ≤ i
        · have hkj : k + j ≤ i := by omega
          simp only [term, ite_eq_left_iff.mpr fun h ↦ absurd hjk h,
            ite_eq_left_iff.mpr fun h ↦ absurd hkj h]
          have hadd : j + k = k + j := add_comm j k
          simp_rw [hadd]
          ring
        · have hkj : ¬ (k + j ≤ i) := by omega
          simp [term, hjk, hkj]
    rw [hdouble_zero, add_zero] at hmul_eq
    have hSg_mul : φ * S_g = ∑ k ∈ Finset.Icc 1 (min i n),
        φ ^ k * α_prev (i - k) * homogeneousComponent (n - k) g := by
      simp only [S_g, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [Finset.mem_Icc] at hk
      have hk1 : φ * φ ^ (k - 1) = φ ^ k := by
        have : k = 1 + (k - 1) := by omega
        conv_rhs => rw [this, pow_add, pow_one]
      calc φ * (φ ^ (k - 1) * α_prev (i - k) * homogeneousComponent (n - k) g)
          = (φ * φ ^ (k - 1)) * α_prev (i - k) * homogeneousComponent (n - k) g := by ring
        _ = φ ^ k * α_prev (i - k) * homogeneousComponent (n - k) g := by rw [hk1]
    have hSf_mul : φ * S_f = ∑ k ∈ Finset.Icc 1 (min i n),
        φ ^ k * α_prev (i - k) * homogeneousComponent (n - k) f := by
      simp only [S_f, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [Finset.mem_Icc] at hk
      have hk1 : φ * φ ^ (k - 1) = φ ^ k := by
        have : k = 1 + (k - 1) := by omega
        conv_rhs => rw [this, pow_add, pow_one]
      calc φ * (φ ^ (k - 1) * α_prev (i - k) * homogeneousComponent (n - k) f)
          = (φ * φ ^ (k - 1)) * α_prev (i - k) * homogeneousComponent (n - k) f := by ring
        _ = φ ^ k * α_prev (i - k) * homogeneousComponent (n - k) f := by rw [hk1]
    have hS_lin : φ ^ (i + 1) * homogeneousComponent (m - i) P * fn +
        φ ^ (i + 1) * homogeneousComponent (m - i) Q * gn +
        (∑ k ∈ Finset.Icc 1 (min i n),
          (φ ^ k * α_prev (i - k) * homogeneousComponent (n - k) f * gn -
           φ ^ k * α_prev (i - k) * homogeneousComponent (n - k) g * fn)) =
        φ * (A' * fn + B' * gn) := by
      have hsum_split :
          (∑ k ∈ Finset.Icc 1 (min i n),
            (φ ^ k * α_prev (i - k) * homogeneousComponent (n - k) f * gn -
             φ ^ k * α_prev (i - k) * homogeneousComponent (n - k) g * fn)) =
          (φ * S_f) * gn - (φ * S_g) * fn := by
        rw [Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.sum_mul, hSf_mul, hSg_mul]
      rw [hsum_split]
      dsimp only [A', B']
      ring
    rw [hS_lin] at hmul_eq
    have hAB_fg : A' * fn + B' * gn = 0 := (mul_eq_zero.mp hmul_eq).resolve_left hφ0
    have hAB_h : (A' * h₁ + B' * h₂) * φ = 0 := by
      have : A' * (φ * h₁) + B' * (φ * h₂) = 0 := by simpa [← hfn_eq, ← hgn_eq] using hAB_fg
      linear_combination this
    have hAB_0 : A' * h₁ + B' * h₂ = 0 := (mul_eq_zero.mp hAB_h).resolve_right hφ0
    obtain ⟨αi, hA'_eq, hB'_eq⟩ := exists_eq_mul_of_relPrime_of_mul_add_mul_eq_zero hh_ne hrel hAB_0
    have hA'_hom : A'.IsHomogeneous (i * φ.totalDegree + (m - i)) := by
      refine IsHomogeneous.sub ?_ ?_
      · have h1 : (φ ^ i).IsHomogeneous (i * φ.totalDegree) := by
          simpa [smul_eq_mul, mul_comm] using hφ_hom.pow i
        exact h1.mul (homogeneousComponent_isHomogeneous (m - i) P)
      · refine IsHomogeneous.sum (Finset.Icc 1 (min i n)) _ (i * φ.totalDegree + (m - i))
          fun k hk ↦ ?_
        rw [Finset.mem_Icc] at hk
        have h1 : (φ ^ (k - 1)).IsHomogeneous ((k - 1) * φ.totalDegree) := by
          simpa [smul_eq_mul, mul_comm] using hφ_hom.pow (k - 1)
        have hk_le_i : k ≤ i := hk.2.trans (min_le_left i n)
        have h2 := hα_hom (i - k) (by omega)
        have h3 : (homogeneousComponent (n - k) g).IsHomogeneous (n - k) :=
          homogeneousComponent_isHomogeneous (n - k) g
        have hdeg : (k - 1) * φ.totalDegree +
            (m + φ.totalDegree - n + (i - k) * (φ.totalDegree - 1)) + (n - k) =
            i * φ.totalDegree + (m - i) := by
          have hk_le_n : k ≤ n := hk.2.trans (min_le_right i n)
          have hk1 : 1 ≤ k := hk.1
          zify [hk1, hk_le_i, hk_le_n, hi, hφ_deg1, hmφ_ge_n, hφ_deg_le]
          ring
        rw [← hdeg]
        exact (h1.mul h2).mul h3
    have hαi_hom : αi.IsHomogeneous (m + φ.totalDegree - n + i * (φ.totalDegree - 1)) := by
      have hsub_deg : i * φ.totalDegree + (m - i) - (n - φ.totalDegree) =
          m + φ.totalDegree - n + i * (φ.totalDegree - 1) := by
        have hin : n - φ.totalDegree ≤ i * φ.totalDegree + (m - i) := by
          zify [hi, hφ_deg1, hmφ_ge_n, hφ_deg_le]
          nlinarith [show (0 : ℤ) ≤ i from Int.natCast_nonneg i,
            show (1 : ℤ) ≤ φ.totalDegree from Int.ofNat_le.mpr hφ_deg1]
        zify [hin, hi, hφ_deg1, hmφ_ge_n, hφ_deg_le]
        ring
      rw [← hsub_deg]
      exact isHomogeneous_of_mul_right_exact hA'_hom hh₂_hom hh₂0 hA'_eq
    refine ⟨αi, hαi_hom, ?_, ?_⟩
    · have hmulA := congrArg (fun t ↦ φ * t) hA'_eq
      have hlhs : φ * A' = φ ^ (i + 1) * homogeneousComponent (m - i) P -
          ∑ j ∈ Finset.Icc 1 (min i n),
            φ ^ j * α_prev (i - j) * homogeneousComponent (n - j) g := by
        dsimp only [A']
        rw [mul_sub, ← mul_assoc, ← pow_succ', hSg_mul]
      have hrhs : φ * (αi * h₂) = αi * gn := by
        calc φ * (αi * h₂) = αi * (φ * h₂) := by ring
          _ = αi * gn := by rw [← hgn_eq]
      rw [hlhs, hrhs] at hmulA
      linear_combination hmulA
    · have hmulB := congrArg (fun t ↦ φ * t) hB'_eq
      have hlhs : φ * B' = φ ^ (i + 1) * homogeneousComponent (m - i) Q +
          ∑ j ∈ Finset.Icc 1 (min i n),
            φ ^ j * α_prev (i - j) * homogeneousComponent (n - j) f := by
        dsimp only [B']
        rw [mul_add, ← mul_assoc, ← pow_succ', hSf_mul]
      have hrhs : φ * (-αi * h₁) = -(αi * fn) := by
        calc φ * (-αi * h₁) = -(αi * (φ * h₁)) := by ring
          _ = -(αi * fn) := by rw [← hfn_eq]
      rw [hlhs, hrhs] at hmulB
      linear_combination -hmulB
  have hprefix : ∀ N : ℕ, ∃ α : ℕ → MvPolynomial (Fin 2) K,
      (∀ i < N, i ≤ m →
        (α i).IsHomogeneous (m + φ.totalDegree - n + i * (φ.totalDegree - 1))) ∧
      (∀ i < N, i ≤ m →
        φ ^ (i + 1) * homogeneousComponent (m - i) P =
          ∑ j ∈ Finset.range (min i n + 1),
            φ ^ j * α (i - j) * homogeneousComponent (n - j) g ∧
        -(φ ^ (i + 1) * homogeneousComponent (m - i) Q) =
          ∑ j ∈ Finset.range (min i n + 1),
            φ ^ j * α (i - j) * homogeneousComponent (n - j) f) := by
    intro N
    induction N with
    | zero => exact ⟨fun _ ↦ 0, fun i hi ↦ absurd hi (Nat.not_lt_zero i),
        fun i hi ↦ absurd hi (Nat.not_lt_zero i)⟩
    | succ N ih =>
      obtain ⟨α, hα_hom, hα_eq⟩ := ih
      by_cases hNm : N ≤ m
      · obtain ⟨αN, hαN_hom, hP_N, hQ_N⟩ :=
          hstep N hNm α (fun r hr ↦ hα_hom r hr (by omega)) (fun r hr ↦ hα_eq r hr (by omega))
        let α' : ℕ → MvPolynomial (Fin 2) K := fun i ↦ if i = N then αN else α i
        refine ⟨α', fun i hi him ↦ ?_, fun i hi him ↦ ?_⟩
        · rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hilt | hEq
          · simp [α', Nat.ne_of_lt hilt, hα_hom i hilt him]
          · rw [hEq]; simp [α', hαN_hom]
        · have hsplit_range : ∀ (r : ℕ) (F : ℕ → MvPolynomial (Fin 2) K),
              ∑ j ∈ Finset.range (min r n + 1), F j =
                F 0 + ∑ j ∈ Finset.Icc 1 (min r n), F j := by
            intro r F
            have hIcc : Finset.range (min r n + 1) = insert 0 (Finset.Icc 1 (min r n)) := by
              ext j; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
            rw [hIcc, Finset.sum_insert (by simp [Finset.mem_Icc])]
          rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hilt | hEq
          · obtain ⟨hP_i, hQ_i⟩ := hα_eq i hilt him
            have hsum_g :
                (∑ j ∈ Finset.range (min i n + 1),
                  φ ^ j * α' (i - j) * homogeneousComponent (n - j) g) =
                ∑ j ∈ Finset.range (min i n + 1),
                  φ ^ j * α (i - j) * homogeneousComponent (n - j) g := by
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              have hne : i - j ≠ N := by omega
              simp [α', hne]
            have hsum_f :
                (∑ j ∈ Finset.range (min i n + 1),
                  φ ^ j * α' (i - j) * homogeneousComponent (n - j) f) =
                ∑ j ∈ Finset.range (min i n + 1),
                  φ ^ j * α (i - j) * homogeneousComponent (n - j) f := by
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              have hne : i - j ≠ N := by omega
              simp [α', hne]
            rw [hsum_g, hsum_f]
            exact ⟨hP_i, hQ_i⟩
          · rw [hEq, hsplit_range N, hsplit_range N]
            have h0g : φ ^ 0 * α' (N - 0) * homogeneousComponent (n - 0) g = αN * gn := by
              simp [α', gn]
            have h0f : φ ^ 0 * α' (N - 0) * homogeneousComponent (n - 0) f = αN * fn := by
              simp [α', fn]
            have htail_g :
                (∑ j ∈ Finset.Icc 1 (min N n),
                  φ ^ j * α' (N - j) * homogeneousComponent (n - j) g) =
                ∑ j ∈ Finset.Icc 1 (min N n),
                  φ ^ j * α (N - j) * homogeneousComponent (n - j) g := by
              refine Finset.sum_congr rfl fun j hj ↦ ?_
              rw [Finset.mem_Icc] at hj
              have hne : N - j ≠ N := by omega
              simp [α', hne]
            have htail_f :
                (∑ j ∈ Finset.Icc 1 (min N n),
                  φ ^ j * α' (N - j) * homogeneousComponent (n - j) f) =
                ∑ j ∈ Finset.Icc 1 (min N n),
                  φ ^ j * α (N - j) * homogeneousComponent (n - j) f := by
              refine Finset.sum_congr rfl fun j hj ↦ ?_
              rw [Finset.mem_Icc] at hj
              have hne : N - j ≠ N := by omega
              simp [α', hne]
            rw [h0g, h0f, htail_g, htail_f, add_comm (αN * gn), add_comm (αN * fn)]
            exact ⟨hP_N, hQ_N⟩
      · refine ⟨α, fun i hi him ↦ hα_hom i (by omega) him,
          fun i hi him ↦ hα_eq i (by omega) him⟩
  obtain ⟨α, hα_hom, hα_eq⟩ := hprefix (m + 1)
  exact ⟨α, fun i hi ↦ hα_hom i (Nat.lt_succ_of_le hi) hi,
    fun i hi ↦ hα_eq i (Nat.lt_succ_of_le hi) hi⟩

/-- Existential homogeneous-component formula for associated Bézout rows using the canonical
`UniqueFactorizationMonoid.toGCDMonoid` greatest common divisor `φ = gcd fₙ gₙ`. -/
theorem exists_homogeneous_associated_row_formula {K : Type*} [Field K]
    {f g P Q : MvPolynomial (Fin 2) K}
    (hf : 1 ≤ f.totalDegree) (hfg : g.totalDegree = f.totalDegree)
    (hPQ : P * f + Q * g = 1) :
    let _ : GCDMonoid (MvPolynomial (Fin 2) K) :=
      UniqueFactorizationMonoid.toGCDMonoid (MvPolynomial (Fin 2) K)
    let φ : MvPolynomial (Fin 2) K :=
      gcd (homogeneousComponent f.totalDegree f) (homogeneousComponent g.totalDegree g)
    ∃ α : ℕ → MvPolynomial (Fin 2) K,
      (∀ i ≤ P.totalDegree, ∃ d : ℕ, (α i).IsHomogeneous d) ∧
      ∀ i ≤ P.totalDegree,
        φ ^ (i + 1) * homogeneousComponent (P.totalDegree - i) P =
          ∑ j ∈ Finset.range (min i f.totalDegree + 1),
            φ ^ j * α (i - j) * homogeneousComponent (f.totalDegree - j) g ∧
        -(φ ^ (i + 1) * homogeneousComponent (P.totalDegree - i) Q) =
          ∑ j ∈ Finset.range (min i f.totalDegree + 1),
            φ ^ j * α (i - j) * homogeneousComponent (f.totalDegree - j) f := by
  let _ : GCDMonoid (MvPolynomial (Fin 2) K) :=
    UniqueFactorizationMonoid.toGCDMonoid (MvPolynomial (Fin 2) K)
  set φ := gcd (homogeneousComponent f.totalDegree f) (homogeneousComponent g.totalDegree g)
  obtain ⟨α, hα_hom, hα_eq⟩ := exists_homogeneous_associated_row_formula_of_isGCD hf hfg hPQ
    (gcd_dvd_left _ _) (gcd_dvd_right _ _) (fun d hd₁ hd₂ ↦ dvd_gcd hd₁ hd₂)
  exact ⟨α, fun i hi ↦ ⟨_, hα_hom i hi⟩, hα_eq⟩

/-- Concrete non-vacuity witness over any field `K`: for `f = x^2`, `g = x * y + 1`, `P = y^2`,
and `Q = 1 - x * y` (all nonconstant of total degree `2` with `P * f + Q * g = 1`), `φ = x` is a
greatest common divisor of `f₂ = x^2` and `g₂ = x * y`, and the homogeneous polynomials
`α₀ = y`, `α₁ = 0`, `α₂ = -x` satisfy the associated-row homogeneous-component identities for all
`i ≤ 2`. -/
theorem associated_row_formula_witness {K : Type*} [Field K] :
    let f : MvPolynomial (Fin 2) K := X 0 ^ 2
    let g : MvPolynomial (Fin 2) K := X 0 * X 1 + 1
    let P : MvPolynomial (Fin 2) K := X 1 ^ 2
    let Q : MvPolynomial (Fin 2) K := 1 - X 0 * X 1
    let φ : MvPolynomial (Fin 2) K := X 0
    let α : ℕ → MvPolynomial (Fin 2) K
      | 0 => X 1
      | 1 => 0
      | 2 => -X 0
      | _ => 0
    1 ≤ f.totalDegree ∧ 1 ≤ g.totalDegree ∧ 1 ≤ P.totalDegree ∧ 1 ≤ Q.totalDegree ∧
      f.totalDegree = 2 ∧ g.totalDegree = 2 ∧ P.totalDegree = 2 ∧ Q.totalDegree = 2 ∧
      P * f + Q * g = 1 ∧
      φ ∣ homogeneousComponent 2 f ∧ φ ∣ homogeneousComponent 2 g ∧
      (∀ i ≤ 2, ∃ d : ℕ, (α i).IsHomogeneous d) ∧
      ∀ i ≤ 2,
        φ ^ (i + 1) * homogeneousComponent (2 - i) P =
          ∑ j ∈ Finset.range (min i 2 + 1),
            φ ^ j * α (i - j) * homogeneousComponent (2 - j) g ∧
        -(φ ^ (i + 1) * homogeneousComponent (2 - i) Q) =
          ∑ j ∈ Finset.range (min i 2 + 1),
            φ ^ j * α (i - j) * homogeneousComponent (2 - j) f := by
  intro f g P Q φ α
  have hf_hom : f.IsHomogeneous 2 := by
    simpa [f] using (isHomogeneous_X (R := K) (0 : Fin 2)).pow 2
  have hP_hom : P.IsHomogeneous 2 := by
    simpa [P] using (isHomogeneous_X (R := K) (1 : Fin 2)).pow 2
  have hxy_hom : (X 0 * X 1 : MvPolynomial (Fin 2) K).IsHomogeneous 2 := by
    simpa using (isHomogeneous_X (R := K) (0 : Fin 2)).mul (isHomogeneous_X (R := K) 1)
  have hf0 : f ≠ 0 := pow_ne_zero 2 (X_ne_zero 0)
  have hP0 : P ≠ 0 := pow_ne_zero 2 (X_ne_zero 1)
  have hxy0 : (X 0 * X 1 : MvPolynomial (Fin 2) K) ≠ 0 :=
    mul_ne_zero (X_ne_zero 0) (X_ne_zero 1)
  have hcomp_zero_C : ∀ c : K, homogeneousComponent 2 (C c : MvPolynomial (Fin 2) K) = 0 :=
    fun c ↦ homogeneousComponent_eq_zero 2 (C c) (by simp)
  have hcomp_one_C : ∀ c : K, homogeneousComponent 1 (C c : MvPolynomial (Fin 2) K) = 0 :=
    fun c ↦ homogeneousComponent_eq_zero 1 (C c) (by simp)
  have hg_deg : g.totalDegree = 2 := by
    have hle : g.totalDegree ≤ 2 := by
      refine (totalDegree_add _ _).trans (max_le ?_ (by simp))
      exact le_of_eq (hxy_hom.totalDegree hxy0)
    have hcomp2 : homogeneousComponent 2 g ≠ 0 := by
      rw [show g = X 0 * X 1 + C 1 from rfl, map_add, homogeneousComponent_eq_self hxy_hom,
        hcomp_zero_C 1, add_zero]
      exact hxy0
    have hge : 2 ≤ g.totalDegree := by
      by_contra! hlt
      exact hcomp2 (homogeneousComponent_eq_zero 2 g hlt)
    omega
  have hQ_deg : Q.totalDegree = 2 := by
    have hle : Q.totalDegree ≤ 2 := by
      refine (totalDegree_sub _ _).trans (max_le (by simp) ?_)
      exact le_of_eq (hxy_hom.totalDegree hxy0)
    have hcomp2 : homogeneousComponent 2 Q ≠ 0 := by
      rw [show Q = C 1 - X 0 * X 1 from rfl, map_sub, homogeneousComponent_eq_self hxy_hom,
        hcomp_zero_C 1, zero_sub, neg_ne_zero]
      exact hxy0
    have hge : 2 ≤ Q.totalDegree := by
      by_contra! hlt
      exact hcomp2 (homogeneousComponent_eq_zero 2 Q hlt)
    omega
  have hf_deg : f.totalDegree = 2 := hf_hom.totalDegree hf0
  have hP_deg : P.totalDegree = 2 := hP_hom.totalDegree hP0
  have hf_comp2 : homogeneousComponent 2 f = X 0 ^ 2 := homogeneousComponent_eq_self hf_hom
  have hf_comp1 : homogeneousComponent 1 f = 0 := by
    rw [homogeneousComponent_of_mem hf_hom, ite_eq_right_iff.mpr (fun h ↦ by cases h)]
  have hf_comp0 : homogeneousComponent 0 f = 0 := by
    rw [homogeneousComponent_of_mem hf_hom, ite_eq_right_iff.mpr (fun h ↦ by cases h)]
  have hg_comp2 : homogeneousComponent 2 g = X 0 * X 1 := by
    rw [show g = X 0 * X 1 + C 1 from rfl, map_add, homogeneousComponent_eq_self hxy_hom,
      hcomp_zero_C 1, add_zero]
  have hg_comp1 : homogeneousComponent 1 g = 0 := by
    rw [show g = X 0 * X 1 + C 1 from rfl, map_add, homogeneousComponent_of_mem hxy_hom,
      ite_eq_right_iff.mpr (fun h ↦ by cases h), hcomp_one_C 1, add_zero]
  have hg_comp0 : homogeneousComponent 0 g = 1 := by
    rw [show g = X 0 * X 1 + 1 from rfl, map_add, homogeneousComponent_of_mem hxy_hom,
      ite_eq_right_iff.mpr (fun h ↦ by cases h), zero_add, homogeneousComponent_zero,
      coeff_one]
    simp
  have hP_comp2 : homogeneousComponent 2 P = X 1 ^ 2 := homogeneousComponent_eq_self hP_hom
  have hP_comp1 : homogeneousComponent 1 P = 0 := by
    rw [homogeneousComponent_of_mem hP_hom, ite_eq_right_iff.mpr (fun h ↦ by cases h)]
  have hP_comp0 : homogeneousComponent 0 P = 0 := by
    rw [homogeneousComponent_of_mem hP_hom, ite_eq_right_iff.mpr (fun h ↦ by cases h)]
  have hQ_comp2 : homogeneousComponent 2 Q = -(X 0 * X 1) := by
    rw [show Q = C 1 - X 0 * X 1 from rfl, map_sub, homogeneousComponent_eq_self hxy_hom,
      hcomp_zero_C 1, zero_sub]
  have hQ_comp1 : homogeneousComponent 1 Q = 0 := by
    rw [show Q = C 1 - X 0 * X 1 from rfl, map_sub, homogeneousComponent_of_mem hxy_hom,
      ite_eq_right_iff.mpr (fun h ↦ by cases h), hcomp_one_C 1, sub_zero]
  have hQ_comp0 : homogeneousComponent 0 Q = 1 := by
    rw [show Q = 1 - X 0 * X 1 from rfl, map_sub, homogeneousComponent_of_mem hxy_hom,
      ite_eq_right_iff.mpr (fun h ↦ by cases h), sub_zero, homogeneousComponent_zero,
      coeff_one]
    simp
  refine ⟨by omega, by omega, by omega, by omega, hf_deg, hg_deg, hP_deg, hQ_deg, ?_, ?_, ?_,
    ?_, ?_⟩
  · dsimp only [f, g, P, Q]; ring
  · rw [hf_comp2]; exact ⟨X 0, by ring⟩
  · rw [hg_comp2]; exact ⟨X 1, by ring⟩
  · intro i hi
    interval_cases i
    · exact ⟨1, by simpa [α] using isHomogeneous_X (R := K) 1⟩
    · exact ⟨0, by simpa [α] using isHomogeneous_zero (Fin 2) K 0⟩
    · exact ⟨1, by simpa [α] using (isHomogeneous_X (R := K) 0).neg⟩
  · intro i hi
    interval_cases i
    · simp [φ, α, hP_comp2, hQ_comp2, hg_comp2, hf_comp2]; constructor <;> ring
    · simp [φ, α, hP_comp1, hQ_comp1, hg_comp2, hg_comp1, hf_comp2, hf_comp1,
        Finset.sum_range_succ]
    · simp [φ, α, hP_comp0, hQ_comp0, hg_comp2, hg_comp1, hg_comp0, hf_comp2, hf_comp1, hf_comp0,
        Finset.sum_range_succ]
      constructor <;> ring

end AssociatedRowFormula

end Papers.arxiv_2412_03688
