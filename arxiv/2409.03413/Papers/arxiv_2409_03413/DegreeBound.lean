module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ádám Markó, "New bound on small range sum
   polynomials of degree (p-1)/2", arXiv:2409.03413, https://arxiv.org/abs/2409.03413.
   Original paper copyright (c) 2024 Ádám Markó, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/, legalcode:
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties (Section 5).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original author is implied. See README.md. -/

public import Papers.arxiv_2409_03413.Basic
public import Mathlib.Algebra.Polynomial.Splits

/-!
# Degree Bound, Complete Splitting, and Shifted Legendre Identities

Formalization of Theorem 1.1 and Section 2 (Lemmas 2.1 and 2.2) of Ádám Markó,
*New bound on small range sum polynomials of degree $\frac{p-1}{2}$* (`arXiv:2409.03413`,
`main.tex`), proved completely under standard Lean axioms:

1. **Lower degree bound**: any non-constant polynomial $f \in \mathbb{F}_p[x]$ with
   `ZMod.polyRangeSum f = p` satisfies `(p - 1) / 2 ≤ f.natDegree`, proved via Newton power-sum
   identities and the reciprocal polynomial of the value multiset
   $M = \sum_{x \in \mathbb{F}_p} f(x) \cdot [x]$ (`half_sub_one_le_natDegree_of_polyRangeSum_eq`
   and its `23 < p` specialization `ZMod.half_sub_one_le_natDegree_of_gt_23`).
2. **Complete splitting at minimal positive degree**: if `f.natDegree = (p - 1) / 2` and
   `polyRangeSum f = p`, then `f` splits over `ZMod p` with `(p - 1) / 2` distinct roots
   (`ZMod.splits_of_natDegree_eq_half_sub_one`), together with
   `ZMod.roots_toFinset_eq_filter_eval_eq_zero`.
3. **Shifted Legendre symbol identities**: for odd primes `p ≠ 2`, polynomials of degree
   `(p - 1) / 2` and range sum `p` satisfy the mod-`p` congruence
   `ZMod.sum_roots_legendreSym_sub_mod_eq`, the two-value integer identity
   `ZMod.sum_roots_legendreSym_sub_eq_add_or_sub`, and the exact frequency counts
   `ZMod.card_gamma_eq_sub_leadingCoeff_val` and `ZMod.card_gamma_eq_leadingCoeff_val`.

## Main declarations

- `ZMod.half_sub_one_le_natDegree_of_polyRangeSum_eq`, `ZMod.half_sub_one_le_natDegree_of_gt_23`.
- `ZMod.splits_of_natDegree_eq_half_sub_one`, `ZMod.roots_toFinset_eq_filter_eval_eq_zero`.
- `ZMod.sum_roots_legendreSym_sub_mod_eq`, `ZMod.sum_roots_legendreSym_sub_eq_add_or_sub`,
  `ZMod.card_gamma_eq_sub_leadingCoeff_val`, `ZMod.card_gamma_eq_leadingCoeff_val`.

## Source correspondence

- `main.tex`, Section 1 (`\label{thm1}`, lines 149–151):
  `ZMod.half_sub_one_le_natDegree_of_polyRangeSum_eq`, `ZMod.half_sub_one_le_natDegree_of_gt_23`.
- `main.tex`, Section 2 (Lemma 2.1, lines 168–170):
  `ZMod.splits_of_natDegree_eq_half_sub_one`.
- `main.tex`, Section 2 and Subsection 3.1 (Lemma 2.2,
  lines 172–177 and 341–350): `ZMod.sum_roots_legendreSym_sub_mod_eq`,
  `ZMod.sum_roots_legendreSym_sub_eq_add_or_sub`, `ZMod.card_gamma_eq_sub_leadingCoeff_val`,
  `ZMod.card_gamma_eq_leadingCoeff_val`.

## Formalization Notes

- **Theorem `\ref{thm1}` (`main.tex:149–151`)**: the formal statement omits the non-constancy
  hypothesis `0 < f.natDegree`, though line 143 prose excludes constant polynomials. For any
  odd prime `p`, the constant polynomial `1 : Polynomial (ZMod p)` has `polyRangeSum 1 = p` and
  `natDegree 1 = 0 < (p - 1) / 2`. Both degree-bound theorems include `(hfdeg : 0 < f.natDegree)`.
- **Lemma 2.2 (`main.tex:175`)**: the display has upper summation index `(p - 1) / 4` (written
  `\frac{\dd}{2}`) and `\alpha_i` on both sides instead of summing over the roots on the left and
  the excess multiset on the right up to `(p - 1) / 2`, matching the corrected form at
  `main.tex:348`.
-/

@[expose] public section

open Polynomial Finset

namespace Papers.arxiv_2409_03413

section NewtonHelpers

private noncomputable def prodXSubC {p : ℕ} (M : Multiset (ZMod p)) : Polynomial (ZMod p) :=
  (M.map fun a ↦ X - C a).prod

private noncomputable def prodOneSubCX {p : ℕ} (M : Multiset (ZMod p)) : Polynomial (ZMod p) :=
  (M.map fun a ↦ 1 - C a * X).prod

private lemma natDegree_prodXSubC_le {p : ℕ} (M : Multiset (ZMod p)) :
    (prodXSubC M).natDegree ≤ M.card := by
  induction M using Multiset.induction_on with
  | empty => simp [prodXSubC]
  | cons a N ih =>
    simp only [prodXSubC, Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons] at ih ⊢
    have h1 : (X - C a).natDegree ≤ 1 := by
      refine (natDegree_sub_le X (C a)).trans ?_
      simp [natDegree_X_le]
    exact (natDegree_mul_le).trans (by simpa [Nat.add_comm] using Nat.add_le_add h1 ih)

private lemma natDegree_prodOneSubCX_le {p : ℕ} (M : Multiset (ZMod p)) :
    (prodOneSubCX M).natDegree ≤ M.card := by
  induction M using Multiset.induction_on with
  | empty => simp [prodOneSubCX]
  | cons a N ih =>
    simp only [prodOneSubCX, Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons] at ih ⊢
    have h1 : (1 - C a * X).natDegree ≤ 1 := by
      refine (natDegree_sub_le 1 (C a * X)).trans ?_
      have hmul : (C a * X).natDegree ≤ 1 :=
        (natDegree_mul_le).trans (by simpa [natDegree_C] using natDegree_X_le)
      simp [hmul]
    exact (natDegree_mul_le).trans (by simpa [Nat.add_comm] using Nat.add_le_add h1 ih)

private lemma coeff_prodOneSubCX {p : ℕ} (M : Multiset (ZMod p)) {k : ℕ} (hk : k ≤ M.card) :
    (prodOneSubCX M).coeff k = (prodXSubC M).coeff (M.card - k) := by
  induction M using Multiset.induction_on generalizing k with
  | empty =>
    simp only [Multiset.card_zero, nonpos_iff_eq_zero] at hk
    subst hk
    simp [prodOneSubCX, prodXSubC]
  | cons a N ih =>
    have hdegP : (prodOneSubCX N).natDegree ≤ N.card := natDegree_prodOneSubCX_le N
    have hdegQ : (prodXSubC N).natDegree ≤ N.card := natDegree_prodXSubC_le N
    have hcard : (a ::ₘ N).card = N.card + 1 := Multiset.card_cons a N
    have hP : prodOneSubCX (a ::ₘ N) = prodOneSubCX N - C a * (X * prodOneSubCX N) := by
      simp only [prodOneSubCX, Multiset.map_cons, Multiset.prod_cons]
      ring
    have hQ : prodXSubC (a ::ₘ N) = X * prodXSubC N - C a * prodXSubC N := by
      simp only [prodXSubC, Multiset.map_cons, Multiset.prod_cons]
      ring
    rw [hcard] at hk ⊢
    rcases eq_or_ne k 0 with rfl | hk0
    · rw [Nat.sub_zero, hP, hQ]
      have hQ0 : (prodXSubC N).coeff (N.card + 1) = 0 :=
        coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_of_le hdegQ)
      have hih := ih (k := 0) (Nat.zero_le N.card)
      rw [Nat.sub_zero] at hih
      simp [coeff_C_mul, coeff_X_mul, hQ0, hih]
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk0
      have hj_le : j ≤ N.card := Nat.succ_le_succ_iff.mp hk
      rcases eq_or_lt_of_le hj_le with rfl | hj_lt
      · rw [Nat.sub_self, hP, hQ]
        have hP0 : (prodOneSubCX N).coeff (N.card + 1) = 0 :=
          coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_of_le hdegP)
        have hih := ih (k := N.card) le_rfl
        rw [Nat.sub_self] at hih
        simp [coeff_C_mul, coeff_X_mul, hP0, hih]
      · have hj1_le : j + 1 ≤ N.card := hj_lt
        have hsub : N.card - j = (N.card - (j + 1)) + 1 := by omega
        rw [Nat.succ_sub_succ, hP, hQ, hsub]
        have hih1 := ih (k := j + 1) hj1_le
        have hih0 := ih (k := j) hj_le
        simp only [coeff_sub, coeff_C_mul, coeff_X_mul]
        rw [hih1, hih0, ← hsub]

private lemma one_sub_C_mul_X_mul_geom {p : ℕ} (a : ZMod p) (m : ℕ) :
    (1 - C a * X) * (∑ j ∈ Finset.range m, C (a ^ (j + 1)) * X ^ j) =
      C a - C (a ^ (m + 1)) * X ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    have hstep : (1 - C a * X) * (C (a ^ (m + 1)) * X ^ m) =
        C (a ^ (m + 1)) * X ^ m - C (a ^ (m + 2)) * X ^ (m + 1) := by
      rw [pow_succ a (m + 1), map_mul, pow_succ X m]
      ring
    rw [hstep]
    ring

private lemma neg_derivative_prodOneSubCX_eq {p : ℕ} (M : Multiset (ZMod p)) (m : ℕ) :
    ∃ R : Polynomial (ZMod p),
      -(prodOneSubCX M).derivative =
        prodOneSubCX M *
            (∑ j ∈ Finset.range m, C ((M.map (· ^ (j + 1))).sum) * X ^ j) +
          X ^ m * R := by
  induction M using Multiset.induction_on with
  | empty =>
    refine ⟨0, ?_⟩
    simp [prodOneSubCX]
  | cons a N ih =>
    obtain ⟨R₀, hR₀⟩ := ih
    have hP : prodOneSubCX (a ::ₘ N) = (1 - C a * X) * prodOneSubCX N := by
      simp [prodOneSubCX]
    have hder1 : (1 - C a * X).derivative = -C a := by
      simp [derivative_sub]
    have hsum :
        (∑ j ∈ Finset.range m, C (((a ::ₘ N).map (· ^ (j + 1))).sum) * X ^ j) =
          (∑ j ∈ Finset.range m, C (a ^ (j + 1)) * X ^ j) +
            (∑ j ∈ Finset.range m, C ((N.map (· ^ (j + 1))).sum) * X ^ j) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp [map_add, add_mul]
    refine ⟨C (a ^ (m + 1)) * prodOneSubCX N + (1 - C a * X) * R₀, ?_⟩
    rw [hP, derivative_mul, hder1, neg_add, neg_mul_eq_neg_mul, neg_neg, hsum]
    have hneg : -((1 - C a * X) * (prodOneSubCX N).derivative) =
        (1 - C a * X) * (-(prodOneSubCX N).derivative) := by ring
    rw [hneg, hR₀]
    have hgeom := one_sub_C_mul_X_mul_geom a m
    calc
      C a * prodOneSubCX N +
          (1 - C a * X) *
            (prodOneSubCX N *
                (∑ j ∈ Finset.range m, C ((N.map (· ^ (j + 1))).sum) * X ^ j) +
              X ^ m * R₀)
        = (C a - C (a ^ (m + 1)) * X ^ m) * prodOneSubCX N +
            (1 - C a * X) * prodOneSubCX N *
              (∑ j ∈ Finset.range m, C ((N.map (· ^ (j + 1))).sum) * X ^ j) +
            X ^ m * (C (a ^ (m + 1)) * prodOneSubCX N + (1 - C a * X) * R₀) := by ring
      _ = (1 - C a * X) * (∑ j ∈ Finset.range m, C (a ^ (j + 1)) * X ^ j) * prodOneSubCX N +
            (1 - C a * X) * prodOneSubCX N *
              (∑ j ∈ Finset.range m, C ((N.map (· ^ (j + 1))).sum) * X ^ j) +
            X ^ m * (C (a ^ (m + 1)) * prodOneSubCX N + (1 - C a * X) * R₀) := by
          rw [hgeom]
      _ = (1 - C a * X) * prodOneSubCX N *
            ((∑ j ∈ Finset.range m, C (a ^ (j + 1)) * X ^ j) +
              (∑ j ∈ Finset.range m, C ((N.map (· ^ (j + 1))).sum) * X ^ j)) +
            X ^ m * (C (a ^ (m + 1)) * prodOneSubCX N + (1 - C a * X) * R₀) := by ring

private lemma coeff_prodXSubC_eq_zero_of_sum_pow {p : ℕ} [Fact p.Prime] {M : Multiset (ZMod p)}
    {m : ℕ} (hm : m < p) (hcard : M.card = p)
    (hpow : ∀ k, 1 ≤ k → k ≤ m → (M.map (· ^ k)).sum = 0) {j : ℕ} (hj1 : M.card - m ≤ j)
    (hj2 : j < M.card) : (prodXSubC M).coeff j = 0 := by
  let k := M.card - j
  have hk1 : 1 ≤ k := by omega
  have hkm : k ≤ m := by omega
  have hk_card : k ≤ M.card := Nat.sub_le M.card j
  have hkj : M.card - k = j := by omega
  rw [← hkj, ← coeff_prodOneSubCX M hk_card]
  obtain ⟨R, hR⟩ := neg_derivative_prodOneSubCX_eq M m
  have hsum0 : (∑ r ∈ Finset.range m, C ((M.map (· ^ (r + 1))).sum) * X ^ r) = 0 := by
    refine Finset.sum_eq_zero fun r hr ↦ ?_
    have hr_lt : r < m := Finset.mem_range.mp hr
    rw [hpow (r + 1) (Nat.succ_pos r) hr_lt, map_zero, zero_mul]
  rw [hsum0, mul_zero, zero_add] at hR
  have hcoeff := congrArg (fun q : Polynomial (ZMod p) ↦ q.coeff (k - 1)) hR
  have hkm1 : k - 1 < m := by omega
  have hrhs : (X ^ m * R).coeff (k - 1) = 0 := by
    rw [coeff_X_pow_mul']
    split_ifs with hle
    · exfalso; omega
    · rfl
  have hlhs : (-(prodOneSubCX M).derivative).coeff (k - 1) =
      -((prodOneSubCX M).coeff k * (k : ZMod p)) := by
    rw [coeff_neg, coeff_derivative]
    have hsucc : k - 1 + 1 = k := Nat.sub_add_cancel hk1
    have hcast : ((k - 1 : ℕ) : ZMod p) + 1 = (k : ZMod p) := by
      rw [← Nat.cast_add_one, hsucc]
    rw [hsucc, hcast]
  rw [hlhs, hrhs, neg_eq_zero] at hcoeff
  have hk_lt_p : k < p := lt_of_le_of_lt hkm hm
  have hk_ne : (k : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt hk1 hk_lt_p
  exact (mul_eq_zero.mp hcoeff).resolve_right hk_ne

private def valueMultiset {p : ℕ} [Fact p.Prime] (f : Polynomial (ZMod p)) : Multiset (ZMod p) :=
  (Finset.univ : Finset (ZMod p)).val.bind fun x ↦ Multiset.replicate (f.eval x).val x

private lemma card_valueMultiset {p : ℕ} [Fact p.Prime] (f : Polynomial (ZMod p)) :
    (valueMultiset f).card = polyRangeSum f := by
  rw [valueMultiset, Multiset.card_bind, polyRangeSum_def]
  simp only [Function.comp_apply, Multiset.card_replicate]
  rfl

private lemma count_valueMultiset {p : ℕ} [Fact p.Prime] (f : Polynomial (ZMod p)) (x : ZMod p) :
    (valueMultiset f).count x = (f.eval x).val := by
  rw [valueMultiset, Multiset.count_bind]
  have hterm : ∀ y : ZMod p,
      (Multiset.replicate (f.eval y).val y).count x =
        if y = x then (f.eval x).val else 0 := fun y ↦ by
    rw [Multiset.count_replicate]
    split_ifs with hy
    · subst hy; rfl
    · rfl
  have hmap : Multiset.map (fun y ↦ (Multiset.replicate (f.eval y).val y).count x)
      (Finset.univ : Finset (ZMod p)).val =
      Multiset.map (fun y ↦ if y = x then (f.eval x).val else 0)
        (Finset.univ : Finset (ZMod p)).val :=
    Multiset.map_congr rfl fun y _ ↦ hterm y
  change (Multiset.map (fun y ↦ (Multiset.replicate (f.eval y).val y).count x)
    (Finset.univ : Finset (ZMod p)).val).sum = _
  rw [hmap]
  change ∑ y : ZMod p, (if y = x then (f.eval x).val else 0) = _
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

private lemma sum_map_pow_valueMultiset {p : ℕ} [Fact p.Prime] (f : Polynomial (ZMod p)) (k : ℕ) :
    ((valueMultiset f).map (· ^ k)).sum = ∑ x : ZMod p, f.eval x * x ^ k := by
  have hbind : (valueMultiset f).map (· ^ k) =
      (Finset.univ : Finset (ZMod p)).val.bind fun x ↦
        Multiset.replicate (f.eval x).val (x ^ k) := by
    rw [valueMultiset, Multiset.map_bind]
    congr 1
    ext x
    simp
  rw [hbind, Multiset.sum_bind]
  simp only [Multiset.sum_replicate, nsmul_eq_mul, ZMod.natCast_zmod_val]
  rfl

private lemma sum_eval_mul_X_pow_eq_zero {p : ℕ} [Fact p.Prime] (f : Polynomial (ZMod p))
    {k : ℕ} (hk : f.natDegree + k < p - 1) :
    ∑ x : ZMod p, f.eval x * x ^ k = 0 := by
  let g : Polynomial (ZMod p) := f * X ^ k
  have hg_deg : g.natDegree < p - 1 := by
    have hle : g.natDegree ≤ f.natDegree + (X ^ k : Polynomial (ZMod p)).natDegree :=
      natDegree_mul_le
    have hxk : (X ^ k : Polynomial (ZMod p)).natDegree ≤ k := natDegree_X_pow_le k
    omega
  have hsum_eval : ∑ x : ZMod p, f.eval x * x ^ k = ∑ x : ZMod p, g.eval x := by
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    simp [g, eval_mul, eval_pow, eval_X]
  rw [hsum_eval]
  conv_lhs =>
    arg 2; ext x
    rw [g.as_sum_range_C_mul_X_pow, eval_finsetSum]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun i hi ↦ ?_
  have hi_lt : i < p - 1 := lt_of_le_of_lt (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)) hg_deg
  have hi_card : i < Fintype.card (ZMod p) - 1 := by
    simpa [ZMod.card] using hi_lt
  simp only [eval_mul, eval_C, eval_pow, eval_X, ← Finset.mul_sum]
  rw [FiniteField.sum_pow_lt_card_sub_one (ZMod p) i hi_card, mul_zero]

private lemma natDegree_prodXSubC_sub_eq_le {p : ℕ} [Fact p.Prime] (hp : 3 ≤ p)
    {f : Polynomial (ZMod p)} (hsum : polyRangeSum f = p) :
    (prodXSubC (valueMultiset f) - (X ^ p - X)).natDegree ≤ f.natDegree + 1 := by
  rw [natDegree_le_iff_coeff_eq_zero]
  intro j hj
  have hj2 : f.natDegree + 2 ≤ j := by omega
  let M := valueMultiset f
  have hcard : M.card = p := by rw [card_valueMultiset f, hsum]
  rcases lt_trichotomy j p with hjp | hjp | hjp
  · let m := p - 2 - f.natDegree
    have hm_lt : m < p := by omega
    have hm1 : M.card - m ≤ j := by omega
    have hpow : ∀ k, 1 ≤ k → k ≤ m → (M.map (· ^ k)).sum = 0 := by
      intro k _ hkm
      rw [sum_map_pow_valueMultiset f k]
      exact sum_eval_mul_X_pow_eq_zero f (by omega)
    have h1 : (prodXSubC M).coeff j = 0 :=
      coeff_prodXSubC_eq_zero_of_sum_pow hm_lt hcard hpow hm1 (by omega)
    have h2 : (X ^ p - X : Polynomial (ZMod p)).coeff j = 0 := by
      rw [coeff_sub, coeff_X_pow, coeff_X]
      have hj_ne_p : j ≠ p := ne_of_lt hjp
      have hj_ne_1 : 1 ≠ j := by omega
      simp [hj_ne_p, hj_ne_1]
    rw [coeff_sub, h1, h2, sub_zero]
  · have hmonic : (prodXSubC M).Monic := by
      rw [prodXSubC]
      exact monic_multiset_prod_of_monic M (fun a ↦ X - C a) fun a _ ↦ monic_X_sub_C a
    have hdegM : (prodXSubC M).natDegree = p := by
      rw [prodXSubC, natDegree_multiset_prod_X_sub_C_eq_card, hcard]
    have h1 : (prodXSubC M).coeff j = 1 := by
      rw [hjp]
      have hlc : (prodXSubC M).coeff (prodXSubC M).natDegree = 1 := hmonic.leadingCoeff
      rwa [hdegM] at hlc
    have h2 : (X ^ p - X : Polynomial (ZMod p)).coeff j = 1 := by
      rw [hjp, coeff_sub, coeff_X_pow, coeff_X]
      have hp_ne_1 : 1 ≠ p := by omega
      simp [hp_ne_1]
    rw [coeff_sub, h1, h2, sub_self]
  · have hdegM : (prodXSubC M).natDegree ≤ p := by
      simpa [hcard] using natDegree_prodXSubC_le M
    have h1 : (prodXSubC M).coeff j = 0 :=
      coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hdegM hjp)
    have hdegX : (X ^ p - X : Polynomial (ZMod p)).natDegree ≤ p := by
      refine (natDegree_sub_le (X ^ p) X).trans ?_
      have hx1 : (X : Polynomial (ZMod p)).natDegree ≤ p := natDegree_X_le.trans (by omega)
      have hxp : (X ^ p : Polynomial (ZMod p)).natDegree ≤ p := natDegree_X_pow_le p
      exact max_le hxp hx1
    have h2 : (X ^ p - X : Polynomial (ZMod p)).coeff j = 0 :=
      coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hdegX hjp)
    rw [coeff_sub, h1, h2, sub_zero]

private lemma eval_prodXSubC_sub_eq_zero {p : ℕ} [Fact p.Prime] (f : Polynomial (ZMod p))
    {x : ZMod p} (hx : f.eval x ≠ 0) :
    (prodXSubC (valueMultiset f) - (X ^ p - X)).eval x = 0 := by
  have hval_pos : 0 < (f.eval x).val := by
    rw [Nat.pos_iff_ne_zero]
    intro h0
    exact hx (by rw [← ZMod.natCast_zmod_val (f.eval x), h0, Nat.cast_zero])
  have hx_mem : x ∈ valueMultiset f := by
    rw [valueMultiset, Multiset.mem_bind]
    exact ⟨x, Finset.mem_univ x, Multiset.mem_replicate.mpr ⟨hval_pos.ne', rfl⟩⟩
  have hprod0 : (prodXSubC (valueMultiset f)).eval x = 0 := by
    rw [prodXSubC, eval_multiset_prod, Multiset.prod_eq_zero_iff]
    refine Multiset.mem_map.mpr ⟨X - C x, Multiset.mem_map.mpr ⟨x, hx_mem, rfl⟩, ?_⟩
    simp
  have hxp : (X ^ p - X : Polynomial (ZMod p)).eval x = 0 := by
    simp only [eval_sub, eval_pow, eval_X]
    have hpow : x ^ p = x := by
      have hcard := ZMod.card p
      have hfc : x ^ Fintype.card (ZMod p) = x := FiniteField.pow_card x
      simpa only [hcard] using hfc
    rw [hpow, sub_self]
  rw [eval_sub, hprod0, hxp, sub_zero]

private lemma eq_one_of_prodXSubC_eq {p : ℕ} [Fact p.Prime] {f : Polynomial (ZMod p)}
    (hdeg : f.natDegree ≤ (p - 1) / 2)
    (heq : prodXSubC (valueMultiset f) = X ^ p - X) : f = 1 := by
  have hroots : valueMultiset f = Finset.univ.val := by
    have hr := congrArg Polynomial.roots heq
    rw [prodXSubC, roots_multiset_prod_X_sub_C] at hr
    have hrp := FiniteField.roots_X_pow_card_sub_X (K := ZMod p)
    rw [ZMod.card p] at hrp
    exact hr.trans hrp
  have heval1 : ∀ x : ZMod p, (f - 1).eval x = 0 := fun x ↦ by
    have hc := congrArg (fun M : Multiset (ZMod p) ↦ M.count x) hroots
    rw [count_valueMultiset, Multiset.count_eq_one_of_mem (Finset.univ : Finset (ZMod p)).nodup
      (Finset.mem_univ x)] at hc
    have hfx : f.eval x = 1 := by
      rw [← ZMod.natCast_zmod_val (f.eval x), hc, Nat.cast_one]
    simp [hfx]
  by_contra hf1
  have hne : f - 1 ≠ 0 := sub_ne_zero.mpr hf1
  have hsub : (Finset.univ : Finset (ZMod p)).val ⊆ (f - 1).roots := fun x _ ↦
    (mem_roots hne).mpr (heval1 x)
  have hle := card_le_degree_of_subset_roots hsub
  have hdeg1 : (f - 1).natDegree ≤ f.natDegree := by
    refine (natDegree_sub_le f 1).trans ?_
    simp
  have hp_pos : 0 < p := (Fact.out : p.Prime).pos
  rw [Finset.card_univ, ZMod.card] at hle
  omega

private lemma ne_zero_of_polyRangeSum_eq {p : ℕ} [Fact p.Prime] {f : Polynomial (ZMod p)}
    (hsum : polyRangeSum f = p) : f ≠ 0 := by
  rintro rfl
  simp only [polyRangeSum_def, eval_zero, ZMod.val_zero, Finset.sum_const_zero] at hsum
  exact (Fact.out : p.Prime).ne_zero hsum.symm

end NewtonHelpers

section DegreeBound

private lemma half_sub_one_le_natDegree_of_three_le {p : ℕ} [Fact p.Prime] (hp3 : 3 ≤ p)
    {f : Polynomial (ZMod p)} (hfdeg : 0 < f.natDegree) (hsum : polyRangeSum f = p) :
    (p - 1) / 2 ≤ f.natDegree := by
  by_contra! hlt
  let A : Finset (ZMod p) := Finset.univ.filter fun x ↦ f.eval x = 0
  let N : Finset (ZMod p) := Finset.univ.filter fun x ↦ f.eval x ≠ 0
  have hpart : N.card + A.card = p := by
    rw [add_comm]
    simpa [A, N, ZMod.card] using
      Finset.card_filter_add_card_filter_not (s := Finset.univ)
        (fun x : ZMod p ↦ f.eval x = 0)
  have hf0 : f ≠ 0 := ne_zero_of_polyRangeSum_eq hsum
  have hA_le : A.card ≤ f.natDegree :=
    card_le_degree_of_subset_roots fun x hx ↦ (mem_roots hf0).mpr (Finset.mem_filter.mp hx).2
  let Q : Polynomial (ZMod p) := prodXSubC (valueMultiset f) - (X ^ p - X)
  have hQ_deg : Q.natDegree ≤ f.natDegree + 1 := natDegree_prodXSubC_sub_eq_le hp3 hsum
  have hN_gt : f.natDegree + 1 < N.card := by omega
  have hQ0 : Q = 0 := by
    by_contra hQne
    have hsubQ : N.val ⊆ Q.roots := fun x hx ↦
      (mem_roots hQne).mpr (eval_prodXSubC_sub_eq_zero f (Finset.mem_filter.mp hx).2)
    have hNQ := card_le_degree_of_subset_roots hsubQ
    omega
  have hf1 : f = 1 := eq_one_of_prodXSubC_eq hlt.le (sub_eq_zero.mp hQ0)
  rw [hf1, natDegree_one] at hfdeg
  exact Nat.lt_irrefl 0 hfdeg

/-- Lower degree bound for non-constant polynomials of range sum `p`: if `0 < f.natDegree` and
`polyRangeSum f = p`, then `(p - 1) / 2 ≤ f.natDegree`. -/
theorem half_sub_one_le_natDegree_of_polyRangeSum_eq {p : ℕ} [Fact p.Prime]
    {f : Polynomial (ZMod p)} (hfdeg : 0 < f.natDegree) (hsum : polyRangeSum f = p) :
    (p - 1) / 2 ≤ f.natDegree := by
  by_cases hp2 : p = 2
  · subst hp2
    simp
  · have h2 := (Fact.out : p.Prime).two_le
    exact half_sub_one_le_natDegree_of_three_le (by omega) hfdeg hsum

/-- Lower degree bound for non-constant polynomials of range sum `p` when `23 < p`:
if `0 < f.natDegree` and `polyRangeSum f = p`, then `(p - 1) / 2 ≤ f.natDegree`. -/
theorem half_sub_one_le_natDegree_of_gt_23 {p : ℕ} [Fact p.Prime] (hp : 23 < p)
    {f : Polynomial (ZMod p)} (hfdeg : 0 < f.natDegree) (hsum : polyRangeSum f = p) :
    (p - 1) / 2 ≤ f.natDegree :=
  half_sub_one_le_natDegree_of_three_le (by omega) hfdeg hsum

end DegreeBound

section Splitting

/-- For any nonzero polynomial `f : Polynomial (ZMod p)`, `f.roots.toFinset` is the finset of
roots of `f` in `ZMod p`. -/
theorem roots_toFinset_eq_filter_eval_eq_zero {p : ℕ} [Fact p.Prime] {f : Polynomial (ZMod p)}
    (hf : f ≠ 0) :
    f.roots.toFinset = Finset.univ.filter fun x : ZMod p ↦ f.eval x = 0 := by
  ext x
  simp [mem_roots hf]

/-- If `f : Polynomial (ZMod p)` has degree `(p - 1) / 2` and `polyRangeSum f = p`, then `f`
splits over `ZMod p`, `f.roots` has no duplicates, and `f` has `(p - 1) / 2` distinct roots in
`ZMod p`. -/
theorem splits_of_natDegree_eq_half_sub_one {p : ℕ} [Fact p.Prime] {f : Polynomial (ZMod p)}
    (hdeg : f.natDegree = (p - 1) / 2) (hsum : polyRangeSum f = p) :
    f.Splits ∧ f.roots.Nodup ∧ (Finset.univ.filter fun x : ZMod p ↦ f.eval x = 0).card =
      (p - 1) / 2 := by
  rcases eq_or_ne p 2 with rfl | hp2
  · have hdeg0 : f.natDegree = 0 := by simpa using hdeg
    obtain ⟨c, rfl⟩ := natDegree_eq_zero.mp hdeg0
    rw [polyRangeSum_C] at hsum
    have hcval : c.val = 1 := by omega
    have hc1 : c = 1 := by rw [← ZMod.natCast_zmod_val c, hcval, Nat.cast_one]
    subst hc1
    refine ⟨by simp, by simp, ?_⟩
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro x _
    simp
  · have hp_odd : p % 2 = 1 := (Fact.out : p.Prime).eq_two_or_odd.resolve_left hp2
    have hp3 : 3 ≤ p := by
      have h2 := (Fact.out : p.Prime).two_le
      omega
    have hhalf_pos : 0 < (p - 1) / 2 := by omega
    have hdeg_pos : 0 < f.natDegree := by omega
    have hf0 : f ≠ 0 := ne_zero_of_polyRangeSum_eq hsum
    have hf_ne_one : f ≠ 1 := by
      rintro rfl
      simp at hdeg_pos
    let A : Finset (ZMod p) := Finset.univ.filter fun x ↦ f.eval x = 0
    let N : Finset (ZMod p) := Finset.univ.filter fun x ↦ f.eval x ≠ 0
    have hpart : N.card + A.card = p := by
      rw [add_comm]
      simpa [A, N, ZMod.card] using
        Finset.card_filter_add_card_filter_not (s := Finset.univ)
          (fun x : ZMod p ↦ f.eval x = 0)
    have hA_eq : A = f.roots.toFinset := (roots_toFinset_eq_filter_eval_eq_zero hf0).symm
    have hA_le_roots : A.card ≤ f.roots.card := by
      rw [hA_eq]
      exact Multiset.toFinset_card_le f.roots
    have hroots_le_deg : f.roots.card ≤ f.natDegree := card_roots' f
    let Q : Polynomial (ZMod p) := prodXSubC (valueMultiset f) - (X ^ p - X)
    have hQ_ne : Q ≠ 0 := fun hQ0 ↦
      hf_ne_one (eq_one_of_prodXSubC_eq hdeg.le (sub_eq_zero.mp hQ0))
    have hQ_deg : Q.natDegree ≤ f.natDegree + 1 :=
      natDegree_prodXSubC_sub_eq_le hp3 hsum
    have hN_le_Q : N.card ≤ Q.natDegree :=
      card_le_degree_of_subset_roots fun x hx ↦
        (mem_roots hQ_ne).mpr (eval_prodXSubC_sub_eq_zero f (Finset.mem_filter.mp hx).2)
    have hsum_half : (p - 1) / 2 + ((p - 1) / 2 + 1) = p := by omega
    have hroots_eq : f.roots.card = f.natDegree := by omega
    have hA_card : A.card = (p - 1) / 2 := by omega
    have hnodup : f.roots.Nodup := by
      rw [← Multiset.toFinset_card_eq_card_iff_nodup, ← hA_eq]
      omega
    exact ⟨splits_iff_card_roots.mpr hroots_eq, hnodup, hA_card⟩

end Splitting

section LegendreIdentities

private lemma abs_legendreSym_le_one {p : ℕ} [Fact p.Prime] (a : ℤ) :
    -1 ≤ legendreSym p a ∧ legendreSym p a ≤ 1 := by
  by_cases ha : (a : ZMod p) = 0
  · rw [(legendreSym.eq_zero_iff p a).mpr ha]
    norm_num
  · rcases legendreSym.eq_one_or_neg_one p ha with h1 | h1 <;> rw [h1] <;> norm_num

private lemma multiset_sum_bounds {M : Multiset ℤ} (hM : ∀ x ∈ M, -1 ≤ x ∧ x ≤ 1) :
    -(M.card : ℤ) ≤ M.sum ∧ M.sum ≤ (M.card : ℤ) := by
  induction M using Multiset.induction_on with
  | empty => simp
  | cons a N ih =>
    have ha := hM a (Multiset.mem_cons_self a N)
    have hN := ih fun x hx ↦ hM x (Multiset.mem_cons_of_mem hx)
    simp only [Multiset.sum_cons, Multiset.card_cons, Nat.cast_add, Nat.cast_one]
    omega

private lemma sum_univ_multiset_map_sum {p : ℕ} [Fact p.Prime] (M : Multiset (ZMod p))
    (F : ZMod p → ZMod p → ℤ) :
    ∑ γ : ZMod p, (M.map fun β ↦ F β γ).sum = (M.map fun β ↦ ∑ γ : ZMod p, F β γ).sum := by
  induction M using Multiset.induction_on with
  | empty => simp
  | cons a N ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons, Finset.sum_add_distrib, ih]

private lemma sum_eval_mul_sub_pow_half {p : ℕ} [Fact p.Prime] (hp : p ≠ 2)
    {f : Polynomial (ZMod p)} (hdeg : f.natDegree = (p - 1) / 2) (γ : ZMod p) :
    ∑ x : ZMod p, f.eval x * (x - γ) ^ ((p - 1) / 2) = -f.leadingCoeff := by
  have hp_odd : p % 2 = 1 := (Fact.out : p.Prime).eq_two_or_odd.resolve_left hp
  have hp3 : 3 ≤ p := by
    have h2 := (Fact.out : p.Prime).two_le
    omega
  have hf0 : f ≠ 0 := by
    rintro rfl
    simp only [natDegree_zero] at hdeg
    omega
  let d : ℕ := (p - 1) / 2
  let h : Polynomial (ZMod p) := (X - C γ) ^ d
  have hh_monic : h.Monic := (monic_X_sub_C γ).pow d
  have hh_deg : h.natDegree = d := by
    simp [h]
  let P : Polynomial (ZMod p) := f * h
  have hP_deg : P.natDegree = p - 1 := by
    dsimp only [P]
    rw [mul_comm, hh_monic.natDegree_mul' hf0, hdeg, hh_deg]
    omega
  have hP_lc : P.leadingCoeff = f.leadingCoeff := by
    dsimp only [P]
    rw [leadingCoeff_mul_monic hh_monic]
  have hsum_eval : ∑ x : ZMod p, f.eval x * (x - γ) ^ d = ∑ x : ZMod p, P.eval x := by
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    simp [P, h, eval_mul, eval_pow, eval_sub, eval_X, eval_C]
  rw [hsum_eval]
  have hP_range : P = ∑ i ∈ Finset.range p, C (P.coeff i) * X ^ i := by
    have hp_eq : P.natDegree + 1 = p := by omega
    simpa [hp_eq] using P.as_sum_range_C_mul_X_pow
  have hsplit : ∑ x : ZMod p, P.eval x =
      (∑ i ∈ Finset.range (p - 1), P.coeff i * ∑ x : ZMod p, x ^ i) +
        P.coeff (p - 1) * ∑ x : ZMod p, x ^ (p - 1) := by
    conv_lhs =>
      arg 2; ext x
      rw [hP_range, eval_finsetSum]
    rw [Finset.sum_comm]
    have hsplit_range : ∀ (n : ℕ) (F : ℕ → ZMod p), n ≠ 0 →
        ∑ i ∈ Finset.range n, F i = (∑ i ∈ Finset.range (n - 1), F i) + F (n - 1) := by
      intro n F hn0
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn0
      rw [Nat.succ_sub_one, Finset.sum_range_succ]
    rw [hsplit_range p _ (by omega)]
    congr 1
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [eval_mul, eval_C, eval_pow, eval_X, ← Finset.mul_sum]
    · simp [eval_mul, eval_C, eval_pow, eval_X, ← Finset.mul_sum]
  have hlow : ∑ i ∈ Finset.range (p - 1), P.coeff i * ∑ x : ZMod p, x ^ i = 0 := by
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    have hi_card : i < Fintype.card (ZMod p) - 1 := by
      simpa [ZMod.card] using Finset.mem_range.mp hi
    rw [FiniteField.sum_pow_lt_card_sub_one (ZMod p) i hi_card, mul_zero]
  have htop : ∑ x : ZMod p, x ^ (p - 1) = (-1 : ZMod p) := by
    have h0 : (0 : ZMod p) ^ (p - 1) = 0 := zero_pow (by omega)
    rw [← Finset.add_sum_erase Finset.univ (fun x : ZMod p ↦ x ^ (p - 1)) (Finset.mem_univ 0),
      h0, zero_add]
    have hones : ∑ x ∈ Finset.univ.erase (0 : ZMod p), x ^ (p - 1) =
        ∑ _x ∈ Finset.univ.erase (0 : ZMod p), (1 : ZMod p) := by
      refine Finset.sum_congr rfl fun x hx ↦ ?_
      have hx0 : x ≠ 0 := (Finset.mem_erase.mp hx).1
      simpa [ZMod.card] using FiniteField.pow_card_sub_one_eq_one x hx0
    rw [hones, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ (0 : ZMod p)),
      Finset.card_univ, ZMod.card, nsmul_eq_mul, mul_one, Nat.cast_sub (by omega : 1 ≤ p),
      ZMod.natCast_self, Nat.cast_one, zero_sub]
  have hP_coeff : P.coeff (p - 1) = f.leadingCoeff := by
    rw [← hP_deg, ← leadingCoeff, hP_lc]
  rw [hsplit, hlow, zero_add, htop, hP_coeff, mul_neg_one]

/-- Modulo-`p` shifted Legendre symbol identity: for odd prime `p ≠ 2`, if `f` has degree
`(p - 1) / 2` and `polyRangeSum f = p`, then for every `γ : ZMod p`, the sum of
`legendreSym p ((α - γ).val : ℤ)` over roots `α` of `f` is congruent modulo `p` to the sum over
`excessMultiset f` plus `f.leadingCoeff`. -/
theorem sum_roots_legendreSym_sub_mod_eq {p : ℕ} [Fact p.Prime] (hp : p ≠ 2)
    {f : Polynomial (ZMod p)} (hdeg : f.natDegree = (p - 1) / 2) (hsum : polyRangeSum f = p)
    (γ : ZMod p) :
    ((∑ α ∈ Finset.univ.filter (fun x : ZMod p ↦ f.eval x = 0),
        legendreSym p ((α - γ : ZMod p).val : ℤ) : ℤ) : ZMod p) =
      ((((excessMultiset f).map fun β ↦
          legendreSym p ((β - γ : ZMod p).val : ℤ)).sum : ℤ) : ZMod p) + f.leadingCoeff := by
  have hp_odd : p % 2 = 1 := (Fact.out : p.Prime).eq_two_or_odd.resolve_left hp
  have hp_div : p / 2 = (p - 1) / 2 := by omega
  let g : ZMod p → ℤ := fun x ↦ legendreSym p ((x - γ : ZMod p).val : ℤ)
  have hg_sum : ∑ x : ZMod p, g x = 0 := by
    simp_rw [g, legendreSym_sub_val_eq_quadraticChar]
    have hchar : ringChar (ZMod p) ≠ 2 := by
      rw [ZMod.ringChar_zmod_n]
      exact hp
    have hcomp : ∑ x : ZMod p, quadraticChar (ZMod p) (x - γ) =
        ∑ u : ZMod p, quadraticChar (ZMod p) u :=
      Equiv.sum_comp (Equiv.subRight γ) (fun u : ZMod p ↦ quadraticChar (ZMod p) u)
    rw [hcomp]
    exact quadraticChar_sum_zero hchar
  have hdec := sum_val_mul_eq_sub_roots_add_excessMultiset f g
  rw [hg_sum] at hdec
  have hcast := congrArg (Int.cast : ℤ → ZMod p) hdec
  have hlhs :
      ((∑ x : ZMod p, ((f.eval x).val : ℤ) * g x : ℤ) : ZMod p) =
        ∑ x : ZMod p, f.eval x * (x - γ) ^ ((p - 1) / 2) := by
    rw [Int.cast_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Int.cast_mul, Int.cast_natCast, ZMod.natCast_zmod_val]
    have hleg : (g x : ZMod p) = (x - γ) ^ ((p - 1) / 2) := by
      change (legendreSym p ((x - γ : ZMod p).val : ℤ) : ZMod p) = (x - γ) ^ ((p - 1) / 2)
      rw [legendreSym.eq_pow, Int.cast_natCast, ZMod.natCast_zmod_val, hp_div]
    rw [hleg]
  rw [hlhs, sum_eval_mul_sub_pow_half hp hdeg γ] at hcast
  rw [Int.cast_add, Int.cast_sub, Int.cast_zero, zero_sub] at hcast
  have hfinal : ((∑ α ∈ Finset.univ.filter (fun x : ZMod p ↦ f.eval x = 0), g α : ℤ) : ZMod p) =
      (((excessMultiset f).map g).sum : ZMod p) + f.leadingCoeff := by
    calc
      ((∑ α ∈ Finset.univ.filter (fun x : ZMod p ↦ f.eval x = 0), g α : ℤ) : ZMod p)
        = -(-((∑ α ∈ Finset.univ.filter (fun x : ZMod p ↦ f.eval x = 0), g α : ℤ) : ZMod p) +
              (((excessMultiset f).map g).sum : ZMod p)) +
            (((excessMultiset f).map g).sum : ZMod p) := by ring
      _ = -(-f.leadingCoeff) + (((excessMultiset f).map g).sum : ZMod p) := by rw [← hcast]
      _ = (((excessMultiset f).map g).sum : ZMod p) + f.leadingCoeff := by ring
  exact hfinal

/-- Exact two-value integer identity for shifted Legendre sums: for odd prime `p ≠ 2`, if `f` has
degree `(p - 1) / 2` and `polyRangeSum f = p`, then for every `γ : ZMod p`, the difference between
the root sum and excess-multiset sum of `legendreSym p ((· - γ).val : ℤ)` equals either
`f.leadingCoeff.val` or `f.leadingCoeff.val - p`. -/
theorem sum_roots_legendreSym_sub_eq_add_or_sub {p : ℕ} [Fact p.Prime] (hp : p ≠ 2)
    {f : Polynomial (ZMod p)} (hdeg : f.natDegree = (p - 1) / 2) (hsum : polyRangeSum f = p)
    (γ : ZMod p) :
    (∑ α ∈ Finset.univ.filter (fun x : ZMod p ↦ f.eval x = 0),
        legendreSym p ((α - γ : ZMod p).val : ℤ)) -
      ((excessMultiset f).map fun β ↦ legendreSym p ((β - γ : ZMod p).val : ℤ)).sum =
        (f.leadingCoeff.val : ℤ) ∨
    (∑ α ∈ Finset.univ.filter (fun x : ZMod p ↦ f.eval x = 0),
        legendreSym p ((α - γ : ZMod p).val : ℤ)) -
      ((excessMultiset f).map fun β ↦ legendreSym p ((β - γ : ZMod p).val : ℤ)).sum =
        (f.leadingCoeff.val : ℤ) - p := by
  have hp_odd : p % 2 = 1 := (Fact.out : p.Prime).eq_two_or_odd.resolve_left hp
  have hp3 : 3 ≤ p := by
    have h2 := (Fact.out : p.Prime).two_le
    omega
  have hf0 : f ≠ 0 := ne_zero_of_polyRangeSum_eq hsum
  have hsplit := splits_of_natDegree_eq_half_sub_one hdeg hsum
  have hA_card : (Finset.univ.filter fun x : ZMod p ↦ f.eval x = 0).card = (p - 1) / 2 := hsplit.2.2
  have hB_card : (excessMultiset f).card = (p - 1) / 2 := by
    rw [card_excessMultiset_eq_card_roots hsum, hA_card]
  let SA : ℤ := ∑ α ∈ Finset.univ.filter (fun x : ZMod p ↦ f.eval x = 0),
    legendreSym p ((α - γ : ZMod p).val : ℤ)
  let SB : ℤ := ((excessMultiset f).map fun β ↦ legendreSym p ((β - γ : ZMod p).val : ℤ)).sum
  have hSA_bounds : -(((p : ℤ) - 1) / 2) ≤ SA ∧ SA ≤ ((p : ℤ) - 1) / 2 := by
    have h1 : ∀ α ∈ Finset.univ.filter (fun x : ZMod p ↦ f.eval x = 0),
        (-1 : ℤ) ≤ legendreSym p ((α - γ : ZMod p).val : ℤ) :=
      fun α _ ↦ (abs_legendreSym_le_one _).1
    have h2 : ∀ α ∈ Finset.univ.filter (fun x : ZMod p ↦ f.eval x = 0),
        legendreSym p ((α - γ : ZMod p).val : ℤ) ≤ (1 : ℤ) :=
      fun α _ ↦ (abs_legendreSym_le_one _).2
    have hlo := Finset.card_nsmul_le_sum _ _ _ h1
    have hhi := Finset.sum_le_card_nsmul _ _ _ h2
    rw [hA_card, nsmul_eq_mul] at hlo hhi
    simp only [mul_neg_one, mul_one] at hlo hhi
    have hcast : (((p - 1) / 2 : ℕ) : ℤ) = ((p : ℤ) - 1) / 2 := by omega
    rw [hcast] at hlo hhi
    exact ⟨hlo, hhi⟩
  have hSB_bounds : -(((p : ℤ) - 1) / 2) ≤ SB ∧ SB ≤ ((p : ℤ) - 1) / 2 := by
    have hmem : ∀ y ∈ ((excessMultiset f).map fun β ↦ legendreSym p ((β - γ : ZMod p).val : ℤ)),
        -1 ≤ y ∧ y ≤ 1 := by
      intro y hy
      obtain ⟨β, _, rfl⟩ := Multiset.mem_map.mp hy
      exact abs_legendreSym_le_one _
    have hmb := multiset_sum_bounds hmem
    rw [Multiset.card_map, hB_card] at hmb
    have hcast : (((p - 1) / 2 : ℕ) : ℤ) = ((p : ℤ) - 1) / 2 := by omega
    rw [hcast] at hmb
    exact hmb
  have hmod := sum_roots_legendreSym_sub_mod_eq hp hdeg hsum γ
  have hdvd : (p : ℤ) ∣ SA - SB - (f.leadingCoeff.val : ℤ) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [ZMod.natCast_zmod_val, hmod]
    ring
  obtain ⟨k, hk⟩ := hdvd
  have hlc_ne : f.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hf0
  have hlc_pos : 0 < f.leadingCoeff.val := by
    rw [Nat.pos_iff_ne_zero]
    intro h0
    exact hlc_ne (by rw [← ZMod.natCast_zmod_val f.leadingCoeff, h0, Nat.cast_zero])
  have hlc_lt : f.leadingCoeff.val < p := ZMod.val_lt f.leadingCoeff
  have hpk_lo : -2 * (p : ℤ) < (p : ℤ) * k := by omega
  have hpk_hi : (p : ℤ) * k < (p : ℤ) := by omega
  have hp_pos : (0 : ℤ) < (p : ℤ) := by omega
  have hk_lo : -2 < k := by nlinarith
  have hk_hi : k < 1 := by nlinarith
  have hk_cases : k = 0 ∨ k = -1 := by omega
  rcases hk_cases with rfl | rfl
  · left; omega
  · right; omega

private lemma card_gamma_pair {p : ℕ} [Fact p.Prime] (hp : p ≠ 2)
    {f : Polynomial (ZMod p)} (hdeg : f.natDegree = (p - 1) / 2) (hsum : polyRangeSum f = p) :
    (Finset.univ.filter fun γ : ZMod p ↦
        (∑ α ∈ Finset.univ.filter (fun x : ZMod p ↦ f.eval x = 0),
            legendreSym p ((α - γ : ZMod p).val : ℤ)) -
          ((excessMultiset f).map fun β ↦
            legendreSym p ((β - γ : ZMod p).val : ℤ)).sum =
            (f.leadingCoeff.val : ℤ)).card = p - f.leadingCoeff.val ∧
    (Finset.univ.filter fun γ : ZMod p ↦
        (∑ α ∈ Finset.univ.filter (fun x : ZMod p ↦ f.eval x = 0),
            legendreSym p ((α - γ : ZMod p).val : ℤ)) -
          ((excessMultiset f).map fun β ↦
            legendreSym p ((β - γ : ZMod p).val : ℤ)).sum =
            (f.leadingCoeff.val : ℤ) - p).card = f.leadingCoeff.val := by
  let D : ZMod p → ℤ := fun γ ↦
    (∑ α ∈ Finset.univ.filter (fun x : ZMod p ↦ f.eval x = 0),
        legendreSym p ((α - γ : ZMod p).val : ℤ)) -
      ((excessMultiset f).map fun β ↦ legendreSym p ((β - γ : ZMod p).val : ℤ)).sum
  let c : ℕ := f.leadingCoeff.val
  let Γ_eq : Finset (ZMod p) := Finset.univ.filter fun γ ↦ D γ = (c : ℤ)
  let Γ_sub : Finset (ZMod p) := Finset.univ.filter fun γ ↦ D γ = (c : ℤ) - p
  have hp_ne : (p : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have hdisj : Disjoint Γ_eq Γ_sub := by
    rw [Finset.disjoint_left]
    intro γ h1 h2
    have e1 := (Finset.mem_filter.mp h1).2
    have e2 := (Finset.mem_filter.mp h2).2
    omega
  have hunion : Γ_eq ∪ Γ_sub = Finset.univ := by
    ext γ
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true, Γ_eq,
      Γ_sub, D, c]
    exact sum_roots_legendreSym_sub_eq_add_or_sub hp hdeg hsum γ
  have hcards : Γ_eq.card + Γ_sub.card = p := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, ZMod.card]
  have hsumA :
      ∑ γ : ZMod p, ∑ α ∈ Finset.univ.filter (fun x : ZMod p ↦ f.eval x = 0),
        legendreSym p ((α - γ : ZMod p).val : ℤ) = 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun α _ ↦ sum_legendreSym_sub_eq_zero hp α
  have hsumB :
      ∑ γ : ZMod p, ((excessMultiset f).map fun β ↦
        legendreSym p ((β - γ : ZMod p).val : ℤ)).sum = 0 := by
    rw [sum_univ_multiset_map_sum]
    have hmap0 :
        ((excessMultiset f).map fun β ↦ ∑ γ : ZMod p,
          legendreSym p ((β - γ : ZMod p).val : ℤ)) =
        (excessMultiset f).map fun _ ↦ (0 : ℤ) :=
      Multiset.map_congr rfl fun β _ ↦ sum_legendreSym_sub_eq_zero hp β
    rw [hmap0, Multiset.map_const', Multiset.sum_replicate, nsmul_zero]
  have hsumD0 : ∑ γ : ZMod p, D γ = 0 := by
    simp only [D, Finset.sum_sub_distrib, hsumA, hsumB, sub_self]
  have hsumD_val :
      ∑ γ : ZMod p, D γ =
        (Γ_eq.card : ℤ) * (c : ℤ) + (Γ_sub.card : ℤ) * ((c : ℤ) - p) := by
    calc
      ∑ γ : ZMod p, D γ = ∑ γ ∈ Γ_eq ∪ Γ_sub, D γ := by rw [hunion]
      _ = (∑ γ ∈ Γ_eq, D γ) + ∑ γ ∈ Γ_sub, D γ := Finset.sum_union hdisj
      _ = (∑ _γ ∈ Γ_eq, (c : ℤ)) + ∑ _γ ∈ Γ_sub, ((c : ℤ) - p) := by
          congr 1
          · refine Finset.sum_congr rfl fun γ hγ ↦ (Finset.mem_filter.mp hγ).2
          · refine Finset.sum_congr rfl fun γ hγ ↦ (Finset.mem_filter.mp hγ).2
      _ = (Γ_eq.card : ℤ) * (c : ℤ) + (Γ_sub.card : ℤ) * ((c : ℤ) - p) := by
          simp only [Finset.sum_const, nsmul_eq_mul]
  have heq0 : (p : ℤ) * ((c : ℤ) - (Γ_sub.card : ℤ)) = 0 := by
    have hcast_cards : (Γ_eq.card : ℤ) + (Γ_sub.card : ℤ) = (p : ℤ) := by exact_mod_cast hcards
    calc
      (p : ℤ) * ((c : ℤ) - (Γ_sub.card : ℤ))
        = (p : ℤ) * (c : ℤ) - (p : ℤ) * (Γ_sub.card : ℤ) := by ring
      _ = ((Γ_eq.card : ℤ) + (Γ_sub.card : ℤ)) * (c : ℤ) - (p : ℤ) * (Γ_sub.card : ℤ) := by
          rw [hcast_cards]
      _ = (Γ_eq.card : ℤ) * (c : ℤ) + (Γ_sub.card : ℤ) * ((c : ℤ) - p) := by ring
      _ = ∑ γ : ZMod p, D γ := hsumD_val.symm
      _ = 0 := hsumD0
  have hsub_eq : (Γ_sub.card : ℤ) = (c : ℤ) := by
    have h0 := (mul_eq_zero.mp heq0).resolve_left hp_ne
    omega
  have hsub_nat : Γ_sub.card = c := by exact_mod_cast hsub_eq
  have heq_nat : Γ_eq.card = p - c := by omega
  exact ⟨heq_nat, hsub_nat⟩

/-- Exact frequency of the `c` branch in the shifted Legendre sum identity: for odd prime `p ≠ 2`,
if `f` has degree `(p - 1) / 2` and `polyRangeSum f = p`, then exactly `p - f.leadingCoeff.val`
elements `γ : ZMod p` satisfy `∑ α, (α - γ | p) - ∑ β, (β - γ | p) = f.leadingCoeff.val`. -/
theorem card_gamma_eq_sub_leadingCoeff_val {p : ℕ} [Fact p.Prime] (hp : p ≠ 2)
    {f : Polynomial (ZMod p)} (hdeg : f.natDegree = (p - 1) / 2) (hsum : polyRangeSum f = p) :
    (Finset.univ.filter fun γ : ZMod p ↦
        (∑ α ∈ Finset.univ.filter (fun x : ZMod p ↦ f.eval x = 0),
            legendreSym p ((α - γ : ZMod p).val : ℤ)) -
          ((excessMultiset f).map fun β ↦
            legendreSym p ((β - γ : ZMod p).val : ℤ)).sum =
            (f.leadingCoeff.val : ℤ)).card = p - f.leadingCoeff.val :=
  (card_gamma_pair hp hdeg hsum).1

/-- Exact frequency of the `c - p` branch in the shifted Legendre sum identity: for odd prime
`p ≠ 2`, if `f` has degree `(p - 1) / 2` and `polyRangeSum f = p`, then exactly
`f.leadingCoeff.val` elements `γ : ZMod p` satisfy
`∑ α, (α - γ | p) - ∑ β, (β - γ | p) = f.leadingCoeff.val - p`. -/
theorem card_gamma_eq_leadingCoeff_val {p : ℕ} [Fact p.Prime] (hp : p ≠ 2)
    {f : Polynomial (ZMod p)} (hdeg : f.natDegree = (p - 1) / 2) (hsum : polyRangeSum f = p) :
    (Finset.univ.filter fun γ : ZMod p ↦
        (∑ α ∈ Finset.univ.filter (fun x : ZMod p ↦ f.eval x = 0),
            legendreSym p ((α - γ : ZMod p).val : ℤ)) -
          ((excessMultiset f).map fun β ↦
            legendreSym p ((β - γ : ZMod p).val : ℤ)).sum =
            (f.leadingCoeff.val : ℤ) - p).card = f.leadingCoeff.val :=
  (card_gamma_pair hp hdeg hsum).2

end LegendreIdentities

section Benchmarks

private lemma sum_val_cube_add_one_seven :
    ∑ x : ZMod 7, (x ^ 3 + 1).val = 7 := by
  decide

private lemma cube_add_one_seven_degree :
    have : Fact (Nat.Prime 7) := ⟨by decide⟩
    (X ^ 3 + 1 : Polynomial (ZMod 7)).natDegree = 3 ∧
      (X ^ 3 + 1 : Polynomial (ZMod 7)).leadingCoeff = 1 := by
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  have hlc : (X ^ 3 + 1 : Polynomial (ZMod 7)).Monic :=
    monic_X_pow_add_C 1 (by decide : 3 ≠ 0)
  have hdeg : (X ^ 3 + 1 : Polynomial (ZMod 7)).natDegree = 3 := by
    simpa only [C_1] using natDegree_X_pow_add_C (n := 3) (r := (1 : ZMod 7))
  exact ⟨hdeg, hlc.leadingCoeff⟩

/-- Concrete benchmark on `ZMod 7`: `X ^ 3 + 1` satisfies the degree bound, splits completely with
`3` distinct roots, and realizes the exact shifted Legendre branch cardinalities `6` and `1`. -/
example :
    have : Fact (Nat.Prime 7) := ⟨by decide⟩
    let f : Polynomial (ZMod 7) := X ^ 3 + 1
    (7 - 1) / 2 ≤ f.natDegree ∧
      f.Splits ∧ f.roots.Nodup ∧
      (Finset.univ.filter fun x : ZMod 7 ↦ f.eval x = 0).card = 3 ∧
      (Finset.univ.filter fun γ : ZMod 7 ↦
        (∑ α ∈ Finset.univ.filter (fun x : ZMod 7 ↦ f.eval x = 0),
            legendreSym 7 ((α - γ : ZMod 7).val : ℤ)) -
          ((excessMultiset f).map fun β ↦
            legendreSym 7 ((β - γ : ZMod 7).val : ℤ)).sum = 1).card = 6 ∧
      (Finset.univ.filter fun γ : ZMod 7 ↦
        (∑ α ∈ Finset.univ.filter (fun x : ZMod 7 ↦ f.eval x = 0),
            legendreSym 7 ((α - γ : ZMod 7).val : ℤ)) -
          ((excessMultiset f).map fun β ↦
            legendreSym 7 ((β - γ : ZMod 7).val : ℤ)).sum = 1 - 7).card = 1 := by
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  let f : Polynomial (ZMod 7) := X ^ 3 + 1
  have hsum : polyRangeSum f = 7 := by
    rw [polyRangeSum_def]
    simp only [f, eval_add, eval_pow, eval_X, eval_one]
    exact sum_val_cube_add_one_seven
  have hdeg : f.natDegree = (7 - 1) / 2 := cube_add_one_seven_degree.1
  have hlc : f.leadingCoeff.val = 1 := by
    have h1 : f.leadingCoeff = 1 := cube_add_one_seven_degree.2
    rw [h1, ZMod.val_one]
  have hbound := half_sub_one_le_natDegree_of_polyRangeSum_eq (by omega : 0 < f.natDegree) hsum
  have hsplit := splits_of_natDegree_eq_half_sub_one hdeg hsum
  have hcard1 := card_gamma_eq_sub_leadingCoeff_val (by decide : 7 ≠ 2) hdeg hsum
  have hcard2 := card_gamma_eq_leadingCoeff_val (by decide : 7 ≠ 2) hdeg hsum
  rw [hlc] at hcard1 hcard2
  exact ⟨hbound, hsplit.1, hsplit.2.1, hsplit.2.2, hcard1, hcard2⟩

/-- Sharpness witness for non-constancy: on `ZMod 29` (`23 < 29`), the constant polynomial `1`
has `polyRangeSum 1 = 29` yet `natDegree 1 = 0 < (29 - 1) / 2`. -/
example :
    have : Fact (Nat.Prime 29) := ⟨by decide⟩
    polyRangeSum (1 : Polynomial (ZMod 29)) = 29 ∧
      (1 : Polynomial (ZMod 29)).natDegree < (29 - 1) / 2 := by
  have : Fact (Nat.Prime 29) := ⟨by decide⟩
  refine ⟨polyRangeSum_one, ?_⟩
  simp

end Benchmarks

end Papers.arxiv_2409_03413
