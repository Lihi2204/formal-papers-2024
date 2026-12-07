module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antoine Renard, Michel Rigo, Markus A.
   Whiteland, "q-Parikh matrices and q-deformed binomial coefficients of words",
   arXiv:2402.05657, https://arxiv.org/abs/2402.05657, DOI:
   https://doi.org/10.1016/j.disc.2024.114381. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Laurent

import Mathlib.Algebra.Polynomial.BigOperators

/-!
# Recursive $q$-Deformed Binomial Coefficients of Words (`arXiv:2402.05657`)

This module formalizes under standard Lean axioms the recursive $q$-deformed binomial coefficients
$\binom{u}{v}_q \in \mathbb{N}[q]$ of finite words over an alphabet with decidable equality,
following Renard, Rigo, and Whiteland (*$q$-Parikh matrices and $q$-deformed binomial coefficients
of words*, `arXiv:2402.05657`).

## Main declarations

- `Papers.arxiv_2402_05657.tri`, `Papers.arxiv_2402_05657.triNat`,
  `Papers.arxiv_2402_05657.triNat_sub_one_eq_choose`,
  `Papers.arxiv_2402_05657.tri_cauchy_exponent`:
  triangular sum helpers and identities.
- `Papers.arxiv_2402_05657.qBinRev`, `Papers.arxiv_2402_05657.qBinomial`,
  `Papers.arxiv_2402_05657.qBinomial_concat_concat`,
  `Papers.arxiv_2402_05657.qBinomial_cons_cons`,
  `Papers.arxiv_2402_05657.qBinomial_cons_right`,
  `Papers.arxiv_2402_05657.qBinomial_single`,
  `Papers.arxiv_2402_05657.coeff_qBinomial_single`,
  `Papers.arxiv_2402_05657.qBinomial_map`:
  recursive $q$-binomial coefficient and its algebraic properties.
- `Papers.arxiv_2402_05657.qBinomialInt`, `Papers.arxiv_2402_05657.qBinomialEval`,
  `Papers.arxiv_2402_05657.qBinomialInvEval`:
  integer lift, semiring specialization, and Laurent $1/q$ evaluation.

## Source correspondence

- `parikh.tex`:
  - Section 1 (Definition 1.1, lines 140–150):
    `qBinRev`, `qBinomial`, `qBinomial_def`, `qBinomial_nil_right`, `qBinomial_nil_cons`,
    `qBinomial_nil_left`, `qBinomial_concat_concat`, `qBinomial_concat_of_ne`,
    `qBinomial_concat_eq`, `qBinomialEval`.
  - Section 2 (`\mathsf{s}(r)`, line 287):
    `tri`, `triNat`, `tri_zero`, `tri_neg_one`, `tri_natCast`, `triNat_sub_one_eq_choose`,
    `triNat_succ`, `two_mul_triNat`, `triNat_sub_one_add`, `tri_cauchy_exponent`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2402_05657

open scoped LaurentPolynomial Polynomial

/-! ### Triangular sums -/

section Triangular

/-- Triangular sum $\mathsf{s}(r) = r(r + 1)/2$ on integers. -/
def tri (r : ℤ) : ℤ := r * (r + 1) / 2

/-- Triangular sum $\mathsf{s}(n) = n(n + 1)/2$ on natural numbers. -/
def triNat (n : ℕ) : ℕ := n * (n + 1) / 2

/-- Definitional unfolding of `tri`. -/
lemma tri_def (r : ℤ) : tri r = r * (r + 1) / 2 := by rfl

/-- Definitional unfolding of `triNat`. -/
lemma triNat_def (n : ℕ) : triNat n = n * (n + 1) / 2 := by rfl

private lemma two_dvd_mul_add_one_int (r : ℤ) : (2 : ℤ) ∣ r * (r + 1) := by
  rcases Int.even_or_odd r with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · exact ⟨k * (2 * k + 1), by ring⟩
  · exact ⟨(2 * k + 1) * (k + 1), by ring⟩

private lemma two_dvd_mul_add_one_nat (n : ℕ) : 2 ∣ n * (n + 1) := by
  rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · exact ⟨k * (2 * k + 1), by ring⟩
  · exact ⟨(2 * k + 1) * (k + 1), by ring⟩

/-- Double the integer triangular sum equals $r(r + 1)$. -/
lemma two_mul_tri (r : ℤ) : 2 * tri r = r * (r + 1) :=
  Int.mul_ediv_cancel' (two_dvd_mul_add_one_int r)

/-- Double the natural triangular sum equals $n(n + 1)$. -/
lemma two_mul_triNat (n : ℕ) : 2 * triNat n = n * (n + 1) :=
  Nat.mul_div_cancel' (two_dvd_mul_add_one_nat n)

@[simp] lemma tri_zero : tri 0 = 0 := by rfl
@[simp] lemma tri_neg_one : tri (-1) = 0 := by rfl
@[simp] lemma triNat_zero : triNat 0 = 0 := by rfl

@[simp] lemma triNat_succ (n : ℕ) : triNat (n + 1) = triNat n + (n + 1) := by
  apply Nat.eq_of_mul_eq_mul_left Nat.zero_lt_two
  rw [Nat.mul_add, two_mul_triNat, two_mul_triNat]; ring

@[simp] lemma tri_natCast (n : ℕ) : tri (n : ℤ) = (triNat n : ℤ) := by
  apply Int.eq_of_mul_eq_mul_left (by decide : (2 : ℤ) ≠ 0)
  rw [two_mul_tri]; norm_cast; exact (two_mul_triNat n).symm

/-- Increment identity $\mathsf{s}(n - 1) + n = \mathsf{s}(n)$ on $\mathbb{N}$. -/
lemma triNat_sub_one_add (n : ℕ) : triNat (n - 1) + n = triNat n := by cases n <;> simp

/-- Identity $2\mathsf{s}(n - 1) + n = n^2$ on $\mathbb{N}$. -/
lemma two_mul_triNat_sub_one_add (n : ℕ) : 2 * triNat (n - 1) + n = n ^ 2 := by
  cases n with | zero => simp | succ n => rw [Nat.add_one_sub_one, two_mul_triNat]; ring

/-- The shifted natural triangular sum $\mathsf{s}(k - 1)$ equals $\binom{k}{2}$. -/
lemma triNat_sub_one_eq_choose (k : ℕ) : triNat (k - 1) = k.choose 2 := by
  rw [Nat.choose_two_right]; cases k with | zero => simp | succ k => simp [triNat, Nat.mul_comm]

@[simp] lemma tri_sub_one_eq_choose (k : ℕ) : tri ((k : ℤ) - 1) = (k.choose 2 : ℤ) := by
  cases k with
  | zero => simp
  | succ k => push_cast; rw [add_sub_cancel_right, tri_natCast, ← triNat_sub_one_eq_choose]; rfl

/-- Compatibility of `tri ((k : ℤ) - 1)` with `(triNat (k - 1) : ℤ)`. -/
lemma tri_natCast_sub_one (k : ℕ) : tri ((k : ℤ) - 1) = (triNat (k - 1) : ℤ) := by
  rw [tri_sub_one_eq_choose, triNat_sub_one_eq_choose]

/-- Increment identity $\mathsf{s}(r - 1) + r = \mathsf{s}(r)$ on $\mathbb{Z}$. -/
lemma tri_sub_one_add (r : ℤ) : tri (r - 1) + r = tri r := by
  apply Int.eq_of_mul_eq_mul_left (by decide : (2 : ℤ) ≠ 0)
  rw [mul_add, two_mul_tri, two_mul_tri]; ring

/-- Identity $2\mathsf{s}(r - 1) + r = r^2$ on $\mathbb{Z}$. -/
lemma two_mul_tri_sub_one_add (r : ℤ) : 2 * tri (r - 1) + r = r ^ 2 := by
  apply Int.eq_of_mul_eq_mul_left (by decide : (2 : ℤ) ≠ 0)
  rw [mul_add, two_mul_tri]; ring

/-- Cauchy minor exponent identity for triangular sums:
$\mathsf{s}(a+b-1) + \mathsf{s}(b+c-1) - (\mathsf{s}(b-1) + \mathsf{s}(a+b+c-1)) = -ac$. -/
theorem tri_cauchy_exponent (a b c : ℤ) :
    tri (a + b - 1) + tri (b + c - 1) - (tri (b - 1) + tri (a + b + c - 1)) = -(a * c) := by
  apply Int.eq_of_mul_eq_mul_left (by decide : (2 : ℤ) ≠ 0)
  rw [mul_sub, mul_add, mul_add, two_mul_tri, two_mul_tri, two_mul_tri, two_mul_tri]; ring

end Triangular

/-! ### Definition and recurrences for `qBinomial` -/

section Definition

variable {α : Type*} [DecidableEq α]

/-- Auxiliary right-to-left recurrence for `qBinomial`, defined by structural recursion on
reversed words. -/
noncomputable def qBinRev : List α → List α → Polynomial ℕ
  | _, [] => 1
  | [], _ :: _ => 0
  | a :: u, b :: v =>
      qBinRev u (b :: v) * Polynomial.X ^ (v.length + 1) + if a = b then qBinRev u v else 0

@[simp] private lemma qBinRev_nil_right (u : List α) : qBinRev u [] = 1 := by cases u <;> rfl
@[simp] private lemma qBinRev_nil_cons (b : α) (v : List α) : qBinRev [] (b :: v) = 0 := rfl
@[simp] private lemma qBinRev_cons_cons (a b : α) (u v : List α) :
    qBinRev (a :: u) (b :: v) =
      qBinRev u (b :: v) * Polynomial.X ^ (v.length + 1) + if a = b then qBinRev u v else 0 := rfl

private lemma qBinRev_eq_zero_of_length_lt :
    ∀ {u v : List α}, u.length < v.length → qBinRev u v = 0
  | [], [], h => by simp at h
  | [], _ :: _, _ => rfl
  | _ :: u, [], h => by simp at h
  | a :: u, b :: v, h => by
    have h1 : u.length < (b :: v).length := by simp only [List.length_cons] at h ⊢; omega
    have h2 : u.length < v.length := by simp only [List.length_cons] at h; omega
    rw [qBinRev_cons_cons, qBinRev_eq_zero_of_length_lt h1, qBinRev_eq_zero_of_length_lt h2]; simp

/-- The $q$-binomial coefficient $\binom{u}{v}_q \in \mathbb{N}[q]$ of two words $u$ and $v$. -/
noncomputable def qBinomial (u v : List α) : Polynomial ℕ := qBinRev u.reverse v.reverse

/-- Definitional unfolding of `qBinomial` in terms of `qBinRev`. -/
lemma qBinomial_def (u v : List α) : qBinomial u v = qBinRev u.reverse v.reverse := by rfl

@[simp, grind =] lemma qBinomial_nil_right (u : List α) : qBinomial u [] = 1 := by
  simp [qBinomial]

@[simp, grind =] lemma qBinomial_nil_cons (a : α) (v : List α) : qBinomial [] (a :: v) = 0 := by
  simp only [qBinomial, List.reverse_nil, List.reverse_cons]
  cases h : v.reverse ++ [a] with | nil => simp at h | cons c w => rfl

/-- When $v$ is nonempty, $\binom{\varepsilon}{v}_q = 0$. -/
lemma qBinomial_nil_left {v : List α} (hv : v ≠ []) : qBinomial [] v = 0 := by
  cases v with | nil => exact absurd rfl hv | cons a v' => exact qBinomial_nil_cons a v'

/-- Right-concatenation recurrence for $q$-binomial coefficients:
$\binom{ua}{vb}_q = \binom{u}{vb}_q q^{|v| + 1} + \delta_{a,b} \binom{u}{v}_q$. -/
theorem qBinomial_concat_concat (u v : List α) (a b : α) :
    qBinomial (u ++ [a]) (v ++ [b]) =
      qBinomial u (v ++ [b]) * Polynomial.X ^ (v.length + 1) +
        if a = b then qBinomial u v else 0 := by
  simp [qBinomial]

/-- Right-concatenation recurrence when the appended letters differ. -/
lemma qBinomial_concat_of_ne (u v : List α) {a b : α} (hab : a ≠ b) :
    qBinomial (u ++ [a]) (v ++ [b]) = qBinomial u (v ++ [b]) * Polynomial.X ^ (v.length + 1) := by
  simp [qBinomial_concat_concat, hab]

/-- Right-concatenation recurrence when the appended letters are equal. -/
lemma qBinomial_concat_eq (u v : List α) (a : α) :
    qBinomial (u ++ [a]) (v ++ [a]) =
      qBinomial u (v ++ [a]) * Polynomial.X ^ (v.length + 1) + qBinomial u v := by
  simp [qBinomial_concat_concat]

/-- Vanishing of $\binom{u}{v}_q$ when $|u| < |v|$. -/
theorem qBinomial_eq_zero_of_length_lt {u v : List α} (h : u.length < v.length) :
    qBinomial u v = 0 := by
  rw [qBinomial]; exact qBinRev_eq_zero_of_length_lt (by simpa using h)

/-- Left-cons recurrence for $q$-binomial coefficients:
$\binom{au}{bv}_q = \binom{u}{bv}_q + \delta_{a,b} q^{|u| - |v|} \binom{u}{v}_q$. -/
theorem qBinomial_cons_cons (a b : α) (u v : List α) :
    qBinomial (a :: u) (b :: v) =
      qBinomial u (b :: v) +
        if a = b then Polynomial.X ^ (u.length - v.length) * qBinomial u v else 0 := by
  induction u using List.reverseRecOn generalizing v with
  | nil =>
    cases v using List.reverseRecOn with
    | nil =>
      rw [show [a] = ([] : List α) ++ [a] from rfl, show [b] = ([] : List α) ++ [b] from rfl,
        qBinomial_concat_concat]; simp
    | append_singleton v' d =>
      rw [qBinomial_eq_zero_of_length_lt (by simp), qBinomial_eq_zero_of_length_lt (by simp),
        qBinomial_eq_zero_of_length_lt (by simp)]; simp
  | append_singleton u' c ihu =>
    cases v using List.reverseRecOn with
    | nil =>
      rw [← List.cons_append]; nth_rw 1 [show [b] = ([] : List α) ++ [b] from rfl]
      rw [qBinomial_concat_concat, List.nil_append, ihu [],
        show [b] = ([] : List α) ++ [b] from rfl, qBinomial_concat_concat]
      simp only [List.length_nil, tsub_zero, List.length_append, List.length_cons, zero_add,
        pow_one, qBinomial_nil_right, mul_one]; split_ifs <;> ring
    | append_singleton v' d =>
      rw [← List.cons_append, ← List.cons_append, qBinomial_concat_concat]
      simp only [List.cons_append, ihu (v' ++ [d]), ihu v']
      rw [← List.cons_append, qBinomial_concat_concat, List.cons_append, qBinomial_concat_concat]
      simp only [List.length_cons, List.length_append, List.length_nil, zero_add]
      by_cases hab : a = b
      · subst hab; simp only [ite_true]
        by_cases hlen : v'.length + 1 ≤ u'.length
        · have h1 : u'.length - (v'.length + 1) + (v'.length + 2) = u'.length + 1 := by omega
          have h2 : (u'.length + 1) - (v'.length + 1) = u'.length - v'.length := by omega
          have h3 : u'.length - v'.length + (v'.length + 1) = u'.length + 1 := by omega
          have hp1 : Polynomial.X ^ (u'.length - (v'.length + 1)) *
                qBinomial u' (v' ++ [d]) * Polynomial.X ^ (v'.length + 2) =
              Polynomial.X ^ (u'.length + 1) * qBinomial u' (v' ++ [d]) := by
            rw [mul_right_comm, ← pow_add, h1, mul_comm]
          have hp2 : Polynomial.X ^ (u'.length - v'.length) *
                (qBinomial u' (v' ++ [d]) * Polynomial.X ^ (v'.length + 1)) =
              Polynomial.X ^ (u'.length + 1) * qBinomial u' (v' ++ [d]) := by
            rw [mul_comm (qBinomial u' (v' ++ [d])), ← mul_assoc, ← pow_add, h3]
          by_cases hcd : c = d
          · simp only [hcd, ite_true, add_mul, mul_add, h2]; rw [hp1, hp2]; ring
          · simp only [hcd, ite_false, add_zero, add_mul, h2]; rw [hp1, hp2]
        · have hzero : qBinomial u' (v' ++ [d]) = 0 :=
            qBinomial_eq_zero_of_length_lt (by simp; omega)
          have hsub0 : u'.length - v'.length = 0 := by omega
          have hsub1 : u'.length + 1 - (v'.length + 1) = 0 := by omega
          by_cases hcd : c = d <;> simp [hzero, hsub0, hsub1, hcd, add_assoc]
      · simp only [hab, ite_false, add_zero]

/-- Left-cons recurrence for any nonempty target word $v$. -/
theorem qBinomial_cons_right (a : α) (u : List α) {v : List α} (hv : v ≠ []) :
    qBinomial (a :: u) v =
      qBinomial u v +
        if a = v.head hv then
          Polynomial.X ^ (u.length - v.tail.length) * qBinomial u v.tail
        else 0 := by
  cases v with | nil => exact absurd rfl hv | cons b v' => exact qBinomial_cons_cons a b u v'

/-- Left-cons recurrence when the prepended letter differs from the head of $v$. -/
lemma qBinomial_cons_right_of_ne (a : α) (u : List α) {v : List α} (hv : v ≠ [])
    (h : a ≠ v.head hv) : qBinomial (a :: u) v = qBinomial u v := by
  rw [qBinomial_cons_right a u hv]; simp [h]

@[simp] theorem qBinomial_self (u : List α) : qBinomial u u = 1 := by
  induction u using List.reverseRecOn with
  | nil => simp
  | append_singleton u a ih =>
    rw [qBinomial_concat_eq, qBinomial_eq_zero_of_length_lt (by simp), zero_mul, zero_add, ih]

/-- For equal-length words $u$ and $v$, $\binom{u}{v}_q = \delta_{u,v}$. -/
theorem qBinomial_length_eq {u v : List α} (h : u.length = v.length) :
    qBinomial u v = if u = v then 1 else 0 := by
  induction u using List.reverseRecOn generalizing v with
  | nil => obtain rfl : v = [] := List.length_eq_zero_iff.mp h.symm; simp
  | append_singleton u a ih =>
    cases v using List.reverseRecOn with
    | nil => simp at h
    | append_singleton v b =>
      simp only [List.length_append, List.length_cons, List.length_nil, Nat.add_right_cancel_iff]
        at h
      rw [qBinomial_concat_concat, qBinomial_eq_zero_of_length_lt (by simp [h]), zero_mul, zero_add,
        ih h]
      by_cases hab : a = b <;> by_cases huv : u = v <;> simp [hab, huv]

/-- Explicit expansion of $\binom{u}{[a]}_q$ over positions of $a$ in $u$. -/
theorem qBinomial_single (u : List α) (a : α) :
    qBinomial u [a] =
      ∑ i : Fin u.length, if u[i] = a then Polynomial.X ^ (u.length - 1 - (i : ℕ)) else 0 := by
  induction u using List.reverseRecOn with
  | nil => simp
  | append_singleton u c ih =>
    conv_lhs =>
      rw [show [a] = ([] : List α) ++ [a] from rfl, qBinomial_concat_concat, List.nil_append]
    rw [ih]
    simp only [List.length_nil, zero_add, pow_one, qBinomial_nil_right]
    have hlen : u.length + 1 = (u ++ [c]).length := by simp
    have hrhs :
        (∑ i : Fin (u ++ [c]).length,
          if (u ++ [c])[i] = a then
            (Polynomial.X : Polynomial ℕ) ^ ((u ++ [c]).length - 1 - (i : ℕ))
          else 0) =
          ∑ i : Fin (u.length + 1),
            if (u ++ [c])[(i : ℕ)]'(by omega) = a then
              (Polynomial.X : Polynomial ℕ) ^ (u.length - (i : ℕ)) else 0 := by
      refine (Equiv.sum_comp (Fin.castOrderIso hlen).toEquiv
        (fun i : Fin (u ++ [c]).length ↦
          if (u ++ [c])[i] = a then
            (Polynomial.X : Polynomial ℕ) ^ ((u ++ [c]).length - 1 - (i : ℕ))
          else 0)).symm.trans ?_
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hcast_val : ((Fin.castOrderIso hlen).toEquiv i : ℕ) = (i : ℕ) := rfl
      simp only [Fin.getElem_fin, hcast_val, ← hlen, Nat.add_one_sub_one]
    rw [Finset.sum_mul, hrhs, Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last, Nat.sub_self, pow_zero,
      List.getElem_append_right (le_refl _), List.getElem_singleton]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hi_lt : (i : ℕ) < u.length := i.isLt
    split_ifs with h1 h2 h2
    · rw [← pow_succ, show u.length - 1 - (i : ℕ) + 1 = u.length - (i : ℕ) by omega]
    · exact absurd (by simpa [List.getElem_append_left hi_lt] using h1) h2
    · exact absurd (by simpa [List.getElem_append_left hi_lt] using h2) h1
    · ring

/-- Coefficient of $q^k$ in the single-letter $q$-binomial $\binom{u}{[a]}_q$. -/
theorem coeff_qBinomial_single (u : List α) (a : α) (k : ℕ) :
    (qBinomial u [a]).coeff k =
      if hk : k < u.length then if u[u.length - 1 - k] = a then 1 else 0 else 0 := by
  rw [qBinomial_single, Polynomial.finsetSum_coeff]
  have hterm : ∀ i : Fin u.length,
      (if u[(i : ℕ)] = a then Polynomial.X ^ (u.length - 1 - (i : ℕ)) else 0 :
          Polynomial ℕ).coeff k =
        if u[(i : ℕ)] = a ∧ u.length - 1 - (i : ℕ) = k then 1 else 0 := fun i ↦ by
    by_cases h1 : u[(i : ℕ)] = a <;> by_cases h2 : u.length - 1 - (i : ℕ) = k <;>
      simp [h1, h2, Ne.symm]
  simp_rw [Fin.getElem_fin, hterm]
  by_cases hk : k < u.length
  · simp only [hk, ↓reduceDIte]
    let i₀ : Fin u.length := ⟨u.length - 1 - k, by omega⟩
    rw [Finset.sum_eq_single i₀]
    · have hi₀ : u.length - 1 - (i₀ : ℕ) = k := by dsimp [i₀]; omega
      simp [i₀, hi₀]
    · intro i _ hne
      have hneq : u.length - 1 - (i : ℕ) ≠ k := fun _ ↦ hne (Fin.ext (by dsimp [i₀]; omega))
      simp [hneq]
    · intro h; exact absurd (Finset.mem_univ i₀) h
  · simp only [hk, ↓reduceDIte]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hneq : u.length - 1 - (i : ℕ) ≠ k := by omega
    simp [hneq]

/-- Support characterization for $\binom{u}{[a]}_q$: $q^k$ occurs iff $u_{|u|-1-k} = a$. -/
theorem coeff_qBinomial_single_ne_zero_iff (u : List α) (a : α) (k : ℕ) :
    (qBinomial u [a]).coeff k ≠ 0 ↔ ∃ hk : k < u.length, u[u.length - 1 - k] = a := by
  rw [coeff_qBinomial_single]
  by_cases hk : k < u.length
  · by_cases hval : u[u.length - 1 - k] = a <;> simp [hk, hval]
  · simp [hk]

/-- Injective letter maps preserve $q$-binomial coefficients. -/
theorem qBinomial_map {β : Type*} [DecidableEq β] {f : α → β} (hf : Function.Injective f)
    (u v : List α) : qBinomial (u.map f) (v.map f) = qBinomial u v := by
  have hrev : ∀ u' v' : List α, qBinRev (u'.map f) (v'.map f) = qBinRev u' v' := by
    intro u'; induction u' with
    | nil => intro v'; cases v' <;> simp [qBinRev]
    | cons a x ih =>
      intro v'; cases v' with
      | nil => simp
      | cons b w =>
        simp only [List.map_cons, qBinRev_cons_cons, List.length_map, hf.eq_iff]
        rw [← List.map_cons, ih (b :: w), ih w]
  rw [qBinomial_def, qBinomial_def, ← List.map_reverse, ← List.map_reverse]
  exact hrev u.reverse v.reverse

end Definition

/-! ### Integer lift, semiring evaluation, and inverse-$q$ Laurent evaluation -/

section Companions

variable {α : Type*} [DecidableEq α]

/-- The integer-coefficient $q$-binomial polynomial $\binom{u}{v}_q \in \mathbb{Z}[q]$. -/
noncomputable def qBinomialInt (u v : List α) : Polynomial ℤ :=
  (qBinomial u v).map (Nat.castRingHom ℤ)

/-- Definitional unfolding of `qBinomialInt`. -/
lemma qBinomialInt_def (u v : List α) :
    qBinomialInt u v = (qBinomial u v).map (Nat.castRingHom ℤ) := by rfl

@[simp, grind =] lemma coeff_qBinomialInt (u v : List α) (k : ℕ) :
    (qBinomialInt u v).coeff k = ((qBinomial u v).coeff k : ℤ) := by simp [qBinomialInt]

@[simp, grind =] lemma qBinomialInt_nil_right (u : List α) : qBinomialInt u [] = 1 := by
  simp [qBinomialInt]

@[simp, grind =] lemma qBinomialInt_nil_cons (a : α) (v : List α) :
    qBinomialInt [] (a :: v) = 0 := by simp [qBinomialInt]

/-- When $v$ is nonempty, `qBinomialInt [] v = 0`. -/
lemma qBinomialInt_nil_left {v : List α} (hv : v ≠ []) : qBinomialInt [] v = 0 := by
  simp [qBinomialInt, qBinomial_nil_left hv]

/-- Right-concatenation recurrence for `qBinomialInt`. -/
theorem qBinomialInt_concat_concat (u v : List α) (a b : α) :
    qBinomialInt (u ++ [a]) (v ++ [b]) =
      qBinomialInt u (v ++ [b]) * Polynomial.X ^ (v.length + 1) +
        if a = b then qBinomialInt u v else 0 := by
  simp only [qBinomialInt, qBinomial_concat_concat, Polynomial.map_add, Polynomial.map_mul,
    Polynomial.map_pow, Polynomial.map_X]; split_ifs <;> simp

/-- Left-cons recurrence for `qBinomialInt`. -/
theorem qBinomialInt_cons_cons (a b : α) (u v : List α) :
    qBinomialInt (a :: u) (b :: v) =
      qBinomialInt u (b :: v) +
        if a = b then Polynomial.X ^ (u.length - v.length) * qBinomialInt u v else 0 := by
  simp only [qBinomialInt, qBinomial_cons_cons, Polynomial.map_add]; split_ifs <;> simp

/-- Vanishing of `qBinomialInt u v` when $|u| < |v|$. -/
lemma qBinomialInt_eq_zero_of_length_lt {u v : List α} (h : u.length < v.length) :
    qBinomialInt u v = 0 := by simp [qBinomialInt, qBinomial_eq_zero_of_length_lt h]

@[simp] lemma qBinomialInt_self (u : List α) : qBinomialInt u u = 1 := by simp [qBinomialInt]

/-- For equal-length words $u$ and $v$, `qBinomialInt u v = if u = v then 1 else 0`. -/
theorem qBinomialInt_length_eq {u v : List α} (h : u.length = v.length) :
    qBinomialInt u v = if u = v then 1 else 0 := by
  simp only [qBinomialInt, qBinomial_length_eq h]; split_ifs <;> simp

/-- Injective letter maps preserve `qBinomialInt`. -/
theorem qBinomialInt_map {β : Type*} [DecidableEq β] {f : α → β} (hf : Function.Injective f)
    (u v : List α) : qBinomialInt (u.map f) (v.map f) = qBinomialInt u v := by
  simp [qBinomialInt, qBinomial_map hf]

/-- Evaluation of $\binom{u}{v}_q$ at an element $q$ of a semiring $R$. -/
noncomputable def qBinomialEval {R : Type*} [Semiring R] (q : R) (u v : List α) : R :=
  (qBinomial u v).eval₂ (Nat.castRingHom R) q

/-- Definitional unfolding of `qBinomialEval`. -/
lemma qBinomialEval_def {R : Type*} [Semiring R] (q : R) (u v : List α) :
    qBinomialEval q u v = (qBinomial u v).eval₂ (Nat.castRingHom R) q := by rfl

/-- Over $\mathbb{N}$, `qBinomialEval` coincides with `Polynomial.eval`. -/
lemma qBinomialEval_nat (q : ℕ) (u v : List α) :
    qBinomialEval q u v = (qBinomial u v).eval q := by
  rw [qBinomialEval, Polynomial.eval]; congr 1

@[simp, grind =] lemma qBinomialEval_nil_right {R : Type*} [Semiring R] (q : R) (u : List α) :
    qBinomialEval q u [] = 1 := by simp [qBinomialEval]

@[simp, grind =] lemma qBinomialEval_nil_cons {R : Type*} [Semiring R] (q : R) (a : α)
    (v : List α) : qBinomialEval q [] (a :: v) = 0 := by simp [qBinomialEval]

/-- Vanishing of `qBinomialEval q u v` when $|u| < |v|$. -/
lemma qBinomialEval_eq_zero_of_length_lt {R : Type*} [Semiring R] (q : R) {u v : List α}
    (h : u.length < v.length) : qBinomialEval q u v = 0 := by
  simp [qBinomialEval, qBinomial_eq_zero_of_length_lt h]

@[simp] lemma qBinomialEval_self {R : Type*} [Semiring R] (q : R) (u : List α) :
    qBinomialEval q u u = 1 := by simp [qBinomialEval]

/-- Right-concatenation recurrence for `qBinomialEval` over any semiring. -/
theorem qBinomialEval_concat_concat {R : Type*} [Semiring R] (q : R) (u v : List α) (a b : α) :
    qBinomialEval q (u ++ [a]) (v ++ [b]) =
      qBinomialEval q u (v ++ [b]) * q ^ (v.length + 1) +
        if a = b then qBinomialEval q u v else 0 := by
  let φ := Polynomial.eval₂RingHom' (Nat.castRingHom R) q fun n ↦ Nat.cast_commute n q
  have h := congrArg φ (qBinomial_concat_concat u v a b)
  simp only [map_add, map_mul, map_pow] at h
  change φ (qBinomial (u ++ [a]) (v ++ [b])) = _
  rw [h]; split_ifs <;> simp [φ, qBinomialEval]

/-- Left-cons recurrence for `qBinomialEval` over any semiring. -/
theorem qBinomialEval_cons_cons {R : Type*} [Semiring R] (q : R) (a b : α) (u v : List α) :
    qBinomialEval q (a :: u) (b :: v) =
      qBinomialEval q u (b :: v) +
        if a = b then q ^ (u.length - v.length) * qBinomialEval q u v else 0 := by
  let φ := Polynomial.eval₂RingHom' (Nat.castRingHom R) q fun n ↦ Nat.cast_commute n q
  change φ (qBinomial (a :: u) (b :: v)) = _
  rw [qBinomial_cons_cons]
  by_cases hab : a = b
  · subst hab
    simp only [ite_true, map_add, map_mul, map_pow]
    simp only [φ, qBinomialEval, Polynomial.eval₂RingHom'_apply, Polynomial.eval₂_X]
  · simp [hab, φ, qBinomialEval]

/-- Evaluation of $\binom{u}{v}_q$ at $T^{-1}$ in the Laurent polynomial ring
$\mathbb{Z}[T; T^{-1}]$. -/
noncomputable def qBinomialInvEval (u v : List α) : LaurentPolynomial ℤ :=
  (qBinomialInt u v).eval₂ LaurentPolynomial.C (LaurentPolynomial.T (-1))

/-- Definitional unfolding of `qBinomialInvEval`. -/
lemma qBinomialInvEval_def (u v : List α) :
    qBinomialInvEval u v =
      (qBinomialInt u v).eval₂ LaurentPolynomial.C (LaurentPolynomial.T (-1)) := by rfl

/-- Relation between `qBinomialInvEval` and `LaurentPolynomial.invert` of `toLaurent`. -/
lemma qBinomialInvEval_eq_invert_toLaurent (u v : List α) :
    qBinomialInvEval u v = LaurentPolynomial.invert (Polynomial.toLaurent (qBinomialInt u v)) := by
  rw [qBinomialInvEval]
  have hhom :
      Polynomial.eval₂RingHom LaurentPolynomial.C (LaurentPolynomial.T (-1)) =
        (LaurentPolynomial.invert (R := ℤ)).toRingHom.comp Polynomial.toLaurent := by
    apply Polynomial.ringHom_ext' <;> simp [RingHom.ext_iff]
  exact congrArg (fun φ : ℤ[X] →+* ℤ[T;T⁻¹] ↦ φ (qBinomialInt u v)) hhom

@[simp, grind =] lemma qBinomialInvEval_nil_right (u : List α) : qBinomialInvEval u [] = 1 := by
  simp [qBinomialInvEval]

@[simp, grind =] lemma qBinomialInvEval_nil_cons (a : α) (v : List α) :
    qBinomialInvEval [] (a :: v) = 0 := by simp [qBinomialInvEval]

/-- Vanishing of `qBinomialInvEval u v` when $|u| < |v|$. -/
lemma qBinomialInvEval_eq_zero_of_length_lt {u v : List α} (h : u.length < v.length) :
    qBinomialInvEval u v = 0 := by simp [qBinomialInvEval, qBinomialInt_eq_zero_of_length_lt h]

end Companions

end Papers.arxiv_2402_05657
