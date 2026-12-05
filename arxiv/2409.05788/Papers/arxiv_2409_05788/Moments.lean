module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrew V. Sills, "A refinement of the
   multinomial distribution with application", arXiv:2409.05788,
   https://arxiv.org/abs/2409.05788, DOI: https://doi.org/10.1007/978-3-031-69706-7_9. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_05788.Distribution
public import TauCeti.Probability.Distributions.Multinomial.Basic
public import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Moments of the Refined Multinomial Distribution

Formalization of the moment calculations in Andrew V. Sills, *A Refinement of the Multinomial
Distribution with Application* (`arXiv:2409.05788`), covering Appendix A ($q$-polynomial
derivative identities at $q = 1$), Section 3 (Lemma 3.1 and its $k = 2, 3$ specializations),
Section 4.1 (uniform mean and variance), Section 4.2 (Theorem 4.1 for $E(I)$, $E(I^2)$, and
$V(I)$), and Sections 5–6 (conditional expectations given $\mathbf{Y} = \mathbf{y}$).

## Main declarations

* `orderedTriples`, `orderedQuadruples`: strictly increasing index triples and quadruples
  in `Fin k`.
* `derivative_polyQInt_eval_one`, `second_derivative_polyQInt_eval_one`,
  `derivative_polyQMultinomial_eval_one`, `q_derivative_polyQMultinomial_eval_one`: Appendix A.
* `sum_mul_invCount`, `sum_sq_mul_invCount`, `sum_sq_mul_invCount_weak`,
  `sum_sq_mul_invCount_k2`, `sum_sq_mul_invCount_k3`: Section 3, Lemma 3.1.
* `expectedInv`, `expectedInvSq`, `varianceInv`, `expectedInv_eq`, `expectedInvSq_eq`,
  `varianceInv_eq`, `uniform_expectedInv_eq`, `uniform_varianceInv_eq`: Section 4.
* `condExpectedInv`, `condExpectedInv_eq`, `condExpectedHomogeneity_eq_zero`: Sections 5–6.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2409_05788

open scoped Finset Polynomial

section IndexTuples

/-- The finset of strictly ordered index triples `(h, i, j)` in `Fin k × Fin k × Fin k`
with `h < i < j`. -/
def orderedTriples (k : ℕ) : Finset (Fin k × Fin k × Fin k) :=
  (Finset.univ ×ˢ (Finset.univ ×ˢ Finset.univ)).filter fun t ↦ t.1 < t.2.1 ∧ t.2.1 < t.2.2

/-- Membership characterization for `orderedTriples k`. -/
@[simp, grind =]
theorem mem_orderedTriples {k : ℕ} {t : Fin k × Fin k × Fin k} :
    t ∈ orderedTriples k ↔ t.1 < t.2.1 ∧ t.2.1 < t.2.2 := by simp [orderedTriples]

/-- The finset of strictly ordered index quadruples `(g, h, i, j)` in
`Fin k × Fin k × Fin k × Fin k` with `g < h < i < j`. -/
def orderedQuadruples (k : ℕ) : Finset (Fin k × Fin k × Fin k × Fin k) :=
  (Finset.univ ×ˢ (Finset.univ ×ˢ (Finset.univ ×ˢ Finset.univ))).filter fun q ↦
    q.1 < q.2.1 ∧ q.2.1 < q.2.2.1 ∧ q.2.2.1 < q.2.2.2

/-- Membership characterization for `orderedQuadruples k`. -/
@[simp, grind =]
theorem mem_orderedQuadruples {k : ℕ} {q : Fin k × Fin k × Fin k × Fin k} :
    q ∈ orderedQuadruples k ↔ q.1 < q.2.1 ∧ q.2.1 < q.2.2.1 ∧ q.2.2.1 < q.2.2.2 := by
  simp [orderedQuadruples]

private lemma sum_union_image_disj {α β γ δ : Type*} [AddCommMonoid α] [DecidableEq β]
    {s : Finset β} {s₁ : Finset γ} {s₂ : Finset δ} {g₁ : γ → β} {g₂ : δ → β}
    (hsplit : s = s₁.image g₁ ∪ s₂.image g₂) (hdisj : ∀ x ∈ s₁, ∀ y ∈ s₂, g₁ x ≠ g₂ y)
    (hg₁ : Function.Injective g₁) (hg₂ : Function.Injective g₂) (f : β → α) :
    ∑ x ∈ s, f x = (∑ x ∈ s₁, f (g₁ x)) + ∑ y ∈ s₂, f (g₂ y) := by
  rw [hsplit, Finset.sum_union (Finset.disjoint_left.mpr fun _ hx₁ hx₂ ↦ by
    rcases Finset.mem_image.mp hx₁ with ⟨x, hx, rfl⟩
    rcases Finset.mem_image.mp hx₂ with ⟨y, hy, hyx⟩; exact hdisj x hx y hy hyx.symm),
    Finset.sum_image fun _ _ _ _ h ↦ hg₁ h, Finset.sum_image fun _ _ _ _ h ↦ hg₂ h]

private lemma sum_orderedPairs_succ {α : Type*} [AddCommMonoid α] (k : ℕ)
    (f : Fin (k + 1) × Fin (k + 1) → α) : ∑ p ∈ orderedPairs (k + 1), f p =
      (∑ j : Fin k, f (0, j.succ)) + ∑ p ∈ orderedPairs k, f (p.1.succ, p.2.succ) := by
  refine sum_union_image_disj ?_ (fun _ _ p _ h ↦ Fin.succ_ne_zero p.1 (congrArg Prod.fst h).symm)
    (fun _ _ h ↦ Fin.succ_injective k (Prod.mk.inj h).2)
    (fun _ _ h ↦ by simp only [Prod.mk.injEq, Fin.succ_inj] at h; exact Prod.ext h.1 h.2) f
  ext ⟨a, b⟩; simp only [mem_orderedPairs, Finset.mem_union, Finset.mem_image, Finset.mem_univ,
    true_and]; rcases Fin.eq_zero_or_eq_succ a with rfl | ⟨i, rfl⟩ <;>
    rcases Fin.eq_zero_or_eq_succ b with rfl | ⟨j, rfl⟩ <;>
    simp [Fin.succ_pos, Fin.succ_lt_succ_iff, ne_comm]

private lemma sum_orderedTriples_succ {α : Type*} [AddCommMonoid α] (k : ℕ)
    (f : Fin (k + 1) × Fin (k + 1) × Fin (k + 1) → α) : ∑ t ∈ orderedTriples (k + 1), f t =
      (∑ p ∈ orderedPairs k, f (0, p.1.succ, p.2.succ)) +
        ∑ t ∈ orderedTriples k, f (t.1.succ, t.2.1.succ, t.2.2.succ) := by
  refine sum_union_image_disj ?_ (fun _ _ t _ h ↦ Fin.succ_ne_zero t.1 (congrArg Prod.fst h).symm)
    (fun _ _ h ↦ by simp only [Prod.mk.injEq, Fin.succ_inj] at h; exact Prod.ext h.2.1 h.2.2)
    (fun _ _ h ↦ by
      simp only [Prod.mk.injEq, Fin.succ_inj] at h; exact Prod.ext h.1 (Prod.ext h.2.1 h.2.2)) f
  ext ⟨a, b, c⟩
  simp only [mem_orderedTriples, mem_orderedPairs, Finset.mem_union, Finset.mem_image]
  rcases Fin.eq_zero_or_eq_succ a with rfl | ⟨h, rfl⟩ <;>
    rcases Fin.eq_zero_or_eq_succ b with rfl | ⟨i, rfl⟩ <;>
    rcases Fin.eq_zero_or_eq_succ c with rfl | ⟨j, rfl⟩ <;>
    simp [Fin.succ_pos, Fin.succ_lt_succ_iff, ne_comm]

private lemma sum_orderedQuadruples_succ {α : Type*} [AddCommMonoid α] (k : ℕ)
    (f : Fin (k + 1) × Fin (k + 1) × Fin (k + 1) × Fin (k + 1) → α) :
    ∑ q ∈ orderedQuadruples (k + 1), f q =
      (∑ t ∈ orderedTriples k, f (0, t.1.succ, t.2.1.succ, t.2.2.succ)) +
        ∑ q ∈ orderedQuadruples k, f (q.1.succ, q.2.1.succ, q.2.2.1.succ, q.2.2.2.succ) := by
  refine sum_union_image_disj ?_ (fun _ _ q _ h ↦ Fin.succ_ne_zero q.1 (congrArg Prod.fst h).symm)
    (fun _ _ h ↦ by
      simp only [Prod.mk.injEq, Fin.succ_inj] at h; exact Prod.ext h.2.1 (Prod.ext h.2.2.1 h.2.2.2))
    (fun _ _ h ↦ by simp only [Prod.mk.injEq, Fin.succ_inj] at h
                    exact Prod.ext h.1 (Prod.ext h.2.1 (Prod.ext h.2.2.1 h.2.2.2))) f
  ext ⟨a, b, c, d⟩
  simp only [mem_orderedQuadruples, mem_orderedTriples, Finset.mem_union, Finset.mem_image]
  rcases Fin.eq_zero_or_eq_succ a with rfl | ⟨g, rfl⟩ <;>
    rcases Fin.eq_zero_or_eq_succ b with rfl | ⟨h, rfl⟩ <;>
    rcases Fin.eq_zero_or_eq_succ c with rfl | ⟨i, rfl⟩ <;>
    rcases Fin.eq_zero_or_eq_succ d with rfl | ⟨j, rfl⟩ <;>
    simp [Fin.succ_pos, Fin.succ_lt_succ_iff, ne_comm]

private lemma card_orderedPairs (k : ℕ) : #(orderedPairs k) = k.choose 2 := by
  induction k with | zero => decide | succ k ih =>
    rw [Finset.card_eq_sum_ones, sum_orderedPairs_succ, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul, mul_one, ← Finset.card_eq_sum_ones, ih, Nat.choose_succ_succ,
      Nat.choose_one_right, add_comm]

private lemma card_orderedTriples (k : ℕ) : #(orderedTriples k) = k.choose 3 := by
  induction k with | zero => decide | succ k ih =>
    rw [Finset.card_eq_sum_ones, sum_orderedTriples_succ, ← Finset.card_eq_sum_ones,
      ← Finset.card_eq_sum_ones, card_orderedPairs, ih, Nat.choose_succ_succ, add_comm]

private lemma card_orderedQuadruples (k : ℕ) : #(orderedQuadruples k) = k.choose 4 := by
  induction k with | zero => decide | succ k ih =>
    rw [Finset.card_eq_sum_ones, sum_orderedQuadruples_succ, ← Finset.card_eq_sum_ones,
      ← Finset.card_eq_sum_ones, card_orderedTriples, ih, Nat.choose_succ_succ, add_comm]

private lemma sum_sq_add_two_pairProdSum {k : ℕ} (x : Fin k → ℝ) :
    (∑ r : Fin k, x r) ^ 2 = (∑ r : Fin k, x r ^ 2) + 2 * ∑ p ∈ orderedPairs k, x p.1 * x p.2 := by
  induction k with | zero => simp [show orderedPairs 0 = ∅ by decide] | succ k ih =>
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ, sum_orderedPairs_succ]
    dsimp only; rw [← Finset.mul_sum]; linear_combination ih fun i ↦ x i.succ

private lemma sum_cube_sub_pow_three {k : ℕ} (x : Fin k → ℝ) :
    (∑ r : Fin k, x r) ^ 3 - ∑ r : Fin k, x r ^ 3 =
      3 * (∑ p ∈ orderedPairs k, (x p.1 ^ 2 * x p.2 + x p.1 * x p.2 ^ 2)) +
        6 * ∑ t ∈ orderedTriples k, x t.1 * x t.2.1 * x t.2.2 := by
  induction k with
  | zero => simp [show orderedPairs 0 = ∅ by decide, show orderedTriples 0 = ∅ by decide]
  | succ k ih =>
    have ih' := ih fun i ↦ x i.succ
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ, sum_orderedPairs_succ, sum_orderedTriples_succ]
    dsimp only; simp only [Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum] at ih' ⊢
    linear_combination ih' + 3 * x 0 * sum_sq_add_two_pairProdSum fun i ↦ x i.succ

private lemma sum_mul_pairProdSum {k : ℕ} (x : Fin k → ℝ) :
    (∑ r : Fin k, x r) * (∑ p ∈ orderedPairs k, x p.1 * x p.2) =
      (∑ p ∈ orderedPairs k, (x p.1 ^ 2 * x p.2 + x p.1 * x p.2 ^ 2)) +
        3 * ∑ t ∈ orderedTriples k, x t.1 * x t.2.1 * x t.2.2 := by
  induction k with
  | zero => simp [show orderedPairs 0 = ∅ by decide, show orderedTriples 0 = ∅ by decide]
  | succ k ih =>
    have ih' := ih fun i ↦ x i.succ
    rw [Fin.sum_univ_succ, sum_orderedPairs_succ, sum_orderedPairs_succ, sum_orderedTriples_succ]
    dsimp only; simp only [Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum] at ih' ⊢
    linear_combination ih' + x 0 * sum_sq_add_two_pairProdSum fun i ↦ x i.succ

private lemma pairProdSum_sq {k : ℕ} (x : Fin k → ℝ) :
    (∑ p ∈ orderedPairs k, x p.1 * x p.2) ^ 2 =
      (∑ p ∈ orderedPairs k, x p.1 ^ 2 * x p.2 ^ 2) +
        2 * (∑ t ∈ orderedTriples k, (x t.1 ^ 2 * x t.2.1 * x t.2.2 +
          x t.1 * x t.2.1 ^ 2 * x t.2.2 + x t.1 * x t.2.1 * x t.2.2 ^ 2)) +
        6 * ∑ q ∈ orderedQuadruples k, x q.1 * x q.2.1 * x q.2.2.1 * x q.2.2.2 := by
  induction k with
  | zero => simp [show orderedPairs 0 = ∅ by decide, show orderedTriples 0 = ∅ by decide,
      show orderedQuadruples 0 = ∅ by decide]
  | succ k ih =>
    have ih' := ih fun i ↦ x i.succ; have hmul' := sum_mul_pairProdSum fun i ↦ x i.succ
    rw [sum_orderedPairs_succ, sum_orderedPairs_succ, sum_orderedTriples_succ,
      sum_orderedQuadruples_succ]; dsimp only
    simp only [Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum] at ih' hmul' ⊢
    linear_combination ih' + x 0 ^ 2 * (sum_sq_add_two_pairProdSum fun i ↦ x i.succ) +
      2 * x 0 * hmul'

end IndexTuples

section AppendixADerivatives

private lemma choose_two_cast (m : ℕ) : (m.choose 2 : ℝ) = (m : ℝ) * ((m : ℝ) - 1) / 2 := by
  rw [Nat.choose_two_right, Nat.cast_div (Nat.even_mul_pred_self m).two_dvd (by norm_num)]
  cases m with | zero => simp | succ m => simp

private lemma choose_three_cast (m : ℕ) :
    (m.choose 3 : ℝ) = (m : ℝ) * ((m : ℝ) - 1) * ((m : ℝ) - 2) / 6 := by
  have hr := congrArg (fun u : ℕ ↦ (u : ℝ))
    (show 6 * m.choose 3 = m.descFactorial 3 by rw [Nat.descFactorial_eq_factorial_mul_choose]; rfl)
  rcases m with _ | _ | _ | m
  · norm_num
  · simp [Nat.choose_eq_zero_of_lt]
  · simp
  · simp only [Nat.descFactorial_succ, Nat.descFactorial_zero, mul_one, Nat.add_sub_cancel] at hr
    push_cast at hr ⊢; linarith

private lemma choose_four_cast (m : ℕ) :
    (m.choose 4 : ℝ) = (m : ℝ) * ((m : ℝ) - 1) * ((m : ℝ) - 2) * ((m : ℝ) - 3) / 24 := by
  have hr := congrArg (fun u : ℕ ↦ (u : ℝ)) (show 24 * m.choose 4 = m.descFactorial 4 by
    rw [Nat.descFactorial_eq_factorial_mul_choose]; rfl)
  rcases m with _ | _ | _ | _ | m
  · norm_num
  · simp [Nat.choose_eq_zero_of_lt]
  · simp [Nat.choose_eq_zero_of_lt]
  · simp
  · simp only [Nat.descFactorial_succ, Nat.descFactorial_zero, mul_one, Nat.add_sub_cancel] at hr
    push_cast at hr ⊢; linarith

/-- First derivative of the polynomial $q$-integer $[m]_X$ evaluated at $X = 1$ (Appendix A):
$\frac{d}{dq}[m]_q\big|_{q=1} = \binom{m}{2}$. -/
theorem derivative_polyQInt_eval_one (m : ℕ) :
    (Polynomial.derivative (QAnalogue.polyQInt ℝ m)).eval 1 = (m.choose 2 : ℝ) := by
  induction m with | zero => simp | succ m ih =>
    rw [QAnalogue.polyQInt_succ, Polynomial.derivative_add, Polynomial.derivative_X_pow,
      Polynomial.eval_add, ih, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X_pow,
      one_pow, mul_one, ← Nat.cast_add, Nat.choose_succ_succ, Nat.choose_one_right, add_comm]

/-- Second derivative of the polynomial $q$-integer $[m]_X$ evaluated at $X = 1$ (Appendix A):
$\frac{d^2}{dq^2}[m]_q\big|_{q=1} = \frac{m(m - 1)(m - 2)}{3}$. -/
theorem second_derivative_polyQInt_eval_one (m : ℕ) :
    (Polynomial.derivative (Polynomial.derivative (QAnalogue.polyQInt ℝ m))).eval 1 =
      (m : ℝ) * ((m : ℝ) - 1) * ((m : ℝ) - 2) / 3 := by
  induction m with | zero => simp | succ m ih =>
    rw [QAnalogue.polyQInt_succ, Polynomial.derivative_add, Polynomial.derivative_add,
      Polynomial.derivative_X_pow, Polynomial.derivative_mul, Polynomial.derivative_C, zero_mul,
      zero_add, Polynomial.derivative_X_pow, Polynomial.eval_add, ih, Polynomial.eval_mul,
      Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_C, Polynomial.eval_X_pow,
      one_pow, mul_one]
    cases m with | zero => simp | succ m =>
      simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]; ring

private lemma eval_one_polyQFactorial_pos (m : ℕ) : 0 < (QAnalogue.polyQFactorial ℝ m).eval 1 := by
  rw [QAnalogue.eval_polyQFactorial, QAnalogue.qFactorial_one_left]
  exact Nat.cast_pos.mpr (Nat.factorial_pos m)

private lemma eval_one_prod_polyQFactorial_ne {k : ℕ} (y : Fin k → ℕ) :
    (∏ i : Fin k, QAnalogue.polyQFactorial ℝ (y i)).eval 1 ≠ 0 := by
  rw [Polynomial.eval_prod]
  exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ ne_of_gt (eval_one_polyQFactorial_pos (y i))

private lemma derivative_polyQFactorial_eval_one (m : ℕ) :
    (Polynomial.derivative (QAnalogue.polyQFactorial ℝ m)).eval 1 =
      (QAnalogue.polyQFactorial ℝ m).eval 1 * ((m : ℝ) * ((m : ℝ) - 1) / 4) := by
  induction m with | zero => simp | succ m ih =>
    simp only [QAnalogue.polyQFactorial_succ, Polynomial.derivative_mul, Polynomial.eval_add,
      Polynomial.eval_mul, ih, derivative_polyQInt_eval_one, choose_two_cast,
      QAnalogue.eval_polyQInt, QAnalogue.qInt_one_left, Nat.cast_add, Nat.cast_one]; ring

private lemma second_derivative_polyQFactorial_eval_one (m : ℕ) :
    (Polynomial.derivative (Polynomial.derivative (QAnalogue.polyQFactorial ℝ m))).eval 1 =
      (QAnalogue.polyQFactorial ℝ m).eval 1 *
        ((m : ℝ) * ((m : ℝ) - 1) * ((m : ℝ) - 2) * (9 * (m : ℝ) + 13) / 144) := by
  induction m with | zero => simp | succ m ih =>
    simp only [QAnalogue.polyQFactorial_succ, Polynomial.derivative_mul, Polynomial.derivative_add,
      Polynomial.eval_add, Polynomial.eval_mul, ih, derivative_polyQFactorial_eval_one,
      derivative_polyQInt_eval_one, choose_two_cast, second_derivative_polyQInt_eval_one,
      QAnalogue.eval_polyQInt, QAnalogue.qInt_one_left, Nat.cast_add, Nat.cast_one]; ring

private noncomputable def qLogElasticity (P : ℝ[X]) : ℝ :=
  ((Polynomial.derivative (Polynomial.derivative P)).eval 1 + (Polynomial.derivative P).eval 1) /
    P.eval 1 - ((Polynomial.derivative P).eval 1 / P.eval 1) ^ 2

private lemma qLogElasticity_mul {P Q : ℝ[X]} (hP : P.eval 1 ≠ 0) (hQ : Q.eval 1 ≠ 0) :
    qLogElasticity (P * Q) = qLogElasticity P + qLogElasticity Q := by
  simp only [qLogElasticity, Polynomial.derivative_mul, Polynomial.derivative_add,
    Polynomial.eval_add, Polynomial.eval_mul]; field_simp [hP, hQ]; ring

private lemma qLogElasticity_prod {ι : Type*} (s : Finset ι) (g : ι → ℝ[X])
    (hg : ∀ i ∈ s, (g i).eval 1 ≠ 0) :
    qLogElasticity (∏ i ∈ s, g i) = ∑ i ∈ s, qLogElasticity (g i) := by
  induction s using Finset.cons_induction with | empty => simp [qLogElasticity] | cons a s ha ih =>
    have hs : (∏ i ∈ s, g i).eval 1 ≠ 0 := by
      rw [Polynomial.eval_prod]
      exact Finset.prod_ne_zero_iff.mpr fun i hi ↦ hg i (Finset.mem_cons_of_mem hi)
    rw [Finset.prod_cons, Finset.sum_cons, qLogElasticity_mul (hg a (Finset.mem_cons_self a s)) hs,
      ih fun i hi ↦ hg i (Finset.mem_cons_of_mem hi)]

private lemma qLogElasticity_polyQFactorial (m : ℕ) :
    qLogElasticity (QAnalogue.polyQFactorial ℝ m) =
      (m : ℝ) * ((m : ℝ) - 1) * (2 * (m : ℝ) + 5) / 72 := by
  have hne := ne_of_gt (eval_one_polyQFactorial_pos m)
  simp only [qLogElasticity, second_derivative_polyQFactorial_eval_one,
    derivative_polyQFactorial_eval_one]; field_simp [hne]; ring

/-- First derivative of the polynomial $q$-multinomial coefficient at $X = 1$ (Appendix A,
Eq. `\eqref{moment1}`):
$\frac{d}{dq}\binom{y_1 + \cdots + y_k}{y_1, \dots, y_k}_q\big|_{q=1} =
\frac{1}{2}\binom{y_1 + \cdots + y_k}{y_1, \dots, y_k} \sum_{1 \le i < j \le k} y_i y_j$. -/
theorem derivative_polyQMultinomial_eval_one {k : ℕ} (y : Fin k → ℕ) :
    (Polynomial.derivative (polyQMultinomial ℝ y)).eval 1 =
      (1 / 2 : ℝ) * (Nat.multinomial Finset.univ y : ℝ) * (maxInversions y : ℝ) := by
  have hder_prod : (Polynomial.derivative (∏ i : Fin k, QAnalogue.polyQFactorial ℝ (y i))).eval 1 =
      (∏ i : Fin k, QAnalogue.polyQFactorial ℝ (y i)).eval 1 *
        ∑ i : Fin k, (y i : ℝ) * ((y i : ℝ) - 1) / 4 := by
    induction (Finset.univ : Finset (Fin k)) using Finset.cons_induction with
    | empty => simp | cons a s ha ih =>
      simp only [Finset.prod_cons, Finset.sum_cons, Polynomial.derivative_mul, Polynomial.eval_add,
        Polynomial.eval_mul, ih, derivative_polyQFactorial_eval_one]; ring
  have hfg := congrArg (fun P : ℝ[X] ↦ (Polynomial.derivative P).eval 1)
    (polyQMultinomial_mul_prod_polyQFactorial ℝ y)
  rw [Polynomial.derivative_mul, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_mul,
    hder_prod, derivative_polyQFactorial_eval_one, ← polyQMultinomial_mul_prod_polyQFactorial ℝ y,
    Polynomial.eval_mul, eval_polyQMultinomial, qMultinomial_one] at hfg
  have h2 := congrArg (fun m : ℕ ↦ (m : ℝ)) (two_mul_maxInversions_add_sum_sq y); push_cast at h2
  have hsum : ∑ i : Fin k, (y i : ℝ) * ((y i : ℝ) - 1) / 4 =
      ((∑ i : Fin k, (y i : ℝ) ^ 2) - ∑ i : Fin k, (y i : ℝ)) / 4 := by
    rw [← Finset.sum_div, ← Finset.sum_sub_distrib]
    exact congrArg (· / 4) (Finset.sum_congr rfl fun i _ ↦ by ring)
  have hdiff : ((∑ i : Fin k, y i : ℕ) : ℝ) * (((∑ i : Fin k, y i : ℕ) : ℝ) - 1) / 4 -
      ∑ i : Fin k, (y i : ℝ) * ((y i : ℝ) - 1) / 4 = (1 / 2 : ℝ) * (maxInversions y : ℝ) := by
    rw [Nat.cast_sum Finset.univ y, hsum]; linear_combination -(1 / 4 : ℝ) * h2
  refine mul_right_cancel₀ (eval_one_prod_polyQFactorial_ne y) ?_
  calc (Polynomial.derivative (polyQMultinomial ℝ y)).eval 1 *
        (∏ i : Fin k, QAnalogue.polyQFactorial ℝ (y i)).eval 1
      = (Nat.multinomial Finset.univ y : ℝ) * ((((∑ i : Fin k, y i : ℕ) : ℝ) *
          (((∑ i : Fin k, y i : ℕ) : ℝ) - 1) / 4) - ∑ i : Fin k, (y i : ℝ) * ((y i : ℝ) - 1) / 4) *
          (∏ i : Fin k, QAnalogue.polyQFactorial ℝ (y i)).eval 1 := by linarith
    _ = ((1 / 2 : ℝ) * (Nat.multinomial Finset.univ y : ℝ) * (maxInversions y : ℝ)) *
          (∏ i : Fin k, QAnalogue.polyQFactorial ℝ (y i)).eval 1 := by rw [hdiff]; ring

/-- Second $q$-derivative of $\binom{y_1 + \cdots + y_k}{y_1,\dots,y_k}_q$ evaluated at $q = 1$,
namely $\frac{d}{dq}\left(q\frac{d}{dq}\binom{y_1 + \cdots + y_k}{y_1,\dots,y_k}_q\right)_{q=1}$
(Appendix A, Eq. `\eqref{moment2}`). -/
theorem q_derivative_polyQMultinomial_eval_one {k : ℕ} (y : Fin k → ℕ) :
    (Polynomial.derivative (Polynomial.X * Polynomial.derivative (polyQMultinomial ℝ y))).eval 1 =
      (Nat.multinomial Finset.univ y : ℝ) * ((1 / 12 : ℝ) * (∑ p ∈ orderedPairs k,
          ((y p.1 : ℝ) * (y p.2 : ℝ) + (y p.1 : ℝ) ^ 2 * (y p.2 : ℝ) +
            (y p.1 : ℝ) * (y p.2 : ℝ) ^ 2)) +
        (1 / 6 : ℝ) * (∑ t ∈ orderedTriples k, (y t.1 : ℝ) * (y t.2.1 : ℝ) * (y t.2.2 : ℝ)) +
        (1 / 4 : ℝ) * (maxInversions y : ℝ) ^ 2) := by
  let F : ℝ[X] := polyQMultinomial ℝ y; let yr : Fin k → ℝ := fun r ↦ (y r : ℝ)
  have hF_eval : F.eval 1 = (Nat.multinomial Finset.univ y : ℝ) := by
    simp [F, eval_polyQMultinomial, qMultinomial_one]
  have hm_ne : (Nat.multinomial Finset.univ y : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.multinomial_pos Finset.univ y))
  have hF_ne : F.eval 1 ≠ 0 := hF_eval ▸ hm_ne
  have hL : qLogElasticity F + qLogElasticity (∏ i : Fin k, QAnalogue.polyQFactorial ℝ (y i)) =
      qLogElasticity (QAnalogue.polyQFactorial ℝ (∑ i : Fin k, y i)) := by
    rw [← qLogElasticity_mul hF_ne (eval_one_prod_polyQFactorial_ne y)]
    exact congrArg qLogElasticity (polyQMultinomial_mul_prod_polyQFactorial ℝ y)
  rw [qLogElasticity_prod Finset.univ _ (fun i _ ↦ ne_of_gt (eval_one_polyQFactorial_pos (y i)))]
    at hL; simp_rw [qLogElasticity_polyQFactorial] at hL
  have hsum : ∑ i : Fin k, yr i * (yr i - 1) * (2 * yr i + 5) / 72 =
      (2 * (∑ i : Fin k, yr i ^ 3) + 3 * (∑ i : Fin k, yr i ^ 2) - 5 * ∑ i : Fin k, yr i) / 72 := by
    rw [← Finset.sum_div]; congr 1
    simp only [show ∀ i : Fin k, yr i * (yr i - 1) * (2 * yr i + 5) =
      2 * yr i ^ 3 + 3 * yr i ^ 2 - 5 * yr i from fun i ↦ by ring,
      Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hH_sub : ((∑ i : Fin k, y i : ℕ) : ℝ) * (((∑ i : Fin k, y i : ℕ) : ℝ) - 1) *
      (2 * ((∑ i : Fin k, y i : ℕ) : ℝ) + 5) / 72 -
      ∑ i : Fin k, yr i * (yr i - 1) * (2 * yr i + 5) / 72 =
      (1 / 36 : ℝ) * ((∑ i : Fin k, yr i) ^ 3 - ∑ i : Fin k, yr i ^ 3) +
        (1 / 24 : ℝ) * ((∑ i : Fin k, yr i) ^ 2 - ∑ i : Fin k, yr i ^ 2) := by
    rw [Nat.cast_sum Finset.univ y, hsum]; ring
  have hcube_sub := sum_cube_sub_pow_three yr
  have hLF : qLogElasticity F = (1 / 12 : ℝ) * (∑ p ∈ orderedPairs k,
      (yr p.1 * yr p.2 + yr p.1 ^ 2 * yr p.2 + yr p.1 * yr p.2 ^ 2)) +
      (1 / 6 : ℝ) * (∑ t ∈ orderedTriples k, yr t.1 * yr t.2.1 * yr t.2.2) := by
    simp only [Finset.sum_add_distrib] at hcube_sub ⊢
    linear_combination hL + hH_sub + (1 / 36 : ℝ) * hcube_sub +
      (1 / 24 : ℝ) * sum_sq_add_two_pairProdSum yr
  have hxd : (Polynomial.derivative (Polynomial.X * Polynomial.derivative F)).eval 1 =
      F.eval 1 * (qLogElasticity F + ((Polynomial.derivative F).eval 1 / F.eval 1) ^ 2) := by
    simp only [qLogElasticity, Polynomial.derivative_mul, Polynomial.derivative_X, one_mul,
      Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X]; field_simp [hF_ne]; ring
  have hF1 : (Polynomial.derivative F).eval 1 / (Nat.multinomial Finset.univ y : ℝ) =
      (1 / 2 : ℝ) * (maxInversions y : ℝ) := by
    rw [derivative_polyQMultinomial_eval_one]; field_simp [hm_ne]
  rw [hxd, hF_eval, hLF, hF1]; dsimp only [yr]; ring

end AppendixADerivatives

section Lemma31

private lemma eval_one_map_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ[X]) :
    (∑ x ∈ s, f x).eval 1 = ∑ x ∈ s, (f x).eval 1 := by
  simpa only [Polynomial.coe_evalRingHom] using map_sum (Polynomial.evalRingHom (1 : ℝ)) f s

/-- First power sum of inversion counts (Section 3, Lemma 3.1, Eq. `\eqref{mom1}`):
$\sum_{i \ge 0} i \cdot \mathrm{inv}(y_1, \dots, y_k; i) =
\frac{1}{2}\binom{y_1 + \cdots + y_k}{y_1, \dots, y_k} \sum_{1 \le i < j \le k} y_i y_j$. -/
theorem sum_mul_invCount {k : ℕ} (y : Fin k → ℕ) :
    ∑ i ∈ Finset.range (maxInversions y + 1), (i : ℝ) * (invCount y i : ℝ) =
      (1 / 2 : ℝ) * (Nat.multinomial Finset.univ y : ℝ) * (maxInversions y : ℝ) := by
  have hder := congrArg (fun P : ℝ[X] ↦ (Polynomial.derivative P).eval 1)
    (sum_invCount_mul_X_pow ℝ y)
  rw [map_sum, eval_one_map_sum] at hder
  simp only [Polynomial.derivative_mul, Polynomial.derivative_natCast, zero_mul, zero_add,
    Polynomial.derivative_X_pow, Polynomial.eval_mul, Polynomial.eval_natCast, Polynomial.eval_C,
    Polynomial.eval_X_pow, one_pow, mul_one] at hder
  simp_rw [mul_comm (_ : ℝ) (invCount y _ : ℝ)]; rw [hder, derivative_polyQMultinomial_eval_one]

/-- Second power sum of inversion counts, expanded over strict index tuples (Section 3,
Lemma 3.1, Eq. `\eqref{mom2}`, first form). -/
theorem sum_sq_mul_invCount {k : ℕ} (y : Fin k → ℕ) :
    ∑ i ∈ Finset.range (maxInversions y + 1), (i : ℝ) ^ 2 * (invCount y i : ℝ) =
      (Nat.multinomial Finset.univ y : ℝ) *
        ((1 / 12 : ℝ) * ∑ p ∈ orderedPairs k, (y p.1 : ℝ) * (y p.2 : ℝ) +
          (1 / 12 : ℝ) * ∑ p ∈ orderedPairs k, (y p.1 : ℝ) ^ 2 * (y p.2 : ℝ) +
          (1 / 12 : ℝ) * ∑ p ∈ orderedPairs k, (y p.1 : ℝ) * (y p.2 : ℝ) ^ 2 +
          (1 / 4 : ℝ) * ∑ p ∈ orderedPairs k, (y p.1 : ℝ) ^ 2 * (y p.2 : ℝ) ^ 2 +
          (1 / 6 : ℝ) * ∑ t ∈ orderedTriples k, (y t.1 : ℝ) * (y t.2.1 : ℝ) * (y t.2.2 : ℝ) +
          (1 / 2 : ℝ) * ∑ t ∈ orderedTriples k, (y t.1 : ℝ) ^ 2 * (y t.2.1 : ℝ) * (y t.2.2 : ℝ) +
          (1 / 2 : ℝ) * ∑ t ∈ orderedTriples k, (y t.1 : ℝ) * (y t.2.1 : ℝ) ^ 2 * (y t.2.2 : ℝ) +
          (1 / 2 : ℝ) * ∑ t ∈ orderedTriples k, (y t.1 : ℝ) * (y t.2.1 : ℝ) * (y t.2.2 : ℝ) ^ 2 +
          (3 / 2 : ℝ) * ∑ q ∈ orderedQuadruples k,
            (y q.1 : ℝ) * (y q.2.1 : ℝ) * (y q.2.2.1 : ℝ) * (y q.2.2.2 : ℝ)) := by
  have hder := congrArg
    (fun P : ℝ[X] ↦ (Polynomial.derivative (Polynomial.X * Polynomial.derivative P)).eval 1)
    (sum_invCount_mul_X_pow ℝ y)
  rw [map_sum, Finset.mul_sum, map_sum, eval_one_map_sum] at hder
  have hlhs : (∑ x ∈ Finset.range (maxInversions y + 1), (Polynomial.derivative (Polynomial.X *
      Polynomial.derivative ((invCount y x : ℝ[X]) * Polynomial.X ^ x))).eval 1) =
      ∑ i ∈ Finset.range (maxInversions y + 1), (i : ℝ) ^ 2 * (invCount y i : ℝ) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Polynomial.derivative_mul, Polynomial.derivative_natCast, Polynomial.derivative_C,
      zero_mul, zero_add, Polynomial.derivative_X, one_mul, Polynomial.derivative_X_pow,
      Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_natCast, Polynomial.eval_C,
      Polynomial.eval_X, Polynomial.eval_X_pow, one_pow, mul_one]
    cases i with | zero => simp | succ i =>
      simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]; ring
  rw [hlhs, q_derivative_polyQMultinomial_eval_one] at hder
  rw [hder, show (maxInversions y : ℝ) = ∑ p ∈ orderedPairs k, (y p.1 : ℝ) * (y p.2 : ℝ) by
    simp [maxInversions_def], pairProdSum_sq fun r ↦ (y r : ℝ)]
  simp only [Finset.sum_add_distrib]; ring

private lemma split_filter_union {α : Type*} [Fintype α]
    (P Q : α → Prop) [DecidablePred P] [DecidablePred Q] (t : Finset α)
    (hiff : ∀ x, P x ↔ Q x ∨ x ∈ t) (hdisj : ∀ x, ¬(Q x ∧ x ∈ t)) (f : α → ℝ) :
    (∑ x ∈ Finset.univ.filter P, f x) = (∑ x ∈ Finset.univ.filter Q, f x) + ∑ x ∈ t, f x := by
  classical
  have heq : Finset.univ.filter P = Finset.univ.filter Q ∪ t := by ext x; simp [hiff]
  rw [heq, Finset.sum_union (Finset.disjoint_left.mpr fun x hq ht ↦
    hdisj x ⟨(Finset.mem_filter.mp hq).2, ht⟩)]

private lemma nbij_filter {α β : Type*} [Fintype α]
    (Q : α → Prop) [DecidablePred Q] (t : Finset β) (toFun : α → β) (invFun : β → α)
    (hmem : ∀ x, Q x → toFun x ∈ t) (hinv : ∀ y ∈ t, Q (invFun y))
    (hleft : ∀ x, Q x → invFun (toFun x) = x) (hright : ∀ y ∈ t, toFun (invFun y) = y)
    (f : α → ℝ) (g : β → ℝ) (hval : ∀ x, Q x → f x = g (toFun x)) :
    (∑ x ∈ Finset.univ.filter Q, f x) = ∑ y ∈ t, g y :=
  Finset.sum_nbij' toFun invFun (fun x hx ↦ hmem x (Finset.mem_filter.mp hx).2)
    (fun y hy ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hinv y hy⟩)
    (fun x hx ↦ hleft x (Finset.mem_filter.mp hx).2) hright
    (fun x hx ↦ hval x (Finset.mem_filter.mp hx).2)

private lemma split_triple_weak {k : ℕ}
    (P Q : Fin k × Fin k × Fin k → Prop) [DecidablePred P] [DecidablePred Q]
    (hiff : ∀ t, P t ↔ Q t ∨ t ∈ orderedTriples k := by
      intro t; simp only [mem_orderedTriples]; constructor <;> intro <;> omega)
    (hdisj : ∀ t, ¬(Q t ∧ t ∈ orderedTriples k) := by simp only [mem_orderedTriples]; omega)
    (f : Fin k × Fin k × Fin k → ℝ) :
    (∑ t ∈ Finset.univ.filter P, f t) =
      (∑ t ∈ Finset.univ.filter Q, f t) + ∑ t ∈ orderedTriples k, f t :=
  split_filter_union P Q (orderedTriples k) hiff hdisj f

private lemma split_quad_weak {k : ℕ}
    (P Q : Fin k × Fin k × Fin k × Fin k → Prop) [DecidablePred P] [DecidablePred Q]
    (hiff : ∀ q, P q ↔ Q q ∨ q ∈ orderedQuadruples k := by
      intro q; simp only [mem_orderedQuadruples]; constructor <;> intro <;> omega)
    (hdisj : ∀ q, ¬(Q q ∧ q ∈ orderedQuadruples k) := by simp only [mem_orderedQuadruples]; omega)
    (f : Fin k × Fin k × Fin k × Fin k → ℝ) :
    (∑ q ∈ Finset.univ.filter P, f q) =
      (∑ q ∈ Finset.univ.filter Q, f q) + ∑ q ∈ orderedQuadruples k, f q :=
  split_filter_union P Q (orderedQuadruples k) hiff hdisj f

/-- Second power sum of inversion counts, expressed via weak-inequality multisums (Section 3,
Lemma 3.1, Eq. `\eqref{mom2}`, second form). -/
theorem sum_sq_mul_invCount_weak {k : ℕ} (y : Fin k → ℕ) :
    ∑ i ∈ Finset.range (maxInversions y + 1), (i : ℝ) ^ 2 * (invCount y i : ℝ) =
      (1 / 12 : ℝ) * (Nat.multinomial Finset.univ y : ℝ) *
        ((∑ p ∈ orderedPairs k, (y p.1 : ℝ) * (y p.2 : ℝ)) +
          ((∑ t ∈ Finset.univ.filter (fun t : Fin k × Fin k × Fin k ↦
              t.1 ≤ t.2.1 ∧ t.2.1 < t.2.2), (y t.1 : ℝ) * (y t.2.1 : ℝ) * (y t.2.2 : ℝ)) +
            (∑ t ∈ Finset.univ.filter (fun t : Fin k × Fin k × Fin k ↦
              t.1 < t.2.1 ∧ t.2.1 ≤ t.2.2), (y t.1 : ℝ) * (y t.2.1 : ℝ) * (y t.2.2 : ℝ))) +
          6 * ((∑ q ∈ Finset.univ.filter (fun q : Fin k × Fin k × Fin k × Fin k ↦
                q.1 ≤ q.2.1 ∧ q.2.1 < q.2.2.1 ∧ q.2.2.1 < q.2.2.2),
              (y q.1 : ℝ) * (y q.2.1 : ℝ) * (y q.2.2.1 : ℝ) * (y q.2.2.2 : ℝ)) +
            (∑ q ∈ Finset.univ.filter (fun q : Fin k × Fin k × Fin k × Fin k ↦
                q.1 < q.2.1 ∧ q.2.1 ≤ q.2.2.1 ∧ q.2.2.1 < q.2.2.2),
              (y q.1 : ℝ) * (y q.2.1 : ℝ) * (y q.2.2.1 : ℝ) * (y q.2.2.2 : ℝ)) +
            (∑ q ∈ Finset.univ.filter (fun q : Fin k × Fin k × Fin k × Fin k ↦
                q.1 < q.2.1 ∧ q.2.1 < q.2.2.1 ∧ q.2.2.1 ≤ q.2.2.2),
              (y q.1 : ℝ) * (y q.2.1 : ℝ) * (y q.2.2.1 : ℝ) * (y q.2.2.2 : ℝ))) +
          3 * ∑ q ∈ Finset.univ.filter (fun q : Fin k × Fin k × Fin k × Fin k ↦
              q.1 = q.2.1 ∧ q.2.1 < q.2.2.1 ∧ q.2.2.1 = q.2.2.2),
            (y q.1 : ℝ) * (y q.2.1 : ℝ) * (y q.2.2.1 : ℝ) * (y q.2.2.2 : ℝ)) := by
  let ft : Fin k × Fin k × Fin k → ℝ := fun t ↦ (y t.1 : ℝ) * (y t.2.1 : ℝ) * (y t.2.2 : ℝ)
  let fq : Fin k × Fin k × Fin k × Fin k → ℝ :=
    fun q ↦ (y q.1 : ℝ) * (y q.2.1 : ℝ) * (y q.2.2.1 : ℝ) * (y q.2.2.2 : ℝ)
  have ht1' := nbij_filter (fun t : Fin k × Fin k × Fin k ↦ t.1 = t.2.1 ∧ t.2.1 < t.2.2)
    (orderedPairs k) (fun t ↦ (t.1, t.2.2)) (fun p ↦ (p.1, p.1, p.2))
    (fun _ h ↦ mem_orderedPairs.mpr (h.1 ▸ h.2)) (fun _ h ↦ ⟨rfl, mem_orderedPairs.mp h⟩)
    (fun _ ⟨h1, _⟩ ↦ Prod.ext rfl (Prod.ext h1 rfl)) (fun _ _ ↦ rfl) ft
    (fun p ↦ (y p.1 : ℝ) ^ 2 * (y p.2 : ℝ)) (fun _ ⟨h1, _⟩ ↦ by dsimp only [ft]; rw [h1]; ring)
  have ht2' := nbij_filter (fun t : Fin k × Fin k × Fin k ↦ t.1 < t.2.1 ∧ t.2.1 = t.2.2)
    (orderedPairs k) (fun t ↦ (t.1, t.2.1)) (fun p ↦ (p.1, p.2, p.2))
    (fun _ h ↦ mem_orderedPairs.mpr h.1) (fun _ h ↦ ⟨mem_orderedPairs.mp h, rfl⟩)
    (fun _ ⟨_, h2⟩ ↦ Prod.ext rfl (Prod.ext rfl h2)) (fun _ _ ↦ rfl) ft
    (fun p ↦ (y p.1 : ℝ) * (y p.2 : ℝ) ^ 2) (fun _ ⟨_, h2⟩ ↦ by dsimp only [ft]; rw [h2]; ring)
  have hq1' := nbij_filter
    (fun q : Fin k × Fin k × Fin k × Fin k ↦ q.1 = q.2.1 ∧ q.2.1 < q.2.2.1 ∧ q.2.2.1 < q.2.2.2)
    (orderedTriples k) (fun q ↦ (q.1, q.2.2.1, q.2.2.2)) (fun t ↦ (t.1, t.1, t.2.1, t.2.2))
    (fun _ h ↦ mem_orderedTriples.mpr (by dsimp; omega)) (fun _ h ↦ ⟨rfl, mem_orderedTriples.mp h⟩)
    (fun _ ⟨h1, _⟩ ↦ Prod.ext rfl (Prod.ext h1 rfl)) (fun _ _ ↦ rfl) fq
    (fun t ↦ (y t.1 : ℝ) ^ 2 * (y t.2.1 : ℝ) * (y t.2.2 : ℝ))
    (fun _ ⟨h1, _⟩ ↦ by dsimp only [fq]; rw [h1]; ring)
  have hq2' := nbij_filter
    (fun q : Fin k × Fin k × Fin k × Fin k ↦ q.1 < q.2.1 ∧ q.2.1 = q.2.2.1 ∧ q.2.2.1 < q.2.2.2)
    (orderedTriples k) (fun q ↦ (q.1, q.2.1, q.2.2.2)) (fun t ↦ (t.1, t.2.1, t.2.1, t.2.2))
    (fun _ h ↦ mem_orderedTriples.mpr (by dsimp; omega))
    (fun _ h ↦ let ⟨h12, h23⟩ := mem_orderedTriples.mp h; ⟨h12, rfl, h23⟩)
    (fun _ ⟨_, h2, _⟩ ↦ Prod.ext rfl (Prod.ext rfl (Prod.ext h2 rfl))) (fun _ _ ↦ rfl) fq
    (fun t ↦ (y t.1 : ℝ) * (y t.2.1 : ℝ) ^ 2 * (y t.2.2 : ℝ))
    (fun _ ⟨_, h2, _⟩ ↦ by dsimp only [fq]; rw [h2]; ring)
  have hq3' := nbij_filter
    (fun q : Fin k × Fin k × Fin k × Fin k ↦ q.1 < q.2.1 ∧ q.2.1 < q.2.2.1 ∧ q.2.2.1 = q.2.2.2)
    (orderedTriples k) (fun q ↦ (q.1, q.2.1, q.2.2.1)) (fun t ↦ (t.1, t.2.1, t.2.2, t.2.2))
    (fun _ h ↦ mem_orderedTriples.mpr ⟨h.1, h.2.1⟩)
    (fun _ h ↦ let ⟨h12, h23⟩ := mem_orderedTriples.mp h; ⟨h12, h23, rfl⟩)
    (fun _ ⟨_, _, h3⟩ ↦ Prod.ext rfl (Prod.ext rfl (Prod.ext rfl h3))) (fun _ _ ↦ rfl) fq
    (fun t ↦ (y t.1 : ℝ) * (y t.2.1 : ℝ) * (y t.2.2 : ℝ) ^ 2)
    (fun _ ⟨_, _, h3⟩ ↦ by dsimp only [fq]; rw [h3]; ring)
  have hdiag := nbij_filter
    (fun q : Fin k × Fin k × Fin k × Fin k ↦ q.1 = q.2.1 ∧ q.2.1 < q.2.2.1 ∧ q.2.2.1 = q.2.2.2)
    (orderedPairs k) (fun q ↦ (q.1, q.2.2.1)) (fun p ↦ (p.1, p.1, p.2, p.2))
    (fun _ h ↦ mem_orderedPairs.mpr (h.1 ▸ h.2.1)) (fun _ h ↦ ⟨rfl, mem_orderedPairs.mp h, rfl⟩)
    (fun _ ⟨h1, _, h3⟩ ↦ Prod.ext rfl (Prod.ext h1 (Prod.ext rfl h3))) (fun _ _ ↦ rfl) fq
    (fun p ↦ (y p.1 : ℝ) ^ 2 * (y p.2 : ℝ) ^ 2)
    (fun _ ⟨h1, _, h3⟩ ↦ by dsimp only [fq]; rw [h1, h3]; ring)
  change _ = (1 / 12 : ℝ) * (Nat.multinomial Finset.univ y : ℝ) *
    ((∑ p ∈ orderedPairs k, (y p.1 : ℝ) * (y p.2 : ℝ)) +
      ((∑ t ∈ Finset.univ.filter _, ft t) + (∑ t ∈ Finset.univ.filter _, ft t)) +
      6 * ((∑ q ∈ Finset.univ.filter _, fq q) + (∑ q ∈ Finset.univ.filter _, fq q) +
        (∑ q ∈ Finset.univ.filter _, fq q)) + 3 * ∑ q ∈ Finset.univ.filter _, fq q)
  rw [split_triple_weak _ (fun t ↦ t.1 = t.2.1 ∧ t.2.1 < t.2.2) (f := ft), ht1',
    split_triple_weak _ (fun t ↦ t.1 < t.2.1 ∧ t.2.1 = t.2.2) (f := ft), ht2',
    split_quad_weak _ (fun q ↦ q.1 = q.2.1 ∧ q.2.1 < q.2.2.1 ∧ q.2.2.1 < q.2.2.2) (f := fq), hq1',
    split_quad_weak _ (fun q ↦ q.1 < q.2.1 ∧ q.2.1 = q.2.2.1 ∧ q.2.2.1 < q.2.2.2) (f := fq), hq2',
    split_quad_weak _ (fun q ↦ q.1 < q.2.1 ∧ q.2.1 < q.2.2.1 ∧ q.2.2.1 = q.2.2.2) (f := fq), hq3',
    hdiag, sum_sq_mul_invCount]; ring

/-- Specialization of Lemma 3.1 to $k = 2$ (Section 3, Eq. `\eqref{mom2k2}`). -/
theorem sum_sq_mul_invCount_k2 (y : Fin 2 → ℕ) :
    ∑ i ∈ Finset.range (maxInversions y + 1), (i : ℝ) ^ 2 * (invCount y i : ℝ) =
      (Nat.multinomial Finset.univ y : ℝ) *
        ((1 / 12 : ℝ) * ((y 0 : ℝ) * (y 1 : ℝ) + (y 0 : ℝ) ^ 2 * (y 1 : ℝ) +
          (y 0 : ℝ) * (y 1 : ℝ) ^ 2) + (1 / 4 : ℝ) * (y 0 : ℝ) ^ 2 * (y 1 : ℝ) ^ 2) := by
  rw [sum_sq_mul_invCount, show orderedPairs 2 = {(0, 1)} by decide,
    show orderedTriples 2 = ∅ by decide, show orderedQuadruples 2 = ∅ by decide]
  simp only [Finset.sum_singleton, Finset.sum_empty, mul_zero, add_zero]; ring

/-- Specialization of Lemma 3.1 to $k = 3$ (Section 3, Eq. `\eqref{mom2k3}`). -/
theorem sum_sq_mul_invCount_k3 (y : Fin 3 → ℕ) :
    ∑ i ∈ Finset.range (maxInversions y + 1), (i : ℝ) ^ 2 * (invCount y i : ℝ) =
      (Nat.multinomial Finset.univ y : ℝ) *
        ((1 / 12 : ℝ) * ((∑ p ∈ orderedPairs 3, (y p.1 : ℝ) * (y p.2 : ℝ)) +
            (∑ p ∈ orderedPairs 3, (y p.1 : ℝ) ^ 2 * (y p.2 : ℝ)) +
            (∑ p ∈ orderedPairs 3, (y p.1 : ℝ) * (y p.2 : ℝ) ^ 2)) +
          (1 / 4 : ℝ) * (∑ p ∈ orderedPairs 3, (y p.1 : ℝ) ^ 2 * (y p.2 : ℝ) ^ 2) +
          (1 / 6 : ℝ) * ((y 0 : ℝ) * (y 1 : ℝ) * (y 2 : ℝ)) +
          (1 / 2 : ℝ) * ((y 0 : ℝ) ^ 2 * (y 1 : ℝ) * (y 2 : ℝ) +
            (y 0 : ℝ) * (y 1 : ℝ) ^ 2 * (y 2 : ℝ) +
            (y 0 : ℝ) * (y 1 : ℝ) * (y 2 : ℝ) ^ 2)) := by
  rw [sum_sq_mul_invCount, show orderedTriples 3 = {(0, 1, 2)} by decide,
    show orderedQuadruples 3 = ∅ by decide]
  simp only [Finset.sum_singleton, Finset.sum_empty, mul_zero, add_zero]; ring

end Lemma31

section MomentsTheorem41

/-- Expected value $E(I)$ of the inversion count under the refined multinomial distribution. -/
noncomputable def expectedInv (n : ℕ) {k : ℕ} (p : Convexity.StdSimplex NNReal (Fin k)) : ℝ :=
  ∑ y ∈ weakCompFinset k n, ∑ i ∈ Finset.range (maxInversions y + 1),
    (i : ℝ) * ((invCount y i : ℝ) * ∏ r : Fin k, (p.weights r : ℝ) ^ y r)

/-- Second raw moment $E(I^2)$ of the inversion count under the refined multinomial distribution. -/
noncomputable def expectedInvSq (n : ℕ) {k : ℕ} (p : Convexity.StdSimplex NNReal (Fin k)) : ℝ :=
  ∑ y ∈ weakCompFinset k n, ∑ i ∈ Finset.range (maxInversions y + 1),
    (i : ℝ) ^ 2 * ((invCount y i : ℝ) * ∏ r : Fin k, (p.weights r : ℝ) ^ y r)

/-- Variance $V(I) = E(I^2) - E(I)^2$ of the inversion count under the refined multinomial
distribution. -/
noncomputable def varianceInv (n : ℕ) {k : ℕ} (p : Convexity.StdSimplex NNReal (Fin k)) : ℝ :=
  expectedInvSq n p - (expectedInv n p) ^ 2

private noncomputable def mWeight {k : ℕ} (p : Convexity.StdSimplex NNReal (Fin k))
    (y : Fin k → ℕ) : ℝ := TauCeti.Probability.multinomialWeightReal p.weights y

private lemma descFactorial_mul_factorial_add (z a : ℕ) :
    (z + a).descFactorial a * z.factorial = (z + a).factorial := by
  induction a generalizing z with | zero => simp | succ a ih =>
    rw [Nat.descFactorial_succ, show z + (a + 1) - a = z + 1 by omega,
      show z + (a + 1) = (z + 1) + a by omega, mul_comm (z + 1), mul_assoc, ← Nat.factorial_succ,
      ih (z + 1)]

private lemma sum_mWeight_mul_descFactorial {k : ℕ} (n : ℕ)
    (p : Convexity.StdSimplex NNReal (Fin k)) (a : Fin k → ℕ) :
    ∑ y ∈ weakCompFinset k n, mWeight p y * ∏ r : Fin k, ((y r).descFactorial (a r) : ℝ) =
      (n.descFactorial (∑ r : Fin k, a r) : ℝ) * ∏ r : Fin k, (p.weights r : ℝ) ^ a r := by
  by_cases hle : ∑ r : Fin k, a r ≤ n
  · obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le hle
    rw [← Finset.sum_subset
      (Finset.filter_subset (fun y : Fin k → ℕ ↦ ∀ r : Fin k, a r ≤ y r) (weakCompFinset k n))]
    · have hbij : ∑ y ∈ (weakCompFinset k n).filter (fun y ↦ ∀ r : Fin k, a r ≤ y r),
          mWeight p y * ∏ r : Fin k, ((y r).descFactorial (a r) : ℝ) =
          ∑ z ∈ weakCompFinset k m, mWeight p (fun r ↦ z r + a r) *
            ∏ r : Fin k, ((z r + a r).descFactorial (a r) : ℝ) := by
        refine Finset.sum_nbij' (fun y r ↦ y r - a r) (fun z r ↦ z r + a r)
          (fun y hy ↦ ?_) (fun z hz ↦ ?_) (fun y hy ↦ ?_) (fun _ _ ↦ ?_) (fun y hy ↦ ?_)
        · simp only [Finset.mem_filter, mem_weakCompFinset_iff] at hy ⊢
          rw [Finset.sum_tsub_distrib Finset.univ (fun r _ ↦ hy.2 r), hy.1]; omega
        · simp only [Finset.mem_filter, mem_weakCompFinset_iff] at hz ⊢
          exact ⟨by rw [Finset.sum_add_distrib, hz, hm, add_comm], fun _ ↦ Nat.le_add_left _ _⟩
        · simp only [Finset.mem_filter] at hy; ext r; exact Nat.sub_add_cancel (hy.2 r)
        · ext r; exact Nat.add_sub_cancel _ _
        · simp only [Finset.mem_filter] at hy
          have hy_eq : (fun r : Fin k ↦ y r - a r + a r) = y :=
            funext fun r ↦ Nat.sub_add_cancel (hy.2 r)
          exact congrArg₂ (· * ·) (congrArg _ hy_eq.symm)
            (Finset.prod_congr rfl fun r _ ↦ by dsimp only; rw [Nat.sub_add_cancel (hy.2 r)])
      rw [hbij]; have hterm : ∀ z ∈ weakCompFinset k m, mWeight p (fun r ↦ z r + a r) *
          ∏ r : Fin k, ((z r + a r).descFactorial (a r) : ℝ) =
          ((n.descFactorial (∑ r : Fin k, a r) : ℝ) * ∏ r : Fin k, (p.weights r : ℝ) ^ a r) *
            mWeight p z := by
        intro z hz; have hz_sum : ∑ r : Fin k, z r = m := mem_weakCompFinset_iff.mp hz
        have hnat_r : (Nat.multinomial Finset.univ (fun r ↦ z r + a r) : ℝ) *
            ∏ r : Fin k, ((z r + a r).descFactorial (a r) : ℝ) =
            (n.descFactorial (∑ r : Fin k, a r) : ℝ) * (Nat.multinomial Finset.univ z : ℝ) := by
          exact_mod_cast Nat.eq_of_mul_eq_mul_right
            (Finset.prod_pos (s := Finset.univ) fun r _ ↦ Nat.factorial_pos (z r)) (by
              calc (Nat.multinomial Finset.univ (fun r ↦ z r + a r) *
                    ∏ r : Fin k, (z r + a r).descFactorial (a r)) * ∏ r : Fin k, (z r).factorial
                  = Nat.multinomial Finset.univ (fun r ↦ z r + a r) *
                      ∏ r : Fin k, ((z r + a r).descFactorial (a r) * (z r).factorial) := by
                    rw [mul_assoc, ← Finset.prod_mul_distrib]
                _ = (m + ∑ r : Fin k, a r).descFactorial (∑ r : Fin k, a r) * m.factorial := by
                    simp_rw [descFactorial_mul_factorial_add]
                    rw [mul_comm (Nat.multinomial _ _), Nat.multinomial_spec Finset.univ _,
                      Finset.sum_add_distrib, hz_sum]
                _ = (n.descFactorial (∑ r : Fin k, a r) * Nat.multinomial Finset.univ z) *
                      ∏ r : Fin k, (z r).factorial := by
                    rw [hm, add_comm (∑ r, a r) m, mul_assoc ((m + ∑ r, a r).descFactorial _),
                      mul_comm (Nat.multinomial _ _), Nat.multinomial_spec Finset.univ z, hz_sum])
        simp only [mWeight, TauCeti.Probability.multinomialWeightReal_def, pow_add,
          Finset.prod_mul_distrib]
        linear_combination ((∏ r : Fin k, (p.weights r : ℝ) ^ z r) *
          ∏ r : Fin k, (p.weights r : ℝ) ^ a r) * hnat_r
      rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, weakCompFinset_def]
      unfold mWeight
      rw [Subsingleton.elim (instDecidableEqFin k) (Classical.decEq (Fin k)),
        TauCeti.Probability.sum_multinomialWeightReal_eq_one m p, mul_one]
    · intro y hy hyS; simp only [Finset.mem_filter, hy, true_and, not_forall, not_le] at hyS
      rcases hyS with ⟨r, hr⟩; rw [Finset.prod_eq_zero (Finset.mem_univ r)
        (by simp [Nat.descFactorial_eq_zero_iff_lt.mpr hr]), mul_zero]
  · push Not at hle; rw [show (n.descFactorial (∑ r : Fin k, a r) : ℝ) = 0 by
      exact_mod_cast Nat.descFactorial_eq_zero_iff_lt.mpr hle, zero_mul]
    refine Finset.sum_eq_zero fun y hy ↦ ?_; have hy_sum := mem_weakCompFinset_iff.mp hy
    have hex : ∃ r : Fin k, y r < a r := by
      by_contra hall; push Not at hall
      have := Finset.sum_le_sum (s := Finset.univ) fun r _ ↦ hall r; omega
    rcases hex with ⟨r, hr⟩; rw [Finset.prod_eq_zero (Finset.mem_univ r)
      (by simp [Nat.descFactorial_eq_zero_iff_lt.mpr hr]), mul_zero]

private lemma sum_mWeight_mul_descFactorial_subset {k : ℕ} (n : ℕ)
    (p : Convexity.StdSimplex NNReal (Fin k)) (a : Fin k → ℕ) (s : Finset (Fin k))
    (hs : ∀ r : Fin k, r ∉ s → a r = 0) :
    ∑ y ∈ weakCompFinset k n, mWeight p y * ∏ r ∈ s, ((y r).descFactorial (a r) : ℝ) =
      (n.descFactorial (∑ r ∈ s, a r) : ℝ) * ∏ r ∈ s, (p.weights r : ℝ) ^ a r := by
  simp_rw [fun y : Fin k → ℕ ↦ Finset.prod_subset (Finset.subset_univ s) (fun r _ hr ↦ by
    simp [hs r hr] : ∀ r ∈ Finset.univ, r ∉ s → ((y r).descFactorial (a r) : ℝ) = 1)]
  rw [Finset.prod_subset (Finset.subset_univ s) fun r _ hr ↦ by simp [hs r hr],
    Finset.sum_subset (Finset.subset_univ s) fun r _ hr ↦ hs r hr]
  exact sum_mWeight_mul_descFactorial n p a

private lemma descFactorial_two_cast (m : ℕ) :
    (m.descFactorial 2 : ℝ) = (m : ℝ) * ((m : ℝ) - 1) := by
  rw [Nat.descFactorial_succ, Nat.descFactorial_one]
  cases m with | zero => simp | succ m => simp; ring

private lemma descFactorial_two_eq (n : ℕ) : (n.descFactorial 2 : ℝ) = 2 * (n.choose 2 : ℝ) := by
  rw [choose_two_cast, descFactorial_two_cast]; ring

private lemma descFactorial_three_eq (n : ℕ) : (n.descFactorial 3 : ℝ) = 6 * (n.choose 3 : ℝ) := by
  exact_mod_cast (show n.descFactorial 3 = 6 * n.choose 3 by
    rw [Nat.descFactorial_eq_factorial_mul_choose]; rfl)

private lemma descFactorial_four_eq (n : ℕ) : (n.descFactorial 4 : ℝ) = 24 * (n.choose 4 : ℝ) := by
  exact_mod_cast (show n.descFactorial 4 = 24 * n.choose 4 by
    rw [Nat.descFactorial_eq_factorial_mul_choose]; rfl)

private lemma exp_pair_desc {k : ℕ} (n : ℕ) (p : Convexity.StdSimplex NNReal (Fin k))
    {i j : Fin k} (hij : i ≠ j) (c₁ c₂ : ℕ) :
    ∑ y ∈ weakCompFinset k n, mWeight p y *
        (((y i).descFactorial c₁ : ℝ) * ((y j).descFactorial c₂ : ℝ)) =
      (n.descFactorial (c₁ + c₂) : ℝ) * ((p.weights i : ℝ) ^ c₁ * (p.weights j : ℝ) ^ c₂) := by
  let a : Fin k → ℕ := fun r ↦ if r = i then c₁ else if r = j then c₂ else 0
  have h := sum_mWeight_mul_descFactorial_subset n p a {i, j} fun r hr ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hr; simp [a, hr.1, hr.2]
  simp only [Finset.prod_pair hij, Finset.sum_pair hij, a, ↓reduceIte, hij.symm] at h; exact h

private lemma exp_pair_mul {k : ℕ} (n : ℕ) (p : Convexity.StdSimplex NNReal (Fin k))
    {i j : Fin k} (hij : i ≠ j) :
    ∑ y ∈ weakCompFinset k n, mWeight p y * ((y i : ℝ) * (y j : ℝ)) =
      2 * (n.choose 2 : ℝ) * ((p.weights i : ℝ) * (p.weights j : ℝ)) := by
  simpa only [Nat.reduceAdd, Nat.descFactorial_one, pow_one, descFactorial_two_eq]
    using exp_pair_desc n p hij 1 1

private lemma exp_pair_sq_mul {k : ℕ} (n : ℕ) (p : Convexity.StdSimplex NNReal (Fin k))
    {i j : Fin k} (hij : i ≠ j) :
    ∑ y ∈ weakCompFinset k n, mWeight p y * ((y i : ℝ) * ((y i : ℝ) - 1) * (y j : ℝ)) =
      6 * (n.choose 3 : ℝ) * ((p.weights i : ℝ) ^ 2 * (p.weights j : ℝ)) := by
  simpa only [Nat.reduceAdd, descFactorial_two_cast, Nat.descFactorial_one, pow_one,
    descFactorial_three_eq] using exp_pair_desc n p hij 2 1

private lemma exp_pair_sq_sq {k : ℕ} (n : ℕ) (p : Convexity.StdSimplex NNReal (Fin k))
    {i j : Fin k} (hij : i ≠ j) :
    ∑ y ∈ weakCompFinset k n, mWeight p y *
        ((y i : ℝ) * ((y i : ℝ) - 1) * ((y j : ℝ) * ((y j : ℝ) - 1))) =
      24 * (n.choose 4 : ℝ) * ((p.weights i : ℝ) ^ 2 * (p.weights j : ℝ) ^ 2) := by
  simpa only [Nat.reduceAdd, descFactorial_two_cast, descFactorial_four_eq]
    using exp_pair_desc n p hij 2 2

private lemma exp_triple_desc {k : ℕ} (n : ℕ) (p : Convexity.StdSimplex NNReal (Fin k))
    {u v w : Fin k} (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w) (c₁ c₂ c₃ : ℕ) :
    ∑ y ∈ weakCompFinset k n, mWeight p y *
        (((y u).descFactorial c₁ : ℝ) * ((y v).descFactorial c₂ : ℝ) *
          ((y w).descFactorial c₃ : ℝ)) =
      (n.descFactorial (c₁ + c₂ + c₃) : ℝ) *
        ((p.weights u : ℝ) ^ c₁ * (p.weights v : ℝ) ^ c₂ * (p.weights w : ℝ) ^ c₃) := by
  let a : Fin k → ℕ := fun r ↦ if r = u then c₁ else if r = v then c₂ else if r = w then c₃ else 0
  have hu : u ∉ ({v, w} : Finset (Fin k)) := by simp [huv, huw]
  have h := sum_mWeight_mul_descFactorial_subset n p a {u, v, w} fun r hr ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hr
    simp [a, hr.1, hr.2.1, hr.2.2]
  simp only [Finset.prod_insert hu, Finset.prod_pair hvw, Finset.sum_insert hu,
    Finset.sum_pair hvw, a, ↓reduceIte, huv.symm, huw.symm, hvw.symm] at h
  rw [← Nat.add_assoc] at h; convert h using 2 <;> ring

private lemma exp_triple_mul {k : ℕ} (n : ℕ) (p : Convexity.StdSimplex NNReal (Fin k))
    {u v w : Fin k} (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w) :
    ∑ y ∈ weakCompFinset k n, mWeight p y * ((y u : ℝ) * (y v : ℝ) * (y w : ℝ)) =
      6 * (n.choose 3 : ℝ) * ((p.weights u : ℝ) * (p.weights v : ℝ) * (p.weights w : ℝ)) := by
  simpa only [Nat.reduceAdd, Nat.descFactorial_one, pow_one, descFactorial_three_eq]
    using exp_triple_desc n p huv huw hvw 1 1 1

private lemma exp_triple_sq_mul {k : ℕ} (n : ℕ) (p : Convexity.StdSimplex NNReal (Fin k))
    {u v w : Fin k} (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w) :
    ∑ y ∈ weakCompFinset k n, mWeight p y *
        ((y u : ℝ) * ((y u : ℝ) - 1) * (y v : ℝ) * (y w : ℝ)) =
      24 * (n.choose 4 : ℝ) * ((p.weights u : ℝ) ^ 2 * (p.weights v : ℝ) * (p.weights w : ℝ)) := by
  simpa only [Nat.reduceAdd, descFactorial_two_cast, Nat.descFactorial_one, pow_one,
    descFactorial_four_eq] using exp_triple_desc n p huv huw hvw 2 1 1

private lemma exp_quad_mul {k : ℕ} (n : ℕ) (p : Convexity.StdSimplex NNReal (Fin k))
    {q : Fin k × Fin k × Fin k × Fin k} (hq : q ∈ orderedQuadruples k) :
    ∑ y ∈ weakCompFinset k n, mWeight p y *
        ((y q.1 : ℝ) * (y q.2.1 : ℝ) * (y q.2.2.1 : ℝ) * (y q.2.2.2 : ℝ)) =
      24 * (n.choose 4 : ℝ) * ((p.weights q.1 : ℝ) * (p.weights q.2.1 : ℝ) *
        (p.weights q.2.2.1 : ℝ) * (p.weights q.2.2.2 : ℝ)) := by
  obtain ⟨h12, h23, h34⟩ := mem_orderedQuadruples.mp hq
  have h13 := lt_trans h12 h23; have h14 := lt_trans h13 h34; have h24 := lt_trans h23 h34
  have h1 : q.1 ∉ ({q.2.1, q.2.2.1, q.2.2.2} : Finset (Fin k)) := by
    simp [ne_of_lt h12, ne_of_lt h13, ne_of_lt h14]
  have h2 : q.2.1 ∉ ({q.2.2.1, q.2.2.2} : Finset (Fin k)) := by simp [ne_of_lt h23, ne_of_lt h24]
  let a : Fin k → ℕ := fun r ↦ if r = q.1 ∨ r = q.2.1 ∨ r = q.2.2.1 ∨ r = q.2.2.2 then 1 else 0
  have h := sum_mWeight_mul_descFactorial_subset n p a {q.1, q.2.1, q.2.2.1, q.2.2.2}
    fun r hr ↦ by simp only [Finset.mem_insert, Finset.mem_singleton] at hr; simp [a, hr]
  simp only [Finset.prod_insert h1, Finset.prod_insert h2, Finset.prod_pair (ne_of_lt h34),
    Finset.sum_insert h1, Finset.sum_insert h2, Finset.sum_pair (ne_of_lt h34), a, true_or,
    or_true, ↓reduceIte, Nat.reduceAdd, Nat.descFactorial_one, pow_one, descFactorial_four_eq] at h
  convert h using 2 <;> ring

private lemma swap_sum_weighted {ι : Type*} {k : ℕ} (n : ℕ)
    (p : Convexity.StdSimplex NNReal (Fin k)) (s : Finset ι) (g : (Fin k → ℕ) → ι → ℝ) :
    (∑ y ∈ weakCompFinset k n, (Nat.multinomial Finset.univ y : ℝ) * (∑ x ∈ s, g y x) *
        ∏ r : Fin k, (p.weights r : ℝ) ^ y r) =
      ∑ x ∈ s, ∑ y ∈ weakCompFinset k n, mWeight p y * g y x := by
  simp only [mWeight, TauCeti.Probability.multinomialWeightReal_def, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun x _ ↦ by ring

private lemma scaled_sum_weighted {ι : Type*} {k : ℕ} (n : ℕ)
    (p : Convexity.StdSimplex NNReal (Fin k)) (s : Finset ι) (c : ℝ) (g : (Fin k → ℕ) → ι → ℝ)
    (h : ι → ℝ) (hg : ∀ x ∈ s, c * (∑ y ∈ weakCompFinset k n, mWeight p y * g y x) = h x) :
    (∑ y ∈ weakCompFinset k n, (Nat.multinomial Finset.univ y : ℝ) * (∑ x ∈ s, c * g y x) *
        ∏ r : Fin k, (p.weights r : ℝ) ^ y r) = ∑ x ∈ s, h x := by
  rw [swap_sum_weighted]; refine Finset.sum_congr rfl fun x hx ↦ ?_
  have hmul : (∑ y ∈ weakCompFinset k n, mWeight p y * (c * g y x)) =
      c * ∑ y ∈ weakCompFinset k n, mWeight p y * g y x := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hmul, hg x hx]

/-- First raw moment of the inversion count $I$ (Section 4.2, Theorem 4.1):
$E(I) = \binom{n}{2} \sum_{1 \le i < j \le k} p_i p_j$. -/
theorem expectedInv_eq (n : ℕ) {k : ℕ} (p : Convexity.StdSimplex NNReal (Fin k)) :
    expectedInv n p =
      (n.choose 2 : ℝ) * ∑ q ∈ orderedPairs k, (p.weights q.1 : ℝ) * (p.weights q.2 : ℝ) := by
  simp only [expectedInv, ← mul_assoc, ← Finset.sum_mul, sum_mul_invCount]
  have hmax : ∀ y : Fin k → ℕ, (1 / 2 : ℝ) * (Nat.multinomial Finset.univ y : ℝ) *
      (maxInversions y : ℝ) * (∏ r : Fin k, (p.weights r : ℝ) ^ y r) =
      (1 / 2 : ℝ) * ((Nat.multinomial Finset.univ y : ℝ) *
        (∑ q ∈ orderedPairs k, (y q.1 : ℝ) * (y q.2 : ℝ)) *
        ∏ r : Fin k, (p.weights r : ℝ) ^ y r) := fun y ↦ by
    simp only [maxInversions_def, Nat.cast_sum, Nat.cast_mul]; ring
  simp_rw [hmax, ← Finset.mul_sum, swap_sum_weighted]
  rw [Finset.sum_congr rfl fun _ hq ↦ exp_pair_mul n p (ne_of_lt (mem_orderedPairs.mp hq)),
    ← Finset.mul_sum]; ring

private lemma sum_orderedPairs_decomp {k : ℕ} (y : Fin k → ℕ) :
    (∑ x ∈ orderedPairs k, (1 / 2 : ℝ) * ((y x.1 : ℝ) * (y x.2 : ℝ))) +
      (∑ x ∈ orderedPairs k, (1 / 3 : ℝ) * ((y x.1 : ℝ) * ((y x.1 : ℝ) - 1) * (y x.2 : ℝ) +
        (y x.2 : ℝ) * ((y x.2 : ℝ) - 1) * (y x.1 : ℝ))) +
      (∑ x ∈ orderedPairs k, (1 / 4 : ℝ) *
        ((y x.1 : ℝ) * ((y x.1 : ℝ) - 1) * ((y x.2 : ℝ) * ((y x.2 : ℝ) - 1)))) =
    (1 / 12 : ℝ) * ∑ x ∈ orderedPairs k, (y x.1 : ℝ) * (y x.2 : ℝ) +
      (1 / 12 : ℝ) * ∑ x ∈ orderedPairs k, (y x.1 : ℝ) ^ 2 * (y x.2 : ℝ) +
      (1 / 12 : ℝ) * ∑ x ∈ orderedPairs k, (y x.1 : ℝ) * (y x.2 : ℝ) ^ 2 +
      (1 / 4 : ℝ) * ∑ x ∈ orderedPairs k, (y x.1 : ℝ) ^ 2 * (y x.2 : ℝ) ^ 2 := by
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma sum_orderedTriples_decomp {k : ℕ} (y : Fin k → ℕ) :
    (∑ x ∈ orderedTriples k, (5 / 3 : ℝ) * ((y x.1 : ℝ) * (y x.2.1 : ℝ) * (y x.2.2 : ℝ))) +
      (∑ x ∈ orderedTriples k, (1 / 2 : ℝ) *
        ((y x.1 : ℝ) * ((y x.1 : ℝ) - 1) * (y x.2.1 : ℝ) * (y x.2.2 : ℝ) +
          (y x.2.1 : ℝ) * ((y x.2.1 : ℝ) - 1) * (y x.1 : ℝ) * (y x.2.2 : ℝ) +
          (y x.2.2 : ℝ) * ((y x.2.2 : ℝ) - 1) * (y x.1 : ℝ) * (y x.2.1 : ℝ))) =
    (1 / 6 : ℝ) * ∑ x ∈ orderedTriples k, (y x.1 : ℝ) * (y x.2.1 : ℝ) * (y x.2.2 : ℝ) +
      (1 / 2 : ℝ) * ∑ x ∈ orderedTriples k, (y x.1 : ℝ) ^ 2 * (y x.2.1 : ℝ) * (y x.2.2 : ℝ) +
      (1 / 2 : ℝ) * ∑ x ∈ orderedTriples k, (y x.1 : ℝ) * (y x.2.1 : ℝ) ^ 2 * (y x.2.2 : ℝ) +
      (1 / 2 : ℝ) * ∑ x ∈ orderedTriples k, (y x.1 : ℝ) * (y x.2.1 : ℝ) * (y x.2.2 : ℝ) ^ 2 := by
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Second raw moment of the inversion count $I$ (Section 4.2, Theorem 4.1). -/
theorem expectedInvSq_eq (n : ℕ) {k : ℕ} (p : Convexity.StdSimplex NNReal (Fin k)) :
    expectedInvSq n p =
      (n.choose 2 : ℝ) * (∑ q ∈ orderedPairs k, (p.weights q.1 : ℝ) * (p.weights q.2 : ℝ)) +
        2 * (n.choose 3 : ℝ) * (∑ q ∈ orderedPairs k,
          ((p.weights q.1 : ℝ) ^ 2 * (p.weights q.2 : ℝ) +
            (p.weights q.1 : ℝ) * (p.weights q.2 : ℝ) ^ 2)) +
        6 * (n.choose 4 : ℝ) * (∑ q ∈ orderedPairs k,
          (p.weights q.1 : ℝ) ^ 2 * (p.weights q.2 : ℝ) ^ 2) +
        10 * (n.choose 3 : ℝ) * (∑ t ∈ orderedTriples k,
          (p.weights t.1 : ℝ) * (p.weights t.2.1 : ℝ) * (p.weights t.2.2 : ℝ)) +
        36 * (n.choose 4 : ℝ) * (∑ q ∈ orderedQuadruples k, (p.weights q.1 : ℝ) *
          (p.weights q.2.1 : ℝ) * (p.weights q.2.2.1 : ℝ) * (p.weights q.2.2.2 : ℝ)) +
        12 * (n.choose 4 : ℝ) * (∑ t ∈ orderedTriples k,
          ((p.weights t.1 : ℝ) ^ 2 * (p.weights t.2.1 : ℝ) * (p.weights t.2.2 : ℝ) +
            (p.weights t.1 : ℝ) * (p.weights t.2.1 : ℝ) ^ 2 * (p.weights t.2.2 : ℝ) +
            (p.weights t.1 : ℝ) * (p.weights t.2.1 : ℝ) * (p.weights t.2.2 : ℝ) ^ 2)) := by
  symm; simp only [Finset.mul_sum]
  rw [← scaled_sum_weighted n p (orderedPairs k) (1 / 2) (fun y q ↦ (y q.1 : ℝ) * (y q.2 : ℝ)) _
      (fun _ hq ↦ by rw [exp_pair_mul n p (ne_of_lt (mem_orderedPairs.mp hq))]; ring),
    ← scaled_sum_weighted n p (orderedPairs k) (1 / 3)
      (fun y q ↦ (y q.1 : ℝ) * ((y q.1 : ℝ) - 1) * (y q.2 : ℝ) +
        (y q.2 : ℝ) * ((y q.2 : ℝ) - 1) * (y q.1 : ℝ)) _
      (fun q hq ↦ by
        have hne := ne_of_lt (mem_orderedPairs.mp hq); simp only [mul_add, Finset.sum_add_distrib]
        rw [exp_pair_sq_mul n p hne, exp_pair_sq_mul n p hne.symm]; ring),
    ← scaled_sum_weighted n p (orderedPairs k) (1 / 4)
      (fun y q ↦ (y q.1 : ℝ) * ((y q.1 : ℝ) - 1) * ((y q.2 : ℝ) * ((y q.2 : ℝ) - 1))) _
      (fun _ hq ↦ by rw [exp_pair_sq_sq n p (ne_of_lt (mem_orderedPairs.mp hq))]; ring),
    ← scaled_sum_weighted n p (orderedTriples k) (5 / 3)
      (fun y t ↦ (y t.1 : ℝ) * (y t.2.1 : ℝ) * (y t.2.2 : ℝ)) _ (fun _ ht ↦ by
        obtain ⟨h12, h23⟩ := mem_orderedTriples.mp ht
        rw [exp_triple_mul n p (ne_of_lt h12) (ne_of_lt (lt_trans h12 h23)) (ne_of_lt h23)]; ring),
    ← scaled_sum_weighted n p (orderedQuadruples k) (3 / 2)
      (fun y q ↦ (y q.1 : ℝ) * (y q.2.1 : ℝ) * (y q.2.2.1 : ℝ) * (y q.2.2.2 : ℝ)) _
      (fun _ hq ↦ by rw [exp_quad_mul n p hq]; ring),
    ← scaled_sum_weighted n p (orderedTriples k) (1 / 2)
      (fun y t ↦ (y t.1 : ℝ) * ((y t.1 : ℝ) - 1) * (y t.2.1 : ℝ) * (y t.2.2 : ℝ) +
        (y t.2.1 : ℝ) * ((y t.2.1 : ℝ) - 1) * (y t.1 : ℝ) * (y t.2.2 : ℝ) +
        (y t.2.2 : ℝ) * ((y t.2.2 : ℝ) - 1) * (y t.1 : ℝ) * (y t.2.1 : ℝ)) _
      (fun t ht ↦ by
        obtain ⟨h12, h23⟩ := mem_orderedTriples.mp ht; have h13 := lt_trans h12 h23
        simp only [mul_add, Finset.sum_add_distrib]
        rw [exp_triple_sq_mul n p (ne_of_lt h12) (ne_of_lt h13) (ne_of_lt h23),
          exp_triple_sq_mul n p (ne_of_gt h12) (ne_of_lt h23) (ne_of_lt h13),
          exp_triple_sq_mul n p (ne_of_gt h13) (ne_of_gt h23) (ne_of_lt h12)]; ring)]
  simp only [expectedInvSq, ← mul_assoc, ← Finset.sum_mul, sum_sq_mul_invCount,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  have hp := sum_orderedPairs_decomp y; have ht := sum_orderedTriples_decomp y
  simp only [mul_assoc, ← Finset.mul_sum] at hp ht ⊢
  linear_combination ((Nat.multinomial Finset.univ y : ℝ) * ∏ r : Fin k, (p.weights r : ℝ) ^ y r) *
    (hp + ht)

private lemma six_choose_four_sub_choose_two_sq (n : ℕ) :
    6 * (n.choose 4 : ℝ) - (n.choose 2 : ℝ) ^ 2 = -(n.choose 2 : ℝ) * (2 * (n : ℝ) - 3) := by
  rw [choose_four_cast, choose_two_cast]; ring

/-- Variance of the inversion count $I$ (Section 4.2, Theorem 4.1). -/
theorem varianceInv_eq (n : ℕ) {k : ℕ} (p : Convexity.StdSimplex NNReal (Fin k)) :
    varianceInv n p =
      (n.choose 2 : ℝ) * (∑ q ∈ orderedPairs k, (p.weights q.1 : ℝ) * (p.weights q.2 : ℝ)) +
        2 * (n.choose 3 : ℝ) * (∑ q ∈ orderedPairs k,
          ((p.weights q.1 : ℝ) ^ 2 * (p.weights q.2 : ℝ) +
            (p.weights q.1 : ℝ) * (p.weights q.2 : ℝ) ^ 2)) -
        (n.choose 2 : ℝ) * (2 * (n : ℝ) - 3) * (∑ q ∈ orderedPairs k,
          (p.weights q.1 : ℝ) ^ 2 * (p.weights q.2 : ℝ) ^ 2) +
        10 * (n.choose 3 : ℝ) * (∑ t ∈ orderedTriples k,
          (p.weights t.1 : ℝ) * (p.weights t.2.1 : ℝ) * (p.weights t.2.2 : ℝ)) -
        6 * (n.choose 2 : ℝ) * (2 * (n : ℝ) - 3) * (∑ q ∈ orderedQuadruples k, (p.weights q.1 : ℝ) *
          (p.weights q.2.1 : ℝ) * (p.weights q.2.2.1 : ℝ) * (p.weights q.2.2.2 : ℝ)) -
        2 * (n.choose 2 : ℝ) * (2 * (n : ℝ) - 3) * (∑ t ∈ orderedTriples k,
          ((p.weights t.1 : ℝ) ^ 2 * (p.weights t.2.1 : ℝ) * (p.weights t.2.2 : ℝ) +
            (p.weights t.1 : ℝ) * (p.weights t.2.1 : ℝ) ^ 2 * (p.weights t.2.2 : ℝ) +
            (p.weights t.1 : ℝ) * (p.weights t.2.1 : ℝ) * (p.weights t.2.2 : ℝ) ^ 2)) := by
  rw [varianceInv, expectedInvSq_eq, expectedInv_eq, mul_pow,
    pairProdSum_sq fun r ↦ (p.weights r : ℝ)]
  have hrel := six_choose_four_sub_choose_two_sq n
  linear_combination (∑ q ∈ orderedPairs k, (p.weights q.1 : ℝ) ^ 2 * (p.weights q.2 : ℝ) ^ 2) *
    hrel + (6 * ∑ q ∈ orderedQuadruples k, (p.weights q.1 : ℝ) * (p.weights q.2.1 : ℝ) *
      (p.weights q.2.2.1 : ℝ) * (p.weights q.2.2.2 : ℝ)) * hrel + (2 * ∑ t ∈ orderedTriples k,
      ((p.weights t.1 : ℝ) ^ 2 * (p.weights t.2.1 : ℝ) * (p.weights t.2.2 : ℝ) +
        (p.weights t.1 : ℝ) * (p.weights t.2.1 : ℝ) ^ 2 * (p.weights t.2.2 : ℝ) +
        (p.weights t.1 : ℝ) * (p.weights t.2.1 : ℝ) * (p.weights t.2.2 : ℝ) ^ 2)) * hrel

/-- Expected value of $I$ under uniform cell probabilities $p_1 = \cdots = p_k = 1/k$
(Section 4.1, Eq. `\eqref{meaneq}`): $E(I) = \frac{n(n - 1)(k - 1)}{4k}$. -/
theorem uniform_expectedInv_eq (n : ℕ) {k : ℕ} (hk : 1 ≤ k)
    (p : Convexity.StdSimplex NNReal (Fin k)) (hp : ∀ r : Fin k, (p.weights r : ℝ) = 1 / (k : ℝ)) :
    expectedInv n p = (n : ℝ) * ((n : ℝ) - 1) * ((k : ℝ) - 1) / (4 * (k : ℝ)) := by
  rw [expectedInv_eq]; simp only [hp, Finset.sum_const, card_orderedPairs, nsmul_eq_mul,
    choose_two_cast]; have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp [hk_ne]; ring

/-- Variance of $I$ under uniform cell probabilities $p_1 = \cdots = p_k = 1/k$
(Section 4.1, Eq. `\eqref{vareq}`): $V(I) = \frac{(k - 1)(k + 1)(n - 1)n(2n + 5)}{72k^2}$. -/
theorem uniform_varianceInv_eq (n : ℕ) {k : ℕ} (hk : 1 ≤ k)
    (p : Convexity.StdSimplex NNReal (Fin k)) (hp : ∀ r : Fin k, (p.weights r : ℝ) = 1 / (k : ℝ)) :
    varianceInv n p = ((k : ℝ) - 1) * ((k : ℝ) + 1) * ((n : ℝ) - 1) * (n : ℝ) *
      (2 * (n : ℝ) + 5) / (72 * (k : ℝ) ^ 2) := by
  rw [varianceInv_eq]; simp only [hp, Finset.sum_const, card_orderedPairs, card_orderedTriples,
    card_orderedQuadruples, nsmul_eq_mul, choose_two_cast, choose_three_cast, choose_four_cast]
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega); field_simp [hk_ne]; ring

end MomentsTheorem41

section ConditionalExpectations

/-- The conditional expectation $E(I \mid \mathbf{Y} = y)$ of the inversion count given a fixed
composition $y$ (Section 5, Eq. `\eqref{633}`). -/
noncomputable def condExpectedInv {k : ℕ} (y : Fin k → ℕ) : ℝ :=
  (Nat.multinomial Finset.univ y : ℝ)⁻¹ *
    ∑ i ∈ Finset.range (maxInversions y + 1), (i : ℝ) * (invCount y i : ℝ)

/-- Conditional expectation formula (Section 5, Eq. `\eqref{633}`):
$E(I \mid \mathbf{Y} = y) = \frac{1}{2} \sum_{1 \le i < j \le k} y_i y_j$. -/
theorem condExpectedInv_eq {k : ℕ} (y : Fin k → ℕ) :
    condExpectedInv y = (1 / 2 : ℝ) * (maxInversions y : ℝ) := by
  rw [condExpectedInv, sum_mul_invCount]
  have hm_ne : (Nat.multinomial Finset.univ y : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.multinomial_pos Finset.univ y))
  field_simp [hm_ne]

/-- Conditional expectation of the homogeneity index $H = 1 - \frac{2}{M(y)} I$ given
$\mathbf{Y} = y$ vanishes whenever $M(y) = \sum_{1 \le i < j \le k} y_i y_j > 0$
(Section 6). -/
theorem condExpectedHomogeneity_eq_zero {k : ℕ} (y : Fin k → ℕ) (hy : 0 < maxInversions y) :
    (Nat.multinomial Finset.univ y : ℝ)⁻¹ *
      ∑ i ∈ Finset.range (maxInversions y + 1),
        (1 - 2 / (maxInversions y : ℝ) * (i : ℝ)) * (invCount y i : ℝ) = 0 := by
  have hsum0 : (∑ i ∈ Finset.range (maxInversions y + 1), (invCount y i : ℝ)) =
      (Nat.multinomial Finset.univ y : ℝ) := by exact_mod_cast sum_invCount y
  simp_rw [sub_mul, one_mul]; rw [Finset.sum_sub_distrib, hsum0]
  have h1 : (∑ x ∈ Finset.range (maxInversions y + 1),
      2 / (maxInversions y : ℝ) * (x : ℝ) * (invCount y x : ℝ)) =
      2 / (maxInversions y : ℝ) *
        ∑ x ∈ Finset.range (maxInversions y + 1), (x : ℝ) * (invCount y x : ℝ) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [h1, sum_mul_invCount]
  have hmax_ne : (maxInversions y : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hy)
  field_simp [hmax_ne]; ring

end ConditionalExpectations

section PMFExpectationBridges

private lemma refinedMultinomialPMF_toReal_of_mem {n k : ℕ}
    (p : Convexity.StdSimplex NNReal (Fin k)) {y : Fin k → ℕ}
    (hy : y ∈ weakCompFinset k n) (i : ℕ) :
    (refinedMultinomialPMF n p (y, i)).toReal =
      (invCount y i : ℝ) * ∏ r : Fin k, (p.weights r : ℝ) ^ y r := by
  have hy' : ∑ r : Fin k, y r = n := mem_weakCompFinset_iff.mp hy
  simp [refinedMultinomialPMF_apply, hy', ENNReal.toReal_prod, ENNReal.toReal_pow]

private lemma tsum_refinedMultinomialPMF_fun_eq (n : ℕ) {k : ℕ}
    (p : Convexity.StdSimplex NNReal (Fin k)) (f : ℕ → ℝ) :
    (∑' x : (Fin k → ℕ) × ℕ, f x.2 * (refinedMultinomialPMF n p x).toReal) =
      ∑ y ∈ weakCompFinset k n, ∑ i ∈ Finset.range (maxInversions y + 1),
        f i * ((invCount y i : ℝ) * ∏ r : Fin k, (p.weights r : ℝ) ^ y r) := by
  let S : Finset ((Fin k → ℕ) × ℕ) := (weakCompFinset k n) ×ˢ Finset.range (n ^ 2 + 1)
  rw [tsum_eq_sum (s := S) fun x hx ↦ ?_, Finset.sum_product]
  · refine Finset.sum_congr rfl fun y hy ↦ ?_
    have hy' := mem_weakCompFinset_iff.mp hy
    have hle : maxInversions y + 1 ≤ n ^ 2 + 1 := by
      have h1 := two_mul_maxInversions_add_sum_sq y; rw [hy'] at h1; omega
    have hsub : (∑ i ∈ Finset.range (n ^ 2 + 1),
          f i * (refinedMultinomialPMF n p (y, i)).toReal) =
        ∑ i ∈ Finset.range (maxInversions y + 1),
          f i * (refinedMultinomialPMF n p (y, i)).toReal := by
      refine (Finset.sum_subset (Finset.range_mono hle) fun i _ hi' ↦ ?_).symm
      have hlt : maxInversions y < i := Nat.lt_of_succ_le (not_lt.mp (Finset.mem_range.not.mp hi'))
      simp [refinedMultinomialPMF_eq_zero_of_maxInversions_lt n p y hlt]
    rw [hsub]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [refinedMultinomialPMF_toReal_of_mem p hy i]
  · simp only [S, Finset.mem_product, Finset.mem_range, not_and_or, not_lt] at hx
    rcases hx with hy | hi
    · have hy' : ∑ r : Fin k, x.1 r ≠ n := fun h ↦ hy (mem_weakCompFinset_iff.mpr h)
      simp [refinedMultinomialPMF_apply, hy']
    · by_cases hy' : ∑ r : Fin k, x.1 r = n
      · have hmax : maxInversions x.1 < x.2 := by
          have h1 := two_mul_maxInversions_add_sum_sq x.1; rw [hy'] at h1; omega
        simp [refinedMultinomialPMF_eq_zero_of_maxInversions_lt n p x.1 hmax]
      · simp [refinedMultinomialPMF_apply, hy']

/-- The series $\sum'_{x} x_2\, P_{\mathrm{refined}}(n, p)(x)$ equals `expectedInv n p`. -/
theorem tsum_refinedMultinomialPMF_eq_expectedInv (n : ℕ) {k : ℕ}
    (p : Convexity.StdSimplex NNReal (Fin k)) :
    (∑' x : (Fin k → ℕ) × ℕ, (x.2 : ℝ) * (refinedMultinomialPMF n p x).toReal) =
      expectedInv n p :=
  tsum_refinedMultinomialPMF_fun_eq n p (fun i ↦ (i : ℝ))

/-- The series $\sum'_{i} i\, P(I = i)$ under `invMarginalPMF n p` equals `expectedInv n p`. -/
theorem tsum_invMarginalPMF_eq_expectedInv (n : ℕ) {k : ℕ}
    (p : Convexity.StdSimplex NNReal (Fin k)) :
    (∑' i : ℕ, (i : ℝ) * (invMarginalPMF n p i).toReal) = expectedInv n p := by
  rw [tsum_eq_sum (s := Finset.range (n ^ 2 + 1)) fun i hi ↦ ?_]
  · have h_expand : (∑ i ∈ Finset.range (n ^ 2 + 1), (i : ℝ) * (invMarginalPMF n p i).toReal) =
        ∑ i ∈ Finset.range (n ^ 2 + 1), ∑ y ∈ weakCompFinset k n,
          (i : ℝ) * ((invCount y i : ℝ) * ∏ r : Fin k, (p.weights r : ℝ) ^ y r) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [invMarginalPMF_apply, ENNReal.toReal_sum fun y' _ ↦ ENNReal.mul_ne_top
        (ENNReal.natCast_ne_top _) (ENNReal.prod_ne_top fun r _ ↦ ENNReal.pow_ne_top
          ENNReal.coe_ne_top), Finset.mul_sum]
      refine Finset.sum_congr rfl fun y' _ ↦ ?_
      simp [ENNReal.toReal_prod, ENNReal.toReal_pow]
    rw [h_expand, Finset.sum_comm, expectedInv]
    refine Finset.sum_congr rfl fun y hy ↦ ?_
    have hy' := mem_weakCompFinset_iff.mp hy
    have hle : maxInversions y + 1 ≤ n ^ 2 + 1 := by
      have h1 := two_mul_maxInversions_add_sum_sq y; rw [hy'] at h1; omega
    refine (Finset.sum_subset (Finset.range_mono hle) fun i _ hi' ↦ ?_).symm
    have hlt : maxInversions y < i := Nat.lt_of_succ_le (not_lt.mp (Finset.mem_range.not.mp hi'))
    simp [invCount_eq_zero_of_maxInversions_lt y hlt]
  · have hlt : n ^ 2 < i := Nat.lt_of_succ_le (not_lt.mp (Finset.mem_range.not.mp hi))
    have hzero : invMarginalPMF n p i = 0 := by
      rw [invMarginalPMF_apply]
      refine Finset.sum_eq_zero fun y hy ↦ ?_
      have hy' := mem_weakCompFinset_iff.mp hy
      have hmax : maxInversions y < i := by
        have h1 := two_mul_maxInversions_add_sum_sq y; rw [hy'] at h1; omega
      simp [invCount_eq_zero_of_maxInversions_lt y hmax]
    simp [hzero]

/-- The series $\sum'_{x} x_2^2\, P_{\mathrm{refined}}(n, p)(x)$ equals `expectedInvSq n p`. -/
theorem tsum_refinedMultinomialPMF_sq_eq_expectedInvSq (n : ℕ) {k : ℕ}
    (p : Convexity.StdSimplex NNReal (Fin k)) :
    (∑' x : (Fin k → ℕ) × ℕ, (x.2 : ℝ) ^ 2 * (refinedMultinomialPMF n p x).toReal) =
      expectedInvSq n p :=
  tsum_refinedMultinomialPMF_fun_eq n p (fun i ↦ (i : ℝ) ^ 2)

/-- `condInvExpectation` and `condExpectedInv` agree identically. -/
theorem condInvExpectation_eq_condExpectedInv {k : ℕ} (y : Fin k → ℕ) :
    condInvExpectation y = condExpectedInv y := by
  rw [condInvExpectation_eq, condExpectedInv_eq]

end PMFExpectationBridges

end Papers.arxiv_2409_05788
