module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Turaev, "Principal ideals in a
   plactic monoid always intersect", arXiv:2410.11047, https://arxiv.org/abs/2410.11047.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_11047.ColumnProducts


/-!
# Left Equalizers for Equal-Content Elements in Finite-Rank Plactic Monoids

This module formalizes Section 3 of Daniel Turaev, *"Principal ideals in a plactic monoid always
intersect"* (`arXiv:2410.11047`):

1. Necessity of equal content for solving the left-equalizer equation `X * u = X * v`
   (`content_eq_of_mul_left_eq`).
2. Closed-form right multiplication of an ordered column product `colProd n x` by any element
   `u : FreeMonoid.Plactic (Fin n)` satisfying `FreeMonoid.Plactic.content u i ≤ x ⟨i.val + 1, hi⟩`
   for all `i.val + 1 < n` (`colProd_mul_of_le`).
3. Section 3, Proposition 3.1 `\label{prop:lefteqnisgood}` (`exists_mul_left_eq_of_content_eq`)
   and its full characterization (`mul_left_eq_iff_exists_of_content_eq`): for any
   `u, v : FreeMonoid.Plactic (Fin n)`, there exists `X : FreeMonoid.Plactic (Fin n)` with
   `X * u = X * v` if and only if `FreeMonoid.Plactic.content u = FreeMonoid.Plactic.content v`.

## Main declarations

* `Papers.arxiv_2410_11047.content_eq_of_mul_left_eq`: equal content is necessary for
  `X * u = X * v`.
* `Papers.arxiv_2410_11047.colProd_mul_of_le`: closed-form exponent update formula for
  `colProd n x * u` (Section 3, line 233).
* `Papers.arxiv_2410_11047.exists_mul_left_eq_of_content_eq`: Section 3, Proposition 3.1
  `\label{prop:lefteqnisgood}`.
* `Papers.arxiv_2410_11047.mul_left_eq_iff_exists_of_content_eq`: full equivalence between
  `(∃ X, X * u = X * v)` and `FreeMonoid.Plactic.content u = FreeMonoid.Plactic.content v`.

## Source correspondence

* `main.tex`:
  * Section 3, lines 205--211 (Equation `\eqref{lefteqn}` and content necessity):
    `content_eq_of_mul_left_eq`.
  * Section 3, lines 213--215 (Proposition 3.1 `\label{prop:lefteqnisgood}`):
    `exists_mul_left_eq_of_content_eq`, `mul_left_eq_iff_exists_of_content_eq`.
  * Section 3, lines 232--237 (closed-form exponent formula for $X u$ and choice of $X$):
    `colProd_mul_of_le`, `exists_mul_left_eq_of_content_eq`.

## Formalization Notes

None.
-/

public section

open TauCeti FreeMonoid

namespace Papers.arxiv_2410_11047

section Necessity

/-- In `Plactic α`, if `X * u = X * v` for some `X`, then `u` and `v` have the same content. -/
theorem content_eq_of_mul_left_eq {α : Type*} [LinearOrder α] {X u v : Plactic α}
    (h : X * u = X * v) : Plactic.content u = Plactic.content v := by
  have hc := congrArg Plactic.content h
  rw [Plactic.content_mul, Plactic.content_mul] at hc
  exact add_left_cancel hc

end Necessity

section ClosedFormMultiplication

/-- If `u : Plactic (Fin n)` satisfies `Plactic.content u i ≤ x ⟨i.val + 1, hi⟩` for every `i`
with `i.val + 1 < n`, then `colProd n x * u` is again a column product `colProd n x'` where
`x' j = x j + c_j(u) - c_{j-1}(u)` (with `c_{-1}(u) = 0`). -/
theorem colProd_mul_of_le {n : ℕ} (x : Fin n → ℕ) (u : Plactic (Fin n))
    (hu : ∀ (i : Fin n) (hi : i.val + 1 < n), Plactic.content u i ≤ x ⟨i.val + 1, hi⟩) :
    colProd n x * u = colProd n (fun j : Fin n =>
      x j + Plactic.content u j -
        (if hj : 0 < j.val then Plactic.content u ⟨j.val - 1, by omega⟩ else 0)) := by
  induction u generalizing x with
  | h w =>
    rcases w with ⟨l⟩
    induction l generalizing x with
    | nil =>
      have hone : Plactic.mk (FreeMonoid.ofList ([] : List (Fin n))) = 1 := map_one Plactic.mk
      rw [hone, mul_one]
      congr 1
      funext j
      simp
    | cons a l ih =>
      have halt := a.isLt
      have hcons : Plactic.mk (FreeMonoid.ofList (a :: l)) =
          Plactic.of a * Plactic.mk (FreeMonoid.ofList l) := by
        rw [← Plactic.mk_of, ← map_mul Plactic.mk]
        rfl
      rw [hcons, ← mul_assoc]
      have ha_le : ∀ (i : Fin n) (hi : i.val + 1 < n),
          (if i = a then 1 else 0) ≤ x ⟨i.val + 1, hi⟩ := by
        intro i hi
        have hci := hu i hi
        rw [hcons, Plactic.content_mul, Finsupp.add_apply, Plactic.content_of,
          Finsupp.single_apply] at hci
        split_ifs at hci ⊢ with heq <;> omega
      by_cases ha_last : a.val + 1 < n
      · have hxa : 1 ≤ x ⟨a.val + 1, ha_last⟩ := by
          simpa using ha_le a ha_last
        set x₁ := Function.update (Function.update x a (x a + 1)) ⟨a.val + 1, ha_last⟩
          (x ⟨a.val + 1, ha_last⟩ - 1)
        rw [colProd_mul_of_lt x ha_last hxa]
        have hu_tail : ∀ (i : Fin n) (hi : i.val + 1 < n),
            Plactic.content (Plactic.mk (FreeMonoid.ofList l)) i ≤ x₁ ⟨i.val + 1, hi⟩ := by
          intro i hi
          have hci := hu i hi
          rw [hcons, Plactic.content_mul, Finsupp.add_apply, Plactic.content_of,
            Finsupp.single_apply] at hci
          by_cases hia : i = a
          · subst hia
            have hsame : x₁ ⟨i.val + 1, hi⟩ = x ⟨i.val + 1, ha_last⟩ - 1 := by
              simp [x₁]
            rw [ite_eq_left rfl] at hci
            omega
          · have hne1 : (⟨i.val + 1, hi⟩ : Fin n) ≠ ⟨a.val + 1, ha_last⟩ := by
              intro h; apply hia; ext; have hv := congrArg Fin.val h; dsimp at hv; omega
            by_cases hia1 : (⟨i.val + 1, hi⟩ : Fin n) = a
            · have hval : x₁ ⟨i.val + 1, hi⟩ = x ⟨i.val + 1, hi⟩ + 1 := by
                rw [hia1]
                have hne_a : a ≠ ⟨a.val + 1, ha_last⟩ := by
                  intro h; have hv := congrArg Fin.val h; dsimp at hv; omega
                simp [x₁, Function.update_of_ne hne_a]
              rw [ite_eq_right (Ne.symm hia)] at hci
              omega
            · have hval : x₁ ⟨i.val + 1, hi⟩ = x ⟨i.val + 1, hi⟩ := by
                simp [x₁, Function.update_of_ne hne1, Function.update_of_ne hia1]
              rw [ite_eq_right (Ne.symm hia)] at hci
              omega
        rw [ih x₁ hu_tail]
        congr 1
        funext j
        have hjlt := j.isLt
        rw [Plactic.content_mul, Finsupp.add_apply, Plactic.content_of, Finsupp.single_apply]
        by_cases hj : 0 < j.val
        · rw [dite_eq_left hj, dite_eq_left hj, Finsupp.add_apply, Finsupp.single_apply]
          have hj1 : j.val - 1 + 1 < n := by omega
          have hci := hu ⟨j.val - 1, by omega⟩ hj1
          rw [hcons, Plactic.content_mul, Finsupp.add_apply, Plactic.content_of,
            Finsupp.single_apply] at hci
          by_cases hja : j = a
          · subst hja
            have hne1 : j ≠ ⟨j.val + 1, ha_last⟩ := by
              intro h; have hv := congrArg Fin.val h; dsimp at hv; omega
            have hne2 : (⟨j.val - 1, by omega⟩ : Fin n) ≠ j := by
              intro h; have hv := congrArg Fin.val h; dsimp at hv; omega
            rw [ite_eq_left rfl, ite_eq_right hne2.symm]
            have hx1 : x₁ j = x j + 1 := by
              simp [x₁, Function.update_of_ne hne1]
            omega
          · by_cases hja1 : (⟨j.val - 1, by omega⟩ : Fin n) = a
            · have hja_eq : j = ⟨a.val + 1, ha_last⟩ := by
                ext; have hv := congrArg Fin.val hja1; dsimp at hv ⊢; omega
              rw [ite_eq_right (Ne.symm hja), ite_eq_left hja1.symm]
              rw [ite_eq_left hja1.symm] at hci
              have hidx_eq : (⟨(⟨j.val - 1, by omega⟩ : Fin n).val + 1, hj1⟩ : Fin n) = j := by
                ext; dsimp; omega
              rw [hidx_eq] at hci
              have hx1 : x₁ j = x j - 1 := by
                rw [hja_eq]
                simp [x₁]
              omega
            · have hne1 : j ≠ ⟨a.val + 1, ha_last⟩ := by
                intro h; apply hja1; ext; have hv := congrArg Fin.val h; dsimp at hv ⊢; omega
              rw [ite_eq_right (Ne.symm hja), ite_eq_right (Ne.symm hja1)]
              have hx1 : x₁ j = x j := by
                simp [x₁, Function.update_of_ne hne1, Function.update_of_ne hja]
              rw [hx1]
              simp only [Nat.zero_add]
        · rw [dite_eq_right hj, dite_eq_right hj]
          by_cases hja : j = a
          · subst hja
            have hne1 : j ≠ ⟨j.val + 1, ha_last⟩ := by
              intro h; have hv := congrArg Fin.val h; dsimp at hv ⊢; omega
            rw [ite_eq_left rfl]
            have hx1 : x₁ j = x j + 1 := by
              simp [x₁, Function.update_of_ne hne1]
            omega
          · have hne1 : j ≠ ⟨a.val + 1, ha_last⟩ := by
              intro h; have hv := congrArg Fin.val h; dsimp at hv ⊢; omega
            rw [ite_eq_right (Ne.symm hja)]
            have hx1 : x₁ j = x j := by
              simp [x₁, Function.update_of_ne hne1, Function.update_of_ne hja]
            rw [hx1]
            simp only [Nat.zero_add]
      · have ha_eq : a.val + 1 = n := by omega
        set x₁ := Function.update x a (x a + 1)
        rw [colProd_mul_of_last x ha_eq]
        have hu_tail : ∀ (i : Fin n) (hi : i.val + 1 < n),
            Plactic.content (Plactic.mk (FreeMonoid.ofList l)) i ≤ x₁ ⟨i.val + 1, hi⟩ := by
          intro i hi
          have hilt := i.isLt
          have hci := hu i hi
          rw [hcons, Plactic.content_mul, Finsupp.add_apply, Plactic.content_of,
            Finsupp.single_apply] at hci
          have hia : i ≠ a := by
            intro h; have hv := congrArg Fin.val h; omega
          rw [ite_eq_right (Ne.symm hia)] at hci
          by_cases hia1 : (⟨i.val + 1, hi⟩ : Fin n) = a
          · rw [hia1]
            simp only [x₁, Function.update_self]
            rw [← hia1]
            omega
          · simp [x₁, Function.update_of_ne hia1]
            omega
        rw [ih x₁ hu_tail]
        congr 1
        funext j
        have hjlt := j.isLt
        rw [Plactic.content_mul, Finsupp.add_apply, Plactic.content_of, Finsupp.single_apply]
        by_cases hj : 0 < j.val
        · rw [dite_eq_left hj, dite_eq_left hj, Finsupp.add_apply, Finsupp.single_apply]
          have hne2 : (⟨j.val - 1, by omega⟩ : Fin n) ≠ a := by
            intro h; have hv := congrArg Fin.val h; dsimp at hv; omega
          by_cases hja : j = a
          · subst hja
            rw [ite_eq_left rfl, ite_eq_right (Ne.symm hne2)]
            have hx1 : x₁ j = x j + 1 := Function.update_self j (x j + 1) x
            omega
          · rw [ite_eq_right (Ne.symm hja), ite_eq_right (Ne.symm hne2)]
            have hx1 : x₁ j = x j := Function.update_of_ne hja (x a + 1) x
            rw [hx1]
            simp only [Nat.zero_add]
        · rw [dite_eq_right hj, dite_eq_right hj]
          by_cases hja : j = a
          · subst hja
            rw [ite_eq_left rfl]
            have hx1 : x₁ j = x j + 1 := Function.update_self j (x j + 1) x
            omega
          · rw [ite_eq_right (Ne.symm hja)]
            have hx1 : x₁ j = x j := Function.update_of_ne hja (x a + 1) x
            rw [hx1]
            simp only [Nat.zero_add]

end ClosedFormMultiplication

section MainProposition

/-- For any `n : ℕ` and any `u, v : Plactic (Fin n)` with equal content
(`Plactic.content u = Plactic.content v`), there exists `X : Plactic (Fin n)` such that
`X * u = X * v`. -/
theorem exists_mul_left_eq_of_content_eq {n : ℕ} {u v : Plactic (Fin n)}
    (h : Plactic.content u = Plactic.content v) :
    ∃ X : Plactic (Fin n), X * u = X * v := by
  let x : Fin n → ℕ := fun j =>
    if hj : 0 < j.val then Plactic.content u ⟨j.val - 1, by omega⟩ else 0
  refine ⟨colProd n x, ?_⟩
  have hu : ∀ (i : Fin n) (hi : i.val + 1 < n), Plactic.content u i ≤ x ⟨i.val + 1, hi⟩ := by
    intro i hi
    simp only [x, dite_eq_left (by omega : 0 < i.val + 1)]
    have hidx : (⟨i.val + 1 - 1, by omega⟩ : Fin n) = i := Fin.ext (Nat.add_sub_cancel i.val 1)
    rw [hidx]
  have hv : ∀ (i : Fin n) (hi : i.val + 1 < n), Plactic.content v i ≤ x ⟨i.val + 1, hi⟩ := by
    intro i hi
    rw [← h]
    exact hu i hi
  rw [colProd_mul_of_le x u hu, colProd_mul_of_le x v hv, h]

/-- In `Plactic (Fin n)`, there exists `X` with `X * u = X * v` if and only if `u` and `v` have
equal content. -/
theorem mul_left_eq_iff_exists_of_content_eq {n : ℕ} (u v : Plactic (Fin n)) :
    (∃ X : Plactic (Fin n), X * u = X * v) ↔ Plactic.content u = Plactic.content v :=
  ⟨fun ⟨_, hEq⟩ => content_eq_of_mul_left_eq hEq, exists_mul_left_eq_of_content_eq⟩

end MainProposition

end Papers.arxiv_2410_11047
