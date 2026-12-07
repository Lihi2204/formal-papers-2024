module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shikhamoni Nath, Arpan Chandra Mazumder,
   Dhiren Kumar Basnet, "Primitive normal pairs with prescribed traces over finite fields",
   arXiv:2405.19068 (v4), https://arxiv.org/abs/2405.19068. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2405_19068.PrimeSieve

import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 5 Sieve Estimates and Refutations of the Main Theorem

This module formalizes the remaining Section 5 sieve lemmas and the main-theorem analysis of
*Primitive normal pairs with prescribed traces over finite fields* (`arXiv:2405.19068v4`), under
standard Lean axioms:

1. **Refutations of the $\delta = M' / e$ bound**: `not_lemma_delbound` (at $q = 5, m' = 6$) and
   `not_lemma_delbound_ord_gt_two` (at $q = 5, m' = 9$, showing the bound remains false even under
   the additional order hypotheses $e > 2$ and $m' \nmid q^2 - 1$), paired with
   `lemma_delbound_hypotheses_nonvacuous`.
2. **Sharma–Rani–Tiwari prime-sieve bound**: `sharmaRaniTiwari_lemma53` and
   `sharmaRaniTiwari_lemma53_literal_l`, proving $\Lambda \le 2m'$ for both the intended and
   literal definitions of $l$.
3. **Refutations of $(5^k, m) \in \mathcal{A}_5^4$ and the main theorem**: `not_lemma_kg3`,
   `not_mainTheorem_degSum_four`, and `not_mainTheorem`, paired with joint non-vacuity witnesses
   `lemma_kg3_hypotheses_nonvacuous` and `standingHypotheses_nonvacuous`.

## Main declarations

- `Papers.arxiv_2405_19068.not_lemma_delbound`,
  `Papers.arxiv_2405_19068.not_lemma_delbound_ord_gt_two`,
  `Papers.arxiv_2405_19068.lemma_delbound_hypotheses_nonvacuous`: refutations and non-vacuity
  for the $\delta = M' / e$ bound.
- `Papers.arxiv_2405_19068.sharmaRaniTiwari_lemma53`,
  `Papers.arxiv_2405_19068.sharmaRaniTiwari_lemma53_literal_l`: verified proof of $\Lambda \le
  2m'$.
- `Papers.arxiv_2405_19068.mainExceptionalPairs`: the 12 exceptional $(q, m)$ pairs listed in
  the main theorem.
- `Papers.arxiv_2405_19068.not_lemma_kg3`,
  `Papers.arxiv_2405_19068.lemma_kg3_hypotheses_nonvacuous`: refutation and non-vacuity for the
  $k \ge 3$ lemma.
- `Papers.arxiv_2405_19068.not_mainTheorem_degSum_four`,
  `Papers.arxiv_2405_19068.not_mainTheorem`,
  `Papers.arxiv_2405_19068.standingHypotheses_nonvacuous`: refutations and joint non-vacuity
  witness for the main theorem.

## Source correspondence

* `main.tex` (`arXiv:2405.19068v4`):
  * Theorem `\label{main}` (`main.tex:108-110`): `mainExceptionalPairs`, `not_mainTheorem`,
    `not_mainTheorem_degSum_four`, `standingHypotheses_nonvacuous`.
  * Lemma `\label{kg3}` (`main.tex:408-410`): `not_lemma_kg3`, `lemma_kg3_hypotheses_nonvacuous`.
  * Lemma `\label{delbound}` (`main.tex:475-484`): `not_lemma_delbound`,
    `not_lemma_delbound_ord_gt_two`, `lemma_delbound_hypotheses_nonvacuous`.
  * Sharma–Rani–Tiwari lemma (`main.tex:487-490`): `sharmaRaniTiwari_lemma53`,
    `sharmaRaniTiwari_lemma53_literal_l`.

## Formalization Notes

* The refuted statements `not_lemma_delbound`, `not_lemma_delbound_ord_gt_two`, `not_lemma_kg3`,
  `not_mainTheorem_degSum_four`, and `not_mainTheorem` are documented in
  `Papers/arxiv_2405_19068/README.md` (`## Formalization Notes`).
-/

public section

open Polynomial PaperLib.Polynomial

namespace Papers.arxiv_2405_19068

/-! ### 1. Polynomial Ratio Refutations and Sharma–Rani–Tiwari Sieve Bound -/

section DelboundAndSharmaRaniTiwari

local instance instFactPrimeFive : Fact (Nat.Prime 5) := ⟨by decide⟩

/-- Refutes the claimed upper bounds on $M' / e = w(X^{m'} - 1) / \mathrm{ord}_{m'}(5^k)$ over
$\mathbb{F}_{5^k}$, witnessed at $k = 1$ and $m' = 6$. -/
theorem not_lemma_delbound :
    ¬ (∀ (k m' : ℕ) (F : Type) [Field F] [Fintype F] [CharP F 5],
        Fintype.card F = 5 ^ k → 1 ≤ k → 4 < m' → Nat.Coprime m' 5 →
        let mbar := Nat.gcd (5 ^ k - 1) m'
        let M' := polySmallOmega (X ^ m' - 1 : F[X])
        let e := orderOf (5 ^ k : ZMod m')
        (m' = 2 * mbar → (M' : ℝ) / (e : ℝ) ≤ 1 / 2) ∧
        (m' = 4 * mbar → (M' : ℝ) / (e : ℝ) ≤ 3 / 8) ∧
        (m' = 6 * mbar → (M' : ℝ) / (e : ℝ) ≤ 13 / 36) ∧
        (m' ≠ 2 * mbar ∧ m' ≠ 4 * mbar ∧ m' ≠ 6 * mbar → (M' : ℝ) / (e : ℝ) ≤ 1 / 3)) := by
  classical
  intro H
  have hres := H 1 6 (ZMod 5) (by simp) le_rfl (by decide) (by decide)
  have hotherwise := hres.2.2.2 (by decide)
  have he : orderOf ((5 : ZMod 6) ^ 1) = 2 := by
    rw [orderOf_eq_iff (by decide : 0 < 2)]
    refine ⟨by decide, fun m hm0 hm2 ↦ ?_⟩
    have hm1 : m = 1 := by omega
    subst hm1
    decide
  have hX6_ne : (X ^ 6 - 1 : (ZMod 5)[X]) ≠ 0 := X_pow_sub_C_ne_zero (by decide) 1
  set p₁ : (ZMod 5)[X] := X - 1
  set p₂ : (ZMod 5)[X] := X + 1
  set p₃ : (ZMod 5)[X] := X ^ 2 + X + 1
  set p₄ : (ZMod 5)[X] := X ^ 2 - X + 1
  have hfac : (X ^ 6 - 1 : (ZMod 5)[X]) = p₁ * p₂ * p₃ * p₄ := by
    dsimp only [p₁, p₂, p₃, p₄]; ring
  have hd1 : p₁.natDegree = 1 := by
    rw [show p₁ = X - C 1 by simp [p₁], natDegree_X_sub_C]
  have hd2 : p₂.natDegree = 1 := by
    rw [show p₂ = X + C 1 by simp [p₂], natDegree_X_add_C]
  have hd3 : p₃.natDegree = 2 := by
    rw [show p₃ = X ^ 2 + (X + 1) by simp [p₃]; ring]; compute_degree!
  have hd4 : p₄.natDegree = 2 := by
    rw [show p₄ = X ^ 2 + (-X + 1) by simp [p₄]; ring]; compute_degree!
  have hm₁ : p₁.Monic := by simpa [p₁] using monic_X_sub_C (1 : ZMod 5)
  have hm₂ : p₂.Monic := by simpa [p₂] using monic_X_add_C (1 : ZMod 5)
  have hm₃ : p₃.Monic := by
    rw [Monic, leadingCoeff, hd3]; simp [p₃, coeff_X_pow, coeff_X, coeff_one]
  have hm₄ : p₄.Monic := by
    rw [Monic, leadingCoeff, hd4]; simp [p₄, coeff_X_pow, coeff_X, coeff_one]
  have hirr₁ : Irreducible p₁ := by simpa [p₁] using irreducible_X_sub_C (1 : ZMod 5)
  have hirr₂ : Irreducible p₂ := by
    simpa [p₂, sub_neg_eq_add] using irreducible_X_sub_C (-1 : ZMod 5)
  have hirr₃ : Irreducible p₃ := by
    refine irreducible_of_degree_le_three_of_not_isRoot (by rw [hd3]; decide) fun a ↦ ?_
    rw [IsRoot.def]
    simp only [p₃, eval_add, eval_pow, eval_X, eval_one]
    fin_cases a <;> decide
  have hirr₄ : Irreducible p₄ := by
    refine irreducible_of_degree_le_three_of_not_isRoot (by rw [hd4]; decide) fun a ↦ ?_
    rw [IsRoot.def]
    simp only [p₄, eval_add, eval_sub, eval_pow, eval_X, eval_one]
    fin_cases a <;> decide
  have hne12 : p₁ ≠ p₂ := fun h ↦ by
    have hc := congrArg (fun f : (ZMod 5)[X] ↦ f.eval 0) h
    simp only [p₁, p₂, eval_sub, eval_add, eval_X, eval_one] at hc
    exact absurd hc (by decide)
  have hne13 : p₁ ≠ p₃ := fun h ↦ by have := congrArg Polynomial.natDegree h; omega
  have hne14 : p₁ ≠ p₄ := fun h ↦ by have := congrArg Polynomial.natDegree h; omega
  have hne23 : p₂ ≠ p₃ := fun h ↦ by have := congrArg Polynomial.natDegree h; omega
  have hne24 : p₂ ≠ p₄ := fun h ↦ by have := congrArg Polynomial.natDegree h; omega
  have hne34 : p₃ ≠ p₄ := fun h ↦ by
    have hc := congrArg (fun f : (ZMod 5)[X] ↦ f.eval 1) h
    simp only [p₃, p₄, eval_add, eval_sub, eval_pow, eval_X, eval_one] at hc
    exact absurd hc (by decide)
  have hsub : ({p₁, p₂, p₃, p₄} : Finset (ZMod 5)[X]) ⊆
      (X ^ 6 - 1 : (ZMod 5)[X]).monicDivisors.filter Irreducible := by
    intro q hq
    rw [Finset.mem_filter, mem_monicDivisors hX6_ne]
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact ⟨⟨hm₁, ⟨p₂ * p₃ * p₄, by rw [hfac]; ring⟩⟩, hirr₁⟩
    · exact ⟨⟨hm₂, ⟨p₁ * p₃ * p₄, by rw [hfac]; ring⟩⟩, hirr₂⟩
    · exact ⟨⟨hm₃, ⟨p₁ * p₂ * p₄, by rw [hfac]; ring⟩⟩, hirr₃⟩
    · exact ⟨⟨hm₄, ⟨p₁ * p₂ * p₃, by rw [hfac]; ring⟩⟩, hirr₄⟩
  have hM'_ge : 4 ≤ polySmallOmega (X ^ 6 - 1 : (ZMod 5)[X]) := by
    rw [polySmallOmega_def]
    have hc4 : ({p₁, p₂, p₃, p₄} : Finset (ZMod 5)[X]).card = 4 := by
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
        Finset.card_insert_of_notMem, Finset.card_singleton]
      · simpa using hne34
      · simp [hne23, hne24]
      · simp [hne12, hne13, hne14]
    exact hc4 ▸ Finset.card_le_card hsub
  have hM'_r : (4 : ℝ) ≤ (polySmallOmega (X ^ 6 - 1 : (ZMod 5)[X]) : ℝ) := by
    exact_mod_cast hM'_ge
  rw [he] at hotherwise
  norm_num at hotherwise
  linarith

/-- Refutes the claimed upper bounds on $M' / e = w(X^{m'} - 1) / \mathrm{ord}_{m'}(5^k)$ even when
strengthened with $m' \nmid 5^{2k} - 1$ and $e > 2$, witnessed at $k = 1$ and $m' = 9$ where
$e = 6 > 2$, $\bar{m} = 1$, and $M' \ge 3$ gives $M' / e \ge 1/2 > 1/3$. -/
theorem not_lemma_delbound_ord_gt_two :
    ¬ (∀ (k m' : ℕ) (F : Type) [Field F] [Fintype F] [CharP F 5],
        Fintype.card F = 5 ^ k → 1 ≤ k → 4 < m' → Nat.Coprime m' 5 →
        ¬ m' ∣ 5 ^ (2 * k) - 1 → 2 < orderOf (5 ^ k : ZMod m') →
        let mbar := Nat.gcd (5 ^ k - 1) m'
        let M' := polySmallOmega (X ^ m' - 1 : F[X])
        let e := orderOf (5 ^ k : ZMod m')
        (m' = 2 * mbar → (M' : ℝ) / (e : ℝ) ≤ 1 / 2) ∧
        (m' = 4 * mbar → (M' : ℝ) / (e : ℝ) ≤ 3 / 8) ∧
        (m' = 6 * mbar → (M' : ℝ) / (e : ℝ) ≤ 13 / 36) ∧
        (m' ≠ 2 * mbar ∧ m' ≠ 4 * mbar ∧ m' ≠ 6 * mbar → (M' : ℝ) / (e : ℝ) ≤ 1 / 3)) := by
  classical
  intro H
  have he : orderOf ((5 : ZMod 9) ^ 1) = 6 := by
    rw [orderOf_eq_iff (by decide : 0 < 6)]
    refine ⟨by decide, fun m hm0 hm6 ↦ ?_⟩
    interval_cases m <;> decide
  have hres := H 1 9 (ZMod 5) (by simp) le_rfl (by decide) (by decide) (by decide)
    (by rw [he]; decide)
  have hotherwise := hres.2.2.2 (by decide)
  have hX9_ne : (X ^ 9 - 1 : (ZMod 5)[X]) ≠ 0 := X_pow_sub_C_ne_zero (by decide) 1
  set p₁ : (ZMod 5)[X] := X - 1
  set p₂ : (ZMod 5)[X] := X ^ 2 + X + 1
  set Q : (ZMod 5)[X] := X ^ 6 + X ^ 3 + 1
  have hfac : (X ^ 9 - 1 : (ZMod 5)[X]) = (p₁ * p₂) * Q := by
    dsimp only [p₁, p₂, Q]; ring
  have hd1 : p₁.natDegree = 1 := by
    rw [show p₁ = X - C 1 by simp [p₁], natDegree_X_sub_C]
  have hd2 : p₂.natDegree = 2 := by
    rw [show p₂ = X ^ 2 + (X + 1) by simp [p₂]; ring]; compute_degree!
  have hdQ : Q.natDegree = 6 := by
    rw [show Q = X ^ 6 + (X ^ 3 + 1) by simp [Q]; ring]; compute_degree!
  have hm₁ : p₁.Monic := by simpa [p₁] using monic_X_sub_C (1 : ZMod 5)
  have hm₂ : p₂.Monic := by
    rw [Monic, leadingCoeff, hd2]; simp [p₂, coeff_X_pow, coeff_X, coeff_one]
  have hirr₁ : Irreducible p₁ := by simpa [p₁] using irreducible_X_sub_C (1 : ZMod 5)
  have hirr₂ : Irreducible p₂ := by
    refine irreducible_of_degree_le_three_of_not_isRoot (by rw [hd2]; decide) fun a ↦ ?_
    rw [IsRoot.def]
    simp only [p₂, eval_add, eval_pow, eval_X, eval_one]
    fin_cases a <;> decide
  obtain ⟨r, hirr_r, hrQ⟩ := exists_irreducible_of_natDegree_pos (by omega : 0 < Q.natDegree)
  set p₃ : (ZMod 5)[X] := normalize r
  have hm₃ : p₃.Monic := monic_normalize hirr_r.ne_zero
  have hirr₃ : Irreducible p₃ := (normalize_associated r).symm.irreducible hirr_r
  have hp₃_dvd_Q : p₃ ∣ Q := (normalize_associated r).dvd.trans hrQ
  have hcop_Q : ¬ p₃ ∣ p₁ * p₂ := by
    intro hdvd_12
    have hrem : (3 : (ZMod 5)[X]) = Q - (p₁ * p₂) * (X ^ 3 + 2) := by
      dsimp only [p₁, p₂, Q]; ring
    have hdvd_3 : p₃ ∣ C (3 : ZMod 5) := by
      rw [map_ofNat C 3, hrem]
      exact dvd_sub hp₃_dvd_Q (hdvd_12.trans (dvd_mul_right _ _))
    have hu3 : IsUnit (C (3 : ZMod 5)) :=
      isUnit_C.mpr (Ne.isUnit (by decide : (3 : ZMod 5) ≠ 0))
    exact hirr₃.not_isUnit (isUnit_of_dvd_unit hdvd_3 hu3)
  have hne12 : p₁ ≠ p₂ := fun h ↦ by have := congrArg Polynomial.natDegree h; omega
  have hne13 : p₁ ≠ p₃ := fun h ↦ hcop_Q (h ▸ dvd_mul_right p₁ p₂)
  have hne23 : p₂ ≠ p₃ := fun h ↦ hcop_Q (h ▸ dvd_mul_left p₂ p₁)
  have hsub : ({p₁, p₂, p₃} : Finset (ZMod 5)[X]) ⊆
      (X ^ 9 - 1 : (ZMod 5)[X]).monicDivisors.filter Irreducible := by
    intro q hq
    rw [Finset.mem_filter, mem_monicDivisors hX9_ne]
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with rfl | rfl | rfl
    · exact ⟨⟨hm₁, ⟨p₂ * Q, by rw [hfac]; ring⟩⟩, hirr₁⟩
    · exact ⟨⟨hm₂, ⟨p₁ * Q, by rw [hfac]; ring⟩⟩, hirr₂⟩
    · exact ⟨⟨hm₃, hp₃_dvd_Q.trans ⟨p₁ * p₂, by rw [hfac, mul_comm]⟩⟩, hirr₃⟩
  have hM'_ge : 3 ≤ polySmallOmega (X ^ 9 - 1 : (ZMod 5)[X]) := by
    rw [polySmallOmega_def]
    have hc3 : ({p₁, p₂, p₃} : Finset (ZMod 5)[X]).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
      · simpa using hne23
      · simp [hne12, hne13]
    exact hc3 ▸ Finset.card_le_card hsub
  have hM'_r : (3 : ℝ) ≤ (polySmallOmega (X ^ 9 - 1 : (ZMod 5)[X]) : ℝ) := by
    exact_mod_cast hM'_ge
  rw [he] at hotherwise
  norm_num at hotherwise
  linarith

/-- Joint non-vacuity witness for all hypotheses of `not_lemma_delbound` and
`not_lemma_delbound_ord_gt_two`. -/
theorem lemma_delbound_hypotheses_nonvacuous :
    ∃ (k m' : ℕ) (F : Type) (_ : Field F) (_ : Fintype F) (_ : CharP F 5),
      Fintype.card F = 5 ^ k ∧ 1 ≤ k ∧ 4 < m' ∧ Nat.Coprime m' 5 ∧
        ¬ m' ∣ 5 ^ (2 * k) - 1 ∧ 2 < orderOf (5 ^ k : ZMod m') := by
  have he : orderOf ((5 : ZMod 9) ^ 1) = 6 := by
    rw [orderOf_eq_iff (by decide : 0 < 6)]
    refine ⟨by decide, fun m hm0 hm6 ↦ ?_⟩
    interval_cases m <;> decide
  exact ⟨1, 9, ZMod 5, inferInstance, inferInstance, inferInstance,
    by simp, le_rfl, by decide, by decide, by decide, by rw [he]; decide⟩

/-- Sharma–Rani–Tiwari polynomial prime-sieve bound: when $m = m' p^j$ over a finite field $F$ of
characteristic $p$ with $m' \ge 1$ and $e = \mathrm{ord}_{m'}(|F|) > 2$, taking $g$ to be the
product of all monic irreducible divisors of $X^{m'} - 1$ of degree $< e$ yields $l > 1/3$ and
$\Lambda \le 2m'$. -/
theorem sharmaRaniTiwari_lemma53 {p m' j : ℕ} (hp : p.Prime)
    {F : Type*} [Field F] [Finite F] [CharP F p]
    (hm' : 1 ≤ m') (he : 2 < orderOf (Nat.card F : ZMod m')) :
    let m := m' * p ^ j
    let e := orderOf (Nat.card F : ZMod m')
    let g : F[X] := polyLowDegProd F m' e
    let G := polyRemIrred m g
    let l : ℝ := 1 - 2 * ∑ h ∈ G, (1 : ℝ) / (Nat.card F : ℝ) ^ h.natDegree
    let Lambda : ℝ := (2 * (G.card : ℝ) - 1) / l + 2
    g.Monic ∧ g ∣ X ^ m - 1 ∧ 1 / 3 < l ∧ Lambda ≤ 2 * (m' : ℝ) := by
  classical
  intro m e g G l Lambda
  have : Fact p.Prime := ⟨hp⟩
  have hm'_pos : 0 < m' := hm'
  have hm_pos : 0 < m := mul_pos hm'_pos (pow_pos hp.pos j)
  have hXm'0 : (X ^ m' - 1 : F[X]) ≠ 0 := X_pow_sub_C_ne_zero hm'_pos 1
  have hXm0 : (X ^ m - 1 : F[X]) ≠ 0 := X_pow_sub_C_ne_zero hm_pos 1
  have hXm_eq : (X ^ m - 1 : F[X]) = (X ^ m' - 1) ^ (p ^ j) := by
    have h := sub_pow_char_pow (X ^ m' : F[X]) 1 j
    rw [one_pow, ← pow_mul] at h
    exact h.symm
  set Slt := (X ^ m' - 1 : F[X]).monicDivisors.filter (fun h ↦ Irreducible h ∧ h.natDegree < e)
  have hg_eq : g = ∏ h ∈ Slt, h := polyLowDegProd_def F m' e
  have hg_mon : g.Monic := by
    rw [hg_eq]
    exact monic_prod_of_monic Slt _ fun h hh ↦
      ((mem_monicDivisors hXm'0).mp (Finset.mem_filter.mp hh).1).1
  have hg_dvd_m' : g ∣ X ^ m' - 1 := by
    rw [hg_eq]
    refine Finset.prod_dvd_of_coprime ?_ fun h hh ↦
      ((mem_monicDivisors hXm'0).mp (Finset.mem_filter.mp hh).1).2
    intro h₁ hh₁ h₂ hh₂ hne
    have h1 := Finset.mem_filter.mp hh₁
    have h2 := Finset.mem_filter.mp hh₂
    have hm1 := ((mem_monicDivisors hXm'0).mp h1.1).1
    have hm2 := ((mem_monicDivisors hXm'0).mp h2.1).1
    refine (h1.2.1.isCoprime_or_dvd h₂).resolve_right fun hdvd ↦ hne ?_
    exact eq_of_monic_of_associated hm1 hm2 (h1.2.1.associated_of_dvd h2.2.1 hdvd)
  have hg_dvd_m : g ∣ X ^ m - 1 := by
    refine hg_dvd_m'.trans ?_
    rw [hXm_eq]
    exact dvd_pow_self _ (pow_ne_zero j hp.ne_zero)
  have hG_char : ∀ h : F[X], h ∈ G ↔
      h ∈ (X ^ m' - 1 : F[X]).monicDivisors ∧ Irreducible h ∧ e ≤ h.natDegree := by
    intro h
    simp only [G, mem_polyRemIrred hm_pos, mem_monicDivisors hXm'0]
    constructor
    · rintro ⟨⟨hh_mon, hh_dvd⟩, hh_irr, hh_ndvd⟩
      rw [hXm_eq] at hh_dvd
      have hh_dvd' : h ∣ X ^ m' - 1 := hh_irr.prime.dvd_of_dvd_pow hh_dvd
      have hdeg : ¬ h.natDegree < e := fun hlt ↦
        hh_ndvd (hg_eq ▸ Finset.dvd_prod_of_mem _ (Finset.mem_filter.mpr
          ⟨(mem_monicDivisors hXm'0).mpr ⟨hh_mon, hh_dvd'⟩, hh_irr, hlt⟩))
      exact ⟨⟨hh_mon, hh_dvd'⟩, hh_irr, not_lt.mp hdeg⟩
    · rintro ⟨⟨hh_mon, hh_dvd'⟩, hh_irr, hdeg⟩
      have hh_dvd : h ∣ X ^ m - 1 := by
        rw [hXm_eq]
        exact hh_dvd'.trans (dvd_pow_self _ (pow_ne_zero j hp.ne_zero))
      refine ⟨⟨hh_mon, hh_dvd⟩, hh_irr, fun hdvd ↦ ?_⟩
      rw [hg_eq] at hdvd
      obtain ⟨f, hf, hhf⟩ := (hh_irr.prime.dvd_finsetProd_iff id).mp hdvd
      have hf' := Finset.mem_filter.mp hf
      have hf_mon := ((mem_monicDivisors hXm'0).mp hf'.1).1
      have heq : h = f :=
        eq_of_monic_of_associated hh_mon hf_mon (hh_irr.associated_of_dvd hf'.2.1 hhf)
      rw [heq] at hdeg
      exact absurd hdeg (not_le.mpr hf'.2.2)
  have hX1_mon : (X - 1 : F[X]).Monic := by simpa using monic_X_sub_C (1 : F)
  have hX1_irr : Irreducible (X - 1 : F[X]) := by simpa using irreducible_X_sub_C (1 : F)
  have hX1_dvd : (X - 1 : F[X]) ∣ X ^ m' - 1 :=
    ⟨Polynomial.tracePoly F m', (Polynomial.X_sub_one_mul_tracePoly F m').symm⟩
  have hX1_notin : (X - 1 : F[X]) ∉ G := by
    intro hmem
    have hdeg := (hG_char _).mp hmem |>.2.2
    rw [show (X - 1 : F[X]) = X - C 1 by simp, natDegree_X_sub_C] at hdeg
    omega
  have hprod_dvd : (X - 1 : F[X]) * ∏ h ∈ G, h ∣ X ^ m' - 1 := by
    have hprod_ins : (X - 1 : F[X]) * ∏ h ∈ G, h = ∏ h ∈ insert (X - 1) G, h :=
      (Finset.prod_insert (f := fun h ↦ h) hX1_notin).symm
    rw [hprod_ins]
    refine Finset.prod_dvd_of_coprime ?_ fun h hh ↦ ?_
    · intro h₁ hh₁ h₂ hh₂ hne
      have h1 : h₁.Monic ∧ Irreducible h₁ := by
        rcases Finset.mem_insert.mp hh₁ with rfl | hh₁'
        · exact ⟨hX1_mon, hX1_irr⟩
        · have hh₁'' := (hG_char h₁).mp hh₁'
          exact ⟨((mem_monicDivisors hXm'0).mp hh₁''.1).1, hh₁''.2.1⟩
      have h2 : h₂.Monic ∧ Irreducible h₂ := by
        rcases Finset.mem_insert.mp hh₂ with rfl | hh₂'
        · exact ⟨hX1_mon, hX1_irr⟩
        · have hh₂'' := (hG_char h₂).mp hh₂'
          exact ⟨((mem_monicDivisors hXm'0).mp hh₂''.1).1, hh₂''.2.1⟩
      refine (h1.2.isCoprime_or_dvd h₂).resolve_right fun hdvd ↦ hne ?_
      exact eq_of_monic_of_associated h1.1 h2.1 (h1.2.associated_of_dvd h2.2 hdvd)
    · rcases Finset.mem_insert.mp hh with rfl | hh'
      · exact hX1_dvd
      · exact ((mem_monicDivisors hXm'0).mp ((hG_char h).mp hh').1).2
  have hdeg_sum : 3 * G.card ≤ m' - 1 := by
    have hG_mon : (∏ h ∈ G, h).Monic :=
      monic_prod_of_monic G _ fun h hh ↦ ((mem_monicDivisors hXm'0).mp ((hG_char h).mp hh).1).1
    have hdeg_le := natDegree_le_of_dvd hprod_dvd hXm'0
    rw [natDegree_mul hX1_mon.ne_zero hG_mon.ne_zero,
      show (X - 1 : F[X]) = X - C 1 by simp, natDegree_X_sub_C,
      natDegree_prod_of_monic G _ fun h hh ↦
        ((mem_monicDivisors hXm'0).mp ((hG_char h).mp hh).1).1,
      show (X ^ m' - 1 : F[X]).natDegree = m' by
        rw [show (X ^ m' - 1 : F[X]) = X ^ m' - C 1 by simp, natDegree_X_pow_sub_C]] at hdeg_le
    have h3s : 3 * G.card ≤ ∑ h ∈ G, h.natDegree := by
      calc 3 * G.card = ∑ _h ∈ G, 3 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
        _ ≤ ∑ h ∈ G, h.natDegree := Finset.sum_le_sum fun h hh ↦ by
          have := ((hG_char h).mp hh).2.2
          omega
    omega
  have hq_ge2 : 2 ≤ Nat.card F := Finite.one_lt_card
  have hqe_ge : m' + 1 ≤ Nat.card F ^ e := by
    have hpow1 : ((Nat.card F : ZMod m') ^ e) = 1 := pow_orderOf_eq_one _
    have hdvd_sub : m' ∣ Nat.card F ^ e - 1 := by
      have hsub0 : ((Nat.card F ^ e - 1 : ℕ) : ZMod m') = 0 := by
        have h1le : 1 ≤ Nat.card F ^ e := pow_pos (by omega : 0 < Nat.card F) e
        rw [Nat.cast_sub h1le, Nat.cast_pow, Nat.cast_one, hpow1, sub_self]
      exact (ZMod.natCast_eq_zero_iff (Nat.card F ^ e - 1) m').mp hsub0
    have hpos_sub : 0 < Nat.card F ^ e - 1 := by
      have h8 : 2 ^ 3 ≤ Nat.card F ^ e :=
        (Nat.pow_le_pow_right (by decide) he).trans (Nat.pow_le_pow_left hq_ge2 e)
      omega
    have hle := Nat.le_of_dvd hpos_sub hdvd_sub
    omega
  have hsum_le : ∑ h ∈ G, (1 : ℝ) / (Nat.card F : ℝ) ^ h.natDegree ≤
      (G.card : ℝ) / ((m' : ℝ) + 1) := by
    calc ∑ h ∈ G, (1 : ℝ) / (Nat.card F : ℝ) ^ h.natDegree
        ≤ ∑ _h ∈ G, (1 : ℝ) / ((m' : ℝ) + 1) := by
          refine Finset.sum_le_sum fun h hh ↦ ?_
          have hdeg : e ≤ h.natDegree := ((hG_char h).mp hh).2.2
          have hpow_ge : (m' : ℝ) + 1 ≤ (Nat.card F : ℝ) ^ h.natDegree := by
            have h1 : (m' + 1 : ℝ) ≤ (Nat.card F : ℝ) ^ e := by exact_mod_cast hqe_ge
            have h2 : (Nat.card F : ℝ) ^ e ≤ (Nat.card F : ℝ) ^ h.natDegree :=
              pow_le_pow_right₀ (by exact_mod_cast (by omega : 1 ≤ Nat.card F)) hdeg
            linarith
          exact one_div_le_one_div_of_le (by positivity) hpow_ge
      _ = (G.card : ℝ) / ((m' : ℝ) + 1) := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_one_div]
  have h3s_r : 3 * (G.card : ℝ) ≤ (m' : ℝ) - 1 := by
    have htmp : (3 * G.card : ℝ) ≤ ((m' - 1 : ℕ) : ℝ) := by exact_mod_cast hdeg_sum
    rwa [Nat.cast_sub hm', Nat.cast_one] at htmp
  have hl_gt : 1 / 3 < l := by
    have hm'p_pos : (0 : ℝ) < (m' : ℝ) + 1 := by positivity
    have h2s_lt : 2 * ((G.card : ℝ) / ((m' : ℝ) + 1)) < 2 / 3 := by
      rw [mul_div_assoc', div_lt_div_iff₀ hm'p_pos (by norm_num)]
      linarith
    have hbound : 2 * ∑ h ∈ G, (1 : ℝ) / (Nat.card F : ℝ) ^ h.natDegree < 2 / 3 := by
      calc 2 * ∑ h ∈ G, (1 : ℝ) / (Nat.card F : ℝ) ^ h.natDegree
          ≤ 2 * ((G.card : ℝ) / ((m' : ℝ) + 1)) := by gcongr
        _ < 2 / 3 := h2s_lt
    dsimp only [l]
    linarith
  have hLam_le : Lambda ≤ 2 * (m' : ℝ) := by
    rcases eq_or_ne G.card 0 with h0 | hne0
    · dsimp only [Lambda]
      rw [h0, Nat.cast_zero, mul_zero, zero_sub]
      have hl_pos : 0 < l := by linarith
      have hm'_r : (1 : ℝ) ≤ (m' : ℝ) := by exact_mod_cast hm'
      have hneg : (-1 : ℝ) / l ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by norm_num) hl_pos.le
      linarith
    · have hG_ge1 : (1 : ℝ) ≤ (G.card : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hne0
      have hnum_pos : 0 < 2 * (G.card : ℝ) - 1 := by linarith
      have hdiv_lt : (2 * (G.card : ℝ) - 1) / l < (2 * (G.card : ℝ) - 1) / (1 / 3) :=
        div_lt_div_of_pos_left hnum_pos (by norm_num) hl_gt
      dsimp only [Lambda]
      linarith
  exact ⟨hg_mon, hg_dvd_m, hl_gt, hLam_le⟩

/-- Companion to `sharmaRaniTiwari_lemma53` for the literal printed formula
$l_{\mathrm{lit}} = 1 - \sum_{h \in G} |F|^{-\deg h}$: $l_{\mathrm{lit}} > 2/3$ and
$\Lambda_{\mathrm{lit}} \le 2m'$. -/
theorem sharmaRaniTiwari_lemma53_literal_l {p m' j : ℕ} (hp : p.Prime)
    {F : Type*} [Field F] [Finite F] [CharP F p]
    (hm' : 1 ≤ m') (he : 2 < orderOf (Nat.card F : ZMod m')) :
    let m := m' * p ^ j
    let e := orderOf (Nat.card F : ZMod m')
    let g : F[X] := polyLowDegProd F m' e
    let G := polyRemIrred m g
    let lLit : ℝ := 1 - ∑ h ∈ G, (1 : ℝ) / (Nat.card F : ℝ) ^ h.natDegree
    let LambdaLit : ℝ := (2 * (G.card : ℝ) - 1) / lLit + 2
    g.Monic ∧ g ∣ X ^ m - 1 ∧ 2 / 3 < lLit ∧ LambdaLit ≤ 2 * (m' : ℝ) := by
  intro m e g G lLit LambdaLit
  have hmain := sharmaRaniTiwari_lemma53 (j := j) hp hm' he
  dsimp only at hmain
  rcases hmain with ⟨hg_mon, hg_dvd, hl_gt, hLam_le⟩
  set Ssum : ℝ := ∑ h ∈ G, (1 : ℝ) / (Nat.card F : ℝ) ^ h.natDegree
  have hS_nonneg : 0 ≤ Ssum := Finset.sum_nonneg fun h _ ↦ by
    have : 0 < (Nat.card F : ℝ) := Nat.cast_pos.mpr Nat.card_pos
    positivity
  have hl_le : 1 - 2 * Ssum ≤ lLit := by dsimp only [lLit, Ssum]; linarith
  have hlLit_gt : 2 / 3 < lLit := by dsimp only [lLit, Ssum] at hl_gt ⊢; linarith
  refine ⟨hg_mon, hg_dvd, hlLit_gt, ?_⟩
  rcases eq_or_ne G.card 0 with h0 | hne0
  · dsimp only [LambdaLit]
    rw [h0, Nat.cast_zero, mul_zero, zero_sub]
    have hm'_r : (1 : ℝ) ≤ (m' : ℝ) := by exact_mod_cast hm'
    have hneg : (-1 : ℝ) / lLit ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by norm_num) (by linarith)
    linarith
  · have hG_ge1 : (1 : ℝ) ≤ (G.card : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hne0
    have hdiv_le : (2 * (G.card : ℝ) - 1) / lLit ≤ (2 * (G.card : ℝ) - 1) / (1 - 2 * Ssum) :=
      div_le_div_of_nonneg_left (by linarith) (by linarith) hl_le
    dsimp only [LambdaLit]
    linarith

end DelboundAndSharmaRaniTiwari

/-! ### 2. Main Theorem Refutation and Non-Vacuity Witnesses -/

section MainTheoremRefutation

local instance instFactPrimeFiveMain : Fact (Nat.Prime 5) := ⟨by decide⟩

/-- The 12 exceptional $(q, m)$ pairs listed in the main theorem of the source paper. -/
def mainExceptionalPairs : Finset (ℕ × ℕ) :=
  {(5, 9), (5, 10), (5, 11), (5, 12), (5, 14), (5, 18), (5, 20), (5, 24),
    (5 ^ 2, 9), (5 ^ 2, 10), (5 ^ 2, 12), (5 ^ 2, 24)}

/-- Definitional unfolding of `mainExceptionalPairs`. -/
theorem mainExceptionalPairs_def :
    mainExceptionalPairs =
      {(5, 9), (5, 10), (5, 11), (5, 12), (5, 14), (5, 18), (5, 20), (5, 24),
        (5 ^ 2, 9), (5 ^ 2, 10), (5 ^ 2, 12), (5 ^ 2, 24)} := by
  rfl

/-- Refutes the claim that $(5^k, m) \in \mathcal{A}_5^4$ for all $k \ge 3$ and $m \ge 9$: over
$\mathbb{F}_{5^3}$ with $m = 9$, no normal element in $E / \mathbb{F}_{5^3}$ can have relative
trace $0$. -/
theorem not_lemma_kg3 :
    ¬ (∀ k ≥ 3, ∀ m ≥ 9, InAPn 5 4 (5 ^ k) m) := by
  intro H
  have h39 := H 3 (by decide) 9 (by decide)
  rw [inAPn_def] at h39
  let _ : Fintype (GaloisField 5 3) := Fintype.ofFinite _
  obtain ⟨E, _, _, _, hfin⟩ :=
    FiniteField.exists_finiteField_extension (GaloisField 5 3) (by decide : 1 ≤ 9)
  have hcard : Fintype.card (GaloisField 5 3) = 5 ^ 3 :=
    Fintype.card_eq_nat_card.trans (GaloisField.card 5 3 (by decide))
  have hf_in : InRqm 4 (1 / (RatFunc.X ^ 3 * (RatFunc.X - 1)) : RatFunc E) :=
    inRqm_four_inv_X_cubed_mul_X_sub_one
  obtain ⟨ε, _, hnorm, _, _, _, htr, _⟩ :=
    (hasPrescribedTracePair_iff).mp (h39 (GaloisField 5 3) hcard E hfin _ hf_in 0 1)
  exact hnorm.trace_ne_zero (GaloisField 5 3) htr

/-- Joint non-vacuity witness for all hypotheses of `not_lemma_kg3`. -/
theorem lemma_kg3_hypotheses_nonvacuous :
    ∃ (k m : ℕ) (F : Type) (_ : Field F) (_ : Fintype F) (_ : CharP F 5)
      (E : Type) (_ : Field E) (_ : Fintype E) (_ : Algebra F E)
      (f : RatFunc E) (a b : F),
      3 ≤ k ∧ 9 ≤ m ∧ Fintype.card F = 5 ^ k ∧ Module.finrank F E = m ∧
        InRqm 4 f ∧ a = 0 ∧ b = 1 := by
  let _ : Fintype (GaloisField 5 3) := Fintype.ofFinite _
  obtain ⟨E, hEf, hEft, hEalg, hfin⟩ :=
    FiniteField.exists_finiteField_extension (GaloisField 5 3) (by decide : 1 ≤ 9)
  exact ⟨3, 9, GaloisField 5 3, inferInstance, inferInstance, inferInstance,
    E, hEf, hEft, hEalg, 1 / (RatFunc.X ^ 3 * (RatFunc.X - 1)), 0, 1,
    by decide, by decide, Fintype.card_eq_nat_card.trans (GaloisField.card 5 3 (by decide)),
    hfin, inRqm_four_inv_X_cubed_mul_X_sub_one, rfl, rfl⟩

/-- Refutes the degree-sum $n = 4$ form of the main theorem at $k = 3, m = 9$. -/
theorem not_mainTheorem_degSum_four :
    ¬ (∀ (k m : ℕ), 1 ≤ k → 9 ≤ m → (5 ^ k, m) ∉ mainExceptionalPairs →
        InAPn 5 4 (5 ^ k) m) := by
  intro H
  apply not_lemma_kg3
  intro k hk m hm
  have hnot : (5 ^ k, m) ∉ mainExceptionalPairs := by
    intro hmem
    simp only [mainExceptionalPairs_def, Finset.mem_insert, Finset.mem_singleton,
      Prod.mk.injEq] at hmem
    have hpow : 5 ^ 3 ≤ 5 ^ k := Nat.pow_le_pow_right (by decide) hk
    rcases hmem with ⟨hq, _⟩ | ⟨hq, _⟩ | ⟨hq, _⟩ | ⟨hq, _⟩ | ⟨hq, _⟩ | ⟨hq, _⟩ |
      ⟨hq, _⟩ | ⟨hq, _⟩ | ⟨hq, _⟩ | ⟨hq, _⟩ | ⟨hq, _⟩ | ⟨hq, _⟩ <;> omega
  exact H k m (by omega) hm hnot

/-- Refutes the literal statement of the main theorem (for general degree sum $n$) at
$n = 4, k = 3, m = 9$. -/
theorem not_mainTheorem :
    ¬ (∀ (n k m : ℕ), 1 ≤ k → 9 ≤ m → (5 ^ k, m) ∉ mainExceptionalPairs →
        InAPn 5 n (5 ^ k) m) :=
  fun H ↦ not_mainTheorem_degSum_four fun k m hk hm hnot ↦ H 4 k m hk hm hnot

/-- Joint non-vacuity witness for all standing hypotheses of the main theorem on canonical
finite-field and rational-function carriers. -/
theorem standingHypotheses_nonvacuous :
    ∃ (k m : ℕ) (F : Type) (_ : Field F) (_ : Fintype F) (_ : CharP F 5)
      (E : Type) (_ : Field E) (_ : Fintype E) (_ : Algebra F E)
      (f : RatFunc E) (a b : F),
      1 ≤ k ∧ 9 ≤ m ∧ (5 ^ k, m) ∉ mainExceptionalPairs ∧
        Fintype.card F = 5 ^ k ∧ Module.finrank F E = m ∧ InRqm 4 f ∧ a = 0 ∧ b = 1 := by
  let _ : Fintype (GaloisField 5 3) := Fintype.ofFinite _
  obtain ⟨E, hEf, hEft, hEalg, hfin⟩ :=
    FiniteField.exists_finiteField_extension (GaloisField 5 3) (by decide : 1 ≤ 9)
  refine ⟨3, 9, GaloisField 5 3, inferInstance, inferInstance, inferInstance,
    E, hEf, hEft, hEalg, 1 / (RatFunc.X ^ 3 * (RatFunc.X - 1)), 0, 1,
    by decide, by decide, ?_,
    Fintype.card_eq_nat_card.trans (GaloisField.card 5 3 (by decide)), hfin,
    inRqm_four_inv_X_cubed_mul_X_sub_one, rfl, rfl⟩
  rw [mainExceptionalPairs_def]
  decide

end MainTheoremRefutation

end Papers.arxiv_2405_19068
