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

public import Papers.arxiv_2405_19068.Indicators
public import Papers.arxiv_2405_19068.PrimeSieve

import PaperLib.FieldTheory.Finite.FrobeniusOrder.Counting
import PaperLib.NumberTheory.ExponentialSum.ArtinSchreierBound
import Mathlib.RingTheory.Trace.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.FieldTheory.FunctionField.Place.RatFunc.Basic

/-!
# Section 3 Character Expansion, Case Analysis, and Sufficient-Condition Refutations

This module formalizes Section 3 of *Primitive normal pairs with prescribed traces over finite
fields* (`arXiv:2405.19068v4`), under standard Lean axioms:

1. **Exact pair-counting and character-expansion identities**:
   `countPairs_pos_iff_hasPrescribedTracePair`, `countPairs_eq_sum_indicators`,
   `countPairs_eq_charExpansion`, `canonAddChar_trace_eq_canonExtAddChar`, and
   `charSum_eq_traceShift`.
2. **True $F$-order of $\widehat{\psi}$ and Case III implication**:
   `charFqOrder_canonExtAddChar_mulShift` proves that for every nonzero $u \in F^\times$,
   $\mathrm{Ord}_F(\widehat{\psi} \cdot u) = X - 1$; `caseIII_F1_pow_implies_d_eq_one` proves that
   if $f \in \mathcal{R}_{q^m}^n$ and $X^{m_1} f(X)^{m_2} = C(\beta) h(X)^{|E| - 1}$, then
   $d_1 = d_2 = 1$.
3. **Refutations of Case II, the character-sum bound, and the Section 3 sufficient condition**:
   `not_fqOrder_canonExtAddChar_eq_X_pow_sub_one`,
   `not_caseII_artinSchreier_implies_trivial_orders`, `not_charSum_bound_main`, and
   `not_suff_condition` (paired with `charSum_bound_hypotheses_nonvacuous` and
   `suff_condition_hypotheses_nonvacuous`).

## Main declarations

- `Papers.arxiv_2405_19068.countPairs_pos_iff_hasPrescribedTracePair`: equivalence between
  positive full pair count and `HasPrescribedTracePair`.
- `Papers.arxiv_2405_19068.countPairs_eq_sum_indicators`,
  `Papers.arxiv_2405_19068.countPairs_eq_charExpansion`: indicator sum and character expansion of
  `countPairs`.
- `Papers.arxiv_2405_19068.canonAddChar_trace_eq_canonExtAddChar`,
  `Papers.arxiv_2405_19068.charSum_eq_traceShift`: trace compatibility $\bar{\psi} \circ
  \mathrm{Tr}_{E/F} = \widehat{\psi}$ and shifted character-sum expansion.
- `Papers.arxiv_2405_19068.charFqOrder_canonExtAddChar_mulShift`: exact $F$-order $X - 1$ of
  nonzero $F$-shifts of $\widehat{\psi}$.
- `Papers.arxiv_2405_19068.caseIII_F1_pow_implies_d_eq_one`: proof of the Case III multiplicative
  implication $d_1 = d_2 = 1$.
- `Papers.arxiv_2405_19068.not_fqOrder_canonExtAddChar_eq_X_pow_sub_one`,
  `Papers.arxiv_2405_19068.not_caseII_artinSchreier_implies_trivial_orders`,
  `Papers.arxiv_2405_19068.not_charSum_bound_main`,
  `Papers.arxiv_2405_19068.charSum_bound_hypotheses_nonvacuous`,
  `Papers.arxiv_2405_19068.not_suff_condition`,
  `Papers.arxiv_2405_19068.suff_condition_hypotheses_nonvacuous`: refutations and non-vacuity
  witnesses for Section 3.

## Source correspondence

* `main.tex` (`arXiv:2405.19068v4`):
  * Section 3 indicator and character expansion (`main.tex:199-226`):
    `countPairs_eq_sum_indicators`, `countPairs_eq_charExpansion`,
    `canonAddChar_trace_eq_canonExtAddChar`, `charSum_eq_traceShift`.
  * Section 3 Case II (`main.tex:241, 268, 270`): `charFqOrder_canonExtAddChar_mulShift`,
    `not_fqOrder_canonExtAddChar_eq_X_pow_sub_one`,
    `not_caseII_artinSchreier_implies_trivial_orders`.
  * Section 3 Case III (`main.tex:276`): `caseIII_F1_pow_implies_d_eq_one`.
  * Section 3 character-sum bound and sufficient condition (`main.tex:279-289`):
    `countPairs_pos_iff_hasPrescribedTracePair`, `not_charSum_bound_main`,
    `charSum_bound_hypotheses_nonvacuous`, `not_suff_condition`,
    `suff_condition_hypotheses_nonvacuous`.

## Formalization Notes

* Line 218 writes $\widehat{\psi}(u_1 \epsilon + u_2 \epsilon)$ instead of
  $\widehat{\psi}(u_1 \epsilon + u_2 f(\epsilon))$ (repaired immediately in lines 224–226 and in
  `charSum_eq_traceShift`).
* Line 268 asserts that the $\mathbb{F}_q$-order of $\widehat{\psi}$ is $X^m - 1$; in fact
  $\mathrm{Ord}_F(\widehat{\psi}) = X - 1$ (`charFqOrder_canonExtAddChar_mulShift`), which
  invalidates the Case II deduction $g_1 = g_2 = 1$
  (`not_caseII_artinSchreier_implies_trivial_orders`), the summary bound
  $|\chi_{f,a,b}| \le (2n+1)q^{m/2+2}$ (`not_charSum_bound_main`), and the sufficient condition
  `\label{suff}` (`not_suff_condition`); see `Papers/arxiv_2405_19068/README.md`.
-/

public section

open Polynomial PaperLib.Polynomial

namespace Papers.arxiv_2405_19068

/-! ### 1. Exact Pair-Counting and Character-Expansion Identities -/

section ExpansionIdentities

attribute [local instance] ZMod.algebra

/-- Full pair count `countPairs F f a b (|E| - 1) (|E| - 1) (X^[E:F] - 1) (X^[E:F] - 1)` is
positive iff there exists a primitive normal pair $(\epsilon, f(\epsilon))$ with traces $(a, b)$. -/
theorem countPairs_pos_iff_hasPrescribedTracePair {F E : Type*} [Field F] [Fintype F]
    [Field E] [Fintype E] [Algebra F E] (f : RatFunc E) (a b : F) :
    0 < countPairs F f a b (Nat.card E - 1) (Nat.card E - 1)
      (X ^ Module.finrank F E - 1) (X ^ Module.finrank F E - 1) ↔
      HasPrescribedTracePair F f a b := by
  classical
  rw [countPairs_def, Finset.card_pos, hasPrescribedTracePair_iff]
  constructor
  · rintro ⟨ε, hε⟩
    rcases (Finset.mem_filter.mp hε).2 with ⟨hnot, hm1, hg1, hm2, hg2, htra, htrb⟩
    rw [mem_exclSet, not_or, not_or] at hnot
    exact ⟨ε, isPrimitiveRoot_iff_isMFree.mpr hm1, (isNormalElement_iff_isGFree F).mpr hg1,
      hnot.2.2, isPrimitiveRoot_iff_isMFree.mpr hm2, (isNormalElement_iff_isGFree F).mpr hg2,
      htra, htrb⟩
  · rintro ⟨ε, hp1, hn1, hden, hp2, hn2, htra, htrb⟩
    have hm1 := isPrimitiveRoot_iff_isMFree.mp hp1
    have hm2 := isPrimitiveRoot_iff_isMFree.mp hp2
    have hε0 : ε ≠ 0 := (PaperLib.FiniteField.isMFree_iff.mp hm1).1
    have hfev0 : f.eval (RingHom.id E) ε ≠ 0 := (PaperLib.FiniteField.isMFree_iff.mp hm2).1
    have hnum0 : f.num.eval ε ≠ 0 := fun hn0 ↦ hfev0 (by simp [RatFunc.eval, hn0])
    refine ⟨ε, Finset.mem_filter.mpr ⟨Finset.mem_univ ε, ?_, hm1,
      (isNormalElement_iff_isGFree F).mp hn1, hm2,
      (isNormalElement_iff_isGFree F).mp hn2, htra, htrb⟩⟩
    rw [mem_exclSet]
    tauto

private lemma ite_six_and (P₁ P₂ P₃ P₄ P₅ P₆ : Prop)
    [Decidable (P₁ ∧ P₂ ∧ P₃ ∧ P₄ ∧ P₅ ∧ P₆)]
    [Decidable P₁] [Decidable P₂] [Decidable P₃]
    [Decidable P₄] [Decidable P₅] [Decidable P₆] :
    ((if P₁ ∧ P₂ ∧ P₃ ∧ P₄ ∧ P₅ ∧ P₆ then 1 else 0 : ℕ) : ℂ) =
      (if P₁ then (1 : ℂ) else 0) * (if P₃ then 1 else 0) *
        (if P₂ then 1 else 0) * (if P₄ then 1 else 0) *
        (if P₅ then 1 else 0) * (if P₆ then 1 else 0) := by
  split_ifs <;> simp_all

/-- Indicator-sum representation of `countPairs` over $\epsilon \in E \setminus S$. -/
theorem countPairs_eq_sum_indicators {F E : Type*} [Field F] [Fintype F]
    [Field E] [Fintype E] [DecidableEq E] [Algebra F E] (f : RatFunc E) (a b : F)
    {e₁ e₂ : ℕ} (he₁ : e₁ ∣ Nat.card E - 1) (he₂ : e₂ ∣ Nat.card E - 1)
    {g₁ g₂ : F[X]} (hg₁ : g₁ ∣ X ^ Module.finrank F E - 1)
    (hg₂ : g₂ ∣ X ^ Module.finrank F E - 1) :
    (countPairs F f a b e₁ e₂ g₁ g₂ : ℂ) =
      ∑ ε ∈ Finset.univ \ exclSet E f,
        eFreeChar E e₁ ε * eFreeChar E e₂ (f.eval (RingHom.id E) ε) *
          gFreeChar F g₁ ε * gFreeChar F g₂ (f.eval (RingHom.id E) ε) *
          traceChar F a ε * traceChar F b (f.eval (RingHom.id E) ε) := by
  classical
  have hcard : countPairs F f a b e₁ e₂ g₁ g₂ =
      ((Finset.univ \ exclSet E f).filter fun ε : E ↦
        PaperLib.FiniteField.IsMFree e₁ ε ∧
          PaperLib.FiniteField.IsGFree F g₁ ε ∧
          PaperLib.FiniteField.IsMFree e₂ (f.eval (RingHom.id E) ε) ∧
          PaperLib.FiniteField.IsGFree F g₂ (f.eval (RingHom.id E) ε) ∧
          Algebra.trace F E ε = a ∧ Algebra.trace F E (f.eval (RingHom.id E) ε) = b).card := by
    rw [countPairs_def]
    congr 1
    ext ε
    simp [Finset.mem_sdiff, Finset.mem_filter, and_assoc]
  rw [hcard, Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun ε hε ↦ ?_
  have hnot : ε ∉ exclSet E f := (Finset.mem_sdiff.mp hε).2
  rw [mem_exclSet, not_or, not_or] at hnot
  have hfev0 : f.eval (RingHom.id E) ε ≠ 0 := by
    rw [RatFunc.eval, eval₂_id, eval₂_id]
    exact div_ne_zero hnot.2.1 hnot.2.2
  rw [eFreeChar_eq_indicator he₁ hnot.1, eFreeChar_eq_indicator he₂ hfev0,
    gFreeChar_eq_indicator hg₁ ε, gFreeChar_eq_indicator hg₂ (f.eval (RingHom.id E) ε),
    traceChar_eq_indicator a ε, traceChar_eq_indicator b (f.eval (RingHom.id E) ε)]
  exact ite_six_and _ _ _ _ _ _

private lemma prod_four_sums {R β₁ β₂ β₃ β₄ : Type*} [CommSemiring R]
    (s₁ : Finset β₁) (s₂ : Finset β₂) (s₃ : Finset β₃) (s₄ : Finset β₄)
    (f₁ : β₁ → R) (f₂ : β₂ → R) (f₃ : β₃ → R) (f₄ : β₄ → R) :
    (∑ d₁ ∈ s₁, f₁ d₁) * (∑ d₂ ∈ s₂, f₂ d₂) * (∑ d₃ ∈ s₃, f₃ d₃) * (∑ d₄ ∈ s₄, f₄ d₄) =
      ∑ d₁ ∈ s₁, ∑ d₂ ∈ s₂, ∑ d₃ ∈ s₃, ∑ d₄ ∈ s₄, f₁ d₁ * f₂ d₂ * f₃ d₃ * f₄ d₄ := by
  have h12 : (∑ d₁ ∈ s₁, f₁ d₁) * (∑ d₂ ∈ s₂, f₂ d₂) =
      ∑ d₁ ∈ s₁, ∑ d₂ ∈ s₂, f₁ d₁ * f₂ d₂ := by rw [Finset.sum_mul_sum]
  have h123 : (∑ d₁ ∈ s₁, f₁ d₁) * (∑ d₂ ∈ s₂, f₂ d₂) * (∑ d₃ ∈ s₃, f₃ d₃) =
      ∑ d₁ ∈ s₁, ∑ d₂ ∈ s₂, ∑ d₃ ∈ s₃, f₁ d₁ * f₂ d₂ * f₃ d₃ := by
    rw [h12, Finset.sum_mul]
    exact Finset.sum_congr rfl fun d₁ _ ↦ by rw [Finset.sum_mul_sum]
  rw [h123, Finset.sum_mul]
  refine Finset.sum_congr rfl fun d₁ _ ↦ ?_
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun d₂ _ ↦ by rw [Finset.sum_mul_sum]

private lemma charExpansion_algebra {α β₁ β₂ β₃ β₄ γ₁ γ₂ γ₃ γ₄ δ₁ δ₂ : Type*}
    (s : Finset α) (s₁ : Finset β₁) (s₂ : Finset β₂) (s₃ : Finset β₃) (s₄ : Finset β₄)
    (t₁ : β₁ → Finset γ₁) (t₂ : β₂ → Finset γ₂) (t₃ : β₃ → Finset γ₃) (t₄ : β₄ → Finset γ₄)
    (u₁ : Finset δ₁) (u₂ : Finset δ₂)
    (th₁ th₂ th₃ th₄ q : ℂ)
    (m₁ : β₁ → ℂ) (m₂ : β₂ → ℂ) (m₃ : β₃ → ℂ) (m₄ : β₄ → ℂ)
    (ph₁ : β₁ → ℂ) (ph₂ : β₂ → ℂ) (ph₃ : β₃ → ℂ) (ph₄ : β₄ → ℂ)
    (a₁ : γ₁ → α → ℂ) (a₂ : γ₂ → α → ℂ) (a₃ : γ₃ → α → ℂ) (a₄ : γ₄ → α → ℂ)
    (b₁ : δ₁ → α → ℂ) (b₂ : δ₂ → α → ℂ) :
    (∑ x ∈ s,
      (th₁ * ∑ d₁ ∈ s₁, (m₁ d₁ / ph₁ d₁) * ∑ c₁ ∈ t₁ d₁, a₁ c₁ x) *
      (th₂ * ∑ d₂ ∈ s₂, (m₂ d₂ / ph₂ d₂) * ∑ c₂ ∈ t₂ d₂, a₂ c₂ x) *
      (th₃ * ∑ d₃ ∈ s₃, (m₃ d₃ / ph₃ d₃) * ∑ c₃ ∈ t₃ d₃, a₃ c₃ x) *
      (th₄ * ∑ d₄ ∈ s₄, (m₄ d₄ / ph₄ d₄) * ∑ c₄ ∈ t₄ d₄, a₄ c₄ x) *
      (q⁻¹ * ∑ e₁ ∈ u₁, b₁ e₁ x) *
      (q⁻¹ * ∑ e₂ ∈ u₂, b₂ e₂ x)) =
    ((th₁ * th₂ * th₃ * th₄ / q ^ 2) *
      ∑ d₁ ∈ s₁, ∑ d₂ ∈ s₂, ∑ d₃ ∈ s₃, ∑ d₄ ∈ s₄,
        ((m₁ d₁ * m₂ d₂ * m₃ d₃ * m₄ d₄) / (ph₁ d₁ * ph₂ d₂ * ph₃ d₃ * ph₄ d₄)) *
        ∑ c₁ ∈ t₁ d₁, ∑ c₂ ∈ t₂ d₂, ∑ c₃ ∈ t₃ d₃, ∑ c₄ ∈ t₄ d₄,
          ∑ x ∈ s,
            a₁ c₁ x * a₂ c₂ x * a₃ c₃ x * a₄ c₄ x *
              (∑ e₁ ∈ u₁, b₁ e₁ x) * (∑ e₂ ∈ u₂, b₂ e₂ x)) := by
  trans ((th₁ * th₂ * th₃ * th₄ / q ^ 2) *
    ∑ x ∈ s,
      (∑ d₁ ∈ s₁, (m₁ d₁ / ph₁ d₁) * ∑ c₁ ∈ t₁ d₁, a₁ c₁ x) *
      (∑ d₂ ∈ s₂, (m₂ d₂ / ph₂ d₂) * ∑ c₂ ∈ t₂ d₂, a₂ c₂ x) *
      (∑ d₃ ∈ s₃, (m₃ d₃ / ph₃ d₃) * ∑ c₃ ∈ t₃ d₃, a₃ c₃ x) *
      (∑ d₄ ∈ s₄, (m₄ d₄ / ph₄ d₄) * ∑ c₄ ∈ t₄ d₄, a₄ c₄ x) *
      (∑ e₁ ∈ u₁, b₁ e₁ x) * (∑ e₂ ∈ u₂, b₂ e₂ x))
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    simp only [div_eq_mul_inv, sq, mul_inv_rev]
    ring
  · congr 1
    have hstep : ∀ x : α,
        (∑ d₁ ∈ s₁, (m₁ d₁ / ph₁ d₁) * ∑ c₁ ∈ t₁ d₁, a₁ c₁ x) *
        (∑ d₂ ∈ s₂, (m₂ d₂ / ph₂ d₂) * ∑ c₂ ∈ t₂ d₂, a₂ c₂ x) *
        (∑ d₃ ∈ s₃, (m₃ d₃ / ph₃ d₃) * ∑ c₃ ∈ t₃ d₃, a₃ c₃ x) *
        (∑ d₄ ∈ s₄, (m₄ d₄ / ph₄ d₄) * ∑ c₄ ∈ t₄ d₄, a₄ c₄ x) *
        (∑ e₁ ∈ u₁, b₁ e₁ x) * (∑ e₂ ∈ u₂, b₂ e₂ x) =
        ∑ d₁ ∈ s₁, ∑ d₂ ∈ s₂, ∑ d₃ ∈ s₃, ∑ d₄ ∈ s₄,
          ((m₁ d₁ * m₂ d₂ * m₃ d₃ * m₄ d₄) / (ph₁ d₁ * ph₂ d₂ * ph₃ d₃ * ph₄ d₄)) *
          ∑ c₁ ∈ t₁ d₁, ∑ c₂ ∈ t₂ d₂, ∑ c₃ ∈ t₃ d₃, ∑ c₄ ∈ t₄ d₄,
            a₁ c₁ x * a₂ c₂ x * a₃ c₃ x * a₄ c₄ x *
              (∑ e₁ ∈ u₁, b₁ e₁ x) * (∑ e₂ ∈ u₂, b₂ e₂ x) := fun x ↦ by
      set U₁ := ∑ e₁ ∈ u₁, b₁ e₁ x
      set U₂ := ∑ e₂ ∈ u₂, b₂ e₂ x
      rw [mul_assoc (_ * _ * _ * _), prod_four_sums, Finset.sum_mul]
      refine Finset.sum_congr rfl fun d₁ _ ↦ ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun d₂ _ ↦ ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun d₃ _ ↦ ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun d₄ _ ↦ ?_
      have hr :
          ((m₁ d₁ / ph₁ d₁) * ∑ c₁ ∈ t₁ d₁, a₁ c₁ x) *
          ((m₂ d₂ / ph₂ d₂) * ∑ c₂ ∈ t₂ d₂, a₂ c₂ x) *
          ((m₃ d₃ / ph₃ d₃) * ∑ c₃ ∈ t₃ d₃, a₃ c₃ x) *
          ((m₄ d₄ / ph₄ d₄) * ∑ c₄ ∈ t₄ d₄, a₄ c₄ x) =
          ((m₁ d₁ * m₂ d₂ * m₃ d₃ * m₄ d₄) / (ph₁ d₁ * ph₂ d₂ * ph₃ d₃ * ph₄ d₄)) *
            ((∑ c₁ ∈ t₁ d₁, a₁ c₁ x) * (∑ c₂ ∈ t₂ d₂, a₂ c₂ x) *
             (∑ c₃ ∈ t₃ d₃, a₃ c₃ x) * (∑ c₄ ∈ t₄ d₄, a₄ c₄ x)) := by
        simp only [div_eq_mul_inv, mul_inv_rev]
        ring
      rw [hr, prod_four_sums, mul_assoc]
      congr 1
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun c₁ _ ↦ ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun c₂ _ ↦ ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun c₃ _ ↦ ?_
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun c₄ _ ↦ (mul_assoc _ U₁ U₂).symm
    simp_rw [hstep]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun d₁ _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun d₂ _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun d₃ _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun d₄ _ ↦ ?_
    simp_rw [← Finset.mul_sum]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c₁ _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c₂ _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c₃ _ ↦ ?_
    rw [Finset.sum_comm]

private lemma eFreeChar_eq_sum {E : Type*} [Field E] [Fintype E]
    (instM : Fintype (MulChar E ℂ)) (e : ℕ) (x : E) :
    eFreeChar E e x = (theta e : ℂ) * ∑ d ∈ e.divisors,
      ((ArithmeticFunction.moebius d : ℂ) / (d.totient : ℂ)) *
        ∑ χ : MulChar E ℂ with orderOf χ = d, mulCharExt χ x := by
  refine (eFreeChar_def E e x).trans ?_
  dsimp only
  refine congrArg₂ (· * ·) rfl (Finset.sum_congr rfl fun d _ ↦ congrArg₂ (· * ·) rfl ?_)
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext χ
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]

private lemma gFreeChar_eq_sum {F E : Type*} [Field F] [Fintype F] [DecidableEq F]
    [Field E] [Fintype E] [Algebra F E]
    (instA : Fintype (AddChar E ℂ)) (g : F[X]) (x : E) :
    gFreeChar F g x = (thetaPoly F g : ℂ) * ∑ h ∈ g.monicDivisors,
      ((polyMoebius h : ℂ) / (eulerTotient h : ℂ)) *
        ∑ ψ : AddChar E ℂ with charFqOrder F ψ = h, ψ x := by
  refine (gFreeChar_def F g x).trans ?_
  dsimp only
  refine congrArg₂ (· * ·) rfl (Finset.sum_congr rfl fun h _ ↦ congrArg₂ (· * ·) rfl ?_)
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext ψ
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]

private lemma traceChar_eq_sum {F E : Type*} [Field F] [Fintype F]
    [Field E] [Algebra F E] (instAF : Fintype (AddChar F ℂ)) (c : F) (x : E) :
    traceChar F c x =
      (Fintype.card F : ℂ)⁻¹ * ∑ ψ : AddChar F ℂ, ψ (Algebra.trace F E x - c) := by
  refine (traceChar_def F c x).trans ?_
  dsimp only
  refine congrArg₂ (· * ·) rfl (Finset.sum_congr ?_ fun _ _ ↦ rfl)
  ext ψ
  simp only [Finset.mem_univ]

private lemma charSum_eq_sum {F E : Type*} [Field F] [Fintype F]
    [Field E] [Fintype E] [DecidableEq E] [Algebra F E]
    (instAF : Fintype (AddChar F ℂ)) (f : RatFunc E) (a b : F)
    (χ₁ χ₂ : MulChar E ℂ) (ψ₁ ψ₂ : AddChar E ℂ) :
    (∑ ε ∈ Finset.univ \ exclSet E f,
      mulCharExt χ₁ ε * mulCharExt χ₂ (f.eval (RingHom.id E) ε) *
        ψ₁ ε * ψ₂ (f.eval (RingHom.id E) ε) *
        (∑ ψ : AddChar F ℂ, ψ (Algebra.trace F E ε - a)) *
        (∑ ψ' : AddChar F ℂ, ψ' (Algebra.trace F E (f.eval (RingHom.id E) ε) - b))) =
      charSum F f a b χ₁ χ₂ ψ₁ ψ₂ := by
  refine Eq.symm ((charSum_def F f a b χ₁ χ₂ ψ₁ ψ₂).trans ?_)
  dsimp only
  refine Finset.sum_congr (by ext ε; simp [Finset.mem_sdiff]) fun ε _ ↦ ?_
  refine congrArg₂ (· * ·) (congrArg₂ (· * ·) rfl ?_) ?_ <;>
    exact Finset.sum_congr (by ext ψ; simp only [Finset.mem_univ]) fun _ _ ↦ rfl

/-- Character-sum expansion of `countPairs` in terms of `charSum`. -/
theorem countPairs_eq_charExpansion {F E : Type*} [Field F] [Fintype F] [DecidableEq F]
    [Field E] [Fintype E] [Algebra F E] (f : RatFunc E) (a b : F)
    {e₁ e₂ : ℕ} (he₁ : e₁ ∣ Nat.card E - 1) (he₂ : e₂ ∣ Nat.card E - 1)
    {g₁ g₂ : F[X]} (hg₁ : g₁ ∣ X ^ Module.finrank F E - 1)
    (hg₂ : g₂ ∣ X ^ Module.finrank F E - 1) :
    let _ : Fintype (MulChar E ℂ) := Fintype.ofFinite _
    let _ : Fintype (AddChar E ℂ) := Fintype.ofFinite _
    (countPairs F f a b e₁ e₂ g₁ g₂ : ℂ) =
      ((theta e₁ : ℂ) * (theta e₂ : ℂ) * (thetaPoly F g₁ : ℂ) * (thetaPoly F g₂ : ℂ) /
        (Fintype.card F : ℂ) ^ 2) *
      ∑ d₁ ∈ e₁.divisors, ∑ d₂ ∈ e₂.divisors,
        ∑ h₁ ∈ g₁.monicDivisors, ∑ h₂ ∈ g₂.monicDivisors,
          (((ArithmeticFunction.moebius d₁ : ℂ) * (ArithmeticFunction.moebius d₂ : ℂ) *
            (polyMoebius h₁ : ℂ) * (polyMoebius h₂ : ℂ)) /
           ((d₁.totient : ℂ) * (d₂.totient : ℂ) *
            (eulerTotient h₁ : ℂ) * (eulerTotient h₂ : ℂ))) *
          ∑ χ₁ : MulChar E ℂ with orderOf χ₁ = d₁,
            ∑ χ₂ : MulChar E ℂ with orderOf χ₂ = d₂,
              ∑ ψ₁ : AddChar E ℂ with charFqOrder F ψ₁ = h₁,
                ∑ ψ₂ : AddChar E ℂ with charFqOrder F ψ₂ = h₂,
                  charSum F f a b χ₁ χ₂ ψ₁ ψ₂ := by
  intro instM instA
  let instAF : Fintype (AddChar F ℂ) := Fintype.ofFinite _
  let _ : DecidableEq E := Classical.decEq E
  refine (countPairs_eq_sum_indicators f a b he₁ he₂ hg₁ hg₂).trans ?_
  refine (Finset.sum_congr rfl fun ε _ ↦
    congrArg₂ (· * ·)
      (congrArg₂ (· * ·)
        (congrArg₂ (· * ·)
          (congrArg₂ (· * ·)
            (congrArg₂ (· * ·)
              (eFreeChar_eq_sum instM e₁ ε)
              (eFreeChar_eq_sum instM e₂ (f.eval (RingHom.id E) ε)))
            (gFreeChar_eq_sum instA g₁ ε))
          (gFreeChar_eq_sum instA g₂ (f.eval (RingHom.id E) ε)))
        (traceChar_eq_sum instAF a ε))
      (traceChar_eq_sum instAF b (f.eval (RingHom.id E) ε))).trans ?_
  refine (charExpansion_algebra
    (Finset.univ \ exclSet E f) e₁.divisors e₂.divisors g₁.monicDivisors g₂.monicDivisors
    (fun d₁ ↦ Finset.univ.filter fun χ₁ : MulChar E ℂ ↦ orderOf χ₁ = d₁)
    (fun d₂ ↦ Finset.univ.filter fun χ₂ : MulChar E ℂ ↦ orderOf χ₂ = d₂)
    (fun h₁ ↦ Finset.univ.filter fun ψ₁ : AddChar E ℂ ↦ charFqOrder F ψ₁ = h₁)
    (fun h₂ ↦ Finset.univ.filter fun ψ₂ : AddChar E ℂ ↦ charFqOrder F ψ₂ = h₂)
    (Finset.univ : Finset (AddChar F ℂ)) (Finset.univ : Finset (AddChar F ℂ))
    (theta e₁ : ℂ) (theta e₂ : ℂ) (thetaPoly F g₁ : ℂ) (thetaPoly F g₂ : ℂ) (Fintype.card F : ℂ)
    (fun d₁ ↦ (ArithmeticFunction.moebius d₁ : ℂ))
    (fun d₂ ↦ (ArithmeticFunction.moebius d₂ : ℂ))
    (fun h₁ ↦ (polyMoebius h₁ : ℂ))
    (fun h₂ ↦ (polyMoebius h₂ : ℂ))
    (fun d₁ ↦ (d₁.totient : ℂ))
    (fun d₂ ↦ (d₂.totient : ℂ))
    (fun h₁ ↦ (eulerTotient h₁ : ℂ))
    (fun h₂ ↦ (eulerTotient h₂ : ℂ))
    (fun χ₁ ε ↦ mulCharExt χ₁ ε)
    (fun χ₂ ε ↦ mulCharExt χ₂ (f.eval (RingHom.id E) ε))
    (fun ψ₁ ε ↦ ψ₁ ε)
    (fun ψ₂ ε ↦ ψ₂ (f.eval (RingHom.id E) ε))
    (fun ψ ε ↦ ψ (Algebra.trace F E ε - a))
    (fun ψ' ε ↦ ψ' (Algebra.trace F E (f.eval (RingHom.id E) ε) - b))).trans ?_
  refine congrArg₂ (· * ·) rfl (Finset.sum_congr rfl fun d₁ _ ↦ Finset.sum_congr rfl fun d₂ _ ↦
    Finset.sum_congr rfl fun h₁ _ ↦ Finset.sum_congr rfl fun h₂ _ ↦ congrArg₂ (· * ·) rfl
      (Finset.sum_congr rfl fun χ₁ _ ↦ Finset.sum_congr rfl fun χ₂ _ ↦
        Finset.sum_congr rfl fun ψ₁ _ ↦ Finset.sum_congr rfl fun ψ₂ _ ↦
          charSum_eq_sum instAF f a b χ₁ χ₂ ψ₁ ψ₂))

/-- Transitivity of canonical additive characters under relative trace:
$\bar{\psi}(\mathrm{Tr}_{E/F}(x)) = \widehat{\psi}(x)$. -/
theorem canonAddChar_trace_eq_canonExtAddChar (p : ℕ) [Fact p.Prime]
    {F E : Type*} [Field F] [Finite F] [CharP F p] [Field E] [Finite E] [CharP E p]
    [Algebra F E] (x : E) :
    canonAddChar p F (Algebra.trace F E x) = canonExtAddChar p E x := by
  let _ : IsScalarTower (ZMod p) F E := IsScalarTower.of_algebraMap_eq fun r ↦ by
    rcases ZMod.intCast_surjective r with ⟨k, rfl⟩
    simp
  have : FiniteDimensional (ZMod p) F := Module.Finite.of_finite
  have : FiniteDimensional F E := Module.Finite.of_finite
  rw [canonAddChar_def, canonExtAddChar_def, FiniteField.traceAddChar_apply,
    FiniteField.traceAddChar_apply, Algebra.trace_trace (R := ZMod p) (S := F) (T := E) x]

/-- Shifted character-sum identity expressing `charSum` in terms of
$F_1(X) = X^{m_1} f(X)^{m_2}$ and $F_2(X) = (u_1 + v_1) X + (u_2 + v_2) f(X)$. -/
theorem charSum_eq_traceShift (p : ℕ) [Fact p.Prime]
    {F E : Type*} [Field F] [Fintype F] [CharP F p]
    [Field E] [Fintype E] [DecidableEq E] [CharP E p] [Algebra F E]
    (f : RatFunc E) (a b : F) (χ₀ : MulChar E ℂ) (m₁ m₂ : ℕ) (v₁ v₂ : E) :
    charSum F f a b (χ₀ ^ m₁) (χ₀ ^ m₂)
        ((canonExtAddChar p E).mulShift v₁) ((canonExtAddChar p E).mulShift v₂) =
      ∑ u₁ : F, ∑ u₂ : F,
        canonAddChar p F (-u₁ * a - u₂ * b) *
          ∑ ε ∈ Finset.univ \ exclSet E f,
            χ₀ (ε ^ m₁ * (f.eval (RingHom.id E) ε) ^ m₂) *
              canonExtAddChar p E
                ((algebraMap F E u₁ + v₁) * ε +
                  (algebraMap F E u₂ + v₂) * f.eval (RingHom.id E) ε) := by
  classical
  let _ : Fintype (AddChar F ℂ) := Fintype.ofFinite _
  have hbij_F : ∀ z : F,
      (∑ ψ : AddChar F ℂ, ψ z) = ∑ u : F, canonAddChar p F (u * z) := by
    intro z
    refine (Finset.sum_nbij (fun u : F ↦ (canonAddChar p F).mulShift u) ?_ ?_ ?_ ?_).symm
    · intro _ _; exact Finset.mem_univ _
    · intro u₁ _ u₂ _ heq
      have hdiff : (FiniteField.traceAddChar p F).mulShift (u₁ - u₂) = 1 := by
        ext x
        have hev := DFunLike.congr_fun heq x
        simp only [canonAddChar_def, AddChar.mulShift_apply] at hev ⊢
        rw [sub_mul, sub_eq_add_neg, AddChar.map_add_eq_mul, AddChar.map_neg_eq_inv, hev,
          mul_inv_cancel₀ (by
            rw [← norm_ne_zero_iff, FiniteField.norm_traceAddChar]
            exact one_ne_zero), one_apply]
      exact sub_eq_zero.mp ((ExponentialSum.mulShift_traceAddChar_eq_one_iff p (u₁ - u₂)).mp hdiff)
    · intro ψ _
      obtain ⟨u, ⟨hu, _⟩, _⟩ := existsUnique_mulShift_canonAddChar p ψ
      exact ⟨u, Finset.mem_univ u, hu.symm⟩
    · intro _ _; rfl
  have hpow_unit : ∀ (m : ℕ) {x : E}, x ≠ 0 → (χ₀ ^ m) x = χ₀ (x ^ m) := by
    intro m x hx
    rcases eq_or_ne m 0 with rfl | hm0
    · rw [pow_zero, pow_zero, MulChar.one_apply (isUnit_iff_ne_zero.mpr hx), map_one]
    · rw [MulChar.pow_apply' χ₀ hm0, map_pow]
  rw [charSum_def]
  trans ∑ ε ∈ Finset.univ \ exclSet E f,
      ∑ u₁ : F, ∑ u₂ : F,
        canonAddChar p F (-u₁ * a - u₂ * b) *
          (χ₀ (ε ^ m₁ * (f.eval (RingHom.id E) ε) ^ m₂) *
            canonExtAddChar p E
              ((algebraMap F E u₁ + v₁) * ε +
                (algebraMap F E u₂ + v₂) * f.eval (RingHom.id E) ε))
  · refine Finset.sum_congr (by ext ε; simp [Finset.mem_sdiff]) fun ε hε ↦ ?_
    have hnot : ε ∉ exclSet E f := (Finset.mem_sdiff.mp hε).2
    rw [mem_exclSet, not_or, not_or] at hnot
    have hfev0 : f.eval (RingHom.id E) ε ≠ 0 := by
      rw [RatFunc.eval, eval₂_id, eval₂_id]
      exact div_ne_zero hnot.2.1 hnot.2.2
    rw [mulCharExt_of_ne_zero _ hnot.1, mulCharExt_of_ne_zero _ hfev0,
      hpow_unit m₁ hnot.1, hpow_unit m₂ hfev0, ← map_mul χ₀,
      hbij_F (Algebra.trace F E ε - a), hbij_F (Algebra.trace F E (f.eval (RingHom.id E) ε) - b)]
    simp_rw [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u₁ _ ↦ Finset.sum_congr rfl fun u₂ _ ↦ ?_
    have htr1 : canonAddChar p F (u₁ * (Algebra.trace F E ε - a)) =
        canonAddChar p F (-u₁ * a) * canonExtAddChar p E (algebraMap F E u₁ * ε) := by
      rw [mul_sub, show u₁ * Algebra.trace F E ε - u₁ * a = -u₁ * a + u₁ * Algebra.trace F E ε by
        ring, AddChar.map_add_eq_mul, ← smul_eq_mul u₁ (Algebra.trace F E ε), ← LinearMap.map_smul,
        Algebra.smul_def, canonAddChar_trace_eq_canonExtAddChar]
    have htr2 : canonAddChar p F (u₂ * (Algebra.trace F E (f.eval (RingHom.id E) ε) - b)) =
        canonAddChar p F (-u₂ * b) *
          canonExtAddChar p E (algebraMap F E u₂ * f.eval (RingHom.id E) ε) := by
      rw [mul_sub, show u₂ * Algebra.trace F E (f.eval (RingHom.id E) ε) - u₂ * b =
          -u₂ * b + u₂ * Algebra.trace F E (f.eval (RingHom.id E) ε) by ring,
        AddChar.map_add_eq_mul, ← smul_eq_mul u₂ (Algebra.trace F E (f.eval (RingHom.id E) ε)),
        ← LinearMap.map_smul, Algebra.smul_def, canonAddChar_trace_eq_canonExtAddChar]
    rw [htr1, htr2, AddChar.mulShift_apply, AddChar.mulShift_apply,
      show -u₁ * a - u₂ * b = -u₁ * a + (-u₂ * b) by ring, AddChar.map_add_eq_mul,
      show (algebraMap F E u₁ + v₁) * ε + (algebraMap F E u₂ + v₂) * f.eval (RingHom.id E) ε =
        (v₁ * ε + algebraMap F E u₁ * ε) +
          (v₂ * f.eval (RingHom.id E) ε + algebraMap F E u₂ * f.eval (RingHom.id E) ε) by ring,
      AddChar.map_add_eq_mul, AddChar.map_add_eq_mul, AddChar.map_add_eq_mul]
    ring
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u₁ _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u₂ _ ↦ ?_
    rw [Finset.mul_sum]

end ExpansionIdentities

/-! ### 2. $F$-Order of $\widehat{\psi}$ and Case III Multiplicative Implication -/

section CaseAnalysisValid

private lemma exists_monic_irred_fac {E : Type*} [Field E] [DecidableEq E] {f : E[X]}
    (hf_ne : f ≠ 0) :
    ∃ (S : Finset E[X]) (m : E[X] → ℕ),
      (∀ π ∈ S, π.Monic ∧ Irreducible π ∧ 1 ≤ m π ∧
        m π = (UniqueFactorizationMonoid.normalizedFactors f).count π) ∧
      f = C f.leadingCoeff * (∏ π ∈ S, π ^ m π) := by
  have hlc : f.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hf_ne
  set nf := UniqueFactorizationMonoid.normalizedFactors f
  set S : Finset E[X] := nf.toFinset
  let m : E[X] → ℕ := fun π ↦ nf.count π
  have hS_mem : ∀ π ∈ S, π.Monic ∧ Irreducible π ∧ 1 ≤ m π ∧ m π = nf.count π := fun π hπ ↦ by
    have hnf := Multiset.mem_toFinset.mp hπ
    obtain ⟨hirr, hmon, _⟩ := (Polynomial.mem_normalizedFactors_iff hf_ne).mp hnf
    exact ⟨hmon, hirr, Multiset.count_pos.mpr hnf, rfl⟩
  have hprod_S : ∏ π ∈ S, π ^ m π = nf.prod := by
    conv_rhs => rw [← Multiset.toFinset_sum_count_nsmul_eq nf]
    rw [Multiset.prod_sum]
    exact Finset.prod_congr rfl fun π _ ↦ by rw [Multiset.prod_nsmul, Multiset.prod_singleton]
  have hprod_mon : (∏ π ∈ S, π ^ m π).Monic :=
    monic_prod_of_monic S _ fun π hπ ↦ (hS_mem π hπ).1.pow _
  have hf₀_mon : (C f.leadingCoeff⁻¹ * f).Monic := by
    rw [Monic, leadingCoeff_mul, leadingCoeff_C, inv_mul_cancel₀ hlc]
  have hu : IsUnit (C f.leadingCoeff⁻¹ : E[X]) :=
    isUnit_C.mpr (isUnit_iff_ne_zero.mpr (inv_ne_zero hlc))
  have heq := eq_of_monic_of_associated hprod_mon hf₀_mon
    ((Associated.of_eq hprod_S).trans
      ((UniqueFactorizationMonoid.prod_normalizedFactors hf_ne).trans
        (associated_unit_mul_left f _ hu).symm))
  refine ⟨S, m, hS_mem, ?_⟩
  rw [heq, ← mul_assoc, ← C_mul, mul_inv_cancel₀ hlc, C_1, one_mul]

/-- For every nonzero $u \in F$, the additive character
$\beta \mapsto \widehat{\psi}(u \beta)$ on $E$ has $F$-order equal to $X - 1$ (independent of the
extension degree $[E : F]$). -/
theorem charFqOrder_canonExtAddChar_mulShift (p : ℕ) [Fact p.Prime]
    {F E : Type*} [Field F] [Fintype F] [CharP F p]
    [Field E] [Finite E] [CharP E p] [Algebra F E] {u : F} (hu : u ≠ 0) :
    charFqOrder F ((canonExtAddChar p E).mulShift (algebraMap F E u)) = X - 1 := by
  have : FiniteDimensional F E := Module.Finite.of_finite
  set ψ := (canonExtAddChar p E).mulShift (algebraMap F E u)
  have huE : algebraMap F E u ≠ 0 := fun h0 ↦
    hu ((RingHom.injective (algebraMap F E)) (h0.trans (map_zero _).symm))
  have hψ_ne : ψ ≠ 1 := fun h1 ↦
    huE ((ExponentialSum.mulShift_traceAddChar_eq_one_iff p (algebraMap F E u)).mp
      (by simpa [ψ, canonExtAddChar_def] using h1))
  have hdvd : charFqOrder F ψ ∣ X - 1 := by
    rw [charFqOrder_dvd_iff]
    intro β
    set γ := Polynomial.aeval (FiniteField.frobeniusLinearMap F E) (X - 1 : F[X]) β
    have htr_γ : Algebra.trace F E γ = 0 := by
      apply RingHom.injective (algebraMap F E)
      rw [map_zero, ← FiniteField.aeval_frobeniusLinearMap_tracePoly_eq_algebraMap_trace,
        ← mul_apply_eq_comp, ← map_mul, mul_comm, Polynomial.X_sub_one_mul_tracePoly,
        ← FiniteField.minpoly_frobeniusLinearMap F E, minpoly.aeval, LinearMap.zero_apply]
    change canonExtAddChar p E (algebraMap F E u * γ) = 1
    rw [← Algebra.smul_def, ← canonAddChar_trace_eq_canonExtAddChar p (F := F),
      LinearMap.map_smul, htr_γ, smul_zero, AddChar.map_zero_eq_one]
  have hmon : (charFqOrder F ψ).Monic := charFqOrder_monic F ψ
  have hirr : Irreducible (X - 1 : F[X]) := by simpa using irreducible_X_sub_C (1 : F)
  rcases hirr.dvd_iff.mp hdvd with hunit | hassoc
  · exact absurd (charFqOrder_eq_one_iff.mp (hmon.eq_one_of_isUnit hunit)) hψ_ne
  · exact eq_of_monic_of_associated hmon (by simpa using monic_X_sub_C (1 : F)) hassoc.symm

/-- Case III multiplicative implication: if $f \in \mathcal{R}_{|E|}^n$, $\chi_0$ has order
$N = |E| - 1$, $\chi_1 = \chi_0^{m_1}$ has order $d_1$, $\chi_2 = \chi_0^{m_2}$ has order $d_2$,
and $X^{m_1} f(X)^{m_2} = C(\beta) h(X)^N$ in $E(X)$, then $d_1 = 1$ and $d_2 = 1$. -/
theorem caseIII_F1_pow_implies_d_eq_one {E : Type*} [Field E] [Finite E]
    {n : ℕ} {f : RatFunc E} (hf : InRqm n f)
    {χ₀ : MulChar E ℂ} (hord₀ : orderOf χ₀ = Nat.card E - 1)
    {m₁ m₂ d₁ d₂ : ℕ} (hd₁ : orderOf (χ₀ ^ m₁) = d₁) (hd₂ : orderOf (χ₀ ^ m₂) = d₂)
    {β : E} {h : RatFunc E}
    (hF₁ : (RatFunc.X : RatFunc E) ^ m₁ * f ^ m₂ = RatFunc.C β * h ^ (Nat.card E - 1)) :
    d₁ = 1 ∧ d₂ = 1 := by
  classical
  set N := Nat.card E - 1
  have hN_pos : 0 < N := Nat.sub_pos_of_lt Finite.one_lt_card
  have hf_ne : f ≠ 0 := hf.ne_zero
  have hnum_ne : f.num ≠ 0 := hf.num_ne_zero
  have hden_ne : f.denom ≠ 0 := RatFunc.denom_ne_zero f
  have hX_ne : (RatFunc.X : RatFunc E) ≠ 0 := by
    rw [← RatFunc.algebraMap_X]; exact RatFunc.algebraMap_ne_zero X_ne_zero
  have hlhs_ne : (RatFunc.X : RatFunc E) ^ m₁ * f ^ m₂ ≠ 0 :=
    mul_ne_zero (pow_ne_zero m₁ hX_ne) (pow_ne_zero m₂ hf_ne)
  have hβ_ne : β ≠ 0 := fun h0 ↦ hlhs_ne (by simp [hF₁, h0])
  have hh_ne : h ≠ 0 := fun h0 ↦ hlhs_ne (by simp [hF₁, h0, zero_pow hN_pos.ne'])
  have hpol_F₁ : X ^ m₁ * f.num ^ m₂ * h.denom ^ N =
      C β * h.num ^ N * f.denom ^ m₂ := by
    have h1 : algebraMap E[X] (RatFunc E) (X ^ m₁ * f.num ^ m₂) /
        algebraMap E[X] (RatFunc E) (f.denom ^ m₂) =
        algebraMap E[X] (RatFunc E) (C β * h.num ^ N) /
          algebraMap E[X] (RatFunc E) (h.denom ^ N) := by
      have hf_rat := (RatFunc.num_div_denom f).symm
      have hh_rat := (RatFunc.num_div_denom h).symm
      simp only [map_mul, map_pow, RatFunc.algebraMap_X, RatFunc.algebraMap_C]
      rw [← mul_div_assoc', ← div_pow, ← hf_rat, hF₁, ← mul_div_assoc', ← div_pow, ← hh_rat]
    have hfd0 : algebraMap E[X] (RatFunc E) (f.denom ^ m₂) ≠ 0 :=
      RatFunc.algebraMap_ne_zero (pow_ne_zero m₂ hden_ne)
    have hhd0 : algebraMap E[X] (RatFunc E) (h.denom ^ N) ≠ 0 :=
      RatFunc.algebraMap_ne_zero (pow_ne_zero N (RatFunc.denom_ne_zero h))
    rw [div_eq_div_iff hfd0 hhd0, ← map_mul, ← map_mul] at h1
    exact IsFractionRing.injective E[X] (RatFunc E) h1
  have hd₂_eq : d₂ = 1 := by
    by_contra hd₂_ne1
    have hg_pos : 0 < Nat.gcd N m₂ := Nat.gcd_pos_of_pos_left m₂ hN_pos
    have hd₂_ord : N / Nat.gcd N m₂ = d₂ := by
      rw [← hd₂, orderOf_pow' χ₀ (by
        intro hm2_0; subst hm2_0
        rw [pow_zero, orderOf_one] at hd₂
        exact hd₂_ne1 hd₂.symm), hord₀]
    have hd₂_dvd_N : d₂ ∣ N := ⟨Nat.gcd N m₂, by
      rw [← hd₂_ord]; exact (Nat.div_mul_cancel (Nat.gcd_dvd_left N m₂)).symm⟩
    have hcop_q : Nat.Coprime d₂ (m₂ / Nat.gcd N m₂) := by
      rw [← hd₂_ord]
      exact Nat.coprime_div_gcd_div_gcd hg_pos
    obtain ⟨Sn, mn, hSn, hnum_fac⟩ := exists_monic_irred_fac hnum_ne
    obtain ⟨Sd, md, hSd, hden_fac⟩ := exists_monic_irred_fac hden_ne
    have hden_fac' : f.denom = ∏ π ∈ Sd, π ^ md π := by
      simpa [(RatFunc.monic_denom f).leadingCoeff] using hden_fac
    have hmult_dvd : ∀ {π : E[X]}, π.Monic → Irreducible π → π ≠ X →
        (π ∈ Sn → d₂ ∣ mn π) ∧ (π ∈ Sd → d₂ ∣ md π) := by
      intro π hπm hπi hπX
      have hπ_nX : ¬ π ∣ X := fun hdvd ↦
        hπX (eq_of_monic_of_associated hπm monic_X (hπi.associated_of_dvd irreducible_X hdvd))
      have hπ_nC : ¬ π ∣ C β := fun hdvd ↦
        hπi.not_isUnit (isUnit_of_dvd_unit hdvd (isUnit_C.mpr (Ne.isUnit hβ_ne)))
      constructor
      · intro hπn
        have hπ_fnum : π ∣ f.num := by
          rw [hnum_fac]
          exact dvd_mul_of_dvd_right
            ((pow_one π ▸ pow_dvd_pow π (hSn π hπn).2.2.1).trans (Finset.dvd_prod_of_mem _ hπn)) _
        have hπ_nfden : ¬ π ∣ f.denom := fun hd ↦
          hπi.not_isUnit ((RatFunc.isCoprime_num_denom f).isUnit_of_dvd' hπ_fnum hd)
        have hπ_nhden : ¬ π ∣ h.denom := fun hd ↦ by
          have hdvd_rhs : π ∣ C β * h.num ^ N * f.denom ^ m₂ := by
            rw [← hpol_F₁]
            exact dvd_mul_of_dvd_right ((pow_one π ▸ pow_dvd_pow π hN_pos).trans
              (pow_dvd_pow_of_dvd hd N)) _
          rcases hπi.prime.dvd_or_dvd hdvd_rhs with h1 | hfd
          · rcases hπi.prime.dvd_or_dvd h1 with hC | hhn
            · exact hπ_nC hC
            · exact hπi.not_isUnit ((RatFunc.isCoprime_num_denom h).isUnit_of_dvd'
                (hπi.prime.dvd_of_dvd_pow hhn) hd)
          · exact hπ_nfden (hπi.prime.dvd_of_dvd_pow hfd)
        have hcnt := congrArg
          (fun P : E[X] ↦ (UniqueFactorizationMonoid.normalizedFactors P).count π)
          hpol_F₁
        have hlhs_ne' : X ^ m₁ * f.num ^ m₂ * h.denom ^ N ≠ 0 :=
          mul_ne_zero (mul_ne_zero (pow_ne_zero m₁ X_ne_zero) (pow_ne_zero m₂ hnum_ne))
            (pow_ne_zero N (RatFunc.denom_ne_zero h))
        have hc_Xm : (UniqueFactorizationMonoid.normalizedFactors (X ^ m₁ : E[X])).count π = 0 :=
          Multiset.count_eq_zero.mpr fun hmem ↦ hπ_nX (hπi.prime.dvd_of_dvd_pow
            ((Polynomial.mem_normalizedFactors_iff (pow_ne_zero m₁ X_ne_zero)).mp hmem).2.2)
        have hc_hd : (UniqueFactorizationMonoid.normalizedFactors (h.denom ^ N)).count π = 0 :=
          Multiset.count_eq_zero.mpr fun hmem ↦ hπ_nhden (hπi.prime.dvd_of_dvd_pow
            ((Polynomial.mem_normalizedFactors_iff
              (pow_ne_zero N (RatFunc.denom_ne_zero h))).mp hmem).2.2)
        have hc_C : (UniqueFactorizationMonoid.normalizedFactors (C β)).count π = 0 :=
          Multiset.count_eq_zero.mpr fun hmem ↦ hπ_nC
            ((Polynomial.mem_normalizedFactors_iff (C_ne_zero.mpr hβ_ne)).mp hmem).2.2
        have hc_fd : (UniqueFactorizationMonoid.normalizedFactors (f.denom ^ m₂)).count π = 0 :=
          Multiset.count_eq_zero.mpr fun hmem ↦ hπ_nfden (hπi.prime.dvd_of_dvd_pow
            ((Polynomial.mem_normalizedFactors_iff (pow_ne_zero m₂ hden_ne)).mp hmem).2.2)
        rw [UniqueFactorizationMonoid.normalizedFactors_mul
            (mul_ne_zero (pow_ne_zero m₁ X_ne_zero) (pow_ne_zero m₂ hnum_ne))
            (pow_ne_zero N (RatFunc.denom_ne_zero h)),
          UniqueFactorizationMonoid.normalizedFactors_mul
            (pow_ne_zero m₁ X_ne_zero) (pow_ne_zero m₂ hnum_ne),
          Multiset.count_add, Multiset.count_add, hc_Xm, hc_hd, zero_add, add_zero,
          UniqueFactorizationMonoid.normalizedFactors_pow, Multiset.count_nsmul] at hcnt
        have hhn_ne : h.num ≠ 0 := RatFunc.num_ne_zero hh_ne
        rw [UniqueFactorizationMonoid.normalizedFactors_mul
            (mul_ne_zero (C_ne_zero.mpr hβ_ne) (pow_ne_zero N hhn_ne)) (pow_ne_zero m₂ hden_ne),
          UniqueFactorizationMonoid.normalizedFactors_mul
            (C_ne_zero.mpr hβ_ne) (pow_ne_zero N hhn_ne),
          Multiset.count_add, Multiset.count_add, hc_C, hc_fd, zero_add, add_zero,
          UniqueFactorizationMonoid.normalizedFactors_pow, Multiset.count_nsmul,
          ← (hSn π hπn).2.2.2] at hcnt
        set k_hn := (UniqueFactorizationMonoid.normalizedFactors h.num).count π
        have hN_eq : N = Nat.gcd N m₂ * d₂ := by
          rw [← hd₂_ord, Nat.mul_div_cancel' (Nat.gcd_dvd_left N m₂)]
        have hm2_eq : m₂ = Nat.gcd N m₂ * (m₂ / Nat.gcd N m₂) :=
          (Nat.mul_div_cancel' (Nat.gcd_dvd_right N m₂)).symm
        have hdiv : (m₂ / Nat.gcd N m₂) * mn π = d₂ * k_hn :=
          Nat.mul_left_cancel hg_pos (by linear_combination hcnt + k_hn * hN_eq - mn π * hm2_eq)
        exact hcop_q.dvd_of_dvd_mul_left ⟨k_hn, hdiv⟩
      · intro hπd
        have hπ_fden : π ∣ f.denom := by
          rw [hden_fac']
          exact (pow_one π ▸ pow_dvd_pow π (hSd π hπd).2.2.1).trans (Finset.dvd_prod_of_mem _ hπd)
        have hπ_nfnum : ¬ π ∣ f.num := fun hn ↦
          hπi.not_isUnit ((RatFunc.isCoprime_num_denom f).isUnit_of_dvd' hn hπ_fden)
        have hm2_pos : 0 < m₂ := Nat.pos_of_ne_zero fun hm2_0 ↦ by
          subst hm2_0; rw [pow_zero, orderOf_one] at hd₂; exact hd₂_ne1 hd₂.symm
        have hπ_nhnum : ¬ π ∣ h.num := fun hn ↦ by
          have hdvd_lhs : π ∣ X ^ m₁ * f.num ^ m₂ * h.denom ^ N := by
            rw [hpol_F₁]
            exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right
              ((pow_one π ▸ pow_dvd_pow π hN_pos).trans (pow_dvd_pow_of_dvd hn N)) _) _
          rcases hπi.prime.dvd_or_dvd hdvd_lhs with h1 | hhd
          · rcases hπi.prime.dvd_or_dvd h1 with hX | hfn
            · exact hπ_nX (hπi.prime.dvd_of_dvd_pow hX)
            · exact hπ_nfnum (hπi.prime.dvd_of_dvd_pow hfn)
          · exact hπi.not_isUnit ((RatFunc.isCoprime_num_denom h).isUnit_of_dvd' hn
              (hπi.prime.dvd_of_dvd_pow hhd))
        have hcnt := congrArg
          (fun P : E[X] ↦ (UniqueFactorizationMonoid.normalizedFactors P).count π)
          hpol_F₁
        have hhn_ne : h.num ≠ 0 := RatFunc.num_ne_zero hh_ne
        have hc_Xm : (UniqueFactorizationMonoid.normalizedFactors (X ^ m₁ : E[X])).count π = 0 :=
          Multiset.count_eq_zero.mpr fun hmem ↦ hπ_nX (hπi.prime.dvd_of_dvd_pow
            ((Polynomial.mem_normalizedFactors_iff (pow_ne_zero m₁ X_ne_zero)).mp hmem).2.2)
        have hc_fn : (UniqueFactorizationMonoid.normalizedFactors (f.num ^ m₂)).count π = 0 :=
          Multiset.count_eq_zero.mpr fun hmem ↦ hπ_nfnum (hπi.prime.dvd_of_dvd_pow
            ((Polynomial.mem_normalizedFactors_iff (pow_ne_zero m₂ hnum_ne)).mp hmem).2.2)
        have hc_C : (UniqueFactorizationMonoid.normalizedFactors (C β)).count π = 0 :=
          Multiset.count_eq_zero.mpr fun hmem ↦ hπ_nC
            ((Polynomial.mem_normalizedFactors_iff (C_ne_zero.mpr hβ_ne)).mp hmem).2.2
        have hc_hn : (UniqueFactorizationMonoid.normalizedFactors (h.num ^ N)).count π = 0 :=
          Multiset.count_eq_zero.mpr fun hmem ↦ hπ_nhnum (hπi.prime.dvd_of_dvd_pow
            ((Polynomial.mem_normalizedFactors_iff (pow_ne_zero N hhn_ne)).mp hmem).2.2)
        rw [UniqueFactorizationMonoid.normalizedFactors_mul
            (mul_ne_zero (pow_ne_zero m₁ X_ne_zero) (pow_ne_zero m₂ hnum_ne))
            (pow_ne_zero N (RatFunc.denom_ne_zero h)),
          UniqueFactorizationMonoid.normalizedFactors_mul
            (pow_ne_zero m₁ X_ne_zero) (pow_ne_zero m₂ hnum_ne),
          Multiset.count_add, Multiset.count_add, hc_Xm, hc_fn, zero_add, zero_add,
          UniqueFactorizationMonoid.normalizedFactors_pow, Multiset.count_nsmul] at hcnt
        rw [UniqueFactorizationMonoid.normalizedFactors_mul
            (mul_ne_zero (C_ne_zero.mpr hβ_ne) (pow_ne_zero N hhn_ne)) (pow_ne_zero m₂ hden_ne),
          UniqueFactorizationMonoid.normalizedFactors_mul
            (C_ne_zero.mpr hβ_ne) (pow_ne_zero N hhn_ne),
          Multiset.count_add, Multiset.count_add, hc_C, hc_hn, zero_add, zero_add,
          UniqueFactorizationMonoid.normalizedFactors_pow, Multiset.count_nsmul,
          ← (hSd π hπd).2.2.2] at hcnt
        set k_hd := (UniqueFactorizationMonoid.normalizedFactors h.denom).count π
        have hN_eq : N = Nat.gcd N m₂ * d₂ := by
          rw [← hd₂_ord, Nat.mul_div_cancel' (Nat.gcd_dvd_left N m₂)]
        have hm2_eq : m₂ = Nat.gcd N m₂ * (m₂ / Nat.gcd N m₂) :=
          (Nat.mul_div_cancel' (Nat.gcd_dvd_right N m₂)).symm
        have hdiv : d₂ * k_hd = (m₂ / Nat.gcd N m₂) * md π :=
          Nat.mul_left_cancel hg_pos (by linear_combination hcnt - k_hd * hN_eq + md π * hm2_eq)
        exact hcop_q.dvd_of_dvd_mul_left ⟨k_hd, hdiv.symm⟩
    set Sn' := Sn.filter (· ≠ X)
    set Sd' := Sd.filter (· ≠ X)
    set aX : ℕ := if X ∈ Sn then mn X else 0
    set bX : ℕ := if X ∈ Sd then md X else 0
    set A : E[X] := ∏ π ∈ Sn', π ^ (mn π / d₂)
    set B : E[X] := ∏ π ∈ Sd', π ^ (md π / d₂)
    have hnum_split : f.num = C f.num.leadingCoeff * X ^ aX * A ^ d₂ := by
      have hA_pow : A ^ d₂ = ∏ π ∈ Sn', π ^ mn π := by
        rw [← Finset.prod_pow]
        refine Finset.prod_congr rfl fun π hπ ↦ ?_
        obtain ⟨hπn, hπX⟩ := Finset.mem_filter.mp hπ
        rw [← pow_mul, Nat.div_mul_cancel
          ((hmult_dvd (hSn π hπn).1 (hSn π hπn).2.1 hπX).1 hπn)]
      have hX_part : (∏ π ∈ Sn.filter (¬ · ≠ X), π ^ mn π) = X ^ aX := by
        by_cases hX : X ∈ Sn
        · have heq : Sn.filter (¬ · ≠ X) = {X} := by
            ext q; simp only [Finset.mem_filter, not_not, Finset.mem_singleton]
            exact ⟨fun h ↦ h.2, fun h ↦ ⟨h ▸ hX, h⟩⟩
          rw [heq, Finset.prod_singleton]; simp [aX, hX]
        · have heq : Sn.filter (¬ · ≠ X) = ∅ := by
            ext q; simp only [Finset.mem_filter, not_not, Finset.notMem_empty, iff_false]
            rintro ⟨hq, rfl⟩; exact hX hq
          rw [heq, Finset.prod_empty]; simp [aX, hX]
      conv_lhs => rw [hnum_fac, ← Finset.prod_filter_mul_prod_filter_not Sn (· ≠ X)]
      rw [hA_pow, hX_part]
      ring
    have hden_split : f.denom = X ^ bX * B ^ d₂ := by
      have hB_pow : B ^ d₂ = ∏ π ∈ Sd', π ^ md π := by
        rw [← Finset.prod_pow]
        refine Finset.prod_congr rfl fun π hπ ↦ ?_
        obtain ⟨hπd, hπX⟩ := Finset.mem_filter.mp hπ
        rw [← pow_mul, Nat.div_mul_cancel
          ((hmult_dvd (hSd π hπd).1 (hSd π hπd).2.1 hπX).2 hπd)]
      have hX_part : (∏ π ∈ Sd.filter (¬ · ≠ X), π ^ md π) = X ^ bX := by
        by_cases hX : X ∈ Sd
        · have heq : Sd.filter (¬ · ≠ X) = {X} := by
            ext q; simp only [Finset.mem_filter, not_not, Finset.mem_singleton]
            exact ⟨fun h ↦ h.2, fun h ↦ ⟨h ▸ hX, h⟩⟩
          rw [heq, Finset.prod_singleton]; simp [bX, hX]
        · have heq : Sd.filter (¬ · ≠ X) = ∅ := by
            ext q; simp only [Finset.mem_filter, not_not, Finset.notMem_empty, iff_false]
            rintro ⟨hq, rfl⟩; exact hX hq
          rw [heq, Finset.prod_empty]; simp [bX, hX]
      conv_lhs => rw [hden_fac', ← Finset.prod_filter_mul_prod_filter_not Sd (· ≠ X)]
      rw [hB_pow, hX_part, mul_comm]
    have hB_mon : B.Monic :=
      monic_prod_of_monic Sd' _ fun π hπ ↦ (hSd π (Finset.mem_filter.mp hπ).1).1.pow _
    have hB0 : algebraMap E[X] (RatFunc E) B ≠ 0 := RatFunc.algebraMap_ne_zero hB_mon.ne_zero
    have hXb0 : (RatFunc.X : RatFunc E) ^ bX ≠ 0 := pow_ne_zero bX hX_ne
    let c₀ : Eˣ := Units.mk0 f.num.leadingCoeff (leadingCoeff_ne_zero.mpr hnum_ne)
    let g_rat : RatFunc E := algebraMap E[X] (RatFunc E) A / algebraMap E[X] (RatFunc E) B
    refine (inRqm_iff.mp hf).2.1 c₀ ((aX : ℤ) - (bX : ℤ)) g_rat d₂ hd₂_dvd_N hd₂_ne1 ?_
    rw [← RatFunc.num_div_denom f, hnum_split, hden_split]
    simp only [c₀, g_rat, Units.val_mk0, map_mul, map_pow, RatFunc.algebraMap_C,
      RatFunc.algebraMap_X, zpow_sub₀ hX_ne, zpow_natCast, div_pow]
    field_simp [hB0, hXb0]
  have hm₂_dvd : N ∣ m₂ := by
    rw [← hord₀]
    exact orderOf_dvd_of_pow_eq_one (orderOf_eq_one_iff.mp (hd₂.trans hd₂_eq))
  obtain ⟨r₂, hr₂⟩ := hm₂_dvd
  set u : RatFunc E := h / f ^ r₂
  have hu_ne : u ≠ 0 := div_ne_zero hh_ne (pow_ne_zero r₂ hf_ne)
  have hX_pow_eq : (RatFunc.X : RatFunc E) ^ m₁ = RatFunc.C β * u ^ N := by
    have hf_r2 : (f ^ r₂) ^ N ≠ 0 := pow_ne_zero N (pow_ne_zero r₂ hf_ne)
    have hf_m2 : f ^ m₂ = (f ^ r₂) ^ N := by rw [hr₂, mul_comm, pow_mul]
    dsimp only [u]
    rw [div_pow, mul_div_assoc', eq_div_iff hf_r2, ← hf_m2, hF₁]
  have hpol_u : X ^ m₁ * u.denom ^ N = C β * u.num ^ N := by
    have hu_rat := (RatFunc.num_div_denom u).symm
    have hud0 : algebraMap E[X] (RatFunc E) (u.denom ^ N) ≠ 0 :=
      RatFunc.algebraMap_ne_zero (pow_ne_zero N (RatFunc.denom_ne_zero u))
    have h1 : algebraMap E[X] (RatFunc E) (X ^ m₁) =
        algebraMap E[X] (RatFunc E) (C β * u.num ^ N) /
          algebraMap E[X] (RatFunc E) (u.denom ^ N) := by
      simp only [map_mul, map_pow, RatFunc.algebraMap_X, RatFunc.algebraMap_C]
      rw [← mul_div_assoc', ← div_pow, ← hu_rat, ← hX_pow_eq]
    rw [eq_div_iff hud0, ← map_mul] at h1
    exact IsFractionRing.injective E[X] (RatFunc E) h1
  have hdeg_u := congrArg Polynomial.natDegree hpol_u
  have hud_ne : u.denom ≠ 0 := RatFunc.denom_ne_zero u
  rw [natDegree_mul (pow_ne_zero m₁ X_ne_zero) (pow_ne_zero N hud_ne), natDegree_X_pow,
    natDegree_pow, natDegree_C_mul hβ_ne, natDegree_pow] at hdeg_u
  have hm₁_dvd : N ∣ m₁ := ⟨u.num.natDegree - u.denom.natDegree, by rw [Nat.mul_sub]; omega⟩
  have hχ₁_one : χ₀ ^ m₁ = 1 := by
    obtain ⟨r₁, hr₁⟩ := hm₁_dvd
    rw [hr₁, pow_mul, ← hord₀, pow_orderOf_eq_one, one_pow]
  exact ⟨hd₁.symm.trans (orderOf_eq_one_iff.mpr hχ₁_one), hd₂_eq⟩

end CaseAnalysisValid

/-! ### 3. Refutations of Case II, the Summary Character-Sum Bound, and `\ref{suff}` -/

section CaseIIRefutations

/-- Refutes the Section 3 assertion that the $F$-order of $\widehat{\psi}$ is $X^m - 1$ for
extensions of degree $m \ge 2$. -/
theorem not_fqOrder_canonExtAddChar_eq_X_pow_sub_one :
    ¬ (∀ (p : ℕ) [Fact p.Prime] (F : Type) [Field F] [Fintype F] [CharP F p]
        (E : Type) [Field E] [Fintype E] [CharP E p] [Algebra F E],
        2 ≤ Module.finrank F E →
        charFqOrder F (canonExtAddChar p E) = X ^ Module.finrank F E - 1) := by
  intro H
  let _ : Fact (Nat.Prime 2) := ⟨by decide⟩
  obtain ⟨E, _, _, _, hfin⟩ :=
    FiniteField.exists_finiteField_extension (ZMod 2) (by decide : 1 ≤ 2)
  have _ : CharP E 2 := charP_of_injective_algebraMap (algebraMap (ZMod 2) E).injective 2
  have hclaim := H 2 (ZMod 2) E (by omega)
  have hshift1 : (canonExtAddChar 2 E).mulShift (algebraMap (ZMod 2) E 1) =
      canonExtAddChar 2 E := by
    ext x; simp
  have htrue := charFqOrder_canonExtAddChar_mulShift 2 (E := E) (one_ne_zero : (1 : ZMod 2) ≠ 0)
  rw [hshift1, hclaim, hfin] at htrue
  have hdeg := congrArg Polynomial.natDegree htrue
  rw [show (X ^ 2 - 1 : (ZMod 2)[X]) = X ^ 2 - C 1 by simp, natDegree_X_pow_sub_C,
    show (X - 1 : (ZMod 2)[X]) = X - C 1 by simp, natDegree_X_sub_C] at hdeg
  omega

/-- Refutes the Section 3 Case II deduction: when $F_2(X) = (u_1 + v_1) X + (u_2 + v_2) f(X)$ has
the Artin–Schreier form $h(X)^p - h(X) + \beta$ for some $(u_1, u_2) \in F^2$, the $F$-orders
$(h_1, h_2)$ need not be $(1, 1)$ (witnessed at $h_1 = X - 1, h_2 = 1$ with $v_1 = -1, u_1 = 1$). -/
theorem not_caseII_artinSchreier_implies_trivial_orders :
    ¬ (∀ (p : ℕ) [Fact p.Prime] (F : Type) [Field F] [Fintype F] [CharP F p]
        (E : Type) [Field E] [Fintype E] [CharP E p] [Algebra F E],
        2 ≤ Module.finrank F E →
        ∀ (n : ℕ) (f : RatFunc E), InRqm n f →
        ∀ (v₁ v₂ : E) (u₁ u₂ : F) (h : RatFunc E) (β : E),
          RatFunc.C (algebraMap F E u₁ + v₁) * RatFunc.X +
              RatFunc.C (algebraMap F E u₂ + v₂) * f =
            h ^ p - h + RatFunc.C β →
          charFqOrder F ((canonExtAddChar p E).mulShift v₁) = 1 ∧
            charFqOrder F ((canonExtAddChar p E).mulShift v₂) = 1) := by
  intro H
  let _ : Fact (Nat.Prime 2) := ⟨by decide⟩
  obtain ⟨E, _, _, _, hfin⟩ :=
    FiniteField.exists_finiteField_extension (ZMod 2) (by decide : 1 ≤ 2)
  have _ : CharP E 2 := charP_of_injective_algebraMap (algebraMap (ZMod 2) E).injective 2
  have hf_in : InRqm 1 (1 / (RatFunc.X - 1) : RatFunc E) := by
    simpa using inRqm_inv_X_pow_mul_X_sub_one (E := E) 0
  have hF2 : RatFunc.C (algebraMap (ZMod 2) E 1 + (-1 : E)) * RatFunc.X +
      RatFunc.C (algebraMap (ZMod 2) E 0 + (0 : E)) * (1 / (RatFunc.X - 1) : RatFunc E) =
      (0 : RatFunc E) ^ 2 - 0 + RatFunc.C 0 := by
    simp
  have h1 := (H 2 (ZMod 2) E (by omega) 1 _ hf_in (-1) 0 1 0 0 0 hF2).1
  have hneg1 : (-1 : E) = algebraMap (ZMod 2) E (-1) := by rw [map_neg, map_one]
  rw [hneg1, charFqOrder_canonExtAddChar_mulShift 2 (by decide : (-1 : ZMod 2) ≠ 0)] at h1
  have hdeg := congrArg Polynomial.natDegree h1
  rw [show (X - 1 : (ZMod 2)[X]) = X - C 1 by simp, natDegree_X_sub_C, natDegree_one] at hdeg
  omega

/-- Refutes the Section 3 summary bound
$\|\chi_{f,a,b}(\chi_1, \chi_2, \psi_1, \psi_2)\| \le (2n + 1) q^{m/2 + 2}$ for nontrivial
character quadruples $(d_1, d_2, h_1, h_2) \ne (1, 1, 1, 1)$, witnessed at $F = \mathbb{F}_2$,
$m = 10$, $f = 1 / (X - 1) \in \mathcal{R}_{2^{10}}^1$, $\chi_1 = \chi_2 = 1$,
$\psi_1 = \widehat{\psi}$ ($h_1 = X - 1 \ne 1$), and $\psi_2 = 1$. -/
theorem not_charSum_bound_main :
    ¬ (∀ (F : Type) [Field F] [Fintype F]
        (E : Type) [Field E] [Fintype E] [Algebra F E],
        5 ≤ Module.finrank F E →
        ∀ (n : ℕ) (f : RatFunc E), InRqm n f →
        ∀ (a b : F) (χ₁ χ₂ : MulChar E ℂ) (ψ₁ ψ₂ : AddChar E ℂ),
          (orderOf χ₁, orderOf χ₂, charFqOrder F ψ₁, charFqOrder F ψ₂) ≠ (1, 1, 1, 1) →
          ‖charSum F f a b χ₁ χ₂ ψ₁ ψ₂‖ ≤
            (2 * (n : ℝ) + 1) *
              (Fintype.card F : ℝ) ^ ((Module.finrank F E : ℝ) / 2 + 2)) := by
  classical
  intro H
  let _ : Fact (Nat.Prime 2) := ⟨by decide⟩
  obtain ⟨E, _, _, _, hfin⟩ :=
    FiniteField.exists_finiteField_extension (ZMod 2) (by decide : 1 ≤ 10)
  have _ : CharP E 2 := charP_of_injective_algebraMap (algebraMap (ZMod 2) E).injective 2
  have hf_in : InRqm 1 (1 / (RatFunc.X - 1) : RatFunc E) := by
    simpa using inRqm_inv_X_pow_mul_X_sub_one (E := E) 0
  set f : RatFunc E := 1 / (RatFunc.X - 1)
  have hD_mon : (X - 1 : E[X]).Monic := by simpa using monic_X_sub_C (1 : E)
  have hD0 : algebraMap E[X] (RatFunc E) (X - 1) ≠ 0 :=
    RatFunc.algebraMap_ne_zero hD_mon.ne_zero
  have hX1_ne : (RatFunc.X - 1 : RatFunc E) ≠ 0 := by simpa [RatFunc.algebraMap_X] using hD0
  have hf_mul_X1 : f * algebraMap E[X] (RatFunc E) (X - 1) = 1 := by
    dsimp only [f]
    rw [map_sub, RatFunc.algebraMap_X, map_one, one_div, inv_mul_cancel₀ hX1_ne]
  have hf_den : f.denom = X - 1 := by
    have hden0 : algebraMap E[X] (RatFunc E) f.denom ≠ 0 :=
      RatFunc.algebraMap_ne_zero (RatFunc.denom_ne_zero f)
    have hmul : f.num * (X - 1) = f.denom := by
      have hrat : (algebraMap E[X] (RatFunc E) f.num / algebraMap E[X] (RatFunc E) f.denom) *
          algebraMap E[X] (RatFunc E) (X - 1) = algebraMap E[X] (RatFunc E) 1 := by
        rw [RatFunc.num_div_denom, hf_mul_X1, map_one]
      rw [div_mul_eq_mul_div, div_eq_iff hden0, map_one, one_mul, ← map_mul] at hrat
      exact IsFractionRing.injective E[X] (RatFunc E) hrat
    exact eq_of_monic_of_associated (RatFunc.monic_denom f) hD_mon
      (associated_of_dvd_dvd
        ((RatFunc.isCoprime_num_denom f).symm.dvd_of_dvd_mul_left ⟨1, by rw [hmul, mul_one]⟩)
        ⟨f.num, by rw [← hmul, mul_comm]⟩)
  have hf_num : f.num = 1 := by
    have hrat := RatFunc.num_div_denom f
    rw [hf_den, div_eq_iff hD0, hf_mul_X1, ← map_one (algebraMap E[X] (RatFunc E))] at hrat
    exact IsFractionRing.injective E[X] (RatFunc E) hrat
  have hexcl : exclSet E f = {0, 1} := by
    ext ε; simp [mem_exclSet, hf_num, hf_den, sub_eq_zero]
  have htr_surj : Function.Surjective (Algebra.trace (ZMod 2) E) := by
    obtain ⟨α, hα⟩ := FiniteField.exists_isNormalElement (ZMod 2) E
    have hne : Algebra.trace (ZMod 2) E α ≠ 0 := hα.trace_ne_zero (ZMod 2)
    intro y
    refine ⟨(y / Algebra.trace (ZMod 2) E α) • α, ?_⟩
    rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hne]
  have hcardE : Nat.card E = 2 ^ 10 := by
    rw [Module.natCard_eq_pow_finrank (K := ZMod 2) (V := E), Nat.card_zmod, hfin]
  have hker_card : (Finset.univ.filter fun ε : E ↦ Algebra.trace (ZMod 2) E ε = 0).card = 512 := by
    have hmul := AddSubgroup.card_ker_mul_card_of_surjective
      (f := (Algebra.trace (ZMod 2) E).toAddMonoidHom) htr_surj
    rw [Nat.card_zmod, hcardE] at hmul
    have heq : (Finset.univ.filter fun ε : E ↦ Algebra.trace (ZMod 2) E ε = 0).card =
        Nat.card (Algebra.trace (ZMod 2) E).toAddMonoidHom.ker := by
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]; rfl
    omega
  set K0 := (Finset.univ.filter fun ε : E ↦ Algebra.trace (ZMod 2) E ε = 0) \ ({0, 1} : Finset E)
  have h01_sub : ({0, 1} : Finset E) ⊆
      Finset.univ.filter (fun ε : E ↦ Algebra.trace (ZMod 2) E ε = 0) := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_filter, Finset.mem_univ,
      true_and] at hx ⊢
    rcases hx with rfl | rfl
    · exact map_zero _
    · rw [← map_one (algebraMap (ZMod 2) E), Algebra.trace_algebraMap, hfin]; decide
  have hK0_card : K0.card = 510 := by
    rw [Finset.card_sdiff_of_subset h01_sub, hker_card,
      Finset.card_pair (zero_ne_one : (0 : E) ≠ 1)]
  let fib : ZMod 2 → Finset E := fun b ↦
    K0.filter (fun ε ↦ Algebra.trace (ZMod 2) E (f.eval (RingHom.id E) ε) = b)
  have hfib_sum : (fib 0).card + (fib 1).card = 510 := by
    have hunion : fib 0 ∪ fib 1 = K0 := by
      ext ε
      simp only [fib, Finset.mem_union, Finset.mem_filter]
      refine ⟨fun h ↦ h.elim And.left And.left, fun hK ↦ ?_⟩
      obtain ⟨t, ht⟩ : ∃ t : ZMod 2, Algebra.trace (ZMod 2) E (f.eval (RingHom.id E) ε) = t :=
        ⟨_, rfl⟩
      fin_cases t
      · exact Or.inl ⟨hK, ht⟩
      · exact Or.inr ⟨hK, ht⟩
    have hdisj : Disjoint (fib 0) (fib 1) := Finset.disjoint_left.mpr fun _ h0 h1 ↦ by
      have heq := (Finset.mem_filter.mp h0).2.symm.trans (Finset.mem_filter.mp h1).2
      exact absurd heq (by decide)
    rw [← Finset.card_union_of_disjoint hdisj, hunion, hK0_card]
  obtain ⟨b, hb⟩ : ∃ b : ZMod 2, 255 ≤ (fib b).card := by
    by_cases h0 : 255 ≤ (fib 0).card
    · exact ⟨0, h0⟩
    · exact ⟨1, by omega⟩
  set ψ₁ := canonExtAddChar 2 E
  have hord_ψ₁ : charFqOrder (ZMod 2) ψ₁ = X - 1 := by
    have hsh : (canonExtAddChar 2 E).mulShift (algebraMap (ZMod 2) E 1) = ψ₁ := by ext x; simp [ψ₁]
    rw [← hsh]
    exact charFqOrder_canonExtAddChar_mulShift 2 (one_ne_zero : (1 : ZMod 2) ≠ 0)
  have hne_quad :
      (orderOf (1 : MulChar E ℂ), orderOf (1 : MulChar E ℂ),
        charFqOrder (ZMod 2) ψ₁, charFqOrder (ZMod 2) (1 : AddChar E ℂ)) ≠ (1, 1, 1, 1) := by
    intro heq
    have hX1 : charFqOrder (ZMod 2) ψ₁ = 1 := by simpa using congrArg (fun q ↦ q.2.2.1) heq
    rw [hord_ψ₁] at hX1
    have hdeg := congrArg Polynomial.natDegree hX1
    rw [show (X - 1 : (ZMod 2)[X]) = X - C 1 by simp, natDegree_X_sub_C, natDegree_one] at hdeg
    omega
  have hchar_val : charSum (ZMod 2) f 0 b 1 1 ψ₁ 1 = (4 * (fib b).card : ℂ) := by
    let _ : Fintype (AddChar (ZMod 2) ℂ) := Fintype.ofFinite _
    rw [charSum_def]
    have hterm : ∀ ε ∈ Finset.univ \ exclSet E f,
        mulCharExt (1 : MulChar E ℂ) ε *
          mulCharExt (1 : MulChar E ℂ) (f.eval (RingHom.id E) ε) *
          ψ₁ ε * (1 : AddChar E ℂ) (f.eval (RingHom.id E) ε) *
          (∑ ψ : AddChar (ZMod 2) ℂ, ψ (Algebra.trace (ZMod 2) E ε - 0)) *
          (∑ ψ' : AddChar (ZMod 2) ℂ, ψ' (Algebra.trace (ZMod 2) E (f.eval (RingHom.id E) ε) - b)) =
        if ε ∈ fib b then (4 : ℂ) else 0 := by
      intro ε hε
      simp only [mulCharExt_one, one_mul, one_apply, mul_one, sub_zero,
        AddChar.sum_apply_eq_ite, ZMod.card 2, Nat.cast_ofNat]
      by_cases htr0 : Algebra.trace (ZMod 2) E ε = 0
      · have hψ₁_one : ψ₁ ε = 1 := by
          rw [show ψ₁ ε = canonExtAddChar 2 E ε from rfl,
            ← canonAddChar_trace_eq_canonExtAddChar 2 (F := ZMod 2), htr0,
            AddChar.map_zero_eq_one]
        rw [ite_eq_left htr0, hψ₁_one, one_mul]
        by_cases htrb : Algebra.trace (ZMod 2) E (f.eval (RingHom.id E) ε) = b
        · have hmem_fib : ε ∈ fib b := by
            refine Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr
              ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ ε, htr0⟩, ?_⟩, htrb⟩
            rw [hexcl] at hε
            exact (Finset.mem_sdiff.mp hε).2
          rw [ite_eq_left (sub_eq_zero.mpr htrb), ite_eq_left hmem_fib]
          norm_num
        · have hnot_fib : ε ∉ fib b := fun hm ↦ htrb (Finset.mem_filter.mp hm).2
          rw [ite_eq_right (sub_ne_zero.mpr htrb), ite_eq_right hnot_fib, mul_zero]
      · have hnot_fib : ε ∉ fib b := fun hm ↦
          htr0 (Finset.mem_filter.mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp hm).1).1).2
        rw [ite_eq_right htr0, ite_eq_right hnot_fib, mul_zero, zero_mul]
    rw [Finset.sum_congr rfl hterm]
    have hfib_sub : fib b ⊆ Finset.univ \ exclSet E f := fun ε hε ↦ by
      rw [hexcl]
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ ε,
        (Finset.mem_sdiff.mp (Finset.mem_filter.mp hε).1).2⟩
    rw [Finset.sum_ite_mem, Finset.inter_eq_right.mpr hfib_sub, Finset.sum_const, nsmul_eq_mul]
    ring
  have hle := H (ZMod 2) E (by omega) 1 f hf_in 0 b 1 1 ψ₁ 1 hne_quad
  rw [hchar_val, ZMod.card 2, hfin, Nat.cast_one,
    show ((2 : ℕ) : ℝ) ^ (((10 : ℕ) : ℝ) / 2 + 2) = 128 by norm_num,
    show ‖(4 * (fib b).card : ℂ)‖ = 4 * ((fib b).card : ℝ) by
      have : (4 * (fib b).card : ℂ) = ((4 * (fib b).card : ℕ) : ℂ) := by push_cast; ring
      rw [this, Complex.norm_natCast]; push_cast; rfl] at hle
  have hb_r : (255 : ℝ) ≤ ((fib b).card : ℝ) := by exact_mod_cast hb
  linarith

/-- Joint non-vacuity witness for all hypotheses of `not_charSum_bound_main`. -/
theorem charSum_bound_hypotheses_nonvacuous :
    ∃ (F : Type) (_ : Field F) (_ : Fintype F)
      (E : Type) (_ : Field E) (_ : Fintype E) (_ : Algebra F E)
      (n : ℕ) (f : RatFunc E) (χ₁ χ₂ : MulChar E ℂ) (ψ₁ ψ₂ : AddChar E ℂ),
      5 ≤ Module.finrank F E ∧ InRqm n f ∧
        (orderOf χ₁, orderOf χ₂, charFqOrder F ψ₁, charFqOrder F ψ₂) ≠ (1, 1, 1, 1) := by
  let _ : Fact (Nat.Prime 2) := ⟨by decide⟩
  obtain ⟨E, hEf, hEft, hEalg, hfin⟩ :=
    FiniteField.exists_finiteField_extension (ZMod 2) (by decide : 1 ≤ 10)
  have _ : CharP E 2 := charP_of_injective_algebraMap (algebraMap (ZMod 2) E).injective 2
  have hf_in : InRqm 1 (1 / (RatFunc.X - 1) : RatFunc E) := by
    simpa using inRqm_inv_X_pow_mul_X_sub_one (E := E) 0
  have hord_ψ₁ : charFqOrder (ZMod 2) (canonExtAddChar 2 E) = X - 1 := by
    have hsh : (canonExtAddChar 2 E).mulShift (algebraMap (ZMod 2) E 1) =
        canonExtAddChar 2 E := by ext x; simp
    rw [← hsh]
    exact charFqOrder_canonExtAddChar_mulShift 2 (one_ne_zero : (1 : ZMod 2) ≠ 0)
  refine ⟨ZMod 2, inferInstance, inferInstance, E, hEf, hEft, hEalg,
    1, 1 / (RatFunc.X - 1), 1, 1, canonExtAddChar 2 E, 1, by omega, hf_in, ?_⟩
  intro heq
  have hX1 : charFqOrder (ZMod 2) (canonExtAddChar 2 E) = 1 := by
    simpa using congrArg (fun q ↦ q.2.2.1) heq
  rw [hord_ψ₁] at hX1
  have hdeg := congrArg Polynomial.natDegree hX1
  rw [show (X - 1 : (ZMod 2)[X]) = X - C 1 by simp, natDegree_X_sub_C, natDegree_one] at hdeg
  omega

/-- Joint non-vacuity witness for all hypotheses of `not_suff_condition`. -/
theorem suff_condition_hypotheses_nonvacuous :
    ∃ (F : Type) (_ : Field F) (_ : Fintype F)
      (E : Type) (_ : Field E) (_ : Fintype E) (_ : Algebra F E)
      (n : ℕ) (f : RatFunc E) (a b : F),
      5 ≤ Module.finrank F E ∧ InRqm n f ∧
        (2 * (n : ℝ) + 1) * (sqfreeDivCount (Nat.card E - 1) : ℝ) ^ 2 *
            (polySqfreeDivCount (X ^ Module.finrank F E - 1 : F[X]) : ℝ) ^ 2 <
          (Fintype.card F : ℝ) ^ ((Module.finrank F E : ℝ) / 2 - 2) ∧
        a = 0 ∧ b = 0 := by
  classical
  obtain ⟨E, hEf, hEft, hEalg, hfin⟩ :=
    FiniteField.exists_finiteField_extension (ZMod 2) (by decide : 1 ≤ 32)
  have hf_in : InRqm 1 (1 / (RatFunc.X - 1) : RatFunc E) := by
    simpa using inRqm_inv_X_pow_mul_X_sub_one (E := E) 0
  set N : ℕ := 3 * 5 * 17 * 257 * 65537
  have hcardE : Nat.card E - 1 = N := by
    rw [Module.natCard_eq_pow_finrank (K := ZMod 2) (V := E), Nat.card_zmod, hfin]
    norm_num [N]
  have hW_N : sqfreeDivCount N = 32 := by
    have hfac : N.primeFactors = {3, 5, 17, 257, 65537} := by
      have hprod : ∏ p ∈ ({3, 5, 17, 257, 65537} : Finset ℕ), p = N := by norm_num [N]
      rw [← hprod, Nat.primeFactors_prod]
      intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl <;> norm_num
    have heqv : (N.divisors.filter Squarefree) ≃ N.primeFactors.powerset :=
      { toFun := fun ⟨k, hk⟩ ↦ ⟨k.primeFactors, Finset.mem_powerset.mpr
          (Nat.primeFactors_mono (Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hk).1)
            (by norm_num [N]))⟩
        invFun := fun ⟨s, hs⟩ ↦ ⟨∏ p ∈ s, p, Finset.mem_filter.mpr
          ⟨Nat.mem_divisors.mpr ⟨(Finset.prod_dvd_prod_of_subset _ _ _
            (Finset.mem_powerset.mp hs)).trans (Nat.prod_primeFactors_dvd N), by norm_num [N]⟩,
          (Nat.squarefree_prod_primeFactors N).squarefree_of_dvd
            (Finset.prod_dvd_prod_of_subset _ _ _ (Finset.mem_powerset.mp hs))⟩⟩
        left_inv := fun ⟨k, hk⟩ ↦ Subtype.ext
          (Nat.prod_primeFactors_of_squarefree (Finset.mem_filter.mp hk).2)
        right_inv := fun ⟨s, hs⟩ ↦ Subtype.ext
          (Nat.primeFactors_prod fun p hp ↦
            Nat.prime_of_mem_primeFactors (Finset.mem_powerset.mp hs hp)) }
    rw [sqfreeDivCount_def, ← Fintype.card_coe, Fintype.card_congr heqv, Fintype.card_coe,
      Finset.card_powerset, hfac]
    decide
  set g : (ZMod 2)[X] := X ^ 32 - 1
  have hg_mon : g.Monic := monic_X_pow_sub_one (by decide)
  have hW_g : polySqfreeDivCount g ≤ 2 := by
    rw [polySqfreeDivCount_def]
    have hg_pow : g = (X - 1 : (ZMod 2)[X]) ^ 32 := by
      have hchar : (X - 1 : (ZMod 2)[X]) ^ (2 ^ 5) = X ^ (2 ^ 5) - 1 := by
        rw [sub_pow_char_pow, one_pow]
      simpa [g] using hchar.symm
    have hsub : (g.monicDivisors.filter Squarefree) ⊆ {1, X - 1} := by
      intro u hu
      rw [Finset.mem_filter, mem_monicDivisors hg_mon.ne_zero] at hu
      rcases hu with ⟨⟨hu_mon, hu_dvd⟩, hu_sq⟩
      rw [hg_pow] at hu_dvd
      have hirr : Irreducible (X - 1 : (ZMod 2)[X]) := by
        simpa using irreducible_X_sub_C (1 : ZMod 2)
      obtain ⟨i, _, hi_assoc⟩ := (dvd_prime_pow hirr.prime 32).mp hu_dvd
      have hu_eq : u = (X - 1 : (ZMod 2)[X]) ^ i := eq_of_monic_of_associated hu_mon
        ((by simpa using monic_X_sub_C (1 : ZMod 2) : (X - 1 : (ZMod 2)[X]).Monic).pow i) hi_assoc
      have hi_lt : i < 2 := by
        by_contra hi2
        have hdvd_sq : (X - 1 : (ZMod 2)[X]) * (X - 1) ∣ u := by
          rw [hu_eq, ← pow_two]; exact pow_dvd_pow (X - 1) (by omega)
        exact hirr.not_isUnit (hu_sq (X - 1) hdvd_sq)
      interval_cases i <;> simp [hu_eq]
    exact (Finset.card_le_card hsub).trans Finset.card_le_two
  refine ⟨ZMod 2, inferInstance, inferInstance, E, hEf, hEft, hEalg,
    1, 1 / (RatFunc.X - 1), 0, 0, by omega, hf_in, ?_, rfl, rfl⟩
  rw [hcardE, hW_N, ZMod.card 2, hfin]
  change (2 * ((1 : ℕ) : ℝ) + 1) * ((32 : ℕ) : ℝ) ^ 2 * (polySqfreeDivCount g : ℝ) ^ 2 <
    ((2 : ℕ) : ℝ) ^ (((32 : ℕ) : ℝ) / 2 - 2)
  have hWg_le : (polySqfreeDivCount g : ℝ) ≤ 2 := Nat.cast_le.mpr hW_g
  have hWg_nn : (0 : ℝ) ≤ (polySqfreeDivCount g : ℝ) := Nat.cast_nonneg _
  have hWg_sq : (polySqfreeDivCount g : ℝ) ^ 2 ≤ 4 := by nlinarith
  rw [show ((2 : ℕ) : ℝ) ^ (((32 : ℕ) : ℝ) / 2 - 2) = 16384 by norm_num]
  norm_num
  nlinarith

/-- Refutes the Section 3 sufficient condition
$q^{m/2 - 2} > (2n + 1) W(|E| - 1)^2 W(X^m - 1)^2 \implies N_{f,a,b} > 0$, witnessed at
$F = \mathbb{F}_2$, $m = 32$, $n = 1$, $f = 1 / (X - 1)$, $a = 0$, $b = 0$, where
$16384 > 3 \cdot 32^2 \cdot 2^2 = 12288$ yet no normal element can have trace $0$. -/
theorem not_suff_condition :
    ¬ (∀ (F : Type) [Field F] [Fintype F]
        (E : Type) [Field E] [Fintype E] [Algebra F E],
        5 ≤ Module.finrank F E →
        ∀ (n : ℕ) (f : RatFunc E), InRqm n f →
        ∀ (a b : F),
          (2 * (n : ℝ) + 1) * (sqfreeDivCount (Nat.card E - 1) : ℝ) ^ 2 *
              (polySqfreeDivCount (X ^ Module.finrank F E - 1 : F[X]) : ℝ) ^ 2 <
            (Fintype.card F : ℝ) ^ ((Module.finrank F E : ℝ) / 2 - 2) →
          HasPrescribedTracePair F f a b) := by
  intro H
  obtain ⟨F, hFf, hFft, E, hEf, hEft, hEalg, n, f, _, b, hfin, hf_in, hcond, _, _⟩ :=
    suff_condition_hypotheses_nonvacuous
  let _ := hFf; let _ := hFft; let _ := hEf; let _ := hEft; let _ := hEalg
  obtain ⟨ε, _, hnorm, _, _, _, htr, _⟩ :=
    hasPrescribedTracePair_iff.mp (H F E hfin n f hf_in 0 b hcond)
  exact hnorm.trace_ne_zero F htr

end CaseIIRefutations

end Papers.arxiv_2405_19068
