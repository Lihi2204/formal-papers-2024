module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ádám Markó, Gábor Somlai, "Degree gap of
   polynomials of small range sum", arXiv:2409.16437, https://arxiv.org/abs/2409.16437. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.NumberTheory.LegendreSymbol.Basic

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.NumberTheory.GaussSum

/-!
# Shifted Legendre Character Sums, Second Moments, and Short-Window Residue Bounds

This module formalizes the quadratic character and Legendre symbol estimates over $\mathbb{F}_p$
used to exclude range-sum-$p$ polynomials of degree $(p + 1) / 2$ for sufficiently large odd primes
under standard Lean axioms:

- **Shifted Legendre correlation and exact second moments**: identification of shifted Legendre
  symbols on canonical representatives with `quadraticChar (ZMod p)`, exact counts $(p - 1) / 2$ of
  quadratic residues and nonresidues, exact autocorrelation $p - 1$ and distinct-shift correlation
  $-1$, and exact second-moment identities for multisets and finite sets in `ZMod p`.
- **$\ell^1$ and large-deviation bounds**: the Cauchy–Schwarz $\ell^1$ bound
  $\sum_{\gamma \in \mathbb{F}_p} \left|\sum_{\alpha \in A} \left(\frac{\alpha - \gamma}{p}\right)
  \right| \le \frac{1}{2} p^{3 / 2}$ for subsets $A \subseteq \mathbb{F}_p$, the second-moment
  Chebyshev bound $\left|\left\{\gamma \in \mathbb{F}_p : \left|\sum_{\alpha \in A}
  \left(\frac{\alpha - \gamma}{p}\right)\right| \ge p^{2 / 3}\right\}\right| \le p^{2 / 3}$, and
  the multiset $\ell^1$ bound $p \sqrt{\sum_j k_j^2}$ in terms of homogeneous-part multiplicities.
- **Short-window quadratic residue lower bounds**: the window
  `shortWindow p` representing $[9p / 20, 19p / 40] \cap \mathbb{F}_p$ and its reflected companion
  `reflectedWindow p` representing $[21p / 40, 11p / 20] \cap \mathbb{F}_p$, together with a
  sharpened Gauss-sum Pólya–Vinogradov bound yielding at least
  $\frac{p}{80} - \frac{1}{2} \sqrt{p} \log p$ shifted quadratic residues in each window for every
  odd prime $p$ and every shift in $\mathbb{F}_p$.

## Main declarations

- `Papers.arxiv_2409_16437.card_filter_quadraticChar_eq_one`,
  `Papers.arxiv_2409_16437.card_filter_quadraticChar_eq_neg_one`: exact counts $(p - 1) / 2$ of
  quadratic residues and nonresidues modulo an odd prime $p$.
- `Papers.arxiv_2409_16437.sum_quadraticChar_sub_sq`,
  `Papers.arxiv_2409_16437.sum_quadraticChar_sub_mul_of_ne`,
  `Papers.arxiv_2409_16437.sum_sq_multiset_quadraticChar_sub`,
  `Papers.arxiv_2409_16437.sum_sq_finset_quadraticChar_sub`,
  `Papers.arxiv_2409_16437.four_mul_sum_sq_finset_quadraticChar_sub_le`: exact correlation and
  second-moment identities for `quadraticChar (ZMod p)`.
- `Papers.arxiv_2409_16437.sum_abs_sum_quadraticChar_le`,
  `Papers.arxiv_2409_16437.sum_abs_sum_quadraticChar_le_mul_sqrt`,
  `Papers.arxiv_2409_16437.sum_abs_sum_legendreSym_le`: $\ell^1$ upper bound
  $\frac{1}{2} p^{3 / 2}$ on shifted Legendre sums over $A \subseteq \mathbb{F}_p$.
- `Papers.arxiv_2409_16437.card_filter_abs_sum_quadraticChar_ge_rpow_le`,
  `Papers.arxiv_2409_16437.card_filter_abs_sum_legendreSym_ge_rpow_le`: $p^{2 / 3}$ upper bound
  on the number of shifts with large character sum.
- `Papers.arxiv_2409_16437.sum_abs_multiset_quadraticChar_le`,
  `Papers.arxiv_2409_16437.sum_abs_homogeneous_partition_quadraticChar_le`: multiset $\ell^1$
  character-sum bounds in terms of multiplicity squares and homogeneous decompositions.
- `Papers.arxiv_2409_16437.shortWindow`, `Papers.arxiv_2409_16437.reflectedWindow`,
  `Papers.arxiv_2409_16437.card_shortWindow_quadraticChar_sub_eq_one_ge`,
  `Papers.arxiv_2409_16437.card_shortWindow_quadraticChar_rev_eq_one_ge`,
  `Papers.arxiv_2409_16437.card_reflectedWindow_quadraticChar_sub_eq_one_ge`,
  `Papers.arxiv_2409_16437.card_reflectedWindow_quadraticChar_rev_eq_one_ge`: short-interval
  definitions and quadratic-residue lower bounds via Gauss sums.

## Source correspondence

- `main.tex` (`arXiv:2409.16437v1`):
  - Section 2, Theorem 2.3 (`\label{thm:regialphaabszertekbecsles}`, lines 226–231):
    `sum_abs_sum_quadraticChar_le`, `sum_abs_sum_quadraticChar_le_mul_sqrt`,
    `sum_abs_sum_legendreSym_le`.
  - Section 2, Lemma 2.4 (`\label{lem:S becslese}`, lines 333–335):
    `card_filter_abs_sum_quadraticChar_ge_rpow_le`,
    `card_filter_abs_sum_legendreSym_ge_rpow_le`.
  - Section 2, Proposition 2.5 (`\label{thm:kibecsles}`, lines 350–373):
    `sum_sq_multiset_quadraticChar_sub`, `sum_abs_multiset_quadraticChar_le`,
    `sum_abs_homogeneous_partition_quadraticChar_le`.
  - Section 3, line 426 (counts of quadratic residues and nonresidues):
    `card_filter_quadraticChar_eq_one`, `card_filter_quadraticChar_eq_neg_one`.
  - Section 3, Lemma 3.3 (`\label{lem:33}`, lines 480–483):
    `shortWindow`, `reflectedWindow`, `card_shortWindow_quadraticChar_sub_eq_one_ge`,
    `card_shortWindow_quadraticChar_rev_eq_one_ge`,
    `card_reflectedWindow_quadraticChar_sub_eq_one_ge`,
    `card_reflectedWindow_quadraticChar_rev_eq_one_ge`.

## Formalization Notes

None for the results formalized in this module (in Lemma 3.3 of `arXiv:2409.16437v1`, line 482
uses the letter $\beta$ both for the element of $[9p/20, 19p/40]$ and in the trailing quantifier
"for every $\beta \in \mathbb{F}_p$", whereas Corollary 3.4 at line 490 clarifies the intended
reading with $\gamma \in [9p/20, 19p/40]$ and fixed $\beta' \in \mathbb{F}_p$; we provide both
difference orientations $\beta' - \gamma$ and $\beta - \gamma$ on both `shortWindow p` and
`reflectedWindow p`).
-/

public section

namespace Papers.arxiv_2409_16437

/-! ### Shifted Legendre Correlation and Exact Second Moments -/

private lemma ringChar_zmod_ne_two {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) :
    ringChar (ZMod p) ≠ 2 := by
  rwa [ZMod.ringChar_zmod_n]

private lemma legendreSym_sub_val_aux {p : ℕ} [Fact p.Prime] (a b : ZMod p) :
    legendreSym p ((a.val : ℤ) - (b.val : ℤ)) = quadraticChar (ZMod p) (a - b) := by
  rw [legendreSym]
  congr 1
  push_cast
  simp

private lemma card_filter_quadraticChar_pair {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) :
    (Finset.univ.filter fun x : ZMod p ↦ quadraticChar (ZMod p) x = 1).card = (p - 1) / 2 ∧
      (Finset.univ.filter fun x : ZMod p ↦ quadraticChar (ZMod p) x = -1).card = (p - 1) / 2 := by
  have hp_prime : p.Prime := Fact.out
  have hp_odd : Odd p := hp_prime.eq_two_or_odd'.resolve_left hp
  let posSet : Finset (ZMod p) :=
    Finset.univ.filter fun x : ZMod p ↦ quadraticChar (ZMod p) x = 1
  let negSet : Finset (ZMod p) :=
    Finset.univ.filter fun x : ZMod p ↦ quadraticChar (ZMod p) x = -1
  have hdisj_pn : Disjoint posSet negSet := by
    refine Finset.disjoint_left.mpr fun x hx1 hx2 ↦ ?_
    simp only [posSet, negSet, Finset.mem_filter, Finset.mem_univ, true_and] at hx1 hx2
    omega
  have hzero_not_pos : (0 : ZMod p) ∉ posSet := by
    simp [posSet]
  have hzero_not_neg : (0 : ZMod p) ∉ negSet := by
    simp [negSet]
  have huniv : (Finset.univ : Finset (ZMod p)) = insert 0 (posSet ∪ negSet) := by
    ext x
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_union, posSet, negSet,
      Finset.mem_filter, true_and, true_iff]
    by_cases hx : x = 0
    · exact Or.inl hx
    · exact Or.inr (quadraticChar_dichotomy hx)
  have hcard_sum : posSet.card + negSet.card = p - 1 := by
    have hnotmem : (0 : ZMod p) ∉ posSet ∪ negSet := by
      simp [hzero_not_pos, hzero_not_neg]
    have hc : (Finset.univ : Finset (ZMod p)).card = 1 + (posSet.card + negSet.card) := by
      rw [huniv, Finset.card_insert_of_notMem hnotmem, Finset.card_union_of_disjoint hdisj_pn]
      omega
    rw [Finset.card_univ, ZMod.card] at hc
    omega
  have hsum_zero : ∑ x : ZMod p, quadraticChar (ZMod p) x = 0 :=
    quadraticChar_sum_zero (ringChar_zmod_ne_two hp)
  have hsum_eval : ∑ x : ZMod p, quadraticChar (ZMod p) x =
      (posSet.card : ℤ) - (negSet.card : ℤ) := by
    have hnotmem : (0 : ZMod p) ∉ posSet ∪ negSet := by
      simp [hzero_not_pos, hzero_not_neg]
    have hpos_sum : ∑ x ∈ posSet, quadraticChar (ZMod p) x = (posSet.card : ℤ) := by
      calc
        ∑ x ∈ posSet, quadraticChar (ZMod p) x = ∑ _x ∈ posSet, (1 : ℤ) := by
          refine Finset.sum_congr rfl fun x hx ↦ ?_
          simpa [posSet] using hx
        _ = (posSet.card : ℤ) := by simp
    have hneg_sum : ∑ x ∈ negSet, quadraticChar (ZMod p) x = -(negSet.card : ℤ) := by
      calc
        ∑ x ∈ negSet, quadraticChar (ZMod p) x = ∑ _x ∈ negSet, (-1 : ℤ) := by
          refine Finset.sum_congr rfl fun x hx ↦ ?_
          simpa [negSet] using hx
        _ = -(negSet.card : ℤ) := by simp
    change ∑ x ∈ (Finset.univ : Finset (ZMod p)), quadraticChar (ZMod p) x = _
    rw [huniv, Finset.sum_insert hnotmem, quadraticChar_zero, zero_add,
      Finset.sum_union hdisj_pn, hpos_sum, hneg_sum]
    ring
  have heq_cards : posSet.card = negSet.card := by
    rw [hsum_eval] at hsum_zero
    omega
  obtain ⟨k, hk⟩ := hp_odd
  change posSet.card = (p - 1) / 2 ∧ negSet.card = (p - 1) / 2
  constructor <;> omega

/-- Modulo an odd prime $p$, exactly $(p - 1) / 2$ elements of $\mathbb{Z}/p\mathbb{Z}$ have
quadratic character equal to $1$. -/
theorem card_filter_quadraticChar_eq_one {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) :
    (Finset.univ.filter fun x : ZMod p ↦ quadraticChar (ZMod p) x = 1).card = (p - 1) / 2 :=
  (card_filter_quadraticChar_pair hp).1

/-- Modulo an odd prime $p$, exactly $(p - 1) / 2$ elements of $\mathbb{Z}/p\mathbb{Z}$ have
quadratic character equal to $-1$. -/
theorem card_filter_quadraticChar_eq_neg_one {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) :
    (Finset.univ.filter fun x : ZMod p ↦ quadraticChar (ZMod p) x = -1).card = (p - 1) / 2 :=
  (card_filter_quadraticChar_pair hp).2

/-- For any prime $p$ and $a \in \mathbb{Z}/p\mathbb{Z}$, summing the squared shifted quadratic
character over $\gamma \in \mathbb{Z}/p\mathbb{Z}$ gives $p - 1$. -/
theorem sum_quadraticChar_sub_sq {p : ℕ} [Fact p.Prime] (a : ZMod p) :
    (∑ γ : ZMod p, (quadraticChar (ZMod p) (a - γ)) ^ 2) = (p : ℤ) - 1 := by
  have hp_pos : 1 ≤ p := (Fact.out : p.Prime).one_lt.le
  calc
    (∑ γ : ZMod p, (quadraticChar (ZMod p) (a - γ)) ^ 2)
      = ∑ γ ∈ (Finset.univ : Finset (ZMod p)), if γ = a then (0 : ℤ) else 1 := by
        refine Finset.sum_congr rfl fun γ _ ↦ ?_
        by_cases hγ : γ = a
        · subst hγ
          simp
        · have hsub : a - γ ≠ 0 := sub_ne_zero.mpr (Ne.symm hγ)
          rw [ite_eq_right_iff.mpr fun h ↦ (hγ h).elim]
          exact quadraticChar_sq_one hsub
    _ = ∑ γ ∈ (Finset.univ : Finset (ZMod p)).erase a, (1 : ℤ) := by
        rw [← Finset.sum_erase_add (s := Finset.univ)
          (f := fun γ : ZMod p ↦ if γ = a then (0 : ℤ) else 1) (Finset.mem_univ a)]
        simp only [↓reduceIte, add_zero]
        refine Finset.sum_congr rfl fun γ hγ ↦ ?_
        rw [ite_eq_right_iff]
        intro hγa
        exact (Finset.ne_of_mem_erase hγ hγa).elim
    _ = (((Finset.univ : Finset (ZMod p)).erase a).card : ℤ) := by simp
    _ = (p : ℤ) - 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ, ZMod.card,
          Nat.cast_sub hp_pos, Nat.cast_one]

/-- Modulo an odd prime $p$, the correlation of two distinct shifts of `quadraticChar (ZMod p)`
over $\mathbb{Z}/p\mathbb{Z}$ equals $-1$. -/
theorem sum_quadraticChar_sub_mul_of_ne {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) {a b : ZMod p}
    (hab : a ≠ b) :
    (∑ γ : ZMod p, quadraticChar (ZMod p) (a - γ) * quadraticChar (ZMod p) (b - γ)) = -1 := by
  have hsub_ne : a - b ≠ 0 := sub_ne_zero.mpr hab
  have hbij1 :
      (∑ γ : ZMod p, quadraticChar (ZMod p) (a - γ) * quadraticChar (ZMod p) (b - γ)) =
        ∑ u : ZMod p, quadraticChar (ZMod p) (a - b + u) * quadraticChar (ZMod p) u := by
    refine Fintype.sum_equiv (Equiv.subLeft b) _ _ fun γ ↦ ?_
    have hEq : a - γ = a - b + (b - γ) := by ring
    rw [Equiv.subLeft_apply, hEq]
  rw [hbij1]
  change ∑ u ∈ (Finset.univ : Finset (ZMod p)),
    quadraticChar (ZMod p) (a - b + u) * quadraticChar (ZMod p) u = -1
  rw [← Finset.sum_erase_add (s := Finset.univ)
    (f := fun u : ZMod p ↦ quadraticChar (ZMod p) (a - b + u) * quadraticChar (ZMod p) u)
    (Finset.mem_univ (0 : ZMod p))]
  simp only [quadraticChar_zero, mul_zero, add_zero]
  have hunit :
      ∑ u ∈ (Finset.univ : Finset (ZMod p)).erase 0,
          quadraticChar (ZMod p) (a - b + u) * quadraticChar (ZMod p) u =
        ∑ u ∈ (Finset.univ : Finset (ZMod p)).erase 0,
          quadraticChar (ZMod p) ((a - b) * u⁻¹ + 1) := by
    refine Finset.sum_congr rfl fun u hu ↦ ?_
    have hu0 : u ≠ 0 := Finset.ne_of_mem_erase hu
    have hsq : quadraticChar (ZMod p) (u ^ 2) = 1 := quadraticChar_sq_one' hu0
    have hprod : (a - b + u) * u = ((a - b) * u⁻¹ + 1) * u ^ 2 := by
      calc
        (a - b + u) * u = (a - b) * (u * u⁻¹) * u + u ^ 2 := by
          rw [mul_inv_cancel₀ hu0]
          ring
        _ = ((a - b) * u⁻¹ + 1) * u ^ 2 := by ring
    rw [← map_mul, hprod, map_mul, hsq, mul_one]
  rw [hunit]
  have hbij2 :
      ∑ u ∈ (Finset.univ : Finset (ZMod p)).erase 0,
          quadraticChar (ZMod p) ((a - b) * u⁻¹ + 1) =
        ∑ w ∈ (Finset.univ : Finset (ZMod p)).erase 1, quadraticChar (ZMod p) w := by
    refine Finset.sum_nbij (fun u ↦ (a - b) * u⁻¹ + 1) ?_ ?_ ?_ ?_
    · intro u hu
      have hu0 : u ≠ 0 := Finset.ne_of_mem_erase hu
      rw [Finset.mem_erase]
      refine ⟨?_, Finset.mem_univ _⟩
      intro hw
      have hmul0 : (a - b) * u⁻¹ = 0 := by linear_combination hw
      exact mul_ne_zero hsub_ne (inv_ne_zero hu0) hmul0
    · intro u₁ hu₁ u₂ hu₂ heq
      have hu₁0 : u₁ ≠ 0 := Finset.ne_of_mem_erase hu₁
      have hu₂0 : u₂ ≠ 0 := Finset.ne_of_mem_erase hu₂
      dsimp only at heq
      have hmul : (a - b) * u₁⁻¹ = (a - b) * u₂⁻¹ := by linear_combination heq
      have hinv : u₁⁻¹ = u₂⁻¹ := mul_left_cancel₀ hsub_ne hmul
      exact inv_injective hinv
    · intro w hw
      rw [Finset.mem_coe, Finset.mem_erase] at hw
      have hw1 : w - 1 ≠ 0 := sub_ne_zero.mpr hw.1
      refine ⟨(a - b) * (w - 1)⁻¹, ?_, ?_⟩
      · rw [Finset.mem_coe, Finset.mem_erase]
        exact ⟨mul_ne_zero hsub_ne (inv_ne_zero hw1), Finset.mem_univ _⟩
      · dsimp only
        rw [mul_inv_rev, inv_inv, mul_comm (w - 1), ← mul_assoc, mul_inv_cancel₀ hsub_ne,
          one_mul, sub_add_cancel]
    · intro _ _
      rfl
  rw [hbij2]
  have hsum0 : ∑ w : ZMod p, quadraticChar (ZMod p) w = 0 :=
    quadraticChar_sum_zero (ringChar_zmod_ne_two hp)
  have herase := Finset.sum_erase_add (s := Finset.univ)
    (f := fun w : ZMod p ↦ quadraticChar (ZMod p) w) (Finset.mem_univ (1 : ZMod p))
  rw [map_one] at herase
  change ∑ w ∈ Finset.univ, quadraticChar (ZMod p) w = 0 at hsum0
  linarith

private lemma multiset_sum_quadraticChar_eq_sum_toFinset {p : ℕ} [Fact p.Prime]
    (B : Multiset (ZMod p)) (γ : ZMod p) :
    (B.map fun β ↦ quadraticChar (ZMod p) (β - γ)).sum =
      ∑ u ∈ B.toFinset, (B.count u : ℤ) * quadraticChar (ZMod p) (u - γ) := by
  induction B using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.map_cons, Multiset.sum_cons, ih, Multiset.toFinset_cons]
    by_cases ha : a ∈ s.toFinset
    · rw [Finset.insert_eq_of_mem ha]
      have hsub := Finset.add_sum_erase s.toFinset
        (fun u ↦ (Multiset.count u (a ::ₘ s) : ℤ) * quadraticChar (ZMod p) (u - γ)) ha
      have hsub' := Finset.add_sum_erase s.toFinset
        (fun u ↦ (Multiset.count u s : ℤ) * quadraticChar (ZMod p) (u - γ)) ha
      have hrest :
          ∑ u ∈ s.toFinset.erase a,
              (Multiset.count u (a ::ₘ s) : ℤ) * quadraticChar (ZMod p) (u - γ) =
            ∑ u ∈ s.toFinset.erase a,
              (Multiset.count u s : ℤ) * quadraticChar (ZMod p) (u - γ) := by
        refine Finset.sum_congr rfl fun u hu ↦ ?_
        rw [Multiset.count_cons_of_ne (Finset.ne_of_mem_erase hu)]
      rw [← hsub, hrest, ← hsub', Multiset.count_cons_self, Nat.cast_add, Nat.cast_one]
      ring
    · rw [Finset.sum_insert ha, Multiset.count_cons_self]
      have ha_zero : Multiset.count a s = 0 :=
        Multiset.count_eq_zero.mpr (Multiset.mem_toFinset.not.mp ha)
      rw [ha_zero, zero_add, Nat.cast_one, one_mul]
      congr 1
      refine Finset.sum_congr rfl fun u hu ↦ ?_
      have hne : u ≠ a := fun h ↦ ha (h ▸ hu)
      rw [Multiset.count_cons_of_ne hne]

/-- Exact second-moment identity for shifted quadratic character sums of an arbitrary multiset
$B$ over $\mathbb{Z}/p\mathbb{Z}$ for an odd prime $p$:
$\sum_{\gamma \in \mathbb{F}_p} \left(\sum_{\beta \in B}
\left(\frac{\beta - \gamma}{p}\right)\right)^2 = p \sum_{u} \mathrm{mult}_B(u)^2 - |B|^2$. -/
theorem sum_sq_multiset_quadraticChar_sub {p : ℕ} [Fact p.Prime] (hp : p ≠ 2)
    (B : Multiset (ZMod p)) :
    (∑ γ : ZMod p, ((B.map fun β ↦ quadraticChar (ZMod p) (β - γ)).sum) ^ 2) =
      (p : ℤ) * (∑ u ∈ B.toFinset, ((B.count u : ℤ) ^ 2)) - (B.card : ℤ) ^ 2 := by
  have hcard : ∑ u ∈ B.toFinset, (B.count u : ℤ) = (B.card : ℤ) := by
    exact_mod_cast B.toFinset_sum_count_eq
  calc
    (∑ γ : ZMod p, ((B.map fun β ↦ quadraticChar (ZMod p) (β - γ)).sum) ^ 2)
      = ∑ γ : ZMod p,
          (∑ u ∈ B.toFinset, (B.count u : ℤ) * quadraticChar (ZMod p) (u - γ)) ^ 2 := by
        refine Finset.sum_congr rfl fun γ _ ↦ ?_
        rw [multiset_sum_quadraticChar_eq_sum_toFinset]
    _ = ∑ γ : ZMod p, ∑ u ∈ B.toFinset, ∑ v ∈ B.toFinset,
          ((B.count u : ℤ) * (B.count v : ℤ)) *
            (quadraticChar (ZMod p) (u - γ) * quadraticChar (ZMod p) (v - γ)) := by
        refine Finset.sum_congr rfl fun γ _ ↦ ?_
        rw [sq, Finset.sum_mul_sum]
        refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
        ring
    _ = ∑ u ∈ B.toFinset, ∑ v ∈ B.toFinset,
          ((B.count u : ℤ) * (B.count v : ℤ)) *
            ∑ γ : ZMod p, quadraticChar (ZMod p) (u - γ) * quadraticChar (ZMod p) (v - γ) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun v _ ↦ (Finset.mul_sum _ _ _).symm
    _ = ∑ u ∈ B.toFinset, ∑ v ∈ B.toFinset,
          ((B.count u : ℤ) * (B.count v : ℤ)) * (if u = v then (p : ℤ) - 1 else -1) := by
        refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
        congr 1
        split_ifs with huv
        · subst huv
          simpa only [sq] using sum_quadraticChar_sub_sq u
        · exact sum_quadraticChar_sub_mul_of_ne hp huv
    _ = ∑ u ∈ B.toFinset,
          ((p : ℤ) * (B.count u : ℤ) ^ 2 -
            (B.count u : ℤ) * ∑ v ∈ B.toFinset, (B.count v : ℤ)) := by
        refine Finset.sum_congr rfl fun u hu ↦ ?_
        have hsplit :
            ∑ v ∈ B.toFinset,
                ((B.count u : ℤ) * (B.count v : ℤ)) * (if u = v then (p : ℤ) - 1 else -1) =
              ∑ v ∈ B.toFinset,
                ((if v = u then (p : ℤ) * ((B.count u : ℤ) * (B.count v : ℤ)) else 0) -
                  (B.count u : ℤ) * (B.count v : ℤ)) := by
          refine Finset.sum_congr rfl fun v _ ↦ ?_
          by_cases hvu : v = u
          · subst hvu
            simp
            ring
          · have huv : u ≠ v := Ne.symm hvu
            simp [hvu, huv]
        rw [hsplit, Finset.sum_sub_distrib, Finset.sum_ite_eq' B.toFinset u,
          ite_eq_left_iff.mpr fun h ↦ (h hu).elim, ← Finset.mul_sum]
        ring
    _ = (p : ℤ) * (∑ u ∈ B.toFinset, ((B.count u : ℤ) ^ 2)) - (B.card : ℤ) ^ 2 := by
        rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
        simp_rw [hcard]
        rw [← Finset.sum_mul, hcard, sq]

/-- Exact second-moment identity for shifted quadratic character sums over a subset
$A \subseteq \mathbb{Z}/p\mathbb{Z}$ for an odd prime $p$:
$\sum_{\gamma \in \mathbb{F}_p} \left(\sum_{\alpha \in A}
\left(\frac{\alpha - \gamma}{p}\right)\right)^2 = |A| (p - |A|)$. -/
theorem sum_sq_finset_quadraticChar_sub {p : ℕ} [Fact p.Prime] (hp : p ≠ 2)
    (A : Finset (ZMod p)) :
    (∑ γ : ZMod p, (∑ α ∈ A, quadraticChar (ZMod p) (α - γ)) ^ 2) =
      (A.card : ℤ) * ((p : ℤ) - (A.card : ℤ)) := by
  have hval := sum_sq_multiset_quadraticChar_sub hp A.val
  have htoFinset : A.val.toFinset = A := Finset.val_toFinset A
  have hcount_sq : ∑ u ∈ A.val.toFinset, ((A.val.count u : ℤ) ^ 2) = (A.card : ℤ) := by
    rw [htoFinset]
    calc
      ∑ u ∈ A, ((A.val.count u : ℤ) ^ 2) = ∑ _u ∈ A, (1 : ℤ) := by
        refine Finset.sum_congr rfl fun u hu ↦ ?_
        have hc1 : A.val.count u = 1 :=
          Multiset.count_eq_one_of_mem A.nodup (Finset.mem_def.mp hu)
        rw [hc1]
        norm_num
      _ = (A.card : ℤ) := by simp
  have hsum_eq :
      (∑ γ : ZMod p, (∑ α ∈ A, quadraticChar (ZMod p) (α - γ)) ^ 2) =
        ∑ γ : ZMod p, ((A.val.map fun β ↦ quadraticChar (ZMod p) (β - γ)).sum) ^ 2 := rfl
  rw [hsum_eq, hval, hcount_sq, Finset.card_def]
  ring

/-- Four times the second moment of a shifted quadratic character sum over any
$A \subseteq \mathbb{Z}/p\mathbb{Z}$ is at most $p^2$. -/
theorem four_mul_sum_sq_finset_quadraticChar_sub_le {p : ℕ} [Fact p.Prime] (hp : p ≠ 2)
    (A : Finset (ZMod p)) :
    4 * (∑ γ : ZMod p, (∑ α ∈ A, quadraticChar (ZMod p) (α - γ)) ^ 2) ≤ (p : ℤ) ^ 2 := by
  rw [sum_sq_finset_quadraticChar_sub hp A]
  have hsq : 0 ≤ ((p : ℤ) - 2 * (A.card : ℤ)) ^ 2 := sq_nonneg _
  linarith

/-! ### $\ell^1$ Character-Sum Bound and Large-Deviation Set Estimate -/

/-- Companion form of the $\ell^1$ character-sum bound over subsets $A \subseteq \mathbb{F}_p$
with right-hand side $\frac{1}{2} p \sqrt{p}$. -/
theorem sum_abs_sum_quadraticChar_le_mul_sqrt {p : ℕ} [Fact p.Prime] (hp : p ≠ 2)
    (A : Finset (ZMod p)) :
    (∑ γ : ZMod p, |(∑ α ∈ A, (quadraticChar (ZMod p) (α - γ) : ℝ))|) ≤
      (1 / 2 : ℝ) * (p : ℝ) * Real.sqrt p := by
  let g : ZMod p → ℝ := fun γ ↦ ∑ α ∈ A, (quadraticChar (ZMod p) (α - γ) : ℝ)
  have hcs :
      (∑ γ : ZMod p, |g γ|) ^ 2 ≤ (p : ℝ) * ∑ γ : ZMod p, (g γ) ^ 2 := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (ZMod p))
      (fun _ ↦ (1 : ℝ)) (fun γ ↦ |g γ|)
    simpa [one_mul, sq_abs, ZMod.card] using h
  have hmoment_int :
      4 * (∑ γ : ZMod p, (∑ α ∈ A, quadraticChar (ZMod p) (α - γ)) ^ 2) ≤ (p : ℤ) ^ 2 :=
    four_mul_sum_sq_finset_quadraticChar_sub_le hp A
  have hmoment_real : ∑ γ : ZMod p, (g γ) ^ 2 ≤ (p : ℝ) ^ 2 / 4 := by
    have hcast : 4 * (∑ γ : ZMod p, (g γ) ^ 2) ≤ (p : ℝ) ^ 2 := by
      simpa [g] using (Int.cast_le (R := ℝ)).mpr hmoment_int
    linarith
  have hp_nonneg : (0 : ℝ) ≤ p := Nat.cast_nonneg p
  have hrhs_nonneg : 0 ≤ (1 / 2 : ℝ) * (p : ℝ) * Real.sqrt p := by positivity
  have hsq_le :
      (∑ γ : ZMod p, |g γ|) ^ 2 ≤ ((1 / 2 : ℝ) * (p : ℝ) * Real.sqrt p) ^ 2 := by
    calc
      (∑ γ : ZMod p, |g γ|) ^ 2 ≤ (p : ℝ) * ∑ γ : ZMod p, (g γ) ^ 2 := hcs
      _ ≤ (p : ℝ) * ((p : ℝ) ^ 2 / 4) := by gcongr
      _ = (p : ℝ) ^ 2 * (Real.sqrt p ^ 2) / 4 := by
          rw [Real.sq_sqrt hp_nonneg]
          ring
      _ = ((1 / 2 : ℝ) * (p : ℝ) * Real.sqrt p) ^ 2 := by ring
  exact le_of_sq_le_sq hsq_le hrhs_nonneg

/-- For any odd prime $p$ and any subset $A \subseteq \mathbb{F}_p$, the $\ell^1$ sum over
$\gamma \in \mathbb{F}_p$ of the shifted quadratic character sum over $A$ is at most
$\frac{1}{2} p^{3 / 2}$. -/
theorem sum_abs_sum_quadraticChar_le {p : ℕ} [Fact p.Prime] (hp : p ≠ 2)
    (A : Finset (ZMod p)) :
    (∑ γ : ZMod p, |(∑ α ∈ A, (quadraticChar (ZMod p) (α - γ) : ℝ))|) ≤
      (1 / 2 : ℝ) * (p : ℝ) ^ ((3 : ℝ) / 2) := by
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  have hrpow : (p : ℝ) * Real.sqrt p = (p : ℝ) ^ ((3 : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_one_add' hp_pos.le (by norm_num)]
    norm_num
  calc
    (∑ γ : ZMod p, |(∑ α ∈ A, (quadraticChar (ZMod p) (α - γ) : ℝ))|)
      ≤ (1 / 2 : ℝ) * (p : ℝ) * Real.sqrt p :=
        sum_abs_sum_quadraticChar_le_mul_sqrt hp A
    _ = (1 / 2 : ℝ) * ((p : ℝ) * Real.sqrt p) := by ring
    _ = (1 / 2 : ℝ) * (p : ℝ) ^ ((3 : ℝ) / 2) := by rw [hrpow]

/-- Legendre-symbol formulation of the $\frac{1}{2} p^{3 / 2}$ upper bound on shifted character
sums over $A \subseteq \mathbb{F}_p$. -/
theorem sum_abs_sum_legendreSym_le {p : ℕ} [Fact p.Prime] (hp : p ≠ 2)
    (A : Finset (ZMod p)) :
    (∑ γ : ZMod p, |(∑ α ∈ A, (legendreSym p ((α.val : ℤ) - (γ.val : ℤ)) : ℝ))|) ≤
      (1 / 2 : ℝ) * (p : ℝ) ^ ((3 : ℝ) / 2) := by
  simp_rw [legendreSym_sub_val_aux]
  exact sum_abs_sum_quadraticChar_le hp A

/-- Second-moment large-deviation bound: for any odd prime $p$ and any $A \subseteq \mathbb{F}_p$,
the number of $\gamma \in \mathbb{F}_p$ with
$\left|\sum_{\alpha \in A} \left(\frac{\alpha - \gamma}{p}\right)\right| \ge p^{2 / 3}$ is at most
$p^{2 / 3}$. -/
theorem card_filter_abs_sum_quadraticChar_ge_rpow_le {p : ℕ} [Fact p.Prime] (hp : p ≠ 2)
    (A : Finset (ZMod p)) :
    ((Finset.univ.filter fun γ : ZMod p ↦
        (p : ℝ) ^ ((2 : ℝ) / 3) ≤
          |(∑ α ∈ A, (quadraticChar (ZMod p) (α - γ) : ℝ))|).card : ℝ) ≤
      (p : ℝ) ^ ((2 : ℝ) / 3) := by
  let g : ZMod p → ℝ := fun γ ↦ ∑ α ∈ A, (quadraticChar (ZMod p) (α - γ) : ℝ)
  let S : Finset (ZMod p) :=
    Finset.univ.filter fun γ : ZMod p ↦ (p : ℝ) ^ ((2 : ℝ) / 3) ≤ |g γ|
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  have hrpow_pos : 0 < ((p : ℝ) ^ ((2 : ℝ) / 3)) ^ 2 := by positivity
  have hmarkov :
      (S.card : ℝ) * ((p : ℝ) ^ ((2 : ℝ) / 3)) ^ 2 ≤ ∑ γ : ZMod p, (g γ) ^ 2 := by
    calc
      (S.card : ℝ) * ((p : ℝ) ^ ((2 : ℝ) / 3)) ^ 2
        = ∑ _γ ∈ S, ((p : ℝ) ^ ((2 : ℝ) / 3)) ^ 2 := by simp
      _ ≤ ∑ γ ∈ S, (g γ) ^ 2 := by
          refine Finset.sum_le_sum fun γ hγ ↦ ?_
          have hmem : (p : ℝ) ^ ((2 : ℝ) / 3) ≤ |g γ| := (Finset.mem_filter.mp hγ).2
          have hnn : 0 ≤ (p : ℝ) ^ ((2 : ℝ) / 3) := by positivity
          calc
            ((p : ℝ) ^ ((2 : ℝ) / 3)) ^ 2 ≤ |g γ| ^ 2 := pow_le_pow_left₀ hnn hmem 2
            _ = (g γ) ^ 2 := sq_abs (g γ)
      _ ≤ ∑ γ : ZMod p, (g γ) ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S) fun _ _ _ ↦ sq_nonneg _
  have hmoment_int :
      4 * (∑ γ : ZMod p, (∑ α ∈ A, quadraticChar (ZMod p) (α - γ)) ^ 2) ≤ (p : ℤ) ^ 2 :=
    four_mul_sum_sq_finset_quadraticChar_sub_le hp A
  have hmoment_real : ∑ γ : ZMod p, (g γ) ^ 2 ≤ (p : ℝ) ^ 2 := by
    have hcast : 4 * (∑ γ : ZMod p, (g γ) ^ 2) ≤ (p : ℝ) ^ 2 := by
      simpa [g] using (Int.cast_le (R := ℝ)).mpr hmoment_int
    have hnn : 0 ≤ ∑ γ : ZMod p, (g γ) ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    linarith
  have hexp : (p : ℝ) ^ ((2 : ℝ) / 3) * ((p : ℝ) ^ ((2 : ℝ) / 3)) ^ 2 = (p : ℝ) ^ 2 := by
    rw [sq, ← mul_assoc, ← Real.rpow_add hp_pos, ← Real.rpow_add hp_pos]
    norm_num
  refine le_of_mul_le_mul_right ?_ hrpow_pos
  change (S.card : ℝ) * ((p : ℝ) ^ ((2 : ℝ) / 3)) ^ 2 ≤ _
  linarith

/-- Legendre-symbol formulation of the $p^{2 / 3}$ bound on the set of shifts with large
character sum. -/
theorem card_filter_abs_sum_legendreSym_ge_rpow_le {p : ℕ} [Fact p.Prime] (hp : p ≠ 2)
    (A : Finset (ZMod p)) :
    ((Finset.univ.filter fun γ : ZMod p ↦
        (p : ℝ) ^ ((2 : ℝ) / 3) ≤
          |(∑ α ∈ A, (legendreSym p ((α.val : ℤ) - (γ.val : ℤ)) : ℝ))|).card : ℝ) ≤
      (p : ℝ) ^ ((2 : ℝ) / 3) := by
  simp_rw [legendreSym_sub_val_aux]
  exact card_filter_abs_sum_quadraticChar_ge_rpow_le hp A

/-! ### Multiset and Homogeneous-Partition $\ell^1$ Character-Sum Bounds -/

/-- For any odd prime $p$ and any multiset $B$ of elements of $\mathbb{Z}/p\mathbb{Z}$, the
$\ell^1$ sum over $\gamma \in \mathbb{F}_p$ of the shifted quadratic character sum of $B$ is at
most $p \sqrt{\sum_{u \in B} \mathrm{mult}_B(u)^2}$. -/
theorem sum_abs_multiset_quadraticChar_le {p : ℕ} [Fact p.Prime] (hp : p ≠ 2)
    (B : Multiset (ZMod p)) :
    (∑ γ : ZMod p, |((B.map fun β ↦ quadraticChar (ZMod p) (β - γ)).sum : ℝ)|) ≤
      (p : ℝ) * Real.sqrt (∑ u ∈ B.toFinset, ((B.count u : ℝ) ^ 2)) := by
  let g : ZMod p → ℝ := fun γ ↦ ((B.map fun β ↦ quadraticChar (ZMod p) (β - γ)).sum : ℝ)
  have hcs :
      (∑ γ : ZMod p, |g γ|) ^ 2 ≤ (p : ℝ) * ∑ γ : ZMod p, (g γ) ^ 2 := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (ZMod p))
      (fun _ ↦ (1 : ℝ)) (fun γ ↦ |g γ|)
    simpa [one_mul, sq_abs, ZMod.card] using h
  have hmoment_int :
      (∑ γ : ZMod p, ((B.map fun β ↦ quadraticChar (ZMod p) (β - γ)).sum) ^ 2) ≤
        (p : ℤ) * ∑ u ∈ B.toFinset, ((B.count u : ℤ) ^ 2) := by
    rw [sum_sq_multiset_quadraticChar_sub hp B]
    linarith [sq_nonneg (B.card : ℤ)]
  have hmoment_real :
      ∑ γ : ZMod p, (g γ) ^ 2 ≤ (p : ℝ) * ∑ u ∈ B.toFinset, ((B.count u : ℝ) ^ 2) := by
    simpa [g] using (Int.cast_le (R := ℝ)).mpr hmoment_int
  have hsum_sq_nonneg : 0 ≤ ∑ u ∈ B.toFinset, ((B.count u : ℝ) ^ 2) :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hrhs_nonneg : 0 ≤ (p : ℝ) * Real.sqrt (∑ u ∈ B.toFinset, ((B.count u : ℝ) ^ 2)) := by
    positivity
  have hsq_le :
      (∑ γ : ZMod p, |g γ|) ^ 2 ≤
        ((p : ℝ) * Real.sqrt (∑ u ∈ B.toFinset, ((B.count u : ℝ) ^ 2))) ^ 2 := by
    calc
      (∑ γ : ZMod p, |g γ|) ^ 2 ≤ (p : ℝ) * ∑ γ : ZMod p, (g γ) ^ 2 := hcs
      _ ≤ (p : ℝ) * ((p : ℝ) * ∑ u ∈ B.toFinset, ((B.count u : ℝ) ^ 2)) := by gcongr
      _ = (p : ℝ) ^ 2 * (Real.sqrt (∑ u ∈ B.toFinset, ((B.count u : ℝ) ^ 2))) ^ 2 := by
          rw [Real.sq_sqrt hsum_sq_nonneg]
          ring
      _ = ((p : ℝ) * Real.sqrt (∑ u ∈ B.toFinset, ((B.count u : ℝ) ^ 2))) ^ 2 := by ring
  exact le_of_sq_le_sq hsq_le hrhs_nonneg

private lemma sum_sq_count_le_sum_sq_homogeneous_parts {α : Type*} [DecidableEq α]
    {B : Multiset α} {n : ℕ} {Bpart : ℕ → Multiset α}
    (hB : B = ∑ j ∈ Finset.range n, Bpart j)
    (hhom : ∀ j < n, ∀ x ∈ Bpart j, ∀ y ∈ Bpart j, x = y)
    (hdisj : ∀ i < n, ∀ j < n, i ≠ j → ∀ x ∈ Bpart i, x ∉ Bpart j) :
    ∑ u ∈ B.toFinset, ((B.count u : ℝ) ^ 2) ≤
      ∑ j ∈ Finset.range n, ((Bpart j).card : ℝ) ^ 2 := by
  have hcount_eq_card_of_mem : ∀ j < n, ∀ u ∈ Bpart j, B.count u = (Bpart j).card := by
    intro j hj u hu
    have hcountB : B.count u = ∑ i ∈ Finset.range n, (Bpart i).count u := by
      rw [hB, Multiset.count_sum']
    rw [hcountB, Finset.sum_eq_single j]
    · have hall : ∀ y ∈ Bpart j, y = u := fun y hy ↦ hhom j hj y hy u hu
      have hrep : Bpart j = Multiset.replicate (Bpart j).card u :=
        Multiset.eq_replicate.mpr ⟨rfl, hall⟩
      conv_rhs => rw [← Multiset.count_replicate_self u (Bpart j).card, ← hrep]
    · intro i hi hij
      rw [Multiset.count_eq_zero]
      intro hui
      exact hdisj i (Finset.mem_range.mp hi) j hj hij u hui hu
    · intro hjr
      exact (hjr (Finset.mem_range.mpr hj)).elim
  have hexists_part : ∀ u ∈ B.toFinset, ∃ j ∈ Finset.range n, u ∈ Bpart j := by
    intro u hu
    rw [Multiset.mem_toFinset, hB, Multiset.mem_sum] at hu
    exact hu
  classical
  let idx : α → ℕ := fun u ↦
    if hu : u ∈ B.toFinset then (hexists_part u hu).choose else 0
  have hidx_eq : ∀ u (hu : u ∈ B.toFinset), idx u = (hexists_part u hu).choose := by
    intro u hu
    dsimp only [idx]
    split_ifs
    rfl
  have hidx_mem : ∀ u (hu : u ∈ B.toFinset), idx u ∈ Finset.range n := by
    intro u hu
    rw [hidx_eq u hu]
    exact (hexists_part u hu).choose_spec.1
  have hidx_in : ∀ u (hu : u ∈ B.toFinset), u ∈ Bpart (idx u) := by
    intro u hu
    rw [hidx_eq u hu]
    exact (hexists_part u hu).choose_spec.2
  have hinj : Set.InjOn idx B.toFinset := by
    intro u₁ hu₁ u₂ hu₂ hEq
    have hj : idx u₁ < n := Finset.mem_range.mp (hidx_mem u₁ hu₁)
    have hm₁ : u₁ ∈ Bpart (idx u₁) := hidx_in u₁ hu₁
    have hm₂ : u₂ ∈ Bpart (idx u₁) := hEq ▸ hidx_in u₂ hu₂
    exact hhom (idx u₁) hj u₁ hm₁ u₂ hm₂
  calc
    ∑ u ∈ B.toFinset, ((B.count u : ℝ) ^ 2)
      = ∑ u ∈ B.toFinset, ((Bpart (idx u)).card : ℝ) ^ 2 := by
        refine Finset.sum_congr rfl fun u hu ↦ ?_
        have hj : idx u < n := Finset.mem_range.mp (hidx_mem u hu)
        rw [hcount_eq_card_of_mem (idx u) hj u (hidx_in u hu)]
    _ = ∑ j ∈ B.toFinset.image idx, ((Bpart j).card : ℝ) ^ 2 :=
        (Finset.sum_image (f := fun j ↦ ((Bpart j).card : ℝ) ^ 2) hinj).symm
    _ ≤ ∑ j ∈ Finset.range n, ((Bpart j).card : ℝ) ^ 2 := by
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ ↦ sq_nonneg _
        intro j hj
        rcases Finset.mem_image.mp hj with ⟨u, hu, rfl⟩
        exact hidx_mem u hu

/-- Homogeneous-partition formulation of the multiset $\ell^1$ character-sum bound: if a multiset
$B$ over $\mathbb{Z}/p\mathbb{Z}$ is decomposed into $n$ homogeneous parts $B_0, \dots, B_{n - 1}$
with pairwise disjoint supports, then
$\sum_{\gamma \in \mathbb{F}_p} \left|\sum_{\beta \in B} \left(\frac{\beta - \gamma}{p}\right)
\right| \le p \sqrt{\sum_{j = 0}^{n - 1} |B_j|^2}$. -/
theorem sum_abs_homogeneous_partition_quadraticChar_le {p : ℕ} [Fact p.Prime] (hp : p ≠ 2)
    (B : Multiset (ZMod p)) (n : ℕ) (Bpart : ℕ → Multiset (ZMod p))
    (hB : B = ∑ j ∈ Finset.range n, Bpart j)
    (hhom : ∀ j < n, ∀ x ∈ Bpart j, ∀ y ∈ Bpart j, x = y)
    (hdisj : ∀ i < n, ∀ j < n, i ≠ j → ∀ x ∈ Bpart i, x ∉ Bpart j) :
    (∑ γ : ZMod p, |((B.map fun β ↦ quadraticChar (ZMod p) (β - γ)).sum : ℝ)|) ≤
      (p : ℝ) * Real.sqrt (∑ j ∈ Finset.range n, ((Bpart j).card : ℝ) ^ 2) := by
  calc
    (∑ γ : ZMod p, |((B.map fun β ↦ quadraticChar (ZMod p) (β - γ)).sum : ℝ)|)
      ≤ (p : ℝ) * Real.sqrt (∑ u ∈ B.toFinset, ((B.count u : ℝ) ^ 2)) :=
        sum_abs_multiset_quadraticChar_le hp B
    _ ≤ (p : ℝ) * Real.sqrt (∑ j ∈ Finset.range n, ((Bpart j).card : ℝ) ^ 2) := by
        gcongr
        exact sum_sq_count_le_sum_sq_homogeneous_parts hB hhom hdisj

/-! ### Sharpened Prime Pólya–Vinogradov Bound and Short-Window Quadratic Residues -/

/-- The short window $\{\gamma \in \mathbb{Z}/p\mathbb{Z} :
9p / 20 \le \mathrm{val}(\gamma) \le 19p / 40\}$. -/
noncomputable def shortWindow (p : ℕ) [NeZero p] : Finset (ZMod p) :=
  Finset.univ.filter fun γ : ZMod p ↦
    (9 * (p : ℝ)) / 20 ≤ (γ.val : ℝ) ∧ (γ.val : ℝ) ≤ (19 * (p : ℝ)) / 40

/-- Explicit definition of `shortWindow`. -/
theorem shortWindow_def (p : ℕ) [NeZero p] :
    shortWindow p =
      Finset.univ.filter fun γ : ZMod p ↦
        (9 * (p : ℝ)) / 20 ≤ (γ.val : ℝ) ∧ (γ.val : ℝ) ≤ (19 * (p : ℝ)) / 40 := by
  rfl

/-- Membership characterization for `shortWindow`. -/
@[simp, grind =]
theorem mem_shortWindow_iff {p : ℕ} [NeZero p] {γ : ZMod p} :
    γ ∈ shortWindow p ↔
      (9 * (p : ℝ)) / 20 ≤ (γ.val : ℝ) ∧ (γ.val : ℝ) ≤ (19 * (p : ℝ)) / 40 := by
  simp [shortWindow]

/-- The reflected short window $\{\gamma \in \mathbb{Z}/p\mathbb{Z} :
21p / 40 \le \mathrm{val}(\gamma) \le 11p / 20\}$. -/
noncomputable def reflectedWindow (p : ℕ) [NeZero p] : Finset (ZMod p) :=
  Finset.univ.filter fun γ : ZMod p ↦
    (21 * (p : ℝ)) / 40 ≤ (γ.val : ℝ) ∧ (γ.val : ℝ) ≤ (11 * (p : ℝ)) / 20

/-- Explicit definition of `reflectedWindow`. -/
theorem reflectedWindow_def (p : ℕ) [NeZero p] :
    reflectedWindow p =
      Finset.univ.filter fun γ : ZMod p ↦
        (21 * (p : ℝ)) / 40 ≤ (γ.val : ℝ) ∧ (γ.val : ℝ) ≤ (11 * (p : ℝ)) / 20 := by
  rfl

/-- Membership characterization for `reflectedWindow`. -/
@[simp, grind =]
theorem mem_reflectedWindow_iff {p : ℕ} [NeZero p] {γ : ZMod p} :
    γ ∈ reflectedWindow p ↔
      (21 * (p : ℝ)) / 40 ≤ (γ.val : ℝ) ∧ (γ.val : ℝ) ≤ (11 * (p : ℝ)) / 20 := by
  simp [reflectedWindow]

private lemma sum_Icc_inv_le_one_add_log {M : ℕ} (hM : 1 ≤ M) :
    ∑ a ∈ Finset.Icc 1 M, (a : ℝ)⁻¹ ≤ 1 + Real.log M := by
  induction M with
  | zero => omega
  | succ k ih =>
    rcases eq_or_ne k 0 with rfl | hk
    · simp
    · have hk1 : 1 ≤ k := by omega
      rw [Finset.sum_Icc_succ_top (by omega)]
      have hstep : ((k + 1 : ℕ) : ℝ)⁻¹ ≤ Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ) := by
        have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
        have hk1_pos : (0 : ℝ) < (k + 1 : ℕ) := Nat.cast_pos.mpr (by omega)
        have hlog := Real.log_le_sub_one_of_pos (div_pos hk_pos hk1_pos)
        rw [Real.log_div hk_pos.ne' hk1_pos.ne'] at hlog
        have hsub : (k : ℝ) / ((k + 1 : ℕ) : ℝ) - 1 = -(((k + 1 : ℕ) : ℝ)⁻¹) := by
          push_cast
          field_simp
          ring
        linarith
      linarith [ih hk1]

private lemma norm_exp_two_mul_I_sub_one (α : ℝ) :
    ‖Complex.exp (((2 * α : ℝ) : ℂ) * Complex.I) - 1‖ = 2 * |Real.sin α| := by
  have hfactor :
      Complex.exp (((2 * α : ℝ) : ℂ) * Complex.I) - 1 =
        Complex.exp ((α : ℂ) * Complex.I) * (2 * (Real.sin α : ℂ) * Complex.I) := by
    have hdiff :
        Complex.exp ((α : ℂ) * Complex.I) - Complex.exp ((-(α : ℂ)) * Complex.I) =
          2 * (Real.sin α : ℂ) * Complex.I := by
      have h1 : Complex.exp ((α : ℂ) * Complex.I) =
          (Real.cos α : ℂ) + (Real.sin α : ℂ) * Complex.I := by
        simpa [Complex.ofReal_cos, Complex.ofReal_sin] using Complex.exp_mul_I (α : ℂ)
      have h2 : Complex.exp ((-(α : ℂ)) * Complex.I) =
          (Real.cos α : ℂ) - (Real.sin α : ℂ) * Complex.I := by
        have := Complex.exp_mul_I (-(α : ℂ))
        rw [Complex.cos_neg, Complex.sin_neg] at this
        simpa [Complex.ofReal_cos, Complex.ofReal_sin, sub_eq_add_neg, neg_mul] using this
      rw [h1, h2]
      ring
    calc
      Complex.exp (((2 * α : ℝ) : ℂ) * Complex.I) - 1
        = Complex.exp ((α : ℂ) * Complex.I + (α : ℂ) * Complex.I) -
            Complex.exp ((α : ℂ) * Complex.I + (-(α : ℂ)) * Complex.I) := by
          congr 1
          · congr 1
            push_cast
            ring
          · have hz : (α : ℂ) * Complex.I + -(α : ℂ) * Complex.I = 0 := by ring
            rw [hz, Complex.exp_zero]
      _ = Complex.exp ((α : ℂ) * Complex.I) *
            (Complex.exp ((α : ℂ) * Complex.I) - Complex.exp ((-(α : ℂ)) * Complex.I)) := by
          rw [Complex.exp_add, Complex.exp_add, mul_sub]
      _ = Complex.exp ((α : ℂ) * Complex.I) * (2 * (Real.sin α : ℂ) * Complex.I) := by
          rw [hdiff]
  rw [hfactor, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, norm_mul, norm_mul,
    Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, mul_one]

private lemma norm_stdAddChar (d : ℕ) [NeZero d] (x : ZMod d) :
    ‖ZMod.stdAddChar x‖ = 1 := by
  rw [ZMod.stdAddChar_apply]
  exact Circle.norm_coe _

private lemma norm_sum_Icc_stdAddChar_le_inv_sin {d : ℕ} [NeZero d] {a : ℕ}
    (ha1 : 1 ≤ a) (had : a ≤ d - 1) (lo hi : ℕ) :
    ‖∑ n ∈ Finset.Icc lo hi, ZMod.stdAddChar ((n : ZMod d) * (a : ZMod d))‖ ≤
      (Real.sin (Real.pi * a / d))⁻¹ := by
  have hd2 : 2 ≤ d := by
    have hd0 : d ≠ 0 := NeZero.ne d
    omega
  have hα_pos : 0 < Real.pi * a / d := by
    have ha_pos : (0 : ℝ) < a := Nat.cast_pos.mpr (by omega)
    have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
    positivity
  have hα_lt : Real.pi * a / d < Real.pi := by
    have had_lt : (a : ℝ) < d := by exact_mod_cast (by omega : a < d)
    have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
    rw [div_lt_iff₀ hd_pos]
    nlinarith [Real.pi_pos]
  have hsin_pos : 0 < Real.sin (Real.pi * a / d) := Real.sin_pos_of_pos_of_lt_pi hα_pos hα_lt
  by_cases hle : hi < lo
  · rw [Finset.Icc_eq_empty_of_lt hle, Finset.sum_empty, norm_zero]
    positivity
  · push Not at hle
    let N : ℕ := hi + 1 - lo
    have hreindex :
        ∑ n ∈ Finset.Icc lo hi, ZMod.stdAddChar ((n : ZMod d) * (a : ZMod d)) =
          ZMod.stdAddChar ((lo : ZMod d) * (a : ZMod d)) *
            ∑ k ∈ Finset.range N, (ZMod.stdAddChar (a : ZMod d)) ^ k := by
      rw [Finset.mul_sum]
      symm
      refine Finset.sum_nbij (fun k : ℕ ↦ lo + k) ?_ ?_ ?_ ?_
      · intro k hk
        simp only [Finset.mem_range, N] at hk
        simp only [Finset.mem_Icc]
        omega
      · intro k₁ _ k₂ _ heq
        dsimp only at heq
        omega
      · intro n hn
        simp only [Finset.mem_coe, Finset.mem_Icc] at hn
        refine ⟨n - lo, ?_, ?_⟩
        · simp only [Finset.mem_coe, Finset.mem_range, N]
          omega
        · dsimp only
          omega
      · intro k _
        have hcast :
            (((lo + k : ℕ) : ZMod d) * (a : ZMod d)) =
              (lo : ZMod d) * (a : ZMod d) + k • (a : ZMod d) := by
          rw [nsmul_eq_mul]
          push_cast
          ring
        rw [hcast, AddChar.map_add_eq_mul, AddChar.map_nsmul_eq_pow]
    have hea_ne : ZMod.stdAddChar (a : ZMod d) ≠ 1 := by
      intro h1
      rw [← (ZMod.stdAddChar (N := d)).map_zero_eq_one] at h1
      have ha0 : (a : ZMod d) = 0 := ZMod.injective_stdAddChar h1
      have hdvd : d ∣ a := (ZMod.natCast_eq_zero_iff a d).mp ha0
      have hle' : d ≤ a := Nat.le_of_dvd (by omega) hdvd
      omega
    have hdenom :
        ‖ZMod.stdAddChar (a : ZMod d) - 1‖ = 2 * Real.sin (Real.pi * a / d) := by
      have hexp : ZMod.stdAddChar (a : ZMod d) =
          Complex.exp (((2 * (Real.pi * a / d) : ℝ) : ℂ) * Complex.I) := by
        rw [← Int.cast_natCast a, ZMod.stdAddChar_coe]
        congr 1
        push_cast
        ring
      rw [hexp, norm_exp_two_mul_I_sub_one, abs_of_pos hsin_pos]
    rw [hreindex, norm_mul, norm_stdAddChar, one_mul, geom_sum_eq hea_ne, norm_div, hdenom]
    have hnum : ‖(ZMod.stdAddChar (a : ZMod d)) ^ N - 1‖ ≤ 2 := by
      calc
        ‖(ZMod.stdAddChar (a : ZMod d)) ^ N - 1‖
          ≤ ‖(ZMod.stdAddChar (a : ZMod d)) ^ N‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
        _ = 2 := by
          rw [norm_pow, norm_stdAddChar, one_pow, norm_one]
          norm_num
    calc
      ‖(ZMod.stdAddChar (a : ZMod d)) ^ N - 1‖ / (2 * Real.sin (Real.pi * a / d))
        ≤ 2 / (2 * Real.sin (Real.pi * a / d)) := by gcongr
      _ = (Real.sin (Real.pi * a / d))⁻¹ := by field_simp

private lemma sum_Icc_inv_sin_sharpened {p : ℕ} (hp677 : 677 ≤ p) :
    ∑ a ∈ Finset.Icc 1 (p - 1), (Real.sin (Real.pi * a / p))⁻¹ ≤
      (p : ℝ) * Real.log p - 2 * Real.sqrt p := by
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr (by omega)
  have hsplit_half :
      Finset.Icc 1 (p - 1) = Finset.Icc 1 (p / 2) ∪ Finset.Icc (p / 2 + 1) (p - 1) := by
    ext a
    simp only [Finset.mem_Icc, Finset.mem_union]
    omega
  have hdisj_half : Disjoint (Finset.Icc 1 (p / 2)) (Finset.Icc (p / 2 + 1) (p - 1)) := by
    refine Finset.disjoint_left.mpr fun a ha₁ ha₂ ↦ ?_
    simp only [Finset.mem_Icc] at ha₁ ha₂
    omega
  have hupper_half :
      ∑ a ∈ Finset.Icc (p / 2 + 1) (p - 1), (Real.sin (Real.pi * a / p))⁻¹ ≤
        ∑ b ∈ Finset.Icc 1 (p / 2), (Real.sin (Real.pi * b / p))⁻¹ := by
    have hbij :
        ∑ a ∈ Finset.Icc (p / 2 + 1) (p - 1), (Real.sin (Real.pi * a / p))⁻¹ =
          ∑ b ∈ Finset.Icc 1 (p - 1 - p / 2), (Real.sin (Real.pi * b / p))⁻¹ := by
      refine Finset.sum_nbij (fun a ↦ p - a) ?_ ?_ ?_ ?_
      · intro a ha
        simp only [Finset.mem_Icc] at ha ⊢
        omega
      · intro a₁ ha₁ a₂ ha₂ heq
        simp only [Finset.mem_coe, Finset.mem_Icc] at ha₁ ha₂
        dsimp only at heq
        omega
      · intro b hb
        simp only [Finset.mem_coe, Finset.mem_Icc] at hb
        refine ⟨p - b, ?_, ?_⟩
        · simp only [Finset.mem_coe, Finset.mem_Icc]
          omega
        · dsimp only
          omega
      · intro a ha
        simp only [Finset.mem_Icc] at ha
        have hsub : Real.pi * ((p - a : ℕ) : ℝ) / p = Real.pi - Real.pi * a / p := by
          rw [Nat.cast_sub (by omega)]
          field_simp
        rw [hsub, Real.sin_pi_sub]
    rw [hbij]
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun b hb ↦ ?_) (fun b hb _ ↦ ?_)
    · simp only [Finset.mem_Icc] at hb ⊢
      omega
    · simp only [Finset.mem_Icc] at hb
      have hb_pos : 0 < Real.pi * b / p := by
        have : (0 : ℝ) < b := Nat.cast_pos.mpr (by omega)
        positivity
      have hb_le : Real.pi * b / p ≤ Real.pi := by
        have : (b : ℝ) ≤ p := by exact_mod_cast (by omega : b ≤ p)
        rw [div_le_iff₀ hp_pos]
        nlinarith [Real.pi_pos]
      exact inv_nonneg.mpr (Real.sin_nonneg_of_nonneg_of_le_pi hb_pos.le hb_le)
  have hsplit_six :
      Finset.Icc 1 (p / 2) = Finset.Icc 1 (p / 6) ∪ Finset.Icc (p / 6 + 1) (p / 2) := by
    ext a
    simp only [Finset.mem_Icc, Finset.mem_union]
    omega
  have hdisj_six : Disjoint (Finset.Icc 1 (p / 6)) (Finset.Icc (p / 6 + 1) (p / 2)) := by
    refine Finset.disjoint_left.mpr fun a ha₁ ha₂ ↦ ?_
    simp only [Finset.mem_Icc] at ha₁ ha₂
    omega
  have hsmall :
      ∑ a ∈ Finset.Icc 1 (p / 6), (Real.sin (Real.pi * a / p))⁻¹ ≤
        (2 / 5 : ℝ) * (p : ℝ) * (1 + Real.log ((p / 6 : ℕ) : ℝ)) := by
    have hpt :
        ∑ a ∈ Finset.Icc 1 (p / 6), (Real.sin (Real.pi * a / p))⁻¹ ≤
          ∑ a ∈ Finset.Icc 1 (p / 6), (2 / 5 : ℝ) * (p : ℝ) * (a : ℝ)⁻¹ := by
      refine Finset.sum_le_sum fun a ha ↦ ?_
      simp only [Finset.mem_Icc] at ha
      have ha_pos : (0 : ℝ) < a := Nat.cast_pos.mpr (by omega)
      let x : ℝ := Real.pi * a / p
      have hx_pos : 0 < x := by positivity
      have hx_le : x ≤ Real.pi / 6 := by
        have h6a : (6 : ℝ) * a ≤ p := by exact_mod_cast (by omega : 6 * a ≤ p)
        dsimp only [x]
        rw [div_le_div_iff₀ hp_pos (by norm_num)]
        nlinarith [Real.pi_pos]
      have hx_lt_six_tenths : x < 6 / 10 := by
        linarith [Real.pi_lt_d2]
      have hx_sq : x ^ 2 ≤ 36 / 100 := by
        nlinarith
      have hcube : x - x ^ 3 / 6 < Real.sin x := Real.sin_gt_sub_cube hx_pos
      have hsin_ge : (5 / 2 : ℝ) * (a : ℝ) / p ≤ Real.sin x := by
        have hx_lin : (94 / 100 : ℝ) * x ≤ x - x ^ 3 / 6 := by nlinarith
        have hpi_gt : (94 / 100 : ℝ) * Real.pi > 5 / 2 := by linarith [Real.pi_gt_d2]
        have hxa : (5 / 2 : ℝ) * (a : ℝ) / p < (94 / 100 : ℝ) * x := by
          dsimp only [x]
          rw [div_lt_iff₀ hp_pos]
          have : (94 / 100 : ℝ) * (Real.pi * a / p) * p = ((94 / 100 : ℝ) * Real.pi) * a := by
            field_simp [hp_pos.ne']
          nlinarith
        linarith
      have hpos : 0 < (5 / 2 : ℝ) * (a : ℝ) / p := by positivity
      have hinv := inv_anti₀ hpos hsin_ge
      calc
        (Real.sin x)⁻¹ ≤ ((5 / 2 : ℝ) * (a : ℝ) / p)⁻¹ := hinv
        _ = (2 / 5 : ℝ) * (p : ℝ) * (a : ℝ)⁻¹ := by
          field_simp [ha_pos.ne', hp_pos.ne']
    have hM1 : 1 ≤ p / 6 := by omega
    calc
      ∑ a ∈ Finset.Icc 1 (p / 6), (Real.sin (Real.pi * a / p))⁻¹
        ≤ ∑ a ∈ Finset.Icc 1 (p / 6), (2 / 5 : ℝ) * (p : ℝ) * (a : ℝ)⁻¹ := hpt
      _ = (2 / 5 : ℝ) * (p : ℝ) * ∑ a ∈ Finset.Icc 1 (p / 6), (a : ℝ)⁻¹ := by
          rw [← Finset.mul_sum]
      _ ≤ (2 / 5 : ℝ) * (p : ℝ) * (1 + Real.log ((p / 6 : ℕ) : ℝ)) := by
          gcongr
          exact sum_Icc_inv_le_one_add_log hM1
  have hmid :
      ∑ a ∈ Finset.Icc (p / 6 + 1) (p / 2), (Real.sin (Real.pi * a / p))⁻¹ ≤
        (2 / 3 : ℝ) * (p : ℝ) + 2 := by
    have hpt :
        ∑ a ∈ Finset.Icc (p / 6 + 1) (p / 2), (Real.sin (Real.pi * a / p))⁻¹ ≤
          ∑ _a ∈ Finset.Icc (p / 6 + 1) (p / 2), (2 : ℝ) := by
      refine Finset.sum_le_sum fun a ha ↦ ?_
      simp only [Finset.mem_Icc] at ha
      let x : ℝ := Real.pi * a / p
      have hx_lo : Real.pi / 6 ≤ x := by
        have h6a : (p : ℝ) ≤ 6 * (a : ℝ) := by exact_mod_cast (by omega : p ≤ 6 * a)
        dsimp only [x]
        rw [div_le_div_iff₀ (by norm_num) hp_pos]
        nlinarith [Real.pi_pos]
      have hx_hi : x ≤ Real.pi / 2 := by
        have h2a : (2 : ℝ) * a ≤ p := by exact_mod_cast (by omega : 2 * a ≤ p)
        dsimp only [x]
        rw [div_le_div_iff₀ hp_pos (by norm_num)]
        nlinarith [Real.pi_pos]
      have hsin_ge : (1 / 2 : ℝ) ≤ Real.sin x := by
        rw [← Real.sin_pi_div_six]
        exact Real.sin_le_sin_of_le_of_le_pi_div_two
          (by linarith [Real.pi_pos]) hx_hi hx_lo
      have hinv := inv_anti₀ (by norm_num : (0 : ℝ) < 1 / 2) hsin_ge
      norm_num at hinv
      exact hinv
    have hcard : ((Finset.Icc (p / 6 + 1) (p / 2)).card : ℝ) ≤ (p : ℝ) / 3 + 1 := by
      rw [Nat.card_Icc]
      have hcnt : p / 2 + 1 - (p / 6 + 1) ≤ p / 3 + 1 := by omega
      have hcast : ((p / 2 + 1 - (p / 6 + 1) : ℕ) : ℝ) ≤ ((p / 3 : ℕ) : ℝ) + 1 := by
        exact_mod_cast hcnt
      have hdiv3 : ((p / 3 : ℕ) : ℝ) ≤ (p : ℝ) / 3 := by
        rw [le_div_iff₀ (by norm_num)]
        exact_mod_cast Nat.div_mul_le_self p 3
      linarith
    calc
      ∑ a ∈ Finset.Icc (p / 6 + 1) (p / 2), (Real.sin (Real.pi * a / p))⁻¹
        ≤ ∑ _a ∈ Finset.Icc (p / 6 + 1) (p / 2), (2 : ℝ) := hpt
      _ = 2 * ((Finset.Icc (p / 6 + 1) (p / 2)).card : ℝ) := by
          simp [mul_comm]
      _ ≤ 2 * ((p : ℝ) / 3 + 1) := by gcongr
      _ = (2 / 3 : ℝ) * (p : ℝ) + 2 := by ring
  have hlog_div6 : Real.log ((p / 6 : ℕ) : ℝ) ≤ Real.log p - (179 / 100 : ℝ) := by
    have hp6_pos : (0 : ℝ) < (p / 6 : ℕ) := Nat.cast_pos.mpr (by omega)
    have hp6_le : ((p / 6 : ℕ) : ℝ) ≤ (p : ℝ) / 6 := by
      rw [le_div_iff₀ (by norm_num)]
      exact_mod_cast Nat.div_mul_le_self p 6
    have hlog6 : (179 / 100 : ℝ) < Real.log 6 := by
      have h6 : (6 : ℝ) = 2 * 3 := by norm_num
      rw [h6, Real.log_mul (by norm_num) (by norm_num)]
      linarith [Real.log_two_gt_d9, Real.log_three_gt_d9]
    calc
      Real.log ((p / 6 : ℕ) : ℝ) ≤ Real.log ((p : ℝ) / 6) := Real.log_le_log hp6_pos hp6_le
      _ = Real.log p - Real.log 6 := Real.log_div hp_pos.ne' (by norm_num)
      _ ≤ Real.log p - (179 / 100 : ℝ) := by linarith
  have hp677_real : (677 : ℝ) ≤ p := by exact_mod_cast hp677
  have hlog_p_ge : (62 / 10 : ℝ) < Real.log p := by
    have h512 : (512 : ℝ) ≤ p := by exact_mod_cast (by omega : 512 ≤ p)
    have hlog512 : Real.log 512 = 9 * Real.log 2 := by
      have hpow : (512 : ℝ) = (2 : ℝ) ^ (9 : ℕ) := by norm_num
      rw [hpow, Real.log_pow]
      norm_num
    have hle : Real.log 512 ≤ Real.log p := Real.log_le_log (by norm_num) h512
    linarith [Real.log_two_gt_d9]
  have hsqrt_p_ge : (26 : ℝ) ≤ Real.sqrt p := by
    have hsq : (26 : ℝ) ^ 2 ≤ p := by linarith
    exact Real.le_sqrt_of_sq_le hsq
  have htwo_sqrt : 2 * Real.sqrt p ≤ (2 / 26 : ℝ) * (p : ℝ) := by
    have hmul : 26 * Real.sqrt p ≤ Real.sqrt p * Real.sqrt p := by
      gcongr
    rw [Real.mul_self_sqrt (Nat.cast_nonneg p)] at hmul
    linarith
  have hhalf_sum :
      ∑ a ∈ Finset.Icc 1 (p / 2), (Real.sin (Real.pi * a / p))⁻¹ ≤
        (2 / 5 : ℝ) * (p : ℝ) * Real.log p + (268 / 750 : ℝ) * (p : ℝ) + 2 := by
    rw [hsplit_six, Finset.sum_union hdisj_six]
    nlinarith [hsmall, hmid, hlog_div6]
  calc
    ∑ a ∈ Finset.Icc 1 (p - 1), (Real.sin (Real.pi * a / p))⁻¹
      = (∑ a ∈ Finset.Icc 1 (p / 2), (Real.sin (Real.pi * a / p))⁻¹) +
          ∑ a ∈ Finset.Icc (p / 2 + 1) (p - 1), (Real.sin (Real.pi * a / p))⁻¹ := by
        rw [hsplit_half, Finset.sum_union hdisj_half]
    _ ≤ 2 * ∑ a ∈ Finset.Icc 1 (p / 2), (Real.sin (Real.pi * a / p))⁻¹ := by linarith
    _ ≤ 2 * ((2 / 5 : ℝ) * (p : ℝ) * Real.log p + (268 / 750 : ℝ) * (p : ℝ) + 2) := by gcongr
    _ ≤ (p : ℝ) * Real.log p - 2 * Real.sqrt p := by
        nlinarith [hlog_p_ge, htwo_sqrt, hp677_real]

private lemma abs_sum_Icc_quadraticChar_sub_le {p : ℕ} [Fact p.Prime] (hp : p ≠ 2)
    (hp677 : 677 ≤ p) (lo hi : ℕ) (β' : ZMod p) :
    |(∑ n ∈ Finset.Icc lo hi, (quadraticChar (ZMod p) (β' - (n : ZMod p)) : ℝ))| ≤
      Real.sqrt p * Real.log p - 2 := by
  let χc : MulChar (ZMod p) ℂ := (quadraticChar (ZMod p)).ringHomComp (Int.castRingHom ℂ)
  let e : AddChar (ZMod p) ℂ := ZMod.stdAddChar
  have hχ_ne : χc ≠ 1 :=
    (MulChar.ringHomComp_ne_one_iff Int.cast_injective).mpr
      (quadraticChar_ne_one (ringChar_zmod_ne_two hp))
  have hχ_quad : χc.IsQuadratic := (quadraticChar_isQuadratic (ZMod p)).comp _
  have he_prim : e.IsPrimitive := ZMod.isPrimitive_stdAddChar p
  have hg_sq : gaussSum χc e ^ 2 = χc (-1) * (p : ℂ) := by
    simpa [ZMod.card] using gaussSum_sq hχ_ne hχ_quad he_prim
  have hχ_neg_one_norm : ‖χc (-1)‖ = 1 := by
    have hq := quadraticChar_dichotomy (F := ZMod p)
      (neg_ne_zero.mpr (one_ne_zero : (1 : ZMod p) ≠ 0))
    rcases hq with h1 | h1 <;> simp [χc, h1]
  have hg_norm : ‖gaussSum χc e‖ = Real.sqrt p := by
    have hnsq : ‖gaussSum χc e‖ ^ 2 = (p : ℝ) := by
      rw [← norm_pow, hg_sq, norm_mul, hχ_neg_one_norm, one_mul, Complex.norm_natCast]
    rw [← Real.sqrt_sq (norm_nonneg (gaussSum χc e)), hnsq]
  have hpt (x : ZMod p) :
      χc x * gaussSum χc e = ∑ y : ZMod p, χc y * e (x * y) := by
    by_cases hx : x = 0
    · subst hx
      simp [MulChar.map_zero, MulChar.sum_eq_zero_of_ne_one hχ_ne]
    · let u : (ZMod p)ˣ := Units.mk0 x hx
      have hgs : χc u * gaussSum χc (e.mulShift u) = gaussSum χc e := gaussSum_mulShift χc e u
      have hu_sq : χc u * χc u = 1 := by
        rw [← sq, ← MulChar.pow_apply_coe χc 2 u, hχ_quad.sq_eq_one, MulChar.one_apply_coe]
      have hshift : χc u * gaussSum χc e = gaussSum χc (e.mulShift u) := by
        calc
          χc u * gaussSum χc e = χc u * (χc u * gaussSum χc (e.mulShift u)) := by rw [hgs]
          _ = (χc u * χc u) * gaussSum χc (e.mulShift u) := (mul_assoc _ _ _).symm
          _ = gaussSum χc (e.mulShift u) := by rw [hu_sq, one_mul]
      simpa [u, gaussSum, AddChar.mulShift_apply] using hshift
  have hident :
      (∑ n ∈ Finset.Icc lo hi, χc (β' - (n : ZMod p))) * gaussSum χc e =
        ∑ a ∈ Finset.Icc 1 (p - 1),
          (χc (-1) * χc (a : ZMod p) * e (-(β' * (a : ZMod p)))) *
            ∑ n ∈ Finset.Icc lo hi, e ((n : ZMod p) * (a : ZMod p)) := by
    calc
      (∑ n ∈ Finset.Icc lo hi, χc (β' - (n : ZMod p))) * gaussSum χc e
        = ∑ n ∈ Finset.Icc lo hi, χc (β' - (n : ZMod p)) * gaussSum χc e :=
          Finset.sum_mul _ _ _
      _ = ∑ n ∈ Finset.Icc lo hi, ∑ y : ZMod p, χc y * e ((β' - (n : ZMod p)) * y) := by
          simp_rw [hpt]
      _ = ∑ y : ZMod p, ∑ n ∈ Finset.Icc lo hi, χc y * e ((β' - (n : ZMod p)) * y) :=
          Finset.sum_comm
      _ = ∑ z : ZMod p, ∑ n ∈ Finset.Icc lo hi, χc (-z) * e ((β' - (n : ZMod p)) * (-z)) := by
          refine Fintype.sum_equiv (Equiv.neg (ZMod p)) _ _ fun y ↦ ?_
          simp
      _ = ∑ z : ZMod p,
            (χc (-1) * χc z * e (-(β' * z))) *
              ∑ n ∈ Finset.Icc lo hi, e ((n : ZMod p) * z) := by
          refine Finset.sum_congr rfl fun z _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun n _ ↦ ?_
          have hneg : (-z : ZMod p) = (-1 : ZMod p) * z := by ring
          have harg : (β' - (n : ZMod p)) * (-z) = -(β' * z) + (n : ZMod p) * z := by ring
          have hχneg : χc (-z) = χc (-1) * χc z := by rw [hneg, map_mul]
          rw [hχneg, harg, AddChar.map_add_eq_mul]
          ring
      _ = ∑ a ∈ Finset.range p,
            (χc (-1) * χc (a : ZMod p) * e (-(β' * (a : ZMod p)))) *
              ∑ n ∈ Finset.Icc lo hi, e ((n : ZMod p) * (a : ZMod p)) := by
          refine Finset.sum_nbij ZMod.val ?_ ?_ ?_ ?_
          · intro z _
            exact Finset.mem_range.mpr (ZMod.val_lt z)
          · intro z₁ _ z₂ _ hv
            exact ZMod.val_injective p hv
          · intro a ha
            exact ⟨(a : ZMod p), Finset.mem_coe.mpr (Finset.mem_univ _),
              ZMod.val_natCast_of_lt (Finset.mem_range.mp (Finset.mem_coe.mp ha))⟩
          · intro z _
            rw [ZMod.natCast_zmod_val]
      _ = ∑ a ∈ Finset.Icc 1 (p - 1),
            (χc (-1) * χc (a : ZMod p) * e (-(β' * (a : ZMod p)))) *
              ∑ n ∈ Finset.Icc lo hi, e ((n : ZMod p) * (a : ZMod p)) := by
          have hrange : Finset.range p = insert 0 (Finset.Icc 1 (p - 1)) := by
            ext a
            simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
            omega
          rw [hrange, Finset.sum_insert (by simp)]
          simp [MulChar.map_zero]
  have hχ_norm_le_one (x : ZMod p) : ‖χc x‖ ≤ 1 := by
    rcases quadraticChar_isQuadratic (ZMod p) x with h0 | h1 | hm1
    · simp [χc, h0]
    · simp [χc, h1]
    · simp [χc, hm1]
  have hnorm_eq_abs :
      ‖∑ n ∈ Finset.Icc lo hi, χc (β' - (n : ZMod p))‖ =
        |(∑ n ∈ Finset.Icc lo hi, (quadraticChar (ZMod p) (β' - (n : ZMod p)) : ℝ))| := by
    have hcast :
        (∑ n ∈ Finset.Icc lo hi, χc (β' - (n : ZMod p))) =
          (((∑ n ∈ Finset.Icc lo hi,
              (quadraticChar (ZMod p) (β' - (n : ZMod p)) : ℝ)) : ℝ) : ℂ) := by
      push_cast
      rfl
    rw [hcast, Complex.norm_real, Real.norm_eq_abs]
  have hsqrt_pos : 0 < Real.sqrt p := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega))
  refine le_of_mul_le_mul_right ?_ hsqrt_pos
  calc
    |(∑ n ∈ Finset.Icc lo hi, (quadraticChar (ZMod p) (β' - (n : ZMod p)) : ℝ))| * Real.sqrt p
      = ‖(∑ n ∈ Finset.Icc lo hi, χc (β' - (n : ZMod p))) * gaussSum χc e‖ := by
        rw [norm_mul, hg_norm, hnorm_eq_abs]
    _ = ‖∑ a ∈ Finset.Icc 1 (p - 1),
          (χc (-1) * χc (a : ZMod p) * e (-(β' * (a : ZMod p)))) *
            ∑ n ∈ Finset.Icc lo hi, e ((n : ZMod p) * (a : ZMod p))‖ := by
        rw [hident]
    _ ≤ ∑ a ∈ Finset.Icc 1 (p - 1),
          ‖(χc (-1) * χc (a : ZMod p) * e (-(β' * (a : ZMod p)))) *
            ∑ n ∈ Finset.Icc lo hi, e ((n : ZMod p) * (a : ZMod p))‖ :=
        norm_sum_le _ _
    _ ≤ ∑ a ∈ Finset.Icc 1 (p - 1), (Real.sin (Real.pi * a / p))⁻¹ := by
        refine Finset.sum_le_sum fun a ha ↦ ?_
        simp only [Finset.mem_Icc] at ha
        rw [norm_mul, norm_mul, norm_mul, hχ_neg_one_norm, one_mul, norm_stdAddChar, mul_one]
        calc
          ‖χc (a : ZMod p)‖ *
              ‖∑ n ∈ Finset.Icc lo hi, e ((n : ZMod p) * (a : ZMod p))‖
            ≤ 1 * (Real.sin (Real.pi * a / p))⁻¹ := by
              gcongr
              · exact hχ_norm_le_one _
              · exact norm_sum_Icc_stdAddChar_le_inv_sin ha.1 ha.2 lo hi
          _ = (Real.sin (Real.pi * a / p))⁻¹ := one_mul _
    _ ≤ (p : ℝ) * Real.log p - 2 * Real.sqrt p := sum_Icc_inv_sin_sharpened hp677
    _ = (Real.sqrt p * Real.log p - 2) * Real.sqrt p := by
        have hsq : Real.sqrt p * Real.sqrt p = (p : ℝ) := Real.mul_self_sqrt (Nat.cast_nonneg p)
        linear_combination -Real.log p * hsq

private lemma prime_ge_677_of_short_bound_pos {p : ℕ} [Fact p.Prime] (hp : p ≠ 2)
    (hpos : 0 < (p : ℝ) / 80 - (1 / 2 : ℝ) * Real.sqrt p * Real.log p) :
    677 ≤ p := by
  by_contra hlt
  push Not at hlt
  have hp_prime : p.Prime := Fact.out
  have hp3 : 3 ≤ p := by
    have := hp_prime.two_le
    omega
  have hp_real_pos : (0 : ℝ) < p := Nat.cast_pos.mpr (by omega)
  have hsqrt_le : Real.sqrt p ≤ 26 := by
    refine Real.sqrt_le_iff.mpr ⟨by norm_num, ?_⟩
    have : (p : ℝ) ≤ 676 := by exact_mod_cast (by omega : p ≤ 676)
    linarith
  have hlog_ge : Real.log 3 ≤ Real.log p :=
    Real.log_le_log (by norm_num) (by exact_mod_cast hp3)
  have hlog_gt : (1 : ℝ) < Real.log p := by
    linarith [Real.log_three_gt_d9]
  have hmul : Real.sqrt p * Real.sqrt p = (p : ℝ) := Real.mul_self_sqrt (Nat.cast_nonneg p)
  have hsqrt_pos : 0 < Real.sqrt p := Real.sqrt_pos.mpr hp_real_pos
  have h40 : 40 * Real.log p < Real.sqrt p := by
    nlinarith
  linarith

private lemma two_mul_card_filter_quadraticChar_sub_eq_one {p : ℕ} [Fact p.Prime]
    (W : Finset (ZMod p)) (β' : ZMod p) :
    2 * ((W.filter fun γ ↦ quadraticChar (ZMod p) (β' - γ) = 1).card : ℤ) =
      (W.card : ℤ) - (if β' ∈ W then 1 else 0) +
        ∑ γ ∈ W, quadraticChar (ZMod p) (β' - γ) := by
  have hterm :
      ∑ γ ∈ W, ((1 : ℤ) + quadraticChar (ZMod p) (β' - γ)) =
        ∑ γ ∈ W,
          (if γ = β' then 1
           else if quadraticChar (ZMod p) (β' - γ) = 1 then 2 else 0) := by
    refine Finset.sum_congr rfl fun γ _ ↦ ?_
    by_cases hγ : γ = β'
    · subst hγ
      simp
    · have hsub : β' - γ ≠ 0 := sub_ne_zero.mpr (Ne.symm hγ)
      rcases quadraticChar_dichotomy hsub with h1 | h1 <;> simp [hγ, h1]
  have hlhs :
      ∑ γ ∈ W, ((1 : ℤ) + quadraticChar (ZMod p) (β' - γ)) =
        (W.card : ℤ) + ∑ γ ∈ W, quadraticChar (ZMod p) (β' - γ) := by
    rw [Finset.sum_add_distrib]
    simp
  have hrhs :
      ∑ γ ∈ W,
          (if γ = β' then (1 : ℤ)
           else if quadraticChar (ZMod p) (β' - γ) = 1 then 2 else 0) =
        (if β' ∈ W then 1 else 0) +
          2 * ((W.filter fun γ ↦ quadraticChar (ZMod p) (β' - γ) = 1).card : ℤ) := by
    have hsplit :
        ∀ γ ∈ W,
          (if γ = β' then (1 : ℤ)
           else if quadraticChar (ZMod p) (β' - γ) = 1 then 2 else 0) =
            (if γ = β' then 1 else 0) +
              (if quadraticChar (ZMod p) (β' - γ) = 1 then 2 else 0) := by
      intro γ _
      by_cases hγ : γ = β'
      · subst hγ
        simp
      · simp [hγ]
    rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq' W β']
    congr 1
    rw [← Finset.sum_filter]
    simp [mul_comm]
  linarith

private lemma injOn_natCast_Icc {p lo hi : ℕ} (hhi : hi < p) :
    Set.InjOn (fun n : ℕ ↦ (n : ZMod p)) (Finset.Icc lo hi) := by
  intro n₁ hn₁ n₂ hn₂ heq
  have h1 : n₁ < p := lt_of_le_of_lt (Finset.mem_Icc.mp hn₁).2 hhi
  have h2 : n₂ < p := lt_of_le_of_lt (Finset.mem_Icc.mp hn₂).2 hhi
  have hv := congrArg ZMod.val heq
  rwa [ZMod.val_natCast_of_lt h1, ZMod.val_natCast_of_lt h2] at hv

private lemma card_window_of_real_bounds {p : ℕ} [NeZero p] {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b < p) :
    let W : Finset (ZMod p) :=
      Finset.univ.filter fun γ : ZMod p ↦ a ≤ (γ.val : ℝ) ∧ (γ.val : ℝ) ≤ b
    let lo : ℕ := ⌈a⌉₊
    let hi : ℕ := ⌊b⌋₊
    hi < p ∧
      b - a - 1 ≤ ((Finset.Icc lo hi).card : ℝ) ∧
      W = (Finset.Icc lo hi).image (fun n : ℕ ↦ (n : ZMod p)) ∧
      W.card = (Finset.Icc lo hi).card := by
  intro W lo hi
  have hb_nonneg : 0 ≤ b := ha.trans hab
  have hhi_le_b : (hi : ℝ) ≤ b := Nat.floor_le hb_nonneg
  have hhi_lt_p : hi < p := by exact_mod_cast hhi_le_b.trans_lt hb
  have hlo_lt : (lo : ℝ) < a + 1 := Nat.ceil_lt_add_one ha
  have hhi_gt : b - 1 < (hi : ℝ) := Nat.sub_one_lt_floor b
  have hcard_ge : b - a - 1 ≤ ((Finset.Icc lo hi).card : ℝ) := by
    by_cases hle : lo ≤ hi
    · rw [Nat.card_Icc]
      have hcast : ((hi + 1 - lo : ℕ) : ℝ) = (hi : ℝ) + 1 - (lo : ℝ) := by
        rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one]
      linarith
    · push Not at hle
      rw [Finset.Icc_eq_empty_of_lt hle, Finset.card_empty, Nat.cast_zero]
      have hdiff : (hi : ℝ) + 1 ≤ (lo : ℝ) := by exact_mod_cast hle
      linarith
  have himg : W = (Finset.Icc lo hi).image (fun n : ℕ ↦ (n : ZMod p)) := by
    ext γ
    simp only [W, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_Icc]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨γ.val, ⟨Nat.ceil_le.mpr h1, Nat.le_floor h2⟩, ZMod.natCast_zmod_val γ⟩
    · rintro ⟨n, ⟨hn1, hn2⟩, rfl⟩
      rw [ZMod.val_natCast_of_lt (lt_of_le_of_lt hn2 hhi_lt_p)]
      exact ⟨(Nat.le_ceil a).trans (by exact_mod_cast hn1),
        (by exact_mod_cast hn2 : (n : ℝ) ≤ hi).trans hhi_le_b⟩
  refine ⟨hhi_lt_p, hcard_ge, himg, ?_⟩
  rw [himg, Finset.card_image_of_injOn (injOn_natCast_Icc hhi_lt_p)]

private lemma card_window_quadraticChar_sub_eq_one_ge_of_length {p : ℕ} [Fact p.Prime]
    (hp : p ≠ 2) {a b : ℝ} (ha : 0 ≤ a) (hb : b < p) (hlen : b - a = (p : ℝ) / 40)
    (β' : ZMod p) :
    let W : Finset (ZMod p) :=
      Finset.univ.filter fun γ : ZMod p ↦ a ≤ (γ.val : ℝ) ∧ (γ.val : ℝ) ≤ b
    (p : ℝ) / 80 - (1 / 2 : ℝ) * Real.sqrt p * Real.log p ≤
      ((W.filter fun γ ↦ quadraticChar (ZMod p) (β' - γ) = 1).card : ℝ) := by
  intro W
  by_cases hneg : (p : ℝ) / 80 - (1 / 2 : ℝ) * Real.sqrt p * Real.log p ≤ 0
  · exact hneg.trans (Nat.cast_nonneg _)
  · push Not at hneg
    have hp677 : 677 ≤ p := prime_ge_677_of_short_bound_pos hp hneg
    have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr (by omega)
    obtain ⟨hhi_lt_p, hcard_ge, himg, hWcard⟩ := card_window_of_real_bounds ha (by linarith) hb
    let lo : ℕ := ⌈a⌉₊
    let hi : ℕ := ⌊b⌋₊
    have hsum_eq :
        (∑ γ ∈ W, (quadraticChar (ZMod p) (β' - γ) : ℝ)) =
          ∑ n ∈ Finset.Icc lo hi, (quadraticChar (ZMod p) (β' - (n : ZMod p)) : ℝ) := by
      change (∑ γ ∈ (Finset.univ.filter fun γ : ZMod p ↦ a ≤ (γ.val : ℝ) ∧ (γ.val : ℝ) ≤ b),
        (quadraticChar (ZMod p) (β' - γ) : ℝ)) = _
      rw [himg, Finset.sum_image (injOn_natCast_Icc hhi_lt_p)]
    have hsum_ge :
        -(Real.sqrt p * Real.log p - 2) ≤
          ∑ γ ∈ W, (quadraticChar (ZMod p) (β' - γ) : ℝ) :=
      neg_le_of_abs_le (hsum_eq ▸ abs_sum_Icc_quadraticChar_sub_le hp hp677 lo hi β')
    have hid_real :
        2 * ((W.filter fun γ ↦ quadraticChar (ZMod p) (β' - γ) = 1).card : ℝ) =
          (W.card : ℝ) - (if β' ∈ W then (1 : ℝ) else 0) +
            ∑ γ ∈ W, (quadraticChar (ZMod p) (β' - γ) : ℝ) := by
      exact_mod_cast two_mul_card_filter_quadraticChar_sub_eq_one W β'
    have hite_le : (if β' ∈ W then (1 : ℝ) else 0) ≤ 1 := by split_ifs <;> norm_num
    have hWcard_ge : (p : ℝ) / 40 - 1 ≤ (W.card : ℝ) := by
      change (p : ℝ) / 40 - 1 ≤
        ((Finset.univ.filter fun γ : ZMod p ↦ a ≤ (γ.val : ℝ) ∧ (γ.val : ℝ) ≤ b).card : ℝ)
      rw [hWcard]
      linarith
    linarith

/-- For every odd prime $p$ and every $\beta' \in \mathbb{F}_p$, the number of elements
$\gamma \in [9p / 20, 19p / 40] \cap \mathbb{F}_p$ such that $\beta' - \gamma$ is a quadratic
residue modulo $p$ is at least $\frac{p}{80} - \frac{1}{2} \sqrt{p} \log p$. -/
theorem card_shortWindow_quadraticChar_sub_eq_one_ge {p : ℕ} [Fact p.Prime] (hp : p ≠ 2)
    (β' : ZMod p) :
    (p : ℝ) / 80 - (1 / 2 : ℝ) * Real.sqrt p * Real.log p ≤
      (((shortWindow p).filter fun γ ↦ quadraticChar (ZMod p) (β' - γ) = 1).card : ℝ) := by
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  exact card_window_quadraticChar_sub_eq_one_ge_of_length hp
    (a := (9 * (p : ℝ)) / 20) (b := (19 * (p : ℝ)) / 40)
    (by positivity) (by linarith) (by ring) β'

/-- Reflected-window companion: for every odd prime $p$ and every $\beta' \in \mathbb{F}_p$, the
number of elements $\gamma \in [21p / 40, 11p / 20] \cap \mathbb{F}_p$ such that $\beta' - \gamma$
is a quadratic residue modulo $p$ is at least $\frac{p}{80} - \frac{1}{2} \sqrt{p} \log p$. -/
theorem card_reflectedWindow_quadraticChar_sub_eq_one_ge {p : ℕ} [Fact p.Prime] (hp : p ≠ 2)
    (β' : ZMod p) :
    (p : ℝ) / 80 - (1 / 2 : ℝ) * Real.sqrt p * Real.log p ≤
      (((reflectedWindow p).filter fun γ ↦ quadraticChar (ZMod p) (β' - γ) = 1).card : ℝ) := by
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  exact card_window_quadraticChar_sub_eq_one_ge_of_length hp
    (a := (21 * (p : ℝ)) / 40) (b := (11 * (p : ℝ)) / 20)
    (by positivity) (by linarith) (by ring) β'

private lemma zmod_val_neg_of_ne_zero {p : ℕ} [NeZero p] {x : ZMod p} (hx : x ≠ 0) :
    (-x).val = p - x.val := by
  have hx_pos : 0 < x.val := Nat.pos_of_ne_zero ((ZMod.val_eq_zero x).not.mpr hx)
  have hx_lt : x.val < p := ZMod.val_lt x
  have hcast : ((p - x.val : ℕ) : ZMod p) = -x := by
    rw [Nat.cast_sub hx_lt.le, ZMod.natCast_self, zero_sub, ZMod.natCast_zmod_val]
  rw [← hcast, ZMod.val_natCast_of_lt (by omega)]

private lemma window_neg_bijection {p : ℕ} [NeZero p] :
    (shortWindow p).map ⟨Neg.neg, neg_injective⟩ = reflectedWindow p := by
  ext x
  simp only [Finset.mem_map, Function.Embedding.coeFn_mk, mem_shortWindow_iff,
    mem_reflectedWindow_iff]
  have hp_pos : 0 < p := NeZero.pos p
  have hp_real : (0 : ℝ) < p := Nat.cast_pos.mpr hp_pos
  constructor
  · rintro ⟨γ, ⟨h1, h2⟩, rfl⟩
    have hγ0 : γ ≠ 0 := fun h0 ↦ by
      rw [h0, ZMod.val_zero, Nat.cast_zero] at h1
      linarith
    rw [zmod_val_neg_of_ne_zero hγ0, Nat.cast_sub (ZMod.val_lt γ).le]
    constructor <;> linarith
  · rintro ⟨h1, h2⟩
    refine ⟨-x, ?_, neg_neg x⟩
    have hx0 : x ≠ 0 := fun h0 ↦ by
      rw [h0, ZMod.val_zero, Nat.cast_zero] at h1
      linarith
    rw [zmod_val_neg_of_ne_zero hx0, Nat.cast_sub (ZMod.val_lt x).le]
    constructor <;> linarith

/-- Reversed-difference companion on `shortWindow p`: for every odd prime $p$ and every
$\gamma \in \mathbb{F}_p$, the number of $\beta \in [9p / 20, 19p / 40] \cap \mathbb{F}_p$ such
that $\beta - \gamma$ is a quadratic residue modulo $p$ is at least
$\frac{p}{80} - \frac{1}{2} \sqrt{p} \log p$. -/
theorem card_shortWindow_quadraticChar_rev_eq_one_ge {p : ℕ} [Fact p.Prime] (hp : p ≠ 2)
    (γ : ZMod p) :
    (p : ℝ) / 80 - (1 / 2 : ℝ) * Real.sqrt p * Real.log p ≤
      (((shortWindow p).filter fun β ↦ quadraticChar (ZMod p) (β - γ) = 1).card : ℝ) := by
  have hcard :
      ((shortWindow p).filter fun β ↦ quadraticChar (ZMod p) (β - γ) = 1).card =
        ((reflectedWindow p).filter fun u ↦ quadraticChar (ZMod p) ((-γ) - u) = 1).card := by
    rw [← window_neg_bijection, Finset.filter_map, Finset.card_map]
    congr 1
    ext β
    simp [sub_eq_add_neg, add_comm]
  rw [hcard]
  exact card_reflectedWindow_quadraticChar_sub_eq_one_ge hp (-γ)

/-- Reversed-difference companion on `reflectedWindow p`: for every odd prime $p$ and every
$\gamma \in \mathbb{F}_p$, the number of $\beta \in [21p / 40, 11p / 20] \cap \mathbb{F}_p$ such
that $\beta - \gamma$ is a quadratic residue modulo $p$ is at least
$\frac{p}{80} - \frac{1}{2} \sqrt{p} \log p$. -/
theorem card_reflectedWindow_quadraticChar_rev_eq_one_ge {p : ℕ} [Fact p.Prime] (hp : p ≠ 2)
    (γ : ZMod p) :
    (p : ℝ) / 80 - (1 / 2 : ℝ) * Real.sqrt p * Real.log p ≤
      (((reflectedWindow p).filter fun β ↦ quadraticChar (ZMod p) (β - γ) = 1).card : ℝ) := by
  have hcard :
      ((reflectedWindow p).filter fun u ↦ quadraticChar (ZMod p) (u - γ) = 1).card =
        ((shortWindow p).filter fun β ↦ quadraticChar (ZMod p) ((-γ) - β) = 1).card := by
    rw [← window_neg_bijection, Finset.filter_map, Finset.card_map]
    congr 1
    ext β
    simp [sub_eq_add_neg, add_comm]
  rw [hcard]
  exact card_shortWindow_quadraticChar_sub_eq_one_ge hp (-γ)

/-- Equivalence between `quadraticChar (ZMod p) x = 1` and `x` being a nonzero square (`IsSquare`)
in `ZMod p` (`main.tex` line 186). -/
theorem quadraticChar_eq_one_iff_ne_zero_and_isSquare {p : ℕ} [Fact p.Prime] (x : ZMod p) :
    quadraticChar (ZMod p) x = 1 ↔ x ≠ 0 ∧ IsSquare x := by
  by_cases hx : x = 0
  · subst hx
    simp
  · exact ⟨fun h ↦ ⟨hx, (quadraticChar_one_iff_isSquare hx).mp h⟩,
      fun h ↦ (quadraticChar_one_iff_isSquare hx).mpr h.2⟩

/-- `IsSquare` formulation of Lemma 3.3 (`main.tex` lines 481–483): for every odd prime $p$ and
every $\beta' \in \mathbb{F}_p$, at least $\frac{p}{80} - \frac{1}{2} \sqrt{p} \log p$ elements
$\gamma \in \mathrm{shortWindow}(p)$ satisfy $\beta' - \gamma \ne 0$ and `IsSquare (β' - γ)`. -/
theorem card_shortWindow_isSquare_sub_ge {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) (β' : ZMod p) :
    (p : ℝ) / 80 - (1 / 2 : ℝ) * Real.sqrt p * Real.log p ≤
      (((shortWindow p).filter fun γ ↦ β' - γ ≠ 0 ∧ IsSquare (β' - γ)).card : ℝ) := by
  simp_rw [← quadraticChar_eq_one_iff_ne_zero_and_isSquare]
  exact card_shortWindow_quadraticChar_sub_eq_one_ge hp β'

/-- Reversed `IsSquare` formulation of Lemma 3.3 (`main.tex` lines 481–483): for every odd prime
$p$ and every $\gamma \in \mathbb{F}_p$, at least $\frac{p}{80} - \frac{1}{2} \sqrt{p} \log p$
elements $\beta \in \mathrm{shortWindow}(p)$ satisfy $\beta - \gamma \ne 0$ and
`IsSquare (β - γ)`. -/
theorem card_shortWindow_isSquare_rev_ge {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) (γ : ZMod p) :
    (p : ℝ) / 80 - (1 / 2 : ℝ) * Real.sqrt p * Real.log p ≤
      (((shortWindow p).filter fun β ↦ β - γ ≠ 0 ∧ IsSquare (β - γ)).card : ℝ) := by
  simp_rw [← quadraticChar_eq_one_iff_ne_zero_and_isSquare]
  exact card_shortWindow_quadraticChar_rev_eq_one_ge hp γ

end Papers.arxiv_2409_16437
