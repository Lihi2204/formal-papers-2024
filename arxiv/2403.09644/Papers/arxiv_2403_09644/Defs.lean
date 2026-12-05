module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Konstantinos Gaitanas, "An extension of
   Wilson's Theorem", arXiv:2403.09644 (v1), https://arxiv.org/abs/2403.09644v1. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs

import Mathlib.Data.Nat.Multiplicity
import Mathlib.Data.ZMod.Factorial
import Mathlib.Tactic.Linarith

/-!
# Core Definitions and Combinatorial Identities for Gaitanas's Wilson Theorem Extension

This module defines the combinatorial subset-product sums, coprime factorials, and modular
congruence predicates used throughout Konstantinos Gaitanas's paper *An extension of Wilson's
Theorem* (`arXiv:2403.09644v1`), together with their basic evaluation lemmas, complement duality,
floor bounds, and $p$-adic valuation estimates via Legendre's formula.

## Main declarations

- `Papers.arxiv_2403_09644.subsetProdSum`: the sum $\sum_{M \in \mathcal{N}[k]} M$ of products
  of all $k$-element subsets of $\{1, \ldots, n - 1\}$.
- `Papers.arxiv_2403_09644.coprimeFactorial`: the restricted factorial
  $(n - 1)!_p = \prod_{1 \le m < n,\, p \nmid m} m$.
- `Papers.arxiv_2403_09644.wilsonExtensionModEq`: the modular congruence
  $((-1)^c + \sum_{M \in \mathcal{N}[n - 1 - c]} M) \cdot (c + 1) \equiv 0 \pmod{n}$.
- `Papers.arxiv_2403_09644.subsetProdSum_sub_eq_sum_div`: complement duality
  $\sum_{M \in \mathcal{N}[n - 1 - c]} M = \sum_{M \in \mathcal{N}[c]} \frac{(n - 1)!}{M}$.
- `Papers.arxiv_2403_09644.floor_pred_div_ge`: floor inequality
  $\lfloor \frac{n - 1}{k} \rfloor \ge \frac{n}{k} - 1$ for $1 \le n$ and $1 \le k$.

## Source correspondence

- Section 1 (p. 2) & Section 2 (pp. 2–3): $\mathcal{N}[k]$ (`subsetProdSum`), $(n - 1)!_p$
  (`coprimeFactorial`), floor property `(3)` (`floor_pred_div_ge`), Legendre's formula
  (`pow_dvd_factorial_of_legendre`), and equation `(2)` (`subsetProdSum_sub_eq_sum_div`).

## Formalization Notes

None.
-/

public section

open Finset Nat

open scoped Nat

namespace Papers.arxiv_2403_09644

/-- The sum of products of all `k`-element subsets of `{1, ..., n - 1}`, corresponding to
$\sum_{M \in \mathcal{N}[k]} M$. -/
def subsetProdSum (n k : ℕ) : ℕ :=
  ∑ s ∈ (Ico 1 n).powersetCard k, ∏ m ∈ s, m

/-- Defining equation for `subsetProdSum`. -/
theorem subsetProdSum_def (n k : ℕ) :
    subsetProdSum n k = ∑ s ∈ (Ico 1 n).powersetCard k, ∏ m ∈ s, m := by
  unfold subsetProdSum; rfl

@[simp]
theorem subsetProdSum_zero (n : ℕ) : subsetProdSum n 0 = 1 := by
  simp [subsetProdSum_def]

theorem subsetProdSum_eq_esymm (n k : ℕ) :
    subsetProdSum n k = ((Ico 1 n).val).esymm k := by
  have h := Finset.esymm_map_val id (Ico 1 n) k
  simpa [subsetProdSum_def] using h.symm

@[simp]
theorem subsetProdSum_pred_self {n : ℕ} (hn : 1 ≤ n) :
    subsetProdSum n (n - 1) = (n - 1)! := by
  have hcard : #(Ico 1 n) = n - 1 := by simp
  rw [subsetProdSum_def, ← hcard, powersetCard_self, sum_singleton, hcard]
  conv_lhs => rw [← Nat.sub_add_cancel hn]
  exact Finset.prod_Ico_id_eq_factorial (n - 1)

/-- The product of all positive integers strictly less than `n` that are not divisible by `p`,
corresponding to $(n - 1)!_p$. -/
def coprimeFactorial (p n : ℕ) : ℕ :=
  ∏ m ∈ (Ico 1 n).filter (fun m => ¬ p ∣ m), m

/-- Defining equation for `coprimeFactorial`. -/
theorem coprimeFactorial_def (p n : ℕ) :
    coprimeFactorial p n = ∏ m ∈ (Ico 1 n).filter (fun m => ¬ p ∣ m), m := by
  unfold coprimeFactorial; rfl

@[simp]
theorem coprimeFactorial_zero (p : ℕ) : coprimeFactorial p 0 = 1 := by
  simp [coprimeFactorial_def]

@[simp]
theorem coprimeFactorial_one (p : ℕ) : coprimeFactorial p 1 = 1 := by
  simp [coprimeFactorial_def]

/-- The integer expression $((-1)^c + \sum_{M \in \mathcal{N}[n - 1 - c]} M) \cdot (c + 1)$
appearing in the generalized Wilson congruence. -/
def wilsonExtensionResidue (n c : ℕ) : ℤ :=
  ((-1 : ℤ) ^ c + (subsetProdSum n (n - 1 - c) : ℤ)) * (c + 1 : ℤ)

/-- Defining equation for `wilsonExtensionResidue`. -/
theorem wilsonExtensionResidue_def (n c : ℕ) :
    wilsonExtensionResidue n c =
      ((-1 : ℤ) ^ c + (subsetProdSum n (n - 1 - c) : ℤ)) * (c + 1 : ℤ) := by
  unfold wilsonExtensionResidue; rfl

/-- The generalized Wilson congruence
$((-1)^c + \sum_{M \in \mathcal{N}[n - 1 - c]} M) \cdot (c + 1) \equiv 0 \pmod{n}$,
formulated in `ZMod n`. -/
def wilsonExtensionModEq (n c : ℕ) : Prop :=
  (((-1 : ZMod n) ^ c + (subsetProdSum n (n - 1 - c) : ZMod n)) *
    ((c + 1 : ℕ) : ZMod n)) = 0

/-- Unfolding characterization of `wilsonExtensionModEq`. -/
theorem wilsonExtensionModEq_def (n c : ℕ) :
    wilsonExtensionModEq n c ↔
      (((-1 : ZMod n) ^ c + (subsetProdSum n (n - 1 - c) : ZMod n)) *
        ((c + 1 : ℕ) : ZMod n)) = 0 := by
  unfold wilsonExtensionModEq; exact Iff.rfl

/-- `wilsonExtensionModEq n c` holds if and only if `n` divides `wilsonExtensionResidue n c`
in `ℤ`. -/
theorem wilsonExtensionModEq_iff_dvd (n c : ℕ) :
    wilsonExtensionModEq n c ↔ (n : ℤ) ∣ wilsonExtensionResidue n c := by
  rw [wilsonExtensionModEq_def, wilsonExtensionResidue_def, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast
  rfl

/-- `wilsonExtensionModEq n c` holds if and only if `wilsonExtensionResidue n c ≡ 0 [ZMOD n]`. -/
theorem wilsonExtensionModEq_iff_intModEq (n c : ℕ) :
    wilsonExtensionModEq n c ↔ wilsonExtensionResidue n c ≡ 0 [ZMOD n] := by
  rw [wilsonExtensionModEq_iff_dvd, Int.modEq_zero_iff_dvd]

/-- Complement duality for subset products: for `c ≤ n - 1`, summing products of `(n - 1 - c)`-
subsets of `{1, ..., n - 1}` equals summing `(n - 1)! / M` over products `M` of `c`-subsets. -/
theorem subsetProdSum_sub_eq_sum_div {n c : ℕ} (hc : c ≤ n - 1) :
    subsetProdSum n (n - 1 - c) =
      ∑ s ∈ (Ico 1 n).powersetCard c, (n - 1)! / ∏ m ∈ s, m := by
  rcases Nat.eq_zero_or_pos n with rfl | hn1
  · have hc0 : c = 0 := by omega
    subst hc0
    simp
  have hcard : #(Ico 1 n) = n - 1 := by simp
  rw [subsetProdSum_def, ← hcard]
  refine sum_bij (fun s _ => Ico 1 n \ s) ?_ ?_ ?_ ?_
  · intro s hs
    rw [mem_powersetCard] at hs ⊢
    refine ⟨sdiff_subset, ?_⟩
    rw [card_sdiff_of_subset hs.1, hs.2, hcard]
    exact Nat.sub_sub_self hc
  · intro s₁ hs₁ s₂ hs₂ h
    rw [mem_powersetCard] at hs₁ hs₂
    have h₁ : Ico 1 n \ (Ico 1 n \ s₁) = s₁ := Finset.sdiff_sdiff_eq_self hs₁.1
    have h₂ : Ico 1 n \ (Ico 1 n \ s₂) = s₂ := Finset.sdiff_sdiff_eq_self hs₂.1
    rw [← h₁, ← h₂, h]
  · intro t ht
    rw [mem_powersetCard] at ht
    refine ⟨Ico 1 n \ t, mem_powersetCard.mpr ⟨sdiff_subset, ?_⟩,
      Finset.sdiff_sdiff_eq_self ht.1⟩
    rw [card_sdiff_of_subset ht.1, ht.2, hcard]
  · intro s hs
    rw [mem_powersetCard] at hs
    have hprod : (∏ m ∈ Ico 1 n \ s, m) * (∏ m ∈ s, m) = (n - 1)! := by
      rw [prod_sdiff hs.1]
      conv_lhs => rw [← Nat.sub_add_cancel hn1]
      exact Finset.prod_Ico_id_eq_factorial (n - 1)
    have hpos : 0 < ∏ m ∈ Ico 1 n \ s, m :=
      Finset.prod_pos fun m hm => (mem_Ico.mp (Finset.sdiff_subset hm)).1
    rw [hcard, ← hprod, Nat.mul_div_cancel_left _ hpos]

/-- Floor lower bound: for `1 ≤ n` and `1 ≤ k`, `((n - 1) / k : ℝ) ≥ (n : ℝ) / k - 1`. -/
theorem floor_pred_div_ge {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) :
    (n : ℝ) / (k : ℝ) - 1 ≤ (((n - 1) / k : ℕ) : ℝ) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  rw [sub_le_iff_le_add, div_le_iff₀ hk_pos]
  have hnat : n ≤ ((n - 1) / k + 1) * k := by
    have hmod := Nat.div_add_mod (n - 1) k
    have hlt := Nat.mod_lt (n - 1) hk
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm ((n - 1) / k) k]
    omega
  have hreal : (n : ℝ) ≤ (((n - 1) / k + 1) * k : ℕ) := Nat.cast_le.mpr hnat
  push_cast at hreal
  linarith

/-- If `n < p ^ (x + 1)`, every `m ∈ Ico 1 n` satisfies `¬ p ^ (x + 1) ∣ m`. -/
theorem not_pow_succ_dvd_of_mem_Ico {p n x m : ℕ} (hn : n < p ^ (x + 1)) (hm : m ∈ Ico 1 n) :
    ¬ p ^ (x + 1) ∣ m := by
  rw [mem_Ico] at hm
  exact Nat.not_dvd_of_pos_of_lt hm.1 (hm.2.trans hn)

/-- If `p` is prime and `n < p ^ (x + 1)`, then `p ^ (c * x + 1)` does not divide the product of
any `c`-element subset of `{1, ..., n - 1}`. -/
theorem not_pow_dvd_prod_of_mem_powersetCard {p n c x : ℕ} (hp : p.Prime)
    (hn : n < p ^ (x + 1)) {s : Finset ℕ} (hs : s ∈ (Ico 1 n).powersetCard c) :
    ¬ p ^ (c * x + 1) ∣ ∏ m ∈ s, m := by
  rw [mem_powersetCard] at hs
  have hmul_le : emultiplicity p (∏ m ∈ s, m) ≤ (c * x : ℕ) := by
    rw [Finset.emultiplicity_prod hp.prime]
    calc
      ∑ m ∈ s, emultiplicity p m ≤ ∑ _m ∈ s, (x : ℕ∞) := by
        refine Finset.sum_le_sum fun m hm => ?_
        by_contra hlt
        push Not at hlt
        have hle : ((x + 1 : ℕ) : ℕ∞) ≤ emultiplicity p m := Order.add_one_le_of_lt hlt
        have hdvd : p ^ (x + 1) ∣ m := pow_dvd_iff_le_emultiplicity.mpr hle
        exact not_pow_succ_dvd_of_mem_Ico hn (hs.1 hm) hdvd
      _ = (#s : ℕ∞) * (x : ℕ∞) := by simp
      _ = ((c * x : ℕ) : ℕ∞) := by rw [hs.2, Nat.cast_mul]
  intro hdvd
  have hle : ((c * x + 1 : ℕ) : ℕ∞) ≤ emultiplicity p (∏ m ∈ s, m) :=
    pow_dvd_iff_le_emultiplicity.mp hdvd
  have htot : ((c * x + 1 : ℕ) : ℕ∞) ≤ ((c * x : ℕ) : ℕ∞) := hle.trans hmul_le
  exact absurd (ENat.natCast_le_natCast.mp htot) (by omega)

/-- If `p` is prime, `n < p ^ (x + 1)`, and `p ^ (a + c * x) ∣ (n - 1)!`, then `p ^ a` divides
`(n - 1)! / ∏ m ∈ s, m` for every `c`-element subset `s` of `{1, ..., n - 1}`. -/
theorem pow_dvd_factorial_div_prod {p n c x a : ℕ} (hp : p.Prime)
    (hn : n < p ^ (x + 1)) (hfac : p ^ (a + c * x) ∣ (n - 1)!)
    {s : Finset ℕ} (hs : s ∈ (Ico 1 n).powersetCard c) :
    p ^ a ∣ (n - 1)! / ∏ m ∈ s, m := by
  rcases Nat.eq_zero_or_pos a with rfl | ha_pos
  · simp
  have hsub : s ⊆ Ico 1 n := (mem_powersetCard.mp hs).1
  have hprod_dvd : (∏ m ∈ s, m) ∣ (n - 1)! := by
    rcases Nat.eq_zero_or_pos n with rfl | hn1
    · have hs0 : s = ∅ := Finset.subset_empty.mp (by simpa using hsub)
      simp [hs0]
    · conv_rhs => rw [← Nat.sub_add_cancel hn1]
      rw [← Finset.prod_Ico_id_eq_factorial]
      exact Finset.prod_dvd_prod_of_subset _ _ _ hsub
  have hnot : ¬ p ^ (c * x + 1) ∣ ∏ m ∈ s, m :=
    not_pow_dvd_prod_of_mem_powersetCard hp hn hs
  obtain ⟨q, hq⟩ := hprod_dvd
  rw [hq, Nat.mul_div_cancel_left _ (Finset.prod_pos fun m hm => (mem_Ico.mp (hsub hm)).1)]
  have hmult_prod : emultiplicity p (∏ m ∈ s, m) ≤ (c * x : ℕ) := by
    by_contra hlt
    push Not at hlt
    have hle : ((c * x + 1 : ℕ) : ℕ∞) ≤ emultiplicity p (∏ m ∈ s, m) :=
      Order.add_one_le_of_lt hlt
    exact hnot (pow_dvd_iff_le_emultiplicity.mpr hle)
  have hmult_tot : ((a + c * x : ℕ) : ℕ∞) ≤ emultiplicity p ((∏ m ∈ s, m) * q) := by
    rw [← hq]
    exact pow_dvd_iff_le_emultiplicity.mp hfac
  rw [hp.emultiplicity_mul, Nat.cast_add] at hmult_tot
  refine pow_dvd_iff_le_emultiplicity.mpr ?_
  by_contra hlt
  push Not at hlt
  have hq_le : emultiplicity p q ≤ ((a - 1 : ℕ) : ℕ∞) := by
    cases a with
    | zero => omega
    | succ a' =>
      have : emultiplicity p q < ((a' + 1 : ℕ) : ℕ∞) := hlt
      exact Order.le_of_lt_add_one this
  have hsum_le :
      emultiplicity p (∏ m ∈ s, m) + emultiplicity p q ≤ ((c * x + (a - 1) : ℕ) : ℕ∞) := by
    rw [Nat.cast_add]
    exact add_le_add hmult_prod hq_le
  have hcontra : ((a + c * x : ℕ) : ℕ∞) ≤ ((c * x + (a - 1) : ℕ) : ℕ∞) :=
    hmult_tot.trans hsum_le
  rw [ENat.natCast_le_natCast] at hcontra
  omega

/-- Legendre's divisibility criterion: if `p` is prime and `r ≤ ∑ i ∈ Ico 1 b, (n - 1) / p ^ i`
for some `b > Nat.log p (n - 1)`, then `p ^ r ∣ (n - 1)!`. -/
theorem pow_dvd_factorial_of_legendre {p n r b : ℕ} (hp : p.Prime)
    (hb : Nat.log p (n - 1) < b) (hr : r ≤ ∑ i ∈ Ico 1 b, (n - 1) / p ^ i) :
    p ^ r ∣ (n - 1)! :=
  (hp.pow_dvd_factorial_iff hb).mpr hr

end Papers.arxiv_2403_09644
