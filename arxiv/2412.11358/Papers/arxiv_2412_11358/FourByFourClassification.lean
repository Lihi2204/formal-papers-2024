module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Catherine Falvey, Heewon Hah, William
   Sheppard, Brian Sittinger, Rico Vicente, "Enumerating Diagonalizable Matrices over
   $\mathbb{Z}_{p^k}$", arXiv:2412.11358v1, https://arxiv.org/abs/2412.11358. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_11358.FourByFour

import Mathlib.Data.ZMod.Units
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Complete Classification and Enumeration of $4 \times 4$ Diagonalizable Matrices

Formalization of Section 7 (complete classification of $\mathcal{T}(4)$ across Tables 1–3,
$p = 2, 3$ collapses, and Section 7 eq. (2) enumeration, lines 777–934) of Falvey, Hah,
Sheppard, Sittinger, and Vicente, *Enumerating Diagonalizable Matrices over $\mathbb{Z}_{p^k}$*
(`arXiv:2412.11358v1`), under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* **Exhaustive $4 \times 4$ type classification**: `matrixType_four_cases`.
* **Pairwise disjointness and parameter injectivity**: `matrixType_four_disjoint_gt_three`,
  `matrixType_four_disjoint_three`, `matrixType_four_disjoint_two`.
* **Union decomposition and type count**: `matrixType_four_eq_union_gt_three`,
  `matrixType_four_eq_union_three`, `matrixType_four_eq_union_two`, `matrixType_four_eq_union`,
  `card_matrixType_four`.
* **Prime $p = 2, 3$ collapse witnesses**: `typeFourGOne_zmod_four_eq`,
  `typeFourKOne_zmod_four_eq`, `typeFourKOne_zmod_nine_eq`, `typeFourKTwo_zmod_four_eq`,
  `typeFourKTwo_zmod_eight_eq`.
* **Section 7 eq. (2) and closed-form enumeration**: `card_diagMatFinset_four_eq_type_sum`,
  `card_diagMatFinset_four_eq`, `card_diagMatFinset_four_zmod_two`,
  `card_diagMatFinset_four_zmod_three`.

## Source correspondence

* Section 7 (`arXiv:2412.11358v1`, lines 777–934 and `\label{eq:2}`):
  * Complete classification of $\mathcal{T}(4)$ across Tables 1–3: `matrixType_four_cases`,
    `matrixType_four_disjoint_gt_three`, `matrixType_four_disjoint_three`,
    `matrixType_four_disjoint_two`, `matrixType_four_eq_union_gt_three`,
    `matrixType_four_eq_union_three`, `matrixType_four_eq_union_two`, `matrixType_four_eq_union`,
    `card_matrixType_four`.
  * Collapses for $p = 2, 3$: `typeFourGOne_zmod_four_eq`, `typeFourKOne_zmod_four_eq`,
    `typeFourKOne_zmod_nine_eq`, `typeFourKTwo_zmod_four_eq`, `typeFourKTwo_zmod_eight_eq`.
  * Equation (`\ref{eq:2}`) sum and closed-form evaluation of $|\mathrm{Diag}_4(\mathbb{Z}_{p^k})|$:
    `card_diagMatFinset_four_eq_type_sum`, `card_diagMatFinset_four_eq`,
    `card_diagMatFinset_four_zmod_two`, `card_diagMatFinset_four_zmod_three`.

## Formalization Notes

* Section 7, Table 2 rows 2–3 (`arXiv:2412.11358v1`, lines 852–871): both rows list
  $t(T) = \frac{3}{2} p^k \phi(p^{k-i}) \phi(p^{k-j})$ via Proposition 5.3, whereas individually
  $t(g_2) = p^k \phi(p^{k-i}) \phi(p^{k-j})$ and
  $t(g_3) = \frac{1}{2} p^k \phi(p^{k-i}) \phi(p^{k-j})$ (`FourByFour.lean`, summed into
  `card_diagMatFinset_four_eq_type_sum`).
-/

public section

namespace Papers.arxiv_2412_11358

/-! ### 1. Private Valuation, Multiset, and Type-Equivalence Helpers -/

section Helpers

private theorem pVal_prime_pow {p k l : ℕ} [Fact p.Prime] (hl : l < k) :
    pVal p k ((p : ZMod (p ^ k)) ^ l) = l :=
  pVal_zmod_eq_of_val hl (by
    rw [← Nat.cast_pow, one_mul]
    exact ZMod.val_natCast_of_lt (Nat.pow_lt_pow_right (Fact.out : p.Prime).one_lt hl))
    (Fact.out : p.Prime).not_dvd_one

private theorem pVal_mul_prime_pow {p k c l : ℕ} [Fact p.Prime]
    (hc0 : 1 ≤ c) (hcp : c < p) (hl : l < k) :
    pVal p k ((c : ZMod (p ^ k)) * (p : ZMod (p ^ k)) ^ l) = l :=
  pVal_zmod_eq_of_val hl (by
    rw [← Nat.cast_pow, ← Nat.cast_mul]
    exact ZMod.val_natCast_of_lt ((Nat.mul_lt_mul_of_pos_right hcp
      (pow_pos (Fact.out : p.Prime).pos l)).trans_le (by
        rw [← pow_succ']; exact Nat.pow_le_pow_right (Fact.out : p.Prime).one_le hl)))
    (Nat.not_dvd_of_pos_of_lt hc0 hcp)

private theorem pVal_two_mul_pow {p k a : ℕ} [Fact p.Prime] (hp2 : 2 < p) (ha : a < k) :
    pVal p k ((2 : ZMod (p ^ k)) * (p : ZMod (p ^ k)) ^ a) = a := by
  simpa only [Nat.cast_ofNat] using pVal_mul_prime_pow (c := 2) (by decide) hp2 ha

private theorem pVal_three_mul_pow {p k a : ℕ} [Fact p.Prime] (hp3 : 3 < p) (ha : a < k) :
    pVal p k ((3 : ZMod (p ^ k)) * (p : ZMod (p ^ k)) ^ a) = a := by
  simpa only [Nat.cast_ofNat] using pVal_mul_prime_pow (c := 3) (by decide) hp3 ha

private theorem pVal_sub_ultrametric {p k : ℕ} [Fact p.Prime] (a b c : ZMod (p ^ k)) :
    min (pVal p k (a - b)) (pVal p k (a - c)) ≤ pVal p k (b - c) := by
  rw [show b - c = (a - c) + -(a - b) by ring, min_comm, ← pVal_neg (a - b)]
  exact pVal_add_ge_min _ _

private theorem pVal_sub_of_ne {p k : ℕ} [Fact p.Prime] {x y : ZMod (p ^ k)}
    (hne : pVal p k x ≠ pVal p k y) : pVal p k (x - y) = min (pVal p k x) (pVal p k y) := by
  simpa only [zero_sub, pVal_neg] using pVal_sub_eq_min_of_ne
    (show pVal p k (0 - x) ≠ pVal p k (0 - y) by simpa only [zero_sub, pVal_neg] using hne)

private theorem pVal_add_of_ne {p k : ℕ} [Fact p.Prime] {x y : ZMod (p ^ k)}
    (hne : pVal p k x ≠ pVal p k y) : pVal p k (x + y) = min (pVal p k x) (pVal p k y) := by
  rw [show x + y = x - (-y) by ring, pVal_sub_of_ne (by simpa only [pVal_neg] using hne), pVal_neg]

private theorem pVal_zsub_pow {p k a : ℕ} [Fact p.Prime] (ha : a < k) :
    pVal p k ((0 : ZMod (p ^ k)) - (p : ZMod (p ^ k)) ^ a) = a := by
  rw [zero_sub, pVal_neg]; exact pVal_prime_pow ha

private theorem pVal_pow_sub_pow {p k a b : ℕ} [Fact p.Prime] (hab : a < b) (hb : b < k) :
    pVal p k ((p : ZMod (p ^ k)) ^ b - (p : ZMod (p ^ k)) ^ a) = a := by
  rw [pVal_sub_of_ne (by rw [pVal_prime_pow hb, pVal_prime_pow (hab.trans hb)]; exact hab.ne'),
    pVal_prime_pow hb, pVal_prime_pow (hab.trans hb), min_eq_right hab.le]

private theorem pVal_add_pow {p k a b : ℕ} [Fact p.Prime] (hab : a < b) (hb : b < k) :
    pVal p k ((p : ZMod (p ^ k)) ^ a + (p : ZMod (p ^ k)) ^ b) = a := by
  rw [pVal_add_of_ne (by rw [pVal_prime_pow (hab.trans hb), pVal_prime_pow hb]; exact hab.ne),
    pVal_prime_pow (hab.trans hb), pVal_prime_pow hb, min_eq_left hab.le]

private theorem pVal_zsub_add_pow {p k a b : ℕ} [Fact p.Prime] (hab : a < b) (hb : b < k) :
    pVal p k ((0 : ZMod (p ^ k)) - ((p : ZMod (p ^ k)) ^ a + (p : ZMod (p ^ k)) ^ b)) = a := by
  rw [zero_sub, pVal_neg]; exact pVal_add_pow hab hb

private theorem ne_of_pVal_sub_lt {p k : ℕ} {x y : ZMod (p ^ k)} (hlt : pVal p k (x - y) < k) :
    x ≠ y := by rintro rfl; rw [sub_self, pVal_zero] at hlt; omega

private theorem inj_of_pVal_sub_lt {g p k : ℕ} {lam : Fin g → ZMod (p ^ k)}
    (h : ∀ u v : Fin g, u ≠ v → pVal p k (lam u - lam v) < k) : Function.Injective lam := by
  intro u v huv; by_contra hne; exact ne_of_pVal_sub_lt (h u v hne) huv

private theorem pVal_symm {p k : ℕ} [Fact p.Prime] (x y : ZMod (p ^ k)) :
    pVal p k (x - y) = pVal p k (y - x) := by
  rw [← neg_sub y x, pVal_neg]

private theorem diagSym_four_coe {α : Type*} (a b c e : α) :
    (diagSym ![a, b, c, e] : Multiset α) = {a, b, c, e} := by
  rw [diagSym_coe,
    show (Finset.univ : Finset (Fin 4)).val = {0, 1, 2, 3} from by decide]
  simp

private theorem diagSym_four_count {α : Type*} [DecidableEq α] (a b c e x : α) :
    (diagSym ![a, b, c, e] : Multiset α).count x =
      (if x = a then 1 else 0) + (if x = b then 1 else 0) +
      (if x = c then 1 else 0) + (if x = e then 1 else 0) := by
  rw [diagSym_four_coe]
  simp only [Multiset.insert_eq_cons, Multiset.count_cons, Multiset.count_singleton]
  simp only [eq_comm]; ring

private theorem diagSym_const_count {n p k : ℕ} (a x : ZMod (p ^ k)) :
    (diagSym (fun _ : Fin n ↦ a) : Multiset (ZMod (p ^ k))).count x = if x = a then n else 0 := by
  classical
  rw [diagSym_coe, Multiset.count_map]
  by_cases hx : x = a
  · subst hx; simp [Finset.card_val]
  · simp [hx]

private theorem diagSym_const_toFinset {n p k : ℕ} (hn : 1 ≤ n) (a : ZMod (p ^ k)) :
    (diagSym (fun _ : Fin n ↦ a) : Multiset (ZMod (p ^ k))).toFinset = {a} := by
  ext x; simp only [Multiset.mem_toFinset, Finset.mem_singleton, ← Multiset.count_pos,
    diagSym_const_count]
  by_cases h : x = a <;> simp [h]; omega

private theorem hasSameType_of_bij {n p k : ℕ} {s₁ s₂ : Sym (ZMod (p ^ k)) n}
    (f g : ZMod (p ^ k) → ZMod (p ^ k))
    (hf : ∀ x ∈ (s₁ : Multiset (ZMod (p ^ k))).toFinset, f x ∈ (s₂ : Multiset _).toFinset ∧
      g (f x) = x ∧ (s₂ : Multiset _).count (f x) = (s₁ : Multiset _).count x)
    (hg : ∀ y ∈ (s₂ : Multiset (ZMod (p ^ k))).toFinset, g y ∈ (s₁ : Multiset _).toFinset ∧
      f (g y) = y)
    (hval : ∀ x ∈ (s₁ : Multiset (ZMod (p ^ k))).toFinset,
      ∀ y ∈ (s₁ : Multiset _).toFinset, x ≠ y → pVal p k (f x - f y) = pVal p k (x - y)) :
    HasSameType n p k s₁ s₂ := by
  classical
  exact hasSameType_iff.mpr ⟨⟨fun x ↦ ⟨f x.1, (hf x.1 x.2).1⟩, fun y ↦ ⟨g y.1, (hg y.1 y.2).1⟩,
    fun x ↦ Subtype.ext (hf x.1 x.2).2.1, fun y ↦ Subtype.ext (hg y.1 y.2).2⟩,
    fun x ↦ (hf x.1 x.2).2.2, fun x y hxy ↦ hval x.1 x.2 y.1 y.2 (fun h ↦ hxy (Subtype.ext h))⟩

private theorem hasSameType_const_zero {n p k : ℕ} (hn : 1 ≤ n) (a : ZMod (p ^ k)) :
    HasSameType n p k (diagSym (fun _ : Fin n ↦ a)) (diagSym (fun _ : Fin n ↦ 0)) := by
  classical
  refine hasSameType_of_bij (fun _ ↦ 0) (fun _ ↦ a) ?_ ?_ ?_
  · intro x hx; rw [diagSym_const_toFinset hn, Finset.mem_singleton] at hx; subst hx
    rw [diagSym_const_toFinset hn, Finset.mem_singleton]
    exact ⟨rfl, rfl, by rw [diagSym_const_count, diagSym_const_count]; simp⟩
  · intro y hy; rw [diagSym_const_toFinset hn, Finset.mem_singleton] at hy; subst hy
    rw [diagSym_const_toFinset hn, Finset.mem_singleton]; exact ⟨rfl, rfl⟩
  · intro x hx y hy hxy; rw [diagSym_const_toFinset hn, Finset.mem_singleton] at hx hy
    exact absurd (hx.trans hy.symm) hxy

private theorem hasSameType_twoDistinct {p k m₁ m₂ : ℕ} [Fact p.Prime]
    {a₁ b₁ a₂ b₂ : ZMod (p ^ k)} (h₁ : a₁ ≠ b₁) (h₂ : a₂ ≠ b₂)
    (s₁ s₂ : Sym (ZMod (p ^ k)) 4)
    (hs₁ : (s₁ : Multiset (ZMod (p ^ k))) = Multiset.replicate m₁ a₁ + Multiset.replicate m₂ b₁)
    (hs₂ : (s₂ : Multiset (ZMod (p ^ k))) = Multiset.replicate m₁ a₂ + Multiset.replicate m₂ b₂)
    (hm₁ : 1 ≤ m₁) (hm₂ : 1 ≤ m₂) (hpv : pVal p k (a₁ - b₁) = pVal p k (a₂ - b₂)) :
    typeOfSym s₁ = typeOfSym s₂ := by
  classical
  have hcnt : ∀ (n₁ n₂ : ℕ) (u v : ZMod (p ^ k)), u ≠ v →
      ∀ (s : Sym (ZMod (p ^ k)) 4),
      (s : Multiset (ZMod (p ^ k))) = Multiset.replicate n₁ u + Multiset.replicate n₂ v →
      ∀ x, (s : Multiset (ZMod (p ^ k))).count x =
        if x = u then n₁ else if x = v then n₂ else 0 := fun n₁ n₂ u v huv s hs x ↦ by
    rw [hs, Multiset.count_add, Multiset.count_replicate, Multiset.count_replicate]
    by_cases ha : x = u
    · subst ha; simp [huv.symm]
    · by_cases hb : x = v
      · subst hb; simp [ha, huv]
      · simp [ha, hb, Ne.symm ha, Ne.symm hb]
  have hfin : ∀ (n₁ n₂ : ℕ) (u v : ZMod (p ^ k)), u ≠ v → 1 ≤ n₁ → 1 ≤ n₂ →
      ∀ (s : Sym (ZMod (p ^ k)) 4),
      (s : Multiset (ZMod (p ^ k))) = Multiset.replicate n₁ u + Multiset.replicate n₂ v →
      (s : Multiset (ZMod (p ^ k))).toFinset = {u, v} := fun n₁ n₂ u v huv hn1 hn2 s hs ↦ by
    ext x; rw [Multiset.mem_toFinset, ← Multiset.count_pos, hcnt n₁ n₂ u v huv s hs]
    simp only [Finset.mem_insert, Finset.mem_singleton]
    by_cases ha : x = u
    · simp [ha]; omega
    · by_cases hb : x = v
      · subst hb; simp [ha]; omega
      · simp [ha, hb]
  have hc1 := hcnt m₁ m₂ a₁ b₁ h₁ s₁ hs₁; have hc2 := hcnt m₁ m₂ a₂ b₂ h₂ s₂ hs₂
  have hf1 := hfin m₁ m₂ a₁ b₁ h₁ hm₁ hm₂ s₁ hs₁; have hf2 := hfin m₁ m₂ a₂ b₂ h₂ hm₁ hm₂ s₂ hs₂
  let f : ZMod (p ^ k) → ZMod (p ^ k) := fun x ↦ if x = a₁ then a₂ else b₂
  let g : ZMod (p ^ k) → ZMod (p ^ k) := fun y ↦ if y = a₂ then a₁ else b₁
  refine typeOfSym_eq_iff.mpr (hasSameType_of_bij f g ?_ ?_ ?_)
  · intro x hx; rw [hf1, Finset.mem_insert, Finset.mem_singleton] at hx
    rw [hf2, Finset.mem_insert, Finset.mem_singleton]
    rcases hx with rfl | rfl <;> simp [f, g, hc1, hc2, h₁.symm, h₂.symm]
  · intro y hy; rw [hf2, Finset.mem_insert, Finset.mem_singleton] at hy
    rw [hf1, Finset.mem_insert, Finset.mem_singleton]
    rcases hy with rfl | rfl <;> simp [f, g, h₁.symm, h₂.symm]
  · intro x hx y hy hxy; rw [hf1, Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with hx | hx <;> rcases hy with hy | hy <;> rw [hx, hy] at hxy ⊢
    · exact absurd rfl hxy
    · simp only [f, ↓reduceIte, h₁.symm]; exact hpv.symm
    · simp only [f, ↓reduceIte, h₁.symm]; rw [pVal_symm b₂ a₂, pVal_symm b₁ a₁, hpv]
    · exact absurd rfl hxy

private theorem hasSameType_twoOneOne {p k : ℕ} [Fact p.Prime]
    {a₁ b₁ c₁ a₂ b₂ c₂ : ZMod (p ^ k)}
    (hab₁ : a₁ ≠ b₁) (hac₁ : a₁ ≠ c₁) (hbc₁ : b₁ ≠ c₁)
    (hab₂ : a₂ ≠ b₂) (hac₂ : a₂ ≠ c₂) (hbc₂ : b₂ ≠ c₂)
    (wab : pVal p k (a₁ - b₁) = pVal p k (a₂ - b₂))
    (wac : pVal p k (a₁ - c₁) = pVal p k (a₂ - c₂))
    (wbc : pVal p k (b₁ - c₁) = pVal p k (b₂ - c₂)) :
    typeOfSym (diagSym ![a₁, a₁, b₁, c₁]) = typeOfSym (diagSym ![a₂, a₂, b₂, c₂]) := by
  classical
  have hc : ∀ (a b c : ZMod (p ^ k)), a ≠ b → a ≠ c → b ≠ c → ∀ x,
      (diagSym ![a, a, b, c] : Multiset (ZMod (p ^ k))).count x =
        if x = a then 2 else if x = b then 1 else if x = c then 1 else 0 := by
    intro a b c hab hac hbc x; rw [diagSym_four_count]
    by_cases ha : x = a <;> by_cases hb : x = b <;> by_cases hc' : x = c <;>
      simp [ha, hb, hc', hab, hac, hbc, hab.symm, hac.symm, hbc.symm]
  have hf : ∀ (a b c : ZMod (p ^ k)), a ≠ b → a ≠ c → b ≠ c →
      (diagSym ![a, a, b, c] : Multiset (ZMod (p ^ k))).toFinset = {a, b, c} := by
    intro a b c hab hac hbc; ext x
    rw [Multiset.mem_toFinset, ← Multiset.count_pos, hc a b c hab hac hbc]
    simp only [Finset.mem_insert, Finset.mem_singleton]
    by_cases ha : x = a
    · simp [ha]
    · by_cases hb : x = b
      · simp [hb, hab.symm]
      · by_cases hc' : x = c
        · simp [hc', hac.symm, hbc.symm]
        · simp [ha, hb, hc']
  let f : ZMod (p ^ k) → ZMod (p ^ k) := fun x ↦ if x = a₁ then a₂ else if x = b₁ then b₂ else c₂
  let g : ZMod (p ^ k) → ZMod (p ^ k) := fun y ↦ if y = a₂ then a₁ else if y = b₂ then b₁ else c₁
  have hfa : f a₁ = a₂ := by simp [f]
  have hfb : f b₁ = b₂ := by simp [f, hab₁.symm]
  have hfc : f c₁ = c₂ := by simp [f, hac₁.symm, hbc₁.symm]
  have hga : g a₂ = a₁ := by simp [g]
  have hgb : g b₂ = b₁ := by simp [g, hab₂.symm]
  have hgc : g c₂ = c₁ := by simp [g, hac₂.symm, hbc₂.symm]
  refine typeOfSym_eq_iff.mpr (hasSameType_of_bij f g ?_ ?_ ?_)
  · intro x hx
    rw [hf a₁ b₁ c₁ hab₁ hac₁ hbc₁, Finset.mem_insert, Finset.mem_insert,
      Finset.mem_singleton] at hx
    rw [hf a₂ b₂ c₂ hab₂ hac₂ hbc₂, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton]
    rcases hx with hx | hx | hx
    · rw [hx, hfa, hga, hc a₁ b₁ c₁ hab₁ hac₁ hbc₁, hc a₂ b₂ c₂ hab₂ hac₂ hbc₂]; simp
    · rw [hx, hfb, hgb, hc a₁ b₁ c₁ hab₁ hac₁ hbc₁, hc a₂ b₂ c₂ hab₂ hac₂ hbc₂]
      simp [hab₁.symm, hab₂.symm]
    · rw [hx, hfc, hgc, hc a₁ b₁ c₁ hab₁ hac₁ hbc₁, hc a₂ b₂ c₂ hab₂ hac₂ hbc₂]
      simp [hac₁.symm, hbc₁.symm, hac₂.symm, hbc₂.symm]
  · intro y hy
    rw [hf a₂ b₂ c₂ hab₂ hac₂ hbc₂, Finset.mem_insert, Finset.mem_insert,
      Finset.mem_singleton] at hy
    rw [hf a₁ b₁ c₁ hab₁ hac₁ hbc₁, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton]
    rcases hy with rfl | rfl | rfl
    · rw [hga, hfa]; exact ⟨Or.inl rfl, rfl⟩
    · rw [hgb, hfb]; exact ⟨Or.inr (Or.inl rfl), rfl⟩
    · rw [hgc, hfc]; exact ⟨Or.inr (Or.inr rfl), rfl⟩
  · intro x hx y hy hxy
    rw [hf a₁ b₁ c₁ hab₁ hac₁ hbc₁, Finset.mem_insert, Finset.mem_insert,
      Finset.mem_singleton] at hx hy
    rcases hx with hx | hx | hx <;> rcases hy with hy | hy | hy <;> rw [hx, hy] at hxy ⊢
    exacts [absurd rfl hxy, by rw [hfa, hfb, wab], by rw [hfa, hfc, wac],
      by rw [hfb, hfa, pVal_symm b₂ a₂, pVal_symm b₁ a₁, wab],
      absurd rfl hxy, by rw [hfb, hfc, wbc],
      by rw [hfc, hfa, pVal_symm c₂ a₂, pVal_symm c₁ a₁, wac],
      by rw [hfc, hfb, pVal_symm c₂ b₂, pVal_symm c₁ b₁, wbc],
      absurd rfl hxy]

private noncomputable def fin4EquivDiagSym {p k : ℕ} {d : Fin 4 → ZMod (p ^ k)}
    (hd : Function.Injective d) :
    Fin 4 ≃ (diagSym d : Multiset (ZMod (p ^ k))).toFinset := by
  classical
  have hmem : ∀ i : Fin 4, d i ∈ (diagSym d : Multiset (ZMod (p ^ k))).toFinset := fun i ↦ by
    rw [Multiset.mem_toFinset, diagSym_coe]
    exact Multiset.mem_map_of_mem d (Finset.mem_val.mpr (Finset.mem_univ i))
  have hex : ∀ v ∈ (diagSym d : Multiset (ZMod (p ^ k))).toFinset, ∃ i : Fin 4, d i = v := by
    intro v hv; rw [Multiset.mem_toFinset, diagSym_coe, Multiset.mem_map] at hv
    exact let ⟨i, _, hi⟩ := hv; ⟨i, hi⟩
  exact ⟨fun i ↦ ⟨d i, hmem i⟩, fun x ↦ (hex x.1 x.2).choose,
    fun i ↦ hd (hex (d i) (hmem i)).choose_spec,
    fun x ↦ Subtype.ext (hex x.1 x.2).choose_spec⟩

private theorem hasSameType_four_distinct {p k : ℕ} [Fact p.Prime] {d₁ d₂ : Fin 4 → ZMod (p ^ k)}
    (hd₁ : Function.Injective d₁) (hd₂ : Function.Injective d₂)
    (hpv : ∀ u v : Fin 4, u < v → pVal p k (d₁ u - d₁ v) = pVal p k (d₂ u - d₂ v)) :
    typeOfSym (diagSym d₁) = typeOfSym (diagSym d₂) := by
  classical
  let e₁ := fin4EquivDiagSym hd₁; let e₂ := fin4EquivDiagSym hd₂
  have hc : ∀ (d : Fin 4 → ZMod (p ^ k)), Function.Injective d → ∀ u : Fin 4,
      (diagSym d : Multiset (ZMod (p ^ k))).count (d u) = 1 := fun d hd u ↦ by
    rw [diagSym_coe, Multiset.count_map, ← Finset.filter_val, Finset.card_val,
      show (Finset.univ.filter fun a : Fin 4 ↦ d u = d a) = {u} from by
        ext a; simp [hd.eq_iff, eq_comm], Finset.card_singleton]
  refine typeOfSym_eq_iff.mpr (hasSameType_iff.mpr ⟨e₁.symm.trans e₂, fun x ↦ ?_, fun x y hxy ↦ ?_⟩)
  · have hx : d₁ (e₁.symm x) = x.1 := congrArg Subtype.val (e₁.apply_symm_apply x)
    have hx₂ : ((e₁.symm.trans e₂) x).1 = d₂ (e₁.symm x) := rfl
    rw [hx₂, ← hx, hc d₁ hd₁, hc d₂ hd₂]
  · have hne : e₁.symm x ≠ e₁.symm y := fun h ↦ hxy (e₁.symm.injective h)
    have hx : d₁ (e₁.symm x) = x.1 := congrArg Subtype.val (e₁.apply_symm_apply x)
    have hy : d₁ (e₁.symm y) = y.1 := congrArg Subtype.val (e₁.apply_symm_apply y)
    have hx₂ : ((e₁.symm.trans e₂) x).1 = d₂ (e₁.symm x) := rfl
    have hy₂ : ((e₁.symm.trans e₂) y).1 = d₂ (e₁.symm y) := rfl
    rw [hx₂, hy₂, ← hx, ← hy]
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · exact (hpv _ _ hlt).symm
    · rw [pVal_symm (d₂ _), pVal_symm (d₁ _), hpv _ _ hlt]

private theorem typeOfSym_diagSym_eq_of_inj_pVal {p k : ℕ} [Fact p.Prime]
    {x lam : Fin 4 → ZMod (p ^ k)} (hx : Function.Injective x) (hlam : Function.Injective lam)
    (y : Fin 4 → Fin 4) (hy : Function.Injective y)
    (hpv : ∀ u v : Fin 4, u < v → pVal p k (x (y u) - x (y v)) = pVal p k (lam u - lam v)) :
    typeOfSym (diagSym x) = typeOfSym (diagSym lam) := by
  let σ : Equiv.Perm (Fin 4) := Equiv.ofBijective y (Finite.injective_iff_bijective.mp hy)
  rw [← diagSym_comp_perm x σ]
  exact hasSameType_four_distinct (hx.comp σ.injective) hlam hpv

end Helpers

/-! ### 2. Exhaustive Classification of `MatrixType 4 p k` -/

section Exhaustion

private theorem triple_pVal_perm {p k : ℕ} [Fact p.Prime] (u : Fin 3 → ZMod (p ^ k))
    (hu : Function.Injective u) :
    (2 < p ∧ ∃ l < k, ∀ a b : Fin 3, a ≠ b → pVal p k (u a - u b) = l) ∨
      ∃ (τ : Equiv.Perm (Fin 3)) (j m : ℕ), j < m ∧ m < k ∧
        pVal p k (u (τ 0) - u (τ 1)) = m ∧
        pVal p k (u (τ 0) - u (τ 2)) = j ∧
        pVal p k (u (τ 1) - u (τ 2)) = j := by
  let w01 := pVal p k (u 0 - u 1)
  let w02 := pVal p k (u 0 - u 2)
  let w12 := pVal p k (u 1 - u 2)
  have h01k : w01 < k := pVal_lt_of_ne_zero (sub_ne_zero.mpr (hu.ne (by decide)))
  have h02k : w02 < k := pVal_lt_of_ne_zero (sub_ne_zero.mpr (hu.ne (by decide)))
  have h12k : w12 < k := pVal_lt_of_ne_zero (sub_ne_zero.mpr (hu.ne (by decide)))
  have u1 := pVal_sub_ultrametric (u 0) (u 1) (u 2)
  have u2 := pVal_sub_ultrametric (u 1) (u 0) (u 2)
  have u3 := pVal_sub_ultrametric (u 2) (u 0) (u 1)
  rw [pVal_symm (u 1) (u 0)] at u2
  rw [pVal_symm (u 2) (u 0), pVal_symm (u 2) (u 1)] at u3
  change min w01 w02 ≤ w12 at u1
  change min w01 w12 ≤ w02 at u2
  change min w02 w12 ≤ w01 at u3
  rcases (by omega : (w01 = w02 ∧ w01 = w12) ∨ (w02 = w12 ∧ w02 < w01) ∨
      (w01 = w12 ∧ w01 < w02) ∨ (w01 = w02 ∧ w01 < w12)) with
    ⟨h1, h2⟩ | ⟨he, hl⟩ | ⟨he, hl⟩ | ⟨he, hl⟩
  · have h3p : 3 ≤ p := card_le_prime_of_pairwise_pVal_eq h01k u fun a b hab ↦ by
      fin_cases a <;> fin_cases b <;> first
        | exact absurd rfl hab | rfl | exact h1.symm | exact h2.symm
        | (rw [pVal_symm]; first | rfl | exact h1.symm | exact h2.symm)
    exact Or.inl ⟨by omega, w01, h01k, fun a b hab ↦ by
      fin_cases a <;> fin_cases b <;> first
        | exact absurd rfl hab | rfl | exact h1.symm | exact h2.symm
        | (rw [pVal_symm]; first | rfl | exact h1.symm | exact h2.symm)⟩
  · exact Or.inr ⟨1, w02, w01, hl, h01k, rfl, rfl, he.symm⟩
  · refine Or.inr ⟨Equiv.swap 1 2, w01, w02, hl, h02k, rfl, rfl, ?_⟩
    exact (pVal_symm (u 2) (u 1)).trans he.symm
  · refine Or.inr ⟨⟨![1, 2, 0], ![2, 0, 1], fun a ↦ by fin_cases a <;> rfl,
      fun a ↦ by fin_cases a <;> rfl⟩, w01, w12, hl, h12k, rfl, ?_, ?_⟩
    · exact pVal_symm (u 1) (u 0)
    · exact (pVal_symm (u 2) (u 0)).trans he.symm

private theorem twoOneOne_cases {p k : ℕ} [Fact p.Prime] {a b c : ZMod (p ^ k)}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    (2 < p ∧ ∃ i < k, typeOfSym (diagSym ![a, a, b, c]) = typeFourGOne p k i) ∨
      ∃ i j, i < j ∧ j < k ∧
        (typeOfSym (diagSym ![a, a, b, c]) = typeFourGTwo p k i j ∨
         typeOfSym (diagSym ![a, a, b, c]) = typeFourGThree p k i j) := by
  let w_ab := pVal p k (a - b); let w_ac := pVal p k (a - c); let w_bc := pVal p k (b - c)
  have habk : w_ab < k := pVal_lt_of_ne_zero (sub_ne_zero.mpr hab)
  have hack : w_ac < k := pVal_lt_of_ne_zero (sub_ne_zero.mpr hac)
  have hbck : w_bc < k := pVal_lt_of_ne_zero (sub_ne_zero.mpr hbc)
  have u1 := pVal_sub_ultrametric a b c
  have u2 := pVal_sub_ultrametric b a c
  have u3 := pVal_sub_ultrametric c a b
  rw [pVal_symm b a] at u2; rw [pVal_symm c a, pVal_symm c b] at u3
  change min w_ab w_ac ≤ w_bc at u1
  change min w_ab w_bc ≤ w_ac at u2
  change min w_ac w_bc ≤ w_ab at u3
  rcases (by omega : (w_ab = w_ac ∧ w_ab = w_bc) ∨ (w_ab = w_ac ∧ w_ab < w_bc) ∨
      (w_ac = w_bc ∧ w_ac < w_ab) ∨ (w_ab = w_bc ∧ w_ab < w_ac)) with
    ⟨h1, h2⟩ | ⟨he, hl⟩ | ⟨he, hl⟩ | ⟨he, hl⟩
  · have hp3 : 3 ≤ p := card_le_prime_of_pairwise_pVal_eq habk ![a, b, c] fun x y hxy ↦ by
      fin_cases x <;> fin_cases y <;> first
        | exact absurd rfl hxy | rfl | exact h1.symm | exact h2.symm
        | (rw [pVal_symm]; first | rfl | exact h1.symm | exact h2.symm)
    have hp2 : 2 < p := by omega
    refine Or.inl ⟨hp2, w_ab, habk, ?_⟩; rw [typeFourGOne_def]
    refine hasSameType_twoOneOne hab hac hbc ?_ ?_ ?_ ?_ ?_ ?_
    · exact ne_of_pVal_sub_lt (by rw [pVal_zsub_pow habk]; exact habk)
    · exact ne_of_pVal_sub_lt (by rw [zero_sub, pVal_neg, pVal_two_mul_pow hp2 habk]; exact habk)
    · exact ne_of_pVal_sub_lt (by
        rw [show (p : ZMod (p ^ k)) ^ w_ab - 2 * (p : ZMod (p ^ k)) ^ w_ab =
          -((p : ZMod (p ^ k)) ^ w_ab) by ring, pVal_neg, pVal_prime_pow habk]; exact habk)
    · rw [pVal_zsub_pow habk]
    · rw [zero_sub, pVal_neg, pVal_two_mul_pow hp2 habk, h1]
    · rw [show (p : ZMod (p ^ k)) ^ w_ab - 2 * (p : ZMod (p ^ k)) ^ w_ab =
        -((p : ZMod (p ^ k)) ^ w_ab) by ring, pVal_neg, pVal_prime_pow habk, h2]
  · refine Or.inr ⟨w_ab, w_bc, hl, hbck, Or.inr ?_⟩; rw [typeFourGThree_def]
    have h0i : (0 : ZMod (p ^ k)) ≠ (p : ZMod (p ^ k)) ^ w_ab :=
      ne_of_pVal_sub_lt (by rw [pVal_zsub_pow habk]; exact habk)
    have h0ij : (0 : ZMod (p ^ k)) ≠ (p : ZMod (p ^ k)) ^ w_ab + (p : ZMod (p ^ k)) ^ w_bc :=
      ne_of_pVal_sub_lt (by rw [pVal_zsub_add_pow hl hbck]; exact habk)
    have hiij : (p : ZMod (p ^ k)) ^ w_ab ≠
        (p : ZMod (p ^ k)) ^ w_ab + (p : ZMod (p ^ k)) ^ w_bc :=
      ne_of_pVal_sub_lt (by
        rw [show (p : ZMod (p ^ k)) ^ w_ab - ((p : ZMod (p ^ k)) ^ w_ab +
          (p : ZMod (p ^ k)) ^ w_bc) = -((p : ZMod (p ^ k)) ^ w_bc) by ring, pVal_neg,
          pVal_prime_pow hbck]; exact hbck)
    refine hasSameType_twoOneOne hab hac hbc h0i h0ij hiij ?_ ?_ ?_
    · rw [pVal_zsub_pow habk]
    · rw [pVal_zsub_add_pow hl hbck, he]
    · rw [show (p : ZMod (p ^ k)) ^ w_ab - ((p : ZMod (p ^ k)) ^ w_ab +
        (p : ZMod (p ^ k)) ^ w_bc) = -((p : ZMod (p ^ k)) ^ w_bc) by ring, pVal_neg,
        pVal_prime_pow hbck]
  · refine Or.inr ⟨w_ac, w_ab, hl, habk, Or.inl ?_⟩; rw [typeFourGTwo_def]
    have h0j : (0 : ZMod (p ^ k)) ≠ (p : ZMod (p ^ k)) ^ w_ab :=
      ne_of_pVal_sub_lt (by rw [pVal_zsub_pow habk]; exact habk)
    have h0i : (0 : ZMod (p ^ k)) ≠ (p : ZMod (p ^ k)) ^ w_ac :=
      ne_of_pVal_sub_lt (by rw [pVal_zsub_pow hack]; exact hack)
    have hji : (p : ZMod (p ^ k)) ^ w_ab ≠ (p : ZMod (p ^ k)) ^ w_ac :=
      ne_of_pVal_sub_lt (by rw [pVal_pow_sub_pow hl habk]; exact hack)
    refine hasSameType_twoOneOne hab hac hbc h0j h0i hji ?_ ?_ ?_
    · rw [pVal_zsub_pow habk]
    · rw [pVal_zsub_pow hack]
    · rw [pVal_pow_sub_pow hl habk, he]
  · refine Or.inr ⟨w_ab, w_ac, hl, hack, Or.inl ?_⟩
    rw [show diagSym ![a, a, b, c] = diagSym ![a, a, c, b] from Sym.ext (by
      simp only [diagSym_four_coe, Multiset.insert_eq_cons]
      exact congrArg (a ::ₘ a ::ₘ ·) (Multiset.cons_swap b c 0)), typeFourGTwo_def]
    have h0j : (0 : ZMod (p ^ k)) ≠ (p : ZMod (p ^ k)) ^ w_ac :=
      ne_of_pVal_sub_lt (by rw [pVal_zsub_pow hack]; exact hack)
    have h0i : (0 : ZMod (p ^ k)) ≠ (p : ZMod (p ^ k)) ^ w_ab :=
      ne_of_pVal_sub_lt (by rw [pVal_zsub_pow habk]; exact habk)
    have hji : (p : ZMod (p ^ k)) ^ w_ac ≠ (p : ZMod (p ^ k)) ^ w_ab :=
      ne_of_pVal_sub_lt (by rw [pVal_pow_sub_pow hl hack]; exact habk)
    refine hasSameType_twoOneOne hac hab hbc.symm h0j h0i hji ?_ ?_ ?_
    · rw [pVal_zsub_pow hack]
    · rw [pVal_zsub_pow habk]
    · rw [pVal_pow_sub_pow hl hack, pVal_symm c b, he]

private theorem distinct_four_kOne_of_all_eq {p k i : ℕ} [Fact p.Prime]
    {x : Fin 4 → ZMod (p ^ k)} (hx : Function.Injective x) (hp3 : 3 < p) (hik : i < k)
    (hAll : ∀ u v : Fin 4, u ≠ v → pVal p k (x u - x v) = i) :
    typeOfSym (diagSym x) = typeFourKOne p k i := by
  have hp2 : 2 < p := by omega
  let lam : Fin 4 → ZMod (p ^ k) := ![0, (p : ZMod (p ^ k)) ^ i,
    2 * (p : ZMod (p ^ k)) ^ i, 3 * (p : ZMod (p ^ k)) ^ i]
  have hpv_lam : ∀ u v : Fin 4, u < v → pVal p k (lam u - lam v) = i := fun u v huv ↦ by
    fin_cases u <;> fin_cases v <;>
      dsimp only [lam, Fin.reduceFinMk, Matrix.cons_val] at huv ⊢ <;> first
      | exact absurd huv (by decide)
      | exact pVal_zsub_pow hik
      | (rw [zero_sub, pVal_neg]; exact pVal_two_mul_pow hp2 hik)
      | (rw [zero_sub, pVal_neg]; exact pVal_three_mul_pow hp3 hik)
      | (rw [show (p : ZMod (p ^ k)) ^ i - 2 * (p : ZMod (p ^ k)) ^ i =
          -((p : ZMod (p ^ k)) ^ i) by ring, pVal_neg]; exact pVal_prime_pow hik)
      | (rw [show (p : ZMod (p ^ k)) ^ i - 3 * (p : ZMod (p ^ k)) ^ i =
          -(2 * (p : ZMod (p ^ k)) ^ i) by ring, pVal_neg]; exact pVal_two_mul_pow hp2 hik)
      | (rw [show 2 * (p : ZMod (p ^ k)) ^ i - 3 * (p : ZMod (p ^ k)) ^ i =
          -((p : ZMod (p ^ k)) ^ i) by ring, pVal_neg]; exact pVal_prime_pow hik)
  have hlam := inj_of_pVal_sub_lt fun u v huv ↦ by
    rcases lt_or_gt_of_ne huv with hlt | hlt
    · rw [hpv_lam u v hlt]; exact hik
    · rw [pVal_symm, hpv_lam v u hlt]; exact hik
  rw [typeFourKOne_def]
  exact typeOfSym_diagSym_eq_of_inj_pVal hx hlam id Function.injective_id fun u v huv ↦ by
    rw [id, id, hAll u v huv.ne, hpv_lam u v huv]

private theorem distinct_four_kFour_of_partition {p k i j : ℕ} [Fact p.Prime]
    {x : Fin 4 → ZMod (p ^ k)} (hx : Function.Injective x) (hp2 : 2 < p)
    (hij : i < j) (hj : j < k) (y₀ y₁ y₂ y₃ : Fin 4)
    (hy01 : y₀ ≠ y₁) (hy02 : y₀ ≠ y₂) (hy03 : y₀ ≠ y₃)
    (hy12 : y₁ ≠ y₂) (hy13 : y₁ ≠ y₃) (hy23 : y₂ ≠ y₃)
    (h01 : pVal p k (x y₀ - x y₁) = j)
    (h02 : pVal p k (x y₀ - x y₂) = i) (h03 : pVal p k (x y₀ - x y₃) = i)
    (h12 : pVal p k (x y₁ - x y₂) = i) (h13 : pVal p k (x y₁ - x y₃) = i)
    (h23 : pVal p k (x y₂ - x y₃) = i) :
    typeOfSym (diagSym x) = typeFourKFour p k i j := by
  let lam : Fin 4 → ZMod (p ^ k) :=
    ![0, (p : ZMod (p ^ k)) ^ j, (p : ZMod (p ^ k)) ^ i, 2 * (p : ZMod (p ^ k)) ^ i]
  have hpv_lam : ∀ u v : Fin 4, u < v →
      pVal p k (lam u - lam v) = if u = 0 ∧ v = 1 then j else i := fun u v huv ↦ by
    fin_cases u <;> fin_cases v <;>
      dsimp only [lam, Fin.reduceFinMk, Matrix.cons_val] at huv ⊢ <;> first
      | exact absurd huv (by decide)
      | (simp only [and_self, ↓reduceIte]; exact pVal_zsub_pow hj)
      | (simp only [Fin.reduceEq, and_false, ↓reduceIte]; exact pVal_zsub_pow (hij.trans hj))
      | (simp only [Fin.reduceEq, and_false, ↓reduceIte]; rw [zero_sub, pVal_neg];
          exact pVal_two_mul_pow hp2 (hij.trans hj))
      | (simp only [Fin.reduceEq, false_and, ↓reduceIte]; exact pVal_pow_sub_pow hij hj)
      | (simp only [Fin.reduceEq, false_and, ↓reduceIte]; rw [pVal_sub_of_ne (by
            rw [pVal_prime_pow hj, pVal_two_mul_pow hp2 (hij.trans hj)]; exact hij.ne'),
          pVal_prime_pow hj, pVal_two_mul_pow hp2 (hij.trans hj), min_eq_right hij.le])
      | (simp only [Fin.reduceEq, false_and, ↓reduceIte];
          rw [show (p : ZMod (p ^ k)) ^ i - 2 * (p : ZMod (p ^ k)) ^ i =
            -((p : ZMod (p ^ k)) ^ i) by ring, pVal_neg];
          exact pVal_prime_pow (hij.trans hj))
  have hlam := inj_of_pVal_sub_lt fun u v huv ↦ by
    rcases lt_or_gt_of_ne huv with hlt | hlt
    · rw [hpv_lam u v hlt]; split_ifs <;> omega
    · rw [pVal_symm, hpv_lam v u hlt]; split_ifs <;> omega
  let y : Fin 4 → Fin 4 := ![y₀, y₁, y₂, y₃]
  have hy : Function.Injective y := fun a b h ↦ by
    fin_cases a <;> fin_cases b <;>
      dsimp only [y, Fin.reduceFinMk, Matrix.cons_val] at h ⊢ <;> first
      | (exact absurd h hy01) | (exact absurd h.symm hy01)
      | (exact absurd h hy02) | (exact absurd h.symm hy02)
      | (exact absurd h hy03) | (exact absurd h.symm hy03)
      | (exact absurd h hy12) | (exact absurd h.symm hy12)
      | (exact absurd h hy13) | (exact absurd h.symm hy13)
      | (exact absurd h hy23) | (exact absurd h.symm hy23)
  rw [typeFourKFour_def]
  refine typeOfSym_diagSym_eq_of_inj_pVal hx hlam y hy fun u v huv ↦ ?_
  rw [hpv_lam u v huv]
  fin_cases u <;> fin_cases v <;>
    dsimp only [y, Fin.reduceFinMk, Matrix.cons_val] at huv ⊢ <;> first
    | exact absurd huv (by decide)
    | (simp only [and_self, ↓reduceIte]; exact h01)
    | (simp only [Fin.reduceEq, and_false, ↓reduceIte]; exact h02)
    | (simp only [Fin.reduceEq, and_false, ↓reduceIte]; exact h03)
    | (simp only [Fin.reduceEq, false_and, ↓reduceIte]; exact h12)
    | (simp only [Fin.reduceEq, false_and, ↓reduceIte]; exact h13)
    | (simp only [Fin.reduceEq, false_and, ↓reduceIte]; exact h23)

private theorem distinct_four_kTwo_or_kFive_of_partition {p k i : ℕ} [Fact p.Prime]
    {x : Fin 4 → ZMod (p ^ k)} (hx : Function.Injective x)
    (u₀ u₁ u₂ y₃ : Fin 4) (hu01 : u₀ ≠ u₁) (hu02 : u₀ ≠ u₂) (hu12 : u₁ ≠ u₂)
    (hu03 : u₀ ≠ y₃) (hu13 : u₁ ≠ y₃) (hu23 : u₂ ≠ y₃)
    (hinner : ∀ a b : Fin 3, a ≠ b →
      i < pVal p k (x (![u₀, u₁, u₂] a) - x (![u₀, u₁, u₂] b)) ∧
        pVal p k (x (![u₀, u₁, u₂] a) - x (![u₀, u₁, u₂] b)) < k)
    (hcross : ∀ a : Fin 3, pVal p k (x (![u₀, u₁, u₂] a) - x y₃) = i) :
    (2 < p ∧ ∃ i' j, i' < j ∧ j < k ∧ typeOfSym (diagSym x) = typeFourKTwo p k i' j) ∨
      (∃ i' j m, i' < j ∧ j < m ∧ m < k ∧
        typeOfSym (diagSym x) = typeFourKFive p k i' j m) := by
  let u : Fin 3 → Fin 4 := ![u₀, u₁, u₂]
  have hu_inj : Function.Injective u := fun a b h ↦ by
    fin_cases a <;> fin_cases b <;>
      dsimp only [u, Fin.reduceFinMk, Matrix.cons_val] at h ⊢ <;> first
      | (exact absurd h hu01) | (exact absurd h.symm hu01)
      | (exact absurd h hu02) | (exact absurd h.symm hu02)
      | (exact absurd h hu12) | (exact absurd h.symm hu12)
  rcases triple_pVal_perm (x ∘ u) (hx.comp hu_inj) with ⟨hp2, j, hj, hw⟩ |
      ⟨τ, j, m, hjm, hm, h01, h02, h12'⟩
  · have hij : i < j := by
      obtain ⟨h', _⟩ := hinner 0 1 (by decide)
      rwa [← hw 0 1 (by decide)]
    refine Or.inl ⟨hp2, i, j, hij, hj, ?_⟩
    let lam : Fin 4 → ZMod (p ^ k) :=
      ![0, (p : ZMod (p ^ k)) ^ j, 2 * (p : ZMod (p ^ k)) ^ j, (p : ZMod (p ^ k)) ^ i]
    have hpv_lam : ∀ a b : Fin 4, a < b →
        pVal p k (lam a - lam b) = if b = 3 then i else j := fun a b hab ↦ by
      fin_cases a <;> fin_cases b <;>
        dsimp only [lam, Fin.reduceFinMk, Matrix.cons_val] at hab ⊢ <;> first
        | exact absurd hab (by decide)
        | (simp only [Fin.reduceEq, ↓reduceIte]; exact pVal_zsub_pow hj)
        | (simp only [Fin.reduceEq, ↓reduceIte]; rw [zero_sub, pVal_neg];
            exact pVal_two_mul_pow hp2 hj)
        | (simp only [↓reduceIte]; exact pVal_zsub_pow (hij.trans hj))
        | (simp only [Fin.reduceEq, ↓reduceIte];
            rw [show (p : ZMod (p ^ k)) ^ j - 2 * (p : ZMod (p ^ k)) ^ j =
              -((p : ZMod (p ^ k)) ^ j) by ring, pVal_neg]; exact pVal_prime_pow hj)
        | (simp only [↓reduceIte]; exact pVal_pow_sub_pow hij hj)
        | (simp only [↓reduceIte]; rw [pVal_sub_of_ne (by
              rw [pVal_two_mul_pow hp2 hj, pVal_prime_pow (hij.trans hj)]; exact hij.ne'),
            pVal_two_mul_pow hp2 hj, pVal_prime_pow (hij.trans hj), min_eq_right hij.le])
    have hlam := inj_of_pVal_sub_lt fun a b hab ↦ by
      rcases lt_or_gt_of_ne hab with hlt | hlt
      · rw [hpv_lam a b hlt]; split_ifs <;> omega
      · rw [pVal_symm, hpv_lam b a hlt]; split_ifs <;> omega
    let y : Fin 4 → Fin 4 := ![u 0, u 1, u 2, y₃]
    have hy : Function.Injective y := fun a b h ↦ by
      fin_cases a <;> fin_cases b <;>
        dsimp only [y, u, Fin.reduceFinMk, Matrix.cons_val] at h ⊢ <;> first
        | (exact absurd h hu01) | (exact absurd h.symm hu01)
        | (exact absurd h hu02) | (exact absurd h.symm hu02)
        | (exact absurd h hu12) | (exact absurd h.symm hu12)
        | (exact absurd h hu03) | (exact absurd h.symm hu03)
        | (exact absurd h hu13) | (exact absurd h.symm hu13)
        | (exact absurd h hu23) | (exact absurd h.symm hu23)
    rw [typeFourKTwo_def]
    refine typeOfSym_diagSym_eq_of_inj_pVal hx hlam y hy fun a b hab ↦ ?_
    rw [hpv_lam a b hab]
    fin_cases a <;> fin_cases b <;>
      dsimp only [y, Fin.reduceFinMk, Matrix.cons_val] at hab ⊢ <;> first
      | exact absurd hab (by decide)
      | (simp only [Fin.reduceEq, ↓reduceIte]; exact hw 0 1 (by decide))
      | (simp only [Fin.reduceEq, ↓reduceIte]; exact hw 0 2 (by decide))
      | (simp only [Fin.reduceEq, ↓reduceIte]; exact hw 1 2 (by decide))
      | (simp only [↓reduceIte]; exact hcross 0)
      | (simp only [↓reduceIte]; exact hcross 1)
      | (simp only [↓reduceIte]; exact hcross 2)
  · have hij : i < j := by
      obtain ⟨h', _⟩ := hinner (τ 0) (τ 2) (τ.injective.ne (by decide))
      exact h02 ▸ h'
    refine Or.inr ⟨i, j, m, hij, hjm, hm, ?_⟩
    let lam : Fin 4 → ZMod (p ^ k) :=
      ![0, (p : ZMod (p ^ k)) ^ m, (p : ZMod (p ^ k)) ^ j, (p : ZMod (p ^ k)) ^ i]
    have hpv_lam : ∀ a b : Fin 4, a < b → pVal p k (lam a - lam b) =
        if a = 0 ∧ b = 1 then m else if b = 2 then j else i := fun a b hab ↦ by
      fin_cases a <;> fin_cases b <;>
        dsimp only [lam, Fin.reduceFinMk, Matrix.cons_val] at hab ⊢ <;> first
        | exact absurd hab (by decide)
        | (simp only [and_self, ↓reduceIte]; exact pVal_zsub_pow hm)
        | (simp only [Fin.reduceEq, and_false, ↓reduceIte]; exact pVal_zsub_pow (hjm.trans hm))
        | (simp only [Fin.reduceEq, and_false, ↓reduceIte];
            exact pVal_zsub_pow (hij.trans (hjm.trans hm)))
        | (simp only [Fin.reduceEq, false_and, ↓reduceIte]; exact pVal_pow_sub_pow hjm hm)
        | (simp only [Fin.reduceEq, false_and, ↓reduceIte];
            exact pVal_pow_sub_pow (hij.trans hjm) hm)
        | (simp only [Fin.reduceEq, false_and, ↓reduceIte];
            exact pVal_pow_sub_pow hij (hjm.trans hm))
    have hlam := inj_of_pVal_sub_lt fun a b hab ↦ by
      rcases lt_or_gt_of_ne hab with hlt | hlt
      · rw [hpv_lam a b hlt]; split_ifs <;> omega
      · rw [pVal_symm, hpv_lam b a hlt]; split_ifs <;> omega
    have hu_ne_y3 : ∀ k : Fin 3, u k ≠ y₃ := fun k ↦ by
      fin_cases k <;> dsimp only [u, Fin.reduceFinMk, Matrix.cons_val] <;>
        first | exact hu03 | exact hu13 | exact hu23
    let y : Fin 4 → Fin 4 := ![u (τ 0), u (τ 1), u (τ 2), y₃]
    have hy : Function.Injective y := fun a b h ↦ by
      fin_cases a <;> fin_cases b <;>
        dsimp only [y, Fin.reduceFinMk, Matrix.cons_val] at h ⊢ <;> first
        | (exact absurd (τ.injective (hu_inj h)) (by decide))
        | (exact absurd h (hu_ne_y3 _))
        | (exact absurd h.symm (hu_ne_y3 _))
    rw [typeFourKFive_def]
    refine typeOfSym_diagSym_eq_of_inj_pVal hx hlam y hy fun a b hab ↦ ?_
    rw [hpv_lam a b hab]
    fin_cases a <;> fin_cases b <;>
      dsimp only [y, Fin.reduceFinMk, Matrix.cons_val] at hab ⊢ <;> first
      | exact absurd hab (by decide)
      | (simp only [and_self, ↓reduceIte]; exact h01)
      | (simp only [Fin.reduceEq, and_false, ↓reduceIte]; exact h02)
      | (simp only [Fin.reduceEq, false_and, ↓reduceIte]; exact h12')
      | (simp only [Fin.reduceEq, and_false, ↓reduceIte]; exact hcross (τ 0))
      | (simp only [Fin.reduceEq, false_and, ↓reduceIte]; exact hcross (τ 1))
      | (simp only [Fin.reduceEq, false_and, ↓reduceIte]; exact hcross (τ 2))

private theorem distinct_four_kThree_or_kSix_of_partition {p k i : ℕ} [Fact p.Prime]
    {x : Fin 4 → ZMod (p ^ k)} (hx : Function.Injective x)
    (p₀ p₁ q₀ q₁ : Fin 4) (hp01 : p₀ ≠ p₁) (hq01 : q₀ ≠ q₁)
    (hp0q0 : p₀ ≠ q₀) (hp0q1 : p₀ ≠ q₁) (hp1q0 : p₁ ≠ q₀) (hp1q1 : p₁ ≠ q₁)
    (hia : i < pVal p k (x p₀ - x p₁)) (ha : pVal p k (x p₀ - x p₁) < k)
    (hib : i < pVal p k (x q₀ - x q₁))
    (hle : pVal p k (x q₀ - x q₁) ≤ pVal p k (x p₀ - x p₁))
    (hc00 : pVal p k (x p₀ - x q₀) = i) (hc01 : pVal p k (x p₀ - x q₁) = i)
    (hc10 : pVal p k (x p₁ - x q₀) = i) (hc11 : pVal p k (x p₁ - x q₁) = i) :
    (∃ i' j, i' < j ∧ j < k ∧ typeOfSym (diagSym x) = typeFourKThree p k i' j) ∨
      (∃ i' j m, i' < j ∧ j < m ∧ m < k ∧
        typeOfSym (diagSym x) = typeFourKSix p k i' j m) := by
  let a := pVal p k (x p₀ - x p₁); let b := pVal p k (x q₀ - x q₁)
  let y : Fin 4 → Fin 4 := ![p₀, p₁, q₀, q₁]
  have hy : Function.Injective y := fun u v huv ↦ by
    fin_cases u <;> fin_cases v <;>
      dsimp only [y, Fin.reduceFinMk, Matrix.cons_val] at huv ⊢ <;> first
      | (exact absurd huv hp01) | (exact absurd huv.symm hp01)
      | (exact absurd huv hq01) | (exact absurd huv.symm hq01)
      | (exact absurd huv hp0q0) | (exact absurd huv.symm hp0q0)
      | (exact absurd huv hp0q1) | (exact absurd huv.symm hp0q1)
      | (exact absurd huv hp1q0) | (exact absurd huv.symm hp1q0)
      | (exact absurd huv hp1q1) | (exact absurd huv.symm hp1q1)
  rcases eq_or_lt_of_le hle with hab | hab
  · refine Or.inl ⟨i, a, hia, ha, ?_⟩
    let lam : Fin 4 → ZMod (p ^ k) := ![0, (p : ZMod (p ^ k)) ^ a,
      (p : ZMod (p ^ k)) ^ i, (p : ZMod (p ^ k)) ^ i + (p : ZMod (p ^ k)) ^ a]
    have hpv_lam : ∀ u v : Fin 4, u < v → pVal p k (lam u - lam v) =
        if (u = 0 ∧ v = 1) ∨ (u = 2 ∧ v = 3) then a else i := fun u v huv ↦ by
      fin_cases u <;> fin_cases v <;>
        dsimp only [lam, Fin.reduceFinMk, Matrix.cons_val] at huv ⊢ <;> first
        | exact absurd huv (by decide)
        | (simp only [and_self, true_or, ↓reduceIte]; exact pVal_zsub_pow ha)
        | (simp only [Fin.reduceEq, and_false, or_self, ↓reduceIte];
            exact pVal_zsub_pow (hia.trans ha))
        | (simp only [Fin.reduceEq, and_false, false_and, or_self, ↓reduceIte];
            exact pVal_zsub_add_pow hia ha)
        | (simp only [Fin.reduceEq, false_and, or_self, ↓reduceIte];
            exact pVal_pow_sub_pow hia ha)
        | (simp only [Fin.reduceEq, false_and, and_false, or_self, ↓reduceIte];
            rw [show (p : ZMod (p ^ k)) ^ a - ((p : ZMod (p ^ k)) ^ i +
              (p : ZMod (p ^ k)) ^ a) = -((p : ZMod (p ^ k)) ^ i) by ring, pVal_neg];
            exact pVal_prime_pow (hia.trans ha))
        | (simp only [and_self, or_true, ↓reduceIte];
            rw [show (p : ZMod (p ^ k)) ^ i - ((p : ZMod (p ^ k)) ^ i +
              (p : ZMod (p ^ k)) ^ a) = -((p : ZMod (p ^ k)) ^ a) by ring, pVal_neg];
            exact pVal_prime_pow ha)
    have hlam := inj_of_pVal_sub_lt fun u v huv ↦ by
      rcases lt_or_gt_of_ne huv with hlt | hlt
      · rw [hpv_lam u v hlt]; split_ifs <;> omega
      · rw [pVal_symm, hpv_lam v u hlt]; split_ifs <;> omega
    rw [typeFourKThree_def]
    refine typeOfSym_diagSym_eq_of_inj_pVal hx hlam y hy fun u v huv ↦ ?_
    rw [hpv_lam u v huv]
    fin_cases u <;> fin_cases v <;>
      dsimp only [y, Fin.reduceFinMk, Matrix.cons_val] at huv ⊢ <;> first
      | exact absurd huv (by decide)
      | (simp only [and_self, true_or, ↓reduceIte]; rfl)
      | (simp only [and_self, or_true, ↓reduceIte]; exact hab)
      | (simp only [Fin.reduceEq, and_false, false_and, or_self, ↓reduceIte]; exact hc00)
      | (simp only [Fin.reduceEq, and_false, false_and, or_self, ↓reduceIte]; exact hc01)
      | (simp only [Fin.reduceEq, and_false, false_and, or_self, ↓reduceIte]; exact hc10)
      | (simp only [Fin.reduceEq, and_false, false_and, or_self, ↓reduceIte]; exact hc11)
  · refine Or.inr ⟨i, b, a, hib, hab, ha, ?_⟩
    let lam : Fin 4 → ZMod (p ^ k) := ![0, (p : ZMod (p ^ k)) ^ a,
      (p : ZMod (p ^ k)) ^ i, (p : ZMod (p ^ k)) ^ i + (p : ZMod (p ^ k)) ^ b]
    have hpv_lam : ∀ u v : Fin 4, u < v → pVal p k (lam u - lam v) =
        if u = 0 ∧ v = 1 then a else if u = 2 ∧ v = 3 then b else i := fun u v huv ↦ by
      fin_cases u <;> fin_cases v <;>
        dsimp only [lam, Fin.reduceFinMk, Matrix.cons_val] at huv ⊢ <;> first
        | exact absurd huv (by decide)
        | (simp only [and_self, ↓reduceIte]; exact pVal_zsub_pow ha)
        | (simp only [Fin.reduceEq, and_false, ↓reduceIte];
            exact pVal_zsub_pow (hib.trans (hab.trans ha)))
        | (simp only [Fin.reduceEq, and_false, ↓reduceIte];
            exact pVal_zsub_add_pow hib (hab.trans ha))
        | (simp only [Fin.reduceEq, false_and, ↓reduceIte];
            exact pVal_pow_sub_pow (hib.trans hab) ha)
        | (simp only [Fin.reduceEq, false_and, ↓reduceIte];
            rw [pVal_sub_of_ne (by
              rw [pVal_prime_pow ha,
                pVal_add_pow hib (hab.trans ha)]; exact (hib.trans hab).ne'),
              pVal_prime_pow ha, pVal_add_pow hib (hab.trans ha),
              min_eq_right (hib.trans hab).le])
        | (simp only [Fin.reduceEq, and_self, ↓reduceIte];
            rw [show (p : ZMod (p ^ k)) ^ i - ((p : ZMod (p ^ k)) ^ i +
              (p : ZMod (p ^ k)) ^ b) = -((p : ZMod (p ^ k)) ^ b) by ring, pVal_neg];
            exact pVal_prime_pow (hab.trans ha))
    have hlam := inj_of_pVal_sub_lt fun u v huv ↦ by
      rcases lt_or_gt_of_ne huv with hlt | hlt
      · rw [hpv_lam u v hlt]; split_ifs <;> omega
      · rw [pVal_symm, hpv_lam v u hlt]; split_ifs <;> omega
    rw [typeFourKSix_def]
    refine typeOfSym_diagSym_eq_of_inj_pVal hx hlam y hy fun u v huv ↦ ?_
    rw [hpv_lam u v huv]
    fin_cases u <;> fin_cases v <;>
      dsimp only [y, Fin.reduceFinMk, Matrix.cons_val] at huv ⊢ <;> first
      | exact absurd huv (by decide)
      | (simp only [and_self, ↓reduceIte]; rfl)
      | (simp only [Fin.reduceEq, false_and, and_self, ↓reduceIte]; done)
      | (simp only [Fin.reduceEq, and_false, false_and, ↓reduceIte]; exact hc00)
      | (simp only [Fin.reduceEq, and_false, false_and, ↓reduceIte]; exact hc01)
      | (simp only [Fin.reduceEq, and_false, false_and, ↓reduceIte]; exact hc10)
      | (simp only [Fin.reduceEq, and_false, false_and, ↓reduceIte]; exact hc11)

private theorem distinct_four_cases {p k : ℕ} [Fact p.Prime] (x : Fin 4 → ZMod (p ^ k))
    (hx : Function.Injective x) :
    (3 < p ∧ ∃ i < k, typeOfSym (diagSym x) = typeFourKOne p k i) ∨
      (2 < p ∧ ∃ i j, i < j ∧ j < k ∧ typeOfSym (diagSym x) = typeFourKTwo p k i j) ∨
      (∃ i j, i < j ∧ j < k ∧ typeOfSym (diagSym x) = typeFourKThree p k i j) ∨
      (2 < p ∧ ∃ i j, i < j ∧ j < k ∧ typeOfSym (diagSym x) = typeFourKFour p k i j) ∨
      (∃ i j m, i < j ∧ j < m ∧ m < k ∧ typeOfSym (diagSym x) = typeFourKFive p k i j m) ∨
      (∃ i j m, i < j ∧ j < m ∧ m < k ∧ typeOfSym (diagSym x) = typeFourKSix p k i j m) := by
  classical
  let W : Finset ℕ := (Finset.univ : Finset (Fin 4)).offDiag.image fun uv ↦
    pVal p k (x uv.1 - x uv.2)
  have hW_ne : W.Nonempty := ⟨pVal p k (x 0 - x 1), Finset.mem_image.mpr ⟨(0, 1),
    Finset.mem_offDiag.mpr ⟨Finset.mem_univ _, Finset.mem_univ _, by decide⟩, rfl⟩⟩
  let i := W.min' hW_ne
  have hi_mem : i ∈ W := Finset.min'_mem W hW_ne
  obtain ⟨⟨u₀, v₀⟩, huv₀, hu₀v₀⟩ := Finset.mem_image.mp hi_mem
  have hu₀v₀_ne : u₀ ≠ v₀ := (Finset.mem_offDiag.mp huv₀).2.2
  have hik : i < k := hu₀v₀ ▸ pVal_lt_of_ne_zero (sub_ne_zero.mpr (hx.ne hu₀v₀_ne))
  have hi_le : ∀ u v : Fin 4, u ≠ v → i ≤ pVal p k (x u - x v) := fun u v huv ↦
    Finset.min'_le W _ (Finset.mem_image.mpr ⟨(u, v),
      Finset.mem_offDiag.mpr ⟨Finset.mem_univ _, Finset.mem_univ _, huv⟩, rfl⟩)
  let R : Fin 4 → Fin 4 → Prop := fun u v ↦ i + 1 ≤ pVal p k (x u - x v)
  have hR_refl : ∀ u, R u u := fun u ↦ by simp only [R, sub_self, pVal_zero]; omega
  have hR_symm : ∀ u v, R u v → R v u := fun u v h ↦ by
    simpa only [R, pVal_symm (x v) (x u)] using h
  have hR_trans : ∀ u v w, R u v → R v w → R u w := fun u v w huv hvw ↦ by
    have hm := pVal_sub_ultrametric (x v) (x u) (x w)
    rw [pVal_symm (x v) (x u)] at hm
    change min (pVal p k (x u - x v)) (pVal p k (x v - x w)) ≤ pVal p k (x u - x w) at hm
    dsimp only [R] at huv hvw ⊢; omega
  let cls : Fin 4 → Finset (Fin 4) := fun u ↦ Finset.univ.filter (R u)
  let C : Finset (Finset (Fin 4)) := Finset.univ.image cls
  have hcls_eq : ∀ u v, cls u = cls v ↔ R u v := fun u v ↦ ⟨fun h ↦ by
      have hv : v ∈ cls v := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hR_refl v⟩
      rw [← h] at hv; exact (Finset.mem_filter.mp hv).2,
    fun h ↦ Finset.ext fun w ↦ by
      simp only [cls, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun huw ↦ hR_trans v u w (hR_symm u v h) huw, fun hvw ↦ hR_trans u v w h hvw⟩⟩
  have hC_ne : ∀ A ∈ C, A.Nonempty := fun A hA ↦ by
    obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hA
    exact ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hR_refl u⟩⟩
  have hC_disj : Set.PairwiseDisjoint (C : Set (Finset (Fin 4))) id := fun A₁ hA₁ A₂ hA₂ hne ↦ by
    obtain ⟨u₁, _, rfl⟩ := Finset.mem_image.mp hA₁
    obtain ⟨u₂, _, rfl⟩ := Finset.mem_image.mp hA₂
    change Disjoint (cls u₁) (cls u₂)
    rw [Finset.disjoint_left]; intro w hw₁ hw₂
    rw [Finset.mem_filter] at hw₁ hw₂
    exact hne ((hcls_eq u₁ u₂).mpr (hR_trans u₁ w u₂ hw₁.2 (hR_symm u₂ w hw₂.2)))
  have hC_uni : C.biUnion id = Finset.univ := by
    ext u; simp only [Finset.mem_biUnion, id_eq, Finset.mem_univ, iff_true]
    exact ⟨cls u, Finset.mem_image_of_mem _ (Finset.mem_univ _),
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hR_refl u⟩⟩
  have hC_sum : ∑ A ∈ C, A.card = 4 := by
    have h := Finset.card_biUnion hC_disj
    simp only [id_eq] at h
    rw [← h, hC_uni, Finset.card_univ, Fintype.card_fin]
  have hC_le_four : C.card ≤ 4 := by
    have h1 : ∑ _A ∈ C, 1 ≤ ∑ A ∈ C, A.card :=
      Finset.sum_le_sum fun A hA ↦ (hC_ne A hA).card_pos
    simp only [Finset.sum_const, smul_eq_mul, mul_one] at h1
    omega
  have hC_ge_two : 2 ≤ C.card := by
    have hne : cls u₀ ≠ cls v₀ := fun h ↦ by
      have hr := (hcls_eq u₀ v₀).mp h; dsimp only [R] at hr; dsimp only at hu₀v₀; omega
    exact Finset.one_lt_card_iff.mpr ⟨cls u₀, cls v₀,
      Finset.mem_image_of_mem _ (Finset.mem_univ _),
      Finset.mem_image_of_mem _ (Finset.mem_univ _), hne⟩
  have hdiff : ∀ {A₁ A₂ : Finset (Fin 4)}, A₁ ∈ C → A₂ ∈ C → A₁ ≠ A₂ →
      ∀ u ∈ A₁, ∀ v ∈ A₂, pVal p k (x u - x v) = i := fun hA₁ hA₂ hne u hu v hv ↦ by
    obtain ⟨a₁, _, rfl⟩ := Finset.mem_image.mp hA₁
    obtain ⟨a₂, _, rfl⟩ := Finset.mem_image.mp hA₂
    rw [Finset.mem_filter] at hu hv
    have huv : u ≠ v := fun h ↦ by
      subst h
      exact hne ((hcls_eq a₁ a₂).mpr (hR_trans a₁ u a₂ hu.2 (hR_symm a₂ u hv.2)))
    have hnr : ¬ R u v := fun hr ↦ hne ((hcls_eq a₁ a₂).mpr
      (hR_trans a₁ u a₂ hu.2 (hR_trans u v a₂ hr (hR_symm a₂ v hv.2))))
    dsimp only [R] at hnr; have := hi_le u v huv; omega
  have hC_le_p : C.card ≤ p := by
    let eC := (Fintype.equivFin C).symm
    let rep : Fin (Fintype.card C) → Fin 4 := fun q ↦ (hC_ne (eC q).1 (eC q).2).choose
    have hle := card_le_prime_of_pairwise_pVal_eq hik (fun q ↦ x (rep q)) fun q₁ q₂ hq ↦ by
      have hne : (eC q₁).1 ≠ (eC q₂).1 := fun h ↦ hq (eC.injective (Subtype.ext h))
      exact hdiff (eC q₁).2 (eC q₂).2 hne (rep q₁) (hC_ne (eC q₁).1 (eC q₁).2).choose_spec
        (rep q₂) (hC_ne (eC q₂).1 (eC q₂).2).choose_spec
    simpa only [Fintype.card_coe] using hle
  have hsame : ∀ {A : Finset (Fin 4)}, A ∈ C → ∀ {u v : Fin 4}, u ∈ A → v ∈ A → u ≠ v →
      i < pVal p k (x u - x v) ∧ pVal p k (x u - x v) < k := fun {A} hA {u v} hu hv huv ↦ by
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hA
    rw [Finset.mem_filter] at hu hv
    have hr := hR_trans u a v (hR_symm a u hu.2) hv.2
    exact ⟨Nat.lt_of_succ_le hr, pVal_lt_of_ne_zero (sub_ne_zero.mpr (hx.ne huv))⟩
  rcases (by omega : C.card = 4 ∨ C.card = 3 ∨ C.card = 2) with hC4 | hC3 | hC2
  · have hp3 : 3 < p := by omega
    refine Or.inl ⟨hp3, i, hik, distinct_four_kOne_of_all_eq hx hp3 hik fun u v huv ↦ ?_⟩
    have hcard1 : ∀ A ∈ C, A.card = 1 := fun A hA ↦ by
      by_contra hne1
      have h2 : 2 ≤ A.card := by have := (hC_ne A hA).card_pos; omega
      have hsum_er : ∑ B ∈ C.erase A, B.card = 4 - A.card := by
        have := Finset.add_sum_erase C Finset.card hA; omega
      have hsum_ge : (C.erase A).card ≤ ∑ B ∈ C.erase A, B.card := by
        have h : ∑ _B ∈ C.erase A, 1 ≤ ∑ B ∈ C.erase A, B.card :=
          Finset.sum_le_sum fun B hB ↦ (hC_ne B (Finset.mem_of_mem_erase hB)).card_pos
        simpa only [Finset.sum_const, smul_eq_mul, mul_one] using h
      have hce : (C.erase A).card = 3 := by rw [Finset.card_erase_of_mem hA, hC4]
      omega
    have huC : cls u ∈ C := Finset.mem_image_of_mem _ (Finset.mem_univ u)
    have hvC : cls v ∈ C := Finset.mem_image_of_mem _ (Finset.mem_univ v)
    have hne : cls u ≠ cls v := fun heq ↦ by
      obtain ⟨z, hz⟩ := Finset.card_eq_one.mp (hcard1 (cls u) huC)
      have hu' : u ∈ ({z} : Finset (Fin 4)) := hz ▸ Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, hR_refl u⟩
      have hv' : v ∈ ({z} : Finset (Fin 4)) := hz ▸ heq ▸ Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, hR_refl v⟩
      rw [Finset.mem_singleton] at hu' hv'; exact huv (hu'.trans hv'.symm)
    exact hdiff huC hvC hne u (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hR_refl u⟩)
      v (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hR_refl v⟩)
  · have hp2 : 2 < p := by omega
    obtain ⟨A₁, A₂, A₃, h12, h13, h23, hC_eq⟩ := Finset.card_eq_three.mp hC3
    have hA1 : A₁ ∈ C := hC_eq ▸ by simp
    have hA2 : A₂ ∈ C := hC_eq ▸ by simp
    have hA3 : A₃ ∈ C := hC_eq ▸ by simp
    have hsum3 : A₁.card + A₂.card + A₃.card = 4 := by
      rw [hC_eq, Finset.sum_insert (by simp [h12, h13]), Finset.sum_pair h23] at hC_sum; omega
    have hc1 : 1 ≤ A₁.card := (hC_ne A₁ hA1).card_pos
    have hc2 : 1 ≤ A₂.card := (hC_ne A₂ hA2).card_pos
    have hc3 : 1 ≤ A₃.card := (hC_ne A₃ hA3).card_pos
    have hKFour : ∀ {A B D : Finset (Fin 4)}, A ∈ C → B ∈ C → D ∈ C → A ≠ B → A ≠ D → B ≠ D →
        A.card = 2 → B.card = 1 → D.card = 1 →
        ∃ i j, i < j ∧ j < k ∧ typeOfSym (diagSym x) = typeFourKFour p k i j := by
      intro A B D hA hB hD hAB hAD hBD hAc hBc hDc
      obtain ⟨y₀, y₁, hy01, hAeq⟩ := Finset.card_eq_two.mp hAc
      obtain ⟨y₂, hBeq⟩ := Finset.card_eq_one.mp hBc
      obtain ⟨y₃, hDeq⟩ := Finset.card_eq_one.mp hDc
      have hy0A : y₀ ∈ A := hAeq ▸ by simp
      have hy1A : y₁ ∈ A := hAeq ▸ by simp
      have hy2B : y₂ ∈ B := hBeq ▸ by simp
      have hy3D : y₃ ∈ D := hDeq ▸ by simp
      obtain ⟨hij, hj⟩ := hsame hA hy0A hy1A hy01
      exact ⟨i, pVal p k (x y₀ - x y₁), hij, hj, distinct_four_kFour_of_partition hx hp2 hij hj
        y₀ y₁ y₂ y₃ hy01
        (fun h ↦ Finset.disjoint_left.mp (hC_disj hA hB hAB) hy0A (h ▸ hy2B))
        (fun h ↦ Finset.disjoint_left.mp (hC_disj hA hD hAD) hy0A (h ▸ hy3D))
        (fun h ↦ Finset.disjoint_left.mp (hC_disj hA hB hAB) hy1A (h ▸ hy2B))
        (fun h ↦ Finset.disjoint_left.mp (hC_disj hA hD hAD) hy1A (h ▸ hy3D))
        (fun h ↦ Finset.disjoint_left.mp (hC_disj hB hD hBD) hy2B (h ▸ hy3D))
        rfl (hdiff hA hB hAB y₀ hy0A y₂ hy2B) (hdiff hA hD hAD y₀ hy0A y₃ hy3D)
        (hdiff hA hB hAB y₁ hy1A y₂ hy2B) (hdiff hA hD hAD y₁ hy1A y₃ hy3D)
        (hdiff hB hD hBD y₂ hy2B y₃ hy3D)⟩
    rcases (by omega : (A₁.card = 2 ∧ A₂.card = 1 ∧ A₃.card = 1) ∨
        (A₂.card = 2 ∧ A₁.card = 1 ∧ A₃.card = 1) ∨
        (A₃.card = 2 ∧ A₁.card = 1 ∧ A₂.card = 1)) with
      ⟨h1, h2, h3⟩ | ⟨h2, h1, h3⟩ | ⟨h3, h1, h2⟩
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hp2, hKFour hA1 hA2 hA3 h12 h13 h23 h1 h2 h3⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hp2, hKFour hA2 hA1 hA3 h12.symm h23 h13 h2 h1 h3⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hp2,
      hKFour hA3 hA1 hA2 h13.symm h23.symm h12 h3 h1 h2⟩)))
  · obtain ⟨A₁, A₂, h12, hC_eq⟩ := Finset.card_eq_two.mp hC2
    have hA1 : A₁ ∈ C := hC_eq ▸ by simp
    have hA2 : A₂ ∈ C := hC_eq ▸ by simp
    have hsum2 : A₁.card + A₂.card = 4 := by
      rw [hC_eq, Finset.sum_pair h12] at hC_sum; exact hC_sum
    have hc1 : 1 ≤ A₁.card := (hC_ne A₁ hA1).card_pos
    have hc2 : 1 ≤ A₂.card := (hC_ne A₂ hA2).card_pos
    have hThreeOne : ∀ {A B : Finset (Fin 4)}, A ∈ C → B ∈ C → A ≠ B →
        A.card = 3 → B.card = 1 →
        (2 < p ∧ ∃ i j, i < j ∧ j < k ∧ typeOfSym (diagSym x) = typeFourKTwo p k i j) ∨
          (∃ i j m, i < j ∧ j < m ∧ m < k ∧
            typeOfSym (diagSym x) = typeFourKFive p k i j m) := by
      intro A B hA hB hAB hAc hBc
      obtain ⟨u₀, u₁, u₂, hu01, hu02, hu12, hAeq⟩ := Finset.card_eq_three.mp hAc
      obtain ⟨y₃, hBeq⟩ := Finset.card_eq_one.mp hBc
      have hu_mem : ∀ a : Fin 3, ![u₀, u₁, u₂] a ∈ A := fun a ↦ by
        fin_cases a <;> rw [hAeq] <;> simp
      have hy3B : y₃ ∈ B := hBeq ▸ by simp
      exact distinct_four_kTwo_or_kFive_of_partition hx u₀ u₁ u₂ y₃ hu01 hu02 hu12
        (fun h ↦ Finset.disjoint_left.mp (hC_disj hA hB hAB) (hu_mem 0) (h ▸ hy3B))
        (fun h ↦ Finset.disjoint_left.mp (hC_disj hA hB hAB) (hu_mem 1) (h ▸ hy3B))
        (fun h ↦ Finset.disjoint_left.mp (hC_disj hA hB hAB) (hu_mem 2) (h ▸ hy3B))
        (fun a b hab ↦ hsame hA (hu_mem a) (hu_mem b) (fun h ↦ hab (by
          fin_cases a <;> fin_cases b <;>
            dsimp only at h ⊢ <;> first
            | (exact absurd h hu01) | (exact absurd h.symm hu01)
            | (exact absurd h hu02) | (exact absurd h.symm hu02)
            | (exact absurd h hu12) | (exact absurd h.symm hu12))))
        (fun a ↦ hdiff hA hB hAB _ (hu_mem a) y₃ hy3B)
    rcases (by omega : (A₁.card = 3 ∧ A₂.card = 1) ∨ (A₂.card = 3 ∧ A₁.card = 1) ∨
        (A₁.card = 2 ∧ A₂.card = 2)) with ⟨h1, h2⟩ | ⟨h2, h1⟩ | ⟨h1, h2⟩
    · rcases hThreeOne hA1 hA2 h12 h1 h2 with h | h
      exacts [Or.inr (Or.inl h), Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))]
    · rcases hThreeOne hA2 hA1 h12.symm h2 h1 with h | h
      exacts [Or.inr (Or.inl h), Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))]
    · obtain ⟨y₀, y₁, hy01, hA1eq⟩ := Finset.card_eq_two.mp h1
      obtain ⟨y₂, y₃, hy23, hA2eq⟩ := Finset.card_eq_two.mp h2
      have hTwoTwo : ∀ {A B : Finset (Fin 4)} {p₀ p₁ q₀ q₁ : Fin 4},
          A ∈ C → B ∈ C → A ≠ B → p₀ ∈ A → p₁ ∈ A → p₀ ≠ p₁ →
          q₀ ∈ B → q₁ ∈ B → q₀ ≠ q₁ →
          pVal p k (x q₀ - x q₁) ≤ pVal p k (x p₀ - x p₁) →
          (∃ i j, i < j ∧ j < k ∧ typeOfSym (diagSym x) = typeFourKThree p k i j) ∨
            (∃ i j m, i < j ∧ j < m ∧ m < k ∧
              typeOfSym (diagSym x) = typeFourKSix p k i j m) := by
        intro A B p₀ p₁ q₀ q₁ hA hB hAB hp0 hp1 hp01 hq0 hq1 hq01 hle
        obtain ⟨hia, ha⟩ := hsame hA hp0 hp1 hp01
        obtain ⟨hib, _⟩ := hsame hB hq0 hq1 hq01
        exact distinct_four_kThree_or_kSix_of_partition hx p₀ p₁ q₀ q₁ hp01 hq01
          (fun h ↦ Finset.disjoint_left.mp (hC_disj hA hB hAB) hp0 (h ▸ hq0))
          (fun h ↦ Finset.disjoint_left.mp (hC_disj hA hB hAB) hp0 (h ▸ hq1))
          (fun h ↦ Finset.disjoint_left.mp (hC_disj hA hB hAB) hp1 (h ▸ hq0))
          (fun h ↦ Finset.disjoint_left.mp (hC_disj hA hB hAB) hp1 (h ▸ hq1))
          hia ha hib hle
          (hdiff hA hB hAB p₀ hp0 q₀ hq0) (hdiff hA hB hAB p₀ hp0 q₁ hq1)
          (hdiff hA hB hAB p₁ hp1 q₀ hq0) (hdiff hA hB hAB p₁ hp1 q₁ hq1)
      rcases le_total (pVal p k (x y₂ - x y₃)) (pVal p k (x y₀ - x y₁)) with hle | hle
      · rcases hTwoTwo hA1 hA2 h12 (hA1eq ▸ by simp) (hA1eq ▸ by simp) hy01
            (hA2eq ▸ by simp) (hA2eq ▸ by simp) hy23 hle with h | h
        exacts [Or.inr (Or.inr (Or.inl h)), Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))]
      · rcases hTwoTwo hA2 hA1 h12.symm (hA2eq ▸ by simp) (hA2eq ▸ by simp) hy23
            (hA1eq ▸ by simp) (hA1eq ▸ by simp) hy01 hle with h | h
        exacts [Or.inr (Or.inr (Or.inl h)), Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))]

/-- Complete case exhaustion of `MatrixType 4 p k` into the 12 canonical Table 1–3 families. -/
theorem matrixType_four_cases {p k : ℕ} [Fact p.Prime] (T : MatrixType 4 p k) :
    T = typeFourScalar p k ∨
      (∃ i < k, T = typeFourThreeOne p k i) ∨
      (∃ i < k, T = typeFourTwoTwo p k i) ∨
      (2 < p ∧ ∃ i < k, T = typeFourGOne p k i) ∨
      (∃ i j, i < j ∧ j < k ∧ T = typeFourGTwo p k i j) ∨
      (∃ i j, i < j ∧ j < k ∧ T = typeFourGThree p k i j) ∨
      (3 < p ∧ ∃ i < k, T = typeFourKOne p k i) ∨
      (2 < p ∧ ∃ i j, i < j ∧ j < k ∧ T = typeFourKTwo p k i j) ∨
      (∃ i j, i < j ∧ j < k ∧ T = typeFourKThree p k i j) ∨
      (2 < p ∧ ∃ i j, i < j ∧ j < k ∧ T = typeFourKFour p k i j) ∨
      (∃ i j m, i < j ∧ j < m ∧ m < k ∧ T = typeFourKFive p k i j m) ∨
      (∃ i j m, i < j ∧ j < m ∧ m < k ∧ T = typeFourKSix p k i j m) := by
  classical
  obtain ⟨s, rfl⟩ := exists_sym_of_matrixType T
  obtain ⟨d, rfl⟩ := exists_fun_of_sym s
  let S : Finset (ZMod (p ^ k)) := (diagSym d : Multiset (ZMod (p ^ k))).toFinset
  have hS_ne : S.Nonempty := ⟨d 0, by
    rw [Multiset.mem_toFinset, diagSym_coe]
    exact Multiset.mem_map_of_mem d (Finset.mem_val.mpr (Finset.mem_univ (0 : Fin 4)))⟩
  have hS_le : S.card ≤ 4 :=
    (Multiset.toFinset_card_le _).trans (by simp [diagSym_coe])
  have hS_pos : 1 ≤ S.card := hS_ne.card_pos
  have hcnt_sum : ∑ x ∈ S, (diagSym d : Multiset (ZMod (p ^ k))).count x = 4 := by
    change ∑ x ∈ (diagSym d : Multiset (ZMod (p ^ k))).toFinset,
      (diagSym d : Multiset (ZMod (p ^ k))).count x = 4
    rw [Multiset.toFinset_sum_count_eq, diagSym_coe, Multiset.card_map,
      Finset.card_val, Finset.card_univ, Fintype.card_fin]
  have hcnt_pos : ∀ x ∈ S, 1 ≤ (diagSym d : Multiset (ZMod (p ^ k))).count x := fun x hx ↦
    Multiset.count_pos.mpr (Multiset.mem_toFinset.mp hx)
  rcases (by omega : S.card = 1 ∨ S.card = 2 ∨ S.card = 3 ∨ S.card = 4) with
      hS1 | hS2 | hS3 | hS4
  · obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hS1
    left; rw [typeFourScalar_def,
      show (![0, 0, 0, 0] : Fin 4 → ZMod (p ^ k)) = fun _ ↦ 0 from by
        ext t; fin_cases t <;> rfl,
      show d = fun _ ↦ a from funext fun t ↦ by
        have ht : d t ∈ S := Multiset.mem_toFinset.mpr
          (diagSym_coe d ▸ Multiset.mem_map_of_mem d (Finset.mem_val.mpr (Finset.mem_univ t)))
        rw [ha, Finset.mem_singleton] at ht; exact ht,
      typeOfSym_eq_iff]
    exact hasSameType_const_zero (by decide) a
  · obtain ⟨x, y, hxy, hS_eq⟩ := Finset.card_eq_two.mp hS2
    have hxS : x ∈ S := hS_eq ▸ by simp
    have hyS : y ∈ S := hS_eq ▸ by simp
    have hcx := hcnt_pos x hxS; have hcy := hcnt_pos y hyS
    have hsum2 : (diagSym d : Multiset _).count x + (diagSym d : Multiset _).count y = 4 := by
      rwa [hS_eq, Finset.sum_pair hxy] at hcnt_sum
    have hmem_only : ∀ z, z ∉ S → (diagSym d : Multiset (ZMod (p ^ k))).count z = 0 := fun z hz ↦
      Multiset.count_eq_zero.mpr (mt Multiset.mem_toFinset.mpr hz)
    have hThreeOne : ∀ (a b : ZMod (p ^ k)), a ≠ b →
        (diagSym d : Multiset (ZMod (p ^ k))).count a = 3 →
        (diagSym d : Multiset (ZMod (p ^ k))).count b = 1 →
        (∀ z, z ≠ a → z ≠ b → (diagSym d : Multiset (ZMod (p ^ k))).count z = 0) →
        ∃ i < k, typeOfSym (diagSym d) = typeFourThreeOne p k i := fun a b hab hca hcb hcz ↦ by
      let i := pVal p k (a - b)
      have hik : i < k := pVal_lt_of_ne_zero (sub_ne_zero.mpr hab)
      have h0i : (0 : ZMod (p ^ k)) ≠ (p : ZMod (p ^ k)) ^ i :=
        ne_of_pVal_sub_lt (by rw [pVal_zsub_pow hik]; exact hik)
      refine ⟨i, hik, ?_⟩; rw [typeFourThreeOne_def]
      refine hasSameType_twoDistinct (m₁ := 3) (m₂ := 1) hab h0i (diagSym d)
        (diagSym ![0, 0, 0, (p : ZMod (p ^ k)) ^ i]) ?_ ?_ (by decide) (by decide)
        (by rw [pVal_zsub_pow hik])
      · ext z; rw [Multiset.count_add, Multiset.count_replicate, Multiset.count_replicate]
        by_cases hza : z = a
        · subst hza; rw [hca]; simp [hab.symm]
        · by_cases hzb : z = b
          · subst hzb; rw [hcb]; simp [hab]
          · rw [hcz z hza hzb]; simp [Ne.symm hza, Ne.symm hzb]
      · ext z; rw [diagSym_four_count, Multiset.count_add, Multiset.count_replicate,
          Multiset.count_replicate]
        by_cases hz0 : z = 0
        · subst hz0; simp [h0i, h0i.symm]
        · by_cases hzi : z = (p : ZMod (p ^ k)) ^ i
          · subst hzi; simp [hz0, Ne.symm hz0]
          · simp [hz0, hzi, Ne.symm hz0, Ne.symm hzi]
    rcases (by omega : ((diagSym d : Multiset _).count x = 3 ∧
          (diagSym d : Multiset _).count y = 1) ∨
        ((diagSym d : Multiset _).count y = 3 ∧ (diagSym d : Multiset _).count x = 1) ∨
        ((diagSym d : Multiset _).count x = 2 ∧ (diagSym d : Multiset _).count y = 2)) with
      ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inr (Or.inl (hThreeOne x y hxy h1 h2 fun z hzx hzy ↦
        hmem_only z (by rw [hS_eq]; simp [hzx, hzy])))
    · exact Or.inr (Or.inl (hThreeOne y x hxy.symm h1 h2 fun z hzy hzx ↦
        hmem_only z (by rw [hS_eq]; simp [hzx, hzy])))
    · right; right; left
      let i := pVal p k (x - y)
      have hik : i < k := pVal_lt_of_ne_zero (sub_ne_zero.mpr hxy)
      have h0i : (0 : ZMod (p ^ k)) ≠ (p : ZMod (p ^ k)) ^ i :=
        ne_of_pVal_sub_lt (by rw [pVal_zsub_pow hik]; exact hik)
      refine ⟨i, hik, ?_⟩; rw [typeFourTwoTwo_def]
      refine hasSameType_twoDistinct (m₁ := 2) (m₂ := 2) hxy h0i (diagSym d)
        (diagSym ![0, 0, (p : ZMod (p ^ k)) ^ i, (p : ZMod (p ^ k)) ^ i]) ?_ ?_
        (by decide) (by decide) (by rw [pVal_zsub_pow hik])
      · ext z; rw [Multiset.count_add, Multiset.count_replicate, Multiset.count_replicate]
        by_cases hzx : z = x
        · subst hzx; rw [h1]; simp [hxy.symm]
        · by_cases hzy : z = y
          · subst hzy; rw [h2]; simp [hxy]
          · rw [hmem_only z (by rw [hS_eq]; simp [hzx, hzy])]; simp [Ne.symm hzx, Ne.symm hzy]
      · ext z; rw [diagSym_four_count, Multiset.count_add, Multiset.count_replicate,
          Multiset.count_replicate]
        by_cases hz0 : z = 0
        · subst hz0; simp [h0i, h0i.symm]
        · by_cases hzi : z = (p : ZMod (p ^ k)) ^ i
          · subst hzi; simp [hz0, Ne.symm hz0]
          · simp [hz0, hzi, Ne.symm hz0, Ne.symm hzi]
  · obtain ⟨x, y, z, hxy, hxz, hyz, hS_eq⟩ := Finset.card_eq_three.mp hS3
    have hxS : x ∈ S := hS_eq ▸ by simp
    have hyS : y ∈ S := hS_eq ▸ by simp
    have hzS : z ∈ S := hS_eq ▸ by simp
    have hcx := hcnt_pos x hxS; have hcy := hcnt_pos y hyS; have hcz := hcnt_pos z hzS
    have hsum3 : (diagSym d : Multiset _).count x + (diagSym d : Multiset _).count y +
        (diagSym d : Multiset _).count z = 4 := by
      rw [hS_eq, Finset.sum_insert (by simp [hxy, hxz]), Finset.sum_pair hyz] at hcnt_sum; omega
    have h211 : ∀ (a b c : ZMod (p ^ k)), a ≠ b → a ≠ c → b ≠ c → S = {a, b, c} →
        (diagSym d : Multiset (ZMod (p ^ k))).count a = 2 →
        (diagSym d : Multiset (ZMod (p ^ k))).count b = 1 →
        (diagSym d : Multiset (ZMod (p ^ k))).count c = 1 →
        (2 < p ∧ ∃ i < k, typeOfSym (diagSym d) = typeFourGOne p k i) ∨
          ∃ i j, i < j ∧ j < k ∧
            (typeOfSym (diagSym d) = typeFourGTwo p k i j ∨
             typeOfSym (diagSym d) = typeFourGThree p k i j) := by
      intro a b c hab hac hbc hSabc hca hcb hcc
      have hd_eq : diagSym d = diagSym ![a, a, b, c] := Sym.ext (Multiset.ext.mpr fun w ↦ by
        rw [diagSym_four_count]
        by_cases ha : w = a
        · subst ha; rw [hca]; simp [hab, hac]
        · by_cases hb : w = b
          · subst hb; rw [hcb]; simp [hab.symm, hbc]
          · by_cases hc : w = c
            · subst hc; rw [hcc]; simp [hac.symm, hbc.symm]
            · have hnot : w ∉ (diagSym d : Multiset (ZMod (p ^ k))).toFinset := by
                change w ∉ S; rw [hSabc]; simp [ha, hb, hc]
              rw [Multiset.count_eq_zero.mpr (mt Multiset.mem_toFinset.mpr hnot)]
              simp [ha, hb, hc])
      rw [hd_eq]; exact twoOneOne_cases hab hac hbc
    rcases (by omega : ((diagSym d : Multiset _).count x = 2 ∧
          (diagSym d : Multiset _).count y = 1 ∧ (diagSym d : Multiset _).count z = 1) ∨
        ((diagSym d : Multiset _).count y = 2 ∧ (diagSym d : Multiset _).count x = 1 ∧
          (diagSym d : Multiset _).count z = 1) ∨
        ((diagSym d : Multiset _).count z = 2 ∧ (diagSym d : Multiset _).count x = 1 ∧
          (diagSym d : Multiset _).count y = 1)) with
      ⟨h1, h2, h3⟩ | ⟨h2, h1, h3⟩ | ⟨h3, h1, h2⟩
    · rcases h211 x y z hxy hxz hyz hS_eq h1 h2 h3 with h | ⟨i, j, hij, hj, h | h⟩
      exacts [Or.inr (Or.inr (Or.inr (Or.inl h))),
        Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨i, j, hij, hj, h⟩)))),
        Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨i, j, hij, hj, h⟩)))))]
    · rcases h211 y x z hxy.symm hyz hxz (by rw [hS_eq]; ext w; simp [or_left_comm])
          h2 h1 h3 with h | ⟨i, j, hij, hj, h | h⟩
      exacts [Or.inr (Or.inr (Or.inr (Or.inl h))),
        Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨i, j, hij, hj, h⟩)))),
        Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨i, j, hij, hj, h⟩)))))]
    · rcases h211 z x y hxz.symm hyz.symm hxy (by rw [hS_eq]; ext w; simp [or_comm, or_left_comm])
          h3 h1 h2 with h | ⟨i, j, hij, hj, h | h⟩
      exacts [Or.inr (Or.inr (Or.inr (Or.inl h))),
        Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨i, j, hij, hj, h⟩)))),
        Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨i, j, hij, hj, h⟩)))))]
  · have himg : (Finset.univ.image d).card = (Finset.univ : Finset (Fin 4)).card := by
      rw [show Finset.univ.image d = S from by
          ext w
          simp only [Finset.mem_image, Finset.mem_univ, true_and, S, Multiset.mem_toFinset,
            diagSym_coe, Multiset.mem_map, Finset.mem_val],
        hS4, Finset.card_univ, Fintype.card_fin]
    have hd : Function.Injective d := fun a b h ↦
      Finset.card_image_iff.mp himg (Finset.mem_univ a) (Finset.mem_univ b) h
    rcases distinct_four_cases d hd with h | h | h | h | h | h
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inr (Or.inr (Or.inr (Or.inl h)))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))))))))

end Exhaustion

end Papers.arxiv_2412_11358
