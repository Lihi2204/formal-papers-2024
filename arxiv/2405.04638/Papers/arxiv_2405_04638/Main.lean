module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sophie Huczynska, Jonathan Jedwab, Laura
   Johnson, "Additive triples in groups of odd prime order", arXiv:2405.04638,
   https://arxiv.org/abs/2405.04638. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_04638.Bounds
public import Papers.arxiv_2405_04638.Constructions
public import Papers.arxiv_2405_04638.Defs
public import Papers.arxiv_2405_04638.Multisets
public import Papers.arxiv_2405_04638.Preliminaries

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Main Spectrum Theorem, Schur-Triple Corollaries, and Composite Counterexample

Formalizes Theorem 1.4 (`thm:main`), Theorem 1.3 (`thm:hmy` (i)–(iii)), the Section 5 composite
`p = 9` counterexample (`r(A, B, B) = 24 < f(7, 6) = 25`), and joint non-vacuity checks for
Sophie Huczynska, Jonathan Jedwab, and Laura Johnson,
*Additive triples in groups of odd prime order* (`arXiv:2405.04638`).

## Main declarations

- `Papers.arxiv_2405_04638.mem_addTripleCount_spectrum_iff`,
  `Papers.arxiv_2405_04638.addTripleCount_image_eq_Icc`: Theorem 1.4 (`thm:main`), proving the
  exact spectrum of `r(A, B, B)` over `A, B ⊆ ZMod p` of cardinalities `s, t` is
  `[f(s, t), g(s, t)]`.
- `Papers.arxiv_2405_04638.huczynskaMullenYucas_bounds`,
  `Papers.arxiv_2405_04638.schurTripleCount_zmodInterval_upper`,
  `Papers.arxiv_2405_04638.schurTripleCount_zmodInterval_lower`,
  `Papers.arxiv_2405_04638.huczynskaMullenYucas_interval_attains`,
  `Papers.arxiv_2405_04638.huczynskaMullenYucas_exists_gap`,
  `Papers.arxiv_2405_04638.huczynskaMullenYucas_theorem`: Theorem 1.3 (`thm:hmy`), proving
  bounds `(i)`, extremal interval attainability `(ii)`, and missing interior Schur triple value
  `p = 5, s = 2, r = 2` `(iii)` under standard Lean axioms.
- `Papers.arxiv_2405_04638.composite_nine_bounds`,
  `Papers.arxiv_2405_04638.composite_nine_counterexample`,
  `Papers.arxiv_2405_04638.composite_nine_spectrum`,
  `Papers.arxiv_2405_04638.composite_nine_interval_not_attains_24`: Section 5 composite `p = 9`
  analysis showing the exact spectrum for `s = 7, t = 6` is `{24} ∪ [25, 30]` and `r = 24` cannot
  be attained with `B = {0, 1, 2, 3, 4, 5}`.
- `Papers.arxiv_2405_04638.joint_nonvacuity_odd_prime_bounds`: joint non-vacuity check on
  `p = 7, s = 4, t = 5`.

## Source correspondence

Corresponds to `HucyznskaJedwabJohnson.tex`:
- Section 1 (`thm:main`, lines 162–184): `mem_addTripleCount_spectrum_iff`,
  `addTripleCount_image_eq_Icc`
- Section 1 (`thm:hmy`, lines 95–146): `huczynskaMullenYucas_bounds`,
  `huczynskaMullenYucas_interval_attains`, `huczynskaMullenYucas_exists_gap`,
  `huczynskaMullenYucas_theorem`
- Section 5 (Open questions, lines 548–549): `composite_nine_bounds`,
  `composite_nine_counterexample`, `composite_nine_spectrum`,
  `composite_nine_interval_not_attains_24`

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2405_04638

open Finset
open scoped Pointwise

section MainTheorem

/-- Pointwise form of **Theorem 1.4 (`thm:main`)**: for an odd prime `p` and `1 ≤ s, t ≤ p - 1`,
an integer `r` equals `r(A, B, B)` for some `A, B ⊆ ZMod p` with `#A = s, #B = t` if and only if
`r ∈ [f(s, t), g(s, t)]`. -/
theorem mem_addTripleCount_spectrum_iff {p s t r : ℕ} [Fact p.Prime] (hp : Odd p)
    (hs1 : 1 ≤ s) (hsp : s ≤ p - 1) (ht1 : 1 ≤ t) (htp : t ≤ p - 1) :
    (∃ A B : Finset (ZMod p), #A = s ∧ #B = t ∧ addTripleCount A B B = r) ↔
      r ∈ Set.Icc (tripleLower p s t) (tripleUpper p s t) := by
  constructor
  · rintro ⟨A, B, rfl, rfl, rfl⟩
    exact tripleLower_le_addTripleCount_le_tripleUpper hp hs1 hsp ht1 htp
  · intro hr
    obtain ⟨A, hA_card, hrA⟩ :=
      exists_finset_addTripleCount_eq_of_mem_Icc hp hs1 hsp ht1 htp hr.1 hr.2
    refine ⟨A, zmodInterval p 0 t, hA_card, ?_, hrA⟩
    exact card_zmodInterval_of_le (by omega)

/-- **Theorem 1.4 (`thm:main`)**: for an odd prime `p` and `1 ≤ s, t ≤ p - 1`, the spectrum of
values taken by `r(A, B, B)` as `A, B` range over subsets of `ZMod p` of cardinalities `s, t` is
the closed integer interval `[f(s, t), g(s, t)]`. -/
theorem addTripleCount_image_eq_Icc {p s t : ℕ} [Fact p.Prime] (hp : Odd p)
    (hs1 : 1 ≤ s) (hsp : s ≤ p - 1) (ht1 : 1 ≤ t) (htp : t ≤ p - 1) :
    {r : ℕ | ∃ A B : Finset (ZMod p), #A = s ∧ #B = t ∧ addTripleCount A B B = r} =
      Set.Icc (tripleLower p s t) (tripleUpper p s t) := by
  ext r
  exact mem_addTripleCount_spectrum_iff hp hs1 hsp ht1 htp

end MainTheorem

section HuczynskaMullenYucas

/-- **Theorem 1.3(i) (`thm:hmy`)**: for an odd prime `p` and `A ⊆ ZMod p` with `1 ≤ #A ≤ p - 1`,
`f_{#A} ≤ r(A) ≤ g_{#A}`. -/
theorem huczynskaMullenYucas_bounds {p : ℕ} [Fact p.Prime] (hp : Odd p) {A : Finset (ZMod p)}
    (hA1 : 1 ≤ #A) (hAp : #A ≤ p - 1) :
    hmyLower p (#A) ≤ schurTripleCount A ∧ schurTripleCount A ≤ hmyUpper p (#A) := by
  have hfg := tripleLower_le_addTripleCount_le_tripleUpper hp hA1 hAp hA1 hAp
  rw [tripleLower_diag hp hA1 hAp, tripleUpper_diag hA1 hAp, ← schurTripleCount_def] at hfg
  exact hfg

private lemma card_vadd_inter_vadd {G : Type*} [AddCommGroup G] [DecidableEq G]
    (a k : G) (B : Finset G) :
    #((a +ᵥ (k +ᵥ B)) ∩ (k +ᵥ B)) = #((a +ᵥ B) ∩ B) := by
  refine Finset.card_nbij' (fun x ↦ x - k) (fun x ↦ x + k) ?_ ?_ ?_ ?_
  · intro x hx
    simp only [Finset.mem_coe, Finset.mem_inter, Finset.mem_vadd_finset, vadd_eq_add] at hx ⊢
    obtain ⟨⟨y, ⟨b, hb, rfl⟩, hxy⟩, ⟨b', hb', hxb'⟩⟩ := hx
    refine ⟨⟨b, hb, ?_⟩, ?_⟩
    · rw [← hxy, add_comm k b, ← add_assoc, add_sub_cancel_right]
    · rw [← hxb', add_sub_cancel_left]; exact hb'
  · intro x hx
    simp only [Finset.mem_coe, Finset.mem_inter, Finset.mem_vadd_finset, vadd_eq_add] at hx ⊢
    obtain ⟨⟨b, hb, hxb⟩, hxB⟩ := hx
    refine ⟨⟨k + b, ⟨b, hb, rfl⟩, ?_⟩, ⟨x, hxB, ?_⟩⟩
    · rw [← hxb, add_comm k b, ← add_assoc]
    · rw [add_comm x k]
  · intro x _; dsimp only; exact sub_add_cancel x k
  · intro x _; dsimp only; exact add_sub_cancel_right x k

private lemma schurTripleCount_zmodInterval_eq_sum (p k s : ℕ) :
    schurTripleCount (zmodInterval p k s) =
      ∑ a ∈ zmodInterval p k s, #((a +ᵥ zmodInterval p 0 s) ∩ zmodInterval p 0 s) := by
  rw [schurTripleCount_def, addTripleCount_eq_sum_card_vadd_inter]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [zmodInterval_eq_vadd p k s]
  exact card_vadd_inter_vadd a (k : ZMod p) (zmodInterval p 0 s)

private lemma two_mul_sum_Icc_sub {m s : ℕ} (hm : m ≤ s) :
    2 * ∑ a ∈ Finset.Icc 1 m, (s - a) = m * (2 * s - m - 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hico : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnot : m + 1 ∉ Finset.Icc 1 m := by
      simp only [Finset.mem_Icc]
      omega
    rw [hico, Finset.sum_insert hnot, Nat.mul_add, ih (by omega)]
    zify [hm, show m ≤ s by omega, show m + 1 ≤ 2 * s by omega,
      show m ≤ 2 * s by omega, show 1 ≤ 2 * s - m by omega,
      show 1 ≤ 2 * s - (m + 1) by omega]
    ring

private lemma zmodInterval_centered_eq_union {p s : ℕ} (hp : Odd p)
    (hs1 : 1 ≤ s) (hsp : s ≤ p - 1) :
    zmodInterval p (p - (s - 1) / 2) s =
      (Finset.Icc 0 ((s - 1) / 2)).image (fun a : ℕ ↦ -(a : ZMod p)) ∪
        (Finset.Icc 1 (s / 2)).image (fun a : ℕ ↦ (a : ZMod p)) := by
  have hp3 : 3 ≤ p := by
    obtain ⟨m, rfl⟩ := hp
    omega
  have : NeZero p := ⟨by omega⟩
  set u := (s - 1) / 2
  set v := s / 2
  have huv : u + v + 1 = s := by omega
  have hu_le : u ≤ (p - 1) / 2 := by omega
  have hv_le : v ≤ (p - 1) / 2 := by omega
  ext x
  simp only [mem_zmodInterval_iff, Finset.mem_union, Finset.mem_image, Finset.mem_Icc,
    zero_le, true_and]
  constructor
  · rintro ⟨i, hi, rfl⟩
    by_cases hiu : i ≤ u
    · left
      refine ⟨u - i, by omega, ?_⟩
      have heq : (p - u + i : ℕ) + (u - i) = p := by omega
      have hz : ((p - u + i : ℕ) : ZMod p) + ((u - i : ℕ) : ZMod p) = 0 := by
        rw [← Nat.cast_add, heq, ZMod.natCast_self]
      exact (eq_neg_of_add_eq_zero_left hz).symm
    · right
      refine ⟨i - u, ⟨by omega, by omega⟩, ?_⟩
      have heq : p - u + i = p + (i - u) := by omega
      rw [heq, Nat.cast_add, ZMod.natCast_self, zero_add]
  · rintro (⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩)
    · refine ⟨u - a, by omega, ?_⟩
      have heq : (p - u + (u - a) : ℕ) + a = p := by omega
      have hz : ((p - u + (u - a) : ℕ) : ZMod p) + (a : ZMod p) = 0 := by
        rw [← Nat.cast_add, heq, ZMod.natCast_self]
      exact eq_neg_of_add_eq_zero_left hz
    · refine ⟨u + a, by omega, ?_⟩
      have heq : p - u + (u + a) = p + a := by omega
      rw [heq, Nat.cast_add, ZMod.natCast_self, zero_add]

private lemma zmodInterval_centered_sum {p s : ℕ} (hp : Odd p) (hs1 : 1 ≤ s) (hsp : s ≤ p - 1)
    (g : ZMod p → ℕ)
    (hg : ∀ a : ℕ, 1 ≤ a → a ≤ (p - 1) / 2 → g (-(a : ZMod p)) = g (a : ZMod p)) :
    ∑ x ∈ zmodInterval p (p - (s - 1) / 2) s, g x =
      g 0 + ∑ a ∈ Finset.Icc 1 ((s - 1) / 2), g (a : ZMod p) +
        ∑ a ∈ Finset.Icc 1 (s / 2), g (a : ZMod p) := by
  have hp3 : 3 ≤ p := by
    obtain ⟨m, rfl⟩ := hp
    omega
  set u := (s - 1) / 2
  set v := s / 2
  have hu_le : u ≤ (p - 1) / 2 := by omega
  have hv_le : v ≤ (p - 1) / 2 := by omega
  rw [zmodInterval_centered_eq_union hp hs1 hsp]
  set S₁ := (Finset.Icc 0 u).image (fun a : ℕ ↦ -(a : ZMod p))
  set S₂ := (Finset.Icc 1 v).image (fun a : ℕ ↦ (a : ZMod p))
  have hdisj : Disjoint S₁ S₂ := by
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    rw [Finset.mem_image] at hx₁ hx₂
    obtain ⟨a, ha, rfl⟩ := hx₁
    obtain ⟨b, hb, hba⟩ := hx₂
    rw [Finset.mem_Icc] at ha hb
    have hzero : ((a + b : ℕ) : ZMod p) = 0 := by
      rw [Nat.cast_add, hba, add_neg_cancel]
    have hval := congrArg ZMod.val hzero
    rw [ZMod.val_zero, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)] at hval
    omega
  rw [Finset.sum_union hdisj]
  have hinj1 : Set.InjOn (fun a : ℕ ↦ -(a : ZMod p)) ↑(Finset.Icc 0 u) := by
    intro a ha b hb hab
    rw [Finset.mem_coe, Finset.mem_Icc] at ha hb
    have heq : (a : ZMod p) = (b : ZMod p) := neg_inj.mp hab
    have hme : a % p = b % p := (ZMod.natCast_eq_natCast_iff a b p).mp heq
    rwa [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hme
  have hinj2 : Set.InjOn (fun a : ℕ ↦ (a : ZMod p)) ↑(Finset.Icc 1 v) := by
    intro a ha b hb hab
    rw [Finset.mem_coe, Finset.mem_Icc] at ha hb
    have hme : a % p = b % p := (ZMod.natCast_eq_natCast_iff a b p).mp hab
    rwa [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hme
  rw [Finset.sum_image hinj1, Finset.sum_image hinj2]
  have hsplit0 : Finset.Icc 0 u = insert 0 (Finset.Icc 1 u) := by
    ext a
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  rw [hsplit0, Finset.sum_insert (by simp), Nat.cast_zero, neg_zero]
  have hsymm : ∑ a ∈ Finset.Icc 1 u, g (-(a : ZMod p)) = ∑ a ∈ Finset.Icc 1 u, g (a : ZMod p) := by
    refine Finset.sum_congr rfl fun a ha ↦ ?_
    rw [Finset.mem_Icc] at ha
    exact hg a ha.1 (ha.2.trans hu_le)
  rw [hsymm, add_assoc]

/-- Attainability half of **Theorem 1.3(ii) (`thm:hmy`)** for the upper bound `g_s`:
for odd `p` and `1 ≤ s ≤ p - 1`, the centered interval `zmodInterval p (p - (s - 1) / 2) s` of
cardinality `s` attains `r(A) = g_s`. -/
theorem schurTripleCount_zmodInterval_upper {p s : ℕ} (hp : Odd p)
    (hs1 : 1 ≤ s) (hsp : s ≤ p - 1) :
    #(zmodInterval p (p - (s - 1) / 2) s) = s ∧
      schurTripleCount (zmodInterval p (p - (s - 1) / 2) s) = hmyUpper p s := by
  refine ⟨card_zmodInterval_of_le (by omega), ?_⟩
  have hp3 : 3 ≤ p := by
    obtain ⟨m, rfl⟩ := hp
    omega
  let B := zmodInterval p 0 s
  let g : ZMod p → ℕ := fun x ↦ #((x +ᵥ B) ∩ B)
  have hsymm : ∀ a : ℕ, 1 ≤ a → a ≤ (p - 1) / 2 → g (-(a : ZMod p)) = g (a : ZMod p) :=
    fun a _ ha ↦ (card_vadd_zmodInterval_inter (a := a) hp hs1 hsp ha).1
  rw [schurTripleCount_zmodInterval_eq_sum]
  change ∑ x ∈ zmodInterval p (p - (s - 1) / 2) s, g x = hmyUpper p s
  rw [zmodInterval_centered_sum hp hs1 hsp g hsymm]
  have hg0 : g 0 = s := by
    have h0 := (card_vadd_zmodInterval_inter (a := 0) hp hs1 hsp (Nat.zero_le _)).2
    rw [Nat.cast_zero] at h0
    change g 0 = _ at h0
    rw [h0]
    split_ifs <;> omega
  set u := (s - 1) / 2
  set v := s / 2
  have hu_le : u ≤ (p - 1) / 2 := by omega
  have hv_le : v ≤ (p - 1) / 2 := by omega
  have huv : u + v + 1 = s := by omega
  by_cases h3s : 3 * s ≤ 2 * p + 1
  · rw [hmyUpper_of_le h3s]
    have hga : ∀ a : ℕ, a ≤ v → g (a : ZMod p) = s - a := fun a ha ↦ by
      have hv_ps : 2 * s ≤ p - 1 ∨ a ≤ p - s := by omega
      have hval := (card_vadd_zmodInterval_inter (a := a) hp hs1 hsp (ha.trans hv_le)).2
      change g (a : ZMod p) = _ at hval
      rw [hval]
      rcases hv_ps with h2s | hps
      · simp [h2s]
      · by_cases h2s : 2 * s ≤ p - 1
        · simp [h2s]
        · simp [h2s, max_eq_left (by omega : 2 * s - p ≤ s - a)]
    have hsum_u : ∑ a ∈ Finset.Icc 1 u, g (a : ZMod p) = ∑ a ∈ Finset.Icc 1 u, (s - a) :=
      Finset.sum_congr rfl fun a ha ↦ hga a (by rw [Finset.mem_Icc] at ha; omega)
    have hsum_v : ∑ a ∈ Finset.Icc 1 v, g (a : ZMod p) = ∑ a ∈ Finset.Icc 1 v, (s - a) :=
      Finset.sum_congr rfl fun a ha ↦ hga a (by rw [Finset.mem_Icc] at ha; exact ha.2)
    rw [hg0, hsum_u, hsum_v]
    have h2u := two_mul_sum_Icc_sub (show u ≤ s by omega)
    have h2v := two_mul_sum_Icc_sub (show v ≤ s by omega)
    rcases Nat.mod_two_eq_zero_or_one s with hs_mod | hs_mod
    · set m := s / 2
      have hs_eq : s = 2 * m := by omega
      have hu_eq : u = m - 1 := by omega
      have hv_eq : v = m := by omega
      have hm1 : 1 ≤ m := by omega
      have h2sum : 2 * (s + ∑ a ∈ Finset.Icc 1 u, (s - a) + ∑ a ∈ Finset.Icc 1 v, (s - a)) =
          6 * m ^ 2 := by
        rw [Nat.mul_add, Nat.mul_add, h2u, h2v, hs_eq, hu_eq, hv_eq,
          show 2 * (2 * m) - (m - 1) - 1 = 3 * m by omega,
          show 2 * (2 * m) - m - 1 = 3 * m - 1 by omega]
        zify [hm1, show 1 ≤ 3 * m by omega]
        ring
      have hdiv : (3 * s ^ 2 + 3) / 4 = 3 * m ^ 2 := by
        rw [hs_eq, show 3 * (2 * m) ^ 2 + 3 = 4 * (3 * m ^ 2) + 3 by ring]
        omega
      omega
    · set m := s / 2
      have hs_eq : s = 2 * m + 1 := by omega
      have hu_eq : u = m := by omega
      have hv_eq : v = m := by omega
      have h2sum : 2 * (s + ∑ a ∈ Finset.Icc 1 u, (s - a) + ∑ a ∈ Finset.Icc 1 v, (s - a)) =
          6 * m ^ 2 + 6 * m + 2 := by
        rw [Nat.mul_add, Nat.mul_add, h2u, h2v, hs_eq, hu_eq, hv_eq]
        zify [show m ≤ 2 * (2 * m + 1) by omega,
          show 1 ≤ 2 * (2 * m + 1) - m by omega]
        ring
      have hdiv : (3 * s ^ 2 + 3) / 4 = 3 * m ^ 2 + 3 * m + 1 := by
        rw [hs_eq, show 3 * (2 * m + 1) ^ 2 + 3 = 4 * (3 * m ^ 2 + 3 * m + 1) + 2 by ring]
        omega
      omega
  · have h3s_ge : 2 * p + 2 ≤ 3 * s := by omega
    rw [hmyUpper_of_gt h3s_ge]
    set m₀ := p - s
    have hm₀_u : m₀ ≤ u := by omega
    have hm₀_v : m₀ ≤ v := by omega
    have h2s_gt : ¬ (2 * s ≤ p - 1) := by omega
    have hga_lo : ∀ a : ℕ, a ≤ m₀ → g (a : ZMod p) = s - a := fun a ha ↦ by
      have hval := (card_vadd_zmodInterval_inter (a := a) hp hs1 hsp
        (ha.trans (hm₀_v.trans hv_le))).2
      change g (a : ZMod p) = _ at hval
      rw [hval]
      simp [h2s_gt, max_eq_left (by omega : 2 * s - p ≤ s - a)]
    have hga_hi : ∀ a : ℕ, m₀ + 1 ≤ a → a ≤ v → g (a : ZMod p) = 2 * s - p := fun a ha1 ha2 ↦ by
      have hval := (card_vadd_zmodInterval_inter (a := a) hp hs1 hsp (ha2.trans hv_le)).2
      change g (a : ZMod p) = _ at hval
      rw [hval]
      simp [h2s_gt, max_eq_right (by omega : s - a ≤ 2 * s - p)]
    have hsplit_u : Finset.Icc 1 u = Finset.Icc 1 m₀ ∪ Finset.Icc (m₀ + 1) u := by
      ext a
      simp only [Finset.mem_Icc, Finset.mem_union]
      omega
    have hdisj_u : Disjoint (Finset.Icc 1 m₀) (Finset.Icc (m₀ + 1) u) := by
      rw [Finset.disjoint_left]
      intro a h₁ h₂
      rw [Finset.mem_Icc] at h₁ h₂
      omega
    have hsplit_v : Finset.Icc 1 v = Finset.Icc 1 m₀ ∪ Finset.Icc (m₀ + 1) v := by
      ext a
      simp only [Finset.mem_Icc, Finset.mem_union]
      omega
    have hdisj_v : Disjoint (Finset.Icc 1 m₀) (Finset.Icc (m₀ + 1) v) := by
      rw [Finset.disjoint_left]
      intro a h₁ h₂
      rw [Finset.mem_Icc] at h₁ h₂
      omega
    have hsum_m₀ : ∑ a ∈ Finset.Icc 1 m₀, g (a : ZMod p) = ∑ a ∈ Finset.Icc 1 m₀, (s - a) :=
      Finset.sum_congr rfl fun a ha ↦ hga_lo a (Finset.mem_Icc.mp ha).2
    have hsum_hi_u : ∑ a ∈ Finset.Icc (m₀ + 1) u, g (a : ZMod p) = (u - m₀) * (2 * s - p) := by
      have hconst : ∀ a ∈ Finset.Icc (m₀ + 1) u, g (a : ZMod p) = 2 * s - p := fun a ha ↦ by
        rw [Finset.mem_Icc] at ha
        exact hga_hi a ha.1 (ha.2.trans (by omega))
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, Nat.card_Icc, smul_eq_mul]
      have hcnt : u + 1 - (m₀ + 1) = u - m₀ := by omega
      rw [hcnt]
    have hsum_hi_v : ∑ a ∈ Finset.Icc (m₀ + 1) v, g (a : ZMod p) = (v - m₀) * (2 * s - p) := by
      have hconst : ∀ a ∈ Finset.Icc (m₀ + 1) v, g (a : ZMod p) = 2 * s - p := fun a ha ↦ by
        rw [Finset.mem_Icc] at ha
        exact hga_hi a ha.1 ha.2
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, Nat.card_Icc, smul_eq_mul]
      have hcnt : v + 1 - (m₀ + 1) = v - m₀ := by omega
      rw [hcnt]
    rw [hg0, hsplit_u, Finset.sum_union hdisj_u, hsplit_v, Finset.sum_union hdisj_v,
      hsum_m₀, hsum_hi_u, hsum_hi_v]
    have h2m₀ := two_mul_sum_Icc_sub (show m₀ ≤ s by omega)
    have hid : s + 2 * ∑ a ∈ Finset.Icc 1 m₀, (s - a) +
        ((u - m₀) * (2 * s - p) + (v - m₀) * (2 * s - p)) =
        s * (2 * s - p) + (p - s) ^ 2 := by
      rw [h2m₀]
      zify [show m₀ ≤ s by omega, show m₀ ≤ u by omega, show m₀ ≤ v by omega,
        show p ≤ 2 * s by omega, show s ≤ p by omega, show m₀ + 1 ≤ 2 * s by omega,
        show m₀ ≤ 2 * s by omega, show 1 ≤ 2 * s - m₀ by omega]
      have hm₀_z : (m₀ : ℤ) = p - s := by omega
      have h2m_z : (u : ℤ) - (p - s) + ((v : ℤ) - (p - s)) = s - 1 - 2 * (p - s) := by omega
      have huv_eq : ((u : ℤ) - (p - s)) * (2 * s - p) + ((v : ℤ) - (p - s)) * (2 * s - p) =
          ((s : ℤ) - 1 - 2 * (p - s)) * (2 * s - p) := by
        rw [← add_mul, h2m_z]
      rw [hm₀_z, huv_eq]
      ring
    have hm₀_sq : m₀ ^ 2 = (p - s) ^ 2 := rfl
    rw [hm₀_sq]
    omega

private lemma zmodInterval_compl {p k s : ℕ} [NeZero p] (hs : s ≤ p) :
    (zmodInterval p k s)ᶜ = zmodInterval p (k + s) (p - s) := by
  have hcard : #(zmodInterval p k s)ᶜ = #(zmodInterval p (k + s) (p - s)) := by
    rw [Finset.card_compl, ZMod.card, card_zmodInterval_of_le hs,
      card_zmodInterval_of_le (by omega)]
  refine (Finset.eq_of_subset_of_card_le ?_ (le_of_eq hcard)).symm
  intro x hx
  rw [Finset.mem_compl]
  intro hx'
  rw [mem_zmodInterval_iff] at hx hx'
  obtain ⟨j, hj, rfl⟩ := hx
  obtain ⟨i, hi, hij⟩ := hx'
  have hme : k + i ≡ k + (s + j) [MOD p] := by
    rw [← add_assoc]
    exact (ZMod.natCast_eq_natCast_iff _ _ p).mp hij
  have hme' : i ≡ s + j [MOD p] := hme.add_left_cancel' k
  change i % p = (s + j) % p at hme'
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hme'
  omega

private lemma addTripleCount_neg_image {G : Type*} [AddCommGroup G] [DecidableEq G]
    (A B C : Finset G) :
    addTripleCount (A.image (-·)) (B.image (-·)) (C.image (-·)) = addTripleCount A B C := by
  rw [addTripleCount_def, addTripleCount_def]
  refine Finset.card_nbij' (fun t ↦ (-t.1, -t.2.1, -t.2.2))
    (fun t ↦ (-t.1, -t.2.1, -t.2.2)) ?_ ?_ ?_ ?_
  · intro t ht
    simp only [Finset.mem_coe, mem_addTriples_iff, Finset.mem_image] at ht ⊢
    obtain ⟨⟨a, ha, ha_eq⟩, ⟨b, hb, hb_eq⟩, ⟨c, hc, hc_eq⟩, heq⟩ := ht
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [← ha_eq, neg_neg]; exact ha
    · rw [← hb_eq, neg_neg]; exact hb
    · rw [← hc_eq, neg_neg]; exact hc
    · rw [← neg_add, heq]
  · intro t ht
    simp only [Finset.mem_coe, mem_addTriples_iff, Finset.mem_image] at ht ⊢
    obtain ⟨ht1, ht2, ht3, heq⟩ := ht
    refine ⟨⟨t.1, ht1, rfl⟩, ⟨t.2.1, ht2, rfl⟩, ⟨t.2.2, ht3, rfl⟩, ?_⟩
    rw [← neg_add, heq]
  · intro t _; ext <;> simp
  · intro t _; ext <;> simp

/-- Attainability half of **Theorem 1.3(ii) (`thm:hmy`)** for the lower bound `f_s`:
for odd `p` and `1 ≤ s ≤ p - 1`, the centered-complement interval
`zmodInterval p ((p - s + 1) / 2) s` of cardinality `s` attains `r(A) = f_s`. -/
theorem schurTripleCount_zmodInterval_lower {p s : ℕ} (hp : Odd p)
    (hs1 : 1 ≤ s) (hsp : s ≤ p - 1) :
    #(zmodInterval p ((p - s + 1) / 2) s) = s ∧
      schurTripleCount (zmodInterval p ((p - s + 1) / 2) s) = hmyLower p s := by
  have hp3 : 3 ≤ p := by
    obtain ⟨m, rfl⟩ := hp
    omega
  have : NeZero p := ⟨by omega⟩
  refine ⟨card_zmodInterval_of_le (by omega), ?_⟩
  let I := zmodInterval p ((p - s + 1) / 2) s
  set s' := p - s
  have hs'1 : 1 ≤ s' := by omega
  have hs'p : s' ≤ p - 1 := by omega
  have hI_card : #I = s := card_zmodInterval_of_le (by omega)
  have hIc_card : #Iᶜ = s' := by
    rw [Finset.card_compl, ZMod.card, hI_card]
  have hupper := (schurTripleCount_zmodInterval_upper hp hs'1 hs'p).2
  have hIc_eq : schurTripleCount Iᶜ = hmyUpper p s' := by
    rw [zmodInterval_compl (by omega)]
    rcases Nat.mod_two_eq_zero_or_one s' with hs'_mod | hs'_mod
    · have himg : (zmodInterval p (p - (s' - 1) / 2) s').image (-·) =
          zmodInterval p ((p - s + 1) / 2 + s) s' := by
        set m := s' / 2
        have hs'_eq : s' = 2 * m := by omega
        have hk1 : p - (s' - 1) / 2 = p - (m - 1) := by omega
        have hk2 : (p - s + 1) / 2 + s = p - m := by omega
        rw [hk1, hk2]
        ext x
        simp only [Finset.mem_image, mem_zmodInterval_iff]
        constructor
        · rintro ⟨y, ⟨i, hi, rfl⟩, rfl⟩
          refine ⟨2 * m - 1 - i, by omega, ?_⟩
          have hsum : (p - m + (2 * m - 1 - i) : ℕ) + (p - (m - 1) + i) = 2 * p := by omega
          have hz : ((p - m + (2 * m - 1 - i) : ℕ) : ZMod p) +
              ((p - (m - 1) + i : ℕ) : ZMod p) = 0 := by
            rw [← Nat.cast_add, hsum, show (2 * p : ℕ) = 2 * p from rfl, Nat.cast_mul,
              ZMod.natCast_self, mul_zero]
          exact eq_neg_of_add_eq_zero_left hz
        · rintro ⟨j, hj, rfl⟩
          refine ⟨((p - (m - 1) + (2 * m - 1 - j) : ℕ) : ZMod p),
            ⟨2 * m - 1 - j, by omega, rfl⟩, ?_⟩
          have hsum : (p - (m - 1) + (2 * m - 1 - j) : ℕ) + (p - m + j) = 2 * p := by omega
          have hz : ((p - (m - 1) + (2 * m - 1 - j) : ℕ) : ZMod p) +
              ((p - m + j : ℕ) : ZMod p) = 0 := by
            rw [← Nat.cast_add, hsum, Nat.cast_mul, ZMod.natCast_self, mul_zero]
          exact (eq_neg_of_add_eq_zero_right hz).symm
      rw [← himg, schurTripleCount_def, addTripleCount_neg_image, ← schurTripleCount_def]
      exact hupper
    · have hk : (p - s + 1) / 2 + s = p - (s' - 1) / 2 := by omega
      rw [show p - s = s' from rfl, hk]
      exact hupper
  have hrel := addTripleCount_add_compl_add_eq I I
  rw [Finset.card_compl, ZMod.card, hI_card, ← schurTripleCount_def, ← schurTripleCount_def,
    hIc_eq] at hrel
  have hdual := tripleLower_compl_add_tripleUpper_eq hp hs'1 hs'p hs'1 hs'p
  rw [show p - s' = s from by omega, tripleLower_diag hp hs1 hsp,
    tripleUpper_diag hs'1 hs'p] at hdual
  rw [show p - s = s' from rfl] at hrel
  rw [sq] at hrel hdual
  rw [mul_comm s' s] at hdual
  linarith

/-- **Theorem 1.3(ii) (`thm:hmy`)** (generalized to any odd integer `p`): for odd `p` and
`1 ≤ s ≤ p - 1`, each of `f_s` and `g_s` is attained as `r(A)` for a modular interval
`A = zmodInterval p k s` of cardinality `s`. -/
theorem huczynskaMullenYucas_interval_attains {p s : ℕ} (hp : Odd p)
    (hs1 : 1 ≤ s) (hsp : s ≤ p - 1) :
    (∃ k : ℕ, #(zmodInterval p k s) = s ∧ schurTripleCount (zmodInterval p k s) = hmyLower p s) ∧
      (∃ k : ℕ, #(zmodInterval p k s) = s ∧ schurTripleCount (zmodInterval p k s) = hmyUpper p s) :=
  ⟨⟨(p - s + 1) / 2, schurTripleCount_zmodInterval_lower hp hs1 hsp⟩,
    ⟨p - (s - 1) / 2, schurTripleCount_zmodInterval_upper hp hs1 hsp⟩⟩

/-- **Theorem 1.3(iii) (`thm:hmy`)**: for `p = 5` and `s = 2`, the interior value `r = 2` satisfies
`f_2 < 2 < g_2` yet is unattainable as `r(A)` for every subset `A ⊆ ZMod 5` of cardinality `2`. -/
theorem huczynskaMullenYucas_exists_gap :
    ∃ p s r : ℕ, p.Prime ∧ Odd p ∧ 1 ≤ s ∧ s ≤ p - 1 ∧
      hmyLower p s < r ∧ r < hmyUpper p s ∧
      ∀ A : Finset (ZMod p), #A = s → schurTripleCount A ≠ r := by
  refine ⟨5, 2, 2, by decide, ⟨2, rfl⟩, by omega, by omega, ?_, ?_, ?_⟩
  · rw [hmyLower_of_le (by omega)]
    omega
  · rw [hmyUpper_of_le (by omega)]
    norm_num
  · intro A hA
    obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp hA
    rw [schurTripleCount_def, addTripleCount_eq_sum_card_vadd_inter, Finset.sum_pair hxy]
    have hcases : ∀ n : ℕ, n < 5 → n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 := by
      intro n hn
      omega
    rw [← ZMod.natCast_zmod_val x, ← ZMod.natCast_zmod_val y] at hxy ⊢
    rcases hcases x.val (ZMod.val_lt x) with hx | hx | hx | hx | hx <;>
      rcases hcases y.val (ZMod.val_lt y) with hy | hy | hy | hy | hy <;>
      rw [hx, hy] at hxy ⊢ <;>
      first | exact absurd rfl hxy | decide

/-- Combined statement of **Theorem 1.3 (`thm:hmy`)** summarizing `(i)`, `(ii)`, and `(iii)`. -/
theorem huczynskaMullenYucas_theorem :
    (∀ (p : ℕ) [Fact p.Prime] (_ : Odd p) (A : Finset (ZMod p)),
        1 ≤ #A → #A ≤ p - 1 →
        hmyLower p (#A) ≤ schurTripleCount A ∧ schurTripleCount A ≤ hmyUpper p (#A)) ∧
      (∀ (p : ℕ) [Fact p.Prime] (_ : Odd p) (s : ℕ), 1 ≤ s → s ≤ p - 1 →
        (∃ k : ℕ, #(zmodInterval p k s) = s ∧
            schurTripleCount (zmodInterval p k s) = hmyLower p s) ∧
          (∃ k : ℕ, #(zmodInterval p k s) = s ∧
            schurTripleCount (zmodInterval p k s) = hmyUpper p s)) ∧
      (∃ p s r : ℕ, p.Prime ∧ Odd p ∧ 1 ≤ s ∧ s ≤ p - 1 ∧
        hmyLower p s < r ∧ r < hmyUpper p s ∧
        ∀ A : Finset (ZMod p), #A = s → schurTripleCount A ≠ r) :=
  ⟨fun _ _ hp _ hA1 hAp ↦ huczynskaMullenYucas_bounds hp hA1 hAp,
    fun _ _ hp _ hs1 hsp ↦ huczynskaMullenYucas_interval_attains hp hs1 hsp,
    huczynskaMullenYucas_exists_gap⟩

end HuczynskaMullenYucas

section CompositeExampleAndNonVacuity

private lemma addTripleCount_le_card_mul {G : Type*} [Add G] [DecidableEq G] (A B C : Finset G) :
    addTripleCount A B C ≤ #A * #B := by
  rw [addTripleCount_eq_card_filter]
  calc #((A ×ˢ B).filter fun ab ↦ ab.1 + ab.2 ∈ C)
      ≤ #(A ×ˢ B) := Finset.card_filter_le _ _
    _ = #A * #B := Finset.card_product A B

/-- Section 5 (`p = 9, s = 7, t = 6`): the formulas `(eqn:f)` and `(eqn:g)` give
`f(7, 6) = 25` and `g(7, 6) = 30`. -/
theorem composite_nine_bounds :
    tripleLower 9 7 6 = 25 ∧ tripleUpper 9 7 6 = 30 := by
  refine ⟨?_, ?_⟩
  · rw [tripleLower_of_mid (by omega) (by omega)]; norm_num
  · rw [tripleUpper_of_ge (by omega) (by omega) (by omega)]; norm_num

/-- Section 5 composite counterexample (`p = 9`): `A = {0, 1, 2, 4, 5, 7, 8}` (`#A = 7`) and
`B = {0, 1, 3, 4, 6, 7}` (`#B = 6`) satisfy `r(A, B, B) = 24 < f(7, 6) = 25`. -/
theorem composite_nine_counterexample :
    let A : Finset (ZMod 9) := {0, 1, 2, 4, 5, 7, 8}
    let B : Finset (ZMod 9) := {0, 1, 3, 4, 6, 7}
    #A = 7 ∧ #B = 6 ∧ addTripleCount A B B = 24 ∧ addTripleCount A B B < tripleLower 9 7 6 := by
  dsimp only
  rw [addTripleCount_eq_sum_card_vadd_inter, composite_nine_bounds.1]
  decide

/-- Section 5 (`p = 9, s = 7, t = 6`): the exact set of attainable values of `r(A, B, B)` over
`A, B ⊆ ZMod 9` with `#A = 7, #B = 6` is `{24} ∪ [25, 30]`. -/
theorem composite_nine_spectrum :
    {r : ℕ | ∃ A B : Finset (ZMod 9), #A = 7 ∧ #B = 6 ∧ addTripleCount A B B = r} =
      insert 24 (Set.Icc 25 30) := by
  ext r
  simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_Icc]
  constructor
  · rintro ⟨A, B, hA, hB, rfl⟩
    have hrel := addTripleCount_add_compl_add_eq A B
    have hAc : #Aᶜ = 2 := by rw [Finset.card_compl, ZMod.card, hA]
    have hBc : #Bᶜ = 3 := by rw [Finset.card_compl, ZMod.card, hB]
    have hupper := addTripleCount_le_card_mul Aᶜ Bᶜ Bᶜ
    rw [hA, hB, hBc] at hrel
    rw [hAc, hBc] at hupper
    omega
  · rintro (rfl | ⟨hr1, hr2⟩)
    · have hce := composite_nine_counterexample
      refine ⟨{0, 1, 2, 4, 5, 7, 8}, {0, 1, 3, 4, 6, 7}, hce.1, hce.2.1, hce.2.2.1⟩
    · have hbd := composite_nine_bounds
      have h9 : Odd 9 := ⟨4, rfl⟩
      obtain ⟨A, hA, hr⟩ := exists_finset_addTripleCount_eq_of_mem_Icc h9
        (by omega) (by omega) (by omega) (by omega) (by omega : tripleLower 9 7 6 ≤ r)
        (by omega : r ≤ tripleUpper 9 7 6)
      exact ⟨A, zmodInterval 9 0 6, hA, card_zmodInterval_of_le (by omega), hr⟩

/-- Section 5 (`p = 9, s = 7, t = 6`): by Lemma 4.2 (`lem:multiset`), the value `r = 24` cannot
be attained when `B = {0, 1, 2, 3, 4, 5}`. -/
theorem composite_nine_interval_not_attains_24 :
    ¬ ∃ A : Finset (ZMod 9),
      #A = 7 ∧ addTripleCount A (zmodInterval 9 0 6) (zmodInterval 9 0 6) = 24 := by
  have h9 : Odd 9 := ⟨4, rfl⟩
  rw [addTripleCount_zmodInterval_iff_submultiset h9 (by omega) (by omega)]
  rintro ⟨N, hN_le, hN_card, hN_sum⟩
  have hmin := sum_smallestSubmultiset_le hN_le
  rw [hN_card, hN_sum, smallestSubmultiset_urnMultiset_sum h9
    (by omega) (by omega) (by omega) (by omega)] at hmin
  have h25 : tripleLower 9 7 6 = 25 := composite_nine_bounds.1
  omega

/-- Joint non-vacuity witness verifying that all hypotheses of Theorem 1.4 (`thm:main`) and
Theorem 3.1 (`thm:fg`) hold simultaneously on a concrete non-degenerate prime instance
(`p = 7, s = 4, t = 5`). -/
theorem joint_nonvacuity_odd_prime_bounds :
    Nat.Prime 7 ∧ Odd 7 ∧ 1 ≤ 4 ∧ 4 ≤ 7 - 1 ∧ 1 ≤ 5 ∧ 5 ≤ 7 - 1 ∧
      let A : Finset (ZMod 7) := {0, 1, 2, 4}
      let B : Finset (ZMod 7) := {0, 1, 2, 3, 4}
      #A = 4 ∧ #B = 5 ∧
        tripleLower 7 4 5 ≤ addTripleCount A B B ∧
        addTripleCount A B B ≤ tripleUpper 7 4 5 ∧
        tripleLower 7 4 5 < addTripleCount A B B ∧
        addTripleCount A B B < tripleUpper 7 4 5 := by
  dsimp only
  have h7 : Odd 7 := ⟨3, rfl⟩
  rw [tripleLower_of_ge h7 (by omega) (by omega),
    tripleUpper_of_ge (by omega) (by omega) (by omega),
    addTripleCount_eq_sum_card_vadd_inter]
  decide

end CompositeExampleAndNonVacuity

end Papers.arxiv_2405_04638
