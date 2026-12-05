module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aaron Autry, Slade Gunter, Christopher
   Housholder, and Steven Senger, "Bounds on distinct and repeated dot product trees",
   arXiv:2409.09683 (2024), https://arxiv.org/abs/2409.09683. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2409_09683.Defs

import Papers.arxiv_2409_09683.MultigraphCrossing
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Sort

/-!
# Distinct Dot Products and Pinned Dot Product Bounds in the Plane

Formalizes Corollary 2.2 and Theorem 2.3 of
`arXiv:2409.09683` (`dpTree3arxiv.tex`) in `EuclideanSpace ℝ (Fin 2)`:

- **Corollary 2.2**:
  - `card_pairs_inner_eq_le`: for any finite planar point set `E` and `α ≠ 0`, at most
    `9 * |E|^(4/3)` pairs `(p, q) ∈ E × E` satisfy `⟪p, q⟫_ℝ = α`.
  - `exists_card_dotProductSet_ge` and `exists_nat_card_dotProductSet_pow_three_ge`: every
    finite planar set `E` of size `|E| ≥ 2` determines at least `(1 / 18) * |E|^(2/3)` distinct
    dot products (`|E|^2 ≤ 5832 * |dotProductSet E|^3`).
- **Theorem 2.3**:
  - `exists_good_pin_two_sets` and `exists_subset_card_pinnedDotProducts_ge_two_sets`: for
    equal-size finite sets `E, F ⊆ ℝ²` where every line through the origin contains at most
    `C_rad * |E|^(2/3)` points of `E`, there is a subset `E' ⊆ E` with `|E| ≤ 2 * |E'|` such
    that every `x ∈ E'` satisfies `|pinnedDotProducts x F| ≥ c * |E|^(2/3)`.
  - `exists_subset_card_pinnedDotProducts_ge` and `exists_good_pin`: when `E = F`, the
    radial-line hypothesis is unnecessary and there is a subset `E' ⊆ E` with
    `|E| ≤ 2 * |E'|` such that every `x ∈ E'` satisfies
    `|pinnedDotProducts x E| ≥ c * |E|^(2/3)`.

## Source correspondence

Corresponds to `dpTree3arxiv.tex` (`arXiv:2409.09683`):
- Corollary 2.2 (`\label{ezdp}`, lines 119–126): `card_pairs_inner_eq_le`,
  `exists_card_dotProductSet_ge`, `exists_nat_card_dotProductSet_pow_three_ge`.
- Theorem 2.3 (`\label{pinned}`, lines 135–174): `exists_good_pin_two_sets`,
  `exists_subset_card_pinnedDotProducts_ge_two_sets`, `exists_subset_card_pinnedDotProducts_ge`,
  `exists_good_pin`.

## Formalization Notes

None.
-/

@[expose] public section
namespace Papers.arxiv_2409_09683

open AffineSubspace Complex Function Set SimpleGraph
open scoped InnerProductSpace unitInterval

private abbrev E2 := EuclideanSpace ℝ (Fin 2)

/-! ### 1. Szemerédi–Trotter Fiber Bound and Distinct Dot Products (Corollary 2.2) -/
section DistinctDotProducts

private lemma rpow_two_thirds_le_self {n : ℕ} (hn : 1 ≤ n) :
    (n : ℝ) ^ ((2 : ℝ) / 3) ≤ (n : ℝ) :=
  (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) (by norm_num)).trans_eq (Real.rpow_one _)

private lemma self_le_rpow_four_thirds {n : ℕ} (hn : 1 ≤ n) :
    (n : ℝ) ≤ (n : ℝ) ^ ((4 : ℝ) / 3) :=
  (Real.rpow_one _).symm.trans_le
    (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) (by norm_num))

private lemma card_filter_inner_zero_le_dotProductSet (E : Finset E2) {p : E2} (hp : p ≠ 0) :
    (by classical exact (E.filter fun q ↦ ⟪p, q⟫_ℝ = 0).card) ≤ (dotProductSet E).card := by
  classical
  by_cases h2 : 2 ≤ (E.filter fun q ↦ ⟪p, q⟫_ℝ = 0).card
  · obtain ⟨q, hq_mem, hq_ne⟩ : ∃ q ∈ E.filter (fun q ↦ ⟪p, q⟫_ℝ = 0), q ≠ 0 := by
      by_contra hq0; push Not at hq0
      have h1 : (E.filter fun q ↦ ⟪p, q⟫_ℝ = 0).card ≤ 1 :=
        (Finset.card_le_card fun q hq ↦ Finset.mem_singleton.mpr (hq0 q hq)).trans (by simp)
      omega
    obtain ⟨hqE, hql⟩ := Finset.mem_filter.mp hq_mem
    have hfeq : (E.filter fun x ↦ ⟪p, x⟫_ℝ = 0) = E.filter (· ∈ innerEqLine p 0) := by
      ext x; simp [mem_innerEqLine_iff]
    rw [hfeq]
    exact (card_filter_mem_line_le_card_pinnedDotProducts E
      ⟨by simp, finrank_direction_innerEqLine hp 0⟩ hql hq_ne).trans
      (Finset.card_le_card (pinnedDotProducts_subset_dotProductSet hqE))
  · by_cases h0 : (E.filter fun q ↦ ⟪p, q⟫_ℝ = 0).card = 0
    · rw [h0]; exact Nat.zero_le _
    · obtain ⟨q, hq_mem⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero h0)
      have hdp1 : 1 ≤ (dotProductSet E).card := Finset.card_pos.mpr ⟨⟪q, q⟫_ℝ,
        (mem_dotProductSet_iff E _).mpr
          ⟨q, (Finset.mem_filter.mp hq_mem).1, q, (Finset.mem_filter.mp hq_mem).1, rfl⟩⟩
      omega

/-- **Fixed-dot-product pair upper bound** (Corollary 2.2, `dpTree3arxiv.tex` lines 124–125):
for any finite point set `E ⊆ ℝ²` and nonzero `α ≠ 0`, the number of ordered pairs `(p, q) ∈ E × E`
with `⟪p, q⟫_ℝ = α` is at most `9 * |E|^(4/3)`. -/
theorem card_pairs_inner_eq_le (E : Finset (EuclideanSpace ℝ (Fin 2))) {α : ℝ} (hα : α ≠ 0) :
    (((E ×ˢ E).filter fun pq ↦ ⟪pq.1, pq.2⟫_ℝ = α).card : ℝ) ≤
      9 * (E.card : ℝ) ^ ((4 : ℝ) / 3) := by
  classical
  by_cases hE0 : E.card = 0
  · obtain rfl := Finset.card_eq_zero.mp hE0; simp
  · have hEpos : 1 ≤ E.card := Nat.pos_of_ne_zero hE0
    have hbij : ((E ×ˢ E).filter fun pq ↦ ⟪pq.1, pq.2⟫_ℝ = α).card =
        ((E ×ˢ E.erase 0).filter fun pa ↦ ⟪pa.2, pa.1⟫_ℝ = α).card := by
      refine Finset.card_bij (fun pq _ ↦ (pq.2, pq.1)) ?_ ?_ ?_
      · intro ⟨p, q⟩ hpq
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_erase] at hpq ⊢
        have hp0 : p ≠ 0 := fun h ↦ hα (by rw [h, inner_zero_left] at hpq; exact hpq.2.symm)
        exact ⟨⟨hpq.1.2, hp0, hpq.1.1⟩, hpq.2⟩
      · intro ⟨p₁, q₁⟩ _ ⟨p₂, q₂⟩ _ h
        exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
      · intro ⟨q, p⟩ hqp
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_erase] at hqp
        exact ⟨(p, q), Finset.mem_filter.mpr
          ⟨Finset.mem_product.mpr ⟨hqp.1.2.2, hqp.1.1⟩, hqp.2⟩, rfl⟩
    have hst := AffineSubspace.card_inner_eq_const_le_szemerediTrotter E (E.erase 0) hα
      (fun a ha ↦ (Finset.mem_erase.mp ha).1)
    have herase_le : ((E.erase 0).card : ℝ) ≤ (E.card : ℝ) := by
      exact_mod_cast Finset.card_erase_le
    have herase_pow : ((E.erase 0).card : ℝ) ^ ((2 : ℝ) / 3) ≤ (E.card : ℝ) ^ ((2 : ℝ) / 3) :=
      Real.rpow_le_rpow (Nat.cast_nonneg _) herase_le (by norm_num)
    have hmul_pow : (E.card : ℝ) ^ ((2 : ℝ) / 3) * (E.card : ℝ) ^ ((2 : ℝ) / 3) =
        (E.card : ℝ) ^ ((4 : ℝ) / 3) := by
      rw [← Real.rpow_add (Nat.cast_pos.mpr hEpos)]; norm_num
    have hself_le := self_le_rpow_four_thirds hEpos
    have hprod : 4 * (E.card : ℝ) ^ ((2 : ℝ) / 3) * ((E.erase 0).card : ℝ) ^ ((2 : ℝ) / 3) ≤
        4 * (E.card : ℝ) ^ ((4 : ℝ) / 3) := by
      rw [← hmul_pow, ← mul_assoc]; gcongr
    rw [hbij]; linarith

/-- **Corollary 2.2** (`\label{ezdp}`, `dpTree3arxiv.tex` lines 119–126): any finite set
`E ⊆ ℝ²` with `|E| ≥ 2` determines at least `(1 / 18) * |E|^(2/3)` distinct dot products. -/
theorem exists_card_dotProductSet_ge :
    ∃ c : ℝ, 0 < c ∧ ∀ (E : Finset (EuclideanSpace ℝ (Fin 2))),
      2 ≤ E.card → c * (E.card : ℝ) ^ ((2 : ℝ) / 3) ≤ ((dotProductSet E).card : ℝ) := by
  refine ⟨1 / 18, by norm_num, fun E hE ↦ ?_⟩
  classical
  set n : ℕ := E.card
  have hn1 : 1 ≤ n := by omega
  have hdp_pos : 1 ≤ (dotProductSet E).card := by
    obtain ⟨x, hx⟩ := Finset.card_pos.mp hn1
    exact Finset.card_pos.mpr ⟨⟪x, x⟫_ℝ, (mem_dotProductSet_iff E _).mpr ⟨x, hx, x, hx, rfl⟩⟩
  by_cases hsmall : n ≤ 76
  · have hpow_le : (n : ℝ) ^ ((2 : ℝ) / 3) ≤ 18 := by
      have h1 : ((n : ℝ) ^ ((2 : ℝ) / 3)) ^ (3 : ℕ) ≤ (18 : ℝ) ^ (3 : ℕ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _)]; norm_num
        have hn_sq : (n : ℝ) ^ (2 : ℕ) ≤ 76 ^ (2 : ℕ) := by gcongr; exact_mod_cast hsmall
        nlinarith
      by_contra hgt; push Not at hgt
      linarith [pow_lt_pow_left₀ hgt (by norm_num) (by decide : 3 ≠ 0)]
    have hdp1 : (1 : ℝ) ≤ ((dotProductSet E).card : ℝ) := by exact_mod_cast hdp_pos
    linarith
  · push Not at hsmall
    let Z : Finset (E2 × E2) := (E ×ˢ E).filter fun pq ↦ ⟪pq.1, pq.2⟫_ℝ = 0
    let NZ : Finset (E2 × E2) := (E ×ˢ E).filter fun pq ↦ ¬ (⟪pq.1, pq.2⟫_ℝ = 0)
    have hpart : Z.card + NZ.card = n ^ 2 := by
      simpa [Z, NZ, Finset.card_product, sq, n] using
        Finset.card_filter_add_card_filter_not (s := E ×ˢ E) (p := fun pq ↦ ⟪pq.1, pq.2⟫_ℝ = 0)
    by_cases hnz : n ^ 2 ≤ 2 * NZ.card
    · have hnz_fib : NZ.card = ∑ α ∈ (dotProductSet E).erase 0,
          ((E ×ˢ E).filter fun pq ↦ ⟪pq.1, pq.2⟫_ℝ = α).card := by
        have hmaps : ∀ pq ∈ NZ, (⟪pq.1, pq.2⟫_ℝ : ℝ) ∈ (dotProductSet E).erase 0 := by
          intro ⟨p, q⟩ hpq
          simp only [NZ, Finset.mem_filter, Finset.mem_product] at hpq
          exact Finset.mem_erase.mpr
            ⟨hpq.2, (mem_dotProductSet_iff E _).mpr ⟨p, hpq.1.1, q, hpq.1.2, rfl⟩⟩
        rw [Finset.card_eq_sum_card_fiberwise (f := fun pq : E2 × E2 ↦ ⟪pq.1, pq.2⟫_ℝ) hmaps]
        refine Finset.sum_congr rfl fun α hα ↦ ?_
        congr 1; ext ⟨p, q⟩; simp only [NZ, Finset.mem_filter, Finset.mem_product]
        exact ⟨fun ⟨⟨hpq, _⟩, h⟩ ↦ ⟨hpq, h⟩,
          fun ⟨hpq, h⟩ ↦ ⟨⟨hpq, h ▸ (Finset.mem_erase.mp hα).1⟩, h⟩⟩
      have hnz_real : (NZ.card : ℝ) ≤
          ((dotProductSet E).card : ℝ) * (9 * (n : ℝ) ^ ((4 : ℝ) / 3)) := by
        rw [hnz_fib, Nat.cast_sum]
        calc ∑ α ∈ (dotProductSet E).erase 0,
              (((E ×ˢ E).filter fun pq ↦ ⟪pq.1, pq.2⟫_ℝ = α).card : ℝ)
            ≤ ∑ _α ∈ (dotProductSet E).erase 0, (9 * (n : ℝ) ^ ((4 : ℝ) / 3)) :=
              Finset.sum_le_sum fun α hα ↦ card_pairs_inner_eq_le E (Finset.mem_erase.mp hα).1
          _ = (((dotProductSet E).erase 0).card : ℝ) * (9 * (n : ℝ) ^ ((4 : ℝ) / 3)) := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ ((dotProductSet E).card : ℝ) * (9 * (n : ℝ) ^ ((4 : ℝ) / 3)) := by
              gcongr; exact Finset.erase_subset _ _
      have hn_sq_real : (n : ℝ) ^ 2 ≤ 2 * (NZ.card : ℝ) := by exact_mod_cast hnz
      have h43 : (n : ℝ) ^ ((4 : ℝ) / 3) =
          (n : ℝ) ^ ((2 : ℝ) / 3) * (n : ℝ) ^ ((2 : ℝ) / 3) := by
        rw [← Real.rpow_add (Nat.cast_pos.mpr hn1)]; norm_num
      have h23_pos : 0 < (n : ℝ) ^ ((2 : ℝ) / 3) := Real.rpow_pos_of_pos (Nat.cast_pos.mpr hn1) _
      have h23_sq : (n : ℝ) ^ 2 = ((n : ℝ) ^ ((2 : ℝ) / 3)) ^ (3 : ℕ) := by
        conv_rhs => rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _)]
        norm_num
      rw [h23_sq] at hn_sq_real; rw [h43] at hnz_real
      have hmul_pos : 0 < ((n : ℝ) ^ ((2 : ℝ) / 3)) ^ (2 : ℕ) := sq_pos_of_pos h23_pos
      have hcancel : (n : ℝ) ^ ((2 : ℝ) / 3) ≤ 18 * ((dotProductSet E).card : ℝ) := by
        nlinarith [pow_succ ((n : ℝ) ^ ((2 : ℝ) / 3)) 2]
      linarith
    · have hz_gt : n ^ 2 < 2 * Z.card := by omega
      have hz_sum : Z.card = ∑ p ∈ E, (E.filter fun q ↦ ⟪p, q⟫_ℝ = 0).card := by
        simp only [Z, Finset.card_filter, Finset.sum_product]
      have hz_erase : Z.card ≤ n + ∑ p ∈ E.erase 0, (E.filter fun q ↦ ⟪p, q⟫_ℝ = 0).card := by
        rw [hz_sum]
        by_cases h0 : (0 : E2) ∈ E
        · rw [← Finset.add_sum_erase E (fun p ↦ (E.filter fun q ↦ ⟪p, q⟫_ℝ = 0).card) h0]
          exact Nat.add_le_add_right (Finset.card_filter_le _ _) _
        · rw [Finset.erase_eq_of_notMem h0]; omega
      have hsum_le : ∑ p ∈ E.erase 0, (E.filter fun q ↦ ⟪p, q⟫_ℝ = 0).card ≤
          (E.erase 0).card * (dotProductSet E).card := by
        calc ∑ p ∈ E.erase 0, (E.filter fun q ↦ ⟪p, q⟫_ℝ = 0).card
            ≤ ∑ _p ∈ E.erase 0, (dotProductSet E).card :=
              Finset.sum_le_sum fun p hp ↦
                card_filter_inner_zero_le_dotProductSet E (Finset.mem_erase.mp hp).1
          _ = (E.erase 0).card * (dotProductSet E).card := by rw [Finset.sum_const, smul_eq_mul]
      have herase_le : (E.erase 0).card ≤ n := Finset.card_erase_le
      have hdp_real : (n : ℝ) ≤ 3 * ((dotProductSet E).card : ℝ) := by
        exact_mod_cast (by nlinarith : n ≤ 3 * (dotProductSet E).card)
      linarith [rpow_two_thirds_le_self hn1]

/-- **Corollary 2.2 (integral cleared form)**: there exists a constant `C > 0` such that
`|E|^2 ≤ C * |dotProductSet E|^3` for every finite set `E ⊆ ℝ²` with `|E| ≥ 2`. -/
theorem exists_nat_card_dotProductSet_pow_three_ge :
    ∃ C : ℕ, 0 < C ∧ ∀ (E : Finset (EuclideanSpace ℝ (Fin 2))),
      2 ≤ E.card → E.card ^ 2 ≤ C * (dotProductSet E).card ^ 3 := by
  obtain ⟨c, hc, hbound⟩ := exists_card_dotProductSet_ge
  refine ⟨⌈(1 / c) ^ (3 : ℕ)⌉₊ + 1, Nat.succ_pos _, fun E hE ↦ ?_⟩
  have hcube : (c * (E.card : ℝ) ^ ((2 : ℝ) / 3)) ^ (3 : ℕ) ≤
      ((dotProductSet E).card : ℝ) ^ (3 : ℕ) :=
    pow_le_pow_left₀ (by positivity) (hbound E hE) 3
  rw [mul_pow, show ((E.card : ℝ) ^ ((2 : ℝ) / 3)) ^ (3 : ℕ) = (E.card : ℝ) ^ (2 : ℕ) by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _)]; norm_num] at hcube
  have hdiv : (E.card : ℝ) ^ (2 : ℕ) ≤
      (1 / c) ^ (3 : ℕ) * ((dotProductSet E).card : ℝ) ^ (3 : ℕ) := by
    rw [one_div, inv_pow, inv_mul_eq_div, le_div_iff₀' (pow_pos hc 3)]; linarith
  have hreal : ((E.card ^ 2 : ℕ) : ℝ) ≤
      (((⌈(1 / c) ^ (3 : ℕ)⌉₊ + 1) * (dotProductSet E).card ^ 3 : ℕ) : ℝ) := by
    push_cast
    calc (E.card : ℝ) ^ (2 : ℕ)
        ≤ (1 / c) ^ (3 : ℕ) * ((dotProductSet E).card : ℝ) ^ (3 : ℕ) := hdiv
      _ ≤ ((⌈(1 / c) ^ (3 : ℕ)⌉₊ : ℝ) + 1) * ((dotProductSet E).card : ℝ) ^ (3 : ℕ) := by
          gcongr; linarith [Nat.le_ceil ((1 / c) ^ (3 : ℕ))]
  exact_mod_cast hreal

end DistinctDotProducts

/-! ### 2. Consecutive-Segment Multigraph on α-Lines -/

section ConsecutiveSegmentMultigraph

private def perpCoord (p q : E2) : ℝ :=
  -p 1 * q 0 + p 0 * q 1

private lemma perpCoord_lineMap (p a b : E2) (t : ℝ) :
    perpCoord p ((1 - t) • a + t • b) = (1 - t) * perpCoord p a + t * perpCoord p b := by
  simp only [perpCoord, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring

private lemma inner_lineMap_eq {p a b : E2} {α : ℝ}
    (ha : ⟪p, a⟫_ℝ = α) (hb : ⟪p, b⟫_ℝ = α) (t : ℝ) :
    ⟪p, (1 - t) • a + t • b⟫_ℝ = α := by
  rw [inner_add_right, inner_smul_right, inner_smul_right, ha, hb]; ring

private lemma perpCoord_injective_on_innerEqLine {p : E2} (hp : p ≠ 0) {α : ℝ}
    {q₁ q₂ : E2} (hq₁ : ⟪p, q₁⟫_ℝ = α) (hq₂ : ⟪p, q₂⟫_ℝ = α)
    (hperp : perpCoord p q₁ = perpCoord p q₂) : q₁ = q₂ := by
  rw [inner_fin_two] at hq₁ hq₂; simp only [perpCoord] at hperp
  have hnorm_pos : 0 < p 0 ^ 2 + p 1 ^ 2 := by
    by_contra h0; push Not at h0
    have hp0 : p 0 = 0 := by nlinarith [sq_nonneg (p 0), sq_nonneg (p 1)]
    have hp1 : p 1 = 0 := by nlinarith [sq_nonneg (p 0), sq_nonneg (p 1)]
    exact hp (by ext i; fin_cases i <;> simp [hp0, hp1])
  have hx : q₁ 0 = q₂ 0 := sub_eq_zero.mp ((mul_eq_zero.mp (by
    linear_combination p 0 * (hq₁ - hq₂) - p 1 * hperp)).resolve_left hnorm_pos.ne')
  have hy : q₁ 1 = q₂ 1 := sub_eq_zero.mp ((mul_eq_zero.mp (by
    linear_combination p 1 * (hq₁ - hq₂) + p 0 * hperp)).resolve_left hnorm_pos.ne')
  ext i; fin_cases i <;> simp [hx, hy]

private noncomputable def lineChain (F₀ : Finset E2) (p : E2) (α : ℝ) : List E2 := by
  classical
  let coords : Finset ℝ := (F₀.filter fun q ↦ ⟪p, q⟫_ℝ = α).image (perpCoord p)
  exact coords.sort.map fun r ↦
    if h : ∃ q ∈ F₀, ⟪p, q⟫_ℝ = α ∧ perpCoord p q = r then Classical.choose h else 0

private lemma lineChain_spec (F₀ : Finset E2) {p : E2} (hp : p ≠ 0) (α : ℝ) :
    (∀ q, q ∈ lineChain F₀ p α ↔ q ∈ F₀ ∧ ⟪p, q⟫_ℝ = α) ∧
      (lineChain F₀ p α).length =
        (by classical exact (F₀.filter fun q ↦ ⟪p, q⟫_ℝ = α).card) ∧
      (lineChain F₀ p α).Pairwise (fun q₁ q₂ ↦ perpCoord p q₁ < perpCoord p q₂) := by
  classical
  let S : Finset E2 := F₀.filter fun q ↦ ⟪p, q⟫_ℝ = α
  let coords : Finset ℝ := S.image (perpCoord p)
  let lift : ℝ → E2 := fun r ↦
    if h : ∃ q ∈ F₀, ⟪p, q⟫_ℝ = α ∧ perpCoord p q = r then Classical.choose h else 0
  have hcoord_inj : Set.InjOn (perpCoord p) (S : Set E2) := fun q₁ hq₁ q₂ hq₂ h ↦
    perpCoord_injective_on_innerEqLine hp (Finset.mem_filter.mp hq₁).2
      (Finset.mem_filter.mp hq₂).2 h
  have hlift_spec : ∀ {r : ℝ}, r ∈ coords →
      lift r ∈ F₀ ∧ ⟪p, lift r⟫_ℝ = α ∧ perpCoord p (lift r) = r := by
    intro r hr; obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hr
    have hex : ∃ w ∈ F₀, ⟪p, w⟫_ℝ = α ∧ perpCoord p w = perpCoord p q :=
      ⟨q, (Finset.mem_filter.mp hq).1, (Finset.mem_filter.mp hq).2, rfl⟩
    simp only [lift, hex, ↓reduceDIte]; exact Classical.choose_spec hex
  have hlift_coord : ∀ {q : E2}, q ∈ S → lift (perpCoord p q) = q := fun hq ↦ by
    have hsp := hlift_spec (Finset.mem_image_of_mem _ hq)
    exact perpCoord_injective_on_innerEqLine hp hsp.2.1 (Finset.mem_filter.mp hq).2 hsp.2.2
  rw [show lineChain F₀ p α = coords.sort.map lift from rfl]
  refine ⟨fun q ↦ ?_, ?_, ?_⟩
  · simp only [List.mem_map, Finset.mem_sort]
    exact ⟨fun ⟨r, hr, h⟩ ↦ h ▸ ⟨(hlift_spec hr).1, (hlift_spec hr).2.1⟩, fun ⟨hqF, hqα⟩ ↦
      ⟨perpCoord p q, Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hqF, hqα⟩),
        hlift_coord (Finset.mem_filter.mpr ⟨hqF, hqα⟩)⟩⟩
  · rw [List.length_map, Finset.length_sort, Finset.card_image_of_injOn hcoord_inj]
  · rw [List.pairwise_map]
    refine List.Pairwise.imp_of_mem (fun {r₁ r₂} hr₁ hr₂ hlt12 ↦ ?_) coords.sortedLT_sort.pairwise
    rw [(hlift_spec (by simpa [Finset.mem_sort] using hr₁)).2.2,
      (hlift_spec (by simpa [Finset.mem_sort] using hr₂)).2.2]
    exact hlt12

private lemma lineChain_consec_spec {F₀ : Finset E2} {p : E2} (hp : p ≠ 0) (α : ℝ)
    {i : ℕ} (hi : i + 1 < (lineChain F₀ p α).length) :
    let a := (lineChain F₀ p α)[i]'(Nat.lt_of_succ_lt hi)
    let b := (lineChain F₀ p α)[i + 1]'hi
    a ∈ F₀ ∧ b ∈ F₀ ∧ ⟪p, a⟫_ℝ = α ∧ ⟪p, b⟫_ℝ = α ∧
      perpCoord p a < perpCoord p b ∧ a ≠ b ∧
      ∀ w ∈ F₀, ⟪p, w⟫_ℝ = α →
        ¬ (perpCoord p a < perpCoord p w ∧ perpCoord p w < perpCoord p b) := by
  obtain ⟨hmem, -, hpw_list⟩ := lineChain_spec F₀ hp α
  set L := lineChain F₀ p α
  set a := L[i]'(Nat.lt_of_succ_lt hi)
  set b := L[i + 1]'hi
  have ha := (hmem a).mp (List.getElem_mem _)
  have hb := (hmem b).mp (List.getElem_mem _)
  have hpw := List.pairwise_iff_getElem.mp hpw_list
  have hlt : perpCoord p a < perpCoord p b := hpw i (i + 1) _ hi (Nat.lt_succ_self i)
  refine ⟨ha.1, hb.1, ha.2, hb.2, hlt,
    fun h ↦ ne_of_lt hlt (congrArg (perpCoord p) h), fun w hwF hwα ⟨h1, h2⟩ ↦ ?_⟩
  obtain ⟨k, hk, hwk⟩ := List.mem_iff_getElem.mp ((hmem w).mpr ⟨hwF, hwα⟩)
  have hki : i < k := by
    by_contra hle; rcases eq_or_lt_of_le (Nat.le_of_not_lt hle) with rfl | hlt'
    · exact lt_irrefl _ (hwk ▸ h1)
    · exact lt_asymm h1 (hwk ▸ hpw k i hk (Nat.lt_of_succ_lt hi) hlt')
  have hkj : k < i + 1 := by
    by_contra hle; rcases eq_or_lt_of_le (Nat.le_of_not_lt hle) with rfl | hlt'
    · exact lt_irrefl _ (hwk ▸ h2)
    · exact lt_asymm h2 (hwk ▸ hpw (i + 1) k hi hk hlt')
  omega

private structure DotEdge (E₀ F₀ : Finset E2) where
  p : ↥E₀
  α : ↥(pinnedDotProducts p.1 F₀)
  idx : Fin ((lineChain F₀ p.1 α.1).length - 1)

private def dotEdgeEquivSigma (E₀ F₀ : Finset E2) :
    DotEdge E₀ F₀ ≃
      (p : ↥E₀) × (α : ↥(pinnedDotProducts p.1 F₀)) × Fin ((lineChain F₀ p.1 α.1).length - 1) :=
  ⟨fun e ↦ ⟨e.p, e.α, e.idx⟩, fun s ↦ ⟨s.1, s.2.1, s.2.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩

private instance instFiniteDotEdge (E₀ F₀ : Finset E2) : Finite (DotEdge E₀ F₀) :=
  Finite.of_equiv _ (dotEdgeEquivSigma E₀ F₀).symm

private noncomputable def dotEdgeStart {E₀ F₀ : Finset E2} (hE0 : ∀ p ∈ E₀, p ≠ 0)
    (e : DotEdge E₀ F₀) : ↥F₀ :=
  have hi : e.idx.1 + 1 < (lineChain F₀ e.p.1 e.α.1).length := by omega
  ⟨(lineChain F₀ e.p.1 e.α.1)[e.idx.1]'(Nat.lt_of_succ_lt hi),
    (lineChain_consec_spec (hE0 e.p.1 e.p.2) e.α.1 hi).1⟩

private noncomputable def dotEdgeEnd {E₀ F₀ : Finset E2} (hE0 : ∀ p ∈ E₀, p ≠ 0)
    (e : DotEdge E₀ F₀) : ↥F₀ :=
  have hi : e.idx.1 + 1 < (lineChain F₀ e.p.1 e.α.1).length := by omega
  ⟨(lineChain F₀ e.p.1 e.α.1)[e.idx.1 + 1]'hi,
    (lineChain_consec_spec (hE0 e.p.1 e.p.2) e.α.1 hi).2.1⟩

private noncomputable def dotEdgeEnds {E₀ F₀ : Finset E2} (hE0 : ∀ p ∈ E₀, p ≠ 0)
    (e : DotEdge E₀ F₀) : Sym2 ↥F₀ :=
  s(dotEdgeStart hE0 e, dotEdgeEnd hE0 e)

private lemma dotEdgeStart_inner {E₀ F₀ : Finset E2} (hE0 : ∀ p ∈ E₀, p ≠ 0) (e : DotEdge E₀ F₀) :
    ⟪e.p.1, (dotEdgeStart hE0 e).1⟫_ℝ = e.α.1 :=
  (lineChain_consec_spec (hE0 e.p.1 e.p.2) e.α.1 (by omega)).2.2.1

private lemma dotEdgeEnd_inner {E₀ F₀ : Finset E2} (hE0 : ∀ p ∈ E₀, p ≠ 0) (e : DotEdge E₀ F₀) :
    ⟪e.p.1, (dotEdgeEnd hE0 e).1⟫_ℝ = e.α.1 :=
  (lineChain_consec_spec (hE0 e.p.1 e.p.2) e.α.1 (by omega)).2.2.2.1

private lemma dotEdgeStart_perpCoord_lt {E₀ F₀ : Finset E2} (hE0 : ∀ p ∈ E₀, p ≠ 0)
    (e : DotEdge E₀ F₀) :
    perpCoord e.p.1 (dotEdgeStart hE0 e).1 < perpCoord e.p.1 (dotEdgeEnd hE0 e).1 :=
  (lineChain_consec_spec (hE0 e.p.1 e.p.2) e.α.1 (by omega)).2.2.2.2.1

private lemma dotEdgeEnds_not_isDiag {E₀ F₀ : Finset E2} (hE0 : ∀ p ∈ E₀, p ≠ 0)
    (e : DotEdge E₀ F₀) : ¬ (dotEdgeEnds hE0 e).IsDiag := by
  rw [dotEdgeEnds, Sym2.mk_isDiag_iff]
  exact fun h ↦ ne_of_lt (dotEdgeStart_perpCoord_lt hE0 e)
    (congrArg (perpCoord e.p.1 ∘ Subtype.val) h)

private lemma dotEdge_not_mem_open_seg {E₀ F₀ : Finset E2} (hE0 : ∀ p ∈ E₀, p ≠ 0)
    (e : DotEdge E₀ F₀) (w : ↥F₀) {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    (1 - t) • (dotEdgeStart hE0 e).1 + t • (dotEdgeEnd hE0 e).1 ≠ w.1 := by
  intro heq
  have hi : e.idx.1 + 1 < (lineChain F₀ e.p.1 e.α.1).length := by omega
  have hspec := lineChain_consec_spec (hE0 e.p.1 e.p.2) e.α.1 hi
  dsimp only at hspec
  have hw_perp : perpCoord e.p.1 w.1 =
      (1 - t) * perpCoord e.p.1 (dotEdgeStart hE0 e).1 +
        t * perpCoord e.p.1 (dotEdgeEnd hE0 e).1 := by rw [← heq, perpCoord_lineMap]
  have hlt := dotEdgeStart_perpCoord_lt hE0 e
  dsimp only [dotEdgeStart, dotEdgeEnd] at hlt hw_perp
  exact hspec.2.2.2.2.2.2 w.1 w.2 (heq ▸ inner_lineMap_eq hspec.2.2.1 hspec.2.2.2.1 t)
    ⟨by rw [hw_perp]; nlinarith, by rw [hw_perp]; nlinarith⟩

private lemma dotEdge_disjoint_open_seg_same_fiber {E₀ F₀ : Finset E2}
    (hE0 : ∀ p ∈ E₀, p ≠ 0) {e₁ e₂ : DotEdge E₀ F₀}
    (hp : e₁.p = e₂.p) (hα : HEq e₁.α e₂.α) (hne : e₁ ≠ e₂)
    {s t : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (ht0 : 0 < t) (ht1 : t < 1) :
    (1 - s) • (dotEdgeStart hE0 e₁).1 + s • (dotEdgeEnd hE0 e₁).1 ≠
      (1 - t) • (dotEdgeStart hE0 e₂).1 + t • (dotEdgeEnd hE0 e₂).1 := by
  rcases e₁ with ⟨p₁, α₁, i₁⟩; rcases e₂ with ⟨p₂, α₂, i₂⟩
  dsimp only at hp hα; subst hp; obtain rfl : α₁ = α₂ := eq_of_heq hα
  intro heq
  have hidx_ne : i₁.1 ≠ i₂.1 := fun h ↦ hne (congrArg _ (Fin.ext h))
  have hperp_eq := congrArg (perpCoord p₁.1) heq
  rw [perpCoord_lineMap, perpCoord_lineMap] at hperp_eq
  have hlt₁ := dotEdgeStart_perpCoord_lt hE0 ⟨p₁, α₁, i₁⟩
  have hlt₂ := dotEdgeStart_perpCoord_lt hE0 ⟨p₁, α₁, i₂⟩
  have hpw := List.pairwise_iff_getElem.mp (lineChain_spec F₀ (hE0 p₁.1 p₁.2) α₁.1).2.2
  have horder : ∀ {j₁ j₂ : Fin ((lineChain F₀ p₁.1 α₁.1).length - 1)}, j₁.1 < j₂.1 →
      perpCoord p₁.1 (dotEdgeEnd hE0 ⟨p₁, α₁, j₁⟩).1 ≤
        perpCoord p₁.1 (dotEdgeStart hE0 ⟨p₁, α₁, j₂⟩).1 := by
    intro j₁ j₂ hij
    rcases eq_or_lt_of_le (Nat.succ_le_of_lt hij) with h_eq | h_lt
    · exact le_of_eq (congrArg (perpCoord p₁.1) (by dsimp [dotEdgeEnd, dotEdgeStart]; congr 1))
    · exact (hpw (j₁.1 + 1) j₂.1 (by omega) (by omega) h_lt).le
  rcases lt_or_gt_of_ne hidx_ne with h12 | h21
  · have := horder h12; nlinarith
  · have := horder h21; nlinarith

private lemma ncard_dotEdge_add_ge {E₀ F₀ : Finset E2} (hE0 : ∀ p ∈ E₀, p ≠ 0)
    {t : ℕ} (ht : ∀ p ∈ E₀, (pinnedDotProducts p F₀).card ≤ t) :
    E₀.card * F₀.card ≤ Nat.card (DotEdge E₀ F₀) + E₀.card * t := by
  classical
  have hcard : Nat.card (DotEdge E₀ F₀) =
      ∑ p ∈ E₀, ∑ α ∈ pinnedDotProducts p F₀,
        ((F₀.filter fun q ↦ ⟪p, q⟫_ℝ = α).card - 1) := by
    rw [Nat.card_congr (dotEdgeEquivSigma E₀ F₀), Nat.card_eq_fintype_card,
      Fintype.card_sigma, ← Finset.sum_coe_sort E₀]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [Fintype.card_sigma, ← Finset.sum_coe_sort (pinnedDotProducts p F₀)]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [Fintype.card_fin, (lineChain_spec F₀ (hE0 p.1 p.2) α).2.1]
  have hper_p : ∀ p ∈ E₀, F₀.card ≤
      (∑ α ∈ pinnedDotProducts p F₀, ((F₀.filter fun q ↦ ⟪p, q⟫_ℝ = α).card - 1)) +
        (pinnedDotProducts p F₀).card := by
    intro p _
    have hfib : F₀.card =
        ∑ α ∈ pinnedDotProducts p F₀, (F₀.filter fun q ↦ ⟪p, q⟫_ℝ = α).card :=
      Finset.card_eq_sum_card_fiberwise fun q hq ↦
        (mem_pinnedDotProducts_iff p F₀ _).mpr ⟨q, hq, rfl⟩
    rw [hfib, Finset.card_eq_sum_ones, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun α _ ↦ by omega
  rw [hcard]
  calc E₀.card * F₀.card
      = ∑ _p ∈ E₀, F₀.card := by rw [Finset.sum_const, smul_eq_mul]
    _ ≤ ∑ p ∈ E₀, ((∑ α ∈ pinnedDotProducts p F₀,
          ((F₀.filter fun q ↦ ⟪p, q⟫_ℝ = α).card - 1)) + (pinnedDotProducts p F₀).card) :=
        Finset.sum_le_sum hper_p
    _ ≤ (∑ p ∈ E₀, ∑ α ∈ pinnedDotProducts p F₀,
          ((F₀.filter fun q ↦ ⟪p, q⟫_ℝ = α).card - 1)) + E₀.card * t := by
        rw [Finset.sum_add_distrib]; gcongr
        exact (Finset.sum_le_sum ht).trans_eq (by rw [Finset.sum_const, smul_eq_mul])

private lemma dotEdge_injOn_p_of_ends_eq {E₀ F₀ : Finset E2} (hE0 : ∀ p ∈ E₀, p ≠ 0)
    (pair : Sym2 ↥F₀) :
    Set.InjOn (fun e : DotEdge E₀ F₀ ↦ e.p.1) {e : DotEdge E₀ F₀ | dotEdgeEnds hE0 e = pair} := by
  rintro ⟨p₁, α₁, i₁⟩ he₁ ⟨p₂, α₂, i₂⟩ he₂ hp_eq
  obtain rfl : p₁ = p₂ := Subtype.ext hp_eq
  have hends : dotEdgeEnds hE0 ⟨p₁, α₁, i₁⟩ = dotEdgeEnds hE0 ⟨p₁, α₂, i₂⟩ := he₁.trans he₂.symm
  obtain rfl : α₁ = α₂ := by
    apply Subtype.ext
    have hmem : dotEdgeStart hE0 ⟨p₁, α₁, i₁⟩ ∈ dotEdgeEnds hE0 ⟨p₁, α₂, i₂⟩ := by
      rw [← hends, dotEdgeEnds]; exact Sym2.mem_mk_left _ _
    rw [dotEdgeEnds, Sym2.mem_iff] at hmem
    rcases hmem with h | h <;> rw [← dotEdgeStart_inner hE0 ⟨p₁, α₁, i₁⟩, h]
    · exact dotEdgeStart_inner hE0 ⟨p₁, α₂, i₂⟩
    · exact dotEdgeEnd_inner hE0 ⟨p₁, α₂, i₂⟩
  have h1 := dotEdgeStart_perpCoord_lt hE0 ⟨p₁, α₁, i₁⟩
  have h2 := dotEdgeStart_perpCoord_lt hE0 ⟨p₁, α₁, i₂⟩
  rcases Sym2.eq_iff.mp hends with ⟨hs, _⟩ | ⟨hs, he⟩
  · refine congrArg _ (Fin.ext (by_contra fun hne_i ↦ ?_))
    have hpw := List.pairwise_iff_getElem.mp (lineChain_spec F₀ (hE0 p₁.1 p₁.2) α₁.1).2.2
    have hval := congrArg Subtype.val hs
    rcases lt_or_gt_of_ne hne_i with hlt | hgt
    · exact ne_of_lt (hpw i₁.1 i₂.1 (by omega) (by omega) hlt) (congrArg (perpCoord p₁.1) hval)
    · exact ne_of_lt (hpw i₂.1 i₁.1 (by omega) (by omega) hgt) (congrArg (perpCoord p₁.1) hval.symm)
  · rw [congrArg Subtype.val hs, congrArg Subtype.val he] at h1; linarith

private lemma maxEdgeMultiplicity_dotEdgeEnds_le {E₀ F₀ : Finset E2} (hE0 : ∀ p ∈ E₀, p ≠ 0)
    {M : ℕ}
    (hM : ∀ ℓ : AffineSubspace ℝ E2, IsLineThroughOrigin ℓ →
      (by classical exact (E₀.filter (· ∈ ℓ)).card) ≤ M) :
    maxEdgeMultiplicity (dotEdgeEnds (F₀ := F₀) hE0) ≤ M := by
  classical
  rw [maxEdgeMultiplicity_le_iff]
  intro pair
  by_cases hempty : {e : DotEdge E₀ F₀ | dotEdgeEnds hE0 e = pair} = ∅
  · rw [edgeMultiplicity_def, hempty, Set.ncard_empty]; exact Nat.zero_le M
  · obtain ⟨e₀, he₀⟩ := Set.nonempty_iff_ne_empty.mpr hempty
    have he₀' : dotEdgeEnds hE0 e₀ = pair := he₀
    have hp₀_ne : e₀.p.1 ≠ 0 := hE0 e₀.p.1 e₀.p.2
    have hsub : (fun e : DotEdge E₀ F₀ ↦ e.p.1) ''
        {e : DotEdge E₀ F₀ | dotEdgeEnds hE0 e = pair} ⊆
        (E₀.filter (· ∈ radialLine (K := ℝ) e₀.p.1) : Set E2) := by
      rintro _ ⟨e, he, rfl⟩
      have he' : dotEdgeEnds hE0 e = dotEdgeEnds hE0 e₀ := he.trans he₀'.symm
      refine Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨e.p.2, ?_⟩)
      have hmem_l : ∀ u ∈ dotEdgeEnds hE0 e₀, u.1 ∈ innerEqLine e₀.p.1 e₀.α.1 := by
        intro u hu; rw [dotEdgeEnds, Sym2.mem_iff] at hu
        rcases hu with rfl | rfl; exacts [dotEdgeStart_inner hE0 e₀, dotEdgeEnd_inner hE0 e₀]
      have hline_eq : innerEqLine e.p.1 e.α.1 = innerEqLine e₀.p.1 e₀.α.1 :=
        eq_of_mem_of_finrank_direction_eq_one
          (finrank_direction_innerEqLine (hE0 e.p.1 e.p.2) e.α.1)
          (finrank_direction_innerEqLine hp₀_ne e₀.α.1)
          (fun h ↦ dotEdgeEnds_not_isDiag hE0 e
            (by rw [dotEdgeEnds, Subtype.ext h]; exact Sym2.mk_isDiag_iff.mpr rfl))
          (dotEdgeStart_inner hE0 e) (dotEdgeEnd_inner hE0 e)
          (hmem_l _ (he' ▸ Sym2.mem_mk_left _ _)) (hmem_l _ (he' ▸ Sym2.mem_mk_right _ _))
      exact mem_radialLine_of_innerEqLine_eq hp₀_ne (hE0 e.p.1 e.p.2) hline_eq.symm
    rw [edgeMultiplicity_def, ← (dotEdge_injOn_p_of_ends_eq hE0 pair).ncard_image]
    exact (Set.ncard_le_ncard hsub (Finset.finite_toSet _)).trans
      ((Set.ncard_coe_finset _).trans_le (hM _ (isLineThroughOrigin_radialLine hp₀_ne)))

end ConsecutiveSegmentMultigraph

/-! ### 3. Planar Lens Drawing and Crossing Upper Bound -/

section PlanarLensDrawing

private noncomputable def toComplex2 (p : E2) : ℂ := ⟨p 0, p 1⟩

private lemma toComplex2_injective : Function.Injective toComplex2 := fun _ _ h ↦ by
  ext i; fin_cases i
  · exact congrArg Complex.re h
  · exact congrArg Complex.im h

private lemma toComplex2_lineMap (a b : E2) (t : ℝ) :
    toComplex2 ((1 - t) • a + t • b) = (1 - t) • toComplex2 a + t • toComplex2 b := by
  apply Complex.ext <;> simp [toComplex2, Complex.real_smul]

private noncomputable def seg2 (z₁ z₂ : ℂ) (t : ℝ) : ℂ :=
  (1 - t) • z₁ + t • z₂

private lemma norm_lensArc_sub_seg2_le (z₁ z₂ : ℂ) (ε : ℝ) (t : unitInterval) :
    ‖lensArc z₁ z₂ ε t - seg2 z₁ z₂ (t : ℝ)‖ ≤ |ε| * ‖z₂ - z₁‖ := by
  rw [show lensArc z₁ z₂ ε t - seg2 z₁ z₂ (t : ℝ) =
      (ε * (t : ℝ) * (1 - (t : ℝ))) • (Complex.I * (z₂ - z₁)) by
        simp only [lensArc_apply, seg2]; ring,
    norm_smul, Real.norm_eq_abs, norm_mul, Complex.norm_I, one_mul]
  have ht0 : (0 : ℝ) ≤ t := t.2.1; have ht1 : (t : ℝ) ≤ 1 := t.2.2
  have habs : |ε * (t : ℝ) * (1 - (t : ℝ))| ≤ |ε| := by
    rw [abs_mul, abs_mul, abs_of_nonneg ht0, abs_of_nonneg (sub_nonneg.mpr ht1)]
    have ht_prod : (t : ℝ) * (1 - (t : ℝ)) ≤ 1 := by nlinarith
    nlinarith [abs_nonneg ε]
  exact mul_le_mul_of_nonneg_right habs (norm_nonneg _)

private noncomputable def dot2 (u v : ℂ) : ℝ := u.re * v.re + u.im * v.im

private noncomputable def det2 (u v : ℂ) : ℝ := u.re * v.im - u.im * v.re

private lemma dot2_self_eq_norm_sq (d : ℂ) : dot2 d d = ‖d‖ ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp only [dot2]

private lemma abs_dot2_le_norm_mul_norm (u v : ℂ) : |dot2 u v| ≤ ‖u‖ * ‖v‖ := by
  have hcs : dot2 u v ^ 2 ≤ (‖u‖ * ‖v‖) ^ 2 := by
    have hsq : dot2 u v ^ 2 + det2 u v ^ 2 = dot2 u u * dot2 v v := by simp only [dot2, det2]; ring
    rw [dot2_self_eq_norm_sq, dot2_self_eq_norm_sq] at hsq
    nlinarith [sq_nonneg (det2 u v)]
  exact abs_le.mpr (abs_le_of_sq_le_sq' hcs (by positivity))

private lemma dot2_lensArc_sub (z₁ z₂ : ℂ) (ε : ℝ) (t : unitInterval) :
    dot2 (z₂ - z₁) (lensArc z₁ z₂ ε t - z₁) = (t : ℝ) * ‖z₂ - z₁‖ ^ 2 := by
  rw [← dot2_self_eq_norm_sq]
  simp only [dot2, lensArc_apply, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
    Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im]; ring

private lemma det2_lensArc_sub (z₁ z₂ : ℂ) (ε : ℝ) (t : unitInterval) :
    det2 (z₂ - z₁) (lensArc z₁ z₂ ε t - z₁) =
      ε * (t : ℝ) * (1 - (t : ℝ)) * ‖z₂ - z₁‖ ^ 2 := by
  rw [← dot2_self_eq_norm_sq]
  simp only [det2, dot2, lensArc_apply, Complex.add_re, Complex.add_im, Complex.sub_re,
    Complex.sub_im, Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im]; ring

private lemma det2_lensArc_linear (z₀ z₁ z₂ : ℂ) (τ₁ τ₂ : ℝ) (t₁ t₂ : unitInterval)
    (heq : lensArc z₀ z₁ τ₁ t₁ = lensArc z₀ z₂ τ₂ t₂) :
    (t₁ : ℝ) * det2 (z₂ - z₀) (z₁ - z₀) =
      τ₂ * (t₂ : ℝ) * (1 - (t₂ : ℝ)) * ‖z₂ - z₀‖ ^ 2 -
        τ₁ * (t₁ : ℝ) * (1 - (t₁ : ℝ)) * dot2 (z₂ - z₀) (z₁ - z₀) := by
  rw [← dot2_self_eq_norm_sq]
  have hdet := congrArg (fun z ↦ det2 (z₂ - z₀) (z - z₀)) heq
  simp only [det2, dot2, lensArc_apply, Complex.add_re, Complex.add_im, Complex.sub_re,
    Complex.sub_im, Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im] at hdet ⊢
  linarith

private lemma lensArc_injective_of_ne {z₁ z₂ : ℂ} (hne : z₁ ≠ z₂) (ε : ℝ) :
    Injective (lensArc z₁ z₂ ε) := by
  intro t₁ t₂ ht
  have hd : 0 < ‖z₂ - z₁‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne.symm))
  have hdot := congrArg (fun z ↦ dot2 (z₂ - z₁) (z - z₁)) ht
  rw [dot2_lensArc_sub, dot2_lensArc_sub] at hdot
  exact Subtype.ext (mul_right_cancel₀ hd.ne' hdot)

private lemma lensArc_symm_apply (z₁ z₂ : ℂ) (ε : ℝ) (t : unitInterval) :
    lensArc z₁ z₂ ε (unitInterval.symm t) = lensArc z₂ z₁ (-ε) t := by
  apply Complex.ext <;>
  · simp only [lensArc_apply, unitInterval.coe_symm_eq, Complex.add_re, Complex.add_im,
      Complex.sub_re, Complex.sub_im, Complex.real_smul, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]; ring

private lemma unitInterval_symm_mem_Ioo {s : unitInterval} (hs : s ∈ Ioo (0 : unitInterval) 1) :
    unitInterval.symm s ∈ Ioo (0 : unitInterval) 1 := by
  refine ⟨?_, ?_⟩
  · change (0 : ℝ) < (unitInterval.symm s : ℝ); rw [unitInterval.coe_symm_eq]
    linarith [show (s : ℝ) < 1 from hs.2]
  · change (unitInterval.symm s : ℝ) < 1; rw [unitInterval.coe_symm_eq]
    linarith [show (0 : ℝ) < s from hs.1]

private lemma lensArc_same_ends_disjoint {z₁ z₂ : ℂ} (hne : z₁ ≠ z₂)
    {τ₁ τ₂ : ℝ} (hτ : τ₁ ≠ τ₂) :
    Disjoint (lensArc z₁ z₂ τ₁ '' Ioo (0 : unitInterval) 1)
      (lensArc z₁ z₂ τ₂ '' Ioo (0 : unitInterval) 1) := by
  rw [Set.disjoint_left]
  rintro z ⟨s₁, hs₁, rfl⟩ ⟨s₂, _, heq⟩
  have hdot_pos : 0 < ‖z₂ - z₁‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne.symm))
  have hdot := congrArg (fun w ↦ dot2 (z₂ - z₁) (w - z₁)) heq
  rw [dot2_lensArc_sub, dot2_lensArc_sub] at hdot
  have hs_eq : (s₂ : ℝ) = (s₁ : ℝ) := mul_right_cancel₀ hdot_pos.ne' hdot
  have hdet := congrArg (fun w ↦ det2 (z₂ - z₁) (w - z₁)) heq
  rw [det2_lensArc_sub, det2_lensArc_sub, hs_eq] at hdet
  have hs1_pos : (0 : ℝ) < s₁ := hs₁.1; have hs1_lt : (s₁ : ℝ) < 1 := hs₁.2
  have hfac : (s₁ : ℝ) * (1 - (s₁ : ℝ)) * ‖z₂ - z₁‖ ^ 2 ≠ 0 := by positivity
  exact hτ (mul_right_cancel₀ hfac (by linarith))

private lemma lensArc_noncollinear_incident_contradiction {z₀ z₁ z₂ : ℂ} {M : ℝ}
    (hM : 0 < M) (hu : ‖z₁ - z₀‖ ≤ M) (hv : ‖z₂ - z₀‖ ≤ M)
    {τ₁ τ₂ : ℝ} (hτ₁ : |τ₁| < |det2 (z₂ - z₀) (z₁ - z₀)| / (16 * M ^ 2))
    (hτ₂ : |τ₂| < |det2 (z₂ - z₀) (z₁ - z₀)| / (16 * M ^ 2))
    {t₁ t₂ : unitInterval} (ht₁ : t₁ ∈ Ioo (0 : unitInterval) 1)
    (ht₂ : t₂ ∈ Ioo (0 : unitInterval) 1) (hle : (t₂ : ℝ) ≤ (t₁ : ℝ))
    (heq : lensArc z₀ z₁ τ₁ t₁ = lensArc z₀ z₂ τ₂ t₂) : False := by
  set D := |det2 (z₂ - z₀) (z₁ - z₀)|
  have huv : |dot2 (z₂ - z₀) (z₁ - z₀)| ≤ M ^ 2 :=
    (abs_dot2_le_norm_mul_norm _ _).trans
      (by nlinarith [norm_nonneg (z₁ - z₀), norm_nonneg (z₂ - z₀)])
  have ht1_pos : (0 : ℝ) < t₁ := ht₁.1; have ht1_lt : (t₁ : ℝ) < 1 := ht₁.2
  have ht2_pos : (0 : ℝ) < t₂ := ht₂.1; have ht2_lt : (t₂ : ℝ) < 1 := ht₂.2
  have hlin := det2_lensArc_linear z₀ z₁ z₂ τ₁ τ₂ t₁ t₂ heq
  have hterm1 : |τ₂ * (t₂ : ℝ) * (1 - (t₂ : ℝ)) * ‖z₂ - z₀‖ ^ 2| ≤ |τ₂| * (t₁ : ℝ) * M ^ 2 := by
    rw [abs_mul, abs_mul, abs_mul, abs_of_pos ht2_pos, abs_of_pos (sub_pos.mpr ht2_lt),
      abs_of_nonneg (sq_nonneg ‖z₂ - z₀‖)]
    have hle1 : |τ₂| * (t₂ : ℝ) * (1 - (t₂ : ℝ)) * ‖z₂ - z₀‖ ^ 2 ≤ |τ₂| * (t₁ : ℝ) * 1 * M ^ 2 := by
      gcongr; linarith
    linarith
  have hterm2 : |τ₁ * (t₁ : ℝ) * (1 - (t₁ : ℝ)) * dot2 (z₂ - z₀) (z₁ - z₀)| ≤
      |τ₁| * (t₁ : ℝ) * M ^ 2 := by
    rw [abs_mul, abs_mul, abs_mul, abs_of_pos ht1_pos, abs_of_pos (sub_pos.mpr ht1_lt)]
    have hle2 : |τ₁| * (t₁ : ℝ) * (1 - (t₁ : ℝ)) * |dot2 (z₂ - z₀) (z₁ - z₀)| ≤
        |τ₁| * (t₁ : ℝ) * 1 * M ^ 2 := by gcongr; linarith
    linarith
  have hlhs : (t₁ : ℝ) * D ≤ |(t₁ : ℝ) * det2 (z₂ - z₀) (z₁ - z₀)| := by
    rw [abs_mul, abs_of_pos ht1_pos]
  have h1 : |τ₂| * M ^ 2 < D / 16 :=
    (mul_lt_mul_of_pos_right hτ₂ (sq_pos_of_pos hM)).trans_eq (by field_simp)
  have h2 : |τ₁| * M ^ 2 < D / 16 :=
    (mul_lt_mul_of_pos_right hτ₁ (sq_pos_of_pos hM)).trans_eq (by field_simp)
  have htri := abs_sub_le (τ₂ * (t₂ : ℝ) * (1 - (t₂ : ℝ)) * ‖z₂ - z₀‖ ^ 2)
    (0 : ℝ) (τ₁ * (t₁ : ℝ) * (1 - (t₁ : ℝ)) * dot2 (z₂ - z₀) (z₁ - z₀))
  rw [sub_zero, zero_sub, abs_neg] at htri
  have hcomb : (t₁ : ℝ) * D ≤ |τ₂| * (t₁ : ℝ) * M ^ 2 + |τ₁| * (t₁ : ℝ) * M ^ 2 :=
    (hlhs.trans (hlin ▸ htri)).trans (add_le_add hterm1 hterm2)
  have hsum : |τ₂| * M ^ 2 + |τ₁| * M ^ 2 < D / 8 := by linarith
  have hlt_rhs : |τ₂| * (t₁ : ℝ) * M ^ 2 + |τ₁| * (t₁ : ℝ) * M ^ 2 < (t₁ : ℝ) * (D / 8) :=
    (by ring : _ = (t₁ : ℝ) * (|τ₂| * M ^ 2 + |τ₁| * M ^ 2)).trans_lt
      (mul_lt_mul_of_pos_left hsum ht1_pos)
  have hD0 : 0 ≤ D := abs_nonneg _
  have h18 : (t₁ : ℝ) * (D / 8) ≤ (t₁ : ℝ) * D :=
    mul_le_mul_of_nonneg_left (by linarith) ht1_pos.le
  linarith

private lemma exists_pos_dist_vertex_seg {z₁ z₂ w : ℂ}
    (hne : ∀ t : unitInterval, seg2 z₁ z₂ (t : ℝ) ≠ w) :
    ∃ d : ℝ, 0 < d ∧ ∀ t : unitInterval, d ≤ ‖seg2 z₁ z₂ (t : ℝ) - w‖ := by
  have hcont : Continuous (fun t : unitInterval ↦ ‖seg2 z₁ z₂ (t : ℝ) - w‖) := by
    unfold seg2; fun_prop
  obtain ⟨t₀, _, ht₀⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty hcont.continuousOn
  exact ⟨‖seg2 z₁ z₂ (t₀ : ℝ) - w‖,
    norm_pos_iff.mpr (sub_ne_zero.mpr (hne t₀)), fun t ↦ ht₀ (Set.mem_univ t)⟩

private lemma exists_pos_dist_seg_seg {z₁ z₂ w₁ w₂ : ℂ}
    (hne : ∀ s t : unitInterval, seg2 z₁ z₂ (s : ℝ) ≠ seg2 w₁ w₂ (t : ℝ)) :
    ∃ d : ℝ, 0 < d ∧ ∀ s t : unitInterval, d ≤ ‖seg2 z₁ z₂ (s : ℝ) - seg2 w₁ w₂ (t : ℝ)‖ := by
  have hcont : Continuous
      (fun st : unitInterval × unitInterval ↦ ‖seg2 z₁ z₂ (st.1 : ℝ) - seg2 w₁ w₂ (st.2 : ℝ)‖) := by
    unfold seg2; fun_prop
  obtain ⟨st₀, _, hst₀⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty hcont.continuousOn
  exact ⟨‖seg2 z₁ z₂ (st₀.1 : ℝ) - seg2 w₁ w₂ (st₀.2 : ℝ)‖,
    norm_pos_iff.mpr (sub_ne_zero.mpr (hne st₀.1 st₀.2)), fun s t ↦ hst₀ (Set.mem_univ (s, t))⟩

private lemma exists_pos_lt_forall {ι : Type*} [Finite ι] (f : ι → ℝ) (hf : ∀ i, 0 < f i) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ i : ι, δ < f i := by
  cases nonempty_fintype ι; classical
  by_cases hne : Nonempty ι
  · obtain ⟨i₀, _, hmin⟩ := Finset.univ.exists_min_image f Finset.univ_nonempty
    exact ⟨f i₀ / 2, half_pos (hf i₀),
      fun i ↦ (half_lt_self (hf i₀)).trans_le (hmin i (Finset.mem_univ i))⟩
  · exact ⟨1, zero_lt_one, fun i ↦ (hne ⟨i⟩).elim⟩

private lemma collinear_opp_dot2_of_consec {E₀ F₀ : Finset E2} (hE0 : ∀ p ∈ E₀, p ≠ 0)
    (e₁ e₂ : DotEdge E₀ F₀) {r x₁ x₂ : ↥F₀}
    (hr₁ : r ∈ dotEdgeEnds hE0 e₁) (hx₁ : x₁ ∈ dotEdgeEnds hE0 e₁) (hrx₁ : r ≠ x₁)
    (hr₂ : r ∈ dotEdgeEnds hE0 e₂) (hx₂ : x₂ ∈ dotEdgeEnds hE0 e₂) (hrx₂ : r ≠ x₂)
    (hx₁₂ : x₁ ≠ x₂)
    (hdet0 : det2 (toComplex2 x₂.1 - toComplex2 r.1) (toComplex2 x₁.1 - toComplex2 r.1) = 0) :
    dot2 (toComplex2 x₁.1 - toComplex2 r.1) (toComplex2 x₂.1 - toComplex2 r.1) < 0 := by
  have hmk : ∀ (e : DotEdge E₀ F₀) {x : ↥F₀},
      r ∈ dotEdgeEnds hE0 e → x ∈ dotEdgeEnds hE0 e → r ≠ x → dotEdgeEnds hE0 e = s(r, x) := by
    intro e x hr hx hrx
    rw [dotEdgeEnds, Sym2.mem_iff] at hr hx
    rcases hr with rfl | rfl <;> rcases hx with h | h
    · exact (hrx h.symm).elim
    · rw [h]; rfl
    · rw [h, dotEdgeEnds, Sym2.eq_swap]
    · exact (hrx h.symm).elim
  let u := toComplex2 x₁.1 - toComplex2 r.1
  let v := toComplex2 x₂.1 - toComplex2 r.1
  have hu_sq : 0 < dot2 u u := by
    rw [dot2_self_eq_norm_sq]
    exact sq_pos_of_pos (norm_pos_iff.mpr
      (sub_ne_zero.mpr (toComplex2_injective.ne (Subtype.coe_ne_coe.mpr hrx₁.symm))))
  have hv_sq : 0 < dot2 v v := by
    rw [dot2_self_eq_norm_sq]
    exact sq_pos_of_pos (norm_pos_iff.mpr
      (sub_ne_zero.mpr (toComplex2_injective.ne (Subtype.coe_ne_coe.mpr hrx₂.symm))))
  have hprod : dot2 u v ^ 2 = dot2 u u * dot2 v v := by
    have hsq : dot2 u v ^ 2 + det2 v u ^ 2 = dot2 v v * dot2 u u := by simp only [dot2, det2]; ring
    rw [hdet0] at hsq; nlinarith
  by_contra hge; push Not at hge
  have hdot_pos : 0 < dot2 u v := lt_of_le_of_ne hge fun h0 ↦ by rw [← h0] at hprod; nlinarith
  let c : ℝ := dot2 u v / dot2 u u
  have hc_pos : 0 < c := div_pos hdot_pos hu_sq
  have hv_eq_cu : v = c • u := by
    have hdiff_sq : dot2 (v - c • u) (v - c • u) = 0 := by
      have hc_mul : c * dot2 u u = dot2 u v := div_mul_cancel₀ _ hu_sq.ne'
      have hdot_sub : dot2 (v - c • u) (v - c • u) =
          dot2 v v - 2 * c * dot2 u v + c ^ 2 * dot2 u u := by
        simp only [dot2, Complex.sub_re, Complex.sub_im, Complex.real_smul, Complex.mul_re,
          Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]; ring
      have hsq_c : (c * dot2 u u) ^ 2 = dot2 u v ^ 2 := by rw [hc_mul]
      rw [hdot_sub]; nlinarith
    rw [dot2_self_eq_norm_sq, sq_eq_zero_iff, norm_eq_zero] at hdiff_sq
    exact sub_eq_zero.mp hdiff_sq
  have hx₂_vec : x₂.1 - r.1 = c • (x₁.1 - r.1) := by
    apply toComplex2_injective; apply Complex.ext
    · simpa [u, v, toComplex2, Complex.real_smul] using congrArg Complex.re hv_eq_cu
    · simpa [u, v, toComplex2, Complex.real_smul] using congrArg Complex.im hv_eq_cu
  have hnot_between : ∀ (e : DotEdge E₀ F₀) {x y : ↥F₀} {t : ℝ},
      r ∈ dotEdgeEnds hE0 e → x ∈ dotEdgeEnds hE0 e → r ≠ x →
      0 < t → t < 1 → y.1 = (1 - t) • r.1 + t • x.1 → False := by
    intro e x y t hr hx hrx ht0 ht1 hsub
    rcases Sym2.eq_iff.mp (hmk e hr hx hrx) with ⟨hr_s, hx_s⟩ | ⟨hr_e, hx_s⟩
    · apply dotEdge_not_mem_open_seg hE0 e y ht0 ht1
      rw [congrArg Subtype.val hr_s, congrArg Subtype.val hx_s]; exact hsub.symm
    · apply dotEdge_not_mem_open_seg hE0 e y (sub_pos.mpr ht1) (sub_lt_self 1 ht0)
      rw [congrArg Subtype.val hr_e, congrArg Subtype.val hx_s]
      calc (1 - (1 - t)) • x.1 + (1 - t) • r.1 = (1 - t) • r.1 + t • x.1 := by module
        _ = y.1 := hsub.symm
  rcases lt_trichotomy c 1 with hc1 | hc1 | hc1
  · exact hnot_between e₁ hr₁ hx₁ hrx₁ hc_pos hc1
      (by calc x₂.1 = r.1 + (x₂.1 - r.1) := by abel
        _ = r.1 + c • (x₁.1 - r.1) := by rw [hx₂_vec]
        _ = (1 - c) • r.1 + c • x₁.1 := by module)
  · apply hx₁₂; apply Subtype.ext; rw [hc1, one_smul] at hx₂_vec; exact sub_left_inj.mp hx₂_vec.symm
  · exact hnot_between e₂ hr₂ hx₂ hrx₂ (inv_pos.mpr hc_pos) (inv_lt_one_of_one_lt₀ hc1)
      (by have hmul : c⁻¹ • (x₂.1 - r.1) = x₁.1 - r.1 := by
            rw [hx₂_vec, smul_smul, inv_mul_cancel₀ hc_pos.ne', one_smul]
          calc x₁.1 = r.1 + (x₁.1 - r.1) := by abel
            _ = r.1 + c⁻¹ • (x₂.1 - r.1) := by rw [hmul]
            _ = (1 - c⁻¹) • r.1 + c⁻¹ • x₂.1 := by module)

private lemma multigraphCrossingNumber_dotEdgeEnds_le {E₀ F₀ : Finset E2}
    (hE0 : ∀ p ∈ E₀, p ≠ 0) {t : ℕ}
    (ht : ∀ p ∈ E₀, (pinnedDotProducts p F₀).card ≤ t) :
    multigraphCrossingNumber (dotEdgeEnds (F₀ := F₀) hE0) ≤ (E₀.card * t) ^ 2 := by
  classical
  let V := ↥F₀
  let E := DotEdge E₀ F₀
  let ends := dotEdgeEnds (F₀ := F₀) hE0
  let ν : V → ℂ := fun u ↦ toComplex2 u.1
  have hν_inj : Injective ν := toComplex2_injective.comp Subtype.val_injective
  let z₁ : E → ℂ := fun e ↦ ν (dotEdgeStart hE0 e)
  let z₂ : E → ℂ := fun e ↦ ν (dotEdgeEnd hE0 e)
  have hz_ne : ∀ e : E, z₁ e ≠ z₂ e := fun e h ↦ by
    have hdiag := dotEdgeEnds_not_isDiag hE0 e
    rw [dotEdgeEnds, Sym2.mk_isDiag_iff] at hdiag
    exact hdiag (hν_inj h)
  have h_vw_sep : ∀ (ew : E × V), ∃ τ : ℝ, 0 < τ ∧
      (ew.2 ∉ ends ew.1 → ∀ (ε : ℝ), |ε| < τ → ∀ s : unitInterval,
        lensArc (z₁ ew.1) (z₂ ew.1) ε s ≠ ν ew.2) := by
    rintro ⟨e, w⟩
    by_cases hw : w ∈ ends e
    · exact ⟨1, zero_lt_one, fun hnot ↦ (hnot hw).elim⟩
    · have hseg_ne : ∀ s : unitInterval, seg2 (z₁ e) (z₂ e) (s : ℝ) ≠ ν w := by
        intro s heq
        by_cases hs0 : (s : ℝ) = 0
        · apply hw
          have hs_eq : dotEdgeStart hE0 e = w := hν_inj (by simpa [seg2, hs0, z₁] using heq)
          dsimp only [ends]; rw [← hs_eq, dotEdgeEnds]; exact Sym2.mem_mk_left _ _
        · by_cases hs1 : (s : ℝ) = 1
          · apply hw
            have he_eq : dotEdgeEnd hE0 e = w := hν_inj (by simpa [seg2, hs1, z₂] using heq)
            dsimp only [ends]; rw [← he_eq, dotEdgeEnds]; exact Sym2.mem_mk_right _ _
          · have hpt_eq : (1 - (s : ℝ)) • (dotEdgeStart hE0 e).1 +
                (s : ℝ) • (dotEdgeEnd hE0 e).1 = w.1 := by
              apply toComplex2_injective; rw [toComplex2_lineMap]; exact heq
            exact dotEdge_not_mem_open_seg hE0 e w
              (lt_of_le_of_ne s.2.1 (Ne.symm hs0)) (lt_of_le_of_ne s.2.2 hs1) hpt_eq
      obtain ⟨d, hd_pos, hd_le⟩ := exists_pos_dist_vertex_seg hseg_ne
      have hlen_pos : 0 < ‖z₂ e - z₁ e‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (hz_ne e).symm)
      refine ⟨d / (2 * ‖z₂ e - z₁ e‖), div_pos hd_pos (by positivity), fun _ ε hε s heq ↦ ?_⟩
      have h1 := norm_lensArc_sub_seg2_le (z₁ e) (z₂ e) ε s
      have h2 : |ε| * ‖z₂ e - z₁ e‖ < d / 2 :=
        (mul_lt_mul_of_pos_right hε hlen_pos).trans_eq (by field_simp)
      have hd_s := hd_le s; rw [← heq, norm_sub_rev] at hd_s; linarith
  have h_ss_sep : ∀ (ee : E × E), ∃ τ : ℝ, 0 < τ ∧
      ((∀ s₁ s₂ : unitInterval, seg2 (z₁ ee.1) (z₂ ee.1) (s₁ : ℝ) ≠
        seg2 (z₁ ee.2) (z₂ ee.2) (s₂ : ℝ)) →
      ∀ (ε₁ ε₂ : ℝ), |ε₁| < τ → |ε₂| < τ →
        Disjoint (lensArc (z₁ ee.1) (z₂ ee.1) ε₁ '' Ioo (0 : unitInterval) 1)
          (lensArc (z₁ ee.2) (z₂ ee.2) ε₂ '' Ioo (0 : unitInterval) 1)) := by
    rintro ⟨e₁, e₂⟩
    by_cases hseg : ∀ s₁ s₂ : unitInterval,
        seg2 (z₁ e₁) (z₂ e₁) (s₁ : ℝ) ≠ seg2 (z₁ e₂) (z₂ e₂) (s₂ : ℝ)
    · obtain ⟨d, hd_pos, hd_le⟩ := exists_pos_dist_seg_seg hseg
      let Lsum := ‖z₂ e₁ - z₁ e₁‖ + ‖z₂ e₂ - z₁ e₂‖
      have hLsum_pos : 0 < Lsum := add_pos
        (norm_pos_iff.mpr (sub_ne_zero.mpr (hz_ne e₁).symm))
        (norm_pos_iff.mpr (sub_ne_zero.mpr (hz_ne e₂).symm))
      refine ⟨d / (2 * Lsum), div_pos hd_pos (by positivity), fun _ ε₁ ε₂ hε₁ hε₂ ↦ ?_⟩
      rw [Set.disjoint_left]; rintro z ⟨s₁, _, rfl⟩ ⟨s₂, _, heq⟩
      have h1 := norm_lensArc_sub_seg2_le (z₁ e₁) (z₂ e₁) ε₁ s₁
      have h2 := norm_lensArc_sub_seg2_le (z₁ e₂) (z₂ e₂) ε₂ s₂
      have h1' := mul_le_mul_of_nonneg_right hε₁.le (norm_nonneg (z₂ e₁ - z₁ e₁))
      have h2' := mul_le_mul_of_nonneg_right hε₂.le (norm_nonneg (z₂ e₂ - z₁ e₂))
      have hsum_eq : (d / (2 * Lsum)) * ‖z₂ e₁ - z₁ e₁‖ + (d / (2 * Lsum)) * ‖z₂ e₂ - z₁ e₂‖ =
          d / 2 := by
        dsimp only [Lsum]; field_simp; exact div_self hLsum_pos.ne'
      have hdiff : seg2 (z₁ e₁) (z₂ e₁) (s₁ : ℝ) - seg2 (z₁ e₂) (z₂ e₂) (s₂ : ℝ) =
          (lensArc (z₁ e₂) (z₂ e₂) ε₂ s₂ - seg2 (z₁ e₂) (z₂ e₂) (s₂ : ℝ)) -
            (lensArc (z₁ e₁) (z₂ e₁) ε₁ s₁ - seg2 (z₁ e₁) (z₂ e₁) (s₁ : ℝ)) := by rw [heq]; ring
      linarith [hd_le s₁ s₂, hdiff ▸ norm_sub_le
        (lensArc (z₁ e₂) (z₂ e₂) ε₂ s₂ - seg2 (z₁ e₂) (z₂ e₂) (s₂ : ℝ))
        (lensArc (z₁ e₁) (z₂ e₁) ε₁ s₁ - seg2 (z₁ e₁) (z₂ e₁) (s₁ : ℝ))]
    · exact ⟨1, zero_lt_one, fun hall ↦ (hseg hall).elim⟩
  have h_inc_sep : ∀ (rxx : V × V × V), ∃ τ : ℝ, 0 < τ ∧
      (rxx.1 ≠ rxx.2.1 → rxx.1 ≠ rxx.2.2 → rxx.2.1 ≠ rxx.2.2 →
        det2 (ν rxx.2.2 - ν rxx.1) (ν rxx.2.1 - ν rxx.1) ≠ 0 →
        ∀ (τ₁ τ₂ : ℝ), |τ₁| < τ → |τ₂| < τ →
          Disjoint (lensArc (ν rxx.1) (ν rxx.2.1) τ₁ '' Ioo (0 : unitInterval) 1)
            (lensArc (ν rxx.1) (ν rxx.2.2) τ₂ '' Ioo (0 : unitInterval) 1)) := by
    rintro ⟨r, x₁, x₂⟩
    by_cases hdet : det2 (ν x₂ - ν r) (ν x₁ - ν r) = 0
    · exact ⟨1, zero_lt_one, fun _ _ _ hne ↦ (hne hdet).elim⟩
    · let D := |det2 (ν x₂ - ν r) (ν x₁ - ν r)|
      let M := ‖ν x₁ - ν r‖ + ‖ν x₂ - ν r‖ + 1
      have hD_pos : 0 < D := abs_pos.mpr hdet
      have hM_pos : 0 < M := by positivity
      refine ⟨D / (16 * M ^ 2), div_pos hD_pos (by positivity), fun _ _ _ _ τ₁ τ₂ hτ₁ hτ₂ ↦ ?_⟩
      rw [Set.disjoint_left]; rintro z ⟨s₁, hs₁, hz1⟩ ⟨s₂, hs₂, hz2⟩
      have heq : lensArc (ν r) (ν x₁) τ₁ s₁ = lensArc (ν r) (ν x₂) τ₂ s₂ := hz1.trans hz2.symm
      have hu : ‖ν x₁ - ν r‖ ≤ M := by dsimp [M]; linarith [norm_nonneg (ν x₂ - ν r)]
      have hv : ‖ν x₂ - ν r‖ ≤ M := by dsimp [M]; linarith [norm_nonneg (ν x₁ - ν r)]
      rcases le_total (s₂ : ℝ) (s₁ : ℝ) with hle | hle
      · exact lensArc_noncollinear_incident_contradiction hM_pos hu hv hτ₁ hτ₂ hs₁ hs₂ hle heq
      · have hdet' : |det2 (ν x₁ - ν r) (ν x₂ - ν r)| = D := by
          rw [show det2 (ν x₁ - ν r) (ν x₂ - ν r) = -det2 (ν x₂ - ν r) (ν x₁ - ν r) by
            simp only [det2]; ring, abs_neg]
        exact lensArc_noncollinear_incident_contradiction hM_pos hv hu
          (hdet' ▸ hτ₂) (hdet' ▸ hτ₁) hs₂ hs₁ hle heq.symm
  let thresh : (E × V) ⊕ (E × E) ⊕ (V × V × V) → ℝ
    | Sum.inl ew => (h_vw_sep ew).choose
    | Sum.inr (Sum.inl ee) => (h_ss_sep ee).choose
    | Sum.inr (Sum.inr rxx) => (h_inc_sep rxx).choose
  have hthresh_pos : ∀ x, 0 < thresh x := fun
    | Sum.inl ew => (h_vw_sep ew).choose_spec.1
    | Sum.inr (Sum.inl ee) => (h_ss_sep ee).choose_spec.1
    | Sum.inr (Sum.inr rxx) => (h_inc_sep rxx).choose_spec.1
  obtain ⟨δ, hδ_pos, hδ_lt⟩ := exists_pos_lt_forall thresh hthresh_pos
  let eE : E ≃ Fin (Nat.card E) := Finite.equivFin E
  let ε : E → ℝ := fun e ↦ ((eE e : ℝ) + 1) / ((Nat.card E : ℝ) + 1) * δ
  have hε_pos : ∀ e : E, 0 < ε e := fun e ↦ by positivity
  have hε_lt_δ : ∀ e : E, |ε e| < δ := fun e ↦ by
    rw [abs_of_pos (hε_pos e)]
    have hltM : (eE e : ℝ) + 1 ≤ (Nat.card E : ℝ) := by exact_mod_cast (eE e).isLt
    have hdiv : ((eE e : ℝ) + 1) / ((Nat.card E : ℝ) + 1) < 1 :=
      (div_lt_one (by positivity)).mpr (by linarith)
    exact (mul_lt_mul_of_pos_right hdiv hδ_pos).trans_eq (one_mul δ)
  have hε_inj : Injective ε := fun e₁ e₂ heq ↦ by
    have h1 := (div_left_inj₀ (by positivity : (Nat.card E : ℝ) + 1 ≠ 0)).mp
      (mul_right_cancel₀ hδ_pos.ne' heq)
    have h2 : (eE e₁).1 = (eE e₂).1 := by exact_mod_cast add_right_cancel h1
    exact eE.injective (Fin.ext h2)
  let γ : E → C(unitInterval, ℂ) := fun e ↦ lensArc (z₁ e) (z₂ e) (ε e)
  have hD : IsGoodMultigraphDrawing ends ν γ := by
    refine ⟨hν_inj, fun e ↦ ?_, fun e ↦ lensArc_injective_of_ne (hz_ne e) (ε e), ?_, ?_⟩
    · dsimp only [γ, z₁, z₂, ends, dotEdgeEnds]; rw [lensArc_zero, lensArc_one, Sym2.map_mk]
    · intro e w ⟨s, hs, hsw⟩
      have hlen_sq : 0 < ‖z₂ e - z₁ e‖ ^ 2 :=
        sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr (hz_ne e).symm))
      by_cases hw_s : w = dotEdgeStart hE0 e
      · have hdot := congrArg (fun z ↦ dot2 (z₂ e - z₁ e) (z - z₁ e)) hsw
        dsimp only [γ] at hdot
        rw [dot2_lensArc_sub, show ν w - z₁ e = 0 by simp [z₁, hw_s],
          show dot2 (z₂ e - z₁ e) 0 = 0 by simp [dot2]] at hdot
        have hs0 : (0 : ℝ) < s := hs.1
        nlinarith
      · by_cases hw_e : w = dotEdgeEnd hE0 e
        · have hdot := congrArg (fun z ↦ dot2 (z₂ e - z₁ e) (z - z₁ e)) hsw
          dsimp only [γ] at hdot
          rw [dot2_lensArc_sub, show ν w = z₂ e by simp [z₂, hw_e], dot2_self_eq_norm_sq] at hdot
          have hs1 : (s : ℝ) < 1 := hs.2
          nlinarith
        · have hw_not : w ∉ ends e := by
            dsimp only [ends]; rw [dotEdgeEnds, Sym2.mem_iff]; rintro (rfl | rfl) <;> contradiction
          exact (h_vw_sep (e, w)).choose_spec.2 hw_not (ε e)
            ((hε_lt_δ e).trans (hδ_lt (Sum.inl (e, w)))) s hsw
    · intro e₁ e₂ hne ⟨w, hw₁, hw₂⟩
      by_cases hends : ends e₁ = ends e₂
      · rcases Sym2.eq_iff.mp hends with ⟨hs_eq, he_eq⟩ | ⟨hs_eq, he_eq⟩
        · have hγ2 : γ e₂ = lensArc (z₁ e₁) (z₂ e₁) (ε e₂) := by
            ext s; simp [γ, z₁, z₂, hs_eq, he_eq]
          rw [hγ2]; exact lensArc_same_ends_disjoint (hz_ne e₁) (fun h ↦ hne (hε_inj h))
        · have himg2 : γ e₂ '' Ioo (0 : unitInterval) 1 =
              lensArc (z₁ e₁) (z₂ e₁) (-ε e₂) '' Ioo (0 : unitInterval) 1 := by
            ext z; constructor <;> rintro ⟨s, hs, rfl⟩ <;>
              refine ⟨unitInterval.symm s, unitInterval_symm_mem_Ioo hs, ?_⟩
            · rw [lensArc_symm_apply, neg_neg]; simp [γ, z₁, z₂, hs_eq, he_eq]
            · dsimp only [γ, z₁, z₂]; rw [he_eq, hs_eq, ← lensArc_symm_apply]
          rw [himg2]
          exact lensArc_same_ends_disjoint (hz_ne e₁) (by linarith [hε_pos e₁, hε_pos e₂])
      · have h_orient : ∀ (e : E) (hw : w ∈ ends e),
            ∃ (x : V) (eps : ℝ), w ≠ x ∧ s(w, x) = ends e ∧ |eps| = |ε e| ∧
              ∀ s : unitInterval, γ e s = lensArc (ν w) (ν x) eps
                (if w = dotEdgeStart hE0 e then s else unitInterval.symm s) := by
          intro e hw; dsimp only [ends] at hw ⊢; rw [dotEdgeEnds, Sym2.mem_iff] at hw
          rcases hw with rfl | rfl
          · refine ⟨dotEdgeEnd hE0 e, ε e, fun h ↦ ?_, rfl, rfl, fun s ↦ by simp [γ, z₁, z₂]⟩
            have hd := dotEdgeEnds_not_isDiag hE0 e
            rw [dotEdgeEnds, Sym2.mk_isDiag_iff] at hd; exact hd h
          · have hne_se : dotEdgeEnd hE0 e ≠ dotEdgeStart hE0 e := fun h ↦ by
              have hd := dotEdgeEnds_not_isDiag hE0 e
              rw [dotEdgeEnds, Sym2.mk_isDiag_iff] at hd; exact hd h.symm
            refine ⟨dotEdgeStart hE0 e, -ε e, hne_se, Sym2.eq_swap, abs_neg _, fun s ↦ ?_⟩
            simp only [hne_se, ↓reduceIte, γ, z₁, z₂]; rw [lensArc_symm_apply, neg_neg]
        obtain ⟨x₁, eps₁, hwx₁, hmk₁, heps₁, hγ₁⟩ := h_orient e₁ hw₁
        obtain ⟨x₂, eps₂, hwx₂, hmk₂, heps₂, hγ₂⟩ := h_orient e₂ hw₂
        have hx₁₂ : x₁ ≠ x₂ := fun h ↦ hends (hmk₁.symm.trans (h ▸ hmk₂))
        by_cases hdet : det2 (ν x₂ - ν w) (ν x₁ - ν w) = 0
        · rw [Set.disjoint_left]; rintro z ⟨s₁, hs₁, rfl⟩ ⟨s₂, hs₂, heq⟩
          have hopp := collinear_opp_dot2_of_consec hE0 e₁ e₂ hw₁
            (by change x₁ ∈ ends e₁; rw [← hmk₁]; exact Sym2.mem_mk_right w x₁) hwx₁ hw₂
            (by change x₂ ∈ ends e₂; rw [← hmk₂]; exact Sym2.mem_mk_right w x₂) hwx₂ hx₁₂ hdet
          let t₁ := if w = dotEdgeStart hE0 e₁ then s₁ else unitInterval.symm s₁
          let t₂ := if w = dotEdgeStart hE0 e₂ then s₂ else unitInterval.symm s₂
          have ht₁_pos : (0 : ℝ) < t₁ := by
            dsimp only [t₁]; split_ifs; exacts [hs₁.1, (unitInterval_symm_mem_Ioo hs₁).1]
          have ht₂_pos : (0 : ℝ) < t₂ := by
            dsimp only [t₂]; split_ifs; exacts [hs₂.1, (unitInterval_symm_mem_Ioo hs₂).1]
          have heq' : lensArc (ν w) (ν x₁) eps₁ t₁ = lensArc (ν w) (ν x₂) eps₂ t₂ :=
            (hγ₁ s₁).symm.trans (heq.symm.trans (hγ₂ s₂))
          have hdot1 := dot2_lensArc_sub (ν w) (ν x₁) eps₁ t₁
          have hdot2 : dot2 (ν x₁ - ν w) (lensArc (ν w) (ν x₂) eps₂ t₂ - ν w) =
              (t₂ : ℝ) * dot2 (ν x₁ - ν w) (ν x₂ - ν w) := by
            simp only [dot2, det2, lensArc_apply, Complex.add_re, Complex.add_im, Complex.sub_re,
              Complex.sub_im, Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
              Complex.ofReal_im, Complex.I_re, Complex.I_im] at hdet ⊢
            linear_combination (eps₂ * (t₂ : ℝ) * (1 - (t₂ : ℝ))) * hdet
          have hlen1 : 0 < ‖ν x₁ - ν w‖ ^ 2 :=
            sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr (hν_inj.ne hwx₁.symm)))
          rw [heq', hdot2] at hdot1; nlinarith
        · have hdisj_inc := (h_inc_sep (w, x₁, x₂)).choose_spec.2 hwx₁ hwx₂ hx₁₂ hdet eps₁ eps₂
            (heps₁ ▸ (hε_lt_δ e₁).trans (hδ_lt (Sum.inr (Sum.inr (w, x₁, x₂)))))
            (heps₂ ▸ (hε_lt_δ e₂).trans (hδ_lt (Sum.inr (Sum.inr (w, x₁, x₂)))))
          rw [Set.disjoint_left] at hdisj_inc ⊢
          rintro z ⟨s₁, hs₁, rfl⟩ ⟨s₂, hs₂, heq⟩
          let t₁ := if w = dotEdgeStart hE0 e₁ then s₁ else unitInterval.symm s₁
          let t₂ := if w = dotEdgeStart hE0 e₂ then s₂ else unitInterval.symm s₂
          have ht₁ : t₁ ∈ Ioo (0 : unitInterval) 1 := by
            dsimp only [t₁]; split_ifs; exacts [hs₁, unitInterval_symm_mem_Ioo hs₁]
          have ht₂ : t₂ ∈ Ioo (0 : unitInterval) 1 := by
            dsimp only [t₂]; split_ifs; exacts [hs₂, unitInterval_symm_mem_Ioo hs₂]
          exact hdisj_inc ⟨t₁, ht₁, (hγ₁ s₁).symm⟩ ⟨t₂, ht₂, (hγ₂ s₂).symm.trans heq⟩
  let FiberIdx := (p : ↥E₀) × ↥(pinnedDotProducts p.1 F₀)
  let fibOf : E → FiberIdx := fun e ↦ ⟨e.p, e.α⟩
  have hcross_prop : ∀ {e₁ e₂ : E}, MultigraphEdgePairCrosses γ s(e₁, e₂) →
      ∃ (s₁ s₂ : ℝ), s₁ ∈ Set.Ioo (0 : ℝ) 1 ∧ s₂ ∈ Set.Ioo (0 : ℝ) 1 ∧
        (1 - s₁) • (dotEdgeStart hE0 e₁).1 + s₁ • (dotEdgeEnd hE0 e₁).1 =
          (1 - s₂) • (dotEdgeStart hE0 e₂).1 + s₂ • (dotEdgeEnd hE0 e₂).1 ∧
        innerEqLine e₁.p.1 e₁.α.1 ≠ innerEqLine e₂.p.1 e₂.α.1 := by
    intro e₁ e₂ hcross
    obtain ⟨hne, hint⟩ := (multigraphEdgePairCrosses_mk_iff γ e₁ e₂).mp hcross
    have hdisj_ends : ∀ u : V, u ∈ ends e₁ → u ∈ ends e₂ → False :=
      fun u hu₁ hu₂ ↦ hD.disjoint_of_multigraphEdgePairCrosses hcross u ⟨hu₁, hu₂⟩
    have hseg_inter : ¬ ∀ s₁ s₂ : unitInterval,
        seg2 (z₁ e₁) (z₂ e₁) (s₁ : ℝ) ≠ seg2 (z₁ e₂) (z₂ e₂) (s₂ : ℝ) := by
      intro hall
      have hdisj := (h_ss_sep (e₁, e₂)).choose_spec.2 hall (ε e₁) (ε e₂)
        ((hε_lt_δ e₁).trans (hδ_lt (Sum.inr (Sum.inl (e₁, e₂)))))
        ((hε_lt_δ e₂).trans (hδ_lt (Sum.inr (Sum.inl (e₁, e₂)))))
      exact Set.not_nonempty_empty (Set.disjoint_iff_inter_eq_empty.mp hdisj ▸ hint)
    push Not at hseg_inter
    obtain ⟨s₁, s₂, hseg_eq⟩ := hseg_inter
    have h_not_end : ∀ (ea eb : E) (sa sb : unitInterval) (u : V),
        u ∉ ends eb → seg2 (z₁ ea) (z₂ ea) (sa : ℝ) = seg2 (z₁ eb) (z₂ eb) (sb : ℝ) →
        seg2 (z₁ ea) (z₂ ea) (sa : ℝ) ≠ ν u := fun ea eb sa sb u hu hseg h_eq ↦
      (h_vw_sep (eb, u)).choose_spec.2 hu 0 (by rw [abs_zero]; exact (h_vw_sep _).choose_spec.1) sb
        (by simpa [lensArc_apply, seg2] using hseg.symm.trans h_eq)
    have hs₁_oo : (s₁ : ℝ) ∈ Set.Ioo (0 : ℝ) 1 :=
      ⟨lt_of_le_of_ne s₁.2.1 (Ne.symm fun h0 ↦ h_not_end e₁ e₂ s₁ s₂ (dotEdgeStart hE0 e₁)
        (fun hm ↦ hdisj_ends _ (Sym2.mem_mk_left _ _) hm) hseg_eq (by simp [seg2, h0, z₁])),
       lt_of_le_of_ne s₁.2.2 fun h1 ↦ h_not_end e₁ e₂ s₁ s₂ (dotEdgeEnd hE0 e₁)
        (fun hm ↦ hdisj_ends _ (Sym2.mem_mk_right _ _) hm) hseg_eq (by simp [seg2, h1, z₂])⟩
    have hs₂_oo : (s₂ : ℝ) ∈ Set.Ioo (0 : ℝ) 1 :=
      ⟨lt_of_le_of_ne s₂.2.1 (Ne.symm fun h0 ↦ h_not_end e₂ e₁ s₂ s₁ (dotEdgeStart hE0 e₂)
        (fun hm ↦ hdisj_ends _ hm (Sym2.mem_mk_left _ _)) hseg_eq.symm (by simp [seg2, h0, z₁])),
       lt_of_le_of_ne s₂.2.2 fun h1 ↦ h_not_end e₂ e₁ s₂ s₁ (dotEdgeEnd hE0 e₂)
        (fun hm ↦ hdisj_ends _ hm (Sym2.mem_mk_right _ _)) hseg_eq.symm (by simp [seg2, h1, z₂])⟩
    have hpt_eq : (1 - (s₁ : ℝ)) • (dotEdgeStart hE0 e₁).1 + (s₁ : ℝ) • (dotEdgeEnd hE0 e₁).1 =
        (1 - (s₂ : ℝ)) • (dotEdgeStart hE0 e₂).1 + (s₂ : ℝ) • (dotEdgeEnd hE0 e₂).1 := by
      apply toComplex2_injective; rw [toComplex2_lineMap, toComplex2_lineMap]; exact hseg_eq
    have hline_ne : innerEqLine e₁.p.1 e₁.α.1 ≠ innerEqLine e₂.p.1 e₂.α.1 := by
      intro hline_eq
      have hperp_le : ∀ (e : E) (u : ↥F₀), u.1 ∈ innerEqLine e.p.1 e.α.1 →
          perpCoord e.p.1 u.1 ≤ perpCoord e.p.1 (dotEdgeStart hE0 e).1 ∨
            perpCoord e.p.1 (dotEdgeEnd hE0 e).1 ≤ perpCoord e.p.1 u.1 := fun e u hu ↦ by
        by_contra hbet; push Not at hbet
        exact (lineChain_consec_spec (hE0 e.p.1 e.p.2) e.α.1 (by omega)).2.2.2.2.2.2
          u.1 u.2 hu ⟨hbet.1, hbet.2⟩
      have hrad := mem_radialLine_of_innerEqLine_eq (hE0 e₁.p.1 e₁.p.2) (hE0 e₂.p.1 e₂.p.2) hline_eq
      have hrad_lo := isLineThroughOrigin_radialLine (K := ℝ) (hE0 e₁.p.1 e₁.p.2)
      have hv₁ : e₁.p.1 ∈ (radialLine (K := ℝ) e₁.p.1).direction := by
        simpa using AffineSubspace.vsub_mem_direction (mem_radialLine_self e₁.p.1) hrad_lo.1
      have hv₂ : e₂.p.1 ∈ (radialLine (K := ℝ) e₁.p.1).direction := by
        simpa using AffineSubspace.vsub_mem_direction hrad hrad_lo.1
      obtain ⟨c, hc_sub⟩ := (finrank_eq_one_iff_of_ne_zero' ⟨e₁.p.1, hv₁⟩
        (Subtype.coe_ne_coe.mp (hE0 e₁.p.1 e₁.p.2))).mp hrad_lo.2 ⟨e₂.p.1, hv₂⟩
      have hc : c • e₁.p.1 = e₂.p.1 := congrArg Subtype.val hc_sub
      have hc_ne : c ≠ 0 := fun h0 ↦ hE0 e₂.p.1 e₂.p.2 (by rw [← hc, h0, zero_smul])
      have hperp_smul : ∀ q : E2, perpCoord e₂.p.1 q = c * perpCoord e₁.p.1 q := fun q ↦ by
        simp only [← hc, perpCoord, PiLp.smul_apply, smul_eq_mul]; ring
      have hp_inj : ∀ {q₁ q₂ : E2}, ⟪e₁.p.1, q₁⟫_ℝ = e₁.α.1 → ⟪e₁.p.1, q₂⟫_ℝ = e₁.α.1 →
          perpCoord e₁.p.1 q₁ = perpCoord e₁.p.1 q₂ → q₁ = q₂ :=
        perpCoord_injective_on_innerEqLine (hE0 e₁.p.1 e₁.p.2)
      set a₁ := perpCoord e₁.p.1 (dotEdgeStart hE0 e₁).1
      set b₁ := perpCoord e₁.p.1 (dotEdgeEnd hE0 e₁).1
      set a₂ := perpCoord e₁.p.1 (dotEdgeStart hE0 e₂).1
      set b₂ := perpCoord e₁.p.1 (dotEdgeEnd hE0 e₂).1
      have hlt₁ : a₁ < b₁ := dotEdgeStart_perpCoord_lt hE0 e₁
      have hlt₂_raw : c * a₂ < c * b₂ := by
        simpa only [hperp_smul] using dotEdgeStart_perpCoord_lt hE0 e₂
      have hs₁_mem : (dotEdgeStart hE0 e₂).1 ∈ innerEqLine e₁.p.1 e₁.α.1 :=
        hline_eq ▸ dotEdgeStart_inner hE0 e₂
      have he₁_mem : (dotEdgeEnd hE0 e₂).1 ∈ innerEqLine e₁.p.1 e₁.α.1 :=
        hline_eq ▸ dotEdgeEnd_inner hE0 e₂
      have hs₂_mem : (dotEdgeStart hE0 e₁).1 ∈ innerEqLine e₂.p.1 e₂.α.1 :=
        hline_eq.symm ▸ dotEdgeStart_inner hE0 e₁
      have hpe := congrArg (perpCoord e₁.p.1) hpt_eq
      rw [perpCoord_lineMap, perpCoord_lineMap] at hpe
      have hs_in : a₁ < (1 - (s₂ : ℝ)) * a₂ + (s₂ : ℝ) * b₂ ∧
          (1 - (s₂ : ℝ)) * a₂ + (s₂ : ℝ) * b₂ < b₁ := by
        rw [← hpe]; exact ⟨by nlinarith [hs₁_oo.1, hs₁_oo.2], by nlinarith [hs₁_oo.1, hs₁_oo.2]⟩
      have h_no_eq_ss : a₁ ≠ a₂ := fun h ↦ hdisj_ends _ (Sym2.mem_mk_left _ _)
        (Subtype.ext (hp_inj (dotEdgeStart_inner hE0 e₁) hs₁_mem h) ▸ Sym2.mem_mk_left _ _)
      have h_no_eq_se : a₁ ≠ b₂ := fun h ↦ hdisj_ends _ (Sym2.mem_mk_left _ _)
        (Subtype.ext (hp_inj (dotEdgeStart_inner hE0 e₁) he₁_mem h) ▸ Sym2.mem_mk_right _ _)
      rcases lt_or_gt_of_ne hc_ne.symm with hc_pos | hc_neg
      · have hlt₂ : a₂ < b₂ := lt_of_mul_lt_mul_left hlt₂_raw hc_pos.le
        have ha₂_le := (hperp_le e₁ (dotEdgeStart hE0 e₂) hs₁_mem).resolve_right
          (by nlinarith [hs₂_oo.1, hs₂_oo.2])
        have hb₂_ge := (hperp_le e₁ (dotEdgeEnd hE0 e₂) he₁_mem).resolve_left
          (by nlinarith [hs₂_oo.1, hs₂_oo.2])
        have h3 := hperp_le e₂ (dotEdgeStart hE0 e₁) hs₂_mem; simp only [hperp_smul] at h3
        rcases h3 with h3 | h3
        · exact h_no_eq_ss (le_antisymm (le_of_mul_le_mul_left h3 hc_pos) ha₂_le)
        · have : b₂ ≤ a₁ := le_of_mul_le_mul_left h3 hc_pos; linarith
      · have hlt₂ : b₂ < a₂ := lt_of_mul_lt_mul_left (by linarith) (neg_pos.mpr hc_neg).le
        have ha₂_ge := (hperp_le e₁ (dotEdgeStart hE0 e₂) hs₁_mem).resolve_left
          (by nlinarith [hs₂_oo.1, hs₂_oo.2])
        have hb₂_le := (hperp_le e₁ (dotEdgeEnd hE0 e₂) he₁_mem).resolve_right
          (by nlinarith [hs₂_oo.1, hs₂_oo.2])
        have h3 := hperp_le e₂ (dotEdgeStart hE0 e₁) hs₂_mem; simp only [hperp_smul] at h3
        rcases h3 with h3 | h3
        · have : a₂ ≤ a₁ := le_of_mul_le_mul_left (by linarith) (neg_pos.mpr hc_neg); linarith
        · exact h_no_eq_se
            (le_antisymm (le_of_mul_le_mul_left (by linarith) (neg_pos.mpr hc_neg)) hb₂_le)
    exact ⟨s₁, s₂, hs₁_oo, hs₂_oo, hpt_eq, hline_ne⟩
  let C : Set (Sym2 E) := {q | MultigraphEdgePairCrosses γ q}
  have hinj_fib : Set.InjOn (Sym2.map fibOf) C := by
    rintro q₁ ⟨e₁, e₂, rfl, hne₁, hint₁⟩ q₂ ⟨e₁', e₂', rfl, hne₂, hint₂⟩ heq
    obtain ⟨s₁, s₂, hs₁, hs₂, hpt₁, hline₁⟩ := hcross_prop ⟨e₁, e₂, rfl, hne₁, hint₁⟩
    obtain ⟨s₁', s₂', hs₁', hs₂', hpt₂, _⟩ := hcross_prop ⟨e₁', e₂', rfl, hne₂, hint₂⟩
    have h_same_pair : ∀ {a₁ a₂ b₁ b₂ : E} {t₁ t₂ u₁ u₂ : ℝ},
        t₁ ∈ Set.Ioo (0 : ℝ) 1 → t₂ ∈ Set.Ioo (0 : ℝ) 1 →
        u₁ ∈ Set.Ioo (0 : ℝ) 1 → u₂ ∈ Set.Ioo (0 : ℝ) 1 →
        (1 - t₁) • (dotEdgeStart hE0 a₁).1 + t₁ • (dotEdgeEnd hE0 a₁).1 =
          (1 - t₂) • (dotEdgeStart hE0 a₂).1 + t₂ • (dotEdgeEnd hE0 a₂).1 →
        (1 - u₁) • (dotEdgeStart hE0 b₁).1 + u₁ • (dotEdgeEnd hE0 b₁).1 =
          (1 - u₂) • (dotEdgeStart hE0 b₂).1 + u₂ • (dotEdgeEnd hE0 b₂).1 →
        innerEqLine a₁.p.1 a₁.α.1 ≠ innerEqLine a₂.p.1 a₂.α.1 →
        fibOf a₁ = fibOf b₁ → fibOf a₂ = fibOf b₂ → a₁ = b₁ ∧ a₂ = b₂ := by
      intro a₁ a₂ b₁ b₂ t₁ t₂ u₁ u₂ ht₁ ht₂ hu₁ hu₂ hp1 hp2 hne_l hf1 hf2
      have hp_a1 : a₁.p = b₁.p := congrArg Sigma.fst hf1
      have hα_a1 : HEq a₁.α b₁.α := (Sigma.mk.inj hf1).2
      have hp_a2 : a₂.p = b₂.p := congrArg Sigma.fst hf2
      have hα_a2 : HEq a₂.α b₂.α := (Sigma.mk.inj hf2).2
      set x₁ := (1 - t₁) • (dotEdgeStart hE0 a₁).1 + t₁ • (dotEdgeEnd hE0 a₁).1
      set x₂ := (1 - u₁) • (dotEdgeStart hE0 b₁).1 + u₁ • (dotEdgeEnd hE0 b₁).1
      have hx2_l1 : x₂ ∈ innerEqLine a₁.p.1 a₁.α.1 := by
        have h := inner_lineMap_eq (dotEdgeStart_inner hE0 b₁) (dotEdgeEnd_inner hE0 b₁) u₁
        rcases a₁ with ⟨pa1, αa1, _⟩; rcases b₁ with ⟨pb1, αb1, _⟩
        dsimp only at hp_a1 hα_a1; subst hp_a1; obtain rfl := eq_of_heq hα_a1; exact h
      have hx2_l2 : x₂ ∈ innerEqLine a₂.p.1 a₂.α.1 := by
        have h := hp2 ▸ inner_lineMap_eq (dotEdgeStart_inner hE0 b₂) (dotEdgeEnd_inner hE0 b₂) u₂
        rcases a₂ with ⟨pa2, αa2, _⟩; rcases b₂ with ⟨pb2, αb2, _⟩
        dsimp only at hp_a2 hα_a2; subst hp_a2; obtain rfl := eq_of_heq hα_a2; exact h
      have hx_eq : x₁ = x₂ := by
        by_contra hne_x
        exact hne_l (eq_of_mem_of_finrank_direction_eq_one
          (finrank_direction_innerEqLine (hE0 a₁.p.1 a₁.p.2) a₁.α.1)
          (finrank_direction_innerEqLine (hE0 a₂.p.1 a₂.p.2) a₂.α.1) hne_x
          (inner_lineMap_eq (dotEdgeStart_inner hE0 a₁) (dotEdgeEnd_inner hE0 a₁) t₁) hx2_l1
          (hp1 ▸ inner_lineMap_eq (dotEdgeStart_inner hE0 a₂) (dotEdgeEnd_inner hE0 a₂) t₂) hx2_l2)
      exact ⟨by
          by_contra hne_e
          exact dotEdge_disjoint_open_seg_same_fiber hE0 hp_a1 hα_a1 hne_e
            ht₁.1 ht₁.2 hu₁.1 hu₁.2 hx_eq,
        by
          by_contra hne_e
          exact dotEdge_disjoint_open_seg_same_fiber hE0 hp_a2 hα_a2 hne_e
            ht₂.1 ht₂.2 hu₂.1 hu₂.2 (hp1.symm.trans (hx_eq.trans hp2))⟩
    simp only [Sym2.map_mk] at heq
    rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · obtain ⟨rfl, rfl⟩ := h_same_pair hs₁ hs₂ hs₁' hs₂' hpt₁ hpt₂ hline₁ h1 h2; rfl
    · obtain ⟨rfl, rfl⟩ := h_same_pair hs₁ hs₂ hs₂' hs₁' hpt₁ hpt₂.symm hline₁ h1 h2
      exact Sym2.eq_swap
  have hcount_le : multigraphCrossingCount γ ≤ (E₀.card * t) ^ 2 := by
    rw [multigraphCrossingCount_def]
    calc C.ncard = (Sym2.map fibOf '' C).ncard := (hinj_fib.ncard_image).symm
      _ ≤ (Set.univ : Set (Sym2 FiberIdx)).ncard :=
          Set.ncard_le_ncard (Set.subset_univ _) Set.finite_univ
      _ = Nat.card (Sym2 FiberIdx) := Set.ncard_univ _
      _ ≤ (Nat.card FiberIdx) ^ 2 := by
          rw [Nat.card_eq_fintype_card, Sym2.card, Fintype.card_eq_nat_card,
            Nat.choose_two_right, Nat.add_sub_cancel, sq]
          exact Nat.div_le_of_le_mul (by nlinarith)
      _ ≤ (E₀.card * t) ^ 2 := by
          gcongr
          rw [Nat.card_eq_fintype_card, Fintype.card_sigma]
          simp_rw [Fintype.card_coe]
          rw [Finset.sum_coe_sort E₀ (fun p ↦ (pinnedDotProducts p F₀).card)]
          exact (Finset.sum_le_sum ht).trans_eq (by rw [Finset.sum_const, smul_eq_mul])
  exact hD.multigraphCrossingNumber_le.trans hcount_le

end PlanarLensDrawing

/-! ### 4. Two-Set Pinned Dot Product Theorem (Theorem 2.3, Part I) -/

section PinnedTwoSets

private lemma rpow_two_thirds_pos {n : ℕ} (hn : 1 ≤ n) :
    0 < (n : ℝ) ^ ((2 : ℝ) / 3) :=
  Real.rpow_pos_of_pos (Nat.cast_pos.mpr hn) _

private lemma rpow_two_thirds_le_two_mul {a b : ℕ} (hab : (a : ℝ) ≤ 2 * (b : ℝ)) :
    (a : ℝ) ^ ((2 : ℝ) / 3) ≤ 2 * (b : ℝ) ^ ((2 : ℝ) / 3) := by
  have h1 := Real.rpow_le_rpow (Nat.cast_nonneg a) hab (by norm_num : (0 : ℝ) ≤ 2 / 3)
  have h2 : (2 : ℝ) ^ ((2 : ℝ) / 3) ≤ 2 :=
    (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)).trans_eq (Real.rpow_one 2)
  rw [Real.mul_rpow (by norm_num) (Nat.cast_nonneg _)] at h1
  nlinarith [Real.rpow_nonneg (Nat.cast_nonneg (α := ℝ) b) ((2 : ℝ) / 3)]

/-- **Theorem 2.3 (single good pin, two-set form, `dpTree3arxiv.tex` lines 151–173)**:
given `C_rad > 0`, there exist `c > 0` and `N₀ : ℕ` such that for any finite sets `E, F ⊆ ℝ²`
with `|E| = |F| ≥ N₀` and at most `C_rad * |E|^(2/3)` points of `E` on every line through the
origin, there is a point `x ∈ E` satisfying `|pinnedDotProducts x F| ≥ c * |E|^(2/3)`. -/
theorem exists_good_pin_two_sets {C_rad : ℝ} (hC : 0 < C_rad) :
    ∃ (c : ℝ) (N₀ : ℕ), 0 < c ∧ ∀ (E F : Finset (EuclideanSpace ℝ (Fin 2))),
      N₀ ≤ E.card → E.card = F.card →
      (∀ ℓ : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)),
        IsLineThroughOrigin ℓ →
          ((by classical exact (E.filter (· ∈ ℓ)).card : ℕ) : ℝ) ≤
            C_rad * (E.card : ℝ) ^ ((2 : ℝ) / 3)) →
      ∃ x ∈ E, c * (E.card : ℝ) ^ ((2 : ℝ) / 3) ≤ ((pinnedDotProducts x F).card : ℝ) := by
  let c : ℝ := min (1 / 4) (1 / (32 * Real.sqrt C_rad))
  let N₀ : ℕ := ⌈(10 * C_rad) ^ (3 : ℕ)⌉₊ + ⌈(1 / C_rad) ^ (3 : ℕ)⌉₊ + 8
  refine ⟨c, N₀, lt_min (by norm_num) (by positivity), fun E F hn_ge hEF hrad ↦ ?_⟩
  classical
  set n : ℕ := E.card
  have hn1 : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  let E₀ : Finset E2 := E.erase 0
  let F₀ : Finset E2 := F.erase 0
  have hE₀_card : n - 1 ≤ E₀.card := Finset.pred_card_le_card_erase
  have hF₀_card : n - 1 ≤ F₀.card := hEF ▸ Finset.pred_card_le_card_erase
  have hE₀_le : E₀.card ≤ n := Finset.card_erase_le
  have hF₀_le : F₀.card ≤ n := hEF ▸ Finset.card_erase_le
  let t : ℕ := E₀.sup fun p ↦ (pinnedDotProducts p F₀).card
  obtain ⟨p_star, hp_star_mem, hp_star_eq⟩ := Finset.exists_mem_eq_sup E₀
    (Finset.card_pos.mp (by omega)) (fun p ↦ (pinnedDotProducts p F₀).card)
  have ht_le : ∀ p ∈ E₀, (pinnedDotProducts p F₀).card ≤ t :=
    fun p hp ↦ Finset.le_sup (f := fun p ↦ (pinnedDotProducts p F₀).card) hp
  have hp_star_F : t ≤ (pinnedDotProducts p_star F).card := by
    change (E₀.sup fun p ↦ (pinnedDotProducts p F₀).card) ≤ _
    rw [hp_star_eq]
    exact Finset.card_le_card (pinnedDotProducts_mono p_star (Finset.erase_subset _ _))
  refine ⟨p_star, Finset.erase_subset _ _ hp_star_mem, ?_⟩
  by_cases hbig_t : n ≤ 4 * t
  · have ht_real : (n : ℝ) ≤ 4 * (t : ℝ) := by exact_mod_cast hbig_t
    have hpF_real : (t : ℝ) ≤ ((pinnedDotProducts p_star F).card : ℝ) := by exact_mod_cast hp_star_F
    nlinarith [rpow_two_thirds_le_self hn1, min_le_left (1 / 4 : ℝ) (1 / (32 * Real.sqrt C_rad)),
      rpow_two_thirds_pos hn1]
  · push Not at hbig_t
    have hE0_nz : ∀ p ∈ E₀, p ≠ 0 := fun p hp ↦ (Finset.mem_erase.mp hp).1
    let ends := dotEdgeEnds (E₀ := E₀) (F₀ := F₀) hE0_nz
    let e : ℕ := Nat.card (DotEdge E₀ F₀)
    let v : ℕ := Nat.card ↥F₀
    have hv_eq : v = F₀.card := by dsimp only [v]; rw [Nat.card_eq_fintype_card, Fintype.card_coe]
    have he_ge_nat : (n - 1) ^ 2 ≤ e + n * t := by
      have := ncard_dotEdge_add_ge hE0_nz ht_le
      have : (n - 1) ^ 2 ≤ E₀.card * F₀.card := by nlinarith
      have : E₀.card * t ≤ n * t := Nat.mul_le_mul_right t hE₀_le
      omega
    have he_ge_real : (1 / 2 : ℝ) * (n : ℝ) ^ 2 ≤ (e : ℝ) := by
      have h1 : (((n - 1) ^ 2 : ℕ) : ℝ) ≤ ((e + n * t : ℕ) : ℝ) := by exact_mod_cast he_ge_nat
      have hn_sub : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by rw [Nat.cast_sub hn1, Nat.cast_one]
      have ht_lt : 4 * (t : ℝ) < (n : ℝ) := by exact_mod_cast hbig_t
      have hn_ge8 : (8 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 8 ≤ n)
      push_cast at h1; rw [hn_sub] at h1; nlinarith
    let M : ℕ := ⌊C_rad * (n : ℝ) ^ ((2 : ℝ) / 3)⌋₊
    have hM_real : (M : ℝ) ≤ C_rad * (n : ℝ) ^ ((2 : ℝ) / 3) := Nat.floor_le (by positivity)
    have hmult_le : maxEdgeMultiplicity ends ≤ M := by
      refine maxEdgeMultiplicity_dotEdgeEnds_le hE0_nz fun ℓ hℓ ↦ ?_
      rw [Nat.le_floor_iff (by positivity)]
      exact (Nat.cast_le.mpr (Finset.card_le_card
        (Finset.filter_subset_filter _ (Finset.erase_subset _ _)))).trans (hrad ℓ hℓ)
    have hn_ge_real : ((⌈(10 * C_rad) ^ (3 : ℕ)⌉₊ + ⌈(1 / C_rad) ^ (3 : ℕ)⌉₊ + 8 : ℕ) : ℝ) ≤
        (n : ℝ) := by exact_mod_cast hn_ge
    push_cast at hn_ge_real
    have h_cbrt_gt : ∀ {x : ℝ}, 0 ≤ x → x ^ (3 : ℕ) < (n : ℝ) → x < (n : ℝ) ^ ((1 : ℝ) / 3) := by
      intro x hx hlt; by_contra hle; push Not at hle
      have hcube := pow_le_pow_left₀ (Real.rpow_nonneg hn_pos.le _) hle 3
      rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le] at hcube; norm_num at hcube; linarith
    have h10 : 10 * C_rad < (n : ℝ) ^ ((1 : ℝ) / 3) := h_cbrt_gt (by positivity) (by
      linarith [Nat.le_ceil ((10 * C_rad) ^ (3 : ℕ)),
        Nat.cast_nonneg (α := ℝ) ⌈(1 / C_rad) ^ (3 : ℕ)⌉₊])
    have hv_le : (v : ℝ) ≤ (n : ℝ) := by rw [hv_eq]; exact_mod_cast hF₀_le
    have h5mv_lt : 5 * M * v < e := by
      have h5mv_real : ((5 * M * v : ℕ) : ℝ) < (e : ℝ) := by
        push_cast
        have hM_nn : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg _
        have h2_eq : (n : ℝ) ^ ((2 : ℝ) / 3) * (n : ℝ) * (n : ℝ) ^ ((1 : ℝ) / 3) = (n : ℝ) ^ 2 := by
          conv_lhs => lhs; rhs; rw [← Real.rpow_one (n : ℝ)]
          rw [← Real.rpow_add hn_pos, ← Real.rpow_add hn_pos, ← Real.rpow_natCast]; norm_num
        have h23_pos : 0 < (n : ℝ) ^ ((2 : ℝ) / 3) * (n : ℝ) := by positivity
        calc 5 * (M : ℝ) * (v : ℝ)
            ≤ 5 * (C_rad * (n : ℝ) ^ ((2 : ℝ) / 3)) * (n : ℝ) := by gcongr
          _ = (1 / 2 : ℝ) * ((10 * C_rad) * ((n : ℝ) ^ ((2 : ℝ) / 3) * (n : ℝ))) := by ring
          _ < (1 / 2 : ℝ) * ((n : ℝ) ^ ((1 : ℝ) / 3) * ((n : ℝ) ^ ((2 : ℝ) / 3) * (n : ℝ))) := by
              gcongr
          _ = (1 / 2 : ℝ) * (n : ℝ) ^ 2 := by rw [mul_comm ((n : ℝ) ^ ((1 : ℝ) / 3)), h2_eq]
          _ ≤ (e : ℝ) := he_ge_real
      exact_mod_cast h5mv_real
    have hcr_lb := div_le_multigraphCrossingNumber_of_gt_five_mul
      (dotEdgeEnds_not_isDiag hE0_nz) hmult_le h5mv_lt
    have hcr_ub : (multigraphCrossingNumber ends : ℝ) ≤ (n : ℝ) ^ 2 * (t : ℝ) ^ 2 := by
      have h1 : (multigraphCrossingNumber ends : ℝ) ≤ (((E₀.card * t) ^ 2 : ℕ) : ℝ) := by
        exact_mod_cast multigraphCrossingNumber_dotEdgeEnds_le hE0_nz ht_le
      push_cast at h1; have hE₀_real : (E₀.card : ℝ) ≤ (n : ℝ) := by exact_mod_cast hE₀_le
      calc (multigraphCrossingNumber ends : ℝ)
          ≤ ((E₀.card : ℝ) * (t : ℝ)) ^ 2 := h1
        _ ≤ ((n : ℝ) * (t : ℝ)) ^ 2 := by gcongr
        _ = (n : ℝ) ^ 2 * (t : ℝ) ^ 2 := by ring
    have hM_pos : 0 < (M : ℝ) := by
      have hinv : 1 / C_rad < (n : ℝ) ^ ((1 : ℝ) / 3) := h_cbrt_gt (by positivity) (by
        linarith [Nat.le_ceil ((1 / C_rad) ^ (3 : ℕ)),
          Nat.cast_nonneg (α := ℝ) ⌈(10 * C_rad) ^ (3 : ℕ)⌉₊])
      have h13_le : (n : ℝ) ^ ((1 : ℝ) / 3) ≤ (n : ℝ) ^ ((2 : ℝ) / 3) :=
        Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn1) (by norm_num)
      have hge1 : 1 ≤ C_rad * (n : ℝ) ^ ((2 : ℝ) / 3) :=
        (by field_simp : (1 : ℝ) = C_rad * (1 / C_rad)).trans_le (by gcongr; linarith)
      exact Nat.cast_pos.mpr ((Nat.le_floor_iff (by positivity)).mpr (by exact_mod_cast hge1))
    have hv_pos : 0 < (v : ℝ) := by rw [hv_eq]; exact Nat.cast_pos.mpr (by omega)
    have hdenom_le : (M : ℝ) * (v : ℝ) ^ 2 ≤ C_rad * (n : ℝ) ^ ((8 : ℝ) / 3) := by
      have h83 : (n : ℝ) ^ ((2 : ℝ) / 3) * (n : ℝ) ^ 2 = (n : ℝ) ^ ((8 : ℝ) / 3) := by
        rw [← Real.rpow_natCast, ← Real.rpow_add hn_pos]; norm_num
      calc (M : ℝ) * (v : ℝ) ^ 2 ≤ (C_rad * (n : ℝ) ^ ((2 : ℝ) / 3)) * (n : ℝ) ^ 2 := by gcongr
        _ = C_rad * (n : ℝ) ^ ((8 : ℝ) / 3) := by rw [mul_assoc, h83]
    have hdiv_ge : (1 / (512 * C_rad)) * (n : ℝ) ^ ((10 : ℝ) / 3) ≤
        (1 / 64 : ℝ) * (e : ℝ) ^ 3 / ((M : ℝ) * (v : ℝ) ^ 2) := by
      have h6_eq : (n : ℝ) ^ 6 = (n : ℝ) ^ ((10 : ℝ) / 3) * (n : ℝ) ^ ((8 : ℝ) / 3) := by
        rw [← Real.rpow_natCast, ← Real.rpow_add hn_pos]; norm_num
      have hnum_ge : (1 / 8 : ℝ) * (n : ℝ) ^ 6 ≤ (e : ℝ) ^ 3 :=
        (by ring : (1 / 8 : ℝ) * (n : ℝ) ^ 6 = ((1 / 2 : ℝ) * (n : ℝ) ^ 2) ^ 3).trans_le
          (pow_le_pow_left₀ (by positivity) he_ge_real 3)
      rw [le_div_iff₀ (by positivity)]
      calc (1 / (512 * C_rad)) * (n : ℝ) ^ ((10 : ℝ) / 3) * ((M : ℝ) * (v : ℝ) ^ 2)
          ≤ (1 / (512 * C_rad)) * (n : ℝ) ^ ((10 : ℝ) / 3) *
              (C_rad * (n : ℝ) ^ ((8 : ℝ) / 3)) := by gcongr
        _ = (1 / 64 : ℝ) * ((1 / 8 : ℝ) * (n : ℝ) ^ 6) := by rw [h6_eq]; field_simp; norm_num
        _ ≤ (1 / 64 : ℝ) * (e : ℝ) ^ 3 := by gcongr
    have hsq_le : (1 / (512 * C_rad)) * (n : ℝ) ^ ((4 : ℝ) / 3) ≤ (t : ℝ) ^ 2 := by
      have h10_eq : (n : ℝ) ^ ((10 : ℝ) / 3) = (n : ℝ) ^ 2 * (n : ℝ) ^ ((4 : ℝ) / 3) := by
        rw [← Real.rpow_natCast, ← Real.rpow_add hn_pos]; norm_num
      have hcomb := hdiv_ge.trans (hcr_lb.trans hcr_ub); rw [h10_eq] at hcomb
      have hn2_pos : 0 < (n : ℝ) ^ 2 := sq_pos_of_pos hn_pos; nlinarith
    have hc_sq : c ^ 2 ≤ 1 / (512 * C_rad) := by
      have hc2 := pow_le_pow_left₀ (by positivity)
        (min_le_right _ _ : c ≤ 1 / (32 * Real.sqrt C_rad)) 2
      have h1024 : (1 / (32 * Real.sqrt C_rad)) ^ 2 = 1 / (1024 * C_rad) := by
        rw [one_div, inv_pow, mul_pow, Real.sq_sqrt hC.le]; ring
      linarith [show (1 : ℝ) / (1024 * C_rad) ≤ 1 / (512 * C_rad) by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith]
    have hgoal_sq : (c * (n : ℝ) ^ ((2 : ℝ) / 3)) ^ 2 ≤ (t : ℝ) ^ 2 := by
      rw [mul_pow, show ((n : ℝ) ^ ((2 : ℝ) / 3)) ^ 2 = (n : ℝ) ^ ((4 : ℝ) / 3) by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]; norm_num]
      exact (mul_le_mul_of_nonneg_right hc_sq (Real.rpow_nonneg hn_pos.le _)).trans hsq_le
    have hgoal_le_t : c * (n : ℝ) ^ ((2 : ℝ) / 3) ≤ (t : ℝ) := by
      have habs := abs_le_of_sq_le_sq' hgoal_sq (Nat.cast_nonneg _)
      linarith [abs_of_nonneg (show 0 ≤ c * (n : ℝ) ^ ((2 : ℝ) / 3) by positivity)]
    exact hgoal_le_t.trans (by exact_mod_cast hp_star_F)

/-- **Theorem 2.3 (two-set subset version, `dpTree3arxiv.tex` lines 135–137, 173)**:
given `C_rad > 0`, there exist `c > 0` and `N₀ : ℕ` such that for any finite sets `E, F ⊆ ℝ²`
with `|E| = |F| ≥ N₀` and at most `C_rad * |E|^(2/3)` points of `E` on every line through the
origin, there is a subset `E' ⊆ E` with `|E| ≤ 2 * |E'|` such that every `x ∈ E'` satisfies
`|pinnedDotProducts x F| ≥ c * |E|^(2/3)`. -/
theorem exists_subset_card_pinnedDotProducts_ge_two_sets {C_rad : ℝ} (hC : 0 < C_rad) :
    ∃ (c : ℝ) (N₀ : ℕ), 0 < c ∧ ∀ (E F : Finset (EuclideanSpace ℝ (Fin 2))),
      N₀ ≤ E.card → E.card = F.card →
      (∀ ℓ : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)),
        IsLineThroughOrigin ℓ →
          ((by classical exact (E.filter (· ∈ ℓ)).card : ℕ) : ℝ) ≤
            C_rad * (E.card : ℝ) ^ ((2 : ℝ) / 3)) →
      ∃ E' ⊆ E, E.card ≤ 2 * E'.card ∧
        ∀ x ∈ E', c * (E.card : ℝ) ^ ((2 : ℝ) / 3) ≤ ((pinnedDotProducts x F).card : ℝ) := by
  obtain ⟨c₁, N₁, hc₁, hpin⟩ := exists_good_pin_two_sets (C_rad := 2 * C_rad) (by positivity)
  refine ⟨c₁ / 2, 2 * N₁ + 2, half_pos hc₁, fun E F hn_ge hEF hrad ↦ ?_⟩
  classical
  set n : ℕ := E.card
  suffices hstep : ∀ k : ℕ, k ≤ (n + 1) / 2 →
      ∃ E_good E_rem F_rem : Finset E2,
        E_good ⊆ E ∧ E_rem ⊆ E ∧ F_rem ⊆ F ∧ Disjoint E_good E_rem ∧
          E_good.card = k ∧ E_rem.card = n - k ∧ F_rem.card = n - k ∧
          ∀ x ∈ E_good, (c₁ / 2) * (n : ℝ) ^ ((2 : ℝ) / 3) ≤
            ((pinnedDotProducts x F).card : ℝ) by
    obtain ⟨E', _, _, hE'sub, _, _, _, hE'card, _, _, hgood⟩ := hstep ((n + 1) / 2) le_rfl
    exact ⟨E', hE'sub, by omega, hgood⟩
  intro k
  induction k with
  | zero =>
    exact fun _ ↦ ⟨∅, E, F, Finset.empty_subset _, Finset.Subset.refl _, Finset.Subset.refl _,
      Finset.disjoint_empty_left _, rfl, by simp [n], by simp [n, hEF], by simp⟩
  | succ k ih =>
    intro hk
    obtain ⟨E_good, E_rem, F_rem, hEg_sub, hEr_sub, hFr_sub, hdisj, hEg_c, hEr_c, hFr_c, hgood⟩ :=
      ih (Nat.le_of_succ_le hk)
    have hpow_cmp := rpow_two_thirds_le_two_mul
      (by exact_mod_cast (by omega : n ≤ 2 * E_rem.card))
    have hrad_rem : ∀ ℓ : AffineSubspace ℝ E2, IsLineThroughOrigin ℓ →
        ((by classical exact (E_rem.filter (· ∈ ℓ)).card : ℕ) : ℝ) ≤
          (2 * C_rad) * (E_rem.card : ℝ) ^ ((2 : ℝ) / 3) := fun ℓ hℓ ↦ by
      have hsub : ((by classical exact (E_rem.filter (· ∈ ℓ)).card : ℕ) : ℝ) ≤
          ((by classical exact (E.filter (· ∈ ℓ)).card : ℕ) : ℝ) := by
        classical exact_mod_cast Finset.card_le_card (Finset.filter_subset_filter _ hEr_sub)
      nlinarith [hrad ℓ hℓ]
    obtain ⟨x, hx_rem, hx_good⟩ := hpin E_rem F_rem (by omega) (by omega) hrad_rem
    obtain ⟨y, hy_rem⟩ := Finset.card_pos.mp (by omega : 0 < F_rem.card)
    refine ⟨insert x E_good, E_rem.erase x, F_rem.erase y,
      Finset.insert_subset (hEr_sub hx_rem) hEg_sub,
      (Finset.erase_subset _ _).trans hEr_sub, (Finset.erase_subset _ _).trans hFr_sub,
      Finset.disjoint_insert_left.mpr
        ⟨Finset.notMem_erase x E_rem, hdisj.mono_right (Finset.erase_subset _ _)⟩,
      by rw [Finset.card_insert_of_notMem fun h ↦ Finset.disjoint_left.mp hdisj h hx_rem, hEg_c],
      by rw [Finset.card_erase_of_mem hx_rem, hEr_c]; omega,
      by rw [Finset.card_erase_of_mem hy_rem, hFr_c]; omega, fun z hz ↦ ?_⟩
    rcases Finset.mem_insert.mp hz with rfl | hz'
    · have hmono : ((pinnedDotProducts z F_rem).card : ℝ) ≤ ((pinnedDotProducts z F).card : ℝ) := by
        exact_mod_cast Finset.card_le_card (pinnedDotProducts_mono z hFr_sub)
      nlinarith
    · exact hgood z hz'
end PinnedTwoSets

/-! ### 5. Single-Set Pinned Dot Product Theorem (Theorem 2.3, Part II) -/

section PinnedSingleSet

/-- **Theorem 2.3 (single good pin, single-set `E = F` case)**: there exist `c > 0` and `N₀ : ℕ`
such that every finite set `E ⊆ ℝ²` with `|E| ≥ N₀` contains a point `x ∈ E` satisfying
`|pinnedDotProducts x E| ≥ c * |E|^(2/3)`. -/
theorem exists_good_pin :
    ∃ (c : ℝ) (N₀ : ℕ), 0 < c ∧ ∀ (E : Finset (EuclideanSpace ℝ (Fin 2))), N₀ ≤ E.card →
      ∃ x ∈ E, c * (E.card : ℝ) ^ ((2 : ℝ) / 3) ≤ ((pinnedDotProducts x E).card : ℝ) := by
  obtain ⟨c₂, N₂, hc₂, htwo⟩ := exists_good_pin_two_sets (C_rad := 2) (by norm_num)
  refine ⟨min 1 (c₂ / 2), N₂ + 2, lt_min zero_lt_one (half_pos hc₂), fun E hn_ge ↦ ?_⟩
  classical
  set n : ℕ := E.card
  let E₀ : Finset E2 := E.erase 0
  have hE₀_sub : E₀ ⊆ E := Finset.erase_subset _ _
  have hE₀_card : n - 1 ≤ E₀.card := Finset.pred_card_le_card_erase
  by_cases hex : ∃ x ∈ E₀,
      (n : ℝ) ^ ((2 : ℝ) / 3) < ((E.filter (· ∈ radialLine (K := ℝ) x)).card : ℝ)
  · obtain ⟨x, hx, hgt⟩ := hex
    have hx_ne : x ≠ 0 := (Finset.mem_erase.mp hx).1
    have hline_le : ((E.filter (· ∈ radialLine (K := ℝ) x)).card : ℝ) ≤
        ((pinnedDotProducts x E).card : ℝ) := by
      exact_mod_cast card_filter_mem_line_le_card_pinnedDotProducts E
        (isLineThroughOrigin_radialLine hx_ne) (mem_radialLine_self x) hx_ne
    refine ⟨x, hE₀_sub hx, ?_⟩
    nlinarith [min_le_left (1 : ℝ) (c₂ / 2),
      Real.rpow_nonneg (Nat.cast_nonneg (α := ℝ) n) ((2 : ℝ) / 3)]
  · push Not at hex
    have hpow_cmp := rpow_two_thirds_le_two_mul (by exact_mod_cast (by omega : n ≤ 2 * E₀.card))
    have hrad : ∀ ℓ : AffineSubspace ℝ E2, IsLineThroughOrigin ℓ →
        ((by classical exact (E₀.filter (· ∈ ℓ)).card : ℕ) : ℝ) ≤
          2 * (E₀.card : ℝ) ^ ((2 : ℝ) / 3) := fun ℓ hℓ ↦ by
      by_cases h0 : (E₀.filter (· ∈ ℓ)).card = 0
      · rw [h0, Nat.cast_zero]; positivity
      · obtain ⟨x, hx⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero h0)
        obtain ⟨hx₀, hxℓ⟩ := Finset.mem_filter.mp hx
        have hx_ne : x ≠ 0 := (Finset.mem_erase.mp hx₀).1
        have hsub : ((E₀.filter (· ∈ ℓ)).card : ℝ) ≤
            ((E.filter (· ∈ radialLine (K := ℝ) x)).card : ℝ) := by
          rw [eq_radialLine_of_isLineThroughOrigin hℓ hxℓ hx_ne]
          exact_mod_cast Finset.card_le_card (Finset.filter_subset_filter _ hE₀_sub)
        linarith [hex x hx₀]
    obtain ⟨x, hx₀, hx_good⟩ := htwo E₀ E₀ (by omega) rfl hrad
    have hmono : ((pinnedDotProducts x E₀).card : ℝ) ≤ ((pinnedDotProducts x E).card : ℝ) := by
      exact_mod_cast Finset.card_le_card (pinnedDotProducts_mono x hE₀_sub)
    refine ⟨x, hE₀_sub hx₀, ?_⟩
    nlinarith [min_le_right (1 : ℝ) (c₂ / 2),
      Real.rpow_nonneg (Nat.cast_nonneg (α := ℝ) n) ((2 : ℝ) / 3)]

/-- **Theorem 2.3 (single-set `E = F` case without radial-line hypothesis, `dpTree3arxiv.tex`
lines 136–137, 166)**: there exist absolute constants `c > 0` and `N₀ : ℕ` such that for every
finite set `E ⊆ ℝ²` with `|E| ≥ N₀`, there is a subset `E' ⊆ E` with `|E| ≤ 2 * |E'|`
such that every `x ∈ E'` satisfies `|pinnedDotProducts x E| ≥ c * |E|^(2/3)`. -/
theorem exists_subset_card_pinnedDotProducts_ge :
    ∃ (c : ℝ) (N₀ : ℕ), 0 < c ∧ ∀ (E : Finset (EuclideanSpace ℝ (Fin 2))),
      N₀ ≤ E.card →
      ∃ E' ⊆ E, E.card ≤ 2 * E'.card ∧
        ∀ x ∈ E', c * (E.card : ℝ) ^ ((2 : ℝ) / 3) ≤ ((pinnedDotProducts x E).card : ℝ) := by
  obtain ⟨c₁, N₁, hc₁, hpin⟩ := exists_good_pin
  refine ⟨c₁ / 2, 2 * N₁ + 2, half_pos hc₁, fun E hn_ge ↦ ?_⟩
  classical
  set n : ℕ := E.card
  let P : E2 → Prop := fun x ↦
    (c₁ / 2) * (n : ℝ) ^ ((2 : ℝ) / 3) ≤ ((pinnedDotProducts x E).card : ℝ)
  let E' : Finset E2 := E.filter P
  let B : Finset E2 := E.filter fun x ↦ ¬ P x
  have hpart : E'.card + B.card = n := Finset.card_filter_add_card_filter_not _
  refine ⟨E', Finset.filter_subset _ _, ?_, fun x hx ↦ (Finset.mem_filter.mp hx).2⟩
  by_contra hlt
  have hpow_cmp := rpow_two_thirds_le_two_mul (by exact_mod_cast (by omega : n ≤ 2 * B.card))
  obtain ⟨x, hxB, hx_good⟩ := hpin B (by omega)
  have hmono : ((pinnedDotProducts x B).card : ℝ) ≤ ((pinnedDotProducts x E).card : ℝ) := by
    exact_mod_cast Finset.card_le_card (pinnedDotProducts_mono x (Finset.filter_subset _ _))
  exact (Finset.mem_filter.mp hxB).2 (by nlinarith)

end PinnedSingleSet
end Papers.arxiv_2409_09683
