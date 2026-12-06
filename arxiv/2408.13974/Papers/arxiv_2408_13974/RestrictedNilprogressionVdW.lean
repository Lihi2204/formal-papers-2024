module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sayan Goswami, "Restricted van der Waerden
   Theorem for Nilprogressions", arXiv:2408.13974, https://arxiv.org/abs/2408.13974, DOI:
   https://doi.org/10.37236/13512. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_13974.PolyShiftQuotient

import Papers.arxiv_2408_13974.SetPolyHalesJewett

import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
# Restricted van der Waerden Theorem for Nilprogressions for General Progression Lengths

This module proves Conjecture 1.2 (the restricted van der Waerden theorem for nilprogressions) of
Sayan Goswami, *"Restricted van der Waerden theorem for nilprogressions"* (`arXiv:2408.13974`),
across all progression lengths `k ≥ 1` and ranks `d ≥ 2`, under standard Lean axioms:

1. **Prime-base Spencer AP-avoiding subsets (`spencerPrime`, `spencerSet`)**: Choosing a prime
   `p ≥ k + 2`, the subset `spencerSet k : Set ℤ` of `(k + 1)!`-multiples of natural numbers whose
   base-`p` digits all lie in `{0, ..., k}` avoids every non-constant `(k + 2)`-term arithmetic
   progression in `ℤ` (`no_ap_spencerSet`).
2. **Shift homomorphisms and sparse subsets**: Defining `pairShiftOf` on `pairPolyShiftSubgroup d k`
   and using `quotDoubleShiftOf` on `pairPolyShiftQuotSubgroup d k`, the sparse subsets
   `spencerPairSubgroupSet d k` and `spencerQuotSubgroupSet d k` avoid all non-degenerate
   nilprogressions of length `k + 1` and rank `d`.
3. **Synchronized Set-Polynomial Hales--Jewett reduction**: Applying
   `exists_mono_addSetPolynomial_word` to the base-`p` shift-word encoding and `pairDeltaTrans`
   produces monochromatic non-degenerate nilprogressions of length `k` and rank `d` inside
   `spencerPairSubgroupSet d k` (for all `1 ≤ k, 2 ≤ d`) and `spencerQuotSubgroupSet d k`
   (for all `3 ≤ k, 2 ≤ d`).
4. **Main headline theorems**:
   - `restrictedNilprogressionVdW_succ` and `exists_exact_class_succ_restrictedNilprogressionVdW`:
     unconditional `RestrictedNilprogressionVdW (k + 1) k d` (exact class `k + 1`) for all
     `1 ≤ k` and `2 ≤ d` (covering the small-step repaired regime `k = 1, 2` and every `k ≥ 1`).
   - `restrictedNilprogressionVdW_literal` and
     `exists_exact_class_literal_restrictedNilprogressionVdW`: unconditional literal
     `RestrictedNilprogressionVdW k k d` (exact class `k`) for all `3 ≤ k` and `2 ≤ d`.
-/

public section

namespace Papers.arxiv_2408_13974

/-! ### 1. Prime-base Spencer set avoiding `(k + 2)`-term arithmetic progressions -/

section SpencerSet

/-- A prime `p ≥ k + 2` used as the radix for the `(k + 2)`-AP-free Spencer digit set. -/
noncomputable def spencerPrime (k : ℕ) : ℕ :=
  (Nat.exists_infinite_primes (k + 2)).choose

theorem spencerPrime_ge (k : ℕ) : k + 2 ≤ spencerPrime k :=
  (Nat.exists_infinite_primes (k + 2)).choose_spec.1

theorem spencerPrime_prime (k : ℕ) : Nat.Prime (spencerPrime k) :=
  (Nat.exists_infinite_primes (k + 2)).choose_spec.2

/-- A natural number `n` has base-`p` digits bounded by `k` if `(n / p ^ t) % p ≤ k` for every
position `t : ℕ`. -/
def HasBoundedBaseDigits (p k n : ℕ) : Prop :=
  ∀ t : ℕ, (n / p ^ t) % p ≤ k

private lemma sum_range_mul_pow_lt {p t : ℕ} (_hp : 1 ≤ p) (f : ℕ → ℕ)
    (hf : ∀ j < t, f j < p) :
    ∑ j ∈ Finset.range t, f j * p ^ j < p ^ t := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Finset.sum_range_succ]
    have hprev : ∑ j ∈ Finset.range t, f j * p ^ j < p ^ t :=
      ih (fun j hj ↦ hf j (Nat.lt_succ_of_lt hj))
    have hft : f t + 1 ≤ p := hf t (Nat.lt_succ_self t)
    calc (∑ j ∈ Finset.range t, f j * p ^ j) + f t * p ^ t
        < p ^ t + f t * p ^ t := Nat.add_lt_add_right hprev _
      _ = (f t + 1) * p ^ t := by ring
      _ ≤ p * p ^ t := Nat.mul_le_mul_right _ hft
      _ = p ^ (t + 1) := by ring

private lemma hasBoundedBaseDigits_sum {p k N : ℕ} (hpk : k + 2 ≤ p) (u : Fin N → Fin (k + 1)) :
    HasBoundedBaseDigits p k (∑ j : Fin N, (u j).1 * p ^ j.1) := by
  intro t
  have hp_pos : 0 < p := by omega
  have hpt_pos : 0 < p ^ t := pow_pos hp_pos t
  let S_lt := Finset.univ.filter (fun j : Fin N ↦ j.1 < t)
  let S_ge := Finset.univ.filter (fun j : Fin N ↦ t ≤ j.1)
  have hsplit : (∑ j : Fin N, (u j).1 * p ^ j.1) =
      (∑ j ∈ S_lt, (u j).1 * p ^ j.1) + p ^ t * (∑ j ∈ S_ge, (u j).1 * p ^ (j.1 - t)) := by
    have hpart : (∑ j : Fin N, (u j).1 * p ^ j.1) =
        (∑ j ∈ S_lt, (u j).1 * p ^ j.1) + ∑ j ∈ S_ge, (u j).1 * p ^ j.1 := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin N ↦ j.1 < t)]
      congr 1; refine Finset.sum_congr (by ext j; simp [S_ge]) fun _ _ ↦ rfl
    rw [hpart, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have htj : t ≤ j.1 := (Finset.mem_filter.mp hj).2
    rw [show p ^ j.1 = p ^ t * p ^ (j.1 - t) from by rw [← pow_add, Nat.add_sub_cancel' htj]]
    ring
  have hlow_lt : ∑ j ∈ S_lt, (u j).1 * p ^ j.1 < p ^ t := by
    let g : ℕ → ℕ := fun m ↦ if h : m < N then (u ⟨m, h⟩).1 else 0
    have hg : ∀ m < t, g m < p := fun m _ ↦ by
      dsimp only [g]; split_ifs with hm
      · exact lt_of_lt_of_le (u ⟨m, hm⟩).2 (by omega)
      · exact hp_pos
    calc ∑ j ∈ S_lt, (u j).1 * p ^ j.1
        = ∑ m ∈ S_lt.image Fin.val, g m * p ^ m := by
          rw [Finset.sum_image (fun _ _ _ _ h ↦ Fin.ext h)]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          simp [g, j.isLt]
      _ ≤ ∑ m ∈ Finset.range t, g m * p ^ m := by
          refine Finset.sum_le_sum_of_subset ?_
          intro m hm
          rcases Finset.mem_image.mp hm with ⟨j, hj, rfl⟩
          exact Finset.mem_range.mpr (Finset.mem_filter.mp hj).2
      _ < p ^ t := sum_range_mul_pow_lt (by omega) g hg
  rw [hsplit, Nat.add_mul_div_left _ _ hpt_pos, Nat.div_eq_of_lt hlow_lt, zero_add]
  by_cases htN : t < N
  · have ht_mem : ⟨t, htN⟩ ∈ S_ge := Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl⟩
    have hsplit_ge : (∑ j ∈ S_ge, (u j).1 * p ^ (j.1 - t)) =
        (u ⟨t, htN⟩).1 + p * ∑ j ∈ S_ge.erase ⟨t, htN⟩, (u j).1 * p ^ (j.1 - t - 1) := by
      rw [← Finset.add_sum_erase S_ge _ ht_mem, Finset.mul_sum]
      simp only [Nat.sub_self, pow_zero, mul_one]
      congr 1
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hne : j ≠ ⟨t, htN⟩ := (Finset.mem_erase.mp hj).1
      have hge : t ≤ j.1 := (Finset.mem_filter.mp (Finset.mem_erase.mp hj).2).2
      have hgt : 1 ≤ j.1 - t := by
        have hv : j.1 ≠ t := fun h ↦ hne (Fin.ext h)
        omega
      rw [show p ^ (j.1 - t) = p * p ^ (j.1 - t - 1) from by
        rw [← pow_succ', Nat.sub_add_cancel hgt]]
      ring
    rw [hsplit_ge, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (lt_of_lt_of_le (u ⟨t, htN⟩).2
      (by omega))]
    exact Nat.le_of_lt_succ (u ⟨t, htN⟩).2
  · have hS_ge_empty : S_ge = ∅ := by
      ext j
      simp only [S_ge, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
        iff_false, not_le]
      omega
    simp [hS_ge_empty]

private lemma exists_pow_mul_not_dvd {p d : ℕ} (hp : 2 ≤ p) (hd : 1 ≤ d) :
    ∃ t q : ℕ, 1 ≤ q ∧ ¬ p ∣ q ∧ d = p ^ t * q := by
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    by_cases hdvd : p ∣ d
    · rcases hdvd with ⟨d', rfl⟩
      have hd'_pos : 1 ≤ d' := by
        rcases Nat.eq_zero_or_pos d' with rfl | h
        · simp at hd
        · exact h
      have hd'_lt : d' < p * d' := by nlinarith
      obtain ⟨t, q, hq1, hqdvd, hdeq⟩ := ih d' hd'_lt hd'_pos
      refine ⟨t + 1, q, hq1, hqdvd, ?_⟩
      rw [hdeq, pow_succ']; ring
    · exact ⟨0, d, hd, hdvd, by simp⟩

private lemma no_ap_boundedBaseDigits (k a d : ℕ) (hd : 1 ≤ d)
    (hap : ∀ j : Fin (k + 2), HasBoundedBaseDigits (spencerPrime k) k (a + j.1 * d)) :
    False := by
  let p := spencerPrime k
  have hp_prime : Nat.Prime p := spencerPrime_prime k
  have hp_ge : k + 2 ≤ p := spencerPrime_ge k
  obtain ⟨t, q, _, hqdvd, rfl⟩ := exists_pow_mul_not_dvd (by omega : 2 ≤ p) hd
  have hpt_pos : 0 < p ^ t := pow_pos hp_prime.pos t
  let f : Fin (k + 2) → Fin (k + 1) := fun j ↦
    ⟨((a + j.1 * (p ^ t * q)) / p ^ t) % p,
      Nat.lt_succ_of_le (hap j t)⟩
  have hf_inj : Function.Injective f := by
    intro j₁ j₂ heq
    wlog hle : j₁.1 ≤ j₂.1 generalizing j₁ j₂
    · exact (this heq.symm (by omega)).symm
    have hmod : ((a + j₁.1 * (p ^ t * q)) / p ^ t) % p =
        ((a + j₂.1 * (p ^ t * q)) / p ^ t) % p := congrArg Fin.val heq
    have hdiv : ∀ j : Fin (k + 2),
        (a + j.1 * (p ^ t * q)) / p ^ t = a / p ^ t + j.1 * q := fun j ↦ by
      rw [show a + j.1 * (p ^ t * q) = a + p ^ t * (j.1 * q) from by ring]
      exact Nat.add_mul_div_left a (j.1 * q) hpt_pos
    rw [hdiv j₁, hdiv j₂] at hmod
    have hmn : a / p ^ t + j₁.1 * q ≤ a / p ^ t + j₂.1 * q :=
      Nat.add_le_add_left (Nat.mul_le_mul_right q hle) _
    have hdiv_le : (a / p ^ t + j₁.1 * q) / p ≤ (a / p ^ t + j₂.1 * q) / p :=
      Nat.div_le_div_right hmn
    have hmul_eq : (j₂.1 - j₁.1) * q = p * ((a / p ^ t + j₂.1 * q) / p -
        (a / p ^ t + j₁.1 * q) / p) := by
      have h1 := Nat.div_add_mod (a / p ^ t + j₁.1 * q) p
      have h2 := Nat.div_add_mod (a / p ^ t + j₂.1 * q) p
      rw [Nat.sub_mul]
      conv_lhs =>
        rw [← Nat.add_sub_add_left (a / p ^ t) (j₂.1 * q) (j₁.1 * q),
          ← h2, ← h1, hmod, Nat.add_sub_add_right, ← Nat.mul_sub_left_distrib]
    have hdvd_diff : p ∣ (j₂.1 - j₁.1) * q := ⟨_, hmul_eq⟩
    have hdvd_j : p ∣ j₂.1 - j₁.1 := (hp_prime.dvd_mul.mp hdvd_diff).resolve_right hqdvd
    have hj_lt : j₂.1 - j₁.1 < p := by omega
    have hj_zero : j₂.1 - j₁.1 = 0 := Nat.eq_zero_of_dvd_of_lt hdvd_j hj_lt
    exact Fin.ext (by omega)
  have hcard := Fintype.card_le_of_injective f hf_inj
  simp at hcard

/-- The prime-base Spencer subset `spencerSet k : Set ℤ`, consisting of `((k + 1)! : ℤ) * n`
for natural numbers `n` whose base-`(spencerPrime k)` digits are all at most `k`. -/
def spencerSet (k : ℕ) : Set ℤ :=
  { z : ℤ | ∃ n : ℕ, HasBoundedBaseDigits (spencerPrime k) k n ∧
    z = ((k + 1).factorial : ℤ) * (n : ℤ) }

theorem mem_spencerSet_sum {k N : ℕ} (u : Fin N → Fin (k + 1)) :
    ((k + 1).factorial : ℤ) * (∑ j : Fin N, ((u j).1 : ℤ) * (spencerPrime k : ℤ) ^ j.1) ∈
      spencerSet k := by
  refine ⟨∑ j : Fin N, (u j).1 * spencerPrime k ^ j.1,
    hasBoundedBaseDigits_sum (spencerPrime_ge k) u, ?_⟩
  push_cast; rfl

theorem no_ap_spencerSet (k : ℕ) {a d : ℤ} (hd : d ≠ 0)
    (hap : ∀ j : Fin (k + 2), a + (j.1 : ℤ) * d ∈ spencerSet k) :
    False := by
  have hfac_pos : (0 : ℤ) < ((k + 1).factorial : ℤ) :=
    Int.natCast_pos.mpr (Nat.factorial_pos (k + 1))
  have hfac_ne : ((k + 1).factorial : ℤ) ≠ 0 := ne_of_gt hfac_pos
  rcases lt_or_gt_of_ne hd with hd_neg | hd_pos
  · obtain ⟨n_top, _, htop⟩ := hap ⟨k + 1, by omega⟩
    let d' : ℤ := -d
    have hd'_pos : 0 < d' := by omega
    obtain ⟨n_prev, _, hprev⟩ := hap ⟨k, by omega⟩
    have hdiff : ((k + 1).factorial : ℤ) * ((n_prev : ℤ) - (n_top : ℤ)) = d' := by
      have h1 : a + ((k : ℤ) + 1) * d = ((k + 1).factorial : ℤ) * (n_top : ℤ) := by
        simpa [Nat.cast_add, Nat.cast_one] using htop
      have h2 : a + (k : ℤ) * d = ((k + 1).factorial : ℤ) * (n_prev : ℤ) := by
        simpa using hprev
      dsimp only [d']; linarith
    have hlt_n : n_top < n_prev := by
      by_contra hle
      have hnonpos : ((n_prev : ℤ) - (n_top : ℤ)) ≤ 0 := by omega
      have : ((k + 1).factorial : ℤ) * ((n_prev : ℤ) - (n_top : ℤ)) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hfac_pos.le hnonpos
      linarith
    let step : ℕ := n_prev - n_top
    have hstep1 : 1 ≤ step := by omega
    refine no_ap_boundedBaseDigits k n_top step hstep1 fun j ↦ ?_
    let j' : Fin (k + 2) := ⟨k + 1 - j.1, by omega⟩
    obtain ⟨nj, hnj_dig, hnj_eq⟩ := hap j'
    have hstep_eq : ((k + 1).factorial : ℤ) * (step : ℤ) = d' := by
      rw [show (step : ℤ) = (n_prev : ℤ) - (n_top : ℤ) by omega]; exact hdiff
    have heq_mul : ((k + 1).factorial : ℤ) * (nj : ℤ) =
        ((k + 1).factorial : ℤ) * ((n_top + j.1 * step : ℕ) : ℤ) := by
      calc ((k + 1).factorial : ℤ) * (nj : ℤ)
          = a + (j'.1 : ℤ) * d := hnj_eq.symm
        _ = (a + ((k + 1 : ℕ) : ℤ) * d) + (j.1 : ℤ) * d' := by
            dsimp only [j', d']
            rw [show ((k + 1 - j.1 : ℕ) : ℤ) = (k + 1 : ℤ) - (j.1 : ℤ) by omega]
            push_cast; ring
        _ = ((k + 1).factorial : ℤ) * (n_top : ℤ) +
              (j.1 : ℤ) * (((k + 1).factorial : ℤ) * (step : ℤ)) := by
            rw [← htop, hstep_eq]
        _ = ((k + 1).factorial : ℤ) * ((n_top + j.1 * step : ℕ) : ℤ) := by push_cast; ring
    have heq_n : nj = n_top + j.1 * step := Int.natCast_inj.mp (mul_left_cancel₀ hfac_ne heq_mul)
    rwa [← heq_n]
  · obtain ⟨n₀, _, h0⟩ := hap 0
    obtain ⟨n₁, _, h1⟩ := hap ⟨1, by omega⟩
    have hdiff : ((k + 1).factorial : ℤ) * ((n₁ : ℤ) - (n₀ : ℤ)) = d := by
      have h0' : a = ((k + 1).factorial : ℤ) * (n₀ : ℤ) := by simpa using h0
      have h1' : a + d = ((k + 1).factorial : ℤ) * (n₁ : ℤ) := by simpa using h1
      linarith
    have hlt_n : n₀ < n₁ := by
      by_contra hle
      have hnonpos : ((n₁ : ℤ) - (n₀ : ℤ)) ≤ 0 := by omega
      have : ((k + 1).factorial : ℤ) * ((n₁ : ℤ) - (n₀ : ℤ)) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hfac_pos.le hnonpos
      linarith
    let step : ℕ := n₁ - n₀
    have hstep1 : 1 ≤ step := by omega
    refine no_ap_boundedBaseDigits k n₀ step hstep1 fun j ↦ ?_
    obtain ⟨nj, hnj_dig, hnj_eq⟩ := hap j
    have hstep_eq : ((k + 1).factorial : ℤ) * (step : ℤ) = d := by
      rw [show (step : ℤ) = (n₁ : ℤ) - (n₀ : ℤ) by omega]; exact hdiff
    have heq_mul : ((k + 1).factorial : ℤ) * (nj : ℤ) =
        ((k + 1).factorial : ℤ) * ((n₀ + j.1 * step : ℕ) : ℤ) := by
      calc ((k + 1).factorial : ℤ) * (nj : ℤ)
          = a + (j.1 : ℤ) * d := hnj_eq.symm
        _ = ((k + 1).factorial : ℤ) * (n₀ : ℤ) +
              (j.1 : ℤ) * (((k + 1).factorial : ℤ) * (step : ℤ)) := by
            rw [← h0, hstep_eq]; simp
        _ = ((k + 1).factorial : ℤ) * ((n₀ + j.1 * step : ℕ) : ℤ) := by push_cast; ring
    have heq_n : nj = n₀ + j.1 * step := Int.natCast_inj.mp (mul_left_cancel₀ hfac_ne heq_mul)
    rwa [← heq_n]

end SpencerSet

/-! ### 2. Shift homomorphisms and sparse AP-avoiding group subsets -/

section ShiftSparseSubsets

private lemma polyShiftSubgroup_exists_trans_shift_res {k : ℕ} (g : polyShiftSubgroup k) :
    ∃ q m, (g : Equiv.Perm (Polynomial ℤ)) = polyTrans q * polyShift m := by
  have hmem : (g : Equiv.Perm (Polynomial ℤ)) ∈ Subgroup.closure (Set.range (polyShiftGen k)) := by
    rw [← polyShiftSubgroup_def]
    exact g.2
  refine Subgroup.closure_induction
    (p := fun f _ ↦ ∃ q m, f = polyTrans q * polyShift m) ?_ ?_ ?_ ?_ hmem
  · rintro _ ⟨i, rfl⟩
    fin_cases i
    · exact ⟨Polynomial.X ^ k, 0, by simp [polyShiftGen_zero, polyAddXPow_def]⟩
    · exact ⟨0, 1, by simp [polyShiftGen_one, polyShiftOne_def]⟩
  · exact ⟨0, 0, by simp⟩
  · rintro _ _ _ _ ⟨q₁, m₁, rfl⟩ ⟨q₂, m₂, rfl⟩
    refine ⟨q₁ + q₂.comp (Polynomial.X + Polynomial.C m₁), m₁ + m₂, ?_⟩
    ext1 P
    simp only [Equiv.Perm.coe_mul, Function.comp_apply, polyShift_apply, polyTrans_apply,
      Polynomial.add_comp, Polynomial.comp_assoc, Polynomial.X_comp, Polynomial.C_comp, map_add]
    rw [add_assoc Polynomial.X (Polynomial.C m₁) (Polynomial.C m₂),
      add_comm (Polynomial.C m₁) (Polynomial.C m₂), ← add_assoc,
      add_assoc Polynomial.X (Polynomial.C m₂) (Polynomial.C m₁)]
    ring
  · rintro _ _ ⟨q, m, rfl⟩
    refine ⟨(-q).comp (Polynomial.X + Polynomial.C (-m)), -m, ?_⟩
    refine inv_eq_of_mul_eq_one_left ?_
    ext1 P
    simp only [Equiv.Perm.coe_mul, Equiv.Perm.coe_one, id_eq, Function.comp_apply,
      polyShift_apply, polyTrans_apply, Polynomial.add_comp, Polynomial.comp_assoc,
      Polynomial.X_comp, Polynomial.C_comp, Polynomial.neg_comp]
    rw [add_assoc Polynomial.X (Polynomial.C (-m)) (Polynomial.C m),
      ← map_add Polynomial.C (-m) m, neg_add_cancel, map_zero, add_zero, Polynomial.comp_X]
    ring

/-- Additive-shift extraction homomorphism `polyShiftSubgroup k →* Multiplicative ℤ`, sending
`polyTrans q * polyShift m` to `m`. -/
noncomputable def rankTwoShiftHom (k : ℕ) : polyShiftSubgroup k →* Multiplicative ℤ where
  toFun g := Multiplicative.ofAdd (((g : Equiv.Perm (Polynomial ℤ)) Polynomial.X - g.1 0).coeff 0)
  map_one' := by simp
  map_mul' g₁ g₂ := by
    rcases polyShiftSubgroup_exists_trans_shift_res g₁ with ⟨q₁, m₁, hg₁⟩
    rcases polyShiftSubgroup_exists_trans_shift_res g₂ with ⟨q₂, m₂, hg₂⟩
    have e1 : ((g₁ : Equiv.Perm (Polynomial ℤ)) Polynomial.X - g₁.1 0).coeff 0 = m₁ := by
      rw [hg₁]
      simp [polyTrans_apply, polyShift_apply]
    have e2 : ((g₂ : Equiv.Perm (Polynomial ℤ)) Polynomial.X - g₂.1 0).coeff 0 = m₂ := by
      rw [hg₂]
      simp [polyTrans_apply, polyShift_apply]
    have e12 : (((g₁ * g₂ : polyShiftSubgroup k) : Equiv.Perm (Polynomial ℤ)) Polynomial.X -
        (g₁ * g₂ : polyShiftSubgroup k).1 0).coeff 0 = m₁ + m₂ := by
      rw [Subgroup.coe_mul, hg₁, hg₂]
      simp [polyTrans_apply, polyShift_apply, Polynomial.add_comp]
    change Multiplicative.ofAdd _ = Multiplicative.ofAdd _ * Multiplicative.ofAdd _
    rw [e12, e1, e2, ← ofAdd_add]

theorem rankTwoShiftHom_eq_ofAdd {k : ℕ} {g : polyShiftSubgroup k} {q : Polynomial ℤ} {m : ℤ}
    (hg : (g : Equiv.Perm (Polynomial ℤ)) = polyTrans q * polyShift m) :
    rankTwoShiftHom k g = Multiplicative.ofAdd m := by
  simp [rankTwoShiftHom, hg, polyTrans_apply, polyShift_apply]

private lemma commute_polyShiftSubgroup_of_shift_eq_one {k : ℕ} {g₁ g₂ : polyShiftSubgroup k}
    (hg₁ : rankTwoShiftHom k g₁ = 1) (hg₂ : rankTwoShiftHom k g₂ = 1) :
    g₁ * g₂ = g₂ * g₁ := by
  have exists_trans : ∀ g : polyShiftSubgroup k, rankTwoShiftHom k g = 1 →
      ∃ q : Polynomial ℤ, (g : Equiv.Perm (Polynomial ℤ)) = polyTrans q := by
    intro g hg
    rcases polyShiftSubgroup_exists_trans_shift_res g with ⟨q, m, hqm⟩
    have hm := congrArg Multiplicative.toAdd ((rankTwoShiftHom_eq_ofAdd hqm).symm.trans hg)
    simp only [toAdd_ofAdd, toAdd_one] at hm
    exact ⟨q, by rw [hqm, hm, polyShift_zero, mul_one]⟩
  rcases exists_trans g₁ hg₁ with ⟨q₁, hq₁⟩
  rcases exists_trans g₂ hg₂ with ⟨q₂, hq₂⟩
  apply Subtype.ext
  rw [Subgroup.coe_mul, Subgroup.coe_mul, hq₁, hq₂]
  exact polyTrans_comm q₁ q₂

/-- Coordinatewise shift homomorphism on `pairPolyShiftSubgroup d k`. -/
noncomputable def pairShiftOf (d k : ℕ) (p : OrderedPair d) :
    pairPolyShiftSubgroup d k →* Multiplicative ℤ :=
  (rankTwoShiftHom k).comp (pairCoordHom d k p)

/-- Sparse Spencer subset of `pairPolyShiftSubgroup d k` avoiding length-`(k + 1)`
non-degenerate nilprogressions of rank `d`. -/
def spencerPairSubgroupSet (d k : ℕ) : Set (pairPolyShiftSubgroup d k) :=
  { g | ∀ p : OrderedPair d, Multiplicative.toAdd (pairShiftOf d k p g) ∈ spencerSet k }

theorem spencerPairSubgroupSet_avoid {d k : ℕ} (hd : 2 ≤ d) (s : ℕ)
    (A : Finset (pairPolyShiftSubgroup d k)) (hAV : (A : Set (pairPolyShiftSubgroup d k)) ⊆
      spencerPairSubgroupSet d k) :
    ¬ IsNondegNilprogression s (k + 1) d (pairPolyShiftSubgroup d k) A := by
  intro hA
  obtain ⟨_, _, x, a, rfl, hinj⟩ := isNondegNilprogression_iff_exists_injOn.mp hA
  by_cases hzero : ∀ (r : Fin d) (p : OrderedPair d), pairShiftOf d k p (x r) = 1
  · have hcomm : x ⟨0, by omega⟩ * x ⟨1, by omega⟩ = x ⟨1, by omega⟩ * x ⟨0, by omega⟩ := by
      apply pairCoordHom_injective d k
      ext1 p
      dsimp only
      rw [map_mul, map_mul]
      exact commute_polyShiftSubgroup_of_shift_eq_one (hzero _ p) (hzero _ p)
    let w₁ : List (Fin d) := [⟨0, by omega⟩, ⟨1, by omega⟩]
    let w₂ : List (Fin d) := [⟨1, by omega⟩, ⟨0, by omega⟩]
    have hw₁ : w₁ ∈ boundedWords d (k + 2) := by
      rw [mem_boundedWords]; intro r
      have hr : w₁.count r ≤ 1 := by
        dsimp only [w₁]; simp only [List.count_cons, List.count_nil, zero_add]
        by_cases h0 : (⟨0, by omega⟩ : Fin d) = r <;> by_cases h1 : (⟨1, by omega⟩ : Fin d) = r
        · exfalso; have := congrArg Fin.val (h0.trans h1.symm); simp at this
        · simp [h0, h1]
        · simp [h0, h1]
        · simp [h0, h1]
      omega
    have hw₂ : w₂ ∈ boundedWords d (k + 2) := by
      rw [mem_boundedWords]; intro r
      have hr : w₂.count r ≤ 1 := by
        dsimp only [w₂]; simp only [List.count_cons, List.count_nil, zero_add]
        by_cases h0 : (⟨0, by omega⟩ : Fin d) = r <;> by_cases h1 : (⟨1, by omega⟩ : Fin d) = r
        · exfalso; have := congrArg Fin.val (h0.trans h1.symm); simp at this
        · simp [h0, h1]
        · simp [h0, h1]
        · simp [h0, h1]
      omega
    have hev : evalWord x w₁ = evalWord x w₂ := by
      simp [w₁, w₂, evalWord_cons, evalWord_nil, hcomm]
    have hne : w₁ ≠ w₂ := by
      intro h
      have h0 := congrArg (fun l : List (Fin d) ↦ l[0]?) h
      simp [w₁, w₂] at h0
    exact hne (hinj hw₁ hw₂ hev)
  · push Not at hzero
    rcases hzero with ⟨r₀, p, hr₀⟩
    let step : ℤ := Multiplicative.toAdd (pairShiftOf d k p (x r₀))
    let base : ℤ := Multiplicative.toAdd (pairShiftOf d k p a)
    have hstep : step ≠ 0 := by
      intro h
      exact hr₀ (by simpa [step] using congrArg Multiplicative.ofAdd h)
    refine no_ap_spencerSet k hstep (a := base) fun j ↦ ?_
    let w : List (Fin d) := List.replicate j.1 r₀
    have hw : w ∈ boundedWords d (k + 2) := by
      rw [mem_boundedWords]; intro r
      rw [List.count_replicate]
      split_ifs <;> omega
    have hmem : evalWord x w * a ∈ spencerPairSubgroupSet d k :=
      hAV (mem_nilprogression.mpr ⟨w, hw, rfl⟩)
    have hp := hmem p
    have hmap : pairShiftOf d k p (evalWord x w * a) =
        Multiplicative.ofAdd (base + (j.1 : ℤ) * step) := by
      rw [map_mul, map_evalWord, show w = List.replicate j.1 r₀ from rfl]
      clear hw hmem hp
      induction j.1 with
      | zero => simp [base]
      | succ n ih =>
        rw [List.replicate_succ, evalWord_cons]
        rw [mul_assoc, ih]
        change Multiplicative.ofAdd step * Multiplicative.ofAdd (base + (n : ℤ) * step) = _
        rw [← ofAdd_add]
        congr 1; push_cast; ring
    simpa [hmap] using hp

/-- Sparse Spencer subset of `pairPolyShiftQuotSubgroup d k` avoiding length-`(k + 1)`
non-degenerate nilprogressions of rank `d`. -/
def spencerQuotSubgroupSet (d k : ℕ) : Set (pairPolyShiftQuotSubgroup d k) :=
  { g | ∀ p : OrderedPair d, ∃ z ∈ spencerSet k,
    Multiplicative.toAdd (quotDoubleShiftOf d k p g) = 2 * z }

theorem spencerQuotSubgroupSet_avoid {d k : ℕ} (hd : 2 ≤ d) (s : ℕ)
    (A : Finset (pairPolyShiftQuotSubgroup d k)) (hAV : (A : Set (pairPolyShiftQuotSubgroup d k)) ⊆
      spencerQuotSubgroupSet d k) :
    ¬ IsNondegNilprogression s (k + 1) d (pairPolyShiftQuotSubgroup d k) A := by
  intro hA
  obtain ⟨_, _, x, a, rfl, hinj⟩ := isNondegNilprogression_iff_exists_injOn.mp hA
  by_cases hzero : ∀ (r : Fin d) (p : OrderedPair d), quotDoubleShiftOf d k p (x r) = 1
  · have hcomm : x ⟨0, by omega⟩ * x ⟨1, by omega⟩ = x ⟨1, by omega⟩ * x ⟨0, by omega⟩ := by
      apply pairQuotCoordHom_injective d k
      ext1 p
      dsimp only
      rw [map_mul, map_mul]
      exact commute_modConst_of_doubleShift_eq_one
        (by simpa [quotDoubleShiftOf_apply] using hzero _ p)
        (by simpa [quotDoubleShiftOf_apply] using hzero _ p)
    let w₁ : List (Fin d) := [⟨0, by omega⟩, ⟨1, by omega⟩]
    let w₂ : List (Fin d) := [⟨1, by omega⟩, ⟨0, by omega⟩]
    have hw₁ : w₁ ∈ boundedWords d (k + 2) := by
      rw [mem_boundedWords]; intro r
      have hr : w₁.count r ≤ 1 := by
        dsimp only [w₁]; simp only [List.count_cons, List.count_nil, zero_add]
        by_cases h0 : (⟨0, by omega⟩ : Fin d) = r <;> by_cases h1 : (⟨1, by omega⟩ : Fin d) = r
        · exfalso; have := congrArg Fin.val (h0.trans h1.symm); simp at this
        · simp [h0, h1]
        · simp [h0, h1]
        · simp [h0, h1]
      omega
    have hw₂ : w₂ ∈ boundedWords d (k + 2) := by
      rw [mem_boundedWords]; intro r
      have hr : w₂.count r ≤ 1 := by
        dsimp only [w₂]; simp only [List.count_cons, List.count_nil, zero_add]
        by_cases h0 : (⟨0, by omega⟩ : Fin d) = r <;> by_cases h1 : (⟨1, by omega⟩ : Fin d) = r
        · exfalso; have := congrArg Fin.val (h0.trans h1.symm); simp at this
        · simp [h0, h1]
        · simp [h0, h1]
        · simp [h0, h1]
      omega
    have hev : evalWord x w₁ = evalWord x w₂ := by
      simp [w₁, w₂, evalWord_cons, evalWord_nil, hcomm]
    have hne : w₁ ≠ w₂ := by
      intro h
      have h0 := congrArg (fun l : List (Fin d) ↦ l[0]?) h
      simp [w₁, w₂] at h0
    exact hne (hinj hw₁ hw₂ hev)
  · push Not at hzero
    rcases hzero with ⟨r₀, p, hr₀⟩
    rcases surjective_pairModConstSurjHom d k (x r₀) with ⟨gx, hgx⟩
    rcases surjective_pairModConstSurjHom d k a with ⟨ga, hga⟩
    let step : ℤ := Multiplicative.toAdd (pairShiftOf d k p gx)
    let base : ℤ := Multiplicative.toAdd (pairShiftOf d k p ga)
    have hdouble_x : Multiplicative.toAdd (quotDoubleShiftOf d k p (x r₀)) = 2 * step := by
      rw [← hgx, quotDoubleShiftOf_apply, pairQuotCoordHom_pairModConstSurjHom]
      rcases polyShiftSubgroup_exists_trans_shift_res (pairCoordHom d k p gx) with ⟨q, m, hqm⟩
      have h1 := doubleShiftOfModConst_modConstSurjHom k q m (pairCoordHom d k p gx) hqm
      have h2 := rankTwoShiftHom_eq_ofAdd hqm
      rw [h1, toAdd_ofAdd]
      dsimp only [step, pairShiftOf]
      rw [MonoidHom.comp_apply, h2, toAdd_ofAdd]
    have hdouble_a : Multiplicative.toAdd (quotDoubleShiftOf d k p a) = 2 * base := by
      rw [← hga, quotDoubleShiftOf_apply, pairQuotCoordHom_pairModConstSurjHom]
      rcases polyShiftSubgroup_exists_trans_shift_res (pairCoordHom d k p ga) with ⟨q, m, hqm⟩
      have h1 := doubleShiftOfModConst_modConstSurjHom k q m (pairCoordHom d k p ga) hqm
      have h2 := rankTwoShiftHom_eq_ofAdd hqm
      rw [h1, toAdd_ofAdd]
      dsimp only [base, pairShiftOf]
      rw [MonoidHom.comp_apply, h2, toAdd_ofAdd]
    have hstep : step ≠ 0 := by
      intro h
      rw [h, mul_zero] at hdouble_x
      exact hr₀ (by simpa using congrArg Multiplicative.ofAdd hdouble_x)
    refine no_ap_spencerSet k hstep (a := base) fun j ↦ ?_
    let w : List (Fin d) := List.replicate j.1 r₀
    have hw : w ∈ boundedWords d (k + 2) := by
      rw [mem_boundedWords]; intro r
      rw [List.count_replicate]
      split_ifs <;> omega
    have hmem : evalWord x w * a ∈ spencerQuotSubgroupSet d k :=
      hAV (mem_nilprogression.mpr ⟨w, hw, rfl⟩)
    rcases hmem p with ⟨z, hz_mem, hz_eq⟩
    have hmap : Multiplicative.toAdd (quotDoubleShiftOf d k p (evalWord x w * a)) =
        2 * (base + (j.1 : ℤ) * step) := by
      rw [map_mul, map_evalWord, show w = List.replicate j.1 r₀ from rfl]
      clear hw hmem hz_mem hz_eq
      induction j.1 with
      | zero => simpa using hdouble_a
      | succ n ih =>
        rw [List.replicate_succ, evalWord_cons]
        dsimp only [Function.comp_apply]
        rw [mul_assoc, toAdd_mul, ih, hdouble_x]
        push_cast; ring
    have hz : z = base + (j.1 : ℤ) * step := by omega
    rwa [← hz]

end ShiftSparseSubsets

/-! ### 3. Synchronized Set-Polynomial Hales--Jewett reduction -/

section SparseRamsey

private lemma evalWord_conj_mul_res {G : Type*} [Group G] {d : ℕ} (a : G) (y : Fin d → G)
    (w : List (Fin d)) :
    evalWord (fun i ↦ a * y i * a⁻¹) w * a = a * evalWord y w := by
  induction w with
  | nil => simp
  | cons i u ih =>
    calc evalWord (fun r ↦ a * y r * a⁻¹) (i :: u) * a
        = (a * y i * a⁻¹) * (evalWord (fun r ↦ a * y r * a⁻¹) u * a) := by
          rw [evalWord_cons, mul_assoc]
      _ = (a * y i * a⁻¹) * (a * evalWord y u) := by rw [ih]
      _ = a * (y i * evalWord y u) := by simp [mul_assoc]
      _ = a * evalWord y (i :: u) := by rw [evalWord_cons]

private lemma eq_and_eq_of_polyTrans_mul_polyShift_eq_res {q₁ q₂ : Polynomial ℤ} {m₁ m₂ : ℤ}
    (h : polyTrans q₁ * polyShift m₁ = polyTrans q₂ * polyShift m₂) :
    q₁ = q₂ ∧ m₁ = m₂ := by
  have h0 := congrArg (fun f : Equiv.Perm (Polynomial ℤ) ↦ f 0) h
  simp only [Equiv.Perm.coe_mul, Function.comp_apply, polyShift_apply, Polynomial.zero_comp,
    polyTrans_apply, zero_add] at h0
  subst h0
  have hm_perm : polyShift m₁ = polyShift m₂ := mul_left_cancel h
  have hX := congrArg (fun f : Equiv.Perm (Polynomial ℤ) ↦ (f Polynomial.X).coeff 0) hm_perm
  simpa [polyShift_apply, Polynomial.X_comp] using hX

private lemma coeff_list_sum_scaled_X_add_C_pow_res (L : List ℕ) (n : ℤ) (k i : ℕ) :
    (((L.map (fun s : ℕ ↦
        n • (Polynomial.X + Polynomial.C ((s : ℤ) * n)) ^ k)).sum).coeff i) =
      n ^ (k - i + 1) *
        (((L.map (fun s : ℕ ↦ (Polynomial.X + Polynomial.C (s : ℤ)) ^ k)).sum).coeff i) := by
  induction L with
  | nil => simp
  | cons s u ih =>
    rw [List.map_cons, List.sum_cons, Polynomial.coeff_add, ih, List.map_cons, List.sum_cons,
      Polynomial.coeff_add, mul_add]
    congr 1
    rw [AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul, Polynomial.coeff_X_add_C_pow,
      Polynomial.coeff_X_add_C_pow]
    ring

private lemma coeff_list_sum_X_add_C_pow_eq_zero_of_lt_res (L : List ℕ) {k j : ℕ} (hkj : k < j) :
    (((L.map (fun s : ℕ ↦ (Polynomial.X + Polynomial.C (s : ℤ)) ^ k)).sum).coeff j) = 0 := by
  induction L with
  | nil => simp
  | cons s u ih =>
    rw [List.map_cons, List.sum_cons, Polynomial.coeff_add, ih, add_zero,
      Polynomial.coeff_X_add_C_pow, Nat.choose_eq_zero_of_lt hkj, Nat.cast_zero, mul_zero]

private noncomputable def pairWordPowerCoeff' (d k : ℕ) (w : List (Fin d)) (m : ℕ) :
    OrderedPair d → Polynomial ℤ :=
  fun p ↦
    Polynomial.monomial (k + 1 - m)
      ((((rShiftList (pairFilter p w)).map (fun s : ℕ ↦
        (Polynomial.X + Polynomial.C (s : ℤ)) ^ k)).sum).coeff (k + 1 - m)) -
      if m = 1 then (w.count p.1.1 : ℤ) • Polynomial.X ^ k else 0

private lemma pairDeltaTrans_eq_sum_zpow' (d k : ℕ) (w : List (Fin d)) (n : ℤ) :
    pairDeltaTrans d k w n =
      ∑ m ∈ Finset.Icc 1 (k + 1), n ^ m • pairWordPowerCoeff' d k w m := by
  funext p
  rw [pairDeltaTrans_apply, Finset.sum_apply]
  simp only [Pi.smul_apply, pairWordPowerCoeff', smul_sub, Finset.sum_sub_distrib]
  congr 1
  · let P_p : Polynomial ℤ :=
      ((rShiftList (pairFilter p w)).map (fun s : ℕ ↦
        (Polynomial.X + Polynomial.C (s : ℤ)) ^ k)).sum
    ext j
    rw [coeff_list_sum_scaled_X_add_C_pow_res, Polynomial.finsetSum_coeff]
    change n ^ (k - j + 1) * P_p.coeff j =
      ∑ m ∈ Finset.Icc 1 (k + 1),
        (n ^ m • Polynomial.monomial (k + 1 - m) (P_p.coeff (k + 1 - m))).coeff j
    by_cases hjk : j ≤ k
    · have hmem : k + 1 - j ∈ Finset.Icc 1 (k + 1) := Finset.mem_Icc.mpr (by omega)
      rw [Finset.sum_eq_single (k + 1 - j)]
      · have hsub : k + 1 - (k + 1 - j) = j := by omega
        have hexp : k + 1 - j = k - j + 1 := by omega
        rw [AddMonoidAlgebra.coeff_smul_apply, Polynomial.coeff_monomial, hsub,
          Finsupp.single_eq_same, smul_eq_mul, hexp]
      · intro m hm hm_ne
        rw [Finset.mem_Icc] at hm
        rw [AddMonoidAlgebra.coeff_smul_apply, Polynomial.coeff_monomial, Finsupp.single_apply,
          ite_eq_right (by omega), smul_zero]
      · intro hnot
        exact absurd hmem hnot
    · have hkj : k < j := by omega
      rw [show P_p.coeff j = 0 from
        coeff_list_sum_X_add_C_pow_eq_zero_of_lt_res (rShiftList (pairFilter p w)) hkj, mul_zero]
      symm
      refine Finset.sum_eq_zero fun m hm ↦ ?_
      rw [Finset.mem_Icc] at hm
      rw [AddMonoidAlgebra.coeff_smul_apply, Polynomial.coeff_monomial, Finsupp.single_apply,
        ite_eq_right (by omega), smul_zero]
  · have h1_mem : 1 ∈ Finset.Icc 1 (k + 1) := Finset.mem_Icc.mpr ⟨le_rfl, Nat.le_add_left 1 k⟩
    rw [Finset.sum_eq_single 1]
    · rw [ite_eq_left rfl, pow_one, ← mul_smul, mul_comm]
    · intro m _ hm1
      rw [ite_eq_right hm1, smul_zero]
    · intro hnot
      exact absurd h1_mem hnot

private lemma natDegree_prod_linear_le (S : Finset ℕ) (a : ℤ) :
    (∏ r ∈ S, (Polynomial.C a * Polynomial.X - Polynomial.C (r : ℤ))).natDegree ≤ S.card := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert r s hr ih =>
    rw [Finset.prod_insert hr, Finset.card_insert_of_notMem hr]
    refine Polynomial.natDegree_mul_le.trans ?_
    have hdeg : (Polynomial.C a * Polynomial.X - Polynomial.C (r : ℤ)).natDegree ≤ 1 := by
      refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ ?_)
      · refine Polynomial.natDegree_mul_le.trans ?_
        rw [Polynomial.natDegree_C, zero_add]
        exact Polynomial.natDegree_X_le
      · rw [Polynomial.natDegree_C]; exact Nat.zero_le 1
    omega

private lemma natDegree_scaledBinomPoly_le {D m : ℕ} (hm1 : 1 ≤ m) (hmD : m ≤ D) :
    (scaledBinomPoly D m).natDegree ≤ D := by
  rw [scaledBinomPoly_def]
  refine Polynomial.natDegree_mul_le.trans ?_
  have h1 : (Polynomial.C ((D.factorial / m.factorial : ℕ) : ℤ) * Polynomial.X).natDegree ≤ 1 := by
    refine Polynomial.natDegree_mul_le.trans ?_
    rw [Polynomial.natDegree_C, zero_add]
    exact Polynomial.natDegree_X_le
  have h2 := natDegree_prod_linear_le (Finset.Ico 1 m) (D.factorial : ℤ)
  rw [Nat.card_Ico] at h2
  omega

private lemma poly_eval_eq_sum_Icc {D : ℕ} {P : Polynomial ℤ} (hdeg : P.natDegree ≤ D)
    (h0 : P.eval 0 = 0) (t : ℤ) :
    P.eval t = ∑ j ∈ Finset.Icc 1 D, P.coeff j * t ^ j := by
  rw [Polynomial.eval_eq_sum_range]
  have hsum : ∑ i ∈ Finset.range (P.natDegree + 1), P.coeff i * t ^ i =
      ∑ i ∈ Finset.range (D + 1), P.coeff i * t ^ i := by
    refine Finset.sum_subset (Finset.range_mono (by omega)) fun i hi hnot ↦ ?_
    rw [Finset.mem_range] at hi hnot
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), zero_mul]
  rw [hsum]
  have hsplit : Finset.range (D + 1) = insert 0 (Finset.Icc 1 D) := by
    ext j; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
  rw [hsplit, Finset.sum_insert (by simp)]
  have hc0 : P.coeff 0 = 0 := by
    rw [Polynomial.eval_eq_sum_range, Finset.sum_range_succ'] at h0
    simpa using h0
  rw [hc0, zero_mul, zero_add]

private noncomputable def pairDeltaElem (d k : ℕ) (w : List (Fin d)) (m : ℕ) :
    pairTransAddSubgroup d k :=
  ⟨iterFwdDiff m (fun n : ℤ ↦ ∑ r ∈ Finset.Icc 1 (k + 1), n ^ r • pairWordPowerCoeff' d k w r)
      0,
    iterFwdDiff_mem (pairTransAddSubgroup d k) (fun n ↦ by
      rw [← pairDeltaTrans_eq_sum_zpow']
      exact pairDeltaTrans_mem d k w n) m 0⟩

private lemma isAddSetPolynomialOfDegLe_pairDeltaTrans {N : ℕ} (d k : ℕ) (f : Fin N → ℤ)
    (w : List (Fin d)) :
    Combinatorics.IsAddSetPolynomialOfDegLe (k + 1)
      (fun α : Finset (Fin N) ↦
        (⟨pairDeltaTrans d k w (((k + 1).factorial : ℤ) * ∑ j ∈ α, f j),
          pairDeltaTrans_mem d k w _⟩ : pairTransAddSubgroup d k)) ∧
      (⟨pairDeltaTrans d k w (((k + 1).factorial : ℤ) * ∑ j ∈ (∅ : Finset (Fin N)), f j),
        pairDeltaTrans_mem d k w _⟩ : pairTransAddSubgroup d k) = 0 := by
  have hfH : ∀ n : ℤ,
      (∑ r ∈ Finset.Icc 1 (k + 1), n ^ r • pairWordPowerCoeff' d k w r) ∈
        pairTransAddSubgroup d k := fun n ↦ by
    rw [← pairDeltaTrans_eq_sum_zpow']
    exact pairDeltaTrans_mem d k w n
  let g : Finset (Fin N) → pairTransAddSubgroup d k := fun α ↦
    ∑ m ∈ Finset.Icc 1 (k + 1),
      ∑ r ∈ Finset.Icc 1 (k + 1),
        (∑ j ∈ α, f j) ^ r • ((scaledBinomPoly (k + 1) m).coeff r • pairDeltaElem d k w m)
  have hfun : (fun α : Finset (Fin N) ↦
      (⟨pairDeltaTrans d k w (((k + 1).factorial : ℤ) * ∑ j ∈ α, f j),
        pairDeltaTrans_mem d k w _⟩ : pairTransAddSubgroup d k)) = g := by
    funext α
    have hdecomp := zpow_sum_eq_sum_scaledBinomPoly_smul_addSubgroup
      (pairTransAddSubgroup d k) (k + 1) (pairWordPowerCoeff' d k w) hfH (∑ j ∈ α, f j)
    have hlhs : (⟨pairDeltaTrans d k w (((k + 1).factorial : ℤ) * ∑ j ∈ α, f j),
        pairDeltaTrans_mem d k w _⟩ : pairTransAddSubgroup d k) =
        ⟨∑ m ∈ Finset.Icc 1 (k + 1),
          (((k + 1).factorial : ℤ) * ∑ j ∈ α, f j) ^ m • pairWordPowerCoeff' d k w m,
          hfH (((k + 1).factorial : ℤ) * ∑ j ∈ α, f j)⟩ := by
      apply Subtype.ext
      exact pairDeltaTrans_eq_sum_zpow' d k w _
    rw [hlhs, hdecomp]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    rw [Finset.mem_Icc] at hm
    change (scaledBinomPoly (k + 1) m).eval (∑ j ∈ α, f j) • pairDeltaElem d k w m = _
    rw [poly_eval_eq_sum_Icc (natDegree_scaledBinomPoly_le hm.1 hm.2)
      (eval_zero_scaledBinomPoly (k + 1) m), Finset.sum_smul]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [mul_comm, mul_smul]
  rw [hfun]
  refine ⟨Combinatorics.isAddSetPolynomialOfDegLe_finset_sum (Finset.Icc 1 (k + 1))
    fun m _ ↦ Combinatorics.isAddSetPolynomialOfDegLe_finset_sum (Finset.Icc 1 (k + 1))
      fun r hr ↦ ?_, ?_⟩
  · have hr' := Finset.mem_Icc.mp hr
    exact (isAddSetPolynomialOfDegLe_sum_pow_smul f _ hr'.1 hr'.2).1
  · rw [congrFun hfun ∅]
    dsimp only [g]
    refine Finset.sum_eq_zero fun m _ ↦ Finset.sum_eq_zero fun r hr ↦ ?_
    have hr' := Finset.mem_Icc.mp hr
    exact (isAddSetPolynomialOfDegLe_sum_pow_smul f _ hr'.1 hr'.2).2

private lemma exists_mono_pairShiftParam_spencer {d k : ℕ}
    {κ : Type*} [Finite κ] (c : pairPolyShiftSubgroup d k → κ) :
    ∃ (q₀ : pairTransAddSubgroup d k) (m₀ : Fin d → ℤ) (n : ℤ) (col : κ),
      0 < n ∧
      (∀ w ∈ boundedWords d (k + 1),
        let a := pairShiftParam d k (q₀, m₀)
        let x : Fin d → pairPolyShiftSubgroup d k := fun r ↦ a * unconjPairStep d k m₀ n r * a⁻¹
        c (evalWord x w * a) = col ∧
        ∀ r : Fin d, m₀ r + (w.count r : ℤ) * n ∈ spencerSet k) := by
  classical
  let W : Finset (List (Fin d)) := boundedWords d (k + 1)
  let rNum : ℕ := Fintype.card ↥W
  let eW : ↥W ≃ Fin rNum := Fintype.equivFin ↥W
  let Λ : Type := Fin d → Fin (k + 1)
  let a₀ : Λ := fun _ ↦ 0
  let ℓ : Fin rNum → Λ := fun i s ↦
    ⟨(eW.symm i).1.count s, mem_boundedWords.mp (eW.symm i).2 s⟩
  obtain ⟨N, _hN, hHJ⟩ := exists_mono_addSetPolynomial_word (κ := κ) a₀ (k + 1) ℓ
  let f : Fin N → ℤ := fun j ↦ (spencerPrime k : ℤ) ^ j.1
  let mVec : (Fin N → Λ) → Fin d → ℤ := fun U s ↦
    ((k + 1).factorial : ℤ) * ∑ j : Fin N, ((U j s).1 : ℤ) * f j
  let c' : pairTransAddSubgroup d k × (Fin N → Λ) → κ := fun (q, U) ↦
    c (pairShiftParam d k (q, mVec U))
  let p : Fin rNum → Finset (Fin N) → pairTransAddSubgroup d k := fun i α ↦
    ⟨pairDeltaTrans d k (eW.symm i).1 (((k + 1).factorial : ℤ) * ∑ j ∈ α, f j),
      pairDeltaTrans_mem d k (eW.symm i).1 _⟩
  have hp : ∀ i : Fin rNum,
      Combinatorics.IsAddSetPolynomialOfDegLe (k + 1) (p i) ∧ p i ∅ = 0 :=
    fun i ↦ isAddSetPolynomialOfDegLe_pairDeltaTrans d k f (eW.symm i).1
  obtain ⟨q₀, α, U, col, hα, _, hmono⟩ := hHJ c' p hp
  let m₀ : Fin d → ℤ := mVec (replaceWord U α a₀)
  let n : ℤ := ((k + 1).factorial : ℤ) * ∑ j ∈ α, f j
  have hn_pos : 0 < n := by
    have hfac : (0 : ℤ) < ((k + 1).factorial : ℤ) :=
      Int.natCast_pos.mpr (Nat.factorial_pos (k + 1))
    have hp_pos : (0 : ℤ) < (spencerPrime k : ℤ) := by
      have := spencerPrime_ge k
      omega
    have hf_pos : ∀ j ∈ α, 0 < f j := fun j _ ↦ pow_pos hp_pos j.1
    exact mul_pos hfac (Finset.sum_pos hf_pos hα)
  refine ⟨q₀, m₀, n, col, hn_pos, fun w hw ↦ ?_⟩
  let i : Fin rNum := eW ⟨w, hw⟩
  have hi_eq : (eW.symm i).1 = w := congrArg Subtype.val (eW.symm_apply_apply ⟨w, hw⟩)
  have hm_eq : mVec (replaceWord U α (ℓ i)) = fun s ↦ m₀ s + (w.count s : ℤ) * n := by
    funext s
    dsimp only [mVec, m₀, n]
    have hsum :
        ∑ j : Fin N, ((replaceWord U α (ℓ i) j s).1 : ℤ) * f j =
          (∑ j : Fin N, ((replaceWord U α a₀ j s).1 : ℤ) * f j) +
            (w.count s : ℤ) * ∑ j ∈ α, f j := by
      rw [Finset.mul_sum, ← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ α),
        ← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ α), Finset.filter_mem_eq_inter,
        Finset.univ_inter]
      have hα_l :
          ∑ j ∈ α, ((replaceWord U α (ℓ i) j s).1 : ℤ) * f j =
            ∑ j ∈ α, (w.count s : ℤ) * f j :=
        Finset.sum_congr rfl fun j hj ↦ by simp [replaceWord_apply, hj, ℓ, hi_eq]
      have hα_0 :
          ∑ j ∈ α, ((replaceWord U α a₀ j s).1 : ℤ) * f j = 0 :=
        Finset.sum_eq_zero fun j hj ↦ by simp [replaceWord_apply, hj, a₀]
      have hnot :
          ∑ j ∈ Finset.univ.filter (fun x ↦ ¬x ∈ α),
              ((replaceWord U α (ℓ i) j s).1 : ℤ) * f j =
            ∑ j ∈ Finset.univ.filter (fun x ↦ ¬x ∈ α),
              ((replaceWord U α a₀ j s).1 : ℤ) * f j :=
        Finset.sum_congr rfl fun j hj ↦ by
          have hj' : j ∉ α := (Finset.mem_filter.mp hj).2
          simp [replaceWord_apply, hj']
      rw [hα_l, hα_0, hnot]
      ring
    rw [hsum]
    ring
  refine ⟨?_, fun r ↦ ?_⟩
  · have hword : evalWord (fun r ↦ pairShiftParam d k (q₀, m₀) * unconjPairStep d k m₀ n r *
        (pairShiftParam d k (q₀, m₀))⁻¹) w * pairShiftParam d k (q₀, m₀) =
        pairShiftParam d k (p i α + q₀, mVec (replaceWord U α (ℓ i))) := by
      rw [evalWord_conj_mul_res, pairShiftParam_mul_evalWord_unconjPairStep, hm_eq]
      congr 1; ext1
      · dsimp only [p]; rw [hi_eq, add_comm]
      · rfl
    rw [hword]
    exact hmono i
  · rw [← congrFun hm_eq r]
    exact mem_spencerSet_sum (fun j ↦ replaceWord U α (ℓ i) j r)

end SparseRamsey

/-! ### 4. Main restricted van der Waerden theorems for general progression lengths -/

section MainTheorems

private lemma zero_mem_spencerSet (k : ℕ) : (0 : ℤ) ∈ spencerSet k := by
  refine ⟨0, fun t ↦ ?_, by simp⟩
  simp

private lemma one_mem_spencerPairSubgroupSet (d k : ℕ) :
    (1 : pairPolyShiftSubgroup d k) ∈ spencerPairSubgroupSet d k := fun _ ↦ by
  simpa using zero_mem_spencerSet k

private lemma one_mem_spencerQuotSubgroupSet (d k : ℕ) :
    (1 : pairPolyShiftQuotSubgroup d k) ∈ spencerQuotSubgroupSet d k := fun _ ↦
  ⟨0, zero_mem_spencerSet k, by simp⟩

/-- **Restricted Nilprogression Ramsey Theorem (`s = k + 1`, Coloring Form)**: for all `2 ≤ d`,
`1 ≤ k`, and finite color types `κ`, every coloring `c : pairPolyShiftSubgroup d k → κ` admits a
monochromatic non-degenerate nilprogression of step `k + 1`, length `k`, and rank `d` contained
inside the length-`(k + 1)`-avoiding sparse subset `spencerPairSubgroupSet d k`. -/
theorem exists_mono_nondegNilprogression_spencerPairSubgroup_coloring {d k : ℕ}
    (hd : 2 ≤ d) (hk : 1 ≤ k) {κ : Type*} [Finite κ] (c : pairPolyShiftSubgroup d k → κ) :
    ∃ (col : κ) (A : Finset (pairPolyShiftSubgroup d k)),
      (A : Set (pairPolyShiftSubgroup d k)) ⊆ spencerPairSubgroupSet d k ∧
      IsNondegNilprogression (k + 1) k d (pairPolyShiftSubgroup d k) A ∧
      ∀ g ∈ A, c g = col := by
  obtain ⟨q₀, m₀, n, col, hn_pos, hspec⟩ := exists_mono_pairShiftParam_spencer c
  have hn : n ≠ 0 := ne_of_gt hn_pos
  let a : pairPolyShiftSubgroup d k := pairShiftParam d k (q₀, m₀)
  let y : Fin d → pairPolyShiftSubgroup d k := unconjPairStep d k m₀ n
  let x : Fin d → pairPolyShiftSubgroup d k := fun r ↦ a * y r * a⁻¹
  have hinj_x : Set.InjOn (evalWord x) (boundedWords d (k + 1)) := by
    intro w₁ hw₁ w₂ hw₂ heq
    have hmul : a * evalWord y w₁ = a * evalWord y w₂ := by
      have h := congrArg (· * a) heq
      rwa [evalWord_conj_mul_res, evalWord_conj_mul_res] at h
    refine eq_of_forall_pairFilter_eq hd fun p ↦ ?_
    have hp := congrArg
      (fun g : pairPolyShiftSubgroup d k ↦
        ((pairCoordHom d k p g : polyShiftSubgroup k) : Equiv.Perm (Polynomial ℤ))) hmul
    dsimp only [a, y] at hp
    rw [map_mul, map_mul, Subgroup.coe_mul, Subgroup.coe_mul, coe_pairCoordHom_pairShiftParam,
      coe_pairCoordHom_evalWord_unconjPairStep, coe_pairCoordHom_evalWord_unconjPairStep,
      polyTrans_mul_polyShift_mul_evalWord_shiftedPolyPair,
      polyTrans_mul_polyShift_mul_evalWord_shiftedPolyPair] at hp
    obtain ⟨htrans, hshift⟩ := eq_and_eq_of_polyTrans_mul_polyShift_eq_res hp
    exact eq_of_count_and_scaled_sum_X_add_C_pow_eq hk hn
      (pairFilter_mem_boundedWords p hw₁) (pairFilter_mem_boundedWords p hw₂)
      (add_left_cancel hshift) (add_left_cancel htrans)
  refine ⟨col, nilprogression x a k, fun g hg ↦ ?_,
    isNondegNilprogression_of_injOn (isNilpotent_pairPolyShiftSubgroup d k)
      (nilpotencyClass_pairPolyShiftSubgroup hd k).le a hinj_x,
    fun g hg ↦ ?_⟩
  · rcases mem_nilprogression.mp hg with ⟨w, hw, rfl⟩
    intro p
    have hg_eq : evalWord x w * a =
        pairShiftParam d k
          (q₀ + ⟨pairDeltaTrans d k w n, pairDeltaTrans_mem d k w n⟩,
            fun r ↦ m₀ r + (w.count r : ℤ) * n) := by
      rw [evalWord_conj_mul_res]
      exact pairShiftParam_mul_evalWord_unconjPairStep d k (q₀, m₀) n w
    have hcoord := coe_pairCoordHom_pairShiftParam d k p
      (q₀ + ⟨pairDeltaTrans d k w n, pairDeltaTrans_mem d k w n⟩,
        fun r ↦ m₀ r + (w.count r : ℤ) * n)
    rw [← hg_eq] at hcoord
    have hshift := rankTwoShiftHom_eq_ofAdd hcoord
    change Multiplicative.toAdd (rankTwoShiftHom k (pairCoordHom d k p (evalWord x w * a))) ∈
      spencerSet k
    rw [hshift, toAdd_ofAdd]
    exact (hspec w hw).2 p.1.2
  · rcases mem_nilprogression.mp hg with ⟨w, hw, rfl⟩
    exact (hspec w hw).1

/-- **Restricted Nilprogression Ramsey Theorem (`s = k + 1`, Partition Form)**: for all `2 ≤ d`
and `1 ≤ k`, every finite disjoint partition `P` of `spencerPairSubgroupSet d k` contains a
non-degenerate nilprogression of step `k + 1`, length `k`, and rank `d` in one of its classes. -/
theorem exists_mono_nondegNilprogression_spencerPairSubgroup_partition {d k : ℕ}
    (hd : 2 ≤ d) (hk : 1 ≤ k) {P : Finset (Set (pairPolyShiftSubgroup d k))}
    (hP : IsFinitePartition (spencerPairSubgroupSet d k) P) :
    ∃ C ∈ P, ∃ A : Finset (pairPolyShiftSubgroup d k),
      (A : Set (pairPolyShiftSubgroup d k)) ⊆ C ∧
      IsNondegNilprogression (k + 1) k d (pairPolyShiftSubgroup d k) A := by
  have hne : (spencerPairSubgroupSet d k).Nonempty := ⟨1, one_mem_spencerPairSubgroupSet d k⟩
  refine (exists_finset_mono_of_isFinitePartition_iff_forall_coloring hne
    (IsNondegNilprogression (k + 1) k d (pairPolyShiftSubgroup d k))).mpr
    (fun r _ c ↦ ?_) P hP
  obtain ⟨col, A, hsub, hA, hmono⟩ :=
    exists_mono_nondegNilprogression_spencerPairSubgroup_coloring hd hk c
  exact ⟨col, A, hsub, hA, hmono⟩

/-- **Step-Adjusted Restricted van der Waerden Theorem for All `k ≥ 1` and `d ≥ 2`**: for every
progression length `k ≥ 1` and rank `d ≥ 2`, `RestrictedNilprogressionVdW (k + 1) k d` holds
unconditionally under standard Lean axioms, witnessed by `G = pairPolyShiftSubgroup d k` and
`V = spencerPairSubgroupSet d k`. -/
theorem restrictedNilprogressionVdW_succ {k d : ℕ} (hk : 1 ≤ k) (hd : 2 ≤ d) :
    RestrictedNilprogressionVdW (k + 1) k d :=
  restrictedNilprogressionVdW_iff.mpr
    ⟨pairPolyShiftSubgroup d k, inferInstance, isNilpotent_pairPolyShiftSubgroup d k,
      (nilpotencyClass_pairPolyShiftSubgroup hd k).le,
      hasExactGenerators_pairPolyShiftSubgroup d k, spencerPairSubgroupSet d k,
      fun A hAV ↦ spencerPairSubgroupSet_avoid hd (k + 1) A hAV,
      fun _ hP ↦ exists_mono_nondegNilprogression_spencerPairSubgroup_partition hd hk hP⟩

/-- **Exact-Class Step-`(k + 1)` Restricted van der Waerden Theorem for All `k ≥ 1`, `d ≥ 2`**:
for every `k ≥ 1` and `d ≥ 2`, there exists a nilpotent group `G` of exact nilpotency class `k + 1`
with an exact `d`-element generating set and a subset `V ⊆ G` avoiding all non-degenerate
nilprogressions of step `k + 1`, length `k + 1`, and rank `d`, such that every finite disjoint
partition of `V` contains a non-degenerate nilprogression of step `k + 1`, length `k`, and rank `d`
in one of its classes. -/
theorem exists_exact_class_succ_restrictedNilprogressionVdW {k d : ℕ} (hk : 1 ≤ k) (hd : 2 ≤ d) :
    ∃ (G : Type) (_ : Group G),
      Group.IsNilpotent G ∧ Group.nilpotencyClass G = k + 1 ∧ HasExactGenerators d G ∧
        ∃ V : Set G,
          (∀ A : Finset G, (A : Set G) ⊆ V → ¬ IsNondegNilprogression (k + 1) (k + 1) d G A) ∧
          (∀ P : Finset (Set G), IsFinitePartition V P →
            ∃ C ∈ P, ∃ A : Finset G,
              (A : Set G) ⊆ C ∧ IsNondegNilprogression (k + 1) k d G A) :=
  ⟨pairPolyShiftSubgroup d k, inferInstance, isNilpotent_pairPolyShiftSubgroup d k,
    nilpotencyClass_pairPolyShiftSubgroup hd k, hasExactGenerators_pairPolyShiftSubgroup d k,
    spencerPairSubgroupSet d k,
    fun A hAV ↦ spencerPairSubgroupSet_avoid hd (k + 1) A hAV,
    fun _ hP ↦ exists_mono_nondegNilprogression_spencerPairSubgroup_partition hd hk hP⟩

/-- **Restricted Nilprogression Ramsey Theorem on `pairPolyShiftQuotSubgroup d k` (`3 ≤ k`,
Coloring Form)**: for all `2 ≤ d`, `3 ≤ k`, and finite color types `κ`, every coloring
`c : pairPolyShiftQuotSubgroup d k → κ` admits a monochromatic non-degenerate nilprogression of step
`k`, length `k`, and rank `d` contained inside `spencerQuotSubgroupSet d k`. -/
theorem exists_mono_nondegNilprogression_spencerQuotSubgroup_coloring {d k : ℕ}
    (hd : 2 ≤ d) (hk : 3 ≤ k) {κ : Type*} [Finite κ] (c : pairPolyShiftQuotSubgroup d k → κ) :
    ∃ (col : κ) (A : Finset (pairPolyShiftQuotSubgroup d k)),
      (A : Set (pairPolyShiftQuotSubgroup d k)) ⊆ spencerQuotSubgroupSet d k ∧
      IsNondegNilprogression k k d (pairPolyShiftQuotSubgroup d k) A ∧
      ∀ g ∈ A, c g = col := by
  have hk1 : 1 ≤ k := by omega
  let cUp : pairPolyShiftSubgroup d k → κ := fun g ↦ c (pairModConstSurjHom d k g)
  obtain ⟨q₀, m₀, n, col, hn_pos, hspec⟩ := exists_mono_pairShiftParam_spencer cUp
  have hn : n ≠ 0 := ne_of_gt hn_pos
  let a : pairPolyShiftSubgroup d k := pairShiftParam d k (q₀, m₀)
  let y : Fin d → pairPolyShiftSubgroup d k := unconjPairStep d k m₀ n
  let x : Fin d → pairPolyShiftSubgroup d k := fun r ↦ a * y r * a⁻¹
  let aQ : pairPolyShiftQuotSubgroup d k := pairModConstSurjHom d k a
  let xQ : Fin d → pairPolyShiftQuotSubgroup d k := fun r ↦ pairModConstSurjHom d k (x r)
  have hwordQ : ∀ w : List (Fin d),
      evalWord xQ w * aQ = pairModConstSurjHom d k (evalWord x w * a) := fun w ↦ by
    rw [map_mul, map_evalWord]
    rfl
  have hinj_xQ : Set.InjOn (evalWord xQ) (boundedWords d (k + 1)) := by
    intro w₁ hw₁ w₂ hw₂ heq
    have hmul : pairModConstSurjHom d k (a * evalWord y w₁) =
        pairModConstSurjHom d k (a * evalWord y w₂) := by
      have h := congrArg (· * aQ) heq
      rw [hwordQ, hwordQ, evalWord_conj_mul_res, evalWord_conj_mul_res] at h
      exact h
    refine eq_of_forall_pairFilter_eq hd fun p ↦ ?_
    have hp := congrArg (pairQuotCoordHom d k p) hmul
    rw [pairQuotCoordHom_pairModConstSurjHom, pairQuotCoordHom_pairModConstSurjHom] at hp
    let g₁ : polyShiftSubgroup k := pairCoordHom d k p (a * evalWord y w₁)
    let g₂ : polyShiftSubgroup k := pairCoordHom d k p (a * evalWord y w₂)
    let Q : Polynomial ℤ := q₀.1 p + m₀ p.1.1 • Polynomial.X ^ k
    let μ : ℤ := m₀ p.1.2
    let u₁ : List (Fin 2) := pairFilter p w₁
    let u₂ : List (Fin 2) := pairFilter p w₂
    let S₁ : Polynomial ℤ := ((rShiftList u₁).map (fun s : ℕ ↦
      n • (Polynomial.X + Polynomial.C ((s : ℤ) * n)) ^ k)).sum
    let S₂ : Polynomial ℤ := ((rShiftList u₂).map (fun s : ℕ ↦
      n • (Polynomial.X + Polynomial.C ((s : ℤ) * n)) ^ k)).sum
    have hg₁ : (g₁ : Equiv.Perm (Polynomial ℤ)) =
        polyTrans (Q + S₁) * polyShift (μ + (u₁.count 1 : ℤ) * n) := by
      dsimp only [g₁, a, y, Q, μ, u₁, S₁]
      rw [map_mul, Subgroup.coe_mul, coe_pairCoordHom_pairShiftParam,
        coe_pairCoordHom_evalWord_unconjPairStep,
        polyTrans_mul_polyShift_mul_evalWord_shiftedPolyPair]
    have hg₂ : (g₂ : Equiv.Perm (Polynomial ℤ)) =
        polyTrans (Q + S₂) * polyShift (μ + (u₂.count 1 : ℤ) * n) := by
      dsimp only [g₂, a, y, Q, μ, u₂, S₂]
      rw [map_mul, Subgroup.coe_mul, coe_pairCoordHom_pairShiftParam,
        coe_pairCoordHom_evalWord_unconjPairStep,
        polyTrans_mul_polyShift_mul_evalWord_shiftedPolyPair]
    have hcnt : (u₁.count 1 : ℤ) * n = (u₂.count 1 : ℤ) * n := by
      have hds := congrArg (doubleShiftOfModConst k) hp
      rw [doubleShiftOfModConst_modConstSurjHom k (Q + S₁) _ g₁ hg₁,
        doubleShiftOfModConst_modConstSurjHom k (Q + S₂) _ g₂ hg₂] at hds
      have hlin := congrArg Multiplicative.toAdd hds
      simp only [toAdd_ofAdd] at hlin
      omega
    have hsum : toZeroConst S₁ = toZeroConst S₂ := by
      let z₀ : zeroConstSubgroup := ⟨0, mem_zeroConstSubgroup.mpr (Polynomial.eval_zero)⟩
      have h0 := congrArg (fun h : (modConstHom k).range ↦ h.1 z₀) hp
      change (modConstSurjHom k g₁ : Equiv.Perm zeroConstSubgroup) z₀ =
        (modConstSurjHom k g₂ : Equiv.Perm zeroConstSubgroup) z₀ at h0
      rw [modConstSurjHom_coe, modConstSurjHom_coe, modConstHom_apply, modConstHom_apply] at h0
      have ev0₁ : (g₁ : Equiv.Perm (Polynomial ℤ)) 0 = Q + S₁ := by
        rw [hg₁]
        simp [polyShift_apply, polyTrans_apply]
      have ev0₂ : (g₂ : Equiv.Perm (Polynomial ℤ)) 0 = Q + S₂ := by
        rw [hg₂]
        simp [polyShift_apply, polyTrans_apply]
      dsimp only [z₀] at h0
      rw [ev0₁, ev0₂, toZeroConst.map_add Q S₁, toZeroConst.map_add Q S₂] at h0
      exact add_left_cancel h0
    exact eq_of_count_and_scaled_sum_X_add_C_pow_mod_const hk hn
      (pairFilter_mem_boundedWords p hw₁) (pairFilter_mem_boundedWords p hw₂) hcnt hsum
  refine ⟨col, nilprogression xQ aQ k, fun g hg ↦ ?_,
    isNondegNilprogression_of_injOn (isNilpotent_pairPolyShiftQuotSubgroup d k)
      (nilpotencyClass_pairPolyShiftQuotSubgroup hd hk1).le aQ hinj_xQ,
    fun g hg ↦ ?_⟩
  · rcases mem_nilprogression.mp hg with ⟨w, hw, rfl⟩
    rw [hwordQ]
    intro p
    refine ⟨m₀ p.1.2 + (w.count p.1.2 : ℤ) * n, (hspec w hw).2 p.1.2, ?_⟩
    rw [quotDoubleShiftOf_apply, pairQuotCoordHom_pairModConstSurjHom]
    have hg_eq : evalWord x w * a =
        pairShiftParam d k
          (q₀ + ⟨pairDeltaTrans d k w n, pairDeltaTrans_mem d k w n⟩,
            fun r ↦ m₀ r + (w.count r : ℤ) * n) := by
      rw [evalWord_conj_mul_res]
      exact pairShiftParam_mul_evalWord_unconjPairStep d k (q₀, m₀) n w
    have hcoord := coe_pairCoordHom_pairShiftParam d k p
      (q₀ + ⟨pairDeltaTrans d k w n, pairDeltaTrans_mem d k w n⟩,
        fun r ↦ m₀ r + (w.count r : ℤ) * n)
    rw [← hg_eq] at hcoord
    rw [doubleShiftOfModConst_modConstSurjHom k _ _ (pairCoordHom d k p (evalWord x w * a))
      hcoord, toAdd_ofAdd]
  · rcases mem_nilprogression.mp hg with ⟨w, hw, rfl⟩
    rw [hwordQ]
    exact (hspec w hw).1

/-- **Restricted Nilprogression Ramsey Theorem on `pairPolyShiftQuotSubgroup d k` (`3 ≤ k`,
Partition Form)**: for all `2 ≤ d` and `3 ≤ k`, every finite disjoint partition `P` of
`spencerQuotSubgroupSet d k` contains a non-degenerate nilprogression of step `k`, length `k`, and
rank `d` in one of its classes. -/
theorem exists_mono_nondegNilprogression_spencerQuotSubgroup_partition {d k : ℕ}
    (hd : 2 ≤ d) (hk : 3 ≤ k) {P : Finset (Set (pairPolyShiftQuotSubgroup d k))}
    (hP : IsFinitePartition (spencerQuotSubgroupSet d k) P) :
    ∃ C ∈ P, ∃ A : Finset (pairPolyShiftQuotSubgroup d k),
      (A : Set (pairPolyShiftQuotSubgroup d k)) ⊆ C ∧
      IsNondegNilprogression k k d (pairPolyShiftQuotSubgroup d k) A := by
  have hne : (spencerQuotSubgroupSet d k).Nonempty := ⟨1, one_mem_spencerQuotSubgroupSet d k⟩
  refine (exists_finset_mono_of_isFinitePartition_iff_forall_coloring hne
    (IsNondegNilprogression k k d (pairPolyShiftQuotSubgroup d k))).mpr
    (fun r _ c ↦ ?_) P hP
  obtain ⟨col, A, hsub, hA, hmono⟩ :=
    exists_mono_nondegNilprogression_spencerQuotSubgroup_coloring hd hk c
  exact ⟨col, A, hsub, hA, hmono⟩

/-- **Literal Conjecture 1.2 of `arXiv:2408.13974` for All `k ≥ 3` and `d ≥ 2`**: for every
progression length `k ≥ 3` and rank `d ≥ 2`, `RestrictedNilprogressionVdW k k d` holds
unconditionally under standard Lean axioms, witnessed by `G = pairPolyShiftQuotSubgroup d k` and
`V = spencerQuotSubgroupSet d k`. -/
theorem restrictedNilprogressionVdW_literal {k d : ℕ} (hk : 3 ≤ k) (hd : 2 ≤ d) :
    RestrictedNilprogressionVdW k k d := by
  have hk1 : 1 ≤ k := by omega
  exact restrictedNilprogressionVdW_iff.mpr
    ⟨pairPolyShiftQuotSubgroup d k, inferInstance, isNilpotent_pairPolyShiftQuotSubgroup d k,
      (nilpotencyClass_pairPolyShiftQuotSubgroup hd hk1).le,
      hasExactGenerators_pairPolyShiftQuotSubgroup d hk1, spencerQuotSubgroupSet d k,
      fun A hAV ↦ spencerQuotSubgroupSet_avoid hd k A hAV,
      fun _ hP ↦ exists_mono_nondegNilprogression_spencerQuotSubgroup_partition hd hk hP⟩

/-- **Exact-Class Literal Conjecture 1.2 for All `k ≥ 3` and `d ≥ 2`**: for every `k ≥ 3` and
`d ≥ 2`, there exists a nilpotent group `G` of exact nilpotency class `k` with an exact
`d`-element generating set and a subset `V ⊆ G` avoiding all non-degenerate nilprogressions of
step `k`, length `k + 1`, and rank `d`, such that every finite disjoint partition of `V` contains
a non-degenerate nilprogression of step `k`, length `k`, and rank `d` in one of its classes. -/
theorem exists_exact_class_literal_restrictedNilprogressionVdW {k d : ℕ} (hk : 3 ≤ k) (hd : 2 ≤ d) :
    ∃ (G : Type) (_ : Group G),
      Group.IsNilpotent G ∧ Group.nilpotencyClass G = k ∧ HasExactGenerators d G ∧
        ∃ V : Set G,
          (∀ A : Finset G, (A : Set G) ⊆ V → ¬ IsNondegNilprogression k (k + 1) d G A) ∧
          (∀ P : Finset (Set G), IsFinitePartition V P →
            ∃ C ∈ P, ∃ A : Finset G,
              (A : Set G) ⊆ C ∧ IsNondegNilprogression k k d G A) := by
  have hk1 : 1 ≤ k := by omega
  exact ⟨pairPolyShiftQuotSubgroup d k, inferInstance, isNilpotent_pairPolyShiftQuotSubgroup d k,
    nilpotencyClass_pairPolyShiftQuotSubgroup hd hk1,
    hasExactGenerators_pairPolyShiftQuotSubgroup d hk1, spencerQuotSubgroupSet d k,
    fun A hAV ↦ spencerQuotSubgroupSet_avoid hd k A hAV,
    fun _ hP ↦ exists_mono_nondegNilprogression_spencerQuotSubgroup_partition hd hk hP⟩

/-- **Monotonic Extension of Literal Conjecture 1.2**: for all `k ≥ 3`, `s ≥ k`, and `d ≥ 2`,
`RestrictedNilprogressionVdW s k d` holds unconditionally under standard Lean axioms. -/
theorem restrictedNilprogressionVdW_of_le {s k d : ℕ} (hk : 3 ≤ k) (hs : k ≤ s) (hd : 2 ≤ d) :
    RestrictedNilprogressionVdW s k d :=
  (restrictedNilprogressionVdW_literal hk hd).mono_step hs

end MainTheorems

end Papers.arxiv_2408_13974
