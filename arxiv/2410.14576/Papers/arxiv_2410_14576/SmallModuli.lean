module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Suman Mondal, Dhiren Kumar Basnet,
   "Idempotents of $\mathbb{Z}_n$", arXiv:2410.14576, https://arxiv.org/abs/2410.14576. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_14576.ExactDivisorEquiv

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.NormNum.Prime

/-!
# Preliminary Idempotent Theorems for Moduli $2m$, $3m$, and $5m$

This module formalizes Section 2 (Preliminaries) of Suman Mondal and Dhiren Kumar Basnet,
*Idempotents of $\mathbb{Z}_n$*, `arXiv:2410.14576` (lines 93–173), establishing nontrivial
idempotents for $n = 2m$, $3m$, and $5m$, the full characterization of idempotents for
$n = 2 p^\alpha$ ($p$ odd prime), and all five worked examples.

## Main declarations

- `Papers.arxiv_2410_14576.isNontrivialIdempotent_two_mul`: nontrivial idempotents `m` and
  `m + 1` in `ZMod (2 * m)` for odd `m ≥ 3`.
- `Papers.arxiv_2410_14576.idempotents_two_mul_prime_pow`: complete list
  `{0, 1, p ^ α, p ^ α + 1}` of idempotents in `ZMod (2 * p ^ α)` for odd prime `p` and `1 ≤ α`.
- `Papers.arxiv_2410_14576.isNontrivialIdempotent_three_mul_a`,
  `Papers.arxiv_2410_14576.isNontrivialIdempotent_three_mul_b`: nontrivial idempotents in
  `ZMod (3 * m)` according to `m (mod 3)`.
- `Papers.arxiv_2410_14576.isNontrivialIdempotent_five_mul_a`,
  `Papers.arxiv_2410_14576.isNontrivialIdempotent_five_mul_b`,
  `Papers.arxiv_2410_14576.isNontrivialIdempotent_five_mul_c`,
  `Papers.arxiv_2410_14576.isNontrivialIdempotent_five_mul_d`: nontrivial idempotents in
  `ZMod (5 * m)` according to `m (mod 5)`.
- `Papers.arxiv_2410_14576.idempotents_338`,
  `Papers.arxiv_2410_14576.idempotents_165_witness`,
  `Papers.arxiv_2410_14576.idempotents_60_witness`,
  `Papers.arxiv_2410_14576.idempotents_405`,
  `Papers.arxiv_2410_14576.idempotents_thirty_via_prelims`: worked examples for `n = 338`,
  `165`, `60`, `405`, and `30`.

## Source correspondence

- Section 2 (Preliminaries, lines 93–173): `isNontrivialIdempotent_two_mul`,
  `idempotents_two_mul_prime_pow`, `idempotents_338`, `isNontrivialIdempotent_three_mul_a`,
  `isNontrivialIdempotent_three_mul_b`, `isNontrivialIdempotent_five_mul_a`,
  `isNontrivialIdempotent_five_mul_b`, `isNontrivialIdempotent_five_mul_c`,
  `isNontrivialIdempotent_five_mul_d`, `idempotents_165_witness`, `idempotents_60_witness`,
  `idempotents_405`, `idempotents_thirty_via_prelims`.

## Formalization Notes

- None.
-/

public section

namespace Papers.arxiv_2410_14576

open scoped Papers.arxiv_2410_14576

private lemma isNontrivialIdempotent_natCast_of_dvd {n a : ℕ}
    (ha2 : 2 ≤ a) (han : a ≤ n - 1) (hdvd : n ∣ a ^ 2 - a) :
    IsNontrivialIdempotent ((a : ℕ) : ZMod n) := by
  have hn_gt : a < n := by omega
  have hn0 : NeZero n := ⟨by omega⟩
  rw [isNontrivialIdempotent_iff]
  refine ⟨isIdempotentElem_natCast_iff_dvd.mpr hdvd, ?_, ?_⟩
  · intro h0
    have hv := congrArg ZMod.val h0
    rw [ZMod.val_natCast_of_lt hn_gt, ZMod.val_zero] at hv
    omega
  · intro h1
    have hv := congrArg ZMod.val h1
    have hn1 : Fact (1 < n) := ⟨by omega⟩
    rw [ZMod.val_natCast_of_lt hn_gt, ZMod.val_one] at hv
    omega

private lemma filter_univ_eq_of_subset_of_card_eq {α : Type*} [Fintype α]
    {P : α → Prop} [DecidablePred P] {b : Finset α} {k : ℕ}
    (hsub : ∀ x ∈ b, P x) (hb_card : b.card = k)
    (hf_card : (Finset.univ.filter P).card = k) :
    Finset.univ.filter P = b := by
  classical
  refine (Finset.eq_of_subset_of_card_le (fun x hx ↦ ?_) (by omega)).symm
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ x, hsub x hx⟩

private lemma card_four_idempotents_of_nontrivial {n : ℕ} [Fact (1 < n)] {e f : ZMod n}
    (he : IsNontrivialIdempotent e) (hf : IsNontrivialIdempotent f) (hef : e ≠ f) :
    ({0, 1, e, f} : Finset (ZMod n)).card = 4 ∧
      ∀ x ∈ ({0, 1, e, f} : Finset (ZMod n)), IsIdempotentElem x := by
  rw [isNontrivialIdempotent_iff] at he hf
  refine ⟨?_, fun x hx ↦ ?_⟩
  · rw [Finset.card_insert_of_notMem (by simp [zero_ne_one, he.2.1.symm, hf.2.1.symm]),
      Finset.card_insert_of_notMem (by simp [he.2.2.symm, hf.2.2.symm]),
      Finset.card_insert_of_notMem (by simp [hef]), Finset.card_singleton]
  · rcases Finset.mem_insert.mp hx with rfl | hx
    · exact IsIdempotentElem.zero
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact IsIdempotentElem.one
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact he.1
    · exact (Finset.mem_singleton.mp hx) ▸ hf.1

private lemma card_idempotent_two_prime_pows {n p₁ p₂ α₁ α₂ : ℕ} [NeZero n]
    (hp₁ : p₁.Prime) (hp₂ : p₂.Prime) (hne : p₁ ≠ p₂) (hα₁ : 1 ≤ α₁) (hα₂ : 1 ≤ α₂)
    (hn : n = p₁ ^ α₁ * p₂ ^ α₂) :
    (Finset.univ.filter (fun e : ZMod n ↦ IsIdempotentElem e)).card = 4 :=
  card_idempotent_zmod_of_factorization (p_ := ![p₁, p₂]) (α := ![α₁, α₂])
    (fun i ↦ by fin_cases i <;> simp [hp₁, hp₂])
    (fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all)
    (fun i ↦ by fin_cases i <;> simp [hα₁, hα₂])
    (by rw [Fin.prod_univ_two]; exact hn)

private lemma card_idempotent_three_prime_pows {n p₁ p₂ p₃ α₁ α₂ α₃ : ℕ} [NeZero n]
    (hp₁ : p₁.Prime) (hp₂ : p₂.Prime) (hp₃ : p₃.Prime)
    (hne12 : p₁ ≠ p₂) (hne13 : p₁ ≠ p₃) (hne23 : p₂ ≠ p₃)
    (hα₁ : 1 ≤ α₁) (hα₂ : 1 ≤ α₂) (hα₃ : 1 ≤ α₃)
    (hn : n = p₁ ^ α₁ * p₂ ^ α₂ * p₃ ^ α₃) :
    (Finset.univ.filter (fun e : ZMod n ↦ IsIdempotentElem e)).card = 8 :=
  card_idempotent_zmod_of_factorization (p_ := ![p₁, p₂, p₃]) (α := ![α₁, α₂, α₃])
    (fun i ↦ by fin_cases i <;> simp [hp₁, hp₂, hp₃])
    (fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all)
    (fun i ↦ by fin_cases i <;> simp [hα₁, hα₂, hα₃])
    (by rw [Fin.prod_univ_three]; exact hn)

private lemma natCast_ne_of_lt {n a b : ℕ} (ha : a < n) (hb : b < n) (hne : a ≠ b) :
    (a : ZMod n) ≠ (b : ZMod n) := fun h ↦ by
  have hv := congrArg ZMod.val h
  rw [ZMod.val_natCast_of_lt ha, ZMod.val_natCast_of_lt hb] at hv
  exact hne hv

/-- For `n = 2 * m` with `3 ≤ m` and `m.Coprime 2`, both `(m : ZMod n)` and
`((m + 1 : ℕ) : ZMod n)` are nontrivial idempotents of `ZMod n`. -/
theorem isNontrivialIdempotent_two_mul {n m : ℕ}
    (hn : n = 2 * m) (hm : 3 ≤ m) (hcop : m.Coprime 2) :
    IsNontrivialIdempotent ((m : ℕ) : ZMod n) ∧
    IsNontrivialIdempotent ((m + 1 : ℕ) : ZMod n) := by
  have hm_odd : 2 ∣ m - 1 := by
    have hndvd : ¬ 2 ∣ m := fun h2m ↦ by
      have h1 : 2 ∣ Nat.gcd m 2 := Nat.dvd_gcd h2m (dvd_refl 2)
      rw [hcop.gcd_eq_one] at h1
      omega
    omega
  have hdvd_n : n ∣ m ^ 2 - m := by
    have hsq : m ^ 2 - m = m * (m - 1) := by rw [sq, Nat.mul_sub_left_distrib, mul_one]
    rw [hn, hsq]
    exact hcop.symm.mul_dvd_of_dvd_of_dvd (dvd_mul_of_dvd_right hm_odd m) (dvd_mul_right m _)
  have hm_idem : IsNontrivialIdempotent ((m : ℕ) : ZMod n) :=
    isNontrivialIdempotent_natCast_of_dvd (by omega) (by omega) hdvd_n
  have hsub : ((m + 1 : ℕ) : ZMod n) = 1 - ((m : ℕ) : ZMod n) := by
    have h1 := natCast_add_one_sub_eq_one_sub (n := n) (a := m) (by omega) (by omega)
    rwa [show n + 1 - m = m + 1 by omega] at h1
  exact ⟨hm_idem, hsub ▸ hm_idem.one_sub⟩

/-- For `n = 2 * p ^ α` where `p` is an odd prime (`p ≠ 2`) and `1 ≤ α`, the complete set of
idempotents of `ZMod n` is `{0, 1, p ^ α, p ^ α + 1}` and has cardinality `4`. -/
theorem idempotents_two_mul_prime_pow {n p α : ℕ} [NeZero n]
    (hn : n = 2 * p ^ α) (hp : p.Prime) (hp2 : p ≠ 2) (hα : 1 ≤ α) :
    Finset.univ.filter (fun e : ZMod n ↦ IsIdempotentElem e) =
      {0, 1, ((p ^ α : ℕ) : ZMod n), ((p ^ α + 1 : ℕ) : ZMod n)} ∧
    (Finset.univ.filter (fun e : ZMod n ↦ IsIdempotentElem e)).card = 4 := by
  have hp3 : 3 ≤ p := by have hp_ge2 := hp.two_le; omega
  have hm3 : 3 ≤ p ^ α := le_trans hp3 (Nat.le_self_pow (by omega) p)
  have hcop : (p ^ α).Coprime 2 := ((Nat.coprime_primes hp Nat.prime_two).mpr hp2).pow_left α
  have hn_gt1 : Fact (1 < n) := ⟨by omega⟩
  obtain ⟨he, hf⟩ := isNontrivialIdempotent_two_mul hn hm3 hcop
  have hef : ((p ^ α : ℕ) : ZMod n) ≠ ((p ^ α + 1 : ℕ) : ZMod n) :=
    natCast_ne_of_lt (by omega) (by omega) (by omega)
  obtain ⟨hcard4, hsub⟩ := card_four_idempotents_of_nontrivial he hf hef
  have htot : (Finset.univ.filter (fun x : ZMod n ↦ IsIdempotentElem x)).card = 4 :=
    card_idempotent_two_prime_pows Nat.prime_two hp hp2.symm (le_refl 1) hα
      (by simpa only [pow_one] using hn)
  exact ⟨filter_univ_eq_of_subset_of_card_eq hsub hcard4 htot, htot⟩

/-- In `ZMod 338` (`338 = 2 * 13 ^ 2`), the complete set of idempotent elements is
`{0, 1, 169, 170}` and has cardinality `4`. -/
theorem idempotents_338 :
    Finset.univ.filter (fun e : ZMod 338 ↦ IsIdempotentElem e) = {0, 1, 169, 170} ∧
    (Finset.univ.filter (fun e : ZMod 338 ↦ IsIdempotentElem e)).card = 4 := by
  have h := idempotents_two_mul_prime_pow (n := 338) (p := 13) (α := 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num at h
  exact h

/-- For `n = 3 * m` with `2 ≤ m` and `m.Coprime 3`, if `(3 : ℤ) ∣ (m : ℤ) + 1` or
`(3 : ℤ) ∣ (m : ℤ) - 2`, then `((m + 1 : ℕ) : ZMod n)` and `((2 * m : ℕ) : ZMod n)` are nontrivial
idempotents of `ZMod n`. -/
theorem isNontrivialIdempotent_three_mul_a {n m : ℕ}
    (hn : n = 3 * m) (hm : 2 ≤ m) (hcop : m.Coprime 3)
    (hdvd : (3 : ℤ) ∣ (m : ℤ) + 1 ∨ (3 : ℤ) ∣ (m : ℤ) - 2) :
    IsNontrivialIdempotent ((m + 1 : ℕ) : ZMod n) ∧
    IsNontrivialIdempotent ((2 * m : ℕ) : ZMod n) := by
  have h3_nat : 3 ∣ m + 1 := by
    have h3z : (3 : ℤ) ∣ (m : ℤ) + 1 :=
      hdvd.elim id fun h ↦ by
        have hsum := dvd_add h (dvd_refl (3 : ℤ))
        rwa [show (m : ℤ) - 2 + 3 = (m : ℤ) + 1 by ring] at hsum
    exact_mod_cast h3z
  have hdvd_n : n ∣ (m + 1) ^ 2 - (m + 1) := by
    have hsq : (m + 1) ^ 2 - (m + 1) = m * (m + 1) := by
      have h1 : (m + 1) ^ 2 = m * (m + 1) + (m + 1) := by ring
      omega
    rw [hn, hsq]
    exact hcop.symm.mul_dvd_of_dvd_of_dvd (dvd_mul_of_dvd_right h3_nat m) (dvd_mul_right m _)
  have he : IsNontrivialIdempotent ((m + 1 : ℕ) : ZMod n) :=
    isNontrivialIdempotent_natCast_of_dvd (by omega) (by omega) hdvd_n
  have hsub : ((2 * m : ℕ) : ZMod n) = 1 - ((m + 1 : ℕ) : ZMod n) := by
    have h1 := natCast_add_one_sub_eq_one_sub (n := n) (a := m + 1) (by omega) (by omega)
    rwa [show n + 1 - (m + 1) = 2 * m by omega] at h1
  exact ⟨he, hsub ▸ he.one_sub⟩

/-- For `n = 3 * m` with `2 ≤ m` and `m.Coprime 3`, if `(3 : ℤ) ∣ (m : ℤ) + 2` or
`(3 : ℤ) ∣ (m : ℤ) - 1`, then `((m : ℕ) : ZMod n)` and `((2 * m + 1 : ℕ) : ZMod n)` are nontrivial
idempotents of `ZMod n`. -/
theorem isNontrivialIdempotent_three_mul_b {n m : ℕ}
    (hn : n = 3 * m) (hm : 2 ≤ m) (hcop : m.Coprime 3)
    (hdvd : (3 : ℤ) ∣ (m : ℤ) + 2 ∨ (3 : ℤ) ∣ (m : ℤ) - 1) :
    IsNontrivialIdempotent ((m : ℕ) : ZMod n) ∧
    IsNontrivialIdempotent ((2 * m + 1 : ℕ) : ZMod n) := by
  have h3_nat : 3 ∣ m - 1 := by
    have h3z : (3 : ℤ) ∣ ((m - 1 : ℕ) : ℤ) := by
      rw [Int.ofNat_sub (by omega : 1 ≤ m), Nat.cast_one]
      exact hdvd.elim (fun h ↦ by
        have hsub := dvd_sub h (dvd_refl (3 : ℤ))
        rwa [show (m : ℤ) + 2 - 3 = (m : ℤ) - 1 by ring] at hsub) id
    exact_mod_cast h3z
  have hdvd_n : n ∣ m ^ 2 - m := by
    have hsq : m ^ 2 - m = m * (m - 1) := by rw [sq, Nat.mul_sub_left_distrib, mul_one]
    rw [hn, hsq]
    exact hcop.symm.mul_dvd_of_dvd_of_dvd (dvd_mul_of_dvd_right h3_nat m) (dvd_mul_right m _)
  have he : IsNontrivialIdempotent ((m : ℕ) : ZMod n) :=
    isNontrivialIdempotent_natCast_of_dvd (by omega) (by omega) hdvd_n
  have hsub : ((2 * m + 1 : ℕ) : ZMod n) = 1 - ((m : ℕ) : ZMod n) := by
    have h1 := natCast_add_one_sub_eq_one_sub (n := n) (a := m) (by omega) (by omega)
    rwa [show n + 1 - m = 2 * m + 1 by omega] at h1
  exact ⟨he, hsub ▸ he.one_sub⟩

private lemma isNontrivialIdempotent_five_mul_aux {n m r : ℕ}
    (hn : n = 5 * m) (hm : 2 ≤ m) (hcop : m.Coprime 5)
    (hr1 : 1 ≤ r) (hr4 : r ≤ 4) (h5z : (5 : ℤ) ∣ (r : ℤ) * m - 1) :
    IsNontrivialIdempotent ((r * m : ℕ) : ZMod n) ∧
    IsNontrivialIdempotent (((5 - r) * m + 1 : ℕ) : ZMod n) := by
  have hrm_ge : 2 ≤ r * m := le_trans (by omega : 2 ≤ 1 * m) (Nat.mul_le_mul_right m hr1)
  have hrm_le : r * m ≤ n - 1 := by
    have h4m : r * m ≤ 4 * m := Nat.mul_le_mul_right m hr4
    omega
  have h5 : 5 ∣ r * m - 1 := by
    have hcast : (((r * m - 1 : ℕ) : ℤ)) = (r : ℤ) * m - 1 := by
      rw [Int.ofNat_sub (by omega : 1 ≤ r * m)]; push_cast; rfl
    exact Int.ofNat_dvd.mp (hcast ▸ h5z)
  have hdvd_n : n ∣ (r * m) ^ 2 - r * m := by
    have hsq : (r * m) ^ 2 - r * m = m * (r * (r * m - 1)) := by
      calc
        (r * m) ^ 2 - r * m = r * m * (r * m - 1) := by rw [sq, Nat.mul_sub_left_distrib, mul_one]
        _ = m * (r * (r * m - 1)) := by ring
    rw [hn, hsq]
    exact hcop.symm.mul_dvd_of_dvd_of_dvd
      (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right h5 r) m) (dvd_mul_right m _)
  have he : IsNontrivialIdempotent ((r * m : ℕ) : ZMod n) :=
    isNontrivialIdempotent_natCast_of_dvd hrm_ge hrm_le hdvd_n
  have hsub : (((5 - r) * m + 1 : ℕ) : ZMod n) = 1 - ((r * m : ℕ) : ZMod n) := by
    have h1 := natCast_add_one_sub_eq_one_sub (n := n) (a := r * m) (by omega) hrm_le
    have hadd : (5 - r) * m + r * m = 5 * m := by
      rw [← Nat.add_mul, Nat.sub_add_cancel (by omega : r ≤ 5)]
    rwa [show n + 1 - r * m = (5 - r) * m + 1 by omega] at h1
  exact ⟨he, hsub ▸ he.one_sub⟩

/-- For `n = 5 * m` with `2 ≤ m` and `m.Coprime 5`, if `(5 : ℤ) ∣ (m : ℤ) - 1` or
`(5 : ℤ) ∣ (m : ℤ) + 4`, then `((m : ℕ) : ZMod n)` and `((4 * m + 1 : ℕ) : ZMod n)` are nontrivial
idempotents of `ZMod n`. -/
theorem isNontrivialIdempotent_five_mul_a {n m : ℕ}
    (hn : n = 5 * m) (hm : 2 ≤ m) (hcop : m.Coprime 5)
    (hdvd : (5 : ℤ) ∣ (m : ℤ) - 1 ∨ (5 : ℤ) ∣ (m : ℤ) + 4) :
    IsNontrivialIdempotent ((m : ℕ) : ZMod n) ∧
    IsNontrivialIdempotent ((4 * m + 1 : ℕ) : ZMod n) := by
  have h5z : (5 : ℤ) ∣ (1 : ℤ) * m - 1 := by
    rw [one_mul]
    exact hdvd.elim id fun h ↦ by
      have hsub := dvd_sub h (dvd_refl (5 : ℤ))
      rwa [show (m : ℤ) + 4 - 5 = (m : ℤ) - 1 by ring] at hsub
  simpa only [one_mul] using
    isNontrivialIdempotent_five_mul_aux hn hm hcop (r := 1) (by omega) (by omega) h5z

/-- For `n = 5 * m` with `2 ≤ m` and `m.Coprime 5`, if `(5 : ℤ) ∣ (m : ℤ) - 2` or
`(5 : ℤ) ∣ (m : ℤ) + 3`, then `((3 * m : ℕ) : ZMod n)` and `((2 * m + 1 : ℕ) : ZMod n)` are
nontrivial idempotents of `ZMod n`. -/
theorem isNontrivialIdempotent_five_mul_b {n m : ℕ}
    (hn : n = 5 * m) (hm : 2 ≤ m) (hcop : m.Coprime 5)
    (hdvd : (5 : ℤ) ∣ (m : ℤ) - 2 ∨ (5 : ℤ) ∣ (m : ℤ) + 3) :
    IsNontrivialIdempotent ((3 * m : ℕ) : ZMod n) ∧
    IsNontrivialIdempotent ((2 * m + 1 : ℕ) : ZMod n) := by
  have hm2 : (5 : ℤ) ∣ (m : ℤ) - 2 :=
    hdvd.elim id fun h ↦ by
      have hsub := dvd_sub h (dvd_refl (5 : ℤ))
      rwa [show (m : ℤ) + 3 - 5 = (m : ℤ) - 2 by ring] at hsub
  have h5z : (5 : ℤ) ∣ (3 : ℤ) * m - 1 := by
    rw [show (3 : ℤ) * m - 1 = 3 * ((m : ℤ) - 2) + 5 by ring]
    exact dvd_add (dvd_mul_of_dvd_right hm2 3) (dvd_refl 5)
  exact isNontrivialIdempotent_five_mul_aux hn hm hcop (r := 3) (by omega) (by omega) h5z

/-- For `n = 5 * m` with `2 ≤ m` and `m.Coprime 5`, if `(5 : ℤ) ∣ (m : ℤ) - 3` or
`(5 : ℤ) ∣ (m : ℤ) + 2`, then `((2 * m : ℕ) : ZMod n)` and `((3 * m + 1 : ℕ) : ZMod n)` are
nontrivial idempotents of `ZMod n`. -/
theorem isNontrivialIdempotent_five_mul_c {n m : ℕ}
    (hn : n = 5 * m) (hm : 2 ≤ m) (hcop : m.Coprime 5)
    (hdvd : (5 : ℤ) ∣ (m : ℤ) - 3 ∨ (5 : ℤ) ∣ (m : ℤ) + 2) :
    IsNontrivialIdempotent ((2 * m : ℕ) : ZMod n) ∧
    IsNontrivialIdempotent ((3 * m + 1 : ℕ) : ZMod n) := by
  have hm3 : (5 : ℤ) ∣ (m : ℤ) - 3 :=
    hdvd.elim id fun h ↦ by
      have hsub := dvd_sub h (dvd_refl (5 : ℤ))
      rwa [show (m : ℤ) + 2 - 5 = (m : ℤ) - 3 by ring] at hsub
  have h5z : (5 : ℤ) ∣ (2 : ℤ) * m - 1 := by
    rw [show (2 : ℤ) * m - 1 = 2 * ((m : ℤ) - 3) + 5 by ring]
    exact dvd_add (dvd_mul_of_dvd_right hm3 2) (dvd_refl 5)
  exact isNontrivialIdempotent_five_mul_aux hn hm hcop (r := 2) (by omega) (by omega) h5z

/-- For `n = 5 * m` with `2 ≤ m` and `m.Coprime 5`, if `(5 : ℤ) ∣ (m : ℤ) - 4` or
`(5 : ℤ) ∣ (m : ℤ) + 1`, then `((4 * m : ℕ) : ZMod n)` and `((m + 1 : ℕ) : ZMod n)` are nontrivial
idempotents of `ZMod n`. -/
theorem isNontrivialIdempotent_five_mul_d {n m : ℕ}
    (hn : n = 5 * m) (hm : 2 ≤ m) (hcop : m.Coprime 5)
    (hdvd : (5 : ℤ) ∣ (m : ℤ) - 4 ∨ (5 : ℤ) ∣ (m : ℤ) + 1) :
    IsNontrivialIdempotent ((4 * m : ℕ) : ZMod n) ∧
    IsNontrivialIdempotent ((m + 1 : ℕ) : ZMod n) := by
  have hm4 : (5 : ℤ) ∣ (m : ℤ) - 4 :=
    hdvd.elim id fun h ↦ by
      have hsub := dvd_sub h (dvd_refl (5 : ℤ))
      rwa [show (m : ℤ) + 1 - 5 = (m : ℤ) - 4 by ring] at hsub
  have h5z : (5 : ℤ) ∣ (4 : ℤ) * m - 1 := by
    rw [show (4 : ℤ) * m - 1 = 4 * ((m : ℤ) - 4) + 3 * 5 by ring]
    exact dvd_add (dvd_mul_of_dvd_right hm4 4) (dvd_mul_left 5 3)
  simpa only [show 5 - 4 = 1 from rfl, one_mul] using
    isNontrivialIdempotent_five_mul_aux hn hm hcop (r := 4) (by omega) (by omega) h5z

/-- For `n = 165 = 3 * 5 * 11`, `ZMod 165` has `8` idempotent elements in total, of which the
`3 * m` criterion (`m = 55`) exhibits the four distinct idempotents `{0, 1, 55, 111}`. -/
theorem idempotents_165_witness :
    ({0, 1, 55, 111} : Finset (ZMod 165)) ⊆
      Finset.univ.filter (fun e : ZMod 165 ↦ IsIdempotentElem e) ∧
    ({0, 1, 55, 111} : Finset (ZMod 165)).card = 4 ∧
    (Finset.univ.filter (fun e : ZMod 165 ↦ IsIdempotentElem e)).card = 8 := by
  obtain ⟨he, hf⟩ := isNontrivialIdempotent_three_mul_b (n := 165) (m := 55)
    (by norm_num) (by norm_num) (by decide) (Or.inr (by norm_num))
  norm_num at he hf
  have hef : (55 : ZMod 165) ≠ 111 :=
    natCast_ne_of_lt (a := 55) (b := 111) (by norm_num) (by norm_num) (by norm_num)
  have hlt165 : Fact (1 < 165) := ⟨by norm_num⟩
  obtain ⟨hcard4, hsub⟩ := card_four_idempotents_of_nontrivial he hf hef
  have hcard8 : (Finset.univ.filter (fun e : ZMod 165 ↦ IsIdempotentElem e)).card = 8 :=
    card_idempotent_three_prime_pows (p₁ := 3) (p₂ := 5) (p₃ := 11) (α₁ := 1) (α₂ := 1) (α₃ := 1)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (le_refl 1) (le_refl 1) (le_refl 1) (by norm_num)
  exact ⟨fun x hx ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ x, hsub x hx⟩, hcard4, hcard8⟩

/-- For `n = 60 = 2 ^ 2 * 3 * 5`, `ZMod 60` has `8` idempotent elements in total, of which the
`5 * m` criterion (`m = 12`) exhibits the four distinct idempotents `{0, 1, 25, 36}`. -/
theorem idempotents_60_witness :
    ({0, 1, 25, 36} : Finset (ZMod 60)) ⊆
      Finset.univ.filter (fun e : ZMod 60 ↦ IsIdempotentElem e) ∧
    ({0, 1, 25, 36} : Finset (ZMod 60)).card = 4 ∧
    (Finset.univ.filter (fun e : ZMod 60 ↦ IsIdempotentElem e)).card = 8 := by
  obtain ⟨he, hf⟩ := isNontrivialIdempotent_five_mul_b (n := 60) (m := 12)
    (by norm_num) (by norm_num) (by decide) (Or.inl (by norm_num))
  norm_num at he hf
  have hswap : ({0, 1, 25, 36} : Finset (ZMod 60)) = {0, 1, 36, 25} := by
    ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
  have hef : (36 : ZMod 60) ≠ 25 :=
    natCast_ne_of_lt (a := 36) (b := 25) (by norm_num) (by norm_num) (by norm_num)
  have hlt60 : Fact (1 < 60) := ⟨by norm_num⟩
  obtain ⟨hcard4, hsub⟩ := card_four_idempotents_of_nontrivial he hf hef
  rw [← hswap] at hcard4 hsub
  have hcard8 : (Finset.univ.filter (fun e : ZMod 60 ↦ IsIdempotentElem e)).card = 8 :=
    card_idempotent_three_prime_pows (p₁ := 2) (p₂ := 3) (p₃ := 5) (α₁ := 2) (α₂ := 1) (α₃ := 1)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (le_refl 1) (le_refl 1) (by norm_num)
  exact ⟨fun x hx ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ x, hsub x hx⟩, hcard4, hcard8⟩

/-- For `n = 405 = 5 * 9 ^ 2`, the complete set of idempotent elements of `ZMod 405` is
`{0, 1, 81, 325}` and has cardinality `4`. -/
theorem idempotents_405 :
    Finset.univ.filter (fun e : ZMod 405 ↦ IsIdempotentElem e) = {0, 1, 81, 325} ∧
    (Finset.univ.filter (fun e : ZMod 405 ↦ IsIdempotentElem e)).card = 4 := by
  obtain ⟨he, hf⟩ := isNontrivialIdempotent_five_mul_a (n := 405) (m := 81)
    (by norm_num) (by norm_num) (by decide) (Or.inl (by norm_num))
  norm_num at he hf
  have hef : (81 : ZMod 405) ≠ 325 :=
    natCast_ne_of_lt (a := 81) (b := 325) (by norm_num) (by norm_num) (by norm_num)
  have hlt405 : Fact (1 < 405) := ⟨by norm_num⟩
  obtain ⟨hcard4, hsub⟩ := card_four_idempotents_of_nontrivial he hf hef
  have htot : (Finset.univ.filter (fun x : ZMod 405 ↦ IsIdempotentElem x)).card = 4 :=
    card_idempotent_two_prime_pows (n := 405) (p₁ := 5) (p₂ := 3) (α₁ := 1) (α₂ := 4)
      (by norm_num) (by norm_num) (by norm_num) (le_refl 1) (by norm_num) (by norm_num)
  exact ⟨filter_univ_eq_of_subset_of_card_eq hsub hcard4 htot, htot⟩

/-- Recovering the complete set `{0, 1, 6, 10, 15, 16, 21, 25}` of idempotents of `ZMod 30` by
combining the `2 * 15`, `3 * 10`, and `5 * 6` preliminary theorems with the `2 ^ 3 = 8` count. -/
theorem idempotents_thirty_via_prelims :
    IsNontrivialIdempotent (15 : ZMod 30) ∧
    IsNontrivialIdempotent (16 : ZMod 30) ∧
    IsNontrivialIdempotent (10 : ZMod 30) ∧
    IsNontrivialIdempotent (21 : ZMod 30) ∧
    IsNontrivialIdempotent (6 : ZMod 30) ∧
    IsNontrivialIdempotent (25 : ZMod 30) ∧
    Finset.univ.filter (fun e : ZMod 30 ↦ IsIdempotentElem e) =
      {0, 1, 6, 10, 15, 16, 21, 25} := by
  obtain ⟨h15, h16⟩ := isNontrivialIdempotent_two_mul (n := 30) (m := 15)
    (by norm_num) (by norm_num) (by decide)
  obtain ⟨h10, h21⟩ := isNontrivialIdempotent_three_mul_b (n := 30) (m := 10)
    (by norm_num) (by norm_num) (by decide) (Or.inr (by norm_num))
  obtain ⟨h6, h25⟩ := isNontrivialIdempotent_five_mul_a (n := 30) (m := 6)
    (by norm_num) (by norm_num) (by decide) (Or.inl (by norm_num))
  norm_num at h15 h16 h10 h21 h6 h25
  have hsub : ∀ x ∈ ({0, 1, 6, 10, 15, 16, 21, 25} : Finset (ZMod 30)), IsIdempotentElem x := by
    rintro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [IsIdempotentElem.zero, IsIdempotentElem.one, h6.1, h10.1, h15.1, h16.1, h21.1, h25.1]
  have hb_card : ({0, 1, 6, 10, 15, 16, 21, 25} : Finset (ZMod 30)).card = 8 := by decide
  have htot : (Finset.univ.filter (fun e : ZMod 30 ↦ IsIdempotentElem e)).card = 8 :=
    card_idempotent_three_prime_pows (p₁ := 2) (p₂ := 3) (p₃ := 5) (α₁ := 1) (α₂ := 1) (α₃ := 1)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (le_refl 1) (le_refl 1) (le_refl 1) (by norm_num)
  exact ⟨h15, h16, h10, h21, h6, h25,
    filter_univ_eq_of_subset_of_card_eq hsub hb_card htot⟩

end Papers.arxiv_2410_14576
