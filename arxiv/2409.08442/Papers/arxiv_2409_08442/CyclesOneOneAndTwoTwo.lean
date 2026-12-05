module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Varchenko, "Notes on $2D$
   $\mathbb F_p$-Selberg integrals", arXiv:2409.08442 (v1), https://arxiv.org/abs/2409.08442.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Enumerative.MorrisIdentity.Morris
public import PaperLib.NumberTheory.ExponentialSum.FpSelbergIntegral.Basic
public import PaperLib.NumberTheory.ExponentialSum.FpSelbergIntegral.HigherDim

import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# $2D$ $\mathbb{F}_p$-Selberg Integrals over the Cycles $[1, 1]_p$ and $[2, 2]_p$

This module formalizes the exact evaluation and vanishing criteria for the $2$-dimensional
$\mathbb{F}_p$-Selberg integrals $\bar S(a, b, c; 1, 1)$ and $\bar S(a, b, c; 2, 2)$ and their
integer polynomial lifts $S(a, b, c; 1, 1)$ and $S(a, b, c; 2, 2)$ over `ℤ` and `ZMod p` in
`arXiv:2409.08442v1`, proved under standard Lean axioms.

Using the Morris constant-term bridge (`MvPolynomial.fpIntegral_one_selbergMasterPoly_int_eq_morris`
and its `[2, 2]_p` counterpart `selbergInt2D_two_two_eq_morris`), we prove the cleared-denominator
integer factorial identities, cancel prime factors in `ℤ` prior to reduction modulo `p`, and
apply Wilson factorial complement identities in `ZMod p` to classify all non-vanishing regimes and
exact values.

## Main declarations

* `Papers.arxiv_2409_08442.fpSelbergIntegral_two_one_one_eq`,
  `Papers.arxiv_2409_08442.fpSelbergIntegral_two_eq_intCast`: identification with
  `MvPolynomial.fpSelbergIntegral₁` and integer lift compatibility.
* `Papers.arxiv_2409_08442.selbergInt2D_one_one_eq_zero_of_prime_le`,
  `Papers.arxiv_2409_08442.selbergInt2D_one_one_eq_zero_of_add_lt`,
  `Papers.arxiv_2409_08442.selbergInt2D_one_one_eq_zero_of_add_le`,
  `Papers.arxiv_2409_08442.fpSelberg2D_one_one_eq_zero_of_prime_le`,
  `Papers.arxiv_2409_08442.fpSelberg2D_one_one_eq_zero_of_add_le`,
  `Papers.arxiv_2409_08442.lem_i11`: vanishing criteria for $[1, 1]_p$.
* `Papers.arxiv_2409_08442.selbergInt2D_one_one_eq_morris`,
  `Papers.arxiv_2409_08442.selbergInt2D_one_one_mul_factorial`: exact Morris constant-term and
  cleared-denominator integer factorial identities for $S(a, b, c; 1, 1)$.
* `Papers.arxiv_2409_08442.thm_2d1_i`, `Papers.arxiv_2409_08442.thm_2d1_i_ne_zero_iff`,
  `Papers.arxiv_2409_08442.thm_2d1_ii`, `Papers.arxiv_2409_08442.thm_2d1_ii_ne_zero_iff`,
  `Papers.arxiv_2409_08442.thm_2d1_iii`, `Papers.arxiv_2409_08442.thm_2d1`: complete
  evaluation and vanishing trichotomy for $\bar S(a, b, c; 1, 1)$.
* `Papers.arxiv_2409_08442.selbergInt2D_two_two_eq_zero_of_add_le`,
  `Papers.arxiv_2409_08442.selbergInt2D_two_two_eq_zero_of_add_left_le`,
  `Papers.arxiv_2409_08442.selbergInt2D_two_two_eq_zero_of_add_right_le`,
  `Papers.arxiv_2409_08442.fpSelberg2D_two_two_eq_zero_of_add_le`,
  `Papers.arxiv_2409_08442.lem_i22`: vanishing criteria for $[2, 2]_p$.
* `Papers.arxiv_2409_08442.selbergInt2D_two_two_eq_morrisShift`,
  `Papers.arxiv_2409_08442.selbergInt2D_two_two_eq_morris`,
  `Papers.arxiv_2409_08442.selbergInt2D_two_two_mul_factorial`: exact Morris constant-term and
  cleared-denominator integer factorial identities for $S(a, b, c; 2, 2)$.
* `Papers.arxiv_2409_08442.thm_2d2_i`, `Papers.arxiv_2409_08442.thm_2d2_i_ne_zero_iff`,
  `Papers.arxiv_2409_08442.thm_2d2_ii`, `Papers.arxiv_2409_08442.thm_2d2_ii_ne_zero`,
  `Papers.arxiv_2409_08442.thm_2d2`: complete evaluation and non-vanishing characterization for
  $\bar S(a, b, c; 2, 2)$.

## Source correspondence

* `main.tex`:
  - Section 3.3 (`[1, 1]_p`), `\label{lem i11}`:
    `selbergInt2D_one_one_eq_zero_of_prime_le`, `selbergInt2D_one_one_eq_zero_of_add_le`,
    `lem_i11`, `fpSelberg2D_one_one_eq_zero_of_disj`.
  - Section 3.3, `\label{SnMM}`:
    `selbergInt2D_one_one_eq_morris`, `selbergInt2D_one_one_mul_factorial`.
  - Section 3.3, `\label{thm 2d1}`:
    `thm_2d1_i`, `thm_2d1_i_ne_zero_iff`, `thm_2d1_ii`, `thm_2d1_ii_ne_zero_iff`,
    `thm_2d1_iii`, `thm_2d1`.
  - Section 3.4 (`[2, 2]_p`), `\label{lem i22}`:
    `selbergInt2D_two_two_eq_zero_of_add_le`, `selbergInt2D_two_two_eq_zero_of_add_left_le`,
    `selbergInt2D_two_two_eq_zero_of_add_right_le`, `lem_i22`,
    `fpSelberg2D_two_two_eq_zero_of_disj`.
  - Section 3.4, `\label{SnMM22}`:
    `selbergInt2D_two_two_eq_morrisShift`, `selbergInt2D_two_two_eq_morris`,
    `selbergInt2D_two_two_mul_factorial`.
  - Section 3.4, `\label{thm 2d2}`:
    `thm_2d2_i`, `thm_2d2_i_ne_zero_iff`, `thm_2d2_ii`, `thm_2d2_ii_ne_zero`, `thm_2d2`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2409_08442

open scoped Nat
open PaperLib

section Helpers

private theorem finTwo_one_one : (![1, 1] : Fin 2 → ℕ) = fun _ ↦ 1 := by
  ext i
  fin_cases i <;> rfl

/-- The $2$-dimensional $\mathbb{F}_p$-Selberg integral over `![1, 1]` coincides with
`MvPolynomial.fpSelbergIntegral₁ p 2 a b c`. -/
theorem fpSelbergIntegral_two_one_one_eq (p a b c : ℕ) :
    MvPolynomial.fpSelbergIntegral p 2 a b c ![1, 1] =
      MvPolynomial.fpSelbergIntegral₁ p 2 a b c := by
  rw [MvPolynomial.fpSelbergIntegral₁_def, finTwo_one_one]

/-- Reduction of the integer Selberg integral coefficient modulo `p` yields
`MvPolynomial.fpSelbergIntegral`. -/
theorem fpSelbergIntegral_two_eq_intCast (p a b c l₁ l₂ : ℕ) :
    MvPolynomial.fpSelbergIntegral p 2 a b c ![l₁, l₂] =
      ((MvPolynomial.fpIntegral p ![l₁, l₂]
        (MvPolynomial.selbergMasterPoly (R := ℤ) 2 a b c) : ℤ) : ZMod p) := by
  change MvPolynomial.fpIntegral p ![l₁, l₂] (MvPolynomial.selbergMasterPoly 2 a b c) =
    (Int.castRingHom (ZMod p))
      (MvPolynomial.fpIntegral p ![l₁, l₂] (MvPolynomial.selbergMasterPoly (R := ℤ) 2 a b c))
  rw [MvPolynomial.map_fpIntegral, MvPolynomial.map_selbergMasterPoly]

private theorem finsupp_sum_apply {ι σ M : Type*} [AddCommMonoid M] (s : Finset ι)
    (f : ι → σ →₀ M) (k : σ) :
    (∑ i ∈ s, f i) k = ∑ i ∈ s, f i k := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Finsupp.add_apply, ih]

private theorem prod_single_one {ι M R : Type*} [AddCommMonoid M] [CommSemiring R]
    (s : Finset ι) (g : ι → M) :
    (∏ i ∈ s, (AddMonoidAlgebra.single (g i) (1 : R))) =
      AddMonoidAlgebra.single (∑ i ∈ s, g i) (1 : R) := by
  classical
  induction s using Finset.induction with
  | empty => simp [AddMonoidAlgebra.one_def]
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, AddMonoidAlgebra.single_mul_single,
      one_mul]

private theorem constantTerm_single_neg_mul {σ R : Type*} [CommSemiring R]
    (u : σ →₀ ℤ) (f : MvLaurentPolynomial σ R) :
    MvLaurentPolynomial.constantTerm (AddMonoidAlgebra.single (-u) (1 : R) * f) = f.coeff u := by
  classical
  induction f using MvLaurentPolynomial.induction_on' with
  | h_single v r =>
    rw [AddMonoidAlgebra.single_mul_single, one_mul,
      MvLaurentPolynomial.constantTerm_single (σ := σ),
      AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
    have heq : -u + v = 0 ↔ v = u := by
      rw [neg_add_eq_zero, eq_comm]
    simp only [heq, eq_comm]
  | h_add p q hp hq =>
    rw [mul_add, MvLaurentPolynomial.constantTerm_add, hp, hq,
      AddMonoidAlgebra.coeff_add, Finsupp.add_apply]

private theorem coeff_toLaurentAlg_mapRange {σ R : Type*} [CommSemiring R]
    (P : MvPolynomial σ R) (m : σ →₀ ℕ) :
    (MvLaurentPolynomial.toLaurentAlg P).coeff (m.mapRange Int.ofNat rfl) = P.coeff m := by
  classical
  induction P using MvPolynomial.induction_on' with
  | monomial s r =>
    rw [MvLaurentPolynomial.toLaurentAlg_monomial, AddMonoidAlgebra.coeff_single,
      Finsupp.single_apply, MvPolynomial.coeff_monomial]
    have hinj : s.mapRange Int.ofNat rfl = m.mapRange Int.ofNat rfl ↔ s = m :=
      (Finsupp.mapRange_injective Int.ofNat rfl Nat.cast_injective).eq_iff
    simp only [hinj]
  | add p q hp hq =>
    rw [map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hp, hq]
    change _ = ((p : AddMonoidAlgebra R (σ →₀ ℕ)) + q).coeff m
    rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply]

private theorem zmod_neg_one_pow_prime (p : ℕ) [hp : Fact p.Prime] :
    (-1 : ZMod p) ^ p = -1 := by
  rcases hp.out.eq_two_or_odd' with rfl | hodd
  · rw [neg_one_sq, eq_neg_iff_add_eq_zero, one_add_one_eq_two]
    exact ZMod.natCast_self 2
  · exact hodd.neg_one_pow

private theorem zmod_neg_one_pow_eq_neg_one_of_add_prime (p k m : ℕ) [hp : Fact p.Prime]
    (h : k + p = 2 * m) : (-1 : ZMod p) ^ k = -1 := by
  have h1 : (-1 : ZMod p) ^ k * (-1 : ZMod p) ^ p = 1 := by
    rw [← pow_add, h, pow_mul, neg_one_sq, one_pow]
  rw [zmod_neg_one_pow_prime] at h1
  exact mul_right_cancel₀ (by norm_num : (-1 : ZMod p) ≠ 0) (h1.trans (by ring))

private theorem zmod_neg_one_pow_sign_2d2 (p a c : ℕ) [hp : Fact p.Prime] (hac : p ≤ a + c) :
    (-1 : ZMod p) ^ c * ((-1 : ZMod p) ^ (a + 1) * (-1 : ZMod p) ^ (a + c - p + 1)) = -1 := by
  rw [← pow_add, ← pow_add]
  exact zmod_neg_one_pow_eq_neg_one_of_add_prime p (c + (a + 1 + (a + c - p + 1)))
    (a + c + 1) (by omega)

private theorem factorial_sub_mul_factorial (p a k : ℕ) [hp : Fact p.Prime]
    (h : a + k = p - 1) :
    (((k ! : ℕ) : ZMod p) * ((a ! : ℕ) : ZMod p)) = (-1 : ZMod p) ^ (a + 1) := by
  rw [mul_comm]
  exact ZMod.factorial_mul_factorial_eq_neg_one_pow h

private theorem factorial_two_mul_div_cast_eq (p c : ℕ) [hp : Fact p.Prime] (hc : c < p) :
    (((2 * c)! / c ! : ℕ) : ZMod p) =
      (((2 * c)! : ℕ) : ZMod p) / ((c ! : ℕ) : ZMod p) := by
  have hc_ne : ((c ! : ℕ) : ZMod p) ≠ 0 := ZMod.factorial_cast_ne_zero_of_lt hc
  have hdvd : c ! ∣ (2 * c)! := Nat.factorial_dvd_factorial (by omega)
  have hnat : c ! * ((2 * c)! / c !) = (2 * c)! := Nat.mul_div_cancel' hdvd
  have hcast := congrArg (fun n : ℕ ↦ (n : ZMod p)) hnat
  push_cast at hcast
  exact (eq_div_iff hc_ne).mpr (by simpa [mul_comm] using hcast)

private theorem factorial_two_mul_div_ne_zero_iff (p c : ℕ) [hp : Fact p.Prime] (hc : c < p) :
    (((2 * c)! / c ! : ℕ) : ZMod p) ≠ 0 ↔ 2 * c < p := by
  rw [factorial_two_mul_div_cast_eq p c hc]
  have hc_ne : ((c ! : ℕ) : ZMod p) ≠ 0 := ZMod.factorial_cast_ne_zero_of_lt hc
  rw [div_ne_zero_iff]
  refine ⟨fun ⟨h2c, _⟩ ↦ ?_, fun hlt ↦ ⟨ZMod.factorial_cast_ne_zero_of_lt hlt, hc_ne⟩⟩
  by_contra hle
  rw [not_lt] at hle
  exact h2c ((ZMod.natCast_eq_zero_iff _ _).mpr (hp.out.dvd_factorial.mpr hle))

private theorem factorial_two_mul_div_div_prime (p c : ℕ) [hp : Fact p.Prime]
    (hc : c < p) (hpc : p ≤ 2 * c) :
    p ∣ (2 * c)! / c ! ∧
      ((((2 * c)! / c ! / p : ℕ) : ZMod p)) =
        -((((2 * c - p)! : ℕ) : ZMod p) / ((c ! : ℕ) : ZMod p)) := by
  have hdvd_c : c ! ∣ (2 * c)! := Nat.factorial_dvd_factorial (by omega)
  have hmul_c : c ! * ((2 * c)! / c !) = (2 * c)! := Nat.mul_div_cancel' hdvd_c
  have hp_dvd_2c : p ∣ (2 * c)! := hp.out.dvd_factorial.mpr hpc
  have hp_not_c : ¬p ∣ c ! := mt hp.out.dvd_factorial.mp (not_le_of_gt hc)
  have hp_dvd_q : p ∣ (2 * c)! / c ! := by
    have hmul_dvd : p ∣ c ! * ((2 * c)! / c !) := by rwa [hmul_c]
    exact (hp.out.dvd_mul.mp hmul_dvd).resolve_left hp_not_c
  refine ⟨hp_dvd_q, ?_⟩
  have hmul_q : p * ((2 * c)! / c ! / p) = (2 * c)! / c ! := Nat.mul_div_cancel' hp_dvd_q
  have hmul_2c : p * ((2 * c)! / p) = (2 * c)! := Nat.mul_div_cancel' hp_dvd_2c
  have hnat_eq : p * (c ! * ((2 * c)! / c ! / p)) = p * ((2 * c)! / p) := by
    calc
      p * (c ! * ((2 * c)! / c ! / p)) = c ! * (p * ((2 * c)! / c ! / p)) := by ring
      _ = c ! * ((2 * c)! / c !) := by rw [hmul_q]
      _ = (2 * c)! := hmul_c
      _ = p * ((2 * c)! / p) := hmul_2c.symm
  have hcancel : c ! * ((2 * c)! / c ! / p) = (2 * c)! / p :=
    Nat.mul_left_cancel hp.out.pos hnat_eq
  have hcast := congrArg (fun n : ℕ ↦ (n : ZMod p)) hcancel
  simp only [Nat.cast_mul] at hcast
  rw [ZMod.factorial_div_prime_eq_neg_factorial_sub hpc, mul_comm] at hcast
  have hc_ne : ((c ! : ℕ) : ZMod p) ≠ 0 := ZMod.factorial_cast_ne_zero_of_lt hc
  have hdiv := (eq_div_iff hc_ne).mpr hcast
  simpa [neg_div] using hdiv

private theorem morrisPoly_two_mul_factorial_cancel (α β c : ℕ) :
    (MvLaurentPolynomial.morrisPoly 2 α β c).constantTerm *
        (((α ! * β ! * (α + c)! * (β + c)! : ℕ) : ℤ)) =
      ((((2 * c)! / c ! * (α + β)! * (α + β + c)! : ℕ) : ℤ)) := by
  have hmor := MvLaurentPolynomial.constantTerm_morrisPoly_mul_factorial 2 α β c
  have hrange : ∀ f : ℕ → ℤ, (∏ j ∈ Finset.range 2, f j) = f 0 * f 1 := fun f ↦ by
    rw [Finset.prod_range_succ, Finset.prod_range_one]
  rw [hrange, hrange] at hmor
  have hdiv : c ! * ((2 * c)! / c !) = (2 * c)! :=
    Nat.mul_div_cancel' (Nat.factorial_dvd_factorial (by omega))
  have hL :
      ((c ! * (α + 0 * c)! * (β + 0 * c)! : ℕ) : ℤ) *
          ((c ! * (α + 1 * c)! * (β + 1 * c)! : ℕ) : ℤ) =
        ((c ! : ℤ) * (c ! : ℤ)) * (((α ! * β ! * (α + c)! * (β + c)! : ℕ) : ℤ)) := by
    simp only [zero_mul, add_zero, one_mul]
    push_cast
    ring
  have hR :
      (((1 * c)! * (α + β + 0 * c)! : ℕ) : ℤ) * (((2 * c)! * (α + β + 1 * c)! : ℕ) : ℤ) =
        ((c ! : ℤ) * (c ! : ℤ)) *
          ((((2 * c)! / c ! * (α + β)! * (α + β + c)! : ℕ) : ℤ)) := by
    simp only [one_mul, zero_mul, add_zero]
    have hdiv_z : ((2 * c)! : ℤ) = (c ! : ℤ) * (((2 * c)! / c ! : ℕ) : ℤ) := by
      exact_mod_cast hdiv.symm
    simp only [Nat.cast_mul]
    rw [hdiv_z]
    ring
  rw [hL, hR] at hmor
  have hc_ne : ((c ! : ℤ) * (c ! : ℤ)) ≠ 0 := by
    refine mul_ne_zero ?_ ?_ <;> exact Int.natCast_ne_zero.mpr (Nat.factorial_ne_zero c)
  apply mul_left_cancel₀ hc_ne
  calc
    (c ! : ℤ) * (c ! : ℤ) *
        ((MvLaurentPolynomial.morrisPoly 2 α β c).constantTerm *
          (((α ! * β ! * (α + c)! * (β + c)! : ℕ) : ℤ)))
      = (MvLaurentPolynomial.morrisPoly 2 α β c).constantTerm *
          ((c ! : ℤ) * (c ! : ℤ) * (((α ! * β ! * (α + c)! * (β + c)! : ℕ) : ℤ))) := by ring
    _ = (c ! : ℤ) * (c ! : ℤ) *
          ((((2 * c)! / c ! * (α + β)! * (α + β + c)! : ℕ) : ℤ)) := hmor

end Helpers

section CycleOneOne

/-- Vanishing of the integer $[1, 1]_p$-Selberg coefficient $S(a, b, c; 1, 1)$ when $p \le a + c$
and $1 \le p$. -/
theorem selbergInt2D_one_one_eq_zero_of_prime_le (p a b c : ℕ) (hp : 1 ≤ p) (hac : p ≤ a + c) :
    MvPolynomial.fpIntegral p ![1, 1]
      (MvPolynomial.selbergMasterPoly (R := ℤ) 2 a b c) = 0 := by
  rw [MvPolynomial.fpIntegral_def, ← MvPolynomial.notMem_support_iff]
  intro hm
  have hle := MvPolynomial.sum_le_of_mem_support_selbergMasterPoly (R := ℤ) 2 a b c hm
  have hm_sum :
      (∑ i : Fin 2, (Finsupp.equivFunOnFinite.symm (fun j : Fin 2 ↦ ![1, 1] j * p - 1)) i) =
        2 * (p - 1) := by
    change (![1, 1] : Fin 2 → ℕ) 0 * p - 1 + ((![1, 1] : Fin 2 → ℕ) 1 * p - 1) = 2 * (p - 1)
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, one_mul]
    omega
  rw [hm_sum] at hle
  omega

/-- Vanishing of the integer $[1, 1]_p$-Selberg coefficient $S(a, b, c; 1, 1)$ when
$a + b + c < p - 1$. -/
theorem selbergInt2D_one_one_eq_zero_of_add_lt (p a b c : ℕ) (habc : a + b + c < p - 1) :
    MvPolynomial.fpIntegral p ![1, 1]
      (MvPolynomial.selbergMasterPoly (R := ℤ) 2 a b c) = 0 := by
  refine MvPolynomial.fpIntegral_eq_zero_of_totalDegree_lt p ![1, 1] ?_
  refine lt_of_le_of_lt (MvPolynomial.totalDegree_selbergMasterPoly_le (R := ℤ) 2 a b c) ?_
  rw [Fin.sum_univ_two]
  have h0 : (![1, 1] : Fin 2 → ℕ) 0 = 1 := rfl
  have h1 : (![1, 1] : Fin 2 → ℕ) 1 = 1 := rfl
  rw [h0, h1]
  omega

/-- Vanishing of the integer $[1, 1]_p$-Selberg coefficient $S(a, b, c; 1, 1)$ when
$a + b + c \le p - 2$ and $2 \le p$. -/
theorem selbergInt2D_one_one_eq_zero_of_add_le (p a b c : ℕ) (hp : 2 ≤ p)
    (habc : a + b + c ≤ p - 2) :
    MvPolynomial.fpIntegral p ![1, 1]
      (MvPolynomial.selbergMasterPoly (R := ℤ) 2 a b c) = 0 :=
  selbergInt2D_one_one_eq_zero_of_add_lt p a b c (by omega)

/-- Vanishing of $\bar S(a, b, c; 1, 1)$ in `ZMod p` when $p \le a + c$ and $1 \le p$. -/
theorem fpSelberg2D_one_one_eq_zero_of_prime_le (p a b c : ℕ) (hp : 1 ≤ p) (hac : p ≤ a + c) :
    MvPolynomial.fpSelbergIntegral p 2 a b c ![1, 1] = 0 := by
  rw [fpSelbergIntegral_two_eq_intCast, selbergInt2D_one_one_eq_zero_of_prime_le p a b c hp hac,
    Int.cast_zero]

/-- Vanishing of $\bar S(a, b, c; 1, 1)$ in `ZMod p` when $a + b + c \le p - 2$ and $2 \le p$. -/
theorem fpSelberg2D_one_one_eq_zero_of_add_le (p a b c : ℕ) (hp : 2 ≤ p)
    (habc : a + b + c ≤ p - 2) :
    MvPolynomial.fpSelbergIntegral p 2 a b c ![1, 1] = 0 := by
  rw [fpSelbergIntegral_two_eq_intCast, selbergInt2D_one_one_eq_zero_of_add_le p a b c hp habc,
    Int.cast_zero]

/-- Combined vanishing criterion for the integer $[1, 1]_p$-Selberg coefficient:
$S(a, b, c; 1, 1) = 0$ whenever $p \le a + c$ or $a + b + c \le p - 2$ for a prime `p`. -/
theorem lem_i11 (p a b c : ℕ) [hp : Fact p.Prime]
    (h : p ≤ a + c ∨ a + b + c ≤ p - 2) :
    MvPolynomial.fpIntegral p ![1, 1]
      (MvPolynomial.selbergMasterPoly (R := ℤ) 2 a b c) = 0 := by
  rcases h with hac | habc
  · exact selbergInt2D_one_one_eq_zero_of_prime_le p a b c hp.out.pos hac
  · exact selbergInt2D_one_one_eq_zero_of_add_le p a b c hp.out.two_le habc

/-- Combined vanishing criterion for $\bar S(a, b, c; 1, 1)$ in `ZMod p` when $p \le a + c$ or
$a + b + c \le p - 2$. -/
theorem fpSelberg2D_one_one_eq_zero_of_disj (p a b c : ℕ) [hp : Fact p.Prime]
    (h : p ≤ a + c ∨ a + b + c ≤ p - 2) :
    MvPolynomial.fpSelbergIntegral p 2 a b c ![1, 1] = 0 := by
  rw [fpSelbergIntegral_two_eq_intCast, lem_i11 p a b c h, Int.cast_zero]

/-- Exact Morris constant-term bridge for the integer $[1, 1]_p$-Selberg coefficient
$S(a, b, c; 1, 1)$ when $1 \le p$, $a + c \le p - 1$, and $p - 1 \le a + b + c$. -/
theorem selbergInt2D_one_one_eq_morris (p a b c : ℕ) (hp : 1 ≤ p)
    (hac : a + c ≤ p - 1) (hlo : p - 1 ≤ a + b + c) :
    (-1 : ℤ) ^ (c + 2 * (p - 1 - a - c)) *
        MvPolynomial.fpIntegral p ![1, 1]
          (MvPolynomial.selbergMasterPoly (R := ℤ) 2 a b c) =
      (MvLaurentPolynomial.morrisPoly 2 (a + b + c + 1 - p) (p - 1 - a - c) c).constantTerm := by
  have h := MvPolynomial.fpIntegral_one_selbergMasterPoly_int_eq_morris p 2 a b c hp
    (by simpa using hac) (by simpa using hlo)
  simpa [finTwo_one_one, Nat.choose_two_right] using h

/-- Cleared-denominator integer factorial identity for $S(a, b, c; 1, 1)$ via Morris' identity. -/
theorem selbergInt2D_one_one_mul_factorial (p a b c : ℕ) (hp : 1 ≤ p)
    (hac : a + c ≤ p - 1) (hlo : p - 1 ≤ a + b + c) :
    MvPolynomial.fpIntegral p ![1, 1] (MvPolynomial.selbergMasterPoly (R := ℤ) 2 a b c) *
        ((((p - 1 - a)! * (p - 1 - a - c)! * (a + b + c + 1 - p)! *
          (a + b + 2 * c + 1 - p)! : ℕ) : ℤ)) =
      (-1 : ℤ) ^ c * (((((2 * c)! / c !) * b ! * (b + c)! : ℕ) : ℤ)) := by
  set α := a + b + c + 1 - p
  set β := p - 1 - a - c
  have hαβ : α + β = b := by omega
  have hαc : α + c = a + b + 2 * c + 1 - p := by omega
  have hβc : β + c = p - 1 - a := by omega
  have hbridge := selbergInt2D_one_one_eq_morris p a b c hp hac hlo
  have hmor := morrisPoly_two_mul_factorial_cancel α β c
  rw [← hbridge] at hmor
  have hsign2 : (-1 : ℤ) ^ (c + 2 * β) = (-1 : ℤ) ^ c := by
    rw [pow_add, pow_mul, neg_one_sq, one_pow, mul_one]
  rw [hsign2, hαβ, hαc, hβc] at hmor
  have hmul := congrArg ((-1 : ℤ) ^ c * ·) hmor
  have hsq : (-1 : ℤ) ^ c * (-1 : ℤ) ^ c = 1 := by
    rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
  calc
    MvPolynomial.fpIntegral p ![1, 1] (MvPolynomial.selbergMasterPoly (R := ℤ) 2 a b c) *
        ((((p - 1 - a)! * (p - 1 - a - c)! * (a + b + c + 1 - p)! *
          (a + b + 2 * c + 1 - p)! : ℕ) : ℤ))
      = ((-1 : ℤ) ^ c * (-1 : ℤ) ^ c) *
          (MvPolynomial.fpIntegral p ![1, 1]
            (MvPolynomial.selbergMasterPoly (R := ℤ) 2 a b c) *
            ((((p - 1 - a)! * (p - 1 - a - c)! * (a + b + c + 1 - p)! *
              (a + b + 2 * c + 1 - p)! : ℕ) : ℤ))) := by
          rw [hsq, one_mul]
    _ = (-1 : ℤ) ^ c *
          ((-1 : ℤ) ^ c *
            MvPolynomial.fpIntegral p ![1, 1]
              (MvPolynomial.selbergMasterPoly (R := ℤ) 2 a b c) *
            (((α ! * β ! * (a + b + 2 * c + 1 - p)! * (p - 1 - a)! : ℕ) : ℤ))) := by
          dsimp only [α, β]
          push_cast
          ring
    _ = (-1 : ℤ) ^ c * (((((2 * c)! / c !) * b ! * (b + c)! : ℕ) : ℤ)) := by
          rw [hmul]

/-- Evaluation of $\bar S(a, b, c; 1, 1)$ when $a + c \le p - 1$, $a + b + c \ge p - 1$, and
$b + c \le p - 1$. -/
theorem thm_2d1_i (p a b c : ℕ) [hp : Fact p.Prime]
    (hac : a + c ≤ p - 1) (hlo : p - 1 ≤ a + b + c) (hbc : b + c ≤ p - 1) :
    MvPolynomial.fpSelbergIntegral₁ p 2 a b c =
      (((2 * c)! / c ! : ℕ) : ZMod p) *
        ((((a ! : ℕ) : ZMod p) * (((a + c)! : ℕ) : ZMod p) *
            ((b ! : ℕ) : ZMod p) * (((b + c)! : ℕ) : ZMod p)) /
          ((((a + b + c + 1 - p)! : ℕ) : ZMod p) *
            (((a + b + 2 * c + 1 - p)! : ℕ) : ZMod p))) := by
  have hp1 : 1 ≤ p := hp.out.pos
  have hhi : a + b + 2 * c < 2 * p - 1 := by omega
  exact MvPolynomial.fpSelbergIntegral₁_two_eq p a b c hlo hhi

/-- Non-vanishing criterion for $\bar S(a, b, c; 1, 1)$ in the regime $b + c \le p - 1$: it is
nonzero modulo `p` if and only if $2c < p$. -/
theorem thm_2d1_i_ne_zero_iff (p a b c : ℕ) [hp : Fact p.Prime]
    (hap : a < p) (hbp : b < p) (hcp : c < p)
    (hac : a + c ≤ p - 1) (hlo : p - 1 ≤ a + b + c) (hbc : b + c ≤ p - 1) :
    MvPolynomial.fpSelbergIntegral₁ p 2 a b c ≠ 0 ↔ 2 * c < p := by
  rw [thm_2d1_i p a b c hac hlo hbc]
  have hp1 : 1 ≤ p := hp.out.pos
  have ha_ne : ((a ! : ℕ) : ZMod p) ≠ 0 := ZMod.factorial_cast_ne_zero_of_lt hap
  have hac_ne : (((a + c)! : ℕ) : ZMod p) ≠ 0 := ZMod.factorial_cast_ne_zero_of_lt (by omega)
  have hb_ne : ((b ! : ℕ) : ZMod p) ≠ 0 := ZMod.factorial_cast_ne_zero_of_lt hbp
  have hbc_ne : (((b + c)! : ℕ) : ZMod p) ≠ 0 := ZMod.factorial_cast_ne_zero_of_lt (by omega)
  have hd1_ne : (((a + b + c + 1 - p)! : ℕ) : ZMod p) ≠ 0 :=
    ZMod.factorial_cast_ne_zero_of_lt (by omega)
  have hd2_ne : (((a + b + 2 * c + 1 - p)! : ℕ) : ZMod p) ≠ 0 :=
    ZMod.factorial_cast_ne_zero_of_lt (by omega)
  have hfrac_ne :
      ((((a ! : ℕ) : ZMod p) * (((a + c)! : ℕ) : ZMod p) *
          ((b ! : ℕ) : ZMod p) * (((b + c)! : ℕ) : ZMod p)) /
        ((((a + b + c + 1 - p)! : ℕ) : ZMod p) *
          (((a + b + 2 * c + 1 - p)! : ℕ) : ZMod p))) ≠ 0 :=
    div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ha_ne hac_ne) hb_ne) hbc_ne)
      (mul_ne_zero hd1_ne hd2_ne)
  rw [mul_ne_zero_iff, and_iff_left hfrac_ne]
  exact factorial_two_mul_div_ne_zero_iff p c hcp

/-- Evaluation of $\bar S(a, b, c; 1, 1)$ when $a + c \le p - 1$, $p \le b + c$, and
$2p - 1 \le a + b + 2c$. -/
theorem thm_2d1_ii (p a b c : ℕ) [hp : Fact p.Prime]
    (hap : a < p) (hbp : b < p) (hcp : c < p)
    (hac : a + c ≤ p - 1) (hlo : p - 1 ≤ a + b + c)
    (hbc : p ≤ b + c) (h2c : 2 * p - 1 ≤ a + b + 2 * c) :
    MvPolynomial.fpSelbergIntegral₁ p 2 a b c =
      (((2 * c)! / c ! : ℕ) : ZMod p) *
        ((((a ! : ℕ) : ZMod p) * (((a + c)! : ℕ) : ZMod p) *
            ((b ! : ℕ) : ZMod p) * (((b + c - p)! : ℕ) : ZMod p)) /
          ((((a + b + c + 1 - p)! : ℕ) : ZMod p) *
            (((a + b + 2 * c + 1 - 2 * p)! : ℕ) : ZMod p))) := by
  have hp1 : 1 ≤ p := hp.out.pos
  have hint := selbergInt2D_one_one_mul_factorial p a b c hp1 hac hlo
  have hdvd_bc : p ∣ (b + c)! := hp.out.dvd_factorial.mpr hbc
  have hdvd_d2 : p ∣ (a + b + 2 * c + 1 - p)! := hp.out.dvd_factorial.mpr (by omega)
  have hbc_fac : (b + c)! = p * ((b + c)! / p) := (Nat.mul_div_cancel' hdvd_bc).symm
  have hd2_fac : (a + b + 2 * c + 1 - p)! = p * ((a + b + 2 * c + 1 - p)! / p) :=
    (Nat.mul_div_cancel' hdvd_d2).symm
  have hcancel_p :
      MvPolynomial.fpIntegral p ![1, 1] (MvPolynomial.selbergMasterPoly (R := ℤ) 2 a b c) *
          ((((p - 1 - a)! * (p - 1 - a - c)! * (a + b + c + 1 - p)! *
            ((a + b + 2 * c + 1 - p)! / p) : ℕ) : ℤ)) =
        (-1 : ℤ) ^ c * (((((2 * c)! / c !) * b ! * ((b + c)! / p) : ℕ) : ℤ)) := by
    have hpz_ne : (p : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hp.out.ne_zero
    apply mul_left_cancel₀ hpz_ne
    have hL :
        (p : ℤ) * (MvPolynomial.fpIntegral p ![1, 1]
            (MvPolynomial.selbergMasterPoly (R := ℤ) 2 a b c) *
            ((((p - 1 - a)! * (p - 1 - a - c)! * (a + b + c + 1 - p)! *
              ((a + b + 2 * c + 1 - p)! / p) : ℕ) : ℤ))) =
          MvPolynomial.fpIntegral p ![1, 1]
            (MvPolynomial.selbergMasterPoly (R := ℤ) 2 a b c) *
            ((((p - 1 - a)! * (p - 1 - a - c)! * (a + b + c + 1 - p)! *
              (a + b + 2 * c + 1 - p)! : ℕ) : ℤ)) := by
      have hd2_z : ((a + b + 2 * c + 1 - p)! : ℤ) =
          (p : ℤ) * (((a + b + 2 * c + 1 - p)! / p : ℕ) : ℤ) := by
        exact_mod_cast hd2_fac
      simp only [Nat.cast_mul]
      rw [hd2_z]
      ring
    have hR :
        (p : ℤ) * ((-1 : ℤ) ^ c * (((((2 * c)! / c !) * b ! * ((b + c)! / p) : ℕ) : ℤ))) =
          (-1 : ℤ) ^ c * (((((2 * c)! / c !) * b ! * (b + c)! : ℕ) : ℤ)) := by
      have hbc_z : ((b + c)! : ℤ) = (p : ℤ) * (((b + c)! / p : ℕ) : ℤ) := by
        exact_mod_cast hbc_fac
      simp only [Nat.cast_mul]
      rw [hbc_z]
      ring
    rw [hL, hR]
    exact hint
  have hcast := congrArg (fun z : ℤ ↦ (z : ZMod p)) hcancel_p
  simp only [Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one, Int.cast_natCast,
    Nat.cast_mul] at hcast
  rw [← fpSelbergIntegral_two_eq_intCast, fpSelbergIntegral_two_one_one_eq] at hcast
  rw [ZMod.factorial_div_prime_eq_neg_factorial_sub (by omega : p ≤ a + b + 2 * c + 1 - p),
    ZMod.factorial_div_prime_eq_neg_factorial_sub hbc] at hcast
  have hsub_d2 : a + b + 2 * c + 1 - p - p = a + b + 2 * c + 1 - 2 * p := by omega
  rw [hsub_d2] at hcast
  have hmul_a := congrArg (· * (((a ! : ℕ) : ZMod p) * (((a + c)! : ℕ) : ZMod p))) hcast
  have hcomp_a :
      (((p - 1 - a)! : ℕ) : ZMod p) * ((a ! : ℕ) : ZMod p) = (-1 : ZMod p) ^ (a + 1) :=
    factorial_sub_mul_factorial p a (p - 1 - a) (by omega)
  have hcomp_ac :
      (((p - 1 - a - c)! : ℕ) : ZMod p) * (((a + c)! : ℕ) : ZMod p) =
        (-1 : ZMod p) ^ (a + c + 1) :=
    factorial_sub_mul_factorial p (a + c) (p - 1 - a - c) (by omega)
  have hsign :
      (-1 : ZMod p) ^ (a + 1) * (-1 : ZMod p) ^ (a + c + 1) * (-1 : ZMod p) ^ c = 1 := by
    rw [← pow_add, ← pow_add]
    have hexp : a + 1 + (a + c + 1) + c = 2 * (a + c + 1) := by ring
    rw [hexp, pow_mul, neg_one_sq, one_pow]
  have hL_eq :
      MvPolynomial.fpSelbergIntegral₁ p 2 a b c *
          ((((p - 1 - a)! : ℕ) : ZMod p) * (((p - 1 - a - c)! : ℕ) : ZMod p) *
            (((a + b + c + 1 - p)! : ℕ) : ZMod p) *
            -(((a + b + 2 * c + 1 - 2 * p)! : ℕ) : ZMod p)) *
          (((a ! : ℕ) : ZMod p) * (((a + c)! : ℕ) : ZMod p)) =
        -((-1 : ZMod p) ^ (a + 1) * (-1 : ZMod p) ^ (a + c + 1)) *
          MvPolynomial.fpSelbergIntegral₁ p 2 a b c *
          ((((a + b + c + 1 - p)! : ℕ) : ZMod p) *
            (((a + b + 2 * c + 1 - 2 * p)! : ℕ) : ZMod p)) := by
    calc
      _ = -(((((p - 1 - a)! : ℕ) : ZMod p) * ((a ! : ℕ) : ZMod p)) *
            ((((p - 1 - a - c)! : ℕ) : ZMod p) * (((a + c)! : ℕ) : ZMod p))) *
            MvPolynomial.fpSelbergIntegral₁ p 2 a b c *
            ((((a + b + c + 1 - p)! : ℕ) : ZMod p) *
              (((a + b + 2 * c + 1 - 2 * p)! : ℕ) : ZMod p)) := by ring
      _ = _ := by rw [hcomp_a, hcomp_ac]
  have hR_eq :
      (-1 : ZMod p) ^ c * ((((2 * c)! / c ! : ℕ) : ZMod p) * ((b ! : ℕ) : ZMod p) *
            -(((b + c - p)! : ℕ) : ZMod p)) *
          (((a ! : ℕ) : ZMod p) * (((a + c)! : ℕ) : ZMod p)) =
        -((-1 : ZMod p) ^ c * (((2 * c)! / c ! : ℕ) : ZMod p) *
          (((a ! : ℕ) : ZMod p) * (((a + c)! : ℕ) : ZMod p) *
            ((b ! : ℕ) : ZMod p) * (((b + c - p)! : ℕ) : ZMod p))) := by
    ring
  rw [hL_eq, hR_eq] at hmul_a
  have hmul_neg :
      (-1 : ZMod p) ^ c *
          (-((-1 : ZMod p) ^ (a + 1) * (-1 : ZMod p) ^ (a + c + 1)) *
            MvPolynomial.fpSelbergIntegral₁ p 2 a b c *
            ((((a + b + c + 1 - p)! : ℕ) : ZMod p) *
              (((a + b + 2 * c + 1 - 2 * p)! : ℕ) : ZMod p))) =
        (-1 : ZMod p) ^ c *
          (-((-1 : ZMod p) ^ c * (((2 * c)! / c ! : ℕ) : ZMod p) *
            (((a ! : ℕ) : ZMod p) * (((a + c)! : ℕ) : ZMod p) *
              ((b ! : ℕ) : ZMod p) * (((b + c - p)! : ℕ) : ZMod p)))) :=
    congrArg ((-1 : ZMod p) ^ c * ·) hmul_a
  have hsq_c : (-1 : ZMod p) ^ c * (-1 : ZMod p) ^ c = 1 := by
    rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
  have hL_simp :
      (-1 : ZMod p) ^ c *
          (-((-1 : ZMod p) ^ (a + 1) * (-1 : ZMod p) ^ (a + c + 1)) *
            MvPolynomial.fpSelbergIntegral₁ p 2 a b c *
            ((((a + b + c + 1 - p)! : ℕ) : ZMod p) *
              (((a + b + 2 * c + 1 - 2 * p)! : ℕ) : ZMod p))) =
        -(MvPolynomial.fpSelbergIntegral₁ p 2 a b c *
          ((((a + b + c + 1 - p)! : ℕ) : ZMod p) *
            (((a + b + 2 * c + 1 - 2 * p)! : ℕ) : ZMod p))) := by
    calc
      _ = -(((-1 : ZMod p) ^ (a + 1) * (-1 : ZMod p) ^ (a + c + 1) * (-1 : ZMod p) ^ c) *
            (MvPolynomial.fpSelbergIntegral₁ p 2 a b c *
              ((((a + b + c + 1 - p)! : ℕ) : ZMod p) *
                (((a + b + 2 * c + 1 - 2 * p)! : ℕ) : ZMod p)))) := by ring
      _ = _ := by rw [hsign, one_mul]
  have hR_simp :
      (-1 : ZMod p) ^ c *
          (-((-1 : ZMod p) ^ c * (((2 * c)! / c ! : ℕ) : ZMod p) *
            (((a ! : ℕ) : ZMod p) * (((a + c)! : ℕ) : ZMod p) *
              ((b ! : ℕ) : ZMod p) * (((b + c - p)! : ℕ) : ZMod p)))) =
        -((((2 * c)! / c ! : ℕ) : ZMod p) *
          (((a ! : ℕ) : ZMod p) * (((a + c)! : ℕ) : ZMod p) *
            ((b ! : ℕ) : ZMod p) * (((b + c - p)! : ℕ) : ZMod p))) := by
    calc
      _ = -(((-1 : ZMod p) ^ c * (-1 : ZMod p) ^ c) *
            ((((2 * c)! / c ! : ℕ) : ZMod p) *
              (((a ! : ℕ) : ZMod p) * (((a + c)! : ℕ) : ZMod p) *
                ((b ! : ℕ) : ZMod p) * (((b + c - p)! : ℕ) : ZMod p)))) := by ring
      _ = _ := by rw [hsq_c, one_mul]
  rw [hL_simp, hR_simp] at hmul_neg
  have hpos_eq := neg_inj.mp hmul_neg
  have hd1_ne : (((a + b + c + 1 - p)! : ℕ) : ZMod p) ≠ 0 :=
    ZMod.factorial_cast_ne_zero_of_lt (by omega)
  have hd2_ne : (((a + b + 2 * c + 1 - 2 * p)! : ℕ) : ZMod p) ≠ 0 :=
    ZMod.factorial_cast_ne_zero_of_lt (by omega)
  have hden_ne :
      ((((a + b + c + 1 - p)! : ℕ) : ZMod p) *
        (((a + b + 2 * c + 1 - 2 * p)! : ℕ) : ZMod p)) ≠ 0 :=
    mul_ne_zero hd1_ne hd2_ne
  rw [← mul_div_assoc]
  exact (eq_div_iff hden_ne).mpr hpos_eq

/-- Non-vanishing criterion for $\bar S(a, b, c; 1, 1)$ in the regime $p \le b + c$,
$2p - 1 \le a + b + 2c$: it is nonzero modulo `p` if and only if $2c < p$. -/
theorem thm_2d1_ii_ne_zero_iff (p a b c : ℕ) [hp : Fact p.Prime]
    (hap : a < p) (hbp : b < p) (hcp : c < p)
    (hac : a + c ≤ p - 1) (hlo : p - 1 ≤ a + b + c)
    (hbc : p ≤ b + c) (h2c : 2 * p - 1 ≤ a + b + 2 * c) :
    MvPolynomial.fpSelbergIntegral₁ p 2 a b c ≠ 0 ↔ 2 * c < p := by
  rw [thm_2d1_ii p a b c hap hbp hcp hac hlo hbc h2c]
  have hp1 : 1 ≤ p := hp.out.pos
  have ha_ne : ((a ! : ℕ) : ZMod p) ≠ 0 := ZMod.factorial_cast_ne_zero_of_lt hap
  have hac_ne : (((a + c)! : ℕ) : ZMod p) ≠ 0 := ZMod.factorial_cast_ne_zero_of_lt (by omega)
  have hb_ne : ((b ! : ℕ) : ZMod p) ≠ 0 := ZMod.factorial_cast_ne_zero_of_lt hbp
  have hbc_ne : (((b + c - p)! : ℕ) : ZMod p) ≠ 0 := ZMod.factorial_cast_ne_zero_of_lt (by omega)
  have hd1_ne : (((a + b + c + 1 - p)! : ℕ) : ZMod p) ≠ 0 :=
    ZMod.factorial_cast_ne_zero_of_lt (by omega)
  have hd2_ne : (((a + b + 2 * c + 1 - 2 * p)! : ℕ) : ZMod p) ≠ 0 :=
    ZMod.factorial_cast_ne_zero_of_lt (by omega)
  have hfrac_ne :
      ((((a ! : ℕ) : ZMod p) * (((a + c)! : ℕ) : ZMod p) *
          ((b ! : ℕ) : ZMod p) * (((b + c - p)! : ℕ) : ZMod p)) /
        ((((a + b + c + 1 - p)! : ℕ) : ZMod p) *
          (((a + b + 2 * c + 1 - 2 * p)! : ℕ) : ZMod p))) ≠ 0 :=
    div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ha_ne hac_ne) hb_ne) hbc_ne)
      (mul_ne_zero hd1_ne hd2_ne)
  rw [mul_ne_zero_iff, and_iff_left hfrac_ne]
  exact factorial_two_mul_div_ne_zero_iff p c hcp

/-- Vanishing of $\bar S(a, b, c; 1, 1)$ when $a + c \le p - 1$, $p - 1 \le a + b + c$,
$p \le b + c$, and $a + b + 2c \le 2p - 2$. -/
theorem thm_2d1_iii (p a b c : ℕ) [hp : Fact p.Prime]
    (hac : a + c ≤ p - 1) (hlo : p - 1 ≤ a + b + c)
    (hbc : p ≤ b + c) (h2c : a + b + 2 * c ≤ 2 * p - 2) :
    MvPolynomial.fpSelbergIntegral₁ p 2 a b c = 0 := by
  have hp1 : 1 ≤ p := hp.out.pos
  have hint := selbergInt2D_one_one_mul_factorial p a b c hp1 hac hlo
  have hcast := congrArg (fun z : ℤ ↦ (z : ZMod p)) hint
  push_cast at hcast
  rw [← fpSelbergIntegral_two_eq_intCast, fpSelbergIntegral_two_one_one_eq] at hcast
  have hbc0 : (((b + c)! : ℕ) : ZMod p) = 0 :=
    (ZMod.natCast_eq_zero_iff _ _).mpr (hp.out.dvd_factorial.mpr hbc)
  rw [hbc0, mul_zero, mul_zero] at hcast
  have h1_ne : (((p - 1 - a)! : ℕ) : ZMod p) ≠ 0 := ZMod.factorial_cast_ne_zero_of_lt (by omega)
  have h2_ne : (((p - 1 - a - c)! : ℕ) : ZMod p) ≠ 0 :=
    ZMod.factorial_cast_ne_zero_of_lt (by omega)
  have h3_ne : (((a + b + c + 1 - p)! : ℕ) : ZMod p) ≠ 0 :=
    ZMod.factorial_cast_ne_zero_of_lt (by omega)
  have h4_ne : (((a + b + 2 * c + 1 - p)! : ℕ) : ZMod p) ≠ 0 :=
    ZMod.factorial_cast_ne_zero_of_lt (by omega)
  have hden_ne :
      (((p - 1 - a)! : ℕ) : ZMod p) * (((p - 1 - a - c)! : ℕ) : ZMod p) *
        (((a + b + c + 1 - p)! : ℕ) : ZMod p) *
        (((a + b + 2 * c + 1 - p)! : ℕ) : ZMod p) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero h1_ne h2_ne) h3_ne) h4_ne
  exact (mul_eq_zero.mp hcast).resolve_right hden_ne

/-- Complete evaluation and vanishing classification for $\bar S(a, b, c; 1, 1)$ under
$a, b, c < p$, $a + c \le p - 1$, and $a + b + c \ge p - 1$. -/
theorem thm_2d1 (p a b c : ℕ) [hp : Fact p.Prime]
    (hap : a < p) (hbp : b < p) (hcp : c < p)
    (hac : a + c ≤ p - 1) (hlo : p - 1 ≤ a + b + c) :
    (b + c ≤ p - 1 →
      MvPolynomial.fpSelbergIntegral₁ p 2 a b c =
        (((2 * c)! / c ! : ℕ) : ZMod p) *
          ((((a ! : ℕ) : ZMod p) * (((a + c)! : ℕ) : ZMod p) *
              ((b ! : ℕ) : ZMod p) * (((b + c)! : ℕ) : ZMod p)) /
            ((((a + b + c + 1 - p)! : ℕ) : ZMod p) *
              (((a + b + 2 * c + 1 - p)! : ℕ) : ZMod p))) ∧
        (MvPolynomial.fpSelbergIntegral₁ p 2 a b c ≠ 0 ↔ 2 * c < p)) ∧
    (p ≤ b + c → 2 * p - 1 ≤ a + b + 2 * c →
      MvPolynomial.fpSelbergIntegral₁ p 2 a b c =
        (((2 * c)! / c ! : ℕ) : ZMod p) *
          ((((a ! : ℕ) : ZMod p) * (((a + c)! : ℕ) : ZMod p) *
              ((b ! : ℕ) : ZMod p) * (((b + c - p)! : ℕ) : ZMod p)) /
            ((((a + b + c + 1 - p)! : ℕ) : ZMod p) *
              (((a + b + 2 * c + 1 - 2 * p)! : ℕ) : ZMod p))) ∧
        (MvPolynomial.fpSelbergIntegral₁ p 2 a b c ≠ 0 ↔ 2 * c < p)) ∧
    (p ≤ b + c → a + b + 2 * c ≤ 2 * p - 2 →
      MvPolynomial.fpSelbergIntegral₁ p 2 a b c = 0) :=
  ⟨fun hbc ↦ ⟨thm_2d1_i p a b c hac hlo hbc,
      thm_2d1_i_ne_zero_iff p a b c hap hbp hcp hac hlo hbc⟩,
   fun hbc h2c ↦ ⟨thm_2d1_ii p a b c hap hbp hcp hac hlo hbc h2c,
      thm_2d1_ii_ne_zero_iff p a b c hap hbp hcp hac hlo hbc h2c⟩,
   fun hbc h2c ↦ thm_2d1_iii p a b c hac hlo hbc h2c⟩

end CycleOneOne

section CycleTwoTwo

/-- Vanishing of the integer $[2, 2]_p$-Selberg coefficient $S(a, b, c; 2, 2)$ when
$a + b + c \le 2p - 2$ and $1 \le p$. -/
theorem selbergInt2D_two_two_eq_zero_of_add_le (p a b c : ℕ) (hp : 1 ≤ p)
    (habc : a + b + c ≤ 2 * p - 2) :
    MvPolynomial.fpIntegral p ![2, 2]
      (MvPolynomial.selbergMasterPoly (R := ℤ) 2 a b c) = 0 := by
  refine MvPolynomial.fpIntegral_eq_zero_of_totalDegree_lt p ![2, 2] ?_
  refine lt_of_le_of_lt (MvPolynomial.totalDegree_selbergMasterPoly_le (R := ℤ) 2 a b c) ?_
  rw [Fin.sum_univ_two]
  have h0 : (![2, 2] : Fin 2 → ℕ) 0 = 2 := rfl
  have h1 : (![2, 2] : Fin 2 → ℕ) 1 = 2 := rfl
  rw [h0, h1]
  omega

/-- Vanishing of $S(a, b, c; 2, 2)$ when $b < p$ and $a + c \le p - 1$. -/
theorem selbergInt2D_two_two_eq_zero_of_add_left_le (p a b c : ℕ)
    (hbp : b < p) (hac : a + c ≤ p - 1) :
    MvPolynomial.fpIntegral p ![2, 2]
      (MvPolynomial.selbergMasterPoly (R := ℤ) 2 a b c) = 0 :=
  selbergInt2D_two_two_eq_zero_of_add_le p a b c (by omega) (by omega)

/-- Vanishing of $S(a, b, c; 2, 2)$ when $a < p$ and $b + c \le p - 1$. -/
theorem selbergInt2D_two_two_eq_zero_of_add_right_le (p a b c : ℕ)
    (hap : a < p) (hbc : b + c ≤ p - 1) :
    MvPolynomial.fpIntegral p ![2, 2]
      (MvPolynomial.selbergMasterPoly (R := ℤ) 2 a b c) = 0 :=
  selbergInt2D_two_two_eq_zero_of_add_le p a b c (by omega) (by omega)

/-- Vanishing of $\bar S(a, b, c; 2, 2)$ in `ZMod p` when $a + b + c \le 2p - 2$ and $1 \le p$. -/
theorem fpSelberg2D_two_two_eq_zero_of_add_le (p a b c : ℕ) (hp : 1 ≤ p)
    (habc : a + b + c ≤ 2 * p - 2) :
    MvPolynomial.fpSelbergIntegral p 2 a b c ![2, 2] = 0 := by
  rw [fpSelbergIntegral_two_eq_intCast, selbergInt2D_two_two_eq_zero_of_add_le p a b c hp habc,
    Int.cast_zero]

/-- Combined vanishing criterion for the integer $[2, 2]_p$-Selberg coefficient under
$a, b < p$: $S(a, b, c; 2, 2) = 0$ whenever $a + b + c \le 2p - 2$, $a + c \le p - 1$, or
$b + c \le p - 1$. -/
theorem lem_i22 (p a b c : ℕ)
    (hap : a < p) (hbp : b < p)
    (h : a + b + c ≤ 2 * p - 2 ∨ a + c ≤ p - 1 ∨ b + c ≤ p - 1) :
    MvPolynomial.fpIntegral p ![2, 2]
      (MvPolynomial.selbergMasterPoly (R := ℤ) 2 a b c) = 0 := by
  rcases h with habc | hac | hbc
  · exact selbergInt2D_two_two_eq_zero_of_add_le p a b c (by omega) habc
  · exact selbergInt2D_two_two_eq_zero_of_add_left_le p a b c hbp hac
  · exact selbergInt2D_two_two_eq_zero_of_add_right_le p a b c hap hbc

/-- Combined vanishing criterion for $\bar S(a, b, c; 2, 2)$ in `ZMod p` under
$a, b < p$: $\bar S(a, b, c; 2, 2) = 0$ whenever $a + b + c \le 2p - 2$,
$a + c \le p - 1$, or $b + c \le p - 1$. -/
theorem fpSelberg2D_two_two_eq_zero_of_disj (p a b c : ℕ)
    (hap : a < p) (hbp : b < p)
    (h : a + b + c ≤ 2 * p - 2 ∨ a + c ≤ p - 1 ∨ b + c ≤ p - 1) :
    MvPolynomial.fpSelbergIntegral p 2 a b c ![2, 2] = 0 := by
  rw [fpSelbergIntegral_two_eq_intCast, lem_i22 p a b c hap hbp h, Int.cast_zero]

/-- Exact integer bridge connecting the $[2, 2]_p$-integral of `selbergMasterPoly` over `ℤ`
to `MvLaurentPolynomial.morrisPolyShift`. -/
theorem selbergInt2D_two_two_eq_morrisShift (p a b c : ℕ) (hp : 1 ≤ p)
    (hac : a + c ≤ 2 * p - 1) (hlo : 2 * p - 1 ≤ a + b + c) :
    (-1 : ℤ) ^ (c + 2 * (2 * p - 1 - a - c)) *
        MvPolynomial.fpIntegral p ![2, 2]
          (MvPolynomial.selbergMasterPoly (R := ℤ) 2 a b c) =
      (MvLaurentPolynomial.morrisPolyShift 2 (a + b + c + 1 - 2 * p)
        (2 * p - 1 - a - c) c).constantTerm := by
  classical
  set α := a + b + c + 1 - 2 * p
  set β := 2 * p - 1 - a - c
  have hαβ : α + β = b := by omega
  have hβc : β + (2 - 1) * c = 2 * p - 1 - a := by omega
  let m₀ : Fin 2 →₀ ℕ := Finsupp.equivFunOnFinite.symm (fun j : Fin 2 ↦ ![2, 2] j * p - 1)
  have hprod_XPow :
      (∏ i : Fin 2, (MvLaurentPolynomial.XPow i (-((2 * p - 1 : ℕ) : ℤ)) :
          MvLaurentPolynomial (Fin 2) ℤ)) =
        AddMonoidAlgebra.single (-(m₀.mapRange Int.ofNat rfl)) (1 : ℤ) := by
    have hsingle : ∀ i : Fin 2,
        (MvLaurentPolynomial.XPow i (-((2 * p - 1 : ℕ) : ℤ)) :
          MvLaurentPolynomial (Fin 2) ℤ) =
          AddMonoidAlgebra.single (Finsupp.single i (-((2 * p - 1 : ℕ) : ℤ))) 1 :=
      fun i ↦ MvLaurentPolynomial.XPow_def i _
    simp_rw [hsingle, prod_single_one]
    congr 1
    ext i
    rw [Finsupp.neg_apply, Finsupp.mapRange_apply, finsupp_sum_apply]
    rw [Finset.sum_eq_single i]
    · fin_cases i <;> simp [m₀]
    · intro j _ hji
      simp [Finsupp.single_apply, ite_eq_right hji]
    · intro h
      exact False.elim (h (Finset.mem_univ i))
  have hpoly :
      MvLaurentPolynomial.morrisPolyShift 2 α β c =
        (-1 : ℤ) ^ ((2 : ℕ).choose 2 * c + 2 * β) •
          ((∏ i : Fin 2, (MvLaurentPolynomial.XPow i (-((2 * p - 1 : ℕ) : ℤ)) :
              MvLaurentPolynomial (Fin 2) ℤ)) *
            MvLaurentPolynomial.toLaurentAlg
              (MvPolynomial.selbergMasterPoly (R := ℤ) 2 a b c)) := by
    rw [MvLaurentPolynomial.morrisPolyShift_def, MvPolynomial.selbergMasterPoly_def,
      map_mul, map_prod, map_prod]
    congr 1
    rw [hαβ, hβc]
    have hmul :
        (∏ i : Fin 2, (MvLaurentPolynomial.XPow i (-((2 * p - 1 : ℕ) : ℤ)) :
            MvLaurentPolynomial (Fin 2) ℤ)) *
          ((∏ i : Fin 2, ∏ j ∈ Finset.univ.filter (i < ·),
            (MvLaurentPolynomial.X i - MvLaurentPolynomial.X j :
              MvLaurentPolynomial (Fin 2) ℤ) ^ (2 * c)) *
            ∏ i : Fin 2, MvLaurentPolynomial.X i ^ a * (1 - MvLaurentPolynomial.X i) ^ b) =
        (∏ i : Fin 2, ∏ j ∈ Finset.univ.filter (i < ·),
            (MvLaurentPolynomial.X i - MvLaurentPolynomial.X j :
              MvLaurentPolynomial (Fin 2) ℤ) ^ (2 * c)) *
          ∏ i : Fin 2, MvLaurentPolynomial.XPow i (-((2 * p - 1 - a : ℕ) : ℤ)) *
            (1 - MvLaurentPolynomial.X i) ^ b := by
      rw [mul_left_comm, ← Finset.prod_mul_distrib]
      congr 1
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [← mul_assoc, ← MvLaurentPolynomial.XPow_natCast, ← MvLaurentPolynomial.XPow_add]
      congr 2
      have hpa : -((2 * p - 1 : ℕ) : ℤ) + (a : ℤ) = -((2 * p - 1 - a : ℕ) : ℤ) := by omega
      rw [hpa]
    calc
      (∏ i : Fin 2, ∏ j ∈ Finset.univ.filter (i < ·),
            (MvLaurentPolynomial.X i - MvLaurentPolynomial.X j :
              MvLaurentPolynomial (Fin 2) ℤ) ^ (2 * c)) *
          ∏ i : Fin 2, MvLaurentPolynomial.XPow i (-((2 * p - 1 - a : ℕ) : ℤ)) *
            (1 - MvLaurentPolynomial.X i) ^ b
        = (∏ i : Fin 2, (MvLaurentPolynomial.XPow i (-((2 * p - 1 : ℕ) : ℤ)) :
              MvLaurentPolynomial (Fin 2) ℤ)) *
            ((∏ i : Fin 2, ∏ j ∈ Finset.univ.filter (i < ·),
              (MvLaurentPolynomial.X i - MvLaurentPolynomial.X j :
                MvLaurentPolynomial (Fin 2) ℤ) ^ (2 * c)) *
              ∏ i : Fin 2, MvLaurentPolynomial.X i ^ a *
                (1 - MvLaurentPolynomial.X i) ^ b) := hmul.symm
      _ = _ := by
          congr 2
          · refine Finset.prod_congr rfl fun i _ ↦ ?_
            simp [map_pow, map_sub, MvLaurentPolynomial.toLaurentAlg_X]
          · refine Finset.prod_congr rfl fun i _ ↦ ?_
            simp [MvLaurentPolynomial.toLaurentAlg_X]
  rw [hpoly, MvLaurentPolynomial.constantTerm_smul, zsmul_eq_mul, Int.cast_id, hprod_XPow,
    constantTerm_single_neg_mul, coeff_toLaurentAlg_mapRange, MvPolynomial.fpIntegral_def]
  simp [m₀]

/-- Bridge connecting the integer $[2, 2]_p$-Selberg coefficient $S(a, b, c; 2, 2)$ directly to
`MvLaurentPolynomial.morrisPoly`. -/
theorem selbergInt2D_two_two_eq_morris (p a b c : ℕ) (hp : 1 ≤ p)
    (hac : a + c ≤ 2 * p - 1) (hlo : 2 * p - 1 ≤ a + b + c) :
    (-1 : ℤ) ^ (c + 2 * (2 * p - 1 - a - c)) *
        MvPolynomial.fpIntegral p ![2, 2]
          (MvPolynomial.selbergMasterPoly (R := ℤ) 2 a b c) =
      (MvLaurentPolynomial.morrisPoly 2 (a + b + c + 1 - 2 * p)
        (2 * p - 1 - a - c) c).constantTerm := by
  rw [selbergInt2D_two_two_eq_morrisShift p a b c hp hac hlo,
    MvLaurentPolynomial.morrisPoly_eq_morrisPolyShift]

/-- Cleared-denominator integer factorial identity for $S(a, b, c; 2, 2)$ via Morris' identity. -/
theorem selbergInt2D_two_two_mul_factorial (p a b c : ℕ) (hp : 1 ≤ p)
    (hac : a + c ≤ 2 * p - 1) (hlo : 2 * p - 1 ≤ a + b + c) :
    MvPolynomial.fpIntegral p ![2, 2] (MvPolynomial.selbergMasterPoly (R := ℤ) 2 a b c) *
        ((((2 * p - 1 - a)! * (2 * p - 1 - a - c)! * (a + b + c + 1 - 2 * p)! *
          (a + b + 2 * c + 1 - 2 * p)! : ℕ) : ℤ)) =
      (-1 : ℤ) ^ c * (((((2 * c)! / c !) * b ! * (b + c)! : ℕ) : ℤ)) := by
  set α := a + b + c + 1 - 2 * p
  set β := 2 * p - 1 - a - c
  have hαβ : α + β = b := by omega
  have hαc : α + c = a + b + 2 * c + 1 - 2 * p := by omega
  have hβc : β + c = 2 * p - 1 - a := by omega
  have hbridge := selbergInt2D_two_two_eq_morris p a b c hp hac hlo
  have hmor := morrisPoly_two_mul_factorial_cancel α β c
  rw [← hbridge] at hmor
  have hsign2 : (-1 : ℤ) ^ (c + 2 * β) = (-1 : ℤ) ^ c := by
    rw [pow_add, pow_mul, neg_one_sq, one_pow, mul_one]
  rw [hsign2, hαβ, hαc, hβc] at hmor
  have hmul := congrArg ((-1 : ℤ) ^ c * ·) hmor
  have hsq : (-1 : ℤ) ^ c * (-1 : ℤ) ^ c = 1 := by
    rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
  calc
    MvPolynomial.fpIntegral p ![2, 2] (MvPolynomial.selbergMasterPoly (R := ℤ) 2 a b c) *
        ((((2 * p - 1 - a)! * (2 * p - 1 - a - c)! * (a + b + c + 1 - 2 * p)! *
          (a + b + 2 * c + 1 - 2 * p)! : ℕ) : ℤ))
      = ((-1 : ℤ) ^ c * (-1 : ℤ) ^ c) *
          (MvPolynomial.fpIntegral p ![2, 2]
            (MvPolynomial.selbergMasterPoly (R := ℤ) 2 a b c) *
            ((((2 * p - 1 - a)! * (2 * p - 1 - a - c)! * (a + b + c + 1 - 2 * p)! *
              (a + b + 2 * c + 1 - 2 * p)! : ℕ) : ℤ))) := by
          rw [hsq, one_mul]
    _ = (-1 : ℤ) ^ c *
          ((-1 : ℤ) ^ c *
            MvPolynomial.fpIntegral p ![2, 2]
              (MvPolynomial.selbergMasterPoly (R := ℤ) 2 a b c) *
            (((α ! * β ! * (a + b + 2 * c + 1 - 2 * p)! * (2 * p - 1 - a)! : ℕ) : ℤ))) := by
          dsimp only [α, β]
          push_cast
          ring
    _ = (-1 : ℤ) ^ c * (((((2 * c)! / c !) * b ! * (b + c)! : ℕ) : ℤ)) := by
          rw [hmul]

private theorem thm_2d2_reduced_eq (p a b c : ℕ) [hp : Fact p.Prime]
    (hap : a < p) (hbp : b < p) (hcp : c < p) (hlo : 2 * p - 1 ≤ a + b + c) :
    -MvPolynomial.fpSelbergIntegral p 2 a b c ![2, 2] *
        ((((a + b + c + 1 - 2 * p)! : ℕ) : ZMod p) *
          (((a + b + 2 * c + 1 - 2 * p)! : ℕ) : ZMod p)) =
      (((2 * c)! / c ! : ℕ) : ZMod p) *
        ((a ! : ℕ) : ZMod p) * (((a + c - p)! : ℕ) : ZMod p) *
          ((b ! : ℕ) : ZMod p) * (((b + c - p)! : ℕ) : ZMod p) := by
  have hp1 : 1 ≤ p := hp.out.pos
  have hac_le : a + c ≤ 2 * p - 1 := by omega
  have hac_ge : p ≤ a + c := by omega
  have hbc_ge : p ≤ b + c := by omega
  have h2pa_ge : p ≤ 2 * p - 1 - a := by omega
  have hint := selbergInt2D_two_two_mul_factorial p a b c hp1 hac_le hlo
  have hdvd_bc : p ∣ (b + c)! := hp.out.dvd_factorial.mpr hbc_ge
  have hdvd_2pa : p ∣ (2 * p - 1 - a)! := hp.out.dvd_factorial.mpr h2pa_ge
  have hbc_fac : (b + c)! = p * ((b + c)! / p) := (Nat.mul_div_cancel' hdvd_bc).symm
  have h2pa_fac : (2 * p - 1 - a)! = p * ((2 * p - 1 - a)! / p) :=
    (Nat.mul_div_cancel' hdvd_2pa).symm
  have hcancel_p :
      MvPolynomial.fpIntegral p ![2, 2] (MvPolynomial.selbergMasterPoly (R := ℤ) 2 a b c) *
          (((((2 * p - 1 - a)! / p) * (2 * p - 1 - a - c)! * (a + b + c + 1 - 2 * p)! *
            (a + b + 2 * c + 1 - 2 * p)! : ℕ) : ℤ)) =
        (-1 : ℤ) ^ c * (((((2 * c)! / c !) * b ! * ((b + c)! / p) : ℕ) : ℤ)) := by
    have hpz_ne : (p : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hp.out.ne_zero
    apply mul_left_cancel₀ hpz_ne
    have hL :
        (p : ℤ) * (MvPolynomial.fpIntegral p ![2, 2]
            (MvPolynomial.selbergMasterPoly (R := ℤ) 2 a b c) *
            (((((2 * p - 1 - a)! / p) * (2 * p - 1 - a - c)! * (a + b + c + 1 - 2 * p)! *
              (a + b + 2 * c + 1 - 2 * p)! : ℕ) : ℤ))) =
          MvPolynomial.fpIntegral p ![2, 2]
            (MvPolynomial.selbergMasterPoly (R := ℤ) 2 a b c) *
            ((((2 * p - 1 - a)! * (2 * p - 1 - a - c)! * (a + b + c + 1 - 2 * p)! *
              (a + b + 2 * c + 1 - 2 * p)! : ℕ) : ℤ)) := by
      have h2pa_z : ((2 * p - 1 - a)! : ℤ) = (p : ℤ) * (((2 * p - 1 - a)! / p : ℕ) : ℤ) := by
        exact_mod_cast h2pa_fac
      simp only [Nat.cast_mul]
      rw [h2pa_z]
      ring
    have hR :
        (p : ℤ) * ((-1 : ℤ) ^ c * (((((2 * c)! / c !) * b ! * ((b + c)! / p) : ℕ) : ℤ))) =
          (-1 : ℤ) ^ c * (((((2 * c)! / c !) * b ! * (b + c)! : ℕ) : ℤ)) := by
      have hbc_z : ((b + c)! : ℤ) = (p : ℤ) * (((b + c)! / p : ℕ) : ℤ) := by
        exact_mod_cast hbc_fac
      simp only [Nat.cast_mul]
      rw [hbc_z]
      ring
    rw [hL, hR]
    exact hint
  have hcast := congrArg (fun z : ℤ ↦ (z : ZMod p)) hcancel_p
  simp only [Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one, Int.cast_natCast,
    Nat.cast_mul] at hcast
  rw [← fpSelbergIntegral_two_eq_intCast] at hcast
  rw [ZMod.factorial_div_prime_eq_neg_factorial_sub h2pa_ge,
    ZMod.factorial_div_prime_eq_neg_factorial_sub hbc_ge] at hcast
  have hsub_pa : 2 * p - 1 - a - p = p - 1 - a := by omega
  rw [hsub_pa] at hcast
  have hmul_a := congrArg (· * (((a ! : ℕ) : ZMod p) * (((a + c - p)! : ℕ) : ZMod p))) hcast
  have hcomp_a :
      (((p - 1 - a)! : ℕ) : ZMod p) * ((a ! : ℕ) : ZMod p) = (-1 : ZMod p) ^ (a + 1) :=
    factorial_sub_mul_factorial p a (p - 1 - a) (by omega)
  have hcomp_ac :
      (((2 * p - 1 - a - c)! : ℕ) : ZMod p) * (((a + c - p)! : ℕ) : ZMod p) =
        (-1 : ZMod p) ^ (a + c - p + 1) :=
    factorial_sub_mul_factorial p (a + c - p) (2 * p - 1 - a - c) (by omega)
  have hL_eq :
      MvPolynomial.fpSelbergIntegral p 2 a b c ![2, 2] *
          (-(((p - 1 - a)! : ℕ) : ZMod p) * (((2 * p - 1 - a - c)! : ℕ) : ZMod p) *
            (((a + b + c + 1 - 2 * p)! : ℕ) : ZMod p) *
            (((a + b + 2 * c + 1 - 2 * p)! : ℕ) : ZMod p)) *
          (((a ! : ℕ) : ZMod p) * (((a + c - p)! : ℕ) : ZMod p)) =
        -(((-1 : ZMod p) ^ (a + 1) * (-1 : ZMod p) ^ (a + c - p + 1)) *
          MvPolynomial.fpSelbergIntegral p 2 a b c ![2, 2] *
          ((((a + b + c + 1 - 2 * p)! : ℕ) : ZMod p) *
            (((a + b + 2 * c + 1 - 2 * p)! : ℕ) : ZMod p))) := by
    calc
      _ = -(((((p - 1 - a)! : ℕ) : ZMod p) * ((a ! : ℕ) : ZMod p)) *
            ((((2 * p - 1 - a - c)! : ℕ) : ZMod p) * (((a + c - p)! : ℕ) : ZMod p))) *
            MvPolynomial.fpSelbergIntegral p 2 a b c ![2, 2] *
            ((((a + b + c + 1 - 2 * p)! : ℕ) : ZMod p) *
              (((a + b + 2 * c + 1 - 2 * p)! : ℕ) : ZMod p)) := by ring
      _ = _ := by rw [hcomp_a, hcomp_ac]; ring
  have hR_eq :
      (-1 : ZMod p) ^ c * ((((2 * c)! / c ! : ℕ) : ZMod p) * ((b ! : ℕ) : ZMod p) *
            -(((b + c - p)! : ℕ) : ZMod p)) *
          (((a ! : ℕ) : ZMod p) * (((a + c - p)! : ℕ) : ZMod p)) =
        -((-1 : ZMod p) ^ c * (((2 * c)! / c ! : ℕ) : ZMod p) *
          ((a ! : ℕ) : ZMod p) * (((a + c - p)! : ℕ) : ZMod p) *
            ((b ! : ℕ) : ZMod p) * (((b + c - p)! : ℕ) : ZMod p)) := by
    ring
  rw [hL_eq, hR_eq] at hmul_a
  have hmul_c := congrArg ((-1 : ZMod p) ^ c * ·) (neg_inj.mp hmul_a)
  have hsign3p :
      (-1 : ZMod p) ^ c * ((-1 : ZMod p) ^ (a + 1) * (-1 : ZMod p) ^ (a + c - p + 1)) = -1 :=
    zmod_neg_one_pow_sign_2d2 p a c hac_ge
  have hsq_c : (-1 : ZMod p) ^ c * (-1 : ZMod p) ^ c = 1 := by
    rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
  have hL_simp :
      (-1 : ZMod p) ^ c *
          (((-1 : ZMod p) ^ (a + 1) * (-1 : ZMod p) ^ (a + c - p + 1)) *
            MvPolynomial.fpSelbergIntegral p 2 a b c ![2, 2] *
            ((((a + b + c + 1 - 2 * p)! : ℕ) : ZMod p) *
              (((a + b + 2 * c + 1 - 2 * p)! : ℕ) : ZMod p))) =
        -MvPolynomial.fpSelbergIntegral p 2 a b c ![2, 2] *
          ((((a + b + c + 1 - 2 * p)! : ℕ) : ZMod p) *
            (((a + b + 2 * c + 1 - 2 * p)! : ℕ) : ZMod p)) := by
    calc
      _ = ((-1 : ZMod p) ^ c * ((-1 : ZMod p) ^ (a + 1) * (-1 : ZMod p) ^ (a + c - p + 1))) *
            MvPolynomial.fpSelbergIntegral p 2 a b c ![2, 2] *
            ((((a + b + c + 1 - 2 * p)! : ℕ) : ZMod p) *
              (((a + b + 2 * c + 1 - 2 * p)! : ℕ) : ZMod p)) := by ring
      _ = _ := by rw [hsign3p]; ring
  have hR_simp :
      (-1 : ZMod p) ^ c *
          ((-1 : ZMod p) ^ c * (((2 * c)! / c ! : ℕ) : ZMod p) *
            ((a ! : ℕ) : ZMod p) * (((a + c - p)! : ℕ) : ZMod p) *
              ((b ! : ℕ) : ZMod p) * (((b + c - p)! : ℕ) : ZMod p)) =
        (((2 * c)! / c ! : ℕ) : ZMod p) *
          ((a ! : ℕ) : ZMod p) * (((a + c - p)! : ℕ) : ZMod p) *
            ((b ! : ℕ) : ZMod p) * (((b + c - p)! : ℕ) : ZMod p) := by
    calc
      _ = ((-1 : ZMod p) ^ c * (-1 : ZMod p) ^ c) *
            ((((2 * c)! / c ! : ℕ) : ZMod p) *
              ((a ! : ℕ) : ZMod p) * (((a + c - p)! : ℕ) : ZMod p) *
                ((b ! : ℕ) : ZMod p) * (((b + c - p)! : ℕ) : ZMod p)) := by ring
      _ = _ := by rw [hsq_c, one_mul]
  rw [hL_simp, hR_simp] at hmul_c
  exact hmul_c

/-- Evaluation of $\bar S(a, b, c; 2, 2)$ when $a, b, c < p$, $2p - 1 \le a + b + c$, and
$a + b + 2c \le 3p - 2$. -/
theorem thm_2d2_i (p a b c : ℕ) [hp : Fact p.Prime]
    (hap : a < p) (hbp : b < p) (hcp : c < p)
    (hlo : 2 * p - 1 ≤ a + b + c) (hhi : a + b + 2 * c ≤ 3 * p - 2) :
    MvPolynomial.fpSelbergIntegral p 2 a b c ![2, 2] =
      -(((2 * c)! / c ! : ℕ) : ZMod p) *
        ((((a ! : ℕ) : ZMod p) * (((a + c - p)! : ℕ) : ZMod p) *
            ((b ! : ℕ) : ZMod p) * (((b + c - p)! : ℕ) : ZMod p)) /
          ((((a + b + c + 1 - 2 * p)! : ℕ) : ZMod p) *
            (((a + b + 2 * c + 1 - 2 * p)! : ℕ) : ZMod p))) := by
  have hp1 : 1 ≤ p := hp.out.pos
  have hred := thm_2d2_reduced_eq p a b c hap hbp hcp hlo
  have hd1_ne : (((a + b + c + 1 - 2 * p)! : ℕ) : ZMod p) ≠ 0 :=
    ZMod.factorial_cast_ne_zero_of_lt (by omega)
  have hd2_ne : (((a + b + 2 * c + 1 - 2 * p)! : ℕ) : ZMod p) ≠ 0 :=
    ZMod.factorial_cast_ne_zero_of_lt (by omega)
  have hden_ne :
      ((((a + b + c + 1 - 2 * p)! : ℕ) : ZMod p) *
        (((a + b + 2 * c + 1 - 2 * p)! : ℕ) : ZMod p)) ≠ 0 :=
    mul_ne_zero hd1_ne hd2_ne
  have hdiv := (eq_div_iff hden_ne).mpr hred
  have hneg := congrArg (-·) hdiv
  simp only [neg_neg] at hneg
  rw [hneg]
  ring

/-- Non-vanishing criterion for $\bar S(a, b, c; 2, 2)$ in the regime $a + b + 2c \le 3p - 2$:
it is nonzero modulo `p` if and only if $2c < p$. -/
theorem thm_2d2_i_ne_zero_iff (p a b c : ℕ) [hp : Fact p.Prime]
    (hap : a < p) (hbp : b < p) (hcp : c < p)
    (hlo : 2 * p - 1 ≤ a + b + c) (hhi : a + b + 2 * c ≤ 3 * p - 2) :
    MvPolynomial.fpSelbergIntegral p 2 a b c ![2, 2] ≠ 0 ↔ 2 * c < p := by
  rw [thm_2d2_i p a b c hap hbp hcp hlo hhi]
  have hp1 : 1 ≤ p := hp.out.pos
  have ha_ne : ((a ! : ℕ) : ZMod p) ≠ 0 := ZMod.factorial_cast_ne_zero_of_lt hap
  have hac_ne : (((a + c - p)! : ℕ) : ZMod p) ≠ 0 := ZMod.factorial_cast_ne_zero_of_lt (by omega)
  have hb_ne : ((b ! : ℕ) : ZMod p) ≠ 0 := ZMod.factorial_cast_ne_zero_of_lt hbp
  have hbc_ne : (((b + c - p)! : ℕ) : ZMod p) ≠ 0 := ZMod.factorial_cast_ne_zero_of_lt (by omega)
  have hd1_ne : (((a + b + c + 1 - 2 * p)! : ℕ) : ZMod p) ≠ 0 :=
    ZMod.factorial_cast_ne_zero_of_lt (by omega)
  have hd2_ne : (((a + b + 2 * c + 1 - 2 * p)! : ℕ) : ZMod p) ≠ 0 :=
    ZMod.factorial_cast_ne_zero_of_lt (by omega)
  have hfrac_ne :
      ((((a ! : ℕ) : ZMod p) * (((a + c - p)! : ℕ) : ZMod p) *
          ((b ! : ℕ) : ZMod p) * (((b + c - p)! : ℕ) : ZMod p)) /
        ((((a + b + c + 1 - 2 * p)! : ℕ) : ZMod p) *
          (((a + b + 2 * c + 1 - 2 * p)! : ℕ) : ZMod p))) ≠ 0 :=
    div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ha_ne hac_ne) hb_ne) hbc_ne)
      (mul_ne_zero hd1_ne hd2_ne)
  rw [mul_ne_zero_iff, and_iff_left hfrac_ne, neg_ne_zero]
  exact factorial_two_mul_div_ne_zero_iff p c hcp

/-- Evaluation of $\bar S(a, b, c; 2, 2)$ when $a, b, c < p$, $2p - 1 \le a + b + c$, and
$3p - 1 \le a + b + 2c$: we have $p < 2c$ and $\bar S(a, b, c; 2, 2)$ is given by the shifted
factorial formula in `ZMod p`. -/
theorem thm_2d2_ii (p a b c : ℕ) [hp : Fact p.Prime]
    (hap : a < p) (hbp : b < p) (hcp : c < p)
    (hlo : 2 * p - 1 ≤ a + b + c) (hhi : 3 * p - 1 ≤ a + b + 2 * c) :
    p < 2 * c ∧
      MvPolynomial.fpSelbergIntegral p 2 a b c ![2, 2] =
        -((((2 * c - p)! : ℕ) : ZMod p) / ((c ! : ℕ) : ZMod p)) *
          ((((a ! : ℕ) : ZMod p) * (((a + c - p)! : ℕ) : ZMod p) *
              ((b ! : ℕ) : ZMod p) * (((b + c - p)! : ℕ) : ZMod p)) /
            ((((a + b + c + 1 - 2 * p)! : ℕ) : ZMod p) *
              (((a + b + 2 * c + 1 - 3 * p)! : ℕ) : ZMod p))) := by
  have hp1 : 1 ≤ p := hp.out.pos
  have hp_lt_2c : p < 2 * c := by omega
  refine ⟨hp_lt_2c, ?_⟩
  have hac_le : a + c ≤ 2 * p - 1 := by omega
  have hbc_ge : p ≤ b + c := by omega
  have h2pa_ge : p ≤ 2 * p - 1 - a := by omega
  have hd2_ge : p ≤ a + b + 2 * c + 1 - 2 * p := by omega
  have hint := selbergInt2D_two_two_mul_factorial p a b c hp1 hac_le hlo
  have hdvd_bc : p ∣ (b + c)! := hp.out.dvd_factorial.mpr hbc_ge
  have hdvd_2pa : p ∣ (2 * p - 1 - a)! := hp.out.dvd_factorial.mpr h2pa_ge
  have hdvd_d2 : p ∣ (a + b + 2 * c + 1 - 2 * p)! := hp.out.dvd_factorial.mpr hd2_ge
  obtain ⟨hdvd_q, hq_zmod⟩ := factorial_two_mul_div_div_prime p c hcp hp_lt_2c.le
  have hbc_fac : (b + c)! = p * ((b + c)! / p) := (Nat.mul_div_cancel' hdvd_bc).symm
  have h2pa_fac : (2 * p - 1 - a)! = p * ((2 * p - 1 - a)! / p) :=
    (Nat.mul_div_cancel' hdvd_2pa).symm
  have hd2_fac : (a + b + 2 * c + 1 - 2 * p)! = p * ((a + b + 2 * c + 1 - 2 * p)! / p) :=
    (Nat.mul_div_cancel' hdvd_d2).symm
  have hq_fac : (2 * c)! / c ! = p * ((2 * c)! / c ! / p) := (Nat.mul_div_cancel' hdvd_q).symm
  have hcancel_p2 :
      MvPolynomial.fpIntegral p ![2, 2] (MvPolynomial.selbergMasterPoly (R := ℤ) 2 a b c) *
          (((((2 * p - 1 - a)! / p) * (2 * p - 1 - a - c)! * (a + b + c + 1 - 2 * p)! *
            ((a + b + 2 * c + 1 - 2 * p)! / p) : ℕ) : ℤ)) =
        (-1 : ℤ) ^ c * (((((2 * c)! / c ! / p) * b ! * ((b + c)! / p) : ℕ) : ℤ)) := by
    have hp2_ne : ((p : ℤ) * (p : ℤ)) ≠ 0 :=
      mul_ne_zero (Int.natCast_ne_zero.mpr hp.out.ne_zero)
        (Int.natCast_ne_zero.mpr hp.out.ne_zero)
    apply mul_left_cancel₀ hp2_ne
    have hL :
        ((p : ℤ) * (p : ℤ)) *
            (MvPolynomial.fpIntegral p ![2, 2]
                (MvPolynomial.selbergMasterPoly (R := ℤ) 2 a b c) *
              (((((2 * p - 1 - a)! / p) * (2 * p - 1 - a - c)! * (a + b + c + 1 - 2 * p)! *
                ((a + b + 2 * c + 1 - 2 * p)! / p) : ℕ) : ℤ))) =
          MvPolynomial.fpIntegral p ![2, 2]
            (MvPolynomial.selbergMasterPoly (R := ℤ) 2 a b c) *
            ((((2 * p - 1 - a)! * (2 * p - 1 - a - c)! * (a + b + c + 1 - 2 * p)! *
              (a + b + 2 * c + 1 - 2 * p)! : ℕ) : ℤ)) := by
      have h2pa_z : ((2 * p - 1 - a)! : ℤ) = (p : ℤ) * (((2 * p - 1 - a)! / p : ℕ) : ℤ) := by
        exact_mod_cast h2pa_fac
      have hd2_z : ((a + b + 2 * c + 1 - 2 * p)! : ℤ) =
          (p : ℤ) * (((a + b + 2 * c + 1 - 2 * p)! / p : ℕ) : ℤ) := by
        exact_mod_cast hd2_fac
      simp only [Nat.cast_mul]
      rw [h2pa_z, hd2_z]
      ring
    have hR :
        ((p : ℤ) * (p : ℤ)) *
            ((-1 : ℤ) ^ c * (((((2 * c)! / c ! / p) * b ! * ((b + c)! / p) : ℕ) : ℤ))) =
          (-1 : ℤ) ^ c * (((((2 * c)! / c !) * b ! * (b + c)! : ℕ) : ℤ)) := by
      have hbc_z : ((b + c)! : ℤ) = (p : ℤ) * (((b + c)! / p : ℕ) : ℤ) := by
        exact_mod_cast hbc_fac
      have hq_z : (((2 * c)! / c ! : ℕ) : ℤ) = (p : ℤ) * (((2 * c)! / c ! / p : ℕ) : ℤ) := by
        exact_mod_cast hq_fac
      simp only [Nat.cast_mul]
      rw [hbc_z, hq_z]
      ring
    rw [hL, hR]
    exact hint
  have hcast := congrArg (fun z : ℤ ↦ (z : ZMod p)) hcancel_p2
  simp only [Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one, Int.cast_natCast,
    Nat.cast_mul] at hcast
  rw [← fpSelbergIntegral_two_eq_intCast] at hcast
  rw [ZMod.factorial_div_prime_eq_neg_factorial_sub h2pa_ge,
    ZMod.factorial_div_prime_eq_neg_factorial_sub hd2_ge,
    ZMod.factorial_div_prime_eq_neg_factorial_sub hbc_ge, hq_zmod] at hcast
  have hsub_pa : 2 * p - 1 - a - p = p - 1 - a := by omega
  have hsub_d2 : a + b + 2 * c + 1 - 2 * p - p = a + b + 2 * c + 1 - 3 * p := by omega
  rw [hsub_pa, hsub_d2] at hcast
  have hmul_a := congrArg (· * (((a ! : ℕ) : ZMod p) * (((a + c - p)! : ℕ) : ZMod p))) hcast
  have hcomp_a :
      (((p - 1 - a)! : ℕ) : ZMod p) * ((a ! : ℕ) : ZMod p) = (-1 : ZMod p) ^ (a + 1) :=
    factorial_sub_mul_factorial p a (p - 1 - a) (by omega)
  have hcomp_ac :
      (((2 * p - 1 - a - c)! : ℕ) : ZMod p) * (((a + c - p)! : ℕ) : ZMod p) =
        (-1 : ZMod p) ^ (a + c - p + 1) :=
    factorial_sub_mul_factorial p (a + c - p) (2 * p - 1 - a - c) (by omega)
  have hL_eq :
      MvPolynomial.fpSelbergIntegral p 2 a b c ![2, 2] *
          (-(((p - 1 - a)! : ℕ) : ZMod p) * (((2 * p - 1 - a - c)! : ℕ) : ZMod p) *
            (((a + b + c + 1 - 2 * p)! : ℕ) : ZMod p) *
            -(((a + b + 2 * c + 1 - 3 * p)! : ℕ) : ZMod p)) *
          (((a ! : ℕ) : ZMod p) * (((a + c - p)! : ℕ) : ZMod p)) =
        ((-1 : ZMod p) ^ (a + 1) * (-1 : ZMod p) ^ (a + c - p + 1)) *
          MvPolynomial.fpSelbergIntegral p 2 a b c ![2, 2] *
          ((((a + b + c + 1 - 2 * p)! : ℕ) : ZMod p) *
            (((a + b + 2 * c + 1 - 3 * p)! : ℕ) : ZMod p)) := by
    calc
      _ = (((((p - 1 - a)! : ℕ) : ZMod p) * ((a ! : ℕ) : ZMod p)) *
            ((((2 * p - 1 - a - c)! : ℕ) : ZMod p) * (((a + c - p)! : ℕ) : ZMod p))) *
            MvPolynomial.fpSelbergIntegral p 2 a b c ![2, 2] *
            ((((a + b + c + 1 - 2 * p)! : ℕ) : ZMod p) *
              (((a + b + 2 * c + 1 - 3 * p)! : ℕ) : ZMod p)) := by ring
      _ = _ := by rw [hcomp_a, hcomp_ac]
  have hR_eq :
      (-1 : ZMod p) ^ c *
          (-((((2 * c - p)! : ℕ) : ZMod p) / ((c ! : ℕ) : ZMod p)) *
            ((b ! : ℕ) : ZMod p) * -(((b + c - p)! : ℕ) : ZMod p)) *
          (((a ! : ℕ) : ZMod p) * (((a + c - p)! : ℕ) : ZMod p)) =
        (-1 : ZMod p) ^ c *
          (((((2 * c - p)! : ℕ) : ZMod p) / ((c ! : ℕ) : ZMod p)) *
            ((a ! : ℕ) : ZMod p) * (((a + c - p)! : ℕ) : ZMod p) *
              ((b ! : ℕ) : ZMod p) * (((b + c - p)! : ℕ) : ZMod p)) := by
    ring
  rw [hL_eq, hR_eq] at hmul_a
  have hmul_c := congrArg ((-1 : ZMod p) ^ c * ·) hmul_a
  have hsign3p :
      (-1 : ZMod p) ^ c * ((-1 : ZMod p) ^ (a + 1) * (-1 : ZMod p) ^ (a + c - p + 1)) = -1 :=
    zmod_neg_one_pow_sign_2d2 p a c (by omega)
  have hsq_c : (-1 : ZMod p) ^ c * (-1 : ZMod p) ^ c = 1 := by
    rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
  have hL_simp :
      (-1 : ZMod p) ^ c *
          (((-1 : ZMod p) ^ (a + 1) * (-1 : ZMod p) ^ (a + c - p + 1)) *
            MvPolynomial.fpSelbergIntegral p 2 a b c ![2, 2] *
            ((((a + b + c + 1 - 2 * p)! : ℕ) : ZMod p) *
              (((a + b + 2 * c + 1 - 3 * p)! : ℕ) : ZMod p))) =
        -MvPolynomial.fpSelbergIntegral p 2 a b c ![2, 2] *
          ((((a + b + c + 1 - 2 * p)! : ℕ) : ZMod p) *
            (((a + b + 2 * c + 1 - 3 * p)! : ℕ) : ZMod p)) := by
    calc
      _ = ((-1 : ZMod p) ^ c * ((-1 : ZMod p) ^ (a + 1) * (-1 : ZMod p) ^ (a + c - p + 1))) *
            MvPolynomial.fpSelbergIntegral p 2 a b c ![2, 2] *
            ((((a + b + c + 1 - 2 * p)! : ℕ) : ZMod p) *
              (((a + b + 2 * c + 1 - 3 * p)! : ℕ) : ZMod p)) := by ring
      _ = _ := by rw [hsign3p]; ring
  have hR_simp :
      (-1 : ZMod p) ^ c *
          ((-1 : ZMod p) ^ c *
            (((((2 * c - p)! : ℕ) : ZMod p) / ((c ! : ℕ) : ZMod p)) *
              ((a ! : ℕ) : ZMod p) * (((a + c - p)! : ℕ) : ZMod p) *
                ((b ! : ℕ) : ZMod p) * (((b + c - p)! : ℕ) : ZMod p))) =
        ((((2 * c - p)! : ℕ) : ZMod p) / ((c ! : ℕ) : ZMod p)) *
          ((a ! : ℕ) : ZMod p) * (((a + c - p)! : ℕ) : ZMod p) *
            ((b ! : ℕ) : ZMod p) * (((b + c - p)! : ℕ) : ZMod p) := by
    calc
      _ = ((-1 : ZMod p) ^ c * (-1 : ZMod p) ^ c) *
            (((((2 * c - p)! : ℕ) : ZMod p) / ((c ! : ℕ) : ZMod p)) *
              ((a ! : ℕ) : ZMod p) * (((a + c - p)! : ℕ) : ZMod p) *
                ((b ! : ℕ) : ZMod p) * (((b + c - p)! : ℕ) : ZMod p)) := by ring
      _ = _ := by rw [hsq_c, one_mul]
  rw [hL_simp, hR_simp] at hmul_c
  have hd1_ne : (((a + b + c + 1 - 2 * p)! : ℕ) : ZMod p) ≠ 0 :=
    ZMod.factorial_cast_ne_zero_of_lt (by omega)
  have hd2_ne : (((a + b + 2 * c + 1 - 3 * p)! : ℕ) : ZMod p) ≠ 0 :=
    ZMod.factorial_cast_ne_zero_of_lt (by omega)
  have hden_ne :
      ((((a + b + c + 1 - 2 * p)! : ℕ) : ZMod p) *
        (((a + b + 2 * c + 1 - 3 * p)! : ℕ) : ZMod p)) ≠ 0 :=
    mul_ne_zero hd1_ne hd2_ne
  have hdiv := (eq_div_iff hden_ne).mpr hmul_c
  have hneg := congrArg (-·) hdiv
  simp only [neg_neg] at hneg
  rw [hneg]
  ring

/-- Non-vanishing of $\bar S(a, b, c; 2, 2)$ in the regime $a, b, c < p$, $2p - 1 \le a + b + c$,
and $3p - 1 \le a + b + 2c$. -/
theorem thm_2d2_ii_ne_zero (p a b c : ℕ) [hp : Fact p.Prime]
    (hap : a < p) (hbp : b < p) (hcp : c < p)
    (hlo : 2 * p - 1 ≤ a + b + c) (hhi : 3 * p - 1 ≤ a + b + 2 * c) :
    MvPolynomial.fpSelbergIntegral p 2 a b c ![2, 2] ≠ 0 := by
  have hp1 : 1 ≤ p := hp.out.pos
  rw [(thm_2d2_ii p a b c hap hbp hcp hlo hhi).2]
  have h2cp_ne : (((2 * c - p)! : ℕ) : ZMod p) ≠ 0 := ZMod.factorial_cast_ne_zero_of_lt (by omega)
  have hc_ne : ((c ! : ℕ) : ZMod p) ≠ 0 := ZMod.factorial_cast_ne_zero_of_lt hcp
  have ha_ne : ((a ! : ℕ) : ZMod p) ≠ 0 := ZMod.factorial_cast_ne_zero_of_lt hap
  have hac_ne : (((a + c - p)! : ℕ) : ZMod p) ≠ 0 := ZMod.factorial_cast_ne_zero_of_lt (by omega)
  have hb_ne : ((b ! : ℕ) : ZMod p) ≠ 0 := ZMod.factorial_cast_ne_zero_of_lt hbp
  have hbc_ne : (((b + c - p)! : ℕ) : ZMod p) ≠ 0 := ZMod.factorial_cast_ne_zero_of_lt (by omega)
  have hd1_ne : (((a + b + c + 1 - 2 * p)! : ℕ) : ZMod p) ≠ 0 :=
    ZMod.factorial_cast_ne_zero_of_lt (by omega)
  have hd2_ne : (((a + b + 2 * c + 1 - 3 * p)! : ℕ) : ZMod p) ≠ 0 :=
    ZMod.factorial_cast_ne_zero_of_lt (by omega)
  refine mul_ne_zero (neg_ne_zero.mpr (div_ne_zero h2cp_ne hc_ne)) ?_
  exact div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ha_ne hac_ne) hb_ne) hbc_ne)
    (mul_ne_zero hd1_ne hd2_ne)

/-- Complete evaluation and non-vanishing classification for $\bar S(a, b, c; 2, 2)$ under
$a, b, c < p$ and $a + b + c \ge 2p - 1$. -/
theorem thm_2d2 (p a b c : ℕ) [hp : Fact p.Prime]
    (hap : a < p) (hbp : b < p) (hcp : c < p)
    (hlo : 2 * p - 1 ≤ a + b + c) :
    (a + b + 2 * c ≤ 3 * p - 2 →
      MvPolynomial.fpSelbergIntegral p 2 a b c ![2, 2] =
        -(((2 * c)! / c ! : ℕ) : ZMod p) *
          ((((a ! : ℕ) : ZMod p) * (((a + c - p)! : ℕ) : ZMod p) *
              ((b ! : ℕ) : ZMod p) * (((b + c - p)! : ℕ) : ZMod p)) /
            ((((a + b + c + 1 - 2 * p)! : ℕ) : ZMod p) *
              (((a + b + 2 * c + 1 - 2 * p)! : ℕ) : ZMod p))) ∧
        (MvPolynomial.fpSelbergIntegral p 2 a b c ![2, 2] ≠ 0 ↔ 2 * c < p)) ∧
    (3 * p - 1 ≤ a + b + 2 * c →
      p < 2 * c ∧
        MvPolynomial.fpSelbergIntegral p 2 a b c ![2, 2] =
          -((((2 * c - p)! : ℕ) : ZMod p) / ((c ! : ℕ) : ZMod p)) *
            ((((a ! : ℕ) : ZMod p) * (((a + c - p)! : ℕ) : ZMod p) *
                ((b ! : ℕ) : ZMod p) * (((b + c - p)! : ℕ) : ZMod p)) /
              ((((a + b + c + 1 - 2 * p)! : ℕ) : ZMod p) *
                (((a + b + 2 * c + 1 - 3 * p)! : ℕ) : ZMod p))) ∧
        MvPolynomial.fpSelbergIntegral p 2 a b c ![2, 2] ≠ 0) :=
  ⟨fun hhi ↦ ⟨thm_2d2_i p a b c hap hbp hcp hlo hhi,
      thm_2d2_i_ne_zero_iff p a b c hap hbp hcp hlo hhi⟩,
   fun hhi ↦ ⟨(thm_2d2_ii p a b c hap hbp hcp hlo hhi).1,
      (thm_2d2_ii p a b c hap hbp hcp hlo hhi).2,
      thm_2d2_ii_ne_zero p a b c hap hbp hcp hlo hhi⟩⟩

end CycleTwoTwo

section Examples

example :
    let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
    MvPolynomial.fpSelbergIntegral₁ 5 2 1 2 1 = 3 := by
  intro _
  rw [thm_2d1_i 5 1 2 1 (by decide) (by decide) (by decide)]
  norm_num [Nat.factorial]; decide

example :
    let _ : Fact (Nat.Prime 7) := ⟨by decide⟩
    MvPolynomial.fpSelbergIntegral₁ 7 2 3 4 3 = 1 := by
  intro _
  rw [thm_2d1_ii 7 3 4 3 (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)]
  norm_num [Nat.factorial]
  rw [show (103680 : ZMod 7) / 24 = 1 by rw [div_eq_iff (by decide)]; decide]
  decide

example :
    let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
    MvPolynomial.fpSelbergIntegral₁ 5 2 1 4 1 = 0 := by
  intro _
  exact thm_2d1_iii 5 1 4 1 (by decide) (by decide) (by decide) (by decide)

example :
    let _ : Fact (Nat.Prime 7) := ⟨by decide⟩
    MvPolynomial.fpSelbergIntegral 7 2 6 6 3 ![2, 2] = 5 := by
  intro _
  rw [thm_2d2_i 7 6 6 3 (by decide) (by decide) (by decide) (by decide) (by decide)]
  norm_num [Nat.factorial]
  rw [show (2073600 : ZMod 7) / 240 = 2 by rw [div_eq_iff (by decide)]; decide]
  decide

example :
    let _ : Fact (Nat.Prime 7) := ⟨by decide⟩
    MvPolynomial.fpSelbergIntegral 7 2 6 6 6 ![2, 2] = 5 := by
  intro _
  rw [(thm_2d2_ii 7 6 6 6 (by decide) (by decide) (by decide) (by decide) (by decide)).2]
  norm_num [Nat.factorial]
  rw [show (7464960000 : ZMod 7) / 2880 = 5 by rw [div_eq_iff (by decide)]; decide]
  rw [show (120 : ZMod 7) / 720 = 6 by rw [div_eq_iff (by decide)]; decide]
  decide

end Examples

end Papers.arxiv_2409_08442
