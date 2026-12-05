module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander P. Mangerel, "On a Goldbach-Type
   Problem for the Liouville Function", arXiv:2404.12117, https://arxiv.org/abs/2404.12117, DOI:
   https://doi.org/10.1093/imrn/rnae149. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.NumberTheory.DirichletCharacter.Basic
public import Mathlib.NumberTheory.LSeries.DirichletContinuation
public import Mathlib.NumberTheory.LegendreSymbol.Basic
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
public import Papers.arxiv_2404_12117.Dilation
public import TauCeti.NumberTheory.Multiquadratic.FundamentalDiscriminant.Realization
public import TauCeti.NumberTheory.Multiquadratic.Prime.Discriminant.Basic

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
import Mathlib.RingTheory.IntegralDomain
import TauCeti.NumberTheory.LegendreSymbol.KroneckerSymbol
import TauCeti.NumberTheory.Multiquadratic.FundamentalDiscriminant.Basic
import TauCeti.NumberTheory.Multiquadratic.Prime.Discriminants

/-!
# Legendre Character Identification and Agreement with the Liouville Function

This module defines the canonical complex-valued Legendre Dirichlet character $\chi_p$ for a prime
$p$, identifies it via `DirichletCharacter.changeLevel` with the fundamental-discriminant
character associated to `TauCeti.Multiquadratic.oddPrimeDiscriminant p` for odd primes $p$
(yielding primitivity, non-triviality, and exact `DirichletCharacter.LFunction` agreement), proves
that the dilation property at a primitive root modulo an odd prime $p$ forces
$\lambda(n) = \chi_p(n)$ for all $n < p$, and extends this agreement to prime powers $p^k$ whenever
$|\mathcal{L}_\lambda(p^k)| = p^k - 1$.

## Main declarations

- `Papers.arxiv_2404_12117.legendreChar`: the complex-valued Legendre Dirichlet character
  $\chi_p : \mathbb{Z}/p\mathbb{Z} \to \mathbb{C}$.
- `Papers.arxiv_2404_12117.legendreChar_eq_changeLevel_fundamentalDiscriminantCharCast`,
  `Papers.arxiv_2404_12117.legendreChar_isPrimitive`,
  `Papers.arxiv_2404_12117.legendreChar_ne_one`,
  `Papers.arxiv_2404_12117.legendreChar_LFunction_eq_fundamentalDiscriminantCharCast`:
  identification of `legendreChar p` with `TauCeti.Multiquadratic.fundamentalDiscriminantCharCast`
  for odd primes $p$, together with primitivity, non-triviality, and exact $L$-function equality.
- `Papers.arxiv_2404_12117.liouville_eq_legendreSym_of_primitiveRoot`,
  `Papers.arxiv_2404_12117.liouville_eq_legendreSym_of_abs_liouvilleConvSum_eq`:
  agreement $\lambda(n) = \chi_p(n)$ for all $n < p$ whenever $p > 2$ is prime and
  $|\mathcal{L}_\lambda(p)| = p - 1$.
- `Papers.arxiv_2404_12117.liouville_eq_legendreSym_of_abs_liouvilleConvSum_pow_eq`,
  `Papers.arxiv_2404_12117.legendreSym_prime_eq_neg_one_of_abs_liouvilleConvSum_pow_eq`:
  extension of $\lambda(n) = \chi_p(n)$ to all $n < p^k$ with $p \nmid n$ whenever
  $|\mathcal{L}_\lambda(p^k)| = p^k - 1$.

## Source correspondence

- `LGConjV5.tex` (`arXiv:2404.12117`):
  - Lemma: `liouville_eq_legendreSym_of_primitiveRoot`,
    `liouville_eq_legendreSym_of_abs_liouvilleConvSum_eq`.
  - Lemma: `liouville_eq_legendreSym_of_abs_liouvilleConvSum_pow_eq`,
    `legendreSym_prime_eq_neg_one_of_abs_liouvilleConvSum_pow_eq`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2404_12117

open ArithmeticFunction Complex Finset

/-! ### Complex-valued Legendre character and fundamental-discriminant bridge -/

/-- The canonical complex-valued Legendre Dirichlet character $\chi_p$ of modulus $p$. -/
noncomputable def legendreChar (p : ℕ) [Fact p.Prime] : DirichletCharacter ℂ p :=
  (quadraticChar (ZMod p)).ringHomComp (Int.castRingHom ℂ)

/-- Definitional expansion of `legendreChar`. -/
theorem legendreChar_def (p : ℕ) [Fact p.Prime] :
    legendreChar p = (quadraticChar (ZMod p)).ringHomComp (Int.castRingHom ℂ) :=
  rfl

/-- Pointwise evaluation of `legendreChar` as the cast of `quadraticChar (ZMod p)`. -/
@[simp]
theorem legendreChar_apply (p : ℕ) [Fact p.Prime] (a : ZMod p) :
    legendreChar p a = (quadraticChar (ZMod p) a : ℂ) :=
  rfl

/-- Evaluation of `legendreChar p` on an integer cast coincides with the Legendre symbol. -/
theorem legendreChar_intCast (p : ℕ) [Fact p.Prime] (a : ℤ) :
    legendreChar p (a : ZMod p) = (legendreSym p a : ℂ) :=
  rfl

/-- Evaluation of `legendreChar p` on a natural cast coincides with the Legendre symbol. -/
theorem legendreChar_natCast (p : ℕ) [Fact p.Prime] (n : ℕ) :
    legendreChar p (n : ZMod p) = (legendreSym p n : ℂ) := by
  simpa using legendreChar_intCast p (n : ℤ)

/-- The complex-valued Legendre character is bounded in norm by `1`. -/
theorem norm_legendreChar_le_one (p : ℕ) [Fact p.Prime] (a : ZMod p) :
    ‖legendreChar p a‖ ≤ 1 := by
  rw [legendreChar_apply]
  by_cases ha : a = 0
  · simp [ha]
  · rcases quadraticChar_dichotomy ha with h | h <;> simp [h]

/-- For an odd prime $p$, the signed discriminant `oddPrimeDiscriminant p` is fundamental. -/
theorem isFundamentalDiscr_oddPrimeDiscriminant {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    Int.IsFundamentalDiscr (TauCeti.Multiquadratic.oddPrimeDiscriminant p) :=
  (TauCeti.Multiquadratic.isPrimeDiscriminant_oddPrimeDiscriminant hp
    (hp.odd_of_ne_two hp2)).isFundamentalDiscr

/-- For an odd prime $p$, the absolute value of `oddPrimeDiscriminant p` equals $p$. -/
theorem natAbs_oddPrimeDiscriminant {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    (TauCeti.Multiquadratic.oddPrimeDiscriminant p).natAbs = p := by
  rw [TauCeti.Multiquadratic.oddPrimeDiscriminant_eq_neg_one_pow_div_two_mul
    (hp.odd_of_ne_two hp2), Int.natAbs_mul, Int.natAbs_pow]
  simp

/-- For an odd prime $p$, `legendreChar p` agrees via `DirichletCharacter.changeLevel` with the
complex realization of the fundamental-discriminant character of `oddPrimeDiscriminant p`. -/
theorem legendreChar_eq_changeLevel_fundamentalDiscriminantCharCast {p : ℕ} [Fact p.Prime]
    (hp2 : p ≠ 2) :
    legendreChar p =
      DirichletCharacter.changeLevel
        (dvd_of_eq (natAbs_oddPrimeDiscriminant (Fact.out : p.Prime) hp2))
        (TauCeti.Multiquadratic.fundamentalDiscriminantCharCast ℂ
          (TauCeti.Multiquadratic.oddPrimeDiscriminant p)
          (isFundamentalDiscr_oddPrimeDiscriminant (Fact.out : p.Prime) hp2)) := by
  have hp : p.Prime := Fact.out
  have hodd : Odd p := hp.odd_of_ne_two hp2
  set D : ℤ := TauCeti.Multiquadratic.oddPrimeDiscriminant p
  have hD : Int.IsFundamentalDiscr D := isFundamentalDiscr_oddPrimeDiscriminant hp hp2
  have hnat : D.natAbs = p := natAbs_oddPrimeDiscriminant hp hp2
  have hdvd : D.natAbs ∣ p := dvd_of_eq hnat
  have hD_mod4 : D ≡ 1 [ZMOD 4] := by
    change D % 4 = 1 % 4
    exact TauCeti.Multiquadratic.oddPrimeDiscriminant_mod_four_eq_one_iff.mpr hodd
  refine MulChar.ext' fun x ↦ ?_
  obtain ⟨a, rfl⟩ := ZMod.intCast_surjective x
  by_cases ha : IsCoprime a (p : ℤ)
  · rw [DirichletCharacter.changeLevel_eq_cast_of_dvd' _ hdvd ha,
      legendreChar_intCast,
      TauCeti.Multiquadratic.fundamentalDiscriminantCharCast_apply,
      TauCeti.Multiquadratic.fundamentalDiscriminantChar_intCast,
      TauCeti.kroneckerSym_eq_jacobiSym_natAbs hD_mod4 a,
      hnat, ← jacobiSym.legendreSym.to_jacobiSym p a]
  · have h1 : legendreChar p (a : ZMod p) = 0 :=
      (DirichletCharacter.apply_eq_zero_iff (legendreChar p) a).mpr ha
    have h2 : DirichletCharacter.changeLevel hdvd
        (TauCeti.Multiquadratic.fundamentalDiscriminantCharCast ℂ D hD) (a : ZMod p) = 0 :=
      (DirichletCharacter.apply_eq_zero_iff _ a).mpr ha
    rw [h1, h2]

/-- For an odd prime $p$, the complex-valued Legendre character `legendreChar p` is primitive. -/
theorem legendreChar_isPrimitive {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    (legendreChar p).IsPrimitive := by
  have hp : p.Prime := Fact.out
  rw [legendreChar_eq_changeLevel_fundamentalDiscriminantCharCast hp2,
    DirichletCharacter.isPrimitive_def, DirichletCharacter.conductor_changeLevel,
    TauCeti.Multiquadratic.conductor_fundamentalDiscriminantCharCast,
    natAbs_oddPrimeDiscriminant hp hp2]

/-- For an odd prime $p$, the complex-valued Legendre character `legendreChar p` is nontrivial. -/
theorem legendreChar_ne_one {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    legendreChar p ≠ 1 := by
  have hp : p.Prime := Fact.out
  intro h1
  have hp1 : p = 1 := ((legendreChar_isPrimitive hp2).eq_one_iff).mp h1
  exact hp.ne_one hp1

/-- For an odd prime $p$, the Dirichlet $L$-function of `legendreChar p` equals that of
`TauCeti.Multiquadratic.fundamentalDiscriminantCharCast` at every $s \in \mathbb{C}$. -/
theorem legendreChar_LFunction_eq_fundamentalDiscriminantCharCast {p : ℕ} [Fact p.Prime]
    (hp2 : p ≠ 2) (s : ℂ) :
    (legendreChar p).LFunction s =
      @DirichletCharacter.LFunction _
        (isFundamentalDiscr_oddPrimeDiscriminant (Fact.out : p.Prime) hp2).neZero_natAbs
        (TauCeti.Multiquadratic.fundamentalDiscriminantCharCast ℂ
          (TauCeti.Multiquadratic.oddPrimeDiscriminant p)
          (isFundamentalDiscr_oddPrimeDiscriminant (Fact.out : p.Prime) hp2)) s := by
  have hp : p.Prime := Fact.out
  set D : ℤ := TauCeti.Multiquadratic.oddPrimeDiscriminant p
  have hD : Int.IsFundamentalDiscr D := isFundamentalDiscr_oddPrimeDiscriminant hp hp2
  have hnat : D.natAbs = p := natAbs_oddPrimeDiscriminant hp hp2
  have : NeZero D.natAbs := hD.neZero_natAbs
  set χ := TauCeti.Multiquadratic.fundamentalDiscriminantCharCast ℂ D hD
  have hD_ne_one : D ≠ 1 := by
    intro h1
    have : D.natAbs = 1 := by simp [h1]
    exact hp.ne_one (hnat.symm.trans this)
  have hχ_ne_one : χ ≠ 1 := by
    intro h1
    exact hD_ne_one ((TauCeti.Multiquadratic.fundamentalDiscriminantCharCast_eq_one_iff hD).mp h1)
  rw [legendreChar_eq_changeLevel_fundamentalDiscriminantCharCast hp2,
    DirichletCharacter.LFunction_changeLevel (dvd_of_eq hnat) χ (Or.inl hχ_ne_one),
    hp.primeFactors, Finset.prod_singleton]
  have hp_cast : (p : ZMod D.natAbs) = 0 := by
    rw [← hnat, ZMod.natCast_self]
  have hDnat_ne_one : D.natAbs ≠ 1 := by
    rw [hnat]
    exact hp.ne_one
  have hχp : χ (p : ZMod D.natAbs) = 0 := by
    rw [hp_cast]
    exact DirichletCharacter.map_zero' χ hDnat_ne_one
  simp [hχp]

/-! ### Agreement with the Liouville function modulo a prime -/

private lemma sum_neg_one_pow_range_even :
    ∀ {m : ℕ}, Even m → ∑ k ∈ Finset.range m, (-1 : ℂ) ^ k = 0 := by
  rintro m ⟨r, rfl⟩
  induction r with
  | zero => simp
  | succ r ih =>
    have hsplit : r + 1 + (r + 1) = (r + r) + 2 := by omega
    rw [hsplit, Finset.sum_range_succ, Finset.sum_range_succ, ih]
    have hpow : (-1 : ℂ) ^ (r + r) = 1 := by
      rw [← two_mul, pow_mul]
      norm_num
    rw [pow_succ, hpow]
    ring

private lemma sum_zmod_erase_zero_eq_sum_range_pow {α : Type*} [AddCommMonoid α]
    {p d : ℕ} [Fact p.Prime] (hp2 : 2 < p) (hprim : IsPrimitiveRoot (d : ZMod p) (p - 1))
    (f : ZMod p → α) :
    ∑ ξ ∈ (Finset.univ : Finset (ZMod p)).erase 0, f ξ =
      ∑ k ∈ Finset.range (p - 1), f ((d : ZMod p) ^ k) := by
  have : NeZero (p - 1) := ⟨by omega⟩
  have hd_ne : (d : ZMod p) ≠ 0 := hprim.ne_zero (by omega)
  symm
  refine Finset.sum_nbij (fun k ↦ (d : ZMod p) ^ k) ?_ ?_ ?_ ?_
  · intro k _
    exact Finset.mem_erase.mpr ⟨pow_ne_zero k hd_ne, Finset.mem_univ _⟩
  · intro i hi j hj heq
    exact hprim.pow_inj (Finset.mem_range.mp hi) (Finset.mem_range.mp hj) heq
  · intro ξ hξ
    have hξ0 : ξ ≠ 0 := (Finset.mem_erase.mp (Finset.mem_coe.mp hξ)).1
    obtain ⟨k, hk, hdk⟩ := hprim.eq_pow_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one hξ0)
    exact ⟨k, Finset.mem_coe.mpr (Finset.mem_range.mpr hk), hdk⟩
  · intro _ _; rfl

private lemma sum_liouvilleExpSum_eq_zero (p : ℕ) [Fact p.Prime] :
    ∑ ξ : ZMod p, liouvilleExpSum p ξ = 0 := by
  have h := sum_liouvilleExpSum_mul_stdAddChar_neg p 0
  have hzero : ∀ n ∈ Finset.Ico 1 p,
      (if (n : ZMod p) = 0 then (liouville n : ℂ) else 0) = 0 := by
    intro n hn
    rw [Finset.mem_Ico] at hn
    have hne : (n : ZMod p) ≠ 0 := by
      intro h0
      exact absurd (Nat.le_of_dvd hn.1 ((ZMod.natCast_eq_zero_iff n p).mp h0)) (by omega)
    exact ite_eq_right_iff.mpr fun h0 ↦ absurd h0 hne
  rw [Finset.sum_congr rfl hzero, Finset.sum_const_zero, mul_zero] at h
  simpa using h

private lemma norm_liouvilleExpSum_zero_lt {p : ℕ} [Fact p.Prime] (hp2 : 2 < p) :
    ‖liouvilleExpSum p 0‖ < ((p - 1 : ℕ) : ℝ) := by
  rw [liouvilleExpSum_zero]
  have hsplit : Finset.Ico 1 p = insert 1 (insert 2 (Finset.Ico 3 p)) := by
    ext n
    simp only [Finset.mem_Ico, Finset.mem_insert]
    omega
  have h1_not : (1 : ℕ) ∉ insert 2 (Finset.Ico 3 p) := by
    simp only [Finset.mem_insert, Finset.mem_Ico]
    omega
  have h2_not : (2 : ℕ) ∉ Finset.Ico 3 p := by
    simp only [Finset.mem_Ico]
    omega
  rw [hsplit, Finset.sum_insert h1_not, Finset.sum_insert h2_not, liouville_apply_one,
    liouville_apply_prime Nat.prime_two]
  have hcancel : (1 : ℂ) + ((-1 : ℂ) + ∑ n ∈ Finset.Ico 3 p, (liouville n : ℂ)) =
      ∑ n ∈ Finset.Ico 3 p, (liouville n : ℂ) := by ring
  rw [Int.cast_one, Int.cast_neg, Int.cast_one, hcancel]
  have hle : ‖∑ n ∈ Finset.Ico 3 p, (liouville n : ℂ)‖ ≤ ((p - 3 : ℕ) : ℝ) := by
    calc
      ‖∑ n ∈ Finset.Ico 3 p, (liouville n : ℂ)‖
        ≤ ∑ n ∈ Finset.Ico 3 p, ‖(liouville n : ℂ)‖ := norm_sum_le _ _
      _ = ∑ _n ∈ Finset.Ico 3 p, (1 : ℝ) := by
          refine Finset.sum_congr rfl fun n hn ↦ ?_
          rw [Finset.mem_Ico] at hn
          rcases liouville_eq_one_or_neg_one (by omega : n ≠ 0) with h | h <;> simp [h]
      _ = ((p - 3 : ℕ) : ℝ) := by simp
  have hlt : ((p - 3 : ℕ) : ℝ) < ((p - 1 : ℕ) : ℝ) := by
    exact_mod_cast (show p - 3 < p - 1 by omega)
  exact hle.trans_lt hlt

private lemma legendreSym_eq_neg_one_of_primitiveRoot {p d : ℕ} [Fact p.Prime] (hp2 : 2 < p)
    (hd_ne : (d : ZMod p) ≠ 0) (hprim : IsPrimitiveRoot (d : ZMod p) (p - 1)) :
    legendreSym p d = -1 := by
  rw [legendreSym.eq_neg_one_iff']
  intro hsq
  have hpow : (d : ZMod p) ^ (p / 2) = 1 := (ZMod.euler_criterion p hd_ne).mp hsq
  exact hprim.pow_ne_one_of_pos_of_lt (by omega) (by omega) hpow

/-- Agreement of the Liouville function with the Legendre symbol on `{0, ..., p - 1}` given
dilation by a primitive root modulo an odd prime `p`. -/
theorem liouville_eq_legendreSym_of_primitiveRoot {p d : ℕ} [Fact p.Prime] (hp2 : 2 < p)
    (hEq : |liouvilleConvSum p| = (p : ℤ) - 1) (hd2 : 2 ≤ d) (hdp : d < p)
    (hprim : IsPrimitiveRoot (d : ZMod p) (p - 1))
    (hdil : ∀ ξ : ZMod p,
      liouvilleExpSum p ((d : ZMod p) * ξ) = (liouville d : ℂ) * liouvilleExpSum p ξ)
    {n : ℕ} (hn : n < p) :
    liouville n = legendreSym p n := by
  have hp : p.Prime := Fact.out
  have hp_odd : Odd p := hp.odd_of_ne_two (by omega)
  have hpm1_even : Even (p - 1) := by
    obtain ⟨m, hm⟩ := hp_odd
    exact ⟨m, by omega⟩
  have hd_ne : (d : ZMod p) ≠ 0 := by
    intro h0
    exact absurd (Nat.le_of_dvd (by omega) ((ZMod.natCast_eq_zero_iff d p).mp h0)) (by omega)
  have hpow : ∀ k : ℕ,
      liouvilleExpSum p ((d : ZMod p) ^ k) = (liouville d : ℂ) ^ k * liouvilleExpSum p 1 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', hdil ((d : ZMod p) ^ k), ih, pow_succ']
      ring
  have hsum_rel :
      liouvilleExpSum p 0 +
        (∑ k ∈ Finset.range (p - 1), (liouville d : ℂ) ^ k) * liouvilleExpSum p 1 = 0 := by
    have h0 := sum_liouvilleExpSum_eq_zero p
    rw [← Finset.add_sum_erase Finset.univ (liouvilleExpSum p) (Finset.mem_univ 0),
      sum_zmod_erase_zero_eq_sum_range_pow hp2 hprim] at h0
    simp_rw [hpow, ← Finset.sum_mul] at h0
    exact h0
  have hld_neg : liouville d = -1 := by
    rcases liouville_eq_one_or_neg_one (by omega : d ≠ 0) with hd1 | hdm1
    · exfalso
      have hgeom : ∑ k ∈ Finset.range (p - 1), (liouville d : ℂ) ^ k = ((p - 1 : ℕ) : ℂ) := by
        simp [hd1]
      rw [hgeom] at hsum_rel
      have hS0 : liouvilleExpSum p 0 = -(((p - 1 : ℕ) : ℂ) * liouvilleExpSum p 1) :=
        eq_neg_of_add_eq_zero_left hsum_rel
      have hnorm0 : ‖liouvilleExpSum p 0‖ = ((p - 1 : ℕ) : ℝ) * ‖liouvilleExpSum p 1‖ := by
        rw [hS0, norm_neg, norm_mul, Complex.norm_natCast]
      have hsq := sum_liouvilleExpSum_sq p
      rw [← Finset.add_sum_erase Finset.univ (fun ξ ↦ liouvilleExpSum p ξ ^ 2)
        (Finset.mem_univ 0), sum_zmod_erase_zero_eq_sum_range_pow hp2 hprim] at hsq
      have hterm_sq : ∀ k ∈ Finset.range (p - 1),
          liouvilleExpSum p ((d : ZMod p) ^ k) ^ 2 = liouvilleExpSum p 1 ^ 2 := by
        intro k _
        rw [hpow k, hd1, Int.cast_one, one_pow, one_mul]
      rw [Finset.sum_congr rfl hterm_sq, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
        hS0] at hsq
      have hfacC : ((p - 1 : ℕ) : ℂ) ^ 2 + ((p - 1 : ℕ) : ℂ) =
          (p : ℂ) * ((p - 1 : ℕ) : ℂ) := by
        have hcast : ((p - 1 : ℕ) : ℂ) = (p : ℂ) - 1 := by
          rw [Nat.cast_sub (by omega), Nat.cast_one]
        rw [hcast]
        ring
      have hlhs_eq :
          (p : ℂ) * ((p - 1 : ℕ) : ℂ) * liouvilleExpSum p 1 ^ 2 =
            (p : ℂ) * (liouvilleConvSum p : ℂ) := by
        calc
          (p : ℂ) * ((p - 1 : ℕ) : ℂ) * liouvilleExpSum p 1 ^ 2
            = (((p - 1 : ℕ) : ℂ) ^ 2 + ((p - 1 : ℕ) : ℂ)) * liouvilleExpSum p 1 ^ 2 := by
                rw [hfacC]
          _ = (-(((p - 1 : ℕ) : ℂ) * liouvilleExpSum p 1)) ^ 2 +
                ((p - 1 : ℕ) : ℂ) * liouvilleExpSum p 1 ^ 2 := by ring
          _ = (p : ℂ) * (liouvilleConvSum p : ℂ) := hsq
      have hnorm_eq := congrArg norm hlhs_eq
      have hconv_norm : ‖(liouvilleConvSum p : ℂ)‖ = ((p - 1 : ℕ) : ℝ) := by
        rw [Complex.norm_intCast]
        have hEqR : |(liouvilleConvSum p : ℝ)| = ((p : ℤ) - 1 : ℤ) := by exact_mod_cast hEq
        rw [hEqR, Int.cast_sub, Int.cast_natCast, Int.cast_one, Nat.cast_sub (by omega),
          Nat.cast_one]
      simp only [norm_mul, norm_pow, Complex.norm_natCast, hconv_norm] at hnorm_eq
      have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (by omega)
      have hp1_pos : (0 : ℝ) < ((p - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      have hpos : (p : ℝ) * ((p - 1 : ℕ) : ℝ) ≠ 0 := by positivity
      have hsq1 : ‖liouvilleExpSum p 1‖ ^ 2 = 1 :=
        mul_left_cancel₀ hpos (hnorm_eq.trans (mul_one _).symm)
      have hnorm1 : ‖liouvilleExpSum p 1‖ = 1 := by
        nlinarith [norm_nonneg (liouvilleExpSum p 1)]
      rw [hnorm1, mul_one] at hnorm0
      exact (norm_liouvilleExpSum_zero_lt hp2).ne hnorm0
    · exact hdm1
  have hS0_zero : liouvilleExpSum p 0 = 0 := by
    rw [hld_neg, Int.cast_neg, Int.cast_one, sum_neg_one_pow_range_even hpm1_even, zero_mul,
      add_zero] at hsum_rel
    exact hsum_rel
  have hchid : legendreChar p (d : ZMod p) = -1 := by
    rw [legendreChar_natCast, legendreSym_eq_neg_one_of_primitiveRoot hp2 hd_ne hprim]
    simp
  have hS_eq : ∀ ξ : ZMod p, liouvilleExpSum p ξ = legendreChar p ξ * liouvilleExpSum p 1 := by
    intro ξ
    by_cases hξ : ξ = 0
    · subst hξ
      simp [hS0_zero]
    · have : NeZero (p - 1) := ⟨by omega⟩
      obtain ⟨k, _, rfl⟩ := hprim.eq_pow_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one hξ)
      rw [hpow k, map_pow, hchid, hld_neg]
      simp
  set τ_conj : ℂ := ∑ ζ : ZMod p, legendreChar p ζ * ZMod.stdAddChar (-ζ)
  have hformula : ∀ m : ℕ, 1 ≤ m → m < p →
      (p : ℂ) * (liouville m : ℂ) =
        (legendreSym p m : ℂ) * (liouvilleExpSum p 1 * τ_conj) := by
    intro m hm1 hmp
    have hm_ne : (m : ZMod p) ≠ 0 := by
      intro h0
      exact absurd (Nat.le_of_dvd hm1 ((ZMod.natCast_eq_zero_iff m p).mp h0)) (by omega)
    have hinv := sum_liouvilleExpSum_mul_stdAddChar_neg p (m : ZMod p)
    have hrhs :
        (∑ k ∈ Finset.Ico 1 p, if (k : ZMod p) = (m : ZMod p) then (liouville k : ℂ) else 0) =
          (liouville m : ℂ) := by
      rw [Finset.sum_eq_single m]
      · simp
      · intro k hk hkm
        rw [Finset.mem_Ico] at hk
        have hne : (k : ZMod p) ≠ (m : ZMod p) := fun hcast ↦ hkm
          ((ZMod.val_natCast_of_lt hk.2).symm.trans
            ((congrArg ZMod.val hcast).trans (ZMod.val_natCast_of_lt hmp)))
        exact ite_eq_right_iff.mpr fun h ↦ absurd h hne
      · intro hnot
        exact absurd (Finset.mem_Ico.mpr ⟨hm1, hmp⟩) hnot
    rw [hrhs] at hinv
    have hchim_sq : legendreChar p (m : ZMod p) * legendreChar p (m : ZMod p) = 1 := by
      rw [legendreChar_natCast]
      have hsq : legendreSym p (m : ℤ) ^ 2 = 1 := legendreSym.sq_one p (by simpa using hm_ne)
      have hsqC : (legendreSym p m : ℂ) ^ 2 = 1 := by exact_mod_cast hsq
      simpa [sq] using hsqC
    have hgauss :
        ∑ ξ : ZMod p, legendreChar p ξ * ZMod.stdAddChar (-(m : ZMod p) * ξ) =
          legendreChar p (m : ZMod p) * τ_conj := by
      have hbij :
          ∑ ξ : ZMod p,
            legendreChar p ((m : ZMod p) * ξ) * ZMod.stdAddChar (-((m : ZMod p) * ξ)) =
          τ_conj :=
        Fintype.sum_bijective (fun ξ : ZMod p ↦ (m : ZMod p) * ξ)
          (mulLeft_bijective₀ (m : ZMod p) hm_ne) _ _ fun _ ↦ rfl
      rw [← hbij, Finset.mul_sum]
      refine Finset.sum_congr rfl fun ξ _ ↦ ?_
      rw [map_mul (legendreChar p), ← mul_assoc, ← mul_assoc, hchim_sq, one_mul, neg_mul]
    calc
      (p : ℂ) * (liouville m : ℂ)
        = ∑ ξ : ZMod p, liouvilleExpSum p ξ * ZMod.stdAddChar (-(m : ZMod p) * ξ) := hinv.symm
      _ = ∑ ξ : ZMod p,
            liouvilleExpSum p 1 * (legendreChar p ξ * ZMod.stdAddChar (-(m : ZMod p) * ξ)) := by
            refine Finset.sum_congr rfl fun ξ _ ↦ ?_
            rw [hS_eq ξ]
            ring
      _ = liouvilleExpSum p 1 *
            ∑ ξ : ZMod p, legendreChar p ξ * ZMod.stdAddChar (-(m : ZMod p) * ξ) := by
            rw [← Finset.mul_sum]
      _ = liouvilleExpSum p 1 * (legendreChar p (m : ZMod p) * τ_conj) := by rw [hgauss]
      _ = (legendreSym p m : ℂ) * (liouvilleExpSum p 1 * τ_conj) := by
            rw [legendreChar_natCast]
            ring
  have hconst : liouvilleExpSum p 1 * τ_conj = (p : ℂ) := by
    have h1 := hformula 1 le_rfl (by omega)
    simpa [liouville_apply_one, legendreSym.at_one] using h1.symm
  rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · simp [legendreSym.at_zero]
  · have hn_eq := hformula n hn_pos hn
    rw [hconst, mul_comm (legendreSym p n : ℂ) (p : ℂ)] at hn_eq
    have hp_ne : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
    have hC : (liouville n : ℂ) = (legendreSym p n : ℂ) := mul_left_cancel₀ hp_ne hn_eq
    exact_mod_cast hC

/-- If $p > 2$ is prime and $|\mathcal{L}_\lambda(p)| = p - 1$, then $\lambda(n) = \chi_p(n)$
for all $n < p$. -/
theorem liouville_eq_legendreSym_of_abs_liouvilleConvSum_eq {p : ℕ} [Fact p.Prime] (hp2 : 2 < p)
    (hEq : |liouvilleConvSum p| = (p : ℤ) - 1) {n : ℕ} (hn : n < p) :
    liouville n = legendreSym p n := by
  have hp : p.Prime := Fact.out
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
  have hord : orderOf g = p - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, ZMod.card_units]
  have hprim_g : IsPrimitiveRoot (g : ZMod p) (p - 1) :=
    IsPrimitiveRoot.coe_units_iff.mpr (IsPrimitiveRoot.iff_orderOf.mpr hord)
  set d : ℕ := (g : ZMod p).val
  have hdp : d < p := ZMod.val_lt _
  have hd_cast : (d : ZMod p) = (g : ZMod p) := ZMod.natCast_zmod_val _
  have hprim : IsPrimitiveRoot (d : ZMod p) (p - 1) := by
    rwa [hd_cast]
  have hd_ne_zero : d ≠ 0 := by
    intro h0
    have : (g : ZMod p) = 0 := by rw [← hd_cast, h0, Nat.cast_zero]
    exact g.ne_zero this
  have hd_ne_one : d ≠ 1 := by
    intro h1
    have : (d : ZMod p) = 1 := by simp [h1]
    exact hprim.ne_one (by omega) this
  have hd2 : 2 ≤ d := by omega
  have hdil : ∀ ξ : ZMod p,
      liouvilleExpSum p ((d : ZMod p) * ξ) = (liouville d : ℂ) * liouvilleExpSum p ξ :=
    liouvilleExpSum_mul_of_lt hp hEq (by omega) hdp
  exact liouville_eq_legendreSym_of_primitiveRoot hp2 hEq hd2 hdp hprim hdil hn

/-! ### Extension of agreement to prime powers -/

private lemma liouville_eq_legendreSym_of_forall_prime_lt {p B : ℕ} [Fact p.Prime]
    (hprime : ∀ q : ℕ, q.Prime → q < B → q ≠ p → liouville q = legendreSym p q) :
    ∀ n : ℕ, 1 ≤ n → n < B → ¬ p ∣ n → liouville n = legendreSym p n := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn1 hnB hndvd
    rcases eq_or_lt_of_le hn1 with rfl | hn_gt
    · simp [liouville_apply_one, legendreSym.at_one]
    · obtain ⟨q, hq, hqn⟩ := Nat.exists_prime_and_dvd (by omega : n ≠ 1)
      obtain ⟨b, rfl⟩ := hqn
      have hb_pos : 1 ≤ b := Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at hn1
      have hq_le : q ≤ q * b := Nat.le_mul_of_pos_right q hb_pos
      have hqB : q < B := lt_of_le_of_lt hq_le hnB
      have hb_lt : b < q * b := lt_mul_of_one_lt_left hb_pos hq.one_lt
      have hqp : q ≠ p := fun heq ↦ hndvd (by subst heq; exact dvd_mul_right q b)
      have hpb : ¬ p ∣ b := fun hdvd ↦ hndvd (dvd_mul_of_dvd_right hdvd q)
      rw [liouville_apply_mul q b, Nat.cast_mul, legendreSym.mul,
        hprime q hq hqB hqp, ih b hb_lt hb_pos (hb_lt.trans hnB) hpb]

/-- Extension to prime powers: if $p$ is prime, $k \ge 1$, and $|\mathcal{L}_\lambda(p^k)| =
p^k - 1$, then $\lambda(n) = \chi_p(n)$ for every $n < p^k$ with $p \nmid n$. -/
theorem liouville_eq_legendreSym_of_abs_liouvilleConvSum_pow_eq {p k : ℕ} [Fact p.Prime]
    (hk : 1 ≤ k) (hEq : |liouvilleConvSum (p ^ k)| = ((p ^ k : ℕ) : ℤ) - 1)
    {n : ℕ} (hn : n < p ^ k) (hndvd : ¬ p ∣ n) :
    liouville n = legendreSym p n := by
  have hp : p.Prime := Fact.out
  by_cases hp2_eq : p = 2
  · subst hp2_eq
    rcases eq_or_lt_of_le hk with rfl | hk2
    · have hn1 : n = 1 := by omega
      subst hn1
      simp [liouville_apply_one, legendreSym.at_one]
    · have h4_dvd : 4 ∣ 2 ^ k := by
        rw [show (4 : ℕ) = 2 ^ 2 by norm_num]
        exact pow_dvd_pow 2 (by omega)
      have h4 := abs_liouvilleConvSum_dvd_eq hEq h4_dvd
      simp at h4
  · have hp2 : 2 < p := lt_of_le_of_ne hp.two_le (Ne.symm hp2_eq)
    have hp_dvd_pk : p ∣ p ^ k := dvd_pow_self p (by omega)
    have hEq_p : |liouvilleConvSum p| = (p : ℤ) - 1 := abs_liouvilleConvSum_dvd_eq hEq hp_dvd_pk
    have hbase : ∀ m : ℕ, m < p → liouville m = legendreSym p m :=
      fun _ hm ↦ liouville_eq_legendreSym_of_abs_liouvilleConvSum_eq hp2 hEq_p hm
    have hpm1_eq : liouville (p - 1) = legendreSym p (-1) := by
      rw [hbase (p - 1) (by omega)]
      simp only [legendreSym, Int.cast_natCast, Int.cast_neg, Int.cast_one]
      congr 1
      rw [Nat.cast_sub hp.pos, ZMod.natCast_self, Nat.cast_one, zero_sub]
    have hprime : ∀ q : ℕ, q.Prime → q < p ^ k → q ≠ p → liouville q = legendreSym p q := by
      intro q
      induction q using Nat.strong_induction_on with
      | ind q ih =>
        intro hq hq_lt hqp
        by_cases hq_lt_p : q < p
        · exact hbase q hq_lt_p
        · have hp_lt_q : p < q := lt_of_le_of_ne (not_lt.mp hq_lt_p) hqp.symm
          have hex : ∃ j : ℕ, q < p ^ j := ⟨k, hq_lt⟩
          classical
          set j : ℕ := Nat.find hex
          have hq_lt_pj : q < p ^ j := Nat.find_spec hex
          have hj_le_k : j ≤ k := Nat.find_min' hex hq_lt
          have hj2 : 2 ≤ j := by
            by_contra hlt2
            push Not at hlt2
            interval_cases j
            · simp only [pow_zero] at hq_lt_pj; omega
            · simp only [pow_one] at hq_lt_pj; omega
          have hpj1_le_q : p ^ (j - 1) ≤ q := by
            have hnot := Nat.find_min hex (show j - 1 < j by omega)
            omega
          have hpj1_lt_q : p ^ (j - 1) < q := by
            refine lt_of_le_of_ne hpj1_le_q ?_
            intro heq
            have hpdvd_q : p ∣ q := by
              rw [← heq]
              exact dvd_pow_self p (by omega)
            exact hqp ((hq.eq_one_or_self_of_dvd p hpdvd_q).resolve_left hp.ne_one).symm
          set m : ℕ := p ^ j / q
          set n₀ : ℕ := m * q
          set r : ℕ := p ^ j - n₀
          have hm1 : 1 ≤ m := Nat.div_pos hq_lt_pj.le hq.pos
          have hmp : m < p := by
            rw [Nat.div_lt_iff_lt_mul hq.pos]
            have hpj_eq : p ^ j = p ^ (j - 1) * p := by
              conv_lhs => rw [show j = (j - 1) + 1 by omega, pow_succ]
            rw [hpj_eq, mul_comm (p ^ (j - 1)) p]
            exact Nat.mul_lt_mul_of_pos_left hpj1_lt_q hp.pos
          have hn₀_le : n₀ ≤ p ^ j := Nat.div_mul_le_self (p ^ j) q
          have hn₀_ne : n₀ ≠ p ^ j := by
            intro heq
            have hq_dvd_pj : q ∣ p ^ j := ⟨m, by rw [mul_comm, ← heq]⟩
            have hq_dvd_p : q ∣ p := hq.dvd_of_dvd_pow hq_dvd_pj
            exact hqp ((hp.eq_one_or_self_of_dvd q hq_dvd_p).resolve_left hq.ne_one)
          have hn₀_lt : n₀ < p ^ j := lt_of_le_of_ne hn₀_le hn₀_ne
          have hn₀_pos : 1 ≤ n₀ := Nat.mul_pos hm1 hq.pos
          have hr_pos : 1 ≤ r := by omega
          have hr_lt_q : r < q := by
            have hdiv : n₀ + p ^ j % q = p ^ j := by
              simpa [n₀, m, mul_comm] using Nat.div_add_mod (p ^ j) q
            have hr_eq : r = p ^ j % q := by omega
            rw [hr_eq]
            exact Nat.mod_lt _ hq.pos
          have hndvd_n₀ : ¬ p ∣ n₀ := by
            intro hdvd
            rcases hp.dvd_mul.mp hdvd with hpm | hpq
            · exact absurd (Nat.le_of_dvd hm1 hpm) (by omega)
            · exact hqp ((hq.eq_one_or_self_of_dvd p hpq).resolve_left hp.ne_one).symm
          have hp_dvd_pj : p ∣ p ^ j := dvd_pow_self p (by omega)
          have hndvd_r : ¬ p ∣ r := by
            intro hdvd
            have hadd : r + n₀ = p ^ j := Nat.sub_add_cancel hn₀_le
            have : p ∣ n₀ := (Nat.dvd_add_right hdvd).mp (by rwa [hadd])
            exact hndvd_n₀ this
          have hEq_j : |liouvilleConvSum (p ^ j)| = ((p ^ j : ℕ) : ℤ) - 1 :=
            abs_liouvilleConvSum_dvd_eq hEq (pow_dvd_pow p hj_le_k)
          have hconv_j : liouville n₀ * liouville r = liouville (p ^ j - 1) :=
            liouville_mul_sub_eq_of_abs_liouvilleConvSum_eq hEq_j hn₀_pos hn₀_lt
          have hsub_j : liouville (p ^ j - 1) = liouville (p - 1) :=
            liouville_sub_one_eq_of_dvd hEq_j hp_dvd_pj hp.one_lt
          have hlhs : liouville n₀ * liouville r = legendreSym p (-1) := by
            rw [hconv_j, hsub_j, hpm1_eq]
          have hmod_neg : (r : ZMod p) = -(n₀ : ZMod p) := by
            have hsum_z : (r : ZMod p) + (n₀ : ZMod p) = 0 := by
              rw [← Nat.cast_add, Nat.sub_add_cancel hn₀_le, Nat.cast_pow, ZMod.natCast_self,
                zero_pow (by omega)]
            exact eq_neg_of_add_eq_zero_left hsum_z
          have hleg_r : legendreSym p r = legendreSym p (-1) * legendreSym p n₀ := by
            simp only [legendreSym, Int.cast_natCast, Int.cast_neg, Int.cast_one, hmod_neg]
            rw [show -(n₀ : ZMod p) = (-1 : ZMod p) * (n₀ : ZMod p) by ring, map_mul]
          have hn₀_zmod_ne : ((n₀ : ℤ) : ZMod p) ≠ 0 := by
            intro h0
            rw [Int.cast_natCast] at h0
            exact hndvd_n₀ ((ZMod.natCast_eq_zero_iff n₀ p).mp h0)
          have hrhs : legendreSym p n₀ * legendreSym p r = legendreSym p (-1) := by
            rw [hleg_r]
            have hsq : legendreSym p (n₀ : ℤ) ^ 2 = 1 := legendreSym.sq_one p hn₀_zmod_ne
            calc
              legendreSym p n₀ * (legendreSym p (-1) * legendreSym p n₀)
                = legendreSym p (-1) * legendreSym p n₀ ^ 2 := by ring
              _ = legendreSym p (-1) := by rw [hsq, mul_one]
          have hm_eq : liouville m = legendreSym p m := hbase m hmp
          have hr_eq : liouville r = legendreSym p r := by
            refine liouville_eq_legendreSym_of_forall_prime_lt (B := q) ?_ r hr_pos hr_lt_q
              hndvd_r
            intro t ht htq htp
            exact ih t htq ht (htq.trans hq_lt) htp
          have heq_prod :
              (liouville m * liouville r) * liouville q =
                (liouville m * liouville r) * legendreSym p q := by
            have hstep : liouville n₀ * liouville r = legendreSym p n₀ * legendreSym p r :=
              hlhs.trans hrhs.symm
            change liouville (m * q) * liouville r =
              legendreSym p ((m * q : ℕ) : ℤ) * legendreSym p r at hstep
            rw [liouville_apply_mul m q, Nat.cast_mul, legendreSym.mul, ← hm_eq, ← hr_eq] at hstep
            linear_combination hstep
          have hmr_ne : liouville m * liouville r ≠ 0 :=
            mul_ne_zero (liouville_ne_zero (by omega)) (liouville_ne_zero (by omega))
          exact mul_left_cancel₀ hmr_ne heq_prod
    have hn_pos : 1 ≤ n := Nat.pos_of_ne_zero fun h0 ↦ hndvd (by subst h0; exact dvd_zero p)
    exact liouville_eq_legendreSym_of_forall_prime_lt hprime n hn_pos hn hndvd

/-- Prime evaluation corollary: if $p$ is prime, $k \ge 1$, and $|\mathcal{L}_\lambda(p^k)| =
p^k - 1$, then $\chi_p(q) = -1$ for every prime $q < p^k$ with $q \ne p$. -/
theorem legendreSym_prime_eq_neg_one_of_abs_liouvilleConvSum_pow_eq {p k q : ℕ} [Fact p.Prime]
    (hk : 1 ≤ k) (hEq : |liouvilleConvSum (p ^ k)| = ((p ^ k : ℕ) : ℤ) - 1)
    (hq : q.Prime) (hq_lt : q < p ^ k) (hqp : q ≠ p) :
    legendreSym p q = -1 := by
  have hp : p.Prime := Fact.out
  have hndvd : ¬ p ∣ q := fun hdvd ↦
    hqp ((hq.eq_one_or_self_of_dvd p hdvd).resolve_left hp.ne_one).symm
  rw [← liouville_eq_legendreSym_of_abs_liouvilleConvSum_pow_eq hk hEq hq_lt hndvd,
    liouville_apply_prime hq]

end Papers.arxiv_2404_12117
