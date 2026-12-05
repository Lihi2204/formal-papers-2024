module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sumandeep Kaur, Surender Kumar, László
   Remete, "On the index of power compositional polynomials", arXiv:2404.17351,
   https://arxiv.org/abs/2404.17351, DOI: https://doi.org/10.1016/j.ffa.2025.102642. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_17351.PrimePowerTheorems
public import Mathlib.Data.Nat.Fib.Basic
public import Mathlib.NumberTheory.LegendreSymbol.Basic

import PaperLib.Data.Nat.Zeckendorf
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Polynomial.Eval.Irreducible
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.IntervalCases
import TauCeti.Algebra.Polynomial.MapZMod

/-!
# Fibonacci Power-Compositional Polynomials and Wall–Sun–Sun Primes

This module formalizes Proposition 4.5 and the accompanying Wall–Sun–Sun prime remark of Section 4
of Sumandeep Kaur, Surender Kumar, and László Remete, *On the index of power compositional
polynomials* (`arXiv:2404.17351`, DOI `10.1016/j.ffa.2025.102642`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2404_17351.monic_X_sq_sub_X_sub_one`,
  `Papers.arxiv_2404_17351.isMonogenic_X_sq_sub_X_sub_one`: monicity and monogenicity of
  `X ^ 2 - X - 1 : ℤ[X]`.
* `Papers.arxiv_2404_17351.isMonogenic_X_sq_sub_X_sub_one_comp_X_pow`: Proposition 4.5, showing
  that `(X ^ 2 - X - 1).comp (X ^ k)` is monogenic whenever every prime factor of `k` is `< 10000`
  and `(X ^ 2 - X - 1).comp (X ^ k)` is irreducible over `ℚ`.
* `Papers.arxiv_2404_17351.irreducible_map_rat_X_sq_sub_X_sub_one_comp_X_sq`,
  `Papers.arxiv_2404_17351.isMonogenic_X_sq_sub_X_sub_one_comp_X_sq`: non-vacuity witness for
  `k = 2` (`X ^ 4 - X ^ 2 - 1`).
* `Papers.arxiv_2404_17351.dvd_intIndex_X_sq_sub_X_sub_one_comp_X_pow_iff_wallSunSun`: the
  Wall–Sun–Sun prime characterization for odd primes `p ≠ 5`.

## Source correspondence

* `main.tex` (`arXiv:2404.17351`), Section 4:
  - Proposition 4.5 (lines 865–871): `isMonogenic_X_sq_sub_X_sub_one_comp_X_pow`;
  - Remark (lines 873–875, citing L. Jones `\cite{ljsun}`):
    `dvd_intIndex_X_sq_sub_X_sub_one_comp_X_pow_iff_wallSunSun`.

## Formalization Notes

None in the results covered by this module.
-/

public section

namespace Papers.arxiv_2404_17351

open Polynomial
open PaperLib.Polynomial

/-! ### 1. Base properties of `X ^ 2 - X - 1` and Fibonacci polynomial reduction -/

/-- The polynomial `X ^ 2 - X - 1 : ℤ[X]` is monic. -/
theorem monic_X_sq_sub_X_sub_one : (X ^ 2 - X - 1 : ℤ[X]).Monic := by
  have hdeg : (-X - 1 : ℤ[X]).degree < (2 : ℕ) := by compute_degree!
  simpa [sub_eq_add_neg, add_assoc] using monic_X_pow_add hdeg

private lemma degree_X_sq_sub_X_sub_one : (X ^ 2 - X - 1 : ℤ[X]).degree = 2 := by
  rw [degree_eq_natDegree monic_X_sq_sub_X_sub_one.ne_zero,
    show (X ^ 2 - X - 1 : ℤ[X]).natDegree = 2 by compute_degree!]; rfl

private lemma irreducible_map_rat_X_sq_sub_X_sub_one :
    Irreducible ((X ^ 2 - X - 1 : ℤ[X]).map (algebraMap ℤ ℚ)) := by
  let π₂ := Int.castRingHom (ZMod 2)
  have hirr2 : Irreducible ((X ^ 2 - X - 1 : ℤ[X]).map π₂) := by
    rw [show (X ^ 2 - X - 1 : ℤ[X]).map π₂ = X ^ 2 - X - 1 by simp]
    refine irreducible_of_degree_le_three_of_not_isRoot
      (by rw [show (X ^ 2 - X - 1 : (ZMod 2)[X]).natDegree = 2 by compute_degree!]; decide)
      fun r ↦ by simp only [IsRoot.def, eval_sub, eval_pow, eval_X, eval_one]; revert r; decide
  exact monic_X_sq_sub_X_sub_one.irreducible_iff_irreducible_map_fraction_map.mp
    (monic_X_sq_sub_X_sub_one.irreducible_of_irreducible_map π₂ _ hirr2)

/-- The polynomial `X ^ 2 - X - 1 : ℤ[X]` is monogenic. -/
theorem isMonogenic_X_sq_sub_X_sub_one : IsMonogenic (X ^ 2 - X - 1 : ℤ[X]) := by
  refine isMonogenic_of_squarefree_discr monic_X_sq_sub_X_sub_one
    irreducible_map_rat_X_sq_sub_X_sub_one ?_
  rw [show (X ^ 2 - X - 1 : ℤ[X]).discr = 5 by
    rw [discr_of_degree_eq_two degree_X_sq_sub_X_sub_one]; simp [coeff_one, coeff_X]]
  exact Int.squarefree_natAbs.mp Nat.prime_five.squarefree

private lemma squarefree_eval_zero_X_sq_sub_X_sub_one :
    Squarefree ((X ^ 2 - X - 1 : ℤ[X]).eval 0) := by
  rw [show (X ^ 2 - X - 1 : ℤ[X]).eval 0 = -1 by simp]
  exact isUnit_neg_one.squarefree

private lemma X_pow_succ_modByMonic_X_sq_sub_X_sub_one (n : ℕ) :
    X ^ (n + 1) %ₘ (X ^ 2 - X - 1 : ℤ[X]) =
      C (Nat.fib (n + 1) : ℤ) * X + C (Nat.fib n : ℤ) := by
  set f : ℤ[X] := X ^ 2 - X - 1
  have hf := monic_X_sq_sub_X_sub_one; have hf_deg := degree_X_sq_sub_X_sub_one
  have hdeg_lin : ∀ a b : ℤ, (C a * X + C b).degree < f.degree := fun a b ↦
    lt_of_le_of_lt (by compute_degree!) (by rw [hf_deg]; decide)
  induction n with
  | zero =>
    rw [zero_add, pow_one, Nat.fib_one, Nat.fib_zero, Nat.cast_one, Nat.cast_zero, C_1, C_0,
      one_mul, add_zero, (modByMonic_eq_self_iff hf).mpr (by rw [degree_X, hf_deg]; decide)]
  | succ n ih =>
    set r : ℤ[X] := C (Nat.fib (n + 1) : ℤ) * X + C (Nat.fib n : ℤ)
    set r' : ℤ[X] := C (Nat.fib (n + 2) : ℤ) * X + C (Nat.fib (n + 1) : ℤ)
    have hdvd_ih : f ∣ X ^ (n + 1) - r := by
      rw [← modByMonic_eq_zero_iff_dvd hf, sub_modByMonic, ih,
        (modByMonic_eq_self_iff hf).mpr (hdeg_lin _ _), sub_self]
    have hdvd_step : f ∣ X ^ (n + 2) - r' := by
      rw [show X ^ (n + 2) - r' = X * (X ^ (n + 1) - r) + (X * r - r') by ring]
      refine dvd_add (dvd_mul_of_dvd_right hdvd_ih X) ⟨C (Nat.fib (n + 1) : ℤ), ?_⟩
      dsimp [r, r', f]
      rw [show (Nat.fib (n + 2) : ℤ) = Nat.fib n + Nat.fib (n + 1) by
        rw [Nat.fib_add_two, Nat.cast_add], C_add]; ring
    rw [modByMonic_eq_of_dvd_sub hf hdvd_step, (modByMonic_eq_self_iff hf).mpr (hdeg_lin _ _)]

private lemma X_pow_modByMonic_X_sq_sub_X_sub_one {n : ℕ} (hn : 1 ≤ n) :
    X ^ n %ₘ (X ^ 2 - X - 1 : ℤ[X]) = C (Nat.fib n : ℤ) * X + C (Nat.fib (n - 1) : ℤ) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
  simpa using X_pow_succ_modByMonic_X_sq_sub_X_sub_one m

private lemma comp_X_pow_sub_pow_modByMonic {p : ℕ} (hp : p.Prime) :
    ((X ^ 2 - X - 1 : ℤ[X]).comp (X ^ p) - (X ^ 2 - X - 1 : ℤ[X]) ^ p) %ₘ
        (X ^ 2 - X - 1 : ℤ[X]) =
      C ((Nat.fib (2 * p) : ℤ) - Nat.fib p) * X +
        C ((Nat.fib (2 * p - 1) : ℤ) - Nat.fib (p - 1) - 1) := by
  set f : ℤ[X] := X ^ 2 - X - 1; have hf := monic_X_sq_sub_X_sub_one
  have hcomp : f.comp (X ^ p) = X ^ (2 * p) - X ^ p - 1 := by
    simp only [f, sub_comp, pow_comp, X_comp, one_comp, ← pow_mul, mul_comm p 2]
  have hfp : f ^ p %ₘ f = 0 := (modByMonic_eq_zero_iff_dvd hf).mpr (dvd_pow_self f hp.ne_zero)
  have h1mod : (1 : ℤ[X]) %ₘ f = 1 :=
    (modByMonic_eq_self_iff hf).mpr (by rw [degree_one, degree_X_sq_sub_X_sub_one]; decide)
  rw [sub_modByMonic, hfp, sub_zero, hcomp, sub_modByMonic, sub_modByMonic, h1mod,
    X_pow_modByMonic_X_sq_sub_X_sub_one (by have := hp.pos; omega),
    X_pow_modByMonic_X_sq_sub_X_sub_one hp.pos]
  simp only [C_sub, C_1]; ring

private lemma isCoprime_intDiv_fib_iff {p : ℕ} (hp : p.Prime) :
    IsCoprime
        ((intDiv p ((X ^ 2 - X - 1 : ℤ[X]).comp (X ^ p) -
          (X ^ 2 - X - 1 : ℤ[X]) ^ p)).map (Int.castRingHom (ZMod p)))
        ((X ^ 2 - X - 1 : ℤ[X]).map (Int.castRingHom (ZMod p))) ↔
      IsCoprime
        (C (Int.castRingHom (ZMod p) (((Nat.fib (2 * p) : ℤ) - Nat.fib p) / p)) * X +
          C (Int.castRingHom (ZMod p)
            (((Nat.fib (2 * p - 1) : ℤ) - Nat.fib (p - 1) - 1) / p)))
        ((X ^ 2 - X - 1 : ℤ[X]).map (Int.castRingHom (ZMod p))) := by
  have : Fact p.Prime := ⟨hp⟩
  set f : ℤ[X] := X ^ 2 - X - 1; set π := Int.castRingHom (ZMod p)
  set a : ℤ := (Nat.fib (2 * p) : ℤ) - Nat.fib p
  set b : ℤ := (Nat.fib (2 * p - 1) : ℤ) - Nat.fib (p - 1) - 1
  set P : ℤ[X] := f.comp (X ^ p) - f ^ p; have hf := monic_X_sq_sub_X_sub_one
  have hPmap : P.map π = 0 :=
    (Polynomial.map_intCastRingHom_zmod_eq_zero_iff P).mpr (dvd_comp_X_pow_sub_pow hp f)
  have hmod_map : (P %ₘ f).map π = 0 := by
    rw [Polynomial.map_modByMonic _ hf, hPmap, zero_modByMonic]
  have hpmod := (Polynomial.map_intCastRingHom_zmod_eq_zero_iff (P %ₘ f)).mp hmod_map
  have hrem : P %ₘ f = C a * X + C b := comp_X_pow_sub_pow_modByMonic hp
  rw [← C_eq_natCast, C_dvd_iff_dvd_coeff] at hpmod
  have hpa : (p : ℤ) ∣ a := by
    have h := hpmod 1; simp only [hrem, coeff_add, coeff_C_mul_X, coeff_C, one_ne_zero,
      ↓reduceIte, add_zero] at h; exact h
  have hpb : (p : ℤ) ∣ b := by
    have h := hpmod 0; simp only [hrem, coeff_add, coeff_C_mul_X, coeff_C, zero_ne_one,
      ↓reduceIte, zero_add] at h; exact h
  have hpdiv : (p : ℤ[X]) ∣ P /ₘ f := by
    rw [← Polynomial.map_intCastRingHom_zmod_eq_zero_iff]
    have hdm : (f * (P /ₘ f)).map π = 0 := by
      rw [eq_sub_of_add_eq' (modByMonic_add_div P f), Polynomial.map_sub, hPmap, hmod_map,
        sub_zero]
    rw [Polynomial.map_mul] at hdm
    exact (mul_eq_zero.mp hdm).resolve_left (hf.map π).ne_zero
  set q' : ℤ[X] := intDiv p (P /ₘ f)
  have hintDiv_eq : intDiv p P = C (a / p) * X + C (b / p) + f * q' := by
    refine intDiv_eq_of_C_mul_eq hp.ne_zero ?_
    calc C (p : ℤ) * (C (a / p) * X + C (b / p) + f * q')
        = C ((p : ℤ) * (a / p)) * X + C ((p : ℤ) * (b / p)) + f * (C (p : ℤ) * q') := by
          simp only [mul_add, mul_assoc, C_mul]; ring
      _ = C a * X + C b + f * (P /ₘ f) := by
          rw [Int.mul_ediv_cancel' hpa, Int.mul_ediv_cancel' hpb, C_mul_intDiv_of_dvd hpdiv]
      _ = P := by rw [← hrem, modByMonic_add_div P f]
  rw [hintDiv_eq]
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_X]
  exact ⟨fun ⟨x, y, hxy⟩ ↦ ⟨x, y + x * q'.map π, by linear_combination hxy⟩,
    fun ⟨x, y, hxy⟩ ↦ ⟨x, y - x * q'.map π, by linear_combination hxy⟩⟩

private lemma isCoprime_C_mul_X_add_C_X_sq_sub_X_sub_one_iff {K : Type*} [Field K] (u v : K) :
    IsCoprime (C u * X + C v) (X ^ 2 - X - 1 : K[X]) ↔ v ^ 2 + u * v - u ^ 2 ≠ 0 := by
  constructor
  · intro h hz
    by_cases hu : u = 0
    · have hv : v = 0 := sq_eq_zero_iff.mp (by simpa [hu] using hz)
      rw [show (C u * X + C v : K[X]) = 0 by simp [hu, hv]] at h
      have hdeg0 := natDegree_eq_zero_of_isUnit (isCoprime_zero_left.mp h)
      have hdeg2 : (X ^ 2 - X - 1 : K[X]).natDegree = 2 := by compute_degree!
      omega
    · obtain ⟨a, b, hab⟩ := h; set r : K := -(v / u)
      have hev1 : (C u * X + C v).eval r = 0 := by
        simp only [r, eval_add, eval_mul, eval_C, eval_X]; field_simp; ring
      have hev2 : (X ^ 2 - X - 1 : K[X]).eval r = 0 := by
        simp only [r, eval_sub, eval_pow, eval_X, eval_one]; field_simp; linear_combination hz
      have hcontr := congrArg (Polynomial.eval r) hab
      simp only [eval_add, eval_mul, hev1, hev2, mul_zero, add_zero, eval_one] at hcontr
      exact zero_ne_one hcontr
  · intro hne
    set d : K := -(v ^ 2 + u * v - u ^ 2); have hd : d ≠ 0 := neg_ne_zero.mpr hne
    refine ⟨C d⁻¹ * (C u * X - C (u + v)), -C (d⁻¹ * u ^ 2), ?_⟩
    have hid : (C u * X + C v) * (C u * X - C (u + v)) - C (u ^ 2) * (X ^ 2 - X - 1) = C d := by
      dsimp [d]; simp only [map_add, map_sub, map_mul, map_pow, map_neg]; ring
    rw [show C d⁻¹ * (C u * X - C (u + v)) * (C u * X + C v) + -C (d⁻¹ * u ^ 2) *
        (X ^ 2 - X - 1) = C d⁻¹ * ((C u * X + C v) * (C u * X - C (u + v)) -
          C (u ^ 2) * (X ^ 2 - X - 1)) by rw [C_mul]; ring,
      hid, ← C_mul, inv_mul_cancel₀ hd, C_1]

/-! ### 2. Lucas–Fibonacci congruences and the prime-index reduction -/

private lemma two_ne_zero_zmod {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) : (2 : ZMod p) ≠ 0 :=
  fun h2 ↦ by
    have hle := Nat.le_of_dvd (by decide) ((ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h2))
    have := hp.two_le; omega

private lemma two_mul_one_add_root_pow {R : Type*} [CommRing R] {s : R} (hs : s ^ 2 = 5)
    (n : ℕ) :
    (2 : R) * (1 + s) ^ n = (2 : R) ^ n * ((Nat.lucas n : R) + (Nat.fib n : R) * s) := by
  suffices h :
      ((2 : R) * (1 + s) ^ n = (2 : R) ^ n * ((Nat.lucas n : R) + (Nat.fib n : R) * s)) ∧
        ((2 : R) * (1 + s) ^ (n + 1) =
          (2 : R) ^ (n + 1) * ((Nat.lucas (n + 1) : R) + (Nat.fib (n + 1) : R) * s)) from h.1
  induction n with
  | zero => refine ⟨?_, ?_⟩ <;> simp [Nat.lucas_zero, Nat.lucas_one, Nat.fib_zero, Nat.fib_one]
  | succ n ih =>
    refine ⟨ih.2, ?_⟩
    have hstep : (2 : R) * (1 + s) ^ (n + 2) =
        2 * ((2 : R) * (1 + s) ^ (n + 1)) + 4 * ((2 : R) * (1 + s) ^ n) := by
      have hsq : (1 + s) ^ 2 = 2 * (1 + s) + 4 := by linear_combination hs
      calc (2 : R) * (1 + s) ^ (n + 2) = (2 : R) * (1 + s) ^ n * (1 + s) ^ 2 := by ring
        _ = 2 * ((2 : R) * (1 + s) ^ (n + 1)) + 4 * ((2 : R) * (1 + s) ^ n) := by rw [hsq]; ring
    rw [hstep, ih.2, ih.1, Nat.lucas_add_two, Nat.fib_add_two]; push_cast; ring

private lemma lucas_and_fib_zmod_of_odd_prime {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    (Nat.lucas p : ZMod p) = 1 ∧ (Nat.fib p : ZMod p) = (legendreSym p 5 : ZMod p) := by
  have hp : p.Prime := Fact.out
  let g : (ZMod p)[X] := X ^ 2 - C 5; let R := AdjoinRoot g; let s : R := AdjoinRoot.root g
  have hs2 : s ^ 2 = 5 := by
    have hev : Polynomial.eval₂ (AdjoinRoot.of g) s (X ^ 2 - C 5) = 0 := AdjoinRoot.eval₂_root g
    rw [eval₂_sub, eval₂_pow, eval₂_X, eval₂_C, map_ofNat (AdjoinRoot.of g) 5] at hev
    exact sub_eq_zero.mp hev
  have hp_char : (p : R) = 0 := by
    rw [← map_natCast (AdjoinRoot.of g), ZMod.natCast_self, map_zero]
  have hpow : (1 + s) ^ p = 1 + s ^ p := by
    have hp1 : Finset.range p = Finset.range (p - 1 + 1) := by rw [Nat.sub_add_cancel hp.pos]
    rw [add_comm 1 s, add_pow, Finset.sum_range_succ, Nat.sub_self, pow_zero, mul_one,
      Nat.choose_self, Nat.cast_one, mul_one, hp1, Finset.sum_range_succ', pow_zero,
      Nat.sub_zero, one_pow, one_mul, Nat.choose_zero_right, Nat.cast_one, mul_one,
      Finset.sum_eq_zero fun k hk ↦ ?_, zero_add]
    obtain ⟨m, hm⟩ := Nat.Prime.dvd_choose_self hp (Nat.succ_ne_zero k)
      (by rw [Finset.mem_range] at hk; omega)
    rw [hm, Nat.cast_mul, hp_char, zero_mul, mul_zero]
  have hs_p : s ^ p = AdjoinRoot.of g (legendreSym p 5 : ZMod p) * s := by
    have hp_odd : 2 * (p / 2) + 1 = p := by
      rcases hp.eq_two_or_odd with rfl | hodd
      · exact absurd rfl hp2
      · omega
    calc s ^ p = s ^ (2 * (p / 2) + 1) := by rw [hp_odd]
      _ = (s ^ 2) ^ (p / 2) * s := by rw [pow_add, pow_mul, pow_one]
      _ = AdjoinRoot.of g ((5 : ZMod p) ^ (p / 2)) * s := by rw [hs2, map_pow, map_ofNat]
      _ = AdjoinRoot.of g (legendreSym p 5 : ZMod p) * s := by
        rw [show (5 : ZMod p) = ((5 : ℤ) : ZMod p) by norm_num, ← legendreSym.eq_pow]
  have hlin := two_mul_one_add_root_pow hs2 p
  rw [hpow, hs_p, show (2 : R) ^ p = 2 by
    rw [← map_ofNat (AdjoinRoot.of g) 2, ← map_pow, ZMod.pow_card]] at hlin
  set a : ZMod p := 2 * ((Nat.lucas p : ZMod p) - 1)
  set b : ZMod p := 2 * ((Nat.fib p : ZMod p) - (legendreSym p 5 : ZMod p))
  have hzeroR : AdjoinRoot.mk g (C a + C b * X) = 0 := by
    rw [show AdjoinRoot.mk g (C a + C b * X) = AdjoinRoot.of g a + AdjoinRoot.of g b * s from by
      rw [(AdjoinRoot.mk g).map_add, (AdjoinRoot.mk g).map_mul, AdjoinRoot.mk_C, AdjoinRoot.mk_X]
      rfl]
    dsimp [a, b]; simp only [map_mul, map_sub, map_natCast, map_ofNat, map_one]
    linear_combination -hlin
  have hpoly0 : C a + C b * X = 0 := by
    refine eq_zero_of_dvd_of_natDegree_lt (AdjoinRoot.mk_eq_zero.mp hzeroR) ?_
    have : g.natDegree = 2 := by dsimp [g]; compute_degree!
    have : (C a + C b * X).natDegree ≤ 1 := by compute_degree!
    omega
  have ha0 : a = 0 := by simpa [coeff_X, coeff_C] using congrArg (·.coeff 0) hpoly0
  have hb0 : b = 0 := by simpa [coeff_X, coeff_C] using congrArg (·.coeff 1) hpoly0
  have h2ne := two_ne_zero_zmod hp hp2
  exact ⟨sub_eq_zero.mp ((mul_eq_zero.mp ha0).resolve_left h2ne),
    sub_eq_zero.mp ((mul_eq_zero.mp hb0).resolve_left h2ne)⟩

private lemma cassini_odd_prime {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    (Nat.fib (p + 1) : ℤ) * Nat.fib (p - 1) - (Nat.fib p : ℤ) ^ 2 = -1 := by
  have hodd : Odd p := Nat.odd_iff.mpr (hp.eq_two_or_odd.resolve_left hp2)
  rw [Nat.fib_add_one_mul_fib_sub_one_sub_sq hp.pos, hodd.neg_one_pow]

private lemma not_dvd_intIndex_comp_X_pow_prime_iff_lucas {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hirr : Irreducible (((X ^ 2 - X - 1 : ℤ[X]).comp (X ^ p)).map (algebraMap ℤ ℚ))) :
    ¬ p ∣ intIndex
        (monic_comp_X_pow monic_X_sq_sub_X_sub_one hp.pos) hirr ↔
      ¬ p ^ 2 ∣ Nat.lucas p - 1 := by
  have : Fact p.Prime := ⟨hp⟩
  rw [not_dvd_intIndex_comp_X_pow_prime_iff_isCoprime hp monic_X_sq_sub_X_sub_one hirr,
    isCoprime_intDiv_fib_iff hp,
    show (X ^ 2 - X - 1 : ℤ[X]).map (Int.castRingHom (ZMod p)) = X ^ 2 - X - 1 by simp,
    isCoprime_C_mul_X_add_C_X_sq_sub_X_sub_one_iff]
  have hp_dvd : (p : ℤ) ∣ (Nat.lucas p : ℤ) - 1 := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; simp [(lucas_and_fib_zmod_of_odd_prime hp2).1]
  set w : ℤ := ((Nat.lucas p : ℤ) - 1) / p
  have hw_eq : (p : ℤ) * w = (Nat.lucas p : ℤ) - 1 := Int.mul_ediv_cancel' hp_dvd
  have ha_div : ((Nat.fib (2 * p) : ℤ) - Nat.fib p) / p = (Nat.fib p : ℤ) * w := by
    rw [Nat.fib_two_mul_eq_fib_mul_lucas, Nat.cast_mul,
      show (Nat.fib p : ℤ) * Nat.lucas p - Nat.fib p = (p : ℤ) * ((Nat.fib p : ℤ) * w) by
        linear_combination -(Nat.fib p : ℤ) * hw_eq]
    exact Int.mul_ediv_cancel_left _ (Int.natCast_ne_zero.mpr hp.ne_zero)
  have hb_div : ((Nat.fib (2 * p - 1) : ℤ) - Nat.fib (p - 1) - 1) / p =
      (Nat.fib (p - 1) : ℤ) * w := by
    have hp_succ : p - 1 + 1 = p := Nat.sub_add_cancel hp.pos
    have hfib_2p1 : Nat.fib (2 * p - 1) = Nat.fib p ^ 2 + Nat.fib (p - 1) ^ 2 := by
      rw [show 2 * p - 1 = 2 * (p - 1) + 1 by omega, Nat.fib_two_mul_add_one, hp_succ]
    have hlucas : Nat.lucas p = Nat.fib (p - 1) + Nat.fib (p + 1) := by
      have h := Nat.lucas_succ_eq_fib_add_fib_add_two (p - 1)
      rwa [hp_succ, show p - 1 + 2 = p + 1 by omega] at h
    have hbeq : (Nat.fib (2 * p - 1) : ℤ) - Nat.fib (p - 1) - 1 =
        (p : ℤ) * ((Nat.fib (p - 1) : ℤ) * w) := by
      have hw' := hw_eq; rw [hlucas, Nat.cast_add] at hw'
      rw [hfib_2p1]; push_cast
      linear_combination -(cassini_odd_prime hp hp2) - (Nat.fib (p - 1) : ℤ) * hw'
    rw [hbeq]; exact Int.mul_ediv_cancel_left _ (Int.natCast_ne_zero.mpr hp.ne_zero)
  set π := Int.castRingHom (ZMod p)
  have hpoly : π (((Nat.fib (2 * p - 1) : ℤ) - Nat.fib (p - 1) - 1) / p) ^ 2 +
      π (((Nat.fib (2 * p) : ℤ) - Nat.fib p) / p) *
        π (((Nat.fib (2 * p - 1) : ℤ) - Nat.fib (p - 1) - 1) / p) -
      π (((Nat.fib (2 * p) : ℤ) - Nat.fib p) / p) ^ 2 = -(π w) ^ 2 := by
    rw [ha_div, hb_div]
    have hfib_succ : (Nat.fib (p + 1) : ℤ) = Nat.fib (p - 1) + Nat.fib p := by
      rw [Nat.fib_add_one hp.ne_zero]; push_cast; ring
    have hc := congrArg π (by linear_combination cassini_odd_prime hp hp2 -
      (Nat.fib (p - 1) : ℤ) * hfib_succ :
      (Nat.fib (p - 1) : ℤ) ^ 2 + (Nat.fib p : ℤ) * Nat.fib (p - 1) - (Nat.fib p : ℤ) ^ 2 = -1)
    simp only [map_sub, map_add, map_mul, map_pow, map_neg, map_one, map_natCast] at hc ⊢
    linear_combination (π w) ^ 2 * hc
  rw [hpoly, neg_ne_zero, ne_eq, sq_eq_zero_iff, ← ne_eq]
  have hw_mod : π w ≠ 0 ↔ ¬ (p : ℤ) ^ 2 ∣ (Nat.lucas p : ℤ) - 1 := by
    rw [ne_eq, show π w = (w : ZMod p) from rfl, ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact not_congr ⟨fun ⟨t, ht⟩ ↦ ⟨t, by rw [← hw_eq, ht]; ring⟩, fun ⟨t, ht⟩ ↦ ⟨t,
      mul_left_cancel₀ (Int.natCast_ne_zero.mpr hp.ne_zero) (by rw [hw_eq, ht]; ring)⟩⟩
  rw [hw_mod, show (p : ℤ) ^ 2 ∣ (Nat.lucas p : ℤ) - 1 ↔ p ^ 2 ∣ Nat.lucas p - 1 by
    have := Nat.one_le_lucas p
    rw [show (Nat.lucas p : ℤ) - 1 = ((Nat.lucas p - 1 : ℕ) : ℤ) by omega,
      ← Nat.cast_pow, Int.natCast_dvd_natCast]]

/-! ### 3. Fast modular Fibonacci doubling and bounded verification for `p < 10000` -/

private def fibModLoop (m : ℕ) : ℕ → ℕ → ℕ × ℕ
  | 0, _ => (0, 1 % m)
  | fuel + 1, n =>
    if n == 0 then (0, 1 % m)
    else
      let p := fibModLoop m fuel (n / 2)
      let a := p.1; let b := p.2
      if n % 2 == 0 then ((a * (2 * b + m - a)) % m, (b * b + a * a) % m)
      else ((b * b + a * a) % m, (b * (2 * a + b)) % m)

private def fibMod (m n : ℕ) : ℕ × ℕ :=
  fibModLoop m n n

private lemma fibModLoop_eq {m : ℕ} (hm : 0 < m) (fuel n : ℕ) (hn : n ≤ fuel) :
    fibModLoop m fuel n = (Nat.fib n % m, Nat.fib (n + 1) % m) := by
  have : NeZero m := ⟨hm.ne'⟩
  have hmod_eq : ∀ u v : ℕ, (u : ZMod m) = (v : ZMod m) → u % m = v % m := fun u v h ↦ by
    rw [← ZMod.val_natCast, h, ZMod.val_natCast]
  induction fuel generalizing n with
  | zero => simp [Nat.le_zero.mp hn, fibModLoop]
  | succ fuel ih =>
    by_cases hn0 : n = 0
    · simp [hn0, fibModLoop]
    · have ih' := ih (n / 2) (by omega)
      simp only [fibModLoop, beq_iff_eq, hn0, ↓reduceIte, ih']
      set x := Nat.fib (n / 2); set y := Nat.fib (n / 2 + 1)
      have hxy : x ≤ 2 * y := by have := Nat.fib_le_fib_succ (n := n / 2); omega
      have hsub_le : x % m ≤ 2 * (y % m) + m := by have := Nat.mod_lt x hm; omega
      have hsq : (((y % m) * (y % m) + (x % m) * (x % m) : ℕ) : ZMod m) =
          (Nat.fib (2 * (n / 2) + 1) : ZMod m) := by
        rw [Nat.fib_two_mul_add_one]; push_cast; rw [ZMod.natCast_mod, ZMod.natCast_mod]; ring
      by_cases heven : n % 2 = 0
      · have hn_eq : n = 2 * (n / 2) := by omega
        simp only [heven, ↓reduceIte]
        refine Prod.ext (hmod_eq _ _ ?_) (hmod_eq _ _ (by rw [← hn_eq] at hsq; exact hsq))
        rw [Nat.cast_mul, Nat.cast_sub hsub_le, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat,
          ZMod.natCast_mod, ZMod.natCast_mod, ZMod.natCast_self, add_zero]
        conv_rhs => rw [hn_eq, Nat.fib_two_mul, Nat.cast_mul, Nat.cast_sub hxy,
          Nat.cast_mul, Nat.cast_ofNat]
      · have hmod1 : n % 2 = 1 := by omega
        have hn_eq : n = 2 * (n / 2) + 1 := by omega
        simp only [hmod1]
        refine Prod.ext (hmod_eq _ _ (by rw [← hn_eq] at hsq; exact hsq)) (hmod_eq _ _ ?_)
        push_cast; rw [ZMod.natCast_mod, ZMod.natCast_mod]
        conv_rhs => rw [hn_eq, show 2 * (n / 2) + 1 + 1 = 2 * (n / 2) + 2 by omega,
          Nat.fib_two_mul_add_two]
        push_cast; ring

private lemma fibMod_eq {m : ℕ} (hm : 0 < m) (n : ℕ) :
    fibMod m n = (Nat.fib n % m, Nat.fib (n + 1) % m) :=
  fibModLoop_eq hm n n le_rfl

private def isFibonacciNonWss (p : ℕ) : Bool :=
  let m := p * p; let ab := fibMod m (p - 1); (2 * ab.1 + ab.2) % m != 1

private lemma isFibonacciNonWss_iff {p : ℕ} (hp1 : 1 < p) :
    isFibonacciNonWss p = true ↔ ¬ p ^ 2 ∣ Nat.lucas p - 1 := by
  have hp : 0 < p := by omega
  have hp_succ : p - 1 + 1 = p := Nat.sub_add_cancel hp
  have hlucas : Nat.lucas p = 2 * Nat.fib (p - 1) + Nat.fib p := by
    have h := Nat.lucas_succ_eq_fib_add_fib_add_two (p - 1)
    rw [hp_succ, show p - 1 + 2 = p + 1 by omega, show p + 1 = (p - 1) + 2 by omega,
      Nat.fib_add_two, hp_succ] at h; omega
  simp only [isFibonacciNonWss, fibMod_eq (Nat.mul_pos hp hp), bne_iff_ne, hp_succ]
  rw [show (2 * (Nat.fib (p - 1) % (p * p)) + Nat.fib p % (p * p)) % (p * p) =
      Nat.lucas p % (p ^ 2) by
    rw [pow_two, hlucas, Nat.add_mod_mod, Nat.add_mod (2 * _), Nat.mul_mod, Nat.mod_mod,
      ← Nat.mul_mod, ← Nat.add_mod]]
  have h1le : 1 ≤ Nat.lucas p := Nat.one_le_lucas p
  have hpp1 : 1 < p ^ 2 := one_lt_pow₀ hp1 two_ne_zero
  refine not_congr ⟨fun h ↦ ⟨Nat.lucas p / p ^ 2, by
      have hdm := Nat.div_add_mod (Nat.lucas p) (p ^ 2); rw [h] at hdm; omega⟩,
    fun ⟨k, hk⟩ ↦ by rw [show Nat.lucas p = p ^ 2 * k + 1 by omega, Nat.mul_add_mod,
      Nat.mod_eq_of_lt hpp1]⟩

private def isFibOk (p : ℕ) : Bool :=
  if p ≤ 19 then p < 3 || isFibonacciNonWss p
  else p % 2 == 0 || p % 3 == 0 || p % 5 == 0 || p % 7 == 0 ||
    p % 11 == 0 || p % 13 == 0 || p % 17 == 0 || p % 19 == 0 || isFibonacciNonWss p

private lemma isFibonacciNonWss_of_isFibOk {p : ℕ} (hp : p.Prime) (hp2 : 2 < p)
    (hok : isFibOk p = true) : isFibonacciNonWss p = true := by
  dsimp [isFibOk] at hok; split_ifs at hok with h19
  · simp only [Bool.or_eq_true, decide_eq_true_eq] at hok; exact hok.resolve_left (by omega)
  · simp only [Bool.or_eq_true, beq_iff_eq] at hok
    have hdvd : ∀ q : ℕ, 2 ≤ q → q ≤ 19 → p % q ≠ 0 := fun q hq2 hq19 hm ↦ by
      have := ((Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero hm)).resolve_left (by omega); omega
    rcases hok with (((((((h | h) | h) | h) | h) | h) | h) | h) | hwss
    all_goals first | exact hwss | exact absurd h (hdvd _ (by decide) (by decide))

private def checkFastTree : ℕ → ℕ → ℕ → Bool
  | _, _, 0 => true
  | _, lo, 1 => isFibOk lo
  | 0, _, _ + 2 => false
  | fuel + 1, lo, len + 2 =>
    let half := (len + 2) / 2
    checkFastTree fuel lo half && checkFastTree fuel (lo + half) (len + 2 - half)

private lemma checkFastTree_eq_true (fuel lo len : ℕ) (h : checkFastTree fuel lo len = true) :
    ∀ p : ℕ, lo ≤ p → p < lo + len → isFibOk p = true := by
  induction fuel generalizing lo len with
  | zero =>
    rcases len with _ | _ | len
    · intro p h1 h2; omega
    · intro p h1 h2; obtain rfl : p = lo := by omega
      rw [Nat.zero_add] at h; exact h
    · simp [checkFastTree] at h
  | succ fuel ih =>
    rcases len with _ | _ | len
    · intro p h1 h2; omega
    · intro p h1 h2; obtain rfl : p = lo := by omega
      rw [Nat.zero_add] at h; exact h
    · simp only [checkFastTree, Bool.and_eq_true] at h
      intro p hlo hhi
      by_cases hleft : p < lo + (len + 2) / 2
      · exact ih lo ((len + 2) / 2) h.1 p hlo hleft
      · exact ih (lo + (len + 2) / 2) (len + 2 - (len + 2) / 2) h.2 p (by omega) (by omega)

private lemma not_sq_dvd_lucas_sub_one_of_lt_10000 {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hplt : p < 10000) : ¬ p ^ 2 ∣ Nat.lucas p - 1 := by
  have hk_lt : p / 200 < 50 := by omega
  have hchunk : checkFastTree 8 (200 * (p / 200)) 200 = true := by
    set k := p / 200; interval_cases k <;> decide
  have hok := checkFastTree_eq_true 8 (200 * (p / 200)) 200 hchunk p (by omega) (by omega)
  exact (isFibonacciNonWss_iff hp.one_lt).mp
    (isFibonacciNonWss_of_isFibOk hp (by have := hp.two_le; omega) hok)

private lemma not_dvd_intIndex_X_sq_sub_X_sub_one_comp_X_pow_two
    (hirr : Irreducible (((X ^ 2 - X - 1 : ℤ[X]).comp (X ^ 2)).map (algebraMap ℤ ℚ))) :
    ¬ 2 ∣ intIndex
      (monic_comp_X_pow monic_X_sq_sub_X_sub_one zero_lt_two) hirr := by
  rw [not_dvd_intIndex_comp_X_pow_prime_iff_isCoprime Nat.prime_two monic_X_sq_sub_X_sub_one hirr,
    isCoprime_intDiv_fib_iff Nat.prime_two]
  have hmap : (X ^ 2 - X - 1 : ℤ[X]).map (Int.castRingHom (ZMod 2)) = X ^ 2 - X - 1 := by simp
  rw [hmap, isCoprime_C_mul_X_add_C_X_sq_sub_X_sub_one_iff]
  have hfib : Nat.fib 4 = 3 ∧ Nat.fib 3 = 2 ∧ Nat.fib 2 = 1 ∧ Nat.fib 1 = 1 := by decide
  rw [hfib.1, hfib.2.1, hfib.2.2.1, hfib.2.2.2]; decide

/-- **Proposition 4.5:** Let `f(x) = x ^ 2 - x - 1` and `k > 0` be an integer such that every
prime divisor of `k` is less than `10000`. If `f(x ^ k)` is irreducible over `ℚ`, then
`f(x ^ k)` is monogenic. -/
theorem isMonogenic_X_sq_sub_X_sub_one_comp_X_pow {k : ℕ} (hk : 0 < k)
    (hprimes : ∀ p : ℕ, p.Prime → p ∣ k → p < 10000)
    (hirr : Irreducible (((X ^ 2 - X - 1 : ℤ[X]).comp (X ^ k)).map (algebraMap ℤ ℚ))) :
    IsMonogenic ((X ^ 2 - X - 1 : ℤ[X]).comp (X ^ k)) := by
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt hk) with rfl | hk2
  · simpa using isMonogenic_X_sq_sub_X_sub_one
  · rw [isMonogenic_comp_X_pow_iff monic_X_sq_sub_X_sub_one hk2 hirr]
    refine ⟨isMonogenic_X_sq_sub_X_sub_one, fun p hp hpk ↦ ?_,
      squarefree_eval_zero_X_sq_sub_X_sub_one⟩
    have hirr_p := irreducible_map_rat_comp_X_pow_of_dvd hpk hirr
    by_cases hp2 : p = 2
    · subst hp2; exact not_dvd_intIndex_X_sq_sub_X_sub_one_comp_X_pow_two hirr_p
    · exact (not_dvd_intIndex_comp_X_pow_prime_iff_lucas hp hp2 hirr_p).mpr
        (not_sq_dvd_lucas_sub_one_of_lt_10000 hp hp2 (hprimes p hp hpk))

/-- Non-vacuity witness: `(X ^ 2 - X - 1).comp (X ^ 2) = X ^ 4 - X ^ 2 - 1` is irreducible over
`ℚ`. -/
theorem irreducible_map_rat_X_sq_sub_X_sub_one_comp_X_sq :
    Irreducible (((X ^ 2 - X - 1 : ℤ[X]).comp (X ^ 2)).map (algebraMap ℤ ℚ)) := by
  set g : ℤ[X] := (X ^ 2 - X - 1 : ℤ[X]).comp (X ^ 2)
  have hg_mon : g.Monic := monic_comp_X_pow monic_X_sq_sub_X_sub_one zero_lt_two
  have hg_eq : g = X ^ 4 - X ^ 2 - 1 := by
    simp only [g, sub_comp, pow_comp, X_comp, one_comp]; ring
  let π₃ := Int.castRingHom (ZMod 3)
  have hg3_irr : Irreducible (g.map π₃) := by
    have hg3_eq : g.map π₃ = (X ^ 4 - X ^ 2 - 1 : (ZMod 3)[X]) := by rw [hg_eq]; simp
    have hg3_mon : (g.map π₃).Monic := hg_mon.map π₃
    have hg3_deg : (g.map π₃).natDegree = 4 := by rw [hg3_eq]; compute_degree!
    have heval3 : ∀ r : ZMod 3, (g.map π₃).eval r = -1 := by
      rw [hg3_eq]; intro r; simp only [eval_sub, eval_pow, eval_X, eval_one]; revert r; decide
    refine ⟨fun hu ↦ by have := natDegree_eq_zero_of_isUnit hu; omega, fun {u v} huv ↦ ?_⟩
    by_contra hnu; push Not at hnu
    have hu0 : u ≠ 0 := fun h0 ↦ hg3_mon.ne_zero (by simp [huv, h0])
    have hv0 : v ≠ 0 := fun h0 ↦ hg3_mon.ne_zero (by simp [huv, h0])
    have hpos_deg : ∀ w : (ZMod 3)[X], w ≠ 0 → ¬ IsUnit w → 0 < w.natDegree := fun w hw hwu ↦ by
      by_contra! h0; have heqc := eq_C_of_natDegree_eq_zero (Nat.le_zero.mp h0)
      exact hwu (heqc ▸ isUnit_C.mpr (Ne.isUnit fun hz ↦ hw (by rw [heqc, hz, C_0])))
    have hudeg := hpos_deg u hu0 hnu.1; have hvdeg := hpos_deg v hv0 hnu.2
    have hsum : u.natDegree + v.natDegree = 4 := by rw [← natDegree_mul hu0 hv0, ← huv, hg3_deg]
    have hroot1 : ∀ p : (ZMod 3)[X], p.natDegree = 1 → p ∣ g.map π₃ → False := by
      intro p hp1 ⟨q, hq⟩
      have hc1 : p.coeff 1 ≠ 0 := fun hz ↦ leadingCoeff_ne_zero.mpr
        (fun (h0 : p = 0) ↦ by rw [h0, natDegree_zero] at hp1; exact one_ne_zero hp1.symm)
        (by rw [leadingCoeff, hp1, hz])
      let r : ZMod 3 := -(p.coeff 0 / p.coeff 1)
      have hrp : p.eval r = 0 := by
        conv_lhs => rw [eq_X_add_C_of_natDegree_le_one hp1.le]
        simp only [r, eval_add, eval_mul, eval_C, eval_X]; field_simp; ring
      exact (by decide : (-1 : ZMod 3) ≠ 0) (by rw [← heval3 r, hq, eval_mul, hrp, zero_mul])
    rcases (by omega : u.natDegree = 1 ∨ v.natDegree = 1 ∨
        (u.natDegree = 2 ∧ v.natDegree = 2)) with hu1 | hv1 | ⟨hu2, hv2⟩
    · exact hroot1 u hu1 ⟨v, huv⟩
    · exact hroot1 v hv1 ⟨u, by rw [huv, mul_comm]⟩
    · have huv0 : u + v = 0 := by
        by_contra hne
        have hsub : (Finset.univ : Finset (ZMod 3)).val ⊆ (u + v).roots := fun x _ ↦ by
          rw [mem_roots hne, IsRoot.def, eval_add]
          have hmul : u.eval x * v.eval x = -1 := by rw [← eval_mul, ← huv, heval3]
          exact (by decide : ∀ a b : ZMod 3, a * b = -1 → a + b = 0) _ _ hmul
        have hle := card_le_degree_of_subset_roots hsub
        have := le_trans (natDegree_add_le u v) (by rw [hu2, hv2])
        have : (Finset.univ : Finset (ZMod 3)).card = 3 := by decide
        omega
      have hlc : (1 : ZMod 3) = -(u.leadingCoeff ^ 2) := by
        calc (1 : ZMod 3) = (g.map π₃).leadingCoeff := hg3_mon.leadingCoeff.symm
          _ = (u * (-u)).leadingCoeff := by rw [huv, eq_neg_of_add_eq_zero_right huv0]
          _ = -(u.leadingCoeff ^ 2) := by rw [mul_neg, leadingCoeff_neg, leadingCoeff_mul, sq]
      exact (by decide : ∀ c : ZMod 3, (1 : ZMod 3) = -(c ^ 2) → False) u.leadingCoeff hlc
  exact hg_mon.irreducible_iff_irreducible_map_fraction_map.mp
    (hg_mon.irreducible_of_irreducible_map π₃ g hg3_irr)

/-- Non-vacuity witness: `(X ^ 2 - X - 1).comp (X ^ 2) = X ^ 4 - X ^ 2 - 1` is monogenic. -/
theorem isMonogenic_X_sq_sub_X_sub_one_comp_X_sq :
    IsMonogenic ((X ^ 2 - X - 1 : ℤ[X]).comp (X ^ 2)) := by
  refine isMonogenic_X_sq_sub_X_sub_one_comp_X_pow zero_lt_two ?_
    irreducible_map_rat_X_sq_sub_X_sub_one_comp_X_sq
  intro p hp hpdvd; have hle := Nat.le_of_dvd (by decide) hpdvd; omega

/-! ### 4. Algebraic Wall–Sun–Sun prime characterization -/

/-- **Wall–Sun–Sun characterization (L. Jones):** For an odd prime `p ≠ 5` such that
`(X ^ 2 - X - 1).comp (X ^ p)` is irreducible over `ℚ`, `p` divides the index of
`(X ^ 2 - X - 1).comp (X ^ p)` if and only if `p` is a Wall–Sun–Sun prime, i.e.
`p ^ 2 ∣ Nat.fib (p - 1)` when `legendreSym p 5 = 1` and `p ^ 2 ∣ Nat.fib (p + 1)` otherwise. -/
theorem dvd_intIndex_X_sq_sub_X_sub_one_comp_X_pow_iff_wallSunSun {p : ℕ} [Fact p.Prime]
    (hp2 : p ≠ 2) (hp5 : p ≠ 5)
    (hirr : Irreducible (((X ^ 2 - X - 1 : ℤ[X]).comp (X ^ p)).map (algebraMap ℤ ℚ))) :
    p ∣ intIndex
        (monic_comp_X_pow monic_X_sq_sub_X_sub_one (Fact.out : p.Prime).pos) hirr ↔
      if legendreSym p 5 = 1 then p ^ 2 ∣ Nat.fib (p - 1) else p ^ 2 ∣ Nat.fib (p + 1) := by
  have hp : p.Prime := Fact.out
  have hnot := (not_dvd_intIndex_comp_X_pow_prime_iff_lucas hp hp2 hirr).not
  push Not at hnot; rw [hnot]
  obtain ⟨hluc_eq, hfib_eq⟩ := lucas_and_fib_zmod_of_odd_prime hp2
  have h2ne : (2 : ZMod p) ≠ 0 := two_ne_zero_zmod hp hp2
  have hcop_luc : Nat.Coprime (p ^ 2) (Nat.lucas p + 1) :=
    Nat.Coprime.pow_left 2 (hp.coprime_iff_not_dvd.mpr fun hd ↦ h2ne (by
      have h0 := (ZMod.natCast_eq_zero_iff _ p).mpr hd
      rwa [Nat.cast_add, Nat.cast_one, hluc_eq, one_add_one_eq_two] at h0))
  have hcop_five : Nat.Coprime (p ^ 2) 5 :=
    Nat.Coprime.pow_left 2 (hp.coprime_iff_not_dvd.mpr fun hd ↦
      hp5 (((Nat.dvd_prime Nat.prime_five).mp hd).resolve_left hp.ne_one))
  have hident_N : (Nat.lucas p - 1) * (Nat.lucas p + 1) =
      5 * (Nat.fib (p + 1) * Nat.fib (p - 1)) := by
    zify [Nat.one_le_lucas p]
    have hodd : Odd p := Nat.odd_iff.mpr (hp.eq_two_or_odd.resolve_left hp2)
    have hsq := Nat.lucas_sq_sub_five_mul_fib_sq p; rw [hodd.neg_one_pow] at hsq
    linear_combination hsq - 5 * cassini_odd_prime hp hp2
  rw [← hcop_luc.dvd_mul_right, hident_N, hcop_five.dvd_mul_left]
  have hp_succ : p - 1 + 1 = p := Nat.sub_add_cancel hp.pos
  have hfib_sum : Nat.fib (p + 1) = Nat.fib (p - 1) + Nat.fib p := by
    have h := Nat.fib_add_two (n := p - 1); rwa [show p - 1 + 2 = p + 1 by omega, hp_succ] at h
  have hcop_fib : Nat.Coprime (Nat.fib (p + 1)) (Nat.fib (p - 1)) := by
    rw [hfib_sum, show Nat.fib p = Nat.fib (p - 1 + 1) by rw [hp_succ], add_comm (Nat.fib _)]
    exact Nat.coprime_add_self_left.mpr (Nat.fib_coprime_fib_succ (p - 1)).symm
  have hlucas_sum : Nat.lucas p = Nat.fib (p - 1) + Nat.fib (p + 1) := by
    have h := Nat.lucas_succ_eq_fib_add_fib_add_two (p - 1)
    rwa [hp_succ, show p - 1 + 2 = p + 1 by omega] at h
  have h5ne : ((5 : ℤ) : ZMod p) ≠ 0 := fun h5 ↦
    hp5 (((Nat.dvd_prime Nat.prime_five).mp (Int.natCast_dvd_natCast.mp
      ((ZMod.intCast_zmod_eq_zero_iff_dvd 5 p).mp h5))).resolve_left hp.ne_one)
  split_ifs with hleg
  · have hfib1 : (Nat.fib p : ZMod p) = 1 := by rw [hfib_eq, hleg, Int.cast_one]
    have hdvd_pred : p ∣ Nat.fib (p - 1) := by
      have h2cast := congrArg (Nat.cast (R := ZMod p))
        (by omega : 2 * Nat.fib (p - 1) + Nat.fib p = Nat.lucas p)
      rw [Nat.cast_add, hfib1, hluc_eq] at h2cast
      exact (ZMod.natCast_eq_zero_iff _ _).mp
        ((mul_eq_zero.mp (by simpa [Nat.cast_mul] using h2cast)).resolve_left h2ne)
    exact (Nat.Coprime.pow_left 2 (hp.coprime_iff_not_dvd.mpr fun hd ↦ hp.not_dvd_one
      (hcop_fib ▸ Nat.dvd_gcd hd hdvd_pred))).dvd_mul_left
  · have hfib_neg1 : (Nat.fib p : ZMod p) = -1 := by
      rw [hfib_eq, (legendreSym.eq_one_or_neg_one (p := p) (a := 5) h5ne).resolve_left hleg,
        Int.cast_neg, Int.cast_one]
    have hdvd_succ : p ∣ Nat.fib (p + 1) := by
      have h2cast := congrArg (Nat.cast (R := ZMod p))
        (by omega : 2 * Nat.fib (p + 1) = Nat.lucas p + Nat.fib p)
      rw [Nat.cast_add, hluc_eq, hfib_neg1, add_neg_cancel, Nat.cast_mul,
        Nat.cast_ofNat] at h2cast
      exact (ZMod.natCast_eq_zero_iff _ _).mp ((mul_eq_zero.mp h2cast).resolve_left h2ne)
    exact (Nat.Coprime.pow_left 2 (hp.coprime_iff_not_dvd.mpr fun hd ↦ hp.not_dvd_one
      (hcop_fib ▸ Nat.dvd_gcd hdvd_succ hd))).dvd_mul_right

end Papers.arxiv_2404_17351

end
