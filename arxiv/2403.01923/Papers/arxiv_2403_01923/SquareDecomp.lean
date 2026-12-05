module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: C. G. Karthick Babu, Ranjan Bera, B. Sury,
   "Linear Congruences and a Conjecture of Bibak", arXiv:2403.01923,
   https://arxiv.org/abs/2403.01923. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.NumberTheory.LegendreSymbol.Basic
public import Papers.arxiv_2403_01923.GaussRamanujan

import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Data.ZMod.QuotientRing
import TauCeti.Data.ZMod.Count

/-!
# Hensel Lifting, Stangl's Square Recursion, and Legendre Gauss Sums

This module develops Hensel lifting for integer polynomials, Stangl's multiplicative square and
quadratic-residue counting functions modulo prime powers, the exponential decomposition of the
square indicator modulo odd prime powers, multiplicativity of restricted square-solution counts,
and shifted Gauss sums of Legendre characters modulo prime powers under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2403.01923».hensel_lift_unique`,
  `Papers.«arxiv-2403.01923».isSquare_zmod_prime_pow_of_coprime`,
  `Papers.«arxiv-2403.01923».isSquare_zmod_prime_pow_unit_iff`: Hensel's lemma and unit square
  characterization modulo odd prime powers.
* `Papers.«arxiv-2403.01923».zmodSquareCount`,
  `Papers.«arxiv-2403.01923».zmodQuadResidueCount`,
  `Papers.«arxiv-2403.01923».zmodSquareCount_prime_pow_add_two`,
  `Papers.«arxiv-2403.01923».zmodSquareCount_prime`,
  `Papers.«arxiv-2403.01923».zmodSquareCount_prime_sq`: Stangl's counting functions, CRT
  multiplicativity, and prime-power recursion.
* `Papers.«arxiv-2403.01923».sum_squareChar_expChar_prime_pow`: exponential decomposition of the
  square characteristic function modulo odd prime powers.
* `Papers.«arxiv-2403.01923».squareSolutionCount_mul_of_coprime`: multiplicativity of square
  solution counts under coprime moduli.
* `Papers.«arxiv-2403.01923».legendreDirichletChar`,
  `Papers.«arxiv-2403.01923».legendreInducedChar`,
  `Papers.«arxiv-2403.01923».gaussSum_mulShift_legendreInducedChar`,
  `Papers.«arxiv-2403.01923».sum_Icc_legendreInducedChar_expChar`: Legendre Dirichlet
  characters modulo prime powers and their shifted Gauss sum evaluation.
-/

public section

namespace Papers.arxiv_2403_01923

open Finset
open scoped ArithmeticFunction.Moebius

/-! ### Section 4.1: Hensel's Lemma and Unit Squares Modulo Odd Prime Powers -/

/-- **Hensel's lemma**: if $p$ is prime, $m \ge 1$, $f \in \mathbb{Z}[x]$ satisfies
$p^m \mid f(a)$ and $p \nmid f'(a)$, then there exists a unique $t \in \{0, \dots, p-1\}$ such
that $p^{m+1} \mid f(a + t p^m)$. -/
theorem hensel_lift_unique {p m : ℕ} (hp : p.Prime) (hm : 1 ≤ m) (f : Polynomial ℤ) (a : ℤ)
    (hfa : (p ^ m : ℤ) ∣ f.eval a) (hf'a : ¬ (p : ℤ) ∣ f.derivative.eval a) :
    ∃! t : ℕ, t < p ∧ (p ^ (m + 1) : ℤ) ∣ f.eval (a + (t : ℤ) * (p : ℤ) ^ m) := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨q, hq⟩ := hfa
  have hp_ne : (p : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hpm_ne : (p : ℤ) ^ m ≠ 0 := pow_ne_zero m hp_ne
  have hdvd_iff : ∀ t : ℕ,
      (p ^ (m + 1) : ℤ) ∣ f.eval (a + (t : ℤ) * (p : ℤ) ^ m) ↔
        (p : ℤ) ∣ f.derivative.eval a * (t : ℤ) + q := fun t ↦ by
    obtain ⟨c, hc⟩ := Polynomial.exists_mul_sq_add_linear_part_eq_eval_add
      f a ((t : ℤ) * (p : ℤ) ^ m)
    have h2m : m + 1 ≤ 2 * m := by omega
    have hsq_dvd : (p ^ (m + 1) : ℤ) ∣ c * ((t : ℤ) * (p : ℤ) ^ m) ^ 2 := by
      have hp_dvd : (p ^ (m + 1) : ℤ) ∣ (p : ℤ) ^ (2 * m) := by
        simpa only [← Nat.cast_pow] using Int.natCast_dvd_natCast.mpr (Nat.pow_dvd_pow p h2m)
      refine dvd_mul_of_dvd_right ?_ c
      rw [mul_pow, ← pow_mul, mul_comm m 2]
      exact dvd_mul_of_dvd_right hp_dvd _
    have heq : f.eval (a + (t : ℤ) * (p : ℤ) ^ m) =
        c * ((t : ℤ) * (p : ℤ) ^ m) ^ 2 +
          (f.derivative.eval a * (t : ℤ) + q) * (p : ℤ) ^ m := by
      calc f.eval (a + (t : ℤ) * (p : ℤ) ^ m)
          = c * ((t : ℤ) * (p : ℤ) ^ m) ^ 2 +
              f.derivative.eval a * ((t : ℤ) * (p : ℤ) ^ m) + f.eval a := hc.symm
        _ = c * ((t : ℤ) * (p : ℤ) ^ m) ^ 2 +
              (f.derivative.eval a * (t : ℤ) + q) * (p : ℤ) ^ m := by
          rw [hq]; ring
    rw [heq, dvd_add_right hsq_dvd]
    constructor
    · intro h
      have h' : (p : ℤ) * (p : ℤ) ^ m ∣ (f.derivative.eval a * (t : ℤ) + q) * (p : ℤ) ^ m := by
        simpa [pow_succ'] using h
      exact (mul_dvd_mul_iff_right hpm_ne).mp h'
    · intro h
      simpa [pow_succ'] using mul_dvd_mul_right h ((p : ℤ) ^ m)
  have hf'_ne : ((f.derivative.eval a : ℤ) : ZMod p) ≠ 0 :=
    mt (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hf'a
  let t0 : ℕ := (-(q : ZMod p) * ((f.derivative.eval a : ℤ) : ZMod p)⁻¹).val
  refine ⟨t0, ⟨ZMod.val_lt _, (hdvd_iff t0).mpr ?_⟩, ?_⟩
  · rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    rw [Int.cast_add, Int.cast_mul, Int.cast_natCast]
    have ht0_cast : (t0 : ZMod p) =
        -(q : ZMod p) * ((f.derivative.eval a : ℤ) : ZMod p)⁻¹ := by
      simp [t0]
    rw [ht0_cast, mul_left_comm, mul_inv_cancel₀ hf'_ne, mul_one, neg_add_cancel]
  · rintro t ⟨ht_lt, ht_dvd⟩
    have h1 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr ((hdvd_iff t).mp ht_dvd)
    have h2 : ((f.derivative.eval a : ℤ) : ZMod p) * (t : ZMod p) = -(q : ZMod p) := by
      push_cast at h1
      exact eq_neg_of_add_eq_zero_left h1
    have h3 : (t : ZMod p) = -(q : ZMod p) * ((f.derivative.eval a : ℤ) : ZMod p)⁻¹ := by
      calc (t : ZMod p)
          = ((f.derivative.eval a : ℤ) : ZMod p)⁻¹ *
              (((f.derivative.eval a : ℤ) : ZMod p) * (t : ZMod p)) := by
            rw [← mul_assoc, inv_mul_cancel₀ hf'_ne, one_mul]
        _ = -(q : ZMod p) * ((f.derivative.eval a : ℤ) : ZMod p)⁻¹ := by rw [h2, mul_comm]
    have hval := congrArg ZMod.val h3
    simpa [t0, ZMod.val_natCast_of_lt ht_lt] using hval

/-- Iterative Hensel lifting of a simple root modulo $p$ to a root modulo $p^\ell$ for
$\ell \ge 1$. -/
theorem hensel_lift_prime_pow {p ℓ : ℕ} (hp : p.Prime) (hℓ : 1 ≤ ℓ) (f : Polynomial ℤ) (a₀ : ℤ)
    (hfa : (p : ℤ) ∣ f.eval a₀) (hf'a : ¬ (p : ℤ) ∣ f.derivative.eval a₀) :
    ∃ a : ℤ, (p ^ ℓ : ℤ) ∣ f.eval a ∧ (a : ZMod p) = (a₀ : ZMod p) := by
  induction ℓ with
  | zero => omega
  | succ m ih =>
    rcases eq_or_lt_of_le (Nat.succ_le_succ_iff.mp hℓ) with hm0 | hm_pos
    · subst hm0
      exact ⟨a₀, by simpa using hfa, rfl⟩
    · obtain ⟨a, ha_dvd, ha_mod⟩ := ih hm_pos
      have hf'a_cur : ¬ (p : ℤ) ∣ f.derivative.eval a := by
        intro hdvd
        apply hf'a
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd] at hdvd ⊢
        have heq : ((f.derivative.eval a : ℤ) : ZMod p) =
            ((f.derivative.eval a₀ : ℤ) : ZMod p) := by
          simp [Polynomial.eval_eq_sum_range, ha_mod]
        exact heq.symm.trans hdvd
      obtain ⟨t, ⟨_, ht_dvd⟩, _⟩ := hensel_lift_unique hp hm_pos f a ha_dvd hf'a_cur
      refine ⟨a + (t : ℤ) * (p : ℤ) ^ m, ht_dvd, ?_⟩
      push_cast
      have hp_zero : (p : ZMod p) = 0 := by
        have : Fact p.Prime := ⟨hp⟩
        simp
      rw [hp_zero, zero_pow hm_pos.ne', mul_zero, add_zero, ha_mod]

/-- **Odd prime-power unit squares via Legendre symbol**: for an odd prime $p$, $\ell \ge 1$, and
an integer $x$ coprime to $p$, $x$ is a square modulo $p^\ell$ if and only if
$\left(\frac{x}{p}\right) = 1$. -/
theorem isSquare_zmod_prime_pow_of_coprime {p ℓ : ℕ} [Fact p.Prime] (hp_odd : Odd p)
    (hℓ : 1 ≤ ℓ) {x : ℤ} (hcop : Nat.Coprime x.natAbs p) :
    IsSquare (x : ZMod (p ^ ℓ)) ↔ legendreSym p x = 1 := by
  have hp : p.Prime := Fact.out
  have hx_modp : (x : ZMod p) ≠ 0 := by
    intro h0
    have hdvd : p ∣ x.natAbs :=
      Int.natCast_dvd.mp ((ZMod.intCast_zmod_eq_zero_iff_dvd x p).mp h0)
    exact hp.not_dvd_one (hcop ▸ Nat.dvd_gcd hdvd (dvd_refl p))
  constructor
  · rintro ⟨y, hy⟩
    rw [legendreSym.eq_one_iff p hx_modp]
    have hdvd : p ∣ p ^ ℓ := dvd_pow_self p (by omega : ℓ ≠ 0)
    let φ := ZMod.castHom hdvd (ZMod p)
    refine ⟨φ y, ?_⟩
    have hmul : φ (y * y) = φ y * φ y := map_mul φ y y
    rw [← hy] at hmul
    simpa [φ] using hmul
  · intro hleg
    have hsq_p : IsSquare (x : ZMod p) := (legendreSym.eq_one_iff p hx_modp).mp hleg
    obtain ⟨y₀, hy₀⟩ := hsq_p
    let a₀ : ℤ := (y₀.val : ℤ)
    have hfa : (p : ℤ) ∣ (Polynomial.X ^ 2 - Polynomial.C x).eval a₀ := by
      simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C]
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      push_cast [a₀]
      rw [ZMod.natCast_zmod_val, sq, ← hy₀, sub_self]
    have hf'a : ¬ (p : ℤ) ∣ (Polynomial.X ^ 2 - Polynomial.C x).derivative.eval a₀ := by
      have hder : (Polynomial.X ^ 2 - Polynomial.C x).derivative = 2 * Polynomial.X := by
        simp [Polynomial.derivative_pow]
      rw [hder, Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_X]
      intro hdvd
      rcases Int.Prime.dvd_mul' hp hdvd with h2 | ha₀
      · have : p ∣ 2 := Int.natCast_dvd_natCast.mp h2
        have hle := Nat.le_of_dvd (by decide) this
        have hp2 := hp.two_le
        rcases hp_odd with ⟨k, hk⟩
        omega
      · have hy0_zero : y₀ = 0 := by
          rw [← ZMod.natCast_zmod_val y₀, ZMod.natCast_eq_zero_iff]
          exact Int.natCast_dvd.mp ha₀
        rw [hy0_zero, mul_zero] at hy₀
        exact hx_modp hy₀
    obtain ⟨a, ha_dvd, _⟩ :=
      hensel_lift_prime_pow hp hℓ (Polynomial.X ^ 2 - Polynomial.C x) a₀ hfa hf'a
    simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_C] at ha_dvd
    rw [← Nat.cast_pow, ← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, Int.cast_pow,
      sub_eq_zero] at ha_dvd
    exact ⟨(a : ZMod (p ^ ℓ)), by rw [← sq, ha_dvd]⟩

/-- **Unit squares modulo odd prime powers**: for an odd prime $p$, $\ell \ge 1$, and a unit
$x \in (\mathbb{Z}/p^\ell\mathbb{Z})^\times$, $x$ is a square in $\mathbb{Z}/p^\ell\mathbb{Z}$
if and only if $\left(\frac{x.\mathrm{val}}{p}\right) = 1$. -/
theorem isSquare_zmod_prime_pow_unit_iff {p ℓ : ℕ} [Fact p.Prime] (hp_odd : Odd p) (hℓ : 1 ≤ ℓ)
    {x : ZMod (p ^ ℓ)} (hx : IsUnit x) :
    IsSquare x ↔ legendreSym p (x.val : ℤ) = 1 := by
  have hx' : IsUnit ((x.val : ℕ) : ZMod (p ^ ℓ)) := by simpa [ZMod.natCast_zmod_val] using hx
  have hcop_pow : x.val.Coprime (p ^ ℓ) := (ZMod.isUnit_iff_coprime x.val (p ^ ℓ)).mp hx'
  have hℓ0 : ℓ ≠ 0 := Nat.ne_zero_of_lt hℓ
  have hcop : Nat.Coprime (x.val : ℤ).natAbs p := by
    rw [Int.natAbs_natCast]
    exact hcop_pow.coprime_dvd_right (dvd_pow_self p hℓ0)
  simpa [ZMod.natCast_zmod_val] using isSquare_zmod_prime_pow_of_coprime hp_odd hℓ hcop

/-! ### Section 4.2: Stangl's Square-Counting Functions and Recursion -/

/-- Number $s(n)$ of squares in $\mathbb{Z}/n\mathbb{Z}$, returning $0$ at $n = 0$. -/
noncomputable def zmodSquareCount (n : ℕ) : ℕ :=
  if hn : 0 < n then
    have : NeZero n := ⟨hn.ne'⟩
    Nat.card {x : ZMod n // IsSquare x}
  else 0

/-- Definitional unfolding of `zmodSquareCount`. -/
theorem zmodSquareCount_def (n : ℕ) :
    zmodSquareCount n =
      if hn : 0 < n then
        have : NeZero n := ⟨hn.ne'⟩
        Nat.card {x : ZMod n // IsSquare x}
      else 0 := by
  rw [zmodSquareCount]

/-- At $n = 0$, `zmodSquareCount 0 = 0`. -/
@[simp, grind =]
theorem zmodSquareCount_zero : zmodSquareCount 0 = 0 := by
  simp [zmodSquareCount]

/-- Cardinality characterization of `zmodSquareCount` under `[NeZero n]`. -/
theorem zmodSquareCount_eq_card {n : ℕ} [NeZero n] [DecidablePred (IsSquare : ZMod n → Prop)] :
    zmodSquareCount n = #{x : ZMod n | IsSquare x} := by
  rw [zmodSquareCount, dite_eq_left (NeZero.pos n), Nat.card_eq_fintype_card,
    Fintype.card_subtype]

/-- Cardinality characterization of `zmodSquareCount` for $n > 0$. -/
theorem zmodSquareCount_eq_card_of_pos {n : ℕ} (hn : 0 < n)
    [DecidablePred (IsSquare : ZMod n → Prop)] :
    have : NeZero n := ⟨hn.ne'⟩
    zmodSquareCount n = #{x : ZMod n | IsSquare x} := by
  have : NeZero n := ⟨hn.ne'⟩
  exact zmodSquareCount_eq_card

/-- At $n = 1$, `zmodSquareCount 1 = 1`. -/
@[simp, grind =]
theorem zmodSquareCount_one : zmodSquareCount 1 = 1 := by
  classical
  rw [zmodSquareCount_eq_card]
  have hall : ∀ x : ZMod 1, IsSquare x := fun _ ↦ ⟨0, Subsingleton.elim _ _⟩
  rw [Finset.filter_true_of_mem fun x _ ↦ hall x, Finset.card_univ, ZMod.card]

/-- Number $q(n)$ of quadratic residues (unit squares) in $\mathbb{Z}/n\mathbb{Z}$, returning $0$
at $n = 0$. -/
noncomputable def zmodQuadResidueCount (n : ℕ) : ℕ :=
  if hn : 0 < n then
    have : NeZero n := ⟨hn.ne'⟩
    Nat.card {x : ZMod n // IsUnit x ∧ IsSquare x}
  else 0

/-- Definitional unfolding of `zmodQuadResidueCount`. -/
theorem zmodQuadResidueCount_def (n : ℕ) :
    zmodQuadResidueCount n =
      if hn : 0 < n then
        have : NeZero n := ⟨hn.ne'⟩
        Nat.card {x : ZMod n // IsUnit x ∧ IsSquare x}
      else 0 := by
  rw [zmodQuadResidueCount]

/-- At $n = 0$, `zmodQuadResidueCount 0 = 0`. -/
@[simp, grind =]
theorem zmodQuadResidueCount_zero : zmodQuadResidueCount 0 = 0 := by
  simp [zmodQuadResidueCount]

/-- Cardinality characterization of `zmodQuadResidueCount` under `[NeZero n]`. -/
theorem zmodQuadResidueCount_eq_card {n : ℕ} [NeZero n]
    [DecidablePred (fun x : ZMod n ↦ IsUnit x ∧ IsSquare x)] :
    zmodQuadResidueCount n = #{x : ZMod n | IsUnit x ∧ IsSquare x} := by
  rw [zmodQuadResidueCount, dite_eq_left (NeZero.pos n), Nat.card_eq_fintype_card,
    Fintype.card_subtype]

/-- Cardinality characterization of `zmodQuadResidueCount` for $n > 0$. -/
theorem zmodQuadResidueCount_eq_card_of_pos {n : ℕ} (hn : 0 < n)
    [DecidablePred (fun x : ZMod n ↦ IsUnit x ∧ IsSquare x)] :
    have : NeZero n := ⟨hn.ne'⟩
    zmodQuadResidueCount n = #{x : ZMod n | IsUnit x ∧ IsSquare x} := by
  have : NeZero n := ⟨hn.ne'⟩
  exact zmodQuadResidueCount_eq_card

private lemma isSquare_ringEquiv_prod_iff {R S T : Type*} [CommSemiring R] [CommSemiring S]
    [CommSemiring T] (e : R ≃+* S × T) (x : R) :
    IsSquare x ↔ IsSquare (e x).1 ∧ IsSquare (e x).2 := by
  constructor
  · rintro ⟨y, rfl⟩
    exact ⟨⟨(e y).1, by simp [map_mul]⟩, ⟨(e y).2, by simp [map_mul]⟩⟩
  · rintro ⟨⟨u, hu⟩, ⟨v, hv⟩⟩
    refine ⟨e.symm (u, v), e.injective ?_⟩
    ext <;> simp [map_mul, hu, hv]

private lemma isUnit_ringEquiv_prod_iff {R S T : Type*} [CommSemiring R] [CommSemiring S]
    [CommSemiring T] (e : R ≃+* S × T) (x : R) :
    IsUnit x ↔ IsUnit (e x).1 ∧ IsUnit (e x).2 := by
  simp only [isUnit_iff_exists_inv]
  constructor
  · rintro ⟨y, hy⟩
    have hmap := congrArg e hy
    rw [map_mul, map_one] at hmap
    exact ⟨⟨(e y).1, by simpa using congrArg Prod.fst hmap⟩,
      ⟨(e y).2, by simpa using congrArg Prod.snd hmap⟩⟩
  · rintro ⟨⟨u, hu⟩, ⟨v, hv⟩⟩
    refine ⟨e.symm (u, v), e.injective ?_⟩
    rw [map_mul, map_one, e.apply_symm_apply]
    ext <;> simp [hu, hv]

/-- **Multiplicativity of $q(n)$**: for coprime $m, n \in \mathbb{N}$,
$q(mn) = q(m) q(n)$. -/
theorem zmodQuadResidueCount_mul_of_coprime {m n : ℕ} (hcop : m.Coprime n) :
    zmodQuadResidueCount (m * n) = zmodQuadResidueCount m * zmodQuadResidueCount n := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have hmn : 0 < m * n := Nat.mul_pos hm hn
  have : NeZero m := ⟨hm.ne'⟩
  have : NeZero n := ⟨hn.ne'⟩
  have : NeZero (m * n) := ⟨hmn.ne'⟩
  rw [zmodQuadResidueCount_def, dite_eq_left hmn, zmodQuadResidueCount_def, dite_eq_left hm,
    zmodQuadResidueCount_def, dite_eq_left hn, ← Nat.card_prod]
  let e := ZMod.chineseRemainder hcop
  refine Nat.card_congr
    { toFun := fun x ↦
        (⟨(e x.1).1, ((isUnit_ringEquiv_prod_iff e x.1).mp x.2.1).1,
            ((isSquare_ringEquiv_prod_iff e x.1).mp x.2.2).1⟩,
         ⟨(e x.1).2, ((isUnit_ringEquiv_prod_iff e x.1).mp x.2.1).2,
            ((isSquare_ringEquiv_prod_iff e x.1).mp x.2.2).2⟩)
      invFun := fun y ↦
        ⟨e.symm (y.1.1, y.2.1),
          (isUnit_ringEquiv_prod_iff e _).mpr ⟨by simp [y.1.2.1], by simp [y.2.2.1]⟩,
          (isSquare_ringEquiv_prod_iff e _).mpr ⟨by simp [y.1.2.2], by simp [y.2.2.2]⟩⟩
      left_inv := fun x ↦ Subtype.ext (e.symm_apply_apply x.1)
      right_inv := fun y ↦ Prod.ext (Subtype.ext (by simp)) (Subtype.ext (by simp)) }

/-- **Multiplicativity of $s(n)$**: for coprime $m, n \in \mathbb{N}$,
$s(mn) = s(m) s(n)$. -/
theorem zmodSquareCount_mul_of_coprime {m n : ℕ} (hcop : m.Coprime n) :
    zmodSquareCount (m * n) = zmodSquareCount m * zmodSquareCount n := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have hmn : 0 < m * n := Nat.mul_pos hm hn
  have : NeZero m := ⟨hm.ne'⟩
  have : NeZero n := ⟨hn.ne'⟩
  have : NeZero (m * n) := ⟨hmn.ne'⟩
  rw [zmodSquareCount_def, dite_eq_left hmn, zmodSquareCount_def, dite_eq_left hm,
    zmodSquareCount_def, dite_eq_left hn, ← Nat.card_prod]
  let e := ZMod.chineseRemainder hcop
  refine Nat.card_congr
    { toFun := fun x ↦
        (⟨(e x.1).1, ((isSquare_ringEquiv_prod_iff e x.1).mp x.2).1⟩,
         ⟨(e x.1).2, ((isSquare_ringEquiv_prod_iff e x.1).mp x.2).2⟩)
      invFun := fun y ↦
        ⟨e.symm (y.1.1, y.2.1),
          (isSquare_ringEquiv_prod_iff e _).mpr ⟨by simp [y.1.2], by simp [y.2.2]⟩⟩
      left_inv := fun x ↦ Subtype.ext (e.symm_apply_apply x.1)
      right_inv := fun y ↦ Prod.ext (Subtype.ext (by simp)) (Subtype.ext (by simp)) }

/-- Every non-unit square $x \in \mathbb{Z}/p^r\mathbb{Z}$ for a prime $p$ and $r \ge 2$ satisfies
$p^2 \mid x.\mathrm{val}$. -/
theorem prime_sq_dvd_val_of_isSquare_of_not_isUnit {p r : ℕ} (hp : p.Prime) (hr : 2 ≤ r)
    {x : ZMod (p ^ r)} (hnu : ¬ IsUnit x) (hx : IsSquare x) :
    (p ^ 2 : ℤ) ∣ (x.val : ℤ) := by
  have : Fact p.Prime := ⟨hp⟩
  have hpr_pos : 0 < p ^ r := pow_pos hp.pos r
  have : NeZero (p ^ r) := ⟨hpr_pos.ne'⟩
  have hx_dvd : p ∣ x.val := by
    have hncop : ¬ x.val.Coprime (p ^ r) := fun hc ↦ hnu (by
      rw [← ZMod.natCast_zmod_val x]
      exact (ZMod.isUnit_iff_coprime x.val (p ^ r)).mpr hc)
    exact hp.coprime_iff_not_dvd.not_left.mp fun hc ↦ hncop (hc.symm.pow_right r)
  obtain ⟨y, hy⟩ := hx
  have hdvd1 : p ∣ p ^ r := dvd_pow_self p (by omega : r ≠ 0)
  let φ := ZMod.castHom hdvd1 (ZMod p)
  have hy_p : φ y = 0 := by
    have hy_sq : (φ y) ^ 2 = 0 := by
      rw [sq, ← map_mul, ← hy, ← ZMod.natCast_zmod_val x, map_natCast, ZMod.natCast_eq_zero_iff]
      exact hx_dvd
    exact sq_eq_zero_iff.mp hy_sq
  have hy_dvd : p ∣ y.val := by
    rw [← ZMod.natCast_eq_zero_iff]
    simpa [φ] using hy_p
  have hy2_dvd : p ^ 2 ∣ y.val ^ 2 := by
    obtain ⟨t, ht⟩ := hy_dvd
    rw [ht, mul_pow]
    exact dvd_mul_right _ _
  have hmod_dvd : p ^ 2 ∣ p ^ r := Nat.pow_dvd_pow p hr
  have hx_eq : x = ((y.val ^ 2 : ℕ) : ZMod (p ^ r)) := by
    rw [hy, sq]
    simp
  have hval_eq : x.val = (y.val ^ 2) % p ^ r := by
    rw [hx_eq, ZMod.val_natCast]
  rw [← Nat.cast_pow, Int.natCast_dvd_natCast, hval_eq]
  exact (Nat.dvd_mod_iff hmod_dvd).mpr hy2_dvd

/-- **Stangl's lifting characterization**: for a prime $p$, $r \ge 2$, and
$b \in \mathbb{Z}/p^{r-2}\mathbb{Z}$, $b \cdot p^2$ is a square in $\mathbb{Z}/p^r\mathbb{Z}$ if
and only if $b$ is a square in $\mathbb{Z}/p^{r-2}\mathbb{Z}$. -/
theorem isSquare_mul_sq_zmod_pow_iff {p r : ℕ} (hp : p.Prime) (hr : 2 ≤ r)
    (b : ZMod (p ^ (r - 2))) :
    IsSquare ((b.val * p ^ 2 : ℕ) : ZMod (p ^ r)) ↔ IsSquare b := by
  have : Fact p.Prime := ⟨hp⟩
  have hsplit : p ^ r = p ^ (r - 2) * p ^ 2 := by
    rw [← pow_add, Nat.sub_add_cancel hr]
  have hp_pos : 0 < p := hp.pos
  have hp2_pos : 0 < p ^ 2 := pow_pos hp_pos 2
  have hpr2_pos : 0 < p ^ (r - 2) := pow_pos hp_pos _
  have : NeZero (p ^ r) := ⟨(pow_pos hp_pos r).ne'⟩
  have : NeZero (p ^ (r - 2)) := ⟨hpr2_pos.ne'⟩
  constructor
  · rintro ⟨y, hy⟩
    have hy_mod : (y.val ^ 2 : ℕ) ≡ b.val * p ^ 2 [MOD p ^ r] := by
      rw [← ZMod.natCast_eq_natCast_iff]
      simpa [sq, ZMod.natCast_zmod_val] using hy.symm
    have hy_dvd_p2 : p ^ 2 ∣ y.val ^ 2 := by
      have h1 : p ^ 2 ∣ p ^ r := Nat.pow_dvd_pow p hr
      have h2 : y.val ^ 2 % p ^ 2 = (b.val * p ^ 2) % p ^ 2 := hy_mod.of_dvd h1
      rw [Nat.mul_mod_left] at h2
      exact Nat.dvd_of_mod_eq_zero h2
    have hy_dvd_p : p ∣ y.val :=
      hp.dvd_of_dvd_pow (dvd_trans (dvd_pow_self p (by decide)) hy_dvd_p2)
    obtain ⟨z, hz⟩ := hy_dvd_p
    have hmul_mod : z ^ 2 * p ^ 2 ≡ b.val * p ^ 2 [MOD p ^ (r - 2) * p ^ 2] := by
      rw [← hsplit, show z ^ 2 * p ^ 2 = (p * z) ^ 2 by ring, ← hz]
      exact hy_mod
    have hz_mod : z ^ 2 ≡ b.val [MOD p ^ (r - 2)] :=
      Nat.ModEq.mul_right_cancel' hp2_pos.ne' hmul_mod
    refine ⟨(z : ZMod (p ^ (r - 2))), ?_⟩
    rw [← ZMod.natCast_zmod_val b, ← ZMod.natCast_eq_natCast_iff] at hz_mod
    simpa [sq] using hz_mod.symm
  · rintro ⟨c, hc⟩
    have hc_mod : c.val ^ 2 ≡ b.val [MOD p ^ (r - 2)] := by
      rw [← ZMod.natCast_eq_natCast_iff]
      simpa [sq, ZMod.natCast_zmod_val] using hc.symm
    have hmul_mod : (c.val * p) ^ 2 ≡ b.val * p ^ 2 [MOD p ^ r] := by
      rw [mul_pow, hsplit, Nat.ModEq, Nat.mul_mod_mul_right, Nat.mul_mod_mul_right]
      exact congrArg (· * p ^ 2) hc_mod
    refine ⟨((c.val * p : ℕ) : ZMod (p ^ r)), ?_⟩
    rw [← ZMod.natCast_eq_natCast_iff] at hmul_mod
    simpa [sq] using hmul_mod.symm

/-- **Stangl's prime-power recursion**: for any prime $p$ and $r \in \mathbb{N}$,
$s(p^{r+2}) = q(p^{r+2}) + s(p^r)$. -/
theorem zmodSquareCount_prime_pow_add_two {p r : ℕ} (hp : p.Prime) :
    zmodSquareCount (p ^ (r + 2)) =
      zmodQuadResidueCount (p ^ (r + 2)) + zmodSquareCount (p ^ r) := by
  classical
  have hpr_pos : 0 < p ^ r := pow_pos hp.pos r
  have hpr2_pos : 0 < p ^ (r + 2) := pow_pos hp.pos (r + 2)
  have : NeZero (p ^ r) := ⟨hpr_pos.ne'⟩
  have : NeZero (p ^ (r + 2)) := ⟨hpr2_pos.ne'⟩
  rw [zmodSquareCount_eq_card, zmodQuadResidueCount_eq_card, zmodSquareCount_eq_card]
  have hsplit : #{x : ZMod (p ^ (r + 2)) | IsSquare x} =
      #{x : ZMod (p ^ (r + 2)) | IsUnit x ∧ IsSquare x} +
        #{x : ZMod (p ^ (r + 2)) | ¬ IsUnit x ∧ IsSquare x} := by
    have h1 : (Finset.univ : Finset (ZMod (p ^ (r + 2)))).filter IsSquare =
        (Finset.univ.filter (fun x ↦ IsUnit x ∧ IsSquare x)) ∪
          (Finset.univ.filter (fun x ↦ ¬ IsUnit x ∧ IsSquare x)) := by
      ext x; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]; tauto
    have hdisj : Disjoint
        (Finset.univ.filter (fun x : ZMod (p ^ (r + 2)) ↦ IsUnit x ∧ IsSquare x))
        (Finset.univ.filter (fun x : ZMod (p ^ (r + 2)) ↦ ¬ IsUnit x ∧ IsSquare x)) := by
      rw [Finset.disjoint_filter]
      intro x _ h1 h2
      exact h2.1 h1.1
    rw [h1, Finset.card_union_of_disjoint hdisj]
  rw [hsplit]
  congr 1
  symm
  refine Finset.card_nbij (fun b : ZMod (p ^ r) ↦ ((b.val * p ^ 2 : ℕ) : ZMod (p ^ (r + 2))))
    ?_ ?_ ?_
  · intro b hb
    rw [Finset.mem_coe, Finset.mem_filter] at hb ⊢
    refine ⟨Finset.mem_univ _, ?_, ?_⟩
    · intro hunit
      have hcop := (ZMod.isUnit_iff_coprime (b.val * p ^ 2) (p ^ (r + 2))).mp hunit
      have hp_dvd_lhs : p ∣ b.val * p ^ 2 := dvd_mul_of_dvd_right (dvd_pow_self p (by decide)) _
      have hp_dvd_rhs : p ∣ p ^ (r + 2) := dvd_pow_self p (by omega)
      exact hp.not_dvd_one (hcop ▸ Nat.dvd_gcd hp_dvd_lhs hp_dvd_rhs)
    · exact (isSquare_mul_sq_zmod_pow_iff hp (by omega : 2 ≤ r + 2) b).mpr hb.2
  · intro b₁ _ b₂ _ heq
    have hlt1 : b₁.val * p ^ 2 < p ^ (r + 2) := by
      rw [pow_add]
      exact Nat.mul_lt_mul_of_pos_right (ZMod.val_lt b₁) (pow_pos hp.pos 2)
    have hlt2 : b₂.val * p ^ 2 < p ^ (r + 2) := by
      rw [pow_add]
      exact Nat.mul_lt_mul_of_pos_right (ZMod.val_lt b₂) (pow_pos hp.pos 2)
    have hval := congrArg ZMod.val heq
    rw [ZMod.val_natCast_of_lt hlt1, ZMod.val_natCast_of_lt hlt2] at hval
    have hbe : b₁.val = b₂.val :=
      Nat.eq_of_mul_eq_mul_right (pow_pos hp.pos 2) hval
    exact ZMod.val_injective (p ^ r) hbe
  · intro x hx
    rw [Finset.mem_coe, Finset.mem_filter] at hx
    have hdvd : (p ^ 2 : ℤ) ∣ (x.val : ℤ) :=
      prime_sq_dvd_val_of_isSquare_of_not_isUnit hp (by omega) hx.2.1 hx.2.2
    have hdvd_nat : p ^ 2 ∣ x.val := by
      rw [← Nat.cast_pow, Int.natCast_dvd_natCast] at hdvd
      exact hdvd
    obtain ⟨q, hq⟩ := hdvd_nat
    have hq_lt : q < p ^ r := by
      have hx_lt : x.val < p ^ (r + 2) := ZMod.val_lt x
      rw [hq, mul_comm, pow_add] at hx_lt
      exact Nat.lt_of_mul_lt_mul_right hx_lt
    let b : ZMod (p ^ r) := (q : ZMod (p ^ r))
    have hb_val : b.val = q := ZMod.val_natCast_of_lt hq_lt
    refine ⟨b, Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩), ?_⟩
    · have hsq_lift : IsSquare ((b.val * p ^ 2 : ℕ) : ZMod (p ^ (r + 2))) := by
        rw [hb_val, mul_comm, ← hq, ZMod.natCast_zmod_val]
        exact hx.2.2
      exact (isSquare_mul_sq_zmod_pow_iff hp (by omega : 2 ≤ r + 2) b).mp hsq_lift
    · dsimp only
      rw [hb_val, mul_comm, ← hq, ZMod.natCast_zmod_val]

/-- For an odd prime $p$ and $\ell \ge 1$, twice the number of quadratic residues modulo $p^\ell$
equals Euler's totient $\varphi(p^\ell)$. -/
theorem zmodQuadResidueCount_prime_pow {p ℓ : ℕ} (hp : p.Prime) (hp_odd : Odd p) (hℓ : 1 ≤ ℓ) :
    2 * zmodQuadResidueCount (p ^ ℓ) = (p ^ ℓ).totient := by
  classical
  have hpl_pos : 0 < p ^ ℓ := pow_pos hp.pos ℓ
  have : NeZero (p ^ ℓ) := ⟨hpl_pos.ne'⟩
  have hp_ge3 : 3 ≤ p := by
    have := hp.two_le
    rcases hp_odd with ⟨k, rfl⟩
    omega
  have hpl_ge3 : 3 ≤ p ^ ℓ := le_trans hp_ge3 (Nat.le_self_pow (by omega) p)
  let sqHom : (ZMod (p ^ ℓ))ˣ →* (ZMod (p ^ ℓ))ˣ :=
    { toFun := fun u ↦ u ^ 2
      map_one' := by simp
      map_mul' := fun a b ↦ mul_pow a b 2 }
  have hker_card : Nat.card sqHom.ker = 2 := by
    have hker_eq : (Finset.univ.filter (fun u : (ZMod (p ^ ℓ))ˣ ↦ u ∈ sqHom.ker)) = {1, -1} := by
      ext u
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton]
      constructor
      · intro hu2
        have hval_eq : ((u : ZMod (p ^ ℓ)).val : ℤ) ^ 2 ≡ 1 [ZMOD (p ^ ℓ : ℕ)] := by
          rw [← ZMod.intCast_eq_intCast_iff]
          have hu_cast : ((u : ZMod (p ^ ℓ)) ^ 2) = 1 := by
            simpa [sqHom, Units.val_pow_eq_pow_val] using congrArg Units.val hu2
          simpa [ZMod.natCast_zmod_val] using hu_cast
        have hdvd : ((p ^ ℓ : ℕ) : ℤ) ∣
            (((u : ZMod (p ^ ℓ)).val : ℤ) - 1) * (((u : ZMod (p ^ ℓ)).val : ℤ) + 1) := by
          have : (((u : ZMod (p ^ ℓ)).val : ℤ) - 1) * (((u : ZMod (p ^ ℓ)).val : ℤ) + 1) =
              ((u : ZMod (p ^ ℓ)).val : ℤ) ^ 2 - 1 := by ring
          rw [this]
          exact hval_eq.symm.dvd
        by_cases h1 : (p : ℤ) ∣ ((u : ZMod (p ^ ℓ)).val : ℤ) - 1
        · have hnot2 : ¬ (p : ℤ) ∣ ((u : ZMod (p ^ ℓ)).val : ℤ) + 1 := by
            intro h2
            have hdiff : (p : ℤ) ∣ 2 := by
              have : (2 : ℤ) = (((u : ZMod (p ^ ℓ)).val : ℤ) + 1) -
                  (((u : ZMod (p ^ ℓ)).val : ℤ) - 1) := by ring
              rw [this]; exact dvd_sub h2 h1
            have : p ∣ 2 := Int.natCast_dvd_natCast.mp hdiff
            have := Nat.le_of_dvd (by decide) this
            omega
          have hcop2 : IsCoprime (p ^ ℓ : ℤ) (((u : ZMod (p ^ ℓ)).val : ℤ) + 1) := by
            rw [← Nat.cast_pow, Int.isCoprime_iff_nat_coprime, Int.natAbs_natCast]
            have hcp : p.Coprime (((u : ZMod (p ^ ℓ)).val : ℤ) + 1).natAbs :=
              hp.coprime_iff_not_dvd.mpr fun h ↦ hnot2 (Int.natCast_dvd.mpr h)
            exact hcp.pow_left ℓ
          have hdvd1 : (p ^ ℓ : ℤ) ∣ ((u : ZMod (p ^ ℓ)).val : ℤ) - 1 := by
            rw [← Nat.cast_pow] at hcop2
            exact hcop2.dvd_of_dvd_mul_right (by simpa only [Nat.cast_pow] using hdvd)
          left
          apply Units.ext
          rw [Units.val_one, ← ZMod.natCast_zmod_val (u : ZMod (p ^ ℓ)), ← sub_eq_zero]
          simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd _ (p ^ ℓ)).mpr hdvd1
        · have hcop1 : IsCoprime (p ^ ℓ : ℤ) (((u : ZMod (p ^ ℓ)).val : ℤ) - 1) := by
            rw [← Nat.cast_pow, Int.isCoprime_iff_nat_coprime, Int.natAbs_natCast]
            have hcp : p.Coprime (((u : ZMod (p ^ ℓ)).val : ℤ) - 1).natAbs :=
              hp.coprime_iff_not_dvd.mpr fun h ↦ h1 (Int.natCast_dvd.mpr h)
            exact hcp.pow_left ℓ
          have hdvd2 : (p ^ ℓ : ℤ) ∣ ((u : ZMod (p ^ ℓ)).val : ℤ) + 1 := by
            rw [← Nat.cast_pow] at hcop1
            exact hcop1.dvd_of_dvd_mul_left (by simpa only [Nat.cast_pow] using hdvd)
          right
          apply Units.ext
          rw [Units.val_neg, Units.val_one, ← ZMod.natCast_zmod_val (u : ZMod (p ^ ℓ)),
            ← sub_eq_zero, sub_neg_eq_add]
          simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd _ (p ^ ℓ)).mpr hdvd2
      · rintro (rfl | rfl) <;> simp [sqHom]
    have hne : (1 : (ZMod (p ^ ℓ))ˣ) ≠ -1 := by
      intro h
      have hv : (1 : ZMod (p ^ ℓ)) = -1 := congrArg Units.val h
      have h20 : (2 : ZMod (p ^ ℓ)) = 0 := by
        calc (2 : ZMod (p ^ ℓ)) = 1 + 1 := by ring
          _ = 1 - (-1) := by ring
          _ = 1 - 1 := by rw [← hv]
          _ = 0 := sub_self 1
      have h2dvd : p ^ ℓ ∣ 2 := (ZMod.natCast_eq_zero_iff 2 (p ^ ℓ)).mp h20
      have := Nat.le_of_dvd (by decide) h2dvd
      omega
    rw [Nat.card_eq_fintype_card,
      Fintype.card_of_subtype (Finset.univ.filter fun u : (ZMod (p ^ ℓ))ˣ ↦ u ∈ sqHom.ker)
        (fun _ ↦ by simp),
      hker_eq, Finset.card_pair hne]
  have hrange_card : Nat.card sqHom.range = zmodQuadResidueCount (p ^ ℓ) := by
    rw [zmodQuadResidueCount_def, dite_eq_left hpl_pos]
    refine Nat.card_congr
      { toFun := fun v ↦ ⟨(v.1 : ZMod (p ^ ℓ)), v.1.isUnit, ?_⟩
        invFun := fun x ↦ ⟨x.2.1.unit, ?_⟩
        left_inv := fun v ↦ Subtype.ext (Units.ext rfl)
        right_inv := fun x ↦ Subtype.ext rfl }
    · obtain ⟨u, hu⟩ := v.2
      exact ⟨(u : ZMod (p ^ ℓ)), by
        have := congrArg Units.val hu
        simpa [sqHom, sq, Units.val_pow_eq_pow_val] using this.symm⟩
    · obtain ⟨y, hy⟩ := x.2.2
      have hy_unit : IsUnit y := by
        have hxy : IsUnit (y * y) := hy ▸ x.2.1
        exact isUnit_of_mul_isUnit_left hxy
      refine ⟨hy_unit.unit, Units.ext ?_⟩
      simpa [sqHom, sq, Units.val_pow_eq_pow_val] using hy.symm
  have hcard_units : Nat.card (ZMod (p ^ ℓ))ˣ = (p ^ ℓ).totient := by
    rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]
  have hindex := Subgroup.card_mul_index sqHom.ker
  have hiso : sqHom.ker.index = Nat.card sqHom.range :=
    Nat.card_congr (QuotientGroup.quotientKerEquivRange sqHom).toEquiv
  rw [hker_card, hiso, hrange_card, hcard_units] at hindex
  exact hindex

/-- **Stangl's prime base case**: for an odd prime $p$, $s(p) = q(p) + 1$ and $2 s(p) = p + 1$. -/
theorem zmodSquareCount_prime {p : ℕ} (hp : p.Prime) (hp_odd : Odd p) :
    zmodSquareCount p = zmodQuadResidueCount p + 1 ∧ 2 * zmodSquareCount p = p + 1 := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  have hsq : zmodSquareCount p = zmodQuadResidueCount p + 1 := by
    rw [zmodSquareCount_eq_card, zmodQuadResidueCount_eq_card]
    have hsplit : (Finset.univ : Finset (ZMod p)).filter IsSquare =
        insert (0 : ZMod p)
          ((Finset.univ : Finset (ZMod p)).filter (fun x ↦ IsUnit x ∧ IsSquare x)) := by
      ext x
      simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro hx
        by_cases hx0 : x = 0
        · exact Or.inl hx0
        · exact Or.inr ⟨Ne.isUnit hx0, hx⟩
      · rintro (rfl | ⟨_, hx⟩)
        · exact ⟨0, by simp⟩
        · exact hx
    have hnotmem : (0 : ZMod p) ∉
        (Finset.univ : Finset (ZMod p)).filter (fun x ↦ IsUnit x ∧ IsSquare x) := by
      simp [Finset.mem_filter]
    rw [hsplit, Finset.card_insert_of_notMem hnotmem]
  refine ⟨hsq, ?_⟩
  have hq := zmodQuadResidueCount_prime_pow hp hp_odd (le_refl 1)
  rw [pow_one, Nat.totient_prime hp] at hq
  have hp1 : 1 ≤ p := hp.one_le
  omega

/-- **Stangl's prime-square base case**: for an odd prime $p$, $s(p^2) = q(p^2) + 1$ and
$2 s(p^2) = p^2 - p + 2$. -/
theorem zmodSquareCount_prime_sq {p : ℕ} (hp : p.Prime) (hp_odd : Odd p) :
    zmodSquareCount (p ^ 2) = zmodQuadResidueCount (p ^ 2) + 1 ∧
      2 * zmodSquareCount (p ^ 2) = p ^ 2 - p + 2 := by
  classical
  have hp2_pos : 0 < p ^ 2 := pow_pos hp.pos 2
  have : NeZero (p ^ 2) := ⟨hp2_pos.ne'⟩
  have : Nontrivial (ZMod (p ^ 2)) := ZMod.nontrivial_iff.mpr (by nlinarith [hp.two_le])
  have hsq : zmodSquareCount (p ^ 2) = zmodQuadResidueCount (p ^ 2) + 1 := by
    rw [zmodSquareCount_eq_card, zmodQuadResidueCount_eq_card]
    have hsplit : (Finset.univ : Finset (ZMod (p ^ 2))).filter IsSquare =
        insert (0 : ZMod (p ^ 2))
          ((Finset.univ : Finset (ZMod (p ^ 2))).filter (fun x ↦ IsUnit x ∧ IsSquare x)) := by
      ext x
      simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro hx
        by_cases hunit : IsUnit x
        · exact Or.inr ⟨hunit, hx⟩
        · left
          have hdvd := prime_sq_dvd_val_of_isSquare_of_not_isUnit hp (le_refl 2) hunit hx
          rw [← ZMod.natCast_zmod_val x, ZMod.natCast_eq_zero_iff]
          rw [← Nat.cast_pow, Int.natCast_dvd_natCast] at hdvd
          exact hdvd
      · rintro (rfl | ⟨_, hx⟩)
        · exact ⟨0, by simp⟩
        · exact hx
    have hnotmem : (0 : ZMod (p ^ 2)) ∉
        (Finset.univ : Finset (ZMod (p ^ 2))).filter (fun x ↦ IsUnit x ∧ IsSquare x) := by
      simp [Finset.mem_filter]
    rw [hsplit, Finset.card_insert_of_notMem hnotmem]
  refine ⟨hsq, ?_⟩
  have hq := zmodQuadResidueCount_prime_pow hp hp_odd (by decide : 1 ≤ 2)
  rw [Nat.totient_prime_pow hp (by decide : 0 < 2)] at hq
  have hp1 : 1 ≤ p := hp.one_le
  have hp_le_sq : p ≤ p ^ 2 := by nlinarith
  have htot : p ^ (2 - 1) * (p - 1) = p ^ 2 - p := by
    rw [show 2 - 1 = 1 by rfl, pow_one, Nat.mul_sub_left_distrib, mul_one, sq]
  omega

/-! ### Section 4.3: Square Decomposition and Multiplicativity -/

private lemma squareChar_eq_legendre_of_isCoprime {p r : ℕ} [Fact p.Prime] (hp_odd : Odd p)
    (hr : 1 ≤ r) {x : ℤ} (hcop : IsCoprime x (p ^ r)) :
    squareChar (p ^ r) (x : ZMod (p ^ r)) = (1 / 2 : ℂ) * (1 + (legendreSym p x : ℂ)) := by
  have hp : p.Prime := Fact.out
  have hcop_nat : Nat.Coprime x.natAbs p := by
    have hc := Int.isCoprime_iff_nat_coprime.mp hcop
    rw [show ((p : ℤ) ^ r).natAbs = p ^ r by norm_cast] at hc
    exact hc.coprime_dvd_right (dvd_pow_self p (by omega))
  have hx_modp : (x : ZMod p) ≠ 0 := by
    intro h0
    have hdvd : p ∣ x.natAbs :=
      Int.natCast_dvd.mp ((ZMod.intCast_zmod_eq_zero_iff_dvd x p).mp h0)
    exact hp.not_dvd_one (hcop_nat ▸ Nat.dvd_gcd hdvd (dvd_refl p))
  have hiff := isSquare_zmod_prime_pow_of_coprime hp_odd hr hcop_nat
  rcases legendreSym.eq_one_or_neg_one p hx_modp with h1 | hneg1
  · rw [squareChar_of_isSquare (hiff.mpr h1), h1]
    norm_num
  · have hnsq : ¬ IsSquare (x : ZMod (p ^ r)) := fun h ↦ by
      have := hiff.mp h
      omega
    rw [squareChar_of_not_isSquare hnsq, hneg1]
    norm_num

private def addTwoEmb : ℕ ↪ ℕ where
  toFun := (· + 2)
  inj' _ _ h := Nat.add_right_cancel h

private lemma addTwoEmb_apply (n : ℕ) : addTwoEmb n = n + 2 :=
  rfl

private lemma filter_even_range_add_two (k : ℕ) :
    (Finset.range (k + 2)).filter Even =
      insert 0 (((Finset.range k).filter Even).map addTwoEmb) := by
  ext j
  simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert, Finset.mem_map,
    addTwoEmb_apply]
  constructor
  · rintro ⟨hj_lt, hj_ev⟩
    rcases Nat.eq_zero_or_pos j with rfl | hj_pos
    · exact Or.inl rfl
    · right
      rcases hj_ev with ⟨t, rfl⟩
      rcases t with _ | t
      · simp at hj_pos
      · exact ⟨t + t, ⟨by omega, ⟨t, rfl⟩⟩, by omega⟩
  · rintro (rfl | ⟨a, ⟨ha_lt, ha_ev⟩, rfl⟩)
    · exact ⟨by omega, Even.zero⟩
    · exact ⟨by omega, ha_ev.add (by decide : Even 2)⟩

/-- **Square characteristic exponential decomposition**: for an odd prime $p$, $\ell \ge 1$, and
$m \in \mathbb{Z}$,
$$\sum_{x=1}^{p^\ell} \square_{p^\ell}(x) e\left(\frac{xm}{p^\ell}\right) =
1 + \frac{1}{2} \sum_{\substack{0 \le j < \ell \\ 2 \mid j}}
\sum_{\substack{1 \le x \le p^{\ell-j} \\ (x, p^{\ell-j})=1}}
\left(1 + \left(\frac{x}{p}\right)\right) e\left(\frac{xm}{p^{\ell-j}}\right).$$ -/
theorem sum_squareChar_expChar_prime_pow {p ℓ : ℕ} [Fact p.Prime] (hp_odd : Odd p)
    (hℓ : 1 ≤ ℓ) (m : ℤ) :
    ∑ x ∈ Finset.Icc (1 : ℤ) (p ^ ℓ),
        squareChar (p ^ ℓ) (x : ZMod (p ^ ℓ)) * expChar ((x * m : ℝ) / p ^ ℓ) =
      1 + (1 / 2 : ℂ) * ∑ j ∈ (Finset.range ℓ).filter Even,
        ∑ x ∈ (Finset.Icc (1 : ℤ) (p ^ (ℓ - j))).filter
            (fun x : ℤ ↦ IsCoprime x (p ^ (ℓ - j))),
          (1 + (legendreSym p x : ℂ)) * expChar ((x * m : ℝ) / p ^ (ℓ - j)) := by
  classical
  have hp : p.Prime := Fact.out
  induction ℓ using Nat.strong_induction_on with
  | ind ℓ ih =>
    have hsplit_cop :
        ∑ x ∈ Finset.Icc (1 : ℤ) (p ^ ℓ),
            squareChar (p ^ ℓ) (x : ZMod (p ^ ℓ)) * expChar ((x * m : ℝ) / p ^ ℓ) =
          ∑ x ∈ (Finset.Icc (1 : ℤ) (p ^ ℓ)).filter (fun x : ℤ ↦ IsCoprime x (p ^ ℓ)),
              squareChar (p ^ ℓ) (x : ZMod (p ^ ℓ)) * expChar ((x * m : ℝ) / p ^ ℓ) +
            ∑ x ∈ (Finset.Icc (1 : ℤ) (p ^ ℓ)).filter (fun x : ℤ ↦ ¬ IsCoprime x (p ^ ℓ)),
              squareChar (p ^ ℓ) (x : ZMod (p ^ ℓ)) * expChar ((x * m : ℝ) / p ^ ℓ) := by
      rw [← Finset.sum_filter_add_sum_filter_not (Finset.Icc (1 : ℤ) (p ^ ℓ))
        (fun x : ℤ ↦ IsCoprime x (p ^ ℓ))]
    have hcop_part :
        ∑ x ∈ (Finset.Icc (1 : ℤ) (p ^ ℓ)).filter (fun x : ℤ ↦ IsCoprime x (p ^ ℓ)),
            squareChar (p ^ ℓ) (x : ZMod (p ^ ℓ)) * expChar ((x * m : ℝ) / p ^ ℓ) =
          (1 / 2 : ℂ) *
            ∑ x ∈ (Finset.Icc (1 : ℤ) (p ^ ℓ)).filter (fun x : ℤ ↦ IsCoprime x (p ^ ℓ)),
              (1 + (legendreSym p x : ℂ)) * expChar ((x * m : ℝ) / p ^ ℓ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x hx ↦ ?_
      rw [squareChar_eq_legendre_of_isCoprime hp_odd hℓ (Finset.mem_filter.mp hx).2]
      ring
    have hnoncop_term_top :
        squareChar (p ^ ℓ) (((p ^ ℓ : ℕ) : ℤ) : ZMod (p ^ ℓ)) *
          expChar ((((p ^ ℓ : ℕ) : ℤ) * m : ℝ) / p ^ ℓ) = 1 := by
      have hsq0 : squareChar (p ^ ℓ) (((p ^ ℓ : ℕ) : ℤ) : ZMod (p ^ ℓ)) = 1 := by
        have hz : (((p ^ ℓ : ℕ) : ℤ) : ZMod (p ^ ℓ)) = 0 := by
          rw [Int.cast_natCast, ZMod.natCast_self]
        rw [hz]
        exact squareChar_of_isSquare ⟨0, by simp⟩
      have hexp1 : expChar ((((p ^ ℓ : ℕ) : ℤ) * m : ℝ) / p ^ ℓ) = 1 := by
        have hpl_ne : (p : ℝ) ^ ℓ ≠ 0 := pow_ne_zero ℓ (Nat.cast_ne_zero.mpr hp.ne_zero)
        have harg : ((((p ^ ℓ : ℕ) : ℤ) * m : ℝ) / (p : ℝ) ^ ℓ) = (m : ℝ) := by
          push_cast; field_simp
        rw [harg, expChar_intCast]
      rw [hsq0, hexp1, one_mul]
    rcases Nat.lt_trichotomy ℓ 2 with hℓ_lt2 | rfl | hℓ_gt2
    · have hℓ1 : ℓ = 1 := by omega
      subst hℓ1
      have hrange1 : (Finset.range 1).filter Even = {0} := by decide
      have hnoncop_eq : (Finset.Icc (1 : ℤ) (p ^ 1)).filter (fun x : ℤ ↦ ¬ IsCoprime x (p ^ 1)) =
          {(p : ℤ)} := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_singleton, pow_one]
        constructor
        · rintro ⟨⟨hx1, hxp⟩, hncop⟩
          have hdvd : (p : ℤ) ∣ x := by
            rw [Int.isCoprime_iff_nat_coprime, Int.natAbs_natCast, Nat.coprime_comm] at hncop
            exact Int.natCast_dvd.mpr (hp.coprime_iff_not_dvd.not_left.mp hncop)
          obtain ⟨q, rfl⟩ := hdvd
          have hq1 : q = 1 := by nlinarith [hp.two_le]
          rw [hq1, mul_one]
        · rintro rfl
          refine ⟨⟨by exact_mod_cast hp.one_le, le_refl _⟩, fun hc ↦ ?_⟩
          rw [Int.isCoprime_iff_nat_coprime, Int.natAbs_natCast, Nat.coprime_self] at hc
          exact hp.ne_one hc
      rw [hsplit_cop, hcop_part, hnoncop_eq, Finset.sum_singleton, hrange1, Finset.sum_singleton,
        Nat.sub_zero]
      simpa only [pow_one, add_comm] using congrArg (· + _) hnoncop_term_top
    · have hrange2 : (Finset.range 2).filter Even = {0} := by decide
      have hnoncop_sum :
          ∑ x ∈ (Finset.Icc (1 : ℤ) (p ^ 2)).filter (fun x : ℤ ↦ ¬ IsCoprime x (p ^ 2)),
            squareChar (p ^ 2) (x : ZMod (p ^ 2)) * expChar ((x * m : ℝ) / p ^ 2) = 1 := by
        have hp2_mem : ((p ^ 2 : ℕ) : ℤ) ∈
            (Finset.Icc (1 : ℤ) (p ^ 2)).filter (fun x : ℤ ↦ ¬ IsCoprime x (p ^ 2)) := by
          rw [Finset.mem_filter, Finset.mem_Icc]
          refine ⟨⟨by exact_mod_cast pow_pos hp.pos 2, le_refl _⟩, fun hc ↦ ?_⟩
          rw [← Nat.cast_pow, Int.isCoprime_iff_nat_coprime, Int.natAbs_natCast,
            Nat.coprime_self] at hc
          have := hp.two_le
          nlinarith
        rw [Finset.sum_eq_single ((p ^ 2 : ℕ) : ℤ) ?_ (fun h ↦ absurd hp2_mem h)]
        · exact hnoncop_term_top
        · intro x hx hne
          rw [Finset.mem_filter, Finset.mem_Icc] at hx
          have hnu : ¬ IsUnit (x : ZMod (p ^ 2)) := fun hu ↦
            hx.2 (by
              have hc := (ZMod.isUnit_intCast_iff_isCoprime x (p ^ 2)).mp hu
              rw [Nat.cast_pow] at hc
              exact hc.symm)
          by_cases hsq : IsSquare (x : ZMod (p ^ 2))
          · exfalso
            have hdvd := prime_sq_dvd_val_of_isSquare_of_not_isUnit hp (le_refl 2) hnu hsq
            have : NeZero (p ^ 2) := ⟨(pow_pos hp.pos 2).ne'⟩
            have hx_val : ((x : ZMod (p ^ 2)).val : ℤ) = x := by
              have hxn : 0 ≤ x := by omega
              have hx_le : x ≤ (p ^ 2 : ℕ) := by exact_mod_cast hx.1.2
              have hlt : x.toNat < p ^ 2 := by
                rcases eq_or_lt_of_le hx_le with rfl | hlt
                · exact absurd rfl hne
                · omega
              have hcastx : (x : ZMod (p ^ 2)) = ((x.toNat : ℕ) : ZMod (p ^ 2)) := by
                rw [← Int.cast_natCast, Int.toNat_of_nonneg hxn]
              rw [hcastx, ZMod.val_natCast_of_lt hlt, Int.toNat_of_nonneg hxn]
            rw [hx_val] at hdvd
            obtain ⟨q, rfl⟩ := hdvd
            have hq1 : q = 1 := by nlinarith [pow_pos hp.pos 2]
            rw [hq1, mul_one] at hne
            exact hne (by push_cast; rfl)
          · rw [squareChar_of_not_isSquare hsq, zero_mul]
      rw [hsplit_cop, hcop_part, hnoncop_sum, hrange2, Finset.sum_singleton, Nat.sub_zero]
      ring
    · obtain ⟨k, hk_eq⟩ : ∃ k : ℕ, ℓ = k + 2 ∧ 1 ≤ k := ⟨ℓ - 2, by omega, by omega⟩
      rcases hk_eq with ⟨rfl, hk_pos⟩
      have hnoncop_sum :
          ∑ x ∈ (Finset.Icc (1 : ℤ) (p ^ (k + 2))).filter
              (fun x : ℤ ↦ ¬ IsCoprime x (p ^ (k + 2))),
            squareChar (p ^ (k + 2)) (x : ZMod (p ^ (k + 2))) *
              expChar ((x * m : ℝ) / p ^ (k + 2)) =
          ∑ y ∈ Finset.Icc (1 : ℤ) (p ^ k),
            squareChar (p ^ k) (y : ZMod (p ^ k)) * expChar ((y * m : ℝ) / p ^ k) := by
        have hpk2_pos : 0 < p ^ (k + 2) := pow_pos hp.pos (k + 2)
        have hpk_pos : 0 < p ^ k := pow_pos hp.pos k
        have : NeZero (p ^ (k + 2)) := ⟨hpk2_pos.ne'⟩
        have : NeZero (p ^ k) := ⟨hpk_pos.ne'⟩
        have hvanish :
            ∑ x ∈ (Finset.Icc (1 : ℤ) (p ^ (k + 2))).filter
                (fun x : ℤ ↦ ¬ IsCoprime x (p ^ (k + 2))),
              squareChar (p ^ (k + 2)) (x : ZMod (p ^ (k + 2))) *
                expChar ((x * m : ℝ) / p ^ (k + 2)) =
            ∑ x ∈ (Finset.Icc (1 : ℤ) (p ^ (k + 2))).filter (fun x : ℤ ↦ (p ^ 2 : ℤ) ∣ x),
              squareChar (p ^ (k + 2)) (x : ZMod (p ^ (k + 2))) *
                expChar ((x * m : ℝ) / p ^ (k + 2)) := by
          have hsub : (Finset.Icc (1 : ℤ) (p ^ (k + 2))).filter (fun x : ℤ ↦ (p ^ 2 : ℤ) ∣ x) ⊆
              (Finset.Icc (1 : ℤ) (p ^ (k + 2))).filter
                (fun x : ℤ ↦ ¬ IsCoprime x (p ^ (k + 2))) := by
            intro x hx
            rw [Finset.mem_filter] at hx ⊢
            refine ⟨hx.1, fun hc ↦ ?_⟩
            have hp_dvd_x : (p : ℤ) ∣ x :=
              dvd_trans (by exact_mod_cast dvd_pow_self p (by decide : 2 ≠ 0)) hx.2
            have hp_dvd_p : (p : ℤ) ∣ ((p : ℤ) ^ (k + 2)) :=
              dvd_pow_self (p : ℤ) (by omega : k + 2 ≠ 0)
            have h1 : (p : ℤ) ∣ 1 := (hc.isUnit_of_dvd' hp_dvd_x hp_dvd_p).dvd
            have : p ∣ 1 := Int.natCast_dvd_natCast.mp h1
            exact hp.ne_one (Nat.dvd_one.mp this)
          symm
          refine Finset.sum_subset hsub fun x hx hnot ↦ ?_
          rw [Finset.mem_filter] at hx hnot
          have hnu : ¬ IsUnit (x : ZMod (p ^ (k + 2))) := fun hu ↦
            hx.2 (by
              have hc := (ZMod.isUnit_intCast_iff_isCoprime x (p ^ (k + 2))).mp hu
              rw [Nat.cast_pow] at hc
              exact hc.symm)
          have hnsq : ¬ IsSquare (x : ZMod (p ^ (k + 2))) := fun hsq ↦ by
            apply hnot
            refine ⟨hx.1, ?_⟩
            have hdvd := prime_sq_dvd_val_of_isSquare_of_not_isUnit hp (by omega) hnu hsq
            have hxn : 0 ≤ x := by rw [Finset.mem_Icc] at hx; omega
            have hx_eq : (x : ZMod (p ^ (k + 2))).val ≡ x.toNat [MOD p ^ (k + 2)] := by
              rw [← ZMod.natCast_eq_natCast_iff, ZMod.natCast_zmod_val, ← Int.cast_natCast,
                Int.toNat_of_nonneg hxn]
            have hmod_nat : p ^ 2 ∣ p ^ (k + 2) := Nat.pow_dvd_pow p (by omega)
            have hx_dvd_nat : p ^ 2 ∣ x.toNat := by
              have hval_dvd : p ^ 2 ∣ (x : ZMod (p ^ (k + 2))).val := by
                rw [← Nat.cast_pow, Int.natCast_dvd_natCast] at hdvd
                exact hdvd
              rw [Nat.dvd_iff_mod_eq_zero] at hval_dvd ⊢
              rw [← hx_eq.of_dvd hmod_nat]
              exact hval_dvd
            have hx_dvd_int : ((p ^ 2 : ℕ) : ℤ) ∣ (x.toNat : ℤ) :=
              Int.natCast_dvd_natCast.mpr hx_dvd_nat
            rw [Nat.cast_pow, Int.toNat_of_nonneg hxn] at hx_dvd_int
            exact hx_dvd_int
          rw [squareChar_of_not_isSquare hnsq, zero_mul]
        rw [hvanish]
        have hp_zpos : (0 : ℤ) < (p : ℤ) := Int.natCast_pos.mpr hp.pos
        have hp2_pos : (0 : ℤ) < (p : ℤ) ^ 2 := by positivity
        refine Finset.sum_nbij' (fun x ↦ x / (p ^ 2 : ℤ)) (fun y ↦ y * (p ^ 2 : ℤ))
          ?_ ?_ ?_ ?_ ?_
        · intro x hx
          rw [Finset.mem_filter, Finset.mem_Icc] at hx
          obtain ⟨⟨hx1, hxk2⟩, q, rfl⟩ := hx
          rw [Finset.mem_Icc, Int.mul_ediv_cancel_left _ hp2_pos.ne']
          have hq1 : 1 ≤ q := by nlinarith
          have hqk : q ≤ (p ^ k : ℕ) := by
            have hpow : (p : ℤ) ^ 2 * (p ^ k : ℕ) = (p : ℤ) ^ (k + 2) := by
              push_cast; rw [pow_add]; ring
            nlinarith
          exact ⟨hq1, by exact_mod_cast hqk⟩
        · intro y hy
          rw [Finset.mem_Icc] at hy
          rw [Finset.mem_filter, Finset.mem_Icc]
          refine ⟨⟨by nlinarith, ?_⟩, dvd_mul_left _ _⟩
          have hpow : (p : ℤ) ^ k * (p ^ 2 : ℤ) = (p : ℤ) ^ (k + 2) := by rw [pow_add]
          nlinarith
        · intro x hx
          exact Int.ediv_mul_cancel (Finset.mem_filter.mp hx).2
        · intro y _
          exact Int.mul_ediv_cancel _ hp2_pos.ne'
        · intro x hx
          rw [Finset.mem_filter, Finset.mem_Icc] at hx
          obtain ⟨⟨hx1, hxk2⟩, q, rfl⟩ := hx
          rw [Int.mul_ediv_cancel_left _ hp2_pos.ne']
          have hsq_iff : IsSquare (((p ^ 2 : ℤ) * q : ℤ) : ZMod (p ^ (k + 2))) ↔
              IsSquare (q : ZMod (p ^ k)) := by
            let b : ZMod (p ^ k) := (q : ZMod (p ^ k))
            have hcast : (((p ^ 2 : ℤ) * q : ℤ) : ZMod (p ^ (k + 2))) =
                ((b.val * p ^ 2 : ℕ) : ZMod (p ^ (k + 2))) := by
              have hb_mod : (b.val : ℤ) ≡ q [ZMOD (p ^ k : ℕ)] := by
                rw [← ZMod.intCast_eq_intCast_iff]
                simp [b]
              obtain ⟨t, ht⟩ := Int.ModEq.dvd hb_mod.symm
              have hdv2 : ((p ^ (k + 2) : ℕ) : ℤ) ∣
                  ((b.val * p ^ 2 : ℕ) : ℤ) - (p ^ 2 : ℤ) * q := by
                refine ⟨t, ?_⟩
                rw [pow_add]
                push_cast
                rw [Nat.cast_pow] at ht
                linear_combination (p : ℤ) ^ 2 * ht
              rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, sub_eq_zero] at hdv2
              simpa [Int.cast_natCast] using hdv2.symm
            rw [hcast]
            exact isSquare_mul_sq_zmod_pow_iff hp (by omega : 2 ≤ k + 2) b
          have hsq_eq : squareChar (p ^ (k + 2)) (((p ^ 2 : ℤ) * q : ℤ) : ZMod (p ^ (k + 2))) =
              squareChar (p ^ k) (q : ZMod (p ^ k)) := by
            by_cases hq_sq : IsSquare (q : ZMod (p ^ k))
            · rw [squareChar_of_isSquare (hsq_iff.mpr hq_sq), squareChar_of_isSquare hq_sq]
            · rw [squareChar_of_not_isSquare (mt hsq_iff.mp hq_sq),
                squareChar_of_not_isSquare hq_sq]
          have hexp_eq : expChar (((((p ^ 2 : ℤ) * q : ℤ) : ℝ) * m) / (p : ℝ) ^ (k + 2)) =
              expChar ((q * m : ℝ) / (p : ℝ) ^ k) := by
            have hp_ne : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
            have hpk_ne : (p : ℝ) ^ k ≠ 0 := pow_ne_zero k hp_ne
            congr 1
            push_cast
            rw [pow_add]
            field_simp
          rw [hsq_eq, hexp_eq]
      rw [hsplit_cop, hcop_part, hnoncop_sum, ih k (by omega) hk_pos]
      rw [filter_even_range_add_two k, Finset.sum_insert (by simp [addTwoEmb_apply])]
      rw [Finset.sum_map]
      have hmap_congr :
          ∑ x ∈ (Finset.range k).filter Even,
              ∑ x_1 ∈ (Finset.Icc (1 : ℤ) (p ^ (k + 2 - addTwoEmb x))).filter
                  (fun x_1 : ℤ ↦ IsCoprime x_1 (p ^ (k + 2 - addTwoEmb x))),
                (1 + (legendreSym p x_1 : ℂ)) *
                  expChar ((x_1 * m : ℝ) / p ^ (k + 2 - addTwoEmb x)) =
            ∑ x ∈ (Finset.range k).filter Even,
              ∑ x_1 ∈ (Finset.Icc (1 : ℤ) (p ^ (k - x))).filter
                  (fun x_1 : ℤ ↦ IsCoprime x_1 (p ^ (k - x))),
                (1 + (legendreSym p x_1 : ℂ)) * expChar ((x_1 * m : ℝ) / p ^ (k - x)) := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hj_eq : k + 2 - addTwoEmb j = k - j := by rw [addTwoEmb_apply]; omega
        simp only [hj_eq]
      rw [Nat.sub_zero, hmap_congr]
      ring

/-! ### Section 4.4: Multiplicativity of Square Solution Counts -/

/-- **Multiplicativity of $S_n(b; a_1, \dots, a_k)$**: for any integers
$a_1, \dots, a_k, b$ and coprime $n, n' \in \mathbb{N}$,
$$S_{n n'}(b; a_1, \dots, a_k) = S_n(b; a_1, \dots, a_k) \cdot S_{n'}(b; a_1, \dots, a_k).$$ -/
theorem squareSolutionCount_mul_of_coprime {n n' k : ℕ} (hcop : n.Coprime n') (b : ℤ)
    (a : Fin k → ℤ) :
    squareSolutionCount (n * n') b a =
      squareSolutionCount n b a * squareSolutionCount n' b a := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  rcases Nat.eq_zero_or_pos n' with rfl | hn'
  · simp
  have hnn' : 0 < n * n' := Nat.mul_pos hn hn'
  have : NeZero n := ⟨hn.ne'⟩
  have : NeZero n' := ⟨hn'.ne'⟩
  have : NeZero (n * n') := ⟨hnn'.ne'⟩
  rw [squareSolutionCount_def, dite_eq_left hnn', squareSolutionCount_def, dite_eq_left hn,
    squareSolutionCount_def, dite_eq_left hn', ← Nat.card_prod]
  let e := ZMod.chineseRemainder hcop
  have hcast : ∀ z : ℤ, e (z : ZMod (n * n')) = ((z : ZMod n), (z : ZMod n')) := fun z ↦ by
    ext <;> simp
  have hlin_iff : ∀ x : Fin k → ZMod (n * n'),
      IsLinearCongruenceSol a b x ↔
        IsLinearCongruenceSol a b (fun i ↦ (e (x i)).1) ∧
          IsLinearCongruenceSol a b (fun i ↦ (e (x i)).2) := fun x ↦ by
    simp only [isLinearCongruenceSol_def]
    constructor
    · intro hx
      have hmap := congrArg e hx
      rw [map_sum, hcast] at hmap
      simp only [map_mul, hcast] at hmap
      exact ⟨by simpa [Prod.fst_sum] using congrArg Prod.fst hmap,
        by simpa [Prod.snd_sum] using congrArg Prod.snd hmap⟩
    · rintro ⟨h1, h2⟩
      apply e.injective
      rw [map_sum, hcast]
      ext
      · simpa [map_mul, hcast, Prod.fst_sum] using h1
      · simpa [map_mul, hcast, Prod.snd_sum] using h2
  have hsq_iff : ∀ x : Fin k → ZMod (n * n'),
      (∀ i, IsSquare (x i)) ↔
        (∀ i, IsSquare (e (x i)).1) ∧ (∀ i, IsSquare (e (x i)).2) := fun x ↦ by
    simp_rw [isSquare_ringEquiv_prod_iff e]
    exact forall_and
  refine Nat.card_congr
    { toFun := fun x ↦
        (⟨fun i ↦ (e (x.1 i)).1, ((hsq_iff x.1).mp x.2.1).1, ((hlin_iff x.1).mp x.2.2).1⟩,
         ⟨fun i ↦ (e (x.1 i)).2, ((hsq_iff x.1).mp x.2.1).2, ((hlin_iff x.1).mp x.2.2).2⟩)
      invFun := fun y ↦
        ⟨fun i ↦ e.symm (y.1.1 i, y.2.1 i),
          (hsq_iff _).mpr ⟨fun i ↦ by simpa using y.1.2.1 i, fun i ↦ by simpa using y.2.2.1 i⟩,
          (hlin_iff _).mpr ⟨by simpa [isLinearCongruenceSol_def] using y.1.2.2,
            by simpa [isLinearCongruenceSol_def] using y.2.2.2⟩⟩
      left_inv := fun x ↦ Subtype.ext (funext fun i ↦ e.symm_apply_apply (x.1 i))
      right_inv := fun y ↦
        Prod.ext (Subtype.ext (funext fun i ↦ by simp))
          (Subtype.ext (funext fun i ↦ by simp)) }

/-! ### Section 4.5: Shifted Gauss Sums of Legendre Characters Modulo Prime Powers -/

/-- Complex-valued Dirichlet character modulo a prime $p$ induced by the Legendre symbol
$\left(\frac{\cdot}{p}\right)$. -/
noncomputable def legendreDirichletChar (p : ℕ) [Fact p.Prime] : DirichletCharacter ℂ p :=
  (quadraticChar (ZMod p)).ringHomComp (Int.castRingHom ℂ)

/-- Definitional unfolding of `legendreDirichletChar`. -/
theorem legendreDirichletChar_def (p : ℕ) [Fact p.Prime] :
    legendreDirichletChar p = (quadraticChar (ZMod p)).ringHomComp (Int.castRingHom ℂ) := by
  rw [legendreDirichletChar]

/-- Evaluation of `legendreDirichletChar p` at an integer $a \in \mathbb{Z}$. -/
@[simp, grind =]
theorem legendreDirichletChar_intCast (p : ℕ) [Fact p.Prime] (a : ℤ) :
    legendreDirichletChar p a = (legendreSym p a : ℂ) := by
  rw [legendreDirichletChar_def]
  simp [legendreSym]

/-- For an odd prime $p$, `legendreDirichletChar p` is primitive modulo $p$. -/
theorem isPrimitive_legendreDirichletChar {p : ℕ} [Fact p.Prime] (hp_odd : Odd p) :
    (legendreDirichletChar p).IsPrimitive := by
  have hp : p.Prime := Fact.out
  have hne2 : ringChar (ZMod p) ≠ 2 := by
    rw [ZMod.ringChar_zmod_n]
    rcases hp_odd with ⟨k, rfl⟩
    omega
  have hne1 : legendreDirichletChar p ≠ 1 := by
    intro h1
    obtain ⟨a, ha⟩ := quadraticChar_exists_neg_one hne2
    have hval := DFunLike.congr_fun h1 a
    have ha_unit : IsUnit a := Ne.isUnit (by rintro rfl; simp at ha)
    have h_lhs : legendreDirichletChar p a = -1 := by
      rw [legendreDirichletChar_def]
      simp [ha]
    have h_rhs : (1 : DirichletCharacter ℂ p) a = 1 := MulChar.one_apply ha_unit
    rw [h_lhs, h_rhs] at hval
    norm_num at hval
  rw [DirichletCharacter.isPrimitive_def]
  rcases (Nat.dvd_prime hp).mp (legendreDirichletChar p).conductor_dvd_level with hc1 | hcp
  · exact absurd (DirichletCharacter.eq_one_iff_conductor_eq_one.mpr hc1) hne1
  · exact hcp

/-- Real Dirichlet character $\chi_{p^\ell}$ modulo $p^\ell$ induced by the Legendre symbol modulo
$p$, defaulting to the principal character when $\ell = 0$. -/
noncomputable def legendreInducedChar (p ℓ : ℕ) [Fact p.Prime] : DirichletCharacter ℂ (p ^ ℓ) :=
  if hℓ : 1 ≤ ℓ then
    DirichletCharacter.changeLevel (dvd_pow_self p (by omega : ℓ ≠ 0)) (legendreDirichletChar p)
  else 1

/-- Definitional unfolding of `legendreInducedChar`. -/
theorem legendreInducedChar_def (p ℓ : ℕ) [Fact p.Prime] :
    legendreInducedChar p ℓ =
      if hℓ : 1 ≤ ℓ then
        DirichletCharacter.changeLevel (dvd_pow_self p (by omega : ℓ ≠ 0))
          (legendreDirichletChar p)
      else 1 := by
  rw [legendreInducedChar]

/-- At $\ell = 0$, `legendreInducedChar p 0 = 1`. -/
@[simp, grind =]
theorem legendreInducedChar_zero (p : ℕ) [Fact p.Prime] :
    legendreInducedChar p 0 = 1 := by
  rw [legendreInducedChar_def, dite_eq_right (by omega)]

/-- For $\ell \ge 1$, `legendreInducedChar p ℓ` equals
`changeLevel _ (legendreDirichletChar p)`. -/
theorem legendreInducedChar_of_pos (p : ℕ) [Fact p.Prime] {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    legendreInducedChar p ℓ =
      DirichletCharacter.changeLevel (dvd_pow_self p (by omega : ℓ ≠ 0))
        (legendreDirichletChar p) := by
  rw [legendreInducedChar_def, dite_eq_left hℓ]

/-- Integer evaluation of `legendreInducedChar p ℓ` for $\ell \ge 1$:
$\chi_{p^\ell}(a) = \left(\frac{a}{p}\right)$ for all $a \in \mathbb{Z}$. -/
@[simp, grind =]
theorem legendreInducedChar_intCast (p : ℕ) [Fact p.Prime] {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (a : ℤ) :
    legendreInducedChar p ℓ a = (legendreSym p a : ℂ) := by
  have hp : p.Prime := Fact.out
  rw [legendreInducedChar_of_pos p hℓ]
  by_cases hp_dvd : (p : ℤ) ∣ a
  · have hncop : ¬ IsCoprime a (p ^ ℓ : ℕ) := fun hc ↦ by
      have hp_dvd_p : (p : ℤ) ∣ ((p ^ ℓ : ℕ) : ℤ) := by
        exact_mod_cast dvd_pow_self p (by omega : ℓ ≠ 0)
      have h1 : (p : ℤ) ∣ 1 := (hc.isUnit_of_dvd' hp_dvd hp_dvd_p).dvd
      exact hp.ne_one (Nat.dvd_one.mp (Int.natCast_dvd_natCast.mp h1))
    rw [(DirichletCharacter.apply_eq_zero_iff (R := ℂ) _ a).mpr hncop]
    have ha0 : (a : ZMod p) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd a p).mpr hp_dvd
    rw [(legendreSym.eq_zero_iff p a).mpr ha0, Int.cast_zero]
  · have hcop : IsCoprime a (p ^ ℓ : ℕ) := by
      rw [Int.isCoprime_iff_nat_coprime, Int.natAbs_natCast]
      exact (hp.coprime_iff_not_dvd.mpr fun h ↦ hp_dvd (Int.natCast_dvd.mpr h)).symm.pow_right ℓ
    rw [DirichletCharacter.changeLevel_eq_cast_of_dvd' (χ := legendreDirichletChar p)
        (dvd_pow_self p (by omega : ℓ ≠ 0)) hcop,
      legendreDirichletChar_intCast]

/-- **Gauss sum estimate for induced Legendre characters** (`gaussSum` form): for an odd prime
$p$, $\ell \ge 1$, and $m \in \mathbb{Z}$,
$$\tau_m(\chi_{p^\ell}) =
\begin{cases}
\varepsilon_p \left(\frac{m / p^{\ell-1}}{p}\right) p^{\ell - 1/2},
  & \text{if } (m, p^\ell) = p^{\ell-1}, \\
0, & \text{otherwise.}
\end{cases}$$ -/
theorem gaussSum_mulShift_legendreInducedChar {p ℓ : ℕ} [Fact p.Prime] (hp_odd : Odd p)
    (hℓ : 1 ≤ ℓ) (m : ℤ) :
    gaussSum (legendreInducedChar p ℓ) (ZMod.stdAddChar.mulShift (m : ZMod (p ^ ℓ))) =
      if Int.gcd m (p ^ ℓ) = p ^ (ℓ - 1) then
        GaussSum.oddGaussSign (p : ℤ) * (legendreSym p (m / (p ^ (ℓ - 1) : ℤ)) : ℂ) *
          ((p : ℂ) ^ (ℓ - 1 : ℕ) * (Real.sqrt p : ℂ))
      else 0 := by
  have hp : p.Prime := Fact.out
  have : NeZero (p ^ ℓ) := ⟨(pow_pos hp.pos ℓ).ne'⟩
  have : NeZero p := ⟨hp.ne_zero⟩
  set χ : DirichletCharacter ℂ (p ^ ℓ) := legendreInducedChar p ℓ
  have hprim := isPrimitive_legendreDirichletChar hp_odd
  have hcp := conductor_and_primitiveCharacter_of_changeLevel_isPrimitive hprim
    (legendreInducedChar_of_pos p hℓ)
  have hcond : χ.conductor = p := hcp.1
  have hprim_eq : ∀ a : ℤ, χ.primitiveCharacter a = (legendreSym p a : ℂ) := fun a ↦ by
    rw [hcp.2 a, legendreDirichletChar_intCast]
  have hdvd_pl : Int.gcd m (p ^ ℓ) ∣ p ^ ℓ :=
    Int.natCast_dvd_natCast.mp (Int.gcd_dvd_right m (p ^ ℓ))
  obtain ⟨s, hs_le, hs_eq⟩ := (Nat.dvd_prime_pow hp).mp hdvd_pl
  set r : ℕ := p ^ ℓ / Int.gcd m (p ^ ℓ)
  have hr_eq : r = p ^ (ℓ - s) := by
    rw [show r = p ^ ℓ / p ^ s by rw [← hs_eq]]
    exact Nat.pow_div hs_le hp.pos
  by_cases hs : s = ℓ - 1
  · have hgcd_eq : Int.gcd m (p ^ ℓ) = p ^ (ℓ - 1) := by rw [hs_eq, hs]
    have hr_p : r = p := by
      rw [hr_eq, hs, show ℓ - (ℓ - 1) = 1 by omega, pow_one]
    have hf : χ.conductor ∣ p ^ ℓ / Int.gcd m (p ^ ℓ) := by
      change χ.conductor ∣ r
      rw [hcond, hr_p]
    rw [ite_eq_left hgcd_eq, gaussSum_mulShift_stdAddChar_of_dvd χ m hf]
    have hr_div : (p ^ ℓ / Int.gcd m (p ^ ℓ)) / χ.conductor = 1 := by
      change r / χ.conductor = 1
      rw [hr_p, hcond, Nat.div_self hp.pos]
    have hgcd_comm : (Int.gcd (p ^ ℓ : ℕ) m : ℤ) = (p ^ (ℓ - 1) : ℤ) := by
      rw [Int.gcd_comm ((p ^ ℓ : ℕ) : ℤ) m, Nat.cast_pow, hgcd_eq]
      norm_cast
    have hprim_m : star (χ.primitiveCharacter ((m / (Int.gcd (p ^ ℓ : ℕ) m : ℤ) : ℤ) :
        ZMod χ.conductor)) = (legendreSym p (m / (p ^ (ℓ - 1) : ℤ)) : ℂ) := by
      rw [hgcd_comm]
      have hint : χ.primitiveCharacter ((m / (p ^ (ℓ - 1) : ℤ) : ℤ) : ZMod χ.conductor) =
          (legendreSym p (m / (p ^ (ℓ - 1) : ℤ)) : ℂ) := hprim_eq _
      rw [hint]
      simp
    have htot_div : ((p ^ ℓ).totient : ℂ) / ((p ^ ℓ / Int.gcd m (p ^ ℓ)).totient : ℂ) =
        (p : ℂ) ^ (ℓ - 1 : ℕ) := by
      change ((p ^ ℓ).totient : ℂ) / (r.totient : ℂ) = _
      rw [hr_p, Nat.totient_prime hp, Nat.totient_prime_pow hp hℓ]
      have hp_sub_ne : ((p - 1 : ℕ) : ℂ) ≠ 0 := by
        exact_mod_cast (Nat.sub_pos_of_lt hp.one_lt).ne'
      push_cast
      field_simp
    have htau : gaussSum χ.primitiveCharacter ZMod.stdAddChar =
        GaussSum.oddGaussSign (p : ℤ) * (Real.sqrt p : ℂ) := by
      have : NeZero χ.conductor := ⟨by rw [hcond]; exact hp.ne_zero⟩
      rw [← sum_Icc_mul_expChar_eq_gaussSum,
        show Finset.Icc (1 : ℤ) (χ.conductor : ℤ) = Finset.Icc (1 : ℤ) (p : ℤ) by rw [hcond]]
      have hcongr : ∑ k ∈ Finset.Icc (1 : ℤ) (p : ℤ),
            χ.primitiveCharacter k * expChar ((k : ℝ) / χ.conductor) =
          ∑ k ∈ Finset.Icc (1 : ℤ) (p : ℤ),
            legendreDirichletChar p k * expChar ((k : ℝ) / p) := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        simp only [hprim_eq, legendreDirichletChar_intCast, hcond]
      rw [hcongr, sum_Icc_mul_expChar_eq_gaussSum]
      exact gaussSum_of_real_isPrimitive_odd hp_odd hprim
        (fun a ↦ by simp)
    have hr_div' : p ^ ℓ / Int.gcd m (p ^ ℓ : ℕ) / χ.conductor = 1 := by
      simpa [Nat.cast_pow] using hr_div
    have htot_div' : ((p ^ ℓ).totient : ℂ) / ((p ^ ℓ / Int.gcd m (p ^ ℓ : ℕ)).totient : ℂ) =
        (p : ℂ) ^ (ℓ - 1 : ℕ) := by
      simpa [Nat.cast_pow] using htot_div
    rw [hr_div', Nat.cast_one, ArithmeticFunction.moebius_apply_one, Int.cast_one, map_one,
      mul_one, mul_one, hprim_m, htot_div', htau]
    ring
  · have hgcd_ne : Int.gcd m (p ^ ℓ) ≠ p ^ (ℓ - 1) := by
      rw [hs_eq]
      intro heq
      exact hs (Nat.pow_right_injective hp.two_le heq)
    rw [ite_eq_right hgcd_ne]
    by_cases hs_lt : s < ℓ - 1
    · have hf : χ.conductor ∣ r := by
        rw [hcond, hr_eq]
        exact dvd_pow_self p (by omega)
      rw [gaussSum_mulShift_stdAddChar_of_dvd χ m hf]
      have hr_div : r / χ.conductor = p ^ (ℓ - s - 1) := by
        rw [hcond, hr_eq]
        simpa [pow_one] using Nat.pow_div (by omega : 1 ≤ ℓ - s) hp.pos
      change star (χ.primitiveCharacter _) * (μ (r / χ.conductor) : ℂ) *
          χ.primitiveCharacter (r / χ.conductor) * _ * _ = 0
      rw [hr_div]
      have hp_dvd_div : p ∣ p ^ (ℓ - s - 1) := dvd_pow_self p (by omega)
      have hzero : χ.primitiveCharacter (p ^ (ℓ - s - 1) : ℕ) = 0 := by
        rw [← Int.cast_natCast (p ^ (ℓ - s - 1)), hprim_eq,
          (legendreSym.eq_zero_iff p _).mpr ?_, Int.cast_zero]
        rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
        exact Int.natCast_dvd_natCast.mpr hp_dvd_div
      rw [hzero, mul_zero, zero_mul, zero_mul]
    · have hs_eq_l : s = ℓ := by omega
      have hnf : ¬ χ.conductor ∣ p ^ ℓ / Int.gcd m (p ^ ℓ) := by
        change ¬ χ.conductor ∣ r
        rw [hcond, hr_eq, hs_eq_l, Nat.sub_self, pow_zero]
        exact hp.not_dvd_one
      exact gaussSum_mulShift_stdAddChar_eq_zero_of_not_dvd χ m hnf

/-- **Gauss sum estimate for induced Legendre characters** (exponential-sum form): for an odd
prime $p$, $\ell \ge 1$, and $m \in \mathbb{Z}$,
$$\sum_{x=1}^{p^\ell} \chi_{p^\ell}(x) e\left(\frac{mx}{p^\ell}\right) =
\begin{cases}
\varepsilon_p \left(\frac{m / p^{\ell-1}}{p}\right) p^{\ell - 1/2},
  & \text{if } (m, p^\ell) = p^{\ell-1}, \\
0, & \text{otherwise.}
\end{cases}$$ -/
theorem sum_Icc_legendreInducedChar_expChar {p ℓ : ℕ} [Fact p.Prime] (hp_odd : Odd p)
    (hℓ : 1 ≤ ℓ) (m : ℤ) :
    ∑ x ∈ Finset.Icc (1 : ℤ) (p ^ ℓ),
        legendreInducedChar p ℓ x * expChar ((m * x : ℝ) / p ^ ℓ) =
      if Int.gcd m (p ^ ℓ) = p ^ (ℓ - 1) then
        GaussSum.oddGaussSign (p : ℤ) * (legendreSym p (m / (p ^ (ℓ - 1) : ℤ)) : ℂ) *
          ((p : ℂ) ^ (ℓ - 1 : ℕ) * (Real.sqrt p : ℂ))
      else 0 := by
  have hp : p.Prime := Fact.out
  have : NeZero (p ^ ℓ) := ⟨(pow_pos hp.pos ℓ).ne'⟩
  simpa [Nat.cast_pow] using
    (sum_Icc_mul_expChar_eq_gaussSum_mulShift (legendreInducedChar p ℓ) m).trans
      (gaussSum_mulShift_legendreInducedChar hp_odd hℓ m)

end Papers.arxiv_2403_01923
