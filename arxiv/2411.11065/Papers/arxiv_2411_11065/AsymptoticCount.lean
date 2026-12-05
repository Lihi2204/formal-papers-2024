module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Karin Halupczok, Marvin Ohst, "Density
   properties of fractions with Euler's totient function", arXiv:2411.11065v1,
   https://arxiv.org/abs/2411.11065v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.Analytic.ArtinPrimitiveRoot
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius
public import Mathlib.NumberTheory.Divisors
public import Papers.arxiv_2411_11065.RadicalSet

import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Data.ZMod.Units
import Mathlib.Topology.Order.OrderClosed
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Asymptotic Growth of $R(a, b)$ and Counting Pairs with $\rho(a, b) = \infty$

This module formalizes Sections 5.3 and 5.4 of Karin Halupczok and Marvin Ohst,
*"Density Properties of Fractions with Euler's Totient Function"* (arXiv:2411.11065),
under standard Lean axioms:

* the counting function `radicalCount` for $\#\{n \in R(a, b) : n \le x\}$ and its asymptotic
  formula (`thm3_11_card_pos_and_rhoZero_pos`, `radicalCount_asymptotic`) in terms of
  $\rho_0(a, b)$ and multiplicative orders modulo $a'$;
* the pair counting function `infiniteRhoPairCount`, the multiplicative subgroup order
  `mulSubgroupOrderMod`, and the generalized Arnold sum `arnoldGeneralizedSum`;
* the trivial upper bounds (`infiniteRhoPairCount_le_sq`, `arnoldGeneralizedSum_le_sq`), the
  generalized Arnold and single-prime lower bounds (`infiniteRhoPairCount_ge_arnoldGeneralizedSum`,
  `infiniteRhoPairCount_ge_sum_orderOf`, `infiniteRhoPairCount_ge_sum_orderOf_of_prime_pow`),
  and the Möbius expansion (`sum_orderOf_coprime_eq_moebius`);
* the conditional lower bounds `infiniteRhoPairCount_ge_div_log_of_artin` and
  `infiniteRhoPairCount_ge_div_log_of_artinConjecture` assuming Artin's primitive root conjecture
  (`Nat.ArtinPrimitiveRootConjectureAt` / `Nat.ArtinPrimitiveRootConjecture`).

## Source correspondence

Corresponds to `PhiFractions_MO_KH_acceptedversion_for_Arxiv.tex`:
- Section 5.3, Theorem `\label{Thm3.11}`: `radicalCount`, `radicalCount_def`,
  `radicalCount_finite`, `thm3_11_card_pos_and_rhoZero_pos`, `radicalCount_asymptotic`
- Section 5.4, `\eqref{eq:upb}`, `\eqref{eq:verallgArn}`, `\eqref{eq:lowest}`, `\eqref{eq:ord1}`,
  `\eqref{eq:ord2}`, Question `\label{openq}`, and Artin conditional bound:
  `infiniteRhoPairCount`, `mulSubgroupOrderMod`, `arnoldGeneralizedSum`,
  `infiniteRhoPairCount_le_sq`, `infiniteRhoPairCount_ge_arnoldGeneralizedSum`,
  `infiniteRhoPairCount_ge_sum_orderOf`, `sum_orderOf_coprime_eq_moebius`,
  `infiniteRhoPairCount_ge_sum_orderOf_of_prime_pow`, `arnoldGeneralizedSum_le_sq`,
  `infiniteRhoPairCount_ge_div_log_of_artin`, `infiniteRhoPairCount_ge_div_log_of_artinConjecture`
-/

@[expose] public section

namespace Papers.arxiv_2411_11065

open UniqueFactorizationMonoid
open scoped Topology

/-! ### Local Arithmetic and Order Helpers -/

section Helpers

private lemma gcd_pos_left {a : ℕ} (ha : 0 < a) (b : ℤ) : 0 < Int.gcd a b :=
  Nat.gcd_pos_of_pos_left b.natAbs ha

private lemma div_gcd_pos' {a : ℕ} (ha : 0 < a) (b : ℤ) : 0 < a / Int.gcd a b :=
  Nat.div_pos (Nat.le_of_dvd ha (Nat.gcd_dvd_left a b.natAbs)) (gcd_pos_left ha b)

private lemma div_gcd_mul_gcd' {a : ℕ} (b : ℤ) : a / Int.gcd a b * Int.gcd a b = a :=
  Nat.div_mul_cancel (Nat.gcd_dvd_left a b.natAbs)

private lemma int_div_gcd_mul_gcd' (a : ℕ) (b : ℤ) :
    b / (Int.gcd a b : ℤ) * (Int.gcd a b : ℤ) = b :=
  Int.ediv_mul_cancel (Int.gcd_dvd_right (a : ℤ) b)

private lemma gt_neg_div_iff_reduced_pos' {a : ℕ} (ha : 0 < a) (b : ℤ) (n : ℤ) :
    -(b : ℝ) / (a : ℝ) < (n : ℝ) ↔
      0 < ((a / Int.gcd a b : ℕ) : ℤ) * n + b / (Int.gcd a b : ℤ) := by
  have ha_real : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.mpr ha
  have h1 : -(b : ℝ) / (a : ℝ) < (n : ℝ) ↔ 0 < (a : ℤ) * n + b := by
    rw [div_lt_iff₀ ha_real]
    constructor
    · intro h
      have hr : (0 : ℝ) < ((a : ℤ) * n + b : ℤ) := by push_cast; linarith
      exact_mod_cast hr
    · intro h
      have hr : (0 : ℝ) < ((a : ℤ) * n + b : ℤ) := by exact_mod_cast h
      push_cast at hr
      linarith
  rw [h1]
  have hg_pos : (0 : ℤ) < (Int.gcd a b : ℤ) := Int.natCast_pos.mpr (gcd_pos_left ha b)
  have hmul :
      (((a / Int.gcd a b : ℕ) : ℤ) * n + b / (Int.gcd a b : ℤ)) * (Int.gcd a b : ℤ) =
        (a : ℤ) * n + b := by
    have ha_eq : ((a / Int.gcd a b : ℕ) : ℤ) * (Int.gcd a b : ℤ) = (a : ℤ) := by
      exact_mod_cast div_gcd_mul_gcd' b
    linear_combination n * ha_eq + int_div_gcd_mul_gcd' a b
  constructor <;> intro h <;> nlinarith

private lemma coprime_reduced' {a : ℕ} (ha : 0 < a) (b : ℤ) :
    Nat.Coprime (a / Int.gcd a b) (b / (Int.gcd a b : ℤ)).natAbs := by
  set g := Int.gcd a b
  have hg_pos : 0 < g := gcd_pos_left ha b
  have hb_abs : (b / (g : ℤ)).natAbs * g = b.natAbs := by
    simpa [Int.natAbs_mul, Int.natAbs_natCast] using
      congrArg Int.natAbs (int_div_gcd_mul_gcd' a b)
  have hgcd_mul : Nat.gcd (a / g) (b / (g : ℤ)).natAbs * g = g := by
    rw [← Nat.gcd_mul_right, div_gcd_mul_gcd' b, hb_abs]; rfl
  exact Nat.eq_of_mul_eq_mul_right hg_pos (by simpa using hgcd_mul)

private lemma coprime_reduced_linear' {a : ℕ} (ha : 0 < a) (b : ℤ) (n : ℤ) :
    Nat.Coprime (a / Int.gcd a b)
      (((a / Int.gcd a b : ℕ) : ℤ) * n + b / (Int.gcd a b : ℤ)).natAbs := by
  set a' := a / Int.gcd a b
  set b' := b / (Int.gcd a b : ℤ)
  have hmod : (a' : ℤ) * n + b' ≡ b' [ZMOD a'] := Int.modEq_iff_dvd.mpr ⟨-n, by ring⟩
  have hgcd : Int.gcd ((a' : ℤ) * n + b') a' = Int.gcd b' a' := int_gcd_eq_of_modEq hmod
  rw [Nat.Coprime, Nat.gcd_comm]
  change Int.gcd ((a' : ℤ) * n + b') a' = 1
  rw [hgcd]
  exact (coprime_reduced' ha b).symm.gcd_eq_one

private lemma primeFactors_tauPart_radical' (a' g : ℕ) :
    (tauPart a' (UniqueFactorizationMonoid.radical g)).primeFactors =
      g.primeFactors.filter (fun p : ℕ ↦ ¬ p ∣ a') := by
  rw [tauPart_primeFactors, ← Int.radical_natAbs_eq_radical]
  simp only [Int.natAbs_natCast, Nat.primeFactors_radical, Int.natCast_dvd_natCast]

private lemma orderOf_zmod_pos {m r : ℕ} (hm : 0 < m) (hcop : r.Coprime m) :
    0 < orderOf (r : ZMod m) := by
  have : NeZero m := ⟨hm.ne'⟩
  obtain ⟨u, hu⟩ := (ZMod.isUnit_iff_coprime r m).mpr hcop
  rw [← hu, orderOf_units]
  exact orderOf_pos_iff.mpr (isOfFinOrder_of_finite u)

private lemma pow_orderOf_modEq_one' {m r : ℕ} (hm : 0 < m) :
    r ^ orderOf (r : ZMod m) ≡ 1 [MOD m] := by
  have : NeZero m := ⟨hm.ne'⟩
  have h1 : ((r ^ orderOf (r : ZMod m) : ℕ) : ZMod m) = ((1 : ℕ) : ZMod m) := by
    simp [Nat.cast_pow]
  exact (ZMod.natCast_eq_natCast_iff _ _ m).mp h1

private lemma factorization_prod_pow_of_primes {Q : Finset ℕ} (hQ : ∀ q ∈ Q, q.Prime)
    (e : ℕ → ℕ) {p : ℕ} (hp : p ∈ Q) :
    (∏ q ∈ Q, q ^ e q).factorization p = e p := by
  have hne : ∀ q ∈ Q, q ^ e q ≠ 0 := fun q hq ↦ pow_ne_zero _ (hQ q hq).ne_zero
  rw [Nat.factorization_prod hne, Finset.sum_apply', Finset.sum_eq_single p]
  · rw [(hQ p hp).factorization_pow, Finsupp.single_eq_same]
  · intro q hq hqp
    rw [(hQ q hq).factorization_pow, Finsupp.single_eq_of_ne hqp.symm]
  · intro hnot
    exact absurd hp hnot

private lemma modEq_finset_prod {ι : Type*} {s : Finset ι} {f : ι → ℕ} {m : ℕ}
    (h : ∀ i ∈ s, f i ≡ 1 [MOD m]) : ∏ i ∈ s, f i ≡ 1 [MOD m] := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Nat.ModEq.rfl]
  | insert i t hit ih =>
    rw [Finset.prod_insert hit]
    simpa [one_mul] using (h i (Finset.mem_insert_self i t)).mul
      (ih fun j hj ↦ h j (Finset.mem_insert_of_mem hj))

private lemma prod_primeFactors_eq_radical {g : ℕ} :
    ∏ q ∈ g.primeFactors, q = UniqueFactorizationMonoid.radical g := by
  have hprod_pos : 0 < ∏ q ∈ g.primeFactors, q :=
    Finset.prod_pos fun q hq ↦ (Nat.prime_of_mem_primeFactors hq).pos
  have hpf : (∏ q ∈ g.primeFactors, q).primeFactors = g.primeFactors := by
    ext p
    simp only [Nat.mem_primeFactors, ne_eq]
    constructor
    · rintro ⟨hpp, hpd, _⟩
      rcases (Prime.dvd_finsetProd_iff hpp.prime _).mp hpd with ⟨q, hq, hpq⟩
      have hpeq : p = q := (((Nat.prime_of_mem_primeFactors hq).dvd_iff_eq hpp.ne_one).mp hpq).symm
      exact hpeq ▸ Nat.mem_primeFactors.mp hq
    · intro hpg
      exact ⟨hpg.1, Finset.dvd_prod_of_mem _ (Nat.mem_primeFactors.mpr hpg), hprod_pos.ne'⟩
  have h1_dvd : UniqueFactorizationMonoid.radical g ∣ ∏ q ∈ g.primeFactors, q :=
    (Nat.radical_dvd_iff hprod_pos.ne').mpr hpf.symm.subset
  have hprod_dvd : ∀ s : Finset ℕ, (∀ q ∈ s, q.Prime ∧ q ∣ UniqueFactorizationMonoid.radical g) →
      ∏ q ∈ s, q ∣ UniqueFactorizationMonoid.radical g := by
    intro s
    induction s using Finset.induction_on with
    | empty => intro _; simp
    | insert p t hpt ih =>
      intro hst
      rw [Finset.prod_insert hpt]
      have hpp : p.Prime := (hst p (Finset.mem_insert_self p t)).1
      have hpd : p ∣ UniqueFactorizationMonoid.radical g := (hst p (Finset.mem_insert_self p t)).2
      have htd : ∏ q ∈ t, q ∣ UniqueFactorizationMonoid.radical g :=
        ih fun q hq ↦ hst q (Finset.mem_insert_of_mem hq)
      have hcop : p.Coprime (∏ q ∈ t, q) := Nat.Coprime.prod_right fun q hq ↦
        (Nat.coprime_primes hpp (hst q (Finset.mem_insert_of_mem hq)).1).mpr
          fun heq ↦ hpt (heq ▸ hq)
      exact hcop.mul_dvd_of_dvd_of_dvd hpd htd
  have h2_dvd : ∏ q ∈ g.primeFactors, q ∣ UniqueFactorizationMonoid.radical g := by
    refine hprod_dvd g.primeFactors fun q hq ↦ ⟨Nat.prime_of_mem_primeFactors hq, ?_⟩
    have hq_rad : q ∈ (UniqueFactorizationMonoid.radical g).primeFactors := by
      rwa [Nat.primeFactors_radical]
    exact Nat.dvd_of_mem_primeFactors hq_rad
  exact Nat.dvd_antisymm h2_dvd h1_dvd

private lemma abs_pow_sub_pow_le {s : ℕ} {u L M : ℝ} (hL : 1 ≤ L) (hM : 0 ≤ M)
    (hdiff : |u - L| ≤ M) :
    |u ^ s - L ^ s| ≤ M * (s : ℝ) * (1 + M) ^ s * L ^ (s - 1) := by
  cases s with
  | zero => simp
  | succ t =>
    have hL0 : 0 ≤ L := by linarith
    have hu_le : |u| ≤ (1 + M) * L := by
      have htri : |u| ≤ |u - L| + |L| := by simpa using abs_add_le (u - L) L
      rw [abs_of_nonneg hL0] at htri
      nlinarith
    have hgeom : (∑ i ∈ Finset.range (t + 1), u ^ i * L ^ (t - i)) * (u - L) =
        u ^ (t + 1) - L ^ (t + 1) := by
      simpa using geom_sum₂_mul u L (t + 1)
    rw [← hgeom, abs_mul]
    have hsum_le : |∑ i ∈ Finset.range (t + 1), u ^ i * L ^ (t - i)| ≤
        ((t + 1 : ℕ) : ℝ) * (1 + M) ^ (t + 1) * L ^ t := by
      calc
        |∑ i ∈ Finset.range (t + 1), u ^ i * L ^ (t - i)|
            ≤ ∑ i ∈ Finset.range (t + 1), |u ^ i * L ^ (t - i)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _i ∈ Finset.range (t + 1), (1 + M) ^ (t + 1) * L ^ t := by
              refine Finset.sum_le_sum fun i hi ↦ ?_
              have hi_le : i ≤ t := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
              rw [abs_mul, abs_pow, abs_pow, abs_of_nonneg hL0]
              calc
                |u| ^ i * L ^ (t - i) ≤ ((1 + M) * L) ^ i * L ^ (t - i) :=
                  mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg u) hu_le i)
                    (pow_nonneg hL0 _)
                _ = (1 + M) ^ i * (L ^ i * L ^ (t - i)) := by rw [mul_pow]; ring
                _ = (1 + M) ^ i * L ^ t := by rw [← pow_add, Nat.add_sub_of_le hi_le]
                _ ≤ (1 + M) ^ (t + 1) * L ^ t :=
                  mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by linarith) (by omega))
                    (pow_nonneg hL0 _)
        _ = ((t + 1 : ℕ) : ℝ) * (1 + M) ^ (t + 1) * L ^ t := by
              simp [Finset.sum_const, nsmul_eq_mul, mul_assoc]
    have hmul := mul_le_mul hsum_le hdiff (abs_nonneg _) (by positivity)
    simpa [Nat.succ_sub_one, mul_assoc, mul_left_comm, mul_comm] using hmul

end Helpers

/-! ### Growth of the Counting Function of $R(a, b)$ -/

section RadicalCounting

/-- The counting function $\#\{n \in R(a, b) : n \le x\}$. -/
noncomputable def radicalCount (a : ℕ) (b : ℤ) (x : ℝ) : ℕ :=
  ({n ∈ radicalSet a b | (n : ℝ) ≤ x}).ncard

/-- Unfolding identity for `radicalCount`. -/
theorem radicalCount_def (a : ℕ) (b : ℤ) (x : ℝ) :
    radicalCount a b x = ({n ∈ radicalSet a b | (n : ℝ) ≤ x}).ncard :=
  rfl

/-- For every `a`, `b`, and `x`, the truncated set `{n ∈ radicalSet a b | (n : ℝ) ≤ x}` is
finite. -/
theorem radicalCount_finite (a : ℕ) (b : ℤ) (x : ℝ) :
    ({n ∈ radicalSet a b | (n : ℝ) ≤ x}).Finite := by
  refine (Set.finite_Iic ⌊max x 0⌋₊).subset ?_
  intro n hn
  exact (Nat.le_floor_iff (le_max_right x 0)).mpr (le_trans hn.2 (le_max_left x 0))

private lemma radicalSet_val_prod {a : ℕ} (ha : 0 < a) (b : ℤ) {n : ℕ}
    (hn : n ∈ radicalSet a b) :
    let g := Int.gcd a b
    let a' := a / g
    let b' := b / (g : ℤ)
    let Q := (tauPart a' (UniqueFactorizationMonoid.radical g)).primeFactors
    let M : ℕ := ((a' : ℤ) * (n : ℤ) + b').toNat
    0 < M ∧ (M : ℤ) = (a' : ℤ) * (n : ℤ) + b' ∧ M = ∏ q ∈ Q, q ^ M.factorization q := by
  dsimp only
  set g := Int.gcd a b
  set a' := a / g
  set b' := b / (g : ℤ)
  set Q := (tauPart a' (UniqueFactorizationMonoid.radical g)).primeFactors
  set M : ℕ := ((a' : ℤ) * (n : ℤ) + b').toNat
  have hg_pos : 0 < g := gcd_pos_left ha b
  have hn_mem := mem_radicalSet_iff.mp hn
  have hM_int : 0 < (a' : ℤ) * (n : ℤ) + b' := (gt_neg_div_iff_reduced_pos' ha b n).mp hn_mem.2.1
  have hM_pos : 0 < M := Int.lt_toNat.mpr hM_int
  have hM_coe : (M : ℤ) = (a' : ℤ) * (n : ℤ) + b' := Int.toNat_of_nonneg hM_int.le
  have hM_cop : M.Coprime a' := by
    have h := (coprime_reduced_linear' ha b n).symm
    have habs : ((a' : ℤ) * (n : ℤ) + b').natAbs = M := by rw [← hM_coe, Int.natAbs_natCast]
    rwa [habs] at h
  have hM_pf : M.primeFactors ⊆ Q := by
    dsimp only [Q]
    rw [primeFactors_tauPart_radical']
    intro p hp
    have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hpg : p ∈ g.primeFactors := (Nat.radical_dvd_iff hg_pos.ne').mp hn_mem.2.2 hp
    have hpa' : ¬ p ∣ a' := fun hdvd ↦
      hpp.not_dvd_one (hM_cop.gcd_eq_one ▸ Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors hp) hdvd)
    exact Finset.mem_filter.mpr ⟨hpg, hpa'⟩
  refine ⟨hM_pos, hM_coe, ?_⟩
  rw [← Finset.prod_subset hM_pf fun q _ hqm ↦ by
    have h0 : M.factorization q = 0 :=
      Finsupp.notMem_support_iff.mp (by rwa [Nat.support_factorization])
    rw [h0, pow_zero]]
  exact (Nat.prod_factorization_pow_eq_self hM_pos.ne').symm

private lemma fiber_reduction_exists {a : ℕ} (ha : 0 < a) (b : ℤ) {n : ℕ}
    (hn : n ∈ radicalSet a b) :
    let g := Int.gcd a b
    let a' := a / g
    let b' := b / (g : ℤ)
    let Q := (tauPart a' (UniqueFactorizationMonoid.radical g)).primeFactors
    let M : ℕ := ((a' : ℤ) * (n : ℤ) + b').toNat
    let M₀ : ℕ := ∏ q ∈ Q, q ^ (M.factorization q % orderOf (q : ZMod a'))
    ∃ m ∈ baseRadicalSet a b, (a' : ℤ) * m + b' = (M₀ : ℤ) := by
  dsimp only
  set g := Int.gcd a b
  set a' := a / g
  set b' := b / (g : ℤ)
  set Q := (tauPart a' (UniqueFactorizationMonoid.radical g)).primeFactors
  set M : ℕ := ((a' : ℤ) * (n : ℤ) + b').toNat
  set M₀ : ℕ := ∏ q ∈ Q, q ^ (M.factorization q % orderOf (q : ZMod a'))
  have ha'_pos : 0 < a' := div_gcd_pos' ha b
  have hQ_eq : Q = g.primeFactors.filter (fun p : ℕ ↦ ¬ p ∣ a') :=
    primeFactors_tauPart_radical' a' g
  have hQ_prime : ∀ q ∈ Q, q.Prime := fun q hq ↦
    Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp (hQ_eq ▸ hq)).1
  have hQ_cop : ∀ q ∈ Q, q.Coprime a' := fun q hq ↦ by
    have hq' := Finset.mem_filter.mp (hQ_eq ▸ hq)
    exact (hQ_prime q hq).coprime_iff_not_dvd.mpr hq'.2
  obtain ⟨_, hM_coe, hM_prod⟩ := radicalSet_val_prod ha b hn
  change M = ∏ q ∈ Q, q ^ M.factorization q at hM_prod
  have hM_factor :
      M = M₀ * ∏ q ∈ Q,
        q ^ (orderOf (q : ZMod a') * (M.factorization q / orderOf (q : ZMod a'))) := by
    rw [← Finset.prod_mul_distrib]
    conv_lhs => rw [hM_prod]
    refine Finset.prod_congr rfl fun q _ ↦ ?_
    rw [← pow_add, add_comm, Nat.div_add_mod]
  have hprod_mod :
      ∏ q ∈ Q, q ^ (orderOf (q : ZMod a') * (M.factorization q / orderOf (q : ZMod a'))) ≡
        1 [MOD a'] :=
    modEq_finset_prod fun q _ ↦ by
      rw [pow_mul]
      simpa [one_pow] using (pow_orderOf_modEq_one' (r := q) ha'_pos).pow _
  have hM₀_mod_b' : (M₀ : ℤ) ≡ b' [ZMOD a'] := by
    have h1 : (M : ℤ) ≡ (M₀ : ℤ) [ZMOD a'] :=
      Int.natCast_modEq_iff.mpr (by
        rw [hM_factor]
        simpa [mul_one] using (Nat.ModEq.refl M₀).mul hprod_mod)
    have h2 : (M : ℤ) ≡ b' [ZMOD a'] := by rw [hM_coe, Int.modEq_iff_dvd]; exact ⟨-n, by ring⟩
    exact h1.symm.trans h2
  obtain ⟨m, hm⟩ := Int.modEq_iff_add_fac.mp hM₀_mod_b'.symm
  have hm_eq : (a' : ℤ) * m + b' = (M₀ : ℤ) := by linarith
  have hM₀_pos : 0 < M₀ := Finset.prod_pos fun q hq ↦ pow_pos (hQ_prime q hq).pos _
  refine ⟨m, ?_, hm_eq⟩
  rw [mem_baseRadicalSet_iff]
  refine ⟨(gt_neg_div_iff_reduced_pos' ha b m).mpr (by rw [hm_eq]; exact_mod_cast hM₀_pos),
    fun p hpp hpd ↦ ?_⟩
  have htoNat : (((a / g : ℕ) : ℤ) * m + b / (g : ℤ)).toNat = M₀ := by
    change ((a' : ℤ) * m + b').toNat = M₀
    rw [hm_eq, Int.toNat_natCast]
  rw [htoNat] at hpd ⊢
  rcases (Prime.dvd_finsetProd_iff hpp.prime _).mp hpd with ⟨q, hq, hpq⟩
  have hpeq : p = q := (((hQ_prime q hq).dvd_iff_eq hpp.ne_one).mp (hpp.dvd_of_dvd_pow hpq)).symm
  have hpQ : p ∈ Q := hpeq ▸ hq
  refine ⟨Nat.dvd_of_mem_primeFactors (Finset.mem_filter.mp (hQ_eq ▸ hpQ)).1, ?_⟩
  rw [factorization_prod_pow_of_primes hQ_prime _ hpQ]
  exact Nat.mod_lt _ (orderOf_zmod_pos ha'_pos (hQ_cop p hpQ))

/-- When `rho a b = ⊤`, there is at least one prime in `Q` and at least one base element in
`baseRadicalSet a b`. -/
theorem thm3_11_card_pos_and_rhoZero_pos {a : ℕ} (ha : 0 < a) (b : ℤ) (hinf : rho a b = ⊤) :
    1 ≤ (tauPart (a / Int.gcd a b)
        (UniqueFactorizationMonoid.radical (Int.gcd a b))).primeFactors.card ∧
      1 ≤ rhoZero a b := by
  set g := Int.gcd a b
  set a' := a / g
  set Q := (tauPart a' (UniqueFactorizationMonoid.radical g)).primeFactors
  have ha'_pos : 0 < a' := div_gcd_pos' ha b
  have h14 :
      rho a b = ⊤ ↔
        ¬ UniqueFactorizationMonoid.radical g ∣ a' ∧
          ∃ α : ℕ → ℕ, ((∏ q ∈ Q, q ^ α q : ℕ) : ℤ) ≡ b / (g : ℤ) [ZMOD a'] :=
    (rho_eq_top_tfae ha b).out 1 4
  have hndvd : ¬ UniqueFactorizationMonoid.radical g ∣ a' := (h14.mp hinf).1
  have hcard : 1 ≤ Q.card := by
    rw [Nat.radical_dvd_iff ha'_pos.ne', Finset.not_subset] at hndvd
    obtain ⟨p, hpg, hpa'⟩ := hndvd
    have hpp : p.Prime := Nat.prime_of_mem_primeFactors hpg
    have hpQ : p ∈ Q := by
      dsimp only [Q]
      rw [primeFactors_tauPart_radical', Finset.mem_filter]
      exact ⟨hpg, fun h ↦ hpa' (Nat.mem_primeFactors.mpr ⟨hpp, h, ha'_pos.ne'⟩)⟩
    exact Finset.card_pos.mpr ⟨p, hpQ⟩
  have hinf_set : (radicalSet a b).Infinite := by
    by_contra hfin
    have hlt : (radicalSet a b).encard < ⊤ := (Set.not_infinite.mp hfin).encard_lt_top
    rw [← rho_def, hinf] at hlt
    exact lt_irrefl ⊤ hlt
  obtain ⟨n, hn⟩ := hinf_set.nonempty
  obtain ⟨m, hm, _⟩ := fiber_reduction_exists ha b hn
  refine ⟨hcard, ?_⟩
  rw [rhoZero_def]
  exact (Set.ncard_pos (baseRadicalSet_finite ha b)).mpr ⟨m, hm⟩

private lemma baseRadicalSet_factorization_lt {a : ℕ} (ha : 0 < a) (b : ℤ) {m : ℤ}
    (hm : m ∈ baseRadicalSet a b) :
    let g := Int.gcd a b
    let a' := a / g
    let b' := b / (g : ℤ)
    let Q := (tauPart a' (UniqueFactorizationMonoid.radical g)).primeFactors
    let M₀ : ℕ := ((a' : ℤ) * m + b').toNat
    0 < M₀ ∧ (M₀ : ℤ) = (a' : ℤ) * m + b' ∧ M₀.primeFactors ⊆ Q ∧
      ∀ q ∈ Q, M₀.factorization q < orderOf (q : ZMod a') := by
  dsimp only
  set g := Int.gcd a b
  set a' := a / g
  set b' := b / (g : ℤ)
  set Q := (tauPart a' (UniqueFactorizationMonoid.radical g)).primeFactors
  set M₀ : ℕ := ((a' : ℤ) * m + b').toNat
  have hg_pos : 0 < g := gcd_pos_left ha b
  have ha'_pos : 0 < a' := div_gcd_pos' ha b
  have hQ_eq : Q = g.primeFactors.filter (fun p : ℕ ↦ ¬ p ∣ a') :=
    primeFactors_tauPart_radical' a' g
  have hm_mem := mem_baseRadicalSet_iff.mp hm
  have hM₀_int : 0 < (a' : ℤ) * m + b' := (gt_neg_div_iff_reduced_pos' ha b m).mp hm_mem.1
  have hM₀_pos : 0 < M₀ := Int.lt_toNat.mpr hM₀_int
  have hM₀_coe : (M₀ : ℤ) = (a' : ℤ) * m + b' := Int.toNat_of_nonneg hM₀_int.le
  have hM₀_cop : M₀.Coprime a' := by
    have h := (coprime_reduced_linear' ha b m).symm
    have habs : ((a' : ℤ) * m + b').natAbs = M₀ := by rw [← hM₀_coe, Int.natAbs_natCast]
    rwa [habs] at h
  have hpf : M₀.primeFactors ⊆ Q := by
    rw [hQ_eq]
    intro p hp
    have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hpd : p ∣ M₀ := Nat.dvd_of_mem_primeFactors hp
    exact Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hpp, (hm_mem.2 p hpp hpd).1, hg_pos.ne'⟩,
      fun hdvd ↦ hpp.not_dvd_one (hM₀_cop.gcd_eq_one ▸ Nat.dvd_gcd hpd hdvd)⟩
  refine ⟨hM₀_pos, hM₀_coe, hpf, fun q hq ↦ ?_⟩
  have hq' := Finset.mem_filter.mp (hQ_eq ▸ hq)
  have hqp : q.Prime := Nat.prime_of_mem_primeFactors hq'.1
  by_cases hqd : q ∣ M₀
  · exact (hm_mem.2 q hqp hqd).2
  · rw [Nat.factorization_eq_zero_of_not_dvd hqd]
    exact orderOf_zmod_pos ha'_pos (hqp.coprime_iff_not_dvd.mpr hq'.2)

/-- Asymptotic formula for `#\{n ∈ radicalSet a b | n ≤ x\}` when `rho a b = ⊤`. -/
theorem radicalCount_asymptotic {a : ℕ} (ha : 0 < a) (b : ℤ) (hinf : rho a b = ⊤) :
    let g := Int.gcd a b
    let a' := a / g
    let Q := (tauPart a' (UniqueFactorizationMonoid.radical g)).primeFactors
    let s := Q.card
    (fun x : ℝ ↦
      (radicalCount a b x : ℝ) -
        ((rhoZero a b : ℝ) /
          ((s.factorial : ℝ) * ∏ q ∈ Q, Real.log ((q : ℝ) ^ orderOf (q : ZMod a')))) *
          (Real.log x) ^ s) =O[Filter.atTop]
      (fun x : ℝ ↦ (Real.log x) ^ (s - 1)) := by
  classical
  dsimp only
  set g := Int.gcd a b
  set a' := a / g
  set b' := b / (g : ℤ)
  set Q := (tauPart a' (UniqueFactorizationMonoid.radical g)).primeFactors
  set s := Q.card
  have hg_pos : 0 < g := gcd_pos_left ha b
  have ha'_pos : 0 < a' := div_gcd_pos' ha b
  have ha'_real : (0 : ℝ) < (a' : ℝ) := Nat.cast_pos.mpr ha'_pos
  have hQ_eq : Q = g.primeFactors.filter (fun p : ℕ ↦ ¬ p ∣ a') :=
    primeFactors_tauPart_radical' a' g
  have hQ_prime : ∀ q ∈ Q, q.Prime := fun q hq ↦
    Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp (hQ_eq ▸ hq)).1
  have hQ_cop : ∀ q ∈ Q, q.Coprime a' := fun q hq ↦ by
    have hq' := Finset.mem_filter.mp (hQ_eq ▸ hq)
    exact (hQ_prime q hq).coprime_iff_not_dvd.mpr hq'.2
  have hs_pos : 1 ≤ s := (thm3_11_card_pos_and_rhoZero_pos ha b hinf).1
  let eQ : Q ≃ Fin s := Q.equivFin
  let qOf : Fin s → ℕ := fun i ↦ (eQ.symm i : ℕ)
  let kOf : Fin s → ℕ := fun i ↦ orderOf (qOf i : ZMod a')
  let aVec : Fin s → ℝ := fun i ↦ Real.log ((qOf i : ℝ) ^ kOf i)
  have hqOf_mem : ∀ i : Fin s, qOf i ∈ Q := fun i ↦ (eQ.symm i).2
  have hqOf_prime : ∀ i : Fin s, (qOf i).Prime := fun i ↦ hQ_prime (qOf i) (hqOf_mem i)
  have hkOf_pos : ∀ i : Fin s, 0 < kOf i := fun i ↦
    orderOf_zmod_pos ha'_pos (hQ_cop (qOf i) (hqOf_mem i))
  have haVec_pos : ∀ i : Fin s, 0 < aVec i := fun i ↦ by
    refine Real.log_pos ?_
    have hq2 : (2 : ℝ) ≤ (qOf i : ℝ) := by exact_mod_cast (hqOf_prime i).two_le
    have hpow : (2 : ℝ) ≤ (qOf i : ℝ) ^ kOf i :=
      le_trans (by linarith : (2 : ℝ) ≤ (qOf i : ℝ) ^ 1)
        (pow_le_pow_right₀ (by linarith) (hkOf_pos i))
    linarith
  have hprod_aVec :
      ∏ i : Fin s, aVec i = ∏ q ∈ Q, Real.log ((q : ℝ) ^ orderOf (q : ZMod a')) := by
    rw [Fintype.prod_equiv eQ.symm _ (fun q : Q ↦ Real.log (((q : ℕ) : ℝ) ^
      orderOf ((q : ℕ) : ZMod a'))) fun _ ↦ rfl, ← Finset.prod_coe_sort Q]
  set P : ℝ := (s.factorial : ℝ) * ∏ q ∈ Q, Real.log ((q : ℝ) ^ orderOf (q : ZMod a'))
  have hP_pos : 0 < P := mul_pos (Nat.cast_pos.mpr (Nat.factorial_pos s))
    (hprod_aVec ▸ Finset.prod_pos fun i _ ↦ haVec_pos i)
  have hinv_P : ((s.factorial : ℝ)⁻¹ * ∏ i : Fin s, (aVec i)⁻¹) = P⁻¹ := by
    rw [Finset.prod_inv_distrib, hprod_aVec, ← mul_inv]
  let M₀Of : ℤ → ℕ := fun m ↦ ((a' : ℤ) * m + b').toNat
  let prodH : (Fin s → ℕ) → ℕ := fun h ↦ ∏ i : Fin s, (qOf i ^ kOf i) ^ h i
  have hprodH_eq_Q :
      ∀ h : Fin s → ℕ,
        prodH h = ∏ q ∈ Q, q ^ (orderOf (q : ZMod a') *
          (if hq : q ∈ Q then h (eQ ⟨q, hq⟩) else 0)) := fun h ↦ by
    have h1 : prodH h = ∏ q : Q, ((q : ℕ) ^ orderOf ((q : ℕ) : ZMod a')) ^ h (eQ q) :=
      Fintype.prod_equiv eQ.symm _ _ fun i ↦ by simp [qOf, kOf]
    rw [h1, ← Finset.prod_coe_sort Q]
    exact Finset.prod_congr rfl fun q hq ↦ by simp [← pow_mul]
  have hprodH_pos : ∀ h : Fin s → ℕ, 0 < prodH h := fun h ↦
    Finset.prod_pos fun i _ ↦ pow_pos (pow_pos (hqOf_prime i).pos _) _
  have hprodH_mod : ∀ h : Fin s → ℕ, prodH h ≡ 1 [MOD a'] := fun h ↦
    modEq_finset_prod fun i _ ↦ by
      simpa [one_pow] using (pow_orderOf_modEq_one' (r := qOf i) ha'_pos).pow (h i)
  have hprodH_log :
      ∀ h : Fin s → ℕ, Real.log (prodH h : ℝ) = ∑ i : Fin s, (h i : ℝ) * aVec i := fun h ↦ by
    have hcast : (prodH h : ℝ) = ∏ i : Fin s, ((qOf i : ℝ) ^ kOf i) ^ h i := by simp [prodH]
    rw [hcast, Real.log_prod fun i _ ↦
      pow_ne_zero _ (pow_ne_zero _ (Nat.cast_ne_zero.mpr (hqOf_prime i).ne_zero))]
    exact Finset.sum_congr rfl fun i _ ↦ Real.log_pow _ _
  let fiberBase : ℕ → ℤ := fun n ↦
    let M : ℕ := ((a' : ℤ) * (n : ℤ) + b').toNat
    let M₀ : ℕ := ∏ q ∈ Q, q ^ (M.factorization q % orderOf (q : ZMod a'))
    ((M₀ : ℤ) - b') / (a' : ℤ)
  have hfiberBase_spec :
      ∀ n ∈ radicalSet a b,
        fiberBase n ∈ baseRadicalSet a b ∧
          (a' : ℤ) * fiberBase n + b' =
            (∏ q ∈ Q, q ^ ((((a' : ℤ) * (n : ℤ) + b').toNat).factorization q %
              orderOf (q : ZMod a')) : ℕ) := fun n hn ↦ by
    obtain ⟨m, hm, hmeq⟩ := fiber_reduction_exists ha b hn
    have hfb : fiberBase n = m := by
      dsimp only [fiberBase]
      have hsub : ((∏ q ∈ Q, q ^ ((((a' : ℤ) * (n : ℤ) + b').toNat).factorization q %
          orderOf (q : ZMod a')) : ℕ) : ℤ) - b' = (a' : ℤ) * m := by
        change (a' : ℤ) * m + b' = _ at hmeq
        linarith
      rw [hsub, Int.mul_ediv_cancel_left m (Int.natCast_ne_zero.mpr ha'_pos.ne')]
    rw [hfb]
    exact ⟨hm, hmeq⟩
  let R₀Fin : Finset ℤ := (baseRadicalSet_finite ha b).toFinset
  have hR₀_card : (R₀Fin.card : ℝ) = (rhoZero a b : ℝ) := by
    rw [rhoZero_def, Set.ncard_eq_toFinset_card _ (baseRadicalSet_finite ha b)]
  let fiberSet : ℤ → ℝ → Set ℕ := fun m x ↦
    {n ∈ radicalSet a b | (n : ℝ) ≤ x ∧ fiberBase n = m}
  have hcount_eq_sum : ∀ x : ℝ, (radicalCount a b x : ℝ) =
      ∑ m ∈ R₀Fin, ((fiberSet m x).ncard : ℝ) := fun x ↦ by
    have hfin_all : ({n ∈ radicalSet a b | (n : ℝ) ≤ x}).Finite := radicalCount_finite a b x
    have hpart : {n ∈ radicalSet a b | (n : ℝ) ≤ x} = ⋃ m ∈ R₀Fin, fiberSet m x := by
      ext n
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion, fiberSet, R₀Fin, Set.Finite.mem_toFinset]
      exact ⟨fun ⟨hn, hnx⟩ ↦ ⟨fiberBase n, (hfiberBase_spec n hn).1, hn, hnx, rfl⟩,
        fun ⟨_, _, hn, hnx, _⟩ ↦ ⟨hn, hnx⟩⟩
    have hfin_m : ∀ m ∈ R₀Fin, (fiberSet m x).Finite := fun m _ ↦
      hfin_all.subset fun _ hn ↦ ⟨hn.1, hn.2.1⟩
    rw [radicalCount_def, hpart]
    have hcard_nat : (⋃ m ∈ R₀Fin, fiberSet m x).ncard = ∑ m ∈ R₀Fin, (fiberSet m x).ncard := by
      have h1 : (⋃ m ∈ R₀Fin, fiberSet m x).Finite :=
        R₀Fin.finite_toSet.biUnion fun m hm ↦ hfin_m m hm
      rw [Set.ncard_eq_toFinset_card _ h1]
      have htoFin : h1.toFinset = R₀Fin.attach.biUnion fun m ↦ (hfin_m m.1 m.2).toFinset := by
        ext n
        simp only [Set.Finite.mem_toFinset, Set.mem_iUnion, Finset.mem_biUnion,
          Finset.mem_attach, true_and, Subtype.exists]
      rw [htoFin, Finset.card_biUnion]
      · rw [← Finset.sum_attach R₀Fin]
        exact Finset.sum_congr rfl fun m _ ↦ (Set.ncard_eq_toFinset_card _ (hfin_m m.1 m.2)).symm
      · intro m₁ _ m₂ _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro n hn₁ hn₂
        rw [Set.Finite.mem_toFinset] at hn₁ hn₂
        exact hne (Subtype.ext (hn₁.2.2.symm.trans hn₂.2.2))
    exact_mod_cast hcard_nat
  have hfiber_asymp :
      ∀ m ∈ R₀Fin, ∃ C ≥ (0 : ℝ), ∃ X : ℝ, ∀ x ≥ X,
        |((fiberSet m x).ncard : ℝ) - (Real.log x) ^ s / P| ≤ C * (Real.log x) ^ (s - 1) := by
    intro m hm_fin
    have hm : m ∈ baseRadicalSet a b := (Set.Finite.mem_toFinset _).mp hm_fin
    obtain ⟨hM₀_pos, hM₀_coe, hM₀_pf, hM₀_lt⟩ := baseRadicalSet_factorization_lt ha b hm
    set M₀ : ℕ := M₀Of m
    change 0 < M₀ at hM₀_pos
    change (M₀ : ℤ) = (a' : ℤ) * m + b' at hM₀_coe
    change M₀.primeFactors ⊆ Q at hM₀_pf
    change ∀ q ∈ Q, M₀.factorization q < orderOf (q : ZMod a') at hM₀_lt
    have hM₀_real : (0 : ℝ) < (M₀ : ℝ) := Nat.cast_pos.mpr hM₀_pos
    let excl : Set (Fin s → ℕ) := {h : Fin s → ℕ | ((M₀ * prodH h : ℕ) : ℤ) ≤ b'}
    have hexcl_fin : excl.Finite := by
      refine (simplexLatticeSet_finite haVec_pos
        (Real.log (max 1 ((b' : ℝ) / (M₀ : ℝ))))).subset ?_
      intro h hh
      rw [mem_simplexLatticeSet_iff, ← hprodH_log]
      have h1 : (M₀ : ℝ) * (prodH h : ℝ) ≤ (b' : ℝ) := by exact_mod_cast hh
      exact Real.log_le_log (Nat.cast_pos.mpr (hprodH_pos h))
        (le_trans ((le_div_iff₀' hM₀_real).mpr h1) (le_max_right _ _))
    let zOf : ℝ → ℝ := fun x ↦ Real.log (((a' : ℝ) * x + (b' : ℝ)) / (M₀ : ℝ))
    have hfiber_bij :
        ∀ x : ℝ, 0 < (a' : ℝ) * x + (b' : ℝ) →
          (fiberSet m x).ncard = (simplexLatticeSet s aVec (zOf x) \ excl).ncard :=
      fun x hx_pos ↦ by
      let φ : (Fin s → ℕ) → ℕ := fun h ↦ (((M₀ * prodH h : ℕ) : ℤ) - b').toNat / a'
      let ψ : ℕ → (Fin s → ℕ) := fun n i ↦
        (((a' : ℤ) * (n : ℤ) + b').toNat).factorization (qOf i) / kOf i
      have hdiv_M : ∀ h : Fin s → ℕ, (a' : ℤ) ∣ ((M₀ * prodH h : ℕ) : ℤ) - b' := fun h ↦ by
        have h1 : ((M₀ * prodH h : ℕ) : ℤ) ≡ (M₀ : ℤ) [ZMOD a'] :=
          Int.natCast_modEq_iff.mpr
            (by simpa [mul_one] using (Nat.ModEq.refl M₀).mul (hprodH_mod h))
        have h2 : (M₀ : ℤ) ≡ b' [ZMOD a'] := by rw [hM₀_coe, Int.modEq_iff_dvd]; exact ⟨-m, by ring⟩
        exact Int.modEq_iff_dvd.mp (h1.trans h2).symm
      have hφ_eq : ∀ h : Fin s → ℕ, h ∉ excl →
          0 < φ h ∧ (a' : ℤ) * (φ h : ℤ) + b' = ((M₀ * prodH h : ℕ) : ℤ) := fun h hne ↦ by
        have hsub_pos : 0 < ((M₀ * prodH h : ℕ) : ℤ) - b' := by
          change ¬ ((M₀ * prodH h : ℕ) : ℤ) ≤ b' at hne
          omega
        have hsub_coe : ((((M₀ * prodH h : ℕ) : ℤ) - b').toNat : ℤ) =
            ((M₀ * prodH h : ℕ) : ℤ) - b' := Int.toNat_of_nonneg hsub_pos.le
        have hdvd_nat : a' ∣ (((M₀ * prodH h : ℕ) : ℤ) - b').toNat :=
          Int.natCast_dvd_natCast.mp (hsub_coe.symm ▸ hdiv_M h)
        have hmul_nat : a' * φ h = (((M₀ * prodH h : ℕ) : ℤ) - b').toNat :=
          Nat.mul_div_cancel' hdvd_nat
        have hmul_int : (a' : ℤ) * (φ h : ℤ) = ((M₀ * prodH h : ℕ) : ℤ) - b' := by
          rw [← hsub_coe]; exact_mod_cast hmul_nat
        exact ⟨Nat.pos_of_mul_pos_left (hmul_nat.symm ▸ Int.lt_toNat.mpr hsub_pos), by linarith⟩
      have hM_decomp : ∀ n ∈ fiberSet m x,
          let M : ℕ := ((a' : ℤ) * (n : ℤ) + b').toNat
          (M : ℤ) = (a' : ℤ) * (n : ℤ) + b' ∧ M = M₀ * prodH (ψ n) := by
        rintro n ⟨hn_R, _, hfb⟩
        dsimp only
        obtain ⟨_, hM_coe, hM_prod⟩ := radicalSet_val_prod ha b hn_R
        refine ⟨hM_coe, ?_⟩
        set M : ℕ := ((a' : ℤ) * (n : ℤ) + b').toNat
        change M = ∏ q ∈ Q, q ^ M.factorization q at hM_prod
        have hM₀_eq_prod : M₀ = ∏ q ∈ Q, q ^ (M.factorization q % orderOf (q : ZMod a')) := by
          have hspec := (hfiberBase_spec n hn_R).2
          rw [hfb] at hspec
          exact_mod_cast hM₀_coe.trans hspec
        rw [hM₀_eq_prod, hprodH_eq_Q (ψ n), ← Finset.prod_mul_distrib]
        conv_lhs => rw [hM_prod]
        refine Finset.prod_congr rfl fun q hq ↦ ?_
        have hψq : (if hq' : q ∈ Q then ψ n (eQ ⟨q, hq'⟩) else 0) =
            M.factorization q / orderOf (q : ZMod a') := by simp [hq, ψ, qOf, kOf]; rfl
        rw [hψq, ← pow_add, add_comm, Nat.div_add_mod]
      have hφ_maps : Set.MapsTo φ (simplexLatticeSet s aVec (zOf x) \ excl) (fiberSet m x) := by
        rintro h ⟨hsimp, hne⟩
        obtain ⟨hφ_pos, hlin⟩ := hφ_eq h hne
        have hval_pos : 0 < (a' : ℤ) * (φ h : ℤ) + b' := by
          rw [hlin]; exact_mod_cast Nat.mul_pos hM₀_pos (hprodH_pos h)
        have htoNat : ((a' : ℤ) * (φ h : ℤ) + b').toNat = M₀ * prodH h := by
          rw [hlin, Int.toNat_natCast]
        have hrad : UniqueFactorizationMonoid.radical (M₀ * prodH h) ∣ g := by
          rw [Nat.radical_dvd_iff hg_pos.ne']
          intro p hp
          have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
          rcases hpp.dvd_mul.mp (Nat.dvd_of_mem_primeFactors hp) with hpm | hph
          · exact (Finset.mem_filter.mp (hQ_eq ▸ hM₀_pf
              (Nat.mem_primeFactors.mpr ⟨hpp, hpm, hM₀_pos.ne'⟩))).1
          · rcases (Prime.dvd_finsetProd_iff hpp.prime _).mp hph with ⟨i, _, hpi⟩
            have hpeq : p = qOf i := (((hqOf_prime i).dvd_iff_eq hpp.ne_one).mp
              (hpp.dvd_of_dvd_pow (hpp.dvd_of_dvd_pow hpi))).symm
            exact (Finset.mem_filter.mp (hQ_eq ▸ hpeq ▸ hqOf_mem i)).1
        have hmem_R : φ h ∈ radicalSet a b := by
          rw [mem_radicalSet_iff]
          refine ⟨hφ_pos, (gt_neg_div_iff_reduced_pos' ha b (φ h)).mpr hval_pos, ?_⟩
          change UniqueFactorizationMonoid.radical ((a' : ℤ) * (φ h : ℤ) + b').toNat ∣ g
          rwa [htoNat]
        have hle_x : (φ h : ℝ) ≤ x := by
          rw [mem_simplexLatticeSet_iff, ← hprodH_log] at hsimp
          have hle_div := (Real.log_le_log_iff (Nat.cast_pos.mpr (hprodH_pos h))
            (div_pos hx_pos hM₀_real)).mp hsimp
          have hmul_le := (le_div_iff₀' hM₀_real).mp hle_div
          have hlin_real : (a' : ℝ) * (φ h : ℝ) + (b' : ℝ) = (M₀ : ℝ) * (prodH h : ℝ) := by
            exact_mod_cast hlin
          nlinarith
        have hfb_eq : fiberBase (φ h) = m := by
          dsimp only [fiberBase]
          have hprod_red :
              ∏ q ∈ Q, q ^ (((a' : ℤ) * (φ h : ℤ) + b').toNat.factorization q %
                orderOf (q : ZMod a')) = M₀ := by
            rw [htoNat]
            have hcongr :
                ∏ q ∈ Q, q ^ ((M₀ * prodH h).factorization q % orderOf (q : ZMod a')) =
                  ∏ q ∈ Q, q ^ M₀.factorization q := by
              refine Finset.prod_congr rfl fun q hq ↦ ?_
              rw [Nat.factorization_mul hM₀_pos.ne' (hprodH_pos h).ne', Finsupp.add_apply,
                hprodH_eq_Q h, factorization_prod_pow_of_primes hQ_prime _ hq,
                Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hM₀_lt q hq)]
            rw [hcongr, ← Finset.prod_subset hM₀_pf fun q _ hqm ↦ by
              have h0 : M₀.factorization q = 0 :=
                Finsupp.notMem_support_iff.mp (by rwa [Nat.support_factorization])
              rw [h0, pow_zero]]
            exact Nat.prod_factorization_pow_eq_self hM₀_pos.ne'
          rw [hprod_red, hM₀_coe, show (a' : ℤ) * m + b' - b' = (a' : ℤ) * m by ring,
            Int.mul_ediv_cancel_left m (Int.natCast_ne_zero.mpr ha'_pos.ne')]
        exact ⟨hmem_R, hle_x, hfb_eq⟩
      have hψ_maps : Set.MapsTo ψ (fiberSet m x) (simplexLatticeSet s aVec (zOf x) \ excl) := by
        intro n hn_f
        obtain ⟨hM_coe, hM_eq⟩ := hM_decomp n hn_f
        constructor
        · rw [mem_simplexLatticeSet_iff, ← hprodH_log]
          have hlin : ((((a' : ℤ) * (n : ℤ) + b').toNat : ℕ) : ℝ) =
              (a' : ℝ) * (n : ℝ) + (b' : ℝ) := by exact_mod_cast hM_coe
          have hcast : ((((a' : ℤ) * (n : ℤ) + b').toNat : ℕ) : ℝ) =
              (M₀ : ℝ) * (prodH (ψ n) : ℝ) := by exact_mod_cast hM_eq
          have hprod_le : (prodH (ψ n) : ℝ) ≤ ((a' : ℝ) * x + (b' : ℝ)) / (M₀ : ℝ) :=
            (le_div_iff₀' hM₀_real).mpr (by have := hn_f.2.1; nlinarith)
          exact (Real.log_le_log_iff (Nat.cast_pos.mpr (hprodH_pos _))
            (div_pos hx_pos hM₀_real)).mpr hprod_le
        · intro hex
          have hle : (((a' : ℤ) * (n : ℤ) + b').toNat : ℤ) ≤ b' := by
            change ((M₀ * prodH (ψ n) : ℕ) : ℤ) ≤ b' at hex
            rwa [← hM_eq] at hex
          have hnpos : (0 : ℤ) < (n : ℤ) := Int.natCast_pos.mpr (mem_radicalSet_iff.mp hn_f.1).1
          nlinarith
      have hleft_inv : Set.LeftInvOn ψ φ (simplexLatticeSet s aVec (zOf x) \ excl) := by
        rintro h ⟨_, hne⟩
        obtain ⟨_, hlin⟩ := hφ_eq h hne
        funext i
        dsimp only [ψ]
        rw [hlin, Int.toNat_natCast, Nat.factorization_mul hM₀_pos.ne' (hprodH_pos h).ne',
          Finsupp.add_apply, hprodH_eq_Q h,
          factorization_prod_pow_of_primes hQ_prime _ (hqOf_mem i)]
        have hi_eq : (if hq : qOf i ∈ Q then h (eQ ⟨qOf i, hq⟩) else 0) = h i := by
          have : (⟨qOf i, hqOf_mem i⟩ : Q) = eQ.symm i := Subtype.ext rfl
          simp [hqOf_mem i, this]
        rw [hi_eq]
        change (M₀.factorization (qOf i) + kOf i * h i) / kOf i = h i
        rw [Nat.add_mul_div_left _ _ (hkOf_pos i),
          Nat.div_eq_of_lt (hM₀_lt (qOf i) (hqOf_mem i)), zero_add]
      have hright_inv : Set.RightInvOn ψ φ (fiberSet m x) := by
        intro n hn_f
        obtain ⟨hM_coe, hM_eq⟩ := hM_decomp n hn_f
        dsimp only [φ]
        rw [← hM_eq, hM_coe, show (a' : ℤ) * (n : ℤ) + b' - b' = ((a' * n : ℕ) : ℤ) by
          push_cast; ring, Int.toNat_natCast, Nat.mul_div_cancel_left n ha'_pos]
      have hfin_dom : (simplexLatticeSet s aVec (zOf x) \ excl).Finite :=
        (simplexLatticeSet_finite haVec_pos (zOf x)).sdiff
      have hfin_cod : (fiberSet m x).Finite :=
        (radicalCount_finite a b x).subset fun _ hn ↦ ⟨hn.1, hn.2.1⟩
      rw [Set.ncard_eq_toFinset_card _ hfin_cod, Set.ncard_eq_toFinset_card _ hfin_dom]
      refine (Finset.card_bij (fun h _ ↦ φ h) ?_ ?_ ?_).symm
      · intro h hh
        exact (Set.Finite.mem_toFinset hfin_cod).mpr
          (hφ_maps ((Set.Finite.mem_toFinset hfin_dom).mp hh))
      · intro h₁ hh₁ h₂ hh₂ heq
        exact hleft_inv.injOn ((Set.Finite.mem_toFinset hfin_dom).mp hh₁)
          ((Set.Finite.mem_toFinset hfin_dom).mp hh₂) heq
      · intro n hn
        have hn' := (Set.Finite.mem_toFinset hfin_cod).mp hn
        exact ⟨ψ n, (Set.Finite.mem_toFinset hfin_dom).mpr (hψ_maps hn'), hright_inv hn'⟩
    set A : ℝ := ∑ i : Fin s, aVec i
    have hA_nonneg : 0 ≤ A := Finset.sum_nonneg fun i _ ↦ (haVec_pos i).le
    set K : ℝ := max |Real.log ((a' : ℝ) / (2 * (M₀ : ℝ)))|
      |Real.log (((a' : ℝ) + 1) / (M₀ : ℝ))|
    have hK_nonneg : 0 ≤ K := le_trans (abs_nonneg _) (le_max_left _ _)
    set M_err : ℝ := K + A
    have hMerr_nonneg : 0 ≤ M_err := add_nonneg hK_nonneg hA_nonneg
    set C_pow : ℝ := M_err * (s : ℝ) * (1 + M_err) ^ s / P
    set C_m : ℝ := C_pow + (excl.ncard : ℝ)
    set X₀ : ℝ := max (max (2 * |(b' : ℝ)| + 1) (Real.exp (K + 1))) (Real.exp 1)
    refine ⟨C_m, by positivity, X₀, fun x hx ↦ ?_⟩
    have hx_b : 2 * |(b' : ℝ)| + 1 ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx
    have hx_eK : Real.exp (K + 1) ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hx
    have hx_e1 : Real.exp 1 ≤ x := le_trans (le_max_right _ _) hx
    have hx_pos : 0 < x := lt_of_lt_of_le (Real.exp_pos 1) hx_e1
    have hL_ge1 : 1 ≤ Real.log x := by
      rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) hx_e1
    have hL_geK : K + 1 ≤ Real.log x := by
      rw [← Real.log_exp (K + 1)]; exact Real.log_le_log (Real.exp_pos _) hx_eK
    have ha'1 : (1 : ℝ) ≤ (a' : ℝ) := by exact_mod_cast ha'_pos
    have hdiv_bound_lo : (a' : ℝ) / 2 ≤ (a' : ℝ) + (b' : ℝ) / x := by
      have hbx : |(b' : ℝ)| / x ≤ 1 / 2 := (div_le_iff₀ hx_pos).mpr (by linarith)
      have hneg : -(|(b' : ℝ)| / x) ≤ (b' : ℝ) / x := by
        rw [← neg_div]; exact div_le_div_of_nonneg_right (neg_abs_le _) hx_pos.le
      linarith
    have hdiv_bound_hi : (a' : ℝ) + (b' : ℝ) / x ≤ (a' : ℝ) + 1 := by
      have hbx : (b' : ℝ) / x ≤ 1 :=
        (div_le_iff₀ hx_pos).mpr (by have := le_abs_self (b' : ℝ); linarith)
      linarith
    have hlin_pos : 0 < (a' : ℝ) * x + (b' : ℝ) := by
      have h2 : ((a' : ℝ) + (b' : ℝ) / x) * x = (a' : ℝ) * x + (b' : ℝ) := by
        field_simp [hx_pos.ne']
      rw [← h2]; exact mul_pos (by linarith) hx_pos
    have hz_diff : |zOf x - Real.log x| ≤ K := by
      have hz_sub : zOf x - Real.log x = Real.log (((a' : ℝ) + (b' : ℝ) / x) / (M₀ : ℝ)) := by
        dsimp only [zOf]
        rw [← Real.log_div (div_pos hlin_pos hM₀_real).ne' hx_pos.ne']
        congr 1; field_simp [hx_pos.ne', hM₀_real.ne']
      rw [hz_sub, abs_le]
      have hlog_lo : Real.log ((a' : ℝ) / (2 * (M₀ : ℝ))) ≤
          Real.log (((a' : ℝ) + (b' : ℝ) / x) / (M₀ : ℝ)) :=
        Real.log_le_log (by positivity) (by
          rw [show (a' : ℝ) / (2 * (M₀ : ℝ)) = ((a' : ℝ) / 2) / (M₀ : ℝ) by ring]
          exact div_le_div_of_nonneg_right hdiv_bound_lo hM₀_real.le)
      have hlog_hi : Real.log (((a' : ℝ) + (b' : ℝ) / x) / (M₀ : ℝ)) ≤
          Real.log (((a' : ℝ) + 1) / (M₀ : ℝ)) :=
        Real.log_le_log (div_pos (by linarith) hM₀_real)
          (div_le_div_of_nonneg_right hdiv_bound_hi hM₀_real.le)
      exact ⟨by have := neg_le_neg (le_max_left |Real.log ((a' : ℝ) / (2 * (M₀ : ℝ)))|
                  |Real.log (((a' : ℝ) + 1) / (M₀ : ℝ))|)
                have := neg_abs_le (Real.log ((a' : ℝ) / (2 * (M₀ : ℝ))))
                linarith,
             by have := le_max_right |Real.log ((a' : ℝ) / (2 * (M₀ : ℝ)))|
                  |Real.log (((a' : ℝ) + 1) / (M₀ : ℝ))|
                have := le_abs_self (Real.log (((a' : ℝ) + 1) / (M₀ : ℝ)))
                linarith⟩
    have hz_nonneg : 0 ≤ zOf x := by have := (abs_le.mp hz_diff).1; linarith
    have hsimp_lo : (zOf x) ^ s / P < (simplexLatticeCount s aVec (zOf x) : ℝ) := by
      have h := simplexLatticeCount_gt_lower hs_pos haVec_pos hz_nonneg
      rwa [div_eq_mul_inv, mul_assoc, hinv_P, ← div_eq_mul_inv] at h
    have hsimp_hi : (simplexLatticeCount s aVec (zOf x) : ℝ) ≤ (zOf x + A) ^ s / P := by
      have h := simplexLatticeCount_le_upper hs_pos haVec_pos hz_nonneg
      rwa [div_eq_mul_inv, mul_assoc, hinv_P, ← div_eq_mul_inv] at h
    have hcard_hi : ((fiberSet m x).ncard : ℝ) ≤ (simplexLatticeCount s aVec (zOf x) : ℝ) := by
      rw [hfiber_bij x hlin_pos, simplexLatticeCount_def]
      exact_mod_cast
        Set.ncard_le_ncard Set.sdiff_subset (simplexLatticeSet_finite haVec_pos (zOf x))
    have hcard_lo :
        (simplexLatticeCount s aVec (zOf x) : ℝ) - (excl.ncard : ℝ) ≤
          ((fiberSet m x).ncard : ℝ) := by
      rw [hfiber_bij x hlin_pos, simplexLatticeCount_def]
      have hsub : simplexLatticeSet s aVec (zOf x) ⊆
          (simplexLatticeSet s aVec (zOf x) \ excl) ∪ excl := fun h hh ↦ by
        by_cases he : h ∈ excl
        · exact Or.inr he
        · exact Or.inl ⟨hh, he⟩
      have hle_nat : (simplexLatticeSet s aVec (zOf x)).ncard ≤
          (simplexLatticeSet s aVec (zOf x) \ excl).ncard + excl.ncard :=
        le_trans (Set.ncard_le_ncard hsub
          (((simplexLatticeSet_finite haVec_pos (zOf x)).sdiff).union hexcl_fin))
          (Set.ncard_union_le _ _)
      have hle_real : ((simplexLatticeSet s aVec (zOf x)).ncard : ℝ) ≤
          ((simplexLatticeSet s aVec (zOf x) \ excl).ncard : ℝ) + (excl.ncard : ℝ) := by
        exact_mod_cast hle_nat
      linarith
    have hpow_z := abs_pow_sub_pow_le (s := s) hL_ge1 hMerr_nonneg (le_trans hz_diff (by linarith))
    have hpow_zA : |(zOf x + A) ^ s - (Real.log x) ^ s| ≤
        M_err * (s : ℝ) * (1 + M_err) ^ s * (Real.log x) ^ (s - 1) := by
      have htri : |zOf x + A - Real.log x| ≤ |zOf x - Real.log x| + |A| := by
        rw [show zOf x + A - Real.log x = (zOf x - Real.log x) + A by ring]
        exact abs_add_le _ _
      rw [abs_of_nonneg hA_nonneg] at htri
      exact abs_pow_sub_pow_le hL_ge1 hMerr_nonneg (by linarith)
    have hdiv_z : |(zOf x) ^ s / P - (Real.log x) ^ s / P| ≤ C_pow * (Real.log x) ^ (s - 1) := by
      rw [← sub_div, abs_div, abs_of_pos hP_pos]
      calc |(zOf x) ^ s - (Real.log x) ^ s| / P
          ≤ (M_err * (s : ℝ) * (1 + M_err) ^ s * (Real.log x) ^ (s - 1)) / P :=
            div_le_div_of_nonneg_right hpow_z hP_pos.le
        _ = C_pow * (Real.log x) ^ (s - 1) := by dsimp only [C_pow]; ring
    have hdiv_zA : |(zOf x + A) ^ s / P - (Real.log x) ^ s / P| ≤
        C_pow * (Real.log x) ^ (s - 1) := by
      rw [← sub_div, abs_div, abs_of_pos hP_pos]
      calc |(zOf x + A) ^ s - (Real.log x) ^ s| / P
          ≤ (M_err * (s : ℝ) * (1 + M_err) ^ s * (Real.log x) ^ (s - 1)) / P :=
            div_le_div_of_nonneg_right hpow_zA hP_pos.le
        _ = C_pow * (Real.log x) ^ (s - 1) := by dsimp only [C_pow]; ring
    rw [abs_le]
    have h1_le : (excl.ncard : ℝ) ≤ (excl.ncard : ℝ) * (Real.log x) ^ (s - 1) :=
      le_mul_of_one_le_right (Nat.cast_nonneg _) (one_le_pow₀ hL_ge1)
    have h0_le : (0 : ℝ) ≤ (excl.ncard : ℝ) * (Real.log x) ^ (s - 1) := by positivity
    exact ⟨by have := (abs_le.mp hdiv_z).1; dsimp only [C_m]; linarith,
           by have := (abs_le.mp hdiv_zA).2; dsimp only [C_m]; linarith⟩
  choose C_fn _ X_fn hX_bound using hfiber_asymp
  let C_tot : ℝ := ∑ m ∈ R₀Fin.attach, C_fn m.1 m.2
  have hR₀_ne : R₀Fin.attach.Nonempty := Finset.attach_nonempty_iff.mpr <| Finset.card_pos.mp <| by
    have h1 : 1 ≤ rhoZero a b := (thm3_11_card_pos_and_rhoZero_pos ha b hinf).2
    rw [← Nat.cast_pos (α := ℝ), hR₀_card]
    exact_mod_cast h1
  let X_tot : ℝ := max (Real.exp 1) (R₀Fin.attach.sup' hR₀_ne (fun m ↦ X_fn m.1 m.2))
  rw [Asymptotics.isBigO_iff]
  refine ⟨C_tot, Filter.eventually_atTop.mpr ⟨X_tot, fun x hx ↦ ?_⟩⟩
  have hL_ge1 : 1 ≤ Real.log x := by
    rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) (le_trans (le_max_left _ _) hx)
  rw [Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (pow_nonneg (show (0 : ℝ) ≤ Real.log x by linarith) (s - 1)), hcount_eq_sum x]
  have hmain : ((rhoZero a b : ℝ) / P) * (Real.log x) ^ s = ∑ _m ∈ R₀Fin, (Real.log x) ^ s / P := by
    rw [Finset.sum_const, nsmul_eq_mul, hR₀_card]; ring
  rw [hmain, ← Finset.sum_sub_distrib, ← Finset.sum_attach R₀Fin]
  calc
    |∑ m ∈ R₀Fin.attach, (((fiberSet m.1 x).ncard : ℝ) - (Real.log x) ^ s / P)|
        ≤ ∑ m ∈ R₀Fin.attach, |((fiberSet m.1 x).ncard : ℝ) - (Real.log x) ^ s / P| :=
          Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ m ∈ R₀Fin.attach, C_fn m.1 m.2 * (Real.log x) ^ (s - 1) :=
          Finset.sum_le_sum fun m _ ↦ hX_bound m.1 m.2 x <|
            le_trans (le_trans (Finset.le_sup' (fun m' : {m // m ∈ R₀Fin} ↦ X_fn m'.1 m'.2)
              (Finset.mem_attach _ m)) (le_max_right _ _)) hx
    _ = C_tot * (Real.log x) ^ (s - 1) := by rw [Finset.sum_mul]

end RadicalCounting

/-! ### Counting Pairs $(a, b)$ with $\rho(a, b) = \infty$ -/

section PairCounting

/-- The number of pairs `(a, b)` of positive integers `1 ≤ a, b ≤ x` with `rho a b = ⊤`. -/
noncomputable def infiniteRhoPairCount (x : ℝ) : ℕ :=
  ((Finset.Icc 1 ⌊x⌋₊ ×ˢ Finset.Icc 1 ⌊x⌋₊).filter
    (fun p : ℕ × ℕ ↦ rho p.1 (p.2 : ℤ) = ⊤)).card

/-- Unfolding identity for `infiniteRhoPairCount`. -/
theorem infiniteRhoPairCount_def (x : ℝ) :
    infiniteRhoPairCount x =
      ((Finset.Icc 1 ⌊x⌋₊ ×ˢ Finset.Icc 1 ⌊x⌋₊).filter
        (fun p : ℕ × ℕ ↦ rho p.1 (p.2 : ℤ) = ⊤)).card :=
  rfl

/-- The cardinality of the set of residues modulo `a` generated by products of nonnegative powers
of elements of `Q`, equal to the order of the subgroup generated by `Q` in `(ZMod a)ˣ` whenever
every `q ∈ Q` is coprime to `a`. -/
noncomputable def mulSubgroupOrderMod (Q : Finset ℕ) (a : ℕ) : ℕ :=
  ({r : ZMod a | ∃ α : ℕ → ℕ, ((∏ q ∈ Q, q ^ α q : ℕ) : ZMod a) = r}).ncard

/-- Unfolding identity for `mulSubgroupOrderMod`. -/
theorem mulSubgroupOrderMod_def (Q : Finset ℕ) (a : ℕ) :
    mulSubgroupOrderMod Q a =
      ({r : ZMod a | ∃ α : ℕ → ℕ, ((∏ q ∈ Q, q ^ α q : ℕ) : ZMod a) = r}).ncard :=
  rfl

/-- For `1 ≤ a`, `mulSubgroupOrderMod Q a ≤ a`. -/
theorem mulSubgroupOrderMod_le (Q : Finset ℕ) {a : ℕ} (ha : 1 ≤ a) :
    mulSubgroupOrderMod Q a ≤ a := by
  have : NeZero a := ⟨by omega⟩
  rw [mulSubgroupOrderMod_def]
  calc
    ({r : ZMod a | ∃ α : ℕ → ℕ, ((∏ q ∈ Q, q ^ α q : ℕ) : ZMod a) = r}).ncard
        ≤ (Set.univ : Set (ZMod a)).ncard := Set.ncard_le_ncard (Set.subset_univ _)
    _ = Fintype.card (ZMod a) := by rw [Set.ncard_univ, Nat.card_eq_fintype_card]
    _ = a := ZMod.card a

/-- Monotonicity of `mulSubgroupOrderMod` in the generating set `Q`. -/
theorem mulSubgroupOrderMod_mono {Q₁ Q₂ : Finset ℕ} (hsub : Q₁ ⊆ Q₂) {a : ℕ} (ha : 1 ≤ a) :
    mulSubgroupOrderMod Q₁ a ≤ mulSubgroupOrderMod Q₂ a := by
  classical
  have : NeZero a := ⟨by omega⟩
  rw [mulSubgroupOrderMod_def, mulSubgroupOrderMod_def]
  refine Set.ncard_le_ncard ?_ (Set.toFinite _)
  rintro r ⟨α, rfl⟩
  refine ⟨fun q ↦ if q ∈ Q₁ then α q else 0, ?_⟩
  congr 1
  have hprod : ∏ q ∈ Q₂, q ^ (if q ∈ Q₁ then α q else 0) = ∏ q ∈ Q₁, q ^ α q := by
    rw [← Finset.prod_subset hsub fun q _ hq₁ ↦ by simp [hq₁]]
    exact Finset.prod_congr rfl fun q hq₁ ↦ by simp [hq₁]
  exact congrArg Nat.cast hprod

/-- For a singleton `{q₁}` with `1 ≤ a` and `q₁.Coprime a`, `mulSubgroupOrderMod {q₁} a` equals
`orderOf (q₁ : ZMod a)`. -/
theorem mulSubgroupOrderMod_singleton {q₁ a : ℕ} (ha : 1 ≤ a) (hcop : q₁.Coprime a) :
    mulSubgroupOrderMod {q₁} a = orderOf (q₁ : ZMod a) := by
  have : NeZero a := ⟨by omega⟩
  set d := orderOf (q₁ : ZMod a)
  have hd_pos : 0 < d := orderOf_zmod_pos ha hcop
  obtain ⟨u, hu⟩ := (ZMod.isUnit_iff_coprime q₁ a).mpr hcop
  have hord_u : orderOf u = d := by dsimp only [d]; rw [← hu, orderOf_units]
  let f : Fin d → ZMod a := fun i ↦ (q₁ : ZMod a) ^ (i : ℕ)
  have himg : {r : ZMod a | ∃ α : ℕ → ℕ, ((∏ q ∈ ({q₁} : Finset ℕ), q ^ α q : ℕ) : ZMod a) = r} =
      f '' Set.univ := by
    ext r
    simp only [Set.mem_ofPred_eq, Finset.prod_singleton, Nat.cast_pow, Set.mem_image,
      Set.mem_univ, true_and, f]
    constructor
    · rintro ⟨α, rfl⟩
      refine ⟨⟨α q₁ % d, Nat.mod_lt _ hd_pos⟩, ?_⟩
      have hdiv : α q₁ = d * (α q₁ / d) + α q₁ % d := (Nat.div_add_mod (α q₁) d).symm
      conv_rhs => rw [hdiv, pow_add, pow_mul, pow_orderOf_eq_one, one_pow, one_mul]
    · rintro ⟨i, rfl⟩
      exact ⟨fun _ ↦ (i : ℕ), rfl⟩
  have hinj : Function.Injective f := by
    intro i j hij
    dsimp only [f] at hij
    have hu_pow : u ^ (i : ℕ) = u ^ (j : ℕ) := by
      apply Units.ext
      simpa [Units.val_pow_eq_pow_val, hu] using hij
    wlog hle : (i : ℕ) ≤ (j : ℕ) generalizing i j
    · exact (this hij.symm hu_pow.symm (by omega)).symm
    have hdiff : u ^ ((j : ℕ) - (i : ℕ)) = 1 := by
      have h1 : u ^ (i : ℕ) * u ^ ((j : ℕ) - (i : ℕ)) = u ^ (i : ℕ) * 1 := by
        rw [← pow_add, Nat.add_sub_of_le hle, mul_one, hu_pow]
      exact mul_left_cancel h1
    have hdvd : d ∣ (j : ℕ) - (i : ℕ) := by
      have h := orderOf_dvd_of_pow_eq_one hdiff
      rwa [hord_u] at h
    have hzero : (j : ℕ) - (i : ℕ) = 0 := by
      by_contra hne
      have hle_diff : d ≤ (j : ℕ) - (i : ℕ) := Nat.le_of_dvd (by omega) hdvd
      omega
    exact Fin.ext (by omega)
  rw [mulSubgroupOrderMod_def, himg, Set.ncard_image_of_injective _ hinj, Set.ncard_univ,
    Nat.card_eq_fintype_card, Fintype.card_fin]

/-- The generalized Arnold sum
$\sum_{a \le x,\; (a, \prod Q) = 1} \#\langle Q \rangle_{\bmod a}$. -/
noncomputable def arnoldGeneralizedSum (Q : Finset ℕ) (x : ℝ) : ℕ :=
  ∑ a ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun a ↦ a.Coprime (∏ q ∈ Q, q)),
    mulSubgroupOrderMod Q a

/-- Unfolding identity for `arnoldGeneralizedSum`. -/
theorem arnoldGeneralizedSum_def (Q : Finset ℕ) (x : ℝ) :
    arnoldGeneralizedSum Q x =
      ∑ a ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun a ↦ a.Coprime (∏ q ∈ Q, q)),
        mulSubgroupOrderMod Q a :=
  rfl

/-- Trivial quadratic upper bound on `infiniteRhoPairCount x`. -/
theorem infiniteRhoPairCount_le_sq {x : ℝ} (hx : 0 ≤ x) :
    (infiniteRhoPairCount x : ℝ) ≤ x ^ 2 := by
  have hle_nat : infiniteRhoPairCount x ≤ ⌊x⌋₊ * ⌊x⌋₊ := by
    rw [infiniteRhoPairCount_def]
    calc
      ((Finset.Icc 1 ⌊x⌋₊ ×ˢ Finset.Icc 1 ⌊x⌋₊).filter
          (fun p : ℕ × ℕ ↦ rho p.1 (p.2 : ℤ) = ⊤)).card
          ≤ (Finset.Icc 1 ⌊x⌋₊ ×ˢ Finset.Icc 1 ⌊x⌋₊).card := Finset.card_filter_le _ _
      _ = ⌊x⌋₊ * ⌊x⌋₊ := by simp [Finset.card_product]
  have hle_real : (infiniteRhoPairCount x : ℝ) ≤ (⌊x⌋₊ : ℝ) * (⌊x⌋₊ : ℝ) := by
    exact_mod_cast hle_nat
  have hfl : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le hx
  calc
    (infiniteRhoPairCount x : ℝ) ≤ (⌊x⌋₊ : ℝ) * (⌊x⌋₊ : ℝ) := hle_real
    _ ≤ x * x := mul_le_mul hfl hfl (Nat.cast_nonneg _) hx
    _ = x ^ 2 := (sq x).symm

/-- Generalized Arnold lower bound on `infiniteRhoPairCount x` for any fixed `g ≥ 2`. -/
theorem infiniteRhoPairCount_ge_arnoldGeneralizedSum {g : ℕ} (hg : 2 ≤ g) (x : ℝ) :
    arnoldGeneralizedSum g.primeFactors (x / (g : ℝ)) ≤ infiniteRhoPairCount x := by
  classical
  rw [arnoldGeneralizedSum_def, infiniteRhoPairCount_def]
  set A := (Finset.Icc 1 ⌊x / (g : ℝ)⌋₊).filter
    (fun a' ↦ a'.Coprime (∏ q ∈ g.primeFactors, q))
  set T := (Finset.Icc 1 ⌊x⌋₊ ×ˢ Finset.Icc 1 ⌊x⌋₊).filter
    (fun p : ℕ × ℕ ↦ rho p.1 (p.2 : ℤ) = ⊤)
  let S : (a' : ℕ) → Finset (ZMod a') := fun a' ↦
    if ha' : 1 ≤ a' then
      have : NeZero a' := ⟨by omega⟩
      ({r : ZMod a' | ∃ α : ℕ → ℕ,
        ((∏ q ∈ g.primeFactors, q ^ α q : ℕ) : ZMod a') = r}).toFinset
    else ∅
  have hS_card : ∀ a' ∈ A, (S a').card = mulSubgroupOrderMod g.primeFactors a' := fun a' ha' ↦ by
    have ha'_ge1 : 1 ≤ a' := (Finset.mem_Icc.mp (Finset.mem_filter.mp ha').1).1
    have : NeZero a' := ⟨by omega⟩
    dsimp only [S]
    simp only [ha'_ge1, ↓reduceDIte]
    rw [mulSubgroupOrderMod_def, Set.ncard_eq_toFinset_card _ (Set.toFinite _)]
    congr 1; ext r; simp
  have hsum_eq : ∑ a' ∈ A, mulSubgroupOrderMod g.primeFactors a' = (A.sigma S).card := by
    rw [Finset.card_sigma]
    exact Finset.sum_congr rfl fun a' ha' ↦ (hS_card a' ha').symm
  rw [hsum_eq]
  let rep : (a' : ℕ) → ZMod a' → ℕ := fun a' r ↦ if r.val = 0 then a' else r.val
  let ι : Sigma (fun a' : ℕ ↦ ZMod a') → ℕ × ℕ := fun p ↦ (p.1 * g, rep p.1 p.2 * g)
  have hrad_eq : ∏ q ∈ g.primeFactors, q = UniqueFactorizationMonoid.radical g :=
    prod_primeFactors_eq_radical
  refine Finset.card_le_card_of_injOn ι ?_ ?_
  · rintro ⟨a', r⟩ hp
    rw [Finset.mem_coe, Finset.mem_sigma] at hp
    obtain ⟨ha'_mem, hr_mem⟩ := hp
    have ha'_icc := (Finset.mem_filter.mp ha'_mem).1
    have ha'_cop_rad : a'.Coprime (∏ q ∈ g.primeFactors, q) := (Finset.mem_filter.mp ha'_mem).2
    have ha'_ge1 : 1 ≤ a' := (Finset.mem_Icc.mp ha'_icc).1
    have ha'_le : a' ≤ ⌊x / (g : ℝ)⌋₊ := (Finset.mem_Icc.mp ha'_icc).2
    have : NeZero a' := ⟨by omega⟩
    dsimp only [S] at hr_mem
    simp only [ha'_ge1, ↓reduceDIte, Set.mem_toFinset] at hr_mem
    obtain ⟨α, hα⟩ := hr_mem
    have hrep_cast : (rep a' r : ZMod a') = r := by
      dsimp only [rep]
      split_ifs with h0
      · rw [ZMod.natCast_self, ← ZMod.natCast_zmod_val r, h0, Nat.cast_zero]
      · exact ZMod.natCast_zmod_val r
    have hrep_ge1 : 1 ≤ rep a' r := by dsimp only [rep]; split_ifs <;> omega
    have hrep_le : rep a' r ≤ a' := by
      dsimp only [rep]
      split_ifs with h0
      · exact le_rfl
      · exact le_of_lt (ZMod.val_lt r)
    have hfloor_mul : ∀ m : ℕ, 1 ≤ m → m ≤ ⌊x / (g : ℝ)⌋₊ → m * g ∈ Finset.Icc 1 ⌊x⌋₊ := by
      intro m hm1 hmle
      have hx_nonneg : 0 ≤ x / (g : ℝ) := by
        by_contra hneg; push Not at hneg
        have : ⌊x / (g : ℝ)⌋₊ = 0 := Nat.floor_of_nonpos hneg.le
        omega
      have hmg_real : ((m * g : ℕ) : ℝ) ≤ x := by
        push_cast
        exact (le_div_iff₀ (Nat.cast_pos.mpr (by omega))).mp ((Nat.le_floor_iff hx_nonneg).mp hmle)
      exact Finset.mem_Icc.mpr ⟨Nat.mul_pos hm1 (by omega),
        (Nat.le_floor_iff (le_trans (Nat.cast_nonneg _) hmg_real)).mpr hmg_real⟩
    have hprod_cop : (∏ q ∈ g.primeFactors, q ^ α q).Coprime a' :=
      Nat.Coprime.prod_left fun q hq ↦
        ((ha'_cop_rad.symm).coprime_dvd_left (Finset.dvd_prod_of_mem _ hq)).pow_left _
    have hmod_nat : (∏ q ∈ g.primeFactors, q ^ α q) ≡ rep a' r [MOD a'] :=
      (ZMod.natCast_eq_natCast_iff _ _ a').mp (hα.trans hrep_cast.symm)
    have hrep_cop : (rep a' r).Coprime a' := by
      rw [Nat.Coprime, ← hmod_nat.gcd_eq]; exact hprod_cop.gcd_eq_one
    have hgcd_eq : Int.gcd ((a' * g : ℕ) : ℤ) ((rep a' r * g : ℕ) : ℤ) = g := by
      change Nat.gcd (a' * g) ((rep a' r * g : ℕ) : ℤ).natAbs = g
      rw [Int.natAbs_natCast, Nat.gcd_mul_right, hrep_cop.symm.gcd_eq_one, one_mul]
    have ha_div : a' * g / Int.gcd ((a' * g : ℕ) : ℤ) ((rep a' r * g : ℕ) : ℤ) = a' := by
      rw [hgcd_eq, Nat.mul_div_cancel _ (by omega)]
    have hb_div :
        ((rep a' r * g : ℕ) : ℤ) / (Int.gcd ((a' * g : ℕ) : ℤ) ((rep a' r * g : ℕ) : ℤ) : ℤ) =
          (rep a' r : ℤ) := by
      rw [hgcd_eq]; push_cast
      exact Int.mul_ediv_cancel (rep a' r : ℤ) (Int.natCast_ne_zero.mpr (by omega))
    have hQ_eq_pf :
        (tauPart a' (UniqueFactorizationMonoid.radical g)).primeFactors = g.primeFactors := by
      rw [primeFactors_tauPart_radical']
      ext p
      simp only [Finset.mem_filter, and_iff_left_iff_imp]
      intro hpg hdvd
      have hcop_p := ha'_cop_rad.coprime_dvd_right (Finset.dvd_prod_of_mem _ hpg)
      exact (Nat.prime_of_mem_primeFactors hpg).not_dvd_one
        (hcop_p.gcd_eq_one ▸ Nat.dvd_gcd hdvd dvd_rfl)
    have hndvd_rad : ¬ UniqueFactorizationMonoid.radical g ∣ a' := by
      intro hdvd
      have hrad1 := Nat.eq_one_of_dvd_coprimes (hrad_eq ▸ ha'_cop_rad).symm dvd_rfl hdvd
      have hrad2 : 2 ≤ UniqueFactorizationMonoid.radical g := Nat.two_le_radical_iff.mpr hg
      omega
    have hrho_top : rho (a' * g) ((rep a' r * g : ℕ) : ℤ) = ⊤ := by
      have ha_pos : 0 < a' * g := Nat.mul_pos ha'_ge1 (by omega)
      have h14 :
          rho (a' * g) ((rep a' r * g : ℕ) : ℤ) = ⊤ ↔
            ¬ UniqueFactorizationMonoid.radical
                (Int.gcd ((a' * g : ℕ) : ℤ) ((rep a' r * g : ℕ) : ℤ)) ∣
              (a' * g / Int.gcd ((a' * g : ℕ) : ℤ) ((rep a' r * g : ℕ) : ℤ)) ∧
            ∃ β : ℕ → ℕ,
              ((∏ q ∈ (tauPart
                ((a' * g / Int.gcd ((a' * g : ℕ) : ℤ) ((rep a' r * g : ℕ) : ℤ) : ℕ) : ℤ)
                (UniqueFactorizationMonoid.radical
                  (Int.gcd ((a' * g : ℕ) : ℤ) ((rep a' r * g : ℕ) : ℤ)))).primeFactors,
                q ^ β q : ℕ) : ℤ) ≡
                ((rep a' r * g : ℕ) : ℤ) /
                  (Int.gcd ((a' * g : ℕ) : ℤ) ((rep a' r * g : ℕ) : ℤ) : ℤ)
                [ZMOD (a' * g / Int.gcd ((a' * g : ℕ) : ℤ) ((rep a' r * g : ℕ) : ℤ) : ℕ)] :=
        (rho_eq_top_tfae ha_pos ((rep a' r * g : ℕ) : ℤ)).out 1 4
      rw [h14, ha_div, hb_div, hgcd_eq, hQ_eq_pf]
      exact ⟨hndvd_rad, α, Int.natCast_modEq_iff.mpr hmod_nat⟩
    exact Finset.mem_coe.mpr (Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨hfloor_mul a' ha'_ge1 ha'_le,
        hfloor_mul (rep a' r) hrep_ge1 (le_trans hrep_le ha'_le)⟩, hrho_top⟩)
  · rintro ⟨a₁, r₁⟩ hp₁ ⟨a₂, r₂⟩ hp₂ heq
    rw [Finset.mem_coe, Finset.mem_sigma] at hp₁
    have ha₁_ge1 : 1 ≤ a₁ := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp₁.1).1).1
    have ha_eq : a₁ = a₂ := Nat.eq_of_mul_eq_mul_right (by omega) (congrArg Prod.fst heq)
    subst ha_eq
    have hrep_eq : rep a₁ r₁ = rep a₁ r₂ :=
      Nat.eq_of_mul_eq_mul_right (by omega) (congrArg Prod.snd heq)
    have : NeZero a₁ := ⟨by omega⟩
    have hcast : ∀ r : ZMod a₁, (rep a₁ r : ZMod a₁) = r := fun r ↦ by
      dsimp only [rep]
      split_ifs with h0
      · rw [ZMod.natCast_self, ← ZMod.natCast_zmod_val r, h0, Nat.cast_zero]
      · exact ZMod.natCast_zmod_val r
    have hr_eq : r₁ = r₂ := by rw [← hcast r₁, ← hcast r₂, hrep_eq]
    rw [hr_eq]

/-- Single-prime lower bound on `infiniteRhoPairCount x` for any prime factor `q₁` of `g ≥ 2`. -/
theorem infiniteRhoPairCount_ge_sum_orderOf {g q₁ : ℕ} (hg : 2 ≤ g) (hq₁ : q₁ ∈ g.primeFactors)
    (x : ℝ) :
    ∑ a' ∈ (Finset.Icc 1 ⌊x / (g : ℝ)⌋₊).filter (fun a' ↦ a'.Coprime (∏ q ∈ g.primeFactors, q)),
      orderOf (q₁ : ZMod a') ≤ infiniteRhoPairCount x := by
  refine le_trans ?_ (infiniteRhoPairCount_ge_arnoldGeneralizedSum hg x)
  rw [arnoldGeneralizedSum_def]
  refine Finset.sum_le_sum fun a' ha' ↦ ?_
  have ha'_ge1 : 1 ≤ a' := (Finset.mem_Icc.mp (Finset.mem_filter.mp ha').1).1
  have hq₁_cop : q₁.Coprime a' :=
    ((Finset.mem_filter.mp ha').2.symm).coprime_dvd_left (Finset.dvd_prod_of_mem _ hq₁)
  rw [← mulSubgroupOrderMod_singleton ha'_ge1 hq₁_cop]
  exact mulSubgroupOrderMod_mono (Finset.singleton_subset_iff.mpr hq₁) ha'_ge1

private lemma sum_moebius_divisors_eq_ite (n : ℕ) :
    ∑ d ∈ n.divisors, (ArithmeticFunction.moebius d : ℤ) = if n = 1 then 1 else 0 := by
  have h := congrArg (fun f : ArithmeticFunction ℤ ↦ f n) ArithmeticFunction.moebius_mul_coe_zeta
  rw [ArithmeticFunction.mul_apply, ArithmeticFunction.one_apply] at h
  rw [← h, Nat.sum_divisorsAntidiagonal (f := fun d k ↦
    (ArithmeticFunction.moebius d : ℤ) * ((ArithmeticFunction.zeta : ArithmeticFunction ℤ) k))]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  have hd_pos : 0 < d := Nat.pos_of_mem_divisors hd
  have hq_pos : 0 < n / d := Nat.div_pos
    (Nat.le_of_dvd (Nat.pos_of_ne_zero (Nat.mem_divisors.mp hd).2) (Nat.mem_divisors.mp hd).1)
    hd_pos
  simp [ArithmeticFunction.zeta_apply, hq_pos.ne']

/-- Möbius expansion of the coprime sum of multiplicative orders modulo `a'`. -/
theorem sum_orderOf_coprime_eq_moebius {q₁ : ℕ} (hq₁ : q₁.Prime) (S : Finset ℕ)
    (hS : ∀ q ∈ S, q.Prime ∧ q ≠ q₁) (y : ℝ) :
    (∑ a' ∈ (Finset.Icc 1 ⌊y⌋₊).filter (fun a' ↦ a'.Coprime (q₁ * ∏ q ∈ S, q)),
      (orderOf (q₁ : ZMod a') : ℤ)) =
      ∑ d ∈ (∏ q ∈ S, q).divisors,
        (ArithmeticFunction.moebius d : ℤ) *
          ∑ m ∈ (Finset.Icc 1 ⌊y / (d : ℝ)⌋₊).filter (fun m ↦ m.Coprime q₁),
            (orderOf (q₁ : ZMod (d * m)) : ℤ) := by
  set P := ∏ q ∈ S, q
  have hP_pos : 0 < P := Finset.prod_pos fun q hq ↦ (hS q hq).1.pos
  have hq₁_cop_P : q₁.Coprime P :=
    Nat.Coprime.prod_right fun q hq ↦ (Nat.coprime_primes hq₁ (hS q hq).1).mpr (hS q hq).2.symm
  have hfilter_eq :
      (Finset.Icc 1 ⌊y⌋₊).filter (fun a' ↦ a'.Coprime (q₁ * P)) =
        ((Finset.Icc 1 ⌊y⌋₊).filter (fun a' ↦ a'.Coprime q₁)).filter (fun a' ↦ a'.Coprime P) := by
    ext a'
    simp only [Finset.mem_filter, Nat.coprime_mul_iff_right, and_assoc]
  rw [hfilter_eq, Finset.sum_filter]
  have hstep1 :
      ∑ a' ∈ (Finset.Icc 1 ⌊y⌋₊).filter (fun a' ↦ a'.Coprime q₁),
        (if a'.Coprime P then (orderOf (q₁ : ZMod a') : ℤ) else 0) =
      ∑ a' ∈ (Finset.Icc 1 ⌊y⌋₊).filter (fun a' ↦ a'.Coprime q₁),
        ∑ d ∈ P.divisors,
          if d ∣ a' then (ArithmeticFunction.moebius d : ℤ) * (orderOf (q₁ : ZMod a') : ℤ)
          else 0 := by
    refine Finset.sum_congr rfl fun a' ha' ↦ ?_
    have ha'_pos : 0 < a' := (Finset.mem_Icc.mp (Finset.mem_filter.mp ha').1).1
    have hdiv_gcd : (Nat.gcd a' P).divisors = P.divisors.filter (fun d ↦ d ∣ a') := by
      ext d
      simp only [Nat.mem_divisors, Finset.mem_filter, Nat.dvd_gcd_iff,
        (Nat.gcd_pos_of_pos_left P ha'_pos).ne', hP_pos.ne', ne_eq, not_false_eq_true, and_true]
      tauto
    rw [← Finset.sum_filter, ← hdiv_gcd, ← Finset.sum_mul, sum_moebius_divisors_eq_ite]
    change (if Nat.gcd a' P = 1 then (orderOf (q₁ : ZMod a') : ℤ) else 0) = _
    split_ifs <;> ring
  rw [hstep1, Finset.sum_comm]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  rw [← Finset.sum_filter, ← Finset.mul_sum]
  congr 1
  have hd_pos : 0 < d := Nat.pos_of_mem_divisors hd
  have hd_cop_q₁ : d.Coprime q₁ := hq₁_cop_P.symm.coprime_dvd_left (Nat.mem_divisors.mp hd).1
  refine Finset.sum_bij (fun a' _ ↦ a' / d) ?_ ?_ ?_ ?_
  · intro a' ha'
    have hmem1 := (Finset.mem_filter.mp ha').1
    have hd_dvd_a' : d ∣ a' := (Finset.mem_filter.mp ha').2
    have ha'_icc := (Finset.mem_filter.mp hmem1).1
    have ha'_ge1 : 1 ≤ a' := (Finset.mem_Icc.mp ha'_icc).1
    have ha'_le : a' ≤ ⌊y⌋₊ := (Finset.mem_Icc.mp ha'_icc).2
    have hdiv_le : a' / d ≤ ⌊y / (d : ℝ)⌋₊ := by
      have hy_nonneg : 0 ≤ y := by
        by_contra hneg; push Not at hneg
        have : ⌊y⌋₊ = 0 := Nat.floor_of_nonpos hneg.le
        omega
      have hd_real : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd_pos
      have hmul_eq : ((a' / d : ℕ) : ℝ) * (d : ℝ) = (a' : ℝ) := by
        exact_mod_cast Nat.div_mul_cancel hd_dvd_a'
      exact (Nat.le_floor_iff (div_nonneg hy_nonneg hd_real.le)).mpr
        ((le_div_iff₀ hd_real).mpr (hmul_eq.symm ▸ (Nat.le_floor_iff hy_nonneg).mp ha'_le))
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd ha'_ge1 hd_dvd_a') hd_pos, hdiv_le⟩,
        (Finset.mem_filter.mp hmem1).2.coprime_dvd_left (Nat.div_dvd_of_dvd hd_dvd_a')⟩
  · intro a₁ ha₁ a₂ ha₂ heq
    rw [← Nat.mul_div_cancel' (Finset.mem_filter.mp ha₁).2,
      ← Nat.mul_div_cancel' (Finset.mem_filter.mp ha₂).2, heq]
  · intro m hm
    have hm_icc := (Finset.mem_filter.mp hm).1
    have hm_ge1 : 1 ≤ m := (Finset.mem_Icc.mp hm_icc).1
    have hm_le : m ≤ ⌊y / (d : ℝ)⌋₊ := (Finset.mem_Icc.mp hm_icc).2
    have hdm_le : d * m ≤ ⌊y⌋₊ := by
      have hd_real : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd_pos
      have hyd_nonneg : 0 ≤ y / (d : ℝ) := by
        by_contra hneg; push Not at hneg
        have : ⌊y / (d : ℝ)⌋₊ = 0 := Nat.floor_of_nonpos hneg.le
        omega
      have hmul_real : ((d * m : ℕ) : ℝ) ≤ y := by
        push_cast
        have := (le_div_iff₀ hd_real).mp ((Nat.le_floor_iff hyd_nonneg).mp hm_le)
        linarith
      exact (Nat.le_floor_iff (le_trans (Nat.cast_nonneg _) hmul_real)).mpr hmul_real
    refine ⟨d * m, ?_, Nat.mul_div_cancel_left m hd_pos⟩
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.mul_pos hd_pos hm_ge1, hdm_le⟩,
        hd_cop_q₁.mul_left (Finset.mem_filter.mp hm).2⟩, dvd_mul_right d m⟩
  · intro a' ha'
    rw [Nat.mul_div_cancel' (Finset.mem_filter.mp ha').2]

/-- Prime-power specialization of the order lower bound on `infiniteRhoPairCount x`. -/
theorem infiniteRhoPairCount_ge_sum_orderOf_of_prime_pow {q₁ k : ℕ} (hq₁ : q₁.Prime)
    (hk : 1 ≤ k) (x : ℝ) :
    ∑ m ∈ (Finset.Icc 1 ⌊x / ((q₁ ^ k : ℕ) : ℝ)⌋₊).filter (fun m ↦ m.Coprime q₁),
      orderOf (q₁ : ZMod m) ≤ infiniteRhoPairCount x := by
  have hg2 : 2 ≤ q₁ ^ k := le_trans hq₁.two_le (Nat.le_self_pow (by omega) q₁)
  have hpf : (q₁ ^ k).primeFactors = {q₁} := by
    rw [Nat.primeFactors_pow q₁ (by omega), hq₁.primeFactors]
  have hq₁_mem : q₁ ∈ (q₁ ^ k).primeFactors := by rw [hpf]; exact Finset.mem_singleton_self q₁
  simpa [hpf] using infiniteRhoPairCount_ge_sum_orderOf hg2 hq₁_mem x

/-- Trivial quadratic upper bound on `arnoldGeneralizedSum Q x`. -/
theorem arnoldGeneralizedSum_le_sq (Q : Finset ℕ) {x : ℝ} (hx : 0 ≤ x) :
    (arnoldGeneralizedSum Q x : ℝ) ≤ x ^ 2 := by
  have hle_nat : arnoldGeneralizedSum Q x ≤ ⌊x⌋₊ * ⌊x⌋₊ := by
    rw [arnoldGeneralizedSum_def]
    calc
      ∑ a ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun a ↦ a.Coprime (∏ q ∈ Q, q)),
          mulSubgroupOrderMod Q a
          ≤ ∑ _a ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun a ↦ a.Coprime (∏ q ∈ Q, q)), ⌊x⌋₊ := by
            refine Finset.sum_le_sum fun a ha ↦ ?_
            have ha_icc := (Finset.mem_filter.mp ha).1
            exact le_trans (mulSubgroupOrderMod_le Q (Finset.mem_Icc.mp ha_icc).1)
              (Finset.mem_Icc.mp ha_icc).2
      _ = ((Finset.Icc 1 ⌊x⌋₊).filter (fun a ↦ a.Coprime (∏ q ∈ Q, q))).card * ⌊x⌋₊ := by simp
      _ ≤ (Finset.Icc 1 ⌊x⌋₊).card * ⌊x⌋₊ :=
            Nat.mul_le_mul_right _ (Finset.card_filter_le _ _)
      _ = ⌊x⌋₊ * ⌊x⌋₊ := by simp
  have hle_real : (arnoldGeneralizedSum Q x : ℝ) ≤ (⌊x⌋₊ : ℝ) * (⌊x⌋₊ : ℝ) := by
    exact_mod_cast hle_nat
  have hfl : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le hx
  calc
    (arnoldGeneralizedSum Q x : ℝ) ≤ (⌊x⌋₊ : ℝ) * (⌊x⌋₊ : ℝ) := hle_real
    _ ≤ x * x := mul_le_mul hfl hfl (Nat.cast_nonneg _) hx
    _ = x ^ 2 := (sq x).symm

/-- Conditional Artin lower bound: if a prime `q` satisfies Artin's primitive root conjecture
(`Nat.ArtinPrimitiveRootConjectureAt q`), then `infiniteRhoPairCount x ≫ x ^ 2 / Real.log x`
as `x → ∞`. -/
theorem infiniteRhoPairCount_ge_div_log_of_artin {q : ℕ} (hq : q.Prime)
    (hArtin : Nat.ArtinPrimitiveRootConjectureAt q) :
    ∃ C > (0 : ℝ), ∀ᶠ x : ℝ in Filter.atTop,
      C * (x ^ 2 / Real.log x) ≤ (infiniteRhoPairCount x : ℝ) := by
  obtain ⟨c, hc_pos, htend⟩ := (Nat.artinPrimitiveRootConjectureAt_iff q).mp hArtin
  let πq : ℝ → Finset ℕ := fun y ↦
    (Finset.Icc 1 ⌊y⌋₊).filter (fun p ↦ p.Prime ∧ ¬ p ∣ q ∧ orderOf (q : ZMod p) = p - 1)
  have htend' :
      Filter.Tendsto (fun x : ℝ ↦ ((πq x).card : ℝ) / (x / Real.log x)) Filter.atTop (𝓝 c) := by
    simpa [πq, Nat.primitiveRootPrimeCount_def] using htend
  obtain ⟨Y₀, hY₀⟩ := Filter.eventually_atTop.mp
    (htend'.eventually (Ioo_mem_nhds (by linarith : 7 / 8 * c < c) (by linarith : c < 9 / 8 * c)))
  have hq_real : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq.two_le
  have hq_pos : (0 : ℝ) < (q : ℝ) := by linarith
  set X₀ : ℝ := max (max (2 * (q : ℝ) * max Y₀ 2) ((2 * (q : ℝ)) ^ 4)) (max (4 * (q : ℝ)) 4)
  refine ⟨c / (32 * (q : ℝ) ^ 2), by positivity, Filter.eventually_atTop.mpr ⟨X₀, fun x hx ↦ ?_⟩⟩
  have hx1 : 2 * (q : ℝ) * max Y₀ 2 ≤ x :=
    le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx
  have hx_pow : (2 * (q : ℝ)) ^ 4 ≤ x :=
    le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hx
  have hx_4q : 4 * (q : ℝ) ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hx
  have hx_4 : (4 : ℝ) ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hx
  have hx_pos : 0 < x := by linarith
  have hlogx_pos : 0 < Real.log x := Real.log_pos (by linarith)
  set y₁ : ℝ := x / (2 * (q : ℝ))
  set y₂ : ℝ := x / (q : ℝ)
  have hy₁_ge : max Y₀ 2 ≤ y₁ := (le_div_iff₀ (by positivity)).mpr (by linarith)
  have hy₁_Y₀ : Y₀ ≤ y₁ := le_trans (le_max_left _ _) hy₁_ge
  have hy₁_2 : 2 ≤ y₁ := le_trans (le_max_right _ _) hy₁_ge
  have hy₁_le_y₂ : y₁ ≤ y₂ := div_le_div_of_nonneg_left hx_pos.le hq_pos (by linarith)
  have hy₂_Y₀ : Y₀ ≤ y₂ := le_trans hy₁_Y₀ hy₁_le_y₂
  have hy₂_2 : 2 ≤ y₂ := le_trans hy₁_2 hy₁_le_y₂
  have hlogy₁_pos : 0 < Real.log y₁ := Real.log_pos (by linarith)
  have hlogy₂_pos : 0 < Real.log y₂ := Real.log_pos (by linarith)
  have hπ₂_lo : 7 / 8 * c * (y₂ / Real.log x) ≤ ((πq y₂).card : ℝ) := by
    have h1 : 7 / 8 * c * (y₂ / Real.log y₂) ≤ ((πq y₂).card : ℝ) :=
      (le_div_iff₀ (div_pos (by linarith) hlogy₂_pos)).mp (hY₀ y₂ hy₂_Y₀).1.le
    have hlog_le : Real.log y₂ ≤ Real.log x :=
      Real.log_le_log (by linarith) (div_le_self hx_pos.le (by linarith))
    exact le_trans (mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_left (by linarith) hlogy₂_pos hlog_le) (by positivity)) h1
  have hπ₁_hi : ((πq y₁).card : ℝ) ≤ 3 / 4 * c * (y₂ / Real.log x) := by
    have h1 : ((πq y₁).card : ℝ) ≤ 9 / 8 * c * (y₁ / Real.log y₁) :=
      (div_le_iff₀ (div_pos (by linarith) hlogy₁_pos)).mp (hY₀ y₁ hy₁_Y₀).2.le
    have hlog_2q : 4 * Real.log (2 * (q : ℝ)) ≤ Real.log x := by
      simpa [Real.log_pow] using Real.log_le_log (by positivity) hx_pow
    have hlogy₁_ge : 3 / 4 * Real.log x ≤ Real.log y₁ := by
      dsimp only [y₁]; rw [Real.log_div hx_pos.ne' (by positivity)]; linarith
    have hsimp : 9 / 8 * c * (y₁ / (3 / 4 * Real.log x)) = 3 / 4 * c * (y₂ / Real.log x) := by
      dsimp only [y₁, y₂]; field_simp [hq_pos.ne', hlogx_pos.ne']; ring
    calc
      ((πq y₁).card : ℝ) ≤ 9 / 8 * c * (y₁ / Real.log y₁) := h1
      _ ≤ 9 / 8 * c * (y₁ / (3 / 4 * Real.log x)) :=
            mul_le_mul_of_nonneg_left
              (div_le_div_of_nonneg_left (by linarith) (by positivity) hlogy₁_ge) (by positivity)
      _ = 3 / 4 * c * (y₂ / Real.log x) := hsimp
  have hsub_π : πq y₁ ⊆ πq y₂ := fun p hp ↦ by
    have h1 := Finset.mem_filter.mp hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
      ⟨(Finset.mem_Icc.mp h1.1).1, le_trans (Finset.mem_Icc.mp h1.1).2 (Nat.floor_mono hy₁_le_y₂)⟩,
      h1.2⟩
  have hdiff_card : 1 / 8 * c * (y₂ / Real.log x) ≤ ((πq y₂ \ πq y₁).card : ℝ) := by
    have hreal : ((πq y₂ \ πq y₁).card : ℝ) + ((πq y₁).card : ℝ) = ((πq y₂).card : ℝ) := by
      exact_mod_cast Finset.card_sdiff_add_card_eq_card hsub_π
    linarith
  have hsub_cop : πq y₂ \ πq y₁ ⊆
      (Finset.Icc 1 ⌊x / ((q ^ 1 : ℕ) : ℝ)⌋₊).filter (fun m ↦ m.Coprime q) := fun p hp ↦ by
    have hp2 := Finset.mem_filter.mp (Finset.mem_sdiff.mp hp).1
    exact Finset.mem_filter.mpr ⟨by simpa [pow_one, y₂] using hp2.1,
      hp2.2.1.coprime_iff_not_dvd.mpr hp2.2.2.1⟩
  have hsum_lower :
      ((πq y₂ \ πq y₁).card : ℝ) * (x / (4 * (q : ℝ))) ≤ (infiniteRhoPairCount x : ℝ) := by
    have hord_real :
        (∑ m ∈ (Finset.Icc 1 ⌊x / ((q ^ 1 : ℕ) : ℝ)⌋₊).filter (fun m ↦ m.Coprime q),
          (orderOf (q : ZMod m) : ℝ)) ≤ (infiniteRhoPairCount x : ℝ) := by
      exact_mod_cast infiniteRhoPairCount_ge_sum_orderOf_of_prime_pow hq (le_refl 1) x
    calc
      ((πq y₂ \ πq y₁).card : ℝ) * (x / (4 * (q : ℝ)))
          = ∑ _p ∈ πq y₂ \ πq y₁, (x / (4 * (q : ℝ))) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ p ∈ πq y₂ \ πq y₁, (orderOf (q : ZMod p) : ℝ) := by
            refine Finset.sum_le_sum fun p hp ↦ ?_
            have hp2 := Finset.mem_filter.mp (Finset.mem_sdiff.mp hp).1
            have hp_gt : ⌊y₁⌋₊ < p := by
              by_contra hle; push Not at hle
              exact (Finset.mem_sdiff.mp hp).2 (Finset.mem_filter.mpr
                ⟨Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hp2.1).1, hle⟩, hp2.2⟩)
            have hp_real : x / (2 * (q : ℝ)) < (p : ℝ) := Nat.lt_of_floor_lt hp_gt
            rw [hp2.2.2.2, Nat.cast_sub hp2.2.1.one_le, Nat.cast_one]
            have h1_le : 1 ≤ x / (4 * (q : ℝ)) := (le_div_iff₀ (by positivity)).mpr (by linarith)
            have h2 : x / (2 * (q : ℝ)) = 2 * (x / (4 * (q : ℝ))) := by ring
            linarith
      _ ≤ ∑ m ∈ (Finset.Icc 1 ⌊x / ((q ^ 1 : ℕ) : ℝ)⌋₊).filter (fun m ↦ m.Coprime q),
            (orderOf (q : ZMod m) : ℝ) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub_cop fun _ _ _ ↦ Nat.cast_nonneg _
      _ ≤ (infiniteRhoPairCount x : ℝ) := hord_real
  have hprod_eq :
      (1 / 8 * c * (y₂ / Real.log x)) * (x / (4 * (q : ℝ))) =
        c / (32 * (q : ℝ) ^ 2) * (x ^ 2 / Real.log x) := by
    dsimp only [y₂]; field_simp [hq_pos.ne', hlogx_pos.ne']; ring
  calc
    c / (32 * (q : ℝ) ^ 2) * (x ^ 2 / Real.log x)
        = (1 / 8 * c * (y₂ / Real.log x)) * (x / (4 * (q : ℝ))) := hprod_eq.symm
    _ ≤ ((πq y₂ \ πq y₁).card : ℝ) * (x / (4 * (q : ℝ))) :=
          mul_le_mul_of_nonneg_right hdiff_card (by positivity)
    _ ≤ (infiniteRhoPairCount x : ℝ) := hsum_lower

/-- Conditional Artin lower bound under the full `Nat.ArtinPrimitiveRootConjecture`:
`infiniteRhoPairCount x ≫ x ^ 2 / Real.log x` as `x → ∞`. -/
theorem infiniteRhoPairCount_ge_div_log_of_artinConjecture
    (hArtin : Nat.ArtinPrimitiveRootConjecture) :
    ∃ C > (0 : ℝ), ∀ᶠ x : ℝ in Filter.atTop,
      C * (x ^ 2 / Real.log x) ≤ (infiniteRhoPairCount x : ℝ) :=
  infiniteRhoPairCount_ge_div_log_of_artin Nat.prime_two (hArtin.at_prime Nat.prime_two)

end PairCounting

end Papers.arxiv_2411_11065
