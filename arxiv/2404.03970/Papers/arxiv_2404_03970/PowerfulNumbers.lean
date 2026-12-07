module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: P. G. Walsh, "A question of Erd\"{o}s on
   $3$-powerful numbers and an elliptic curve analogue of the Ankeny-Artin-Chowla conjecture",
   arXiv:2404.03970, https://arxiv.org/abs/2404.03970. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.ArithmeticFunction.PowerfulNumbers.Basic
public import Mathlib.RingTheory.Radical.Basic

import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Rat.Lemmas
import Mathlib.RingTheory.Int.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# $3$-Powerful Numbers, Erd\H{o}s' Equation, and Rational-Point Descent

This module formalizes the Diophantine reductions from Section 1 and Section 2 of P. G. Walsh,
*A question of Erd\H{o}s on $3$-powerful numbers and an elliptic curve analogue of the
Ankeny-Artin-Chowla conjecture* (`arXiv:2404.03970`):

1. **Erd\H{o}s' problem on $3$-powerful numbers (`IsThreePowerfulTriple`,
   `exists_threePowerfulTriple_iff_cubic`)**: positive integers $A, B, C$ are pairwise coprime
   $3$-powerful numbers (`Nat.IsRFull 3`) with $A + B = C$ if and only if they decompose as
   $A = a x^3$, $B = b y^3$, $C = c z^3$ with $a x^3 + b y^3 = c z^3$,
   $\mathrm{rad}(a) \mid x$, $\mathrm{rad}(b) \mid y$, $\mathrm{rad}(c) \mid z$, and
   $\gcd(a x, b y) = 1$.
2. **Specialization $x^3 + y^3 = p^\mu z^3$ (`isThreePowerfulTriple_of_prime_pow_cubic`)**:
   when $\mu \in \{1, 2\}$, $p$ is prime, $\gcd(x, y) = 1$, and $p \mid z$, nonzero solutions to
   $x^3 + y^3 = p^\mu z^3$ yield pairwise coprime $3$-powerful numbers.
3. **Explicit rational-point descent (`walshR1`, `walshR2`, `walshTriple`,
   `walshTriple_spec_of_cubeFree`)**: for any cube-free positive integer $m$ and coprime integers
   $(u, v, d)$ ($d > 0$) satisfying $v^2 = u^3 - 432 m^2 d^6$, the lowest-terms numerators and
   common denominator $(x, y, z_0)$ of $(36 m d^3 \pm v)/(6 u d)$ satisfy $x^3 + y^3 = m z_0^3$
   with $(x, y, z_0)$ pairwise coprime and $q \mid z_0$ for every prime $q \mid m$ dividing $d$,
   specializing to $x^3 + y^3 = p^4 z^3$, $x^3 + y^3 = p^5 z^3$, and $x^3 + y^3 = m^4 z^3$ for
   squarefree $m$.
4. **Birational inversion (`walshBirationalX`, `walshBirationalY`, `walshTriple_injective`)**:
   recovers $(u/d^2, v/d^3)$ from $(x, y, z_0)$ so that distinct rational points yield distinct
   integer solutions.

## Main declarations

- `Papers.arxiv_2404_03970.IsThreePowerfulTriple`: pairwise coprime positive $3$-powerful
  triples satisfying $A + B = C$.
- `Papers.arxiv_2404_03970.exists_threePowerfulTriple_iff_cubic`: equivalence with
  $a x^3 + b y^3 = c z^3$ under radical divisibility and coprimality conditions.
- `Papers.arxiv_2404_03970.isThreePowerfulTriple_of_prime_pow_cubic`: specialization to
  $x^3 + y^3 = p^\mu z^3$ for $\mu \in \{1, 2\}$ and $p \mid z$.
- `Papers.arxiv_2404_03970.walshR1`, `walshR2`, `walshTriple`,
  `walshTriple_spec_of_cubeFree`: explicit lowest-terms construction of $(x, y, z_0)$ from
  $(u, v, d)$ on $Y^2 = X^3 - 432 m^2$.
- `Papers.arxiv_2404_03970.walshTriple_prime_pow_four`,
  `walshTriple_prime_pow_five`, `walshTriple_squarefree_pow_four`: specializations to
  $x^3 + y^3 = p^4 z^3$, $x^3 + y^3 = p^5 z^3$, and $x^3 + y^3 = m^4 z^3$.
- `Papers.arxiv_2404_03970.walshTriple_injective`: injectivity of $(u/d^2, v/d^3) \mapsto
  (x, y, z_0)$.

## Source correspondence

- `main.tex` (`arXiv:2404.03970`, Section 1 lines 163–179 and
  Section 2 lines 187–192):
  - Equation $a + b = c$ in coprime $3$-powerful numbers: `IsThreePowerfulTriple`,
    `exists_threePowerfulTriple_iff_cubic`, `isThreePowerfulTriple_of_prime_pow_cubic`.
  - Lowest-terms triple $(x, y, z)$ from $(u, v, d)$ on $Y^2 = X^3 - 432 p^2$: `walshR1`,
    `walshR2`, `walshTriple`, `walshTriple_spec_of_cubeFree`, `walshTriple_prime_pow_four`,
    `walshTriple_prime_pow_five`, `walshTriple_squarefree_pow_four`, `walshTriple_injective`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2404_03970

open UniqueFactorizationMonoid

/-! ### Erd\H{o}s' Equation on $3$-Powerful Numbers -/

section ThreePowerful

/-- A triple `(A, B, C)` of positive natural numbers is a *pairwise coprime $3$-powerful triple*
if `A`, `B`, `C` are $3$-full (`Nat.IsRFull 3`), pairwise coprime, and satisfy `A + B = C`. -/
def IsThreePowerfulTriple (A B C : ℕ) : Prop :=
  0 < A ∧ 0 < B ∧ 0 < C ∧
    PaperLib.Nat.IsRFull 3 A ∧ PaperLib.Nat.IsRFull 3 B ∧ PaperLib.Nat.IsRFull 3 C ∧
    Nat.Coprime A B ∧ Nat.Coprime B C ∧ Nat.Coprime A C ∧
    A + B = C

/-- Definitional unfolding of `IsThreePowerfulTriple`. -/
theorem isThreePowerfulTriple_def (A B C : ℕ) :
    IsThreePowerfulTriple A B C =
      (0 < A ∧ 0 < B ∧ 0 < C ∧
        PaperLib.Nat.IsRFull 3 A ∧ PaperLib.Nat.IsRFull 3 B ∧ PaperLib.Nat.IsRFull 3 C ∧
        Nat.Coprime A B ∧ Nat.Coprime B C ∧ Nat.Coprime A C ∧
        A + B = C) := by
  unfold IsThreePowerfulTriple
  rfl

private lemma isRFull_three_of_radical_dvd {a x : ℕ} (ha : 0 < a)
    (hrad : radical a ∣ x) : PaperLib.Nat.IsRFull 3 (a * x ^ 3) := by
  intro q hq hq_dvd
  have hqx : q ∣ x := by
    rcases hq.dvd_mul.mp hq_dvd with hqa | hqx3
    · have hq_rad : q ∣ radical a :=
        (dvd_radical_iff_of_irreducible hq ha.ne').mpr hqa
      exact dvd_trans hq_rad hrad
    · exact hq.dvd_of_dvd_pow hqx3
  exact dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd hqx 3) a

private lemma dvd_of_squarefree_of_prime_dvd {r x : ℕ} (hr_sq : Squarefree r) (hx : x ≠ 0)
    (hprime : ∀ p : ℕ, p.Prime → p ∣ r → p ∣ x) : r ∣ x := by
  induction r using Nat.strong_induction_on generalizing x with
  | ind r ih =>
    rcases eq_or_ne r 1 with rfl | hr1
    · exact one_dvd x
    · have hp : r.minFac.Prime := Nat.minFac_prime hr1
      have hpr : r.minFac ∣ r := Nat.minFac_dvd r
      have hpx : r.minFac ∣ x := hprime r.minFac hp hpr
      rcases hpr with ⟨r', hr_eq⟩
      rcases hpx with ⟨x', hx_eq⟩
      have hx_ne' : r.minFac * x' ≠ 0 := hx_eq ▸ hx
      have hx' : x' ≠ 0 := right_ne_zero_of_mul hx_ne'
      have hr_sq' : Squarefree (r.minFac * r') := hr_eq ▸ hr_sq
      have hr'_sq : Squarefree r' := hr_sq'.of_mul_right
      have hr'_lt : r' < r := by
        rw [hr_eq]
        exact lt_mul_of_one_lt_left (Nat.pos_of_ne_zero hr'_sq.ne_zero) hp.one_lt
      rw [hr_eq, hx_eq]
      refine mul_dvd_mul_left r.minFac (ih r' hr'_lt hr'_sq hx' fun q hq hqr' => ?_)
      have hqr : q ∣ r := hr_eq ▸ dvd_mul_of_dvd_right hqr' r.minFac
      have hqx_mul : q ∣ r.minFac * x' := hx_eq ▸ hprime q hq hqr
      refine (hq.dvd_mul.mp hqx_mul).resolve_left fun hqp => ?_
      have hpq : q = r.minFac := (Nat.prime_dvd_prime_iff_eq hq hp).mp hqp
      rw [hpq] at hqr'
      exact hp.not_isUnit (hr_sq' r.minFac (mul_dvd_mul_left r.minFac hqr'))

private lemma cube_decomp_of_isRFull_three {A : ℕ} (hA : 0 < A)
    (hfull : PaperLib.Nat.IsRFull 3 A) :
    ∃ a x : ℕ, 0 < a ∧ 0 < x ∧ A = a * x ^ 3 ∧ radical a ∣ x := by
  let a : ℕ := ∏ p ∈ A.primeFactors, p ^ (A.factorization p % 3)
  let x : ℕ := ∏ p ∈ A.primeFactors, p ^ (A.factorization p / 3)
  have ha_pos : 0 < a :=
    Finset.prod_pos fun p hp => pow_pos (Nat.prime_of_mem_primeFactors hp).pos _
  have hx_pos : 0 < x :=
    Finset.prod_pos fun p hp => pow_pos (Nat.prime_of_mem_primeFactors hp).pos _
  refine ⟨a, x, ha_pos, hx_pos, ?_, ?_⟩
  · have hprod_ne : (A.factorization.prod fun p e => p ^ e) ≠ 0 := by
      rw [Finsupp.prod]
      exact Finset.prod_ne_zero_iff.mpr fun p hp =>
        pow_ne_zero _ (Nat.prime_of_mem_primeFactors (Nat.support_factorization A ▸ hp)).ne_zero
    have hself : A.factorization.prod (fun p e => p ^ e) = A := by
      refine Nat.eq_of_factorization_eq hprod_ne hA.ne' fun p => ?_
      have hfac := Nat.factorization_prod_pow_eq_self fun q hq =>
        Nat.prime_of_mem_primeFactors (Nat.support_factorization A ▸ hq)
      exact congrFun (congrArg DFunLike.coe hfac) p
    conv_lhs => rw [← hself]
    rw [Finsupp.prod, Nat.support_factorization]
    dsimp only [a, x]
    rw [← Finset.prod_pow, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun p _ => ?_
    rw [← pow_mul, ← pow_add, Nat.mod_add_div']
  · rw [radical]
    refine Finset.prod_primes_dvd x (fun p hp =>
      irreducible_iff_prime.mp (irreducible_of_normalized_factor p (mem_primeFactors.mp hp))) ?_
    intro p hp
    have hpa : p ∣ a := dvd_of_mem_normalizedFactors (mem_primeFactors.mp hp)
    have hp_prime : p.Prime := Nat.prime_iff.mpr
      (irreducible_iff_prime.mp (irreducible_of_normalized_factor p (mem_primeFactors.mp hp)))
    have hmemA : p ∈ A.primeFactors := by
      by_contra hnot
      have hndvd : ¬ p ∣ a := by
        dsimp only [a]
        intro hdvd_prod
        generalize hS : A.primeFactors = S at hdvd_prod hnot
        have hmemS : ∀ q ∈ S, q.Prime := fun q hq =>
          Nat.prime_of_mem_primeFactors (hS ▸ hq)
        clear hS
        induction S using Finset.induction_on with
        | empty =>
          simp only [Finset.prod_empty] at hdvd_prod
          exact hp_prime.not_dvd_one hdvd_prod
        | @insert q s hqs ih =>
          rw [Finset.prod_insert hqs] at hdvd_prod
          rcases hp_prime.dvd_mul.mp hdvd_prod with hq_dvd | hs_dvd
          · have hq : q.Prime := hmemS q (Finset.mem_insert_self q s)
            have hpq : p = q :=
              (Nat.prime_dvd_prime_iff_eq hp_prime hq).mp (hp_prime.dvd_of_dvd_pow hq_dvd)
            subst hpq
            exact hnot (Finset.mem_insert_self p s)
          · exact ih hs_dvd (fun hmem => hnot (Finset.mem_insert_of_mem hmem))
              (fun r hr => hmemS r (Finset.mem_insert_of_mem hr))
      exact hndvd hpa
    have hpA : p ∣ A := Nat.dvd_of_mem_primeFactors hmemA
    have h3_le : 3 ≤ A.factorization p :=
      (PaperLib.Nat.isRFull_iff_le_factorization hA.ne').mp hfull p hp_prime hpA
    have h1_le : 1 ≤ A.factorization p / 3 := by omega
    calc p = p ^ 1 := (pow_one p).symm
      _ ∣ p ^ (A.factorization p / 3) := pow_dvd_pow p h1_le
      _ ∣ x := Finset.dvd_prod_of_mem _ hmemA

/-- **Characterization of coprime $3$-powerful triples** (`arXiv:2404.03970`, Section 1):
positive integers `A`, `B`, `C` form a pairwise coprime $3$-powerful triple with `A + B = C` if
and only if `A = a * x ^ 3`, `B = b * y ^ 3`, `C = c * z ^ 3` for positive integers
`a, b, c, x, y, z` satisfying `a * x ^ 3 + b * y ^ 3 = c * z ^ 3`, `radical a ∣ x`,
`radical b ∣ y`, `radical c ∣ z`, and `Nat.Coprime (a * x) (b * y)`. -/
theorem exists_threePowerfulTriple_iff_cubic (A B C : ℕ) :
    IsThreePowerfulTriple A B C ↔
      ∃ a b c x y z : ℕ,
        0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < x ∧ 0 < y ∧ 0 < z ∧
        A = a * x ^ 3 ∧ B = b * y ^ 3 ∧ C = c * z ^ 3 ∧
        a * x ^ 3 + b * y ^ 3 = c * z ^ 3 ∧
        radical a ∣ x ∧ radical b ∣ y ∧ radical c ∣ z ∧
        Nat.Coprime (a * x) (b * y) := by
  constructor
  · rintro ⟨hA, hB, hC, hfA, hfB, hfC, hAB, _, _, hsum⟩
    obtain ⟨a, x, ha, hx, rfl, hradA⟩ := cube_decomp_of_isRFull_three hA hfA
    obtain ⟨b, y, hb, hy, rfl, hradB⟩ := cube_decomp_of_isRFull_three hB hfB
    obtain ⟨c, z, hc, hz, rfl, hradC⟩ := cube_decomp_of_isRFull_three hC hfC
    refine ⟨a, b, c, x, y, z, ha, hb, hc, hx, hy, hz, rfl, rfl, rfl, hsum,
      hradA, hradB, hradC, ?_⟩
    have h1 : Nat.Coprime a b := (hAB.coprime_dvd_left (dvd_mul_right a _)).coprime_dvd_right
      (dvd_mul_right b _)
    have h2 : Nat.Coprime a y :=
      (Nat.coprime_pow_right_iff (by omega) a y).mp
        ((hAB.coprime_dvd_left (dvd_mul_right a _)).coprime_dvd_right (dvd_mul_left (y ^ 3) b))
    have h3 : Nat.Coprime x b :=
      (Nat.coprime_pow_left_iff (by omega) x b).mp
        ((hAB.coprime_dvd_left (dvd_mul_left (x ^ 3) a)).coprime_dvd_right (dvd_mul_right b _))
    have h4 : Nat.Coprime x y := by
      have hxy3 : Nat.Coprime (x ^ 3) (y ^ 3) :=
        (hAB.coprime_dvd_left (dvd_mul_left (x ^ 3) a)).coprime_dvd_right (dvd_mul_left (y ^ 3) b)
      exact (Nat.coprime_pow_left_iff (by omega) x y).mp
        ((Nat.coprime_pow_right_iff (by omega) (x ^ 3) y).mp hxy3)
    exact (h1.mul_right h2).mul_left (h3.mul_right h4)
  · rintro ⟨a, b, c, x, y, z, ha, hb, hc, hx, hy, hz, rfl, rfl, rfl, hsum,
      hradA, hradB, hradC, hcop⟩
    have hA : 0 < a * x ^ 3 := mul_pos ha (pow_pos hx 3)
    have hB : 0 < b * y ^ 3 := mul_pos hb (pow_pos hy 3)
    have hC : 0 < c * z ^ 3 := mul_pos hc (pow_pos hz 3)
    have h1 : Nat.Coprime a b := (hcop.coprime_dvd_left (dvd_mul_right a x)).coprime_dvd_right
      (dvd_mul_right b y)
    have h2 : Nat.Coprime a y := (hcop.coprime_dvd_left (dvd_mul_right a x)).coprime_dvd_right
      (dvd_mul_left y b)
    have h3 : Nat.Coprime x b := (hcop.coprime_dvd_left (dvd_mul_left x a)).coprime_dvd_right
      (dvd_mul_right b y)
    have h4 : Nat.Coprime x y := (hcop.coprime_dvd_left (dvd_mul_left x a)).coprime_dvd_right
      (dvd_mul_left y b)
    have hAB : Nat.Coprime (a * x ^ 3) (b * y ^ 3) :=
      (h1.mul_right (h2.pow_right 3)).mul_left ((h3.pow_left 3).mul_right (h4.pow 3 3))
    have hAC : Nat.Coprime (a * x ^ 3) (c * z ^ 3) := by
      rw [← hsum]
      exact Nat.coprime_self_add_right.mpr hAB
    have hBC : Nat.Coprime (b * y ^ 3) (c * z ^ 3) := by
      rw [← hsum, add_comm]
      exact Nat.coprime_self_add_right.mpr hAB.symm
    exact ⟨hA, hB, hC,
      isRFull_three_of_radical_dvd ha hradA,
      isRFull_three_of_radical_dvd hb hradB,
      isRFull_three_of_radical_dvd hc hradC,
      hAB, hBC, hAC, hsum⟩

/-- **Specialization to $x^3 + y^3 = p^\mu z^3$** (`arXiv:2404.03970`, Section 1):
if `p` is prime, `1 ≤ μ`, `0 < x`, `0 < y`, `0 < z`, `Nat.Coprime x y`, `p ∣ z`, and
`x ^ 3 + y ^ 3 = p ^ μ * z ^ 3`, then `(x ^ 3, y ^ 3, p ^ μ * z ^ 3)` is a pairwise coprime
$3$-powerful triple. -/
theorem isThreePowerfulTriple_of_prime_pow_cubic {p μ x y z : ℕ} (hp : p.Prime) (hμ : 1 ≤ μ)
    (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) (hcop : Nat.Coprime x y) (hpz : p ∣ z)
    (heq : x ^ 3 + y ^ 3 = p ^ μ * z ^ 3) :
    IsThreePowerfulTriple (x ^ 3) (y ^ 3) (p ^ μ * z ^ 3) := by
  rw [exists_threePowerfulTriple_iff_cubic]
  refine ⟨1, 1, p ^ μ, x, y, z, Nat.one_pos, Nat.one_pos, pow_pos hp.pos μ, hx, hy, hz,
    (one_mul _).symm, (one_mul _).symm, rfl, by simpa using heq,
    by simp, by simp, ?_, by simpa using hcop⟩
  rw [radical_pow p (by omega), radical_of_prime hp.prime, normalize_eq]
  exact hpz

/-- Integer version of the $3$-powerful triple construction: any pairwise coprime nonzero
integer solution `(x, y, z)` to `x ^ 3 + y ^ 3 = p ^ μ * z ^ 3` with `1 ≤ μ` and `p ∣ z`
produces nonzero pairwise coprime $3$-full integers `(x ^ 3, y ^ 3, p ^ μ * z ^ 3)`. -/
theorem int_isRFull_three_of_prime_pow_cubic {p : ℕ} {μ : ℕ} {x y z : ℤ} (hp : p.Prime)
    (hμ : 1 ≤ μ) (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0)
    (hcop : IsCoprime x y) (hpz : (p : ℤ) ∣ z)
    (heq : x ^ 3 + y ^ 3 = (p : ℤ) ^ μ * z ^ 3) :
    x ^ 3 ≠ 0 ∧ y ^ 3 ≠ 0 ∧ (p : ℤ) ^ μ * z ^ 3 ≠ 0 ∧
      PaperLib.Int.IsRFull 3 (x ^ 3) ∧ PaperLib.Int.IsRFull 3 (y ^ 3) ∧
      PaperLib.Int.IsRFull 3 ((p : ℤ) ^ μ * z ^ 3) ∧
      IsCoprime (x ^ 3) (y ^ 3) ∧
      IsCoprime (y ^ 3) ((p : ℤ) ^ μ * z ^ 3) ∧
      IsCoprime (x ^ 3) ((p : ℤ) ^ μ * z ^ 3) := by
  have hx3 : x ^ 3 ≠ 0 := pow_ne_zero 3 hx
  have hy3 : y ^ 3 ≠ 0 := pow_ne_zero 3 hy
  have hz3 : (p : ℤ) ^ μ * z ^ 3 ≠ 0 :=
    mul_ne_zero (pow_ne_zero μ (Int.natCast_ne_zero.mpr hp.ne_zero)) (pow_ne_zero 3 hz)
  have h1 : PaperLib.Int.IsRFull 3 (x ^ 3) := by
    rw [PaperLib.Int.isRFull_natAbs_iff, Int.natAbs_pow]
    have h := isRFull_three_of_radical_dvd Nat.one_pos (by simp : radical 1 ∣ x.natAbs)
    rwa [one_mul] at h
  have h2 : PaperLib.Int.IsRFull 3 (y ^ 3) := by
    rw [PaperLib.Int.isRFull_natAbs_iff, Int.natAbs_pow]
    have h := isRFull_three_of_radical_dvd Nat.one_pos (by simp : radical 1 ∣ y.natAbs)
    rwa [one_mul] at h
  have h3 : PaperLib.Int.IsRFull 3 ((p : ℤ) ^ μ * z ^ 3) := by
    rw [PaperLib.Int.isRFull_natAbs_iff, Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_pow,
      Int.natAbs_natCast]
    refine isRFull_three_of_radical_dvd (pow_pos hp.pos μ) ?_
    rw [radical_pow p (by omega), radical_of_prime hp.prime, normalize_eq]
    exact Int.ofNat_dvd_left.mp hpz
  have hc12 : IsCoprime (x ^ 3) (y ^ 3) := hcop.pow
  have hc13 : IsCoprime (x ^ 3) ((p : ℤ) ^ μ * z ^ 3) := by
    rw [← heq]
    have h := hc12.add_mul_right_right 1
    simpa [add_comm] using h
  have hc23 : IsCoprime (y ^ 3) ((p : ℤ) ^ μ * z ^ 3) := by
    rw [← heq]
    have h := hc12.symm.add_mul_right_right 1
    simpa using h
  exact ⟨hx3, hy3, hz3, h1, h2, h3, hc12, hc23, hc13⟩

end ThreePowerful

/-! ### Explicit Rational-Point Descent on $Y^2 = X^3 - 432 m^2$ -/

section Descent

/-- First rational coordinate `(36 * m * d ^ 3 + v) / (6 * u * d)` associated with a point
`(u / d ^ 2, v / d ^ 3)` on `Y ^ 2 = X ^ 3 - 432 * m ^ 2`. -/
@[expose] def walshR1 (m : ℕ) (u v d : ℤ) : ℚ :=
  (36 * (m : ℚ) * (d : ℚ) ^ 3 + (v : ℚ)) / (6 * (u : ℚ) * (d : ℚ))

/-- Second rational coordinate `(36 * m * d ^ 3 - v) / (6 * u * d)` associated with a point
`(u / d ^ 2, v / d ^ 3)` on `Y ^ 2 = X ^ 3 - 432 * m ^ 2`. -/
@[expose] def walshR2 (m : ℕ) (u v d : ℤ) : ℚ :=
  (36 * (m : ℚ) * (d : ℚ) ^ 3 - (v : ℚ)) / (6 * (u : ℚ) * (d : ℚ))

/-- Lowest-terms triple `(x, y, z₀)` extracted from `walshR1 m u v d` and `walshR2 m u v d`:
`x = (walshR1 m u v d).num`, `y = (walshR2 m u v d).num`, and
`z₀ = ((walshR1 m u v d).den : ℤ)`. -/
@[expose] def walshTriple (m : ℕ) (u v d : ℤ) : ℤ × ℤ × ℤ :=
  ((walshR1 m u v d).num, (walshR2 m u v d).num, ((walshR1 m u v d).den : ℤ))

/-- Defining equation for `walshR1`. -/
theorem walshR1_def (m : ℕ) (u v d : ℤ) :
    walshR1 m u v d = (36 * (m : ℚ) * (d : ℚ) ^ 3 + (v : ℚ)) / (6 * (u : ℚ) * (d : ℚ)) :=
  rfl

/-- Defining equation for `walshR2`. -/
theorem walshR2_def (m : ℕ) (u v d : ℤ) :
    walshR2 m u v d = (36 * (m : ℚ) * (d : ℚ) ^ 3 - (v : ℚ)) / (6 * (u : ℚ) * (d : ℚ)) :=
  rfl

/-- Fundamental algebraic identity: `(walshR1 m u v d) ^ 3 + (walshR2 m u v d) ^ 3 = m`
whenever `v ^ 2 = u ^ 3 - 432 * m ^ 2 * d ^ 6` and `u ≠ 0`, `d ≠ 0`. -/
theorem walshR1_pow_three_add_walshR2_pow_three {m : ℕ} {u v d : ℤ}
    (hu : u ≠ 0) (hd : d ≠ 0)
    (heq : v ^ 2 = u ^ 3 - 432 * (m : ℤ) ^ 2 * d ^ 6) :
    (walshR1 m u v d) ^ 3 + (walshR2 m u v d) ^ 3 = (m : ℚ) := by
  have huq : (u : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hu
  have hdq : (d : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hd
  have hden : (6 * (u : ℚ) * (d : ℚ)) ^ 3 ≠ 0 :=
    pow_ne_zero 3 (mul_ne_zero (mul_ne_zero (by norm_num) huq) hdq)
  have heqq : (v : ℚ) ^ 2 = (u : ℚ) ^ 3 - 432 * (m : ℚ) ^ 2 * (d : ℚ) ^ 6 := by
    exact_mod_cast heq
  rw [walshR1_def, walshR2_def, div_pow, div_pow, ← add_div, div_eq_iff hden]
  calc (36 * (m : ℚ) * (d : ℚ) ^ 3 + (v : ℚ)) ^ 3 +
        (36 * (m : ℚ) * (d : ℚ) ^ 3 - (v : ℚ)) ^ 3
      = 72 * (m : ℚ) * (d : ℚ) ^ 3 * (1296 * (m : ℚ) ^ 2 * (d : ℚ) ^ 6 + 3 * (v : ℚ) ^ 2) := by
        ring
    _ = 72 * (m : ℚ) * (d : ℚ) ^ 3 *
          (1296 * (m : ℚ) ^ 2 * (d : ℚ) ^ 6 +
            3 * ((u : ℚ) ^ 3 - 432 * (m : ℚ) ^ 2 * (d : ℚ) ^ 6)) := by
        rw [heqq]
    _ = (m : ℚ) * (6 * (u : ℚ) * (d : ℚ)) ^ 3 := by ring

private lemma rat_den_eq_of_pow_three_add_eq_int {r₁ r₂ : ℚ} {m : ℤ}
    (h : r₁ ^ 3 + r₂ ^ 3 = (m : ℚ)) : r₁.den = r₂.den := by
  have hd1 : (r₁.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr r₁.den_nz
  have hd2 : (r₂.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr r₂.den_nz
  have hq : ((r₁.num : ℚ) / r₁.den) ^ 3 + ((r₂.num : ℚ) / r₂.den) ^ 3 = (m : ℚ) := by
    rwa [Rat.num_div_den, Rat.num_div_den]
  have hint_q : ((r₁.num ^ 3 * (r₂.den : ℤ) ^ 3 + r₂.num ^ 3 * (r₁.den : ℤ) ^ 3 : ℤ) : ℚ) =
      ((m * (r₁.den : ℤ) ^ 3 * (r₂.den : ℤ) ^ 3 : ℤ) : ℚ) := by
    push_cast
    field_simp [hd1, hd2] at hq
    linarith
  have hint : r₁.num ^ 3 * (r₂.den : ℤ) ^ 3 + r₂.num ^ 3 * (r₁.den : ℤ) ^ 3 =
      m * (r₁.den : ℤ) ^ 3 * (r₂.den : ℤ) ^ 3 :=
    Int.cast_injective hint_q
  have h1_dvd_2 : r₁.den ∣ r₂.den := by
    have hdvd_z : ((r₁.den : ℤ) ^ 3) ∣ r₁.num ^ 3 * (r₂.den : ℤ) ^ 3 := by
      refine ⟨m * (r₂.den : ℤ) ^ 3 - r₂.num ^ 3, ?_⟩
      linarith
    have hdvd_n : r₁.den ^ 3 ∣ r₁.num.natAbs ^ 3 * r₂.den ^ 3 := by
      have := Int.ofNat_dvd_left.mp hdvd_z
      simpa [Int.natAbs_mul, Int.natAbs_pow] using this
    have hcop1 : Nat.Coprime (r₁.den ^ 3) (r₁.num.natAbs ^ 3) :=
      r₁.reduced.symm.pow 3 3
    exact (Nat.pow_dvd_pow_iff (by omega)).mp (hcop1.dvd_of_dvd_mul_left hdvd_n)
  have h2_dvd_1 : r₂.den ∣ r₁.den := by
    have hdvd_z : ((r₂.den : ℤ) ^ 3) ∣ r₂.num ^ 3 * (r₁.den : ℤ) ^ 3 := by
      refine ⟨m * (r₁.den : ℤ) ^ 3 - r₁.num ^ 3, ?_⟩
      linarith
    have hdvd_n : r₂.den ^ 3 ∣ r₂.num.natAbs ^ 3 * r₁.den ^ 3 := by
      have := Int.ofNat_dvd_left.mp hdvd_z
      simpa [Int.natAbs_mul, Int.natAbs_pow] using this
    have hcop2 : Nat.Coprime (r₂.den ^ 3) (r₂.num.natAbs ^ 3) :=
      r₂.reduced.symm.pow 3 3
    exact (Nat.pow_dvd_pow_iff (by omega)).mp (hcop2.dvd_of_dvd_mul_left hdvd_n)
  exact Nat.dvd_antisymm h1_dvd_2 h2_dvd_1

private lemma not_cube_eq_1728_mul_sq_of_isRFree_three {m : ℕ} (hm_gt : 1 < m)
    (hm_free : PaperLib.Nat.IsRFree 3 m) (u : ℕ) : u ^ 3 ≠ 1728 * m ^ 2 := by
  intro hu_nat
  have hm_pos : 0 < m := by omega
  obtain ⟨q, hq, hqm⟩ := Nat.exists_prime_and_dvd (by omega : m ≠ 1)
  have hvq_m_lt : m.factorization q < 3 :=
    (PaperLib.Nat.isRFree_iff_factorization_lt hm_pos.ne').mp hm_free q
  have hvq_m_ge : 1 ≤ m.factorization q :=
    (hq.dvd_iff_one_le_factorization hm_pos.ne').mp hqm
  have hfact : (u ^ 3).factorization q = (1728 * m ^ 2).factorization q := by
    rw [hu_nat]
  have h1728 : (1728 : ℕ) = 2 ^ 6 * 3 ^ 3 := by norm_num
  have hq1728 : 3 ∣ Nat.factorization 1728 q := by
    rw [h1728, Nat.factorization_mul (by norm_num) (by norm_num), Finsupp.add_apply,
      Nat.factorization_pow 2 6, Nat.factorization_pow 3 3,
      Finsupp.smul_apply, Finsupp.smul_apply, smul_eq_mul, smul_eq_mul]
    exact dvd_add ⟨2 * (2 : ℕ).factorization q, by ring⟩ ⟨(3 : ℕ).factorization q, by ring⟩
  have hmul : (1728 * m ^ 2).factorization q =
      Nat.factorization 1728 q + 2 * m.factorization q := by
    rw [Nat.factorization_mul (by norm_num) (pow_ne_zero 2 hm_pos.ne'), Finsupp.add_apply,
      Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
  have h3_dvd : 3 ∣ Nat.factorization 1728 q + 2 * m.factorization q := by
    refine ⟨u.factorization q, ?_⟩
    calc Nat.factorization 1728 q + 2 * m.factorization q
        = (1728 * m ^ 2).factorization q := hmul.symm
      _ = (u ^ 3).factorization q := hfact.symm
      _ = 3 * u.factorization q := by rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
  have h3_dvd_2m : 3 ∣ 2 * m.factorization q := (Nat.dvd_add_right hq1728).mp h3_dvd
  have h3_dvd_m : 3 ∣ m.factorization q :=
    (Nat.prime_three.coprime_iff_not_dvd.mpr (by decide)).dvd_of_dvd_mul_left h3_dvd_2m
  obtain ⟨k, hk⟩ := h3_dvd_m
  rcases eq_or_ne k 0 with rfl | hk0
  · omega
  · have : 3 ≤ k * 3 := Nat.le_mul_of_pos_left 3 (Nat.pos_of_ne_zero hk0)
    omega

/-- **Descent theorem for cube-free $m > 1$** (`arXiv:2404.03970`, Sections 1–2):
let `m > 1` be cube-free (`Nat.IsRFree 3 m`), and let `u, v, d` be integers with `0 < d`,
`u ≠ 0`, `Nat.Coprime (u * v).natAbs d.natAbs`, and `v ^ 2 = u ^ 3 - 432 * m ^ 2 * d ^ 6`.
Then `(x, y, z₀) = walshTriple m u v d` satisfies:
1. `x ^ 3 + y ^ 3 = m * z₀ ^ 3` with `x ≠ 0`, `y ≠ 0`, `0 < z₀`;
2. `(x, y, z₀)` are pairwise coprime (`IsCoprime x y`, `IsCoprime x z₀`, `IsCoprime y z₀`);
3. for every prime `q ∣ m` with `(q : ℤ) ∣ d`, we have `(q : ℤ) ∣ z₀`. -/
theorem walshTriple_spec_of_cubeFree {m : ℕ} (hm_gt : 1 < m) (hm_free : PaperLib.Nat.IsRFree 3 m)
    {u v d : ℤ} (hd_pos : 0 < d) (hu : u ≠ 0)
    (hcop : Nat.Coprime (u * v).natAbs d.natAbs)
    (heq : v ^ 2 = u ^ 3 - 432 * (m : ℤ) ^ 2 * d ^ 6) :
    let (x, y, z₀) := walshTriple m u v d
    x ^ 3 + y ^ 3 = (m : ℤ) * z₀ ^ 3 ∧
      x ≠ 0 ∧ y ≠ 0 ∧ 0 < z₀ ∧
      IsCoprime x y ∧ IsCoprime x z₀ ∧ IsCoprime y z₀ ∧
      ∀ q : ℕ, q.Prime → q ∣ m → (q : ℤ) ∣ d → (q : ℤ) ∣ z₀ := by
  dsimp only [walshTriple]
  set r₁ := walshR1 m u v d
  set r₂ := walshR2 m u v d
  have hsum_q : r₁ ^ 3 + r₂ ^ 3 = ((m : ℤ) : ℚ) :=
    walshR1_pow_three_add_walshR2_pow_three hu hd_pos.ne' heq
  have hden_eq : r₁.den = r₂.den := rat_den_eq_of_pow_three_add_eq_int hsum_q
  have hz_pos_nat : 0 < r₁.den := r₁.den_pos
  have hz_pos : (0 : ℤ) < (r₁.den : ℤ) := Nat.cast_pos.mpr hz_pos_nat
  have hden_ne : (r₁.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr r₁.den_nz
  have hq : ((r₁.num : ℚ) / r₁.den) ^ 3 + ((r₂.num : ℚ) / r₁.den) ^ 3 = (m : ℚ) := by
    have hr1 : (r₁.num : ℚ) / r₁.den = r₁ := Rat.num_div_den r₁
    have hr2 : (r₂.num : ℚ) / r₁.den = r₂ := by
      rw [hden_eq]; exact Rat.num_div_den r₂
    rw [hr1, hr2]; exact hsum_q
  have hcube_q : ((r₁.num ^ 3 + r₂.num ^ 3 : ℤ) : ℚ) =
      (((m : ℤ) * (r₁.den : ℤ) ^ 3 : ℤ) : ℚ) := by
    push_cast
    field_simp [hden_ne] at hq
    linarith
  have hcube : r₁.num ^ 3 + r₂.num ^ 3 = (m : ℤ) * (r₁.den : ℤ) ^ 3 :=
    Int.cast_injective hcube_q
  have hcop_xz : IsCoprime r₁.num (r₁.den : ℤ) :=
    Int.isCoprime_iff_nat_coprime.mpr r₁.reduced
  have hcop_yz : IsCoprime r₂.num (r₁.den : ℤ) := by
    rw [hden_eq]
    exact Int.isCoprime_iff_nat_coprime.mpr r₂.reduced
  have hcop_xy : IsCoprime r₁.num r₂.num := by
    rw [Int.isCoprime_iff_nat_coprime]
    refine Nat.coprime_of_dvd fun q hq hqx hqy => ?_
    have hq3_x : (q : ℤ) ^ 3 ∣ r₁.num ^ 3 := pow_dvd_pow_of_dvd (Int.ofNat_dvd_left.mpr hqx) 3
    have hq3_y : (q : ℤ) ^ 3 ∣ r₂.num ^ 3 := pow_dvd_pow_of_dvd (Int.ofNat_dvd_left.mpr hqy) 3
    have hq3_rhs : (q : ℤ) ^ 3 ∣ (m : ℤ) * (r₁.den : ℤ) ^ 3 := by
      rw [← hcube]; exact dvd_add hq3_x hq3_y
    have hq3_nat : q ^ 3 ∣ m * r₁.den ^ 3 := by
      have := Int.ofNat_dvd_left.mp hq3_rhs
      simpa [Int.natAbs_mul, Int.natAbs_pow] using this
    have hq_dvd_z : q ∣ r₁.den := by
      by_contra hndvd
      have hcop_qz : Nat.Coprime (q ^ 3) (r₁.den ^ 3) :=
        (hq.coprime_iff_not_dvd.mpr hndvd).pow 3 3
      exact hm_free q hq (hcop_qz.dvd_of_dvd_mul_right hq3_nat)
    have hq_not_x : ¬ q ∣ r₁.num.natAbs := by
      intro hqx'
      have hdvd1 : q ∣ 1 := by
        simpa [Nat.Coprime.gcd_eq_one r₁.reduced] using Nat.dvd_gcd hqx' hq_dvd_z
      exact hq.not_dvd_one hdvd1
    exact hq_not_x hqx
  have hden0 : 6 * (u : ℚ) * (d : ℚ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) (Int.cast_ne_zero.mpr hu))
      (Int.cast_ne_zero.mpr hd_pos.ne')
  have hx_ne : r₁.num ≠ 0 := by
    intro h0
    have hr1_0 : r₁ = 0 := Rat.num_eq_zero.mp h0
    have hv_eq : v = -36 * (m : ℤ) * d ^ 3 := by
      have hnum0 : (36 * (m : ℚ) * (d : ℚ) ^ 3 + (v : ℚ)) / (6 * (u : ℚ) * (d : ℚ)) = 0 := hr1_0
      have : 36 * (m : ℚ) * (d : ℚ) ^ 3 + (v : ℚ) = 0 :=
        (div_eq_zero_iff.mp hnum0).resolve_right hden0
      have : (v : ℚ) = ((-36 * (m : ℤ) * d ^ 3 : ℤ) : ℚ) := by push_cast; linarith
      exact Int.cast_injective this
    have hd_one : d.natAbs = 1 := by
      have hd_dvd_v : d.natAbs ∣ v.natAbs :=
        Int.natAbs_dvd_natAbs.mpr ⟨-36 * (m : ℤ) * d ^ 2, by linarith⟩
      have hd_dvd_uv : d.natAbs ∣ (u * v).natAbs := by
        rw [Int.natAbs_mul]; exact dvd_mul_of_dvd_right hd_dvd_v _
      have hdvd1 : d.natAbs ∣ 1 := by
        simpa [Nat.Coprime.gcd_eq_one hcop] using Nat.dvd_gcd hd_dvd_uv dvd_rfl
      exact Nat.dvd_one.mp hdvd1
    have hd_eq_one : d = 1 := by omega
    subst hd_eq_one
    rw [hv_eq] at heq
    have hu_nat : u.natAbs ^ 3 = 1728 * m ^ 2 := by
      have h1 : u ^ 3 = 1728 * (m : ℤ) ^ 2 := by linarith
      have := congrArg Int.natAbs h1
      simpa [Int.natAbs_pow, Int.natAbs_mul] using this
    exact not_cube_eq_1728_mul_sq_of_isRFree_three hm_gt hm_free u.natAbs hu_nat
  have hy_ne : r₂.num ≠ 0 := by
    intro h0
    have hr2_0 : r₂ = 0 := Rat.num_eq_zero.mp h0
    have hv_eq : v = 36 * (m : ℤ) * d ^ 3 := by
      have hnum0 : (36 * (m : ℚ) * (d : ℚ) ^ 3 - (v : ℚ)) / (6 * (u : ℚ) * (d : ℚ)) = 0 := hr2_0
      have : 36 * (m : ℚ) * (d : ℚ) ^ 3 - (v : ℚ) = 0 :=
        (div_eq_zero_iff.mp hnum0).resolve_right hden0
      have : (v : ℚ) = ((36 * (m : ℤ) * d ^ 3 : ℤ) : ℚ) := by push_cast; linarith
      exact Int.cast_injective this
    have hd_one : d.natAbs = 1 := by
      have hd_dvd_v : d.natAbs ∣ v.natAbs :=
        Int.natAbs_dvd_natAbs.mpr ⟨36 * (m : ℤ) * d ^ 2, by linarith⟩
      have hd_dvd_uv : d.natAbs ∣ (u * v).natAbs := by
        rw [Int.natAbs_mul]; exact dvd_mul_of_dvd_right hd_dvd_v _
      have hdvd1 : d.natAbs ∣ 1 := by
        simpa [Nat.Coprime.gcd_eq_one hcop] using Nat.dvd_gcd hd_dvd_uv dvd_rfl
      exact Nat.dvd_one.mp hdvd1
    have hd_eq_one : d = 1 := by omega
    subst hd_eq_one
    rw [hv_eq] at heq
    have hu_nat : u.natAbs ^ 3 = 1728 * m ^ 2 := by
      have h1 : u ^ 3 = 1728 * (m : ℤ) ^ 2 := by linarith
      have := congrArg Int.natAbs h1
      simpa [Int.natAbs_pow, Int.natAbs_mul] using this
    exact not_cube_eq_1728_mul_sq_of_isRFree_three hm_gt hm_free u.natAbs hu_nat
  refine ⟨hcube, hx_ne, hy_ne, hz_pos, hcop_xy, hcop_xz, hcop_yz, ?_⟩
  intro q hq _ hqd
  have hcross_q : (((36 * (m : ℤ) * d ^ 3 + v) * (r₁.den : ℤ) : ℤ) : ℚ) =
      ((6 * u * d * r₁.num : ℤ) : ℚ) := by
    have hr1 : (r₁.num : ℚ) / r₁.den =
        (36 * (m : ℚ) * (d : ℚ) ^ 3 + (v : ℚ)) / (6 * (u : ℚ) * (d : ℚ)) := Rat.num_div_den r₁
    push_cast
    field_simp [hden_ne, hden0] at hr1
    linarith
  have hcross : (36 * (m : ℤ) * d ^ 3 + v) * (r₁.den : ℤ) = 6 * u * d * r₁.num :=
    Int.cast_injective hcross_q
  have hq_dvd_rhs : (q : ℤ) ∣ (36 * (m : ℤ) * d ^ 3 + v) * (r₁.den : ℤ) := by
    rw [hcross]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hqd _) _
  have hq_not_lhs : ¬ (q : ℤ) ∣ (36 * (m : ℤ) * d ^ 3 + v) := by
    intro hq_sum
    have hq_v : (q : ℤ) ∣ v := by
      have hq_36 : (q : ℤ) ∣ 36 * (m : ℤ) * d ^ 3 :=
        dvd_mul_of_dvd_right (dvd_pow hqd (by decide)) _
      simpa using dvd_sub hq_sum hq_36
    have hq_uv : q ∣ (u * v).natAbs := by
      rw [Int.natAbs_mul]; exact dvd_mul_of_dvd_right (Int.ofNat_dvd_left.mp hq_v) _
    have hq_d : q ∣ d.natAbs := Int.ofNat_dvd_left.mp hqd
    have hdvd1 : q ∣ 1 := by simpa [Nat.Coprime.gcd_eq_one hcop] using Nat.dvd_gcd hq_uv hq_d
    exact hq.not_dvd_one hdvd1
  have hq_prime_z : Prime (q : ℤ) := Nat.prime_iff_prime_int.mp hq
  exact (hq_prime_z.dvd_or_dvd hq_dvd_rhs).resolve_left hq_not_lhs

/-- **Prime case $x^3 + y^3 = p^4 z^3$** (`arXiv:2404.03970`, Theorem 1.1 & Section 2):
for a prime `p` and coprime integers `u, v, d` (`0 < d`, `u ≠ 0`) with
`v ^ 2 = u ^ 3 - 432 * p ^ 2 * d ^ 6` and `(p : ℤ) ∣ d`, setting `(x, y, z₀) = walshTriple p u v d`
and `z = z₀ / p` produces pairwise coprime nonzero integers `(x, y, z)` solving
`x ^ 3 + y ^ 3 = p ^ 4 * z ^ 3`. -/
theorem walshTriple_prime_pow_four {p : ℕ} (hp : p.Prime) {u v d : ℤ}
    (hd_pos : 0 < d) (hu : u ≠ 0) (hcop : Nat.Coprime (u * v).natAbs d.natAbs)
    (heq : v ^ 2 = u ^ 3 - 432 * (p : ℤ) ^ 2 * d ^ 6) (hpd : (p : ℤ) ∣ d) :
    let (x, y, z₀) := walshTriple p u v d
    let z := z₀ / (p : ℤ)
    z₀ = (p : ℤ) * z ∧
      x ^ 3 + y ^ 3 = (p : ℤ) ^ 4 * z ^ 3 ∧
      x ≠ 0 ∧ y ≠ 0 ∧ 0 < z ∧
      IsCoprime x y ∧ IsCoprime x z ∧ IsCoprime y z := by
  have hm_free : PaperLib.Nat.IsRFree 3 p := PaperLib.Nat.isRFree_prime hp (by omega)
  have hspec := walshTriple_spec_of_cubeFree hp.one_lt hm_free hd_pos hu hcop heq
  dsimp only [walshTriple] at hspec ⊢
  obtain ⟨hcube, hx, hy, hz₀, hxy, hxz₀, hyz₀, hqdvd⟩ := hspec
  have hpz₀ : (p : ℤ) ∣ ((walshR1 p u v d).den : ℤ) := hqdvd p hp dvd_rfl hpd
  have hz₀_eq : ((walshR1 p u v d).den : ℤ) = (p : ℤ) * (((walshR1 p u v d).den : ℤ) / p) :=
    (Int.mul_ediv_cancel' hpz₀).symm
  have hp_pos : (0 : ℤ) < (p : ℤ) := Nat.cast_pos.mpr hp.pos
  have hz_pos : 0 < ((walshR1 p u v d).den : ℤ) / (p : ℤ) := by nlinarith
  refine ⟨hz₀_eq, ?_, hx, hy, hz_pos, hxy, ?_, ?_⟩
  · calc (walshR1 p u v d).num ^ 3 + (walshR2 p u v d).num ^ 3
        = (p : ℤ) * ((walshR1 p u v d).den : ℤ) ^ 3 := hcube
      _ = (p : ℤ) * ((p : ℤ) * (((walshR1 p u v d).den : ℤ) / p)) ^ 3 := by rw [← hz₀_eq]
      _ = (p : ℤ) ^ 4 * (((walshR1 p u v d).den : ℤ) / p) ^ 3 := by ring
  · rw [hz₀_eq] at hxz₀
    exact hxz₀.of_mul_right_right
  · rw [hz₀_eq] at hyz₀
    exact hyz₀.of_mul_right_right

/-- **Prime-square case $x^3 + y^3 = p^5 z^3$** (`arXiv:2404.03970`, Section 3):
for a prime `p` and coprime integers `u, v, d` (`0 < d`, `u ≠ 0`) with
`v ^ 2 = u ^ 3 - 432 * p ^ 4 * d ^ 6` and `(p : ℤ) ∣ d`, setting
`(x, y, z₀) = walshTriple (p ^ 2) u v d` and `z = z₀ / p` produces pairwise coprime nonzero
integers `(x, y, z)` solving `x ^ 3 + y ^ 3 = p ^ 5 * z ^ 3`. -/
theorem walshTriple_prime_pow_five {p : ℕ} (hp : p.Prime) {u v d : ℤ}
    (hd_pos : 0 < d) (hu : u ≠ 0) (hcop : Nat.Coprime (u * v).natAbs d.natAbs)
    (heq : v ^ 2 = u ^ 3 - 432 * (p : ℤ) ^ 4 * d ^ 6) (hpd : (p : ℤ) ∣ d) :
    let (x, y, z₀) := walshTriple (p ^ 2) u v d
    let z := z₀ / (p : ℤ)
    z₀ = (p : ℤ) * z ∧
      x ^ 3 + y ^ 3 = (p : ℤ) ^ 5 * z ^ 3 ∧
      x ≠ 0 ∧ y ≠ 0 ∧ 0 < z ∧
      IsCoprime x y ∧ IsCoprime x z ∧ IsCoprime y z := by
  have hm_free : PaperLib.Nat.IsRFree 3 (p ^ 2) := by
    rw [PaperLib.Nat.isRFree_iff]
    intro q hq hq3
    have hpq : q = p := (Nat.prime_dvd_prime_iff_eq hq hp).mp
      (hq.dvd_of_dvd_pow (dvd_trans (dvd_pow_self q (by decide)) hq3))
    subst hpq
    have hle : 3 ≤ 2 := (Nat.pow_dvd_pow_iff_le_right hp.one_lt).mp hq3
    omega
  have hp2_gt : 1 < p ^ 2 := one_lt_pow₀ hp.one_lt (by decide)
  have heq' : v ^ 2 = u ^ 3 - 432 * ((p ^ 2 : ℕ) : ℤ) ^ 2 * d ^ 6 := by push_cast; linarith
  have hspec := walshTriple_spec_of_cubeFree hp2_gt hm_free hd_pos hu hcop heq'
  dsimp only [walshTriple] at hspec ⊢
  obtain ⟨hcube, hx, hy, hz₀, hxy, hxz₀, hyz₀, hqdvd⟩ := hspec
  have hpz₀ : (p : ℤ) ∣ ((walshR1 (p ^ 2) u v d).den : ℤ) :=
    hqdvd p hp (dvd_pow_self p (by decide)) hpd
  have hz₀_eq : ((walshR1 (p ^ 2) u v d).den : ℤ) =
      (p : ℤ) * (((walshR1 (p ^ 2) u v d).den : ℤ) / p) :=
    (Int.mul_ediv_cancel' hpz₀).symm
  have hp_pos : (0 : ℤ) < (p : ℤ) := Nat.cast_pos.mpr hp.pos
  have hz_pos : 0 < ((walshR1 (p ^ 2) u v d).den : ℤ) / (p : ℤ) := by nlinarith
  refine ⟨hz₀_eq, ?_, hx, hy, hz_pos, hxy, ?_, ?_⟩
  · calc (walshR1 (p ^ 2) u v d).num ^ 3 + (walshR2 (p ^ 2) u v d).num ^ 3
        = ((p ^ 2 : ℕ) : ℤ) * ((walshR1 (p ^ 2) u v d).den : ℤ) ^ 3 := hcube
      _ = (p : ℤ) ^ 2 * ((p : ℤ) * (((walshR1 (p ^ 2) u v d).den : ℤ) / p)) ^ 3 := by
          push_cast; rw [← hz₀_eq]
      _ = (p : ℤ) ^ 5 * (((walshR1 (p ^ 2) u v d).den : ℤ) / p) ^ 3 := by ring
  · rw [hz₀_eq] at hxz₀
    exact hxz₀.of_mul_right_right
  · rw [hz₀_eq] at hyz₀
    exact hyz₀.of_mul_right_right

/-- **Squarefree case $x^3 + y^3 = m^4 z^3$** (`arXiv:2404.03970`, Section 2 remark):
for a squarefree integer `m > 1` and coprime integers `u, v, d` (`0 < d`, `u ≠ 0`) with
`v ^ 2 = u ^ 3 - 432 * m ^ 2 * d ^ 6` and `(m : ℤ) ∣ d`, setting `(x, y, z₀) = walshTriple m u v d`
and `z = z₀ / m` produces pairwise coprime nonzero integers `(x, y, z)` solving
`x ^ 3 + y ^ 3 = m ^ 4 * z ^ 3`. -/
theorem walshTriple_squarefree_pow_four {m : ℕ} (hm : Squarefree m) (hm_gt : 1 < m) {u v d : ℤ}
    (hd_pos : 0 < d) (hu : u ≠ 0) (hcop : Nat.Coprime (u * v).natAbs d.natAbs)
    (heq : v ^ 2 = u ^ 3 - 432 * (m : ℤ) ^ 2 * d ^ 6) (hmd : (m : ℤ) ∣ d) :
    let (x, y, z₀) := walshTriple m u v d
    let z := z₀ / (m : ℤ)
    z₀ = (m : ℤ) * z ∧
      x ^ 3 + y ^ 3 = (m : ℤ) ^ 4 * z ^ 3 ∧
      x ≠ 0 ∧ y ≠ 0 ∧ 0 < z ∧
      IsCoprime x y ∧ IsCoprime x z ∧ IsCoprime y z := by
  have hm_pos : 0 < m := by omega
  have hm_free : PaperLib.Nat.IsRFree 3 m :=
    (PaperLib.Nat.isRFree_two_iff_squarefree.mpr hm).mono (by omega)
  have hspec := walshTriple_spec_of_cubeFree hm_gt hm_free hd_pos hu hcop heq
  dsimp only [walshTriple] at hspec ⊢
  obtain ⟨hcube, hx, hy, hz₀, hxy, hxz₀, hyz₀, hqdvd⟩ := hspec
  have hmz₀_nat : m ∣ (walshR1 m u v d).den :=
    dvd_of_squarefree_of_prime_dvd hm (walshR1 m u v d).den_nz fun q hq hqm =>
      Int.ofNat_dvd.mp (hqdvd q hq hqm (dvd_trans (Int.ofNat_dvd.mpr hqm) hmd))
  have hmz₀ : (m : ℤ) ∣ ((walshR1 m u v d).den : ℤ) := Int.ofNat_dvd.mpr hmz₀_nat
  have hz₀_eq : ((walshR1 m u v d).den : ℤ) = (m : ℤ) * (((walshR1 m u v d).den : ℤ) / m) :=
    (Int.mul_ediv_cancel' hmz₀).symm
  have hm_pos_z : (0 : ℤ) < (m : ℤ) := Nat.cast_pos.mpr hm_pos
  have hz_pos : 0 < ((walshR1 m u v d).den : ℤ) / (m : ℤ) := by nlinarith
  refine ⟨hz₀_eq, ?_, hx, hy, hz_pos, hxy, ?_, ?_⟩
  · calc (walshR1 m u v d).num ^ 3 + (walshR2 m u v d).num ^ 3
        = (m : ℤ) * ((walshR1 m u v d).den : ℤ) ^ 3 := hcube
      _ = (m : ℤ) * ((m : ℤ) * (((walshR1 m u v d).den : ℤ) / m)) ^ 3 := by rw [← hz₀_eq]
      _ = (m : ℤ) ^ 4 * (((walshR1 m u v d).den : ℤ) / m) ^ 3 := by ring
  · rw [hz₀_eq] at hxz₀
    exact hxz₀.of_mul_right_right
  · rw [hz₀_eq] at hyz₀
    exact hyz₀.of_mul_right_right

/-! ### Birational Inversion and Injectivity -/

/-- Birational inverse formula recovering `u / d ^ 2` from `(x, y, z₀) = walshTriple m u v d`. -/
theorem walshBirationalX {m : ℕ} (hm : 0 < m) {u v d : ℤ} (hu : u ≠ 0) (hd : d ≠ 0)
    (heq : v ^ 2 = u ^ 3 - 432 * (m : ℤ) ^ 2 * d ^ 6) :
    let (x, y, z₀) := walshTriple m u v d
    (x : ℚ) + (y : ℚ) ≠ 0 ∧
      (u : ℚ) / (d : ℚ) ^ 2 = 12 * (m : ℚ) * (z₀ : ℚ) / ((x : ℚ) + (y : ℚ)) := by
  dsimp only [walshTriple]
  set r₁ := walshR1 m u v d
  set r₂ := walshR2 m u v d
  have hsum_q : r₁ ^ 3 + r₂ ^ 3 = ((m : ℤ) : ℚ) :=
    walshR1_pow_three_add_walshR2_pow_three hu hd heq
  have hden_eq : r₁.den = r₂.den := rat_den_eq_of_pow_three_add_eq_int hsum_q
  have hden_ne : (r₁.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr r₁.den_nz
  have huq : (u : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hu
  have hdq : (d : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hd
  have hmq : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hr1 : (r₁.num : ℚ) / r₁.den = r₁ := Rat.num_div_den r₁
  have hr2 : (r₂.num : ℚ) / r₁.den = r₂ := by rw [hden_eq]; exact Rat.num_div_den r₂
  have hadd : r₁ + r₂ = 12 * (m : ℚ) * (d : ℚ) ^ 2 / (u : ℚ) := by
    change walshR1 m u v d + walshR2 m u v d = _
    rw [walshR1_def, walshR2_def]
    field_simp [huq, hdq]
    ring
  have hadd_num : ((r₁.num : ℚ) + (r₂.num : ℚ)) / (r₁.den : ℚ) =
      12 * (m : ℚ) * (d : ℚ) ^ 2 / (u : ℚ) := by
    rw [add_div, hr1, hr2, hadd]
  have hxy_ne : (r₁.num : ℚ) + (r₂.num : ℚ) ≠ 0 := by
    intro h0
    rw [h0, zero_div] at hadd_num
    have hnum_zero : 12 * (m : ℚ) * (d : ℚ) ^ 2 = 0 :=
      (div_eq_zero_iff.mp hadd_num.symm).resolve_right huq
    have hnum_ne : 12 * (m : ℚ) * (d : ℚ) ^ 2 ≠ 0 :=
      mul_ne_zero (mul_ne_zero (by norm_num) hmq) (pow_ne_zero 2 hdq)
    exact hnum_ne hnum_zero
  refine ⟨hxy_ne, ?_⟩
  field_simp [hden_ne, huq, hdq, hxy_ne] at hadd_num ⊢
  linear_combination hadd_num

/-- Birational inverse formula recovering `v / d ^ 3` from `(x, y, z₀) = walshTriple m u v d`. -/
theorem walshBirationalY {m : ℕ} (hm : 0 < m) {u v d : ℤ} (hu : u ≠ 0) (hd : d ≠ 0)
    (heq : v ^ 2 = u ^ 3 - 432 * (m : ℤ) ^ 2 * d ^ 6) :
    let (x, y, _) := walshTriple m u v d
    (v : ℚ) / (d : ℚ) ^ 3 = 36 * (m : ℚ) * ((x : ℚ) - (y : ℚ)) / ((x : ℚ) + (y : ℚ)) := by
  obtain ⟨hxy_ne, hx_rec⟩ := walshBirationalX hm hu hd heq
  dsimp only [walshTriple] at hx_rec hxy_ne ⊢
  set r₁ := walshR1 m u v d
  set r₂ := walshR2 m u v d
  have hsum_q : r₁ ^ 3 + r₂ ^ 3 = ((m : ℤ) : ℚ) :=
    walshR1_pow_three_add_walshR2_pow_three hu hd heq
  have hden_eq : r₁.den = r₂.den := rat_den_eq_of_pow_three_add_eq_int hsum_q
  have hden_ne : (r₁.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr r₁.den_nz
  have huq : (u : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hu
  have hdq : (d : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hd
  have hr1 : (r₁.num : ℚ) / r₁.den = r₁ := Rat.num_div_den r₁
  have hr2 : (r₂.num : ℚ) / r₁.den = r₂ := by rw [hden_eq]; exact Rat.num_div_den r₂
  have hsub : r₁ - r₂ = (v : ℚ) / (3 * (u : ℚ) * (d : ℚ)) := by
    change walshR1 m u v d - walshR2 m u v d = _
    rw [walshR1_def, walshR2_def]
    field_simp [huq, hdq]
    ring
  have hsub_num : ((r₁.num : ℚ) - (r₂.num : ℚ)) / (r₁.den : ℚ) =
      (v : ℚ) / (3 * (u : ℚ) * (d : ℚ)) := by
    rw [sub_div, hr1, hr2, hsub]
  field_simp [hden_ne, huq, hdq, hxy_ne] at hx_rec hsub_num ⊢
  have hv_eq : (v : ℚ) = 3 * (u : ℚ) * (d : ℚ) * ((r₁.num : ℚ) - (r₂.num : ℚ)) / (r₁.den : ℚ) := by
    rw [eq_div_iff hden_ne]
    linear_combination -1 * hsub_num
  have hu_eq : ((r₁.num : ℚ) + (r₂.num : ℚ)) * (u : ℚ) =
      12 * (m : ℚ) * (r₁.den : ℚ) * (d : ℚ) ^ 2 := by
    linear_combination hx_rec
  calc ((r₁.num : ℚ) + (r₂.num : ℚ)) * (v : ℚ)
      = ((r₁.num : ℚ) + (r₂.num : ℚ)) *
          (3 * (u : ℚ) * (d : ℚ) * ((r₁.num : ℚ) - (r₂.num : ℚ)) / (r₁.den : ℚ)) := by
        rw [hv_eq]
    _ = (((r₁.num : ℚ) + (r₂.num : ℚ)) * (u : ℚ)) *
          (3 * (d : ℚ) * ((r₁.num : ℚ) - (r₂.num : ℚ)) / (r₁.den : ℚ)) := by ring
    _ = (12 * (m : ℚ) * (r₁.den : ℚ) * (d : ℚ) ^ 2) *
          (3 * (d : ℚ) * ((r₁.num : ℚ) - (r₂.num : ℚ)) / (r₁.den : ℚ)) := by rw [hu_eq]
    _ = (d : ℚ) ^ 3 * (m : ℚ) * ((r₁.num : ℚ) - (r₂.num : ℚ)) * 36 := by
        field_simp [hden_ne]
        ring

/-- **Injectivity of the descent map**: if two points `(u₁ / d₁ ^ 2, v₁ / d₁ ^ 3)` and
`(u₂ / d₂ ^ 2, v₂ / d₂ ^ 3)` on `Y ^ 2 = X ^ 3 - 432 * m ^ 2` produce the same triple
`walshTriple m u₁ v₁ d₁ = walshTriple m u₂ v₂ d₂`, then their rational coordinates coincide. -/
theorem walshTriple_injective {m : ℕ} (hm : 0 < m)
    {u₁ v₁ d₁ u₂ v₂ d₂ : ℤ} (hu₁ : u₁ ≠ 0) (hd₁ : d₁ ≠ 0) (hu₂ : u₂ ≠ 0) (hd₂ : d₂ ≠ 0)
    (heq₁ : v₁ ^ 2 = u₁ ^ 3 - 432 * (m : ℤ) ^ 2 * d₁ ^ 6)
    (heq₂ : v₂ ^ 2 = u₂ ^ 3 - 432 * (m : ℤ) ^ 2 * d₂ ^ 6)
    (htrip : walshTriple m u₁ v₁ d₁ = walshTriple m u₂ v₂ d₂) :
    (u₁ : ℚ) / (d₁ : ℚ) ^ 2 = (u₂ : ℚ) / (d₂ : ℚ) ^ 2 ∧
      (v₁ : ℚ) / (d₁ : ℚ) ^ 3 = (v₂ : ℚ) / (d₂ : ℚ) ^ 3 := by
  have hx₁ := (walshBirationalX hm hu₁ hd₁ heq₁).2
  have hx₂ := (walshBirationalX hm hu₂ hd₂ heq₂).2
  have hy₁ := walshBirationalY hm hu₁ hd₁ heq₁
  have hy₂ := walshBirationalY hm hu₂ hd₂ heq₂
  dsimp only [walshTriple] at hx₁ hx₂ hy₁ hy₂ htrip
  have h1 : (walshR1 m u₁ v₁ d₁).num = (walshR1 m u₂ v₂ d₂).num :=
    congrArg Prod.fst htrip
  have h2 : (walshR2 m u₁ v₁ d₁).num = (walshR2 m u₂ v₂ d₂).num :=
    congrArg (fun t => t.2.1) htrip
  have h3 : (walshR1 m u₁ v₁ d₁).den = (walshR1 m u₂ v₂ d₂).den :=
    Int.ofNat_inj.mp (congrArg (fun t => t.2.2) htrip)
  rw [h1, h2, h3] at hx₁
  rw [h1, h2] at hy₁
  exact ⟨hx₁.trans hx₂.symm, hy₁.trans hy₂.symm⟩

end Descent

end Papers.arxiv_2404_03970
