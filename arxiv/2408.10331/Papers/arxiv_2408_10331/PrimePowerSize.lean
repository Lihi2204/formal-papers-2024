module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yikai Chao, Josh Gabel, Carlye Larson,
   George David Nasr, "Revisiting Dice Relabeling using Cyclotomic Polynomials",
   arXiv:2408.10331 (v2), https://arxiv.org/abs/2408.10331. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Enumerative.BoundedWeakComposition
public import PaperLib.Combinatorics.Enumerative.CentralTrinomial
public import Mathlib.Data.Set.Card
public import Papers.arxiv_2408_10331.CyclotomicIdentities
public import Papers.arxiv_2408_10331.Solutions

import Mathlib.Data.Fintype.Card
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.NumberTheory.Divisors
import Mathlib.RingTheory.Polynomial.Cyclotomic.Eval

/-!
# Counting Solution Dice of Prime-Power Size and Central Trinomial Coefficients

This module formalizes Section 8 of Yikai Chao, Josh Gabel, Carlye
Larson, and George David Nasr, *Revisiting Dice Relabeling using Cyclotomic Polynomials*
(`arXiv:2408.10331v2`), in Lean with standard axioms.

For a prime `p` and exponent `k`, every `n`-dice solution die `D` of size `p^k` (`1 ≤ n`) is
uniquely determined by an exponent vector `c : Fin k → ℕ` satisfying `∑ i, c i = k` and
`∀ i, c i ≤ n` (`isSolutionDieFor_primePowerDie_iff`), constructed explicitly by slicing the
complementary multiplicity multiset into `n - 1` companion dice. From this characterization we
derive:

* **Theorem 8.1**: `(2 * k - 1).choose (k - 1)` total solution dice of size `p^k` (`1 ≤ k`),
  realized already at `n` dice whenever `k ≤ n`.
* **Proposition 8.4**: `((∑ j ∈ Finset.range (n + 1), X ^ j) ^ k).coeff k` solution dice for `n`
  dice of size `p^k` (`1 ≤ n`, in particular when `n < k`).
* **Proposition 8.3, Corollary 8.5, & Remark 8.6**: at `n = 2`, the count equals the central
  trinomial coefficient `Nat.centralTrinomial k` and expands via the Binomial Theorem as
  `∑ i ∈ Finset.range (k / 2 + 1), k.choose i * (k - i).choose i`.
* **Table 9**: exact comparisons `(1, 1), (3, 3), (7, 10), (19, 35), (51, 126)` for `k = 1..5`,
  together with the sharp strict-inequality characterization `Nat.centralTrinomial k <
  (2 * k - 1).choose (k - 1) ↔ 2 < k`.

## Main declarations

* `Papers.arxiv_2408_10331.primePowerDie`,
  `Papers.arxiv_2408_10331.isSolutionDieFor_primePowerDie_iff`,
  `Papers.arxiv_2408_10331.isSolutionDie_prime_pow_iff`: canonical prime-power exponent-vector
  dice and their bounded-sum realization characterization.
* `Papers.arxiv_2408_10331.ncard_weakCompositions`,
  `Papers.arxiv_2408_10331.ncard_solutionDiceFor_ge`,
  `Papers.arxiv_2408_10331.ncard_solutionDice_prime_pow`: Theorem 8.1 and the `k ≤ n` threshold.
* `Papers.arxiv_2408_10331.ncard_solutionDiceFor_prime_pow`: Proposition 8.4
  generating-function formula for `n` dice of size `p^k`.
* `Papers.arxiv_2408_10331.ncard_solutionDiceFor_two_prime_pow_eq_centralTrinomial`,
  `Papers.arxiv_2408_10331.centralTrinomial_eq_sum_choose_sub`,
  `Papers.arxiv_2408_10331.ncard_solutionDiceFor_two_prime_pow`: Proposition 8.3, Corollary 8.5,
  and Remark 8.6.
* `Papers.arxiv_2408_10331.table9_values`,
  `Papers.arxiv_2408_10331.centralTrinomial_lt_two_mul_choose_iff`: Table 9 values and exact
  disagreement threshold `2 < k`.

## Source correspondence

* Section 8:
  * Theorem 8.1: `ncard_weakCompositions`, `ncard_solutionDiceFor_ge`,
    `ncard_solutionDice_prime_pow`.
  * Question 8.2 / realizability threshold: `isSolutionDieFor_primePowerDie_iff`,
    `exists_solutionDie_not_solutionDieFor_of_lt`.
  * Proposition 8.3: `ncard_solutionDiceFor_two_prime_pow`.
  * Table 9: `centralTrinomial_five`, `table9_values`,
    `centralTrinomial_lt_two_mul_choose_iff`, `ncard_solutionDiceFor_two_lt_ncard_solutionDice_iff`.
  * Proposition 8.4: `ncard_solutionDiceFor_prime_pow`.
  * Corollary 8.5 & Remark 8.6: `centralTrinomial_eq_sum_choose_sub`,
    `ncard_solutionDiceFor_two_prime_pow_eq_centralTrinomial`.

## Formalization notes

* In the Binomial Theorem calculation of Corollary 8.5 (`arXiv:2408.10331v2`,
  `Revisiting_Dice_Cyclotomic.tex:1517-1518`), the inner summation limit is misprinted as
  `\sum_{j=0}^i` instead of `\sum_{j=0}^{k-i}` (which appears correctly on the preceding line).
  The statement of Corollary 8.5 itself is exact.
-/

public section

namespace Papers.arxiv_2408_10331

/-! ### 1. Prime-Power Divisors, Exponent-Vector Dice, and Constructive Realization -/

/-- For a prime `p` and `k : ℕ`, the divisors of `p^k` greater than `1` are precisely
`p^1, p^2, ..., p^k`. -/
theorem divisors_prime_pow_erase_one {p : ℕ} (hp : p.Prime) (k : ℕ) :
    (p ^ k).divisors.erase 1 = (Finset.range k).image (fun i ↦ p ^ (i + 1)) := by
  rw [Nat.divisors_prime_pow hp k]
  ext d
  simp only [Finset.mem_erase, Finset.mem_map, Finset.mem_range, Finset.mem_image,
    Function.Embedding.coeFn_mk]
  constructor
  · rintro ⟨hd1, j, hj, rfl⟩
    rcases Nat.eq_zero_or_pos j with rfl | hjpos
    · exact absurd (pow_zero p) hd1
    · exact ⟨j - 1, by omega, by rw [Nat.sub_add_cancel hjpos]⟩
  · rintro ⟨i, hi, rfl⟩
    refine ⟨ne_of_gt (lt_of_lt_of_le hp.one_lt (Nat.le_self_pow (by omega) p)), i + 1,
      Nat.succ_lt_succ hi, rfl⟩

private lemma pow_succ_injective {p : ℕ} (hp : p.Prime) :
    Function.Injective (fun i : ℕ ↦ p ^ (i + 1)) := fun _ _ h ↦
  Nat.succ.inj (Nat.pow_right_injective hp.two_le h)

private lemma fin_pow_succ_injective {p : ℕ} (hp : p.Prime) (k : ℕ) :
    Function.Injective (fun i : Fin k ↦ p ^ ((i : ℕ) + 1)) := fun _ _ h ↦
  Fin.ext (pow_succ_injective hp h)

/-- Generating polynomial of `standardDie (p^k)` factored into `X` and `Φ_{p^{i+1}}` for
`i < k`. -/
theorem genPoly_standardDie_prime_pow {p : ℕ} (hp : p.Prime) (k : ℕ) :
    (standardDie (p ^ k)).genPoly =
      Polynomial.X * ∏ i ∈ Finset.range k, Polynomial.cyclotomic (p ^ (i + 1)) ℤ := by
  rw [genPoly_standardDie_eq_X_mul_prod_cyclotomic (pow_pos hp.pos k),
    divisors_prime_pow_erase_one hp k,
    Finset.prod_image fun _ _ _ _ h ↦ pow_succ_injective hp h]

/-- Frequency polynomial for `n` standard `p^k`-sided dice factored over `Fin k`. -/
theorem freqPoly_prime_pow {p : ℕ} (hp : p.Prime) (n k : ℕ) :
    freqPoly n (p ^ k) =
      Polynomial.X ^ n * ∏ i : Fin k, Polynomial.cyclotomic (p ^ ((i : ℕ) + 1)) ℤ ^ n := by
  rw [freqPoly_def, genPoly_standardDie_prime_pow hp k, mul_pow,
    ← Fin.prod_univ_eq_prod_range (fun i ↦ Polynomial.cyclotomic (p ^ (i + 1)) ℤ) k,
    Finset.prod_pow]

/-- Nonnegativity and zero-constant-term certificate for the prime-power exponent-vector
polynomial `X * ∏ i : Fin k, (∑_{m < p} X^{m p^i})^{c i}`. -/
theorem isDiePoly_primePowerPoly (p k : ℕ) (c : Fin k → ℕ) :
    IsDiePoly (Polynomial.X * ∏ i : Fin k,
      (∑ m ∈ Finset.range p, (Polynomial.X : Polynomial ℤ) ^ (m * p ^ (i : ℕ))) ^ c i) := by
  rw [isDiePoly_X_mul_iff]
  exact isNonnegPoly_prod _ fun i _ ↦ (isNonnegPoly_sum _ fun m _ ↦ isNonnegPoly_X_pow _).pow _

/-- The prime-power exponent-vector die `primePowerDie p k c` associated with `c : Fin k → ℕ`,
having generating polynomial `X * ∏_{i : Fin k} Φ_{p^{i+1}}^{c i}` when `p` is prime. -/
noncomputable def primePowerDie (p k : ℕ) (c : Fin k → ℕ) : Die :=
  dieOfPoly _ (isDiePoly_primePowerPoly p k c)

theorem primePowerDie_def (p k : ℕ) (c : Fin k → ℕ) :
    primePowerDie p k c = dieOfPoly _ (isDiePoly_primePowerPoly p k c) := by rfl

private lemma geom_sum_prime_pow_eq_cyclotomic {p : ℕ} (hp : p.Prime) (i : ℕ) :
    (∑ m ∈ Finset.range p, (Polynomial.X : Polynomial ℤ) ^ (m * p ^ i)) =
      Polynomial.cyclotomic (p ^ (i + 1)) ℤ := by
  rw [Polynomial.cyclotomic_prime_pow_eq_geom_sum hp]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [← pow_mul, mul_comm m (p ^ i)]

/-- Generating polynomial of `primePowerDie p k c` over `Fin k` for prime `p`. -/
theorem genPoly_primePowerDie {p : ℕ} (hp : p.Prime) (k : ℕ) (c : Fin k → ℕ) :
    (primePowerDie p k c).genPoly =
      Polynomial.X * ∏ i : Fin k, Polynomial.cyclotomic (p ^ ((i : ℕ) + 1)) ℤ ^ c i := by
  rw [primePowerDie_def, genPoly_dieOfPoly]
  congr 1
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [geom_sum_prime_pow_eq_cyclotomic hp (i : ℕ)]

/-- Generating polynomial of `primePowerDie p k c` indexed over `Finset.range k`. -/
theorem genPoly_primePowerDie_range {p : ℕ} (hp : p.Prime) (k : ℕ) (c : Fin k → ℕ) :
    (primePowerDie p k c).genPoly =
      Polynomial.X * ∏ i ∈ Finset.range k,
        Polynomial.cyclotomic (p ^ (i + 1)) ℤ ^ (if h : i < k then c ⟨i, h⟩ else 0) := by
  rw [genPoly_primePowerDie hp k c]
  congr 1
  symm
  rw [← Fin.prod_univ_eq_prod_range
    (fun i ↦ Polynomial.cyclotomic (p ^ (i + 1)) ℤ ^ (if h : i < k then c ⟨i, h⟩ else 0)) k]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  simp [i.isLt]

/-- Exact size of `primePowerDie p k c` in terms of the exponent sum `∑ i, c i`. -/
theorem size_primePowerDie_eq (p k : ℕ) (c : Fin k → ℕ) :
    (primePowerDie p k c).size = p ^ (∑ i : Fin k, c i) := by
  have hev := eval_one_genPoly (primePowerDie p k c)
  rw [primePowerDie_def, genPoly_dieOfPoly, ← Polynomial.coe_evalRingHom, map_mul, map_prod] at hev
  simp only [map_pow, map_sum] at hev
  simp only [Polynomial.coe_evalRingHom, Polynomial.eval_X, one_pow, Finset.sum_const,
    Finset.card_range, nsmul_eq_mul, mul_one, one_mul] at hev
  rw [Finset.prod_pow_eq_pow_sum, ← Nat.cast_pow] at hev
  exact Nat.cast_inj.mp hev.symm

/-- When `∑ i, c i = k`, `primePowerDie p k c` has size `p^k`. -/
theorem size_primePowerDie {p k : ℕ} {c : Fin k → ℕ} (hsum : ∑ i : Fin k, c i = k) :
    (primePowerDie p k c).size = p ^ k := by
  rw [size_primePowerDie_eq, hsum]

/-- Distinct exponent vectors `c₁, c₂ : Fin k → ℕ` yield distinct dice `primePowerDie p k c`
when `p` is prime. -/
theorem primePowerDie_injective {p : ℕ} (hp : p.Prime) (k : ℕ) :
    Function.Injective (primePowerDie p k) := by
  classical
  intro c₁ c₂ hEq
  have hgen := congrArg Die.genPoly hEq
  rw [genPoly_primePowerDie hp k c₁, genPoly_primePowerDie hp k c₂] at hgen
  have hprod :
      ∏ i : Fin k, Polynomial.cyclotomic (p ^ ((i : ℕ) + 1)) ℤ ^ c₁ i =
        ∏ i : Fin k, Polynomial.cyclotomic (p ^ ((i : ℕ) + 1)) ℤ ^ c₂ i :=
    mul_left_cancel₀ (Polynomial.X_ne_zero (R := ℤ)) hgen
  let g : Fin k → ℕ := fun i ↦ p ^ ((i : ℕ) + 1)
  have hg_inj : Function.Injective g := fin_pow_succ_injective hp k
  let S : Finset ℕ := Finset.univ.image g
  have hS : ∀ d ∈ S, 0 < d := by
    rintro d hd
    rcases Finset.mem_image.mp hd with ⟨i, _, rfl⟩
    exact pow_pos hp.pos _
  let e : (Fin k → ℕ) → ℕ → ℕ := fun c d ↦ ∑ i : Fin k, if g i = d then c i else 0
  have he_apply : ∀ c (j : Fin k), e c (g j) = c j := fun c j ↦ by
    dsimp only [e]
    rw [Finset.sum_eq_single j]
    · simp
    · intro i _ hij
      exact ite_eq_right fun h ↦ hij (hg_inj h)
    · intro hj
      exact absurd (Finset.mem_univ j) hj
  have hrewrite : ∀ c : Fin k → ℕ,
      (∏ d ∈ S, Polynomial.cyclotomic d ℤ ^ e c d) =
        ∏ i : Fin k, Polynomial.cyclotomic (p ^ ((i : ℕ) + 1)) ℤ ^ c i := by
    intro c
    rw [Finset.prod_image fun _ _ _ _ h ↦ hg_inj h]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [he_apply c i]
  have he_eq := prod_cyclotomic_pow_injective hS
    ((hrewrite c₁).trans (hprod.trans (hrewrite c₂).symm))
  ext j
  have hj := he_eq (g j) (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩)
  rwa [he_apply c₁ j, he_apply c₂ j] at hj

private lemma sum_map_finRange {m : ℕ} (f : Fin m → ℕ) :
    ((List.finRange m).map f).sum = ∑ j : Fin m, f j := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.finRange_succ, List.map_cons, List.sum_cons, List.map_map, Fin.sum_univ_succ,
      ← ih (fun j ↦ f j.succ)]
    rfl

private lemma count_flatMap_nat {α β : Type*} [DecidableEq β]
    (L : List α) (f : α → List β) (b : β) :
    (L.flatMap f).count b = (L.map fun a ↦ (f a).count b).sum := by
  induction L with
  | nil => simp
  | cons a L ih => rw [List.flatMap_cons, List.count_append, List.map_cons, List.sum_cons, ih]

private lemma flatMap_slice_eq {α : Type*} :
    ∀ (m k : ℕ) (xs : List α), xs.length = m * k →
      (List.finRange m).flatMap (fun j : Fin m ↦ (xs.drop ((j : ℕ) * k)).take k) = xs
  | 0, k, xs, hlen => by
    have hx0 : xs.length = 0 := by simpa using hlen
    rw [List.length_eq_zero_iff.mp hx0, List.finRange_zero, List.flatMap_nil]
  | m + 1, k, xs, hlen => by
    rw [List.finRange_succ, List.flatMap_cons, Fin.val_zero, Nat.zero_mul, List.drop_zero]
    have hdrop_len : (xs.drop k).length = m * k := by
      rw [List.length_drop, hlen, Nat.succ_mul]
      omega
    have htail :
        ((List.finRange m).map Fin.succ).flatMap
            (fun j : Fin (m + 1) ↦ (xs.drop ((j : ℕ) * k)).take k) =
          xs.drop k := by
      rw [List.flatMap_map]
      have hfun :
          (fun x : Fin m ↦ (xs.drop (((Fin.succ x : Fin (m + 1)) : ℕ) * k)).take k) =
            (fun x : Fin m ↦ ((xs.drop k).drop ((x : ℕ) * k)).take k) := by
        funext x
        rw [Fin.val_succ, Nat.add_mul, Nat.one_mul, add_comm ((x : ℕ) * k) k, List.drop_drop]
      rw [hfun]
      exact flatMap_slice_eq m k (xs.drop k) hdrop_len
    rw [htail, List.take_append_drop]

private lemma sum_count_fin {k : ℕ} (u : List (Fin k)) :
    ∑ i : Fin k, u.count i = u.length := by
  induction u with
  | nil => simp
  | cons a u ih =>
    simp only [List.count_cons, List.length_cons]
    rw [Finset.sum_add_distrib, ih]
    have h1 : (∑ i : Fin k, (if a == i then 1 else 0)) = 1 := by
      rw [Finset.sum_eq_single a]
      · simp
      · intro i _ hia
        simp [beq_iff_eq, Ne.symm hia]
      · intro ha
        exact absurd (Finset.mem_univ a) ha
    omega

/-- **Constructive bounded-sum realization (`isSolutionDieFor_primePowerDie_iff`)**: for any
prime `p`, `1 ≤ n`, and `k : ℕ`, a die `D` is an `n`-dice solution of size `p^k` if and only if
`D = primePowerDie p k c` for some `c : Fin k → ℕ` with `∑ i, c i = k` and `∀ i, c i ≤ n`.
This holds uniformly for both `n < k` and `n ≥ k`. -/
theorem isSolutionDieFor_primePowerDie_iff {p n : ℕ} (hp : p.Prime) (hn : 1 ≤ n) (k : ℕ)
    {D : Die} :
    IsSolutionDieFor n (p ^ k) D ↔
      ∃ c : Fin k → ℕ, ∑ i : Fin k, c i = k ∧ (∀ i : Fin k, c i ≤ n) ∧ D = primePowerDie p k c := by
  constructor
  · intro hD
    rw [isSolutionDieFor_iff_list_genPoly] at hD
    rcases hD with ⟨L, hlen, hsize, hmem, hprod⟩
    rw [freqPoly_eq_X_pow_mul_prod_cyclotomic (pow_pos hp.pos k), ← hlen] at hprod
    let S : Finset ℕ := (p ^ k).divisors.erase 1
    have hS : ∀ d ∈ S, 1 < d := fun d hd ↦ by
      have hd_mem := Finset.mem_erase.mp hd
      have hd_pos := Nat.pos_of_mem_divisors hd_mem.2
      omega
    obtain ⟨c_all, hc_gen, hc_sum⟩ :=
      genPoly_list_prod_eq_cyclotomic_factorization hS hprod
    obtain ⟨r₀, hr₀⟩ := List.mem_iff_get.mp hmem
    let c : Fin k → ℕ := fun i ↦ c_all r₀ (p ^ ((i : ℕ) + 1))
    have hc_le : ∀ i : Fin k, c i ≤ n := fun i ↦ by
      have hiS : p ^ ((i : ℕ) + 1) ∈ S := by
        rw [show S = (p ^ k).divisors.erase 1 from rfl, divisors_prime_pow_erase_one hp k]
        exact Finset.mem_image.mpr ⟨(i : ℕ), Finset.mem_range.mpr i.isLt, rfl⟩
      calc
        c i = c_all r₀ (p ^ ((i : ℕ) + 1)) := rfl
        _ ≤ ∑ r : Fin L.length, c_all r (p ^ ((i : ℕ) + 1)) :=
          Finset.single_le_sum (f := fun r ↦ c_all r (p ^ ((i : ℕ) + 1)))
            (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ r₀)
        _ = n := by rw [hc_sum _ hiS, hlen]
    have hD_eq : D = primePowerDie p k c := by
      apply genPoly_injective
      rw [← hr₀, hc_gen r₀, genPoly_primePowerDie hp k c]
      congr 1
      rw [show S = (p ^ k).divisors.erase 1 from rfl, divisors_prime_pow_erase_one hp k,
        Finset.prod_image fun _ _ _ _ h ↦ pow_succ_injective hp h,
        ← Fin.prod_univ_eq_prod_range
          (fun i ↦ Polynomial.cyclotomic (p ^ (i + 1)) ℤ ^ c_all r₀ (p ^ (i + 1))) k]
    have hsz : D.size = p ^ k := hsize D hmem
    rw [hD_eq, size_primePowerDie_eq] at hsz
    exact ⟨c, Nat.pow_right_injective hp.two_le hsz, hc_le, hD_eq⟩
  · rintro ⟨c, hsum, hle, rfl⟩
    rw [isSolutionDieFor_iff_list_genPoly]
    let flat : List (Fin k) := (List.finRange k).flatMap (fun i ↦ List.replicate (n - c i) i)
    have hflat_len : flat.length = (n - 1) * k := by
      rw [List.length_flatMap]
      have hmap :
          ((List.finRange k).map fun i ↦ (List.replicate (n - c i) i).length).sum =
            ∑ i : Fin k, (n - c i) := by
        simpa [List.length_replicate] using sum_map_finRange (fun i : Fin k ↦ n - c i)
      rw [hmap]
      have hadd : (∑ i : Fin k, (n - c i)) + ∑ i : Fin k, c i = ∑ _i : Fin k, n := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ Nat.sub_add_cancel (hle i)
      rw [hsum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hadd
      have hk_mul : (n - 1) * k + k = k * n := by
        calc
          (n - 1) * k + k = ((n - 1) + 1) * k := by ring
          _ = n * k := by rw [Nat.sub_add_cancel hn]
          _ = k * n := mul_comm n k
      omega
    have hflat_count : ∀ i : Fin k, flat.count i = n - c i := fun i ↦ by
      dsimp only [flat]
      rw [count_flatMap_nat, sum_map_finRange, Finset.sum_eq_single i]
      · simp
      · intro a _ hai
        simp only [List.count_replicate, beq_iff_eq]
        exact ite_eq_right fun h ↦ absurd h hai
      · intro hi
        exact absurd (Finset.mem_univ i) hi
    let chunk : Fin (n - 1) → List (Fin k) := fun j ↦ (flat.drop ((j : ℕ) * k)).take k
    have hchunk_len : ∀ j : Fin (n - 1), (chunk j).length = k := fun j ↦ by
      dsimp only [chunk]
      rw [List.length_take, List.length_drop, hflat_len]
      have hj : (j : ℕ) + 1 ≤ n - 1 := j.isLt
      have hbound : k ≤ (n - 1) * k - (j : ℕ) * k := by
        have hmul : ((j : ℕ) + 1) * k ≤ (n - 1) * k := Nat.mul_le_mul_right k hj
        rw [Nat.add_mul, Nat.one_mul] at hmul
        omega
      exact Nat.min_eq_left hbound
    let d : Fin (n - 1) → Fin k → ℕ := fun j i ↦ (chunk j).count i
    have hd_sum : ∀ j : Fin (n - 1), ∑ i : Fin k, d j i = k := fun j ↦ by
      rw [sum_count_fin (chunk j), hchunk_len j]
    have hd_total : ∀ i : Fin k, ∑ j : Fin (n - 1), d j i = n - c i := fun i ↦ by
      have hconcat : (List.finRange (n - 1)).flatMap chunk = flat :=
        flatMap_slice_eq (n - 1) k flat hflat_len
      have hcnt := congrArg (List.count i) hconcat
      rw [count_flatMap_nat, sum_map_finRange] at hcnt
      exact hcnt.trans (hflat_count i)
    let E : Fin (n - 1) → Die := fun j ↦ primePowerDie p k (d j)
    refine ⟨primePowerDie p k c :: List.ofFn E, ?_, ?_, List.mem_cons_self, ?_⟩
    · simp [List.length_ofFn]; omega
    · intro A hA
      rcases List.mem_cons.mp hA with rfl | hAE
      · exact size_primePowerDie hsum
      · obtain ⟨j, _, rfl⟩ := List.mem_ofFn.mp hAE
        exact size_primePowerDie (hd_sum j)
    · rw [List.map_cons, List.prod_cons, List.map_ofFn, List.prod_ofFn]
      simp_rw [Function.comp_def, E, genPoly_primePowerDie hp k]
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
        Finset.prod_comm]
      have hinner :
          (∏ i : Fin k, ∏ j : Fin (n - 1), Polynomial.cyclotomic (p ^ ((i : ℕ) + 1)) ℤ ^ d j i) =
            ∏ i : Fin k, Polynomial.cyclotomic (p ^ ((i : ℕ) + 1)) ℤ ^ (n - c i) := by
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        rw [Finset.prod_pow_eq_pow_sum, hd_total i]
      rw [hinner, freqPoly_prime_pow hp n k]
      calc
        Polynomial.X * (∏ i : Fin k, Polynomial.cyclotomic (p ^ ((i : ℕ) + 1)) ℤ ^ c i) *
            (Polynomial.X ^ (n - 1) *
              ∏ i : Fin k, Polynomial.cyclotomic (p ^ ((i : ℕ) + 1)) ℤ ^ (n - c i)) =
            (Polynomial.X * Polynomial.X ^ (n - 1)) *
              ((∏ i : Fin k, Polynomial.cyclotomic (p ^ ((i : ℕ) + 1)) ℤ ^ c i) *
                ∏ i : Fin k, Polynomial.cyclotomic (p ^ ((i : ℕ) + 1)) ℤ ^ (n - c i)) := by
          ring
        _ = Polynomial.X ^ n *
              ∏ i : Fin k, Polynomial.cyclotomic (p ^ ((i : ℕ) + 1)) ℤ ^ n := by
          rw [← pow_succ', Nat.sub_add_cancel hn, ← Finset.prod_mul_distrib]
          congr 1
          refine Finset.prod_congr rfl fun i _ ↦ ?_
          rw [← pow_add, Nat.add_sub_cancel' (hle i)]

/-- Characterization of all solution dice of size `p^k` (`p` prime) across all game sizes
`n ≥ 1`. -/
theorem isSolutionDie_prime_pow_iff {p : ℕ} (hp : p.Prime) (k : ℕ) {D : Die} :
    IsSolutionDie (p ^ k) D ↔
      ∃ c : Fin k → ℕ, ∑ i : Fin k, c i = k ∧ D = primePowerDie p k c := by
  rw [isSolutionDie_def]
  constructor
  · rintro ⟨n, hn, hD⟩
    obtain ⟨c, hsum, _, rfl⟩ := (isSolutionDieFor_primePowerDie_iff hp hn k).mp hD
    exact ⟨c, hsum, rfl⟩
  · rintro ⟨c, hsum, rfl⟩
    refine ⟨max 1 k, le_max_left 1 k,
      (isSolutionDieFor_primePowerDie_iff hp (le_max_left 1 k) k).mpr
        ⟨c, hsum, fun i ↦ ?_, rfl⟩⟩
    calc
      c i ≤ ∑ j : Fin k, c j :=
        Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
      _ = k := hsum
      _ ≤ max 1 k := le_max_right 1 k

/-- Whenever `1 ≤ n < k`, there exists a solution die of size `p^k` (namely with exponent vector
`(k, 0, ..., 0)`) that cannot participate in any `n`-dice relabeling of size `p^k`. -/
theorem exists_solutionDie_not_solutionDieFor_of_lt {p n k : ℕ} (hp : p.Prime) (hn : 1 ≤ n)
    (hnk : n < k) :
    ∃ D : Die, IsSolutionDie (p ^ k) D ∧ ¬ IsSolutionDieFor n (p ^ k) D := by
  let i₀ : Fin k := ⟨0, by omega⟩
  let c₀ : Fin k → ℕ := fun i ↦ if i = i₀ then k else 0
  have hsum : ∑ i : Fin k, c₀ i = k := by simp [c₀]
  refine ⟨primePowerDie p k c₀, (isSolutionDie_prime_pow_iff hp k).mpr ⟨c₀, hsum, rfl⟩, ?_⟩
  intro hfor
  obtain ⟨c, _, hle, hEq⟩ := (isSolutionDieFor_primePowerDie_iff hp hn k).mp hfor
  have hc : c₀ = c := primePowerDie_injective hp k hEq
  have hc0 : c i₀ = k := by simp [← hc, c₀]
  have := hle i₀
  omega

/-! ### 2. Total Count of Solution Dice of Size `p^k` -/

private lemma sum_choose_add_eq (k s : ℕ) :
    ∑ j ∈ Finset.range (s + 1), (j + k).choose j = (s + k + 1).choose s := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [Finset.sum_range_succ, ih, show s + 1 + k = s + k + 1 by omega]
    exact (Nat.choose_succ_succ (s + k + 1) s).symm

private lemma card_boundedWeakCompositions_succ (k s : ℕ) :
    (Combinatorics.boundedWeakCompositions (fun _ : Fin (k + 1) ↦ s) s).card =
      (s + k).choose s := by
  induction k generalizing s with
  | zero =>
    have hset : Combinatorics.boundedWeakCompositions (fun _ : Fin 1 ↦ s) s = {fun _ ↦ s} := by
      ext c
      simp only [Combinatorics.mem_boundedWeakCompositions_iff, Finset.mem_singleton,
        Fin.sum_univ_one]
      constructor
      · rintro ⟨_, hc⟩
        funext i
        fin_cases i
        exact hc
      · rintro rfl
        exact ⟨fun _ ↦ le_rfl, rfl⟩
    rw [hset, Finset.card_singleton, add_zero, Nat.choose_self]
  | succ k ih =>
    let W := Combinatorics.boundedWeakCompositions (fun _ : Fin (k + 2) ↦ s) s
    have hcard :
        W.card = ∑ j ∈ Finset.range (s + 1), (W.filter fun c ↦ c 0 = j).card := by
      refine Finset.card_eq_sum_card_fiberwise fun c hc ↦ ?_
      rw [Finset.mem_coe, Combinatorics.mem_boundedWeakCompositions_iff] at hc
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le (hc.1 0))
    have hfiber : ∀ j ∈ Finset.range (s + 1),
        (W.filter fun c ↦ c 0 = j).card =
          (Combinatorics.boundedWeakCompositions (fun _ : Fin (k + 1) ↦ s - j) (s - j)).card := by
      intro j hj
      have hjs : j ≤ s := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      refine Finset.card_bij (fun c _ ↦ Fin.tail c) ?_ ?_ ?_
      · intro c hc
        simp only [W, Finset.mem_filter, Combinatorics.mem_boundedWeakCompositions_iff] at hc ⊢
        have hsum : ∑ i : Fin (k + 1), Fin.tail c i = s - j := by
          have hs := hc.1.2
          rw [Fin.sum_univ_succ, hc.2] at hs
          change j + ∑ i : Fin (k + 1), Fin.tail c i = s at hs
          omega
        refine ⟨fun i ↦ ?_, hsum⟩
        rw [← hsum]
        exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
      · intro c₁ hc₁ c₂ hc₂ htail
        simp only [Finset.mem_filter] at hc₁ hc₂
        funext i
        refine Fin.cases (hc₁.2.trans hc₂.2.symm) (fun r ↦ congrFun htail r) i
      · intro v hv
        rw [Combinatorics.mem_boundedWeakCompositions_iff] at hv
        refine ⟨Fin.cons j v, ?_, Fin.tail_cons (α := fun _ ↦ ℕ) j v⟩
        simp only [W, Finset.mem_filter, Combinatorics.mem_boundedWeakCompositions_iff,
          Fin.cons_zero, and_true]
        have hsum : ∑ i : Fin (k + 2), Fin.cons j v i = s := by
          rw [Fin.sum_univ_succ, Fin.cons_zero]
          have : ∑ i : Fin (k + 1), Fin.cons (α := fun _ ↦ ℕ) j v i.succ =
              ∑ i : Fin (k + 1), v i := by
            refine Finset.sum_congr rfl fun i _ ↦ rfl
          rw [this, hv.2]
          omega
        refine ⟨fun i ↦ ?_, hsum⟩
        rw [← hsum]
        exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
    rw [hcard, Finset.sum_congr rfl hfiber]
    simp_rw [ih]
    have href : ∑ j ∈ Finset.range (s + 1), (s - j + k).choose (s - j) =
        ∑ j ∈ Finset.range (s + 1), (j + k).choose j := by
      simpa using Finset.sum_range_reflect (fun j ↦ (j + k).choose j) (s + 1)
    have hsum : ∑ j ∈ Finset.range (s + 1), (s - j + k).choose (s - j) = (s + k + 1).choose s := by
      rw [href, sum_choose_add_eq]
    rw [show s + (k + 1) = s + k + 1 by omega]
    simpa [Nat.add_sub_cancel] using hsum

/-- The finite set of weak compositions `c : Fin k → ℕ` summing to `k` is finite. -/
theorem finite_weakCompositions (k : ℕ) :
    {c : Fin k → ℕ | ∑ i : Fin k, c i = k}.Finite := by
  have heq : {c : Fin k → ℕ | ∑ i : Fin k, c i = k} =
      (Combinatorics.boundedWeakCompositions (fun _ : Fin k ↦ k) k : Set (Fin k → ℕ)) := by
    ext c
    simp only [Set.mem_ofPred_eq, Finset.mem_coe, Combinatorics.mem_boundedWeakCompositions_iff]
    refine ⟨fun h ↦ ⟨fun i ↦ ?_, h⟩, fun h ↦ h.2⟩
    rw [← h]
    exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
  rw [heq]
  exact Finset.finite_toSet _

/-- Stars-and-bars formula: for `1 ≤ k`, there are `(2 * k - 1).choose (k - 1)` weak compositions
`c : Fin k → ℕ` with `∑ i, c i = k`. -/
theorem ncard_weakCompositions {k : ℕ} (hk : 1 ≤ k) :
    ({c : Fin k → ℕ | ∑ i : Fin k, c i = k}).ncard = (2 * k - 1).choose (k - 1) := by
  cases k with
  | zero => omega
  | succ m =>
    let W := Combinatorics.boundedWeakCompositions (fun _ : Fin (m + 1) ↦ m + 1) (m + 1)
    have heq : {c : Fin (m + 1) → ℕ | ∑ i : Fin (m + 1), c i = m + 1} =
        (W : Set (Fin (m + 1) → ℕ)) := by
      ext c
      simp only [W, Set.mem_ofPred_eq, Finset.mem_coe,
        Combinatorics.mem_boundedWeakCompositions_iff]
      refine ⟨fun h ↦ ⟨fun i ↦ ?_, h⟩, fun h ↦ h.2⟩
      rw [← h]
      exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
    rw [heq, Set.ncard_coe_finset, card_boundedWeakCompositions_succ m (m + 1),
      show m + 1 + m = 2 * (m + 1) - 1 by omega, show m + 1 - 1 = m by omega]
    exact Nat.choose_symm_of_eq_add (by omega)

/-- Exact finite-set description of all solution dice of size `p^k` (`p` prime). -/
theorem set_solutionDice_prime_pow {p : ℕ} (hp : p.Prime) (k : ℕ) :
    {D : Die | IsSolutionDie (p ^ k) D} =
      (((Combinatorics.boundedWeakCompositions (fun _ : Fin k ↦ k) k).image
        (primePowerDie p k) : Finset Die) : Set Die) := by
  ext D
  simp only [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_image,
    Combinatorics.mem_boundedWeakCompositions_iff, isSolutionDie_prime_pow_iff hp k]
  constructor
  · rintro ⟨c, hsum, rfl⟩
    refine ⟨c, ⟨fun i ↦ ?_, hsum⟩, rfl⟩
    rw [← hsum]
    exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
  · rintro ⟨c, ⟨_, hsum⟩, rfl⟩
    exact ⟨c, hsum, rfl⟩

/-- The set of all solution dice of size `p^k` (`p` prime) is finite. -/
theorem finite_solutionDice_prime_pow {p : ℕ} (hp : p.Prime) (k : ℕ) :
    {D : Die | IsSolutionDie (p ^ k) D}.Finite := by
  rw [set_solutionDice_prime_pow hp k]
  exact Finset.finite_toSet _

/-- Exact finite-set description of `n`-dice solution dice of size `p^k` (`p` prime, `1 ≤ n`). -/
theorem set_solutionDiceFor_prime_pow {p n : ℕ} (hp : p.Prime) (hn : 1 ≤ n) (k : ℕ) :
    {D : Die | IsSolutionDieFor n (p ^ k) D} =
      (((Combinatorics.boundedWeakCompositions (fun _ : Fin k ↦ n) k).image
        (primePowerDie p k) : Finset Die) : Set Die) := by
  ext D
  simp only [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_image,
    Combinatorics.mem_boundedWeakCompositions_iff, isSolutionDieFor_primePowerDie_iff hp hn k]
  constructor
  · rintro ⟨c, hsum, hle, rfl⟩
    exact ⟨c, ⟨hle, hsum⟩, rfl⟩
  · rintro ⟨c, ⟨hle, hsum⟩, rfl⟩
    exact ⟨c, hsum, hle, rfl⟩

/-- The set of `n`-dice solution dice of size `p^k` (`p` prime, `1 ≤ n`) is finite. -/
theorem finite_solutionDiceFor_prime_pow {p n : ℕ} (hp : p.Prime) (hn : 1 ≤ n) (k : ℕ) :
    {D : Die | IsSolutionDieFor n (p ^ k) D}.Finite := by
  rw [set_solutionDiceFor_prime_pow hp hn k]
  exact Finset.finite_toSet _

/-- For any prime `p` and `1 ≤ k`, there are `(2 * k - 1).choose (k - 1)` solution dice of size
`p^k` (`Set.ncard` form). -/
theorem ncard_solutionDice_prime_pow {p k : ℕ} (hp : p.Prime) (hk : 1 ≤ k) :
    ({D : Die | IsSolutionDie (p ^ k) D}).ncard = (2 * k - 1).choose (k - 1) := by
  cases k with
  | zero => omega
  | succ m =>
    rw [set_solutionDice_prime_pow hp (m + 1), Set.ncard_coe_finset,
      Finset.card_image_of_injective _ (primePowerDie_injective hp (m + 1)),
      card_boundedWeakCompositions_succ m (m + 1),
      show m + 1 + m = 2 * (m + 1) - 1 by omega, show m + 1 - 1 = m by omega]
    exact Nat.choose_symm_of_eq_add (by omega)

/-- Whenever `1 ≤ k ≤ n` and `p` is prime, the `Set.ncard` count of `n`-dice solution dice of
size `p^k` equals `(2 * k - 1).choose (k - 1)`. -/
theorem ncard_solutionDiceFor_ge {p n k : ℕ} (hp : p.Prime) (hk : 1 ≤ k) (hkn : k ≤ n) :
    ({D : Die | IsSolutionDieFor n (p ^ k) D}).ncard = (2 * k - 1).choose (k - 1) := by
  have heq : {D : Die | IsSolutionDieFor n (p ^ k) D} = {D : Die | IsSolutionDie (p ^ k) D} := by
    ext D
    simp only [Set.mem_ofPred_eq, isSolutionDieFor_primePowerDie_iff hp (hk.trans hkn) k,
      isSolutionDie_prime_pow_iff hp k]
    constructor
    · rintro ⟨c, hsum, _, rfl⟩
      exact ⟨c, hsum, rfl⟩
    · rintro ⟨c, hsum, rfl⟩
      refine ⟨c, hsum, fun i ↦ ?_, rfl⟩
      calc
        c i ≤ ∑ j : Fin k, c j :=
          Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
        _ = k := hsum
        _ ≤ n := hkn
  rw [heq, ncard_solutionDice_prime_pow hp hk]

/-! ### 3. Generating-Function Count for `n` Dice of Size `p^k` -/

private lemma coeff_mul_sum_range_X_pow (Q : Polynomial ℕ) (n s : ℕ) :
    (Q * ∑ j ∈ Finset.range (n + 1), (Polynomial.X : Polynomial ℕ) ^ j).coeff s =
      ∑ j : Fin (n + 1), if (j : ℕ) ≤ s then Q.coeff (s - (j : ℕ)) else 0 := by
  rw [Finset.mul_sum, Polynomial.finsetSum_coeff,
    ← Fin.sum_univ_eq_sum_range (fun j ↦ (Q * (Polynomial.X : Polynomial ℕ) ^ j).coeff s) (n + 1)]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Polynomial.coeff_mul_X_pow']

/-- The coefficient of `X^s` in `(1 + X + ... + X^n)^m` equals the number of tuples
`c : Fin m → Fin (n + 1)` with coordinate sum `s`. -/
theorem coeff_sum_X_pow_eq_card (n m s : ℕ) :
    ((∑ j ∈ Finset.range (n + 1), (Polynomial.X : Polynomial ℕ) ^ j) ^ m).coeff s =
      (Finset.univ.filter fun c : Fin m → Fin (n + 1) ↦ ∑ i : Fin m, (c i : ℕ) = s).card := by
  induction m generalizing s with
  | zero =>
    rw [pow_zero, Polynomial.coeff_one]
    by_cases hs : s = 0
    · subst hs
      simp
    · have hemp :
          (Finset.univ.filter fun c : Fin 0 → Fin (n + 1) ↦
            ∑ i : Fin 0, (c i : ℕ) = s) = ∅ := by
        ext c
        simp [hs, eq_comm]
      rw [hemp, Finset.card_empty, ite_eq_right fun h ↦ absurd h hs]
  | succ m ih =>
    rw [pow_succ, coeff_mul_sum_range_X_pow]
    let S : Finset (Fin (m + 1) → Fin (n + 1)) :=
      Finset.univ.filter fun c ↦ ∑ i : Fin (m + 1), (c i : ℕ) = s
    have hsplit : S.card = ∑ j : Fin (n + 1), (S.filter fun c ↦ c 0 = j).card :=
      Finset.card_eq_sum_card_fiberwise fun c _ ↦ Finset.mem_univ (c 0)
    rw [hsplit]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    split_ifs with hj
    · rw [ih (s - (j : ℕ))]
      symm
      refine Finset.card_bij (fun c _ ↦ Fin.tail c) ?_ ?_ ?_
      · intro c hc
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
        have hsum := hc.1
        rw [Fin.sum_univ_succ, hc.2] at hsum
        have : ∑ i : Fin m, (Fin.tail c i : ℕ) = s - (j : ℕ) := by
          change (j : ℕ) + ∑ i : Fin m, (Fin.tail c i : ℕ) = s at hsum
          omega
        exact this
      · intro c₁ hc₁ c₂ hc₂ htail
        simp only [Finset.mem_filter] at hc₁ hc₂
        funext i
        exact Fin.cases (hc₁.2.trans hc₂.2.symm) (fun r ↦ congrFun htail r) i
      · intro v hv
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
        refine ⟨Fin.cons j v, ?_, Fin.tail_cons (α := fun _ ↦ Fin (n + 1)) j v⟩
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Fin.cons_zero, and_true]
        rw [Fin.sum_univ_succ, Fin.cons_zero]
        have htail :
            ∑ i : Fin m, (Fin.cons (α := fun _ ↦ Fin (n + 1)) j v i.succ : ℕ) =
              ∑ i : Fin m, (v i : ℕ) :=
          Finset.sum_congr rfl fun i _ ↦ by simp [Fin.cons_succ]
        rw [htail, hv]
        omega
    · symm
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro c hc h0
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hc
      rw [Fin.sum_univ_succ, h0] at hc
      omega

/-- For any prime `p`, `1 ≤ n`, and `k : ℕ`, `{D : Die | IsSolutionDieFor n (p ^ k) D}` has
cardinality `[X^k](1 + X + ... + X^n)^k` (`Set.ncard` form). -/
theorem ncard_solutionDiceFor_prime_pow {p n k : ℕ} (hp : p.Prime) (hn : 1 ≤ n) :
    ({D : Die | IsSolutionDieFor n (p ^ k) D}).ncard =
      ((∑ j ∈ Finset.range (n + 1), (Polynomial.X : Polynomial ℕ) ^ j) ^ k).coeff k := by
  have hcard :
      (Combinatorics.boundedWeakCompositions (fun _ : Fin k ↦ n) k).card =
        (Finset.univ.filter fun c : Fin k → Fin (n + 1) ↦ ∑ i : Fin k, (c i : ℕ) = k).card := by
    refine Finset.card_bij (fun x hx ↦ fun i ↦ ⟨x i, Nat.lt_succ_of_le
      ((Combinatorics.mem_boundedWeakCompositions_iff.mp hx).1 i)⟩) ?_ ?_ ?_
    · intro x hx
      rw [Combinatorics.mem_boundedWeakCompositions_iff] at hx
      simpa using hx.2
    · intro x₁ _ x₂ _ hEq
      funext i
      exact congrArg (fun f : Fin k → Fin (n + 1) ↦ (f i : ℕ)) hEq
    · intro c hc
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc
      refine ⟨fun i ↦ (c i : ℕ), Combinatorics.mem_boundedWeakCompositions_iff.mpr
        ⟨fun i ↦ Nat.lt_succ_iff.mp (c i).isLt, hc⟩, ?_⟩
      funext i
      rfl
  rw [set_solutionDiceFor_prime_pow hp hn k, Set.ncard_coe_finset,
    Finset.card_image_of_injective _ (primePowerDie_injective hp k), hcard,
    ← coeff_sum_X_pow_eq_card n k k]

/-! ### 4. Two-Dice Counts, Central Trinomial Coefficients, and Comparisons -/

private lemma sum_range_three_X_pow :
    (∑ j ∈ Finset.range 3, (Polynomial.X : Polynomial ℕ) ^ j) =
      1 + Polynomial.X + Polynomial.X ^ 2 := by
  simp [Finset.sum_range_succ, add_assoc]

/-- For any prime `p` and `k : ℕ`,
`({D : Die | IsSolutionDieFor 2 (p ^ k) D}).ncard = Nat.centralTrinomial k`. -/
theorem ncard_solutionDiceFor_two_prime_pow_eq_centralTrinomial {p k : ℕ} (hp : p.Prime) :
    ({D : Die | IsSolutionDieFor 2 (p ^ k) D}).ncard = Nat.centralTrinomial k := by
  rw [ncard_solutionDiceFor_prime_pow hp (by decide), sum_range_three_X_pow,
    Nat.centralTrinomial_def]

/-- Binomial product identity relating `Nat.centralTrinomial_eq_sum_choose` to the `k - i` sum:
`k.choose i * (k - i).choose i = k.choose (2 * i) * (2 * i).choose i`. -/
theorem choose_mul_choose_sub_eq (k i : ℕ) :
    k.choose i * (k - i).choose i = k.choose (2 * i) * (2 * i).choose i := by
  have hi2 : i ≤ 2 * i := by omega
  have h := Nat.choose_mul (n := k) (k := 2 * i) (s := i) hi2
  rw [show 2 * i - i = i by omega] at h
  exact h.symm

/-- Binomial-theorem expansion of the central trinomial coefficient:
`Nat.centralTrinomial k = ∑ i ∈ Finset.range (k / 2 + 1), k.choose i * (k - i).choose i`. -/
theorem centralTrinomial_eq_sum_choose_sub (k : ℕ) :
    Nat.centralTrinomial k = ∑ i ∈ Finset.range (k / 2 + 1), k.choose i * (k - i).choose i := by
  rw [Nat.centralTrinomial_def,
    show (1 + Polynomial.X + Polynomial.X ^ 2 : Polynomial ℕ) =
      Polynomial.X ^ 2 + (1 + Polynomial.X) by ring,
    add_pow, Polynomial.finsetSum_coeff]
  have hterm : ∀ i ∈ Finset.range (k + 1),
      ((Polynomial.X ^ 2 : Polynomial ℕ) ^ i * (1 + Polynomial.X) ^ (k - i) *
          (k.choose i : Polynomial ℕ)).coeff k =
        if i ≤ k / 2 then k.choose i * (k - i).choose i else 0 := by
    intro i hi
    have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [← Polynomial.C_eq_natCast, Polynomial.coeff_mul_C, add_pow, Finset.mul_sum,
      Polynomial.finsetSum_coeff]
    have hinner :
        (∑ j ∈ Finset.range (k - i + 1),
          ((Polynomial.X ^ 2 : Polynomial ℕ) ^ i *
            (1 ^ j * Polynomial.X ^ (k - i - j) *
              ((k - i).choose j : Polynomial ℕ))).coeff k) =
          if i ≤ k / 2 then (k - i).choose i else 0 := by
      have hterm_j : ∀ j ∈ Finset.range (k - i + 1),
          ((Polynomial.X ^ 2 : Polynomial ℕ) ^ i *
            (1 ^ j * Polynomial.X ^ (k - i - j) *
              ((k - i).choose j : Polynomial ℕ))).coeff k =
            if j = i then (k - i).choose i else 0 := by
        intro j hj
        have hjk : j ≤ k - i := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        rw [one_pow, one_mul, ← Polynomial.C_eq_natCast, ← mul_assoc, Polynomial.coeff_mul_C,
          ← pow_mul, ← pow_add, Polynomial.coeff_X_pow]
        have hexp : k = 2 * i + (k - i - j) ↔ j = i := by omega
        simp only [hexp, Nat.cast_id]
        split_ifs with hji
        · subst hji; simp
        · simp
      rw [Finset.sum_congr rfl hterm_j]
      split_ifs with hi2
      · rw [Finset.sum_eq_single i]
        · simp
        · intro j _ hji; exact ite_eq_right hji
        · intro hmem; exact absurd (Finset.mem_range.mpr (by omega)) hmem
      · refine Finset.sum_eq_zero fun j hj ↦ ?_
        have hjk : j ≤ k - i := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        exact ite_eq_right (by omega)
    rw [hinner]
    split_ifs <;> simp [mul_comm]
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter]
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext i
  simp only [Finset.mem_filter, Finset.mem_range]
  omega

/-- Alternative derivation of `centralTrinomial_eq_sum_choose_sub` directly from
`Nat.centralTrinomial_eq_sum_choose` and `choose_mul_choose_sub_eq`. -/
theorem centralTrinomial_eq_sum_choose_sub_via_centralTrinomial (k : ℕ) :
    Nat.centralTrinomial k = ∑ i ∈ Finset.range (k / 2 + 1), k.choose i * (k - i).choose i := by
  rw [Nat.centralTrinomial_eq_sum_choose]
  refine Finset.sum_congr rfl fun i _ ↦ (choose_mul_choose_sub_eq k i).symm

/-- For any prime `p` and `k : ℕ`, `{D : Die | IsSolutionDieFor 2 (p ^ k) D}` has cardinality
`∑ i ∈ Finset.range (k / 2 + 1), k.choose i * (k - i).choose i` (`Set.ncard` form). -/
theorem ncard_solutionDiceFor_two_prime_pow {p k : ℕ} (hp : p.Prime) :
    ({D : Die | IsSolutionDieFor 2 (p ^ k) D}).ncard =
      ∑ i ∈ Finset.range (k / 2 + 1), k.choose i * (k - i).choose i := by
  rw [ncard_solutionDiceFor_two_prime_pow_eq_centralTrinomial hp,
    centralTrinomial_eq_sum_choose_sub]

/-- Evaluation of the fifth central trinomial coefficient: `Nat.centralTrinomial 5 = 51`. -/
theorem centralTrinomial_five : Nat.centralTrinomial 5 = 51 := by
  rw [centralTrinomial_eq_sum_choose_sub 5]
  decide

/-- Exact two-dice and total solution counts for dice of size `p^k` (`k = 1..5`, `p` prime):
`(1, 1), (3, 3), (7, 10), (19, 35), (51, 126)`. -/
theorem table9_values {p : ℕ} (hp : p.Prime) :
    (({D : Die | IsSolutionDieFor 2 (p ^ 1) D}).ncard = 1 ∧
      ({D : Die | IsSolutionDie (p ^ 1) D}).ncard = 1) ∧
    (({D : Die | IsSolutionDieFor 2 (p ^ 2) D}).ncard = 3 ∧
      ({D : Die | IsSolutionDie (p ^ 2) D}).ncard = 3) ∧
    (({D : Die | IsSolutionDieFor 2 (p ^ 3) D}).ncard = 7 ∧
      ({D : Die | IsSolutionDie (p ^ 3) D}).ncard = 10) ∧
    (({D : Die | IsSolutionDieFor 2 (p ^ 4) D}).ncard = 19 ∧
      ({D : Die | IsSolutionDie (p ^ 4) D}).ncard = 35) ∧
    (({D : Die | IsSolutionDieFor 2 (p ^ 5) D}).ncard = 51 ∧
      ({D : Die | IsSolutionDie (p ^ 5) D}).ncard = 126) := by
  simp only [ncard_solutionDiceFor_two_prime_pow_eq_centralTrinomial hp,
    ncard_solutionDice_prime_pow hp (by decide : 1 ≤ 1),
    ncard_solutionDice_prime_pow hp (by decide : 1 ≤ 2),
    ncard_solutionDice_prime_pow hp (by decide : 1 ≤ 3),
    ncard_solutionDice_prime_pow hp (by decide : 1 ≤ 4),
    ncard_solutionDice_prime_pow hp (by decide : 1 ≤ 5),
    Nat.centralTrinomial_one, Nat.centralTrinomial_two, Nat.centralTrinomial_three,
    Nat.centralTrinomial_four, centralTrinomial_five]
  decide

/-- For `1 ≤ k`, the two-dice solution count `Nat.centralTrinomial k` is strictly smaller than
the total solution count `(2 * k - 1).choose (k - 1)` if and only if `2 < k`. -/
theorem centralTrinomial_lt_two_mul_choose_iff {k : ℕ} (hk : 1 ≤ k) :
    Nat.centralTrinomial k < (2 * k - 1).choose (k - 1) ↔ 2 < k := by
  cases k with
  | zero => omega
  | succ m =>
    constructor
    · intro hlt
      by_contra hle
      have hm : m = 0 ∨ m = 1 := by omega
      rcases hm with rfl | rfl
      · simp at hlt
      · simp at hlt
    · intro hk2
      have hk_le : 2 ≤ m + 1 := by omega
      let A := Combinatorics.boundedWeakCompositions (fun _ : Fin (m + 1) ↦ 2) (m + 1)
      let B := Combinatorics.boundedWeakCompositions (fun _ : Fin (m + 1) ↦ m + 1) (m + 1)
      have hA_eq : A.card = Nat.centralTrinomial (m + 1) := by
        have hfin :
            A.card =
              (Finset.univ.filter fun w : Fin (m + 1) → Fin 3 ↦
                ∑ i : Fin (m + 1), (w i : ℕ) = m + 1).card := by
          refine Finset.card_bij (fun x hx ↦ fun i ↦ ⟨x i, Nat.lt_succ_of_le
            ((Combinatorics.mem_boundedWeakCompositions_iff.mp hx).1 i)⟩) ?_ ?_ ?_
          · intro x hx
            rw [Combinatorics.mem_boundedWeakCompositions_iff] at hx
            simpa using hx.2
          · intro x₁ _ x₂ _ hEq
            funext i
            exact congrArg (fun f : Fin (m + 1) → Fin 3 ↦ (f i : ℕ)) hEq
          · intro w hw
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
            refine ⟨fun i ↦ (w i : ℕ), Combinatorics.mem_boundedWeakCompositions_iff.mpr
              ⟨fun i ↦ Nat.lt_succ_iff.mp (w i).isLt, hw⟩, ?_⟩
            funext i
            rfl
        rw [hfin, Nat.centralTrinomial_eq_card_fin_three]
      have hB_eq : B.card = (2 * (m + 1) - 1).choose ((m + 1) - 1) := by
        dsimp only [B]
        rw [card_boundedWeakCompositions_succ m (m + 1),
          show m + 1 + m = 2 * (m + 1) - 1 by omega, show m + 1 - 1 = m by omega]
        exact Nat.choose_symm_of_eq_add (by omega)
      have hsub : A ⊂ B := by
        rw [Finset.ssubset_iff_of_subset
          (Combinatorics.boundedWeakCompositions_mono (fun _ ↦ hk_le) (m + 1))]
        let i₀ : Fin (m + 1) := ⟨0, by omega⟩
        let c₀ : Fin (m + 1) → ℕ := fun i ↦ if i = i₀ then m + 1 else 0
        refine ⟨c₀, Combinatorics.mem_boundedWeakCompositions_iff.mpr ⟨fun i ↦ ?_, ?_⟩, ?_⟩
        · dsimp only [c₀]; split_ifs <;> omega
        · simp [c₀]
        · intro hcA
          have hc0 := (Combinatorics.mem_boundedWeakCompositions_iff.mp hcA).1 i₀
          simp only [c₀, ↓reduceIte] at hc0
          omega
      rw [← hA_eq, ← hB_eq]
      exact Finset.card_lt_card hsub

/-- For any prime `p` and `1 ≤ k`, two-dice solution dice of size `p^k` are strictly fewer than
all solution dice of size `p^k` if and only if `2 < k`. -/
theorem ncard_solutionDiceFor_two_lt_ncard_solutionDice_iff {p k : ℕ} (hp : p.Prime)
    (hk : 1 ≤ k) :
    ({D : Die | IsSolutionDieFor 2 (p ^ k) D}).ncard <
      ({D : Die | IsSolutionDie (p ^ k) D}).ncard ↔ 2 < k := by
  rw [ncard_solutionDiceFor_two_prime_pow_eq_centralTrinomial hp,
    ncard_solutionDice_prime_pow hp hk]
  exact centralTrinomial_lt_two_mul_choose_iff hk

end Papers.arxiv_2408_10331
