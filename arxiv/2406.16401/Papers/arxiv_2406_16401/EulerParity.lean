module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sen-Peng Eu, Tung-Shan Fu, Yuan-Hsun Lo,
   "Bijective Enumeration and Sign-Imbalance for Permutation Depth and Excedances",
   arXiv:2406.16401, https://arxiv.org/abs/2406.16401v1, DOI:
   https://doi.org/10.4204/EPTCS.403.19. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Derangements.EulerianSeries
public import PaperLib.Combinatorics.Enumerative.FelPolynomial.Identities

/-!
# Euler's Excedance Parity Theorem and Alternating Permutation Generating Series

Formalization of Euler's classical excedance sign-imbalance identity (Theorem 1.2(ii) of
*Bijective Enumeration and Sign-Imbalance for Permutation Depth and Excedances* by
Sen-Peng Eu, Tung-Shan Fu, and Yuan-Hsun Lo, `arXiv:2406.16401v1`), together with the down-up
alternating-permutation characterization of Euler zigzag numbers $E_n$, the binomial recurrence
for Hirzebruch–Eulerian polynomials, and the `n = 0` boundary evaluation.

## Main declarations

* `eulerZigzag_five`: evaluation $E_5 = 16$ via André's recurrence.
* `card_downUpPerms_eq_eulerZigzag`,
  `one_add_sin_mul_inv_cos_eq_mk_card_downUpPerms`: identification of the down-up
  alternating permutation counts `(downUpPerms n).card` with `Nat.eulerZigzag n` and the
  exponential generating series `(1 + sin X) * (cos X)⁻¹ = sec X + tan X`.
* `hirzebruchEulerianPoly_eq_binomial_sum`: binomial recurrence
  $p_n(X) = (1 - X)^n + X \sum_{k=0}^{n-1} \binom{n}{k} (1 - X)^k p_{n-k}(X)$ for $1 \le n$
  over any commutative ring $R$.
* `sum_perm_neg_one_pow_excedanceCount_eq_eval_neg_one`,
  `sum_perm_neg_one_pow_excedanceCount_recurrence`: specialization to $X = -1$ and the
  universal binomial recurrence for $\sum_{\sigma \in \mathfrak{S}_n} (-1)^{\mathrm{exc}(\sigma)}$
  valid for all $n \in \mathbb{N}$ over any commutative ring $R$.
* `sum_perm_neg_one_pow_excedanceCount_of_odd`,
  `sum_perm_neg_one_pow_excedanceCount_of_even`,
  `sum_perm_neg_one_pow_excedanceCount`,
  `sum_perm_neg_one_pow_excedanceCount_zero`: Euler's excedance parity identity for all
  $1 \le n$ over any commutative ring $R$ and the boundary evaluation at $n = 0$.
* `eulerParity_witnesses`, `eulerParity_zero_boundary_witness`: concrete
  evaluations for $0 \le n \le 5$ in $\mathbb{Z}$ and sharpness of the $1 \le n$ hypothesis in the
  even case.

## Source correspondence

- `Bijective-Enumeration-formatted-abstract.tex` (Section 1.2):
  - Lines 191–196: classical Euler numbers $E_n$ via $\tan z + \sec z$ and down-up alternating
    permutations (`card_downUpPerms_eq_eulerZigzag`,
    `one_add_sin_mul_inv_cos_eq_mk_card_downUpPerms`, `eulerZigzag_five`).
  - Theorem 1.2, part (ii) (lines 218–225):
    `sum_perm_neg_one_pow_excedanceCount`,
    `sum_perm_neg_one_pow_excedanceCount_of_odd`,
    `sum_perm_neg_one_pow_excedanceCount_of_even`,
    `sum_perm_neg_one_pow_excedanceCount_zero`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2406_16401

open scoped Nat Polynomial PowerSeries
open Equiv (Perm)
open Equiv.Perm (downUpPerms card_downUpPerms_eq_card_upDownPerms eulerianPoly
  eulerianPoly_eq_sum_eulerianNumber sum_perm_excedanceCount_eq_eulerianPoly)

section AlternatingCount

/-- Initial evaluation $E_5 = 16$ via André's recurrence. -/
@[scoped simp, scoped grind =]
theorem eulerZigzag_five : Nat.eulerZigzag 5 = 16 := by
  have h := PaperLib.Nat.two_mul_eulerZigzag_succ (n := 4) (by omega)
  simp [Finset.sum_range_succ, Nat.choose] at h
  omega

/-- The number of down-up alternating permutations in `Perm (Fin n)`
($\sigma_0 > \sigma_1 < \cdots$) equals `Nat.eulerZigzag n`. -/
theorem card_downUpPerms_eq_eulerZigzag (n : ℕ) : (downUpPerms n).card = Nat.eulerZigzag n := by
  rw [card_downUpPerms_eq_card_upDownPerms, Nat.eulerZigzag_def]

/-- Initial evaluation `(downUpPerms 0).card = 1`. -/
@[scoped simp] theorem card_downUpPerms_zero : (downUpPerms 0).card = 1 := by
  rw [card_downUpPerms_eq_eulerZigzag, Nat.eulerZigzag_zero]

/-- Initial evaluation `(downUpPerms 1).card = 1`. -/
@[scoped simp] theorem card_downUpPerms_one : (downUpPerms 1).card = 1 := by
  rw [card_downUpPerms_eq_eulerZigzag, Nat.eulerZigzag_one]

/-- Initial evaluation `(downUpPerms 2).card = 1`. -/
@[scoped simp] theorem card_downUpPerms_two : (downUpPerms 2).card = 1 := by
  rw [card_downUpPerms_eq_eulerZigzag, Nat.eulerZigzag_two]

/-- Initial evaluation `(downUpPerms 3).card = 2`. -/
@[scoped simp] theorem card_downUpPerms_three : (downUpPerms 3).card = 2 := by
  rw [card_downUpPerms_eq_eulerZigzag, Nat.eulerZigzag_three]

/-- Initial evaluation `(downUpPerms 4).card = 5`. -/
@[scoped simp] theorem card_downUpPerms_four : (downUpPerms 4).card = 5 := by
  rw [card_downUpPerms_eq_eulerZigzag, Nat.eulerZigzag_four]

/-- Initial evaluation `(downUpPerms 5).card = 16`. -/
@[scoped simp] theorem card_downUpPerms_five : (downUpPerms 5).card = 16 := by
  rw [card_downUpPerms_eq_eulerZigzag, eulerZigzag_five]

/-- Exponential generating series characterization of down-up alternating permutation counts:
$\sec(X) + \tan(X) = \sum_{n \ge 0} \lvert \mathrm{DownUp}_n \rvert \frac{X^n}{n!}$ over any
commutative $\mathbb{Q}$-algebra $R$. -/
theorem one_add_sin_mul_inv_cos_eq_mk_card_downUpPerms
    (R : Type*) [CommRing R] [Algebra ℚ R] :
    (1 + PowerSeries.sin R) * Ring.inverse (PowerSeries.cos R) =
      PowerSeries.mk fun n ↦ algebraMap ℚ R (((downUpPerms n).card : ℚ) / (n ! : ℚ)) := by
  rw [PaperLib.PowerSeries.one_add_sin_mul_inv_cos_eq_eulerZigzagSeries,
    PaperLib.PowerSeries.eulerZigzagSeries_def]
  simp_rw [card_downUpPerms_eq_eulerZigzag]

end AlternatingCount

section BinomialRecurrence

/-- **Binomial recurrence for Hirzebruch–Eulerian polynomials**: over any commutative ring $R$ and
for every $n \ge 1$,
$$
  p_n(X) = (1 - X)^n + X \sum_{k = 0}^{n - 1} \binom{n}{k} (1 - X)^k p_{n - k}(X).
$$ -/
theorem hirzebruchEulerianPoly_eq_binomial_sum {R : Type*} [CommRing R] {n : ℕ} (hn : 1 ≤ n) :
    Polynomial.hirzebruchEulerianPoly R n =
      (1 - Polynomial.X) ^ n +
        Polynomial.X * ∑ k ∈ Finset.range n,
          Polynomial.C (n.choose k : R) * (1 - Polynomial.X) ^ k *
            Polynomial.hirzebruchEulerianPoly R (n - k) := by
  have h1sub : (1 - PowerSeries.X : R⟦X⟧) * PowerSeries.mk (fun _ : ℕ ↦ (1 : R)) = 1 := by
    ext k
    cases k with
    | zero => simp
    | succ k =>
      rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_mk, PowerSeries.coeff_succ_X_mul,
        PowerSeries.coeff_mk, sub_self, PowerSeries.coeff_one,
        ite_eq_right (Nat.succ_ne_zero k)]
  have hpow0 :
      (1 - PowerSeries.X : R⟦X⟧) ^ (n + 1) * PowerSeries.mk (fun _ : ℕ ↦ (1 : R)) =
        (1 - PowerSeries.X : R⟦X⟧) ^ n := by
    rw [pow_succ, mul_assoc, h1sub, mul_one]
  have hshift :
      PowerSeries.X * PowerSeries.mk (fun r : ℕ ↦ ((r + 1 : ℕ) : R) ^ n) =
        PowerSeries.mk (fun r : ℕ ↦ (r : R) ^ n) := by
    ext r
    cases r with
    | zero => simp [zero_pow (Nat.ne_of_gt hn)]
    | succ r => rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_mk, PowerSeries.coeff_mk]
  have hlhs :
      PowerSeries.X *
          ((1 - PowerSeries.X : R⟦X⟧) ^ (n + 1) *
            PowerSeries.mk (fun r : ℕ ↦ ((r + 1 : ℕ) : R) ^ n)) =
        PowerSeries.X * (Polynomial.hirzebruchEulerianPoly R n : R⟦X⟧) := by
    rw [mul_left_comm, hshift, PowerSeries.one_sub_X_pow_mul_sum_pow R hn]
  have hlhs' :
      (1 - PowerSeries.X : R⟦X⟧) ^ (n + 1) *
          PowerSeries.mk (fun r : ℕ ↦ ((r + 1 : ℕ) : R) ^ n) =
        (Polynomial.hirzebruchEulerianPoly R n : R⟦X⟧) := by
    ext m
    have hm := congrArg (PowerSeries.coeff (m + 1)) hlhs
    rwa [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_succ_X_mul] at hm
  have hbin :
      PowerSeries.mk (fun r : ℕ ↦ ((r + 1 : ℕ) : R) ^ n) =
        ∑ k ∈ Finset.range (n + 1),
          PowerSeries.C (n.choose k : R) * PowerSeries.mk (fun r : ℕ ↦ (r : R) ^ (n - k)) := by
    ext r
    rw [PowerSeries.coeff_mk, map_sum]
    simp_rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_mk]
    have hadd : ((r + 1 : ℕ) : R) ^ n = (1 + (r : R)) ^ n := by
      rw [Nat.cast_add, Nat.cast_one, add_comm]
    rw [hadd, add_pow]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [one_pow, one_mul, mul_comm]
  have hrhs :
      (1 - PowerSeries.X : R⟦X⟧) ^ (n + 1) *
          PowerSeries.mk (fun r : ℕ ↦ ((r + 1 : ℕ) : R) ^ n) =
        (1 - PowerSeries.X : R⟦X⟧) ^ n +
          PowerSeries.X * ∑ k ∈ Finset.range n,
            PowerSeries.C (n.choose k : R) * (1 - PowerSeries.X : R⟦X⟧) ^ k *
              (Polynomial.hirzebruchEulerianPoly R (n - k) : R⟦X⟧) := by
    rw [hbin, Finset.mul_sum, Finset.sum_range_succ, add_comm]
    congr 1
    · rw [Nat.choose_self, Nat.cast_one, map_one, one_mul]
      simpa only [Nat.sub_self, pow_zero] using hpow0
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkn : k < n := Finset.mem_range.mp hk
      have hpow_split : (1 - PowerSeries.X : R⟦X⟧) ^ (n + 1) =
          (1 - PowerSeries.X : R⟦X⟧) ^ k * (1 - PowerSeries.X : R⟦X⟧) ^ (n - k + 1) := by
        rw [← pow_add, show k + (n - k + 1) = n + 1 by omega]
      calc
        (1 - PowerSeries.X : R⟦X⟧) ^ (n + 1) *
            (PowerSeries.C (n.choose k : R) * PowerSeries.mk (fun r : ℕ ↦ (r : R) ^ (n - k)))
          = PowerSeries.C (n.choose k : R) * (1 - PowerSeries.X : R⟦X⟧) ^ k *
              ((1 - PowerSeries.X : R⟦X⟧) ^ (n - k + 1) *
                PowerSeries.mk (fun r : ℕ ↦ (r : R) ^ (n - k))) := by
              rw [hpow_split]; ring
        _ = PowerSeries.C (n.choose k : R) * (1 - PowerSeries.X : R⟦X⟧) ^ k *
              (PowerSeries.X * (Polynomial.hirzebruchEulerianPoly R (n - k) : R⟦X⟧)) := by
              rw [PowerSeries.one_sub_X_pow_mul_sum_pow R (by omega : 1 ≤ n - k)]
        _ = PowerSeries.X * (PowerSeries.C (n.choose k : R) * (1 - PowerSeries.X : R⟦X⟧) ^ k *
              (Polynomial.hirzebruchEulerianPoly R (n - k) : R⟦X⟧)) := by ring
  have hcoe_sum :
      (∑ k ∈ Finset.range n,
          PowerSeries.C (n.choose k : R) * (1 - PowerSeries.X : R⟦X⟧) ^ k *
            (Polynomial.hirzebruchEulerianPoly R (n - k) : R⟦X⟧)) =
        ((∑ k ∈ Finset.range n,
            Polynomial.C (n.choose k : R) * (1 - Polynomial.X) ^ k *
              Polynomial.hirzebruchEulerianPoly R (n - k) : R[X]) : R⟦X⟧) := by
    ext d
    rw [Polynomial.coeff_coe, Polynomial.finsetSum_coeff, map_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← Polynomial.coeff_coe]
    congr 1
    simp only [Polynomial.coe_mul, Polynomial.coe_C, Polynomial.coe_pow, Polynomial.coe_sub,
      Polynomial.coe_one, Polynomial.coe_X]
  have heq :
      (Polynomial.hirzebruchEulerianPoly R n : R⟦X⟧) =
        (((1 - Polynomial.X) ^ n +
          Polynomial.X * ∑ k ∈ Finset.range n,
            Polynomial.C (n.choose k : R) * (1 - Polynomial.X) ^ k *
              Polynomial.hirzebruchEulerianPoly R (n - k) : R[X]) : R⟦X⟧) := by
    rw [← hlhs', hrhs, hcoe_sum]
    simp
  ext d
  have hd := congrArg (PowerSeries.coeff d) heq
  rwa [Polynomial.coeff_coe, Polynomial.coeff_coe] at hd

/-- Boundary value at $n = 0$: $\sum_{\sigma \in \mathfrak{S}_0} (-1)^{\mathrm{exc}(\sigma)} = 1$
over any commutative ring $R$. -/
theorem sum_perm_neg_one_pow_excedanceCount_zero {R : Type*} [CommRing R] :
    ∑ σ : Perm (Fin 0), (-1 : R) ^ σ.excedanceCount = 1 := by
  simp [Finset.univ_unique]

/-- For $1 \le n$ over any commutative ring $R$, the alternating excedance sum equals the
evaluation of `Polynomial.hirzebruchEulerianPoly R n` at $-1$. -/
theorem sum_perm_neg_one_pow_excedanceCount_eq_eval_neg_one {R : Type*} [CommRing R] {n : ℕ}
    (hn : 1 ≤ n) :
    ∑ σ : Perm (Fin n), (-1 : R) ^ σ.excedanceCount =
      (Polynomial.hirzebruchEulerianPoly R n).eval (-1) := by
  have hperm :
      ∑ σ : Perm (Fin n), (-1 : R) ^ σ.excedanceCount = eulerianPoly (-1 : R) 1 n := by
    simpa only [one_pow, mul_one] using
      sum_perm_excedanceCount_eq_eulerianPoly (-1 : R) 1 n
  rw [hperm, eulerianPoly_eq_sum_eulerianNumber (-1 : R) 1 hn]
  have hdeg : (Polynomial.hirzebruchEulerianPoly R n).natDegree < n :=
    lt_of_le_of_lt (Polynomial.natDegree_hirzebruchEulerianPoly_le R n) (by omega)
  rw [Polynomial.eval_eq_sum_range' hdeg]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Polynomial.coeff_hirzebruchEulerianPoly_of_pos R hn, one_pow, mul_one]

/-- Universal binomial recurrence for the alternating excedance sum over any commutative ring $R$:
for all $n \in \mathbb{N}$,
$$
  e_n + \sum_{k = 0}^n \binom{n}{k} 2^k e_{n - k} = 2 \cdot 2^n,
  \qquad
  e_n := \sum_{\sigma \in \mathfrak{S}_n} (-1)^{\mathrm{exc}(\sigma)}.
$$ -/
theorem sum_perm_neg_one_pow_excedanceCount_recurrence {R : Type*} [CommRing R] (n : ℕ) :
    (∑ σ : Perm (Fin n), (-1 : R) ^ σ.excedanceCount) +
        ∑ k ∈ Finset.range (n + 1),
          (n.choose k : R) * (2 : R) ^ k *
            (∑ σ : Perm (Fin (n - k)), (-1 : R) ^ σ.excedanceCount) =
      2 * (2 : R) ^ n := by
  cases n with
  | zero =>
    simp
    ring
  | succ m =>
    have hm : 1 ≤ m + 1 := Nat.succ_pos m
    have hpoly := congrArg (Polynomial.evalRingHom (-1 : R))
      (hirzebruchEulerianPoly_eq_binomial_sum (R := R) hm)
    simp only [map_add, map_pow, map_sub, map_one, map_mul, map_sum, Polynomial.coe_evalRingHom,
      Polynomial.eval_X, Polynomial.eval_C] at hpoly
    have htwo : (1 - (-1 : R)) = 2 := by ring
    rw [htwo, ← sum_perm_neg_one_pow_excedanceCount_eq_eval_neg_one hm] at hpoly
    have hsum :
        (∑ k ∈ Finset.range (m + 1),
          ((m + 1).choose k : R) * (2 : R) ^ k *
            (Polynomial.hirzebruchEulerianPoly R (m + 1 - k)).eval (-1)) =
          ∑ k ∈ Finset.range (m + 1),
            ((m + 1).choose k : R) * (2 : R) ^ k *
              (∑ σ : Perm (Fin (m + 1 - k)), (-1 : R) ^ σ.excedanceCount) := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkm : 1 ≤ m + 1 - k := by
        have hlt := Finset.mem_range.mp hk
        omega
      rw [sum_perm_neg_one_pow_excedanceCount_eq_eval_neg_one hkm]
    rw [hsum] at hpoly
    rw [Finset.sum_range_succ, Nat.choose_self, Nat.cast_one, one_mul, Nat.sub_self,
      sum_perm_neg_one_pow_excedanceCount_zero, mul_one]
    linear_combination hpoly

end BinomialRecurrence

section EulerParityIdentity

private noncomputable def expMulRat (a : ℚ) : ℚ⟦X⟧ :=
  PowerSeries.mk fun k ↦ a ^ k / (k ! : ℚ)

private lemma expMulRat_mul (a b : ℚ) : expMulRat a * expMulRat b = expMulRat (a + b) := by
  ext n
  rw [expMulRat, expMulRat, expMulRat, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, PowerSeries.coeff_mk]
  simp_rw [PowerSeries.coeff_mk]
  have hfac : (n ! : ℚ) ≠ 0 := by positivity
  apply mul_right_cancel₀ hfac
  rw [div_mul_cancel₀ _ hfac, Finset.sum_mul, add_pow]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hkfac : (k ! : ℚ) ≠ 0 := by positivity
  have hnkfac : ((n - k)! : ℚ) ≠ 0 := by positivity
  have hch : (n ! : ℚ) = (n.choose k : ℚ) * (k ! : ℚ) * ((n - k)! : ℚ) := by
    exact_mod_cast (Nat.choose_mul_factorial_mul_factorial hkn).symm
  rw [hch]
  field_simp [hkfac, hnkfac]

private lemma expMulRat_zero : expMulRat 0 = 1 := by
  ext n
  cases n with
  | zero => simp [expMulRat]
  | succ n => simp [expMulRat]

private lemma two_mul_cosh_eq :
    2 * PowerSeries.cosh ℚ = expMulRat 1 + expMulRat (-1) := by
  ext n
  rw [← map_ofNat PowerSeries.C 2, PowerSeries.coeff_C_mul, PowerSeries.coeff_cosh, map_add,
    expMulRat, expMulRat, PowerSeries.coeff_mk, PowerSeries.coeff_mk]
  simp only [Algebra.algebraMap_self, RingHom.id_apply, one_pow]
  rcases Nat.even_or_odd n with heven | hodd
  · rw [ite_eq_left heven, heven.neg_one_pow]
    ring
  · rw [ite_eq_right (Nat.not_even_iff_odd.mpr hodd), hodd.neg_one_pow]
    ring

private lemma two_mul_sinh_eq :
    2 * PowerSeries.sinh ℚ = expMulRat 1 - expMulRat (-1) := by
  ext n
  rw [← map_ofNat PowerSeries.C 2, PowerSeries.coeff_C_mul, PowerSeries.coeff_sinh, map_sub,
    expMulRat, expMulRat, PowerSeries.coeff_mk, PowerSeries.coeff_mk]
  simp only [Algebra.algebraMap_self, RingHom.id_apply, one_pow]
  rcases Nat.even_or_odd n with heven | hodd
  · rw [ite_eq_right (Nat.not_odd_iff_even.mpr heven), heven.neg_one_pow]
    ring
  · rw [ite_eq_left hodd, hodd.neg_one_pow]
    ring

private noncomputable def excAltSeries : ℚ⟦X⟧ :=
  PowerSeries.mk fun n ↦
    (∑ σ : Perm (Fin n), (-1 : ℚ) ^ σ.excedanceCount) / (n ! : ℚ)

private lemma excAltSeries_eq_one_add_tanh : excAltSeries = 1 + PaperLib.PowerSeries.tanh ℚ := by
  have hrec : excAltSeries + expMulRat 2 * excAltSeries = 2 * expMulRat 2 := by
    ext n
    rw [map_add, excAltSeries, expMulRat, PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, PowerSeries.coeff_mk,
      ← map_ofNat PowerSeries.C 2, PowerSeries.coeff_C_mul, PowerSeries.coeff_mk]
    simp_rw [PowerSeries.coeff_mk]
    have hfac : (n ! : ℚ) ≠ 0 := by positivity
    apply mul_right_cancel₀ hfac
    rw [add_mul, div_mul_cancel₀ _ hfac, mul_assoc (2 : ℚ), div_mul_cancel₀ _ hfac,
      Finset.sum_mul]
    have hsum :
        (∑ k ∈ Finset.range (n + 1),
          (2 : ℚ) ^ k / (k ! : ℚ) *
            ((∑ σ : Perm (Fin (n - k)), (-1 : ℚ) ^ σ.excedanceCount) / ((n - k)! : ℚ)) *
            (n ! : ℚ)) =
          ∑ k ∈ Finset.range (n + 1),
            (n.choose k : ℚ) * (2 : ℚ) ^ k *
              (∑ σ : Perm (Fin (n - k)), (-1 : ℚ) ^ σ.excedanceCount) := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have hkfac : (k ! : ℚ) ≠ 0 := by positivity
      have hnkfac : ((n - k)! : ℚ) ≠ 0 := by positivity
      have hch : (n ! : ℚ) = (n.choose k : ℚ) * (k ! : ℚ) * ((n - k)! : ℚ) := by
        exact_mod_cast (Nat.choose_mul_factorial_mul_factorial hkn).symm
      rw [hch]
      field_simp [hkfac, hnkfac]
    rw [hsum]
    simpa only [mul_assoc] using sum_perm_neg_one_pow_excedanceCount_recurrence (R := ℚ) n
  have hmul := congrArg (expMulRat (-1) * ·) hrec
  have hexp1_neg : expMulRat (-1) * expMulRat 1 = 1 := by
    rw [expMulRat_mul, neg_add_cancel, expMulRat_zero]
  have hexp2 : expMulRat 2 = expMulRat 1 * expMulRat 1 := by
    rw [expMulRat_mul, one_add_one_eq_two]
  have hLHS :
      expMulRat (-1) * (excAltSeries + expMulRat 2 * excAltSeries) =
        2 * PowerSeries.cosh ℚ * excAltSeries := by
    calc
      expMulRat (-1) * (excAltSeries + expMulRat 2 * excAltSeries)
        = (expMulRat (-1) + (expMulRat (-1) * expMulRat 1) * expMulRat 1) * excAltSeries := by
          rw [hexp2]; ring
      _ = (expMulRat 1 + expMulRat (-1)) * excAltSeries := by
          rw [hexp1_neg, one_mul, add_comm]
      _ = 2 * PowerSeries.cosh ℚ * excAltSeries := by rw [← two_mul_cosh_eq]
  have hRHS :
      expMulRat (-1) * (2 * expMulRat 2) =
        2 * PowerSeries.cosh ℚ * (1 + PaperLib.PowerSeries.tanh ℚ) := by
    calc
      expMulRat (-1) * (2 * expMulRat 2)
        = 2 * ((expMulRat (-1) * expMulRat 1) * expMulRat 1) := by rw [hexp2]; ring
      _ = 2 * expMulRat 1 := by rw [hexp1_neg, one_mul]
      _ = (expMulRat 1 + expMulRat (-1)) + (expMulRat 1 - expMulRat (-1)) := by ring
      _ = 2 * PowerSeries.cosh ℚ + 2 * PowerSeries.sinh ℚ := by
          rw [two_mul_cosh_eq, two_mul_sinh_eq]
      _ = 2 * PowerSeries.cosh ℚ * (1 + PaperLib.PowerSeries.tanh ℚ) := by
          rw [mul_add, mul_one, mul_assoc, PaperLib.PowerSeries.cosh_mul_tanh ℚ]
  rw [hLHS, hRHS] at hmul
  have h2cosh_unit : IsUnit (2 * PowerSeries.cosh ℚ) := by
    rw [PowerSeries.isUnit_iff_constantCoeff, ← map_ofNat PowerSeries.C 2, map_mul,
      PowerSeries.constantCoeff_C, PowerSeries.constantCoeff_cosh, mul_one]
    exact isUnit_iff_ne_zero.mpr (by norm_num)
  exact h2cosh_unit.mul_left_cancel hmul

private lemma sum_perm_neg_one_pow_excedanceCount_int_of_odd {n : ℕ} (hn : Odd n) :
    ∑ σ : Perm (Fin n), (-1 : ℤ) ^ σ.excedanceCount =
      (-1 : ℤ) ^ ((n - 1) / 2) * (Nat.eulerZigzag n : ℤ) := by
  obtain ⟨j, rfl⟩ := hn
  have hc := congrArg (PowerSeries.coeff (2 * j + 1)) excAltSeries_eq_one_add_tanh
  rw [excAltSeries, PowerSeries.coeff_mk, map_add, PowerSeries.coeff_one,
    ite_eq_right (Nat.succ_ne_zero (2 * j)), zero_add,
    PaperLib.PowerSeries.coeff_tanh_two_mul_add_one] at hc
  simp only [Algebra.algebraMap_self, RingHom.id_apply] at hc
  have hfac : (((2 * j + 1)! : ℚ)) ≠ 0 := by positivity
  have hrat :
      (∑ σ : Perm (Fin (2 * j + 1)), (-1 : ℚ) ^ σ.excedanceCount) =
        (-1 : ℚ) ^ j * (Nat.eulerZigzag (2 * j + 1) : ℚ) := by
    apply mul_right_cancel₀ (inv_ne_zero hfac)
    simpa only [div_eq_mul_inv] using hc
  have hcast :
      ((∑ σ : Perm (Fin (2 * j + 1)), (-1 : ℤ) ^ σ.excedanceCount : ℤ) : ℚ) =
        (((-1 : ℤ) ^ ((2 * j + 1 - 1) / 2) * (Nat.eulerZigzag (2 * j + 1) : ℤ) : ℤ) : ℚ) := by
    push_cast
    rw [show 2 * j / 2 = j by omega]
    exact hrat
  exact Int.cast_injective hcast

private lemma sum_perm_neg_one_pow_excedanceCount_int_of_even {n : ℕ} (heven : Even n)
    (hne : n ≠ 0) :
    ∑ σ : Perm (Fin n), (-1 : ℤ) ^ σ.excedanceCount = 0 := by
  obtain ⟨j, rfl⟩ := heven
  have hj : j + j = 2 * j := by omega
  rw [hj] at hne ⊢
  have hc := congrArg (PowerSeries.coeff (2 * j)) excAltSeries_eq_one_add_tanh
  rw [excAltSeries, PowerSeries.coeff_mk, map_add, PowerSeries.coeff_one,
    ite_eq_right hne, zero_add, PaperLib.PowerSeries.coeff_tanh_two_mul, div_eq_zero_iff] at hc
  have hfac : (((2 * j)! : ℚ)) ≠ 0 := by positivity
  have hrat : ∑ σ : Perm (Fin (2 * j)), (-1 : ℚ) ^ σ.excedanceCount = 0 :=
    hc.resolve_right hfac
  have hcast :
      ((∑ σ : Perm (Fin (2 * j)), (-1 : ℤ) ^ σ.excedanceCount : ℤ) : ℚ) = ((0 : ℤ) : ℚ) := by
    push_cast
    exact hrat
  exact Int.cast_injective hcast

/-- **Euler's excedance parity identity** (odd case): over any commutative ring $R$, for every odd
$n \in \mathbb{N}$,
$$
  \sum_{\sigma \in \mathfrak{S}_n} (-1)^{\mathrm{exc}(\sigma)}
  = (-1)^{(n - 1) / 2} E_n.
$$ -/
theorem sum_perm_neg_one_pow_excedanceCount_of_odd {R : Type*} [CommRing R] {n : ℕ} (hn : Odd n) :
    ∑ σ : Perm (Fin n), (-1 : R) ^ σ.excedanceCount =
      (-1 : R) ^ ((n - 1) / 2) * (Nat.eulerZigzag n : R) := by
  have h := congrArg (Int.castRingHom R) (sum_perm_neg_one_pow_excedanceCount_int_of_odd hn)
  simpa using h

/-- **Euler's excedance parity identity** (even case): over any commutative ring $R$, for every
nonzero even $n \in \mathbb{N}$,
$$
  \sum_{\sigma \in \mathfrak{S}_n} (-1)^{\mathrm{exc}(\sigma)} = 0.
$$ -/
theorem sum_perm_neg_one_pow_excedanceCount_of_even {R : Type*} [CommRing R] {n : ℕ}
    (heven : Even n) (hne : n ≠ 0) :
    ∑ σ : Perm (Fin n), (-1 : R) ^ σ.excedanceCount = 0 := by
  have h := congrArg (Int.castRingHom R)
    (sum_perm_neg_one_pow_excedanceCount_int_of_even heven hne)
  simpa using h

/-- **Euler's classical excedance parity theorem**: over any commutative ring $R$ and for every
$1 \le n$,
$$
  \sum_{\sigma \in \mathfrak{S}_n} (-1)^{\mathrm{exc}(\sigma)} =
  \begin{cases}
    (-1)^{(n - 1) / 2} E_n & \text{if } n \text{ is odd},\\
    0 & \text{if } n \text{ is even}.
  \end{cases}
$$ -/
theorem sum_perm_neg_one_pow_excedanceCount {R : Type*} [CommRing R] {n : ℕ} (hn : 1 ≤ n) :
    ∑ σ : Perm (Fin n), (-1 : R) ^ σ.excedanceCount =
      if Odd n then (-1 : R) ^ ((n - 1) / 2) * (Nat.eulerZigzag n : R) else 0 := by
  rcases Nat.even_or_odd n with heven | hodd
  · rw [ite_eq_right (Nat.not_odd_iff_even.mpr heven)]
    exact sum_perm_neg_one_pow_excedanceCount_of_even heven (by omega)
  · rw [ite_eq_left hodd]
    exact sum_perm_neg_one_pow_excedanceCount_of_odd hodd

end EulerParityIdentity

section Witnesses

/-- Non-vacuity witness in $\mathbb{Z}$ verifying Euler's excedance parity theorem across
$n = 1, 2, 3, 4, 5$ (yielding $(1, 0, -2, 0, 16)$). -/
theorem eulerParity_witnesses :
    (∑ σ : Perm (Fin 1), (-1 : ℤ) ^ σ.excedanceCount) = 1 ∧
      (∑ σ : Perm (Fin 2), (-1 : ℤ) ^ σ.excedanceCount) = 0 ∧
      (∑ σ : Perm (Fin 3), (-1 : ℤ) ^ σ.excedanceCount) = -2 ∧
      (∑ σ : Perm (Fin 4), (-1 : ℤ) ^ σ.excedanceCount) = 0 ∧
      (∑ σ : Perm (Fin 5), (-1 : ℤ) ^ σ.excedanceCount) = 16 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [sum_perm_neg_one_pow_excedanceCount_of_odd (n := 1) (by decide)]
    norm_num
  · exact sum_perm_neg_one_pow_excedanceCount_of_even (n := 2) (by decide) (by omega)
  · rw [sum_perm_neg_one_pow_excedanceCount_of_odd (n := 3) (by decide)]
    norm_num
  · exact sum_perm_neg_one_pow_excedanceCount_of_even (n := 4) (by decide) (by omega)
  · rw [sum_perm_neg_one_pow_excedanceCount_of_odd (n := 5) (by decide)]
    norm_num

/-- Sharpness witness for the `1 ≤ n` hypothesis in the even case: at $n = 0$ (even), the sum
over $\mathfrak{S}_0$ equals $1 \neq 0$. -/
theorem eulerParity_zero_boundary_witness :
    Even 0 ∧ (∑ σ : Perm (Fin 0), (-1 : ℤ) ^ σ.excedanceCount) ≠ 0 := by
  refine ⟨Even.zero, ?_⟩
  rw [sum_perm_neg_one_pow_excedanceCount_zero]
  exact one_ne_zero

end Witnesses

end Papers.arxiv_2406_16401
