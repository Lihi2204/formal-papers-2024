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

public import Papers.arxiv_2403_01923.SquareDecomp

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Explicit Formulas and Existence Criteria for Square Solutions of Linear Congruences

This module establishes the explicit closed-form count $S_n(b; a_1, \dots, a_k)$ of restricted
square solutions to $\sum_{i=1}^k a_i x_i \equiv b \pmod n$ for odd $n \ge 1$ in terms of
Ramanujan sums and Legendre Gauss sums, proves its coprime-coefficient specialization (both the
repaired inner product with $\left(\frac{a_i}{p}\right)$ factors and the quadratic-residue
specialization), exhibits the concrete counterexample modulo $3$ to the unedited statement, and
formalizes existence criteria via subset sums, Hull's conditions, and concrete benchmarks modulo
$9$ and $27$ under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2403.01923».rhoIndicator`, `Papers.«arxiv-2403.01923».squareSK`,
  `Papers.«arxiv-2403.01923».squareSolutionCount_prime_pow`,
  `Papers.«arxiv-2403.01923».squareSolutionCount_eq_prod_primeFactors`: explicit prime-power and
  odd-modulus counting formulas for square solutions.
* `Papers.«arxiv-2403.01923».squareSK_eq_coprime`,
  `Papers.«arxiv-2403.01923».squareSK_eq_of_legendreSym_eq_one`,
  `Papers.«arxiv-2403.01923».counterexample_squareCorollary`,
  `Papers.«arxiv-2403.01923».squareSolutionCount_nine_two_benchmark`: coprime-coefficient
  simplification, quadratic-residue specialization, counterexample modulo $3$, and benchmark
  modulo $9$.
-/

public section

namespace Papers.arxiv_2403_01923

open Finset
open scoped ArithmeticFunction.Moebius

/-! ### Section 1 & 4.6: Explicit Counting Formula for Square Solutions -/

/-- Indicator function $\varrho_j(x)$ returning $1$ if $\gcd(x, p^{\ell - j}) = p^{\ell - j - 1}$
and $0$ otherwise. -/
def rhoIndicator (p ℓ j : ℕ) (x : ℤ) : ℂ :=
  if Int.gcd x (p ^ (ℓ - j)) = p ^ (ℓ - j - 1) then 1 else 0

/-- Definitional unfolding of `rhoIndicator`. -/
theorem rhoIndicator_def (p ℓ j : ℕ) (x : ℤ) :
    rhoIndicator p ℓ j x = if Int.gcd x (p ^ (ℓ - j)) = p ^ (ℓ - j - 1) then 1 else 0 := by
  rw [rhoIndicator]

/-- Evaluation of `rhoIndicator` when $\gcd(x, p^{\ell - j}) = p^{\ell - j - 1}$. -/
@[simp, grind =]
theorem rhoIndicator_of_eq {p ℓ j : ℕ} {x : ℤ}
    (h : Int.gcd x (p ^ (ℓ - j)) = p ^ (ℓ - j - 1)) :
    rhoIndicator p ℓ j x = 1 := by
  rw [rhoIndicator_def, ite_eq_left h]

/-- Evaluation of `rhoIndicator` when $\gcd(x, p^{\ell - j}) \neq p^{\ell - j - 1}$. -/
@[simp, grind =]
theorem rhoIndicator_of_ne {p ℓ j : ℕ} {x : ℤ}
    (h : Int.gcd x (p ^ (ℓ - j)) ≠ p ^ (ℓ - j - 1)) :
    rhoIndicator p ℓ j x = 0 := by
  rw [rhoIndicator_def, ite_eq_right h]

/-- Prime-power character-sum term $S_K$ indexed by a subset $K \subseteq \{1, \dots, k\}$,
returning $0$ if $p$ is not prime. -/
noncomputable def squareSK (p ℓ : ℕ) {k : ℕ} (b : ℤ) (a : Fin k → ℤ)
    (K : Finset (Fin k)) : ℂ :=
  if hp : p.Prime then
    have : Fact p.Prime := ⟨hp⟩
    ∑ m ∈ Finset.Icc (1 : ℤ) (p ^ ℓ),
      expChar (-(b * m : ℝ) / (p ^ ℓ)) *
        ∏ i ∈ K, ∑ j ∈ (Finset.range ℓ).filter Even,
          ((ZMod.intRamanujanSum (p ^ (ℓ - j)) (a i * m) : ℂ) +
            GaussSum.oddGaussSign (p : ℤ) *
              (legendreSym p (a i * m / (p ^ (ℓ - j - 1) : ℤ)) : ℂ) *
              rhoIndicator p ℓ j (a i * m) *
              ((p : ℂ) ^ (ℓ - j - 1 : ℕ) * (Real.sqrt p : ℂ)))
  else 0

/-- Definitional unfolding of `squareSK`. -/
theorem squareSK_def (p ℓ : ℕ) {k : ℕ} (b : ℤ) (a : Fin k → ℤ) (K : Finset (Fin k)) :
    squareSK p ℓ b a K =
      if hp : p.Prime then
        have : Fact p.Prime := ⟨hp⟩
        ∑ m ∈ Finset.Icc (1 : ℤ) (p ^ ℓ),
          expChar (-(b * m : ℝ) / (p ^ ℓ)) *
            ∏ i ∈ K, ∑ j ∈ (Finset.range ℓ).filter Even,
              ((ZMod.intRamanujanSum (p ^ (ℓ - j)) (a i * m) : ℂ) +
                GaussSum.oddGaussSign (p : ℤ) *
                  (legendreSym p (a i * m / (p ^ (ℓ - j - 1) : ℤ)) : ℂ) *
                  rhoIndicator p ℓ j (a i * m) *
                  ((p : ℂ) ^ (ℓ - j - 1 : ℕ) * (Real.sqrt p : ℂ)))
      else 0 := by
  rw [squareSK]

/-- Unfolding of `squareSK` when $p$ is prime (`[Fact p.Prime]`). -/
theorem squareSK_def_of_prime (p ℓ : ℕ) [Fact p.Prime] {k : ℕ} (b : ℤ) (a : Fin k → ℤ)
    (K : Finset (Fin k)) :
    squareSK p ℓ b a K =
      ∑ m ∈ Finset.Icc (1 : ℤ) (p ^ ℓ),
        expChar (-(b * m : ℝ) / (p ^ ℓ)) *
          ∏ i ∈ K, ∑ j ∈ (Finset.range ℓ).filter Even,
            ((ZMod.intRamanujanSum (p ^ (ℓ - j)) (a i * m) : ℂ) +
              GaussSum.oddGaussSign (p : ℤ) *
                (legendreSym p (a i * m / (p ^ (ℓ - j - 1) : ℤ)) : ℂ) *
                rhoIndicator p ℓ j (a i * m) *
                ((p : ℂ) ^ (ℓ - j - 1 : ℕ) * (Real.sqrt p : ℂ))) := by
  rw [squareSK_def, dite_eq_left Fact.out]

private lemma sum_Icc_int_isCoprime_expChar_eq_intRamanujanSum (N : ℕ) (b : ℤ) :
    ∑ x ∈ (Finset.Icc (1 : ℤ) N).filter (fun x : ℤ ↦ IsCoprime x N),
        expChar ((x * b : ℝ) / N) =
      (ZMod.intRamanujanSum N b : ℂ) := by
  rw [← sum_Icc_isCoprime_expChar_eq_intRamanujanSum]
  refine Finset.sum_nbij' Int.toNat (fun j : ℕ ↦ (j : ℤ)) ?_ ?_ ?_ ?_ ?_
  · intro x hx
    rw [Finset.mem_filter, Finset.mem_Icc] at hx ⊢
    refine ⟨⟨by omega, by omega⟩, ?_⟩
    have hc := Int.isCoprime_iff_nat_coprime.mp hx.2
    rw [Int.natAbs_natCast] at hc
    rwa [← Int.natAbs_of_nonneg (by omega : 0 ≤ x), ← Int.ofNat_eq_natCast]
  · intro j hj
    rw [Finset.mem_filter, Finset.mem_Icc] at hj ⊢
    refine ⟨⟨by exact_mod_cast hj.1.1, by exact_mod_cast hj.1.2⟩, ?_⟩
    rw [Int.isCoprime_iff_nat_coprime, Int.natAbs_natCast, Int.natAbs_natCast]
    exact hj.2
  · intro x hx
    rw [Finset.mem_filter, Finset.mem_Icc] at hx
    exact Int.toNat_of_nonneg (by omega)
  · intro j _; exact Int.toNat_natCast j
  · intro x hx
    rw [Finset.mem_filter, Finset.mem_Icc] at hx
    rw [← Int.cast_natCast x.toNat, Int.toNat_of_nonneg (by omega)]

private lemma sum_Icc_isCoprime_legendreSym_expChar {p r : ℕ} [Fact p.Prime] (hp_odd : Odd p)
    (hr : 1 ≤ r) (b : ℤ) :
    ∑ x ∈ (Finset.Icc (1 : ℤ) (p ^ r)).filter (fun x : ℤ ↦ IsCoprime x (p ^ r)),
        (legendreSym p x : ℂ) * expChar ((x * b : ℝ) / p ^ r) =
      if Int.gcd b (p ^ r) = p ^ (r - 1) then
        GaussSum.oddGaussSign (p : ℤ) * (legendreSym p (b / (p ^ (r - 1) : ℤ)) : ℂ) *
          ((p : ℂ) ^ (r - 1 : ℕ) * (Real.sqrt p : ℂ))
      else 0 := by
  have hp : p.Prime := Fact.out
  have hsub :
      ∑ x ∈ (Finset.Icc (1 : ℤ) (p ^ r)).filter (fun x : ℤ ↦ IsCoprime x (p ^ r)),
          (legendreSym p x : ℂ) * expChar ((x * b : ℝ) / p ^ r) =
        ∑ x ∈ Finset.Icc (1 : ℤ) (p ^ r),
          legendreInducedChar p r x * expChar ((b * x : ℝ) / p ^ r) := by
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.Icc (1 : ℤ) (p ^ r))
      (fun x : ℤ ↦ IsCoprime x (p ^ r))]
    have hzero :
        ∑ x ∈ (Finset.Icc (1 : ℤ) (p ^ r)).filter (fun x : ℤ ↦ ¬ IsCoprime x (p ^ r)),
            legendreInducedChar p r x * expChar ((b * x : ℝ) / p ^ r) = 0 := by
      refine Finset.sum_eq_zero fun x hx ↦ ?_
      rw [Finset.mem_filter] at hx
      rw [legendreInducedChar_intCast p hr x]
      have hp_dvd : (p : ℤ) ∣ x := by
        rw [Int.isCoprime_iff_nat_coprime, show ((p : ℤ) ^ r).natAbs = p ^ r by norm_cast,
          Nat.coprime_pow_right_iff (by omega : 0 < r), Nat.coprime_comm] at hx
        exact Int.natCast_dvd.mpr (hp.coprime_iff_not_dvd.not_left.mp hx.2)
      have ha0 : (x : ZMod p) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd x p).mpr hp_dvd
      rw [(legendreSym.eq_zero_iff p x).mpr ha0, Int.cast_zero, zero_mul]
    rw [hzero, add_zero]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [legendreInducedChar_intCast p hr x, mul_comm (x : ℝ) b]
  rw [hsub]
  exact sum_Icc_legendreInducedChar_expChar hp_odd hr b

private noncomputable def squareSKTerm (p ℓ j : ℕ) [Fact p.Prime] (x : ℤ) : ℂ :=
  (ZMod.intRamanujanSum (p ^ (ℓ - j)) x : ℂ) +
    GaussSum.oddGaussSign (p : ℤ) *
      (legendreSym p (x / (p ^ (ℓ - j - 1) : ℤ)) : ℂ) *
      rhoIndicator p ℓ j x *
      ((p : ℂ) ^ (ℓ - j - 1 : ℕ) * (Real.sqrt p : ℂ))

private lemma sum_squareChar_expChar_prime_pow_eq {p ℓ : ℕ} [Fact p.Prime] (hp_odd : Odd p)
    (hℓ : 1 ≤ ℓ) (M : ℤ) :
    ∑ x ∈ Finset.Icc (1 : ℤ) (p ^ ℓ),
        squareChar (p ^ ℓ) (x : ZMod (p ^ ℓ)) * expChar ((x * M : ℝ) / p ^ ℓ) =
      1 + (1 / 2 : ℂ) * ∑ j ∈ (Finset.range ℓ).filter Even, squareSKTerm p ℓ j M := by
  rw [sum_squareChar_expChar_prime_pow hp_odd hℓ M]
  congr 2
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [Finset.mem_filter, Finset.mem_range] at hj
  have hlj : 1 ≤ ℓ - j := by omega
  have hsplit :
      ∑ x ∈ (Finset.Icc (1 : ℤ) (p ^ (ℓ - j))).filter
          (fun x : ℤ ↦ IsCoprime x (p ^ (ℓ - j))),
          (1 + (legendreSym p x : ℂ)) * expChar ((x * M : ℝ) / p ^ (ℓ - j)) =
        ∑ x ∈ (Finset.Icc (1 : ℤ) (p ^ (ℓ - j))).filter
            (fun x : ℤ ↦ IsCoprime x (p ^ (ℓ - j))),
            expChar ((x * M : ℝ) / p ^ (ℓ - j)) +
          ∑ x ∈ (Finset.Icc (1 : ℤ) (p ^ (ℓ - j))).filter
              (fun x : ℤ ↦ IsCoprime x (p ^ (ℓ - j))),
            (legendreSym p x : ℂ) * expChar ((x * M : ℝ) / p ^ (ℓ - j)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ ↦ by ring
  rw [hsplit]
  have h1 :
      ∑ x ∈ (Finset.Icc (1 : ℤ) (p ^ (ℓ - j))).filter
          (fun x : ℤ ↦ IsCoprime x (p ^ (ℓ - j))),
          expChar ((x * M : ℝ) / p ^ (ℓ - j)) =
        (ZMod.intRamanujanSum (p ^ (ℓ - j)) M : ℂ) := by
    simpa [Nat.cast_pow] using
      sum_Icc_int_isCoprime_expChar_eq_intRamanujanSum (p ^ (ℓ - j)) M
  have h2 := sum_Icc_isCoprime_legendreSym_expChar hp_odd hlj M
  rw [h1, h2]
  dsimp only [squareSKTerm]
  congr 1
  by_cases hgcd : Int.gcd M (p ^ (ℓ - j)) = p ^ (ℓ - j - 1)
  · rw [ite_eq_left hgcd, rhoIndicator_of_eq hgcd, mul_one]
  · rw [ite_eq_right hgcd, rhoIndicator_of_ne hgcd, mul_zero, zero_mul]

/-- **Prime-power case of square-solution counting**: for an odd prime $p$, $\ell \ge 1$,
$b \in \mathbb{Z}$, and $a : \mathrm{Fin}\,k \to \mathbb{Z}$,
$$S_{p^\ell}(b; a_1, \dots, a_k) = \frac{1}{p^\ell}\left(
\sum_{m=1}^{p^\ell} e\left(\frac{-bm}{p^\ell}\right) +
\sum_{\emptyset \ne K \subseteq \{1,\dots,k\}} \frac{1}{2^{|K|}} S_K\right).$$ -/
theorem squareSolutionCount_prime_pow {p ℓ k : ℕ} (hp : p.Prime) (hp_odd : Odd p) (hℓ : 1 ≤ ℓ)
    (b : ℤ) (a : Fin k → ℤ) :
    (squareSolutionCount (p ^ ℓ) b a : ℂ) =
      (1 / (p ^ ℓ : ℂ)) *
        (∑ m ∈ Finset.Icc (1 : ℤ) (p ^ ℓ), expChar (-(b * m : ℝ) / (p ^ ℓ)) +
          ∑ K ∈ (Finset.univ : Finset (Finset (Fin k))).filter Finset.Nonempty,
            (1 / (2 : ℂ) ^ K.card) * squareSK p ℓ b a K) := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  set N : ℕ := p ^ ℓ
  have hN_pos : 0 < N := pow_pos hp.pos ℓ
  have : NeZero N := ⟨hN_pos.ne'⟩
  have hNC_ne : (N : ℂ) ≠ 0 := by exact_mod_cast hN_pos.ne'
  have hdft :
      (N : ℂ) * (squareSolutionCount N b a : ℂ) =
        ∑ m ∈ Finset.Icc (1 : ℤ) N,
          expChar (-(b * m : ℝ) / N) *
            ∏ i : Fin k,
              ∑ x ∈ Finset.Icc (1 : ℤ) N,
                squareChar N (x : ZMod N) * expChar ((x * (a i * m) : ℝ) / N) := by
    rw [squareSolutionCount_eq_card, Finset.card_filter, Nat.cast_sum, Finset.mul_sum]
    have hleft :
        ∑ x : Fin k → ZMod N,
            (N : ℂ) * ((if (∀ i, IsSquare (x i)) ∧ IsLinearCongruenceSol a b x
              then (1 : ℕ) else 0 : ℕ) : ℂ) =
          ∑ x : Fin k → ZMod N,
            (∏ i : Fin k, squareChar N (x i)) *
              ∑ m ∈ Finset.Icc (1 : ℤ) N,
                expChar ((((∑ i, a i * (x i).val) - b : ℤ) : ℝ) * (m : ℝ) / N) := by
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      have hsum_e :
          ∑ m ∈ Finset.Icc (1 : ℤ) N,
              expChar ((((∑ i, a i * (x i).val) - b : ℤ) : ℝ) * (m : ℝ) / N) =
            if (N : ℤ) ∣ (∑ i, a i * (x i).val) - b then (N : ℂ) else 0 := by
        simpa [mul_div_assoc] using
          sum_Icc_expChar_div_eq_ite hN_pos ((∑ i, a i * (x i).val) - b)
      rw [hsum_e]
      have hdvd : (N : ℤ) ∣ (∑ i, a i * (x i).val) - b ↔ IsLinearCongruenceSol a b x := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, sub_eq_zero, Int.cast_sum]
        simp only [Int.cast_mul, Int.cast_natCast, ZMod.natCast_zmod_val,
          isLinearCongruenceSol_def]
      by_cases hsq : ∀ i, IsSquare (x i)
      · have hprod1 : (∏ i : Fin k, squareChar N (x i)) = 1 :=
          Finset.prod_eq_one fun i _ ↦ squareChar_of_isSquare (hsq i)
        rw [hprod1, one_mul]
        by_cases hlin : IsLinearCongruenceSol a b x
        · have h1 : (∀ i, IsSquare (x i)) ∧ IsLinearCongruenceSol a b x := ⟨hsq, hlin⟩
          rw [ite_eq_left h1, ite_eq_left (hdvd.mpr hlin), Nat.cast_one, mul_one]
        · have h0 : ¬ ((∀ i, IsSquare (x i)) ∧ IsLinearCongruenceSol a b x) := fun h ↦ hlin h.2
          rw [ite_eq_right h0, ite_eq_right (mt hdvd.mp hlin), Nat.cast_zero, mul_zero]
      · obtain ⟨i₀, hi₀⟩ := not_forall.mp hsq
        have hprod0 : (∏ i : Fin k, squareChar N (x i)) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ i₀) (squareChar_of_not_isSquare hi₀)
        have h0 : ¬ ((∀ i, IsSquare (x i)) ∧ IsLinearCongruenceSol a b x) := fun h ↦ hi₀ (h.1 i₀)
        rw [hprod0, zero_mul, ite_eq_right h0, Nat.cast_zero, mul_zero]
    rw [hleft]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    have hexp_split :
        ∀ x : Fin k → ZMod N,
          (∏ i : Fin k, squareChar N (x i)) *
            expChar ((((∑ i, a i * (x i).val) - b : ℤ) : ℝ) * (m : ℝ) / N) =
          expChar (-(b * m : ℝ) / N) *
            ∏ i : Fin k,
              squareChar N (x i) * expChar (((x i).val * (a i * m) : ℝ) / N) := by
      intro x
      have harg :
          (((∑ i, a i * (x i).val) - b : ℤ) : ℝ) * (m : ℝ) / N =
            -(b * m : ℝ) / N +
              ∑ i : Fin k, (((x i).val : ℝ) * ((a i : ℝ) * (m : ℝ))) / N := by
        push_cast
        rw [sub_mul, sub_div, Finset.sum_mul, Finset.sum_div, sub_eq_neg_add, neg_div]
        congr 1
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        ring
      have hexp_sum : ∀ (s : Finset (Fin k)) (g : Fin k → ℝ),
          expChar (∑ i ∈ s, g i) = ∏ i ∈ s, expChar (g i) := by
        intro s g
        induction s using Finset.induction_on with
        | empty => simp
        | insert j s hj ih => rw [Finset.sum_insert hj, expChar_add, Finset.prod_insert hj, ih]
      rw [harg, expChar_add, hexp_sum, mul_left_comm, ← Finset.prod_mul_distrib]
    simp_rw [hexp_split, ← Finset.mul_sum]
    congr 1
    rw [← Fintype.prod_sum
      (fun i (z : ZMod N) ↦ squareChar N z * expChar ((z.val * (a i * m) : ℝ) / N))]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    have hl :
        ∑ z : ZMod N, squareChar N z * expChar ((z.val * (a i * m) : ℝ) / N) =
          ∑ z : ZMod N, squareChar N z * ZMod.stdAddChar (z * ((a i * m : ℤ) : ZMod N)) := by
      refine Finset.sum_congr rfl fun z _ ↦ ?_
      have hcast : ((z.val : ℝ) * ((a i : ℝ) * (m : ℝ))) / N =
          ((((z.val : ℤ) * (a i * m) : ℤ) : ℝ) / N) := by push_cast; rfl
      rw [hcast, expChar_div_natCast_eq_stdAddChar]
      congr 2
      push_cast
      rw [ZMod.natCast_zmod_val]
    have hr :
        ∑ x ∈ Finset.Icc (1 : ℤ) N,
            squareChar N (x : ZMod N) * expChar ((x * (a i * m) : ℝ) / N) =
          ∑ z : ZMod N, squareChar N z * ZMod.stdAddChar (z * ((a i * m : ℤ) : ZMod N)) := by
      have hcongr :
          ∑ x ∈ Finset.Icc (1 : ℤ) N,
              squareChar N (x : ZMod N) * expChar ((x * (a i * m) : ℝ) / N) =
            ∑ x ∈ Finset.Icc (1 : ℤ) N,
              squareChar N (x : ZMod N) *
                ZMod.stdAddChar ((x : ZMod N) * ((a i * m : ℤ) : ZMod N)) := by
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        have hcast : (x * (a i * m) : ℝ) / N = (((x * (a i * m) : ℤ) : ℝ) / N) := by
          push_cast; rfl
        rw [hcast, expChar_div_natCast_eq_stdAddChar]
        congr 2; push_cast; rfl
      rw [hcongr]
      exact sum_Icc_one_nat_eq_sum_zmod
        (fun z : ZMod N ↦ squareChar N z * ZMod.stdAddChar (z * ((a i * m : ℤ) : ZMod N)))
    exact hl.trans hr.symm
  let J : Fin k → ℤ → ℂ := fun i m ↦
    ∑ j ∈ (Finset.range ℓ).filter Even, squareSKTerm p ℓ j (a i * m)
  have hexp_prod :
      ∀ m : ℤ,
        (∏ i : Fin k, (1 + (1 / 2 : ℂ) * J i m)) =
          1 + ∑ K ∈ (Finset.univ : Finset (Finset (Fin k))).filter Finset.Nonempty,
            (1 / (2 : ℂ) ^ K.card) * ∏ i ∈ K, J i m := by
    intro m
    rw [Finset.prod_one_add]
    have hsplit_pow :
        (Finset.univ : Finset (Fin k)).powerset =
          insert ∅ ((Finset.univ : Finset (Finset (Fin k))).filter Finset.Nonempty) := by
      ext K
      simp only [Finset.mem_powerset, Finset.subset_univ, Finset.mem_insert, Finset.mem_filter,
        Finset.mem_univ, true_and, Finset.nonempty_iff_ne_empty]
      tauto
    have hnotmem : (∅ : Finset (Fin k)) ∉
        (Finset.univ : Finset (Finset (Fin k))).filter Finset.Nonempty := by
      simp
    rw [hsplit_pow, Finset.sum_insert hnotmem, Finset.prod_empty]
    congr 1
    refine Finset.sum_congr rfl fun K _ ↦ ?_
    rw [Finset.prod_mul_distrib, Finset.prod_const, one_div, inv_pow]
    ring
  have hdft2 :
      (N : ℂ) * (squareSolutionCount N b a : ℂ) =
        ∑ m ∈ Finset.Icc (1 : ℤ) N, expChar (-(b * m : ℝ) / N) +
          ∑ K ∈ (Finset.univ : Finset (Finset (Fin k))).filter Finset.Nonempty,
            (1 / (2 : ℂ) ^ K.card) * squareSK p ℓ b a K := by
    rw [hdft]
    have hcongr :
        ∑ m ∈ Finset.Icc (1 : ℤ) N,
            expChar (-(b * m : ℝ) / N) *
              ∏ i : Fin k,
                ∑ x ∈ Finset.Icc (1 : ℤ) N,
                  squareChar N (x : ZMod N) * expChar ((x * (a i * m) : ℝ) / N) =
          ∑ m ∈ Finset.Icc (1 : ℤ) N,
            (expChar (-(b * m : ℝ) / N) +
              ∑ K ∈ (Finset.univ : Finset (Finset (Fin k))).filter Finset.Nonempty,
                (1 / (2 : ℂ) ^ K.card) * (expChar (-(b * m : ℝ) / N) * ∏ i ∈ K, J i m)) := by
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      have hprod_eq :
          ∏ i : Fin k,
              ∑ x ∈ Finset.Icc (1 : ℤ) N,
                squareChar N (x : ZMod N) * expChar ((x * (a i * m) : ℝ) / N) =
            ∏ i : Fin k, (1 + (1 / 2 : ℂ) * J i m) := by
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        simpa [N, Int.cast_mul, Nat.cast_pow] using
          sum_squareChar_expChar_prime_pow_eq hp_odd hℓ (a i * m)
      rw [hprod_eq, hexp_prod m, mul_add, mul_one, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun K _ ↦ by ring
    rw [hcongr, Finset.sum_add_distrib, Finset.sum_comm]
    congr 1
    refine Finset.sum_congr rfl fun K _ ↦ ?_
    rw [← Finset.mul_sum, squareSK_def_of_prime p ℓ b a K]
    simp [J, N, Nat.cast_pow, squareSKTerm]
  have hNC_ne' : ((p : ℂ) ^ ℓ) ≠ 0 := by simpa [N, Nat.cast_pow] using hNC_ne
  have hdvd_fin :
      (p : ℂ) ^ ℓ * (squareSolutionCount (p ^ ℓ) b a : ℂ) =
        ∑ m ∈ Finset.Icc (1 : ℤ) (p ^ ℓ), expChar (-(b * m : ℝ) / (p ^ ℓ)) +
          ∑ K ∈ (Finset.univ : Finset (Finset (Fin k))).filter Finset.Nonempty,
            (1 / (2 : ℂ) ^ K.card) * squareSK p ℓ b a K := by
    simpa [N, Nat.cast_pow] using hdft2
  rw [← hdvd_fin, ← mul_assoc, one_div_mul_cancel hNC_ne', one_mul]

private lemma squareSolutionCount_prod_prime_pow (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime)
    (e : ℕ → ℕ) (b : ℤ) {k : ℕ} (a : Fin k → ℤ) :
    squareSolutionCount (∏ p ∈ s, p ^ e p) b a =
      ∏ p ∈ s, squareSolutionCount (p ^ e p) b a := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty, Finset.prod_empty, squareSolutionCount_one_left]
  | insert p s hps ih =>
    have hp : p.Prime := hs p (Finset.mem_insert_self p s)
    have hs' : ∀ q ∈ s, q.Prime := fun q hq ↦ hs q (Finset.mem_insert_of_mem hq)
    have hcop : (p ^ e p).Coprime (∏ q ∈ s, q ^ e q) := by
      refine Nat.Coprime.prod_right fun q hq ↦ ?_
      have hne : p ≠ q := fun h ↦ hps (h ▸ hq)
      exact ((Nat.coprime_primes hp (hs' q hq)).mpr hne).pow (e p) (e q)
    rw [Finset.prod_insert hps, squareSolutionCount_mul_of_coprime hcop, ih hs',
      Finset.prod_insert hps]

/-- **Natural-number prime factorization multiplicativity for $S_n(b; a_1, \dots, a_k)$**: for
any $n > 0$, $S_n(b; a_1, \dots, a_k) = \prod_{p \mid n} S_{p^{v_p(n)}}(b; a_1, \dots, a_k)$. -/
theorem squareSolutionCount_eq_prod_primeFactors_nat {n k : ℕ} (hn : 0 < n) (b : ℤ)
    (a : Fin k → ℤ) :
    squareSolutionCount n b a =
      ∏ p ∈ n.primeFactors, squareSolutionCount (p ^ n.factorization p) b a := by
  have hprod := squareSolutionCount_prod_prime_pow n.primeFactors
    (fun p hp ↦ Nat.prime_of_mem_primeFactors hp) n.factorization b a
  rwa [← Nat.prod_primeFactors_pow_factorization hn.ne'] at hprod

/-- **Explicit formula for square solutions**: for any odd positive integer $n$,
$b \in \mathbb{Z}$, and $a : \mathrm{Fin}\,k \to \mathbb{Z}$,
$$S_n(b; a_1, \dots, a_k) = \frac{1}{n} \prod_{p^\ell \parallel n} \left(
\sum_{m=1}^{p^\ell} e\left(\frac{-bm}{p^\ell}\right) +
\sum_{\emptyset \ne K \subseteq \{1,\dots,k\}} \frac{1}{2^{|K|}} S_K\right).$$ -/
theorem squareSolutionCount_eq_prod_primeFactors {n k : ℕ} (hn : 0 < n) (hodd : Odd n) (b : ℤ)
    (a : Fin k → ℤ) :
    (squareSolutionCount n b a : ℂ) =
      (1 / (n : ℂ)) * ∏ p ∈ n.primeFactors,
        (∑ m ∈ Finset.Icc (1 : ℤ) (p ^ n.factorization p),
            expChar (-(b * m : ℝ) / (p ^ n.factorization p)) +
          ∑ K ∈ (Finset.univ : Finset (Finset (Fin k))).filter Finset.Nonempty,
            (1 / (2 : ℂ) ^ K.card) * squareSK p (n.factorization p) b a K) := by
  have hnat := squareSolutionCount_eq_prod_primeFactors_nat hn b a
  have hcast : (squareSolutionCount n b a : ℂ) =
      ∏ p ∈ n.primeFactors, (squareSolutionCount (p ^ n.factorization p) b a : ℂ) := by
    rw [hnat, Nat.cast_prod]
  rw [hcast]
  have hterm :
      ∏ p ∈ n.primeFactors, (squareSolutionCount (p ^ n.factorization p) b a : ℂ) =
        ∏ p ∈ n.primeFactors,
          ((1 / (p ^ n.factorization p : ℂ)) *
            (∑ m ∈ Finset.Icc (1 : ℤ) (p ^ n.factorization p),
                expChar (-(b * m : ℝ) / (p ^ n.factorization p)) +
              ∑ K ∈ (Finset.univ : Finset (Finset (Fin k))).filter Finset.Nonempty,
                (1 / (2 : ℂ) ^ K.card) * squareSK p (n.factorization p) b a K)) := by
    refine Finset.prod_congr rfl fun p hp ↦ ?_
    have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hp_dvd : p ∣ n := Nat.dvd_of_mem_primeFactors hp
    have hp_odd : Odd p := hodd.of_dvd_nat hp_dvd
    have hpow_pos : 1 ≤ n.factorization p := hp_prime.factorization_pos_of_dvd hn.ne' hp_dvd
    exact squareSolutionCount_prime_pow hp_prime hp_odd hpow_pos b a
  rw [hterm, Finset.prod_mul_distrib]
  congr 1
  have hprod_inv :
      (∏ p ∈ n.primeFactors, (1 / (p ^ n.factorization p : ℂ))) = 1 / (n : ℂ) := by
    rw [show (∏ p ∈ n.primeFactors, (1 / (p ^ n.factorization p : ℂ))) =
        ((∏ p ∈ n.primeFactors, p ^ n.factorization p : ℕ) : ℂ)⁻¹ by
          simp [one_div, Finset.prod_inv_distrib, Nat.cast_prod, Nat.cast_pow],
      ← Nat.prod_primeFactors_pow_factorization hn.ne', one_div]
  rw [hprod_inv]

/-! ### Section 1 & 4.7: Coprime Specialization and Counterexample -/

private lemma prod_add_mul_quad {ι : Type*} (K : Finset ι) (A B : ι → ℂ) :
    ∃ C₀ C₁ : ℂ, ∀ ε : ℤ, ε ^ 2 = 1 →
      ∏ i ∈ K, (A i + B i * (ε : ℂ)) = C₀ + C₁ * (ε : ℂ) := by
  classical
  induction K using Finset.induction_on with
  | empty => refine ⟨1, 0, fun _ _ ↦ by simp⟩
  | insert j s hj ih =>
    obtain ⟨c₀, c₁, hc⟩ := ih
    refine ⟨c₀ * A j + c₁ * B j, c₀ * B j + c₁ * A j, fun ε hε ↦ ?_⟩
    rw [Finset.prod_insert hj, hc ε hε]
    have hεC : (ε : ℂ) * (ε : ℂ) = 1 := by
      have : ((ε ^ 2 : ℤ) : ℂ) = 1 := by rw [hε]; norm_num
      push_cast at this; linear_combination this
    calc (A j + B j * (ε : ℂ)) * (c₀ + c₁ * (ε : ℂ))
        = (c₀ * A j + c₁ * B j * ((ε : ℂ) * (ε : ℂ))) + (c₀ * B j + c₁ * A j) * (ε : ℂ) := by ring
      _ = (c₀ * A j + c₁ * B j) + (c₀ * B j + c₁ * A j) * (ε : ℂ) := by rw [hεC, mul_one]

private lemma intRamanujanSum_prime_pow_of_not_dvd {p r : ℕ} (hp : p.Prime) (hr : 2 ≤ r) {b : ℤ}
    (hb : ¬ (p : ℤ) ∣ b) :
    (ZMod.intRamanujanSum (p ^ r) b : ℂ) = 0 := by
  rw [ZMod.intRamanujanSum_prime_pow_ite_dvd hp (by omega)]
  have h1 : ¬ (p ^ r : ℤ) ∣ b := fun h ↦
    hb (dvd_trans (by exact_mod_cast dvd_pow_self p (by omega : r ≠ 0)) h)
  have h2 : ¬ (p ^ (r - 1) : ℤ) ∣ b := fun h ↦
    hb (dvd_trans (by exact_mod_cast dvd_pow_self p (by omega : r - 1 ≠ 0)) h)
  rw [ite_eq_right h1, ite_eq_right h2, Int.cast_zero]

private lemma intRamanujanSum_prime_pow_of_exact_dvd {p r s : ℕ} (hp : p.Prime) (hr : 1 ≤ r)
    (hs : s ≤ r) :
    (ZMod.intRamanujanSum (p ^ r) ((p ^ s : ℕ) : ℤ) : ℂ) =
      if s = r then ((p ^ r).totient : ℂ)
      else if s + 1 = r then -(p ^ s : ℂ)
      else 0 := by
  rw [ZMod.intRamanujanSum_prime_pow_ite_dvd hp hr]
  by_cases hsr : s = r
  · subst hsr
    have hd : (p ^ s : ℤ) ∣ ((p ^ s : ℕ) : ℤ) := by norm_cast
    rw [ite_eq_left hd, ite_eq_left rfl, Int.cast_natCast]
  · rw [ite_eq_right hsr]
    have hnd : ¬ (p ^ r : ℤ) ∣ ((p ^ s : ℕ) : ℤ) := fun h ↦ by
      have hnat : p ^ r ∣ p ^ s := Int.natCast_dvd_natCast.mp (by simpa using h)
      have hle := (Nat.pow_dvd_pow_iff_le_right hp.one_lt).mp hnat
      omega
    rw [ite_eq_right hnd]
    by_cases hsr1 : s + 1 = r
    · have hsub : r - 1 = s := by omega
      have hd1 : (p ^ (r - 1) : ℤ) ∣ ((p ^ s : ℕ) : ℤ) := by rw [hsub]; norm_cast
      rw [ite_eq_left hd1, ite_eq_left hsr1, hsub]
      simp
    · have hnd1 : ¬ (p ^ (r - 1) : ℤ) ∣ ((p ^ s : ℕ) : ℤ) := fun h ↦ by
        have hnat : p ^ (r - 1) ∣ p ^ s := Int.natCast_dvd_natCast.mp (by simpa using h)
        have hle := (Nat.pow_dvd_pow_iff_le_right hp.one_lt).mp hnat
        omega
      rw [ite_eq_right hnd1, ite_eq_right hsr1, Int.cast_zero]

private lemma filter_even_range_eq_insert_Ico (ℓ : ℕ) (hℓ : 1 ≤ ℓ) :
    (Finset.range ℓ).filter Even = insert 0 ((Finset.Ico 2 ℓ).filter Even) := by
  ext j
  simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]
  constructor
  · rintro ⟨hj_lt, hj_ev⟩
    rcases Nat.eq_zero_or_pos j with rfl | hj_pos
    · exact Or.inl rfl
    · right; rcases hj_ev with ⟨t, rfl⟩; exact ⟨⟨by omega, hj_lt⟩, ⟨t, rfl⟩⟩
  · rintro (rfl | ⟨⟨_, hj_lt⟩, hj_ev⟩)
    · exact ⟨hℓ, Even.zero⟩
    · exact ⟨hj_lt, hj_ev⟩

private lemma int_gcd_mul_prime_pow {u : ℤ} {p r s : ℕ} (hu : Nat.Coprime u.natAbs p) :
    Int.gcd (u * (p : ℤ) ^ r) ((p : ℤ) ^ s) = p ^ min r s := by
  simp only [Int.gcd_eq_natAbs, Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast]
  rw [(hu.pow_right s).gcd_mul_left_cancel (p ^ r)]
  rcases le_total r s with h | h
  · rw [min_eq_left h, Nat.gcd_eq_left (Nat.pow_dvd_pow p h)]
  · rw [min_eq_right h, Nat.gcd_eq_right (Nat.pow_dvd_pow p h)]

private lemma prime_pow_dvd_of_gcd_eq {p r n : ℕ} {m : ℤ} (h : Int.gcd m ((p : ℤ) ^ n) = p ^ r) :
    (p : ℤ) ^ r ∣ m := by
  have hd : ((Int.gcd m ((p : ℤ) ^ n) : ℕ) : ℤ) ∣ m := Int.gcd_dvd_left m _
  rw [h, Nat.cast_pow] at hd
  exact hd

private lemma coprime_of_not_dvd_prime {p r : ℕ} (hp : p.Prime) {t : ℤ} (ht : ¬ (p : ℤ) ∣ t) :
    Nat.Coprime t.natAbs (p ^ r) :=
  (hp.coprime_iff_not_dvd.mpr fun h ↦ ht (Int.natCast_dvd.mpr h)).symm.pow_right r

private lemma not_dvd_of_mem_Icc_p_sub_one {p : ℕ} (hp : p.Prime) {t : ℤ}
    (ht : t ∈ Finset.Icc (1 : ℤ) (p - 1)) : ¬ (p : ℤ) ∣ t := by
  rw [Finset.mem_Icc] at ht
  rintro ⟨u, rfl⟩
  have hp_zpos : (0 : ℤ) < p := Int.natCast_pos.mpr hp.pos
  have hu1 : 1 ≤ u := by
    by_contra hu0
    have : (p : ℤ) * u ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hp_zpos.le (by omega)
    omega
  nlinarith [show (2 : ℤ) ≤ p by exact_mod_cast hp.two_le]

private lemma not_dvd_of_isCoprime_prime_pow {p r : ℕ} (hp : p.Prime) (hr : 0 < r) {t : ℤ}
    (ht : IsCoprime t ((p : ℤ) ^ r)) : ¬ (p : ℤ) ∣ t := fun hpt ↦ by
  have hc := Int.isCoprime_iff_nat_coprime.mp ht
  rw [Int.natAbs_pow, Int.natAbs_natCast, Nat.coprime_pow_right_iff hr] at hc
  exact hp.not_dvd_one (hc.symm ▸ Nat.dvd_gcd (dvd_refl p) (Int.natCast_dvd.mp hpt))

/-- **Coprime specialization of $S_K$** (repaired inner product preserving
$\left(\frac{a_i}{p}\right)$): for an odd prime $p$, $\ell \ge 1$, $b$ coprime to $p^\ell$, and
coefficients $a_i$ ($i \in K$) coprime to $p^\ell$,
$$S_K = \left(\sum_{\substack{0 \le j < \ell \\ 2 \mid j}} \varphi(p^{\ell-j})\right)^{|K|} +
\sum_{m=1}^{p-1} e\left(\frac{-bm}{p}\right) \prod_{i \in K} \left(
-p^{\ell-1} + \sum_{\substack{2 \le j < \ell \\ 2 \mid j}} \varphi(p^{\ell-j}) +
\varepsilon_p \left(\frac{a_i}{p}\right) \left(\frac{m}{p}\right) p^{\ell - 1/2}\right).$$ -/
theorem squareSK_eq_coprime {p ℓ k : ℕ} [Fact p.Prime] (hp_odd : Odd p) (hℓ : 1 ≤ ℓ)
    (b : ℤ) (a : Fin k → ℤ) (K : Finset (Fin k))
    (ha : ∀ i ∈ K, Nat.Coprime (a i).natAbs (p ^ ℓ))
    (hb : Nat.Coprime b.natAbs (p ^ ℓ)) :
    squareSK p ℓ b a K =
      (∑ j ∈ (Finset.range ℓ).filter Even, ((p ^ (ℓ - j)).totient : ℂ)) ^ K.card +
        ∑ m ∈ Finset.Icc (1 : ℤ) (p - 1),
          expChar (-(b * m : ℝ) / p) *
            ∏ i ∈ K,
              (-(p ^ (ℓ - 1) : ℂ) +
                ∑ j ∈ (Finset.Ico 2 ℓ).filter Even, ((p ^ (ℓ - j)).totient : ℂ) +
                GaussSum.oddGaussSign (p : ℤ) * (legendreSym p (a i) : ℂ) *
                  (legendreSym p m : ℂ) * ((p : ℂ) ^ (ℓ - 1 : ℕ) * (Real.sqrt p : ℂ))) := by
  classical
  have hp : p.Prime := Fact.out
  have hp_zpos : (0 : ℤ) < p := Int.natCast_pos.mpr hp.pos
  have hp_not_dvd_b : ¬ (p : ℤ) ∣ b := fun hd ↦ hp.not_dvd_one
    (hb ▸ Nat.dvd_gcd (Int.natCast_dvd.mp hd) (dvd_pow_self p (by omega)))
  have ha_cop_p : ∀ i ∈ K, Nat.Coprime (a i).natAbs p := fun i hi ↦
    (ha i hi).coprime_dvd_right (dvd_pow_self p (by omega))
  rw [squareSK_def_of_prime p ℓ b a K]
  let F : ℤ → ℂ := fun m ↦
    expChar (-(b * m : ℝ) / (p ^ ℓ)) *
      ∏ i ∈ K, ∑ j ∈ (Finset.range ℓ).filter Even, squareSKTerm p ℓ j (a i * m)
  change ∑ m ∈ Finset.Icc (1 : ℤ) (p ^ ℓ), F m = _
  have hpart :
      ∑ m ∈ Finset.Icc (1 : ℤ) (p ^ ℓ), F m =
        F ((p : ℤ) ^ ℓ) +
          ∑ m ∈ (Finset.Icc (1 : ℤ) (p ^ ℓ)).filter
              (fun m : ℤ ↦ Int.gcd m (p ^ ℓ) = p ^ (ℓ - 1)), F m +
            ∑ r ∈ Finset.range (ℓ - 1),
              ∑ m ∈ (Finset.Icc (1 : ℤ) (p ^ ℓ)).filter
                  (fun m : ℤ ↦ Int.gcd m (p ^ ℓ) = p ^ r), F m := by
    have hsub : ∀ m ∈ Finset.Icc (1 : ℤ) (p ^ ℓ),
        ∃ r ∈ Finset.Iic ℓ, Int.gcd m (p ^ ℓ) = p ^ r := fun m _ ↦ by
      have hdvd : Int.gcd m (p ^ ℓ) ∣ p ^ ℓ := by
        simpa [Nat.cast_pow] using Int.natCast_dvd_natCast.mp (Int.gcd_dvd_right m ((p : ℤ) ^ ℓ))
      obtain ⟨r, hr_le, hr_eq⟩ := (Nat.dvd_prime_pow hp).mp hdvd
      exact ⟨r, Finset.mem_Iic.mpr hr_le, hr_eq⟩
    have hfiber :
        ∑ m ∈ Finset.Icc (1 : ℤ) (p ^ ℓ), F m =
          ∑ r ∈ Finset.Iic ℓ,
            ∑ m ∈ (Finset.Icc (1 : ℤ) (p ^ ℓ)).filter
                (fun m : ℤ ↦ Int.gcd m (p ^ ℓ) = p ^ r), F m := by
      rw [← Finset.sum_fiberwise_of_maps_to
        (g := fun m : ℤ ↦ Nat.factorization (Int.gcd m (p ^ ℓ)) p)
        (s := Finset.Icc (1 : ℤ) (p ^ ℓ)) (t := Finset.Iic ℓ) (fun m hm ↦ by
          obtain ⟨r, hr_mem, hr_eq⟩ := hsub m hm
          rw [hr_eq, hp.factorization_pow, Finsupp.single_eq_same]; exact hr_mem)]
      refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext m; simp only [Finset.mem_filter]
      constructor
      · rintro ⟨hm, hfac⟩
        obtain ⟨s, _, hs_eq⟩ := hsub m hm
        rw [hs_eq, hp.factorization_pow, Finsupp.single_eq_same] at hfac
        exact ⟨hm, hfac ▸ hs_eq⟩
      · rintro ⟨hm, hgcd⟩
        refine ⟨hm, ?_⟩
        rw [hgcd, hp.factorization_pow, Finsupp.single_eq_same]
    have hIic_split : Finset.Iic ℓ = insert ℓ (insert (ℓ - 1) (Finset.range (ℓ - 1))) := by
      ext r; simp only [Finset.mem_Iic, Finset.mem_insert, Finset.mem_range]; omega
    have htop :
        (Finset.Icc (1 : ℤ) (p ^ ℓ)).filter (fun m : ℤ ↦ Int.gcd m (p ^ ℓ) = p ^ ℓ) =
          {(p : ℤ) ^ ℓ} := by
      ext m; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_singleton]
      constructor
      · rintro ⟨⟨hm1, hml⟩, hgcd⟩
        obtain ⟨q, rfl⟩ := prime_pow_dvd_of_gcd_eq hgcd
        have hpl_pos : (0 : ℤ) < (p : ℤ) ^ ℓ := by positivity
        have hq1 : q = 1 := by nlinarith
        rw [hq1, mul_one]
      · rintro rfl
        refine ⟨⟨by exact_mod_cast Nat.one_le_pow ℓ p hp.pos, le_refl _⟩, ?_⟩
        rw [← one_mul ((p : ℤ) ^ ℓ)]
        simp
    rw [hfiber, hIic_split, Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp),
      htop, Finset.sum_singleton]
    ring
  have hpart1 : F ((p : ℤ) ^ ℓ) =
      (∑ j ∈ (Finset.range ℓ).filter Even, ((p ^ (ℓ - j)).totient : ℂ)) ^ K.card := by
    dsimp only [F]
    have hexp1 : expChar (-((b : ℝ) * (((p : ℤ) ^ ℓ : ℤ) : ℝ)) / (p ^ ℓ)) = 1 := by
      have hpl_ne : (p : ℝ) ^ ℓ ≠ 0 := pow_ne_zero ℓ (Nat.cast_ne_zero.mpr hp.ne_zero)
      rw [show -((b : ℝ) * (((p : ℤ) ^ ℓ : ℤ) : ℝ)) / (p : ℝ) ^ ℓ = ((-b : ℤ) : ℝ) by
        push_cast; field_simp, expChar_intCast]
    rw [hexp1, one_mul]
    have hprod :
        (∏ i ∈ K, ∑ j ∈ (Finset.range ℓ).filter Even, squareSKTerm p ℓ j (a i * (p : ℤ) ^ ℓ)) =
          ∏ _i ∈ K, ∑ j ∈ (Finset.range ℓ).filter Even, ((p ^ (ℓ - j)).totient : ℂ) := by
      refine Finset.prod_congr rfl fun i hi ↦ Finset.sum_congr rfl fun j hj ↦ ?_
      rw [Finset.mem_filter, Finset.mem_range] at hj
      have hplj_pos : 0 < p ^ (ℓ - j) := pow_pos hp.pos _
      have hgcd_j : Int.gcd (a i * (p : ℤ) ^ ℓ) ((p : ℤ) ^ (ℓ - j)) = p ^ (ℓ - j) := by
        simpa [min_eq_right (by omega : ℓ - j ≤ ℓ)] using
          int_gcd_mul_prime_pow (r := ℓ) (s := ℓ - j) (ha_cop_p i hi)
      have hram : (ZMod.intRamanujanSum (p ^ (ℓ - j)) (a i * (p : ℤ) ^ ℓ) : ℂ) =
          ((p ^ (ℓ - j)).totient : ℂ) := by
        rw [intRamanujanSum_eq_gcd hplj_pos, Nat.cast_pow p (ℓ - j), hgcd_j]
        simpa using intRamanujanSum_prime_pow_of_exact_dvd hp (by omega) (le_refl (ℓ - j))
      have hrho : rhoIndicator p ℓ j (a i * (p : ℤ) ^ ℓ) = 0 := by
        refine rhoIndicator_of_ne ?_
        rw [hgcd_j]
        intro heq
        have := Nat.pow_right_injective hp.two_le heq
        omega
      dsimp only [squareSKTerm]
      rw [hram, hrho, mul_zero, zero_mul, add_zero]
    rw [hprod, Finset.prod_const]
  have hpart2 :
      ∑ m ∈ (Finset.Icc (1 : ℤ) (p ^ ℓ)).filter
          (fun m : ℤ ↦ Int.gcd m (p ^ ℓ) = p ^ (ℓ - 1)), F m =
        ∑ m ∈ Finset.Icc (1 : ℤ) (p - 1),
          expChar (-(b * m : ℝ) / p) *
            ∏ i ∈ K,
              (-(p ^ (ℓ - 1) : ℂ) +
                ∑ j ∈ (Finset.Ico 2 ℓ).filter Even, ((p ^ (ℓ - j)).totient : ℂ) +
                GaussSum.oddGaussSign (p : ℤ) * (legendreSym p (a i) : ℂ) *
                  (legendreSym p m : ℂ) * ((p : ℂ) ^ (ℓ - 1 : ℕ) * (Real.sqrt p : ℂ))) := by
    have hp1_pos : (0 : ℤ) < (p : ℤ) ^ (ℓ - 1) := by positivity
    have hpow_split : (p : ℤ) ^ (ℓ - 1) * (p : ℤ) = (p : ℤ) ^ ℓ := by
      rw [← pow_succ, Nat.sub_add_cancel hℓ]
    symm
    refine Finset.sum_nbij' (fun t ↦ (p : ℤ) ^ (ℓ - 1) * t) (fun m ↦ m / (p : ℤ) ^ (ℓ - 1))
      ?_ ?_ ?_ ?_ ?_
    · intro t ht
      have ht_cop : Nat.Coprime t.natAbs p :=
        (hp.coprime_iff_not_dvd.mpr fun h ↦
          not_dvd_of_mem_Icc_p_sub_one hp ht (Int.natCast_dvd.mpr h)).symm
      rw [Finset.mem_Icc] at ht
      rw [Finset.mem_filter, Finset.mem_Icc]
      refine ⟨⟨by nlinarith, by nlinarith⟩, ?_⟩
      rw [mul_comm]
      simpa [min_eq_left (Nat.sub_le ℓ 1)] using
        int_gcd_mul_prime_pow (r := ℓ - 1) (s := ℓ) ht_cop
    · intro m hm
      rw [Finset.mem_filter, Finset.mem_Icc] at hm
      obtain ⟨t, rfl⟩ := prime_pow_dvd_of_gcd_eq hm.2
      rw [Finset.mem_Icc, Int.mul_ediv_cancel_left _ hp1_pos.ne']
      have ht_pos : 1 ≤ t := by nlinarith
      have ht_le_p : t ≤ p := by nlinarith
      have ht_ne_p : t ≠ p := by
        rintro rfl
        have hgcd_pl : Int.gcd ((p : ℤ) ^ (ℓ - 1) * (p : ℤ)) ((p : ℤ) ^ ℓ) = p ^ ℓ := by
          rw [hpow_split, ← one_mul ((p : ℤ) ^ ℓ)]
          simp
        rw [hgcd_pl] at hm
        have := Nat.pow_right_injective hp.two_le hm.2
        omega
      exact ⟨ht_pos, by omega⟩
    · intro t _; exact Int.mul_ediv_cancel_left t hp1_pos.ne'
    · intro m hm; exact Int.mul_ediv_cancel' (prime_pow_dvd_of_gcd_eq (Finset.mem_filter.mp hm).2)
    · intro t ht
      have ht_cop : Nat.Coprime t.natAbs p :=
        (hp.coprime_iff_not_dvd.mpr fun h ↦
          not_dvd_of_mem_Icc_p_sub_one hp ht (Int.natCast_dvd.mpr h)).symm
      rw [Finset.mem_Icc] at ht
      dsimp only [F]
      have hexp_eq : expChar (-(b * ((p : ℤ) ^ (ℓ - 1) * t) : ℝ) / (p ^ ℓ)) =
          expChar (-(b * t : ℝ) / p) := by
        have hp_ne : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
        have hp1_ne : (p : ℝ) ^ (ℓ - 1) ≠ 0 := pow_ne_zero _ hp_ne
        have hpow_r : (p : ℝ) ^ ℓ = (p : ℝ) ^ (ℓ - 1) * (p : ℝ) := by
          conv_lhs => rw [← Nat.sub_add_cancel hℓ, pow_succ]
        congr 1; push_cast; rw [hpow_r]; field_simp
      rw [show -(b * (((p : ℤ) ^ (ℓ - 1) * t : ℤ) : ℝ)) / (p ^ ℓ) =
        -(b * ((p : ℤ) ^ (ℓ - 1) * t) : ℝ) / (p ^ ℓ) by push_cast; rfl, hexp_eq]
      congr 1
      refine Finset.prod_congr rfl fun i hi ↦ ?_
      rw [filter_even_range_eq_insert_Ico ℓ hℓ, Finset.sum_insert (by simp)]
      have hait_cop : Nat.Coprime (a i * t).natAbs p := by
        rw [Int.natAbs_mul]; exact (ha_cop_p i hi).mul_left ht_cop
      have hj0 :
          squareSKTerm p ℓ 0 (a i * ((p : ℤ) ^ (ℓ - 1) * t)) =
            -(p ^ (ℓ - 1) : ℂ) +
              GaussSum.oddGaussSign (p : ℤ) * (legendreSym p (a i) : ℂ) *
                (legendreSym p t : ℂ) * ((p : ℂ) ^ (ℓ - 1 : ℕ) * (Real.sqrt p : ℂ)) := by
        have hgcd_0 : Int.gcd (a i * ((p : ℤ) ^ (ℓ - 1) * t)) ((p : ℤ) ^ (ℓ - 0)) =
            p ^ (ℓ - 1) := by
          rw [show a i * ((p : ℤ) ^ (ℓ - 1) * t) = (a i * t) * (p : ℤ) ^ (ℓ - 1) by ring]
          simpa [Nat.sub_zero, min_eq_left (Nat.sub_le ℓ 1)] using
            int_gcd_mul_prime_pow (r := ℓ - 1) (s := ℓ) hait_cop
        have hram_0 :
            (ZMod.intRamanujanSum (p ^ (ℓ - 0)) (a i * ((p : ℤ) ^ (ℓ - 1) * t)) : ℂ) =
              -(p ^ (ℓ - 1) : ℂ) := by
          rw [intRamanujanSum_eq_gcd (pow_pos hp.pos _), Nat.cast_pow p (ℓ - 0), hgcd_0,
            Nat.sub_zero]
          have hram_e := intRamanujanSum_prime_pow_of_exact_dvd hp hℓ (Nat.sub_le ℓ 1)
          rw [ite_eq_right (by omega : ℓ - 1 ≠ ℓ), ite_eq_left (by omega : ℓ - 1 + 1 = ℓ)]
            at hram_e
          exact hram_e
        have hrho_0 : rhoIndicator p ℓ 0 (a i * ((p : ℤ) ^ (ℓ - 1) * t)) = 1 :=
          rhoIndicator_of_eq (by simpa [Nat.sub_zero] using hgcd_0)
        have hdiv_arg : a i * ((p : ℤ) ^ (ℓ - 1) * t) / (p ^ (ℓ - 0 - 1) : ℤ) = a i * t := by
          rw [Nat.sub_zero, show a i * ((p : ℤ) ^ (ℓ - 1) * t) = (a i * t) * (p : ℤ) ^ (ℓ - 1) by
            ring, Int.mul_ediv_cancel _ hp1_pos.ne']
        dsimp only [squareSKTerm]
        rw [hram_0, hrho_0, hdiv_arg, legendreSym.mul, Int.cast_mul, Nat.sub_zero]
        ring
      have hj_rest :
          ∑ j ∈ (Finset.Ico 2 ℓ).filter Even,
              squareSKTerm p ℓ j (a i * ((p : ℤ) ^ (ℓ - 1) * t)) =
            ∑ j ∈ (Finset.Ico 2 ℓ).filter Even, ((p ^ (ℓ - j)).totient : ℂ) := by
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        rw [Finset.mem_filter, Finset.mem_Ico] at hj
        have hgcd_j : Int.gcd (a i * ((p : ℤ) ^ (ℓ - 1) * t)) ((p : ℤ) ^ (ℓ - j)) =
            p ^ (ℓ - j) := by
          rw [show a i * ((p : ℤ) ^ (ℓ - 1) * t) = (a i * t) * (p : ℤ) ^ (ℓ - 1) by ring]
          simpa [min_eq_right (by omega : ℓ - j ≤ ℓ - 1)] using
            int_gcd_mul_prime_pow (r := ℓ - 1) (s := ℓ - j) hait_cop
        have hram_j :
            (ZMod.intRamanujanSum (p ^ (ℓ - j)) (a i * ((p : ℤ) ^ (ℓ - 1) * t)) : ℂ) =
              ((p ^ (ℓ - j)).totient : ℂ) := by
          rw [intRamanujanSum_eq_gcd (pow_pos hp.pos _), Nat.cast_pow p (ℓ - j), hgcd_j]
          simpa using intRamanujanSum_prime_pow_of_exact_dvd hp (by omega) (le_refl (ℓ - j))
        have hrho_j : rhoIndicator p ℓ j (a i * ((p : ℤ) ^ (ℓ - 1) * t)) = 0 := by
          refine rhoIndicator_of_ne ?_
          rw [hgcd_j]
          intro heq
          have := Nat.pow_right_injective hp.two_le heq
          omega
        dsimp only [squareSKTerm]
        rw [hram_j, hrho_j, mul_zero, zero_mul, add_zero]
      rw [hj0, hj_rest]
      ring
  have hpart3 :
      ∑ r ∈ Finset.range (ℓ - 1),
          ∑ m ∈ (Finset.Icc (1 : ℤ) (p ^ ℓ)).filter
              (fun m : ℤ ↦ Int.gcd m (p ^ ℓ) = p ^ r), F m = 0 := by
    refine Finset.sum_eq_zero fun r hr ↦ ?_
    rw [Finset.mem_range] at hr
    have h2lr : 2 ≤ ℓ - r := by omega
    have hpr_pos : (0 : ℤ) < (p : ℤ) ^ r := by positivity
    have hpow_l : (p : ℤ) ^ r * (p : ℤ) ^ (ℓ - r) = (p : ℤ) ^ ℓ := by
      rw [← pow_add, Nat.add_sub_cancel' (by omega : r ≤ ℓ)]
    have hbij :
        ∑ m ∈ (Finset.Icc (1 : ℤ) (p ^ ℓ)).filter
            (fun m : ℤ ↦ Int.gcd m (p ^ ℓ) = p ^ r), F m =
          ∑ t ∈ (Finset.Icc (1 : ℤ) (p ^ (ℓ - r))).filter
              (fun t : ℤ ↦ IsCoprime t (p ^ (ℓ - r))),
            F ((p : ℤ) ^ r * t) := by
      symm
      refine Finset.sum_nbij' (fun t ↦ (p : ℤ) ^ r * t) (fun m ↦ m / (p : ℤ) ^ r)
        ?_ ?_ ?_ ?_ ?_
      · intro t ht
        rw [Finset.mem_filter, Finset.mem_Icc] at ht
        rw [Finset.mem_filter, Finset.mem_Icc]
        have hnot_p := not_dvd_of_isCoprime_prime_pow hp (by omega : 0 < ℓ - r) ht.2
        have ht_cop : Nat.Coprime t.natAbs p :=
          (hp.coprime_iff_not_dvd.mpr fun h ↦ hnot_p (Int.natCast_dvd.mpr h)).symm
        refine ⟨⟨by nlinarith, by nlinarith⟩, ?_⟩
        rw [mul_comm]
        simpa [min_eq_left (by omega : r ≤ ℓ)] using
          int_gcd_mul_prime_pow (r := r) (s := ℓ) ht_cop
      · intro m hm
        rw [Finset.mem_filter, Finset.mem_Icc] at hm
        obtain ⟨t, rfl⟩ := prime_pow_dvd_of_gcd_eq hm.2
        rw [Finset.mem_filter, Finset.mem_Icc, Int.mul_ediv_cancel_left _ hpr_pos.ne']
        have hnot_p : ¬ (p : ℤ) ∣ t := fun ⟨u, hu⟩ ↦ by
          have hdvd_next : ((p ^ (r + 1) : ℕ) : ℤ) ∣ (p : ℤ) ^ r * t := by
            refine ⟨u, ?_⟩; rw [hu, pow_succ]; push_cast; ring
          have hdvd_l : ((p ^ (r + 1) : ℕ) : ℤ) ∣ (p : ℤ) ^ ℓ := by
            simpa only [Nat.cast_pow] using
              Int.natCast_dvd_natCast.mpr (Nat.pow_dvd_pow p (by omega))
          have hgcd_next : p ^ (r + 1) ∣ Int.gcd ((p : ℤ) ^ r * t) (p ^ ℓ) :=
            Int.dvd_gcd hdvd_next hdvd_l
          rw [hm.2] at hgcd_next
          have := (Nat.pow_dvd_pow_iff_le_right hp.one_lt).mp hgcd_next
          omega
        rw [Int.isCoprime_iff_nat_coprime, Int.natAbs_pow, Int.natAbs_natCast]
        exact ⟨⟨by nlinarith, by nlinarith⟩, coprime_of_not_dvd_prime hp hnot_p⟩
      · intro t _; exact Int.mul_ediv_cancel_left t hpr_pos.ne'
      · intro m hm
        exact Int.mul_ediv_cancel' (prime_pow_dvd_of_gcd_eq (Finset.mem_filter.mp hm).2)
      · intro _ _; rfl
    rw [hbij]
    let A : Fin k → ℂ := fun i ↦
      ∑ j ∈ (Finset.range ℓ).filter Even,
        (ZMod.intRamanujanSum (p ^ (ℓ - j)) (a i * (p : ℤ) ^ r) : ℂ)
    let B : Fin k → ℂ := fun i ↦
      ∑ j ∈ (Finset.range ℓ).filter Even,
        GaussSum.oddGaussSign (p : ℤ) * (legendreSym p (a i) : ℂ) *
          rhoIndicator p ℓ j (a i * (p : ℤ) ^ r) *
          ((p : ℂ) ^ (ℓ - j - 1 : ℕ) * (Real.sqrt p : ℂ))
    have hfactor : ∀ t ∈ (Finset.Icc (1 : ℤ) (p ^ (ℓ - r))).filter
        (fun t : ℤ ↦ IsCoprime t (p ^ (ℓ - r))),
        (∏ i ∈ K, ∑ j ∈ (Finset.range ℓ).filter Even,
            squareSKTerm p ℓ j (a i * ((p : ℤ) ^ r * t))) =
          ∏ i ∈ K, (A i + B i * (legendreSym p t : ℂ)) := by
      intro t ht
      have ht_not_dvd := not_dvd_of_isCoprime_prime_pow hp (by omega : 0 < ℓ - r)
        (Finset.mem_filter.mp ht).2
      have ht_cop : Nat.Coprime t.natAbs p :=
        (hp.coprime_iff_not_dvd.mpr fun h ↦ ht_not_dvd (Int.natCast_dvd.mpr h)).symm
      refine Finset.prod_congr rfl fun i hi ↦ ?_
      dsimp only [A, B]
      rw [Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [Finset.mem_filter, Finset.mem_range] at hj
      have hplj_pos : 0 < p ^ (ℓ - j) := pow_pos hp.pos _
      have hait_cop : Nat.Coprime (a i * t).natAbs p := by
        rw [Int.natAbs_mul]; exact (ha_cop_p i hi).mul_left ht_cop
      have hgcd_t :
          Int.gcd (a i * ((p : ℤ) ^ r * t)) ((p : ℤ) ^ (ℓ - j)) =
            Int.gcd (a i * (p : ℤ) ^ r) ((p : ℤ) ^ (ℓ - j)) := by
        rw [show a i * ((p : ℤ) ^ r * t) = (a i * t) * (p : ℤ) ^ r by ring,
          int_gcd_mul_prime_pow hait_cop, int_gcd_mul_prime_pow (ha_cop_p i hi)]
      have hram_eq :
          (ZMod.intRamanujanSum (p ^ (ℓ - j)) (a i * ((p : ℤ) ^ r * t)) : ℂ) =
            (ZMod.intRamanujanSum (p ^ (ℓ - j)) (a i * (p : ℤ) ^ r) : ℂ) := by
        rw [intRamanujanSum_eq_gcd hplj_pos, intRamanujanSum_eq_gcd hplj_pos (a i * (p : ℤ) ^ r),
          Nat.cast_pow p (ℓ - j), hgcd_t]
      have hrho_eq :
          rhoIndicator p ℓ j (a i * ((p : ℤ) ^ r * t)) =
            rhoIndicator p ℓ j (a i * (p : ℤ) ^ r) := by
        rw [rhoIndicator_def, rhoIndicator_def, hgcd_t]
      dsimp only [squareSKTerm]
      rw [hram_eq, hrho_eq]
      congr 1
      by_cases hrho : Int.gcd (a i * (p : ℤ) ^ r) (p ^ (ℓ - j)) = p ^ (ℓ - j - 1)
      · rw [rhoIndicator_of_eq hrho]
        rw [int_gcd_mul_prime_pow (ha_cop_p i hi)] at hrho
        have hr_eq_lj1 : r = ℓ - j - 1 := by
          have hmin := Nat.pow_right_injective hp.two_le hrho
          omega
        have harg : a i * ((p : ℤ) ^ r * t) / (p ^ (ℓ - j - 1) : ℤ) = a i * t := by
          rw [← hr_eq_lj1, show a i * ((p : ℤ) ^ r * t) = (a i * t) * (p : ℤ) ^ r by ring,
            Int.mul_ediv_cancel _ hpr_pos.ne']
        rw [harg, legendreSym.mul, Int.cast_mul]; ring
      · rw [rhoIndicator_of_ne hrho]; ring
    obtain ⟨C₀, C₁, hC⟩ := prod_add_mul_quad K A B
    have hsum_split :
        ∑ t ∈ (Finset.Icc (1 : ℤ) (p ^ (ℓ - r))).filter
            (fun t : ℤ ↦ IsCoprime t (p ^ (ℓ - r))),
            F ((p : ℤ) ^ r * t) =
          C₀ * ∑ t ∈ (Finset.Icc (1 : ℤ) (p ^ (ℓ - r))).filter
              (fun t : ℤ ↦ IsCoprime t (p ^ (ℓ - r))),
              expChar ((t * (-b) : ℝ) / p ^ (ℓ - r)) +
            C₁ * ∑ t ∈ (Finset.Icc (1 : ℤ) (p ^ (ℓ - r))).filter
                (fun t : ℤ ↦ IsCoprime t (p ^ (ℓ - r))),
                (legendreSym p t : ℂ) * expChar ((t * (-b) : ℝ) / p ^ (ℓ - r)) := by
      have hterm_eq : ∀ t ∈ (Finset.Icc (1 : ℤ) (p ^ (ℓ - r))).filter
          (fun t : ℤ ↦ IsCoprime t (p ^ (ℓ - r))),
          F ((p : ℤ) ^ r * t) =
            C₀ * expChar ((t * (-b) : ℝ) / p ^ (ℓ - r)) +
              C₁ * ((legendreSym p t : ℂ) * expChar ((t * (-b) : ℝ) / p ^ (ℓ - r))) := by
        intro t ht
        dsimp only [F]
        rw [hfactor t ht]
        have ht_modp : (t : ZMod p) ≠ 0 := fun h0 ↦
          not_dvd_of_isCoprime_prime_pow hp (by omega : 0 < ℓ - r) (Finset.mem_filter.mp ht).2
            ((ZMod.intCast_zmod_eq_zero_iff_dvd t p).mp h0)
        rw [hC (legendreSym p t) (legendreSym.sq_one p ht_modp)]
        have hexp_t : expChar (-(b * ((p : ℤ) ^ r * t) : ℝ) / (p ^ ℓ)) =
            expChar ((t * (-b) : ℝ) / p ^ (ℓ - r)) := by
          have hp_ne : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
          have hpr_ne : (p : ℝ) ^ r ≠ 0 := pow_ne_zero r hp_ne
          have hplr_ne : (p : ℝ) ^ (ℓ - r) ≠ 0 := pow_ne_zero (ℓ - r) hp_ne
          have hpow_r : (p : ℝ) ^ ℓ = (p : ℝ) ^ r * (p : ℝ) ^ (ℓ - r) := by
            rw [← pow_add, Nat.add_sub_cancel' (by omega : r ≤ ℓ)]
          congr 1; push_cast; rw [hpow_r]; field_simp
        rw [show -(b * (((p : ℤ) ^ r * t : ℤ) : ℝ)) / (p ^ ℓ) =
          -(b * ((p : ℤ) ^ r * t) : ℝ) / (p ^ ℓ) by push_cast; rfl, hexp_t]
        ring
      rw [Finset.sum_congr rfl hterm_eq, Finset.sum_add_distrib, ← Finset.mul_sum,
        ← Finset.mul_sum]
    rw [hsum_split]
    have hsum1 :
        ∑ t ∈ (Finset.Icc (1 : ℤ) (p ^ (ℓ - r))).filter
            (fun t : ℤ ↦ IsCoprime t (p ^ (ℓ - r))),
            expChar ((t * (-b) : ℝ) / p ^ (ℓ - r)) = 0 := by
      have hram := sum_Icc_int_isCoprime_expChar_eq_intRamanujanSum (p ^ (ℓ - r)) (-b)
      simp only [Nat.cast_pow, Int.cast_neg] at hram
      rw [hram]
      exact intRamanujanSum_prime_pow_of_not_dvd hp h2lr (fun h ↦ hp_not_dvd_b (dvd_neg.mp h))
    have hsum2 :
        ∑ t ∈ (Finset.Icc (1 : ℤ) (p ^ (ℓ - r))).filter
            (fun t : ℤ ↦ IsCoprime t (p ^ (ℓ - r))),
            (legendreSym p t : ℂ) * expChar ((t * (-b) : ℝ) / p ^ (ℓ - r)) = 0 := by
      have hgs := sum_Icc_isCoprime_legendreSym_expChar hp_odd (by omega : 1 ≤ ℓ - r) (-b)
      have hne : Int.gcd (-b) ((p : ℤ) ^ (ℓ - r)) ≠ p ^ (ℓ - r - 1) := by
        have hcop_b : Int.gcd (-b) ((p : ℤ) ^ (ℓ - r)) = 1 := by
          rw [Int.gcd_comm, Int.gcd_neg, Int.gcd_eq_natAbs, Int.natAbs_pow, Int.natAbs_natCast]
          exact ((coprime_of_not_dvd_prime hp hp_not_dvd_b).symm).gcd_eq_one
        rw [hcop_b]
        intro heq
        have hge : 2 ≤ p ^ (ℓ - r - 1) :=
          le_trans hp.two_le (Nat.le_self_pow (by omega) p)
        omega
      rw [ite_eq_right hne] at hgs
      simpa only [Int.cast_neg] using hgs
    rw [hsum1, hsum2, mul_zero, mul_zero, add_zero]
  rw [hpart, hpart1, hpart2, hpart3, add_zero]

/-- **Quadratic-residue coprime specialization**: when $(a_i, p^\ell) = 1$,
$(b, p^\ell) = 1$, and $\left(\frac{a_i}{p}\right) = 1$ for every $i \in K$,
$$S_K = \left(\sum_{\substack{0 \le j < \ell \\ 2 \mid j}} \varphi(p^{\ell-j})\right)^{|K|} +
\sum_{m=1}^{p-1} e\left(\frac{-bm}{p}\right) \left(
-p^{\ell-1} + \sum_{\substack{2 \le j < \ell \\ 2 \mid j}} \varphi(p^{\ell-j}) +
\varepsilon_p \left(\frac{m}{p}\right) p^{\ell - 1/2}\right)^{|K|}.$$ -/
theorem squareSK_eq_of_legendreSym_eq_one {p ℓ k : ℕ} [Fact p.Prime] (hp_odd : Odd p)
    (hℓ : 1 ≤ ℓ) (b : ℤ) (a : Fin k → ℤ) (K : Finset (Fin k))
    (ha : ∀ i ∈ K, Nat.Coprime (a i).natAbs (p ^ ℓ))
    (hb : Nat.Coprime b.natAbs (p ^ ℓ))
    (hqr : ∀ i ∈ K, legendreSym p (a i) = 1) :
    squareSK p ℓ b a K =
      (∑ j ∈ (Finset.range ℓ).filter Even, ((p ^ (ℓ - j)).totient : ℂ)) ^ K.card +
        ∑ m ∈ Finset.Icc (1 : ℤ) (p - 1),
          expChar (-(b * m : ℝ) / p) *
            (-(p ^ (ℓ - 1) : ℂ) +
              ∑ j ∈ (Finset.Ico 2 ℓ).filter Even, ((p ^ (ℓ - j)).totient : ℂ) +
              GaussSum.oddGaussSign (p : ℤ) * (legendreSym p m : ℂ) *
                ((p : ℂ) ^ (ℓ - 1 : ℕ) * (Real.sqrt p : ℂ))) ^ K.card := by
  rw [squareSK_eq_coprime hp_odd hℓ b a K ha hb]
  congr 1
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  congr 1
  have hprod :
      ∏ i ∈ K,
          (-(p ^ (ℓ - 1) : ℂ) +
            ∑ j ∈ (Finset.Ico 2 ℓ).filter Even, ((p ^ (ℓ - j)).totient : ℂ) +
            GaussSum.oddGaussSign (p : ℤ) * (legendreSym p (a i) : ℂ) *
              (legendreSym p m : ℂ) * ((p : ℂ) ^ (ℓ - 1 : ℕ) * (Real.sqrt p : ℂ))) =
        ∏ _i ∈ K,
          (-(p ^ (ℓ - 1) : ℂ) +
            ∑ j ∈ (Finset.Ico 2 ℓ).filter Even, ((p ^ (ℓ - j)).totient : ℂ) +
            GaussSum.oddGaussSign (p : ℤ) * (legendreSym p m : ℂ) *
              ((p : ℂ) ^ (ℓ - 1 : ℕ) * (Real.sqrt p : ℂ))) := by
    refine Finset.prod_congr rfl fun i hi ↦ ?_
    rw [hqr i hi, Int.cast_one, mul_one]
  rw [hprod, Finset.prod_const]

private lemma expChar_neg_one_div_three :
    expChar (-(1 : ℝ) / 3) = -1 / 2 - Complex.I * (Real.sqrt 3 / 2) := by
  rw [expChar_def, show (2 : ℂ) * Real.pi * Complex.I * ((-(1 : ℝ) / 3 : ℝ) : ℂ) =
    ((-(2 * Real.pi / 3) : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.exp_ofReal_mul_I]
  rw [Real.cos_neg, Real.sin_neg, show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring,
    Real.cos_pi_sub, Real.sin_pi_sub, Real.cos_pi_div_three, Real.sin_pi_div_three]
  push_cast; ring

private lemma expChar_neg_two_div_three :
    expChar (-(2 : ℝ) / 3) = -1 / 2 + Complex.I * (Real.sqrt 3 / 2) := by
  rw [show (-(2 : ℝ) / 3 : ℝ) = (-1 : ℤ) + (1 : ℝ) / 3 by norm_num, expChar_add, expChar_intCast,
    one_mul, expChar_def]
  rw [show (2 : ℂ) * Real.pi * Complex.I * (((1 : ℝ) / 3 : ℝ) : ℂ) =
    ((2 * Real.pi / 3 : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.exp_ofReal_mul_I]
  rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring,
    Real.cos_pi_sub, Real.sin_pi_sub, Real.cos_pi_div_three, Real.sin_pi_div_three]
  push_cast; ring

private lemma isSquare_zmod_iff_mem_image {n : ℕ} [NeZero n] (S : Finset (ZMod n))
    (himg : (Finset.univ : Finset (ZMod n)).image (fun y : ZMod n ↦ y * y) = S)
    (z : ZMod n) : IsSquare z ↔ z ∈ S := by
  rw [← himg, Finset.mem_image]
  exact ⟨fun ⟨y, hy⟩ ↦ ⟨y, Finset.mem_univ _, hy.symm⟩, fun ⟨y, _, hy⟩ ↦ ⟨y, hy.symm⟩⟩

private lemma squareSolutionCount_two_eq_card_prod {n : ℕ} [NeZero n] (a₀ a₁ b : ℤ)
    (S : Finset (ZMod n)) (hS : ∀ z : ZMod n, IsSquare z ↔ z ∈ S) :
    squareSolutionCount n b ![a₀, a₁] =
      #((S ×ˢ S).filter (fun p : ZMod n × ZMod n ↦
        (a₀ : ZMod n) * p.1 + (a₁ : ZMod n) * p.2 = (b : ZMod n))) := by
  classical
  rw [squareSolutionCount_eq_card]
  refine Finset.card_nbij' (fun x ↦ (x 0, x 1)) (fun p ↦ ![p.1, p.2]) ?_ ?_ ?_ ?_
  · intro x hx
    rw [Finset.mem_coe, Finset.mem_filter] at hx
    rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_product]
    refine ⟨⟨(hS _).mp (hx.2.1 0), (hS _).mp (hx.2.1 1)⟩, ?_⟩
    simpa [isLinearCongruenceSol_def, Fin.sum_univ_two] using hx.2.2
  · intro p hp
    rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_product] at hp
    rw [Finset.mem_coe, Finset.mem_filter]
    refine ⟨Finset.mem_univ _, fun i ↦ ?_, ?_⟩
    · fin_cases i
      · exact (hS _).mpr hp.1.1
      · exact (hS _).mpr hp.1.2
    · simpa [isLinearCongruenceSol_def, Fin.sum_univ_two] using hp.2
  · intro x _; ext i; fin_cases i <;> rfl
  · intro p _; rfl

private lemma legendreSym_three_two : legendreSym 3 2 = -1 := by
  rw [legendreSym.eq_neg_one_iff]
  rw [isSquare_zmod_iff_mem_image ({0, 1} : Finset (ZMod 3)) (by decide)]
  decide

/-- **Counterexample to the unedited coprime specialization**: at $p = 3$, $\ell = 1$, $k = 2$,
$a = (1, 2)$, $b = 1$, and $K = \{1\}$ (so $a_1 = 2$ is a quadratic non-residue modulo $3$), all
coprimality hypotheses hold, yet `squareSK 3 1 1 ![1, 2] {1} = 0` whereas the unedited formula
without $\left(\frac{a_i}{p}\right)$ gives $6$, and the actual count
`squareSolutionCount 3 1 ![1, 2]` is $1$ rather than $2$. -/
theorem counterexample_squareCorollary :
    Nat.Coprime ((![1, 2] : Fin 2 → ℤ) 0).natAbs (3 ^ 1) ∧
    Nat.Coprime ((![1, 2] : Fin 2 → ℤ) 1).natAbs (3 ^ 1) ∧
    Nat.Coprime (1 : ℤ).natAbs (3 ^ 1) ∧
    squareSK 3 1 1 ![1, 2] {1} = 0 ∧
    (∀ [Fact (Nat.Prime 3)],
      (∑ j ∈ (Finset.range 1).filter Even, ((3 ^ (1 - j)).totient : ℂ)) ^
          ({1} : Finset (Fin 2)).card +
        ∑ m ∈ Finset.Icc (1 : ℤ) (3 - 1),
          expChar (-(1 * m : ℝ) / 3) *
            (-(3 ^ (1 - 1) : ℂ) +
              ∑ j ∈ (Finset.Ico 2 1).filter Even, ((3 ^ (1 - j)).totient : ℂ) +
              GaussSum.oddGaussSign (3 : ℤ) * (legendreSym 3 m : ℂ) *
                ((3 : ℂ) ^ (1 - 1 : ℕ) * (Real.sqrt 3 : ℂ))) ^
              ({1} : Finset (Fin 2)).card = 6) ∧
    squareSolutionCount 3 1 ![1, 2] = 1 := by
  have hcop0 : Nat.Coprime ((![1, 2] : Fin 2 → ℤ) 0).natAbs (3 ^ 1) := by decide
  have hcop1 : Nat.Coprime ((![1, 2] : Fin 2 → ℤ) 1).natAbs (3 ^ 1) := by decide
  have hcopb : Nat.Coprime (1 : ℤ).natAbs (3 ^ 1) := by decide
  have hsqrt3 : (Real.sqrt 3 : ℂ) ^ 2 = 3 := by
    rw [sq, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
  have hr1 : (Finset.range 1).filter Even = {0} := by decide
  have hico : (Finset.Ico 2 1).filter Even = ∅ := by decide
  have hSK : squareSK 3 1 1 ![1, 2] {1} = 0 := by
    have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    rw [squareSK_eq_coprime (by decide) (by decide) 1 ![1, 2] {1}
      (fun i hi ↦ by fin_cases i <;> simp_all) hcopb]
    have hicc : Finset.Icc (1 : ℤ) (((3 : ℕ) : ℤ) - 1) = {1, 2} := by decide
    rw [hr1, hico, hicc, Finset.sum_pair (by decide : (1 : ℤ) ≠ 2)]
    simp only [Finset.sum_singleton, Finset.sum_empty, Finset.card_singleton,
      Finset.prod_singleton, pow_one, Nat.sub_zero, Nat.sub_self, pow_zero,
      show (3 : ℕ).totient = 2 by decide, one_mul,
      Matrix.cons_val_one, Matrix.cons_val_zero, legendreSym.at_one, legendreSym_three_two,
      Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
    rw [GaussSum.oddGaussSign_of_emod_four_eq_three (by decide : (3 : ℤ) % 4 = 3),
      expChar_neg_one_div_three, expChar_neg_two_div_three]
    ring_nf; rw [Complex.I_sq, hsqrt3]; norm_num
  have hunedit : ∀ [Fact (Nat.Prime 3)],
      (∑ j ∈ (Finset.range 1).filter Even, ((3 ^ (1 - j)).totient : ℂ)) ^
          ({1} : Finset (Fin 2)).card +
        ∑ m ∈ Finset.Icc (1 : ℤ) (3 - 1),
          expChar (-(1 * m : ℝ) / 3) *
            (-(3 ^ (1 - 1) : ℂ) +
              ∑ j ∈ (Finset.Ico 2 1).filter Even, ((3 ^ (1 - j)).totient : ℂ) +
              GaussSum.oddGaussSign (3 : ℤ) * (legendreSym 3 m : ℂ) *
                ((3 : ℂ) ^ (1 - 1 : ℕ) * (Real.sqrt 3 : ℂ))) ^
              ({1} : Finset (Fin 2)).card = 6 := by
    intro _
    have hicc : Finset.Icc (1 : ℤ) (3 - 1) = {1, 2} := by decide
    rw [hr1, hico, hicc, Finset.sum_pair (by decide : (1 : ℤ) ≠ 2)]
    simp only [Finset.sum_singleton, Finset.sum_empty, Finset.card_singleton, pow_one,
      Nat.sub_zero, Nat.sub_self, pow_zero, show (3 : ℕ).totient = 2 by decide,
      one_mul, legendreSym.at_one, legendreSym_three_two, Int.cast_one, Int.cast_neg,
      Int.cast_ofNat, Nat.cast_ofNat]
    rw [GaussSum.oddGaussSign_of_emod_four_eq_three (by decide : (3 : ℤ) % 4 = 3)]
    rw [show (-1 : ℝ) / 3 = -(1 : ℝ) / 3 by norm_num,
      show (-2 : ℝ) / 3 = -(2 : ℝ) / 3 by norm_num,
      expChar_neg_one_div_three, expChar_neg_two_div_three]
    ring_nf; rw [Complex.I_sq, hsqrt3]; norm_num
  have hcnt : squareSolutionCount 3 1 ![1, 2] = 1 := by
    rw [squareSolutionCount_two_eq_card_prod 1 2 1 _
      (isSquare_zmod_iff_mem_image ({0, 1} : Finset (ZMod 3)) (by decide))]
    decide
  exact ⟨hcop0, hcop1, hcopb, hSK, hunedit, hcnt⟩

/-- **Modulo $9$ benchmark**: $x_1 + x_2 \equiv 2 \pmod 9$ has exactly $3 = 3(3+1)/4$ square
solutions $\{(1, 1), (4, 7), (7, 4)\}$. -/
theorem squareSolutionCount_nine_two_benchmark :
    squareSolutionCount 9 2 ![1, 1] = 3 ∧ 3 * (3 + 1) / 4 = 3 := by
  refine ⟨?_, by decide⟩
  rw [squareSolutionCount_two_eq_card_prod 1 1 2 _
    (isSquare_zmod_iff_mem_image ({0, 1, 4, 7} : Finset (ZMod 9)) (by decide))]
  decide

end Papers.arxiv_2403_01923
