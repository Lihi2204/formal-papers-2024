module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joaquim Cera Da Conceição, "Multinomial
   Catalan Numbers and Lucas Analogues", arXiv:2410.04857 (v1), https://arxiv.org/abs/2410.04857
   (J. Integer Sequences 26 (2023) Article 23.9.7). Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md. -/

public import Mathlib.Combinatorics.Enumerative.Catalan.Basic
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.Nat.PadicValNat
public import Mathlib.GroupTheory.Perm.Basic

import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Tactic.Positivity

/-!
# Multinomial Catalan Numbers, Parenthesized Base-`p` Carries, and Generalized Kummer Rule

This module formalizes Section 1 of Joaquim Cera Da Conceição,
*"Multinomial Catalan Numbers and Lucas Analogues"* (`arXiv:2410.04857v1`), under standard Lean
axioms.

## Main declarations

- `Papers.arxiv_2410_04857.genBinom`: generalized binomial coefficient $\binom{m}{n}_X \in
  \mathbb{Q}$ associated with an integer sequence $X : \mathbb{N} \to \mathbb{Z}$, specializing at
  $X_k = k$ to `(m.choose n : ℚ)` (`genBinom_natCast_eq_choose`).
- `Papers.arxiv_2410_04857.centralMultinomial` and
  `Papers.arxiv_2410_04857.multinomialCatalan`: the central multinomial coefficient
  $\binom{(l+1)n}{n, \dots, n}$ and multinomial Catalan number
  $C_l(n) = \binom{(l+1)n}{n, \dots, n} / (n + 1)^l$, recovering classical Catalan numbers at
  $l = 1$ (`multinomialCatalan_one_left`) and characterizing integrality via divisibility
  (`exists_int_cast_eq_multinomialCatalan_iff`).
- `Papers.arxiv_2410_04857.multinomial_eq_prod_choose`: product-of-binomials factorization of
  multinomial coefficients.
- `Papers.arxiv_2410_04857.baseCarries`, `Papers.arxiv_2410_04857.ParenExpr`,
  `Papers.arxiv_2410_04857.multinomialCarries`, and `Papers.arxiv_2410_04857.mFoldCarries`:
  two-summand base-$p$ carries, binary parenthesization syntax trees, and canonical multi-summand
  and $m$-fold carry counts.
- `Papers.arxiv_2410_04857.parenExpr_carries_eq_multiplicity_multinomial` and
  `Papers.arxiv_2410_04857.parenExpr_carries_eq_of_perm`: the generalized Kummer rule showing
  that the number of base-$p$ carries in any binary parenthesization and summand permutation equals
  the $p$-adic valuation of the multinomial coefficient, together with the base-$2$ parenthesization
  benchmark (`parenExpr_seven_four_carries`).

## Source correspondence

- `\label{Section1}` (`main.tex` lines 95–131): `genBinom`, `genBinom_natCast_eq_choose`,
  `centralMultinomial`, `multinomialCatalan`, `multinomialCatalan_one_left`,
  `exists_int_cast_eq_multinomialCatalan_iff`.
- `\label{IdenIntro}` (`main.tex` line 129): `multinomial_eq_prod_choose`,
  `centralMultinomial_eq_prod_choose`.
- `\label{Kummersrule}` (`main.tex` lines 133–176): `baseCarries`, `ParenExpr`,
  `multinomialCarries`, `mFoldCarries`, `parenExpr_carries_eq_multiplicity_multinomial`,
  `parenExpr_carries_eq_padicValNat_multinomial`, `parenExpr_carries_eq_of_perm`,
  `multinomialCarries_eq_multiplicity_multinomial`, `multinomialCarries_eq_padicValNat_multinomial`,
  `mFoldCarries_eq_padicValNat_centralMultinomial`, `parenExpr_seven_four_carries`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2410_04857

/-! ### 1. Generalized Binomial Coefficients and Multinomial Catalan Numbers -/

/-- Generalized binomial coefficient $\binom{m}{n}_X \in \mathbb{Q}$ with respect to an integer
sequence $X : \mathbb{N} \to \mathbb{Z}$, equal to $1$ at $n = 0$, to
$(\prod_{k=0}^{n-1} X_{m-k}) / (\prod_{k=1}^n X_k)$ when $1 \le n \le m$, and to $0$ when $m < n$.
-/
def genBinom (X : ℕ → ℤ) (m n : ℕ) : ℚ :=
  if n = 0 then 1
  else if n ≤ m then
    (∏ k ∈ Finset.range n, (X (m - k) : ℚ)) / (∏ k ∈ Finset.Icc 1 n, (X k : ℚ))
  else 0

theorem genBinom_def (X : ℕ → ℤ) (m n : ℕ) :
    genBinom X m n =
      if n = 0 then 1
      else if n ≤ m then
        (∏ k ∈ Finset.range n, (X (m - k) : ℚ)) / (∏ k ∈ Finset.Icc 1 n, (X k : ℚ))
      else 0 := by
  unfold genBinom; rfl

@[simp, grind =]
theorem genBinom_zero_right (X : ℕ → ℤ) (m : ℕ) : genBinom X m 0 = 1 := by simp [genBinom]

@[simp]
theorem genBinom_of_lt (X : ℕ → ℤ) {m n : ℕ} (h : m < n) : genBinom X m n = 0 := by
  have hn : n ≠ 0 := by omega
  simp [genBinom, hn, not_le.mpr h]

/-- Explicit quotient formula for `genBinom X m n` when `0 < n` and `n ≤ m`. -/
theorem genBinom_of_pos_le (X : ℕ → ℤ) {m n : ℕ} (hn : 0 < n) (hnm : n ≤ m) :
    genBinom X m n =
      (∏ k ∈ Finset.range n, (X (m - k) : ℚ)) / (∏ k ∈ Finset.Icc 1 n, (X k : ℚ)) := by
  simp [genBinom, hn.ne', hnm]

/-- Uniform quotient formula for `genBinom X m n` for all `n ≤ m` (including `n = 0`). -/
theorem genBinom_of_le (X : ℕ → ℤ) {m n : ℕ} (hnm : n ≤ m) :
    genBinom X m n =
      (∏ k ∈ Finset.range n, (X (m - k) : ℚ)) / (∏ k ∈ Finset.Icc 1 n, (X k : ℚ)) := by
  rcases eq_or_lt_of_le (Nat.zero_le n) with rfl | hn
  · simp
  · exact genBinom_of_pos_le X hn hnm

private lemma prod_Icc_cast_rat_eq_factorial (n : ℕ) :
    (∏ k ∈ Finset.Icc 1 n, (k : ℚ)) = (n.factorial : ℚ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hIcc : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.prod_insert (by simp), ih, Nat.factorial_succ]
    push_cast; ring

/-- Specializing `genBinom` to the identity sequence $X_k = k$ recovers the classical binomial
coefficient $\binom{m}{n}$ in $\mathbb{Q}$. -/
theorem genBinom_natCast_eq_choose (m n : ℕ) :
    genBinom (fun k ↦ (k : ℤ)) m n = (m.choose n : ℚ) := by
  rcases lt_or_ge m n with hlt | hle
  · rw [genBinom_of_lt _ hlt, Nat.choose_eq_zero_of_lt hlt, Nat.cast_zero]
  · rw [genBinom_of_le _ hle]
    simp only [Int.cast_natCast]
    rw [prod_Icc_cast_rat_eq_factorial]
    have hnum : (∏ k ∈ Finset.range n, ((m - k : ℕ) : ℚ)) = ((m.descFactorial n : ℕ) : ℚ) := by
      rw [Nat.descFactorial_eq_prod_range, Nat.cast_prod]
    rw [hnum, Nat.descFactorial_eq_factorial_mul_choose]
    have hfac : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    push_cast
    exact mul_div_cancel_left₀ (m.choose n : ℚ) hfac

/-- Central multinomial coefficient $\binom{(l+1)n}{n, \dots, n}$, defined via `Nat.multinomial`
on `Fin (l + 1)` with constant multiplicity `n`. -/
def centralMultinomial (l n : ℕ) : ℕ :=
  Nat.multinomial Finset.univ (fun _ : Fin (l + 1) ↦ n)

theorem centralMultinomial_def (l n : ℕ) :
    centralMultinomial l n = Nat.multinomial Finset.univ (fun _ : Fin (l + 1) ↦ n) := by
  unfold centralMultinomial; rfl

@[simp]
theorem centralMultinomial_zero_right (l : ℕ) : centralMultinomial l 0 = 1 := by
  simp [centralMultinomial, Nat.multinomial]

@[simp]
theorem centralMultinomial_zero_left (n : ℕ) : centralMultinomial 0 n = 1 := by
  have huniv : (Finset.univ : Finset (Fin 1)) = {0} := by ext i; simp [Fin.eq_zero i]
  rw [centralMultinomial, huniv, Nat.multinomial_singleton]

/-- Every central multinomial coefficient is strictly positive. -/
theorem centralMultinomial_pos (l n : ℕ) : 0 < centralMultinomial l n :=
  Nat.multinomial_pos Finset.univ _

/-- Every central multinomial coefficient is nonzero. -/
theorem centralMultinomial_ne_zero (l n : ℕ) : centralMultinomial l n ≠ 0 :=
  (centralMultinomial_pos l n).ne'

/-- Defining factorial identity $\binom{(l+1)n}{n, \dots, n} \cdot (n!)^{l+1} = ((l+1)n)!$. -/
theorem centralMultinomial_mul_factorial_pow (l n : ℕ) :
    centralMultinomial l n * n.factorial ^ (l + 1) = ((l + 1) * n).factorial := by
  have hspec := Nat.multinomial_spec (Finset.univ : Finset (Fin (l + 1))) (fun _ ↦ n)
  simp only [Finset.prod_const, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul] at hspec
  rwa [mul_comm, ← centralMultinomial_def] at hspec

/-- At $l = 1$, `centralMultinomial 1 n` is the central binomial coefficient $\binom{2n}{n}$. -/
theorem centralMultinomial_one_left (n : ℕ) : centralMultinomial 1 n = (2 * n).choose n := by
  have h1 := centralMultinomial_mul_factorial_pow 1 n
  have h2 := Nat.add_choose_mul_factorial_mul_factorial n n
  rw [← two_mul, mul_assoc, ← sq] at h2
  exact Nat.eq_of_mul_eq_mul_right (pow_pos (Nat.factorial_pos n) 2) (h1.trans h2.symm)

/-- Multinomial Catalan number $C_l(n) = \frac{1}{(n+1)^l} \binom{(l+1)n}{n, \dots, n} \in
\mathbb{Q}$. -/
def multinomialCatalan (l n : ℕ) : ℚ :=
  (centralMultinomial l n : ℚ) / ((n + 1 : ℚ) ^ l)

theorem multinomialCatalan_def (l n : ℕ) :
    multinomialCatalan l n = (centralMultinomial l n : ℚ) / ((n + 1 : ℚ) ^ l) := by
  unfold multinomialCatalan; rfl

@[simp]
theorem multinomialCatalan_zero_right (l : ℕ) : multinomialCatalan l 0 = 1 := by
  simp [multinomialCatalan]

@[simp]
theorem multinomialCatalan_zero_left (n : ℕ) : multinomialCatalan 0 n = 1 := by
  simp [multinomialCatalan]

/-- At $l = 1$, the multinomial Catalan number $C_1(n)$ equals the classical Catalan number
`catalan n`. -/
theorem multinomialCatalan_one_left (n : ℕ) : multinomialCatalan 1 n = (catalan n : ℚ) := by
  rw [multinomialCatalan_def, pow_one, centralMultinomial_one_left]
  have hcat : ((n + 1) * catalan n : ℕ) = (2 * n).choose n := by
    simpa [Nat.centralBinom] using succ_mul_catalan_eq_centralBinom n
  have hq : ((n : ℚ) + 1) * (catalan n : ℚ) = ((2 * n).choose n : ℚ) := by exact_mod_cast hcat
  have hne : (n : ℚ) + 1 ≠ 0 := by positivity
  rw [← hq, mul_div_cancel_left₀ _ hne]

/-- The rational number `multinomialCatalan l n` is an integer if and only if $(n + 1)^l$ divides
`centralMultinomial l n`. -/
theorem exists_int_cast_eq_multinomialCatalan_iff (l n : ℕ) :
    (∃ z : ℤ, (z : ℚ) = multinomialCatalan l n) ↔ (n + 1) ^ l ∣ centralMultinomial l n := by
  have hden_pos : (0 : ℚ) < ((n + 1 : ℚ) ^ l) := by positivity
  constructor
  · rintro ⟨z, hz⟩
    rw [multinomialCatalan_def, eq_div_iff hden_pos.ne'] at hz
    have hz_nonneg : 0 ≤ z := by
      have hprod : (0 : ℚ) ≤ (z : ℚ) * ((n + 1 : ℚ) ^ l) := by rw [hz]; positivity
      exact_mod_cast nonneg_of_mul_nonneg_left hprod hden_pos
    lift z to ℕ using hz_nonneg
    have hnat : z * (n + 1) ^ l = centralMultinomial l n := by
      apply Nat.cast_injective (R := ℚ)
      simpa [Nat.cast_mul, Nat.cast_pow, Nat.cast_add, Nat.cast_one] using hz
    exact ⟨z, by rw [← hnat, mul_comm]⟩
  · rintro ⟨q, hq⟩
    refine ⟨(q : ℤ), ?_⟩
    rw [multinomialCatalan_def, hq]; push_cast
    rw [mul_comm, mul_div_cancel_right₀ _ hden_pos.ne']

/-- Every multinomial coefficient factors as the product of binomial coefficients of successive
partial sums: $\binom{a_1 + \dots + a_k}{a_1, \dots, a_k} = \prod_{i} \binom{\sum_{j \le i}
a_j}{a_i}$. -/
theorem multinomial_eq_prod_choose {k : ℕ} (a : Fin k → ℕ) :
    Nat.multinomial Finset.univ a =
      ∏ i : Fin k, (∑ j ∈ Finset.univ.filter (· ≤ i), a j).choose (a i) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have huniv :
        (Finset.univ : Finset (Fin (k + 1))) =
          insert (Fin.last k) (Finset.univ.image Fin.castSucc) := by
      ext j
      simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_image, true_and, true_iff]
      by_cases hj : j = Fin.last k
      · exact Or.inl hj
      · exact Or.inr ⟨j.castPred hj, Fin.castSucc_castPred j hj⟩
    have hnotmem : Fin.last k ∉ (Finset.univ : Finset (Fin k)).image Fin.castSucc := by simp
    have hinj : Function.Injective (Fin.castSucc (n := k)) := Fin.castSucc_injective k
    have himg_mult :
        Nat.multinomial ((Finset.univ : Finset (Fin k)).image Fin.castSucc) a =
          Nat.multinomial Finset.univ (a ∘ Fin.castSucc) := by
      simp only [Nat.multinomial, Finset.sum_image (fun _ _ _ _ h ↦ hinj h),
        Finset.prod_image (fun _ _ _ _ h ↦ hinj h), Function.comp_apply]
    have himg_sum :
        ∑ j ∈ (Finset.univ : Finset (Fin k)).image Fin.castSucc, a j =
          ∑ j : Fin k, a j.castSucc := Finset.sum_image (fun _ _ _ _ h ↦ hinj h)
    rw [Fin.prod_univ_castSucc]
    have hcast_prod :
        (∏ i : Fin k,
          (∑ j ∈ (Finset.univ : Finset (Fin (k + 1))).filter (· ≤ i.castSucc), a j).choose
            (a i.castSucc)) =
        ∏ i : Fin k,
          (∑ j ∈ (Finset.univ : Finset (Fin k)).filter (· ≤ i), a j.castSucc).choose
            (a i.castSucc) := by
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      congr 1
      have hfilt :
          (Finset.univ : Finset (Fin (k + 1))).filter (· ≤ i.castSucc) =
            ((Finset.univ : Finset (Fin k)).filter (· ≤ i)).image Fin.castSucc := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
        exact ⟨fun hj ↦ ⟨⟨j.val, lt_of_le_of_lt hj i.isLt⟩, hj, Fin.ext rfl⟩,
          fun ⟨j', hj', hEq⟩ ↦ hEq ▸ Fin.castSucc_le_castSucc_iff.mpr hj'⟩
      rw [hfilt, Finset.sum_image (fun _ _ _ _ h ↦ hinj h)]
    have hlast_filt :
        (Finset.univ : Finset (Fin (k + 1))).filter (· ≤ Fin.last k) = Finset.univ := by
      ext j; simp [Fin.le_last]
    have ih' := ih (a ∘ Fin.castSucc)
    dsimp only [Function.comp_def] at ih'
    rw [hcast_prod, hlast_filt, Fin.sum_univ_castSucc, ← ih']
    conv_lhs => rw [huniv]
    rw [Nat.multinomial_insert hnotmem, himg_mult, himg_sum, add_comm (a (Fin.last k)), mul_comm]
    rfl

/-- Specialization of `multinomial_eq_prod_choose` to `l + 1` summands. -/
theorem multinomial_succ_eq_prod_choose {l : ℕ} (a : Fin (l + 1) → ℕ) :
    Nat.multinomial Finset.univ a =
      ∏ i : Fin (l + 1), (∑ j ∈ Finset.univ.filter (· ≤ i), a j).choose (a i) :=
  multinomial_eq_prod_choose a

/-- Product-of-binomials factorization of `centralMultinomial l n`. -/
theorem centralMultinomial_eq_prod_choose (l n : ℕ) :
    centralMultinomial l n = ∏ i : Fin (l + 1), ((i.val + 1) * n).choose n := by
  rw [centralMultinomial_def, multinomial_eq_prod_choose]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  have hIic : (Finset.univ : Finset (Fin (l + 1))).filter (· ≤ i) = Finset.Iic i := by ext j; simp
  rw [hIic, Finset.sum_const, Fin.card_Iic, smul_eq_mul]

/-! ### 2. Parenthesized Base-`p` Additions, Carries, and the Generalized Kummer Rule -/

/-- Number of carries occurring in the two-summand base-`p` addition of `a` and `b` (`0` when
`p < 2`). -/
def baseCarries (p a b : ℕ) : ℕ :=
  if 2 ≤ p then
    ((Finset.Ico 1 (Nat.log p (a + b) + 1)).filter
      (fun i ↦ p ^ i ≤ a % p ^ i + b % p ^ i)).card
  else 0

theorem baseCarries_def (p a b : ℕ) :
    baseCarries p a b =
      if 2 ≤ p then
        ((Finset.Ico 1 (Nat.log p (a + b) + 1)).filter
          (fun i ↦ p ^ i ≤ a % p ^ i + b % p ^ i)).card
      else 0 := by
  unfold baseCarries; rfl

@[simp, grind =]
theorem baseCarries_of_lt_two {p : ℕ} (hp : p < 2) (a b : ℕ) : baseCarries p a b = 0 := by
  simp [baseCarries, not_le.mpr hp]

/-- Explicit filter-cardinality formula for `baseCarries p a b` when `2 ≤ p`. -/
theorem baseCarries_of_two_le {p : ℕ} (hp : 2 ≤ p) (a b : ℕ) :
    baseCarries p a b =
      ((Finset.Ico 1 (Nat.log p (a + b) + 1)).filter
        (fun i ↦ p ^ i ≤ a % p ^ i + b % p ^ i)).card := by
  simp [baseCarries, hp]

/-- Two-summand base-`p` carries are commutative in the summands `a` and `b`. -/
theorem baseCarries_comm (p a b : ℕ) : baseCarries p a b = baseCarries p b a := by
  by_cases hp : 2 ≤ p
  · rw [baseCarries_of_two_le hp, baseCarries_of_two_le hp, add_comm a b]
    congr 1; ext i; simp [add_comm (a % p ^ i)]
  · simp [Nat.lt_of_not_ge hp]

@[simp, grind =]
theorem baseCarries_zero_left (p b : ℕ) : baseCarries p 0 b = 0 := by
  by_cases hp : 2 ≤ p
  · rw [baseCarries_of_two_le hp, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro i _
    simp only [Nat.zero_mod, zero_add, not_le]
    exact Nat.mod_lt b (pow_pos (by omega) i)
  · simp [Nat.lt_of_not_ge hp]

@[simp, grind =]
theorem baseCarries_zero_right (p a : ℕ) : baseCarries p a 0 = 0 := by
  rw [baseCarries_comm, baseCarries_zero_left]

/-- For any upper bound `B > Nat.log p (a + b)` with `2 ≤ p`, `baseCarries p a b` equals the count
of carry positions in `Finset.Ico 1 B`. -/
theorem baseCarries_eq_card_Ico {p a b B : ℕ} (hp : 2 ≤ p) (hB : Nat.log p (a + b) < B) :
    baseCarries p a b =
      ((Finset.Ico 1 B).filter (fun i ↦ p ^ i ≤ a % p ^ i + b % p ^ i)).card := by
  rw [baseCarries_of_two_le hp]
  congr 1; ext i
  simp only [Finset.mem_filter, Finset.mem_Ico]
  refine ⟨fun ⟨⟨h1, hi⟩, hmod⟩ ↦ ⟨⟨h1, by omega⟩, hmod⟩, fun ⟨⟨h1, _⟩, hmod⟩ ↦ ⟨⟨h1, ?_⟩, hmod⟩⟩
  by_contra! hge
  have hlt : a + b < p ^ i := by
    rcases eq_or_ne (a + b) 0 with hab0 | hab
    · rw [hab0]; exact pow_pos (by omega) i
    · exact (Nat.log_lt_iff_lt_pow (by omega) hab).mp (by omega)
  have hle : a % p ^ i + b % p ^ i ≤ a + b := add_le_add (Nat.mod_le a _) (Nat.mod_le b _)
  omega

/-- Kummer's rule for two summands: for prime `p`, the `p`-adic multiplicity of `(a + b).choose b`
equals `baseCarries p a b`. -/
theorem multiplicity_choose_add_eq_baseCarries {p : ℕ} (hp : p.Prime) (a b : ℕ) :
    multiplicity p ((a + b).choose b) = baseCarries p a b := by
  have : Fact p.Prime := ⟨hp⟩
  rw [multiplicity_choose' (b := Nat.log p (a + b) + 1) (Nat.lt_succ_self _),
    baseCarries_of_two_le hp.two_le]
  congr 1; ext i; simp [add_comm (b % p ^ i)]

/-- Kummer's rule for two summands expressed via `padicValNat`. -/
theorem padicValNat_choose_add_eq_baseCarries {p : ℕ} (hp : p.Prime) (a b : ℕ) :
    padicValNat p ((a + b).choose b) = baseCarries p a b := by
  rw [Nat.padicValNat_def, multiplicity_choose_add_eq_baseCarries hp]

/-- Binary parenthesization syntax tree for multi-summand additions in which every pair of
parentheses encloses exactly two summands. -/
inductive ParenExpr : Type
  /-- Single natural-number summand leaf. -/
  | leaf (val : ℕ)
  /-- Parenthesized binary sum of two sub-expressions. -/
  | add (left right : ParenExpr)
  deriving DecidableEq, Repr

namespace ParenExpr

/-- Left-to-right list of leaf summands of a parenthesized expression. -/
def leaves : ParenExpr → List ℕ
  | leaf val => [val]
  | add left right => left.leaves ++ right.leaves

@[simp, grind =]
theorem leaves_leaf (val : ℕ) : (leaf val).leaves = [val] := by unfold leaves; rfl

@[simp, grind =]
theorem leaves_add (left right : ParenExpr) :
    (add left right).leaves = left.leaves ++ right.leaves := by
  conv_lhs => unfold leaves

/-- The leaf list of any parenthesized expression is non-empty. -/
theorem leaves_ne_nil (e : ParenExpr) : e.leaves ≠ [] := by
  induction e with
  | leaf _ => simp
  | add _ _ ih₁ => simp [ih₁]

/-- Numerical sum evaluated by a parenthesized expression. -/
def eval : ParenExpr → ℕ
  | leaf val => val
  | add left right => left.eval + right.eval

theorem eval_leaf (val : ℕ) : (leaf val).eval = val := by unfold eval; rfl

theorem eval_add (left right : ParenExpr) : (add left right).eval = left.eval + right.eval := by
  conv_lhs => unfold eval

@[simp]
theorem eval_eq_leaves_sum (e : ParenExpr) : e.eval = e.leaves.sum := by
  induction e with
  | leaf _ => simp [eval]
  | add _ _ ih₁ ih₂ => simp [eval, ih₁, ih₂]

/-- Total number of base-`p` carries accumulated across all binary additions in `e`. -/
def carries (p : ℕ) : ParenExpr → ℕ
  | leaf _ => 0
  | add left right => left.carries p + right.carries p + baseCarries p left.eval right.eval

@[simp, grind =]
theorem carries_leaf (p val : ℕ) : (leaf val).carries p = 0 := by unfold carries; rfl

@[simp, grind =]
theorem carries_add (p : ℕ) (left right : ParenExpr) :
    (add left right).carries p =
      left.carries p + right.carries p + baseCarries p left.eval right.eval := by
  conv_lhs => unfold carries

/-- Product of the binomial coefficients associated with each binary addition node of `e`. -/
def binomProd : ParenExpr → ℕ
  | leaf _ => 1
  | add left right => left.binomProd * right.binomProd * (left.eval + right.eval).choose right.eval

@[simp, grind =]
theorem binomProd_leaf (val : ℕ) : (leaf val).binomProd = 1 := by unfold binomProd; rfl

@[simp, grind =]
theorem binomProd_add (left right : ParenExpr) :
    (add left right).binomProd =
      left.binomProd * right.binomProd * (left.eval + right.eval).choose right.eval := by
  conv_lhs => unfold binomProd

/-- Every parenthesization binomial product `e.binomProd` is strictly positive. -/
theorem binomProd_pos (e : ParenExpr) : 0 < e.binomProd := by
  induction e with
  | leaf _ => simp
  | add _ _ ih₁ ih₂ => exact mul_pos (mul_pos ih₁ ih₂) (Nat.choose_pos (Nat.le_add_left _ _))

/-- Fundamental factorial identity for binary parenthesizations: `e.binomProd` times the product
of factorials of the leaves equals `e.eval.factorial`. -/
theorem binomProd_mul_prod_leaves_factorial (e : ParenExpr) :
    e.binomProd * (e.leaves.map Nat.factorial).prod = e.eval.factorial := by
  induction e with
  | leaf v => simp [eval]
  | add e₁ e₂ ih₁ ih₂ =>
    rw [binomProd_add, leaves_add, eval_add, List.map_append, List.prod_append]
    calc
      e₁.binomProd * e₂.binomProd * (e₁.eval + e₂.eval).choose e₂.eval *
          ((e₁.leaves.map Nat.factorial).prod * (e₂.leaves.map Nat.factorial).prod)
        = (e₁.eval + e₂.eval).choose e₂.eval *
            (e₁.binomProd * (e₁.leaves.map Nat.factorial).prod) *
            (e₂.binomProd * (e₂.leaves.map Nat.factorial).prod) := by ring
      _ = (e₁.eval + e₂.eval).choose e₂.eval * e₁.eval.factorial * e₂.eval.factorial := by
        rw [ih₁, ih₂]
      _ = (e₁.eval + e₂.eval).factorial :=
        Nat.add_choose_mul_factorial_mul_factorial e₁.eval e₂.eval

/-- For prime `p`, the `p`-adic multiplicity of `e.binomProd` equals `e.carries p`. -/
theorem multiplicity_binomProd {p : ℕ} (hp : p.Prime) (e : ParenExpr) :
    multiplicity p e.binomProd = e.carries p := by
  have : Fact p.Prime := ⟨hp⟩
  induction e with
  | leaf _ => simp
  | add e₁ e₂ ih₁ ih₂ =>
    have hb1 : e₁.binomProd ≠ 0 := (binomProd_pos e₁).ne'
    have hb2 : e₂.binomProd ≠ 0 := (binomProd_pos e₂).ne'
    have hch : (e₁.eval + e₂.eval).choose e₂.eval ≠ 0 :=
      (Nat.choose_pos (Nat.le_add_left _ _)).ne'
    rw [binomProd_add, carries_add, Nat.multiplicity_mul (mul_ne_zero hb1 hb2) hch,
      Nat.multiplicity_mul hb1 hb2, ih₁, ih₂, multiplicity_choose_add_eq_baseCarries hp]

/-- Canonical left-associated binary parenthesization of a non-empty tuple `Fin (k + 1) → ℕ`. -/
def ofFinSucc : {k : ℕ} → (Fin (k + 1) → ℕ) → ParenExpr
  | 0, a => leaf (a 0)
  | _ + 1, a => add (ofFinSucc (a ∘ Fin.castSucc)) (leaf (a (Fin.last _)))

@[simp]
theorem ofFinSucc_zero (a : Fin 1 → ℕ) : ofFinSucc a = leaf (a 0) := by unfold ofFinSucc; rfl

@[simp]
theorem ofFinSucc_succ {k : ℕ} (a : Fin (k + 2) → ℕ) :
    ofFinSucc a = add (ofFinSucc (a ∘ Fin.castSucc)) (leaf (a (Fin.last (k + 1)))) := by
  conv_lhs => unfold ofFinSucc

@[simp]
theorem leaves_ofFinSucc {k : ℕ} (a : Fin (k + 1) → ℕ) :
    (ofFinSucc a).leaves = List.ofFn a := by
  induction k with
  | zero => simp [ofFinSucc]
  | succ k ih =>
    rw [ofFinSucc, leaves_add, ih, leaves_leaf, List.ofFn_succ' a, List.concat_eq_append]; rfl

/-- Applying a function `f` to every leaf of a parenthesization. -/
def mapLeaves (f : ℕ → ℕ) : ParenExpr → ParenExpr
  | leaf v => leaf (f v)
  | add e₁ e₂ => add (e₁.mapLeaves f) (e₂.mapLeaves f)

@[simp]
theorem mapLeaves_leaf (f : ℕ → ℕ) (v : ℕ) : (leaf v).mapLeaves f = leaf (f v) := by
  unfold mapLeaves; rfl

@[simp]
theorem mapLeaves_add (f : ℕ → ℕ) (e₁ e₂ : ParenExpr) :
    (add e₁ e₂).mapLeaves f = add (e₁.mapLeaves f) (e₂.mapLeaves f) := by
  conv_lhs => unfold mapLeaves

@[simp]
theorem leaves_mapLeaves (f : ℕ → ℕ) (e : ParenExpr) :
    (e.mapLeaves f).leaves = e.leaves.map f := by
  induction e with
  | leaf _ => simp
  | add _ _ ih₁ ih₂ => simp [ih₁, ih₂]

/-- Scaling every leaf by `c` scales the sum `eval` by `c`. -/
theorem eval_mapLeaves_mul (c : ℕ) (e : ParenExpr) :
    (e.mapLeaves (c * ·)).eval = c * e.eval := by
  induction e with
  | leaf _ => simp
  | add _ _ ih₁ ih₂ => rw [mapLeaves_add, eval_add, eval_add, ih₁, ih₂, mul_add]

/-- Canonical parenthesization commutes with scaling every entry by `c`. -/
theorem ofFinSucc_comp_mul {k : ℕ} (c : ℕ) (a : Fin (k + 1) → ℕ) :
    ofFinSucc (fun i ↦ c * a i) = (ofFinSucc a).mapLeaves (c * ·) := by
  induction k with
  | zero => simp
  | succ k ih => simp only [ofFinSucc_succ, mapLeaves_add, mapLeaves_leaf]; congr 1; exact ih _

end ParenExpr

/-- Canonical number of base-`p` carries in adding the tuple `a : Fin k → ℕ` (`0` for `k = 0`, and
the carry count of the canonical parenthesization `ParenExpr.ofFinSucc a` for `k = l + 1`). -/
def multinomialCarries (p : ℕ) {k : ℕ} (a : Fin k → ℕ) : ℕ :=
  match k with
  | 0 => 0
  | _ + 1 => (ParenExpr.ofFinSucc a).carries p

theorem multinomialCarries_def (p : ℕ) {k : ℕ} (a : Fin k → ℕ) :
    multinomialCarries p a =
      match k with
      | 0 => 0
      | _ + 1 => (ParenExpr.ofFinSucc a).carries p := by
  unfold multinomialCarries; rfl

@[simp]
theorem multinomialCarries_fin_zero (p : ℕ) (a : Fin 0 → ℕ) : multinomialCarries p a = 0 := by
  unfold multinomialCarries; rfl

@[simp]
theorem multinomialCarries_fin_one (p : ℕ) (a : Fin 1 → ℕ) : multinomialCarries p a = 0 := by
  simp [multinomialCarries]

/-- On non-empty tuples `Fin (k + 1) → ℕ`, `multinomialCarries` equals the carry count of
`ParenExpr.ofFinSucc a`. -/
theorem multinomialCarries_succ (p : ℕ) {k : ℕ} (a : Fin (k + 1) → ℕ) :
    multinomialCarries p a = (ParenExpr.ofFinSucc a).carries p := by
  unfold multinomialCarries; rfl

@[simp]
theorem multinomialCarries_zero_right (p : ℕ) {k : ℕ} :
    multinomialCarries p (fun _ : Fin k ↦ 0) = 0 := by
  cases k with
  | zero => simp
  | succ k =>
    rw [multinomialCarries_succ]
    induction k with
    | zero => simp
    | succ k ih =>
      simp only [ParenExpr.ofFinSucc_succ, ParenExpr.carries_add, ParenExpr.carries_leaf, add_zero]
      have hsum : (ParenExpr.ofFinSucc ((fun _ : Fin (k + 2) ↦ 0) ∘ Fin.castSucc)).eval = 0 := by
        simp [Function.comp_def]
      rw [hsum, baseCarries_zero_left, add_zero]
      exact ih

/-- For two summands, `multinomialCarries` coincides with `baseCarries`. -/
theorem multinomialCarries_two (p a b : ℕ) :
    multinomialCarries p ![a, b] = baseCarries p a b := by
  simp [multinomialCarries_succ]

/-- For three summands, `multinomialCarries` unfolds to two successive `baseCarries` steps. -/
theorem multinomialCarries_three (p a b c : ℕ) :
    multinomialCarries p ![a, b, c] = baseCarries p a b + baseCarries p (a + b) c := by
  simp [multinomialCarries_succ, Function.comp_def]

/-- Number of carries in an `m`-fold parenthesized base-`p` addition of `N`. -/
def mFoldCarries (p m N : ℕ) : ℕ :=
  multinomialCarries p (fun _ : Fin m ↦ N)

theorem mFoldCarries_def (p m N : ℕ) :
    mFoldCarries p m N = multinomialCarries p (fun _ : Fin m ↦ N) := by
  unfold mFoldCarries; rfl

@[simp]
theorem mFoldCarries_zero_left (p N : ℕ) : mFoldCarries p 0 N = 0 := by
  simp [mFoldCarries_def]

@[simp]
theorem mFoldCarries_one_left (p N : ℕ) : mFoldCarries p 1 N = 0 := by
  simp [mFoldCarries_def]

@[simp]
theorem mFoldCarries_zero_right (p m : ℕ) : mFoldCarries p m 0 = 0 :=
  multinomialCarries_zero_right p

/-- For two copies of `N`, `mFoldCarries` reduces to `baseCarries p N N`. -/
theorem mFoldCarries_two_left (p N : ℕ) : mFoldCarries p 2 N = baseCarries p N N := by
  have hfn : (fun _ : Fin 2 ↦ N) = ![N, N] := by
    ext ⟨i, _⟩; match i with | 0 => rfl | 1 => rfl
  rw [mFoldCarries_def, hfn, multinomialCarries_two]

/-- One-step recurrence for `mFoldCarries`: adding an `(m + 1)`-st copy of `N` adds
`baseCarries p (m * N) N` to `mFoldCarries p m N`. -/
theorem mFoldCarries_succ (p m N : ℕ) :
    mFoldCarries p (m + 1) N = mFoldCarries p m N + baseCarries p (m * N) N := by
  cases m with
  | zero => simp
  | succ m =>
    have heval :
        (ParenExpr.ofFinSucc ((fun _ : Fin (m + 2) ↦ N) ∘ Fin.castSucc)).eval = (m + 1) * N := by
      rw [ParenExpr.eval_eq_leaves_sum, ParenExpr.leaves_ofFinSucc, List.sum_ofFn]
      simp
    simp only [mFoldCarries_def, multinomialCarries_succ, ParenExpr.ofFinSucc_succ,
      ParenExpr.carries_add, ParenExpr.carries_leaf, ParenExpr.eval_leaf, add_zero, heval]
    rfl

/-- If the leaves of `e : ParenExpr` list `a ∘ σ` for a permutation `σ`, then `e.binomProd` equals
`Nat.multinomial Finset.univ a`. -/
theorem parenExpr_binomProd_eq_multinomial {k : ℕ} (a : Fin k → ℕ) (σ : Equiv.Perm (Fin k))
    (e : ParenExpr) (he : e.leaves = List.ofFn (a ∘ σ)) :
    e.binomProd = Nat.multinomial Finset.univ a := by
  have hprod : (e.leaves.map Nat.factorial).prod = ∏ i : Fin k, (a i).factorial := by
    rw [he, List.map_ofFn, List.prod_ofFn]
    exact Equiv.prod_comp σ (fun i ↦ (a i).factorial)
  have hsum : e.eval = ∑ i : Fin k, a i := by
    rw [ParenExpr.eval_eq_leaves_sum, he, List.sum_ofFn]
    exact Equiv.sum_comp σ a
  have h1 := e.binomProd_mul_prod_leaves_factorial
  rw [hprod, hsum] at h1
  have h2 := Nat.multinomial_spec (Finset.univ : Finset (Fin k)) a
  rw [mul_comm] at h2
  exact Nat.eq_of_mul_eq_mul_right (Finset.prod_pos fun i _ ↦ Nat.factorial_pos (a i))
    (h1.trans h2.symm)

/-- Generalized Kummer rule: for any prime `p`, any tuple `a : Fin k → ℕ`, any permutation `σ` of
`Fin k`, and any binary parenthesization `e : ParenExpr` whose leaves are `List.ofFn (a ∘ σ)`, the
carry count `e.carries p` equals the `p`-adic multiplicity of `Nat.multinomial Finset.univ a`. -/
theorem parenExpr_carries_eq_multiplicity_multinomial {p k : ℕ} (hp : p.Prime) (a : Fin k → ℕ)
    (σ : Equiv.Perm (Fin k)) (e : ParenExpr) (he : e.leaves = List.ofFn (a ∘ σ)) :
    e.carries p = multiplicity p (Nat.multinomial Finset.univ a) := by
  rw [← e.multiplicity_binomProd hp, parenExpr_binomProd_eq_multinomial a σ e he]

/-- `padicValNat` form of `parenExpr_carries_eq_multiplicity_multinomial`. -/
theorem parenExpr_carries_eq_padicValNat_multinomial {p k : ℕ} (hp : p.Prime) (a : Fin k → ℕ)
    (σ : Equiv.Perm (Fin k)) (e : ParenExpr) (he : e.leaves = List.ofFn (a ∘ σ)) :
    e.carries p = padicValNat p (Nat.multinomial Finset.univ a) := by
  rw [Nat.padicValNat_def, parenExpr_carries_eq_multiplicity_multinomial hp a σ e he]

/-- Associativity and permutation invariance of base-`p` carries: for any prime `p`, the total
carry count is invariant under both binary re-parenthesization and summand permutation. -/
theorem parenExpr_carries_eq_of_perm {p k : ℕ} (hp : p.Prime) (a : Fin k → ℕ)
    (σ₁ σ₂ : Equiv.Perm (Fin k)) (e₁ e₂ : ParenExpr)
    (he₁ : e₁.leaves = List.ofFn (a ∘ σ₁)) (he₂ : e₂.leaves = List.ofFn (a ∘ σ₂)) :
    e₁.carries p = e₂.carries p := by
  rw [parenExpr_carries_eq_multiplicity_multinomial hp a σ₁ e₁ he₁,
    parenExpr_carries_eq_multiplicity_multinomial hp a σ₂ e₂ he₂]

/-- For prime `p`, the canonical multi-summand carry count `multinomialCarries p a` equals
`multiplicity p (Nat.multinomial Finset.univ a)`. -/
theorem multinomialCarries_eq_multiplicity_multinomial {p k : ℕ} (hp : p.Prime) (a : Fin k → ℕ) :
    multinomialCarries p a = multiplicity p (Nat.multinomial Finset.univ a) := by
  cases k with
  | zero => simp [multinomialCarries]
  | succ k =>
    exact parenExpr_carries_eq_multiplicity_multinomial hp a (Equiv.refl _) (ParenExpr.ofFinSucc a)
      (by simp)

/-- For prime `p`, `multinomialCarries p a` equals `padicValNat p (Nat.multinomial Finset.univ a)`.
-/
theorem multinomialCarries_eq_padicValNat_multinomial {p k : ℕ} (hp : p.Prime) (a : Fin k → ℕ) :
    multinomialCarries p a = padicValNat p (Nat.multinomial Finset.univ a) := by
  rw [Nat.padicValNat_def, multinomialCarries_eq_multiplicity_multinomial hp a]

/-- Permutation invariance of `multinomialCarries` for prime `p`. -/
theorem multinomialCarries_comp_perm {p k : ℕ} (hp : p.Prime) (a : Fin k → ℕ)
    (σ : Equiv.Perm (Fin k)) :
    multinomialCarries p (a ∘ σ) = multinomialCarries p a := by
  cases k with
  | zero => rfl
  | succ k =>
    exact parenExpr_carries_eq_of_perm hp a σ (Equiv.refl _)
      (ParenExpr.ofFinSucc (a ∘ σ)) (ParenExpr.ofFinSucc a) (by simp) (by simp)

/-- For prime `p`, the `(l + 1)`-fold base-`p` carry count of `n` equals the `p`-adic multiplicity
of `centralMultinomial l n`. -/
theorem mFoldCarries_eq_multiplicity_centralMultinomial {p : ℕ} (hp : p.Prime) (l n : ℕ) :
    mFoldCarries p (l + 1) n = multiplicity p (centralMultinomial l n) :=
  multinomialCarries_eq_multiplicity_multinomial hp (fun _ : Fin (l + 1) ↦ n)

/-- For prime `p`, the `(l + 1)`-fold base-`p` carry count of `n` equals
`padicValNat p (centralMultinomial l n)`. -/
theorem mFoldCarries_eq_padicValNat_centralMultinomial {p : ℕ} (hp : p.Prime) (l n : ℕ) :
    mFoldCarries p (l + 1) n = padicValNat p (centralMultinomial l n) := by
  rw [Nat.padicValNat_def, mFoldCarries_eq_multiplicity_centralMultinomial hp l n]

private lemma const_multinomial_mul_factorial_pow (m N : ℕ) :
    Nat.multinomial Finset.univ (fun _ : Fin m ↦ N) * N.factorial ^ m = (m * N).factorial := by
  have hspec := Nat.multinomial_spec (Finset.univ : Finset (Fin m)) (fun _ ↦ N)
  simp only [Finset.prod_const, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul] at hspec
  rwa [mul_comm] at hspec

private lemma multiplicity_prod_eq_sum {p : ℕ} (hp : p.Prime) {ι : Type*} (s : Finset ι)
    (f : ι → ℕ) (hf : ∀ i ∈ s, f i ≠ 0) :
    multiplicity p (∏ i ∈ s, f i) = ∑ i ∈ s, multiplicity p (f i) := by
  have : Fact p.Prime := ⟨hp⟩
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hxs ih =>
    have hx : f x ≠ 0 := hf x (Finset.mem_insert_self x s)
    have hs : ∀ i ∈ s, f i ≠ 0 := fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hprod : (∏ i ∈ s, f i) ≠ 0 := Finset.prod_ne_zero_iff.mpr hs
    rw [Finset.prod_insert hxs, Nat.multiplicity_mul hx hprod, Finset.sum_insert hxs, ih hs]

/-- Exact block-partition decomposition of `mFoldCarries`: partitioning `∑ r, c r` copies of `N`
into blocks of size `c r` yields the sum of intra-block carries plus the inter-block carries
`multinomialCarries p (fun r ↦ c r * N)`. -/
theorem mFoldCarries_sum_eq {p k : ℕ} (hp : p.Prime) (c : Fin k → ℕ) (N : ℕ) :
    mFoldCarries p (∑ r : Fin k, c r) N =
      multinomialCarries p (fun r : Fin k ↦ c r * N) + ∑ r : Fin k, mFoldCarries p (c r) N := by
  have : Fact p.Prime := ⟨hp⟩
  let Mtot := Nat.multinomial Finset.univ (fun _ : Fin (∑ r : Fin k, c r) ↦ N)
  let Mout := Nat.multinomial Finset.univ (fun r : Fin k ↦ c r * N)
  let Min : Fin k → ℕ := fun r ↦ Nat.multinomial Finset.univ (fun _ : Fin (c r) ↦ N)
  have hfac : Mtot = Mout * ∏ r : Fin k, Min r := by
    apply Nat.eq_of_mul_eq_mul_right (pow_pos (Nat.factorial_pos N) (∑ r : Fin k, c r))
    rw [const_multinomial_mul_factorial_pow (∑ r : Fin k, c r) N, Finset.sum_mul]
    have hout := Nat.multinomial_spec (Finset.univ : Finset (Fin k)) (fun r ↦ c r * N)
    rw [← hout, mul_comm (∏ r : Fin k, (c r * N).factorial) Mout, ← Finset.prod_pow_eq_pow_sum,
      mul_assoc, ← Finset.prod_mul_distrib]
    congr 1
    refine Finset.prod_congr rfl fun r _ ↦ (const_multinomial_mul_factorial_pow (c r) N).symm
  have hMout : Mout ≠ 0 := (Nat.multinomial_pos _ _).ne'
  have hMin : (∏ r : Fin k, Min r) ≠ 0 := (Finset.prod_pos fun _ _ ↦ Nat.multinomial_pos _ _).ne'
  rw [mFoldCarries_def, multinomialCarries_eq_multiplicity_multinomial hp,
    multinomialCarries_eq_multiplicity_multinomial hp]
  change multiplicity p Mtot = multiplicity p Mout + _
  rw [hfac, Nat.multiplicity_mul hMout hMin,
    multiplicity_prod_eq_sum hp Finset.univ Min (fun _ _ ↦ (Nat.multinomial_pos _ _).ne')]
  congr 1
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [mFoldCarries_def, multinomialCarries_eq_multiplicity_multinomial hp]

/-- Additive decomposition of `mFoldCarries` across `(m₁ + m₂)` copies of `N`. -/
theorem mFoldCarries_add {p : ℕ} (hp : p.Prime) (m₁ m₂ N : ℕ) :
    mFoldCarries p (m₁ + m₂) N =
      mFoldCarries p m₁ N + mFoldCarries p m₂ N + baseCarries p (m₁ * N) (m₂ * N) := by
  have h := mFoldCarries_sum_eq hp ![m₁, m₂] N
  have hfn : (fun r : Fin 2 ↦ ![m₁, m₂] r * N) = ![m₁ * N, m₂ * N] := by
    ext ⟨i, _⟩; match i with | 0 => rfl | 1 => rfl
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, hfn,
    multinomialCarries_two] at h
  omega

/-- Multiplicative grouping of `mFoldCarries`: adding `a * b` copies of `N` equals adding `b`
copies of `N` a total of `a` times and then adding the `a` resulting copies of `b * N`. -/
theorem mFoldCarries_mul {p : ℕ} (hp : p.Prime) (a b N : ℕ) :
    mFoldCarries p (a * b) N = mFoldCarries p a (b * N) + a * mFoldCarries p b N := by
  have h := mFoldCarries_sum_eq hp (fun _ : Fin a ↦ b) N
  simpa [Finset.sum_const, smul_eq_mul, mFoldCarries_def] using h

/-- Adding four copies of $7 = (111)_2$ in the binary parenthesization $((7 + 7) + (7 + 7))$ in
base $2$ produces $9$ carries. -/
theorem parenExpr_seven_four_carries :
    (ParenExpr.add (.add (.leaf 7) (.leaf 7)) (.add (.leaf 7) (.leaf 7))).carries 2 = 9 := by
  decide

end Papers.arxiv_2410_04857
