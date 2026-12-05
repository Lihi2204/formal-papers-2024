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

public import Mathlib.Analysis.Fourier.ZMod

import Mathlib.Data.Fin.Rev
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Parity
import TauCeti.Data.ZMod.Count
import TauCeti.Data.ZMod.FinEquiv

/-!
# Preliminaries for Restricted Linear Congruences and Discrete Fourier Transform

This module develops the foundational infrastructure in Lean with standard axioms for counting
restricted solutions of linear congruences modulo $n$ and discrete Fourier transforms of periodic
arithmetic functions.

## Main declarations

* `Papers.«arxiv-2403.01923».expChar`: additive exponential $e(x) = e^{2\pi i x}$.
* `Papers.«arxiv-2403.01923».IsLinearCongruenceSol`,
  `Papers.«arxiv-2403.01923».linearCongruenceCount`, `Papers.«arxiv-2403.01923».coeffModGcd`,
  `Papers.«arxiv-2403.01923».exists_isLinearCongruenceSol_iff`,
  `Papers.«arxiv-2403.01923».linearCongruenceCount_of_dvd`: unrestricted linear congruences and
  Lehmer's solvability and counting theorem.
* `Papers.«arxiv-2403.01923».squareChar`, `Papers.«arxiv-2403.01923».squareSolutionCount`,
  `Papers.«arxiv-2403.01923».strictOrderedSolutionCount`,
  `Papers.«arxiv-2403.01923».subsetSumCount`, `Papers.«arxiv-2403.01923».blockOrderedSolutionCount`,
  `Papers.«arxiv-2403.01923».flatBlockOrderedSolutionCount`,
  `Papers.«arxiv-2403.01923».distinctSolutionCount`: restricted congruence solution counts,
  powerset-card subset-sum correspondence, flat block congruence equivalence, and discrete Fourier
  factorization.
* `Papers.«arxiv-2403.01923».IsPeriodicArith`, `Papers.«arxiv-2403.01923».arithDFT`,
  `Papers.«arxiv-2403.01923».arithFourierInv`: periodic arithmetic functions and Fourier inversion.
-/

@[expose] public section

namespace Papers.arxiv_2403_01923

open Finset

/-! ### Section 1: Additive Exponential -/

/-- Additive complex exponential $e(x) = \exp(2\pi i x)$ for $x \in \mathbb{R}$. -/
noncomputable def expChar (x : ℝ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * x)

/-- Definitional unfolding of `expChar`. -/
theorem expChar_def (x : ℝ) : expChar x = Complex.exp (2 * Real.pi * Complex.I * x) :=
  rfl

/-- Evaluation of `expChar` at $0$. -/
@[simp, grind =]
theorem expChar_zero : expChar 0 = 1 := by
  simp [expChar]

/-- Periodicity of `expChar` at integer arguments: $e(m) = 1$ for every $m \in \mathbb{Z}$. -/
@[simp, grind =]
theorem expChar_intCast (m : ℤ) : expChar (m : ℝ) = 1 := by
  rw [expChar, show (2 : ℂ) * Real.pi * Complex.I * ((m : ℝ) : ℂ) =
    (m : ℂ) * (2 * Real.pi * Complex.I) by push_cast; ring, Complex.exp_int_mul_two_pi_mul_I]

/-- Multiplicativity of `expChar` under real addition: $e(x + y) = e(x) e(y)$. -/
theorem expChar_add (x y : ℝ) : expChar (x + y) = expChar x * expChar y := by
  rw [expChar, expChar, expChar, ← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- Inversion of `expChar` under negation: $e(-x) = e(x)^{-1}$. -/
theorem expChar_neg (x : ℝ) : expChar (-x) = (expChar x)⁻¹ := by
  rw [expChar, expChar, ← Complex.exp_neg]
  congr 1
  push_cast
  ring

/-- Division rule for `expChar` under subtraction: $e(x - y) = e(x) / e(y)$. -/
theorem expChar_sub (x y : ℝ) : expChar (x - y) = expChar x / expChar y := by
  rw [sub_eq_add_neg, expChar_add, expChar_neg, div_eq_mul_inv]

/-- Unit complex norm of `expChar`: $\lVert e(x) \rVert = 1$ for every $x \in \mathbb{R}$. -/
@[simp, grind =]
theorem norm_expChar (x : ℝ) : ‖expChar x‖ = 1 := by
  rw [expChar, show (2 : ℂ) * Real.pi * Complex.I * (x : ℂ) =
    ((2 * Real.pi * x : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.norm_exp_ofReal_mul_I]

/-- Bridge between `expChar ((m : ℝ) / n)` and `ZMod.stdAddChar` for nonzero $n \in \mathbb{N}$. -/
theorem expChar_div_natCast_eq_stdAddChar {n : ℕ} [NeZero n] (m : ℤ) :
    expChar ((m : ℝ) / n) = ZMod.stdAddChar (m : ZMod n) := by
  rw [ZMod.stdAddChar_coe, expChar]
  congr 1
  push_cast
  ring

/-- Helper converting a sum over $\{1, \dots, n\} \subset \mathbb{Z}$ into a sum over `ZMod n`. -/
theorem sum_Icc_one_nat_eq_sum_zmod {M : Type*} [AddCommMonoid M] {n : ℕ} [NeZero n]
    (g : ZMod n → M) :
    ∑ m ∈ Finset.Icc (1 : ℤ) n, g (m : ZMod n) = ∑ x : ZMod n, g x := by
  calc
    ∑ m ∈ Finset.Icc (1 : ℤ) n, g (m : ZMod n)
        = ∑ r ∈ Finset.range n, g (((r : ℕ) + 1 : ℤ) : ZMod n) := by
      refine Finset.sum_nbij' (fun m ↦ (m - 1).toNat) (fun r ↦ (r : ℤ) + 1) ?_ ?_ ?_ ?_ ?_
      · intro m hm; rw [Finset.mem_Icc] at hm; rw [Finset.mem_range]; omega
      · intro r hr; rw [Finset.mem_range] at hr; rw [Finset.mem_Icc]; omega
      · intro m hm; rw [Finset.mem_Icc] at hm; omega
      · intro r _; omega
      · intro m hm; rw [Finset.mem_Icc] at hm; congr 2; omega
    _ = ∑ a : ZMod n, g (a + 1) := by
      rw [← ZMod.sum_val_eq_sum_range (fun r : ℕ ↦ g (((r : ℕ) + 1 : ℤ) : ZMod n))]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      congr 1; push_cast; rw [ZMod.natCast_zmod_val]
    _ = ∑ x : ZMod n, g x := Equiv.sum_comp (Equiv.addRight (1 : ZMod n)) g

/-- Orthogonality of `expChar` over $\{1, \dots, n\}$: for $n > 0$ and $b \in \mathbb{Z}$,
$\sum_{m=1}^n e(bm/n)$ equals $n$ if $n \mid b$ and $0$ otherwise. -/
theorem sum_Icc_expChar_div_eq_ite {n : ℕ} (hn : 0 < n) (b : ℤ) :
    ∑ m ∈ Finset.Icc (1 : ℤ) n, expChar ((b * m : ℝ) / n) =
      if (n : ℤ) ∣ b then (n : ℂ) else 0 := by
  have : NeZero n := ⟨hn.ne'⟩
  have hcongr : ∑ m ∈ Finset.Icc (1 : ℤ) n, expChar ((b * m : ℝ) / n) =
      ∑ m ∈ Finset.Icc (1 : ℤ) n, ZMod.stdAddChar ((m : ZMod n) * (b : ZMod n)) := by
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    have hbm : (b * m : ℝ) / n = ((b * m : ℤ) : ℝ) / n := by push_cast; rfl
    rw [hbm, expChar_div_natCast_eq_stdAddChar]
    congr 1; push_cast; ring
  rw [hcongr, sum_Icc_one_nat_eq_sum_zmod (fun x : ZMod n ↦ ZMod.stdAddChar (x * (b : ZMod n))),
    AddChar.sum_mulShift (b : ZMod n) (ZMod.isPrimitive_stdAddChar n), ZMod.card]
  by_cases hd : (n : ℤ) ∣ b
  · have hb0 : (b : ZMod n) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd b n).mpr hd
    rw [ite_eq_left hb0, ite_eq_left hd]
  · have hb0 : (b : ZMod n) ≠ 0 := mt (ZMod.intCast_zmod_eq_zero_iff_dvd b n).mp hd
    rw [ite_eq_right hb0, ite_eq_right hd, Nat.cast_zero]

/-! ### Section 2: Linear Congruences, Lehmer's Theorem, and Restricted Solution Counts -/

/-- Predicate asserting that $x \in (\mathbb{Z}/n\mathbb{Z})^k$ satisfies the linear congruence
$\sum_{i=1}^k a_i x_i \equiv b \pmod n$. -/
def IsLinearCongruenceSol {k n : ℕ} (a : Fin k → ℤ) (b : ℤ) (x : Fin k → ZMod n) : Prop :=
  ∑ i, (a i : ZMod n) * x i = (b : ZMod n)

/-- Definitional unfolding of `IsLinearCongruenceSol`. -/
@[simp, grind =]
theorem isLinearCongruenceSol_def {k n : ℕ} (a : Fin k → ℤ) (b : ℤ) (x : Fin k → ZMod n) :
    IsLinearCongruenceSol a b x ↔ ∑ i, (a i : ZMod n) * x i = (b : ZMod n) :=
  Iff.rfl

/-- Number of solutions $x \in (\mathbb{Z}/n\mathbb{Z})^k$ to
$\sum_{i=1}^k a_i x_i \equiv b \pmod n$, returning $0$ when $n = 0$. -/
noncomputable def linearCongruenceCount (n : ℕ) {k : ℕ} (b : ℤ) (a : Fin k → ℤ) : ℕ :=
  if hn : 0 < n then
    have : NeZero n := ⟨hn.ne'⟩
    Nat.card {x : Fin k → ZMod n // IsLinearCongruenceSol a b x}
  else 0

/-- Definitional unfolding of `linearCongruenceCount`. -/
theorem linearCongruenceCount_def (n : ℕ) {k : ℕ} (b : ℤ) (a : Fin k → ℤ) :
    linearCongruenceCount n b a =
      if hn : 0 < n then
        have : NeZero n := ⟨hn.ne'⟩
        Nat.card {x : Fin k → ZMod n // IsLinearCongruenceSol a b x}
      else 0 :=
  rfl

/-- At $n = 0$, `linearCongruenceCount 0 b a` vanishes. -/
@[simp, grind =]
theorem linearCongruenceCount_zero_left {k : ℕ} (b : ℤ) (a : Fin k → ℤ) :
    linearCongruenceCount 0 b a = 0 := by
  simp [linearCongruenceCount]

/-- Cardinality characterization of `linearCongruenceCount` under `[NeZero n]`. -/
@[simp, grind =]
theorem linearCongruenceCount_eq_card {n k : ℕ} [NeZero n] (b : ℤ) (a : Fin k → ℤ)
    [DecidablePred (IsLinearCongruenceSol (n := n) a b)] :
    linearCongruenceCount n b a = #{x : Fin k → ZMod n | IsLinearCongruenceSol a b x} := by
  rw [linearCongruenceCount, dite_eq_left (NeZero.pos n), Nat.card_eq_fintype_card,
    Fintype.card_subtype]

/-- Cardinality characterization of `linearCongruenceCount` for $n > 0$. -/
theorem linearCongruenceCount_eq_card_of_pos {n k : ℕ} (hn : 0 < n) (b : ℤ) (a : Fin k → ℤ)
    [DecidablePred (IsLinearCongruenceSol (n := n) a b)] :
    have : NeZero n := ⟨hn.ne'⟩
    linearCongruenceCount n b a = #{x : Fin k → ZMod n | IsLinearCongruenceSol a b x} := by
  have : NeZero n := ⟨hn.ne'⟩
  exact linearCongruenceCount_eq_card b a

/-- Joint greatest common divisor $\ell = \gcd(a_1, \dots, a_k, n)$ of the modulus $n$ and
coefficients $a_1, \dots, a_k$. -/
def coeffModGcd {k : ℕ} (n : ℕ) (a : Fin k → ℤ) : ℕ :=
  Finset.univ.fold Nat.gcd n (fun i ↦ (a i).natAbs)

/-- Definitional unfolding of `coeffModGcd`. -/
theorem coeffModGcd_def {k : ℕ} (n : ℕ) (a : Fin k → ℤ) :
    coeffModGcd n a = Finset.univ.fold Nat.gcd n (fun i ↦ (a i).natAbs) :=
  rfl

private lemma dvd_fold_gcd_iff {ι : Type*} (s : Finset ι) (n : ℕ) (f : ι → ℕ) (d : ℕ) :
    d ∣ s.fold Nat.gcd n f ↔ d ∣ n ∧ ∀ i ∈ s, d ∣ f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    rw [Finset.fold_insert hj, Nat.dvd_gcd_iff, ih]
    simp only [Finset.mem_insert, forall_eq_or_imp]
    tauto

/-- Universal divisibility property of `coeffModGcd`: $d \mid \gcd(a_1, \dots, a_k, n)$ iff
$d \mid n$ and $d \mid a_i$ for every $i$. -/
@[simp, grind =]
theorem dvd_coeffModGcd_iff {k : ℕ} (n : ℕ) (a : Fin k → ℤ) (d : ℕ) :
    d ∣ coeffModGcd n a ↔ d ∣ n ∧ ∀ i, (d : ℤ) ∣ a i := by
  rw [coeffModGcd_def, dvd_fold_gcd_iff]
  simp [Int.ofNat_dvd_left]

/-- `coeffModGcd n a` divides the modulus $n$. -/
theorem coeffModGcd_dvd_left {k : ℕ} (n : ℕ) (a : Fin k → ℤ) : coeffModGcd n a ∣ n :=
  ((dvd_coeffModGcd_iff n a (coeffModGcd n a)).mp (dvd_refl _)).1

/-- `coeffModGcd n a` divides every coefficient $a_i$. -/
theorem coeffModGcd_dvd_coeff {k : ℕ} (n : ℕ) (a : Fin k → ℤ) (i : Fin k) :
    (coeffModGcd n a : ℤ) ∣ a i :=
  ((dvd_coeffModGcd_iff n a (coeffModGcd n a)).mp (dvd_refl _)).2 i

/-- Positivity of `coeffModGcd n a` when $n > 0$. -/
theorem coeffModGcd_pos {k : ℕ} {n : ℕ} (hn : 0 < n) (a : Fin k → ℤ) : 0 < coeffModGcd n a :=
  Nat.pos_of_dvd_of_pos (coeffModGcd_dvd_left n a) hn

private lemma sum_Icc_linearCongruence_dft {n k : ℕ} [NeZero n] (b : ℤ) (a : Fin k → ℤ) :
    (n : ℂ) * (linearCongruenceCount n b a : ℂ) =
      ∑ m ∈ Finset.Icc (1 : ℤ) n,
        expChar (-(b * m : ℝ) / n) *
          ∏ i : Fin k, ∑ x : ZMod n, ZMod.stdAddChar (((a i * m : ℤ) : ZMod n) * x) := by
  classical
  have hn : 0 < n := NeZero.pos n
  rw [linearCongruenceCount_eq_card, Finset.card_filter, Nat.cast_sum, Finset.mul_sum]
  trans ∑ x : Fin k → ZMod n, ∑ m ∈ Finset.Icc (1 : ℤ) n,
      expChar (((((∑ i, a i * (x i).val) - b : ℤ) : ℝ) * (m : ℝ)) / n)
  · refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [sum_Icc_expChar_div_eq_ite hn ((∑ i, a i * (x i).val) - b)]
    have hdvd : ((n : ℤ) ∣ (∑ i, a i * (x i).val) - b) ↔ IsLinearCongruenceSol a b x := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, sub_eq_zero, Int.cast_sum]
      simp only [Int.cast_mul, Int.cast_natCast, ZMod.natCast_zmod_val, isLinearCongruenceSol_def]
    by_cases h : IsLinearCongruenceSol a b x
    · rw [ite_eq_left h, ite_eq_left (hdvd.mpr h), Nat.cast_one, mul_one]
    · rw [ite_eq_right h, ite_eq_right (mt hdvd.mp h), Nat.cast_zero, mul_zero]
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [Fintype.prod_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    have hsplit : ((((∑ i, a i * (x i).val) - b : ℤ) : ℝ) * (m : ℝ)) / n =
        -(b * m : ℝ) / n + ∑ i, ((a i * (x i).val * m : ℤ) : ℝ) / n := by
      push_cast
      rw [sub_mul, sub_div, Finset.sum_mul, Finset.sum_div, sub_eq_neg_add, neg_div]
    rw [hsplit, expChar_add]
    congr 1
    have hexp_sum : ∀ (s : Finset (Fin k)) (g : Fin k → ℝ),
        expChar (∑ i ∈ s, g i) = ∏ i ∈ s, expChar (g i) := by
      intro s g
      induction s using Finset.induction_on with
      | empty => simp
      | insert j s hj ih => rw [Finset.sum_insert hj, expChar_add, Finset.prod_insert hj, ih]
    rw [hexp_sum]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [expChar_div_natCast_eq_stdAddChar]
    congr 1; push_cast; rw [ZMod.natCast_zmod_val]; ring

private lemma dvd_mul_iff_coeffModGcd_dvd {n k : ℕ} [NeZero n] (a : Fin k → ℤ) (m : ℤ) :
    (∀ i : Fin k, (n : ℤ) ∣ a i * m) ↔ ((n / coeffModGcd n a : ℕ) : ℤ) ∣ m := by
  set ℓ := coeffModGcd n a
  have hℓ_dvd : ℓ ∣ n := coeffModGcd_dvd_left n a
  have hℓ_pos : 0 < ℓ := coeffModGcd_pos (NeZero.pos n) a
  set q := n / ℓ
  have hqℓ : ℓ * q = n := Nat.mul_div_cancel' hℓ_dvd
  constructor
  · intro hall
    have hmul : ∀ i : Fin k, n ∣ (a i).natAbs * m.natAbs := fun i ↦ by
      have hi := Int.natAbs_dvd_natAbs.mpr (hall i)
      rwa [Int.natAbs_natCast, Int.natAbs_mul] at hi
    have hfold : ∀ s : Finset (Fin k),
        n ∣ (s.fold Nat.gcd n (fun i ↦ (a i).natAbs)) * m.natAbs := by
      intro s
      classical
      induction s using Finset.induction_on with
      | empty => simp
      | insert j s hj ih =>
        rw [Finset.fold_insert hj, ← Nat.gcd_mul_right]
        exact Nat.dvd_gcd (hmul j) ih
    have hℓm : ℓ * q ∣ ℓ * m.natAbs := hqℓ ▸ hfold Finset.univ
    have hqm : q ∣ m.natAbs := (mul_dvd_mul_iff_left hℓ_pos.ne').mp hℓm
    exact Int.ofNat_dvd_left.mpr hqm
  · intro hqm i
    obtain ⟨u, hu⟩ := coeffModGcd_dvd_coeff n a i
    obtain ⟨v, hv⟩ := hqm
    refine ⟨u * v, ?_⟩
    calc a i * m = ((ℓ : ℤ) * u) * ((q : ℤ) * v) := by rw [hu, hv]
      _ = ((ℓ * q : ℕ) : ℤ) * (u * v) := by push_cast; ring
      _ = (n : ℤ) * (u * v) := by rw [hqℓ]

/-- **Lehmer's linear congruence counting formula** (divisible case): for $n > 0$, $k \ge 1$, and
$\ell = \gcd(a_1, \dots, a_k, n)$, if $\ell \mid b$, then the congruence
$\sum_{i=1}^k a_i x_i \equiv b \pmod n$ has exactly $\ell n^{k-1}$ solutions in
$(\mathbb{Z}/n\mathbb{Z})^k$. -/
theorem linearCongruenceCount_of_dvd {n k : ℕ} (hn : 0 < n) (hk : 1 ≤ k) {b : ℤ} {a : Fin k → ℤ}
    (hdvd : (coeffModGcd n a : ℤ) ∣ b) :
    linearCongruenceCount n b a = coeffModGcd n a * n ^ (k - 1) := by
  have : NeZero n := ⟨hn.ne'⟩
  set ℓ := coeffModGcd n a
  have hℓ_dvd : ℓ ∣ n := coeffModGcd_dvd_left n a
  have hℓ_pos : 0 < ℓ := coeffModGcd_pos hn a
  set q := n / ℓ
  have hℓq : ℓ * q = n := Nat.mul_div_cancel' hℓ_dvd
  have hq_pos : 0 < q := Nat.pos_of_ne_zero (right_ne_zero_of_mul (hℓq ▸ hn.ne'))
  have hdft := sum_Icc_linearCongruence_dft (n := n) b a
  have hinner : ∀ m : ℤ,
      (∏ i : Fin k, ∑ x : ZMod n, ZMod.stdAddChar (((a i * m : ℤ) : ZMod n) * x)) =
        if (q : ℤ) ∣ m then (n : ℂ) ^ k else 0 := by
    intro m
    have hfactor : ∀ i : Fin k,
        ∑ x : ZMod n, ZMod.stdAddChar (((a i * m : ℤ) : ZMod n) * x) =
          if (n : ℤ) ∣ a i * m then (n : ℂ) else 0 := fun i ↦ by
      have hcomm : ∑ x : ZMod n, ZMod.stdAddChar (((a i * m : ℤ) : ZMod n) * x) =
          ∑ x : ZMod n, ZMod.stdAddChar (x * ((a i * m : ℤ) : ZMod n)) :=
        Finset.sum_congr rfl fun x _ ↦ by rw [mul_comm]
      rw [hcomm, AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar n), ZMod.card]
      by_cases h0 : (n : ℤ) ∣ a i * m
      · rw [ite_eq_left ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr h0), ite_eq_left h0]
      · rw [ite_eq_right (mt (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h0), ite_eq_right h0,
          Nat.cast_zero]
    simp_rw [hfactor]
    by_cases hq_m : (q : ℤ) ∣ m
    · have hall := (dvd_mul_iff_coeffModGcd_dvd a m).mpr hq_m
      rw [ite_eq_left hq_m, Finset.prod_congr rfl fun i _ ↦ ite_eq_left (hall i),
        Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    · obtain ⟨i₀, hi₀⟩ : ∃ i : Fin k, ¬ (n : ℤ) ∣ a i * m := by
        by_contra! hall
        exact hq_m ((dvd_mul_iff_coeffModGcd_dvd a m).mp hall)
      rw [ite_eq_right hq_m]
      exact Finset.prod_eq_zero (Finset.mem_univ i₀) (ite_eq_right hi₀)
  simp_rw [hinner] at hdft
  have hsum_eval :
      ∑ m ∈ Finset.Icc (1 : ℤ) n,
        expChar (-(b * m : ℝ) / n) * (if (q : ℤ) ∣ m then (n : ℂ) ^ k else 0) =
      (ℓ : ℂ) * (n : ℂ) ^ k := by
    have hbij : ∑ t ∈ Finset.Icc (1 : ℤ) ℓ,
        expChar (-(b * (((q : ℤ) * t : ℤ) : ℝ)) / n) * (n : ℂ) ^ k =
        ∑ m ∈ (Finset.Icc (1 : ℤ) n).filter (fun m : ℤ ↦ (q : ℤ) ∣ m),
          expChar (-(b * m : ℝ) / n) * (n : ℂ) ^ k := by
      refine Finset.sum_nbij' (fun t ↦ (q : ℤ) * t) (fun m ↦ m / (q : ℤ)) ?_ ?_ ?_ ?_ ?_
      · intro t ht
        rw [Finset.mem_Icc] at ht
        rw [Finset.mem_filter, Finset.mem_Icc]
        refine ⟨⟨by nlinarith, ?_⟩, dvd_mul_right _ _⟩
        have h1 : (q : ℤ) * t ≤ (q : ℤ) * (ℓ : ℤ) := mul_le_mul_of_nonneg_left ht.2 (by positivity)
        have h2 : (q : ℤ) * (ℓ : ℤ) = (n : ℤ) := by exact_mod_cast (mul_comm q ℓ).trans hℓq
        linarith
      · intro m hm
        rw [Finset.mem_filter, Finset.mem_Icc] at hm
        obtain ⟨⟨hm1, hmn⟩, ⟨t, rfl⟩⟩ := hm
        rw [Finset.mem_Icc, Int.mul_ediv_cancel_left _ (by positivity)]
        have ht1 : 1 ≤ t := by nlinarith
        have htn : (q : ℤ) * t ≤ (q : ℤ) * (ℓ : ℤ) := by
          have : (q : ℤ) * (ℓ : ℤ) = (n : ℤ) := by exact_mod_cast (mul_comm q ℓ).trans hℓq
          linarith
        exact ⟨ht1, le_of_mul_le_mul_left htn (by positivity)⟩
      · intro t _; exact Int.mul_ediv_cancel_left t (by positivity)
      · intro m hm; exact Int.mul_ediv_cancel' (Finset.mem_filter.mp hm).2
      · intro _ _; rfl
    have hfilt : ∑ m ∈ Finset.Icc (1 : ℤ) n,
        expChar (-(b * m : ℝ) / n) * (if (q : ℤ) ∣ m then (n : ℂ) ^ k else 0) =
      ∑ m ∈ (Finset.Icc (1 : ℤ) n).filter (fun m : ℤ ↦ (q : ℤ) ∣ m),
        expChar (-(b * m : ℝ) / n) * (n : ℂ) ^ k := by
      rw [Finset.sum_filter]
      exact Finset.sum_congr rfl fun m _ ↦ by split_ifs <;> ring
    rw [hfilt, ← hbij]
    obtain ⟨c, rfl⟩ := hdvd
    have hterm : ∀ t ∈ Finset.Icc (1 : ℤ) ℓ,
        expChar (-((((ℓ : ℤ) * c : ℤ) : ℝ) * (((q : ℤ) * t : ℤ) : ℝ)) / n) * (n : ℂ) ^ k =
          (n : ℂ) ^ k := by
      intro t _
      have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
      have hnr : ((ℓ : ℝ) * (q : ℝ)) = (n : ℝ) := by exact_mod_cast hℓq
      have harg : -((((ℓ : ℤ) * c : ℤ) : ℝ) * (((q : ℤ) * t : ℤ) : ℝ)) / n =
          ((- (c * t) : ℤ) : ℝ) := by
        push_cast; field_simp; linear_combination - (c : ℝ) * (t : ℝ) * hnr
      rw [harg, expChar_intCast, one_mul]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Int.card_Icc,
      show ((ℓ : ℤ) + 1 - 1).toNat = ℓ by omega, nsmul_eq_mul]
  rw [hsum_eval] at hdft
  have hpow : (n : ℂ) ^ k = (n : ℂ) * (n : ℂ) ^ (k - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hk, pow_succ']
  rw [hpow, show (ℓ : ℂ) * ((n : ℂ) * (n : ℂ) ^ (k - 1)) =
    (n : ℂ) * ((ℓ * n ^ (k - 1) : ℕ) : ℂ) by push_cast; ring] at hdft
  have heqC := mul_left_cancel₀ (Nat.cast_ne_zero.mpr hn.ne') hdft
  exact_mod_cast heqC

/-- **Lehmer's linear congruence counting formula** (non-divisible case): for `[NeZero n]`, if
$\gcd(a_1, \dots, a_k, n) \nmid b$, then `linearCongruenceCount n b a = 0`. -/
theorem linearCongruenceCount_eq_zero_of_not_dvd {n k : ℕ} [NeZero n] {b : ℤ} {a : Fin k → ℤ}
    (hndvd : ¬ (coeffModGcd n a : ℤ) ∣ b) :
    linearCongruenceCount n b a = 0 := by
  classical
  rw [linearCongruenceCount_eq_card, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro x _ hx
  rw [isLinearCongruenceSol_def] at hx
  have hdvd_n : (n : ℤ) ∣ (∑ i, a i * (x i).val) - b := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, sub_eq_zero, Int.cast_sum]
    simpa only [Int.cast_mul, Int.cast_natCast, ZMod.natCast_zmod_val] using hx
  have hℓ_n : (coeffModGcd n a : ℤ) ∣ n := Int.natCast_dvd_natCast.mpr (coeffModGcd_dvd_left n a)
  have hℓ_sum : (coeffModGcd n a : ℤ) ∣ ∑ i, a i * (x i).val :=
    Finset.dvd_sum fun i _ ↦ dvd_mul_of_dvd_left (coeffModGcd_dvd_coeff n a i) _
  have hℓ_sub : (coeffModGcd n a : ℤ) ∣ (∑ i, a i * (x i).val) - b := hℓ_n.trans hdvd_n
  exact hndvd ((Int.dvd_iff_dvd_of_dvd_sub hℓ_sub).mp hℓ_sum)

/-- **Lehmer's solvability criterion**: for `[NeZero n]`, the linear congruence
$\sum_{i=1}^k a_i x_i \equiv b \pmod n$ has a solution $x \in (\mathbb{Z}/n\mathbb{Z})^k$ if and
only if $\gcd(a_1, \dots, a_k, n) \mid b$. -/
theorem exists_isLinearCongruenceSol_iff {n k : ℕ} [NeZero n] (a : Fin k → ℤ) (b : ℤ) :
    (∃ x : Fin k → ZMod n, IsLinearCongruenceSol a b x) ↔ (coeffModGcd n a : ℤ) ∣ b := by
  classical
  constructor
  · rintro ⟨x, hx⟩
    by_contra hndvd
    have h0 := linearCongruenceCount_eq_zero_of_not_dvd (n := n) hndvd
    rw [linearCongruenceCount_eq_card, Finset.card_eq_zero, Finset.filter_eq_empty_iff] at h0
    exact h0 (Finset.mem_univ x) hx
  · intro hdvd
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · have hℓ : coeffModGcd n a = n := by simp [coeffModGcd]
      rw [hℓ] at hdvd
      refine ⟨Fin.elim0, ?_⟩
      simp [IsLinearCongruenceSol, (ZMod.intCast_zmod_eq_zero_iff_dvd b n).mpr hdvd]
    · have hpos : 0 < linearCongruenceCount n b a := by
        rw [linearCongruenceCount_of_dvd (NeZero.pos n) hk hdvd]
        exact Nat.mul_pos (coeffModGcd_pos (NeZero.pos n) a) (pow_pos (NeZero.pos n) _)
      rw [linearCongruenceCount_eq_card, Finset.card_pos] at hpos
      obtain ⟨x, hx⟩ := hpos
      exact ⟨x, (Finset.mem_filter.mp hx).2⟩

/-- Complex indicator $\square_n(x) \in \mathbb{C}$ of squares in $\mathbb{Z}/n\mathbb{Z}$: $1$ if
`IsSquare x` and $0$ otherwise. -/
noncomputable def squareChar (n : ℕ) (x : ZMod n) : ℂ :=
  @ite ℂ (IsSquare x) (Classical.propDecidable _) 1 0

/-- Definitional unfolding of `squareChar`. -/
theorem squareChar_def (n : ℕ) (x : ZMod n) [Decidable (IsSquare x)] :
    squareChar n x = if IsSquare x then 1 else 0 := by
  unfold squareChar; congr!

/-- `squareChar n x = 1` when `x` is a square in `ZMod n`. -/
@[simp, grind =]
theorem squareChar_of_isSquare {n : ℕ} {x : ZMod n} (h : IsSquare x) : squareChar n x = 1 := by
  classical
  rw [squareChar_def, ite_eq_left h]

/-- `squareChar n x = 0` when `x` is not a square in `ZMod n`. -/
@[simp, grind =]
theorem squareChar_of_not_isSquare {n : ℕ} {x : ZMod n} (h : ¬ IsSquare x) :
    squareChar n x = 0 := by
  classical
  rw [squareChar_def, ite_eq_right h]

/-- Number $S_n(b; a_1, \dots, a_k)$ of square solutions $x \in (\mathbb{Z}/n\mathbb{Z})^k$
(`∀ i, IsSquare (x i)` and $\sum_i a_i x_i \equiv b \pmod n$), returning $0$ at $n = 0$. -/
noncomputable def squareSolutionCount (n : ℕ) {k : ℕ} (b : ℤ) (a : Fin k → ℤ) : ℕ :=
  if hn : 0 < n then
    have : NeZero n := ⟨hn.ne'⟩
    Nat.card {x : Fin k → ZMod n // (∀ i, IsSquare (x i)) ∧ IsLinearCongruenceSol a b x}
  else 0

/-- Definitional unfolding of `squareSolutionCount`. -/
theorem squareSolutionCount_def (n : ℕ) {k : ℕ} (b : ℤ) (a : Fin k → ℤ) :
    squareSolutionCount n b a =
      if hn : 0 < n then
        have : NeZero n := ⟨hn.ne'⟩
        Nat.card {x : Fin k → ZMod n // (∀ i, IsSquare (x i)) ∧ IsLinearCongruenceSol a b x}
      else 0 :=
  rfl

/-- At $n = 0$, `squareSolutionCount 0 b a = 0`. -/
@[simp, grind =]
theorem squareSolutionCount_zero_left {k : ℕ} (b : ℤ) (a : Fin k → ℤ) :
    squareSolutionCount 0 b a = 0 := by
  simp [squareSolutionCount]

/-- Cardinality characterization of `squareSolutionCount` under `[NeZero n]`. -/
@[simp, grind =]
theorem squareSolutionCount_eq_card {n k : ℕ} [NeZero n] (b : ℤ) (a : Fin k → ℤ)
    [DecidablePred (fun x : Fin k → ZMod n ↦
      (∀ i, IsSquare (x i)) ∧ IsLinearCongruenceSol a b x)] :
    squareSolutionCount n b a =
      #{x : Fin k → ZMod n | (∀ i, IsSquare (x i)) ∧ IsLinearCongruenceSol a b x} := by
  rw [squareSolutionCount, dite_eq_left (NeZero.pos n), Nat.card_eq_fintype_card,
    Fintype.card_subtype]

/-- Cardinality characterization of `squareSolutionCount` for $n > 0$. -/
theorem squareSolutionCount_eq_card_of_pos {n k : ℕ} (hn : 0 < n) (b : ℤ) (a : Fin k → ℤ)
    [DecidablePred (fun x : Fin k → ZMod n ↦
      (∀ i, IsSquare (x i)) ∧ IsLinearCongruenceSol a b x)] :
    have : NeZero n := ⟨hn.ne'⟩
    squareSolutionCount n b a =
      #{x : Fin k → ZMod n | (∀ i, IsSquare (x i)) ∧ IsLinearCongruenceSol a b x} := by
  have : NeZero n := ⟨hn.ne'⟩
  exact squareSolutionCount_eq_card b a

/-- At modulus $1$, $S_1(b; a_1, \dots, a_k) = 1$. -/
@[simp, grind =]
theorem squareSolutionCount_one_left {k : ℕ} (b : ℤ) (a : Fin k → ℤ) :
    squareSolutionCount 1 b a = 1 := by
  classical
  rw [squareSolutionCount_eq_card]
  have hcond : ∀ x : Fin k → ZMod 1, (∀ i, IsSquare (x i)) ∧ IsLinearCongruenceSol a b x :=
    fun _ ↦ ⟨fun _ ↦ ⟨0, Subsingleton.elim _ _⟩, Subsingleton.elim _ _⟩
  rw [Finset.filter_true_of_mem (fun x _ ↦ hcond x), Finset.card_univ, Fintype.card_fun,
    ZMod.card, one_pow]

/-- Number $N_n(k, a, b)$ of strictly decreasing solutions
$n - 1 \ge x_1 > x_2 > \dots > x_k \ge 0$ in $\mathbb{Z}/n\mathbb{Z}$ to
$\sum_{i=1}^k a x_i \equiv b \pmod n$, returning $0$ at $n = 0$. -/
noncomputable def strictOrderedSolutionCount (n k : ℕ) (a b : ℤ) : ℕ :=
  if hn : 0 < n then
    have : NeZero n := ⟨hn.ne'⟩
    Nat.card {x : Fin k → ZMod n //
      StrictAnti (fun i ↦ (x i).val) ∧ ∑ i, (a : ZMod n) * x i = (b : ZMod n)}
  else 0

/-- Definitional unfolding of `strictOrderedSolutionCount`. -/
theorem strictOrderedSolutionCount_def (n k : ℕ) (a b : ℤ) :
    strictOrderedSolutionCount n k a b =
      if hn : 0 < n then
        have : NeZero n := ⟨hn.ne'⟩
        Nat.card {x : Fin k → ZMod n //
          StrictAnti (fun i ↦ (x i).val) ∧ ∑ i, (a : ZMod n) * x i = (b : ZMod n)}
      else 0 :=
  rfl

/-- At $n = 0$, `strictOrderedSolutionCount 0 k a b = 0`. -/
@[simp, grind =]
theorem strictOrderedSolutionCount_zero_left (k : ℕ) (a b : ℤ) :
    strictOrderedSolutionCount 0 k a b = 0 := by
  simp [strictOrderedSolutionCount]

/-- Cardinality characterization of `strictOrderedSolutionCount` under `[NeZero n]`. -/
@[simp, grind =]
theorem strictOrderedSolutionCount_eq_card {n k : ℕ} [NeZero n] (a b : ℤ)
    [DecidablePred (fun x : Fin k → ZMod n ↦
      StrictAnti (fun i ↦ (x i).val) ∧ ∑ i, (a : ZMod n) * x i = (b : ZMod n))] :
    strictOrderedSolutionCount n k a b =
      #{x : Fin k → ZMod n |
        StrictAnti (fun i ↦ (x i).val) ∧ ∑ i, (a : ZMod n) * x i = (b : ZMod n)} := by
  rw [strictOrderedSolutionCount, dite_eq_left (NeZero.pos n), Nat.card_eq_fintype_card,
    Fintype.card_subtype]

/-- Cardinality characterization of `strictOrderedSolutionCount` for $n > 0$. -/
theorem strictOrderedSolutionCount_eq_card_of_pos {n : ℕ} (hn : 0 < n) (k : ℕ) (a b : ℤ)
    [DecidablePred (fun x : Fin k → ZMod n ↦
      StrictAnti (fun i ↦ (x i).val) ∧ ∑ i, (a : ZMod n) * x i = (b : ZMod n))] :
    have : NeZero n := ⟨hn.ne'⟩
    strictOrderedSolutionCount n k a b =
      #{x : Fin k → ZMod n |
        StrictAnti (fun i ↦ (x i).val) ∧ ∑ i, (a : ZMod n) * x i = (b : ZMod n)} := by
  have : NeZero n := ⟨hn.ne'⟩
  exact strictOrderedSolutionCount_eq_card a b

/-- `Fin n`-representative characterization of `strictOrderedSolutionCount` under `[NeZero n]`. -/
theorem strictOrderedSolutionCount_eq_card_fin {n k : ℕ} [NeZero n] (a b : ℤ) :
    strictOrderedSolutionCount n k a b =
      #{x : Fin k → Fin n |
        StrictAnti x ∧ ∑ i, (a : ZMod n) * ((x i : ℕ) : ZMod n) = (b : ZMod n)} := by
  classical
  rw [strictOrderedSolutionCount_eq_card]
  symm
  let e : (Fin k → Fin n) ≃ (Fin k → ZMod n) :=
    Equiv.arrowCongr (Equiv.refl (Fin k)) (ZMod.finEquiv n).toEquiv
  have he : ∀ (x : Fin k → Fin n) (i : Fin k), e x i = ((x i : ℕ) : ZMod n) :=
    fun x i ↦ ZMod.finEquiv_apply (x i)
  have he_symm : ∀ (y : Fin k → ZMod n) (i : Fin k), ((e.symm y i : Fin n) : ℕ) = (y i).val :=
    fun y i ↦ ZMod.finEquiv_symm_apply_val (y i)
  refine Finset.card_bij (fun x _ ↦ e x) ?_ (fun _ _ _ _ h ↦ e.injective h) ?_
  · intro x hx
    rw [Finset.mem_filter] at hx ⊢
    refine ⟨Finset.mem_univ _, ?_, ?_⟩
    · intro i j hij
      dsimp only
      rw [he, he, ZMod.val_natCast_of_lt (x i).isLt, ZMod.val_natCast_of_lt (x j).isLt]
      exact hx.2.1 hij
    · simp_rw [he]
      exact hx.2.2
  · intro y hy
    rw [Finset.mem_filter] at hy
    refine ⟨e.symm y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩, e.apply_symm_apply y⟩
    · intro i j hij
      rw [← Fin.val_fin_lt, he_symm, he_symm]
      exact hy.2.1 hij
    · simp_rw [he_symm, ZMod.natCast_zmod_val]
      exact hy.2.2

/-- Order-sorting bijection identifying `strictOrderedSolutionCount` with $k$-element subsets of
`ZMod n` satisfying $\sum_{z \in S} a z = b$. -/
theorem strictOrderedSolutionCount_eq_card_powersetCard {n k : ℕ} [NeZero n] (a b : ℤ) :
    strictOrderedSolutionCount n k a b =
      #{S ∈ (Finset.univ : Finset (ZMod n)).powersetCard k |
        ∑ z ∈ S, (a : ZMod n) * z = (b : ZMod n)} := by
  classical
  rw [strictOrderedSolutionCount_eq_card_fin]
  let fwd : (Fin k → Fin n) → Finset (ZMod n) :=
    fun x ↦ Finset.univ.image (fun i : Fin k ↦ ((x i : ℕ) : ZMod n))
  let bwd : Finset (ZMod n) → (Fin k → Fin n) :=
    fun S ↦ if hS : (S.image (ZMod.finEquiv n).symm).card = k then
      fun i : Fin k ↦ (S.image (ZMod.finEquiv n).symm).orderEmbOfFin hS i.rev
    else fun _ ↦ ⟨0, NeZero.pos n⟩
  refine Finset.card_nbij' fwd bwd ?_ ?_ ?_ ?_
  · intro x hx
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_powersetCard, Finset.subset_univ, fwd] at hx ⊢
    have hinj : Function.Injective (fun i : Fin k ↦ ((x i : ℕ) : ZMod n)) := by
      intro i j hij
      have hval : (x i : ℕ) = (x j : ℕ) := by
        simpa [ZMod.val_natCast_of_lt (x i).isLt, ZMod.val_natCast_of_lt (x j).isLt] using
          congrArg ZMod.val hij
      exact hx.1.injective (Fin.ext hval)
    rw [Finset.card_image_of_injective _ hinj, Finset.card_fin,
      Finset.sum_image (fun _ _ _ _ h ↦ hinj h)]
    exact ⟨rfl, hx.2⟩
  · intro S hS
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ,
      true_and, Finset.mem_univ] at hS ⊢
    have hcard : (S.image (ZMod.finEquiv n).symm).card = k := by
      rw [Finset.card_image_of_injective _ (ZMod.finEquiv n).symm.injective, hS.1]
    have hbwd : bwd S = fun i : Fin k ↦
        (S.image (ZMod.finEquiv n).symm).orderEmbOfFin hcard i.rev :=
      dite_eq_left hcard
    rw [hbwd]
    set T := S.image (ZMod.finEquiv n).symm
    refine ⟨fun i j hij ↦ (T.orderEmbOfFin hcard).strictMono (Fin.rev_lt_rev.mpr hij), ?_⟩
    have hrev : ∑ i : Fin k, (a : ZMod n) * (((T.orderEmbOfFin hcard i.rev : Fin n) : ℕ) : ZMod n)
        = ∑ i : Fin k, (a : ZMod n) * (((T.orderEmbOfFin hcard i : Fin n) : ℕ) : ZMod n) :=
      Equiv.sum_comp Fin.revPerm
        (fun i : Fin k ↦ (a : ZMod n) * (((T.orderEmbOfFin hcard i : Fin n) : ℕ) : ZMod n))
    rw [hrev]
    have himg : T.image (fun y : Fin n ↦ ((y : ℕ) : ZMod n)) = S := by
      ext z
      simp only [T, Finset.mem_image]
      constructor
      · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩
        rwa [ZMod.finEquiv_symm_apply_val, ZMod.natCast_zmod_val]
      · intro hz
        exact ⟨(ZMod.finEquiv n).symm z, ⟨z, hz, rfl⟩, by simp⟩
    have hsumT : ∑ i : Fin k, (a : ZMod n) * (((T.orderEmbOfFin hcard i : Fin n) : ℕ) : ZMod n) =
        ∑ y ∈ T, (a : ZMod n) * ((y : ℕ) : ZMod n) := by
      conv_rhs => rw [← Finset.image_orderEmbOfFin_univ T hcard]
      rw [Finset.sum_image fun _ _ _ _ h ↦ (T.orderEmbOfFin hcard).injective h]
    rw [hsumT]
    rw [← himg, Finset.sum_image (fun y₁ _ y₂ _ h ↦ by
      apply Fin.ext
      simpa [ZMod.val_natCast_of_lt y₁.isLt, ZMod.val_natCast_of_lt y₂.isLt] using
        congrArg ZMod.val h)] at hS
    exact hS.2
  · intro x hx
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hx
    have hT_eq : ((fwd x).image (ZMod.finEquiv n).symm) = Finset.univ.image x := by
      ext y
      simp only [fwd, Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
        exact ⟨i, Fin.ext (by simp [ZMod.val_natCast_of_lt (x i).isLt])⟩
      · rintro ⟨i, rfl⟩
        exact ⟨((x i : ℕ) : ZMod n), ⟨i, rfl⟩,
          Fin.ext (by simp [ZMod.val_natCast_of_lt (x i).isLt])⟩
    have hcard : ((fwd x).image (ZMod.finEquiv n).symm).card = k := by
      rw [hT_eq, Finset.card_image_of_injective _ hx.1.injective, Finset.card_fin]
    have hbwd : bwd (fwd x) = fun i : Fin k ↦
        ((fwd x).image (ZMod.finEquiv n).symm).orderEmbOfFin hcard i.rev :=
      dite_eq_left hcard
    rw [hbwd]
    have hmono : StrictMono (fun i : Fin k ↦ x i.rev) := fun i j hij ↦
      hx.1 (Fin.rev_lt_rev.mpr hij)
    have hmem : ∀ i : Fin k, x i.rev ∈ (fwd x).image (ZMod.finEquiv n).symm := fun i ↦ by
      rw [hT_eq]; exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
    have huniq := Finset.orderEmbOfFin_unique hcard hmem hmono
    funext i
    have hi := congrFun huniq i.rev
    simpa [Fin.rev_rev] using hi.symm
  · intro S hS
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_powersetCard] at hS
    have hcard : (S.image (ZMod.finEquiv n).symm).card = k := by
      rw [Finset.card_image_of_injective _ (ZMod.finEquiv n).symm.injective, hS.1.2]
    have hbwd : bwd S = fun i : Fin k ↦
        (S.image (ZMod.finEquiv n).symm).orderEmbOfFin hcard i.rev :=
      dite_eq_left hcard
    dsimp only [fwd]
    rw [hbwd]
    set T := S.image (ZMod.finEquiv n).symm
    ext z
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i, rfl⟩
      have hmemT : T.orderEmbOfFin hcard i.rev ∈ T := Finset.orderEmbOfFin_mem T hcard i.rev
      rcases Finset.mem_image.mp hmemT with ⟨w, hw, hweq⟩
      rwa [← hweq, ZMod.finEquiv_symm_apply_val, ZMod.natCast_zmod_val]
    · intro hz
      have hmemT : (ZMod.finEquiv n).symm z ∈ T := Finset.mem_image_of_mem _ hz
      have hmemImg : (ZMod.finEquiv n).symm z ∈ Finset.univ.image (T.orderEmbOfFin hcard) := by
        rwa [Finset.image_orderEmbOfFin_univ T hcard]
      rcases Finset.mem_image.mp hmemImg with ⟨j, _, hj⟩
      refine ⟨j.rev, ?_⟩
      rw [Fin.rev_rev, hj, ZMod.finEquiv_symm_apply_val, ZMod.natCast_zmod_val]

/-- Subset-sum count $N_D(k, b)$ of $k$-element subsets $S \subseteq D$ of an additive commutative
monoid satisfying $\sum_{x \in S} x = b$. -/
noncomputable def subsetSumCount {A : Type*} [AddCommMonoid A] (D : Finset A) (k : ℕ) (b : A) :
    ℕ :=
  Nat.card {S : Finset A // S ∈ D.powersetCard k ∧ ∑ x ∈ S, x = b}

/-- Definitional unfolding of `subsetSumCount`. -/
theorem subsetSumCount_def {A : Type*} [AddCommMonoid A] (D : Finset A) (k : ℕ) (b : A) :
    subsetSumCount D k b = Nat.card {S : Finset A // S ∈ D.powersetCard k ∧ ∑ x ∈ S, x = b} :=
  rfl

/-- Finset filter characterization of `subsetSumCount`. -/
theorem subsetSumCount_eq_card {A : Type*} [AddCommMonoid A] [DecidableEq A] (D : Finset A)
    (k : ℕ) (b : A) :
    subsetSumCount D k b = #{S ∈ D.powersetCard k | ∑ x ∈ S, x = b} := by
  rw [subsetSumCount, ← Fintype.card_coe ({S ∈ D.powersetCard k | ∑ x ∈ S, x = b}),
    ← Nat.card_eq_fintype_card]
  exact Nat.card_congr (Equiv.subtypeEquivRight fun S ↦ by simp)

/-- At $k = 0$, `subsetSumCount D 0 b` is $1$ if $b = 0$ and $0$ otherwise. -/
@[simp, grind =]
theorem subsetSumCount_zero {A : Type*} [AddCommMonoid A] [DecidableEq A] (D : Finset A) (b : A) :
    subsetSumCount D 0 b = if 0 = b then 1 else 0 := by
  rw [subsetSumCount_eq_card, Finset.powersetCard_zero, Finset.filter_singleton, Finset.sum_empty]
  split_ifs <;> simp

/-- For $a = 1$, $N_n(k, 1, b)$ equals the subset-sum count $N_{\mathbb{Z}/n\mathbb{Z}}(k, b)$. -/
theorem strictOrderedSolutionCount_one_eq_subsetSumCount {n k : ℕ} [NeZero n] (b : ℤ) :
    strictOrderedSolutionCount n k 1 b =
      subsetSumCount (Finset.univ : Finset (ZMod n)) k (b : ZMod n) := by
  rw [strictOrderedSolutionCount_eq_card_powersetCard, subsetSumCount_eq_card]
  simp

/-- Number $M_n(k_1, \dots, k_t, a_1, \dots, a_t, b)$ of blockwise non-increasing solutions
$x_{i, 1} \ge \dots \ge x_{i, k_i}$ in $\mathbb{Z}/n\mathbb{Z}$ to
$\sum_{i=1}^t a_i \sum_{j=1}^{k_i} x_{i, j} \equiv b \pmod n$, returning $0$ at $n = 0$. -/
noncomputable def blockOrderedSolutionCount (n : ℕ) {t : ℕ} (ks : Fin t → ℕ) (as : Fin t → ℤ)
    (b : ℤ) : ℕ :=
  if hn : 0 < n then
    have : NeZero n := ⟨hn.ne'⟩
    Nat.card {x : (i : Fin t) → Fin (ks i) → ZMod n //
      (∀ i, Antitone (fun j ↦ (x i j).val)) ∧
        ∑ i, (as i : ZMod n) * ∑ j, x i j = (b : ZMod n)}
  else 0

/-- Definitional unfolding of `blockOrderedSolutionCount`. -/
theorem blockOrderedSolutionCount_def (n : ℕ) {t : ℕ} (ks : Fin t → ℕ) (as : Fin t → ℤ) (b : ℤ) :
    blockOrderedSolutionCount n ks as b =
      if hn : 0 < n then
        have : NeZero n := ⟨hn.ne'⟩
        Nat.card {x : (i : Fin t) → Fin (ks i) → ZMod n //
          (∀ i, Antitone (fun j ↦ (x i j).val)) ∧
            ∑ i, (as i : ZMod n) * ∑ j, x i j = (b : ZMod n)}
      else 0 :=
  rfl

/-- At $n = 0$, `blockOrderedSolutionCount 0 ks as b = 0`. -/
@[simp, grind =]
theorem blockOrderedSolutionCount_zero_left {t : ℕ} (ks : Fin t → ℕ) (as : Fin t → ℤ) (b : ℤ) :
    blockOrderedSolutionCount 0 ks as b = 0 := by
  simp [blockOrderedSolutionCount]

/-- Cardinality characterization of `blockOrderedSolutionCount` under `[NeZero n]`. -/
@[simp, grind =]
theorem blockOrderedSolutionCount_eq_card {n t : ℕ} [NeZero n] (ks : Fin t → ℕ) (as : Fin t → ℤ)
    (b : ℤ) [DecidablePred (fun x : (i : Fin t) → Fin (ks i) → ZMod n ↦
      (∀ i, Antitone (fun j ↦ (x i j).val)) ∧
        ∑ i, (as i : ZMod n) * ∑ j, x i j = (b : ZMod n))] :
    blockOrderedSolutionCount n ks as b =
      #{x : (i : Fin t) → Fin (ks i) → ZMod n |
        (∀ i, Antitone (fun j ↦ (x i j).val)) ∧
          ∑ i, (as i : ZMod n) * ∑ j, x i j = (b : ZMod n)} := by
  rw [blockOrderedSolutionCount, dite_eq_left (NeZero.pos n), Nat.card_eq_fintype_card,
    Fintype.card_subtype]

/-- Cardinality characterization of `blockOrderedSolutionCount` for $n > 0$. -/
theorem blockOrderedSolutionCount_eq_card_of_pos {n t : ℕ} (hn : 0 < n) (ks : Fin t → ℕ)
    (as : Fin t → ℤ) (b : ℤ) [DecidablePred (fun x : (i : Fin t) → Fin (ks i) → ZMod n ↦
      (∀ i, Antitone (fun j ↦ (x i j).val)) ∧
        ∑ i, (as i : ZMod n) * ∑ j, x i j = (b : ZMod n))] :
    have : NeZero n := ⟨hn.ne'⟩
    blockOrderedSolutionCount n ks as b =
      #{x : (i : Fin t) → Fin (ks i) → ZMod n |
        (∀ i, Antitone (fun j ↦ (x i j).val)) ∧
          ∑ i, (as i : ZMod n) * ∑ j, x i j = (b : ZMod n)} := by
  have : NeZero n := ⟨hn.ne'⟩
  exact blockOrderedSolutionCount_eq_card ks as b

/-- Flat tuple formulation of `blockOrderedSolutionCount` on `y : Fin (∑ i, ks i) → ZMod n` via
`finSigmaFinEquiv` (built inductively from `finSumFinEquiv`) with block-constant coefficients
`as (finSigmaFinEquiv.symm idx).1`. -/
noncomputable def flatBlockOrderedSolutionCount (n : ℕ) {t : ℕ} (ks : Fin t → ℕ) (as : Fin t → ℤ)
    (b : ℤ) : ℕ :=
  if hn : 0 < n then
    have : NeZero n := ⟨hn.ne'⟩
    Nat.card {y : Fin (∑ i, ks i) → ZMod n //
      (∀ i : Fin t, Antitone (fun j : Fin (ks i) ↦ (y (finSigmaFinEquiv ⟨i, j⟩)).val)) ∧
        IsLinearCongruenceSol (fun idx ↦ as (finSigmaFinEquiv.symm idx).1) b y}
  else 0

/-- Definitional unfolding of `flatBlockOrderedSolutionCount`. -/
theorem flatBlockOrderedSolutionCount_def (n : ℕ) {t : ℕ} (ks : Fin t → ℕ) (as : Fin t → ℤ)
    (b : ℤ) :
    flatBlockOrderedSolutionCount n ks as b =
      if hn : 0 < n then
        have : NeZero n := ⟨hn.ne'⟩
        Nat.card {y : Fin (∑ i, ks i) → ZMod n //
          (∀ i : Fin t, Antitone (fun j : Fin (ks i) ↦ (y (finSigmaFinEquiv ⟨i, j⟩)).val)) ∧
            IsLinearCongruenceSol (fun idx ↦ as (finSigmaFinEquiv.symm idx).1) b y}
      else 0 :=
  rfl

/-- At $n = 0$, `flatBlockOrderedSolutionCount 0 ks as b = 0`. -/
@[simp, grind =]
theorem flatBlockOrderedSolutionCount_zero_left {t : ℕ} (ks : Fin t → ℕ) (as : Fin t → ℤ)
    (b : ℤ) :
    flatBlockOrderedSolutionCount 0 ks as b = 0 := by
  simp [flatBlockOrderedSolutionCount]

/-- Equivalence of the flat block-constant linear congruence count on `Fin (∑ i, ks i) → ZMod n`
and `blockOrderedSolutionCount`. -/
theorem flatBlockOrderedSolutionCount_eq_blockOrderedSolutionCount (n : ℕ) {t : ℕ}
    (ks : Fin t → ℕ) (as : Fin t → ℤ) (b : ℤ) :
    flatBlockOrderedSolutionCount n ks as b = blockOrderedSolutionCount n ks as b := by
  by_cases hn : 0 < n
  · have : NeZero n := ⟨hn.ne'⟩
    rw [flatBlockOrderedSolutionCount_def, blockOrderedSolutionCount_def, dite_eq_left hn,
      dite_eq_left hn]
    let e : (Fin (∑ i, ks i) → ZMod n) ≃ ((i : Fin t) → Fin (ks i) → ZMod n) :=
      (Equiv.arrowCongr finSigmaFinEquiv.symm (Equiv.refl (ZMod n))).trans
        (Equiv.piCurry fun _ _ ↦ ZMod n)
    refine Nat.card_congr ⟨fun y ↦ ⟨e y.1, y.2.1, ?_⟩, fun x ↦ ⟨e.symm x.1, ?_, ?_⟩,
      fun y ↦ Subtype.ext (e.symm_apply_apply y.1), fun x ↦ Subtype.ext (e.apply_symm_apply x.1)⟩
    · have hsum : ∑ i : Fin t, (as i : ZMod n) * ∑ j : Fin (ks i), y.1 (finSigmaFinEquiv ⟨i, j⟩) =
          ∑ idx : Fin (∑ i, ks i),
            (as (finSigmaFinEquiv.symm idx).1 : ZMod n) * y.1 idx := by
        rw [← finSigmaFinEquiv.sum_comp]
        simp [Fintype.sum_sigma, Finset.mul_sum]
      exact hsum.trans y.2.2
    · have hsymm : ∀ (i : Fin t) (j : Fin (ks i)),
          (e.symm x.1) (finSigmaFinEquiv ⟨i, j⟩) = x.1 i j := fun i j ↦ by
        change x.1 (finSigmaFinEquiv.symm (finSigmaFinEquiv ⟨i, j⟩)).1
          (finSigmaFinEquiv.symm (finSigmaFinEquiv ⟨i, j⟩)).2 = x.1 i j
        rw [Equiv.symm_apply_apply]
      simp_rw [hsymm]
      exact x.2.1
    · have hsymm : ∀ (i : Fin t) (j : Fin (ks i)),
          (e.symm x.1) (finSigmaFinEquiv ⟨i, j⟩) = x.1 i j := fun i j ↦ by
        change x.1 (finSigmaFinEquiv.symm (finSigmaFinEquiv ⟨i, j⟩)).1
          (finSigmaFinEquiv.symm (finSigmaFinEquiv ⟨i, j⟩)).2 = x.1 i j
        rw [Equiv.symm_apply_apply]
      rw [isLinearCongruenceSol_def, ← finSigmaFinEquiv.sum_comp]
      simp only [Equiv.symm_apply_apply, Fintype.sum_sigma]
      simp_rw [hsymm, ← Finset.mul_sum]
      exact x.2.2
  · rw [flatBlockOrderedSolutionCount_def, blockOrderedSolutionCount_def, dite_eq_right hn,
      dite_eq_right hn]

/-- Single-block `Fin n` characterization of `blockOrderedSolutionCount` for `[NeZero n]`. -/
theorem blockOrderedSolutionCount_single_eq_card_fin {n : ℕ} [NeZero n] (k : ℕ) (a b : ℤ) :
    blockOrderedSolutionCount n (fun _ : Fin 1 ↦ k) (fun _ : Fin 1 ↦ a) b =
      #{x : Fin k → Fin n |
        Antitone x ∧ ∑ j, (a : ZMod n) * ((x j : ℕ) : ZMod n) = (b : ZMod n)} := by
  classical
  rw [blockOrderedSolutionCount_eq_card]
  symm
  let e : (Fin k → Fin n) ≃ ((i : Fin 1) → Fin k → ZMod n) :=
    { toFun := fun x _ j ↦ ((x j : ℕ) : ZMod n)
      invFun := fun y j ↦ (ZMod.finEquiv n).symm (y 0 j)
      left_inv := fun x ↦ funext fun j ↦ Fin.ext (by
        rw [ZMod.finEquiv_symm_apply_val, ZMod.val_natCast_of_lt (x j).isLt])
      right_inv := fun y ↦ funext fun i ↦ funext fun j ↦ by
        dsimp only
        rw [Subsingleton.elim i 0, ZMod.finEquiv_symm_apply_val, ZMod.natCast_zmod_val] }
  refine Finset.card_bij (fun x _ ↦ e x) ?_ (fun _ _ _ _ h ↦ e.injective h) ?_
  · intro x hx
    rw [Finset.mem_filter] at hx ⊢
    refine ⟨Finset.mem_univ _, fun _ j₁ j₂ hj ↦ ?_, ?_⟩
    · dsimp [e]
      rw [ZMod.val_natCast_of_lt (x j₁).isLt, ZMod.val_natCast_of_lt (x j₂).isLt]
      exact hx.2.1 hj
    · dsimp [e]
      rw [Fin.sum_univ_one, Finset.mul_sum]
      exact hx.2.2
  · intro y hy
    rw [Finset.mem_filter] at hy
    refine ⟨e.symm y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩, e.apply_symm_apply y⟩
    · intro j₁ j₂ hj
      rw [← Fin.val_fin_le]
      dsimp [e]
      rw [ZMod.finEquiv_symm_apply_val, ZMod.finEquiv_symm_apply_val]
      exact hy.2.1 0 hj
    · dsimp [e]
      simp_rw [ZMod.finEquiv_symm_apply_val, ZMod.natCast_zmod_val, ← Finset.mul_sum]
      simpa [Fin.sum_univ_one] using hy.2.2

/-- Discrete Fourier transform factorization of `blockOrderedSolutionCount` over `ZMod n` into a
product of single-block antitone sums over `Fin n`. -/
theorem sum_blockOrderedSolutionCount_mul_stdAddChar {n t : ℕ} [NeZero n] (ks : Fin t → ℕ)
    (as : Fin t → ℤ) (m : ℤ) :
    ∑ b : ZMod n,
        (blockOrderedSolutionCount n ks as (b.val : ℤ) : ℂ) *
          ZMod.stdAddChar (b * (m : ZMod n)) =
      ∏ i : Fin t,
        ∑ x ∈ (Finset.univ : Finset (Fin (ks i) → Fin n)).filter Antitone,
          ∏ j : Fin (ks i), expChar ((as i * (x j).val * m : ℝ) / n) := by
  classical
  let eBlock : ((i : Fin t) → Fin (ks i) → Fin n) ≃ ((i : Fin t) → Fin (ks i) → ZMod n) :=
    { toFun := fun x i j ↦ ((x i j : ℕ) : ZMod n)
      invFun := fun y i j ↦ (ZMod.finEquiv n).symm (y i j)
      left_inv := fun x ↦ funext fun i ↦ funext fun j ↦ Fin.ext (by
        rw [ZMod.finEquiv_symm_apply_val, ZMod.val_natCast_of_lt (x i j).isLt])
      right_inv := fun y ↦ funext fun i ↦ funext fun j ↦ by
        dsimp only
        rw [ZMod.finEquiv_symm_apply_val, ZMod.natCast_zmod_val] }
  have hfiber : ∀ b : ZMod n,
      (blockOrderedSolutionCount n ks as (b.val : ℤ) : ℂ) =
        ∑ x ∈ (Finset.univ : Finset ((i : Fin t) → Fin (ks i) → Fin n)).filter
            (fun x ↦ ∀ i, Antitone (x i)),
          if (∑ i, (as i : ZMod n) * ∑ j, ((x i j : ℕ) : ZMod n)) = b then (1 : ℂ) else 0 := by
    intro b
    rw [blockOrderedSolutionCount_eq_card, Int.cast_natCast, ZMod.natCast_zmod_val]
    have hcard_eq :
        #{y : (i : Fin t) → Fin (ks i) → ZMod n |
            (∀ i, Antitone (fun j ↦ (y i j).val)) ∧ ∑ i, (as i : ZMod n) * ∑ j, y i j = b} =
        #{x : (i : Fin t) → Fin (ks i) → Fin n |
            (∀ i, Antitone (x i)) ∧ ∑ i, (as i : ZMod n) * ∑ j, ((x i j : ℕ) : ZMod n) = b} := by
      symm
      refine Finset.card_bij (fun x _ ↦ eBlock x) ?_ (fun _ _ _ _ h ↦ eBlock.injective h) ?_
      · intro x hx
        rw [Finset.mem_filter] at hx ⊢
        refine ⟨Finset.mem_univ _, fun i j₁ j₂ hj ↦ ?_, hx.2.2⟩
        dsimp [eBlock]
        rw [ZMod.val_natCast_of_lt (x i j₁).isLt, ZMod.val_natCast_of_lt (x i j₂).isLt]
        exact hx.2.1 i hj
      · intro y hy
        rw [Finset.mem_filter] at hy
        refine ⟨eBlock.symm y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i j₁ j₂ hj ↦ ?_, ?_⟩,
          eBlock.apply_symm_apply y⟩
        · rw [← Fin.val_fin_le]
          dsimp [eBlock]
          rw [ZMod.finEquiv_symm_apply_val, ZMod.finEquiv_symm_apply_val]
          exact hy.2.1 i hj
        · dsimp [eBlock]
          simp_rw [ZMod.finEquiv_symm_apply_val, ZMod.natCast_zmod_val]
          exact hy.2.2
    rw [hcard_eq, ← Finset.filter_filter, Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    split_ifs <;> simp
  calc
    ∑ b : ZMod n,
        (blockOrderedSolutionCount n ks as (b.val : ℤ) : ℂ) * ZMod.stdAddChar (b * (m : ZMod n))
        = ∑ x ∈ (Finset.univ : Finset ((i : Fin t) → Fin (ks i) → Fin n)).filter
            (fun x ↦ ∀ i, Antitone (x i)),
          ZMod.stdAddChar
            ((∑ i, (as i : ZMod n) * ∑ j, ((x i j : ℕ) : ZMod n)) * (m : ZMod n)) := by
      simp_rw [hfiber]
      conv_lhs =>
        arg 2; ext b; rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [Finset.sum_eq_single (∑ i, (as i : ZMod n) * ∑ j, ((x i j : ℕ) : ZMod n))]
      · rw [ite_eq_left rfl, one_mul]
      · intro b _ hb; rw [ite_eq_right hb.symm, zero_mul]
      · intro h; exact absurd (Finset.mem_univ _) h
    _ = ∏ i : Fin t,
        ∑ x ∈ (Finset.univ : Finset (Fin (ks i) → Fin n)).filter Antitone,
          ∏ j : Fin (ks i), expChar ((as i * (x j).val * m : ℝ) / n) := by
      rw [Finset.prod_univ_sum]
      have hset : (Finset.univ : Finset ((i : Fin t) → Fin (ks i) → Fin n)).filter
            (fun x ↦ ∀ i, Antitone (x i)) =
          Fintype.piFinset (fun i : Fin t ↦
            (Finset.univ : Finset (Fin (ks i) → Fin n)).filter Antitone) := by
        ext x; simp [Fintype.mem_piFinset]
      rw [hset]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      have hadd_prod : ∀ (m' : ℕ) (g : Fin m' → ZMod n),
          ZMod.stdAddChar (∑ a : Fin m', g a) = ∏ a : Fin m', ZMod.stdAddChar (g a) := by
        intro m' g
        induction m' with
        | zero => simp
        | succ m' ih =>
          rw [Fin.sum_univ_castSucc, AddChar.map_add_eq_mul, Fin.prod_univ_castSucc, ih]
      rw [Finset.sum_mul, hadd_prod t]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum, Finset.sum_mul, hadd_prod (ks i)]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      have hcast : ((as i : ℝ) * ((x i j).val : ℝ) * (m : ℝ)) / n =
          (((as i * ((x i j).val : ℤ) * m : ℤ) : ℝ) / n) := by push_cast; rfl
      rw [hcast, expChar_div_natCast_eq_stdAddChar]
      congr 1; push_cast; ring

/-- Number $D_n(b; a_1, \dots, a_k)$ of pairwise distinct solutions
$x \in (\mathbb{Z}/n\mathbb{Z})^k$ (`Function.Injective x` and $\sum_{i=1}^k a_i x_i \equiv b
\pmod n$), returning $0$ at $n = 0$. -/
noncomputable def distinctSolutionCount (n : ℕ) {k : ℕ} (b : ℤ) (a : Fin k → ℤ) : ℕ :=
  if hn : 0 < n then
    have : NeZero n := ⟨hn.ne'⟩
    Nat.card {x : Fin k → ZMod n // Function.Injective x ∧ IsLinearCongruenceSol a b x}
  else 0

/-- Definitional unfolding of `distinctSolutionCount`. -/
theorem distinctSolutionCount_def (n : ℕ) {k : ℕ} (b : ℤ) (a : Fin k → ℤ) :
    distinctSolutionCount n b a =
      if hn : 0 < n then
        have : NeZero n := ⟨hn.ne'⟩
        Nat.card {x : Fin k → ZMod n // Function.Injective x ∧ IsLinearCongruenceSol a b x}
      else 0 :=
  rfl

/-- At $n = 0$, `distinctSolutionCount 0 b a = 0`. -/
@[simp, grind =]
theorem distinctSolutionCount_zero_left {k : ℕ} (b : ℤ) (a : Fin k → ℤ) :
    distinctSolutionCount 0 b a = 0 := by
  simp [distinctSolutionCount]

/-- Cardinality characterization of `distinctSolutionCount` under `[NeZero n]`. -/
@[simp, grind =]
theorem distinctSolutionCount_eq_card {n k : ℕ} [NeZero n] (b : ℤ) (a : Fin k → ℤ)
    [DecidablePred (fun x : Fin k → ZMod n ↦
      Function.Injective x ∧ IsLinearCongruenceSol a b x)] :
    distinctSolutionCount n b a =
      #{x : Fin k → ZMod n | Function.Injective x ∧ IsLinearCongruenceSol a b x} := by
  rw [distinctSolutionCount, dite_eq_left (NeZero.pos n), Nat.card_eq_fintype_card,
    Fintype.card_subtype]

/-- Cardinality characterization of `distinctSolutionCount` for $n > 0$. -/
theorem distinctSolutionCount_eq_card_of_pos {n k : ℕ} (hn : 0 < n) (b : ℤ) (a : Fin k → ℤ)
    [DecidablePred (fun x : Fin k → ZMod n ↦
      Function.Injective x ∧ IsLinearCongruenceSol a b x)] :
    have : NeZero n := ⟨hn.ne'⟩
    distinctSolutionCount n b a =
      #{x : Fin k → ZMod n | Function.Injective x ∧ IsLinearCongruenceSol a b x} := by
  have : NeZero n := ⟨hn.ne'⟩
  exact distinctSolutionCount_eq_card b a

/-! ### Section 3.1: Periodic Arithmetic Functions and Discrete Fourier Transform -/

/-- Periodicity of an arithmetic function $f : \mathbb{Z} \to \mathbb{C}$ with period $n$:
$f(b + n) = f(b)$ for every $b \in \mathbb{Z}$. -/
def IsPeriodicArith (n : ℕ) (f : ℤ → ℂ) : Prop :=
  ∀ b : ℤ, f (b + n) = f b

/-- Definitional unfolding of `IsPeriodicArith`. -/
@[simp, grind =]
theorem isPeriodicArith_def (n : ℕ) (f : ℤ → ℂ) :
    IsPeriodicArith n f ↔ ∀ b : ℤ, f (b + n) = f b :=
  Iff.rfl

private lemma IsPeriodicArith.add_mul {n : ℕ} {f : ℤ → ℂ} (hf : IsPeriodicArith n f) (b q : ℤ) :
    f (b + q * n) = f b := by
  induction q using Int.induction_on with
  | zero => simp
  | succ k ih => rw [show b + ((k : ℤ) + 1) * n = (b + k * n) + n by ring, hf, ih]
  | pred k ih =>
    have hstep := hf (b + (-(k : ℤ) - 1) * n)
    rw [show b + (-(k : ℤ) - 1) * n + n = b + -(k : ℤ) * n by ring] at hstep
    exact hstep.symm.trans ih

private lemma IsPeriodicArith.congr_mod {n : ℕ} {f : ℤ → ℂ} (hf : IsPeriodicArith n f)
    {a b : ℤ} (hab : (a : ZMod n) = (b : ZMod n)) :
    f a = f b := by
  have hdvd : (n : ℤ) ∣ a - b := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, hab, sub_self]
  obtain ⟨q, hq⟩ := hdvd
  rw [show a = b + q * n by linarith, hf.add_mul]

/-- Discrete Fourier transform $\hat{f}(b) = \sum_{j=1}^n f(j) e(-bj/n)$ of an arithmetic function
modulo $n$. -/
noncomputable def arithDFT (n : ℕ) (f : ℤ → ℂ) (b : ℤ) : ℂ :=
  ∑ j ∈ Finset.Icc (1 : ℤ) n, f j * expChar (-(b * j : ℝ) / n)

/-- Definitional unfolding of `arithDFT`. -/
theorem arithDFT_def (n : ℕ) (f : ℤ → ℂ) (b : ℤ) :
    arithDFT n f b = ∑ j ∈ Finset.Icc (1 : ℤ) n, f j * expChar (-(b * j : ℝ) / n) :=
  rfl

/-- At $n = 0$, `arithDFT 0 f b = 0`. -/
@[simp, grind =]
theorem arithDFT_zero_left (f : ℤ → ℂ) (b : ℤ) : arithDFT 0 f b = 0 := by
  simp [arithDFT]

/-- **Inverse discrete Fourier transform** for $n$-periodic arithmetic functions: for $n > 0$ and
$f : \mathbb{Z} \to \mathbb{C}$ satisfying `IsPeriodicArith n f`,
$f(b) = \frac{1}{n} \sum_{j=1}^n \hat{f}(j) e(bj/n)$ for all $b \in \mathbb{Z}$. -/
theorem arithFourierInv {n : ℕ} (hn : 0 < n) {f : ℤ → ℂ} (hf : IsPeriodicArith n f) (b : ℤ) :
    f b = (1 / (n : ℂ)) *
      ∑ j ∈ Finset.Icc (1 : ℤ) n, arithDFT n f j * expChar ((b * j : ℝ) / n) := by
  have hnC : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  simp_rw [arithDFT_def, Finset.sum_mul]
  rw [Finset.sum_comm]
  have hinner : ∀ k ∈ Finset.Icc (1 : ℤ) n,
      (∑ j ∈ Finset.Icc (1 : ℤ) n,
        f k * expChar (-(j * k : ℝ) / n) * expChar ((b * j : ℝ) / n)) =
      if (n : ℤ) ∣ b - k then f k * (n : ℂ) else 0 := by
    intro k _
    have hmerge : ∀ j ∈ Finset.Icc (1 : ℤ) n,
        f k * expChar (-(j * k : ℝ) / n) * expChar ((b * j : ℝ) / n) =
        f k * expChar ((((b - k : ℤ) : ℝ) * (j : ℝ)) / n) := fun j _ ↦ by
      rw [mul_assoc, ← expChar_add]
      congr 2; push_cast; ring
    rw [Finset.sum_congr rfl hmerge, ← Finset.mul_sum, sum_Icc_expChar_div_eq_ite hn (b - k)]
    split_ifs <;> ring
  rw [Finset.sum_congr rfl hinner]
  set r : ℤ := b % (n : ℤ)
  set k₀ : ℤ := if r = 0 then (n : ℤ) else r
  have hr_nn : 0 ≤ r := Int.emod_nonneg b (by positivity)
  have hr_lt : r < n := Int.emod_lt_of_pos b (by positivity)
  have hk₀_mem : k₀ ∈ Finset.Icc (1 : ℤ) n := by
    rw [Finset.mem_Icc]; dsimp [k₀]; split_ifs <;> omega
  have hk₀_dvd : (n : ℤ) ∣ b - k₀ := by
    dsimp [k₀, r]
    split_ifs with hr0
    · obtain ⟨q, hq⟩ := Int.dvd_of_emod_eq_zero hr0
      exact ⟨q - 1, by linarith⟩
    · exact ⟨b / (n : ℤ), by have hmod := Int.emod_add_mul_ediv b n; linarith⟩
  rw [Finset.sum_eq_single k₀]
  · rw [ite_eq_left hk₀_dvd]
    have hfk₀ : f k₀ = f b := by
      refine (hf.congr_mod ?_).symm
      rw [← sub_eq_zero, ← Int.cast_sub, (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hk₀_dvd]
    rw [hfk₀]; field_simp
  · intro k hk hne
    rw [Finset.mem_Icc] at hk hk₀_mem
    refine ite_eq_right fun hdvd ↦ hne ?_
    have hk_dvd : (n : ℤ) ∣ k - k₀ := by
      simpa only [sub_sub_sub_cancel_left] using dvd_sub hk₀_dvd hdvd
    obtain ⟨q, hq⟩ := hk_dvd
    have hlt_abs : -(n : ℤ) < k - k₀ ∧ k - k₀ < (n : ℤ) := by omega
    have hq0 : q = 0 := by nlinarith
    rw [hq0, mul_zero] at hq
    omega
  · exact fun h ↦ absurd hk₀_mem h

end Papers.arxiv_2403_01923
