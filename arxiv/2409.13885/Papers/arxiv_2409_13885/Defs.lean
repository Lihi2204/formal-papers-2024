module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: D. Alfaya, L. A. Calvo, A. Martínez de
   Guinea, J. Rodrigo, A. Srinivasan, "Markoff $m$-triples with $k$-Fibonacci components",
   arXiv:2409.13885 (v1), https://arxiv.org/abs/2409.13885v1. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Algebra.LinearRecurrence.Lucas
public import PaperLib.NumberTheory.FibonacciPolynomial.Basic
public import PaperLib.NumberTheory.FibonacciPolynomial.Lucas
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import TauCeti.NumberTheory.Markoff.Basic

/-!
# Core Definitions for Markoff $m$-Triples with $k$-Fibonacci Components

This file defines the $k$-Fibonacci sequence $F_k(n)$, its real Binet constants
$(\alpha_k, \bar{\alpha}_k, D_k)$, the Markoff $m$-form $m_k(a, b, c)$ built directly on
`TauCeti.markoffForm`, ordered/minimal/non-minimal Markoff $m$-triples, and the analytic lower
bound constants $L_k$.

## Main declarations

* `kFib`: the $k$-Fibonacci sequence $F_k(0) = 0$, $F_k(1) = 1$,
  $F_k(n + 2) = k F_k(n + 1) + F_k(n)$, bridged to `Polynomial.fibonacciPoly` and
  `LinearRecurrence.lucasU`.
* `binetDisc`, `binetAlpha`, `binetBeta`: the discriminant $D_k = \sqrt{k^2 + 4}$ and
  characteristic roots $\alpha_k, \bar{\alpha}_k = (k \pm \sqrt{k^2 + 4}) / 2$.
* `markoffIndex`: $m_k(a, b, c) = \mathrm{TauCeti.markoffForm}\ ![F_k(a), F_k(b), F_k(c)]$.
* `IsOrderedMarkoffTriple`, `IsMinimalMarkoffTriple`, `IsNonMinimalMarkoffTriple`,
  `HasKFibComponents`: predicates characterizing ordered, minimal, and non-minimal Markoff
  $m$-triples with $k$-Fibonacci components.
* `constL`: the lower bound constants $L_2, L_3, L_k$ ($k \ge 4$).

## Source correspondence

* `main.tex`:
  * `\eqref{Markoffeq}`, `\eqref{Minimals}` (`IsOrderedMarkoffTriple`, `IsMinimalMarkoffTriple`,
    `IsNonMinimalMarkoffTriple`)
  * `\eqref{df:k_fibonacci}` (`kFib`)
  * `\eqref{eq:Binet}` (`binetDisc`, `binetAlpha`, `binetBeta`, `binet_formula`)
  * Section 3 (`markoffIndex`, `HasKFibComponents`)
  * `\label{lemma:KaramataBound}` (`constL`)

## Formalization Notes

* In `arXiv:2409.13885v1` (`main.tex` line 510), $L_3$ is printed with $\alpha_2^{-4}$ instead of
  $\alpha_3^{-4}$ (used in the proof at line 570). `constL 3` uses the corrected $\alpha_3^{-4}$
  expression from line 570; `constLThreePrinted` records the literal printed expression for the
  counterexample in `README.md#formalization-notes`.
-/

@[expose] public section

namespace Papers.arxiv_2409_13885

/-! ### The $k$-Fibonacci sequence -/

/-- The sequence of $k$-Fibonacci numbers $F_k(n)$, defined recursively by
$F_k(0) = 0$, $F_k(1) = 1$, and $F_k(n + 2) = k F_k(n + 1) + F_k(n)$. -/
def kFib (k : ℕ) : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | n + 2 => k * kFib k (n + 1) + kFib k n

/-- Unfolding equation for `kFib`. -/
theorem kFib_def (k n : ℕ) :
    kFib k n = match n with
      | 0 => 0
      | 1 => 1
      | n + 2 => k * kFib k (n + 1) + kFib k n := by
  rcases n with _ | _ | _ <;> rfl

/-- The zeroth $k$-Fibonacci number is `0`. -/
@[simp, grind =]
theorem kFib_zero (k : ℕ) : kFib k 0 = 0 := rfl

/-- The first $k$-Fibonacci number is `1`. -/
@[simp, grind =]
theorem kFib_one (k : ℕ) : kFib k 1 = 1 := rfl

/-- Three-term recurrence `F_k(n + 2) = k * F_k(n + 1) + F_k(n)`. -/
@[simp, grind =]
theorem kFib_add_two (k n : ℕ) : kFib k (n + 2) = k * kFib k (n + 1) + kFib k n := rfl

/-- Small value `F_k(2) = k`. -/
theorem kFib_two (k : ℕ) : kFib k 2 = k := by
  rw [show (2 : ℕ) = 0 + 2 from rfl, kFib_add_two, kFib_one, kFib_zero, mul_one, add_zero]

/-- Small value `F_k(3) = k ^ 2 + 1`. -/
theorem kFib_three (k : ℕ) : kFib k 3 = k ^ 2 + 1 := by
  rw [show (3 : ℕ) = 1 + 2 from rfl, kFib_add_two, kFib_two, kFib_one, sq]

/-- Small value `F_k(4) = k ^ 3 + 2 * k`. -/
theorem kFib_four (k : ℕ) : kFib k 4 = k ^ 3 + 2 * k := by
  rw [show (4 : ℕ) = 2 + 2 from rfl, kFib_add_two, kFib_three, kFib_two]
  ring

/-- `kFib k n` is the evaluation at `k` of the `n`-th Fibonacci polynomial
`Polynomial.fibonacciPoly ℕ n`. -/
theorem kFib_eq_eval_fibonacciPoly (k n : ℕ) :
    kFib k n = (Polynomial.fibonacciPoly ℕ n).eval k := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more n ih0 ih1 =>
    rw [kFib_add_two, Polynomial.fibonacciPoly_add_two, Polynomial.eval_add,
      (Polynomial.commute_X _).eq, Polynomial.eval_mul_X, ih1, ih0, mul_comm]

/-- Cast to `ℤ`, `kFib k n` agrees with the Lucas sequence
`LinearRecurrence.lucasU (k : ℤ) (-1) n`. -/
theorem natCast_kFib_eq_lucasU (k n : ℕ) :
    (kFib k n : ℤ) = LinearRecurrence.lucasU (k : ℤ) (-1) n := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more n ih0 ih1 =>
    rw [kFib_add_two, LinearRecurrence.lucasU_add_two, ← ih1, ← ih0]
    push_cast
    ring

/-- Cast to `ℝ`, `kFib k n` agrees with `LinearRecurrence.lucasU (k : ℝ) (-1) n`. -/
theorem realCast_kFib_eq_lucasU (k n : ℕ) :
    (kFib k n : ℝ) = LinearRecurrence.lucasU (k : ℝ) (-1) n := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more n ih0 ih1 =>
    rw [kFib_add_two, LinearRecurrence.lucasU_add_two, ← ih1, ← ih0]
    push_cast
    ring

/-- For `k = 2`, `kFib 2 n` coincides with `Nat.pell n`. -/
@[simp]
theorem kFib_two_eq_pell (n : ℕ) : kFib 2 n = Nat.pell n := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more n ih0 ih1 => simp [ih0, ih1]

/-- For `k ≥ 1` and `n ≥ 1`, `F_k(n) ≥ 1`. -/
theorem one_le_kFib {k n : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n) : 1 ≤ kFib k n := by
  rcases eq_or_lt_of_le hn with rfl | hn2
  · simp
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
    rw [kFib_add_two]
    have h1 : 1 ≤ kFib k (m + 1) := one_le_kFib hk (by omega)
    nlinarith

/-- For `k ≥ 1` and `n ≥ 1`, `0 < F_k(n)`. -/
theorem kFib_pos {k n : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n) : 0 < kFib k n :=
  one_le_kFib hk hn

/-- `kFib k n = 0` iff `n = 0` when `1 ≤ k`. -/
@[simp]
theorem kFib_eq_zero_iff {k n : ℕ} (hk : 1 ≤ k) : kFib k n = 0 ↔ n = 0 := by
  constructor
  · intro h
    by_contra hn
    exact absurd h (kFib_pos hk (Nat.pos_of_ne_zero hn)).ne'
  · rintro rfl
    rfl

/-- For `k ≥ 2`, `kFib k` is strictly monotone on `ℕ`. -/
theorem kFib_strictMono {k : ℕ} (hk : 2 ≤ k) : StrictMono (kFib k) := by
  refine strictMono_nat_of_lt_succ fun n ↦ ?_
  cases n with
  | zero => simp
  | succ m =>
    rw [kFib_add_two]
    have hpos : 0 < kFib k (m + 1) := kFib_pos (by omega) (by omega)
    nlinarith

/-- For `k ≥ 1`, `kFib k` is monotone on `ℕ`. -/
theorem kFib_mono {k : ℕ} (hk : 1 ≤ k) : Monotone (kFib k) := by
  refine monotone_nat_of_le_succ fun n ↦ ?_
  cases n with
  | zero => simp
  | succ m =>
    rw [kFib_add_two]
    have hpos : 0 < kFib k (m + 1) := kFib_pos hk (by omega)
    nlinarith

/-- For `k ≥ 2` and `1 ≤ a, b`, `F_k(a) ≤ F_k(b) ↔ a ≤ b`. -/
theorem kFib_le_kFib_iff {k a b : ℕ} (hk : 2 ≤ k) : kFib k a ≤ kFib k b ↔ a ≤ b :=
  (kFib_strictMono hk).le_iff_le

/-- For `k ≥ 2`, `F_k(a) = F_k(b) ↔ a = b`. -/
theorem kFib_inj {k a b : ℕ} (hk : 2 ≤ k) : kFib k a = kFib k b ↔ a = b :=
  (kFib_strictMono hk).injective.eq_iff

/-! ### Binet constants and Binet's formula -/

/-- The discriminant $D_k = \sqrt{k^2 + 4}$ of the characteristic polynomial $X^2 - k X - 1$. -/
noncomputable def binetDisc (k : ℕ) : ℝ :=
  Real.sqrt ((k : ℝ) ^ 2 + 4)

/-- Definitional unfolding of `binetDisc`. -/
theorem binetDisc_def (k : ℕ) : binetDisc k = Real.sqrt ((k : ℝ) ^ 2 + 4) := rfl

/-- The larger root $\alpha_k = (k + \sqrt{k^2 + 4}) / 2$ of $X^2 - k X - 1 = 0$. -/
noncomputable def binetAlpha (k : ℕ) : ℝ :=
  ((k : ℝ) + binetDisc k) / 2

/-- Definitional unfolding of `binetAlpha`. -/
theorem binetAlpha_def (k : ℕ) : binetAlpha k = ((k : ℝ) + binetDisc k) / 2 := rfl

/-- The conjugate root $\bar{\alpha}_k = (k - \sqrt{k^2 + 4}) / 2$ of $X^2 - k X - 1 = 0$. -/
noncomputable def binetBeta (k : ℕ) : ℝ :=
  ((k : ℝ) - binetDisc k) / 2

/-- $D_k^2 = k^2 + 4$. -/
theorem binetDisc_sq (k : ℕ) : binetDisc k ^ 2 = (k : ℝ) ^ 2 + 4 := by
  rw [binetDisc, Real.sq_sqrt (by positivity)]

/-- $D_k > 0$ for every $k \in \mathbb{N}$. -/
theorem binetDisc_pos (k : ℕ) : 0 < binetDisc k := by
  rw [binetDisc]
  exact Real.sqrt_pos.mpr (by positivity)

/-- $\alpha_k + \bar{\alpha}_k = k$. -/
theorem binetAlpha_add_binetBeta (k : ℕ) : binetAlpha k + binetBeta k = (k : ℝ) := by
  rw [binetAlpha, binetBeta]
  ring

/-- $\alpha_k - \bar{\alpha}_k = D_k$. -/
theorem binetAlpha_sub_binetBeta (k : ℕ) : binetAlpha k - binetBeta k = binetDisc k := by
  rw [binetAlpha, binetBeta]
  ring

/-- $\alpha_k \bar{\alpha}_k = -1$. -/
theorem binetAlpha_mul_binetBeta (k : ℕ) : binetAlpha k * binetBeta k = -1 := by
  rw [binetAlpha, binetBeta]
  have hsq := binetDisc_sq k
  nlinarith

/-- $\alpha_k > 1$ for every $k \ge 1$. -/
theorem one_lt_binetAlpha {k : ℕ} (hk : 1 ≤ k) : 1 < binetAlpha k := by
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk
  have hd : 1 < binetDisc k := by
    rw [binetDisc]
    refine Real.lt_sqrt_of_sq_lt ?_
    nlinarith
  rw [binetAlpha]
  linarith

/-- $\alpha_k > 0$ for every $k \in \mathbb{N}$. -/
theorem binetAlpha_pos (k : ℕ) : 0 < binetAlpha k := by
  have hd := binetDisc_pos k
  have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  rw [binetAlpha]
  linarith

/-- $\bar{\alpha}_k = -\alpha_k^{-1}$. -/
theorem binetBeta_eq_neg_inv (k : ℕ) : binetBeta k = -(binetAlpha k)⁻¹ := by
  have hα : binetAlpha k ≠ 0 := (binetAlpha_pos k).ne'
  have hmul := binetAlpha_mul_binetBeta k
  field_simp [hα] at hmul ⊢
  linarith

/-- Division-free Binet formula: $D_k F_k(n) = \alpha_k^n - \bar{\alpha}_k^n$. -/
theorem binetDisc_mul_kFib (k n : ℕ) :
    binetDisc k * (kFib k n : ℝ) = binetAlpha k ^ n - binetBeta k ^ n := by
  rw [realCast_kFib_eq_lucasU, ← binetAlpha_sub_binetBeta k]
  have h := LinearRecurrence.sub_mul_lucasU_eq_sub_pow (binetAlpha k) (binetBeta k) n
  rwa [binetAlpha_add_binetBeta k, binetAlpha_mul_binetBeta k] at h

/-- **Binet's formula** (`\eqref{eq:Binet}`): $F_k(n) = (\alpha_k^n - \bar{\alpha}_k^n) / D_k$. -/
theorem binet_formula (k n : ℕ) :
    (kFib k n : ℝ) = (binetAlpha k ^ n - binetBeta k ^ n) / binetDisc k := by
  rw [eq_div_iff (binetDisc_pos k).ne', mul_comm, binetDisc_mul_kFib]

/-! ### Markoff $m$-triples on `TauCeti.markoffForm` -/

/-- The Markoff form value $m_k(a, b, c) = F_k(a)^2 + F_k(b)^2 + F_k(c)^2 - 3 F_k(a) F_k(b) F_k(c)$
defined via `TauCeti.markoffForm`. -/
def markoffIndex (k a b c : ℕ) : ℤ :=
  TauCeti.markoffForm ![(kFib k a : ℤ), (kFib k b : ℤ), (kFib k c : ℤ)]

/-- Coordinate expansion of `markoffIndex`. -/
theorem markoffIndex_eq (k a b c : ℕ) :
    markoffIndex k a b c =
      (kFib k a : ℤ) ^ 2 + (kFib k b : ℤ) ^ 2 + (kFib k c : ℤ) ^ 2 -
        3 * (kFib k a : ℤ) * (kFib k b : ℤ) * (kFib k c : ℤ) := by
  rw [markoffIndex, TauCeti.markoffForm_eq]
  simp

/-- Symmetry of `markoffIndex` in its first two arguments. -/
theorem markoffIndex_swap (k a b c : ℕ) : markoffIndex k a b c = markoffIndex k b a c := by
  simp only [markoffIndex_eq]
  ring

/-- An ordered positive integer triple $x = (x_0, x_1, x_2)$ is a **Markoff $m$-triple** ($m > 0$)
when $0 < x_0 \le x_1 \le x_2$ and $x_0^2 + x_1^2 + x_2^2 = 3 x_0 x_1 x_2 + m$. -/
def IsOrderedMarkoffTriple (m : ℕ) (x : Fin 3 → ℕ) : Prop :=
  0 < m ∧ (∀ i, 0 < x i) ∧ x 0 ≤ x 1 ∧ x 1 ≤ x 2 ∧
    TauCeti.markoffForm (fun i ↦ (x i : ℤ)) = (m : ℤ)

/-- Unfolding lemma for `IsOrderedMarkoffTriple`. -/
theorem isOrderedMarkoffTriple_iff {m : ℕ} {x : Fin 3 → ℕ} :
    IsOrderedMarkoffTriple m x ↔
      0 < m ∧ (∀ i, 0 < x i) ∧ x 0 ≤ x 1 ∧ x 1 ≤ x 2 ∧
        (x 0 : ℤ) ^ 2 + (x 1 : ℤ) ^ 2 + (x 2 : ℤ) ^ 2 =
          3 * (x 0 : ℤ) * (x 1 : ℤ) * (x 2 : ℤ) + (m : ℤ) := by
  rw [IsOrderedMarkoffTriple, TauCeti.markoffForm_eq, sub_eq_iff_eq_add']

/-- An ordered Markoff $m$-triple $(x_0, x_1, x_2)$ is **minimal** when $x_2 \ge 3 x_0 x_1$. -/
def IsMinimalMarkoffTriple (m : ℕ) (x : Fin 3 → ℕ) : Prop :=
  IsOrderedMarkoffTriple m x ∧ 3 * x 0 * x 1 ≤ x 2

/-- An ordered Markoff $m$-triple $(x_0, x_1, x_2)$ is **non-minimal** when $x_2 < 3 x_0 x_1$. -/
def IsNonMinimalMarkoffTriple (m : ℕ) (x : Fin 3 → ℕ) : Prop :=
  IsOrderedMarkoffTriple m x ∧ x 2 < 3 * x 0 * x 1

/-- A triple $x : \mathrm{Fin}\ 3 \to \mathbb{N}$ has **$k$-Fibonacci components** when
$x = (F_k(a), F_k(b), F_k(c))$ for some $a, b, c \in \mathbb{N}$. -/
def HasKFibComponents (k : ℕ) (x : Fin 3 → ℕ) : Prop :=
  ∃ a b c : ℕ, x = ![kFib k a, kFib k b, kFib k c]

/-- For $k \ge 2$, an ordered triple with $k$-Fibonacci components is parametrized by
$1 \le a \le b \le c$ with $m_k(a, b, c) = m$. -/
theorem isOrderedMarkoffTriple_kFib_iff {k m a b c : ℕ} (hk : 2 ≤ k) :
    IsOrderedMarkoffTriple m ![kFib k a, kFib k b, kFib k c] ↔
      0 < m ∧ 1 ≤ a ∧ a ≤ b ∧ b ≤ c ∧ markoffIndex k a b c = (m : ℤ) := by
  rw [IsOrderedMarkoffTriple, markoffIndex]
  constructor
  · rintro ⟨hm, hpos, hab, hbc, hform⟩
    have ha0 : a ≠ 0 := fun h ↦ by simpa [h] using hpos 0
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hab hbc
    have hab' := (kFib_le_kFib_iff hk).mp hab
    have hbc' := (kFib_le_kFib_iff hk).mp hbc
    have hvec : (fun i : Fin 3 ↦ ((![kFib k a, kFib k b, kFib k c] i : ℕ) : ℤ)) =
        ![(kFib k a : ℤ), (kFib k b : ℤ), (kFib k c : ℤ)] := by
      ext i; fin_cases i <;> rfl
    exact ⟨hm, Nat.pos_of_ne_zero ha0, hab', hbc', hvec ▸ hform⟩
  · rintro ⟨hm, ha, hab, hbc, hform⟩
    have hvec : (fun i : Fin 3 ↦ ((![kFib k a, kFib k b, kFib k c] i : ℕ) : ℤ)) =
        ![(kFib k a : ℤ), (kFib k b : ℤ), (kFib k c : ℤ)] := by
      ext i; fin_cases i <;> rfl
    refine ⟨hm, fun i ↦ ?_, ?_, ?_, hvec.symm ▸ hform⟩
    · fin_cases i <;> simp [kFib_pos (by omega : 1 ≤ k), ha, show 1 ≤ b by omega,
        show 1 ≤ c by omega]
    · simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      exact (kFib_le_kFib_iff hk).mpr hab
    · simp only [Matrix.cons_val_one]
      exact (kFib_le_kFib_iff hk).mpr hbc

/-! ### Lower-bound constants $L_k$ -/

/-- The lower-bound constant $L_k$ in Lemma `\ref{lemma:KaramataBound}` (with the corrected
$\alpha_3^{-4}$ term at $k = 3$ from line 570 of `main.tex`). -/
noncomputable def constL (k : ℕ) : ℝ :=
  if k = 2 then
    (1 - 3 / binetDisc 2 * (binetAlpha 2)⁻¹) +
      2 * (1 - 3 / binetDisc 2 * binetAlpha 2) * (binetAlpha 2) ^ (-4 : ℤ) -
      (6 + 3 / binetDisc 2 * binetAlpha 2 + 9 / binetDisc 2) * (binetAlpha 2) ^ (-6 : ℤ)
  else if k = 3 then
    (1 - 3 / binetDisc 3) * (1 + 2 * (binetAlpha 3) ^ (-2 : ℤ)) -
      (6 + 12 / binetDisc 3) * (binetAlpha 3) ^ (-4 : ℤ)
  else
    1 - 3 / binetDisc k

/-- Explicit formula for `constL 2`. -/
theorem constL_two :
    constL 2 =
      (1 - 3 / binetDisc 2 * (binetAlpha 2)⁻¹) +
        2 * (1 - 3 / binetDisc 2 * binetAlpha 2) * (binetAlpha 2) ^ (-4 : ℤ) -
        (6 + 3 / binetDisc 2 * binetAlpha 2 + 9 / binetDisc 2) * (binetAlpha 2) ^ (-6 : ℤ) := by
  simp [constL]

/-- Explicit formula for `constL 3`. -/
theorem constL_three :
    constL 3 =
      (1 - 3 / binetDisc 3) * (1 + 2 * (binetAlpha 3) ^ (-2 : ℤ)) -
        (6 + 12 / binetDisc 3) * (binetAlpha 3) ^ (-4 : ℤ) := by
  simp [constL]

/-- Explicit formula for `constL k` when `k ≥ 4`. -/
theorem constL_of_four_le {k : ℕ} (hk : 4 ≤ k) :
    constL k = 1 - 3 / binetDisc k := by
  have h2 : k ≠ 2 := by omega
  have h3 : k ≠ 3 := by omega
  simp [constL, h2, h3]

/-- The literal expression printed for $L_3$ at line 510 of `arXiv:2409.13885v1` (with
$\alpha_2^{-4}$ instead of $\alpha_3^{-4}$), recorded for the counterexample in
`README.md#formalization-notes`. -/
noncomputable def constLThreePrinted : ℝ :=
  (1 - 3 / binetDisc 3) * (1 + 2 * (binetAlpha 3) ^ (-2 : ℤ)) -
    (6 + 12 / binetDisc 3) * (binetAlpha 2) ^ (-4 : ℤ)

/-- Definitional unfolding of `constLThreePrinted`. -/
theorem constLThreePrinted_def :
    constLThreePrinted =
      (1 - 3 / binetDisc 3) * (1 + 2 * (binetAlpha 3) ^ (-2 : ℤ)) -
        (6 + 12 / binetDisc 3) * (binetAlpha 2) ^ (-4 : ℤ) := rfl

end Papers.arxiv_2409_13885
