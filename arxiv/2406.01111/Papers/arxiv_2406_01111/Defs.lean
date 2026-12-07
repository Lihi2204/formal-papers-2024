module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tobias Hilgart, "On split families of Thue
   equations with linear recurrence sequences as factors", arXiv:2406.01111,
   https://arxiv.org/abs/2406.01111. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.LinearRecurrence
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.FieldTheory.Separable

import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Split Families of Thue Equations with Linear Recurrence Factors: Core Definitions

This module defines the parametrised split Thue forms
$f_n(x, y) = \prod_{i=1}^d (x - G_i(n)\, y) - y^d$, their univariate specializations
$f_n(X, 1)$, the trivial solution set
$\{(\pm 1, 0), \pm(G_1(n), 1), \dots, \pm(G_d(n), 1)\}$, the asymptotic $O$/$\Omega$/$\Theta$/$o$
notations used throughout the paper, the dominant-root and two-term simple linear recurrence
hypotheses, the bundled `SplitRecurrenceFamily` hypothesis structure, asymptotic separation
bounds for $G_i(n)$ and $G_i(n) - G_j(n)$, and a concrete non-degenerate degree-$4$ witness
instantiating `SplitRecurrenceFamily 4`.

## Main declarations

- `Papers.arxiv_2406_01111.thueSplitPoly`, `Papers.arxiv_2406_01111.thueSplitEval`,
  `Papers.arxiv_2406_01111.thueSplitUnivar`, `Papers.arxiv_2406_01111.trivialSolutions`:
  the bivariate homogeneous split Thue polynomial, its integer evaluation, its monic univariate
  specialization $f_n(X, 1) \in \mathbb{Z}[X]$, and the set of trivial solutions.
- `Papers.arxiv_2406_01111.IsBigOSeq`, `Papers.arxiv_2406_01111.IsBigOmegaSeq`,
  `Papers.arxiv_2406_01111.IsBigThetaSeq`, `Papers.arxiv_2406_01111.IsLittleOSeq`:
  Landau asymptotic notations for sequences $\mathbb{N} \to \mathbb{R}$.
- `Papers.arxiv_2406_01111.IsSimpleDominantRecurrence`,
  `Papers.arxiv_2406_01111.IsSimpleTwoTermRecurrence`,
  `Papers.arxiv_2406_01111.SplitRecurrenceFamily`:
  simple integer linear recurrence sequences satisfying the dominant-root and second-dominant-root
  conditions of the main theorem.
- `Papers.arxiv_2406_01111.SplitRecurrenceFamily.abs_G_isBigOmega`,
  `Papers.arxiv_2406_01111.SplitRecurrenceFamily.abs_G_sub_G_isBigOmega`,
  `Papers.arxiv_2406_01111.SplitRecurrenceFamily.eventually_injective_G`:
  asymptotic growth and pairwise separation bounds for the recurrence factors.
- `Papers.arxiv_2406_01111.exampleSplitRecurrenceFamily`:
  concrete non-degenerate degree-$4$ family $G_1(n) = 0$, $G_2(n) = 3^n$,
  $G_3(n) = 10^n + 1$, $G_4(n) = 10^n + 2^n$ witnessing joint consistency of all hypotheses.

## Source correspondence

- `main.tex` (Section 1, lines 82–179):
  `thueSplitPoly`, `thueSplitEval`, `thueSplitUnivar`, `trivialSolutions`, `IsBigOSeq`,
  `IsBigOmegaSeq`, `IsBigThetaSeq`, `IsLittleOSeq`, `IsSimpleDominantRecurrence`,
  `IsSimpleTwoTermRecurrence`, `SplitRecurrenceFamily`, and asymptotic separation bounds
  (Equation (2)).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2406_01111

open Polynomial

/-! ### Parametrised Split Thue Polynomials and Trivial Solutions -/

/-- The bivariate homogeneous split Thue polynomial
$f_n(X_0, X_1) = \prod_{i=0}^{d-1} (X_0 - G_i(n)\, X_1) - X_1^d \in \mathbb{Z}[X_0, X_1]$. -/
@[expose] noncomputable def thueSplitPoly (d : ℕ) (G : Fin d → ℕ → ℤ) (n : ℕ) :
    MvPolynomial (Fin 2) ℤ :=
  (∏ i : Fin d, (MvPolynomial.X 0 - MvPolynomial.C (G i n) * MvPolynomial.X 1)) -
    MvPolynomial.X 1 ^ d

/-- Evaluation $f_n(x, y) = \prod_{i=0}^{d-1} (x - G_i(n)\, y) - y^d$ of the split Thue form at
integers `(x, y)`. -/
@[expose] def thueSplitEval (d : ℕ) (G : Fin d → ℕ → ℤ) (n : ℕ) (x y : ℤ) : ℤ :=
  (∏ i : Fin d, (x - G i n * y)) - y ^ d

/-- Defining formula for `thueSplitEval`. -/
theorem thueSplitEval_def (d : ℕ) (G : Fin d → ℕ → ℤ) (n : ℕ) (x y : ℤ) :
    thueSplitEval d G n x y = (∏ i : Fin d, (x - G i n * y)) - y ^ d :=
  rfl

/-- Evaluating `thueSplitPoly d G n` at `(x, y)` agrees with `thueSplitEval d G n x y`. -/
@[simp]
theorem eval_thueSplitPoly (d : ℕ) (G : Fin d → ℕ → ℤ) (n : ℕ) (x y : ℤ) :
    MvPolynomial.eval (![x, y] : Fin 2 → ℤ) (thueSplitPoly d G n) = thueSplitEval d G n x y := by
  simp [thueSplitPoly, thueSplitEval]

/-- The monic univariate specialization $f_n(X) = \prod_{i=0}^{d-1} (X - G_i(n)) - 1 \in
\mathbb{Z}[X]$ obtained by setting $y = 1$. -/
@[expose] noncomputable def thueSplitUnivar (d : ℕ) (G : Fin d → ℕ → ℤ) (n : ℕ) : ℤ[X] :=
  (∏ i : Fin d, (X - C (G i n))) - 1

/-- Defining formula for `thueSplitUnivar`. -/
theorem thueSplitUnivar_def (d : ℕ) (G : Fin d → ℕ → ℤ) (n : ℕ) :
    thueSplitUnivar d G n = (∏ i : Fin d, (X - C (G i n))) - 1 :=
  rfl

/-- `thueSplitUnivar d G n` is monic of degree `d` for `1 ≤ d`. -/
theorem thueSplitUnivar_monic {d : ℕ} (hd : 1 ≤ d) (G : Fin d → ℕ → ℤ) (n : ℕ) :
    (thueSplitUnivar d G n).Monic := by
  rw [thueSplitUnivar_def]
  have hprod : (∏ i : Fin d, (X - C (G i n))).Monic :=
    monic_prod_of_monic _ _ fun i _ ↦ monic_X_sub_C (G i n)
  refine hprod.sub_of_left ?_
  rw [degree_prod_of_monic _ _ fun i _ ↦ monic_X_sub_C (G i n)]
  simp only [degree_X_sub_C, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_one, degree_one]
  exact Nat.cast_pos.mpr (by omega)

/-- The degree of `thueSplitUnivar d G n` is `d`. -/
@[simp]
theorem natDegree_thueSplitUnivar (d : ℕ) (G : Fin d → ℕ → ℤ) (n : ℕ) :
    (thueSplitUnivar d G n).natDegree = d := by
  rw [thueSplitUnivar_def]
  by_cases hd : d = 0
  · subst hd
    simp
  · have hdeg : (∏ i : Fin d, (X - C (G i n))).natDegree = d := by
      rw [natDegree_prod_of_monic _ _ fun i _ ↦ monic_X_sub_C (G i n)]
      simp only [natDegree_X_sub_C, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_one, Nat.cast_id]
    rw [natDegree_sub_eq_left_of_natDegree_lt, hdeg]
    rw [hdeg, natDegree_one]
    exact Nat.pos_of_ne_zero hd

/-- Evaluating `thueSplitUnivar d G n` at `x : ℤ` yields `thueSplitEval d G n x 1`. -/
@[simp]
theorem eval_thueSplitUnivar (d : ℕ) (G : Fin d → ℕ → ℤ) (n : ℕ) (x : ℤ) :
    (thueSplitUnivar d G n).eval x = thueSplitEval d G n x 1 := by
  simp [thueSplitUnivar, thueSplitEval, eval_prod]

/-- Evaluating `thueSplitUnivar d G n` at `G i n` yields `-1`. -/
theorem eval_thueSplitUnivar_G (d : ℕ) (G : Fin d → ℕ → ℤ) (n : ℕ) (i : Fin d) :
    (thueSplitUnivar d G n).eval (G i n) = -1 := by
  rw [eval_thueSplitUnivar, thueSplitEval_def]
  have hzero : (∏ j : Fin d, (G i n - G j n * 1)) = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ i) (by ring)
  rw [hzero]
  ring

/-- The set of trivial solutions $\{(\pm 1, 0), \pm(G_1(n), 1), \dots, \pm(G_d(n), 1)\}$ to the
split Thue equation $f_n(x, y) = \pm 1$. -/
@[expose] def trivialSolutions (d : ℕ) (G : Fin d → ℕ → ℤ) (n : ℕ) : Set (ℤ × ℤ) :=
  {(1, 0), (-1, 0)} ∪ ⋃ i : Fin d, {(G i n, 1), (-G i n, -1)}

/-- Membership characterization for `trivialSolutions`. -/
@[simp]
theorem mem_trivialSolutions_iff {d : ℕ} {G : Fin d → ℕ → ℤ} {n : ℕ} {p : ℤ × ℤ} :
    p ∈ trivialSolutions d G n ↔
      p = (1, 0) ∨ p = (-1, 0) ∨ ∃ i : Fin d, p = (G i n, 1) ∨ p = (-G i n, -1) := by
  simp [trivialSolutions, or_assoc]

/-- Every element of `trivialSolutions d G n` satisfies $|f_n(x, y)| = 1$ for $d \ge 1$. -/
theorem abs_thueSplitEval_eq_one_of_mem_trivialSolutions {d : ℕ} (hd : 1 ≤ d)
    {G : Fin d → ℕ → ℤ} {n : ℕ} {p : ℤ × ℤ} (hp : p ∈ trivialSolutions d G n) :
    |thueSplitEval d G n p.1 p.2| = 1 := by
  rw [mem_trivialSolutions_iff] at hp
  rcases hp with rfl | rfl | ⟨i, rfl | rfl⟩
  · simp [thueSplitEval, zero_pow (by omega : d ≠ 0)]
  · simp [thueSplitEval, zero_pow (by omega : d ≠ 0), abs_pow]
  · simp only [thueSplitEval, mul_one, one_pow]
    have hzero : (∏ j : Fin d, (G i n - G j n)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) (sub_self _)
    simp [hzero]
  · simp only [thueSplitEval, mul_neg, mul_one, sub_neg_eq_add]
    have hzero : (∏ j : Fin d, (-G i n + G j n)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) (by ring)
    simp [hzero, abs_pow]

/-! ### Landau Asymptotic Notations for Sequences -/

/-- `f(n) = O(g(n))`: there exist $c > 0$ and $n_0 \in \mathbb{N}$ such that $|f(n)| \le c\, g(n)$
for all $n \ge n_0$. -/
@[expose] def IsBigOSeq (f g : ℕ → ℝ) : Prop :=
  ∃ c > 0, ∃ n₀ : ℕ, ∀ n ≥ n₀, |f n| ≤ c * g n

/-- `f(n) = Ω(g(n))`: there exist $c > 0$ and $n_0 \in \mathbb{N}$ such that $|f(n)| \ge c\, g(n)$
for all $n \ge n_0$. -/
@[expose] def IsBigOmegaSeq (f g : ℕ → ℝ) : Prop :=
  ∃ c > 0, ∃ n₀ : ℕ, ∀ n ≥ n₀, c * g n ≤ |f n|

/-- `f(n) = Θ(g(n))`: both $f(n) = O(g(n))$ and $f(n) = \Omega(g(n))$ hold. -/
@[expose] def IsBigThetaSeq (f g : ℕ → ℝ) : Prop :=
  IsBigOSeq f g ∧ IsBigOmegaSeq f g

/-- `f(n) = o(g(n))`: for every $\varepsilon > 0$ there exists $n_0 \in \mathbb{N}$ such that
$|f(n)| \le \varepsilon\, |g(n)|$ for all $n \ge n_0$. -/
@[expose] def IsLittleOSeq (f g : ℕ → ℝ) : Prop :=
  ∀ ε > 0, ∃ n₀ : ℕ, ∀ n ≥ n₀, |f n| ≤ ε * |g n|

/-- Any `IsLittleOSeq f g` bound implies `IsBigOSeq f (fun n ↦ |g n|)`. -/
theorem IsLittleOSeq.isBigOSeq_abs {f g : ℕ → ℝ} (h : IsLittleOSeq f g) :
    IsBigOSeq f (fun n ↦ |g n|) := by
  obtain ⟨n₀, hn₀⟩ := h 1 zero_lt_one
  exact ⟨1, zero_lt_one, n₀, hn₀⟩

/-- Adding two `IsBigOSeq` functions with the same nonnegative majorant yields `IsBigOSeq`. -/
theorem IsBigOSeq.add {f₁ f₂ g : ℕ → ℝ} (h₁ : IsBigOSeq f₁ g) (h₂ : IsBigOSeq f₂ g) :
    IsBigOSeq (fun n ↦ f₁ n + f₂ n) g := by
  obtain ⟨c₁, hc₁, n₁, hn₁⟩ := h₁
  obtain ⟨c₂, hc₂, n₂, hn₂⟩ := h₂
  refine ⟨c₁ + c₂, add_pos hc₁ hc₂, max n₁ n₂, fun n hn ↦ ?_⟩
  calc |f₁ n + f₂ n| ≤ |f₁ n| + |f₂ n| := abs_add_le _ _
    _ ≤ c₁ * g n + c₂ * g n := add_le_add (hn₁ n (le_of_max_le_left hn))
        (hn₂ n (le_of_max_le_right hn))
    _ = (c₁ + c₂) * g n := by ring

/-- Multiplying two `IsBigOSeq` bounds yields `IsBigOSeq` of the products. -/
theorem IsBigOSeq.mul {f₁ f₂ g₁ g₂ : ℕ → ℝ} (h₁ : IsBigOSeq f₁ g₁) (h₂ : IsBigOSeq f₂ g₂) :
    IsBigOSeq (fun n ↦ f₁ n * f₂ n) (fun n ↦ g₁ n * g₂ n) := by
  obtain ⟨c₁, hc₁, n₁, hn₁⟩ := h₁
  obtain ⟨c₂, hc₂, n₂, hn₂⟩ := h₂
  refine ⟨c₁ * c₂, mul_pos hc₁ hc₂, max n₁ n₂, fun n hn ↦ ?_⟩
  have h1 := hn₁ n (le_of_max_le_left hn)
  have h2 := hn₂ n (le_of_max_le_right hn)
  have hc1g1 : 0 ≤ c₁ * g₁ n := (abs_nonneg (f₁ n)).trans h1
  rw [abs_mul]
  calc |f₁ n| * |f₂ n| ≤ (c₁ * g₁ n) * (c₂ * g₂ n) :=
        mul_le_mul h1 h2 (abs_nonneg _) hc1g1
    _ = (c₁ * c₂) * (g₁ n * g₂ n) := by ring

/-- If `|f(n)| ≥ c₁ * g(n)` and `|h(n)| ≤ c₂ * r(n)` where `r(n) = o(g(n))`, then
`|f(n) + h(n)| = Ω(g(n))`. -/
theorem isBigOmegaSeq_add_of_littleO {f h g r : ℕ → ℝ} (hg : ∀ n, 0 ≤ g n)
    (hr : ∀ n, 0 ≤ r n) (hf : IsBigOmegaSeq f g) (hh : IsBigOSeq h r)
    (hdom : IsLittleOSeq r g) :
    IsBigOmegaSeq (fun n ↦ f n + h n) g := by
  obtain ⟨c₁, hc₁, n₁, hn₁⟩ := hf
  obtain ⟨c₂, hc₂, n₂, hn₂⟩ := hh
  obtain ⟨n₃, hn₃⟩ := hdom (c₁ / (2 * c₂)) (by positivity)
  refine ⟨c₁ / 2, half_pos hc₁, max (max n₁ n₂) n₃, fun n hn ↦ ?_⟩
  have hn1 : n₁ ≤ n := le_trans (le_max_left _ _) (le_of_max_le_left hn)
  have hn2 : n₂ ≤ n := le_trans (le_max_right _ _) (le_of_max_le_left hn)
  have hn3 : n₃ ≤ n := le_of_max_le_right hn
  have hfn := hn₁ n hn1
  have hhn := hn₂ n hn2
  have hrn := hn₃ n hn3
  dsimp only at hfn hhn hrn ⊢
  rw [abs_of_nonneg (hr n), abs_of_nonneg (hg n)] at hrn
  have hh_le : |h n| ≤ (c₁ / 2) * g n := by
    calc |h n| ≤ c₂ * r n := hhn
      _ ≤ c₂ * ((c₁ / (2 * c₂)) * g n) := mul_le_mul_of_nonneg_left hrn hc₂.le
      _ = (c₁ / 2) * g n := by field_simp
  have htri : |f n| - |h n| ≤ |f n + h n| := by
    have := abs_sub_abs_le_abs_sub (f n) (-h n)
    simpa [sub_eq_add_neg] using this
  linarith

/-- For $0 \le a < b$, the exponential sequence $a^n$ is $o(b^n)$. -/
theorem isLittleOSeq_pow_of_lt {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) :
    IsLittleOSeq (fun n ↦ a ^ n) (fun n ↦ b ^ n) := by
  have hb : 0 < b := lt_of_le_of_lt ha hab
  intro ε hε
  obtain ⟨n₀, hn₀⟩ := exists_pow_lt_of_lt_one hε (div_lt_one hb |>.mpr hab)
  refine ⟨n₀, fun n hn ↦ ?_⟩
  dsimp only
  rw [abs_of_nonneg (pow_nonneg ha n), abs_of_nonneg (pow_nonneg hb.le n)]
  have hpow : (a / b) ^ n ≤ ε :=
    (pow_le_pow_of_le_one (div_nonneg ha hb.le) (div_le_one_of_le₀ hab.le hb.le) hn).trans hn₀.le
  rw [div_pow, div_le_iff₀ (pow_pos hb n)] at hpow
  exact hpow

/-! ### Simple Linear Recurrence Sequences with Dominant Roots -/

/-- A sequence $G : \mathbb{N} \to \mathbb{Z}$ is a simple linearly recurrent integer sequence
with dominant root $\gamma \ge 0$ and constant term $g \in \mathbb{R}$ if $G$ solves a
homogeneous linear recurrence over $\mathbb{Z}$ whose characteristic polynomial is separable
over $\mathbb{C}$, and either $\gamma = 0$ with $G(n) = 0$ eventually, or $\gamma > 0$,
$g \ne 0$, and $G(n) = g\,\gamma^n + O(\rho^n)$ for some $0 \le \rho < \gamma$. -/
@[expose] def IsSimpleDominantRecurrence (G : ℕ → ℤ) (γ g : ℝ) : Prop :=
  (∃ E : LinearRecurrence ℤ, E.IsSolution G ∧ (E.charPoly.map (Int.castRingHom ℂ)).Separable) ∧
  ((γ = 0 ∧ g = 0 ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀, G n = 0) ∨
   (0 < γ ∧ g ≠ 0 ∧ ∃ ρ : ℝ, 0 ≤ ρ ∧ ρ < γ ∧
     IsBigOSeq (fun n ↦ (G n : ℝ) - g * γ ^ n) (fun n ↦ ρ ^ n)))

/-- A sequence $G : \mathbb{N} \to \mathbb{Z}$ has dominant root $\gamma > 0$ (coefficient
$g \ne 0$) and second dominant root $\delta \in \mathbb{R}$ (coefficient $h \in \mathbb{R}$):
$G(n) = g\,\gamma^n + h\,\delta^n + O(\rho^n)$ with $0 \le \rho < |\delta| < \gamma$ (or
$|\delta| = 0$ and $G(n) = g\,\gamma^n$ eventually). -/
@[expose] def IsSimpleTwoTermRecurrence (G : ℕ → ℤ) (γ g δ h : ℝ) : Prop :=
  (∃ E : LinearRecurrence ℤ, E.IsSolution G ∧ (E.charPoly.map (Int.castRingHom ℂ)).Separable) ∧
  0 < γ ∧ g ≠ 0 ∧ |δ| < γ ∧
  ((δ = 0 ∧ h = 0 ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀, (G n : ℝ) = g * γ ^ n) ∨
   (δ ≠ 0 ∧ h ≠ 0 ∧ ∃ ρ : ℝ, 0 ≤ ρ ∧ ρ < |δ| ∧
     IsBigOSeq (fun n ↦ (G n : ℝ) - g * γ ^ n - h * δ ^ n) (fun n ↦ ρ ^ n)))

/-- Any `IsSimpleTwoTermRecurrence` sequence is in particular an `IsSimpleDominantRecurrence`. -/
theorem IsSimpleTwoTermRecurrence.toDominant {G : ℕ → ℤ} {γ g δ h : ℝ}
    (hG : IsSimpleTwoTermRecurrence G γ g δ h) :
    IsSimpleDominantRecurrence G γ g := by
  obtain ⟨hrec, hγ, hg, hδγ, hcases⟩ := hG
  refine ⟨hrec, Or.inr ⟨hγ, hg, ?_⟩⟩
  rcases hcases with ⟨_, _, n₀, hn₀⟩ | ⟨_, hh0, ρ, hρ0, hρδ, hrem⟩
  · refine ⟨0, le_rfl, hγ, 1, zero_lt_one, n₀, fun n hn ↦ ?_⟩
    dsimp only
    rw [hn₀ n hn, sub_self, abs_zero]
    exact mul_nonneg zero_le_one (pow_nonneg le_rfl n)
  · refine ⟨|δ|, abs_nonneg δ, hδγ, ?_⟩
    have hsplit : (fun n ↦ (G n : ℝ) - g * γ ^ n) =
        fun n ↦ ((G n : ℝ) - g * γ ^ n - h * δ ^ n) + h * δ ^ n := by
      ext n; ring
    rw [hsplit]
    have h1 : IsBigOSeq (fun n ↦ (G n : ℝ) - g * γ ^ n - h * δ ^ n) (fun n ↦ |δ| ^ n) := by
      obtain ⟨c, hc, n₁, hn₁⟩ := hrem
      refine ⟨c, hc, n₁, fun n hn ↦ (hn₁ n hn).trans ?_⟩
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hρ0 hρδ.le n) hc.le
    have h2 : IsBigOSeq (fun n ↦ h * δ ^ n) (fun n ↦ |δ| ^ n) := by
      refine ⟨|h|, abs_pos.mpr hh0, 0, fun n _ ↦ ?_⟩
      dsimp only
      rw [abs_mul, abs_pow]
    exact h1.add h2

/-- A simple dominant-root integer sequence with $\gamma > 0$ satisfies $|G(n)| = \Theta(\gamma^n)$
and $\gamma \ge 1$. -/
theorem IsSimpleDominantRecurrence.abs_isBigTheta_and_one_le {G : ℕ → ℤ} {γ g : ℝ}
    (hG : IsSimpleDominantRecurrence G γ g) (hγ : 0 < γ) :
    IsBigThetaSeq (fun n ↦ (G n : ℝ)) (fun n ↦ γ ^ n) ∧ 1 ≤ γ := by
  obtain ⟨_, ⟨rfl, _⟩ | ⟨_, hg, ρ, hρ0, hργ, hrem⟩⟩ := hG
  · exact absurd hγ (lt_irrefl 0)
  have hmain : IsBigThetaSeq (fun n ↦ g * γ ^ n) (fun n ↦ γ ^ n) := by
    refine ⟨⟨|g|, abs_pos.mpr hg, 0, fun n _ ↦ ?_⟩, ⟨|g|, abs_pos.mpr hg, 0, fun n _ ↦ ?_⟩⟩
    · dsimp only; rw [abs_mul, abs_of_nonneg (pow_nonneg hγ.le n)]
    · dsimp only; rw [abs_mul, abs_of_nonneg (pow_nonneg hγ.le n)]
  have heq : (fun n ↦ (G n : ℝ)) = fun n ↦ g * γ ^ n + ((G n : ℝ) - g * γ ^ n) := by
    ext n; ring
  have hO : IsBigOSeq (fun n ↦ (G n : ℝ)) (fun n ↦ γ ^ n) := by
    rw [heq]
    refine hmain.1.add ?_
    obtain ⟨c, hc, n₀, hn₀⟩ := hrem
    exact ⟨c, hc, n₀, fun n hn ↦ (hn₀ n hn).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hρ0 hργ.le n) hc.le)⟩
  have hOmega : IsBigOmegaSeq (fun n ↦ (G n : ℝ)) (fun n ↦ γ ^ n) := by
    rw [heq]
    exact isBigOmegaSeq_add_of_littleO (fun n ↦ pow_nonneg hγ.le n) (fun n ↦ pow_nonneg hρ0 n)
      hmain.2 hrem (isLittleOSeq_pow_of_lt hρ0 hργ)
  refine ⟨⟨hO, hOmega⟩, ?_⟩
  by_contra! hlt
  obtain ⟨c₁, hc₁, n₁, hn₁⟩ := hO
  obtain ⟨c₂, hc₂, n₂, hn₂⟩ := hOmega
  obtain ⟨n₃, hn₃⟩ := exists_pow_lt_of_lt_one (div_pos zero_lt_one hc₁) hlt
  let n := max (max n₁ n₂) n₃
  have hle : |(G n : ℝ)| ≤ c₁ * γ ^ n := by
    have := hn₁ n (le_trans (le_max_left _ _) (le_max_left _ _))
    simpa using this
  have hge : c₂ * γ ^ n ≤ |(G n : ℝ)| := by
    have := hn₂ n (le_trans (le_max_right _ _) (le_max_left _ _))
    simpa using this
  have hpow : γ ^ n < 1 / c₁ :=
    (pow_le_pow_of_le_one hγ.le hlt.le (le_max_right _ _)).trans_lt hn₃
  have hlt1 : |(G n : ℝ)| < 1 := by
    calc |(G n : ℝ)| ≤ c₁ * γ ^ n := hle
      _ < c₁ * (1 / c₁) := mul_lt_mul_of_pos_left hpow hc₁
      _ = 1 := mul_one_div_cancel hc₁.ne'
  have hGn0 : G n = 0 := by
    by_contra hGn
    have h1 : (1 : ℝ) ≤ |(G n : ℝ)| := by exact_mod_cast Int.one_le_abs hGn
    linarith
  rw [hGn0] at hge
  simp only [Int.cast_zero, abs_zero] at hge
  have hpos : 0 < c₂ * γ ^ n := mul_pos hc₂ (pow_pos hγ n)
  linarith

/-! ### Bundled Hypotheses for Split Families of Thue Equations -/

/-- The family of $d \ge 4$ simple linearly recurrent integer sequences $(G_0, \dots, G_{d-1})$
satisfying Conditions 1–3 of Hilgart's main theorem (`thm:main` in `arXiv:2406.01111`):
1. $0 \le \gamma_0 < \gamma_1 < \cdots < \gamma_{d-3} < \gamma_{d-2} = \gamma_{d-1} = \gamma$;
2. $g_{d-2} = g_{d-1} = g \ne 0$;
3. $|\delta_{d-2}| < |\delta_{d-1}| < \gamma_{d-3}$ and $\gamma_{d-3}^2 < \gamma |\delta_{d-1}|$. -/
structure SplitRecurrenceFamily (d : ℕ) where
  /-- Standing degree hypothesis $d \ge 4$. -/
  hd : 4 ≤ d
  /-- The $d$ integer linear recurrence sequences $G_0, \dots, G_{d-1}$. -/
  G : Fin d → ℕ → ℤ
  /-- Dominant roots $\gamma_0, \dots, \gamma_{d-1}$. -/
  γ : Fin d → ℝ
  /-- Leading coefficients $g_0, \dots, g_{d-1}$. -/
  g : Fin d → ℝ
  /-- Second dominant root $\delta_{d-2}$ of $G_{d-2}$. -/
  δPenult : ℝ
  /-- Second dominant root $\delta_{d-1}$ of $G_{d-1}$. -/
  δLast : ℝ
  /-- Second dominant coefficient $h_{d-2}$ of $G_{d-2}$. -/
  hPenult : ℝ
  /-- Second dominant coefficient $h_{d-1}$ of $G_{d-1}$. -/
  hLast : ℝ
  /-- Nonnegativity of the smallest dominant root $\gamma_0 \ge 0$. -/
  γ_zero_nonneg : 0 ≤ γ ⟨0, by omega⟩
  /-- Strict increase $\gamma_0 < \gamma_1 < \cdots < \gamma_{d-3} < \gamma_{d-2}$. -/
  γ_strictMono : ∀ (i : ℕ) (hi : i + 1 < d - 1), γ ⟨i, by omega⟩ < γ ⟨i + 1, by omega⟩
  /-- Equality of the top two dominant roots $\gamma_{d-2} = \gamma_{d-1}$. -/
  γ_penult_eq_last : γ ⟨d - 2, by omega⟩ = γ ⟨d - 1, by omega⟩
  /-- Each $G_i$ is a simple dominant-root integer linear recurrence with root $\gamma_i$. -/
  dominant : ∀ i : Fin d, IsSimpleDominantRecurrence (G i) (γ i) (g i)
  /-- Equality of the leading coefficients $g_{d-2} = g_{d-1}$. -/
  g_penult_eq_last : g ⟨d - 2, by omega⟩ = g ⟨d - 1, by omega⟩
  /-- Two-term expansion of $G_{d-2}$ with second dominant root $\delta_{d-2}$. -/
  twoTermPenult : IsSimpleTwoTermRecurrence (G ⟨d - 2, by omega⟩)
    (γ ⟨d - 2, by omega⟩) (g ⟨d - 2, by omega⟩) δPenult hPenult
  /-- Two-term expansion of $G_{d-1}$ with second dominant root $\delta_{d-1}$. -/
  twoTermLast : IsSimpleTwoTermRecurrence (G ⟨d - 1, by omega⟩)
    (γ ⟨d - 1, by omega⟩) (g ⟨d - 1, by omega⟩) δLast hLast
  /-- Strict ordering $|\delta_{d-2}| < |\delta_{d-1}|$. -/
  abs_δPenult_lt_abs_δLast : |δPenult| < |δLast|
  /-- Upper bound $|\delta_{d-1}| < \gamma_{d-3}$. -/
  abs_δLast_lt_γAnte : |δLast| < γ ⟨d - 3, by omega⟩
  /-- Gap inequality $\gamma_{d-3}^2 < \gamma |\delta_{d-1}|$. -/
  sq_γAnte_lt_γ_mul_abs_δLast :
    (γ ⟨d - 3, by omega⟩) ^ 2 < γ ⟨d - 1, by omega⟩ * |δLast|

namespace SplitRecurrenceFamily

variable {d : ℕ} (F : SplitRecurrenceFamily d)

/-- The common top dominant root $\gamma = \gamma_{d-1} = \gamma_{d-2}$. -/
@[expose] def topRoot : ℝ := F.γ ⟨d - 1, by have := F.hd; omega⟩

theorem topRoot_def : F.topRoot = F.γ ⟨d - 1, by have := F.hd; omega⟩ := rfl

/-- The common top leading coefficient $g = g_{d-1} = g_{d-2}$. -/
@[expose] def topCoeff : ℝ := F.g ⟨d - 1, by have := F.hd; omega⟩

theorem topCoeff_def : F.topCoeff = F.g ⟨d - 1, by have := F.hd; omega⟩ := rfl

/-- The dominant root $\gamma_{d-3}$ preceding the tied top pair. -/
@[expose] def anteRoot : ℝ := F.γ ⟨d - 3, by have := F.hd; omega⟩

/-- Monotonicity `i ≤ j → F.γ i ≤ F.γ j` across all `i, j : Fin d`. -/
theorem γ_monotone {i j : Fin d} (hij : i ≤ j) : F.γ i ≤ F.γ j := by
  have hd := F.hd
  have hle : ∀ (a b : ℕ) (ha : a < d) (hb : b < d), a ≤ b → F.γ ⟨a, ha⟩ ≤ F.γ ⟨b, hb⟩ := by
    intro a b ha hb hab
    induction hab with
    | refl => exact le_rfl
    | @step m hm ih =>
      have hm1 : m + 1 < d := hb
      by_cases hlt : m + 1 < d - 1
      · exact (ih (by omega)).trans (F.γ_strictMono m hlt).le
      · have heq : m + 1 = d - 1 := by omega
        have hm_eq : m = d - 2 := by omega
        have h1 : (⟨m, by omega⟩ : Fin d) = ⟨d - 2, by omega⟩ := Fin.ext hm_eq
        have h2 : (⟨d - 1, by omega⟩ : Fin d) = ⟨m.succ, hb⟩ := Fin.ext (by dsimp; omega)
        have hstep : F.γ ⟨m, by omega⟩ = F.γ ⟨m.succ, hb⟩ := by
          rw [h1, F.γ_penult_eq_last, h2]
        exact (ih (by omega)).trans hstep.le
  exact hle i.1 j.1 i.2 j.2 hij

/-- Strict inequality `F.γ i < F.γ j` whenever `i < j` and `i.1 < d - 2`. -/
theorem γ_lt_of_lt_of_lt_sub_two {i j : Fin d} (hij : i < j) (hi : i.1 < d - 2) :
    F.γ i < F.γ j := by
  have hd := F.hd
  have h1 : F.γ i < F.γ ⟨i.1 + 1, by omega⟩ := F.γ_strictMono i.1 (by omega)
  have h2 : F.γ ⟨i.1 + 1, by omega⟩ ≤ F.γ j := F.γ_monotone (Nat.succ_le_of_lt hij)
  exact lt_of_lt_of_le h1 h2

/-- Every dominant root `F.γ i` is nonnegative. -/
theorem γ_nonneg (i : Fin d) : 0 ≤ F.γ i :=
  F.γ_zero_nonneg.trans (F.γ_monotone (Nat.zero_le i.1))

/-- Every dominant root `F.γ i` for `i.1 ≥ 1` is strictly positive. -/
theorem γ_pos_of_one_le {i : Fin d} (hi : 1 ≤ i.1) : 0 < F.γ i := by
  have hd := F.hd
  have h0 : 0 ≤ F.γ ⟨0, by omega⟩ := F.γ_zero_nonneg
  have h1 : F.γ ⟨0, by omega⟩ < F.γ ⟨1, by omega⟩ := F.γ_strictMono 0 (by omega)
  have h2 : F.γ ⟨1, by omega⟩ ≤ F.γ i := F.γ_monotone hi
  linarith

/-- Positivity of `F.anteRoot = γ_{d-3}` (since $d \ge 4 \implies d - 3 \ge 1$). -/
theorem anteRoot_pos : 0 < F.anteRoot := by
  have hd := F.hd
  have hi : 1 ≤ (⟨d - 3, by omega⟩ : Fin d).1 := by dsimp only; omega
  exact F.γ_pos_of_one_le hi

/-- Positivity of `F.topRoot = γ_{d-1}`. -/
theorem topRoot_pos : 0 < F.topRoot := by
  have hd := F.hd
  have hi : 1 ≤ (⟨d - 1, by omega⟩ : Fin d).1 := by dsimp only; omega
  exact F.γ_pos_of_one_le hi

/-- Strict positivity `0 < |F.δLast|`. -/
theorem abs_δLast_pos : 0 < |F.δLast| :=
  lt_of_le_of_lt (abs_nonneg F.δPenult) F.abs_δPenult_lt_abs_δLast

/-- `F.δLast ≠ 0`. -/
theorem δLast_ne_zero : F.δLast ≠ 0 :=
  abs_pos.mp F.abs_δLast_pos

/-- `F.hLast ≠ 0`. -/
theorem hLast_ne_zero : F.hLast ≠ 0 := by
  have h := F.twoTermLast
  rcases h with ⟨_, _, _, _, ⟨h0, _⟩ | ⟨_, hh0, _⟩⟩
  · exact absurd h0 F.δLast_ne_zero
  · exact hh0

/-- `F.topCoeff ≠ 0`. -/
theorem topCoeff_ne_zero : F.topCoeff ≠ 0 :=
  F.twoTermLast.2.2.1

/-- `1 ≤ F.anteRoot` and `1 < F.topRoot`. -/
theorem one_le_anteRoot_and_one_lt_topRoot : 1 ≤ F.anteRoot ∧ 1 < F.topRoot := by
  have hd := F.hd
  have hante := (F.dominant ⟨d - 3, by omega⟩).abs_isBigTheta_and_one_le F.anteRoot_pos
  have hlt : F.anteRoot < F.topRoot :=
    F.γ_lt_of_lt_of_lt_sub_two (i := ⟨d - 3, by omega⟩) (j := ⟨d - 1, by omega⟩)
      (by simp; omega) (by simp; omega)
  exact ⟨hante.2, lt_of_le_of_lt hante.2 hlt⟩

/-- Gap product `1 < F.topRoot * |F.δLast|` from `1 ≤ F.anteRoot ^ 2 < F.topRoot * |F.δLast|`. -/
theorem one_lt_topRoot_mul_abs_δLast : 1 < F.topRoot * |F.δLast| :=
  lt_of_le_of_lt (one_le_pow₀ F.one_le_anteRoot_and_one_lt_topRoot.1) F.sq_γAnte_lt_γ_mul_abs_δLast

/-- Equation (2), part 1: $|G_i(n)| = \Omega(\gamma_i^n)$ for every
$i \in \{0, \dots, d-1\}$. -/
theorem abs_G_isBigOmega (i : Fin d) :
    IsBigOmegaSeq (fun n ↦ (F.G i n : ℝ)) (fun n ↦ (F.γ i) ^ n) := by
  by_cases hγ : F.γ i = 0
  · refine ⟨1, zero_lt_one, 1, fun n hn ↦ ?_⟩
    dsimp only
    rw [hγ, zero_pow (by omega : n ≠ 0), mul_zero]
    exact abs_nonneg _
  · have hpos : 0 < F.γ i := lt_of_le_of_ne (F.γ_nonneg i) (Ne.symm hγ)
    exact ((F.dominant i).abs_isBigTheta_and_one_le hpos).1.2

/-- Equation (2), part 2: for $i \ne j$,
$|G_i(n) - G_j(n)| = \Omega(|\delta_{d-1}|^n)$ when $\{i, j\} = \{d-2, d-1\}$, and
$|G_i(n) - G_j(n)| = \Omega(\max\{\gamma_i, \gamma_j\}^n)$ otherwise. -/
theorem abs_G_sub_G_isBigOmega {i j : Fin d} (hij : i ≠ j) :
    if ({i.1, j.1} : Set ℕ) = {d - 2, d - 1} then
      IsBigOmegaSeq (fun n ↦ (F.G i n : ℝ) - (F.G j n : ℝ)) (fun n ↦ |F.δLast| ^ n)
    else
      IsBigOmegaSeq (fun n ↦ (F.G i n : ℝ) - (F.G j n : ℝ))
        (fun n ↦ (max (F.γ i) (F.γ j)) ^ n) := by
  have hd := F.hd
  split_ifs with hpair
  · have hcases : (i.1 = d - 2 ∧ j.1 = d - 1) ∨ (i.1 = d - 1 ∧ j.1 = d - 2) := by
      have hi : i.1 ∈ ({d - 2, d - 1} : Set ℕ) := by rw [← hpair]; simp
      have hj : j.1 ∈ ({d - 2, d - 1} : Set ℕ) := by rw [← hpair]; simp
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hi hj
      have hij' : i.1 ≠ j.1 := Fin.val_ne_of_ne hij
      omega
    have hdiff_last : IsBigOmegaSeq
        (fun n ↦ (F.G ⟨d - 1, by omega⟩ n : ℝ) - (F.G ⟨d - 2, by omega⟩ n : ℝ))
        (fun n ↦ |F.δLast| ^ n) := by
      obtain ⟨_, _, _, _, ⟨h0, _⟩ | ⟨_, hh0, ρ₁, hρ₁0, hρ₁δ, hrem₁⟩⟩ := F.twoTermLast
      · exact absurd h0 F.δLast_ne_zero
      obtain ⟨_, _, _, _, hpen_cases⟩ := F.twoTermPenult
      have hpen_rem : IsBigOSeq
          (fun n ↦ (F.G ⟨d - 2, by omega⟩ n : ℝ) - F.topCoeff * F.topRoot ^ n)
          (fun n ↦ |F.δPenult| ^ n) := by
        rcases hpen_cases with ⟨_, _, n₀, hn₀⟩ | ⟨_, hhp0, ρ₂, hρ₂0, hρ₂δ, hrem₂⟩
        · refine ⟨1, zero_lt_one, n₀, fun n hn ↦ ?_⟩
          dsimp only
          have heq : (F.G ⟨d - 2, by omega⟩ n : ℝ) = F.topCoeff * F.topRoot ^ n := by
            simpa [topCoeff, topRoot, F.g_penult_eq_last, F.γ_penult_eq_last] using hn₀ n hn
          rw [heq, sub_self, abs_zero]
          exact mul_nonneg zero_le_one (pow_nonneg (abs_nonneg _) n)
        · have hsplit :
              (fun n ↦ (F.G ⟨d - 2, by omega⟩ n : ℝ) - F.topCoeff * F.topRoot ^ n) =
              fun n ↦ ((F.G ⟨d - 2, by omega⟩ n : ℝ) -
                F.g ⟨d - 2, by omega⟩ * F.γ ⟨d - 2, by omega⟩ ^ n - F.hPenult * F.δPenult ^ n) +
                F.hPenult * F.δPenult ^ n := by
            ext n
            simp only [topCoeff, topRoot, F.g_penult_eq_last, F.γ_penult_eq_last]
            ring
          rw [hsplit]
          refine IsBigOSeq.add ?_ ?_
          · obtain ⟨c, hc, n₁, hn₁⟩ := hrem₂
            exact ⟨c, hc, n₁, fun n hn ↦ (hn₁ n hn).trans
              (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hρ₂0 hρ₂δ.le n) hc.le)⟩
          · refine ⟨|F.hPenult|, abs_pos.mpr hhp0, 0, fun n _ ↦ ?_⟩
            dsimp only
            rw [abs_mul, abs_pow]
      let r : ℕ → ℝ := fun n ↦ (max ρ₁ |F.δPenult|) ^ n
      have hr_nonneg : ∀ n, 0 ≤ r n := fun n ↦ pow_nonneg (le_max_of_le_left hρ₁0) n
      have hr_lt : max ρ₁ |F.δPenult| < |F.δLast| :=
        max_lt hρ₁δ F.abs_δPenult_lt_abs_δLast
      have herr_bigO : IsBigOSeq
          (fun n ↦ ((F.G ⟨d - 1, by omega⟩ n : ℝ) - F.topCoeff * F.topRoot ^ n -
            F.hLast * F.δLast ^ n) -
            ((F.G ⟨d - 2, by omega⟩ n : ℝ) - F.topCoeff * F.topRoot ^ n)) r := by
        have hsub :
            (fun n ↦ ((F.G ⟨d - 1, by omega⟩ n : ℝ) - F.topCoeff * F.topRoot ^ n -
              F.hLast * F.δLast ^ n) -
              ((F.G ⟨d - 2, by omega⟩ n : ℝ) - F.topCoeff * F.topRoot ^ n)) =
            fun n ↦ ((F.G ⟨d - 1, by omega⟩ n : ℝ) - F.topCoeff * F.topRoot ^ n -
              F.hLast * F.δLast ^ n) +
              (-((F.G ⟨d - 2, by omega⟩ n : ℝ) - F.topCoeff * F.topRoot ^ n)) := by
          ext n; ring
        rw [hsub]
        refine IsBigOSeq.add ?_ ?_
        · obtain ⟨c, hc, n₁, hn₁⟩ := hrem₁
          refine ⟨c, hc, n₁, fun n hn ↦ ?_⟩
          dsimp only [r]
          have h1 : |(F.G ⟨d - 1, by omega⟩ n : ℝ) - F.topCoeff * F.topRoot ^ n -
              F.hLast * F.δLast ^ n| ≤ c * ρ₁ ^ n := by
            simpa [topCoeff, topRoot] using hn₁ n hn
          exact h1.trans (mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ hρ₁0 (le_max_left _ _) n) hc.le)
        · obtain ⟨c, hc, n₁, hn₁⟩ := hpen_rem
          refine ⟨c, hc, n₁, fun n hn ↦ ?_⟩
          dsimp only [r]
          rw [abs_neg]
          exact (hn₁ n hn).trans (mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (abs_nonneg _) (le_max_right _ _) n) hc.le)
      have hlead : IsBigOmegaSeq (fun n ↦ F.hLast * F.δLast ^ n) (fun n ↦ |F.δLast| ^ n) := by
        refine ⟨|F.hLast|, abs_pos.mpr hh0, 0, fun n _ ↦ ?_⟩
        dsimp only
        rw [abs_mul, abs_pow]
      have hdecomp :
          (fun n ↦ (F.G ⟨d - 1, by omega⟩ n : ℝ) - (F.G ⟨d - 2, by omega⟩ n : ℝ)) =
          fun n ↦ F.hLast * F.δLast ^ n +
            (((F.G ⟨d - 1, by omega⟩ n : ℝ) - F.topCoeff * F.topRoot ^ n -
              F.hLast * F.δLast ^ n) -
              ((F.G ⟨d - 2, by omega⟩ n : ℝ) - F.topCoeff * F.topRoot ^ n)) := by
        ext n; ring
      rw [hdecomp]
      exact isBigOmegaSeq_add_of_littleO (fun n ↦ pow_nonneg (abs_nonneg _) n) hr_nonneg
        hlead herr_bigO (isLittleOSeq_pow_of_lt (le_max_of_le_left hρ₁0) hr_lt)
    rcases hcases with ⟨hi, hj⟩ | ⟨hi, hj⟩
    · have hi' : i = ⟨d - 2, by omega⟩ := Fin.ext hi
      have hj' : j = ⟨d - 1, by omega⟩ := Fin.ext hj
      rw [hi', hj']
      obtain ⟨c, hc, n₀, hn₀⟩ := hdiff_last
      refine ⟨c, hc, n₀, fun n hn ↦ ?_⟩
      dsimp only
      rw [abs_sub_comm]
      exact hn₀ n hn
    · have hi' : i = ⟨d - 1, by omega⟩ := Fin.ext hi
      have hj' : j = ⟨d - 2, by omega⟩ := Fin.ext hj
      rw [hi', hj']
      exact hdiff_last
  · have hne_root : F.γ i ≠ F.γ j := by
      intro heq
      have hij' : i.1 ≠ j.1 := Fin.val_ne_of_ne hij
      rcases lt_or_gt_of_ne hij' with hlt | hgt
      · by_cases hi : i.1 < d - 2
        · exact (F.γ_lt_of_lt_of_lt_sub_two (i := i) (j := j) hlt hi).ne heq
        · apply hpair
          ext x
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
          omega
      · by_cases hj : j.1 < d - 2
        · exact (F.γ_lt_of_lt_of_lt_sub_two (i := j) (j := i) hgt hj).ne heq.symm
        · apply hpair
          ext x
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
          omega
    rcases lt_or_gt_of_ne hne_root with hlt | hgt
    · rw [max_eq_right hlt.le]
      have hj_pos : 0 < F.γ j := lt_of_le_of_lt (F.γ_nonneg i) hlt
      have hj_dom := ((F.dominant j).abs_isBigTheta_and_one_le hj_pos).1.2
      have hi_O : IsBigOSeq (fun n ↦ -(F.G i n : ℝ)) (fun n ↦ (F.γ i) ^ n) := by
        by_cases hi0 : F.γ i = 0
        · obtain ⟨_, ⟨_, _, n₀, hn₀⟩ | ⟨hpos, _⟩⟩ := F.dominant i
          · refine ⟨1, zero_lt_one, n₀, fun n hn ↦ ?_⟩
            dsimp only
            simp [hn₀ n hn, pow_nonneg (F.γ_nonneg i) n]
          · exact absurd hi0 hpos.ne'
        · have hi_pos : 0 < F.γ i := lt_of_le_of_ne (F.γ_nonneg i) (Ne.symm hi0)
          obtain ⟨c, hc, n₀, hn₀⟩ := ((F.dominant i).abs_isBigTheta_and_one_le hi_pos).1.1
          refine ⟨c, hc, n₀, fun n hn ↦ ?_⟩
          dsimp only
          rw [abs_neg]
          exact hn₀ n hn
      have habs : ∀ n, |(F.G i n : ℝ) - (F.G j n : ℝ)| =
          |(F.G j n : ℝ) + (-(F.G i n : ℝ))| := by
        intro n
        rw [← abs_neg]
        congr 1
        ring
      obtain ⟨c, hc, n₀, hn₀⟩ := isBigOmegaSeq_add_of_littleO (fun n ↦ pow_nonneg hj_pos.le n)
        (fun n ↦ pow_nonneg (F.γ_nonneg i) n) hj_dom hi_O
        (isLittleOSeq_pow_of_lt (F.γ_nonneg i) hlt)
      exact ⟨c, hc, n₀, fun n hn ↦ by dsimp only; rw [habs n]; exact hn₀ n hn⟩
    · rw [max_eq_left hgt.le]
      have hi_pos : 0 < F.γ i := lt_of_le_of_lt (F.γ_nonneg j) hgt
      have hi_dom := ((F.dominant i).abs_isBigTheta_and_one_le hi_pos).1.2
      have hj_O : IsBigOSeq (fun n ↦ -(F.G j n : ℝ)) (fun n ↦ (F.γ j) ^ n) := by
        by_cases hj0 : F.γ j = 0
        · obtain ⟨_, ⟨_, _, n₀, hn₀⟩ | ⟨hpos, _⟩⟩ := F.dominant j
          · refine ⟨1, zero_lt_one, n₀, fun n hn ↦ ?_⟩
            dsimp only
            simp [hn₀ n hn, pow_nonneg (F.γ_nonneg j) n]
          · exact absurd hj0 hpos.ne'
        · have hj_pos : 0 < F.γ j := lt_of_le_of_ne (F.γ_nonneg j) (Ne.symm hj0)
          obtain ⟨c, hc, n₀, hn₀⟩ := ((F.dominant j).abs_isBigTheta_and_one_le hj_pos).1.1
          refine ⟨c, hc, n₀, fun n hn ↦ ?_⟩
          dsimp only
          rw [abs_neg]
          exact hn₀ n hn
      have hdecomp : (fun n ↦ (F.G i n : ℝ) - (F.G j n : ℝ)) =
          fun n ↦ (F.G i n : ℝ) + (-(F.G j n : ℝ)) := by
        ext n; ring
      rw [hdecomp]
      exact isBigOmegaSeq_add_of_littleO (fun n ↦ pow_nonneg hi_pos.le n)
        (fun n ↦ pow_nonneg (F.γ_nonneg j) n) hi_dom hj_O
        (isLittleOSeq_pow_of_lt (F.γ_nonneg j) hgt)

/-- For sufficiently large $n$, the integers $G_0(n), \dots, G_{d-1}(n)$ are pairwise distinct. -/
theorem eventually_injective_G :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, Function.Injective (fun i : Fin d ↦ F.G i n) := by
  have hpair : ∀ i j : Fin d, i ≠ j → ∃ n₀ : ℕ, ∀ n ≥ n₀, F.G i n ≠ F.G j n := by
    intro i j hij
    have h := F.abs_G_sub_G_isBigOmega hij
    split_ifs at h with hp
    · obtain ⟨c, hc, n₀, hn₀⟩ := h
      refine ⟨n₀, fun n hn heq ↦ ?_⟩
      have hle := hn₀ n hn
      dsimp only at hle
      simp only [heq, sub_self, abs_zero] at hle
      have hpos : 0 < c * |F.δLast| ^ n := mul_pos hc (pow_pos F.abs_δLast_pos n)
      linarith
    · obtain ⟨c, hc, n₀, hn₀⟩ := h
      refine ⟨n₀, fun n hn heq ↦ ?_⟩
      have hle := hn₀ n hn
      dsimp only at hle
      simp only [heq, sub_self, abs_zero] at hle
      have hmax_pos : 0 < max (F.γ i) (F.γ j) := by
        rcases eq_or_ne i.1 0 with hi0 | hi0
        · have hj0 : j.1 ≠ 0 := fun h0 ↦ hij (Fin.ext (hi0.trans h0.symm))
          exact lt_of_lt_of_le (F.γ_pos_of_one_le (by omega)) (le_max_right _ _)
        · exact lt_of_lt_of_le (F.γ_pos_of_one_le (by omega)) (le_max_left _ _)
      have hpos : 0 < c * (max (F.γ i) (F.γ j)) ^ n := mul_pos hc (pow_pos hmax_pos n)
      linarith
  choose N hN using fun p : {p : Fin d × Fin d // p.1 ≠ p.2} ↦ hpair p.1.1 p.1.2 p.2
  refine ⟨Finset.univ.sup N, fun n hn i j hij ↦ ?_⟩
  by_contra hne
  exact hN ⟨(i, j), hne⟩ n (Finset.le_sup (Finset.mem_univ ⟨(i, j), hne⟩) |>.trans hn) hij

end SplitRecurrenceFamily

/-! ### Concrete Non-Degenerate Intended-Domain Witness ($d = 4$) -/

private noncomputable def linRecOfRoot (a : ℤ) : LinearRecurrence ℤ where
  order := 1
  coeffs := ![a]

private lemma linRecOfRoot_isSolution (a : ℤ) :
    (linRecOfRoot a).IsSolution (fun n ↦ a ^ n) := by
  intro n
  change a ^ (n + (linRecOfRoot a).order) =
    ∑ i : Fin (linRecOfRoot a).order, (linRecOfRoot a).coeffs i * a ^ (n + i)
  rw [Finset.sum_fin_eq_sum_range]
  simp [linRecOfRoot, pow_succ']

private lemma linRecOfRoot_separable (a : ℤ) :
    ((linRecOfRoot a).charPoly.map (Int.castRingHom ℂ)).Separable := by
  have hcp : (linRecOfRoot a).charPoly = X - C a := by
    simp only [LinearRecurrence.charPoly]
    rw [Finset.sum_fin_eq_sum_range]
    simp [linRecOfRoot, monomial_one_one_eq_X]
  rw [hcp, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C, eq_intCast]
  exact separable_X_sub_C

private noncomputable def linRecOfTwoRoots (a b : ℤ) : LinearRecurrence ℤ where
  order := 2
  coeffs := ![-a * b, a + b]

private lemma linRecOfTwoRoots_isSolution (a b : ℤ) :
    (linRecOfTwoRoots a b).IsSolution (fun n ↦ a ^ n + b ^ n) := by
  intro n
  change a ^ (n + (linRecOfTwoRoots a b).order) + b ^ (n + (linRecOfTwoRoots a b).order) =
    ∑ i : Fin (linRecOfTwoRoots a b).order,
      (linRecOfTwoRoots a b).coeffs i * (a ^ (n + i) + b ^ (n + i))
  rw [Finset.sum_fin_eq_sum_range]
  simp [linRecOfTwoRoots, Finset.sum_range_succ]
  ring

private lemma linRecOfTwoRoots_separable {a b : ℤ} (hab : a ≠ b) :
    ((linRecOfTwoRoots a b).charPoly.map (Int.castRingHom ℂ)).Separable := by
  have hcp : (linRecOfTwoRoots a b).charPoly = X ^ 2 - (C (a + b) * X + C (-a * b)) := by
    ext k
    simp only [LinearRecurrence.charPoly]
    rw [Finset.sum_fin_eq_sum_range]
    simp only [linRecOfTwoRoots, Finset.sum_range_succ, Finset.sum_range_zero, Nat.ofNat_pos,
      ↓reduceDIte, Nat.one_lt_ofNat, coeff_sub, coeff_X_pow, coeff_monomial, coeff_add,
      coeff_C_mul, coeff_X, coeff_C, zero_add]
    rcases k with _ | _ | _ | k <;> simp
  rw [hcp]
  have hfac :
      ((X ^ 2 - (C (a + b) * X + C (-a * b))).map (Int.castRingHom ℂ)) =
        (X - C (a : ℂ)) * (X - C (b : ℂ)) := by
    simp [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_add,
      Polynomial.map_mul]
    ring
  rw [hfac]
  refine Polynomial.Separable.mul separable_X_sub_C separable_X_sub_C ?_
  have hne : (b : ℂ) - a ≠ 0 := sub_ne_zero.mpr (Int.cast_injective.ne hab.symm)
  refine ⟨C ((b - a : ℂ)⁻¹), -C ((b - a : ℂ)⁻¹), ?_⟩
  have h1 : C ((b - a : ℂ)⁻¹) * (X - C (a : ℂ)) + -C ((b - a : ℂ)⁻¹) * (X - C (b : ℂ)) =
      C ((b - a : ℂ)⁻¹ * ((b : ℂ) - a)) := by
    simp only [map_mul, map_sub]
    ring
  rw [h1, inv_mul_cancel₀ hne, map_one]

/-- Concrete non-degenerate degree-$4$ family $G_1(n) = 0$, $G_2(n) = 3^n$,
$G_3(n) = 10^n + 1$, $G_4(n) = 10^n + 2^n$ with dominant roots $(0, 3, 10, 10)$,
leading coefficients $(0, 1, 1, 1)$, and second dominant roots $\delta_3 = 1$, $\delta_4 = 2$
satisfying $1 < 2 < 3$ and $3^2 = 9 < 20 = 10 \cdot 2$. -/
@[expose] noncomputable def exampleSplitRecurrenceFamily : SplitRecurrenceFamily 4 where
  hd := le_rfl
  G := ![fun _ ↦ 0, fun n ↦ 3 ^ n, fun n ↦ 10 ^ n + 1, fun n ↦ 10 ^ n + 2 ^ n]
  γ := ![0, 3, 10, 10]
  g := ![0, 1, 1, 1]
  δPenult := 1
  δLast := 2
  hPenult := 1
  hLast := 1
  γ_zero_nonneg := by norm_num
  γ_strictMono := by
    intro i hi
    rcases i with _ | _ | _ | i <;> simp_all <;> norm_num <;> omega
  γ_penult_eq_last := by norm_num
  dominant := by
    intro i
    fin_cases i
    · refine ⟨⟨linRecOfRoot 0, ?_, linRecOfRoot_separable 0⟩, Or.inl ⟨rfl, rfl, 0, fun _ _ ↦ rfl⟩⟩
      intro n
      change (0 : ℤ) = ∑ i : Fin (linRecOfRoot 0).order, (linRecOfRoot 0).coeffs i * (0 : ℤ)
      rw [Finset.sum_fin_eq_sum_range]
      simp [linRecOfRoot]
    · refine ⟨⟨linRecOfRoot 3, linRecOfRoot_isSolution 3, linRecOfRoot_separable 3⟩,
        Or.inr ⟨by norm_num, one_ne_zero, 0, le_rfl, by norm_num, 1, zero_lt_one, 0, fun n _ ↦ ?_⟩⟩
      simp
    · refine ⟨⟨linRecOfTwoRoots 10 1, ?_, linRecOfTwoRoots_separable (by norm_num)⟩,
        Or.inr ⟨by norm_num, one_ne_zero, 1, zero_le_one, by norm_num, 1, zero_lt_one, 0,
          fun n _ ↦ ?_⟩⟩
      · simpa using linRecOfTwoRoots_isSolution 10 1
      · change |((10 : ℤ) ^ n + 1 : ℤ) - (1 : ℝ) * (10 : ℝ) ^ n| ≤ 1 * (1 : ℝ) ^ n
        push_cast
        simp [abs_of_nonneg]
    · refine ⟨⟨linRecOfTwoRoots 10 2, linRecOfTwoRoots_isSolution 10 2,
        linRecOfTwoRoots_separable (by norm_num)⟩,
        Or.inr ⟨by norm_num, one_ne_zero, 2, by norm_num, by norm_num, 1, zero_lt_one, 0,
          fun n _ ↦ ?_⟩⟩
      change |((10 : ℤ) ^ n + 2 ^ n : ℤ) - (1 : ℝ) * (10 : ℝ) ^ n| ≤ 1 * (2 : ℝ) ^ n
      push_cast
      simp [abs_of_nonneg]
  g_penult_eq_last := by norm_num
  twoTermPenult := by
    refine ⟨⟨linRecOfTwoRoots 10 1, ?_, linRecOfTwoRoots_separable (by norm_num)⟩,
      by norm_num, one_ne_zero, by norm_num,
      Or.inr ⟨one_ne_zero, one_ne_zero, 0, le_rfl, by norm_num, 1, zero_lt_one, 0, fun n _ ↦ ?_⟩⟩
    · simpa using linRecOfTwoRoots_isSolution 10 1
    · change |((10 : ℤ) ^ n + 1 : ℤ) - (1 : ℝ) * (10 : ℝ) ^ n - 1 * (1 : ℝ) ^ n| ≤
        1 * (0 : ℝ) ^ n
      push_cast
      simp
  twoTermLast := by
    refine ⟨⟨linRecOfTwoRoots 10 2, linRecOfTwoRoots_isSolution 10 2,
      linRecOfTwoRoots_separable (by norm_num)⟩,
      by norm_num, one_ne_zero, by norm_num,
      Or.inr ⟨by norm_num, one_ne_zero, 0, le_rfl, by norm_num, 1, zero_lt_one, 0, fun n _ ↦ ?_⟩⟩
    change |((10 : ℤ) ^ n + 2 ^ n : ℤ) - (1 : ℝ) * (10 : ℝ) ^ n - 1 * (2 : ℝ) ^ n| ≤
      1 * (0 : ℝ) ^ n
    push_cast
    simp
  abs_δPenult_lt_abs_δLast := by norm_num
  abs_δLast_lt_γAnte := by norm_num
  sq_γAnte_lt_γ_mul_abs_δLast := by norm_num

/-- Concrete non-degenerate degree-$4$ family with negative second dominant root $\delta_4 = -2$:
$G_1(n) = 0$, $G_2(n) = 3^n$, $G_3(n) = 10^n + 1$, $G_4(n) = 10^n + (-2)^n$. -/
@[expose] noncomputable def exampleSplitRecurrenceFamilyNeg : SplitRecurrenceFamily 4 where
  hd := le_rfl
  G := ![fun _ ↦ 0, fun n ↦ 3 ^ n, fun n ↦ 10 ^ n + 1, fun n ↦ 10 ^ n + (-2 : ℤ) ^ n]
  γ := ![0, 3, 10, 10]
  g := ![0, 1, 1, 1]
  δPenult := 1
  δLast := -2
  hPenult := 1
  hLast := 1
  γ_zero_nonneg := by norm_num
  γ_strictMono := by
    intro i hi
    rcases i with _ | _ | _ | i <;> simp_all <;> norm_num <;> omega
  γ_penult_eq_last := by norm_num
  dominant := by
    intro i
    fin_cases i
    · refine ⟨⟨linRecOfRoot 0, ?_, linRecOfRoot_separable 0⟩, Or.inl ⟨rfl, rfl, 0, fun _ _ ↦ rfl⟩⟩
      intro n
      change (0 : ℤ) = ∑ i : Fin (linRecOfRoot 0).order, (linRecOfRoot 0).coeffs i * (0 : ℤ)
      rw [Finset.sum_fin_eq_sum_range]
      simp [linRecOfRoot]
    · refine ⟨⟨linRecOfRoot 3, linRecOfRoot_isSolution 3, linRecOfRoot_separable 3⟩,
        Or.inr ⟨by norm_num, one_ne_zero, 0, le_rfl, by norm_num, 1, zero_lt_one, 0, fun n _ ↦ ?_⟩⟩
      simp
    · refine ⟨⟨linRecOfTwoRoots 10 1, ?_, linRecOfTwoRoots_separable (by norm_num)⟩,
        Or.inr ⟨by norm_num, one_ne_zero, 1, zero_le_one, by norm_num, 1, zero_lt_one, 0,
          fun n _ ↦ ?_⟩⟩
      · simpa using linRecOfTwoRoots_isSolution 10 1
      · change |((10 : ℤ) ^ n + 1 : ℤ) - (1 : ℝ) * (10 : ℝ) ^ n| ≤ 1 * (1 : ℝ) ^ n
        push_cast
        simp [abs_of_nonneg]
    · refine ⟨⟨linRecOfTwoRoots 10 (-2), linRecOfTwoRoots_isSolution 10 (-2),
        linRecOfTwoRoots_separable (by norm_num)⟩,
        Or.inr ⟨by norm_num, one_ne_zero, 2, by norm_num, by norm_num, 1, zero_lt_one, 0,
          fun n _ ↦ ?_⟩⟩
      change |((10 : ℤ) ^ n + (-2 : ℤ) ^ n : ℤ) - (1 : ℝ) * (10 : ℝ) ^ n| ≤ 1 * (2 : ℝ) ^ n
      push_cast
      have h1 : (10 : ℝ) ^ n + (-2 : ℝ) ^ n - 1 * (10 : ℝ) ^ n = (-2 : ℝ) ^ n := by ring
      rw [h1, abs_pow]
      norm_num
  g_penult_eq_last := by norm_num
  twoTermPenult := by
    refine ⟨⟨linRecOfTwoRoots 10 1, ?_, linRecOfTwoRoots_separable (by norm_num)⟩,
      by norm_num, one_ne_zero, by norm_num,
      Or.inr ⟨one_ne_zero, one_ne_zero, 0, le_rfl, by norm_num, 1, zero_lt_one, 0, fun n _ ↦ ?_⟩⟩
    · simpa using linRecOfTwoRoots_isSolution 10 1
    · change |((10 : ℤ) ^ n + 1 : ℤ) - (1 : ℝ) * (10 : ℝ) ^ n - 1 * (1 : ℝ) ^ n| ≤
        1 * (0 : ℝ) ^ n
      push_cast
      simp
  twoTermLast := by
    refine ⟨⟨linRecOfTwoRoots 10 (-2), linRecOfTwoRoots_isSolution 10 (-2),
      linRecOfTwoRoots_separable (by norm_num)⟩,
      by norm_num, one_ne_zero, by norm_num,
      Or.inr ⟨by norm_num, one_ne_zero, 0, le_rfl, by norm_num, 1, zero_lt_one, 0, fun n _ ↦ ?_⟩⟩
    change |((10 : ℤ) ^ n + (-2 : ℤ) ^ n : ℤ) - (1 : ℝ) * (10 : ℝ) ^ n -
        (1 : ℝ) * (-2 : ℝ) ^ n| ≤ 1 * (0 : ℝ) ^ n
    push_cast
    simp
  abs_δPenult_lt_abs_δLast := by norm_num
  abs_δLast_lt_γAnte := by norm_num
  sq_γAnte_lt_γ_mul_abs_δLast := by norm_num

/-- Concrete non-degenerate witness for `IsSimpleTwoTermRecurrence`:
$G(n) = 10^n + 2^n$ with $\gamma = 10$, $g = 1$, $\delta = 2$, $h = 1$. -/
theorem example_isSimpleTwoTermRecurrence :
    IsSimpleTwoTermRecurrence (fun n ↦ (10 : ℤ) ^ n + 2 ^ n) 10 1 2 1 :=
  exampleSplitRecurrenceFamily.twoTermLast

end Papers.arxiv_2406_01111
