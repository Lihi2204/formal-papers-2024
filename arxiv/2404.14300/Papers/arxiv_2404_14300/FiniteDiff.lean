module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jared Coleman, Dmitry Ivanov, Evangelos
   Kranakis, Danny Krizanc, Oscar Morales-Ponce, "Linear Search for an Escaping Target with
   Unknown Speed", arXiv:2404.14300, https://arxiv.org/abs/2404.14300. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Backward Differences, Summation by Parts, and Square-Root Derivative Bounds

This module formalizes the finite-difference calculus lemmas from Section 2.2 of
J. Coleman, D. Ivanov, E. Kranakis, D. Krizanc, and O. Morales-Ponce,
*Linear Search for an Escaping Target with Unknown Speed* (`arXiv:2404.14300`).

## Main definitions

- `backDiff`: the `n`-th backward difference `f^{<n>}(x)` defined recursively by
  `f^{<0>}(x) = f(x)` and `f^{<n+1>}(x) = f^{<n>}(x) - f^{<n>}(x - 1)` (`main.tex:535-538`).
- `sqrtDerivCoeff`: positive coefficients `c_k` in the `k`-th derivative formula
  `(√·)^{(k)}(x) = (-1)^{k+1} c_k x^{1/2 - k}` for `k ≥ 1` and `x > 0`.

## Main results

- `backDiff_add` and `iteratedDeriv_backDiff_eq_of_pos`: additivity of backward differences and
  commutativity of backward differences with iterated differentiation (`main.tex:543-552`).
- `sum_mul_backDiff_eq`: Lemma 8 (`lem:sum_decomp`), discrete summation by parts for `f^{<m>}`.
- `sqrt_backDiff_iteratedDeriv_nonneg`: Lemma 9 (`lem:no_speed:upper:diff_deriv_positivity`),
  sign positivity of `(-1)^{k+1} f^{(k-m)<m>}(x)` for `f(x) = √x` and `x > m`.
- `sqrt_backDiff_bounds`: Lemma 10 (`lem:no_speed:upper:diff_bounds`), two-sided derivative bounds
  `(-1)^{k+1} f^{(k)}(x - k/2) ≤ (-1)^{k+1} f^{<k>}(x) ≤ (-1)^{k+1} f^{(k)}(x - k)` for `x > k`.
-/

public section

namespace Papers.arxiv_2404_14300

/-! ### Backward Differences (`main.tex:535-552`) -/

/-- The `n`-th backward difference `f^{<n>}(x)` (`main.tex:535-538`), defined recursively by
`backDiff 0 f x = f x` and `backDiff (n + 1) f x = backDiff n f x - backDiff n f (x - 1)`. -/
def backDiff : ℕ → (ℝ → ℝ) → ℝ → ℝ
  | 0, f, x => f x
  | n + 1, f, x => backDiff n f x - backDiff n f (x - 1)

@[simp]
theorem backDiff_zero (f : ℝ → ℝ) (x : ℝ) : backDiff 0 f x = f x := by rfl

theorem backDiff_succ (n : ℕ) (f : ℝ → ℝ) (x : ℝ) :
    backDiff (n + 1) f x = backDiff n f x - backDiff n f (x - 1) := by rfl

theorem backDiff_one (f : ℝ → ℝ) (x : ℝ) : backDiff 1 f x = f x - f (x - 1) := by rfl

theorem backDiff_two (f : ℝ → ℝ) (x : ℝ) :
    backDiff 2 f x = f x - 2 * f (x - 1) + f (x - 2) := by
  simp only [backDiff_succ, backDiff_zero]
  have h : x - 1 - 1 = x - 2 := by ring
  rw [h]
  ring

/-- Composition of backward differences is additive: `(f^{<a>})^{<b>} = f^{<a+b>}`
(`main.tex:543`). -/
theorem backDiff_add (a b : ℕ) (f : ℝ → ℝ) (x : ℝ) :
    backDiff b (backDiff a f) x = backDiff (a + b) f x := by
  induction b generalizing x with
  | zero => simp [backDiff_zero]
  | succ b ih =>
    rw [backDiff_succ, ih x, ih (x - 1), ← Nat.add_assoc, backDiff_succ]

theorem backDiff_comp_add (n : ℕ) (f : ℝ → ℝ) (c x : ℝ) :
    backDiff n (fun t ↦ f (t + c)) x = backDiff n f (x + c) := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    rw [backDiff_succ, backDiff_succ, ih x, ih (x - 1)]
    have h : x - 1 + c = x + c - 1 := by ring
    rw [h]

theorem backDiff_const_mul (n : ℕ) (c : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    backDiff n (fun t ↦ c * f t) x = c * backDiff n f x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    rw [backDiff_succ, backDiff_succ, ih x, ih (x - 1)]
    ring

theorem hasDerivAt_backDiff_one {f : ℝ → ℝ} {f'₁ f'₂ x : ℝ}
    (h₁ : HasDerivAt f f'₁ x) (h₂ : HasDerivAt f f'₂ (x - 1)) :
    HasDerivAt (backDiff 1 f) (f'₁ - f'₂) x := by
  have hshift : HasDerivAt (fun t : ℝ ↦ f (t - 1)) f'₂ x := by
    have hsub : HasDerivAt (fun t : ℝ ↦ t - 1) 1 x := (hasDerivAt_id x).sub_const 1
    have hc := h₂.comp x hsub
    rw [mul_one] at hc
    exact hc
  have hdiff := h₁.sub hshift
  exact hdiff

/-- First-order commutativity `(f^{<1>})'(x) = (f')^{<1>}(x)` (`main.tex:546-550`). -/
theorem deriv_backDiff_one {f : ℝ → ℝ} {x : ℝ}
    (h₁ : DifferentiableAt ℝ f x) (h₂ : DifferentiableAt ℝ f (x - 1)) :
    deriv (backDiff 1 f) x = backDiff 1 (deriv f) x :=
  (hasDerivAt_backDiff_one h₁.hasDerivAt h₂.hasDerivAt).deriv

theorem hasDerivAt_backDiff {f : ℝ → ℝ} (n : ℕ) {x : ℝ}
    (hf : ∀ j ≤ n, DifferentiableAt ℝ f (x - (j : ℝ))) :
    HasDerivAt (backDiff n f) (backDiff n (deriv f) x) x := by
  induction n generalizing x with
  | zero =>
    have h0 : DifferentiableAt ℝ f x := by simpa using hf 0 le_rfl
    exact h0.hasDerivAt
  | succ n ih =>
    have h₁ : HasDerivAt (backDiff n f) (backDiff n (deriv f) x) x :=
      ih fun j hj ↦ hf j (Nat.le_succ_of_le hj)
    have h₂ : HasDerivAt (backDiff n f) (backDiff n (deriv f) (x - 1)) (x - 1) := by
      refine ih fun j hj ↦ ?_
      have hsub : x - 1 - (j : ℝ) = x - ((j + 1 : ℕ) : ℝ) := by push_cast; ring
      rw [hsub]
      exact hf (j + 1) (Nat.succ_le_succ hj)
    have hshift : HasDerivAt (fun t : ℝ ↦ backDiff n f (t - 1))
        (backDiff n (deriv f) (x - 1)) x := by
      have hsub : HasDerivAt (fun t : ℝ ↦ t - 1) 1 x := (hasDerivAt_id x).sub_const 1
      have hc := h₂.comp x hsub
      rw [mul_one] at hc
      exact hc
    exact h₁.sub hshift

theorem differentiableAt_backDiff {f : ℝ → ℝ} (n : ℕ) {x : ℝ}
    (hf : ∀ j ≤ n, DifferentiableAt ℝ f (x - (j : ℝ))) :
    DifferentiableAt ℝ (backDiff n f) x :=
  (hasDerivAt_backDiff n hf).differentiableAt

theorem deriv_backDiff {f : ℝ → ℝ} (n : ℕ) {x : ℝ}
    (hf : ∀ j ≤ n, DifferentiableAt ℝ f (x - (j : ℝ))) :
    deriv (backDiff n f) x = backDiff n (deriv f) x :=
  (hasDerivAt_backDiff n hf).deriv

/-- Commutativity of iterated derivatives and backward differences on `(b, ∞)`
(`main.tex:551-552`): `(f^{<b>})^{(a)}(x) = (f^{(a)})^{<b>}(x)` for `x > b` whenever every
iterated derivative of `f` is differentiable on `(0, ∞)`. -/
theorem iteratedDeriv_backDiff_eq_of_pos {f : ℝ → ℝ}
    (hf : ∀ (r : ℕ) (y : ℝ), 0 < y → DifferentiableAt ℝ (iteratedDeriv r f) y)
    (a b : ℕ) {x : ℝ} (hx : (b : ℝ) < x) :
    iteratedDeriv a (backDiff b f) x = backDiff b (iteratedDeriv a f) x := by
  induction a generalizing x with
  | zero => simp
  | succ a ih =>
    rw [iteratedDeriv_succ]
    have hEq : iteratedDeriv a (backDiff b f) =ᶠ[nhds x] backDiff b (iteratedDeriv a f) := by
      filter_upwards [Ioi_mem_nhds hx] with y hy
      exact ih hy
    rw [hEq.deriv_eq, deriv_backDiff]
    · rw [← iteratedDeriv_succ]
    · intro j hj
      refine hf a (x - (j : ℝ)) ?_
      have hjr : (j : ℝ) ≤ (b : ℝ) := Nat.cast_le.mpr hj
      linarith

/-! ### Summation by Parts (Lemma 8, `lem:sum_decomp`) -/

/-- **Lemma 8** (`lem:sum_decomp`, `main.tex:554-575`): discrete summation by parts for
backward differences,
`∑_{j=0}^n g(j) f^{<m>}(j) = G(n) f^{<m>}(n) - ∑_{j=0}^{n-1} G(j) f^{<m+1>}(j + 1)`,
where `G(k) = ∑_{j=0}^k g(j)`. -/
theorem sum_mul_backDiff_eq (f : ℝ → ℝ) (g : ℕ → ℝ) (n m : ℕ) :
    ∑ j ∈ Finset.range (n + 1), g j * backDiff m f (j : ℝ) =
      (∑ j ∈ Finset.range (n + 1), g j) * backDiff m f (n : ℝ) -
        ∑ j ∈ Finset.range n,
          (∑ k ∈ Finset.range (j + 1), g k) * backDiff (m + 1) f ((j : ℝ) + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_range_succ (fun j ↦
      (∑ k ∈ Finset.range (j + 1), g k) * backDiff (m + 1) f ((j : ℝ) + 1)),
      Finset.sum_range_succ g (n + 1)]
    have hdiff : backDiff (m + 1) f ((n : ℝ) + 1) =
        backDiff m f ((n : ℝ) + 1) - backDiff m f (n : ℝ) := by
      rw [backDiff_succ]
      have hsub : (n : ℝ) + 1 - 1 = (n : ℝ) := by ring
      rw [hsub]
    rw [hdiff]
    push_cast
    ring

/-! ### Iterated Derivatives of `Real.sqrt` on `(0, ∞)` -/

/-- Positive magnitude coefficient `c_k` in `(√·)^{(k)}(x) = (-1)^{k+1} c_k x^{1/2 - k}` for
`k ≥ 1` (`c_1 = 1/2`, `c_2 = 1/4`, `c_{k+1} = (k - 1/2) c_k`). -/
noncomputable def sqrtDerivCoeff : ℕ → ℝ
  | 0 => 1
  | 1 => 1 / 2
  | k + 2 => ((k : ℝ) + 1 / 2) * sqrtDerivCoeff (k + 1)

theorem sqrtDerivCoeff_one : sqrtDerivCoeff 1 = 1 / 2 := by rfl

theorem sqrtDerivCoeff_two : sqrtDerivCoeff 2 = 1 / 4 := by
  simp only [sqrtDerivCoeff, Nat.cast_zero]
  norm_num

theorem sqrtDerivCoeff_pos (k : ℕ) : 0 < sqrtDerivCoeff k := by
  induction k with
  | zero => norm_num [sqrtDerivCoeff]
  | succ k ih =>
    cases k with
    | zero => norm_num [sqrtDerivCoeff]
    | succ k =>
      unfold sqrtDerivCoeff
      have h1 : (0 : ℝ) < (k : ℝ) + 1 / 2 := by positivity
      exact mul_pos h1 ih

/-- Closed-form `k`-th derivative of `Real.sqrt` for `k ≥ 1` and `x > 0`:
`(√·)^{(k)}(x) = (-1)^{k+1} * c_k * x^{1/2 - k}`. -/
theorem iteratedDeriv_sqrt_eq {k : ℕ} (hk : 1 ≤ k) {x : ℝ} (hx : 0 < x) :
    iteratedDeriv k Real.sqrt x =
      (-1 : ℝ) ^ (k + 1) * sqrtDerivCoeff k * x ^ ((1 / 2 : ℝ) - (k : ℝ)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  induction m generalizing x with
  | zero =>
    rw [show 0 + 1 = 1 from rfl, iteratedDeriv_succ, iteratedDeriv_zero]
    have hEq : Real.sqrt =ᶠ[nhds x] fun t : ℝ ↦ t ^ (1 / 2 : ℝ) := by
      filter_upwards [Ioi_mem_nhds hx] with t _
      exact Real.sqrt_eq_rpow t
    rw [hEq.deriv_eq, (Real.hasDerivAt_rpow_const (Or.inl (ne_of_gt hx))).deriv]
    simp only [sqrtDerivCoeff_one, Nat.cast_one]
    ring
  | succ m ih =>
    rw [show m + 1 + 1 = (m + 1) + 1 from rfl, iteratedDeriv_succ]
    have hEq : iteratedDeriv (m + 1) Real.sqrt =ᶠ[nhds x]
        fun t : ℝ ↦ (-1 : ℝ) ^ (m + 1 + 1) * sqrtDerivCoeff (m + 1) *
          t ^ ((1 / 2 : ℝ) - ((m + 1 : ℕ) : ℝ)) := by
      filter_upwards [Ioi_mem_nhds hx] with t ht
      exact ih ht (by omega)
    rw [hEq.deriv_eq]
    have hd : HasDerivAt
        (fun t : ℝ ↦ (-1 : ℝ) ^ (m + 1 + 1) * sqrtDerivCoeff (m + 1) *
          t ^ ((1 / 2 : ℝ) - ((m + 1 : ℕ) : ℝ)))
        ((-1 : ℝ) ^ (m + 1 + 1) * sqrtDerivCoeff (m + 1) *
          (((1 / 2 : ℝ) - ((m + 1 : ℕ) : ℝ)) *
            x ^ (((1 / 2 : ℝ) - ((m + 1 : ℕ) : ℝ)) - 1))) x :=
      (Real.hasDerivAt_rpow_const (Or.inl (ne_of_gt hx))).const_mul _
    rw [hd.deriv]
    have hexp : (1 / 2 : ℝ) - ((m + 1 : ℕ) : ℝ) - 1 = (1 / 2 : ℝ) - ((m + 2 : ℕ) : ℝ) := by
      push_cast; ring
    rw [hexp]
    have hcoeff : sqrtDerivCoeff (m + 2) = ((m : ℝ) + 1 / 2) * sqrtDerivCoeff (m + 1) := rfl
    rw [hcoeff]
    have hneg : (1 / 2 : ℝ) - ((m + 1 : ℕ) : ℝ) = -((m : ℝ) + 1 / 2) := by
      push_cast; ring
    rw [hneg]
    ring

theorem iteratedDeriv_one_sqrt {x : ℝ} (hx : 0 < x) :
    iteratedDeriv 1 Real.sqrt x = 1 / (2 * Real.sqrt x) := by
  rw [iteratedDeriv_sqrt_eq le_rfl hx, sqrtDerivCoeff_one]
  have h1 : (1 / 2 : ℝ) - (1 : ℕ) = -(1 / 2 : ℝ) := by norm_num
  rw [h1, Real.rpow_neg (le_of_lt hx), ← Real.sqrt_eq_rpow]
  norm_num
  ring

theorem iteratedDeriv_two_sqrt {x : ℝ} (hx : 0 < x) :
    iteratedDeriv 2 Real.sqrt x = -(1 / 4) * x ^ (-(3 / 2 : ℝ)) := by
  rw [iteratedDeriv_sqrt_eq (by omega) hx, sqrtDerivCoeff_two]
  have h1 : (1 / 2 : ℝ) - ((2 : ℕ) : ℝ) = -(3 / 2 : ℝ) := by norm_num
  rw [h1]
  norm_num

theorem differentiableAt_iteratedDeriv_sqrt (r : ℕ) {x : ℝ} (hx : 0 < x) :
    DifferentiableAt ℝ (iteratedDeriv r Real.sqrt) x := by
  cases r with
  | zero =>
    rw [iteratedDeriv_zero]
    have hEq : Real.sqrt =ᶠ[nhds x] fun t : ℝ ↦ t ^ (1 / 2 : ℝ) := by
      filter_upwards [Ioi_mem_nhds hx] with t _
      exact Real.sqrt_eq_rpow t
    exact ((Real.hasDerivAt_rpow_const
      (Or.inl (ne_of_gt hx))).differentiableAt).congr_of_eventuallyEq hEq
  | succ k =>
    have hEq : iteratedDeriv (k + 1) Real.sqrt =ᶠ[nhds x]
        fun t : ℝ ↦ (-1 : ℝ) ^ (k + 1 + 1) * sqrtDerivCoeff (k + 1) *
          t ^ ((1 / 2 : ℝ) - ((k + 1 : ℕ) : ℝ)) := by
      filter_upwards [Ioi_mem_nhds hx] with t ht
      exact iteratedDeriv_sqrt_eq (Nat.succ_pos k) ht
    have hd : DifferentiableAt ℝ
        (fun t : ℝ ↦ (-1 : ℝ) ^ (k + 1 + 1) * sqrtDerivCoeff (k + 1) *
          t ^ ((1 / 2 : ℝ) - ((k + 1 : ℕ) : ℝ))) x :=
      ((Real.hasDerivAt_rpow_const (Or.inl (ne_of_gt hx))).const_mul _).differentiableAt
    exact hd.congr_of_eventuallyEq hEq

/-- Commutativity of `iteratedDeriv` and `backDiff` specifically for `Real.sqrt` on `(b, ∞)`. -/
theorem iteratedDeriv_backDiff_sqrt (a b : ℕ) {x : ℝ} (hx : (b : ℝ) < x) :
    iteratedDeriv a (backDiff b Real.sqrt) x = backDiff b (iteratedDeriv a Real.sqrt) x :=
  iteratedDeriv_backDiff_eq_of_pos (fun r _ hy ↦ differentiableAt_iteratedDeriv_sqrt r hy) a b hx

theorem differentiableAt_backDiff_iteratedDeriv_sqrt (a b : ℕ) {x : ℝ} (hx : (b : ℝ) < x) :
    DifferentiableAt ℝ (backDiff b (iteratedDeriv a Real.sqrt)) x :=
  differentiableAt_backDiff b fun j hj ↦
    differentiableAt_iteratedDeriv_sqrt a (by
      have hjr : (j : ℝ) ≤ (b : ℝ) := Nat.cast_le.mpr hj
      linarith)

theorem deriv_backDiff_iteratedDeriv_sqrt (a b : ℕ) {x : ℝ} (hx : (b : ℝ) < x) :
    deriv (backDiff b (iteratedDeriv a Real.sqrt)) x =
      backDiff b (iteratedDeriv (a + 1) Real.sqrt) x := by
  rw [deriv_backDiff b, ← iteratedDeriv_succ]
  intro j hj
  refine differentiableAt_iteratedDeriv_sqrt a ?_
  have hjr : (j : ℝ) ≤ (b : ℝ) := Nat.cast_le.mpr hj
  linarith

/-! ### Positivity of Mixed Differences and Derivatives (Lemma 9) -/

/-- **Lemma 9** (`lem:no_speed:upper:diff_deriv_positivity`, `main.tex:577-597`):
for `f(x) = √x`, any `k ≥ 1`, and any `0 ≤ m ≤ k`,
`(-1)^{k+1} f^{(k-m)<m>}(x) ≥ 0` for all `x > m`. -/
theorem sqrt_backDiff_iteratedDeriv_nonneg {k m : ℕ} (hk : 1 ≤ k) (hmk : m ≤ k)
    {x : ℝ} (hx : (m : ℝ) < x) :
    0 ≤ (-1 : ℝ) ^ (k + 1) * backDiff m (iteratedDeriv (k - m) Real.sqrt) x := by
  induction m generalizing x with
  | zero =>
    simp only [Nat.cast_zero, backDiff_zero, Nat.sub_zero] at hx ⊢
    rw [iteratedDeriv_sqrt_eq hk hx, ← mul_assoc, ← mul_assoc]
    have hsign : (-1 : ℝ) ^ (k + 1) * (-1 : ℝ) ^ (k + 1) = 1 := by
      rw [← pow_add, ← two_mul, pow_mul]
      norm_num
    rw [hsign, one_mul]
    exact le_of_lt (mul_pos (sqrtDerivCoeff_pos k) (Real.rpow_pos_of_pos hx _))
  | succ m ih =>
    have hmk' : m ≤ k := Nat.le_of_succ_le hmk
    let g : ℝ → ℝ := fun t ↦
      (-1 : ℝ) ^ (k + 1) * backDiff m (iteratedDeriv (k - (m + 1)) Real.sqrt) t
    have hg_diff : ∀ t ∈ Set.Ioi (m : ℝ), DifferentiableAt ℝ g t := by
      intro t ht
      exact (differentiableAt_backDiff_iteratedDeriv_sqrt (k - (m + 1)) m ht).const_mul _
    have hg_deriv : ∀ t ∈ Set.Ioi (m : ℝ), 0 ≤ deriv g t := by
      intro t ht
      have hd : deriv g t =
          (-1 : ℝ) ^ (k + 1) *
            deriv (backDiff m (iteratedDeriv (k - (m + 1)) Real.sqrt)) t :=
        deriv_const_mul _ (differentiableAt_backDiff_iteratedDeriv_sqrt (k - (m + 1)) m ht)
      rw [hd, deriv_backDiff_iteratedDeriv_sqrt (k - (m + 1)) m ht]
      have hsub : k - (m + 1) + 1 = k - m := by omega
      rw [hsub]
      exact ih hmk' ht
    have hg_mono : MonotoneOn g (Set.Ioi (m : ℝ)) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ioi (m : ℝ)) ?_ ?_ ?_
      · exact fun t ht ↦ (hg_diff t ht).continuousAt.continuousWithinAt
      · rw [interior_Ioi]
        exact fun t ht ↦ (hg_diff t ht).differentiableWithinAt
      · rw [interior_Ioi]
        exact hg_deriv
    have hx1 : (m : ℝ) < x - 1 := by push_cast at hx; linarith
    have hx0 : (m : ℝ) < x := by push_cast at hx; linarith
    have hle : g (x - 1) ≤ g x := hg_mono hx1 hx0 (by linarith)
    change (-1 : ℝ) ^ (k + 1) * backDiff m (iteratedDeriv (k - (m + 1)) Real.sqrt) (x - 1) ≤
      (-1 : ℝ) ^ (k + 1) * backDiff m (iteratedDeriv (k - (m + 1)) Real.sqrt) x at hle
    rw [backDiff_succ]
    linarith

/-- Equivalent ordering of Lemma 9 (`iteratedDeriv` outside `backDiff`). -/
theorem sqrt_iteratedDeriv_backDiff_nonneg {k m : ℕ} (hk : 1 ≤ k) (hmk : m ≤ k)
    {x : ℝ} (hx : (m : ℝ) < x) :
    0 ≤ (-1 : ℝ) ^ (k + 1) * iteratedDeriv (k - m) (backDiff m Real.sqrt) x := by
  rw [iteratedDeriv_backDiff_sqrt (k - m) m hx]
  exact sqrt_backDiff_iteratedDeriv_nonneg hk hmk hx

/-! ### Derivative Bounds for Backward Differences of `Real.sqrt` (Lemma 10) -/

/-- Upper one-step comparison: if `g'` is antitone on `(a, ∞)`, then `g(t) - g(t - 1) ≤ g'(t - 1)`
for `t > a + 1`. -/
private theorem sub_le_deriv_of_antitoneOn_deriv {g : ℝ → ℝ} {a t : ℝ}
    (ht : a + 1 < t)
    (hg : ∀ y ∈ Set.Ioi a, DifferentiableAt ℝ g y)
    (hanti : AntitoneOn (deriv g) (Set.Ioi a)) :
    g t - g (t - 1) ≤ deriv g (t - 1) := by
  have hsub : t - 1 < t := by linarith
  have hcont : ContinuousOn g (Set.Icc (t - 1) t) := fun y hy ↦
    (hg y (Set.mem_Ioi.mpr (by linarith [hy.1]))).continuousAt.continuousWithinAt
  have hdiff : ∀ y ∈ Set.Ioo (t - 1) t, HasDerivAt g (deriv g y) y := fun y hy ↦
    (hg y (Set.mem_Ioi.mpr (by linarith [hy.1]))).hasDerivAt
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope g (deriv g) hsub hcont hdiff
  have h1 : t - (t - 1) = 1 := by ring
  rw [h1, div_one] at hslope
  rw [← hslope]
  exact hanti (Set.mem_Ioi.mpr (by linarith)) (Set.mem_Ioi.mpr (by linarith [hc.1]))
    (le_of_lt hc.1)

/-- Lower one-step comparison: if `g'` is convex on `(a, ∞)`, then
`g'(t - 1 / 2) ≤ g(t) - g(t - 1)` for `t > a + 1` (`main.tex:628-634`). -/
private theorem deriv_mid_le_sub_of_convexOn_deriv {g : ℝ → ℝ} {a t : ℝ}
    (ht : a + 1 < t)
    (hg : ∀ y ∈ Set.Ioi a, DifferentiableAt ℝ g y)
    (hconv : ConvexOn ℝ (Set.Ioi a) (deriv g)) :
    deriv g (t - 1 / 2) ≤ g t - g (t - 1) := by
  let m : ℝ := t - 1 / 2
  let φ : ℝ → ℝ := fun s ↦ g (m + s) - g (m - s) - 2 * s * deriv g m
  have hφ_hasDeriv : ∀ s ∈ Set.Icc (0 : ℝ) (1 / 2),
      HasDerivAt φ (deriv g (m + s) + deriv g (m - s) - 2 * deriv g m) s := by
    intro s hs
    have hplus : m + s ∈ Set.Ioi a := Set.mem_Ioi.mpr (by dsimp only [m]; linarith [hs.1])
    have hminus : m - s ∈ Set.Ioi a := Set.mem_Ioi.mpr (by dsimp only [m]; linarith [hs.2])
    have hd1 : HasDerivAt (fun r : ℝ ↦ g (m + r)) (deriv g (m + s)) s := by
      have hlin : HasDerivAt (fun r : ℝ ↦ m + r) 1 s := (hasDerivAt_id s).const_add m
      have hc := (hg (m + s) hplus).hasDerivAt.comp s hlin
      rw [mul_one] at hc
      exact hc
    have hd2 : HasDerivAt (fun r : ℝ ↦ g (m - r)) (-deriv g (m - s)) s := by
      have hlin : HasDerivAt (fun r : ℝ ↦ m - r) (-1) s := (hasDerivAt_id s).const_sub m
      have hc := (hg (m - s) hminus).hasDerivAt.comp s hlin
      rw [mul_neg_one] at hc
      exact hc
    have hd3 : HasDerivAt (fun r : ℝ ↦ 2 * r * deriv g m) (2 * deriv g m) s := by
      have hlin : HasDerivAt (fun r : ℝ ↦ (2 * deriv g m) * r) (2 * deriv g m) s := by
        simpa using (hasDerivAt_id s).const_mul (2 * deriv g m)
      have hEq : (fun r : ℝ ↦ 2 * r * deriv g m) = fun r : ℝ ↦ (2 * deriv g m) * r := by
        ext r; ring
      rwa [hEq]
    have hcomb := (hd1.sub hd2).sub hd3
    have hval : deriv g (m + s) - -deriv g (m - s) - 2 * deriv g m =
        deriv g (m + s) + deriv g (m - s) - 2 * deriv g m := by ring
    rwa [hval] at hcomb
  have hφ_mono : MonotoneOn φ (Set.Icc (0 : ℝ) (1 / 2)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 (1 / 2)) ?_ ?_ ?_
    · exact fun s hs ↦ (hφ_hasDeriv s hs).continuousAt.continuousWithinAt
    · exact fun s hs ↦
        (hφ_hasDeriv s (interior_subset hs)).differentiableAt.differentiableWithinAt
    · intro s hs
      have hs' := interior_subset hs
      rw [(hφ_hasDeriv s hs').deriv]
      have hplus : m + s ∈ Set.Ioi a := Set.mem_Ioi.mpr (by dsimp only [m]; linarith [hs'.1])
      have hminus : m - s ∈ Set.Ioi a := Set.mem_Ioi.mpr (by dsimp only [m]; linarith [hs'.2])
      have hmid := hconv.2 hplus hminus (show (0 : ℝ) ≤ 1 / 2 by norm_num)
        (show (0 : ℝ) ≤ 1 / 2 by norm_num) (by norm_num)
      have hpt : (1 / 2 : ℝ) • (m + s) + (1 / 2 : ℝ) • (m - s) = m := by
        simp only [smul_eq_mul]; ring
      rw [hpt] at hmid
      simp only [smul_eq_mul] at hmid
      linarith
  have hle : φ 0 ≤ φ (1 / 2) := hφ_mono ⟨le_rfl, by norm_num⟩ ⟨by norm_num, le_rfl⟩ (by norm_num)
  have hφ0 : φ 0 = 0 := by simp [φ]
  have hφhalf : φ (1 / 2) = g t - g (t - 1) - deriv g (t - 1 / 2) := by
    dsimp only [φ, m]
    have h1 : t - 1 / 2 + 1 / 2 = t := by ring
    have h2 : t - 1 / 2 - 1 / 2 = t - 1 := by ring
    rw [h1, h2]
    ring
  linarith

/-- Inductive invariant `S(m)` from the proof of Lemma 10 (`main.tex:608-639`). -/
private theorem sqrt_backDiff_bounds_aux {k : ℕ} (hk : 1 ≤ k) :
    ∀ m ≤ k, ∀ x : ℝ, (k : ℝ) < x →
      (-1 : ℝ) ^ (k + 1) * backDiff (k - m) (iteratedDeriv m Real.sqrt) (x - (m : ℝ) / 2) ≤
        (-1 : ℝ) ^ (k + 1) * backDiff k Real.sqrt x ∧
      (-1 : ℝ) ^ (k + 1) * backDiff k Real.sqrt x ≤
        (-1 : ℝ) ^ (k + 1) * backDiff (k - m) (iteratedDeriv m Real.sqrt) (x - (m : ℝ)) := by
  intro m hm
  induction m with
  | zero =>
    intro x _
    simp
  | succ m ih =>
    intro x hx
    have hmk : m ≤ k := Nat.le_of_succ_le hm
    obtain ⟨ih_lo, ih_hi⟩ := ih hmk x hx
    set b : ℕ := k - (m + 1)
    have hb_succ : b + 1 = k - m := by omega
    let g : ℝ → ℝ := fun t ↦ (-1 : ℝ) ^ (k + 1) * backDiff b (iteratedDeriv m Real.sqrt) t
    have hg_diff : ∀ y ∈ Set.Ioi (b : ℝ), DifferentiableAt ℝ g y := fun y hy ↦
      (differentiableAt_backDiff_iteratedDeriv_sqrt m b hy).const_mul _
    have hg_deriv : ∀ y ∈ Set.Ioi (b : ℝ),
        deriv g y = (-1 : ℝ) ^ (k + 1) * backDiff b (iteratedDeriv (m + 1) Real.sqrt) y := by
      intro y hy
      rw [deriv_const_mul _ (differentiableAt_backDiff_iteratedDeriv_sqrt m b hy),
        deriv_backDiff_iteratedDeriv_sqrt m b hy]
    have hg'_diff : ∀ y ∈ Set.Ioi (b : ℝ), DifferentiableAt ℝ (deriv g) y := by
      intro y hy
      have hEq : deriv g =ᶠ[nhds y]
          fun t ↦ (-1 : ℝ) ^ (k + 1) * backDiff b (iteratedDeriv (m + 1) Real.sqrt) t := by
        filter_upwards [Ioi_mem_nhds hy] with t ht
        exact hg_deriv t ht
      exact ((differentiableAt_backDiff_iteratedDeriv_sqrt
        (m + 1) b hy).const_mul _).congr_of_eventuallyEq hEq
    have hg_deriv2 : ∀ y ∈ Set.Ioi (b : ℝ),
        deriv (deriv g) y =
          (-1 : ℝ) ^ (k + 1) * backDiff b (iteratedDeriv (m + 2) Real.sqrt) y := by
      intro y hy
      have hEq : deriv g =ᶠ[nhds y]
          fun t ↦ (-1 : ℝ) ^ (k + 1) * backDiff b (iteratedDeriv (m + 1) Real.sqrt) t := by
        filter_upwards [Ioi_mem_nhds hy] with t ht
        exact hg_deriv t ht
      rw [hEq.deriv_eq,
        deriv_const_mul _ (differentiableAt_backDiff_iteratedDeriv_sqrt (m + 1) b hy),
        deriv_backDiff_iteratedDeriv_sqrt (m + 1) b hy]
    have hg_deriv2_nonpos : ∀ y ∈ Set.Ioi (b : ℝ), deriv (deriv g) y ≤ 0 := by
      intro y hy
      rw [hg_deriv2 y hy]
      have hpos := sqrt_backDiff_iteratedDeriv_nonneg (k := k + 1) (m := b)
        (by omega) (by omega) hy
      have hsub : k + 1 - b = m + 2 := by omega
      rw [hsub] at hpos
      have hpow : (-1 : ℝ) ^ (k + 1 + 1) = -((-1 : ℝ) ^ (k + 1)) := by
        rw [pow_succ]; ring
      rw [hpow, neg_mul] at hpos
      linarith
    have hg'_anti : AntitoneOn (deriv g) (Set.Ioi (b : ℝ)) := by
      refine antitoneOn_of_deriv_nonpos (convex_Ioi (b : ℝ)) ?_ ?_ ?_
      · exact fun y hy ↦ (hg'_diff y hy).continuousAt.continuousWithinAt
      · rw [interior_Ioi]
        exact fun y hy ↦ (hg'_diff y hy).differentiableWithinAt
      · rw [interior_Ioi]
        exact hg_deriv2_nonpos
    have hg''_diff : ∀ y ∈ Set.Ioi (b : ℝ), DifferentiableAt ℝ (deriv (deriv g)) y := by
      intro y hy
      have hEq : deriv (deriv g) =ᶠ[nhds y]
          fun t ↦ (-1 : ℝ) ^ (k + 1) * backDiff b (iteratedDeriv (m + 2) Real.sqrt) t := by
        filter_upwards [Ioi_mem_nhds hy] with t ht
        exact hg_deriv2 t ht
      exact ((differentiableAt_backDiff_iteratedDeriv_sqrt
        (m + 2) b hy).const_mul _).congr_of_eventuallyEq hEq
    have hg_deriv3_nonneg : ∀ y ∈ Set.Ioi (b : ℝ), 0 ≤ deriv (deriv (deriv g)) y := by
      intro y hy
      have hEq : deriv (deriv g) =ᶠ[nhds y]
          fun t ↦ (-1 : ℝ) ^ (k + 1) * backDiff b (iteratedDeriv (m + 2) Real.sqrt) t := by
        filter_upwards [Ioi_mem_nhds hy] with t ht
        exact hg_deriv2 t ht
      rw [hEq.deriv_eq,
        deriv_const_mul _ (differentiableAt_backDiff_iteratedDeriv_sqrt (m + 2) b hy),
        deriv_backDiff_iteratedDeriv_sqrt (m + 2) b hy]
      have hpos := sqrt_backDiff_iteratedDeriv_nonneg (k := k + 2) (m := b)
        (by omega) (by omega) hy
      have hsub : k + 2 - b = m + 3 := by omega
      rw [hsub] at hpos
      have hpow : (-1 : ℝ) ^ (k + 2 + 1) = (-1 : ℝ) ^ (k + 1) := by
        rw [show k + 2 + 1 = (k + 1) + 2 from by omega, pow_add]
        norm_num
      rwa [hpow] at hpos
    have hg'_conv : ConvexOn ℝ (Set.Ioi (b : ℝ)) (deriv g) := by
      refine convexOn_of_deriv2_nonneg' (convex_Ioi (b : ℝ)) ?_ ?_ ?_
      · exact fun y hy ↦ (hg'_diff y hy).differentiableWithinAt
      · exact fun y hy ↦ (hg''_diff y hy).differentiableWithinAt
      · intro y hy
        simpa [Function.iterate_succ, Function.iterate_zero] using hg_deriv3_nonneg y hy
    constructor
    · have ht_lo : (b : ℝ) + 1 < x - (m : ℝ) / 2 := by
        have hkb : (b : ℝ) + (m : ℝ) + 1 = (k : ℝ) := by
          have : b + m + 1 = k := by omega
          exact_mod_cast this
        have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
        linarith
      have hstep := deriv_mid_le_sub_of_convexOn_deriv ht_lo hg_diff hg'_conv
      have hmid_pt : x - (m : ℝ) / 2 - 1 / 2 = x - ((m + 1 : ℕ) : ℝ) / 2 := by
        push_cast; ring
      rw [hmid_pt] at hstep
      have hmid_mem : x - ((m + 1 : ℕ) : ℝ) / 2 ∈ Set.Ioi (b : ℝ) :=
        Set.mem_Ioi.mpr (by linarith)
      rw [hg_deriv _ hmid_mem] at hstep
      have hg_diff_eq : g (x - (m : ℝ) / 2) - g (x - (m : ℝ) / 2 - 1) =
          (-1 : ℝ) ^ (k + 1) * backDiff (k - m) (iteratedDeriv m Real.sqrt) (x - (m : ℝ) / 2) := by
        dsimp only [g]
        rw [← hb_succ, backDiff_succ]
        ring
      rw [hg_diff_eq] at hstep
      exact le_trans hstep ih_lo
    · have ht_hi : (b : ℝ) + 1 < x - (m : ℝ) := by
        have hkb : (b : ℝ) + (m : ℝ) + 1 = (k : ℝ) := by
          have : b + m + 1 = k := by omega
          exact_mod_cast this
        linarith
      have hstep := sub_le_deriv_of_antitoneOn_deriv ht_hi hg_diff hg'_anti
      have hend_pt : x - (m : ℝ) - 1 = x - ((m + 1 : ℕ) : ℝ) := by
        push_cast; ring
      rw [hend_pt] at hstep
      have hend_mem : x - ((m + 1 : ℕ) : ℝ) ∈ Set.Ioi (b : ℝ) :=
        Set.mem_Ioi.mpr (by linarith)
      rw [hg_deriv _ hend_mem] at hstep
      have hg_diff_eq : g (x - (m : ℝ)) - g (x - ((m + 1 : ℕ) : ℝ)) =
          (-1 : ℝ) ^ (k + 1) * backDiff (k - m) (iteratedDeriv m Real.sqrt) (x - (m : ℝ)) := by
        dsimp only [g]
        rw [← hend_pt, ← hb_succ, backDiff_succ]
        ring
      rw [hg_diff_eq] at hstep
      exact le_trans ih_hi hstep

/-- **Lemma 10** (`lem:no_speed:upper:diff_bounds`, `main.tex:599-641`):
for `f(x) = √x`, any integer `k ≥ 1`, and all real `x > k`,
`(-1)^{k+1} f^{(k)}(x - k / 2) ≤ (-1)^{k+1} f^{<k>}(x) ≤ (-1)^{k+1} f^{(k)}(x - k)`. -/
theorem sqrt_backDiff_bounds {k : ℕ} (hk : 1 ≤ k) {x : ℝ} (hx : (k : ℝ) < x) :
    (-1 : ℝ) ^ (k + 1) * iteratedDeriv k Real.sqrt (x - (k : ℝ) / 2) ≤
      (-1 : ℝ) ^ (k + 1) * backDiff k Real.sqrt x ∧
    (-1 : ℝ) ^ (k + 1) * backDiff k Real.sqrt x ≤
      (-1 : ℝ) ^ (k + 1) * iteratedDeriv k Real.sqrt (x - (k : ℝ)) := by
  simpa using sqrt_backDiff_bounds_aux hk k le_rfl x hx

/-- Specialization of Lemma 10 for `k = 1`: `backDiff 1 √x ≤ 1 / (2 √(x - 1))` for `x > 1`. -/
theorem sqrt_backDiff_one_le {x : ℝ} (hx : 1 < x) :
    backDiff 1 Real.sqrt x ≤ 1 / (2 * Real.sqrt (x - 1)) := by
  have h := (sqrt_backDiff_bounds (k := 1) le_rfl (by simpa using hx)).2
  simp only [Nat.cast_one] at h
  rw [iteratedDeriv_one_sqrt (by linarith)] at h
  simpa using h

/-- Specialization of Lemma 10 for `k = 2` (lower bound):
`-(1 / 4) * (x - 2)^{-3/2} ≤ backDiff 2 √x` for `x > 2`. -/
theorem neg_quarter_rpow_le_sqrt_backDiff_two {x : ℝ} (hx : 2 < x) :
    -(1 / 4 : ℝ) * (x - 2) ^ (-(3 / 2 : ℝ)) ≤ backDiff 2 Real.sqrt x := by
  have h := (sqrt_backDiff_bounds (k := 2) (by omega) (by simpa using hx)).2
  simp only [Nat.cast_ofNat] at h
  rw [iteratedDeriv_two_sqrt (by linarith)] at h
  have hpow : (-1 : ℝ) ^ (2 + 1) = -1 := by norm_num
  rw [hpow] at h
  linarith

/-- Specialization of Lemma 10 for `k = 2` (upper bound):
`backDiff 2 √x ≤ -(1 / 4) * (x - 1)^{-3/2}` for `x > 2`. -/
theorem sqrt_backDiff_two_le_neg_quarter_rpow {x : ℝ} (hx : 2 < x) :
    backDiff 2 Real.sqrt x ≤ -(1 / 4 : ℝ) * (x - 1) ^ (-(3 / 2 : ℝ)) := by
  have h := (sqrt_backDiff_bounds (k := 2) (by omega) (by simpa using hx)).1
  have hmid : x - ((2 : ℕ) : ℝ) / 2 = x - 1 := by norm_num
  rw [hmid, iteratedDeriv_two_sqrt (by linarith)] at h
  have hpow : (-1 : ℝ) ^ (2 + 1) = -1 := by norm_num
  rw [hpow] at h
  linarith

end Papers.arxiv_2404_14300
