module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Noga Alon, Baruch Schieber, "Optimal
   Preprocessing for Answering On-Line Product Queries", arXiv:2406.06321,
   https://arxiv.org/abs/2406.06321. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Data.Nat.LogStar
public import CslibFrontier.Foundations.Data.Nat.InverseAckermann
public import Mathlib.Data.Nat.Log
public import Mathlib.Logic.Function.Iterate
import Mathlib.Order.Iterate
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith

/-!
# Ackermann Hierarchy, `λ(k, x)`, and Inverse Ackermann `α(x)`

This module formalizes the rapidly growing functions `A(i, j)` and `B(i, j)` (following Tarjan
1975), the slowly growing inverse hierarchy `λ(k, x)`, and the inverse Ackermann function `α(x)`
defined in Section 2.1 (`main.tex`, lines 497–538) of Alon and Schieber (`arXiv:2406.06321`).

## Main definitions

* `Papers.arxiv_2406_06321.ackA`: Tarjan–Alon–Schieber function `A(i, j)` with `A(0, j) = 2j`,
  `A(i, 0) = 1` for `i ≥ 1`, and `A(i, j) = A(i - 1, A(i, j - 1))`.
* `Papers.arxiv_2406_06321.ackB`: companion function `B(i, j)` with `B(0, j) = j^2`,
  `B(i, 0) = 2` for `i ≥ 1`, and `B(i, j) = B(i - 1, B(i, j - 1))`.
* `Papers.arxiv_2406_06321.lambda`: inverse hierarchy `λ(2i, x) = min {j | A(i, j) ≥ x}` and
  `λ(2i + 1, x) = min {j | B(i, j) ≥ x}`.
* `Papers.arxiv_2406_06321.alpha`: inverse Ackermann function `α(x) = min {j | A(j, j) ≥ x}`.

## Main results

* Exact low-level identities: `lambda_zero`, `lambda_one_le_iff`, `lambda_two`, `lambda_three`,
  and `lambda_four_eq_logStar` (connecting `λ(4, x)` directly to `Nat.logStar x` from
  `CslibFrontier.Foundations.Data.Nat.LogStar`).
* Galois characterizations: `lambda_even_le_iff`, `lambda_odd_le_iff`, `alpha_le_iff`.
* Iteration characterizations (including formal counterexamples to the unified `≤ 1` stopping
  threshold in `main.tex:523` at odd `k`, and the sharp repaired threshold `≤ 1` for even `k ≥ 2`
  and `≤ 2` for odd `k ≥ 3`): `lambda_odd_iter_le_one_counterexample`,
  `lambda_five_iter_le_one_counterexample`, `lambda_even_le_iff_iterate`,
  `lambda_odd_le_iff_iterate`.
* Step-reduction and growth inequalities driving the upper and lower bounds in Sections 2–3, plus
  comparison with `CslibFrontier`'s `Nat.inverseAckermann`.
-/

public section

namespace Papers.arxiv_2406_06321

/-! ### Bounded Least-Witness Search -/

/-- Bounded upward search for the least `j ≥ start` (within `fuel` steps) satisfying `x ≤ f j`. -/
@[expose] def minGeAux (f : ℕ → ℕ) (x : ℕ) : ℕ → ℕ → ℕ
  | 0, j => j
  | fuel + 1, j => if x ≤ f j then j else minGeAux f x fuel (j + 1)

/-- Least `j : ℕ` satisfying `x ≤ f j`, computed by bounded search up to `x`
(exact whenever `f` is monotone and satisfies `n ≤ f n` for all `n`). -/
@[expose] def minGe (f : ℕ → ℕ) (x : ℕ) : ℕ :=
  minGeAux f x x 0

private theorem minGeAux_le_of_le (f : ℕ → ℕ) (x : ℕ) :
    ∀ fuel j k, j ≤ k → x ≤ f k → minGeAux f x fuel j ≤ k
  | 0, j, k, hjk, _ => hjk
  | fuel + 1, j, k, hjk, hfk => by
    unfold minGeAux
    split_ifs with h
    · exact hjk
    · have hlt : j < k := lt_of_le_of_ne hjk fun heq ↦ h (heq ▸ hfk)
      exact minGeAux_le_of_le f x fuel (j + 1) k hlt hfk

private theorem le_apply_minGeAux (f : ℕ → ℕ) (x : ℕ) :
    ∀ fuel j, x ≤ f (j + fuel) → x ≤ f (minGeAux f x fuel j)
  | 0, j, h => by simpa [minGeAux] using h
  | fuel + 1, j, h => by
    unfold minGeAux
    split_ifs with hfj
    · exact hfj
    · apply le_apply_minGeAux f x fuel (j + 1)
      have heq : j + 1 + fuel = j + (fuel + 1) := by omega
      rwa [heq]

/-- For `f` satisfying `∀ n, n ≤ f n`, `minGe f x` satisfies `x ≤ f (minGe f x)`. -/
theorem le_apply_minGe {f : ℕ → ℕ} (hf : ∀ n, n ≤ f n) (x : ℕ) :
    x ≤ f (minGe f x) := by
  apply le_apply_minGeAux f x x 0
  simpa using hf x

/-- Galois characterization of `minGe`: `minGe f x ≤ j ↔ x ≤ f j` for monotone `f` with
`∀ n, n ≤ f n`. -/
theorem minGe_le_iff {f : ℕ → ℕ} (hmono : Monotone f) (hf : ∀ n, n ≤ f n) {x j : ℕ} :
    minGe f x ≤ j ↔ x ≤ f j := by
  constructor
  · intro h
    exact (le_apply_minGe hf x).trans (hmono h)
  · intro h
    exact minGeAux_le_of_le f x x 0 j (Nat.zero_le j) h

/-- Strict minimality of `minGe f x`: if `0 < minGe f x`, then `f (minGe f x - 1) < x`. -/
theorem apply_minGe_sub_one_lt {f : ℕ → ℕ} (hmono : Monotone f) (hf : ∀ n, n ≤ f n)
    {x : ℕ} (hpos : 0 < minGe f x) : f (minGe f x - 1) < x := by
  by_contra hle
  push Not at hle
  have h := (minGe_le_iff hmono hf).mpr hle
  omega

/-- Monotonicity of `minGe f` in `x`. -/
theorem minGe_mono {f : ℕ → ℕ} (hmono : Monotone f) (hf : ∀ n, n ≤ f n) :
    Monotone (minGe f) := by
  intro x y hxy
  exact (minGe_le_iff hmono hf).mpr (hxy.trans (le_apply_minGe hf y))

/-- Antitonicity of `minGe` in `f`: if `f ≤ g` pointwise, then `minGe g x ≤ minGe f x`. -/
theorem minGe_anti {f g : ℕ → ℕ} (hmg : Monotone g) (hg : ∀ n, n ≤ g n) (hf : ∀ n, n ≤ f n)
    (hfg : ∀ n, f n ≤ g n) (x : ℕ) : minGe g x ≤ minGe f x :=
  (minGe_le_iff hmg hg).mpr ((le_apply_minGe hf x).trans (hfg _))

/-! ### The Rapidly Growing Functions `A(i, j)` and `B(i, j)` -/

/-- Tarjan–Alon–Schieber rapidly growing function `A(i, j)` (`main.tex`, lines 500–504):
`A(0, j) = 2j`, `A(i + 1, 0) = 1`, and `A(i + 1, j + 1) = A(i, A(i + 1, j))`. -/
@[expose] def ackA : ℕ → ℕ → ℕ
  | 0, j => 2 * j
  | i + 1, j => (ackA i)^[j] 1

/-- Companion rapidly growing function `B(i, j)` (`main.tex`, lines 507–511):
`B(0, j) = j^2`, `B(i + 1, 0) = 2`, and `B(i + 1, j + 1) = B(i, B(i + 1, j))`. -/
@[expose] def ackB : ℕ → ℕ → ℕ
  | 0, j => j ^ 2
  | i + 1, j => (ackB i)^[j] 2

@[simp]
theorem ackA_zero (j : ℕ) : ackA 0 j = 2 * j := rfl

@[simp]
theorem ackA_succ_zero (i : ℕ) : ackA (i + 1) 0 = 1 := rfl

/-- Recursive step for `ackA`: `A(i + 1, j + 1) = A(i, A(i + 1, j))`. -/
theorem ackA_succ_succ (i j : ℕ) : ackA (i + 1) (j + 1) = ackA i (ackA (i + 1) j) :=
  Function.iterate_succ_apply' (ackA i) j 1

@[simp]
theorem ackB_zero (j : ℕ) : ackB 0 j = j ^ 2 := rfl

@[simp]
theorem ackB_succ_zero (i : ℕ) : ackB (i + 1) 0 = 2 := rfl

/-- Recursive step for `ackB`: `B(i + 1, j + 1) = B(i, B(i + 1, j))`. -/
theorem ackB_succ_succ (i j : ℕ) : ackB (i + 1) (j + 1) = ackB i (ackB (i + 1) j) :=
  Function.iterate_succ_apply' (ackB i) j 2

/-- Closed form at level `1`: `A(1, j) = 2^j`. -/
theorem ackA_one (j : ℕ) : ackA 1 j = 2 ^ j := by
  induction j with
  | zero => rfl
  | succ j ih => rw [ackA_succ_succ, ackA_zero, ih, pow_succ']

/-- Closed form at level `2`: `A(2, j) = Nat.twoTower j`. -/
theorem ackA_two (j : ℕ) : ackA 2 j = Nat.twoTower j := by
  induction j with
  | zero => rfl
  | succ j ih => rw [ackA_succ_succ, ackA_one, ih, Nat.twoTower_succ]

/-- Closed form for `B` at level `1`: `B(1, j) = 2^(2^j)`. -/
theorem ackB_one (j : ℕ) : ackB 1 j = 2 ^ (2 ^ j) := by
  induction j with
  | zero => rfl
  | succ j ih => rw [ackB_succ_succ, ackB_zero, ih, ← pow_mul, ← pow_succ]

@[simp]
theorem ackA_one_arg (i : ℕ) : ackA i 1 = 2 := by
  induction i with
  | zero => rfl
  | succ i ih => rw [ackA_succ_succ, ackA_succ_zero, ih]

@[simp]
theorem ackA_two_arg (i : ℕ) : ackA i 2 = 4 := by
  induction i with
  | zero => rfl
  | succ i ih => rw [ackA_succ_succ, ackA_one_arg, ih]

/-- Concrete value `A(3, 3) = 65536`. -/
theorem ackA_three_three : ackA 3 3 = 65536 := by
  rw [ackA_succ_succ, ackA_two_arg, ackA_two]
  decide

/-- For every level `i`, `ackA i` is strictly increasing. -/
theorem ackA_strictMono_right : ∀ i : ℕ, StrictMono (ackA i)
  | 0 => fun _ _ h ↦ by simp only [ackA_zero]; omega
  | i + 1 =>
    (ackA_strictMono_right i).strictMono_iterate_of_lt_map (by rw [ackA_one_arg]; omega)

/-- For every level `i`, `ackA i` is monotone. -/
theorem ackA_mono_right (i : ℕ) : Monotone (ackA i) :=
  (ackA_strictMono_right i).monotone

private theorem ackB_strictMono_and_gt : ∀ i : ℕ, StrictMono (ackB i) ∧ 2 < ackB i 2
  | 0 => ⟨fun _ _ h ↦ by simpa [ackB_zero] using Nat.pow_lt_pow_left h (by decide), by decide⟩
  | i + 1 => by
    obtain ⟨hs, hgt⟩ := ackB_strictMono_and_gt i
    refine ⟨hs.strictMono_iterate_of_lt_map hgt, ?_⟩
    rw [ackB_succ_succ, ackB_succ_succ, ackB_succ_zero]
    exact hgt.trans (hs hgt)

/-- For every level `i`, `ackB i` is strictly increasing. -/
theorem ackB_strictMono_right (i : ℕ) : StrictMono (ackB i) :=
  (ackB_strictMono_and_gt i).1

/-- For every level `i`, `ackB i` is monotone. -/
theorem ackB_mono_right (i : ℕ) : Monotone (ackB i) :=
  (ackB_strictMono_right i).monotone

private theorem two_mul_le_two_pow (j : ℕ) : 2 * j ≤ 2 ^ j := by
  induction j with
  | zero => decide
  | succ j ih =>
    cases j with
    | zero => decide
    | succ k =>
      have hk : 2 ≤ 2 ^ (k + 1) := by
        calc 2 = 2 ^ 1 := by decide
          _ ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by decide) (by omega)
      rw [pow_succ']
      omega

private theorem sq_le_two_pow_two_pow (j : ℕ) : j ^ 2 ≤ 2 ^ (2 ^ j) := by
  cases j with
  | zero => decide
  | succ j =>
    cases j with
    | zero => decide
    | succ k =>
      have h1 : k + 2 ≤ 2 ^ (k + 2) := (two_mul_le_two_pow (k + 2)).trans' (by omega)
      have h2 : 2 * (k + 2) ≤ 2 ^ (k + 2) := two_mul_le_two_pow (k + 2)
      calc (k + 2) ^ 2 ≤ (2 ^ (k + 2)) ^ 2 := Nat.pow_le_pow_left h1 2
        _ = 2 ^ (2 * (k + 2)) := by rw [← pow_mul, mul_comm]
        _ ≤ 2 ^ (2 ^ (k + 2)) := Nat.pow_le_pow_right (by decide) h2

private theorem iterate_mono_of_le {f g : ℕ → ℕ} (hg : Monotone g) (hfg : ∀ n, f n ≤ g n)
    {a b : ℕ} (hab : a ≤ b) : ∀ j, f^[j] a ≤ g^[j] b
  | 0 => hab
  | j + 1 => by
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact (hfg _).trans (hg (iterate_mono_of_le hg hfg hab j))

/-- `ackA` is monotone in its level `i`: `A(i, j) ≤ A(i + 1, j)`. -/
theorem ackA_le_succ_left : ∀ i j : ℕ, ackA i j ≤ ackA (i + 1) j
  | 0, j => by rw [ackA_zero, ackA_one]; exact two_mul_le_two_pow j
  | i + 1, j => iterate_mono_of_le (ackA_mono_right (i + 1)) (ackA_le_succ_left i) le_rfl j

/-- For fixed `j`, `i ↦ ackA i j` is monotone. -/
theorem ackA_mono_left (j : ℕ) : Monotone (fun i ↦ ackA i j) :=
  monotone_nat_of_le_succ fun i ↦ ackA_le_succ_left i j

/-- `ackB` is monotone in its level `i`: `B(i, j) ≤ B(i + 1, j)`. -/
theorem ackB_le_succ_left : ∀ i j : ℕ, ackB i j ≤ ackB (i + 1) j
  | 0, j => by rw [ackB_zero, ackB_one]; exact sq_le_two_pow_two_pow j
  | i + 1, j => iterate_mono_of_le (ackB_mono_right (i + 1)) (ackB_le_succ_left i) le_rfl j

/-- For fixed `j`, `i ↦ ackB i j` is monotone. -/
theorem ackB_mono_left (j : ℕ) : Monotone (fun i ↦ ackB i j) :=
  monotone_nat_of_le_succ fun i ↦ ackB_le_succ_left i j

/-- For all `i ≥ 1` and all `j`, `A(i, j) ≤ B(i, j)`. -/
theorem ackA_le_ackB : ∀ {i : ℕ}, 1 ≤ i → ∀ j, ackA i j ≤ ackB i j
  | 0, hi, _ => by omega
  | 1, _, j => by
    rw [ackA_one, ackB_one]
    exact Nat.pow_le_pow_right (by decide) ((two_mul_le_two_pow j).trans' (by omega))
  | i + 2, _, j =>
    iterate_mono_of_le (ackB_mono_right (i + 1)) (ackA_le_ackB (by omega)) (by omega) j

/-- Every value `A(i, x)` dominates `x`. -/
theorem le_ackA (i x : ℕ) : x ≤ ackA i x := by
  calc x ≤ 2 * x := by omega
    _ = ackA 0 x := rfl
    _ ≤ ackA i x := ackA_mono_left x (Nat.zero_le i)

/-- Every value `B(i, x)` dominates `x`. -/
theorem le_ackB (i x : ℕ) : x ≤ ackB i x := by
  have hsq : x ≤ x ^ 2 := by
    rw [sq]
    exact Nat.le_mul_self x
  calc x ≤ x ^ 2 := hsq
    _ = ackB 0 x := rfl
    _ ≤ ackB i x := ackB_mono_left x (Nat.zero_le i)

/-- Diagonal `j ↦ A(j, j)` is strictly increasing. -/
theorem ackA_diag_strictMono : StrictMono (fun j ↦ ackA j j) := by
  intro j₁ j₂ h
  exact (ackA_strictMono_right j₁ h).trans_le (ackA_mono_left j₂ h.le)

/-- Diagonal `j ↦ A(j, j)` is monotone. -/
theorem ackA_diag_mono : Monotone (fun j ↦ ackA j j) :=
  ackA_diag_strictMono.monotone

/-- Diagonal `A(x, x)` dominates `x`. -/
theorem le_ackA_diag (x : ℕ) : x ≤ ackA x x :=
  le_ackA x x

/-! ### The Inverse Hierarchy `λ(k, x)` and Inverse Ackermann `α(x)` -/

/-- The Alon–Schieber slowly growing hierarchy (`main.tex`, lines 514–515):
`λ(2i, x) = min {j | A(i, j) ≥ x}` and `λ(2i + 1, x) = min {j | B(i, j) ≥ x}`. -/
@[expose] def lambda (k x : ℕ) : ℕ :=
  if k % 2 = 0 then minGe (ackA (k / 2)) x else minGe (ackB (k / 2)) x

/-- The Alon–Schieber inverse Ackermann function (`main.tex`, line 537):
`α(x) = min {j | A(j, j) ≥ x}`. -/
@[expose] def alpha (x : ℕ) : ℕ :=
  minGe (fun j ↦ ackA j j) x

/-- Explicit formula for even `k`: `λ(2i, x) = minGe (ackA i) x`. -/
theorem lambda_even (i x : ℕ) : lambda (2 * i) x = minGe (ackA i) x := by
  simp [lambda]

/-- Explicit formula for odd `k`: `λ(2i + 1, x) = minGe (ackB i) x`. -/
theorem lambda_odd (i x : ℕ) : lambda (2 * i + 1) x = minGe (ackB i) x := by
  have h1 : (2 * i + 1) % 2 = 1 := by omega
  have h2 : (2 * i + 1) / 2 = i := by omega
  simp [lambda, h1, h2]

/-- Galois characterization of `λ` at even levels: `λ(2i, x) ≤ j ↔ x ≤ A(i, j)`. -/
theorem lambda_even_le_iff (i x j : ℕ) : lambda (2 * i) x ≤ j ↔ x ≤ ackA i j := by
  rw [lambda_even]
  exact minGe_le_iff (ackA_mono_right i) (le_ackA i)

/-- Galois characterization of `λ` at odd levels: `λ(2i + 1, x) ≤ j ↔ x ≤ B(i, j)`. -/
theorem lambda_odd_le_iff (i x j : ℕ) : lambda (2 * i + 1) x ≤ j ↔ x ≤ ackB i j := by
  rw [lambda_odd]
  exact minGe_le_iff (ackB_mono_right i) (le_ackB i)

/-- Galois characterization of `α`: `α(x) ≤ j ↔ x ≤ A(j, j)`. -/
theorem alpha_le_iff (x j : ℕ) : alpha x ≤ j ↔ x ≤ ackA j j :=
  minGe_le_iff ackA_diag_mono le_ackA_diag

/-- For all `x`, `x ≤ A(α(x), α(x))`. -/
theorem le_ackA_alpha (x : ℕ) : x ≤ ackA (alpha x) (alpha x) :=
  (alpha_le_iff x (alpha x)).mp le_rfl

/-- Strict minimality of `α`: if `0 < α(x)`, then `A(α(x) - 1, α(x) - 1) < x`. -/
theorem ackA_alpha_sub_one_lt {x : ℕ} (hpos : 0 < alpha x) :
    ackA (alpha x - 1) (alpha x - 1) < x :=
  apply_minGe_sub_one_lt ackA_diag_mono le_ackA_diag hpos

/-- For every `k`, `λ(k, ·)` is monotone. -/
theorem lambda_mono_right (k : ℕ) : Monotone (lambda k) := by
  rcases Nat.even_or_odd' k with ⟨i, rfl | rfl⟩
  · intro x y hxy
    exact (lambda_even_le_iff i x _).mpr (hxy.trans ((lambda_even_le_iff i y _).mp le_rfl))
  · intro x y hxy
    exact (lambda_odd_le_iff i x _).mpr (hxy.trans ((lambda_odd_le_iff i y _).mp le_rfl))

/-- `α` is monotone. -/
theorem alpha_mono : Monotone alpha :=
  minGe_mono ackA_diag_mono le_ackA_diag

/-! ### Explicit Low-Level Formulas (`main.tex`, lines 518–521) -/

/-- `λ(0, x) = ⌈x / 2⌉ = (x + 1) / 2`. -/
theorem lambda_zero (x : ℕ) : lambda 0 x = (x + 1) / 2 := by
  apply le_antisymm
  · rw [show (0 : ℕ) = 2 * 0 from rfl, lambda_even_le_iff, ackA_zero]
    omega
  · have h : x ≤ 2 * lambda 0 x := by
      simpa [ackA_zero] using (lambda_even_le_iff 0 x (lambda 0 x)).mp le_rfl
    omega

/-- `λ(1, x) ≤ j ↔ x ≤ j^2`, i.e., `λ(1, x) = ⌈√x⌉`. -/
theorem lambda_one_le_iff (x j : ℕ) : lambda 1 x ≤ j ↔ x ≤ j ^ 2 := by
  simpa [ackB_zero] using lambda_odd_le_iff 0 x j

/-- `λ(2, x) = ⌈log₂ x⌉` (`Nat.clog 2 x`). -/
theorem lambda_two (x : ℕ) : lambda 2 x = Nat.clog 2 x := by
  apply le_antisymm
  · rw [show (2 : ℕ) = 2 * 1 from rfl, lambda_even_le_iff, ackA_one]
    exact Nat.le_pow_clog (by decide) x
  · rw [Nat.clog_le_iff_le_pow (by decide)]
    simpa [ackA_one] using (lambda_even_le_iff 1 x (lambda 2 x)).mp le_rfl

/-- `λ(3, x) = ⌈log₂ ⌈log₂ x⌉⌉` (`Nat.clog 2 (Nat.clog 2 x)`). -/
theorem lambda_three (x : ℕ) : lambda 3 x = Nat.clog 2 (Nat.clog 2 x) := by
  apply le_antisymm
  · rw [show (3 : ℕ) = 2 * 1 + 1 from rfl, lambda_odd_le_iff, ackB_one]
    exact (Nat.le_pow_clog (by decide) x).trans
      (Nat.pow_le_pow_right (by decide) (Nat.le_pow_clog (by decide) _))
  · rw [Nat.clog_le_iff_le_pow (by decide), Nat.clog_le_iff_le_pow (by decide)]
    simpa [ackB_one] using (lambda_odd_le_iff 1 x (lambda 3 x)).mp le_rfl

/-- `λ(4, x) = log* x` (`Nat.logStar x` from `CslibFrontier.Foundations.Data.Nat.LogStar`). -/
theorem lambda_four_eq_logStar (x : ℕ) : lambda 4 x = Nat.logStar x := by
  apply le_antisymm
  · rw [show (4 : ℕ) = 2 * 2 from rfl, lambda_even_le_iff, ackA_two]
    exact Nat.le_twoTower_logStar x
  · rw [Nat.logStar_le_iff]
    simpa [ackA_two] using (lambda_even_le_iff 2 x (lambda 4 x)).mp le_rfl

/-! ### Antitonicity and Upper Comparison Bounds on `λ` -/

/-- `λ(2(i + 1), x) ≤ λ(2i, x)`. -/
theorem lambda_even_antitone {i₁ i₂ : ℕ} (hi : i₁ ≤ i₂) (x : ℕ) :
    lambda (2 * i₂) x ≤ lambda (2 * i₁) x := by
  rw [lambda_even_le_iff]
  exact ((lambda_even_le_iff i₁ x _).mp le_rfl).trans (ackA_mono_left _ hi)

/-- `λ(2(i + 1) + 1, x) ≤ λ(2i + 1, x)`. -/
theorem lambda_odd_antitone {i₁ i₂ : ℕ} (hi : i₁ ≤ i₂) (x : ℕ) :
    lambda (2 * i₂ + 1) x ≤ lambda (2 * i₁ + 1) x := by
  rw [lambda_odd_le_iff]
  exact ((lambda_odd_le_iff i₁ x _).mp le_rfl).trans (ackB_mono_left _ hi)

/-- For `i ≥ 1`, `λ(2i + 1, x) ≤ λ(2i, x)`. -/
theorem lambda_odd_le_even {i : ℕ} (hi : 1 ≤ i) (x : ℕ) :
    lambda (2 * i + 1) x ≤ lambda (2 * i) x := by
  rw [lambda_odd_le_iff]
  exact ((lambda_even_le_iff i x _).mp le_rfl).trans (ackA_le_ackB hi _)

/-- For all `k ≥ 2`, `λ(k, x) ≤ λ(2, x) = Nat.clog 2 x`. -/
theorem lambda_le_clog_two {k : ℕ} (hk : 2 ≤ k) (x : ℕ) : lambda k x ≤ Nat.clog 2 x := by
  rw [← lambda_two]
  rcases Nat.even_or_odd' k with ⟨i, rfl | rfl⟩
  · exact lambda_even_antitone (i₁ := 1) (by omega) x
  · exact (lambda_odd_le_even (by omega) x).trans (lambda_even_antitone (i₁ := 1) (by omega) x)

/-- For all `k ≥ 4`, `λ(k, x) ≤ λ(4, x) = Nat.logStar x`. -/
theorem lambda_le_logStar {k : ℕ} (hk : 4 ≤ k) (x : ℕ) : lambda k x ≤ Nat.logStar x := by
  rw [← lambda_four_eq_logStar]
  rcases Nat.even_or_odd' k with ⟨i, rfl | rfl⟩
  · exact lambda_even_antitone (i₁ := 2) (by omega) x
  · exact (lambda_odd_le_even (by omega) x).trans (lambda_even_antitone (i₁ := 2) (by omega) x)

/-- For `k ≥ 1` and `n ≥ 3`, `λ(k, n) < n`. -/
theorem lambda_lt_self {k n : ℕ} (hk : 1 ≤ k) (hn : 3 ≤ n) : lambda k n < n := by
  rcases eq_or_lt_of_le hk with rfl | hk2
  · have hlt : n ≤ (n - 1) ^ 2 := by
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
      have hsub : m + 3 - 1 = m + 2 := by omega
      rw [hsub]
      nlinarith
    have hle : lambda 1 n ≤ n - 1 := (lambda_one_le_iff n (n - 1)).mpr hlt
    omega
  · have hle : lambda k n ≤ Nat.clog 2 n := lambda_le_clog_two hk2 n
    have hclog : Nat.clog 2 n < n := by
      have hpow : n ≤ 2 ^ (n - 1) := by
        have h2 : 2 * (n - 1) ≤ 2 ^ (n - 1) := two_mul_le_two_pow (n - 1)
        omega
      have : Nat.clog 2 n ≤ n - 1 := (Nat.clog_le_iff_le_pow (by decide)).mpr hpow
      omega
    omega

/-! ### Iteration Characterizations and Case-1 Formalization Note (`main.tex:523`) -/

/-- Counterexample 1 to the unified `≤ 1` stopping threshold in `main.tex:523` for odd `i = 3`:
for `x = 2`, every iterate `λ^{(j)}(1, 2)` equals `2 > 1`, so `{j | λ^{(j)}(1, 2) ≤ 1}` is
empty (while `λ(3, 2) = 0`). -/
theorem lambda_odd_iter_le_one_counterexample (j : ℕ) :
    1 < (lambda 1)^[j] 2 := by
  have hfix : lambda 1 2 = 2 := by decide
  have heq : (lambda 1)^[j] 2 = 2 := by
    induction j with
    | zero => rfl
    | succ j ih => rw [Function.iterate_succ_apply', ih, hfix]
  omega

/-- Counterexample 2 to the unified `≤ 1` stopping threshold in `main.tex:523` for odd `i = 5`:
at `x = 5`, `λ(5, 5) = 1` whereas the least `j` with `λ^{(j)}(3, 5) ≤ 1` is `2 ≠ 1`. -/
theorem lambda_five_iter_le_one_counterexample :
    lambda 5 5 = 1 ∧ 1 < (lambda 3)^[1] 5 ∧ (lambda 3)^[2] 5 ≤ 1 := by
  decide

/-- Sharp iteration characterization for even `k = 2(i + 1) ≥ 2` (`≤ 1` threshold):
`λ(2(i + 1), x) ≤ j ↔ (λ(2i))^[j] x ≤ 1`. -/
theorem lambda_even_le_iff_iterate (i x j : ℕ) :
    lambda (2 * (i + 1)) x ≤ j ↔ (lambda (2 * i))^[j] x ≤ 1 := by
  rw [lambda_even_le_iff]
  induction j generalizing x with
  | zero => simp [ackA_succ_zero]
  | succ j ih =>
    rw [Function.iterate_succ_apply, ← ih, lambda_even_le_iff, ackA_succ_succ]

/-- Sharp iteration characterization for odd `k = 2(i + 1) + 1 ≥ 3` (`≤ 2` threshold):
`λ(2(i + 1) + 1, x) ≤ j ↔ (λ(2i + 1))^[j] x ≤ 2`. -/
theorem lambda_odd_le_iff_iterate (i x j : ℕ) :
    lambda (2 * (i + 1) + 1) x ≤ j ↔ (lambda (2 * i + 1))^[j] x ≤ 2 := by
  rw [lambda_odd_le_iff]
  induction j generalizing x with
  | zero => simp [ackB_succ_zero]
  | succ j ih =>
    rw [Function.iterate_succ_apply, ← ih, lambda_odd_le_iff, ackB_succ_succ]

/-! ### Step-Reduction and Growth Bounds for Sections 2–3 -/

/-- Exact one-step drop: for all `k ≥ 3` and `n ≥ 3`, `λ(k, λ(k - 2, n)) + 1 ≤ λ(k, n)`. -/
theorem lambda_step_add_one_le {k n : ℕ} (hk : 3 ≤ k) (hn : 3 ≤ n) :
    lambda k (lambda (k - 2) n) + 1 ≤ lambda k n := by
  rcases Nat.even_or_odd' k with ⟨i, rfl | rfl⟩
  · obtain ⟨m, rfl⟩ : ∃ m, i = m + 1 := ⟨i - 1, by omega⟩
    have hsub : 2 * (m + 1) - 2 = 2 * m := by omega
    rw [hsub]
    have hpos : 0 < lambda (2 * (m + 1)) n := by
      by_contra h0
      have hle0 : lambda (2 * (m + 1)) n ≤ 0 := by omega
      have : n ≤ 1 := by simpa [ackA_succ_zero] using (lambda_even_le_iff (m + 1) n 0).mp hle0
      omega
    have hstep : lambda (2 * (m + 1)) (lambda (2 * m) n) ≤ lambda (2 * (m + 1)) n - 1 := by
      rw [lambda_even_le_iff_iterate, ← Function.iterate_succ_apply (lambda (2 * m)),
        Nat.succ_eq_add_one]
      have heq : lambda (2 * (m + 1)) n - 1 + 1 = lambda (2 * (m + 1)) n := by omega
      rw [heq]
      exact (lambda_even_le_iff_iterate m n _).mp le_rfl
    omega
  · obtain ⟨m, rfl⟩ : ∃ m, i = m + 1 := ⟨i - 1, by omega⟩
    have hsub : 2 * (m + 1) + 1 - 2 = 2 * m + 1 := by omega
    rw [hsub]
    have hpos : 0 < lambda (2 * (m + 1) + 1) n := by
      by_contra h0
      have hle0 : lambda (2 * (m + 1) + 1) n ≤ 0 := by omega
      have : n ≤ 2 := by simpa [ackB_succ_zero] using (lambda_odd_le_iff (m + 1) n 0).mp hle0
      omega
    have hstep :
        lambda (2 * (m + 1) + 1) (lambda (2 * m + 1) n) ≤ lambda (2 * (m + 1) + 1) n - 1 := by
      rw [lambda_odd_le_iff_iterate, ← Function.iterate_succ_apply (lambda (2 * m + 1)),
        Nat.succ_eq_add_one]
      have heq : lambda (2 * (m + 1) + 1) n - 1 + 1 = lambda (2 * (m + 1) + 1) n := by omega
      rw [heq]
      exact (lambda_odd_le_iff_iterate m n _).mp le_rfl
    omega

/-- One-step upper bound: for all `k ≥ 2` and `n`, `λ(k, n) ≤ λ(k, λ(k - 2, n)) + 1`. -/
theorem lambda_le_step_add_one {k : ℕ} (hk : 2 ≤ k) (n : ℕ) :
    lambda k n ≤ lambda k (lambda (k - 2) n) + 1 := by
  rcases Nat.even_or_odd' k with ⟨i, rfl | rfl⟩
  · obtain ⟨m, rfl⟩ : ∃ m, i = m + 1 := ⟨i - 1, by omega⟩
    have hsub : 2 * (m + 1) - 2 = 2 * m := by omega
    rw [hsub, lambda_even_le_iff_iterate, Function.iterate_succ_apply]
    exact (lambda_even_le_iff_iterate m (lambda (2 * m) n) _).mp le_rfl
  · obtain ⟨m, rfl⟩ : ∃ m, i = m + 1 := ⟨i - 1, by omega⟩
    have hsub : 2 * (m + 1) + 1 - 2 = 2 * m + 1 := by omega
    rw [hsub, lambda_odd_le_iff_iterate, Function.iterate_succ_apply]
    exact (lambda_odd_le_iff_iterate m (lambda (2 * m + 1) n) _).mp le_rfl

/-- Two-step upper bound: if `k ≥ 2` and `λ(k - 2, λ(k - 2, n)) ≤ m`, then
`λ(k, n) ≤ λ(k, m) + 2`. -/
theorem lambda_le_of_double_step {k n m : ℕ} (hk : 2 ≤ k)
    (hm : lambda (k - 2) (lambda (k - 2) n) ≤ m) :
    lambda k n ≤ lambda k m + 2 := by
  have h1 := lambda_le_step_add_one hk n
  have h2 := lambda_le_step_add_one hk (lambda (k - 2) n)
  have h3 := lambda_mono_right k hm
  omega

/-- For `k ≥ 4`, if `λ(k - 2, n) < 2048`, then `λ(k, n) ≤ 5`. -/
theorem lambda_le_five_of_prev_lt {k n : ℕ} (hk : 4 ≤ k) (h : lambda (k - 2) n < 2048) :
    lambda k n ≤ 5 := by
  have h1 : lambda k n ≤ lambda k (lambda (k - 2) n) + 1 := lambda_le_step_add_one (by omega) n
  have h2 : lambda k (lambda (k - 2) n) ≤ lambda k 2048 := lambda_mono_right k h.le
  have h3 : lambda k 2048 ≤ Nat.logStar 2048 := lambda_le_logStar hk 2048
  have h4 : Nat.logStar 2048 = 4 := by
    apply le_antisymm
    · rw [Nat.logStar_le_iff]; decide
    · by_contra hlt
      have hle : Nat.logStar 2048 ≤ 3 := by omega
      have : 2048 ≤ Nat.twoTower 3 := Nat.logStar_le_iff.mp hle
      have : Nat.twoTower 3 = 16 := by decide
      omega
  omega

/-- For `y ≥ 2048`, `Nat.clog 2 y + 1 ≤ y / 128`. -/
theorem clog_two_add_one_le_div_128 {y : ℕ} (hy : 2048 ≤ y) :
    Nat.clog 2 y + 1 ≤ y / 128 := by
  have hpow : ∀ t : ℕ, 11 ≤ t → 128 * (t + 2) ≤ 2 ^ t := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base => decide
    | succ t ht ih =>
      rw [pow_succ']
      omega
  have hlt : Nat.clog 2 y ≤ y / 128 - 1 := by
    by_contra hgt
    push Not at hgt
    have hge12 : 12 ≤ Nat.clog 2 y := by
      have : 16 ≤ y / 128 := by omega
      omega
    have hprev : 2 ^ (Nat.clog 2 y - 1) < y := by
      have hpos : 0 < Nat.clog 2 y := by omega
      exact (Nat.lt_clog_iff_pow_lt (by decide)).mp (by omega)
    have hbound : 128 * (Nat.clog 2 y - 1 + 2) ≤ 2 ^ (Nat.clog 2 y - 1) :=
      hpow (Nat.clog 2 y - 1) (by omega)
    omega
  omega

/-- For `k ≥ 3` and `n ≤ m ^ 2`, `λ(k, n) ≤ λ(k, m) + 1`. -/
theorem lambda_le_add_one_of_le_sq {k n m : ℕ} (hk : 3 ≤ k) (hsq : n ≤ m ^ 2) :
    lambda k n ≤ lambda k m + 1 := by
  rcases Nat.even_or_odd' k with ⟨i, rfl | rfl⟩
  · obtain ⟨r, rfl⟩ : ∃ r, i = r + 2 := ⟨i - 2, by omega⟩
    rw [lambda_even_le_iff, ackA_succ_succ]
    set j := lambda (2 * (r + 2)) m
    have hm : m ≤ ackA (r + 2) j := (lambda_even_le_iff (r + 2) m j).mp le_rfl
    have hsq_le : (ackA (r + 2) j) ^ 2 ≤ ackA (r + 1) (ackA (r + 2) j) := by
      have hge1 : 1 ≤ ackA (r + 2) j := by
        calc 1 = ackA (r + 2) 0 := (ackA_succ_zero _).symm
          _ ≤ ackA (r + 2) j := ackA_mono_right _ (Nat.zero_le j)
      have h1 : ∀ t : ℕ, 1 ≤ t → t ^ 2 ≤ 2 ^ t ∨ t = 3 := by
        intro t ht
        rcases lt_or_ge t 4 with hlt | hge
        · interval_cases t <;> decide
        · left
          induction t, hge using Nat.le_induction with
          | base => decide
          | succ t ht ih =>
            have ih' := ih (by omega)
            have hstep : (t + 1) ^ 2 ≤ 2 * t ^ 2 := by nlinarith
            calc (t + 1) ^ 2 ≤ 2 * t ^ 2 := hstep
              _ ≤ 2 * 2 ^ t := Nat.mul_le_mul_left 2 ih'
              _ = 2 ^ (t + 1) := (pow_succ' 2 t).symm
      have h2 : ∀ t : ℕ, 1 ≤ t → t ^ 2 ≤ ackA 1 t ∨ t = 3 := by
        intro t ht
        simpa [ackA_one] using h1 t ht
      have hne3 : ∀ q : ℕ, ackA (r + 2) q ≠ 3 := by
        intro q
        rcases lt_or_ge q 2 with hlt | hge2
        · interval_cases q
          · simp [ackA_succ_zero]
          · simp [ackA_one_arg]
        · have hge4 : 4 ≤ ackA (r + 2) q := by
            calc 4 = ackA (r + 2) 2 := (ackA_two_arg _).symm
              _ ≤ ackA (r + 2) q := ackA_mono_right _ hge2
          omega
      rcases h2 (ackA (r + 2) j) hge1 with hle | heq
      · exact hle.trans (ackA_mono_left _ (by omega))
      · exact (hne3 j heq).elim
    exact hsq.trans ((Nat.pow_le_pow_left hm 2).trans hsq_le)
  · obtain ⟨r, rfl⟩ : ∃ r, i = r + 1 := ⟨i - 1, by omega⟩
    rw [lambda_odd_le_iff, ackB_succ_succ]
    set j := lambda (2 * (r + 1) + 1) m
    have hm : m ≤ ackB (r + 1) j := (lambda_odd_le_iff (r + 1) m j).mp le_rfl
    have hsq_le : (ackB (r + 1) j) ^ 2 ≤ ackB r (ackB (r + 1) j) := by
      calc (ackB (r + 1) j) ^ 2 = ackB 0 (ackB (r + 1) j) := rfl
        _ ≤ ackB r (ackB (r + 1) j) := ackB_mono_left _ (Nat.zero_le r)
    exact hsq.trans ((Nat.pow_le_pow_left hm 2).trans hsq_le)

/-- For `k = 2` and `n ≤ m ^ 2`, `λ(2, n) ≤ 2 * λ(2, m)`. -/
theorem lambda_two_le_two_mul_of_le_sq {n m : ℕ} (hsq : n ≤ m ^ 2) :
    lambda 2 n ≤ 2 * lambda 2 m := by
  rw [lambda_two, lambda_two, Nat.clog_le_iff_le_pow (by decide)]
  calc n ≤ m ^ 2 := hsq
    _ ≤ (2 ^ Nat.clog 2 m) ^ 2 := Nat.pow_le_pow_left (Nat.le_pow_clog (by decide) m) 2
    _ = 2 ^ (2 * Nat.clog 2 m) := by rw [← pow_mul, mul_comm]

/-- For `n ≥ 16`, `4 * Nat.logStar n ≤ n`. -/
theorem four_mul_logStar_le {n : ℕ} (hn : 16 ≤ n) : 4 * Nat.logStar n ≤ n := by
  rcases le_or_gt n 65536 with hle | hgt
  · have hls : Nat.logStar n ≤ 4 := by
      rw [Nat.logStar_le_iff]
      exact hle.trans (by decide : 65536 ≤ Nat.twoTower 4)
    omega
  · have hls : Nat.logStar n ≤ Nat.clog 2 n := by
      rw [← lambda_four_eq_logStar]
      exact lambda_le_clog_two (by decide) n
    have hclog : 4 * Nat.clog 2 n ≤ n := by
      have hdiv := clog_two_add_one_le_div_128 (y := n) (by omega)
      omega
    omega

/-- Key inverse-Ackermann identity for linear preprocessing upper bounds:
`λ(2 * α(n), n) ≤ α(n)`. -/
theorem lambda_two_alpha_le (n : ℕ) : lambda (2 * alpha n) n ≤ alpha n := by
  rw [lambda_even_le_iff]
  exact le_ackA_alpha n

/-- Key inverse-Ackermann identity for linear preprocessing lower bounds:
if `1 ≤ α(n)`, then `α(n) ≤ λ(2 * (α(n) - 1), n)`. -/
theorem alpha_le_lambda_two_alpha_sub_one {n : ℕ} (h : 1 ≤ alpha n) :
    alpha n ≤ lambda (2 * (alpha n - 1)) n := by
  by_contra hlt
  have hle : lambda (2 * (alpha n - 1)) n ≤ alpha n - 1 := by omega
  have h1 : n ≤ ackA (alpha n - 1) (alpha n - 1) := (lambda_even_le_iff _ _ _).mp hle
  have h2 : ackA (alpha n - 1) (alpha n - 1) < n := ackA_alpha_sub_one_lt h
  omega

/-- Growth of `α(n)`: `α(n) ≤ n` for all `n`, and `2 * (α(n))^2 ≤ 8 * n` for all `n ≥ 1`. -/
theorem alpha_le_self (n : ℕ) : alpha n ≤ n := by
  rw [alpha_le_iff]
  exact le_ackA_diag n

/-- `2 * (α(n))^2 ≤ 4 * n` for all `n ≥ 2`. -/
theorem two_mul_alpha_sq_le {n : ℕ} (hn : 2 ≤ n) : 2 * (alpha n) ^ 2 ≤ 4 * n := by
  rcases lt_or_ge n 5 with hlt | hge
  · interval_cases n
    · have : alpha 2 = 1 := by decide
      rw [this]; decide
    · have : alpha 3 = 2 := by decide
      rw [this]; decide
    · have : alpha 4 = 2 := by decide
      rw [this]; decide
  · have ha : alpha n ≤ Nat.clog 2 n := by
      rw [alpha_le_iff]
      have h1 : n ≤ 2 ^ Nat.clog 2 n := Nat.le_pow_clog (by decide) n
      have h2 : 1 ≤ Nat.clog 2 n := by
        have : 0 < Nat.clog 2 n := (Nat.lt_clog_iff_pow_lt (by decide)).mpr (by omega)
        omega
      calc n ≤ 2 ^ Nat.clog 2 n := h1
        _ = ackA 1 (Nat.clog 2 n) := (ackA_one _).symm
        _ ≤ ackA (Nat.clog 2 n) (Nat.clog 2 n) := ackA_mono_left _ h2
    have hsq : ∀ m : ℕ, 5 ≤ m → (Nat.clog 2 m) ^ 2 ≤ 2 * m := by
      intro m hm
      rcases lt_or_ge m 16 with hlt' | hge'
      · interval_cases m <;> decide
      · have hclog_le : ∀ t : ℕ, 4 ≤ t → (t + 1) ^ 2 ≤ 2 * 2 ^ t := by
          intro t ht
          induction t, ht using Nat.le_induction with
          | base => decide
          | succ t ht ih =>
            have hstep : (t + 1 + 1) ^ 2 ≤ 2 * (t + 1) ^ 2 := by nlinarith
            calc (t + 1 + 1) ^ 2 ≤ 2 * (t + 1) ^ 2 := hstep
              _ ≤ 2 * (2 * 2 ^ t) := Nat.mul_le_mul_left 2 ih
              _ = 2 * 2 ^ (t + 1) := by rw [pow_succ']
        have hpos : 4 ≤ Nat.clog 2 m - 1 ∨ m ≤ 16 := by
          by_cases h16 : m ≤ 16
          · exact Or.inr h16
          · left
            have : 4 < Nat.clog 2 m := (Nat.lt_clog_iff_pow_lt (by decide)).mpr (by omega)
            omega
        rcases hpos with h4 | h16
        · have hprev : 2 ^ (Nat.clog 2 m - 1) < m :=
            (Nat.lt_clog_iff_pow_lt (by decide)).mp (by omega)
          have hb := hclog_le (Nat.clog 2 m - 1) h4
          have heq : Nat.clog 2 m - 1 + 1 = Nat.clog 2 m := by omega
          rw [heq] at hb
          omega
        · have : m = 16 := by omega
          subst this; decide
    have hle := Nat.pow_le_pow_left ha 2
    have hb := hsq n hge
    omega

/-- Super-linear growth at `k = 2 * (α(n) - 2)`: for every constant `C`, there exists `N₀` such
that for all `n ≥ N₀`, `4 ≤ α(n)` and `C * α(n) < λ(2 * (α(n) - 2), n)`.
This implies that even `C * n * α(n)` preprocessing requires at least `2 * α(n) - 3 = Ω(α(n))`
query steps (`main.tex`, lines 649–653). -/
theorem exists_mul_alpha_lt_lambda_two_sub_two (C : ℕ) :
    ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
      4 ≤ alpha n ∧ C * alpha n < lambda (2 * (alpha n - 2)) n := by
  have hpow : ∀ k : ℕ, 4 ≤ k → k * (k - 1) ≤ 2 ^ k := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => decide
    | succ k hk ih =>
      rw [pow_succ', Nat.add_sub_cancel]
      have hstep : (k + 1) * k ≤ 2 * (k * (k - 1)) := by
        obtain ⟨m, rfl⟩ : ∃ m, k = m + 4 := ⟨k - 4, by omega⟩
        have hsub : m + 4 - 1 = m + 3 := by omega
        rw [hsub]
        nlinarith
      omega
  let a₀ : ℕ := max 6 (2 * C + 4)
  refine ⟨ackA a₀ a₀ + 1, fun n hn ↦ ?_⟩
  have hgt : a₀ < alpha n := by
    by_contra hle
    have : n ≤ ackA a₀ a₀ := (alpha_le_iff n a₀).mp (by omega)
    omega
  have ha4 : 4 ≤ alpha n := by omega
  refine ⟨ha4, ?_⟩
  have hlt_n : ackA (alpha n - 1) (alpha n - 1) < n := ackA_alpha_sub_one_lt (by omega)
  have hrec : ackA (alpha n - 1) (alpha n - 1) =
      ackA (alpha n - 2) (ackA (alpha n - 1) (alpha n - 2)) := by
    have h1 : alpha n - 1 = (alpha n - 2) + 1 := by omega
    conv_lhs => rw [h1, ackA_succ_succ]
    rw [← h1]
  have hlam : ackA (alpha n - 1) (alpha n - 2) < lambda (2 * (alpha n - 2)) n := by
    by_contra hle
    have hge : n ≤ ackA (alpha n - 2) (ackA (alpha n - 1) (alpha n - 2)) :=
      (lambda_even_le_iff _ _ _).mp (by omega)
    rw [← hrec] at hge
    omega
  have h2pow : 2 ^ (alpha n - 2) ≤ ackA (alpha n - 1) (alpha n - 2) := by
    rw [← ackA_one]
    exact ackA_mono_left _ (by omega)
  have hk4 : 4 ≤ alpha n - 2 := by omega
  have hprod := hpow (alpha n - 2) hk4
  have hCa : C * alpha n < (alpha n - 2) * (alpha n - 2 - 1) := by
    have h1 : 2 * C + 2 ≤ alpha n - 2 - 1 := by omega
    have h2 : alpha n ≤ 2 * (alpha n - 2) := by omega
    nlinarith
  omega

/-- Comparison between Alon–Schieber's `alpha n` and `CslibFrontier`'s `Nat.inverseAckermann n`:
for all `n`, `Nat.inverseAckermann n ≤ alpha n + 2`. -/
theorem inverseAckermann_le_alpha_add_two (n : ℕ) :
    Nat.inverseAckermann n ≤ alpha n + 2 := by
  have hle : ∀ i j : ℕ, ackA i j ≤ Nat.ackermann (i + 1) j := by
    intro i
    induction i with
    | zero =>
      intro j
      rw [ackA_zero, Nat.ackermann_one]
      omega
    | succ i ih =>
      intro j
      have h1 : ackA (i + 1) j ≤ (Nat.ackermann (i + 1))^[j] 1 :=
        iterate_mono_of_le (Nat.ackermann_monotone_right (i + 1)) ih le_rfl j
      have h2 : (Nat.ackermann (i + 1))^[j] 1 ≤ (Nat.ackermann (i + 1))^[j + 1] j := by
        calc (Nat.ackermann (i + 1))^[j] 1
            ≤ (Nat.ackermann (i + 1))^[j] (Nat.ackermann (i + 1) j) := by
              apply (Nat.ackermann_monotone_right (i + 1)).iterate j
              have := Nat.lt_ackermann (i + 1) j
              omega
          _ = (Nat.ackermann (i + 1))^[j + 1] j := (Function.iterate_succ_apply _ _ _).symm
      exact h1.trans h2
  rw [Nat.inverseAckermann_le_iff (by omega)]
  have hn : n ≤ ackA (alpha n) (alpha n) := le_ackA_alpha n
  have hk_lt : alpha n < Nat.ackermann (alpha n + 1) 1 := by
    have := Nat.add_lt_ackermann (alpha n + 1) (j := 1) (by decide)
    omega
  have hstrict : ackA (alpha n) (alpha n) < Nat.ackermann (alpha n + 2) 1 := by
    rw [Nat.ackermann_succ, Function.iterate_succ_apply', Function.iterate_one]
    exact (hle (alpha n) (alpha n)).trans_lt (Nat.ackermann_strictMono_right (alpha n + 1) hk_lt)
  rcases le_or_gt n 1 with h1 | h2
  · have hlog0 : Nat.log 2 n = 0 := by
      interval_cases n <;> decide
    rw [hlog0]
    have := Nat.add_lt_ackermann (alpha n + 2) (j := 1) (by decide)
    omega
  · have hlog_lt : Nat.log 2 n + 1 ≤ n := Nat.log_lt_self 2 (by omega)
    exact hlog_lt.trans_lt (hn.trans_lt hstrict)

end Papers.arxiv_2406_06321
