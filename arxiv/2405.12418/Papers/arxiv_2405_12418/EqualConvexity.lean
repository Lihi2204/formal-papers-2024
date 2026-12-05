module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Moumanti Podder and Anish Sarkar,
   "Learning models on rooted regular trees with majority update policy: convergence and phase
   transition", arXiv:2405.12418 (v1), https://arxiv.org/abs/2405.12418v1. Original paper copyright
   (c) 2024 Moumanti Podder and Anish Sarkar, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md. -/

public import Mathlib.Analysis.Convex.Function
public import Papers.arxiv_2405_12418.BinaryTree
public import Papers.arxiv_2405_12418.MajorityPoly

import Mathlib.Analysis.Convex.Deriv
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Equal-Probability Second Derivative, Coupling, and Convexity

Folded Bernstein second derivative $g''_m(x)$, seven-scenario hypercube coupling for kernel
second differences, and convexity/concavity of $g_m$ on $[0, 1/2]$ and $[1/2, 1]$ together with
the $m = 2$ counterexample, verified under standard Lean axioms (`arXiv:2405.12418v1`).

## Main declarations

- Folded second derivative:
  `majorityKernel_secondDiff_symm`, `majorityKernel_secondDiff_two_mul`,
  `deriv_deriv_majorityPoly_equal_eq_sum`.
- Seven-scenario coupling and kernel second differences:
  `majorityKernel_secondDiff_eq`, `binomial_prod_diff_one_nonneg`,
  `binomial_prod_diff_one_pos`, `binomial_prod_diff_two_nonneg`,
  `majorityKernel_secondDiff_nonneg`, `majorityKernel_secondDiff_pos`,
  `majorityKernel_secondDiff_one_one_top`.
- Convexity, concavity, and $m = 2$ counterexample:
  `deriv_deriv_majorityPoly_equal_pos`, `deriv_deriv_majorityPoly_equal_neg`,
  `strictConvexOn_majorityPoly_equal`, `strictConcaveOn_majorityPoly_equal`,
  `convexOn_majorityPoly_equal`, `concaveOn_majorityPoly_equal`,
  `not_strictConvexOn_majorityPoly_two_equal`, `not_strictConcaveOn_majorityPoly_two_equal`.

## Source correspondence

- `Fourth_draft.tex` (`arXiv:2405.12418v1`, Section 4,
  lines 328–332 and 365–509):
  - `\label{g''(x)}`: `majorityKernel_secondDiff_symm`, `majorityKernel_secondDiff_two_mul`,
    `deriv_deriv_majorityPoly_equal_eq_sum`.
  - `\label{convex_concave_objective}`,
    `\label{intermediate_5}`: `majorityKernel_secondDiff_eq`,
    `binomial_prod_diff_one_nonneg`, `binomial_prod_diff_one_pos`,
    `binomial_prod_diff_two_nonneg`, `majorityKernel_secondDiff_nonneg`,
    `majorityKernel_secondDiff_pos`, `majorityKernel_secondDiff_one_one_top`.
  - `\label{thm:convex_concave}`: `deriv_deriv_majorityPoly_equal_pos`,
    `deriv_deriv_majorityPoly_equal_neg`, `strictConvexOn_majorityPoly_equal`,
    `strictConcaveOn_majorityPoly_equal`, `convexOn_majorityPoly_equal`,
    `concaveOn_majorityPoly_equal`, `not_strictConvexOn_majorityPoly_two_equal`,
    `not_strictConcaveOn_majorityPoly_two_equal`.

## Formalization Notes

- `Fourth_draft.tex`, `\label{thm:convex_concave}` (`arXiv:2405.12418v1`, lines 329 & 366–368):
  Section 4 fixes $m \ge 2$ and states strict convexity on $[0, 1/2]$ and strict concavity on
  $[1/2, 1]$ for all $p \in (0, 1]$, whereas at $m = 2$ the polynomial $g_2$ is affine
  (`majorityPoly_two_diag`) and fails both strict convexity and strict concavity for every
  $p \in [0, 1]$ (`not_strictConvexOn_majorityPoly_two_equal`,
  `not_strictConcaveOn_majorityPoly_two_equal`); strict convexity/concavity holds for $m \ge 3$
  and $p \in (0, 1]$, while weak convexity/concavity holds for all $m \in \mathbb{N}$ and
  $p \in [0, 1]$.
- `Fourth_draft.tex`, `\label{convex_concave_objective}` (`arXiv:2405.12418v1`, lines 392, 497,
  and 505): In `\eqref{convex_concave_objective}`, strict positivity of the kernel second
  difference is stated for all $p \in (0, 1]$ and $\ell \le \lceil m/2 \rceil - 2$, whereas at
  $p = 1$ the proof itself notes that the second difference vanishes for
  $\ell < \lceil m/2 \rceil - 2$ and is strictly positive only at the top index
  $\ell = \lceil m/2 \rceil - 2$; similarly, the second binomial difference
  `\eqref{intermediate_5}` vanishes at $(m, \ell) = (3, 0)$. These boundary zeros still leave
  $g''_m > 0$ on $(0, 1/2)$ and $g''_m < 0$ on $(1/2, 1)$ for all $m \ge 3$ and $p \in (0, 1]$.
-/

public section

namespace Papers.arxiv_2405_12418

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators Topology unitInterval

/-! ### 1. Folded Second-Derivative Identity -/

/-- Reflection symmetry of the second difference of `majorityKernel` under $p_B = p_R = p$. -/
theorem majorityKernel_secondDiff_symm {m ℓ : ℕ} (p : unitInterval) (hℓ : ℓ + 2 ≤ m) :
    majorityKernel m p p (m - 2 - ℓ + 2) - 2 * majorityKernel m p p (m - 2 - ℓ + 1) +
        majorityKernel m p p (m - 2 - ℓ) =
      -(majorityKernel m p p (ℓ + 2) - 2 * majorityKernel m p p (ℓ + 1) +
        majorityKernel m p p ℓ) := by
  have h0 : m - 2 - ℓ + 2 = m - ℓ := by omega
  have h1 : m - 2 - ℓ + 1 = m - (ℓ + 1) := by omega
  have h2 : m - 2 - ℓ = m - (ℓ + 2) := by omega
  rw [h0, h1, h2, majorityKernel_symm p (by omega), majorityKernel_symm p (by omega),
    majorityKernel_symm p hℓ]
  ring

/-- At the middle index $\ell = n - 1$ of an even degree $m = 2n$ ($n \ge 1$), the kernel second
difference vanishes. -/
theorem majorityKernel_secondDiff_two_mul {n : ℕ} (hn : 1 ≤ n) (p : unitInterval) :
    majorityKernel (2 * n) p p (n - 1 + 2) -
        2 * majorityKernel (2 * n) p p (n - 1 + 1) +
        majorityKernel (2 * n) p p (n - 1) = 0 := by
  have h0 : n - 1 + 2 = 2 * n - (n - 1) := by omega
  have h1 : n - 1 + 1 = n := by omega
  rw [h0, h1, majorityKernel_symm p (by omega), majorityKernel_two_mul_half n p]
  ring

/-- Folded Bernstein second-derivative formula for `majorityPoly` under $p_B = p_R = p$. -/
theorem deriv_deriv_majorityPoly_equal_eq_sum (m : ℕ) (p : unitInterval) (x : ℝ) :
    deriv (deriv (majorityPoly m p p)) x =
      (m : ℝ) * ((m - 1 : ℕ) : ℝ) * ∑ ℓ ∈ Finset.range ((m - 1) / 2),
        (majorityKernel m p p (ℓ + 2) - 2 * majorityKernel m p p (ℓ + 1) +
          majorityKernel m p p ℓ) *
          ((m - 2).choose ℓ : ℝ) * x ^ ℓ * (1 - x) ^ ℓ *
          ((1 - x) ^ (m - 2 - 2 * ℓ) - x ^ (m - 2 - 2 * ℓ)) := by
  rw [deriv_deriv_majorityPoly]
  rcases le_or_gt m 2 with hm | hm
  · interval_cases m
    · simp
    · simp
    · simp only [Nat.reduceSub, Nat.reduceDiv, Finset.range_one, Finset.range_zero,
        Finset.sum_singleton, Finset.sum_empty, Nat.choose_zero_right, Nat.cast_one,
        pow_zero, mul_one, mul_zero, zero_add]
      have h2 := majorityKernel_secondDiff_two_mul (n := 1) le_rfl p
      simpa using h2
  · congr 1
    let term : ℕ → ℝ := fun k ↦
      (majorityKernel m p p (k + 2) - 2 * majorityKernel m p p (k + 1) +
        majorityKernel m p p k) *
        ((m - 2).choose k : ℝ) * x ^ k * (1 - x) ^ (m - 2 - k)
    have hsplit1 : Finset.range (m - 1) =
        Finset.range (m / 2) ∪ Finset.Ico (m / 2) (m - 1) := by
      ext k
      simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]
      omega
    have hsum1 : (∑ k ∈ Finset.range (m - 1), term k) =
        (∑ k ∈ Finset.range (m / 2), term k) +
          ∑ k ∈ Finset.Ico (m / 2) (m - 1), term k := by
      rw [← Finset.sum_union]
      · exact congrArg (·.sum term) hsplit1
      · exact Finset.disjoint_left.mpr fun k hk1 hk2 ↦ by
          rw [Finset.mem_range] at hk1
          rw [Finset.mem_Ico] at hk2
          omega
    have hleft : (∑ k ∈ Finset.range (m / 2), term k) =
        ∑ ℓ ∈ Finset.range ((m - 1) / 2), term ℓ := by
      rcases Nat.even_or_odd m with ⟨n, rfl⟩ | ⟨n, rfl⟩
      · have hn : 1 ≤ n := by omega
        have heq1 : (n + n) / 2 = (n + n - 1) / 2 + 1 := by omega
        rw [heq1, Finset.sum_range_succ]
        have hmid : term ((n + n - 1) / 2) = 0 := by
          have hid : (n + n - 1) / 2 = n - 1 := by omega
          have htwo : n + n = 2 * n := by omega
          dsimp only [term]
          rw [hid, htwo, majorityKernel_secondDiff_two_mul hn p]
          ring
        rw [hmid, add_zero]
      · have heq : (2 * n + 1) / 2 = (2 * n + 1 - 1) / 2 := by omega
        rw [heq]
    have hright : (∑ k ∈ Finset.Ico (m / 2) (m - 1), term k) =
        ∑ ℓ ∈ Finset.range ((m - 1) / 2), term (m - 2 - ℓ) := by
      refine Finset.sum_bij (fun k _ ↦ m - 2 - k) ?_ ?_ ?_ ?_
      · intro k hk
        rw [Finset.mem_Ico] at hk
        rw [Finset.mem_range]
        omega
      · intro k₁ hk₁ k₂ hk₂ hEq
        rw [Finset.mem_Ico] at hk₁ hk₂
        omega
      · intro ℓ hℓ
        rw [Finset.mem_range] at hℓ
        exact ⟨m - 2 - ℓ, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro k hk
        rw [Finset.mem_Ico] at hk
        congr 1
        omega
    rw [hsum1, hleft, hright, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun ℓ hℓ ↦ ?_
    rw [Finset.mem_range] at hℓ
    have hℓ2 : ℓ + 2 ≤ m := by omega
    have hsub1 : m - 2 - (m - 2 - ℓ) = ℓ := by omega
    have hexp : m - 2 - ℓ = ℓ + (m - 2 - 2 * ℓ) := by omega
    have hpow1 : (1 - x) ^ (m - 2 - ℓ) = (1 - x) ^ ℓ * (1 - x) ^ (m - 2 - 2 * ℓ) := by
      rw [hexp, pow_add]
    have hpow2 : x ^ (m - 2 - ℓ) = x ^ ℓ * x ^ (m - 2 - 2 * ℓ) := by
      rw [hexp, pow_add]
    dsimp only [term]
    rw [majorityKernel_secondDiff_symm p hℓ2, Nat.choose_symm (by omega), hsub1, hpow1, hpow2]
    ring

/-! ### 2. Coupling Identity and Positivity of Kernel Second Differences -/

private def boolConsEquiv (n : ℕ) : Bool × (Fin n → Bool) ≃ (Fin (n + 1) → Bool) where
  toFun p := Fin.cons p.1 p.2
  invFun x := (x 0, Fin.tail x)
  left_inv p := by simp
  right_inv x := Fin.cons_self_tail x

private lemma sum_bool_hypercube_bernoulli (n : ℕ) (q : ℝ) (φ : ℕ → ℝ) :
    (∑ y : Fin n → Bool,
      φ (∑ i : Fin n, if y i then 1 else 0) *
        ∏ i : Fin n, (if y i then q else 1 - q)) =
      ∑ a ∈ Finset.range (n + 1),
        φ a * ((n.choose a : ℝ) * q ^ a * (1 - q) ^ (n - a)) := by
  induction n generalizing φ with
  | zero => simp
  | succ n ih =>
    let e := boolConsEquiv n
    rw [← Equiv.sum_comp e, Fintype.sum_prod_type, Fintype.sum_bool]
    have hsplit : ∀ (b : Bool) (y : Fin n → Bool),
        φ (∑ i : Fin (n + 1), if e (b, y) i then 1 else 0) *
          (∏ i : Fin (n + 1), if e (b, y) i then q else 1 - q) =
          (if b then q else 1 - q) *
            (φ ((if b then 1 else 0) + ∑ i : Fin n, if y i then 1 else 0) *
              ∏ i : Fin n, if y i then q else 1 - q) := by
      intro b y
      rw [Fin.sum_univ_succ, Fin.prod_univ_succ]
      have h0 : e (b, y) 0 = b := rfl
      have hs : ∀ i : Fin n, e (b, y) i.succ = y i := fun _ ↦ rfl
      simp only [h0, hs]
      ring
    simp_rw [hsplit, ← Finset.mul_sum]
    simp only [Bool.false_eq_true, ↓reduceIte, zero_add]
    rw [ih (fun a ↦ φ (1 + a)), ih φ]
    have hT : (∑ a ∈ Finset.range (n + 1),
        φ (1 + a) * ((n.choose a : ℝ) * q ^ a * (1 - q) ^ (n - a))) * q =
        ∑ a ∈ Finset.range (n + 1),
          φ (a + 1) * ((n.choose a : ℝ) * q ^ (a + 1) * (1 - q) ^ (n - a)) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [add_comm 1 a, pow_succ]
      ring
    have hF : (∑ a ∈ Finset.range (n + 1),
        φ a * ((n.choose a : ℝ) * q ^ a * (1 - q) ^ (n - a))) * (1 - q) =
        ∑ a ∈ Finset.range (n + 1),
          φ a * ((n.choose a : ℝ) * q ^ a * (1 - q) ^ (n + 1 - a)) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun a ha ↦ ?_
      rw [Finset.mem_range, Nat.lt_succ_iff] at ha
      have hexp : n + 1 - a = n - a + 1 := by omega
      rw [hexp, pow_succ]
      ring
    rw [mul_comm q, mul_comm (1 - q), hT, hF]
    rw [Finset.sum_range_succ, Finset.sum_range_succ']
    have htop : φ (n + 1) * ((n.choose n : ℝ) * q ^ (n + 1) * (1 - q) ^ (n - n)) =
        φ (n + 1) * (((n + 1).choose (n + 1) : ℝ) * q ^ (n + 1) *
          (1 - q) ^ (n + 1 - (n + 1))) := by
      simp
    have hbot : φ 0 * ((n.choose 0 : ℝ) * q ^ 0 * (1 - q) ^ (n + 1 - 0)) =
        φ 0 * (((n + 1).choose 0 : ℝ) * q ^ 0 * (1 - q) ^ (n + 1 - 0)) := by
      simp
    have hmid : (∑ a ∈ Finset.range n,
          φ (a + 1) * ((n.choose a : ℝ) * q ^ (a + 1) * (1 - q) ^ (n - a))) +
        ∑ a ∈ Finset.range n,
          φ (a + 1) * ((n.choose (a + 1) : ℝ) * q ^ (a + 1) * (1 - q) ^ (n + 1 - (a + 1))) =
        ∑ a ∈ Finset.range n,
          φ (a + 1) * (((n + 1).choose (a + 1) : ℝ) * q ^ (a + 1) *
            (1 - q) ^ (n + 1 - (a + 1))) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      have hsub : n + 1 - (a + 1) = n - a := by omega
      have hch : ((n + 1).choose (a + 1) : ℝ) = (n.choose a : ℝ) + (n.choose (a + 1) : ℝ) := by
        exact_mod_cast Nat.choose_succ_succ n a
      rw [hsub, hch]
      ring
    calc
      (∑ x ∈ Finset.range n,
          φ (x + 1) * ((n.choose x : ℝ) * q ^ (x + 1) * (1 - q) ^ (n - x))) +
          φ (n + 1) * ((n.choose n : ℝ) * q ^ (n + 1) * (1 - q) ^ (n - n)) +
        ((∑ x ∈ Finset.range n,
            φ (x + 1) * ((n.choose (x + 1) : ℝ) * q ^ (x + 1) * (1 - q) ^ (n + 1 - (x + 1)))) +
          φ 0 * ((n.choose 0 : ℝ) * q ^ 0 * (1 - q) ^ (n + 1 - 0)))
        = ((∑ x ∈ Finset.range n,
              φ (x + 1) * ((n.choose x : ℝ) * q ^ (x + 1) * (1 - q) ^ (n - x))) +
            ∑ x ∈ Finset.range n,
              φ (x + 1) * ((n.choose (x + 1) : ℝ) * q ^ (x + 1) * (1 - q) ^ (n + 1 - (x + 1)))) +
          φ (n + 1) * (((n + 1).choose (n + 1) : ℝ) * q ^ (n + 1) *
            (1 - q) ^ (n + 1 - (n + 1))) +
          φ 0 * (((n + 1).choose 0 : ℝ) * q ^ 0 * (1 - q) ^ (n + 1 - 0)) := by
            rw [htop, hbot]; ring
      _ = (∑ x ∈ Finset.range n,
              φ (x + 1) * (((n + 1).choose (x + 1) : ℝ) * q ^ (x + 1) *
                (1 - q) ^ (n + 1 - (x + 1)))) +
            φ (n + 1) * (((n + 1).choose (n + 1) : ℝ) * q ^ (n + 1) *
              (1 - q) ^ (n + 1 - (n + 1))) +
            φ 0 * (((n + 1).choose 0 : ℝ) * q ^ 0 * (1 - q) ^ (n + 1 - 0)) := by
            rw [hmid]
      _ = _ := by
            rw [Finset.sum_range_succ (n := n + 1)
              (fun a ↦ φ a * (((n + 1).choose a : ℝ) * q ^ a * (1 - q) ^ (n + 1 - a))),
              Finset.sum_range_succ' (n := n)
              (fun a ↦ φ a * (((n + 1).choose a : ℝ) * q ^ a * (1 - q) ^ (n + 1 - a)))]
            ring

private lemma binomial_prod_real_eq_sum (n₁ n₂ : ℕ) (p : unitInterval)
    (cond : ℕ → ℕ → Prop) [DecidableRel cond] :
    ((binomial n₁ p).prod (binomial n₂ p)).real {uv : ℕ × ℕ | cond uv.1 uv.2} =
      ∑ u ∈ Finset.range (n₁ + 1), ∑ v ∈ Finset.range (n₂ + 1),
        (if cond u v then (1 : ℝ) else 0) *
          ((n₁.choose u : ℝ) * (p : ℝ) ^ u * (1 - (p : ℝ)) ^ (n₁ - u)) *
          ((n₂.choose v : ℝ) * (p : ℝ) ^ v * (1 - (p : ℝ)) ^ (n₂ - v)) := by
  let S : Set (ℕ × ℕ) := {uv : ℕ × ℕ | cond uv.1 uv.2}
  have hS : MeasurableSet S := .of_discrete
  have hint : Integrable (S.indicator (1 : ℕ × ℕ → ℝ)) ((binomial n₁ p).prod (binomial n₂ p)) :=
    (integrable_const (1 : ℝ)).indicator hS
  rw [show {uv : ℕ × ℕ | cond uv.1 uv.2} = S from rfl, ← integral_indicator_one hS,
    MeasureTheory.integral_prod _ hint]
  simp_rw [integral_binomial, ← Nat.range_succ_eq_Iic, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
  by_cases h : cond u v <;> simp [S, h]

private def finSplitTwo {m ℓ : ℕ} (hℓ : ℓ + 2 ≤ m) :
    (Fin ℓ ⊕ Fin (m - 2 - ℓ)) ⊕ Bool ≃ Fin m where
  toFun
    | .inl (.inl i) => ⟨i.val, by omega⟩
    | .inl (.inr j) => ⟨ℓ + 2 + j.val, by omega⟩
    | .inr false => ⟨ℓ, by omega⟩
    | .inr true => ⟨ℓ + 1, by omega⟩
  invFun i :=
    if h1 : i.val < ℓ then .inl (.inl ⟨i.val, h1⟩)
    else if h2 : i.val = ℓ then .inr false
    else if h3 : i.val = ℓ + 1 then .inr true
    else .inl (.inr ⟨i.val - (ℓ + 2), by omega⟩)
  left_inv
    | .inl (.inl i) => by simp [i.isLt]
    | .inl (.inr j) => by
      have h1 : ¬ ℓ + 2 + j.val < ℓ := by omega
      have h2 : ℓ + 2 + j.val ≠ ℓ := by omega
      have h3 : ℓ + 2 + j.val ≠ ℓ + 1 := by omega
      simp only [h1, h2, h3, ↓reduceDIte, Sum.inl.injEq, Sum.inr.injEq]
      ext; dsimp; omega
    | .inr false => by simp
    | .inr true => by
      have h1 : ¬ ℓ + 1 < ℓ := by omega
      simp [h1]
  right_inv i := by
    dsimp only
    split_ifs with h1 h2 h3
    · rfl
    · ext; dsimp; omega
    · ext; dsimp; omega
    · ext; dsimp; omega

private lemma majorityTieWeight_succ_succ (u v : ℕ) :
    majorityTieWeight (u + 1) (v + 1) = majorityTieWeight u v := by
  simp only [majorityTieWeight_def]
  have h1 : v + 1 < u + 1 ↔ v < u := by omega
  have h2 : u + 1 = v + 1 ↔ u = v := by omega
  simp only [h1, h2]

private lemma sum_bool_pair_secondDiff (u v : ℕ) (q : ℝ) :
    (∑ b₁ : Bool, ∑ b₂ : Bool,
      (majorityTieWeight (u + (if b₁ then 1 else 0) + (if b₂ then 1 else 0)) v -
        2 * majorityTieWeight (u + (if b₁ then 1 else 0)) ((if b₂ then 1 else 0) + v) +
        majorityTieWeight u ((if b₁ then 1 else 0) + (if b₂ then 1 else 0) + v)) *
        ((if b₁ then q else 1 - q) * (if b₂ then q else 1 - q))) =
      q ^ 2 * ((if v = u + 1 then (1 : ℝ) else 0) - (if u = v + 1 then 1 else 0)) +
        (q ^ 2 / 2) * ((if v = u + 2 then (1 : ℝ) else 0) - (if u = v + 2 then 1 else 0)) := by
  simp only [Fintype.sum_bool, Bool.false_eq_true, ↓reduceIte, add_zero, zero_add]
  have hcancel :
      (majorityTieWeight (u + 1) v - 2 * majorityTieWeight (u + 1) v +
          majorityTieWeight u (1 + v)) * (q * (1 - q)) +
        (majorityTieWeight (u + 1) v - 2 * majorityTieWeight u (1 + v) +
          majorityTieWeight u (1 + v)) * ((1 - q) * q) = 0 := by ring
  have hzero :
      (majorityTieWeight u v - 2 * majorityTieWeight u v + majorityTieWeight u v) *
        ((1 - q) * (1 - q)) = 0 := by ring
  have hmid :
      (majorityTieWeight (u + 1 + 1) v - 2 * majorityTieWeight (u + 1) (1 + v) +
          majorityTieWeight u (1 + 1 + v)) * (q * q) =
        q ^ 2 * (majorityTieWeight (u + 2) v - 2 * majorityTieWeight u v +
          majorityTieWeight u (v + 2)) := by
    have ha1 : u + 1 + 1 = u + 2 := by omega
    have ha2 : 1 + v = v + 1 := by omega
    have ha3 : 1 + 1 + v = v + 2 := by omega
    rw [ha1, ha2, ha3, majorityTieWeight_succ_succ]
    ring
  suffices hD :
      majorityTieWeight (u + 2) v - 2 * majorityTieWeight u v + majorityTieWeight u (v + 2) =
        ((if v = u + 1 then (1 : ℝ) else 0) - (if u = v + 1 then 1 else 0)) +
          (1 / 2 : ℝ) *
            ((if v = u + 2 then (1 : ℝ) else 0) - (if u = v + 2 then 1 else 0)) by
    have hmul :
        q ^ 2 * (majorityTieWeight (u + 2) v - 2 * majorityTieWeight u v +
          majorityTieWeight u (v + 2)) =
        q ^ 2 * ((if v = u + 1 then (1 : ℝ) else 0) - (if u = v + 1 then 1 else 0)) +
          (q ^ 2 / 2) * ((if v = u + 2 then (1 : ℝ) else 0) - (if u = v + 2 then 1 else 0)) := by
      rw [hD]; ring
    linarith [hcancel, hzero, hmid, hmul]
  obtain h | rfl | rfl | rfl | rfl | rfl | h :
      v + 2 < u ∨ u = v + 2 ∨ u = v + 1 ∨ u = v ∨ v = u + 1 ∨ v = u + 2 ∨ u + 2 < v := by omega
  · rw [majorityTieWeight_of_lt (by omega), majorityTieWeight_of_lt (by omega),
      majorityTieWeight_of_lt h]
    split_ifs <;> first | (norm_num; done) | omega
  · rw [majorityTieWeight_of_lt (by omega), majorityTieWeight_of_lt (by omega),
      majorityTieWeight_self]
    split_ifs <;> first | (norm_num; done) | omega
  · rw [majorityTieWeight_of_lt (by omega), majorityTieWeight_of_lt (by omega),
      majorityTieWeight_of_gt (by omega)]
    split_ifs <;> first | (norm_num; done) | omega
  · rw [majorityTieWeight_of_lt (by omega), majorityTieWeight_self,
      majorityTieWeight_of_gt (by omega)]
    split_ifs <;> norm_num
  · rw [majorityTieWeight_of_lt (by omega), majorityTieWeight_of_gt (by omega),
      majorityTieWeight_of_gt (by omega)]
    split_ifs <;> first | (norm_num; done) | omega
  · rw [majorityTieWeight_self, majorityTieWeight_of_gt (by omega),
      majorityTieWeight_of_gt (by omega)]
    split_ifs <;> first | (norm_num; done) | omega
  · rw [majorityTieWeight_of_gt h, majorityTieWeight_of_gt (by omega),
      majorityTieWeight_of_gt (by omega)]
    split_ifs <;> first | (norm_num; done) | omega

/-- Seven-scenario coupling identity expressing the kernel second difference at $p_B = p_R = p$
via tail-probability differences of independent binomials $U \sim \mathrm{Bin}(\ell, p)$ and
$V \sim \mathrm{Bin}(m - 2 - \ell, p)$. -/
theorem majorityKernel_secondDiff_eq {m ℓ : ℕ} (p : unitInterval) (hℓ : 2 * ℓ + 2 < m) :
    majorityKernel m p p (ℓ + 2) - 2 * majorityKernel m p p (ℓ + 1) +
        majorityKernel m p p ℓ =
      (p : ℝ) ^ 2 *
          (((binomial ℓ p).prod (binomial (m - 2 - ℓ) p)).real {uv : ℕ × ℕ | uv.2 = uv.1 + 1} -
            ((binomial ℓ p).prod (binomial (m - 2 - ℓ) p)).real
              {uv : ℕ × ℕ | uv.1 = uv.2 + 1}) +
        ((p : ℝ) ^ 2 / 2) *
          (((binomial ℓ p).prod (binomial (m - 2 - ℓ) p)).real {uv : ℕ × ℕ | uv.2 = uv.1 + 2} -
            ((binomial ℓ p).prod (binomial (m - 2 - ℓ) p)).real
              {uv : ℕ × ℕ | uv.1 = uv.2 + 2}) := by
  have hk0 : ℓ ≤ m := by omega
  have hk1 : ℓ + 1 ≤ m := by omega
  have hk2 : ℓ + 2 ≤ m := by omega
  rw [majorityKernel_eq_hypercube_sum p p hk2, majorityKernel_eq_hypercube_sum p p hk1,
    majorityKernel_eq_hypercube_sum p p hk0]
  simp only [ite_self]
  let s := finSplitTwo hk2
  let e : ((Fin ℓ → Bool) × (Fin (m - 2 - ℓ) → Bool)) × (Bool × Bool) ≃ (Fin m → Bool) :=
    ((Equiv.sumArrowEquivProdArrow (Fin ℓ) (Fin (m - 2 - ℓ)) Bool).symm.prodCongr
      (Equiv.boolArrowEquivProd Bool).symm).trans
      ((Equiv.sumArrowEquivProdArrow (Fin ℓ ⊕ Fin (m - 2 - ℓ)) Bool Bool).symm.trans
        (Equiv.arrowCongr s (Equiv.refl Bool)))
  have he_inl_l : ∀ y z b₁ b₂ (i : Fin ℓ),
      e ((y, z), (b₁, b₂)) (s (.inl (.inl i))) = y i := by
    intro y z b₁ b₂ i; simp [e, Equiv.arrowCongr]
  have he_inl_r : ∀ y z b₁ b₂ (j : Fin (m - 2 - ℓ)),
      e ((y, z), (b₁, b₂)) (s (.inl (.inr j))) = z j := by
    intro y z b₁ b₂ j; simp [e, Equiv.arrowCongr]
  have he_f : ∀ y z b₁ b₂, e ((y, z), (b₁, b₂)) (s (.inr false)) = b₁ := by
    intro y z b₁ b₂; simp [e, Equiv.arrowCongr]
  have he_t : ∀ y z b₁ b₂, e ((y, z), (b₁, b₂)) (s (.inr true)) = b₂ := by
    intro y z b₁ b₂; simp [e, Equiv.arrowCongr]
  have hprod_split : ∀ y z b₁ b₂,
      (∏ i : Fin m, if e ((y, z), (b₁, b₂)) i then (p : ℝ) else 1 - (p : ℝ)) =
        (∏ i : Fin ℓ, if y i then (p : ℝ) else 1 - (p : ℝ)) *
          (∏ j : Fin (m - 2 - ℓ), if z j then (p : ℝ) else 1 - (p : ℝ)) *
          ((if b₁ then (p : ℝ) else 1 - (p : ℝ)) * (if b₂ then (p : ℝ) else 1 - (p : ℝ))) := by
    intro y z b₁ b₂
    rw [← s.prod_comp, Fintype.prod_sum_type, Fintype.prod_sum_type, Fintype.prod_bool]
    have h1 : (∏ i : Fin ℓ, if e ((y, z), (b₁, b₂)) (s (.inl (.inl i)))
          then (p : ℝ) else 1 - (p : ℝ)) =
        ∏ i : Fin ℓ, if y i then (p : ℝ) else 1 - (p : ℝ) :=
      Finset.prod_congr rfl fun i _ ↦ by simp [he_inl_l]
    have h2 : (∏ j : Fin (m - 2 - ℓ), if e ((y, z), (b₁, b₂)) (s (.inl (.inr j)))
          then (p : ℝ) else 1 - (p : ℝ)) =
        ∏ j : Fin (m - 2 - ℓ), if z j then (p : ℝ) else 1 - (p : ℝ) :=
      Finset.prod_congr rfl fun j _ ↦ by simp [he_inl_r]
    rw [h1, h2, he_f, he_t]
    ring
  have hcount : ∀ (k : ℕ) (hkA : k = ℓ ∨ k = ℓ + 1 ∨ k = ℓ + 2) y z b₁ b₂,
      (∑ i : Fin m, if i.val < k ∧ e ((y, z), (b₁, b₂)) i then 1 else 0) =
        (∑ i : Fin ℓ, if y i then 1 else 0) +
          (if ℓ < k ∧ b₁ then 1 else 0) + (if ℓ + 1 < k ∧ b₂ then 1 else 0) := by
    intro k _ y z b₁ b₂
    rw [← s.sum_comp, Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_bool]
    have h1 : (∑ i : Fin ℓ, if (s (.inl (.inl i))).val < k ∧
          e ((y, z), (b₁, b₂)) (s (.inl (.inl i))) then 1 else 0) =
        ∑ i : Fin ℓ, if y i then 1 else 0 := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hi : (s (.inl (.inl i))).val < k := by dsimp [s, finSplitTwo]; omega
      simp [hi, he_inl_l]
    have h2 : (∑ j : Fin (m - 2 - ℓ), if (s (.inl (.inr j))).val < k ∧
          e ((y, z), (b₁, b₂)) (s (.inl (.inr j))) then 1 else 0) = 0 := by
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      have hj : ¬ (s (.inl (.inr j))).val < k := by dsimp [s, finSplitTwo]; omega
      simp [hj]
    have hsf : (s (.inr false)).val = ℓ := rfl
    have hst : (s (.inr true)).val = ℓ + 1 := rfl
    rw [h1, h2, add_zero, hsf, hst, he_f, he_t]
    omega
  have hcountR : ∀ (k : ℕ) (hkA : k = ℓ ∨ k = ℓ + 1 ∨ k = ℓ + 2) y z b₁ b₂,
      (∑ i : Fin m, if k ≤ i.val ∧ e ((y, z), (b₁, b₂)) i then 1 else 0) =
        (if k ≤ ℓ ∧ b₁ then 1 else 0) + (if k ≤ ℓ + 1 ∧ b₂ then 1 else 0) +
          ∑ j : Fin (m - 2 - ℓ), if z j then 1 else 0 := by
    intro k _ y z b₁ b₂
    rw [← s.sum_comp, Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_bool]
    have h1 : (∑ i : Fin ℓ, if k ≤ (s (.inl (.inl i))).val ∧
          e ((y, z), (b₁, b₂)) (s (.inl (.inl i))) then 1 else 0) = 0 := by
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      have hi : ¬ k ≤ (s (.inl (.inl i))).val := by dsimp [s, finSplitTwo]; omega
      simp [hi]
    have h2 : (∑ j : Fin (m - 2 - ℓ), if k ≤ (s (.inl (.inr j))).val ∧
          e ((y, z), (b₁, b₂)) (s (.inl (.inr j))) then 1 else 0) =
        ∑ j : Fin (m - 2 - ℓ), if z j then 1 else 0 := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hj : k ≤ (s (.inl (.inr j))).val := by dsimp [s, finSplitTwo]; omega
      simp [hj, he_inl_r]
    have hsf : (s (.inr false)).val = ℓ := rfl
    have hst : (s (.inr true)).val = ℓ + 1 := rfl
    rw [h1, zero_add, h2, hsf, hst, he_f, he_t]
    omega
  have hlin :
      (∑ x : Fin m → Bool,
          majorityTieWeight (∑ i : Fin m, if i.val < ℓ + 2 ∧ x i then 1 else 0)
            (∑ i : Fin m, if ℓ + 2 ≤ i.val ∧ x i then 1 else 0) *
            ∏ i : Fin m, if x i then (p : ℝ) else 1 - (p : ℝ)) -
        2 * (∑ x : Fin m → Bool,
          majorityTieWeight (∑ i : Fin m, if i.val < ℓ + 1 ∧ x i then 1 else 0)
            (∑ i : Fin m, if ℓ + 1 ≤ i.val ∧ x i then 1 else 0) *
            ∏ i : Fin m, if x i then (p : ℝ) else 1 - (p : ℝ)) +
        (∑ x : Fin m → Bool,
          majorityTieWeight (∑ i : Fin m, if i.val < ℓ ∧ x i then 1 else 0)
            (∑ i : Fin m, if ℓ ≤ i.val ∧ x i then 1 else 0) *
            ∏ i : Fin m, if x i then (p : ℝ) else 1 - (p : ℝ)) =
      ∑ x : Fin m → Bool,
        (majorityTieWeight (∑ i : Fin m, if i.val < ℓ + 2 ∧ x i then 1 else 0)
            (∑ i : Fin m, if ℓ + 2 ≤ i.val ∧ x i then 1 else 0) -
          2 * majorityTieWeight (∑ i : Fin m, if i.val < ℓ + 1 ∧ x i then 1 else 0)
            (∑ i : Fin m, if ℓ + 1 ≤ i.val ∧ x i then 1 else 0) +
          majorityTieWeight (∑ i : Fin m, if i.val < ℓ ∧ x i then 1 else 0)
            (∑ i : Fin m, if ℓ ≤ i.val ∧ x i then 1 else 0)) *
          ∏ i : Fin m, if x i then (p : ℝ) else 1 - (p : ℝ) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ ↦ by ring
  rw [hlin, ← Equiv.sum_comp e, Fintype.sum_prod_type, Fintype.sum_prod_type]
  have hinner : ∀ (y : Fin ℓ → Bool) (z : Fin (m - 2 - ℓ) → Bool),
      (∑ x : Bool × Bool,
        (majorityTieWeight (∑ i : Fin m, if i.val < ℓ + 2 ∧ e ((y, z), x) i then 1 else 0)
            (∑ i : Fin m, if ℓ + 2 ≤ i.val ∧ e ((y, z), x) i then 1 else 0) -
          2 * majorityTieWeight (∑ i : Fin m, if i.val < ℓ + 1 ∧ e ((y, z), x) i then 1 else 0)
            (∑ i : Fin m, if ℓ + 1 ≤ i.val ∧ e ((y, z), x) i then 1 else 0) +
          majorityTieWeight (∑ i : Fin m, if i.val < ℓ ∧ e ((y, z), x) i then 1 else 0)
            (∑ i : Fin m, if ℓ ≤ i.val ∧ e ((y, z), x) i then 1 else 0)) *
          ∏ i : Fin m, if e ((y, z), x) i then (p : ℝ) else 1 - (p : ℝ)) =
      ((p : ℝ) ^ 2 *
          ((if (∑ j : Fin (m - 2 - ℓ), if z j then 1 else 0) =
              (∑ i : Fin ℓ, if y i then 1 else 0) + 1 then (1 : ℝ) else 0) -
            (if (∑ i : Fin ℓ, if y i then 1 else 0) =
              (∑ j : Fin (m - 2 - ℓ), if z j then 1 else 0) + 1 then 1 else 0)) +
        ((p : ℝ) ^ 2 / 2) *
          ((if (∑ j : Fin (m - 2 - ℓ), if z j then 1 else 0) =
              (∑ i : Fin ℓ, if y i then 1 else 0) + 2 then (1 : ℝ) else 0) -
            (if (∑ i : Fin ℓ, if y i then 1 else 0) =
              (∑ j : Fin (m - 2 - ℓ), if z j then 1 else 0) + 2 then 1 else 0))) *
        ((∏ i : Fin ℓ, if y i then (p : ℝ) else 1 - (p : ℝ)) *
          ∏ j : Fin (m - 2 - ℓ), if z j then (p : ℝ) else 1 - (p : ℝ)) := by
    intro y z
    rw [Fintype.sum_prod_type]
    have hsimp : ∀ b₁ b₂ : Bool,
        (majorityTieWeight (∑ i : Fin m, if i.val < ℓ + 2 ∧ e ((y, z), (b₁, b₂)) i then 1 else 0)
            (∑ i : Fin m, if ℓ + 2 ≤ i.val ∧ e ((y, z), (b₁, b₂)) i then 1 else 0) -
          2 * majorityTieWeight
            (∑ i : Fin m, if i.val < ℓ + 1 ∧ e ((y, z), (b₁, b₂)) i then 1 else 0)
            (∑ i : Fin m, if ℓ + 1 ≤ i.val ∧ e ((y, z), (b₁, b₂)) i then 1 else 0) +
          majorityTieWeight (∑ i : Fin m, if i.val < ℓ ∧ e ((y, z), (b₁, b₂)) i then 1 else 0)
            (∑ i : Fin m, if ℓ ≤ i.val ∧ e ((y, z), (b₁, b₂)) i then 1 else 0)) *
          (∏ i : Fin m, if e ((y, z), (b₁, b₂)) i then (p : ℝ) else 1 - (p : ℝ)) =
        ((majorityTieWeight ((∑ i : Fin ℓ, if y i then 1 else 0) + (if b₁ then 1 else 0) +
              (if b₂ then 1 else 0)) (∑ j : Fin (m - 2 - ℓ), if z j then 1 else 0) -
            2 * majorityTieWeight ((∑ i : Fin ℓ, if y i then 1 else 0) + (if b₁ then 1 else 0))
              ((if b₂ then 1 else 0) + ∑ j : Fin (m - 2 - ℓ), if z j then 1 else 0) +
            majorityTieWeight (∑ i : Fin ℓ, if y i then 1 else 0)
              ((if b₁ then 1 else 0) + (if b₂ then 1 else 0) +
                ∑ j : Fin (m - 2 - ℓ), if z j then 1 else 0)) *
            ((if b₁ then (p : ℝ) else 1 - (p : ℝ)) * (if b₂ then (p : ℝ) else 1 - (p : ℝ)))) *
          ((∏ i : Fin ℓ, if y i then (p : ℝ) else 1 - (p : ℝ)) *
            ∏ j : Fin (m - 2 - ℓ), if z j then (p : ℝ) else 1 - (p : ℝ)) := by
      intro b₁ b₂
      rw [hcount (ℓ + 2) (.inr (.inr rfl)) y z b₁ b₂, hcountR (ℓ + 2) (.inr (.inr rfl)) y z b₁ b₂,
        hcount (ℓ + 1) (.inr (.inl rfl)) y z b₁ b₂, hcountR (ℓ + 1) (.inr (.inl rfl)) y z b₁ b₂,
        hcount ℓ (.inl rfl) y z b₁ b₂, hcountR ℓ (.inl rfl) y z b₁ b₂, hprod_split]
      have hnot1 : ¬ ℓ < ℓ := by omega
      have hnot2 : ¬ ℓ + 1 < ℓ := by omega
      have hnot3 : ¬ ℓ + 1 < ℓ + 1 := by omega
      have hnot4 : ¬ ℓ + 2 ≤ ℓ := by omega
      have hnot5 : ¬ ℓ + 2 ≤ ℓ + 1 := by omega
      have hnot6 : ¬ ℓ + 1 ≤ ℓ := by omega
      simp only [show ℓ < ℓ + 1 by omega, show ℓ < ℓ + 2 by omega, show ℓ + 1 < ℓ + 2 by omega,
        le_refl, show ℓ ≤ ℓ + 1 by omega, true_and, hnot1, hnot2, hnot3, hnot4, hnot5, hnot6,
        false_and, ↓reduceIte, zero_add, add_zero]
      ring
    simp_rw [hsimp, ← Finset.sum_mul, sum_bool_pair_secondDiff]
  simp_rw [hinner]
  have hreal : ∀ (cond : ℕ → ℕ → Prop) [DecidableRel cond],
      (∑ y : Fin ℓ → Bool, ∑ z : Fin (m - 2 - ℓ) → Bool,
        (if cond (∑ i : Fin ℓ, if y i then 1 else 0)
              (∑ j : Fin (m - 2 - ℓ), if z j then 1 else 0) then (1 : ℝ) else 0) *
          ((∏ i : Fin ℓ, if y i then (p : ℝ) else 1 - (p : ℝ)) *
            ∏ j : Fin (m - 2 - ℓ), if z j then (p : ℝ) else 1 - (p : ℝ))) =
        ((binomial ℓ p).prod (binomial (m - 2 - ℓ) p)).real {uv : ℕ × ℕ | cond uv.1 uv.2} := by
    intro cond _
    have hzy : ∀ y : Fin ℓ → Bool,
        (∑ z : Fin (m - 2 - ℓ) → Bool,
          (if cond (∑ i : Fin ℓ, if y i then 1 else 0)
                (∑ j : Fin (m - 2 - ℓ), if z j then 1 else 0) then (1 : ℝ) else 0) *
            ((∏ i : Fin ℓ, if y i then (p : ℝ) else 1 - (p : ℝ)) *
              ∏ j : Fin (m - 2 - ℓ), if z j then (p : ℝ) else 1 - (p : ℝ))) =
          (∑ v ∈ Finset.range (m - 2 - ℓ + 1),
            (if cond (∑ i : Fin ℓ, if y i then 1 else 0) v then (1 : ℝ) else 0) *
              (((m - 2 - ℓ).choose v : ℝ) * (p : ℝ) ^ v * (1 - (p : ℝ)) ^ (m - 2 - ℓ - v))) *
            ∏ i : Fin ℓ, if y i then (p : ℝ) else 1 - (p : ℝ) := by
      intro y
      calc
        _ = (∏ i : Fin ℓ, if y i then (p : ℝ) else 1 - (p : ℝ)) *
              ∑ z : Fin (m - 2 - ℓ) → Bool,
                (if cond (∑ i : Fin ℓ, if y i then 1 else 0)
                      (∑ j : Fin (m - 2 - ℓ), if z j then 1 else 0) then (1 : ℝ) else 0) *
                  ∏ j : Fin (m - 2 - ℓ), if z j then (p : ℝ) else 1 - (p : ℝ) := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun z _ ↦ by ring
        _ = _ := by
            rw [sum_bool_hypercube_bernoulli (m - 2 - ℓ) (p : ℝ)
              (fun v ↦ if cond (∑ i : Fin ℓ, if y i then 1 else 0) v then (1 : ℝ) else 0),
              mul_comm]
    simp_rw [hzy]
    rw [sum_bool_hypercube_bernoulli ℓ (p : ℝ)
      (fun u ↦ ∑ v ∈ Finset.range (m - 2 - ℓ + 1),
        (if cond u v then (1 : ℝ) else 0) *
          (((m - 2 - ℓ).choose v : ℝ) * (p : ℝ) ^ v * (1 - (p : ℝ)) ^ (m - 2 - ℓ - v))),
      binomial_prod_real_eq_sum]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun v _ ↦ by ring
  have h1 := hreal (fun u v ↦ v = u + 1)
  have h2 := hreal (fun u v ↦ u = v + 1)
  have h3 := hreal (fun u v ↦ v = u + 2)
  have h4 := hreal (fun u v ↦ u = v + 2)
  have hdecomp : ∀ (y : Fin ℓ → Bool) (z : Fin (m - 2 - ℓ) → Bool),
      ((p : ℝ) ^ 2 *
          ((if (∑ j : Fin (m - 2 - ℓ), if z j then 1 else 0) =
              (∑ i : Fin ℓ, if y i then 1 else 0) + 1 then (1 : ℝ) else 0) -
            (if (∑ i : Fin ℓ, if y i then 1 else 0) =
              (∑ j : Fin (m - 2 - ℓ), if z j then 1 else 0) + 1 then 1 else 0)) +
        ((p : ℝ) ^ 2 / 2) *
          ((if (∑ j : Fin (m - 2 - ℓ), if z j then 1 else 0) =
              (∑ i : Fin ℓ, if y i then 1 else 0) + 2 then (1 : ℝ) else 0) -
            (if (∑ i : Fin ℓ, if y i then 1 else 0) =
              (∑ j : Fin (m - 2 - ℓ), if z j then 1 else 0) + 2 then 1 else 0))) *
        ((∏ i : Fin ℓ, if y i then (p : ℝ) else 1 - (p : ℝ)) *
          ∏ j : Fin (m - 2 - ℓ), if z j then (p : ℝ) else 1 - (p : ℝ)) =
      (p : ℝ) ^ 2 *
          ((if (∑ j : Fin (m - 2 - ℓ), if z j then 1 else 0) =
              (∑ i : Fin ℓ, if y i then 1 else 0) + 1 then (1 : ℝ) else 0) *
            ((∏ i : Fin ℓ, if y i then (p : ℝ) else 1 - (p : ℝ)) *
              ∏ j : Fin (m - 2 - ℓ), if z j then (p : ℝ) else 1 - (p : ℝ))) -
        (p : ℝ) ^ 2 *
          ((if (∑ i : Fin ℓ, if y i then 1 else 0) =
              (∑ j : Fin (m - 2 - ℓ), if z j then 1 else 0) + 1 then (1 : ℝ) else 0) *
            ((∏ i : Fin ℓ, if y i then (p : ℝ) else 1 - (p : ℝ)) *
              ∏ j : Fin (m - 2 - ℓ), if z j then (p : ℝ) else 1 - (p : ℝ))) +
        (((p : ℝ) ^ 2 / 2) *
          ((if (∑ j : Fin (m - 2 - ℓ), if z j then 1 else 0) =
              (∑ i : Fin ℓ, if y i then 1 else 0) + 2 then (1 : ℝ) else 0) *
            ((∏ i : Fin ℓ, if y i then (p : ℝ) else 1 - (p : ℝ)) *
              ∏ j : Fin (m - 2 - ℓ), if z j then (p : ℝ) else 1 - (p : ℝ))) -
          ((p : ℝ) ^ 2 / 2) *
            ((if (∑ i : Fin ℓ, if y i then 1 else 0) =
                (∑ j : Fin (m - 2 - ℓ), if z j then 1 else 0) + 2 then (1 : ℝ) else 0) *
              ((∏ i : Fin ℓ, if y i then (p : ℝ) else 1 - (p : ℝ)) *
                ∏ j : Fin (m - 2 - ℓ), if z j then (p : ℝ) else 1 - (p : ℝ)))) := by
    intro y z; ring
  simp_rw [hdecomp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [h1, h2, h3, h4]
  ring

private lemma choose_cross_le_one {ℓ k r : ℕ} (hlk : ℓ ≤ k) (hr : r < ℓ) :
    ℓ.choose (r + 1) * k.choose r ≤ ℓ.choose r * k.choose (r + 1) := by
  refine Nat.le_of_mul_le_mul_left ?_ (Nat.succ_pos r)
  have h1 : (r + 1) * (ℓ.choose (r + 1) * k.choose r) =
      ℓ.choose r * k.choose r * (ℓ - r) := by
    calc
      (r + 1) * (ℓ.choose (r + 1) * k.choose r)
        = (ℓ.choose (r + 1) * (r + 1)) * k.choose r := by ring
      _ = (ℓ.choose r * (ℓ - r)) * k.choose r := by rw [Nat.choose_succ_right_eq]
      _ = ℓ.choose r * k.choose r * (ℓ - r) := by ring
  have h2 : (r + 1) * (ℓ.choose r * k.choose (r + 1)) =
      ℓ.choose r * k.choose r * (k - r) := by
    calc
      (r + 1) * (ℓ.choose r * k.choose (r + 1))
        = ℓ.choose r * (k.choose (r + 1) * (r + 1)) := by ring
      _ = ℓ.choose r * (k.choose r * (k - r)) := by rw [Nat.choose_succ_right_eq]
      _ = ℓ.choose r * k.choose r * (k - r) := by ring
  rw [h1, h2]
  exact Nat.mul_le_mul_left _ (by omega)

private lemma choose_cross_le_two {ℓ k r : ℕ} (hlk : ℓ ≤ k) (hr : r + 2 ≤ ℓ) :
    ℓ.choose (r + 2) * k.choose r ≤ ℓ.choose r * k.choose (r + 2) := by
  refine Nat.le_of_mul_le_mul_left ?_ (Nat.mul_pos (Nat.succ_pos r) (Nat.succ_pos (r + 1)))
  have hstep : ∀ n : ℕ, (r + 1) * (r + 2) * n.choose (r + 2) =
      n.choose r * (n - r) * (n - (r + 1)) := by
    intro n
    calc
      (r + 1) * (r + 2) * n.choose (r + 2)
        = (r + 1) * (n.choose (r + 2) * (r + 2)) := by ring
      _ = (r + 1) * (n.choose (r + 1) * (n - (r + 1))) := by rw [Nat.choose_succ_right_eq]
      _ = (n.choose (r + 1) * (r + 1)) * (n - (r + 1)) := by ring
      _ = n.choose r * (n - r) * (n - (r + 1)) := by rw [Nat.choose_succ_right_eq]
  have h1 : (r + 1) * (r + 2) * (ℓ.choose (r + 2) * k.choose r) =
      ℓ.choose r * k.choose r * ((ℓ - r) * (ℓ - (r + 1))) := by
    calc
      (r + 1) * (r + 2) * (ℓ.choose (r + 2) * k.choose r)
        = ((r + 1) * (r + 2) * ℓ.choose (r + 2)) * k.choose r := by ring
      _ = ℓ.choose r * k.choose r * ((ℓ - r) * (ℓ - (r + 1))) := by rw [hstep ℓ]; ring
  have h2 : (r + 1) * (r + 2) * (ℓ.choose r * k.choose (r + 2)) =
      ℓ.choose r * k.choose r * ((k - r) * (k - (r + 1))) := by
    calc
      (r + 1) * (r + 2) * (ℓ.choose r * k.choose (r + 2))
        = ℓ.choose r * ((r + 1) * (r + 2) * k.choose (r + 2)) := by ring
      _ = ℓ.choose r * k.choose r * ((k - r) * (k - (r + 1))) := by rw [hstep k]; ring
  rw [h1, h2]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul (by omega) (by omega))

private lemma binomial_prod_diff_one_eq_sum {m ℓ : ℕ} (p : unitInterval) (hℓ : 2 * ℓ + 2 < m) :
    ((binomial ℓ p).prod (binomial (m - 2 - ℓ) p)).real {uv : ℕ × ℕ | uv.2 = uv.1 + 1} -
        ((binomial ℓ p).prod (binomial (m - 2 - ℓ) p)).real {uv : ℕ × ℕ | uv.1 = uv.2 + 1} =
      ((m - 2 - ℓ).choose (ℓ + 1) : ℝ) * (p : ℝ) ^ (2 * ℓ + 1) *
          (1 - (p : ℝ)) ^ (m - 3 - 2 * ℓ) +
        ∑ r ∈ Finset.range ℓ,
          (((ℓ.choose r * (m - 2 - ℓ).choose (r + 1) : ℕ) : ℝ) -
            ((ℓ.choose (r + 1) * (m - 2 - ℓ).choose r : ℕ) : ℝ)) *
            (p : ℝ) ^ (2 * r + 1) * (1 - (p : ℝ)) ^ (m - 3 - 2 * r) := by
  let k := m - 2 - ℓ
  have hlk : ℓ + 1 ≤ k := by omega
  rw [binomial_prod_real_eq_sum ℓ k p (fun u v ↦ v = u + 1),
    binomial_prod_real_eq_sum ℓ k p (fun u v ↦ u = v + 1)]
  have hA : (∑ u ∈ Finset.range (ℓ + 1), ∑ v ∈ Finset.range (k + 1),
      (if v = u + 1 then (1 : ℝ) else 0) *
        ((ℓ.choose u : ℝ) * (p : ℝ) ^ u * (1 - (p : ℝ)) ^ (ℓ - u)) *
        ((k.choose v : ℝ) * (p : ℝ) ^ v * (1 - (p : ℝ)) ^ (k - v))) =
      ∑ r ∈ Finset.range (ℓ + 1),
        ((ℓ.choose r : ℝ) * (p : ℝ) ^ r * (1 - (p : ℝ)) ^ (ℓ - r)) *
          ((k.choose (r + 1) : ℝ) * (p : ℝ) ^ (r + 1) * (1 - (p : ℝ)) ^ (k - (r + 1))) := by
    refine Finset.sum_congr rfl fun u hu ↦ ?_
    rw [Finset.mem_range] at hu
    rw [Finset.sum_eq_single (u + 1)]
    · simp
    · intro v _ hv
      simp [hv]
    · intro hnot
      exact absurd (Finset.mem_range.mpr (by omega)) hnot
  have hB : (∑ u ∈ Finset.range (ℓ + 1), ∑ v ∈ Finset.range (k + 1),
      (if u = v + 1 then (1 : ℝ) else 0) *
        ((ℓ.choose u : ℝ) * (p : ℝ) ^ u * (1 - (p : ℝ)) ^ (ℓ - u)) *
        ((k.choose v : ℝ) * (p : ℝ) ^ v * (1 - (p : ℝ)) ^ (k - v))) =
      ∑ r ∈ Finset.range ℓ,
        ((ℓ.choose (r + 1) : ℝ) * (p : ℝ) ^ (r + 1) * (1 - (p : ℝ)) ^ (ℓ - (r + 1))) *
          ((k.choose r : ℝ) * (p : ℝ) ^ r * (1 - (p : ℝ)) ^ (k - r)) := by
    rw [Finset.sum_range_succ']
    have h0 : (∑ v ∈ Finset.range (k + 1),
        (if 0 = v + 1 then (1 : ℝ) else 0) *
          ((ℓ.choose 0 : ℝ) * (p : ℝ) ^ 0 * (1 - (p : ℝ)) ^ (ℓ - 0)) *
          ((k.choose v : ℝ) * (p : ℝ) ^ v * (1 - (p : ℝ)) ^ (k - v))) = 0 :=
      Finset.sum_eq_zero fun v _ ↦ by simp
    rw [h0, add_zero]
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    rw [Finset.mem_range] at hr
    rw [Finset.sum_eq_single r]
    · simp
    · intro v _ hv
      simp [hv.symm]
    · intro hnot
      exact absurd (Finset.mem_range.mpr (by omega)) hnot
  have htop : ((ℓ.choose ℓ : ℝ) * (p : ℝ) ^ ℓ * (1 - (p : ℝ)) ^ (ℓ - ℓ)) *
      ((k.choose (ℓ + 1) : ℝ) * (p : ℝ) ^ (ℓ + 1) * (1 - (p : ℝ)) ^ (k - (ℓ + 1))) =
      (k.choose (ℓ + 1) : ℝ) * (p : ℝ) ^ (2 * ℓ + 1) * (1 - (p : ℝ)) ^ (m - 3 - 2 * ℓ) := by
    have hp : (p : ℝ) ^ (2 * ℓ + 1) = (p : ℝ) ^ ℓ * (p : ℝ) ^ (ℓ + 1) := by
      rw [← pow_add]; congr 1; omega
    have hsub : k - (ℓ + 1) = m - 3 - 2 * ℓ := by dsimp only [k]; omega
    simp only [Nat.choose_self, Nat.cast_one, Nat.sub_self, pow_zero, one_mul, mul_one, hsub, hp]
    ring
  rw [hA, hB, Finset.sum_range_succ, add_comm _ (((ℓ.choose ℓ : ℝ) * _ * _) * _),
    add_sub_assoc, ← Finset.sum_sub_distrib, htop]
  congr 1
  refine Finset.sum_congr rfl fun r hr ↦ ?_
  rw [Finset.mem_range] at hr
  have hp1 : (p : ℝ) ^ r * (p : ℝ) ^ (r + 1) = (p : ℝ) ^ (2 * r + 1) := by
    rw [← pow_add]; congr 1; omega
  have hp2 : (1 - (p : ℝ)) ^ (ℓ - r) * (1 - (p : ℝ)) ^ (k - (r + 1)) =
      (1 - (p : ℝ)) ^ (m - 3 - 2 * r) := by
    rw [← pow_add]; congr 1; dsimp only [k]; omega
  have hp3 : (1 - (p : ℝ)) ^ (ℓ - (r + 1)) * (1 - (p : ℝ)) ^ (k - r) =
      (1 - (p : ℝ)) ^ (m - 3 - 2 * r) := by
    rw [← pow_add]; congr 1; dsimp only [k]; omega
  calc
    (ℓ.choose r : ℝ) * (p : ℝ) ^ r * (1 - (p : ℝ)) ^ (ℓ - r) *
        ((k.choose (r + 1) : ℝ) * (p : ℝ) ^ (r + 1) * (1 - (p : ℝ)) ^ (k - (r + 1))) -
      (ℓ.choose (r + 1) : ℝ) * (p : ℝ) ^ (r + 1) * (1 - (p : ℝ)) ^ (ℓ - (r + 1)) *
        ((k.choose r : ℝ) * (p : ℝ) ^ r * (1 - (p : ℝ)) ^ (k - r))
      = (ℓ.choose r * k.choose (r + 1) : ℝ) * ((p : ℝ) ^ r * (p : ℝ) ^ (r + 1)) *
          ((1 - (p : ℝ)) ^ (ℓ - r) * (1 - (p : ℝ)) ^ (k - (r + 1))) -
        (ℓ.choose (r + 1) * k.choose r : ℝ) * ((p : ℝ) ^ r * (p : ℝ) ^ (r + 1)) *
          ((1 - (p : ℝ)) ^ (ℓ - (r + 1)) * (1 - (p : ℝ)) ^ (k - r)) := by ring
    _ = (((ℓ.choose r * k.choose (r + 1) : ℕ) : ℝ) -
          ((ℓ.choose (r + 1) * k.choose r : ℕ) : ℝ)) *
          (p : ℝ) ^ (2 * r + 1) * (1 - (p : ℝ)) ^ (m - 3 - 2 * r) := by
          rw [hp1, hp2, hp3]; push_cast; ring

/-- First binomial tail difference is nonnegative for all $p \in [0, 1]$ and $2\ell + 2 < m$. -/
theorem binomial_prod_diff_one_nonneg {m ℓ : ℕ} (p : unitInterval) (hℓ : 2 * ℓ + 2 < m) :
    0 ≤ ((binomial ℓ p).prod (binomial (m - 2 - ℓ) p)).real {uv : ℕ × ℕ | uv.2 = uv.1 + 1} -
      ((binomial ℓ p).prod (binomial (m - 2 - ℓ) p)).real {uv : ℕ × ℕ | uv.1 = uv.2 + 1} := by
  rw [binomial_prod_diff_one_eq_sum p hℓ]
  have hp0 : 0 ≤ (p : ℝ) := p.2.1
  have hp1 : 0 ≤ 1 - (p : ℝ) := sub_nonneg.mpr p.2.2
  refine add_nonneg (by positivity) (Finset.sum_nonneg fun r hr ↦ ?_)
  rw [Finset.mem_range] at hr
  have hch : ℓ.choose (r + 1) * (m - 2 - ℓ).choose r ≤
      ℓ.choose r * (m - 2 - ℓ).choose (r + 1) :=
    choose_cross_le_one (by omega) hr
  have hdiff : (0 : ℝ) ≤ ((ℓ.choose r * (m - 2 - ℓ).choose (r + 1) : ℕ) : ℝ) -
      ((ℓ.choose (r + 1) * (m - 2 - ℓ).choose r : ℕ) : ℝ) :=
    sub_nonneg.mpr (by exact_mod_cast hch)
  positivity

/-- Strict positivity of the first binomial tail difference for $p \in (0, 1)$ and
$2\ell + 2 < m$. -/
theorem binomial_prod_diff_one_pos {m ℓ : ℕ} {p : unitInterval} (hp0 : 0 < p) (hp1 : p < 1)
    (hℓ : 2 * ℓ + 2 < m) :
    0 < ((binomial ℓ p).prod (binomial (m - 2 - ℓ) p)).real {uv : ℕ × ℕ | uv.2 = uv.1 + 1} -
      ((binomial ℓ p).prod (binomial (m - 2 - ℓ) p)).real {uv : ℕ × ℕ | uv.1 = uv.2 + 1} := by
  rw [binomial_prod_diff_one_eq_sum p hℓ]
  have hp0' : 0 < (p : ℝ) := hp0
  have hp1' : 0 < 1 - (p : ℝ) := sub_pos.mpr hp1
  have hch_pos : 0 < (m - 2 - ℓ).choose (ℓ + 1) := Nat.choose_pos (by omega)
  have hlead : 0 < ((m - 2 - ℓ).choose (ℓ + 1) : ℝ) * (p : ℝ) ^ (2 * ℓ + 1) *
      (1 - (p : ℝ)) ^ (m - 3 - 2 * ℓ) := by positivity
  have hsum : 0 ≤ ∑ r ∈ Finset.range ℓ,
      (((ℓ.choose r * (m - 2 - ℓ).choose (r + 1) : ℕ) : ℝ) -
        ((ℓ.choose (r + 1) * (m - 2 - ℓ).choose r : ℕ) : ℝ)) *
        (p : ℝ) ^ (2 * r + 1) * (1 - (p : ℝ)) ^ (m - 3 - 2 * r) := by
    refine Finset.sum_nonneg fun r hr ↦ ?_
    rw [Finset.mem_range] at hr
    have hch : ℓ.choose (r + 1) * (m - 2 - ℓ).choose r ≤
        ℓ.choose r * (m - 2 - ℓ).choose (r + 1) :=
      choose_cross_le_one (by omega) hr
    have hdiff : (0 : ℝ) ≤ ((ℓ.choose r * (m - 2 - ℓ).choose (r + 1) : ℕ) : ℝ) -
        ((ℓ.choose (r + 1) * (m - 2 - ℓ).choose r : ℕ) : ℝ) :=
      sub_nonneg.mpr (by exact_mod_cast hch)
    positivity
  linarith

/-- Second binomial tail difference is nonnegative for all $p \in [0, 1]$ and $2\ell + 2 < m$. -/
theorem binomial_prod_diff_two_nonneg {m ℓ : ℕ} (p : unitInterval) (hℓ : 2 * ℓ + 2 < m) :
    0 ≤ ((binomial ℓ p).prod (binomial (m - 2 - ℓ) p)).real {uv : ℕ × ℕ | uv.2 = uv.1 + 2} -
      ((binomial ℓ p).prod (binomial (m - 2 - ℓ) p)).real {uv : ℕ × ℕ | uv.1 = uv.2 + 2} := by
  let k := m - 2 - ℓ
  have hlk : ℓ + 1 ≤ k := by omega
  have hp0 : 0 ≤ (p : ℝ) := p.2.1
  have hp1 : 0 ≤ 1 - (p : ℝ) := sub_nonneg.mpr p.2.2
  rcases le_or_gt ℓ 1 with hℓ1 | hℓ2
  · have hzero :
        ((binomial ℓ p).prod (binomial k p)).real {uv : ℕ × ℕ | uv.1 = uv.2 + 2} = 0 := by
      rw [binomial_prod_real_eq_sum ℓ k p (fun u v ↦ u = v + 2)]
      refine Finset.sum_eq_zero fun u hu ↦ Finset.sum_eq_zero fun v _ ↦ ?_
      rw [Finset.mem_range] at hu
      have hne : ¬ (u = v + 2) := by omega
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne]
      ring
    rw [hzero, sub_zero]
    exact MeasureTheory.measureReal_nonneg
  · rw [binomial_prod_real_eq_sum ℓ k p (fun u v ↦ v = u + 2),
      binomial_prod_real_eq_sum ℓ k p (fun u v ↦ u = v + 2)]
    have hA_ge : ∑ r ∈ Finset.range (ℓ - 1),
        ((ℓ.choose r : ℝ) * (p : ℝ) ^ r * (1 - (p : ℝ)) ^ (ℓ - r)) *
          ((k.choose (r + 2) : ℝ) * (p : ℝ) ^ (r + 2) * (1 - (p : ℝ)) ^ (k - (r + 2))) ≤
        ∑ u ∈ Finset.range (ℓ + 1), ∑ v ∈ Finset.range (k + 1),
          (if v = u + 2 then (1 : ℝ) else 0) *
            ((ℓ.choose u : ℝ) * (p : ℝ) ^ u * (1 - (p : ℝ)) ^ (ℓ - u)) *
            ((k.choose v : ℝ) * (p : ℝ) ^ v * (1 - (p : ℝ)) ^ (k - v)) := by
      have hsub : Finset.range (ℓ - 1) ⊆ Finset.range (ℓ + 1) :=
        Finset.range_mono (by omega)
      calc
        ∑ r ∈ Finset.range (ℓ - 1),
            ((ℓ.choose r : ℝ) * (p : ℝ) ^ r * (1 - (p : ℝ)) ^ (ℓ - r)) *
              ((k.choose (r + 2) : ℝ) * (p : ℝ) ^ (r + 2) * (1 - (p : ℝ)) ^ (k - (r + 2)))
          = ∑ u ∈ Finset.range (ℓ - 1), ∑ v ∈ Finset.range (k + 1),
              (if v = u + 2 then (1 : ℝ) else 0) *
                ((ℓ.choose u : ℝ) * (p : ℝ) ^ u * (1 - (p : ℝ)) ^ (ℓ - u)) *
                ((k.choose v : ℝ) * (p : ℝ) ^ v * (1 - (p : ℝ)) ^ (k - v)) := by
              refine Finset.sum_congr rfl fun r hr ↦ ?_
              rw [Finset.mem_range] at hr
              symm
              rw [Finset.sum_eq_single (r + 2)]
              · simp
              · intro v _ hv
                simp [hv]
              · intro hnot
                exact absurd (Finset.mem_range.mpr (by omega)) hnot
        _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hsub fun u _ _ ↦
              Finset.sum_nonneg fun v _ ↦ by split_ifs <;> positivity
    have hB : (∑ u ∈ Finset.range (ℓ + 1), ∑ v ∈ Finset.range (k + 1),
        (if u = v + 2 then (1 : ℝ) else 0) *
          ((ℓ.choose u : ℝ) * (p : ℝ) ^ u * (1 - (p : ℝ)) ^ (ℓ - u)) *
          ((k.choose v : ℝ) * (p : ℝ) ^ v * (1 - (p : ℝ)) ^ (k - v))) =
        ∑ r ∈ Finset.range (ℓ - 1),
          ((ℓ.choose (r + 2) : ℝ) * (p : ℝ) ^ (r + 2) * (1 - (p : ℝ)) ^ (ℓ - (r + 2))) *
            ((k.choose r : ℝ) * (p : ℝ) ^ r * (1 - (p : ℝ)) ^ (k - r)) := by
      have hexp : ℓ + 1 = (ℓ - 1) + 2 := by omega
      rw [hexp, Finset.sum_range_succ', Finset.sum_range_succ']
      have h0 : (∑ v ∈ Finset.range (k + 1),
          (if 0 = v + 2 then (1 : ℝ) else 0) *
            ((ℓ.choose 0 : ℝ) * (p : ℝ) ^ 0 * (1 - (p : ℝ)) ^ (ℓ - 0)) *
            ((k.choose v : ℝ) * (p : ℝ) ^ v * (1 - (p : ℝ)) ^ (k - v))) = 0 :=
        Finset.sum_eq_zero fun v _ ↦ by simp
      have h1 : (∑ v ∈ Finset.range (k + 1),
          (if 1 = v + 2 then (1 : ℝ) else 0) *
            ((ℓ.choose 1 : ℝ) * (p : ℝ) ^ 1 * (1 - (p : ℝ)) ^ (ℓ - 1)) *
            ((k.choose v : ℝ) * (p : ℝ) ^ v * (1 - (p : ℝ)) ^ (k - v))) = 0 :=
        Finset.sum_eq_zero fun v _ ↦ by
          have hne : ¬ ((1 : ℕ) = v + 2) := by omega
          rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne]
          ring
      rw [h0, h1, add_zero, add_zero]
      refine Finset.sum_congr rfl fun r hr ↦ ?_
      rw [Finset.mem_range] at hr
      have hplus : r + 1 + 1 = r + 2 := by omega
      rw [hplus, Finset.sum_eq_single r]
      · simp
      · intro v _ hv
        simp [hv.symm]
      · intro hnot
        exact absurd (Finset.mem_range.mpr (by omega)) hnot
    have hdiff_nonneg : 0 ≤ ∑ r ∈ Finset.range (ℓ - 1),
        (((ℓ.choose r * k.choose (r + 2) : ℕ) : ℝ) -
          ((ℓ.choose (r + 2) * k.choose r : ℕ) : ℝ)) *
          (p : ℝ) ^ (2 * r + 2) * (1 - (p : ℝ)) ^ (m - 4 - 2 * r) := by
      refine Finset.sum_nonneg fun r hr ↦ ?_
      rw [Finset.mem_range] at hr
      have hch : ℓ.choose (r + 2) * k.choose r ≤ ℓ.choose r * k.choose (r + 2) :=
        choose_cross_le_two (by omega) (by omega)
      have hdiff : (0 : ℝ) ≤ ((ℓ.choose r * k.choose (r + 2) : ℕ) : ℝ) -
          ((ℓ.choose (r + 2) * k.choose r : ℕ) : ℝ) := sub_nonneg.mpr (by exact_mod_cast hch)
      positivity
    have hrewrite :
        (∑ r ∈ Finset.range (ℓ - 1),
          ((ℓ.choose r : ℝ) * (p : ℝ) ^ r * (1 - (p : ℝ)) ^ (ℓ - r)) *
            ((k.choose (r + 2) : ℝ) * (p : ℝ) ^ (r + 2) * (1 - (p : ℝ)) ^ (k - (r + 2)))) -
        (∑ r ∈ Finset.range (ℓ - 1),
          ((ℓ.choose (r + 2) : ℝ) * (p : ℝ) ^ (r + 2) * (1 - (p : ℝ)) ^ (ℓ - (r + 2))) *
            ((k.choose r : ℝ) * (p : ℝ) ^ r * (1 - (p : ℝ)) ^ (k - r))) =
        ∑ r ∈ Finset.range (ℓ - 1),
          (((ℓ.choose r * k.choose (r + 2) : ℕ) : ℝ) -
            ((ℓ.choose (r + 2) * k.choose r : ℕ) : ℝ)) *
            (p : ℝ) ^ (2 * r + 2) * (1 - (p : ℝ)) ^ (m - 4 - 2 * r) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun r hr ↦ ?_
      rw [Finset.mem_range] at hr
      have hp_eq : (p : ℝ) ^ r * (p : ℝ) ^ (r + 2) = (p : ℝ) ^ (2 * r + 2) := by
        rw [← pow_add]; congr 1; omega
      have h1_eq1 : (1 - (p : ℝ)) ^ (ℓ - r) * (1 - (p : ℝ)) ^ (k - (r + 2)) =
          (1 - (p : ℝ)) ^ (m - 4 - 2 * r) := by
        rw [← pow_add]; congr 1; dsimp only [k]; omega
      have h1_eq2 : (1 - (p : ℝ)) ^ (ℓ - (r + 2)) * (1 - (p : ℝ)) ^ (k - r) =
          (1 - (p : ℝ)) ^ (m - 4 - 2 * r) := by
        rw [← pow_add]; congr 1; dsimp only [k]; omega
      calc
        (ℓ.choose r : ℝ) * (p : ℝ) ^ r * (1 - (p : ℝ)) ^ (ℓ - r) *
            ((k.choose (r + 2) : ℝ) * (p : ℝ) ^ (r + 2) * (1 - (p : ℝ)) ^ (k - (r + 2))) -
          (ℓ.choose (r + 2) : ℝ) * (p : ℝ) ^ (r + 2) * (1 - (p : ℝ)) ^ (ℓ - (r + 2)) *
            ((k.choose r : ℝ) * (p : ℝ) ^ r * (1 - (p : ℝ)) ^ (k - r))
          = (ℓ.choose r * k.choose (r + 2) : ℝ) * ((p : ℝ) ^ r * (p : ℝ) ^ (r + 2)) *
              ((1 - (p : ℝ)) ^ (ℓ - r) * (1 - (p : ℝ)) ^ (k - (r + 2))) -
            (ℓ.choose (r + 2) * k.choose r : ℝ) * ((p : ℝ) ^ r * (p : ℝ) ^ (r + 2)) *
              ((1 - (p : ℝ)) ^ (ℓ - (r + 2)) * (1 - (p : ℝ)) ^ (k - r)) := by ring
        _ = (((ℓ.choose r * k.choose (r + 2) : ℕ) : ℝ) -
              ((ℓ.choose (r + 2) * k.choose r : ℕ) : ℝ)) *
              (p : ℝ) ^ (2 * r + 2) * (1 - (p : ℝ)) ^ (m - 4 - 2 * r) := by
              rw [hp_eq, h1_eq1, h1_eq2]; push_cast; ring
    linarith

/-- Nonnegativity of the kernel second difference for all $p \in [0, 1]$ and $2\ell + 2 < m$. -/
theorem majorityKernel_secondDiff_nonneg {m ℓ : ℕ} (p : unitInterval) (hℓ : 2 * ℓ + 2 < m) :
    0 ≤ majorityKernel m p p (ℓ + 2) - 2 * majorityKernel m p p (ℓ + 1) +
      majorityKernel m p p ℓ := by
  rw [majorityKernel_secondDiff_eq p hℓ]
  exact add_nonneg (mul_nonneg (sq_nonneg _) (binomial_prod_diff_one_nonneg p hℓ))
    (mul_nonneg (by positivity) (binomial_prod_diff_two_nonneg p hℓ))

/-- Strict positivity of the kernel second difference for $p \in (0, 1)$ and $2\ell + 2 < m$. -/
theorem majorityKernel_secondDiff_pos {m ℓ : ℕ} {p : unitInterval} (hp0 : 0 < p) (hp1 : p < 1)
    (hℓ : 2 * ℓ + 2 < m) :
    0 < majorityKernel m p p (ℓ + 2) - 2 * majorityKernel m p p (ℓ + 1) +
      majorityKernel m p p ℓ := by
  rw [majorityKernel_secondDiff_eq p hℓ]
  have hp_pos : 0 < (p : ℝ) := hp0
  have h1 := mul_pos (sq_pos_of_pos hp_pos) (binomial_prod_diff_one_pos hp0 hp1 hℓ)
  have h2 := mul_nonneg (by positivity : 0 ≤ (p : ℝ) ^ 2 / 2)
    (binomial_prod_diff_two_nonneg p hℓ)
  linarith

/-- At $p = 1$ and $m \ge 3$, the top kernel second difference at $\ell = (m - 1)/2 - 1$ is
strictly positive ($1/2$ for even $m$ and $1$ for odd $m$). -/
theorem majorityKernel_secondDiff_one_one_top {m : ℕ} (hm : 3 ≤ m) :
    0 < majorityKernel m 1 1 ((m - 1) / 2 - 1 + 2) -
      2 * majorityKernel m 1 1 ((m - 1) / 2 - 1 + 1) +
      majorityKernel m 1 1 ((m - 1) / 2 - 1) := by
  simp only [majorityKernel_one_one]
  rcases Nat.even_or_odd m with ⟨n, rfl⟩ | ⟨n, rfl⟩
  · have hn : 2 ≤ n := by omega
    have hidx : (n + n - 1) / 2 - 1 = n - 2 := by omega
    rw [hidx]
    have h1 : n - 2 + 2 = n := by omega
    have h2 : n + n - n = n := by omega
    have h3 : n - 2 + 1 < n + n - (n - 2 + 1) := by omega
    have h4 : n - 2 < n + n - (n - 2) := by omega
    rw [h1, h2, majorityTieWeight_self, majorityTieWeight_of_gt h3,
      majorityTieWeight_of_gt h4]
    norm_num
  · have hn : 1 ≤ n := by omega
    have hidx : (2 * n + 1 - 1) / 2 - 1 = n - 1 := by omega
    rw [hidx]
    have h1 : 2 * n + 1 - (n - 1 + 2) < n - 1 + 2 := by omega
    have h2 : n - 1 + 1 < 2 * n + 1 - (n - 1 + 1) := by omega
    have h3 : n - 1 < 2 * n + 1 - (n - 1) := by omega
    rw [majorityTieWeight_of_lt h1, majorityTieWeight_of_gt h2,
      majorityTieWeight_of_gt h3]
    norm_num

/-! ### 3. Convexity, Concavity, and the $m = 2$ Counterexample -/

/-- For $m \ge 3$ and $p \in (0, 1]$, the second derivative of `majorityPoly m p p` is strictly
positive on $(0, 1/2)$. -/
theorem deriv_deriv_majorityPoly_equal_pos {m : ℕ} {p : unitInterval} (hm : 3 ≤ m) (hp : 0 < p)
    {x : ℝ} (hx : x ∈ Set.Ioo 0 (1 / 2)) :
    0 < deriv (deriv (majorityPoly m p p)) x := by
  rw [deriv_deriv_majorityPoly_equal_eq_sum]
  have hm_pos : 0 < (m : ℝ) * ((m - 1 : ℕ) : ℝ) := by
    have hm1 : 0 < m - 1 := by omega
    positivity
  refine mul_pos hm_pos (Finset.sum_pos' (fun ℓ hℓ ↦ ?_) ?_)
  · rw [Finset.mem_range] at hℓ
    have hk : 0 ≤ majorityKernel m p p (ℓ + 2) - 2 * majorityKernel m p p (ℓ + 1) +
        majorityKernel m p p ℓ := majorityKernel_secondDiff_nonneg p (by omega)
    have hx0 : 0 ≤ x := hx.1.le
    have h1x : 0 ≤ 1 - x := by linarith [hx.2]
    have hpow : x ^ (m - 2 - 2 * ℓ) ≤ (1 - x) ^ (m - 2 - 2 * ℓ) :=
      pow_le_pow_left₀ hx0 (by linarith [hx.2]) _
    have hsub : 0 ≤ (1 - x) ^ (m - 2 - 2 * ℓ) - x ^ (m - 2 - 2 * ℓ) := sub_nonneg.mpr hpow
    positivity
  · refine ⟨(m - 1) / 2 - 1, Finset.mem_range.mpr (by omega), ?_⟩
    set ℓ₀ := (m - 1) / 2 - 1
    have hℓ₀_lt : 2 * ℓ₀ + 2 < m := by omega
    have hk_pos : 0 < majorityKernel m p p (ℓ₀ + 2) - 2 * majorityKernel m p p (ℓ₀ + 1) +
        majorityKernel m p p ℓ₀ := by
      rcases lt_or_eq_of_le (show p ≤ 1 from p.2.2) with hp1 | rfl
      · exact majorityKernel_secondDiff_pos hp hp1 hℓ₀_lt
      · exact majorityKernel_secondDiff_one_one_top hm
    have hch_pos : 0 < ((m - 2).choose ℓ₀ : ℝ) :=
      Nat.cast_pos.mpr (Nat.choose_pos (by omega))
    have hx_pos : 0 < x := hx.1
    have h1x_pos : 0 < 1 - x := by linarith [hx.2]
    have hpow_lt : x ^ (m - 2 - 2 * ℓ₀) < (1 - x) ^ (m - 2 - 2 * ℓ₀) :=
      pow_lt_pow_left₀ (by linarith [hx.2]) hx.1.le (by omega)
    have hsub_pos : 0 < (1 - x) ^ (m - 2 - 2 * ℓ₀) - x ^ (m - 2 - 2 * ℓ₀) :=
      sub_pos.mpr hpow_lt
    positivity

/-- For $m \ge 3$ and $p \in (0, 1]$, the second derivative of `majorityPoly m p p` is strictly
negative on $(1/2, 1)$. -/
theorem deriv_deriv_majorityPoly_equal_neg {m : ℕ} {p : unitInterval} (hm : 3 ≤ m) (hp : 0 < p)
    {x : ℝ} (hx : x ∈ Set.Ioo (1 / 2) 1) :
    deriv (deriv (majorityPoly m p p)) x < 0 := by
  have h1x : 1 - x ∈ Set.Ioo (0 : ℝ) (1 / 2) := ⟨by linarith [hx.2], by linarith [hx.1]⟩
  have hpos := deriv_deriv_majorityPoly_equal_pos hm hp h1x
  rw [deriv_deriv_majorityPoly_one_sub] at hpos
  linarith

/-- For $m \ge 3$ and $p \in (0, 1]$, `majorityPoly m p p` is strictly convex on $[0, 1/2]$. -/
theorem strictConvexOn_majorityPoly_equal {m : ℕ} {p : unitInterval} (hm : 3 ≤ m) (hp : 0 < p) :
    StrictConvexOn ℝ (Set.Icc 0 (1 / 2)) (majorityPoly m p p) := by
  refine strictConvexOn_of_deriv2_pos (convex_Icc 0 (1 / 2))
    (continuous_majorityPoly m p p).continuousOn fun x hx ↦ ?_
  rw [interior_Icc] at hx
  exact deriv_deriv_majorityPoly_equal_pos hm hp hx

/-- For $m \ge 3$ and $p \in (0, 1]$, `majorityPoly m p p` is strictly concave on $[1/2, 1]$. -/
theorem strictConcaveOn_majorityPoly_equal {m : ℕ} {p : unitInterval} (hm : 3 ≤ m) (hp : 0 < p) :
    StrictConcaveOn ℝ (Set.Icc (1 / 2) 1) (majorityPoly m p p) := by
  refine strictConcaveOn_of_deriv2_neg (convex_Icc (1 / 2) 1)
    (continuous_majorityPoly m p p).continuousOn fun x hx ↦ ?_
  rw [interior_Icc] at hx
  exact deriv_deriv_majorityPoly_equal_neg hm hp hx

private lemma deriv_deriv_majorityPoly_equal_nonneg (m : ℕ) (p : unitInterval) {x : ℝ}
    (hx : x ∈ Set.Ioo 0 (1 / 2)) :
    0 ≤ deriv (deriv (majorityPoly m p p)) x := by
  rw [deriv_deriv_majorityPoly_equal_eq_sum]
  refine mul_nonneg (by positivity) (Finset.sum_nonneg fun ℓ hℓ ↦ ?_)
  rw [Finset.mem_range] at hℓ
  have hk : 0 ≤ majorityKernel m p p (ℓ + 2) - 2 * majorityKernel m p p (ℓ + 1) +
      majorityKernel m p p ℓ := majorityKernel_secondDiff_nonneg p (by omega)
  have hx0 : 0 ≤ x := hx.1.le
  have h1x : 0 ≤ 1 - x := by linarith [hx.2]
  have hsub : 0 ≤ (1 - x) ^ (m - 2 - 2 * ℓ) - x ^ (m - 2 - 2 * ℓ) :=
    sub_nonneg.mpr (pow_le_pow_left₀ hx0 (by linarith [hx.2]) _)
  positivity

/-- For all $m \in \mathbb{N}$ and $p \in [0, 1]$, `majorityPoly m p p` is convex on
$[0, 1/2]$. -/
theorem convexOn_majorityPoly_equal (m : ℕ) (p : unitInterval) :
    ConvexOn ℝ (Set.Icc 0 (1 / 2)) (majorityPoly m p p) := by
  refine convexOn_of_deriv2_nonneg (convex_Icc 0 (1 / 2))
    (continuous_majorityPoly m p p).continuousOn
    (differentiable_majorityPoly m p p).differentiableOn
    (fun x _ ↦ (hasDerivAt_deriv_majorityPoly m p p x).differentiableAt.differentiableWithinAt)
    fun x hx ↦ ?_
  rw [interior_Icc] at hx
  exact deriv_deriv_majorityPoly_equal_nonneg m p hx

/-- For all $m \in \mathbb{N}$ and $p \in [0, 1]$, `majorityPoly m p p` is concave on
$[1/2, 1]$. -/
theorem concaveOn_majorityPoly_equal (m : ℕ) (p : unitInterval) :
    ConcaveOn ℝ (Set.Icc (1 / 2) 1) (majorityPoly m p p) := by
  refine concaveOn_of_deriv2_nonpos (convex_Icc (1 / 2) 1)
    (continuous_majorityPoly m p p).continuousOn
    (differentiable_majorityPoly m p p).differentiableOn
    (fun x _ ↦ (hasDerivAt_deriv_majorityPoly m p p x).differentiableAt.differentiableWithinAt)
    fun x hx ↦ ?_
  rw [interior_Icc] at hx
  change deriv (deriv (majorityPoly m p p)) x ≤ 0
  have h1x : 1 - x ∈ Set.Ioo (0 : ℝ) (1 / 2) := ⟨by linarith [hx.2], by linarith [hx.1]⟩
  have hnonneg := deriv_deriv_majorityPoly_equal_nonneg m p h1x
  rw [deriv_deriv_majorityPoly_one_sub] at hnonneg
  linarith

/-- At $m = 2$, the affine polynomial `majorityPoly 2 p p` fails strict convexity on $[0, 1/2]$
for every $p \in [0, 1]$. -/
theorem not_strictConvexOn_majorityPoly_two_equal (p : unitInterval) :
    ¬ StrictConvexOn ℝ (Set.Icc 0 (1 / 2)) (majorityPoly 2 p p) := by
  intro h
  have h0 : (0 : ℝ) ∈ Set.Icc 0 (1 / 2) := by norm_num
  have hhalf : (1 / 2 : ℝ) ∈ Set.Icc 0 (1 / 2) := by norm_num
  have hineq := h.2 h0 hhalf (by norm_num) (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  simp only [smul_eq_mul, majorityPoly_two_diag] at hineq
  linarith

/-- At $m = 2$, the affine polynomial `majorityPoly 2 p p` fails strict concavity on $[1/2, 1]$
for every $p \in [0, 1]$. -/
theorem not_strictConcaveOn_majorityPoly_two_equal (p : unitInterval) :
    ¬ StrictConcaveOn ℝ (Set.Icc (1 / 2) 1) (majorityPoly 2 p p) := by
  intro h
  have hhalf : (1 / 2 : ℝ) ∈ Set.Icc (1 / 2) 1 := by norm_num
  have h1 : (1 : ℝ) ∈ Set.Icc (1 / 2) 1 := by norm_num
  have hineq := h.2 hhalf h1 (by norm_num) (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  simp only [smul_eq_mul, majorityPoly_two_diag] at hineq
  linarith

end Papers.arxiv_2405_12418

end
