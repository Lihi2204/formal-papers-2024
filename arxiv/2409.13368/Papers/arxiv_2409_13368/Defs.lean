module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thi Thu Nguyen, "Goldbach representations
   with several primes", arXiv:2409.13368, https://arxiv.org/abs/2409.13368, DOI:
   https://doi.org/10.1016/j.jnt.2025.07.008. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.ExplicitPrimeAbundancy.HadamardZeta
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.NumberTheory.LSeries.RiemannZeta

import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ZetaExplicitFormula
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.NumberTheory.ZetaValues

/-!
# Core Definitions and Basic Estimates for Goldbach Representations with Several Primes

This module defines the arithmetic, analytic, and circle-method objects studied in
Thi Thu Nguyen, *Goldbach representations with several primes* (`arXiv:2409.13368v1`, §§1–4),
together with their foundational APIs and basic unconditional and conditional bounds:

* `goldbachWeight`: the weighted `k`-prime Goldbach representation function
  `G_k(n) = ∑_{n₁ + ⋯ + n_k = n} Λ(n₁) ⋯ Λ(n_k)`, its expansion over `Fin k`-tuples,
  nonnegativity, support `n ≥ k`, and trivial upper bound `G_k(n) ≤ n^{k - 1} (log n)^k`.
* `singularSeriesFactor` and `singularSeries`: the local factors and Euler product
  `𝔖_k(n)` appearing in the Hardy–Littlewood asymptotic for `G_k(n)`.
* `goldbachAverage` and `goldbachError`: the average order `S_k(X) = ∑_{n ≤ X} G_k(n)`
  and remainder `E_k(X) = S_k(X) - X^k / k!`.
* `goldbachZeroTerm` and `goldbachZeroSum`: the nontrivial-zero oscillatory sum `H_k(X)`,
  absolute summability for `k ≥ 2` and `X > 0`, reality via conjugation pairing, and the
  critical-line bound `|H_k(X)| ≤ C_k X^{k - 1/2}` under `RiemannHypothesis`.
* `psiIterated` and `goldbachIterated`: the iterated Cesàro sums `ψ_j(x)` and `T_j(X, m)`.
* `addChar`, `vonMangoldtCentered`, `expSumCentered`, `centeredGoldbachCoeff`,
  `dirichletKernel`, and `intervalMean`: the circle-method exponential sums `e(α)`,
  `S_0(α, x)`, `B_k(n, x)`, `I(X, α)`, expected value `E_X`, and the linear bound
  `‖S_0(α, x)‖ ≤ C X` for `x ∈ [X, 2X]`.
* `zetaZeroSup`, `zetaZeroCoeff`, and `goldbachDirichletSeries`: the supremum `B` of real
  parts of nontrivial zeros of `ζ` (with `1 / 2 ≤ B ≤ 1`), residue coefficients `r_k(ρ)`,
  and the Dirichlet series `f_k(s) = ∑_{n ≥ 1} G_k(n) n^{-s}`.

* **Source correspondence** (`arXiv:2409.13368v1`): Section 1 definitions (`G_k`, `𝔖_k`, `S_k`,
  `E_k`, `H_k`), Section 2 definitions (`ψ_j`, `T_j`, `e`, `S_0`, `B_k`, `I`, `E_X`,
  `\label{S_0}`), and Section 4 definitions (`B`, Remark 4.1, `r_k`, `f_k`).
* **Source discrepancies**: None for these definitions.

All statements are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

@[expose] public section

open Complex ComplexConjugate Filter Finset MeasureTheory Metric Real Set Topology
open scoped BigOperators ArithmeticFunction

namespace Papers.arxiv_2409_13368

/-! ### 1. Weighted Goldbach representation function `G_k(n)` -/

/-- Weighted Goldbach representation function `G_k(n) = ∑_{n₁ + ⋯ + n_k = n} Λ(n₁) ⋯ Λ(n_k)`,
defined recursively via additive convolution of `ArithmeticFunction.vonMangoldt`. -/
noncomputable def goldbachWeight : ℕ → ℕ → ℝ
  | 0, n => if n = 0 then 1 else 0
  | k + 1, n => ∑ m ∈ Finset.range (n + 1), goldbachWeight k m * Λ (n - m)

/-- Definitional unfolding of `goldbachWeight`. -/
theorem goldbachWeight_def (k n : ℕ) :
    goldbachWeight k n = match k with
      | 0 => if n = 0 then 1 else 0
      | k' + 1 => ∑ m ∈ Finset.range (n + 1), goldbachWeight k' m * Λ (n - m) := by
  cases k <;> rfl

/-- Base case `G_0(n) = 1_{n = 0}`. -/
@[simp, grind =]
theorem goldbachWeight_zero (n : ℕ) : goldbachWeight 0 n = if n = 0 then 1 else 0 := rfl

/-- Recursive step `G_{k + 1}(n) = ∑_{m ≤ n} G_k(m) Λ(n - m)`. -/
@[simp, grind =]
theorem goldbachWeight_succ (k n : ℕ) :
    goldbachWeight (k + 1) n =
      ∑ m ∈ Finset.range (n + 1), goldbachWeight k m * Λ (n - m) := rfl

/-- For `k = 1`, `G_1(n) = Λ(n)` for every `n : ℕ`. -/
@[grind =]
theorem goldbachWeight_one (n : ℕ) : goldbachWeight 1 n = Λ n := by
  simp [goldbachWeight_succ, goldbachWeight_zero]

/-- `G_k(n)` is nonnegative for all `k, n : ℕ`. -/
@[simp]
theorem goldbachWeight_nonneg (k n : ℕ) : 0 ≤ goldbachWeight k n := by
  induction k generalizing n with
  | zero =>
    rw [goldbachWeight_zero]
    split_ifs <;> norm_num
  | succ k ih =>
    rw [goldbachWeight_succ]
    exact Finset.sum_nonneg fun m _ ↦
      mul_nonneg (ih m) ArithmeticFunction.vonMangoldt_nonneg

/-- `G_k(n) = 0` whenever `n < k`. -/
@[simp, grind =]
theorem goldbachWeight_eq_zero_of_lt {k n : ℕ} (h : n < k) : goldbachWeight k n = 0 := by
  induction k generalizing n with
  | zero => omega
  | succ k ih =>
    rw [goldbachWeight_succ]
    refine Finset.sum_eq_zero fun m hm ↦ ?_
    rw [Finset.mem_range] at hm
    by_cases hmk : m < k
    · rw [ih hmk, zero_mul]
    · have hnm : n - m = 0 := by omega
      rw [hnm, ArithmeticFunction.map_zero, mul_zero]

/-- `G_k(0) = 0` for all `k ≥ 1`. -/
@[simp, grind =]
theorem goldbachWeight_zero_right {k : ℕ} (hk : 1 ≤ k) : goldbachWeight k 0 = 0 :=
  goldbachWeight_eq_zero_of_lt hk

private lemma goldbachWeight_eq_sum_pi_of_le {k n N : ℕ} (hnN : n ≤ N) :
    goldbachWeight k n =
      ∑ a ∈ (Finset.univ : Finset (Fin k)).pi (fun _ : Fin k ↦ Finset.Icc 1 N),
        if ∑ i : Fin k, a i (Finset.mem_univ i) = n then
          ∏ i : Fin k, Λ (a i (Finset.mem_univ i))
        else 0 := by
  induction k generalizing n with
  | zero =>
    have huniv :
        ((Finset.univ : Finset (Fin 0)).pi (fun _ : Fin 0 ↦ Finset.Icc 1 N)) =
        {fun i _ ↦ Fin.elim0 i} := by
      ext a
      simp only [Finset.mem_pi, Finset.mem_singleton]
      constructor
      · intro _
        ext i
        exact Fin.elim0 i
      · rintro rfl i
        exact Fin.elim0 i
    rw [goldbachWeight_zero, huniv, Finset.sum_singleton]
    simp only [Finset.univ_eq_empty, Finset.sum_empty, Finset.prod_empty]
    by_cases hn : n = 0
    · subst hn; simp
    · have hne : (0 : ℕ) ≠ n := Ne.symm hn
      simp [hn, hne]
  | succ k ih =>
    let D : Finset (Fin k) := Finset.univ
    let E : Finset (Fin (k + 1)) := Finset.univ
    let T : Finset ℕ := Finset.Icc 1 N
    let g : (∀ i ∈ D, ℕ) × ℕ → Fin (k + 1) → ℕ := fun p ↦
      Fin.lastCases p.2 (fun j ↦ p.1 j (Finset.mem_univ j))
    let f : (∀ i ∈ D, ℕ) × ℕ → (∀ i ∈ E, ℕ) := fun p i _ ↦ g p i
    have hf_mem : ∀ p ∈ D.pi (fun _ ↦ T) ×ˢ T, f p ∈ E.pi (fun _ ↦ T) := by
      intro p hp
      rw [Finset.mem_product, Finset.mem_pi] at hp
      rw [Finset.mem_pi]
      intro i hi
      change g p i ∈ T
      cases i using Fin.lastCases with
      | last => simpa [g] using hp.2
      | cast j => simpa [g] using hp.1 j (Finset.mem_univ j)
    have hf_inj : ∀ p₁ ∈ D.pi (fun _ ↦ T) ×ˢ T, ∀ p₂ ∈ D.pi (fun _ ↦ T) ×ˢ T,
        f p₁ = f p₂ → p₁ = p₂ := by
      intro p₁ _ p₂ _ h
      ext1
      · ext j _
        have := congrFun (congrFun h j.castSucc) (Finset.mem_univ j.castSucc)
        simpa [f, g] using this
      · have := congrFun (congrFun h (Fin.last k)) (Finset.mem_univ (Fin.last k))
        simpa [f, g] using this
    have hf_surj : ∀ a ∈ E.pi (fun _ ↦ T), ∃ p ∈ D.pi (fun _ ↦ T) ×ˢ T, f p = a := by
      intro a ha
      rw [Finset.mem_pi] at ha
      refine ⟨(fun j _ ↦ a j.castSucc (Finset.mem_univ j.castSucc),
        a (Fin.last k) (Finset.mem_univ (Fin.last k))), ?_, ?_⟩
      · rw [Finset.mem_product, Finset.mem_pi]
        exact ⟨fun j _ ↦ ha j.castSucc (Finset.mem_univ j.castSucc),
          ha (Fin.last k) (Finset.mem_univ (Fin.last k))⟩
      · have h_eq : ∀ i : Fin (k + 1),
            g (fun j _ ↦ a j.castSucc (Finset.mem_univ j.castSucc),
              a (Fin.last k) (Finset.mem_univ (Fin.last k))) i =
              a i (Finset.mem_univ i) := by
          intro i
          cases i using Fin.lastCases <;> simp [g]
        ext i hi
        exact h_eq i
    have hbij :
        ∑ a ∈ E.pi (fun _ ↦ T),
            (if ∑ i : Fin (k + 1), a i (Finset.mem_univ i) = n then
              ∏ i : Fin (k + 1), Λ (a i (Finset.mem_univ i))
            else 0) =
          ∑ p ∈ D.pi (fun _ ↦ T) ×ˢ T,
            (if ∑ i : Fin (k + 1), f p i (Finset.mem_univ i) = n then
              ∏ i : Fin (k + 1), Λ (f p i (Finset.mem_univ i))
            else 0) :=
      (Finset.sum_nbij f hf_mem hf_inj hf_surj (fun _ _ ↦ rfl)).symm
    change goldbachWeight (k + 1) n =
      ∑ a ∈ E.pi (fun _ ↦ T),
        if ∑ i : Fin (k + 1), a i (Finset.mem_univ i) = n then
          ∏ i : Fin (k + 1), Λ (a i (Finset.mem_univ i))
        else 0
    rw [hbij, Finset.sum_product]
    have hterm : ∀ a' ∈ D.pi (fun _ ↦ T), ∀ x ∈ T,
        (if ∑ i : Fin (k + 1), f (a', x) i (Finset.mem_univ i) = n then
          ∏ i : Fin (k + 1), Λ (f (a', x) i (Finset.mem_univ i))
        else 0) =
        ∑ m ∈ Finset.range (n + 1),
          (if ∑ i : Fin k, a' i (Finset.mem_univ i) = m then
            ∏ i : Fin k, Λ (a' i (Finset.mem_univ i))
          else 0) *
            (if x = n - m then Λ x else 0) := by
      intro a' _ x hx
      have hx1 : 1 ≤ x := (Finset.mem_Icc.mp hx).1
      have hsum_f :
          ∑ i : Fin (k + 1), f (a', x) i (Finset.mem_univ i) =
            (∑ i : Fin k, a' i (Finset.mem_univ i)) + x := by
        rw [Fin.sum_univ_castSucc]
        simp [f, g, add_comm]
      have hprod_f :
          ∏ i : Fin (k + 1), Λ (f (a', x) i (Finset.mem_univ i)) =
            (∏ i : Fin k, Λ (a' i (Finset.mem_univ i))) * Λ x := by
        rw [Fin.prod_univ_castSucc]
        simp [f, g, mul_comm]
      rw [hsum_f, hprod_f]
      by_cases htot : (∑ i : Fin k, a' i (Finset.mem_univ i)) + x = n
      · rw [ite_eq_left_iff.mpr (fun h ↦ (h htot).elim)]
        have hm_mem : (∑ i : Fin k, a' i (Finset.mem_univ i)) ∈ Finset.range (n + 1) := by
          rw [Finset.mem_range]; omega
        rw [Finset.sum_eq_single (∑ i : Fin k, a' i (Finset.mem_univ i))]
        · have hx_eq : x = n - ∑ i : Fin k, a' i (Finset.mem_univ i) := by omega
          simp [hx_eq]
        · intro m _ hm_ne
          have hne' : ∑ i : Fin k, a' i (Finset.mem_univ i) ≠ m := Ne.symm hm_ne
          simp [hne']
        · intro hnot
          exact (hnot hm_mem).elim
      · rw [ite_eq_right_iff.mpr (fun h ↦ (htot h).elim)]
        symm
        refine Finset.sum_eq_zero fun m hm ↦ ?_
        rw [Finset.mem_range] at hm
        by_cases h1 : ∑ i : Fin k, a' i (Finset.mem_univ i) = m
        · have h2 : x ≠ n - m := by omega
          simp [h1, h2]
        · simp [h1]
    calc goldbachWeight (k + 1) n
        = ∑ m ∈ Finset.range (n + 1), goldbachWeight k m * Λ (n - m) := goldbachWeight_succ k n
      _ = ∑ m ∈ Finset.range (n + 1),
            (∑ a' ∈ D.pi (fun _ ↦ T),
              if ∑ i : Fin k, a' i (Finset.mem_univ i) = m then
                ∏ i : Fin k, Λ (a' i (Finset.mem_univ i))
              else 0) *
            (∑ x ∈ T, if x = n - m then Λ x else 0) := by
          refine Finset.sum_congr rfl fun m hm ↦ ?_
          rw [Finset.mem_range] at hm
          rw [ih (by omega)]
          congr 1
          by_cases hnm : n - m = 0
          · rw [hnm, ArithmeticFunction.map_zero]
            symm
            refine Finset.sum_eq_zero fun x hx ↦ ?_
            have hx1 : 1 ≤ x := (Finset.mem_Icc.mp hx).1
            simp [show x ≠ 0 by omega]
          · have hmem : n - m ∈ T := by
              rw [Finset.mem_Icc]
              exact ⟨by omega, by omega⟩
            rw [Finset.sum_eq_single (n - m)]
            · simp
            · intro x _ hx_ne
              simp [hx_ne]
            · intro hnot
              exact (hnot hmem).elim
      _ = ∑ a' ∈ D.pi (fun _ ↦ T), ∑ x ∈ T, ∑ m ∈ Finset.range (n + 1),
            (if ∑ i : Fin k, a' i (Finset.mem_univ i) = m then
              ∏ i : Fin k, Λ (a' i (Finset.mem_univ i))
            else 0) *
              (if x = n - m then Λ x else 0) := by
          simp_rw [Finset.sum_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun a' _ ↦ ?_
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]
      _ = ∑ a' ∈ D.pi (fun _ ↦ T), ∑ x ∈ T,
            (if ∑ i : Fin (k + 1), f (a', x) i (Finset.mem_univ i) = n then
              ∏ i : Fin (k + 1), Λ (f (a', x) i (Finset.mem_univ i))
            else 0) := by
          refine Finset.sum_congr rfl fun a' ha' ↦ Finset.sum_congr rfl fun x hx ↦ ?_
          exact (hterm a' ha' x hx).symm

/-- Tuple expansion `G_k(n) = ∑_{n₁ + ⋯ + n_k = n} Λ(n₁) ⋯ Λ(n_k)` over `Fin k`-tuples in
`[1, n]^k`. -/
theorem goldbachWeight_eq_sum_pi (k n : ℕ) :
    goldbachWeight k n =
      ∑ a ∈ (Finset.univ : Finset (Fin k)).pi (fun _ : Fin k ↦ Finset.Icc 1 n),
        if ∑ i : Fin k, a i (Finset.mem_univ i) = n then
          ∏ i : Fin k, Λ (a i (Finset.mem_univ i))
        else 0 :=
  goldbachWeight_eq_sum_pi_of_le le_rfl

/-- Trivial pointwise upper bound `G_k(n) ≤ n^{k - 1} (log n)^k` for `k ≥ 1` and `n ≥ 1`. -/
theorem goldbachWeight_le {k n : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n) :
    goldbachWeight k n ≤ (n : ℝ) ^ (k - 1) * (Real.log n) ^ k := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  induction m generalizing n with
  | zero =>
    simp only [goldbachWeight_one, Nat.sub_self, pow_zero, pow_one, one_mul]
    exact ArithmeticFunction.vonMangoldt_le_log
  | succ m ih =>
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hlogn_nn : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast hn)
    have hsplit : goldbachWeight (m + 2) n =
        ∑ r ∈ Finset.Icc 1 n, goldbachWeight (m + 1) r * Λ (n - r) := by
      rw [goldbachWeight_succ]
      have hrange : Finset.range (n + 1) = insert 0 (Finset.Icc 1 n) := by
        ext r; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
      rw [hrange, Finset.sum_insert (by simp), goldbachWeight_zero_right (by omega), zero_mul,
        zero_add]
    rw [hsplit]
    have hterm : ∀ r ∈ Finset.Icc 1 n,
        goldbachWeight (m + 1) r * Λ (n - r) ≤
          ((n : ℝ) ^ m * (Real.log n) ^ (m + 1)) * Real.log n := by
      intro r hr
      rw [Finset.mem_Icc] at hr
      have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr.1
      have hgr : goldbachWeight (m + 1) r ≤ (n : ℝ) ^ m * (Real.log n) ^ (m + 1) := by
        have h1 : goldbachWeight (m + 1) r ≤ (r : ℝ) ^ m * (Real.log r) ^ (m + 1) :=
          ih hr.1 (by omega)
        have hr_le : (r : ℝ) ≤ (n : ℝ) := by exact_mod_cast hr.2
        have hlogr_le : Real.log r ≤ Real.log n := Real.log_le_log hr_pos hr_le
        have hlogr_nn : 0 ≤ Real.log r := Real.log_nonneg (by exact_mod_cast hr.1)
        exact h1.trans (mul_le_mul (pow_le_pow_left₀ hr_pos.le hr_le m)
          (pow_le_pow_left₀ hlogr_nn hlogr_le (m + 1)) (by positivity) (by positivity))
      have hΛ : Λ (n - r) ≤ Real.log n := by
        rcases eq_or_ne (n - r) 0 with h0 | hne
        · rw [h0, ArithmeticFunction.map_zero]
          exact hlogn_nn
        · have hnr_pos : (0 : ℝ) < ((n - r : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hne)
          have hnr_le : ((n - r : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.sub_le n r
          exact ArithmeticFunction.vonMangoldt_le_log.trans (Real.log_le_log hnr_pos hnr_le)
      exact mul_le_mul hgr hΛ ArithmeticFunction.vonMangoldt_nonneg (by positivity)
    calc ∑ r ∈ Finset.Icc 1 n, goldbachWeight (m + 1) r * Λ (n - r)
        ≤ ∑ _r ∈ Finset.Icc 1 n, ((n : ℝ) ^ m * (Real.log n) ^ (m + 1)) * Real.log n :=
          Finset.sum_le_sum hterm
      _ = (n : ℝ) * (((n : ℝ) ^ m * (Real.log n) ^ (m + 1)) * Real.log n) := by
          rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
      _ = (n : ℝ) ^ (m + 1 + 1 - 1) * (Real.log n) ^ (m + 1 + 1) := by
          simp only [Nat.add_sub_cancel]
          ring

/-! ### 2. Singular series `𝔖_k(n)` -/

/-- Local prime factor in the singular series `𝔖_k(n)`. -/
noncomputable def singularSeriesFactor (k n p : ℕ) : ℝ :=
  if p ∣ n then 1 - ((-1 : ℝ) / ((p : ℝ) - 1)) ^ (k - 1)
  else 1 - ((-1 : ℝ) / ((p : ℝ) - 1)) ^ k

/-- Definitional unfolding of `singularSeriesFactor`. -/
theorem singularSeriesFactor_def (k n p : ℕ) :
    singularSeriesFactor k n p =
      if p ∣ n then 1 - ((-1 : ℝ) / ((p : ℝ) - 1)) ^ (k - 1)
      else 1 - ((-1 : ℝ) / ((p : ℝ) - 1)) ^ k := rfl

/-- Local factor of `𝔖_k(n)` at a prime dividing `n`. -/
@[simp, grind =]
theorem singularSeriesFactor_of_dvd {k n p : ℕ} (hp : p ∣ n) :
    singularSeriesFactor k n p = 1 - ((-1 : ℝ) / ((p : ℝ) - 1)) ^ (k - 1) :=
  ite_eq_left_iff.mpr fun h ↦ (h hp).elim

/-- Local factor of `𝔖_k(n)` at a prime not dividing `n`. -/
@[simp, grind =]
theorem singularSeriesFactor_of_not_dvd {k n p : ℕ} (hp : ¬ p ∣ n) :
    singularSeriesFactor k n p = 1 - ((-1 : ℝ) / ((p : ℝ) - 1)) ^ k :=
  ite_eq_right_iff.mpr fun h ↦ (hp h).elim

/-- The Goldbach singular series
`𝔖_k(n) = ∏_{p ∣ n} (1 - (-1/(p - 1))^{k - 1}) ∏_{p ∤ n} (1 - (-1/(p - 1))^k)`. -/
noncomputable def singularSeries (k n : ℕ) : ℝ :=
  ∏' p : Nat.Primes, singularSeriesFactor k n p

/-- Definitional unfolding of `singularSeries`. -/
theorem singularSeries_def (k n : ℕ) :
    singularSeries k n = ∏' p : Nat.Primes, singularSeriesFactor k n p := rfl

/-! ### 3. Average order `S_k(X)` and error `E_k(X)` -/

/-- Average order `S_k(X) = ∑_{n ≤ X} G_k(n)` of the weighted Goldbach function. -/
noncomputable def goldbachAverage (k : ℕ) (X : ℝ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 ⌊X⌋₊, goldbachWeight k n

/-- Definitional unfolding of `goldbachAverage`. -/
theorem goldbachAverage_def (k : ℕ) (X : ℝ) :
    goldbachAverage k X = ∑ n ∈ Finset.Icc 1 ⌊X⌋₊, goldbachWeight k n := rfl

/-- Error term `E_k(X) = S_k(X) - X^k / k!` in the asymptotic formula for `S_k(X)`. -/
noncomputable def goldbachError (k : ℕ) (X : ℝ) : ℝ :=
  goldbachAverage k X - X ^ k / (k.factorial : ℝ)

/-- Definitional unfolding of `goldbachError`. -/
theorem goldbachError_def (k : ℕ) (X : ℝ) :
    goldbachError k X = goldbachAverage k X - X ^ k / (k.factorial : ℝ) := rfl

/-- `S_k(X) ≥ 0` for all `k : ℕ` and `X : ℝ`. -/
@[simp]
theorem goldbachAverage_nonneg (k : ℕ) (X : ℝ) : 0 ≤ goldbachAverage k X :=
  Finset.sum_nonneg fun n _ ↦ goldbachWeight_nonneg k n

/-- `S_k(X) = 0` whenever `X < 1`. -/
@[simp, grind =]
theorem goldbachAverage_of_lt_one (k : ℕ) {X : ℝ} (hX : X < 1) : goldbachAverage k X = 0 := by
  have hfl : ⌊X⌋₊ = 0 := Nat.floor_eq_zero.mpr hX
  simp [goldbachAverage_def, hfl]

/-- `S_k(X)` depends only on `⌊X⌋₊`. -/
@[simp, grind =]
theorem goldbachAverage_floor (k : ℕ) (X : ℝ) :
    goldbachAverage k (⌊X⌋₊ : ℝ) = goldbachAverage k X := by
  simp [goldbachAverage_def]

/-- First difference `S_k(n) - S_k(n - 1) = G_k(n)` for `n ≥ 1`. -/
theorem goldbachAverage_natCast_sub (k : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    goldbachAverage k (n : ℝ) - goldbachAverage k ((n - 1 : ℕ) : ℝ) = goldbachWeight k n := by
  simp only [goldbachAverage_def, Nat.floor_natCast]
  have hinsert : Finset.Icc 1 n = insert n (Finset.Icc 1 (n - 1)) := by
    ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have hnot : n ∉ Finset.Icc 1 (n - 1) := by
    simp only [Finset.mem_Icc]; omega
  rw [hinsert, Finset.sum_insert hnot]
  ring

/-! ### 4. Nontrivial-zero sum `H_k(X)` -/

/-- Individual nontrivial-zero term `-k X^{ρ + k - 1} / (ρ (ρ + 1) ⋯ (ρ + k - 1))`
in the explicit formula oscillatory main term `H_k(X)`. -/
noncomputable def goldbachZeroTerm (k : ℕ) (X : ℝ) (i : Complex.ZetaZeroIdx) : ℂ :=
  -(k : ℂ) * (X : ℂ) ^ (Complex.zetaZeroVal i + (k : ℂ) - 1) /
    (∏ j ∈ Finset.range k, (Complex.zetaZeroVal i + (j : ℂ)))

/-- Definitional unfolding of `goldbachZeroTerm`. -/
theorem goldbachZeroTerm_def (k : ℕ) (X : ℝ) (i : Complex.ZetaZeroIdx) :
    goldbachZeroTerm k X i =
      -(k : ℂ) * (X : ℂ) ^ (Complex.zetaZeroVal i + (k : ℂ) - 1) /
        (∏ j ∈ Finset.range k, (Complex.zetaZeroVal i + (j : ℂ))) := rfl

/-- Oscillatory nontrivial-zero sum `H_k(X) = -k ∑_ρ X^{ρ + k - 1} / (ρ (ρ + 1) ⋯ (ρ + k - 1))`
(real part of the sum over all nontrivial zeros `ρ` of `ζ` counted with multiplicity). -/
noncomputable def goldbachZeroSum (k : ℕ) (X : ℝ) : ℝ :=
  (∑' i : Complex.ZetaZeroIdx, goldbachZeroTerm k X i).re

/-- Definitional unfolding of `goldbachZeroSum`. -/
theorem goldbachZeroSum_def (k : ℕ) (X : ℝ) :
    goldbachZeroSum k X = (∑' i : Complex.ZetaZeroIdx, goldbachZeroTerm k X i).re := rfl

private lemma prod_norm_range_ge_half_norm_sq {ρ : ℂ} {k : ℕ} (hk : 2 ≤ k)
    (hre_le : |ρ.re| ≤ 1) (him : 1 < |ρ.im|) (hnorm2 : 2 < ‖ρ‖) :
    ‖ρ‖ ^ 2 / 2 ≤ ‖∏ j ∈ Finset.range k, (ρ + (j : ℂ))‖ := by
  rw [norm_prod]
  have h0_mem : 0 ∈ Finset.range k := Finset.mem_range.mpr (by omega)
  have h1_mem : 1 ∈ (Finset.range k).erase 0 :=
    Finset.mem_erase.mpr ⟨by decide, Finset.mem_range.mpr (by omega)⟩
  have hsplit : ∏ j ∈ Finset.range k, ‖ρ + (j : ℂ)‖ =
      ‖ρ + (0 : ℂ)‖ *
        (‖ρ + (1 : ℂ)‖ * ∏ j ∈ ((Finset.range k).erase 0).erase 1, ‖ρ + (j : ℂ)‖) := by
    rw [← Finset.mul_prod_erase (Finset.range k) _ h0_mem,
      ← Finset.mul_prod_erase ((Finset.range k).erase 0) _ h1_mem]
    simp only [Nat.cast_zero, Nat.cast_one]
  rw [hsplit]
  have htail_ge1 : 1 ≤ ∏ j ∈ ((Finset.range k).erase 0).erase 1, ‖ρ + (j : ℂ)‖ := by
    have hone : ∀ s : Finset ℕ,
        (∀ j ∈ s, 1 ≤ ‖ρ + (j : ℂ)‖) → 1 ≤ ∏ j ∈ s, ‖ρ + (j : ℂ)‖ := by
      intro s
      induction s using Finset.induction_on with
      | empty => intro _; simp
      | insert a t ha ih =>
        intro hs
        rw [Finset.prod_insert ha]
        have ha1 := hs a (Finset.mem_insert_self a t)
        have ht1 := ih fun j hj ↦ hs j (Finset.mem_insert_of_mem hj)
        nlinarith
    refine hone _ fun j _ ↦ ?_
    have him_eq : (ρ + (j : ℂ)).im = ρ.im := by simp
    calc (1 : ℝ) ≤ |ρ.im| := him.le
      _ = |(ρ + (j : ℂ)).im| := by rw [him_eq]
      _ ≤ ‖ρ + (j : ℂ)‖ := Complex.abs_im_le_norm _
  have h0 : ‖ρ + (0 : ℂ)‖ = ‖ρ‖ := by simp
  have h1 : ‖ρ‖ / 2 ≤ ‖ρ + (1 : ℂ)‖ := by
    have him_eq : (ρ + (1 : ℂ)).im = ρ.im := by simp
    have hre : ‖ρ‖ ≤ 1 + |ρ.im| := by
      linarith [Complex.norm_le_abs_re_add_abs_im ρ]
    calc ‖ρ‖ / 2 ≤ |ρ.im| := by linarith
      _ = |(ρ + (1 : ℂ)).im| := by rw [him_eq]
      _ ≤ ‖ρ + (1 : ℂ)‖ := Complex.abs_im_le_norm _
  have hρ_pos : 0 < ‖ρ‖ := by linarith
  have h1_nn : 0 ≤ ‖ρ + (1 : ℂ)‖ := norm_nonneg _
  have hprod2 : ‖ρ + (1 : ℂ)‖ ≤
      ‖ρ + (1 : ℂ)‖ * ∏ j ∈ ((Finset.range k).erase 0).erase 1, ‖ρ + (j : ℂ)‖ :=
    le_mul_of_one_le_right h1_nn htail_ge1
  rw [h0]
  nlinarith

/-- Absolute summability of the series defining `H_k(X)` for `k ≥ 2` and `X > 0`. -/
theorem summable_goldbachZeroTerm {k : ℕ} (hk : 2 ≤ k) {X : ℝ} (hX : 0 < X) :
    Summable (goldbachZeroTerm k X) := by
  let M : ℝ := 2 * (k : ℝ) * max (X ^ ((k : ℝ) - 1)) (X ^ (k : ℝ))
  refine Summable.of_norm
    ((Complex.summable_zetaZeroVal_inv_norm_sq.mul_left M).of_norm_bounded_eventually ?_)
  filter_upwards [(Complex.finite_zetaZeroIdx_norm_le 2).eventually_cofinite_notMem] with i hi
  rw [Real.norm_of_nonneg (norm_nonneg _)]
  set ρ : ℂ := Complex.zetaZeroVal i
  have hgt2 : 2 < ‖ρ‖ := not_le.mp hi
  have hρ_pos : 0 < ‖ρ‖ := by linarith
  have hstrip : 0 < ρ.re ∧ ρ.re < 1 ∧ ρ.im ≠ 0 := Complex.zetaZeroVal_mem_criticalStrip i
  have hre_le1 : |ρ.re| ≤ 1 := by
    rw [abs_of_pos hstrip.1]
    exact hstrip.2.1.le
  have him_gt1 : 1 < |ρ.im| := by
    linarith [Complex.norm_le_abs_re_add_abs_im ρ]
  have hnum : ‖-(k : ℂ) * (X : ℂ) ^ (ρ + (k : ℂ) - 1)‖ ≤
      (k : ℝ) * max (X ^ ((k : ℝ) - 1)) (X ^ (k : ℝ)) := by
    rw [norm_mul, norm_neg, Complex.norm_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hX]
    simp only [add_re, sub_re, natCast_re, one_re]
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg k)
    rcases le_or_gt 1 X with hX1 | hX1
    · exact (Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)).trans (le_max_right _ _)
    · exact (Real.rpow_le_rpow_of_exponent_ge hX hX1.le (by linarith)).trans (le_max_left _ _)
  have hden := prod_norm_range_ge_half_norm_sq hk hre_le1 him_gt1 hgt2
  rw [goldbachZeroTerm_def, norm_div]
  have hden_pos : 0 < ‖ρ‖ ^ 2 / 2 := by positivity
  calc ‖-(k : ℂ) * (X : ℂ) ^ (ρ + (k : ℂ) - 1)‖ / ‖∏ j ∈ Finset.range k, (ρ + (j : ℂ))‖
      ≤ ((k : ℝ) * max (X ^ ((k : ℝ) - 1)) (X ^ (k : ℝ))) / (‖ρ‖ ^ 2 / 2) :=
        div_le_div₀ (by positivity) hnum hden_pos hden
    _ = M * (‖ρ‖ ^ 2)⁻¹ := by
        dsimp only [M]
        field_simp [hρ_pos.ne']

/-- Conjugation symmetry of the individual zero terms for `X > 0`. -/
theorem goldbachZeroTerm_zetaZeroConj (k : ℕ) {X : ℝ} (hX : 0 < X) (i : Complex.ZetaZeroIdx) :
    goldbachZeroTerm k X (Complex.zetaZeroConj i) =
      starRingEnd ℂ (goldbachZeroTerm k X i) := by
  simp only [goldbachZeroTerm_def, Complex.zetaZeroVal_zetaZeroConj, map_div₀, map_mul, map_neg,
    map_natCast, map_prod, map_add]
  congr 2
  have hpow : ∀ w : ℂ, (X : ℂ) ^ (conj w) = conj ((X : ℂ) ^ w) := by
    intro w
    have hX0 : (X : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hX.ne'
    rw [Complex.cpow_def_of_ne_zero hX0, Complex.cpow_def_of_ne_zero hX0, ← Complex.exp_conj,
      map_mul, ← Complex.ofReal_log hX.le, Complex.conj_ofReal]
  have harg : Complex.zetaZeroVal i + (k : ℂ) - 1 =
      conj (conj (Complex.zetaZeroVal i) + (k : ℂ) - 1) := by
    simp
  rw [harg, hpow, Complex.conj_conj]

/-- The imaginary part of `∑'_i goldbachZeroTerm k X i` vanishes for `X > 0`. -/
theorem im_tsum_goldbachZeroTerm_eq_zero (k : ℕ) {X : ℝ} (hX : 0 < X) :
    (∑' i : Complex.ZetaZeroIdx, goldbachZeroTerm k X i).im = 0 := by
  by_cases hsum : Summable (goldbachZeroTerm k X)
  · set S : ℂ := ∑' i : Complex.ZetaZeroIdx, goldbachZeroTerm k X i
    have hconj : S = starRingEnd ℂ S := by
      calc S = ∑' i : Complex.ZetaZeroIdx, goldbachZeroTerm k X (Complex.zetaZeroConj i) :=
            (Complex.zetaZeroConj.tsum_eq _).symm
        _ = ∑' i : Complex.ZetaZeroIdx, starRingEnd ℂ (goldbachZeroTerm k X i) :=
            tsum_congr (goldbachZeroTerm_zetaZeroConj k hX)
        _ = starRingEnd ℂ S := by
            simpa [S] using (Complex.conjCLE.map_tsum (f := goldbachZeroTerm k X)).symm
    have him : S.im = -S.im := by
      simpa using congrArg Complex.im hconj
    linarith
  · rw [tsum_eq_zero_of_not_summable hsum, zero_im]

/-- Coercion of `goldbachZeroSum k X` to `ℂ` recovers the full complex zero sum for `X > 0`. -/
theorem ofReal_goldbachZeroSum (k : ℕ) {X : ℝ} (hX : 0 < X) :
    ((goldbachZeroSum k X : ℝ) : ℂ) = ∑' i : Complex.ZetaZeroIdx, goldbachZeroTerm k X i := by
  apply Complex.ext
  · rfl
  · simp [im_tsum_goldbachZeroTerm_eq_zero k hX]

/-- Under `RiemannHypothesis`, `|H_k(X)| ≤ C_k X^{k - 1/2}` for all `k ≥ 2` and `X ≥ 1`. -/
theorem goldbachZeroSum_eq_criticalLine_bound (hRH : RiemannHypothesis)
    {k : ℕ} (hk : 2 ≤ k) :
    ∃ C : ℝ, 0 < C ∧ ∀ {X : ℝ}, 1 ≤ X →
      |goldbachZeroSum k X| ≤ C * X ^ ((k : ℝ) - 1 / 2) := by
  let F : Finset Complex.ZetaZeroIdx := (Complex.finite_zetaZeroIdx_norm_le 2).toFinset
  let C_fin : ℝ := ∑ i ∈ F,
    (k : ℝ) / ‖∏ j ∈ Finset.range k, (Complex.zetaZeroVal i + (j : ℂ))‖
  let C : ℝ := C_fin + 2 * (k : ℝ) *
    (∑' i : Complex.ZetaZeroIdx, (‖Complex.zetaZeroVal i‖ ^ 2)⁻¹) + 1
  have hC_fin_nn : 0 ≤ C_fin := Finset.sum_nonneg fun _ _ ↦ by positivity
  have htsum_nn : 0 ≤ ∑' i : Complex.ZetaZeroIdx, (‖Complex.zetaZeroVal i‖ ^ 2)⁻¹ :=
    tsum_nonneg fun _ ↦ by positivity
  refine ⟨C, by positivity, fun {X} hX1 ↦ ?_⟩
  have hX0 : 0 < X := by linarith
  have hsum := summable_goldbachZeroTerm hk hX0
  have hre_le : |goldbachZeroSum k X| ≤ ∑' i : Complex.ZetaZeroIdx, ‖goldbachZeroTerm k X i‖ :=
    (Complex.abs_re_le_norm _).trans (norm_tsum_le_tsum_norm hsum.norm)
  let b : Complex.ZetaZeroIdx → ℝ := fun i ↦
    if i ∈ F then
      ((k : ℝ) / ‖∏ j ∈ Finset.range k, (Complex.zetaZeroVal i + (j : ℂ))‖) *
        X ^ ((k : ℝ) - 1 / 2)
    else
      (2 * (k : ℝ) * (‖Complex.zetaZeroVal i‖ ^ 2)⁻¹) * X ^ ((k : ℝ) - 1 / 2)
  have hb_sum : Summable b := by
    have h1 : Summable fun i : Complex.ZetaZeroIdx ↦
        if i ∈ F then
          ((k : ℝ) / ‖∏ j ∈ Finset.range k, (Complex.zetaZeroVal i + (j : ℂ))‖) *
            X ^ ((k : ℝ) - 1 / 2)
        else 0 :=
      summable_of_ne_finset_zero (s := F) fun i hi ↦ by simp [hi]
    have h2 : Summable fun i : Complex.ZetaZeroIdx ↦
        if i ∈ F then 0
        else (2 * (k : ℝ) * (‖Complex.zetaZeroVal i‖ ^ 2)⁻¹) * X ^ ((k : ℝ) - 1 / 2) := by
      have hbase := (Complex.summable_zetaZeroVal_inv_norm_sq.mul_left (2 * (k : ℝ))).mul_right
        (X ^ ((k : ℝ) - 1 / 2))
      refine hbase.of_nonneg_of_le (fun i ↦ by split_ifs <;> positivity) fun i ↦ ?_
      split_ifs
      · positivity
      · exact le_rfl
    refine (h1.add h2).congr fun i ↦ ?_
    dsimp only [b]
    split_ifs <;> ring
  have hpt : ∀ i : Complex.ZetaZeroIdx, ‖goldbachZeroTerm k X i‖ ≤ b i := by
    intro i
    set ρ : ℂ := Complex.zetaZeroVal i
    have hstrip : 0 < ρ.re ∧ ρ.re < 1 ∧ ρ.im ≠ 0 := Complex.zetaZeroVal_mem_criticalStrip i
    have hρ_re : ρ.re = 1 / 2 := by
      have hξ : TauCeti.LFunctions.zetaEntireCompletion ρ = 0 :=
        Complex.zetaEntireCompletion_zetaZeroVal i
      have h1 : ρ ≠ 1 := fun h ↦ by rw [h, one_re] at hstrip; linarith
      have hζ : riemannZeta ρ = 0 :=
        (Complex.zetaEntireCompletion_eq_zero_iff_riemannZeta_eq_zero hstrip.1 h1).mp hξ
      have htriv : ¬ ∃ n : ℕ, ρ = -2 * (n + 1) := by
        rintro ⟨n, hn⟩
        have hre := congrArg Complex.re hn
        simp only [mul_re, neg_re, re_ofNat, im_ofNat, neg_im, add_re, add_im, natCast_re,
          natCast_im, one_re, one_im] at hre
        linarith [hstrip.1, (Nat.cast_nonneg (α := ℝ) n)]
      exact hRH ρ hζ htriv h1
    have hnum_eq : ‖-(k : ℂ) * (X : ℂ) ^ (ρ + (k : ℂ) - 1)‖ =
        (k : ℝ) * X ^ ((k : ℝ) - 1 / 2) := by
      rw [norm_mul, norm_neg, Complex.norm_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hX0]
      simp only [add_re, sub_re, natCast_re, one_re, hρ_re]
      congr 2
      ring
    dsimp only [b]
    rw [goldbachZeroTerm_def, norm_div, hnum_eq]
    by_cases hiF : i ∈ F
    · rw [ite_eq_left_iff.mpr (fun h ↦ (h hiF).elim), div_mul_eq_mul_div]
    · rw [ite_eq_right_iff.mpr (fun h ↦ (hiF h).elim)]
      have hgt2 : 2 < ‖ρ‖ := by
        have hnot : ¬ ‖ρ‖ ≤ 2 := by simpa [F, Set.Finite.mem_toFinset] using hiF
        exact not_le.mp hnot
      have hρ_pos : 0 < ‖ρ‖ := by linarith
      have hre_le1 : |ρ.re| ≤ 1 := by
        rw [hρ_re, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
        norm_num
      have him_gt1 : 1 < |ρ.im| := by
        linarith [Complex.norm_le_abs_re_add_abs_im ρ]
      have hden := prod_norm_range_ge_half_norm_sq hk hre_le1 him_gt1 hgt2
      have hden_pos : 0 < ‖ρ‖ ^ 2 / 2 := by positivity
      calc (k : ℝ) * X ^ ((k : ℝ) - 1 / 2) / ‖∏ j ∈ Finset.range k, (ρ + (j : ℂ))‖
          ≤ (k : ℝ) * X ^ ((k : ℝ) - 1 / 2) / (‖ρ‖ ^ 2 / 2) :=
            div_le_div₀ (by positivity) le_rfl hden_pos hden
        _ = (2 * (k : ℝ) * (‖ρ‖ ^ 2)⁻¹) * X ^ ((k : ℝ) - 1 / 2) := by
            field_simp [hρ_pos.ne']
  have htsum_b : ∑' i : Complex.ZetaZeroIdx, b i ≤
      (C_fin + 2 * (k : ℝ) * (∑' i : Complex.ZetaZeroIdx, (‖Complex.zetaZeroVal i‖ ^ 2)⁻¹)) *
        X ^ ((k : ℝ) - 1 / 2) := by
    have hsplit : b = (fun i ↦ if i ∈ F then
          ((k : ℝ) / ‖∏ j ∈ Finset.range k, (Complex.zetaZeroVal i + (j : ℂ))‖) *
            X ^ ((k : ℝ) - 1 / 2) else 0) +
        (fun i ↦ if i ∈ F then 0 else
          (2 * (k : ℝ) * (‖Complex.zetaZeroVal i‖ ^ 2)⁻¹) * X ^ ((k : ℝ) - 1 / 2)) := by
      ext i; dsimp only [b, Pi.add_apply]; split_ifs <;> ring
    have h1 : Summable fun i : Complex.ZetaZeroIdx ↦ if i ∈ F then
        ((k : ℝ) / ‖∏ j ∈ Finset.range k, (Complex.zetaZeroVal i + (j : ℂ))‖) *
          X ^ ((k : ℝ) - 1 / 2) else 0 :=
      summable_of_ne_finset_zero (s := F) fun i hi ↦ by simp [hi]
    have h2 : Summable fun i : Complex.ZetaZeroIdx ↦ if i ∈ F then 0 else
        (2 * (k : ℝ) * (‖Complex.zetaZeroVal i‖ ^ 2)⁻¹) * X ^ ((k : ℝ) - 1 / 2) := by
      have hbase := (Complex.summable_zetaZeroVal_inv_norm_sq.mul_left (2 * (k : ℝ))).mul_right
        (X ^ ((k : ℝ) - 1 / 2))
      refine hbase.of_nonneg_of_le (fun i ↦ by split_ifs <;> positivity) fun i ↦ ?_
      split_ifs
      · positivity
      · exact le_rfl
    rw [hsplit]
    simp only [Pi.add_apply]
    rw [h1.tsum_add h2, tsum_eq_sum (s := F) fun i hi ↦ by simp [hi]]
    have hsum1 : ∑ i ∈ F, (if i ∈ F then
        ((k : ℝ) / ‖∏ j ∈ Finset.range k, (Complex.zetaZeroVal i + (j : ℂ))‖) *
          X ^ ((k : ℝ) - 1 / 2) else 0) = C_fin * X ^ ((k : ℝ) - 1 / 2) := by
      have hcongr : ∑ i ∈ F, (if i ∈ F then
          ((k : ℝ) / ‖∏ j ∈ Finset.range k, (Complex.zetaZeroVal i + (j : ℂ))‖) *
            X ^ ((k : ℝ) - 1 / 2) else 0) =
          ∑ i ∈ F, ((k : ℝ) / ‖∏ j ∈ Finset.range k, (Complex.zetaZeroVal i + (j : ℂ))‖) *
            X ^ ((k : ℝ) - 1 / 2) :=
        Finset.sum_congr rfl fun i hi ↦ ite_eq_left_iff.mpr fun h ↦ (h hi).elim
      rw [hcongr, ← Finset.sum_mul]
    have hsum2 : ∑' i : Complex.ZetaZeroIdx, (if i ∈ F then 0 else
        (2 * (k : ℝ) * (‖Complex.zetaZeroVal i‖ ^ 2)⁻¹) * X ^ ((k : ℝ) - 1 / 2)) ≤
        (2 * (k : ℝ) * ∑' i : Complex.ZetaZeroIdx, (‖Complex.zetaZeroVal i‖ ^ 2)⁻¹) *
          X ^ ((k : ℝ) - 1 / 2) := by
      rw [← tsum_mul_left, ← tsum_mul_right]
      refine h2.tsum_le_tsum (fun i ↦ ?_)
        ((Complex.summable_zetaZeroVal_inv_norm_sq.mul_left (2 * (k : ℝ))).mul_right _)
      split_ifs
      · positivity
      · exact le_rfl
    rw [hsum1]
    linarith
  have hXpow_nn : 0 ≤ X ^ ((k : ℝ) - 1 / 2) := Real.rpow_nonneg hX0.le _
  calc |goldbachZeroSum k X|
      ≤ ∑' i : Complex.ZetaZeroIdx, ‖goldbachZeroTerm k X i‖ := hre_le
    _ ≤ ∑' i : Complex.ZetaZeroIdx, b i := hsum.norm.tsum_le_tsum hpt hb_sum
    _ ≤ (C_fin + 2 * (k : ℝ) * (∑' i : Complex.ZetaZeroIdx, (‖Complex.zetaZeroVal i‖ ^ 2)⁻¹)) *
          X ^ ((k : ℝ) - 1 / 2) := htsum_b
    _ ≤ C * X ^ ((k : ℝ) - 1 / 2) := by dsimp only [C]; nlinarith

/-! ### 5. Iterated Chebyshev and Goldbach functions `ψ_j(x)` and `T_j(X, m)` -/

/-- `j`-th iterated Chebyshev sum `ψ_j(x) = (1 / j!) ∑_{n ≤ x} Λ(n) (x - n)^j`. -/
noncomputable def psiIterated (j : ℕ) (x : ℝ) : ℝ :=
  ((j.factorial : ℝ))⁻¹ * ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, Λ n * (x - (n : ℝ)) ^ j

/-- Definitional unfolding of `psiIterated`. -/
theorem psiIterated_def (j : ℕ) (x : ℝ) :
    psiIterated j x =
      ((j.factorial : ℝ))⁻¹ * ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, Λ n * (x - (n : ℝ)) ^ j := rfl

/-- `j`-th iterated Goldbach sum `T_j(X, m) = (1 / j!) ∑_{n ≤ X} (X - n)^j G_m(n)`. -/
noncomputable def goldbachIterated (j m : ℕ) (X : ℝ) : ℝ :=
  ((j.factorial : ℝ))⁻¹ *
    ∑ n ∈ Finset.Icc 1 ⌊X⌋₊, (X - (n : ℝ)) ^ j * goldbachWeight m n

/-- Definitional unfolding of `goldbachIterated`. -/
theorem goldbachIterated_def (j m : ℕ) (X : ℝ) :
    goldbachIterated j m X =
      ((j.factorial : ℝ))⁻¹ *
        ∑ n ∈ Finset.Icc 1 ⌊X⌋₊, (X - (n : ℝ)) ^ j * goldbachWeight m n := rfl

/-- `ψ_0(x) = ψ(x)` for all `x : ℝ`. -/
@[simp, grind =]
theorem psiIterated_zero_eq_psi (x : ℝ) : psiIterated 0 x = Chebyshev.psi x := by
  simp only [psiIterated_def, Nat.factorial_zero, Nat.cast_one, inv_one, pow_zero, mul_one,
    one_mul, Chebyshev.psi]
  congr 1

/-- `T_0(X, m) = S_m(X)` for all `m : ℕ` and `X : ℝ`. -/
@[simp, grind =]
theorem goldbachIterated_zero_eq (m : ℕ) (X : ℝ) :
    goldbachIterated 0 m X = goldbachAverage m X := by
  simp [goldbachIterated_def, goldbachAverage_def]

/-- `ψ_j(x) ≥ 0` for all `j : ℕ` and `x ≥ 0`. -/
theorem psiIterated_nonneg (j : ℕ) {x : ℝ} (hx : 0 ≤ x) : 0 ≤ psiIterated j x := by
  rw [psiIterated_def]
  refine mul_nonneg (by positivity) (Finset.sum_nonneg fun n hn ↦ ?_)
  have hn_le : (n : ℝ) ≤ x := (Nat.le_floor_iff hx).mp (Finset.mem_Icc.mp hn).2
  exact mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (pow_nonneg (sub_nonneg.mpr hn_le) j)

/-- `T_j(X, m) ≥ 0` for all `j, m : ℕ` and `X ≥ 0`. -/
theorem goldbachIterated_nonneg (j m : ℕ) {X : ℝ} (hX : 0 ≤ X) : 0 ≤ goldbachIterated j m X := by
  rw [goldbachIterated_def]
  refine mul_nonneg (by positivity) (Finset.sum_nonneg fun n hn ↦ ?_)
  have hn_le : (n : ℝ) ≤ X := (Nat.le_floor_iff hX).mp (Finset.mem_Icc.mp hn).2
  exact mul_nonneg (pow_nonneg (sub_nonneg.mpr hn_le) j) (goldbachWeight_nonneg m n)

/-- `ψ_j(x) = 0` whenever `x < 1`. -/
@[simp, grind =]
theorem psiIterated_of_lt_one (j : ℕ) {x : ℝ} (hx : x < 1) : psiIterated j x = 0 := by
  have hfl : ⌊x⌋₊ = 0 := Nat.floor_eq_zero.mpr hx
  simp [psiIterated_def, hfl]

/-- `T_j(X, m) = 0` whenever `X < 1`. -/
@[simp, grind =]
theorem goldbachIterated_of_lt_one (j m : ℕ) {X : ℝ} (hX : X < 1) : goldbachIterated j m X = 0 := by
  have hfl : ⌊X⌋₊ = 0 := Nat.floor_eq_zero.mpr hX
  simp [goldbachIterated_def, hfl]

/-! ### 6. Circle-method exponential sums and Lemma `\label{S_0}` -/

/-- Standard additive character `e(α) = exp(2π i α)`. -/
noncomputable def addChar (α : ℝ) : ℂ :=
  Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (α : ℂ))

/-- Definitional unfolding of `addChar`. -/
theorem addChar_def (α : ℝ) :
    addChar α = Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (α : ℂ)) := rfl

/-- `e(0) = 1`. -/
@[simp, grind =]
theorem addChar_zero : addChar 0 = 1 := by
  simp [addChar_def]

/-- `‖e(α)‖ = 1` for every `α : ℝ`. -/
@[simp, grind =]
theorem norm_addChar (α : ℝ) : ‖addChar α‖ = 1 := by
  have h : 2 * (Real.pi : ℂ) * Complex.I * (α : ℂ) = ((2 * Real.pi * α : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [addChar_def, h, Complex.norm_exp_ofReal_mul_I]

/-- Multiplicativity `e(α + β) = e(α) e(β)`. -/
theorem addChar_add (α β : ℝ) : addChar (α + β) = addChar α * addChar β := by
  rw [addChar_def, addChar_def, addChar_def, ← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- Conjugation `e(-α) = conj (e(α))`. -/
theorem addChar_neg (α : ℝ) : addChar (-α) = starRingEnd ℂ (addChar α) := by
  rw [addChar_def, addChar_def, ← Complex.exp_conj]
  congr 1
  push_cast
  simp only [map_mul, map_ofNat, conj_ofReal, conj_I]
  ring

/-- Periodicity `e(m) = 1` for `m : ℤ`. -/
@[simp, grind =]
theorem addChar_intCast (m : ℤ) : addChar (m : ℝ) = 1 := by
  have h : 2 * (Real.pi : ℂ) * Complex.I * ((m : ℝ) : ℂ) =
      (m : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
    push_cast; ring
  rw [addChar_def, h, Complex.exp_int_mul_two_pi_mul_I]

/-- Centered von Mangoldt function `Λ_0(n) = Λ(n) - 1`. -/
noncomputable def vonMangoldtCentered (n : ℕ) : ℝ := Λ n - 1

/-- Definitional unfolding of `vonMangoldtCentered`. -/
theorem vonMangoldtCentered_def (n : ℕ) : vonMangoldtCentered n = Λ n - 1 := rfl

/-- Centered prime exponential sum `S_0(α, x) = ∑_{n ≤ x} Λ_0(n) e(n α)`. -/
noncomputable def expSumCentered (α x : ℝ) : ℂ :=
  ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (vonMangoldtCentered n : ℂ) * addChar ((n : ℝ) * α)

/-- Definitional unfolding of `expSumCentered`. -/
theorem expSumCentered_def (α x : ℝ) :
    expSumCentered α x =
      ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (vonMangoldtCentered n : ℂ) * addChar ((n : ℝ) * α) := rfl

/-- Centered Goldbach convolution coefficient
`B_k(n, x) = ∑_{n₁ + ⋯ + n_k = n, n_i ≤ x} Λ_0(n₁) ⋯ Λ_0(n_k)`. -/
noncomputable def centeredGoldbachCoeff (k n : ℕ) (x : ℝ) : ℝ :=
  ∑ a ∈ (Finset.univ : Finset (Fin k)).pi (fun _ : Fin k ↦ Finset.Icc 1 ⌊x⌋₊),
    if ∑ i : Fin k, a i (Finset.mem_univ i) = n then
      ∏ i : Fin k, vonMangoldtCentered (a i (Finset.mem_univ i))
    else 0

/-- Definitional unfolding of `centeredGoldbachCoeff`. -/
theorem centeredGoldbachCoeff_def (k n : ℕ) (x : ℝ) :
    centeredGoldbachCoeff k n x =
      ∑ a ∈ (Finset.univ : Finset (Fin k)).pi (fun _ : Fin k ↦ Finset.Icc 1 ⌊x⌋₊),
        if ∑ i : Fin k, a i (Finset.mem_univ i) = n then
          ∏ i : Fin k, vonMangoldtCentered (a i (Finset.mem_univ i))
        else 0 := rfl

/-- Dirichlet exponential kernel `I(X, α) = ∑_{n ≤ X} e(n α)`. -/
noncomputable def dirichletKernel (X α : ℝ) : ℂ :=
  ∑ n ∈ Finset.Icc 1 ⌊X⌋₊, addChar ((n : ℝ) * α)

/-- Definitional unfolding of `dirichletKernel`. -/
theorem dirichletKernel_def (X α : ℝ) :
    dirichletKernel X α = ∑ n ∈ Finset.Icc 1 ⌊X⌋₊, addChar ((n : ℝ) * α) := rfl

/-- Dyadic expected-value operator `E_X(f) = X⁻¹ ∫_X^{2X} f(x) dx`. -/
noncomputable def intervalMean (X : ℝ) (f : ℝ → ℂ) : ℂ :=
  (X : ℂ)⁻¹ * ∫ x in X..(2 * X), f x

/-- Definitional unfolding of `intervalMean`. -/
theorem intervalMean_def (X : ℝ) (f : ℝ → ℂ) :
    intervalMean X f = (X : ℂ)⁻¹ * ∫ x in X..(2 * X), f x := rfl

/-- Uniform bound for the centered exponential sum: there exists `C > 0` such that for all
`X ≥ 1`, `x ∈ [X, 2X]`, and `α : ℝ`, `‖expSumCentered α x‖ ≤ C * X`. -/
theorem norm_expSumCentered_le :
    ∃ C : ℝ, 0 < C ∧ ∀ {X x α : ℝ}, 1 ≤ X → x ∈ Set.Icc X (2 * X) →
      ‖expSumCentered α x‖ ≤ C * X := by
  have hlog4_nn : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  refine ⟨2 * (Real.log 4 + 5), by positivity, fun {X x α} hX hx ↦ ?_⟩
  have hx_nn : 0 ≤ x := by linarith [hx.1]
  have hterm : ∀ n ∈ Finset.Icc 1 ⌊x⌋₊,
      ‖(vonMangoldtCentered n : ℂ) * addChar ((n : ℝ) * α)‖ ≤ Λ n + 1 := by
    intro n _
    rw [norm_mul, norm_addChar, mul_one, Complex.norm_real, Real.norm_eq_abs,
      vonMangoldtCentered_def]
    calc |Λ n - 1| ≤ |Λ n| + |(1 : ℝ)| := abs_sub _ _
      _ = Λ n + 1 := by
          rw [abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg, abs_one]
  have hpsi_eq : ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, Λ n = Chebyshev.psi x := by
    rw [Chebyshev.psi]
    congr 1
  calc ‖expSumCentered α x‖
      ≤ ∑ n ∈ Finset.Icc 1 ⌊x⌋₊,
          ‖(vonMangoldtCentered n : ℂ) * addChar ((n : ℝ) * α)‖ := norm_sum_le _ _
    _ ≤ ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (Λ n + 1) := Finset.sum_le_sum hterm
    _ = (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, Λ n) + (⌊x⌋₊ : ℝ) := by
          rw [Finset.sum_add_distrib]
          simp [Finset.sum_const]
    _ = Chebyshev.psi x + (⌊x⌋₊ : ℝ) := by rw [hpsi_eq]
    _ ≤ (Real.log 4 + 4) * x + x :=
          add_le_add (Chebyshev.psi_le_const_mul_self hx_nn) (Nat.floor_le hx_nn)
    _ = (Real.log 4 + 5) * x := by ring
    _ ≤ (Real.log 4 + 5) * (2 * X) :=
          mul_le_mul_of_nonneg_left hx.2 (by linarith)
    _ = 2 * (Real.log 4 + 5) * X := by ring

/-! ### 7. Section 4 objects and Remark 4.1 (`B`, `r_k(ρ)`, `f_k(s)`) -/

/-- Supremum `B = sup {Re(ρ) : ζ(ρ) = 0}` of real parts of nontrivial zeros of `ζ`. -/
noncomputable def zetaZeroSup : ℝ :=
  sSup {σ : ℝ | ∃ i : Complex.ZetaZeroIdx, (Complex.zetaZeroVal i).re = σ}

/-- Definitional unfolding of `zetaZeroSup`. -/
theorem zetaZeroSup_def :
    zetaZeroSup = sSup {σ : ℝ | ∃ i : Complex.ZetaZeroIdx, (Complex.zetaZeroVal i).re = σ} := rfl

/-- Residue coefficient `r_k(ρ) = -k / (ρ (ρ + 1) ⋯ (ρ + k - 2))` in Granville's formula. -/
noncomputable def zetaZeroCoeff (k : ℕ) (ρ : ℂ) : ℂ :=
  -(k : ℂ) / (∏ j ∈ Finset.range (k - 1), (ρ + (j : ℂ)))

/-- Definitional unfolding of `zetaZeroCoeff`. -/
theorem zetaZeroCoeff_def (k : ℕ) (ρ : ℂ) :
    zetaZeroCoeff k ρ = -(k : ℂ) / (∏ j ∈ Finset.range (k - 1), (ρ + (j : ℂ))) := rfl

/-- Dirichlet series `f_k(s) = ∑_{n ≥ 1} G_k(n) n^{-s}` attached to `G_k(n)`. -/
noncomputable def goldbachDirichletSeries (k : ℕ) (s : ℂ) : ℂ :=
  ∑' n : ℕ, if n = 0 then 0 else (goldbachWeight k n : ℂ) / (n : ℂ) ^ s

/-- Definitional unfolding of `goldbachDirichletSeries`. -/
theorem goldbachDirichletSeries_def (k : ℕ) (s : ℂ) :
    goldbachDirichletSeries k s =
      ∑' n : ℕ, if n = 0 then 0 else (goldbachWeight k n : ℂ) / (n : ℂ) ^ s := rfl

/-- Unconditional existence of at least one nontrivial zero of `ζ`: if `ξ` had no zeros,
`ξ'/ξ` would vanish identically by the Hadamard partial-fraction formula, forcing `ξ(2) = ξ(0)`. -/
theorem nonempty_zetaZeroIdx : Nonempty Complex.ZetaZeroIdx := by
  by_contra hempty
  have hξ_ne : ∀ s : ℂ, TauCeti.LFunctions.zetaEntireCompletion s ≠ 0 := by
    intro s hs
    have hdiv := (Complex.divisor_zetaEntireCompletion_ne_zero_iff s).mpr hs
    let ρ : Complex.ZetaZeroSupport := ⟨s, hdiv⟩
    exact hempty ⟨⟨ρ, ⟨0, Complex.zetaZeroMult_pos ρ⟩⟩⟩
  have hderiv0 : ∀ s : ℂ, deriv TauCeti.LFunctions.zetaEntireCompletion s = 0 := by
    intro s
    have hlog := Complex.logDeriv_zetaEntireCompletion_eq_half_tsum (hξ_ne s)
    have hemp : IsEmpty Complex.ZetaZeroIdx := not_nonempty_iff.mp hempty
    rw [tsum_empty, mul_zero, logDeriv_apply, div_eq_zero_iff] at hlog
    exact hlog.resolve_right (hξ_ne s)
  have hconst : TauCeti.LFunctions.zetaEntireCompletion 2 =
      TauCeti.LFunctions.zetaEntireCompletion 0 := by
    refine is_const_of_fderiv_eq_zero
      (TauCeti.LFunctions.differentiable_zetaEntireCompletion.restrictScalars ℝ)
      (fun s ↦ ?_) (2 : ℂ) (0 : ℂ)
    have hd : HasDerivAt TauCeti.LFunctions.zetaEntireCompletion 0 s :=
      hderiv0 s ▸ (TauCeti.LFunctions.differentiable_zetaEntireCompletion s).hasDerivAt
    rw [(hd.hasFDerivAt.restrictScalars ℝ).fderiv]
    ext
    simp
  have hξ2 : TauCeti.LFunctions.zetaEntireCompletion 2 = (Real.pi : ℂ) / 3 := by
    rw [TauCeti.LFunctions.zetaEntireCompletion_eq_mul (by norm_num) (by norm_num)]
    have hG2 : Complex.Gammaℝ 2 = (Real.pi : ℂ)⁻¹ := by
      rw [Complex.Gammaℝ_def, show -(2 : ℂ) / 2 = -1 by norm_num,
        show (2 : ℂ) / 2 = 1 by norm_num, Complex.Gamma_one, mul_one, Complex.cpow_neg_one]
    have hG2_ne : Complex.Gammaℝ 2 ≠ 0 := by
      rw [hG2]
      exact inv_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
    have hΛ2 : completedRiemannZeta 2 = riemannZeta 2 * Complex.Gammaℝ 2 := by
      rw [riemannZeta_def_of_ne_zero (by norm_num : (2 : ℂ) ≠ 0), div_mul_cancel₀ _ hG2_ne]
    have hζ2 : riemannZeta 2 = (Real.pi : ℂ) ^ 2 / 6 := by
      rw [zeta_eq_tsum_one_div_nat_cpow (by norm_num : (1 : ℝ) < (2 : ℂ).re)]
      have hs : (fun n : ℕ ↦ 1 / (n : ℂ) ^ (2 : ℂ)) =
          fun n : ℕ ↦ ((1 / (n : ℝ) ^ 2 : ℝ) : ℂ) := by
        ext n
        simp
      rw [hs, ← Complex.ofReal_tsum, HasSum.tsum_eq hasSum_zeta_two]
      push_cast
      ring
    rw [hΛ2, hG2, hζ2]
    field_simp [Complex.ofReal_ne_zero.mpr Real.pi_ne_zero]
    ring
  rw [hξ2, TauCeti.LFunctions.zetaEntireCompletion_zero] at hconst
  have hpi3 : Real.pi = 3 := by
    have hre := congrArg Complex.re hconst
    simp only [div_ofNat_re, ofReal_re, one_re] at hre
    linarith
  linarith [Real.pi_gt_three]

private lemma nonempty_zetaZeroReSet :
    {σ : ℝ | ∃ i : Complex.ZetaZeroIdx, (Complex.zetaZeroVal i).re = σ}.Nonempty := by
  obtain ⟨i₀⟩ := nonempty_zetaZeroIdx
  exact ⟨(Complex.zetaZeroVal i₀).re, i₀, rfl⟩

private lemma bddAbove_zetaZeroReSet :
    BddAbove {σ : ℝ | ∃ i : Complex.ZetaZeroIdx, (Complex.zetaZeroVal i).re = σ} := by
  refine ⟨1, ?_⟩
  rintro σ ⟨i, rfl⟩
  exact (Complex.zetaZeroVal_mem_criticalStrip i).2.1.le

/-- Unconditional upper bound `zetaZeroSup ≤ 1` on real parts of nontrivial zeros of `ζ`. -/
theorem zetaZeroSup_le_one : zetaZeroSup ≤ 1 := by
  refine csSup_le nonempty_zetaZeroReSet ?_
  rintro σ ⟨i, rfl⟩
  exact (Complex.zetaZeroVal_mem_criticalStrip i).2.1.le

/-- Unconditional lower bound `1 / 2 ≤ zetaZeroSup` from the functional equation `ρ ↦ 1 - ρ`. -/
theorem half_le_zetaZeroSup : 1 / 2 ≤ zetaZeroSup := by
  obtain ⟨i₀⟩ := nonempty_zetaZeroIdx
  rcases le_or_gt (1 / 2 : ℝ) (Complex.zetaZeroVal i₀).re with hge | hlt
  · exact hge.trans (le_csSup bddAbove_zetaZeroReSet ⟨i₀, rfl⟩)
  · have h1 : (1 / 2 : ℝ) ≤ (Complex.zetaZeroVal (Complex.zetaZeroOneSub i₀)).re := by
      rw [Complex.zetaZeroVal_zetaZeroOneSub, sub_re, one_re]
      linarith
    exact h1.trans (le_csSup bddAbove_zetaZeroReSet ⟨Complex.zetaZeroOneSub i₀, rfl⟩)

/-- Every nontrivial zero `ρ` satisfies `Re(ρ) ≤ B`. -/
theorem re_zetaZeroVal_le_zetaZeroSup (i : Complex.ZetaZeroIdx) :
    (Complex.zetaZeroVal i).re ≤ zetaZeroSup :=
  le_csSup bddAbove_zetaZeroReSet ⟨i, rfl⟩

/-- Every nontrivial zero `ρ` satisfies `1 - B ≤ Re(ρ)` (via `ρ ↦ 1 - ρ`). -/
theorem one_sub_zetaZeroSup_le_re_zetaZeroVal (i : Complex.ZetaZeroIdx) :
    1 - zetaZeroSup ≤ (Complex.zetaZeroVal i).re := by
  have h := re_zetaZeroVal_le_zetaZeroSup (Complex.zetaZeroOneSub i)
  rw [Complex.zetaZeroVal_zetaZeroOneSub, sub_re, one_re] at h
  linarith

end Papers.arxiv_2409_13368
