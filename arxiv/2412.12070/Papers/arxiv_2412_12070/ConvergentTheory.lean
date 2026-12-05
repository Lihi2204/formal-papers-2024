module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sam Chow, Han Yu, "Simultaneous and
   multiplicative Diophantine approximation on missing-digit fractals", arXiv:2412.12070,
   https://arxiv.org/abs/2412.12070. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_12070.Defs
public import Papers.arxiv_2412_12070.FourierDim
public import Papers.arxiv_2412_12070.MomentTransference
public import Papers.arxiv_2412_12070.BumpSetup
public import Papers.arxiv_2412_12070.AppendixBridge
public import Papers.arxiv_2412_12070.ExpectationTransference

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Convergent Khinchin–Gallagher Theory

This module formalizes Section 5.1 (`\label{ConvergentProofs}` — Theorem 1.12
`\label{thm: convergence}`) of Chow–Yu, *Simultaneous and multiplicative Diophantine approximation
on missing-digit fractals* (`arXiv:2412.12070`), proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):

1. **Cauchy condensation and flooring helpers**: `summable_dyadic_khinchin`,
   `summable_dyadic_gallagher`, `summable_lower_khinchin`, and `summable_lower_gallagher`.
2. **Theorem 1.12 — Part 1 (inhomogeneous convergent Khinchin)**:
   `isInhomConvergentKhinchin_of_weakAssumption`, showing that every Borel probability measure
   $\mu$ on $[0, 1]^k$ with $\dim_{\ell^1}(\mu) > k - k / (k + 1)$ is inhomogeneous convergent
   Khinchin.
3. **Theorem 1.12 — Part 2 (inhomogeneous convergent Gallagher)**:
   `isInhomConvergentGallagher_of_splitAssumption`, showing that every split Borel probability
   measure $\mu = \bigotimes_{j=1}^k \nu_j$ on $[0, 1]^k$ with
   $\dim_{\ell^1}(\nu_j) > 1 - 1 / (k + 1)$ for all $j$ is inhomogeneous convergent Gallagher.

## Main declarations

- `Papers.arxiv_2412_12070.summable_dyadic_khinchin`,
  `Papers.arxiv_2412_12070.summable_dyadic_gallagher`,
  `Papers.arxiv_2412_12070.summable_lower_khinchin`,
  `Papers.arxiv_2412_12070.summable_lower_gallagher`.
- `Papers.arxiv_2412_12070.isInhomConvergentKhinchin_of_weakAssumption`,
  `Papers.arxiv_2412_12070.isInhomConvergentGallagher_of_splitAssumption`.

## Source correspondence

Corresponds to `GallagherOnFractals.tex` (`arXiv:2412.12070`), lines 1644–1755 (§5.1
`\label{ConvergentProofs}`, Theorem 1.12 `\label{thm: convergence}`).

## Formalization Notes

None.
-/

public section

open Filter Function MeasureTheory Measure Metric Set
open scoped ENNReal NNReal Topology ContDiff

namespace Papers.arxiv_2412_12070

open DiophantineApproximation

/-! ### Elementary analytic and dyadic-block helpers -/

private lemma one_lt_log_three : (1 : ℝ) < Real.log 3 := by
  have hexp : Real.exp 1 < 3 := Real.exp_one_lt_d9.trans (by norm_num)
  calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
    _ < Real.log 3 := Real.log_lt_log (Real.exp_pos 1) hexp

private lemma log_le_rpow_div {x η : ℝ} (hx : 0 < x) (hη : 0 < η) :
    Real.log x ≤ x ^ η / η := by
  rw [le_div_iff₀ hη, mul_comm, ← Real.log_rpow hx]
  linarith [Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx η)]

private lemma rpow_neg_mul_log_rpow_le {x δ p : ℝ} (hx : 1 ≤ x) (hδ : 0 < δ) (hp : 0 < p) :
    x ^ (-δ) * Real.log x ^ p ≤ (p / δ) ^ p := by
  have hx_pos : 0 < x := zero_lt_one.trans_le hx
  have hη : 0 < δ / p := div_pos hδ hp
  have hlog_nn : 0 ≤ Real.log x := Real.log_nonneg hx
  have hlog_le : Real.log x ≤ (p / δ) * x ^ (δ / p) := by
    have h1 := log_le_rpow_div hx_pos hη
    calc Real.log x ≤ x ^ (δ / p) / (δ / p) := h1
      _ = (p / δ) * x ^ (δ / p) := by field_simp [hδ.ne', hp.ne']
  have hrpow_le : Real.log x ^ p ≤ (p / δ) ^ p * x ^ δ := by
    calc Real.log x ^ p ≤ ((p / δ) * x ^ (δ / p)) ^ p :=
          Real.rpow_le_rpow hlog_nn hlog_le hp.le
      _ = (p / δ) ^ p * (x ^ (δ / p)) ^ p :=
          Real.mul_rpow (div_pos hp hδ).le (Real.rpow_nonneg hx_pos.le _)
      _ = (p / δ) ^ p * x ^ δ := by
          rw [← Real.rpow_mul hx_pos.le, div_mul_cancel₀ δ hp.ne']
  calc x ^ (-δ) * Real.log x ^ p
      ≤ x ^ (-δ) * ((p / δ) ^ p * x ^ δ) :=
        mul_le_mul_of_nonneg_left hrpow_le (Real.rpow_nonneg hx_pos.le _)
    _ = (p / δ) ^ p * (x ^ (-δ) * x ^ δ) := by ring
    _ = (p / δ) ^ p := by rw [← Real.rpow_add hx_pos, neg_add_cancel, Real.rpow_zero, mul_one]

private lemma nat_log_two_eq_of_mem_Ico {m n : ℕ} (hn : n ∈ Finset.Ico (2 ^ m) (2 * 2 ^ m)) :
    Nat.log 2 n = m := by
  rw [Finset.mem_Ico] at hn
  have h1 : m ≤ Nat.log 2 n := Nat.le_log_of_pow_le (by omega) hn.1
  have h2 : Nat.log 2 n < m + 1 :=
    Nat.log_lt_of_lt_pow (by have := Nat.one_le_two_pow (n := m); omega)
      (by simpa [pow_succ, mul_comm] using hn.2)
  omega

private lemma pairwiseDisjoint_dyadicBlocks' :
    Set.PairwiseDisjoint (Set.univ : Set ℕ) (fun m ↦ Finset.Ico (2 ^ m) (2 * 2 ^ m)) := by
  intro m₁ _ m₂ _ hne
  rw [Function.onFun, Finset.disjoint_left]
  intro n h1 h2
  rw [Finset.mem_Ico] at h1 h2
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hpow : 2 * 2 ^ m₁ ≤ 2 ^ m₂ := by
      calc 2 * 2 ^ m₁ = 2 ^ (m₁ + 1) := by ring
        _ ≤ 2 ^ m₂ := Nat.pow_le_pow_right (by omega) hlt
    omega
  · have hpow : 2 * 2 ^ m₂ ≤ 2 ^ m₁ := by
      calc 2 * 2 ^ m₂ = 2 ^ (m₂ + 1) := by ring
        _ ≤ 2 ^ m₁ := Nat.pow_le_pow_right (by omega) hgt
    omega

private lemma Icc_one_pow_sub_one_eq_biUnion' (K : ℕ) :
    Finset.Icc 1 (2 ^ K - 1) =
      (Finset.range K).biUnion fun m ↦ Finset.Ico (2 ^ m) (2 * 2 ^ m) := by
  ext n
  simp only [Finset.mem_Icc, Finset.mem_biUnion, Finset.mem_range, Finset.mem_Ico]
  constructor
  · rintro ⟨hn1, hnK⟩
    let m := Nat.log 2 n
    have hlo : 2 ^ m ≤ n := Nat.pow_log_le_self 2 (by omega)
    have hhi : n < 2 * 2 ^ m := by
      have h := Nat.lt_pow_succ_log_self (by omega : 1 < 2) n
      simpa [m, pow_succ, mul_comm] using h
    have hmK : m < K := by
      by_contra hge
      push Not at hge
      have hpow : 2 ^ K ≤ 2 ^ m := Nat.pow_le_pow_right (by omega) hge
      omega
    exact ⟨m, hmK, hlo, hhi⟩
  · rintro ⟨m, hmK, hlo, hhi⟩
    have h1 : 1 ≤ 2 ^ m := Nat.one_le_two_pow
    have hpow : 2 * 2 ^ m ≤ 2 ^ K := by
      calc 2 * 2 ^ m = 2 ^ (m + 1) := by ring
        _ ≤ 2 ^ K := Nat.pow_le_pow_right (by omega) hmK
    omega

private lemma sum_range_shift_eq_Icc (g : ℕ → ℝ) (N : ℕ) :
    ∑ n ∈ Finset.range N, g (n + 1) = ∑ n ∈ Finset.Icc 1 N, g n := by
  induction N with
  | zero => simp
  | succ N ih =>
      have hIcc : Finset.Icc 1 (N + 1) = insert (N + 1) (Finset.Icc 1 N) := by
        ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [Finset.sum_range_succ, ih, hIcc, Finset.sum_insert (by simp), add_comm]

private lemma summable_shift_of_summable_dyadic {g : ℕ → ℝ} (hg : ∀ n, 0 ≤ g n)
    (hdyad : Summable fun m : ℕ ↦ ∑ n ∈ Finset.Ico (2 ^ m) (2 * 2 ^ m), g n) :
    Summable fun n : ℕ ↦ g (n + 1) := by
  refine summable_of_sum_range_le
    (c := ∑' m : ℕ, ∑ n ∈ Finset.Ico (2 ^ m) (2 * 2 ^ m), g n)
    (fun n ↦ hg (n + 1)) fun N ↦ ?_
  have hsub : Finset.Icc 1 N ⊆ Finset.Icc 1 (2 ^ (N + 1) - 1) := by
    refine Finset.Icc_subset_Icc_right ?_
    have hlt : N < 2 ^ (N + 1) := lt_trans (Nat.lt_succ_self N) (Nat.lt_two_pow_self (n := N + 1))
    omega
  have hdisj : Set.PairwiseDisjoint (Finset.range (N + 1) : Set ℕ)
      (fun m ↦ Finset.Ico (2 ^ m) (2 * 2 ^ m)) := fun a _ b _ hne ↦
    pairwiseDisjoint_dyadicBlocks' (Set.mem_univ a) (Set.mem_univ b) hne
  calc ∑ n ∈ Finset.range N, g (n + 1)
      = ∑ n ∈ Finset.Icc 1 N, g n := sum_range_shift_eq_Icc g N
    _ ≤ ∑ n ∈ Finset.Icc 1 (2 ^ (N + 1) - 1), g n :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ hg _
    _ = ∑ m ∈ Finset.range (N + 1), ∑ n ∈ Finset.Ico (2 ^ m) (2 * 2 ^ m), g n := by
        rw [Icc_one_pow_sub_one_eq_biUnion', Finset.sum_biUnion hdisj]
    _ ≤ ∑' m : ℕ, ∑ n ∈ Finset.Ico (2 ^ m) (2 * 2 ^ m), g n :=
        hdyad.sum_le_tsum (Finset.range (N + 1)) fun m _ ↦ Finset.sum_nonneg fun _ _ ↦ hg _

/-! ### Cauchy condensation and flooring helpers -/

/-- **Dyadic Khinchin condensation**: for $k \in \mathbb{N}$ and an admissible approximation
function $\psi$, if $\sum_{n=1}^\infty \psi(n)^k < \infty$ then
$\sum_{m=0}^\infty 2^m \psi(2^m)^k < \infty$. -/
theorem summable_dyadic_khinchin {k : ℕ} {ψ : ℕ → ℝ}
    (hψ : IsApproximationFunction ψ)
    (hsum : Summable fun n : ℕ ↦ ψ (n + 1) ^ k) :
    Summable fun m : ℕ ↦ (2 : ℝ) ^ m * ψ (2 ^ m) ^ k := by
  let g : ℕ → ℝ := fun n ↦ if n = 0 then 0 else ψ n ^ k
  have hg_nn : ∀ n, 0 ≤ g n := fun n ↦ by
    dsimp only [g]; split_ifs with hn
    · exact le_rfl
    · exact pow_nonneg (hψ.nonneg (by omega)) k
  have hg_mono : ∀ ⦃m n⦄, 0 < m → m ≤ n → g n ≤ g m := fun m n hm hmn ↦ by
    dsimp only [g]
    rw [ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega)]
    exact pow_le_pow_left₀ (hψ.nonneg (by omega))
      (hψ.antitoneOn (Set.mem_Ici.mpr (by omega)) (Set.mem_Ici.mpr (by omega)) hmn) k
  have hg_sum : Summable g := (summable_nat_add_iff 1).mp (by simpa [g] using hsum)
  have hcond := (summable_condensed_iff_of_nonneg hg_nn hg_mono).mpr hg_sum
  refine hcond.congr fun m ↦ ?_
  simp [g]

/-- **Dyadic Gallagher condensation**: for $k \ge 2$ and an admissible approximation function
$\psi$, if $\sum_{n=1}^\infty \psi(n) (\log n)^{k - 1} < \infty$ then
$\sum_{m=0}^\infty 2^m m^{k - 1} \psi(2^m) < \infty$. -/
theorem summable_dyadic_gallagher {k : ℕ} (hk : 2 ≤ k) {ψ : ℕ → ℝ}
    (hψ : IsApproximationFunction ψ)
    (hsum : Summable fun n : ℕ ↦ ψ (n + 1) * Real.log ((n + 1 : ℕ) : ℝ) ^ (k - 1)) :
    Summable fun m : ℕ ↦ (2 : ℝ) ^ m * (m : ℝ) ^ (k - 1) * ψ (2 ^ m) := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  let C : ℝ := (2 : ℝ) ^ k / Real.log 2 ^ (k - 1)
  have hC_pos : 0 < C := by positivity
  let a : ℕ → ℝ := fun n ↦ if n = 0 then 0 else ψ n * Real.log (n : ℝ) ^ (k - 1)
  have ha_nn : ∀ n, 0 ≤ a n := fun n ↦ by
    dsimp only [a]; split_ifs with hn
    · exact le_rfl
    · exact mul_nonneg (hψ.nonneg (by omega))
        (pow_nonneg (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))) _)
  have ha_sum : Summable fun n : ℕ ↦ a (n + 1) := by simpa [a] using hsum
  have hblock : ∀ j : ℕ,
      (2 : ℝ) ^ (j + 2) * ((j + 2 : ℕ) : ℝ) ^ (k - 1) * ψ (2 ^ (j + 2)) ≤
        C * ∑ n ∈ Finset.Ico (2 ^ (j + 1)) (2 * 2 ^ (j + 1)), a n := fun j ↦ by
    let m := j + 1
    have hm1 : 1 ≤ m := Nat.succ_pos j
    have hterm : ∀ n ∈ Finset.Ico (2 ^ m) (2 * 2 ^ m),
        ((m : ℝ) * Real.log 2) ^ (k - 1) * ψ (2 ^ (m + 1)) ≤ a n := fun n hn ↦ by
      rw [Finset.mem_Ico] at hn
      have hn1 : 1 ≤ n := (Nat.one_le_two_pow (n := m)).trans hn.1
      have hψ_le : ψ (2 ^ (m + 1)) ≤ ψ n :=
        hψ.antitoneOn hn1 (Nat.one_le_two_pow) (by rw [pow_succ, mul_comm]; omega)
      have hlog_le : (m : ℝ) * Real.log 2 ≤ Real.log (n : ℝ) := by
        rw [← Real.log_pow]
        refine Real.log_le_log (by positivity) ?_
        exact_mod_cast hn.1
      have ha_eq : a n = ψ n * Real.log (n : ℝ) ^ (k - 1) := by simp [a, show n ≠ 0 by omega]
      rw [ha_eq]
      have hn1_real : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
      calc ((m : ℝ) * Real.log 2) ^ (k - 1) * ψ (2 ^ (m + 1))
          = ψ (2 ^ (m + 1)) * ((m : ℝ) * Real.log 2) ^ (k - 1) := mul_comm _ _
        _ ≤ ψ n * Real.log (n : ℝ) ^ (k - 1) :=
          mul_le_mul hψ_le (pow_le_pow_left₀ (by positivity) hlog_le _)
            (by positivity) (hψ.nonneg hn1)
    have hsum_ge :
        (2 : ℝ) ^ m * ((m : ℝ) * Real.log 2) ^ (k - 1) * ψ (2 ^ (m + 1)) ≤
          ∑ n ∈ Finset.Ico (2 ^ m) (2 * 2 ^ m), a n := by
      have hcard : ((Finset.Ico (2 ^ m) (2 * 2 ^ m)).card : ℝ) = (2 : ℝ) ^ m := by
        rw [Nat.card_Ico, show 2 * 2 ^ m - 2 ^ m = 2 ^ m by omega]; norm_cast
      calc (2 : ℝ) ^ m * ((m : ℝ) * Real.log 2) ^ (k - 1) * ψ (2 ^ (m + 1))
          = ∑ _n ∈ Finset.Ico (2 ^ m) (2 * 2 ^ m),
              ((m : ℝ) * Real.log 2) ^ (k - 1) * ψ (2 ^ (m + 1)) := by
            rw [Finset.sum_const, nsmul_eq_mul, hcard, mul_assoc]
        _ ≤ ∑ n ∈ Finset.Ico (2 ^ m) (2 * 2 ^ m), a n := Finset.sum_le_sum hterm
    have hm_succ : ((m + 1 : ℕ) : ℝ) ≤ 2 * (m : ℝ) := by
      have : m + 1 ≤ 2 * m := by omega
      exact_mod_cast this
    have hpow_le : ((m + 1 : ℕ) : ℝ) ^ (k - 1) ≤ (2 : ℝ) ^ (k - 1) * (m : ℝ) ^ (k - 1) := by
      calc ((m + 1 : ℕ) : ℝ) ^ (k - 1) ≤ (2 * (m : ℝ)) ^ (k - 1) :=
            pow_le_pow_left₀ (by positivity) hm_succ _
        _ = (2 : ℝ) ^ (k - 1) * (m : ℝ) ^ (k - 1) := mul_pow _ _ _
    have h2k : (2 : ℝ) * (2 : ℝ) ^ (k - 1) = (2 : ℝ) ^ k := by
      conv_rhs => rw [show k = (k - 1) + 1 by omega, pow_succ']
    have hmul_eq :
        C * ((2 : ℝ) ^ m * ((m : ℝ) * Real.log 2) ^ (k - 1) * ψ (2 ^ (m + 1))) =
          (2 : ℝ) ^ (m + 1) * ((2 : ℝ) ^ (k - 1) * (m : ℝ) ^ (k - 1)) * ψ (2 ^ (m + 1)) := by
      dsimp only [C]
      rw [mul_pow, ← h2k, pow_succ' (2 : ℝ) m]
      field_simp [hlog2_pos.ne']
    have hle1 : (2 : ℝ) ^ (m + 1) * ((m + 1 : ℕ) : ℝ) ^ (k - 1) * ψ (2 ^ (m + 1)) ≤
        C * ((2 : ℝ) ^ m * ((m : ℝ) * Real.log 2) ^ (k - 1) * ψ (2 ^ (m + 1))) := by
      rw [hmul_eq]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hpow_le (by positivity)) (hψ.nonneg Nat.one_le_two_pow)
    exact hle1.trans (mul_le_mul_of_nonneg_left hsum_ge hC_pos.le)
  have hshift_sum : Summable fun j : ℕ ↦
      (2 : ℝ) ^ (j + 2) * ((j + 2 : ℕ) : ℝ) ^ (k - 1) * ψ (2 ^ (j + 2)) := by
    refine summable_of_sum_range_le (c := C * ∑' n : ℕ, a (n + 1))
      (fun j ↦ mul_nonneg (by positivity) (hψ.nonneg Nat.one_le_two_pow)) fun M ↦ ?_
    have hdisj : Set.PairwiseDisjoint (Finset.range M : Set ℕ)
        (fun j ↦ Finset.Ico (2 ^ (j + 1)) (2 * 2 ^ (j + 1))) := fun j₁ _ j₂ _ hne ↦
      pairwiseDisjoint_dyadicBlocks' (Set.mem_univ (j₁ + 1)) (Set.mem_univ (j₂ + 1)) (by omega)
    have hsub : ((Finset.range M).biUnion fun j ↦ Finset.Ico (2 ^ (j + 1)) (2 * 2 ^ (j + 1))) ⊆
        Finset.Icc 1 (2 ^ (M + 1)) := by
      intro n hn
      simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_Ico] at hn
      obtain ⟨j, hjM, hlo, hhi⟩ := hn
      have h1 : 1 ≤ 2 ^ (j + 1) := Nat.one_le_two_pow
      have h2 : 2 * 2 ^ (j + 1) ≤ 2 ^ (M + 1) := by
        calc 2 * 2 ^ (j + 1) = 2 ^ (j + 2) := by ring
          _ ≤ 2 ^ (M + 1) := Nat.pow_le_pow_right (by omega) (by omega)
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    calc ∑ j ∈ Finset.range M,
            (2 : ℝ) ^ (j + 2) * ((j + 2 : ℕ) : ℝ) ^ (k - 1) * ψ (2 ^ (j + 2))
        ≤ ∑ j ∈ Finset.range M,
            C * ∑ n ∈ Finset.Ico (2 ^ (j + 1)) (2 * 2 ^ (j + 1)), a n :=
          Finset.sum_le_sum fun j _ ↦ hblock j
      _ = C * ∑ n ∈ (Finset.range M).biUnion
            (fun j ↦ Finset.Ico (2 ^ (j + 1)) (2 * 2 ^ (j + 1))), a n := by
          rw [← Finset.mul_sum, Finset.sum_biUnion hdisj]
      _ ≤ C * ∑ n ∈ Finset.Icc 1 (2 ^ (M + 1)), a n :=
          mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ ha_nn _) hC_pos.le
      _ = C * ∑ n ∈ Finset.range (2 ^ (M + 1)), a (n + 1) := by
          rw [sum_range_shift_eq_Icc]
      _ ≤ C * ∑' n : ℕ, a (n + 1) :=
          mul_le_mul_of_nonneg_left
            (ha_sum.sum_le_tsum (Finset.range (2 ^ (M + 1))) fun n _ ↦ ha_nn (n + 1)) hC_pos.le
  exact (summable_nat_add_iff 2).mp hshift_sum

private lemma summable_inv_mul_log_sq :
    Summable fun n : ℕ ↦ (((max 3 n : ℕ) : ℝ) * Real.log ((max 3 n : ℕ) : ℝ) ^ 2)⁻¹ := by
  let f : ℕ → ℝ := fun n ↦ (((max 3 n : ℕ) : ℝ) * Real.log ((max 3 n : ℕ) : ℝ) ^ 2)⁻¹
  have hlog3 : (1 : ℝ) < Real.log 3 := one_lt_log_three
  have hlog_ge1 : ∀ n : ℕ, 1 < Real.log ((max 3 n : ℕ) : ℝ) := fun n ↦
    hlog3.trans_le (Real.log_le_log (by norm_num) (by exact_mod_cast le_max_left 3 n))
  have hf_nn : ∀ n, 0 ≤ f n := fun n ↦ by
    dsimp only [f]
    have h1 := hlog_ge1 n
    have h2 : (3 : ℝ) ≤ ((max 3 n : ℕ) : ℝ) := by exact_mod_cast le_max_left 3 n
    positivity
  have hf_mono : ∀ ⦃m n⦄, 0 < m → m ≤ n → f n ≤ f m := fun m n _ hmn ↦ by
    dsimp only [f]
    have hm3 : (3 : ℝ) ≤ ((max 3 m : ℕ) : ℝ) := by exact_mod_cast le_max_left 3 m
    have hle : ((max 3 m : ℕ) : ℝ) ≤ ((max 3 n : ℕ) : ℝ) := by exact_mod_cast max_le_max_left 3 hmn
    have hlogm : 0 < Real.log ((max 3 m : ℕ) : ℝ) := zero_lt_one.trans (hlog_ge1 m)
    have hlog_le : Real.log ((max 3 m : ℕ) : ℝ) ≤ Real.log ((max 3 n : ℕ) : ℝ) :=
      Real.log_le_log (by positivity) hle
    exact inv_anti₀ (mul_pos (by positivity) (pow_pos hlogm 2))
      (mul_le_mul hle (pow_le_pow_left₀ hlogm.le hlog_le 2) (by positivity) (by positivity))
  refine (summable_condensed_iff_of_nonneg hf_nn hf_mono).mp ?_
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hshift : Summable fun m : ℕ ↦ (2 : ℝ) ^ (m + 2) * f (2 ^ (m + 2)) := by
    have hp : Summable fun m : ℕ ↦ (Real.log 2 ^ 2)⁻¹ * (((m + 2 : ℕ) : ℝ) ^ 2)⁻¹ :=
      ((summable_nat_add_iff 2).mpr (Real.summable_nat_pow_inv.mpr one_lt_two)).mul_left _
    refine hp.congr fun m ↦ ?_
    have hmax : max 3 (2 ^ (m + 2)) = 2 ^ (m + 2) := by
      have : 4 ≤ 2 ^ (m + 2) := by
        calc 4 = 2 ^ 2 := by norm_num
          _ ≤ 2 ^ (m + 2) := Nat.pow_le_pow_right (by omega) (by omega)
      omega
    dsimp only [f]
    rw [hmax, Nat.cast_pow, Nat.cast_ofNat, Real.log_pow, mul_pow]
    have h2 : (2 : ℝ) ^ (m + 2) ≠ 0 := by positivity
    field_simp [h2, hlog2_pos.ne']
  exact (summable_nat_add_iff 2).mp hshift

/-- **Khinchin lower-floor summability**: for $k \ge 1$, the lower-floor sequence
$n \mapsto (\max(3, n + 1) \log^2 \max(3, n + 1))^{-1/k}$ has summable $k$-th powers. -/
theorem summable_lower_khinchin {k : ℕ} (hk : 1 ≤ k) :
    Summable fun n : ℕ ↦
      ((((max 3 (n + 1) : ℕ) : ℝ) *
        Real.log ((max 3 (n + 1) : ℕ) : ℝ) ^ 2) ^ (-(1 : ℝ) / (k : ℝ))) ^ k := by
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  refine ((summable_nat_add_iff 1).mpr summable_inv_mul_log_sq).congr fun n ↦ ?_
  have hlog : (1 : ℝ) < Real.log ((max 3 (n + 1) : ℕ) : ℝ) :=
    one_lt_log_three.trans_le (Real.log_le_log (by norm_num) (by exact_mod_cast le_max_left 3 _))
  have hpos : 0 < ((max 3 (n + 1) : ℕ) : ℝ) * Real.log ((max 3 (n + 1) : ℕ) : ℝ) ^ 2 := by
    have : (3 : ℝ) ≤ ((max 3 (n + 1) : ℕ) : ℝ) := by exact_mod_cast le_max_left 3 _
    positivity
  let x : ℝ := ((max 3 (n + 1) : ℕ) : ℝ) * Real.log ((max 3 (n + 1) : ℕ) : ℝ) ^ 2
  change x⁻¹ = (x ^ (-(1 : ℝ) / (k : ℝ))) ^ k
  rw [← Real.rpow_natCast (x ^ (-(1 : ℝ) / (k : ℝ))) k, ← Real.rpow_mul hpos.le, neg_div,
    neg_mul, one_div_mul_cancel hk_ne, Real.rpow_neg_one]

/-- **Gallagher lower-floor summability**: for $k \ge 2$, the lower-floor sequence
$n \mapsto (\max(3, n + 1) (\log \max(3, n + 1))^{k + 1})^{-1}$ satisfies the convergent Gallagher
summability condition $\sum_n \varphi(n) (\log n)^{k - 1} < \infty$. -/
theorem summable_lower_gallagher {k : ℕ} (hk : 2 ≤ k) :
    Summable fun n : ℕ ↦
      (((max 3 (n + 1) : ℕ) : ℝ) * Real.log ((max 3 (n + 1) : ℕ) : ℝ) ^ (k + 1))⁻¹ *
        Real.log ((n + 1 : ℕ) : ℝ) ^ (k - 1) := by
  refine Summable.of_nonneg_of_le (fun n ↦ ?_) (fun n ↦ ?_)
    ((summable_nat_add_iff 1).mpr summable_inv_mul_log_sq)
  · have hlog1 : 0 ≤ Real.log ((n + 1 : ℕ) : ℝ) :=
      Real.log_nonneg (by exact_mod_cast Nat.succ_pos n)
    have hlog2 : (1 : ℝ) < Real.log ((max 3 (n + 1) : ℕ) : ℝ) :=
      one_lt_log_three.trans_le (Real.log_le_log (by norm_num) (by exact_mod_cast le_max_left 3 _))
    have h3 : (3 : ℝ) ≤ ((max 3 (n + 1) : ℕ) : ℝ) := by exact_mod_cast le_max_left 3 _
    positivity
  · have hlog_le : Real.log ((n + 1 : ℕ) : ℝ) ≤ Real.log ((max 3 (n + 1) : ℕ) : ℝ) :=
      Real.log_le_log (by exact_mod_cast Nat.succ_pos n) (by exact_mod_cast le_max_right 3 _)
    have hlog1 : 0 ≤ Real.log ((n + 1 : ℕ) : ℝ) :=
      Real.log_nonneg (by exact_mod_cast Nat.succ_pos n)
    have hlogM : (1 : ℝ) < Real.log ((max 3 (n + 1) : ℕ) : ℝ) :=
      one_lt_log_three.trans_le (Real.log_le_log (by norm_num) (by exact_mod_cast le_max_left 3 _))
    have h3 : (3 : ℝ) ≤ ((max 3 (n + 1) : ℕ) : ℝ) := by exact_mod_cast le_max_left 3 _
    have hpow : Real.log ((max 3 (n + 1) : ℕ) : ℝ) ^ (k + 1) =
        Real.log ((max 3 (n + 1) : ℕ) : ℝ) ^ 2 * Real.log ((max 3 (n + 1) : ℕ) : ℝ) ^ (k - 1) := by
      rw [← pow_add]; congr 1; omega
    calc (((max 3 (n + 1) : ℕ) : ℝ) * Real.log ((max 3 (n + 1) : ℕ) : ℝ) ^ (k + 1))⁻¹ *
            Real.log ((n + 1 : ℕ) : ℝ) ^ (k - 1)
        ≤ (((max 3 (n + 1) : ℕ) : ℝ) * Real.log ((max 3 (n + 1) : ℕ) : ℝ) ^ (k + 1))⁻¹ *
            Real.log ((max 3 (n + 1) : ℕ) : ℝ) ^ (k - 1) := by
          gcongr
      _ = (((max 3 (n + 1) : ℕ) : ℝ) * Real.log ((max 3 (n + 1) : ℕ) : ℝ) ^ 2)⁻¹ := by
          rw [hpow]
          have hM0 : ((max 3 (n + 1) : ℕ) : ℝ) ≠ 0 := by positivity
          have hL0 : Real.log ((max 3 (n + 1) : ℕ) : ℝ) ≠ 0 := by positivity
          field_simp [hM0, hL0]

/-! ### Theorem 1.12: Part 1 — Inhomogeneous convergent Khinchin -/

/-- **Theorem 1.12 (`\label{thm: convergence}`, Khinchin part)**: every Borel probability measure
$\mu$ supported on $[0, 1]^k$ ($k \ge 1$) with $\dim_{\ell^1}(\mu) > k - \frac{k}{k + 1}$ is
inhomogeneous convergent Khinchin. -/
theorem isInhomConvergentKhinchin_of_weakAssumption {k : ℕ} (hk : 1 ≤ k)
    (μ : Measure (Fin k → ℝ)) [IsProbabilityMeasure μ]
    (hμ_supp : μ (Set.Icc (0 : Fin k → ℝ) 1)ᶜ = 0)
    (hweak : (k : ℝ) - (k : ℝ) / ((k : ℝ) + 1) < fourierL1Dim μ) :
    IsInhomConvergentKhinchin μ := by
  rw [isInhomConvergentKhinchin_def]
  intro ψ hψ hsum y
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  let φ : ℕ → ℝ := fun n ↦
    (((max 3 n : ℕ) : ℝ) * Real.log ((max 3 n : ℕ) : ℝ) ^ 2) ^ (-(1 : ℝ) / (k : ℝ))
  let ψ' : ℕ → ℝ := fun n ↦ max (ψ n) (φ n)
  have hbase_gt1 : ∀ n : ℕ, (1 : ℝ) < ((max 3 n : ℕ) : ℝ) * Real.log ((max 3 n : ℕ) : ℝ) ^ 2 := by
    intro n
    have h3 : (3 : ℝ) ≤ ((max 3 n : ℕ) : ℝ) := by exact_mod_cast le_max_left 3 n
    have hl : (1 : ℝ) < Real.log ((max 3 n : ℕ) : ℝ) :=
      one_lt_log_three.trans_le (Real.log_le_log (by norm_num) h3)
    have hl2 : (1 : ℝ) < Real.log ((max 3 n : ℕ) : ℝ) ^ 2 := by nlinarith
    nlinarith
  have hφ_pos : ∀ n : ℕ, 0 < φ n := fun n ↦
    Real.rpow_pos_of_pos (zero_lt_one.trans (hbase_gt1 n)) _
  have hφ_lt1 : ∀ n : ℕ, φ n < 1 := fun n ↦
    Real.rpow_lt_one_of_one_lt_of_neg (hbase_gt1 n)
      (by rw [neg_div]; exact neg_neg_of_pos (by positivity))
  have hφ_anti : Antitone φ := fun m n hmn ↦ by
    dsimp only [φ]
    have h3m : (3 : ℝ) ≤ ((max 3 m : ℕ) : ℝ) := by exact_mod_cast le_max_left 3 m
    have hle : ((max 3 m : ℕ) : ℝ) ≤ ((max 3 n : ℕ) : ℝ) := by exact_mod_cast max_le_max_left 3 hmn
    have hlogm : 0 < Real.log ((max 3 m : ℕ) : ℝ) :=
      zero_lt_one.trans (one_lt_log_three.trans_le (Real.log_le_log (by norm_num) h3m))
    have hprod_le : ((max 3 m : ℕ) : ℝ) * Real.log ((max 3 m : ℕ) : ℝ) ^ 2 ≤
        ((max 3 n : ℕ) : ℝ) * Real.log ((max 3 n : ℕ) : ℝ) ^ 2 :=
      mul_le_mul hle (pow_le_pow_left₀ hlogm.le (Real.log_le_log (by positivity) hle) 2)
        (by positivity) (by positivity)
    exact Real.rpow_le_rpow_of_nonpos (zero_lt_one.trans (hbase_gt1 m)) hprod_le
      (by rw [neg_div]; exact neg_nonpos.mpr (by positivity))
  have hψ' : IsApproximationFunction ψ' := by
    rw [isApproximationFunction_def]
    refine ⟨fun n hn ↦ ⟨le_trans (hφ_pos n).le (le_max_right _ _),
        max_lt (hψ.lt_one hn) (hφ_lt1 n)⟩,
      fun m hm n hn hmn ↦ max_le_max (hψ.antitoneOn hm hn hmn) (hφ_anti hmn)⟩
  have hψ'_pos : ∀ n : ℕ, 0 < ψ' n := fun n ↦ (hφ_pos n).trans_le (le_max_right _ _)
  have hsum' : Summable fun n : ℕ ↦ ψ' (n + 1) ^ k := by
    refine Summable.of_nonneg_of_le (fun n ↦ pow_nonneg (hψ'_pos (n + 1)).le k) (fun n ↦ ?_)
      (hsum.add (summable_lower_khinchin hk))
    dsimp only [ψ']
    rcases le_total (ψ (n + 1)) (φ (n + 1)) with hle | hle
    · rw [max_eq_right hle]
      linarith [pow_nonneg (hψ.nonneg (Nat.succ_pos n)) k]
    · rw [max_eq_left hle]
      linarith [pow_nonneg (hφ_pos (n + 1)).le k]
  have hdyad_sum : Summable fun m : ℕ ↦ (2 : ℝ) ^ m * ψ' (2 ^ m) ^ k :=
    summable_dyadic_khinchin hψ' hsum'
  refine measure_mono_null
    (inhomSimulApproxSet_mono (ψ₂ := ψ') (fun n _ ↦ le_max_left (ψ n) (φ n)) y) ?_
  let d : ℕ → ℝ := fun m ↦ ψ' (2 ^ m) / (2 : ℝ) ^ m
  have hd_pos : ∀ m : ℕ, 0 < d m := fun m ↦ div_pos (hψ'_pos (2 ^ m)) (by positivity)
  let f : ℕ → (Fin k → ℝ) → ℝ := fun n ↦
    if n = 0 then 0 else periodizedRectBump ballBump y n (fun _ ↦ d (Nat.log 2 n))
  let A : ℕ → Set (Fin k → ℝ) := fun n ↦
    {x ∈ unitHalfOpenCube k | ∀ j : Fin k, Real.distInt ((n : ℝ) * x j - y j) < ψ' n}
  have hf_nn : ∀ n x, 0 ≤ f n x := fun n x ↦ by
    dsimp only [f]; split_ifs
    · exact le_rfl
    · exact periodizedRectBump_ballBump_nonneg y n _ x
  have hf_int : ∀ n, Integrable (f n) μ := fun n ↦ by
    dsimp only [f]; split_ifs with hn
    · exact integrable_zero _ _ _
    · exact (memLp_periodizedRectBump continuous_ballBump hasCompactSupport_ballBump
        (by omega) (fun _ ↦ hd_pos _) y μ).integrable one_le_two
  have hf_lower : ∀ n ≥ 1, ∀ x ∈ A n ∩ Set.Icc (0 : Fin k → ℝ) 1, (1 : ℝ) ≤ f n x := by
    intro n hn x ⟨hxA, _⟩
    dsimp only [f]; rw [ite_eq_right_iff.mpr (by omega)]
    refine one_le_periodizedRectBump_ballBump y hn (fun _ ↦ hd_pos _) fun j ↦ ?_
    let m := Nat.log 2 n
    have h2m_le : 2 ^ m ≤ n := Nat.pow_log_le_self 2 (by omega)
    have hψ_le : ψ' n ≤ ψ' (2 ^ m) := hψ'.antitoneOn Nat.one_le_two_pow hn h2m_le
    have hnd : ψ' (2 ^ m) ≤ (n : ℝ) * d m := by
      dsimp only [d]
      rw [mul_div_assoc', le_div_iff₀ (by positivity), mul_comm]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast h2m_le) (hψ'_pos _).le
    exact (hxA.2 j).le.trans (hψ_le.trans hnd)
  have hleb : Summable fun n : ℕ ↦ lebesgueCubeIntegral (f (n + 1)) := by
    have hlam_nn : ∀ n, 0 ≤ lebesgueCubeIntegral (f n) := fun n ↦ by
      rw [lebesgueCubeIntegral_def]
      exact setIntegral_nonneg isClosed_Icc.measurableSet fun x _ ↦ hf_nn n x
    refine summable_shift_of_summable_dyadic hlam_nn ?_
    refine Summable.of_nonneg_of_le (fun m ↦ Finset.sum_nonneg fun n _ ↦ hlam_nn n) (fun m ↦ ?_)
      (hdyad_sum.mul_left ((2 * ∫ t : ℝ, ballBump t) ^ k))
    have hterm : ∀ n ∈ Finset.Ico (2 ^ m) (2 * 2 ^ m),
        lebesgueCubeIntegral (f n) ≤ (2 * ∫ t : ℝ, ballBump t) ^ k * ψ' (2 ^ m) ^ k := fun n hn ↦ by
      have hn1 : 1 ≤ n := (Nat.one_le_two_pow (n := m)).trans (Finset.mem_Ico.mp hn).1
      have hlog : Nat.log 2 n = m := nat_log_two_eq_of_mem_Ico hn
      have hn_le : (n : ℝ) ≤ 2 * (2 : ℝ) ^ m := by
        exact_mod_cast (Finset.mem_Ico.mp hn).2.le
      have hf_eq : f n = periodizedRectBump ballBump y n (fun _ ↦ d m) := by
        simp [f, show n ≠ 0 by omega, hlog]
      rw [hf_eq, lebesgueCubeIntegral_def,
        lebesgueCubeIntegral_periodizedRectBump continuous_ballBump hasCompactSupport_ballBump
          hn1 (fun _ ↦ hd_pos m) y]
      simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      have hI_pos : 0 < ∫ t : ℝ, ballBump t := integral_ballBump_pos
      calc (n : ℝ) ^ k * d m ^ k * (∫ t : ℝ, ballBump t) ^ k
          ≤ (2 * (2 : ℝ) ^ m) ^ k * d m ^ k * (∫ t : ℝ, ballBump t) ^ k := by gcongr
        _ = (2 * ∫ t : ℝ, ballBump t) ^ k * ψ' (2 ^ m) ^ k := by
            dsimp only [d]; rw [mul_pow, div_pow, mul_pow]
            have h2m : ((2 : ℝ) ^ m) ^ k ≠ 0 := by positivity
            field_simp [h2m]
    have hcard : ((Finset.Ico (2 ^ m) (2 * 2 ^ m)).card : ℝ) = (2 : ℝ) ^ m := by
      rw [Nat.card_Ico, show 2 * 2 ^ m - 2 ^ m = 2 ^ m by omega]; norm_cast
    calc ∑ n ∈ Finset.Ico (2 ^ m) (2 * 2 ^ m), lebesgueCubeIntegral (f n)
        ≤ ∑ _n ∈ Finset.Ico (2 ^ m) (2 * 2 ^ m),
            (2 * ∫ t : ℝ, ballBump t) ^ k * ψ' (2 ^ m) ^ k := Finset.sum_le_sum hterm
      _ = (2 * ∫ t : ℝ, ballBump t) ^ k * ((2 : ℝ) ^ m * ψ' (2 ^ m) ^ k) := by
          rw [Finset.sum_const, nsmul_eq_mul, hcard]; ring
  have hetp : SatisfiesETP μ f := by
    let κ : ℝ := fourierL1Dim μ
    have hμ_Icc : 0 < μ (Set.Icc (0 : Fin k → ℝ) 1) := by
      rw [(prob_compl_eq_zero_iff isClosed_Icc.measurableSet).mp hμ_supp]; exact zero_lt_one
    have hκ_le : κ ≤ (k : ℝ) := by
      dsimp only [κ]; rw [fourierL1Dim_def]; exact fourierLtDim_le_dim zero_le_one μ hμ_Icc
    have hΔ : 0 < κ * ((k : ℝ) + 1) / (k : ℝ) - (k : ℝ) := by
      have h1 : (k : ℝ) ^ 2 < κ * ((k : ℝ) + 1) := by
        have h2 : (k : ℝ) - (k : ℝ) / ((k : ℝ) + 1) < κ := hweak
        have h3 : ((k : ℝ) - (k : ℝ) / ((k : ℝ) + 1)) * ((k : ℝ) + 1) = (k : ℝ) ^ 2 := by
          field_simp; ring
        nlinarith [mul_lt_mul_of_pos_right h2 (by positivity : (0 : ℝ) < (k : ℝ) + 1)]
      rw [sub_pos, lt_div_iff₀ hk_pos]
      nlinarith
    let Δ : ℝ := κ * ((k : ℝ) + 1) / (k : ℝ) - (k : ℝ)
    let ε : ℝ := Δ / (2 * (2 + 1 / (k : ℝ)))
    have hε_pos : 0 < ε := by positivity
    let δ : ℝ := Δ - (2 + 1 / (k : ℝ)) * ε
    have hδ_pos : 0 < δ := by
      dsimp only [δ, ε]
      have hden : (2 + 1 / (k : ℝ)) ≠ 0 := by positivity
      have hhalf : (2 + 1 / (k : ℝ)) * (Δ / (2 * (2 + 1 / (k : ℝ)))) = Δ / 2 := by
        field_simp [hden]
      linarith
    let p : ℝ := (k : ℝ) - κ + ε
    have hp_pos : 0 < p := by dsimp only [p]; linarith
    obtain ⟨Cetp, hCetp, hETP_bound⟩ :=
      dyadic_general_ETP_cube_subset contDiff_ballBump hasCompactSupport_ballBump μ hμ_supp hε_pos
    let C₁ : ℝ := ((2 * p / (k : ℝ)) / δ) ^ (2 * p / (k : ℝ))
    have hC₁_nn : 0 ≤ C₁ := by positivity
    refine satisfiesETP_of_summable_dyadic_error
      (a := fun m ↦ (Cetp * C₁) * ((2 : ℝ) ^ m * ψ' (2 ^ m) ^ k))
      (fun m ↦ mul_nonneg (by positivity)
        (mul_nonneg (by positivity) (pow_nonneg (hψ'_pos _).le k)))
      (hdyad_sum.mul_left (Cetp * C₁)) (m₀ := 2) fun m hm S hS ↦ ?_
    have hdm_half : d m ≤ 1 / 2 := by
      dsimp only [d]
      have h2m : (2 : ℝ) ≤ (2 : ℝ) ^ m := by
        calc (2 : ℝ) = (2 : ℝ) ^ 1 := by ring
          _ ≤ (2 : ℝ) ^ m := pow_le_pow_right₀ one_le_two (by omega)
      have hlt : ψ' (2 ^ m) < 1 := hψ'.lt_one Nat.one_le_two_pow
      rw [div_le_iff₀ (by positivity)]
      linarith
    have herr_eq :
        (∑ n ∈ S, (cubeIntegral μ (f n) - lebesgueCubeIntegral (f n))) =
          dyadicETPErrorSubset μ ballBump y (fun _ ↦ d m) S := by
      rw [dyadicETPErrorSubset_def]
      refine Finset.sum_congr rfl fun n hn ↦ ?_
      have hnI := hS hn
      have hn1 : 1 ≤ n := (Nat.one_le_two_pow (n := m)).trans (Finset.mem_Ico.mp hnI).1
      have hlog : Nat.log 2 n = m := nat_log_two_eq_of_mem_Ico hnI
      simp [f, show n ≠ 0 by omega, hlog]
    rw [herr_eq]
    have hN1 : (1 : ℝ) ≤ (2 : ℝ) ^ m := one_le_pow₀ one_le_two
    have hN_pos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
    have hmax3 : max 3 (2 ^ m) = 2 ^ m := by
      have : 4 ≤ 2 ^ m := by
        calc 4 = 2 ^ 2 := by norm_num
          _ ≤ 2 ^ m := Nat.pow_le_pow_right (by omega) hm
      omega
    have hψ_ge : (((2 : ℝ) ^ m) * Real.log ((2 : ℝ) ^ m) ^ 2) ^ (-(1 : ℝ) / (k : ℝ)) ≤
        ψ' (2 ^ m) := by
      have h1 : φ (2 ^ m) ≤ ψ' (2 ^ m) := le_max_right _ _
      have hφ_eq : φ (2 ^ m) =
          (((2 : ℝ) ^ m) * Real.log ((2 : ℝ) ^ m) ^ 2) ^ (-(1 : ℝ) / (k : ℝ)) := by
        dsimp only [φ]; rw [hmax3, Nat.cast_pow, Nat.cast_ofNat]
      exact hφ_eq ▸ h1
    have hlogN_pos : 0 < Real.log ((2 : ℝ) ^ m) := by
      rw [Real.log_pow]
      exact mul_pos (by exact_mod_cast (by omega : 0 < m)) (Real.log_pos one_lt_two)
    have hψ_negp : ψ' (2 ^ m) ^ (-p) ≤
        ((2 : ℝ) ^ m) ^ (p / (k : ℝ)) * Real.log ((2 : ℝ) ^ m) ^ (2 * p / (k : ℝ)) := by
      calc ψ' (2 ^ m) ^ (-p)
          ≤ ((((2 : ℝ) ^ m) * Real.log ((2 : ℝ) ^ m) ^ 2) ^ (-(1 : ℝ) / (k : ℝ))) ^ (-p) :=
            Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos (by positivity) _) hψ_ge (by linarith)
        _ = (((2 : ℝ) ^ m) * Real.log ((2 : ℝ) ^ m) ^ 2) ^ (p / (k : ℝ)) := by
            rw [← Real.rpow_mul (by positivity)]; congr 1; ring
        _ = ((2 : ℝ) ^ m) ^ (p / (k : ℝ)) * (Real.log ((2 : ℝ) ^ m) ^ 2) ^ (p / (k : ℝ)) :=
            Real.mul_rpow hN_pos.le (by positivity)
        _ = ((2 : ℝ) ^ m) ^ (p / (k : ℝ)) * Real.log ((2 : ℝ) ^ m) ^ (2 * p / (k : ℝ)) := by
            rw [← Real.rpow_natCast (Real.log _), ← Real.rpow_mul hlogN_pos.le]; congr 2; ring
    have hN_exp : ((k : ℝ) - 1 - κ + 2 * ε) + p / (k : ℝ) = -δ := by
      dsimp only [δ, Δ, p]
      field_simp [hk_pos.ne']
      ring
    have hbound1 := hETP_bound (2 ^ m) Nat.one_le_two_pow S hS y (d m) (hd_pos m) hdm_half
    have hcastN : ((2 ^ m : ℕ) : ℝ) = (2 : ℝ) ^ m := by norm_cast
    rw [hcastN] at hbound1
    have hrewrite :
        ((2 : ℝ) ^ m) ^ ((k : ℝ) + ε) * (d m) ^ (κ - ε) =
          ((2 : ℝ) ^ m * ψ' (2 ^ m) ^ k) *
            (((2 : ℝ) ^ m) ^ ((k : ℝ) - 1 - κ + 2 * ε) * ψ' (2 ^ m) ^ (-p)) := by
      dsimp only [d]
      rw [div_eq_mul_inv, Real.mul_rpow (hψ'_pos _).le (inv_nonneg.mpr hN_pos.le),
        Real.inv_rpow hN_pos.le, ← Real.rpow_neg hN_pos.le]
      have hN_id : ((2 : ℝ) ^ m) ^ ((k : ℝ) + ε) * ((2 : ℝ) ^ m) ^ (-(κ - ε)) =
          (2 : ℝ) ^ m * ((2 : ℝ) ^ m) ^ ((k : ℝ) - 1 - κ + 2 * ε) := by
        calc ((2 : ℝ) ^ m) ^ ((k : ℝ) + ε) * ((2 : ℝ) ^ m) ^ (-(κ - ε))
            = ((2 : ℝ) ^ m) ^ (((k : ℝ) + ε) + -(κ - ε)) := (Real.rpow_add hN_pos _ _).symm
          _ = ((2 : ℝ) ^ m) ^ (1 + ((k : ℝ) - 1 - κ + 2 * ε)) := by congr 1; ring
          _ = ((2 : ℝ) ^ m) ^ (1 : ℝ) * ((2 : ℝ) ^ m) ^ ((k : ℝ) - 1 - κ + 2 * ε) :=
              Real.rpow_add hN_pos _ _
          _ = (2 : ℝ) ^ m * ((2 : ℝ) ^ m) ^ ((k : ℝ) - 1 - κ + 2 * ε) := by rw [Real.rpow_one]
      have hψ_id : ψ' (2 ^ m) ^ (κ - ε) = ψ' (2 ^ m) ^ k * ψ' (2 ^ m) ^ (-p) := by
        rw [← Real.rpow_natCast (ψ' (2 ^ m)) k, ← Real.rpow_add (hψ'_pos _)]
        congr 1; dsimp only [p]; ring
      calc ((2 : ℝ) ^ m) ^ ((k : ℝ) + ε) * (ψ' (2 ^ m) ^ (κ - ε) * ((2 : ℝ) ^ m) ^ (-(κ - ε)))
          = (((2 : ℝ) ^ m) ^ ((k : ℝ) + ε) * ((2 : ℝ) ^ m) ^ (-(κ - ε))) *
              ψ' (2 ^ m) ^ (κ - ε) := by ring
        _ = ((2 : ℝ) ^ m * ((2 : ℝ) ^ m) ^ ((k : ℝ) - 1 - κ + 2 * ε)) *
              (ψ' (2 ^ m) ^ k * ψ' (2 ^ m) ^ (-p)) := by rw [hN_id, hψ_id]
        _ = ((2 : ℝ) ^ m * ψ' (2 ^ m) ^ k) *
              (((2 : ℝ) ^ m) ^ ((k : ℝ) - 1 - κ + 2 * ε) * ψ' (2 ^ m) ^ (-p)) := by ring
    have hfactor_le :
        ((2 : ℝ) ^ m) ^ ((k : ℝ) - 1 - κ + 2 * ε) * ψ' (2 ^ m) ^ (-p) ≤ C₁ := by
      calc ((2 : ℝ) ^ m) ^ ((k : ℝ) - 1 - κ + 2 * ε) * ψ' (2 ^ m) ^ (-p)
          ≤ ((2 : ℝ) ^ m) ^ ((k : ℝ) - 1 - κ + 2 * ε) *
              (((2 : ℝ) ^ m) ^ (p / (k : ℝ)) * Real.log ((2 : ℝ) ^ m) ^ (2 * p / (k : ℝ))) :=
            mul_le_mul_of_nonneg_left hψ_negp (Real.rpow_nonneg hN_pos.le _)
        _ = ((2 : ℝ) ^ m) ^ (-δ) * Real.log ((2 : ℝ) ^ m) ^ (2 * p / (k : ℝ)) := by
            rw [← mul_assoc, ← Real.rpow_add hN_pos, hN_exp]
        _ ≤ C₁ := rpow_neg_mul_log_rpow_le hN1 hδ_pos (by positivity)
    calc |dyadicETPErrorSubset μ ballBump y (fun _ ↦ d m) S|
        ≤ Cetp * ((2 : ℝ) ^ m) ^ ((k : ℝ) + ε) * (d m) ^ (κ - ε) := hbound1
      _ = Cetp * (((2 : ℝ) ^ m) ^ ((k : ℝ) + ε) * (d m) ^ (κ - ε)) := by ring
      _ = Cetp * (((2 : ℝ) ^ m * ψ' (2 ^ m) ^ k) *
            (((2 : ℝ) ^ m) ^ ((k : ℝ) - 1 - κ + 2 * ε) * ψ' (2 ^ m) ^ (-p))) := by rw [hrewrite]
      _ ≤ Cetp * (((2 : ℝ) ^ m * ψ' (2 ^ m) ^ k) * C₁) := by
          gcongr
      _ = Cetp * C₁ * ((2 : ℝ) ^ m * ψ' (2 ^ m) ^ k) := by ring
  have hzero := measure_limsup_eq_zero_of_ETP μ hμ_supp A f hf_nn hf_int zero_lt_one hf_lower
    hleb hetp
  refine measure_mono_null (fun x hx ↦ ?_) hzero
  rw [Filter.mem_limsup_iff_frequently_mem, Filter.frequently_atTop]
  rw [mem_inhomSimulApproxSet_iff_frequently, Filter.frequently_atTop] at hx
  intro N
  obtain ⟨n, hnN, hn1, hj⟩ := hx.2 (N + 1)
  refine ⟨n - 1, by omega, ?_⟩
  rw [show n - 1 + 1 = n by omega]
  exact ⟨hx.1, hj⟩

/-! ### Theorem 1.12: Part 2 — Inhomogeneous convergent Gallagher -/

private lemma exists_le_sum_eq {n : ℕ} (r : Fin n → ℕ) {L : ℕ} (hL : L ≤ ∑ i : Fin n, r i) :
    ∃ r' : Fin n → ℕ, (∀ i, r' i ≤ r i) ∧ ∑ i : Fin n, r' i = L := by
  induction n generalizing L with
  | zero =>
      simp only [Finset.univ_eq_empty, Finset.sum_empty] at hL
      exact ⟨Fin.elim0, fun i ↦ i.elim0, by simp; omega⟩
  | succ n ih =>
      rw [Fin.sum_univ_succ] at hL
      let a := min L (r 0)
      have ha_le : a ≤ r 0 := min_le_right _ _
      have hrem : L - a ≤ ∑ i : Fin n, r i.succ := by omega
      obtain ⟨r₁, hr₁_le, hr₁_sum⟩ := ih (fun i ↦ r i.succ) hrem
      refine ⟨Fin.cons a r₁, fun i ↦ Fin.cases ha_le hr₁_le i, ?_⟩
      rw [Fin.sum_univ_succ, Fin.cons_zero]
      simp only [Fin.cons_succ]
      omega

private lemma exists_dyadic_bucket {u : ℝ} {L : ℕ} (hlo : ((2 : ℝ) ^ L)⁻¹ ≤ u) (hhi : u < 1) :
    ∃ q < L, ((2 : ℝ) ^ (q + 1))⁻¹ ≤ u ∧ u < ((2 : ℝ) ^ q)⁻¹ := by
  induction L with
  | zero => simp at hlo; linarith
  | succ L ih =>
      by_cases hmid : ((2 : ℝ) ^ L)⁻¹ ≤ u
      · obtain ⟨q, hqL, hq1, hq2⟩ := ih hmid
        exact ⟨q, Nat.lt_succ_of_lt hqL, hq1, hq2⟩
      · exact ⟨L, Nat.lt_succ_self L, hlo, lt_of_not_ge hmid⟩

private lemma pi_compl_Icc_eq_zero' {k : ℕ} (ν : Fin k → Measure ℝ)
    [∀ j, IsProbabilityMeasure (ν j)] (hν : ∀ j, ν j (Set.Icc (0 : ℝ) 1)ᶜ = 0) :
    Measure.pi ν (Set.Icc (0 : Fin k → ℝ) 1)ᶜ = 0 := by
  rw [prob_compl_eq_zero_iff isClosed_Icc.measurableSet]
  have hcube : Set.Icc (0 : Fin k → ℝ) 1 = Set.univ.pi (fun _ : Fin k ↦ Set.Icc (0 : ℝ) 1) := by
    ext x; simp [Set.mem_Icc, Pi.le_def]
  rw [hcube, Measure.pi_pi]
  refine Finset.prod_eq_one fun j _ ↦ ?_
  exact (prob_compl_eq_zero_iff isClosed_Icc.measurableSet).mp (hν j)

private lemma prod_rpow_eq_rpow_prod' {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (r : ℝ) :
    (∏ i ∈ s, f i) ^ r = ∏ i ∈ s, f i ^ r := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha,
        Real.mul_rpow (hf a (Finset.mem_insert_self a s))
          (Finset.prod_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
        ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma isProbabilityMeasure_lift1D' (ν : Measure ℝ) [IsProbabilityMeasure ν] :
    IsProbabilityMeasure (lift1D ν) where
  measure_univ := by
    have hmeas : Measurable (fun x : ℝ ↦ fun _ : Fin 1 ↦ x) :=
      measurable_pi_iff.mpr fun _ ↦ measurable_id
    rw [lift1D_def, Measure.map_apply hmeas MeasurableSet.univ, Set.preimage_univ, measure_univ]

private lemma lift1D_Icc_eq_one' {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hν : ν (Set.Icc (0 : ℝ) 1)ᶜ = 0) :
    lift1D ν (Set.Icc (0 : Fin 1 → ℝ) 1) = 1 := by
  have hmeas : Measurable (fun x : ℝ ↦ fun _ : Fin 1 ↦ x) :=
    measurable_pi_iff.mpr fun _ ↦ measurable_id
  have hpre : (fun x : ℝ ↦ fun _ : Fin 1 ↦ x) ⁻¹' Set.Icc (0 : Fin 1 → ℝ) 1 =
      Set.Icc (0 : ℝ) 1 := by
    ext x; simp [Set.mem_Icc, Pi.le_def]
  rw [lift1D_def, Measure.map_apply hmeas isClosed_Icc.measurableSet, hpre]
  exact (prob_compl_eq_zero_iff isClosed_Icc.measurableSet).mp hν

private def simplexFinset (k' L : ℕ) : Finset (Fin k' → ℕ) :=
  (Fintype.piFinset fun _ : Fin k' ↦ Finset.range (L + 1)).filter fun r ↦ ∑ l : Fin k', r l ≤ L

private lemma mem_simplexFinset_iff {k' L : ℕ} {r : Fin k' → ℕ} :
    r ∈ simplexFinset k' L ↔ ∑ l : Fin k', r l ≤ L := by
  simp only [simplexFinset, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range,
    and_iff_right_iff_imp]
  intro hsum l
  have hle : r l ≤ ∑ i : Fin k', r i :=
    Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ l)
  omega

private lemma card_simplexFinset_le (k' L : ℕ) :
    (simplexFinset k' L).card ≤ (L + 1) ^ k' := by
  calc (simplexFinset k' L).card
      ≤ (Fintype.piFinset fun _ : Fin k' ↦ Finset.range (L + 1)).card :=
        Finset.card_filter_le _ _
    _ = (L + 1) ^ k' := by simp

private lemma prod_fin_split_last {k : ℕ} (hk : 2 ≤ k) (g : Fin k → ℝ) :
    (∏ j : Fin k, g j) =
      (∏ l : Fin (k - 1), g ⟨l.1, by omega⟩) * g ⟨k - 1, by omega⟩ := by
  have hcast : k = (k - 1) + 1 := by omega
  let e : Fin ((k - 1) + 1) ≃ Fin k := finCongr hcast.symm
  rw [← Fintype.prod_equiv e (fun i ↦ g (e i)) g (fun _ ↦ rfl), Fin.prod_univ_castSucc]
  have h1 : (∏ l : Fin (k - 1), g (e l.castSucc)) = ∏ l : Fin (k - 1), g ⟨l.1, by omega⟩ :=
    Finset.prod_congr rfl fun l _ ↦ congrArg g (Fin.ext rfl)
  have h2 : g (e (Fin.last (k - 1))) = g ⟨k - 1, by omega⟩ :=
    congrArg g (Fin.ext (by simp [e]))
  rw [h1, h2]

/-- **Theorem 1.12 (`\label{thm: convergence}`, Gallagher part)**: every split Borel probability
measure $\mu = \bigotimes_{j=1}^k \nu_j$ supported on $[0, 1]^k$ ($k \ge 1$) satisfying
$\dim_{\ell^1}(\nu_j) > 1 - \frac{1}{k + 1}$ for all $j$ is inhomogeneous convergent Gallagher. -/
theorem isInhomConvergentGallagher_of_splitAssumption {k : ℕ} (hk : 1 ≤ k)
    (ν : Fin k → Measure ℝ) [∀ j, IsProbabilityMeasure (ν j)]
    (hν_supp : ∀ j : Fin k, ν j (Set.Icc (0 : ℝ) 1)ᶜ = 0)
    (hsplit : ∀ j : Fin k, 1 - 1 / ((k : ℝ) + 1) < fourierL1Dim1D (ν j)) :
    IsInhomConvergentGallagher (Measure.pi ν) := by
  by_cases hk1 : k = 1
  · subst hk1
    have hweak : ((1 : ℕ) : ℝ) - ((1 : ℕ) : ℝ) / (((1 : ℕ) : ℝ) + 1) <
        fourierL1Dim (Measure.pi ν) := by
      have hsum_le := sum_fourierL1Dim1D_le_fourierL1Dim_pi ν hν_supp
      simp only [Fin.sum_univ_one] at hsum_le
      have hs0 := hsplit 0
      simpa using hs0.trans_le hsum_le
    have hkh := isInhomConvergentKhinchin_of_weakAssumption le_rfl (Measure.pi ν)
      (pi_compl_Icc_eq_zero' ν hν_supp) hweak
    rw [isInhomConvergentKhinchin_def] at hkh
    rw [isInhomConvergentGallagher_def]
    intro ψ hψ hsum y
    rw [inhomMultApproxSet_one]
    exact hkh ψ hψ (by simpa using hsum) y
  have hk2 : 2 ≤ k := by omega
  rw [isInhomConvergentGallagher_def]
  intro ψ hψ hsum y
  let μ : Measure (Fin k → ℝ) := Measure.pi ν
  have hμ_supp : μ (Set.Icc (0 : Fin k → ℝ) 1)ᶜ = 0 := pi_compl_Icc_eq_zero' ν hν_supp
  let φ : ℕ → ℝ := fun n ↦
    (((max 3 n : ℕ) : ℝ) * Real.log ((max 3 n : ℕ) : ℝ) ^ (k + 1))⁻¹
  let ψ' : ℕ → ℝ := fun n ↦ max (ψ n) (φ n)
  have hbase_gt1 : ∀ n : ℕ,
      (1 : ℝ) < ((max 3 n : ℕ) : ℝ) * Real.log ((max 3 n : ℕ) : ℝ) ^ (k + 1) := fun n ↦ by
    have h3 : (3 : ℝ) ≤ ((max 3 n : ℕ) : ℝ) := by exact_mod_cast le_max_left 3 n
    have hl : (1 : ℝ) < Real.log ((max 3 n : ℕ) : ℝ) :=
      one_lt_log_three.trans_le (Real.log_le_log (by norm_num) h3)
    have hlp : (1 : ℝ) ≤ Real.log ((max 3 n : ℕ) : ℝ) ^ (k + 1) := one_le_pow₀ hl.le
    nlinarith
  have hφ_pos : ∀ n : ℕ, 0 < φ n := fun n ↦ inv_pos.mpr (zero_lt_one.trans (hbase_gt1 n))
  have hφ_lt1 : ∀ n : ℕ, φ n < 1 := fun n ↦ inv_lt_one_of_one_lt₀ (hbase_gt1 n)
  have hφ_anti : Antitone φ := fun m n hmn ↦ by
    dsimp only [φ]
    have h3m : (3 : ℝ) ≤ ((max 3 m : ℕ) : ℝ) := by exact_mod_cast le_max_left 3 m
    have hle : ((max 3 m : ℕ) : ℝ) ≤ ((max 3 n : ℕ) : ℝ) := by exact_mod_cast max_le_max_left 3 hmn
    have hlogm : 0 < Real.log ((max 3 m : ℕ) : ℝ) :=
      zero_lt_one.trans (one_lt_log_three.trans_le (Real.log_le_log (by norm_num) h3m))
    exact inv_anti₀ (zero_lt_one.trans (hbase_gt1 m))
      (mul_le_mul hle (pow_le_pow_left₀ hlogm.le (Real.log_le_log (by positivity) hle) _)
        (by positivity) (by positivity))
  have hψ' : IsApproximationFunction ψ' := by
    rw [isApproximationFunction_def]
    refine ⟨fun n hn ↦ ⟨le_trans (hφ_pos n).le (le_max_right _ _),
        max_lt (hψ.lt_one hn) (hφ_lt1 n)⟩,
      fun m hm n hn hmn ↦ max_le_max (hψ.antitoneOn hm hn hmn) (hφ_anti hmn)⟩
  have hψ'_pos : ∀ n : ℕ, 0 < ψ' n := fun n ↦ (hφ_pos n).trans_le (le_max_right _ _)
  have hsum' : Summable fun n : ℕ ↦ ψ' (n + 1) * Real.log ((n + 1 : ℕ) : ℝ) ^ (k - 1) := by
    refine Summable.of_nonneg_of_le (fun n ↦ mul_nonneg (hψ'_pos _).le
        (pow_nonneg (Real.log_nonneg (by exact_mod_cast Nat.succ_pos n)) _)) (fun n ↦ ?_)
      (hsum.add (summable_lower_gallagher hk2))
    have hmax : ψ' (n + 1) ≤ ψ (n + 1) + φ (n + 1) :=
      max_le (by linarith [hφ_pos (n + 1)]) (by linarith [hψ.nonneg (Nat.succ_pos n)])
    have hlog_nn : 0 ≤ Real.log ((n + 1 : ℕ) : ℝ) ^ (k - 1) :=
      pow_nonneg (Real.log_nonneg (by exact_mod_cast Nat.succ_pos n)) _
    have := mul_le_mul_of_nonneg_right hmax hlog_nn
    linarith
  have hdyad_sum : Summable fun m : ℕ ↦ (2 : ℝ) ^ m * (m : ℝ) ^ (k - 1) * ψ' (2 ^ m) :=
    summable_dyadic_gallagher hk2 hψ' hsum'
  refine measure_mono_null
    (inhomMultApproxSet_mono (ψ₂ := ψ') (fun n _ ↦ le_max_left (ψ n) (φ n)) y) ?_
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  let L : ℕ → ℕ := fun m ↦ ⌈Real.log (1 / ψ' (2 ^ m)) / Real.log 2⌉₊ + 1
  have hL_low : ∀ m : ℕ, (2 : ℝ) ≤ ψ' (2 ^ m) * (2 : ℝ) ^ L m := fun m ↦ by
    have hp : 0 < ψ' (2 ^ m) := hψ'_pos (2 ^ m)
    let N := ⌈Real.log (1 / ψ' (2 ^ m)) / Real.log 2⌉₊
    have hceil : Real.log (1 / ψ' (2 ^ m)) / Real.log 2 ≤ (N : ℝ) := Nat.le_ceil _
    have hmul : Real.log (1 / ψ' (2 ^ m)) ≤ (N : ℝ) * Real.log 2 :=
      (div_le_iff₀ hlog2_pos).mp hceil
    have hexp : 1 / ψ' (2 ^ m) ≤ (2 : ℝ) ^ N := by
      have h1 : Real.log (1 / ψ' (2 ^ m)) ≤ Real.log ((2 : ℝ) ^ N) := by
        rwa [Real.log_pow]
      rw [← Real.exp_log (div_pos one_pos hp), ← Real.exp_log (pow_pos zero_lt_two N)]
      exact Real.exp_le_exp.mpr h1
    have h1 : 1 ≤ ψ' (2 ^ m) * (2 : ℝ) ^ N := by
      have h2 := mul_le_mul_of_nonneg_left hexp hp.le
      rwa [mul_one_div_cancel hp.ne'] at h2
    change (2 : ℝ) ≤ ψ' (2 ^ m) * (2 : ℝ) ^ (N + 1)
    rw [pow_succ]; linarith
  have hL_high : ∀ m : ℕ, ψ' (2 ^ m) * (2 : ℝ) ^ L m ≤ 4 := fun m ↦ by
    have hp : 0 < ψ' (2 ^ m) := hψ'_pos (2 ^ m)
    have hp1 : ψ' (2 ^ m) < 1 := hψ'.lt_one Nat.one_le_two_pow
    have harg_nn : 0 ≤ Real.log (1 / ψ' (2 ^ m)) / Real.log 2 :=
      div_nonneg (Real.log_nonneg ((one_le_div hp).mpr hp1.le)) hlog2_pos.le
    have hceil : (⌈Real.log (1 / ψ' (2 ^ m)) / Real.log 2⌉₊ : ℝ) <
        Real.log (1 / ψ' (2 ^ m)) / Real.log 2 + 1 := Nat.ceil_lt_add_one harg_nn
    have hL_lt : (L m : ℝ) * Real.log 2 < Real.log (1 / ψ' (2 ^ m)) + 2 * Real.log 2 := by
      have h1 : (L m : ℝ) < Real.log (1 / ψ' (2 ^ m)) / Real.log 2 + 2 := by
        dsimp only [L]; push_cast; linarith
      have h2 := mul_lt_mul_of_pos_right h1 hlog2_pos
      rwa [add_mul, div_mul_cancel₀ _ hlog2_pos.ne'] at h2
    have hpow_lt : (2 : ℝ) ^ L m < 4 / ψ' (2 ^ m) := by
      have h4 : Real.exp (Real.log (1 / ψ' (2 ^ m)) + 2 * Real.log 2) = 4 / ψ' (2 ^ m) := by
        have h2log : 2 * Real.log 2 = Real.log ((2 : ℝ) ^ (2 : ℕ)) := by
          rw [Real.log_pow]; norm_num
        rw [Real.exp_add, Real.exp_log (div_pos one_pos hp), h2log,
          Real.exp_log (by norm_num)]
        ring
      rw [← h4, ← Real.exp_log (pow_pos zero_lt_two _), Real.log_pow]
      exact Real.exp_lt_exp.mpr hL_lt
    exact ((lt_div_iff₀' hp).mp hpow_lt).le
  have hL_linear : ∀ m ≥ 2, L m + 1 ≤ (k + 4) * m := fun m hm ↦ by
    have hmax3 : max 3 (2 ^ m) = 2 ^ m := by
      have : 4 ≤ 2 ^ m := by
        calc 4 = 2 ^ 2 := by norm_num
          _ ≤ 2 ^ m := Nat.pow_le_pow_right (by omega) hm
      omega
    have hψ_ge : (((2 : ℝ) ^ m) * ((m : ℝ) * Real.log 2) ^ (k + 1))⁻¹ ≤ ψ' (2 ^ m) := by
      have h1 : φ (2 ^ m) ≤ ψ' (2 ^ m) := le_max_right _ _
      have hφ_eq : φ (2 ^ m) = (((2 : ℝ) ^ m) * ((m : ℝ) * Real.log 2) ^ (k + 1))⁻¹ := by
        dsimp only [φ]; rw [hmax3, Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
      exact hφ_eq ▸ h1
    have hinv_le : 1 / ψ' (2 ^ m) ≤ (2 : ℝ) ^ ((k + 2) * m) := by
      have hmlog : (m : ℝ) * Real.log 2 ≤ (2 : ℝ) ^ m := by
        have hl2 : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos zero_lt_two]
        have hm2 : (m : ℝ) ≤ (2 : ℝ) ^ m := by exact_mod_cast (Nat.lt_two_pow_self (n := m)).le
        nlinarith
      calc 1 / ψ' (2 ^ m)
          ≤ ((2 : ℝ) ^ m) * ((m : ℝ) * Real.log 2) ^ (k + 1) := by
            rw [one_div]; exact inv_le_of_inv_le₀ (by positivity) hψ_ge
        _ ≤ ((2 : ℝ) ^ m) * ((2 : ℝ) ^ m) ^ (k + 1) := by
            gcongr
        _ = (2 : ℝ) ^ ((k + 2) * m) := by
            rw [← pow_succ', ← pow_mul]; congr 1; ring
    have hlog_le : Real.log (1 / ψ' (2 ^ m)) / Real.log 2 ≤ (((k + 2) * m : ℕ) : ℝ) := by
      rw [div_le_iff₀ hlog2_pos, ← Real.log_pow]
      exact Real.log_le_log (div_pos one_pos (hψ'_pos _)) (by simpa using hinv_le)
    have hceil_le : ⌈Real.log (1 / ψ' (2 ^ m)) / Real.log 2⌉₊ ≤ (k + 2) * m :=
      Nat.ceil_le.mpr hlog_le
    dsimp only [L]; nlinarith
  let dBox : ℕ → (Fin (k - 1) → ℕ) → Fin k → ℝ := fun m r j ↦
    if h : j.1 < k - 1 then
      ((2 : ℝ) ^ r ⟨j.1, h⟩)⁻¹ / (2 : ℝ) ^ m
    else
      (2 : ℝ) ^ (k - 1) * ψ' (2 ^ m) * (2 : ℝ) ^ (∑ l : Fin (k - 1), r l) / (2 : ℝ) ^ m
  have hdBox_pos : ∀ m r j, 0 < dBox m r j := fun m r j ↦ by
    dsimp only [dBox]; split_ifs
    · positivity
    · exact div_pos (mul_pos (mul_pos (by positivity) (hψ'_pos _)) (by positivity)) (by positivity)
  have hdBox_half : ∀ m ≥ k + 3, ∀ r ∈ simplexFinset (k - 1) (L m), ∀ j, dBox m r j ≤ 1 / 2 := by
    intro m hm r hr j
    dsimp only [dBox]; split_ifs with hj
    · have h1 : ((2 : ℝ) ^ r ⟨j.1, hj⟩)⁻¹ ≤ 1 :=
        inv_le_one_of_one_le₀ (one_le_pow₀ one_le_two)
      have h2 : (2 : ℝ) ≤ (2 : ℝ) ^ m := by
        calc (2 : ℝ) = (2 : ℝ) ^ 1 := by ring
          _ ≤ (2 : ℝ) ^ m := pow_le_pow_right₀ one_le_two (by omega)
      rw [div_le_iff₀ (by positivity)]; linarith
    · have hsum_le : ∑ l : Fin (k - 1), r l ≤ L m := mem_simplexFinset_iff.mp hr
      have hpow_le : (2 : ℝ) ^ (∑ l : Fin (k - 1), r l) ≤ (2 : ℝ) ^ L m :=
        pow_le_pow_right₀ one_le_two hsum_le
      have hnum : (2 : ℝ) ^ (k - 1) * ψ' (2 ^ m) * (2 : ℝ) ^ (∑ l : Fin (k - 1), r l) ≤
          (2 : ℝ) ^ (k + 1) := by
        calc (2 : ℝ) ^ (k - 1) * ψ' (2 ^ m) * (2 : ℝ) ^ (∑ l : Fin (k - 1), r l)
            ≤ (2 : ℝ) ^ (k - 1) * (ψ' (2 ^ m) * (2 : ℝ) ^ L m) := by
              rw [mul_assoc]; gcongr
          _ ≤ (2 : ℝ) ^ (k - 1) * 4 := by gcongr; exact hL_high m
          _ = (2 : ℝ) ^ (k + 1) := by
              rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, ← pow_add]; congr 1; omega
      have hden : 2 * (2 : ℝ) ^ (k + 1) ≤ (2 : ℝ) ^ m := by
        calc 2 * (2 : ℝ) ^ (k + 1) = (2 : ℝ) ^ (k + 2) := by ring
          _ ≤ (2 : ℝ) ^ m := pow_le_pow_right₀ one_le_two (by omega)
      rw [div_le_iff₀ (by positivity)]; linarith
  have hdBox_prod : ∀ m r, ∏ j : Fin k, dBox m r j =
      (2 : ℝ) ^ (k - 1) * ψ' (2 ^ m) / ((2 : ℝ) ^ m) ^ k := fun m r ↦ by
    rw [prod_fin_split_last hk2]
    have hfirst : (∏ l : Fin (k - 1), dBox m r ⟨l.1, by omega⟩) =
        ((2 : ℝ) ^ (∑ l : Fin (k - 1), r l))⁻¹ / ((2 : ℝ) ^ m) ^ (k - 1) := by
      have hterm : ∀ l : Fin (k - 1),
          dBox m r ⟨l.1, by omega⟩ = ((2 : ℝ) ^ r l)⁻¹ * ((2 : ℝ) ^ m)⁻¹ := fun l ↦ by
        simp [dBox, l.isLt, div_eq_mul_inv]
      simp_rw [hterm]
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
        Finset.prod_inv_distrib, ← Finset.prod_pow_eq_pow_sum, inv_pow, div_eq_mul_inv]
    have hlast : dBox m r ⟨k - 1, by omega⟩ =
        (2 : ℝ) ^ (k - 1) * ψ' (2 ^ m) * (2 : ℝ) ^ (∑ l : Fin (k - 1), r l) / (2 : ℝ) ^ m := by
      simp [dBox]
    rw [hfirst, hlast]
    have hpowk : ((2 : ℝ) ^ m) ^ (k - 1) * (2 : ℝ) ^ m = ((2 : ℝ) ^ m) ^ k := by
      conv_rhs => rw [show k = (k - 1) + 1 by omega, pow_succ]
    have h1 : (2 : ℝ) ^ (∑ l : Fin (k - 1), r l) ≠ 0 := by positivity
    have h2 : ((2 : ℝ) ^ m) ^ (k - 1) ≠ 0 := by positivity
    have h3 : (2 : ℝ) ^ m ≠ 0 := by positivity
    rw [← hpowk]; field_simp [h1, h2, h3]
  let f : ℕ → (Fin k → ℝ) → ℝ := fun n x ↦
    if n = 0 then 0
    else ∑ r ∈ simplexFinset (k - 1) (L (Nat.log 2 n)),
      periodizedRectBump ballBump y n (dBox (Nat.log 2 n) r) x
  let A : ℕ → Set (Fin k → ℝ) := fun n ↦
    {x ∈ unitHalfOpenCube k | (∏ j : Fin k, Real.distInt ((n : ℝ) * x j - y j)) < ψ' n}
  have hf_nn : ∀ n x, 0 ≤ f n x := fun n x ↦ by
    dsimp only [f]; split_ifs
    · exact le_rfl
    · exact Finset.sum_nonneg fun r _ ↦ periodizedRectBump_ballBump_nonneg y n _ x
  have hf_int : ∀ n, Integrable (f n) μ := fun n ↦ by
    dsimp only [f]; split_ifs with hn
    · exact integrable_zero _ _ _
    · exact integrable_finsetSum _ fun r _ ↦
        (memLp_periodizedRectBump continuous_ballBump hasCompactSupport_ballBump (by omega)
          (hdBox_pos (Nat.log 2 n) r) y μ).integrable one_le_two
  have hf_lower : ∀ n ≥ 1, ∀ x ∈ A n ∩ Set.Icc (0 : Fin k → ℝ) 1, (1 : ℝ) ≤ f n x := by
    intro n hn x ⟨hxA, _⟩
    let m := Nat.log 2 n
    have h2m_le : 2 ^ m ≤ n := Nat.pow_log_le_self 2 (by omega)
    have h2m_leR : (2 : ℝ) ^ m ≤ (n : ℝ) := by exact_mod_cast h2m_le
    let δv : Fin k → ℝ := fun j ↦ Real.distInt ((n : ℝ) * x j - y j)
    have hδ_lt1 : ∀ j, δv j < 1 := fun j ↦
      (Real.distInt_le_half _).trans_lt (by norm_num)
    have hprod_lt : (∏ j : Fin k, δv j) < ψ' (2 ^ m) :=
      hxA.2.trans_le (hψ'.antitoneOn Nat.one_le_two_pow hn h2m_le)
    have hex_r : ∀ l : Fin (k - 1), ∃ q : ℕ,
        δv ⟨l.1, by omega⟩ < ((2 : ℝ) ^ q)⁻¹ ∧
        (q = L m ∨ (q < L m ∧ ((2 : ℝ) ^ (q + 1))⁻¹ ≤ δv ⟨l.1, by omega⟩)) := fun l ↦ by
      by_cases hsmall : δv ⟨l.1, by omega⟩ < ((2 : ℝ) ^ L m)⁻¹
      · exact ⟨L m, hsmall, Or.inl rfl⟩
      · obtain ⟨q, hqL, hq1, hq2⟩ := exists_dyadic_bucket (not_lt.mp hsmall) (hδ_lt1 _)
        exact ⟨q, hq2, Or.inr ⟨hqL, hq1⟩⟩
    choose r hr_hi hr_case using hex_r
    have hex_box : ∃ r' ∈ simplexFinset (k - 1) (L m),
        ∀ j : Fin k, δv j ≤ (n : ℝ) * dBox m r' j := by
      by_cases hS : ∑ l : Fin (k - 1), r l < L m
      · refine ⟨r, mem_simplexFinset_iff.mpr hS.le, fun j ↦ ?_⟩
        dsimp only [dBox]; split_ifs with hj
        · have h1 := (hr_hi ⟨j.1, hj⟩).le
          calc δv j ≤ ((2 : ℝ) ^ r ⟨j.1, hj⟩)⁻¹ := h1
            _ = (2 : ℝ) ^ m * (((2 : ℝ) ^ r ⟨j.1, hj⟩)⁻¹ / (2 : ℝ) ^ m) := by
                field_simp
            _ ≤ (n : ℝ) * (((2 : ℝ) ^ r ⟨j.1, hj⟩)⁻¹ / (2 : ℝ) ^ m) := by gcongr
        · have hj_eq : j = ⟨k - 1, by omega⟩ := by
            ext; change j.1 = k - 1; have := j.isLt; omega
          have hlow : ∀ l : Fin (k - 1), ((2 : ℝ) ^ (r l + 1))⁻¹ ≤ δv ⟨l.1, by omega⟩ := fun l ↦ by
            rcases hr_case l with heq | ⟨_, hlo⟩
            · exfalso
              have hle : r l ≤ ∑ i : Fin (k - 1), r i :=
                Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ l)
              omega
            · exact hlo
          have hprod_lo : ((2 : ℝ) ^ (∑ l : Fin (k - 1), r l + (k - 1)))⁻¹ ≤
              ∏ l : Fin (k - 1), δv ⟨l.1, by omega⟩ := by
            have hsum_eq : (∑ l : Fin (k - 1), (r l + 1)) =
                (∑ l : Fin (k - 1), r l) + (k - 1) := by
              rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
              simp
            calc ((2 : ℝ) ^ (∑ l : Fin (k - 1), r l + (k - 1)))⁻¹
                = ∏ l : Fin (k - 1), ((2 : ℝ) ^ (r l + 1))⁻¹ := by
                  rw [← hsum_eq, ← Finset.prod_pow_eq_pow_sum, Finset.prod_inv_distrib]
              _ ≤ ∏ l : Fin (k - 1), δv ⟨l.1, by omega⟩ := by
                  gcongr with l
                  exact hlow l
          have hlast_lt : δv ⟨k - 1, by omega⟩ <
              (2 : ℝ) ^ (k - 1) * ψ' (2 ^ m) * (2 : ℝ) ^ (∑ l : Fin (k - 1), r l) := by
            rw [prod_fin_split_last hk2] at hprod_lt
            have hmul : δv ⟨k - 1, by omega⟩ *
                ((2 : ℝ) ^ (∑ l : Fin (k - 1), r l + (k - 1)))⁻¹ < ψ' (2 ^ m) :=
              (mul_le_mul_of_nonneg_left hprod_lo (Real.distInt_nonneg _)).trans_lt
                (by rwa [mul_comm])
            have hmul2 := mul_lt_mul_of_pos_right hmul
              (pow_pos zero_lt_two (∑ l : Fin (k - 1), r l + (k - 1)))
            rw [mul_assoc, inv_mul_cancel₀ (by positivity), mul_one, pow_add] at hmul2
            linarith
          rw [hj_eq]
          calc δv ⟨k - 1, by omega⟩
              ≤ (2 : ℝ) ^ (k - 1) * ψ' (2 ^ m) * (2 : ℝ) ^ (∑ l : Fin (k - 1), r l) := hlast_lt.le
            _ = (2 : ℝ) ^ m * ((2 : ℝ) ^ (k - 1) * ψ' (2 ^ m) *
                  (2 : ℝ) ^ (∑ l : Fin (k - 1), r l) / (2 : ℝ) ^ m) := by field_simp
            _ ≤ (n : ℝ) * ((2 : ℝ) ^ (k - 1) * ψ' (2 ^ m) *
                  (2 : ℝ) ^ (∑ l : Fin (k - 1), r l) / (2 : ℝ) ^ m) := by
                refine mul_le_mul_of_nonneg_right h2m_leR ?_
                exact div_nonneg (mul_nonneg (mul_nonneg (by positivity) (hψ'_pos _).le)
                  (by positivity)) (by positivity)
      · obtain ⟨r', hr'_le, hr'_sum⟩ := exists_le_sum_eq r (not_lt.mp hS)
        refine ⟨r', mem_simplexFinset_iff.mpr hr'_sum.le, fun j ↦ ?_⟩
        dsimp only [dBox]; split_ifs with hj
        · have hpow : ((2 : ℝ) ^ r ⟨j.1, hj⟩)⁻¹ ≤ ((2 : ℝ) ^ r' ⟨j.1, hj⟩)⁻¹ :=
            inv_anti₀ (by positivity) (pow_le_pow_right₀ one_le_two (hr'_le ⟨j.1, hj⟩))
          calc δv j ≤ ((2 : ℝ) ^ r' ⟨j.1, hj⟩)⁻¹ := (hr_hi ⟨j.1, hj⟩).le.trans hpow
            _ = (2 : ℝ) ^ m * (((2 : ℝ) ^ r' ⟨j.1, hj⟩)⁻¹ / (2 : ℝ) ^ m) := by field_simp
            _ ≤ (n : ℝ) * (((2 : ℝ) ^ r' ⟨j.1, hj⟩)⁻¹ / (2 : ℝ) ^ m) := by gcongr
        · rw [hr'_sum]
          have h2k : (2 : ℝ) ≤ (2 : ℝ) ^ (k - 1) := by
            calc (2 : ℝ) = (2 : ℝ) ^ 1 := by ring
              _ ≤ (2 : ℝ) ^ (k - 1) := pow_le_pow_right₀ one_le_two (by omega)
          have h4 : (1 / 2 : ℝ) ≤ (2 : ℝ) ^ (k - 1) * ψ' (2 ^ m) * (2 : ℝ) ^ L m := by
            have := hL_low m
            nlinarith
          calc δv j ≤ 1 / 2 := Real.distInt_le_half _
            _ ≤ (2 : ℝ) ^ (k - 1) * ψ' (2 ^ m) * (2 : ℝ) ^ L m := h4
            _ = (2 : ℝ) ^ m * ((2 : ℝ) ^ (k - 1) * ψ' (2 ^ m) * (2 : ℝ) ^ L m / (2 : ℝ) ^ m) := by
                field_simp
            _ ≤ (n : ℝ) * ((2 : ℝ) ^ (k - 1) * ψ' (2 ^ m) * (2 : ℝ) ^ L m / (2 : ℝ) ^ m) := by
                refine mul_le_mul_of_nonneg_right h2m_leR ?_
                exact div_nonneg (mul_nonneg (mul_nonneg (by positivity) (hψ'_pos _).le)
                  (by positivity)) (by positivity)
    obtain ⟨r', hr'_mem, hr'_le⟩ := hex_box
    have h1 : 1 ≤ periodizedRectBump ballBump y n (dBox m r') x :=
      one_le_periodizedRectBump_ballBump y hn (hdBox_pos m r') hr'_le
    dsimp only [f]; rw [ite_eq_right_iff.mpr (by omega)]
    exact h1.trans (Finset.single_le_sum
      (f := fun r ↦ periodizedRectBump ballBump y n (dBox m r) x)
      (fun r _ ↦ periodizedRectBump_ballBump_nonneg y n _ x) hr'_mem)
  have hleb : Summable fun n : ℕ ↦ lebesgueCubeIntegral (f (n + 1)) := by
    have hlam_nn : ∀ n, 0 ≤ lebesgueCubeIntegral (f n) := fun n ↦ by
      rw [lebesgueCubeIntegral_def]
      exact setIntegral_nonneg isClosed_Icc.measurableSet fun x _ ↦ hf_nn n x
    refine summable_shift_of_summable_dyadic hlam_nn ?_
    let Cleb : ℝ := ((k + 4 : ℝ) ^ (k - 1)) * (2 : ℝ) ^ (2 * k - 1) * (∫ t : ℝ, ballBump t) ^ k
    have hI_pos : 0 < ∫ t : ℝ, ballBump t := integral_ballBump_pos
    have hshift : Summable fun j : ℕ ↦
        ∑ n ∈ Finset.Ico (2 ^ (j + 2)) (2 * 2 ^ (j + 2)), lebesgueCubeIntegral (f n) := by
      refine Summable.of_nonneg_of_le (fun j ↦ Finset.sum_nonneg fun n _ ↦ hlam_nn n) (fun j ↦ ?_)
        (((summable_nat_add_iff 2).mpr hdyad_sum).mul_left Cleb)
      let m := j + 2
      have hcard_S : ((simplexFinset (k - 1) (L m)).card : ℝ) ≤
          (k + 4 : ℝ) ^ (k - 1) * (m : ℝ) ^ (k - 1) := by
        have h1 : (simplexFinset (k - 1) (L m)).card ≤ ((k + 4) * m) ^ (k - 1) :=
          (card_simplexFinset_le (k - 1) (L m)).trans
            (Nat.pow_le_pow_left (hL_linear m (by omega)) _)
        have h2 : ((simplexFinset (k - 1) (L m)).card : ℝ) ≤
            (((k + 4) * m : ℕ) : ℝ) ^ (k - 1) := by
          exact_mod_cast h1
        simpa [mul_pow] using h2
      have hterm : ∀ n ∈ Finset.Ico (2 ^ m) (2 * 2 ^ m),
          lebesgueCubeIntegral (f n) ≤ Cleb * ((m : ℝ) ^ (k - 1) * ψ' (2 ^ m)) := fun n hn ↦ by
        have hn1 : 1 ≤ n := (Nat.one_le_two_pow (n := m)).trans (Finset.mem_Ico.mp hn).1
        have hlog : Nat.log 2 n = m := nat_log_two_eq_of_mem_Ico hn
        have hn_le : (n : ℝ) ≤ 2 * (2 : ℝ) ^ m := by exact_mod_cast (Finset.mem_Ico.mp hn).2.le
        have hfn : f n = fun x ↦ ∑ r ∈ simplexFinset (k - 1) (L m),
            periodizedRectBump ballBump y n (dBox m r) x := by
          ext x; simp [f, show n ≠ 0 by omega, hlog]
        have hint_vol : ∀ r ∈ simplexFinset (k - 1) (L m),
            IntegrableOn (periodizedRectBump ballBump y n (dBox m r))
              (Set.Icc (0 : Fin k → ℝ) 1) volume := fun r _ ↦ by
          have h1 := (memLp_periodizedRectBump continuous_ballBump hasCompactSupport_ballBump hn1
            (hdBox_pos m r) y (unitCubeLebesgue k)).integrable one_le_two
          rwa [unitCubeLebesgue_def] at h1
        rw [hfn, lebesgueCubeIntegral_def, integral_finsetSum _ hint_vol]
        have hsingle : ∀ r ∈ simplexFinset (k - 1) (L m),
            ∫ x in Set.Icc (0 : Fin k → ℝ) 1, periodizedRectBump ballBump y n (dBox m r) x ≤
              (2 : ℝ) ^ (2 * k - 1) * (∫ t : ℝ, ballBump t) ^ k * ψ' (2 ^ m) := fun r _ ↦ by
          rw [lebesgueCubeIntegral_periodizedRectBump continuous_ballBump
            hasCompactSupport_ballBump hn1 (hdBox_pos m r) y, hdBox_prod]
          have h2k : (2 : ℝ) ^ k * (2 : ℝ) ^ (k - 1) = (2 : ℝ) ^ (2 * k - 1) := by
            rw [← pow_add]; congr 1; omega
          calc (n : ℝ) ^ k * ((2 : ℝ) ^ (k - 1) * ψ' (2 ^ m) / ((2 : ℝ) ^ m) ^ k) *
                (∫ t : ℝ, ballBump t) ^ k
              ≤ (2 * (2 : ℝ) ^ m) ^ k * ((2 : ℝ) ^ (k - 1) * ψ' (2 ^ m) / ((2 : ℝ) ^ m) ^ k) *
                  (∫ t : ℝ, ballBump t) ^ k := by
                have hpos1 : 0 ≤ (2 : ℝ) ^ (k - 1) * ψ' (2 ^ m) / ((2 : ℝ) ^ m) ^ k :=
                  div_nonneg (mul_nonneg (by positivity) (hψ'_pos _).le) (by positivity)
                gcongr
            _ = (2 : ℝ) ^ (2 * k - 1) * (∫ t : ℝ, ballBump t) ^ k * ψ' (2 ^ m) := by
                rw [mul_pow, ← h2k]
                have h2mk : ((2 : ℝ) ^ m) ^ k ≠ 0 := by positivity
                field_simp [h2mk]
        calc ∑ r ∈ simplexFinset (k - 1) (L m),
                ∫ x in Set.Icc (0 : Fin k → ℝ) 1, periodizedRectBump ballBump y n (dBox m r) x
            ≤ ∑ _r ∈ simplexFinset (k - 1) (L m),
                ((2 : ℝ) ^ (2 * k - 1) * (∫ t : ℝ, ballBump t) ^ k * ψ' (2 ^ m)) :=
              Finset.sum_le_sum hsingle
          _ = ((simplexFinset (k - 1) (L m)).card : ℝ) *
                ((2 : ℝ) ^ (2 * k - 1) * (∫ t : ℝ, ballBump t) ^ k * ψ' (2 ^ m)) := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ ((k + 4 : ℝ) ^ (k - 1) * (m : ℝ) ^ (k - 1)) *
                ((2 : ℝ) ^ (2 * k - 1) * (∫ t : ℝ, ballBump t) ^ k * ψ' (2 ^ m)) := by
              refine mul_le_mul_of_nonneg_right hcard_S ?_
              exact mul_nonneg (mul_nonneg (by positivity) (by positivity)) (hψ'_pos _).le
          _ = Cleb * ((m : ℝ) ^ (k - 1) * ψ' (2 ^ m)) := by dsimp only [Cleb]; ring
      have hcard : ((Finset.Ico (2 ^ m) (2 * 2 ^ m)).card : ℝ) = (2 : ℝ) ^ m := by
        rw [Nat.card_Ico, show 2 * 2 ^ m - 2 ^ m = 2 ^ m by omega]; norm_cast
      calc ∑ n ∈ Finset.Ico (2 ^ m) (2 * 2 ^ m), lebesgueCubeIntegral (f n)
          ≤ ∑ _n ∈ Finset.Ico (2 ^ m) (2 * 2 ^ m),
              Cleb * ((m : ℝ) ^ (k - 1) * ψ' (2 ^ m)) := Finset.sum_le_sum hterm
        _ = Cleb * ((2 : ℝ) ^ m * (m : ℝ) ^ (k - 1) * ψ' (2 ^ m)) := by
            rw [Finset.sum_const, nsmul_eq_mul, hcard]; ring
    exact (summable_nat_add_iff 2).mp hshift
  have hetp : SatisfiesETP μ f := by
    let j₀ : Fin k := ⟨0, by omega⟩
    let κ₀ : ℝ := Finset.univ.inf' ⟨j₀, Finset.mem_univ j₀⟩ fun j : Fin k ↦ fourierL1Dim1D (ν j)
    have hκ₀_le_each : ∀ j : Fin k, κ₀ ≤ fourierL1Dim1D (ν j) := fun j ↦
      Finset.inf'_le _ (Finset.mem_univ j)
    have hκ₀_gt : 1 - 1 / ((k : ℝ) + 1) < κ₀ :=
      (Finset.lt_inf'_iff _).mpr fun j _ ↦ hsplit j
    have hκ₀_le1 : κ₀ ≤ 1 := by
      have hle : fourierL1Dim1D (ν j₀) ≤ 1 := by
        let _ : IsProbabilityMeasure (lift1D (ν j₀)) := isProbabilityMeasure_lift1D' (ν j₀)
        rw [fourierL1Dim1D_def, fourierL1Dim_def]
        simpa using fourierLtDim_le_dim zero_le_one (lift1D (ν j₀))
          (by rw [lift1D_Icc_eq_one' (hν_supp j₀)]; exact zero_lt_one)
      exact (hκ₀_le_each j₀).trans hle
    let Δ : ℝ := 1 - ((k : ℝ) + 1) * (1 - κ₀)
    have hΔ_pos : 0 < Δ := by
      dsimp only [Δ]
      have h1 : 1 - κ₀ < 1 / ((k : ℝ) + 1) := by linarith
      have h2 := (lt_div_iff₀ (by positivity : (0 : ℝ) < (k : ℝ) + 1)).mp h1
      linarith
    let ε : ℝ := Δ / (2 * ((k : ℝ) + 2))
    have hε_pos : 0 < ε := by positivity
    let δ : ℝ := Δ - ((k : ℝ) + 2) * ε
    have hδ_pos : 0 < δ := by
      dsimp only [δ, ε]
      have hden : ((k : ℝ) + 2) ≠ 0 := by positivity
      have hhalf : ((k : ℝ) + 2) * (Δ / (2 * ((k : ℝ) + 2))) = Δ / 2 := by field_simp [hden]
      linarith
    let p : ℝ := 1 - κ₀ + ε
    have hp_pos : 0 < p := by dsimp only [p]; linarith
    obtain ⟨Cetp, hCetp, hETP_bound⟩ :=
      dyadic_split_ETP_subset contDiff_ballBump hasCompactSupport_ballBump ν hν_supp hε_pos
    let C₁ : ℝ := (((k : ℝ) + 1) * p / δ) ^ (((k : ℝ) + 1) * p)
    let Ctot : ℝ := Cetp * ((k + 4 : ℝ) ^ (k - 1)) * ((2 : ℝ) ^ (k - 1)) ^ (κ₀ - ε) * C₁
    have hCtot_nn : 0 ≤ Ctot := by positivity
    refine satisfiesETP_of_summable_dyadic_error
      (a := fun m ↦ Ctot * ((2 : ℝ) ^ m * (m : ℝ) ^ (k - 1) * ψ' (2 ^ m)))
      (fun m ↦ mul_nonneg hCtot_nn (mul_nonneg (by positivity) (hψ'_pos _).le))
      (hdyad_sum.mul_left Ctot) (m₀ := k + 3) fun m hm S hS ↦ ?_
    have hm2 : 2 ≤ m := by omega
    have hswap :
        (∑ n ∈ S, (cubeIntegral μ (f n) - lebesgueCubeIntegral (f n))) =
          ∑ r ∈ simplexFinset (k - 1) (L m),
            dyadicETPErrorSubset μ ballBump y (dBox m r) S := by
      have hterm : ∀ n ∈ S,
          cubeIntegral μ (f n) - lebesgueCubeIntegral (f n) =
            ∑ r ∈ simplexFinset (k - 1) (L m),
              (cubeIntegral μ (periodizedRectBump ballBump y n (dBox m r)) -
                lebesgueCubeIntegral (periodizedRectBump ballBump y n (dBox m r))) := fun n hn ↦ by
        have hnI := hS hn
        have hn1 : 1 ≤ n := (Nat.one_le_two_pow (n := m)).trans (Finset.mem_Ico.mp hnI).1
        have hlog : Nat.log 2 n = m := nat_log_two_eq_of_mem_Ico hnI
        have hfn : f n = fun x ↦ ∑ r ∈ simplexFinset (k - 1) (L m),
            periodizedRectBump ballBump y n (dBox m r) x := by
          ext x; simp [f, show n ≠ 0 by omega, hlog]
        have hint_vol : ∀ r ∈ simplexFinset (k - 1) (L m),
            IntegrableOn (periodizedRectBump ballBump y n (dBox m r))
              (Set.Icc (0 : Fin k → ℝ) 1) volume := fun r _ ↦ by
          have h1 := (memLp_periodizedRectBump continuous_ballBump hasCompactSupport_ballBump hn1
            (hdBox_pos m r) y (unitCubeLebesgue k)).integrable one_le_two
          rwa [unitCubeLebesgue_def] at h1
        rw [hfn, cubeIntegral_def, lebesgueCubeIntegral_def,
          integral_finsetSum _ fun r _ ↦
            ((memLp_periodizedRectBump continuous_ballBump hasCompactSupport_ballBump hn1
              (hdBox_pos m r) y μ).integrable one_le_two).integrableOn,
          integral_finsetSum _ hint_vol, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun r _ ↦ by rw [cubeIntegral_def, lebesgueCubeIntegral_def]
      rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
      exact Finset.sum_congr rfl fun r _ ↦ (dyadicETPErrorSubset_def μ ballBump y (dBox m r) S).symm
    have hN1 : (1 : ℝ) ≤ (2 : ℝ) ^ m := one_le_pow₀ one_le_two
    have hN_pos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
    have hmax3 : max 3 (2 ^ m) = 2 ^ m := by
      have : 4 ≤ 2 ^ m := by
        calc 4 = 2 ^ 2 := by norm_num
          _ ≤ 2 ^ m := Nat.pow_le_pow_right (by omega) hm2
      omega
    have hψ_ge : (((2 : ℝ) ^ m) * Real.log ((2 : ℝ) ^ m) ^ (k + 1))⁻¹ ≤ ψ' (2 ^ m) := by
      have h1 : φ (2 ^ m) ≤ ψ' (2 ^ m) := le_max_right _ _
      have hφ_eq : φ (2 ^ m) = (((2 : ℝ) ^ m) * Real.log ((2 : ℝ) ^ m) ^ (k + 1))⁻¹ := by
        dsimp only [φ]; rw [hmax3, Nat.cast_pow, Nat.cast_ofNat]
      exact hφ_eq ▸ h1
    have hlogN_pos : 0 < Real.log ((2 : ℝ) ^ m) := by
      rw [Real.log_pow]
      exact mul_pos (by exact_mod_cast (by omega : 0 < m)) hlog2_pos
    have hψ_negp : ψ' (2 ^ m) ^ (-p) ≤
        ((2 : ℝ) ^ m) ^ p * Real.log ((2 : ℝ) ^ m) ^ (((k : ℝ) + 1) * p) := by
      calc ψ' (2 ^ m) ^ (-p)
          ≤ ((((2 : ℝ) ^ m) * Real.log ((2 : ℝ) ^ m) ^ (k + 1))⁻¹) ^ (-p) :=
            Real.rpow_le_rpow_of_nonpos (inv_pos.mpr (by positivity)) hψ_ge (by linarith)
        _ = (((2 : ℝ) ^ m) * Real.log ((2 : ℝ) ^ m) ^ (k + 1)) ^ p := by
            rw [Real.inv_rpow (by positivity), Real.rpow_neg (by positivity), inv_inv]
        _ = ((2 : ℝ) ^ m) ^ p * (Real.log ((2 : ℝ) ^ m) ^ (k + 1)) ^ p :=
            Real.mul_rpow hN_pos.le (by positivity)
        _ = ((2 : ℝ) ^ m) ^ p * Real.log ((2 : ℝ) ^ m) ^ (((k : ℝ) + 1) * p) := by
            rw [← Real.rpow_natCast (Real.log _), ← Real.rpow_mul hlogN_pos.le]; push_cast; rfl
    have hN_exp : ((k : ℝ) * p - 1 + ε) + p = -δ := by
      dsimp only [δ, Δ, p]; ring
    have hbox_bound : ∀ r ∈ simplexFinset (k - 1) (L m),
        |dyadicETPErrorSubset μ ballBump y (dBox m r) S| ≤
          Cetp * ((2 : ℝ) ^ (k - 1)) ^ (κ₀ - ε) * C₁ * ((2 : ℝ) ^ m * ψ' (2 ^ m)) := fun r hr ↦ by
      have hd_bd : ∀ j, 0 < dBox m r j ∧ dBox m r j ≤ 1 / 2 := fun j ↦
        ⟨hdBox_pos m r j, hdBox_half m hm r hr j⟩
      have h1 := hETP_bound (2 ^ m) Nat.one_le_two_pow S hS y (dBox m r) hd_bd
      have hcastN : ((2 ^ m : ℕ) : ℝ) = (2 : ℝ) ^ m := by norm_cast
      rw [hcastN] at h1
      have hprod_le :
          (∏ j : Fin k, (dBox m r j) ^ (fourierL1Dim1D (ν j) - ε)) ≤
            ((2 : ℝ) ^ (k - 1)) ^ (κ₀ - ε) *
              (ψ' (2 ^ m) ^ (κ₀ - ε) * ((2 : ℝ) ^ m) ^ (-(k : ℝ) * (κ₀ - ε))) := by
        calc ∏ j : Fin k, (dBox m r j) ^ (fourierL1Dim1D (ν j) - ε)
            ≤ ∏ j : Fin k, (dBox m r j) ^ (κ₀ - ε) := by
              refine Finset.prod_le_prod₀
                (fun j _ ↦ Real.rpow_nonneg (hdBox_pos m r j).le _) (fun j _ ↦ ?_)
              exact Real.rpow_le_rpow_of_exponent_ge (hdBox_pos m r j)
                ((hdBox_half m hm r hr j).trans (by norm_num)) (by linarith [hκ₀_le_each j])
          _ = (∏ j : Fin k, dBox m r j) ^ (κ₀ - ε) :=
              (prod_rpow_eq_rpow_prod' Finset.univ (dBox m r)
                (fun j _ ↦ (hdBox_pos m r j).le) _).symm
          _ = ((2 : ℝ) ^ (k - 1) * ψ' (2 ^ m) / ((2 : ℝ) ^ m) ^ k) ^ (κ₀ - ε) := by
              rw [hdBox_prod]
          _ = ((2 : ℝ) ^ (k - 1)) ^ (κ₀ - ε) *
                (ψ' (2 ^ m) ^ (κ₀ - ε) * ((2 : ℝ) ^ m) ^ (-(k : ℝ) * (κ₀ - ε))) := by
              rw [div_eq_mul_inv, Real.mul_rpow (mul_nonneg (by positivity) (hψ'_pos _).le)
                (by positivity), Real.mul_rpow (by positivity) (hψ'_pos _).le,
                Real.inv_rpow (by positivity), ← Real.rpow_neg (by positivity),
                ← Real.rpow_natCast ((2 : ℝ) ^ m) k, ← Real.rpow_mul hN_pos.le]
              ring_nf
      have hrewrite :
          ((2 : ℝ) ^ m) ^ ((k : ℝ) + ε) *
            (ψ' (2 ^ m) ^ (κ₀ - ε) * ((2 : ℝ) ^ m) ^ (-(k : ℝ) * (κ₀ - ε))) =
          ((2 : ℝ) ^ m * ψ' (2 ^ m)) *
            (((2 : ℝ) ^ m) ^ ((k : ℝ) * p - 1 + ε) * ψ' (2 ^ m) ^ (-p)) := by
        have hN_id : ((2 : ℝ) ^ m) ^ ((k : ℝ) + ε) * ((2 : ℝ) ^ m) ^ (-(k : ℝ) * (κ₀ - ε)) =
            (2 : ℝ) ^ m * ((2 : ℝ) ^ m) ^ ((k : ℝ) * p - 1 + ε) := by
          calc ((2 : ℝ) ^ m) ^ ((k : ℝ) + ε) * ((2 : ℝ) ^ m) ^ (-(k : ℝ) * (κ₀ - ε))
              = ((2 : ℝ) ^ m) ^ (((k : ℝ) + ε) + -(k : ℝ) * (κ₀ - ε)) :=
                (Real.rpow_add hN_pos _ _).symm
            _ = ((2 : ℝ) ^ m) ^ (1 + ((k : ℝ) * p - 1 + ε)) := by
                congr 1; dsimp only [p]; ring
            _ = ((2 : ℝ) ^ m) ^ (1 : ℝ) * ((2 : ℝ) ^ m) ^ ((k : ℝ) * p - 1 + ε) :=
                Real.rpow_add hN_pos _ _
            _ = (2 : ℝ) ^ m * ((2 : ℝ) ^ m) ^ ((k : ℝ) * p - 1 + ε) := by rw [Real.rpow_one]
        have hψ_id : ψ' (2 ^ m) ^ (κ₀ - ε) = ψ' (2 ^ m) * ψ' (2 ^ m) ^ (-p) := by
          calc ψ' (2 ^ m) ^ (κ₀ - ε)
              = ψ' (2 ^ m) ^ (1 + -p) := by congr 1; dsimp only [p]; ring
            _ = ψ' (2 ^ m) ^ (1 : ℝ) * ψ' (2 ^ m) ^ (-p) := Real.rpow_add (hψ'_pos _) _ _
            _ = ψ' (2 ^ m) * ψ' (2 ^ m) ^ (-p) := by rw [Real.rpow_one]
        calc ((2 : ℝ) ^ m) ^ ((k : ℝ) + ε) *
              (ψ' (2 ^ m) ^ (κ₀ - ε) * ((2 : ℝ) ^ m) ^ (-(k : ℝ) * (κ₀ - ε)))
            = (((2 : ℝ) ^ m) ^ ((k : ℝ) + ε) * ((2 : ℝ) ^ m) ^ (-(k : ℝ) * (κ₀ - ε))) *
                ψ' (2 ^ m) ^ (κ₀ - ε) := by ring
          _ = ((2 : ℝ) ^ m * ((2 : ℝ) ^ m) ^ ((k : ℝ) * p - 1 + ε)) *
                (ψ' (2 ^ m) * ψ' (2 ^ m) ^ (-p)) := by rw [hN_id, hψ_id]
          _ = ((2 : ℝ) ^ m * ψ' (2 ^ m)) *
                (((2 : ℝ) ^ m) ^ ((k : ℝ) * p - 1 + ε) * ψ' (2 ^ m) ^ (-p)) := by ring
      have hfac_le : ((2 : ℝ) ^ m) ^ ((k : ℝ) * p - 1 + ε) * ψ' (2 ^ m) ^ (-p) ≤ C₁ := by
        calc ((2 : ℝ) ^ m) ^ ((k : ℝ) * p - 1 + ε) * ψ' (2 ^ m) ^ (-p)
            ≤ ((2 : ℝ) ^ m) ^ ((k : ℝ) * p - 1 + ε) *
                (((2 : ℝ) ^ m) ^ p * Real.log ((2 : ℝ) ^ m) ^ (((k : ℝ) + 1) * p)) :=
              mul_le_mul_of_nonneg_left hψ_negp (Real.rpow_nonneg hN_pos.le _)
          _ = ((2 : ℝ) ^ m) ^ (-δ) * Real.log ((2 : ℝ) ^ m) ^ (((k : ℝ) + 1) * p) := by
              rw [← mul_assoc, ← Real.rpow_add hN_pos, hN_exp]
          _ ≤ C₁ := rpow_neg_mul_log_rpow_le hN1 hδ_pos (by positivity)
      calc |dyadicETPErrorSubset μ ballBump y (dBox m r) S|
          ≤ Cetp * ((2 : ℝ) ^ m) ^ ((k : ℝ) + ε) *
              ∏ j : Fin k, (dBox m r j) ^ (fourierL1Dim1D (ν j) - ε) := h1
        _ ≤ Cetp * ((2 : ℝ) ^ m) ^ ((k : ℝ) + ε) *
              (((2 : ℝ) ^ (k - 1)) ^ (κ₀ - ε) *
                (ψ' (2 ^ m) ^ (κ₀ - ε) * ((2 : ℝ) ^ m) ^ (-(k : ℝ) * (κ₀ - ε)))) := by gcongr
        _ = Cetp * ((2 : ℝ) ^ (k - 1)) ^ (κ₀ - ε) *
              (((2 : ℝ) ^ m) ^ ((k : ℝ) + ε) *
                (ψ' (2 ^ m) ^ (κ₀ - ε) * ((2 : ℝ) ^ m) ^ (-(k : ℝ) * (κ₀ - ε)))) := by ring
        _ = Cetp * ((2 : ℝ) ^ (k - 1)) ^ (κ₀ - ε) *
              (((2 : ℝ) ^ m * ψ' (2 ^ m)) *
                (((2 : ℝ) ^ m) ^ ((k : ℝ) * p - 1 + ε) * ψ' (2 ^ m) ^ (-p))) := by rw [hrewrite]
        _ ≤ Cetp * ((2 : ℝ) ^ (k - 1)) ^ (κ₀ - ε) * (((2 : ℝ) ^ m * ψ' (2 ^ m)) * C₁) := by
            have hnn : 0 ≤ (2 : ℝ) ^ m * ψ' (2 ^ m) := mul_nonneg (by positivity) (hψ'_pos _).le
            gcongr
        _ = Cetp * ((2 : ℝ) ^ (k - 1)) ^ (κ₀ - ε) * C₁ * ((2 : ℝ) ^ m * ψ' (2 ^ m)) := by ring
    have hcard_S : ((simplexFinset (k - 1) (L m)).card : ℝ) ≤
        (k + 4 : ℝ) ^ (k - 1) * (m : ℝ) ^ (k - 1) := by
      have h1 : (simplexFinset (k - 1) (L m)).card ≤ ((k + 4) * m) ^ (k - 1) :=
        (card_simplexFinset_le (k - 1) (L m)).trans (Nat.pow_le_pow_left (hL_linear m hm2) _)
      have h2 : ((simplexFinset (k - 1) (L m)).card : ℝ) ≤ (((k + 4) * m : ℕ) : ℝ) ^ (k - 1) := by
        exact_mod_cast h1
      simpa [mul_pow] using h2
    rw [hswap]
    calc |∑ r ∈ simplexFinset (k - 1) (L m), dyadicETPErrorSubset μ ballBump y (dBox m r) S|
        ≤ ∑ r ∈ simplexFinset (k - 1) (L m), |dyadicETPErrorSubset μ ballBump y (dBox m r) S| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _r ∈ simplexFinset (k - 1) (L m),
            (Cetp * ((2 : ℝ) ^ (k - 1)) ^ (κ₀ - ε) * C₁ * ((2 : ℝ) ^ m * ψ' (2 ^ m))) :=
          Finset.sum_le_sum hbox_bound
      _ = ((simplexFinset (k - 1) (L m)).card : ℝ) *
            (Cetp * ((2 : ℝ) ^ (k - 1)) ^ (κ₀ - ε) * C₁ * ((2 : ℝ) ^ m * ψ' (2 ^ m))) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((k + 4 : ℝ) ^ (k - 1) * (m : ℝ) ^ (k - 1)) *
            (Cetp * ((2 : ℝ) ^ (k - 1)) ^ (κ₀ - ε) * C₁ * ((2 : ℝ) ^ m * ψ' (2 ^ m))) := by
          refine mul_le_mul_of_nonneg_right hcard_S ?_
          exact mul_nonneg (by positivity) (mul_nonneg (by positivity) (hψ'_pos _).le)
      _ = Ctot * ((2 : ℝ) ^ m * (m : ℝ) ^ (k - 1) * ψ' (2 ^ m)) := by dsimp only [Ctot]; ring
  have hzero := measure_limsup_eq_zero_of_ETP μ hμ_supp A f hf_nn hf_int zero_lt_one hf_lower
    hleb hetp
  refine measure_mono_null (fun x hx ↦ ?_) hzero
  rw [Filter.mem_limsup_iff_frequently_mem, Filter.frequently_atTop]
  rw [mem_inhomMultApproxSet, ← Nat.frequently_atTop_iff_infinite, Filter.frequently_atTop] at hx
  intro N
  obtain ⟨n, hnN, hn1, hprod⟩ := hx.2 (N + 1)
  refine ⟨n - 1, by omega, ?_⟩
  rw [show n - 1 + 1 = n by omega]
  exact ⟨hx.1, hprod⟩

end Papers.arxiv_2412_12070
