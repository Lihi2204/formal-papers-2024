module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hung Viet Chu, Steven J. Miller, Joshua M.
   Siktar, "Composite Numbers in an Arithmetic Progression", arXiv:2411.03330 (v1),
   https://arxiv.org/abs/2411.03330. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.Divisor.CompositeSequence.Basic
public import PaperLib.Probability.Exchangeability.AsymptoticDensity
public import Mathlib.Data.Nat.Prime.Basic
public import Papers.arxiv_2411_03330.TelhciridProgression

import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Nat.Prime.Int
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Papers.arxiv_2411_03330.ZeroDensityOfPrimes

/-!
# Refined Questions: Consecutive Composites, Density 1, and Prime Runs

This module formalizes all mathematical results in Section 3 (`Sec: refined`, "Asking more
refined questions") of Hung Viet Chu, Steven J. Miller, and Joshua M. Siktar, *Composite Numbers
in an Arithmetic Progression* (`arXiv:2411.03330v1`):

1. **Arbitrarily long runs of consecutive composites in $a n + b$ (`main.tex:314-316`)**:
   - First proof via Proposition 2.1 (`exists_consecutive_isComposite_of_zeroDensity`): avoiding
     $N$ consecutive composites would force $\liminf_{x \to \infty} \pi(x)/x \ge 1/(a N) > 0$.
   - Second proof via factorials (`exists_consecutive_isComposite_factorial`): for $m$ large
     relative to $a$ and $N$, $N$ consecutive terms of $a n + b$ land inside the composite block
     $S_m = \{m! + 2, m! + 3, \dots, m! + m\}$.
2. **Natural density $1$ of composite terms (`main.tex:318-322`)**:
   For $a \neq 0$ and $b \in \mathbb{Z}$, the set $\{n \in \mathbb{N} \mid \mathrm{Int.IsComposite}
   (a n + b)\}$ has asymptotic density $1$ (`ProbabilityTheory.HasAsymptoticDensity`).
3. **Asymptotic upper bound $a^2$ on prime runs and exact bound $2$ for $2n + 1$
   (`main.tex:343-346`)**:
   - Because $a(a(am + b) + m) + b = (a^2 + 1)(am + b)$ is composite for sufficiently large $m$
     and adjacent witnesses differ by $a^2 + 1$, any run of consecutive primes in $a n + b$ for
     sufficiently large $n$ has length at most $a^2$.
   - This bound is sharp when $a = 1$ ($a^2 = 1$).
   - When $a = 2, b = 1$, $(3, 5, 7)$ at $k \in \{1, 2, 3\}$ is flanked by non-primes $1$ and $9$,
     and for every $k \ge 2$ at least one of $2k + 1, 2k + 3, 2k + 5$ is composite, so the
     asymptotic longest run of primes in $2n + 1$ is $2 < 2^2 = 4$.

## Main declarations

- `Papers.«arxiv-2411.03330».factorial_add_isComposite`: every integer $m! + r$ with $2 \le r \le m$
  is composite (`Nat.IsComposite`).
- `Papers.«arxiv-2411.03330».exists_consecutive_isComposite_factorial` and
  `Papers.«arxiv-2411.03330».exists_consecutive_isComposite_of_zeroDensity`: existence of $N$
  consecutive composite terms in $a n + b$ ($a > 0$) by both the factorial and zero-density
  arguments.
- `Papers.«arxiv-2411.03330».hasAsymptoticDensity_isComposite_linear`: asymptotic natural density
  $1$ of $\{n \in \mathbb{N} \mid \mathrm{Int.IsComposite}(a n + b)\}$ for $a \neq 0$.
- `Papers.«arxiv-2411.03330».eventually_no_prime_run_gt_sq`: asymptotic upper bound $a^2$ on
  consecutive prime runs in $a n + b$ ($a \ge 1$).
- `Papers.«arxiv-2411.03330».infinite_prime_run_one_of_one`: sharpness of $a^2 = 1$ when $a = 1$.
- `Papers.«arxiv-2411.03330».prime_run_two_mul_add_one_initial` and
  `Papers.«arxiv-2411.03330».no_three_consecutive_primes_two_mul_add_one`: exact run analysis
  for $2n + 1$.

## Source correspondence

- `main.tex` (Section 3, `Sec: refined`, lines 310–346).
-/

public section

open Filter Finset ProbabilityTheory
open scoped Topology Nat

namespace Papers.arxiv_2411_03330

/-! ### 1. Arbitrarily Long Runs of Consecutive Composites -/

private lemma nat_isComposite_of_dvd_of_lt {c x : ℕ} (hc : 1 < c) (hcx : c < x) (hdvd : c ∣ x) :
    1 < x ∧ ¬ x.Prime := by
  refine ⟨by omega, fun hp ↦ ?_⟩
  rcases hp.eq_one_or_self_of_dvd c hdvd with h | h <;> omega

/-- For every $m \ge 2$ and every $2 \le r \le m$, the integer $m! + r$ is composite. -/
theorem factorial_add_isComposite {m r : ℕ} (hr2 : 2 ≤ r) (hrm : r ≤ m) :
    1 < m ! + r ∧ ¬ (m ! + r).Prime := by
  have hr_dvd_fact : r ∣ m ! := Nat.dvd_factorial (by omega) hrm
  have hr_dvd : r ∣ m ! + r := dvd_add hr_dvd_fact dvd_rfl
  have hr_lt : r < m ! + r := by
    have : 0 < m ! := Nat.factorial_pos m
    omega
  exact nat_isComposite_of_dvd_of_lt (by omega) hr_lt hr_dvd

/-- **Section 3 (`main.tex:316`, elementary factorial proof)**: For any positive integer $a > 0$,
$N \in \mathbb{N}$, and any $b \in \mathbb{Z}$, there exists $n_0 \in \mathbb{N}$ such that
$a(n_0 + j) + b$ is a positive composite integer for all $0 \le j < N$. -/
theorem exists_consecutive_isComposite_factorial {a : ℤ} (ha : 0 < a) (b : ℤ) (N : ℕ) :
    ∃ n₀ : ℕ, ∀ j : ℕ, j < N → Int.IsComposite (a * ((n₀ + j : ℕ) : ℤ) + b) := by
  let aNat : ℕ := a.toNat
  have haNat : (aNat : ℤ) = a := Int.toNat_of_nonneg ha.le
  let m : ℕ := aNat * N + b.natAbs + 3
  let target : ℤ := ((m ! + 2 : ℕ) : ℤ) - b
  have htarget_pos : 0 < target := by
    dsimp [target]
    have hm_gt : (b.natAbs : ℤ) < (m ! : ℤ) := by
      have h1 : b.natAbs < m := by dsimp [m]; omega
      have h2 : m ≤ m ! := Nat.self_le_factorial m
      exact_mod_cast (lt_of_lt_of_le h1 h2)
    have hb_le : b ≤ (b.natAbs : ℤ) := Int.le_natAbs
    linarith
  let n₀ : ℕ := (target / a + 1).toNat
  have hn₀_val : (n₀ : ℤ) = target / a + 1 := by
    dsimp [n₀]
    exact Int.toNat_of_nonneg (by positivity)
  have hlow : ((m ! + 2 : ℕ) : ℤ) ≤ a * (n₀ : ℤ) + b := by
    have hdiv : target - a < a * (target / a) := by
      have hmod := Int.emod_lt_of_pos target ha
      have heq := Int.mul_ediv_add_emod target a
      linarith
    rw [hn₀_val]
    dsimp [target] at hdiv ⊢
    linarith
  have hhigh : a * (n₀ : ℤ) + b ≤ ((m ! + 2 : ℕ) : ℤ) + a := by
    have hdiv : a * (target / a) ≤ target := by
      have hmod := Int.emod_nonneg target ha.ne'
      have heq := Int.mul_ediv_add_emod target a
      linarith
    rw [hn₀_val]
    dsimp [target] at hdiv ⊢
    linarith
  refine ⟨n₀, fun j hj ↦ ?_⟩
  have hj0 : (0 : ℤ) ≤ (j : ℤ) := Nat.cast_nonneg j
  have hterm_lo : ((m ! + 2 : ℕ) : ℤ) ≤ a * ((n₀ + j : ℕ) : ℤ) + b := by
    push_cast at hlow ⊢
    rw [mul_add]
    have hmul : 0 ≤ a * (j : ℤ) := mul_nonneg ha.le hj0
    linarith
  have hterm_hi : a * ((n₀ + j : ℕ) : ℤ) + b ≤ ((m ! + m : ℕ) : ℤ) := by
    push_cast at hhigh ⊢
    rw [mul_add]
    have hj_le : (j : ℤ) + 1 ≤ (N : ℤ) := by exact_mod_cast hj
    have haN : a * ((j : ℤ) + 1) ≤ (aNat : ℤ) * (N : ℤ) := by
      rw [haNat]
      exact mul_le_mul_of_nonneg_left hj_le ha.le
    have hm_ge : (2 + aNat * N : ℕ) ≤ m := by dsimp [m]; omega
    have hm_ge_z : 2 + (aNat : ℤ) * (N : ℤ) ≤ (m : ℤ) := by
      exact_mod_cast hm_ge
    linarith
  let t : ℕ := (a * ((n₀ + j : ℕ) : ℤ) + b).toNat
  have ht_eq : (t : ℤ) = a * ((n₀ + j : ℕ) : ℤ) + b :=
    Int.toNat_of_nonneg (by linarith)
  have ht_lo : m ! + 2 ≤ t := Nat.cast_le.mp (ht_eq ▸ hterm_lo)
  have ht_hi : t ≤ m ! + m := Nat.cast_le.mp (ht_eq ▸ hterm_hi)
  rw [← ht_eq, Int.isComposite_natCast_iff]
  have hr_eq : t = m ! + (t - m !) := by omega
  rw [hr_eq]
  exact factorial_add_isComposite (by omega) (by omega)

/-- **Section 3 (`main.tex:314`, zero-density proof)**: If there were no $N$ consecutive
composites in $a n + b$ ($a > 0$), then at least one prime would appear in every block of $N$
consecutive terms, forcing $\liminf \pi(x)/x \ge 1/(a N) > 0$ and contradicting Proposition 2.1. -/
theorem exists_consecutive_isComposite_of_zeroDensity {a : ℤ} (ha : 0 < a) (b : ℤ)
    {N : ℕ} (hN : 1 ≤ N) :
    ∃ n₀ : ℕ, ∀ j : ℕ, j < N → Int.IsComposite (a * ((n₀ + j : ℕ) : ℤ) + b) := by
  by_contra hno
  push Not at hno
  let K : ℕ := b.natAbs + 3
  have hblock : ∀ m : ℕ, ∃ j < N, ((a * ((K + m * N + j : ℕ) : ℤ) + b).toNat).Prime := by
    intro m
    obtain ⟨j, hj, hnc⟩ := hno (K + m * N)
    refine ⟨j, hj, ?_⟩
    have hgt1 : 1 < a * ((K + m * N + j : ℕ) : ℤ) + b := by
      have hb_ge : -(b.natAbs : ℤ) ≤ b := by
        have h := neg_abs_le b
        rwa [← Int.natCast_natAbs] at h
      have hk_ge : (b.natAbs : ℤ) + 3 ≤ ((K + m * N + j : ℕ) : ℤ) := by
        have : b.natAbs + 3 ≤ K + m * N + j := by dsimp [K]; omega
        exact_mod_cast this
      nlinarith
    have hp_int : Prime (a * ((K + m * N + j : ℕ) : ℤ) + b) := by
      by_contra hnp
      exact hnc ⟨hgt1, hnp⟩
    have hcast : (((a * ((K + m * N + j : ℕ) : ℤ) + b).toNat : ℕ) : ℤ) =
        a * ((K + m * N + j : ℕ) : ℤ) + b :=
      Int.toNat_of_nonneg (by omega)
    rw [← hcast] at hp_int
    exact Nat.prime_iff_prime_int.mpr hp_int
  choose j_of hj_lt hj_prime using hblock
  let A : ℕ := a.toNat
  have hA : (A : ℤ) = a := Int.toNat_of_nonneg ha.le
  have hA_pos : 1 ≤ A := by omega
  let B : ℕ := b.natAbs
  have hcount : ∀ M : ℕ, 1 ≤ M →
      M ≤ Nat.primeCounting (A * (K + M * N) + B) := by
    intro M hM
    let g : ℕ → ℕ := fun m ↦ (a * ((K + m * N + j_of m : ℕ) : ℤ) + b).toNat
    have hinj : Set.InjOn g (range M : Finset ℕ) := by
      intro m₁ hm₁ m₂ hm₂ heq
      have hp1 : 0 ≤ a * ((K + m₁ * N + j_of m₁ : ℕ) : ℤ) + b := by
        by_contra hneg
        push Not at hneg
        have h0 := Int.toNat_of_nonpos hneg.le
        have hpos := (hj_prime m₁).pos
        omega
      have hp2 : 0 ≤ a * ((K + m₂ * N + j_of m₂ : ℕ) : ℤ) + b := by
        by_contra hneg
        push Not at hneg
        have h0 := Int.toNat_of_nonpos hneg.le
        have hpos := (hj_prime m₂).pos
        omega
      have heq_z : (g m₁ : ℤ) = (g m₂ : ℤ) := Nat.cast_inj.mpr heq
      dsimp [g] at heq_z
      push_cast at hp1 hp2
      rw [Int.toNat_of_nonneg hp1, Int.toNat_of_nonneg hp2] at heq_z
      have hidx : K + m₁ * N + j_of m₁ = K + m₂ * N + j_of m₂ := by
        have hmul : a * ((K + m₁ * N + j_of m₁ : ℕ) : ℤ) =
            a * ((K + m₂ * N + j_of m₂ : ℕ) : ℤ) := by
          push_cast
          linarith
        exact Nat.cast_inj.mp (mul_left_cancel₀ ha.ne' hmul)
      have hj1 := hj_lt m₁
      have hj2 := hj_lt m₂
      nlinarith
    have himg : (range M).image g ⊆ Nat.primesLE (A * (K + M * N) + B) := by
      intro p hp
      rcases Finset.mem_image.mp hp with ⟨m, hm, rfl⟩
      rw [Nat.mem_primesLE]
      refine ⟨?_, hj_prime m⟩
      have hm_lt : m < M := Finset.mem_range.mp hm
      have hp_nonneg : 0 ≤ a * ((K + m * N + j_of m : ℕ) : ℤ) + b := by
        by_contra hneg
        push Not at hneg
        have h0 := Int.toNat_of_nonpos hneg.le
        have hpos := (hj_prime m).pos
        omega
      have hle_z : (g m : ℤ) ≤ ((A * (K + M * N) + B : ℕ) : ℤ) := by
        dsimp [g]
        push_cast at hp_nonneg
        rw [Int.toNat_of_nonneg hp_nonneg]
        have hidx_le : K + m * N + j_of m ≤ K + M * N := by
          have hj := hj_lt m
          have : m * N + N ≤ M * N := by
            calc m * N + N = (m + 1) * N := by ring
              _ ≤ M * N := Nat.mul_le_mul_right N (by omega)
          omega
        have hb_le : b ≤ (B : ℤ) := Int.le_natAbs
        have hidx_z : ((K + m * N + j_of m : ℕ) : ℤ) ≤ ((K + M * N : ℕ) : ℤ) :=
          Nat.cast_le.mpr hidx_le
        push_cast at hidx_z ⊢
        rw [hA]
        nlinarith
      exact Nat.cast_le.mp hle_z
    calc M = #(range M) := (Finset.card_range M).symm
      _ = #((range M).image g) := (Finset.card_image_of_injOn hinj).symm
      _ ≤ #(Nat.primesLE (A * (K + M * N) + B)) := Finset.card_le_card himg
      _ = Nat.primeCounting (A * (K + M * N) + B) := Nat.primesLE_card_eq_primeCounting _
  have htend_sub :
      Tendsto (fun M : ℕ ↦ (Nat.primeCounting (A * (K + M * N) + B) : ℝ) /
        ((A * (K + M * N) + B : ℕ) : ℝ)) atTop (𝓝 0) := by
    have hmul : Tendsto (fun M : ℕ ↦ A * (K + M * N) + B) atTop atTop := by
      rw [tendsto_atTop_atTop]
      intro b0
      have hAN : 1 ≤ A * N := Nat.mul_pos hA_pos hN
      refine ⟨b0, fun m hm ↦ by nlinarith⟩
    exact tendsto_primeCounting_div_nat_atTop.comp hmul
  have hev_ge :
      ∀ᶠ M : ℕ in atTop,
        (1 : ℝ) / (2 * (A : ℝ) * (N : ℝ)) ≤
          (Nat.primeCounting (A * (K + M * N) + B) : ℝ) /
            ((A * (K + M * N) + B : ℕ) : ℝ) := by
    filter_upwards [eventually_ge_atTop (K + B + 1)] with M hM
    have hM1 : 1 ≤ M := by omega
    have hnum : (M : ℝ) ≤ (Nat.primeCounting (A * (K + M * N) + B) : ℝ) :=
      Nat.cast_le.mpr (hcount M hM1)
    have hden_pos : (0 : ℝ) < ((A * (K + M * N) + B : ℕ) : ℝ) := by positivity
    have hden_le : ((A * (K + M * N) + B : ℕ) : ℝ) ≤ 2 * (A : ℝ) * (N : ℝ) * (M : ℝ) := by
      have hnat : A * (K + M * N) + B ≤ 2 * A * N * M := by
        have h1 : K + B ≤ M * N := by nlinarith
        nlinarith
      have hcast : ((A * (K + M * N) + B : ℕ) : ℝ) ≤ ((2 * A * N * M : ℕ) : ℝ) :=
        Nat.cast_le.mpr hnat
      push_cast at hcast ⊢
      linarith
    have hA_pos_r : (0 : ℝ) < (A : ℝ) := by exact_mod_cast hA_pos
    have hN_pos_r : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
    have hM_pos_r : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM1
    calc (1 : ℝ) / (2 * (A : ℝ) * (N : ℝ))
        = (M : ℝ) / (2 * (A : ℝ) * (N : ℝ) * (M : ℝ)) := by
          field_simp [hA_pos_r.ne', hN_pos_r.ne', hM_pos_r.ne']
      _ ≤ (M : ℝ) / ((A * (K + M * N) + B : ℕ) : ℝ) :=
          div_le_div_of_nonneg_left (Nat.cast_nonneg _) hden_pos hden_le
      _ ≤ (Nat.primeCounting (A * (K + M * N) + B) : ℝ) /
            ((A * (K + M * N) + B : ℕ) : ℝ) :=
          div_le_div_of_nonneg_right hnum hden_pos.le
  have hlim_ge : (1 : ℝ) / (2 * (A : ℝ) * (N : ℝ)) ≤ 0 :=
    ge_of_tendsto htend_sub hev_ge
  have hpos : (0 : ℝ) < 1 / (2 * (A : ℝ) * (N : ℝ)) := by positivity
  linarith

/-! ### 2. Natural Density 1 of Composite Indices in $a n + b$ -/

/-- **Section 3 (`main.tex:318-322`, magnitude version for all $a \neq 0$)**: For any integers
$a \neq 0$ and $b$, the set of natural numbers $n$ for which $|a n + b|$ is composite has
asymptotic natural density $1$. -/
theorem hasAsymptoticDensity_natAbs_isComposite_linear {a : ℤ} (ha : a ≠ 0) (b : ℤ) :
    HasAsymptoticDensity
      {n : ℕ | 1 < (a * (n : ℤ) + b).natAbs ∧ ¬ (a * (n : ℤ) + b).natAbs.Prime} 1 := by
  classical
  let S : Set ℕ :=
    {n : ℕ | 1 < (a * (n : ℤ) + b).natAbs ∧ ¬ (a * (n : ℤ) + b).natAbs.Prime}
  let A : ℕ := a.natAbs
  have hA_pos : 1 ≤ A := Int.natAbs_pos.mpr ha
  let B : ℕ := b.natAbs
  let K : ℕ := B + 2
  have hnoncomp_bound : ∀ M : ℕ, 1 ≤ M →
      natInitialCount Sᶜ M ≤ K + Nat.primeCounting (A * M + B) := by
    intro M hM
    rw [natInitialCount_eq_card_filter]
    let bad : Finset ℕ := (range M).filter (fun n ↦ n ∈ Sᶜ)
    have hsplit : bad ⊆ range K ∪ (Ico K M).filter (fun n ↦ n ∈ Sᶜ) := by
      intro n hn
      rcases Finset.mem_filter.mp hn with ⟨hnM, hnSc⟩
      simp only [Finset.mem_union, Finset.mem_range, Finset.mem_filter, Finset.mem_Ico]
      by_cases hnK : n < K
      · exact Or.inl hnK
      · exact Or.inr ⟨⟨by omega, Finset.mem_range.mp hnM⟩, hnSc⟩
    let g : ℕ → ℕ := fun n ↦ (a * (n : ℤ) + b).natAbs
    have hinj : Set.InjOn g ((Ico K M).filter (fun n ↦ n ∈ Sᶜ) : Finset ℕ) := by
      intro n₁ hn₁ n₂ hn₂ heq
      dsimp [g] at heq
      have heq_z : ((a * (n₁ : ℤ) + b).natAbs : ℤ) = ((a * (n₂ : ℤ) + b).natAbs : ℤ) :=
        congrArg Nat.cast heq
      have habs_eq : |a * (n₁ : ℤ) + b| = |a * (n₂ : ℤ) + b| := by
        rw [← Int.natCast_natAbs, ← Int.natCast_natAbs]
        exact heq_z
      rcases abs_eq_abs.mp habs_eq with hpos | hneg
      · exact Nat.cast_inj.mp (mul_left_cancel₀ ha (by linarith))
      · exfalso
        have hn₁K : K ≤ n₁ := (Finset.mem_Ico.mp (Finset.mem_filter.mp hn₁).1).1
        have hn₂K : K ≤ n₂ := (Finset.mem_Ico.mp (Finset.mem_filter.mp hn₂).1).1
        have hsum : a * ((n₁ : ℤ) + (n₂ : ℤ)) = -2 * b := by linarith
        have hsum_nonneg : 0 ≤ (n₁ : ℤ) + (n₂ : ℤ) :=
          add_nonneg (Nat.cast_nonneg n₁) (Nat.cast_nonneg n₂)
        have habs_lhs : |a * ((n₁ : ℤ) + (n₂ : ℤ))| = |a| * ((n₁ : ℤ) + (n₂ : ℤ)) := by
          rw [abs_mul, abs_of_nonneg hsum_nonneg]
        have habs_rhs : |-2 * b| = 2 * (B : ℤ) := by
          rw [abs_mul]
          have h2 : |(-2 : ℤ)| = 2 := by decide
          have hb : |b| = (B : ℤ) := (Int.natCast_natAbs b).symm
          rw [h2, hb]
        have h1 : |a * ((n₁ : ℤ) + (n₂ : ℤ))| = |-2 * b| := congrArg abs hsum
        rw [habs_lhs, habs_rhs] at h1
        have ha1 : 1 ≤ |a| := Int.one_le_abs ha
        have hle1 : (n₁ : ℤ) + (n₂ : ℤ) ≤ |a| * ((n₁ : ℤ) + (n₂ : ℤ)) :=
          le_mul_of_one_le_left hsum_nonneg ha1
        have hsum_ge : 2 * (B : ℤ) + 4 ≤ (n₁ : ℤ) + (n₂ : ℤ) := by
          have : 2 * B + 4 ≤ n₁ + n₂ := by dsimp [K] at hn₁K hn₂K; omega
          exact_mod_cast this
        linarith
    have himg : ((Ico K M).filter (fun n ↦ n ∈ Sᶜ)).image g ⊆ Nat.primesLE (A * M + B) := by
      intro p hp
      rcases Finset.mem_image.mp hp with ⟨n, hn, rfl⟩
      rcases Finset.mem_filter.mp hn with ⟨hnIco, hnSc⟩
      rcases Finset.mem_Ico.mp hnIco with ⟨hKn, hnM⟩
      rw [Nat.mem_primesLE]
      have habs_gt1 : 1 < |a * (n : ℤ) + b| := by
        have ha1 : 1 ≤ |a| := Int.one_le_abs ha
        have hn_ge : (B : ℤ) + 2 ≤ (n : ℤ) := by exact_mod_cast hKn
        have h1 : (B : ℤ) + 2 ≤ |a| * (n : ℤ) := by nlinarith
        have h2 : |a| * (n : ℤ) = |a * (n : ℤ)| := by
          rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg (α := ℤ) n)]
        have h3 : |a * (n : ℤ)| - |b| ≤ |a * (n : ℤ) + b| := by
          simpa [sub_neg_eq_add] using abs_sub_abs_le_abs_sub (a * (n : ℤ)) (-b)
        have hb : |b| = (B : ℤ) := (Int.natCast_natAbs b).symm
        linarith
      refine ⟨?_, ?_⟩
      · have hle_z : (g n : ℤ) ≤ ((A * M + B : ℕ) : ℤ) := by
          dsimp [g]
          rw [Int.natCast_natAbs]
          have ha_eq : |a| = (A : ℤ) := (Int.natCast_natAbs a).symm
          have hb_eq : |b| = (B : ℤ) := (Int.natCast_natAbs b).symm
          have hnM_z : (n : ℤ) ≤ (M : ℤ) := Nat.cast_le.mpr hnM.le
          calc |a * (n : ℤ) + b| ≤ |a * (n : ℤ)| + |b| := abs_add_le _ _
            _ = |a| * (n : ℤ) + |b| := by
                rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg (α := ℤ) n)]
            _ ≤ ((A * M + B : ℕ) : ℤ) := by
                push_cast
                rw [← ha_eq, ← hb_eq]
                nlinarith [abs_nonneg a]
        exact Nat.cast_le.mp hle_z
      · by_contra hnp
        apply hnSc
        change 1 < g n ∧ ¬ (g n).Prime
        refine ⟨?_, hnp⟩
        have : (1 : ℤ) < (g n : ℤ) := by
          dsimp [g]
          rw [Int.natCast_natAbs]
          exact habs_gt1
        exact Nat.cast_lt.mp this
    have hcard_ico :
        #((Ico K M).filter (fun n ↦ n ∈ Sᶜ)) ≤ Nat.primeCounting (A * M + B) := by
      calc #((Ico K M).filter (fun n ↦ n ∈ Sᶜ))
          = #(((Ico K M).filter (fun n ↦ n ∈ Sᶜ)).image g) :=
              (Finset.card_image_of_injOn hinj).symm
        _ ≤ #(Nat.primesLE (A * M + B)) := Finset.card_le_card himg
        _ = Nat.primeCounting (A * M + B) := Nat.primesLE_card_eq_primeCounting _
    calc #bad ≤ #(range K ∪ (Ico K M).filter (fun n ↦ n ∈ Sᶜ)) := Finset.card_le_card hsplit
      _ ≤ #(range K) + #((Ico K M).filter (fun n ↦ n ∈ Sᶜ)) := Finset.card_union_le _ _
      _ = K + #((Ico K M).filter (fun n ↦ n ∈ Sᶜ)) := by rw [Finset.card_range]
      _ ≤ K + Nat.primeCounting (A * M + B) := Nat.add_le_add_left hcard_ico K
  have hcompl_zero : HasAsymptoticDensity Sᶜ 0 := by
    let upper : ℕ → ℝ := fun M ↦
      (K : ℝ) / (M : ℝ) +
        ((A * M + B : ℕ) : ℝ) / (M : ℝ) *
          ((Nat.primeCounting (A * M + B) : ℝ) / ((A * M + B : ℕ) : ℝ))
    have hupper_tendsto : Tendsto upper atTop (𝓝 0) := by
      have ht1 : Tendsto (fun M : ℕ ↦ (K : ℝ) / (M : ℝ)) atTop (𝓝 0) :=
        tendsto_const_div_atTop_nhds_zero_nat (K : ℝ)
      have ht_ratio : Tendsto (fun M : ℕ ↦ ((A * M + B : ℕ) : ℝ) / (M : ℝ)) atTop (𝓝 (A : ℝ)) := by
        have hcongr :
            (fun M : ℕ ↦ (A : ℝ) + (B : ℝ) / (M : ℝ)) =ᶠ[atTop]
              (fun M : ℕ ↦ ((A * M + B : ℕ) : ℝ) / (M : ℝ)) := by
          filter_upwards [eventually_ne_atTop 0] with M hM
          have hMr : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM
          push_cast
          field_simp [hMr]
        refine Tendsto.congr' hcongr ?_
        simpa using tendsto_const_nhds.add (tendsto_const_div_atTop_nhds_zero_nat (B : ℝ))
      have ht_pi :
          Tendsto
            (fun M : ℕ ↦ (Nat.primeCounting (A * M + B) : ℝ) / ((A * M + B : ℕ) : ℝ))
            atTop (𝓝 0) := by
        have hmul : Tendsto (fun M : ℕ ↦ A * M + B) atTop atTop := by
          rw [tendsto_atTop_atTop]
          intro b0
          refine ⟨b0, fun m hm ↦ by nlinarith⟩
        exact tendsto_primeCounting_div_nat_atTop.comp hmul
      have ht2 :
          Tendsto
            (fun M : ℕ ↦
              ((A * M + B : ℕ) : ℝ) / (M : ℝ) *
                ((Nat.primeCounting (A * M + B) : ℝ) / ((A * M + B : ℕ) : ℝ)))
            atTop (𝓝 0) := by
        simpa using ht_ratio.mul ht_pi
      simpa [upper] using ht1.add ht2
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper_tendsto ?_ ?_
    · exact Eventually.of_forall (natInitialDensity_nonneg Sᶜ)
    · filter_upwards [eventually_ge_atTop 1] with M hM
      have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
      have hden_ne : ((A * M + B : ℕ) : ℝ) ≠ 0 := by positivity
      calc natInitialDensity Sᶜ M
          = (natInitialCount Sᶜ M : ℝ) / (M : ℝ) := rfl
        _ ≤ ((K + Nat.primeCounting (A * M + B) : ℕ) : ℝ) / (M : ℝ) :=
            div_le_div_of_nonneg_right (Nat.cast_le.mpr (hnoncomp_bound M hM)) hM_pos.le
        _ = upper M := by
            dsimp [upper]
            push_cast
            rw [add_div]
            congr 1
            field_simp [hM_pos.ne', hden_ne]
  simpa using hcompl_zero.compl

/-- **Section 3 (`main.tex:318-322`)**: For any positive integer $a > 0$ and any $b \in \mathbb{Z}$,
the set of natural numbers $n$ for which $a n + b$ is a positive composite integer has
asymptotic natural density $1$. -/
theorem hasAsymptoticDensity_isComposite_linear {a : ℤ} (ha : 0 < a) (b : ℤ) :
    HasAsymptoticDensity {n : ℕ | Int.IsComposite (a * (n : ℤ) + b)} 1 := by
  classical
  have ha_ne : a ≠ 0 := ha.ne'
  let S₁ : Set ℕ := {n : ℕ | Int.IsComposite (a * (n : ℤ) + b)}
  let S₂ : Set ℕ :=
    {n : ℕ | 1 < (a * (n : ℤ) + b).natAbs ∧ ¬ (a * (n : ℤ) + b).natAbs.Prime}
  have hsub : S₁ ⊆ S₂ := by
    intro n hn
    change Int.IsComposite (a * (n : ℤ) + b) at hn
    change 1 < (a * (n : ℤ) + b).natAbs ∧ ¬ (a * (n : ℤ) + b).natAbs.Prime
    rw [← Int.isComposite_natCast_iff, Int.natAbs_of_nonneg hn.pos.le]
    exact hn
  let K : ℕ := b.natAbs + 2
  have hcount_diff : ∀ M : ℕ, natInitialCount S₂ M ≤ natInitialCount S₁ M + K := by
    intro M
    rw [natInitialCount_eq_card_filter, natInitialCount_eq_card_filter]
    have hfin_sub :
        (range M).filter (fun n ↦ n ∈ S₂) ⊆
          (range M).filter (fun n ↦ n ∈ S₁) ∪ range K := by
      intro n hn
      rcases Finset.mem_filter.mp hn with ⟨hnM, hn2⟩
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_range]
      by_cases hnK : n < K
      · exact Or.inr hnK
      · left
        refine ⟨Finset.mem_range.mp hnM, ?_⟩
        change Int.IsComposite (a * (n : ℤ) + b)
        have hnonneg : 0 ≤ a * (n : ℤ) + b := by
          have hb_ge : -(b.natAbs : ℤ) ≤ b := by
            have h := neg_abs_le b
            rwa [← Int.natCast_natAbs] at h
          have hn_ge : (b.natAbs : ℤ) + 2 ≤ (n : ℤ) := by
            have : b.natAbs + 2 ≤ n := by dsimp [K] at hnK; omega
            exact_mod_cast this
          nlinarith
        rw [← Int.ofNat_natAbs_of_nonneg hnonneg, Int.isComposite_natCast_iff]
        exact hn2
    calc #((range M).filter (fun n ↦ n ∈ S₂))
        ≤ #((range M).filter (fun n ↦ n ∈ S₁) ∪ range K) := Finset.card_le_card hfin_sub
      _ ≤ #((range M).filter (fun n ↦ n ∈ S₁)) + #(range K) := Finset.card_union_le _ _
      _ = #((range M).filter (fun n ↦ n ∈ S₁)) + K := by rw [Finset.card_range]
  have hlo : Tendsto (fun M : ℕ ↦ natInitialDensity S₂ M - (K : ℝ) / (M : ℝ)) atTop (𝓝 1) := by
    simpa using (hasAsymptoticDensity_natAbs_isComposite_linear ha_ne b).sub
      (tendsto_const_div_atTop_nhds_zero_nat (K : ℝ))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo
    (hasAsymptoticDensity_natAbs_isComposite_linear ha_ne b) ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with M hM
    have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
    have hcast : (natInitialCount S₂ M : ℝ) ≤ (natInitialCount S₁ M : ℝ) + (K : ℝ) := by
      exact_mod_cast hcount_diff M
    rw [natInitialDensity_def, natInitialDensity_def, sub_le_iff_le_add, ← add_div]
    exact div_le_div_of_nonneg_right hcast hM_pos.le
  · exact Eventually.of_forall (natInitialDensity_mono_set hsub)

/-! ### 3. Asymptotic Upper Bound $a^2$ on Prime Runs and Exact Bound $2$ for $2n + 1$ -/

/-- **Section 3 (`main.tex:343-345`)**: For any integer $a \ge 1$ and $b \in \mathbb{Z}$, there
exists $N_0 \in \mathbb{N}$ such that every block of $a^2 + 1$ consecutive terms starting at
$n_0 \ge N_0$ contains a composite term $a(n_0 + j) + b$ ($0 \le j \le a^2$). Consequently, no
asymptotic run of primes in $a n + b$ can have length strictly greater than $a^2$. -/
theorem eventually_no_prime_run_gt_sq {a : ℤ} (ha : 1 ≤ a) (b : ℤ) :
    ∃ N₀ : ℕ, ∀ n₀ : ℕ, N₀ ≤ n₀ →
      ∃ j : ℕ, j < a.toNat ^ 2 + 1 ∧ Int.IsComposite (a * ((n₀ + j : ℕ) : ℤ) + b) := by
  let aNat : ℕ := a.toNat
  have haNat : (aNat : ℤ) = a := Int.toNat_of_nonneg (by omega)
  let M₀ : ℕ := b.natAbs + 2
  let w : ℕ → ℕ := fun m ↦ (a * (a * (m : ℤ) + b) + (m : ℤ)).toNat
  have hb_ge : -(b.natAbs : ℤ) ≤ b := by
    have h := neg_abs_le b
    rwa [← Int.natCast_natAbs] at h
  have hw_val : ∀ m : ℕ, M₀ ≤ m → (w m : ℤ) = a * (a * (m : ℤ) + b) + (m : ℤ) := by
    intro m hm
    have h1 : 1 < a * (m : ℤ) + b := by
      have hm_ge : (b.natAbs : ℤ) + 2 ≤ (m : ℤ) := by
        have : b.natAbs + 2 ≤ m := by dsimp [M₀] at hm; omega
        exact_mod_cast this
      nlinarith
    exact Int.toNat_of_nonneg (by nlinarith)
  have hw_step : ∀ m : ℕ, M₀ ≤ m → w (m + 1) = w m + (aNat ^ 2 + 1) := by
    intro m hm
    have h1 := hw_val m hm
    have h2 := hw_val (m + 1) (by omega)
    have hdiff : ((w (m + 1) : ℕ) : ℤ) = ((w m + (aNat ^ 2 + 1) : ℕ) : ℤ) := by
      rw [h2]
      push_cast
      rw [h1, haNat]
      ring
    exact Nat.cast_inj.mp hdiff
  have hw_comp : ∀ m : ℕ, M₀ ≤ m → Int.IsComposite (a * ((w m : ℕ) : ℤ) + b) := by
    intro m hm
    rw [hw_val m hm, linear_quad_factor]
    have ha2 : 1 < a ^ 2 + 1 := by nlinarith
    have ham : 1 < a * (m : ℤ) + b := by
      have hm_ge : (b.natAbs : ℤ) + 2 ≤ (m : ℤ) := by
        have : b.natAbs + 2 ≤ m := by dsimp [M₀] at hm; omega
        exact_mod_cast this
      nlinarith
    exact Int.isComposite_of_mul ha2 ham
  refine ⟨w M₀, fun n₀ hn₀ ↦ ?_⟩
  let S : Finset ℕ := (range (n₀ + 1)).filter (fun m ↦ M₀ ≤ m ∧ w m ≤ n₀)
  have hS_ne : S.Nonempty := by
    refine ⟨M₀, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, le_rfl, hn₀⟩⟩
    have hle : M₀ ≤ w M₀ := by
      have h1 := hw_val M₀ le_rfl
      have h2 : (M₀ : ℤ) ≤ (w M₀ : ℤ) := by
        rw [h1]
        have hm_ge : (b.natAbs : ℤ) + 2 ≤ (M₀ : ℤ) := by dsimp [M₀]; push_cast; linarith
        have ham0 : 1 < a * (M₀ : ℤ) + b := by nlinarith
        nlinarith
      exact Nat.cast_le.mp h2
    omega
  let m := S.max' hS_ne
  have hm_mem : m ∈ S := Finset.max'_mem S hS_ne
  rcases Finset.mem_filter.mp hm_mem with ⟨_, hm_M₀, hwm_le⟩
  have hnext_gt : n₀ < w (m + 1) := by
    by_contra hle
    push Not at hle
    have hmem_next : m + 1 ∈ S := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, by omega, hle⟩
      have hle_next : m + 1 ≤ w (m + 1) := by
        have h1 := hw_val (m + 1) (by omega)
        have h2 : ((m + 1 : ℕ) : ℤ) ≤ (w (m + 1) : ℤ) := by
          rw [h1]
          have hm_ge : (b.natAbs : ℤ) + 2 ≤ ((m + 1 : ℕ) : ℤ) := by
            have : b.natAbs + 2 ≤ m + 1 := by dsimp [M₀] at hm_M₀; omega
            exact_mod_cast this
          have ham1 : 1 < a * ((m + 1 : ℕ) : ℤ) + b := by nlinarith
          nlinarith
        exact Nat.cast_le.mp h2
      omega
    have := Finset.le_max' S (m + 1) hmem_next
    omega
  by_cases heq : n₀ = w m
  · refine ⟨0, Nat.succ_pos _, ?_⟩
    simpa [heq] using hw_comp m hm_M₀
  · refine ⟨w (m + 1) - n₀, ?_, ?_⟩
    · have hstep := hw_step m hm_M₀
      dsimp [aNat] at hstep
      omega
    · have hsum : n₀ + (w (m + 1) - n₀) = w (m + 1) := by omega
      rw [hsum]
      exact hw_comp (m + 1) (by omega)

/-- **Section 3 (`main.tex:345`)**: The asymptotic prime-run upper bound $a^2$ is sharp when
$a = 1$ ($a^2 = 1$): for every $b \in \mathbb{Z}$, there are infinitely many $n \in \mathbb{N}$
for which $1 \cdot n + b$ is prime. -/
theorem infinite_prime_run_one_of_one (b : ℤ) :
    {n : ℕ | 0 ≤ 1 * (n : ℤ) + b ∧ ((1 * (n : ℤ) + b).toNat).Prime}.Infinite := by
  rw [Set.infinite_iff_exists_gt]
  intro N
  obtain ⟨p, hp_ge, hp_prime⟩ := Nat.exists_infinite_primes (N + b.natAbs + 2)
  let n : ℕ := ((p : ℤ) - b).toNat
  have hb_le : b ≤ (b.natAbs : ℤ) := Int.le_natAbs
  have hsub_nonneg : 0 ≤ (p : ℤ) - b := by
    have hp_z : (N : ℤ) + (b.natAbs : ℤ) + 2 ≤ (p : ℤ) := by exact_mod_cast hp_ge
    linarith
  have hn_eq : (n : ℤ) = (p : ℤ) - b := Int.toNat_of_nonneg hsub_nonneg
  have hval : 1 * (n : ℤ) + b = (p : ℤ) := by linarith
  refine ⟨n, ⟨?_, ?_⟩, ?_⟩
  · linarith [Nat.cast_nonneg (α := ℤ) p]
  · rw [hval, Int.toNat_natCast]
    exact hp_prime
  · have hn_gt_z : (N : ℤ) < (n : ℤ) := by
      have hp_z : (N : ℤ) + (b.natAbs : ℤ) + 2 ≤ (p : ℤ) := by exact_mod_cast hp_ge
      linarith
    exact Nat.cast_lt.mp hn_gt_z

/-- **Section 3 (`main.tex:345`)**: For $a = 2, b = 1$ ($2n + 1$), the initial indices
$k \in \{1, 2, 3\}$ yield primes $3, 5, 7$, flanked by non-primes $2(0)+1 = 1$ and $2(4)+1 = 9$. -/
theorem prime_run_two_mul_add_one_initial :
    (2 * 1 + 1).Prime ∧ (2 * 2 + 1).Prime ∧ (2 * 3 + 1).Prime ∧
      ¬ (2 * 0 + 1).Prime ∧ ¬ (2 * 4 + 1).Prime := by
  decide

/-- **Section 3 (`main.tex:345`)**: For every $k \ge 2$, at least one of $2k + 1$, $2k + 3$, and
$2k + 5$ is divisible by $3$ and strictly greater than $3$, hence composite; thus no run of
primes in $2n + 1$ starting at $k \ge 2$ can have length $3$ or more. -/
theorem no_three_consecutive_primes_two_mul_add_one {k : ℕ} (hk : 2 ≤ k) :
    (1 < 2 * k + 1 ∧ ¬ (2 * k + 1).Prime) ∨
      (1 < 2 * k + 3 ∧ ¬ (2 * k + 3).Prime) ∨
      (1 < 2 * k + 5 ∧ ¬ (2 * k + 5).Prime) := by
  have hmod : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 := by omega
  rcases hmod with h0 | h1 | h2
  · right; left
    exact nat_isComposite_of_dvd_of_lt (by decide) (by omega)
      (Nat.dvd_of_mod_eq_zero (m := 3) (by omega))
  · left
    exact nat_isComposite_of_dvd_of_lt (by decide) (by omega)
      (Nat.dvd_of_mod_eq_zero (m := 3) (by omega))
  · right; right
    exact nat_isComposite_of_dvd_of_lt (by decide) (by omega)
      (Nat.dvd_of_mod_eq_zero (m := 3) (by omega))

/-- **Section 3 (`main.tex:345`)**: Assuming the Twin Prime Conjecture
(`{p : ℕ | p.Prime ∧ (p + 2).Prime}.Infinite`),
there are infinitely many $k \ge 2$ for which $2k + 1$ and $2k + 3$ are both prime while
$2k - 1$ and $2k + 5$ are not prime, so the asymptotic longest run of primes in $2n + 1$ is
precisely $2 < 2^2 = 4$. -/
theorem infinite_prime_run_two_two_mul_add_one_of_twinPrimeConjecture
    (htwin : {p : ℕ | p.Prime ∧ (p + 2).Prime}.Infinite) :
    {k : ℕ | 2 ≤ k ∧ (2 * k + 1).Prime ∧ (2 * k + 3).Prime ∧
      ¬ (2 * k - 1).Prime ∧ ¬ (2 * k + 5).Prime}.Infinite := by
  rw [Set.infinite_iff_exists_gt]
  intro N
  obtain ⟨p, ⟨hp_prime, hp2_prime⟩, hp_gt⟩ := htwin.exists_gt (2 * N + 7)
  have hp_ge : 2 * N + 7 ≤ p := hp_gt.le
  have hp_odd : p % 2 = 1 := by
    have hne2 : p ≠ 2 := by omega
    obtain ⟨m, rfl⟩ := hp_prime.odd_of_ne_two hne2
    omega
  let k : ℕ := (p - 1) / 2
  have hk_ge3 : 3 ≤ k := by dsimp [k]; omega
  have hp_eq : 2 * k + 1 = p := by dsimp [k]; omega
  have hp2_eq : 2 * k + 3 = p + 2 := by dsimp [k]; omega
  have hnot_three := no_three_consecutive_primes_two_mul_add_one (by omega : 2 ≤ k)
  have hnot_five : ¬ (2 * k + 5).Prime := by
    rw [hp_eq, hp2_eq] at hnot_three
    rcases hnot_three with hc1 | hc2 | hc3
    · exact absurd hp_prime hc1.2
    · exact absurd hp2_prime hc2.2
    · exact hc3.2
  have hnot_prev : ¬ (2 * k - 1).Prime := by
    have hprev3 := no_three_consecutive_primes_two_mul_add_one (show 2 ≤ k - 1 by omega)
    have heq1 : 2 * (k - 1) + 1 = 2 * k - 1 := by omega
    have heq2 : 2 * (k - 1) + 3 = 2 * k + 1 := by omega
    have heq3 : 2 * (k - 1) + 5 = 2 * k + 3 := by omega
    rw [heq1, heq2, heq3, hp_eq, hp2_eq] at hprev3
    rcases hprev3 with hc1 | hc2 | hc3
    · exact hc1.2
    · exact absurd hp_prime hc2.2
    · exact absurd hp2_prime hc3.2
  refine ⟨k, ⟨by omega, hp_eq ▸ hp_prime, hp2_eq ▸ hp2_prime, hnot_prev, hnot_five⟩, ?_⟩
  change N < (p - 1) / 2
  omega

end Papers.arxiv_2411_03330
