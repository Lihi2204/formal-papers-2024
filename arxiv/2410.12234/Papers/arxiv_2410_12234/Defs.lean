module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian Bernert, Tim Browning, Jared
   Duker Lichtman, Joni Teräväinen, "Bounds on the exceptional set in the $abc$ conjecture",
   arXiv:2410.12234, https://arxiv.org/abs/2410.12234. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Finset.Prod
public import Mathlib.RingTheory.Radical.NatInt

import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Core Definitions for Exceptional $abc$ Triples and Monomial Counting

This module defines the counting functions for exceptional $abc$ triples and monomial Diophantine
equations studied in Bernert, Browning, Lichtman, and Teräväinen, *Bounds on the exceptional set
in the $abc$ conjecture* (`arXiv:2410.12234`), together with their basic membership, cardinality,
and dyadic decomposition properties.

## Main declarations

- `Papers.arxiv_2410_12234.abcTripleFinset`, `Papers.arxiv_2410_12234.abcCount`:
  the finset and count $N_\lambda(X)$ of coprime positive integer triples $(a, b, c) \in [1, X]^3$
  with $a + b = c$ and $\mathrm{rad}(a b c) < c^\lambda$.
- `Papers.arxiv_2410_12234.abcStarFinset`, `Papers.arxiv_2410_12234.abcStarCount`:
  the localized finset and count $N_\lambda^*(X)$ with $c \ge X/2$ and
  $\mathrm{rad}(a b c) \ge c^\lambda / 2$.
- `Papers.arxiv_2410_12234.dyadicBox`, `Papers.arxiv_2410_12234.IsPowerOfTwo`:
  dyadic intervals $[A, 2A) \cap \mathbb{N}$ and powers-of-two predicate.
- `Papers.arxiv_2410_12234.monomialFinset`, `Papers.arxiv_2410_12234.monomialCount`:
  the finset and count $B_d(a_0, b_0, c_0, \mathbf{A}, \mathbf{B}, \mathbf{C})$ of coprime
  solutions to $a_0 \prod_{i=1}^d a_i^i + b_0 \prod_{i=1}^d b_i^i = c_0 \prod_{i=1}^d c_i^i$ with
  $a_i \in [A_i, 2 A_i)$, $b_i \in [B_i, 2 B_i)$, $c_i \in [C_i, 2 C_i)$.
- `Papers.arxiv_2410_12234.abcCount_le_dyadic_sup`: dyadic reduction of $N_\lambda(X)$ to
  $N_\mu^*(Y)$ over $2 \le Y \le X$ and $0 < \mu \le \lambda$.
- `Papers.arxiv_2410_12234.one_eight_nine_mem_abcTripleFinset`: non-vacuity witness $(1, 8, 9)$.
-/

@[expose] public section

namespace Papers.arxiv_2410_12234

open UniqueFactorizationMonoid

/-- The finset of coprime positive integer triples $(a, b, c) \in [1, X]^3$ satisfying
$a + b = c$ and $\mathrm{rad}(a b c) < c^\lambda$. -/
noncomputable def abcTripleFinset (lam X : ℝ) : Finset (ℕ × ℕ × ℕ) :=
  (Finset.Icc 1 ⌊X⌋₊ ×ˢ (Finset.Icc 1 ⌊X⌋₊ ×ˢ Finset.Icc 1 ⌊X⌋₊)).filter
    fun p ↦ p.1 + p.2.1 = p.2.2 ∧ Nat.gcd p.1 (Nat.gcd p.2.1 p.2.2) = 1 ∧
      ((radical (p.1 * p.2.1 * p.2.2) : ℕ) : ℝ) < (p.2.2 : ℝ) ^ lam

/-- Definitional equality for `abcTripleFinset`. -/
theorem abcTripleFinset_def (lam X : ℝ) :
    abcTripleFinset lam X =
      (Finset.Icc 1 ⌊X⌋₊ ×ˢ (Finset.Icc 1 ⌊X⌋₊ ×ˢ Finset.Icc 1 ⌊X⌋₊)).filter
        fun p ↦ p.1 + p.2.1 = p.2.2 ∧ Nat.gcd p.1 (Nat.gcd p.2.1 p.2.2) = 1 ∧
          ((radical (p.1 * p.2.1 * p.2.2) : ℕ) : ℝ) < (p.2.2 : ℝ) ^ lam :=
  rfl

/-- Membership characterization for `abcTripleFinset`. -/
@[simp, grind =]
theorem mem_abcTripleFinset_iff {lam X : ℝ} {p : ℕ × ℕ × ℕ} :
    p ∈ abcTripleFinset lam X ↔
      1 ≤ p.1 ∧ (p.1 : ℝ) ≤ X ∧ 1 ≤ p.2.1 ∧ (p.2.1 : ℝ) ≤ X ∧
      1 ≤ p.2.2 ∧ (p.2.2 : ℝ) ≤ X ∧
      p.1 + p.2.1 = p.2.2 ∧ Nat.gcd p.1 (Nat.gcd p.2.1 p.2.2) = 1 ∧
      ((radical (p.1 * p.2.1 * p.2.2) : ℕ) : ℝ) < (p.2.2 : ℝ) ^ lam := by
  rw [abcTripleFinset_def, Finset.mem_filter, Finset.mem_product, Finset.mem_product,
    Finset.mem_Icc, Finset.mem_Icc, Finset.mem_Icc]
  have hle : ∀ n : ℕ, 1 ≤ n → (n ≤ ⌊X⌋₊ ↔ (n : ℝ) ≤ X) := fun n hn ↦ by
    have hX0 : (n ≤ ⌊X⌋₊) → 0 ≤ X := fun h ↦ by
      by_contra! hneg
      have := Nat.floor_eq_zero.mpr (hneg.trans (by norm_num : (0 : ℝ) < 1))
      omega
    exact ⟨fun h ↦ (Nat.le_floor_iff (hX0 h)).mp h,
      fun h ↦ Nat.le_floor h⟩
  constructor
  · rintro ⟨⟨⟨h1, h1x⟩, ⟨h2, h2x⟩, ⟨h3, h3x⟩⟩, rest⟩
    exact ⟨h1, (hle p.1 h1).mp h1x, h2, (hle p.2.1 h2).mp h2x,
      h3, (hle p.2.2 h3).mp h3x, rest⟩
  · rintro ⟨h1, h1x, h2, h2x, h3, h3x, rest⟩
    exact ⟨⟨⟨h1, (hle p.1 h1).mpr h1x⟩, ⟨h2, (hle p.2.1 h2).mpr h2x⟩,
      ⟨h3, (hle p.2.2 h3).mpr h3x⟩⟩, rest⟩

/-- The counting function $N_\lambda(X)$ of exceptional $abc$ triples of exponent $\lambda$
in the box $[1, X]^3$. -/
noncomputable def abcCount (lam X : ℝ) : ℕ :=
  (abcTripleFinset lam X).card

/-- Definitional equality for `abcCount`. -/
theorem abcCount_def (lam X : ℝ) : abcCount lam X = (abcTripleFinset lam X).card :=
  rfl

/-- Monotonicity of `abcTripleFinset` in the exponent $\lambda$. -/
theorem abcTripleFinset_mono_lam {lam₁ lam₂ : ℝ} (hlam : lam₁ ≤ lam₂) (X : ℝ) :
    abcTripleFinset lam₁ X ⊆ abcTripleFinset lam₂ X := by
  intro p hp
  rw [mem_abcTripleFinset_iff] at hp ⊢
  rcases hp with ⟨h1, h1x, h2, h2x, h3, h3x, hadd, hgcd, hrad⟩
  have hc1 : (1 : ℝ) ≤ p.2.2 := by exact_mod_cast h3
  exact ⟨h1, h1x, h2, h2x, h3, h3x, hadd, hgcd,
    hrad.trans_le (Real.rpow_le_rpow_of_exponent_le hc1 hlam)⟩

/-- Monotonicity of `abcCount` in the exponent $\lambda$. -/
theorem abcCount_mono_lam {lam₁ lam₂ : ℝ} (hlam : lam₁ ≤ lam₂) (X : ℝ) :
    abcCount lam₁ X ≤ abcCount lam₂ X :=
  Finset.card_le_card (abcTripleFinset_mono_lam hlam X)

/-- Non-vacuity witness: $(1, 8, 9)$ is an $abc$ triple of exponent $0.9$ in $[1, 9]^3$. -/
theorem one_eight_nine_mem_abcTripleFinset :
    (1, 8, 9) ∈ abcTripleFinset (9 / 10 : ℝ) 9 := by
  rw [mem_abcTripleFinset_iff]
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by decide, ?_⟩
  have hrad : radical (1 * 8 * 9) = 6 := by
    have hpf : (1 * 8 * 9).primeFactors = {2, 3} := by
      ext p
      simp only [Nat.mem_primeFactors, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨hp, hdvd, _⟩
        have h72 : 1 * 8 * 9 = 2 ^ 3 * 3 ^ 2 := by norm_num
        rw [h72] at hdvd
        rcases hp.dvd_mul.mp hdvd with h2 | h3
        · exact Or.inl ((Nat.Prime.dvd_iff_eq Nat.prime_two hp.ne_one).mp
            (hp.dvd_of_dvd_pow h2)).symm
        · exact Or.inr ((Nat.Prime.dvd_iff_eq Nat.prime_three hp.ne_one).mp
            (hp.dvd_of_dvd_pow h3)).symm
      · rintro (rfl | rfl)
        · exact ⟨Nat.prime_two, by norm_num, by norm_num⟩
        · exact ⟨Nat.prime_three, by norm_num, by norm_num⟩
    rw [Nat.radical_eq_prod_primeFactors, hpf, Finset.prod_pair (by norm_num)]
    norm_num
  rw [hrad]
  have h6 : (6 : ℝ) ^ (10 : ℕ) < (9 : ℝ) ^ (9 : ℕ) := by norm_num
  calc
    ((6 : ℕ) : ℝ) = (((6 : ℝ) ^ (10 : ℕ)) ^ ((1 / 10 : ℝ))) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      norm_num
    _ < (((9 : ℝ) ^ (9 : ℕ)) ^ ((1 / 10 : ℝ))) :=
      Real.rpow_lt_rpow (by positivity) h6 (by norm_num)
    _ = (9 : ℝ) ^ (9 / 10 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      norm_num

/-- The localized finset of exceptional $abc$ triples with $c \ge X/2$ and
$\mathrm{rad}(a b c) \ge c^\lambda / 2$. -/
noncomputable def abcStarFinset (lam X : ℝ) : Finset (ℕ × ℕ × ℕ) :=
  (abcTripleFinset lam X).filter fun p ↦
    X / 2 ≤ (p.2.2 : ℝ) ∧
      (p.2.2 : ℝ) ^ lam / 2 ≤ ((radical (p.1 * p.2.1 * p.2.2) : ℕ) : ℝ)

/-- Definitional equality for `abcStarFinset`. -/
theorem abcStarFinset_def (lam X : ℝ) :
    abcStarFinset lam X =
      (abcTripleFinset lam X).filter fun p ↦
        X / 2 ≤ (p.2.2 : ℝ) ∧
          (p.2.2 : ℝ) ^ lam / 2 ≤ ((radical (p.1 * p.2.1 * p.2.2) : ℕ) : ℝ) :=
  rfl

/-- Membership characterization for `abcStarFinset`. -/
@[simp, grind =]
theorem mem_abcStarFinset_iff {lam X : ℝ} {p : ℕ × ℕ × ℕ} :
    p ∈ abcStarFinset lam X ↔
      p ∈ abcTripleFinset lam X ∧ X / 2 ≤ (p.2.2 : ℝ) ∧
        (p.2.2 : ℝ) ^ lam / 2 ≤ ((radical (p.1 * p.2.1 * p.2.2) : ℕ) : ℝ) := by
  rw [abcStarFinset_def, Finset.mem_filter]

/-- The localized counting function $N_\lambda^*(X)$. -/
noncomputable def abcStarCount (lam X : ℝ) : ℕ :=
  (abcStarFinset lam X).card

/-- Definitional equality for `abcStarCount`. -/
theorem abcStarCount_def (lam X : ℝ) : abcStarCount lam X = (abcStarFinset lam X).card :=
  rfl

/-- Dyadic integer interval $[A, 2 A) \cap \mathbb{N}$. -/
def dyadicBox (A : ℕ) : Finset ℕ :=
  Finset.Ico A (2 * A)

/-- Definitional equality for `dyadicBox`. -/
theorem dyadicBox_def (A : ℕ) : dyadicBox A = Finset.Ico A (2 * A) :=
  rfl

/-- Membership characterization for `dyadicBox`. -/
@[simp, grind =]
theorem mem_dyadicBox_iff {A x : ℕ} : x ∈ dyadicBox A ↔ A ≤ x ∧ x < 2 * A := by
  rw [dyadicBox_def, Finset.mem_Ico]

/-- Cardinality of `dyadicBox A`. -/
@[simp, grind =]
theorem card_dyadicBox (A : ℕ) : (dyadicBox A).card = A := by
  rw [dyadicBox_def, Nat.card_Ico]
  omega

/-- Predicate expressing that a natural number is a power of two $2^k$. -/
def IsPowerOfTwo (n : ℕ) : Prop :=
  ∃ k : ℕ, n = 2 ^ k

/-- Definitional equality for `IsPowerOfTwo`. -/
theorem isPowerOfTwo_def (n : ℕ) : IsPowerOfTwo n ↔ ∃ k : ℕ, n = 2 ^ k :=
  Iff.rfl

/-- Every positive integer $n \ge 1$ lies in `dyadicBox (2 ^ Nat.log 2 n)`, and
$2^{\lfloor \log_2 n \rfloor}$ is a power of two in $[1, n]$. -/
theorem mem_dyadicBox_two_pow_log {n : ℕ} (hn : 1 ≤ n) :
    n ∈ dyadicBox (2 ^ Nat.log 2 n) ∧ IsPowerOfTwo (2 ^ Nat.log 2 n) ∧
      1 ≤ 2 ^ Nat.log 2 n ∧ 2 ^ Nat.log 2 n ≤ n := by
  have hn0 : n ≠ 0 := by omega
  have h1 : 2 ^ Nat.log 2 n ≤ n := Nat.pow_log_le_self 2 hn0
  have h2 : n < 2 ^ (Nat.log 2 n + 1) := Nat.lt_pow_succ_log_self (by norm_num) n
  rw [pow_succ'] at h2
  exact ⟨mem_dyadicBox_iff.mpr ⟨h1, h2⟩, ⟨Nat.log 2 n, rfl⟩, Nat.one_le_two_pow, h1⟩

/-- The finset of solutions $(\mathbf{a}, \mathbf{b}, \mathbf{c}) \in \mathbb{N}^{3d}$ counted by
$B_d(a_0, b_0, c_0, \mathbf{A}, \mathbf{B}, \mathbf{C})$. Here coordinate `i : Fin d` represents
index `i.1 + 1` in $\{1, \dots, d\}$. -/
def monomialFinset (d a₀ b₀ c₀ : ℕ) (A B C : Fin d → ℕ) :
    Finset ((Fin d → ℕ) × (Fin d → ℕ) × (Fin d → ℕ)) :=
  ((Fintype.piFinset fun i ↦ dyadicBox (A i)) ×ˢ
    ((Fintype.piFinset fun i ↦ dyadicBox (B i)) ×ˢ
      (Fintype.piFinset fun i ↦ dyadicBox (C i)))).filter fun p ↦
    a₀ * (∏ i : Fin d, (p.1 i) ^ (i.1 + 1)) + b₀ * (∏ i : Fin d, (p.2.1 i) ^ (i.1 + 1)) =
      c₀ * (∏ i : Fin d, (p.2.2 i) ^ (i.1 + 1)) ∧
      Nat.gcd (a₀ * ∏ i : Fin d, p.1 i)
        (Nat.gcd (b₀ * ∏ i : Fin d, p.2.1 i) (c₀ * ∏ i : Fin d, p.2.2 i)) = 1

/-- Definitional equality for `monomialFinset`. -/
theorem monomialFinset_def (d a₀ b₀ c₀ : ℕ) (A B C : Fin d → ℕ) :
    monomialFinset d a₀ b₀ c₀ A B C =
      ((Fintype.piFinset fun i ↦ dyadicBox (A i)) ×ˢ
        ((Fintype.piFinset fun i ↦ dyadicBox (B i)) ×ˢ
          (Fintype.piFinset fun i ↦ dyadicBox (C i)))).filter fun p ↦
        a₀ * (∏ i : Fin d, (p.1 i) ^ (i.1 + 1)) + b₀ * (∏ i : Fin d, (p.2.1 i) ^ (i.1 + 1)) =
          c₀ * (∏ i : Fin d, (p.2.2 i) ^ (i.1 + 1)) ∧
          Nat.gcd (a₀ * ∏ i : Fin d, p.1 i)
            (Nat.gcd (b₀ * ∏ i : Fin d, p.2.1 i) (c₀ * ∏ i : Fin d, p.2.2 i)) = 1 :=
  rfl

/-- Membership characterization for `monomialFinset`. -/
@[simp, grind =]
theorem mem_monomialFinset_iff {d a₀ b₀ c₀ : ℕ} {A B C : Fin d → ℕ}
    {p : (Fin d → ℕ) × (Fin d → ℕ) × (Fin d → ℕ)} :
    p ∈ monomialFinset d a₀ b₀ c₀ A B C ↔
      (∀ i : Fin d, p.1 i ∈ dyadicBox (A i)) ∧
      (∀ i : Fin d, p.2.1 i ∈ dyadicBox (B i)) ∧
      (∀ i : Fin d, p.2.2 i ∈ dyadicBox (C i)) ∧
      a₀ * (∏ i : Fin d, (p.1 i) ^ (i.1 + 1)) + b₀ * (∏ i : Fin d, (p.2.1 i) ^ (i.1 + 1)) =
        c₀ * (∏ i : Fin d, (p.2.2 i) ^ (i.1 + 1)) ∧
      Nat.gcd (a₀ * ∏ i : Fin d, p.1 i)
        (Nat.gcd (b₀ * ∏ i : Fin d, p.2.1 i) (c₀ * ∏ i : Fin d, p.2.2 i)) = 1 := by
  rw [monomialFinset_def, Finset.mem_filter, Finset.mem_product, Finset.mem_product,
    Fintype.mem_piFinset, Fintype.mem_piFinset, Fintype.mem_piFinset]
  tauto

/-- The counting function $B_d(a_0, b_0, c_0, \mathbf{A}, \mathbf{B}, \mathbf{C})$. -/
def monomialCount (d a₀ b₀ c₀ : ℕ) (A B C : Fin d → ℕ) : ℕ :=
  (monomialFinset d a₀ b₀ c₀ A B C).card

/-- Definitional equality for `monomialCount`. -/
theorem monomialCount_def (d a₀ b₀ c₀ : ℕ) (A B C : Fin d → ℕ) :
    monomialCount d a₀ b₀ c₀ A B C = (monomialFinset d a₀ b₀ c₀ A B C).card :=
  rfl

/-- Dyadic decomposition of $N_\lambda(X)$ in terms of localized counts $N_\mu^*(Y)$ over
$2 \le Y \le X$ and $0 < \mu \le \lambda$. Because $a + b = c \ge 2$ forces $a b c \ge 2$,
every $(a, b, c) \in \mathrm{abcTripleFinset}\;\lambda\;X$ automatically satisfies
$\mathrm{rad}(a b c) \ge 2$, so no positive base-exponent cutoff $\lambda_0$ is required. -/
theorem abcCount_le_dyadic_sup {lam X : ℝ} (hlam : 0 < lam) (hX : 2 ≤ X) :
    ∃ (N : ℕ) (Y : Fin N → ℝ) (μ : Fin N → ℝ),
      (N : ℝ) ≤ (Real.log X / Real.log 2 + 2) * (2 * lam * Real.log X / Real.log 2 + 2) ∧
      (∀ i, 2 ≤ Y i ∧ Y i ≤ X) ∧
      (∀ i, 0 < μ i ∧ μ i ≤ lam) ∧
      abcCount lam X ≤ ∑ i, abcStarCount (μ i) (Y i) := by
  classical
  let K : ℕ := ⌊Real.log X / Real.log 2⌋₊ + 1
  let M : ℕ := ⌊2 * lam * Real.log X / Real.log 2⌋₊ + 1
  let Yfn : ℕ → ℝ := fun j ↦ X / (2 : ℝ) ^ j
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let Yclamped : Fin K × Fin M → ℝ := fun p ↦ max 2 (Yfn p.1)
  let delta : Fin K × Fin M → ℝ := fun p ↦ Real.log 2 / (2 * Real.log (Yclamped p))
  let lam_floor_min := min (lam / 2) (Real.log 2 / (2 * Real.log X))
  let mupair : Fin K × Fin M → ℝ := fun p ↦
    max lam_floor_min (min lam (lam - (p.2 : ℝ) * delta p + delta p / 2))
  have hX1 : 1 ≤ X := by linarith
  have hlogX_pos : 0 < Real.log X := hlog2.trans_le (Real.log_le_log (by norm_num) hX)
  have hlam_floor_pos : 0 < lam_floor_min := lt_min (by positivity) (div_pos hlog2 (by positivity))
  have hlam_floor_le : lam_floor_min ≤ lam := (min_le_left _ _).trans (by linarith)
  have hY_bounds : ∀ idx : Fin K × Fin M, 2 ≤ Yclamped idx ∧ Yclamped idx ≤ X := by
    intro idx
    refine ⟨le_max_left _ _, max_le hX ?_⟩
    exact div_le_self (by linarith) (one_le_pow₀ (by norm_num))
  have hmu_bounds : ∀ idx : Fin K × Fin M, 0 < mupair idx ∧ mupair idx ≤ lam := by
    intro idx
    exact ⟨hlam_floor_pos.trans_le (le_max_left _ _), max_le hlam_floor_le (min_le_left _ _)⟩
  have hcover : ∀ p ∈ abcTripleFinset lam X, ∃ idx : Fin K × Fin M,
      p ∈ abcStarFinset (mupair idx) (Yclamped idx) := by
    intro p hp
    rw [mem_abcTripleFinset_iff] at hp
    rcases hp with ⟨h1, h1x, h2, h2x, h3, h3x, hadd, hgcd, hrad⟩
    have hc2 : 2 ≤ p.2.2 := by omega
    have hc2r : (2 : ℝ) ≤ p.2.2 := by exact_mod_cast hc2
    have hc_pos : (0 : ℝ) < p.2.2 := by positivity
    have hc1 : (1 : ℝ) < p.2.2 := by linarith
    have habc_ge2 : 2 ≤ p.1 * p.2.1 * p.2.2 := by
      have hab_pos : 1 ≤ p.1 * p.2.1 := Nat.mul_pos h1 h2
      nlinarith
    have hrad_ge2 : 2 ≤ radical (p.1 * p.2.1 * p.2.2) := Nat.two_le_radical_iff.mpr habc_ge2
    have hratio : 1 ≤ X / (p.2.2 : ℝ) := (one_le_div hc_pos).mpr h3x
    let r : ℕ := ⌊X / (p.2.2 : ℝ)⌋₊
    have hr1 : 1 ≤ r := (Nat.one_le_floor_iff _).mpr hratio
    let j : ℕ := Nat.log 2 r
    have hj_pow : (2 : ℝ) ^ j ≤ X / (p.2.2 : ℝ) := by
      have h1' : 2 ^ j ≤ r := Nat.pow_log_le_self 2 (by omega)
      have h2' : (r : ℝ) ≤ X / (p.2.2 : ℝ) := Nat.floor_le (by positivity)
      exact (by exact_mod_cast h1' : (2 : ℝ) ^ j ≤ r).trans h2'
    have hj_succ : X / (p.2.2 : ℝ) < (2 : ℝ) ^ (j + 1) := by
      have h1' : r < 2 ^ (j + 1) := Nat.lt_pow_succ_log_self (by norm_num) r
      have h2' : X / (p.2.2 : ℝ) < (r : ℝ) + 1 := Nat.lt_floor_add_one _
      have h3' : ((r + 1 : ℕ) : ℝ) ≤ ((2 ^ (j + 1) : ℕ) : ℝ) := by exact_mod_cast h1'
      push_cast at h3'
      linarith
    have hjK : j < K := by
      have hpow_le : (2 : ℝ) ^ j ≤ X / 2 :=
        hj_pow.trans (div_le_div_of_nonneg_left (by positivity) (by positivity) hc2r)
      have hpow_le_X : (2 : ℝ) ^ j ≤ X := hpow_le.trans (by linarith)
      have hlog_le : (j : ℝ) * Real.log 2 ≤ Real.log X := by
        have := Real.log_le_log (by positivity) hpow_le_X
        rwa [Real.log_pow] at this
      have hj_le : (j : ℝ) ≤ Real.log X / Real.log 2 := (le_div_iff₀ hlog2).mpr hlog_le
      have hj_nat : j ≤ ⌊Real.log X / Real.log 2⌋₊ := Nat.le_floor hj_le
      omega
    have hY_ge_c : (p.2.2 : ℝ) ≤ Yfn j := by
      dsimp [Yfn]
      exact (le_div_iff₀ (by positivity)).mpr
        (by rw [mul_comm]; exact (le_div_iff₀ hc_pos).mp hj_pow)
    have hY_ge2 : 2 ≤ Yfn j := hc2r.trans hY_ge_c
    have hY_leX : Yfn j ≤ X := div_le_self (by positivity) (one_le_pow₀ (by norm_num))
    have hc_ge_half : Yfn j / 2 ≤ p.2.2 := by
      dsimp [Yfn]
      have hlt : X / (2 : ℝ) ^ (j + 1) < p.2.2 := by
        rw [div_lt_iff₀ (by positivity)]
        have := (div_lt_iff₀ hc_pos).mp hj_succ
        linarith
      rw [pow_succ'] at hlt
      linarith [show X / (2 * (2 : ℝ) ^ j) = X / (2 : ℝ) ^ j / 2 by ring]
    set radr : ℝ := ((radical (p.1 * p.2.1 * p.2.2) : ℕ) : ℝ)
    have hrad_ge2_r : (2 : ℝ) ≤ radr := by
      change ((2 : ℕ) : ℝ) ≤ ((radical (p.1 * p.2.1 * p.2.2) : ℕ) : ℝ)
      exact Nat.cast_le.mpr hrad_ge2
    have hrad_pos : 0 < radr := by positivity
    have hlogc_pos : 0 < Real.log (p.2.2 : ℝ) := Real.log_pos hc1
    have hlogY_pos : 0 < Real.log (Yfn j) := hlog2.trans_le (Real.log_le_log (by norm_num) hY_ge2)
    let del_j : ℝ := Real.log 2 / (2 * Real.log (Yfn j))
    have hdel_pos : 0 < del_j := div_pos hlog2 (by positivity)
    let nu : ℝ := Real.log radr / Real.log (p.2.2 : ℝ)
    have hnu_eq : (p.2.2 : ℝ) ^ nu = radr := by
      rw [Real.rpow_def_of_pos hc_pos, mul_div_cancel₀ _ hlogc_pos.ne', Real.exp_log hrad_pos]
    have hnu_lt : nu < lam := by
      rw [← hnu_eq] at hrad
      have hlt := Real.log_lt_log (by positivity) hrad
      rw [Real.log_rpow hc_pos, Real.log_rpow hc_pos] at hlt
      exact lt_of_mul_lt_mul_right hlt hlogc_pos.le
    have hnu_ge_log : Real.log 2 / Real.log X ≤ nu := by
      have hlogr_ge : Real.log 2 ≤ Real.log radr := Real.log_le_log (by norm_num) hrad_ge2_r
      have hlogc_le_X : Real.log (p.2.2 : ℝ) ≤ Real.log X := Real.log_le_log hc_pos h3x
      exact (div_le_div_of_nonneg_left hlog2.le hlogc_pos hlogc_le_X).trans
        (div_le_div_of_nonneg_right hlogr_ge hlogc_pos.le)
    have hnu_ge_floor : lam_floor_min ≤ nu :=
      (min_le_right _ _).trans ((div_le_div_of_nonneg_left hlog2.le hlogX_pos
        (by linarith)).trans hnu_ge_log)
    have hnu_nonneg : 0 ≤ nu := hlam_floor_pos.le.trans hnu_ge_floor
    let k : ℕ := ⌊(lam - nu) / del_j⌋₊
    have hk_lt_M : k < M := by
      have hsub_le : lam - nu ≤ lam := by linarith
      have hlogY_le : Real.log (Yfn j) ≤ Real.log X :=
        Real.log_le_log (by positivity) hY_leX
      have hdiv_le : (lam - nu) / del_j ≤ 2 * lam * Real.log X / Real.log 2 := by
        dsimp [del_j]
        rw [div_div_eq_mul_div, div_le_div_iff_of_pos_right hlog2]
        nlinarith
      have hk_nat : k ≤ ⌊2 * lam * Real.log X / Real.log 2⌋₊ := Nat.floor_mono hdiv_le
      omega
    have hk_le : (k : ℝ) * del_j ≤ lam - nu := by
      rw [← le_div_iff₀ hdel_pos]
      exact Nat.floor_le (div_nonneg (by linarith) hdel_pos.le)
    have hk_gt : lam - nu < (k + 1 : ℝ) * del_j := by
      rw [← div_lt_iff₀ hdel_pos]
      exact Nat.lt_floor_add_one _
    let idx : Fin K × Fin M := (⟨j, hjK⟩, ⟨k, hk_lt_M⟩)
    have hY_idx : Yclamped idx = Yfn j := max_eq_right hY_ge2
    have hdel_idx : delta idx = del_j := by
      dsimp [delta, del_j]
      rw [hY_idx]
    let mu0 : ℝ := min lam (lam - (k : ℝ) * del_j + del_j / 2)
    have hmu0_gt_nu : nu < mu0 := lt_min hnu_lt (by linarith)
    have hmu0_ge_floor : lam_floor_min ≤ mu0 := hnu_ge_floor.trans hmu0_gt_nu.le
    have hmu_idx : mupair idx = mu0 := by
      dsimp [mupair, mu0]
      rw [hdel_idx]
      exact max_eq_right hmu0_ge_floor
    have hmu_sub_nu : mu0 - nu ≤ 2 * del_j := by
      have hle : mu0 ≤ lam - (k : ℝ) * del_j + del_j / 2 := min_le_right _ _
      linarith
    refine ⟨idx, ?_⟩
    rw [mem_abcStarFinset_iff, hY_idx, hmu_idx]
    have hp_mem_mu0 : p ∈ abcTripleFinset mu0 (Yfn j) := by
      rw [mem_abcTripleFinset_iff]
      have ha_le : (p.1 : ℝ) ≤ Yfn j := by
        have : p.1 ≤ p.2.2 := by omega
        exact (by exact_mod_cast this : (p.1 : ℝ) ≤ p.2.2).trans hY_ge_c
      have hb_le : (p.2.1 : ℝ) ≤ Yfn j := by
        have : p.2.1 ≤ p.2.2 := by omega
        exact (by exact_mod_cast this : (p.2.1 : ℝ) ≤ p.2.2).trans hY_ge_c
      refine ⟨h1, ha_le, h2, hb_le, h3, hY_ge_c, hadd, hgcd, ?_⟩
      change radr < (p.2.2 : ℝ) ^ mu0
      rw [← hnu_eq]
      exact Real.rpow_lt_rpow_of_exponent_lt hc1 hmu0_gt_nu
    refine ⟨hp_mem_mu0, hc_ge_half, ?_⟩
    change (p.2.2 : ℝ) ^ mu0 / 2 ≤ radr
    rw [← hnu_eq, div_le_iff₀ (by norm_num : (0 : ℝ) < 2)]
    have hpow_le_2 : (p.2.2 : ℝ) ^ (mu0 - nu) ≤ 2 := by
      have hlog_le : (mu0 - nu) * Real.log (p.2.2 : ℝ) ≤ Real.log 2 := by
        have hlogc_le : Real.log (p.2.2 : ℝ) ≤ Real.log (Yfn j) :=
          Real.log_le_log hc_pos hY_ge_c
        calc (mu0 - nu) * Real.log (p.2.2 : ℝ)
            ≤ (2 * del_j) * Real.log (Yfn j) :=
              mul_le_mul hmu_sub_nu hlogc_le hlogc_pos.le (by positivity)
          _ = Real.log 2 := by
              dsimp [del_j]
              field_simp [hlogY_pos.ne']
      rw [Real.rpow_def_of_pos hc_pos, mul_comm (Real.log _)]
      exact (Real.exp_le_exp.mpr hlog_le).trans_eq (Real.exp_log (by norm_num))
    calc (p.2.2 : ℝ) ^ mu0
        = (p.2.2 : ℝ) ^ (nu + (mu0 - nu)) := by ring_nf
      _ = (p.2.2 : ℝ) ^ nu * (p.2.2 : ℝ) ^ (mu0 - nu) := Real.rpow_add hc_pos _ _
      _ ≤ (p.2.2 : ℝ) ^ nu * 2 :=
          mul_le_mul_of_nonneg_left hpow_le_2 (by positivity)
  let e := finProdFinEquiv (m := K) (n := M)
  refine ⟨K * M, fun i ↦ Yclamped (e.symm i), fun i ↦ mupair (e.symm i), ?_, ?_, ?_, ?_⟩
  · push_cast
    have hK_le : (K : ℝ) ≤ Real.log X / Real.log 2 + 2 := by
      dsimp [K]
      push_cast
      have := Nat.floor_le (div_nonneg (Real.log_nonneg hX1) hlog2.le)
      linarith
    have hM_le : (M : ℝ) ≤ 2 * lam * Real.log X / Real.log 2 + 2 := by
      dsimp [M]
      push_cast
      have hnn : 0 ≤ 2 * lam * Real.log X / Real.log 2 :=
        div_nonneg (mul_nonneg (by positivity) (Real.log_nonneg hX1)) hlog2.le
      have := Nat.floor_le hnn
      linarith
    exact mul_le_mul hK_le hM_le (Nat.cast_nonneg _)
      (by linarith [div_nonneg (Real.log_nonneg hX1) hlog2.le])
  · intro i
    exact hY_bounds (e.symm i)
  · intro i
    exact hmu_bounds (e.symm i)
  · rw [abcCount_def]
    have hsub : abcTripleFinset lam X ⊆ Finset.univ.biUnion
        (fun i : Fin (K * M) ↦ abcStarFinset (mupair (e.symm i)) (Yclamped (e.symm i))) := by
      intro p hp
      obtain ⟨idx, hidx⟩ := hcover p hp
      exact Finset.mem_biUnion.mpr ⟨e idx, Finset.mem_univ _, by simpa using hidx⟩
    exact (Finset.card_le_card hsub).trans Finset.card_biUnion_le

end Papers.arxiv_2410_12234
