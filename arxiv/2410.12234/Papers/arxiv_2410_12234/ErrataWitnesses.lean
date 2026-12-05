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

public import Papers.arxiv_2410_12234.AnatomicReduction

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Source Discrepancy Counterexamples (`README.md#formalization-notes`)

This module provides self-contained Lean witnesses for the two minor dyadic-endpoint and
power-of-two constant discrepancies in Section 2 of Bernert, Browning, Lichtman, and Teräväinen,
*Bounds on the exceptional set in the $abc$ conjecture* (`arXiv:2410.12234`, `abc.tex`), documented
in `README.md#formalization-notes`:

1. `Papers.arxiv_2410_12234.one_eight_nine_no_strict_dyadic_cover` (`abc.tex` lines 218, 255,
   272, 336): the exceptional triple $(1, 8, 9)$ lies in `abcStarFinset (9 / 10) 16`
   ($\lambda = 9/10 \in (0, 2]$, $X = 16$), yet for every $d \ge 1$ and every positive-integer
   factorization $1 = a_0 \prod_{i=1}^d a_i^i$, every factor $a_i = 1$ fails the strict lower
   dyadic inequality $A_i < a_i$ (`x ∈ (X, 2X]`) for all $A_i \ge 1$. Formalized throughout using
   half-open dyadic intervals `dyadicBox A = [A, 2A) ∩ ℕ`.
2. `Papers.arxiv_2410_12234.prop_reduction_proof_chain_counterexample` (`abc.tex` lines 274 and
   338–339): for $\lambda = 2 \in (0, 2]$, $X = 14$, $\varepsilon_0 = 4$ (so
   $d = \mathrm{anatomicDegree}(\varepsilon_0 / 4) = 6$), the triple $(3, 4, 7)$ lies in
   `abcStarFinset 2 14` ($\mathrm{rad}(84) = 42 \in [49/2, 49)$), yet the intermediate inequality
   $(1 / 2^{d+1}) X^\lambda \le \mathrm{rad}(a b c) / 2^d$ in the proof of Proposition 2.1 fails
   ($196 / 128 > 42 / 64$). Moreover, for $(5850, 5887, 11737) \in \mathrm{abcStarFinset}\;2\;23474$
   ($\mathrm{rad}(5850 \cdot 5887 \cdot 11737) = 84474390$), even the combined inequality
   $(1 / 2^{d+1}) X^\lambda \le \prod_{j=1}^d A_j B_j C_j$ fails on the Lemma 2.2 factorization
   (`prop_reduction_combined_bound_counterexample`). Repaired in `IsAdmissibleReductionParams` by
   using $2^{-(3d + 1 + \lambda)} X^\lambda$.

## Main declarations

- `Papers.arxiv_2410_12234.one_eight_nine_mem_abcStarFinset`:
  $(1, 8, 9) \in \mathrm{abcStarFinset}(9/10, 16)$.
- `Papers.arxiv_2410_12234.one_eight_nine_no_strict_dyadic_cover`:
  disproof of strict lower dyadic coverage $x \in (X, 2X]$ for $a = 1$ (`abc.tex` lines 218, 255,
  336).
- `Papers.arxiv_2410_12234.three_four_seven_mem_abcStarFinset`:
  $(3, 4, 7) \in \mathrm{abcStarFinset}(2, 14)$.
- `Papers.arxiv_2410_12234.prop_reduction_proof_chain_counterexample`:
  disproof of $(1 / 2^{d+1}) X^\lambda \le \mathrm{rad}(a b c) / 2^d$ on $(3, 4, 7)$ at
  $\lambda = 2$, $X = 14$, $d = 6$ (`abc.tex` lines 338–339).
- `Papers.arxiv_2410_12234.prop_reduction_combined_bound_counterexample`:
  disproof of $(1 / 2^{d+1}) X^\lambda \le \prod_{j=1}^d A_j B_j C_j$ at $\lambda = 2$, $d = 6$
  (`abc.tex` lines 274, 338–339) on $(5850, 5887, 11737) \in \mathrm{abcStarFinset}(2, 23474)$.
-/

@[expose] public section

namespace Papers.arxiv_2410_12234

open UniqueFactorizationMonoid

/-! ### Discrepancy 1: Strict Lower Endpoint in $x \sim X \iff x \in (X, 2X]$ -/

/-- Concrete membership witness: $(1, 8, 9) \in \mathrm{abcStarFinset}(9/10, 16)$, satisfying the
standing assumption $\lambda = 9/10 \in (0, 2]$, $c = 9 \ge 16 / 2$, and
$9^{9/10} / 2 \le \mathrm{rad}(72) = 6 < 9^{9/10}$. -/
theorem one_eight_nine_mem_abcStarFinset :
    (1, 8, 9) ∈ abcStarFinset (9 / 10 : ℝ) 16 := by
  have hmem9 := one_eight_nine_mem_abcTripleFinset
  rw [mem_abcTripleFinset_iff] at hmem9
  rcases hmem9 with ⟨h1, _, h2, _, h3, _, hadd, hgcd, hrad_lt⟩
  rw [mem_abcStarFinset_iff, mem_abcTripleFinset_iff]
  refine ⟨⟨h1, by norm_num, h2, by norm_num, h3, by norm_num, hadd, hgcd, hrad_lt⟩,
    by norm_num, ?_⟩
  have hrad : radical (1 * 8 * 9) = 6 := by
    have hpf : (1 * 8 * 9).primeFactors = {2, 3} := by
      ext p
      simp only [Nat.mem_primeFactors, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨hp, hdvd, _⟩
        have h72 : 1 * 8 * 9 = 2 ^ 3 * 3 ^ 2 := by norm_num
        rw [h72] at hdvd
        rcases hp.dvd_mul.mp hdvd with h2' | h3'
        · exact Or.inl ((Nat.Prime.dvd_iff_eq Nat.prime_two hp.ne_one).mp
            (hp.dvd_of_dvd_pow h2')).symm
        · exact Or.inr ((Nat.Prime.dvd_iff_eq Nat.prime_three hp.ne_one).mp
            (hp.dvd_of_dvd_pow h3')).symm
      · rintro (rfl | rfl)
        · exact ⟨Nat.prime_two, by norm_num, by norm_num⟩
        · exact ⟨Nat.prime_three, by norm_num, by norm_num⟩
    rw [Nat.radical_eq_prod_primeFactors, hpf, Finset.prod_pair (by norm_num)]
    norm_num
  rw [hrad]
  have hpow : (9 : ℝ) ^ (9 : ℕ) ≤ (12 : ℝ) ^ (10 : ℕ) := by norm_num
  have hrpow : (9 : ℝ) ^ (9 / 10 : ℝ) ≤ 12 := by
    calc
      (9 : ℝ) ^ (9 / 10 : ℝ) = (((9 : ℝ) ^ (9 : ℕ)) ^ (1 / 10 : ℝ)) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
        norm_num
      _ ≤ (((12 : ℝ) ^ (10 : ℕ)) ^ (1 / 10 : ℝ)) :=
        Real.rpow_le_rpow (by positivity) hpow (by norm_num)
      _ = 12 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
        norm_num
  linarith

/-- Counterexample to the strict lower endpoint in $x \sim X \iff x \in (X, 2X]$ (`abc.tex` lines
218, 255, 272, 336): $(1, 8, 9)$ is counted by $N_{9/10}^*(16)$, yet for every $d \ge 1$ and every
positive-integer anatomic factorization $1 = a_0 \prod_{i=1}^d a_i^i$, no dyadic scale vector
$A : \mathrm{Fin}\;d \to \mathbb{N}$ with $A_i \ge 1$ can satisfy $A_i < a_i \le 2 A_i$. -/
theorem one_eight_nine_no_strict_dyadic_cover :
    (1, 8, 9) ∈ abcStarFinset (9 / 10 : ℝ) 16 ∧
      ∀ {d : ℕ}, 1 ≤ d → ∀ (a₀ : ℕ) (a_vec : Fin d → ℕ),
        1 ≤ a₀ → (∀ i : Fin d, 1 ≤ a_vec i) →
        1 = a₀ * (∏ i : Fin d, (a_vec i) ^ (i.1 + 1)) →
        ¬ ∃ A : Fin d → ℕ, (∀ i : Fin d, 1 ≤ A i) ∧
          (∀ i : Fin d, A i < a_vec i ∧ a_vec i ≤ 2 * A i) := by
  refine ⟨one_eight_nine_mem_abcStarFinset, ?_⟩
  intro d hd a₀ a_vec ha₀ ha_vec hfac ⟨A, hA1, hAstr⟩
  have ha₀_eq1 : a₀ = 1 := by
    have hdvd : a₀ ∣ a₀ * ∏ i : Fin d, (a_vec i) ^ (i.1 + 1) := dvd_mul_right _ _
    rw [← hfac] at hdvd
    have := Nat.le_of_dvd (by omega) hdvd
    omega
  let i0 : Fin d := ⟨0, by omega⟩
  have hprod_eq1 : ∏ i : Fin d, (a_vec i) ^ (i.1 + 1) = 1 := by
    rw [ha₀_eq1, one_mul] at hfac
    exact hfac.symm
  have hi0_pow_le1 : (a_vec i0) ^ (i0.1 + 1) ≤ 1 := by
    have hdvd : (a_vec i0) ^ (i0.1 + 1) ∣ ∏ i : Fin d, (a_vec i) ^ (i.1 + 1) :=
      Finset.dvd_prod_of_mem _ (Finset.mem_univ i0)
    rw [hprod_eq1] at hdvd
    exact Nat.le_of_dvd (by omega) hdvd
  have hi0_eq1 : a_vec i0 = 1 := by
    have hpow1 : a_vec i0 ≤ 1 := by simpa [i0] using hi0_pow_le1
    have h1 := ha_vec i0
    omega
  have hlt := (hAstr i0).1
  have hAi0 := hA1 i0
  omega

/-! ### Discrepancy 2: Power-of-Two Factor in Proposition 2.1 (`abc.tex` lines 274, 338–339) -/

private lemma radical_84_eq_42 : radical (3 * 4 * 7) = 42 := by
  have hpf : (3 * 4 * 7).primeFactors = {2, 3, 7} := by
    ext p
    simp only [Nat.mem_primeFactors, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hp, hdvd, _⟩
      have h84 : 3 * 4 * 7 = (2 ^ 2 * 3) * 7 := by norm_num
      rw [h84] at hdvd
      rcases hp.dvd_mul.mp hdvd with h23 | h7
      · rcases hp.dvd_mul.mp h23 with h2 | h3
        · exact Or.inl ((Nat.Prime.dvd_iff_eq Nat.prime_two hp.ne_one).mp
            (hp.dvd_of_dvd_pow h2)).symm
        · exact Or.inr (Or.inl ((Nat.Prime.dvd_iff_eq Nat.prime_three hp.ne_one).mp h3).symm)
      · exact Or.inr (Or.inr ((Nat.Prime.dvd_iff_eq (by decide) hp.ne_one).mp h7).symm)
    · rintro (rfl | rfl | rfl)
      · exact ⟨Nat.prime_two, by norm_num, by norm_num⟩
      · exact ⟨Nat.prime_three, by norm_num, by norm_num⟩
      · exact ⟨by decide, by norm_num, by norm_num⟩
  rw [Nat.radical_eq_prod_primeFactors, hpf]
  simp

/-- Concrete membership witness: $(3, 4, 7) \in \mathrm{abcStarFinset}(2, 14)$, satisfying
$\lambda = 2 \in (0, 2]$, $c = 7 \ge 14 / 2$, and
$7^2 / 2 = 24.5 \le \mathrm{rad}(84) = 42 < 49$. -/
theorem three_four_seven_mem_abcStarFinset :
    (3, 4, 7) ∈ abcStarFinset 2 14 := by
  rw [mem_abcStarFinset_iff, mem_abcTripleFinset_iff, radical_84_eq_42]
  refine ⟨⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by decide, ?_⟩, by norm_num, ?_⟩
  · norm_num
  · norm_num

/-- Counterexample to the first proof inequality $(1 / 2^{d+1}) X^\lambda \le
\mathrm{rad}(a b c) / 2^d$ in Proposition 2.1 (`abc.tex` lines 338–339): at
$\lambda = 2 \in (0, 2]$, $X = 14$, and $d = 6 = \mathrm{anatomicDegree}(1)$, the triple
$(3, 4, 7)$ belongs to $\mathrm{abcStarFinset}(2, 14)$, yet
$(1 / 2^{6+1}) \cdot 14^2 = 196 / 128 > 42 / 64 = \mathrm{rad}(3 \cdot 4 \cdot 7) / 2^6$ (since
$c \ge X / 2$ loses a factor of $2^\lambda = 4$, not $2$). -/
theorem prop_reduction_proof_chain_counterexample :
    let lam : ℝ := 2
    let X : ℝ := 14
    let d : ℕ := anatomicDegree 1
    0 < lam ∧ lam ≤ 2 ∧ d = 6 ∧
      (3, 4, 7) ∈ abcStarFinset lam X ∧
      ¬ ((1 / (2 : ℝ) ^ (d + 1)) * X ^ lam ≤ ((radical (3 * 4 * 7) : ℕ) : ℝ) / (2 : ℝ) ^ d) := by
  dsimp
  have hd : anatomicDegree 1 = 6 := by
    rw [anatomicDegree_def]
    norm_num
  rw [hd, radical_84_eq_42]
  refine ⟨by norm_num, by norm_num, rfl, three_four_seven_mem_abcStarFinset, ?_⟩
  norm_num

private lemma radical_triple_5850_5887_11737 :
    radical (5850 * 5887 * 11737) = 84474390 := by
  have hp13 : Nat.Prime 13 := by decide
  have hp29 : Nat.Prime 29 := by decide
  have hp97 : Nat.Prime 97 := by decide
  have hpf : (5850 * 5887 * 11737).primeFactors = {2, 3, 5, 7, 11, 13, 29, 97} := by
    ext p
    simp only [Nat.mem_primeFactors, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hp, hdvd, _⟩
      have hfac : 5850 * 5887 * 11737 =
          ((((((2 * 3 ^ 2) * 5 ^ 2) * 7) * 11 ^ 2) * 13) * 29 ^ 2) * 97 := by norm_num
      rw [hfac] at hdvd
      rcases hp.dvd_mul.mp hdvd with h1 | h97
      · rcases hp.dvd_mul.mp h1 with h2 | h29
        · rcases hp.dvd_mul.mp h2 with h3 | h13
          · rcases hp.dvd_mul.mp h3 with h4 | h11
            · rcases hp.dvd_mul.mp h4 with h5 | h7
              · rcases hp.dvd_mul.mp h5 with h6 | h5'
                · rcases hp.dvd_mul.mp h6 with h2' | h3'
                  · exact Or.inl ((Nat.Prime.dvd_iff_eq Nat.prime_two hp.ne_one).mp h2').symm
                  · exact Or.inr (Or.inl ((Nat.Prime.dvd_iff_eq Nat.prime_three hp.ne_one).mp
                      (hp.dvd_of_dvd_pow h3')).symm)
                · exact Or.inr (Or.inr (Or.inl ((Nat.Prime.dvd_iff_eq Nat.prime_five hp.ne_one).mp
                    (hp.dvd_of_dvd_pow h5')).symm))
              · exact Or.inr (Or.inr (Or.inr (Or.inl
                  ((Nat.Prime.dvd_iff_eq (by decide) hp.ne_one).mp h7).symm)))
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
                ((Nat.Prime.dvd_iff_eq (by decide) hp.ne_one).mp (hp.dvd_of_dvd_pow h11)).symm))))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
              ((Nat.Prime.dvd_iff_eq hp13 hp.ne_one).mp h13).symm)))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
            ((Nat.Prime.dvd_iff_eq hp29 hp.ne_one).mp (hp.dvd_of_dvd_pow h29)).symm))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          ((Nat.Prime.dvd_iff_eq hp97 hp.ne_one).mp h97).symm))))))
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
      · exact ⟨Nat.prime_two, by norm_num, by norm_num⟩
      · exact ⟨Nat.prime_three, by norm_num, by norm_num⟩
      · exact ⟨Nat.prime_five, by norm_num, by norm_num⟩
      · exact ⟨by decide, by norm_num, by norm_num⟩
      · exact ⟨by decide, by norm_num, by norm_num⟩
      · exact ⟨hp13, by norm_num, by norm_num⟩
      · exact ⟨hp29, by norm_num, by norm_num⟩
      · exact ⟨hp97, by norm_num, by norm_num⟩
  rw [Nat.radical_eq_prod_primeFactors, hpf]
  simp

/-- Counterexample to the combined lower bound $(1 / 2^{d+1}) X^\lambda \le
\prod_{j=1}^d A_j B_j C_j$ on the canonical Lemma 2.2 anatomic factorization (`abc.tex` lines 274
and 338–339): for $\lambda = 2 \in (0, 2]$, $X = 23474$, and $d = 6$, the coprime triple
$(5850, 5887, 11737) = (26 \cdot 15^2, 7 \cdot 29^2, 97 \cdot 11^2)$ belongs to
`abcStarFinset 2 23474`, yet the unique dyadic powers of two $A_j, B_j, C_j$ with
$a_j \in [A_j, 2 A_j)$, $b_j \in [B_j, 2 B_j)$, $c_j \in [C_j, 2 C_j)$ satisfy
$\prod_{j=1}^6 A_j B_j C_j = 2^{22} = 4194304 < 551028676 / 128 = (1 / 2^{6+1}) X^2$, whereas the
repaired bound $2^{-(3d + 1 + \lambda)} X^\lambda = 2^{-21} X^2 \le 2^{22}$ holds. -/
theorem prop_reduction_combined_bound_counterexample :
    let lam : ℝ := 2
    let X : ℝ := 23474
    let d : ℕ := 6
    let a_vec : Fin 6 → ℕ := ![26, 15, 1, 1, 1, 1]
    let b_vec : Fin 6 → ℕ := ![7, 29, 1, 1, 1, 1]
    let c_vec : Fin 6 → ℕ := ![97, 11, 1, 1, 1, 1]
    let A : Fin 6 → ℕ := fun i ↦ 2 ^ Nat.log 2 (a_vec i)
    let B : Fin 6 → ℕ := fun i ↦ 2 ^ Nat.log 2 (b_vec i)
    let C : Fin 6 → ℕ := fun i ↦ 2 ^ Nat.log 2 (c_vec i)
    (5850, 5887, 11737) ∈ abcStarFinset lam X ∧
      5850 = 1 * (∏ i : Fin 6, (a_vec i) ^ (i.1 + 1)) ∧
      5887 = 1 * (∏ i : Fin 6, (b_vec i) ^ (i.1 + 1)) ∧
      11737 = 1 * (∏ i : Fin 6, (c_vec i) ^ (i.1 + 1)) ∧
      (∀ i : Fin 6, a_vec i ∈ dyadicBox (A i) ∧ b_vec i ∈ dyadicBox (B i) ∧
        c_vec i ∈ dyadicBox (C i)) ∧
      ¬ ((1 / (2 : ℝ) ^ (d + 1)) * X ^ lam ≤ ∏ i : Fin 6, ((A i : ℝ) * B i * C i)) ∧
      (2 : ℝ) ^ (-(3 * (d : ℝ) + 1 + lam)) * X ^ lam ≤ ∏ i : Fin 6, ((A i : ℝ) * B i * C i) := by
  dsimp
  have hmem : (5850, 5887, 11737) ∈ abcStarFinset (2 : ℝ) 23474 := by
    rw [mem_abcStarFinset_iff, mem_abcTripleFinset_iff, radical_triple_5850_5887_11737]
    have hgcd1 : Nat.gcd 5887 11737 = 1 := by norm_num
    have hgcd2 : Nat.gcd 5850 1 = 1 := by norm_num
    refine ⟨⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
      by norm_num, by rw [hgcd1, hgcd2], by norm_num⟩, by norm_num, by norm_num⟩
  have hfa : 5850 = 1 * ∏ i : Fin 6, ((![26, 15, 1, 1, 1, 1] : Fin 6 → ℕ) i) ^ (i.1 + 1) := by
    rw [Fin.prod_univ_six]
    norm_num
  have hfb : 5887 = 1 * ∏ i : Fin 6, ((![7, 29, 1, 1, 1, 1] : Fin 6 → ℕ) i) ^ (i.1 + 1) := by
    rw [Fin.prod_univ_six]
    norm_num
  have hfc : 11737 = 1 * ∏ i : Fin 6, ((![97, 11, 1, 1, 1, 1] : Fin 6 → ℕ) i) ^ (i.1 + 1) := by
    rw [Fin.prod_univ_six]
    norm_num
  have hbox : ∀ i : Fin 6,
      (![26, 15, 1, 1, 1, 1] : Fin 6 → ℕ) i ∈
        dyadicBox (2 ^ Nat.log 2 ((![26, 15, 1, 1, 1, 1] : Fin 6 → ℕ) i)) ∧
      (![7, 29, 1, 1, 1, 1] : Fin 6 → ℕ) i ∈
        dyadicBox (2 ^ Nat.log 2 ((![7, 29, 1, 1, 1, 1] : Fin 6 → ℕ) i)) ∧
      (![97, 11, 1, 1, 1, 1] : Fin 6 → ℕ) i ∈
        dyadicBox (2 ^ Nat.log 2 ((![97, 11, 1, 1, 1, 1] : Fin 6 → ℕ) i)) := by
    intro i
    fin_cases i <;>
      exact ⟨(mem_dyadicBox_two_pow_log (by norm_num)).1,
        (mem_dyadicBox_two_pow_log (by norm_num)).1,
        (mem_dyadicBox_two_pow_log (by norm_num)).1⟩
  have hlog26 : Nat.log 2 26 = 4 := by
    exact Nat.log_eq_iff (Or.inr ⟨by norm_num, by norm_num⟩) |>.mpr ⟨by norm_num, by norm_num⟩
  have hlog15 : Nat.log 2 15 = 3 := by
    exact Nat.log_eq_iff (Or.inr ⟨by norm_num, by norm_num⟩) |>.mpr ⟨by norm_num, by norm_num⟩
  have hlog7 : Nat.log 2 7 = 2 := by
    exact Nat.log_eq_iff (Or.inr ⟨by norm_num, by norm_num⟩) |>.mpr ⟨by norm_num, by norm_num⟩
  have hlog29 : Nat.log 2 29 = 4 := by
    exact Nat.log_eq_iff (Or.inr ⟨by norm_num, by norm_num⟩) |>.mpr ⟨by norm_num, by norm_num⟩
  have hlog97 : Nat.log 2 97 = 6 := by
    exact Nat.log_eq_iff (Or.inr ⟨by norm_num, by norm_num⟩) |>.mpr ⟨by norm_num, by norm_num⟩
  have hlog11 : Nat.log 2 11 = 3 := by
    exact Nat.log_eq_iff (Or.inr ⟨by norm_num, by norm_num⟩) |>.mpr ⟨by norm_num, by norm_num⟩
  have hlog1 : Nat.log 2 1 = 0 := Nat.log_one_right _
  have hprod : (∏ i : Fin 6,
      (((2 ^ Nat.log 2 ((![26, 15, 1, 1, 1, 1] : Fin 6 → ℕ) i) : ℕ) : ℝ) *
        ((2 ^ Nat.log 2 ((![7, 29, 1, 1, 1, 1] : Fin 6 → ℕ) i) : ℕ) : ℝ) *
        ((2 ^ Nat.log 2 ((![97, 11, 1, 1, 1, 1] : Fin 6 → ℕ) i) : ℕ) : ℝ))) = 4194304 := by
    rw [Fin.prod_univ_six]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.cons_val_four,
      Matrix.head_cons, Matrix.tail_cons, hlog26, hlog15, hlog7, hlog29, hlog97, hlog11, hlog1]
    norm_num
  rw [hprod]
  refine ⟨hmem, hfa, hfb, hfc, hbox, ?_, ?_⟩
  · norm_num
  · norm_num

end Papers.arxiv_2410_12234
