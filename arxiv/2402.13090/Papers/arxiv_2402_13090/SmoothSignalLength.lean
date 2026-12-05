module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Philipp Schmitz, Manuel Schaller, Matthias
   Voigt, Karl Worthmann, "Fast and memory-efficient optimization for large-scale data-driven
   predictive control", arXiv:2402.13090 (v1), https://arxiv.org/abs/2402.13090. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Nat.Log
public import Mathlib.NumberTheory.SmoothNumbers
public import Papers.arxiv_2402_13090.Complexity

import Mathlib.Analysis.Asymptotics.Theta

/-!
# 7-Smooth FFT Signal Lengths and Asymptotic Rate Preservation

This module formalizes Remark 2 (`\label{rm:fft}`, `main.tex`, lines 292–295) and the FFT-friendly
signal-length selection rule from Section 3.2 and Section 5 (`main.tex`, line 374) of Philipp
Schmitz, Manuel Schaller, Matthias Voigt, and Karl Worthmann, *"Fast and memory-efficient
optimization for large-scale data-driven predictive control"* (`arXiv:2402.13090v1`):

1. **Prime-divisor characterization and algebraic closure of $7$-smooth numbers**: exact equivalence
   between membership in `Nat.smoothNumbers 8` and having $N \ne 0$ with every prime divisor
   $p \le 7$ (`mem_smoothNumbers_eight_iff`), multiplicative closure
   (`mul_mem_smoothNumbers_eight`), and closure under prime powers $2^a 3^b 5^c 7^d$
   (`primePow_prod_mem_smoothNumbers_eight`, `pow_two_mem_smoothNumbers_eight`).
2. **Radix-$2$ signal-length selector and asymptotic $\Theta$-rate preservation**:
   `fftRadixTwoLength`, simultaneous $7$-smoothness (`fftRadixTwoLength_mem_smoothNumbers_eight`),
   persistency-of-excitation admissibility (`minPESignalLength_le_fftRadixTwoLength`), factor-of-$2$
   tightness (`fftRadixTwoLength_le_two_mul_minPESignalLength`), and exact `=Θ[Filter.atTop]`
   complexity preservation across $n \to \infty$, $m \to \infty$, and $L \to \infty$.
3. **Benchmark instantiations and strict $7$-smooth vs radix-$2$ savings**: verification on the
   $N = 7$ shift-register benchmark (`shiftData_length_mem_smoothNumbers_eight`) and on the
   Section 5 simulation dimensions $n = 100, m = 50, L = 50$, where $7680 = 2^9 \cdot 3 \cdot 5 \in
   \mathrm{smoothNumbers}\;8$ satisfies `minPESignalLength 100 50 50 ≤ 7680 <
   fftRadixTwoLength 100 50 50` (`simulationDim_exists_strict_smoothNumbers_eight_lt_radixTwo`).

## Main declarations

- `Papers.«arxiv-2402.13090».mem_smoothNumbers_eight_iff`,
  `Papers.«arxiv-2402.13090».mul_mem_smoothNumbers_eight`,
  `Papers.«arxiv-2402.13090».pow_two_mem_smoothNumbers_eight`,
  `Papers.«arxiv-2402.13090».primePow_prod_mem_smoothNumbers_eight`.
- `Papers.«arxiv-2402.13090».fftRadixTwoLength`,
  `Papers.«arxiv-2402.13090».fftRadixTwoLength_mem_smoothNumbers_eight`,
  `Papers.«arxiv-2402.13090».minPESignalLength_le_fftRadixTwoLength`,
  `Papers.«arxiv-2402.13090».fftRadixTwoLength_le_pow_two_iff`,
  `Papers.«arxiv-2402.13090».fftRadixTwoLength_le_two_mul_minPESignalLength`,
  `Papers.«arxiv-2402.13090».dftSignalCost_fftRadixTwoLength_isTheta_dftMatVecCost_state`,
  `Papers.«arxiv-2402.13090».dftSignalCost_fftRadixTwoLength_isTheta_dftMatVecCost_input`,
  `Papers.«arxiv-2402.13090».dftSignalCost_fftRadixTwoLength_isTheta_dftMatVecCost_horizon`.
- `Papers.«arxiv-2402.13090».shiftData_length_mem_smoothNumbers_eight`,
  `Papers.«arxiv-2402.13090».simulationDim_exists_strict_smoothNumbers_eight_lt_radixTwo`.

## Source correspondence

In `main.tex` (`arXiv:2402.13090v1`):
- Remark 2 (`\label{rm:fft}`, `main.tex:292–295`) and Section 5 (`main.tex:374`):
  `mem_smoothNumbers_eight_iff`, `primePow_prod_mem_smoothNumbers_eight`, `fftRadixTwoLength`,
  `fftRadixTwoLength_mem_smoothNumbers_eight`, `minPESignalLength_le_fftRadixTwoLength`,
  `dftSignalCost_fftRadixTwoLength_isTheta_dftMatVecCost_*`,
  `shiftData_length_mem_smoothNumbers_eight`,
  `simulationDim_exists_strict_smoothNumbers_eight_lt_radixTwo`.
-/

@[expose] public section

namespace Papers.arxiv_2402_13090

/-! ### 1. Characterization and multiplicative closure of 7-smooth numbers -/

/-- Exact prime-divisor characterization of `Nat.smoothNumbers 8`: a natural number `N` belongs to
`Nat.smoothNumbers 8` if and only if `N ≠ 0` and every prime factor `p ∣ N` satisfies `p ≤ 7`. -/
theorem mem_smoothNumbers_eight_iff {N : ℕ} :
    N ∈ Nat.smoothNumbers 8 ↔ N ≠ 0 ∧ ∀ p, p.Prime → p ∣ N → p ≤ 7 := by
  constructor
  · intro h
    refine ⟨Nat.ne_zero_of_mem_smoothNumbers h, fun p hp hdvd ↦ ?_⟩
    have hlt : p < 8 := Nat.mem_smoothNumbers'.mp h p hp hdvd
    omega
  · rintro ⟨_, hall⟩
    rw [Nat.mem_smoothNumbers']
    intro p hp hdvd
    have hle : p ≤ 7 := hall p hp hdvd
    omega

/-- Multiplicative closure of $7$-smooth numbers (`Nat.smoothNumbers 8`). -/
theorem mul_mem_smoothNumbers_eight {a b : ℕ}
    (ha : a ∈ Nat.smoothNumbers 8) (hb : b ∈ Nat.smoothNumbers 8) :
    a * b ∈ Nat.smoothNumbers 8 := by
  rw [mem_smoothNumbers_eight_iff] at ha hb ⊢
  refine ⟨mul_ne_zero ha.1 hb.1, fun p hp hdvd ↦ ?_⟩
  rcases hp.dvd_mul.mp hdvd with hpa | hpb
  · exact ha.2 p hp hpa
  · exact hb.2 p hp hpb

/-- Every power of two `2 ^ k` belongs to `Nat.smoothNumbers 8` ($7$-smooth numbers). -/
theorem pow_two_mem_smoothNumbers_eight (k : ℕ) :
    2 ^ k ∈ Nat.smoothNumbers 8 := by
  have h1 : 1 ∈ Nat.smoothNumbers 2 := Nat.mem_smoothNumbers_of_lt zero_lt_one one_lt_two
  have h2 : 2 ^ k * 1 ∈ Nat.smoothNumbers 3 :=
    Nat.pow_mul_mem_smoothNumbers (by decide : 2 ≠ 0) k h1
  rw [mul_one] at h2
  exact Nat.smoothNumbers_mono (by decide : 3 ≤ 8) h2

private lemma pow_mem_smoothNumbers_eight_of_le {p : ℕ} (hp0 : 0 < p) (hp7 : p ≤ 7) (k : ℕ) :
    p ^ k ∈ Nat.smoothNumbers 8 := by
  induction k with
  | zero =>
    rw [pow_zero]
    exact Nat.mem_smoothNumbers_of_lt zero_lt_one (by decide)
  | succ k ih =>
    rw [pow_succ]
    exact mul_mem_smoothNumbers_eight ih (Nat.mem_smoothNumbers_of_lt hp0 (by omega))

/-- Every product of prime powers `2 ^ a * 3 ^ b * 5 ^ c * 7 ^ d` lies in
`Nat.smoothNumbers 8`. -/
theorem primePow_prod_mem_smoothNumbers_eight (a b c d : ℕ) :
    2 ^ a * 3 ^ b * 5 ^ c * 7 ^ d ∈ Nat.smoothNumbers 8 :=
  mul_mem_smoothNumbers_eight
    (mul_mem_smoothNumbers_eight
      (mul_mem_smoothNumbers_eight (pow_two_mem_smoothNumbers_eight a)
        (pow_mem_smoothNumbers_eight_of_le (by decide) (by decide) b))
      (pow_mem_smoothNumbers_eight_of_le (by decide) (by decide) c))
    (pow_mem_smoothNumbers_eight_of_le (by decide) (by decide) d)

/-! ### 2. Radix-2 FFT signal-length selector and asymptotic rate preservation -/

/-- Minimal radix-$2$ (and hence $7$-smooth) data-trajectory length `2 ^ Nat.clog 2 (...)` above
`minPESignalLength n m L`. -/
def fftRadixTwoLength (n m L : ℕ) : ℕ :=
  2 ^ Nat.clog 2 (minPESignalLength n m L)

/-- Definitional unfolding of `fftRadixTwoLength`. -/
theorem fftRadixTwoLength_def (n m L : ℕ) :
    fftRadixTwoLength n m L = 2 ^ Nat.clog 2 (minPESignalLength n m L) :=
  rfl

@[simp, grind =]
theorem fftRadixTwoLength_zero_zero_zero : fftRadixTwoLength 0 0 0 = 1 := by
  rw [fftRadixTwoLength_def, minPESignalLength_def]
  norm_num

/-- `fftRadixTwoLength n m L` is always $7$-smooth (`∈ Nat.smoothNumbers 8`). -/
theorem fftRadixTwoLength_mem_smoothNumbers_eight (n m L : ℕ) :
    fftRadixTwoLength n m L ∈ Nat.smoothNumbers 8 := by
  rw [fftRadixTwoLength_def]
  exact pow_two_mem_smoothNumbers_eight _

/-- `fftRadixTwoLength n m L` always satisfies the persistency-of-excitation length lower bound
`minPESignalLength n m L ≤ fftRadixTwoLength n m L`. -/
theorem minPESignalLength_le_fftRadixTwoLength (n m L : ℕ) :
    minPESignalLength n m L ≤ fftRadixTwoLength n m L := by
  rw [fftRadixTwoLength_def]
  exact Nat.le_pow_clog Nat.one_lt_two _

/-- Minimality of `fftRadixTwoLength n m L` among all powers of two `2 ^ k`. -/
theorem fftRadixTwoLength_le_pow_two_iff {n m L k : ℕ} :
    fftRadixTwoLength n m L ≤ 2 ^ k ↔ minPESignalLength n m L ≤ 2 ^ k := by
  rw [fftRadixTwoLength_def, Nat.pow_le_pow_iff_right Nat.one_lt_two,
    Nat.clog_le_iff_le_pow Nat.one_lt_two]

/-- Tight factor-of-$2$ upper bound on `fftRadixTwoLength n m L` whenever
`1 ≤ minPESignalLength n m L`. -/
theorem fftRadixTwoLength_le_two_mul_minPESignalLength {n m L : ℕ}
    (hN : 1 ≤ minPESignalLength n m L) :
    fftRadixTwoLength n m L ≤ 2 * minPESignalLength n m L := by
  set M := minPESignalLength n m L
  rcases eq_or_lt_of_le hN with hM1 | hM_gt
  · rw [fftRadixTwoLength_def]
    change 2 ^ Nat.clog 2 M ≤ 2 * M
    rw [← hM1, Nat.clog_one_right]
    norm_num
  · have hc_pos : 0 < Nat.clog 2 M := Nat.clog_pos Nat.one_lt_two hM_gt
    have hnot : ¬ Nat.clog 2 M ≤ Nat.clog 2 M - 1 := by omega
    have hpred : 2 ^ (Nat.clog 2 M - 1) < M := by
      rw [Nat.clog_le_iff_le_pow Nat.one_lt_two] at hnot
      omega
    have hpow : 2 ^ Nat.clog 2 M = 2 * 2 ^ (Nat.clog 2 M - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hc_pos, pow_succ']
    rw [fftRadixTwoLength_def]
    change 2 ^ Nat.clog 2 M ≤ 2 * M
    omega

private lemma dftSignalCost_fftRadixTwoLength_sandwich {n m L : ℕ}
    (hM : 2 ≤ minPESignalLength n m L) :
    dftSignalCost (minPESignalLength n m L) (n + m) ≤
        dftSignalCost (fftRadixTwoLength n m L) (n + m) ∧
      dftSignalCost (fftRadixTwoLength n m L) (n + m) ≤
        4 * dftSignalCost (minPESignalLength n m L) (n + m) := by
  set M := minPESignalLength n m L
  set R := fftRadixTwoLength n m L
  have hlo : M ≤ R := minPESignalLength_le_fftRadixTwoLength n m L
  have hhi : R ≤ 2 * M := fftRadixTwoLength_le_two_mul_minPESignalLength (by omega)
  have hM1 : (1 : ℝ) < (M : ℝ) := by exact_mod_cast Nat.lt_of_lt_of_le Nat.one_lt_two hM
  have hM0 : (0 : ℝ) < (M : ℝ) := zero_lt_one.trans hM1
  have hR0 : (0 : ℝ) < (R : ℝ) := hM0.trans_le (by exact_mod_cast hlo)
  have hlog_pos : 0 < Real.log (M : ℝ) := Real.log_pos hM1
  have hlog_lo : Real.log (M : ℝ) ≤ Real.log (R : ℝ) :=
    Real.log_le_log hM0 (by exact_mod_cast hlo)
  have hlog_hi : Real.log (R : ℝ) ≤ 2 * Real.log (M : ℝ) := by
    have hR_sq : (R : ℝ) ≤ (M : ℝ) ^ 2 := by
      have hnat : R ≤ M ^ 2 := by nlinarith
      exact_mod_cast hnat
    calc
      Real.log (R : ℝ) ≤ Real.log ((M : ℝ) ^ 2) := Real.log_le_log hR0 hR_sq
      _ = 2 * Real.log (M : ℝ) := by rw [Real.log_pow]; norm_num
  have hnm : (0 : ℝ) ≤ ((n + m : ℕ) : ℝ) := Nat.cast_nonneg _
  refine ⟨?_, ?_⟩
  · rw [dftSignalCost_def, dftSignalCost_def]
    exact mul_le_mul (mul_le_mul_of_nonneg_right (by exact_mod_cast hlo) hnm) hlog_lo hlog_pos.le
      (mul_nonneg hR0.le hnm)
  · rw [dftSignalCost_def, dftSignalCost_def]
    have hhi_r : (R : ℝ) ≤ 2 * (M : ℝ) := by exact_mod_cast hhi
    calc
      (R : ℝ) * ((n + m : ℕ) : ℝ) * Real.log (R : ℝ)
        ≤ (2 * (M : ℝ)) * ((n + m : ℕ) : ℝ) * (2 * Real.log (M : ℝ)) :=
          mul_le_mul (mul_le_mul_of_nonneg_right hhi_r hnm) hlog_hi
            (hlog_pos.le.trans hlog_lo) (mul_nonneg (by positivity) hnm)
      _ = 4 * ((M : ℝ) * ((n + m : ℕ) : ℝ) * Real.log (M : ℝ)) := by ring

private lemma isTheta_of_sandwich_one_four {f g : ℕ → ℝ} (N₀ : ℕ)
    (hg : ∀ k ≥ N₀, 0 ≤ g k)
    (hlo : ∀ k ≥ N₀, g k ≤ f k) (hhi : ∀ k ≥ N₀, f k ≤ 4 * g k) :
    f =Θ[Filter.atTop] g := by
  refine ⟨Asymptotics.IsBigO.of_bound 4 (Filter.eventually_atTop.mpr ⟨N₀, fun k hk ↦ ?_⟩),
    Asymptotics.IsBigO.of_bound 1 (Filter.eventually_atTop.mpr ⟨N₀, fun k hk ↦ ?_⟩)⟩
  · rw [Real.norm_of_nonneg ((hg k hk).trans (hlo k hk)), Real.norm_of_nonneg (hg k hk)]
    exact hhi k hk
  · rw [Real.norm_of_nonneg (hg k hk), Real.norm_of_nonneg ((hg k hk).trans (hlo k hk)), one_mul]
    exact hlo k hk

/-- Choosing the $7$-smooth signal length `fftRadixTwoLength n m L` preserves the exact asymptotic
complexity `=Θ[Filter.atTop] dftMatVecCost n m L` as `n → ∞` for fixed `1 ≤ m` and `1 ≤ L`. -/
theorem dftSignalCost_fftRadixTwoLength_isTheta_dftMatVecCost_state {m L : ℕ}
    (hm : 1 ≤ m) (hL : 1 ≤ L) :
    (fun n : ℕ ↦ dftSignalCost (fftRadixTwoLength n m L) (n + m)) =Θ[Filter.atTop]
      (fun n : ℕ ↦ dftMatVecCost n m L) := by
  have hM : ∀ n ≥ 1, 2 ≤ minPESignalLength n m L := fun n hn ↦
    Nat.le_trans (by decide : 2 ≤ 3)
      ((three_le_minPEDecisionDim hn hm hL).trans (minPEDecisionDim_le_minPESignalLength hm hL))
  exact (isTheta_of_sandwich_one_four 1
    (fun n hn ↦ (dftSignalCost_pos (hM n hn) (by omega)).le)
    (fun n hn ↦ (dftSignalCost_fftRadixTwoLength_sandwich (hM n hn)).1)
    (fun n hn ↦ (dftSignalCost_fftRadixTwoLength_sandwich (hM n hn)).2)).trans
    (dftSignalCost_minPESignalLength_isTheta_dftMatVecCost_state hm hL)

/-- Choosing the $7$-smooth signal length `fftRadixTwoLength n m L` preserves the exact asymptotic
complexity `=Θ[Filter.atTop] dftMatVecCost n m L` as `m → ∞` for fixed `1 ≤ L` and any `n`. -/
theorem dftSignalCost_fftRadixTwoLength_isTheta_dftMatVecCost_input {n L : ℕ} (hL : 1 ≤ L) :
    (fun m : ℕ ↦ dftSignalCost (fftRadixTwoLength n m L) (n + m)) =Θ[Filter.atTop]
      (fun m : ℕ ↦ dftMatVecCost n m L) := by
  have hM : ∀ m ≥ 2, 2 ≤ minPESignalLength n m L := fun m hm ↦
    (hm.trans (input_le_minPEDecisionDim hL)).trans
      (minPEDecisionDim_le_minPESignalLength (by omega) hL)
  exact (isTheta_of_sandwich_one_four 2
    (fun m hm ↦ (dftSignalCost_pos (hM m hm) (by omega)).le)
    (fun m hm ↦ (dftSignalCost_fftRadixTwoLength_sandwich (hM m hm)).1)
    (fun m hm ↦ (dftSignalCost_fftRadixTwoLength_sandwich (hM m hm)).2)).trans
    (dftSignalCost_minPESignalLength_isTheta_dftMatVecCost_input hL)

/-- Choosing the $7$-smooth signal length `fftRadixTwoLength n m L` preserves the exact asymptotic
complexity `=Θ[Filter.atTop] dftMatVecCost n m L` as `L → ∞` for fixed `1 ≤ m` and any `n`. -/
theorem dftSignalCost_fftRadixTwoLength_isTheta_dftMatVecCost_horizon {n m : ℕ} (hm : 1 ≤ m) :
    (fun L : ℕ ↦ dftSignalCost (fftRadixTwoLength n m L) (n + m)) =Θ[Filter.atTop]
      (fun L : ℕ ↦ dftMatVecCost n m L) := by
  have hM : ∀ L ≥ 2, 2 ≤ minPESignalLength n m L := fun L hL ↦
    (hL.trans (horizon_le_minPEDecisionDim hm)).trans
      (minPEDecisionDim_le_minPESignalLength hm (by omega))
  exact (isTheta_of_sandwich_one_four 2
    (fun L hL ↦ (dftSignalCost_pos (hM L hL) (by omega)).le)
    (fun L hL ↦ (dftSignalCost_fftRadixTwoLength_sandwich (hM L hL)).1)
    (fun L hL ↦ (dftSignalCost_fftRadixTwoLength_sandwich (hM L hL)).2)).trans
    (dftSignalCost_minPESignalLength_isTheta_dftMatVecCost_horizon hm)

/-! ### 3. Benchmark instantiations and 7-smooth vs radix-2 savings -/

/-- The concrete shift-register benchmark data length `N = 7 = minPESignalLength 2 1 2` is itself
$7$-smooth (`7 ∈ Nat.smoothNumbers 8`). -/
theorem shiftData_length_mem_smoothNumbers_eight :
    7 ∈ Nat.smoothNumbers 8 ∧ minPESignalLength 2 1 2 = 7 :=
  ⟨Nat.mem_smoothNumbers_of_lt (by decide) (by decide), by decide⟩

/-- For state dimension `n = 100`, input dimension `m = 50`, and horizon `L = 50` (where
`minPESignalLength 100 50 50 = 7649` and `fftRadixTwoLength 100 50 50 = 8192`), the $7$-smooth
length `7680 = 2 ^ 9 * 3 ^ 1 * 5 ^ 1 * 7 ^ 0` lies in `Nat.smoothNumbers 8` while strictly
improving upon radix-$2$ padding (`7649 ≤ 7680 < 8192`). -/
theorem simulationDim_exists_strict_smoothNumbers_eight_lt_radixTwo :
    7680 ∈ Nat.smoothNumbers 8 ∧
      minPESignalLength 100 50 50 ≤ 7680 ∧
      7680 < fftRadixTwoLength 100 50 50 := by
  have hmem : 7680 ∈ Nat.smoothNumbers 8 := by
    have h := primePow_prod_mem_smoothNumbers_eight 9 1 1 0
    norm_num at h
    exact h
  have hpe : minPESignalLength 100 50 50 = 7649 := by
    rw [minPESignalLength_def]
  have hrad : fftRadixTwoLength 100 50 50 = 8192 := by
    have hle : fftRadixTwoLength 100 50 50 ≤ 2 ^ 13 := by
      rw [fftRadixTwoLength_le_pow_two_iff, hpe]
      norm_num
    have hgt : ¬ fftRadixTwoLength 100 50 50 ≤ 2 ^ 12 := by
      rw [fftRadixTwoLength_le_pow_two_iff, hpe]
      norm_num
    rw [fftRadixTwoLength_def] at hle hgt ⊢
    have hc_le : Nat.clog 2 (minPESignalLength 100 50 50) ≤ 13 :=
      (Nat.pow_le_pow_iff_right Nat.one_lt_two).mp hle
    have hc_gt : ¬ Nat.clog 2 (minPESignalLength 100 50 50) ≤ 12 := fun h12 ↦
      hgt ((Nat.pow_le_pow_iff_right Nat.one_lt_two).mpr h12)
    have hc_eq : Nat.clog 2 (minPESignalLength 100 50 50) = 13 := by omega
    rw [hc_eq]
    norm_num
  exact ⟨hmem, by omega, by omega⟩

end Papers.arxiv_2402_13090
