module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Nadhir Ben Rached, Håkon Hoel, and Johannes Vincent Meo, "A Fast and Accurate Numerical Method for
the Left Tail of Sums of Independent Random Variables", arXiv:2405.01465 (v1),
https://arxiv.org/abs/2405.01465. Original paper copyright (c) 2024 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Papers.arxiv_2405_01465.DirectRounding
public import Papers.arxiv_2405_01465.FFTRounding
public import Papers.arxiv_2405_01465.NewtonCotesQuadrature
public import Papers.arxiv_2405_01465.QuadratureConvergence

/-!
# Iterated FFT-Based Convolution Error Bounds and Computational Complexity

This module formalizes Lemma 4 (iterated FFT-based discrete linear convolution rounding error),
Theorem 3 (combined quadrature and FFT rounding error), Theorem 4 (computational cost comparison
between direct and FFT-based convolution), and Equations (15)--(16) from Sections 3.1--3.2
(lines 630--771) of Ben Rached, Hoel, and Meo (arXiv:2405.01465v1), together with unconditional
non-vacuity witnesses and source-discrepancy adjustments documented in
`Papers/arxiv_2405_01465/README.md` (`## Formalization Notes`).
-/

public section

namespace Papers.arxiv_2405_01465

open scoped BigOperators

/-! ### 4. Lemma 4 and Theorem 3: Iterated FFT-Based Convolution and Total Error -/

/-- Iterative binary-doubling floating-point evaluation of $\bar{f}^{\circledast 2^m}$ via
repeated pairwise FFT-based discrete linear convolutions (Equation (6) and Lemma 4,
lines 294--300 and 630--642). -/
def IsFloatFFTBinaryDoublingConv (ε h : ℝ) (fBar : ℕ → ℝ) (N k : ℕ) (h2Nk : 2 * N < 2 ^ k) :
    ℕ → (ℕ → ℝ) → Prop
  | 0, u_hat => ∀ j ≤ N, u_hat j = fBar j
  | ℓ + 1, u_hat =>
      ∃ u_prev : ℕ → ℝ,
        IsFloatFFTBinaryDoublingConv ε h fBar N k h2Nk ℓ u_prev ∧
        IsFloatFFTConvStep ε h u_prev N k h2Nk u_hat

/-- Definitional expansion of `IsFloatFFTBinaryDoublingConv`. -/
theorem isFloatFFTBinaryDoublingConv_def (ε h : ℝ) (fBar : ℕ → ℝ) (N k : ℕ)
    (h2Nk : 2 * N < 2 ^ k) (ℓ : ℕ) (u_hat : ℕ → ℝ) :
    IsFloatFFTBinaryDoublingConv ε h fBar N k h2Nk ℓ u_hat =
      match ℓ with
      | 0 => ∀ j ≤ N, u_hat j = fBar j
      | ℓ + 1 =>
          ∃ u_prev : ℕ → ℝ,
            IsFloatFFTBinaryDoublingConv ε h fBar N k h2Nk ℓ u_prev ∧
            IsFloatFFTConvStep ε h u_prev N k h2Nk u_hat := by
  cases ℓ <;> rw [IsFloatFFTBinaryDoublingConv]

/-- Base case $\ell = 0$ of `IsFloatFFTBinaryDoublingConv`. -/
@[simp, grind =]
theorem isFloatFFTBinaryDoublingConv_zero (ε h : ℝ) (fBar : ℕ → ℝ) (N k : ℕ)
    (h2Nk : 2 * N < 2 ^ k) (u_hat : ℕ → ℝ) :
    IsFloatFFTBinaryDoublingConv ε h fBar N k h2Nk 0 u_hat ↔ ∀ j ≤ N, u_hat j = fBar j := by
  rw [IsFloatFFTBinaryDoublingConv]

/-- Inductive step $\ell + 1$ of `IsFloatFFTBinaryDoublingConv`. -/
@[simp, grind =]
theorem isFloatFFTBinaryDoublingConv_succ (ε h : ℝ) (fBar : ℕ → ℝ) (N k : ℕ)
    (h2Nk : 2 * N < 2 ^ k) (ℓ : ℕ) (u_hat : ℕ → ℝ) :
    IsFloatFFTBinaryDoublingConv ε h fBar N k h2Nk (ℓ + 1) u_hat ↔
      ∃ u_prev : ℕ → ℝ,
        IsFloatFFTBinaryDoublingConv ε h fBar N k h2Nk ℓ u_prev ∧
        IsFloatFFTConvStep ε h u_prev N k h2Nk u_hat := by
  rw [IsFloatFFTBinaryDoublingConv]

/-- Exact `binaryDoublingConv` satisfies `IsFloatFFTBinaryDoublingConv` for any
$\varepsilon \ge 0$. -/
theorem isFloatFFTBinaryDoublingConv_exact {ε : ℝ} (hε : 0 ≤ ε) (h : ℝ) (fBar : ℕ → ℝ)
    {N k : ℕ} (h2Nk : 2 * N < 2 ^ k) (ℓ : ℕ) :
    IsFloatFFTBinaryDoublingConv ε h fBar N k h2Nk ℓ (binaryDoublingConv h fBar ℓ) := by
  induction ℓ with
  | zero => rw [isFloatFFTBinaryDoublingConv_zero]; intro j _; rw [binaryDoublingConv_zero]
  | succ ℓ ih =>
    rw [isFloatFFTBinaryDoublingConv_succ, binaryDoublingConv_succ]
    exact ⟨binaryDoublingConv h fBar ℓ, ih,
      isFloatFFTConvStep_exact hε h (binaryDoublingConv h fBar ℓ) h2Nk⟩

private theorem sum_range_ite_le {N m : ℕ} (hm : m ≤ N) (g : ℕ → ℝ) :
    (∑ i ∈ Finset.range (N + 1), if i ≤ m then g i else 0) =
      ∑ i ∈ Finset.range (m + 1), g i := by
  have hsp : Finset.range (N + 1) = Finset.range (m + 1) ∪ Finset.Ico (m + 1) (N + 1) := by
    ext i; simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]; omega
  rw [hsp, Finset.sum_union (Finset.disjoint_left.mpr fun i hi1 hi2 ↦ by
    simp only [Finset.mem_range, Finset.mem_Ico] at hi1 hi2; omega)]
  have hz : ∑ i ∈ Finset.Ico (m + 1) (N + 1), (if i ≤ m then g i else 0) = 0 :=
    Finset.sum_eq_zero fun i hi ↦ by
      have : ¬ i ≤ m := by simp only [Finset.mem_Ico] at hi; omega
      simp [this]
  rw [hz, add_zero]
  exact Finset.sum_congr rfl fun i hi ↦ by simp [Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)]

private theorem sum_Ico_ite_le {N i : ℕ} (hi : i ≤ N) (g : ℕ → ℝ) :
    (∑ j ∈ Finset.range (N + 1), if i ≤ j then g j else 0) =
      ∑ j ∈ Finset.Ico i (N + 1), g j := by
  have hsp : Finset.range (N + 1) = Finset.range i ∪ Finset.Ico i (N + 1) := by
    ext j; simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]; omega
  rw [hsp, Finset.sum_union (Finset.disjoint_left.mpr fun j hj1 hj2 ↦ by
    simp only [Finset.mem_range, Finset.mem_Ico] at hj1 hj2; omega)]
  have hz : ∑ j ∈ Finset.range i, (if i ≤ j then g j else 0) = 0 :=
    Finset.sum_eq_zero fun j hj ↦ by
      have : ¬ i ≤ j := by simp only [Finset.mem_range] at hj; omega
      simp [this]
  rw [hz, zero_add]
  exact Finset.sum_congr rfl fun j hj ↦ by simp [(Finset.mem_Ico.mp hj).1]

private theorem sum_shift_le_of_nonneg {b : ℕ → ℝ} {N i : ℕ} (hb : ∀ j ≤ N, 0 ≤ b j) :
    ∑ j ∈ Finset.Ico i (N + 1), b (j - i) ≤ ∑ s ∈ Finset.range (N + 1), b s := by
  have hshift : ∑ j ∈ Finset.Ico i (N + 1), b (j - i) =
      ∑ s ∈ Finset.range (N + 1 - i), b s := by
    refine Finset.sum_nbij (fun j ↦ j - i)
      (fun j hj ↦ by simp only [Finset.mem_Ico, Finset.mem_range] at hj ⊢; omega)
      (fun j₁ hj₁ j₂ hj₂ h_eq ↦ by
        dsimp only at h_eq; rw [Finset.mem_coe, Finset.mem_Ico] at hj₁ hj₂; omega)
      (fun s hs ↦ by
        rw [Finset.mem_coe, Finset.mem_range] at hs
        exact ⟨s + i, by rw [Finset.mem_coe, Finset.mem_Ico]; exact ⟨Nat.le_add_left i s, by omega⟩,
          Nat.add_sub_cancel s i⟩)
      (fun _ _ ↦ rfl)
  rw [hshift]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
    (fun s hs _ ↦ hb s (Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)))

private theorem sum_rev_le_of_nonneg {a : ℕ → ℝ} {N j : ℕ} (hj : j ≤ N)
    (ha : ∀ s ≤ N, 0 ≤ a s) :
    ∑ s ∈ Finset.range (j + 1), a (j - s) ≤ ∑ s ∈ Finset.range (N + 1), a s := by
  have hrev : ∑ s ∈ Finset.range (j + 1), a (j - s) = ∑ s ∈ Finset.range (j + 1), a s := by
    refine Finset.sum_nbij (fun s ↦ j - s)
      (fun s hs ↦ by simp only [Finset.mem_range] at hs ⊢; omega)
      (fun s₁ hs₁ s₂ hs₂ heq ↦ by
        dsimp only at heq; rw [Finset.mem_coe, Finset.mem_range] at hs₁ hs₂; omega)
      (fun t ht ↦ by
        rw [Finset.mem_coe, Finset.mem_range] at ht
        exact ⟨j - t, by rw [Finset.mem_coe, Finset.mem_range]; omega, by dsimp only; omega⟩)
      (fun _ _ ↦ rfl)
  rw [hrev]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.succ_le_succ hj))
    (fun s hs _ ↦ ha s (Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)))

/-- Discrete $\ell^1$ submultiplicativity for non-negative grid sequences on $\{0, \ldots, N\}$:
$\sum_{j=0}^N (a \circledast b)_j \le h \left(\sum_{j=0}^N a_j\right) \left(\sum_{j=0}^N b_j\right)$
(cf. line 670; see `README.md` `## Formalization Notes` for the step-size factor $h$). -/
theorem sum_discreteConv_le {h : ℝ} (hh : 0 ≤ h) {a b : ℕ → ℝ} {N : ℕ}
    (ha : ∀ j ≤ N, 0 ≤ a j) (hb : ∀ j ≤ N, 0 ≤ b j) :
    ∑ j ∈ Finset.range (N + 1), discreteConv h a b j ≤
      h * (∑ i ∈ Finset.range (N + 1), a i) * (∑ i ∈ Finset.range (N + 1), b i) := by
  simp_rw [discreteConv_apply]
  rw [← Finset.mul_sum, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hh
  have hswap : (∑ j ∈ Finset.range (N + 1), ∑ i ∈ Finset.range (j + 1), a i * b (j - i)) =
      ∑ i ∈ Finset.range (N + 1), ∑ j ∈ Finset.Ico i (N + 1), a i * b (j - i) := by
    rw [Finset.sum_congr rfl fun j hj ↦
      (sum_range_ite_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)) _).symm,
      Finset.sum_comm]
    exact Finset.sum_congr rfl fun i hi ↦
      sum_Ico_ite_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)) _
  rw [hswap, Finset.sum_mul]
  refine Finset.sum_le_sum fun i hi ↦ ?_
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (sum_shift_le_of_nonneg hb)
    (ha i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)))

/-- $\ell^1$ bound for binary-doubling powers $\bar{f}^{\circledast 2^m}$:
$\sum_{j=0}^N \bar{f}^{\circledast 2^m}(x_j) \le
h^{2^m - 1} \left(\sum_{j=0}^N \bar{f}(x_j)\right)^{2^m}$. -/
theorem sum_binaryDoublingConv_le {h : ℝ} (hh : 0 ≤ h) {fBar : ℕ → ℝ} {N : ℕ}
    (hf : ∀ j ≤ N, 0 ≤ fBar j) (m : ℕ) :
    ∑ j ∈ Finset.range (N + 1), binaryDoublingConv h fBar m j ≤
      h ^ (2 ^ m - 1) * (∑ j ∈ Finset.range (N + 1), fBar j) ^ (2 ^ m) := by
  induction m with
  | zero => simp [binaryDoublingConv_zero]
  | succ m ih =>
    rw [binaryDoublingConv_succ]
    have hnonneg : ∀ j ≤ N, 0 ≤ binaryDoublingConv h fBar m j := fun j hj ↦ by
      rw [binaryDoublingConv_eq_iteratedDiscreteConv]
      exact iteratedDiscreteConv_nonneg hh (fun i hi ↦ hf i (le_trans hi hj)) _
    have hsum_nonneg : 0 ≤ ∑ j ∈ Finset.range (N + 1), binaryDoublingConv h fBar m j :=
      Finset.sum_nonneg fun j hj ↦ hnonneg j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
    have hF_nonneg : 0 ≤ ∑ j ∈ Finset.range (N + 1), fBar j :=
      Finset.sum_nonneg fun j hj ↦ hf j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
    have hpow_rhs_nonneg : 0 ≤ h ^ (2 ^ m - 1) * (∑ j ∈ Finset.range (N + 1), fBar j) ^ (2 ^ m) :=
      by positivity
    calc
      ∑ j ∈ Finset.range (N + 1),
          discreteConv h (binaryDoublingConv h fBar m) (binaryDoublingConv h fBar m) j
          ≤ h * (∑ j ∈ Finset.range (N + 1), binaryDoublingConv h fBar m j) *
              (∑ j ∈ Finset.range (N + 1), binaryDoublingConv h fBar m j) :=
            sum_discreteConv_le hh hnonneg hnonneg
      _ ≤ h * (h ^ (2 ^ m - 1) * (∑ j ∈ Finset.range (N + 1), fBar j) ^ (2 ^ m)) *
            (h ^ (2 ^ m - 1) * (∑ j ∈ Finset.range (N + 1), fBar j) ^ (2 ^ m)) := by gcongr
      _ = h ^ (2 ^ (m + 1) - 1) * (∑ j ∈ Finset.range (N + 1), fBar j) ^ (2 ^ (m + 1)) := by
            have hpow_exp : 1 + (2 ^ m - 1) + (2 ^ m - 1) = 2 ^ (m + 1) - 1 := by
              have h1 : 1 ≤ 2 ^ m := Nat.one_le_two_pow
              have h2 : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by rw [pow_succ']; omega
              omega
            have hpow_sum : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by rw [pow_succ']; omega
            rw [← hpow_exp, hpow_sum, pow_add, pow_add, pow_one, pow_add]; ring

/-- For $N = 2^r$, the zero-padded FFT transform exponent
$k = \lceil \log_2(N + 1) \rceil + 1$ equals $r + 2$ (Erratum 4). -/
theorem clog_two_pow_add_one_add_one (r : ℕ) :
    Nat.clog 2 (2 ^ r + 1) + 1 = r + 2 := by
  have h1 : 2 ^ r < 2 ^ r + 1 := Nat.lt_succ_self _
  have h2 : 2 ^ r + 1 ≤ 2 ^ (r + 1) := by
    have : (1 : ℕ) ≤ 2 ^ r := Nat.one_le_two_pow
    rw [pow_succ']; omega
  have hclog_gt : r < Nat.clog 2 (2 ^ r + 1) := (Nat.lt_clog_iff_pow_lt (by omega)).mpr h1
  have hclog_le : Nat.clog 2 (2 ^ r + 1) ≤ r + 1 := (Nat.clog_le_iff_le_pow (by omega)).mpr h2
  omega

/-- Strict non-wraparound inequality $2 N < 2^k$ for $N = 2^r$ and
$k = \lceil \log_2(N + 1) \rceil + 1 = r + 2$ (Erratum 4). -/
theorem two_mul_two_pow_lt_two_pow_clog_succ (r : ℕ) :
    2 * 2 ^ r < 2 ^ (Nat.clog 2 (2 ^ r + 1) + 1) := by
  rw [clog_two_pow_add_one_add_one, show r + 2 = (r + 1) + 1 by omega, pow_succ', pow_succ']
  have : 1 ≤ 2 ^ r := Nat.one_le_two_pow
  omega

private theorem binaryDoublingConv_binaryDoublingConv (h : ℝ) (fBar : ℕ → ℝ) (ℓ i : ℕ) :
    binaryDoublingConv h (binaryDoublingConv h fBar ℓ) i =
      binaryDoublingConv h fBar (ℓ + i) := by
  induction i with
  | zero => simp [binaryDoublingConv_zero]
  | succ i ih => rw [binaryDoublingConv_succ, ih, ← Nat.add_assoc, ← binaryDoublingConv_succ]

private theorem binaryDoublingConv_congr_of_le {h : ℝ} {a b : ℕ → ℝ} {N : ℕ}
    (hab : ∀ j ≤ N, a j = b j) (i : ℕ) :
    ∀ j ≤ N, binaryDoublingConv h a i j = binaryDoublingConv h b i j := by
  induction i with
  | zero => intro j hj; simpa [binaryDoublingConv_zero] using hab j hj
  | succ i ih =>
    intro j hj
    rw [binaryDoublingConv_succ, binaryDoublingConv_succ, discreteConv_apply, discreteConv_apply]
    congr 1
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    have hsj : s ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
    rw [ih s (le_trans hsj hj), ih (j - s) (le_trans (Nat.sub_le j s) hj)]

private theorem sum_abs_discreteConv_le {h : ℝ} (hh : 0 ≤ h) (a b : ℕ → ℝ) (N : ℕ) :
    ∑ j ∈ Finset.range (N + 1), |discreteConv h a b j| ≤
      h * (∑ i ∈ Finset.range (N + 1), |a i|) * (∑ i ∈ Finset.range (N + 1), |b i|) := by
  calc
    ∑ j ∈ Finset.range (N + 1), |discreteConv h a b j|
        ≤ ∑ j ∈ Finset.range (N + 1), discreteConv h (fun i ↦ |a i|) (fun i ↦ |b i|) j := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          simp only [discreteConv_apply, abs_mul, abs_of_nonneg hh]
          exact mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans_eq
            (Finset.sum_congr rfl fun i _ ↦ abs_mul _ _)) hh
    _ ≤ h * (∑ i ∈ Finset.range (N + 1), |a i|) * (∑ i ∈ Finset.range (N + 1), |b i|) :=
          sum_discreteConv_le hh (fun _ _ ↦ abs_nonneg _) (fun _ _ ↦ abs_nonneg _)

private theorem sum_abs_binaryDoublingConv_le {h M : ℝ} (hh : 0 ≤ h) (hM : 0 ≤ M)
    {w : ℕ → ℝ} {N : ℕ} (hw : ∑ s ∈ Finset.range (N + 1), |w s| ≤ M) (i : ℕ) :
    ∑ j ∈ Finset.range (N + 1), |binaryDoublingConv h w i j| ≤
      h ^ (2 ^ i - 1) * M ^ (2 ^ i) := by
  induction i with
  | zero => simpa [binaryDoublingConv_zero] using hw
  | succ i ih =>
    rw [binaryDoublingConv_succ]
    have hMi_nonneg : 0 ≤ h ^ (2 ^ i - 1) * M ^ (2 ^ i) := by positivity
    calc
      ∑ j ∈ Finset.range (N + 1),
          |discreteConv h (binaryDoublingConv h w i) (binaryDoublingConv h w i) j|
          ≤ h * (∑ s ∈ Finset.range (N + 1), |binaryDoublingConv h w i s|) *
              (∑ s ∈ Finset.range (N + 1), |binaryDoublingConv h w i s|) :=
            sum_abs_discreteConv_le hh _ _ N
      _ ≤ h * (h ^ (2 ^ i - 1) * M ^ (2 ^ i)) * (h ^ (2 ^ i - 1) * M ^ (2 ^ i)) := by gcongr
      _ = h ^ (2 ^ (i + 1) - 1) * M ^ (2 ^ (i + 1)) := by
            have h1 : 1 ≤ 2 ^ i := Nat.one_le_two_pow
            have h2 : 2 ^ (i + 1) = 2 ^ i + 2 ^ i := by rw [pow_succ']; omega
            have he1 : h ^ (1 + (2 ^ i - 1) + (2 ^ i - 1)) = h ^ (2 ^ (i + 1) - 1) :=
              congrArg (h ^ ·) (by omega)
            rw [← he1, h2, pow_add, pow_add, pow_one, pow_add]; ring

private theorem abs_discreteConv_sub_self_le {h Δ : ℝ} (hh : 0 ≤ h) (hΔ : 0 ≤ Δ)
    {a b : ℕ → ℝ} {N j : ℕ} (hj : j ≤ N) (hab : ∀ s ≤ N, |a s - b s| ≤ Δ) :
    |discreteConv h a a j - discreteConv h b b j| ≤
      h * Δ * ((∑ s ∈ Finset.range (N + 1), |a s|) +
        (∑ s ∈ Finset.range (N + 1), |b s|)) := by
  rw [discreteConv_apply, discreteConv_apply, ← mul_sub, abs_mul, abs_of_nonneg hh,
    ← Finset.sum_sub_distrib, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hh
  calc
    |∑ s ∈ Finset.range (j + 1), (a s * a (j - s) - b s * b (j - s))|
        ≤ ∑ s ∈ Finset.range (j + 1), |a s * a (j - s) - b s * b (j - s)| :=
          Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ s ∈ Finset.range (j + 1), (Δ * |a (j - s)| + |b s| * Δ) := by
          refine Finset.sum_le_sum fun s hs ↦ ?_
          have hsj : s ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
          rw [show a s * a (j - s) - b s * b (j - s) =
              (a s - b s) * a (j - s) + b s * (a (j - s) - b (j - s)) by ring]
          refine (abs_add_le _ _).trans ?_
          rw [abs_mul, abs_mul]
          exact add_le_add
            (mul_le_mul_of_nonneg_right (hab s (le_trans hsj hj)) (abs_nonneg _))
            (mul_le_mul_of_nonneg_left (hab (j - s) (le_trans (Nat.sub_le j s) hj)) (abs_nonneg _))
    _ = Δ * ((∑ s ∈ Finset.range (j + 1), |a (j - s)|) +
          (∑ s ∈ Finset.range (j + 1), |b s|)) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, mul_comm _ Δ, mul_add]
    _ ≤ Δ * ((∑ s ∈ Finset.range (N + 1), |a s|) +
          (∑ s ∈ Finset.range (N + 1), |b s|)) :=
          mul_le_mul_of_nonneg_left
            (add_le_add (sum_rev_le_of_nonneg hj (fun _ _ ↦ abs_nonneg _))
              (Finset.sum_le_sum_of_subset_of_nonneg
                (Finset.range_mono (Nat.succ_le_succ hj)) (fun _ _ _ ↦ abs_nonneg _))) hΔ

private theorem binaryDoublingConv_sub_le {h Δ M : ℝ} (hh : 0 ≤ h) (hΔ : 0 ≤ Δ) (hM : 0 ≤ M)
    {w w_hat : ℕ → ℝ} {N : ℕ}
    (hw_diff : ∀ s ≤ N, |w_hat s - w s| ≤ Δ)
    (hw_l1 : ∑ s ∈ Finset.range (N + 1), |w s| ≤ M)
    (hwhat_l1 : ∑ s ∈ Finset.range (N + 1), |w_hat s| ≤ M) (i : ℕ) :
    ∀ j ≤ N,
      |binaryDoublingConv h w_hat i j - binaryDoublingConv h w i j| ≤
        (2 ^ i : ℝ) * h ^ (2 ^ i - 1) * Δ * M ^ (2 ^ i - 1) := by
  induction i with
  | zero => intro j hj; simpa [binaryDoublingConv_zero] using hw_diff j hj
  | succ i ih =>
    intro j hj
    set a := binaryDoublingConv h w_hat i
    set b := binaryDoublingConv h w i
    set Δ_i : ℝ := (2 ^ i : ℝ) * h ^ (2 ^ i - 1) * Δ * M ^ (2 ^ i - 1)
    set M_i : ℝ := h ^ (2 ^ i - 1) * M ^ (2 ^ i)
    have hΔi_nonneg : 0 ≤ Δ_i := by dsimp [Δ_i]; positivity
    have h1 : 1 ≤ 2 ^ i := Nat.one_le_two_pow
    have h2 : 2 ^ (i + 1) = 2 ^ i + 2 ^ i := by rw [pow_succ']; omega
    have he1 : h ^ (1 + (2 ^ i - 1) + (2 ^ i - 1)) = h ^ (2 ^ (i + 1) - 1) :=
      congrArg (h ^ ·) (by omega)
    have he2 : M ^ ((2 ^ i - 1) + 2 ^ i) = M ^ (2 ^ (i + 1) - 1) :=
      congrArg (M ^ ·) (by omega)
    rw [binaryDoublingConv_succ, binaryDoublingConv_succ]
    calc
      |discreteConv h a a j - discreteConv h b b j|
          ≤ h * Δ_i * ((∑ s ∈ Finset.range (N + 1), |a s|) +
              (∑ s ∈ Finset.range (N + 1), |b s|)) :=
            abs_discreteConv_sub_self_le hh hΔi_nonneg hj ih
      _ ≤ h * Δ_i * (M_i + M_i) := by
            have ha := sum_abs_binaryDoublingConv_le hh hM hwhat_l1 i
            have hb := sum_abs_binaryDoublingConv_le hh hM hw_l1 i
            gcongr
      _ = (2 ^ (i + 1) : ℝ) * h ^ (2 ^ (i + 1) - 1) * Δ * M ^ (2 ^ (i + 1) - 1) := by
            dsimp [Δ_i, M_i]
            rw [← he1, ← he2, pow_add, pow_add, pow_one, pow_add, pow_succ]; ring

private theorem pow_add_mul_le {X Y ε : ℝ} (hX : 0 ≤ X) (hY : 0 ≤ Y) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (d : ℕ) :
    (X + Y * ε) ^ d ≤ X ^ d + (2 * (X + Y)) ^ d * ε := by
  induction d with
  | zero => simp [hε0]
  | succ d ih =>
    have hXY : 0 ≤ X + Y * ε := by positivity
    have h2XY : 0 ≤ 2 * (X + Y) := by positivity
    calc
      (X + Y * ε) ^ (d + 1)
          = (X + Y * ε) * (X + Y * ε) ^ d := by rw [pow_succ']
      _ ≤ (X + Y * ε) * (X ^ d + (2 * (X + Y)) ^ d * ε) := mul_le_mul_of_nonneg_left ih hXY
      _ = X ^ (d + 1) +
            (X * (2 * (X + Y)) ^ d + Y * X ^ d + Y * (2 * (X + Y)) ^ d * ε) * ε := by
            rw [pow_succ']; ring
      _ ≤ X ^ (d + 1) +
            (X * (2 * (X + Y)) ^ d + Y * (2 * (X + Y)) ^ d + Y * (2 * (X + Y)) ^ d * 1) * ε := by
            have hXd_le : X ^ d ≤ (2 * (X + Y)) ^ d := pow_le_pow_left₀ hX (by linarith) d
            have hε_term : Y * (2 * (X + Y)) ^ d * ε ≤ Y * (2 * (X + Y)) ^ d * 1 :=
              mul_le_mul_of_nonneg_left hε1 (by positivity)
            have hYX : Y * X ^ d ≤ Y * (2 * (X + Y)) ^ d := mul_le_mul_of_nonneg_left hXd_le hY
            gcongr
      _ ≤ X ^ (d + 1) + (2 * (X + Y) * (2 * (X + Y)) ^ d) * ε := by
            have hcoeff :
                X * (2 * (X + Y)) ^ d + Y * (2 * (X + Y)) ^ d + Y * (2 * (X + Y)) ^ d * 1 ≤
                  2 * (X + Y) * (2 * (X + Y)) ^ d := by
              nlinarith [pow_nonneg h2XY d]
            gcongr
      _ = X ^ (d + 1) + (2 * (X + Y)) ^ (d + 1) * ε := by rw [pow_succ']; ring

private theorem isFloatFFTBinaryDoublingConv_iff_exists_seq {ε h : ℝ} {fBar : ℕ → ℝ}
    {N k : ℕ} {h2Nk : 2 * N < 2 ^ k} {m : ℕ} {u_hat : ℕ → ℝ} :
    IsFloatFFTBinaryDoublingConv ε h fBar N k h2Nk m u_hat ↔
      ∃ u_seq : ℕ → ℕ → ℝ,
        u_seq m = u_hat ∧
        (∀ j ≤ N, u_seq 0 j = fBar j) ∧
        ∀ ℓ < m, IsFloatFFTConvStep ε h (u_seq ℓ) N k h2Nk (u_seq (ℓ + 1)) := by
  constructor
  · induction m generalizing u_hat with
    | zero =>
      intro hbd; rw [isFloatFFTBinaryDoublingConv_zero] at hbd
      exact ⟨fun _ ↦ u_hat, rfl, hbd, fun ℓ hℓ ↦ (Nat.not_lt_zero ℓ hℓ).elim⟩
    | succ m ih =>
      intro hbd; rw [isFloatFFTBinaryDoublingConv_succ] at hbd
      rcases hbd with ⟨u_prev, hprev, hstep⟩
      rcases ih hprev with ⟨s, rfl, hs0, hs_step⟩
      refine ⟨fun ℓ ↦ if ℓ ≤ m then s ℓ else u_hat, by simp,
        fun j hj ↦ by simpa using hs0 j hj, fun ℓ hℓ ↦ ?_⟩
      have hℓm : ℓ ≤ m := Nat.lt_succ_iff.mp hℓ
      simp only [hℓm, ↓reduceIte]
      by_cases hlt : ℓ + 1 ≤ m
      · simp only [hlt, ↓reduceIte]; exact hs_step ℓ (Nat.lt_of_succ_le hlt)
      · have hℓeq : ℓ = m := by omega
        subst hℓeq; simp only [Nat.not_succ_le_self, ↓reduceIte]; exact hstep
  · rintro ⟨u_seq, rfl, hs0, hs_step⟩
    induction m with
    | zero => rw [isFloatFFTBinaryDoublingConv_zero]; exact hs0
    | succ m ih =>
      rw [isFloatFFTBinaryDoublingConv_succ]
      exact ⟨u_seq m, ih (fun ℓ hℓ ↦ hs_step ℓ (Nat.lt_succ_of_lt hℓ)),
        hs_step m (Nat.lt_succ_self m)⟩

private theorem exists_fftBinaryDoubling_l1_and_err {h : ℝ} (hh : 0 ≤ h) {fBar : ℕ → ℝ}
    {N k : ℕ} (h2Nk : 2 * N < 2 ^ k) (hk_pos : 0 < k) (ℓ : ℕ) :
    ∃ Q_ℓ E_ℓ : ℝ, 0 < Q_ℓ ∧ 0 < E_ℓ ∧
      ∀ {ε : ℝ} {u_seq : ℕ → ℕ → ℝ},
        0 ≤ ε → 13 * (k : ℝ) * ε ≤ 1 →
        (∀ j ≤ N, u_seq 0 j = fBar j) →
        (∀ s < ℓ, IsFloatFFTConvStep ε h (u_seq s) N k h2Nk (u_seq (s + 1))) →
        (∑ j ∈ Finset.range (N + 1), |u_seq ℓ j|) ≤ Q_ℓ ∧
        ∀ j ≤ N, |u_seq ℓ j - binaryDoublingConv h fBar ℓ j| ≤ E_ℓ * ε := by
  induction ℓ with
  | zero =>
    let Q₀ : ℝ := (∑ j ∈ Finset.range (N + 1), |fBar j|) + 1
    refine ⟨Q₀, 1, by dsimp [Q₀]; positivity, zero_lt_one, fun {ε u_seq} _ _ hs0 _ ↦ ?_⟩
    refine ⟨?_, fun j hj ↦ ?_⟩
    · rw [Finset.sum_congr rfl fun j hj ↦ by
        rw [hs0 j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))]]
      dsimp [Q₀]; linarith
    · rw [hs0 j hj, binaryDoublingConv_zero, sub_self, abs_zero]; positivity
  | succ ℓ ih =>
    rcases ih with ⟨Q_ℓ, E_ℓ, hQ_pos, hE_pos, ih_spec⟩
    obtain ⟨C₈, hC8_pos, hC8_spec⟩ := abs_flFFTConvStep_sub_discreteConv_le h2Nk hh hQ_pos.le
    let W_ℓ : ℝ := ∑ j ∈ Finset.range (N + 1), |binaryDoublingConv h fBar ℓ j|
    have hW_nonneg : 0 ≤ W_ℓ := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    let E_next : ℝ := 18 * h * (k : ℝ) * Q_ℓ ^ 2 + C₈ * h + h * E_ℓ * (Q_ℓ + W_ℓ) + 1
    let Q_next : ℝ :=
      (∑ j ∈ Finset.range (N + 1), |binaryDoublingConv h fBar (ℓ + 1) j|) +
        ((N + 1 : ℕ) : ℝ) * E_next
    refine ⟨Q_next, E_next, by dsimp [Q_next, E_next]; positivity,
      by dsimp [E_next]; positivity, fun {ε u_seq} hε hkε hs0 hs_step ↦ ?_⟩
    have hε_le1 : ε ≤ 1 := by
      have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_pos
      nlinarith
    have hε2_le : ε ^ 2 ≤ ε := by nlinarith [sq_nonneg ε]
    obtain ⟨hQl1, hEl1⟩ := ih_spec hε hkε hs0 (fun s hs ↦ hs_step s (Nat.lt_succ_of_lt hs))
    have hstep_ℓ := hC8_spec hε hkε hQl1 (hs_step ℓ (Nat.lt_succ_self ℓ))
    have herr_next : ∀ j ≤ N,
        |u_seq (ℓ + 1) j - binaryDoublingConv h fBar (ℓ + 1) j| ≤ E_next * ε := by
      intro j hj
      have htri : |u_seq (ℓ + 1) j - binaryDoublingConv h fBar (ℓ + 1) j| ≤
          |u_seq (ℓ + 1) j - discreteConv h (u_seq ℓ) (u_seq ℓ) j| +
            |discreteConv h (u_seq ℓ) (u_seq ℓ) j -
              discreteConv h (binaryDoublingConv h fBar ℓ) (binaryDoublingConv h fBar ℓ) j| := by
        rw [binaryDoublingConv_succ,
          show u_seq (ℓ + 1) j -
              discreteConv h (binaryDoublingConv h fBar ℓ) (binaryDoublingConv h fBar ℓ) j =
            (u_seq (ℓ + 1) j - discreteConv h (u_seq ℓ) (u_seq ℓ) j) +
              (discreteConv h (u_seq ℓ) (u_seq ℓ) j -
                discreteConv h (binaryDoublingConv h fBar ℓ) (binaryDoublingConv h fBar ℓ) j) by
            ring]
        exact abs_add_le _ _
      have h1 : |u_seq (ℓ + 1) j - discreteConv h (u_seq ℓ) (u_seq ℓ) j| ≤
          (18 * h * (k : ℝ) * Q_ℓ ^ 2 + C₈ * h) * ε := by
        calc
          |u_seq (ℓ + 1) j - discreteConv h (u_seq ℓ) (u_seq ℓ) j|
              ≤ 18 * h * (k : ℝ) * ε * (∑ i ∈ Finset.range (N + 1), |u_seq ℓ i|) ^ 2 +
                  C₈ * h * ε ^ 2 := hstep_ℓ j hj
          _ ≤ 18 * h * (k : ℝ) * ε * Q_ℓ ^ 2 + C₈ * h * ε := by
                have hsq : (∑ i ∈ Finset.range (N + 1), |u_seq ℓ i|) ^ 2 ≤ Q_ℓ ^ 2 :=
                  pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) hQl1 2
                gcongr
          _ = (18 * h * (k : ℝ) * Q_ℓ ^ 2 + C₈ * h) * ε := by ring
      have h2 : |discreteConv h (u_seq ℓ) (u_seq ℓ) j -
            discreteConv h (binaryDoublingConv h fBar ℓ) (binaryDoublingConv h fBar ℓ) j| ≤
          h * E_ℓ * (Q_ℓ + W_ℓ) * ε := by
        calc
          |discreteConv h (u_seq ℓ) (u_seq ℓ) j -
              discreteConv h (binaryDoublingConv h fBar ℓ) (binaryDoublingConv h fBar ℓ) j|
              ≤ h * (E_ℓ * ε) * ((∑ s ∈ Finset.range (N + 1), |u_seq ℓ s|) +
                  (∑ s ∈ Finset.range (N + 1), |binaryDoublingConv h fBar ℓ s|)) :=
                abs_discreteConv_sub_self_le hh (by positivity) hj hEl1
          _ ≤ h * (E_ℓ * ε) * (Q_ℓ + W_ℓ) := by
                have hW_eq : ∑ s ∈ Finset.range (N + 1), |binaryDoublingConv h fBar ℓ s| = W_ℓ :=
                  rfl
                rw [hW_eq]; gcongr
          _ = h * E_ℓ * (Q_ℓ + W_ℓ) * ε := by ring
      have hsum_le :
          (18 * h * (k : ℝ) * Q_ℓ ^ 2 + C₈ * h) * ε + h * E_ℓ * (Q_ℓ + W_ℓ) * ε ≤
            E_next * ε := by
        dsimp [E_next]
        linarith [show (18 * h * (k : ℝ) * Q_ℓ ^ 2 + C₈ * h + h * E_ℓ * (Q_ℓ + W_ℓ) + 1) * ε =
          (18 * h * (k : ℝ) * Q_ℓ ^ 2 + C₈ * h) * ε + h * E_ℓ * (Q_ℓ + W_ℓ) * ε + ε by ring]
      linarith
    refine ⟨?_, herr_next⟩
    calc
      ∑ j ∈ Finset.range (N + 1), |u_seq (ℓ + 1) j|
          ≤ ∑ j ∈ Finset.range (N + 1),
              (|binaryDoublingConv h fBar (ℓ + 1) j| + E_next * ε) := by
            refine Finset.sum_le_sum fun j hj ↦ ?_
            have hjN : j ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
            have htri : |u_seq (ℓ + 1) j| - |binaryDoublingConv h fBar (ℓ + 1) j| ≤
                |u_seq (ℓ + 1) j - binaryDoublingConv h fBar (ℓ + 1) j| :=
              abs_sub_abs_le_abs_sub _ _
            linarith [herr_next j hjN]
      _ = (∑ j ∈ Finset.range (N + 1), |binaryDoublingConv h fBar (ℓ + 1) j|) +
            ((N + 1 : ℕ) : ℝ) * (E_next * ε) := by
            simp [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
      _ ≤ Q_next := by
            dsimp [Q_next]
            have h1 : E_next * ε ≤ E_next := by
              nlinarith [show 0 < E_next by dsimp [E_next]; positivity]
            have h2 : ((N + 1 : ℕ) : ℝ) * (E_next * ε) ≤ ((N + 1 : ℕ) : ℝ) * E_next :=
              mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)
            linarith

private theorem two_pow_mul_step_pow_le_max_one {γ : ℝ} (hγ : 0 < γ) {r i : ℕ}
    (hir : i ≤ r) (hh1 : meshStep γ (2 ^ r) ≤ 1) :
    (2 ^ i : ℝ) * (meshStep γ (2 ^ r)) ^ (2 ^ i - 1) ≤ max 1 γ := by
  have hh0 : 0 ≤ meshStep γ (2 ^ r) := meshStep_nonneg hγ.le (2 ^ r)
  rcases Nat.eq_zero_or_pos i with rfl | hipos
  · simp
  · have h2i_ge2 : 2 ≤ 2 ^ i := by
      calc 2 = 2 ^ 1 := (pow_one 2).symm
        _ ≤ 2 ^ i := Nat.pow_le_pow_right (by omega) hipos
    have hpow_le_h : (meshStep γ (2 ^ r)) ^ (2 ^ i - 1) ≤ meshStep γ (2 ^ r) := by
      rw [show 2 ^ i - 1 = (2 ^ i - 2) + 1 by omega, pow_succ]
      exact mul_le_of_le_one_left hh0 (pow_le_one₀ hh0 hh1)
    have h2i_le : (2 ^ i : ℝ) ≤ ((2 ^ r : ℕ) : ℝ) :=
      by exact_mod_cast Nat.pow_le_pow_right (by omega) hir
    have h2r_ne : ((2 ^ r : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by positivity)
    calc
      (2 ^ i : ℝ) * (meshStep γ (2 ^ r)) ^ (2 ^ i - 1)
          ≤ (2 ^ i : ℝ) * meshStep γ (2 ^ r) := mul_le_mul_of_nonneg_left hpow_le_h (by positivity)
      _ ≤ ((2 ^ r : ℕ) : ℝ) * meshStep γ (2 ^ r) := mul_le_mul_of_nonneg_right h2i_le hh0
      _ = γ := by rw [meshStep_def, mul_div_cancel₀ _ h2r_ne]
      _ ≤ max 1 γ := le_max_right 1 γ

private theorem roundingErrorFftBasedConv_step_lead {m r i k : ℕ} (hir : i ≤ r) (him : i < m)
    (h2Nk : 2 * 2 ^ r < 2 ^ k) {γ : ℝ} (hγ : 0 < γ) (hh1 : meshStep γ (2 ^ r) ≤ 1)
    {fBar : ℕ → ℝ} (hf_nonneg : ∀ j ≤ 2 ^ r, 0 ≤ fBar j) :
    let N : ℕ := 2 ^ r
    let h : ℝ := meshStep γ N
    ∃ c_i > 0, ∀ {ε : ℝ} {u_seq : ℕ → ℕ → ℝ},
      0 ≤ ε → 13 * (k : ℝ) * ε ≤ 1 →
      (∀ j ≤ N, u_seq 0 j = fBar j) →
      (∀ s < m, IsFloatFFTConvStep ε h (u_seq s) N k h2Nk (u_seq (s + 1))) →
      ∀ j ≤ N,
        |binaryDoublingConv h (u_seq (m - i)) i j -
          binaryDoublingConv h (discreteConv h (u_seq (m - 1 - i)) (u_seq (m - 1 - i))) i j| ≤
          18 * h * max 1 γ * (k : ℝ) * ε *
            (∑ s ∈ Finset.range (N + 1), fBar s) ^ (2 ^ m) +
          c_i * ε ^ 2 := by
  intro N h
  have hh0 : 0 ≤ h := meshStep_nonneg hγ.le N
  have hk_pos : 0 < k := Nat.pos_of_ne_zero fun hk0 ↦ by
    have : 1 ≤ 2 ^ r := Nat.one_le_two_pow
    rw [hk0, pow_zero] at h2Nk
    omega
  set ℓ : ℕ := m - 1 - i
  have hℓ_lt : ℓ < m := by dsimp [ℓ]; omega
  have hℓ1_eq : ℓ + 1 = m - i := by omega
  set F₁ : ℝ := ∑ s ∈ Finset.range (N + 1), fBar s
  have hF1_nonneg : 0 ≤ F₁ := Finset.sum_nonneg fun s hs ↦
    hf_nonneg s (Nat.lt_succ_iff.mp (Finset.mem_range.mp hs))
  obtain ⟨Q_ℓ, E_ℓ, hQ_pos, hE_pos, hℓ_spec⟩ :=
    exists_fftBinaryDoubling_l1_and_err hh0 (fBar := fBar) h2Nk hk_pos ℓ
  obtain ⟨C₈, hC8_pos, hC8_spec⟩ := abs_flFFTConvStep_sub_discreteConv_le h2Nk hh0 hQ_pos.le
  set X₀ : ℝ := F₁ ^ (2 ^ ℓ)
  set Y₀ : ℝ := ((N + 1 : ℕ) : ℝ) * E_ℓ
  set K₁ : ℝ := (2 * (X₀ + Y₀)) ^ 2
  set F_step : ℝ := F₁ ^ (2 ^ (ℓ + 1))
  set C_Δ : ℝ := 18 * h * (k : ℝ) * K₁ + C₈ * h + 1
  set K₂ : ℝ := K₁ + ((N + 1 : ℕ) : ℝ) * (18 * h * (k : ℝ) * F_step + C_Δ)
  set K₃ : ℝ := (2 * (F_step + K₂)) ^ (2 ^ i - 1)
  set P_i : ℝ := (2 ^ i : ℝ) * h ^ (2 ^ i - 1)
  set c_i : ℝ :=
    P_i * (18 * h * (k : ℝ) * F_step * K₃ + C_Δ * (F_step ^ (2 ^ i - 1) + K₃)) + 1
  have hX0_nonneg : 0 ≤ X₀ := by dsimp [X₀]; positivity
  have hY0_nonneg : 0 ≤ Y₀ := by dsimp [Y₀]; positivity
  have hFstep_nonneg : 0 ≤ F_step := by dsimp [F_step]; positivity
  have hCΔ_pos : 0 < C_Δ := by dsimp [C_Δ]; positivity
  have hK2_nonneg : 0 ≤ K₂ := by dsimp [K₂]; positivity
  refine ⟨c_i, by dsimp [c_i]; positivity, fun {ε u_seq} hε hkε hs0 hs_step j hj ↦ ?_⟩
  have hε_le1 : ε ≤ 1 := by
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_pos
    nlinarith
  have hε2_le : ε ^ 2 ≤ ε := by nlinarith [sq_nonneg ε]
  have hε3_le : ε ^ 3 ≤ ε ^ 2 := by nlinarith [sq_nonneg ε]
  obtain ⟨hQl1, hEl1⟩ := hℓ_spec hε hkε hs0 (fun s hs ↦ hs_step s (lt_trans hs hℓ_lt))
  have huℓ_nonneg : ∀ s ≤ N, 0 ≤ binaryDoublingConv h fBar ℓ s := fun s hs ↦ by
    rw [binaryDoublingConv_eq_iteratedDiscreteConv]
    exact iteratedDiscreteConv_nonneg hh0 (fun t ht ↦ hf_nonneg t (le_trans ht hs)) _
  have huℓ_sum_le : ∑ s ∈ Finset.range (N + 1), |u_seq ℓ s| ≤ X₀ + Y₀ * ε := by
    calc
      ∑ s ∈ Finset.range (N + 1), |u_seq ℓ s|
          ≤ ∑ s ∈ Finset.range (N + 1), (binaryDoublingConv h fBar ℓ s + E_ℓ * ε) := by
            refine Finset.sum_le_sum fun s hs ↦ ?_
            have hsN : s ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
            have htri : |u_seq ℓ s| - |binaryDoublingConv h fBar ℓ s| ≤
                |u_seq ℓ s - binaryDoublingConv h fBar ℓ s| := abs_sub_abs_le_abs_sub _ _
            rw [abs_of_nonneg (huℓ_nonneg s hsN)] at htri; linarith [hEl1 s hsN]
      _ = (∑ s ∈ Finset.range (N + 1), binaryDoublingConv h fBar ℓ s) + Y₀ * ε := by
            simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
              Y₀]; ring
      _ ≤ h ^ (2 ^ ℓ - 1) * F₁ ^ (2 ^ ℓ) + Y₀ * ε := by
            gcongr; exact sum_binaryDoublingConv_le hh0 hf_nonneg ℓ
      _ ≤ X₀ + Y₀ * ε := by
            have hh_pow : h ^ (2 ^ ℓ - 1) ≤ 1 := pow_le_one₀ hh0 hh1
            have hF_pow : 0 ≤ F₁ ^ (2 ^ ℓ) := pow_nonneg hF1_nonneg _
            dsimp [X₀]; nlinarith
  have huℓ_sq_le : (∑ s ∈ Finset.range (N + 1), |u_seq ℓ s|) ^ 2 ≤ F_step + K₁ * ε := by
    have h1 : (∑ s ∈ Finset.range (N + 1), |u_seq ℓ s|) ^ 2 ≤ (X₀ + Y₀ * ε) ^ 2 :=
      pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) huℓ_sum_le 2
    have h2 := pow_add_mul_le hX0_nonneg hY0_nonneg hε hε_le1 2
    have hX0_sq : X₀ ^ 2 = F_step := by dsimp [X₀, F_step]; rw [← pow_mul, ← pow_succ]
    linarith
  set w_hat := u_seq (m - i)
  set w := discreteConv h (u_seq ℓ) (u_seq ℓ)
  have hstep_ℓ : IsFloatFFTConvStep ε h (u_seq ℓ) N k h2Nk w_hat := by
    simpa [w_hat, hℓ1_eq] using hs_step ℓ hℓ_lt
  have hw_step := hC8_spec hε hkε hQl1 hstep_ℓ
  set Δ : ℝ := 18 * h * (k : ℝ) * ε * F_step + C_Δ * ε ^ 2
  have hΔ_nonneg : 0 ≤ Δ := by dsimp [Δ]; positivity
  have hw_diff : ∀ s ≤ N, |w_hat s - w s| ≤ Δ := fun s hs ↦ by
    calc
      |w_hat s - w s|
          ≤ 18 * h * (k : ℝ) * ε * (∑ t ∈ Finset.range (N + 1), |u_seq ℓ t|) ^ 2 +
              C₈ * h * ε ^ 2 := hw_step s hs
      _ ≤ 18 * h * (k : ℝ) * ε * (F_step + K₁ * ε) + C₈ * h * ε ^ 2 := by gcongr
      _ ≤ Δ := by
            dsimp [Δ, C_Δ]
            linarith [show 18 * h * (k : ℝ) * ε * (F_step + K₁ * ε) + C₈ * h * ε ^ 2 + ε ^ 2 =
              18 * h * (k : ℝ) * ε * F_step + (18 * h * (k : ℝ) * K₁ + C₈ * h + 1) * ε ^ 2 by ring,
              sq_nonneg ε]
  have hw_l1_k1 : ∑ s ∈ Finset.range (N + 1), |w s| ≤ F_step + K₁ * ε := by
    calc
      ∑ s ∈ Finset.range (N + 1), |w s|
          ≤ h * (∑ t ∈ Finset.range (N + 1), |u_seq ℓ t|) ^ 2 := by
            have h1 := sum_abs_discreteConv_le hh0 (u_seq ℓ) (u_seq ℓ) N
            linarith [show h * (∑ t ∈ Finset.range (N + 1), |u_seq ℓ t|) *
                (∑ t ∈ Finset.range (N + 1), |u_seq ℓ t|) =
              h * (∑ t ∈ Finset.range (N + 1), |u_seq ℓ t|) ^ 2 by ring]
      _ ≤ 1 * (F_step + K₁ * ε) := by
            have hsq_nonneg : 0 ≤ (∑ t ∈ Finset.range (N + 1), |u_seq ℓ t|) ^ 2 := sq_nonneg _
            gcongr
      _ = F_step + K₁ * ε := one_mul _
  have hw_l1 : ∑ s ∈ Finset.range (N + 1), |w s| ≤ F_step + K₂ * ε := by
    have hpos : 0 ≤ ((N + 1 : ℕ) : ℝ) * (18 * h * (k : ℝ) * F_step + C_Δ) * ε := by positivity
    have hK2_eq : F_step + K₂ * ε =
        F_step + K₁ * ε + ((N + 1 : ℕ) : ℝ) * (18 * h * (k : ℝ) * F_step + C_Δ) * ε := by
      dsimp [K₂]; ring
    linarith
  have hwhat_l1 : ∑ s ∈ Finset.range (N + 1), |w_hat s| ≤ F_step + K₂ * ε := by
    have hΔ_le : Δ ≤ (18 * h * (k : ℝ) * F_step + C_Δ) * ε := by
      have h1 : C_Δ * ε ^ 2 ≤ C_Δ * ε := mul_le_mul_of_nonneg_left hε2_le hCΔ_pos.le
      dsimp [Δ]; linarith [show (18 * h * (k : ℝ) * F_step + C_Δ) * ε =
        18 * h * (k : ℝ) * ε * F_step + C_Δ * ε by ring]
    calc
      ∑ s ∈ Finset.range (N + 1), |w_hat s|
          ≤ ∑ s ∈ Finset.range (N + 1), (|w s| + Δ) := by
            refine Finset.sum_le_sum fun s hs ↦ ?_
            have hsN : s ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
            have htri : |w_hat s| - |w s| ≤ |w_hat s - w s| := abs_sub_abs_le_abs_sub _ _
            linarith [hw_diff s hsN]
      _ = (∑ s ∈ Finset.range (N + 1), |w s|) + ((N + 1 : ℕ) : ℝ) * Δ := by
            simp [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
      _ ≤ (F_step + K₁ * ε) + ((N + 1 : ℕ) : ℝ) * ((18 * h * (k : ℝ) * F_step + C_Δ) * ε) := by
            gcongr
      _ = F_step + K₂ * ε := by dsimp [K₂]; ring
  set M : ℝ := F_step + K₂ * ε
  have hM_nonneg : 0 ≤ M := by dsimp [M]; positivity
  have hbd_diff := binaryDoublingConv_sub_le hh0 hΔ_nonneg hM_nonneg hw_diff hw_l1 hwhat_l1 i
  have hM_pow : M ^ (2 ^ i - 1) ≤ F_step ^ (2 ^ i - 1) + K₃ * ε :=
    pow_add_mul_le hFstep_nonneg hK2_nonneg hε hε_le1 (2 ^ i - 1)
  have hF_exp : F_step * F_step ^ (2 ^ i - 1) = F₁ ^ (2 ^ m) := by
    dsimp [F_step]
    have h2i_pos : 1 ≤ 2 ^ i := Nat.one_le_two_pow
    have hsub : m - i + i = m := Nat.sub_add_cancel him.le
    calc
      F₁ ^ (2 ^ (ℓ + 1)) * (F₁ ^ (2 ^ (ℓ + 1))) ^ (2 ^ i - 1)
          = F₁ ^ (2 ^ (m - i) * 1 + 2 ^ (m - i) * (2 ^ i - 1)) := by
            rw [hℓ1_eq, ← pow_mul, ← pow_add]; ring_nf
      _ = F₁ ^ (2 ^ (m - i) * (1 + (2 ^ i - 1))) := by rw [mul_add]
      _ = F₁ ^ (2 ^ (m - i) * 2 ^ i) := by congr 2; omega
      _ = F₁ ^ (2 ^ (m - i + i)) := by rw [← pow_add]
      _ = F₁ ^ (2 ^ m) := by rw [hsub]
  have hPi_le : P_i ≤ max 1 γ := two_pow_mul_step_pow_le_max_one hγ hir hh1
  have hlead_mul :
      P_i * (18 * h * (k : ℝ) * ε * F_step) * F_step ^ (2 ^ i - 1) ≤
        18 * h * max 1 γ * (k : ℝ) * ε * F₁ ^ (2 ^ m) := by
    calc
      P_i * (18 * h * (k : ℝ) * ε * F_step) * F_step ^ (2 ^ i - 1)
          = P_i * (18 * h * (k : ℝ) * ε * (F_step * F_step ^ (2 ^ i - 1))) := by ring
      _ = P_i * (18 * h * (k : ℝ) * ε * F₁ ^ (2 ^ m)) := by rw [hF_exp]
      _ ≤ (max 1 γ) * (18 * h * (k : ℝ) * ε * F₁ ^ (2 ^ m)) :=
            mul_le_mul_of_nonneg_right hPi_le (by positivity)
      _ = 18 * h * max 1 γ * (k : ℝ) * ε * F₁ ^ (2 ^ m) := by ring
  calc
    |binaryDoublingConv h (u_seq (m - i)) i j -
        binaryDoublingConv h (discreteConv h (u_seq (m - 1 - i)) (u_seq (m - 1 - i))) i j|
        ≤ P_i * Δ * M ^ (2 ^ i - 1) := hbd_diff j hj
    _ ≤ P_i * Δ * (F_step ^ (2 ^ i - 1) + K₃ * ε) := by gcongr
    _ = P_i * (18 * h * (k : ℝ) * ε * F_step) * F_step ^ (2 ^ i - 1) +
          P_i * (18 * h * (k : ℝ) * F_step * K₃ + C_Δ * F_step ^ (2 ^ i - 1)) * ε ^ 2 +
          P_i * (C_Δ * K₃) * ε ^ 3 := by dsimp [Δ]; ring
    _ ≤ 18 * h * max 1 γ * (k : ℝ) * ε * F₁ ^ (2 ^ m) +
          P_i * (18 * h * (k : ℝ) * F_step * K₃ + C_Δ * F_step ^ (2 ^ i - 1)) * ε ^ 2 +
          P_i * (C_Δ * K₃) * ε ^ 2 := by
          have hε3_term : P_i * (C_Δ * K₃) * ε ^ 3 ≤ P_i * (C_Δ * K₃) * ε ^ 2 :=
            mul_le_mul_of_nonneg_left hε3_le (by positivity)
          linarith
    _ ≤ 18 * h * max 1 γ * (k : ℝ) * ε * F₁ ^ (2 ^ m) + c_i * ε ^ 2 := by
          have hci_eq : c_i * ε ^ 2 =
              P_i * (18 * h * (k : ℝ) * F_step * K₃ + C_Δ * F_step ^ (2 ^ i - 1)) * ε ^ 2 +
              P_i * (C_Δ * K₃) * ε ^ 2 + ε ^ 2 := by dsimp [c_i]; ring
          have hε2_nonneg : 0 ≤ ε ^ 2 := sq_nonneg ε
          linarith

private theorem roundingErrorFftBasedConv_core {m r k : ℕ} (hm : 1 ≤ m) (hir : ∀ i < m, i ≤ r)
    (h2Nk : 2 * 2 ^ r < 2 ^ k) {γ : ℝ} (hγ : 0 < γ) (hh1 : meshStep γ (2 ^ r) ≤ 1)
    {fBar : ℕ → ℝ} (hf_nonneg : ∀ j ≤ 2 ^ r, 0 ≤ fBar j) :
    let N : ℕ := 2 ^ r
    let h : ℝ := meshStep γ N
    ∃ c_ho > 0, ∀ {ε : ℝ} {u_hat : ℕ → ℝ},
      0 ≤ ε → 13 * (k : ℝ) * ε ≤ 1 →
      IsFloatFFTBinaryDoublingConv ε h fBar N k h2Nk m u_hat →
      ∀ j ≤ N,
        |u_hat j - binaryDoublingConv h fBar m j| ≤
          18 * h * max 1 γ * (k : ℝ) * (m : ℝ) * ε *
            (∑ i ∈ Finset.range (N + 1), fBar i) ^ (2 ^ m) +
          c_ho * ε ^ 2 := by
  intro N h
  have hex : ∀ i : ℕ, ∃ c : ℝ, 0 < c ∧ ∀ (him : i < m) {ε : ℝ} {u_seq : ℕ → ℕ → ℝ},
      0 ≤ ε → 13 * (k : ℝ) * ε ≤ 1 → (∀ j ≤ N, u_seq 0 j = fBar j) →
      (∀ s < m, IsFloatFFTConvStep ε h (u_seq s) N k h2Nk (u_seq (s + 1))) →
      ∀ j ≤ N,
        |binaryDoublingConv h (u_seq (m - i)) i j -
          binaryDoublingConv h (discreteConv h (u_seq (m - 1 - i)) (u_seq (m - 1 - i))) i j| ≤
          18 * h * max 1 γ * (k : ℝ) * ε * (∑ s ∈ Finset.range (N + 1), fBar s) ^ (2 ^ m) +
          c * ε ^ 2 := fun i ↦ by
    by_cases him : i < m
    · obtain ⟨c, hc, hs⟩ :=
        roundingErrorFftBasedConv_step_lead (hir i him) him h2Nk hγ hh1 hf_nonneg
      exact ⟨c, hc, fun _ {ε u_seq} hε hkε hs0 hstep j hj ↦
        hs (ε := ε) (u_seq := u_seq) hε hkε hs0 hstep j hj⟩
    · exact ⟨1, zero_lt_one, fun h' ↦ absurd h' him⟩
  choose c_step hc_pos hc_spec using hex
  set c_ho : ℝ := ∑ i ∈ Finset.range m, c_step i
  have hm0 : 0 < m := by omega
  have hc_ho_pos : 0 < c_ho := by
    have hle := Finset.single_le_sum (f := c_step) (fun i _ ↦ (hc_pos i).le)
      (Finset.mem_range.mpr hm0)
    linarith [hc_pos 0]
  refine ⟨c_ho, hc_ho_pos, fun {ε u_hat} hε hkε hbd j hj ↦ ?_⟩
  rw [isFloatFFTBinaryDoublingConv_iff_exists_seq] at hbd
  rcases hbd with ⟨u_seq, rfl, hs0, hs_step⟩
  let F : ℕ → ℝ := fun i ↦ binaryDoublingConv h (u_seq (m - i)) i j
  have htel : u_seq m j - binaryDoublingConv h fBar m j =
      ∑ i ∈ Finset.range m, (F i - F (i + 1)) := by
    have hsum := Finset.sum_range_sub' F m
    have hF0 : F 0 = u_seq m j := by simp [F, binaryDoublingConv_zero]
    have hFm : F m = binaryDoublingConv h fBar m j := by
      dsimp [F]; rw [Nat.sub_self]; exact binaryDoublingConv_congr_of_le hs0 m j hj
    linarith
  rw [htel]
  calc
    |∑ i ∈ Finset.range m, (F i - F (i + 1))|
        ≤ ∑ i ∈ Finset.range m, |F i - F (i + 1)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ Finset.range m,
          (18 * h * max 1 γ * (k : ℝ) * ε * (∑ s ∈ Finset.range (N + 1), fBar s) ^ (2 ^ m) +
            c_step i * ε ^ 2) := by
          refine Finset.sum_le_sum fun i hi ↦ ?_
          have him : i < m := Finset.mem_range.mp hi
          have hF_succ : F (i + 1) =
              binaryDoublingConv h (discreteConv h (u_seq (m - 1 - i)) (u_seq (m - 1 -
                i))) i j := by
            have hsub : m - (i + 1) = m - 1 - i := by omega
            have h1i : 1 + i = i + 1 := Nat.add_comm 1 i
            have hb1 : binaryDoublingConv h (u_seq (m - 1 - i)) 1 =
                discreteConv h (u_seq (m - 1 - i)) (u_seq (m - 1 - i)) := rfl
            change binaryDoublingConv h (u_seq (m - (i + 1))) (i + 1) j = _
            rw [hsub, ← h1i, ← binaryDoublingConv_binaryDoublingConv, hb1]
          rw [hF_succ]; exact hc_spec i him hε hkε hs0 hs_step j hj
    _ = 18 * h * max 1 γ * (k : ℝ) * (m : ℝ) * ε *
          (∑ s ∈ Finset.range (N + 1), fBar s) ^ (2 ^ m) + c_ho * ε ^ 2 := by
          simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
            ← Finset.sum_mul, c_ho]; ring

/-- **Lemma 4 (general transform exponent $k$,
lines 630--703)**: for $n = 2^m$ ($m \ge 1$), $N = 2^r$ ($2m \le r$), $h = \gamma / N \le 1$, and
any FFT transform exponent $k$ with $2 N < 2^k$ and $k \le r + m$, there exists a uniform
constant $c_{\mathrm{ho}} > 0$ independent of $\varepsilon$ and $\hat{u}$. -/
theorem roundingErrorFftBasedConv_of_le {m r k : ℕ} (hm : 1 ≤ m) (hmr : 2 * m ≤ r)
    (h2Nk : 2 * 2 ^ r < 2 ^ k) (hkr : k ≤ r + m)
    {γ : ℝ} (hγ : 0 < γ) (hh1 : meshStep γ (2 ^ r) ≤ 1)
    {fBar : ℕ → ℝ} (hf_nonneg : ∀ j ≤ 2 ^ r, 0 ≤ fBar j) :
    let N : ℕ := 2 ^ r
    let n : ℕ := 2 ^ m
    ∃ c_ho > 0, ∀ {ε : ℝ} {u_hat : ℕ → ℝ},
      0 ≤ ε → 13 * (k : ℝ) * ε ≤ 1 →
      IsFloatFFTBinaryDoublingConv ε (meshStep γ N) fBar N k h2Nk m u_hat →
      ∀ j ≤ N,
        |u_hat j - binaryDoublingConv (meshStep γ N) fBar m j| ≤
          18 * meshStep γ N * max 1 γ * Real.logb 2 ((n * N : ℕ) : ℝ) *
            Real.logb 2 (n : ℝ) * ε * (∑ i ∈ Finset.range (N + 1), fBar i) ^ n +
          c_ho * ε ^ 2 := by
  intro N n
  obtain ⟨c_ho, hc_ho_pos, hcore⟩ :=
    roundingErrorFftBasedConv_core hm (fun i him ↦ by omega) h2Nk hγ hh1 hf_nonneg
  have hlog_n : Real.logb 2 (n : ℝ) = (m : ℝ) := by
    have hn_eq : (n : ℝ) = (2 : ℝ) ^ m := by dsimp [n]; push_cast; rfl
    rw [hn_eq, Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]
  have hlog_nN : Real.logb 2 ((n * N : ℕ) : ℝ) = ((r + m : ℕ) : ℝ) := by
    have hnN_eq : ((n * N : ℕ) : ℝ) = (2 : ℝ) ^ (r + m) := by
      dsimp [n, N]; rw [Nat.add_comm r m, pow_add]; push_cast; rfl
    rw [hnN_eq, Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]
  have hk_le_log : (k : ℝ) ≤ Real.logb 2 ((n * N : ℕ) : ℝ) := by
    rw [hlog_nN]; exact_mod_cast hkr
  refine ⟨c_ho, hc_ho_pos, fun {ε u_hat} hε hkε hbd j hj ↦ ?_⟩
  have hh0 : 0 ≤ meshStep γ N := meshStep_nonneg hγ.le N
  have hmax_nonneg : 0 ≤ max 1 γ := le_trans zero_le_one (le_max_left 1 γ)
  have hF_nonneg : 0 ≤ ∑ i ∈ Finset.range (N + 1), fBar i :=
    Finset.sum_nonneg fun i hi ↦ hf_nonneg i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))
  refine (hcore hε hkε hbd j hj).trans ?_
  rw [hlog_n]
  have h1 : 18 * meshStep γ N * max 1 γ * (k : ℝ) * (m : ℝ) * ε *
      (∑ i ∈ Finset.range (N + 1), fBar i) ^ n ≤
    18 * meshStep γ N * max 1 γ * Real.logb 2 ((n * N : ℕ) : ℝ) * (m : ℝ) * ε *
      (∑ i ∈ Finset.range (N + 1), fBar i) ^ n := by gcongr
  linarith

/-- **Lemma 4 (`\label{lem:roundingErrorFftBasedConv}`, lines 630--703)**:
for $n = 2^m$ ($m \ge 2$), $N = 2^r$ ($2m \le r$), $k = \lceil \log_2(N + 1) \rceil + 1 = r + 2$,
and $h = \gamma / N \le 1$, there exists a uniform constant $c_{\mathrm{ho}} > 0$ independent of
$\varepsilon$ and $\hat{u}$ such that
$|\mathrm{fl}[\bar{f}^{\circledast n}(x_j)] - \bar{f}^{\circledast n}(x_j)| \le
18 h c \log_2(n N) \log_2(n) \varepsilon (\sum_{i=0}^N \bar{f}(x_i))^n + c_{\mathrm{ho}}
\varepsilon^2$
where $c = \max(1, \gamma)$. -/
theorem roundingErrorFftBasedConv {m r : ℕ} (hm : 2 ≤ m) (hmr : 2 * m ≤ r)
    {γ : ℝ} (hγ : 0 < γ) (hh1 : meshStep γ (2 ^ r) ≤ 1)
    {fBar : ℕ → ℝ} (hf_nonneg : ∀ j ≤ 2 ^ r, 0 ≤ fBar j) :
    let N : ℕ := 2 ^ r
    let n : ℕ := 2 ^ m
    let k : ℕ := Nat.clog 2 (N + 1) + 1
    ∃ c_ho > 0, ∀ {ε : ℝ} {u_hat : ℕ → ℝ},
      0 ≤ ε → 13 * (k : ℝ) * ε ≤ 1 →
      IsFloatFFTBinaryDoublingConv ε (meshStep γ N) fBar N k
        (two_mul_two_pow_lt_two_pow_clog_succ r) m u_hat →
      ∀ j ≤ N,
        |u_hat j - binaryDoublingConv (meshStep γ N) fBar m j| ≤
          18 * meshStep γ N * max 1 γ * Real.logb 2 ((n * N : ℕ) : ℝ) *
            Real.logb 2 (n : ℝ) * ε * (∑ i ∈ Finset.range (N + 1), fBar i) ^ n +
          c_ho * ε ^ 2 := by
  have hkr : Nat.clog 2 (2 ^ r + 1) + 1 ≤ r + m := by
    rw [clog_two_pow_add_one_add_one]; omega
  exact roundingErrorFftBasedConv_of_le (by omega : 1 ≤ m) hmr
    (two_mul_two_pow_lt_two_pow_clog_succ r) hkr hγ hh1 hf_nonneg

/-- **Lemma 4 specialization to $m = 1$ ($n = 2$, Erratum 4)**: when $n = 2$ ($m = 1$) and
$N = 2^r$, Erratum 4 requires $k = \lceil \log_2(N + 1) \rceil + 1 = r + 2 = \log_2(n N) + 1$ so
that $2 N < 2^k$. -/
theorem roundingErrorFftBasedConv_two (r : ℕ)
    {γ : ℝ} (hγ : 0 < γ) (hh1 : meshStep γ (2 ^ r) ≤ 1)
    {fBar : ℕ → ℝ} (hf_nonneg : ∀ j ≤ 2 ^ r, 0 ≤ fBar j) :
    let N : ℕ := 2 ^ r
    let n : ℕ := 2 ^ 1
    let k : ℕ := Nat.clog 2 (N + 1) + 1
    ∃ c_ho > 0, ∀ {ε : ℝ} {u_hat : ℕ → ℝ},
      0 ≤ ε → 13 * (k : ℝ) * ε ≤ 1 →
      IsFloatFFTBinaryDoublingConv ε (meshStep γ N) fBar N k
        (two_mul_two_pow_lt_two_pow_clog_succ r) 1 u_hat →
      ∀ j ≤ N,
        |u_hat j - binaryDoublingConv (meshStep γ N) fBar 1 j| ≤
          18 * meshStep γ N * max 1 γ * (Real.logb 2 ((n * N : ℕ) : ℝ) + 1) *
            Real.logb 2 (n : ℝ) * ε * (∑ i ∈ Finset.range (N + 1), fBar i) ^ n +
          c_ho * ε ^ 2 := by
  intro N n k
  obtain ⟨c_ho, hc_ho_pos, hcore⟩ :=
    roundingErrorFftBasedConv_core le_rfl (fun i him ↦ by omega)
      (two_mul_two_pow_lt_two_pow_clog_succ r) hγ hh1 hf_nonneg
  have hlog_n : Real.logb 2 (n : ℝ) = 1 := by
    have hn_eq : (n : ℝ) = 2 := by norm_num [n]
    rw [hn_eq, Real.logb_self_eq_one (by norm_num)]
  have hlog_nN : Real.logb 2 ((n * N : ℕ) : ℝ) = ((r + 1 : ℕ) : ℝ) := by
    have hnN_eq : ((n * N : ℕ) : ℝ) = (2 : ℝ) ^ (r + 1) := by
      have hnat : n * N = 2 ^ (r + 1) := by
        change 2 ^ 1 * 2 ^ r = 2 ^ (r + 1)
        rw [← pow_add, Nat.add_comm 1 r]
      rw [hnat]
      push_cast
      rfl
    rw [hnN_eq, Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]
  have hk_eq : (k : ℝ) = Real.logb 2 ((n * N : ℕ) : ℝ) + 1 := by
    have hk_nat : k = r + 2 := clog_two_pow_add_one_add_one r
    rw [hlog_nN]; exact_mod_cast hk_nat
  refine ⟨c_ho, hc_ho_pos, fun {ε u_hat} hε hkε hbd j hj ↦ ?_⟩
  refine (hcore hε hkε hbd j hj).trans_eq ?_
  rw [hk_eq, hlog_n]; push_cast; ring

/-- **Theorem 3 (explicit constant version, lines 706--718)**:
combining Theorem 1 (`errorEstimate_explicit`) and Lemma 4 (`roundingErrorFftBasedConv`),
including the $\gamma$ factor multiplying the Lemma 4 bound (Erratum 5b). -/
theorem roundingErrorFFT_explicit {p d : ℕ} (hp : 1 ≤ p) (hd : 1 ≤ d)
    (hr : closedNewtonCotesOrder d ≤ 2 * p) {γ : ℝ} (hγ : 0 < γ)
    (hw : ∀ l : Fin (d + 1), 0 ≤ (Quadrature.closedNewtonCotesRule d).weights l)
    {f : ℝ → ℝ} (hf : f ∈ c0Space p γ) (hf_nonneg : ∀ x ∈ Set.Icc 0 γ, 0 ≤ f x)
    {m r : ℕ} (hm : 2 ≤ m) (hmr : 2 * m ≤ r) (hdN : d ∣ 2 ^ r)
    (hh1 : meshStep γ (2 ^ r) ≤ 1) :
    let N : ℕ := 2 ^ r
    let n : ℕ := 2 ^ m
    let k : ℕ := Nat.clog 2 (N + 1) + 1
    ∃ c_ho > 0, ∀ {ε : ℝ} {u_hat : ℕ → ℝ},
      0 ≤ ε → 13 * (k : ℝ) * ε ≤ 1 →
      IsFloatFFTBinaryDoublingConv ε (meshStep γ N) (sampleOnMesh f γ N) N k
        (two_mul_two_pow_lt_two_pow_clog_succ r) m u_hat →
      |(∑ j ∈ Finset.range (N + 1), compositeClosedNewtonCotesWeight d γ N j * u_hat j) -
          failureProb f n γ| ≤
        γ * trapezoidalConvC1 p γ * convErrorC2Bar f p γ N n * (N : ℝ) ^ (-(2 * p : ℤ)) +
          closedNewtonCotesErrorConst d γ *
            maxIteratedCausalConvDeriv f (closedNewtonCotesOrder d) n γ *
            (N : ℝ) ^ (-(closedNewtonCotesOrder d : ℤ)) +
          γ * (18 * meshStep γ N * max 1 γ * Real.logb 2 ((n * N : ℕ) : ℝ) *
            Real.logb 2 (n : ℝ) * ε *
            (∑ i ∈ Finset.range (N + 1), sampleOnMesh f γ N i) ^ n +
            c_ho * ε ^ 2) := by
  intro N n k
  have hN1 : 1 ≤ N := Nat.one_le_two_pow
  have hn2 : 2 ≤ n := by
    calc 2 = 2 ^ 1 := (pow_one 2).symm
      _ ≤ 2 ^ m := Nat.pow_le_pow_right (by omega) (by omega : 1 ≤ m)
  have hf_mesh_nonneg : ∀ j ≤ N, 0 ≤ sampleOnMesh f γ N j := fun j hj ↦
    hf_nonneg _ (meshNode_mem_Icc hγ.le hj)
  obtain ⟨c_ho, hc_ho_pos, hlem4⟩ := roundingErrorFftBasedConv hm hmr hγ hh1 hf_mesh_nonneg
  have hquad_err := errorEstimate_explicit hp hd hr hγ hw hf hf_nonneg hn2 hN1 hdN
  have hw_nonneg : ∀ j : ℕ, 0 ≤ compositeClosedNewtonCotesWeight d γ N j :=
    compositeClosedNewtonCotesWeight_nonneg hγ.le hw
  have hw_sum : ∑ j ∈ Finset.range (N + 1), compositeClosedNewtonCotesWeight d γ N j = γ :=
    sum_compositeClosedNewtonCotesWeight hN1 hdN γ
  refine ⟨c_ho, hc_ho_pos, fun {ε u_hat} hε hkε hbd ↦ ?_⟩
  set alphaBar := approxFailureProb (compositeClosedNewtonCotesWeight d γ N) (meshStep γ N)
    (sampleOnMesh f γ N) n N
  set alpha_hat := ∑ j ∈ Finset.range (N + 1), compositeClosedNewtonCotesWeight d γ N j * u_hat j
  set E_fft : ℝ :=
    18 * meshStep γ N * max 1 γ * Real.logb 2 ((n * N : ℕ) : ℝ) *
      Real.logb 2 (n : ℝ) * ε * (∑ i ∈ Finset.range (N + 1), sampleOnMesh f γ N i) ^ n +
      c_ho * ε ^ 2
  have hfft_quad : |alpha_hat - alphaBar| ≤ γ * E_fft := by
    dsimp [alpha_hat, alphaBar]
    rw [← Finset.sum_sub_distrib]
    calc
      |∑ j ∈ Finset.range (N + 1),
          (compositeClosedNewtonCotesWeight d γ N j * u_hat j -
            compositeClosedNewtonCotesWeight d γ N j *
              iteratedDiscreteConv (meshStep γ N) (sampleOnMesh f γ N) n j)|
          ≤ ∑ j ∈ Finset.range (N + 1),
              |compositeClosedNewtonCotesWeight d γ N j * u_hat j -
                compositeClosedNewtonCotesWeight d γ N j *
                  iteratedDiscreteConv (meshStep γ N) (sampleOnMesh f γ N) n j| :=
            Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j ∈ Finset.range (N + 1), compositeClosedNewtonCotesWeight d γ N j * E_fft := by
            refine Finset.sum_le_sum fun j hj ↦ ?_
            have hjN : j ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
            rw [← mul_sub, abs_mul, abs_of_nonneg (hw_nonneg j)]
            refine mul_le_mul_of_nonneg_left ?_ (hw_nonneg j)
            rw [← binaryDoublingConv_eq_iteratedDiscreteConv]
            exact hlem4 hε hkε hbd j hjN
      _ = (∑ j ∈ Finset.range (N + 1), compositeClosedNewtonCotesWeight d γ N j) * E_fft := by
            rw [← Finset.sum_mul]
      _ = γ * E_fft := by rw [hw_sum]
  have htri : |alpha_hat - failureProb f n γ| ≤
      |alpha_hat - alphaBar| + |alphaBar - failureProb f n γ| := by
    rw [show alpha_hat - failureProb f n γ =
      (alpha_hat - alphaBar) + (alphaBar - failureProb f n γ) by ring]
    exact abs_add_le _ _
  linarith

/-- **Theorem 3 (`\label{thm:roundingErrorFFT}`, lines 706--715)**:
existential constant form matching Theorem 1 and Theorem 2. -/
theorem roundingErrorFFT {p d : ℕ} (hp : 1 ≤ p) (hd : 1 ≤ d)
    (hr : closedNewtonCotesOrder d ≤ 2 * p) {γ : ℝ} (hγ : 0 < γ)
    (hw : ∀ l : Fin (d + 1), 0 ≤ (Quadrature.closedNewtonCotesRule d).weights l) :
    ∃ C₁ > 0, ∃ C₃ > 0, ∀ {f : ℝ → ℝ} {m r : ℕ},
      f ∈ c0Space p γ → (∀ x ∈ Set.Icc 0 γ, 0 ≤ f x) →
      2 ≤ m → 2 * m ≤ r → d ∣ 2 ^ r → meshStep γ (2 ^ r) ≤ 1 →
      let N : ℕ := 2 ^ r
      let n : ℕ := 2 ^ m
      let k : ℕ := Nat.clog 2 (N + 1) + 1
      ∃ c_ho > 0, ∀ {ε : ℝ} {u_hat : ℕ → ℝ},
        0 ≤ ε → 13 * (k : ℝ) * ε ≤ 1 →
        IsFloatFFTBinaryDoublingConv ε (meshStep γ N) (sampleOnMesh f γ N) N k
          (two_mul_two_pow_lt_two_pow_clog_succ r) m u_hat →
        |(∑ j ∈ Finset.range (N + 1), compositeClosedNewtonCotesWeight d γ N j * u_hat j) -
            failureProb f n γ| ≤
          γ * C₁ * convErrorC2Bar f p γ N n * (N : ℝ) ^ (-(2 * p : ℤ)) +
            C₃ * maxIteratedCausalConvDeriv f (closedNewtonCotesOrder d) n γ *
              (N : ℝ) ^ (-(closedNewtonCotesOrder d : ℤ)) +
            γ * (18 * meshStep γ N * max 1 γ * Real.logb 2 ((n * N : ℕ) : ℝ) *
              Real.logb 2 (n : ℝ) * ε *
              (∑ i ∈ Finset.range (N + 1), sampleOnMesh f γ N i) ^ n +
              c_ho * ε ^ 2) :=
  ⟨trapezoidalConvC1 p γ, trapezoidalConvC1_pos p γ,
    closedNewtonCotesErrorConst d γ, closedNewtonCotesErrorConst_pos hd hγ,
    fun hf hf_nonneg hm hmr hdN hh1 ↦
      roundingErrorFFT_explicit hp hd hr hγ hw hf hf_nonneg hm hmr hdN hh1⟩

/-! ### 5. Theorem 4 and Equations (15)--(16): Computational Complexity vs. Error -/

/-- Exact arithmetic operation count for direct discrete convolution (lines 739--748). -/
def directConvTotalCost (n N : ℕ) : ℕ :=
  2 * Nat.log 2 n * (∑ k ∈ Finset.range (N + 1), (3 * k + 2)) + (2 * N + 1)

/-- Exact arithmetic operation count for a single radix-2 FFT-based convolution step. -/
def fftStepFlops (k N : ℕ) : ℕ :=
  2 * (10 * k * 2 ^ (k - 1)) + 6 * 2 ^ k + (N + 1)

/-- Total arithmetic operation count for FFT-based convolution (lines 734, 747--748). -/
def fftConvTotalCost (n N k : ℕ) : ℕ :=
  2 * Nat.log 2 n * fftStepFlops k N + (2 * N + 1)

/-- Direct convolution operation count satisfies $\mathrm{COST}_{\mathrm{dir}}(n, N) \le
23 \lfloor \log_2 n \rfloor N^2$ for all $n \ge 2$ and $N \ge 1$. -/
theorem directConvTotalCost_le {n N : ℕ} (hn : 2 ≤ n) (hN : 1 ≤ N) :
    (directConvTotalCost n N : ℝ) ≤ 23 * (Nat.log 2 n : ℝ) * (N : ℝ) ^ 2 := by
  have hlog_pos : 1 ≤ Nat.log 2 n := Nat.log_pos (by omega) hn
  have hsum_step : ∑ k ∈ Finset.range (N + 1), (3 * k + 2) ≤ 10 * N ^ 2 := by
    calc
      ∑ k ∈ Finset.range (N + 1), (3 * k + 2)
          ≤ ∑ _k ∈ Finset.range (N + 1), (3 * N + 2) :=
            Finset.sum_le_sum fun k hk ↦ by
              have := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk); omega
      _ = (N + 1) * (3 * N + 2) := by simp [Finset.sum_const]
      _ ≤ (2 * N) * (5 * N) := by nlinarith
      _ = 10 * N ^ 2 := by ring
  have hquad : 2 * N + 1 ≤ 3 * Nat.log 2 n * N ^ 2 := by
    have : 2 * N + 1 ≤ 3 * N ^ 2 := by nlinarith
    have : 3 * N ^ 2 ≤ 3 * Nat.log 2 n * N ^ 2 := by nlinarith
    omega
  have hnat : directConvTotalCost n N ≤ 23 * Nat.log 2 n * N ^ 2 := by
    unfold directConvTotalCost
    calc
      2 * Nat.log 2 n * (∑ k ∈ Finset.range (N + 1), (3 * k + 2)) + (2 * N + 1)
          ≤ 2 * Nat.log 2 n * (10 * N ^ 2) + 3 * Nat.log 2 n * N ^ 2 := by gcongr
      _ = 23 * Nat.log 2 n * N ^ 2 := by ring
  exact_mod_cast hnat

/-- FFT-based convolution operation count satisfies
$\mathrm{COST}_{\mathrm{FFT}}(n, N, \lceil \log_2(N + 1) \rceil + 1) \le
380 \lfloor \log_2 n \rfloor N \log_2(N)$ for all $n \ge 2$ and $N \ge 2$. -/
theorem fftConvTotalCost_le {n N : ℕ} (hn : 2 ≤ n) (hN : 2 ≤ N) :
    (fftConvTotalCost n N (Nat.clog 2 (N + 1) + 1) : ℝ) ≤
      380 * (Nat.log 2 n : ℝ) * (N : ℝ) * Real.logb 2 (N : ℝ) := by
  have hlog_real : (1 : ℝ) ≤ (Nat.log 2 n : ℝ) := by exact_mod_cast Nat.log_pos (by omega) hn
  have hN_real : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hlogb_ge : (1 : ℝ) ≤ Real.logb 2 (N : ℝ) := by
    rw [← Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
    exact (Real.logb_le_logb (by norm_num) (by norm_num) (by positivity)).mpr hN_real
  set c := Nat.clog 2 (N + 1)
  have hc_pos : 1 ≤ c := Nat.clog_pos (by omega) (by omega)
  have h2cm1_lt : 2 ^ (c - 1) < N + 1 := (Nat.lt_clog_iff_pow_lt (by omega)).mp (by omega)
  have h2cm1_le : 2 ^ (c - 1) ≤ N := by omega
  have h2k_le : 2 ^ (c + 1) ≤ 4 * N := by
    have : 2 ^ (c + 1) = 4 * 2 ^ (c - 1) := by
      conv_lhs => rw [show c + 1 = (c - 1) + 2 by omega, pow_add]
      ring
    omega
  have h2k1_le : 2 ^ ((c + 1) - 1) ≤ 2 * N := by
    have : 2 ^ ((c + 1) - 1) = 2 * 2 ^ (c - 1) := by
      conv_lhs => rw [show (c + 1) - 1 = (c - 1) + 1 by omega, pow_succ']
    omega
  have hcm1_real : ((c - 1 : ℕ) : ℝ) ≤ Real.logb 2 (N : ℝ) := by
    calc
      ((c - 1 : ℕ) : ℝ) = Real.logb 2 ((2 : ℝ) ^ (c - 1)) := by
        rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]
      _ ≤ Real.logb 2 (N : ℝ) :=
        (Real.logb_le_logb (by norm_num) (by positivity) (by positivity)).mpr
          (by exact_mod_cast h2cm1_le)
  have hk_real : ((c + 1 : ℕ) : ℝ) ≤ 3 * Real.logb 2 (N : ℝ) := by
    have hc1_eq : ((c + 1 : ℕ) : ℝ) = ((c - 1 : ℕ) : ℝ) + 2 := by
      exact_mod_cast (show c + 1 = (c - 1) + 2 by omega)
    linarith
  have hstep_real : (fftStepFlops (c + 1) N : ℝ) ≤ 187 * (N : ℝ) * Real.logb 2 (N : ℝ) := by
    unfold fftStepFlops; rw [Nat.add_sub_cancel c 1]; push_cast
    have h2k_r : ((2 : ℝ) ^ (c + 1)) ≤ 4 * (N : ℝ) := by exact_mod_cast h2k_le
    have h2k1_r : ((2 : ℝ) ^ c) ≤ 2 * (N : ℝ) := by
      exact_mod_cast (show 2 ^ c ≤ 2 * N by simpa [Nat.add_sub_cancel] using h2k1_le)
    have h1 : 2 * (10 * ((c : ℝ) + 1) * ((2 : ℝ) ^ c)) ≤
        2 * (10 * (3 * Real.logb 2 (N : ℝ)) * (2 * (N : ℝ))) := by
      have hhk : (c : ℝ) + 1 ≤ 3 * Real.logb 2 (N : ℝ) := by
        simpa [Nat.cast_add, Nat.cast_one] using hk_real
      gcongr
    have h2 : 6 * ((2 : ℝ) ^ (c + 1)) + ((N : ℝ) + 1) ≤ 67 * (N : ℝ) * Real.logb 2 (N : ℝ) := by
      have ha : 6 * ((2 : ℝ) ^ (c + 1)) + ((N : ℝ) + 1) ≤ 26 * (N : ℝ) := by linarith
      have hb : 26 * (N : ℝ) ≤ 26 * (N : ℝ) * Real.logb 2 (N : ℝ) := by nlinarith
      nlinarith
    linarith [show 2 * (10 * (3 * Real.logb 2 (N : ℝ)) * (2 * (N : ℝ))) =
      120 * (N : ℝ) * Real.logb 2 (N : ℝ) by ring]
  unfold fftConvTotalCost; push_cast
  have hmain : 2 * (Nat.log 2 n : ℝ) * (fftStepFlops (c + 1) N : ℝ) ≤
      2 * (Nat.log 2 n : ℝ) * (187 * (N : ℝ) * Real.logb 2 (N : ℝ)) := by gcongr
  have htail : 2 * (N : ℝ) + 1 ≤ 6 * (Nat.log 2 n : ℝ) * (N : ℝ) * Real.logb 2 (N : ℝ) := by
    have ha : 2 * (N : ℝ) + 1 ≤ 3 * (N : ℝ) := by linarith
    have hb : 3 * (N : ℝ) ≤ 3 * (Nat.log 2 n : ℝ) * (N : ℝ) := by nlinarith
    have hc : 3 * (Nat.log 2 n : ℝ) * (N : ℝ) ≤
        3 * (Nat.log 2 n : ℝ) * (N : ℝ) * Real.logb 2 (N : ℝ) := by nlinarith
    nlinarith
  linarith [show 2 * (Nat.log 2 n : ℝ) * (187 * (N : ℝ) * Real.logb 2 (N : ℝ)) =
    374 * (Nat.log 2 n : ℝ) * (N : ℝ) * Real.logb 2 (N : ℝ) by ring]

/-- **Theorem 4 (`\label{thm:costEstimate}`, lines 727--748)**:
simultaneous $\mathcal{O}(\log_2(n) N^2)$ direct-convolution operation bound and
$\mathcal{O}(\log_2(n) N \log_2(N))$ FFT-based operation bound. -/
theorem costEstimate :
    ∃ (C_dir C_fft : ℝ), 0 < C_dir ∧ 0 < C_fft ∧
      ∀ {n N : ℕ}, 2 ≤ n → 2 ≤ N →
        (directConvTotalCost n N : ℝ) ≤ C_dir * (Nat.log 2 n : ℝ) * (N : ℝ) ^ 2 ∧
        (fftConvTotalCost n N (Nat.clog 2 (N + 1) + 1) : ℝ) ≤
          C_fft * (Nat.log 2 n : ℝ) * (N : ℝ) * Real.logb 2 (N : ℝ) :=
  ⟨23, 380, by norm_num, by norm_num, fun {n N} hn hN ↦
    ⟨directConvTotalCost_le hn (by omega), fftConvTotalCost_le hn hN⟩⟩

/-- **Equation (15) (`\eqref{eq:costVsErrorNonRelative}`, lines 752--758)**:
combining Theorem 1 (`errorEstimate_explicit`) with Theorem 4 (`directConvTotalCost_le` and
`fftConvTotalCost_le`). -/
theorem costVsErrorNonRelative {p d : ℕ} (hp : 1 ≤ p) (hd : 1 ≤ d)
    (hr : closedNewtonCotesOrder d ≤ 2 * p) {γ : ℝ} (hγ : 0 < γ)
    (hw : ∀ l : Fin (d + 1), 0 ≤ (Quadrature.closedNewtonCotesRule d).weights l)
    {f : ℝ → ℝ} (hf : f ∈ c0Space p γ) (hf_nonneg : ∀ x ∈ Set.Icc 0 γ, 0 ≤ f x)
    {n N : ℕ} (hn : 2 ≤ n) (hN : 2 ≤ N) (hdN : d ∣ N) :
    let r : ℕ := closedNewtonCotesOrder d
    let E₀ : ℝ := γ * trapezoidalConvC1 p γ * convErrorC2Bar f p γ N n +
      closedNewtonCotesErrorConst d γ * maxIteratedCausalConvDeriv f r n γ
    let C_dir : ℝ := 23 * (Nat.log 2 n : ℝ)
    let C_fft : ℝ := 380 * (Nat.log 2 n : ℝ) * Real.logb 2 (N : ℝ)
    |approxFailureProb (compositeClosedNewtonCotesWeight d γ N) (meshStep γ N)
        (sampleOnMesh f γ N) n N -
      failureProb f n γ| ≤
      (E₀ * Real.rpow C_dir ((r : ℝ) / 2)) /
        Real.rpow (directConvTotalCost n N : ℝ) ((r : ℝ) / 2) ∧
    |approxFailureProb (compositeClosedNewtonCotesWeight d γ N) (meshStep γ N)
        (sampleOnMesh f γ N) n N -
      failureProb f n γ| ≤
      (E₀ * C_fft ^ r) /
        ((fftConvTotalCost n N (Nat.clog 2 (N + 1) + 1) : ℝ) ^ r) := by
  intro r E₀ C_dir C_fft
  have hN1 : 1 ≤ N := by omega
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  have hlog_real : (1 : ℝ) ≤ (Nat.log 2 n : ℝ) := by exact_mod_cast Nat.log_pos (by omega) hn
  have hlogb_ge : (1 : ℝ) ≤ Real.logb 2 (N : ℝ) := by
    rw [← Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
    exact (Real.logb_le_logb (by norm_num) (by norm_num) (by positivity)).mpr
      (by exact_mod_cast hN : (2 : ℝ) ≤ (N : ℝ))
  have hCdir_pos : 0 < C_dir := by dsimp [C_dir]; positivity
  have hCfft_pos : 0 < C_fft := by dsimp [C_fft]; positivity
  have hE0_nonneg : 0 ≤ E₀ := by
    have h1 := (trapezoidalConvC1_pos p γ).le
    have h2 := convErrorC2Bar_nonneg f p γ N n
    have h3 := (closedNewtonCotesErrorConst_pos hd hγ).le
    have h4 := maxIteratedCausalConvDeriv_nonneg (f := f) r n hγ.le
    dsimp [E₀]; positivity
  have herr : |approxFailureProb (compositeClosedNewtonCotesWeight d γ N) (meshStep γ N)
      (sampleOnMesh f γ N) n N - failureProb f n γ| ≤ E₀ * (N : ℝ) ^ (-(r : ℤ)) := by
    have hquad := errorEstimate_explicit hp hd hr hγ hw hf hf_nonneg hn hN1 hdN
    have hzpow_le : (N : ℝ) ^ (-(2 * p : ℤ)) ≤ (N : ℝ) ^ (-(r : ℤ)) :=
      zpow_le_zpow_right₀ (by exact_mod_cast hN1) (by omega)
    have hcoeff_nonneg : 0 ≤ γ * trapezoidalConvC1 p γ * convErrorC2Bar f p γ N n := by
      have h1 := (trapezoidalConvC1_pos p γ).le
      have h2 := convErrorC2Bar_nonneg f p γ N n
      positivity
    refine hquad.trans ?_; dsimp [E₀, r]; nlinarith
  have hcostDir_pos : 0 < (directConvTotalCost n N : ℝ) := by
    exact_mod_cast (show 0 < directConvTotalCost n N by unfold directConvTotalCost; omega)
  have hcostDir : (directConvTotalCost n N : ℝ) ≤ C_dir * (N : ℝ) ^ 2 := by
    simpa [C_dir] using directConvTotalCost_le hn hN1
  have hcostFFT_pos : 0 < (fftConvTotalCost n N (Nat.clog 2 (N + 1) + 1) : ℝ) := by
    exact_mod_cast (show 0 < fftConvTotalCost n N (Nat.clog 2 (N + 1) + 1) by
      unfold fftConvTotalCost; omega)
  have hcostFFT : (fftConvTotalCost n N (Nat.clog 2 (N + 1) + 1) : ℝ) ≤ C_fft * (N : ℝ) := by
    have h1 := fftConvTotalCost_le hn hN
    linarith [show 380 * (Nat.log 2 n : ℝ) * (N : ℝ) * Real.logb 2 (N : ℝ) = C_fft * (N : ℝ) by
      dsimp [C_fft]; ring]
  have hr_half_nonneg : (0 : ℝ) ≤ (r : ℝ) / 2 := by positivity
  constructor
  · have hpow_dir : Real.rpow (directConvTotalCost n N : ℝ) ((r : ℝ) / 2) ≤
        Real.rpow C_dir ((r : ℝ) / 2) * (N : ℝ) ^ r := by
      calc
        Real.rpow (directConvTotalCost n N : ℝ) ((r : ℝ) / 2)
            ≤ Real.rpow (C_dir * (N : ℝ) ^ 2) ((r : ℝ) / 2) :=
              Real.rpow_le_rpow hcostDir_pos.le hcostDir hr_half_nonneg
        _ = Real.rpow C_dir ((r : ℝ) / 2) * Real.rpow ((N : ℝ) ^ 2) ((r : ℝ) / 2) :=
              Real.mul_rpow hCdir_pos.le (by positivity)
        _ = Real.rpow C_dir ((r : ℝ) / 2) * (N : ℝ) ^ r := by
              have hN2 : Real.rpow ((N : ℝ) ^ 2) ((r : ℝ) / 2) = (N : ℝ) ^ r := by
                calc
                  Real.rpow ((N : ℝ) ^ 2) ((r : ℝ) / 2)
                      = Real.rpow ((N : ℝ) * (N : ℝ)) ((r : ℝ) / 2) := by rw [← sq (N : ℝ)]
                  _ = Real.rpow (N : ℝ) ((r : ℝ) / 2) * Real.rpow (N : ℝ) ((r : ℝ) / 2) :=
                        Real.mul_rpow hN_pos.le hN_pos.le
                  _ = Real.rpow (N : ℝ) ((r : ℝ) / 2 + (r : ℝ) / 2) :=
                        (Real.rpow_add hN_pos _ _).symm
                  _ = Real.rpow (N : ℝ) (r : ℝ) := by rw [add_halves]
                  _ = (N : ℝ) ^ r := Real.rpow_natCast (N : ℝ) r
              rw [hN2]
    have hdenom_pos : 0 < Real.rpow (directConvTotalCost n N : ℝ) ((r : ℝ) / 2) :=
      Real.rpow_pos_of_pos hcostDir_pos _
    rw [le_div_iff₀ hdenom_pos]
    calc
      |approxFailureProb (compositeClosedNewtonCotesWeight d γ N) (meshStep γ N)
          (sampleOnMesh f γ N) n N - failureProb f n γ| *
        Real.rpow (directConvTotalCost n N : ℝ) ((r : ℝ) / 2)
          ≤ (E₀ * (N : ℝ) ^ (-(r : ℤ))) * (Real.rpow C_dir ((r : ℝ) / 2) * (N : ℝ) ^ r) := by
            gcongr
      _ = E₀ * Real.rpow C_dir ((r : ℝ) / 2) * ((N : ℝ) ^ (-(r : ℤ)) * (N : ℝ) ^ (r : ℤ)) := by
            rw [zpow_natCast]; ring
      _ = E₀ * Real.rpow C_dir ((r : ℝ) / 2) := by
            rw [← zpow_add₀ hN_pos.ne', neg_add_cancel, zpow_zero, mul_one]
  · have hpow_fft : (fftConvTotalCost n N (Nat.clog 2 (N + 1) + 1) : ℝ) ^ r ≤
        C_fft ^ r * (N : ℝ) ^ r := by
      calc
        (fftConvTotalCost n N (Nat.clog 2 (N + 1) + 1) : ℝ) ^ r
            ≤ (C_fft * (N : ℝ)) ^ r := pow_le_pow_left₀ hcostFFT_pos.le hcostFFT r
        _ = C_fft ^ r * (N : ℝ) ^ r := mul_pow _ _ _
    have hdenom_pos : 0 < (fftConvTotalCost n N (Nat.clog 2 (N + 1) + 1) : ℝ) ^ r :=
      pow_pos hcostFFT_pos r
    rw [le_div_iff₀ hdenom_pos]
    calc
      |approxFailureProb (compositeClosedNewtonCotesWeight d γ N) (meshStep γ N)
          (sampleOnMesh f γ N) n N - failureProb f n γ| *
        (fftConvTotalCost n N (Nat.clog 2 (N + 1) + 1) : ℝ) ^ r
          ≤ (E₀ * (N : ℝ) ^ (-(r : ℤ))) * (C_fft ^ r * (N : ℝ) ^ r) := by gcongr
      _ = E₀ * C_fft ^ r * ((N : ℝ) ^ (-(r : ℤ)) * (N : ℝ) ^ (r : ℤ)) := by
            rw [zpow_natCast]; ring
      _ = E₀ * C_fft ^ r := by
            rw [← zpow_add₀ hN_pos.ne', neg_add_cancel, zpow_zero, mul_one]

/-- Relative discretization-error ratio
$(1 + 4 n N \varepsilon) (\gamma C_1(p, \gamma) \overline{C}_2(n, \gamma) N^{r - 2p} +
C_3(d, \gamma) \max_{x \in [0, \gamma]} |\frac{d^r}{dx^r} f^{*n}(x)|) / \alpha$
with $r = \mathrm{closedNewtonCotesOrder}(d)$ (Equation (16), line 761). -/
noncomputable def relQuadErrorRatio (f : ℝ → ℝ) (p d : ℕ) (γ ε : ℝ) (n N : ℕ) : ℝ :=
  let r : ℕ := closedNewtonCotesOrder d
  (1 + 4 * (n : ℝ) * (N : ℝ) * ε) *
    (γ * trapezoidalConvC1 p γ * convErrorC2Bar f p γ N n *
        (N : ℝ) ^ ((r : ℤ) - (2 * p : ℤ)) +
      closedNewtonCotesErrorConst d γ * maxIteratedCausalConvDeriv f r n γ) /
    failureProb f n γ

/-- Definitional expansion of `relQuadErrorRatio`. -/
theorem relQuadErrorRatio_def (f : ℝ → ℝ) (p d : ℕ) (γ ε : ℝ) (n N : ℕ) :
    relQuadErrorRatio f p d γ ε n N =
      let r : ℕ := closedNewtonCotesOrder d
      (1 + 4 * (n : ℝ) * (N : ℝ) * ε) *
        (γ * trapezoidalConvC1 p γ * convErrorC2Bar f p γ N n *
            (N : ℝ) ^ ((r : ℤ) - (2 * p : ℤ)) +
          closedNewtonCotesErrorConst d γ * maxIteratedCausalConvDeriv f r n γ) /
        failureProb f n γ := by rfl

/-- **Equation (16) (`\eqref{eq:costVsError}`, lines 759--771)**:
dividing Theorem 2 (`errorWithRounding_explicit`) and Theorem 3 (`roundingErrorFFT_explicit`)
by $\alpha = \mathrm{failureProb}\;f\;n\;\gamma > 0$ (Errata 5b and 5c). -/
theorem costVsError {p d : ℕ} (hp : 1 ≤ p) (hd : 1 ≤ d)
    (hr : closedNewtonCotesOrder d ≤ 2 * p) {γ : ℝ} (hγ : 0 < γ)
    (hw : ∀ l : Fin (d + 1), 0 ≤ (Quadrature.closedNewtonCotesRule d).weights l)
    {f : ℝ → ℝ} (hf : f ∈ c0Space p γ) (hf_nonneg : ∀ x ∈ Set.Icc 0 γ, 0 ≤ f x)
    {m r : ℕ} (hm : 2 ≤ m) (hmr : 2 * m ≤ r) (hN : 1024 ≤ 2 ^ r) (hdN : d ∣ 2 ^ r)
    (hh1 : meshStep γ (2 ^ r) ≤ 1)
    (halpha_pos : 0 < failureProb f (2 ^ m) γ) :
    let N : ℕ := 2 ^ r
    let n : ℕ := 2 ^ m
    let k : ℕ := Nat.clog 2 (N + 1) + 1
    ∃ c_ho > 0, ∀ {c ε h_hat alpha_dir : ℝ} {w_hat fBar_hat u_dir u_fft : ℕ → ℝ},
      0 < ε → 0 ≤ c → c ≤ 1 →
      FloatingPoint.IsFloatRound ε (meshStep γ N) h_hat →
      (∀ j ≤ N, FloatingPoint.IsFloatRound (c * ε) (sampleOnMesh f γ N j) (fBar_hat j)) →
      (∀ j ≤ N,
        FloatingPoint.IsFloatRound ε (compositeClosedNewtonCotesWeight d γ N j) (w_hat j)) →
      (4 * (n : ℝ)) ^ 2 * (N : ℝ) * ε < 1 / 10 →
      IsFloatFastDiscreteConvPow ε h_hat fBar_hat N n u_dir →
      IsFloatApproxFailureProb ε w_hat u_dir N alpha_dir →
      IsFloatFFTBinaryDoublingConv ε (meshStep γ N) (sampleOnMesh f γ N) N k
        (two_mul_two_pow_lt_two_pow_clog_succ r) m u_fft →
      |alpha_dir - failureProb f n γ| / failureProb f n γ ≤
          relQuadErrorRatio f p d γ ε n N *
            (N : ℝ) ^ (-(closedNewtonCotesOrder d : ℤ)) +
          4 * (n : ℝ) * (N : ℝ) * ε ∧
        |(∑ j ∈ Finset.range (N + 1), compositeClosedNewtonCotesWeight d γ N j * u_fft j) -
            failureProb f n γ| / failureProb f n γ ≤
          relQuadErrorRatio f p d γ ε n N *
            (N : ℝ) ^ (-(closedNewtonCotesOrder d : ℤ)) +
          γ * (18 * meshStep γ N * max 1 γ * Real.logb 2 ((n * N : ℕ) : ℝ) *
            Real.logb 2 (n : ℝ) * ε *
            (∑ i ∈ Finset.range (N + 1), sampleOnMesh f γ N i) ^ n +
            c_ho * ε ^ 2) / failureProb f n γ := by
  intro N n k
  have hn2 : 2 ≤ n := by
    calc 2 = 2 ^ 1 := (pow_one 2).symm
      _ ≤ 2 ^ m := Nat.pow_le_pow_right (by omega) (by omega : 1 ≤ m)
  have hN1 : 1 ≤ N := by omega
  obtain ⟨c_ho, hc_ho_pos, hthm3⟩ :=
    roundingErrorFFT_explicit hp hd hr hγ hw hf hf_nonneg hm hmr hdN hh1
  refine ⟨c_ho, hc_ho_pos, fun {c ε h_hat alpha_dir w_hat fBar_hat u_dir u_fft}
    hε_pos hc0 hc hh_err hf_err hw_err hsmall hfast hquad hfft ↦ ?_⟩
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  have hk_le_N : k ≤ N := by
    have hr_le_2r : ∀ t : ℕ, 2 ≤ t → t + 2 ≤ 2 ^ t := by
      intro t ht; obtain ⟨d', rfl⟩ := Nat.exists_eq_add_of_le ht
      induction d' with
      | zero => decide
      | succ d' ih =>
        have : 1 ≤ 2 ^ (2 + d') := Nat.one_le_two_pow
        rw [show 2 + (d' + 1) = (2 + d') + 1 by omega, pow_succ']; omega
    dsimp [k, N]; rw [clog_two_pow_add_one_add_one]; exact hr_le_2r r (by omega)
  have hkε : 13 * (k : ℝ) * ε ≤ 1 := by
    have hk_r : (k : ℝ) ≤ (N : ℝ) := by exact_mod_cast hk_le_N
    have hn_r : (4 : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast (show 4 ≤ n by
        calc 4 = 2 ^ 2 := by decide
          _ ≤ 2 ^ m := Nat.pow_le_pow_right (by omega) hm)
    have h13_le : 13 * (k : ℝ) ≤ (4 * (n : ℝ)) ^ 2 * (N : ℝ) := by
      calc 13 * (k : ℝ) ≤ 13 * (N : ℝ) := by gcongr
        _ ≤ (4 * 4) ^ 2 * (N : ℝ) := by linarith
        _ ≤ (4 * (n : ℝ)) ^ 2 * (N : ℝ) := by gcongr
    have hmul : 13 * (k : ℝ) * ε ≤ ((4 * (n : ℝ)) ^ 2 * (N : ℝ)) * ε :=
      mul_le_mul_of_nonneg_right h13_le hε_pos.le
    linarith [show ((4 * (n : ℝ)) ^ 2 * (N : ℝ)) * ε = (4 * (n : ℝ)) ^ 2 * (N : ℝ) * ε by ring]
  have hratio_mul :
      relQuadErrorRatio f p d γ ε n N *
        (N : ℝ) ^ (-(closedNewtonCotesOrder d : ℤ)) =
      (1 + 4 * (n : ℝ) * (N : ℝ) * ε) *
        (γ * trapezoidalConvC1 p γ * convErrorC2Bar f p γ N n * (N : ℝ) ^ (-(2 * p : ℤ)) +
          closedNewtonCotesErrorConst d γ *
            maxIteratedCausalConvDeriv f (closedNewtonCotesOrder d) n γ *
            (N : ℝ) ^ (-(closedNewtonCotesOrder d : ℤ))) /
        failureProb f n γ := by
    rw [relQuadErrorRatio_def]; dsimp only
    set q : ℕ := closedNewtonCotesOrder d
    have hdisc_eq :
        (γ * trapezoidalConvC1 p γ * convErrorC2Bar f p γ N n *
            (N : ℝ) ^ ((q : ℤ) - (2 * p : ℤ)) +
          closedNewtonCotesErrorConst d γ * maxIteratedCausalConvDeriv f q n γ) *
          (N : ℝ) ^ (-(q : ℤ)) =
        γ * trapezoidalConvC1 p γ * convErrorC2Bar f p γ N n * (N : ℝ) ^ (-(2 * p : ℤ)) +
          closedNewtonCotesErrorConst d γ * maxIteratedCausalConvDeriv f q n γ *
            (N : ℝ) ^ (-(q : ℤ)) := by
      rw [add_mul, mul_assoc (γ * trapezoidalConvC1 p γ * convErrorC2Bar f p γ N n),
        ← zpow_add₀ hN_pos.ne', show ((q : ℤ) - (2 * p : ℤ)) + (-(q : ℤ)) = -(2 * p : ℤ) by ring]
    calc
      ((1 + 4 * (n : ℝ) * (N : ℝ) * ε) *
          (γ * trapezoidalConvC1 p γ * convErrorC2Bar f p γ N n *
              (N : ℝ) ^ ((q : ℤ) - (2 * p : ℤ)) +
            closedNewtonCotesErrorConst d γ * maxIteratedCausalConvDeriv f q n γ) /
          failureProb f n γ) * (N : ℝ) ^ (-(q : ℤ))
          = (1 + 4 * (n : ℝ) * (N : ℝ) * ε) *
              ((γ * trapezoidalConvC1 p γ * convErrorC2Bar f p γ N n *
                  (N : ℝ) ^ ((q : ℤ) - (2 * p : ℤ)) +
                closedNewtonCotesErrorConst d γ * maxIteratedCausalConvDeriv f q n γ) *
                (N : ℝ) ^ (-(q : ℤ))) / failureProb f n γ := by ring
      _ = _ := by rw [hdisc_eq]
  constructor
  · have hthm2 := errorWithRounding_explicit hp hd hr hγ hw hf hf_nonneg hn2 hN hdN
      hε_pos hc0 hc hh_err hf_err hw_err hsmall hfast hquad
    have hdiv := div_le_div_of_nonneg_right hthm2 halpha_pos.le
    have hcancel : 4 * failureProb f n γ * (n : ℝ) * (N : ℝ) * ε / failureProb f n γ =
        4 * (n : ℝ) * (N : ℝ) * ε := by
      rw [show 4 * failureProb f n γ * (n : ℝ) * (N : ℝ) * ε =
        failureProb f n γ * (4 * (n : ℝ) * (N : ℝ) * ε) by ring,
        mul_div_cancel_left₀ _ halpha_pos.ne']
    rw [add_div, hcancel, ← hratio_mul] at hdiv
    exact hdiv
  · have h3 := hthm3 hε_pos.le hkε hfft
    have hdiv := div_le_div_of_nonneg_right h3 halpha_pos.le
    dsimp only [N, n] at hratio_mul ⊢
    rw [add_div] at hdiv
    have hdisc_nonneg : 0 ≤
        γ * trapezoidalConvC1 p γ * convErrorC2Bar f p γ (2 ^ r) (2 ^ m) *
            ((2 ^ r : ℕ) : ℝ) ^ (-(2 * p : ℤ)) +
          closedNewtonCotesErrorConst d γ *
            maxIteratedCausalConvDeriv f (closedNewtonCotesOrder d) (2 ^ m) γ *
            ((2 ^ r : ℕ) : ℝ) ^ (-(closedNewtonCotesOrder d : ℤ)) :=
      (abs_nonneg _).trans (errorEstimate_explicit hp hd hr hγ hw hf hf_nonneg hn2 hN1 hdN)
    have h1_le :
        (γ * trapezoidalConvC1 p γ * convErrorC2Bar f p γ (2 ^ r) (2 ^ m) *
            ((2 ^ r : ℕ) : ℝ) ^ (-(2 * p : ℤ)) +
          closedNewtonCotesErrorConst d γ *
            maxIteratedCausalConvDeriv f (closedNewtonCotesOrder d) (2 ^ m) γ *
            ((2 ^ r : ℕ) : ℝ) ^ (-(closedNewtonCotesOrder d : ℤ))) /
          failureProb f (2 ^ m) γ ≤
        (1 + 4 * ((2 ^ m : ℕ) : ℝ) * ((2 ^ r : ℕ) : ℝ) * ε) *
          (γ * trapezoidalConvC1 p γ * convErrorC2Bar f p γ (2 ^ r) (2 ^ m) *
              ((2 ^ r : ℕ) : ℝ) ^ (-(2 * p : ℤ)) +
            closedNewtonCotesErrorConst d γ *
              maxIteratedCausalConvDeriv f (closedNewtonCotesOrder d) (2 ^ m) γ *
              ((2 ^ r : ℕ) : ℝ) ^ (-(closedNewtonCotesOrder d : ℤ))) /
          failureProb f (2 ^ m) γ := by
      refine div_le_div_of_nonneg_right ?_ halpha_pos.le
      nlinarith [show (0 : ℝ) < 4 * ((2 ^ m : ℕ) : ℝ) * ((2 ^ r : ℕ) : ℝ) * ε by positivity]
    linarith

end Papers.arxiv_2405_01465
