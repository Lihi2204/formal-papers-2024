module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ryan L. Acosta Babb, "A partial converse to
   the Riemann--Lebesgue lemma for Bessel--Fourier series of order zero", arXiv:2410.17681 (v1),
   https://arxiv.org/abs/2410.17681. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2410_17681.BesselCoefficients

/-!
# Modified Bessel--Fejér Kernels and Nonnegativity Conjecture

Definitions, Cesàro-mean identities, continuity, order-zero Bessel--Fourier coefficients, and
the nonnegativity conjecture for the modified Bessel--Fejér kernels of Acosta Babb,
*A partial converse to the Riemann--Lebesgue lemma for Bessel--Fourier series of order zero*
(`arXiv:2410.17681v1`).

Specifically, we formalize under standard Lean axioms:
1. **Modified Bessel--Dirichlet partial sums (`wdthm.tex`, line 19)**:
   `Papers.arxiv_2410_17681.besselDirichletSum` (`S_m^α(x) = ∑_{k=1}^m j_k^α J_0(j_k x)`),
   together with the literal `wdthm.tex` line 19 typo variant
   `Papers.arxiv_2410_17681.besselDirichletSumTypo` (`∑_{k=1}^m j_m^α J_0(j_k x)`).
2. **Modified Bessel--Fejér kernels (`wdthm.tex`, lines 21--24, 112--113, 137--138)**:
   `Papers.arxiv_2410_17681.besselFejerKernel` (`K_M^α`), the even-frequency kernel
   `Papers.arxiv_2410_17681.besselFejerKernelEven` (`K_M^{α,e}`), and the odd-frequency kernel
   `Papers.arxiv_2410_17681.besselFejerKernelOdd` (`K_M^{α,o}`), together with their
   continuity, vanishing at `x = 1` for `1 ≤ M`, Cesàro average identity, and exact
   Bessel--Fourier coefficient evaluations.
3. **Conjecture 1 (`\label{conj:KMpos}`, `sdthm.tex`, lines 34--36)**:
   `Papers.arxiv_2410_17681.BesselFejerNonneg`, asserting `0 ≤ K_M^α(x)` for all
   `0 ≤ α ≤ 1 / 2`, `1 ≤ M`, and `x ∈ [0, 1]`.

## Source correspondence

* `wdthm.tex`:
  * Lines 19--24: `besselDirichletSum`, `besselFejerKernel`,
    `besselFejerKernel_eq_avg_besselDirichletSum`, `besselFourierCoeff_besselFejerKernel`.
  * Lines 112--113, 124--135: `besselFejerKernelEven`,
    `besselFourierCoeff_besselFejerKernelEven`.
  * Lines 137--138: `besselFejerKernelOdd`, `besselFourierCoeff_besselFejerKernelOdd`.
* `sdthm.tex`:
  * Lines 34--36 (`\label{conj:KMpos}`, Conjecture 1): `BesselFejerNonneg`.

## Formalization Notes

* **`wdthm.tex`, line 19 (`j_m^α` vs. `j_k^α`)**: The source writes
  `S^α_m(x) = ∑_{k=1}^m j_m^α J_0(j_k x)` using the outer index `j_m^α` instead of `j_k^α`,
  which is inconsistent with the Cesàro-mean identity `K^α_M(x) = (M + 1)^{-1} ∑_{m=1}^M
  S^α_m(x)` on lines 22--23 (`not_besselFejerKernel_eq_avg_besselDirichletSumTypo` refutes the
  literal `j_m^α` formula at `α = 1 / 2`, `M = 2`, `x = 0`).
-/

public section

noncomputable section

open Filter Finset MeasureTheory Set Real
open scoped Topology Real

namespace Papers.arxiv_2410_17681

/-! ### Helper continuity and integrability lemmas -/

private lemma continuous_besselJ_zero_mul (c : ℝ) :
    Continuous (fun x : ℝ ↦ besselJ 0 (c * x)) := by
  have h0 : Continuous (besselJ 0) := by simpa using continuous_besselJ_natCast 0
  exact h0.comp (continuous_const.mul continuous_id)

private lemma continuous_besselSum (M : ℕ) (c : ℕ → ℝ) (φ : ℕ → ℕ) :
    Continuous (fun x ↦ ∑ m ∈ Finset.Icc 1 M, c m * besselJ 0 (besselJZero (φ m) * x)) := by
  have hterm : ∀ m ∈ Finset.Icc 1 M,
      Continuous (fun x ↦ c m * besselJ 0 (besselJZero (φ m) * x)) :=
    fun m _ ↦ continuous_const.mul (continuous_besselJ_zero_mul (besselJZero (φ m)))
  fun_prop

/-- For any frequency `c : ℝ`, `x ↦ J_0(c * x) * x` is interval integrable on `[0, 1]`. -/
theorem intervalIntegrable_besselJ_zero_mul (c : ℝ) :
    IntervalIntegrable (fun x : ℝ ↦ besselJ 0 (c * x) * x) volume 0 1 :=
  ((continuous_besselJ_zero_mul c).mul continuous_id).intervalIntegrable 0 1

private lemma besselFourierCoeff_besselSum (M k : ℕ) (c : ℕ → ℝ) (φ : ℕ → ℕ)
    (hφ : ∀ m ∈ Finset.Icc 1 M, 1 ≤ φ m) (hk : 1 ≤ k) :
    besselFourierCoeff
        (fun x ↦ ∑ m ∈ Finset.Icc 1 M, c m * besselJ 0 (besselJZero (φ m) * x)) k =
      ∑ m ∈ Finset.Icc 1 M, (if φ m = k then c m else 0) := by
  have hint : ∀ m ∈ Finset.Icc 1 M,
      IntervalIntegrable (fun x ↦ c m * besselJ 0 (besselJZero (φ m) * x) * x) volume 0 1 :=
    fun m _ ↦ ((intervalIntegrable_besselJ_zero_mul (besselJZero (φ m))).const_mul (c m)).congr
      fun x _ ↦ by ring
  rw [besselFourierCoeff_sum (Finset.Icc 1 M) _ hint k]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  rw [besselFourierCoeff_const_mul, besselFourierCoeff_besselJ_zero (hφ m hm) hk]
  split_ifs <;> simp

/-! ### Modified Bessel--Dirichlet partial sums -/

/-- Weighted order-zero Bessel--Dirichlet partial sum
`S_m^α(x) = ∑_{k=1}^m j_k^α J_0(j_k x)`. -/
def besselDirichletSum (α : ℝ) (m : ℕ) (x : ℝ) : ℝ :=
  ∑ k ∈ Finset.Icc 1 m, (besselJZero k) ^ α * besselJ 0 (besselJZero k * x)

/-- Unfolding equality for `Papers.arxiv_2410_17681.besselDirichletSum`. -/
theorem besselDirichletSum_def (α : ℝ) (m : ℕ) (x : ℝ) :
    besselDirichletSum α m x =
      ∑ k ∈ Finset.Icc 1 m, (besselJZero k) ^ α * besselJ 0 (besselJZero k * x) := by
  rfl

/-- At `m = 0`, the empty Bessel--Dirichlet partial sum vanishes identically. -/
@[simp, grind =]
theorem besselDirichletSum_zero (α : ℝ) (x : ℝ) : besselDirichletSum α 0 x = 0 := by
  simp [besselDirichletSum_def]

/-- Continuity of `x ↦ besselDirichletSum α m x` on `ℝ`. -/
theorem continuous_besselDirichletSum (α : ℝ) (m : ℕ) :
    Continuous (besselDirichletSum α m) := by
  have hfun : besselDirichletSum α m = fun x ↦
      ∑ k ∈ Finset.Icc 1 m, (besselJZero k) ^ α * besselJ 0 (besselJZero k * x) :=
    funext (besselDirichletSum_def α m)
  rw [hfun]
  exact continuous_besselSum m (fun k ↦ (besselJZero k) ^ α) (fun k ↦ k)

/-- Literal `wdthm.tex` index-typo partial sum `∑_{k=1}^m j_m^α J_0(j_k x)` using the outer
index `j_m^α` instead of `j_k^α`. -/
def besselDirichletSumTypo (α : ℝ) (m : ℕ) (x : ℝ) : ℝ :=
  ∑ k ∈ Finset.Icc 1 m, (besselJZero m) ^ α * besselJ 0 (besselJZero k * x)

/-- Unfolding equality for `Papers.arxiv_2410_17681.besselDirichletSumTypo`. -/
theorem besselDirichletSumTypo_def (α : ℝ) (m : ℕ) (x : ℝ) :
    besselDirichletSumTypo α m x =
      ∑ k ∈ Finset.Icc 1 m, (besselJZero m) ^ α * besselJ 0 (besselJZero k * x) := by
  rfl

/-! ### Modified Bessel--Fejér kernel `K_M^α` -/

/-- Modified Bessel--Fejér kernel `K_M^α(x)`, equal to `1` for `M = 0` and
`∑_{m=1}^M (1 - m / (M + 1)) j_m^α J_0(j_m x)` for `1 ≤ M`. -/
def besselFejerKernel (α : ℝ) (M : ℕ) (x : ℝ) : ℝ :=
  if M = 0 then 1
  else ∑ m ∈ Finset.Icc 1 M,
    (1 - (m : ℝ) / ((M : ℝ) + 1)) * (besselJZero m) ^ α * besselJ 0 (besselJZero m * x)

/-- Unfolding equality for `Papers.arxiv_2410_17681.besselFejerKernel`. -/
theorem besselFejerKernel_def (α : ℝ) (M : ℕ) (x : ℝ) :
    besselFejerKernel α M x =
      if M = 0 then 1
      else ∑ m ∈ Finset.Icc 1 M,
        (1 - (m : ℝ) / ((M : ℝ) + 1)) * (besselJZero m) ^ α * besselJ 0 (besselJZero m * x) := by
  rfl

/-- Normalization `besselFejerKernel α 0 x = 1` at `M = 0`. -/
@[simp, grind =]
theorem besselFejerKernel_zero (α : ℝ) (x : ℝ) : besselFejerKernel α 0 x = 1 := by
  simp [besselFejerKernel_def]

/-- Sum representation of `Papers.arxiv_2410_17681.besselFejerKernel` for `1 ≤ M`. -/
theorem besselFejerKernel_of_pos (α : ℝ) {M : ℕ} (hM : 1 ≤ M) (x : ℝ) :
    besselFejerKernel α M x =
      ∑ m ∈ Finset.Icc 1 M,
        (1 - (m : ℝ) / ((M : ℝ) + 1)) * (besselJZero m) ^ α * besselJ 0 (besselJZero m * x) := by
  rw [besselFejerKernel_def]
  split_ifs <;> first | rfl | omega

/-- Vanishing of `Papers.arxiv_2410_17681.besselFejerKernel` at `x = 1` for `1 ≤ M`. -/
theorem besselFejerKernel_one (α : ℝ) {M : ℕ} (hM : 1 ≤ M) :
    besselFejerKernel α M 1 = 0 := by
  rw [besselFejerKernel_of_pos α hM]
  refine Finset.sum_eq_zero fun m hm ↦ ?_
  have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
  rw [mul_one, besselJ_besselJZero hm1, mul_zero]

/-- Continuity of `x ↦ besselFejerKernel α M x` on `ℝ`. -/
theorem continuous_besselFejerKernel (α : ℝ) (M : ℕ) :
    Continuous (besselFejerKernel α M) := by
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · simpa [funext (besselFejerKernel_zero α)] using continuous_const
  · have hfun : besselFejerKernel α M = fun x ↦ ∑ m ∈ Finset.Icc 1 M,
        ((1 - (m : ℝ) / ((M : ℝ) + 1)) * (besselJZero m) ^ α) *
          besselJ 0 (besselJZero m * x) :=
      funext (besselFejerKernel_of_pos α hM)
    rw [hfun]
    exact continuous_besselSum M _ (fun m ↦ m)

/-- Cesàro-mean identity: for `1 ≤ M`, `K_M^α(x) = (M + 1)⁻¹ ∑_{m=1}^M S_m^α(x)`. -/
theorem besselFejerKernel_eq_avg_besselDirichletSum (α : ℝ) {M : ℕ} (hM : 1 ≤ M) (x : ℝ) :
    besselFejerKernel α M x =
      (1 / ((M : ℝ) + 1)) * ∑ m ∈ Finset.Icc 1 M, besselDirichletSum α m x := by
  let g : ℕ → ℝ := fun k ↦ (besselJZero k) ^ α * besselJ 0 (besselJZero k * x)
  have hswap :
      ∑ m ∈ Finset.Icc 1 M, besselDirichletSum α m x =
        ∑ k ∈ Finset.Icc 1 M, ((M + 1 - k : ℕ) : ℝ) * g k := by
    calc ∑ m ∈ Finset.Icc 1 M, besselDirichletSum α m x
      _ = ∑ m ∈ Finset.Icc 1 M, ∑ k ∈ Finset.Icc 1 M, (if k ≤ m then g k else 0) := by
          refine Finset.sum_congr rfl fun m hm ↦ ?_
          have hmM : m ≤ M := (Finset.mem_Icc.mp hm).2
          rw [besselDirichletSum_def, ← Finset.sum_filter]
          refine Finset.sum_congr ?_ fun _ _ ↦ rfl
          ext k
          simp only [Finset.mem_filter, Finset.mem_Icc]
          omega
      _ = ∑ k ∈ Finset.Icc 1 M, ∑ m ∈ Finset.Icc 1 M, (if k ≤ m then g k else 0) :=
          Finset.sum_comm
      _ = ∑ k ∈ Finset.Icc 1 M, ((M + 1 - k : ℕ) : ℝ) * g k := by
          refine Finset.sum_congr rfl fun k hk ↦ ?_
          have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
          have hkM : k ≤ M := (Finset.mem_Icc.mp hk).2
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
          congr 2
          have hfilt : (Finset.Icc 1 M).filter (fun m ↦ k ≤ m) = Finset.Icc k M := by
            ext m
            simp only [Finset.mem_filter, Finset.mem_Icc]
            omega
          rw [hfilt, Nat.card_Icc]
  rw [hswap, Finset.mul_sum, besselFejerKernel_of_pos α hM]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkM : k ≤ M := (Finset.mem_Icc.mp hk).2
  have hM1 : (M : ℝ) + 1 ≠ 0 := by positivity
  rw [Nat.cast_sub (by omega : k ≤ M + 1), Nat.cast_add, Nat.cast_one]
  dsimp only [g]
  field_simp [hM1]

/-- Counterexample showing that the literal `wdthm.tex` `j_m^α` definition
`Papers.arxiv_2410_17681.besselDirichletSumTypo` disagrees with the Cesàro-mean identity for
`Papers.arxiv_2410_17681.besselFejerKernel` at `α = 1 / 2`, `M = 2`, `x = 0`. -/
theorem not_besselFejerKernel_eq_avg_besselDirichletSumTypo :
    (1 / ((2 : ℝ) + 1)) * ∑ m ∈ Finset.Icc 1 2, besselDirichletSumTypo (1 / 2) m 0 ≠
      besselFejerKernel (1 / 2) 2 0 := by
  have hIcc1 : Finset.Icc 1 1 = {1} := by decide
  have hIcc2 : Finset.Icc 1 2 = {1, 2} := by decide
  have hL :
      (1 / ((2 : ℝ) + 1)) * ∑ m ∈ Finset.Icc 1 2, besselDirichletSumTypo (1 / 2) m 0 =
        (1 / 3 : ℝ) * (besselJZero 1) ^ (1 / 2 : ℝ) +
          (2 / 3 : ℝ) * (besselJZero 2) ^ (1 / 2 : ℝ) := by
    simp only [besselDirichletSumTypo_def, hIcc2, Finset.sum_pair (by decide : (1 : ℕ) ≠ 2),
      hIcc1, Finset.sum_singleton, mul_zero, besselJ_zero_zero, mul_one]
    ring
  have hR :
      besselFejerKernel (1 / 2) 2 0 =
        (2 / 3 : ℝ) * (besselJZero 1) ^ (1 / 2 : ℝ) +
          (1 / 3 : ℝ) * (besselJZero 2) ^ (1 / 2 : ℝ) := by
    rw [besselFejerKernel_of_pos (1 / 2) (by decide : 1 ≤ 2) 0, hIcc2,
      Finset.sum_pair (by decide : (1 : ℕ) ≠ 2)]
    simp only [Nat.cast_one, Nat.cast_ofNat, mul_zero, besselJ_zero_zero, mul_one]
    ring
  have hj_lt : (besselJZero 1) ^ (1 / 2 : ℝ) < (besselJZero 2) ^ (1 / 2 : ℝ) :=
    Real.rpow_lt_rpow (besselJZero_pos (by decide : 1 ≤ 1)).le
      (strictMono_besselJZero (by decide : 1 < 2)) (by norm_num)
  rw [hL, hR]
  intro heq
  linarith

/-- Exact order-zero Bessel--Fourier coefficients of `Papers.arxiv_2410_17681.besselFejerKernel`
for `1 ≤ M` and `1 ≤ k`. -/
theorem besselFourierCoeff_besselFejerKernel (α : ℝ) (M k : ℕ) (hM : 1 ≤ M) (hk : 1 ≤ k) :
    besselFourierCoeff (besselFejerKernel α M) k =
      if k ≤ M then (1 - (k : ℝ) / ((M : ℝ) + 1)) * (besselJZero k) ^ α else 0 := by
  have hfun : besselFejerKernel α M = fun x ↦ ∑ m ∈ Finset.Icc 1 M,
      ((1 - (m : ℝ) / ((M : ℝ) + 1)) * (besselJZero m) ^ α) *
        besselJ 0 (besselJZero m * x) := by
    ext x
    rw [besselFejerKernel_of_pos α hM x]
  rw [hfun, besselFourierCoeff_besselSum M k _ (fun m ↦ m)
    (fun m hm ↦ (Finset.mem_Icc.mp hm).1) hk, Finset.sum_ite_eq']
  simp [Finset.mem_Icc, hk]

/-! ### Even-frequency modified Bessel--Fejér kernel `K_M^{α,e}` -/

/-- Even-frequency modified Bessel--Fejér kernel `K_M^{α,e}(x)`, equal to `1` for `M = 0` and
`∑_{m=1}^M (1 - m / (M + 1)) j_m^α J_0(j_{2m} x)` for `1 ≤ M`. -/
def besselFejerKernelEven (α : ℝ) (M : ℕ) (x : ℝ) : ℝ :=
  if M = 0 then 1
  else ∑ m ∈ Finset.Icc 1 M,
    (1 - (m : ℝ) / ((M : ℝ) + 1)) * (besselJZero m) ^ α *
      besselJ 0 (besselJZero (2 * m) * x)

/-- Unfolding equality for `Papers.arxiv_2410_17681.besselFejerKernelEven`. -/
theorem besselFejerKernelEven_def (α : ℝ) (M : ℕ) (x : ℝ) :
    besselFejerKernelEven α M x =
      if M = 0 then 1
      else ∑ m ∈ Finset.Icc 1 M,
        (1 - (m : ℝ) / ((M : ℝ) + 1)) * (besselJZero m) ^ α *
          besselJ 0 (besselJZero (2 * m) * x) := by
  rfl

/-- Normalization `besselFejerKernelEven α 0 x = 1` at `M = 0`. -/
@[simp, grind =]
theorem besselFejerKernelEven_zero (α : ℝ) (x : ℝ) : besselFejerKernelEven α 0 x = 1 := by
  simp [besselFejerKernelEven_def]

/-- Sum representation of `Papers.arxiv_2410_17681.besselFejerKernelEven` for `1 ≤ M`. -/
theorem besselFejerKernelEven_of_pos (α : ℝ) {M : ℕ} (hM : 1 ≤ M) (x : ℝ) :
    besselFejerKernelEven α M x =
      ∑ m ∈ Finset.Icc 1 M,
        (1 - (m : ℝ) / ((M : ℝ) + 1)) * (besselJZero m) ^ α *
          besselJ 0 (besselJZero (2 * m) * x) := by
  rw [besselFejerKernelEven_def]
  split_ifs <;> first | rfl | omega

/-- Vanishing of `Papers.arxiv_2410_17681.besselFejerKernelEven` at `x = 1` for `1 ≤ M`. -/
theorem besselFejerKernelEven_one (α : ℝ) {M : ℕ} (hM : 1 ≤ M) :
    besselFejerKernelEven α M 1 = 0 := by
  rw [besselFejerKernelEven_of_pos α hM]
  refine Finset.sum_eq_zero fun m hm ↦ ?_
  have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
  rw [mul_one, besselJ_besselJZero (by omega : 1 ≤ 2 * m), mul_zero]

/-- Continuity of `x ↦ besselFejerKernelEven α M x` on `ℝ`. -/
theorem continuous_besselFejerKernelEven (α : ℝ) (M : ℕ) :
    Continuous (besselFejerKernelEven α M) := by
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · simpa [funext (besselFejerKernelEven_zero α)] using continuous_const
  · have hfun : besselFejerKernelEven α M = fun x ↦ ∑ m ∈ Finset.Icc 1 M,
        ((1 - (m : ℝ) / ((M : ℝ) + 1)) * (besselJZero m) ^ α) *
          besselJ 0 (besselJZero (2 * m) * x) :=
      funext (besselFejerKernelEven_of_pos α hM)
    rw [hfun]
    exact continuous_besselSum M _ (fun m ↦ 2 * m)

/-- Exact order-zero Bessel--Fourier coefficients of
`Papers.arxiv_2410_17681.besselFejerKernelEven` for `1 ≤ M` and `1 ≤ k`. -/
theorem besselFourierCoeff_besselFejerKernelEven (α : ℝ) (M k : ℕ) (hM : 1 ≤ M) (hk : 1 ≤ k) :
    besselFourierCoeff (besselFejerKernelEven α M) k =
      if Even k ∧ k / 2 ≤ M then
        (1 - ((k / 2 : ℕ) : ℝ) / ((M : ℝ) + 1)) * (besselJZero (k / 2)) ^ α
      else 0 := by
  let c : ℕ → ℝ := fun m ↦ (1 - (m : ℝ) / ((M : ℝ) + 1)) * (besselJZero m) ^ α
  have hfun : besselFejerKernelEven α M = fun x ↦ ∑ m ∈ Finset.Icc 1 M,
      c m * besselJ 0 (besselJZero (2 * m) * x) := by
    ext x
    rw [besselFejerKernelEven_of_pos α hM x]
  rw [hfun, besselFourierCoeff_besselSum M k c (fun m ↦ 2 * m)
    (fun m hm ↦ by have := (Finset.mem_Icc.mp hm).1; omega) hk]
  split_ifs with hcond
  · rcases hcond with ⟨heven, hhalf⟩
    obtain ⟨m, rfl⟩ := heven.two_dvd
    have hm1 : 1 ≤ m := by omega
    have hmul_div : (2 * m) / 2 = m := by omega
    rw [hmul_div]
    rw [Finset.sum_eq_single_of_mem m (Finset.mem_Icc.mpr ⟨hm1, by omega⟩)]
    · simp [c]
    · intro n _ hnm
      split_ifs with heq
      · omega
      · rfl
  · refine Finset.sum_eq_zero fun m hm ↦ ?_
    rw [Finset.mem_Icc] at hm
    split_ifs with heq
    · exfalso
      exact hcond ⟨⟨m, by omega⟩, by omega⟩
    · rfl

/-- Specialization of `besselFourierCoeff_besselFejerKernelEven` at even index `2 * m` for
`1 ≤ m`. -/
theorem besselFourierCoeff_besselFejerKernelEven_two_mul (α : ℝ) (M m : ℕ)
    (hM : 1 ≤ M) (hm : 1 ≤ m) :
    besselFourierCoeff (besselFejerKernelEven α M) (2 * m) =
      if m ≤ M then (1 - (m : ℝ) / ((M : ℝ) + 1)) * (besselJZero m) ^ α else 0 := by
  rw [besselFourierCoeff_besselFejerKernelEven α M (2 * m) hM (by omega)]
  have hev : Even (2 * m) := ⟨m, by omega⟩
  have hdiv : (2 * m) / 2 = m := by omega
  simp [hev, hdiv]

/-- Value of `besselFourierCoeff (besselFejerKernelEven α M) (2 * m)` when `1 ≤ m ≤ M`. -/
theorem besselFourierCoeff_besselFejerKernelEven_two_mul_of_le (α : ℝ) (M m : ℕ)
    (hM : 1 ≤ M) (hm : 1 ≤ m) (hmM : m ≤ M) :
    besselFourierCoeff (besselFejerKernelEven α M) (2 * m) =
      (1 - (m : ℝ) / ((M : ℝ) + 1)) * (besselJZero m) ^ α := by
  rw [besselFourierCoeff_besselFejerKernelEven_two_mul α M m hM hm]
  split_ifs; rfl

/-- Vanishing of `besselFourierCoeff (besselFejerKernelEven α M) (2 * m)` for `M < m`. -/
theorem besselFourierCoeff_besselFejerKernelEven_two_mul_of_lt (α : ℝ) (M m : ℕ)
    (hM : 1 ≤ M) (hmM : M < m) :
    besselFourierCoeff (besselFejerKernelEven α M) (2 * m) = 0 := by
  rw [besselFourierCoeff_besselFejerKernelEven_two_mul α M m hM (by omega)]
  split_ifs <;> first | rfl | omega

/-- Vanishing of `besselFourierCoeff (besselFejerKernelEven α M)` at odd indices `2 * m + 1`. -/
theorem besselFourierCoeff_besselFejerKernelEven_two_mul_add_one (α : ℝ) (M m : ℕ)
    (hM : 1 ≤ M) :
    besselFourierCoeff (besselFejerKernelEven α M) (2 * m + 1) = 0 := by
  rw [besselFourierCoeff_besselFejerKernelEven α M (2 * m + 1) hM (by omega)]
  have hnot : ¬ Even (2 * m + 1) := Nat.not_even_iff_odd.mpr ⟨m, rfl⟩
  simp [hnot]

/-- Vanishing of `besselFourierCoeff (besselFejerKernelEven α M)` at arbitrary odd indices. -/
theorem besselFourierCoeff_besselFejerKernelEven_odd (α : ℝ) (M k : ℕ)
    (hM : 1 ≤ M) (hk : Odd k) :
    besselFourierCoeff (besselFejerKernelEven α M) k = 0 := by
  obtain ⟨m, rfl⟩ := hk
  exact besselFourierCoeff_besselFejerKernelEven_two_mul_add_one α M m hM

/-! ### Odd-frequency modified Bessel--Fejér kernel `K_M^{α,o}` -/

/-- Odd-frequency modified Bessel--Fejér kernel `K_M^{α,o}(x)`, equal to `1` for `M = 0` and
`∑_{m=1}^M (1 - m / (M + 1)) j_m^α J_0(j_{2m + 1} x)` for `1 ≤ M`. -/
def besselFejerKernelOdd (α : ℝ) (M : ℕ) (x : ℝ) : ℝ :=
  if M = 0 then 1
  else ∑ m ∈ Finset.Icc 1 M,
    (1 - (m : ℝ) / ((M : ℝ) + 1)) * (besselJZero m) ^ α *
      besselJ 0 (besselJZero (2 * m + 1) * x)

/-- Unfolding equality for `Papers.arxiv_2410_17681.besselFejerKernelOdd`. -/
theorem besselFejerKernelOdd_def (α : ℝ) (M : ℕ) (x : ℝ) :
    besselFejerKernelOdd α M x =
      if M = 0 then 1
      else ∑ m ∈ Finset.Icc 1 M,
        (1 - (m : ℝ) / ((M : ℝ) + 1)) * (besselJZero m) ^ α *
          besselJ 0 (besselJZero (2 * m + 1) * x) := by
  rfl

/-- Normalization `besselFejerKernelOdd α 0 x = 1` at `M = 0`. -/
@[simp, grind =]
theorem besselFejerKernelOdd_zero (α : ℝ) (x : ℝ) : besselFejerKernelOdd α 0 x = 1 := by
  simp [besselFejerKernelOdd_def]

/-- Sum representation of `Papers.arxiv_2410_17681.besselFejerKernelOdd` for `1 ≤ M`. -/
theorem besselFejerKernelOdd_of_pos (α : ℝ) {M : ℕ} (hM : 1 ≤ M) (x : ℝ) :
    besselFejerKernelOdd α M x =
      ∑ m ∈ Finset.Icc 1 M,
        (1 - (m : ℝ) / ((M : ℝ) + 1)) * (besselJZero m) ^ α *
          besselJ 0 (besselJZero (2 * m + 1) * x) := by
  rw [besselFejerKernelOdd_def]
  split_ifs <;> first | rfl | omega

/-- Vanishing of `Papers.arxiv_2410_17681.besselFejerKernelOdd` at `x = 1` for `1 ≤ M`. -/
theorem besselFejerKernelOdd_one (α : ℝ) {M : ℕ} (hM : 1 ≤ M) :
    besselFejerKernelOdd α M 1 = 0 := by
  rw [besselFejerKernelOdd_of_pos α hM]
  refine Finset.sum_eq_zero fun m hm ↦ ?_
  have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
  rw [mul_one, besselJ_besselJZero (by omega : 1 ≤ 2 * m + 1), mul_zero]

/-- Continuity of `x ↦ besselFejerKernelOdd α M x` on `ℝ`. -/
theorem continuous_besselFejerKernelOdd (α : ℝ) (M : ℕ) :
    Continuous (besselFejerKernelOdd α M) := by
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · simpa [funext (besselFejerKernelOdd_zero α)] using continuous_const
  · have hfun : besselFejerKernelOdd α M = fun x ↦ ∑ m ∈ Finset.Icc 1 M,
        ((1 - (m : ℝ) / ((M : ℝ) + 1)) * (besselJZero m) ^ α) *
          besselJ 0 (besselJZero (2 * m + 1) * x) :=
      funext (besselFejerKernelOdd_of_pos α hM)
    rw [hfun]
    exact continuous_besselSum M _ (fun m ↦ 2 * m + 1)

/-- Exact order-zero Bessel--Fourier coefficients of
`Papers.arxiv_2410_17681.besselFejerKernelOdd` for `1 ≤ M` and `1 ≤ k`. -/
theorem besselFourierCoeff_besselFejerKernelOdd (α : ℝ) (M k : ℕ) (hM : 1 ≤ M) (hk : 1 ≤ k) :
    besselFourierCoeff (besselFejerKernelOdd α M) k =
      if Odd k ∧ 3 ≤ k ∧ (k - 1) / 2 ≤ M then
        (1 - (((k - 1) / 2 : ℕ) : ℝ) / ((M : ℝ) + 1)) * (besselJZero ((k - 1) / 2)) ^ α
      else 0 := by
  let c : ℕ → ℝ := fun m ↦ (1 - (m : ℝ) / ((M : ℝ) + 1)) * (besselJZero m) ^ α
  have hfun : besselFejerKernelOdd α M = fun x ↦ ∑ m ∈ Finset.Icc 1 M,
      c m * besselJ 0 (besselJZero (2 * m + 1) * x) := by
    ext x
    rw [besselFejerKernelOdd_of_pos α hM x]
  rw [hfun, besselFourierCoeff_besselSum M k c (fun m ↦ 2 * m + 1)
    (fun m hm ↦ by have := (Finset.mem_Icc.mp hm).1; omega) hk]
  split_ifs with hcond
  · rcases hcond with ⟨hodd, hk3, hhalf⟩
    rcases hodd with ⟨m, rfl⟩
    have hm1 : 1 ≤ m := by omega
    have hdiv : ((2 * m + 1) - 1) / 2 = m := by omega
    rw [hdiv]
    rw [Finset.sum_eq_single_of_mem m (Finset.mem_Icc.mpr ⟨hm1, by omega⟩)]
    · simp [c]
    · intro n _ hnm
      split_ifs with heq
      · omega
      · rfl
  · refine Finset.sum_eq_zero fun m hm ↦ ?_
    rw [Finset.mem_Icc] at hm
    split_ifs with heq
    · exfalso
      exact hcond ⟨⟨m, by omega⟩, by omega, by omega⟩
    · rfl

/-- Vanishing of `besselFourierCoeff (besselFejerKernelOdd α M)` at arbitrary even indices. -/
theorem besselFourierCoeff_besselFejerKernelOdd_even (α : ℝ) (M k : ℕ)
    (hM : 1 ≤ M) (hk : Even k) :
    besselFourierCoeff (besselFejerKernelOdd α M) k = 0 := by
  rcases Nat.eq_zero_or_pos k with rfl | hkpos
  · exact besselFourierCoeff_zero _
  · rw [besselFourierCoeff_besselFejerKernelOdd α M k hM hkpos]
    have hnot : ¬ Odd k := Nat.not_odd_iff_even.mpr hk
    simp [hnot]

/-- Vanishing of `besselFourierCoeff (besselFejerKernelOdd α M)` at even indices `2 * m` for
`1 ≤ m`. -/
theorem besselFourierCoeff_besselFejerKernelOdd_two_mul (α : ℝ) (M m : ℕ)
    (hM : 1 ≤ M) (_hm : 1 ≤ m) :
    besselFourierCoeff (besselFejerKernelOdd α M) (2 * m) = 0 := by
  exact besselFourierCoeff_besselFejerKernelOdd_even α M (2 * m) hM ⟨m, by omega⟩

/-- Vanishing of `besselFourierCoeff (besselFejerKernelOdd α M)` at index `1`. -/
theorem besselFourierCoeff_besselFejerKernelOdd_one (α : ℝ) (M : ℕ) (hM : 1 ≤ M) :
    besselFourierCoeff (besselFejerKernelOdd α M) 1 = 0 := by
  rw [besselFourierCoeff_besselFejerKernelOdd α M 1 hM le_rfl]
  simp

/-- Specialization of `besselFourierCoeff_besselFejerKernelOdd` at odd index `2 * m + 1` for
`1 ≤ m`. -/
theorem besselFourierCoeff_besselFejerKernelOdd_two_mul_add_one (α : ℝ) (M m : ℕ)
    (hM : 1 ≤ M) (hm : 1 ≤ m) :
    besselFourierCoeff (besselFejerKernelOdd α M) (2 * m + 1) =
      if m ≤ M then (1 - (m : ℝ) / ((M : ℝ) + 1)) * (besselJZero m) ^ α else 0 := by
  rw [besselFourierCoeff_besselFejerKernelOdd α M (2 * m + 1) hM (by omega)]
  have hodd : Odd (2 * m + 1) := ⟨m, rfl⟩
  have h3 : 3 ≤ 2 * m + 1 := by omega
  simp [hodd, h3]

/-- Value of `besselFourierCoeff (besselFejerKernelOdd α M) (2 * m + 1)` when `1 ≤ m ≤ M`. -/
theorem besselFourierCoeff_besselFejerKernelOdd_two_mul_add_one_of_le (α : ℝ) (M m : ℕ)
    (hM : 1 ≤ M) (hm : 1 ≤ m) (hmM : m ≤ M) :
    besselFourierCoeff (besselFejerKernelOdd α M) (2 * m + 1) =
      (1 - (m : ℝ) / ((M : ℝ) + 1)) * (besselJZero m) ^ α := by
  rw [besselFourierCoeff_besselFejerKernelOdd_two_mul_add_one α M m hM hm]
  split_ifs; rfl

/-- Vanishing of `besselFourierCoeff (besselFejerKernelOdd α M) (2 * m + 1)` for `M < m`. -/
theorem besselFourierCoeff_besselFejerKernelOdd_two_mul_add_one_of_lt (α : ℝ) (M m : ℕ)
    (hM : 1 ≤ M) (hmM : M < m) :
    besselFourierCoeff (besselFejerKernelOdd α M) (2 * m + 1) = 0 := by
  rw [besselFourierCoeff_besselFejerKernelOdd_two_mul_add_one α M m hM (by omega)]
  split_ifs <;> first | rfl | omega

/-! ### Kernel nonnegativity conjecture -/

/-- Nonnegativity conjecture: for every `0 ≤ α ≤ 1 / 2`, `1 ≤ M`, and
`x ∈ [0, 1]`, the modified Bessel--Fejér kernel satisfies `0 ≤ besselFejerKernel α M x`. -/
def BesselFejerNonneg : Prop :=
  ∀ α : ℝ, 0 ≤ α → α ≤ 1 / 2 → ∀ M : ℕ, 1 ≤ M → ∀ x ∈ Set.Icc (0 : ℝ) 1,
    0 ≤ besselFejerKernel α M x

/-- Unfolding equality for `Papers.arxiv_2410_17681.BesselFejerNonneg`. -/
theorem besselFejerNonneg_def :
    BesselFejerNonneg =
      (∀ α : ℝ, 0 ≤ α → α ≤ 1 / 2 → ∀ M : ℕ, 1 ≤ M → ∀ x ∈ Set.Icc (0 : ℝ) 1,
        0 ≤ besselFejerKernel α M x) := by
  rfl

/-- Characterization of `Papers.arxiv_2410_17681.BesselFejerNonneg`. -/
@[simp, grind =]
theorem besselFejerNonneg_iff :
    BesselFejerNonneg ↔
      ∀ α : ℝ, 0 ≤ α → α ≤ 1 / 2 → ∀ M : ℕ, 1 ≤ M → ∀ x ∈ Set.Icc (0 : ℝ) 1,
        0 ≤ besselFejerKernel α M x := by
  exact Iff.rfl

end Papers.arxiv_2410_17681
