module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Yuan Liu, Ruichen Zhang, Ruihong Jiang, Yongdong Zhu, Huimin Hu, Qiang Ni, Zesong Fei, and
Dusit Niyato, "STAR-RIS Enabled ISAC Systems: Joint Rate Splitting and Beamforming
Optimization", arXiv:2411.09154 (v1), https://arxiv.org/abs/2411.09154v1. Original paper
copyright (c) 2024 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2411_09154.AlgorithmConvergence
public import Mathlib.Analysis.Asymptotics.Defs

/-!
# Interior-Point Method Computational Complexity Analysis

Formalization of the per-iteration and total interior-point method (IPM) arithmetic operation
counts for the active and passive semidefinite subproblems, together with the asymptotic
$O(K^{11/2})$ and $\Theta(K^{11/2})$ complexity orders of the proposed STAR-RIS RSMA-ISAC
algorithm and STAR-RIS SDMA benchmark versus the $O(K^6)$ and $\Theta(K^6)$ complexity orders
of the STAR-RIS NOMA benchmark under $M = N = K$, from Section III-C and Table I of
`arXiv:2411.09154v1`.

All declarations in this module are proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2411_09154.pb1SubproblemOps`,
  `Papers.arxiv_2411_09154.pb2SubproblemOps`: per-iteration IPM operation counts for the active
  and passive linear matrix inequality subproblems.
- `Papers.arxiv_2411_09154.proposedAlgOps`,
  `Papers.arxiv_2411_09154.nomaBenchmarkOps`,
  `Papers.arxiv_2411_09154.sdmaBenchmarkOps`: total IPM operation counts across active and
  passive inner iterations for the proposed RSMA-ISAC scheme, NOMA benchmark, and SDMA benchmark.
- `Papers.arxiv_2411_09154.pb1SubproblemOps_le`,
  `Papers.arxiv_2411_09154.pb2SubproblemOps_le`,
  `Papers.arxiv_2411_09154.proposedAlgOps_isBigO`,
  `Papers.arxiv_2411_09154.sdmaBenchmarkOps_isBigO`,
  `Papers.arxiv_2411_09154.nomaBenchmarkOps_isBigO`,
  `Papers.arxiv_2411_09154.proposedAlgOps_isTheta`,
  `Papers.arxiv_2411_09154.sdmaBenchmarkOps_isTheta`,
  `Papers.arxiv_2411_09154.nomaBenchmarkOps_isTheta`: explicit non-asymptotic polynomial bounds
  and asymptotic `=O[Filter.atTop]` / `=Θ[Filter.atTop]` complexity orders $O(K^{11/2})$,
  $\Theta(K^{11/2})$, $O(K^6)$, and $\Theta(K^6)$.

## Source correspondence

- Section III-C complexity formulas (`\label{complexity_analysis_2}`,
  `TCCN-double_column.tex:1393-1416`): `pb1SubproblemOps`, `pb2SubproblemOps`,
  `pb1SubproblemOps_le`, `pb2SubproblemOps_le`.
- Table I (`\label{table_complexity}`, `TCCN-double_column.tex:1421-1441`): `proposedAlgOps`,
  `nomaBenchmarkOps`, `sdmaBenchmarkOps`, `proposedAlgOps_isBigO`, `sdmaBenchmarkOps_isBigO`,
  `nomaBenchmarkOps_isBigO`, `proposedAlgOps_isTheta`, `sdmaBenchmarkOps_isTheta`,
  `nomaBenchmarkOps_isTheta`.

## Source notes

- Table I (`TCCN-double_column.tex:1432`) writes lowercase $k^2$ in $\sqrt{k^2 + 3K + 4}$ for
  the NOMA benchmark; `nomaBenchmarkOps` uses $K^2$.
-/

public section

namespace Papers.arxiv_2411_09154

section ComplexityAnalysis

/-- Per-iteration interior-point method operation count for the active beamforming subproblem with
`N` BS antennas, `K` ground terminals, and `n1` scalar variables:
$n_1 \sqrt{6K + 5} \left((K + 2)(N^3 + n_1 N^2) + 5K + 5K n_1 + 3 n_1 + 3 + n_1^2\right)$. -/
noncomputable def pb1SubproblemOps (N K n1 : ℝ) : ℝ :=
  n1 * Real.sqrt (6 * K + 5) *
    ((K + 2) * (N ^ 3 + n1 * N ^ 2) + 5 * K + 5 * K * n1 + 3 * n1 + 3 + n1 ^ 2)

/-- Per-iteration interior-point method operation count for the passive STAR-RIS subproblem with
`M` STAR-RIS elements, `K` ground terminals, and `n2` matrix variables:
$n_2 \sqrt{2K + 3M + 4} \left(2 M^3 + 2 M^2 n_2 + 2 K n_2 + 2K + 3 M n_2 + 3M + 2 n_2 +
n_2^2\right)$. -/
noncomputable def pb2SubproblemOps (M K n2 : ℝ) : ℝ :=
  n2 * Real.sqrt (2 * K + 3 * M + 4) *
    (2 * M ^ 3 + 2 * M ^ 2 * n2 + 2 * K * n2 + 2 * K + 3 * M * n2 + 3 * M + 2 * n2 + n2 ^ 2)

/-- Total interior-point method operation count of the proposed STAR-RIS RSMA-ISAC algorithm over
`I1` active iterations and `I2` passive iterations. -/
noncomputable def proposedAlgOps (N M K I1 I2 n1 n2 : ℝ) : ℝ :=
  I1 * pb1SubproblemOps N K n1 + I2 * pb2SubproblemOps M K n2

/-- Total interior-point method operation count of the STAR-RIS NOMA benchmark over `I3` active
iterations and `I4` passive iterations. -/
noncomputable def nomaBenchmarkOps (N M K I3 I4 n3 n4 : ℝ) : ℝ :=
  I3 * (n3 * Real.sqrt (K ^ 2 + 3 * K + 4) *
      ((K + 2) * (N ^ 3 + n3 * N ^ 2) + K ^ 2 * (n3 + 1) + 3 * K * n3 + n3 ^ 2)) +
    I4 * (n4 * Real.sqrt (K ^ 2 + 3 * M + K + 3) *
      (2 * M ^ 3 + 2 * M ^ 2 * n4 + (K ^ 2 + 3 * M + K + 1) * (n4 + 1) + n4 ^ 2))

/-- Total interior-point method operation count of the STAR-RIS SDMA benchmark over `I5` active
iterations and `I6` passive iterations. -/
noncomputable def sdmaBenchmarkOps (N M K I5 I6 n5 n6 : ℝ) : ℝ :=
  I5 * (n5 * Real.sqrt (3 * K + 5) *
      ((K + 2) * (N ^ 3 + n5 * N ^ 2) + 2 * K + 2 * K * n5 + 3 * n5 + 3 + n5 ^ 2)) +
    I6 * (n6 * Real.sqrt (K + 3 * M + 4) *
      (2 * M ^ 3 + 2 * M ^ 2 * n6 + K * n6 + K + 3 * M * n6 + 3 * M + 2 * n6 + n6 ^ 2))

@[simp] theorem pb1SubproblemOps_apply (N K n1 : ℝ) :
    pb1SubproblemOps N K n1 =
      n1 * Real.sqrt (6 * K + 5) *
        ((K + 2) * (N ^ 3 + n1 * N ^ 2) + 5 * K + 5 * K * n1 + 3 * n1 + 3 + n1 ^ 2) := by
  rfl

@[simp] theorem pb2SubproblemOps_apply (M K n2 : ℝ) :
    pb2SubproblemOps M K n2 =
      n2 * Real.sqrt (2 * K + 3 * M + 4) *
        (2 * M ^ 3 + 2 * M ^ 2 * n2 + 2 * K * n2 + 2 * K + 3 * M * n2 + 3 * M + 2 * n2 +
          n2 ^ 2) := by
  rfl

@[simp] theorem proposedAlgOps_apply (N M K I1 I2 n1 n2 : ℝ) :
    proposedAlgOps N M K I1 I2 n1 n2 =
      I1 * pb1SubproblemOps N K n1 + I2 * pb2SubproblemOps M K n2 := by
  rfl

@[simp] theorem nomaBenchmarkOps_apply (N M K I3 I4 n3 n4 : ℝ) :
    nomaBenchmarkOps N M K I3 I4 n3 n4 =
      I3 * (n3 * Real.sqrt (K ^ 2 + 3 * K + 4) *
          ((K + 2) * (N ^ 3 + n3 * N ^ 2) + K ^ 2 * (n3 + 1) + 3 * K * n3 + n3 ^ 2)) +
        I4 * (n4 * Real.sqrt (K ^ 2 + 3 * M + K + 3) *
          (2 * M ^ 3 + 2 * M ^ 2 * n4 + (K ^ 2 + 3 * M + K + 1) * (n4 + 1) + n4 ^ 2)) := by
  rfl

@[simp] theorem sdmaBenchmarkOps_apply (N M K I5 I6 n5 n6 : ℝ) :
    sdmaBenchmarkOps N M K I5 I6 n5 n6 =
      I5 * (n5 * Real.sqrt (3 * K + 5) *
          ((K + 2) * (N ^ 3 + n5 * N ^ 2) + 2 * K + 2 * K * n5 + 3 * n5 + 3 + n5 ^ 2)) +
        I6 * (n6 * Real.sqrt (K + 3 * M + 4) *
          (2 * M ^ 3 + 2 * M ^ 2 * n6 + K * n6 + K + 3 * M * n6 + 3 * M + 2 * n6 + n6 ^ 2)) := by
  rfl

private lemma sqrt_linear_le {a b K : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hK : 1 ≤ K) :
    Real.sqrt (a * K + b) ≤ Real.sqrt (a + b) * K ^ ((1 : ℝ) / 2) := by
  have hle : a * K + b ≤ (a + b) * K := by nlinarith
  calc Real.sqrt (a * K + b)
      ≤ Real.sqrt ((a + b) * K) := Real.sqrt_le_sqrt hle
    _ = Real.sqrt (a + b) * Real.sqrt K := Real.sqrt_mul (add_nonneg ha hb) K
    _ = Real.sqrt (a + b) * K ^ ((1 : ℝ) / 2) := by rw [Real.sqrt_eq_rpow K]

private lemma sqrt_quad_le {a b c K : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hK : 1 ≤ K) :
    Real.sqrt (a * K ^ 2 + b * K + c) ≤ Real.sqrt (a + b + c) * K := by
  have hK0 : 0 ≤ K := le_trans zero_le_one hK
  have hK_sq : K ≤ K ^ 2 := by nlinarith
  have h1_sq : 1 ≤ K ^ 2 := by nlinarith
  have hle : a * K ^ 2 + b * K + c ≤ (a + b + c) * K ^ 2 := by
    nlinarith [mul_nonneg ha (sq_nonneg K), mul_nonneg hb (sub_nonneg.mpr hK_sq),
      mul_nonneg hc (sub_nonneg.mpr h1_sq)]
  calc Real.sqrt (a * K ^ 2 + b * K + c)
      ≤ Real.sqrt ((a + b + c) * K ^ 2) := Real.sqrt_le_sqrt hle
    _ = Real.sqrt (a + b + c) * Real.sqrt (K ^ 2) := Real.sqrt_mul (by positivity) (K ^ 2)
    _ = Real.sqrt (a + b + c) * K := by rw [Real.sqrt_sq hK0]

private lemma rpow_eleven_halves_eq {K : ℝ} (hK : 0 < K) :
    K * K ^ ((1 : ℝ) / 2) * K ^ 4 = K ^ ((11 : ℝ) / 2) := by
  rw [← Real.rpow_natCast K 4]
  conv_lhs =>
    arg 1
    arg 1
    rw [← Real.rpow_one K]
  rw [← Real.rpow_add hK, ← Real.rpow_add hK]
  norm_num

private lemma rpow_seven_halves_le_eleven_halves {K : ℝ} (hK : 1 ≤ K) :
    K ^ ((1 : ℝ) / 2) * K ^ 3 ≤ K ^ ((11 : ℝ) / 2) := by
  have hK0 : 0 < K := lt_of_lt_of_le zero_lt_one hK
  have h3 : K ^ 3 = K ^ (3 : ℝ) := (Real.rpow_natCast K 3).symm
  rw [h3, ← Real.rpow_add hK0]
  exact Real.rpow_le_rpow_of_exponent_le hK (by norm_num)

/-- Explicit upper bound for `pb1SubproblemOps` under $M = N = K \ge 1$ and $n_1 = 4K$:
`pb1SubproblemOps K K (4 * K) ≤ 284 * Real.sqrt 11 * K ^ ((11 : ℝ) / 2)`. -/
theorem pb1SubproblemOps_le {K : ℝ} (hK : 1 ≤ K) :
    pb1SubproblemOps K K (4 * K) ≤ 284 * Real.sqrt 11 * K ^ ((11 : ℝ) / 2) := by
  have hK0 : 0 < K := lt_of_lt_of_le zero_lt_one hK
  rw [pb1SubproblemOps_apply]
  have hsqrt : Real.sqrt (6 * K + 5) ≤ Real.sqrt 11 * K ^ ((1 : ℝ) / 2) := by
    simpa [show (6 : ℝ) + 5 = 11 by norm_num] using
      sqrt_linear_le (a := 6) (b := 5) (by norm_num) (by norm_num) hK
  have hK_le4 : K ≤ K ^ 4 := by simpa using pow_le_pow_right₀ hK (by norm_num : 1 ≤ 4)
  have hK2_le4 : K ^ 2 ≤ K ^ 4 := pow_le_pow_right₀ hK (by norm_num : 2 ≤ 4)
  have hK3_le4 : K ^ 3 ≤ K ^ 4 := pow_le_pow_right₀ hK (by norm_num : 3 ≤ 4)
  have h1_le4 : 1 ≤ K ^ 4 := one_le_pow₀ hK
  have hpoly :
      (K + 2) * (K ^ 3 + 4 * K * K ^ 2) + 5 * K + 5 * K * (4 * K) +
        3 * (4 * K) + 3 + (4 * K) ^ 2 ≤ 71 * K ^ 4 := by
    calc (K + 2) * (K ^ 3 + 4 * K * K ^ 2) + 5 * K + 5 * K * (4 * K) +
          3 * (4 * K) + 3 + (4 * K) ^ 2
        = 5 * K ^ 4 + 10 * K ^ 3 + 36 * K ^ 2 + 17 * K + 3 * 1 := by ring
      _ ≤ 5 * K ^ 4 + 10 * K ^ 4 + 36 * K ^ 4 + 17 * K ^ 4 + 3 * K ^ 4 := by gcongr
      _ = 71 * K ^ 4 := by ring
  have hpoly_nn : 0 ≤ (K + 2) * (K ^ 3 + 4 * K * K ^ 2) + 5 * K + 5 * K * (4 * K) +
      3 * (4 * K) + 3 + (4 * K) ^ 2 := by positivity
  calc 4 * K * Real.sqrt (6 * K + 5) *
        ((K + 2) * (K ^ 3 + 4 * K * K ^ 2) + 5 * K + 5 * K * (4 * K) +
          3 * (4 * K) + 3 + (4 * K) ^ 2)
      ≤ 4 * K * (Real.sqrt 11 * K ^ ((1 : ℝ) / 2)) * (71 * K ^ 4) := by
        gcongr
    _ = 284 * Real.sqrt 11 * (K * K ^ ((1 : ℝ) / 2) * K ^ 4) := by ring
    _ = 284 * Real.sqrt 11 * K ^ ((11 : ℝ) / 2) := by rw [rpow_eleven_halves_eq hK0]

/-- Explicit upper bound for `pb2SubproblemOps` under $M = N = K \ge 1$ and $n_2 = 1$:
`pb2SubproblemOps K K 1 ≤ 51 * K ^ ((11 : ℝ) / 2)`. -/
theorem pb2SubproblemOps_le {K : ℝ} (hK : 1 ≤ K) :
    pb2SubproblemOps K K 1 ≤ 51 * K ^ ((11 : ℝ) / 2) := by
  rw [pb2SubproblemOps_apply]
  have hsqrt : Real.sqrt (2 * K + 3 * K + 4) ≤ 3 * K ^ ((1 : ℝ) / 2) := by
    have h9 : Real.sqrt (5 + 4 : ℝ) = 3 := by
      rw [show (5 + 4 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have hs := sqrt_linear_le (a := 5) (b := 4) (by norm_num) (by norm_num) hK
    rw [h9] at hs
    simpa [show 2 * K + 3 * K + 4 = 5 * K + 4 by ring] using hs
  have hK_le3 : K ≤ K ^ 3 := by simpa using pow_le_pow_right₀ hK (by norm_num : 1 ≤ 3)
  have hK2_le3 : K ^ 2 ≤ K ^ 3 := pow_le_pow_right₀ hK (by norm_num : 2 ≤ 3)
  have h1_le3 : 1 ≤ K ^ 3 := one_le_pow₀ hK
  have hpoly :
      2 * K ^ 3 + 2 * K ^ 2 * 1 + 2 * K * 1 + 2 * K + 3 * K * 1 + 3 * K + 2 * 1 + 1 ^ 2 ≤
        17 * K ^ 3 := by
    calc 2 * K ^ 3 + 2 * K ^ 2 * 1 + 2 * K * 1 + 2 * K + 3 * K * 1 + 3 * K + 2 * 1 + 1 ^ 2
        = 2 * K ^ 3 + 2 * K ^ 2 + 10 * K + 3 * 1 := by ring
      _ ≤ 2 * K ^ 3 + 2 * K ^ 3 + 10 * K ^ 3 + 3 * K ^ 3 := by gcongr
      _ = 17 * K ^ 3 := by ring
  have hpoly_nn : 0 ≤ 2 * K ^ 3 + 2 * K ^ 2 * 1 + 2 * K * 1 + 2 * K + 3 * K * 1 + 3 * K +
      2 * 1 + 1 ^ 2 := by positivity
  calc 1 * Real.sqrt (2 * K + 3 * K + 4) *
        (2 * K ^ 3 + 2 * K ^ 2 * 1 + 2 * K * 1 + 2 * K + 3 * K * 1 + 3 * K + 2 * 1 + 1 ^ 2)
      ≤ 1 * (3 * K ^ ((1 : ℝ) / 2)) * (17 * K ^ 3) := by gcongr
    _ = 51 * (K ^ ((1 : ℝ) / 2) * K ^ 3) := by ring
    _ ≤ 51 * K ^ ((11 : ℝ) / 2) :=
        mul_le_mul_of_nonneg_left (rpow_seven_halves_le_eleven_halves hK) (by norm_num)

/-- Asymptotic complexity order $O(K^{11/2})$ of the proposed STAR-RIS RSMA-ISAC algorithm when
$M = N = K$, $n_1 = 4K$, and $n_2 = 1$. -/
theorem proposedAlgOps_isBigO (I1 I2 : ℝ) (hI1 : 0 ≤ I1) (hI2 : 0 ≤ I2) :
    (fun k : ℕ ↦ proposedAlgOps k k k I1 I2 (4 * k) 1) =O[Filter.atTop]
      (fun k : ℕ ↦ (k : ℝ) ^ ((11 : ℝ) / 2)) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨284 * Real.sqrt 11 * I1 + 51 * I2, Filter.eventually_atTop.mpr ⟨1, fun k hk ↦ ?_⟩⟩
  have hkR : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have h1 := pb1SubproblemOps_le hkR
  have h2 := pb2SubproblemOps_le hkR
  have hops_nn : 0 ≤ proposedAlgOps (k : ℝ) (k : ℝ) (k : ℝ) I1 I2 (4 * (k : ℝ)) 1 := by
    rw [proposedAlgOps_apply, pb1SubproblemOps_apply, pb2SubproblemOps_apply]; positivity
  have hrpow_nn : 0 ≤ (k : ℝ) ^ ((11 : ℝ) / 2) := Real.rpow_nonneg (by positivity) _
  rw [Real.norm_of_nonneg hops_nn, Real.norm_of_nonneg hrpow_nn, proposedAlgOps_apply]
  calc I1 * pb1SubproblemOps (k : ℝ) (k : ℝ) (4 * (k : ℝ)) +
        I2 * pb2SubproblemOps (k : ℝ) (k : ℝ) 1
      ≤ I1 * (284 * Real.sqrt 11 * (k : ℝ) ^ ((11 : ℝ) / 2)) +
        I2 * (51 * (k : ℝ) ^ ((11 : ℝ) / 2)) := by gcongr
    _ = (284 * Real.sqrt 11 * I1 + 51 * I2) * (k : ℝ) ^ ((11 : ℝ) / 2) := by ring

/-- Asymptotic complexity order $O(K^{11/2})$ of the STAR-RIS SDMA benchmark when $M = N = K$,
$n_5 = 4K$, and $n_6 = 1$. -/
theorem sdmaBenchmarkOps_isBigO (I5 I6 : ℝ) (hI5 : 0 ≤ I5) (hI6 : 0 ≤ I6) :
    (fun k : ℕ ↦ sdmaBenchmarkOps k k k I5 I6 (4 * k) 1) =O[Filter.atTop]
      (fun k : ℕ ↦ (k : ℝ) ^ ((11 : ℝ) / 2)) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨224 * Real.sqrt 8 * I5 + 48 * I6, Filter.eventually_atTop.mpr ⟨1, fun k hk ↦ ?_⟩⟩
  have hkR : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hkPos : (0 : ℝ) < (k : ℝ) := lt_of_lt_of_le zero_lt_one hkR
  have hk_le4 : (k : ℝ) ≤ (k : ℝ) ^ 4 := by
    simpa using pow_le_pow_right₀ hkR (by norm_num : 1 ≤ 4)
  have hk2_le4 : (k : ℝ) ^ 2 ≤ (k : ℝ) ^ 4 := pow_le_pow_right₀ hkR (by norm_num : 2 ≤ 4)
  have hk3_le4 : (k : ℝ) ^ 3 ≤ (k : ℝ) ^ 4 := pow_le_pow_right₀ hkR (by norm_num : 3 ≤ 4)
  have h1_le4 : (1 : ℝ) ≤ (k : ℝ) ^ 4 := one_le_pow₀ hkR
  have hk_le3 : (k : ℝ) ≤ (k : ℝ) ^ 3 := by
    simpa using pow_le_pow_right₀ hkR (by norm_num : 1 ≤ 3)
  have hk2_le3 : (k : ℝ) ^ 2 ≤ (k : ℝ) ^ 3 := pow_le_pow_right₀ hkR (by norm_num : 2 ≤ 3)
  have h1_le3 : (1 : ℝ) ≤ (k : ℝ) ^ 3 := one_le_pow₀ hkR
  have hs1 : Real.sqrt (3 * (k : ℝ) + 5) ≤ Real.sqrt 8 * (k : ℝ) ^ ((1 : ℝ) / 2) := by
    simpa [show (3 : ℝ) + 5 = 8 by norm_num] using
      sqrt_linear_le (a := 3) (b := 5) (by norm_num) (by norm_num) hkR
  have hs2 :
      Real.sqrt ((k : ℝ) + 3 * (k : ℝ) + 4) ≤ Real.sqrt 8 * (k : ℝ) ^ ((1 : ℝ) / 2) := by
    have h := sqrt_linear_le (a := 4) (b := 4) (by norm_num) (by norm_num) hkR
    simpa [show (k : ℝ) + 3 * (k : ℝ) + 4 = 4 * (k : ℝ) + 4 by ring,
      show (4 : ℝ) + 4 = 8 by norm_num] using h
  have hp1 :
      ((k : ℝ) + 2) * ((k : ℝ) ^ 3 + 4 * (k : ℝ) * (k : ℝ) ^ 2) + 2 * (k : ℝ) +
        2 * (k : ℝ) * (4 * (k : ℝ)) + 3 * (4 * (k : ℝ)) + 3 + (4 * (k : ℝ)) ^ 2 ≤
        56 * (k : ℝ) ^ 4 := by
    calc ((k : ℝ) + 2) * ((k : ℝ) ^ 3 + 4 * (k : ℝ) * (k : ℝ) ^ 2) + 2 * (k : ℝ) +
          2 * (k : ℝ) * (4 * (k : ℝ)) + 3 * (4 * (k : ℝ)) + 3 + (4 * (k : ℝ)) ^ 2
        = 5 * (k : ℝ) ^ 4 + 10 * (k : ℝ) ^ 3 + 24 * (k : ℝ) ^ 2 +
            14 * (k : ℝ) + 3 * 1 := by ring
      _ ≤ 5 * (k : ℝ) ^ 4 + 10 * (k : ℝ) ^ 4 + 24 * (k : ℝ) ^ 4 + 14 * (k : ℝ) ^ 4 +
          3 * (k : ℝ) ^ 4 := by gcongr
      _ = 56 * (k : ℝ) ^ 4 := by ring
  have hp2 :
      2 * (k : ℝ) ^ 3 + 2 * (k : ℝ) ^ 2 * 1 + (k : ℝ) * 1 + (k : ℝ) +
        3 * (k : ℝ) * 1 + 3 * (k : ℝ) + 2 * 1 + 1 ^ 2 ≤ 15 * (k : ℝ) ^ 3 := by
    calc 2 * (k : ℝ) ^ 3 + 2 * (k : ℝ) ^ 2 * 1 + (k : ℝ) * 1 + (k : ℝ) +
          3 * (k : ℝ) * 1 + 3 * (k : ℝ) + 2 * 1 + 1 ^ 2
        = 2 * (k : ℝ) ^ 3 + 2 * (k : ℝ) ^ 2 + 8 * (k : ℝ) + 3 * 1 := by ring
      _ ≤ 2 * (k : ℝ) ^ 3 + 2 * (k : ℝ) ^ 3 + 8 * (k : ℝ) ^ 3 +
          3 * (k : ℝ) ^ 3 := by gcongr
      _ = 15 * (k : ℝ) ^ 3 := by ring
  have h8_le : Real.sqrt 8 ≤ 3 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3)]
    exact Real.sqrt_le_sqrt (by norm_num)
  have hops_nn : 0 ≤ sdmaBenchmarkOps (k : ℝ) (k : ℝ) (k : ℝ) I5 I6 (4 * (k : ℝ)) 1 := by
    rw [sdmaBenchmarkOps_apply]; positivity
  have hrpow_nn : 0 ≤ (k : ℝ) ^ ((11 : ℝ) / 2) := Real.rpow_nonneg (by positivity) _
  rw [Real.norm_of_nonneg hops_nn, Real.norm_of_nonneg hrpow_nn, sdmaBenchmarkOps_apply]
  have ht1 :
      4 * (k : ℝ) * Real.sqrt (3 * (k : ℝ) + 5) *
        (((k : ℝ) + 2) * ((k : ℝ) ^ 3 + 4 * (k : ℝ) * (k : ℝ) ^ 2) + 2 * (k : ℝ) +
          2 * (k : ℝ) * (4 * (k : ℝ)) + 3 * (4 * (k : ℝ)) + 3 + (4 * (k : ℝ)) ^ 2) ≤
        224 * Real.sqrt 8 * (k : ℝ) ^ ((11 : ℝ) / 2) := by
    have hnn : 0 ≤ ((k : ℝ) + 2) * ((k : ℝ) ^ 3 + 4 * (k : ℝ) * (k : ℝ) ^ 2) + 2 * (k : ℝ) +
        2 * (k : ℝ) * (4 * (k : ℝ)) + 3 * (4 * (k : ℝ)) + 3 + (4 * (k : ℝ)) ^ 2 := by
      positivity
    calc 4 * (k : ℝ) * Real.sqrt (3 * (k : ℝ) + 5) * _
        ≤ 4 * (k : ℝ) * (Real.sqrt 8 * (k : ℝ) ^ ((1 : ℝ) / 2)) *
            (56 * (k : ℝ) ^ 4) := by gcongr
      _ = 224 * Real.sqrt 8 * ((k : ℝ) * (k : ℝ) ^ ((1 : ℝ) / 2) * (k : ℝ) ^ 4) := by ring
      _ = 224 * Real.sqrt 8 * (k : ℝ) ^ ((11 : ℝ) / 2) := by
          rw [rpow_eleven_halves_eq hkPos]
  have ht2 :
      1 * Real.sqrt ((k : ℝ) + 3 * (k : ℝ) + 4) *
        (2 * (k : ℝ) ^ 3 + 2 * (k : ℝ) ^ 2 * 1 + (k : ℝ) * 1 + (k : ℝ) +
          3 * (k : ℝ) * 1 + 3 * (k : ℝ) + 2 * 1 + 1 ^ 2) ≤
        48 * (k : ℝ) ^ ((11 : ℝ) / 2) := by
    have hnn : 0 ≤ 2 * (k : ℝ) ^ 3 + 2 * (k : ℝ) ^ 2 * 1 + (k : ℝ) * 1 + (k : ℝ) +
        3 * (k : ℝ) * 1 + 3 * (k : ℝ) + 2 * 1 + 1 ^ 2 := by positivity
    calc 1 * Real.sqrt ((k : ℝ) + 3 * (k : ℝ) + 4) * _
        ≤ 1 * (Real.sqrt 8 * (k : ℝ) ^ ((1 : ℝ) / 2)) * (15 * (k : ℝ) ^ 3) := by gcongr
      _ ≤ 1 * (3 * (k : ℝ) ^ ((1 : ℝ) / 2)) * (15 * (k : ℝ) ^ 3) := by gcongr
      _ = 45 * ((k : ℝ) ^ ((1 : ℝ) / 2) * (k : ℝ) ^ 3) := by ring
      _ ≤ 45 * (k : ℝ) ^ ((11 : ℝ) / 2) :=
          mul_le_mul_of_nonneg_left (rpow_seven_halves_le_eleven_halves hkR) (by norm_num)
      _ ≤ 48 * (k : ℝ) ^ ((11 : ℝ) / 2) := by gcongr; norm_num
  calc I5 * _ + I6 * _
      ≤ I5 * (224 * Real.sqrt 8 * (k : ℝ) ^ ((11 : ℝ) / 2)) +
        I6 * (48 * (k : ℝ) ^ ((11 : ℝ) / 2)) := by gcongr
    _ = (224 * Real.sqrt 8 * I5 + 48 * I6) * (k : ℝ) ^ ((11 : ℝ) / 2) := by ring

/-- Asymptotic complexity order $O(K^6)$ of the STAR-RIS NOMA benchmark when $M = N = K$,
$n_3 = 4K$, and $n_4 = 1$. -/
theorem nomaBenchmarkOps_isBigO (I3 I4 : ℝ) (hI3 : 0 ≤ I3) (hI4 : 0 ≤ I4) :
    (fun k : ℕ ↦ nomaBenchmarkOps k k k I3 I4 (4 * k) 1) =O[Filter.atTop]
      (fun k : ℕ ↦ (k : ℝ) ^ (6 : ℝ)) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨192 * Real.sqrt 8 * I3 + 51 * I4, Filter.eventually_atTop.mpr ⟨1, fun k hk ↦ ?_⟩⟩
  have hkR : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hk_le4 : (k : ℝ) ≤ (k : ℝ) ^ 4 := by
    simpa using pow_le_pow_right₀ hkR (by norm_num : 1 ≤ 4)
  have hk2_le4 : (k : ℝ) ^ 2 ≤ (k : ℝ) ^ 4 := pow_le_pow_right₀ hkR (by norm_num : 2 ≤ 4)
  have hk3_le4 : (k : ℝ) ^ 3 ≤ (k : ℝ) ^ 4 := pow_le_pow_right₀ hkR (by norm_num : 3 ≤ 4)
  have hk_le3 : (k : ℝ) ≤ (k : ℝ) ^ 3 := by
    simpa using pow_le_pow_right₀ hkR (by norm_num : 1 ≤ 3)
  have hk2_le3 : (k : ℝ) ^ 2 ≤ (k : ℝ) ^ 3 := pow_le_pow_right₀ hkR (by norm_num : 2 ≤ 3)
  have h1_le3 : (1 : ℝ) ≤ (k : ℝ) ^ 3 := one_le_pow₀ hkR
  have hs1 : Real.sqrt ((k : ℝ) ^ 2 + 3 * (k : ℝ) + 4) ≤ Real.sqrt 8 * (k : ℝ) := by
    simpa [one_mul, show (1 + 3 + 4 : ℝ) = 8 by norm_num] using
      sqrt_quad_le (a := 1) (b := 3) (c := 4) (by norm_num) (by norm_num) (by norm_num) hkR
  have hs2 :
      Real.sqrt ((k : ℝ) ^ 2 + 3 * (k : ℝ) + (k : ℝ) + 3) ≤ Real.sqrt 8 * (k : ℝ) := by
    have h :=
      sqrt_quad_le (a := 1) (b := 4) (c := 3) (by norm_num) (by norm_num) (by norm_num) hkR
    simpa [one_mul, show (k : ℝ) ^ 2 + 3 * (k : ℝ) + (k : ℝ) + 3 =
        (k : ℝ) ^ 2 + 4 * (k : ℝ) + 3 by ring,
      show (1 + 4 + 3 : ℝ) = 8 by norm_num] using h
  have hp1 :
      ((k : ℝ) + 2) * ((k : ℝ) ^ 3 + 4 * (k : ℝ) * (k : ℝ) ^ 2) +
        (k : ℝ) ^ 2 * (4 * (k : ℝ) + 1) + 3 * (k : ℝ) * (4 * (k : ℝ)) + (4 * (k : ℝ)) ^ 2 ≤
        48 * (k : ℝ) ^ 4 := by
    calc ((k : ℝ) + 2) * ((k : ℝ) ^ 3 + 4 * (k : ℝ) * (k : ℝ) ^ 2) +
          (k : ℝ) ^ 2 * (4 * (k : ℝ) + 1) + 3 * (k : ℝ) * (4 * (k : ℝ)) + (4 * (k : ℝ)) ^ 2
        = 5 * (k : ℝ) ^ 4 + 14 * (k : ℝ) ^ 3 + 29 * (k : ℝ) ^ 2 := by ring
      _ ≤ 5 * (k : ℝ) ^ 4 + 14 * (k : ℝ) ^ 4 + 29 * (k : ℝ) ^ 4 := by gcongr
      _ = 48 * (k : ℝ) ^ 4 := by ring
  have hp2 :
      2 * (k : ℝ) ^ 3 + 2 * (k : ℝ) ^ 2 * 1 +
        ((k : ℝ) ^ 2 + 3 * (k : ℝ) + (k : ℝ) + 1) * (1 + 1) + 1 ^ 2 ≤ 17 * (k : ℝ) ^ 3 := by
    calc 2 * (k : ℝ) ^ 3 + 2 * (k : ℝ) ^ 2 * 1 +
          ((k : ℝ) ^ 2 + 3 * (k : ℝ) + (k : ℝ) + 1) * (1 + 1) + 1 ^ 2
        = 2 * (k : ℝ) ^ 3 + 4 * (k : ℝ) ^ 2 + 8 * (k : ℝ) + 3 * 1 := by ring
      _ ≤ 2 * (k : ℝ) ^ 3 + 4 * (k : ℝ) ^ 3 + 8 * (k : ℝ) ^ 3 +
          3 * (k : ℝ) ^ 3 := by gcongr
      _ = 17 * (k : ℝ) ^ 3 := by ring
  have h8_le : Real.sqrt 8 ≤ 3 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3)]
    exact Real.sqrt_le_sqrt (by norm_num)
  have hops_nn : 0 ≤ nomaBenchmarkOps (k : ℝ) (k : ℝ) (k : ℝ) I3 I4 (4 * (k : ℝ)) 1 := by
    rw [nomaBenchmarkOps_apply]; positivity
  have hrpow_nn : 0 ≤ (k : ℝ) ^ (6 : ℝ) := Real.rpow_nonneg (by positivity) _
  rw [Real.norm_of_nonneg hops_nn, Real.norm_of_nonneg hrpow_nn, nomaBenchmarkOps_apply]
  have h6_eq : (k : ℝ) ^ (6 : ℝ) = (k : ℝ) ^ 6 := Real.rpow_natCast (k : ℝ) 6
  have ht1 :
      4 * (k : ℝ) * Real.sqrt ((k : ℝ) ^ 2 + 3 * (k : ℝ) + 4) *
        (((k : ℝ) + 2) * ((k : ℝ) ^ 3 + 4 * (k : ℝ) * (k : ℝ) ^ 2) +
          (k : ℝ) ^ 2 * (4 * (k : ℝ) + 1) + 3 * (k : ℝ) * (4 * (k : ℝ)) +
          (4 * (k : ℝ)) ^ 2) ≤
        192 * Real.sqrt 8 * (k : ℝ) ^ (6 : ℝ) := by
    have hnn : 0 ≤ ((k : ℝ) + 2) * ((k : ℝ) ^ 3 + 4 * (k : ℝ) * (k : ℝ) ^ 2) +
        (k : ℝ) ^ 2 * (4 * (k : ℝ) + 1) + 3 * (k : ℝ) * (4 * (k : ℝ)) +
        (4 * (k : ℝ)) ^ 2 := by positivity
    calc 4 * (k : ℝ) * Real.sqrt ((k : ℝ) ^ 2 + 3 * (k : ℝ) + 4) * _
        ≤ 4 * (k : ℝ) * (Real.sqrt 8 * (k : ℝ)) * (48 * (k : ℝ) ^ 4) := by gcongr
      _ = 192 * Real.sqrt 8 * (k : ℝ) ^ 6 := by ring
      _ = 192 * Real.sqrt 8 * (k : ℝ) ^ (6 : ℝ) := by rw [h6_eq]
  have hk4_le6 : (k : ℝ) ^ 4 ≤ (k : ℝ) ^ 6 := pow_le_pow_right₀ hkR (by norm_num : 4 ≤ 6)
  have ht2 :
      1 * Real.sqrt ((k : ℝ) ^ 2 + 3 * (k : ℝ) + (k : ℝ) + 3) *
        (2 * (k : ℝ) ^ 3 + 2 * (k : ℝ) ^ 2 * 1 +
          ((k : ℝ) ^ 2 + 3 * (k : ℝ) + (k : ℝ) + 1) * (1 + 1) + 1 ^ 2) ≤
        51 * (k : ℝ) ^ (6 : ℝ) := by
    have hnn : 0 ≤ 2 * (k : ℝ) ^ 3 + 2 * (k : ℝ) ^ 2 * 1 +
        ((k : ℝ) ^ 2 + 3 * (k : ℝ) + (k : ℝ) + 1) * (1 + 1) + 1 ^ 2 := by positivity
    calc 1 * Real.sqrt ((k : ℝ) ^ 2 + 3 * (k : ℝ) + (k : ℝ) + 3) * _
        ≤ 1 * (Real.sqrt 8 * (k : ℝ)) * (17 * (k : ℝ) ^ 3) := by gcongr
      _ ≤ 1 * (3 * (k : ℝ)) * (17 * (k : ℝ) ^ 3) := by gcongr
      _ = 51 * (k : ℝ) ^ 4 := by ring
      _ ≤ 51 * (k : ℝ) ^ 6 := by gcongr
      _ = 51 * (k : ℝ) ^ (6 : ℝ) := by rw [h6_eq]
  calc I3 * _ + I4 * _
      ≤ I3 * (192 * Real.sqrt 8 * (k : ℝ) ^ (6 : ℝ)) +
        I4 * (51 * (k : ℝ) ^ (6 : ℝ)) := by gcongr
    _ = (192 * Real.sqrt 8 * I3 + 51 * I4) * (k : ℝ) ^ (6 : ℝ) := by ring

private lemma sqrt_linear_lower {a b K : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Real.sqrt a * K ^ ((1 : ℝ) / 2) ≤ Real.sqrt (a * K + b) := by
  calc Real.sqrt a * K ^ ((1 : ℝ) / 2)
      = Real.sqrt a * Real.sqrt K := by rw [Real.sqrt_eq_rpow K]
    _ = Real.sqrt (a * K) := (Real.sqrt_mul ha K).symm
    _ ≤ Real.sqrt (a * K + b) := Real.sqrt_le_sqrt (le_add_of_nonneg_right hb)

private lemma isBigO_rev_of_eventually_lower {f g : ℕ → ℝ} {c : ℝ} (hc : 0 < c)
    (hg : ∀ k : ℕ, 1 ≤ k → 0 ≤ g k) (hlow : ∀ k : ℕ, 1 ≤ k → c * g k ≤ f k) :
    g =O[Filter.atTop] f := by
  refine Asymptotics.IsBigO.of_bound c⁻¹ (Filter.eventually_atTop.mpr ⟨1, fun k hk ↦ ?_⟩)
  have hgk : 0 ≤ g k := hg k hk
  have hfk : 0 ≤ f k := le_trans (mul_nonneg hc.le hgk) (hlow k hk)
  rw [Real.norm_of_nonneg hgk, Real.norm_of_nonneg hfk]
  calc g k
      = c⁻¹ * (c * g k) := by rw [← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul]
    _ ≤ c⁻¹ * f k := mul_le_mul_of_nonneg_left (hlow k hk) (inv_nonneg.mpr hc.le)

private lemma pb1SubproblemOps_ge {K : ℝ} (hK : 1 ≤ K) :
    20 * Real.sqrt 6 * K ^ ((11 : ℝ) / 2) ≤ pb1SubproblemOps K K (4 * K) := by
  have hK0 : 0 < K := lt_of_lt_of_le zero_lt_one hK
  rw [pb1SubproblemOps_apply]
  have hsqrt : Real.sqrt 6 * K ^ ((1 : ℝ) / 2) ≤ Real.sqrt (6 * K + 5) :=
    sqrt_linear_lower (by norm_num) (by norm_num)
  have hpoly :
      5 * K ^ 4 ≤
        (K + 2) * (K ^ 3 + 4 * K * K ^ 2) + 5 * K + 5 * K * (4 * K) +
          3 * (4 * K) + 3 + (4 * K) ^ 2 := by
    have hrem : 0 ≤ 10 * K ^ 3 + 36 * K ^ 2 + 17 * K + 3 := by positivity
    rw [show (K + 2) * (K ^ 3 + 4 * K * K ^ 2) + 5 * K + 5 * K * (4 * K) +
        3 * (4 * K) + 3 + (4 * K) ^ 2 =
      5 * K ^ 4 + (10 * K ^ 3 + 36 * K ^ 2 + 17 * K + 3) by ring]
    exact le_add_of_nonneg_right hrem
  have h12 :
      4 * K * (Real.sqrt 6 * K ^ ((1 : ℝ) / 2)) ≤ 4 * K * Real.sqrt (6 * K + 5) :=
    mul_le_mul_of_nonneg_left hsqrt (by positivity)
  calc 20 * Real.sqrt 6 * K ^ ((11 : ℝ) / 2)
      = 20 * Real.sqrt 6 * (K * K ^ ((1 : ℝ) / 2) * K ^ 4) := by
        rw [rpow_eleven_halves_eq hK0]
    _ = 4 * K * (Real.sqrt 6 * K ^ ((1 : ℝ) / 2)) * (5 * K ^ 4) := by ring
    _ ≤ 4 * K * Real.sqrt (6 * K + 5) *
          ((K + 2) * (K ^ 3 + 4 * K * K ^ 2) + 5 * K + 5 * K * (4 * K) +
            3 * (4 * K) + 3 + (4 * K) ^ 2) :=
        mul_le_mul h12 hpoly (by positivity) (by positivity)

private lemma proposedAlgOps_lower {K I1 I2 : ℝ}
    (hK : 1 ≤ K) (hI1 : 0 ≤ I1) (hI2 : 0 ≤ I2) :
    20 * Real.sqrt 6 * I1 * K ^ ((11 : ℝ) / 2) ≤ proposedAlgOps K K K I1 I2 (4 * K) 1 := by
  have hK0 : 0 ≤ K := le_trans zero_le_one hK
  have h1 :
      I1 * (20 * Real.sqrt 6 * K ^ ((11 : ℝ) / 2)) ≤ I1 * pb1SubproblemOps K K (4 * K) :=
    mul_le_mul_of_nonneg_left (pb1SubproblemOps_ge hK) hI1
  have h2 : 0 ≤ I2 * pb2SubproblemOps K K 1 := by
    rw [pb2SubproblemOps_apply]
    positivity
  rw [proposedAlgOps_apply]
  calc 20 * Real.sqrt 6 * I1 * K ^ ((11 : ℝ) / 2)
      = I1 * (20 * Real.sqrt 6 * K ^ ((11 : ℝ) / 2)) + 0 := by ring
    _ ≤ I1 * pb1SubproblemOps K K (4 * K) + I2 * pb2SubproblemOps K K 1 :=
        add_le_add h1 h2

private lemma sdmaBenchmarkOps_lower {K I5 I6 : ℝ}
    (hK : 1 ≤ K) (hI5 : 0 ≤ I5) (hI6 : 0 ≤ I6) :
    20 * Real.sqrt 3 * I5 * K ^ ((11 : ℝ) / 2) ≤ sdmaBenchmarkOps K K K I5 I6 (4 * K) 1 := by
  have hK0 : 0 < K := lt_of_lt_of_le zero_lt_one hK
  have hsqrt : Real.sqrt 3 * K ^ ((1 : ℝ) / 2) ≤ Real.sqrt (3 * K + 5) :=
    sqrt_linear_lower (by norm_num) (by norm_num)
  have hpoly :
      5 * K ^ 4 ≤
        (K + 2) * (K ^ 3 + 4 * K * K ^ 2) + 2 * K + 2 * K * (4 * K) +
          3 * (4 * K) + 3 + (4 * K) ^ 2 := by
    have hrem : 0 ≤ 10 * K ^ 3 + 24 * K ^ 2 + 14 * K + 3 := by positivity
    rw [show (K + 2) * (K ^ 3 + 4 * K * K ^ 2) + 2 * K + 2 * K * (4 * K) +
        3 * (4 * K) + 3 + (4 * K) ^ 2 =
      5 * K ^ 4 + (10 * K ^ 3 + 24 * K ^ 2 + 14 * K + 3) by ring]
    exact le_add_of_nonneg_right hrem
  have h12 :
      4 * K * (Real.sqrt 3 * K ^ ((1 : ℝ) / 2)) ≤ 4 * K * Real.sqrt (3 * K + 5) :=
    mul_le_mul_of_nonneg_left hsqrt (by positivity)
  have ht1 :
      20 * Real.sqrt 3 * K ^ ((11 : ℝ) / 2) ≤
        4 * K * Real.sqrt (3 * K + 5) *
          ((K + 2) * (K ^ 3 + 4 * K * K ^ 2) + 2 * K + 2 * K * (4 * K) +
            3 * (4 * K) + 3 + (4 * K) ^ 2) := by
    calc 20 * Real.sqrt 3 * K ^ ((11 : ℝ) / 2)
        = 20 * Real.sqrt 3 * (K * K ^ ((1 : ℝ) / 2) * K ^ 4) := by
          rw [rpow_eleven_halves_eq hK0]
      _ = 4 * K * (Real.sqrt 3 * K ^ ((1 : ℝ) / 2)) * (5 * K ^ 4) := by ring
      _ ≤ 4 * K * Real.sqrt (3 * K + 5) *
            ((K + 2) * (K ^ 3 + 4 * K * K ^ 2) + 2 * K + 2 * K * (4 * K) +
              3 * (4 * K) + 3 + (4 * K) ^ 2) :=
          mul_le_mul h12 hpoly (by positivity) (by positivity)
  have h2 :
      0 ≤ I6 * (1 * Real.sqrt (K + 3 * K + 4) *
        (2 * K ^ 3 + 2 * K ^ 2 * 1 + K * 1 + K +
          3 * K * 1 + 3 * K + 2 * 1 + 1 ^ 2)) := by
    positivity
  rw [sdmaBenchmarkOps_apply]
  calc 20 * Real.sqrt 3 * I5 * K ^ ((11 : ℝ) / 2)
      = I5 * (20 * Real.sqrt 3 * K ^ ((11 : ℝ) / 2)) + 0 := by ring
    _ ≤ I5 * (4 * K * Real.sqrt (3 * K + 5) *
          ((K + 2) * (K ^ 3 + 4 * K * K ^ 2) + 2 * K + 2 * K * (4 * K) +
            3 * (4 * K) + 3 + (4 * K) ^ 2)) +
        I6 * (1 * Real.sqrt (K + 3 * K + 4) *
          (2 * K ^ 3 + 2 * K ^ 2 * 1 + K * 1 + K +
            3 * K * 1 + 3 * K + 2 * 1 + 1 ^ 2)) :=
        add_le_add (mul_le_mul_of_nonneg_left ht1 hI5) h2

private lemma nomaBenchmarkOps_lower {K I3 I4 : ℝ}
    (hK : 1 ≤ K) (hI3 : 0 ≤ I3) (hI4 : 0 ≤ I4) :
    20 * I3 * K ^ (6 : ℝ) ≤ nomaBenchmarkOps K K K I3 I4 (4 * K) 1 := by
  have hK0 : 0 ≤ K := le_trans zero_le_one hK
  have hsqrt : K ≤ Real.sqrt (K ^ 2 + 3 * K + 4) := by
    have hrem : 0 ≤ 3 * K + 4 := by positivity
    calc K = Real.sqrt (K ^ 2) := (Real.sqrt_sq hK0).symm
      _ ≤ Real.sqrt (K ^ 2 + (3 * K + 4)) := Real.sqrt_le_sqrt (le_add_of_nonneg_right hrem)
      _ = Real.sqrt (K ^ 2 + 3 * K + 4) := by rw [add_assoc]
  have hpoly :
      5 * K ^ 4 ≤
        (K + 2) * (K ^ 3 + 4 * K * K ^ 2) + K ^ 2 * (4 * K + 1) +
          3 * K * (4 * K) + (4 * K) ^ 2 := by
    have hrem : 0 ≤ 14 * K ^ 3 + 29 * K ^ 2 := by positivity
    rw [show (K + 2) * (K ^ 3 + 4 * K * K ^ 2) + K ^ 2 * (4 * K + 1) +
        3 * K * (4 * K) + (4 * K) ^ 2 =
      5 * K ^ 4 + (14 * K ^ 3 + 29 * K ^ 2) by ring]
    exact le_add_of_nonneg_right hrem
  have h12 : 4 * K * K ≤ 4 * K * Real.sqrt (K ^ 2 + 3 * K + 4) :=
    mul_le_mul_of_nonneg_left hsqrt (by positivity)
  have ht1 :
      20 * K ^ (6 : ℝ) ≤
        4 * K * Real.sqrt (K ^ 2 + 3 * K + 4) *
          ((K + 2) * (K ^ 3 + 4 * K * K ^ 2) + K ^ 2 * (4 * K + 1) +
            3 * K * (4 * K) + (4 * K) ^ 2) := by
    calc 20 * K ^ (6 : ℝ)
        = 20 * K ^ 6 := by rw [Real.rpow_ofNat K 6]
      _ = 4 * K * K * (5 * K ^ 4) := by ring
      _ ≤ 4 * K * Real.sqrt (K ^ 2 + 3 * K + 4) *
            ((K + 2) * (K ^ 3 + 4 * K * K ^ 2) + K ^ 2 * (4 * K + 1) +
              3 * K * (4 * K) + (4 * K) ^ 2) :=
          mul_le_mul h12 hpoly (by positivity) (by positivity)
  have h2 :
      0 ≤ I4 * (1 * Real.sqrt (K ^ 2 + 3 * K + K + 3) *
        (2 * K ^ 3 + 2 * K ^ 2 * 1 +
          (K ^ 2 + 3 * K + K + 1) * (1 + 1) + 1 ^ 2)) := by
    positivity
  rw [nomaBenchmarkOps_apply]
  calc 20 * I3 * K ^ (6 : ℝ)
      = I3 * (20 * K ^ (6 : ℝ)) + 0 := by ring
    _ ≤ I3 * (4 * K * Real.sqrt (K ^ 2 + 3 * K + 4) *
          ((K + 2) * (K ^ 3 + 4 * K * K ^ 2) + K ^ 2 * (4 * K + 1) +
            3 * K * (4 * K) + (4 * K) ^ 2)) +
        I4 * (1 * Real.sqrt (K ^ 2 + 3 * K + K + 3) *
          (2 * K ^ 3 + 2 * K ^ 2 * 1 +
            (K ^ 2 + 3 * K + K + 1) * (1 + 1) + 1 ^ 2)) :=
        add_le_add (mul_le_mul_of_nonneg_left ht1 hI3) h2

/-- Asymptotic complexity order $\Theta(K^{11/2})$ of the proposed STAR-RIS RSMA-ISAC algorithm
when $M = N = K$, $n_1 = 4K$, $n_2 = 1$, $I_1 > 0$, and $I_2 \ge 0$. -/
theorem proposedAlgOps_isTheta {I1 I2 : ℝ} (hI1 : 0 < I1) (hI2 : 0 ≤ I2) :
    (fun k : ℕ ↦ proposedAlgOps k k k I1 I2 (4 * k) 1) =Θ[Filter.atTop]
      (fun k : ℕ ↦ (k : ℝ) ^ ((11 : ℝ) / 2)) := by
  refine (proposedAlgOps_isBigO I1 I2 hI1.le hI2).antisymm ?_
  refine isBigO_rev_of_eventually_lower (by positivity : 0 < 20 * Real.sqrt 6 * I1)
    (fun k _ ↦ Real.rpow_nonneg (by positivity) _) (fun k hk ↦ ?_)
  exact proposedAlgOps_lower (by exact_mod_cast hk) hI1.le hI2

/-- Asymptotic complexity order $\Theta(K^{11/2})$ of the STAR-RIS SDMA benchmark when
$M = N = K$, $n_5 = 4K$, $n_6 = 1$, $I_5 > 0$, and $I_6 \ge 0$. -/
theorem sdmaBenchmarkOps_isTheta {I5 I6 : ℝ} (hI5 : 0 < I5) (hI6 : 0 ≤ I6) :
    (fun k : ℕ ↦ sdmaBenchmarkOps k k k I5 I6 (4 * k) 1) =Θ[Filter.atTop]
      (fun k : ℕ ↦ (k : ℝ) ^ ((11 : ℝ) / 2)) := by
  refine (sdmaBenchmarkOps_isBigO I5 I6 hI5.le hI6).antisymm ?_
  refine isBigO_rev_of_eventually_lower (by positivity : 0 < 20 * Real.sqrt 3 * I5)
    (fun k _ ↦ Real.rpow_nonneg (by positivity) _) (fun k hk ↦ ?_)
  exact sdmaBenchmarkOps_lower (by exact_mod_cast hk) hI5.le hI6

/-- Asymptotic complexity order $\Theta(K^6)$ of the STAR-RIS NOMA benchmark when $M = N = K$,
$n_3 = 4K$, $n_4 = 1$, $I_3 > 0$, and $I_4 \ge 0$. -/
theorem nomaBenchmarkOps_isTheta {I3 I4 : ℝ} (hI3 : 0 < I3) (hI4 : 0 ≤ I4) :
    (fun k : ℕ ↦ nomaBenchmarkOps k k k I3 I4 (4 * k) 1) =Θ[Filter.atTop]
      (fun k : ℕ ↦ (k : ℝ) ^ (6 : ℝ)) := by
  refine (nomaBenchmarkOps_isBigO I3 I4 hI3.le hI4).antisymm ?_
  refine isBigO_rev_of_eventually_lower (by positivity : 0 < 20 * I3)
    (fun k _ ↦ Real.rpow_nonneg (by positivity) _) (fun k hk ↦ ?_)
  exact nomaBenchmarkOps_lower (by exact_mod_cast hk) hI3.le hI4

end ComplexityAnalysis

end Papers.arxiv_2411_09154
