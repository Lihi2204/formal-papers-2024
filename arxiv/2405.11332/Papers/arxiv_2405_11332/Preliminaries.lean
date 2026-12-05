module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ronald Orozco López, "First Order Linear
   Proportional Difference Equation with Integration Factor the $(s,t)$-Pantograph Function",
   arXiv:2405.11332, https://arxiv.org/abs/2405.11332. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2405_11332.Defs
import PaperLib.Analysis.MacdonaldPolynomialsAt.QPochhammer

/-!
# Preliminaries: Deformed $(s,t)$-Exponentials, Pantograph Function, and Partial Theta Function

This module develops the analytic and algebraic properties of the special functions in
`arXiv:2405.11332`:

* Nonvanishing and convergence bounds for generalized Fibonacci factorials, `partialTheta`,
  `stExp`, `stExpProd`, and `stPantograph`.
* Identifications of `stExpPhi` and `stExpPhiConj` with `QCalculus.littleQExp` and
  `QCalculus.bigQExp`, product factorization of `stExpProd`, $(s,t)$-differential equations, and
  antiderivatives of `stExp` and `stExpProd`.
* Special values of `stPantograph` (including the identity at $(a, -a)$, the partial theta
  specialization, and the Ramanujan $\psi$ identity), its $(s,t)$-differential equation, its
  series antiderivative, and the corresponding antiderivative and $(s,t)$-integral of
  `partialTheta`.

All results are proved under standard Lean axioms.
-/

namespace Papers.arxiv_2405_11332

public section

open Filter Topology
open scoped BigOperators

/-! ### Private analytic and algebraic helpers -/

private theorem fibRatio_mul_fibConst {s t : ℂ} (hφ : LucasSequence.fibConst s t ≠ 0) :
    LucasSequence.fibRatio s t * LucasSequence.fibConst s t = LucasSequence.fibConstConj s t := by
  rw [LucasSequence.fibRatio_def]
  exact div_mul_cancel₀ _ hφ

private theorem summable_pow_choose_two_mul_pow {r A : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (hA : 0 ≤ A) :
    Summable fun n : ℕ ↦ r ^ (n.choose 2) * A ^ n := by
  have htend : Tendsto (fun N : ℕ ↦ r ^ N * A) atTop (𝓝 (0 * A)) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1).mul_const A
  rw [zero_mul] at htend
  obtain ⟨N, hN⟩ := (htend.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))).exists
  have hgeom : Summable fun n : ℕ ↦ (1 / 2 : ℝ) ^ n :=
    summable_geometric_of_lt_one (by positivity) (by norm_num)
  refine Summable.of_norm_bounded_eventually hgeom ?_
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [eventually_ge_atTop (2 * N + 1)] with n hn
  rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg hr0 _) (pow_nonneg hA _))]
  have hle : N * n ≤ n.choose 2 := by
    rw [Nat.choose_two_right]
    refine (Nat.le_div_iff_mul_le (by norm_num : 0 < 2)).mpr ?_
    have hsub : 2 * N ≤ n - 1 := by omega
    calc N * n * 2 = 2 * N * n := by ring
      _ ≤ (n - 1) * n := Nat.mul_le_mul_right n hsub
      _ = n * (n - 1) := Nat.mul_comm _ _
  calc r ^ (n.choose 2) * A ^ n
      ≤ r ^ (N * n) * A ^ n :=
        mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hr0 hr1.le hle) (pow_nonneg hA _)
    _ = (r ^ N * A) ^ n := by rw [pow_mul, mul_pow]
    _ ≤ (1 / 2 : ℝ) ^ n := pow_le_pow_left₀ (mul_nonneg (pow_nonneg hr0 _) hA) hN.le n

private theorem eventually_norm_inv_qPochhammer_le {q : ℂ} (hq : ‖q‖ < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, ‖(TauCeti.qPochhammer q q n)⁻¹‖ ≤ C := by
  have hne : TauCeti.qPochhammerInf q q ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq hq
  have htend : Tendsto (fun n : ℕ ↦ ‖(TauCeti.qPochhammer q q n)⁻¹‖) atTop
      (𝓝 ‖(TauCeti.qPochhammerInf q q)⁻¹‖) :=
    ((TauCeti.tendsto_qPochhammer hq q).inv₀ hne).norm
  refine ⟨‖(TauCeti.qPochhammerInf q q)⁻¹‖ + 1, by positivity, ?_⟩
  filter_upwards [htend.eventually (gt_mem_nhds (lt_add_one _))] with n hn
  exact hn.le

private theorem sum_range_id_eq_choose_two (n : ℕ) :
    ∑ k ∈ Finset.range n, k = n.choose 2 := by
  rw [Finset.sum_range_id, Nat.choose_two_right]

private theorem norm_stPantograph_scale_le {s t a b u w : ℂ}
    (hsum : Summable fun n : ℕ ↦ ‖stDeformedPow a b u n * w ^ n / stFact s t n‖)
    (hu1 : ‖u‖ ≤ 1) (k : ℕ) :
    ‖stPantograph s t a b (u ^ k * w) u‖ ≤
      ∑' n : ℕ, ‖stDeformedPow a b u n * w ^ n / stFact s t n‖ := by
  have hle : ∀ n : ℕ,
      ‖stDeformedPow a b u n * (u ^ k * w) ^ n / stFact s t n‖ ≤
        ‖stDeformedPow a b u n * w ^ n / stFact s t n‖ := by
    intro n
    rw [mul_pow, norm_div, norm_div, norm_mul, norm_mul, norm_mul, norm_pow, norm_pow]
    have huk : (‖u‖ ^ k) ^ n ≤ 1 := pow_le_one₀ (pow_nonneg (norm_nonneg _) _)
      (pow_le_one₀ (norm_nonneg _) hu1)
    have hnum : ‖stDeformedPow a b u n‖ * ((‖u‖ ^ k) ^ n * ‖w ^ n‖) ≤
        ‖stDeformedPow a b u n‖ * ‖w ^ n‖ := by
      calc ‖stDeformedPow a b u n‖ * ((‖u‖ ^ k) ^ n * ‖w ^ n‖)
          ≤ ‖stDeformedPow a b u n‖ * (1 * ‖w ^ n‖) := by gcongr
        _ = ‖stDeformedPow a b u n‖ * ‖w ^ n‖ := by rw [one_mul]
    exact div_le_div_of_nonneg_right hnum (norm_nonneg _)
  have hsum_k : Summable fun n : ℕ ↦
      ‖stDeformedPow a b u n * (u ^ k * w) ^ n / stFact s t n‖ :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hle hsum
  rw [stPantograph_def]
  exact (norm_tsum_le_tsum_norm hsum_k).trans (hsum_k.tsum_le_tsum hle hsum)

/-! ### Nonvanishing of generalized Fibonacci numbers and factorials -/

/-- Nonvanishing of $\{n+1\}_{s,t}$ when $\varphi_{s,t} \ne 0$, $s^2 + 4 t \ne 0$, and $|q| < 1$. -/
theorem stNum_succ_ne_zero {s t : ℂ} (hφ : LucasSequence.fibConst s t ≠ 0)
    (hdisc : s ^ 2 + 4 * t ≠ 0) (hq : ‖LucasSequence.fibRatio s t‖ < 1) (n : ℕ) :
    stNum s t (n + 1) ≠ 0 := by
  rw [stNum_succ_eq_pow_mul_qInt hφ hdisc n]
  have hq1 : LucasSequence.fibRatio s t ≠ 1 := LucasSequence.fibRatio_ne_one hφ hdisc
  rw [QCalculus.qInt_eq_one_sub_pow_div hq1]
  refine mul_ne_zero (pow_ne_zero n hφ) (div_ne_zero ?_ (sub_ne_zero.mpr hq1.symm))
  intro heq
  have hnorm : ‖LucasSequence.fibRatio s t ^ (n + 1)‖ = 1 := by
    rw [← sub_eq_zero.mp heq]; simp
  rw [norm_pow] at hnorm
  have hlt : ‖LucasSequence.fibRatio s t‖ ^ (n + 1) < 1 :=
    pow_lt_one₀ (norm_nonneg _) hq (Nat.succ_ne_zero n)
  linarith

/-- Nonvanishing of $\{n\}_{s,t}!$ when $\varphi_{s,t} \ne 0$, $s^2 + 4 t \ne 0$, and $|q| < 1$. -/
theorem stFact_ne_zero {s t : ℂ} (hφ : LucasSequence.fibConst s t ≠ 0)
    (hdisc : s ^ 2 + 4 * t ≠ 0) (hq : ‖LucasSequence.fibRatio s t‖ < 1) (n : ℕ) :
    stFact s t n ≠ 0 := by
  rw [stFact_eq_pow_mul_qFactorial hφ hdisc n]
  exact mul_ne_zero (pow_ne_zero _ hφ) (QCalculus.qFactorial_ne_zero_of_norm_lt_one hq n)

/-! ### Algebraic identities for deformed powers -/

/-- The $(1,u)$-deformed power agrees with `QCalculus.qAddPow`. -/
theorem stDeformedPow_eq_qAddPow (a b u : ℂ) (n : ℕ) :
    stDeformedPow a b u n = QCalculus.qAddPow u a b n := by
  by_cases ha : a = 0
  · subst ha
    rw [stDeformedPow_def, QCalculus.qAddPow_zero_left]
    simp only [zero_add, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]
    rw [Finset.prod_pow_eq_pow_sum, sum_range_id_eq_choose_two]
    ring
  · rw [stDeformedPow_def, QCalculus.qAddPow_eq_pow_mul_qPochhammer u ha b n,
      TauCeti.qPochhammer_def]
    have ha_prod : a ^ n = ∏ _k ∈ Finset.range n, a := by
      rw [Finset.prod_const, Finset.card_range]
    rw [ha_prod, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    field_simp [ha]
    ring

/-- Representation $(a \oplus b)_{1,u}^n = a^n (-b/a; u)_n$ for $a \ne 0$. -/
theorem stDeformedPow_eq_pow_mul_qPochhammer {a : ℂ} (ha : a ≠ 0) (b u : ℂ) (n : ℕ) :
    stDeformedPow a b u n = a ^ n * TauCeti.qPochhammer (-b / a) u n := by
  rw [stDeformedPow_eq_qAddPow, QCalculus.qAddPow_eq_pow_mul_qPochhammer u ha b n]

/-- Factorization $(\alpha \oplus \beta)_{\varphi,\varphi'}^n =
\varphi_{s,t}^{\binom{n}{2}} (\alpha + \beta)_q^n$ for $\varphi_{s,t} \ne 0$. -/
theorem stFibBinomPow_eq_pow_mul_qAddPow {s t : ℂ} (hφ : LucasSequence.fibConst s t ≠ 0)
    (α β : ℂ) (n : ℕ) :
    stFibBinomPow s t α β n =
      LucasSequence.fibConst s t ^ (n.choose 2) *
        QCalculus.qAddPow (LucasSequence.fibRatio s t) α β n := by
  rw [stFibBinomPow_def, ← stDeformedPow_eq_qAddPow, stDeformedPow_def]
  have hprod : ∀ k : ℕ,
      α * LucasSequence.fibConst s t ^ k + β * LucasSequence.fibConstConj s t ^ k =
        LucasSequence.fibConst s t ^ k * (α + β * LucasSequence.fibRatio s t ^ k) := by
    intro k
    rw [← fibRatio_mul_fibConst hφ, mul_pow]
    ring
  simp_rw [hprod]
  rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, sum_range_id_eq_choose_two]

/-! ### Deformed $(s,t)$-exponential function -/

/-- Specialization at $u = 0$: $\exp_{s,t}(z, 0) = 1 + z$. -/
@[simp] theorem stExp_zero_u (s t z : ℂ) : stExp s t z 0 = 1 + z := by
  rw [stExp_def, tsum_eq_sum (s := {0, 1})]
  · simp
  · intro n hn
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
    have h2 : 2 ≤ n := by omega
    have hpos : 0 < n.choose 2 := Nat.choose_pos h2
    rw [zero_pow hpos.ne', zero_mul, zero_div]

/-- Identification $\mathrm{Exp}_{s,t}(z) = e_q(z)$ with $q = \varphi'_{s,t} / \varphi_{s,t}$. -/
theorem stExpPhi_eq_littleQExp {s t : ℂ} (hφ : LucasSequence.fibConst s t ≠ 0)
    (hdisc : s ^ 2 + 4 * t ≠ 0) (z : ℂ) :
    stExpPhi s t z = QCalculus.littleQExp (LucasSequence.fibRatio s t) z := by
  rw [stExpPhi_def, stExp_def, QCalculus.littleQExp_def]
  refine tsum_congr fun n ↦ ?_
  rw [stFact_eq_pow_mul_qFactorial hφ hdisc n, mul_div_mul_left _ _ (pow_ne_zero _ hφ)]

/-- Identification $\mathrm{Exp}'_{s,t}(z) = E_q(z)$ with $q = \varphi'_{s,t} / \varphi_{s,t}$. -/
theorem stExpPhiConj_eq_bigQExp {s t : ℂ} (hφ : LucasSequence.fibConst s t ≠ 0)
    (hdisc : s ^ 2 + 4 * t ≠ 0) (z : ℂ) :
    stExpPhiConj s t z = QCalculus.bigQExp (LucasSequence.fibRatio s t) z := by
  rw [stExpPhiConj_def, stExp_def, QCalculus.bigQExp_def]
  refine tsum_congr fun n ↦ ?_
  rw [← fibRatio_mul_fibConst hφ, mul_pow, stFact_eq_pow_mul_qFactorial hφ hdisc n]
  have hne : LucasSequence.fibConst s t ^ (n.choose 2) ≠ 0 := pow_ne_zero _ hφ
  calc LucasSequence.fibRatio s t ^ n.choose 2 * LucasSequence.fibConst s t ^ n.choose 2 * z ^ n /
        (LucasSequence.fibConst s t ^ n.choose 2 *
          QAnalogue.qFactorial (LucasSequence.fibRatio s t) n)
      = (LucasSequence.fibConst s t ^ n.choose 2 *
          (LucasSequence.fibRatio s t ^ n.choose 2 * z ^ n)) /
        (LucasSequence.fibConst s t ^ n.choose 2 *
          QAnalogue.qFactorial (LucasSequence.fibRatio s t) n) := by ring
    _ = LucasSequence.fibRatio s t ^ n.choose 2 * z ^ n /
        QAnalogue.qFactorial (LucasSequence.fibRatio s t) n :=
        mul_div_mul_left _ _ hne

/-- Reciprocal identity $\mathrm{Exp}_{s,t}(z) \mathrm{Exp}'_{s,t}(-z) = 1$. -/
theorem stExpPhi_mul_stExpPhiConj_neg {s t z : ℂ} (hφ : LucasSequence.fibConst s t ≠ 0)
    (hdisc : s ^ 2 + 4 * t ≠ 0) (hq : ‖LucasSequence.fibRatio s t‖ < 1)
    (hz : ‖(1 - LucasSequence.fibRatio s t) * z‖ < 1) :
    stExpPhi s t z * stExpPhiConj s t (-z) = 1 := by
  rw [stExpPhi_eq_littleQExp hφ hdisc, stExpPhiConj_eq_bigQExp hφ hdisc]
  exact QCalculus.littleQExp_mul_bigQExp_neg hq hz

/-- Absolute summability of the series defining `stExp` when $|q| < 1$ and $|u / \varphi| < 1$. -/
theorem summable_norm_stExp_term_of_norm_div_lt_one {s t u : ℂ}
    (hφ : LucasSequence.fibConst s t ≠ 0) (hdisc : s ^ 2 + 4 * t ≠ 0)
    (hq : ‖LucasSequence.fibRatio s t‖ < 1) (hu : ‖u / LucasSequence.fibConst s t‖ < 1)
    (z : ℂ) :
    Summable fun n : ℕ ↦ ‖u ^ (n.choose 2) * z ^ n / stFact s t n‖ := by
  obtain ⟨C, _, hC⟩ := eventually_norm_inv_qPochhammer_le hq
  have hdom : Summable fun n : ℕ ↦
      C * (‖u / LucasSequence.fibConst s t‖ ^ (n.choose 2) *
        ‖(1 - LucasSequence.fibRatio s t) * z‖ ^ n) :=
    (summable_pow_choose_two_mul_pow (norm_nonneg _) hu (norm_nonneg _)).mul_left C
  refine Summable.of_norm_bounded_eventually hdom ?_
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [hC] with n hn
  rw [Real.norm_of_nonneg (norm_nonneg _), stFact_eq_pow_mul_qPochhammer_div hφ hdisc n]
  have hterm : u ^ (n.choose 2) * z ^ n /
      (LucasSequence.fibConst s t ^ (n.choose 2) *
        (TauCeti.qPochhammer (LucasSequence.fibRatio s t) (LucasSequence.fibRatio s t) n /
          (1 - LucasSequence.fibRatio s t) ^ n)) =
      (TauCeti.qPochhammer (LucasSequence.fibRatio s t) (LucasSequence.fibRatio s t) n)⁻¹ *
        ((u / LucasSequence.fibConst s t) ^ (n.choose 2) *
          ((1 - LucasSequence.fibRatio s t) * z) ^ n) := by
    simp only [div_eq_mul_inv, mul_inv, inv_inv, mul_pow]
    ring
  rw [hterm, norm_mul, norm_mul, norm_pow, norm_pow]
  gcongr

/-- Summability of the series defining `stExp` when $|q| < 1$ and $|u / \varphi| < 1$. -/
theorem summable_stExp_term_of_norm_div_lt_one {s t u : ℂ}
    (hφ : LucasSequence.fibConst s t ≠ 0) (hdisc : s ^ 2 + 4 * t ≠ 0)
    (hq : ‖LucasSequence.fibRatio s t‖ < 1) (hu : ‖u / LucasSequence.fibConst s t‖ < 1)
    (z : ℂ) :
    Summable fun n : ℕ ↦ u ^ (n.choose 2) * z ^ n / stFact s t n :=
  (summable_norm_stExp_term_of_norm_div_lt_one hφ hdisc hq hu z).of_norm

/-- Absolute summability of the series defining `stExp` when $|q| < 1$, $|u / \varphi| \le 1$,
and $|(1 - q) z| < 1$. -/
theorem summable_norm_stExp_term {s t z u : ℂ} (hφ : LucasSequence.fibConst s t ≠ 0)
    (hdisc : s ^ 2 + 4 * t ≠ 0) (hq : ‖LucasSequence.fibRatio s t‖ < 1)
    (hu : ‖u / LucasSequence.fibConst s t‖ ≤ 1)
    (hz : ‖(1 - LucasSequence.fibRatio s t) * z‖ < 1) :
    Summable fun n : ℕ ↦ ‖u ^ (n.choose 2) * z ^ n / stFact s t n‖ := by
  have hbase := QCalculus.summable_norm_littleQExp_term hq hz
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hbase
  rw [stFact_eq_pow_mul_qFactorial hφ hdisc n]
  have hterm : u ^ (n.choose 2) * z ^ n /
      (LucasSequence.fibConst s t ^ (n.choose 2) *
        QAnalogue.qFactorial (LucasSequence.fibRatio s t) n) =
      (u / LucasSequence.fibConst s t) ^ (n.choose 2) *
        (z ^ n / QAnalogue.qFactorial (LucasSequence.fibRatio s t) n) := by
    rw [div_pow]
    ring
  rw [hterm, norm_mul, norm_pow]
  calc ‖u / LucasSequence.fibConst s t‖ ^ (n.choose 2) *
        ‖z ^ n / QAnalogue.qFactorial (LucasSequence.fibRatio s t) n‖
      ≤ 1 * ‖z ^ n / QAnalogue.qFactorial (LucasSequence.fibRatio s t) n‖ := by
        gcongr
        exact pow_le_one₀ (norm_nonneg _) hu
    _ = ‖z ^ n / QAnalogue.qFactorial (LucasSequence.fibRatio s t) n‖ := one_mul _

/-- Summability of the series defining `stExp` when $|q| < 1$, $|u / \varphi| \le 1$, and
$|(1 - q) z| < 1$. -/
theorem summable_stExp_term {s t z u : ℂ} (hφ : LucasSequence.fibConst s t ≠ 0)
    (hdisc : s ^ 2 + 4 * t ≠ 0) (hq : ‖LucasSequence.fibRatio s t‖ < 1)
    (hu : ‖u / LucasSequence.fibConst s t‖ ≤ 1)
    (hz : ‖(1 - LucasSequence.fibRatio s t) * z‖ < 1) :
    Summable fun n : ℕ ↦ u ^ (n.choose 2) * z ^ n / stFact s t n :=
  (summable_norm_stExp_term hφ hdisc hq hu hz).of_norm

/-- `HasSum` representation of the product $(s,t)$-exponential `stExpProd`. -/
theorem hasSum_stExpProd {s t α β z : ℂ} (hφ : LucasSequence.fibConst s t ≠ 0)
    (hdisc : s ^ 2 + 4 * t ≠ 0) (hq : ‖LucasSequence.fibRatio s t‖ < 1)
    (hαz : ‖(1 - LucasSequence.fibRatio s t) * (α * z)‖ < 1) :
    HasSum (fun n : ℕ ↦ stFibBinomPow s t α β n * z ^ n / stFact s t n)
      (stExpPhi s t (α * z) * stExpPhiConj s t (β * z)) := by
  have hterm : (fun n : ℕ ↦ stFibBinomPow s t α β n * z ^ n / stFact s t n) =
      fun n : ℕ ↦ QCalculus.qAddPow (LucasSequence.fibRatio s t) α β n * z ^ n /
        QAnalogue.qFactorial (LucasSequence.fibRatio s t) n := by
    ext n
    rw [stFibBinomPow_eq_pow_mul_qAddPow hφ, stFact_eq_pow_mul_qFactorial hφ hdisc n,
      mul_assoc, mul_div_mul_left _ _ (pow_ne_zero _ hφ)]
  rw [hterm, stExpPhi_eq_littleQExp hφ hdisc, stExpPhiConj_eq_bigQExp hφ hdisc,
    mul_comm α z, mul_comm β z]
  exact QCalculus.hasSum_qAddPow_div_qFactorial hq (by simpa [mul_comm α z] using hαz)

/-- Summability of the series defining `stExpProd`. -/
theorem summable_stExpProd_term {s t α β z : ℂ} (hφ : LucasSequence.fibConst s t ≠ 0)
    (hdisc : s ^ 2 + 4 * t ≠ 0) (hq : ‖LucasSequence.fibRatio s t‖ < 1)
    (hαz : ‖(1 - LucasSequence.fibRatio s t) * (α * z)‖ < 1) :
    Summable fun n : ℕ ↦ stFibBinomPow s t α β n * z ^ n / stFact s t n :=
  (hasSum_stExpProd hφ hdisc hq hαz).summable

/-- Product factorization $\exp_{s,t}((\alpha \oplus \beta)_{\varphi,\varphi'} z) =
\mathrm{Exp}_{s,t}(\alpha z) \mathrm{Exp}'_{s,t}(\beta z)$. -/
theorem stExpProd_eq_mul {s t α β z : ℂ} (hφ : LucasSequence.fibConst s t ≠ 0)
    (hdisc : s ^ 2 + 4 * t ≠ 0) (hq : ‖LucasSequence.fibRatio s t‖ < 1)
    (hαz : ‖(1 - LucasSequence.fibRatio s t) * (α * z)‖ < 1) :
    stExpProd s t α β z = stExpPhi s t (α * z) * stExpPhiConj s t (β * z) := by
  rw [stExpProd_def]
  exact (hasSum_stExpProd hφ hdisc hq hαz).tsum_eq

/-- Differential equation $\mathbf{D}_{s,t} \exp_{s,t}(x, u) = \exp_{s,t}(u x, u)$ for $x \ne 0$
under summability. -/
theorem stDeriv_stExp {s t u : ℂ} (hφ : LucasSequence.fibConst s t ≠ 0)
    (hdisc : s ^ 2 + 4 * t ≠ 0) (hq : ‖LucasSequence.fibRatio s t‖ < 1)
    {x : ℂ} (hx : x ≠ 0)
    (h1 : Summable fun n : ℕ ↦ u ^ (n.choose 2) * (LucasSequence.fibConst s t * x) ^ n /
      stFact s t n)
    (h2 : Summable fun n : ℕ ↦ u ^ (n.choose 2) * (LucasSequence.fibConstConj s t * x) ^ n /
      stFact s t n) :
    stDeriv s t (fun r ↦ stExp s t r u) x = stExp s t (u * x) u := by
  have hfun : (fun r ↦ stExp s t r u) =
      fun r ↦ ∑' n : ℕ, u ^ (n.choose 2) * r ^ n / stFact s t n :=
    funext fun r ↦ stExp_def s t r u
  rw [hfun, stDeriv_tsum hφ _ hx h1 h2]
  have hsum_d : Summable fun n : ℕ ↦
      stDeriv s t (fun r ↦ u ^ (n.choose 2) * r ^ n / stFact s t n) x := by
    refine ((h1.sub h2).div_const
      ((LucasSequence.fibConst s t - LucasSequence.fibConstConj s t) * x)).congr fun n ↦ ?_
    rw [stDeriv_of_ne_zero hφ _ hx]
  rw [hsum_d.tsum_eq_zero_add]
  have h0 : stDeriv s t (fun r ↦ u ^ ((0 : ℕ).choose 2) * r ^ 0 / stFact s t 0) x = 0 := by
    simp
  rw [h0, zero_add, stExp_def]
  refine tsum_congr fun m ↦ ?_
  have hrew : (fun r ↦ u ^ ((m + 1).choose 2) * r ^ (m + 1) / stFact s t (m + 1)) =
      fun r ↦ (u ^ ((m + 1).choose 2) / stFact s t (m + 1)) * r ^ (m + 1) := by
    ext r; ring
  rw [hrew, stDeriv_const_mul hφ _ _ hx, stDeriv_pow hφ hdisc (m + 1) x, Nat.add_sub_cancel,
    stFact_succ, Nat.choose_succ_succ m 1, Nat.choose_one_right, pow_add, mul_pow]
  have hne : stNum s t (m + 1) ≠ 0 := stNum_succ_ne_zero hφ hdisc hq m
  have hfne : stFact s t m ≠ 0 := stFact_ne_zero hφ hdisc hq m
  field_simp [hne, hfne]

/-- Differential equation $\mathbf{D}_{s,t} \mathrm{Exp}_{s,t}(x) =
\mathrm{Exp}_{s,t}(\varphi_{s,t} x)$. -/
theorem stDeriv_stExpPhi {s t x : ℂ} (hφ : LucasSequence.fibConst s t ≠ 0)
    (hdisc : s ^ 2 + 4 * t ≠ 0) (hq : ‖LucasSequence.fibRatio s t‖ < 1)
    (hx : ‖(1 - LucasSequence.fibRatio s t) * (LucasSequence.fibConst s t * x)‖ < 1) :
    stDeriv s t (fun r ↦ stExpPhi s t r) x = stExpPhi s t (LucasSequence.fibConst s t * x) := by
  have hfun : (fun r ↦ stExpPhi s t r) = QCalculus.littleQExp (LucasSequence.fibRatio s t) :=
    funext fun r ↦ stExpPhi_eq_littleQExp hφ hdisc r
  rw [stDeriv_def, hfun, QCalculus.qDeriv_littleQExp hq hx, stExpPhi_eq_littleQExp hφ hdisc]

/-- Differential equation $\mathbf{D}_{s,t} \mathrm{Exp}'_{s,t}(x) =
\mathrm{Exp}'_{s,t}(\varphi'_{s,t} x)$. -/
theorem stDeriv_stExpPhiConj {s t : ℂ} (hφ : LucasSequence.fibConst s t ≠ 0)
    (hdisc : s ^ 2 + 4 * t ≠ 0) (hq : ‖LucasSequence.fibRatio s t‖ < 1) (x : ℂ) :
    stDeriv s t (fun r ↦ stExpPhiConj s t r) x =
      stExpPhiConj s t (LucasSequence.fibConstConj s t * x) := by
  have hfun : (fun r ↦ stExpPhiConj s t r) = QCalculus.bigQExp (LucasSequence.fibRatio s t) :=
    funext fun r ↦ stExpPhiConj_eq_bigQExp hφ hdisc r
  rw [stDeriv_def, hfun, QCalculus.qDeriv_bigQExp hq, ← mul_assoc, fibRatio_mul_fibConst hφ,
    stExpPhiConj_eq_bigQExp hφ hdisc]

/-- Antiderivative identity $\mathbf{D}_{s,t}(u \exp_{s,t}(x/u, u)) = \exp_{s,t}(x, u)$ for
$u \ne 0$ and $x \ne 0$. -/
theorem stDeriv_stExp_antideriv {s t u : ℂ} (hφ : LucasSequence.fibConst s t ≠ 0)
    (hdisc : s ^ 2 + 4 * t ≠ 0) (hq : ‖LucasSequence.fibRatio s t‖ < 1)
    (hu : u ≠ 0) {x : ℂ} (hx : x ≠ 0)
    (h1 : Summable fun n : ℕ ↦
      u ^ (n.choose 2) * (LucasSequence.fibConst s t * (x / u)) ^ n / stFact s t n)
    (h2 : Summable fun n : ℕ ↦
      u ^ (n.choose 2) * (LucasSequence.fibConstConj s t * (x / u)) ^ n / stFact s t n) :
    stDeriv s t (fun r ↦ u * stExp s t (r / u) u) x = stExp s t x u := by
  have hfun : (fun r ↦ stExp s t (r / u) u) = fun r ↦ stExp s t (u⁻¹ * r) u := by
    ext r; rw [div_eq_inv_mul]
  rw [stDeriv_const_mul hφ u _ hx, hfun,
    stDeriv_comp_mul_left hφ u⁻¹ (fun r ↦ stExp s t r u) hx, ← mul_assoc,
    mul_inv_cancel₀ hu, one_mul]
  have hx' : u⁻¹ * x ≠ 0 := mul_ne_zero (inv_ne_zero hu) hx
  have h1' : Summable fun n : ℕ ↦
      u ^ (n.choose 2) * (LucasSequence.fibConst s t * (u⁻¹ * x)) ^ n / stFact s t n := by
    simpa [div_eq_inv_mul] using h1
  have h2' : Summable fun n : ℕ ↦
      u ^ (n.choose 2) * (LucasSequence.fibConstConj s t * (u⁻¹ * x)) ^ n / stFact s t n := by
    simpa [div_eq_inv_mul] using h2
  rw [stDeriv_stExp hφ hdisc hq hx' h1' h2', ← mul_assoc, mul_inv_cancel₀ hu, one_mul]

/-- Indefinite $(s,t)$-integral of $\exp_{s,t}(x, u)$ when $|q| < 1$ and $|u / \varphi| < 1$. -/
theorem isIndefiniteSTIntegral_stExp {s t u : ℂ} (hφ : LucasSequence.fibConst s t ≠ 0)
    (hdisc : s ^ 2 + 4 * t ≠ 0) (hq : ‖LucasSequence.fibRatio s t‖ < 1)
    (hu0 : u ≠ 0) (hu : ‖u / LucasSequence.fibConst s t‖ < 1) :
    IsIndefiniteSTIntegral s t (fun r ↦ stExp s t r u)
      (fun r ↦ u * stExp s t (r / u) u) {x : ℂ | x ≠ 0} := by
  rw [isIndefiniteSTIntegral_def]
  intro x hx
  exact stDeriv_stExp_antideriv hφ hdisc hq hu0 hx
    (summable_stExp_term_of_norm_div_lt_one hφ hdisc hq hu _)
    (summable_stExp_term_of_norm_div_lt_one hφ hdisc hq hu _)

private theorem hasDerivAt_stExpProd_zero {s t α β : ℂ}
    (hφ : LucasSequence.fibConst s t ≠ 0) (hdisc : s ^ 2 + 4 * t ≠ 0)
    (hq : ‖LucasSequence.fibRatio s t‖ < 1) :
    HasDerivAt (fun r ↦ stExpProd s t α β r) (α + β) 0 := by
  have hcont : Continuous fun r : ℂ ↦ ‖(1 - LucasSequence.fibRatio s t) * (α * r)‖ :=
    (continuous_const.mul (continuous_const.mul continuous_id)).norm
  have hnhds : ∀ᶠ r in 𝓝 (0 : ℂ), ‖(1 - LucasSequence.fibRatio s t) * (α * r)‖ < 1 :=
    hcont.continuousAt.eventually (gt_mem_nhds (by simp))
  have heq : (fun r ↦ stExpProd s t α β r) =ᶠ[𝓝 (0 : ℂ)]
      fun r ↦ QCalculus.littleQExp (LucasSequence.fibRatio s t) (α * r) *
        QCalculus.bigQExp (LucasSequence.fibRatio s t) (β * r) := by
    filter_upwards [hnhds] with r hr
    rw [stExpProd_eq_mul hφ hdisc hq hr, stExpPhi_eq_littleQExp hφ hdisc,
      stExpPhiConj_eq_bigQExp hφ hdisc]
  have hd1 : HasDerivAt
      (fun r ↦ QCalculus.littleQExp (LucasSequence.fibRatio s t) (α * r)) α 0 := by
    have hl : HasDerivAt (fun r : ℂ ↦ α * r) α 0 := by
      simpa using (hasDerivAt_id (0 : ℂ)).const_mul α
    have h0 : HasDerivAt (QCalculus.littleQExp (LucasSequence.fibRatio s t)) 1 (α * 0) := by
      simpa using QCalculus.hasDerivAt_littleQExp_zero hq
    have hcomp := h0.comp (0 : ℂ) hl
    simpa [Function.comp_def] using hcomp
  have hd2 : HasDerivAt
      (fun r ↦ QCalculus.bigQExp (LucasSequence.fibRatio s t) (β * r)) β 0 := by
    have hl : HasDerivAt (fun r : ℂ ↦ β * r) β 0 := by
      simpa using (hasDerivAt_id (0 : ℂ)).const_mul β
    have h0 : HasDerivAt (QCalculus.bigQExp (LucasSequence.fibRatio s t)) 1 (β * 0) := by
      simpa using QCalculus.hasDerivAt_bigQExp_zero hq
    have hcomp := h0.comp (0 : ℂ) hl
    simpa [Function.comp_def] using hcomp
  have hprod : HasDerivAt
      (fun r ↦ QCalculus.littleQExp (LucasSequence.fibRatio s t) (α * r) *
        QCalculus.bigQExp (LucasSequence.fibRatio s t) (β * r))
      (α * QCalculus.bigQExp (LucasSequence.fibRatio s t) (β * 0) +
        QCalculus.littleQExp (LucasSequence.fibRatio s t) (α * 0) * β) 0 := hd1.mul hd2
  simp only [mul_zero, QCalculus.littleQExp_zero_right, QCalculus.bigQExp_zero_right,
    mul_one, one_mul] at hprod
  exact hprod.congr_of_eventuallyEq heq

/-- Derivative of the product $(s,t)$-exponential:
$\mathbf{D}_{s,t} \exp_{s,t}((\alpha \oplus \beta)_{\varphi,\varphi'} x) =
\alpha \exp_{s,t}((\alpha \oplus \beta)_{\varphi,\varphi'} \varphi_{s,t} x) +
\beta \exp_{s,t}((\alpha \oplus \beta)_{\varphi,\varphi'} \varphi'_{s,t} x)$. -/
theorem prop_exp_prod_deriv {s t α β x : ℂ} (hφ : LucasSequence.fibConst s t ≠ 0)
    (hdisc : s ^ 2 + 4 * t ≠ 0) (hq : ‖LucasSequence.fibRatio s t‖ < 1)
    (hαφx : ‖(1 - LucasSequence.fibRatio s t) * (α * (LucasSequence.fibConst s t * x))‖ < 1) :
    stDeriv s t (fun r ↦ stExpProd s t α β r) x =
      α * stExpProd s t α β (LucasSequence.fibConst s t * x) +
        β * stExpProd s t α β (LucasSequence.fibConstConj s t * x) := by
  by_cases hx : x = 0
  · subst hx
    simp only [stDeriv_zero, mul_zero, stExpProd_zero, mul_one]
    exact (hasDerivAt_stExpProd_zero hφ hdisc hq).deriv
  · have hαφ'x :
        ‖(1 - LucasSequence.fibRatio s t) * (α * (LucasSequence.fibConstConj s t * x))‖ < 1 := by
      rw [← fibRatio_mul_fibConst hφ]
      have hrew : (1 - LucasSequence.fibRatio s t) *
            (α * (LucasSequence.fibRatio s t * LucasSequence.fibConst s t * x)) =
          LucasSequence.fibRatio s t *
            ((1 - LucasSequence.fibRatio s t) * (α * (LucasSequence.fibConst s t * x))) := by
        ring
      rw [hrew, norm_mul]
      calc ‖LucasSequence.fibRatio s t‖ *
            ‖(1 - LucasSequence.fibRatio s t) * (α * (LucasSequence.fibConst s t * x))‖
          ≤ 1 * ‖(1 - LucasSequence.fibRatio s t) * (α * (LucasSequence.fibConst s t * x))‖ := by
            gcongr
        _ < 1 := by simpa using hαφx
    have h1 := summable_stExpProd_term (β := β) hφ hdisc hq hαφx
    have h2 := summable_stExpProd_term (β := β) hφ hdisc hq hαφ'x
    have hfun : (fun r ↦ stExpProd s t α β r) =
        fun r ↦ ∑' n : ℕ, stFibBinomPow s t α β n * r ^ n / stFact s t n :=
      funext fun r ↦ stExpProd_def s t α β r
    rw [hfun, stDeriv_tsum hφ _ hx h1 h2]
    have hsum_d : Summable fun n : ℕ ↦
        stDeriv s t (fun r ↦ stFibBinomPow s t α β n * r ^ n / stFact s t n) x := by
      refine ((h1.sub h2).div_const
        ((LucasSequence.fibConst s t - LucasSequence.fibConstConj s t) * x)).congr fun n ↦ ?_
      rw [stDeriv_of_ne_zero hφ _ hx]
    rw [hsum_d.tsum_eq_zero_add]
    have h0 : stDeriv s t (fun r ↦ stFibBinomPow s t α β 0 * r ^ 0 / stFact s t 0) x = 0 := by
      simp
    rw [h0, zero_add]
    have hterm : ∀ m : ℕ,
        stDeriv s t (fun r ↦ stFibBinomPow s t α β (m + 1) * r ^ (m + 1) /
            stFact s t (m + 1)) x =
          α * (stFibBinomPow s t α β m * (LucasSequence.fibConst s t * x) ^ m / stFact s t m) +
          β * (stFibBinomPow s t α β m * (LucasSequence.fibConstConj s t * x) ^ m /
            stFact s t m) := by
      intro m
      have hrew : (fun r ↦ stFibBinomPow s t α β (m + 1) * r ^ (m + 1) / stFact s t (m + 1)) =
          fun r ↦ (stFibBinomPow s t α β (m + 1) / stFact s t (m + 1)) * r ^ (m + 1) := by
        ext r; ring
      rw [hrew, stDeriv_const_mul hφ _ _ hx, stDeriv_pow hφ hdisc (m + 1) x, Nat.add_sub_cancel,
        stFact_succ, stFibBinomPow_succ, mul_pow, mul_pow]
      have hne : stNum s t (m + 1) ≠ 0 := stNum_succ_ne_zero hφ hdisc hq m
      have hfne : stFact s t m ≠ 0 := stFact_ne_zero hφ hdisc hq m
      field_simp [hne, hfne]
    simp_rw [hterm]
    rw [(h1.mul_left α).tsum_add (h2.mul_left β), tsum_mul_left, tsum_mul_left,
      stExpProd_def, stExpProd_def]

/-- Antiderivative of the product $(s,t)$-exponential:
$\mathbf{D}_{s,t}\left(\frac{\varphi_{s,t}\varphi'_{s,t}}{\alpha\varphi'_{s,t} + \beta\varphi_{s,t}}
\exp_{s,t}(((\alpha/\varphi_{s,t}) \oplus (\beta/\varphi'_{s,t}))_{\varphi,\varphi'} x)\right) =
\exp_{s,t}((\alpha \oplus \beta)_{\varphi,\varphi'} x)$. -/
theorem prop_exp_prod_antideriv {s t α β x : ℂ} (hφ : LucasSequence.fibConst s t ≠ 0)
    (hφ' : LucasSequence.fibConstConj s t ≠ 0) (hdisc : s ^ 2 + 4 * t ≠ 0)
    (hq : ‖LucasSequence.fibRatio s t‖ < 1)
    (hden : α * LucasSequence.fibConstConj s t + β * LucasSequence.fibConst s t ≠ 0)
    (hαx : ‖(1 - LucasSequence.fibRatio s t) * (α * x)‖ < 1) :
    stDeriv s t (fun r ↦
      (LucasSequence.fibConst s t * LucasSequence.fibConstConj s t /
        (α * LucasSequence.fibConstConj s t + β * LucasSequence.fibConst s t)) *
        stExpProd s t (α / LucasSequence.fibConst s t)
          (β / LucasSequence.fibConstConj s t) r) x =
      stExpProd s t α β x := by
  set φ := LucasSequence.fibConst s t
  set φ' := LucasSequence.fibConstConj s t
  set c := φ * φ' / (α * φ' + β * φ)
  have hc_one : c * (α / φ + β / φ') = 1 := by
    dsimp only [c]
    rw [div_add_div _ _ hφ hφ', div_mul_div_comm]
    have hnum : φ * φ' * (α * φ' + φ * β) = (α * φ' + β * φ) * (φ * φ') := by ring
    rw [hnum]
    exact div_self (mul_ne_zero hden (mul_ne_zero hφ hφ'))
  by_cases hx : x = 0
  · subst hx
    rw [stDeriv_zero, stExpProd_zero]
    have hd := (hasDerivAt_stExpProd_zero (α := α / φ) (β := β / φ') hφ hdisc hq).const_mul c
    rw [hd.deriv, hc_one]
  · rw [stDeriv_const_mul hφ c _ hx]
    have hαφx : ‖(1 - LucasSequence.fibRatio s t) * ((α / φ) * (φ * x))‖ < 1 := by
      have hrew : (α / φ) * (φ * x) = α * x := by field_simp [hφ]
      rwa [hrew]
    have hαφ'x : ‖(1 - LucasSequence.fibRatio s t) * ((α / φ) * (φ' * x))‖ < 1 := by
      have hrew : (1 - LucasSequence.fibRatio s t) * ((α / φ) * (φ' * x)) =
          LucasSequence.fibRatio s t * ((1 - LucasSequence.fibRatio s t) * (α * x)) := by
        rw [LucasSequence.fibRatio_def]
        dsimp only [φ, φ']
        field_simp [hφ]
      rw [hrew, norm_mul]
      calc ‖LucasSequence.fibRatio s t‖ * ‖(1 - LucasSequence.fibRatio s t) * (α * x)‖
          ≤ 1 * ‖(1 - LucasSequence.fibRatio s t) * (α * x)‖ := by gcongr
        _ < 1 := by simpa using hαx
    let f : ℂ → ℂ := fun r ↦ stExpPhi s t ((α / φ) * r)
    let g : ℂ → ℂ := fun r ↦ stExpPhiConj s t ((β / φ') * r)
    have hderiv_eq : stDeriv s t (fun r ↦ stExpProd s t (α / φ) (β / φ') r) x =
        stDeriv s t (fun r ↦ f r * g r) x := by
      rw [stDeriv_of_ne_zero hφ _ hx, stDeriv_of_ne_zero hφ _ hx,
        stExpProd_eq_mul hφ hdisc hq hαφx, stExpProd_eq_mul hφ hdisc hq hαφ'x]
    have hdf : stDeriv s t f x = (α / φ) * stExpPhi s t (α * x) := by
      change stDeriv s t (fun r ↦ stExpPhi s t ((α / φ) * r)) x = _
      rw [stDeriv_comp_mul_left hφ (α / φ) (fun r ↦ stExpPhi s t r) hx]
      have harg : (1 - LucasSequence.fibRatio s t) * (φ * ((α / φ) * x)) =
          (1 - LucasSequence.fibRatio s t) * (α * x) := by field_simp [hφ]
      rw [stDeriv_stExpPhi hφ hdisc hq (by rwa [harg])]
      congr 2
      change φ * (α / φ * x) = α * x
      rw [← mul_assoc, mul_div_cancel₀ _ hφ]
    have hdg : stDeriv s t g x = (β / φ') * stExpPhiConj s t (β * x) := by
      change stDeriv s t (fun r ↦ stExpPhiConj s t ((β / φ') * r)) x = _
      rw [stDeriv_comp_mul_left hφ (β / φ') (fun r ↦ stExpPhiConj s t r) hx,
        stDeriv_stExpPhiConj hφ hdisc hq]
      congr 2
      change φ' * (β / φ' * x) = β * x
      rw [← mul_assoc, mul_div_cancel₀ _ hφ']
    have hfφ : f (φ * x) = stExpPhi s t (α * x) := by
      change stExpPhi s t ((α / φ) * (φ * x)) = _
      congr 1; field_simp [hφ]
    have hgφ' : g (φ' * x) = stExpPhiConj s t (β * x) := by
      change stExpPhiConj s t ((β / φ') * (φ' * x)) = _
      congr 1; field_simp [hφ']
    rw [hderiv_eq, stDeriv_mul hφ f g hx, hfφ, hdg, hdf, hgφ', stExpProd_eq_mul hφ hdisc hq hαx]
    calc c * (stExpPhi s t (α * x) * (β / φ' * stExpPhiConj s t (β * x)) +
          α / φ * stExpPhi s t (α * x) * stExpPhiConj s t (β * x))
        = (c * (α / φ + β / φ')) * (stExpPhi s t (α * x) * stExpPhiConj s t (β * x)) := by ring
      _ = 1 * (stExpPhi s t (α * x) * stExpPhiConj s t (β * x)) := by rw [hc_one]
      _ = stExpPhi s t (α * x) * stExpPhiConj s t (β * x) := one_mul _

/-- Indefinite $(s,t)$-integral formulation for `stExpProd`. -/
theorem isIndefiniteSTIntegral_stExpProd {s t α β : ℂ} (hφ : LucasSequence.fibConst s t ≠ 0)
    (hφ' : LucasSequence.fibConstConj s t ≠ 0) (hdisc : s ^ 2 + 4 * t ≠ 0)
    (hq : ‖LucasSequence.fibRatio s t‖ < 1)
    (hden : α * LucasSequence.fibConstConj s t + β * LucasSequence.fibConst s t ≠ 0) :
    IsIndefiniteSTIntegral s t (fun r ↦ stExpProd s t α β r)
      (fun r ↦
        (LucasSequence.fibConst s t * LucasSequence.fibConstConj s t /
          (α * LucasSequence.fibConstConj s t + β * LucasSequence.fibConst s t)) *
          stExpProd s t (α / LucasSequence.fibConst s t)
            (β / LucasSequence.fibConstConj s t) r)
      {x : ℂ | ‖(1 - LucasSequence.fibRatio s t) * (α * x)‖ < 1} := by
  rw [isIndefiniteSTIntegral_def]
  exact fun _ hx ↦ prop_exp_prod_antideriv hφ hφ' hdisc hq hden hx

/-! ### Convergence and differential equation of `stPantograph` and `partialTheta` -/

/-- Absolute summability of the partial theta series $\Theta_0(x, y)$ for $|y| < 1$. -/
theorem summable_norm_partialTheta_term (x : ℂ) {y : ℂ} (hy : ‖y‖ < 1) :
    Summable fun n : ℕ ↦ ‖y ^ (n.choose 2) * x ^ n‖ := by
  have h := summable_pow_choose_two_mul_pow (norm_nonneg y) hy (norm_nonneg x)
  exact h.congr fun n ↦ by rw [norm_mul, norm_pow, norm_pow]

/-- Summability of the partial theta series $\Theta_0(x, y)$ for $|y| < 1$. -/
theorem summable_partialTheta_term (x : ℂ) {y : ℂ} (hy : ‖y‖ < 1) :
    Summable fun n : ℕ ↦ y ^ (n.choose 2) * x ^ n :=
  (summable_norm_partialTheta_term x hy).of_norm

/-- Norm bound $|(a \oplus b)_{1,u}^n| \le \max(1, |u|)^{\binom{n}{2}} (|a| + |b|)^n$. -/
theorem norm_stDeformedPow_le (a b u : ℂ) (n : ℕ) :
    ‖stDeformedPow a b u n‖ ≤ (max 1 ‖u‖) ^ (n.choose 2) * (‖a‖ + ‖b‖) ^ n := by
  rw [stDeformedPow_def, norm_prod]
  have hM1 : (1 : ℝ) ≤ max 1 ‖u‖ := le_max_left _ _
  have hMu : ‖u‖ ≤ max 1 ‖u‖ := le_max_right _ _
  have hM0 : 0 ≤ max 1 ‖u‖ := le_trans zero_le_one hM1
  calc ∏ k ∈ Finset.range n, ‖a + b * u ^ k‖
      ≤ ∏ k ∈ Finset.range n, ((max 1 ‖u‖) ^ k * (‖a‖ + ‖b‖)) := by
        gcongr with k _
        have h1k : (1 : ℝ) ≤ (max 1 ‖u‖) ^ k := one_le_pow₀ hM1
        have huk : ‖u‖ ^ k ≤ (max 1 ‖u‖) ^ k := pow_le_pow_left₀ (norm_nonneg _) hMu k
        calc ‖a + b * u ^ k‖
            ≤ ‖a‖ + ‖b * u ^ k‖ := norm_add_le _ _
          _ = ‖a‖ + ‖b‖ * ‖u‖ ^ k := by rw [norm_mul, norm_pow]
          _ ≤ ‖a‖ * (max 1 ‖u‖) ^ k + ‖b‖ * (max 1 ‖u‖) ^ k := by
              gcongr
              exact le_mul_of_one_le_right (norm_nonneg a) h1k
          _ = (max 1 ‖u‖) ^ k * (‖a‖ + ‖b‖) := by ring
    _ = (max 1 ‖u‖) ^ (n.choose 2) * (‖a‖ + ‖b‖) ^ n := by
        rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, sum_range_id_eq_choose_two,
          Finset.prod_const, Finset.card_range]

/-- Norm bound $|(a \oplus b)_{1,u}^n| \le (|a| + |b|)^n$ when $|u| \le 1$. -/
theorem norm_stDeformedPow_le_of_norm_le_one (a b : ℂ) {u : ℂ} (hu : ‖u‖ ≤ 1) (n : ℕ) :
    ‖stDeformedPow a b u n‖ ≤ (‖a‖ + ‖b‖) ^ n := by
  have h := norm_stDeformedPow_le a b u n
  rwa [max_eq_left hu, one_pow, one_mul] at h

/-- Absolute summability of the $(s,t)$-pantograph series for $|q| < 1$, $1 < |\varphi_{s,t}|$,
and $|u| < |\varphi_{s,t}|$. -/
theorem summable_norm_stPantograph_term {s t u : ℂ} (hφ : LucasSequence.fibConst s t ≠ 0)
    (hdisc : s ^ 2 + 4 * t ≠ 0) (hq : ‖LucasSequence.fibRatio s t‖ < 1)
    (hφ1 : 1 < ‖LucasSequence.fibConst s t‖) (hu : ‖u‖ < ‖LucasSequence.fibConst s t‖)
    (a b z : ℂ) :
    Summable fun n : ℕ ↦ ‖stDeformedPow a b u n * z ^ n / stFact s t n‖ := by
  obtain ⟨C, _, hC⟩ := eventually_norm_inv_qPochhammer_le hq
  set r : ℝ := max 1 ‖u‖ / ‖LucasSequence.fibConst s t‖
  have hr0 : 0 ≤ r := div_nonneg (le_trans zero_le_one (le_max_left _ _)) (norm_nonneg _)
  have hr1 : r < 1 := (div_lt_one (by positivity)).mpr (max_lt hφ1 hu)
  set A : ℝ := ‖1 - LucasSequence.fibRatio s t‖ * (‖a‖ + ‖b‖) * ‖z‖
  have hA0 : 0 ≤ A := by positivity
  have hdom : Summable fun n : ℕ ↦ C * (r ^ (n.choose 2) * A ^ n) :=
    (summable_pow_choose_two_mul_pow hr0 hr1 hA0).mul_left C
  refine Summable.of_norm_bounded_eventually hdom ?_
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [hC] with n hn
  rw [Real.norm_of_nonneg (norm_nonneg _), stFact_eq_pow_mul_qPochhammer_div hφ hdisc n]
  have hterm : stDeformedPow a b u n * z ^ n /
      (LucasSequence.fibConst s t ^ (n.choose 2) *
        (TauCeti.qPochhammer (LucasSequence.fibRatio s t) (LucasSequence.fibRatio s t) n /
          (1 - LucasSequence.fibRatio s t) ^ n)) =
      (TauCeti.qPochhammer (LucasSequence.fibRatio s t) (LucasSequence.fibRatio s t) n)⁻¹ *
        ((stDeformedPow a b u n / LucasSequence.fibConst s t ^ (n.choose 2)) *
          ((1 - LucasSequence.fibRatio s t) ^ n * z ^ n)) := by
    simp only [div_eq_mul_inv, mul_inv, inv_inv]
    ring
  rw [hterm, norm_mul, norm_mul, norm_div, norm_mul, norm_pow, norm_pow, norm_pow]
  have hbd : ‖stDeformedPow a b u n‖ / ‖LucasSequence.fibConst s t‖ ^ (n.choose 2) *
      (‖1 - LucasSequence.fibRatio s t‖ ^ n * ‖z‖ ^ n) ≤ r ^ (n.choose 2) * A ^ n := by
    have hpow := norm_stDeformedPow_le a b u n
    have h1 : ‖stDeformedPow a b u n‖ / ‖LucasSequence.fibConst s t‖ ^ (n.choose 2) ≤
        r ^ (n.choose 2) * (‖a‖ + ‖b‖) ^ n := by
      rw [div_pow]
      calc ‖stDeformedPow a b u n‖ / ‖LucasSequence.fibConst s t‖ ^ (n.choose 2)
          ≤ (max 1 ‖u‖ ^ (n.choose 2) * (‖a‖ + ‖b‖) ^ n) /
              ‖LucasSequence.fibConst s t‖ ^ (n.choose 2) :=
            div_le_div_of_nonneg_right hpow (by positivity)
        _ = max 1 ‖u‖ ^ (n.choose 2) / ‖LucasSequence.fibConst s t‖ ^ (n.choose 2) *
              (‖a‖ + ‖b‖) ^ n := by ring
    calc ‖stDeformedPow a b u n‖ / ‖LucasSequence.fibConst s t‖ ^ (n.choose 2) *
          (‖1 - LucasSequence.fibRatio s t‖ ^ n * ‖z‖ ^ n)
        ≤ (r ^ (n.choose 2) * (‖a‖ + ‖b‖) ^ n) *
            (‖1 - LucasSequence.fibRatio s t‖ ^ n * ‖z‖ ^ n) := by gcongr
      _ = r ^ (n.choose 2) * A ^ n := by
          dsimp only [A]
          rw [mul_pow, mul_pow]
          ring
  calc ‖(TauCeti.qPochhammer (LucasSequence.fibRatio s t) (LucasSequence.fibRatio s t) n)⁻¹‖ *
        (‖stDeformedPow a b u n‖ / ‖LucasSequence.fibConst s t‖ ^ (n.choose 2) *
          (‖1 - LucasSequence.fibRatio s t‖ ^ n * ‖z‖ ^ n))
      ≤ C * (r ^ (n.choose 2) * A ^ n) := by gcongr

/-- Summability of the $(s,t)$-pantograph series for $|q| < 1$, $1 < |\varphi_{s,t}|$, and
$|u| < |\varphi_{s,t}|$. -/
theorem summable_stPantograph_term {s t u : ℂ} (hφ : LucasSequence.fibConst s t ≠ 0)
    (hdisc : s ^ 2 + 4 * t ≠ 0) (hq : ‖LucasSequence.fibRatio s t‖ < 1)
    (hφ1 : 1 < ‖LucasSequence.fibConst s t‖) (hu : ‖u‖ < ‖LucasSequence.fibConst s t‖)
    (a b z : ℂ) :
    Summable fun n : ℕ ↦ stDeformedPow a b u n * z ^ n / stFact s t n :=
  (summable_norm_stPantograph_term hφ hdisc hq hφ1 hu a b z).of_norm

/-- Differential equation $\mathbf{D}_{s,t} \mathrm{E}_{s,t}(a, b; x, u) =
a \mathrm{E}_{s,t}(a, b; x, u) + b \mathrm{E}_{s,t}(a, b; u x, u)$ at $x \ne 0$ under
summability. -/
theorem stDeriv_stPantograph {s t a b u : ℂ} (hφ : LucasSequence.fibConst s t ≠ 0)
    (hdisc : s ^ 2 + 4 * t ≠ 0) (hq : ‖LucasSequence.fibRatio s t‖ < 1)
    {x : ℂ} (hx : x ≠ 0)
    (h1 : Summable fun n : ℕ ↦
      stDeformedPow a b u n * (LucasSequence.fibConst s t * x) ^ n / stFact s t n)
    (h2 : Summable fun n : ℕ ↦
      stDeformedPow a b u n * (LucasSequence.fibConstConj s t * x) ^ n / stFact s t n)
    (hx_sum : Summable fun n : ℕ ↦ stDeformedPow a b u n * x ^ n / stFact s t n)
    (hux_sum : Summable fun n : ℕ ↦ stDeformedPow a b u n * (u * x) ^ n / stFact s t n) :
    stDeriv s t (fun r ↦ stPantograph s t a b r u) x =
      a * stPantograph s t a b x u + b * stPantograph s t a b (u * x) u := by
  have hfun : (fun r ↦ stPantograph s t a b r u) =
      fun r ↦ ∑' n : ℕ, stDeformedPow a b u n * r ^ n / stFact s t n :=
    funext fun r ↦ stPantograph_def s t a b r u
  rw [hfun, stDeriv_tsum hφ _ hx h1 h2]
  have hsum_d : Summable fun n : ℕ ↦
      stDeriv s t (fun r ↦ stDeformedPow a b u n * r ^ n / stFact s t n) x := by
    refine ((h1.sub h2).div_const
      ((LucasSequence.fibConst s t - LucasSequence.fibConstConj s t) * x)).congr fun n ↦ ?_
    rw [stDeriv_of_ne_zero hφ _ hx]
  rw [hsum_d.tsum_eq_zero_add]
  have h0 : stDeriv s t (fun r ↦ stDeformedPow a b u 0 * r ^ 0 / stFact s t 0) x = 0 := by simp
  rw [h0, zero_add]
  have hterm : ∀ m : ℕ,
      stDeriv s t (fun r ↦ stDeformedPow a b u (m + 1) * r ^ (m + 1) / stFact s t (m + 1)) x =
        a * (stDeformedPow a b u m * x ^ m / stFact s t m) +
        b * (stDeformedPow a b u m * (u * x) ^ m / stFact s t m) := by
    intro m
    have hrew : (fun r ↦ stDeformedPow a b u (m + 1) * r ^ (m + 1) / stFact s t (m + 1)) =
        fun r ↦ (stDeformedPow a b u (m + 1) / stFact s t (m + 1)) * r ^ (m + 1) := by
      ext r; ring
    rw [hrew, stDeriv_const_mul hφ _ _ hx, stDeriv_pow hφ hdisc (m + 1) x, Nat.add_sub_cancel,
      stFact_succ, stDeformedPow_succ, mul_pow]
    have hne : stNum s t (m + 1) ≠ 0 := stNum_succ_ne_zero hφ hdisc hq m
    have hfne : stFact s t m ≠ 0 := stFact_ne_zero hφ hdisc hq m
    field_simp [hne, hfne]
  simp_rw [hterm]
  rw [(hx_sum.mul_left a).tsum_add (hux_sum.mul_left b), tsum_mul_left, tsum_mul_left,
    stPantograph_def, stPantograph_def]

/-- Scaled $(s,t)$-pantograph differential equation:
$\mathbf{D}_{s,t}(\mathrm{E}_{s,t}(a, b; c x, u)) =
c (a \mathrm{E}_{s,t}(a, b; c x, u) + b \mathrm{E}_{s,t}(a, b; u c x, u))$ at $x \ne 0$. -/
theorem stDeriv_stPantograph_mul_left {s t a b u : ℂ} (hφ : LucasSequence.fibConst s t ≠ 0)
    (hdisc : s ^ 2 + 4 * t ≠ 0) (hq : ‖LucasSequence.fibRatio s t‖ < 1)
    (hφ1 : 1 < ‖LucasSequence.fibConst s t‖) (hu : ‖u‖ < ‖LucasSequence.fibConst s t‖)
    (c : ℂ) {x : ℂ} (hx : x ≠ 0) :
    stDeriv s t (fun r ↦ stPantograph s t a b (c * r) u) x =
      c * (a * stPantograph s t a b (c * x) u + b * stPantograph s t a b (u * (c * x)) u) := by
  by_cases hc : c = 0
  · subst hc; simp
  · rw [stDeriv_comp_mul_left hφ c (fun r ↦ stPantograph s t a b r u) hx]
    congr 1
    exact stDeriv_stPantograph hφ hdisc hq (mul_ne_zero hc hx)
      (summable_stPantograph_term hφ hdisc hq hφ1 hu a b _)
      (summable_stPantograph_term hφ hdisc hq hφ1 hu a b _)
      (summable_stPantograph_term hφ hdisc hq hφ1 hu a b _)
      (summable_stPantograph_term hφ hdisc hq hφ1 hu a b _)

/-! ### Special values of the $(s,t)$-pantograph and partial theta functions -/

/-- Cancellation $(a \oplus (-a))_{1,u}^n = 0$ for $n \ge 1$. -/
theorem stDeformedPow_self_neg (a u : ℂ) {n : ℕ} (hn : 1 ≤ n) :
    stDeformedPow a (-a) u n = 0 := by
  rw [stDeformedPow_eq_qAddPow]
  exact QCalculus.qAddPow_self_neg u a hn

/-- Special value $\mathrm{E}_{s,t}(a, -a; x, u) = 1$. -/
@[simp] theorem stPantograph_self_neg (s t a x u : ℂ) :
    stPantograph s t a (-a) x u = 1 := by
  rw [stPantograph_def, tsum_eq_single 0]
  · simp
  · intro n hn
    rw [stDeformedPow_self_neg a u (Nat.one_le_iff_ne_zero.mpr hn), zero_mul, zero_div]

/-- Nonvanishing witness $\mathrm{E}_{3,-2}(1, -1; 0, 1/2) \ne 0$. -/
theorem stPantograph_self_neg_ne_zero :
    stPantograph 3 (-2) 1 (-1) 0 (1 / 2) ≠ 0 := by
  rw [stPantograph_self_neg]
  exact one_ne_zero

/-- Special value $\mathrm{E}_{s,t}(a, 0; x, u) = \exp_{s,t}(a x, 1)$. -/
theorem stPantograph_zero_right (s t a x u : ℂ) :
    stPantograph s t a 0 x u = stExp s t (a * x) 1 := by
  rw [stPantograph_def, stExp_def]
  refine tsum_congr fun n ↦ ?_
  rw [stDeformedPow_eq_qAddPow, QCalculus.qAddPow_zero_right, one_pow, one_mul, mul_pow]

/-- Special value $\mathrm{E}_{s,t}(0, a; x, u) = \exp_{s,t}(a x, u)$. -/
theorem stPantograph_zero_left (s t a x u : ℂ) :
    stPantograph s t 0 a x u = stExp s t (a * x) u := by
  rw [stPantograph_def, stExp_def]
  refine tsum_congr fun n ↦ ?_
  rw [stDeformedPow_eq_qAddPow, QCalculus.qAddPow_zero_left, mul_pow]
  ring

/-- Special value $\mathrm{E}_{s,t}(a, b; x, 1) = \exp_{s,t}((a + b) x, 1)$. -/
theorem stPantograph_one_u (s t a b x : ℂ) :
    stPantograph s t a b x 1 = stExp s t ((a + b) * x) 1 := by
  rw [stPantograph_def, stExp_def]
  refine tsum_congr fun n ↦ ?_
  rw [stDeformedPow_eq_qAddPow, QCalculus.qAddPow_one_left, one_pow, one_mul, mul_pow]

/-- Homogeneous scaling $\mathrm{E}_{s,t}(a c, b c; x, u) = \mathrm{E}_{s,t}(a, b; c x, u)$. -/
theorem stPantograph_mul_scale (s t a b c x u : ℂ) :
    stPantograph s t (a * c) (b * c) x u = stPantograph s t a b (c * x) u := by
  rw [stPantograph_def, stPantograph_def]
  refine tsum_congr fun n ↦ ?_
  rw [stDeformedPow_eq_qAddPow, stDeformedPow_eq_qAddPow, mul_comm a c, mul_comm b c,
    QCalculus.qAddPow_mul_scale, mul_pow]
  ring

/-- Partial theta specialization $\mathrm{E}_{s,t}(1, -q; x, q) =
\Theta_0((1 - q) x, \varphi_{s,t}^{-1})$. -/
theorem stPantograph_one_neg_q {s t : ℂ} (hφ : LucasSequence.fibConst s t ≠ 0)
    (hdisc : s ^ 2 + 4 * t ≠ 0) (hq : ‖LucasSequence.fibRatio s t‖ < 1) (x : ℂ) :
    stPantograph s t 1 (-LucasSequence.fibRatio s t) x (LucasSequence.fibRatio s t) =
      partialTheta ((1 - LucasSequence.fibRatio s t) * x) (LucasSequence.fibConst s t)⁻¹ := by
  rw [stPantograph_def, partialTheta_def]
  refine tsum_congr fun n ↦ ?_
  rw [stDeformedPow_eq_qAddPow, QCalculus.qAddPow_one_neg_eq_qPochhammer,
    stFact_eq_pow_mul_qPochhammer_div hφ hdisc n, inv_pow, mul_pow]
  have hpoch : TauCeti.qPochhammer (LucasSequence.fibRatio s t)
      (LucasSequence.fibRatio s t) n ≠ 0 :=
    QCalculus.qPochhammer_self_ne_zero_of_norm_lt_one hq n
  have h1q : 1 - LucasSequence.fibRatio s t ≠ 0 :=
    sub_ne_zero.mpr (LucasSequence.fibRatio_ne_one hφ hdisc).symm
  field_simp [hφ, hpoch, h1q]

/-- Diagonal specialization $\Theta_0(q, q) = \psi(q)$. -/
theorem partialTheta_diag_eq_ramanujanPsi (q : ℂ) :
    partialTheta q q = QSeries.ramanujanPsiAnalytic q := by
  rw [partialTheta_def, QSeries.ramanujanPsiAnalytic_def]
  refine tsum_congr fun n ↦ ?_
  rw [← pow_add]
  congr 1
  have h : n.choose 2 + n = (n + 1).choose 2 := by
    rw [Nat.choose_succ_succ n 1, Nat.choose_one_right, add_comm]
  rw [h, Nat.choose_two_right, Nat.add_sub_cancel, Nat.mul_comm]

/-- Infinite product formula $\Theta_0(q, q) = (q^2; q^2)_\infty / (q; q^2)_\infty$ for
$|q| < 1$. -/
theorem partialTheta_diag_eq_div_qPochhammerInf {q : ℂ} (hq : ‖q‖ < 1) :
    partialTheta q q =
      TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) / TauCeti.qPochhammerInf q (q ^ 2) := by
  rw [partialTheta_diag_eq_ramanujanPsi, QSeries.ramanujanPsiAnalytic_eq_div_qPochhammerInf hq]

/-! ### Antiderivative of the $(s,t)$-pantograph function and partial theta function -/

/-- Series antiderivative of the $(s,t)$-pantograph function:
$\mathbf{D}_{s,t}\left(\frac{1}{a} \sum_{k=0}^\infty (-1)^k \left(\frac{b}{a u}\right)^k
\mathrm{E}_{s,t}(a, b; u^k x, u)\right) = \mathrm{E}_{s,t}(a, b; x, u)$ at $x \ne 0$. -/
theorem stDeriv_stPantograph_antideriv {s t a b u : ℂ}
    (hφ : LucasSequence.fibConst s t ≠ 0) (hdisc : s ^ 2 + 4 * t ≠ 0)
    (hq : ‖LucasSequence.fibRatio s t‖ < 1) (hφ1 : 1 < ‖LucasSequence.fibConst s t‖)
    (ha : a ≠ 0) (hu : u ≠ 0) (hu1 : ‖u‖ ≤ 1) (hbau : ‖b / (a * u)‖ < 1)
    {x : ℂ} (hx : x ≠ 0) :
    stDeriv s t (fun r ↦ (1 / a) * ∑' k : ℕ,
        (-1 : ℂ) ^ k * (b / (a * u)) ^ k * stPantograph s t a b (u ^ k * r) u) x =
      stPantograph s t a b x u := by
  have huφ : ‖u‖ < ‖LucasSequence.fibConst s t‖ := lt_of_le_of_lt hu1 hφ1
  have hsum_w : ∀ w : ℂ, Summable fun k : ℕ ↦
      (-1 : ℂ) ^ k * (b / (a * u)) ^ k * stPantograph s t a b (u ^ k * w) u := by
    intro w
    set M := ∑' n : ℕ, ‖stDeformedPow a b u n * w ^ n / stFact s t n‖
    have hsw := summable_norm_stPantograph_term hφ hdisc hq hφ1 huφ a b w
    refine Summable.of_norm_bounded
      ((summable_geometric_of_lt_one (norm_nonneg _) hbau).mul_left M) fun k ↦ ?_
    rw [norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_pow, mul_comm M]
    exact mul_le_mul_of_nonneg_left (norm_stPantograph_scale_le hsw hu1 k)
      (pow_nonneg (norm_nonneg _) k)
  rw [stDeriv_const_mul hφ (1 / a) _ hx,
    stDeriv_tsum hφ _ hx (hsum_w (LucasSequence.fibConst s t * x))
      (hsum_w (LucasSequence.fibConstConj s t * x)),
    ← tsum_mul_left]
  let A : ℕ → ℂ := fun k ↦ (-1 : ℂ) ^ k * (b / a) ^ k * stPantograph s t a b (u ^ k * x) u
  have hba : ‖b / a‖ < 1 := by
    have heq : b / a = (b / (a * u)) * u := by field_simp [ha, hu]
    rw [heq, norm_mul]
    calc ‖b / (a * u)‖ * ‖u‖ ≤ ‖b / (a * u)‖ * 1 := by gcongr
      _ < 1 := by simpa using hbau
  have hsumA : Summable A := by
    set M := ∑' n : ℕ, ‖stDeformedPow a b u n * x ^ n / stFact s t n‖
    have hsx := summable_norm_stPantograph_term hφ hdisc hq hφ1 huφ a b x
    refine Summable.of_norm_bounded
      ((summable_geometric_of_lt_one (norm_nonneg _) hba).mul_left M) fun k ↦ ?_
    change ‖(-1 : ℂ) ^ k * (b / a) ^ k * stPantograph s t a b (u ^ k * x) u‖ ≤ M * ‖b / a‖ ^ k
    rw [norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_pow, mul_comm M]
    exact mul_le_mul_of_nonneg_left (norm_stPantograph_scale_le hsx hu1 k)
      (pow_nonneg (norm_nonneg _) k)
  have hterm : ∀ k : ℕ,
      (1 / a) * stDeriv s t (fun r ↦
          (-1 : ℂ) ^ k * (b / (a * u)) ^ k * stPantograph s t a b (u ^ k * r) u) x =
        A k - A (k + 1) := by
    intro k
    rw [stDeriv_const_mul hφ _ _ hx,
      stDeriv_stPantograph_mul_left hφ hdisc hq hφ1 huφ (u ^ k) hx]
    have hpow : u * (u ^ k * x) = u ^ (k + 1) * x := by rw [pow_succ]; ring
    rw [hpow]
    dsimp only [A]
    rw [pow_succ (-1 : ℂ), pow_succ (b / a)]
    have hcu : (b / (a * u)) ^ k * u ^ k = (b / a) ^ k := by
      rw [← mul_pow]
      congr 1
      field_simp [ha, hu]
    calc (1 / a) * ((-1 : ℂ) ^ k * (b / (a * u)) ^ k *
          (u ^ k * (a * stPantograph s t a b (u ^ k * x) u +
            b * stPantograph s t a b (u ^ (k + 1) * x) u)))
        = (-1 : ℂ) ^ k * ((b / (a * u)) ^ k * u ^ k) *
          (stPantograph s t a b (u ^ k * x) u +
            (b / a) * stPantograph s t a b (u ^ (k + 1) * x) u) := by
          field_simp [ha]
      _ = (-1 : ℂ) ^ k * (b / a) ^ k * stPantograph s t a b (u ^ k * x) u -
          (-1 : ℂ) ^ k * -1 * ((b / a) ^ k * (b / a)) *
            stPantograph s t a b (u ^ (k + 1) * x) u := by
          rw [hcu]; ring
  simp_rw [hterm]
  have hsumA1 : Summable fun k : ℕ ↦ A (k + 1) := (summable_nat_add_iff 1).mpr hsumA
  rw [hsumA.tsum_sub hsumA1, hsumA.tsum_eq_zero_add, add_sub_cancel_right]
  simp [A]

/-- Indefinite $(s,t)$-integral formulation for the $(s,t)$-pantograph function. -/
theorem isIndefiniteSTIntegral_stPantograph {s t a b u : ℂ}
    (hφ : LucasSequence.fibConst s t ≠ 0) (hdisc : s ^ 2 + 4 * t ≠ 0)
    (hq : ‖LucasSequence.fibRatio s t‖ < 1) (hφ1 : 1 < ‖LucasSequence.fibConst s t‖)
    (ha : a ≠ 0) (hu : u ≠ 0) (hu1 : ‖u‖ ≤ 1) (hbau : ‖b / (a * u)‖ < 1) :
    IsIndefiniteSTIntegral s t (fun r ↦ stPantograph s t a b r u)
      (fun r ↦ (1 / a) * ∑' k : ℕ,
        (-1 : ℂ) ^ k * (b / (a * u)) ^ k * stPantograph s t a b (u ^ k * r) u)
      {x : ℂ | x ≠ 0} := by
  rw [isIndefiniteSTIntegral_def]
  exact fun _ hx ↦ stDeriv_stPantograph_antideriv hφ hdisc hq hφ1 ha hu hu1 hbau hx

/-- Shift identity $\Theta_0(x, y) - 1 = x \Theta_0(y x, y)$ for $|y| < 1$. -/
theorem partialTheta_sub_one (x : ℂ) {y : ℂ} (hy : ‖y‖ < 1) :
    partialTheta x y - 1 = x * partialTheta (y * x) y := by
  have hs := summable_partialTheta_term x hy
  rw [partialTheta_def, hs.tsum_eq_zero_add]
  have h0 : y ^ ((0 : ℕ).choose 2) * x ^ 0 = 1 := by simp
  rw [h0, add_sub_cancel_left, partialTheta_def, ← tsum_mul_left]
  refine tsum_congr fun n ↦ ?_
  rw [Nat.choose_succ_succ n 1, Nat.choose_one_right, pow_add, pow_succ, mul_pow]
  ring

/-- Summability of the partial theta antiderivative series
$\sum_{k=0}^\infty (\Theta_0((1 - q) q^k x, \varphi_{s,t}^{-1}) - 1)$. -/
theorem summable_partialTheta_sub_one {s t : ℂ} (hq : ‖LucasSequence.fibRatio s t‖ < 1)
    (hφ1 : 1 < ‖LucasSequence.fibConst s t‖) (x : ℂ) :
    Summable fun k : ℕ ↦
      partialTheta ((1 - LucasSequence.fibRatio s t) * LucasSequence.fibRatio s t ^ k * x)
        (LucasSequence.fibConst s t)⁻¹ - 1 := by
  have hy : ‖(LucasSequence.fibConst s t)⁻¹‖ < 1 := by
    rw [norm_inv]
    exact inv_lt_one_of_one_lt₀ hφ1
  set y := (LucasSequence.fibConst s t)⁻¹
  set w := y * ((1 - LucasSequence.fibRatio s t) * x)
  set M := ∑' n : ℕ, ‖y ^ (n.choose 2) * w ^ n‖
  have hsw := summable_norm_partialTheta_term w hy
  have hgeom : Summable fun k : ℕ ↦
      (‖(1 - LucasSequence.fibRatio s t) * x‖ * M) * ‖LucasSequence.fibRatio s t‖ ^ k :=
    (summable_geometric_of_lt_one (norm_nonneg _) hq).mul_left _
  refine Summable.of_norm_bounded hgeom fun k ↦ ?_
  rw [partialTheta_sub_one _ hy, norm_mul]
  have harg : (1 - LucasSequence.fibRatio s t) * LucasSequence.fibRatio s t ^ k * x =
      LucasSequence.fibRatio s t ^ k * ((1 - LucasSequence.fibRatio s t) * x) := by ring
  have hle : ∀ n : ℕ,
      ‖y ^ (n.choose 2) *
          (y * ((1 - LucasSequence.fibRatio s t) * LucasSequence.fibRatio s t ^ k * x)) ^ n‖ ≤
        ‖y ^ (n.choose 2) * w ^ n‖ := by
    intro n
    have hrew : y * ((1 - LucasSequence.fibRatio s t) * LucasSequence.fibRatio s t ^ k * x) =
        LucasSequence.fibRatio s t ^ k * w := by dsimp only [w]; ring
    rw [hrew, mul_pow, norm_mul, norm_mul, norm_mul, norm_pow, norm_pow, norm_pow]
    have hqk : (‖LucasSequence.fibRatio s t‖ ^ k) ^ n ≤ 1 :=
      pow_le_one₀ (pow_nonneg (norm_nonneg _) _) (pow_le_one₀ (norm_nonneg _) hq.le)
    calc ‖y‖ ^ (n.choose 2) * ((‖LucasSequence.fibRatio s t‖ ^ k) ^ n * ‖w ^ n‖)
        ≤ ‖y‖ ^ (n.choose 2) * (1 * ‖w ^ n‖) := by gcongr
      _ = ‖y‖ ^ (n.choose 2) * ‖w ^ n‖ := by rw [one_mul]
  have hsum_k : Summable fun n : ℕ ↦
      ‖y ^ (n.choose 2) *
        (y * ((1 - LucasSequence.fibRatio s t) * LucasSequence.fibRatio s t ^ k * x)) ^ n‖ :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hle hsw
  have hpt : ‖partialTheta
      (y * ((1 - LucasSequence.fibRatio s t) * LucasSequence.fibRatio s t ^ k * x)) y‖ ≤ M := by
    rw [partialTheta_def]
    exact (norm_tsum_le_tsum_norm hsum_k).trans (hsum_k.tsum_le_tsum hle hsw)
  rw [harg, norm_mul, norm_pow]
  calc ‖LucasSequence.fibRatio s t‖ ^ k * ‖(1 - LucasSequence.fibRatio s t) * x‖ *
        ‖partialTheta
          (y * (LucasSequence.fibRatio s t ^ k * ((1 - LucasSequence.fibRatio s t) * x))) y‖
      ≤ ‖LucasSequence.fibRatio s t‖ ^ k * ‖(1 - LucasSequence.fibRatio s t) * x‖ * M := by
        gcongr
        simpa [harg] using hpt
    _ = ‖(1 - LucasSequence.fibRatio s t) * x‖ * M * ‖LucasSequence.fibRatio s t‖ ^ k := by ring

/-- Antiderivative of the partial theta function:
$\mathbf{D}_{s,t}\left(\sum_{k=0}^\infty (\Theta_0((1 - q) q^k x, \varphi_{s,t}^{-1}) - 1)\right)
= \Theta_0((1 - q) x, \varphi_{s,t}^{-1})$ at $x \ne 0$. -/
theorem stDeriv_partialTheta_antideriv {s t : ℂ} (hφ : LucasSequence.fibConst s t ≠ 0)
    (hdisc : s ^ 2 + 4 * t ≠ 0) (hq : ‖LucasSequence.fibRatio s t‖ < 1)
    (hφ1 : 1 < ‖LucasSequence.fibConst s t‖) {x : ℂ} (hx : x ≠ 0) :
    stDeriv s t (fun r ↦ ∑' k : ℕ,
        (partialTheta ((1 - LucasSequence.fibRatio s t) * LucasSequence.fibRatio s t ^ k * r)
          (LucasSequence.fibConst s t)⁻¹ - 1)) x =
      partialTheta ((1 - LucasSequence.fibRatio s t) * x) (LucasSequence.fibConst s t)⁻¹ := by
  set q := LucasSequence.fibRatio s t
  set φ := LucasSequence.fibConst s t
  have hqφ : ‖q‖ < ‖φ‖ := lt_trans hq hφ1
  have h1 := summable_partialTheta_sub_one hq hφ1 (φ * x)
  have h2 := summable_partialTheta_sub_one hq hφ1 (LucasSequence.fibConstConj s t * x)
  rw [stDeriv_tsum hφ _ hx h1 h2]
  let B : ℕ → ℂ := fun k ↦ q ^ k * partialTheta ((1 - q) * q ^ k * x) φ⁻¹
  have hsumB : Summable B := by
    have hq_norm : Summable fun k : ℕ ↦ ‖q ^ k‖ := by
      simpa [norm_pow] using summable_geometric_of_lt_one (norm_nonneg q) hq
    have hsp := summable_norm_stPantograph_term hφ hdisc hq hφ1 hqφ 1 (-q) x
    set M := ∑' n : ℕ, ‖stDeformedPow 1 (-q) q n * x ^ n / stFact s t n‖
    refine Summable.of_norm_bounded (hq_norm.mul_left M) fun k ↦ ?_
    change ‖q ^ k * partialTheta ((1 - q) * q ^ k * x) φ⁻¹‖ ≤ M * ‖q ^ k‖
    have harg : (1 - q) * q ^ k * x = (1 - q) * (q ^ k * x) := by ring
    rw [norm_mul, harg, ← stPantograph_one_neg_q hφ hdisc hq (q ^ k * x), mul_comm M]
    exact mul_le_mul_of_nonneg_left (norm_stPantograph_scale_le hsp hq.le k) (norm_nonneg _)
  have hterm : ∀ k : ℕ,
      stDeriv s t (fun r ↦ partialTheta ((1 - q) * q ^ k * r) φ⁻¹ - 1) x =
        B k - B (k + 1) := by
    intro k
    have hfun : (fun r ↦ partialTheta ((1 - q) * q ^ k * r) φ⁻¹ - 1) =
        fun r ↦ stPantograph s t 1 (-q) (q ^ k * r) q - 1 := by
      ext r
      have harg : (1 - q) * q ^ k * r = (1 - q) * (q ^ k * r) := by ring
      rw [harg, stPantograph_one_neg_q hφ hdisc hq (q ^ k * r)]
    rw [hfun, stDeriv_sub hφ _ _ hx, stDeriv_const, sub_zero,
      stDeriv_stPantograph_mul_left hφ hdisc hq hφ1 hqφ (q ^ k) hx,
      stPantograph_one_neg_q hφ hdisc hq, stPantograph_one_neg_q hφ hdisc hq]
    dsimp only [B]
    have h1arg : (1 - q) * (q ^ k * x) = (1 - q) * q ^ k * x := by ring
    have h2arg : (1 - q) * (q * (q ^ k * x)) = (1 - q) * q ^ (k + 1) * x := by
      rw [pow_succ]; ring
    rw [h1arg, h2arg, pow_succ]
    ring
  simp_rw [hterm]
  have hsumB1 : Summable fun k : ℕ ↦ B (k + 1) := (summable_nat_add_iff 1).mpr hsumB
  rw [hsumB.tsum_sub hsumB1, hsumB.tsum_eq_zero_add, add_sub_cancel_right]
  simp [B]

/-- Indefinite $(s,t)$-integral formulation for the partial theta function. -/
theorem isIndefiniteSTIntegral_partialTheta {s t : ℂ} (hφ : LucasSequence.fibConst s t ≠ 0)
    (hdisc : s ^ 2 + 4 * t ≠ 0) (hq : ‖LucasSequence.fibRatio s t‖ < 1)
    (hφ1 : 1 < ‖LucasSequence.fibConst s t‖) :
    IsIndefiniteSTIntegral s t
      (fun r ↦ partialTheta ((1 - LucasSequence.fibRatio s t) * r) (LucasSequence.fibConst s t)⁻¹)
      (fun r ↦ ∑' k : ℕ,
        (partialTheta ((1 - LucasSequence.fibRatio s t) * LucasSequence.fibRatio s t ^ k * r)
          (LucasSequence.fibConst s t)⁻¹ - 1))
      {x : ℂ | x ≠ 0} := by
  rw [isIndefiniteSTIntegral_def]
  exact fun _ hx ↦ stDeriv_partialTheta_antideriv hφ hdisc hq hφ1 hx

/-- Definite $(s,t)$-integral of the partial theta function from $0$ to $x$:
$\int_0^x \Theta_0((1 - q) r, \varphi_{s,t}^{-1})\,d_{s,t}r =
\sum_{k=0}^\infty (\Theta_0((1 - q) q^k x, \varphi_{s,t}^{-1}) - 1)$. -/
theorem stIntegralFromZero_partialTheta {s t : ℂ} (hφ1 : 1 < ‖LucasSequence.fibConst s t‖)
    (x : ℂ) :
    stIntegralFromZero s t
        (fun r ↦ partialTheta ((1 - LucasSequence.fibRatio s t) * r)
          (LucasSequence.fibConst s t)⁻¹) x =
      ∑' k : ℕ,
        (partialTheta ((1 - LucasSequence.fibRatio s t) * LucasSequence.fibRatio s t ^ k * x)
          (LucasSequence.fibConst s t)⁻¹ - 1) := by
  have hy : ‖(LucasSequence.fibConst s t)⁻¹‖ < 1 := by
    rw [norm_inv]
    exact inv_lt_one_of_one_lt₀ hφ1
  rw [stIntegralFromZero_def, QCalculus.jacksonIntegral_def, ← tsum_mul_left]
  refine tsum_congr fun k ↦ ?_
  rw [partialTheta_sub_one _ hy]
  have harg : (LucasSequence.fibConst s t)⁻¹ *
      ((1 - LucasSequence.fibRatio s t) * LucasSequence.fibRatio s t ^ k * x) =
      (1 - LucasSequence.fibRatio s t) *
        (x * LucasSequence.fibRatio s t ^ k / LucasSequence.fibConst s t) := by
    rw [div_eq_inv_mul]
    ring
  rw [harg]
  ring

/-! ### Repaired $q$-series representations and counterexamples for Section 2.5 displays -/

/-- Counterexample to `main.tex:369`, which states
$(a \oplus b)_{1,u}^n = a^{\binom{n}{2}} (b / a; u)_n$ (instead of the true identity
`stDeformedPow_eq_pow_mul_qPochhammer`, $a^n (-b / a; u)_n$): at $a = 1$, $b = 1$, $u = 1/2$,
$n = 1$, the left-hand side is $2$ while the right-hand side is $0$. -/
theorem stDeformedPow_literal_eq369_counterexample :
    stDeformedPow 1 1 (1 / 2) 1 ≠
      (1 : ℂ) ^ ((1 : ℕ).choose 2) * TauCeti.qPochhammer (1 / 1) (1 / 2) 1 := by
  rw [stDeformedPow_one, div_self one_ne_zero, TauCeti.qPochhammer_one]
  norm_num

/-- Repaired $q$-series representation of the $(s,t)$-pantograph function (`main.tex:370–372`):
for $a \ne 0$, $\varphi_{s,t} \ne 0$, $s^2 + 4 t \ne 0$, and $q = \varphi'_{s,t} / \varphi_{s,t}$,
$\mathrm{E}_{s,t}(a, b; x, u) = \sum_{n=0}^\infty \varphi_{s,t}^{-\binom{n}{2}}
\frac{(-b / a; u)_n}{(q; q)_n} ((1 - q) a x)^n$. -/
theorem stPantograph_eq_qSeries {s t a : ℂ} (ha : a ≠ 0) (hφ : LucasSequence.fibConst s t ≠ 0)
    (hdisc : s ^ 2 + 4 * t ≠ 0) (b x u : ℂ) :
    stPantograph s t a b x u =
      ∑' n : ℕ, (LucasSequence.fibConst s t)⁻¹ ^ (n.choose 2) *
        (TauCeti.qPochhammer (-b / a) u n /
          TauCeti.qPochhammer (LucasSequence.fibRatio s t) (LucasSequence.fibRatio s t) n) *
        ((1 - LucasSequence.fibRatio s t) * (a * x)) ^ n := by
  rw [stPantograph_def]
  refine tsum_congr fun n ↦ ?_
  rw [stDeformedPow_eq_pow_mul_qPochhammer ha b u n,
    stFact_eq_pow_mul_qPochhammer_div hφ hdisc n, inv_pow, mul_pow, mul_pow]
  have h1q : 1 - LucasSequence.fibRatio s t ≠ 0 :=
    sub_ne_zero.mpr (LucasSequence.fibRatio_ne_one hφ hdisc).symm
  field_simp [hφ, h1q]

/-- Repaired specialization (`main.tex:380–383`):
$\mathrm{E}_{s,t}(\varphi_{s,t}, -b; -x, q) =
\sum_{n=0}^\infty \varphi_{s,t}^n \varphi_{s,t}^{-\binom{n}{2}}
\frac{(b / \varphi_{s,t}; q)_n}{(q; q)_n} (-(1 - q) x)^n$. -/
theorem stPantograph_fibConst_neg {s t : ℂ} (hφ : LucasSequence.fibConst s t ≠ 0)
    (hdisc : s ^ 2 + 4 * t ≠ 0) (b x : ℂ) :
    stPantograph s t (LucasSequence.fibConst s t) (-b) (-x) (LucasSequence.fibRatio s t) =
      ∑' n : ℕ, LucasSequence.fibConst s t ^ n *
        (LucasSequence.fibConst s t)⁻¹ ^ (n.choose 2) *
        (TauCeti.qPochhammer (b / LucasSequence.fibConst s t) (LucasSequence.fibRatio s t) n /
          TauCeti.qPochhammer (LucasSequence.fibRatio s t) (LucasSequence.fibRatio s t) n) *
        (-(1 - LucasSequence.fibRatio s t) * x) ^ n := by
  rw [stPantograph_eq_qSeries hφ hφ hdisc (-b) (-x) (LucasSequence.fibRatio s t)]
  refine tsum_congr fun n ↦ ?_
  rw [neg_neg, show (1 - LucasSequence.fibRatio s t) * (LucasSequence.fibConst s t * -x) =
    LucasSequence.fibConst s t * (-(1 - LucasSequence.fibRatio s t) * x) by ring, mul_pow]
  ring

/-- Repaired specialization (`main.tex:395–397`):
$\mathrm{E}_{s,t}(\varphi'_{s,t}, -b; -x, q) =
\sum_{n=0}^\infty (-1)^n \varphi'_{s,t}{}^n \varphi_{s,t}^{-\binom{n}{2}}
\frac{(b / \varphi'_{s,t}; q)_n}{(q; q)_n} (1 - q)^n x^n$. -/
theorem stPantograph_fibConstConj_neg {s t : ℂ} (hφ : LucasSequence.fibConst s t ≠ 0)
    (hφ' : LucasSequence.fibConstConj s t ≠ 0) (hdisc : s ^ 2 + 4 * t ≠ 0) (b x : ℂ) :
    stPantograph s t (LucasSequence.fibConstConj s t) (-b) (-x) (LucasSequence.fibRatio s t) =
      ∑' n : ℕ, (-1 : ℂ) ^ n * LucasSequence.fibConstConj s t ^ n *
        (LucasSequence.fibConst s t)⁻¹ ^ (n.choose 2) *
        (TauCeti.qPochhammer (b / LucasSequence.fibConstConj s t)
            (LucasSequence.fibRatio s t) n /
          TauCeti.qPochhammer (LucasSequence.fibRatio s t) (LucasSequence.fibRatio s t) n) *
        (1 - LucasSequence.fibRatio s t) ^ n * x ^ n := by
  rw [stPantograph_eq_qSeries hφ' hφ hdisc (-b) (-x) (LucasSequence.fibRatio s t)]
  refine tsum_congr fun n ↦ ?_
  rw [neg_neg, show (1 - LucasSequence.fibRatio s t) * (LucasSequence.fibConstConj s t * -x) =
    (-1 : ℂ) * LucasSequence.fibConstConj s t * (1 - LucasSequence.fibRatio s t) * x by ring,
    mul_pow, mul_pow, mul_pow]
  ring

/-- Repaired specialization (`main.tex:399–401`):
$\mathrm{E}_{s,t}(\varphi'_{s,t}, -\varphi'_{s,t} q; -x, q) =
\sum_{n=0}^\infty (-1)^n \varphi'_{s,t}{}^n \varphi_{s,t}^{-\binom{n}{2}} (1 - q)^n x^n =
\Theta_0(-(1 - q) \varphi'_{s,t} x, \varphi_{s,t}^{-1})$. -/
theorem stPantograph_fibConstConj_neg_q {s t : ℂ} (hφ : LucasSequence.fibConst s t ≠ 0)
    (hφ' : LucasSequence.fibConstConj s t ≠ 0) (hdisc : s ^ 2 + 4 * t ≠ 0)
    (hq : ‖LucasSequence.fibRatio s t‖ < 1) (x : ℂ) :
    stPantograph s t (LucasSequence.fibConstConj s t)
        (-(LucasSequence.fibConstConj s t * LucasSequence.fibRatio s t)) (-x)
        (LucasSequence.fibRatio s t) =
      partialTheta (-(1 - LucasSequence.fibRatio s t) * LucasSequence.fibConstConj s t * x)
        (LucasSequence.fibConst s t)⁻¹ := by
  rw [stPantograph_fibConstConj_neg hφ hφ' hdisc _ x, partialTheta_def]
  refine tsum_congr fun n ↦ ?_
  have hpoch : TauCeti.qPochhammer (LucasSequence.fibRatio s t)
      (LucasSequence.fibRatio s t) n ≠ 0 :=
    QCalculus.qPochhammer_self_ne_zero_of_norm_lt_one hq n
  rw [mul_div_cancel_left₀ _ hφ', div_self hpoch, mul_one,
    show -(1 - LucasSequence.fibRatio s t) * LucasSequence.fibConstConj s t * x =
      (-1 : ℂ) * LucasSequence.fibConstConj s t * (1 - LucasSequence.fibRatio s t) * x by ring,
    mul_pow, mul_pow, mul_pow]
  ring

private theorem fibConst_3_neg2 : LucasSequence.fibConst 3 (-2) = 2 := by
  have h := LucasSequence.fibConst_real_eq (s := 3) (t := -2) (by norm_num)
  rw [show Real.sqrt ((3 : ℝ) ^ 2 + 4 * (-2)) = 1 by norm_num] at h
  norm_num at h; simpa using h

private theorem fibConstConj_3_neg2 : LucasSequence.fibConstConj 3 (-2) = 1 := by
  have h := LucasSequence.fibConstConj_real_eq (s := 3) (t := -2) (by norm_num)
  rw [show Real.sqrt ((3 : ℝ) ^ 2 + 4 * (-2)) = 1 by norm_num] at h
  norm_num at h; simpa using h

private theorem fibRatio_3_neg2 : LucasSequence.fibRatio 3 (-2) = 1 / 2 := by
  rw [LucasSequence.fibRatio_def, fibConst_3_neg2, fibConstConj_3_neg2]

private theorem fibConst_5_neg6 : LucasSequence.fibConst 5 (-6) = 3 := by
  have h := LucasSequence.fibConst_real_eq (s := 5) (t := -6) (by norm_num)
  rw [show Real.sqrt ((5 : ℝ) ^ 2 + 4 * (-6)) = 1 by norm_num] at h
  norm_num at h; simpa using h

private theorem fibConstConj_5_neg6 : LucasSequence.fibConstConj 5 (-6) = 2 := by
  have h := LucasSequence.fibConstConj_real_eq (s := 5) (t := -6) (by norm_num)
  rw [show Real.sqrt ((5 : ℝ) ^ 2 + 4 * (-6)) = 1 by norm_num] at h
  norm_num at h; simpa using h

private theorem fibRatio_5_neg6 : LucasSequence.fibRatio 5 (-6) = 2 / 3 := by
  rw [LucasSequence.fibRatio_def, fibConst_5_neg6, fibConstConj_5_neg6]

/-- Counterexample to the literal $q$-series display `main.tex:370–372`: at $(s, t) = (3, -2)$,
$a = 1$, $b = -1$, $u = 1/2$, $x = 1$, $\mathrm{E}_{3,-2}(1, -1; 1, 1/2) = 1$, whereas the
literal right-hand side has nonneg terms summing to at least $3$. -/
theorem stPantograph_eq_qSeries_literal_counterexample :
    stPantograph 3 (-2) 1 (-1) 1 (1 / 2) ≠
      ∑' n : ℕ, (1 / LucasSequence.fibConst 3 (-2)) ^ (n.choose 2) *
        (TauCeti.qPochhammer ((-1 : ℂ) / 1) (1 / 2) n /
          TauCeti.qPochhammer (LucasSequence.fibRatio 3 (-2))
            (LucasSequence.fibRatio 3 (-2)) n) *
        ((1 - LucasSequence.fibRatio 3 (-2)) * 1) ^ n := by
  rw [stPantograph_self_neg, fibConst_3_neg2, fibRatio_3_neg2]
  let fR : ℕ → ℝ := fun n ↦ (1 / 2 : ℝ) ^ (n.choose 2) *
    (TauCeti.qPochhammer (-1 : ℝ) (1 / 2) n / TauCeti.qPochhammer (1 / 2 : ℝ) (1 / 2) n) *
    (1 / 2 : ℝ) ^ n
  have hcast : ∀ n : ℕ,
      (1 / (2 : ℂ)) ^ (n.choose 2) *
        (TauCeti.qPochhammer ((-1 : ℂ) / 1) (1 / 2) n /
          TauCeti.qPochhammer (1 / 2 : ℂ) (1 / 2) n) * ((1 - (1 / 2 : ℂ)) * 1) ^ n =
      (fR n : ℂ) := fun n ↦ by
    have hp1 : TauCeti.qPochhammer ((-1 : ℂ) / 1) (1 / 2) n =
        ((TauCeti.qPochhammer (-1 : ℝ) (1 / 2 : ℝ) n : ℝ) : ℂ) := by
      simp only [TauCeti.qPochhammer_def]; push_cast; norm_num
    have hp2 : TauCeti.qPochhammer (1 / 2 : ℂ) (1 / 2) n =
        ((TauCeti.qPochhammer (1 / 2 : ℝ) (1 / 2 : ℝ) n : ℝ) : ℂ) := by
      simp only [TauCeti.qPochhammer_def]; push_cast; norm_num
    simp only [fR, hp1, hp2]; push_cast; norm_num
  have hfR_nn : ∀ n, 0 ≤ fR n := fun n ↦ by
    have hp1 : 0 ≤ TauCeti.qPochhammer (-1 : ℝ) (1 / 2) n := by
      rw [TauCeti.qPochhammer_def]
      exact Finset.prod_nonneg fun k _ ↦ by
        have : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ k := by positivity
        linarith
    have hp2 : 0 ≤ TauCeti.qPochhammer (1 / 2 : ℝ) (1 / 2) n := by
      rw [TauCeti.qPochhammer_def]
      exact Finset.prod_nonneg fun k _ ↦ by
        have : (1 / 2 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
        linarith
    simp only [fR]; positivity
  have hfR_sum : Summable fR := by
    have hqb := QCalculus.summable_norm_qBinomial_term (-1 : ℝ)
      (by norm_num : ‖(1 / 2 : ℝ)‖ < 1) (by norm_num : ‖(1 / 2 : ℝ)‖ < 1)
    refine Summable.of_nonneg_of_le hfR_nn (fun n ↦ ?_) hqb
    have hle1 : (1 / 2 : ℝ) ^ (n.choose 2) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have hnn : 0 ≤ TauCeti.qPochhammer (-1 : ℝ) (1 / 2) n /
        TauCeti.qPochhammer (1 / 2 : ℝ) (1 / 2) n * (1 / 2 : ℝ) ^ n := by
      have hp1 : 0 ≤ TauCeti.qPochhammer (-1 : ℝ) (1 / 2) n := by
        rw [TauCeti.qPochhammer_def]
        exact Finset.prod_nonneg fun k _ ↦ by
          have : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ k := by positivity
          linarith
      have hp2 : 0 ≤ TauCeti.qPochhammer (1 / 2 : ℝ) (1 / 2) n := by
        rw [TauCeti.qPochhammer_def]
        exact Finset.prod_nonneg fun k _ ↦ by
          have : (1 / 2 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
          linarith
      positivity
    rw [Real.norm_of_nonneg hnn]
    simpa only [fR, mul_assoc] using mul_le_of_le_one_left hnn hle1
  have hge3 : (3 : ℝ) ≤ ∑' n : ℕ, fR n := by
    have hfin := hfR_sum.sum_le_tsum (Finset.range 2) fun n _ ↦ hfR_nn n
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, fR,
      TauCeti.qPochhammer_zero, TauCeti.qPochhammer_one] at hfin
    norm_num at hfin; linarith
  simp_rw [hcast, ← Complex.ofReal_tsum]
  intro heq
  have hre := Complex.ofReal_injective (show ((1 : ℝ) : ℂ) = ((∑' n : ℕ, fR n : ℝ) : ℂ) by
    simpa using heq)
  linarith

/-- Counterexample to the literal special value `main.tex:380–383`: at $(s, t) = (3, -2)$,
$b = 0$, $x = 1/2$, $\mathrm{E}_{3,-2}(\varphi_{3,-2}, 0; -1/2, q) < 1$ while the literal
right-hand side $((0; q)_\infty / ((1 - q) x; q)_\infty) \ge 3/2 > 1$. -/
theorem stPantograph_fibConst_neg_literal_counterexample :
    stPantograph 3 (-2) (LucasSequence.fibConst 3 (-2)) 0 (-(1 / 2 : ℂ))
        (LucasSequence.fibRatio 3 (-2)) ≠
      TauCeti.qPochhammerInf
          ((0 / LucasSequence.fibConst 3 (-2)) * (1 - LucasSequence.fibRatio 3 (-2)) * (1 / 2))
          (LucasSequence.fibRatio 3 (-2)) /
        TauCeti.qPochhammerInf ((1 - LucasSequence.fibRatio 3 (-2)) * (1 / 2))
          (LucasSequence.fibRatio 3 (-2)) := by
  have hφ : LucasSequence.fibConst 3 (-2) ≠ 0 := by rw [fibConst_3_neg2]; norm_num
  have hdisc : (3 : ℂ) ^ 2 + 4 * (-2) ≠ 0 := by norm_num
  have hq : ‖LucasSequence.fibRatio 3 (-2)‖ < 1 := by rw [fibRatio_3_neg2]; norm_num
  have hφ1 : 1 < ‖LucasSequence.fibConst 3 (-2)‖ := by rw [fibConst_3_neg2]; norm_num
  have hfact_real : ∀ n : ℕ,
      stFact 3 (-2) n = ((∏ k ∈ Finset.Icc 1 n, ((2 : ℝ) ^ k - 1) : ℝ) : ℂ) :=
    fun n ↦ by
      rw [stFact_def, LucasSequence.fibFactorial_def]; push_cast
      refine Finset.prod_congr rfl fun k _ ↦ ?_
      have h := stNum_eq_binet hdisc k
      rw [stNum_def, fibConst_3_neg2, fibConstConj_3_neg2] at h; norm_num at h ⊢; exact h
  let aL : ℕ → ℝ := fun n ↦ (-1 : ℝ) ^ n / ∏ k ∈ Finset.Icc 1 n, ((2 : ℝ) ^ k - 1)
  have hL_eq : stPantograph 3 (-2) (LucasSequence.fibConst 3 (-2)) 0 (-(1 / 2 : ℂ))
      (LucasSequence.fibRatio 3 (-2)) = ((∑' n : ℕ, aL n : ℝ) : ℂ) := by
    rw [stPantograph_zero_right, stExp_def, Complex.ofReal_tsum]
    refine tsum_congr fun n ↦ ?_
    rw [fibConst_3_neg2, hfact_real n]; simp only [aL]; push_cast; norm_num
  have hL_sum : Summable aL := by
    have hu : ‖LucasSequence.fibRatio 3 (-2)‖ < ‖LucasSequence.fibConst 3 (-2)‖ := by
      rw [fibRatio_3_neg2, fibConst_3_neg2]; norm_num
    have hs := summable_stPantograph_term hφ hdisc hq hφ1 hu
      (LucasSequence.fibConst 3 (-2)) 0 (-(1 / 2 : ℂ))
    refine (Complex.reCLM.summable hs).congr fun n ↦ ?_
    rw [stDeformedPow_eq_qAddPow, QCalculus.qAddPow_zero_right, fibConst_3_neg2, hfact_real n,
      show (2 : ℂ) ^ n * (-(1 / 2 : ℂ)) ^ n = (-1 : ℂ) ^ n by rw [← mul_pow]; norm_num]
    have hcast : (-1 : ℂ) ^ n / ((∏ k ∈ Finset.Icc 1 n, ((2 : ℝ) ^ k - 1) : ℝ) : ℂ) =
        ((aL n : ℝ) : ℂ) := by simp only [aL]; push_cast; rfl
    rw [hcast, Complex.reCLM_apply, Complex.ofReal_re]
  have hL_lt_one : ∑' n : ℕ, aL n < 1 := by
    rw [← hL_sum.sum_add_tsum_nat_add 2]
    have hhead : ∑ n ∈ Finset.range 2, aL n = 0 := by
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, aL,
        Finset.Icc_self, Finset.prod_singleton]; norm_num
    have htail_le : ∑' n : ℕ, aL (n + 2) ≤ (1 / 2 : ℝ) := by
      have hdom : Summable fun n : ℕ ↦ (1 / 3 : ℝ) * (1 / 3 : ℝ) ^ n :=
        (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
      have hbd : ∀ n : ℕ, aL (n + 2) ≤ (1 / 3 : ℝ) * (1 / 3 : ℝ) ^ n := fun n ↦ by
        have hprod_ge : (3 : ℝ) ^ (n + 1) ≤ ∏ k ∈ Finset.Icc 1 (n + 2), ((2 : ℝ) ^ k - 1) := by
          induction n with
          | zero =>
            rw [show Finset.Icc 1 2 = {1, 2} by decide, Finset.prod_pair (by decide)]; norm_num
          | succ m ih =>
            rw [Finset.prod_Icc_succ_top (by omega), pow_succ]
            have hge3 : (3 : ℝ) ≤ (2 : ℝ) ^ (m + 3) - 1 := by
              have : (2 : ℝ) ^ 2 ≤ (2 : ℝ) ^ (m + 3) :=
                pow_le_pow_right₀ (by norm_num) (by omega)
              linarith
            exact mul_le_mul ih hge3 (by norm_num) (le_trans (by positivity) ih)
        have hpos : (0 : ℝ) < ∏ k ∈ Finset.Icc 1 (n + 2), ((2 : ℝ) ^ k - 1) :=
          lt_of_lt_of_le (by positivity) hprod_ge
        calc aL (n + 2)
            ≤ 1 / ∏ k ∈ Finset.Icc 1 (n + 2), ((2 : ℝ) ^ k - 1) := by
              simp only [aL]; apply div_le_div_of_nonneg_right _ hpos.le
              rcases neg_one_pow_eq_or ℝ (n + 2) with h | h <;> linarith
          _ ≤ 1 / (3 : ℝ) ^ (n + 1) := one_div_le_one_div_of_le (by positivity) hprod_ge
          _ = (1 / 3 : ℝ) * (1 / 3 : ℝ) ^ n := by rw [pow_succ', one_div_pow]; ring
      calc ∑' n : ℕ, aL (n + 2)
          ≤ ∑' n : ℕ, (1 / 3 : ℝ) * (1 / 3 : ℝ) ^ n :=
            ((summable_nat_add_iff 2).mpr hL_sum).tsum_le_tsum hbd hdom
        _ = (1 / 3 : ℝ) * (1 - 1 / 3 : ℝ)⁻¹ := by
            rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
        _ = 1 / 2 := by norm_num
    linarith
  have hR_eq : TauCeti.qPochhammerInf
        ((0 / LucasSequence.fibConst 3 (-2)) * (1 - LucasSequence.fibRatio 3 (-2)) * (1 / 2))
        (LucasSequence.fibRatio 3 (-2)) /
      TauCeti.qPochhammerInf ((1 - LucasSequence.fibRatio 3 (-2)) * (1 / 2))
        (LucasSequence.fibRatio 3 (-2)) =
      ((∑' n : ℕ, (1 / 4 : ℝ) ^ n / TauCeti.qPochhammer (1 / 2 : ℝ) (1 / 2) n : ℝ) : ℂ) := by
    rw [fibRatio_3_neg2, zero_div, zero_mul, zero_mul, TauCeti.qPochhammerInf_zero_left,
      show (1 - (1 / 2 : ℂ)) * (1 / 2 : ℂ) = 1 / 4 by norm_num,
      ← QCalculus.tsum_inv_qPochhammer_mul_pow (by norm_num : ‖(1 / 2 : ℂ)‖ < 1)
        (by norm_num : ‖(1 / 4 : ℂ)‖ < 1), Complex.ofReal_tsum]
    refine tsum_congr fun n ↦ ?_
    have hp : TauCeti.qPochhammer (1 / 2 : ℂ) (1 / 2) n =
        ((TauCeti.qPochhammer (1 / 2 : ℝ) (1 / 2 : ℝ) n : ℝ) : ℂ) := by
      simp only [TauCeti.qPochhammer_def]; push_cast; norm_num
    rw [hp]; push_cast; rfl
  have hR_ge : (3 / 2 : ℝ) ≤
      ∑' n : ℕ, (1 / 4 : ℝ) ^ n / TauCeti.qPochhammer (1 / 2 : ℝ) (1 / 2) n := by
    have hs : Summable fun n : ℕ ↦ (1 / 4 : ℝ) ^ n / TauCeti.qPochhammer (1 / 2 : ℝ) (1 / 2) n :=
      (QCalculus.hasSum_inv_qPochhammer_mul_pow (by norm_num : ‖(1 / 2 : ℝ)‖ < 1)
        (by norm_num : ‖(1 / 4 : ℝ)‖ < 1)).summable
    have hnn : ∀ n, 0 ≤ (1 / 4 : ℝ) ^ n / TauCeti.qPochhammer (1 / 2 : ℝ) (1 / 2) n := fun n ↦ by
      have hp : 0 ≤ TauCeti.qPochhammer (1 / 2 : ℝ) (1 / 2) n := by
        rw [TauCeti.qPochhammer_def]
        exact Finset.prod_nonneg fun k _ ↦ by
          have : (1 / 2 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num); linarith
      positivity
    have hfin := hs.sum_le_tsum (Finset.range 2) fun n _ ↦ hnn n
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
      TauCeti.qPochhammer_zero, TauCeti.qPochhammer_one] at hfin
    norm_num at hfin; linarith
  rw [hL_eq, hR_eq]
  intro heq
  linarith [Complex.ofReal_injective heq]

/-- Counterexample to the literal displays `main.tex:395–397` (at $b = \varphi'_{s,t} q$) and
`main.tex:399–401`: at $(s, t) = (5, -6)$ ($\varphi_{5,-6} = 3$, $\varphi'_{5,-6} = 2$,
$q = 2/3$) and $x = -1/10$, the true value
$\mathrm{E}_{5,-6}(2, -4/3; 1/10, 2/3) = \Theta_0(1/15, 1/3) \ge 1 + 1/15$, whereas the literal
series $\sum_{n=0}^\infty (-1)^n (2/3)^{\binom{n}{2}} (1/3)^n (-1/10)^n < 1 + 1/15$. -/
theorem stPantograph_fibConstConj_neg_literal_counterexample :
    stPantograph 5 (-6) (LucasSequence.fibConstConj 5 (-6))
        (-(LucasSequence.fibConstConj 5 (-6) * LucasSequence.fibRatio 5 (-6)))
        (-(-1 / 10 : ℂ)) (LucasSequence.fibRatio 5 (-6)) ≠
      ∑' n : ℕ, (-1 : ℂ) ^ n * LucasSequence.fibRatio 5 (-6) ^ (n.choose 2) *
        (1 - LucasSequence.fibRatio 5 (-6)) ^ n * (-1 / 10 : ℂ) ^ n := by
  have hφ : LucasSequence.fibConst 5 (-6) ≠ 0 := by rw [fibConst_5_neg6]; norm_num
  have hφ' : LucasSequence.fibConstConj 5 (-6) ≠ 0 := by rw [fibConstConj_5_neg6]; norm_num
  have hdisc : (5 : ℂ) ^ 2 + 4 * (-6) ≠ 0 := by norm_num
  have hq : ‖LucasSequence.fibRatio 5 (-6)‖ < 1 := by rw [fibRatio_5_neg6]; norm_num
  rw [stPantograph_fibConstConj_neg_q hφ hφ' hdisc hq, partialTheta_def,
    fibConst_5_neg6, fibConstConj_5_neg6, fibRatio_5_neg6]
  have hL : (∑' n : ℕ, (3 : ℂ)⁻¹ ^ (n.choose 2) *
        (-(1 - (2 / 3 : ℂ)) * 2 * (-1 / 10 : ℂ)) ^ n) =
      ((∑' n : ℕ, (1 / 3 : ℝ) ^ (n.choose 2) * (1 / 15 : ℝ) ^ n : ℝ) : ℂ) := by
    rw [Complex.ofReal_tsum]; refine tsum_congr fun n ↦ ?_; push_cast; norm_num
  have hR : (∑' n : ℕ, (-1 : ℂ) ^ n * (2 / 3 : ℂ) ^ (n.choose 2) *
        (1 - (2 / 3 : ℂ)) ^ n * (-1 / 10 : ℂ) ^ n) =
      ((∑' n : ℕ, (2 / 3 : ℝ) ^ (n.choose 2) * (1 / 30 : ℝ) ^ n : ℝ) : ℂ) := by
    rw [Complex.ofReal_tsum]; refine tsum_congr fun n ↦ ?_
    have hmul : (-1 : ℂ) ^ n * (2 / 3 : ℂ) ^ (n.choose 2) * (1 - (2 / 3 : ℂ)) ^ n *
        (-1 / 10 : ℂ) ^ n = (2 / 3 : ℂ) ^ (n.choose 2) *
        (((-1 : ℂ) * (1 - 2 / 3) * (-1 / 10)) ^ n) := by
      rw [mul_pow, mul_pow]; ring
    rw [hmul]; push_cast; norm_num
  rw [hL, hR]
  have hsL : Summable fun n : ℕ ↦ (1 / 3 : ℝ) ^ (n.choose 2) * (1 / 15 : ℝ) ^ n :=
    Summable.of_nonneg_of_le (fun _ ↦ by positivity)
      (fun n ↦ mul_le_of_le_one_left (by positivity) (pow_le_one₀ (by norm_num) (by norm_num)))
      (summable_geometric_of_lt_one (by norm_num) (by norm_num))
  have hsR : Summable fun n : ℕ ↦ (2 / 3 : ℝ) ^ (n.choose 2) * (1 / 30 : ℝ) ^ n :=
    Summable.of_nonneg_of_le (fun _ ↦ by positivity)
      (fun n ↦ mul_le_of_le_one_left (by positivity) (pow_le_one₀ (by norm_num) (by norm_num)))
      (summable_geometric_of_lt_one (by norm_num) (by norm_num))
  have hL_ge : (1 : ℝ) + 1 / 15 ≤ ∑' n : ℕ, (1 / 3 : ℝ) ^ (n.choose 2) * (1 / 15 : ℝ) ^ n := by
    have hfin := hsL.sum_le_tsum (Finset.range 2) fun _ _ ↦ by positivity
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at hfin
    norm_num at hfin; linarith
  have hR_le : ∑' n : ℕ, (2 / 3 : ℝ) ^ (n.choose 2) * (1 / 30 : ℝ) ^ n ≤ (30 / 29 : ℝ) := by
    calc ∑' n : ℕ, (2 / 3 : ℝ) ^ (n.choose 2) * (1 / 30 : ℝ) ^ n
        ≤ ∑' n : ℕ, (1 / 30 : ℝ) ^ n :=
          hsR.tsum_le_tsum (fun n ↦ mul_le_of_le_one_left (by positivity)
            (pow_le_one₀ (by norm_num) (by norm_num)))
            (summable_geometric_of_lt_one (by norm_num) (by norm_num))
      _ = (1 - 1 / 30 : ℝ)⁻¹ := tsum_geometric_of_lt_one (by norm_num) (by norm_num)
      _ = 30 / 29 := by norm_num
  intro heq
  linarith [Complex.ofReal_injective heq]

end

end Papers.arxiv_2405_11332
