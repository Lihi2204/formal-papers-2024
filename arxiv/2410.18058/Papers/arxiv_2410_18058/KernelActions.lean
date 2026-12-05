module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ronald Orozco López, "On the Heine Binomial Operators", arXiv:2410.18058v1,
https://arxiv.org/abs/2410.18058v1. Original paper copyright (c) 2024 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2410_18058/README.md. -/

public import Papers.arxiv_2410_18058.Operators
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.Normed.Ring.InfiniteSum

/-!
# Actions of Heine Binomial Operators on $q$-Pochhammer Kernels (Theorems 2–5)

Formalizes under standard Lean axioms Theorems 2, 3 (repaired), 4, and 5 (repaired) together with
the associated Chen--Liu $q$-exponential operator evaluations
$\mathrm{T}(b D_q) = \lim_{n \to \infty} \mathrm{H}_n(b D_q)$ of Ronald Orozco López,
*On the Heine Binomial Operators*, `arXiv:2410.18058v1`.

## Main declarations

* `Papers.arxiv_2410_18058.norm_inv_qPochhammer_self_le`.
* `Papers.arxiv_2410_18058.heineBinomialOp_inv_qPochhammerInf`,
  `Papers.arxiv_2410_18058.chenExpOp_inv_qPochhammerInf`,
  `Papers.arxiv_2410_18058.tendsto_heineBinomialOp_inv_qPochhammerInf`.
* `Papers.arxiv_2410_18058.heineBinomialOp_qPochhammerInf_eq_tsum`,
  `Papers.arxiv_2410_18058.heineBinomialOp_qPochhammerInf_repaired`,
  `Papers.arxiv_2410_18058.chenExpOp_qPochhammerInf_repaired`,
  `Papers.arxiv_2410_18058.tendsto_heineBinomialOp_qPochhammerInf_repaired`.
* `Papers.arxiv_2410_18058.iterate_chenLiuDeriv_inv_qPochhammerInf_mul`,
  `Papers.arxiv_2410_18058.heineBinomialOp_inv_qPochhammerInf_mul`,
  `Papers.arxiv_2410_18058.chenExpOp_inv_qPochhammerInf_mul`,
  `Papers.arxiv_2410_18058.tendsto_heineBinomialOp_inv_qPochhammerInf_mul`.
* `Papers.arxiv_2410_18058.iterate_chenLiuDeriv_qPochhammerInf_div`,
  `Papers.arxiv_2410_18058.heineBinomialOp_qPochhammerInf_div_eq_tsum`,
  `Papers.arxiv_2410_18058.heineBinomialOp_qPochhammerInf_div_repaired`.

## Source correspondence

* `main.tex` (`arXiv:2410.18058v1`):
  - Lines 195–214 (`Theorem 2` and $\mathrm{T}(b D_q)$ limit):
    `heineBinomialOp_inv_qPochhammerInf`, `chenExpOp_inv_qPochhammerInf`,
    `tendsto_heineBinomialOp_inv_qPochhammerInf`.
  - Lines 216–251 (`Theorem 3`, repaired, and $\mathrm{T}(b D_q)$ limit):
    `heineBinomialOp_qPochhammerInf_eq_tsum`, `heineBinomialOp_qPochhammerInf_repaired`,
    `chenExpOp_qPochhammerInf_repaired`, `tendsto_heineBinomialOp_qPochhammerInf_repaired`.
  - Lines 253–308 (`Theorem 4` and $\mathrm{T}(a D_q)$ limit):
    `heineBinomialOp_inv_qPochhammerInf_mul`, `chenExpOp_inv_qPochhammerInf_mul`,
    `tendsto_heineBinomialOp_inv_qPochhammerInf_mul`.
  - Lines 310–337 (`Theorem 5`, repaired):
    `heineBinomialOp_qPochhammerInf_div_eq_tsum`, `heineBinomialOp_qPochhammerInf_div_repaired`.

## Formalization Notes

* Theorem 3 (`L222, L231, L236, L244–251`): the printed proof omits $(-1)^k q^{\binom{k}{2}}$ in
  $D_q^k\{(a t; q)_\infty\}$ and states ${}_2\phi_1(q^n, 0; -a x; q, a b)$ (`L222`) /
  ${}_2\phi_1(q^n, 0; a x; q, a b)$ (`L236`) and ${}_2\phi_1(0, 0; a x; q, a b)$ (`L244`); the
  repaired basic hypergeometric expressions are $(a x; q)_\infty {}_1\phi_1(q^n; a x; q, a b)$ and
  $(a x; q)_\infty {}_1\phi_1(0; a x; q, a b)$.
* Theorem 5 (`L312, L332`): `L312` prints $b^l$ in place of $d^l$, and `L332` omits the factor
  $(-1)^{l - m} q^{\binom{l - m}{2}}$ from $D_q^{l - m}\{(c t; q)_\infty\}(q^m x)$.
-/

public section

namespace Papers.arxiv_2410_18058

open QCalculus

/-! ### Reusable Norm and Summability Helpers -/

section Helpers

variable {𝕜 : Type*} [NormedField 𝕜]

/-- Uniform upper bound on $\lVert (q; q)_k^{-1} \rVert$ for $\lVert q \rVert < 1$ over any
complete normed field. -/
theorem norm_inv_qPochhammer_self_le [CompleteSpace 𝕜] {q : 𝕜} (hq : ‖q‖ < 1) (k : ℕ) :
    ‖(TauCeti.qPochhammer q q k)⁻¹‖ ≤
      2 * Real.exp (1 / (1 - ‖q‖)) / ‖TauCeti.qPochhammerInf q q‖ := by
  have hinf := TauCeti.qPochhammerInf_eq_qPochhammer_mul hq q k
  have hqq : TauCeti.qPochhammerInf q q ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq hq
  have hqk : TauCeti.qPochhammer q q k ≠ 0 := qPochhammer_self_ne_zero_of_norm_lt_one hq k
  have hinv : (TauCeti.qPochhammer q q k)⁻¹ =
      TauCeti.qPochhammerInf (q * q ^ k) q / TauCeti.qPochhammerInf q q := by
    rw [hinf]
    field_simp [hqk, right_ne_zero_of_mul (hinf ▸ hqq)]
  rw [hinv, norm_div]
  refine div_le_div_of_nonneg_right ?_ (norm_nonneg _)
  have hq_nn : 0 ≤ ‖q‖ := norm_nonneg q
  have hqp : ‖q * q ^ k‖ ≤ 1 := by
    rw [norm_mul, norm_pow]
    exact (mul_le_of_le_one_right (norm_nonneg q) (pow_le_one₀ (norm_nonneg q) hq.le)).trans hq.le
  have h1 : ‖1 - q * q ^ k‖ ≤ 2 := by
    calc
      ‖1 - q * q ^ k‖ ≤ ‖(1 : 𝕜)‖ + ‖q * q ^ k‖ := norm_sub_le (1 : 𝕜) (q * q ^ k)
      _ ≤ 1 + 1 := by rw [norm_one]; linarith
      _ = 2 := by norm_num
  have h2 : ‖q‖ * ‖q * q ^ k‖ / (1 - ‖q‖) ≤ 1 / (1 - ‖q‖) := by
    refine div_le_div_of_nonneg_right ?_ (sub_pos.mpr hq).le
    exact (mul_le_of_le_one_right (norm_nonneg q) hqp).trans hq.le
  exact (TauCeti.norm_qPochhammerInf_le hq (q * q ^ k)).trans
    (mul_le_mul h1 (Real.exp_le_exp.mpr h2) (Real.exp_nonneg _) (by norm_num))

private lemma norm_heineWeight_le [CompleteSpace 𝕜] {q : 𝕜} (hq : ‖q‖ < 1) (n k : ℕ) :
    ‖heineWeight q n k‖ ≤
      Real.exp (1 / (1 - ‖q‖)) *
        (2 * Real.exp (1 / (1 - ‖q‖)) / ‖TauCeti.qPochhammerInf q q‖) := by
  rw [heineWeight_eq_qPochhammer_div_of_norm_lt_one hq n k, div_eq_mul_inv, norm_mul]
  have hqn : ‖q ^ n‖ ≤ 1 := by
    rw [norm_pow]; exact pow_le_one₀ (norm_nonneg q) hq.le
  have hnum : ‖TauCeti.qPochhammer (q ^ n) q k‖ ≤ Real.exp (1 / (1 - ‖q‖)) :=
    (norm_qPochhammer_le_exp (q ^ n) hq k).trans
      (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right hqn (sub_pos.mpr hq).le))
  exact mul_le_mul hnum (norm_inv_qPochhammer_self_le hq k) (norm_nonneg _) (Real.exp_nonneg _)

private lemma norm_qPochhammerInf_mul_pow_le {q : 𝕜} (hq : ‖q‖ < 1) (a : 𝕜) (k : ℕ) :
    ‖TauCeti.qPochhammerInf (a * q ^ k) q‖ ≤
      (1 + ‖a‖) * Real.exp (‖a‖ / (1 - ‖q‖)) := by
  have hq_nn : 0 ≤ ‖q‖ := norm_nonneg q
  have haqk : ‖a * q ^ k‖ ≤ ‖a‖ := by
    rw [norm_mul, norm_pow]
    exact mul_le_of_le_one_right (norm_nonneg a) (pow_le_one₀ hq_nn hq.le)
  have h1 : ‖1 - a * q ^ k‖ ≤ 1 + ‖a‖ :=
    (norm_sub_le (1 : 𝕜) (a * q ^ k)).trans (by rw [norm_one]; linarith)
  have h2 : ‖q‖ * ‖a * q ^ k‖ / (1 - ‖q‖) ≤ ‖a‖ / (1 - ‖q‖) :=
    div_le_div_of_nonneg_right
      ((mul_le_of_le_one_left (norm_nonneg _) hq.le).trans haqk) (sub_pos.mpr hq).le
  exact (TauCeti.norm_qPochhammerInf_le hq (a * q ^ k)).trans
    (mul_le_mul h1 (Real.exp_le_exp.mpr h2) (Real.exp_nonneg _) (by positivity))

private lemma qPochhammerInf_mul_pow_eq_div [CompleteSpace 𝕜] {q a : 𝕜} (hq : ‖q‖ < 1)
    (ha : TauCeti.qPochhammerInf a q ≠ 0) (k : ℕ) :
    TauCeti.qPochhammerInf (a * q ^ k) q =
      TauCeti.qPochhammerInf a q / TauCeti.qPochhammer a q k := by
  have hfac := TauCeti.qPochhammerInf_eq_qPochhammer_mul hq a k
  have hne : TauCeti.qPochhammer a q k ≠ 0 := left_ne_zero_of_mul (hfac ▸ ha)
  exact (eq_div_iff hne).mpr (by rw [mul_comm, ← hfac])

private lemma summable_pow_choose_two_mul_pow {q : 𝕜} (hq : ‖q‖ < 1) (z : 𝕜) :
    Summable fun k : ℕ ↦ ‖q‖ ^ k.choose 2 * ‖z‖ ^ k := by
  have hlim : Filter.Tendsto (fun k : ℕ ↦ ‖q‖ ^ k * ‖z‖) Filter.atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg q) hq).mul_const ‖z‖
  refine summable_of_ratio_norm_eventually_le (r := 1 / 2) (by norm_num) ?_
  filter_upwards [hlim.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with k hk
  have hch : (k + 1).choose 2 = k.choose 2 + k := by
    rw [Nat.choose_succ_succ' k 1, Nat.choose_one_right, add_comm]
  have hnn : 0 ≤ ‖q‖ ^ k.choose 2 * ‖z‖ ^ k := by positivity
  have hnn1 : 0 ≤ ‖q‖ ^ (k + 1).choose 2 * ‖z‖ ^ (k + 1) := by positivity
  rw [Real.norm_of_nonneg hnn1, Real.norm_of_nonneg hnn, hch, pow_add, pow_succ]
  calc
    ‖q‖ ^ k.choose 2 * ‖q‖ ^ k * (‖z‖ ^ k * ‖z‖)
        = (‖q‖ ^ k * ‖z‖) * (‖q‖ ^ k.choose 2 * ‖z‖ ^ k) := by ring
    _ ≤ (1 / 2) * (‖q‖ ^ k.choose 2 * ‖z‖ ^ k) := mul_le_mul_of_nonneg_right hk.le hnn

private lemma summable_succ_mul_pow_real {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1) :
    Summable fun r : ℕ ↦ ((r : ℝ) + 1) * u ^ r := by
  by_cases hu_zero : u = 0
  · subst hu_zero
    refine summable_of_ne_finset_zero (s := {0}) fun r hr ↦ ?_
    rw [Finset.mem_singleton] at hr
    rw [zero_pow hr, mul_zero]
  · set s : ℝ := (1 + u) / 2
    have hs_lt : s < 1 := by dsimp [s]; linarith
    have hs_sub_pos : 0 < s - u := by dsimp [s]; linarith
    obtain ⟨N, hN⟩ := exists_nat_gt (u / (s - u))
    refine summable_of_ratio_norm_eventually_le hs_lt ?_
    filter_upwards [Filter.eventually_ge_atTop N] with r hr
    have hrN : u / (s - u) ≤ (r : ℝ) + 1 := by
      have hle : (N : ℝ) ≤ r := Nat.cast_le.mpr hr
      linarith
    have hkey : ((r : ℝ) + 2) * u ≤ s * ((r : ℝ) + 1) := by
      have hm := mul_le_mul_of_nonneg_right hrN hs_sub_pos.le
      rw [div_mul_cancel₀ _ hs_sub_pos.ne'] at hm
      linarith
    rw [Nat.cast_add, Nat.cast_one, show (r : ℝ) + 1 + 1 = (r : ℝ) + 2 by ring, pow_succ,
      Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
    calc
      ((r : ℝ) + 2) * (u ^ r * u) = (((r : ℝ) + 2) * u) * u ^ r := by ring
      _ ≤ (s * ((r : ℝ) + 1)) * u ^ r := mul_le_mul_of_nonneg_right hkey (pow_nonneg hu0 r)
      _ = s * (((r : ℝ) + 1) * u ^ r) := by ring

private lemma tendsto_qPochhammer_pow_one {q : 𝕜} (hq : ‖q‖ < 1) (k : ℕ) :
    Filter.Tendsto (fun n : ℕ ↦ TauCeti.qPochhammer (q ^ n) q k) Filter.atTop (nhds 1) := by
  have hq0 := tendsto_pow_atTop_nhds_zero_of_norm_lt_one hq
  have hprod := tendsto_finsetProd (Finset.range k) fun j _ ↦ by
    simpa using (tendsto_const_nhds (x := (1 : 𝕜))).sub (hq0.mul_const (q ^ j))
  rw [Finset.prod_const_one] at hprod
  simpa only [TauCeti.qPochhammer_def] using hprod

end Helpers

/-! ### Theorem 2: Action on $(a x; q)_\infty^{-1}$ and Limit $\mathrm{T}(b D_q)$ -/

section Theorem2

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]

/-- Action of $\mathrm{H}_n(b D_q)$ on $(a x; q)_\infty^{-1}$: for $\lVert q \rVert < 1$,
$\lVert a b \rVert < 1$, and $(a x; q)_\infty \ne 0$,
$\mathrm{H}_n(b D_q)\{(a x; q)_\infty^{-1}\} = \frac{(q^n a b; q)_\infty}{(a x, a b; q)_\infty}$,
with the defining operator series converging unconditionally. -/
theorem heineBinomialOp_inv_qPochhammerInf {q a b x : 𝕜} (hq : ‖q‖ < 1) (hab : ‖a * b‖ < 1)
    (hax : TauCeti.qPochhammerInf (a * x) q ≠ 0) (n : ℕ) :
    Summable (fun k : ℕ ↦
        heineWeight q n k * b ^ k *
          (chenLiuDeriv q)^[k] (fun t ↦ (TauCeti.qPochhammerInf (a * t) q)⁻¹) x) ∧
      heineBinomialOp q b n (fun t ↦ (TauCeti.qPochhammerInf (a * t) q)⁻¹) x =
        TauCeti.qPochhammerInf (q ^ n * a * b) q /
          (TauCeti.qPochhammerInf (a * x) q * TauCeti.qPochhammerInf (a * b) q) := by
  have hterm : ∀ k : ℕ,
      heineWeight q n k * b ^ k *
          (chenLiuDeriv q)^[k] (fun t ↦ (TauCeti.qPochhammerInf (a * t) q)⁻¹) x =
        (TauCeti.qPochhammer (q ^ n) q k / TauCeti.qPochhammer q q k * (a * b) ^ k) *
          (TauCeti.qPochhammerInf (a * x) q)⁻¹ := fun k ↦ by
    rw [heineWeight_eq_qPochhammer_div_of_norm_lt_one hq n k,
      iterate_chenLiuDeriv_inv_qPochhammerInf hq a k hax, mul_pow]
    ring
  have hsum : Summable fun k : ℕ ↦
      (TauCeti.qPochhammer (q ^ n) q k / TauCeti.qPochhammer q q k * (a * b) ^ k) *
        (TauCeti.qPochhammerInf (a * x) q)⁻¹ :=
    (summable_qBinomial_term (q ^ n) hq hab).mul_right _
  refine ⟨hsum.congr fun k ↦ (hterm k).symm, ?_⟩
  rw [heineBinomialOp_def]
  simp_rw [hterm]
  rw [tsum_mul_right, tsum_qBinomial (q ^ n) hq hab, ← mul_assoc (q ^ n) a b]
  ring

/-- Action of $\mathrm{T}(b D_q)$ on $(a x; q)_\infty^{-1}$: for $\lVert q \rVert < 1$,
$\lVert a b \rVert < 1$, and $(a x; q)_\infty \ne 0$,
$\mathrm{T}(b D_q)\{(a x; q)_\infty^{-1}\} = \frac{1}{(a x, a b; q)_\infty}$. -/
theorem chenExpOp_inv_qPochhammerInf {q a b x : 𝕜} (hq : ‖q‖ < 1) (hab : ‖a * b‖ < 1)
    (hax : TauCeti.qPochhammerInf (a * x) q ≠ 0) :
    Summable (fun k : ℕ ↦
        (b ^ k / TauCeti.qPochhammer q q k) *
          (chenLiuDeriv q)^[k] (fun t ↦ (TauCeti.qPochhammerInf (a * t) q)⁻¹) x) ∧
      chenExpOp q b (fun t ↦ (TauCeti.qPochhammerInf (a * t) q)⁻¹) x =
        1 / (TauCeti.qPochhammerInf (a * x) q * TauCeti.qPochhammerInf (a * b) q) := by
  have hterm : ∀ k : ℕ,
      (b ^ k / TauCeti.qPochhammer q q k) *
          (chenLiuDeriv q)^[k] (fun t ↦ (TauCeti.qPochhammerInf (a * t) q)⁻¹) x =
        ((a * b) ^ k / TauCeti.qPochhammer q q k) * (TauCeti.qPochhammerInf (a * x) q)⁻¹ :=
    fun k ↦ by
      rw [iterate_chenLiuDeriv_inv_qPochhammerInf hq a k hax, mul_pow]
      ring
  have hsum : Summable fun k : ℕ ↦
      ((a * b) ^ k / TauCeti.qPochhammer q q k) * (TauCeti.qPochhammerInf (a * x) q)⁻¹ := by
    have hqb := (summable_qBinomial_term 0 hq hab).mul_right (TauCeti.qPochhammerInf (a * x) q)⁻¹
    refine hqb.congr fun k ↦ ?_
    rw [TauCeti.qPochhammer_zero_left, one_div_mul_eq_div]
  refine ⟨hsum.congr fun k ↦ (hterm k).symm, ?_⟩
  rw [chenExpOp_def]
  simp_rw [hterm]
  rw [tsum_mul_right, tsum_inv_qPochhammer_mul_pow hq hab]
  ring

/-- Limit evaluation $\lim_{n \to \infty} \mathrm{H}_n(b D_q)\{(a x; q)_\infty^{-1}\} =
\frac{1}{(a x, a b; q)_\infty}$. -/
theorem tendsto_heineBinomialOp_inv_qPochhammerInf {q a b x : 𝕜} (hq : ‖q‖ < 1) (hab : ‖a * b‖ < 1)
    (hax : TauCeti.qPochhammerInf (a * x) q ≠ 0) :
    Filter.Tendsto
        (fun n : ℕ ↦ heineBinomialOp q b n (fun t ↦ (TauCeti.qPochhammerInf (a * t) q)⁻¹) x)
        Filter.atTop
        (nhds (1 / (TauCeti.qPochhammerInf (a * x) q * TauCeti.qPochhammerInf (a * b) q))) := by
  have hpow : Filter.Tendsto (fun n : ℕ ↦ q ^ n * a * b) Filter.atTop (nhds 0) := by
    simpa using ((tendsto_pow_atTop_nhds_zero_of_norm_lt_one hq).mul_const a).mul_const b
  have hnum : Filter.Tendsto (fun n : ℕ ↦ TauCeti.qPochhammerInf (q ^ n * a * b) q)
      Filter.atTop (nhds 1) :=
    TauCeti.tendsto_qPochhammerInf_of_tendsto_zero hq hpow
  exact (hnum.div_const (TauCeti.qPochhammerInf (a * x) q * TauCeti.qPochhammerInf (a * b) q)).congr
    fun n ↦ (heineBinomialOp_inv_qPochhammerInf hq hab hax n).2.symm

end Theorem2

/-! ### Theorem 3 (Repaired): Action on $(a x; q)_\infty$ and Limit $\mathrm{T}(b D_q)$ -/

section Theorem3

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]

/-- Series identity for $\mathrm{H}_n(b D_q)\{(a x; q)_\infty\}$ without nonvanishing hypotheses on
$(a x; q)_\infty$: valid for all $a, b, x \in \mathbb{k}$ and $\lVert q \rVert < 1$. -/
theorem heineBinomialOp_qPochhammerInf_eq_tsum {q : 𝕜} (hq : ‖q‖ < 1) (a b x : 𝕜) (n : ℕ) :
    Summable (fun k : ℕ ↦
        heineWeight q n k * b ^ k *
          (chenLiuDeriv q)^[k] (fun t ↦ TauCeti.qPochhammerInf (a * t) q) x) ∧
      heineBinomialOp q b n (fun t ↦ TauCeti.qPochhammerInf (a * t) q) x =
        ∑' k : ℕ,
          heineWeight q n k * (-a * b) ^ k * q ^ k.choose 2 *
            TauCeti.qPochhammerInf (a * q ^ k * x) q := by
  let C : ℝ :=
    (Real.exp (1 / (1 - ‖q‖)) *
        (2 * Real.exp (1 / (1 - ‖q‖)) / ‖TauCeti.qPochhammerInf q q‖)) *
      ((1 + ‖a * x‖) * Real.exp (‖a * x‖ / (1 - ‖q‖)))
  have hterm : ∀ k : ℕ,
      heineWeight q n k * b ^ k *
          (chenLiuDeriv q)^[k] (fun t ↦ TauCeti.qPochhammerInf (a * t) q) x =
        heineWeight q n k * (-a * b) ^ k * q ^ k.choose 2 *
          TauCeti.qPochhammerInf (a * q ^ k * x) q := fun k ↦ by
    rw [iterate_chenLiuDeriv_qPochhammerInf hq a k x, show -a * b = b * -a by ring, mul_pow]
    ring
  have hsum : Summable fun k : ℕ ↦
      heineWeight q n k * (-a * b) ^ k * q ^ k.choose 2 *
        TauCeti.qPochhammerInf (a * q ^ k * x) q := by
    refine Summable.of_norm_bounded ((summable_pow_choose_two_mul_pow hq (-a * b)).mul_left C)
      fun k ↦ ?_
    rw [norm_mul, norm_mul, norm_mul, norm_pow, norm_pow]
    have h1 := norm_heineWeight_le hq n k
    have h2 : ‖TauCeti.qPochhammerInf (a * q ^ k * x) q‖ ≤
        (1 + ‖a * x‖) * Real.exp (‖a * x‖ / (1 - ‖q‖)) := by
      rw [show a * q ^ k * x = (a * x) * q ^ k by ring]
      exact norm_qPochhammerInf_mul_pow_le hq (a * x) k
    calc
      ‖heineWeight q n k‖ * ‖-a * b‖ ^ k * ‖q‖ ^ k.choose 2 *
          ‖TauCeti.qPochhammerInf (a * q ^ k * x) q‖
          = (‖heineWeight q n k‖ * ‖TauCeti.qPochhammerInf (a * q ^ k * x) q‖) *
              (‖q‖ ^ k.choose 2 * ‖-a * b‖ ^ k) := by ring
      _ ≤ C * (‖q‖ ^ k.choose 2 * ‖-a * b‖ ^ k) := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            exact mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
  refine ⟨hsum.congr fun k ↦ (hterm k).symm, ?_⟩
  rw [heineBinomialOp_def]
  exact tsum_congr hterm

/-- Confluent basic hypergeometric evaluation of $\mathrm{H}_n(b D_q)\{(a x; q)_\infty\}$: for
$\lVert q \rVert < 1$ and $(a x; q)_\infty \ne 0$,
$\mathrm{H}_n(b D_q)\{(a x; q)_\infty\} = (a x; q)_\infty {}_1\phi_1(q^n; a x; q, a b)$. -/
theorem heineBinomialOp_qPochhammerInf_repaired {q a b x : 𝕜} (hq : ‖q‖ < 1)
    (hax : TauCeti.qPochhammerInf (a * x) q ≠ 0) (n : ℕ) :
    heineBinomialOp q b n (fun t ↦ TauCeti.qPochhammerInf (a * t) q) x =
      TauCeti.qPochhammerInf (a * x) q * phi11 (q ^ n) (a * x) q (a * b) := by
  rw [(heineBinomialOp_qPochhammerInf_eq_tsum hq a b x n).2, phi11_eq_tsum, ← tsum_mul_left]
  refine tsum_congr fun k ↦ ?_
  rw [heineWeight_eq_qPochhammer_div_of_norm_lt_one hq n k,
    show a * q ^ k * x = (a * x) * q ^ k by ring,
    qPochhammerInf_mul_pow_eq_div hq hax k,
    show (-a * b) ^ k = (-1 : 𝕜) ^ k * (a * b) ^ k by rw [← mul_pow]; ring_nf]
  ring

/-- Summability of the Chen--Liu $q$-exponential series acting on $t \mapsto (a t; q)_\infty$. -/
theorem summable_chenExpOp_qPochhammerInf {q : 𝕜} (hq : ‖q‖ < 1) (a b x : 𝕜) :
    Summable fun k : ℕ ↦
      (b ^ k / TauCeti.qPochhammer q q k) *
        (chenLiuDeriv q)^[k] (fun t ↦ TauCeti.qPochhammerInf (a * t) q) x := by
  let C : ℝ :=
    (2 * Real.exp (1 / (1 - ‖q‖)) / ‖TauCeti.qPochhammerInf q q‖) *
      ((1 + ‖a * x‖) * Real.exp (‖a * x‖ / (1 - ‖q‖)))
  refine Summable.of_norm_bounded ((summable_pow_choose_two_mul_pow hq (-a * b)).mul_left C)
    fun k ↦ ?_
  rw [iterate_chenLiuDeriv_qPochhammerInf hq a k x, div_eq_mul_inv, norm_mul, norm_mul, norm_mul,
    norm_mul, norm_pow, norm_pow, norm_pow]
  have h1 := norm_inv_qPochhammer_self_le hq k
  have h2 : ‖TauCeti.qPochhammerInf (a * q ^ k * x) q‖ ≤
      (1 + ‖a * x‖) * Real.exp (‖a * x‖ / (1 - ‖q‖)) := by
    rw [show a * q ^ k * x = (a * x) * q ^ k by ring]
    exact norm_qPochhammerInf_mul_pow_le hq (a * x) k
  have hpow : ‖b‖ ^ k * ‖-a‖ ^ k = ‖-a * b‖ ^ k := by
    rw [← mul_pow, ← norm_mul, mul_comm b (-a)]
  calc
    ‖b‖ ^ k * ‖(TauCeti.qPochhammer q q k)⁻¹‖ *
        (‖-a‖ ^ k * ‖q‖ ^ k.choose 2 * ‖TauCeti.qPochhammerInf (a * q ^ k * x) q‖)
        = (‖(TauCeti.qPochhammer q q k)⁻¹‖ * ‖TauCeti.qPochhammerInf (a * q ^ k * x) q‖) *
            (‖q‖ ^ k.choose 2 * (‖b‖ ^ k * ‖-a‖ ^ k)) := by ring
    _ ≤ C * (‖q‖ ^ k.choose 2 * ‖-a * b‖ ^ k) := by
          rw [hpow]
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          exact mul_le_mul h1 h2 (norm_nonneg _) (by positivity)

/-- Action of $\mathrm{T}(b D_q)$ on $(a x; q)_\infty$: for $\lVert q \rVert < 1$ and
$(a x; q)_\infty \ne 0$,
$\mathrm{T}(b D_q)\{(a x; q)_\infty\} = (a x; q)_\infty {}_1\phi_1(0; a x; q, a b)$. -/
theorem chenExpOp_qPochhammerInf_repaired {q a b x : 𝕜} (hq : ‖q‖ < 1)
    (hax : TauCeti.qPochhammerInf (a * x) q ≠ 0) :
    chenExpOp q b (fun t ↦ TauCeti.qPochhammerInf (a * t) q) x =
      TauCeti.qPochhammerInf (a * x) q * phi11 0 (a * x) q (a * b) := by
  rw [chenExpOp_def, phi11_eq_tsum, ← tsum_mul_left]
  refine tsum_congr fun k ↦ ?_
  rw [iterate_chenLiuDeriv_qPochhammerInf hq a k x,
    show a * q ^ k * x = (a * x) * q ^ k by ring,
    qPochhammerInf_mul_pow_eq_div hq hax k, TauCeti.qPochhammer_zero_left,
    show (-a) ^ k = (-1 : 𝕜) ^ k * a ^ k by rw [← neg_one_mul, mul_pow],
    mul_pow]
  ring

/-- Limit evaluation $\lim_{n \to \infty} \mathrm{H}_n(b D_q)\{(a x; q)_\infty\} =
(a x; q)_\infty {}_1\phi_1(0; a x; q, a b)$. -/
theorem tendsto_heineBinomialOp_qPochhammerInf_repaired {q a b x : 𝕜} (hq : ‖q‖ < 1)
    (hax : TauCeti.qPochhammerInf (a * x) q ≠ 0) :
    Filter.Tendsto
        (fun n : ℕ ↦ heineBinomialOp q b n (fun t ↦ TauCeti.qPochhammerInf (a * t) q) x)
        Filter.atTop
        (nhds (TauCeti.qPochhammerInf (a * x) q * phi11 0 (a * x) q (a * b))) := by
  have hfn : ∀ n : ℕ,
      heineBinomialOp q b n (fun t ↦ TauCeti.qPochhammerInf (a * t) q) x =
        ∑' k : ℕ,
          heineWeight q n k * (-a * b) ^ k * q ^ k.choose 2 *
            TauCeti.qPochhammerInf (a * q ^ k * x) q :=
    fun n ↦ (heineBinomialOp_qPochhammerInf_eq_tsum hq a b x n).2
  have hlim_rhs :
      TauCeti.qPochhammerInf (a * x) q * phi11 0 (a * x) q (a * b) =
        ∑' k : ℕ,
          (1 / TauCeti.qPochhammer q q k) * (-a * b) ^ k * q ^ k.choose 2 *
            TauCeti.qPochhammerInf (a * q ^ k * x) q := by
    rw [← chenExpOp_qPochhammerInf_repaired hq hax, chenExpOp_def]
    refine tsum_congr fun k ↦ ?_
    rw [iterate_chenLiuDeriv_qPochhammerInf hq a k x, show -a * b = b * -a by ring, mul_pow]
    ring
  rw [hlim_rhs]
  let C : ℝ :=
    (Real.exp (1 / (1 - ‖q‖)) *
        (2 * Real.exp (1 / (1 - ‖q‖)) / ‖TauCeti.qPochhammerInf q q‖)) *
      ((1 + ‖a * x‖) * Real.exp (‖a * x‖ / (1 - ‖q‖)))
  have hdom : Summable fun k : ℕ ↦ C * (‖q‖ ^ k.choose 2 * ‖-a * b‖ ^ k) :=
    (summable_pow_choose_two_mul_pow hq (-a * b)).mul_left C
  refine (tendsto_tsum_of_dominated_convergence hdom (fun k ↦ ?_)
    (Filter.Eventually.of_forall fun n k ↦ ?_)).congr (fun n ↦ (hfn n).symm)
  · have hw : Filter.Tendsto (fun n : ℕ ↦ heineWeight q n k) Filter.atTop
        (nhds (1 / TauCeti.qPochhammer q q k)) := by
      simpa only [heineWeight_eq_qPochhammer_div_of_norm_lt_one hq _ k] using
        (tendsto_qPochhammer_pow_one hq k).div_const (TauCeti.qPochhammer q q k)
    exact ((hw.mul_const _).mul_const _).mul_const _
  · rw [norm_mul, norm_mul, norm_mul, norm_pow, norm_pow]
    have h1 := norm_heineWeight_le hq n k
    have h2 : ‖TauCeti.qPochhammerInf (a * q ^ k * x) q‖ ≤
        (1 + ‖a * x‖) * Real.exp (‖a * x‖ / (1 - ‖q‖)) := by
      rw [show a * q ^ k * x = (a * x) * q ^ k by ring]
      exact norm_qPochhammerInf_mul_pow_le hq (a * x) k
    calc
      ‖heineWeight q n k‖ * ‖-a * b‖ ^ k * ‖q‖ ^ k.choose 2 *
          ‖TauCeti.qPochhammerInf (a * q ^ k * x) q‖
          = (‖heineWeight q n k‖ * ‖TauCeti.qPochhammerInf (a * q ^ k * x) q‖) *
              (‖q‖ ^ k.choose 2 * ‖-a * b‖ ^ k) := by ring
      _ ≤ C * (‖q‖ ^ k.choose 2 * ‖-a * b‖ ^ k) := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            exact mul_le_mul h1 h2 (norm_nonneg _) (by positivity)

end Theorem3

/-! ### Theorem 4: Action on $(b x, c x; q)_\infty^{-1}$ and Limit $\mathrm{T}(a D_q)$ -/

section Theorem4

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]

private lemma inv_qPochhammerInf_mul_hasSum_pow {q : 𝕜} (hq : ‖q‖ < 1) (b c : 𝕜) :
    let R : ℝ := (max ‖b‖ ‖c‖ + 1)⁻¹
    (∀ t : 𝕜, ‖t‖ < R →
      Summable fun n : ℕ ↦
        ‖hahnPoly n q 0 b c / TauCeti.qPochhammer q q n‖ * ‖t‖ ^ n) ∧
    (∀ t : 𝕜, ‖t‖ < R →
      (TauCeti.qPochhammerInf (b * t) q * TauCeti.qPochhammerInf (c * t) q)⁻¹ =
        ∑' n : ℕ, (hahnPoly n q 0 b c / TauCeti.qPochhammer q q n) * t ^ n) := by
  intro R
  have hR : 0 < R := inv_pos.mpr (by positivity)
  let sigmaEquiv : (Σ n : ℕ, Fin (n + 1)) ≃ ℕ × ℕ :=
    { toFun := fun ⟨n, m⟩ ↦ (m.1, n - m.1)
      invFun := fun ⟨m, j⟩ ↦ ⟨m + j, ⟨m, by omega⟩⟩
      left_inv := fun ⟨n, ⟨m, hm⟩⟩ ↦ by
        have hadd : m + (n - m) = n := by omega
        refine Sigma.ext hadd ?_
        exact (Fin.heq_ext_iff (congrArg (· + 1) hadd)).mpr rfl
      right_inv := fun ⟨m, j⟩ ↦ by
        ext
        · rfl
        · dsimp; omega }
  have hlt : ∀ t : 𝕜, ‖t‖ < R → ‖b * t‖ < 1 ∧ ‖c * t‖ < 1 := fun t ht ↦ by
    have hM1 : ‖b‖ * ‖t‖ < 1 := by
      calc
        ‖b‖ * ‖t‖ ≤ max ‖b‖ ‖c‖ * ‖t‖ :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)
        _ < (max ‖b‖ ‖c‖ + 1) * R := by
            by_cases hM : max ‖b‖ ‖c‖ = 0
            · rw [hM, zero_mul]; positivity
            · have hm_pos : 0 < max ‖b‖ ‖c‖ :=
                lt_of_le_of_ne (le_max_of_le_left (norm_nonneg b)) (Ne.symm hM)
              calc
                max ‖b‖ ‖c‖ * ‖t‖ < max ‖b‖ ‖c‖ * R := mul_lt_mul_of_pos_left ht hm_pos
                _ ≤ (max ‖b‖ ‖c‖ + 1) * R := by gcongr; linarith
        _ = 1 := mul_inv_cancel₀ (by positivity)
    have hM2 : ‖c‖ * ‖t‖ < 1 := by
      calc
        ‖c‖ * ‖t‖ ≤ max ‖b‖ ‖c‖ * ‖t‖ :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)
        _ < (max ‖b‖ ‖c‖ + 1) * R := by
            by_cases hM : max ‖b‖ ‖c‖ = 0
            · rw [hM, zero_mul]; positivity
            · have hm_pos : 0 < max ‖b‖ ‖c‖ :=
                lt_of_le_of_ne (le_max_of_le_left (norm_nonneg b)) (Ne.symm hM)
              calc
                max ‖b‖ ‖c‖ * ‖t‖ < max ‖b‖ ‖c‖ * R := mul_lt_mul_of_pos_left ht hm_pos
                _ ≤ (max ‖b‖ ‖c‖ + 1) * R := by gcongr; linarith
        _ = 1 := mul_inv_cancel₀ (by positivity)
    exact ⟨by rwa [norm_mul], by rwa [norm_mul]⟩
  have hprod_sum : ∀ t : 𝕜, ‖t‖ < R →
      Summable fun p : ℕ × ℕ ↦
        ((b ^ p.1 / TauCeti.qPochhammer q q p.1) * t ^ p.1) *
          ((c ^ p.2 / TauCeti.qPochhammer q q p.2) * t ^ p.2) := fun t ht ↦ by
    obtain ⟨hbt, hct⟩ := hlt t ht
    have hb_s : Summable fun m : ℕ ↦ ‖(b ^ m / TauCeti.qPochhammer q q m) * t ^ m‖ := by
      refine (summable_norm_qBinomial_term 0 hq hbt).congr fun m ↦ ?_
      simp only [TauCeti.qPochhammer_zero_left, one_div_mul_eq_div, norm_div, norm_mul, norm_pow]
      ring
    have hc_s : Summable fun j : ℕ ↦ ‖(c ^ j / TauCeti.qPochhammer q q j) * t ^ j‖ := by
      refine (summable_norm_qBinomial_term 0 hq hct).congr fun j ↦ ?_
      simp only [TauCeti.qPochhammer_zero_left, one_div_mul_eq_div, norm_div, norm_mul, norm_pow]
      ring
    have hp_norm : Summable fun p : ℕ × ℕ ↦
        ‖((b ^ p.1 / TauCeti.qPochhammer q q p.1) * t ^ p.1) *
          ((c ^ p.2 / TauCeti.qPochhammer q q p.2) * t ^ p.2)‖ :=
      (hb_s.mul_of_nonneg hc_s (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _)).congr
        fun p ↦ by simp only [norm_mul]
    exact hp_norm.of_norm
  refine ⟨fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · obtain ⟨hbt, hct⟩ := hlt t ht
    have hb_s : Summable fun m : ℕ ↦ ‖(b ^ m / TauCeti.qPochhammer q q m) * t ^ m‖ := by
      refine (summable_norm_qBinomial_term 0 hq hbt).congr fun m ↦ ?_
      simp only [TauCeti.qPochhammer_zero_left, one_div_mul_eq_div, norm_div, norm_mul, norm_pow]
      ring
    have hc_s : Summable fun j : ℕ ↦ ‖(c ^ j / TauCeti.qPochhammer q q j) * t ^ j‖ := by
      refine (summable_norm_qBinomial_term 0 hq hct).congr fun j ↦ ?_
      simp only [TauCeti.qPochhammer_zero_left, one_div_mul_eq_div, norm_div, norm_mul, norm_pow]
      ring
    have hp_norm : Summable fun p : ℕ × ℕ ↦
        ‖((b ^ p.1 / TauCeti.qPochhammer q q p.1) * t ^ p.1) *
          ((c ^ p.2 / TauCeti.qPochhammer q q p.2) * t ^ p.2)‖ :=
      (hb_s.mul_of_nonneg hc_s (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _)).congr
        fun p ↦ by simp only [norm_mul]
    have hsigma : Summable fun s : (Σ n : ℕ, Fin (n + 1)) ↦
        ‖((b ^ (sigmaEquiv s).1 / TauCeti.qPochhammer q q (sigmaEquiv s).1) *
              t ^ (sigmaEquiv s).1) *
            ((c ^ (sigmaEquiv s).2 / TauCeti.qPochhammer q q (sigmaEquiv s).2) *
              t ^ (sigmaEquiv s).2)‖ :=
      sigmaEquiv.summable_iff.mpr hp_norm
    rw [summable_sigma_of_nonneg (fun _ ↦ norm_nonneg _)] at hsigma
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_) hsigma.2
    have hfib : (hahnPoly n q 0 b c / TauCeti.qPochhammer q q n) * t ^ n =
        ∑ m ∈ Finset.range (n + 1),
          ((b ^ m / TauCeti.qPochhammer q q m) * t ^ m) *
            ((c ^ (n - m) / TauCeti.qPochhammer q q (n - m)) * t ^ (n - m)) := by
      rw [hahnPoly_def, Finset.sum_div, Finset.sum_mul]
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      have hmn : m ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
      have hqm : TauCeti.qPochhammer q q m ≠ 0 := qPochhammer_self_ne_zero_of_norm_lt_one hq m
      have hqnm : TauCeti.qPochhammer q q (n - m) ≠ 0 :=
        qPochhammer_self_ne_zero_of_norm_lt_one hq (n - m)
      have hqn : TauCeti.qPochhammer q q n ≠ 0 := qPochhammer_self_ne_zero_of_norm_lt_one hq n
      rw [TauCeti.qPochhammer_zero_left, mul_one, qBinom_eq_qPochhammer_div_of_norm_lt_one hq hmn,
        show t ^ n = t ^ m * t ^ (n - m) by rw [← pow_add, Nat.add_sub_cancel' hmn]]
      field_simp [hqm, hqnm, hqn]
    rw [← norm_pow, ← norm_mul, hfib, tsum_fintype]
    dsimp [sigmaEquiv]
    rw [Fin.sum_univ_eq_sum_range (fun m ↦ ‖((b ^ m / TauCeti.qPochhammer q q m) * t ^ m) *
        ((c ^ (n - m) / TauCeti.qPochhammer q q (n - m)) * t ^ (n - m))‖) (n + 1)]
    exact norm_sum_le _ _
  · obtain ⟨hbt, hct⟩ := hlt t ht
    have hp := hprod_sum t ht
    have hb_inv : (TauCeti.qPochhammerInf (b * t) q)⁻¹ =
        ∑' m : ℕ, (b ^ m / TauCeti.qPochhammer q q m) * t ^ m := by
      have h := tsum_inv_qPochhammer_mul_pow hq hbt
      rw [one_div] at h
      rw [← h]
      refine tsum_congr fun m ↦ ?_
      rw [mul_pow]; ring
    have hc_inv : (TauCeti.qPochhammerInf (c * t) q)⁻¹ =
        ∑' j : ℕ, (c ^ j / TauCeti.qPochhammer q q j) * t ^ j := by
      have h := tsum_inv_qPochhammer_mul_pow hq hct
      rw [one_div] at h
      rw [← h]
      refine tsum_congr fun j ↦ ?_
      rw [mul_pow]; ring
    have hb_s : Summable fun m : ℕ ↦ ‖(b ^ m / TauCeti.qPochhammer q q m) * t ^ m‖ := by
      refine (summable_norm_qBinomial_term 0 hq hbt).congr fun m ↦ ?_
      simp only [TauCeti.qPochhammer_zero_left, one_div_mul_eq_div, norm_div, norm_mul, norm_pow]
      ring
    have hc_s : Summable fun j : ℕ ↦ ‖(c ^ j / TauCeti.qPochhammer q q j) * t ^ j‖ := by
      refine (summable_norm_qBinomial_term 0 hq hct).congr fun j ↦ ?_
      simp only [TauCeti.qPochhammer_zero_left, one_div_mul_eq_div, norm_div, norm_mul, norm_pow]
      ring
    rw [mul_inv_rev, mul_comm, hb_inv, hc_inv, tsum_mul_tsum_of_summable_norm hb_s hc_s]
    have hsigma : Summable fun s : (Σ n : ℕ, Fin (n + 1)) ↦
        ((b ^ (sigmaEquiv s).1 / TauCeti.qPochhammer q q (sigmaEquiv s).1) *
            t ^ (sigmaEquiv s).1) *
          ((c ^ (sigmaEquiv s).2 / TauCeti.qPochhammer q q (sigmaEquiv s).2) *
            t ^ (sigmaEquiv s).2) :=
      sigmaEquiv.summable_iff.mpr hp
    rw [← sigmaEquiv.tsum_eq, hsigma.tsum_sigma' (fun _ ↦ Summable.of_finite)]
    refine tsum_congr fun n ↦ ?_
    rw [tsum_fintype]
    dsimp [sigmaEquiv]
    rw [Fin.sum_univ_eq_sum_range (fun m ↦ ((b ^ m / TauCeti.qPochhammer q q m) * t ^ m) *
        ((c ^ (n - m) / TauCeti.qPochhammer q q (n - m)) * t ^ (n - m))) (n + 1),
      hahnPoly_def, Finset.sum_div, Finset.sum_mul]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hmn : m ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
    have hqm : TauCeti.qPochhammer q q m ≠ 0 := qPochhammer_self_ne_zero_of_norm_lt_one hq m
    have hqnm : TauCeti.qPochhammer q q (n - m) ≠ 0 :=
      qPochhammer_self_ne_zero_of_norm_lt_one hq (n - m)
    have hqn : TauCeti.qPochhammer q q n ≠ 0 := qPochhammer_self_ne_zero_of_norm_lt_one hq n
    rw [TauCeti.qPochhammer_zero_left, mul_one, qBinom_eq_qPochhammer_div_of_norm_lt_one hq hmn,
      show t ^ n = t ^ m * t ^ (n - m) by rw [← pow_add, Nat.add_sub_cancel' hmn]]
    field_simp [hqm, hqnm, hqn]

private lemma iterate_chenLiuDeriv_inv_qPochhammerInf_mul_zero {q : 𝕜} (hq : ‖q‖ < 1)
    (b c : 𝕜) (k : ℕ) :
    (chenLiuDeriv q)^[k]
        (fun t ↦ (TauCeti.qPochhammerInf (b * t) q * TauCeti.qPochhammerInf (c * t) q)⁻¹) 0 =
      hahnPoly k q 0 b c := by
  have hR : 0 < (max ‖b‖ ‖c‖ + 1 : ℝ)⁻¹ := inv_pos.mpr (by positivity)
  obtain ⟨hsum, hf⟩ := inv_qPochhammerInf_mul_hasSum_pow hq b c
  have h0 := iterate_chenLiuDeriv_zero_of_hasSum_pow hq.le hR hsum hf k
  rw [h0, mul_div_cancel₀ _ (qPochhammer_self_ne_zero_of_norm_lt_one hq k)]

omit [CompleteSpace 𝕜] in
private lemma qBinom_zero_left_eq (n k : ℕ) :
    QAnalogue.qBinom (0 : 𝕜) n k = if k ≤ n then 1 else 0 := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => simp
    | succ k => simp
  | succ n ih =>
    cases k with
    | zero => simp
    | succ k =>
      rw [QAnalogue.qBinom_succ_succ, zero_pow (Nat.succ_ne_zero k), zero_mul, zero_add, ih k]
      simp

omit [CompleteSpace 𝕜] in
private lemma hahnPoly_zero_q_eq (n : ℕ) (z b c : 𝕜) :
    let S := ∑ m ∈ Finset.range (n + 1), b ^ m * c ^ (n - m)
    hahnPoly n 0 z b c = (1 - z) * S + z * c ^ n := by
  intro S
  have hS : S = c ^ n + ∑ m ∈ Finset.range n, b ^ (m + 1) * c ^ (n - (m + 1)) := by
    dsimp [S]
    rw [Finset.sum_range_succ']
    simp [add_comm]
  rw [hahnPoly_def, Finset.sum_range_succ']
  simp only [Nat.sub_zero, pow_zero, mul_one, QAnalogue.qBinom_zero_right,
    TauCeti.qPochhammer_zero]
  have htail :
      ∑ x ∈ Finset.range n,
          QAnalogue.qBinom (0 : 𝕜) n (x + 1) * TauCeti.qPochhammer z 0 (x + 1) *
            b ^ (x + 1) * c ^ (n - (x + 1)) =
        (1 - z) * ∑ x ∈ Finset.range n, b ^ (x + 1) * c ^ (n - (x + 1)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hmn : m + 1 ≤ n := Finset.mem_range.mp hm
    rw [qBinom_zero_left_eq, ite_eq_left_iff.mpr (fun h ↦ False.elim (h hmn)), one_mul,
      TauCeti.qPochhammer_zero_right_succ]
    ring
  rw [htail, hS]
  ring

omit [CompleteSpace 𝕜] in
private lemma hahnPoly_zero_q_step (k : ℕ) (b c : 𝕜) {x : 𝕜} (hx : x ≠ 0) :
    (hahnPoly k 0 (c * x) b c - (1 - b * x) * (1 - c * x) * hahnPoly k 0 0 b c) / x =
      hahnPoly (k + 1) 0 (c * x) b c := by
  set S : ℕ → 𝕜 := fun n ↦ ∑ m ∈ Finset.range (n + 1), b ^ m * c ^ (n - m)
  have hS_step : S (k + 1) = c ^ (k + 1) + b * S k := by
    dsimp [S]
    rw [Finset.sum_range_succ', Finset.mul_sum]
    simp only [pow_zero, one_mul, Nat.sub_zero, Nat.succ_sub_succ_eq_sub, pow_succ']
    rw [add_comm]
    congr 1
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    ring
  have h1 : hahnPoly k 0 (c * x) b c = (1 - c * x) * S k + c * x * c ^ k :=
    hahnPoly_zero_q_eq k (c * x) b c
  have h0 : hahnPoly k 0 0 b c = S k := by
    have h := hahnPoly_zero_q_eq k (0 : 𝕜) b c
    simpa [S] using h
  have h2 : hahnPoly (k + 1) 0 (c * x) b c = (1 - c * x) * S (k + 1) + c * x * c ^ (k + 1) :=
    hahnPoly_zero_q_eq (k + 1) (c * x) b c
  rw [h1, h0, h2, hS_step, pow_succ' c k]
  field_simp [hx]
  ring

/-- Iterated Chen--Liu derivative of $(b t; q)_\infty^{-1} (c t; q)_\infty^{-1}$ for
$\lVert q \rVert < 1$, valid for **all** $q, b, c, x \in \mathbb{k}$ with $(b x; q)_\infty \ne 0$
and $(c x; q)_\infty \ne 0$ (including $x = 0$ and $q = 0$):
$D_q^k\{(b t; q)_\infty^{-1} (c t; q)_\infty^{-1}\}(x) =
\frac{\Phi_k^{(c x)}(b, c \mid q)}{(b x; q)_\infty (c x; q)_\infty}$. -/
theorem iterate_chenLiuDeriv_inv_qPochhammerInf_mul {q : 𝕜} (hq : ‖q‖ < 1) (b c : 𝕜) (k : ℕ)
    {x : 𝕜} (hbx : TauCeti.qPochhammerInf (b * x) q ≠ 0)
    (hcx : TauCeti.qPochhammerInf (c * x) q ≠ 0) :
    (chenLiuDeriv q)^[k]
        (fun t ↦ (TauCeti.qPochhammerInf (b * t) q * TauCeti.qPochhammerInf (c * t) q)⁻¹) x =
      hahnPoly k q (c * x) b c /
        (TauCeti.qPochhammerInf (b * x) q * TauCeti.qPochhammerInf (c * x) q) := by
  by_cases hx : x = 0
  · subst hx
    simpa using iterate_chenLiuDeriv_inv_qPochhammerInf_mul_zero hq b c k
  · by_cases hq0 : q = 0
    · subst hq0
      induction k with
      | zero => simp
      | succ k ih =>
        rw [Function.iterate_succ_apply', chenLiuDeriv_of_ne_zero hx, ih, zero_mul,
          iterate_chenLiuDeriv_inv_qPochhammerInf_mul_zero hq b c k]
        simp only [TauCeti.qPochhammerInf_zero_right] at hbx hcx ⊢
        rw [← hahnPoly_zero_q_step k b c hx]
        have hD : (1 - b * x) * (1 - c * x) ≠ 0 := mul_ne_zero hbx hcx
        generalize (1 - b * x) * (1 - c * x) = D at hD ⊢
        field_simp [hx, hD]
    · have hfun : (fun t : 𝕜 ↦
          (TauCeti.qPochhammerInf (b * t) q * TauCeti.qPochhammerInf (c * t) q)⁻¹) =
          fun t : 𝕜 ↦
            (TauCeti.qPochhammerInf (b * t) q)⁻¹ * (TauCeti.qPochhammerInf (c * t) q)⁻¹ := by
        ext t; rw [mul_inv_rev, mul_comm]
      rw [hfun, chenLiuDeriv_leibniz_repaired hq0 k _ _ hx, hahnPoly_def, Finset.sum_div]
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      have hcxm : TauCeti.qPochhammerInf (c * (q ^ m * x)) q ≠ 0 := by
        have hfac := TauCeti.qPochhammerInf_eq_qPochhammer_mul hq (c * x) m
        rw [show c * x * q ^ m = c * (q ^ m * x) by ring] at hfac
        exact right_ne_zero_of_mul (hfac ▸ hcx)
      rw [iterate_chenLiuDeriv_inv_qPochhammerInf hq b m hbx,
        iterate_chenLiuDeriv_inv_qPochhammerInf hq c (k - m) hcxm,
        show c * (q ^ m * x) = (c * x) * q ^ m by ring,
        qPochhammerInf_mul_pow_eq_div hq hcx m]
      have hcm_ne : TauCeti.qPochhammer (c * x) q m ≠ 0 :=
        left_ne_zero_of_mul ((TauCeti.qPochhammerInf_eq_qPochhammer_mul hq (c * x) m) ▸ hcx)
      field_simp [hbx, hcx, hcm_ne]

/-- Action of $\mathrm{H}_n(a D_q)$ on the double Cauchy--Heine kernel $(b x, c x; q)_\infty^{-1}$:
for $\lVert q \rVert < 1$, $\lVert a b \rVert < 1$, $\lVert a c \rVert < 1$,
$(b x; q)_\infty \ne 0$, and $(c x; q)_\infty \ne 0$,
$\mathrm{H}_n(a D_q)\left\{\frac{1}{(b x, c x; q)_\infty}\right\} =
\frac{(q^n a c; q)_\infty}{(b x, c x, a c; q)_\infty}
{}_2\phi_1(q^n, c x; q^n a c; q, a b)$. -/
theorem heineBinomialOp_inv_qPochhammerInf_mul {q a b c x : 𝕜} (hq : ‖q‖ < 1) (hab : ‖a * b‖ < 1)
    (hac : ‖a * c‖ < 1) (hbx : TauCeti.qPochhammerInf (b * x) q ≠ 0)
    (hcx : TauCeti.qPochhammerInf (c * x) q ≠ 0) (n : ℕ) :
    heineBinomialOp q a n
        (fun t ↦ (TauCeti.qPochhammerInf (b * t) q * TauCeti.qPochhammerInf (c * t) q)⁻¹) x =
      (TauCeti.qPochhammerInf (q ^ n * a * c) q /
          (TauCeti.qPochhammerInf (b * x) q * TauCeti.qPochhammerInf (c * x) q *
            TauCeti.qPochhammerInf (a * c) q)) *
        phi21 (q ^ n) (c * x) (q ^ n * a * c) q (a * b) := by
  let F : ℕ × ℕ → 𝕜 := fun p ↦
    ((TauCeti.qPochhammer (q ^ n) q p.1 * TauCeti.qPochhammer (c * x) q p.1 /
        TauCeti.qPochhammer q q p.1) * (a * b) ^ p.1) *
      ((TauCeti.qPochhammer (q ^ (n + p.1)) q p.2 / TauCeti.qPochhammer q q p.2) * (a * c) ^ p.2)
  let C_q : ℝ := 2 * Real.exp (1 / (1 - ‖q‖)) / ‖TauCeti.qPochhammerInf q q‖
  let K : ℝ := Real.exp (1 / (1 - ‖q‖)) * Real.exp (‖c * x‖ / (1 - ‖q‖)) * C_q *
    (Real.exp (1 / (1 - ‖q‖)) * C_q)
  have hF_norm : Summable fun p : ℕ × ℕ ↦ ‖F p‖ := by
    have hgeom : Summable fun p : ℕ × ℕ ↦ K * (‖a * b‖ ^ p.1 * ‖a * c‖ ^ p.2) :=
      ((summable_geometric_of_lt_one (norm_nonneg _) hab).mul_of_nonneg
        (summable_geometric_of_lt_one (norm_nonneg _) hac)
        (fun _ ↦ by positivity) (fun _ ↦ by positivity)).mul_left K
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun p ↦ ?_) hgeom
    dsimp [F]
    rw [div_eq_mul_inv, div_eq_mul_inv, norm_mul, norm_mul, norm_mul, norm_mul, norm_mul, norm_mul,
      norm_pow, norm_pow]
    have h1 : ‖TauCeti.qPochhammer (q ^ n) q p.1‖ ≤ Real.exp (1 / (1 - ‖q‖)) :=
      (norm_qPochhammer_le_exp (q ^ n) hq p.1).trans
        (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right
          (by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hq.le) (sub_pos.mpr hq).le))
    have h2 := norm_qPochhammer_le_exp (c * x) hq p.1
    have h3 := norm_inv_qPochhammer_self_le hq p.1
    have h4 : ‖TauCeti.qPochhammer (q ^ (n + p.1)) q p.2‖ ≤ Real.exp (1 / (1 - ‖q‖)) :=
      (norm_qPochhammer_le_exp (q ^ (n + p.1)) hq p.2).trans
        (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right
          (by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hq.le) (sub_pos.mpr hq).le))
    have h5 := norm_inv_qPochhammer_self_le hq p.2
    calc
      ‖TauCeti.qPochhammer (q ^ n) q p.1‖ * ‖TauCeti.qPochhammer (c * x) q p.1‖ *
          ‖(TauCeti.qPochhammer q q p.1)⁻¹‖ * ‖a * b‖ ^ p.1 *
          (‖TauCeti.qPochhammer (q ^ (n + p.1)) q p.2‖ * ‖(TauCeti.qPochhammer q q p.2)⁻¹‖ *
            ‖a * c‖ ^ p.2)
          ≤ (Real.exp (1 / (1 - ‖q‖)) * Real.exp (‖c * x‖ / (1 - ‖q‖)) * C_q * ‖a * b‖ ^ p.1) *
              (Real.exp (1 / (1 - ‖q‖)) * C_q * ‖a * c‖ ^ p.2) := by gcongr
      _ = K * (‖a * b‖ ^ p.1 * ‖a * c‖ ^ p.2) := by dsimp [K]; ring
  have hF : Summable F := hF_norm.of_norm
  let sigmaEquiv : (Σ k : ℕ, Fin (k + 1)) ≃ ℕ × ℕ :=
    { toFun := fun ⟨k, m⟩ ↦ (m.1, k - m.1)
      invFun := fun ⟨m, j⟩ ↦ ⟨m + j, ⟨m, by omega⟩⟩
      left_inv := fun ⟨k, ⟨m, hm⟩⟩ ↦ by
        have hadd : m + (k - m) = k := by omega
        refine Sigma.ext hadd ?_
        exact (Fin.heq_ext_iff (congrArg (· + 1) hadd)).mpr rfl
      right_inv := fun ⟨m, j⟩ ↦ by
        ext
        · rfl
        · dsimp; omega }
  have hsigma : Summable fun s : (Σ k : ℕ, Fin (k + 1)) ↦ F (sigmaEquiv s) :=
    sigmaEquiv.summable_iff.mpr hF
  have hway1 :
      (TauCeti.qPochhammerInf (b * x) q * TauCeti.qPochhammerInf (c * x) q)⁻¹ *
          ∑' p : ℕ × ℕ, F p =
        heineBinomialOp q a n
          (fun t ↦ (TauCeti.qPochhammerInf (b * t) q * TauCeti.qPochhammerInf (c * t) q)⁻¹) x := by
    rw [← sigmaEquiv.tsum_eq F, hsigma.tsum_sigma' (fun _ ↦ Summable.of_finite), ← tsum_mul_left,
      heineBinomialOp_def]
    refine tsum_congr fun k ↦ ?_
    rw [iterate_chenLiuDeriv_inv_qPochhammerInf_mul hq b c k hbx hcx,
      heineWeight_eq_qPochhammer_div_of_norm_lt_one hq n k, tsum_fintype]
    dsimp [sigmaEquiv]
    rw [Fin.sum_univ_eq_sum_range (fun m ↦ F (m, k - m)) (k + 1), hahnPoly_def,
      Finset.mul_sum, Finset.sum_div, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hmk : m ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
    have hqm := qPochhammer_self_ne_zero_of_norm_lt_one hq m
    have hqkm := qPochhammer_self_ne_zero_of_norm_lt_one hq (k - m)
    have hqk := qPochhammer_self_ne_zero_of_norm_lt_one hq k
    dsimp [F]
    have hadd_qp : TauCeti.qPochhammer (q ^ n) q k =
        TauCeti.qPochhammer (q ^ n) q m * TauCeti.qPochhammer (q ^ (n + m)) q (k - m) := by
      have hk : k = m + (k - m) := (Nat.add_sub_cancel' hmk).symm
      conv_lhs => rw [hk]
      rw [TauCeti.qPochhammer_add, ← pow_add]
    rw [hadd_qp, qBinom_eq_qPochhammer_div_of_norm_lt_one hq hmk, mul_pow, mul_pow,
      show a ^ k = a ^ m * a ^ (k - m) by
        rw [← pow_add, Nat.add_sub_cancel' hmk]]
    field_simp [hqm, hqkm, hqk]
  have hrow_sum : ∀ m : ℕ, Summable fun j : ℕ ↦ F (m, j) := fun m ↦
    ((summable_prod_of_nonneg (fun _ ↦ norm_nonneg _)).mp hF_norm).1 m |>.of_norm
  have hqac_lt : ‖q ^ n * a * c‖ < 1 := by
    rw [mul_assoc, norm_mul, norm_pow]
    exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hq.le)).trans_lt hac
  have hway2 :
      (TauCeti.qPochhammerInf (b * x) q * TauCeti.qPochhammerInf (c * x) q)⁻¹ *
          ∑' p : ℕ × ℕ, F p =
        (TauCeti.qPochhammerInf (q ^ n * a * c) q /
            (TauCeti.qPochhammerInf (b * x) q * TauCeti.qPochhammerInf (c * x) q *
              TauCeti.qPochhammerInf (a * c) q)) *
          phi21 (q ^ n) (c * x) (q ^ n * a * c) q (a * b) := by
    rw [hF.tsum_prod' hrow_sum, phi21_eq_tsum, ← tsum_mul_left, ← tsum_mul_left]
    refine tsum_congr fun m ↦ ?_
    dsimp [F]
    rw [tsum_mul_left, tsum_qBinomial (q ^ (n + m)) hq hac,
      show q ^ (n + m) * (a * c) = (q ^ n * a * c) * q ^ m by rw [pow_add]; ring,
      qPochhammerInf_mul_pow_eq_div hq (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq hqac_lt) m]
    ring
  rw [← hway1, hway2]

/-- Summability of the defining operator series for
$\mathrm{H}_n(a D_q)\{(b x, c x; q)_\infty^{-1}\}$. -/
theorem summable_heineBinomialOp_inv_qPochhammerInf_mul {q a b c x : 𝕜} (hq : ‖q‖ < 1)
    (hab : ‖a * b‖ < 1) (hac : ‖a * c‖ < 1) (hbx : TauCeti.qPochhammerInf (b * x) q ≠ 0)
    (hcx : TauCeti.qPochhammerInf (c * x) q ≠ 0) (n : ℕ) :
    Summable fun k : ℕ ↦
      heineWeight q n k * a ^ k *
        (chenLiuDeriv q)^[k]
          (fun t ↦ (TauCeti.qPochhammerInf (b * t) q * TauCeti.qPochhammerInf (c * t) q)⁻¹) x := by
  let C_w : ℝ := Real.exp (1 / (1 - ‖q‖)) *
    (2 * Real.exp (1 / (1 - ‖q‖)) / ‖TauCeti.qPochhammerInf q q‖)
  let K_H : ℝ := 2 * Real.exp ((2 + ‖c * x‖) / (1 - ‖q‖)) / ‖TauCeti.qPochhammerInf q q‖
  let M : ℝ := max ‖a * b‖ ‖a * c‖
  have hM_nn : 0 ≤ M := le_trans (norm_nonneg _) (le_max_left _ _)
  have hM_lt : M < 1 := max_lt hab hac
  let C : ℝ := C_w * K_H * ‖(TauCeti.qPochhammerInf (b * x) q * TauCeti.qPochhammerInf (c * x) q)⁻¹‖
  refine Summable.of_norm_bounded ((summable_succ_mul_pow_real hM_nn hM_lt).mul_left C) fun k ↦ ?_
  rw [iterate_chenLiuDeriv_inv_qPochhammerInf_mul hq b c k hbx hcx, div_eq_mul_inv, norm_mul,
    norm_mul, norm_mul, norm_pow]
  have h1 := norm_heineWeight_le hq n k
  have h2 := norm_hahnPoly_le hq (c * x) b c k
  have hmax : ‖a‖ ^ k * max ‖b‖ ‖c‖ ^ k ≤ M ^ k := by
    rw [← mul_pow]
    refine pow_le_pow_left₀ (by positivity) ?_ k
    rw [mul_max_of_nonneg _ _ (norm_nonneg a), ← norm_mul, ← norm_mul]
  calc
    ‖heineWeight q n k‖ * ‖a‖ ^ k *
        (‖hahnPoly k q (c * x) b c‖ *
          ‖(TauCeti.qPochhammerInf (b * x) q * TauCeti.qPochhammerInf (c * x) q)⁻¹‖)
        ≤ C_w * ‖a‖ ^ k *
            ((K_H * (k + 1 : ℝ) * max ‖b‖ ‖c‖ ^ k) *
              ‖(TauCeti.qPochhammerInf (b * x) q * TauCeti.qPochhammerInf (c * x) q)⁻¹‖) := by
          gcongr
    _ = C * ((k + 1 : ℝ) * (‖a‖ ^ k * max ‖b‖ ‖c‖ ^ k)) := by dsimp [C, C_w, K_H]; ring
    _ ≤ C * ((k + 1 : ℝ) * M ^ k) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hmax (by positivity))
            (by dsimp [C, C_w, K_H]; positivity)

/-- Action of $\mathrm{T}(a D_q)$ on $(b x, c x; q)_\infty^{-1}$: for $\lVert q \rVert < 1$,
$\lVert a b \rVert < 1$, $\lVert a c \rVert < 1$, $(b x; q)_\infty \ne 0$, and
$(c x; q)_\infty \ne 0$,
$\mathrm{T}(a D_q)\left\{\frac{1}{(b x, c x; q)_\infty}\right\} =
\frac{(a b c x; q)_\infty}{(b x, c x, a c, a b; q)_\infty}$. -/
theorem chenExpOp_inv_qPochhammerInf_mul {q a b c x : 𝕜} (hq : ‖q‖ < 1) (hab : ‖a * b‖ < 1)
    (hac : ‖a * c‖ < 1) (hbx : TauCeti.qPochhammerInf (b * x) q ≠ 0)
    (hcx : TauCeti.qPochhammerInf (c * x) q ≠ 0) :
    chenExpOp q a
        (fun t ↦ (TauCeti.qPochhammerInf (b * t) q * TauCeti.qPochhammerInf (c * t) q)⁻¹) x =
      TauCeti.qPochhammerInf (a * b * c * x) q /
        (TauCeti.qPochhammerInf (b * x) q * TauCeti.qPochhammerInf (c * x) q *
          TauCeti.qPochhammerInf (a * c) q * TauCeti.qPochhammerInf (a * b) q) := by
  let F : ℕ × ℕ → 𝕜 := fun p ↦
    ((TauCeti.qPochhammer (c * x) q p.1 / TauCeti.qPochhammer q q p.1) * (a * b) ^ p.1) *
      ((a * c) ^ p.2 / TauCeti.qPochhammer q q p.2)
  have hb_s : Summable fun m : ℕ ↦
      ‖(TauCeti.qPochhammer (c * x) q m / TauCeti.qPochhammer q q m) * (a * b) ^ m‖ :=
    summable_norm_qBinomial_term (c * x) hq hab
  have hc_s : Summable fun j : ℕ ↦ ‖(a * c) ^ j / TauCeti.qPochhammer q q j‖ := by
    refine (summable_norm_qBinomial_term 0 hq hac).congr fun j ↦ ?_
    rw [TauCeti.qPochhammer_zero_left, one_div_mul_eq_div]
  have hF_norm : Summable fun p : ℕ × ℕ ↦ ‖F p‖ := by
    refine (hb_s.mul_of_nonneg hc_s (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _)).congr
      fun p ↦ by dsimp [F]; exact (norm_mul _ _).symm
  let sigmaEquiv : (Σ k : ℕ, Fin (k + 1)) ≃ ℕ × ℕ :=
    { toFun := fun ⟨k, m⟩ ↦ (m.1, k - m.1)
      invFun := fun ⟨m, j⟩ ↦ ⟨m + j, ⟨m, by omega⟩⟩
      left_inv := fun ⟨k, ⟨m, hm⟩⟩ ↦ by
        have hadd : m + (k - m) = k := by omega
        refine Sigma.ext hadd ?_
        exact (Fin.heq_ext_iff (congrArg (· + 1) hadd)).mpr rfl
      right_inv := fun ⟨m, j⟩ ↦ by
        ext
        · rfl
        · dsimp; omega }
  have hsigma : Summable fun s : (Σ k : ℕ, Fin (k + 1)) ↦ F (sigmaEquiv s) :=
    sigmaEquiv.summable_iff.mpr hF_norm.of_norm
  have hway1 :
      (TauCeti.qPochhammerInf (b * x) q * TauCeti.qPochhammerInf (c * x) q)⁻¹ *
          ∑' p : ℕ × ℕ, F p =
        chenExpOp q a
          (fun t ↦ (TauCeti.qPochhammerInf (b * t) q * TauCeti.qPochhammerInf (c * t) q)⁻¹) x := by
    rw [← sigmaEquiv.tsum_eq F, hsigma.tsum_sigma' (fun _ ↦ Summable.of_finite), ← tsum_mul_left,
      chenExpOp_def]
    refine tsum_congr fun k ↦ ?_
    rw [iterate_chenLiuDeriv_inv_qPochhammerInf_mul hq b c k hbx hcx, tsum_fintype]
    dsimp [sigmaEquiv]
    rw [Fin.sum_univ_eq_sum_range (fun m ↦ F (m, k - m)) (k + 1), hahnPoly_def,
      Finset.mul_sum, Finset.sum_div, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hmk : m ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
    have hqm := qPochhammer_self_ne_zero_of_norm_lt_one hq m
    have hqkm := qPochhammer_self_ne_zero_of_norm_lt_one hq (k - m)
    have hqk := qPochhammer_self_ne_zero_of_norm_lt_one hq k
    dsimp [F]
    rw [qBinom_eq_qPochhammer_div_of_norm_lt_one hq hmk, mul_pow, mul_pow,
      show a ^ k = a ^ m * a ^ (k - m) by rw [← pow_add, Nat.add_sub_cancel' hmk]]
    field_simp [hqm, hqkm, hqk]
  have hway2 :
      (TauCeti.qPochhammerInf (b * x) q * TauCeti.qPochhammerInf (c * x) q)⁻¹ *
          ∑' p : ℕ × ℕ, F p =
        TauCeti.qPochhammerInf (a * b * c * x) q /
          (TauCeti.qPochhammerInf (b * x) q * TauCeti.qPochhammerInf (c * x) q *
            TauCeti.qPochhammerInf (a * c) q * TauCeti.qPochhammerInf (a * b) q) := by
    rw [← tsum_mul_tsum_of_summable_norm hb_s hc_s, tsum_qBinomial (c * x) hq hab,
      tsum_inv_qPochhammer_mul_pow hq hac, show c * x * (a * b) = a * b * c * x by ring]
    ring
  rw [← hway1, hway2]

/-- Limit evaluation $\lim_{n \to \infty}
\mathrm{H}_n(a D_q)\left\{\frac{1}{(b x, c x; q)_\infty}\right\} =
\frac{(a b c x; q)_\infty}{(b x, c x, a c, a b; q)_\infty}$. -/
theorem tendsto_heineBinomialOp_inv_qPochhammerInf_mul {q a b c x : 𝕜} (hq : ‖q‖ < 1)
    (hab : ‖a * b‖ < 1) (hac : ‖a * c‖ < 1) (hbx : TauCeti.qPochhammerInf (b * x) q ≠ 0)
    (hcx : TauCeti.qPochhammerInf (c * x) q ≠ 0) :
    Filter.Tendsto
        (fun n : ℕ ↦
          heineBinomialOp q a n
            (fun t ↦ (TauCeti.qPochhammerInf (b * t) q * TauCeti.qPochhammerInf (c * t) q)⁻¹) x)
        Filter.atTop
        (nhds (TauCeti.qPochhammerInf (a * b * c * x) q /
          (TauCeti.qPochhammerInf (b * x) q * TauCeti.qPochhammerInf (c * x) q *
            TauCeti.qPochhammerInf (a * c) q * TauCeti.qPochhammerInf (a * b) q))) := by
  let g : ℕ → ℕ → 𝕜 := fun n m ↦
    (TauCeti.qPochhammer (q ^ n) q m * TauCeti.qPochhammer (c * x) q m *
        TauCeti.qPochhammerInf ((q ^ n * a * c) * q ^ m) q /
      TauCeti.qPochhammer q q m) * (a * b) ^ m
  have hfn : ∀ n : ℕ,
      heineBinomialOp q a n
          (fun t ↦ (TauCeti.qPochhammerInf (b * t) q * TauCeti.qPochhammerInf (c * t) q)⁻¹) x =
        (TauCeti.qPochhammerInf (b * x) q * TauCeti.qPochhammerInf (c * x) q *
            TauCeti.qPochhammerInf (a * c) q)⁻¹ * ∑' m : ℕ, g n m := fun n ↦ by
    rw [heineBinomialOp_inv_qPochhammerInf_mul hq hab hac hbx hcx n, phi21_eq_tsum,
      div_eq_mul_inv, mul_assoc, mul_left_comm (TauCeti.qPochhammerInf (q ^ n * a * c) q),
      ← tsum_mul_left]
    congr 1
    refine tsum_congr fun m ↦ ?_
    dsimp [g]
    have hqac_lt : ‖q ^ n * a * c‖ < 1 := by
      rw [mul_assoc, norm_mul, norm_pow]
      exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hq.le)).trans_lt hac
    have hne := TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq hqac_lt
    rw [qPochhammerInf_mul_pow_eq_div hq hne m]
    have hm_ne : TauCeti.qPochhammer (q ^ n * a * c) q m ≠ 0 :=
      left_ne_zero_of_mul ((TauCeti.qPochhammerInf_eq_qPochhammer_mul hq (q ^ n * a * c) m) ▸ hne)
    field_simp [hm_ne]
  let C_q : ℝ := 2 * Real.exp (1 / (1 - ‖q‖)) / ‖TauCeti.qPochhammerInf q q‖
  let C : ℝ := Real.exp (1 / (1 - ‖q‖)) * Real.exp (‖c * x‖ / (1 - ‖q‖)) *
    ((1 + ‖a * c‖) * Real.exp (‖a * c‖ / (1 - ‖q‖))) * C_q
  have hsum_lim : Filter.Tendsto (fun n : ℕ ↦ ∑' m : ℕ, g n m) Filter.atTop
      (nhds (TauCeti.qPochhammerInf (a * b * c * x) q / TauCeti.qPochhammerInf (a * b) q)) := by
    rw [← show (∑' m : ℕ, (TauCeti.qPochhammer (c * x) q m / TauCeti.qPochhammer q q m) *
        (a * b) ^ m) = TauCeti.qPochhammerInf (a * b * c * x) q /
          TauCeti.qPochhammerInf (a * b) q by
      rw [tsum_qBinomial (c * x) hq hab, show c * x * (a * b) = a * b * c * x by ring]]
    refine tendsto_tsum_of_dominated_convergence
      ((summable_geometric_of_lt_one (norm_nonneg _) hab).mul_left C) (fun m ↦ ?_)
      (Filter.Eventually.of_forall fun n m ↦ ?_)
    · have hpow : Filter.Tendsto (fun n : ℕ ↦ (q ^ n * a * c) * q ^ m) Filter.atTop (nhds 0) := by
        simpa using
          (((tendsto_pow_atTop_nhds_zero_of_norm_lt_one hq).mul_const a).mul_const c).mul_const
            (q ^ m)
      have hinf := TauCeti.tendsto_qPochhammerInf_of_tendsto_zero hq hpow
      have h1 : Filter.Tendsto (fun n : ℕ ↦
          (TauCeti.qPochhammer (q ^ n) q m * TauCeti.qPochhammer (c * x) q m *
              TauCeti.qPochhammerInf ((q ^ n * a * c) * q ^ m) q /
            TauCeti.qPochhammer q q m) * (a * b) ^ m) Filter.atTop
          (nhds ((1 * TauCeti.qPochhammer (c * x) q m * 1 / TauCeti.qPochhammer q q m) *
            (a * b) ^ m)) :=
        (((tendsto_qPochhammer_pow_one hq m).mul_const _).mul hinf).div_const _ |>.mul_const _
      rwa [one_mul, mul_one] at h1
    · dsimp [g]
      rw [norm_mul, div_eq_mul_inv, norm_mul, norm_mul, norm_mul, norm_pow]
      have h1 : ‖TauCeti.qPochhammer (q ^ n) q m‖ ≤ Real.exp (1 / (1 - ‖q‖)) :=
        (norm_qPochhammer_le_exp (q ^ n) hq m).trans
          (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right
            (by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hq.le) (sub_pos.mpr hq).le))
      have h2 := norm_qPochhammer_le_exp (c * x) hq m
      have h3 : ‖TauCeti.qPochhammerInf ((q ^ n * a * c) * q ^ m) q‖ ≤
          (1 + ‖a * c‖) * Real.exp (‖a * c‖ / (1 - ‖q‖)) := by
        rw [show (q ^ n * a * c) * q ^ m = (a * c) * q ^ (n + m) by rw [pow_add]; ring]
        exact norm_qPochhammerInf_mul_pow_le hq (a * c) (n + m)
      have h4 := norm_inv_qPochhammer_self_le hq m
      calc
        ‖TauCeti.qPochhammer (q ^ n) q m‖ * ‖TauCeti.qPochhammer (c * x) q m‖ *
            ‖TauCeti.qPochhammerInf ((q ^ n * a * c) * q ^ m) q‖ *
            ‖(TauCeti.qPochhammer q q m)⁻¹‖ * ‖a * b‖ ^ m
            ≤ (Real.exp (1 / (1 - ‖q‖)) * Real.exp (‖c * x‖ / (1 - ‖q‖)) *
                ((1 + ‖a * c‖) * Real.exp (‖a * c‖ / (1 - ‖q‖))) * C_q) * ‖a * b‖ ^ m := by gcongr
        _ = C * ‖a * b‖ ^ m := rfl
  have hlim' := hsum_lim.const_mul
    (TauCeti.qPochhammerInf (b * x) q * TauCeti.qPochhammerInf (c * x) q *
      TauCeti.qPochhammerInf (a * c) q)⁻¹
  rw [show (TauCeti.qPochhammerInf (b * x) q * TauCeti.qPochhammerInf (c * x) q *
        TauCeti.qPochhammerInf (a * c) q)⁻¹ *
      (TauCeti.qPochhammerInf (a * b * c * x) q / TauCeti.qPochhammerInf (a * b) q) =
      TauCeti.qPochhammerInf (a * b * c * x) q /
        (TauCeti.qPochhammerInf (b * x) q * TauCeti.qPochhammerInf (c * x) q *
          TauCeti.qPochhammerInf (a * c) q * TauCeti.qPochhammerInf (a * b) q) by ring] at hlim'
  exact hlim'.congr fun n ↦ (hfn n).symm

end Theorem4

/-! ### Theorem 5 (Repaired): Action on $(c x; q)_\infty / (a x, b x; q)_\infty$ -/

section Theorem5

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]

private lemma qPochhammerInf_div_hasSum_pow {q : 𝕜} (hq : ‖q‖ < 1) (a b c : 𝕜) :
    let R : ℝ := (max (max ‖a‖ ‖b‖) ‖c‖ + 1)⁻¹
    (∀ t : 𝕜, ‖t‖ < R →
      Summable fun l : ℕ ↦
        ‖(∑ m ∈ Finset.range (l + 1),
            QAnalogue.qBinom q l m * hahnPoly m q 0 a b * (-c) ^ (l - m) * q ^ (l - m).choose 2) /
          TauCeti.qPochhammer q q l‖ * ‖t‖ ^ l) ∧
    (∀ t : 𝕜, ‖t‖ < R →
      TauCeti.qPochhammerInf (c * t) q /
          (TauCeti.qPochhammerInf (a * t) q * TauCeti.qPochhammerInf (b * t) q) =
        ∑' l : ℕ,
          ((∑ m ∈ Finset.range (l + 1),
              QAnalogue.qBinom q l m * hahnPoly m q 0 a b * (-c) ^ (l - m) * q ^ (l - m).choose 2) /
            TauCeti.qPochhammer q q l) * t ^ l) := by
  intro R
  have hR_le : R ≤ (max ‖a‖ ‖b‖ + 1 : ℝ)⁻¹ := by
    refine inv_anti₀ (by positivity) ?_
    linarith [le_max_left (max ‖a‖ ‖b‖) ‖c‖]
  obtain ⟨hsum_inv, hf_inv⟩ := inv_qPochhammerInf_mul_hasSum_pow hq a b
  let sigmaEquiv : (Σ l : ℕ, Fin (l + 1)) ≃ ℕ × ℕ :=
    { toFun := fun ⟨l, m⟩ ↦ (m.1, l - m.1)
      invFun := fun ⟨m, j⟩ ↦ ⟨m + j, ⟨m, by omega⟩⟩
      left_inv := fun ⟨l, ⟨m, hm⟩⟩ ↦ by
        have hadd : m + (l - m) = l := by omega
        refine Sigma.ext hadd ?_
        exact (Fin.heq_ext_iff (congrArg (· + 1) hadd)).mpr rfl
      right_inv := fun ⟨m, j⟩ ↦ by
        ext
        · rfl
        · dsimp; omega }
  have hsum_c : ∀ t : 𝕜, ‖t‖ < R →
      Summable fun j : ℕ ↦
        ‖((-c) ^ j * q ^ j.choose 2 / TauCeti.qPochhammer q q j) * t ^ j‖ := fun t _ ↦ by
    refine (summable_norm_euler_qPochhammerInf hq (c * t)).congr fun j ↦ ?_
    simp only [norm_div, norm_mul, norm_pow, mul_pow, show (-c) ^ j = (-1 : 𝕜) ^ j * c ^ j by
      rw [← neg_one_mul, mul_pow]]
    ring
  have hprod_sum : ∀ t : 𝕜, ‖t‖ < R →
      Summable fun p : ℕ × ℕ ↦
        ((hahnPoly p.1 q 0 a b / TauCeti.qPochhammer q q p.1) * t ^ p.1) *
          (((-c) ^ p.2 * q ^ p.2.choose 2 / TauCeti.qPochhammer q q p.2) * t ^ p.2) :=
    fun t ht ↦ by
      have ha_s : Summable fun m : ℕ ↦
          ‖(hahnPoly m q 0 a b / TauCeti.qPochhammer q q m) * t ^ m‖ :=
        (hsum_inv t (ht.trans_le hR_le)).congr fun m ↦ by rw [norm_mul, norm_pow]
      have hp_norm : Summable fun p : ℕ × ℕ ↦
          ‖((hahnPoly p.1 q 0 a b / TauCeti.qPochhammer q q p.1) * t ^ p.1) *
            (((-c) ^ p.2 * q ^ p.2.choose 2 / TauCeti.qPochhammer q q p.2) * t ^ p.2)‖ :=
        (ha_s.mul_of_nonneg (hsum_c t ht) (fun _ ↦ norm_nonneg _)
          (fun _ ↦ norm_nonneg _)).congr fun p ↦ by simp only [norm_mul]
      exact hp_norm.of_norm
  refine ⟨fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · have ha_s : Summable fun m : ℕ ↦
        ‖(hahnPoly m q 0 a b / TauCeti.qPochhammer q q m) * t ^ m‖ :=
      (hsum_inv t (ht.trans_le hR_le)).congr fun m ↦ by rw [norm_mul, norm_pow]
    have hp_norm : Summable fun p : ℕ × ℕ ↦
        ‖((hahnPoly p.1 q 0 a b / TauCeti.qPochhammer q q p.1) * t ^ p.1) *
          (((-c) ^ p.2 * q ^ p.2.choose 2 / TauCeti.qPochhammer q q p.2) * t ^ p.2)‖ :=
      (ha_s.mul_of_nonneg (hsum_c t ht) (fun _ ↦ norm_nonneg _)
        (fun _ ↦ norm_nonneg _)).congr fun p ↦ by simp only [norm_mul]
    have hsigma : Summable fun s : (Σ l : ℕ, Fin (l + 1)) ↦
        ‖((hahnPoly (sigmaEquiv s).1 q 0 a b / TauCeti.qPochhammer q q (sigmaEquiv s).1) *
              t ^ (sigmaEquiv s).1) *
            (((-c) ^ (sigmaEquiv s).2 * q ^ (sigmaEquiv s).2.choose 2 /
                TauCeti.qPochhammer q q (sigmaEquiv s).2) * t ^ (sigmaEquiv s).2)‖ :=
      sigmaEquiv.summable_iff.mpr hp_norm
    rw [summable_sigma_of_nonneg (fun _ ↦ norm_nonneg _)] at hsigma
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun l ↦ ?_) hsigma.2
    have hfib : ((∑ m ∈ Finset.range (l + 1),
          QAnalogue.qBinom q l m * hahnPoly m q 0 a b * (-c) ^ (l - m) * q ^ (l - m).choose 2) /
          TauCeti.qPochhammer q q l) * t ^ l =
        ∑ m ∈ Finset.range (l + 1),
          ((hahnPoly m q 0 a b / TauCeti.qPochhammer q q m) * t ^ m) *
            (((-c) ^ (l - m) * q ^ (l - m).choose 2 / TauCeti.qPochhammer q q (l - m)) *
              t ^ (l - m)) := by
      rw [Finset.sum_div, Finset.sum_mul]
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      have hml : m ≤ l := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
      have hqm := qPochhammer_self_ne_zero_of_norm_lt_one hq m
      have hqlm := qPochhammer_self_ne_zero_of_norm_lt_one hq (l - m)
      have hql := qPochhammer_self_ne_zero_of_norm_lt_one hq l
      rw [qBinom_eq_qPochhammer_div_of_norm_lt_one hq hml,
        show t ^ l = t ^ m * t ^ (l - m) by rw [← pow_add, Nat.add_sub_cancel' hml]]
      field_simp [hqm, hqlm, hql]
    rw [← norm_pow, ← norm_mul, hfib, tsum_fintype]
    dsimp [sigmaEquiv]
    rw [Fin.sum_univ_eq_sum_range (fun m ↦
      ‖((hahnPoly m q 0 a b / TauCeti.qPochhammer q q m) * t ^ m) *
        (((-c) ^ (l - m) * q ^ (l - m).choose 2 / TauCeti.qPochhammer q q (l - m)) *
          t ^ (l - m))‖) (l + 1)]
    exact norm_sum_le _ _
  · have hct : TauCeti.qPochhammerInf (c * t) q =
        ∑' j : ℕ, ((-c) ^ j * q ^ j.choose 2 / TauCeti.qPochhammer q q j) * t ^ j := by
      rw [← tsum_euler_qPochhammerInf hq (c * t)]
      refine tsum_congr fun j ↦ ?_
      rw [mul_pow, show (-c) ^ j = (-1 : 𝕜) ^ j * c ^ j by rw [← neg_one_mul, mul_pow]]
      ring
    have ha_s : Summable fun m : ℕ ↦
        ‖(hahnPoly m q 0 a b / TauCeti.qPochhammer q q m) * t ^ m‖ :=
      (hsum_inv t (ht.trans_le hR_le)).congr fun m ↦ by rw [norm_mul, norm_pow]
    rw [div_eq_mul_inv, mul_comm, hf_inv t (ht.trans_le hR_le), hct,
      tsum_mul_tsum_of_summable_norm ha_s (hsum_c t ht)]
    have hsigma : Summable fun s : (Σ l : ℕ, Fin (l + 1)) ↦
        ((hahnPoly (sigmaEquiv s).1 q 0 a b / TauCeti.qPochhammer q q (sigmaEquiv s).1) *
            t ^ (sigmaEquiv s).1) *
          (((-c) ^ (sigmaEquiv s).2 * q ^ (sigmaEquiv s).2.choose 2 /
              TauCeti.qPochhammer q q (sigmaEquiv s).2) * t ^ (sigmaEquiv s).2) :=
      sigmaEquiv.summable_iff.mpr (hprod_sum t ht)
    rw [← sigmaEquiv.tsum_eq, hsigma.tsum_sigma' (fun _ ↦ Summable.of_finite)]
    refine tsum_congr fun l ↦ ?_
    rw [tsum_fintype]
    dsimp [sigmaEquiv]
    rw [Fin.sum_univ_eq_sum_range (fun m ↦
      ((hahnPoly m q 0 a b / TauCeti.qPochhammer q q m) * t ^ m) *
        (((-c) ^ (l - m) * q ^ (l - m).choose 2 / TauCeti.qPochhammer q q (l - m)) *
          t ^ (l - m))) (l + 1), Finset.sum_div, Finset.sum_mul]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hml : m ≤ l := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
    have hqm := qPochhammer_self_ne_zero_of_norm_lt_one hq m
    have hqlm := qPochhammer_self_ne_zero_of_norm_lt_one hq (l - m)
    have hql := qPochhammer_self_ne_zero_of_norm_lt_one hq l
    rw [qBinom_eq_qPochhammer_div_of_norm_lt_one hq hml,
      show t ^ l = t ^ m * t ^ (l - m) by rw [← pow_add, Nat.add_sub_cancel' hml]]
    field_simp [hqm, hqlm, hql]

private lemma iterate_chenLiuDeriv_qPochhammerInf_div_zero {q : 𝕜} (hq : ‖q‖ < 1)
    (a b c : 𝕜) (l : ℕ) :
    (chenLiuDeriv q)^[l]
        (fun t ↦ TauCeti.qPochhammerInf (c * t) q /
          (TauCeti.qPochhammerInf (a * t) q * TauCeti.qPochhammerInf (b * t) q)) 0 =
      ∑ m ∈ Finset.range (l + 1),
        QAnalogue.qBinom q l m * hahnPoly m q 0 a b * (-c) ^ (l - m) * q ^ (l - m).choose 2 := by
  have hR : 0 < (max (max ‖a‖ ‖b‖) ‖c‖ + 1 : ℝ)⁻¹ := inv_pos.mpr (by positivity)
  obtain ⟨hsum, hf⟩ := qPochhammerInf_div_hasSum_pow hq a b c
  have h0 := iterate_chenLiuDeriv_zero_of_hasSum_pow hq.le hR hsum hf l
  rw [h0, mul_div_cancel₀ _ (qPochhammer_self_ne_zero_of_norm_lt_one hq l)]

omit [CompleteSpace 𝕜] in
private lemma theorem5_zero_q_sum (l : ℕ) (a b c x : 𝕜) :
    ∑ m ∈ Finset.range (l + 1),
        QAnalogue.qBinom (0 : 𝕜) l m * hahnPoly m 0 (b * x) a b * (-c) ^ (l - m) *
          (0 : 𝕜) ^ (l - m).choose 2 =
      if l = 0 then 1 else hahnPoly l 0 (b * x) a b - c * hahnPoly (l - 1) 0 (b * x) a b := by
  cases l with
  | zero => simp
  | succ l =>
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    have hzero :
        ∑ m ∈ Finset.range l,
            QAnalogue.qBinom (0 : 𝕜) (l + 1) m * hahnPoly m 0 (b * x) a b *
              (-c) ^ (l + 1 - m) * (0 : 𝕜) ^ (l + 1 - m).choose 2 = 0 := by
      refine Finset.sum_eq_zero fun m hm ↦ ?_
      have hml : m < l := Finset.mem_range.mp hm
      have hch : (l + 1 - m).choose 2 ≠ 0 := by
        rw [Nat.choose_two_right]
        have h2 : 2 ≤ l + 1 - m := by omega
        have h1 : 1 ≤ l + 1 - m - 1 := by omega
        have hprod : 2 ≤ (l + 1 - m) * (l + 1 - m - 1) := Nat.mul_le_mul h2 h1
        exact Nat.ne_of_gt (Nat.div_pos hprod (by omega))
      rw [zero_pow hch, mul_zero]
    have h1 : QAnalogue.qBinom (0 : 𝕜) (l + 1) l = 1 := by
      rw [qBinom_zero_left_eq, ite_eq_left_iff]; intro h; exact False.elim (h (Nat.le_succ l))
    have h2 : QAnalogue.qBinom (0 : 𝕜) (l + 1) (l + 1) = 1 := QAnalogue.qBinom_self 0 (l + 1)
    rw [hzero, zero_add, h1, h2, Nat.sub_self, show l + 1 - l = 1 by omega]
    simp only [show Nat.choose 1 2 = 0 by decide, show Nat.choose 0 2 = 0 by decide,
      pow_zero, pow_one, mul_one, one_mul]
    ring

/-- Iterated Chen--Liu derivative of $(c t; q)_\infty / ((a t; q)_\infty (b t; q)_\infty)$ for
$\lVert q \rVert < 1$, valid for **all** $q, a, b, c, x \in \mathbb{k}$ with $(a x; q)_\infty \ne 0$
and $(b x; q)_\infty \ne 0$ (including $x = 0$ and $q = 0$):
$D_q^l\left\{\frac{(c t; q)_\infty}{(a t, b t; q)_\infty}\right\}(x) =
\frac{(c q^l x; q)_\infty}{(a x, b x; q)_\infty}
\sum_{m=0}^l \binom{l}{m}_q \Phi_m^{(b x)}(a, b \mid q) (-c)^{l - m} q^{\binom{l - m}{2}}$. -/
theorem iterate_chenLiuDeriv_qPochhammerInf_div {q : 𝕜} (hq : ‖q‖ < 1) (a b c : 𝕜) (l : ℕ)
    {x : 𝕜} (hax : TauCeti.qPochhammerInf (a * x) q ≠ 0)
    (hbx : TauCeti.qPochhammerInf (b * x) q ≠ 0) :
    (chenLiuDeriv q)^[l]
        (fun t ↦ TauCeti.qPochhammerInf (c * t) q /
          (TauCeti.qPochhammerInf (a * t) q * TauCeti.qPochhammerInf (b * t) q)) x =
      (TauCeti.qPochhammerInf (c * q ^ l * x) q /
          (TauCeti.qPochhammerInf (a * x) q * TauCeti.qPochhammerInf (b * x) q)) *
        ∑ m ∈ Finset.range (l + 1),
          QAnalogue.qBinom q l m * hahnPoly m q (b * x) a b * (-c) ^ (l - m) *
            q ^ (l - m).choose 2 := by
  by_cases hx : x = 0
  · subst hx
    simpa using iterate_chenLiuDeriv_qPochhammerInf_div_zero hq a b c l
  · by_cases hq0 : q = 0
    · subst hq0
      induction l with
      | zero => simp
      | succ l ih =>
        rw [Function.iterate_succ_apply', chenLiuDeriv_of_ne_zero hx, ih, zero_mul,
          iterate_chenLiuDeriv_qPochhammerInf_div_zero hq a b c l,
          theorem5_zero_q_sum (l + 1) a b c x,
          show (∑ m ∈ Finset.range (l + 1),
              QAnalogue.qBinom (0 : 𝕜) l m * hahnPoly m 0 0 a b * (-c) ^ (l - m) *
                (0 : 𝕜) ^ (l - m).choose 2) =
            if l = 0 then 1 else hahnPoly l 0 0 a b - c * hahnPoly (l - 1) 0 0 a b by
            simpa only [mul_zero] using theorem5_zero_q_sum l a b c 0,
          theorem5_zero_q_sum l a b c x]
        simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel,
          zero_pow (Nat.succ_ne_zero l), mul_zero, zero_mul,
          TauCeti.qPochhammerInf_zero_right] at hax hbx ⊢
        cases l with
        | zero =>
          have hstep0 := hahnPoly_zero_q_step 0 a b hx
          rw [← hstep0]
          simp only [↓reduceIte, pow_zero, mul_one, hahnPoly_zero]
          have hD : (1 - a * x) * (1 - b * x) ≠ 0 := mul_ne_zero hax hbx
          generalize (1 - a * x) * (1 - b * x) = D at hD ⊢
          field_simp [hx, hD]
          ring
        | succ m =>
          simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
          have hstep1 := hahnPoly_zero_q_step (m + 1) a b hx
          have hstep0 := hahnPoly_zero_q_step m a b hx
          rw [← hstep1, ← hstep0]
          have hD : (1 - a * x) * (1 - b * x) ≠ 0 := mul_ne_zero hax hbx
          generalize (1 - a * x) * (1 - b * x) = D at hD ⊢
          field_simp [hx, hD]
          ring
    · have hfun : (fun t : 𝕜 ↦ TauCeti.qPochhammerInf (c * t) q /
            (TauCeti.qPochhammerInf (a * t) q * TauCeti.qPochhammerInf (b * t) q)) =
          fun t : 𝕜 ↦
            (TauCeti.qPochhammerInf (a * t) q * TauCeti.qPochhammerInf (b * t) q)⁻¹ *
              TauCeti.qPochhammerInf (c * t) q := by
        ext t; exact div_eq_inv_mul _ _
      rw [hfun, chenLiuDeriv_leibniz_repaired hq0 l _ _ hx, Finset.mul_sum]
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      have hml : m ≤ l := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
      rw [iterate_chenLiuDeriv_inv_qPochhammerInf_mul hq a b m hax hbx,
        iterate_chenLiuDeriv_qPochhammerInf hq c (l - m) (q ^ m * x),
        show c * q ^ (l - m) * (q ^ m * x) = c * q ^ l * x by
          rw [mul_assoc c (q ^ (l - m)), ← mul_assoc (q ^ (l - m)), ← pow_add,
            Nat.sub_add_cancel hml, mul_assoc]]
      ring

/-- Series evaluation of $\mathrm{H}_n(d D_q)\left\{\frac{(c x; q)_\infty}
{(a x, b x; q)_\infty}\right\}$ without nonvanishing hypotheses on $(c x; q)_\infty$, valid for
all $c, x \in \mathbb{k}$ with $\lVert q \rVert < 1$, $\lVert d a \rVert < 1$,
$\lVert d b \rVert < 1$, $(a x; q)_\infty \ne 0$, and $(b x; q)_\infty \ne 0$. -/
theorem heineBinomialOp_qPochhammerInf_div_eq_tsum {q a b c d x : 𝕜} (hq : ‖q‖ < 1)
    (hda : ‖d * a‖ < 1) (hdb : ‖d * b‖ < 1) (hax : TauCeti.qPochhammerInf (a * x) q ≠ 0)
    (hbx : TauCeti.qPochhammerInf (b * x) q ≠ 0) (n : ℕ) :
    Summable (fun l : ℕ ↦
        heineWeight q n l * d ^ l *
          (chenLiuDeriv q)^[l]
            (fun t ↦ TauCeti.qPochhammerInf (c * t) q /
              (TauCeti.qPochhammerInf (a * t) q * TauCeti.qPochhammerInf (b * t) q)) x) ∧
      heineBinomialOp q d n
          (fun t ↦ TauCeti.qPochhammerInf (c * t) q /
            (TauCeti.qPochhammerInf (a * t) q * TauCeti.qPochhammerInf (b * t) q)) x =
        (TauCeti.qPochhammerInf (a * x) q * TauCeti.qPochhammerInf (b * x) q)⁻¹ *
          ∑' l : ℕ,
            heineWeight q n l * TauCeti.qPochhammerInf (c * q ^ l * x) q * d ^ l *
              ∑ m ∈ Finset.range (l + 1),
                QAnalogue.qBinom q l m * hahnPoly m q (b * x) a b * (-c) ^ (l - m) *
                  q ^ (l - m).choose 2 := by
  let M : ℝ := max ‖d * a‖ ‖d * b‖
  have hM_nn : 0 ≤ M := le_trans (norm_nonneg _) (le_max_left _ _)
  have hM_lt : M < 1 := max_lt hda hdb
  let C_w : ℝ := Real.exp (1 / (1 - ‖q‖)) *
    (2 * Real.exp (1 / (1 - ‖q‖)) / ‖TauCeti.qPochhammerInf q q‖)
  let C_B : ℝ := 2 * Real.exp (2 / (1 - ‖q‖)) / ‖TauCeti.qPochhammerInf q q‖
  let K_H : ℝ := 2 * Real.exp ((2 + ‖b * x‖) / (1 - ‖q‖)) / ‖TauCeti.qPochhammerInf q q‖
  let C_P : ℝ := (1 + ‖c * x‖) * Real.exp (‖c * x‖ / (1 - ‖q‖))
  let K : ℝ := C_w * ‖(TauCeti.qPochhammerInf (a * x) q * TauCeti.qPochhammerInf (b * x) q)⁻¹‖ *
    C_P * C_B * K_H
  have hK_nn : 0 ≤ K := by dsimp [K, C_w, C_B, K_H, C_P]; positivity
  let G : ℕ × ℕ → ℝ := fun p ↦ K * ((p.1 + 1 : ℝ) * M ^ p.1) * (‖q‖ ^ p.2.choose 2 * ‖d * -c‖ ^ p.2)
  have hG_sum : Summable G := by
    have h1 := (summable_succ_mul_pow_real hM_nn hM_lt).mul_left K
    have h2 := summable_pow_choose_two_mul_pow hq (d * -c)
    exact (h1.mul_of_nonneg h2 (fun _ ↦ by positivity) (fun _ ↦ by positivity)).congr fun p ↦ by
      ring
  let sigmaEquiv : (Σ l : ℕ, Fin (l + 1)) ≃ ℕ × ℕ :=
    { toFun := fun ⟨l, m⟩ ↦ (m.1, l - m.1)
      invFun := fun ⟨m, j⟩ ↦ ⟨m + j, ⟨m, by omega⟩⟩
      left_inv := fun ⟨l, ⟨m, hm⟩⟩ ↦ by
        have hadd : m + (l - m) = l := by omega
        refine Sigma.ext hadd ?_
        exact (Fin.heq_ext_iff (congrArg (· + 1) hadd)).mpr rfl
      right_inv := fun ⟨m, j⟩ ↦ by
        ext
        · rfl
        · dsimp; omega }
  have hsigma : Summable fun s : (Σ l : ℕ, Fin (l + 1)) ↦ G (sigmaEquiv s) :=
    sigmaEquiv.summable_iff.mpr hG_sum
  rw [summable_sigma_of_nonneg (fun _ ↦ by dsimp [G]; positivity)] at hsigma
  have hterm : ∀ l : ℕ,
      heineWeight q n l * d ^ l *
          (chenLiuDeriv q)^[l]
            (fun t ↦ TauCeti.qPochhammerInf (c * t) q /
              (TauCeti.qPochhammerInf (a * t) q * TauCeti.qPochhammerInf (b * t) q)) x =
        (TauCeti.qPochhammerInf (a * x) q * TauCeti.qPochhammerInf (b * x) q)⁻¹ *
          (heineWeight q n l * TauCeti.qPochhammerInf (c * q ^ l * x) q * d ^ l *
            ∑ m ∈ Finset.range (l + 1),
              QAnalogue.qBinom q l m * hahnPoly m q (b * x) a b * (-c) ^ (l - m) *
                q ^ (l - m).choose 2) := fun l ↦ by
    rw [iterate_chenLiuDeriv_qPochhammerInf_div hq a b c l hax hbx, div_eq_mul_inv]
    ring
  have hsum_rhs : Summable fun l : ℕ ↦
      heineWeight q n l * TauCeti.qPochhammerInf (c * q ^ l * x) q * d ^ l *
        ∑ m ∈ Finset.range (l + 1),
          QAnalogue.qBinom q l m * hahnPoly m q (b * x) a b * (-c) ^ (l - m) *
            q ^ (l - m).choose 2 := by
    refine Summable.of_norm_bounded (hsigma.2.div_const
      ‖(TauCeti.qPochhammerInf (a * x) q * TauCeti.qPochhammerInf (b * x) q)⁻¹‖) fun l ↦ ?_
    have hden_pos : 0 < ‖(TauCeti.qPochhammerInf (a * x) q * TauCeti.qPochhammerInf (b * x) q)⁻¹‖ :=
      norm_pos_iff.mpr (inv_ne_zero (mul_ne_zero hax hbx))
    rw [le_div_iff₀ hden_pos, tsum_fintype]
    dsimp [sigmaEquiv]
    rw [Fin.sum_univ_eq_sum_range (fun m ↦ G (m, l - m)) (l + 1)]
    have h1 := norm_heineWeight_le hq n l
    have h2 : ‖TauCeti.qPochhammerInf (c * q ^ l * x) q‖ ≤ C_P := by
      rw [show c * q ^ l * x = (c * x) * q ^ l by ring]
      exact norm_qPochhammerInf_mul_pow_le hq (c * x) l
    set A : ℝ := ‖(TauCeti.qPochhammerInf (a * x) q * TauCeti.qPochhammerInf (b * x) q)⁻¹‖ *
      (‖heineWeight q n l‖ * ‖TauCeti.qPochhammerInf (c * q ^ l * x) q‖ * ‖d‖ ^ l)
    have hA : 0 ≤ A := by positivity
    calc
      ‖heineWeight q n l * TauCeti.qPochhammerInf (c * q ^ l * x) q * d ^ l *
          ∑ m ∈ Finset.range (l + 1),
            QAnalogue.qBinom q l m * hahnPoly m q (b * x) a b * (-c) ^ (l - m) *
              q ^ (l - m).choose 2‖ *
          ‖(TauCeti.qPochhammerInf (a * x) q * TauCeti.qPochhammerInf (b * x) q)⁻¹‖
          = A * ‖∑ m ∈ Finset.range (l + 1),
              QAnalogue.qBinom q l m * hahnPoly m q (b * x) a b * (-c) ^ (l - m) *
                q ^ (l - m).choose 2‖ := by
            rw [norm_mul, norm_mul, norm_mul, norm_pow]; dsimp [A]; ring
      _ ≤ A * ∑ m ∈ Finset.range (l + 1),
            ‖QAnalogue.qBinom q l m * hahnPoly m q (b * x) a b * (-c) ^ (l - m) *
              q ^ (l - m).choose 2‖ := mul_le_mul_of_nonneg_left (norm_sum_le _ _) hA
      _ = ∑ m ∈ Finset.range (l + 1),
            A * ‖QAnalogue.qBinom q l m * hahnPoly m q (b * x) a b * (-c) ^ (l - m) *
              q ^ (l - m).choose 2‖ := Finset.mul_sum _ _ _
      _ ≤ ∑ m ∈ Finset.range (l + 1), G (m, l - m) := by
          refine Finset.sum_le_sum fun m hm ↦ ?_
          have hml : m ≤ l := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
          have hb_le := norm_qBinom_le hq l m
          have hh_le := norm_hahnPoly_le hq (b * x) a b m
          have hmax : ‖d‖ ^ m * max ‖a‖ ‖b‖ ^ m ≤ M ^ m := by
            rw [← mul_pow]
            refine pow_le_pow_left₀ (by positivity) ?_ m
            rw [mul_max_of_nonneg _ _ (norm_nonneg d), ← norm_mul, ← norm_mul]
          dsimp [A]
          rw [norm_mul, norm_mul, norm_mul, norm_pow, norm_pow,
            show ‖d‖ ^ l = ‖d‖ ^ m * ‖d‖ ^ (l - m) by rw [← pow_add, Nat.add_sub_cancel' hml]]
          calc
            ‖(TauCeti.qPochhammerInf (a * x) q * TauCeti.qPochhammerInf (b * x) q)⁻¹‖ *
                (‖heineWeight q n l‖ * ‖TauCeti.qPochhammerInf (c * q ^ l * x) q‖ *
                  (‖d‖ ^ m * ‖d‖ ^ (l - m))) *
                (‖QAnalogue.qBinom q l m‖ * ‖hahnPoly m q (b * x) a b‖ * ‖-c‖ ^ (l - m) *
                  ‖q‖ ^ (l - m).choose 2)
                ≤ ‖(TauCeti.qPochhammerInf (a * x) q * TauCeti.qPochhammerInf (b * x) q)⁻¹‖ *
                    (C_w * C_P * (‖d‖ ^ m * ‖d‖ ^ (l - m))) *
                    (C_B * (K_H * (m + 1 : ℝ) * max ‖a‖ ‖b‖ ^ m) * ‖-c‖ ^ (l - m) *
                      ‖q‖ ^ (l - m).choose 2) := by gcongr
            _ = K * ((m + 1 : ℝ) * (‖d‖ ^ m * max ‖a‖ ‖b‖ ^ m)) *
                  (‖q‖ ^ (l - m).choose 2 * (‖d‖ * ‖-c‖) ^ (l - m)) := by
                rw [mul_pow]; dsimp [K, C_w, C_B, K_H, C_P]; ring
            _ ≤ G (m, l - m) := by
                dsimp [G]
                rw [norm_mul]
                exact mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hmax (by positivity)) hK_nn)
                  (by positivity)
  refine ⟨(hsum_rhs.mul_left _).congr fun l ↦ (hterm l).symm, ?_⟩
  rw [heineBinomialOp_def]
  simp_rw [hterm]
  rw [tsum_mul_left]

/-- Action of $\mathrm{H}_n(d D_q)$ on the quotient kernel $(c x; q)_\infty / (a x, b x; q)_\infty$:
for $\lVert q \rVert < 1$, $\lVert d a \rVert < 1$, $\lVert d b \rVert < 1$,
$(a x; q)_\infty \ne 0$, $(b x; q)_\infty \ne 0$, and $(c x; q)_\infty \ne 0$,
$\mathrm{H}_n(d D_q)\left\{\frac{(c x; q)_\infty}{(a x, b x; q)_\infty}\right\} =
\frac{(c x; q)_\infty}{(a x, b x; q)_\infty}
\sum_{l=0}^\infty \frac{(q^n; q)_l}{(q, c x; q)_l} d^l
\sum_{m=0}^l \binom{l}{m}_q \Phi_m^{(b x)}(a, b \mid q) (-c)^{l - m} q^{\binom{l - m}{2}}$,
with the defining operator series converging unconditionally. -/
theorem heineBinomialOp_qPochhammerInf_div_repaired {q a b c d x : 𝕜} (hq : ‖q‖ < 1)
    (hda : ‖d * a‖ < 1) (hdb : ‖d * b‖ < 1) (hax : TauCeti.qPochhammerInf (a * x) q ≠ 0)
    (hbx : TauCeti.qPochhammerInf (b * x) q ≠ 0) (hcx : TauCeti.qPochhammerInf (c * x) q ≠ 0)
    (n : ℕ) :
    Summable (fun l : ℕ ↦
        heineWeight q n l * d ^ l *
          (chenLiuDeriv q)^[l]
            (fun t ↦ TauCeti.qPochhammerInf (c * t) q /
              (TauCeti.qPochhammerInf (a * t) q * TauCeti.qPochhammerInf (b * t) q)) x) ∧
      heineBinomialOp q d n
          (fun t ↦ TauCeti.qPochhammerInf (c * t) q /
            (TauCeti.qPochhammerInf (a * t) q * TauCeti.qPochhammerInf (b * t) q)) x =
        (TauCeti.qPochhammerInf (c * x) q /
            (TauCeti.qPochhammerInf (a * x) q * TauCeti.qPochhammerInf (b * x) q)) *
          ∑' l : ℕ,
            (TauCeti.qPochhammer (q ^ n) q l /
                (TauCeti.qPochhammer q q l * TauCeti.qPochhammer (c * x) q l)) * d ^ l *
              ∑ m ∈ Finset.range (l + 1),
                QAnalogue.qBinom q l m * hahnPoly m q (b * x) a b * (-c) ^ (l - m) *
                  q ^ (l - m).choose 2 := by
  obtain ⟨hsum, heq⟩ := heineBinomialOp_qPochhammerInf_div_eq_tsum hq hda hdb hax hbx (c := c) n
  refine ⟨hsum, ?_⟩
  rw [heq, div_eq_mul_inv, mul_comm (TauCeti.qPochhammerInf (c * x) q), mul_assoc]
  congr 1
  rw [← tsum_mul_left]
  refine tsum_congr fun l ↦ ?_
  rw [heineWeight_eq_qPochhammer_div_of_norm_lt_one hq n l,
    show c * q ^ l * x = (c * x) * q ^ l by ring, qPochhammerInf_mul_pow_eq_div hq hcx l]
  ring

end Theorem5

end Papers.arxiv_2410_18058
