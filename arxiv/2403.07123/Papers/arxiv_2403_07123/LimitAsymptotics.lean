module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mümün Can, Levent Kargın, Mehmet Cenkci,
   Ayhan Dil, "On certain harmonic zeta functions", arXiv:2403.07123,
   https://arxiv.org/abs/2403.07123. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_07123.Defs
public import Papers.arxiv_2403_07123.HurwitzZetaPos

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.NumberTheory.AbelSummation
import Papers.arxiv_2403_07123.HankelContinuation

/-!
# Abel Summation and Partial-Sum Asymptotics for $A_n(k)$

This module establishes Abel's summation formula, elementary bounds, the exact partial-sum
identity for $A_n(k)$, quantitative asymptotic expansions for $H_N$ and $H_N(a)$, and the
logarithmic error estimate for $E(x, k)$, together with measurability, piecewise continuity, and
integrability APIs for downstream Mellin-integral applications:

- `abel_summation_formula`, `abel_summation_formula_one`, `abel_summation_formula_one_real`:
  Abel summation over $(\alpha, x]$ and the $\alpha = 1$ specialization starting at $n = 1$.
- `periodicHarmonic_le_harmonic`, `isBigO_periodicHarmonic_log`:
  comparison $A_n(k) \le H_n$ and asymptotic bound $A_n(k) = O(\log n)$.
- `sum_Icc_periodicHarmonic_mul`: exact identity for $\sum_{n=1}^{kN} A_n(k)$ in terms of
  $H_{kN}$ and shifted harmonic numbers $H_{N-1}(m / k)$.
- `abs_harmonic_sub_log_sub_gamma_le`, `isBigO_harmonic_sub_log_sub_gamma`,
  `abs_shiftedHarmonic_sub_log_sub_stieltjesConst_le`,
  `isBigO_shiftedHarmonic_sub_log_sub_stieltjesConst`: quantitative $O(N^{-1})$ and
  $O((N + a)^{-1})$ remainder bounds for $H_N$ and $H_N(a)$.
- `lemma_lemAnk`: asymptotic estimate $E(x, k) = O(\log x)$ as $x \to \infty$ for $k \ge 1$.
- `sum_Icc_floor_periodicHarmonic_measurable`, `asympError_measurable`, `continuousOn_asympError`,
  `continuousOn_asympError_Ioo`, `locallyIntegrableOn_sum_Icc_periodicHarmonic`,
  `locallyIntegrableOn_asympError`, `locallyIntegrableOn_ofReal_asympError`,
  `locallyIntegrableOn_continuousOn_mul_asympError`,
  `integrableOn_rpow_mul_asympError_Ioi`, `integrableOn_rpow_mul_sum_Icc_periodicHarmonic_Ioi`:
  measurability, piecewise continuity on $[n, n + 1)$, local integrability on $[1, \infty)$, and
  improper integrability against $t^{-s-1}$ on $(1, \infty)$.

## Source correspondence (`C_H_Zeta.tex`)

- Lemma `lem1` (L1157–1168): `abel_summation_formula`, `abel_summation_formula_one`.
- Lemma `lemAnk` (L1182–1258) and Eq. `(5)` (L1260–1265): `sum_Icc_periodicHarmonic_mul`,
  `isBigO_harmonic_sub_log_sub_gamma`, `isBigO_shiftedHarmonic_sub_log_sub_stieltjesConst`,
  `lemma_lemAnk`.

## Formalization notes

The statement of Lemma `lemAnk` holds, while intermediate proof equations at L1214, L1228, and
L1244–1245 contain coefficient discrepancies repaired here via `sum_Icc_periodicHarmonic_mul`.
-/

public section

open Complex Real Filter MeasureTheory Finset
open scoped Topology

namespace Papers.arxiv_2403_07123

/-! ### 1. Abel Summation Formula -/

private lemma sum_Icc_zero_eq_sum_Icc_one {α : Type*} [AddCommMonoid α] (g : ℕ → α)
    (hg0 : g 0 = 0) (N : ℕ) :
    ∑ n ∈ Finset.Icc 0 N, g n = ∑ n ∈ Finset.Icc 1 N, g n := by
  rw [Finset.Icc_eq_cons_Ioc (Nat.zero_le N), Finset.sum_cons, hg0, zero_add,
    ← Finset.Icc_add_one_left_eq_Ioc, zero_add]

/-- Abel's summation formula over $(\alpha, x]$ for complex-valued sequences and functions:
for $0 \le \alpha \le x$ and $v : \mathbb{R} \to \mathbb{C}$ differentiable on $[\alpha, x]$ with
integrable derivative,
$\sum_{\lfloor \alpha \rfloor < n \le \lfloor x \rfloor} b_n v(n) =
v(x)\sum_{0 \le n \le \lfloor x \rfloor} b_n
- v(\alpha)\sum_{0 \le n \le \lfloor \alpha \rfloor} b_n
- \int_\alpha^x v'(t)\bigl(\sum_{0 \le n \le \lfloor t \rfloor} b_n\bigr)\,\mathrm{d}t$. -/
theorem abel_summation_formula (b : ℕ → ℂ) (v : ℝ → ℂ) {α x : ℝ} (hα : 0 ≤ α) (hx : α ≤ x)
    (hv_diff : ∀ t ∈ Set.Icc α x, DifferentiableAt ℝ v t)
    (hv_int : IntegrableOn (deriv v) (Set.Icc α x)) :
    ∑ n ∈ Finset.Ioc ⌊α⌋₊ ⌊x⌋₊, b n * v n =
      v x * (∑ n ∈ Finset.Icc 0 ⌊x⌋₊, b n) - v α * (∑ n ∈ Finset.Icc 0 ⌊α⌋₊, b n) -
        ∫ t in Set.Ioc α x, deriv v t * (∑ n ∈ Finset.Icc 0 ⌊t⌋₊, b n) := by
  have hcongr : ∑ n ∈ Finset.Ioc ⌊α⌋₊ ⌊x⌋₊, b n * v n =
      ∑ n ∈ Finset.Ioc ⌊α⌋₊ ⌊x⌋₊, v n * b n :=
    Finset.sum_congr rfl fun n _ ↦ mul_comm (b n) (v n)
  rw [hcongr]
  exact sum_mul_eq_sub_sub_integral_mul b hα hx hv_diff hv_int

/-- Abel's summation formula starting at $n = 1$ ($\alpha = 1$) for sequences with $b_0 = 0$:
for $v : \mathbb{R} \to \mathbb{C}$ differentiable on $[1, x]$ with integrable derivative,
$\sum_{1 \le n \le \lfloor x \rfloor} b_n v(n) =
v(x)\sum_{1 \le n \le \lfloor x \rfloor} b_n -
\int_1^x v'(t)\bigl(\sum_{1 \le n \le \lfloor t \rfloor} b_n\bigr)\,\mathrm{d}t$. -/
theorem abel_summation_formula_one (b : ℕ → ℂ) (v : ℝ → ℂ) (hb0 : b 0 = 0) (x : ℝ)
    (hv_diff : ∀ t ∈ Set.Icc 1 x, DifferentiableAt ℝ v t)
    (hv_int : IntegrableOn (deriv v) (Set.Icc 1 x)) :
    ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, b n * v n =
      v x * (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, b n) -
        ∫ t in Set.Ioc 1 x, deriv v t * (∑ n ∈ Finset.Icc 1 ⌊t⌋₊, b n) := by
  have hlhs : ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, b n * v n =
      ∑ n ∈ Finset.Icc 0 ⌊x⌋₊, v n * b n := by
    rw [sum_Icc_zero_eq_sum_Icc_one (fun n ↦ v n * b n) (by simp [hb0])]
    exact Finset.sum_congr rfl fun n _ ↦ mul_comm (b n) (v n)
  have hrhs1 : ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, b n = ∑ n ∈ Finset.Icc 0 ⌊x⌋₊, b n :=
    (sum_Icc_zero_eq_sum_Icc_one b hb0 ⌊x⌋₊).symm
  have hrhs2 : ∫ t in Set.Ioc 1 x, deriv v t * (∑ n ∈ Finset.Icc 1 ⌊t⌋₊, b n) =
      ∫ t in Set.Ioc 1 x, deriv v t * (∑ n ∈ Finset.Icc 0 ⌊t⌋₊, b n) := by
    refine setIntegral_congr_fun measurableSet_Ioc fun t _ ↦ ?_
    rw [sum_Icc_zero_eq_sum_Icc_one b hb0 ⌊t⌋₊]
  rw [hlhs, hrhs1, hrhs2]
  exact sum_mul_eq_sub_integral_mul₀ b hb0 x hv_diff hv_int

/-- Real-valued specialization of Abel's summation formula starting at $n = 1$ ($\alpha = 1$)
for real sequences with $b_0 = 0$. -/
theorem abel_summation_formula_one_real (b : ℕ → ℝ) (v : ℝ → ℝ) (hb0 : b 0 = 0) (x : ℝ)
    (hv_diff : ∀ t ∈ Set.Icc 1 x, DifferentiableAt ℝ v t)
    (hv_int : IntegrableOn (deriv v) (Set.Icc 1 x)) :
    ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, b n * v n =
      v x * (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, b n) -
        ∫ t in Set.Ioc 1 x, deriv v t * (∑ n ∈ Finset.Icc 1 ⌊t⌋₊, b n) := by
  have hlhs : ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, b n * v n =
      ∑ n ∈ Finset.Icc 0 ⌊x⌋₊, v n * b n := by
    rw [sum_Icc_zero_eq_sum_Icc_one (fun n ↦ v n * b n) (by simp [hb0])]
    exact Finset.sum_congr rfl fun n _ ↦ mul_comm (b n) (v n)
  have hrhs1 : ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, b n = ∑ n ∈ Finset.Icc 0 ⌊x⌋₊, b n :=
    (sum_Icc_zero_eq_sum_Icc_one b hb0 ⌊x⌋₊).symm
  have hrhs2 : ∫ t in Set.Ioc 1 x, deriv v t * (∑ n ∈ Finset.Icc 1 ⌊t⌋₊, b n) =
      ∫ t in Set.Ioc 1 x, deriv v t * (∑ n ∈ Finset.Icc 0 ⌊t⌋₊, b n) := by
    refine setIntegral_congr_fun measurableSet_Ioc fun t _ ↦ ?_
    rw [sum_Icc_zero_eq_sum_Icc_one b hb0 ⌊t⌋₊]
  rw [hlhs, hrhs1, hrhs2]
  exact sum_mul_eq_sub_integral_mul₀ b hb0 x hv_diff hv_int

/-! ### 2. Elementary Bounds and Exact Partial-Sum Identity for $A_n(k)$ -/

/-- Termwise harmonic domination: $A_n(k) \le H_n$ for all $k, n \in \mathbb{N}$. -/
theorem periodicHarmonic_le_harmonic (k n : ℕ) :
    periodicHarmonic k n ≤ Harmonic.genHarmonic n 1 := by
  rw [periodicHarmonic_def, Harmonic.genHarmonic_def]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  rw [Real.rpow_neg_one, ← one_div]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg j)
  rw [periodIndicator_def]
  split_ifs <;> norm_num

/-- Asymptotic growth bound $A_n(k) = O(\log n)$ as $n \to \infty$ for every
$k \in \mathbb{N}$. -/
theorem isBigO_periodicHarmonic_log (k : ℕ) :
    (fun n : ℕ ↦ periodicHarmonic k n) =O[atTop] fun n : ℕ ↦ Real.log n := by
  refine Asymptotics.IsBigO.of_bound 2 ?_
  filter_upwards [eventually_ge_atTop 3] with n hn
  have h1 : 1 ≤ n := by omega
  have hlog3 : 1 ≤ Real.log 3 := by linarith [Real.log_three_gt_d9]
  have hlogn : 1 ≤ Real.log (n : ℝ) :=
    hlog3.trans (Real.log_le_log (by norm_num) (by exact_mod_cast hn))
  rw [Real.norm_of_nonneg (periodicHarmonic_nonneg k n),
    Real.norm_of_nonneg (zero_le_one.trans hlogn)]
  have hle :=
    (periodicHarmonic_le_harmonic k n).trans (Harmonic.genHarmonic_one_le_one_add_log h1)
  linarith

private lemma sum_Icc_periodIndicator_eq {k N j r : ℕ} (hk : 1 ≤ k) (hr1 : 1 ≤ r)
    (hrk : r ≤ k) :
    ∑ n ∈ Finset.Icc (j * k + r) (k * N), (periodIndicator k n (j * k + r) : ℝ) =
      ((N - j : ℕ) : ℝ) := by
  have hset :
      (Finset.Icc (j * k + r) (k * N)).filter (fun n ↦ (j * k + r) % k = n % k) =
        (Finset.Ico j N).image (fun v ↦ v * k + r) := by
    ext n
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image, Finset.mem_Ico]
    constructor
    · rintro ⟨⟨hle, hleN⟩, hmod⟩
      set m₀ : ℕ := j * k + r
      have hd_n := Nat.div_add_mod n k
      have hd_m := Nat.div_add_mod m₀ k
      have hm_div : k * (m₀ / k) ≤ k * (n / k) := by omega
      have hdiv_le : m₀ / k ≤ n / k := Nat.le_of_mul_le_mul_left hm_div hk
      refine ⟨j + (n / k - m₀ / k), ⟨Nat.le_add_right _ _, ?_⟩, ?_⟩
      · have hmul_sub : k * (n / k - m₀ / k) = k * (n / k) - k * (m₀ / k) :=
          Nat.mul_sub k (n / k) (m₀ / k)
        have hn_eq : (j + (n / k - m₀ / k)) * k + r = n := by
          calc (j + (n / k - m₀ / k)) * k + r
              = m₀ + k * (n / k - m₀ / k) := by dsimp [m₀]; ring
            _ = n := by omega
        have hlt_mul : (j + (n / k - m₀ / k)) * k < N * k := by
          have : k * N = N * k := Nat.mul_comm k N
          omega
        exact Nat.lt_of_mul_lt_mul_right hlt_mul
      · have hmul_sub : k * (n / k - m₀ / k) = k * (n / k) - k * (m₀ / k) :=
          Nat.mul_sub k (n / k) (m₀ / k)
        calc (j + (n / k - m₀ / k)) * k + r
            = m₀ + k * (n / k - m₀ / k) := by dsimp [m₀]; ring
          _ = n := by omega
    · rintro ⟨v, ⟨hjv, hvN⟩, rfl⟩
      refine ⟨⟨Nat.add_le_add_right (Nat.mul_le_mul_right k hjv) r, ?_⟩, ?_⟩
      · have h1 : v + 1 ≤ N := hvN
        have h2 : (v + 1) * k ≤ N * k := Nat.mul_le_mul_right k h1
        have h3 : v * k + r ≤ (v + 1) * k := by
          rw [Nat.add_mul, Nat.one_mul]; exact Nat.add_le_add_left hrk (v * k)
        exact h3.trans (h2.trans_eq (Nat.mul_comm N k))
      · rw [Nat.add_comm (j * k) r, Nat.add_comm (v * k) r, Nat.mul_comm j k,
          Nat.mul_comm v k, Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left]
  have hsum :
      ∑ n ∈ Finset.Icc (j * k + r) (k * N), (periodIndicator k n (j * k + r) : ℝ) =
        ∑ n ∈ (Finset.Icc (j * k + r) (k * N)).filter (fun n ↦ (j * k + r) % k = n % k),
          (1 : ℝ) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [periodIndicator_def]
    split_ifs <;> simp
  rw [hsum, hset, Finset.sum_const, Finset.card_image_of_injective _ (fun u v huv ↦ by
    have hmul : u * k = v * k := by omega
    exact Nat.eq_of_mul_eq_mul_right hk hmul), Nat.card_Ico, nsmul_eq_mul, mul_one]

private lemma sum_Icc_mul_eq (k N : ℕ) (g : ℕ → ℝ) :
    ∑ m ∈ Finset.Icc 1 (k * N), g m =
      ∑ j ∈ Finset.range N, ∑ r ∈ Finset.Icc 1 k, g (j * k + r) := by
  induction N with
  | zero => simp
  | succ N ih =>
    have hsplit : Finset.Icc 1 (k * (N + 1)) =
        Finset.Icc 1 (k * N) ∪ (Finset.Icc 1 k).image (fun r ↦ N * k + r) := by
      ext m
      simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_image]
      constructor
      · rintro ⟨hm1, hmN⟩
        by_cases hm : m ≤ k * N
        · exact Or.inl ⟨hm1, hm⟩
        · refine Or.inr ⟨m - N * k, ⟨?_, ?_⟩, ?_⟩
          · have : N * k = k * N := Nat.mul_comm N k; omega
          · have : k * (N + 1) = N * k + k := by ring
            omega
          · have : N * k = k * N := Nat.mul_comm N k; omega
      · rintro (⟨hm1, hmN⟩ | ⟨r, ⟨hr1, hrk⟩, rfl⟩)
        · exact ⟨hm1, hmN.trans (Nat.mul_le_mul_left k (Nat.le_succ N))⟩
        · have : N * k + r ≤ k * (N + 1) := by
            have hmul : k * (N + 1) = N * k + k := by ring
            omega
          exact ⟨by omega, this⟩
    have hdisj : Disjoint (Finset.Icc 1 (k * N))
        ((Finset.Icc 1 k).image (fun r ↦ N * k + r)) := by
      rw [Finset.disjoint_left]
      intro m hm1 hm2
      simp only [Finset.mem_Icc, Finset.mem_image] at hm1 hm2
      rcases hm2 with ⟨r, ⟨hr1, _⟩, rfl⟩
      have : N * k = k * N := Nat.mul_comm N k
      omega
    rw [hsplit, Finset.sum_union hdisj, ih, Finset.sum_range_succ,
      Finset.sum_image fun r₁ _ r₂ _ h ↦ by omega]

private lemma shiftedHarmonic_nat_div_re (M m k : ℕ) :
    (shiftedHarmonic M ((m : ℝ) / k)).re =
      ∑ j ∈ Finset.range (M + 1), ((j : ℝ) + (m : ℝ) / k)⁻¹ := by
  rw [shiftedHarmonic_def, Complex.re_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have h : ((j : ℂ) + ((m : ℝ) / k))⁻¹ = ((((j : ℝ) + (m : ℝ) / k)⁻¹ : ℝ) : ℂ) := by
    push_cast
    rfl
  rw [h, Complex.ofReal_re]

/-- Exact finite-sum identity for $\sum_{n=1}^{kN} A_n(k)$ when $k \ge 1$ and $N \ge 1$:
$$\sum_{n=1}^{kN} A_n(k) = N H_{kN} - N
+ \frac{1}{k^2} \sum_{m=1}^k m\, H_{N-1}\!\left(\frac{m}{k}\right).$$ -/
theorem sum_Icc_periodicHarmonic_mul {k N : ℕ} (hk : 1 ≤ k) (hN : 1 ≤ N) :
    ∑ n ∈ Finset.Icc 1 (k * N), periodicHarmonic k n =
      (N : ℝ) * Harmonic.genHarmonic (k * N) 1 - (N : ℝ) +
        (1 / ((k : ℝ) ^ 2)) *
          ∑ m ∈ Finset.Icc 1 k, (m : ℝ) * (shiftedHarmonic (N - 1) ((m : ℝ) / k)).re := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hk_ne : (k : ℝ) ≠ 0 := hk_pos.ne'
  have hswap :
      ∑ n ∈ Finset.Icc 1 (k * N), periodicHarmonic k n =
        ∑ m ∈ Finset.Icc 1 (k * N),
          (1 / (m : ℝ)) * ∑ n ∈ Finset.Icc m (k * N), (periodIndicator k n m : ℝ) := by
    simp_rw [periodicHarmonic_def]
    have hite (n : ℕ) (hn : n ∈ Finset.Icc 1 (k * N)) :
        ∑ m ∈ Finset.Icc 1 n, (periodIndicator k n m : ℝ) / m =
          ∑ m ∈ Finset.Icc 1 (k * N),
            if m ≤ n then (periodIndicator k n m : ℝ) / m else 0 := by
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun m _ ↦ rfl
      ext m
      simp only [Finset.mem_filter, Finset.mem_Icc]
      have hn_le : n ≤ k * N := (Finset.mem_Icc.mp hn).2
      omega
    rw [Finset.sum_congr rfl hite, Finset.sum_comm]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
    have hite2 :
        ∑ n ∈ Finset.Icc 1 (k * N), (if m ≤ n then (periodIndicator k n m : ℝ) / m else 0) =
          ∑ n ∈ Finset.Icc m (k * N), (periodIndicator k n m : ℝ) / m := by
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun n _ ↦ rfl
      ext n
      simp only [Finset.mem_filter, Finset.mem_Icc]
      omega
    rw [hite2, Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    ring
  rw [hswap, sum_Icc_mul_eq k N]
  have hterm :
      ∑ j ∈ Finset.range N, ∑ r ∈ Finset.Icc 1 k,
          (1 / ((j * k + r : ℕ) : ℝ)) *
            ∑ n ∈ Finset.Icc (j * k + r) (k * N), (periodIndicator k n (j * k + r) : ℝ) =
        ∑ j ∈ Finset.range N, ∑ r ∈ Finset.Icc 1 k,
          ((N : ℝ) * (1 / ((j * k + r : ℕ) : ℝ)) - 1 / (k : ℝ) +
            (1 / ((k : ℝ) ^ 2)) * ((r : ℝ) * ((j : ℝ) + (r : ℝ) / k)⁻¹)) := by
    refine Finset.sum_congr rfl fun j hj ↦ Finset.sum_congr rfl fun r hr ↦ ?_
    have hjN : j < N := Finset.mem_range.mp hj
    have hrm := Finset.mem_Icc.mp hr
    rw [sum_Icc_periodIndicator_eq hk hrm.1 hrm.2, Nat.cast_sub hjN.le]
    have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hrm.1
    have hden1 : ((j * k + r : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := hrm.1; omega)
    have hden2 : (j : ℝ) + (r : ℝ) / k ≠ 0 := by positivity
    push_cast
    field_simp [hk_ne, hden1, hden2]
    ring
  rw [hterm]
  simp_rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have hpart1 :
      ∑ j ∈ Finset.range N, ∑ r ∈ Finset.Icc 1 k, (N : ℝ) * (1 / ((j * k + r : ℕ) : ℝ)) =
        (N : ℝ) * Harmonic.genHarmonic (k * N) 1 := by
    simp_rw [← Finset.mul_sum]
    rw [← sum_Icc_mul_eq k N (fun m ↦ 1 / (m : ℝ)), Harmonic.genHarmonic_def]
    congr 1
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [Real.rpow_neg_one, one_div]
  have hpart2 :
      ∑ j ∈ Finset.range N, ∑ r ∈ Finset.Icc 1 k, (1 / (k : ℝ)) = (N : ℝ) := by
    simp only [Finset.sum_const, Finset.card_range, Nat.card_Icc, Nat.add_sub_cancel,
      nsmul_eq_mul]
    field_simp [hk_ne]
  have hpart3 :
      ∑ j ∈ Finset.range N, ∑ r ∈ Finset.Icc 1 k,
          (1 / ((k : ℝ) ^ 2)) * ((r : ℝ) * ((j : ℝ) + (r : ℝ) / k)⁻¹) =
        (1 / ((k : ℝ) ^ 2)) *
          ∑ m ∈ Finset.Icc 1 k, (m : ℝ) * (shiftedHarmonic (N - 1) ((m : ℝ) / k)).re := by
    simp_rw [← Finset.mul_sum]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [← Finset.mul_sum]
    congr 1
    rw [shiftedHarmonic_nat_div_re, Nat.sub_add_cancel hN]
  rw [hpart1, hpart2, hpart3]

/-! ### 3. Quantitative Asymptotics of $H_N$, $H_N(a)$, and Lemma `lemAnk` -/

/-- Explicit $(N + a)^{-1}$ tail bound for the shifted harmonic number $H_N(a)$ when $a > 0$:
$|\mathrm{Re}(H_N(a)) - \log(N + a) - \mathrm{Re}(\gamma(0, a))| \le (N + a)^{-1}$ for all
$N \in \mathbb{N}$. -/
theorem abs_shiftedHarmonic_sub_log_sub_stieltjesConst_le {a : ℝ} (ha : 0 < a) (N : ℕ) :
    |(shiftedHarmonic N (a : ℂ)).re - Real.log ((N : ℝ) + a) - (stieltjesConst 0 a).re| ≤
      ((N : ℝ) + a)⁻¹ := by
  have ha_reg : ∀ m : ℕ, a ≠ -(m : ℝ) := fun m hm ↦ by
    linarith [Nat.cast_nonneg (α := ℝ) m]
  have hna_pos : 0 < (N : ℝ) + a := by positivity
  have hna_reg : ∀ m : ℕ, (N : ℝ) + a ≠ -(m : ℝ) := fun m hm ↦ by
    linarith [Nat.cast_nonneg (α := ℝ) m]
  have hre_sum :
      (shiftedHarmonic N (a : ℂ)).re = ∑ k ∈ Finset.range (N + 1), (a + (k : ℝ))⁻¹ := by
    rw [shiftedHarmonic_def, Complex.re_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_add, ← Complex.ofReal_inv,
      Complex.ofReal_re, add_comm]
  have hdig_shift := Real.digamma_apply_add_nat ha_reg (N + 1)
  have hdig_one := Real.digamma_apply_add_one hna_reg
  have hst := congrArg Complex.re (stieltjesConst_zero_eq_neg_digamma ha)
  rw [Complex.neg_re, Complex.digamma_ofReal, Complex.ofReal_re] at hst
  have hcast : a + ((N + 1 : ℕ) : ℝ) = ((N : ℝ) + a) + 1 := by push_cast; ring
  have hdiff :
      (shiftedHarmonic N (a : ℂ)).re - Real.log ((N : ℝ) + a) - (stieltjesConst 0 a).re =
        Real.digamma (((N : ℝ) + a) + 1) - Real.log ((N : ℝ) + a) := by
    rw [hre_sum, hst, ← hcast, hdig_shift]
    ring
  obtain ⟨hdig_le, hle_dig⟩ := Real.digamma_le_log_le hna_pos
  have hinv_nn : 0 ≤ ((N : ℝ) + a)⁻¹ := inv_nonneg.mpr hna_pos.le
  rw [hdiff, abs_le]
  exact ⟨by linarith, by rw [hdig_one, one_div]; linarith⟩

/-- Asymptotic expansion $\mathrm{Re}(H_N(a)) - \log(N + a) - \mathrm{Re}(\gamma(0, a)) =
O((N + a)^{-1})$ as $N \to \infty$ for $a > 0$. -/
theorem isBigO_shiftedHarmonic_sub_log_sub_stieltjesConst {a : ℝ} (ha : 0 < a) :
    (fun N : ℕ ↦
      (shiftedHarmonic N (a : ℂ)).re - Real.log ((N : ℝ) + a) - (stieltjesConst 0 a).re)
      =O[atTop] (fun N : ℕ ↦ ((N : ℝ) + a)⁻¹) := by
  refine Asymptotics.IsBigO.of_bound 1 (Eventually.of_forall fun N ↦ ?_)
  have hpos : 0 < ((N : ℝ) + a)⁻¹ := by positivity
  rw [one_mul, Real.norm_eq_abs, Real.norm_of_nonneg hpos.le]
  exact abs_shiftedHarmonic_sub_log_sub_stieltjesConst_le ha N

/-- Explicit $N^{-1}$ tail bound for the classical harmonic expansion:
$|H_N - \log N - \gamma| \le N^{-1}$ for every $N \ge 1$. -/
theorem abs_harmonic_sub_log_sub_gamma_le {N : ℕ} (hN : 1 ≤ N) :
    |Harmonic.genHarmonic N 1 - Real.log N - Real.eulerMascheroniConstant| ≤ (N : ℝ)⁻¹ := by
  have h := abs_shiftedHarmonic_sub_log_sub_stieltjesConst_le zero_lt_one (N - 1)
  have hsh := congrArg Complex.re (shiftedHarmonic_one_eq_genHarmonic (N - 1))
  rw [Nat.sub_add_cancel hN, Complex.ofReal_re] at hsh
  have hst := congrArg Complex.re stieltjesConst_zero_one
  rw [Complex.ofReal_re] at hst
  have hcast : ((N - 1 : ℕ) : ℝ) + 1 = (N : ℝ) := by
    rw [← Nat.cast_add_one, Nat.sub_add_cancel hN]
  rwa [Complex.ofReal_one, hsh, hst, hcast] at h

/-- Asymptotic expansion $H_N - \log N - \gamma = O(N^{-1})$ as $N \to \infty$. -/
theorem isBigO_harmonic_sub_log_sub_gamma :
    (fun N : ℕ ↦ Harmonic.genHarmonic N 1 - Real.log N - Real.eulerMascheroniConstant)
      =O[atTop] (fun N : ℕ ↦ (N : ℝ)⁻¹) := by
  refine Asymptotics.IsBigO.of_bound 1 ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  rw [one_mul, Real.norm_eq_abs, Real.norm_of_nonneg (by positivity)]
  exact abs_harmonic_sub_log_sub_gamma_le hN

private lemma abs_shiftedHarmonic_le_of_pos {m k N : ℕ} (hm : 1 ≤ m) (hk : 1 ≤ k) (hN : 1 ≤ N) :
    |(shiftedHarmonic (N - 1) ((m : ℝ) / k)).re| ≤
      (k : ℝ) + 1 + Real.log ((N - 1 : ℕ) : ℝ) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hre : (shiftedHarmonic (N - 1) ((m : ℝ) / k)).re =
      ∑ j ∈ Finset.range N, ((j : ℝ) + (m : ℝ) / k)⁻¹ := by
    rw [shiftedHarmonic_nat_div_re, Nat.sub_add_cancel hN]
  have hnn : 0 ≤ (shiftedHarmonic (N - 1) ((m : ℝ) / k)).re := by
    rw [hre]
    exact Finset.sum_nonneg fun j _ ↦ by positivity
  rw [abs_of_nonneg hnn, hre]
  have hN_eq : N = (N - 1) + 1 := (Nat.sub_add_cancel hN).symm
  conv_lhs => rw [hN_eq, Finset.sum_range_succ']
  have hzero : ((0 : ℕ) : ℝ) + (m : ℝ) / k = (m : ℝ) / k := by simp
  have hfirst_inv : (((0 : ℕ) : ℝ) + (m : ℝ) / k)⁻¹ ≤ (k : ℝ) := by
    rw [hzero, inv_div]
    exact (div_le_iff₀ hm_pos).mpr (le_mul_of_one_le_right hk_pos.le (by exact_mod_cast hm))
  have htail_le : ∑ j ∈ Finset.range (N - 1), (((j + 1 : ℕ) : ℝ) + (m : ℝ) / k)⁻¹ ≤
      Harmonic.genHarmonic (N - 1) 1 := by
    rw [Harmonic.genHarmonic_eq_sum_range]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    rw [Real.rpow_neg_one, ← Nat.cast_add_one]
    exact inv_anti₀ (by positivity) (by linarith [div_pos hm_pos hk_pos])
  rcases eq_or_lt_of_le hN with rfl | hN2
  · simp only [tsub_self, Finset.range_zero, Finset.sum_empty, Nat.cast_zero, Real.log_zero,
      add_zero]
    linarith
  · have hlog := Harmonic.genHarmonic_one_le_one_add_log (by omega : 1 ≤ N - 1)
    linarith

/-- Asymptotic estimate for the modular harmonic partial sums (`lemAnk`): for $k \ge 1$,
$$E(x, k) = \sum_{n \le x} A_n(k) - \frac{x}{k}\log x - \frac{x}{k}(\gamma - 1) - C_k
= O(\log x) \quad (x \to \infty).$$
-/
theorem lemma_lemAnk {k : ℕ} (hk : 1 ≤ k) :
    (fun x : ℝ ↦ asympError x k) =O[atTop] Real.log := by
  let C : ℝ := 2 * (k : ℝ) + 1 + |Real.eulerMascheroniConstant - 1| + 2 + ((k : ℝ) + 2) +
    |asympConst k|
  refine Asymptotics.IsBigO.of_bound C ?_
  filter_upwards [eventually_ge_atTop (max (3 * (k : ℝ)) 3)] with x hx
  have hxk3 : 3 * (k : ℝ) ≤ x := (le_max_left _ _).trans hx
  have hx3 : 3 ≤ x := (le_max_right _ _).trans hx
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hlog3 : 1 ≤ Real.log 3 := by linarith [Real.log_three_gt_d9]
  have hlogx : 1 ≤ Real.log x := hlog3.trans (Real.log_le_log (by norm_num) hx3)
  have hx_pos : 0 < x := by linarith
  set N : ℕ := ⌊x / k⌋₊
  have hN3 : 3 ≤ N := Nat.le_floor ((le_div_iff₀ hk_pos).mpr (by push_cast; exact hxk3))
  have hN1 : 1 ≤ N := by omega
  have hkN1 : 1 ≤ k * N := by nlinarith
  have hkN_pos : (0 : ℝ) < ((k * N : ℕ) : ℝ) := by exact_mod_cast hkN1
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN1
  have hkN_le_x : ((k * N : ℕ) : ℝ) ≤ x := by
    push_cast
    rw [mul_comm]
    exact (le_div_iff₀ hk_pos).mp (Nat.floor_le (div_nonneg hx_pos.le hk_pos.le))
  have hx_lt_kN1 : x < (k : ℝ) * ((N : ℝ) + 1) := by
    have := Nat.lt_floor_add_one (x / (k : ℝ))
    exact (div_lt_iff₀' hk_pos).mp this
  have hkN_le_floor : k * N ≤ ⌊x⌋₊ := Nat.le_floor hkN_le_x
  have hfloor_lt : ⌊x⌋₊ < k * N + k := by
    have hfl : ((⌊x⌋₊ : ℕ) : ℝ) ≤ x := Nat.floor_le hx_pos.le
    have hlt : ((⌊x⌋₊ : ℕ) : ℝ) < ((k * N + k : ℕ) : ℝ) := by
      push_cast; linarith
    exact Nat.cast_lt.mp hlt
  have hsplit_sum :
      ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, periodicHarmonic k n =
        (∑ n ∈ Finset.Icc 1 (k * N), periodicHarmonic k n) +
          ∑ n ∈ Finset.Ioc (k * N) ⌊x⌋₊, periodicHarmonic k n := by
    have hu : Finset.Icc 1 ⌊x⌋₊ = Finset.Icc 1 (k * N) ∪ Finset.Ioc (k * N) ⌊x⌋₊ := by
      ext n; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ioc]; omega
    have hd : Disjoint (Finset.Icc 1 (k * N)) (Finset.Ioc (k * N) ⌊x⌋₊) := by
      rw [Finset.disjoint_left]
      intro n h1 h2
      simp only [Finset.mem_Icc, Finset.mem_Ioc] at h1 h2
      omega
    rw [hu, Finset.sum_union hd]
  let T₁ : ℝ := ∑ n ∈ Finset.Ioc (k * N) ⌊x⌋₊, periodicHarmonic k n
  let T₂ : ℝ := (N : ℝ) *
    (Harmonic.genHarmonic (k * N) 1 - Real.log ((k * N : ℕ) : ℝ) - Real.eulerMascheroniConstant)
  let T₃ : ℝ := ((N : ℝ) - x / k) * (Real.eulerMascheroniConstant - 1)
  let T₄ : ℝ := (N : ℝ) * Real.log ((k * N : ℕ) : ℝ) - x / k * Real.log x
  let T₅ : ℝ := (1 / ((k : ℝ) ^ 2)) *
    ∑ m ∈ Finset.Icc 1 k, (m : ℝ) * (shiftedHarmonic (N - 1) ((m : ℝ) / k)).re
  have hdecomp : asympError x k = T₁ + T₂ + T₃ + T₄ + T₅ - asympConst k := by
    rw [asympError_def, hsplit_sum, sum_Icc_periodicHarmonic_mul hk hN1]
    dsimp [T₁, T₂, T₃, T₄, T₅]
    ring
  have hT₁ : |T₁| ≤ 2 * (k : ℝ) * Real.log x := by
    have hnn : 0 ≤ T₁ := Finset.sum_nonneg fun n _ ↦ periodicHarmonic_nonneg k n
    have hterm : ∀ n ∈ Finset.Ioc (k * N) ⌊x⌋₊, periodicHarmonic k n ≤ 2 * Real.log x := by
      intro n hn
      have hnm := Finset.mem_Ioc.mp hn
      have hn1 : 1 ≤ n := by omega
      have hn_le_x : (n : ℝ) ≤ x := (Nat.cast_le.mpr hnm.2).trans (Nat.floor_le hx_pos.le)
      have h1 := (periodicHarmonic_le_harmonic k n).trans
        (Harmonic.genHarmonic_one_le_one_add_log hn1)
      have hlog_le : Real.log (n : ℝ) ≤ Real.log x :=
        Real.log_le_log (by exact_mod_cast hn1) hn_le_x
      linarith
    have hsum_le : T₁ ≤ ((Finset.Ioc (k * N) ⌊x⌋₊).card : ℝ) * (2 * Real.log x) := by
      calc T₁ ≤ ∑ _n ∈ Finset.Ioc (k * N) ⌊x⌋₊, 2 * Real.log x := Finset.sum_le_sum hterm
        _ = ((Finset.Ioc (k * N) ⌊x⌋₊).card : ℝ) * (2 * Real.log x) := by
            rw [Finset.sum_const, nsmul_eq_mul]
    have hcard : (Finset.Ioc (k * N) ⌊x⌋₊).card ≤ k := by
      rw [Nat.card_Ioc]; omega
    have hcard_r : ((Finset.Ioc (k * N) ⌊x⌋₊).card : ℝ) ≤ (k : ℝ) := by exact_mod_cast hcard
    rw [abs_of_nonneg hnn]
    nlinarith [mul_le_mul_of_nonneg_right hcard_r (by linarith : 0 ≤ 2 * Real.log x)]
  have hT₂ : |T₂| ≤ 1 * Real.log x := by
    rw [abs_mul, abs_of_nonneg hN_pos.le]
    have hb := abs_harmonic_sub_log_sub_gamma_le hkN1
    have hmul : (N : ℝ) * ((k * N : ℕ) : ℝ)⁻¹ = 1 / (k : ℝ) := by
      push_cast; field_simp [hk_pos.ne', hN_pos.ne']
    have h1k : (1 / (k : ℝ)) ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast hk) hk_pos.le
    calc (N : ℝ) * |Harmonic.genHarmonic (k * N) 1 - Real.log ((k * N : ℕ) : ℝ) -
            Real.eulerMascheroniConstant|
        ≤ (N : ℝ) * ((k * N : ℕ) : ℝ)⁻¹ := mul_le_mul_of_nonneg_left hb hN_pos.le
      _ = 1 / (k : ℝ) := hmul
      _ ≤ 1 := h1k
      _ ≤ 1 * Real.log x := by linarith
  have hN_diff : |(N : ℝ) - x / k| ≤ 1 := by
    have h1 : (N : ℝ) ≤ x / k := Nat.floor_le (by positivity)
    have h2 : x / k < (N : ℝ) + 1 := Nat.lt_floor_add_one (x / (k : ℝ))
    rw [abs_le]
    exact ⟨by linarith, by linarith⟩
  have hT₃ : |T₃| ≤ |Real.eulerMascheroniConstant - 1| * Real.log x := by
    rw [abs_mul]
    calc |(N : ℝ) - x / k| * |Real.eulerMascheroniConstant - 1|
        ≤ 1 * |Real.eulerMascheroniConstant - 1| :=
          mul_le_mul_of_nonneg_right hN_diff (abs_nonneg _)
      _ ≤ |Real.eulerMascheroniConstant - 1| * Real.log x := by
          nlinarith [abs_nonneg (Real.eulerMascheroniConstant - 1)]
  have hT₄ : |T₄| ≤ 2 * Real.log x := by
    have hT₄_eq : T₄ = (N : ℝ) * (Real.log ((k * N : ℕ) : ℝ) - Real.log x) -
        (x / k - (N : ℝ)) * Real.log x := by
      dsimp [T₄]; ring
    have hlog_bound : |Real.log ((k * N : ℕ) : ℝ) - Real.log x| ≤ (N : ℝ)⁻¹ := by
      have hle : Real.log ((k * N : ℕ) : ℝ) ≤ Real.log x :=
        Real.log_le_log hkN_pos hkN_le_x
      have hsub : Real.log x - Real.log ((k * N : ℕ) : ℝ) =
          Real.log (x / ((k * N : ℕ) : ℝ)) := (Real.log_div hx_pos.ne' hkN_pos.ne').symm
      have hlog_le_sub : Real.log (x / ((k * N : ℕ) : ℝ)) ≤ x / ((k * N : ℕ) : ℝ) - 1 :=
        Real.log_le_sub_one_of_pos (div_pos hx_pos hkN_pos)
      have hfrac : x / ((k * N : ℕ) : ℝ) - 1 ≤ (N : ℝ)⁻¹ := by
        rw [div_sub_one hkN_pos.ne', inv_eq_one_div, div_le_div_iff₀ hkN_pos hN_pos]
        push_cast
        nlinarith
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle), hsub]
      exact hlog_le_sub.trans hfrac
    have h1 : |(N : ℝ) * (Real.log ((k * N : ℕ) : ℝ) - Real.log x)| ≤ 1 := by
      rw [abs_mul, abs_of_nonneg hN_pos.le]
      calc (N : ℝ) * |Real.log ((k * N : ℕ) : ℝ) - Real.log x|
          ≤ (N : ℝ) * (N : ℝ)⁻¹ := mul_le_mul_of_nonneg_left hlog_bound hN_pos.le
        _ = 1 := mul_inv_cancel₀ hN_pos.ne'
    have h2 : |(x / k - (N : ℝ)) * Real.log x| ≤ Real.log x := by
      rw [abs_mul, abs_sub_comm, abs_of_nonneg (zero_le_one.trans hlogx)]
      nlinarith
    rw [hT₄_eq]
    have htri := abs_sub ((N : ℝ) * (Real.log ((k * N : ℕ) : ℝ) - Real.log x))
      ((x / k - (N : ℝ)) * Real.log x)
    linarith
  have hT₅ : |T₅| ≤ ((k : ℝ) + 2) * Real.log x := by
    have hN_le_x : (N : ℝ) ≤ x := by
      have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      calc (N : ℝ) ≤ (k : ℝ) * (N : ℝ) := le_mul_of_one_le_left hN_pos.le hk1
        _ ≤ x := by push_cast at hkN_le_x; exact hkN_le_x
    have hlogN1 : Real.log ((N - 1 : ℕ) : ℝ) ≤ Real.log x := by
      refine Real.log_le_log (by exact_mod_cast (by omega : 0 < N - 1)) ?_
      exact (Nat.cast_le.mpr (Nat.sub_le N 1)).trans hN_le_x
    have hinner : ∀ m ∈ Finset.Icc 1 k,
        (m : ℝ) * |(shiftedHarmonic (N - 1) ((m : ℝ) / k)).re| ≤
          (k : ℝ) * (((k : ℝ) + 2) * Real.log x) := by
      intro m hm
      have hmm := Finset.mem_Icc.mp hm
      have hm_le : (m : ℝ) ≤ (k : ℝ) := by exact_mod_cast hmm.2
      have hsh := abs_shiftedHarmonic_le_of_pos hmm.1 hk hN1
      have hsh2 : |(shiftedHarmonic (N - 1) ((m : ℝ) / k)).re| ≤ ((k : ℝ) + 2) * Real.log x := by
        nlinarith
      exact mul_le_mul hm_le hsh2 (abs_nonneg _) hk_pos.le
    have hnn : 0 ≤ T₅ := by
      refine mul_nonneg (by positivity) (Finset.sum_nonneg fun m _ ↦ ?_)
      have hre : (shiftedHarmonic (N - 1) ((m : ℝ) / k)).re =
          ∑ j ∈ Finset.range N, ((j : ℝ) + (m : ℝ) / k)⁻¹ := by
        rw [shiftedHarmonic_nat_div_re, Nat.sub_add_cancel hN1]
      rw [hre]
      exact mul_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun j _ ↦ by positivity)
    rw [abs_of_nonneg hnn]
    dsimp [T₅]
    have hsum_le : ∑ m ∈ Finset.Icc 1 k, (m : ℝ) * (shiftedHarmonic (N - 1) ((m : ℝ) / k)).re ≤
        ((k : ℝ) ^ 2) * (((k : ℝ) + 2) * Real.log x) := by
      calc ∑ m ∈ Finset.Icc 1 k, (m : ℝ) * (shiftedHarmonic (N - 1) ((m : ℝ) / k)).re
          ≤ ∑ m ∈ Finset.Icc 1 k, (m : ℝ) * |(shiftedHarmonic (N - 1) ((m : ℝ) / k)).re| :=
            Finset.sum_le_sum fun m _ ↦
              mul_le_mul_of_nonneg_left (le_abs_self _) (Nat.cast_nonneg _)
        _ ≤ ∑ _m ∈ Finset.Icc 1 k, (k : ℝ) * (((k : ℝ) + 2) * Real.log x) :=
            Finset.sum_le_sum hinner
        _ = ((k : ℝ) ^ 2) * (((k : ℝ) + 2) * Real.log x) := by
            simp only [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
            ring
    calc (1 / ((k : ℝ) ^ 2)) *
          ∑ m ∈ Finset.Icc 1 k, (m : ℝ) * (shiftedHarmonic (N - 1) ((m : ℝ) / k)).re
        ≤ (1 / ((k : ℝ) ^ 2)) * (((k : ℝ) ^ 2) * (((k : ℝ) + 2) * Real.log x)) :=
          mul_le_mul_of_nonneg_left hsum_le (by positivity)
      _ = ((k : ℝ) + 2) * Real.log x := by field_simp [hk_pos.ne']
  have hconst : |asympConst k| ≤ |asympConst k| * Real.log x := by
    nlinarith [abs_nonneg (asympConst k)]
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (zero_le_one.trans hlogx), hdecomp]
  have htri1 := abs_sub (T₁ + T₂ + T₃ + T₄ + T₅) (asympConst k)
  have htri2 : |T₁ + T₂ + T₃ + T₄ + T₅| ≤ |T₁| + |T₂| + |T₃| + |T₄| + |T₅| := by
    linarith [abs_add_le (T₁ + T₂ + T₃ + T₄) T₅, abs_add_le (T₁ + T₂ + T₃) T₄,
      abs_add_le (T₁ + T₂) T₃, abs_add_le T₁ T₂]
  dsimp only [C]
  linarith

/-! ### 4. Measurability, Piecewise Continuity, and Integrability of `asympError` -/

/-- The partial-sum step function $t \mapsto \sum_{1 \le n \le \lfloor t \rfloor} A_n(k)$ is
measurable on $\mathbb{R}$. -/
theorem sum_Icc_floor_periodicHarmonic_measurable (k : ℕ) :
    Measurable (fun t : ℝ ↦ ∑ n ∈ Finset.Icc 1 ⌊t⌋₊, periodicHarmonic k n) :=
  (measurable_of_countable (fun N : ℕ ↦ ∑ n ∈ Finset.Icc 1 N, periodicHarmonic k n)).comp
    Nat.measurable_floor

/-- The asymptotic remainder $t \mapsto E(t, k)$ is measurable on $\mathbb{R}$. -/
theorem asympError_measurable (k : ℕ) : Measurable (fun t : ℝ ↦ asympError t k) := by
  have heq : (fun t : ℝ ↦ asympError t k) = fun t : ℝ ↦
      (∑ n ∈ Finset.Icc 1 ⌊t⌋₊, periodicHarmonic k n) -
        t / k * Real.log t - t / k * (Real.eulerMascheroniConstant - 1) - asympConst k :=
    funext fun t ↦ asympError_def t k
  rw [heq]
  exact (((sum_Icc_floor_periodicHarmonic_measurable k).sub
    ((measurable_id.div_const (k : ℝ)).mul Real.measurable_log)).sub
      ((measurable_id.div_const (k : ℝ)).mul measurable_const)).sub measurable_const

/-- Piecewise continuity of $E(\cdot, k)$ on half-open unit intervals $[n, n + 1)$ for
$n \ge 1$. -/
theorem continuousOn_asympError (k : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    ContinuousOn (fun t : ℝ ↦ asympError t k) (Set.Ico (n : ℝ) (n + 1)) := by
  have hstep : ContinuousOn (fun t : ℝ ↦ ∑ m ∈ Finset.Icc 1 ⌊t⌋₊, periodicHarmonic k m)
      (Set.Ico (n : ℝ) (n + 1)) :=
    ContinuousOn.congr (f := fun _ : ℝ ↦ ∑ m ∈ Finset.Icc 1 n, periodicHarmonic k m)
      continuousOn_const fun t ht ↦ by rw [Nat.floor_eq_on_Ico n t ht]
  have hsmooth : ContinuousOn (fun t : ℝ ↦
      t / k * Real.log t + t / k * (Real.eulerMascheroniConstant - 1) + asympConst k)
      (Set.Ico (n : ℝ) (n + 1)) := by
    refine (((continuousOn_id.div_const (k : ℝ)).mul ?_).add
      ((continuousOn_id.div_const (k : ℝ)).mul continuousOn_const)).add continuousOn_const
    exact Real.continuousOn_log.mono fun t ht ↦ ne_of_gt
      (lt_of_lt_of_le (by exact_mod_cast hn) ht.1)
  refine (hstep.sub hsmooth).congr fun t _ ↦ ?_
  dsimp only [Pi.sub_apply]
  rw [asympError_def]
  ring

/-- Continuity of $E(\cdot, k)$ on every open unit interval $(n, n + 1)$ ($n \in \mathbb{N}$). -/
theorem continuousOn_asympError_Ioo (k n : ℕ) :
    ContinuousOn (fun t : ℝ ↦ asympError t k) (Set.Ioo (n : ℝ) (n + 1)) := by
  have hstep : ContinuousOn (fun t : ℝ ↦ ∑ m ∈ Finset.Icc 1 ⌊t⌋₊, periodicHarmonic k m)
      (Set.Ioo (n : ℝ) (n + 1)) :=
    ContinuousOn.congr (f := fun _ : ℝ ↦ ∑ m ∈ Finset.Icc 1 n, periodicHarmonic k m)
      continuousOn_const fun t ht ↦ by rw [Nat.floor_eq_on_Ico n t ⟨ht.1.le, ht.2⟩]
  have hsmooth : ContinuousOn (fun t : ℝ ↦
      t / k * Real.log t + t / k * (Real.eulerMascheroniConstant - 1) + asympConst k)
      (Set.Ioo (n : ℝ) (n + 1)) := by
    refine (((continuousOn_id.div_const (k : ℝ)).mul ?_).add
      ((continuousOn_id.div_const (k : ℝ)).mul continuousOn_const)).add continuousOn_const
    exact Real.continuousOn_log.mono fun t ht ↦ ne_of_gt
      (lt_of_le_of_lt (Nat.cast_nonneg n) ht.1)
  refine (hstep.sub hsmooth).congr fun t _ ↦ ?_
  dsimp only [Pi.sub_apply]
  rw [asympError_def]
  ring

/-- Local integrability of $t \mapsto \sum_{1 \le n \le \lfloor t \rfloor} A_n(k)$ on
$[1, \infty)$. -/
theorem locallyIntegrableOn_sum_Icc_periodicHarmonic (k : ℕ) :
    LocallyIntegrableOn (fun t : ℝ ↦ ∑ n ∈ Finset.Icc 1 ⌊t⌋₊, periodicHarmonic k n)
      (Set.Ici 1) := by
  have h := locallyIntegrableOn_mul_sum_Icc (periodicHarmonic k) (m := 1) zero_le_one
    (g := fun _ : ℝ ↦ (1 : ℝ)) (continuousOn_const.locallyIntegrableOn measurableSet_Ici)
  simpa only [one_mul] using h

/-- Local integrability of the asymptotic remainder $t \mapsto E(t, k)$ on $[1, \infty)$. -/
theorem locallyIntegrableOn_asympError (k : ℕ) :
    LocallyIntegrableOn (fun t : ℝ ↦ asympError t k) (Set.Ici 1) := by
  have hsmooth : ContinuousOn (fun t : ℝ ↦
      t / k * Real.log t + t / k * (Real.eulerMascheroniConstant - 1) + asympConst k)
      (Set.Ici 1) := by
    refine (((continuousOn_id.div_const (k : ℝ)).mul ?_).add
      ((continuousOn_id.div_const (k : ℝ)).mul continuousOn_const)).add continuousOn_const
    exact Real.continuousOn_log.mono fun t ht ↦ (zero_lt_one.trans_le ht).ne'
  have hdiff := (locallyIntegrableOn_sum_Icc_periodicHarmonic k).sub
    (hsmooth.locallyIntegrableOn measurableSet_Ici)
  refine LocallyIntegrableOn.congr (Eventually.of_forall fun t ↦ ?_) hdiff
  dsimp only [Pi.sub_apply]
  rw [asympError_def]
  ring

/-- Complex-valued local integrability of $t \mapsto (E(t, k) : \mathbb{C})$ on $[1, \infty)$. -/
theorem locallyIntegrableOn_ofReal_asympError (k : ℕ) :
    LocallyIntegrableOn (fun t : ℝ ↦ (asympError t k : ℂ)) (Set.Ici 1) := by
  simpa only [Function.comp_def, Complex.ofRealCLM_apply] using
    Complex.ofRealCLM.locallyIntegrableOn_comp (locallyIntegrableOn_asympError k)

/-- Local integrability on $[1, \infty)$ of $g(t) \cdot E(t, k)$ for any function
$g : \mathbb{R} \to \mathbb{C}$ continuous on $[1, \infty)$. -/
theorem locallyIntegrableOn_continuousOn_mul_asympError {g : ℝ → ℂ} (k : ℕ)
    (hg : ContinuousOn g (Set.Ici 1)) :
    LocallyIntegrableOn (fun t : ℝ ↦ g t * (asympError t k : ℂ)) (Set.Ici 1) := by
  refine (locallyIntegrableOn_iff isLocallyClosed_Ici).mpr fun K hK_sub hK_comp ↦ ?_
  have hf := (locallyIntegrableOn_ofReal_asympError k).integrableOn_compact_subset hK_sub hK_comp
  obtain ⟨C, hC⟩ := hK_comp.exists_bound_of_continuousOn (hg.mono hK_sub)
  have hmeas : AEStronglyMeasurable g (volume.restrict K) :=
    (hg.mono hK_sub).aestronglyMeasurable hK_comp.measurableSet
  exact hf.bdd_mul hmeas ((ae_restrict_mem hK_comp.measurableSet).mono hC)

private lemma locallyIntegrableOn_continuousOn_mul_sum_Icc {g : ℝ → ℂ} (k : ℕ)
    (hg : ContinuousOn g (Set.Ici 1)) :
    LocallyIntegrableOn
      (fun t : ℝ ↦ g t * ((∑ n ∈ Finset.Icc 1 ⌊t⌋₊, periodicHarmonic k n : ℝ) : ℂ))
      (Set.Ici 1) := by
  refine (locallyIntegrableOn_iff isLocallyClosed_Ici).mpr fun K hK_sub hK_comp ↦ ?_
  have hf_real := (locallyIntegrableOn_sum_Icc_periodicHarmonic k).integrableOn_compact_subset
    hK_sub hK_comp
  have hf : IntegrableOn
      (fun t : ℝ ↦ ((∑ n ∈ Finset.Icc 1 ⌊t⌋₊, periodicHarmonic k n : ℝ) : ℂ)) K := by
    simpa only [Function.comp_def, Complex.ofRealCLM_apply] using
      Complex.ofRealCLM.integrableOn_comp hf_real
  obtain ⟨C, hC⟩ := hK_comp.exists_bound_of_continuousOn (hg.mono hK_sub)
  have hmeas : AEStronglyMeasurable g (volume.restrict K) :=
    (hg.mono hK_sub).aestronglyMeasurable hK_comp.measurableSet
  exact hf.bdd_mul hmeas ((ae_restrict_mem hK_comp.measurableSet).mono hC)

/-- Improper integrability of $t \mapsto t^{-s-1} E(t, k)$ on $(1, \infty)$ for
$\mathrm{Re}(s) > 0$ and $k \ge 1$. -/
theorem integrableOn_rpow_mul_asympError_Ioi {k : ℕ} (hk : 1 ≤ k) {s : ℂ} (hs : 0 < s.re) :
    IntegrableOn (fun t : ℝ ↦ (t : ℂ) ^ (-s - 1) * (asympError t k : ℂ)) (Set.Ioi 1) := by
  have hcont : ContinuousOn (fun t : ℝ ↦ (t : ℂ) ^ (-s - 1)) (Set.Ici 1) := fun t ht ↦
    (Complex.continuousAt_ofReal_cpow_const t (-s - 1)
      (Or.inr (zero_lt_one.trans_le ht).ne')).continuousWithinAt
  have hloc : LocallyIntegrableOn
      (fun t : ℝ ↦ (t : ℂ) ^ (-s - 1) * (asympError t k : ℂ)) (Set.Ici 1) :=
    locallyIntegrableOn_continuousOn_mul_asympError k hcont
  have hpow : (fun t : ℝ ↦ (t : ℂ) ^ (-s - 1)) =O[atTop] (fun t : ℝ ↦ t ^ (-1 - s.re)) := by
    refine Asymptotics.IsBigO.of_bound 1 ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    rw [one_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht,
      Real.norm_of_nonneg (Real.rpow_nonneg ht.le _)]
    simp only [Complex.sub_re, Complex.neg_re, Complex.one_re]
    rw [show -s.re - 1 = -1 - s.re by ring]
  have hE : (fun t : ℝ ↦ (asympError t k : ℂ)) =O[atTop] Real.log := by
    have hnorm : (fun t : ℝ ↦ (asympError t k : ℂ)) =O[atTop] fun t : ℝ ↦ asympError t k :=
      Asymptotics.IsBigO.of_bound 1
        (Eventually.of_forall fun t ↦ by rw [one_mul, Complex.norm_real])
    exact hnorm.trans (lemma_lemAnk hk)
  have hlog : Real.log =o[atTop] (fun t : ℝ ↦ t ^ (s.re / 2)) := by
    simpa using isLittleO_log_rpow_rpow_atTop (1 : ℝ) (half_pos hs)
  have hdom : (fun t : ℝ ↦ (t : ℂ) ^ (-s - 1) * (asympError t k : ℂ)) =O[atTop]
      (fun t : ℝ ↦ t ^ (-1 - s.re / 2)) := by
    refine (hpow.mul (hE.trans_isLittleO hlog).isBigO).congr' EventuallyEq.rfl ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    rw [← Real.rpow_add ht]
    congr 1
    ring
  have hint_filter : IntegrableAtFilter (fun t : ℝ ↦ t ^ (-1 - s.re / 2)) atTop :=
    integrableAtFilter_rpow_atTop_iff.mpr (by linarith)
  exact Iff.mp integrableOn_Ici_iff_integrableOn_Ioi <|
    hloc.integrableOn_of_isBigO_atTop hdom hint_filter

/-- Improper integrability of $t \mapsto t^{-s-1} \sum_{1 \le n \le \lfloor t \rfloor} A_n(k)$ on
$(1, \infty)$ for $\mathrm{Re}(s) > 1$. -/
theorem integrableOn_rpow_mul_sum_Icc_periodicHarmonic_Ioi (k : ℕ) {s : ℂ} (hs : 1 < s.re) :
    IntegrableOn
      (fun t : ℝ ↦
        (t : ℂ) ^ (-s - 1) * ((∑ n ∈ Finset.Icc 1 ⌊t⌋₊, periodicHarmonic k n : ℝ) : ℂ))
      (Set.Ioi 1) := by
  have hcont : ContinuousOn (fun t : ℝ ↦ (t : ℂ) ^ (-s - 1)) (Set.Ici 1) := fun t ht ↦
    (Complex.continuousAt_ofReal_cpow_const t (-s - 1)
      (Or.inr (zero_lt_one.trans_le ht).ne')).continuousWithinAt
  have hloc := locallyIntegrableOn_continuousOn_mul_sum_Icc k hcont
  have hpow : (fun t : ℝ ↦ (t : ℂ) ^ (-s - 1)) =O[atTop] (fun t : ℝ ↦ t ^ (-1 - s.re)) := by
    refine Asymptotics.IsBigO.of_bound 1 ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    rw [one_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht,
      Real.norm_of_nonneg (Real.rpow_nonneg ht.le _)]
    simp only [Complex.sub_re, Complex.neg_re, Complex.one_re]
    rw [show -s.re - 1 = -1 - s.re by ring]
  have hsum_bigO :
      (fun t : ℝ ↦ ((∑ n ∈ Finset.Icc 1 ⌊t⌋₊, periodicHarmonic k n : ℝ) : ℂ)) =O[atTop]
        (fun t : ℝ ↦ t * Real.log t) := by
    refine Asymptotics.IsBigO.of_bound 2 ?_
    filter_upwards [eventually_ge_atTop (3 : ℝ)] with t ht
    have hlog3 : 1 ≤ Real.log 3 := by linarith [Real.log_three_gt_d9]
    have hlogt : 1 ≤ Real.log t := hlog3.trans (Real.log_le_log (by norm_num) ht)
    have hnn : 0 ≤ ∑ n ∈ Finset.Icc 1 ⌊t⌋₊, periodicHarmonic k n :=
      Finset.sum_nonneg fun n _ ↦ periodicHarmonic_nonneg k n
    have hterm : ∀ n ∈ Finset.Icc 1 ⌊t⌋₊, periodicHarmonic k n ≤ 2 * Real.log t := by
      intro n hn
      have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
      have hn_le : (n : ℝ) ≤ t := (Nat.cast_le.mpr (Finset.mem_Icc.mp hn).2).trans
        (Nat.floor_le (by linarith))
      have h1 := (periodicHarmonic_le_harmonic k n).trans
        (Harmonic.genHarmonic_one_le_one_add_log hn1)
      linarith [Real.log_le_log (by exact_mod_cast hn1) hn_le]
    have hle : ∑ n ∈ Finset.Icc 1 ⌊t⌋₊, periodicHarmonic k n ≤ 2 * (t * Real.log t) := by
      calc ∑ n ∈ Finset.Icc 1 ⌊t⌋₊, periodicHarmonic k n
          ≤ ∑ _n ∈ Finset.Icc 1 ⌊t⌋₊, 2 * Real.log t := Finset.sum_le_sum hterm
        _ = (⌊t⌋₊ : ℝ) * (2 * Real.log t) := by
            simp only [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
        _ ≤ t * (2 * Real.log t) :=
            mul_le_mul_of_nonneg_right (Nat.floor_le (by linarith)) (by linarith)
        _ = 2 * (t * Real.log t) := by ring
    rw [Complex.norm_real, Real.norm_of_nonneg hnn,
      Real.norm_of_nonneg (mul_nonneg (by linarith) (by linarith))]
    exact hle
  have hlog : Real.log =o[atTop] (fun t : ℝ ↦ t ^ ((s.re - 1) / 2)) := by
    simpa using isLittleO_log_rpow_rpow_atTop (1 : ℝ) (by linarith : 0 < (s.re - 1) / 2)
  have htlog : (fun t : ℝ ↦ t * Real.log t) =O[atTop]
      (fun t : ℝ ↦ t * t ^ ((s.re - 1) / 2)) :=
    (Asymptotics.isBigO_refl _ _).mul hlog.isBigO
  have hdom :
      (fun t : ℝ ↦
        (t : ℂ) ^ (-s - 1) * ((∑ n ∈ Finset.Icc 1 ⌊t⌋₊, periodicHarmonic k n : ℝ) : ℂ)) =O[atTop]
        (fun t : ℝ ↦ t ^ (-1 - (s.re - 1) / 2)) := by
    refine (hpow.mul (hsum_bigO.trans htlog)).congr' EventuallyEq.rfl ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    calc t ^ (-1 - s.re) * (t * t ^ ((s.re - 1) / 2))
        = t ^ (-1 - s.re) * (t ^ (1 : ℝ) * t ^ ((s.re - 1) / 2)) := by rw [Real.rpow_one]
      _ = t ^ ((-1 - s.re) + (1 + (s.re - 1) / 2)) := by
          rw [← Real.rpow_add ht, ← Real.rpow_add ht]
      _ = t ^ (-1 - (s.re - 1) / 2) := by congr 1; ring
  have hint_filter : IntegrableAtFilter (fun t : ℝ ↦ t ^ (-1 - (s.re - 1) / 2)) atTop :=
    integrableAtFilter_rpow_atTop_iff.mpr (by linarith)
  exact Iff.mp integrableOn_Ici_iff_integrableOn_Ioi <|
    hloc.integrableOn_of_isBigO_atTop hdom hint_filter

end Papers.arxiv_2403_07123
