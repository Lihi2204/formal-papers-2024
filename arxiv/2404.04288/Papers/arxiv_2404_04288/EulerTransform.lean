module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Glenn Bruda, "On the convergence of Newton
   series and the asymptotics of finite differences", arXiv:2404.04288,
   https://arxiv.org/abs/2404.04288. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_04288.FiniteDifferenceDefs
public import Papers.arxiv_2404_04288.LaplaceDefs
public import Papers.arxiv_2404_04288.LaplaceAsymptotics

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Euler Transformation Convergence, Decay Rate, and Remainder

Formalizes the Discussion section (`manuscript.tex:656-662`) on the Euler transformation
$\sum_{n=0}^\infty (-1)^n f(n) = \sum_{n=0}^\infty \frac{(-1)^n \Delta_1^n[f](0)}{2^{n+1}}$
applied to Laplace transforms of singular-plus-regular distributions $T$ with
$0 \in \mathcal{A}_L(T)$: establishes $o(2^{-n})$ term decay and absolute summability when
singular points satisfy $c_k \ge 0$, $o(2^{-n})$ tail remainder decay, equality of sums when
singular points are strictly positive ($c_k > 0$), the exact alternating geometric remainder
identity, and a concrete joint non-vacuity witness.

## Main declarations

- `Papers.arxiv_2404_04288.discussion_eulerTransformTerm_isLittleO`: $o(2^{-n})$ term decay and
  absolute summability of `eulerTransformTerm f` for $T$ supported in $[0, \infty)$.
- `Papers.arxiv_2404_04288.discussion_eulerTransform_tail_isLittleO`: $o(2^{-n})$ tail
  remainder decay $\sum_{k=0}^\infty a_{N+1+k} = o(2^{-N})$ for $T$ supported in $[0, \infty)$.
- `Papers.arxiv_2404_04288.discussion_eulerTransform_eq_of_pos_singular`: convergence of both
  the original alternating series and its Euler transformation to a common sum $S$
  (`HasEulerTransform f S`) when all singular points satisfy $c_k > 0$.
- `Papers.arxiv_2404_04288.discussion_euler_geom_remainder`: exact geometric error identity
  $\sum_{k=0}^n (-1)^k / 2^{k+1} - 1/3 = \frac{1}{6}(-1/2)^n$.
- `Papers.arxiv_2404_04288.discussion_euler_diracZero_sharpness`: boundary sharpness at
  $a = 0$ ($\delta_0$): Euler transform sums to $1/2$ at rate $o(2^{-n})$ while $\sum (-1)^n$
  diverges.
- `Papers.arxiv_2404_04288.discussion_euler_nonvacuity_witness`: explicit joint witness
  $T = e^{-t}\mathbf{1}_{t \ge 0} + \delta(t - 1)$ showing `IsLaplaceSingularDecomp (Set.Ioi 0) T`,
  $0 \in \mathcal{A}_L(T)$, `HasEulerTransform`, and $o(2^{-n})$ term and tail decay.

## Source correspondence

In `manuscript.tex`:
- Discussion (`manuscript.tex:656-662`): `discussion_eulerTransformTerm_isLittleO`,
  `discussion_eulerTransform_tail_isLittleO`, `discussion_eulerTransform_eq_of_pos_singular`,
  `discussion_euler_geom_remainder`, `discussion_euler_diracZero_sharpness`,
  `discussion_euler_nonvacuity_witness`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2404_04288

open Complex Filter Finset MeasureTheory Set TopologicalSpace Asymptotics
open scoped Distributions Topology

/-! ### Euler transformation decay, summability, and tail rate -/

/-- If $T \in \mathcal{D}'(\mathbb{R}, \mathbb{C})$ decomposes into locally integrable functions and
Dirac derivatives $\delta^{(m)}(t - a)$ with $a \ge 0$, $f$ agrees with $\mathcal{L}[T]$ on
$\mathcal{A}_L(T)$, and $0 \in \mathcal{A}_L(T)$, then the Euler transformation terms satisfy
$a_n = o(2^{-n})$ and $\sum_{n=0}^\infty \|a_n\| < \infty$. -/
theorem discussion_eulerTransformTerm_isLittleO
    {T : 𝓓'((⊤ : Opens ℝ), ℂ)} {f : ℂ → ℂ}
    (hT : IsLaplaceSingularDecomp (Set.Ici (0 : ℝ)) T)
    (hf : ∀ w ∈ laplaceDistAbsConvSet T, f w = laplaceDistTransform T w)
    (hz : (0 : ℂ) ∈ laplaceDistAbsConvSet T) :
    (eulerTransformTerm f) =o[atTop] (fun n : ℕ ↦ (2 : ℝ) ^ (-(n : ℤ))) ∧
      Summable (fun n : ℕ ↦ ‖eulerTransformTerm f n‖) := by
  have hfd : Tendsto (fun n : ℕ ↦ forwardDiff 1 n f 0) atTop (𝓝 0) :=
    theorem1_forwardDiff_tendsto_zero hT hf hz zero_lt_one
  have ho : (eulerTransformTerm f) =o[atTop] (fun n : ℕ ↦ (2 : ℝ) ^ (-(n : ℤ))) := by
    rw [Asymptotics.isLittleO_iff]
    intro ε hε
    have hε' : 0 < 2 * ε := by positivity
    filter_upwards
      [(tendsto_order.1 (tendsto_zero_iff_norm_tendsto_zero.mp hfd)).2 (2 * ε) hε']
      with n hn
    have hpow : ‖(2 : ℝ) ^ (-(n : ℤ))‖ = ((2 : ℝ) ^ n)⁻¹ := by
      rw [Real.norm_of_nonneg (by positivity), zpow_neg, zpow_natCast]
    rw [eulerTransformTerm_apply, norm_div, norm_mul, norm_pow, norm_neg, norm_one, one_pow,
      one_mul, norm_pow, Complex.norm_ofNat, hpow, pow_succ]
    calc ‖forwardDiff 1 n f 0‖ / ((2 : ℝ) ^ n * 2)
        ≤ (2 * ε) / ((2 : ℝ) ^ n * 2) := by gcongr
      _ = ε * ((2 : ℝ) ^ n)⁻¹ := by field_simp
  refine ⟨ho, ?_⟩
  have hbound := (Asymptotics.isLittleO_iff.mp ho) one_pos
  have hgeom : Summable (fun n : ℕ ↦ (1 / 2 : ℝ) ^ n) :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  refine Summable.of_norm_bounded_eventually_nat (g := fun n : ℕ ↦ (1 / 2 : ℝ) ^ n) hgeom ?_
  filter_upwards [hbound] with n hn
  have hpow : ‖(2 : ℝ) ^ (-(n : ℤ))‖ = (1 / 2 : ℝ) ^ n := by
    rw [Real.norm_of_nonneg (by positivity), zpow_neg, zpow_natCast, one_div, inv_pow]
  simpa [Real.norm_of_nonneg (norm_nonneg _), hpow] using hn

/-- If $T \in \mathcal{D}'(\mathbb{R}, \mathbb{C})$ decomposes into locally integrable functions and
Dirac derivatives $\delta^{(m)}(t - a)$ with $a \ge 0$, $f$ agrees with $\mathcal{L}[T]$ on
$\mathcal{A}_L(T)$, and $0 \in \mathcal{A}_L(T)$, then the tail remainder of the Euler
transformation decays at rate $o(2^{-N})$. -/
theorem discussion_eulerTransform_tail_isLittleO
    {T : 𝓓'((⊤ : Opens ℝ), ℂ)} {f : ℂ → ℂ}
    (hT : IsLaplaceSingularDecomp (Set.Ici (0 : ℝ)) T)
    (hf : ∀ w ∈ laplaceDistAbsConvSet T, f w = laplaceDistTransform T w)
    (hz : (0 : ℂ) ∈ laplaceDistAbsConvSet T) :
    (fun N : ℕ ↦ ∑' k : ℕ, eulerTransformTerm f (N + 1 + k)) =o[atTop]
      (fun N : ℕ ↦ (2 : ℝ) ^ (-(N : ℤ))) := by
  obtain ⟨ho, hsumm_norm⟩ := discussion_eulerTransformTerm_isLittleO hT hf hz
  rw [Asymptotics.isLittleO_iff]
  intro ε hε
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp ((Asymptotics.isLittleO_iff.mp ho) hε)
  refine eventually_atTop.mpr ⟨N₀, fun N hN ↦ ?_⟩
  have hshift_norm : Summable (fun k : ℕ ↦ ‖eulerTransformTerm f (N + 1 + k)‖) :=
    hsumm_norm.comp_injective fun a b hab ↦ by omega
  have hgeom : Summable (fun k : ℕ ↦ ε * (1 / 2 : ℝ) ^ (N + 1) * (1 / 2 : ℝ) ^ k) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  have hle : ∀ k : ℕ,
      ‖eulerTransformTerm f (N + 1 + k)‖ ≤ ε * (1 / 2 : ℝ) ^ (N + 1) * (1 / 2 : ℝ) ^ k := by
    intro k
    have hk := hN₀ (N + 1 + k) (by omega)
    have hpow :
        ‖(2 : ℝ) ^ (-((N + 1 + k : ℕ) : ℤ))‖ = (1 / 2 : ℝ) ^ (N + 1) * (1 / 2 : ℝ) ^ k := by
      rw [Real.norm_of_nonneg (by positivity), zpow_neg, zpow_natCast, ← inv_pow, ← one_div,
        pow_add]
    rw [hpow] at hk
    exact hk.trans_eq (by ring)
  have hpowN : ‖(2 : ℝ) ^ (-(N : ℤ))‖ = (1 / 2 : ℝ) ^ N := by
    rw [Real.norm_of_nonneg (by positivity), zpow_neg, zpow_natCast, one_div, inv_pow]
  have htsum_geom : (∑' k : ℕ, ε * (1 / 2 : ℝ) ^ (N + 1) * (1 / 2 : ℝ) ^ k) =
      ε * (1 / 2 : ℝ) ^ N := by
    simp_rw [mul_assoc]
    rw [tsum_mul_left, tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num),
      pow_succ]
    ring
  calc ‖∑' k : ℕ, eulerTransformTerm f (N + 1 + k)‖
      ≤ ∑' k : ℕ, ‖eulerTransformTerm f (N + 1 + k)‖ :=
        norm_tsum_le_tsum_norm hshift_norm
    _ ≤ ∑' k : ℕ, ε * (1 / 2 : ℝ) ^ (N + 1) * (1 / 2 : ℝ) ^ k :=
        hshift_norm.tsum_le_tsum hle hgeom
    _ = ε * ‖(2 : ℝ) ^ (-(N : ℤ))‖ := by rw [htsum_geom, hpowN]

/-! ### Euler binomial averaging and regularity helpers -/

private lemma sum_Ico_choose_mul_two_pow (j N : ℕ) :
    ∑ n ∈ Finset.Ico j N, n.choose j * 2 ^ (N - 1 - n) =
      ∑ k ∈ Finset.Ico (j + 1) (N + 1), N.choose k := by
  induction N with
  | zero => simp
  | succ N ih =>
    rcases lt_trichotomy N j with hlt | rfl | hgt
    · have h1 : Finset.Ico j (N + 1) = ∅ := Finset.Ico_eq_empty_of_le (by omega)
      have h2 : Finset.Ico (j + 1) (N + 2) = ∅ := Finset.Ico_eq_empty_of_le (by omega)
      simp [h1, h2]
    · simp
    · have hsub1 : ∀ n ∈ Finset.Ico j N, (N + 1 - 1 - n) = (N - 1 - n) + 1 := fun n hn ↦ by
        have hlt : n < N := (Finset.mem_Ico.mp hn).2
        omega
      rw [Finset.sum_Ico_succ_top hgt.le]
      have hlhs : (∑ n ∈ Finset.Ico j N, n.choose j * 2 ^ (N + 1 - 1 - n)) +
          N.choose j * 2 ^ (N + 1 - 1 - N) =
          2 * (∑ n ∈ Finset.Ico j N, n.choose j * 2 ^ (N - 1 - n)) + N.choose j := by
        have hsum : ∑ n ∈ Finset.Ico j N, n.choose j * 2 ^ (N + 1 - 1 - n) =
            2 * ∑ n ∈ Finset.Ico j N, n.choose j * 2 ^ (N - 1 - n) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun n hn ↦ ?_
          rw [hsub1 n hn, pow_succ]
          ring
        rw [hsum, show N + 1 - 1 - N = 0 by omega, pow_zero, mul_one]
      rw [hlhs, ih, Finset.sum_Ico_succ_top (by omega : j + 1 ≤ N + 1)]
      have hpascal : ∑ k ∈ Finset.Ico (j + 1) (N + 1), (N + 1).choose k =
          (∑ k ∈ Finset.Ico (j + 1) (N + 1), N.choose (k - 1)) +
            ∑ k ∈ Finset.Ico (j + 1) (N + 1), N.choose k := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hk1 : 1 ≤ k := by have := (Finset.mem_Ico.mp hk).1; omega
        obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
        simp [Nat.choose_succ_succ']
      have hshift : ∑ k ∈ Finset.Ico (j + 1) (N + 1), N.choose (k - 1) =
          ∑ m ∈ Finset.Ico j N, N.choose m := by
        refine Finset.sum_bij (fun k _ ↦ k - 1)
          (fun k hk ↦ Finset.mem_Ico.mpr ⟨by have := (Finset.mem_Ico.mp hk).1; omega,
            by have := (Finset.mem_Ico.mp hk).2; omega⟩)
          (fun k₁ hk₁ k₂ hk₂ h ↦ by
            have := (Finset.mem_Ico.mp hk₁).1
            have := (Finset.mem_Ico.mp hk₂).1
            omega)
          (fun m hm ↦ ⟨m + 1, Finset.mem_Ico.mpr ⟨by have := (Finset.mem_Ico.mp hm).1; omega,
            by have := (Finset.mem_Ico.mp hm).2; omega⟩, Nat.add_sub_cancel m 1⟩)
          (fun _ _ ↦ rfl)
      have hsplit1 : ∑ m ∈ Finset.Ico j N, N.choose m =
          N.choose j + ∑ m ∈ Finset.Ico (j + 1) N, N.choose m := by
        rw [Finset.sum_eq_sum_Ico_succ_bot hgt]
      have hsplit2 : ∑ k ∈ Finset.Ico (j + 1) (N + 1), N.choose k =
          (∑ k ∈ Finset.Ico (j + 1) N, N.choose k) + N.choose N := by
        rw [Finset.sum_Ico_succ_top (by omega : j + 1 ≤ N)]
      rw [hpascal, hshift, hsplit1, hsplit2]
      simp only [Nat.choose_self]
      ring

private lemma sum_eulerTransformTerm_eq_binom_avg (f : ℂ → ℂ) (N : ℕ) :
    ∑ n ∈ Finset.range N, eulerTransformTerm f n =
      (2 : ℂ)⁻¹ ^ N * ∑ k ∈ Finset.range (N + 1),
        (N.choose k : ℂ) * ∑ j ∈ Finset.range k, (-1 : ℂ) ^ j * f j := by
  have hlhs : ∑ n ∈ Finset.range N, eulerTransformTerm f n =
      ∑ j ∈ Finset.range N, ((-1 : ℂ) ^ j * f j) *
        ∑ n ∈ Finset.Ico j N, (n.choose j : ℂ) / (2 : ℂ) ^ (n + 1) := by
    have hstep : ∑ n ∈ Finset.range N, eulerTransformTerm f n =
        ∑ n ∈ Finset.range N, ∑ j ∈ Finset.range N,
          (if j ≤ n then (n.choose j : ℂ) / (2 : ℂ) ^ (n + 1) else 0) *
            ((-1 : ℂ) ^ j * f j) := by
      refine Finset.sum_congr rfl fun n hn ↦ ?_
      have hnN : n < N := Finset.mem_range.mp hn
      rw [eulerTransformTerm_apply, forwardDiff_eq_sum, Finset.mul_sum, Finset.sum_div]
      rw [← Finset.sum_subset (Finset.range_mono (by omega : n + 1 ≤ N))]
      · refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        have hsign : (-1 : ℂ) ^ n * (-1 : ℂ) ^ (n - j) = (-1 : ℂ) ^ j := by
          rw [← pow_add]
          have h2n : (-1 : ℂ) ^ (n + (n - j)) * (-1 : ℂ) ^ j = (-1 : ℂ) ^ (2 * n) := by
            rw [← pow_add, show n + (n - j) + j = 2 * n by omega]
          calc (-1 : ℂ) ^ (n + (n - j))
              = (-1 : ℂ) ^ (n + (n - j)) * ((-1 : ℂ) ^ j * (-1 : ℂ) ^ j) := by
                rw [← pow_add, ← two_mul, pow_mul]; simp
            _ = ((-1 : ℂ) ^ (n + (n - j)) * (-1 : ℂ) ^ j) * (-1 : ℂ) ^ j := by ring
            _ = (-1 : ℂ) ^ j := by rw [h2n, pow_mul]; simp
        simp only [hjn, ↓reduceIte]
        calc (-1 : ℂ) ^ n * ((n.choose j : ℂ) * f (0 + (j : ℂ) * (1 : ℝ)) *
              (-1 : ℂ) ^ (n - j)) / (2 : ℂ) ^ (n + 1)
            = (n.choose j : ℂ) / (2 : ℂ) ^ (n + 1) *
                (((-1 : ℂ) ^ n * (-1 : ℂ) ^ (n - j)) * f j) := by
              simp only [zero_add, Complex.ofReal_one, mul_one]; ring
          _ = (n.choose j : ℂ) / (2 : ℂ) ^ (n + 1) * ((-1 : ℂ) ^ j * f j) := by rw [hsign]
      · intro j hj hnot
        have hlt : n < j := by rw [Finset.mem_range] at hnot; omega
        simp [Nat.not_le.mpr hlt]
    rw [hstep, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [← Finset.sum_mul, mul_comm]
    congr 1
    have hjN : j ≤ N := (Finset.mem_range.mp hj).le
    have hsplit : ∑ n ∈ Finset.Ico 0 N,
        (if j ≤ n then (n.choose j : ℂ) / (2 : ℂ) ^ (n + 1) else 0) =
        (∑ n ∈ Finset.Ico 0 j,
          (if j ≤ n then (n.choose j : ℂ) / (2 : ℂ) ^ (n + 1) else 0)) +
        ∑ n ∈ Finset.Ico j N,
          (if j ≤ n then (n.choose j : ℂ) / (2 : ℂ) ^ (n + 1) else 0) :=
      (Finset.sum_Ico_consecutive _ (Nat.zero_le j) hjN).symm
    have hzero : ∑ n ∈ Finset.Ico 0 j,
        (if j ≤ n then (n.choose j : ℂ) / (2 : ℂ) ^ (n + 1) else 0) = 0 :=
      Finset.sum_eq_zero fun n hn ↦ by
        have hlt : n < j := (Finset.mem_Ico.mp hn).2
        simp [Nat.not_le.mpr hlt]
    rw [Nat.Ico_zero_eq_range] at hsplit
    rw [hsplit, hzero, zero_add]
    refine Finset.sum_congr rfl fun n hn ↦ by simp [(Finset.mem_Ico.mp hn).1]
  have hrhs : (2 : ℂ)⁻¹ ^ N * ∑ k ∈ Finset.range (N + 1),
        (N.choose k : ℂ) * ∑ j ∈ Finset.range k, (-1 : ℂ) ^ j * f j =
      ∑ j ∈ Finset.range N, ((-1 : ℂ) ^ j * f j) *
        ((2 : ℂ)⁻¹ ^ N * ∑ k ∈ Finset.Ico (j + 1) (N + 1), (N.choose k : ℂ)) := by
    have hstep : ∑ k ∈ Finset.range (N + 1),
          (N.choose k : ℂ) * ∑ j ∈ Finset.range k, (-1 : ℂ) ^ j * f j =
        ∑ k ∈ Finset.range (N + 1), ∑ j ∈ Finset.range N,
          (if j < k then (N.choose k : ℂ) else 0) * ((-1 : ℂ) ^ j * f j) := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkN : k ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      rw [Finset.mul_sum, ← Finset.sum_subset (Finset.range_mono hkN)]
      · refine Finset.sum_congr rfl fun j hj ↦ by simp [Finset.mem_range.mp hj]
      · intro j _ hnot
        have hge : k ≤ j := by rw [Finset.mem_range] at hnot; omega
        simp [Nat.not_lt.mpr hge]
    rw [hstep, Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjN : j < N := Finset.mem_range.mp hj
    rw [← Finset.sum_mul]
    have hsplit : ∑ k ∈ Finset.range (N + 1), (if j < k then (N.choose k : ℂ) else 0) =
        ∑ k ∈ Finset.Ico (j + 1) (N + 1), (N.choose k : ℂ) := by
      rw [← Nat.Ico_zero_eq_range,
        ← Finset.sum_Ico_consecutive _ (Nat.zero_le (j + 1)) (Nat.succ_le_succ hjN.le)]
      have h0 : ∑ k ∈ Finset.Ico 0 (j + 1), (if j < k then (N.choose k : ℂ) else 0) = 0 :=
        Finset.sum_eq_zero fun k hk ↦ by
          have : k ≤ j := Nat.lt_succ_iff.mp (Finset.mem_Ico.mp hk).2
          simp [Nat.not_lt.mpr this]
      rw [h0, zero_add]
      refine Finset.sum_congr rfl fun k hk ↦ by
        have : j < k := (Finset.mem_Ico.mp hk).1
        simp [this]
    rw [hsplit]
    ring
  rw [hlhs, hrhs]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  congr 1
  have hcast := congrArg (Nat.cast (R := ℂ)) (sum_Ico_choose_mul_two_pow j N)
  push_cast at hcast
  have h1 : ∑ n ∈ Finset.Ico j N, (n.choose j : ℂ) / (2 : ℂ) ^ (n + 1) =
      (2 : ℂ)⁻¹ ^ N * ∑ n ∈ Finset.Ico j N, (n.choose j : ℂ) * (2 : ℂ) ^ (N - 1 - n) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    have hnN : n < N := (Finset.mem_Ico.mp hn).2
    have hpow : (2 : ℂ) ^ (n + 1) * (2 : ℂ) ^ (N - 1 - n) = (2 : ℂ) ^ N := by
      rw [← pow_add, show n + 1 + (N - 1 - n) = N by omega]
    rw [inv_pow, div_eq_mul_inv]
    calc (n.choose j : ℂ) * ((2 : ℂ) ^ (n + 1))⁻¹
        = (n.choose j : ℂ) * ((2 : ℂ) ^ (N - 1 - n) * ((2 : ℂ) ^ (n + 1) *
            (2 : ℂ) ^ (N - 1 - n))⁻¹) := by
          have hnz1 : (2 : ℂ) ^ (n + 1) ≠ 0 := pow_ne_zero _ (by norm_num)
          have hnz2 : (2 : ℂ) ^ (N - 1 - n) ≠ 0 := pow_ne_zero _ (by norm_num)
          field_simp
      _ = ((2 : ℂ) ^ N)⁻¹ * ((n.choose j : ℂ) * (2 : ℂ) ^ (N - 1 - n)) := by
          rw [hpow]; ring
  rw [h1, hcast]

private lemma tendsto_binom_avg_of_tendsto {s : ℕ → ℂ} {S : ℂ} (hs : Tendsto s atTop (𝓝 S)) :
    Tendsto (fun N : ℕ ↦ (2 : ℂ)⁻¹ ^ N * ∑ k ∈ Finset.range (N + 1), (N.choose k : ℂ) * s k)
      atTop (𝓝 S) := by
  have hones : ∀ N : ℕ,
      (2 : ℂ)⁻¹ ^ N * ∑ k ∈ Finset.range (N + 1), (N.choose k : ℂ) = 1 := fun N ↦ by
    have hsum := congrArg (Nat.cast (R := ℂ)) (Nat.sum_range_choose N)
    push_cast at hsum
    rw [hsum, inv_pow, inv_mul_cancel₀ (pow_ne_zero _ (by norm_num))]
  have hdiff : ∀ N : ℕ,
      (2 : ℂ)⁻¹ ^ N * ∑ k ∈ Finset.range (N + 1), (N.choose k : ℂ) * s k - S =
        (2 : ℂ)⁻¹ ^ N * ∑ k ∈ Finset.range (N + 1), (N.choose k : ℂ) * (s k - S) := fun N ↦ by
    calc (2 : ℂ)⁻¹ ^ N * ∑ k ∈ Finset.range (N + 1), (N.choose k : ℂ) * s k - S
        = (2 : ℂ)⁻¹ ^ N * ∑ k ∈ Finset.range (N + 1), (N.choose k : ℂ) * s k -
            ((2 : ℂ)⁻¹ ^ N * ∑ k ∈ Finset.range (N + 1), (N.choose k : ℂ) * S) := by
          rw [← Finset.sum_mul, ← mul_assoc, hones, one_mul]
      _ = (2 : ℂ)⁻¹ ^ N * ∑ k ∈ Finset.range (N + 1), (N.choose k : ℂ) * (s k - S) := by
          rw [← mul_sub, ← Finset.sum_sub_distrib]
          congr 1
          refine Finset.sum_congr rfl fun k _ ↦ by ring
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨K, hK⟩ := Metric.tendsto_atTop.mp hs (ε / 2) (half_pos hε)
  let M : ℝ := ∑ k ∈ Finset.range K, ‖s k - S‖
  have hM0 : 0 ≤ M := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  have hdecay : Tendsto (fun N : ℕ ↦ M * ((N : ℝ) ^ K * (1 / 2 : ℝ) ^ N)) atTop (𝓝 0) := by
    simpa [mul_zero, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / 2)] using
      tendsto_const_nhds.mul
        (tendsto_pow_const_mul_const_pow_of_abs_lt_one K (r := (1 / 2 : ℝ)) (by norm_num))
  obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp hdecay (ε / 2) (half_pos hε)
  refine ⟨max K N₀, fun N hN ↦ ?_⟩
  have hKN : K ≤ N := (le_max_left _ _).trans hN
  have hN0N : N₀ ≤ N := (le_max_right _ _).trans hN
  rw [Complex.dist_eq, hdiff N]
  have hsplit : ∑ k ∈ Finset.range (N + 1), (N.choose k : ℂ) * (s k - S) =
      (∑ k ∈ Finset.range K, (N.choose k : ℂ) * (s k - S)) +
        ∑ k ∈ Finset.Ico K (N + 1), (N.choose k : ℂ) * (s k - S) :=
    (Finset.sum_range_add_sum_Ico _ (by omega : K ≤ N + 1)).symm
  have hhead : (1 / 2 : ℝ) ^ N * ∑ k ∈ Finset.range K, (N.choose k : ℝ) * ‖s k - S‖ < ε / 2 := by
    have hch : ∀ k ∈ Finset.range K, (N.choose k : ℝ) ≤ (N : ℝ) ^ K := fun k hk ↦ by
      have hk_le : k ≤ K := (Finset.mem_range.mp hk).le
      have hc : (N.choose k : ℝ) ≤ (N : ℝ) ^ k := by exact_mod_cast Nat.choose_le_pow N k
      refine hc.trans ?_
      rcases eq_or_ne N 0 with rfl | hNpos
      · exact absurd (Finset.mem_range.mp hk) (by omega)
      · exact pow_le_pow_right₀
          (by exact_mod_cast Nat.succ_le_of_lt (Nat.pos_of_ne_zero hNpos)) hk_le
    have hsum_le : ∑ k ∈ Finset.range K, (N.choose k : ℝ) * ‖s k - S‖ ≤ M * (N : ℝ) ^ K := by
      calc ∑ k ∈ Finset.range K, (N.choose k : ℝ) * ‖s k - S‖
          ≤ ∑ k ∈ Finset.range K, (N : ℝ) ^ K * ‖s k - S‖ :=
            Finset.sum_le_sum fun k hk ↦ mul_le_mul_of_nonneg_right (hch k hk) (norm_nonneg _)
        _ = M * (N : ℝ) ^ K := by rw [← Finset.mul_sum, mul_comm]
    have hlt := hN₀ N hN0N
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hlt
    calc (1 / 2 : ℝ) ^ N * ∑ k ∈ Finset.range K, (N.choose k : ℝ) * ‖s k - S‖
        ≤ (1 / 2 : ℝ) ^ N * (M * (N : ℝ) ^ K) := by gcongr
      _ = M * ((N : ℝ) ^ K * (1 / 2 : ℝ) ^ N) := by ring
      _ < ε / 2 := hlt
  have htail :
      (1 / 2 : ℝ) ^ N * ∑ k ∈ Finset.Ico K (N + 1), (N.choose k : ℝ) * ‖s k - S‖ ≤ ε / 2 := by
    have hsum_le : ∑ k ∈ Finset.Ico K (N + 1), (N.choose k : ℝ) * ‖s k - S‖ ≤
        (ε / 2) * ∑ k ∈ Finset.range (N + 1), (N.choose k : ℝ) := by
      calc ∑ k ∈ Finset.Ico K (N + 1), (N.choose k : ℝ) * ‖s k - S‖
          ≤ ∑ k ∈ Finset.Ico K (N + 1), (N.choose k : ℝ) * (ε / 2) := by
            refine Finset.sum_le_sum fun k hk ↦ ?_
            have hkK : K ≤ k := (Finset.mem_Ico.mp hk).1
            have hdist : ‖s k - S‖ < ε / 2 := by simpa [Complex.dist_eq] using hK k hkK
            exact mul_le_mul_of_nonneg_left hdist.le (Nat.cast_nonneg _)
        _ ≤ ∑ k ∈ Finset.range (N + 1), (N.choose k : ℝ) * (ε / 2) :=
            Finset.sum_le_sum_of_subset_of_nonneg
              (fun k hk ↦ Finset.mem_range.mpr (Finset.mem_Ico.mp hk).2)
              (fun _ _ _ ↦ mul_nonneg (Nat.cast_nonneg _) (half_pos hε).le)
        _ = (ε / 2) * ∑ k ∈ Finset.range (N + 1), (N.choose k : ℝ) := by
            rw [← Finset.sum_mul, mul_comm]
    have h2 : ∑ k ∈ Finset.range (N + 1), (N.choose k : ℝ) = (2 : ℝ) ^ N := by
      exact_mod_cast Nat.sum_range_choose N
    calc (1 / 2 : ℝ) ^ N * ∑ k ∈ Finset.Ico K (N + 1), (N.choose k : ℝ) * ‖s k - S‖
        ≤ (1 / 2 : ℝ) ^ N * ((ε / 2) * (2 : ℝ) ^ N) := by rw [← h2]; gcongr
      _ = ε / 2 := by
          rw [one_div, inv_pow, mul_left_comm, inv_mul_cancel₀ (by positivity), mul_one]
  calc ‖(2 : ℂ)⁻¹ ^ N * ∑ k ∈ Finset.range (N + 1), (N.choose k : ℂ) * (s k - S)‖
      = (1 / 2 : ℝ) ^ N * ‖(∑ k ∈ Finset.range K, (N.choose k : ℂ) * (s k - S)) +
          ∑ k ∈ Finset.Ico K (N + 1), (N.choose k : ℂ) * (s k - S)‖ := by
        rw [norm_mul, norm_pow, norm_inv, Complex.norm_ofNat, one_div, hsplit]
    _ ≤ (1 / 2 : ℝ) ^ N * (∑ k ∈ Finset.range K, (N.choose k : ℝ) * ‖s k - S‖ +
          ∑ k ∈ Finset.Ico K (N + 1), (N.choose k : ℝ) * ‖s k - S‖) := by
        gcongr
        refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
        · refine (norm_sum_le _ _).trans_eq ?_
          refine Finset.sum_congr rfl fun k _ ↦ by rw [norm_mul, Complex.norm_natCast]
        · refine (norm_sum_le _ _).trans_eq ?_
          refine Finset.sum_congr rfl fun k _ ↦ by rw [norm_mul, Complex.norm_natCast]
    _ = (1 / 2 : ℝ) ^ N * ∑ k ∈ Finset.range K, (N.choose k : ℝ) * ‖s k - S‖ +
          (1 / 2 : ℝ) ^ N * ∑ k ∈ Finset.Ico K (N + 1), (N.choose k : ℝ) * ‖s k - S‖ := by ring
    _ < ε / 2 + ε / 2 := add_lt_add_of_lt_of_le hhead htail
    _ = ε := add_halves ε

private lemma summable_nat_pow_mul_exp_neg {c : ℝ} (hc : 0 < c) (d : ℕ) :
    Summable (fun n : ℕ ↦ (n : ℝ) ^ d * Real.exp (-c) ^ n) := by
  let r : ℝ := Real.exp (-c)
  have hr0 : 0 ≤ r := (Real.exp_pos _).le
  have hr1 : r < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hc)
  let r' : ℝ := (r + 1) / 2
  have hrr' : r < r' := by dsimp only [r']; linarith
  have hr'0 : 0 < r' := by dsimp only [r']; linarith
  have hr'1 : r' < 1 := by dsimp only [r']; linarith
  have hratio : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ d * (r / r') ^ n) atTop (𝓝 0) :=
    tendsto_pow_const_mul_const_pow_of_abs_lt_one d (r := r / r')
      (by rw [abs_of_nonneg (div_nonneg hr0 hr'0.le), div_lt_one hr'0]; exact hrr')
  have hev : ∀ᶠ n : ℕ in atTop, ‖(n : ℝ) ^ d * r ^ n‖ ≤ r' ^ n := by
    filter_upwards [(tendsto_order.1 hratio).2 1 zero_lt_one] with n hn
    rw [Real.norm_of_nonneg (by positivity),
      ← div_mul_cancel₀ (r ^ n) (pow_ne_zero n hr'0.ne'), ← div_pow]
    calc (n : ℝ) ^ d * ((r / r') ^ n * r' ^ n)
        = ((n : ℝ) ^ d * (r / r') ^ n) * r' ^ n := by ring
      _ ≤ 1 * r' ^ n := by gcongr
      _ = r' ^ n := one_mul _
  exact Summable.of_norm_bounded_eventually_nat (summable_geometric_of_lt_one hr'0.le hr'1) hev

/-! ### Euler transformation identity and geometric remainder -/

/-- When a distribution $T \in \mathcal{D}'(\mathbb{R}, \mathbb{C})$ decomposes into locally
integrable functions and Dirac derivatives $\delta^{(m)}(t - c)$ with strictly positive
singular points $c > 0$, $f$ agrees with $\mathcal{L}[T]$ on $\mathcal{A}_L(T)$, and
$0 \in \mathcal{A}_L(T)$, both the alternating series $\sum_{n=0}^\infty (-1)^n f(n)$ and its
Euler transformation converge to the same limit $S$. -/
theorem discussion_eulerTransform_eq_of_pos_singular
    {T : 𝓓'((⊤ : Opens ℝ), ℂ)} {f : ℂ → ℂ}
    (hT : IsLaplaceSingularDecomp (Set.Ioi (0 : ℝ)) T)
    (hf : ∀ w ∈ laplaceDistAbsConvSet T, f w = laplaceDistTransform T w)
    (hz : (0 : ℂ) ∈ laplaceDistAbsConvSet T) :
    ∃ S : ℂ, HasEulerTransform f S := by
  have hT_ici : IsLaplaceSingularDecomp (Set.Ici (0 : ℝ)) T := by
    rcases (isLaplaceSingularDecomp_iff _ _).mp hT with ⟨u, a, g, hg, j, b, m, c, hc, hEq⟩
    exact (isLaplaceSingularDecomp_iff _ _).mpr
      ⟨u, a, g, hg, j, b, m, c, fun k ↦ Set.Ioi_subset_Ici_self (hc k), hEq⟩
  have hEulerSumm : Summable (eulerTransformTerm f) :=
    Summable.of_norm (discussion_eulerTransformTerm_isLittleO hT_ici hf hz).2
  obtain ⟨m, s, b, hm, hs, hdecomp⟩ := exists_reduced_laplaceSingularDecomp hT
  have hset : laplaceDistAbsConvSet T = laplaceAbsConvSet m :=
    laplaceDistAbsConvSet_eq_of_decomp hm hdecomp
  have hm0 : (0 : ℂ) ∈ laplaceAbsConvSet m := hset ▸ hz
  have hm_int : Integrable m (volume.restrict (Set.Ioi (0 : ℝ))) := by
    simpa [IntegrableOn, mem_laplaceAbsConvSet_iff] using hm0
  have hmem_nat : ∀ n : ℕ, (n : ℂ) ∈ laplaceDistAbsConvSet T := fun n ↦ by
    rw [hset]
    exact laplaceAbsConvSet_mono_re hm0 (by simp)
  have hfn : ∀ n : ℕ, f n =
      laplaceFunc m n + ∑ r ∈ s, b r * Complex.exp (-(r.1 : ℂ) * n) * (n : ℂ) ^ r.2 :=
    fun n ↦ (hf n (hmem_nat n)).trans (laplaceDistTransform_eq_of_decomp hm hdecomp n)
  let S_reg : ℂ := ∫ t in Set.Ioi (0 : ℝ), m t / (1 + Complex.exp (-(t : ℂ)))
  have hreg_tend :
      Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.range N, (-1 : ℂ) ^ n * laplaceFunc m n)
        atTop (𝓝 S_reg) := by
    have hint_rewrite : ∀ N : ℕ,
        ∑ n ∈ Finset.range N, (-1 : ℂ) ^ n * laplaceFunc m n =
          ∫ t in Set.Ioi (0 : ℝ),
            ((1 - (-Complex.exp (-(t : ℂ))) ^ N) / (1 + Complex.exp (-(t : ℂ)))) * m t := by
      intro N
      have hterm_int : ∀ n ∈ Finset.range N,
          Integrable (fun t : ℝ ↦ (-1 : ℂ) ^ n * (Complex.exp (-(n : ℂ) * (t : ℂ)) * m t))
            (volume.restrict (Set.Ioi (0 : ℝ))) := fun n _ ↦
        ((mem_laplaceAbsConvSet_iff m n).mp (hset ▸ hmem_nat n)).const_mul _
      calc ∑ n ∈ Finset.range N, (-1 : ℂ) ^ n * laplaceFunc m n
          = ∑ n ∈ Finset.range N, ∫ t in Set.Ioi (0 : ℝ),
              (-1 : ℂ) ^ n * (Complex.exp (-(n : ℂ) * (t : ℂ)) * m t) := by
            refine Finset.sum_congr rfl fun n _ ↦ ?_
            rw [laplaceFunc_apply, integral_const_mul]
        _ = ∫ t in Set.Ioi (0 : ℝ),
              ∑ n ∈ Finset.range N, (-1 : ℂ) ^ n * (Complex.exp (-(n : ℂ) * (t : ℂ)) * m t) :=
            (integral_finsetSum _ hterm_int).symm
        _ = ∫ t in Set.Ioi (0 : ℝ),
              ((1 - (-Complex.exp (-(t : ℂ))) ^ N) / (1 + Complex.exp (-(t : ℂ)))) * m t := by
            refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
            have ht0 : 0 < t := Set.mem_Ioi.mp ht
            have hsum_eq :
                ∑ n ∈ Finset.range N, (-1 : ℂ) ^ n * (Complex.exp (-(n : ℂ) * (t : ℂ)) * m t) =
                  (∑ n ∈ Finset.range N, (-Complex.exp (-(t : ℂ))) ^ n) * m t := by
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun n _ ↦ ?_
              rw [← mul_assoc]
              congr 1
              rw [neg_pow (Complex.exp (-(t : ℂ))) n, ← Complex.exp_nat_mul]
              congr 2
              ring
            have hne : -Complex.exp (-(t : ℂ)) ≠ 1 := by
              intro heq
              have hn : ‖-Complex.exp (-(t : ℂ))‖ = 1 := by rw [heq, norm_one]
              rw [norm_neg, Complex.norm_exp, Complex.neg_re, Complex.ofReal_re] at hn
              linarith [Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ht0)]
            rw [hsum_eq, geom_sum_eq hne]
            congr 1
            have hden : -Complex.exp (-(t : ℂ)) - 1 = -(1 + Complex.exp (-(t : ℂ))) := by ring
            rw [hden, div_neg]
            ring
    have hden_ne : ∀ t : ℝ, 1 + Complex.exp (-(t : ℂ)) ≠ 0 := fun t h0 ↦ by
      have hcast : 1 + Complex.exp (-(t : ℂ)) = ((1 + Real.exp (-t) : ℝ) : ℂ) := by
        push_cast; rfl
      rw [hcast, Complex.ofReal_eq_zero] at h0
      linarith [Real.exp_pos (-t)]
    have hmeas : ∀ N : ℕ, AEStronglyMeasurable
        (fun t : ℝ ↦ ((1 - (-Complex.exp (-(t : ℂ))) ^ N) /
          (1 + Complex.exp (-(t : ℂ)))) * m t) (volume.restrict (Set.Ioi (0 : ℝ))) := fun N ↦
      (Continuous.div (by fun_prop) (by fun_prop) hden_ne).aestronglyMeasurable.mul
        hm_int.aestronglyMeasurable
    have hbound : ∀ N : ℕ, ∀ᵐ (t : ℝ) ∂(volume.restrict (Set.Ioi (0 : ℝ))),
        ‖((1 - (-Complex.exp (-(t : ℂ))) ^ N) / (1 + Complex.exp (-(t : ℂ)))) * m t‖ ≤
          2 * ‖m t‖ := fun N ↦ by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have ht0 : 0 < t := Set.mem_Ioi.mp ht
      have hexp_le : ‖Complex.exp (-(t : ℂ))‖ ≤ 1 := by
        rw [Complex.norm_exp, Complex.neg_re, Complex.ofReal_re, Real.exp_le_one_iff]
        linarith
      have hden_ge : 1 ≤ ‖1 + Complex.exp (-(t : ℂ))‖ := by
        have hcast : 1 + Complex.exp (-(t : ℂ)) = ((1 + Real.exp (-t) : ℝ) : ℂ) := by
          push_cast; rfl
        rw [hcast, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
        linarith [Real.exp_pos (-t)]
      have hnum_le : ‖1 - (-Complex.exp (-(t : ℂ))) ^ N‖ ≤ 2 := by
        calc ‖1 - (-Complex.exp (-(t : ℂ))) ^ N‖
            ≤ ‖(1 : ℂ)‖ + ‖(-Complex.exp (-(t : ℂ))) ^ N‖ := norm_sub_le _ _
          _ = 1 + ‖Complex.exp (-(t : ℂ))‖ ^ N := by rw [norm_one, norm_pow, norm_neg]
          _ ≤ 1 + 1 ^ N := by gcongr
          _ = 2 := by norm_num
      rw [norm_mul, norm_div]
      calc ‖1 - (-Complex.exp (-(t : ℂ))) ^ N‖ / ‖1 + Complex.exp (-(t : ℂ))‖ * ‖m t‖
          ≤ 2 / 1 * ‖m t‖ := by gcongr
        _ = 2 * ‖m t‖ := by ring
    have hlim : ∀ᵐ (t : ℝ) ∂(volume.restrict (Set.Ioi (0 : ℝ))),
        Tendsto (fun N : ℕ ↦ ((1 - (-Complex.exp (-(t : ℂ))) ^ N) /
          (1 + Complex.exp (-(t : ℂ)))) * m t) atTop
          (𝓝 (m t / (1 + Complex.exp (-(t : ℂ))))) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have ht0 : 0 < t := Set.mem_Ioi.mp ht
      have hexp_lt : ‖-Complex.exp (-(t : ℂ))‖ < 1 := by
        rw [norm_neg, Complex.norm_exp, Complex.neg_re, Complex.ofReal_re, Real.exp_lt_one_iff]
        linarith
      have hpow0 : Tendsto (fun N : ℕ ↦ (-Complex.exp (-(t : ℂ))) ^ N) atTop (𝓝 0) :=
        tendsto_pow_atTop_nhds_zero_of_norm_lt_one hexp_lt
      have hfrac : Tendsto (fun N : ℕ ↦
          ((1 - (-Complex.exp (-(t : ℂ))) ^ N) / (1 + Complex.exp (-(t : ℂ)))) * m t)
          atTop (𝓝 (((1 - 0) / (1 + Complex.exp (-(t : ℂ)))) * m t)) :=
        ((tendsto_const_nhds.sub hpow0).div_const _).mul tendsto_const_nhds
      rwa [sub_zero, one_div, inv_mul_eq_div] at hfrac
    simp_rw [hint_rewrite]
    exact tendsto_integral_of_dominated_convergence (fun t ↦ 2 * ‖m t‖) hmeas
      (hm_int.norm.const_mul 2) hbound hlim
  have hsing_summ : ∀ r ∈ s, Summable (fun n : ℕ ↦
      (-1 : ℂ) ^ n * (b r * Complex.exp (-(r.1 : ℂ) * n) * (n : ℂ) ^ r.2)) := fun r hr ↦ by
    refine Summable.of_norm_bounded
      (g := fun n : ℕ ↦ ‖b r‖ * ((n : ℝ) ^ r.2 * Real.exp (-r.1) ^ n))
      ((summable_nat_pow_mul_exp_neg (Set.mem_Ioi.mp (hs r hr)) r.2).mul_left ‖b r‖) fun n ↦ ?_
    have hre : (-(r.1 : ℂ) * (n : ℂ)).re = -r.1 * n := by
      simp [Complex.mul_re]
    rw [norm_mul, norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
      Complex.norm_exp, hre, norm_pow, Complex.norm_natCast, mul_comm (-r.1), Real.exp_nat_mul]
    exact le_of_eq (by ring)
  let S_sing : ℂ := ∑ r ∈ s, ∑' n : ℕ,
    (-1 : ℂ) ^ n * (b r * Complex.exp (-(r.1 : ℂ) * n) * (n : ℂ) ^ r.2)
  have hsing_tend : Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.range N, ∑ r ∈ s,
      (-1 : ℂ) ^ n * (b r * Complex.exp (-(r.1 : ℂ) * n) * (n : ℂ) ^ r.2))
      atTop (𝓝 S_sing) := by
    have hswap : (fun N : ℕ ↦ ∑ n ∈ Finset.range N, ∑ r ∈ s,
        (-1 : ℂ) ^ n * (b r * Complex.exp (-(r.1 : ℂ) * n) * (n : ℂ) ^ r.2)) =
        fun N : ℕ ↦ ∑ r ∈ s, ∑ n ∈ Finset.range N,
          (-1 : ℂ) ^ n * (b r * Complex.exp (-(r.1 : ℂ) * n) * (n : ℂ) ^ r.2) := by
      ext N; exact Finset.sum_comm
    rw [hswap]
    exact tendsto_finsetSum s fun r hr ↦ (hsing_summ r hr).hasSum.tendsto_sum_nat
  have hmain_tend :
      Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.range N, (-1 : ℂ) ^ n * f n)
        atTop (𝓝 (S_reg + S_sing)) := by
    have hrew : (fun N : ℕ ↦ ∑ n ∈ Finset.range N, (-1 : ℂ) ^ n * f n) =
        fun N : ℕ ↦ (∑ n ∈ Finset.range N, (-1 : ℂ) ^ n * laplaceFunc m n) +
          ∑ n ∈ Finset.range N, ∑ r ∈ s,
            (-1 : ℂ) ^ n * (b r * Complex.exp (-(r.1 : ℂ) * n) * (n : ℂ) ^ r.2) := by
      ext N
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [hfn n, mul_add, Finset.mul_sum]
    rw [hrew]
    exact hreg_tend.add hsing_tend
  refine ⟨S_reg + S_sing, (hasEulerTransform_iff f _).mpr ⟨hmain_tend, ?_⟩⟩
  have heuler_tend : Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.range N, eulerTransformTerm f n)
      atTop (𝓝 (S_reg + S_sing)) := by
    simp_rw [sum_eulerTransformTerm_eq_binom_avg]
    exact tendsto_binom_avg_of_tendsto hmain_tend
  have htsum : (∑' n : ℕ, eulerTransformTerm f n) = S_reg + S_sing :=
    tendsto_nhds_unique hEulerSumm.hasSum.tendsto_sum_nat heuler_tend
  rw [← htsum]
  exact hEulerSumm.hasSum

/-- Exact remainder identity for the alternating geometric series
$\sum_{k=0}^n (-1)^k / 2^{k+1} - 1/3 = \frac{1}{6}(-1/2)^n$. -/
theorem discussion_euler_geom_remainder (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), (-1 : ℂ) ^ k / (2 : ℂ) ^ (k + 1) - (1 / 3 : ℂ) =
      (1 / 6 : ℂ) * (-1 / 2 : ℂ) ^ n := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [Finset.sum_range_succ]
    have hstep :
        (-1 : ℂ) ^ (n + 1) / (2 : ℂ) ^ (n + 1 + 1) = (-1 / 2 : ℂ) ^ n * (-1 / 4 : ℂ) := by
      rw [div_pow, pow_succ, pow_succ, pow_succ]
      ring
    calc (∑ k ∈ Finset.range (n + 1), (-1 : ℂ) ^ k / (2 : ℂ) ^ (k + 1) +
            (-1 : ℂ) ^ (n + 1) / (2 : ℂ) ^ (n + 1 + 1)) - (1 / 3 : ℂ)
        = (∑ k ∈ Finset.range (n + 1), (-1 : ℂ) ^ k / (2 : ℂ) ^ (k + 1) - (1 / 3 : ℂ)) +
            (-1 : ℂ) ^ (n + 1) / (2 : ℂ) ^ (n + 1 + 1) := by ring
      _ = (1 / 6 : ℂ) * (-1 / 2 : ℂ) ^ n + (-1 / 2 : ℂ) ^ n * (-1 / 4 : ℂ) := by rw [ih, hstep]
      _ = (1 / 6 : ℂ) * (-1 / 2 : ℂ) ^ (n + 1) := by rw [pow_succ]; ring

/-- Sharpness at $a = 0$: for $T = \delta_0$ (singular point $c = 0 \notin (0, \infty)$),
$0 \in \mathcal{A}_L(T)$ and $\mathcal{L}[T](w) = 1$; its Euler transformation converges rapidly
with sum $1/2$ and terms $o(2^{-n})$, while the unaccelerated alternating series $\sum (-1)^n$
diverges, demonstrating why `discussion_eulerTransform_eq_of_pos_singular` assumes singular
points in `Set.Ioi 0`. -/
theorem discussion_euler_diracZero_sharpness :
    let T : 𝓓'((⊤ : Opens ℝ), ℂ) := diracDerivDist 0 0
    IsLaplaceSingularDecomp (Set.Ici (0 : ℝ)) T ∧
      (0 : ℂ) ∈ laplaceDistAbsConvSet T ∧
      (∀ w ∈ laplaceDistAbsConvSet T, (1 : ℂ) = laplaceDistTransform T w) ∧
      HasSum (eulerTransformTerm (fun _ : ℂ ↦ (1 : ℂ))) (1 / 2 : ℂ) ∧
      (eulerTransformTerm (fun _ : ℂ ↦ (1 : ℂ))) =o[atTop]
        (fun n : ℕ ↦ (2 : ℝ) ^ (-(n : ℤ))) ∧
      ¬ ∃ S : ℂ, HasEulerTransform (fun _ : ℂ ↦ (1 : ℂ)) S := by
  let T : 𝓓'((⊤ : Opens ℝ), ℂ) := diracDerivDist 0 0
  have hT_decomp : IsLaplaceSingularDecomp (Set.Ici (0 : ℝ)) T :=
    isLaplaceSingularDecomp_of_reduced (m := 0) (s := {(0, 0)}) (b := fun _ ↦ 1)
      locallyIntegrable_zero
      (fun p hp ↦ by rw [Finset.mem_singleton] at hp; rw [hp]; exact Set.mem_Ici.mpr le_rfl)
      (by simp [T])
  have h0 : (0 : ℂ) ∈ laplaceDistAbsConvSet T := by
    rw [laplaceDistAbsConvSet_diracDerivDist]; trivial
  have hf : ∀ w ∈ laplaceDistAbsConvSet T, (1 : ℂ) = laplaceDistTransform T w := fun w _ ↦ by
    rw [laplaceDistTransform_diracDerivDist]; simp
  have hzero_term : ∀ n : ℕ, n ≠ 0 → eulerTransformTerm (fun _ : ℂ ↦ (1 : ℂ)) n = 0 := by
    intro n hn
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
    rw [eulerTransformTerm_apply, forwardDiff_succ_left]
    have hconst : (fun _ : ℂ ↦ (1 : ℂ) - (1 : ℂ)) = 0 := by ext; simp
    have hfd0 : forwardDiff 1 k (0 : ℂ → ℂ) 0 = 0 := by
      rw [forwardDiff_eq_sum]; simp
    rw [hconst, hfd0, mul_zero, zero_div]
  have hsum : HasSum (eulerTransformTerm (fun _ : ℂ ↦ (1 : ℂ))) (1 / 2 : ℂ) := by
    have h0_val : eulerTransformTerm (fun _ : ℂ ↦ (1 : ℂ)) 0 = (1 / 2 : ℂ) := by
      simp [eulerTransformTerm_apply]
    simpa [h0_val] using hasSum_single (0 : ℕ) hzero_term
  have hdiv : ¬ ∃ S : ℂ, HasEulerTransform (fun _ : ℂ ↦ (1 : ℂ)) S := by
    rintro ⟨S, hSE⟩
    obtain ⟨hS, _⟩ := (hasEulerTransform_iff _ _).mp hSE
    have heven : ∀ m : ℕ, ∑ n ∈ Finset.range (2 * m), (-1 : ℂ) ^ n * (1 : ℂ) = 0 := fun m ↦ by
      induction m with
      | zero => simp
      | succ m ih =>
        rw [Nat.mul_succ, Finset.sum_range_succ, Finset.sum_range_succ, ih]
        have hpow : (-1 : ℂ) ^ (2 * m) = 1 := by rw [pow_mul]; simp
        rw [pow_succ, hpow]
        ring
    have hodd : ∀ m : ℕ, ∑ n ∈ Finset.range (2 * m + 1), (-1 : ℂ) ^ n * (1 : ℂ) = 1 := fun m ↦ by
      rw [Finset.sum_range_succ, heven m, zero_add, pow_mul]
      simp
    have hmul2 : Tendsto (fun m : ℕ ↦ 2 * m) atTop atTop :=
      tendsto_atTop_atTop.mpr fun N ↦ ⟨N, fun m hm ↦ by omega⟩
    have hsucc2 : Tendsto (fun m : ℕ ↦ 2 * m + 1) atTop atTop :=
      tendsto_atTop_atTop.mpr fun N ↦ ⟨N, fun m hm ↦ by omega⟩
    have hS0 : (0 : ℂ) = S := tendsto_nhds_unique
      (tendsto_const_nhds.congr fun m ↦ (heven m).symm) (hS.comp hmul2)
    have hS1 : (1 : ℂ) = S := tendsto_nhds_unique
      (tendsto_const_nhds.congr fun m ↦ (hodd m).symm) (hS.comp hsucc2)
    exact zero_ne_one (hS0.trans hS1.symm)
  exact ⟨hT_decomp, h0, hf, hsum, (discussion_eulerTransformTerm_isLittleO hT_decomp hf h0).1, hdiv⟩

/-! ### Non-vacuity witness for Euler transformation convergence and speed -/

/-- Non-vacuity witness for Euler transformation convergence: explicit distribution
$T = e^{-t}\mathbf{1}_{t \ge 0} + \delta(t - 1)$ with singular point $1 > 0$,
$0 \in \mathcal{A}_L(T)$, $\mathcal{L}[T](w) = (w + 1)^{-1} + e^{-w}$ on $\mathcal{A}_L(T)$,
jointly satisfying `HasEulerTransform` and $o(2^{-n})$ term and tail convergence rates. -/
theorem discussion_euler_nonvacuity_witness :
    IsLaplaceSingularDecomp (Set.Ioi (0 : ℝ))
        (funcDist (fun t : ℝ ↦ Complex.exp (-(t : ℂ))) + diracDerivDist 0 1) ∧
      (0 : ℂ) ∈ laplaceDistAbsConvSet
        (funcDist (fun t : ℝ ↦ Complex.exp (-(t : ℂ))) + diracDerivDist 0 1) ∧
      (∀ w ∈ laplaceDistAbsConvSet
          (funcDist (fun t : ℝ ↦ Complex.exp (-(t : ℂ))) + diracDerivDist 0 1),
        (w + 1)⁻¹ + Complex.exp (-w) =
          laplaceDistTransform
            (funcDist (fun t : ℝ ↦ Complex.exp (-(t : ℂ))) + diracDerivDist 0 1) w) ∧
      (∃ S : ℂ, HasEulerTransform (fun w : ℂ ↦ (w + 1)⁻¹ + Complex.exp (-w)) S) ∧
      (eulerTransformTerm (fun w : ℂ ↦ (w + 1)⁻¹ + Complex.exp (-w))) =o[atTop]
        (fun n : ℕ ↦ (2 : ℝ) ^ (-(n : ℤ))) ∧
      (fun N : ℕ ↦
        ∑' k : ℕ, eulerTransformTerm (fun w : ℂ ↦ (w + 1)⁻¹ + Complex.exp (-w)) (N + 1 + k))
        =o[atTop] (fun N : ℕ ↦ (2 : ℝ) ^ (-(N : ℤ))) := by
  let m : ℝ → ℂ := fun t ↦ Complex.exp (-(t : ℂ))
  let T : 𝓓'((⊤ : Opens ℝ), ℂ) := funcDist m + diracDerivDist 0 1
  let f : ℂ → ℂ := fun w ↦ (w + 1)⁻¹ + Complex.exp (-w)
  have hm : LocallyIntegrable m := (by fun_prop : Continuous m).locallyIntegrable
  have hdecomp : T = funcDist m + ∑ p ∈ ({(1, 0)} : Finset (ℝ × ℕ)),
      (fun _ : ℝ × ℕ ↦ (1 : ℂ)) p • diracDerivDist p.2 p.1 := by
    simp [T]
  have hT_ioi : IsLaplaceSingularDecomp (Set.Ioi (0 : ℝ)) T :=
    isLaplaceSingularDecomp_of_reduced hm (fun p hp ↦ by
      simp only [Finset.mem_singleton] at hp
      rw [hp]
      exact Set.mem_Ioi.mpr zero_lt_one) hdecomp
  have hT_ici : IsLaplaceSingularDecomp (Set.Ici (0 : ℝ)) T :=
    isLaplaceSingularDecomp_of_reduced hm (fun p hp ↦ by
      simp only [Finset.mem_singleton] at hp
      rw [hp]
      exact Set.mem_Ici.mpr zero_le_one) hdecomp
  have hset : laplaceDistAbsConvSet T = laplaceAbsConvSet m :=
    laplaceDistAbsConvSet_eq_of_decomp hm hdecomp
  have h0 : (0 : ℂ) ∈ laplaceDistAbsConvSet T := by
    rw [hset, mem_laplaceAbsConvSet_iff]
    simpa [m] using integrableOn_exp_mul_complex_Ioi (a := (-1 : ℂ)) (by simp) 0
  have hf : ∀ w ∈ laplaceDistAbsConvSet T, f w = laplaceDistTransform T w := by
    intro w hw
    rw [hset, mem_laplaceAbsConvSet_iff] at hw
    have hre : 0 < (w + 1).re := by
      by_contra hle
      push Not at hle
      have hge1 : IntegrableOn (fun _ : ℝ ↦ (1 : ℝ)) (Set.Ioi (0 : ℝ)) := by
        refine hw.norm.mono (aestronglyMeasurable_const) ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        have hexp : Complex.exp (-w * (t : ℂ)) * m t = Complex.exp (-(w + 1) * (t : ℂ)) := by
          dsimp only [m]; rw [← Complex.exp_add]; congr 1; ring
        rw [hexp, Complex.norm_exp, Real.norm_of_nonneg zero_le_one,
          Real.norm_of_nonneg (Real.exp_pos _).le]
        have harg : (-(w + 1) * (t : ℂ)).re = -(w + 1).re * t := by
          simp [Complex.mul_re]
        rw [harg, Real.one_le_exp_iff]
        nlinarith [(Set.mem_Ioi.mp ht).le]
      have hfin : IsFiniteMeasure (volume.restrict (Set.Ioi (0 : ℝ))) :=
        (integrable_const_iff.mp hge1).resolve_left one_ne_zero
      have hvol : volume (Set.Ioi (0 : ℝ)) < ⊤ := by
        simpa [Measure.restrict_apply_univ] using hfin.measure_univ_lt_top
      simp [Real.volume_Ioi] at hvol
    have hint : laplaceFunc m w = (w + 1)⁻¹ := by
      rw [laplaceFunc_apply]
      have heq : (fun t : ℝ ↦ Complex.exp (-w * (t : ℂ)) * m t) =
          fun t : ℝ ↦ Complex.exp (-(w + 1) * (t : ℂ)) := by
        ext t; dsimp only [m]; rw [← Complex.exp_add]; congr 1; ring
      have ha_re : (-(w + 1)).re < 0 := by simpa using neg_lt_zero.mpr hre
      have hne : w + 1 ≠ 0 := fun h0' ↦ by
        rw [h0', Complex.zero_re] at hre
        exact lt_irrefl _ hre
      rw [heq, integral_exp_mul_complex_Ioi ha_re 0]
      simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero]
      field_simp [hne]
    rw [laplaceDistTransform_eq_of_decomp hm hdecomp w, hint]
    simp [f, Finset.sum_singleton]
  have hf_eq : ∀ w ∈ laplaceDistAbsConvSet T, f w = laplaceDistTransform T w := hf
  exact ⟨hT_ioi, h0, hf_eq,
    discussion_eulerTransform_eq_of_pos_singular hT_ioi hf_eq h0,
    (discussion_eulerTransformTerm_isLittleO hT_ici hf_eq h0).1,
    discussion_eulerTransform_tail_isLittleO hT_ici hf_eq h0⟩

end Papers.arxiv_2404_04288
