module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Weilin Chen, Clifford Lam, "Factor Strength
   Estimation in Vector and Matrix Time Series Factor Models", arXiv:2405.07294 (v1),
   https://arxiv.org/abs/2405.07294. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_07294.BonamiInequality
public import Papers.arxiv_2405_07294.RademacherProcess
import Mathlib.Analysis.PSeries

/-!
# Long-Memory $\ell^2$ Filters, Causal Realizations, and $L^2$ Truncation Bounds

This module constructs the normalized long-memory filters `longMemFilter`
($a_q \asymp (q + 1)^{-3/4}$) and `slowMemFilter` ($a_q \asymp (q + 1)^{-5/8}$), proves
$\sum_{q=0}^\infty a_q^2 = 1$ and polynomial autocovariance lower bounds, establishes Toeplitz
variance lower bounds along `erratum2T n = 2 ^ (n + 3)`, realizes $L^2(\mu)$ causal processes
(`radCausalProcess`, `longMemCausalProcess`, `slowMemCausalProcess`), and proves $L^4$ tail and
$L^2(\mu)$ sample-square convergence for truncated partial sums in Weilin Chen and Clifford Lam,
*Factor Strength Estimation in Vector and Matrix Time Series Factor Models* (`arXiv:2405.07294v1`),
under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2405.07294».longMemFilter`,
  `Papers.«arxiv-2405.07294».not_summable_sq_linearFilterAutocov_longMemFilter`,
  `Papers.«arxiv-2405.07294».slowMemFilter`,
  `Papers.«arxiv-2405.07294».slowMemFilter_autocov_ge`: unit-$\ell^2$ long-memory filters with
  polynomial autocovariance lower bounds.
* `Papers.«arxiv-2405.07294».erratum2T`, `Papers.«arxiv-2405.07294».longMem_toeplitz_lower`,
  `Papers.«arxiv-2405.07294».slowMem_toeplitz_lower`: dyadic sample sizes and Toeplitz variance
  lower bounds ($(n + 1)/T_n$ and $T_n^{-1/2}$).
* `Papers.«arxiv-2405.07294».radCausalProcess`,
  `Papers.«arxiv-2405.07294».longMemCausalProcess`,
  `Papers.«arxiv-2405.07294».slowMemCausalProcess`,
  `Papers.«arxiv-2405.07294».rad_W_L2_conv`,
  `Papers.«arxiv-2405.07294».longMem_W_L2_conv`,
  `Papers.«arxiv-2405.07294».slowMem_W_L2_conv`: genuine $L^2(\mu)$ causal processes and
  sample-square truncation convergence.

## Source correspondence

* Supports the Erratum 2 counterexamples against `main.tex` lines 456--468 and 1138--1166 in
  `CausalSharpness.lean`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Finset
open scoped BigOperators Topology ENNReal

namespace Papers.arxiv_2405_07294

/-! ### Section 1: Long-Memory $\ell^2$ Filter and Toeplitz Lower Bound -/

private theorem summable_longMemRaw_sq :
    Summable (fun q : ℕ ↦ ((q + 1 : ℝ) ^ (- (3 / 4 : ℝ))) ^ 2) := by
  refine ((summable_nat_add_iff 1).mpr
    (Real.summable_nat_rpow_inv.mpr (by norm_num : 1 < (3 / 2 : ℝ)))).congr fun q ↦ ?_
  have hq : (0 : ℝ) < (q + 1 : ℝ) := by positivity
  rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hq.le]
  norm_num; rw [Real.rpow_neg hq.le]

private theorem one_le_longMemRawNormSq :
    1 ≤ ∑' q : ℕ, ((q + 1 : ℝ) ^ (- (3 / 4 : ℝ))) ^ 2 := by
  have h0 : (((0 : ℕ) + 1 : ℝ) ^ (- (3 / 4 : ℝ))) ^ 2 = 1 := by norm_num
  nth_rw 1 [← h0]; exact summable_longMemRaw_sq.le_tsum 0 (fun _ _ ↦ sq_nonneg _)

/-- Normalized long-memory $\ell^2$ filter $a_q = c_0 (q + 1)^{-3/4}$ with
$\sum_{q=0}^\infty a_q^2 = 1$ and $\sum_{h=0}^\infty \gamma_a(h)^2 = \infty$. -/
noncomputable def longMemFilter (q : ℕ) : ℝ :=
  (q + 1 : ℝ) ^ (- (3 / 4 : ℝ)) / Real.sqrt (∑' k : ℕ, ((k + 1 : ℝ) ^ (- (3 / 4 : ℝ))) ^ 2)

/-- Definitional unfolding of `longMemFilter`. -/
theorem longMemFilter_def (q : ℕ) :
    longMemFilter q =
      (q + 1 : ℝ) ^ (- (3 / 4 : ℝ)) /
        Real.sqrt (∑' k : ℕ, ((k + 1 : ℝ) ^ (- (3 / 4 : ℝ))) ^ 2) := by rfl

/-- The normalized long-memory filter is nonnegative. -/
theorem longMemFilter_nonneg (q : ℕ) : 0 ≤ longMemFilter q := by
  rw [longMemFilter_def]; positivity

/-- The normalized long-memory filter is square-summable with unit $\ell^2$ norm. -/
theorem summable_sq_longMemFilter : Summable (fun q : ℕ ↦ (longMemFilter q) ^ 2) :=
  (summable_longMemRaw_sq.div_const
    (∑' k : ℕ, ((k + 1 : ℝ) ^ (- (3 / 4 : ℝ))) ^ 2)).congr fun q ↦ by
      rw [longMemFilter_def, div_pow, Real.sq_sqrt (by linarith [one_le_longMemRawNormSq])]

/-- Unit $\ell^2$ normalization $\sum_{q=0}^\infty a_q^2 = 1$ for `longMemFilter`. -/
theorem tsum_sq_longMemFilter : ∑' q : ℕ, (longMemFilter q) ^ 2 = 1 := by
  let S₀ : ℝ := ∑' k : ℕ, ((k + 1 : ℝ) ^ (- (3 / 4 : ℝ))) ^ 2
  have hS₀ : 0 < S₀ := by linarith [one_le_longMemRawNormSq]
  have heq : (fun q : ℕ ↦ (longMemFilter q) ^ 2) =
      fun q : ℕ ↦ ((q + 1 : ℝ) ^ (- (3 / 4 : ℝ))) ^ 2 / S₀ := by
    ext q; rw [longMemFilter_def, div_pow, Real.sq_sqrt hS₀.le]
  rw [heq, tsum_div_const, div_self hS₀.ne']

/-- Polynomial lag-$h$ autocovariance lower bound $\gamma_a(h) \ge c_\gamma / \sqrt{h + 1}$ for
`longMemFilter`. -/
theorem longMemFilter_autocov_ge :
    ∃ c_γ > 0, ∀ h : ℕ, c_γ / Real.sqrt (h + 1 : ℝ) ≤ linearFilterAutocov longMemFilter h := by
  let S₀ : ℝ := ∑' k : ℕ, ((k + 1 : ℝ) ^ (- (3 / 4 : ℝ))) ^ 2
  have hS : 0 < S₀ := by linarith [one_le_longMemRawNormSq]
  refine ⟨1 / (8 * S₀), by positivity, fun h ↦ ?_⟩
  have hh_pos : (0 : ℝ) < (h + 1 : ℝ) := by positivity
  have h_le_tsum := (summable_mul_shift summable_sq_longMemFilter h).sum_le_tsum
    (Finset.Icc h (2 * h)) (fun q _ ↦
      mul_nonneg (longMemFilter_nonneg q) (longMemFilter_nonneg (q + h)))
  have h_term (q : ℕ) (hq : q ∈ Finset.Icc h (2 * h)) :
      ((1 / 8 : ℝ) / S₀) * (h + 1 : ℝ) ^ (- (3 / 2 : ℝ)) ≤
        longMemFilter q * longMemFilter (q + h) := by
    rw [Finset.mem_Icc] at hq
    have hr1 : (4 * (h + 1 : ℝ)) ^ (- (3 / 4 : ℝ)) ≤ (q + 1 : ℝ) ^ (- (3 / 4 : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos (by positivity)
        (by exact_mod_cast (by omega : q + 1 ≤ 4 * (h + 1))) (by norm_num)
    have hr2 : (4 * (h + 1 : ℝ)) ^ (- (3 / 4 : ℝ)) ≤
        ((q + h : ℕ) + 1 : ℝ) ^ (- (3 / 4 : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos (by positivity)
        (by exact_mod_cast (by omega : q + h + 1 ≤ 4 * (h + 1))) (by norm_num)
    have h4_eq : (4 : ℝ) ^ (- (3 / 2 : ℝ)) = 1 / 8 := by
      rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, ← Real.rpow_natCast,
        ← Real.rpow_mul (by norm_num)]; norm_num
    have hmul : (1 / 8 : ℝ) * (h + 1 : ℝ) ^ (- (3 / 2 : ℝ)) ≤
        (q + 1 : ℝ) ^ (- (3 / 4 : ℝ)) * ((q + h : ℕ) + 1 : ℝ) ^ (- (3 / 4 : ℝ)) := by
      calc (1 / 8 : ℝ) * (h + 1 : ℝ) ^ (- (3 / 2 : ℝ))
          = (4 * (h + 1 : ℝ)) ^ (- (3 / 2 : ℝ)) := by
            rw [Real.mul_rpow (by norm_num) hh_pos.le, h4_eq]
        _ = (4 * (h + 1 : ℝ)) ^ (- (3 / 4 : ℝ)) * (4 * (h + 1 : ℝ)) ^ (- (3 / 4 : ℝ)) := by
            rw [← Real.rpow_add (by positivity)]; norm_num
        _ ≤ _ := mul_le_mul hr1 hr2 (by positivity) (by positivity)
    rw [longMemFilter_def, longMemFilter_def, div_mul_div_comm, Real.mul_self_sqrt hS.le,
      show ((1 / 8 : ℝ) / S₀) * (h + 1 : ℝ) ^ (- (3 / 2 : ℝ)) =
        ((1 / 8 : ℝ) * (h + 1 : ℝ) ^ (- (3 / 2 : ℝ))) / S₀ by ring]
    exact div_le_div_of_nonneg_right hmul hS.le
  have h_sum_ge : (1 / (8 * S₀)) / Real.sqrt (h + 1 : ℝ) ≤
      ∑ q ∈ Finset.Icc h (2 * h), longMemFilter q * longMemFilter (q + h) := by
    calc (1 / (8 * S₀)) / Real.sqrt (h + 1 : ℝ)
        = (h + 1 : ℝ) * (((1 / 8 : ℝ) / S₀) * (h + 1 : ℝ) ^ (- (3 / 2 : ℝ))) := by
          rw [Real.sqrt_eq_rpow, div_eq_mul_inv, ← Real.rpow_neg hh_pos.le]
          have h1 : (h + 1 : ℝ) * (h + 1 : ℝ) ^ (- (3 / 2 : ℝ)) =
              (h + 1 : ℝ) ^ (- (1 / 2 : ℝ)) := by
            nth_rw 1 [← Real.rpow_one (h + 1 : ℝ)]; rw [← Real.rpow_add hh_pos]; norm_num
          rw [← h1]; ring
      _ = ∑ _q ∈ Finset.Icc h (2 * h),
            (((1 / 8 : ℝ) / S₀) * (h + 1 : ℝ) ^ (- (3 / 2 : ℝ))) := by
          rw [Finset.sum_const, Nat.card_Icc, show 2 * h + 1 - h = h + 1 by omega, nsmul_eq_mul]
          push_cast; rfl
      _ ≤ _ := Finset.sum_le_sum h_term
  rw [linearFilterAutocov_def]; exact h_sum_ge.trans h_le_tsum

/-- The autocovariance sequence of `longMemFilter` is NOT square-summable. -/
theorem not_summable_sq_linearFilterAutocov_longMemFilter :
    ¬ Summable (fun h : ℕ ↦ (linearFilterAutocov longMemFilter h) ^ 2) := by
  intro hsum
  obtain ⟨c_γ, hcγ, h_ge⟩ := longMemFilter_autocov_ge
  have hc : 0 < c_γ ^ 2 := sq_pos_of_pos hcγ
  have h_inv_sum : Summable (fun h : ℕ ↦ (h + 1 : ℝ)⁻¹) := by
    refine (hsum.div_const (c_γ ^ 2)).of_nonneg_of_le (fun _ ↦ by positivity) fun h ↦ ?_
    have hh_pos : (0 : ℝ) < (h + 1 : ℝ) := by positivity
    have hsq := pow_le_pow_left₀ (by positivity) (h_ge h) 2
    rw [div_pow, Real.sq_sqrt hh_pos.le] at hsq
    exact le_of_eq_of_le (by field_simp [hc.ne']) (div_le_div_of_nonneg_right hsq hc.le)
  exact Real.not_summable_natCast_inv
    ((summable_nat_add_iff 1).mp (h_inv_sum.congr fun h ↦ by push_cast; rfl))

/-- Sample-size sequence $T_n = 2^{n+3}$ for the Erratum 2 long-memory counterexamples. -/
def erratum2T (n : ℕ) : ℕ := 2 ^ (n + 3)

/-- Definitional unfolding of `erratum2T`. -/
theorem erratum2T_def (n : ℕ) : erratum2T n = 2 ^ (n + 3) := by rfl

/-- Strict positivity of `erratum2T n`. -/
theorem erratum2T_pos (n : ℕ) : 0 < erratum2T n := by
  rw [erratum2T_def]; positivity

/-- Divergence $T_n = 2^{n+3} \to \infty$ as $n \to \infty$. -/
theorem erratum2T_tendsto :
    Filter.Tendsto (fun n ↦ (erratum2T n : ℝ)) Filter.atTop Filter.atTop :=
  Filter.tendsto_atTop.mpr fun B ↦ Filter.eventually_atTop.mpr ⟨Nat.ceil B, fun n hn ↦ by
    rw [erratum2T_def]
    have hpow : (n : ℝ) ≤ (2 ^ (n + 3) : ℕ) := by
      exact_mod_cast (Nat.lt_pow_self (a := 2) (by norm_num) (n := n) |>.le.trans
        (Nat.pow_le_pow_right (by norm_num) (by omega)))
    linarith [Nat.le_ceil B, (show (Nat.ceil B : ℝ) ≤ n from by exact_mod_cast hn)]⟩

/-- Dyadic Toeplitz lower bound showing the cross-lag autocovariance sum for `longMemFilter` grows
asymptotically as $(n + 1) / T_n$. -/
theorem longMem_toeplitz_lower :
    ∃ c_lower > 0, ∀ᶠ n : ℕ in Filter.atTop,
      c_lower * (n + 1 : ℝ) / (erratum2T n : ℝ) ≤
        (2 / (erratum2T n : ℝ) ^ 2) * ∑ t : Fin (erratum2T n), ∑ s : Fin (erratum2T n),
          (linearFilterAutocov longMemFilter (Int.natAbs ((t : ℤ) - (s : ℤ)))) ^ 2 -
          4 / (erratum2T n : ℝ) := by
  obtain ⟨c_γ, hcγ, h_ge⟩ := longMemFilter_autocov_ge
  let c_lower : ℝ := c_γ ^ 2 / 4
  refine ⟨c_lower, by positivity,
    Filter.eventually_atTop.mpr ⟨Nat.ceil (16 / c_γ ^ 2), fun n hn ↦ ?_⟩⟩
  let T : ℕ := erratum2T n
  let H : ℕ := 2 ^ (n + 2)
  have hT_eq : T = 2 * H := by dsimp [T, erratum2T, H]; ring
  have hT_pos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast erratum2T_pos n
  let φ : Fin H × Fin H ↪ Fin T × Fin T :=
    ⟨fun p ↦ (⟨p.1.1, by omega⟩, ⟨p.1.1 + p.2.1, by omega⟩), fun p₁ p₂ hp ↦ by
      rcases p₁ with ⟨⟨t₁, _⟩, ⟨h₁, _⟩⟩; rcases p₂ with ⟨⟨t₂, _⟩, ⟨h₂, _⟩⟩
      simp only [Prod.mk.injEq, Fin.ext_iff] at hp; ext <;> dsimp <;> omega⟩
  let g (q : Fin T × Fin T) : ℝ :=
    (linearFilterAutocov longMemFilter (Int.natAbs ((q.1 : ℤ) - (q.2 : ℤ)))) ^ 2
  have h_double : (H : ℝ) * ∑ h ∈ Finset.Ico 1 H, (linearFilterAutocov longMemFilter h) ^ 2 ≤
      ∑ t : Fin T, ∑ s : Fin T,
        (linearFilterAutocov longMemFilter (Int.natAbs ((t : ℤ) - (s : ℤ)))) ^ 2 := by
    have h_eq : ∑ p : Fin H × Fin H, g (φ p) =
        (H : ℝ) * ∑ h : Fin H, (linearFilterAutocov longMemFilter h.1) ^ 2 := by
      rw [Fintype.sum_prod_type]
      have hφ (t h : Fin H) :
          Int.natAbs (((φ (t, h)).1 : ℤ) - ((φ (t, h)).2 : ℤ)) = h.1 := by
        have h1 : ((φ (t, h)).1 : ℤ) = (t.1 : ℤ) := rfl
        have h2 : ((φ (t, h)).2 : ℤ) = (t.1 : ℤ) + (h.1 : ℤ) := rfl
        omega
      simp_rw [g, hφ, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have h_le_prod : ∑ p : Fin H × Fin H, g (φ p) ≤ ∑ q : Fin T × Fin T, g q := by
      rw [← Finset.sum_map Finset.univ φ g]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ ↦ sq_nonneg _
    have h_ico_le : ∑ h ∈ Finset.Ico 1 H, (linearFilterAutocov longMemFilter h) ^ 2 ≤
        ∑ h : Fin H, (linearFilterAutocov longMemFilter h.1) ^ 2 := by
      rw [Fin.sum_univ_eq_sum_range (fun h : ℕ ↦ (linearFilterAutocov longMemFilter h) ^ 2) H]
      exact Finset.sum_le_sum_of_subset_of_nonneg
        (fun _ hh ↦ Finset.mem_range.mpr (Finset.mem_Ico.mp hh).2) fun _ _ _ ↦ sq_nonneg _
    calc (H : ℝ) * ∑ h ∈ Finset.Ico 1 H, (linearFilterAutocov longMemFilter h) ^ 2
        ≤ (H : ℝ) * ∑ h : Fin H, (linearFilterAutocov longMemFilter h.1) ^ 2 :=
          mul_le_mul_of_nonneg_left h_ico_le (Nat.cast_nonneg H)
      _ = ∑ p : Fin H × Fin H, g (φ p) := h_eq.symm
      _ ≤ ∑ q : Fin T × Fin T, g q := h_le_prod
      _ = _ := Fintype.sum_prod_type _
  have h_block (m : ℕ) : (1 / 2 : ℝ) ≤
      ∑ h ∈ Finset.Ico (2 ^ m : ℕ) (2 ^ (m + 1) : ℕ), (h + 1 : ℝ)⁻¹ := by
    have hcard : (Finset.Ico (2 ^ m : ℕ) (2 ^ (m + 1) : ℕ)).card = 2 ^ m := by
      rw [Nat.card_Ico]; ring_nf; omega
    calc (1 / 2 : ℝ) = (2 ^ m : ℝ) * (2 ^ (m + 1) : ℝ)⁻¹ := by rw [pow_succ]; field_simp
      _ = ∑ _h ∈ Finset.Ico (2 ^ m : ℕ) (2 ^ (m + 1) : ℕ), (2 ^ (m + 1) : ℝ)⁻¹ := by
          rw [Finset.sum_const, hcard, nsmul_eq_mul]; push_cast; rfl
      _ ≤ _ := Finset.sum_le_sum fun h hh ↦
          inv_anti₀ (by positivity) (by exact_mod_cast (Finset.mem_Ico.mp hh).2)
  have h_harm : (n + 2 : ℝ) / 2 ≤ ∑ h ∈ Finset.Ico 1 H, (h + 1 : ℝ)⁻¹ := by
    have h_eq : Finset.Ico 1 H =
        (Finset.range (n + 2)).biUnion (fun m ↦ Finset.Ico (2 ^ m : ℕ) (2 ^ (m + 1) : ℕ)) := by
      ext h; simp only [Finset.mem_Ico, Finset.mem_biUnion, Finset.mem_range]
      refine ⟨fun ⟨h1, hH⟩ ↦ ⟨Nat.log 2 h, ?_, Nat.pow_log_le_self 2 (by omega),
          Nat.lt_pow_succ_log_self (by norm_num) h⟩,
        fun ⟨m, hm, hm1, hm2⟩ ↦ ⟨(Nat.one_le_pow m 2 (by norm_num)).trans hm1,
          hm2.trans_le (Nat.pow_le_pow_right (by norm_num) (by omega))⟩⟩
      by_contra hge; push Not at hge
      have := Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) hge
      have := Nat.pow_log_le_self 2 (by omega : h ≠ 0); omega
    rw [h_eq, Finset.sum_biUnion (fun m₁ _ m₂ _ hne ↦ Finset.disjoint_left.mpr fun h h1 h2 ↦ by
      rw [Finset.mem_Ico] at h1 h2
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have := Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) hlt; omega
      · have := Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) hgt; omega)]
    calc (n + 2 : ℝ) / 2 = ∑ _m ∈ Finset.range (n + 2), (1 / 2 : ℝ) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring
      _ ≤ _ := Finset.sum_le_sum fun m _ ↦ h_block m
  have h_ico_γ : c_γ ^ 2 * ((n + 2 : ℝ) / 2) ≤
      ∑ h ∈ Finset.Ico 1 H, (linearFilterAutocov longMemFilter h) ^ 2 := by
    calc c_γ ^ 2 * ((n + 2 : ℝ) / 2) ≤ c_γ ^ 2 * ∑ h ∈ Finset.Ico 1 H, (h + 1 : ℝ)⁻¹ :=
          mul_le_mul_of_nonneg_left h_harm (sq_nonneg _)
      _ = ∑ h ∈ Finset.Ico 1 H, c_γ ^ 2 * (h + 1 : ℝ)⁻¹ := Finset.mul_sum _ _ _
      _ ≤ _ := Finset.sum_le_sum fun h _ ↦ by
          have hh_pos : (0 : ℝ) < (h + 1 : ℝ) := by positivity
          have hsq := pow_le_pow_left₀ (by positivity) (h_ge h) 2
          rwa [div_pow, Real.sq_sqrt hh_pos.le, div_eq_mul_inv] at hsq
  have hH_real : (H : ℝ) = (T : ℝ) / 2 := by
    have hT' : (T : ℝ) = 2 * (H : ℝ) := by exact_mod_cast hT_eq
    linarith
  have h_final_toep : c_γ ^ 2 * ((n + 2 : ℝ) / 2) * ((T : ℝ) / 2) ≤
      ∑ t : Fin T, ∑ s : Fin T,
        (linearFilterAutocov longMemFilter (Int.natAbs ((t : ℤ) - (s : ℤ)))) ^ 2 :=
    (show c_γ ^ 2 * ((n + 2 : ℝ) / 2) * ((T : ℝ) / 2) =
        (H : ℝ) * (c_γ ^ 2 * ((n + 2 : ℝ) / 2)) by rw [hH_real]; ring).trans_le
      ((mul_le_mul_of_nonneg_left h_ico_γ (Nat.cast_nonneg H)).trans h_double)
  have hn' : (Nat.ceil (16 / c_γ ^ 2) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn_mul : 16 ≤ c_γ ^ 2 * (n : ℝ) := by
    simpa [mul_comm] using
      (div_le_iff₀ (sq_pos_of_pos hcγ)).mp ((Nat.le_ceil (16 / c_γ ^ 2)).trans hn')
  have h_num : c_lower * (n + 1 : ℝ) + 4 ≤ (c_γ ^ 2 / 2) * (n + 2 : ℝ) := by
    dsimp [c_lower]; nlinarith
  have hmul := mul_le_mul_of_nonneg_left h_final_toep (by positivity : 0 ≤ 2 / (T : ℝ) ^ 2)
  rw [show (2 / (T : ℝ) ^ 2) * (c_γ ^ 2 * ((n + 2 : ℝ) / 2) * ((T : ℝ) / 2)) =
      ((c_γ ^ 2 / 2) * (n + 2 : ℝ)) / (T : ℝ) by field_simp [hT_pos.ne']] at hmul
  have h1 := (div_le_div_of_nonneg_right h_num hT_pos.le).trans hmul
  dsimp [T] at h1; rw [add_div] at h1; linarith

private theorem summable_slowMemRaw_sq :
    Summable (fun q : ℕ ↦ ((q + 1 : ℝ) ^ (- (5 / 8 : ℝ))) ^ 2) := by
  refine ((summable_nat_add_iff 1).mpr
    (Real.summable_nat_rpow_inv.mpr (by norm_num : 1 < (5 / 4 : ℝ)))).congr fun q ↦ ?_
  have hq : (0 : ℝ) < (q + 1 : ℝ) := by positivity
  rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hq.le]
  norm_num; rw [Real.rpow_neg hq.le]

private theorem one_le_slowMemRawNormSq :
    1 ≤ ∑' q : ℕ, ((q + 1 : ℝ) ^ (- (5 / 8 : ℝ))) ^ 2 := by
  have h0 : (((0 : ℕ) + 1 : ℝ) ^ (- (5 / 8 : ℝ))) ^ 2 = 1 := by norm_num
  nth_rw 1 [← h0]; exact summable_slowMemRaw_sq.le_tsum 0 (fun _ _ ↦ sq_nonneg _)

/-- Slower-decaying long-memory $\ell^2$ filter $a_q = c_0 (q + 1)^{-5/8}$ with
$\sum_{q=0}^\infty a_q^2 = 1$ and $\gamma_a(h) \gtrsim (h + 1)^{-1/4}$. -/
noncomputable def slowMemFilter (q : ℕ) : ℝ :=
  (q + 1 : ℝ) ^ (- (5 / 8 : ℝ)) / Real.sqrt (∑' k : ℕ, ((k + 1 : ℝ) ^ (- (5 / 8 : ℝ))) ^ 2)

/-- Definitional unfolding of `slowMemFilter`. -/
theorem slowMemFilter_def (q : ℕ) :
    slowMemFilter q =
      (q + 1 : ℝ) ^ (- (5 / 8 : ℝ)) /
        Real.sqrt (∑' k : ℕ, ((k + 1 : ℝ) ^ (- (5 / 8 : ℝ))) ^ 2) := by rfl

/-- Nonnegativity of `slowMemFilter`. -/
theorem slowMemFilter_nonneg (q : ℕ) : 0 ≤ slowMemFilter q := by
  rw [slowMemFilter_def]; positivity

/-- Square-summability of `slowMemFilter`. -/
theorem summable_sq_slowMemFilter : Summable (fun q : ℕ ↦ (slowMemFilter q) ^ 2) :=
  (summable_slowMemRaw_sq.div_const
    (∑' k : ℕ, ((k + 1 : ℝ) ^ (- (5 / 8 : ℝ))) ^ 2)).congr fun q ↦ by
      rw [slowMemFilter_def, div_pow, Real.sq_sqrt (by linarith [one_le_slowMemRawNormSq])]

/-- Unit $\ell^2$ normalization $\sum_{q=0}^\infty a_q^2 = 1$ for `slowMemFilter`. -/
theorem tsum_sq_slowMemFilter : ∑' q : ℕ, (slowMemFilter q) ^ 2 = 1 := by
  let S₀ : ℝ := ∑' k : ℕ, ((k + 1 : ℝ) ^ (- (5 / 8 : ℝ))) ^ 2
  have hS₀ : 0 < S₀ := by linarith [one_le_slowMemRawNormSq]
  have heq : (fun q : ℕ ↦ (slowMemFilter q) ^ 2) =
      fun q : ℕ ↦ ((q + 1 : ℝ) ^ (- (5 / 8 : ℝ))) ^ 2 / S₀ := by
    ext q; rw [slowMemFilter_def, div_pow, Real.sq_sqrt hS₀.le]
  rw [heq, tsum_div_const, div_self hS₀.ne']

/-- Polynomial lag-$h$ autocovariance lower bound $\gamma_a(h) \ge c_\gamma (h + 1)^{-1/4}$ for
`slowMemFilter`. -/
theorem slowMemFilter_autocov_ge :
    ∃ c_γ > 0, ∀ h : ℕ, c_γ * (h + 1 : ℝ) ^ (- (1 / 4 : ℝ)) ≤
      linearFilterAutocov slowMemFilter h := by
  let S₀ : ℝ := ∑' k : ℕ, ((k + 1 : ℝ) ^ (- (5 / 8 : ℝ))) ^ 2
  have hS : 0 < S₀ := by linarith [one_le_slowMemRawNormSq]
  refine ⟨1 / (16 * S₀), by positivity, fun h ↦ ?_⟩
  have hh_pos : (0 : ℝ) < (h + 1 : ℝ) := by positivity
  have h_le_tsum := (summable_mul_shift summable_sq_slowMemFilter h).sum_le_tsum
    (Finset.Icc h (2 * h)) (fun q _ ↦
      mul_nonneg (slowMemFilter_nonneg q) (slowMemFilter_nonneg (q + h)))
  have h_term (q : ℕ) (hq : q ∈ Finset.Icc h (2 * h)) :
      ((1 / 16 : ℝ) / S₀) * (h + 1 : ℝ) ^ (- (5 / 4 : ℝ)) ≤
        slowMemFilter q * slowMemFilter (q + h) := by
    rw [Finset.mem_Icc] at hq
    have hr1 : (4 * (h + 1 : ℝ)) ^ (- (5 / 8 : ℝ)) ≤ (q + 1 : ℝ) ^ (- (5 / 8 : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos (by positivity)
        (by exact_mod_cast (by omega : q + 1 ≤ 4 * (h + 1))) (by norm_num)
    have hr2 : (4 * (h + 1 : ℝ)) ^ (- (5 / 8 : ℝ)) ≤
        ((q + h : ℕ) + 1 : ℝ) ^ (- (5 / 8 : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos (by positivity)
        (by exact_mod_cast (by omega : q + h + 1 ≤ 4 * (h + 1))) (by norm_num)
    have h4_le : (1 / 16 : ℝ) ≤ (4 : ℝ) ^ (- (5 / 4 : ℝ)) := by
      rw [show (1 / 16 : ℝ) = (4 : ℝ) ^ (- (2 : ℝ)) by norm_num]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
    have hmul : (1 / 16 : ℝ) * (h + 1 : ℝ) ^ (- (5 / 4 : ℝ)) ≤
        (q + 1 : ℝ) ^ (- (5 / 8 : ℝ)) * ((q + h : ℕ) + 1 : ℝ) ^ (- (5 / 8 : ℝ)) := by
      calc (1 / 16 : ℝ) * (h + 1 : ℝ) ^ (- (5 / 4 : ℝ))
          ≤ (4 : ℝ) ^ (- (5 / 4 : ℝ)) * (h + 1 : ℝ) ^ (- (5 / 4 : ℝ)) :=
            mul_le_mul_of_nonneg_right h4_le (by positivity)
        _ = (4 * (h + 1 : ℝ)) ^ (- (5 / 4 : ℝ)) := by
            rw [Real.mul_rpow (by norm_num) hh_pos.le]
        _ = (4 * (h + 1 : ℝ)) ^ (- (5 / 8 : ℝ)) * (4 * (h + 1 : ℝ)) ^ (- (5 / 8 : ℝ)) := by
            rw [← Real.rpow_add (by positivity)]; norm_num
        _ ≤ _ := mul_le_mul hr1 hr2 (by positivity) (by positivity)
    rw [slowMemFilter_def, slowMemFilter_def, div_mul_div_comm, Real.mul_self_sqrt hS.le,
      show ((1 / 16 : ℝ) / S₀) * (h + 1 : ℝ) ^ (- (5 / 4 : ℝ)) =
        ((1 / 16 : ℝ) * (h + 1 : ℝ) ^ (- (5 / 4 : ℝ))) / S₀ by ring]
    exact div_le_div_of_nonneg_right hmul hS.le
  have h_sum_ge : (1 / (16 * S₀)) * (h + 1 : ℝ) ^ (- (1 / 4 : ℝ)) ≤
      ∑ q ∈ Finset.Icc h (2 * h), slowMemFilter q * slowMemFilter (q + h) := by
    calc (1 / (16 * S₀)) * (h + 1 : ℝ) ^ (- (1 / 4 : ℝ))
        = (h + 1 : ℝ) * (((1 / 16 : ℝ) / S₀) * (h + 1 : ℝ) ^ (- (5 / 4 : ℝ))) := by
          have h1 : (h + 1 : ℝ) * (h + 1 : ℝ) ^ (- (5 / 4 : ℝ)) =
              (h + 1 : ℝ) ^ (- (1 / 4 : ℝ)) := by
            nth_rw 1 [← Real.rpow_one (h + 1 : ℝ)]; rw [← Real.rpow_add hh_pos]; norm_num
          rw [← h1]; ring
      _ = ∑ _q ∈ Finset.Icc h (2 * h),
            (((1 / 16 : ℝ) / S₀) * (h + 1 : ℝ) ^ (- (5 / 4 : ℝ))) := by
          rw [Finset.sum_const, Nat.card_Icc, show 2 * h + 1 - h = h + 1 by omega, nsmul_eq_mul]
          push_cast; rfl
      _ ≤ _ := Finset.sum_le_sum h_term
  rw [linearFilterAutocov_def]; exact h_sum_ge.trans h_le_tsum

/-- Toeplitz variance lower bound showing the cross-lag autocovariance sum for `slowMemFilter`
scales at least as $T_n^{-1/2}$ along $T_n = 2^{n+3}$. -/
theorem slowMem_toeplitz_lower :
    ∃ c_lower > 0, ∀ᶠ n : ℕ in Filter.atTop,
      c_lower * (erratum2T n : ℝ) ^ (- (1 / 2 : ℝ)) ≤
        (2 / (erratum2T n : ℝ) ^ 2) * ∑ t : Fin (erratum2T n), ∑ s : Fin (erratum2T n),
          (linearFilterAutocov slowMemFilter (Int.natAbs ((t : ℤ) - (s : ℤ)))) ^ 2 -
          4 / (erratum2T n : ℝ) := by
  obtain ⟨c_γ, hcγ, h_ge⟩ := slowMemFilter_autocov_ge
  let c_lower : ℝ := c_γ ^ 2 / 8
  have hc_pos : 0 < c_lower := by positivity
  have h_large : ∀ᶠ n : ℕ in Filter.atTop,
      4 ≤ c_lower * (erratum2T n : ℝ) ^ (1 / 2 : ℝ) := by
    have h_tend := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp erratum2T_tendsto
    exact (Filter.Tendsto.const_mul_atTop hc_pos h_tend).eventually_ge_atTop 4
  refine ⟨c_lower, hc_pos, h_large.mono fun n hn_large ↦ ?_⟩
  let T : ℕ := erratum2T n
  let H : ℕ := 2 ^ (n + 2)
  let H2 : ℕ := 2 ^ (n + 1)
  have hH_eq : H = 2 * H2 := by dsimp [H, H2]; ring
  have hT_eq : T = 2 * H := by dsimp [T, erratum2T, H]; ring
  have hT_pos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast erratum2T_pos n
  have hH_pos : (0 : ℝ) < (H : ℝ) := by dsimp [H]; positivity
  let φ : Fin H × Fin H ↪ Fin T × Fin T :=
    ⟨fun p ↦ (⟨p.1.1, by omega⟩, ⟨p.1.1 + p.2.1, by omega⟩), fun p₁ p₂ hp ↦ by
      rcases p₁ with ⟨⟨t₁, _⟩, ⟨h₁, _⟩⟩; rcases p₂ with ⟨⟨t₂, _⟩, ⟨h₂, _⟩⟩
      simp only [Prod.mk.injEq, Fin.ext_iff] at hp; ext <;> dsimp <;> omega⟩
  let g (q : Fin T × Fin T) : ℝ :=
    (linearFilterAutocov slowMemFilter (Int.natAbs ((q.1 : ℤ) - (q.2 : ℤ)))) ^ 2
  have h_double : (H : ℝ) * ∑ h ∈ Finset.Ico H2 H, (linearFilterAutocov slowMemFilter h) ^ 2 ≤
      ∑ t : Fin T, ∑ s : Fin T,
        (linearFilterAutocov slowMemFilter (Int.natAbs ((t : ℤ) - (s : ℤ)))) ^ 2 := by
    have h_eq : ∑ p : Fin H × Fin H, g (φ p) =
        (H : ℝ) * ∑ h : Fin H, (linearFilterAutocov slowMemFilter h.1) ^ 2 := by
      rw [Fintype.sum_prod_type]
      have hφ (t h : Fin H) :
          Int.natAbs (((φ (t, h)).1 : ℤ) - ((φ (t, h)).2 : ℤ)) = h.1 := by
        have h1 : ((φ (t, h)).1 : ℤ) = (t.1 : ℤ) := rfl
        have h2 : ((φ (t, h)).2 : ℤ) = (t.1 : ℤ) + (h.1 : ℤ) := rfl
        omega
      simp_rw [g, hφ, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have h_le_prod : ∑ p : Fin H × Fin H, g (φ p) ≤ ∑ q : Fin T × Fin T, g q := by
      rw [← Finset.sum_map Finset.univ φ g]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ ↦ sq_nonneg _
    have h_ico_le : ∑ h ∈ Finset.Ico H2 H, (linearFilterAutocov slowMemFilter h) ^ 2 ≤
        ∑ h : Fin H, (linearFilterAutocov slowMemFilter h.1) ^ 2 := by
      rw [Fin.sum_univ_eq_sum_range (fun h : ℕ ↦ (linearFilterAutocov slowMemFilter h) ^ 2) H]
      exact Finset.sum_le_sum_of_subset_of_nonneg
        (fun _ hh ↦ Finset.mem_range.mpr (Finset.mem_Ico.mp hh).2) fun _ _ _ ↦ sq_nonneg _
    calc (H : ℝ) * ∑ h ∈ Finset.Ico H2 H, (linearFilterAutocov slowMemFilter h) ^ 2
        ≤ (H : ℝ) * ∑ h : Fin H, (linearFilterAutocov slowMemFilter h.1) ^ 2 :=
          mul_le_mul_of_nonneg_left h_ico_le (Nat.cast_nonneg H)
      _ = ∑ p : Fin H × Fin H, g (φ p) := h_eq.symm
      _ ≤ ∑ q : Fin T × Fin T, g q := h_le_prod
      _ = _ := Fintype.sum_prod_type _
  have h_block : c_γ ^ 2 * ((H2 : ℝ) * (T : ℝ) ^ (- (1 / 2 : ℝ))) ≤
      ∑ h ∈ Finset.Ico H2 H, (linearFilterAutocov slowMemFilter h) ^ 2 := by
    have hcard : (Finset.Ico H2 H).card = H2 := by rw [Nat.card_Ico]; omega
    calc c_γ ^ 2 * ((H2 : ℝ) * (T : ℝ) ^ (- (1 / 2 : ℝ)))
        = ∑ _h ∈ Finset.Ico H2 H, c_γ ^ 2 * (T : ℝ) ^ (- (1 / 2 : ℝ)) := by
          rw [Finset.sum_const, hcard, nsmul_eq_mul]; ring
      _ ≤ ∑ h ∈ Finset.Ico H2 H, (linearFilterAutocov slowMemFilter h) ^ 2 := by
          refine Finset.sum_le_sum fun h hh ↦ ?_
          have hh_pos : (0 : ℝ) < (h + 1 : ℝ) := by positivity
          have hh_le : (h + 1 : ℝ) ≤ (T : ℝ) := by
            have := (Finset.mem_Ico.mp hh).2; exact_mod_cast (by omega : h + 1 ≤ T)
          have hr1 : (T : ℝ) ^ (- (1 / 2 : ℝ)) ≤ (h + 1 : ℝ) ^ (- (1 / 2 : ℝ)) :=
            Real.rpow_le_rpow_of_nonpos hh_pos hh_le (by norm_num)
          have hsq := pow_le_pow_left₀ (by positivity) (h_ge h) 2
          rw [mul_pow, ← Real.rpow_natCast ((h + 1 : ℝ) ^ (- (1 / 4 : ℝ))) 2,
            ← Real.rpow_mul hh_pos.le] at hsq
          norm_num at hsq
          exact (mul_le_mul_of_nonneg_left hr1 (sq_nonneg _)).trans hsq
  have hH_real : (H : ℝ) = (T : ℝ) / 2 := by
    have hT' : (T : ℝ) = 2 * (H : ℝ) := by exact_mod_cast hT_eq
    linarith
  have hH2_real : (H2 : ℝ) = (T : ℝ) / 4 := by
    have hH' : (H : ℝ) = 2 * (H2 : ℝ) := by exact_mod_cast hH_eq
    linarith
  have h_final : (c_γ ^ 2 / 4) * (T : ℝ) ^ (- (1 / 2 : ℝ)) ≤
      (2 / (T : ℝ) ^ 2) * ∑ t : Fin T, ∑ s : Fin T,
        (linearFilterAutocov slowMemFilter (Int.natAbs ((t : ℤ) - (s : ℤ)))) ^ 2 := by
    have h_step := (mul_le_mul_of_nonneg_left h_block hH_pos.le).trans h_double
    have h_lhs : (c_γ ^ 2 / 4) * (T : ℝ) ^ (- (1 / 2 : ℝ)) =
        (2 / (T : ℝ) ^ 2) * ((H : ℝ) * (c_γ ^ 2 * ((H2 : ℝ) * (T : ℝ) ^ (- (1 / 2 : ℝ))))) := by
      rw [hH_real, hH2_real]; field_simp [hT_pos.ne']
    rw [h_lhs]
    exact mul_le_mul_of_nonneg_left h_step (by positivity)
  have h_four : 4 / (T : ℝ) ≤ c_lower * (T : ℝ) ^ (- (1 / 2 : ℝ)) := by
    have hT_half : (T : ℝ) ^ (- (1 / 2 : ℝ)) * (T : ℝ) ^ (1 / 2 : ℝ) = 1 := by
      rw [← Real.rpow_add hT_pos]; simp
    have hmul := mul_le_mul_of_nonneg_left hn_large (Real.rpow_nonneg hT_pos.le (- (1 / 2 : ℝ)))
    have h4 : (T : ℝ) ^ (- (1 / 2 : ℝ)) * 4 =
        4 * (T : ℝ) ^ (- (1 / 2 : ℝ)) := by ring
    have h_inv : (T : ℝ) ^ (- (1 / 2 : ℝ)) * (T : ℝ) ^ (- (1 / 2 : ℝ)) = 1 / (T : ℝ) := by
      rw [← Real.rpow_add hT_pos, show (- (1 / 2 : ℝ) + - (1 / 2 : ℝ) : ℝ) = -1 by norm_num,
        Real.rpow_neg_one, one_div]
    calc 4 / (T : ℝ) = 4 * (1 / (T : ℝ)) := by ring
      _ = 4 * ((T : ℝ) ^ (- (1 / 2 : ℝ)) * (T : ℝ) ^ (- (1 / 2 : ℝ))) := by rw [h_inv]
      _ ≤ (c_lower * (T : ℝ) ^ (1 / 2 : ℝ)) *
            ((T : ℝ) ^ (- (1 / 2 : ℝ)) * (T : ℝ) ^ (- (1 / 2 : ℝ))) :=
          mul_le_mul_of_nonneg_right hn_large (by positivity)
      _ = c_lower * ((T : ℝ) ^ (- (1 / 2 : ℝ)) * (T : ℝ) ^ (1 / 2 : ℝ)) *
            (T : ℝ) ^ (- (1 / 2 : ℝ)) := by ring
      _ = c_lower * (T : ℝ) ^ (- (1 / 2 : ℝ)) := by rw [hT_half, mul_one]
  dsimp [c_lower] at h_four ⊢
  linarith

/-! ### Section 2: General Unit-$\ell^2$ Causal Realization, Truncation, and Specialization -/

/-- Genuine $L^2(\mu)$-convergent causal linear process driven by an arbitrary unit-$\ell^2$
filter `a` and `rademacherArray 2`. -/
noncomputable def radCausalProcess (a : ℕ → ℝ) (ha_sum : Summable (fun q ↦ (a q) ^ 2))
    (ha_tsum : ∑' q : ℕ, (a q) ^ 2 = 1) : ℤ → Fin 2 → ((ℤ × Fin 2) → Bool) → ℝ :=
  Classical.choose (exists_causalLinearProcess_of_summable_sq
    (isIidStdInnovation_rademacherArray 2) ha_sum ha_tsum)

/-- `radCausalProcess a` satisfies `IsCausalLinearProcess` under `a`. -/
theorem isCausalLinearProcess_radCausal (a : ℕ → ℝ) (ha_sum : Summable (fun q ↦ (a q) ^ 2))
    (ha_tsum : ∑' q : ℕ, (a q) ^ 2 = 1) :
    IsCausalLinearProcess (rademacherMeasure 2) a (rademacherArray 2)
      (radCausalProcess a ha_sum ha_tsum) :=
  Classical.choose_spec (exists_causalLinearProcess_of_summable_sq
    (isIidStdInnovation_rademacherArray 2) ha_sum ha_tsum)

/-- Genuine $L^2(\mu)$-convergent causal linear process driven by `longMemFilter` and the
i.i.d. Rademacher array `rademacherArray 2`. -/
noncomputable def longMemCausalProcess : ℤ → Fin 2 → ((ℤ × Fin 2) → Bool) → ℝ :=
  radCausalProcess longMemFilter summable_sq_longMemFilter tsum_sq_longMemFilter

/-- Definitional unfolding of `longMemCausalProcess`. -/
theorem longMemCausalProcess_def :
    longMemCausalProcess =
      radCausalProcess longMemFilter summable_sq_longMemFilter tsum_sq_longMemFilter := by rfl

/-- `longMemCausalProcess` satisfies `IsCausalLinearProcess` under `longMemFilter`. -/
theorem isCausalLinearProcess_longMem :
    IsCausalLinearProcess (rademacherMeasure 2) longMemFilter (rademacherArray 2)
      longMemCausalProcess :=
  isCausalLinearProcess_radCausal longMemFilter summable_sq_longMemFilter tsum_sq_longMemFilter

/-- Genuine $L^2(\mu)$-convergent causal linear process driven by `slowMemFilter` and the
i.i.d. Rademacher array `rademacherArray 2`. -/
noncomputable def slowMemCausalProcess : ℤ → Fin 2 → ((ℤ × Fin 2) → Bool) → ℝ :=
  radCausalProcess slowMemFilter summable_sq_slowMemFilter tsum_sq_slowMemFilter

/-- Definitional unfolding of `slowMemCausalProcess`. -/
theorem slowMemCausalProcess_def :
    slowMemCausalProcess =
      radCausalProcess slowMemFilter summable_sq_slowMemFilter tsum_sq_slowMemFilter := by rfl

/-- `slowMemCausalProcess` satisfies `IsCausalLinearProcess` under `slowMemFilter`. -/
theorem isCausalLinearProcess_slowMem :
    IsCausalLinearProcess (rademacherMeasure 2) slowMemFilter (rademacherArray 2)
      slowMemCausalProcess :=
  isCausalLinearProcess_radCausal slowMemFilter summable_sq_slowMemFilter tsum_sq_slowMemFilter

/-- Re-indexed causal filter coefficient $a_{t - u}$ supported on $0 \le t - u < N$. -/
def radCoeff (a : ℕ → ℝ) (N : ℕ) (t u : ℤ) : ℝ :=
  if 0 ≤ t - u ∧ t - u < (N : ℤ) then a (t - u).toNat else 0

/-- Definitional unfolding of `radCoeff`. -/
theorem radCoeff_def (a : ℕ → ℝ) (N : ℕ) (t u : ℤ) :
    radCoeff a N t u = if 0 ≤ t - u ∧ t - u < (N : ℤ) then a (t - u).toNat else 0 := by rfl

/-- Sum-reindexing identity expressing truncated causal sums over `Finset.Icc (-N) T`. -/
theorem sum_radCoeff_mul_eq {T N : ℕ} (a : ℕ → ℝ) (t : Fin T) (g : ℤ → ℝ) :
    ∑ u ∈ Finset.Icc (-(N : ℤ)) (T : ℤ), radCoeff a N (t : ℤ) u * g u =
      ∑ q ∈ Finset.range N, a q * g ((t : ℤ) - (q : ℤ)) := by
  let emb : ℕ ↪ ℤ := ⟨fun q ↦ (t : ℤ) - (q : ℤ), fun _ _ h ↦ by dsimp at h; omega⟩
  have hemb (q : ℕ) : emb q = (t : ℤ) - (q : ℤ) := rfl
  have hsub : (Finset.range N).map emb ⊆ Finset.Icc (-(N : ℤ)) (T : ℤ) := fun u hu ↦ by
    rcases Finset.mem_map.mp hu with ⟨q, hq, rfl⟩
    rw [Finset.mem_range] at hq; rw [Finset.mem_Icc, hemb]; omega
  rw [← Finset.sum_subset hsub, Finset.sum_map]
  · refine Finset.sum_congr rfl fun q hq ↦ ?_
    rw [Finset.mem_range] at hq; rw [hemb]; dsimp [radCoeff]
    rw [ite_eq_left_iff.mpr (fun hc ↦ absurd (by omega : 0 ≤ (t : ℤ) - ((t : ℤ) - (q : ℤ)) ∧
        (t : ℤ) - ((t : ℤ) - (q : ℤ)) < (N : ℤ)) hc),
      show ((t : ℤ) - ((t : ℤ) - (q : ℤ))).toNat = q by omega]
  · intro u _ hnot; dsimp [radCoeff]; split_ifs with hc
    · exact absurd (Finset.mem_map.mpr ⟨((t : ℤ) - u).toNat, Finset.mem_range.mpr (by omega),
        by rw [hemb]; omega⟩) hnot
    · simp

/-- Symmetric two-time coefficient sum identity over `Finset.Icc (-N) T`. -/
theorem sum_radCoeff_symm_eq {T N : ℕ} (a : ℕ → ℝ) (t s : Fin T) (F : ℝ → ℝ → ℝ)
    (hF0l : ∀ y, F 0 y = 0) (hF0r : ∀ x, F x 0 = 0) (hFsymm : ∀ x y, F x y = F y x) :
    ∑ u ∈ Finset.Icc (-(N : ℤ)) (T : ℤ), F (radCoeff a N (t : ℤ) u) (radCoeff a N (s : ℤ) u) =
      ∑ q ∈ Finset.range (N - Int.natAbs ((t : ℤ) - (s : ℤ))),
        F (a q) (a (q + Int.natAbs ((t : ℤ) - (s : ℤ)))) := by
  let h : ℕ := Int.natAbs ((t : ℤ) - (s : ℤ))
  let m : ℤ := min (t : ℤ) (s : ℤ)
  let emb : ℕ ↪ ℤ := ⟨fun q ↦ m - (q : ℤ), fun _ _ hq ↦ by dsimp at hq; omega⟩
  have hemb (q : ℕ) : emb q = m - (q : ℤ) := rfl
  have hsub : (Finset.range (N - h)).map emb ⊆ Finset.Icc (-(N : ℤ)) (T : ℤ) := fun u hu ↦ by
    rcases Finset.mem_map.mp hu with ⟨q, hq, rfl⟩
    rw [Finset.mem_range] at hq; rw [Finset.mem_Icc, hemb]; dsimp [m, h] at hq ⊢; omega
  rw [← Finset.sum_subset hsub, Finset.sum_map]
  · refine Finset.sum_congr rfl fun q hq ↦ ?_
    rw [Finset.mem_range] at hq; rw [hemb]; dsimp [radCoeff]
    by_cases hts : (t : ℤ) ≤ (s : ℤ)
    · have hm : m = (t : ℤ) := min_eq_left hts
      rw [ite_eq_left_iff.mpr (fun hc ↦ absurd (by dsimp [h] at *; omega) hc),
        ite_eq_left_iff.mpr (fun hc ↦ absurd (by dsimp [h] at *; omega) hc),
        show ((t : ℤ) - (m - (q : ℤ))).toNat = q by omega,
        show ((s : ℤ) - (m - (q : ℤ))).toNat = q + h by dsimp [h]; omega]
    · push Not at hts; have hm : m = (s : ℤ) := min_eq_right hts.le
      rw [ite_eq_left_iff.mpr (fun hc ↦ absurd (by dsimp [h] at *; omega) hc),
        ite_eq_left_iff.mpr (fun hc ↦ absurd (by dsimp [h] at *; omega) hc),
        show ((t : ℤ) - (m - (q : ℤ))).toNat = q + h by dsimp [h]; omega,
        show ((s : ℤ) - (m - (q : ℤ))).toNat = q by omega, hFsymm]
  · intro u _ hnot; dsimp [radCoeff]; split_ifs with hct hcs
    · exact absurd (Finset.mem_map.mpr
        ⟨(m - u).toNat, Finset.mem_range.mpr (by dsimp [m, h]; omega),
          by rw [hemb]; dsimp [m]; omega⟩) hnot
    · exact hF0r _
    · exact hF0l _
    · exact hF0l _

/-- Off-diagonal quadratic chaos identity $2 \sum_{|A|=2} \prod_{x \in A} g_x = (\sum g_x)^2 -
\sum g_x^2$. -/
theorem two_mul_sum_powerset_card_two_eq (s : Finset ℤ) (g : ℤ → ℝ) :
    2 * ∑ A ∈ s.powerset.filter (·.card = 2), ∏ x ∈ A, g x =
      (∑ x ∈ s, g x) ^ 2 - ∑ x ∈ s, (g x) ^ 2 := by
  induction s using Finset.induction_on with
  | empty => simp [Finset.powerset_empty, Finset.filter_singleton]
  | @insert a s ha ih =>
    let P := (insert a s).powerset.filter (·.card = 2)
    rw [← Finset.sum_filter_add_sum_filter_not P (fun A ↦ a ∉ A)]
    have h0 : P.filter (fun A ↦ a ∉ A) = s.powerset.filter (·.card = 2) := by
      ext A; simp only [P, Finset.mem_filter, Finset.mem_powerset]
      exact ⟨fun ⟨⟨hsub, hc⟩, hna⟩ ↦ ⟨fun x hx ↦
          (Finset.mem_insert.mp (hsub hx)).resolve_left (fun hxa ↦ hna (hxa ▸ hx)), hc⟩,
        fun ⟨hsub, hc⟩ ↦ ⟨⟨hsub.trans (Finset.subset_insert a s), hc⟩, fun haA ↦ ha (hsub haA)⟩⟩
    have h1 : P.filter (fun A ↦ ¬ a ∉ A) = s.image (fun b ↦ ({a, b} : Finset ℤ)) := by
      ext A; simp only [P, Finset.mem_filter, Finset.mem_powerset, not_not, Finset.mem_image]
      refine ⟨fun ⟨⟨hsub, hc⟩, haA⟩ ↦ ?_, fun ⟨b, hbs, hA⟩ ↦ by
        subst hA
        exact ⟨⟨Finset.insert_subset_iff.mpr ⟨Finset.mem_insert_self a s,
          Finset.singleton_subset_iff.mpr (Finset.mem_insert_of_mem hbs)⟩,
          Finset.card_pair (fun h ↦ ha (h ▸ hbs))⟩, Finset.mem_insert_self a {b}⟩⟩
      obtain ⟨b, hb⟩ := Finset.card_eq_one.mp
        (by have := Finset.card_erase_add_one haA; omega : (A.erase a).card = 1)
      have hba : b ∈ A.erase a := hb ▸ Finset.mem_singleton_self b
      exact ⟨b, (Finset.mem_insert.mp (hsub (Finset.mem_of_mem_erase hba))).resolve_left
        (Finset.ne_of_mem_erase hba), by rw [← Finset.insert_erase haA, hb]⟩
    have hinj : Set.InjOn (fun b ↦ ({a, b} : Finset ℤ)) s := fun b₁ hb₁ b₂ _ heq ↦ by
      dsimp only at heq
      have hmem : b₁ ∈ ({a, b₂} : Finset ℤ) := by rw [← heq]; simp
      exact Finset.mem_singleton.mp
        ((Finset.mem_insert.mp hmem).resolve_left (fun h ↦ ha (h ▸ hb₁)))
    rw [h0, h1, Finset.sum_image hinj, show ∑ b ∈ s, ∏ x ∈ ({a, b} : Finset ℤ), g x =
        g a * ∑ b ∈ s, g b by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun b hb ↦ Finset.prod_pair (fun h ↦ ha (h ▸ hb)),
      mul_add, ih, Finset.sum_insert ha, Finset.sum_insert ha]
    ring

/-- Independence along the coordinate-$0$ Rademacher time slice. -/
theorem longMem_z_indep :
    ProbabilityTheory.iIndepFun (fun u : ℤ ↦ rademacherArray 2 u 0) (rademacherMeasure 2) :=
  (isIidStdInnovation_rademacherArray 2).indep.precomp (g := fun u : ℤ ↦ (u, (0 : Fin 2)))
    fun _ _ h ↦ (Prod.mk.inj h).1

/-- Measurability of the coordinate-$0$ Rademacher variable at time `u`. -/
theorem longMem_z_meas (u : ℤ) : Measurable (fun ω ↦ rademacherArray 2 u 0 ω) := by
  simp_rw [rademacherArray_def]
  exact (Measurable.of_discrete : Measurable rademacherVal).comp
    (measurable_pi_apply (u, (0 : Fin 2)))

/-- Order-$N$ causal partial sum of filter `a` driven by `rademacherArray 2`. -/
noncomputable def radS (a : ℕ → ℝ) (N : ℕ) (t : ℤ) (ω : (ℤ × Fin 2) → Bool) : ℝ :=
  ∑ q ∈ Finset.range N, a q * rademacherArray 2 (t - (q : ℤ)) 0 ω

/-- Definitional unfolding of `radS`. -/
theorem radS_def (a : ℕ → ℝ) (N : ℕ) (t : ℤ) (ω : (ℤ × Fin 2) → Bool) :
    radS a N t ω = ∑ q ∈ Finset.range N, a q * rademacherArray 2 (t - (q : ℤ)) 0 ω := by rfl

/-- Sample average of squared order-$N$ partial sums `radS`. -/
noncomputable def radWSeq (a : ℕ → ℝ) (T N : ℕ) (ω : (ℤ × Fin 2) → Bool) : ℝ :=
  (1 / (T : ℝ)) * ∑ t : Fin T, (radS a N (t : ℤ) ω) ^ 2

/-- Definitional unfolding of `radWSeq`. -/
theorem radWSeq_def (a : ℕ → ℝ) (T N : ℕ) (ω : (ℤ × Fin 2) → Bool) :
    radWSeq a T N ω = (1 / (T : ℝ)) * ∑ t : Fin T, (radS a N (t : ℤ) ω) ^ 2 := by rfl

/-- Truncated filter variance $\sum_{q=0}^{N-1} a_q^2$. -/
noncomputable def radMuSeq (a : ℕ → ℝ) (N : ℕ) : ℝ := ∑ q ∈ Finset.range N, (a q) ^ 2

/-- Definitional unfolding of `radMuSeq`. -/
theorem radMuSeq_def (a : ℕ → ℝ) (N : ℕ) :
    radMuSeq a N = ∑ q ∈ Finset.range N, (a q) ^ 2 := by rfl

/-- Truncated lag-$h$ filter autocovariance $\sum_{q=0}^{N-h-1} a_q a_{q+h}$. -/
noncomputable def radGammaPart (a : ℕ → ℝ) (N h : ℕ) : ℝ :=
  ∑ q ∈ Finset.range (N - h), a q * a (q + h)

/-- Definitional unfolding of `radGammaPart`. -/
theorem radGammaPart_def (a : ℕ → ℝ) (N h : ℕ) :
    radGammaPart a N h = ∑ q ∈ Finset.range (N - h), a q * a (q + h) := by rfl

/-- Order-$N$ causal partial sum of `longMemFilter` driven by `rademacherArray 2`. -/
noncomputable def longMemS (N : ℕ) (t : ℤ) (ω : (ℤ × Fin 2) → Bool) : ℝ :=
  radS longMemFilter N t ω

/-- Definitional unfolding of `longMemS`. -/
theorem longMemS_def (N : ℕ) (t : ℤ) (ω : (ℤ × Fin 2) → Bool) :
    longMemS N t ω =
      ∑ q ∈ Finset.range N, longMemFilter q * rademacherArray 2 (t - (q : ℤ)) 0 ω := by rfl

/-- Sample average of squared order-$N$ partial sums `longMemS`. -/
noncomputable def longMemWSeq (T N : ℕ) (ω : (ℤ × Fin 2) → Bool) : ℝ :=
  radWSeq longMemFilter T N ω

/-- Definitional unfolding of `longMemWSeq`. -/
theorem longMemWSeq_def (T N : ℕ) (ω : (ℤ × Fin 2) → Bool) :
    longMemWSeq T N ω = (1 / (T : ℝ)) * ∑ t : Fin T, (longMemS N (t : ℤ) ω) ^ 2 := by rfl

/-- Truncated filter variance $\sum_{q=0}^{N-1} a_q^2$. -/
noncomputable def longMemMuSeq (N : ℕ) : ℝ := radMuSeq longMemFilter N

/-- Definitional unfolding of `longMemMuSeq`. -/
theorem longMemMuSeq_def (N : ℕ) :
    longMemMuSeq N = ∑ q ∈ Finset.range N, (longMemFilter q) ^ 2 := by rfl

/-- Truncated lag-$h$ filter autocovariance $\sum_{q=0}^{N-h-1} a_q a_{q+h}$. -/
noncomputable def longMemGammaPart (N h : ℕ) : ℝ := radGammaPart longMemFilter N h

/-- Definitional unfolding of `longMemGammaPart`. -/
theorem longMemGammaPart_def (N h : ℕ) :
    longMemGammaPart N h =
      ∑ q ∈ Finset.range (N - h), longMemFilter q * longMemFilter (q + h) := by rfl

/-- Order-$N$ partial sums `radS a N t` belong to $L^4(\mu)$. -/
theorem radS_memLp_four (a : ℕ → ℝ) (N : ℕ) (t : ℤ) :
    MemLp (radS a N t) 4 (rademacherMeasure 2) :=
  memLp_finsetSum _ fun q _ ↦
    ((isIidStdInnovation_rademacherArray 2).memLp_four _ 0).const_mul (a q)

/-- Order-$N$ partial sums `longMemS N t` belong to $L^4(\mu)$. -/
theorem longMemS_memLp_four (N : ℕ) (t : ℤ) :
    MemLp (longMemS N t) 4 (rademacherMeasure 2) := radS_memLp_four longMemFilter N t

/-- Bonami $L^4$ tail bound for differences `radS a M t - radS a N t` ($N \le M$). -/
theorem radS_L4_tail_fin {a : ℕ → ℝ} (ha_sum : Summable (fun q ↦ (a q) ^ 2))
    (M N : ℕ) (hNM : N ≤ M) (t : ℤ) :
    ∫ ω, (radS a M t ω - radS a N t ω) ^ 4 ∂rademacherMeasure 2 ≤
      9 * (∑' q : ℕ, (a (q + N)) ^ 2) ^ 2 := by
  let emb : ℕ ↪ ℤ := ⟨fun q ↦ t - (q : ℤ), fun _ _ h ↦ by dsimp at h; omega⟩
  have hemb (q : ℕ) : emb q = t - (q : ℤ) := rfl
  let c : ℤ → ℝ := fun u ↦ a (t - u).toNat
  have hsum (ω : (ℤ × Fin 2) → Bool) :
      radS a M t ω - radS a N t ω =
        ∑ u ∈ (Finset.Ico N M).map emb, c u * rademacherArray 2 u 0 ω := by
    dsimp [radS]; rw [← Finset.sum_range_add_sum_Ico _ hNM, add_sub_cancel_left, Finset.sum_map]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [hemb]; simp [c]
  simp_rw [hsum]
  have hbon := bonami_linear_sum_L4_le longMem_z_indep longMem_z_meas
    (fun u ω ↦ rademacherArray_sq 2 u 0 ω)
    (fun u ↦ (isIidStdInnovation_rademacherArray 2).mean_zero u 0)
    ((Finset.Ico N M).map emb) c
  have hc_sum : ∑ u ∈ (Finset.Ico N M).map emb, (c u) ^ 2 =
      ∑ q ∈ Finset.Ico N M, (a q) ^ 2 := by
    rw [Finset.sum_map]; refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [hemb]; simp [c]
  rw [hc_sum] at hbon
  have hle : ∑ q ∈ Finset.Ico N M, (a q) ^ 2 ≤ ∑' q : ℕ, (a (q + N)) ^ 2 := by
    rw [show Finset.Ico N M = (Finset.range (M - N)).image (fun k : ℕ ↦ k + N) by
        ext q; simp only [Finset.mem_Ico, Finset.mem_image, Finset.mem_range]
        exact ⟨fun ⟨h1, h2⟩ ↦ ⟨q - N, by omega, by omega⟩, fun ⟨k, hk, hk2⟩ ↦ by omega⟩,
      Finset.sum_image (fun _ _ _ _ h ↦ Nat.add_right_cancel h)]
    exact ((summable_nat_add_iff N).mpr ha_sum).sum_le_tsum _ (fun _ _ ↦ sq_nonneg _)
  exact hbon.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hle 2) (by norm_num))

/-- Bonami $L^4$ tail bound for differences `longMemS M t - longMemS N t` ($N \le M$). -/
theorem longMemS_L4_tail_fin (M N : ℕ) (hNM : N ≤ M) (t : ℤ) :
    ∫ ω, (longMemS M t ω - longMemS N t ω) ^ 4 ∂rademacherMeasure 2 ≤
      9 * (∑' q : ℕ, (longMemFilter (q + N)) ^ 2) ^ 2 :=
  radS_L4_tail_fin summable_sq_longMemFilter M N hNM t

/-- $L^4$ tail integrability and bound for `radCausalProcess a t 0 - radS a N t`. -/
theorem radS_L4_diff {a : ℕ → ℝ} (ha_sum : Summable (fun q ↦ (a q) ^ 2))
    (ha_tsum : ∑' q : ℕ, (a q) ^ 2 = 1) (N : ℕ) (t : ℤ) :
    Integrable (fun ω ↦ (radCausalProcess a ha_sum ha_tsum t 0 ω - radS a N t ω) ^ 4)
        (rademacherMeasure 2) ∧
      ∫ ω, (radCausalProcess a ha_sum ha_tsum t 0 ω - radS a N t ω) ^ 4 ∂rademacherMeasure 2 ≤
        9 * (∑' q : ℕ, (a (q + N)) ^ 2) ^ 2 := by
  have hf := isCausalLinearProcess_radCausal a ha_sum ha_tsum
  have ht := (hf.l2_tendsto t 0).comp (tendsto_add_atTop_nat N)
  dsimp only [Function.comp_def] at ht
  have hres := fatou_pow_four_le
    ((hf.memLp_two t 0).aestronglyMeasurable.sub (radS_memLp_four a N t).aestronglyMeasurable)
    (fun k ↦ ((radS_memLp_four a (k + N) t).sub (radS_memLp_four a N t)).aestronglyMeasurable)
    (fun k ↦ (memLp_sq_two_of_memLp_four ((radS_memLp_four a (k + N) t).sub
      (radS_memLp_four a N t))).integrable_sq.congr (Filter.Eventually.of_forall fun _ ↦ by ring))
    (fun k ↦ ((hf.memLp_two t 0).sub ((radS_memLp_four a (k + N) t).mono_exponent
      (by norm_num))).integrable_sq.congr (Filter.Eventually.of_forall fun _ ↦ by dsimp; ring))
    (by simpa [radS, sub_sub_sub_cancel_right] using ht)
    (fun k ↦ radS_L4_tail_fin ha_sum (k + N) N (Nat.le_add_left N k) t)
    tendsto_const_nhds (by positivity)
  exact ⟨(memLp_sq_two_of_memLp_four hres.1).integrable_sq.congr
    (Filter.Eventually.of_forall fun _ ↦ by dsimp; ring), hres.2⟩

/-- $L^4$ tail integrability and bound for `longMemCausalProcess t 0 - longMemS N t`. -/
theorem longMemS_L4_diff (N : ℕ) (t : ℤ) :
    Integrable (fun ω ↦ (longMemCausalProcess t 0 ω - longMemS N t ω) ^ 4)
        (rademacherMeasure 2) ∧
      ∫ ω, (longMemCausalProcess t 0 ω - longMemS N t ω) ^ 4 ∂rademacherMeasure 2 ≤
        9 * (∑' q : ℕ, (longMemFilter (q + N)) ^ 2) ^ 2 :=
  radS_L4_diff summable_sq_longMemFilter tsum_sq_longMemFilter N t

/-- Second moment of the truncated partial sum `radS a N (t : ℤ)`. -/
theorem radS_sq_int (a : ℕ → ℝ) {T : ℕ} (N : ℕ) (t : Fin T) :
    ∫ ω, (radS a N (t : ℤ) ω) ^ 2 ∂rademacherMeasure 2 = radMuSeq a N := by
  let hz := isIidStdInnovation_rademacherArray 2
  let I_N := Finset.Icc (-(N : ℤ)) (T : ℤ)
  have heq (ω : (ℤ × Fin 2) → Bool) :
      radS a N (t : ℤ) ω = ∑ u ∈ I_N, radCoeff a N (t : ℤ) u * rademacherArray 2 u 0 ω :=
    (sum_radCoeff_mul_eq a t (fun u ↦ rademacherArray 2 u 0 ω)).symm
  simp_rw [heq, sq]
  rw [integral_sum_mul_sum_eq I_N (radCoeff a N (t : ℤ)) (radCoeff a N (t : ℤ)) longMem_z_indep
    (fun u _ ↦ (hz.memLp_four u 0).mono_exponent (by norm_num))
    (fun u _ ↦ hz.mean_zero u 0) (fun u _ ↦ hz.sq_mean_one u 0)]
  simpa [radMuSeq, Nat.sub_zero, sq] using
    sum_radCoeff_symm_eq a t t (fun x y ↦ x * y) zero_mul mul_zero mul_comm

/-- Second moment of the truncated partial sum `longMemS N (t : ℤ)`. -/
theorem longMemS_sq_int {T : ℕ} (N : ℕ) (t : Fin T) :
    ∫ ω, (longMemS N (t : ℤ) ω) ^ 2 ∂rademacherMeasure 2 = longMemMuSeq N :=
  radS_sq_int longMemFilter N t

/-- $L^2(\mu)$ convergence of truncated sample second moments `radWSeq a T N` to `W`. -/
theorem rad_W_L2_conv {a : ℕ → ℝ} (ha_sum : Summable (fun q ↦ (a q) ^ 2))
    (ha_tsum : ∑' q : ℕ, (a q) ^ 2 = 1) (T : ℕ) (hT : 0 < T) :
    let μ := rademacherMeasure 2
    let W : ((ℤ × Fin 2) → Bool) → ℝ :=
      fun ω ↦ (1 / (T : ℝ)) * ∑ t : Fin T, (radCausalProcess a ha_sum ha_tsum (t : ℤ) 0 ω) ^ 2
    Filter.Tendsto (fun N ↦ ∫ ω, (W ω - radWSeq a T N ω) ^ 2 ∂μ) Filter.atTop (nhds 0) := by
  intro μ W
  have hT_pos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast hT
  have hz := isIidStdInnovation_rademacherArray 2
  have hf := isCausalLinearProcess_radCausal a ha_sum ha_tsum
  have ht_conv (t : Fin T) : Filter.Tendsto
      (fun N ↦ ∫ ω, ((radCausalProcess a ha_sum ha_tsum (t : ℤ) 0 ω) ^ 2 -
        (radS a N (t : ℤ) ω) ^ 2) ^ 2 ∂μ) Filter.atTop (nhds 0) := by
    let C_t : ℝ := 8 * (∫ ω, (radCausalProcess a ha_sum ha_tsum (t : ℤ) 0 ω) ^ 4 ∂μ + 9)
    have h_tail : Filter.Tendsto (fun N ↦ ∑' q : ℕ, (a (q + N)) ^ 2) Filter.atTop (nhds 0) := by
      have heq (N : ℕ) : ∑' q : ℕ, (a (q + N)) ^ 2 = 1 - ∑ q ∈ Finset.range N, (a q) ^ 2 := by
        linarith [ha_sum.sum_add_tsum_nat_add N, ha_tsum]
      simp_rw [heq]
      simpa [ha_tsum] using (tendsto_const_nhds (x := (1 : ℝ))).sub ha_sum.hasSum.tendsto_sum_nat
    have h_bdd (N : ℕ) : ∫ ω, ((radCausalProcess a ha_sum ha_tsum (t : ℤ) 0 ω) ^ 2 -
          (radS a N (t : ℤ) ω) ^ 2) ^ 2 ∂μ ≤
        Real.sqrt (9 * (∑' q : ℕ, (a (q + N)) ^ 2) ^ 2 * C_t) := by
      have hS4 : ∫ ω, (radS a N (t : ℤ) ω) ^ 4 ∂μ ≤ 9 := by
        simpa [radS, ha_tsum] using radS_L4_tail_fin ha_sum N 0 (Nat.zero_le N) (t : ℤ)
      have hle := integral_sq_sub_sq_sq_le (hf.memLp_two (t : ℤ) 0).aestronglyMeasurable
        ((radS_memLp_four a N (t : ℤ)).aestronglyMeasurable)
        (hf.memLp_sq_two hz (t : ℤ) 0)
        (memLp_sq_two_of_memLp_four (radS_memLp_four a N (t : ℤ)))
        (radS_L4_diff ha_sum ha_tsum N (t : ℤ)).1
      refine hle.trans (Real.sqrt_le_sqrt (mul_le_mul (radS_L4_diff ha_sum ha_tsum N (t : ℤ)).2 ?_
        (by positivity) (by positivity)))
      dsimp [C_t]; linarith
    have h_rhs : Filter.Tendsto
        (fun N ↦ Real.sqrt (9 * (∑' q : ℕ, (a (q + N)) ^ 2) ^ 2 * C_t))
        Filter.atTop (nhds 0) := by
      have h_inner : Filter.Tendsto (fun N ↦ 9 * (∑' q : ℕ, (a (q + N)) ^ 2) ^ 2 * C_t)
          Filter.atTop (nhds 0) := by simpa using ((h_tail.pow 2).const_mul 9).mul_const C_t
      have h_comp := (Real.continuous_sqrt.tendsto 0).comp h_inner
      rw [Real.sqrt_zero] at h_comp
      exact h_comp
    exact squeeze_zero (fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) h_bdd h_rhs
  have hW_L2 : MemLp W 2 μ := hf.memLp_sample_sq_two hz T 0
  have hW_seq_L2 (N : ℕ) : MemLp (radWSeq a T N) 2 μ := by
    have h_eq : radWSeq a T N = fun ω ↦ (1 / (T : ℝ)) * ∑ t : Fin T, (radS a N (t : ℤ) ω) ^ 2 := by
      ext ω; exact radWSeq_def a T N ω
    rw [h_eq]
    exact (memLp_finsetSum (Finset.univ : Finset (Fin T)) fun t _ ↦
      memLp_sq_two_of_memLp_four (radS_memLp_four a N (t : ℤ))).const_mul (1 / (T : ℝ))
  have hW_le (N : ℕ) : ∫ ω, (W ω - radWSeq a T N ω) ^ 2 ∂μ ≤ (1 / (T : ℝ)) * ∑ t : Fin T,
      ∫ ω, ((radCausalProcess a ha_sum ha_tsum (t : ℤ) 0 ω) ^ 2 -
        (radS a N (t : ℤ) ω) ^ 2) ^ 2 ∂μ := by
    have hpt (ω : (ℤ × Fin 2) → Bool) : (W ω - radWSeq a T N ω) ^ 2 ≤ (1 / (T : ℝ)) *
        ∑ t : Fin T, ((radCausalProcess a ha_sum ha_tsum (t : ℤ) 0 ω) ^ 2 -
          (radS a N (t : ℤ) ω) ^ 2) ^ 2 := by
      have hsq := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin T)) (fun _ ↦ (1 : ℝ))
        (fun t ↦ (radCausalProcess a ha_sum ha_tsum (t : ℤ) 0 ω) ^ 2 - (radS a N (t : ℤ) ω) ^ 2)
      simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_one] at hsq
      rw [show W ω - radWSeq a T N ω = (1 / (T : ℝ)) * ∑ t : Fin T,
          ((radCausalProcess a ha_sum ha_tsum (t : ℤ) 0 ω) ^ 2 - (radS a N (t : ℤ) ω) ^ 2) by
        dsimp [W, radWSeq]; rw [← mul_sub, Finset.sum_sub_distrib], mul_pow]
      have hmul := mul_le_mul_of_nonneg_left hsq (by positivity : 0 ≤ (1 / (T : ℝ)) ^ 2)
      rwa [show (1 / (T : ℝ)) ^ 2 * ((T : ℝ) * ∑ t : Fin T, _) =
        (1 / (T : ℝ)) * ∑ t : Fin T, _ by field_simp [hT_pos.ne']] at hmul
    have hW_int : Integrable (fun ω ↦ (W ω - radWSeq a T N ω) ^ 2) μ :=
      (hW_L2.sub (hW_seq_L2 N)).integrable_sq
    have h_term_int (t : Fin T) : Integrable (fun ω ↦
        ((radCausalProcess a ha_sum ha_tsum (t : ℤ) 0 ω) ^ 2 -
          (radS a N (t : ℤ) ω) ^ 2) ^ 2) μ :=
      ((hf.memLp_sq_two hz (t : ℤ) 0).sub
        (memLp_sq_two_of_memLp_four (radS_memLp_four a N (t : ℤ)))).integrable_sq
    have h_rhs_int : Integrable (fun ω ↦ (1 / (T : ℝ)) * ∑ t : Fin T,
        ((radCausalProcess a ha_sum ha_tsum (t : ℤ) 0 ω) ^ 2 -
          (radS a N (t : ℤ) ω) ^ 2) ^ 2) μ :=
      (integrable_finsetSum Finset.univ fun t _ ↦ h_term_int t).const_mul _
    refine (integral_mono hW_int h_rhs_int hpt).trans_eq ?_
    rw [integral_const_mul]; congr 1
    exact integral_finsetSum Finset.univ fun t _ ↦ h_term_int t
  exact squeeze_zero (fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) hW_le
    (by simpa using (tendsto_finsetSum Finset.univ fun t _ ↦ ht_conv t).const_mul (1 / (T : ℝ)))

/-- $L^2(\mu)$ convergence of truncated sample second moments `longMemWSeq T N` to `W`. -/
theorem longMem_W_L2_conv (T : ℕ) (hT : 0 < T) :
    let μ := rademacherMeasure 2
    let W : ((ℤ × Fin 2) → Bool) → ℝ :=
      fun ω ↦ (1 / (T : ℝ)) * ∑ t : Fin T, (longMemCausalProcess (t : ℤ) 0 ω) ^ 2
    Filter.Tendsto (fun N ↦ ∫ ω, (W ω - longMemWSeq T N ω) ^ 2 ∂μ) Filter.atTop (nhds 0) :=
  rad_W_L2_conv summable_sq_longMemFilter tsum_sq_longMemFilter T hT

/-- $L^2(\mu)$ convergence of truncated sample second moments for `slowMemCausalProcess`. -/
theorem slowMem_W_L2_conv (T : ℕ) (hT : 0 < T) :
    let μ := rademacherMeasure 2
    let W : ((ℤ × Fin 2) → Bool) → ℝ :=
      fun ω ↦ (1 / (T : ℝ)) * ∑ t : Fin T, (slowMemCausalProcess (t : ℤ) 0 ω) ^ 2
    Filter.Tendsto (fun N ↦ ∫ ω, (W ω - radWSeq slowMemFilter T N ω) ^ 2 ∂μ)
      Filter.atTop (nhds 0) :=
  rad_W_L2_conv summable_sq_slowMemFilter tsum_sq_slowMemFilter T hT

end Papers.arxiv_2405_07294

end
