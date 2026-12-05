module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Svyatoslav Gryaznov, Navid Talebanfard,
   "Bounded-Depth Frege Lower Bounds for Random 3-CNFs via Deterministic Restrictions",
   arXiv:2403.02275, https://arxiv.org/abs/2403.02275. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2403_02275.Regularization
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Order.Filter.Defs
public import Mathlib.Topology.Defs.Filter
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Asymptotic Regularization Lemma (`lm:main lemma`)

Specializes `regularization_lemma_quantitative` from `Regularization.lean` to the paper's threshold
sequence `m = n^{1 / (2^k + 1)}`, `d_0 = 1`, `d_i = ⌈m^{2^{i-1}}⌉₊`, and exponent
`ε_k = 1 / 2^{k+1}` (`arXiv:2403.02275`, `new1.tex:347-358, 470-483`):

* `stdThreshold` and `prodD_stdThreshold_le`.
* `tendsto_regularization_budget_ratio_zero`: proves that the normalized total greedy budget
  `(∑_{j=1}^k phaseStepBound s d_j * prodD d (j - 1) + prodD d k) / n → 0` as `n → ∞` for
  `s ≤ K * n^{1 + 1 / 2^{k+1}}`.
* **Regularization Lemma (`lm:main lemma`)**: `regularization_lemma`.
-/

public section

namespace Papers.arxiv_2403_02275

open Filter Finset FormulaAssignment

section AsymptoticRegularization

/-- Standard threshold vector `d_0 = 1`, `d_i = ⌈n^{2^{i-1} / (2^k + 1)}⌉₊` (`new1.tex:349`). -/
@[expose] noncomputable def stdThreshold (k n : ℕ) : ℕ → ℕ
  | 0 => 1
  | i + 1 => Nat.ceil (((n : ℝ) ^ ((1 : ℝ) / ((2 : ℝ) ^ k + 1))) ^ ((2 : ℕ) ^ i))

theorem stdThreshold_zero_n_le_one (k j : ℕ) : stdThreshold k 0 j ≤ 1 := by
  cases j with
  | zero => simp [stdThreshold]
  | succ j' =>
    simp only [stdThreshold, Nat.cast_zero]
    rw [Real.zero_rpow (by positivity), zero_pow (by positivity)]
    simp

theorem stdThreshold_pos (k : ℕ) {n : ℕ} (hn : 1 ≤ n) (j : ℕ) : 1 ≤ stdThreshold k n j := by
  cases j with
  | zero => simp [stdThreshold]
  | succ i =>
    simp only [stdThreshold]
    have hm : (1 : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / ((2 : ℝ) ^ k + 1)) :=
      Real.one_le_rpow (by exact_mod_cast hn) (by positivity)
    have hpow : (1 : ℝ) ≤ ((n : ℝ) ^ ((1 : ℝ) / ((2 : ℝ) ^ k + 1))) ^ ((2 : ℕ) ^ i) :=
      one_le_pow₀ hm
    exact Nat.one_le_iff_ne_zero.2 (by
      intro h0
      have hle : ((n : ℝ) ^ ((1 : ℝ) / ((2 : ℝ) ^ k + 1))) ^ ((2 : ℕ) ^ i) ≤ 0 := by
        exact_mod_cast Nat.ceil_eq_zero.1 h0
      linarith)

/-- Upper bound `prodD (stdThreshold k n) j ≤ 2 ^ j * m ^ (2 ^ j - 1)` for `1 ≤ n`. -/
theorem prodD_stdThreshold_le (k : ℕ) {n : ℕ} (hn : 1 ≤ n) (j : ℕ) :
    (prodD (stdThreshold k n) j : ℝ) ≤
      (2 : ℝ) ^ j * ((n : ℝ) ^ ((1 : ℝ) / ((2 : ℝ) ^ k + 1))) ^ (2 ^ j - 1) := by
  set m := (n : ℝ) ^ ((1 : ℝ) / ((2 : ℝ) ^ k + 1))
  have hm : 1 ≤ m := Real.one_le_rpow (by exact_mod_cast hn) (by positivity)
  induction j with
  | zero => simp
  | succ j ih =>
    have hmp : (1 : ℝ) ≤ m ^ (2 ^ j) := one_le_pow₀ hm
    have hceil : (stdThreshold k n (j + 1) : ℝ) ≤ 2 * m ^ (2 ^ j) := by
      have h1 : (stdThreshold k n (j + 1) : ℝ) < m ^ (2 ^ j) + 1 :=
        Nat.ceil_lt_add_one (by positivity)
      linarith
    have hexp : 2 ^ j - 1 + 2 ^ j = 2 ^ (j + 1) - 1 := by
      have hpos : 1 ≤ 2 ^ j := Nat.one_le_two_pow
      rw [pow_succ]; omega
    simp only [prodD_succ, Nat.cast_mul]
    calc (prodD (stdThreshold k n) j : ℝ) * (stdThreshold k n (j + 1) : ℝ)
        ≤ ((2 : ℝ) ^ j * m ^ (2 ^ j - 1)) * (2 * m ^ (2 ^ j)) :=
          mul_le_mul ih hceil (by positivity) (by positivity)
      _ = (2 : ℝ) ^ (j + 1) * (m ^ (2 ^ j - 1) * m ^ (2 ^ j)) := by rw [pow_succ]; ring
      _ = (2 : ℝ) ^ (j + 1) * m ^ (2 ^ (j + 1) - 1) := by rw [← pow_add, hexp]

/-- Elementary log bound: `Real.log x ≤ x ^ α / α` for `0 < x` and `0 < α`. -/
theorem log_le_rpow_div_pos {x α : ℝ} (hx : 0 < x) (hα : 0 < α) :
    Real.log x ≤ x ^ α / α := by
  have h1 : Real.log (x ^ α) ≤ x ^ α - 1 :=
    Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx α)
  rw [Real.log_rpow hx] at h1
  rw [le_div_iff₀ hα]
  linarith

/-- Key asymptotic lemma: for `1 ≤ k`, `K > 0`, `ε_k = 1 / 2^{k+1}`, the normalized budget
`(∑_{j=1}^k phaseStepBound s (d_j) * prodD d (j-1) + prodD d k) / n → 0` as `n → ∞` whenever
`s = ⌊K * n^{1 + ε_k}⌋₊`. -/
theorem tendsto_regularization_budget_ratio_zero {k : ℕ} (hk : 1 ≤ k) {K : ℝ} (hK : 0 < K) :
    Tendsto (fun n : ℕ =>
      let s := Nat.floor (K * (n : ℝ) ^ (1 + (1 : ℝ) / (2 : ℝ) ^ (k + 1)))
      (((∑ j ∈ Finset.Icc 1 k,
          phaseStepBound s (stdThreshold k n j) * prodD (stdThreshold k n) (j - 1)) +
          prodD (stdThreshold k n) k : ℕ) : ℝ) / (n : ℝ)) atTop (nhds 0) := by
  let ε : ℝ := (1 : ℝ) / (2 : ℝ) ^ (k + 1)
  let δ : ℝ := (1 : ℝ) / ((2 : ℝ) ^ k + 1)
  have hε_pos : 0 < ε := by positivity
  have hδ_pos : 0 < δ := by positivity
  have hγ_pos : 0 < δ - ε := by
    have h2k : (2 : ℝ) ≤ (2 : ℝ) ^ k := by
      have : 2 ≤ 2 ^ k := by
        calc 2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
      exact_mod_cast this
    have hlt : (2 : ℝ) ^ k + 1 < (2 : ℝ) ^ (k + 1) := by rw [pow_succ]; linarith
    exact sub_pos.2 (one_div_lt_one_div_of_lt (by positivity) hlt)
  set γ := δ - ε
  let C₁ : ℝ := ((k : ℝ) + 1) * (2 : ℝ) ^ k
  let C₂ : ℝ := (k : ℝ) * (2 : ℝ) ^ k * K * (|Real.log K| + (1 + ε) * (2 / γ))
  have hbound : ∀ᶠ n : ℕ in atTop,
      (((∑ j ∈ Finset.Icc 1 k,
          phaseStepBound (Nat.floor (K * (n : ℝ) ^ (1 + ε))) (stdThreshold k n j) *
            prodD (stdThreshold k n) (j - 1)) +
          prodD (stdThreshold k n) k : ℕ) : ℝ) / (n : ℝ) ≤
        C₁ * (n : ℝ) ^ (-(2 * δ)) + C₂ * (n : ℝ) ^ (-(γ / 2)) := by
    filter_upwards [eventually_ge_atTop 2] with n hn
    set s := Nat.floor (K * (n : ℝ) ^ (1 + ε))
    set m := (n : ℝ) ^ δ
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
    have hm1 : 1 ≤ m := Real.one_le_rpow hn1 hδ_pos.le
    have hm_pos : 0 < m := by linarith
    have hs_le : (s : ℝ) ≤ K * (n : ℝ) ^ (1 + ε) := Nat.floor_le (by positivity)
    have hprod_div : ∀ j ≤ k, (prodD (stdThreshold k n) j : ℝ) / (n : ℝ) ≤
        (2 : ℝ) ^ k * (n : ℝ) ^ (-(2 * δ)) := by
      intro j hj
      have h1 := prodD_stdThreshold_le k (n := n) (by omega) j
      have h2 : (2 : ℝ) ^ j ≤ (2 : ℝ) ^ k := pow_le_pow_right₀ (by norm_num) hj
      have h3 : m ^ (2 ^ j - 1) ≤ m ^ (2 ^ k - 1) :=
        pow_le_pow_right₀ hm1 (Nat.sub_le_sub_right (Nat.pow_le_pow_right (by norm_num) hj) 1)
      have hmpow : m ^ (2 ^ k - 1) / (n : ℝ) = (n : ℝ) ^ (-(2 * δ)) := by
        rw [← Real.rpow_natCast m (2 ^ k - 1), ← Real.rpow_mul hn_pos.le]
        conv_lhs => arg 2; rw [← Real.rpow_one (n : ℝ)]
        rw [← Real.rpow_sub hn_pos]
        congr 1
        have h2k_pos : 1 ≤ 2 ^ k := Nat.one_le_two_pow
        have hcast : ((2 ^ k - 1 : ℕ) : ℝ) = (2 : ℝ) ^ k - 1 := by
          rw [Nat.cast_sub h2k_pos]; simp
        rw [hcast]
        have hden : (2 : ℝ) ^ k + 1 ≠ 0 := by positivity
        simp only [δ]; field_simp [hden]; ring
      calc (prodD (stdThreshold k n) j : ℝ) / (n : ℝ)
          ≤ ((2 : ℝ) ^ j * m ^ (2 ^ j - 1)) / (n : ℝ) := by gcongr
        _ ≤ ((2 : ℝ) ^ k * m ^ (2 ^ k - 1)) / (n : ℝ) := by gcongr
        _ = (2 : ℝ) ^ k * (m ^ (2 ^ k - 1) / (n : ℝ)) := mul_div_assoc _ _ _
        _ = (2 : ℝ) ^ k * (n : ℝ) ^ (-(2 * δ)) := by rw [hmpow]
    have hterm : ∀ j ∈ Finset.Icc 1 k,
        ((phaseStepBound s (stdThreshold k n j) * prodD (stdThreshold k n) (j - 1) : ℕ) : ℝ) /
          (n : ℝ) ≤
        (2 : ℝ) ^ k * K * (|Real.log K| + (1 + ε) * (2 / γ)) * (n : ℝ) ^ (-(γ / 2)) +
          (2 : ℝ) ^ k * (n : ℝ) ^ (-(2 * δ)) := by
      intro j hj
      obtain ⟨hj1, hjk⟩ := Finset.mem_Icc.1 hj
      by_cases hsd : s ≤ stdThreshold k n j
      · rw [phaseStepBound_eq_zero hsd]
        simp only [zero_mul, Nat.cast_zero, zero_div]
        positivity
      · rw [phaseStepBound_eq_of_lt (by omega : stdThreshold k n j < s)]
        simp only [Nat.cast_mul]
        have hs_pos : (0 : ℝ) < (s : ℝ) := by
          have h1 := stdThreshold_pos k (n := n) (by omega) j
          exact_mod_cast (show 0 < s by omega)
        have hd_ge : m ^ (2 ^ (j - 1)) ≤ (stdThreshold k n j : ℝ) := by
          cases j with
          | zero => omega
          | succ j' => exact Nat.le_ceil _
        have hd_pos : (0 : ℝ) < (stdThreshold k n j : ℝ) := lt_of_lt_of_le (by positivity) hd_ge
        have hfl_le : ((Nat.floor (((s : ℝ) / (stdThreshold k n j : ℝ)) * Real.log (s : ℝ)) +
          1 : ℕ) :
            ℝ) ≤ ((s : ℝ) / (stdThreshold k n j : ℝ)) * Real.log (s : ℝ) + 1 := by
          have hlog_nn : 0 ≤ Real.log (s : ℝ) :=
            Real.log_nonneg (by
              have h1 := stdThreshold_pos k (n := n) (by omega) j
              exact_mod_cast (show 1 ≤ s by omega))
          have hfl := Nat.floor_le (mul_nonneg (div_nonneg hs_pos.le hd_pos.le) hlog_nn)
          push_cast; linarith
        have hratio_le : (prodD (stdThreshold k n) (j - 1) : ℝ) / (stdThreshold k n j : ℝ) ≤
            (2 : ℝ) ^ k / m := by
          have h1 := prodD_stdThreshold_le k (n := n) (by omega) (j - 1)
          have h2 : (2 : ℝ) ^ (j - 1) ≤ (2 : ℝ) ^ k := pow_le_pow_right₀ (by norm_num) (by omega)
          have hpow_eq : m ^ (2 ^ (j - 1)) = m ^ (2 ^ (j - 1) - 1) * m := by
            have hp : 1 ≤ 2 ^ (j - 1) := Nat.one_le_two_pow
            conv_lhs => rw [show 2 ^ (j - 1) = (2 ^ (j - 1) - 1) + 1 by omega, pow_succ]
          calc (prodD (stdThreshold k n) (j - 1) : ℝ) / (stdThreshold k n j : ℝ)
              ≤ ((2 : ℝ) ^ (j - 1) * m ^ (2 ^ (j - 1) - 1)) / (m ^ (2 ^ (j - 1))) :=
                div_le_div₀ (by positivity) h1 (by positivity) hd_ge
            _ = (2 : ℝ) ^ (j - 1) / m := by
                rw [hpow_eq]; field_simp [hm_pos.ne', (pow_pos hm_pos _).ne']
            _ ≤ (2 : ℝ) ^ k / m := by gcongr
        have hlog_le : Real.log (s : ℝ) ≤
          (|Real.log K| + (1 + ε) * (2 / γ)) * (n : ℝ) ^ (γ / 2) := by
          have hlog1 : Real.log (s : ℝ) ≤ Real.log (K * (n : ℝ) ^ (1 + ε)) :=
            Real.log_le_log hs_pos hs_le
          rw [Real.log_mul hK.ne' (Real.rpow_pos_of_pos hn_pos _).ne',
            Real.log_rpow hn_pos] at hlog1
          have hln := log_le_rpow_div_pos hn_pos (show 0 < γ / 2 by linarith)
          have hnr1 : (1 : ℝ) ≤ (n : ℝ) ^ (γ / 2) := Real.one_le_rpow hn1 (by linarith)
          have hKlog : Real.log K ≤ |Real.log K| * (n : ℝ) ^ (γ / 2) :=
            (le_abs_self _).trans (le_mul_of_one_le_right (abs_nonneg _) hnr1)
          have hln' : Real.log (n : ℝ) ≤ (2 / γ) * (n : ℝ) ^ (γ / 2) := by
            have : (n : ℝ) ^ (γ / 2) / (γ / 2) = (2 / γ) * (n : ℝ) ^ (γ / 2) := by
              field_simp [hγ_pos.ne']
            linarith
          have hterm2 : (1 + ε) * Real.log (n : ℝ) ≤ (1 + ε) * (2 / γ) * (n : ℝ) ^ (γ / 2) := by
            have := mul_le_mul_of_nonneg_left hln' (by positivity : (0 : ℝ) ≤ 1 + ε)
            linarith
          linarith
        have hmain_term :
            (((s : ℝ) / (stdThreshold k n j : ℝ)) * Real.log (s : ℝ)) *
              (prodD (stdThreshold k n) (j - 1) : ℝ) / (n : ℝ) ≤
            (2 : ℝ) ^ k * K * (|Real.log K| + (1 + ε) * (2 / γ)) * (n : ℝ) ^ (-(γ / 2)) := by
          have hrw : (((s : ℝ) / (stdThreshold k n j : ℝ)) * Real.log (s : ℝ)) *
              (prodD (stdThreshold k n) (j - 1) : ℝ) / (n : ℝ) =
              ((prodD (stdThreshold k n) (j - 1) : ℝ) / (stdThreshold k n j : ℝ)) *
                ((s : ℝ) * Real.log (s : ℝ) / (n : ℝ)) := by ring
          rw [hrw]
          have hlog_nn : 0 ≤ Real.log (s : ℝ) :=
            Real.log_nonneg (by
              have h1 := stdThreshold_pos k (n := n) (by omega) j
              exact_mod_cast (show 1 ≤ s by omega))
          have h1 : ((prodD (stdThreshold k n) (j - 1) : ℝ) / (stdThreshold k n j : ℝ)) *
              ((s : ℝ) * Real.log (s : ℝ) / (n : ℝ)) ≤
              ((2 : ℝ) ^ k / m) *
                ((K * (n : ℝ) ^ (1 + ε)) * ((|Real.log K| + (1 +
                  ε) * (2 / γ)) * (n : ℝ) ^ (γ / 2)) /
                  (n : ℝ)) := by
            refine mul_le_mul hratio_le ?_ (by positivity) (by positivity)
            exact div_le_div_of_nonneg_right (mul_le_mul hs_le hlog_le hlog_nn (by positivity))
              hn_pos.le
          have hpow_comb : (n : ℝ) ^ (1 + ε) * (n : ℝ) ^ (γ / 2) / (m * (n : ℝ)) =
              (n : ℝ) ^ (-(γ / 2)) := by
            have hm_eq : m * (n : ℝ) = (n : ℝ) ^ (δ + 1) := by
              conv_lhs => arg 2; rw [← Real.rpow_one (n : ℝ)]
              exact (Real.rpow_add hn_pos δ 1).symm
            rw [← Real.rpow_add hn_pos, hm_eq, ← Real.rpow_sub hn_pos]
            congr 1; simp only [γ]; ring
          calc ((prodD (stdThreshold k n) (j - 1) : ℝ) / (stdThreshold k n j : ℝ)) *
                ((s : ℝ) * Real.log (s : ℝ) / (n : ℝ))
              ≤ ((2 : ℝ) ^ k / m) *
                  ((K * (n : ℝ) ^ (1 + ε)) *
                    ((|Real.log K| + (1 + ε) * (2 / γ)) * (n : ℝ) ^ (γ / 2)) / (n : ℝ)) := h1
            _ = (2 : ℝ) ^ k * K * (|Real.log K| + (1 + ε) * (2 / γ)) *
                  ((n : ℝ) ^ (1 + ε) * (n : ℝ) ^ (γ / 2) / (m * (n : ℝ))) := by ring
            _ = (2 : ℝ) ^ k * K * (|Real.log K| + (1 + ε) * (2 / γ)) * (n : ℝ) ^ (-(γ / 2)) := by
                  rw [hpow_comb]
        have hstep1 :
            ((Nat.floor (((s : ℝ) / (stdThreshold k n j : ℝ)) * Real.log (s : ℝ)) + 1 : ℕ) : ℝ) *
              (prodD (stdThreshold k n) (j - 1) : ℝ) / (n : ℝ) ≤
            (((s : ℝ) / (stdThreshold k n j : ℝ)) * Real.log (s : ℝ)) *
              (prodD (stdThreshold k n) (j - 1) : ℝ) / (n : ℝ) +
              (prodD (stdThreshold k n) (j - 1) : ℝ) / (n : ℝ) := by
          have h := div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_right hfl_le
              (by positivity : (0 : ℝ) ≤ prodD (stdThreshold k n) (j - 1)))
            hn_pos.le
          rw [add_mul, one_mul, add_div] at h
          exact h
        linarith [hprod_div (j - 1) (by omega)]
    rw [Nat.cast_add, add_div, Nat.cast_sum, Finset.sum_div]
    have hsum_le : ∑ j ∈ Finset.Icc 1 k,
        ((phaseStepBound s (stdThreshold k n j) * prodD (stdThreshold k n) (j - 1) : ℕ) : ℝ) /
          (n : ℝ) ≤
        (k : ℝ) * ((2 : ℝ) ^ k * K * (|Real.log K| + (1 + ε) * (2 / γ)) * (n : ℝ) ^ (-(γ / 2)) +
          (2 : ℝ) ^ k * (n : ℝ) ^ (-(2 * δ))) := by
      calc ∑ j ∈ Finset.Icc 1 k,
            ((phaseStepBound s (stdThreshold k n j) * prodD (stdThreshold k n) (j - 1) : ℕ) : ℝ) /
              (n : ℝ)
          ≤ ∑ _j ∈ Finset.Icc 1 k,
            ((2 : ℝ) ^ k * K * (|Real.log K| + (1 + ε) * (2 / γ)) * (n : ℝ) ^ (-(γ / 2)) +
              (2 : ℝ) ^ k * (n : ℝ) ^ (-(2 * δ))) := Finset.sum_le_sum hterm
        _ = (k : ℝ) *
            ((2 : ℝ) ^ k * K * (|Real.log K| + (1 + ε) * (2 / γ)) * (n : ℝ) ^ (-(γ / 2)) +
              (2 : ℝ) ^ k * (n : ℝ) ^ (-(2 * δ))) := by
            rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
    have hk_term := hprod_div k le_rfl
    have hcomb : (k : ℝ) *
          ((2 : ℝ) ^ k * K * (|Real.log K| + (1 + ε) * (2 / γ)) * (n : ℝ) ^ (-(γ / 2)) +
            (2 : ℝ) ^ k * (n : ℝ) ^ (-(2 * δ))) +
        (2 : ℝ) ^ k * (n : ℝ) ^ (-(2 * δ)) =
        C₁ * (n : ℝ) ^ (-(2 * δ)) + C₂ * (n : ℝ) ^ (-(γ / 2)) := by
      simp only [C₁, C₂]; ring
    linarith
  have hnonneg : ∀ᶠ n : ℕ in atTop,
      (0 : ℝ) ≤ (((∑ j ∈ Finset.Icc 1 k,
          phaseStepBound (Nat.floor (K * (n : ℝ) ^ (1 + ε))) (stdThreshold k n j) *
            prodD (stdThreshold k n) (j - 1)) +
          prodD (stdThreshold k n) k : ℕ) : ℝ) / (n : ℝ) := by
    filter_upwards with n; positivity
  have htend_rhs : Tendsto (fun n : ℕ => C₁ * (n : ℝ) ^ (-(2 * δ)) + C₂ * (n : ℝ) ^ (-(γ / 2)))
      atTop (nhds 0) := by
    have h1 : Tendsto (fun n : ℕ => (n : ℝ) ^ (-(2 * δ))) atTop (nhds 0) :=
      (tendsto_rpow_neg_atTop (by positivity : (0 : ℝ) < 2 * δ)).comp tendsto_natCast_atTop_atTop
    have h2 : Tendsto (fun n : ℕ => (n : ℝ) ^ (-(γ / 2))) atTop (nhds 0) :=
      (tendsto_rpow_neg_atTop (by positivity : (0 : ℝ) < γ / 2)).comp tendsto_natCast_atTop_atTop
    simpa using ((tendsto_const_nhds (x := C₁)).mul h1).add ((tendsto_const_nhds (x := C₂)).mul h2)
  exact squeeze_zero' hnonneg hbound htend_rhs

/-- **Regularization Lemma (`lm:main lemma`, `new1.tex:347-358`)**:
for any `1 ≤ k`, linear expansion parameters `β > 0`, `c > 0`, `Δ : ℕ`, and constant `K > 0`, for
all sufficiently large `n`, any unsatisfiable `(r, Δ, c)`-boundary-expanding linear system `L` on
`n` variables (`r ≥ β * n`) and any depth-`k` proof `π` with
`proofSubformulaCount π ≤ K * n^{1 + 1 / 2^{k+1}}` admit a variable assignment `ρ` and formula
assignment `σ` such that:
1. the domains of `σ` and `ρ` are disjoint (`Disjoint p.1.vars ρ.dom`);
2. `L|_ρ` is `(r, Δ, c/2)`-weakly expanding (and `L.DoesNotFalsify ρ`);
3. every `(D, α) ∈ σ` is forced to `α` w.r.t. `L|_ρ` with `#D.vars ≤ prodD (stdThreshold k n) k`
   and `#Ext_{L|_ρ}(D.vars) < c * r / 8`;
4. `π|_ρ|_σ` is `d`-regular up to level `k` (`IsLevelDRegular (stdThreshold k n) k`) with width
   `≤ prodD (stdThreshold k n) k < c * r / 8`. -/
theorem regularization_lemma {k : ℕ} (hk : 1 ≤ k) {β c K : ℝ}
    (hβ : 0 < β) (hc : 0 < c) (hK : 0 < K) (Δ : ℕ) :
    ∃ N₀ : ℕ, ∀ (n : ℕ), N₀ ≤ n →
      ∀ {M : Type*} [Fintype M]
        (S : LinearSystem M (Fin n)) {r : ℝ},
        β * (n : ℝ) ≤ r → S.IsBoundaryExpanding r Δ c →
        ¬ S.IsSatisfiable →
        ∀ (π : List (BFormula (Fin n))),
          (proofSubformulaCount π : ℝ) ≤ K * (n : ℝ) ^ (1 + (1 : ℝ) / (2 : ℝ) ^ (k + 1)) →
        ∃ (ρ : VarAssign (Fin n)) (σ : FormulaAssignment (Fin n)),
          2 ≤ r ∧
          3 ≤ prodD (stdThreshold k n) k ∧
          S.DoesNotFalsify ρ ∧
          (S.restrictOnV ρ).IsWeaklyExpanding r Δ (c / 2) ∧
          (∀ p ∈ σ.pairs,
            Disjoint p.1.vars ρ.dom ∧
            #p.1.vars ≤ prodD (stdThreshold k n) k ∧
            (S.restrictOnV ρ).IsForced r p.1 p.2 ∧
            (#((S.restrictOnV ρ).incidenceGraph.extension r p.1.vars) : ℝ) < c * r / 8) ∧
          (∀ C : MFormula (Fin n), Disjoint C.vars ρ.dom →
            #C.vars ≤ prodD (stdThreshold k n) k →
            (#((S.restrictOnV ρ).incidenceGraph.extension r C.vars) : ℝ) < c * r / 8) ∧
          IsLevelDRegular (stdThreshold k n) k (proofMSubformulas π) ρ σ ∧
          ((prodD (stdThreshold k n) k : ℝ) < c * r / 8) ∧
          (∀ D ∈ proofMSubformulas π, D.orDepth ≤ k →
            #(restrict σ (ρ.restrictFormula D)).vars ≤ prodD (stdThreshold k n) D.orDepth) := by
  have htend := tendsto_regularization_budget_ratio_zero hk hK
  let thr : ℝ := (c * β / 8) / ((1 + (Δ : ℝ) / c) / 2 + 1)
  have hthr_pos : 0 < thr := by positivity
  have hev_small := (Metric.tendsto_atTop.1 htend) thr hthr_pos
  obtain ⟨N₁, hN₁⟩ := hev_small
  let N₀ : ℕ := max (max (max N₁ 2) (Nat.ceil (2 / β) + 1)) (3 ^ (2 ^ k + 1))
  refine ⟨N₀, fun n hn M _ S r hr_ge hS hunsat π hsize => ?_⟩
  have hnN₁ : N₁ ≤ n :=
    le_trans (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_left _ _)) hn
  have hn2 : 2 ≤ n :=
    le_trans (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_left _ _)) hn
  have hn3pow : 3 ^ (2 ^ k + 1) ≤ n := le_trans (le_max_right _ _) hn
  have hnβ : (2 : ℝ) / β < (n : ℝ) := by
    have h1 : Nat.ceil (2 / β) + 1 ≤ n :=
      le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn
    have h2 : (2 : ℝ) / β ≤ (Nat.ceil (2 / β) : ℝ) := Nat.le_ceil _
    have h3 : (Nat.ceil (2 / β) : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast h1
    linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hr2 : 2 ≤ r := by
    have h1 : 2 < β * (n : ℝ) := (div_lt_iff₀' hβ).1 hnβ
    linarith
  have hr1 : 1 ≤ r := by linarith
  have h3_le_prod : 3 ≤ prodD (stdThreshold k n) k := by
    have h3_le_m : (3 : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / ((2 : ℝ) ^ k + 1)) := by
      have hcast : ((3 : ℝ) ^ (2 ^ k + 1)) ≤ (n : ℝ) := by exact_mod_cast hn3pow
      have hpow_eq : (3 : ℝ) = ((3 : ℝ) ^ (2 ^ k + 1)) ^ ((1 : ℝ) / ((2 : ℝ) ^ k + 1)) := by
        rw [← Real.rpow_natCast (3 : ℝ) (2 ^ k + 1), ← Real.rpow_mul (by norm_num)]
        have hcast_exp : ((2 ^ k + 1 : ℕ) : ℝ) = (2 : ℝ) ^ k + 1 := by push_cast; rfl
        rw [hcast_exp, mul_one_div_cancel (by positivity), Real.rpow_one]
      rw [hpow_eq]
      exact Real.rpow_le_rpow (by positivity) hcast (by positivity)
    have h3_le_d1 : 3 ≤ stdThreshold k n 1 := by
      change 3 ≤ Nat.ceil (((n : ℝ) ^ ((1 : ℝ) / ((2 : ℝ) ^ k + 1))) ^ ((2 : ℕ) ^ 0))
      rw [pow_zero, pow_one]
      exact Nat.le_ceil _ |> fun h => by exact_mod_cast (h3_le_m.trans h)
    have h1 : stdThreshold k n 1 = prodD (stdThreshold k n) 1 := by simp
    exact h3_le_d1.trans (h1 ▸ prodD_mono (stdThreshold_pos k (by omega)) hk)
  have hcΔ : c ≤ (Δ : ℝ) := by
    have hne : Nonempty M := by
      by_contra hempty
      rw [not_nonempty_iff] at hempty
      exact hunsat ⟨fun _ => false, fun i => IsEmpty.elim hempty i⟩
    obtain ⟨i₀⟩ := hne
    have hbd := hS.2 {i₀} (by simpa using hr1)
    have hle : #(S.incidenceGraph.boundary {i₀}) ≤ Δ := by
      rw [S.incidenceGraph.boundary_singleton]
      exact hS.1 i₀
    have hleR : (#(S.incidenceGraph.boundary {i₀}) : ℝ) ≤ (Δ : ℝ) := by exact_mod_cast hle
    simp only [Finset.card_singleton, Nat.cast_one, mul_one] at hbd
    exact hbd.trans hleR
  set sMax := Nat.floor (K * (n : ℝ) ^ (1 + (1 : ℝ) / (2 : ℝ) ^ (k + 1)))
  set s := #((proofMSubformulas π).filter fun C => C.isConst = false)
  have hs_le_sMax : s ≤ sMax := by
    have h1 : s ≤ proofSubformulaCount π := card_nonconst_proofMSubformulas_le π
    exact Nat.le_floor ((Nat.cast_le.2 h1).trans hsize)
  have hpsb_mono : ∀ d_i, phaseStepBound s d_i ≤ phaseStepBound sMax d_i := by
    intro d_i
    by_cases h1 : s ≤ d_i
    · rw [phaseStepBound_eq_zero h1]; exact Nat.zero_le _
    · rw [phaseStepBound_eq_of_lt (by omega : d_i < s),
        phaseStepBound_eq_of_lt (by omega : d_i < sMax)]
      have hs1 : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast (show 1 ≤ s by omega)
      have hss : (s : ℝ) ≤ (sMax : ℝ) := by exact_mod_cast hs_le_sMax
      have hlog : Real.log (s : ℝ) ≤ Real.log (sMax : ℝ) :=
        Real.log_le_log (by linarith) hss
      have hlog_nn : 0 ≤ Real.log (s : ℝ) := Real.log_nonneg hs1
      have hmul : ((s : ℝ) / (d_i : ℝ)) * Real.log (s : ℝ) ≤
          ((sMax : ℝ) / (d_i : ℝ)) * Real.log (sMax : ℝ) :=
        mul_le_mul (div_le_div_of_nonneg_right hss (by positivity)) hlog hlog_nn (by positivity)
      exact Nat.add_le_add_right (Nat.floor_mono hmul) 1
  have hratio_lt : (((∑ j ∈ Finset.Icc 1 k,
      phaseStepBound sMax (stdThreshold k n j) * prodD (stdThreshold k n) (j - 1)) +
      prodD (stdThreshold k n) k : ℕ) : ℝ) / (n : ℝ) < thr := by
    have hdist := hN₁ n hnN₁
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hdist
    exact hdist
  have hsum_mono : (∑ j ∈ Finset.Icc 1 k,
      phaseStepBound s (stdThreshold k n j) * prodD (stdThreshold k n) (j - 1)) ≤
      ∑ j ∈ Finset.Icc 1 k,
        phaseStepBound sMax (stdThreshold k n j) * prodD (stdThreshold k n) (j - 1) :=
    Finset.sum_le_sum fun j _ => Nat.mul_le_mul_right _ (hpsb_mono _)
  have hcomb_lt : ((1 + (Δ : ℝ) / c) / 2) *
      (((∑ j ∈ Finset.Icc 1 k,
          phaseStepBound s (stdThreshold k n j) * prodD (stdThreshold k n) (j - 1)) +
          prodD (stdThreshold k n) k : ℕ) : ℝ) < c * r / 8 := by
    have h1 : (((∑ j ∈ Finset.Icc 1 k,
        phaseStepBound s (stdThreshold k n j) * prodD (stdThreshold k n) (j - 1)) +
        prodD (stdThreshold k n) k : ℕ) : ℝ) < thr * (n : ℝ) := by
      have hle : (((∑ j ∈ Finset.Icc 1 k,
          phaseStepBound s (stdThreshold k n j) * prodD (stdThreshold k n) (j - 1)) +
          prodD (stdThreshold k n) k : ℕ) : ℝ) ≤
          (((∑ j ∈ Finset.Icc 1 k,
            phaseStepBound sMax (stdThreshold k n j) * prodD (stdThreshold k n) (j - 1)) +
            prodD (stdThreshold k n) k : ℕ) : ℝ) := by
        exact_mod_cast Nat.add_le_add_right hsum_mono _
      exact lt_of_le_of_lt hle ((div_lt_iff₀ hn_pos).1 hratio_lt)
    have h2 : ((1 + (Δ : ℝ) / c) / 2) * (thr * (n : ℝ)) ≤ c * β * (n : ℝ) / 8 := by
      have hden : (0 : ℝ) < (1 + (Δ : ℝ) / c) / 2 + 1 := by positivity
      have hmul : ((1 + (Δ : ℝ) / c) / 2) * thr ≤ c * β / 8 := by
        simp only [thr]
        rw [mul_div_assoc', div_le_iff₀ hden]
        nlinarith
      nlinarith
    have h3 : c * β * (n : ℝ) / 8 ≤ c * r / 8 := by nlinarith
    have hcoeff_pos : (0 : ℝ) < (1 + (Δ : ℝ) / c) / 2 := by positivity
    nlinarith
  have hfact_coeff : (1 : ℝ) ≤ (1 + (Δ : ℝ) / c) / 2 := by
    have : (1 : ℝ) ≤ (Δ : ℝ) / c := (one_le_div hc).2 hcΔ
    linarith
  have hProd_lt : (prodD (stdThreshold k n) k : ℝ) < c * r / 8 := by
    have hle : (prodD (stdThreshold k n) k : ℝ) ≤
        (((∑ j ∈ Finset.Icc 1 k,
          phaseStepBound s (stdThreshold k n j) * prodD (stdThreshold k n) (j - 1)) +
          prodD (stdThreshold k n) k : ℕ) : ℝ) := by
      exact_mod_cast Nat.le_add_left _ _
    nlinarith
  have hBudget : ((1 + (Δ : ℝ) / c) / 2) *
      ((∑ j ∈ Finset.Icc 1 k,
          phaseStepBound s (stdThreshold k n j) * prodD (stdThreshold k n) (j - 1) : ℕ) : ℝ) ≤
      c * r / 4 := by
    have hle : ((∑ j ∈ Finset.Icc 1 k,
        phaseStepBound s (stdThreshold k n j) * prodD (stdThreshold k n) (j - 1) : ℕ) : ℝ) ≤
        (((∑ j ∈ Finset.Icc 1 k,
          phaseStepBound s (stdThreshold k n j) * prodD (stdThreshold k n) (j - 1)) +
          prodD (stdThreshold k n) k : ℕ) : ℝ) := by
      exact_mod_cast Nat.le_add_right _ _
    have := mul_le_mul_of_nonneg_left hle (by positivity : (0 : ℝ) ≤ (1 + (Δ : ℝ) / c) / 2)
    linarith
  obtain ⟨𝒥, ρ, σ, h𝒥, hdom, -, -, hDNF, hSw, hσ, hreg, hvars⟩ :=
    regularization_lemma_quantitative hS hc hr1 hcΔ k (stdThreshold k n) rfl
      (stdThreshold_pos k (by omega)) (proofMSubformulas π)
      (fun _ h => isNormal_of_mem_proofMSubformulas h)
      (fun _ h => subformulas_subset_proofMSubformulas h)
      hBudget (by linarith)
  have hExt_all : ∀ C : MFormula (Fin n), Disjoint C.vars ρ.dom →
      #C.vars ≤ prodD (stdThreshold k n) k →
      (#((S.restrictOnV ρ).incidenceGraph.extension r C.vars) : ℝ) < c * r / 8 := by
    intro C hdisj hCw
    have hleNat : #𝒥 + #C.vars ≤
        (∑ j ∈ Finset.Icc 1 k,
          phaseStepBound s (stdThreshold k n j) * prodD (stdThreshold k n) (j - 1)) +
        prodD (stdThreshold k n) k := Nat.add_le_add h𝒥 hCw
    have hBound_C : ((1 + (Δ : ℝ) / c) / 2) * ((#𝒥 + #C.vars : ℕ) : ℝ) < c * r / 8 :=
      lt_of_le_of_lt (mul_le_mul_of_nonneg_left (by exact_mod_cast hleNat) (by positivity)) hcomb_lt
    exact (card_extension_restrictOnV_le hS hc hr1 hcΔ hdom hdisj (by linarith)).trans_lt hBound_C
  refine ⟨ρ, σ, hr2, h3_le_prod, hDNF, hSw, ?_, hExt_all, hreg, hProd_lt, hvars⟩
  intro p hp
  have hp1 := hσ p hp
  exact ⟨hp1.1, hp1.2.1, hp1.2.2.2.2.1, hExt_all p.1 hp1.1 hp1.2.1⟩

end AsymptoticRegularization

end Papers.arxiv_2403_02275
