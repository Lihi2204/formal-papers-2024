module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mark Goh, "The Overlap Gap Property limits
   limit swapping in the QAOA", arXiv:2404.06087, https://arxiv.org/abs/2404.06087, DOI:
   https://doi.org/10.2478/qic-2025-0018. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Papers.arxiv_2404_06087.Defs

import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Order.LiminfLimsup

/-!
# Appendix A: Embedding Thresholds, Girth Asymptotics, and OGP Non-Monotonicity

This module formalizes the mathematical analysis of Appendix A (`main.tex:578-623`):

1. **Dudek–Frieze–Ruciński–Šileikis embedding threshold (`main.tex:590, 614`)**: for `q ≥ 2`,
   `0 < ε < q - 1`, `C > 0`, and `d(n) = ⌊n^ε⌋`, the threshold quantity
   `C * ((d(n) / n^(q - 1) + log n / d(n))^(1/3) + 1 / n)` converges to `0` as `n → ∞`, and
   constant-average-degree edge counts `⌊λ n / q⌋` eventually satisfy `m ≤ (1 - γ) n d(n) / q`.
2. **Ellis–Linial girth upper bound (`main.tex:608-612`)**: for `q ≥ 2`, `ε > 0`, and
   `d(n) = ⌊n^ε⌋`, the upper bound `2 log n / (log (q - 1) + log (d(n) - 1)) + 2` converges to
   the finite constant `2 / ε + 2`. In particular, `d(n) = ⌊√n⌋` satisfies `d(n) / n → 0` while
   the girth upper bound converges to `6`, clarifying `main.tex:610-612`.
3. **Counterexample to OGP monotonicity (`main.tex:581-583`)**: adding a single frustrated edge
   to the 4-vertex ferromagnetic path `P_4` yields a frustrated 4-cycle `C_4` whose exact global
   optima include two assignments at normalized overlap `1/2`, refuting
   `MonotonicityOfOGPConjecture 4 2 ε μ₁ μ₂` for every `0 < ε < 1`, `0 ≤ μ₁ < 1/2`, `1/2 < μ₂ ≤ 1`.
-/

open Filter Topology TauCeti
open scoped BigOperators

namespace Papers.arxiv_2404_06087

public section

/-! ### Dudek–Frieze–Ruciński–Šileikis threshold and Ellis–Linial girth bound -/

/-- The left-hand side of the Dudek et al. embedding condition (`main.tex:590, 614`):
`C * ((d / n^(q - 1) + log n / d)^(1/3) + 1 / n)`. -/
noncomputable def dudekThreshold (q : ℕ) (C : ℝ) (n d : ℕ) : ℝ :=
  C * (((d : ℝ) / (n : ℝ) ^ (q - 1) + Real.log (n : ℝ) / (d : ℝ)) ^ ((1 : ℝ) / 3) +
    1 / (n : ℝ))

/-- The Ellis–Linial upper bound on maximum girth of a `d`-regular `q`-uniform hypergraph
(`main.tex:608`): `2 log n / (log (q - 1) + log (d - 1)) + 2`. -/
noncomputable def ellisLinialUpper (q : ℕ) (n d : ℕ) : ℝ :=
  2 * Real.log (n : ℝ) / (Real.log ((q : ℝ) - 1) + Real.log ((d : ℝ) - 1)) + 2

private lemma tendsto_rpow_natCast_atTop {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) ^ ε) atTop atTop :=
  (tendsto_rpow_atTop hε).comp tendsto_natCast_atTop_atTop

private lemma tendsto_rpow_neg_natCast_zero {α : ℝ} (hα : 0 < α) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (-α)) atTop (𝓝 0) :=
  (tendsto_rpow_neg_atTop hα).comp tendsto_natCast_atTop_atTop

private lemma tendsto_log_div_rpow_zero {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ ↦ Real.log (n : ℝ) / (n : ℝ) ^ ε) atTop (𝓝 0) := by
  have hhalf : 0 < ε / 2 := half_pos hε
  have hupper : Tendsto (fun n : ℕ ↦ (2 / ε) * (n : ℝ) ^ (-(ε / 2))) atTop (𝓝 0) := by
    simpa using (tendsto_rpow_neg_natCast_zero hhalf).const_mul (2 / ε)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    exact div_nonneg (Real.log_nonneg hn1) (Real.rpow_nonneg (by linarith) _)
  · filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    have hpow_pos : 0 < (n : ℝ) ^ (ε / 2) := Real.rpow_pos_of_pos hn_pos _
    have hlog_le : Real.log ((n : ℝ) ^ (ε / 2)) ≤ (n : ℝ) ^ (ε / 2) :=
      (Real.log_le_sub_one_of_pos hpow_pos).trans (by linarith)
    rw [Real.log_rpow hn_pos] at hlog_le
    have hlog_bound : Real.log (n : ℝ) ≤ (2 / ε) * (n : ℝ) ^ (ε / 2) := by
      have h1 : Real.log (n : ℝ) * (ε / 2) ≤ (n : ℝ) ^ (ε / 2) := by linarith
      have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 2 / ε)
      have hcancel : (2 / ε) * (Real.log (n : ℝ) * (ε / 2)) = Real.log (n : ℝ) := by
        field_simp
      linarith
    have hsplit : (n : ℝ) ^ ε = (n : ℝ) ^ (ε / 2) * (n : ℝ) ^ (ε / 2) := by
      rw [← Real.rpow_add hn_pos]; congr 1; ring
    have hinv : ((n : ℝ) ^ (ε / 2))⁻¹ = (n : ℝ) ^ (-(ε / 2)) :=
      (Real.rpow_neg hn_pos.le (ε / 2)).symm
    calc Real.log (n : ℝ) / (n : ℝ) ^ ε
        ≤ ((2 / ε) * (n : ℝ) ^ (ε / 2)) / ((n : ℝ) ^ (ε / 2) * (n : ℝ) ^ (ε / 2)) := by
          rw [hsplit]
          exact div_le_div_of_nonneg_right hlog_bound (by positivity)
      _ = (2 / ε) * ((n : ℝ) ^ (ε / 2))⁻¹ := by
          field_simp
      _ = (2 / ε) * (n : ℝ) ^ (-(ε / 2)) := by rw [hinv]

/-- **Dudek et al. threshold convergence (`main.tex:590, 614`)**: for `q ≥ 2`, `0 < ε < q - 1`,
and `C > 0`, choosing `d(n) = ⌊n^ε⌋` drives `dudekThreshold q C n (d n) → 0` as `n → ∞`. -/
theorem dudekThreshold_tendsto_zero {q : ℕ} (hq : 2 ≤ q) {ε C : ℝ}
    (hε0 : 0 < ε) (hεq : ε < (q : ℝ) - 1) :
    Tendsto (fun n : ℕ ↦ dudekThreshold q C n (Nat.floor ((n : ℝ) ^ ε))) atTop (𝓝 0) := by
  have h1 : Tendsto (fun n : ℕ ↦ ((Nat.floor ((n : ℝ) ^ ε) : ℕ) : ℝ) / (n : ℝ) ^ (q - 1))
      atTop (𝓝 0) := by
    have hα : 0 < ((q : ℝ) - 1) - ε := by linarith
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (tendsto_rpow_neg_natCast_zero hα) ?_ ?_
    · filter_upwards [Filter.eventually_ge_atTop 1] with n hn
      positivity
    · filter_upwards [Filter.eventually_ge_atTop 1] with n hn
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
      have hfl : ((Nat.floor ((n : ℝ) ^ ε) : ℕ) : ℝ) ≤ (n : ℝ) ^ ε :=
        Nat.floor_le (Real.rpow_nonneg hn_pos.le _)
      have hpow_eq : (n : ℝ) ^ (q - 1) = (n : ℝ) ^ ((q : ℝ) - 1) := by
        rw [← Real.rpow_natCast (n : ℝ) (q - 1), Nat.cast_sub (by omega), Nat.cast_one]
      calc ((Nat.floor ((n : ℝ) ^ ε) : ℕ) : ℝ) / (n : ℝ) ^ (q - 1)
          ≤ (n : ℝ) ^ ε / (n : ℝ) ^ ((q : ℝ) - 1) := by
            rw [← hpow_eq]
            exact div_le_div_of_nonneg_right hfl (by positivity)
        _ = (n : ℝ) ^ (ε - ((q : ℝ) - 1)) := (Real.rpow_sub hn_pos _ _).symm
        _ = (n : ℝ) ^ (-(((q : ℝ) - 1) - ε)) := by congr 1; ring
  have h2 : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ) / ((Nat.floor ((n : ℝ) ^ ε) : ℕ) : ℝ))
      atTop (𝓝 0) := by
    have hupper : Tendsto (fun n : ℕ ↦ 2 * (Real.log (n : ℝ) / (n : ℝ) ^ ε)) atTop (𝓝 0) := by
      simpa using (tendsto_log_div_rpow_zero hε0).const_mul 2
    have hbig : ∀ᶠ n : ℕ in atTop, (2 : ℝ) ≤ (n : ℝ) ^ ε :=
      (tendsto_rpow_natCast_atTop hε0).eventually (Filter.eventually_ge_atTop 2)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ ?_
    · filter_upwards [Filter.eventually_ge_atTop 1] with n hn
      have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
      exact div_nonneg (Real.log_nonneg hn1) (Nat.cast_nonneg _)
    · filter_upwards [hbig, Filter.eventually_ge_atTop 1] with n h2le hn
      have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
      have hfl_gt : (n : ℝ) ^ ε / 2 ≤ ((Nat.floor ((n : ℝ) ^ ε) : ℕ) : ℝ) := by
        have hlt := Nat.lt_floor_add_one ((n : ℝ) ^ ε)
        linarith
      have hfl_pos : 0 < ((Nat.floor ((n : ℝ) ^ ε) : ℕ) : ℝ) := by linarith
      calc Real.log (n : ℝ) / ((Nat.floor ((n : ℝ) ^ ε) : ℕ) : ℝ)
          ≤ Real.log (n : ℝ) / ((n : ℝ) ^ ε / 2) :=
            div_le_div_of_nonneg_left (Real.log_nonneg hn1) (by linarith) hfl_gt
        _ = 2 * (Real.log (n : ℝ) / (n : ℝ) ^ ε) := by ring
  have hsum : Tendsto
      (fun n : ℕ ↦ ((Nat.floor ((n : ℝ) ^ ε) : ℕ) : ℝ) / (n : ℝ) ^ (q - 1) +
        Real.log (n : ℝ) / ((Nat.floor ((n : ℝ) ^ ε) : ℕ) : ℝ))
      atTop (𝓝 0) := by
    simpa using h1.add h2
  have hcube : Tendsto
      (fun n : ℕ ↦ (((Nat.floor ((n : ℝ) ^ ε) : ℕ) : ℝ) / (n : ℝ) ^ (q - 1) +
        Real.log (n : ℝ) / ((Nat.floor ((n : ℝ) ^ ε) : ℕ) : ℝ)) ^ ((1 : ℝ) / 3))
      atTop (𝓝 0) := by
    have hcont : Continuous (fun x : ℝ ↦ x ^ ((1 : ℝ) / 3)) :=
      Real.continuous_rpow_const (by norm_num)
    have h0 : (0 : ℝ) ^ ((1 : ℝ) / 3) = 0 := Real.zero_rpow (by norm_num)
    simpa [h0, Function.comp_def] using (hcont.tendsto 0).comp hsum
  have hinv : Tendsto (fun n : ℕ ↦ 1 / (n : ℝ)) atTop (𝓝 0) := by
    simpa [one_div, Function.comp_def] using
      tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have htot := (hcube.add hinv).const_mul C
  simpa [dudekThreshold] using htot

/-- For any `q ≥ 2`, `λ > 0`, `ε > 0`, and `γ < 1`, constant-average-degree edge counts
`⌊λ n / q⌋` eventually satisfy the Dudek edge-budget inequality `m ≤ (1 - γ) n d(n) / q` for
`d(n) = ⌊n^ε⌋` (`main.tex:619-622`). -/
theorem eventually_sparse_edges_le_dudek_budget {q : ℕ} (hq : 2 ≤ q) {lam ε γ : ℝ}
    (hlam : 0 < lam) (hε : 0 < ε) (hγ : γ < 1) :
    ∀ᶠ n : ℕ in atTop,
      ((Nat.floor (lam * (n : ℝ) / (q : ℝ)) : ℕ) : ℝ) ≤
        (1 - γ) * (n : ℝ) * ((Nat.floor ((n : ℝ) ^ ε) : ℕ) : ℝ) / (q : ℝ) := by
  have h1γ : 0 < 1 - γ := by linarith
  have hbig : ∀ᶠ n : ℕ in atTop, 2 * lam / (1 - γ) + 2 ≤ (n : ℝ) ^ ε :=
    (tendsto_rpow_natCast_atTop hε).eventually (Filter.eventually_ge_atTop _)
  filter_upwards [hbig, Filter.eventually_ge_atTop 1] with n hbn hn
  have hfl_m : ((Nat.floor (lam * (n : ℝ) / (q : ℝ)) : ℕ) : ℝ) ≤ lam * (n : ℝ) / (q : ℝ) :=
    Nat.floor_le (by positivity)
  have hfl_d : lam / (1 - γ) ≤ ((Nat.floor ((n : ℝ) ^ ε) : ℕ) : ℝ) := by
    have hlt := Nat.lt_floor_add_one ((n : ℝ) ^ ε)
    have hpos : 0 ≤ lam / (1 - γ) := by positivity
    have h2 : 2 * lam / (1 - γ) = 2 * (lam / (1 - γ)) := by ring
    linarith
  have hmul : lam ≤ (1 - γ) * ((Nat.floor ((n : ℝ) ^ ε) : ℕ) : ℝ) := by
    have := mul_le_mul_of_nonneg_left hfl_d h1γ.le
    rwa [mul_div_cancel₀ _ h1γ.ne'] at this
  have hqpos : (0 : ℝ) < q := Nat.cast_pos.mpr (by omega)
  calc ((Nat.floor (lam * (n : ℝ) / (q : ℝ)) : ℕ) : ℝ)
      ≤ lam * (n : ℝ) / (q : ℝ) := hfl_m
    _ ≤ ((1 - γ) * ((Nat.floor ((n : ℝ) ^ ε) : ℕ) : ℝ)) * (n : ℝ) / (q : ℝ) := by
        apply div_le_div_of_nonneg_right _ hqpos.le
        exact mul_le_mul_of_nonneg_right hmul (Nat.cast_nonneg n)
    _ = (1 - γ) * (n : ℝ) * ((Nat.floor ((n : ℝ) ^ ε) : ℕ) : ℝ) / (q : ℝ) := by ring

/-- **Ellis–Linial girth upper bound limit (`main.tex:608-612`)**: for `q ≥ 2`, `ε > 0`, and
`d(n) = ⌊n^ε⌋`, the upper bound `ellisLinialUpper q n (d n)` converges to the finite constant
`2 / ε + 2` (NOT `∞`). -/
theorem ellisLinialUpper_tendsto_of_rpow {q : ℕ} (_hq : 2 ≤ q) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ ↦ ellisLinialUpper q n (Nat.floor ((n : ℝ) ^ ε)))
      atTop (𝓝 (2 / ε + 2)) := by
  have hlog_atTop : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hinv_log : Tendsto (fun n : ℕ ↦ (Real.log (n : ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hlog_atTop
  have hbig : ∀ᶠ n : ℕ in atTop, (4 : ℝ) ≤ (n : ℝ) ^ ε :=
    (tendsto_rpow_natCast_atTop hε).eventually (Filter.eventually_ge_atTop 4)
  -- Show the normalized denominator `(log (q - 1) + log (d(n) - 1)) / log n → ε`
  have hden : Tendsto
      (fun n : ℕ ↦
        (Real.log ((q : ℝ) - 1) + Real.log (((Nat.floor ((n : ℝ) ^ ε) : ℕ) : ℝ) - 1)) /
          Real.log (n : ℝ))
      atTop (𝓝 ε) := by
    have hlow : Tendsto
        (fun n : ℕ ↦ ε + (Real.log ((q : ℝ) - 1) - Real.log 2) * (Real.log (n : ℝ))⁻¹)
        atTop (𝓝 ε) := by
      simpa using tendsto_const_nhds.add (hinv_log.const_mul (Real.log ((q : ℝ) - 1) - Real.log 2))
    have hhigh : Tendsto
        (fun n : ℕ ↦ ε + Real.log ((q : ℝ) - 1) * (Real.log (n : ℝ))⁻¹)
        atTop (𝓝 ε) := by
      simpa using tendsto_const_nhds.add (hinv_log.const_mul (Real.log ((q : ℝ) - 1)))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hhigh ?_ ?_
    · filter_upwards [hbig, Filter.eventually_ge_atTop 2] with n h4 hn2
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
      have hlogn_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
      have hfl_gt : (n : ℝ) ^ ε / 2 ≤ ((Nat.floor ((n : ℝ) ^ ε) : ℕ) : ℝ) - 1 := by
        have hlt := Nat.lt_floor_add_one ((n : ℝ) ^ ε)
        linarith
      have hlog_ge : ε * Real.log (n : ℝ) - Real.log 2 ≤
          Real.log (((Nat.floor ((n : ℝ) ^ ε) : ℕ) : ℝ) - 1) := by
        have h := Real.log_le_log (by linarith) hfl_gt
        rw [Real.log_div (by linarith) (by norm_num), Real.log_rpow hn_pos] at h
        exact h
      rw [div_eq_mul_inv]
      have hnum : ε * Real.log (n : ℝ) + (Real.log ((q : ℝ) - 1) - Real.log 2) ≤
          Real.log ((q : ℝ) - 1) + Real.log (((Nat.floor ((n : ℝ) ^ ε) : ℕ) : ℝ) - 1) := by
        linarith
      calc ε + (Real.log ((q : ℝ) - 1) - Real.log 2) * (Real.log (n : ℝ))⁻¹
          = (ε * Real.log (n : ℝ) + (Real.log ((q : ℝ) - 1) - Real.log 2)) *
              (Real.log (n : ℝ))⁻¹ := by
            field_simp [hlogn_pos.ne']
        _ ≤ (Real.log ((q : ℝ) - 1) + Real.log (((Nat.floor ((n : ℝ) ^ ε) : ℕ) : ℝ) - 1)) *
              (Real.log (n : ℝ))⁻¹ :=
            mul_le_mul_of_nonneg_right hnum (inv_nonneg.mpr hlogn_pos.le)
    · filter_upwards [hbig, Filter.eventually_ge_atTop 2] with n h4 hn2
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
      have hlogn_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
      have hfl_le : ((Nat.floor ((n : ℝ) ^ ε) : ℕ) : ℝ) - 1 ≤ (n : ℝ) ^ ε := by
        have hle := Nat.floor_le (Real.rpow_nonneg hn_pos.le ε)
        linarith
      have hfl_pos : 0 < ((Nat.floor ((n : ℝ) ^ ε) : ℕ) : ℝ) - 1 := by
        have hlt := Nat.lt_floor_add_one ((n : ℝ) ^ ε)
        linarith
      have hlog_le : Real.log (((Nat.floor ((n : ℝ) ^ ε) : ℕ) : ℝ) - 1) ≤ ε * Real.log (n : ℝ) := by
        have h := Real.log_le_log hfl_pos hfl_le
        rwa [Real.log_rpow hn_pos] at h
      rw [div_eq_mul_inv]
      have hnum : Real.log ((q : ℝ) - 1) + Real.log (((Nat.floor ((n : ℝ) ^ ε) : ℕ) : ℝ) - 1) ≤
          ε * Real.log (n : ℝ) + Real.log ((q : ℝ) - 1) := by linarith
      calc (Real.log ((q : ℝ) - 1) + Real.log (((Nat.floor ((n : ℝ) ^ ε) : ℕ) : ℝ) - 1)) *
            (Real.log (n : ℝ))⁻¹
          ≤ (ε * Real.log (n : ℝ) + Real.log ((q : ℝ) - 1)) * (Real.log (n : ℝ))⁻¹ :=
            mul_le_mul_of_nonneg_right hnum (inv_nonneg.mpr hlogn_pos.le)
        _ = ε + Real.log ((q : ℝ) - 1) * (Real.log (n : ℝ))⁻¹ := by
            field_simp [hlogn_pos.ne']
  have hfrac : Tendsto
      (fun n : ℕ ↦
        2 / ((Real.log ((q : ℝ) - 1) + Real.log (((Nat.floor ((n : ℝ) ^ ε) : ℕ) : ℝ) - 1)) /
          Real.log (n : ℝ)) + 2)
      atTop (𝓝 (2 / ε + 2)) :=
    (tendsto_const_nhds.div hden hε.ne').add tendsto_const_nhds
  refine hfrac.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 2] with n hn2
  have hlogn_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  simp only [ellisLinialUpper]
  field_simp [hlogn_pos.ne']

/-- **Clarification of `main.tex:610-612`**: `d(n) = ⌊√n⌋` satisfies `d(n) / n → 0` (`d ≪ n`), yet
the Ellis–Linial girth upper bound converges to the finite constant `6` (not `∞`). -/
theorem ellisLinialUpper_sqrt_tendsto_six {q : ℕ} (hq : 2 ≤ q) :
    Tendsto (fun n : ℕ ↦ ((Nat.floor (Real.sqrt (n : ℝ)) : ℕ) : ℝ) / (n : ℝ)) atTop (𝓝 0) ∧
    Tendsto (fun n : ℕ ↦ ellisLinialUpper q n (Nat.floor (Real.sqrt (n : ℝ)))) atTop (𝓝 6) := by
  have heq_sqrt : ∀ n : ℕ, Real.sqrt (n : ℝ) = (n : ℝ) ^ ((1 : ℝ) / 2) := fun n ↦
    Real.sqrt_eq_rpow (n : ℝ)
  constructor
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (tendsto_rpow_neg_natCast_zero (by norm_num : (0 : ℝ) < 1 / 2)) ?_ ?_
    · filter_upwards [Filter.eventually_ge_atTop 1] with n hn; positivity
    · filter_upwards [Filter.eventually_ge_atTop 1] with n hn
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
      have hfl : ((Nat.floor (Real.sqrt (n : ℝ)) : ℕ) : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 2) := by
        rw [← heq_sqrt]; exact Nat.floor_le (Real.sqrt_nonneg _)
      calc ((Nat.floor (Real.sqrt (n : ℝ)) : ℕ) : ℝ) / (n : ℝ)
          ≤ (n : ℝ) ^ ((1 : ℝ) / 2) / (n : ℝ) ^ (1 : ℝ) := by
            rw [Real.rpow_one]
            exact div_le_div_of_nonneg_right hfl hn_pos.le
        _ = (n : ℝ) ^ (((1 : ℝ) / 2) - 1) := (Real.rpow_sub hn_pos _ _).symm
        _ = (n : ℝ) ^ (-((1 : ℝ) / 2)) := by congr 1; ring
  · have h := ellisLinialUpper_tendsto_of_rpow hq (ε := (1 : ℝ) / 2) (by norm_num)
    have h6 : (2 : ℝ) / ((1 : ℝ) / 2) + 2 = 6 := by norm_num
    rw [h6] at h
    simpa [heq_sqrt] using h

/-! ### Finite counterexample to `MonotonicityOfOGPConjecture` (`main.tex:581-583`) -/

private def p4Edge01 : Finset (Fin 4) := {0, 1}
private def p4Edge12 : Finset (Fin 4) := {1, 2}
private def p4Edge23 : Finset (Fin 4) := {2, 3}
private def p4Edge03 : Finset (Fin 4) := {0, 3}

private def p4Hypergraph : UniformHypergraph 2 (Fin 4) where
  edges := {p4Edge01, p4Edge12, p4Edge23}
  edge_card := by
    intro e he
    simp only [Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl | rfl <;> decide

private def p4Signed : SignedHypergraph 4 2 where
  graph := p4Hypergraph
  weights := fun e ↦ decide (e ∈ p4Hypergraph.edges)
  weights_off_edges := fun e he ↦ by simp [he]

private def closingEdge : QEdge 4 2 := ⟨p4Edge03, by decide⟩

private def c4Hypergraph : UniformHypergraph 2 (Fin 4) where
  edges := insert closingEdge.1 p4Signed.graph.edges
  edge_card := fun f hf ↦ by
    rcases Finset.mem_insert.mp hf with rfl | hf'
    · exact closingEdge.2
    · exact p4Signed.graph.edge_card f hf'

private def c4Weights : Finset (Fin 4) → Bool :=
  fun f ↦ by classical exact if f = closingEdge.1 then false else p4Signed.weights f

private lemma edge_pair_sat_true (u v : Fin 4) (huv : u ≠ v) (z : SpinString 4) :
    (1 + spinSign true * clauseParity ({u, v} : Finset (Fin 4)) z) / 2 =
      if z u = z v then (1 : ℝ) else 0 := by
  rw [clauseParity_eq_prod, Finset.prod_pair huv]
  cases hu : z u <;> cases hv : z v <;> simp [spinSign_true, spinSign_false]

private lemma edge_pair_sat_false (u v : Fin 4) (huv : u ≠ v) (z : SpinString 4) :
    (1 + spinSign false * clauseParity ({u, v} : Finset (Fin 4)) z) / 2 =
      if z u ≠ z v then (1 : ℝ) else 0 := by
  rw [clauseParity_eq_prod, Finset.prod_pair huv]
  cases hu : z u <;> cases hv : z v <;> simp [spinSign_true, spinSign_false]

private lemma p4_cost_formula (z : SpinString 4) :
    maxQXorsatCost p4Signed.graph p4Signed.weights z =
      (if z 0 = z 1 then (1 : ℝ) else 0) +
      (if z 1 = z 2 then (1 : ℝ) else 0) +
      (if z 2 = z 3 then (1 : ℝ) else 0) := by
  rw [maxQXorsatCost_eq_sum]
  change ∑ e ∈ ({p4Edge01, p4Edge12, p4Edge23} : Finset (Finset (Fin 4))),
      (1 + spinSign (p4Signed.weights e) * clauseParity e z) / 2 = _
  have h12 : p4Edge01 ∉ ({p4Edge12, p4Edge23} : Finset (Finset (Fin 4))) := by decide
  have h23 : p4Edge12 ∉ ({p4Edge23} : Finset (Finset (Fin 4))) := by decide
  rw [Finset.sum_insert h12, Finset.sum_insert h23, Finset.sum_singleton]
  have hw01 : p4Signed.weights p4Edge01 = true := by decide
  have hw12 : p4Signed.weights p4Edge12 = true := by decide
  have hw23 : p4Signed.weights p4Edge23 = true := by decide
  rw [hw01, hw12, hw23]
  simp only [p4Edge01, p4Edge12, p4Edge23, edge_pair_sat_true 0 1 (by decide),
    edge_pair_sat_true 1 2 (by decide), edge_pair_sat_true 2 3 (by decide)]
  ring

private lemma c4_cost_formula (z : SpinString 4) :
    maxQXorsatCost c4Hypergraph c4Weights z =
      (if z 0 ≠ z 3 then (1 : ℝ) else 0) +
      (if z 0 = z 1 then (1 : ℝ) else 0) +
      (if z 1 = z 2 then (1 : ℝ) else 0) +
      (if z 2 = z 3 then (1 : ℝ) else 0) := by
  classical
  rw [maxQXorsatCost_eq_sum]
  have h03 : p4Edge03 ∉ ({p4Edge01, p4Edge12, p4Edge23} : Finset (Finset (Fin 4))) := by decide
  have h12 : p4Edge01 ∉ ({p4Edge12, p4Edge23} : Finset (Finset (Fin 4))) := by decide
  have h23 : p4Edge12 ∉ ({p4Edge23} : Finset (Finset (Fin 4))) := by decide
  change ∑ e ∈ insert p4Edge03 ({p4Edge01, p4Edge12, p4Edge23} : Finset (Finset (Fin 4))),
      (1 + spinSign (c4Weights e) * clauseParity e z) / 2 = _
  rw [Finset.sum_insert h03, Finset.sum_insert h12, Finset.sum_insert h23, Finset.sum_singleton]
  have hw03 : c4Weights p4Edge03 = false := by simp [c4Weights, closingEdge]
  have hw01 : c4Weights p4Edge01 = true := by
    have hne : p4Edge01 ≠ closingEdge.1 := by decide
    simp only [c4Weights, hne, ↓reduceIte]; decide
  have hw12 : c4Weights p4Edge12 = true := by
    have hne : p4Edge12 ≠ closingEdge.1 := by decide
    simp only [c4Weights, hne, ↓reduceIte]; decide
  have hw23 : c4Weights p4Edge23 = true := by
    have hne : p4Edge23 ≠ closingEdge.1 := by decide
    simp only [c4Weights, hne, ↓reduceIte]; decide
  rw [hw03, hw01, hw12, hw23]
  simp only [p4Edge03, p4Edge01, p4Edge12, p4Edge23, edge_pair_sat_false 0 3 (by decide),
    edge_pair_sat_true 0 1 (by decide), edge_pair_sat_true 1 2 (by decide),
    edge_pair_sat_true 2 3 (by decide)]
  ring

private lemma p4_maxObjective :
    maxObjective (maxQXorsatCost p4Signed.graph p4Signed.weights) = 3 := by
  apply le_antisymm
  · obtain ⟨z, hz⟩ := exists_eq_maxObjective (maxQXorsatCost p4Signed.graph p4Signed.weights)
    rw [← hz, p4_cost_formula]
    split_ifs <;> norm_num
  · calc (3 : ℝ) = maxQXorsatCost p4Signed.graph p4Signed.weights (fun _ ↦ true) := by
          rw [p4_cost_formula]; norm_num
      _ ≤ maxObjective (maxQXorsatCost p4Signed.graph p4Signed.weights) :=
          le_maxObjective _ _

private lemma c4_maxObjective :
    maxObjective (maxQXorsatCost c4Hypergraph c4Weights) = 3 := by
  apply le_antisymm
  · obtain ⟨z, hz⟩ := exists_eq_maxObjective (maxQXorsatCost c4Hypergraph c4Weights)
    rw [← hz, c4_cost_formula]
    cases z 0 <;> cases z 1 <;> cases z 2 <;> cases z 3 <;> norm_num
  · calc (3 : ℝ) = maxQXorsatCost c4Hypergraph c4Weights (fun _ ↦ true) := by
          rw [c4_cost_formula]; norm_num
      _ ≤ maxObjective (maxQXorsatCost c4Hypergraph c4Weights) :=
          le_maxObjective _ _

/-- **Counterexample to fixed-parameter OGP monotonicity (`main.tex:581-583`)**: for every
`0 < ε < 1`, `0 ≤ μ₁ < 1/2`, and `1/2 < μ₂ ≤ 1`, adding the single antiferromagnetic edge
`{0, 3}` to the 4-vertex ferromagnetic path `P_4` destroys `(ε, μ₁, μ₂)`-OGP, refuting
`MonotonicityOfOGPConjecture 4 2 ε μ₁ μ₂`. -/
theorem not_monotonicityOfOGPConjecture {ε μ₁ μ₂ : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (hμ₁0 : 0 ≤ μ₁) (hμ₁ : μ₁ < 1 / 2) (hμ₂ : 1 / 2 < μ₂) (hμ₂1 : μ₂ ≤ 1) :
    ¬ MonotonicityOfOGPConjecture 4 2 ε μ₁ μ₂ := by
  intro hconj
  rw [monotonicityOfOGPConjecture_iff] at hconj
  have hP4 : HasOverlapGap (maxQXorsatCost p4Signed.graph p4Signed.weights) ε μ₁ μ₂ := by
    rw [hasOverlapGap_iff]
    refine ⟨hε0, hμ₁0, by linarith, hμ₂1, fun z₁ z₂ hz₁ hz₂ ↦ ?_⟩
    rw [isEpsOptimal_iff, p4_maxObjective] at hz₁ hz₂
    have hconst : ∀ z : SpinString 4,
        3 - ε ≤ maxQXorsatCost p4Signed.graph p4Signed.weights z →
        (∀ i : Fin 4, z i = z 0) := by
      intro z hz
      rw [p4_cost_formula] at hz
      have h01 : z 0 = z 1 := by
        by_contra h
        have hle : (if z 0 = z 1 then (1 : ℝ) else 0) + (if z 1 = z 2 then (1 : ℝ) else 0) +
            (if z 2 = z 3 then (1 : ℝ) else 0) ≤ 2 := by
          simp only [h, ↓reduceIte]; split_ifs <;> norm_num
        linarith
      have h12 : z 1 = z 2 := by
        by_contra h
        have hle : (if z 0 = z 1 then (1 : ℝ) else 0) + (if z 1 = z 2 then (1 : ℝ) else 0) +
            (if z 2 = z 3 then (1 : ℝ) else 0) ≤ 2 := by
          simp only [h01, h, ↓reduceIte]; split_ifs <;> norm_num
        linarith
      have h23 : z 2 = z 3 := by
        by_contra h
        have hle : (if z 0 = z 1 then (1 : ℝ) else 0) + (if z 1 = z 2 then (1 : ℝ) else 0) +
            (if z 2 = z 3 then (1 : ℝ) else 0) ≤ 2 := by
          simp only [h01, h12, h, ↓reduceIte]; norm_num
        linarith
      intro i
      fin_cases i
      · rfl
      · exact h01.symm
      · exact (h01.trans h12).symm
      · exact (h01.trans (h12.trans h23)).symm
    have hc₁ := hconst z₁ hz₁
    have hc₂ := hconst z₂ hz₂
    have hov : |normalizedOverlap z₁ z₂| = 1 := by
      rw [normalizedOverlap_eq_div, Fin.sum_univ_four, hc₁ 1, hc₁ 2, hc₁ 3, hc₂ 1, hc₂ 2, hc₂ 3]
      cases z₁ 0 <;> cases z₂ 0 <;> simp [spinSign_true, spinSign_false] <;> norm_num
    exact Or.inr (hov ▸ hμ₂1)
  have hC4 := hconj p4Signed closingEdge false hP4
  have hC4_eq :
      maxQXorsatCost
        (UniformHypergraph.mk (r := 2) (insert closingEdge.1 p4Signed.graph.edges) fun f hf ↦ by
          rcases Finset.mem_insert.mp hf with rfl | hf'
          · exact closingEdge.2
          · exact p4Signed.graph.edge_card f hf')
        (fun f ↦ by classical exact if f = closingEdge.1 then false else p4Signed.weights f) =
      maxQXorsatCost c4Hypergraph c4Weights := by
    ext z
    rw [maxQXorsatCost_eq_sum, maxQXorsatCost_eq_sum]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    have hw : (by classical exact if e = closingEdge.1 then false else p4Signed.weights e) =
        c4Weights e := by
      classical
      by_cases h : e = closingEdge.1 <;> simp [c4Weights, h]
    rw [hw]
  rw [hC4_eq, hasOverlapGap_iff] at hC4
  let z₁ : SpinString 4 := fun _ ↦ true
  let z₂ : SpinString 4 := fun i ↦ decide (i ≠ 3)
  have hz₁ : IsEpsOptimal (maxQXorsatCost c4Hypergraph c4Weights) ε z₁ := by
    rw [isEpsOptimal_iff, c4_maxObjective, c4_cost_formula]
    have hval : (if z₁ 0 ≠ z₁ 3 then (1 : ℝ) else 0) + (if z₁ 0 = z₁ 1 then (1 : ℝ) else 0) +
        (if z₁ 1 = z₁ 2 then (1 : ℝ) else 0) + (if z₁ 2 = z₁ 3 then (1 : ℝ) else 0) = 3 := by
      simp [z₁]; norm_num
    linarith
  have hz₂ : IsEpsOptimal (maxQXorsatCost c4Hypergraph c4Weights) ε z₂ := by
    rw [isEpsOptimal_iff, c4_maxObjective, c4_cost_formula]
    have hval : (if z₂ 0 ≠ z₂ 3 then (1 : ℝ) else 0) + (if z₂ 0 = z₂ 1 then (1 : ℝ) else 0) +
        (if z₂ 1 = z₂ 2 then (1 : ℝ) else 0) + (if z₂ 2 = z₂ 3 then (1 : ℝ) else 0) = 3 := by
      simp [z₂]; norm_num
    linarith
  have hgap := hC4.2.2.2.2 z₁ z₂ hz₁ hz₂
  have hov : |normalizedOverlap z₁ z₂| = 1 / 2 := by
    rw [normalizedOverlap_eq_div, Fin.sum_univ_four]
    have h0 : z₂ 0 = true := by decide
    have h1 : z₂ 1 = true := by decide
    have h2 : z₂ 2 = true := by decide
    have h3 : z₂ 3 = false := by decide
    simp only [z₁, h0, h1, h2, h3, spinSign_true, spinSign_false]
    norm_num
  rw [hov] at hgap
  rcases hgap with hle | hge <;> linarith

end

end Papers.arxiv_2404_06087
