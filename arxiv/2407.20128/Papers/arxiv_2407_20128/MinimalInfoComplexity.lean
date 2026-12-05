module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fathima Zarin Faizal, Asuman Ozdaglar,
   Martin J. Wainwright, "Finite-Sample Guarantees for Learning Dynamics in Zero-Sum Polymatrix
   Games", arXiv:2407.20128, https://arxiv.org/abs/2407.20128. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2407_20128.Defs
public import Papers.arxiv_2407_20128.FullInfo
public import Papers.arxiv_2407_20128.MinimalInfoBounds
public import Papers.arxiv_2407_20128.SpectralNorm

import Papers.arxiv_2407_20128.LyapunovBasic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.Linarith

/-!
# Minimal-Information Finite-Sample Complexity Theorems

Formalizes the unconditional finite-sample complexity bounds for the minimal-information
two-timescale dynamics (`IsAlgPartialProcess`, `algPartialStrategyStep`, `tdStep`) from Faizal,
Ozdaglar, and Wainwright (`arXiv:2407.20128`, Sections `\label{SecMinPoly}`, and
`\label{SecMin2P}`):

1. Explicit `ν`-dependent prefactor functions `gTauChoice`, `gAlphaBetaChoice`, `g1Choice`,
   `g2Choice`, `g3Choice`, and two-player variants `twoPlayerGTau`, `twoPlayerG1`, `twoPlayerG2`,
   `twoPlayerG3`, together with their positivity, `(log Amax)^6 ≤ 64 * Amax^3`, and vanishing
   limits as `ν → 0⁺` (`tendsto_g_zero`, `tendsto_twoPlayerG_zero`).
2. Repaired `\label{ThmMinInfoPoly}(a,b)` (`thmMinInfoPoly_const`, `thmMinInfoPoly_invPoly`),
   including the `(max 1 T₁)^(1 + ν)` scaling, `(1 + k₀)^(1 - η)` offset term, and repaired
   `k₀ ≥ (2 η / ((1 - 2 r) β₀))^(1 / (1 - η))` threshold.
3. Repaired two-player specialization `\label{ThmMinInfo}(a,b)` (`thmMinInfo_const`,
   `thmMinInfo_invPoly`).
-/

noncomputable section

open scoped BigOperators MeasureTheory Matrix Matrix.Norms.L2Operator ProbabilityTheory Topology
open Filter Finset MeasureTheory ProbabilityTheory Set

namespace Papers.arxiv_2407_20128

public section

/-! ### 1. Explicit Parameter Choices and `ν → 0⁺` Asymptotics -/

section ParameterChoices

/-- Temperature prefactor $g_\tau(\nu) = (1 - 2 r(\nu)) / 6$ in `\eqref{eqn:tau_c_initPoly}`. -/
def gTauChoice (ν : ℝ) : ℝ := (1 - 2 * rChoice ν) / 6

/-- Timescale separation prefactor $g_{\alpha,\beta}(\nu) = r(\nu)(1 - r(\nu)) / 4$ in
`\eqref{eqn:tau_c_initPoly}`. -/
def gAlphaBetaChoice (ν : ℝ) : ℝ := rChoice ν * (1 - rChoice ν) / 4

/-- Stepsize prefactor $g_1(\nu)$ appearing in `\label{ThmMinInfoPoly}(a,b)`. -/
def g1Choice (ν : ℝ) : ℝ :=
  (1 - 2 * rChoice ν) ^ 7 * (rChoice ν) ^ 2 * (1 - rChoice ν) ^ 2 /
    (3 * 15 * 16 * 6 ^ 6 * 64 * (3 : ℝ) ^ (1 + ν))

/-- Constant-stepsize iteration complexity prefactor $g_2(\nu)$ in `\label{ThmMinInfoPoly}(a)`. -/
def g2Choice (ν : ℝ) : ℝ := (1 - 2 * rChoice ν) * g1Choice ν / 2

/-- Inverse-polynomial complexity prefactor $g_3(\nu)$ in `\label{ThmMinInfoPoly}(b)`. -/
def g3Choice (ν : ℝ) : ℝ := (1 - 2 * rChoice ν) * g1Choice ν

/-- Two-player temperature prefactor `gTauChoice ν / 2` in `\eqref{eqn:tau_c_init_twoP}`. -/
def twoPlayerGTau (ν : ℝ) : ℝ := gTauChoice ν / 2

/-- Two-player stepsize prefactor `g1Choice ν / 2 ^ 8` in `\label{ThmMinInfo}(a,b)`. -/
def twoPlayerG1 (ν : ℝ) : ℝ := g1Choice ν / 2 ^ 8

/-- Two-player constant-stepsize complexity prefactor `g2Choice ν / 2 ^ 8`. -/
def twoPlayerG2 (ν : ℝ) : ℝ := g2Choice ν / 2 ^ 8

/-- Two-player inverse-polynomial complexity prefactor `g3Choice ν / 2 ^ 8`. -/
def twoPlayerG3 (ν : ℝ) : ℝ := g3Choice ν / 2 ^ 8

lemma gTauChoice_def (ν : ℝ) : gTauChoice ν = (1 - 2 * rChoice ν) / 6 := by rfl
lemma gAlphaBetaChoice_def (ν : ℝ) : gAlphaBetaChoice ν = rChoice ν * (1 - rChoice ν) / 4 := by rfl
lemma g1Choice_def (ν : ℝ) :
    g1Choice ν = (1 - 2 * rChoice ν) ^ 7 * (rChoice ν) ^ 2 * (1 - rChoice ν) ^ 2 /
      (3 * 15 * 16 * 6 ^ 6 * 64 * (3 : ℝ) ^ (1 + ν)) := by rfl
lemma g2Choice_def (ν : ℝ) : g2Choice ν = (1 - 2 * rChoice ν) * g1Choice ν / 2 := by rfl
lemma g3Choice_def (ν : ℝ) : g3Choice ν = (1 - 2 * rChoice ν) * g1Choice ν := by rfl
lemma twoPlayerGTau_def (ν : ℝ) : twoPlayerGTau ν = gTauChoice ν / 2 := by rfl
lemma twoPlayerG1_def (ν : ℝ) : twoPlayerG1 ν = g1Choice ν / 2 ^ 8 := by rfl
lemma twoPlayerG2_def (ν : ℝ) : twoPlayerG2 ν = g2Choice ν / 2 ^ 8 := by rfl
lemma twoPlayerG3_def (ν : ℝ) : twoPlayerG3 ν = g3Choice ν / 2 ^ 8 := by rfl

lemma gTauChoice_pos {ν : ℝ} (hν : 0 < ν) : 0 < gTauChoice ν := by
  have hr := rChoice_mem hν
  rw [gTauChoice_def]; linarith [hr.2]

lemma gAlphaBetaChoice_pos {ν : ℝ} (hν : 0 < ν) : 0 < gAlphaBetaChoice ν := by
  have hr := rChoice_mem hν
  rw [gAlphaBetaChoice_def]
  exact div_pos (mul_pos hr.1 (by linarith [hr.2])) (by norm_num)

lemma g1Choice_pos {ν : ℝ} (hν : 0 < ν) : 0 < g1Choice ν := by
  have hr := rChoice_mem hν
  have h1 : 0 < 1 - 2 * rChoice ν := by linarith [hr.2]
  have h2 : 0 < rChoice ν := hr.1
  have h3 : 0 < 1 - rChoice ν := by linarith [hr.2]
  rw [g1Choice_def]; positivity

lemma g2Choice_pos {ν : ℝ} (hν : 0 < ν) : 0 < g2Choice ν := by
  have hr := rChoice_mem hν
  have h1 : 0 < 1 - 2 * rChoice ν := by linarith [hr.2]
  have h2 : 0 < g1Choice ν := g1Choice_pos hν
  rw [g2Choice_def]; positivity

lemma g3Choice_pos {ν : ℝ} (hν : 0 < ν) : 0 < g3Choice ν := by
  have hr := rChoice_mem hν
  have h1 : 0 < 1 - 2 * rChoice ν := by linarith [hr.2]
  have h2 : 0 < g1Choice ν := g1Choice_pos hν
  rw [g3Choice_def]; positivity

lemma twoPlayerGTau_pos {ν : ℝ} (hν : 0 < ν) : 0 < twoPlayerGTau ν :=
  div_pos (gTauChoice_pos hν) zero_lt_two

lemma twoPlayerG1_pos {ν : ℝ} (hν : 0 < ν) : 0 < twoPlayerG1 ν :=
  div_pos (g1Choice_pos hν) (by norm_num)

lemma twoPlayerG2_pos {ν : ℝ} (hν : 0 < ν) : 0 < twoPlayerG2 ν :=
  div_pos (g2Choice_pos hν) (by norm_num)

lemma twoPlayerG3_pos {ν : ℝ} (hν : 0 < ν) : 0 < twoPlayerG3 ν :=
  div_pos (g3Choice_pos hν) (by norm_num)

lemma tauChoice_eq_gTauChoice (N Amax : ℕ) (ν ε : ℝ) :
    tauChoice N Amax (rChoice ν) ε = gTauChoice ν * ε / ((N : ℝ) * Real.log (Amax : ℝ)) := by
  rw [tauChoice_def, gTauChoice_def]; ring

lemma timescaleSep_eq_gAlphaBetaChoice {ι : Type*} {A : ι → Type*}
    [Fintype ι] [∀ i, Fintype (A i)] [DecidableEq ι] [∀ i, DecidableEq (A i)]
    (R : Matrix (Σ i, A i) (Σ i, A i) ℝ) (ν τ : ℝ) :
    timescaleSep R (rChoice ν) τ = gAlphaBetaChoice ν * τ ^ 3 / ‖R‖ ^ 2 := by
  rw [timescaleSep_def, gAlphaBetaChoice_def]; ring

/-- Elementary polylog bound `(log Amax)^6 ≤ 64 * Amax^3` for all `1 ≤ Amax`. -/
lemma log_pow_six_le_64_mul_cube {Amax : ℕ} (hA : 1 ≤ Amax) :
    (Real.log (Amax : ℝ)) ^ 6 ≤ 64 * (Amax : ℝ) ^ 3 := by
  have hA1 : (1 : ℝ) ≤ (Amax : ℝ) := by exact_mod_cast hA
  have hsq : 0 < Real.sqrt (Amax : ℝ) := Real.sqrt_pos.mpr (by positivity)
  have hlog_sq : Real.log (Real.sqrt (Amax : ℝ)) ≤ Real.sqrt (Amax : ℝ) :=
    (Real.log_le_sub_one_of_pos hsq).trans (by linarith)
  have hlog_eq : Real.log (Amax : ℝ) = 2 * Real.log (Real.sqrt (Amax : ℝ)) := by
    have heq : (Amax : ℝ) = (Real.sqrt (Amax : ℝ)) ^ 2 := (Real.sq_sqrt (by positivity)).symm
    conv_lhs => rw [heq, Real.log_pow]
    ring
  have hlog_le : Real.log (Amax : ℝ) ≤ 2 * Real.sqrt (Amax : ℝ) := by linarith
  have hpow : (Real.log (Amax : ℝ)) ^ 6 ≤ (2 * Real.sqrt (Amax : ℝ)) ^ 6 :=
    pow_le_pow_left₀ (Real.log_nonneg hA1) hlog_le 6
  refine hpow.trans_eq ?_
  calc (2 * Real.sqrt (Amax : ℝ)) ^ 6
      = 64 * ((Real.sqrt (Amax : ℝ)) ^ 2) ^ 3 := by ring
    _ = 64 * (Amax : ℝ) ^ 3 := by rw [Real.sq_sqrt (by positivity)]

private lemma g1Choice_le_xiChoice_sub_one {ν : ℝ} (hν : 0 < ν) :
    g1Choice ν ≤ (xiChoice ν - 1) / 4 := by
  have hr := rChoice_mem hν
  have hr_half : rChoice ν ≤ (xiChoice ν - 1) / 2 := by
    have h1 : rChoice ν ≤ min (1 / 2) (ν / 4) / 2 := by
      rw [rChoice_def]
      have hmin : min (1 / 2 : ℝ) (ν / 4) / 2 = min (1 / 4) (ν / 8) := by
        rw [div_eq_mul_inv, min_mul_of_nonneg _ _ (by norm_num)]
        congr 1 <;> ring
      rw [hmin]
      exact min_le_min (by norm_num) (div_le_div_of_nonneg_left hν.le (by norm_num) (by linarith))
    rw [xiChoice_def, add_sub_cancel_left]; exact h1
  have hr_18 : rChoice ν ≤ 1 / 8 := by rw [rChoice_def]; exact min_le_left _ _
  have hr_sq : (rChoice ν) ^ 2 ≤ (xiChoice ν - 1) / 16 := by
    rw [sq]
    have := mul_le_mul hr_18 hr_half hr.1.le (by norm_num)
    linarith
  have h12r : (1 - 2 * rChoice ν) ^ 7 ≤ 1 := pow_le_one₀ (by linarith [hr.2]) (by linarith [hr.1])
  have h1r : (1 - rChoice ν) ^ 2 ≤ 1 := pow_le_one₀ (by linarith [hr.2]) (by linarith [hr.1])
  have hnum : (1 - 2 * rChoice ν) ^ 7 * (rChoice ν) ^ 2 * (1 - rChoice ν) ^ 2 ≤
      (xiChoice ν - 1) / 16 := by
    have h1 : (1 - 2 * rChoice ν) ^ 7 * (rChoice ν) ^ 2 ≤ 1 * (rChoice ν) ^ 2 :=
      mul_le_mul_of_nonneg_right h12r (sq_nonneg _)
    have h2 : (1 - 2 * rChoice ν) ^ 7 * (rChoice ν) ^ 2 * (1 - rChoice ν) ^ 2 ≤
        (rChoice ν) ^ 2 * 1 :=
      mul_le_mul (by linarith) h1r (sq_nonneg _) (by positivity)
    linarith
  have hden : (1 : ℝ) ≤ 3 * 15 * 16 * 6 ^ 6 * 64 * (3 : ℝ) ^ (1 + ν) := by
    have h3pow : (1 : ℝ) ≤ (3 : ℝ) ^ (1 + ν) := Real.one_le_rpow (by norm_num) (by linarith)
    nlinarith
  have hnn : 0 ≤ (1 - 2 * rChoice ν) ^ 7 * (rChoice ν) ^ 2 * (1 - rChoice ν) ^ 2 :=
    mul_nonneg (mul_nonneg (pow_nonneg (by linarith [hr.2]) 7) (sq_nonneg _))
      (pow_nonneg (by linarith [hr.2]) 2)
  rw [g1Choice_def]
  exact (div_le_self hnn hden).trans (by linarith)

private lemma beta_poly_le_betaChoice_inv {ι : Type*} {A : ι → Type*}
    [Fintype ι] [Nonempty ι] [DecidableEq ι] [∀ i, Fintype (A i)]
    [∀ i, DecidableEq (A i)] (R : Matrix (Σ i, A i) (Σ i, A i) ℝ)
    (hRpos : 0 < ‖R‖) (hAmax : 2 ≤ maxActions A) {ε ν T₁ : ℝ} (hε0 : 0 < ε) (hν : 0 < ν)
    (hT₁ : 0 < T₁) :
    g1Choice ν * ε ^ (8 + ν) / ((maxActions A : ℝ) ^ 6 * (Fintype.card ι : ℝ) ^ 8 *
        ‖R‖ ^ 6 * (max 1 T₁) ^ (1 + ν)) ≤
      betaChoice R (Fintype.card ι) (maxActions A) ε (rChoice ν)
        ((ε / (3 * T₁)) ^ (1 + ν) / (Real.exp 1 * (maxActions A : ℝ))) := by
  let N : ℝ := (Fintype.card ι : ℝ)
  let Amax : ℝ := (maxActions A : ℝ)
  let L : ℝ := Real.log Amax
  let r : ℝ := rChoice ν
  have hr := rChoice_mem hν
  have h12r : 0 < 1 - 2 * r := by linarith [hr.2]
  have h1r : 0 < 1 - r := by linarith [hr.2]
  have hN : (0 : ℝ) < N := Nat.cast_pos.mpr Fintype.card_pos
  have hA2 : (2 : ℝ) ≤ Amax := by dsimp [Amax]; exact_mod_cast hAmax
  have hApos : 0 < Amax := by linarith
  have hL : 0 < L := lt_of_lt_of_le (Real.log_pos (by norm_num)) (log_maxActions_ge_log_two hAmax)
  have hL6 : L ^ 6 ≤ 64 * Amax ^ 3 := log_pow_six_le_64_mul_cube (by omega)
  have hexp3 : Real.exp 1 ≤ 3 := Real.exp_one_lt_three.le
  have hTmax : T₁ ^ (1 + ν) ≤ (max 1 T₁) ^ (1 + ν) :=
    Real.rpow_le_rpow hT₁.le (le_max_right 1 T₁) (by linarith)
  have hbeta_eq :
      betaChoice R (Fintype.card ι) (maxActions A) ε r
          ((ε / (3 * T₁)) ^ (1 + ν) / (Real.exp 1 * Amax)) =
        (1 - 2 * r) ^ 7 * r ^ 2 * (1 - r) ^ 2 * ε ^ (8 + ν) /
          (15 * 16 * 6 ^ 6 * (Amax ^ 3 * L ^ 6) * N ^ 8 * ‖R‖ ^ 6 *
            ((3 : ℝ) ^ (1 + ν) * T₁ ^ (1 + ν) * Real.exp 1)) := by
    rw [betaChoice_def, timescaleSep_def, tauChoice_def]
    have hrpow : ε ^ (1 + ν) * ε ^ 7 = ε ^ (8 + ν) := by
      rw [← Real.rpow_natCast ε 7, ← Real.rpow_add hε0]
      congr 1; ring
    rw [Real.div_rpow hε0.le (by positivity : (0 : ℝ) ≤ 3 * T₁),
      Real.mul_rpow (by norm_num) hT₁.le]
    calc (1 - 2 * r) * (r * (1 - r) * ((1 - 2 * r) * ε / (6 * N * L)) ^ 3 /
            (4 * ‖R‖ ^ 2)) ^ 2 * (ε ^ (1 + ν) / ((3 : ℝ) ^ (1 + ν) * T₁ ^ (1 + ν)) /
            (Real.exp 1 * Amax)) * ε / (15 * Amax ^ 2 * N ^ 2 * ‖R‖ ^ 2)
        = (1 - 2 * r) ^ 7 * r ^ 2 * (1 - r) ^ 2 * (ε ^ (1 + ν) * ε ^ 7) /
            (15 * 16 * 6 ^ 6 * (Amax ^ 3 * L ^ 6) * N ^ 8 * ‖R‖ ^ 6 *
              ((3 : ℝ) ^ (1 + ν) * T₁ ^ (1 + ν) * Real.exp 1)) := by
          field_simp [hN.ne', hL.ne', hRpos.ne', hApos.ne', hT₁.ne', (Real.exp_pos 1).ne']
          ring
      _ = _ := by rw [hrpow]
  rw [hbeta_eq, g1Choice_def]
  change (1 - 2 * r) ^ 7 * r ^ 2 * (1 - r) ^ 2 /
        (3 * 15 * 16 * 6 ^ 6 * 64 * (3 : ℝ) ^ (1 + ν)) * ε ^ (8 + ν) /
        (Amax ^ 6 * N ^ 8 * ‖R‖ ^ 6 * (max 1 T₁) ^ (1 + ν)) ≤ _
  rw [div_mul_eq_mul_div, div_div, div_le_div_iff₀ (by positivity) (by positivity)]
  have hnum_nn : 0 ≤ (1 - 2 * r) ^ 7 * r ^ 2 * (1 - r) ^ 2 * ε ^ (8 + ν) := by positivity
  have hden_le : 15 * 16 * 6 ^ 6 * (Amax ^ 3 * L ^ 6) * N ^ 8 * ‖R‖ ^ 6 *
        ((3 : ℝ) ^ (1 + ν) * T₁ ^ (1 + ν) * Real.exp 1) ≤
      3 * 15 * 16 * 6 ^ 6 * 64 * (3 : ℝ) ^ (1 + ν) *
        (Amax ^ 6 * N ^ 8 * ‖R‖ ^ 6 * (max 1 T₁) ^ (1 + ν)) := by
    have hAL : Amax ^ 3 * L ^ 6 ≤ 64 * Amax ^ 6 := by
      have := mul_le_mul_of_nonneg_left hL6 (by positivity : 0 ≤ Amax ^ 3)
      linarith [show Amax ^ 3 * (64 * Amax ^ 3) = 64 * Amax ^ 6 by ring]
    have hTe : T₁ ^ (1 + ν) * Real.exp 1 ≤ (max 1 T₁) ^ (1 + ν) * 3 :=
      mul_le_mul hTmax hexp3 (Real.exp_pos 1).le (by positivity)
    have hprod := mul_le_mul hAL hTe (by positivity) (by positivity)
    have hscaled := mul_le_mul_of_nonneg_left hprod
      (by positivity : 0 ≤ 15 * 16 * 6 ^ 6 * N ^ 8 * ‖R‖ ^ 6 * (3 : ℝ) ^ (1 + ν))
    exact hscaled.trans_eq' (by ring) |>.trans_eq (by ring)
  exact mul_le_mul_of_nonneg_left hden_le hnum_nn |>.trans_eq (by ring) |>.trans_eq' (by ring)

private lemma betaChoice_inv_le_const {ι : Type*} {A : ι → Type*}
    [Fintype ι] [Nonempty ι] [DecidableEq ι] [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]
    [∀ i, DecidableEq (A i)] (R : Matrix (Σ i, A i) (Σ i, A i) ℝ)
    {ε ν T₁ : ℝ} (hε0 : 0 < ε) (hν : 0 < ν) (hT₁ : 0 < T₁) :
    betaChoice R (Fintype.card ι) (maxActions A) ε (rChoice ν)
        ((ε / (3 * T₁)) ^ (1 + ν) / (Real.exp 1 * (maxActions A : ℝ))) ≤
      betaChoice R (Fintype.card ι) (maxActions A) ε (rChoice ν)
        ((ε / (3 * T₁)) ^ (1 + ν) / (maxActions A : ℝ)) := by
  have hr := rChoice_mem hν
  have h12r : 0 < 1 - 2 * rChoice ν := by linarith [hr.2]
  have hApos : (0 : ℝ) < (maxActions A : ℝ) := Nat.cast_pos.mpr (maxActions_pos (A := A))
  have he1 : (1 : ℝ) ≤ Real.exp 1 := Real.one_le_exp zero_le_one
  have hδ_le : (ε / (3 * T₁)) ^ (1 + ν) / (Real.exp 1 * (maxActions A : ℝ)) ≤
      (ε / (3 * T₁)) ^ (1 + ν) / (maxActions A : ℝ) :=
    div_le_div_of_nonneg_left (by positivity) hApos (le_mul_of_one_le_left hApos.le he1)
  rw [betaChoice_def, betaChoice_def]
  gcongr

private lemma tendsto_rChoice_zero :
    Tendsto rChoice (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ)) := by
  have hid : Tendsto (fun ν : ℝ ↦ ν) (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ)) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have hden : Tendsto (fun ν : ℝ ↦ 8 * (1 + ν)) (𝓝[>] (0 : ℝ)) (𝓝 (8 * (1 + (0 : ℝ)))) :=
    tendsto_const_nhds.mul (tendsto_const_nhds.add hid)
  have hq : Tendsto (fun ν : ℝ ↦ ν / (8 * (1 + ν))) (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ)) := by
    have hq0 : Tendsto (fun ν : ℝ ↦ ν / (8 * (1 + ν))) (𝓝[>] (0 : ℝ))
        (𝓝 (0 / (8 * (1 + (0 : ℝ))))) := hid.div hden (by norm_num)
    simpa using hq0
  have hr_fn : rChoice = fun ν ↦ min (1 / 8) (ν / (8 * (1 + ν))) := funext rChoice_def
  rw [hr_fn]
  have hmin : Tendsto (fun ν : ℝ ↦ min (1 / 8) (ν / (8 * (1 + ν)))) (𝓝[>] (0 : ℝ))
      (𝓝 (min (1 / 8 : ℝ) 0)) := (tendsto_const_nhds (x := (1 / 8 : ℝ))).min hq
  simpa using hmin

/-- Vanishing limits as `ν → 0⁺` for the polymatrix parameter functions
`(gAlphaBetaChoice, g1Choice, g2Choice, g3Choice)`. -/
theorem tendsto_g_zero :
    Tendsto gAlphaBetaChoice (𝓝[>] (0 : ℝ)) (𝓝[>] (0 : ℝ)) ∧
      Tendsto g1Choice (𝓝[>] (0 : ℝ)) (𝓝[>] (0 : ℝ)) ∧
      Tendsto g2Choice (𝓝[>] (0 : ℝ)) (𝓝[>] (0 : ℝ)) ∧
      Tendsto g3Choice (𝓝[>] (0 : ℝ)) (𝓝[>] (0 : ℝ)) := by
  have hr := tendsto_rChoice_zero
  have hid : Tendsto (fun ν : ℝ ↦ ν) (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ)) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have h1r : Tendsto (fun ν ↦ 1 - rChoice ν) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
    convert tendsto_const_nhds.sub hr using 2; norm_num
  have h12r : Tendsto (fun ν ↦ 1 - 2 * rChoice ν) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
    convert tendsto_const_nhds.sub (tendsto_const_nhds.mul hr) using 2; norm_num
  have hab : Tendsto gAlphaBetaChoice (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    rw [show gAlphaBetaChoice = fun ν ↦ rChoice ν * (1 - rChoice ν) / 4 from
      funext gAlphaBetaChoice_def]
    convert (hr.mul h1r).div_const 4 using 2; norm_num
  have h3p : Tendsto (fun ν : ℝ ↦ (3 : ℝ) ^ (1 + ν)) (𝓝[>] (0 : ℝ)) (𝓝 (3 : ℝ)) := by
    have hadd : Tendsto (fun ν : ℝ ↦ 1 + ν) (𝓝[>] (0 : ℝ)) (𝓝 (1 : ℝ)) := by
      convert tendsto_const_nhds.add hid using 2; norm_num
    convert (tendsto_const_nhds (x := (3 : ℝ))).rpow hadd (Or.inl (by norm_num)) using 2
    norm_num
  have hg1 : Tendsto g1Choice (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    rw [show g1Choice = fun ν ↦ (1 - 2 * rChoice ν) ^ 7 * (rChoice ν) ^ 2 * (1 - rChoice ν) ^ 2 /
      (3 * 15 * 16 * 6 ^ 6 * 64 * (3 : ℝ) ^ (1 + ν)) from funext g1Choice_def]
    have hnum : Tendsto
        (fun ν ↦ (1 - 2 * rChoice ν) ^ 7 * (rChoice ν) ^ 2 * (1 - rChoice ν) ^ 2)
        (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      convert ((h12r.pow 7).mul (hr.pow 2)).mul (h1r.pow 2) using 2; norm_num
    have hden : Tendsto (fun ν : ℝ ↦ 3 * 15 * 16 * 6 ^ 6 * 64 * (3 : ℝ) ^ (1 + ν))
        (𝓝[>] (0 : ℝ)) (𝓝 (3 * 15 * 16 * 6 ^ 6 * 64 * 3)) :=
      tendsto_const_nhds.mul h3p
    convert hnum.div hden (by positivity) using 2; norm_num
  have hg2 : Tendsto g2Choice (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    rw [show g2Choice = fun ν ↦ (1 - 2 * rChoice ν) * g1Choice ν / 2 from funext g2Choice_def]
    convert (h12r.mul hg1).div_const 2 using 2; norm_num
  have hg3 : Tendsto g3Choice (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    rw [show g3Choice = fun ν ↦ (1 - 2 * rChoice ν) * g1Choice ν from funext g3Choice_def]
    convert h12r.mul hg1 using 2; norm_num
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact tendsto_nhdsWithin_iff.mpr
      ⟨hab, eventually_nhdsWithin_of_forall fun _ hν ↦ gAlphaBetaChoice_pos hν⟩
  · exact tendsto_nhdsWithin_iff.mpr
      ⟨hg1, eventually_nhdsWithin_of_forall fun _ hν ↦ g1Choice_pos hν⟩
  · exact tendsto_nhdsWithin_iff.mpr
      ⟨hg2, eventually_nhdsWithin_of_forall fun _ hν ↦ g2Choice_pos hν⟩
  · exact tendsto_nhdsWithin_iff.mpr
      ⟨hg3, eventually_nhdsWithin_of_forall fun _ hν ↦ g3Choice_pos hν⟩

/-- Vanishing limits as `ν → 0⁺` for the two-player parameter functions
`(gAlphaBetaChoice, twoPlayerG1, twoPlayerG2, twoPlayerG3)`. -/
theorem tendsto_twoPlayerG_zero :
    Tendsto gAlphaBetaChoice (𝓝[>] (0 : ℝ)) (𝓝[>] (0 : ℝ)) ∧
      Tendsto twoPlayerG1 (𝓝[>] (0 : ℝ)) (𝓝[>] (0 : ℝ)) ∧
      Tendsto twoPlayerG2 (𝓝[>] (0 : ℝ)) (𝓝[>] (0 : ℝ)) ∧
      Tendsto twoPlayerG3 (𝓝[>] (0 : ℝ)) (𝓝[>] (0 : ℝ)) := by
  obtain ⟨hab, hg1, hg2, hg3⟩ := tendsto_g_zero
  refine ⟨hab, ?_, ?_, ?_⟩
  · refine tendsto_nhdsWithin_iff.mpr
      ⟨?_, eventually_nhdsWithin_of_forall fun _ hν ↦ twoPlayerG1_pos hν⟩
    rw [show twoPlayerG1 = fun ν ↦ g1Choice ν / 2 ^ 8 from funext twoPlayerG1_def]
    convert (hg1.mono_right nhdsWithin_le_nhds).div_const (2 ^ 8) using 2; norm_num
  · refine tendsto_nhdsWithin_iff.mpr
      ⟨?_, eventually_nhdsWithin_of_forall fun _ hν ↦ twoPlayerG2_pos hν⟩
    rw [show twoPlayerG2 = fun ν ↦ g2Choice ν / 2 ^ 8 from funext twoPlayerG2_def]
    convert (hg2.mono_right nhdsWithin_le_nhds).div_const (2 ^ 8) using 2; norm_num
  · refine tendsto_nhdsWithin_iff.mpr
      ⟨?_, eventually_nhdsWithin_of_forall fun _ hν ↦ twoPlayerG3_pos hν⟩
    rw [show twoPlayerG3 = fun ν ↦ g3Choice ν / 2 ^ 8 from funext twoPlayerG3_def]
    convert (hg3.mono_right nhdsWithin_le_nhds).div_const (2 ^ 8) using 2; norm_num

end ParameterChoices

/-! ### 2. Minimal-Information Complexity for Polymatrix Games (`ThmMinInfoPoly`) -/

section MinInfoPoly

variable {ι : Type*} {A : ι → Type*}

private lemma integral_nashGap_zero_le_totLyap [Fintype ι] [Nonempty ι] [∀ i, Fintype (A i)]
    [∀ i, Nonempty (A i)] [∀ i, DecidableEq (A i)] {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ mΩ}
    {R : Matrix (Σ i, A i) (Σ i, A i) ℝ} (hR : IsZeroSumPolymatrixGame R) {τ : ℝ} (hτ : 0 < τ)
    {α β : ℕ → ℝ} {π q : ℕ → Ω → (∀ i, A i → ℝ)} {act : ℕ → Ω → (∀ i, A i)}
    (hproc : IsAlgPartialProcess μ ℱ R τ α β π q act)
    (hint0 : Integrable (fun ω ↦ qLyap R (π 0 ω) (q 0 ω)) μ) :
    ∫ ω, nashGap R (π 0 ω) ∂μ ≤ ∫ ω, totLyap R τ (π 0 ω) (q 0 ω) ∂μ := by
  obtain ⟨_, _, _, hprob, _, _, _⟩ := (isAlgPartialProcess_iff μ ℱ R τ α β π q act).mp hproc
  have hgood0 : IsDeltaGood 1 0 π :=
    (isDeltaGood_iff 1 0 π).mpr fun k hk ↦ (Nat.not_lt_zero k hk).elim
  obtain ⟨hT0, _, _⟩ :=
    integrable_totLyap_of_isAlgPartialProcess hR hτ zero_lt_one hproc hgood0 hint0 0 le_rfl
  refine integral_mono (integrable_nashGap_of_process hR hτ hproc 0) hT0 fun ω ↦ ?_
  rw [totLyap_def]
  exact (nashGap_le_stratLyap hR hτ.le (hprob 0 ω)).trans
    (le_add_of_nonneg_right (qLyap_nonneg R (π 0 ω) (q 0 ω)))

private lemma eps_pow_div_bd {N Amax : ℕ} (hAmax : 2 ≤ Amax) (hN : 1 ≤ N)
    {Rnorm ε ν Tmax : ℝ} (hRpos : 0 < Rnorm) (hε0 : 0 < ε) (hε1 : ε < 1)
    (hεR : ε ≤ 4 * Rnorm ^ 2) (hν : 0 < ν) (hTmax : 1 ≤ Tmax) :
    ε ^ (8 + ν) / ((Amax : ℝ) ^ 6 * (N : ℝ) ^ 8 * Rnorm ^ 6 * Tmax ^ (1 + ν)) ≤ 1 := by
  have hε3 : ε ^ 3 ≤ 64 * Rnorm ^ 6 := by
    have h1 := pow_le_pow_left₀ hε0.le hεR 3
    exact h1.trans_eq (by ring)
  have hε5 : ε ^ (5 + ν) ≤ 1 := Real.rpow_le_one hε0.le hε1.le (by linarith)
  have hnum : ε ^ (8 + ν) ≤ 64 * Rnorm ^ 6 := by
    have heq : ε ^ (8 + ν) = ε ^ 3 * ε ^ (5 + ν) := by
      rw [← Real.rpow_natCast ε 3, ← Real.rpow_add hε0]; congr 1; ring
    rw [heq]
    exact (mul_le_of_le_one_right (by positivity) hε5).trans hε3
  have hA6 : (64 : ℝ) ≤ (Amax : ℝ) ^ 6 := by
    have hA2 : (2 : ℝ) ≤ (Amax : ℝ) := by exact_mod_cast hAmax
    calc (64 : ℝ) = (2 : ℝ) ^ 6 := by norm_num
      _ ≤ (Amax : ℝ) ^ 6 := pow_le_pow_left₀ (by norm_num) hA2 6
  have hN8 : (1 : ℝ) ≤ (N : ℝ) ^ 8 := by
    have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    exact one_le_pow₀ hN1
  have hTpow : (1 : ℝ) ≤ Tmax ^ (1 + ν) := Real.one_le_rpow hTmax (by linarith)
  have hden : 64 * Rnorm ^ 6 ≤ (Amax : ℝ) ^ 6 * (N : ℝ) ^ 8 * Rnorm ^ 6 * Tmax ^ (1 + ν) := by
    have h1 : 64 * Rnorm ^ 6 ≤ (Amax : ℝ) ^ 6 * Rnorm ^ 6 :=
      mul_le_mul_of_nonneg_right hA6 (by positivity : 0 ≤ Rnorm ^ 6)
    have h2 : (Amax : ℝ) ^ 6 * Rnorm ^ 6 ≤ (Amax : ℝ) ^ 6 * (N : ℝ) ^ 8 * Rnorm ^ 6 := by
      rw [mul_right_comm _ ((N : ℝ) ^ 8)]
      exact le_mul_of_one_le_right (by positivity) hN8
    have h3 : (Amax : ℝ) ^ 6 * (N : ℝ) ^ 8 * Rnorm ^ 6 ≤
        (Amax : ℝ) ^ 6 * (N : ℝ) ^ 8 * Rnorm ^ 6 * Tmax ^ (1 + ν) :=
      le_mul_of_one_le_right (by positivity) hTpow
    exact h1.trans (h2.trans h3)
  rw [div_le_one (by positivity)]
  exact hnum.trans hden

/-- Polymatrix constant-stepsize minimal-information complexity for any valid
$\beta_0 \in (0, \beta_{\max}]$. -/
theorem thmMinInfoPoly_const_of_le [Fintype ι] [Nonempty ι] [DecidableEq ι]
    [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)] [∀ i, DecidableEq (A i)]
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℕ mΩ} {R : Matrix (Σ i, A i) (Σ i, A i) ℝ}
    (hR : IsZeroSumPolymatrixGame R) (hRpos : 0 < ‖R‖) (hAmax : 2 ≤ maxActions A)
    {ε ν β₀ : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (hεR : ε ≤ 4 * ‖R‖ ^ 2) (hν : 0 < ν)
    {α β : ℕ → ℝ} {π q : ℕ → Ω → (∀ i, A i → ℝ)} {act : ℕ → Ω → (∀ i, A i)}
    (hinit : ∀ ω i (a : A i), (maxActions A : ℝ)⁻¹ ≤ π 0 ω i a)
    (hint0 : Integrable (fun ω ↦ qLyap R (π 0 ω) (q 0 ω)) μ)
    (hproc : IsAlgPartialProcess μ ℱ R
      (gTauChoice ν * ε / ((Fintype.card ι : ℝ) * Real.log (maxActions A))) α β π q act)
    (hβ₀ : β₀ ∈ Set.Ioc 0 (g1Choice ν * ε ^ (8 + ν) /
      ((maxActions A : ℝ) ^ 6 * (Fintype.card ι : ℝ) ^ 8 * ‖R‖ ^ 6 *
        (max 1 (∫ ω, totLyap R
          (gTauChoice ν * ε / ((Fintype.card ι : ℝ) * Real.log (maxActions A)))
          (π 0 ω) (q 0 ω) ∂μ)) ^ (1 + ν))))
    (hβ_seq : ∀ k, β (k + 1) = β₀)
    (hα_seq : ∀ k, α (k + 1) = β (k + 1) / (gAlphaBetaChoice ν *
      (gTauChoice ν * ε / ((Fintype.card ι : ℝ) * Real.log (maxActions A))) ^ 3 / ‖R‖ ^ 2)) :
    ∃ K : ℕ,
      (K : ℝ) ≤ (2 / ((1 - 2 * rChoice ν) * β₀)) * max 0 (Real.log (3 * (∫ ω, totLyap R
        (gTauChoice ν * ε / ((Fintype.card ι : ℝ) * Real.log (maxActions A)))
        (π 0 ω) (q 0 ω) ∂μ) / ε)) ∧
      ∫ ω, nashGap R (π K ω) ∂μ ≤ ε := by
  let τ : ℝ := gTauChoice ν * ε / ((Fintype.card ι : ℝ) * Real.log (maxActions A))
  let T₁ : ℝ := ∫ ω, totLyap R τ (π 0 ω) (q 0 ω) ∂μ
  have hτ_eq : τ = tauChoice (Fintype.card ι) (maxActions A) (rChoice ν) ε :=
    (tauChoice_eq_gTauChoice (Fintype.card ι) (maxActions A) ν ε).symm
  have hr := rChoice_mem hν
  have h12r : 0 < 1 - 2 * rChoice ν := by linarith [hr.2]
  have hτ0 : 0 < τ := by rw [hτ_eq]; exact tauChoice_pos hAmax hr hε0
  have hproc' : IsAlgPartialProcess μ ℱ R τ α β π q act := hproc
  rw [hτ_eq] at hproc'
  by_cases hT : T₁ ≤ ε
  · refine ⟨0, ?_, ?_⟩
    · simp only [Nat.cast_zero]
      exact mul_nonneg (div_nonneg zero_le_two (mul_nonneg h12r.le hβ₀.1.le)) (le_max_left _ _)
    · exact (integral_nashGap_zero_le_totLyap hR hτ0 hproc hint0).trans hT
  · push Not at hT
    have hT₁_pos : 0 < T₁ := hε0.trans hT
    have h3T₁ : 3 * T₁ > ε := by linarith
    let δ : ℝ := (ε / (3 * T₁)) ^ (1 + ν) / (maxActions A : ℝ)
    have hApos : (0 : ℝ) < (maxActions A : ℝ) := Nat.cast_pos.mpr (maxActions_pos (A := A))
    have hA2 : (2 : ℝ) ≤ (maxActions A : ℝ) := by exact_mod_cast hAmax
    have hratio_lt1 : ε / (3 * T₁) < 1 := (div_lt_one (by positivity)).mpr h3T₁
    have hrpow_lt1 : (ε / (3 * T₁)) ^ (1 + ν) < 1 :=
      Real.rpow_lt_one (by positivity) hratio_lt1 (by linarith)
    have hδ_mem : δ ∈ Set.Ioc 0 1 := ⟨by dsimp [δ]; positivity, by
      dsimp [δ]; rw [div_le_one hApos]; linarith⟩
    have hβ_hi : β₀ ≤ betaChoice R (Fintype.card ι) (maxActions A) ε (rChoice ν) δ :=
      hβ₀.2.trans ((beta_poly_le_betaChoice_inv R hRpos hAmax hε0 hν hT₁_pos).trans
        (betaChoice_inv_le_const R hε0 hν hT₁_pos))
    have hβ_g1 : β₀ ≤ g1Choice ν := by
      have hfac := eps_pow_div_bd hAmax (Fintype.card_pos (α := ι)) hRpos hε0 hε1 hεR hν
        (le_max_left 1 T₁)
      exact hβ₀.2.trans <| by
        rw [mul_div_assoc]
        exact mul_le_of_le_one_right (g1Choice_pos hν).le hfac
    have hxi := xiChoice_mem hν
    let x : ℝ := (1 - 2 * rChoice ν) * β₀
    have hx_pos : 0 < x := mul_pos h12r hβ₀.1
    have hx_le_g1 : x ≤ g1Choice ν := mul_le_of_le_one_left hβ₀.1.le (by linarith [hr.1]) |>.trans
      hβ_g1
    have hx_le_xi : x ≤ (xiChoice ν - 1) / 4 := hx_le_g1.trans (g1Choice_le_xiChoice_sub_one hν)
    have hxi_sub_le : xiChoice ν - 1 ≤ 1 / 2 := by
      rw [xiChoice_def]; linarith [min_le_left (1 / 2 : ℝ) (ν / 4)]
    have hx_half : x ≤ 1 / 2 := by linarith
    have h1mx_pos : 0 < 1 - x := by linarith
    have h1mx_lt1 : 1 - x < 1 := by linarith
    have hlog_neg : Real.log (1 - x) < 0 := Real.log_neg h1mx_pos h1mx_lt1
    have hneg_pos : 0 < -Real.log (1 - x) := neg_pos.mpr hlog_neg
    have hneg_log_le : -Real.log (1 - x) ≤ 2 * x := by
      have h1 : -Real.log (1 - x) = Real.log (1 - x)⁻¹ := (Real.log_inv (1 - x)).symm
      have h2 : Real.log (1 - x)⁻¹ ≤ (1 - x)⁻¹ - 1 :=
        Real.log_le_sub_one_of_pos (inv_pos.mpr h1mx_pos)
      have h3 : (1 - x)⁻¹ - 1 = x / (1 - x) := by field_simp [h1mx_pos.ne']; ring
      have h4 : x / (1 - x) ≤ x / (1 / 2) :=
        div_le_div_of_nonneg_left hx_pos.le (by norm_num) (by linarith)
      linarith
    have hx_le_neg_log : x ≤ -Real.log (1 - x) := by
      linarith [Real.log_le_sub_one_of_pos h1mx_pos]
    have hlog_3T_ge1 : 1 < Real.log (3 * T₁ / ε) := by
      have h3lt : Real.exp 1 < 3 * T₁ / ε := by
        have : 3 < 3 * T₁ / ε := by rw [lt_div_iff₀ hε0]; linarith
        exact Real.exp_one_lt_three.trans this
      rw [← Real.log_exp 1]
      exact Real.log_lt_log (Real.exp_pos 1) h3lt
    let K_lo : ℝ := Real.log (ε / (3 * T₁)) / Real.log (1 - x)
    have hK_lo_eq : K_lo = Real.log (3 * T₁ / ε) / (-Real.log (1 - x)) := by
      dsimp [K_lo]
      have hinv : ε / (3 * T₁) = (3 * T₁ / ε)⁻¹ := by rw [inv_div]
      rw [hinv, Real.log_inv, neg_div, div_neg]
    have hK_lo_ge1 : 1 ≤ K_lo := by
      rw [hK_lo_eq, one_le_div hneg_pos]
      linarith
    have hxi_K_ge1 : 1 ≤ (xiChoice ν - 1) * K_lo := by
      have h1 : 1 / (2 * x) ≤ K_lo := by
        rw [hK_lo_eq, div_le_div_iff₀ (by positivity) hneg_pos]
        exact mul_le_mul hlog_3T_ge1.le hneg_log_le hneg_pos.le (by positivity)
      have h2 : 1 ≤ (xiChoice ν - 1) / (2 * x) := by
        rw [one_le_div (by positivity)]; linarith
      calc (1 : ℝ) ≤ (xiChoice ν - 1) / (2 * x) := h2
        _ = (xiChoice ν - 1) * (1 / (2 * x)) := by ring
        _ ≤ (xiChoice ν - 1) * K_lo := mul_le_mul_of_nonneg_left h1 (by linarith [hxi.1.1])
    let K : ℕ := Nat.ceil K_lo
    have hK_ge : K_lo ≤ (K : ℝ) := Nat.le_ceil K_lo
    have hK_lt : (K : ℝ) < K_lo + 1 := Nat.ceil_lt_add_one (by linarith)
    have hK_upper : (K : ℝ) ≤ xiChoice ν * Real.log (ε / (3 * T₁)) / Real.log (1 - x) := by
      have : K_lo + 1 ≤ xiChoice ν * K_lo := by linarith
      rw [mul_div_assoc]; exact hK_lt.le.trans this
    have hgood : IsDeltaGood δ K π := by
      refine lemUpperBoundFull_const_of_choice hRpos hAmax hε0 hε1 hεR hν h3T₁
        ⟨hβ₀.1, hβ_hi⟩ hβ_seq hproc' hinit ?_
      simpa [mul_div_assoc, x, T₁, hτ_eq] using hK_upper
    have hα_seq' : ∀ k, α (k + 1) = β₀ / timescaleSep R (rChoice ν) (tauChoice (Fintype.card ι)
        (maxActions A) (rChoice ν) ε) := fun k ↦ by
      rw [hα_seq k, hβ_seq k, ← hτ_eq, timescaleSep_eq_gAlphaBetaChoice]
    have hNG : ∫ ω, nashGap R (π K ω) ∂μ ≤ ε := by
      refine lemNGBoundPartial_const hR hRpos hAmax hr hε0 hε1.le hεR hδ_mem ⟨hβ₀.1, hβ_hi⟩
        hβ_seq hα_seq' hproc' hint0 hgood ?_
      have hK_pos : 0 ≤ K_lo := by linarith
      have hK_ge' : max 0 (Real.log (ε / (3 * T₁)) / Real.log (1 - β₀ * (1 - 2 * rChoice ν))) ≤
          (K : ℝ) := by
        rw [show β₀ * (1 - 2 * rChoice ν) = x by dsimp [x]; ring, max_eq_right hK_pos]
        exact hK_ge
      dsimp only [T₁] at hK_ge'
      rw [hτ_eq] at hK_ge'
      exact hK_ge'
    have hmax_log : max 0 (Real.log (3 * T₁ / ε)) = Real.log (3 * T₁ / ε) :=
      max_eq_right (by linarith)
    have hK_bound : (K : ℝ) ≤ (2 / x) * max 0 (Real.log (3 * T₁ / ε)) := by
      rw [hmax_log]
      have h1 : (K : ℝ) ≤ 2 * K_lo := by linarith
      have h2 : K_lo ≤ Real.log (3 * T₁ / ε) / x := by
        rw [hK_lo_eq]
        exact div_le_div_of_nonneg_left (by linarith) hx_pos hx_le_neg_log
      exact h1.trans ((mul_le_mul_of_nonneg_left h2 zero_le_two).trans_eq (by ring))
    exact ⟨K, hK_bound, hNG⟩

/-- Repaired `\label{ThmMinInfoPoly}(a)`: minimal-information complexity with constant stepsize
`β₀ = g1Choice ν * ε^(8 + ν) / (Amax^6 * N^8 * ‖R‖^6 * (max 1 T₁)^(1 + ν))`. -/
theorem thmMinInfoPoly_const [Fintype ι] [Nonempty ι] [DecidableEq ι]
    [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)] [∀ i, DecidableEq (A i)]
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℕ mΩ} {R : Matrix (Σ i, A i) (Σ i, A i) ℝ}
    (hR : IsZeroSumPolymatrixGame R) (hRpos : 0 < ‖R‖) (hAmax : 2 ≤ maxActions A)
    {ε ν : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (hεR : ε ≤ 4 * ‖R‖ ^ 2) (hν : 0 < ν)
    {α β : ℕ → ℝ} {π q : ℕ → Ω → (∀ i, A i → ℝ)} {act : ℕ → Ω → (∀ i, A i)}
    (hinit : ∀ ω i (a : A i), (maxActions A : ℝ)⁻¹ ≤ π 0 ω i a)
    (hint0 : Integrable (fun ω ↦ qLyap R (π 0 ω) (q 0 ω)) μ)
    (hproc : IsAlgPartialProcess μ ℱ R
      (gTauChoice ν * ε / ((Fintype.card ι : ℝ) * Real.log (maxActions A))) α β π q act)
    (hβ_seq : ∀ k, β (k + 1) =
      g1Choice ν * ε ^ (8 + ν) /
        ((maxActions A : ℝ) ^ 6 * (Fintype.card ι : ℝ) ^ 8 * ‖R‖ ^ 6 *
          (max 1 (∫ ω, totLyap R
            (gTauChoice ν * ε / ((Fintype.card ι : ℝ) * Real.log (maxActions A)))
            (π 0 ω) (q 0 ω) ∂μ)) ^ (1 + ν)))
    (hα_seq : ∀ k, α (k + 1) = β (k + 1) / (gAlphaBetaChoice ν *
      (gTauChoice ν * ε / ((Fintype.card ι : ℝ) * Real.log (maxActions A))) ^ 3 / ‖R‖ ^ 2)) :
    ∃ K : ℕ,
      (K : ℝ) ≤ (maxActions A : ℝ) ^ 6 * (Fintype.card ι : ℝ) ^ 8 * ‖R‖ ^ 6 *
          (max 1 (∫ ω, totLyap R
            (gTauChoice ν * ε / ((Fintype.card ι : ℝ) * Real.log (maxActions A)))
            (π 0 ω) (q 0 ω) ∂μ)) ^ (1 + ν) / (g2Choice ν * ε ^ (8 + ν)) *
          max 0 (Real.log (3 * (∫ ω, totLyap R
            (gTauChoice ν * ε / ((Fintype.card ι : ℝ) * Real.log (maxActions A)))
            (π 0 ω) (q 0 ω) ∂μ) / ε)) ∧
      ∫ ω, nashGap R (π K ω) ∂μ ≤ ε := by
  let τ : ℝ := gTauChoice ν * ε / ((Fintype.card ι : ℝ) * Real.log (maxActions A))
  let T₁ : ℝ := ∫ ω, totLyap R τ (π 0 ω) (q 0 ω) ∂μ
  let β₀ : ℝ := g1Choice ν * ε ^ (8 + ν) /
    ((maxActions A : ℝ) ^ 6 * (Fintype.card ι : ℝ) ^ 8 * ‖R‖ ^ 6 * (max 1 T₁) ^ (1 + ν))
  have hApos : (0 : ℝ) < (maxActions A : ℝ) := Nat.cast_pos.mpr (maxActions_pos (A := A))
  have hNpos : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hg1 : 0 < g1Choice ν := g1Choice_pos hν
  have hβ₀_pos : 0 < β₀ := by dsimp [β₀]; positivity
  obtain ⟨K, hK, hNG⟩ := thmMinInfoPoly_const_of_le hR hRpos hAmax hε0 hε1 hεR hν hinit hint0 hproc
    (Set.right_mem_Ioc.mpr hβ₀_pos) hβ_seq hα_seq
  have hr := rChoice_mem hν
  have h12r : 0 < 1 - 2 * rChoice ν := by linarith [hr.2]
  have hTmax : 0 < max 1 T₁ := lt_of_lt_of_le zero_lt_one (le_max_left 1 T₁)
  have hcoef_eq : 2 / ((1 - 2 * rChoice ν) * β₀) =
      (maxActions A : ℝ) ^ 6 * (Fintype.card ι : ℝ) ^ 8 * ‖R‖ ^ 6 * (max 1 T₁) ^ (1 + ν) /
        (g2Choice ν * ε ^ (8 + ν)) := by
    dsimp only [β₀]
    rw [g2Choice_def]
    field_simp [h12r.ne', hg1.ne', hε0.ne', hApos.ne', hNpos.ne', hRpos.ne', hTmax.ne']
  refine ⟨K, hK.trans_eq ?_, hNG⟩
  rw [hcoef_eq]

/-- Polymatrix inverse-polynomial minimal-information complexity for any valid
$\beta_0 \in (0, \beta_{\max}]$. -/
theorem thmMinInfoPoly_invPoly_of_le [Fintype ι] [Nonempty ι] [DecidableEq ι]
    [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)] [∀ i, DecidableEq (A i)]
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℕ mΩ} {R : Matrix (Σ i, A i) (Σ i, A i) ℝ}
    (hR : IsZeroSumPolymatrixGame R) (hRpos : 0 < ‖R‖) (hAmax : 2 ≤ maxActions A)
    {ε ν η β₀ : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (hεR : ε ≤ 4 * ‖R‖ ^ 2)
    (hν : 0 < ν) (hη : η ∈ Set.Ioo 0 1)
    {k₀ : ℕ} {α β : ℕ → ℝ} {π q : ℕ → Ω → (∀ i, A i → ℝ)} {act : ℕ → Ω → (∀ i, A i)}
    (hinit : ∀ ω i (a : A i), (maxActions A : ℝ)⁻¹ ≤ π 0 ω i a)
    (hint0 : Integrable (fun ω ↦ qLyap R (π 0 ω) (q 0 ω)) μ)
    (hproc : IsAlgPartialProcess μ ℱ R
      (gTauChoice ν * ε / ((Fintype.card ι : ℝ) * Real.log (maxActions A))) α β π q act)
    (hβ₀ : β₀ ∈ Set.Ioc 0 (g1Choice ν * ε ^ (8 + ν) /
      ((maxActions A : ℝ) ^ 6 * (Fintype.card ι : ℝ) ^ 8 * ‖R‖ ^ 6 *
        (max 1 (∫ ω, totLyap R
          (gTauChoice ν * ε / ((Fintype.card ι : ℝ) * Real.log (maxActions A)))
          (π 0 ω) (q 0 ω) ∂μ)) ^ (1 + ν))))
    (hβ_seq : ∀ k, β (k + 1) = β₀ / ((k + 1 + k₀ : ℝ) ^ η))
    (hk₀ : (2 * η / ((1 - 2 * rChoice ν) * β₀)) ^ (1 / (1 - η)) ≤ (k₀ : ℝ))
    (hα_seq : ∀ k, α (k + 1) = β (k + 1) / (gAlphaBetaChoice ν *
      (gTauChoice ν * ε / ((Fintype.card ι : ℝ) * Real.log (maxActions A))) ^ 3 / ‖R‖ ^ 2)) :
    ∃ K : ℕ,
      (K : ℝ) ≤ ((1 - η) / ((1 - 2 * rChoice ν) * β₀) * max 0 (Real.log (3 * (∫ ω, totLyap R
          (gTauChoice ν * ε / ((Fintype.card ι : ℝ) * Real.log (maxActions A)))
          (π 0 ω) (q 0 ω) ∂μ) / ε)) + (1 + k₀ : ℝ) ^ (1 - η)) ^ (1 / (1 - η)) - (k₀ : ℝ) ∧
      ∫ ω, nashGap R (π K ω) ∂μ ≤ ε := by
  let τ : ℝ := gTauChoice ν * ε / ((Fintype.card ι : ℝ) * Real.log (maxActions A))
  let T₁ : ℝ := ∫ ω, totLyap R τ (π 0 ω) (q 0 ω) ∂μ
  have hτ_eq : τ = tauChoice (Fintype.card ι) (maxActions A) (rChoice ν) ε :=
    (tauChoice_eq_gTauChoice (Fintype.card ι) (maxActions A) ν ε).symm
  have hr := rChoice_mem hν
  have h12r : 0 < 1 - 2 * rChoice ν := by linarith [hr.2]
  have h1mη : 0 < 1 - η := by linarith [hη.2]
  have hτ0 : 0 < τ := by rw [hτ_eq]; exact tauChoice_pos hAmax hr hε0
  have hproc' : IsAlgPartialProcess μ ℱ R τ α β π q act := hproc
  rw [hτ_eq] at hproc'
  by_cases hT : T₁ ≤ ε
  · refine ⟨0, ?_, ?_⟩
    · simp only [Nat.cast_zero]
      have hterm : 0 ≤ (1 - η) / ((1 - 2 * rChoice ν) * β₀) * max 0 (Real.log (3 * T₁ / ε)) :=
        mul_nonneg (div_nonneg h1mη.le (mul_nonneg h12r.le hβ₀.1.le)) (le_max_left _ _)
      have h1k0 : (0 : ℝ) < 1 + (k₀ : ℝ) := by positivity
      have hpow_le : (1 + k₀ : ℝ) ^ (1 - η) ≤
          (1 - η) / ((1 - 2 * rChoice ν) * β₀) * max 0 (Real.log (3 * T₁ / ε)) +
            (1 + k₀ : ℝ) ^ (1 - η) := le_add_of_nonneg_left hterm
      have hpow_ge := Real.rpow_le_rpow (by positivity) hpow_le (div_pos zero_lt_one h1mη).le
      rw [← Real.rpow_mul h1k0.le, mul_one_div_cancel h1mη.ne', Real.rpow_one] at hpow_ge
      linarith
    · exact (integral_nashGap_zero_le_totLyap hR hτ0 hproc hint0).trans hT
  · push Not at hT
    have hT₁_pos : 0 < T₁ := hε0.trans hT
    have h3T₁ : 3 * T₁ > ε := by linarith
    let δ : ℝ := (ε / (3 * T₁)) ^ (1 + ν) / (Real.exp 1 * (maxActions A : ℝ))
    have hApos : (0 : ℝ) < (maxActions A : ℝ) := Nat.cast_pos.mpr (maxActions_pos (A := A))
    have hA2 : (2 : ℝ) ≤ (maxActions A : ℝ) := by exact_mod_cast hAmax
    have heApos : 0 < Real.exp 1 * (maxActions A : ℝ) := mul_pos (Real.exp_pos 1) hApos
    have hratio_lt1 : ε / (3 * T₁) < 1 := (div_lt_one (by positivity)).mpr h3T₁
    have hrpow_lt1 : (ε / (3 * T₁)) ^ (1 + ν) < 1 :=
      Real.rpow_lt_one (by positivity) hratio_lt1 (by linarith)
    have he1 : (1 : ℝ) ≤ Real.exp 1 := Real.one_le_exp zero_le_one
    have hδ_mem : δ ∈ Set.Ioc 0 1 := ⟨by dsimp [δ]; positivity, by
      dsimp [δ]; rw [div_le_one heApos]; exact hrpow_lt1.le.trans (by nlinarith)⟩
    have hβ_hi : β₀ ≤ betaChoice R (Fintype.card ι) (maxActions A) ε (rChoice ν) δ :=
      hβ₀.2.trans (beta_poly_le_betaChoice_inv R hRpos hAmax hε0 hν hT₁_pos)
    have hlog_pos : 0 < Real.log (3 * T₁ / ε) := Real.log_pos ((one_lt_div hε0).mpr h3T₁)
    have hmax_log : max 0 (Real.log (3 * T₁ / ε)) = Real.log (3 * T₁ / ε) :=
      max_eq_right hlog_pos.le
    let A_lo : ℝ := ((1 - η) / ((1 - 2 * rChoice ν) * β₀) * Real.log (3 * T₁ / ε) +
      (1 + k₀ : ℝ) ^ (1 - η)) ^ (1 / (1 - η)) - (k₀ : ℝ)
    let A_hi : ℝ := (xiChoice ν / (1 - 2 * rChoice ν) * ((1 - η) / β₀) * Real.log (3 * T₁ / ε) +
      (1 + k₀ : ℝ) ^ (1 - η)) ^ (1 / (1 - η)) - (k₀ : ℝ)
    have h1k0 : (0 : ℝ) < 1 + (k₀ : ℝ) := by positivity
    have hA_lo_gt1 : 1 < A_lo := by
      have hterm : 0 < (1 - η) / ((1 - 2 * rChoice ν) * β₀) * Real.log (3 * T₁ / ε) :=
        mul_pos (div_pos h1mη (mul_pos h12r hβ₀.1)) hlog_pos
      have hlt := Real.rpow_lt_rpow (by positivity)
        (lt_add_of_pos_left ((1 + k₀ : ℝ) ^ (1 - η)) hterm) (div_pos zero_lt_one h1mη)
      rw [← Real.rpow_mul h1k0.le, mul_one_div_cancel h1mη.ne', Real.rpow_one] at hlt
      dsimp [A_lo]; linarith
    let K_lo : ℝ := A_lo - 1
    have hK_lo_pos : 0 < K_lo := by dsimp [K_lo]; linarith
    let K : ℕ := Nat.ceil K_lo
    have hK_ge : K_lo ≤ (K : ℝ) := Nat.le_ceil K_lo
    have hK_lt : (K : ℝ) < K_lo + 1 := Nat.ceil_lt_add_one hK_lo_pos.le
    have hK_le_Alo : (K : ℝ) ≤ A_lo := by dsimp [K_lo] at hK_lt; linarith
    have hAlo_le_Ahi : A_lo ≤ A_hi := by
      have hxi : 1 < xiChoice ν := (xiChoice_mem hν).1.1
      have hcoef : (1 - η) / ((1 - 2 * rChoice ν) * β₀) ≤
          xiChoice ν / (1 - 2 * rChoice ν) * ((1 - η) / β₀) := by
        have heq : (1 - η) / ((1 - 2 * rChoice ν) * β₀) =
            1 / (1 - 2 * rChoice ν) * ((1 - η) / β₀) := by
          field_simp [h12r.ne', hβ₀.1.ne']
        rw [heq]
        exact mul_le_mul_of_nonneg_right
          (div_le_div_of_nonneg_right hxi.le h12r.le) (div_nonneg h1mη.le hβ₀.1.le)
      have hm := mul_le_mul_of_nonneg_right hcoef hlog_pos.le
      have hsum_nn : 0 ≤ (1 - η) / ((1 - 2 * rChoice ν) * β₀) * Real.log (3 * T₁ / ε) +
          (1 + k₀ : ℝ) ^ (1 - η) :=
        add_nonneg (mul_nonneg (div_nonneg h1mη.le (mul_nonneg h12r.le hβ₀.1.le)) hlog_pos.le)
          (Real.rpow_nonneg h1k0.le _)
      have hpow := Real.rpow_le_rpow hsum_nn
        (add_le_add hm le_rfl) (div_pos zero_lt_one h1mη).le
      dsimp [A_lo, A_hi]
      exact sub_le_sub_right hpow (k₀ : ℝ)
    have hgood : IsDeltaGood δ K π :=
      lemUpperBoundFull_invPoly_of_choice hRpos hAmax hε0 hε1 hεR hν hη h3T₁ ⟨hβ₀.1, hβ_hi⟩
        hβ_seq hproc'
        hinit (hK_le_Alo.trans hAlo_le_Ahi)
    have hα_seq' : ∀ k, α (k + 1) = (β₀ / ((k + 1 + k₀ : ℝ) ^ η)) /
        timescaleSep R (rChoice ν) (tauChoice (Fintype.card ι) (maxActions A) (rChoice ν) ε) :=
      fun k ↦ by rw [hα_seq k, hβ_seq k, ← hτ_eq, timescaleSep_eq_gAlphaBetaChoice]
    have hNG : ∫ ω, nashGap R (π K ω) ∂μ ≤ ε := by
      refine lemNGBoundPartial_invPoly hR hRpos hAmax hr hε0 hε1.le hεR hδ_mem ⟨hβ₀.1, hβ_hi⟩
        hη hk₀ hβ_seq hα_seq' hproc' hint0 hgood ?_
      have hK_ge' : A_lo - 1 ≤ (K : ℝ) := hK_ge
      dsimp only [A_lo] at hK_ge'
      rw [← hmax_log] at hK_ge'
      dsimp only [T₁] at hK_ge'
      rw [hτ_eq] at hK_ge'
      exact hK_ge'
    have hK_le' : (K : ℝ) ≤ A_lo := hK_le_Alo
    dsimp only [A_lo] at hK_le'
    rw [← hmax_log] at hK_le'
    exact ⟨K, hK_le', hNG⟩

/-- Repaired `\label{ThmMinInfoPoly}(b)`: minimal-information complexity with inverse-polynomial
stepsize `β (k + 1) = β₀ / (k + 1 + k₀)^η`, repairing the omitted `(max 1 T₁)^(1 + ν)`,
`(1 + k₀)^(1 - η)`, and `k₀ ≥ (2 η / ((1 - 2 r) β₀))^(1 / (1 - η))` dependencies. -/
theorem thmMinInfoPoly_invPoly [Fintype ι] [Nonempty ι] [DecidableEq ι]
    [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)] [∀ i, DecidableEq (A i)]
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℕ mΩ} {R : Matrix (Σ i, A i) (Σ i, A i) ℝ}
    (hR : IsZeroSumPolymatrixGame R) (hRpos : 0 < ‖R‖) (hAmax : 2 ≤ maxActions A)
    {ε ν η : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (hεR : ε ≤ 4 * ‖R‖ ^ 2)
    (hν : 0 < ν) (hη : η ∈ Set.Ioo 0 1)
    {k₀ : ℕ} {α β : ℕ → ℝ} {π q : ℕ → Ω → (∀ i, A i → ℝ)} {act : ℕ → Ω → (∀ i, A i)}
    (hinit : ∀ ω i (a : A i), (maxActions A : ℝ)⁻¹ ≤ π 0 ω i a)
    (hint0 : Integrable (fun ω ↦ qLyap R (π 0 ω) (q 0 ω)) μ)
    (hproc : IsAlgPartialProcess μ ℱ R
      (gTauChoice ν * ε / ((Fintype.card ι : ℝ) * Real.log (maxActions A))) α β π q act)
    (hβ_seq : ∀ k, β (k + 1) =
      (g1Choice ν * ε ^ (8 + ν) /
        ((maxActions A : ℝ) ^ 6 * (Fintype.card ι : ℝ) ^ 8 * ‖R‖ ^ 6 *
          (max 1 (∫ ω, totLyap R
            (gTauChoice ν * ε / ((Fintype.card ι : ℝ) * Real.log (maxActions A)))
            (π 0 ω) (q 0 ω) ∂μ)) ^ (1 + ν))) / ((k + 1 + k₀ : ℝ) ^ η))
    (hk₀ : (2 * η / ((1 - 2 * rChoice ν) *
        (g1Choice ν * ε ^ (8 + ν) /
          ((maxActions A : ℝ) ^ 6 * (Fintype.card ι : ℝ) ^ 8 * ‖R‖ ^ 6 *
            (max 1 (∫ ω, totLyap R
              (gTauChoice ν * ε / ((Fintype.card ι : ℝ) * Real.log (maxActions A)))
              (π 0 ω) (q 0 ω) ∂μ)) ^ (1 + ν))))) ^ (1 / (1 - η)) ≤ (k₀ : ℝ))
    (hα_seq : ∀ k, α (k + 1) = β (k + 1) / (gAlphaBetaChoice ν *
      (gTauChoice ν * ε / ((Fintype.card ι : ℝ) * Real.log (maxActions A))) ^ 3 / ‖R‖ ^ 2)) :
    ∃ K : ℕ,
      (K : ℝ) ≤ ((1 - η) * (maxActions A : ℝ) ^ 6 * (Fintype.card ι : ℝ) ^ 8 * ‖R‖ ^ 6 *
          (max 1 (∫ ω, totLyap R
            (gTauChoice ν * ε / ((Fintype.card ι : ℝ) * Real.log (maxActions A)))
            (π 0 ω) (q 0 ω) ∂μ)) ^ (1 + ν) / (g3Choice ν * ε ^ (8 + ν)) *
          max 0 (Real.log (3 * (∫ ω, totLyap R
            (gTauChoice ν * ε / ((Fintype.card ι : ℝ) * Real.log (maxActions A)))
            (π 0 ω) (q 0 ω) ∂μ) / ε)) + (1 + k₀ : ℝ) ^ (1 - η)) ^ (1 / (1 - η)) - (k₀ : ℝ) ∧
      ∫ ω, nashGap R (π K ω) ∂μ ≤ ε := by
  let τ : ℝ := gTauChoice ν * ε / ((Fintype.card ι : ℝ) * Real.log (maxActions A))
  let T₁ : ℝ := ∫ ω, totLyap R τ (π 0 ω) (q 0 ω) ∂μ
  let β₀ : ℝ := g1Choice ν * ε ^ (8 + ν) /
    ((maxActions A : ℝ) ^ 6 * (Fintype.card ι : ℝ) ^ 8 * ‖R‖ ^ 6 * (max 1 T₁) ^ (1 + ν))
  have hApos : (0 : ℝ) < (maxActions A : ℝ) := Nat.cast_pos.mpr (maxActions_pos (A := A))
  have hNpos : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hg1 : 0 < g1Choice ν := g1Choice_pos hν
  have hβ₀_pos : 0 < β₀ := by dsimp [β₀]; positivity
  obtain ⟨K, hK, hNG⟩ := thmMinInfoPoly_invPoly_of_le hR hRpos hAmax hε0 hε1 hεR hν hη hinit hint0
    hproc (Set.right_mem_Ioc.mpr hβ₀_pos) hβ_seq hk₀ hα_seq
  have hr := rChoice_mem hν
  have h12r : 0 < 1 - 2 * rChoice ν := by linarith [hr.2]
  have hTmax : 0 < max 1 T₁ := lt_of_lt_of_le zero_lt_one (le_max_left 1 T₁)
  have hcoef_eq : (1 - η) / ((1 - 2 * rChoice ν) * β₀) =
      (1 - η) * (maxActions A : ℝ) ^ 6 * (Fintype.card ι : ℝ) ^ 8 * ‖R‖ ^ 6 *
        (max 1 T₁) ^ (1 + ν) / (g3Choice ν * ε ^ (8 + ν)) := by
    dsimp only [β₀]
    rw [g3Choice_def]
    field_simp [h12r.ne', hg1.ne', hε0.ne', hApos.ne', hNpos.ne', hRpos.ne', hTmax.ne']
  refine ⟨K, hK.trans_eq ?_, hNG⟩
  rw [hcoef_eq]

end MinInfoPoly

/-! ### 3. Two-Player Minimal-Information Complexity (`ThmMinInfo`) -/

section TwoPlayerMinInfo

universe u

lemma inv_maxActions_le_uniformProfile {ι : Type*} {A : ι → Type*}
    [Fintype ι] [Nonempty ι] [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]
    (i : ι) (a : A i) :
    (maxActions A : ℝ)⁻¹ ≤ uniformProfile (A := A) i a := by
  rw [uniformProfile_apply]
  exact inv_anti₀ (Nat.cast_pos.mpr Fintype.card_pos)
    (Nat.cast_le.mpr (card_le_maxActions i))

/-- Repaired `\label{ThmMinInfo}(a)`: two-player zero-sum minimal-information complexity with
constant stepsize. -/
theorem thmMinInfo_const {B₁ B₂ : Type u}
    [Fintype B₁] [Nonempty B₁] [DecidableEq B₁]
    [Fintype B₂] [Nonempty B₂] [DecidableEq B₂]
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℕ mΩ} {Rbar : Matrix B₁ B₂ ℝ} (hRbar : ∀ a b, |Rbar a b| ≤ 1)
    (hAmax : 2 ≤ max (Fintype.card B₁) (Fintype.card B₂)) (hRnorm : 0 < ‖Rbar‖)
    {ε ν : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (hεR : ε ≤ 4 * ‖Rbar‖ ^ 2) (hν : 0 < ν)
    {α β : ℕ → ℝ} {π q : ℕ → Ω → (∀ i : Fin 2, TwoPlayerAction B₁ B₂ i → ℝ)}
    {act : ℕ → Ω → (∀ i : Fin 2, TwoPlayerAction B₁ B₂ i)}
    (hinit : ∀ ω, π 0 ω = uniformProfile (A := TwoPlayerAction B₁ B₂))
    (hint0 : Integrable (fun ω ↦ qLyap (twoPlayerBlockMatrix Rbar) (π 0 ω) (q 0 ω)) μ)
    (hproc : IsAlgPartialProcess μ ℱ (twoPlayerBlockMatrix Rbar)
      (twoPlayerGTau ν * ε / Real.log (max (Fintype.card B₁) (Fintype.card B₂))) α β π q act)
    (hβ_seq : ∀ k, β (k + 1) =
      twoPlayerG1 ν * ε ^ (8 + ν) /
        ((max (Fintype.card B₁) (Fintype.card B₂) : ℝ) ^ 7 * ‖Rbar‖ ^ 6 *
          (max 1 (∫ ω, totLyap (twoPlayerBlockMatrix Rbar)
            (twoPlayerGTau ν * ε / Real.log (max (Fintype.card B₁) (Fintype.card B₂)))
            (π 0 ω) (q 0 ω) ∂μ)) ^ (1 + ν)))
    (hα_seq : ∀ k, α (k + 1) = β (k + 1) / (gAlphaBetaChoice ν *
      (twoPlayerGTau ν * ε / Real.log (max (Fintype.card B₁) (Fintype.card B₂))) ^ 3 /
        ‖Rbar‖ ^ 2)) :
    ∃ K : ℕ,
      (K : ℝ) ≤ (max (Fintype.card B₁) (Fintype.card B₂) : ℝ) ^ 7 * ‖Rbar‖ ^ 6 *
          (max 1 (∫ ω, totLyap (twoPlayerBlockMatrix Rbar)
            (twoPlayerGTau ν * ε / Real.log (max (Fintype.card B₁) (Fintype.card B₂)))
            (π 0 ω) (q 0 ω) ∂μ)) ^ (1 + ν) / (twoPlayerG2 ν * ε ^ (8 + ν)) *
          max 0 (Real.log (3 * (∫ ω, totLyap (twoPlayerBlockMatrix Rbar)
            (twoPlayerGTau ν * ε / Real.log (max (Fintype.card B₁) (Fintype.card B₂)))
            (π 0 ω) (q 0 ω) ∂μ) / ε)) ∧
      ∫ ω, nashGap (twoPlayerBlockMatrix Rbar) (π K ω) ∂μ ≤ ε := by
  classical
  let R := twoPlayerBlockMatrix Rbar
  have hR := isZeroSumPolymatrixGame_twoPlayerBlockMatrix Rbar hRbar
  have hA : 2 ≤ maxActions (TwoPlayerAction B₁ B₂) := by rwa [maxActions_twoPlayerAction]
  have hRn : 0 < ‖R‖ := by simpa [R, l2_opNorm_twoPlayerBlockMatrix] using hRnorm
  have hεR' : ε ≤ 4 * ‖R‖ ^ 2 := by simpa [R, l2_opNorm_twoPlayerBlockMatrix] using hεR
  have hτ_eq : twoPlayerGTau ν * ε / Real.log (max (Fintype.card B₁) (Fintype.card B₂)) =
      gTauChoice ν * ε /
        ((Fintype.card (Fin 2) : ℝ) * Real.log (maxActions (TwoPlayerAction B₁ B₂))) := by
    rw [maxActions_twoPlayerAction, twoPlayerGTau_def, Fintype.card_fin]
    push_cast; ring
  let T₁ : ℝ := ∫ ω, totLyap R (gTauChoice ν * ε /
    ((Fintype.card (Fin 2) : ℝ) * Real.log (maxActions (TwoPlayerAction B₁ B₂))))
    (π 0 ω) (q 0 ω) ∂μ
  let AmaxR : ℝ := (max (Fintype.card B₁) (Fintype.card B₂) : ℝ)
  have hA2 : (2 : ℝ) ≤ AmaxR := by
    rw [show AmaxR = ((max (Fintype.card B₁) (Fintype.card B₂) : ℕ) : ℝ) by
      dsimp [AmaxR]; rw [Nat.cast_max]]
    exact_mod_cast hAmax
  have hA1 : (1 : ℝ) ≤ AmaxR := by linarith
  let β₀ : ℝ := twoPlayerG1 ν * ε ^ (8 + ν) /
    (AmaxR ^ 7 * ‖Rbar‖ ^ 6 * (max 1 T₁) ^ (1 + ν))
  have hβ₀_pos : 0 < β₀ := by
    have := twoPlayerG1_pos hν; have hT : 0 < max 1 T₁ := by positivity
    dsimp [β₀]; positivity
  have hβ₀_le : β₀ ≤ g1Choice ν * ε ^ (8 + ν) /
      ((maxActions (TwoPlayerAction B₁ B₂) : ℝ) ^ 6 * (Fintype.card (Fin 2) : ℝ) ^ 8 * ‖R‖ ^ 6 *
        (max 1 T₁) ^ (1 + ν)) := by
    have hA67 : AmaxR ^ 6 ≤ AmaxR ^ 7 := pow_le_pow_right₀ hA1 (by norm_num)
    have hTpos : 0 < max 1 T₁ := lt_of_lt_of_le zero_lt_one (le_max_left 1 T₁)
    have heq : g1Choice ν * ε ^ (8 + ν) /
        ((maxActions (TwoPlayerAction B₁ B₂) : ℝ) ^ 6 * (Fintype.card (Fin 2) : ℝ) ^ 8 * ‖R‖ ^ 6 *
          (max 1 T₁) ^ (1 + ν)) =
        twoPlayerG1 ν * ε ^ (8 + ν) / (AmaxR ^ 6 * ‖Rbar‖ ^ 6 * (max 1 T₁) ^ (1 + ν)) := by
      rw [maxActions_twoPlayerAction, l2_opNorm_twoPlayerBlockMatrix, Fintype.card_fin,
        twoPlayerG1_def]
      push_cast; ring
    rw [heq]
    dsimp [β₀]
    refine div_le_div_of_nonneg_left (by have := twoPlayerG1_pos hν; positivity) (by positivity) ?_
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hA67 (by positivity))
      (Real.rpow_nonneg hTpos.le _)
  have hinit' : ∀ ω i (a : TwoPlayerAction B₁ B₂ i),
      (maxActions (TwoPlayerAction B₁ B₂) : ℝ)⁻¹ ≤ π 0 ω i a := fun ω i a ↦ by
    rw [hinit ω]; exact inv_maxActions_le_uniformProfile i a
  have hproc' : IsAlgPartialProcess μ ℱ R (gTauChoice ν * ε /
      ((Fintype.card (Fin 2) : ℝ) * Real.log (maxActions (TwoPlayerAction B₁ B₂))))
      α β π q act := by simpa only [← hτ_eq] using hproc
  have hβ_seq' : ∀ k, β (k + 1) = β₀ := fun k ↦ by
    simpa only [β₀, AmaxR, T₁, R, ← hτ_eq] using hβ_seq k
  have hα_seq' : ∀ k, α (k + 1) = β (k + 1) / (gAlphaBetaChoice ν * (gTauChoice ν * ε /
      ((Fintype.card (Fin 2) : ℝ) * Real.log (maxActions (TwoPlayerAction B₁ B₂)))) ^ 3 /
      ‖R‖ ^ 2) := fun k ↦ by
    simpa only [← hτ_eq, R, l2_opNorm_twoPlayerBlockMatrix] using hα_seq k
  obtain ⟨K, hK, hNG⟩ := thmMinInfoPoly_const_of_le hR hRn hA hε0 hε1 hεR' hν hinit' hint0 hproc'
    ⟨hβ₀_pos, hβ₀_le⟩ hβ_seq' hα_seq'
  have hr := rChoice_mem hν
  have h12r : 0 < 1 - 2 * rChoice ν := by linarith [hr.2]
  have hg1 : 0 < g1Choice ν := g1Choice_pos hν
  have hApos : 0 < AmaxR := by linarith
  have hTmax : 0 < max 1 T₁ := lt_of_lt_of_le zero_lt_one (le_max_left 1 T₁)
  have hT₁_eq : T₁ = ∫ ω, totLyap (twoPlayerBlockMatrix Rbar)
      (twoPlayerGTau ν * ε / Real.log (max (Fintype.card B₁) (Fintype.card B₂)))
      (π 0 ω) (q 0 ω) ∂μ := by
    dsimp only [T₁, R]
    simp_rw [← hτ_eq]
  have hcoef_eq : 2 / ((1 - 2 * rChoice ν) * β₀) =
      (max (Fintype.card B₁) (Fintype.card B₂) : ℝ) ^ 7 * ‖Rbar‖ ^ 6 * (max 1 T₁) ^ (1 + ν) /
        (twoPlayerG2 ν * ε ^ (8 + ν)) := by
    dsimp only [β₀, AmaxR] at hApos ⊢
    rw [twoPlayerG2_def, g2Choice_def, twoPlayerG1_def]
    field_simp [h12r.ne', hg1.ne', hε0.ne', hApos.ne', hRnorm.ne', hTmax.ne']
  refine ⟨K, hK.trans_eq ?_, hNG⟩
  rw [hcoef_eq, hT₁_eq]
  simp_rw [← hτ_eq]

/-- Repaired `\label{ThmMinInfo}(b)`: two-player zero-sum minimal-information complexity with
inverse-polynomial stepsize. -/
theorem thmMinInfo_invPoly {B₁ B₂ : Type u}
    [Fintype B₁] [Nonempty B₁] [DecidableEq B₁]
    [Fintype B₂] [Nonempty B₂] [DecidableEq B₂]
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℕ mΩ} {Rbar : Matrix B₁ B₂ ℝ} (hRbar : ∀ a b, |Rbar a b| ≤ 1)
    (hAmax : 2 ≤ max (Fintype.card B₁) (Fintype.card B₂)) (hRnorm : 0 < ‖Rbar‖)
    {ε ν η : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (hεR : ε ≤ 4 * ‖Rbar‖ ^ 2)
    (hν : 0 < ν) (hη : η ∈ Set.Ioo 0 1)
    {k₀ : ℕ} {α β : ℕ → ℝ} {π q : ℕ → Ω → (∀ i : Fin 2, TwoPlayerAction B₁ B₂ i → ℝ)}
    {act : ℕ → Ω → (∀ i : Fin 2, TwoPlayerAction B₁ B₂ i)}
    (hinit : ∀ ω, π 0 ω = uniformProfile (A := TwoPlayerAction B₁ B₂))
    (hint0 : Integrable (fun ω ↦ qLyap (twoPlayerBlockMatrix Rbar) (π 0 ω) (q 0 ω)) μ)
    (hproc : IsAlgPartialProcess μ ℱ (twoPlayerBlockMatrix Rbar)
      (twoPlayerGTau ν * ε / Real.log (max (Fintype.card B₁) (Fintype.card B₂))) α β π q act)
    (hβ_seq : ∀ k, β (k + 1) =
      (twoPlayerG1 ν * ε ^ (8 + ν) /
        ((max (Fintype.card B₁) (Fintype.card B₂) : ℝ) ^ 7 * ‖Rbar‖ ^ 6 *
          (max 1 (∫ ω, totLyap (twoPlayerBlockMatrix Rbar)
            (twoPlayerGTau ν * ε / Real.log (max (Fintype.card B₁) (Fintype.card B₂)))
            (π 0 ω) (q 0 ω) ∂μ)) ^ (1 + ν))) / ((k + 1 + k₀ : ℝ) ^ η))
    (hk₀ : (2 * η / ((1 - 2 * rChoice ν) *
        (twoPlayerG1 ν * ε ^ (8 + ν) /
          ((max (Fintype.card B₁) (Fintype.card B₂) : ℝ) ^ 7 * ‖Rbar‖ ^ 6 *
            (max 1 (∫ ω, totLyap (twoPlayerBlockMatrix Rbar)
              (twoPlayerGTau ν * ε / Real.log (max (Fintype.card B₁) (Fintype.card B₂)))
              (π 0 ω) (q 0 ω) ∂μ)) ^ (1 + ν))))) ^ (1 / (1 - η)) ≤ (k₀ : ℝ))
    (hα_seq : ∀ k, α (k + 1) = β (k + 1) / (gAlphaBetaChoice ν *
      (twoPlayerGTau ν * ε / Real.log (max (Fintype.card B₁) (Fintype.card B₂))) ^ 3 /
        ‖Rbar‖ ^ 2)) :
    ∃ K : ℕ,
      (K : ℝ) ≤ ((1 - η) * (max (Fintype.card B₁) (Fintype.card B₂) : ℝ) ^ 7 * ‖Rbar‖ ^ 6 *
          (max 1 (∫ ω, totLyap (twoPlayerBlockMatrix Rbar)
            (twoPlayerGTau ν * ε / Real.log (max (Fintype.card B₁) (Fintype.card B₂)))
            (π 0 ω) (q 0 ω) ∂μ)) ^ (1 + ν) / (twoPlayerG3 ν * ε ^ (8 + ν)) *
          max 0 (Real.log (3 * (∫ ω, totLyap (twoPlayerBlockMatrix Rbar)
            (twoPlayerGTau ν * ε / Real.log (max (Fintype.card B₁) (Fintype.card B₂)))
            (π 0 ω) (q 0 ω) ∂μ) / ε)) + (1 + k₀ : ℝ) ^ (1 - η)) ^ (1 / (1 - η)) - (k₀ : ℝ) ∧
      ∫ ω, nashGap (twoPlayerBlockMatrix Rbar) (π K ω) ∂μ ≤ ε := by
  classical
  let R := twoPlayerBlockMatrix Rbar
  have hR := isZeroSumPolymatrixGame_twoPlayerBlockMatrix Rbar hRbar
  have hA : 2 ≤ maxActions (TwoPlayerAction B₁ B₂) := by rwa [maxActions_twoPlayerAction]
  have hRn : 0 < ‖R‖ := by simpa [R, l2_opNorm_twoPlayerBlockMatrix] using hRnorm
  have hεR' : ε ≤ 4 * ‖R‖ ^ 2 := by simpa [R, l2_opNorm_twoPlayerBlockMatrix] using hεR
  have hτ_eq : twoPlayerGTau ν * ε / Real.log (max (Fintype.card B₁) (Fintype.card B₂)) =
      gTauChoice ν * ε /
        ((Fintype.card (Fin 2) : ℝ) * Real.log (maxActions (TwoPlayerAction B₁ B₂))) := by
    rw [maxActions_twoPlayerAction, twoPlayerGTau_def, Fintype.card_fin]
    push_cast; ring
  let T₁ : ℝ := ∫ ω, totLyap R (gTauChoice ν * ε /
    ((Fintype.card (Fin 2) : ℝ) * Real.log (maxActions (TwoPlayerAction B₁ B₂))))
    (π 0 ω) (q 0 ω) ∂μ
  let AmaxR : ℝ := (max (Fintype.card B₁) (Fintype.card B₂) : ℝ)
  have hA2 : (2 : ℝ) ≤ AmaxR := by
    rw [show AmaxR = ((max (Fintype.card B₁) (Fintype.card B₂) : ℕ) : ℝ) by
      dsimp [AmaxR]; rw [Nat.cast_max]]
    exact_mod_cast hAmax
  have hA1 : (1 : ℝ) ≤ AmaxR := by linarith
  let β₀ : ℝ := twoPlayerG1 ν * ε ^ (8 + ν) /
    (AmaxR ^ 7 * ‖Rbar‖ ^ 6 * (max 1 T₁) ^ (1 + ν))
  have hβ₀_pos : 0 < β₀ := by
    have := twoPlayerG1_pos hν; have hT : 0 < max 1 T₁ := by positivity
    dsimp [β₀]; positivity
  have hβ₀_le : β₀ ≤ g1Choice ν * ε ^ (8 + ν) /
      ((maxActions (TwoPlayerAction B₁ B₂) : ℝ) ^ 6 * (Fintype.card (Fin 2) : ℝ) ^ 8 * ‖R‖ ^ 6 *
        (max 1 T₁) ^ (1 + ν)) := by
    have hA67 : AmaxR ^ 6 ≤ AmaxR ^ 7 := pow_le_pow_right₀ hA1 (by norm_num)
    have hTpos : 0 < max 1 T₁ := lt_of_lt_of_le zero_lt_one (le_max_left 1 T₁)
    have heq : g1Choice ν * ε ^ (8 + ν) /
        ((maxActions (TwoPlayerAction B₁ B₂) : ℝ) ^ 6 * (Fintype.card (Fin 2) : ℝ) ^ 8 * ‖R‖ ^ 6 *
          (max 1 T₁) ^ (1 + ν)) =
        twoPlayerG1 ν * ε ^ (8 + ν) / (AmaxR ^ 6 * ‖Rbar‖ ^ 6 * (max 1 T₁) ^ (1 + ν)) := by
      rw [maxActions_twoPlayerAction, l2_opNorm_twoPlayerBlockMatrix, Fintype.card_fin,
        twoPlayerG1_def]
      push_cast; ring
    rw [heq]
    dsimp [β₀]
    refine div_le_div_of_nonneg_left (by have := twoPlayerG1_pos hν; positivity) (by positivity) ?_
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hA67 (by positivity))
      (Real.rpow_nonneg hTpos.le _)
  have hinit' : ∀ ω i (a : TwoPlayerAction B₁ B₂ i),
      (maxActions (TwoPlayerAction B₁ B₂) : ℝ)⁻¹ ≤ π 0 ω i a := fun ω i a ↦ by
    rw [hinit ω]; exact inv_maxActions_le_uniformProfile i a
  have hproc' : IsAlgPartialProcess μ ℱ R (gTauChoice ν * ε /
      ((Fintype.card (Fin 2) : ℝ) * Real.log (maxActions (TwoPlayerAction B₁ B₂))))
      α β π q act := by simpa only [← hτ_eq] using hproc
  have hβ_seq' : ∀ k, β (k + 1) = β₀ / ((k + 1 + k₀ : ℝ) ^ η) := fun k ↦ by
    simpa only [β₀, AmaxR, T₁, R, ← hτ_eq] using hβ_seq k
  have hk₀' : (2 * η / ((1 - 2 * rChoice ν) * β₀)) ^ (1 / (1 - η)) ≤ (k₀ : ℝ) := by
    simpa only [β₀, AmaxR, T₁, R, ← hτ_eq] using hk₀
  have hα_seq' : ∀ k, α (k + 1) = β (k + 1) / (gAlphaBetaChoice ν * (gTauChoice ν * ε /
      ((Fintype.card (Fin 2) : ℝ) * Real.log (maxActions (TwoPlayerAction B₁ B₂)))) ^ 3 /
      ‖R‖ ^ 2) := fun k ↦ by
    simpa only [← hτ_eq, R, l2_opNorm_twoPlayerBlockMatrix] using hα_seq k
  obtain ⟨K, hK, hNG⟩ := thmMinInfoPoly_invPoly_of_le hR hRn hA hε0 hε1 hεR' hν hη hinit' hint0
    hproc' ⟨hβ₀_pos, hβ₀_le⟩ hβ_seq' hk₀' hα_seq'
  have hr := rChoice_mem hν
  have h12r : 0 < 1 - 2 * rChoice ν := by linarith [hr.2]
  have hg1 : 0 < g1Choice ν := g1Choice_pos hν
  have hApos : 0 < AmaxR := by linarith
  have hTmax : 0 < max 1 T₁ := lt_of_lt_of_le zero_lt_one (le_max_left 1 T₁)
  have hT₁_eq : T₁ = ∫ ω, totLyap (twoPlayerBlockMatrix Rbar)
      (twoPlayerGTau ν * ε / Real.log (max (Fintype.card B₁) (Fintype.card B₂)))
      (π 0 ω) (q 0 ω) ∂μ := by
    dsimp only [T₁, R]
    simp_rw [← hτ_eq]
  have hcoef_eq : (1 - η) / ((1 - 2 * rChoice ν) * β₀) =
      (1 - η) * (max (Fintype.card B₁) (Fintype.card B₂) : ℝ) ^ 7 * ‖Rbar‖ ^ 6 *
        (max 1 T₁) ^ (1 + ν) / (twoPlayerG3 ν * ε ^ (8 + ν)) := by
    dsimp only [β₀, AmaxR] at hApos ⊢
    rw [twoPlayerG3_def, g3Choice_def, twoPlayerG1_def]
    field_simp [h12r.ne', hg1.ne', hε0.ne', hApos.ne', hRnorm.ne', hTmax.ne']
  refine ⟨K, hK.trans_eq ?_, hNG⟩
  rw [hcoef_eq, hT₁_eq]
  simp_rw [← hτ_eq]

end TwoPlayerMinInfo

end

end Papers.arxiv_2407_20128

end
