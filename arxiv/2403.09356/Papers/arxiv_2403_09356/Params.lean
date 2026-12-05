module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tongtong Li, Guohuan Qiu, "Very weak
   solutions of the Dirichlet problem for 2-Hessian equation", arXiv:2403.09356,
   https://arxiv.org/abs/2403.09356, DOI: https://doi.org/10.1016/j.jde.2025.113577. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.MetricSpace.Holder
public import Mathlib.Topology.UniformSpace.UniformConvergence

import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Iteration Parameters and $C^{1,\alpha}$ Convergence Tools

This module formalizes the convex-integration parameter sequences, parameter-selection inequalities,
Hölder interpolation estimate, and telescoping $C^{1,\alpha}$ uniform limit theorem used in the
construction of very weak solutions for the 2-Hessian Dirichlet problem.

## Main declarations

- **Amplitude and frequency sequences**:
  `Papers.«arxiv-2403.09356».deltaSeq`, `Papers.«arxiv-2403.09356».lambdaSeq`,
  `Papers.«arxiv-2403.09356».stepFreq`, along with their defining equations (`_def`,
  `@[simp, grind =] _apply`), positivity, decay, monotonicity, and exact geometric step-ratio
  identity (`Papers.«arxiv-2403.09356».stepFreq_div_succ`).
- **Parameter selection**:
  `Papers.«arxiv-2403.09356».exists_iteration_params_holder` (for general Hölder exponent
  `β ∈ (0, 1]`, `α < min (β / 2) (1 / (1 + 2 * Nstar))`) and its specialization at `β = 1`,
  `Papers.«arxiv-2403.09356».exists_iteration_params`, producing `a > 1`, `1 < b < 2`,
  `c > Nstar + 1 / 2` with `c * α < 1 / 2` satisfying all stagewise amplitude, frequency,
  mollification-length, cut-off, and summability estimates simultaneously for all `q : ℕ`.
- **Hölder interpolation and $C^{1,\alpha}$ limit passage**:
  `Papers.«arxiv-2403.09356».holderOnWith_interpolate_of_lipschitzOnWith` and
  `Papers.«arxiv-2403.09356».exists_c1alpha_limit`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2403.09356`):

- Section 3 (`\label{sec1}`, `\label{thm1}`, `\label{ineq*}`, `\label{ineq**}`, `\label{907}`,
  `\label{ineq901}`, `\label{ineq902}`, `\label{interp}`): `deltaSeq`, `lambdaSeq`, `stepFreq`,
  `exists_iteration_params_holder`, `exists_iteration_params`,
  `holderOnWith_interpolate_of_lipschitzOnWith`, `exists_c1alpha_limit`.
- Section 4, Step 4 (`\label{ineq999}`, `\label{ww1}`): cut-off length bounds in
  `exists_iteration_params_holder` and `exists_iteration_params`.

## Formalization notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2403_09356

open Filter Set Topology
open scoped NNReal ENNReal

/-! ### Amplitude and frequency sequences -/

/-- Stagewise amplitude sequence `δ_q = a ^ (-(b ^ q))` in the convex integration iteration. -/
def deltaSeq (a b : ℝ) (q : ℕ) : ℝ :=
  a ^ (-(b ^ q))

theorem deltaSeq_def (a b : ℝ) :
    deltaSeq a b = fun q ↦ a ^ (-(b ^ q)) := by
  funext q
  rw [deltaSeq]

@[simp, grind =]
theorem deltaSeq_apply (a b : ℝ) (q : ℕ) :
    deltaSeq a b q = a ^ (-(b ^ q)) := by
  rw [deltaSeq]

/-- Stagewise frequency sequence `λ_q = a ^ (c * b ^ q)` in the convex integration iteration. -/
def lambdaSeq (a b c : ℝ) (q : ℕ) : ℝ :=
  a ^ (c * b ^ q)

theorem lambdaSeq_def (a b c : ℝ) :
    lambdaSeq a b c = fun q ↦ a ^ (c * b ^ q) := by
  funext q
  rw [lambdaSeq]

@[simp, grind =]
theorem lambdaSeq_apply (a b c : ℝ) (q : ℕ) :
    lambdaSeq a b c q = a ^ (c * b ^ q) := by
  rw [lambdaSeq]

/-- Geometric intermediate frequency `μ_i = μ_0 ^ (1 - i / N_*) * μ_{N_*} ^ (i / N_*)`. -/
def stepFreq (mu0 muEnd : ℝ) (Nstar : ℕ) (i : ℕ) : ℝ :=
  mu0 ^ (1 - (i : ℝ) / (Nstar : ℝ)) * muEnd ^ ((i : ℝ) / (Nstar : ℝ))

theorem stepFreq_def (mu0 muEnd : ℝ) (Nstar : ℕ) :
    stepFreq mu0 muEnd Nstar = fun i : ℕ ↦
      mu0 ^ (1 - (i : ℝ) / (Nstar : ℝ)) * muEnd ^ ((i : ℝ) / (Nstar : ℝ)) := by
  funext i
  rw [stepFreq]

@[simp, grind =]
theorem stepFreq_apply (mu0 muEnd : ℝ) (Nstar i : ℕ) :
    stepFreq mu0 muEnd Nstar i =
      mu0 ^ (1 - (i : ℝ) / (Nstar : ℝ)) * muEnd ^ ((i : ℝ) / (Nstar : ℝ)) := by
  rw [stepFreq]

/-- The amplitude `deltaSeq a b q` is strictly positive when `0 < a`. -/
theorem deltaSeq_pos {a : ℝ} (ha : 0 < a) (b : ℝ) (q : ℕ) : 0 < deltaSeq a b q := by
  rw [deltaSeq_apply]
  exact Real.rpow_pos_of_pos ha _

/-- The frequency `lambdaSeq a b c q` is strictly positive when `0 < a`. -/
theorem lambdaSeq_pos {a : ℝ} (ha : 0 < a) (b c : ℝ) (q : ℕ) : 0 < lambdaSeq a b c q := by
  rw [lambdaSeq_apply]
  exact Real.rpow_pos_of_pos ha _

/-- When `1 ≤ a` and `0 ≤ b`, the amplitude `deltaSeq a b q` is at most `1`. -/
theorem deltaSeq_le_one {a b : ℝ} (ha : 1 ≤ a) (hb : 0 ≤ b) (q : ℕ) :
    deltaSeq a b q ≤ 1 := by
  rw [deltaSeq_apply]
  exact Real.rpow_le_one_of_one_le_of_nonpos ha (neg_nonpos.mpr (pow_nonneg hb _))

/-- When `1 < a` and `1 < b`, the amplitude sequence `deltaSeq a b` is strictly decreasing at each
step. -/
theorem deltaSeq_succ_lt {a b : ℝ} (ha : 1 < a) (hb : 1 < b) (q : ℕ) :
    deltaSeq a b (q + 1) < deltaSeq a b q := by
  rw [deltaSeq_apply, deltaSeq_apply]
  apply Real.rpow_lt_rpow_of_exponent_lt ha
  rw [neg_lt_neg_iff, pow_succ]
  exact lt_mul_of_one_lt_right (pow_pos (zero_lt_one.trans hb) q) hb

/-- When `1 < a` and `1 < b`, the amplitude sequence `deltaSeq a b` tends to `0`. -/
theorem deltaSeq_tendsto_zero {a b : ℝ} (ha : 1 < a) (hb : 1 < b) :
    Tendsto (deltaSeq a b) atTop (𝓝 0) := by
  have hpos : 0 < a := zero_lt_one.trans ha
  have hpow : Tendsto (fun q : ℕ ↦ a ^ (b ^ q)) atTop atTop :=
    (tendsto_rpow_atTop_of_base_gt_one a ha).comp (tendsto_pow_atTop_atTop_of_one_lt hb)
  refine (tendsto_inv_atTop_zero.comp hpow).congr fun q ↦ ?_
  simp [deltaSeq_apply, Real.rpow_neg hpos.le]

/-- Evaluating `stepFreq mu0 muEnd Nstar` at step `0` yields `mu0`. -/
theorem stepFreq_zero (mu0 muEnd : ℝ) (Nstar : ℕ) :
    stepFreq mu0 muEnd Nstar 0 = mu0 := by
  simp [stepFreq_apply]

/-- Evaluating `stepFreq mu0 muEnd Nstar` at step `Nstar` (`0 < Nstar`) yields `muEnd`. -/
theorem stepFreq_end (mu0 muEnd : ℝ) {Nstar : ℕ} (hN : 0 < Nstar) :
    stepFreq mu0 muEnd Nstar Nstar = muEnd := by
  have hN0 : (Nstar : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  simp [stepFreq_apply, div_self hN0]

/-- The intermediate frequency `stepFreq mu0 muEnd Nstar i` is strictly positive whenever `mu0`
and `muEnd` are strictly positive. -/
theorem stepFreq_pos {mu0 muEnd : ℝ} (hmu0 : 0 < mu0) (hmuEnd : 0 < muEnd) (Nstar i : ℕ) :
    0 < stepFreq mu0 muEnd Nstar i := by
  rw [stepFreq_apply]
  exact mul_pos (Real.rpow_pos_of_pos hmu0 _) (Real.rpow_pos_of_pos hmuEnd _)

/-- When `0 < mu0 ≤ muEnd`, the intermediate frequency `stepFreq mu0 muEnd Nstar` is monotone in the
step index. -/
theorem stepFreq_mono {mu0 muEnd : ℝ} (hmu0 : 0 < mu0) (hmu : mu0 ≤ muEnd) (Nstar : ℕ) :
    Monotone (stepFreq mu0 muEnd Nstar) := by
  have hmuEnd : 0 < muEnd := hmu0.trans_le hmu
  have hratio : 1 ≤ muEnd / mu0 := (one_le_div hmu0).mpr hmu
  have hrewrite : ∀ k : ℕ,
      stepFreq mu0 muEnd Nstar k = mu0 * (muEnd / mu0) ^ ((k : ℝ) / (Nstar : ℝ)) := by
    intro k
    rw [stepFreq_apply, Real.rpow_sub hmu0, Real.rpow_one, Real.div_rpow hmuEnd.le hmu0.le]
    ring
  intro i j hij
  rw [hrewrite i, hrewrite j]
  refine mul_le_mul_of_nonneg_left ?_ hmu0.le
  exact Real.rpow_le_rpow_of_exponent_le hratio
    (div_le_div_of_nonneg_right (Nat.cast_le.mpr hij) (Nat.cast_nonneg Nstar))

/-- Exact consecutive ratio identity for the geometric frequency sequence `stepFreq`: for
`0 < Nstar`, `0 < mu0`, and `0 < muEnd`,
`stepFreq mu0 muEnd Nstar i / stepFreq mu0 muEnd Nstar (i + 1) = (mu0 / muEnd) ^ (1 / Nstar)`. -/
theorem stepFreq_div_succ {mu0 muEnd : ℝ} {Nstar : ℕ} (hN : 0 < Nstar)
    (hmu0 : 0 < mu0) (hmuEnd : 0 < muEnd) (i : ℕ) :
    stepFreq mu0 muEnd Nstar i / stepFreq mu0 muEnd Nstar (i + 1) =
      (mu0 / muEnd) ^ (1 / (Nstar : ℝ)) := by
  have hN0 : (Nstar : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  rw [stepFreq_apply, stepFreq_apply]
  have hmu0_eq :
      mu0 ^ (1 - (i : ℝ) / Nstar) / mu0 ^ (1 - ((i + 1 : ℕ) : ℝ) / Nstar) =
        mu0 ^ (1 / (Nstar : ℝ)) := by
    rw [← Real.rpow_sub hmu0]
    congr 1
    push_cast
    ring
  have hmuEnd_eq :
      muEnd ^ ((i : ℝ) / Nstar) / muEnd ^ (((i + 1 : ℕ) : ℝ) / Nstar) =
        (muEnd ^ (1 / (Nstar : ℝ)))⁻¹ := by
    rw [← Real.rpow_sub hmuEnd, ← Real.rpow_neg hmuEnd.le]
    congr 1
    push_cast
    ring
  calc
    mu0 ^ (1 - (i : ℝ) / Nstar) * muEnd ^ ((i : ℝ) / Nstar) /
        (mu0 ^ (1 - ((i + 1 : ℕ) : ℝ) / Nstar) * muEnd ^ (((i + 1 : ℕ) : ℝ) / Nstar))
        = (mu0 ^ (1 - (i : ℝ) / Nstar) / mu0 ^ (1 - ((i + 1 : ℕ) : ℝ) / Nstar)) *
          (muEnd ^ ((i : ℝ) / Nstar) / muEnd ^ (((i + 1 : ℕ) : ℝ) / Nstar)) := by ring
    _ = mu0 ^ (1 / (Nstar : ℝ)) * (muEnd ^ (1 / (Nstar : ℝ)))⁻¹ := by
          rw [hmu0_eq, hmuEnd_eq]
    _ = mu0 ^ (1 / (Nstar : ℝ)) / muEnd ^ (1 / (Nstar : ℝ)) := (div_eq_mul_inv _ _).symm
    _ = (mu0 / muEnd) ^ (1 / (Nstar : ℝ)) := (Real.div_rpow hmu0.le hmuEnd.le _).symm

/-! ### Parameter selection theorems -/

private lemma mul_rpow_le_rpow_of_le {a B e1 e2 : ℝ} (ha : 0 < a) (hB : B ≤ a ^ (e2 - e1)) :
    B * a ^ e1 ≤ a ^ e2 := by
  calc
    B * a ^ e1 ≤ a ^ (e2 - e1) * a ^ e1 := by gcongr
    _ = a ^ ((e2 - e1) + e1) := (Real.rpow_add ha _ _).symm
    _ = a ^ e2 := by rw [sub_add_cancel]

/-- Parameter selection for the convex integration iteration with general Hölder exponent
`β ∈ (0, 1]` (for `A ∈ C^{0,β}` in Theorem 3.1): given `0 < Nstar`, `0 < β ≤ 1`,
`0 < α < min (β / 2) (1 / (1 + 2 * Nstar))`, `0 < σ ≤ 1 / 6`, `1 ≤ K, C_err, C_l, C_cut`, and
`0 < ε`, there exist `1 < a`, `1 < b < 2`, and `c > Nstar + 1 / 2` with `c * α < 1 / 2` such that
all stagewise amplitude, frequency, mollification-length (including `l ^ β`), lower-bound, cut-off,
and summability estimates hold for every `q : ℕ`. -/
theorem exists_iteration_params_holder
    {Nstar : ℕ} (hN : 0 < Nstar)
    {β α : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    (hα0 : 0 < α) (hα : α < min (β / 2) (1 / (1 + 2 * (Nstar : ℝ))))
    {σ : ℝ} (hσ0 : 0 < σ) (hσ : σ ≤ 1 / 6)
    {K C_err C_l C_cut : ℝ} (hK : 1 ≤ K) (hCerr : 1 ≤ C_err) (hCl : 1 ≤ C_l)
    (hCcut : 1 ≤ C_cut)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ a b c : ℝ,
      1 < a ∧ 1 < b ∧ b < 2 ∧ (Nstar : ℝ) + 1 / 2 < c ∧ c * α < 1 / 2 ∧
      deltaSeq a b 1 ≤ σ ∧
      (∀ q : ℕ, deltaSeq a b (q + 2) ≤ σ * deltaSeq a b (q + 1)) ∧
      (deltaSeq a b 1) ^ (-(Nstar : ℝ)) ≤ (deltaSeq a b 0) ^ (1 / 2 : ℝ) * lambdaSeq a b c 0 ∧
      (∀ q : ℕ,
        let mu0 := K * (deltaSeq a b (q + 1)) ^ (-(1 / 2 : ℝ)) *
          (deltaSeq a b q) ^ (1 / 2 : ℝ) * lambdaSeq a b c q
        let l := σ / (C_l * mu0)
        l ≤ σ * deltaSeq a b (q + 2) / C_err ∧
        l ≤ deltaSeq a b (q + 2) / C_cut ∧
        Real.sqrt K * (deltaSeq a b (q + 1)) ^ (-(1 / 2 : ℝ)) * l ≤
          σ * deltaSeq a b (q + 2) / C_err ∧
        mu0 / lambdaSeq a b c (q + 1) ≤
          (σ * deltaSeq a b (q + 2) / (C_err * deltaSeq a b (q + 1))) ^ Nstar ∧
        C_l * mu0 / σ ≤ stepFreq mu0 (lambdaSeq a b c (q + 1)) Nstar 1 ∧
        mu0 ≤ lambdaSeq a b c (q + 1) ∧
        1 ≤ mu0 ∧
        l ≤ 1 ∧
        1 ≤ (deltaSeq a b (q + 1)) ^ (1 / 2 : ℝ) * mu0 ∧
        l ^ β ≤ σ * deltaSeq a b (q + 2) / C_err) ∧
      Summable (fun q : ℕ ↦ K * (deltaSeq a b (q + 1)) ^ (1 / 2 : ℝ)) ∧
      (∑' q : ℕ, K * (deltaSeq a b (q + 1)) ^ (1 / 2 : ℝ)) ≤ min (Real.sqrt K / 2) (ε / 3) ∧
      σ * deltaSeq a b 1 ≤ ε / 3 ∧
      Summable (fun q : ℕ ↦
        K * (deltaSeq a b (q + 1)) ^ (1 / 2 : ℝ) * (lambdaSeq a b c (q + 1)) ^ α) := by
  have hN_pos : (0 : ℝ) < Nstar := Nat.cast_pos.mpr hN
  have hN_ge_one : (1 : ℝ) ≤ Nstar := by exact_mod_cast hN
  have hα_β : α < β / 2 := hα.trans_le (min_le_left _ _)
  have hα_N : α < 1 / (1 + 2 * (Nstar : ℝ)) := hα.trans_le (min_le_right _ _)
  have h_inv_N : (Nstar : ℝ) + 1 / 2 < 1 / (2 * α) := by
    have hmul : α * (1 + 2 * (Nstar : ℝ)) < 1 := (lt_div_iff₀ (by positivity)).mp hα_N
    rw [lt_div_iff₀ (by positivity)]
    linarith
  have h_inv_β : 1 / β < 1 / (2 * α) := by
    rw [div_lt_div_iff₀ hβ0 (by positivity)]
    linarith
  obtain ⟨c, hc1, hc_β, hc2⟩ :
      ∃ c : ℝ, (Nstar : ℝ) + 1 / 2 < c ∧ 1 / β < c ∧ c * α < 1 / 2 := by
    let cLow := max ((Nstar : ℝ) + 1 / 2) (1 / β)
    have hmax : cLow < 1 / (2 * α) := max_lt h_inv_N h_inv_β
    refine ⟨(cLow + 1 / (2 * α)) / 2, ?_, ?_, ?_⟩
    · exact (le_max_left ((Nstar : ℝ) + 1 / 2) (1 / β)).trans_lt (by linarith)
    · exact (le_max_right ((Nstar : ℝ) + 1 / 2) (1 / β)).trans_lt (by linarith)
    · have hc_lt : (cLow + 1 / (2 * α)) / 2 < 1 / (2 * α) := by linarith
      have hmul : ((cLow + 1 / (2 * α)) / 2) * (2 * α) < 1 :=
        (lt_div_iff₀ (by positivity)).mp hc_lt
      linarith
  have hc_gt_32 : (3 / 2 : ℝ) < c := by linarith
  have hβc_gt1 : 1 < β * c := by
    have hmul : 1 < c * β := (div_lt_iff₀ hβ0).mp hc_β
    linarith
  obtain ⟨b, hb1, hb2, hb_Nstar, hb_sq, hb_β⟩ :
      ∃ b : ℝ, 1 < b ∧ b < 2 ∧ b < (c - 1 / 2) / Nstar ∧ b ^ 2 < c - 1 / 2 ∧
        b ^ 2 < β * c := by
    obtain ⟨g, hg0, hg1, hgN, hgsq, hgβ⟩ :
        ∃ g : ℝ, 0 < g ∧ g ≤ 1 ∧ g ≤ (c - 1 / 2) / Nstar - 1 ∧
          g ≤ (c - 3 / 2) / 3 ∧ g ≤ (β * c - 1) / 3 := by
      refine ⟨min (min 1 ((c - 1 / 2) / Nstar - 1)) (min ((c - 3 / 2) / 3) ((β * c - 1) / 3)),
        ?_, ?_, ?_, ?_, ?_⟩
      · refine lt_min (lt_min zero_lt_one ?_) (lt_min (by linarith) (by linarith))
        rw [sub_pos, lt_div_iff₀ hN_pos]
        linarith
      · exact (min_le_left _ _).trans (min_le_left _ _)
      · exact (min_le_left _ _).trans (min_le_right _ _)
      · exact (min_le_right _ _).trans (min_le_left _ _)
      · exact (min_le_right _ _).trans (min_le_right _ _)
    refine ⟨1 + g / 2, by linarith, by linarith, by linarith, by nlinarith, by nlinarith⟩
  have he1_pos : 0 < b * (b - 1) := mul_pos (by positivity) (sub_pos.mpr hb1)
  have he2_pos : 0 < c - 1 / 2 - b ^ 2 := sub_pos.mpr hb_sq
  have he3_pos : 0 < (b - 1) * (c - 1 / 2 - Nstar * b) := by
    refine mul_pos (sub_pos.mpr hb1) ?_
    have hlt : Nstar * b < c - 1 / 2 := (lt_div_iff₀' hN_pos).mp hb_Nstar
    linarith
  have he4_pos : 0 < b / 2 := by linarith
  have he5_pos : 0 < β * c - b ^ 2 := sub_pos.mpr hb_β
  obtain ⟨e0, he0_pos, he0_le1, he0_le2, he0_le3, he0_le4, he0_le5⟩ :
      ∃ e0 : ℝ, 0 < e0 ∧ e0 ≤ b * (b - 1) ∧ e0 ≤ c - 1 / 2 - b ^ 2 ∧
        e0 ≤ (b - 1) * (c - 1 / 2 - Nstar * b) ∧ e0 ≤ b / 2 ∧ e0 ≤ β * c - b ^ 2 := by
    refine ⟨min (min (b * (b - 1)) (c - 1 / 2 - b ^ 2))
      (min ((b - 1) * (c - 1 / 2 - Nstar * b)) (min (b / 2) (β * c - b ^ 2))),
      ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact lt_min (lt_min he1_pos he2_pos) (lt_min he3_pos (lt_min he4_pos he5_pos))
    · exact (min_le_left _ _).trans (min_le_left _ _)
    · exact (min_le_left _ _).trans (min_le_right _ _)
    · exact (min_le_right _ _).trans (min_le_left _ _)
    · exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    · exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨M0, hM0_ge2, hM0_sigInv, hM0_Cl, hM0_cut, hM0_err, hM0_Nstar, hM0_sqrtK, hM0_Keps,
      hM0_seps, hM0_CerrSig⟩ :
      ∃ M0 : ℝ, 2 ≤ M0 ∧ σ⁻¹ ≤ M0 ∧ C_l ≤ M0 ∧ σ * C_cut / (C_l * K) ≤ M0 ∧
        C_err / (C_l * Real.sqrt K) ≤ M0 ∧ K * (C_err / σ) ^ Nstar ≤ M0 ∧
        4 * Real.sqrt K ≤ M0 ∧ 6 * K / ε ≤ M0 ∧ 3 * σ / ε ≤ M0 ∧ C_err / σ ≤ M0 := by
    let m1 := max (max 2 σ⁻¹) (max C_l (σ * C_cut / (C_l * K)))
    let m2 := max (max (C_err / (C_l * Real.sqrt K)) (K * (C_err / σ) ^ Nstar))
      (max (4 * Real.sqrt K) (6 * K / ε))
    let m3 := max (3 * σ / ε) (C_err / σ)
    refine ⟨max (max m1 m2) m3, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact le_trans (le_max_left _ _)
        ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_left _ _)))
    · exact le_trans (le_max_right _ _)
        ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_left _ _)))
    · exact le_trans (le_max_left _ _)
        ((le_max_right _ _).trans ((le_max_left _ _).trans (le_max_left _ _)))
    · exact le_trans (le_max_right _ _)
        ((le_max_right _ _).trans ((le_max_left _ _).trans (le_max_left _ _)))
    · exact le_trans (le_max_left _ _)
        ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_left _ _)))
    · exact le_trans (le_max_right _ _)
        ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_left _ _)))
    · exact le_trans (le_max_left _ _)
        ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_left _ _)))
    · exact le_trans (le_max_right _ _)
        ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_left _ _)))
    · exact (le_max_left _ _).trans (le_max_right _ _)
    · exact (le_max_right _ _).trans (le_max_right _ _)
  have hM0_gt1 : 1 < M0 := by linarith
  obtain ⟨a, ha1, ha_pow⟩ :
      ∃ a : ℝ, 1 < a ∧ ∀ {e B : ℝ}, e0 ≤ e → B ≤ M0 → B ≤ a ^ e := by
    refine ⟨M0 ^ (1 / e0), Real.one_lt_rpow hM0_gt1 (one_div_pos.mpr he0_pos), ?_⟩
    intro e B he hB
    have he_div : 1 ≤ e / e0 := (one_le_div he0_pos).mpr he
    have hM0_rpow : M0 ≤ M0 ^ (e / e0) := by
      conv_lhs => rw [← Real.rpow_one M0]
      exact Real.rpow_le_rpow_of_exponent_le hM0_gt1.le he_div
    have hae : (M0 ^ (1 / e0)) ^ e = M0 ^ (e / e0) := by
      rw [← Real.rpow_mul (by linarith), one_div_mul_eq_div]
    linarith
  have ha0 : 0 < a := zero_lt_one.trans ha1
  have hbq_ge_one : ∀ q : ℕ, 1 ≤ b ^ q := fun q ↦ one_le_pow₀ hb1.le
  have hb_succ_ge : ∀ q : ℕ, b ≤ b ^ (q + 1) :=
    fun q ↦ le_self_pow₀ hb1.le (Nat.succ_ne_zero q)
  have h_delta1 : deltaSeq a b 1 ≤ σ := by
    rw [deltaSeq_apply, pow_one, Real.rpow_neg ha0.le]
    exact inv_le_of_inv_le₀ hσ0 (ha_pow (by linarith) hM0_sigInv)
  have h_delta_step : ∀ q : ℕ, deltaSeq a b (q + 2) ≤ σ * deltaSeq a b (q + 1) := by
    intro q
    have hexp_ge : e0 ≤ b ^ (q + 1) * (b - 1) :=
      he0_le1.trans (mul_le_mul_of_nonneg_right (hb_succ_ge q) (sub_nonneg.mpr hb1.le))
    have hpow : σ⁻¹ ≤ a ^ (b ^ (q + 1) * (b - 1)) := ha_pow hexp_ge hM0_sigInv
    have hinv : a ^ (-(b ^ (q + 1) * (b - 1))) ≤ σ := by
      rw [Real.rpow_neg ha0.le]
      exact inv_le_of_inv_le₀ hσ0 hpow
    calc
      deltaSeq a b (q + 2) = a ^ (-(b ^ (q + 2))) := deltaSeq_apply a b (q + 2)
      _ = a ^ (-(b ^ (q + 1)) + -(b ^ (q + 1) * (b - 1))) := by
            congr 1
            rw [pow_succ]
            ring
      _ = deltaSeq a b (q + 1) * a ^ (-(b ^ (q + 1) * (b - 1))) := by
            rw [Real.rpow_add ha0, deltaSeq_apply]
      _ ≤ deltaSeq a b (q + 1) * σ := by
            gcongr
            exact (deltaSeq_pos ha0 b (q + 1)).le
      _ = σ * deltaSeq a b (q + 1) := mul_comm _ _
  have h_init :
      (deltaSeq a b 1) ^ (-(Nstar : ℝ)) ≤ (deltaSeq a b 0) ^ (1 / 2 : ℝ) * lambdaSeq a b c 0 := by
    rw [deltaSeq_apply, deltaSeq_apply, lambdaSeq_apply, pow_one, pow_zero, mul_one,
      ← Real.rpow_mul ha0.le, ← Real.rpow_mul ha0.le, ← Real.rpow_add ha0]
    refine Real.rpow_le_rpow_of_exponent_le ha1.le ?_
    have hlt : (Nstar : ℝ) * b < c - 1 / 2 := (lt_div_iff₀' hN_pos).mp hb_Nstar
    linarith
  have h_iter : ∀ q : ℕ, deltaSeq a b (q + 1) ≤ σ ^ q * deltaSeq a b 1 := by
    intro q
    induction q with
    | zero => simp
    | succ k ih =>
      calc
        deltaSeq a b (k + 2) ≤ σ * deltaSeq a b (k + 1) := h_delta_step k
        _ ≤ σ * (σ ^ k * deltaSeq a b 1) := mul_le_mul_of_nonneg_left ih hσ0.le
        _ = σ ^ (k + 1) * deltaSeq a b 1 := by rw [pow_succ']; ring
  have h_term_le : ∀ q : ℕ,
      K * (deltaSeq a b (q + 1)) ^ (1 / 2 : ℝ) ≤
        (K * (deltaSeq a b 1) ^ (1 / 2 : ℝ)) * (1 / 2 : ℝ) ^ q := by
    intro q
    have h1 : (deltaSeq a b (q + 1)) ^ (1 / 2 : ℝ) ≤ (σ ^ q * deltaSeq a b 1) ^ (1 / 2 : ℝ) :=
      Real.rpow_le_rpow (deltaSeq_pos ha0 _ _).le (h_iter q) (by positivity)
    have h2 : (σ ^ q * deltaSeq a b 1) ^ (1 / 2 : ℝ) =
        (σ ^ (1 / 2 : ℝ)) ^ q * (deltaSeq a b 1) ^ (1 / 2 : ℝ) := by
      rw [Real.mul_rpow (pow_nonneg hσ0.le q) (deltaSeq_pos ha0 _ _).le,
        ← Real.rpow_natCast σ q, ← Real.rpow_mul hσ0.le, mul_comm (q : ℝ),
        Real.rpow_mul hσ0.le, Real.rpow_natCast]
    have hsig_sqrt : σ ^ (1 / 2 : ℝ) ≤ 1 / 2 := by
      calc
        σ ^ (1 / 2 : ℝ) ≤ (1 / 4 : ℝ) ^ (1 / 2 : ℝ) :=
          Real.rpow_le_rpow hσ0.le (by linarith) (by positivity)
        _ = 1 / 2 := by
          rw [show (1 / 4 : ℝ) = (1 / 2 : ℝ) ^ 2 by norm_num,
            ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
          norm_num
    have h3 : (σ ^ (1 / 2 : ℝ)) ^ q ≤ (1 / 2 : ℝ) ^ q :=
      pow_le_pow_left₀ (Real.rpow_nonneg hσ0.le _) hsig_sqrt q
    have hd1_rpow_nonneg : 0 ≤ (deltaSeq a b 1) ^ (1 / 2 : ℝ) :=
      Real.rpow_nonneg (deltaSeq_pos ha0 _ _).le _
    calc
      K * (deltaSeq a b (q + 1)) ^ (1 / 2 : ℝ)
          ≤ K * ((σ ^ (1 / 2 : ℝ)) ^ q * (deltaSeq a b 1) ^ (1 / 2 : ℝ)) := by
            rw [← h2]
            exact mul_le_mul_of_nonneg_left h1 (by linarith only [hK])
      _ ≤ K * ((1 / 2 : ℝ) ^ q * (deltaSeq a b 1) ^ (1 / 2 : ℝ)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h3 hd1_rpow_nonneg)
              (by linarith only [hK])
      _ = (K * (deltaSeq a b 1) ^ (1 / 2 : ℝ)) * (1 / 2 : ℝ) ^ q := by ring
  have hsum1 : Summable (fun q : ℕ ↦ K * (deltaSeq a b (q + 1)) ^ (1 / 2 : ℝ)) :=
    Summable.of_nonneg_of_le
      (fun q ↦ mul_nonneg (by linarith) (Real.rpow_nonneg (deltaSeq_pos ha0 _ _).le _))
      h_term_le
      ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _)
  refine ⟨a, b, c, ha1, hb1, hb2, hc1, hc2, h_delta1, h_delta_step, h_init, ?_, hsum1, ?_, ?_, ?_⟩
  · intro q
    let mu0 := K * (deltaSeq a b (q + 1)) ^ (-(1 / 2 : ℝ)) *
      (deltaSeq a b q) ^ (1 / 2 : ℝ) * lambdaSeq a b c q
    let l := σ / (C_l * mu0)
    have hK0 : 0 < K := by linarith
    have hCl0 : 0 < C_l := by linarith
    have hCerr0 : 0 < C_err := by linarith
    have hCcut0 : 0 < C_cut := by linarith
    have hmu0_eq : mu0 = K * a ^ ((c + (b - 1) / 2) * b ^ q) := by
      dsimp [mu0]
      rw [deltaSeq_apply, deltaSeq_apply, lambdaSeq_apply, ← Real.rpow_mul ha0.le,
        ← Real.rpow_mul ha0.le, mul_assoc K, mul_assoc K, ← Real.rpow_add ha0,
        ← Real.rpow_add ha0]
      congr 2
      rw [pow_succ]
      ring
    have hmu0_ge1 : 1 ≤ mu0 := by
      rw [hmu0_eq]
      have hexp0 : 0 ≤ (c + (b - 1) / 2) * b ^ q :=
        mul_nonneg (by linarith only [hc_gt_32, hb1]) (pow_nonneg (by linarith only [hb1]) q)
      have hapow1 : 1 ≤ a ^ ((c + (b - 1) / 2) * b ^ q) :=
        Real.one_le_rpow ha1.le hexp0
      exact one_le_mul_of_one_le_of_one_le hK hapow1
    have hmu0_pos : 0 < mu0 := zero_lt_one.trans_le hmu0_ge1
    have hl_pos : 0 < l := div_pos hσ0 (mul_pos hCl0 hmu0_pos)
    have hl_le1 : l ≤ 1 := by
      dsimp [l]
      rw [div_le_one (mul_pos hCl0 hmu0_pos)]
      exact (hσ.trans (by norm_num)).trans (one_le_mul_of_one_le_of_one_le hCl hmu0_ge1)
    have hl_eq : l = (σ / (C_l * K)) * a ^ (-(c + (b - 1) / 2) * b ^ q) := by
      dsimp [l]
      rw [hmu0_eq, ← mul_assoc, div_mul_eq_div_div, div_eq_mul_inv (σ / (C_l * K)),
        ← Real.rpow_neg ha0.le]
      congr 2
      ring
    have h_rhs_err_eq :
        σ * deltaSeq a b (q + 2) / C_err = (σ / C_err) * a ^ (-b ^ 2 * b ^ q) := by
      rw [deltaSeq_apply, mul_div_right_comm]
      congr 2
      rw [pow_succ, pow_succ]
      ring
    have h_delta_mu0_ge1 : 1 ≤ (deltaSeq a b (q + 1)) ^ (1 / 2 : ℝ) * mu0 := by
      have heq :
          (deltaSeq a b (q + 1)) ^ (1 / 2 : ℝ) * mu0 = K * a ^ ((c - 1 / 2) * b ^ q) := by
        dsimp [mu0]
        have hd1_pos : 0 < deltaSeq a b (q + 1) := deltaSeq_pos ha0 b (q + 1)
        calc
          (deltaSeq a b (q + 1)) ^ (1 / 2 : ℝ) *
              (K * (deltaSeq a b (q + 1)) ^ (-(1 / 2 : ℝ)) *
                (deltaSeq a b q) ^ (1 / 2 : ℝ) * lambdaSeq a b c q)
              = K * ((deltaSeq a b (q + 1)) ^ (1 / 2 : ℝ) *
                  (deltaSeq a b (q + 1)) ^ (-(1 / 2 : ℝ))) *
                  (deltaSeq a b q) ^ (1 / 2 : ℝ) * lambdaSeq a b c q := by ring
          _ = K * (deltaSeq a b q) ^ (1 / 2 : ℝ) * lambdaSeq a b c q := by
                rw [← Real.rpow_add hd1_pos, add_neg_cancel, Real.rpow_zero, mul_one]
          _ = K * a ^ ((c - 1 / 2) * b ^ q) := by
                rw [deltaSeq_apply, lambdaSeq_apply, ← Real.rpow_mul ha0.le,
                  mul_assoc K, ← Real.rpow_add ha0]
                congr 2
                ring
      rw [heq]
      have hexp0 : 0 ≤ (c - 1 / 2) * b ^ q :=
        mul_nonneg (by linarith only [hc_gt_32]) (pow_nonneg (by linarith only [hb1]) q)
      have hapow1 : 1 ≤ a ^ ((c - 1 / 2) * b ^ q) := Real.one_le_rpow ha1.le hexp0
      exact one_le_mul_of_one_le_of_one_le hK hapow1
    have hl_β : l ^ β ≤ σ * deltaSeq a b (q + 2) / C_err := by
      have hl_le_pow : l ≤ a ^ (-c * b ^ q) := by
        rw [hl_eq]
        have hcoef : σ / (C_l * K) ≤ 1 := by
          rw [div_le_one (mul_pos hCl0 hK0)]
          exact (hσ.trans (by norm_num)).trans (one_le_mul_of_one_le_of_one_le hCl hK)
        have hpow_le : a ^ (-(c + (b - 1) / 2) * b ^ q) ≤ a ^ (-c * b ^ q) := by
          refine Real.rpow_le_rpow_of_exponent_le ha1.le ?_
          have hbq : 0 ≤ b ^ q := pow_nonneg (by linarith only [hb1]) q
          nlinarith only [hb1, hbq]
        calc
          σ / (C_l * K) * a ^ (-(c + (b - 1) / 2) * b ^ q)
              ≤ 1 * a ^ (-(c + (b - 1) / 2) * b ^ q) := by gcongr
          _ = a ^ (-(c + (b - 1) / 2) * b ^ q) := one_mul _
          _ ≤ a ^ (-c * b ^ q) := hpow_le
      have hl_β_le : l ^ β ≤ a ^ (-(β * c) * b ^ q) := by
        calc
          l ^ β ≤ (a ^ (-c * b ^ q)) ^ β := Real.rpow_le_rpow hl_pos.le hl_le_pow hβ0.le
          _ = a ^ (-c * b ^ q * β) := (Real.rpow_mul ha0.le _ _).symm
          _ = a ^ (-(β * c) * b ^ q) := by congr 1; ring
      have hexp_ge : e0 ≤ (β * c - b ^ 2) * b ^ q :=
        he0_le5.trans (le_mul_of_one_le_right he5_pos.le (hbq_ge_one q))
      have hpow := ha_pow hexp_ge hM0_CerrSig
      have hle : C_err / σ * a ^ (-(β * c) * b ^ q) ≤ a ^ (-b ^ 2 * b ^ q) :=
        mul_rpow_le_rpow_of_le ha0
          (by rwa [show -b ^ 2 * b ^ q - -(β * c) * b ^ q = (β * c - b ^ 2) * b ^ q by ring])
      rw [h_rhs_err_eq]
      calc
        l ^ β ≤ a ^ (-(β * c) * b ^ q) := hl_β_le
        _ = (σ / C_err) * (C_err / σ * a ^ (-(β * c) * b ^ q)) := by
              rw [← mul_assoc, div_mul_div_cancel₀ hCerr0.ne', div_self hσ0.ne', one_mul]
        _ ≤ (σ / C_err) * a ^ (-b ^ 2 * b ^ q) :=
              mul_le_mul_of_nonneg_left hle (div_nonneg hσ0.le hCerr0.le)
    have hl_err : l ≤ σ * deltaSeq a b (q + 2) / C_err := by
      have hl_le_lβ : l ≤ l ^ β := by
        simpa using Real.rpow_le_rpow_of_exponent_ge hl_pos hl_le1 hβ1
      exact hl_le_lβ.trans hl_β
    have h_sqrt_bound :
        Real.sqrt K * (deltaSeq a b (q + 1)) ^ (-(1 / 2 : ℝ)) * l ≤
          σ * deltaSeq a b (q + 2) / C_err := by
      have hKsqrt : K = Real.sqrt K * Real.sqrt K := (Real.mul_self_sqrt hK0.le).symm
      have hsqrt_pos : 0 < Real.sqrt K := Real.sqrt_pos.mpr hK0
      have h_lhs_eq :
          Real.sqrt K * (deltaSeq a b (q + 1)) ^ (-(1 / 2 : ℝ)) * l =
            (σ / (C_l * Real.sqrt K)) * a ^ ((1 / 2 - c) * b ^ q) := by
        dsimp [l]
        have hd1 : 0 < deltaSeq a b (q + 1) := deltaSeq_pos ha0 b (q + 1)
        have hmu0_fac :
            mu0 = (Real.sqrt K * (deltaSeq a b (q + 1)) ^ (-(1 / 2 : ℝ))) *
              (Real.sqrt K * ((deltaSeq a b q) ^ (1 / 2 : ℝ) * lambdaSeq a b c q)) := by
          dsimp [mu0]
          conv_lhs => rw [hKsqrt]
          ring
        have hne : Real.sqrt K * (deltaSeq a b (q + 1)) ^ (-(1 / 2 : ℝ)) ≠ 0 :=
          (mul_pos hsqrt_pos (Real.rpow_pos_of_pos hd1 _)).ne'
        rw [hmu0_fac, ← mul_assoc C_l, mul_comm C_l (Real.sqrt K * _), mul_assoc _ C_l,
          ← mul_div_assoc, mul_div_mul_left _ _ hne, ← mul_assoc C_l, div_mul_eq_div_div,
          div_eq_mul_inv (σ / (C_l * Real.sqrt K)), deltaSeq_apply, lambdaSeq_apply,
          ← Real.rpow_mul ha0.le, ← Real.rpow_add ha0, ← Real.rpow_neg ha0.le]
        congr 2
        ring
      rw [h_lhs_eq, h_rhs_err_eq]
      have hexp_ge : e0 ≤ (c - 1 / 2 - b ^ 2) * b ^ q :=
        he0_le2.trans (le_mul_of_one_le_right he2_pos.le (hbq_ge_one q))
      have hpow := ha_pow hexp_ge hM0_err
      have hle : C_err / (C_l * Real.sqrt K) * a ^ ((1 / 2 - c) * b ^ q) ≤ a ^ (-b ^ 2 * b ^ q) :=
        mul_rpow_le_rpow_of_le ha0
          (by rwa [show -b ^ 2 * b ^ q - (1 / 2 - c) * b ^ q = (c - 1 / 2 - b ^ 2) * b ^ q by ring])
      have hle' := mul_le_mul_of_nonneg_left hle (div_nonneg hσ0.le hCerr0.le)
      calc
        σ / (C_l * Real.sqrt K) * a ^ ((1 / 2 - c) * b ^ q)
            = σ / C_err * (C_err / (C_l * Real.sqrt K) * a ^ ((1 / 2 - c) * b ^ q)) := by
              rw [← mul_assoc, div_mul_div_cancel₀ hCerr0.ne']
        _ ≤ σ / C_err * a ^ (-b ^ 2 * b ^ q) := hle'
    have hl_cut : l ≤ deltaSeq a b (q + 2) / C_cut := by
      have hrhs_eq : deltaSeq a b (q + 2) / C_cut = (1 / C_cut) * a ^ (-b ^ 2 * b ^ q) := by
        rw [deltaSeq_apply, div_eq_mul_inv, mul_comm, one_div]
        congr 2
        rw [pow_succ, pow_succ]
        ring
      rw [hl_eq, hrhs_eq]
      have hexp_ge : e0 ≤ (c + (b - 1) / 2 - b ^ 2) * b ^ q := by
        have h1 : c - 1 / 2 - b ^ 2 ≤ c + (b - 1) / 2 - b ^ 2 := by linarith
        exact he0_le2.trans (h1.trans (le_mul_of_one_le_right (by linarith) (hbq_ge_one q)))
      have hpow := ha_pow hexp_ge hM0_cut
      have hle :
          σ * C_cut / (C_l * K) * a ^ (-(c + (b - 1) / 2) * b ^ q) ≤ a ^ (-b ^ 2 * b ^ q) :=
        mul_rpow_le_rpow_of_le ha0
          (by rwa [show -b ^ 2 * b ^ q - -(c + (b - 1) / 2) * b ^ q =
                (c + (b - 1) / 2 - b ^ 2) * b ^ q by ring])
      have hle' := mul_le_mul_of_nonneg_left hle (div_nonneg zero_le_one hCcut0.le)
      calc
        σ / (C_l * K) * a ^ (-(c + (b - 1) / 2) * b ^ q)
            = 1 / C_cut * (σ * C_cut / (C_l * K) * a ^ (-(c + (b - 1) / 2) * b ^ q)) := by
              rw [← mul_assoc, one_div_mul_eq_div, div_div, mul_div_mul_right _ _ hCcut0.ne']
        _ ≤ 1 / C_cut * a ^ (-b ^ 2 * b ^ q) := hle'
    have h_ratio_Nstar :
        mu0 / lambdaSeq a b c (q + 1) ≤
          (σ * deltaSeq a b (q + 2) / (C_err * deltaSeq a b (q + 1))) ^ Nstar := by
      have hlhs_eq :
          mu0 / lambdaSeq a b c (q + 1) =
            K * a ^ (-((b - 1) * (c - 1 / 2)) * b ^ q) := by
        rw [hmu0_eq, lambdaSeq_apply, mul_div_assoc, ← Real.rpow_sub ha0]
        congr 2
        rw [pow_succ]
        ring
      have hrhs_eq :
          (σ * deltaSeq a b (q + 2) / (C_err * deltaSeq a b (q + 1))) ^ Nstar =
            (σ / C_err) ^ Nstar * a ^ (-((Nstar : ℝ) * b * (b - 1)) * b ^ q) := by
        rw [div_pow, mul_pow, mul_pow, deltaSeq_apply, deltaSeq_apply,
          ← Real.rpow_natCast (a ^ (-(b ^ (q + 2)))),
          ← Real.rpow_natCast (a ^ (-(b ^ (q + 1)))),
          ← Real.rpow_mul ha0.le, ← Real.rpow_mul ha0.le,
          mul_div_mul_comm, ← Real.rpow_sub ha0, ← div_pow]
        congr 2
        rw [pow_succ, pow_succ]
        ring
      rw [hlhs_eq, hrhs_eq]
      have hexp_ge : e0 ≤ (b - 1) * (c - 1 / 2 - Nstar * b) * b ^ q :=
        he0_le3.trans (le_mul_of_one_le_right he3_pos.le (hbq_ge_one q))
      have hpow := ha_pow hexp_ge hM0_Nstar
      have hsig_pow_pos : 0 < (σ / C_err) ^ Nstar := pow_pos (div_pos hσ0 hCerr0) Nstar
      have hle :
          K * (C_err / σ) ^ Nstar * a ^ (-((b - 1) * (c - 1 / 2)) * b ^ q) ≤
            a ^ (-((Nstar : ℝ) * b * (b - 1)) * b ^ q) :=
        mul_rpow_le_rpow_of_le ha0
          (by rwa [show -((Nstar : ℝ) * b * (b - 1)) * b ^ q - -((b - 1) * (c - 1 / 2)) * b ^ q =
                (b - 1) * (c - 1 / 2 - Nstar * b) * b ^ q by ring])
      have hle' := mul_le_mul_of_nonneg_left hle hsig_pow_pos.le
      calc
        K * a ^ (-((b - 1) * (c - 1 / 2)) * b ^ q)
            = (σ / C_err) ^ Nstar *
                (K * (C_err / σ) ^ Nstar * a ^ (-((b - 1) * (c - 1 / 2)) * b ^ q)) := by
              have hcancel : (σ / C_err) ^ Nstar * (C_err / σ) ^ Nstar = 1 := by
                rw [← mul_pow, div_mul_div_cancel₀ hCerr0.ne', div_self hσ0.ne', one_pow]
              calc
                K * a ^ (-((b - 1) * (c - 1 / 2)) * b ^ q)
                    = 1 * (K * a ^ (-((b - 1) * (c - 1 / 2)) * b ^ q)) := (one_mul _).symm
                _ = ((σ / C_err) ^ Nstar * (C_err / σ) ^ Nstar) *
                      (K * a ^ (-((b - 1) * (c - 1 / 2)) * b ^ q)) := by rw [hcancel]
                _ = (σ / C_err) ^ Nstar *
                      (K * (C_err / σ) ^ Nstar * a ^ (-((b - 1) * (c - 1 / 2)) * b ^ q)) := by
                    ring
        _ ≤ (σ / C_err) ^ Nstar * a ^ (-((Nstar : ℝ) * b * (b - 1)) * b ^ q) := hle'
    have h_ratio_Cl : mu0 / lambdaSeq a b c (q + 1) ≤ (σ / C_l) ^ Nstar := by
      have hexp_ge : e0 ≤ b ^ (q + 1) * (b - 1) :=
        he0_le1.trans (mul_le_mul_of_nonneg_right (hb_succ_ge q) (sub_nonneg.mpr hb1.le))
      have hpow : C_l ≤ a ^ (b ^ (q + 1) * (b - 1)) := ha_pow hexp_ge hM0_Cl
      have hdelta_ratio : deltaSeq a b (q + 2) / deltaSeq a b (q + 1) ≤ C_l⁻¹ := by
        have hinv : a ^ (-(b ^ (q + 1) * (b - 1))) ≤ C_l⁻¹ := by
          rw [Real.rpow_neg ha0.le]
          exact inv_anti₀ hCl0 hpow
        have heq :
            deltaSeq a b (q + 2) / deltaSeq a b (q + 1) = a ^ (-(b ^ (q + 1) * (b - 1))) := by
          rw [deltaSeq_apply, deltaSeq_apply, ← Real.rpow_sub ha0]
          congr 1
          rw [pow_succ]
          ring
        rwa [heq]
      have hbase :
          σ * deltaSeq a b (q + 2) / (C_err * deltaSeq a b (q + 1)) ≤ σ / C_l := by
        calc
          σ * deltaSeq a b (q + 2) / (C_err * deltaSeq a b (q + 1))
              = (σ / C_err) * (deltaSeq a b (q + 2) / deltaSeq a b (q + 1)) := by ring
          _ ≤ (σ / 1) * C_l⁻¹ := by
                gcongr
                exact div_nonneg (deltaSeq_pos ha0 _ _).le (deltaSeq_pos ha0 _ _).le
          _ = σ / C_l := by rw [div_one, div_eq_mul_inv]
      refine h_ratio_Nstar.trans (pow_le_pow_left₀ ?_ hbase Nstar)
      exact div_nonneg (mul_nonneg hσ0.le (deltaSeq_pos ha0 _ _).le)
        (mul_nonneg hCerr0.le (deltaSeq_pos ha0 _ _).le)
    have h_step1 : C_l * mu0 / σ ≤ stepFreq mu0 (lambdaSeq a b c (q + 1)) Nstar 1 := by
      have hlam_pos : 0 < lambdaSeq a b c (q + 1) := lambdaSeq_pos ha0 b c (q + 1)
      have h_mul : (C_l / σ) ^ Nstar * mu0 ≤ lambdaSeq a b c (q + 1) := by
        have h1 : mu0 ≤ (σ / C_l) ^ Nstar * lambdaSeq a b c (q + 1) :=
          (div_le_iff₀ hlam_pos).mp h_ratio_Cl
        have hpos_pow : 0 < (C_l / σ) ^ Nstar := pow_pos (div_pos hCl0 hσ0) Nstar
        calc
          (C_l / σ) ^ Nstar * mu0
              ≤ (C_l / σ) ^ Nstar * ((σ / C_l) ^ Nstar * lambdaSeq a b c (q + 1)) :=
            mul_le_mul_of_nonneg_left h1 hpos_pow.le
          _ = ((C_l / σ) * (σ / C_l)) ^ Nstar * lambdaSeq a b c (q + 1) := by
            rw [← mul_assoc, ← mul_pow]
          _ = lambdaSeq a b c (q + 1) := by
            rw [div_mul_div_cancel₀ hσ0.ne', div_self hCl0.ne', one_pow, one_mul]
      have h_rpow :
          ((C_l / σ) ^ Nstar * mu0) ^ (1 / (Nstar : ℝ)) ≤
            (lambdaSeq a b c (q + 1)) ^ (1 / (Nstar : ℝ)) :=
        Real.rpow_le_rpow (by positivity) h_mul (by positivity)
      have h_lhs_simp :
          ((C_l / σ) ^ Nstar * mu0) ^ (1 / (Nstar : ℝ)) =
            (C_l / σ) * mu0 ^ (1 / (Nstar : ℝ)) := by
        rw [Real.mul_rpow (by positivity) hmu0_pos.le, ← Real.rpow_natCast,
          ← Real.rpow_mul (div_pos hCl0 hσ0).le, mul_one_div_cancel hN_pos.ne', Real.rpow_one]
      rw [h_lhs_simp] at h_rpow
      have h_mul_mu :
          mu0 ^ (1 - 1 / (Nstar : ℝ)) * ((C_l / σ) * mu0 ^ (1 / (Nstar : ℝ))) ≤
            mu0 ^ (1 - 1 / (Nstar : ℝ)) * (lambdaSeq a b c (q + 1)) ^ (1 / (Nstar : ℝ)) :=
        mul_le_mul_of_nonneg_left h_rpow (Real.rpow_nonneg hmu0_pos.le _)
      have h_lhs_final :
          mu0 ^ (1 - 1 / (Nstar : ℝ)) * ((C_l / σ) * mu0 ^ (1 / (Nstar : ℝ))) =
            C_l * mu0 / σ := by
        calc
          mu0 ^ (1 - 1 / (Nstar : ℝ)) * ((C_l / σ) * mu0 ^ (1 / (Nstar : ℝ)))
              = (C_l / σ) * (mu0 ^ (1 - 1 / (Nstar : ℝ)) * mu0 ^ (1 / (Nstar : ℝ))) := by ring
          _ = (C_l / σ) * mu0 ^ ((1 - 1 / (Nstar : ℝ)) + 1 / (Nstar : ℝ)) := by
            rw [← Real.rpow_add hmu0_pos]
          _ = (C_l / σ) * mu0 := by rw [sub_add_cancel, Real.rpow_one]
          _ = C_l * mu0 / σ := by ring
      rw [h_lhs_final] at h_mul_mu
      simpa [stepFreq_apply] using h_mul_mu
    have h_mu_le_lam : mu0 ≤ lambdaSeq a b c (q + 1) := by
      have hlam_pos : 0 < lambdaSeq a b c (q + 1) := lambdaSeq_pos ha0 b c (q + 1)
      have h1 : (σ / C_l) ^ Nstar ≤ 1 := pow_le_one₀ (by positivity) (by
        rw [div_le_one hCl0]; linarith)
      exact (div_le_one hlam_pos).mp (h_ratio_Cl.trans h1)
    exact ⟨hl_err, hl_cut, h_sqrt_bound, h_ratio_Nstar, h_step1, h_mu_le_lam, hmu0_ge1, hl_le1,
      h_delta_mu0_ge1, hl_β⟩
  · -- Tail bound
    have hsum2 : Summable (fun q : ℕ ↦ (K * (deltaSeq a b 1) ^ (1 / 2 : ℝ)) * (1 / 2 : ℝ) ^ q) :=
      (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
    have htsum_le :
        (∑' q : ℕ, K * (deltaSeq a b (q + 1)) ^ (1 / 2 : ℝ)) ≤
          2 * K * a ^ (-b / 2) := by
      calc
        (∑' q : ℕ, K * (deltaSeq a b (q + 1)) ^ (1 / 2 : ℝ))
            ≤ ∑' q : ℕ, (K * (deltaSeq a b 1) ^ (1 / 2 : ℝ)) * (1 / 2 : ℝ) ^ q :=
              hsum1.tsum_le_tsum h_term_le hsum2
        _ = (K * (deltaSeq a b 1) ^ (1 / 2 : ℝ)) * ∑' q : ℕ, (1 / 2 : ℝ) ^ q :=
              tsum_mul_left
        _ = (K * (deltaSeq a b 1) ^ (1 / 2 : ℝ)) * 2 := by
              rw [tsum_geometric_two]
        _ = 2 * K * a ^ (-b / 2) := by
              rw [deltaSeq_apply, pow_one, ← Real.rpow_mul ha0.le,
                show -b * (1 / 2 : ℝ) = -b / 2 by ring]
              ring
    have h_ab2_sqrt : 4 * Real.sqrt K ≤ a ^ (b / 2) := ha_pow he0_le4 hM0_sqrtK
    have h_ab2_eps : 6 * K / ε ≤ a ^ (b / 2) := ha_pow he0_le4 hM0_Keps
    have hab2_pos : 0 < a ^ (b / 2) := Real.rpow_pos_of_pos ha0 _
    have h_neg_eq : a ^ (-b / 2) = (a ^ (b / 2))⁻¹ := by
      rw [show -b / 2 = -(b / 2) by ring, Real.rpow_neg ha0.le]
    have h_bound_K : 2 * K * a ^ (-b / 2) ≤ Real.sqrt K / 2 := by
      rw [h_neg_eq, ← div_eq_mul_inv, div_le_div_iff₀ hab2_pos two_pos]
      have hK_sq : K = Real.sqrt K * Real.sqrt K :=
        (Real.mul_self_sqrt (by linarith only [hK])).symm
      have hsqrtK_pos : 0 < Real.sqrt K := Real.sqrt_pos.mpr (by linarith only [hK])
      nlinarith only [hK_sq, h_ab2_sqrt, hsqrtK_pos]
    have h_bound_eps : 2 * K * a ^ (-b / 2) ≤ ε / 3 := by
      rw [h_neg_eq, ← div_eq_mul_inv, div_le_div_iff₀ hab2_pos three_pos]
      have h6K : 6 * K ≤ ε * a ^ (b / 2) := (div_le_iff₀' hε).mp h_ab2_eps
      linarith only [h6K]
    exact htsum_le.trans (le_min h_bound_K h_bound_eps)
  · -- σ * δ₁ ≤ ε / 3
    have hpow : 3 * σ / ε ≤ a ^ b := ha_pow (by linarith only [he0_le4, hb1]) hM0_seps
    rw [deltaSeq_apply, pow_one, Real.rpow_neg ha0.le, ← div_eq_mul_inv,
      div_le_div_iff₀ (Real.rpow_pos_of_pos ha0 b) three_pos]
    have h3s : 3 * σ ≤ ε * a ^ b := (div_le_iff₀' hε).mp hpow
    linarith only [h3s]
  · -- Second summability
    set θ : ℝ := 1 / 2 - c * α
    have hθ : 0 < θ := sub_pos.mpr hc2
    set r : ℝ := a ^ (-(θ * (b - 1)))
    have hr0 : 0 ≤ r := (Real.rpow_pos_of_pos ha0 _).le
    have hr1 : r < 1 := by
      dsimp [r]
      refine Real.rpow_lt_one_of_one_lt_of_neg ha1 ?_
      exact neg_neg_of_pos (mul_pos hθ (sub_pos.mpr hb1))
    have h_term_le' : ∀ q : ℕ,
        K * (deltaSeq a b (q + 1)) ^ (1 / 2 : ℝ) * (lambdaSeq a b c (q + 1)) ^ α ≤
          K * r ^ q := by
      intro q
      have h_eq :
          K * (deltaSeq a b (q + 1)) ^ (1 / 2 : ℝ) * (lambdaSeq a b c (q + 1)) ^ α =
            K * a ^ (-(θ * b ^ (q + 1))) := by
        rw [deltaSeq_apply, lambdaSeq_apply, ← Real.rpow_mul ha0.le,
          ← Real.rpow_mul ha0.le, mul_assoc K, ← Real.rpow_add ha0]
        congr 2
        dsimp [θ]
        ring
      have hbern : (q : ℝ) * (b - 1) ≤ b ^ (q + 1) := by
        have h1 : 1 + ((q + 1 : ℕ) : ℝ) * (b - 1) ≤ (1 + (b - 1)) ^ (q + 1) :=
          one_add_mul_le_pow (by linarith only [hb1]) (q + 1)
        have h2 : 1 + (b - 1) = b := by ring
        rw [h2] at h1
        have h3 : (q : ℝ) * (b - 1) ≤ 1 + ((q + 1 : ℕ) : ℝ) * (b - 1) := by
          push_cast
          have hbm1 : 0 < b - 1 := sub_pos.mpr hb1
          nlinarith only [hbm1]
        exact h3.trans h1
      have hpow_le : a ^ (-(θ * b ^ (q + 1))) ≤ r ^ q := by
        dsimp [r]
        rw [← Real.rpow_natCast (a ^ (-(θ * (b - 1)))) q, ← Real.rpow_mul ha0.le]
        refine Real.rpow_le_rpow_of_exponent_le ha1.le ?_
        have hmul : θ * ((q : ℝ) * (b - 1)) ≤ θ * b ^ (q + 1) :=
          mul_le_mul_of_nonneg_left hbern hθ.le
        linarith only [hmul]
      rw [h_eq]
      exact mul_le_mul_of_nonneg_left hpow_le (by linarith only [hK])
    refine Summable.of_nonneg_of_le (fun q ↦ ?_) h_term_le'
      ((summable_geometric_of_lt_one hr0 hr1).mul_left K)
    exact mul_nonneg (mul_nonneg (by linarith only [hK])
      (Real.rpow_nonneg (deltaSeq_pos ha0 _ _).le _))
      (Real.rpow_nonneg (lambdaSeq_pos ha0 _ _ _).le _)

/-- Parameter selection for the convex integration iteration: given `0 < Nstar`,
`0 < α < 1 / (1 + 2 * Nstar)`, `0 < σ ≤ 1 / 6`, `1 ≤ K, C_err, C_l, C_cut`, and `0 < ε`, there
exist `1 < a`, `1 < b < 2`, and `c > Nstar + 1 / 2` with `c * α < 1 / 2` such that all
stagewise amplitude, frequency, mollification-length, cut-off, and summability estimates hold for
every `q : ℕ`. -/
theorem exists_iteration_params
    {Nstar : ℕ} (hN : 0 < Nstar)
    {α : ℝ} (hα0 : 0 < α) (hα : α < 1 / (1 + 2 * (Nstar : ℝ)))
    {σ : ℝ} (hσ0 : 0 < σ) (hσ : σ ≤ 1 / 6)
    {K C_err C_l C_cut : ℝ} (hK : 1 ≤ K) (hCerr : 1 ≤ C_err) (hCl : 1 ≤ C_l)
    (hCcut : 1 ≤ C_cut)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ a b c : ℝ,
      1 < a ∧ 1 < b ∧ b < 2 ∧ (Nstar : ℝ) + 1 / 2 < c ∧ c * α < 1 / 2 ∧
      deltaSeq a b 1 ≤ σ ∧
      (∀ q : ℕ, deltaSeq a b (q + 2) ≤ σ * deltaSeq a b (q + 1)) ∧
      (deltaSeq a b 1) ^ (-(Nstar : ℝ)) ≤ (deltaSeq a b 0) ^ (1 / 2 : ℝ) * lambdaSeq a b c 0 ∧
      (∀ q : ℕ,
        let mu0 := K * (deltaSeq a b (q + 1)) ^ (-(1 / 2 : ℝ)) *
          (deltaSeq a b q) ^ (1 / 2 : ℝ) * lambdaSeq a b c q
        let l := σ / (C_l * mu0)
        l ≤ σ * deltaSeq a b (q + 2) / C_err ∧
        l ≤ deltaSeq a b (q + 2) / C_cut ∧
        Real.sqrt K * (deltaSeq a b (q + 1)) ^ (-(1 / 2 : ℝ)) * l ≤
          σ * deltaSeq a b (q + 2) / C_err ∧
        mu0 / lambdaSeq a b c (q + 1) ≤
          (σ * deltaSeq a b (q + 2) / (C_err * deltaSeq a b (q + 1))) ^ Nstar ∧
        C_l * mu0 / σ ≤ stepFreq mu0 (lambdaSeq a b c (q + 1)) Nstar 1 ∧
        mu0 ≤ lambdaSeq a b c (q + 1) ∧
        1 ≤ mu0 ∧
        l ≤ 1 ∧
        1 ≤ (deltaSeq a b (q + 1)) ^ (1 / 2 : ℝ) * mu0) ∧
      Summable (fun q : ℕ ↦ K * (deltaSeq a b (q + 1)) ^ (1 / 2 : ℝ)) ∧
      (∑' q : ℕ, K * (deltaSeq a b (q + 1)) ^ (1 / 2 : ℝ)) ≤ min (Real.sqrt K / 2) (ε / 3) ∧
      σ * deltaSeq a b 1 ≤ ε / 3 ∧
      Summable (fun q : ℕ ↦
        K * (deltaSeq a b (q + 1)) ^ (1 / 2 : ℝ) * (lambdaSeq a b c (q + 1)) ^ α) := by
  have hα_min : α < min ((1 : ℝ) / 2) (1 / (1 + 2 * (Nstar : ℝ))) :=
    lt_min (hα.trans_le (one_div_le_one_div_of_le two_pos
      (by linarith [show (1 : ℝ) ≤ Nstar from mod_cast hN]))) hα
  obtain ⟨a, b, c, ha1, hb1, hb2, hc1, hc2, hd1, hdstep, hinit, hq, hs1, htsum, hsd1, hs2⟩ :=
    exists_iteration_params_holder hN zero_lt_one le_rfl hα0 hα_min hσ0 hσ hK hCerr hCl hCcut hε
  refine ⟨a, b, c, ha1, hb1, hb2, hc1, hc2, hd1, hdstep, hinit, fun q ↦ ?_, hs1, htsum, hsd1, hs2⟩
  rcases hq q with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, -⟩
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩

/-! ### Hölder interpolation and $C^{1,\alpha}$ uniform limit theorem -/

/-- Multiplicative interpolation from $C^0$ and Lipschitz bounds to a `HolderOnWith` bound:
if `‖h x‖ ≤ M₀` on `S` and `h` is `L`-Lipschitz on `S` (`0 ≤ M₀`, `0 ≤ L`), then for any
`α ≤ 1`, `h` is `α`-Hölder on `S` with constant `(2 * M₀) ^ (1 - α) * L ^ α`. -/
theorem holderOnWith_interpolate_of_lipschitzOnWith
    {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    {S : Set E} {h : E → F} {M₀ L : ℝ} (hM₀ : 0 ≤ M₀) (hL : 0 ≤ L)
    {α : ℝ≥0} (hα1 : α ≤ 1)
    (hb : ∀ x ∈ S, ‖h x‖ ≤ M₀) (hlip : LipschitzOnWith L.toNNReal h S) :
    HolderOnWith ((2 * M₀) ^ (1 - (α : ℝ)) * L ^ (α : ℝ)).toNNReal α h S := by
  have h0 : HolderOnWith (2 * M₀).toNNReal 0 h S := by
    intro x hx y hy
    rw [NNReal.coe_zero, ENNReal.rpow_zero, mul_one, edist_dist, ← ENNReal.ofReal_coe_nnreal]
    refine ENNReal.ofReal_le_ofReal ?_
    calc
      dist (h x) (h y) = ‖h x - h y‖ := dist_eq_norm _ _
      _ ≤ ‖h x‖ + ‖h y‖ := norm_sub_le _ _
      _ ≤ M₀ + M₀ := add_le_add (hb x hx) (hb y hy)
      _ = 2 * M₀ := (two_mul M₀).symm
      _ = ((2 * M₀).toNNReal : ℝ) := (Real.coe_toNNReal (2 * M₀) (by positivity)).symm
  have h1 : HolderOnWith L.toNNReal 1 h S := hlip.holderOnWith
  have ht : (1 - α) + α = 1 := tsub_add_cancel_of_le hα1
  have hinterp := h0.interpolate h1 ht
  have hexp : (0 : ℝ≥0) * (1 - α) + 1 * α = α := by simp
  have hconst :
      (2 * M₀).toNNReal ^ ((1 - α : ℝ≥0) : ℝ) * L.toNNReal ^ (α : ℝ) =
        ((2 * M₀) ^ (1 - (α : ℝ)) * L ^ (α : ℝ)).toNNReal := by
    ext
    rw [NNReal.coe_mul, NNReal.coe_rpow, NNReal.coe_rpow,
      Real.coe_toNNReal _ (by positivity), Real.coe_toNNReal _ hL,
      NNReal.coe_sub hα1, NNReal.coe_one,
      Real.coe_toNNReal _ (mul_nonneg (Real.rpow_nonneg (by positivity) _)
        (Real.rpow_nonneg hL _))]
  rwa [hexp, hconst] at hinterp

/-- Telescoping uniform $C^{1,\alpha}$ convergence theorem on an open set `Ω` with values in a
complete normed space `F`: if a sequence `u q` is continuous on `closure Ω` and `C^1` on `Ω`,
`u 0` and `fderiv ℝ (u 0)` are bounded on `Ω`, `fderiv ℝ (u 0)` is `α`-Hölder on `Ω`, and the
successive differences `u (q + 1) - u q` (on `closure Ω`), `fderiv ℝ (u (q + 1)) - fderiv ℝ (u q)`
(in sup norm on `Ω`), and `fderiv ℝ (u (q + 1)) - fderiv ℝ (u q)` (in `α`-Hölder seminorm on `Ω`)
have summable bounds `A`, `B`, `H`, then `u q` converges uniformly on `closure Ω` to a function
`u_lim` that is continuous on `closure Ω`, `C^1` on `Ω`, has `fderiv ℝ (u q) → fderiv ℝ u_lim`
uniformly on `Ω`, satisfies `‖u_lim x - u 0 x‖ ≤ ∑' q, A q` on `closure Ω`, is bounded with
bounded derivative on `Ω`, has `α`-Hölder derivative on `Ω`, and preserves any common boundary
values on `frontier Ω`. -/
theorem exists_c1alpha_limit
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {Ω : Set E} (hΩ : IsOpen Ω)
    {α : ℝ≥0}
    {u : ℕ → E → F} {A B H : ℕ → ℝ}
    (hcont : ∀ q, ContinuousOn (u q) (closure Ω))
    (hcd : ∀ q, ContDiffOn ℝ 1 (u q) Ω)
    (hM₀ : ∃ M₀, ∀ x ∈ Ω, ‖u 0 x‖ ≤ M₀ ∧ ‖fderiv ℝ (u 0) x‖ ≤ M₀)
    (hH₀ : ∃ H₀ : ℝ≥0, HolderOnWith H₀ α (fderiv ℝ (u 0)) Ω)
    (hA : ∀ q, 0 ≤ A q ∧ ∀ x ∈ closure Ω, ‖u (q + 1) x - u q x‖ ≤ A q)
    (hAsum : Summable A)
    (hB : ∀ q, 0 ≤ B q ∧ ∀ x ∈ Ω, ‖fderiv ℝ (u (q + 1)) x - fderiv ℝ (u q) x‖ ≤ B q)
    (hBsum : Summable B)
    (hH : ∀ q, 0 ≤ H q ∧
      HolderOnWith (H q).toNNReal α (fun x ↦ fderiv ℝ (u (q + 1)) x - fderiv ℝ (u q) x) Ω)
    (hHsum : Summable H) :
    ∃ u_lim : E → F,
      ContinuousOn u_lim (closure Ω) ∧
      ContDiffOn ℝ 1 u_lim Ω ∧
      TendstoUniformlyOn u u_lim atTop (closure Ω) ∧
      TendstoUniformlyOn (fun q ↦ fderiv ℝ (u q)) (fderiv ℝ u_lim) atTop Ω ∧
      (∀ x ∈ closure Ω, ‖u_lim x - u 0 x‖ ≤ ∑' q, A q) ∧
      (∃ M, ∀ x ∈ Ω, ‖u_lim x‖ ≤ M ∧ ‖fderiv ℝ u_lim x‖ ≤ M) ∧
      (∃ K : ℝ≥0, HolderOnWith K α (fderiv ℝ u_lim) Ω) ∧
      (∀ g : E → F, (∀ q, Set.EqOn (u q) g (frontier Ω)) → Set.EqOn u_lim g (frontier Ω)) := by
  let u_lim : E → F := fun x ↦ u 0 x + ∑' q : ℕ, (u (q + 1) x - u q x)
  let g' : E → E →L[ℝ] F :=
    fun x ↦ fderiv ℝ (u 0) x + ∑' q : ℕ, (fderiv ℝ (u (q + 1)) x - fderiv ℝ (u q) x)
  have hu_partial : ∀ N x,
      u N x = u 0 x + ∑ q ∈ Finset.range N, (u (q + 1) x - u q x) := by
    intro N x
    rw [Finset.sum_range_sub (fun q ↦ u q x) N]
    abel
  have hdu_partial : ∀ N x,
      fderiv ℝ (u N) x =
        fderiv ℝ (u 0) x + ∑ q ∈ Finset.range N, (fderiv ℝ (u (q + 1)) x - fderiv ℝ (u q) x) := by
    intro N x
    rw [Finset.sum_range_sub (fun q ↦ fderiv ℝ (u q) x) N]
    abel
  have hu_unif : TendstoUniformlyOn u u_lim atTop (closure Ω) := by
    have hsum_unif := tendstoUniformlyOn_tsum_nat hAsum (fun q x hx ↦ (hA q).2 x hx)
    have hconst_unif : TendstoUniformlyOn (fun _ : ℕ ↦ u 0) (u 0) atTop (closure Ω) :=
      fun _ hu ↦ Eventually.of_forall fun _ _ _ ↦ refl_mem_uniformity hu
    refine (hconst_unif.add hsum_unif).congr ?_
    filter_upwards with N x _
    exact (hu_partial N x).symm
  have hdu_unif_g' : TendstoUniformlyOn (fun q ↦ fderiv ℝ (u q)) g' atTop Ω := by
    have hsum_unif := tendstoUniformlyOn_tsum_nat hBsum (fun q x hx ↦ (hB q).2 x hx)
    have hconst_unif : TendstoUniformlyOn (fun _ : ℕ ↦ fderiv ℝ (u 0)) (fderiv ℝ (u 0)) atTop Ω :=
      fun _ hu ↦ Eventually.of_forall fun _ _ _ ↦ refl_mem_uniformity hu
    refine (hconst_unif.add hsum_unif).congr ?_
    filter_upwards with N x _
    exact (hdu_partial N x).symm
  have h_hasFDeriv : ∀ x ∈ Ω, HasFDerivAt u_lim (g' x) x := by
    intro x hx
    refine hasFDerivAt_of_tendstoUniformlyOn (f := u) hΩ hdu_unif_g' ?_ ?_ hx
    · intro q y hy
      have hdiff : DifferentiableAt ℝ (u q) y :=
        ((hcd q).differentiableOn one_ne_zero y hy).differentiableAt (hΩ.mem_nhds hy)
      exact hdiff.hasFDerivAt
    · intro y hy
      exact hu_unif.tendsto_at (subset_closure hy)
  have h_fderiv_eq : ∀ x ∈ Ω, fderiv ℝ u_lim x = g' x :=
    fun x hx ↦ (h_hasFDeriv x hx).fderiv
  have hdu_unif : TendstoUniformlyOn (fun q ↦ fderiv ℝ (u q)) (fderiv ℝ u_lim) atTop Ω :=
    hdu_unif_g'.congr_right fun x hx ↦ (h_fderiv_eq x hx).symm
  have hcont_lim : ContinuousOn u_lim (closure Ω) :=
    hu_unif.continuousOn (Frequently.of_forall hcont)
  have hdiff_lim : DifferentiableOn ℝ u_lim Ω :=
    fun x hx ↦ (h_hasFDeriv x hx).differentiableAt.differentiableWithinAt
  have hcont_fderiv_lim : ContinuousOn (fderiv ℝ u_lim) Ω := by
    refine hdu_unif.continuousOn (Frequently.of_forall fun q ↦ ?_)
    exact (hcd q).continuousOn_fderiv_of_isOpen hΩ le_rfl
  have hcd_lim : ContDiffOn ℝ 1 u_lim Ω := by
    rw [show (1 : WithTop ℕ∞) = (0 : WithTop ℕ∞) + 1 by rfl,
      contDiffOn_succ_iff_fderiv_of_isOpen hΩ]
    refine ⟨hdiff_lim, fun h ↦ by simp at h, ?_⟩
    rwa [contDiffOn_zero]
  have h_dist_u0 : ∀ x ∈ closure Ω, ‖u_lim x - u 0 x‖ ≤ ∑' q, A q := by
    intro x hx
    have hdiff_eq : u_lim x - u 0 x = ∑' q : ℕ, (u (q + 1) x - u q x) := by
      dsimp [u_lim]
      exact add_sub_cancel_left _ _
    have hsumm : Summable (fun q : ℕ ↦ ‖u (q + 1) x - u q x‖) :=
      Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun q ↦ (hA q).2 x hx) hAsum
    rw [hdiff_eq]
    exact (norm_tsum_le_tsum_norm hsumm).trans
      (hsumm.tsum_le_tsum (fun q ↦ (hA q).2 x hx) hAsum)
  obtain ⟨M₀, hM₀_bound⟩ := hM₀
  have hM_bound : ∃ M, ∀ x ∈ Ω, ‖u_lim x‖ ≤ M ∧ ‖fderiv ℝ u_lim x‖ ≤ M := by
    refine ⟨max (M₀ + ∑' q, A q) (M₀ + ∑' q, B q), fun x hx ↦ ⟨?_, ?_⟩⟩
    · have hu_le : ‖u_lim x‖ ≤ ‖u 0 x‖ + ‖u_lim x - u 0 x‖ := by
        simpa [add_sub_cancel] using norm_add_le (u 0 x) (u_lim x - u 0 x)
      have h1 : ‖u_lim x‖ ≤ M₀ + ∑' q, A q :=
        hu_le.trans (add_le_add (hM₀_bound x hx).1 (h_dist_u0 x (subset_closure hx)))
      exact h1.trans (le_max_left _ _)
    · have hsummB : Summable (fun q : ℕ ↦ ‖fderiv ℝ (u (q + 1)) x - fderiv ℝ (u q) x‖) :=
        Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun q ↦ (hB q).2 x hx) hBsum
      have hderiv_diff :
          ‖fderiv ℝ u_lim x - fderiv ℝ (u 0) x‖ ≤ ∑' q, B q := by
        rw [h_fderiv_eq x hx]
        dsimp [g']
        rw [add_sub_cancel_left]
        exact (norm_tsum_le_tsum_norm hsummB).trans
          (hsummB.tsum_le_tsum (fun q ↦ (hB q).2 x hx) hBsum)
      have hdu_le :
          ‖fderiv ℝ u_lim x‖ ≤
            ‖fderiv ℝ (u 0) x‖ + ‖fderiv ℝ u_lim x - fderiv ℝ (u 0) x‖ := by
        simpa [add_sub_cancel] using
          norm_add_le (fderiv ℝ (u 0) x) (fderiv ℝ u_lim x - fderiv ℝ (u 0) x)
      have h2 : ‖fderiv ℝ u_lim x‖ ≤ M₀ + ∑' q, B q :=
        hdu_le.trans (add_le_add (hM₀_bound x hx).2 hderiv_diff)
      exact h2.trans (le_max_right _ _)
  obtain ⟨H₀, hH₀_bound⟩ := hH₀
  have hH_nonneg_sum : 0 ≤ ∑' q, H q := tsum_nonneg fun q ↦ (hH q).1
  have hK_bound : ∃ K : ℝ≥0, HolderOnWith K α (fderiv ℝ u_lim) Ω := by
    refine ⟨H₀ + (∑' q, H q).toNNReal, fun x hx y hy ↦ ?_⟩
    rw [edist_dist, edist_dist, ENNReal.ofReal_rpow_of_nonneg dist_nonneg α.coe_nonneg,
      ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul NNReal.zero_le_coe]
    refine ENNReal.ofReal_le_ofReal ?_
    have h_partial_dist : ∀ N : ℕ,
        dist (fderiv ℝ (u N) x) (fderiv ℝ (u N) y) ≤
          ((H₀ + (∑' q, H q).toNNReal : ℝ≥0) : ℝ) * dist x y ^ (α : ℝ) := by
      intro N
      have hdiff_eq :
          fderiv ℝ (u N) x - fderiv ℝ (u N) y =
            (fderiv ℝ (u 0) x - fderiv ℝ (u 0) y) +
              ∑ q ∈ Finset.range N,
                ((fderiv ℝ (u (q + 1)) x - fderiv ℝ (u q) x) -
                  (fderiv ℝ (u (q + 1)) y - fderiv ℝ (u q) y)) := by
        rw [hdu_partial N x, hdu_partial N y]
        conv_rhs => rw [Finset.sum_sub_distrib]
        abel
      have hnorm0 : ‖fderiv ℝ (u 0) x - fderiv ℝ (u 0) y‖ ≤ (H₀ : ℝ) * dist x y ^ (α : ℝ) := by
        rw [← dist_eq_norm]
        exact hH₀_bound.dist_le hx hy
      have hnorm_sum :
          ‖∑ q ∈ Finset.range N,
              ((fderiv ℝ (u (q + 1)) x - fderiv ℝ (u q) x) -
                (fderiv ℝ (u (q + 1)) y - fderiv ℝ (u q) y))‖ ≤
            (∑ q ∈ Finset.range N, H q) * dist x y ^ (α : ℝ) := by
        calc
          ‖∑ q ∈ Finset.range N,
              ((fderiv ℝ (u (q + 1)) x - fderiv ℝ (u q) x) -
                (fderiv ℝ (u (q + 1)) y - fderiv ℝ (u q) y))‖
              ≤ ∑ q ∈ Finset.range N,
                  ‖(fderiv ℝ (u (q + 1)) x - fderiv ℝ (u q) x) -
                    (fderiv ℝ (u (q + 1)) y - fderiv ℝ (u q) y)‖ := norm_sum_le _ _
          _ ≤ ∑ q ∈ Finset.range N, H q * dist x y ^ (α : ℝ) := by
                refine Finset.sum_le_sum fun q _ ↦ ?_
                rw [← dist_eq_norm, ← Real.coe_toNNReal (H q) (hH q).1]
                exact (hH q).2.dist_le hx hy
          _ = (∑ q ∈ Finset.range N, H q) * dist x y ^ (α : ℝ) := (Finset.sum_mul _ _ _).symm
      have hsum_le : ∑ q ∈ Finset.range N, H q ≤ ∑' q, H q :=
        hHsum.sum_le_tsum (Finset.range N) (fun q _ ↦ (hH q).1)
      have hdist_rpow_nonneg : 0 ≤ dist x y ^ (α : ℝ) := Real.rpow_nonneg dist_nonneg _
      rw [dist_eq_norm, hdiff_eq]
      calc
        ‖(fderiv ℝ (u 0) x - fderiv ℝ (u 0) y) +
            ∑ q ∈ Finset.range N,
              ((fderiv ℝ (u (q + 1)) x - fderiv ℝ (u q) x) -
                (fderiv ℝ (u (q + 1)) y - fderiv ℝ (u q) y))‖
            ≤ ‖fderiv ℝ (u 0) x - fderiv ℝ (u 0) y‖ +
              ‖∑ q ∈ Finset.range N,
                ((fderiv ℝ (u (q + 1)) x - fderiv ℝ (u q) x) -
                  (fderiv ℝ (u (q + 1)) y - fderiv ℝ (u q) y))‖ := norm_add_le _ _
        _ ≤ (H₀ : ℝ) * dist x y ^ (α : ℝ) +
              (∑ q ∈ Finset.range N, H q) * dist x y ^ (α : ℝ) := add_le_add hnorm0 hnorm_sum
        _ = ((H₀ : ℝ) + ∑ q ∈ Finset.range N, H q) * dist x y ^ (α : ℝ) := (add_mul _ _ _).symm
        _ ≤ ((H₀ : ℝ) + ∑' q, H q) * dist x y ^ (α : ℝ) := by gcongr
        _ = ((H₀ + (∑' q, H q).toNNReal : ℝ≥0) : ℝ) * dist x y ^ (α : ℝ) := by
              rw [NNReal.coe_add, Real.coe_toNNReal _ hH_nonneg_sum]
    have h_tendsto :
        Tendsto (fun N : ℕ ↦ dist (fderiv ℝ (u N) x) (fderiv ℝ (u N) y)) atTop
          (𝓝 (dist (fderiv ℝ u_lim x) (fderiv ℝ u_lim y))) :=
      (hdu_unif.tendsto_at hx).dist (hdu_unif.tendsto_at hy)
    exact le_of_tendsto h_tendsto (Eventually.of_forall h_partial_dist)
  have h_bdry :
      ∀ g : E → F, (∀ q, Set.EqOn (u q) g (frontier Ω)) → Set.EqOn u_lim g (frontier Ω) := by
    intro g hg x hx
    have hx_cl : x ∈ closure Ω := frontier_subset_closure hx
    have h1 : Tendsto (fun q ↦ u q x) atTop (𝓝 (u_lim x)) := hu_unif.tendsto_at hx_cl
    have h2 : Tendsto (fun q ↦ u q x) atTop (𝓝 (g x)) :=
      tendsto_const_nhds.congr fun q ↦ (hg q hx).symm
    exact tendsto_nhds_unique h1 h2
  exact ⟨u_lim, hcont_lim, hcd_lim, hu_unif, hdu_unif, h_dist_u0, hM_bound, hK_bound, h_bdry⟩

end Papers.arxiv_2403_09356
