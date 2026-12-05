module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: El Mahdi Chayti, Martin Jaggi, "A New
   First-Order Meta-Learning Algorithm with Convergence Guarantees", arXiv:2409.03682 (v1),
   https://arxiv.org/abs/2409.03682. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Papers.arxiv_2409_03682.Convergence
public import Papers.arxiv_2409_03682.SGDConvergence
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Total Oracle Complexity Comparison and Intended-Domain Multi-Task Witness

This module formalizes the total oracle complexity comparison (`main.tex:441-468`) of
`arXiv:2409.03682v1` and verifies joint non-vacuity of Theorems 1 and 2 on a concrete two-task
Hilbert-space problem (`M = 2`, `B = 1` on `ℝ`) under standard Lean axioms:

1. **Stochastic total gradient-call complexity**: combining outer iteration complexity
   `O(Δ * σ̃² * max(L₀ / ε⁴, L₁⁴ / L₀³))` (from `Th1`) with stochastic inner solver complexity
   `O(σ² / δ)` at `δ = ε²` (Forward) versus `δ = ε^(3/2)` (Symmetric), yielding exact leading
   terms `O(M Δ σ̃² σ² ε⁻⁶)` vs `O(M Δ σ̃² σ² ε⁻⁵·⁵)` and strict `ε^(1/2)` (`=o[𝓝[>] 0]`) speedup.
2. **Non-asymptotic combined complexity**: explicit precision schedules making total estimator bias
   at most `ε / 2` and invoking Theorem 1 (`Th1`) to guarantee `𝔼‖∇ F(θ_t)‖ ≤ ε`.
3. **Deterministic Table 1 total complexity (`M = 1`)**: `O(ε⁻² √κ log(1 / ε))` for both Forward
   and Symmetric estimators under `detInnerSteps κ δ = √κ log(δ⁻¹)`.
4. **Joint non-vacuity witness**: explicit 2-task (`M = 2`, `B = 1`) problem on `ℝ` with
   `LHat₁ = LHat₂ = LHat₃ = 1`, `L₀ = L₁ = L₂ = 2`, `lam = 4`, `μ = 3`, `ζ = 8 / 3 > 0`,
   `FStar = -2 < 0 = F(0)`, `‖∇F(0)‖ = 3 / 10 > 0`, jointly satisfying all Theorem 1 and
   Theorem 2 hypotheses simultaneously.

## Main declarations

* `Papers.arxiv_2409_03682.totalOracleCalls`,
  `Papers.arxiv_2409_03682.stochInnerSteps`,
  `Papers.arxiv_2409_03682.detInnerSteps`,
  `Papers.arxiv_2409_03682.forwardBiasCoeff`,
  `Papers.arxiv_2409_03682.symmetricBiasCoeff`.
* `Papers.arxiv_2409_03682.forwardTotalComplexity_eq`,
  `Papers.arxiv_2409_03682.symmetricTotalComplexity_eq`,
  `Papers.arxiv_2409_03682.symmetric_vs_forward_rpow_ratio`,
  `Papers.arxiv_2409_03682.forwardTotalComplexity_isBigO`,
  `Papers.arxiv_2409_03682.symmetricTotalComplexity_isBigO`,
  `Papers.arxiv_2409_03682.symmetric_vs_forward_complexity_isLittleO`.
* `Papers.arxiv_2409_03682.foBmaml_clippedGD_forward_combined_complexity`,
  `Papers.arxiv_2409_03682.foBmaml_clippedGD_symmetric_combined_complexity`.
* `Papers.arxiv_2409_03682.det_forward_table1_isBigO`,
  `Papers.arxiv_2409_03682.det_symmetric_table1_isBigO`.
* `Papers.arxiv_2409_03682.intendedDomain_twoTask_joint_witness`.

## Source correspondence

* `arXiv:2409.03682v1`, Section 5.3 ("Complexity Comparison and Total Cost", `main.tex:441-450`):
  `totalOracleCalls`, `stochInnerSteps`, `forwardTotalComplexity_*`,
  `symmetricTotalComplexity_*`, `symmetric_vs_forward_complexity_isLittleO`,
  `foBmaml_clippedGD_*_combined_complexity`.
* `arXiv:2409.03682v1`, Table 1 (`tab:1`, `main.tex:452-468`): `detInnerSteps`,
  `det_forward_table1_isBigO`, `det_symmetric_table1_isBigO`.

## Formalization Notes

* None in complexity scalings once Theorem 1's additive deterministic term is included (which is
  dominated by `O(Δ σ̃² / ε⁴)` as `ε → 0⁺` whenever `σ̃ > 0`).
-/

public section

namespace Papers.arxiv_2409_03682

open Asymptotics Filter MeasureTheory Optimization PaperLib.Optimization ProbabilityTheory Set
open scoped InnerProductSpace RealInnerProductSpace Topology

/-! ### Total Oracle Complexity Scalings (`O(ε⁻⁶)` vs `O(ε⁻⁵·⁵)` and Table 1) -/

section ComplexityDefs

/-- Total gradient oracle call count `M * OuterSteps * InnerSteps` (`main.tex:441`). -/
noncomputable def totalOracleCalls (M : ℕ) (T_out K_in : ℝ) : ℝ :=
  (M : ℝ) * T_out * K_in
theorem totalOracleCalls_def (M : ℕ) (T_out K_in : ℝ) :
    totalOracleCalls M T_out K_in = (M : ℝ) * T_out * K_in := by rfl
@[simp, grind =] theorem totalOracleCalls_apply (M : ℕ) (T_out K_in : ℝ) :
    totalOracleCalls M T_out K_in = (M : ℝ) * T_out * K_in := by rfl

/-- Stochastic inner-solver iteration count `σ ^ 2 / δ` for inner precision `δ`
(`main.tex:441`). -/
noncomputable def stochInnerSteps (σ δ : ℝ) : ℝ := σ ^ 2 * δ⁻¹
theorem stochInnerSteps_def (σ δ : ℝ) : stochInnerSteps σ δ = σ ^ 2 * δ⁻¹ := by rfl
@[simp, grind =] theorem stochInnerSteps_apply (σ δ : ℝ) :
    stochInnerSteps σ δ = σ ^ 2 * δ⁻¹ := by rfl

/-- Deterministic accelerated inner-solver iteration count `√κ * log(δ⁻¹)` (Table 1,
`main.tex:464-465`). -/
noncomputable def detInnerSteps (κ δ : ℝ) : ℝ := Real.sqrt κ * Real.log (δ⁻¹)
theorem detInnerSteps_def (κ δ : ℝ) :
    detInnerSteps κ δ = Real.sqrt κ * Real.log (δ⁻¹) := by rfl
@[simp, grind =] theorem detInnerSteps_apply (κ δ : ℝ) :
    detInnerSteps κ δ = Real.sqrt κ * Real.log (δ⁻¹) := by rfl

/-- Prefactor of `√δ` in the stochastic ClippedGD forward bias bound (`Th1`). -/
noncomputable def forwardBiasCoeff (L₀ L₁ LHat₂ lam μ c_ν : ℝ) : ℝ :=
  96 * |lam| * (forwardBiasConst L₀ L₁ LHat₂ μ * c_ν + 2 / c_ν)
theorem forwardBiasCoeff_def (L₀ L₁ LHat₂ lam μ c_ν : ℝ) :
    forwardBiasCoeff L₀ L₁ LHat₂ lam μ c_ν =
      96 * |lam| * (forwardBiasConst L₀ L₁ LHat₂ μ * c_ν + 2 / c_ν) := by rfl
@[simp, grind =] theorem forwardBiasCoeff_apply (L₀ L₁ LHat₂ lam μ c_ν : ℝ) :
    forwardBiasCoeff L₀ L₁ LHat₂ lam μ c_ν =
      96 * |lam| * (forwardBiasConst L₀ L₁ LHat₂ μ * c_ν + 2 / c_ν) := by rfl

/-- Prefactor of `δ ^ (2 / 3)` in the stochastic ClippedGD symmetric bias bound (`Th1`). -/
noncomputable def symmetricBiasCoeff (L₀ L₁ L₂ LHat₂ LHat₃ lam μ c_ν : ℝ) : ℝ :=
  96 * |lam| * (symmetricBiasConst L₀ L₁ L₂ LHat₂ LHat₃ μ * c_ν ^ 2 + 1 / c_ν)
theorem symmetricBiasCoeff_def (L₀ L₁ L₂ LHat₂ LHat₃ lam μ c_ν : ℝ) :
    symmetricBiasCoeff L₀ L₁ L₂ LHat₂ LHat₃ lam μ c_ν =
      96 * |lam| * (symmetricBiasConst L₀ L₁ L₂ LHat₂ LHat₃ μ * c_ν ^ 2 + 1 / c_ν) := by rfl
@[simp, grind =] theorem symmetricBiasCoeff_apply (L₀ L₁ L₂ LHat₂ LHat₃ lam μ c_ν : ℝ) :
    symmetricBiasCoeff L₀ L₁ L₂ LHat₂ LHat₃ lam μ c_ν =
      96 * |lam| * (symmetricBiasConst L₀ L₁ L₂ LHat₂ LHat₃ μ * c_ν ^ 2 + 1 / c_ν) := by rfl

private lemma forwardBiasCoeff_pos {L₀ L₁ LHat₂ lam μ c_ν : ℝ} (hL₀ : 0 ≤ L₀) (hL₁ : 0 ≤ L₁)
    (hLHat₂ : 0 ≤ LHat₂) (hlam : 0 < lam) (hμ : 0 < μ) (hc_ν : 0 < c_ν) :
    0 < forwardBiasCoeff L₀ L₁ LHat₂ lam μ c_ν := by
  have hC : 0 ≤ forwardBiasConst L₀ L₁ LHat₂ μ := by rw [forwardBiasConst_apply]; positivity
  rw [forwardBiasCoeff_apply]
  have hterm : 0 < forwardBiasConst L₀ L₁ LHat₂ μ * c_ν + 2 / c_ν := by positivity
  exact mul_pos (mul_pos (by norm_num) (abs_pos.mpr hlam.ne')) hterm

private lemma symmetricBiasCoeff_pos {L₀ L₁ L₂ LHat₂ LHat₃ lam μ c_ν : ℝ} (hL₀ : 0 ≤ L₀)
    (hL₁ : 0 ≤ L₁) (hL₂ : 0 ≤ L₂) (hLHat₂ : 0 ≤ LHat₂) (hLHat₃ : 0 ≤ LHat₃)
    (hlam : 0 < lam) (hμ : 0 < μ) (hc_ν : 0 < c_ν) :
    0 < symmetricBiasCoeff L₀ L₁ L₂ LHat₂ LHat₃ lam μ c_ν := by
  have hC : 0 ≤ symmetricBiasConst L₀ L₁ L₂ LHat₂ LHat₃ μ := by
    rw [symmetricBiasConst_apply]; positivity
  rw [symmetricBiasCoeff_apply]
  have hterm : 0 < symmetricBiasConst L₀ L₁ L₂ LHat₂ LHat₃ μ * c_ν ^ 2 + 1 / c_ν := by positivity
  exact mul_pos (mul_pos (by norm_num) (abs_pos.mpr hlam.ne')) hterm

end ComplexityDefs

section ComplexityBounds

/-- Exact leading-order algebraic total cost `O(M Δ σ̃² σ² ε⁻⁶)` for the forward estimator
with `δ = ε ^ 2` (`0 < ε`). -/
theorem forwardTotalComplexity_eq (M : ℕ) (C_out C_in Δ σTilde σ L₀_sm ε : ℝ) (hε : 0 < ε) :
    totalOracleCalls M (C_out * Δ * σTilde ^ 2 * (L₀_sm / ε ^ 4))
        (C_in * stochInnerSteps σ (ε ^ 2)) =
      (C_out * C_in * L₀_sm) * ((M : ℝ) * Δ * σTilde ^ 2 * σ ^ 2 * ε ^ (-6 : ℝ)) := by
  have hrp : ε ^ (-6 : ℝ) = (ε ^ 4)⁻¹ * (ε ^ 2)⁻¹ := by
    rw [← Real.rpow_ofNat ε 4, ← Real.rpow_ofNat ε 2, ← Real.rpow_neg hε.le,
      ← Real.rpow_neg hε.le, ← Real.rpow_add hε]
    norm_num
  rw [totalOracleCalls_apply, stochInnerSteps_apply, div_eq_mul_inv, hrp]
  ring

/-- Exact leading-order algebraic total cost `O(M Δ σ̃² σ² ε⁻⁵·⁵)` for the symmetric estimator
with `δ = ε ^ (3 / 2 : ℝ)` (`0 < ε`). -/
theorem symmetricTotalComplexity_eq (M : ℕ) (C_out C_in Δ σTilde σ L₀_sm ε : ℝ) (hε : 0 < ε) :
    totalOracleCalls M (C_out * Δ * σTilde ^ 2 * (L₀_sm / ε ^ 4))
        (C_in * stochInnerSteps σ (ε ^ (3 / 2 : ℝ))) =
      (C_out * C_in * L₀_sm) * ((M : ℝ) * Δ * σTilde ^ 2 * σ ^ 2 * ε ^ (-(11 / 2 : ℝ))) := by
  have hrp : ε ^ (-(11 / 2 : ℝ)) = (ε ^ 4)⁻¹ * (ε ^ (3 / 2 : ℝ))⁻¹ := by
    rw [← Real.rpow_ofNat ε 4, ← Real.rpow_neg hε.le, ← Real.rpow_neg hε.le,
      ← Real.rpow_add hε]
    norm_num
  rw [totalOracleCalls_apply, stochInnerSteps_apply, div_eq_mul_inv, hrp]
  ring

/-- Exact `ε ^ (1 / 2)` speedup ratio between symmetric (`ε⁻⁵·⁵`) and forward (`ε⁻⁶`) scalings
for `0 < ε`. -/
theorem symmetric_vs_forward_rpow_ratio {ε : ℝ} (hε : 0 < ε) :
    ε ^ (-(11 / 2 : ℝ)) = ε ^ (1 / 2 : ℝ) * ε ^ (-6 : ℝ) := by
  rw [← Real.rpow_add hε]; norm_num

private lemma tendsto_rpow_neg_atTop_nhdsWithin (p : ℝ) (hp : 0 < p) :
    Tendsto (fun ε : ℝ ↦ ε ^ (-p)) (𝓝[>] 0) atTop := by
  have h1 : Tendsto (fun ε : ℝ ↦ ε⁻¹) (𝓝[>] 0) atTop := tendsto_inv_nhdsGT_zero
  have h2 : Tendsto (fun t : ℝ ↦ t ^ p) atTop atTop := tendsto_rpow_atTop hp
  refine (h2.comp h1).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  simp only [Function.comp_def, Real.inv_rpow (le_of_lt hε), Real.rpow_neg (le_of_lt hε)]

private lemma inv_rpow_sq_isBigO_four :
    (fun ε : ℝ ↦ ε ^ (-2 : ℝ)) =O[𝓝[>] 0] (fun ε : ℝ ↦ ε ^ (-4 : ℝ)) := by
  refine IsBigO.of_bound 1 ?_
  filter_upwards [Ioo_mem_nhdsGT (zero_lt_one)] with ε ⟨hε0, hε1⟩
  have hp : ε ^ (-2 : ℝ) ≤ ε ^ (-4 : ℝ) := by
    rw [Real.rpow_neg hε0.le, Real.rpow_neg hε0.le, Real.rpow_ofNat, Real.rpow_ofNat]
    have h42 : ε ^ 4 ≤ ε ^ 2 := by
      calc ε ^ 4 = ε ^ 2 * ε ^ 2 := by ring
        _ ≤ ε ^ 2 * 1 ^ 2 := mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ hε0.le hε1.le 2) (by positivity)
        _ = ε ^ 2 := by ring
    exact inv_anti₀ (pow_pos hε0 4) h42
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hε0.le _),
    Real.norm_of_nonneg (Real.rpow_nonneg hε0.le _), one_mul]
  exact hp

private lemma one_le_rpow_neg_eventually (p : ℕ) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, (1 : ℝ) ≤ ε ^ (-(p : ℝ)) := by
  filter_upwards [Ioo_mem_nhdsGT (zero_lt_one)] with ε ⟨hε0, hε1⟩
  rw [Real.rpow_neg hε0.le, Real.rpow_natCast]
  exact (one_le_inv₀ (pow_pos hε0 p)).mpr (pow_le_one₀ hε0.le hε1.le)

private lemma outer_clipped_isBigO_inv_four {C_out L₀_sm L₁_sm Δ σTilde : ℝ}
    (hL₀ : 0 < L₀_sm) (hΔ : Δ ≠ 0) (hσTilde : σTilde ≠ 0) :
    (fun ε : ℝ ↦ C_out * (L₀_sm * Δ / ε ^ 2 + L₁_sm ^ 2 * Δ / L₀_sm +
        Δ * σTilde ^ 2 * max (L₀_sm / ε ^ 4) (L₁_sm ^ 4 / L₀_sm ^ 3))) =O[𝓝[>] 0]
      (fun ε : ℝ ↦ Δ * σTilde ^ 2 * ε ^ (-4 : ℝ)) := by
  have hdom : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε ∧ L₁_sm ^ 4 / L₀_sm ^ 3 ≤ L₀_sm / ε ^ 4 ∧
      L₀_sm * Δ / ε ^ 2 = L₀_sm * Δ * ε ^ (-2 : ℝ) := by
    have ht := (tendsto_rpow_neg_atTop_nhdsWithin 4 (by norm_num)).eventually_ge_atTop
      ((L₁_sm ^ 4 / L₀_sm ^ 3) / L₀_sm)
    filter_upwards [self_mem_nhdsWithin, ht] with ε hε hle
    refine ⟨hε, ?_, ?_⟩
    · have hdiv : L₀_sm * (ε ^ (-4 : ℝ)) = L₀_sm / ε ^ 4 := by
        rw [Real.rpow_neg hε.le, Real.rpow_ofNat, div_eq_mul_inv]
      rw [← hdiv]
      exact (div_le_iff₀' hL₀).mp hle
    · rw [Real.rpow_neg hε.le, Real.rpow_ofNat, div_eq_mul_inv]
  have hconst : (fun _ : ℝ ↦ L₁_sm ^ 2 * Δ / L₀_sm) =O[𝓝[>] 0] (fun ε : ℝ ↦ ε ^ (-4 : ℝ)) := by
    refine IsBigO.of_bound |L₁_sm ^ 2 * Δ / L₀_sm| ?_
    filter_upwards [self_mem_nhdsWithin, one_le_rpow_neg_eventually 4] with ε hε h1
    rw [Real.norm_eq_abs, Real.norm_of_nonneg (Real.rpow_nonneg hε.le _)]
    exact le_mul_of_one_le_right (abs_nonneg _) (by simpa [Nat.cast_ofNat] using h1)
  have hmax : (fun ε : ℝ ↦ Δ * σTilde ^ 2 * max (L₀_sm / ε ^ 4) (L₁_sm ^ 4 / L₀_sm ^ 3)) =O[𝓝[>] 0]
      (fun ε : ℝ ↦ ε ^ (-4 : ℝ)) := by
    refine IsBigO.of_bound |Δ * σTilde ^ 2 * L₀_sm| ?_
    filter_upwards [hdom] with ε ⟨hε0, hle, _⟩
    rw [max_eq_left hle, div_eq_mul_inv, ← Real.rpow_ofNat ε 4, ← Real.rpow_neg hε0.le]
    have heq : Δ * σTilde ^ 2 * (L₀_sm * ε ^ (-4 : ℝ)) =
        (Δ * σTilde ^ 2 * L₀_sm) * ε ^ (-4 : ℝ) := by ring
    rw [heq, Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg hε0.le _), Real.norm_eq_abs,
      abs_of_nonneg (Real.rpow_nonneg hε0.le _)]
  have h1 : (fun ε : ℝ ↦ L₀_sm * Δ / ε ^ 2) =O[𝓝[>] 0] (fun ε : ℝ ↦ ε ^ (-4 : ℝ)) := by
    refine (inv_rpow_sq_isBigO_four.const_mul_left (L₀_sm * Δ)).congr' ?_ EventuallyEq.rfl
    filter_upwards [hdom] with ε ⟨_, _, heq⟩; exact heq.symm
  have hcomb := ((h1.add hconst).add hmax).const_mul_left C_out
  have hne : Δ * σTilde ^ 2 ≠ 0 := mul_ne_zero hΔ (pow_ne_zero 2 hσTilde)
  have hscale : (fun ε : ℝ ↦ ε ^ (-4 : ℝ)) =O[𝓝[>] 0]
      (fun ε : ℝ ↦ Δ * σTilde ^ 2 * ε ^ (-4 : ℝ)) := by
    have h0 := (isBigO_refl (fun ε : ℝ ↦ ε ^ (-4 : ℝ)) (𝓝[>] 0)).const_mul_right hne
    simpa [mul_assoc] using h0
  exact hcomb.trans hscale

private lemma stoch_total_isBigO {M : ℕ} {C_out C_in Δ σTilde σ L₀_sm L₁_sm p : ℝ}
    (hL₀ : 0 < L₀_sm) (hΔ : Δ ≠ 0) (hσTilde : σTilde ≠ 0) :
    (fun ε : ℝ ↦ totalOracleCalls M
        (C_out * (L₀_sm * Δ / ε ^ 2 + L₁_sm ^ 2 * Δ / L₀_sm +
          Δ * σTilde ^ 2 * max (L₀_sm / ε ^ 4) (L₁_sm ^ 4 / L₀_sm ^ 3)))
        (C_in * stochInnerSteps σ (ε ^ p))) =O[𝓝[>] 0]
      (fun ε : ℝ ↦ (M : ℝ) * Δ * σTilde ^ 2 * σ ^ 2 * ε ^ (-(4 + p))) := by
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · simp only [totalOracleCalls_apply, Nat.cast_zero, zero_mul, isBigO_refl]
  · have hM_ne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
    have hout := (outer_clipped_isBigO_inv_four (C_out := C_out) (L₁_sm := L₁_sm) hL₀ hΔ
      hσTilde).const_mul_left (M : ℝ)
    have hin : (fun ε : ℝ ↦ C_in * stochInnerSteps σ (ε ^ p)) =O[𝓝[>] 0]
        (fun ε : ℝ ↦ σ ^ 2 * ε ^ (-p)) := by
      refine ((isBigO_refl (fun ε : ℝ ↦ σ ^ 2 * ε ^ (-p)) (𝓝[>] 0)).const_mul_left
        C_in).congr' ?_ EventuallyEq.rfl
      filter_upwards [self_mem_nhdsWithin] with ε hε
      simp only [stochInnerSteps_apply, Real.rpow_neg hε.le]
    have hmul : (fun ε : ℝ ↦ totalOracleCalls M
          (C_out * (L₀_sm * Δ / ε ^ 2 + L₁_sm ^ 2 * Δ / L₀_sm +
            Δ * σTilde ^ 2 * max (L₀_sm / ε ^ 4) (L₁_sm ^ 4 / L₀_sm ^ 3)))
          (C_in * stochInnerSteps σ (ε ^ p))) =O[𝓝[>] 0]
        (fun ε : ℝ ↦ Δ * σTilde ^ 2 * σ ^ 2 * ε ^ (-(4 + p))) := by
      refine (hout.mul hin).congr' ?_ ?_
      · filter_upwards with ε; simp only [totalOracleCalls_apply]
      · filter_upwards [self_mem_nhdsWithin] with ε hε
        have hexp : ε ^ (-4 : ℝ) * ε ^ (-p) = ε ^ (-(4 + p)) := by
          rw [← Real.rpow_add hε]; congr 1; ring
        calc (Δ * σTilde ^ 2 * ε ^ (-4 : ℝ)) * (σ ^ 2 * ε ^ (-p))
            = Δ * σTilde ^ 2 * σ ^ 2 * (ε ^ (-4 : ℝ) * ε ^ (-p)) := by ring
          _ = Δ * σTilde ^ 2 * σ ^ 2 * ε ^ (-(4 + p)) := by rw [hexp]
    refine hmul.trans ?_
    have hsc := (isBigO_refl (fun ε : ℝ ↦ Δ * σTilde ^ 2 * σ ^ 2 * ε ^ (-(4 + p)))
      (𝓝[>] 0)).const_mul_right hM_ne
    refine hsc.congr' EventuallyEq.rfl ?_
    filter_upwards with ε; ring

/-- Full asymptotic total oracle complexity `O(M Δ σ̃² σ² ε⁻⁶)` of FO-B-MAML + ClippedGD with
the forward estimator (`δ = ε ^ 2`) as `ε → 0⁺` (`main.tex:445`). -/
theorem forwardTotalComplexity_isBigO {M : ℕ} {C_out C_in Δ σTilde σ L₀_sm L₁_sm : ℝ}
    (hL₀ : 0 < L₀_sm) (hΔ : Δ ≠ 0) (hσTilde : σTilde ≠ 0) :
    (fun ε : ℝ ↦ totalOracleCalls M
        (C_out * (L₀_sm * Δ / ε ^ 2 + L₁_sm ^ 2 * Δ / L₀_sm +
          Δ * σTilde ^ 2 * max (L₀_sm / ε ^ 4) (L₁_sm ^ 4 / L₀_sm ^ 3)))
        (C_in * stochInnerSteps σ (ε ^ 2))) =O[𝓝[>] 0]
      (fun ε : ℝ ↦ (M : ℝ) * Δ * σTilde ^ 2 * σ ^ 2 * ε ^ (-6 : ℝ)) := by
  have h := stoch_total_isBigO (M := M) (C_out := C_out) (C_in := C_in)
    (σ := σ) (L₁_sm := L₁_sm) (p := 2) hL₀ hΔ hσTilde
  simpa only [Real.rpow_two, show -(4 + (2 : ℝ)) = -6 by norm_num] using h

/-- Full asymptotic total oracle complexity `O(M Δ σ̃² σ² ε⁻⁵·⁵)` of FO-B-MAML + ClippedGD with
the symmetric estimator (`δ = ε ^ (3 / 2 : ℝ)`) as `ε → 0⁺` (`main.tex:446`). -/
theorem symmetricTotalComplexity_isBigO {M : ℕ} {C_out C_in Δ σTilde σ L₀_sm L₁_sm : ℝ}
    (hL₀ : 0 < L₀_sm) (hΔ : Δ ≠ 0) (hσTilde : σTilde ≠ 0) :
    (fun ε : ℝ ↦ totalOracleCalls M
        (C_out * (L₀_sm * Δ / ε ^ 2 + L₁_sm ^ 2 * Δ / L₀_sm +
          Δ * σTilde ^ 2 * max (L₀_sm / ε ^ 4) (L₁_sm ^ 4 / L₀_sm ^ 3)))
        (C_in * stochInnerSteps σ (ε ^ (3 / 2 : ℝ)))) =O[𝓝[>] 0]
      (fun ε : ℝ ↦ (M : ℝ) * Δ * σTilde ^ 2 * σ ^ 2 * ε ^ (-(11 / 2 : ℝ))) := by
  have h := stoch_total_isBigO (M := M) (C_out := C_out) (C_in := C_in)
    (σ := σ) (L₁_sm := L₁_sm) (p := 3 / 2) hL₀ hΔ hσTilde
  simpa only [show -(4 + (3 / 2 : ℝ)) = -(11 / 2 : ℝ) by norm_num] using h

/-- Strict `ε ^ (1 / 2)` speedup (`=o[𝓝[>] 0]`) of the symmetric total oracle complexity over the
forward total oracle complexity (`main.tex:449`). -/
theorem symmetric_vs_forward_complexity_isLittleO {M : ℕ}
    {C_out C_in Δ σTilde σ L₀_sm L₁_sm : ℝ} :
    (fun ε : ℝ ↦ totalOracleCalls M
        (C_out * (L₀_sm * Δ / ε ^ 2 + L₁_sm ^ 2 * Δ / L₀_sm +
          Δ * σTilde ^ 2 * max (L₀_sm / ε ^ 4) (L₁_sm ^ 4 / L₀_sm ^ 3)))
        (C_in * stochInnerSteps σ (ε ^ (3 / 2 : ℝ)))) =o[𝓝[>] 0]
      (fun ε : ℝ ↦ totalOracleCalls M
        (C_out * (L₀_sm * Δ / ε ^ 2 + L₁_sm ^ 2 * Δ / L₀_sm +
          Δ * σTilde ^ 2 * max (L₀_sm / ε ^ 4) (L₁_sm ^ 4 / L₀_sm ^ 3)))
        (C_in * stochInnerSteps σ (ε ^ 2))) := by
  have hsqrt : (fun ε : ℝ ↦ ε ^ (1 / 2 : ℝ)) =o[𝓝[>] 0] (fun _ : ℝ ↦ (1 : ℝ)) := by
    rw [isLittleO_iff_tendsto (fun _ h ↦ absurd h one_ne_zero)]
    have hcont : ContinuousAt (fun ε : ℝ ↦ ε ^ (1 / 2 : ℝ)) 0 :=
      Real.continuousAt_rpow_const 0 (1 / 2) (Or.inr (by norm_num))
    simpa [Real.zero_rpow (by norm_num : (1 / 2 : ℝ) ≠ 0)] using
      hcont.tendsto.mono_left nhdsWithin_le_nhds
  let fwd : ℝ → ℝ := fun ε ↦ totalOracleCalls M
    (C_out * (L₀_sm * Δ / ε ^ 2 + L₁_sm ^ 2 * Δ / L₀_sm +
      Δ * σTilde ^ 2 * max (L₀_sm / ε ^ 4) (L₁_sm ^ 4 / L₀_sm ^ 3)))
    (C_in * stochInnerSteps σ (ε ^ 2))
  refine (hsqrt.mul_isBigO (isBigO_refl fwd (𝓝[>] 0))).congr' ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with ε hε
    have hexp : (ε ^ (3 / 2 : ℝ))⁻¹ = ε ^ (1 / 2 : ℝ) * (ε ^ 2)⁻¹ := by
      rw [← Real.rpow_ofNat ε 2, ← Real.rpow_neg hε.le, ← Real.rpow_neg hε.le,
        ← Real.rpow_add hε]
      congr 1; norm_num
    simp only [fwd, totalOracleCalls_apply, stochInnerSteps_apply, hexp]
    ring
  · filter_upwards with ε; simp only [fwd, one_mul]

private lemma det_table1_isBigO {C_out C_in Δ L₀_sm L₁_sm κ c p : ℝ} (hc : 0 < c) (hp : 0 < p) :
    (fun ε : ℝ ↦ totalOracleCalls 1 (C_out * (L₀_sm * Δ / ε ^ 2 + L₁_sm ^ 2 * Δ / L₀_sm))
        (C_in * detInnerSteps κ (c * ε ^ p))) =O[𝓝[>] 0]
      (fun ε : ℝ ↦ ε ^ (-2 : ℝ) * Real.sqrt κ * Real.log (ε⁻¹)) := by
  have hout : (fun ε : ℝ ↦ C_out * (L₀_sm * Δ / ε ^ 2 + L₁_sm ^ 2 * Δ / L₀_sm)) =O[𝓝[>] 0]
      (fun ε : ℝ ↦ ε ^ (-2 : ℝ)) := by
    have h1 : (fun ε : ℝ ↦ L₀_sm * Δ / ε ^ 2) =O[𝓝[>] 0] (fun ε : ℝ ↦ ε ^ (-2 : ℝ)) := by
      refine ((isBigO_refl (fun ε : ℝ ↦ ε ^ (-2 : ℝ)) (𝓝[>] 0)).const_mul_left
        (L₀_sm * Δ)).congr' ?_ EventuallyEq.rfl
      filter_upwards [self_mem_nhdsWithin] with ε hε
      rw [Real.rpow_neg hε.le, Real.rpow_ofNat, div_eq_mul_inv]
    have h2 : (fun _ : ℝ ↦ L₁_sm ^ 2 * Δ / L₀_sm) =O[𝓝[>] 0] (fun ε : ℝ ↦ ε ^ (-2 : ℝ)) := by
      refine IsBigO.of_bound |L₁_sm ^ 2 * Δ / L₀_sm| ?_
      filter_upwards [self_mem_nhdsWithin, one_le_rpow_neg_eventually 2] with ε hε h1'
      rw [Real.norm_eq_abs, Real.norm_of_nonneg (Real.rpow_nonneg hε.le _)]
      exact le_mul_of_one_le_right (abs_nonneg _) (by simpa [Nat.cast_ofNat] using h1')
    exact (h1.add h2).const_mul_left C_out
  have hin : (fun ε : ℝ ↦ C_in * detInnerSteps κ (c * ε ^ p)) =O[𝓝[>] 0]
      (fun ε : ℝ ↦ Real.sqrt κ * Real.log (ε⁻¹)) := by
    have htlog : Tendsto (fun ε : ℝ ↦ Real.log (ε⁻¹)) (𝓝[>] 0) atTop :=
      Real.tendsto_log_atTop.comp tendsto_inv_nhdsGT_zero
    refine IsBigO.of_bound (|C_in| * (p + 1)) ?_
    filter_upwards [self_mem_nhdsWithin, htlog.eventually_ge_atTop |Real.log c|,
      htlog.eventually_ge_atTop 1] with ε hε hc_le h1_le
    have hlog_pos : 0 < Real.log (ε⁻¹) := lt_of_lt_of_le zero_lt_one h1_le
    have hlog : Real.log ((c * ε ^ p)⁻¹) = p * Real.log (ε⁻¹) - Real.log c := by
      rw [mul_inv, Real.log_mul (inv_ne_zero hc.ne') (inv_ne_zero (Real.rpow_pos_of_pos hε p).ne'),
        Real.log_inv, ← Real.inv_rpow hε.le, Real.log_rpow (inv_pos.mpr hε)]
      ring
    have hbd : |p * Real.log (ε⁻¹) - Real.log c| ≤ (p + 1) * Real.log (ε⁻¹) := by
      calc |p * Real.log (ε⁻¹) - Real.log c|
          ≤ |p * Real.log (ε⁻¹)| + |Real.log c| := abs_sub _ _
        _ = p * Real.log (ε⁻¹) + |Real.log c| := by
            rw [abs_of_nonneg (mul_nonneg hp.le hlog_pos.le)]
        _ ≤ p * Real.log (ε⁻¹) + Real.log (ε⁻¹) := add_le_add_right hc_le _
        _ = (p + 1) * Real.log (ε⁻¹) := by ring
    simp only [detInnerSteps_apply, hlog, Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (Real.sqrt_nonneg κ), abs_of_nonneg hlog_pos.le]
    calc |C_in| * (Real.sqrt κ * |p * Real.log (ε⁻¹) - Real.log c|)
        ≤ |C_in| * (Real.sqrt κ * ((p + 1) * Real.log (ε⁻¹))) := by gcongr
      _ = |C_in| * (p + 1) * (Real.sqrt κ * Real.log (ε⁻¹)) := by ring
  refine (hout.mul hin).congr' ?_ ?_
  · filter_upwards with ε; simp only [totalOracleCalls_apply, Nat.cast_one, one_mul]
  · filter_upwards with ε; ring

/-- Table 1 (`tab:1`, `main.tex:464`) deterministic total oracle complexity
`O(ε⁻² √κ log(1 / ε))` for the forward estimator (`M = 1`, `δ = c_f * ε ^ 2`). -/
theorem det_forward_table1_isBigO {C_out C_in Δ L₀_sm L₁_sm κ c_f : ℝ} (hc : 0 < c_f) :
    (fun ε : ℝ ↦ totalOracleCalls 1 (C_out * (L₀_sm * Δ / ε ^ 2 + L₁_sm ^ 2 * Δ / L₀_sm))
        (C_in * detInnerSteps κ (c_f * ε ^ 2))) =O[𝓝[>] 0]
      (fun ε : ℝ ↦ ε ^ (-2 : ℝ) * Real.sqrt κ * Real.log (ε⁻¹)) := by
  simpa only [Real.rpow_two] using
    det_table1_isBigO (C_out := C_out) (C_in := C_in) (Δ := Δ) (L₀_sm := L₀_sm) (L₁_sm := L₁_sm)
      (κ := κ) (c := c_f) (p := 2) hc (by norm_num)

/-- Table 1 (`tab:1`, `main.tex:465`) deterministic total oracle complexity
`O(ε⁻² √κ log(1 / ε))` for the symmetric estimator (`M = 1`, `δ = c_s * ε ^ (3 / 2)`). -/
theorem det_symmetric_table1_isBigO {C_out C_in Δ L₀_sm L₁_sm κ c_s : ℝ} (hc : 0 < c_s) :
    (fun ε : ℝ ↦ totalOracleCalls 1 (C_out * (L₀_sm * Δ / ε ^ 2 + L₁_sm ^ 2 * Δ / L₀_sm))
        (C_in * detInnerSteps κ (c_s * ε ^ (3 / 2 : ℝ)))) =O[𝓝[>] 0]
      (fun ε : ℝ ↦ ε ^ (-2 : ℝ) * Real.sqrt κ * Real.log (ε⁻¹)) :=
  det_table1_isBigO hc (by norm_num)

end ComplexityBounds

/-! ### Non-Asymptotic Combined Complexity Guarantees (`𝔼‖∇ F(θ_t)‖ ≤ ε`) -/

section CombinedComplexity
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- **Non-Asymptotic Combined Forward Complexity (`Th1` + inner schedule):** choosing
`r = if 0 < L₁ then min (ε / (2 * B_f)) ((lam - LHat₁) / (2 * c_ν * L₁)) else ε / (2 * B_f)`,
`δ = r ^ 2`, and `ν = c_ν * r`, running Algorithm 1 + ClippedGD at target `ε / 2` guarantees
`𝔼‖∇ F(θ_t)‖ ≤ ε` across all `0 ≤ L₁` with positive outer zeroth-order modulus `L₀_sm > 0`. -/
theorem foBmaml_clippedGD_forward_combined_complexity {T B M : ℕ}
    {L₀ L₁ LHat₁ LHat₂ lam ζ FStar ε c_ν : ℝ} {f fHat : Fin M → H → ℝ}
    (hT : 0 < T) (hB : 0 < B) (hBM : B ≤ M)
    (htrain : ∀ i : Fin M, TrainRegularity LHat₁ LHat₂ (fHat i))
    (htest : ∀ i : Fin M, TestRegularity L₀ L₁ (f i)) (hlam_pos : 0 < lam)
    (hlam : 2 * LHat₁ ≤ lam) (hsim : HasTaskSimilarity f fHat lam ζ)
    (hL₀_sm : 0 < smoothConstL0 L₁ + smoothConstL1 LHat₂ lam * ζ)
    (hc_ν : 0 < c_ν) (hε : 0 < ε) (θ₀ : H) (hlow : ∀ θ, FStar ≤ bmamlObj f fHat lam θ)
    (hT_bound : let L₀_sm := smoothConstL0 L₁ + smoothConstL1 LHat₂ lam * ζ
      let L₁_sm := smoothConstL1 LHat₂ lam
      let σTilde := Real.sqrt (2 * outerTaskVariance M B ζ)
      let Δ := bmamlObj f fHat lam θ₀ - FStar
      131072 * (L₀_sm * Δ / (ε / 2) ^ 2 + L₁_sm ^ 2 * Δ / L₀_sm +
        Δ * σTilde ^ 2 * max (L₀_sm / (ε / 2) ^ 4) (L₁_sm ^ 4 / L₀_sm ^ 3)) ≤ (T : ℝ))
    (φNu φZero : ℕ → H → Fin M → H)
    (hNu :
      let r := if 0 < L₁
        then min (ε / (2 * forwardBiasCoeff L₀ L₁ LHat₂ lam (lam - LHat₁) c_ν))
          ((lam - LHat₁) / (2 * c_ν * L₁))
        else ε / (2 * forwardBiasCoeff L₀ L₁ LHat₂ lam (lam - LHat₁) c_ν)
      ∀ t z i, IsApproxPerturbedSol (f i) (fHat i) lam (c_ν * r) (r ^ 2) z (φNu t z i))
    (hZero :
      let r := if 0 < L₁
        then min (ε / (2 * forwardBiasCoeff L₀ L₁ LHat₂ lam (lam - LHat₁) c_ν))
          ((lam - LHat₁) / (2 * c_ν * L₁))
        else ε / (2 * forwardBiasCoeff L₀ L₁ LHat₂ lam (lam - LHat₁) c_ν)
      ∀ t z i, IsApproxPerturbedSol (f i) (fHat i) lam 0 (r ^ 2) z (φZero t z i)) :
    let L₀_sm := smoothConstL0 L₁ + smoothConstL1 LHat₂ lam * ζ
    let L₁_sm := smoothConstL1 LHat₂ lam
    let σTilde := Real.sqrt (2 * outerTaskVariance M B ζ)
    let r := if 0 < L₁
      then min (ε / (2 * forwardBiasCoeff L₀ L₁ LHat₂ lam (lam - LHat₁) c_ν))
        ((lam - LHat₁) / (2 * c_ν * L₁))
      else ε / (2 * forwardBiasCoeff L₀ L₁ LHat₂ lam (lam - LHat₁) c_ν)
    let traj := stochasticTraj θ₀ fun k θ s ↦ adaptiveClippedGDStep L₀_sm L₁_sm (ε / 2) σTilde θ
      (foBmamlBatchForwardEst lam (c_ν * r) (φNu k θ) (φZero k θ) s)
    ∃ t : Fin T, ∫ ω, ‖gradient (bmamlObj f fHat lam) (traj t.1 ω)‖
        ∂(Measure.pi fun _ : Fin T ↦ withoutReplacementBatchLaw B M) ≤ ε := by
  have i₀ : Fin M := ⟨0, lt_of_lt_of_le hB hBM⟩
  have hlt : LHat₁ < lam := by linarith [(htrain i₀).nonneg_LHat₁]
  have hμ : 0 < lam - LHat₁ := sub_pos.mpr hlt
  have hB_pos := forwardBiasCoeff_pos (htest i₀).nonneg_L₀ (htest i₀).nonneg_L₁
    (htrain i₀).nonneg_LHat₂ hlam_pos hμ hc_ν
  set B_f := forwardBiasCoeff L₀ L₁ LHat₂ lam (lam - LHat₁) c_ν
  set r := if 0 < L₁
    then min (ε / (2 * B_f)) ((lam - LHat₁) / (2 * c_ν * L₁))
    else ε / (2 * B_f)
  have hr_pos : 0 < r := by
    dsimp [r]; split_ifs with hL₁
    · exact lt_min (by positivity) (by positivity)
    · positivity
  have hr_le : r ≤ ε / (2 * B_f) := by
    dsimp [r]; split_ifs
    · exact min_le_left _ _
    · exact le_rfl
  have hδ : 0 < r ^ 2 := sq_pos_of_pos hr_pos
  have hν_eq : c_ν * r = c_ν * Real.sqrt (r ^ 2) := by rw [Real.sqrt_sq hr_pos.le]
  have hν_lt : |c_ν * r| * L₁ < lam - LHat₁ := by
    by_cases hL₁ : 0 < L₁
    · have hle : r ≤ (lam - LHat₁) / (2 * c_ν * L₁) := by
        dsimp [r]; split_ifs; exact min_le_right _ _
      rw [abs_of_pos (mul_pos hc_ν hr_pos)]
      calc c_ν * r * L₁ ≤ c_ν * ((lam - LHat₁) / (2 * c_ν * L₁)) * L₁ := by gcongr
        _ = (lam - LHat₁) / 2 := by field_simp [hc_ν.ne', hL₁.ne']
        _ < lam - LHat₁ := by linarith
    · have hL₁_eq : L₁ = 0 := le_antisymm (not_lt.mp hL₁) (htest i₀).nonneg_L₁
      simpa [hL₁_eq] using hμ
  obtain ⟨t, ht⟩ := foBmaml_clippedGD_stochastic_forward_convergence hT hB hBM htrain htest
    hlam_pos hlam hsim hL₀_sm hδ hc_ν hν_eq hν_lt (half_pos hε) θ₀ hlow hNu hZero hT_bound
  refine ⟨t, ht.trans ?_⟩
  have hbias_le : 96 * (|lam| * (forwardBiasConst L₀ L₁ LHat₂ (lam - LHat₁) * c_ν + 2 / c_ν) *
      Real.sqrt (r ^ 2)) ≤ ε / 2 := by
    have hsqrt : Real.sqrt (r ^ 2) = r := Real.sqrt_sq hr_pos.le
    have hre : 96 * (|lam| * (forwardBiasConst L₀ L₁ LHat₂ (lam - LHat₁) * c_ν + 2 / c_ν) *
        Real.sqrt (r ^ 2)) = B_f * r := by
      rw [hsqrt]; simp only [B_f, forwardBiasCoeff_apply]; ring
    rw [hre]
    calc B_f * r ≤ B_f * (ε / (2 * B_f)) := mul_le_mul_of_nonneg_left hr_le hB_pos.le
      _ = ε / 2 := by field_simp [hB_pos.ne']
  linarith

/-- **Non-Asymptotic Combined Symmetric Complexity (`Th1` + inner schedule):** choosing
`r = if 0 < L₁ then min (√(ε / (2 * B_s))) ((lam - LHat₁) / (2 * c_ν * L₁)) else √(ε / (2 * B_s))`,
`δ = r ^ 3`, and `ν = c_ν * r`, running Algorithm 1 + ClippedGD at target `ε / 2` guarantees
`𝔼‖∇ F(θ_t)‖ ≤ ε` across all `0 ≤ L₁` with positive outer zeroth-order modulus `L₀_sm > 0`. -/
theorem foBmaml_clippedGD_symmetric_combined_complexity {T B M : ℕ}
    {L₀ L₁ L₂ LHat₁ LHat₂ LHat₃ lam ζ FStar ε c_ν : ℝ} {f fHat : Fin M → H → ℝ}
    (hT : 0 < T) (hB : 0 < B) (hBM : B ≤ M)
    (htrain : ∀ i : Fin M, TrainHigherRegularity LHat₁ LHat₂ LHat₃ (fHat i))
    (htest : ∀ i : Fin M, TestHigherRegularity L₀ L₁ L₂ (f i)) (hlam_pos : 0 < lam)
    (hlam : 2 * LHat₁ ≤ lam) (hsim : HasTaskSimilarity f fHat lam ζ)
    (hL₀_sm : 0 < smoothConstL0 L₁ + smoothConstL1 LHat₂ lam * ζ)
    (hc_ν : 0 < c_ν) (hε : 0 < ε) (θ₀ : H) (hlow : ∀ θ, FStar ≤ bmamlObj f fHat lam θ)
    (hT_bound : let L₀_sm := smoothConstL0 L₁ + smoothConstL1 LHat₂ lam * ζ
      let L₁_sm := smoothConstL1 LHat₂ lam
      let σTilde := Real.sqrt (2 * outerTaskVariance M B ζ)
      let Δ := bmamlObj f fHat lam θ₀ - FStar
      131072 * (L₀_sm * Δ / (ε / 2) ^ 2 + L₁_sm ^ 2 * Δ / L₀_sm +
        Δ * σTilde ^ 2 * max (L₀_sm / (ε / 2) ^ 4) (L₁_sm ^ 4 / L₀_sm ^ 3)) ≤ (T : ℝ))
    (φPos φNeg : ℕ → H → Fin M → H)
    (hPos :
      let r := if 0 < L₁
        then min (Real.sqrt (ε / (2 * symmetricBiasCoeff L₀ L₁ L₂ LHat₂ LHat₃ lam
            (lam - LHat₁) c_ν))) ((lam - LHat₁) / (2 * c_ν * L₁))
        else Real.sqrt (ε / (2 * symmetricBiasCoeff L₀ L₁ L₂ LHat₂ LHat₃ lam
            (lam - LHat₁) c_ν))
      ∀ t z i, IsApproxPerturbedSol (f i) (fHat i) lam (c_ν * r) (r ^ 3) z (φPos t z i))
    (hNeg :
      let r := if 0 < L₁
        then min (Real.sqrt (ε / (2 * symmetricBiasCoeff L₀ L₁ L₂ LHat₂ LHat₃ lam
            (lam - LHat₁) c_ν))) ((lam - LHat₁) / (2 * c_ν * L₁))
        else Real.sqrt (ε / (2 * symmetricBiasCoeff L₀ L₁ L₂ LHat₂ LHat₃ lam
            (lam - LHat₁) c_ν))
      ∀ t z i, IsApproxPerturbedSol (f i) (fHat i) lam (-(c_ν * r)) (r ^ 3) z (φNeg t z i)) :
    let L₀_sm := smoothConstL0 L₁ + smoothConstL1 LHat₂ lam * ζ
    let L₁_sm := smoothConstL1 LHat₂ lam
    let σTilde := Real.sqrt (2 * outerTaskVariance M B ζ)
    let r := if 0 < L₁
      then min (Real.sqrt (ε / (2 * symmetricBiasCoeff L₀ L₁ L₂ LHat₂ LHat₃ lam
          (lam - LHat₁) c_ν))) ((lam - LHat₁) / (2 * c_ν * L₁))
      else Real.sqrt (ε / (2 * symmetricBiasCoeff L₀ L₁ L₂ LHat₂ LHat₃ lam
          (lam - LHat₁) c_ν))
    let traj := stochasticTraj θ₀ fun k θ s ↦ adaptiveClippedGDStep L₀_sm L₁_sm (ε / 2) σTilde θ
      (foBmamlBatchSymmetricEst lam (c_ν * r) (φPos k θ) (φNeg k θ) s)
    ∃ t : Fin T, ∫ ω, ‖gradient (bmamlObj f fHat lam) (traj t.1 ω)‖
        ∂(Measure.pi fun _ : Fin T ↦ withoutReplacementBatchLaw B M) ≤ ε := by
  have i₀ : Fin M := ⟨0, lt_of_lt_of_le hB hBM⟩
  have hlt : LHat₁ < lam := by linarith [(htrain i₀).nonneg_LHat₁]
  have hμ : 0 < lam - LHat₁ := sub_pos.mpr hlt
  have hB_pos := symmetricBiasCoeff_pos (htest i₀).nonneg_L₀ (htest i₀).nonneg_L₁
    (htest i₀).nonneg_L₂ (htrain i₀).nonneg_LHat₂ (htrain i₀).nonneg_LHat₃ hlam_pos hμ hc_ν
  set B_s := symmetricBiasCoeff L₀ L₁ L₂ LHat₂ LHat₃ lam (lam - LHat₁) c_ν
  set r := if 0 < L₁
    then min (Real.sqrt (ε / (2 * B_s))) ((lam - LHat₁) / (2 * c_ν * L₁))
    else Real.sqrt (ε / (2 * B_s))
  have hr_pos : 0 < r := by
    dsimp [r]; split_ifs with hL₁
    · exact lt_min (Real.sqrt_pos.mpr (by positivity)) (by positivity)
    · exact Real.sqrt_pos.mpr (by positivity)
  have hr_le : r ≤ Real.sqrt (ε / (2 * B_s)) := by
    dsimp [r]; split_ifs
    · exact min_le_left _ _
    · exact le_rfl
  have hδ : 0 < r ^ 3 := pow_pos hr_pos 3
  have hr13 : (r ^ 3) ^ (1 / 3 : ℝ) = r := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hr_pos.le]; norm_num
  have hr23 : (r ^ 3) ^ (2 / 3 : ℝ) = r ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hr_pos.le, ← Real.rpow_natCast r 2]
    congr 1; norm_num
  have hν_eq : c_ν * r = c_ν * (r ^ 3) ^ (1 / 3 : ℝ) := by rw [hr13]
  have hν_lt : |c_ν * r| * L₁ < lam - LHat₁ := by
    by_cases hL₁ : 0 < L₁
    · have hle : r ≤ (lam - LHat₁) / (2 * c_ν * L₁) := by
        dsimp [r]; split_ifs; exact min_le_right _ _
      rw [abs_of_pos (mul_pos hc_ν hr_pos)]
      calc c_ν * r * L₁ ≤ c_ν * ((lam - LHat₁) / (2 * c_ν * L₁)) * L₁ := by gcongr
        _ = (lam - LHat₁) / 2 := by field_simp [hc_ν.ne', hL₁.ne']
        _ < lam - LHat₁ := by linarith
    · have hL₁_eq : L₁ = 0 := le_antisymm (not_lt.mp hL₁) (htest i₀).nonneg_L₁
      simpa [hL₁_eq] using hμ
  obtain ⟨t, ht⟩ := foBmaml_clippedGD_stochastic_symmetric_convergence hT hB hBM htrain htest
    hlam_pos hlam hsim hL₀_sm hδ hc_ν hν_eq hν_lt (half_pos hε) θ₀ hlow hPos hNeg hT_bound
  refine ⟨t, ht.trans ?_⟩
  have hbias_le : 96 * (|lam| * (symmetricBiasConst L₀ L₁ L₂ LHat₂ LHat₃ (lam - LHat₁) *
      c_ν ^ 2 + 1 / c_ν) * (r ^ 3) ^ (2 / 3 : ℝ)) ≤ ε / 2 := by
    have hre : 96 * (|lam| * (symmetricBiasConst L₀ L₁ L₂ LHat₂ LHat₃ (lam - LHat₁) *
        c_ν ^ 2 + 1 / c_ν) * (r ^ 3) ^ (2 / 3 : ℝ)) = B_s * r ^ 2 := by
      rw [hr23]; simp only [B_s, symmetricBiasCoeff_apply]; ring
    rw [hre]
    have hr_sq : r ^ 2 ≤ (Real.sqrt (ε / (2 * B_s))) ^ 2 :=
      pow_le_pow_left₀ hr_pos.le hr_le 2
    rw [Real.sq_sqrt (by positivity)] at hr_sq
    calc B_s * r ^ 2 ≤ B_s * (ε / (2 * B_s)) := mul_le_mul_of_nonneg_left hr_sq hB_pos.le
      _ = ε / 2 := by field_simp [hB_pos.ne']
  linarith

end CombinedComplexity

/-! ### Joint Intended-Domain Two-Task Non-Vacuity Witness -/

section IntendedDomainWitness

private lemma real_opNorm_fderiv_sub_le_of_deriv {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {G G' : ℝ → F} {L : ℝ} (hL : 0 ≤ L) (hG : ∀ z : ℝ, HasDerivAt G (G' z) z)
    (hlip : ∀ x y : ℝ, ‖G' x - G' y‖ ≤ L * |x - y|) (x y : ℝ) :
    ‖fderiv ℝ G x - fderiv ℝ G y‖ ≤ L * ‖x - y‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hL (norm_nonneg (x - y))) fun v ↦ ?_
  rw [sub_apply, fderiv_eq_smul_deriv, fderiv_eq_smul_deriv,
    (hG x).deriv, (hG y).deriv, ← smul_sub, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
  calc |v| * ‖G' x - G' y‖ ≤ |v| * (L * |x - y|) :=
        mul_le_mul_of_nonneg_left (hlip x y) (abs_nonneg v)
    _ = L * |x - y| * |v| := by ring

private lemma real_trainHigherRegularity_of_derivs {fHat f1 f2 f3 : ℝ → ℝ} {L₁ L₂ L₃ : ℝ}
    (hL₁ : 0 ≤ L₁) (hL₂ : 0 ≤ L₂) (hL₃ : 0 ≤ L₃) (h4 : ContDiff ℝ 4 fHat)
    (h1 : ∀ z, HasDerivAt fHat (f1 z) z) (h2 : ∀ z, HasDerivAt f1 (f2 z) z)
    (h3 : ∀ z, HasDerivAt f2 (f3 z) z) (hlip1 : ∀ x y, |f1 x - f1 y| ≤ L₁ * |x - y|)
    (hlip2 : ∀ x y, |f2 x - f2 y| ≤ L₂ * |x - y|)
    (hlip3 : ∀ x y, |f3 x - f3 y| ≤ L₃ * |x - y|) :
    TrainHigherRegularity L₁ L₂ L₃ fHat := by
  have hgrad : gradient fHat = f1 := funext fun z ↦ by rw [gradient_eq_deriv', (h1 z).deriv]
  have hfderiv1 : fderiv ℝ (gradient fHat) = fun z ↦ f2 z • ContinuousLinearMap.id ℝ ℝ := by
    funext z; apply ContinuousLinearMap.ext; intro v
    rw [hgrad, fderiv_eq_smul_deriv, (h2 z).deriv]
    simp [smul_eq_mul, mul_comm]
  rw [trainHigherRegularity_iff, trainRegularity_iff]
  refine ⟨⟨hL₁, hL₂, h4.of_le (by norm_num), fun x y ↦ ?_, fun x y ↦ ?_⟩, hL₃, h4, fun x y ↦ ?_⟩
  · simpa only [hgrad, Real.norm_eq_abs] using hlip1 x y
  · rw [hgrad]
    exact real_opNorm_fderiv_sub_le_of_deriv hL₂ h2
      (fun u v ↦ by simpa only [Real.norm_eq_abs] using hlip2 u v) x y
  · rw [hfderiv1]
    refine real_opNorm_fderiv_sub_le_of_deriv hL₃
      (fun z ↦ (h3 z).smul_const (ContinuousLinearMap.id ℝ ℝ)) (fun u v ↦ ?_) x y
    rw [← sub_smul, norm_smul, Real.norm_eq_abs]
    exact (mul_le_of_le_one_right (abs_nonneg _) ContinuousLinearMap.norm_id_le).trans (hlip3 u v)

private lemma real_testHigherRegularity_const_mul_sin {K M : ℝ} (hKM : |K| ≤ M) :
    TestHigherRegularity M M M (fun φ : ℝ ↦ K * Real.sin φ) := by
  have hM : 0 ≤ M := (abs_nonneg K).trans hKM
  have hgrad : gradient (fun φ : ℝ ↦ K * Real.sin φ) = fun z ↦ K * Real.cos z :=
    funext fun z ↦ by rw [gradient_eq_deriv', ((Real.hasDerivAt_sin z).const_mul K).deriv]
  rw [testHigherRegularity_iff, testRegularity_iff]
  refine ⟨⟨hM, hM, Real.differentiable_sin.const_mul K, fun x ↦ ?_, fun x y ↦ ?_⟩, hM,
    contDiff_const.mul Real.contDiff_sin, fun x y ↦ ?_⟩
  · rw [hgrad, Real.norm_eq_abs, abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg K) (Real.abs_cos_le_one x)).trans hKM
  · rw [hgrad, Real.norm_eq_abs, Real.norm_eq_abs, ← mul_sub, abs_mul]
    exact (mul_le_mul_of_nonneg_left (Real.abs_cos_sub_cos_le x y) (abs_nonneg K)).trans
      (mul_le_mul_of_nonneg_right hKM (abs_nonneg _))
  · rw [hgrad]
    refine real_opNorm_fderiv_sub_le_of_deriv hM
      (fun z ↦ (Real.hasDerivAt_cos z).const_mul K) (fun u v ↦ ?_) x y
    have hring : K * -Real.sin u - K * -Real.sin v = K * (Real.sin v - Real.sin u) := by ring
    rw [Real.norm_eq_abs, hring, abs_mul, abs_sub_comm]
    exact (mul_le_mul_of_nonneg_left (Real.abs_sin_sub_sin_le u v) (abs_nonneg K)).trans
      (mul_le_mul_of_nonneg_right hKM (abs_nonneg _))

/-- **Joint Non-Vacuity Witness (Theorems 1 and 2):** on the real Hilbert space `ℝ` with `M = 2`
tasks, mini-batch size `B = 1`, `lam = 4`, `μ = 3`, `LHat₁ = LHat₂ = LHat₃ = 1`,
`L₀ = L₁ = L₂ = 2`, `ζ = 8 / 3 > 0`, `FStar = -2`, `θ₀ = 0`, `f 0 φ = 2 sin φ`,
`f 1 φ = -sin φ`, `fHat 0 φ = 1 - cos φ`, `fHat 1 φ = 0`, one has `Δ = 2 > 0`,
`‖∇ F(0)‖ = 3 / 10 > 0`, `0 < outerTaskVariance 2 1 (8 / 3)`, and all hypotheses of Theorem 1
(forward and symmetric ClippedGD) and Theorem 2 (forward and symmetric SGD) hold jointly. -/
theorem intendedDomain_twoTask_joint_witness :
    let f : Fin 2 → ℝ → ℝ := fun i φ ↦ if i = 0 then 2 * Real.sin φ else -Real.sin φ
    let fHat : Fin 2 → ℝ → ℝ := fun i φ ↦ if i = 0 then 1 - Real.cos φ else 0
    let T : ℕ := 10 ^ 12
    let ε : ℝ := 1 / 10
    let ν : ℝ := 1 / 100
    let δ_f : ℝ := 1 / 10000
    let δ_s : ℝ := 1 / 1000000
    let φNu : ℕ → ℝ → Fin 2 → ℝ := fun _ z i ↦ perturbedSol (f i) (fHat i) 4 ν z
    let φNeg : ℕ → ℝ → Fin 2 → ℝ := fun _ z i ↦ perturbedSol (f i) (fHat i) 4 (-ν) z
    let φZero : ℕ → ℝ → Fin 2 → ℝ := fun _ z i ↦ innerSol (fHat i) 4 z
    (∀ i : Fin 2, TrainHigherRegularity 1 1 1 (fHat i) ∧ TestHigherRegularity 2 2 2 (f i) ∧
      IsInnerStronglyConvex 4 3 (fHat i)) ∧
    ((2 : ℝ) * 1 ≤ 4 ∧ 0 < (2 : ℝ) ∧ 0 < (4 : ℝ) ∧ 0 < classicalSmoothConst 2 2 1 4 3) ∧
    HasTaskSimilarity f fHat 4 (8 / 3) ∧
    0 < outerTaskVariance 2 1 (8 / 3) ∧
    (∀ θ : ℝ, (-2 : ℝ) ≤ bmamlObj f fHat 4 θ) ∧
    bmamlObj f fHat 4 0 - (-2) = 2 ∧
    ‖gradient (bmamlObj f fHat 4) 0‖ = 3 / 10 ∧
    (∃ t : Fin T, ∫ ω, ‖gradient (bmamlObj f fHat 4)
        (stochasticTraj (0 : ℝ) (fun k θ s ↦ adaptiveClippedGDStep
          (smoothConstL0 2 + smoothConstL1 1 4 * (8 / 3)) (smoothConstL1 1 4) ε
          (Real.sqrt (2 * outerTaskVariance 2 1 (8 / 3))) θ
          (foBmamlBatchForwardEst 4 ν (φNu k θ) (φZero k θ) s)) t.1 ω)‖
        ∂(Measure.pi fun _ : Fin T ↦ withoutReplacementBatchLaw 1 2) ≤
      ε + 96 * (|4| * (forwardBiasConst 2 2 1 (4 - 1) * 1 + 2 / 1) * Real.sqrt δ_f)) ∧
    (∃ t : Fin T, ∫ ω, ‖gradient (bmamlObj f fHat 4)
        (stochasticTraj (0 : ℝ) (fun k θ s ↦ adaptiveClippedGDStep
          (smoothConstL0 2 + smoothConstL1 1 4 * (8 / 3)) (smoothConstL1 1 4) ε
          (Real.sqrt (2 * outerTaskVariance 2 1 (8 / 3))) θ
          (foBmamlBatchSymmetricEst 4 ν (φNu k θ) (φNeg k θ) s)) t.1 ω)‖
        ∂(Measure.pi fun _ : Fin T ↦ withoutReplacementBatchLaw 1 2) ≤
      ε + 96 * (|4| * (symmetricBiasConst 2 2 2 1 1 (4 - 1) * 1 ^ 2 + 1 / 1) *
        δ_s ^ (2 / 3 : ℝ))) ∧
    (∃ t : Fin T, ∫ ω, ‖gradient (bmamlObj f fHat 4)
        (stochasticTraj (0 : ℝ) (fun k θ s ↦ sgdStep
          (sgdStepsize (classicalSmoothConst 2 2 1 4 3) ε
            (Real.sqrt (2 * outerTaskVariance 2 1 (8 / 3)))) θ
          (foBmamlBatchForwardEst 4 ν (φNu k θ) (φZero k θ) s)) t.1 ω)‖
        ∂(Measure.pi fun _ : Fin T ↦ withoutReplacementBatchLaw 1 2) ≤
      ε + 2 * (|4| * (forwardBiasConst 2 2 1 3 * 1 + 2 / 1) * Real.sqrt δ_f)) ∧
    (∃ t : Fin T, ∫ ω, ‖gradient (bmamlObj f fHat 4)
        (stochasticTraj (0 : ℝ) (fun k θ s ↦ sgdStep
          (sgdStepsize (classicalSmoothConst 2 2 1 4 3) ε
            (Real.sqrt (2 * outerTaskVariance 2 1 (8 / 3)))) θ
          (foBmamlBatchSymmetricEst 4 ν (φNu k θ) (φNeg k θ) s)) t.1 ω)‖
        ∂(Measure.pi fun _ : Fin T ↦ withoutReplacementBatchLaw 1 2) ≤
      ε + 2 * (|4| * (symmetricBiasConst 2 2 2 1 1 3 * 1 ^ 2 + 1 / 1) * δ_s ^ (2 / 3 : ℝ))) := by
  intro f fHat T ε ν δ_f δ_s φNu φNeg φZero
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  have htr0 : TrainHigherRegularity 1 1 1 (fun φ : ℝ ↦ 1 - Real.cos φ) := by
    refine real_trainHigherRegularity_of_derivs zero_le_one zero_le_one zero_le_one
      (contDiff_const.sub Real.contDiff_cos)
      (fun z ↦ by simpa using (hasDerivAt_const z (1 : ℝ)).fun_sub (Real.hasDerivAt_cos z))
      Real.hasDerivAt_sin Real.hasDerivAt_cos
      (fun x y ↦ by simpa only [one_mul] using Real.abs_sin_sub_sin_le x y)
      (fun x y ↦ by simpa only [one_mul] using Real.abs_cos_sub_cos_le x y)
      (fun x y ↦ by simpa only [neg_sub_neg, abs_sub_comm, one_mul] using
        Real.abs_sin_sub_sin_le x y)
  have htr1 : TrainHigherRegularity 1 1 1 (fun _ : ℝ ↦ (0 : ℝ)) :=
    real_trainHigherRegularity_of_derivs zero_le_one zero_le_one zero_le_one contDiff_const
      (fun z ↦ hasDerivAt_const z (0 : ℝ)) (fun z ↦ hasDerivAt_const z (0 : ℝ))
      (fun z ↦ hasDerivAt_const z (0 : ℝ))
      (fun x y ↦ by simp) (fun x y ↦ by simp) (fun x y ↦ by simp)
  have hte0 : TestHigherRegularity 2 2 2 (fun φ : ℝ ↦ 2 * Real.sin φ) :=
    real_testHigherRegularity_const_mul_sin (K := 2) (M := 2) (by norm_num)
  have hte1 : TestHigherRegularity 2 2 2 (fun φ : ℝ ↦ -Real.sin φ) := by
    have heq : (fun φ : ℝ ↦ -Real.sin φ) = fun φ : ℝ ↦ (-1 : ℝ) * Real.sin φ :=
      funext fun φ ↦ by ring
    rw [heq]
    exact real_testHigherRegularity_const_mul_sin (K := -1) (M := 2) (by norm_num)
  have hsc0 : IsInnerStronglyConvex 4 3 (fun φ : ℝ ↦ 1 - Real.cos φ) := by
    simpa only [(by norm_num : (4 : ℝ) - 1 = 3)] using
      htr0.toTrainRegularity.isInnerStronglyConvex_of_lt (by norm_num : (1 : ℝ) < 4)
  have hsc1 : IsInnerStronglyConvex 4 3 (fun _ : ℝ ↦ (0 : ℝ)) := by
    simpa only [(by norm_num : (4 : ℝ) - 1 = 3)] using
      htr1.toTrainRegularity.isInnerStronglyConvex_of_lt (by norm_num : (1 : ℝ) < 4)
  have hreg : ∀ i : Fin 2, TrainHigherRegularity 1 1 1 (fHat i) ∧
      TestHigherRegularity 2 2 2 (f i) ∧ IsInnerStronglyConvex 4 3 (fHat i) := by
    rw [Fin.forall_fin_two]
    exact ⟨⟨by simpa [fHat] using htr0, by simpa [f] using hte0, by simpa [fHat] using hsc0⟩,
      ⟨by simpa [fHat, h10] using htr1, by simpa [f, h10] using hte1,
        by simpa [fHat, h10] using hsc1⟩⟩
  have htrain : ∀ i : Fin 2, TrainHigherRegularity 1 1 1 (fHat i) := fun i ↦ (hreg i).1
  have htest : ∀ i : Fin 2, TestHigherRegularity 2 2 2 (f i) := fun i ↦ (hreg i).2.1
  have hinner : ∀ i : Fin 2, IsInnerStronglyConvex 4 3 (fHat i) := fun i ↦ (hreg i).2.2
  have hz1 : ∀ θ : ℝ, innerSol (fHat 1) 4 θ = θ := fun θ ↦
    (((hinner 1).eq_innerSol_iff_stationary (htrain 1).differentiable θ θ).mpr (by
      have h0 : fHat 1 = fun _ : ℝ ↦ (0 : ℝ) := funext fun φ ↦ by simp [fHat, h10]
      rw [h0, gradient_fun_const θ (0 : ℝ)]; simp)).symm
  have hF0_eq : bmamlTaskObj (f 0) (fHat 0) 4 = fun θ ↦ 2 * Real.sin (innerSol (fHat 0) 4 θ) := by
    ext θ; simp [bmamlTaskObj_apply, f]
  have hF1_eq : bmamlTaskObj (f 1) (fHat 1) 4 = fun θ ↦ -Real.sin θ := by
    ext θ; simp [bmamlTaskObj_apply, f, h10, hz1 θ]
  have hd_inner0 : ∀ θ : ℝ, HasDerivAt (innerSol (fHat 0) 4)
      (1 + (1 / 4 : ℝ) * Real.cos (innerSol (fHat 0) 4 θ))⁻¹ θ := fun θ ↦ by
    have hfHat0 : fHat 0 = fun φ : ℝ ↦ 1 - Real.cos φ := funext fun φ ↦ by simp [fHat]
    set z : ℝ → ℝ := innerSol (fHat 0) 4
    set ψ : ℝ → ℝ := fun φ ↦ φ + (1 / 4 : ℝ) * Real.sin φ
    have hψz : ∀ y : ℝ, ψ (z y) = y := fun y ↦ by
      have hstat := (hinner 0).gradient_innerSol (htrain 0).differentiable y
      have hd_sub : HasDerivAt (fun φ : ℝ ↦ 1 - Real.cos φ) (Real.sin (z y)) (z y) := by
        simpa using (hasDerivAt_const (z y) (1 : ℝ)).fun_sub (Real.hasDerivAt_cos (z y))
      have hgsin : gradient (fHat 0) (z y) = Real.sin (z y) := by
        rw [hfHat0, gradient_eq_deriv', hd_sub.deriv]
      rw [hgsin, smul_eq_mul] at hstat; dsimp only [ψ, z]; linarith
    have hcont : ContinuousAt z θ := by
      rw [Metric.continuousAt_iff]
      intro δ hδ
      refine ⟨(3 / 4 : ℝ) * δ, by positivity, fun y hy ↦ ?_⟩
      rw [Real.dist_eq] at hy ⊢
      have htri : |z y - z θ| - |(1 / 4 : ℝ) * (Real.sin (z y) - Real.sin (z θ))| ≤ |y - θ| := by
        have h := abs_sub_abs_le_abs_sub (z y - z θ)
          (-((1 / 4 : ℝ) * (Real.sin (z y) - Real.sin (z θ))))
        have heq : (z y - z θ) - (-((1 / 4 : ℝ) * (Real.sin (z y) - Real.sin (z θ)))) = y - θ := by
          have h1 := hψz y; have h2 := hψz θ; dsimp only [ψ] at h1 h2; linarith
        rwa [abs_neg, heq] at h
      have hq : |(1 / 4 : ℝ) * (Real.sin (z y) - Real.sin (z θ))| ≤ (1 / 4 : ℝ) * |z y - z θ| := by
        rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
        exact mul_le_mul_of_nonneg_left (Real.abs_sin_sub_sin_le (z y) (z θ)) (by norm_num)
      linarith
    have hdψ : HasDerivAt ψ (1 + (1 / 4 : ℝ) * Real.cos (z θ)) (z θ) :=
      (hasDerivAt_id (z θ)).add ((Real.hasDerivAt_sin (z θ)).const_mul (1 / 4 : ℝ))
    have hne : (1 + (1 / 4 : ℝ) * Real.cos (z θ)) ≠ 0 := by linarith [Real.neg_one_le_cos (z θ)]
    exact HasDerivAt.of_local_left_inverse hcont hdψ hne (Eventually.of_forall hψz)
  have hgrad0 : ∀ θ : ℝ, gradient (bmamlTaskObj (f 0) (fHat 0) 4) θ =
      2 * Real.cos (innerSol (fHat 0) 4 θ) *
        (1 + (1 / 4 : ℝ) * Real.cos (innerSol (fHat 0) 4 θ))⁻¹ := fun θ ↦ by
    rw [hF0_eq, gradient_eq_deriv']
    have hc : HasDerivAt (fun y ↦ 2 * Real.sin (innerSol (fHat 0) 4 y))
        (2 * (Real.cos (innerSol (fHat 0) 4 θ) *
          (1 + (1 / 4 : ℝ) * Real.cos (innerSol (fHat 0) 4 θ))⁻¹)) θ :=
      ((Real.hasDerivAt_sin (innerSol (fHat 0) 4 θ)).comp θ (hd_inner0 θ)).const_mul 2
    rw [hc.deriv]; ring
  have hgrad1 : ∀ θ : ℝ, gradient (bmamlTaskObj (f 1) (fHat 1) 4) θ = -Real.cos θ := fun θ ↦ by
    rw [hF1_eq, gradient_eq_deriv', (Real.hasDerivAt_sin θ).fun_neg.deriv]
  have hgradF : ∀ θ : ℝ, gradient (bmamlObj f fHat 4) θ =
      (2 : ℝ)⁻¹ * (gradient (bmamlTaskObj (f 0) (fHat 0) 4) θ +
        gradient (bmamlTaskObj (f 1) (fHat 1) 4) θ) := fun θ ↦ by
    rw [gradient_bmamlObj hinner (fun i ↦ (htrain i).toTrainRegularity)
      (fun i ↦ (htest i).differentiable) θ, Fin.sum_univ_two, smul_eq_mul, Nat.cast_ofNat]
  have hz0_at0 : innerSol (fHat 0) 4 0 = 0 :=
    (((hinner 0).eq_innerSol_iff_stationary (htrain 0).differentiable 0 0).mpr (by
      have hfHat0 : fHat 0 = fun φ : ℝ ↦ 1 - Real.cos φ := funext fun φ ↦ by simp [fHat]
      have hd_sub0 : HasDerivAt (fun φ : ℝ ↦ 1 - Real.cos φ) (Real.sin 0) 0 := by
        simpa using (hasDerivAt_const (0 : ℝ) (1 : ℝ)).fun_sub (Real.hasDerivAt_cos 0)
      rw [hfHat0, gradient_eq_deriv', hd_sub0.deriv, Real.sin_zero]; norm_num)).symm
  have hsim : HasTaskSimilarity f fHat 4 (8 / 3) := by
    rw [hasTaskSimilarity_iff]
    refine ⟨by norm_num, fun θ ↦ ?_⟩
    rw [Fin.sum_univ_two, hgradF θ, hgrad0 θ, hgrad1 θ]
    set c : ℝ := Real.cos (innerSol (fHat 0) 4 θ)
    set g₀ : ℝ := 2 * c * (1 + (1 / 4 : ℝ) * c)⁻¹
    have hc_lo : -1 ≤ c := Real.neg_one_le_cos _
    have hc_hi : c ≤ 1 := Real.cos_le_one _
    have hden_pos : 0 < 1 + (1 / 4 : ℝ) * c := by linarith
    have hinv_hi : (1 + (1 / 4 : ℝ) * c)⁻¹ ≤ 4 / 3 :=
      (inv_le_comm₀ hden_pos (by norm_num)).mpr (by norm_num; linarith)
    have hinv_pos : 0 < (1 + (1 / 4 : ℝ) * c)⁻¹ := inv_pos.mpr hden_pos
    have hg₀_abs : |g₀| ≤ 8 / 3 := by
      rw [show g₀ = 2 * c * (1 + (1 / 4 : ℝ) * c)⁻¹ from rfl, abs_mul, abs_mul,
        abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos hinv_pos]
      calc 2 * |c| * (1 + (1 / 4 : ℝ) * c)⁻¹ ≤ 2 * 1 * (4 / 3) :=
            mul_le_mul (mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (by norm_num))
              hinv_hi hinv_pos.le (by norm_num)
        _ = 8 / 3 := by norm_num
    have hg₀_lo : -(8 / 3) ≤ g₀ := (abs_le.mp hg₀_abs).1
    have hg₀_hi : g₀ ≤ 8 / 3 := (abs_le.mp hg₀_abs).2
    have hcos_lo : -1 ≤ Real.cos θ := Real.neg_one_le_cos θ
    have hcos_hi : Real.cos θ ≤ 1 := Real.cos_le_one θ
    simp only [Nat.cast_ofNat, Real.norm_eq_abs, sq_abs]
    nlinarith
  have hvar : 0 < outerTaskVariance 2 1 (8 / 3) := by rw [outerTaskVariance_apply]; norm_num
  have hlow : ∀ θ : ℝ, (-2 : ℝ) ≤ bmamlObj f fHat 4 θ := fun θ ↦ by
    rw [bmamlObj_apply, Fin.sum_univ_two, hF0_eq, hF1_eq]
    linarith [Real.neg_one_le_sin (innerSol (fHat 0) 4 θ), Real.sin_le_one θ]
  have hΔ : bmamlObj f fHat 4 0 - (-2) = 2 := by
    rw [bmamlObj_apply, Fin.sum_univ_two, hF0_eq, hF1_eq]
    dsimp only
    rw [hz0_at0, Real.sin_zero]; norm_num
  have hgrad_at0 : ‖gradient (bmamlObj f fHat 4) 0‖ = 3 / 10 := by
    rw [hgradF 0, hgrad0 0, hgrad1 0, hz0_at0, Real.cos_zero, Real.norm_eq_abs]; norm_num
  have hL_cl : 0 < classicalSmoothConst 2 2 1 4 3 := by
    rw [classicalSmoothConst_apply, smoothConstL0_apply, metaGradBound_apply, smoothConstL1_apply]
    norm_num
  have hT_pos : 0 < T := by positivity
  have hν_lt_two : |ν| * 2 < 4 - 1 := by simp only [ν]; norm_num
  have hν_lt_three : |ν| * 2 < 3 := by simp only [ν]; norm_num
  have hν_f : ν = 1 * Real.sqrt δ_f := by
    have : Real.sqrt (1 / 10000 : ℝ) = 1 / 100 :=
      (Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)).mpr (by norm_num)
    simp only [ν, δ_f, this, one_mul]
  have hν_s : ν = 1 * δ_s ^ (1 / 3 : ℝ) := by
    have hpow : (1 / 1000000 : ℝ) ^ (1 / 3 : ℝ) = 1 / 100 := by
      rw [show (1 / 1000000 : ℝ) = (1 / 100 : ℝ) ^ 3 by norm_num,
        ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
    simp only [ν, δ_s, hpow, one_mul]
  have happrox_f : ∀ (t : ℕ) (z : ℝ) (i : Fin 2),
      IsApproxPerturbedSol (f i) (fHat i) 4 ν δ_f z (φNu t z i) := fun _ z i ↦ by
    rw [isApproxPerturbedSol_iff, sub_self, norm_zero]; norm_num [δ_f]
  have happrox_neg : ∀ (t : ℕ) (z : ℝ) (i : Fin 2),
      IsApproxPerturbedSol (f i) (fHat i) 4 (-ν) δ_s z (φNeg t z i) := fun _ z i ↦ by
    rw [isApproxPerturbedSol_iff, sub_self, norm_zero]; norm_num [δ_s]
  have happrox_pos : ∀ (t : ℕ) (z : ℝ) (i : Fin 2),
      IsApproxPerturbedSol (f i) (fHat i) 4 ν δ_s z (φNu t z i) := fun _ z i ↦ by
    rw [isApproxPerturbedSol_iff, sub_self, norm_zero]; norm_num [δ_s]
  have happrox_0 : ∀ (t : ℕ) (z : ℝ) (i : Fin 2),
      IsApproxPerturbedSol (f i) (fHat i) 4 0 δ_f z (φZero t z i) := fun _ z i ↦ by
    rw [isApproxPerturbedSol_iff, perturbedSol_zero, sub_self, norm_zero]; norm_num [δ_f]
  have hT_clipped : 131072 * ((smoothConstL0 2 + smoothConstL1 1 4 * (8 / 3)) *
        (bmamlObj f fHat 4 0 - (-2)) / ε ^ 2 +
      (smoothConstL1 1 4) ^ 2 * (bmamlObj f fHat 4 0 - (-2)) /
        (smoothConstL0 2 + smoothConstL1 1 4 * (8 / 3)) +
      (bmamlObj f fHat 4 0 - (-2)) *
        (Real.sqrt (2 * outerTaskVariance 2 1 (8 / 3))) ^ 2 *
        max ((smoothConstL0 2 + smoothConstL1 1 4 * (8 / 3)) / ε ^ 4)
          ((smoothConstL1 1 4) ^ 4 /
            (smoothConstL0 2 + smoothConstL1 1 4 * (8 / 3)) ^ 3)) ≤ (T : ℝ) := by
    rw [hΔ, Real.sq_sqrt (by positivity)]
    norm_num [T, ε, smoothConstL0_apply, smoothConstL1_apply, outerTaskVariance_apply, max_def]
  have hT_sgd : 64 * (classicalSmoothConst 2 2 1 4 3 * (bmamlObj f fHat 4 0 - (-2)) / ε ^ 2 +
      classicalSmoothConst 2 2 1 4 3 * (bmamlObj f fHat 4 0 - (-2)) *
        (Real.sqrt (2 * outerTaskVariance 2 1 (8 / 3))) ^ 2 / ε ^ 4) ≤ (T : ℝ) := by
    rw [hΔ, Real.sq_sqrt (by positivity)]
    norm_num [T, ε, classicalSmoothConst_apply, smoothConstL0_apply, metaGradBound_apply,
      smoothConstL1_apply, outerTaskVariance_apply]
  refine ⟨hreg, ⟨by norm_num, by norm_num, by norm_num, hL_cl⟩, hsim, hvar, hlow, hΔ,
    hgrad_at0, ?_, ?_, ?_, ?_⟩
  · exact foBmaml_clippedGD_stochastic_forward_convergence hT_pos zero_lt_one (by decide)
      (fun i ↦ (htrain i).toTrainRegularity) (fun i ↦ (htest i).toTestRegularity)
      (by norm_num) (by norm_num) hsim
      (by rw [smoothConstL0_apply, smoothConstL1_apply]; norm_num) (by norm_num) zero_lt_one
      hν_f hν_lt_two (by norm_num) 0 hlow happrox_f happrox_0 hT_clipped
  · exact foBmaml_clippedGD_stochastic_symmetric_convergence hT_pos zero_lt_one (by decide)
      htrain htest (by norm_num) (by norm_num) hsim
      (by rw [smoothConstL0_apply, smoothConstL1_apply]; norm_num) (by norm_num) zero_lt_one
      hν_s hν_lt_two (by norm_num) 0 hlow happrox_pos happrox_neg hT_clipped
  · exact foBmaml_sgd_forward_convergence hT_pos zero_lt_one (by decide)
      (fun i ↦ (htrain i).toTrainRegularity) (fun i ↦ (htest i).toTestRegularity)
      hinner (by norm_num) (by norm_num) hsim hL_cl (by norm_num) zero_lt_one hν_f hν_lt_three
      (by norm_num) 0 hlow happrox_f happrox_0 hT_sgd
  · exact foBmaml_sgd_symmetric_convergence hT_pos zero_lt_one (by decide) htrain htest hinner
      (by norm_num) (by norm_num) hsim hL_cl (by norm_num) zero_lt_one hν_s hν_lt_three
      (by norm_num) 0 hlow happrox_pos happrox_neg hT_sgd

end IntendedDomainWitness

end Papers.arxiv_2409_03682
