module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jingrong Wei, Long Chen, "Accelerated
   Over-Relaxation Heavy-Ball Method: Achieving Global Accelerated Convergence with Broad
   Generalization", arXiv:2406.09772 (v2), https://arxiv.org/abs/2406.09772v2. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_09772.MonotoneAndSaddleFlow
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.Real.Sqrt

import Mathlib.Analysis.Matrix.PosDef

/-!
# Global Accelerated Convergence of `AOR-HB-saddle` (Algorithm 3 & Theorem 1.2)

Formalization of Algorithm 3 (`alg:AOR-HB saddle`), explicit discretization (`eq:explicit saddle`),
step-size optimization (`α*` and `β = 3 - 2√2`), spectral cross-term bounds (`lm:eignDBsyn`,
`lem: bound Lya cross`), and **Theorem 1.2** (`thm:convergence rate of AOR-HB-saddle`) from
Jingrong Wei and Long Chen, *Accelerated Over-Relaxation Heavy-Ball Method: Achieving Global
Accelerated Convergence with Broad Generalization* (`arXiv:2406.09772`, staged revision
`arXiv:2406.09772v2`, Sections 1 & 3 and Appendices F & G.3) on arbitrary real inner product and
Hilbert spaces under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- **Algorithm 3 & step-size optimization**: `IsAORHBSaddleStep`, `isAORHBSaddleStep_iff_explicit`,
  `aorhbSaddleSeq`, `aorhbSaddleSeq_isStep`, `aorhbSaddleStepBound`, `aorhbSaddleOptAlpha`,
  `aorhbSaddleOptAlpha_eq_alt`, `sSup_aorhbSaddleStepBound_eq_optAlpha`, `aorhbSaddleSimpleAlpha`,
  `aorhbSaddleSimpleAlpha_le_stepBound`.
- **Spectral bounds (`lm:eignDBsyn`)**: `saddleCrossMat_quad_bounds`, `saddleDμ`, `saddleDμ_def`,
  `saddleDμ_isHermitian`, `saddleBsym`, `saddleBsym_def`, `saddleBsym_isHermitian`,
  `saddleDμ_posSemidef_loewner_lower`, `saddleDμ_posSemidef_loewner_upper`,
  `saddleDμ_inv_mul_saddleBsym_eigenvector_of_svd`.
- **Modified Lyapunov & Theorem 1.2**: `saddleModifiedLyapunov`, `saddleLyapunovBregman`,
  `saddleLyapunovBregman_cross_bounds`, `saddleModifiedLyapunov_bounds`,
  `saddle_aorhb_correctionIE`, `saddleModifiedLyapunov_diff_eq`,
  `thm_convergence_rate_of_aorhb_saddle_with_step`, `thm_convergence_rate_of_aorhb_saddle`,
  `thm_convergence_rate_of_aorhb_saddle_optAlpha`,
  `thm_convergence_rate_of_aorhb_saddle_hilbert`,
  `thm_convergence_rate_of_aorhb_saddle_simple_alpha`,
  `thm_convergence_rate_of_aorhb_saddle_zero_coupling`.

## Source correspondence

From `AOR-HB-ICLR.tex` (`arXiv:2406.09772v2`):
- Section 3 Algorithm 3 (lines 611–626) and Appendix F (Eq. (50), lines 1626–1638):
  `IsAORHBSaddleStep`, `isAORHBSaddleStep_iff_explicit`, `aorhbSaddleSeq`.
- Appendix G.3 (Lemma G.1, Lemma G.2, Eqs. (58)–(67), lines 1815–2036):
  `aorhbSaddleStepBound`, `aorhbSaddleOptAlpha`, `sSup_aorhbSaddleStepBound_eq_optAlpha`,
  `saddleCrossMat_quad_bounds`, `saddleDμ_posSemidef_loewner_lower`,
  `saddleDμ_posSemidef_loewner_upper`, `saddleDμ_inv_mul_saddleBsym_eigenvector_of_svd`,
  `saddleModifiedLyapunov`, `saddleLyapunovBregman_cross_bounds`, `saddleModifiedLyapunov_bounds`,
  `saddle_aorhb_correctionIE`, `saddleModifiedLyapunov_diff_eq`.
- Section 1 Theorem 1.2 (lines 254–271 and 2038–2051):
  `thm_convergence_rate_of_aorhb_saddle_with_step`, `thm_convergence_rate_of_aorhb_saddle`,
  `thm_convergence_rate_of_aorhb_saddle_optAlpha`, `thm_convergence_rate_of_aorhb_saddle_hilbert`,
  `thm_convergence_rate_of_aorhb_saddle_simple_alpha`,
  `thm_convergence_rate_of_aorhb_saddle_zero_coupling`.

## Formalization notes

In Appendix G.3 (`arXiv:2406.09772v2`), `‖y - y*‖²_{B^{sym}}` omits the `1 / 2` factor in `ℰ^α`
(Eq. (58)) and Lemma G.2 (Eqs. (61), (62), (64)), and the coupling correction terms in Eqs. (65)
and (67) have opposite sign; we formalize the exact identities
(`-(α / 2) ‖y - y*‖²_{B^{sym}} = -α ⟪B (v - u*), q - p*⟫_ℝ` and `+` coupling signs), under which
Algorithm 3 and Theorem 1.2 hold verbatim. See `## Formalization Notes` in
`Papers/arxiv_2406_09772/README.md`.
-/

@[expose] public section

noncomputable section

open Filter Set
open scoped InnerProductSpace Matrix

namespace Papers.arxiv_2406_09772

/-! ### Private algebraic and geometric decay helpers -/

private lemma cross_quad_abs_bound {μf μg α c normB nv nq ip : ℝ} (hμf : 0 < μf) (hμg : 0 < μg)
    (hα : 0 ≤ α) (hc : 0 < c) (hB : 0 ≤ normB) (hip : |ip| ≤ normB * (nv * nq)) :
    |(2 * α) * ip| ≤
      (α * normB / (c * Real.sqrt (μf * μg))) * (c * (μf * nv ^ 2 + μg * nq ^ 2)) := by
  have ham : 2 * (Real.sqrt μf * nv) * (Real.sqrt μg * nq) ≤ μf * nv ^ 2 + μg * nq ^ 2 := by
    have h0 := sq_nonneg (Real.sqrt μf * nv - Real.sqrt μg * nq)
    rw [sub_sq, mul_pow, mul_pow, Real.sq_sqrt hμf.le, Real.sq_sqrt hμg.le] at h0; linarith
  have hrt : Real.sqrt μf * Real.sqrt μg = Real.sqrt (μf * μg) := (Real.sqrt_mul hμf.le μg).symm
  have hbound : 2 * (Real.sqrt (μf * μg) * |ip|) ≤ normB * (μf * nv ^ 2 + μg * nq ^ 2) := by
    calc 2 * (Real.sqrt (μf * μg) * |ip|) ≤ 2 * (Real.sqrt (μf * μg) * (normB * (nv * nq))) := by
          gcongr
      _ = normB * (2 * (Real.sqrt μf * nv) * (Real.sqrt μg * nq)) := by rw [← hrt]; ring
      _ ≤ normB * (μf * nv ^ 2 + μg * nq ^ 2) := mul_le_mul_of_nonneg_left ham hB
  have hdiv : 2 * |ip| ≤ (normB / Real.sqrt (μf * μg)) * (μf * nv ^ 2 + μg * nq ^ 2) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ (Real.sqrt_pos.mpr (mul_pos hμf hμg))]; linarith
  have hmul := mul_le_mul_of_nonneg_left hdiv hα
  have hα_abs : |(2 * α) * ip| = α * (2 * |ip|) := by
    rw [show (2 * α) * ip = α * (2 * ip) by ring, abs_mul, abs_of_nonneg hα, abs_mul,
      abs_of_nonneg zero_le_two]
  have hc0 : c ≠ 0 := hc.ne'
  have hrhs : α * ((normB / Real.sqrt (μf * μg)) * (μf * nv ^ 2 + μg * nq ^ 2)) =
      (α * normB / (c * Real.sqrt (μf * μg))) * (c * (μf * nv ^ 2 + μg * nq ^ 2)) := by
    field_simp
  linarith

private lemma norm_sq_sub_eq_saddle {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (u v : E) : ‖u‖ ^ 2 - ‖v‖ ^ 2 = 2 * ⟪u, u - v⟫_ℝ - ‖u - v‖ ^ 2 := by
  have hid : ‖v‖ ^ 2 = ‖u - (u - v)‖ ^ 2 := by rw [sub_sub_cancel]
  rw [hid, norm_sub_sq_real u (u - v)]; ring

private lemma inner_cross_diff_id_saddle {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (g₁ g₀ v₁ v₀ : E) :
    ⟪g₁, v₁⟫_ℝ - ⟪g₀, v₀⟫_ℝ = ⟪g₁, v₁ - v₀⟫_ℝ + ⟪v₁, g₁ - g₀⟫_ℝ - ⟪v₁ - v₀, g₁ - g₀⟫_ℝ := by
  simp only [inner_sub_left, inner_sub_right, real_inner_comm v₁ g₁, real_inner_comm v₀ g₁,
    real_inner_comm v₀ g₀]; ring

private lemma bilin_cross_diff_id {U P : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    [NormedAddCommGroup P] [InnerProductSpace ℝ P] (B : U →L[ℝ] P) (v₁ v₀ : U) (q₁ q₀ : P) :
    ⟪B v₁, q₁⟫_ℝ - ⟪B v₀, q₀⟫_ℝ =
      ⟪B v₁, q₁ - q₀⟫_ℝ + ⟪B (v₁ - v₀), q₁⟫_ℝ - ⟪B (v₁ - v₀), q₁ - q₀⟫_ℝ := by
  conv_lhs => rw [show v₀ = v₁ - (v₁ - v₀) by abel, show q₀ = q₁ - (q₁ - q₀) by abel]
  simp only [map_sub, inner_sub_left, inner_sub_right]; ring

private lemma decay_of_one_step_bridge {α : ℝ} (hα : 0 < α) (E E' : ℕ → ℝ)
    (hE'_nn : ∀ m, 0 ≤ E' m) (hdec : ∀ m : ℕ, E' (m + 1) - E' m ≤ -α * E (m + 1) ∧
      E' (m + 1) - E' m ≤ -(α / 2) * E' (m + 1)) (k : ℕ) :
    E' k ≤ (1 / (1 + α / 2)) ^ k * E' 0 ∧
      E (k + 1) ≤ α⁻¹ * (1 / (1 + α / 2)) ^ k * E' 0 := by
  have hrate : ∀ j : ℕ, E' j ≤ (1 / (1 + α / 2)) ^ j * E' 0 := fun j ↦ by
    induction j with
    | zero => simp
    | succ m ih =>
      have hpos : 0 < 1 + α / 2 := by positivity
      have hstep : E' (m + 1) ≤ (1 / (1 + α / 2)) * E' m := by
        calc E' (m + 1) = (1 / (1 + α / 2)) * ((1 + α / 2) * E' (m + 1)) := by field_simp
          _ ≤ (1 / (1 + α / 2)) * E' m :=
              mul_le_mul_of_nonneg_left (by linarith [(hdec m).2]) (by positivity)
      rw [pow_succ', mul_assoc]; exact hstep.trans (mul_le_mul_of_nonneg_left ih (by positivity))
  refine ⟨hrate k, ?_⟩
  have h1 := (hdec k).1; have hnn := hE'_nn (k + 1)
  calc E (k + 1) = α⁻¹ * (α * E (k + 1)) := by field_simp
    _ ≤ α⁻¹ * E' k := mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.mpr hα.le)
    _ ≤ α⁻¹ * ((1 / (1 + α / 2)) ^ k * E' 0) :=
        mul_le_mul_of_nonneg_left (hrate k) (inv_nonneg.mpr hα.le)
    _ = α⁻¹ * (1 / (1 + α / 2)) ^ k * E' 0 := by ring

/-! ### 1. Algorithm 3 (`alg:AOR-HB saddle`) and explicit discretization (`eq:explicit saddle`) -/

section SaddleAlgorithm

variable {U P : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup P] [NormedSpace ℝ P]

private lemma step_primal_iff {E : Type*} [AddCommGroup E] [Module ℝ E] {α : ℝ} (hα : α ≠ 0)
    (h1α : 1 + α ≠ 0) (x₀ x₁ y₀ : E) :
    α⁻¹ • (x₁ - x₀) = y₀ - x₁ ↔ x₁ = (1 + α)⁻¹ • (x₀ + α • y₀) := by
  rw [inv_smul_eq_iff₀ hα, eq_inv_smul_iff₀ h1α]
  constructor <;> intro h
  · calc (1 + α) • x₁ = x₁ - α • (y₀ - x₁) + α • y₀ := by module
      _ = x₀ + α • y₀ := by rw [← h]; module
  · calc x₁ - x₀ = (1 + α) • x₁ - x₀ - α • x₁ := by module
      _ = α • (y₀ - x₁) := by rw [h]; module

private lemma step_dual_iff {E : Type*} [AddCommGroup E] [Module ℝ E] {μ α : ℝ} (hα : α ≠ 0)
    (h1α : 1 + α ≠ 0) (y₀ y₁ x₁ g : E) :
    α⁻¹ • (y₁ - y₀) = x₁ - y₁ - μ⁻¹ • g ↔ y₁ = (1 + α)⁻¹ • (y₀ + α • x₁ - (α / μ) • g) := by
  rw [inv_smul_eq_iff₀ hα, eq_inv_smul_iff₀ h1α]
  constructor <;> intro h
  · rw [smul_sub, smul_sub, smul_smul, ← div_eq_mul_inv] at h
    calc (1 + α) • y₁ = y₀ + (y₁ - y₀) + α • y₁ := by module
      _ = y₀ + α • x₁ - (α / μ) • g := by rw [h]; module
  · have hy : y₁ - y₀ = α • x₁ - α • y₁ - (α / μ) • g := by
      calc y₁ - y₀ = (1 + α) • y₁ - y₀ - α • y₁ := by module
        _ = α • x₁ - α • y₁ - (α / μ) • g := by rw [h]; module
    rw [hy, div_eq_mul_inv]; simp only [smul_sub, smul_smul]

/-- Single step of the explicit `AOR-HB-saddle` discretization. -/
def IsAORHBSaddleStep (μf μg α : ℝ) (gradf : U → U) (gradg : P → P) (B : U →L[ℝ] P)
    (Bstar : P →L[ℝ] U) (u v : ℕ → U) (p q : ℕ → P) (k : ℕ) : Prop :=
  α⁻¹ • (u (k + 1) - u k) = v k - u (k + 1) ∧ α⁻¹ • (p (k + 1) - p k) = q k - p (k + 1) ∧
    α⁻¹ • (v (k + 1) - v k) = u (k + 1) - v (k + 1) -
      μf⁻¹ • ((2 : ℝ) • gradf (u (k + 1)) - gradf (u k) + Bstar (q k)) ∧
    α⁻¹ • (q (k + 1) - q k) = p (k + 1) - q (k + 1) -
      μg⁻¹ • ((2 : ℝ) • gradg (p (k + 1)) - gradg (p k) - B ((2 : ℝ) • v (k + 1) - v k))

/-- Definitional formula for `IsAORHBSaddleStep`. -/
theorem isAORHBSaddleStep_def (μf μg α : ℝ) (gradf : U → U) (gradg : P → P) (B : U →L[ℝ] P)
    (Bstar : P →L[ℝ] U) (u v : ℕ → U) (p q : ℕ → P) (k : ℕ) :
    IsAORHBSaddleStep μf μg α gradf gradg B Bstar u v p q k =
      (α⁻¹ • (u (k + 1) - u k) = v k - u (k + 1) ∧
        α⁻¹ • (p (k + 1) - p k) = q k - p (k + 1) ∧
        α⁻¹ • (v (k + 1) - v k) = u (k + 1) - v (k + 1) -
          μf⁻¹ • ((2 : ℝ) • gradf (u (k + 1)) - gradf (u k) + Bstar (q k)) ∧
        α⁻¹ • (q (k + 1) - q k) = p (k + 1) - q (k + 1) -
          μg⁻¹ • ((2 : ℝ) • gradg (p (k + 1)) - gradg (p k) -
            B ((2 : ℝ) • v (k + 1) - v k))) := rfl

/-- Logical characterization of `IsAORHBSaddleStep`. -/
theorem isAORHBSaddleStep_iff (μf μg α : ℝ) (gradf : U → U) (gradg : P → P) (B : U →L[ℝ] P)
    (Bstar : P →L[ℝ] U) (u v : ℕ → U) (p q : ℕ → P) (k : ℕ) :
    IsAORHBSaddleStep μf μg α gradf gradg B Bstar u v p q k ↔
      α⁻¹ • (u (k + 1) - u k) = v k - u (k + 1) ∧
        α⁻¹ • (p (k + 1) - p k) = q k - p (k + 1) ∧
        α⁻¹ • (v (k + 1) - v k) = u (k + 1) - v (k + 1) -
          μf⁻¹ • ((2 : ℝ) • gradf (u (k + 1)) - gradf (u k) + Bstar (q k)) ∧
        α⁻¹ • (q (k + 1) - q k) = p (k + 1) - q (k + 1) -
          μg⁻¹ • ((2 : ℝ) • gradg (p (k + 1)) - gradg (p k) -
            B ((2 : ℝ) • v (k + 1) - v k)) := Iff.rfl

/-- Equivalence between `IsAORHBSaddleStep` and the solved explicit update formulas of
`AOR-HB-saddle`. -/
theorem isAORHBSaddleStep_iff_explicit {μf μg α : ℝ} (hα : α ≠ 0) (h1α : 1 + α ≠ 0)
    (gradf : U → U) (gradg : P → P) (B : U →L[ℝ] P) (Bstar : P →L[ℝ] U)
    (u v : ℕ → U) (p q : ℕ → P) (k : ℕ) :
    IsAORHBSaddleStep μf μg α gradf gradg B Bstar u v p q k ↔
      u (k + 1) = (1 + α)⁻¹ • (u k + α • v k) ∧ p (k + 1) = (1 + α)⁻¹ • (p k + α • q k) ∧
        v (k + 1) = (1 + α)⁻¹ • (v k + α • u (k + 1) -
          (α / μf) • ((2 : ℝ) • gradf (u (k + 1)) - gradf (u k) + Bstar (q k))) ∧
        q (k + 1) = (1 + α)⁻¹ • (q k + α • p (k + 1) -
          (α / μg) • ((2 : ℝ) • gradg (p (k + 1)) - gradg (p k) -
            B ((2 : ℝ) • v (k + 1) - v k))) := by
  rw [isAORHBSaddleStep_def, step_primal_iff hα h1α, step_primal_iff hα h1α,
    step_dual_iff hα h1α, step_dual_iff hα h1α]

/-- Constructive explicit iterate sequence `((u_k, v_k), (p_k, q_k))` generated by
`AOR-HB-saddle`. -/
def aorhbSaddleSeq (μf μg α : ℝ) (gradf : U → U) (gradg : P → P) (B : U →L[ℝ] P)
    (Bstar : P →L[ℝ] U) (u₀ v₀ : U) (p₀ q₀ : P) : ℕ → (U × U) × (P × P)
  | 0 => ((u₀, v₀), (p₀, q₀))
  | k + 1 =>
    let st := aorhbSaddleSeq μf μg α gradf gradg B Bstar u₀ v₀ p₀ q₀ k
    let uNext := (1 + α)⁻¹ • (st.1.1 + α • st.1.2)
    let pNext := (1 + α)⁻¹ • (st.2.1 + α • st.2.2)
    let vNext := (1 + α)⁻¹ • (st.1.2 + α • uNext -
      (α / μf) • ((2 : ℝ) • gradf uNext - gradf st.1.1 + Bstar st.2.2))
    let qNext := (1 + α)⁻¹ • (st.2.2 + α • pNext -
      (α / μg) • ((2 : ℝ) • gradg pNext - gradg st.2.1 - B ((2 : ℝ) • vNext - st.1.2)))
    ((uNext, vNext), (pNext, qNext))

/-- Initial state of `aorhbSaddleSeq`. -/
@[simp, grind =] theorem aorhbSaddleSeq_zero (μf μg α : ℝ) (gradf : U → U) (gradg : P → P)
    (B : U →L[ℝ] P) (Bstar : P →L[ℝ] U) (u₀ v₀ : U) (p₀ q₀ : P) :
    aorhbSaddleSeq μf μg α gradf gradg B Bstar u₀ v₀ p₀ q₀ 0 = ((u₀, v₀), (p₀, q₀)) := rfl

/-- `aorhbSaddleSeq` satisfies `IsAORHBSaddleStep` at every `k : ℕ` for `α ≠ 0`, `1 + α ≠ 0`. -/
theorem aorhbSaddleSeq_isStep {μf μg α : ℝ} (hα : α ≠ 0) (h1α : 1 + α ≠ 0)
    (gradf : U → U) (gradg : P → P) (B : U →L[ℝ] P) (Bstar : P →L[ℝ] U)
    (u₀ v₀ : U) (p₀ q₀ : P) (k : ℕ) :
    IsAORHBSaddleStep μf μg α gradf gradg B Bstar
      (fun j ↦ (aorhbSaddleSeq μf μg α gradf gradg B Bstar u₀ v₀ p₀ q₀ j).1.1)
      (fun j ↦ (aorhbSaddleSeq μf μg α gradf gradg B Bstar u₀ v₀ p₀ q₀ j).1.2)
      (fun j ↦ (aorhbSaddleSeq μf μg α gradf gradg B Bstar u₀ v₀ p₀ q₀ j).2.1)
      (fun j ↦ (aorhbSaddleSeq μf μg α gradf gradg B Bstar u₀ v₀ p₀ q₀ j).2.2) k :=
  (isAORHBSaddleStep_iff_explicit hα h1α _ _ _ _ _ _ _ _ _).mpr ⟨rfl, rfl, rfl, rfl⟩

end SaddleAlgorithm

/-! ### 2. Step-size optimization and `α*` formulas -/

section StepSizeOptimization

/-- Step-size bound `min (√β * min √(μf / Lf) √(μg / Lg)) ((1 - β) * (√(μf * μg) / normB))`. -/
def aorhbSaddleStepBound (μf Lf μg Lg normB β : ℝ) : ℝ :=
  min (Real.sqrt β * min (Real.sqrt (μf / Lf)) (Real.sqrt (μg / Lg)))
    ((1 - β) * (Real.sqrt (μf * μg) / normB))

/-- Definitional formula for `aorhbSaddleStepBound`. -/
theorem aorhbSaddleStepBound_def (μf Lf μg Lg normB β : ℝ) :
    aorhbSaddleStepBound μf Lf μg Lg normB β =
      min (Real.sqrt β * min (Real.sqrt (μf / Lf)) (Real.sqrt (μg / Lg)))
        ((1 - β) * (Real.sqrt (μf * μg) / normB)) := rfl

/-- Optimal step size `α*` maximizing `aorhbSaddleStepBound` over `β ∈ (0, 1)`. -/
def aorhbSaddleOptAlpha (μf Lf μg Lg normB : ℝ) : ℝ :=
  let rF := min (Real.sqrt (μf / Lf)) (Real.sqrt (μg / Lg))
  ((Real.sqrt (rF ^ 2 + 4 * (μf * μg) / normB ^ 2) - rF) /
    (2 * Real.sqrt (μf * μg) / normB)) * rF

/-- Definitional formula for `aorhbSaddleOptAlpha`. -/
theorem aorhbSaddleOptAlpha_def (μf Lf μg Lg normB : ℝ) :
    aorhbSaddleOptAlpha μf Lf μg Lg normB =
      ((Real.sqrt ((min (Real.sqrt (μf / Lf)) (Real.sqrt (μg / Lg))) ^ 2 +
          4 * (μf * μg) / normB ^ 2) - min (Real.sqrt (μf / Lf)) (Real.sqrt (μg / Lg))) /
        (2 * Real.sqrt (μf * μg) / normB)) *
        min (Real.sqrt (μf / Lf)) (Real.sqrt (μg / Lg)) := rfl

/-- Explicit step size `(√2 - 1) * min (min (√(μf / Lf)) (√(μg / Lg))) (√(μf * μg) / normB)`. -/
def aorhbSaddleSimpleAlpha (μf Lf μg Lg normB : ℝ) : ℝ :=
  (Real.sqrt 2 - 1) *
    min (min (Real.sqrt (μf / Lf)) (Real.sqrt (μg / Lg))) (Real.sqrt (μf * μg) / normB)

/-- Definitional formula for `aorhbSaddleSimpleAlpha`. -/
theorem aorhbSaddleSimpleAlpha_def (μf Lf μg Lg normB : ℝ) :
    aorhbSaddleSimpleAlpha μf Lf μg Lg normB =
      (Real.sqrt 2 - 1) *
        min (min (Real.sqrt (μf / Lf)) (Real.sqrt (μg / Lg))) (Real.sqrt (μf * μg) / normB) := rfl

private lemma rF_pos {μf Lf μg Lg : ℝ} (hμf : 0 < μf) (hLf : 0 < Lf) (hμg : 0 < μg)
    (hLg : 0 < Lg) : 0 < min (Real.sqrt (μf / Lf)) (Real.sqrt (μg / Lg)) :=
  lt_min (Real.sqrt_pos.mpr (div_pos hμf hLf)) (Real.sqrt_pos.mpr (div_pos hμg hLg))

private lemma opt_s_eq {μf Lf μg Lg normB : ℝ} (hμf : 0 < μf) (hμg : 0 < μg) :
    let rF := min (Real.sqrt (μf / Lf)) (Real.sqrt (μg / Lg))
    let rB := Real.sqrt (μf * μg) / normB
    (Real.sqrt (rF ^ 2 + 4 * (μf * μg) / normB ^ 2) - rF) / (2 * Real.sqrt (μf * μg) / normB) =
      (Real.sqrt (rF ^ 2 + 4 * rB ^ 2) - rF) / (2 * rB) := by
  dsimp only
  rw [show 4 * (Real.sqrt (μf * μg) / normB) ^ 2 = 4 * (μf * μg) / normB ^ 2 by
      rw [div_pow, Real.sq_sqrt (mul_pos hμf hμg).le]; ring,
    show 2 * (Real.sqrt (μf * μg) / normB) = 2 * Real.sqrt (μf * μg) / normB by ring]

private lemma opt_s_props {rF rB : ℝ} (hrF : 0 < rF) (hrB : 0 < rB) :
    let s := (Real.sqrt (rF ^ 2 + 4 * rB ^ 2) - rF) / (2 * rB)
    0 < s ∧ s < 1 ∧ s * rF = (1 - s ^ 2) * rB := by
  intro s
  have hgt : rF < Real.sqrt (rF ^ 2 + 4 * rB ^ 2) :=
    Real.lt_sqrt_of_sq_lt (by linarith [sq_pos_of_pos hrB])
  have hlt : Real.sqrt (rF ^ 2 + 4 * rB ^ 2) < rF + 2 * rB :=
    Real.sqrt_lt' (by positivity) |>.mpr (by nlinarith [mul_pos hrF hrB])
  have h2s : 2 * rB * s + rF = Real.sqrt (rF ^ 2 + 4 * rB ^ 2) := by dsimp [s]; field_simp; ring
  have hquad : (2 * rB * s + rF) ^ 2 = rF ^ 2 + 4 * rB ^ 2 := by
    rw [h2s, Real.sq_sqrt (by positivity)]
  have heq0 : s * rF - (1 - s ^ 2) * rB = 0 :=
    (mul_eq_zero.mp (by linarith : 4 * rB * (s * rF - (1 - s ^ 2) * rB) = 0)).resolve_left
      (by positivity)
  exact ⟨div_pos (sub_pos.mpr hgt) (by positivity),
    (div_lt_one (by positivity)).mpr (by linarith), sub_eq_zero.mp heq0⟩

/-- Equivalence of the two closed-form expressions for `aorhbSaddleOptAlpha`. -/
theorem aorhbSaddleOptAlpha_eq_alt {μf Lf μg Lg normB : ℝ} (hμf : 0 < μf) (hLf : 0 < Lf)
    (hμg : 0 < μg) (hLg : 0 < Lg) (hB : 0 < normB) :
    aorhbSaddleOptAlpha μf Lf μg Lg normB =
      (1 - (Real.sqrt ((min (Real.sqrt (μf / Lf)) (Real.sqrt (μg / Lg))) ^ 2 +
          4 * (μf * μg) / normB ^ 2) - min (Real.sqrt (μf / Lf)) (Real.sqrt (μg / Lg))) ^ 2 /
        (4 * (μf * μg) / normB ^ 2)) * (Real.sqrt (μf * μg) / normB) := by
  let rF := min (Real.sqrt (μf / Lf)) (Real.sqrt (μg / Lg))
  let rB := Real.sqrt (μf * μg) / normB
  obtain ⟨_, _, heq⟩ := opt_s_props (rF_pos hμf hLf hμg hLg)
    (div_pos (Real.sqrt_pos.mpr (mul_pos hμf hμg)) hB)
  rw [aorhbSaddleOptAlpha_def, opt_s_eq hμf hμg, heq]
  have hsq : rB ^ 2 = (μf * μg) / normB ^ 2 := by
    dsimp [rB]; rw [div_pow, Real.sq_sqrt (mul_pos hμf hμg).le]
  rw [div_pow, mul_pow, show (2 : ℝ) ^ 2 = 4 by norm_num, hsq, ← mul_div_assoc (4 : ℝ)]

/-- Existence of `β* ∈ (0, 1)` solving `√β* r_F = (1 - β*) r_B` and realizing
`aorhbSaddleOptAlpha`. -/
theorem exists_mem_Ioo_aorhbSaddleStepBound_eq_optAlpha {μf Lf μg Lg normB : ℝ} (hμf : 0 < μf)
    (hLf : 0 < Lf) (hμg : 0 < μg) (hLg : 0 < Lg) (hB : 0 < normB) :
    ∃ βStar ∈ Ioo (0 : ℝ) 1,
      Real.sqrt βStar * min (Real.sqrt (μf / Lf)) (Real.sqrt (μg / Lg)) =
        (1 - βStar) * (Real.sqrt (μf * μg) / normB) ∧
      aorhbSaddleStepBound μf Lf μg Lg normB βStar = aorhbSaddleOptAlpha μf Lf μg Lg normB := by
  let rF := min (Real.sqrt (μf / Lf)) (Real.sqrt (μg / Lg))
  let rB := Real.sqrt (μf * μg) / normB
  let s := (Real.sqrt (rF ^ 2 + 4 * rB ^ 2) - rF) / (2 * rB)
  obtain ⟨hs_pos, hs_lt, heq⟩ := opt_s_props (rF_pos hμf hLf hμg hLg)
    (div_pos (Real.sqrt_pos.mpr (mul_pos hμf hμg)) hB)
  refine ⟨s ^ 2, ⟨sq_pos_of_pos hs_pos,
    (sq_lt_one_iff_abs_lt_one s).mpr (by rwa [abs_of_pos hs_pos])⟩,
    by rwa [Real.sqrt_sq hs_pos.le], ?_⟩
  rw [aorhbSaddleStepBound_def, Real.sqrt_sq hs_pos.le, ← heq, min_self,
    aorhbSaddleOptAlpha_def, opt_s_eq hμf hμg]

/-- Positivity and strict upper bounds for `aorhbSaddleOptAlpha`. -/
theorem aorhbSaddleOptAlpha_bounds {μf Lf μg Lg normB : ℝ} (hμf : 0 < μf) (hLf : 0 < Lf)
    (hμg : 0 < μg) (hLg : 0 < Lg) (hB : 0 < normB) :
    0 < aorhbSaddleOptAlpha μf Lf μg Lg normB ∧
      aorhbSaddleOptAlpha μf Lf μg Lg normB < min (Real.sqrt (μf / Lf)) (Real.sqrt (μg / Lg)) ∧
      aorhbSaddleOptAlpha μf Lf μg Lg normB < Real.sqrt (μf * μg) / normB := by
  let rF := min (Real.sqrt (μf / Lf)) (Real.sqrt (μg / Lg))
  let rB := Real.sqrt (μf * μg) / normB
  obtain ⟨hs_pos, hs_lt, heq⟩ := opt_s_props (rF_pos hμf hLf hμg hLg)
    (div_pos (Real.sqrt_pos.mpr (mul_pos hμf hμg)) hB)
  rw [aorhbSaddleOptAlpha_def, opt_s_eq hμf hμg]
  have hrB : 0 < rB := div_pos (Real.sqrt_pos.mpr (mul_pos hμf hμg)) hB
  exact ⟨mul_pos hs_pos (rF_pos hμf hLf hμg hLg), by nlinarith [rF_pos hμf hLf hμg hLg],
    by rw [heq]; nlinarith [sq_pos_of_pos hs_pos]⟩

/-- Every `β : ℝ` satisfies `aorhbSaddleStepBound μf Lf μg Lg normB β ≤ aorhbSaddleOptAlpha`. -/
theorem aorhbSaddleStepBound_le_optAlpha {μf Lf μg Lg normB : ℝ} (hμf : 0 < μf) (hLf : 0 < Lf)
    (hμg : 0 < μg) (hLg : 0 < Lg) (hB : 0 < normB) (β : ℝ) :
    aorhbSaddleStepBound μf Lf μg Lg normB β ≤ aorhbSaddleOptAlpha μf Lf μg Lg normB := by
  obtain ⟨βStar, _, hbal, hopt⟩ :=
    exists_mem_Ioo_aorhbSaddleStepBound_eq_optAlpha hμf hLf hμg hLg hB
  rcases le_total β βStar with hle | hle
  · have h1 := mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hle) (rF_pos hμf hLf hμg hLg).le
    exact (min_le_left _ _).trans
      (h1.trans_eq (by rw [← hopt, aorhbSaddleStepBound_def, ← hbal, min_self]))
  · have h1 := mul_le_mul_of_nonneg_right (by linarith : 1 - β ≤ 1 - βStar)
      (div_nonneg (Real.sqrt_nonneg (μf * μg)) hB.le)
    exact (min_le_right _ _).trans
      (h1.trans_eq (by rw [← hopt, aorhbSaddleStepBound_def, hbal, min_self]))

/-- `aorhbSaddleOptAlpha` attains `sSup ((aorhbSaddleStepBound μf Lf μg Lg normB) '' Ioo 0 1)`. -/
theorem sSup_aorhbSaddleStepBound_eq_optAlpha {μf Lf μg Lg normB : ℝ} (hμf : 0 < μf)
    (hLf : 0 < Lf) (hμg : 0 < μg) (hLg : 0 < Lg) (hB : 0 < normB) :
    sSup ((aorhbSaddleStepBound μf Lf μg Lg normB) '' Ioo (0 : ℝ) 1) =
      aorhbSaddleOptAlpha μf Lf μg Lg normB := by
  obtain ⟨βStar, hβStar, _, hopt⟩ :=
    exists_mem_Ioo_aorhbSaddleStepBound_eq_optAlpha hμf hLf hμg hLg hB
  refine le_antisymm (csSup_le ⟨_, ⟨βStar, hβStar, rfl⟩⟩ ?_)
    (le_csSup ⟨aorhbSaddleOptAlpha μf Lf μg Lg normB, ?_⟩ ⟨βStar, hβStar, hopt⟩) <;>
  · rintro _ ⟨β, _, rfl⟩; exact aorhbSaddleStepBound_le_optAlpha hμf hLf hμg hLg hB β

private lemma one_lt_sqrt_two : (1 : ℝ) < Real.sqrt 2 := Real.lt_sqrt_of_sq_lt (by norm_num)

private lemma sqrt_three_sub_two_sqrt_two :
    Real.sqrt (3 - 2 * Real.sqrt 2) = Real.sqrt 2 - 1 := by
  have h1 := one_lt_sqrt_two
  rw [show 3 - 2 * Real.sqrt 2 = (Real.sqrt 2 - 1) ^ 2 by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)], Real.sqrt_sq (by linarith)]

private lemma three_sub_two_sqrt_two_mem_Ioo : (3 - 2 * Real.sqrt 2) ∈ Ioo (0 : ℝ) 1 := by
  have h1 := one_lt_sqrt_two
  have h2 : Real.sqrt 2 < 3 / 2 := Real.sqrt_lt' (by norm_num) |>.mpr (by norm_num)
  exact ⟨by linarith, by linarith⟩

/-- Positivity of `aorhbSaddleSimpleAlpha` when `0 < μf, Lf, μg, Lg, normB`. -/
theorem aorhbSaddleSimpleAlpha_pos {μf Lf μg Lg normB : ℝ} (hμf : 0 < μf) (hLf : 0 < Lf)
    (hμg : 0 < μg) (hLg : 0 < Lg) (hB : 0 < normB) :
    0 < aorhbSaddleSimpleAlpha μf Lf μg Lg normB :=
  mul_pos (sub_pos.mpr one_lt_sqrt_two)
    (lt_min (rF_pos hμf hLf hμg hLg) (div_pos (Real.sqrt_pos.mpr (mul_pos hμf hμg)) hB))

/-- Explicit `β = 3 - 2√2` bound for `aorhbSaddleSimpleAlpha`. -/
theorem aorhbSaddleSimpleAlpha_le_stepBound {μf Lf μg Lg normB : ℝ} (hB : 0 ≤ normB) :
    aorhbSaddleSimpleAlpha μf Lf μg Lg normB ≤
      aorhbSaddleStepBound μf Lf μg Lg normB (3 - 2 * Real.sqrt 2) := by
  have h1 : (0 : ℝ) < Real.sqrt 2 - 1 := sub_pos.mpr one_lt_sqrt_two
  have hrB : 0 ≤ Real.sqrt (μf * μg) / normB := div_nonneg (Real.sqrt_nonneg _) hB
  rw [aorhbSaddleSimpleAlpha_def, aorhbSaddleStepBound_def, sqrt_three_sub_two_sqrt_two,
    show 1 - (3 - 2 * Real.sqrt 2) = 2 * (Real.sqrt 2 - 1) by ring, mul_min_of_nonneg _ _ h1.le]
  exact min_le_min le_rfl (by nlinarith)

/-- `aorhbSaddleSimpleAlpha ≤ aorhbSaddleOptAlpha` for `0 < μf, Lf, μg, Lg, normB`. -/
theorem aorhbSaddleSimpleAlpha_le_optAlpha {μf Lf μg Lg normB : ℝ} (hμf : 0 < μf)
    (hLf : 0 < Lf) (hμg : 0 < μg) (hLg : 0 < Lg) (hB : 0 < normB) :
    aorhbSaddleSimpleAlpha μf Lf μg Lg normB ≤ aorhbSaddleOptAlpha μf Lf μg Lg normB :=
  (aorhbSaddleSimpleAlpha_le_stepBound hB.le).trans
    (aorhbSaddleStepBound_le_optAlpha hμf hLf hμg hLg hB _)

end StepSizeOptimization

/-! ### 3. Lemma `lm:eignDBsyn`: operator and matrix spectral bounds -/

section EigenDBSym

section OperatorCrossBounds

variable {U P : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
  [NormedAddCommGroup P] [InnerProductSpace ℝ P]

/-- Operator-norm bilinear cross-term bound for `0 < μf, μg`, `0 ≤ α`, and `0 < c`. -/
theorem abs_two_mul_inner_cross_le {μf μg α c : ℝ} (hμf : 0 < μf) (hμg : 0 < μg) (hα : 0 ≤ α)
    (hc : 0 < c) (B : U →L[ℝ] P) (v : U) (q : P) :
    |(2 * α) * ⟪B v, q⟫_ℝ| ≤
      (α * ‖B‖ / (c * Real.sqrt (μf * μg))) * (c * (μf * ‖v‖ ^ 2 + μg * ‖q‖ ^ 2)) :=
  cross_quad_abs_bound hμf hμg hα hc (norm_nonneg B)
    ((abs_real_inner_le_norm (B v) q).trans
      ((mul_le_mul_of_nonneg_right (B.le_opNorm v) (norm_nonneg q)).trans_eq (by ring)))

/-- Two-sided quadratic-form Loewner bounds for the block scaling and coupling operators. -/
theorem saddleCrossMat_quad_bounds {μf μg α c : ℝ} (hμf : 0 < μf) (hμg : 0 < μg) (hα : 0 ≤ α)
    (hc : 0 < c) (B : U →L[ℝ] P) (v : U) (q : P) :
    let r := α * ‖B‖ / (c * Real.sqrt (μf * μg))
    let quad := c * (μf * ‖v‖ ^ 2 + μg * ‖q‖ ^ 2)
    (1 - r) * quad ≤ quad + (2 * α) * ⟪B v, q⟫_ℝ ∧
      quad + (2 * α) * ⟪B v, q⟫_ℝ ≤ (1 + r) * quad ∧
      (1 - r) * quad ≤ quad - (2 * α) * ⟪B v, q⟫_ℝ ∧
      quad - (2 * α) * ⟪B v, q⟫_ℝ ≤ (1 + r) * quad := by
  obtain ⟨hlo, hhi⟩ := abs_le.mp (abs_two_mul_inner_cross_le hμf hμg hα hc B v q)
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

end OperatorCrossBounds

section MatrixSaddleBounds

variable {ι κ : Type*}

/-- Block diagonal scaling matrix `𝒟_μ = diag(μf I, μg I)`. -/
def saddleDμ [DecidableEq ι] [DecidableEq κ] (μf μg : ℝ) : Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ :=
  Matrix.fromBlocks (μf • (1 : Matrix ι ι ℝ)) 0 0 (μg • (1 : Matrix κ κ ℝ))

/-- Definitional formula for `saddleDμ`. -/
theorem saddleDμ_def [DecidableEq ι] [DecidableEq κ] (μf μg : ℝ) :
    saddleDμ (ι := ι) (κ := κ) μf μg =
      Matrix.fromBlocks (μf • (1 : Matrix ι ι ℝ)) 0 0 (μg • (1 : Matrix κ κ ℝ)) := rfl

/-- Symmetrized off-diagonal coupling matrix `ℬ^{sym} = [0, Bᵀ; B, 0]`. -/
def saddleBsym (B : Matrix κ ι ℝ) : Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ := Matrix.fromBlocks 0 Bᵀ B 0

/-- Definitional formula for `saddleBsym`. -/
theorem saddleBsym_def (B : Matrix κ ι ℝ) : saddleBsym B = Matrix.fromBlocks 0 Bᵀ B 0 := rfl

/-- `saddleDμ μf μg` is Hermitian (symmetric). -/
theorem saddleDμ_isHermitian [DecidableEq ι] [DecidableEq κ] (μf μg : ℝ) :
    (saddleDμ (ι := ι) (κ := κ) μf μg).IsHermitian :=
  Matrix.IsHermitian.fromBlocks (Matrix.isHermitian_one.smul (star_trivial μf)) (by simp)
    (Matrix.isHermitian_one.smul (star_trivial μg))

/-- `saddleBsym B` is Hermitian (symmetric). -/
theorem saddleBsym_isHermitian (B : Matrix κ ι ℝ) : (saddleBsym B).IsHermitian :=
  Matrix.IsHermitian.fromBlocks Matrix.isHermitian_zero (by simp) Matrix.isHermitian_zero

private lemma saddleBlock_dotProduct_eval [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (μf μg : ℝ) (B : Matrix κ ι ℝ) (x : ι ⊕ κ → ℝ) :
    x ⬝ᵥ saddleDμ μf μg *ᵥ x =
        μf * ((x ∘ Sum.inl) ⬝ᵥ (x ∘ Sum.inl)) + μg * ((x ∘ Sum.inr) ⬝ᵥ (x ∘ Sum.inr)) ∧
      x ⬝ᵥ saddleBsym B *ᵥ x = 2 * ((x ∘ Sum.inr) ⬝ᵥ (B *ᵥ (x ∘ Sum.inl))) := by
  have htr : (x ∘ Sum.inl) ⬝ᵥ (Bᵀ *ᵥ (x ∘ Sum.inr)) = (x ∘ Sum.inr) ⬝ᵥ (B *ᵥ (x ∘ Sum.inl)) := by
    rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, dotProduct_comm]
  constructor
  · rw [saddleDμ_def, Matrix.fromBlocks_mulVec, Matrix.dotProduct_block]
    simp [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
  · rw [saddleBsym_def, Matrix.fromBlocks_mulVec, Matrix.dotProduct_block]
    simp only [Matrix.zero_mulVec, zero_add, add_zero, Sum.elim_comp_inl, Sum.elim_comp_inr]
    linarith

private lemma saddleDμ_loewner_core [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {μf μg α normB : ℝ} (hμf : 0 < μf) (hμg : 0 < μg) (hα : 0 ≤ α) (hnormB : 0 ≤ normB)
    {B : Matrix κ ι ℝ} (hB : ∀ v : ι → ℝ, (B *ᵥ v) ⬝ᵥ (B *ᵥ v) ≤ normB ^ 2 * (v ⬝ᵥ v))
    (s : ℝ) (hs : s = 1 ∨ s = -1) :
    ((α * normB / Real.sqrt (μf * μg)) • saddleDμ μf μg + (s * α) • saddleBsym B).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨((saddleDμ_isHermitian (ι := ι) (κ := κ) μf μg).smul (star_trivial _)).add
    ((saddleBsym_isHermitian B).smul (star_trivial _)), fun x ↦ ?_⟩
  obtain ⟨hDx, hBx⟩ := saddleBlock_dotProduct_eval μf μg B x
  have hvv : 0 ≤ (x ∘ Sum.inl) ⬝ᵥ (x ∘ Sum.inl) := Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _
  have hqq : 0 ≤ (x ∘ Sum.inr) ⬝ᵥ (x ∘ Sum.inr) := Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _
  have hcs : |(x ∘ Sum.inr) ⬝ᵥ (B *ᵥ (x ∘ Sum.inl))| ≤
      normB * (Real.sqrt ((x ∘ Sum.inl) ⬝ᵥ (x ∘ Sum.inl)) *
        Real.sqrt ((x ∘ Sum.inr) ⬝ᵥ (x ∘ Sum.inr))) := by
    have hcs0 : ((x ∘ Sum.inr) ⬝ᵥ (B *ᵥ (x ∘ Sum.inl))) ^ 2 ≤
        ((x ∘ Sum.inr) ⬝ᵥ (x ∘ Sum.inr)) * ((B *ᵥ (x ∘ Sum.inl)) ⬝ᵥ (B *ᵥ (x ∘ Sum.inl))) := by
      simpa [dotProduct, pow_two] using
        Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (x ∘ Sum.inr) (B *ᵥ (x ∘ Sum.inl))
    refine (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp ?_
    rw [sq_abs, mul_pow, mul_pow, Real.sq_sqrt hvv, Real.sq_sqrt hqq]
    exact hcs0.trans ((mul_le_mul_of_nonneg_left (hB (x ∘ Sum.inl)) hqq).trans_eq (by ring))
  have hbd := cross_quad_abs_bound hμf hμg hα one_pos hnormB hcs
  rw [Real.sq_sqrt hvv, Real.sq_sqrt hqq] at hbd
  obtain ⟨hlo, hhi⟩ := abs_le.mp hbd
  simp only [star_trivial, one_mul, Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add,
    dotProduct_smul, smul_eq_mul] at hlo hhi ⊢
  rw [hDx, hBx]; rcases hs with rfl | rfl <;> linarith

/-- Lower `Matrix.PosSemidef` Loewner bound for `c • saddleDμ μf μg ± α • saddleBsym B`. -/
theorem saddleDμ_posSemidef_loewner_lower [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {μf μg α c normB : ℝ} (hμf : 0 < μf) (hμg : 0 < μg) (hα : 0 ≤ α) (hc : 0 < c)
    (hnormB : 0 ≤ normB) {B : Matrix κ ι ℝ}
    (hB : ∀ v : ι → ℝ, (B *ᵥ v) ⬝ᵥ (B *ᵥ v) ≤ normB ^ 2 * (v ⬝ᵥ v)) :
    let r := α * normB / (c * Real.sqrt (μf * μg))
    ((c • saddleDμ μf μg + α • saddleBsym B) - (1 - r) • (c • saddleDμ μf μg)).PosSemidef ∧
      ((c • saddleDμ μf μg - α • saddleBsym B) - (1 - r) • (c • saddleDμ μf μg)).PosSemidef := by
  have hc0 : c ≠ 0 := hc.ne'
  have hsc : (α * normB / (c * Real.sqrt (μf * μg))) * c = α * normB / Real.sqrt (μf * μg) := by
    field_simp
  refine ⟨?_, ?_⟩
  · rw [show (c • saddleDμ μf μg + α • saddleBsym B) -
        (1 - α * normB / (c * Real.sqrt (μf * μg))) • (c • saddleDμ μf μg) =
        (α * normB / Real.sqrt (μf * μg)) • saddleDμ μf μg + (1 * α) • saddleBsym B by
      rw [one_mul, sub_smul, one_smul, smul_smul, hsc]; abel]
    exact saddleDμ_loewner_core hμf hμg hα hnormB hB 1 (Or.inl rfl)
  · rw [show (c • saddleDμ μf μg - α • saddleBsym B) -
        (1 - α * normB / (c * Real.sqrt (μf * μg))) • (c • saddleDμ μf μg) =
        (α * normB / Real.sqrt (μf * μg)) • saddleDμ μf μg + (-1 * α) • saddleBsym B by
      rw [sub_smul, one_smul, smul_smul, hsc, neg_one_mul, neg_smul]; abel]
    exact saddleDμ_loewner_core hμf hμg hα hnormB hB (-1) (Or.inr rfl)

/-- Upper `Matrix.PosSemidef` Loewner bound for `c • saddleDμ μf μg ± α • saddleBsym B`. -/
theorem saddleDμ_posSemidef_loewner_upper [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {μf μg α c normB : ℝ} (hμf : 0 < μf) (hμg : 0 < μg) (hα : 0 ≤ α) (hc : 0 < c)
    (hnormB : 0 ≤ normB) {B : Matrix κ ι ℝ}
    (hB : ∀ v : ι → ℝ, (B *ᵥ v) ⬝ᵥ (B *ᵥ v) ≤ normB ^ 2 * (v ⬝ᵥ v)) :
    let r := α * normB / (c * Real.sqrt (μf * μg))
    ((1 + r) • (c • saddleDμ μf μg) - (c • saddleDμ μf μg + α • saddleBsym B)).PosSemidef ∧
      ((1 + r) • (c • saddleDμ μf μg) - (c • saddleDμ μf μg - α • saddleBsym B)).PosSemidef := by
  have hc0 : c ≠ 0 := hc.ne'
  have hsc : (α * normB / (c * Real.sqrt (μf * μg))) * c = α * normB / Real.sqrt (μf * μg) := by
    field_simp
  refine ⟨?_, ?_⟩
  · rw [show (1 + α * normB / (c * Real.sqrt (μf * μg))) • (c • saddleDμ μf μg) -
        (c • saddleDμ μf μg + α • saddleBsym B) =
        (α * normB / Real.sqrt (μf * μg)) • saddleDμ μf μg + (-1 * α) • saddleBsym B by
      rw [add_smul, one_smul, smul_smul, hsc, neg_one_mul, neg_smul]; abel]
    exact saddleDμ_loewner_core hμf hμg hα hnormB hB (-1) (Or.inr rfl)
  · rw [show (1 + α * normB / (c * Real.sqrt (μf * μg))) • (c • saddleDμ μf μg) -
        (c • saddleDμ μf μg - α • saddleBsym B) =
        (α * normB / Real.sqrt (μf * μg)) • saddleDμ μf μg + (1 * α) • saddleBsym B by
      rw [one_mul, add_smul, one_smul, smul_smul, hsc]; abel]
    exact saddleDμ_loewner_core hμf hμg hα hnormB hB 1 (Or.inl rfl)

/-- Operator-norm specialization of `saddleDμ_posSemidef_loewner_lower` and `_upper`. -/
theorem saddleDμ_posSemidef_loewner_euclidean [Fintype ι] [Fintype κ] [DecidableEq ι]
    [DecidableEq κ] {μf μg α c : ℝ} (hμf : 0 < μf) (hμg : 0 < μg) (hα : 0 ≤ α) (hc : 0 < c)
    (B : Matrix κ ι ℝ) :
    let normB := ‖B.toEuclideanLin.toContinuousLinearMap‖
    let r := α * normB / (c * Real.sqrt (μf * μg))
    ((c • saddleDμ μf μg + α • saddleBsym B) - (1 - r) • (c • saddleDμ μf μg)).PosSemidef ∧
      ((c • saddleDμ μf μg - α • saddleBsym B) - (1 - r) • (c • saddleDμ μf μg)).PosSemidef ∧
      ((1 + r) • (c • saddleDμ μf μg) - (c • saddleDμ μf μg + α • saddleBsym B)).PosSemidef ∧
      ((1 + r) • (c • saddleDμ μf μg) - (c • saddleDμ μf μg - α • saddleBsym B)).PosSemidef := by
  have hB : ∀ v : ι → ℝ,
      (B *ᵥ v) ⬝ᵥ (B *ᵥ v) ≤ ‖B.toEuclideanLin.toContinuousLinearMap‖ ^ 2 * (v ⬝ᵥ v) := by
    intro v
    have hnorm := pow_le_pow_left₀ (norm_nonneg _)
      (B.toEuclideanLin.toContinuousLinearMap.le_opNorm (WithLp.toLp 2 v)) 2
    rw [mul_pow, PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2] at hnorm
    simpa [dotProduct, pow_two] using hnorm
  have hlo := saddleDμ_posSemidef_loewner_lower hμf hμg hα hc (norm_nonneg _) hB
  have hhi := saddleDμ_posSemidef_loewner_upper hμf hμg hα hc (norm_nonneg _) hB
  exact ⟨hlo.1, hlo.2, hhi.1, hhi.2⟩

/-- Block matrix product `(saddleDμ μf μg)⁻¹ * saddleBsym B = [0, μf⁻¹ Bᵀ; μg⁻¹ B, 0]`. -/
theorem saddleDμ_inv_mul_saddleBsym_eq [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {μf μg : ℝ} (hμf : μf ≠ 0) (hμg : μg ≠ 0) (B : Matrix κ ι ℝ) :
    (saddleDμ μf μg)⁻¹ * saddleBsym B = Matrix.fromBlocks 0 (μf⁻¹ • Bᵀ) (μg⁻¹ • B) 0 := by
  let Dinv : Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ :=
    Matrix.fromBlocks (μf⁻¹ • (1 : Matrix ι ι ℝ)) 0 0 (μg⁻¹ • (1 : Matrix κ κ ℝ))
  have hmul : saddleDμ μf μg * Dinv = 1 := by
    rw [saddleDμ_def]; dsimp [Dinv]; rw [Matrix.fromBlocks_multiply]; simp [smul_smul, hμf, hμg]
  have hdet : IsUnit (saddleDμ (ι := ι) (κ := κ) μf μg).det := by
    rw [← Matrix.isUnit_iff_isUnit_det]; exact isUnit_iff_exists_inv.mpr ⟨Dinv, hmul⟩
  have hinv : (saddleDμ (ι := ι) (κ := κ) μf μg)⁻¹ = Dinv := by
    calc (saddleDμ μf μg)⁻¹ = (saddleDμ μf μg)⁻¹ * (saddleDμ μf μg * Dinv) := by
          rw [hmul, Matrix.mul_one]
      _ = Dinv := Matrix.nonsing_inv_mul_cancel_left _ _ hdet
  rw [hinv, saddleBsym_def]; dsimp [Dinv]; rw [Matrix.fromBlocks_multiply]; simp [Matrix.smul_mul]

private lemma saddleDμ_inv_mul_eigenvector_aux [Fintype ι] [Fintype κ] [DecidableEq ι]
    [DecidableEq κ] {μf μg σ s : ℝ} (hμf : 0 < μf) (hμg : 0 < μg) (hs : s ^ 2 = 1)
    {B : Matrix κ ι ℝ} {v : ι → ℝ} {q : κ → ℝ} (hv : B *ᵥ v = σ • q) (hq : Bᵀ *ᵥ q = σ • v) :
    ((saddleDμ μf μg)⁻¹ * saddleBsym B) *ᵥ Sum.elim (Real.sqrt μg • v) ((s * Real.sqrt μf) • q) =
      (s * (σ / Real.sqrt (μf * μg))) •
        Sum.elim (Real.sqrt μg • v) ((s * Real.sqrt μf) • q) := by
  rw [saddleDμ_inv_mul_saddleBsym_eq hμf.ne' hμg.ne' B, Matrix.fromBlocks_mulVec,
    Real.sqrt_mul hμf.le μg]
  have hsqf : Real.sqrt μf ^ 2 = μf := Real.sq_sqrt hμf.le
  have hsqg : Real.sqrt μg ^ 2 = μg := Real.sq_sqrt hμg.le
  have hsf : Real.sqrt μf ≠ 0 := (Real.sqrt_pos.mpr hμf).ne'
  have hsg : Real.sqrt μg ≠ 0 := (Real.sqrt_pos.mpr hμg).ne'
  ext (i | j)
  · simp only [Matrix.zero_mulVec, zero_add, Sum.elim_comp_inr, Matrix.smul_mulVec,
      Matrix.mulVec_smul, hq, Sum.elim_inl, Pi.smul_apply, smul_eq_mul]
    field_simp; rw [hsqf]
  · simp only [Matrix.zero_mulVec, add_zero, Sum.elim_comp_inl, Matrix.smul_mulVec,
      Matrix.mulVec_smul, hv, Sum.elim_inr, Pi.smul_apply, smul_eq_mul]
    field_simp; rw [hsqg, hs]; ring

/-- Positive-branch block eigenvector of `(saddleDμ μf μg)⁻¹ * saddleBsym B`. -/
theorem saddleDμ_inv_mul_saddleBsym_eigenvector_pos [Fintype ι] [Fintype κ] [DecidableEq ι]
    [DecidableEq κ] {μf μg σ : ℝ} (hμf : 0 < μf) (hμg : 0 < μg) {B : Matrix κ ι ℝ}
    {v : ι → ℝ} {q : κ → ℝ} (hv : B *ᵥ v = σ • q) (hq : Bᵀ *ᵥ q = σ • v) :
    ((saddleDμ μf μg)⁻¹ * saddleBsym B) *ᵥ Sum.elim (Real.sqrt μg • v) (Real.sqrt μf • q) =
      (σ / Real.sqrt (μf * μg)) • Sum.elim (Real.sqrt μg • v) (Real.sqrt μf • q) := by
  simpa using saddleDμ_inv_mul_eigenvector_aux (s := 1) hμf hμg (one_pow 2) hv hq

/-- Negative-branch block eigenvector of `(saddleDμ μf μg)⁻¹ * saddleBsym B`. -/
theorem saddleDμ_inv_mul_saddleBsym_eigenvector_neg [Fintype ι] [Fintype κ] [DecidableEq ι]
    [DecidableEq κ] {μf μg σ : ℝ} (hμf : 0 < μf) (hμg : 0 < μg) {B : Matrix κ ι ℝ}
    {v : ι → ℝ} {q : κ → ℝ} (hv : B *ᵥ v = σ • q) (hq : Bᵀ *ᵥ q = σ • v) :
    ((saddleDμ μf μg)⁻¹ * saddleBsym B) *ᵥ Sum.elim (Real.sqrt μg • v) (-(Real.sqrt μf • q)) =
      (-(σ / Real.sqrt (μf * μg))) • Sum.elim (Real.sqrt μg • v) (-(Real.sqrt μf • q)) := by
  simpa [neg_smul] using saddleDμ_inv_mul_eigenvector_aux (s := -1) hμf hμg (by norm_num) hv hq

/-- Full `±σ / √(μf * μg)` eigenpair characterization for nonzero singular pairs `(v, q)`. -/
theorem saddleDμ_inv_mul_saddleBsym_eigenvector_of_svd [Fintype ι] [Fintype κ] [DecidableEq ι]
    [DecidableEq κ] {μf μg σ : ℝ} (hμf : 0 < μf) (hμg : 0 < μg) {B : Matrix κ ι ℝ}
    {v : ι → ℝ} {q : κ → ℝ} (hne : v ≠ 0 ∨ q ≠ 0) (hv : B *ᵥ v = σ • q)
    (hq : Bᵀ *ᵥ q = σ • v) :
    (Sum.elim (Real.sqrt μg • v) (Real.sqrt μf • q) ≠ 0 ∧
      ((saddleDμ μf μg)⁻¹ * saddleBsym B) *ᵥ Sum.elim (Real.sqrt μg • v) (Real.sqrt μf • q) =
        (σ / Real.sqrt (μf * μg)) • Sum.elim (Real.sqrt μg • v) (Real.sqrt μf • q)) ∧
    (Sum.elim (Real.sqrt μg • v) (-(Real.sqrt μf • q)) ≠ 0 ∧
      ((saddleDμ μf μg)⁻¹ * saddleBsym B) *ᵥ Sum.elim (Real.sqrt μg • v) (-(Real.sqrt μf • q)) =
        (-(σ / Real.sqrt (μf * μg))) •
          Sum.elim (Real.sqrt μg • v) (-(Real.sqrt μf • q))) := by
  have hsf : Real.sqrt μf ≠ 0 := (Real.sqrt_pos.mpr hμf).ne'
  have hsg : Real.sqrt μg ≠ 0 := (Real.sqrt_pos.mpr hμg).ne'
  have hne_aux : ∀ s : ℝ, s ≠ 0 → Sum.elim (Real.sqrt μg • v) ((s * Real.sqrt μf) • q) ≠ 0 :=
    fun s hs h0 ↦ hne.elim
      (fun hv0 ↦ hv0 (funext fun i ↦ by simpa [hsg] using congrFun h0 (Sum.inl i)))
      (fun hq0 ↦ hq0 (funext fun j ↦ by simpa [hs, hsf] using congrFun h0 (Sum.inr j)))
  exact ⟨⟨by simpa using hne_aux 1 one_ne_zero,
      saddleDμ_inv_mul_saddleBsym_eigenvector_pos hμf hμg hv hq⟩,
    ⟨by simpa [neg_smul] using hne_aux (-1) (by norm_num),
      saddleDμ_inv_mul_saddleBsym_eigenvector_neg hμf hμg hv hq⟩⟩

end MatrixSaddleBounds

end EigenDBSym

/-! ### 4. Modified saddle Lyapunov energy & repaired `lem: bound Lya cross` -/

section SaddleModifiedLyapunov

variable {U P : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
  [NormedAddCommGroup P] [InnerProductSpace ℝ P]

/-- Modified saddle Lyapunov functional `ℰ^α` with corrected coupling term
`-α * ⟪B (v - u*), q - p*⟫_ℝ`. -/
def saddleModifiedLyapunov (μf μg α : ℝ) (f : U → ℝ) (g : P → ℝ) (gradf : U → U) (gradg : P → P)
    (B : U →L[ℝ] P) (uStar : U) (pStar : P) (u v : U) (p q : P) : ℝ :=
  saddleLyapunov μf μg f g uStar pStar u v p q +
    α * (⟪gradf u - gradf uStar, v - uStar⟫_ℝ + ⟪gradg p - gradg pStar, q - pStar⟫_ℝ) -
    α * ⟪B (v - uStar), q - pStar⟫_ℝ

/-- Definitional formula for `saddleModifiedLyapunov`. -/
theorem saddleModifiedLyapunov_def (μf μg α : ℝ) (f : U → ℝ) (g : P → ℝ) (gradf : U → U)
    (gradg : P → P) (B : U →L[ℝ] P) (uStar : U) (pStar : P) (u v : U) (p q : P) :
    saddleModifiedLyapunov μf μg α f g gradf gradg B uStar pStar u v p q =
      saddleLyapunov μf μg f g uStar pStar u v p q +
        α * (⟪gradf u - gradf uStar, v - uStar⟫_ℝ + ⟪gradg p - gradg pStar, q - pStar⟫_ℝ) -
        α * ⟪B (v - uStar), q - pStar⟫_ℝ := rfl

/-- At `(u*, u*, p*, p*)`, `saddleModifiedLyapunov` vanishes. -/
@[simp, grind =] theorem saddleModifiedLyapunov_self (μf μg α : ℝ) (f : U → ℝ) (g : P → ℝ)
    (gradf : U → U) (gradg : P → P) (B : U →L[ℝ] P) (uStar : U) (pStar : P) :
    saddleModifiedLyapunov μf μg α f g gradf gradg B uStar pStar uStar uStar pStar pStar = 0 := by
  simp [saddleModifiedLyapunov_def, saddleLyapunov_def]

/-- Saddle-point Lyapunov Bregman divergence `D_ℰ((u₀, v₀, p₀, q₀), (u₁, v₁, p₁, q₁))`. -/
def saddleLyapunovBregman (μf μg : ℝ) (f : U → ℝ) (g : P → ℝ) (u₀ v₀ : U) (p₀ q₀ : P)
    (u₁ v₁ : U) (p₁ q₁ : P) : ℝ :=
  bregmanDivergence f u₀ u₁ + bregmanDivergence g p₀ p₁ +
    (μf / 2) * ‖v₀ - v₁‖ ^ 2 + (μg / 2) * ‖q₀ - q₁‖ ^ 2

/-- Definitional formula for `saddleLyapunovBregman`. -/
theorem saddleLyapunovBregman_def (μf μg : ℝ) (f : U → ℝ) (g : P → ℝ) (u₀ v₀ : U) (p₀ q₀ : P)
    (u₁ v₁ : U) (p₁ q₁ : P) :
    saddleLyapunovBregman μf μg f g u₀ v₀ p₀ q₀ u₁ v₁ p₁ q₁ =
      bregmanDivergence f u₀ u₁ + bregmanDivergence g p₀ p₁ +
        (μf / 2) * ‖v₀ - v₁‖ ^ 2 + (μg / 2) * ‖q₀ - q₁‖ ^ 2 := rfl

/-- Diagonal vanishing of `saddleLyapunovBregman`. -/
@[simp, grind =] theorem saddleLyapunovBregman_self (μf μg : ℝ) (f : U → ℝ) (g : P → ℝ)
    (u v : U) (p q : P) :
    saddleLyapunovBregman μf μg f g u v p q u v p q = 0 := by
  simp [saddleLyapunovBregman_def]

/-- Anchoring `(u₁, v₁, p₁, q₁) = (u*, u*, p*, p*)` recovers `saddleLyapunov`. -/
theorem saddleLyapunovBregman_eq_saddleLyapunov (μf μg : ℝ) (f : U → ℝ) (g : P → ℝ)
    (uStar : U) (pStar : P) (u v : U) (p q : P) :
    saddleLyapunovBregman μf μg f g u v p q uStar uStar pStar pStar =
      saddleLyapunov μf μg f g uStar pStar u v p q := rfl

private lemma bregman_weighted_nonneg {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {μ β : ℝ} (hμ : 0 ≤ μ) (hβ : 0 ≤ β) {f : E → ℝ} {gradf : E → E} (hf : StrongConvexOn univ μ f)
    {x₁ : E} (hx₁ : HasFDerivAt f (innerSL ℝ (gradf x₁)) x₁) (x₀ y₀ y₁ : E) :
    0 ≤ bregmanDivergence f x₀ x₁ + β * ((μ / 2) * ‖y₀ - y₁‖ ^ 2) := by
  have := half_mul_norm_sub_sq_le_bregmanDivergence hf hx₁ x₀
  have h1 : 0 ≤ (μ / 2) * ‖x₁ - x₀‖ ^ 2 := by positivity
  have h2 : 0 ≤ β * ((μ / 2) * ‖y₀ - y₁‖ ^ 2) := by positivity
  linarith

/-- Nonnegativity of `saddleLyapunovBregman` for `0 ≤ μf, μg` and strongly convex `f, g`. -/
theorem saddleLyapunovBregman_nonneg {μf μg : ℝ} (hμf : 0 ≤ μf) (hμg : 0 ≤ μg)
    {f : U → ℝ} {g : P → ℝ} {gradf : U → U} {gradg : P → P}
    (hf : StrongConvexOn univ μf f) (hg : StrongConvexOn univ μg g)
    {u₁ : U} {p₁ : P} (hu₁ : HasFDerivAt f (innerSL ℝ (gradf u₁)) u₁)
    (hp₁ : HasFDerivAt g (innerSL ℝ (gradg p₁)) p₁) (u₀ v₀ v₁ : U) (p₀ q₀ q₁ : P) :
    0 ≤ saddleLyapunovBregman μf μg f g u₀ v₀ p₀ q₀ u₁ v₁ p₁ q₁ := by
  have h1 := bregman_weighted_nonneg hμf zero_le_one hf hu₁ u₀ v₀ v₁
  have h2 := bregman_weighted_nonneg hμg zero_le_one hg hp₁ p₀ q₀ q₁
  rw [saddleLyapunovBregman_def]; linarith

/-- Dimensionless splitting cross-ratio `max (α / (√β * r_F)) (α * normB / ((1 - β) * √(μf μg)))`.
-/
def saddleCrossRatio (μf Lf μg Lg normB β α : ℝ) : ℝ :=
  max (α / (Real.sqrt β * min (Real.sqrt (μf / Lf)) (Real.sqrt (μg / Lg))))
    (α * normB / ((1 - β) * Real.sqrt (μf * μg)))

/-- Definitional formula for `saddleCrossRatio`. -/
theorem saddleCrossRatio_def (μf Lf μg Lg normB β α : ℝ) :
    saddleCrossRatio μf Lf μg Lg normB β α =
      max (α / (Real.sqrt β * min (Real.sqrt (μf / Lf)) (Real.sqrt (μg / Lg))))
        (α * normB / ((1 - β) * Real.sqrt (μf * μg))) := rfl

/-- When `0 < normB` and `0 ≤ α`, `saddleCrossRatio = α / aorhbSaddleStepBound`. -/
theorem saddleCrossRatio_eq_div_stepBound {μf Lf μg Lg normB β α : ℝ} (hμf : 0 < μf)
    (hLf : 0 < Lf) (hμg : 0 < μg) (hLg : 0 < Lg) (hB : 0 < normB) (hβ : β ∈ Ioo (0 : ℝ) 1)
    (hα : 0 ≤ α) :
    saddleCrossRatio μf Lf μg Lg normB β α = α / aorhbSaddleStepBound μf Lf μg Lg normB β := by
  have ha := mul_pos (Real.sqrt_pos.mpr hβ.1) (rF_pos hμf hLf hμg hLg)
  have hb := mul_pos (sub_pos.mpr hβ.2) (div_pos (Real.sqrt_pos.mpr (mul_pos hμf hμg)) hB)
  have hB0 : normB ≠ 0 := hB.ne'
  rw [saddleCrossRatio_def, show α * normB / ((1 - β) * Real.sqrt (μf * μg)) =
      α / ((1 - β) * (Real.sqrt (μf * μg) / normB)) by field_simp, aorhbSaddleStepBound_def]
  rcases le_total (Real.sqrt β * min (Real.sqrt (μf / Lf)) (Real.sqrt (μg / Lg)))
      ((1 - β) * (Real.sqrt (μf * μg) / normB)) with hle | hle
  · rw [min_eq_left hle, max_eq_left (div_le_div_of_nonneg_left hα ha hle)]
  · rw [min_eq_right hle, max_eq_right (div_le_div_of_nonneg_left hα hb hle)]

/-- Characterization `saddleCrossRatio μf Lf μg Lg normB β α ≤ 1`. -/
theorem saddleCrossRatio_le_one_iff {μf Lf μg Lg normB β α : ℝ} (hμf : 0 < μf) (hLf : 0 < Lf)
    (hμg : 0 < μg) (hLg : 0 < Lg) (hβ : β ∈ Ioo (0 : ℝ) 1) :
    saddleCrossRatio μf Lf μg Lg normB β α ≤ 1 ↔
      α ≤ Real.sqrt β * min (Real.sqrt (μf / Lf)) (Real.sqrt (μg / Lg)) ∧
        α * normB ≤ (1 - β) * Real.sqrt (μf * μg) := by
  have h1 := mul_pos (Real.sqrt_pos.mpr hβ.1) (rF_pos hμf hLf hμg hLg)
  have h2 := mul_pos (sub_pos.mpr hβ.2) (Real.sqrt_pos.mpr (mul_pos hμf hμg))
  rw [saddleCrossRatio_def, max_le_iff, div_le_one h1, div_le_one h2]

private lemma abs_mul_inner_grad_single {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {μ L β α : ℝ} (hμ : 0 < μ) (hL : 0 < L) (hβ : 0 < β) (hα : 0 ≤ α) {f : E → ℝ}
    {gradf : E → E} (hf : ConvexOn ℝ univ f) (hsmooth : TauCeti.HasLipschitzGrad L f gradf)
    (x₀ y₀ x₁ y₁ : E) :
    |α * ⟪y₁ - y₀, gradf x₁ - gradf x₀⟫_ℝ| ≤
      (α / (Real.sqrt β * Real.sqrt (μ / L))) *
        (bregmanDivergence f x₀ x₁ + β * ((μ / 2) * ‖y₀ - y₁‖ ^ 2)) := by
  have hgb := div_two_mul_norm_grad_sub_sq_le_bregmanDivergence hL hf hsmooth x₁ x₀
  rw [norm_sub_rev (gradf x₁) (gradf x₀)] at hgb
  have hbreg_nn : 0 ≤ bregmanDivergence f x₀ x₁ :=
    (by positivity : 0 ≤ (1 / (2 * L)) * ‖gradf x₀ - gradf x₁‖ ^ 2).trans hgb
  have hcs : |⟪y₁ - y₀, gradf x₁ - gradf x₀⟫_ℝ| ≤
      Real.sqrt L * (Real.sqrt (2 * bregmanDivergence f x₀ x₁) * ‖y₀ - y₁‖) := by
    refine (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp ?_
    rw [sq_abs, mul_pow, mul_pow, Real.sq_sqrt hL.le, Real.sq_sqrt (by positivity)]
    have hcs00 : |⟪y₁ - y₀, gradf x₁ - gradf x₀⟫_ℝ| ≤ ‖y₀ - y₁‖ * ‖gradf x₀ - gradf x₁‖ := by
      simpa [norm_sub_rev] using abs_real_inner_le_norm (y₁ - y₀) (gradf x₁ - gradf x₀)
    have hcs0 := (sq_le_sq₀ (abs_nonneg _) (by positivity)).mpr hcs00
    rw [sq_abs, mul_pow] at hcs0
    have hm := mul_le_mul_of_nonneg_left hgb (by positivity : 0 ≤ 2 * L)
    rw [show 2 * L * (1 / (2 * L) * ‖gradf x₀ - gradf x₁‖ ^ 2) =
      ‖gradf x₀ - gradf x₁‖ ^ 2 by field_simp] at hm
    nlinarith [sq_nonneg ‖y₀ - y₁‖]
  have hbd := cross_quad_abs_bound one_pos (mul_pos hβ hμ) hα one_pos (Real.sqrt_nonneg L) hcs
  have h2a : |(2 * α) * ⟪y₁ - y₀, gradf x₁ - gradf x₀⟫_ℝ| =
      2 * |α * ⟪y₁ - y₀, gradf x₁ - gradf x₀⟫_ℝ| := by
    rw [show (2 * α) * ⟪y₁ - y₀, gradf x₁ - gradf x₀⟫_ℝ =
      2 * (α * ⟪y₁ - y₀, gradf x₁ - gradf x₀⟫_ℝ) by ring, abs_mul, abs_of_nonneg zero_le_two]
  have hcoeff : α * Real.sqrt L / Real.sqrt (β * μ) = α / (Real.sqrt β * Real.sqrt (μ / L)) := by
    rw [Real.sqrt_mul hβ.le, Real.sqrt_div hμ.le]; field_simp
  simp only [one_mul, Real.sq_sqrt (by positivity : 0 ≤ 2 * bregmanDivergence f x₀ x₁)] at hbd
  rw [h2a, hcoeff] at hbd
  linarith [show (α / (Real.sqrt β * Real.sqrt (μ / L))) *
    (2 * bregmanDivergence f x₀ x₁ + β * μ * ‖y₀ - y₁‖ ^ 2) =
    2 * ((α / (Real.sqrt β * Real.sqrt (μ / L))) *
      (bregmanDivergence f x₀ x₁ + β * ((μ / 2) * ‖y₀ - y₁‖ ^ 2))) by ring]

/-- Weighted primal-dual gradient cross-term bound, valid for every `β > 0`. -/
theorem saddleLyapunovBregman_grad_cross_le {μf Lf μg Lg β α : ℝ} (hμf : 0 < μf) (hLf : 0 < Lf)
    (hμg : 0 < μg) (hLg : 0 < Lg) (hβ : 0 < β) (hα : 0 ≤ α) {f : U → ℝ} {g : P → ℝ}
    {gradf : U → U} {gradg : P → P} (hf : StrongConvexOn univ μf f)
    (hg : StrongConvexOn univ μg g) (hf_smooth : TauCeti.HasLipschitzGrad Lf f gradf)
    (hg_smooth : TauCeti.HasLipschitzGrad Lg g gradg) (u₀ v₀ u₁ v₁ : U) (p₀ q₀ p₁ q₁ : P) :
    |α * (⟪v₁ - v₀, gradf u₁ - gradf u₀⟫_ℝ + ⟪q₁ - q₀, gradg p₁ - gradg p₀⟫_ℝ)| ≤
      (α / (Real.sqrt β * min (Real.sqrt (μf / Lf)) (Real.sqrt (μg / Lg)))) *
        (bregmanDivergence f u₀ u₁ + bregmanDivergence g p₀ p₁ +
          β * ((μf / 2) * ‖v₀ - v₁‖ ^ 2 + (μg / 2) * ‖q₀ - q₁‖ ^ 2)) := by
  have hcf := abs_mul_inner_grad_single hμf hLf hβ hα (hf.convexOn (fun _ ↦ by positivity))
    hf_smooth u₀ v₀ u₁ v₁
  have hcg := abs_mul_inner_grad_single hμg hLg hβ hα (hg.convexOn (fun _ ↦ by positivity))
    hg_smooth p₀ q₀ p₁ q₁
  have hrF := mul_pos (Real.sqrt_pos.mpr hβ) (rF_pos hμf hLf hμg hLg)
  have hrf_le := div_le_div_of_nonneg_left hα hrF
    (mul_le_mul_of_nonneg_left (min_le_left _ _) (Real.sqrt_nonneg _))
  have hrg_le := div_le_div_of_nonneg_left hα hrF
    (mul_le_mul_of_nonneg_left (min_le_right _ _) (Real.sqrt_nonneg _))
  have h1 := hcf.trans (mul_le_mul_of_nonneg_right hrf_le
    (bregman_weighted_nonneg hμf.le hβ.le hf (hf_smooth.hasFDerivAt u₁) u₀ v₀ v₁))
  have h2 := hcg.trans (mul_le_mul_of_nonneg_right hrg_le
    (bregman_weighted_nonneg hμg.le hβ.le hg (hg_smooth.hasFDerivAt p₁) p₀ q₀ q₁))
  have htri : |α * (⟪v₁ - v₀, gradf u₁ - gradf u₀⟫_ℝ + ⟪q₁ - q₀, gradg p₁ - gradg p₀⟫_ℝ)| ≤
      |α * ⟪v₁ - v₀, gradf u₁ - gradf u₀⟫_ℝ| + |α * ⟪q₁ - q₀, gradg p₁ - gradg p₀⟫_ℝ| := by
    rw [mul_add]; exact abs_add_le _ _
  linarith

/-- Weighted bilinear coupling cross-term bound with weight `1 - β > 0`. -/
theorem saddleLyapunovBregman_coup_cross_le {μf μg β α : ℝ} (hμf : 0 < μf) (hμg : 0 < μg)
    (hβ : β < 1) (hα : 0 ≤ α) (B : U →L[ℝ] P) (v₀ v₁ : U) (q₀ q₁ : P) :
    |α * ⟪B (v₁ - v₀), q₁ - q₀⟫_ℝ| ≤
      (α * ‖B‖ / ((1 - β) * Real.sqrt (μf * μg))) *
        ((1 - β) * ((μf / 2) * ‖v₀ - v₁‖ ^ 2 + (μg / 2) * ‖q₀ - q₁‖ ^ 2)) := by
  have hquad := abs_two_mul_inner_cross_le hμf hμg hα (by linarith : 0 < (1 - β) / 2) B
    (v₁ - v₀) (q₁ - q₀)
  have h2a : |(2 * α) * ⟪B (v₁ - v₀), q₁ - q₀⟫_ℝ| = 2 * |α * ⟪B (v₁ - v₀), q₁ - q₀⟫_ℝ| := by
    rw [show (2 * α) * ⟪B (v₁ - v₀), q₁ - q₀⟫_ℝ = 2 * (α * ⟪B (v₁ - v₀), q₁ - q₀⟫_ℝ) by ring,
      abs_mul, abs_of_nonneg zero_le_two]
  have hb0 : 1 - β ≠ 0 := (sub_pos.mpr hβ).ne'
  have hrt0 : Real.sqrt (μf * μg) ≠ 0 := (Real.sqrt_pos.mpr (mul_pos hμf hμg)).ne'
  have hdiv : α * ‖B‖ / (((1 - β) / 2) * Real.sqrt (μf * μg)) *
      (((1 - β) / 2) * (μf * ‖v₁ - v₀‖ ^ 2 + μg * ‖q₁ - q₀‖ ^ 2)) =
      2 * ((α * ‖B‖ / ((1 - β) * Real.sqrt (μf * μg))) *
        ((1 - β) * ((μf / 2) * ‖v₀ - v₁‖ ^ 2 + (μg / 2) * ‖q₀ - q₁‖ ^ 2))) := by
    rw [norm_sub_rev v₁ v₀, norm_sub_rev q₁ q₀]; field_simp
  linarith

/-- Two-sided saddle Bregman cross-term bounds for every `β ∈ Ioo 0 1` and `0 ≤ α`. -/
theorem saddleLyapunovBregman_cross_bounds {μf Lf μg Lg β α : ℝ} (hμf : 0 < μf) (hLf : 0 < Lf)
    (hμg : 0 < μg) (hLg : 0 < Lg) (hβ : β ∈ Ioo (0 : ℝ) 1) (hα : 0 ≤ α) {f : U → ℝ} {g : P → ℝ}
    {gradf : U → U} {gradg : P → P} (hf : StrongConvexOn univ μf f)
    (hg : StrongConvexOn univ μg g) (hf_smooth : TauCeti.HasLipschitzGrad Lf f gradf)
    (hg_smooth : TauCeti.HasLipschitzGrad Lg g gradg) (B : U →L[ℝ] P)
    (u₀ v₀ u₁ v₁ : U) (p₀ q₀ p₁ q₁ : P) :
    let r := saddleCrossRatio μf Lf μg Lg ‖B‖ β α
    let D := saddleLyapunovBregman μf μg f g u₀ v₀ p₀ q₀ u₁ v₁ p₁ q₁
    let cF := α * (⟪v₁ - v₀, gradf u₁ - gradf u₀⟫_ℝ + ⟪q₁ - q₀, gradg p₁ - gradg p₀⟫_ℝ)
    let cB := α * ⟪B (v₁ - v₀), q₁ - q₀⟫_ℝ
    |cF| + |cB| ≤ r * D ∧
      ((1 - r) * D ≤ D + cF - cB ∧ D + cF - cB ≤ (1 + r) * D) ∧
      ((1 - r) * D ≤ D + cF + cB ∧ D + cF + cB ≤ (1 + r) * D) ∧
      ((1 - r) * D ≤ D - cF - cB ∧ D - cF - cB ≤ (1 + r) * D) ∧
      ((1 - r) * D ≤ D - cF + cB ∧ D - cF + cB ≤ (1 + r) * D) := by
  have hF := saddleLyapunovBregman_grad_cross_le hμf hLf hμg hLg hβ.1 hα hf hg hf_smooth hg_smooth
    u₀ v₀ u₁ v₁ p₀ q₀ p₁ q₁
  have hB := saddleLyapunovBregman_coup_cross_le hμf hμg hβ.2 hα B v₀ v₁ q₀ q₁
  have hF_nn : 0 ≤ bregmanDivergence f u₀ u₁ + bregmanDivergence g p₀ p₁ +
      β * ((μf / 2) * ‖v₀ - v₁‖ ^ 2 + (μg / 2) * ‖q₀ - q₁‖ ^ 2) := by
    have := bregman_weighted_nonneg hμf.le hβ.1.le hf (hf_smooth.hasFDerivAt u₁) u₀ v₀ v₁
    have := bregman_weighted_nonneg hμg.le hβ.1.le hg (hg_smooth.hasFDerivAt p₁) p₀ q₀ q₁
    linarith
  have hB_nn : 0 ≤ (1 - β) * ((μf / 2) * ‖v₀ - v₁‖ ^ 2 + (μg / 2) * ‖q₀ - q₁‖ ^ 2) :=
    mul_nonneg (sub_pos.mpr hβ.2).le (by positivity)
  have hsum : |α * (⟪v₁ - v₀, gradf u₁ - gradf u₀⟫_ℝ + ⟪q₁ - q₀, gradg p₁ - gradg p₀⟫_ℝ)| +
      |α * ⟪B (v₁ - v₀), q₁ - q₀⟫_ℝ| ≤
      saddleCrossRatio μf Lf μg Lg ‖B‖ β α *
        saddleLyapunovBregman μf μg f g u₀ v₀ p₀ q₀ u₁ v₁ p₁ q₁ := by
    have hF_le := mul_le_mul_of_nonneg_right (le_max_left
      (α / (Real.sqrt β * min (Real.sqrt (μf / Lf)) (Real.sqrt (μg / Lg))))
      (α * ‖B‖ / ((1 - β) * Real.sqrt (μf * μg)))) hF_nn
    have hB_le := mul_le_mul_of_nonneg_right (le_max_right
      (α / (Real.sqrt β * min (Real.sqrt (μf / Lf)) (Real.sqrt (μg / Lg))))
      (α * ‖B‖ / ((1 - β) * Real.sqrt (μf * μg)))) hB_nn
    rw [saddleLyapunovBregman_def, saddleCrossRatio_def]
    exact (add_le_add (hF.trans hF_le) (hB.trans hB_le)).trans_eq (by ring)
  set cF := α * (⟪v₁ - v₀, gradf u₁ - gradf u₀⟫_ℝ + ⟪q₁ - q₀, gradg p₁ - gradg p₀⟫_ℝ)
  set cB := α * ⟪B (v₁ - v₀), q₁ - q₀⟫_ℝ
  refine ⟨hsum, ?_, ?_, ?_, ?_⟩ <;> constructor <;>
    linarith [neg_le_abs cF, le_abs_self cF, neg_le_abs cB, le_abs_self cB]

private lemma inner_sub_rev_prod {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (g : E → E) (x xStar y : E) :
    ⟪xStar - y, g xStar - g x⟫_ℝ = ⟪g x - g xStar, y - xStar⟫_ℝ := by
  rw [show xStar - y = -(y - xStar) by abel, show g xStar - g x = -(g x - g xStar) by abel,
    inner_neg_neg, real_inner_comm]

/-- Two-sided equivalence bounds `0 ≤ (1 - r) * ℰ ≤ ℰ^α ≤ 2 * ℰ` for
`saddleModifiedLyapunov`. -/
theorem saddleModifiedLyapunov_bounds {μf Lf μg Lg β α : ℝ} (hμf : 0 < μf) (hLf : 0 < Lf)
    (hμg : 0 < μg) (hLg : 0 < Lg) (hβ : β ∈ Ioo (0 : ℝ) 1) (hα0 : 0 ≤ α)
    (hαF : α ≤ Real.sqrt β * min (Real.sqrt (μf / Lf)) (Real.sqrt (μg / Lg)))
    {B : U →L[ℝ] P} (hαB : α * ‖B‖ ≤ (1 - β) * Real.sqrt (μf * μg)) {f : U → ℝ} {g : P → ℝ}
    {gradf : U → U} {gradg : P → P} (hf : StrongConvexOn univ μf f)
    (hg : StrongConvexOn univ μg g) (hf_smooth : TauCeti.HasLipschitzGrad Lf f gradf)
    (hg_smooth : TauCeti.HasLipschitzGrad Lg g gradg) (uStar : U) (pStar : P)
    (u v : U) (p q : P) :
    let r := saddleCrossRatio μf Lf μg Lg ‖B‖ β α
    0 ≤ (1 - r) * saddleLyapunov μf μg f g uStar pStar u v p q ∧
      (1 - r) * saddleLyapunov μf μg f g uStar pStar u v p q ≤
        saddleModifiedLyapunov μf μg α f g gradf gradg B uStar pStar u v p q ∧
      saddleModifiedLyapunov μf μg α f g gradf gradg B uStar pStar u v p q ≤
        2 * saddleLyapunov μf μg f g uStar pStar u v p q := by
  have hr_le := (saddleCrossRatio_le_one_iff hμf hLf hμg hLg hβ).mpr ⟨hαF, hαB⟩
  have hcb := (saddleLyapunovBregman_cross_bounds hμf hLf hμg hLg hβ hα0 hf hg hf_smooth hg_smooth
    B u v uStar uStar p q pStar pStar).2.1
  have hcB_eq : ⟪B (uStar - v), pStar - q⟫_ℝ = ⟪B (v - uStar), q - pStar⟫_ℝ := by
    rw [show uStar - v = -(v - uStar) by abel, show pStar - q = -(q - pStar) by abel, map_neg,
      inner_neg_neg]
  rw [saddleLyapunovBregman_eq_saddleLyapunov, inner_sub_rev_prod, inner_sub_rev_prod, hcB_eq]
    at hcb
  have hEnn := saddleLyapunov_nonneg hμf.le hμg.le hf hg
    (hf_smooth.hasFDerivAt uStar).differentiableAt
    (hg_smooth.hasFDerivAt pStar).differentiableAt u v p q
  rw [saddleModifiedLyapunov_def]
  exact ⟨mul_nonneg (sub_nonneg.mpr hr_le) hEnn, hcb.1,
    hcb.2.trans (mul_le_mul_of_nonneg_right (by linarith) hEnn)⟩

private lemma saddleLyapunovBregman_grad_cross_le_one {μf Lf μg Lg α : ℝ} (hμf : 0 < μf)
    (hLf : 0 < Lf) (hμg : 0 < μg) (hLg : 0 < Lg) (hα : 0 ≤ α) {f : U → ℝ} {g : P → ℝ}
    {gradf : U → U} {gradg : P → P} (hf : StrongConvexOn univ μf f)
    (hg : StrongConvexOn univ μg g) (hf_smooth : TauCeti.HasLipschitzGrad Lf f gradf)
    (hg_smooth : TauCeti.HasLipschitzGrad Lg g gradg) (u₀ v₀ u₁ v₁ : U) (p₀ q₀ p₁ q₁ : P) :
    |α * (⟪v₁ - v₀, gradf u₁ - gradf u₀⟫_ℝ + ⟪q₁ - q₀, gradg p₁ - gradg p₀⟫_ℝ)| ≤
      (α / min (Real.sqrt (μf / Lf)) (Real.sqrt (μg / Lg))) *
        saddleLyapunovBregman μf μg f g u₀ v₀ p₀ q₀ u₁ v₁ p₁ q₁ := by
  have h := saddleLyapunovBregman_grad_cross_le hμf hLf hμg hLg zero_lt_one hα hf hg
    hf_smooth hg_smooth u₀ v₀ u₁ v₁ p₀ q₀ p₁ q₁
  rw [Real.sqrt_one, one_mul, one_mul] at h
  rwa [saddleLyapunovBregman_def, show bregmanDivergence f u₀ u₁ + bregmanDivergence g p₀ p₁ +
    (μf / 2) * ‖v₀ - v₁‖ ^ 2 + (μg / 2) * ‖q₀ - q₁‖ ^ 2 =
    bregmanDivergence f u₀ u₁ + bregmanDivergence g p₀ p₁ +
      ((μf / 2) * ‖v₀ - v₁‖ ^ 2 + (μg / 2) * ‖q₀ - q₁‖ ^ 2) by ring]

/-- Zero-coupling (`B = 0`) version of `saddleModifiedLyapunov_bounds`. -/
theorem saddleModifiedLyapunov_bounds_zero_coupling {μf Lf μg Lg α : ℝ} (hμf : 0 < μf)
    (hLf : 0 < Lf) (hμg : 0 < μg) (hLg : 0 < Lg) (hα0 : 0 ≤ α)
    (hα : α ≤ min (Real.sqrt (μf / Lf)) (Real.sqrt (μg / Lg))) {f : U → ℝ} {g : P → ℝ}
    {gradf : U → U} {gradg : P → P} (hf : StrongConvexOn univ μf f)
    (hg : StrongConvexOn univ μg g) (hf_smooth : TauCeti.HasLipschitzGrad Lf f gradf)
    (hg_smooth : TauCeti.HasLipschitzGrad Lg g gradg) (uStar : U) (pStar : P)
    (u v : U) (p q : P) :
    let r := α / min (Real.sqrt (μf / Lf)) (Real.sqrt (μg / Lg))
    0 ≤ (1 - r) * saddleLyapunov μf μg f g uStar pStar u v p q ∧
      (1 - r) * saddleLyapunov μf μg f g uStar pStar u v p q ≤
        saddleModifiedLyapunov μf μg α f g gradf gradg (0 : U →L[ℝ] P) uStar pStar u v p q ∧
      saddleModifiedLyapunov μf μg α f g gradf gradg (0 : U →L[ℝ] P) uStar pStar u v p q ≤
        2 * saddleLyapunov μf μg f g uStar pStar u v p q := by
  have hgrad := saddleLyapunovBregman_grad_cross_le_one hμf hLf hμg hLg hα0 hf hg hf_smooth
    hg_smooth u v uStar uStar p q pStar pStar
  rw [inner_sub_rev_prod, inner_sub_rev_prod, saddleLyapunovBregman_eq_saddleLyapunov] at hgrad
  obtain ⟨hlo, hhi⟩ := abs_le.mp hgrad
  have hEnn := saddleLyapunov_nonneg hμf.le hμg.le hf hg
    (hf_smooth.hasFDerivAt uStar).differentiableAt
    (hg_smooth.hasFDerivAt pStar).differentiableAt u v p q
  have hr_le : α / min (Real.sqrt (μf / Lf)) (Real.sqrt (μg / Lg)) ≤ 1 :=
    (div_le_one (rF_pos hμf hLf hμg hLg)).mpr hα
  rw [saddleModifiedLyapunov_def]; simp only [zero_apply, inner_zero_left, mul_zero, sub_zero]
  exact ⟨mul_nonneg (sub_nonneg.mpr hr_le) hEnn, by linarith,
    by nlinarith [mul_le_mul_of_nonneg_right (by linarith [hr_le] :
      1 + α / min (Real.sqrt (μf / Lf)) (Real.sqrt (μg / Lg)) ≤ 2) hEnn]⟩

end SaddleModifiedLyapunov

/-! ### 5. Correction identity, telescoping bridge, and Theorem 1.2 -/

section SaddleConvergenceTheorem

variable {U P : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
  [NormedAddCommGroup P] [InnerProductSpace ℝ P]

/-- Implicit-Euler and over-relaxation correction identity for `IsAORHBSaddleStep`. -/
theorem saddle_aorhb_correctionIE {μf μg α : ℝ} (hα : α ≠ 0) {gradf : U → U} {gradg : P → P}
    {B : U →L[ℝ] P} {Bstar : P →L[ℝ] U} {u v : ℕ → U} {p q : ℕ → P} {k : ℕ}
    (hk : IsAORHBSaddleStep μf μg α gradf gradg B Bstar u v p q k) :
    u (k + 1) - u k = α • (v (k + 1) - u (k + 1)) - α • (v (k + 1) - v k) ∧
      p (k + 1) - p k = α • (q (k + 1) - p (k + 1)) - α • (q (k + 1) - q k) ∧
      v (k + 1) - v k =
        α • (u (k + 1) - v (k + 1) - μf⁻¹ • (gradf (u (k + 1)) + Bstar (q (k + 1)))) -
          α • (μf⁻¹ • (gradf (u (k + 1)) - gradf (u k))) +
          α • (μf⁻¹ • Bstar (q (k + 1) - q k)) ∧
      q (k + 1) - q k =
        α • (p (k + 1) - q (k + 1) - μg⁻¹ • (gradg (p (k + 1)) - B (v (k + 1)))) -
          α • (μg⁻¹ • (gradg (p (k + 1)) - gradg (p k))) +
          α • (μg⁻¹ • B (v (k + 1) - v k)) := by
  have hu := congrArg (α • ·) hk.1; have hp := congrArg (α • ·) hk.2.1
  have hv := congrArg (α • ·) hk.2.2.1; have hq := congrArg (α • ·) hk.2.2.2
  rw [smul_smul, mul_inv_cancel₀ hα, one_smul] at hu hp hv hq
  refine ⟨by rw [hu, ← smul_sub]; congr 1; abel, by rw [hp, ← smul_sub]; congr 1; abel, ?_, ?_⟩
  · have hsplit : (2 : ℝ) • gradf (u (k + 1)) - gradf (u k) + Bstar (q k) =
        (gradf (u (k + 1)) + Bstar (q (k + 1))) + (gradf (u (k + 1)) - gradf (u k)) -
          Bstar (q (k + 1) - q k) := by rw [map_sub]; module
    simp only [hv, hsplit, smul_sub, smul_add]; abel
  · have hsplit : (2 : ℝ) • gradg (p (k + 1)) - gradg (p k) - B ((2 : ℝ) • v (k + 1) - v k) =
        (gradg (p (k + 1)) - B (v (k + 1))) + (gradg (p (k + 1)) - gradg (p k)) -
          B (v (k + 1) - v k) := by
      rw [show (2 : ℝ) • v (k + 1) - v k = v (k + 1) + (v (k + 1) - v k) by module, map_add]
      module
    simp only [hq, hsplit, smul_sub, smul_add]; abel

private lemma bregman_diff_eq_aux {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {f : E → ℝ} {gradf : E → E} {xStar x₀ x₁ : E}
    (hxStar : HasFDerivAt f (innerSL ℝ (gradf xStar)) xStar)
    (hx₁ : HasFDerivAt f (innerSL ℝ (gradf x₁)) x₁) :
    bregmanDivergence f x₁ xStar - bregmanDivergence f x₀ xStar =
      ⟪gradf x₁ - gradf xStar, x₁ - x₀⟫_ℝ - bregmanDivergence f x₀ x₁ := by
  have hxy : ⟪gradf xStar, x₁ - xStar⟫_ℝ - ⟪gradf xStar, x₀ - xStar⟫_ℝ =
      ⟪gradf xStar, x₁ - x₀⟫_ℝ := by
    rw [← inner_sub_right, show (x₁ - xStar) - (x₀ - xStar) = x₁ - x₀ by abel]
  have hxy2 : ⟪gradf x₁, x₀ - x₁⟫_ℝ = -⟪gradf x₁, x₁ - x₀⟫_ℝ := by
    rw [show x₀ - x₁ = -(x₁ - x₀) by abel, inner_neg_right]
  rw [bregmanDivergence_eq_sub_inner hxStar x₁, bregmanDivergence_eq_sub_inner hxStar x₀,
    bregmanDivergence_eq_sub_inner hx₁ x₀, inner_sub_left]; linarith

/-- Exact Bregman difference identity for `saddleLyapunov` between two states. -/
theorem saddleLyapunov_diff_eq {μf μg : ℝ} {f : U → ℝ} {g : P → ℝ} {gradf : U → U}
    {gradg : P → P} (uStar : U) (pStar : P) {u₀ v₀ u₁ v₁ : U} {p₀ q₀ p₁ q₁ : P}
    (huStar : HasFDerivAt f (innerSL ℝ (gradf uStar)) uStar)
    (hpStar : HasFDerivAt g (innerSL ℝ (gradg pStar)) pStar)
    (hu₁ : HasFDerivAt f (innerSL ℝ (gradf u₁)) u₁)
    (hp₁ : HasFDerivAt g (innerSL ℝ (gradg p₁)) p₁) :
    saddleLyapunov μf μg f g uStar pStar u₁ v₁ p₁ q₁ -
        saddleLyapunov μf μg f g uStar pStar u₀ v₀ p₀ q₀ =
      ⟪gradf u₁ - gradf uStar, u₁ - u₀⟫_ℝ + ⟪gradg p₁ - gradg pStar, p₁ - p₀⟫_ℝ +
        μf * ⟪v₁ - uStar, v₁ - v₀⟫_ℝ + μg * ⟪q₁ - pStar, q₁ - q₀⟫_ℝ -
        saddleLyapunovBregman μf μg f g u₀ v₀ p₀ q₀ u₁ v₁ p₁ q₁ := by
  have hbf := bregman_diff_eq_aux huStar hu₁ (x₀ := u₀)
  have hbg := bregman_diff_eq_aux hpStar hp₁ (x₀ := p₀)
  have hv : (μf / 2) * (‖v₁ - uStar‖ ^ 2 - ‖v₀ - uStar‖ ^ 2) =
      μf * ⟪v₁ - uStar, v₁ - v₀⟫_ℝ - (μf / 2) * ‖v₀ - v₁‖ ^ 2 := by
    have hnsq := congrArg ((μf / 2) * ·) (norm_sq_sub_eq_saddle (v₁ - uStar) (v₀ - uStar))
    rw [show (v₁ - uStar) - (v₀ - uStar) = v₁ - v₀ by abel, norm_sub_rev v₁ v₀] at hnsq; linarith
  have hq : (μg / 2) * (‖q₁ - pStar‖ ^ 2 - ‖q₀ - pStar‖ ^ 2) =
      μg * ⟪q₁ - pStar, q₁ - q₀⟫_ℝ - (μg / 2) * ‖q₀ - q₁‖ ^ 2 := by
    have hnsq := congrArg ((μg / 2) * ·) (norm_sq_sub_eq_saddle (q₁ - pStar) (q₀ - pStar))
    rw [show (q₁ - pStar) - (q₀ - pStar) = q₁ - q₀ by abel, norm_sub_rev q₁ q₀] at hnsq; linarith
  rw [saddleLyapunov_def, saddleLyapunov_def, saddleLyapunovBregman_def]; linarith

/-- Exact one-step telescoping bridge identity for `saddleModifiedLyapunov`. -/
theorem saddleModifiedLyapunov_diff_eq {μf μg α : ℝ} (hμf : μf ≠ 0) (hμg : μg ≠ 0)
    (hα : α ≠ 0) {f : U → ℝ} {g : P → ℝ} {gradf : U → U} {gradg : P → P} {B : U →L[ℝ] P}
    {Bstar : P →L[ℝ] U} (hB : ∀ u p, ⟪B u, p⟫_ℝ = ⟪u, Bstar p⟫_ℝ) (uStar : U) (pStar : P)
    (huStar : HasFDerivAt f (innerSL ℝ (gradf uStar)) uStar)
    (hpStar : HasFDerivAt g (innerSL ℝ (gradg pStar)) pStar) {u v : ℕ → U} {p q : ℕ → P}
    {k : ℕ} (hu₁ : HasFDerivAt f (innerSL ℝ (gradf (u (k + 1)))) (u (k + 1)))
    (hp₁ : HasFDerivAt g (innerSL ℝ (gradg (p (k + 1)))) (p (k + 1)))
    (hk : IsAORHBSaddleStep μf μg α gradf gradg B Bstar u v p q k) :
    let w₁ := WithLp.toLp 2
      (WithLp.toLp 2 (u (k + 1), p (k + 1)), WithLp.toLp 2 (v (k + 1), q (k + 1)))
    saddleModifiedLyapunov μf μg α f g gradf gradg B uStar pStar
        (u (k + 1)) (v (k + 1)) (p (k + 1)) (q (k + 1)) -
      saddleModifiedLyapunov μf μg α f g gradf gradg B uStar pStar (u k) (v k) (p k) (q k) =
      α * ⟪saddleLyapunovGrad μf μg gradf gradg uStar pStar w₁,
          hbSaddleFlowField μf μg gradf gradg B Bstar w₁⟫_ℝ -
        saddleLyapunovBregman μf μg f g
          (u k) (v k) (p k) (q k) (u (k + 1)) (v (k + 1)) (p (k + 1)) (q (k + 1)) -
        α * (⟪v (k + 1) - v k, gradf (u (k + 1)) - gradf (u k)⟫_ℝ +
          ⟪q (k + 1) - q k, gradg (p (k + 1)) - gradg (p k)⟫_ℝ) +
        α * ⟪B (v (k + 1) - v k), q (k + 1) - q k⟫_ℝ := by
  dsimp only
  have hsub := saddleLyapunov_diff_eq (μf := μf) (μg := μg) uStar pStar huStar hpStar hu₁ hp₁
    (u₀ := u k) (v₀ := v k) (p₀ := p k) (q₀ := q k) (v₁ := v (k + 1)) (q₁ := q (k + 1))
  obtain ⟨hu_ie, hp_ie, hv_ie, hq_ie⟩ := saddle_aorhb_correctionIE hα hk
  have h1 : ⟪gradf (u (k + 1)) - gradf uStar, u (k + 1) - u k⟫_ℝ =
      α * ⟪gradf (u (k + 1)) - gradf uStar, v (k + 1) - u (k + 1)⟫_ℝ -
        α * ⟪gradf (u (k + 1)) - gradf uStar, v (k + 1) - v k⟫_ℝ := by
    rw [hu_ie, inner_sub_right, real_inner_smul_right, real_inner_smul_right]
  have h2 : ⟪gradg (p (k + 1)) - gradg pStar, p (k + 1) - p k⟫_ℝ =
      α * ⟪gradg (p (k + 1)) - gradg pStar, q (k + 1) - p (k + 1)⟫_ℝ -
        α * ⟪gradg (p (k + 1)) - gradg pStar, q (k + 1) - q k⟫_ℝ := by
    rw [hp_ie, inner_sub_right, real_inner_smul_right, real_inner_smul_right]
  have h3 : μf * ⟪v (k + 1) - uStar, v (k + 1) - v k⟫_ℝ =
      α * ⟪μf • (v (k + 1) - uStar), u (k + 1) - v (k + 1) -
          μf⁻¹ • (gradf (u (k + 1)) + Bstar (q (k + 1)))⟫_ℝ -
        α * ⟪v (k + 1) - uStar, gradf (u (k + 1)) - gradf (u k)⟫_ℝ +
        α * ⟪B (v (k + 1) - uStar), q (k + 1) - q k⟫_ℝ := by
    rw [hv_ie, inner_add_right, inner_sub_right, real_inner_smul_right, real_inner_smul_right,
      real_inner_smul_right, real_inner_smul_right, real_inner_smul_right, real_inner_smul_left,
      hB]; field_simp
  have h4 : μg * ⟪q (k + 1) - pStar, q (k + 1) - q k⟫_ℝ =
      α * ⟪μg • (q (k + 1) - pStar), p (k + 1) - q (k + 1) -
          μg⁻¹ • (gradg (p (k + 1)) - B (v (k + 1)))⟫_ℝ -
        α * ⟪q (k + 1) - pStar, gradg (p (k + 1)) - gradg (p k)⟫_ℝ +
        α * ⟪B (v (k + 1) - v k), q (k + 1) - pStar⟫_ℝ := by
    rw [hq_ie, inner_add_right, inner_sub_right, real_inner_smul_right, real_inner_smul_right,
      real_inner_smul_right, real_inner_smul_right, real_inner_smul_right, real_inner_smul_left,
      real_inner_comm (q (k + 1) - pStar) (B (v (k + 1) - v k))]; field_simp
  have hcf := congrArg (α * ·) (inner_cross_diff_id_saddle (gradf (u (k + 1)) - gradf uStar)
    (gradf (u k) - gradf uStar) (v (k + 1) - uStar) (v k - uStar))
  have hcg := congrArg (α * ·) (inner_cross_diff_id_saddle (gradg (p (k + 1)) - gradg pStar)
    (gradg (p k) - gradg pStar) (q (k + 1) - pStar) (q k - pStar))
  have hcB := congrArg (α * ·) (bilin_cross_diff_id B (v (k + 1) - uStar) (v k - uStar)
    (q (k + 1) - pStar) (q k - pStar))
  simp only [sub_sub_sub_cancel_right] at hcf hcg hcB
  rw [saddleModifiedLyapunov_def, saddleModifiedLyapunov_def, saddleLyapunovGrad_apply,
    hbSaddleFlowField_apply, WithLp.prod_inner_apply, WithLp.prod_inner_apply,
    WithLp.prod_inner_apply]
  simp only [WithLp.toLp_fst, WithLp.toLp_snd]
  linear_combination hsub + h1 + h2 + h3 + h4 + hcf + hcg - hcB

private lemma one_step_decay_of_bounds {μf μg α : ℝ} (hμf : 0 < μf) (hμg : 0 < μg) (hα0 : 0 < α)
    {f : U → ℝ} {g : P → ℝ} {gradf : U → U} {gradg : P → P} (hf : StrongConvexOn univ μf f)
    (hg : StrongConvexOn univ μg g) {B : U →L[ℝ] P} {Bstar : P →L[ℝ] U}
    (hB : ∀ u p, ⟪B u, p⟫_ℝ = ⟪u, Bstar p⟫_ℝ) {uStar : U} {pStar : P}
    (huStar : HasFDerivAt f (innerSL ℝ (gradf uStar)) uStar)
    (hpStar : HasFDerivAt g (innerSL ℝ (gradg pStar)) pStar)
    (hkkt : IsSaddleKKT gradf gradg B Bstar uStar pStar) {u v : ℕ → U} {p q : ℕ → P} {k : ℕ}
    (hu₁ : HasFDerivAt f (innerSL ℝ (gradf (u (k + 1)))) (u (k + 1)))
    (hp₁ : HasFDerivAt g (innerSL ℝ (gradg (p (k + 1)))) (p (k + 1)))
    (hk : IsAORHBSaddleStep μf μg α gradf gradg B Bstar u v p q k)
    (hrem : 0 ≤ saddleLyapunovBregman μf μg f g
        (u k) (v k) (p k) (q k) (u (k + 1)) (v (k + 1)) (p (k + 1)) (q (k + 1)) +
      α * (⟪v (k + 1) - v k, gradf (u (k + 1)) - gradf (u k)⟫_ℝ +
        ⟪q (k + 1) - q k, gradg (p (k + 1)) - gradg (p k)⟫_ℝ) -
      α * ⟪B (v (k + 1) - v k), q (k + 1) - q k⟫_ℝ)
    (hub : saddleModifiedLyapunov μf μg α f g gradf gradg B uStar pStar
        (u (k + 1)) (v (k + 1)) (p (k + 1)) (q (k + 1)) ≤
      2 * saddleLyapunov μf μg f g uStar pStar (u (k + 1)) (v (k + 1)) (p (k + 1)) (q (k + 1))) :
    saddleModifiedLyapunov μf μg α f g gradf gradg B uStar pStar
        (u (k + 1)) (v (k + 1)) (p (k + 1)) (q (k + 1)) -
      saddleModifiedLyapunov μf μg α f g gradf gradg B uStar pStar (u k) (v k) (p k) (q k) ≤
      -α * saddleLyapunov μf μg f g uStar pStar (u (k + 1)) (v (k + 1)) (p (k + 1)) (q (k + 1)) ∧
    saddleModifiedLyapunov μf μg α f g gradf gradg B uStar pStar
        (u (k + 1)) (v (k + 1)) (p (k + 1)) (q (k + 1)) -
      saddleModifiedLyapunov μf μg α f g gradf gradg B uStar pStar (u k) (v k) (p k) (q k) ≤
      -(α / 2) * saddleModifiedLyapunov μf μg α f g gradf gradg B uStar pStar
        (u (k + 1)) (v (k + 1)) (p (k + 1)) (q (k + 1)) := by
  have hslya := hbSaddleFlow_strong_lyapunov hμf.ne' hμg.ne' hf hg huStar hpStar hB hkkt
    (v := v (k + 1)) (q := q (k + 1)) hu₁ hp₁
  have hpos_diff : 0 ≤ (μf / 2) * ‖v (k + 1) - u (k + 1)‖ ^ 2 +
      (μg / 2) * ‖q (k + 1) - p (k + 1)‖ ^ 2 := by positivity
  have hbridge := saddleModifiedLyapunov_diff_eq hμf.ne' hμg.ne' hα0.ne' hB uStar pStar
    huStar hpStar hu₁ hp₁ hk
  exact ⟨by nlinarith, by nlinarith⟩

/-- One-step geometric decay inequality for `saddleModifiedLyapunov`. -/
theorem saddle_aorhb_one_step_decay {μf Lf μg Lg β α : ℝ} (hμf : 0 < μf) (hLf : 0 < Lf)
    (hμg : 0 < μg) (hLg : 0 < Lg) (hβ : β ∈ Ioo (0 : ℝ) 1) (hα0 : 0 < α)
    (hαF : α ≤ Real.sqrt β * min (Real.sqrt (μf / Lf)) (Real.sqrt (μg / Lg)))
    {B : U →L[ℝ] P} (hαB : α * ‖B‖ ≤ (1 - β) * Real.sqrt (μf * μg)) {f : U → ℝ} {g : P → ℝ}
    {gradf : U → U} {gradg : P → P} (hf : StrongConvexOn univ μf f)
    (hg : StrongConvexOn univ μg g) (hf_smooth : TauCeti.HasLipschitzGrad Lf f gradf)
    (hg_smooth : TauCeti.HasLipschitzGrad Lg g gradg) {Bstar : P →L[ℝ] U}
    (hB : ∀ u p, ⟪B u, p⟫_ℝ = ⟪u, Bstar p⟫_ℝ) {uStar : U} {pStar : P}
    (hkkt : IsSaddleKKT gradf gradg B Bstar uStar pStar) {u v : ℕ → U} {p q : ℕ → P} {k : ℕ}
    (hk : IsAORHBSaddleStep μf μg α gradf gradg B Bstar u v p q k) :
    saddleModifiedLyapunov μf μg α f g gradf gradg B uStar pStar
        (u (k + 1)) (v (k + 1)) (p (k + 1)) (q (k + 1)) -
      saddleModifiedLyapunov μf μg α f g gradf gradg B uStar pStar (u k) (v k) (p k) (q k) ≤
      -α * saddleLyapunov μf μg f g uStar pStar (u (k + 1)) (v (k + 1)) (p (k + 1)) (q (k + 1)) ∧
    saddleModifiedLyapunov μf μg α f g gradf gradg B uStar pStar
        (u (k + 1)) (v (k + 1)) (p (k + 1)) (q (k + 1)) -
      saddleModifiedLyapunov μf μg α f g gradf gradg B uStar pStar (u k) (v k) (p k) (q k) ≤
      -(α / 2) * saddleModifiedLyapunov μf μg α f g gradf gradg B uStar pStar
        (u (k + 1)) (v (k + 1)) (p (k + 1)) (q (k + 1)) := by
  have hr_le := (saddleCrossRatio_le_one_iff hμf hLf hμg hLg hβ).mpr ⟨hαF, hαB⟩
  have hcross := (saddleLyapunovBregman_cross_bounds hμf hLf hμg hLg hβ hα0.le hf hg hf_smooth
    hg_smooth B (u k) (v k) (u (k + 1)) (v (k + 1)) (p k) (q k) (p (k + 1)) (q (k + 1))).2.1.1
  have hD_nn := saddleLyapunovBregman_nonneg hμf.le hμg.le hf hg
    (hf_smooth.hasFDerivAt (u (k + 1))) (hg_smooth.hasFDerivAt (p (k + 1)))
    (u k) (v k) (v (k + 1)) (p k) (q k) (q (k + 1))
  have hub := (saddleModifiedLyapunov_bounds hμf hLf hμg hLg hβ hα0.le hαF hαB hf hg hf_smooth
    hg_smooth uStar pStar (u (k + 1)) (v (k + 1)) (p (k + 1)) (q (k + 1))).2.2
  exact one_step_decay_of_bounds hμf hμg hα0 hf hg hB (hf_smooth.hasFDerivAt uStar)
    (hg_smooth.hasFDerivAt pStar) hkkt (hf_smooth.hasFDerivAt (u (k + 1)))
    (hg_smooth.hasFDerivAt (p (k + 1))) hk
    ((mul_nonneg (sub_nonneg.mpr hr_le) hD_nn).trans hcross) hub

/-- Global geometric decay of `saddleModifiedLyapunov` and `saddleLyapunov`. -/
theorem saddle_aorhb_decay {μf Lf μg Lg β α : ℝ} (hμf : 0 < μf) (hLf : 0 < Lf) (hμg : 0 < μg)
    (hLg : 0 < Lg) (hβ : β ∈ Ioo (0 : ℝ) 1) (hα0 : 0 < α)
    (hαF : α ≤ Real.sqrt β * min (Real.sqrt (μf / Lf)) (Real.sqrt (μg / Lg)))
    {B : U →L[ℝ] P} (hαB : α * ‖B‖ ≤ (1 - β) * Real.sqrt (μf * μg)) {f : U → ℝ} {g : P → ℝ}
    {gradf : U → U} {gradg : P → P} (hf : StrongConvexOn univ μf f)
    (hg : StrongConvexOn univ μg g) (hf_smooth : TauCeti.HasLipschitzGrad Lf f gradf)
    (hg_smooth : TauCeti.HasLipschitzGrad Lg g gradg) {Bstar : P →L[ℝ] U}
    (hB : ∀ u p, ⟪B u, p⟫_ℝ = ⟪u, Bstar p⟫_ℝ) {uStar : U} {pStar : P}
    (hkkt : IsSaddleKKT gradf gradg B Bstar uStar pStar) {u v : ℕ → U} {p q : ℕ → P}
    (hsteps : ∀ j : ℕ, IsAORHBSaddleStep μf μg α gradf gradg B Bstar u v p q j) (k : ℕ) :
    saddleModifiedLyapunov μf μg α f g gradf gradg B uStar pStar (u k) (v k) (p k) (q k) ≤
        (1 / (1 + α / 2)) ^ k *
          saddleModifiedLyapunov μf μg α f g gradf gradg B uStar pStar (u 0) (v 0) (p 0) (q 0) ∧
      saddleLyapunov μf μg f g uStar pStar (u (k + 1)) (v (k + 1)) (p (k + 1)) (q (k + 1)) ≤
        α⁻¹ * (1 / (1 + α / 2)) ^ k *
          saddleModifiedLyapunov μf μg α f g gradf gradg B uStar pStar (u 0) (v 0) (p 0) (q 0) :=
  decay_of_one_step_bridge hα0
    (fun m ↦ saddleLyapunov μf μg f g uStar pStar (u m) (v m) (p m) (q m))
    (fun m ↦ saddleModifiedLyapunov μf μg α f g gradf gradg B uStar pStar
      (u m) (v m) (p m) (q m))
    (fun m ↦ by
      have h := saddleModifiedLyapunov_bounds hμf hLf hμg hLg hβ hα0.le hαF hαB hf hg
        hf_smooth hg_smooth uStar pStar (u m) (v m) (p m) (q m)
      exact h.1.trans h.2.1)
    (fun m ↦ saddle_aorhb_one_step_decay hμf hLf hμg hLg hβ hα0 hαF hαB hf hg hf_smooth hg_smooth
      hB hkkt (hsteps m)) k

/-- Parameterized global linear convergence rate of `AOR-HB-saddle` for any `0 < α` satisfying
the `β ∈ Ioo 0 1` stability bounds (valid for all `B`, including `B = 0`). -/
theorem thm_convergence_rate_of_aorhb_saddle_with_step {μf Lf μg Lg β α : ℝ} (hμf : 0 < μf)
    (hLf : 0 < Lf) (hμg : 0 < μg) (hLg : 0 < Lg) (hβ : β ∈ Ioo (0 : ℝ) 1) (hα0 : 0 < α)
    (hαF : α ≤ Real.sqrt β * min (Real.sqrt (μf / Lf)) (Real.sqrt (μg / Lg)))
    {B : U →L[ℝ] P} (hαB : α * ‖B‖ ≤ (1 - β) * Real.sqrt (μf * μg)) {f : U → ℝ} {g : P → ℝ}
    {gradf : U → U} {gradg : P → P} (hf : StrongConvexOn univ μf f)
    (hg : StrongConvexOn univ μg g) (hf_smooth : TauCeti.HasLipschitzGrad Lf f gradf)
    (hg_smooth : TauCeti.HasLipschitzGrad Lg g gradg) {Bstar : P →L[ℝ] U}
    (hB : ∀ u p, ⟪B u, p⟫_ℝ = ⟪u, Bstar p⟫_ℝ) {uStar : U} {pStar : P}
    (hkkt : IsSaddleKKT gradf gradg B Bstar uStar pStar) {u v : ℕ → U} {p q : ℕ → P}
    (hsteps : ∀ j : ℕ, IsAORHBSaddleStep μf μg α gradf gradg B Bstar u v p q j) :
    ∃ C₀ : ℝ, 0 ≤ C₀ ∧
      C₀ = α⁻¹ * saddleModifiedLyapunov μf μg α f g gradf gradg B uStar pStar
        (u 0) (v 0) (p 0) (q 0) ∧
      ∀ k : ℕ, bregmanDivergence f (u (k + 1)) uStar + bregmanDivergence g (p (k + 1)) pStar +
          (μf / 2) * ‖v (k + 1) - uStar‖ ^ 2 + (μg / 2) * ‖q (k + 1) - pStar‖ ^ 2 ≤
        C₀ * (1 / (1 + α / 2)) ^ k := by
  have hbd0 := saddleModifiedLyapunov_bounds hμf hLf hμg hLg hβ hα0.le hαF hαB hf hg hf_smooth
    hg_smooth uStar pStar (u 0) (v 0) (p 0) (q 0)
  refine ⟨α⁻¹ * saddleModifiedLyapunov μf μg α f g gradf gradg B uStar pStar
    (u 0) (v 0) (p 0) (q 0), mul_nonneg (inv_nonneg.mpr hα0.le) (hbd0.1.trans hbd0.2.1), rfl,
    fun k ↦ ?_⟩
  have hdec := (saddle_aorhb_decay hμf hLf hμg hLg hβ hα0 hαF hαB hf hg hf_smooth hg_smooth
    hB hkkt hsteps k).2
  rw [saddleLyapunov_def] at hdec; exact hdec.trans_eq (by ring)

/-- Global accelerated linear convergence rate of `AOR-HB-saddle` with optimal step size
`α = sSup ((aorhbSaddleStepBound μf Lf μg Lg ‖B‖) '' Ioo 0 1)` when `B ≠ 0`. -/
theorem thm_convergence_rate_of_aorhb_saddle {μf Lf μg Lg : ℝ} (hμf : 0 < μf) (hLf : 0 < Lf)
    (hμg : 0 < μg) (hLg : 0 < Lg) {f : U → ℝ} {g : P → ℝ} {gradf : U → U} {gradg : P → P}
    (hf : StrongConvexOn univ μf f) (hg : StrongConvexOn univ μg g)
    (hf_smooth : TauCeti.HasLipschitzGrad Lf f gradf)
    (hg_smooth : TauCeti.HasLipschitzGrad Lg g gradg) {B : U →L[ℝ] P} {Bstar : P →L[ℝ] U}
    (hBne : B ≠ 0) (hB : ∀ u p, ⟪B u, p⟫_ℝ = ⟪u, Bstar p⟫_ℝ) {uStar : U} {pStar : P}
    (hkkt : IsSaddleKKT gradf gradg B Bstar uStar pStar) {u v : ℕ → U} {p q : ℕ → P}
    (hsteps : ∀ j : ℕ, IsAORHBSaddleStep μf μg
      (sSup ((aorhbSaddleStepBound μf Lf μg Lg ‖B‖) '' Ioo (0 : ℝ) 1))
      gradf gradg B Bstar u v p q j) :
    let α := sSup ((aorhbSaddleStepBound μf Lf μg Lg ‖B‖) '' Ioo (0 : ℝ) 1)
    ∃ C₀ : ℝ, 0 ≤ C₀ ∧
      C₀ = α⁻¹ * saddleModifiedLyapunov μf μg α f g gradf gradg B uStar pStar
        (u 0) (v 0) (p 0) (q 0) ∧
      ∀ k : ℕ, bregmanDivergence f (u (k + 1)) uStar + bregmanDivergence g (p (k + 1)) pStar +
          (μf / 2) * ‖v (k + 1) - uStar‖ ^ 2 + (μg / 2) * ‖q (k + 1) - pStar‖ ^ 2 ≤
        C₀ * (1 / (1 + α / 2)) ^ k := by
  have hB_pos : 0 < ‖B‖ := norm_pos_iff.mpr hBne
  have hsSup := sSup_aorhbSaddleStepBound_eq_optAlpha hμf hLf hμg hLg hB_pos
  obtain ⟨βStar, hβStar, hbal, hopt⟩ :=
    exists_mem_Ioo_aorhbSaddleStepBound_eq_optAlpha hμf hLf hμg hLg hB_pos
  have hα0 := (aorhbSaddleOptAlpha_bounds hμf hLf hμg hLg hB_pos).1
  have hαF : aorhbSaddleOptAlpha μf Lf μg Lg ‖B‖ ≤
      Real.sqrt βStar * min (Real.sqrt (μf / Lf)) (Real.sqrt (μg / Lg)) := by
    rw [← hopt, aorhbSaddleStepBound_def, ← hbal, min_self]
  have hαB : aorhbSaddleOptAlpha μf Lf μg Lg ‖B‖ * ‖B‖ ≤ (1 - βStar) * Real.sqrt (μf * μg) := by
    rw [show aorhbSaddleOptAlpha μf Lf μg Lg ‖B‖ = (1 - βStar) * (Real.sqrt (μf * μg) / ‖B‖) by
      rw [← hopt, aorhbSaddleStepBound_def, hbal, min_self]]
    exact le_of_eq (by field_simp [hB_pos.ne'])
  rw [hsSup] at hsteps ⊢
  exact thm_convergence_rate_of_aorhb_saddle_with_step hμf hLf hμg hLg hβStar hα0 hαF hαB hf hg
    hf_smooth hg_smooth hB hkkt hsteps

/-- Global accelerated linear convergence of `AOR-HB-saddle` with closed-form optimal step size
`aorhbSaddleOptAlpha` when `B ≠ 0`. -/
theorem thm_convergence_rate_of_aorhb_saddle_optAlpha {μf Lf μg Lg : ℝ} (hμf : 0 < μf)
    (hLf : 0 < Lf) (hμg : 0 < μg) (hLg : 0 < Lg) {f : U → ℝ} {g : P → ℝ}
    {gradf : U → U} {gradg : P → P} (hf : StrongConvexOn univ μf f)
    (hg : StrongConvexOn univ μg g) (hf_smooth : TauCeti.HasLipschitzGrad Lf f gradf)
    (hg_smooth : TauCeti.HasLipschitzGrad Lg g gradg) {B : U →L[ℝ] P} {Bstar : P →L[ℝ] U}
    (hBne : B ≠ 0) (hB : ∀ u p, ⟪B u, p⟫_ℝ = ⟪u, Bstar p⟫_ℝ) {uStar : U} {pStar : P}
    (hkkt : IsSaddleKKT gradf gradg B Bstar uStar pStar) {u v : ℕ → U} {p q : ℕ → P}
    (hsteps : ∀ j : ℕ, IsAORHBSaddleStep μf μg (aorhbSaddleOptAlpha μf Lf μg Lg ‖B‖)
      gradf gradg B Bstar u v p q j) :
    ∃ C₀ : ℝ, 0 ≤ C₀ ∧
      C₀ = (aorhbSaddleOptAlpha μf Lf μg Lg ‖B‖)⁻¹ *
        saddleModifiedLyapunov μf μg (aorhbSaddleOptAlpha μf Lf μg Lg ‖B‖) f g gradf gradg B
          uStar pStar (u 0) (v 0) (p 0) (q 0) ∧
      ∀ k : ℕ, bregmanDivergence f (u (k + 1)) uStar + bregmanDivergence g (p (k + 1)) pStar +
          (μf / 2) * ‖v (k + 1) - uStar‖ ^ 2 + (μg / 2) * ‖q (k + 1) - pStar‖ ^ 2 ≤
        C₀ * (1 / (1 + aorhbSaddleOptAlpha μf Lf μg Lg ‖B‖ / 2)) ^ k := by
  have hsSup := sSup_aorhbSaddleStepBound_eq_optAlpha hμf hLf hμg hLg (norm_pos_iff.mpr hBne)
  simpa only [hsSup] using thm_convergence_rate_of_aorhb_saddle hμf hLf hμg hLg hf hg hf_smooth
    hg_smooth hBne hB hkkt (by simpa only [hsSup] using hsteps)

/-- Global Hilbert-space convergence of `AOR-HB-saddle`: existence and uniqueness of the
saddle point `(u*, p*)` together with accelerated linear convergence for `B ≠ 0`. -/
theorem thm_convergence_rate_of_aorhb_saddle_hilbert [CompleteSpace U] [CompleteSpace P]
    {μf Lf μg Lg : ℝ} (hμf : 0 < μf) (hLf : 0 < Lf) (hμg : 0 < μg) (hLg : 0 < Lg)
    {f : U → ℝ} {g : P → ℝ} {gradf : U → U} {gradg : P → P} (hf : StrongConvexOn univ μf f)
    (hg : StrongConvexOn univ μg g) (hf_smooth : TauCeti.HasLipschitzGrad Lf f gradf)
    (hg_smooth : TauCeti.HasLipschitzGrad Lg g gradg) {B : U →L[ℝ] P} {Bstar : P →L[ℝ] U}
    (hBne : B ≠ 0) (hB : ∀ u p, ⟪B u, p⟫_ℝ = ⟪u, Bstar p⟫_ℝ) {u v : ℕ → U} {p q : ℕ → P}
    (hsteps : ∀ j : ℕ, IsAORHBSaddleStep μf μg
      (sSup ((aorhbSaddleStepBound μf Lf μg Lg ‖B‖) '' Ioo (0 : ℝ) 1))
      gradf gradg B Bstar u v p q j) :
    let α := sSup ((aorhbSaddleStepBound μf Lf μg Lg ‖B‖) '' Ioo (0 : ℝ) 1)
    ∃! zStar : U × P,
      IsSaddlePointOn univ univ (saddleLagrangian f g B) zStar.1 zStar.2 ∧
      IsSaddleKKT gradf gradg B Bstar zStar.1 zStar.2 ∧
      ∃ C₀ : ℝ, 0 ≤ C₀ ∧
        C₀ = α⁻¹ * saddleModifiedLyapunov μf μg α f g gradf gradg B zStar.1 zStar.2
          (u 0) (v 0) (p 0) (q 0) ∧
        ∀ k : ℕ, bregmanDivergence f (u (k + 1)) zStar.1 +
            bregmanDivergence g (p (k + 1)) zStar.2 +
            (μf / 2) * ‖v (k + 1) - zStar.1‖ ^ 2 + (μg / 2) * ‖q (k + 1) - zStar.2‖ ^ 2 ≤
          C₀ * (1 / (1 + α / 2)) ^ k := by
  obtain ⟨zStar, hkkt, huniq⟩ := existsUnique_isSaddleKKT_of_strongConvexOn hμf hμg hf hg
    hf_smooth hg_smooth hB
  have hsad := (isSaddlePointOn_iff_isSaddleKKT (hf.convexOn (fun _ ↦ by positivity))
    (hg.convexOn (fun _ ↦ by positivity)) hB (hf_smooth.hasFDerivAt zStar.1)
    (hg_smooth.hasFDerivAt zStar.2)).mpr hkkt
  exact ⟨zStar, ⟨hsad, hkkt, thm_convergence_rate_of_aorhb_saddle hμf hLf hμg hLg hf hg hf_smooth
    hg_smooth hBne hB hkkt hsteps⟩, fun z hz ↦ huniq z hz.2.1⟩

/-- Global linear convergence of `AOR-HB-saddle` at the closed-form choice `β = 3 - 2√2`
(`aorhbSaddleSimpleAlpha`) when `B ≠ 0`. -/
theorem thm_convergence_rate_of_aorhb_saddle_simple_alpha {μf Lf μg Lg : ℝ} (hμf : 0 < μf)
    (hLf : 0 < Lf) (hμg : 0 < μg) (hLg : 0 < Lg) {f : U → ℝ} {g : P → ℝ}
    {gradf : U → U} {gradg : P → P} (hf : StrongConvexOn univ μf f)
    (hg : StrongConvexOn univ μg g) (hf_smooth : TauCeti.HasLipschitzGrad Lf f gradf)
    (hg_smooth : TauCeti.HasLipschitzGrad Lg g gradg) {B : U →L[ℝ] P} {Bstar : P →L[ℝ] U}
    (hBne : B ≠ 0) (hB : ∀ u p, ⟪B u, p⟫_ℝ = ⟪u, Bstar p⟫_ℝ) {uStar : U} {pStar : P}
    (hkkt : IsSaddleKKT gradf gradg B Bstar uStar pStar) {u v : ℕ → U} {p q : ℕ → P}
    (hsteps : ∀ j : ℕ, IsAORHBSaddleStep μf μg (aorhbSaddleSimpleAlpha μf Lf μg Lg ‖B‖)
      gradf gradg B Bstar u v p q j) :
    ∃ C₀ : ℝ, 0 ≤ C₀ ∧
      C₀ = (aorhbSaddleSimpleAlpha μf Lf μg Lg ‖B‖)⁻¹ *
        saddleModifiedLyapunov μf μg (aorhbSaddleSimpleAlpha μf Lf μg Lg ‖B‖) f g gradf gradg B
          uStar pStar (u 0) (v 0) (p 0) (q 0) ∧
      ∀ k : ℕ, bregmanDivergence f (u (k + 1)) uStar + bregmanDivergence g (p (k + 1)) pStar +
          (μf / 2) * ‖v (k + 1) - uStar‖ ^ 2 + (μg / 2) * ‖q (k + 1) - pStar‖ ^ 2 ≤
        C₀ * (1 / (1 + aorhbSaddleSimpleAlpha μf Lf μg Lg ‖B‖ / 2)) ^ k := by
  have hB_pos : 0 < ‖B‖ := norm_pos_iff.mpr hBne
  have hα0 := aorhbSaddleSimpleAlpha_pos hμf hLf hμg hLg hB_pos
  have hle := aorhbSaddleSimpleAlpha_le_stepBound (Lf := Lf) (Lg := Lg) (μf := μf) (μg := μg)
    (norm_nonneg B)
  rw [aorhbSaddleStepBound_def, sqrt_three_sub_two_sqrt_two] at hle
  have hαF : aorhbSaddleSimpleAlpha μf Lf μg Lg ‖B‖ ≤
      Real.sqrt (3 - 2 * Real.sqrt 2) * min (Real.sqrt (μf / Lf)) (Real.sqrt (μg / Lg)) := by
    rw [sqrt_three_sub_two_sqrt_two]; exact hle.trans (min_le_left _ _)
  have hαB : aorhbSaddleSimpleAlpha μf Lf μg Lg ‖B‖ * ‖B‖ ≤
      (1 - (3 - 2 * Real.sqrt 2)) * Real.sqrt (μf * μg) := by
    calc aorhbSaddleSimpleAlpha μf Lf μg Lg ‖B‖ * ‖B‖
        ≤ ((1 - (3 - 2 * Real.sqrt 2)) * (Real.sqrt (μf * μg) / ‖B‖)) * ‖B‖ :=
          mul_le_mul_of_nonneg_right (hle.trans (min_le_right _ _)) (norm_nonneg B)
      _ = (1 - (3 - 2 * Real.sqrt 2)) * Real.sqrt (μf * μg) := by field_simp [hB_pos.ne']
  exact thm_convergence_rate_of_aorhb_saddle_with_step hμf hLf hμg hLg
    three_sub_two_sqrt_two_mem_Ioo hα0 hαF hαB hf hg hf_smooth hg_smooth hB hkkt hsteps

/-- Uncoupled (`B = 0`) global linear convergence of `AOR-HB-saddle` up to step size
`α = min (√(μf / Lf)) (√(μg / Lg))`. -/
theorem thm_convergence_rate_of_aorhb_saddle_zero_coupling {μf Lf μg Lg α : ℝ} (hμf : 0 < μf)
    (hLf : 0 < Lf) (hμg : 0 < μg) (hLg : 0 < Lg) (hα0 : 0 < α)
    (hα : α ≤ min (Real.sqrt (μf / Lf)) (Real.sqrt (μg / Lg))) {f : U → ℝ} {g : P → ℝ}
    {gradf : U → U} {gradg : P → P} (hf : StrongConvexOn univ μf f)
    (hg : StrongConvexOn univ μg g) (hf_smooth : TauCeti.HasLipschitzGrad Lf f gradf)
    (hg_smooth : TauCeti.HasLipschitzGrad Lg g gradg) {Bstar : P →L[ℝ] U}
    (hB : ∀ u p, ⟪(0 : U →L[ℝ] P) u, p⟫_ℝ = ⟪u, Bstar p⟫_ℝ) {uStar : U} {pStar : P}
    (hkkt : IsSaddleKKT gradf gradg (0 : U →L[ℝ] P) Bstar uStar pStar)
    {u v : ℕ → U} {p q : ℕ → P}
    (hsteps : ∀ j : ℕ, IsAORHBSaddleStep μf μg α gradf gradg (0 : U →L[ℝ] P) Bstar u v p q j) :
    ∃ C₀ : ℝ, 0 ≤ C₀ ∧
      C₀ = α⁻¹ * saddleModifiedLyapunov μf μg α f g gradf gradg (0 : U →L[ℝ] P) uStar pStar
        (u 0) (v 0) (p 0) (q 0) ∧
      ∀ k : ℕ, bregmanDivergence f (u (k + 1)) uStar + bregmanDivergence g (p (k + 1)) pStar +
          (μf / 2) * ‖v (k + 1) - uStar‖ ^ 2 + (μg / 2) * ‖q (k + 1) - pStar‖ ^ 2 ≤
        C₀ * (1 / (1 + α / 2)) ^ k := by
  have hbd0 := saddleModifiedLyapunov_bounds_zero_coupling hμf hLf hμg hLg hα0.le hα hf hg
    hf_smooth hg_smooth uStar pStar (u 0) (v 0) (p 0) (q 0)
  refine ⟨α⁻¹ * saddleModifiedLyapunov μf μg α f g gradf gradg (0 : U →L[ℝ] P) uStar pStar
    (u 0) (v 0) (p 0) (q 0), mul_nonneg (inv_nonneg.mpr hα0.le) (hbd0.1.trans hbd0.2.1), rfl,
    fun k ↦ ?_⟩
  have hrate := (decay_of_one_step_bridge hα0
    (fun m ↦ saddleLyapunov μf μg f g uStar pStar (u m) (v m) (p m) (q m))
    (fun m ↦ saddleModifiedLyapunov μf μg α f g gradf gradg (0 : U →L[ℝ] P) uStar pStar
      (u m) (v m) (p m) (q m))
    (fun m ↦ by
      have h := saddleModifiedLyapunov_bounds_zero_coupling hμf hLf hμg hLg hα0.le hα hf hg
        hf_smooth hg_smooth uStar pStar (u m) (v m) (p m) (q m)
      exact h.1.trans h.2.1)
    (fun m ↦ by
      have hgrad := saddleLyapunovBregman_grad_cross_le_one hμf hLf hμg hLg hα0.le hf hg
        hf_smooth hg_smooth (u m) (v m) (u (m + 1)) (v (m + 1)) (p m) (q m) (p (m + 1))
        (q (m + 1))
      have hD_nn := saddleLyapunovBregman_nonneg hμf.le hμg.le hf hg
        (hf_smooth.hasFDerivAt (u (m + 1))) (hg_smooth.hasFDerivAt (p (m + 1)))
        (u m) (v m) (v (m + 1)) (p m) (q m) (q (m + 1))
      have hlo := (abs_le.mp hgrad).1
      have h1r := sub_nonneg.mpr ((div_le_one (rF_pos hμf hLf hμg hLg)).mpr hα)
      have hrem : 0 ≤ saddleLyapunovBregman μf μg f g
          (u m) (v m) (p m) (q m) (u (m + 1)) (v (m + 1)) (p (m + 1)) (q (m + 1)) +
          α * (⟪v (m + 1) - v m, gradf (u (m + 1)) - gradf (u m)⟫_ℝ +
            ⟪q (m + 1) - q m, gradg (p (m + 1)) - gradg (p m)⟫_ℝ) -
          α * ⟪(0 : U →L[ℝ] P) (v (m + 1) - v m), q (m + 1) - q m⟫_ℝ := by
        simp only [zero_apply, inner_zero_left, mul_zero, sub_zero]
        nlinarith [mul_nonneg h1r hD_nn]
      exact one_step_decay_of_bounds hμf hμg hα0 hf hg hB (hf_smooth.hasFDerivAt uStar)
        (hg_smooth.hasFDerivAt pStar) hkkt (hf_smooth.hasFDerivAt (u (m + 1)))
        (hg_smooth.hasFDerivAt (p (m + 1))) (hsteps m) hrem
        (saddleModifiedLyapunov_bounds_zero_coupling hμf hLf hμg hLg hα0.le hα hf hg hf_smooth
          hg_smooth uStar pStar (u (m + 1)) (v (m + 1)) (p (m + 1)) (q (m + 1))).2.2) k).2
  rw [saddleLyapunov_def] at hrate; exact hrate.trans_eq (by ring)

end SaddleConvergenceTheorem

end Papers.arxiv_2406_09772
