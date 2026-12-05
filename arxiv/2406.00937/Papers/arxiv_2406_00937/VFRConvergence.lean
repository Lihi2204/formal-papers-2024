module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Quoc Tran-Dinh, "Stochastic
   Variance-Reduced Forward-Reflected-Backward Splitting Methods for Nonmonotone Generalized
   Equations", arXiv:2406.00937, https://arxiv.org/abs/2406.00937. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2406_00937.Defs
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Convergence and Oracle Complexity of VFR for Nonlinear Equations

This module formalizes Section 3 and Supplementary Document C (`apdx:sec:VROG4NE`) of Quoc
Tran-Dinh (ICML 2025, `arXiv:2406.00937`):
- Lyapunov functions `vfrL` ($\mathcal{L}_k$) and `vfrE` ($\mathcal{E}_k$) (`eq:VROG4NE_Lfuncs`);
- Key descent estimate `lemma_C1_vfr_key_estimate` (Lemma C.1 / `le:VROG4NE_key_estimate1`);
- General convergence rate `theorem_3_1_vfr_convergence` (Theorem 3.1 / `th:VROG4NE_convergence`);
- VFR with SVRG complexity (`corollary_C2_vfr_svrg_general`, `corollary_3_2_vfr_svrg`);
- VFR with SAGA complexity (`corollary_C3_vfr_saga_general`, `corollary_3_3_vfr_saga_repaired`).

All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2406_00937

open Finset MeasureTheory MonotoneOperator ProbabilityTheory Set
open scoped InnerProductSpace MeasureTheory ProbabilityTheory

/-! ### Section C.1: Lyapunov Functions (`eq:VROG4NE_Lfuncs`) -/

section LyapunovFunctions

variable {Ω H : Type*}

/-- Primary Lyapunov function $\mathcal{L}_k := \|x^k + \gamma\eta G x^{k-1} - x^\star\|^2 +
\mu \|x^k - x^{k-1}\|^2$ (`eq:VROG4NE_Lfuncs`). -/
noncomputable def vfrL [NormedAddCommGroup H] [Module ℝ H] (G : H → H) (xStar : H)
    (γ η μp : ℝ) (x : ℕ → Ω → H) (k : ℕ) (ω : Ω) : ℝ :=
  ‖x k ω + (γ * η) • G (seqPrev x k ω) - xStar‖ ^ 2 + μp * ‖x k ω - seqPrev x k ω‖ ^ 2

/-- Definitional expansion of `vfrL`. -/
theorem vfrL_def [NormedAddCommGroup H] [Module ℝ H] (G : H → H) (xStar : H)
    (γ η μp : ℝ) (x : ℕ → Ω → H) :
    vfrL G xStar γ η μp x = fun k ω ↦
      ‖x k ω + (γ * η) • G (seqPrev x k ω) - xStar‖ ^ 2 + μp * ‖x k ω - seqPrev x k ω‖ ^ 2 := by
  rfl

/-- Pointwise evaluation of `vfrL`. -/
@[simp]
theorem vfrL_apply [NormedAddCommGroup H] [Module ℝ H] (G : H → H) (xStar : H)
    (γ η μp : ℝ) (x : ℕ → Ω → H) (k : ℕ) (ω : Ω) :
    vfrL G xStar γ η μp x k ω =
      ‖x k ω + (γ * η) • G (seqPrev x k ω) - xStar‖ ^ 2 + μp * ‖x k ω - seqPrev x k ω‖ ^ 2 := by
  rfl

/-- Augmented Lyapunov function
$\mathcal{E}_k := \mathcal{L}_k + \frac{\eta^2(1+\mu)(1-\rho)}{\rho}\Delta_{k-1} +
\frac{L^2\eta^2\hat{C}(1+\mu)}{\rho}\|x^{k-1} - x^{k-2}\|^2$ (`eq:VROG4NE_Lfuncs`). -/
noncomputable def vfrE [NormedAddCommGroup H] [Module ℝ H] (G : H → H) (xStar : H)
    (γ η L μp ρ Chat : ℝ) (x : ℕ → Ω → H) (Δ : ℕ → ℝ) (k : ℕ) (ω : Ω) : ℝ :=
  vfrL G xStar γ η μp x k ω +
    (η ^ 2 * (1 + μp) * (1 - ρ) / ρ) * realSeqPrev Δ k +
    (L ^ 2 * η ^ 2 * Chat * (1 + μp) / ρ) * ‖seqPrev x k ω - seqPrev (seqPrev x) k ω‖ ^ 2

/-- Definitional expansion of `vfrE`. -/
theorem vfrE_def [NormedAddCommGroup H] [Module ℝ H] (G : H → H) (xStar : H)
    (γ η L μp ρ Chat : ℝ) (x : ℕ → Ω → H) (Δ : ℕ → ℝ) :
    vfrE G xStar γ η L μp ρ Chat x Δ = fun k ω ↦
      vfrL G xStar γ η μp x k ω +
        (η ^ 2 * (1 + μp) * (1 - ρ) / ρ) * realSeqPrev Δ k +
        (L ^ 2 * η ^ 2 * Chat * (1 + μp) / ρ) *
          ‖seqPrev x k ω - seqPrev (seqPrev x) k ω‖ ^ 2 := by rfl

/-- Pointwise evaluation of `vfrE`. -/
@[simp]
theorem vfrE_apply [NormedAddCommGroup H] [Module ℝ H] (G : H → H) (xStar : H)
    (γ η L μp ρ Chat : ℝ) (x : ℕ → Ω → H) (Δ : ℕ → ℝ) (k : ℕ) (ω : Ω) :
    vfrE G xStar γ η L μp ρ Chat x Δ k ω =
      vfrL G xStar γ η μp x k ω +
        (η ^ 2 * (1 + μp) * (1 - ρ) / ρ) * realSeqPrev Δ k +
        (L ^ 2 * η ^ 2 * Chat * (1 + μp) / ρ) *
          ‖seqPrev x k ω - seqPrev (seqPrev x) k ω‖ ^ 2 := by rfl

/-- Nonnegativity of `vfrL` when $\mu \ge 0$. -/
theorem vfrL_nonneg [NormedAddCommGroup H] [Module ℝ H] (G : H → H) (xStar : H)
    (γ η : ℝ) {μp : ℝ} (hμ : 0 ≤ μp) (x : ℕ → Ω → H) (k : ℕ) (ω : Ω) :
    0 ≤ vfrL G xStar γ η μp x k ω := by
  rw [vfrL_apply]; positivity

/-- Nonnegativity of `vfrE` when $\mu \ge 0$, $\rho \in (0, 1]$, $\hat{C} \ge 0$, and
$\Delta_k \ge 0$ for all $k$. -/
theorem vfrE_nonneg [NormedAddCommGroup H] [Module ℝ H] (G : H → H) (xStar : H)
    (γ η L : ℝ) {μp ρ Chat : ℝ} (hμ : 0 ≤ μp) (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1)
    (hChat : 0 ≤ Chat) (x : ℕ → Ω → H) {Δ : ℕ → ℝ} (hΔ : ∀ k, 0 ≤ Δ k) (k : ℕ) (ω : Ω) :
    0 ≤ vfrE G xStar γ η L μp ρ Chat x Δ k ω := by
  rw [vfrE_apply]
  have hL : 0 ≤ vfrL G xStar γ η μp x k ω := vfrL_nonneg G xStar γ η hμ x k ω
  have h1ρ : 0 ≤ 1 - ρ := sub_nonneg.mpr hρ1
  have h1μ : 0 ≤ 1 + μp := by linarith
  have hΔp : 0 ≤ realSeqPrev Δ k := by
    cases k with
    | zero => simp
    | succ m => rw [realSeqPrev_succ]; exact hΔ m
  positivity

end LyapunovFunctions

/-! ### Private Measurability and $L^2$ Helpers -/

section PrivateHelpers

variable {Ω H : Type*}

private theorem isAveragedLipschitz_component_norm_le [NormedAddCommGroup H] {n : ℕ}
    {G : Fin n → H → H} {L : ℝ} (hG : IsAveragedLipschitz G L) (i : Fin n) (x y : H) :
    ‖G i x - G i y‖ ≤ Real.sqrt n * L * ‖x - y‖ := by
  have hG' := isAveragedLipschitz_iff.mp hG
  have hle := hG'.2 x y
  have hsingle : ‖G i x - G i y‖ ^ 2 ≤ ∑ j : Fin n, ‖G j x - G j y‖ ^ 2 :=
    Finset.single_le_sum (fun j _ ↦ sq_nonneg ‖G j x - G j y‖) (Finset.mem_univ i)
  have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  have hsq : ‖G i x - G i y‖ ^ 2 ≤ (Real.sqrt n * L * ‖x - y‖) ^ 2 := by
    by_cases hn : n = 0
    · exact absurd i.isLt (by omega)
    · have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
      have hmul := mul_le_mul_of_nonneg_left hle hn_pos.le
      rw [← mul_assoc, mul_inv_cancel₀ hn_pos.ne', one_mul] at hmul
      calc ‖G i x - G i y‖ ^ 2
          ≤ (n : ℝ) * (L ^ 2 * ‖x - y‖ ^ 2) := hsingle.trans hmul
        _ = (Real.sqrt n * L * ‖x - y‖) ^ 2 := by
            rw [mul_pow, mul_pow, Real.sq_sqrt hn0]
            ring
  have hrhs : 0 ≤ Real.sqrt n * L * ‖x - y‖ := mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) hG'.1)
    (norm_nonneg _)
  nlinarith [norm_nonneg (G i x - G i y)]

private theorem isAveragedLipschitz_component_continuous [NormedAddCommGroup H] {n : ℕ}
    {G : Fin n → H → H} {L : ℝ} (hG : IsAveragedLipschitz G L) (i : Fin n) :
    Continuous (G i) := by
  have hL0 : 0 ≤ L := (isAveragedLipschitz_iff.mp hG).1
  have hlip : LipschitzWith ⟨Real.sqrt n * L, mul_nonneg (Real.sqrt_nonneg _) hL0⟩ (G i) := by
    refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    simp only [dist_eq_norm]
    exact isAveragedLipschitz_component_norm_le hG i x y
  exact hlip.continuous

private theorem isAveragedLipschitz_finiteSumOp_continuous [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {n : ℕ} (hn : 0 < n) {G : Fin n → H → H} {L : ℝ}
    (hG : IsAveragedLipschitz G L) :
    Continuous (finiteSumOp G) := by
  have hL0 : 0 ≤ L := (isAveragedLipschitz_iff.mp hG).1
  have hlip : LipschitzWith ⟨L, hL0⟩ (finiteSumOp G) := by
    refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    simp only [dist_eq_norm]
    exact hG.norm_finiteSumOp_sub_le hn x y
  exact hlip.continuous

private theorem memLp_of_lipschitz_comp {mΩ : MeasurableSpace Ω} [NormedAddCommGroup H]
    {μ : Measure Ω} [IsFiniteMeasure μ] {f : H → H} {C : ℝ}
    (hf : ∀ x y, ‖f x - f y‖ ≤ C * ‖x - y‖) (hcont : Continuous f)
    {X : Ω → H} (hX : MemLp X 2 μ) :
    MemLp (fun ω ↦ f (X ω)) 2 μ := by
  have hsm : AEStronglyMeasurable (fun ω ↦ f (X ω)) μ :=
    hcont.comp_aestronglyMeasurable hX.aestronglyMeasurable
  have hbound : MemLp (fun ω ↦ C * ‖X ω‖ + ‖f 0‖) 2 μ :=
    (hX.norm.const_mul C).add (memLp_const ‖f 0‖)
  refine hbound.mono' hsm (Filter.Eventually.of_forall fun ω ↦ ?_)
  have h1 : ‖f (X ω)‖ ≤ ‖f (X ω) - f 0‖ + ‖f 0‖ := norm_le_norm_sub_add _ _
  have h2 : ‖f (X ω) - f 0‖ ≤ C * ‖X ω‖ := by simpa using hf (X ω) 0
  linarith

private theorem stronglyMeasurable_seqPrev {mΩ : MeasurableSpace Ω} [TopologicalSpace H]
    {ℱ : Filtration ℕ mΩ} {x : ℕ → Ω → H} (hx : ∀ k, StronglyMeasurable[ℱ k] (x k)) (k : ℕ) :
    StronglyMeasurable[ℱ k] (seqPrev x k) := by
  have h : seqPrev x k = x (k - 1) := funext fun ω ↦ by rw [seqPrev_def]
  rw [h]
  cases k with
  | zero => exact hx 0
  | succ m => exact (hx m).mono (ℱ.mono (Nat.le_succ m))

private theorem memLp_seqPrev {mΩ : MeasurableSpace Ω} [SeminormedAddCommGroup H]
    {μ : Measure Ω} {x : ℕ → Ω → H} (hx : ∀ k, MemLp (x k) 2 μ) (k : ℕ) :
    MemLp (seqPrev x k) 2 μ := by
  have h : seqPrev x k = x (k - 1) := funext fun ω ↦ by rw [seqPrev_def]
  rw [h]
  exact hx (k - 1)

private theorem integral_vfrL_sub_eq [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℕ mΩ} {n : ℕ} (hn : 0 < n) {G : Fin n → H → H} {L : ℝ}
    (hG : IsAveragedLipschitz G L) (xStar : H) {γ η : ℝ} (μp : ℝ)
    {x Stilde : ℕ → Ω → H} {ρ C Chat : ℝ} {Δ : ℕ → ℝ}
    (hVFR : IsVFRTrajectory (finiteSumOp G) γ η x Stilde)
    (hVR : IsUnbiasedVREstimator G γ ℱ μ x Stilde ρ C Chat Δ)
    (hx_sm : ∀ k, StronglyMeasurable[ℱ k] (x k))
    (hx_L2 : ∀ k, MemLp (x k) 2 μ) (k : ℕ) :
    (∫ ω, vfrL (finiteSumOp G) xStar γ η μp x k ω ∂μ) -
      (∫ ω, vfrL (finiteSumOp G) xStar γ η μp x (k + 1) ω ∂μ) =
      2 * (1 - γ) * η * (∫ ω, ⟪finiteSumOp G (x k ω), x k ω - xStar⟫_ℝ ∂μ) +
      η ^ 2 * γ * (1 - γ) * (1 + μp) * (∫ ω, ‖finiteSumOp G (seqPrev x k ω)‖ ^ 2 ∂μ) +
      η ^ 2 * (1 - γ) * (2 * γ - 1 - μp) * (∫ ω, ‖finiteSumOp G (x k ω)‖ ^ 2 ∂μ) +
      μp * (∫ ω, ‖x k ω - seqPrev x k ω‖ ^ 2 ∂μ) -
      γ * η ^ 2 * (1 + μp - γ) *
        (∫ ω, ‖finiteSumOp G (x k ω) - finiteSumOp G (seqPrev x k ω)‖ ^ 2 ∂μ) -
      η ^ 2 * (1 + μp) *
        (∫ ω, ‖Stilde k ω - frq (finiteSumOp G) γ x k ω‖ ^ 2 ∂μ) := by
  let F := finiteSumOp G
  have hF_cont : Continuous F := isAveragedLipschitz_finiteSumOp_continuous hn hG
  have hF_L2 : ∀ j, MemLp (fun ω ↦ F (x j ω)) 2 μ := fun j ↦
    memLp_of_lipschitz_comp (hG.norm_finiteSumOp_sub_le hn) hF_cont (hx_L2 j)
  have hF_prev_L2 : MemLp (fun ω ↦ F (seqPrev x k ω)) 2 μ := by
    have h : (fun ω ↦ F (seqPrev x k ω)) = fun ω ↦ F (x (k - 1) ω) :=
      funext fun ω ↦ by rw [seqPrev_def]
    rw [h]; exact hF_L2 (k - 1)
  have hF_sm : StronglyMeasurable[ℱ k] (fun ω ↦ F (x k ω)) :=
    hF_cont.comp_stronglyMeasurable (hx_sm k)
  have hF_prev_sm : StronglyMeasurable[ℱ k] (fun ω ↦ F (seqPrev x k ω)) :=
    hF_cont.comp_stronglyMeasurable (stronglyMeasurable_seqPrev hx_sm k)
  let e : Ω → H := fun ω ↦ Stilde k ω - frq F γ x k ω
  let S : Ω → H := fun ω ↦ frq F γ x k ω
  have hS_eq : S = fun ω ↦ F (x k ω) - γ • F (seqPrev x k ω) :=
    funext fun ω ↦ frq_apply F γ x k ω
  have hS_sm : StronglyMeasurable[ℱ k] S := by
    rw [hS_eq]; exact hF_sm.sub (hF_prev_sm.const_smul γ)
  have hS_L2 : MemLp S 2 μ := by
    rw [hS_eq]; exact (hF_L2 k).sub (hF_prev_L2.const_smul γ)
  have he_L2 : MemLp e 2 μ := hVR.hErr_L2 k
  have he_zero : μ[e | ℱ k] =ᵐ[μ] 0 := hVR.hunbiased k
  have hSt_eq : ∀ ω, Stilde k ω = S ω + e ω := fun ω ↦ by simp [S, e]
  have hxk_sub_sm : StronglyMeasurable[ℱ k] (fun ω ↦ x k ω - xStar) :=
    (hx_sm k).sub stronglyMeasurable_const
  have hxk_sub_L2 : MemLp (fun ω ↦ x k ω - xStar) 2 μ := (hx_L2 k).sub (memLp_const xStar)
  have hdiff_L2 : MemLp (fun ω ↦ x k ω - seqPrev x k ω) 2 μ :=
    (hx_L2 k).sub (memLp_seqPrev hx_L2 k)
  have hFdiff_L2 : MemLp (fun ω ↦ F (x k ω) - F (seqPrev x k ω)) 2 μ :=
    (hF_L2 k).sub hF_prev_L2
  -- Integrability of L_k and L_{k+1}
  have hLk_int : Integrable (fun ω ↦ vfrL F xStar γ η μp x k ω) μ := by
    simp only [vfrL_apply]
    have h1 : MemLp (fun ω ↦ x k ω + (γ * η) • F (seqPrev x k ω) - xStar) 2 μ :=
      ((hx_L2 k).add (hF_prev_L2.const_smul (γ * η))).sub (memLp_const xStar)
    exact h1.norm.integrable_sq.add (hdiff_L2.norm.integrable_sq.const_mul μp)
  have hLk1_int : Integrable (fun ω ↦ vfrL F xStar γ η μp x (k + 1) ω) μ := by
    simp only [vfrL_apply, seqPrev_succ]
    have h1 : MemLp (fun ω ↦ x (k + 1) ω + (γ * η) • F (x k ω) - xStar) 2 μ :=
      ((hx_L2 (k + 1)).add ((hF_L2 k).const_smul (γ * η))).sub (memLp_const xStar)
    have h2 : MemLp (fun ω ↦ x (k + 1) ω - x k ω) 2 μ := (hx_L2 (k + 1)).sub (hx_L2 k)
    exact h1.norm.integrable_sq.add (h2.norm.integrable_sq.const_mul μp)
  have hpw : ∀ ω, vfrL F xStar γ η μp x k ω - vfrL F xStar γ η μp x (k + 1) ω =
      2 * (1 - γ) * η * ⟪F (x k ω), x k ω - xStar⟫_ℝ + 2 * η * ⟪e ω, x k ω - xStar⟫_ℝ +
      2 * γ * η ^ 2 * ⟪e ω, F (x k ω)⟫_ℝ + 2 * γ * (1 - γ) * η ^ 2 * ‖F (x k ω)‖ ^ 2 +
      γ ^ 2 * η ^ 2 * ‖F (x k ω) - F (seqPrev x k ω)‖ ^ 2 +
      μp * ‖x k ω - seqPrev x k ω‖ ^ 2 - η ^ 2 * (1 + μp) * ‖S ω + e ω‖ ^ 2 := by
    intro ω
    have hstep : x (k + 1) ω = x k ω - η • Stilde k ω := (isVFRTrajectory_iff.mp hVFR).2 k ω
    have h1 : x (k + 1) ω + (γ * η) • F (x k ω) - xStar =
        (x k ω - xStar) + ((γ * η) • F (x k ω) - η • Stilde k ω) := by rw [hstep]; abel
    have h2 : x k ω + (γ * η) • F (seqPrev x k ω) - xStar =
        (x k ω - xStar) + (γ * η) • F (seqPrev x k ω) := by abel
    have h3 : x (k + 1) ω - x k ω = -(η • Stilde k ω) := by rw [hstep]; abel
    have hn1 : ‖x (k + 1) ω + (γ * η) • F (x k ω) - xStar‖ ^ 2 =
        ‖x k ω - xStar‖ ^ 2 + 2 * γ * η * ⟪F (x k ω), x k ω - xStar⟫_ℝ -
        2 * η * ⟪Stilde k ω, x k ω - xStar⟫_ℝ + γ ^ 2 * η ^ 2 * ‖F (x k ω)‖ ^ 2 -
        2 * γ * η ^ 2 * ⟪F (x k ω), Stilde k ω⟫_ℝ + η ^ 2 * ‖Stilde k ω‖ ^ 2 := by
      rw [h1, norm_add_sq_real, norm_sub_sq_real ((γ * η) • F (x k ω)) (η • Stilde k ω),
        inner_sub_right, inner_smul_right, inner_smul_right, inner_smul_left, inner_smul_right,
        norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, mul_pow, sq_abs,
        sq_abs, real_inner_comm (x k ω - xStar) (F (x k ω)),
        real_inner_comm (x k ω - xStar) (Stilde k ω)]
      simp only [conj_trivial]; ring
    have hn2 : ‖x k ω + (γ * η) • F (seqPrev x k ω) - xStar‖ ^ 2 =
        ‖x k ω - xStar‖ ^ 2 + 2 * γ * η * ⟪F (seqPrev x k ω), x k ω - xStar⟫_ℝ +
        γ ^ 2 * η ^ 2 * ‖F (seqPrev x k ω)‖ ^ 2 := by
      rw [h2, norm_add_sq_real, inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
        real_inner_comm (x k ω - xStar) (F (seqPrev x k ω))]; ring
    have hn3 : ‖x (k + 1) ω - x k ω‖ ^ 2 = η ^ 2 * ‖Stilde k ω‖ ^ 2 := by
      rw [h3, norm_neg, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    have hSt_x : ⟪Stilde k ω, x k ω - xStar⟫_ℝ = ⟪F (x k ω), x k ω - xStar⟫_ℝ -
        γ * ⟪F (seqPrev x k ω), x k ω - xStar⟫_ℝ + ⟪e ω, x k ω - xStar⟫_ℝ := by
      rw [hSt_eq ω, inner_add_left]
      simp only [S, frq_apply, inner_sub_left, inner_smul_left, conj_trivial]
    have hF_St : ⟪F (x k ω), Stilde k ω⟫_ℝ = ‖F (x k ω)‖ ^ 2 -
        γ * ⟪F (x k ω), F (seqPrev x k ω)⟫_ℝ + ⟪e ω, F (x k ω)⟫_ℝ := by
      rw [hSt_eq ω, inner_add_right, real_inner_comm (F (x k ω)) (e ω)]
      simp only [S, frq_apply, inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq]
    simp only [vfrL_apply, seqPrev_succ]
    rw [hn1, hn2, hn3, hSt_x, hF_St, hSt_eq ω, norm_sub_sq_real (F (x k ω)) (F (seqPrev x k ω))]
    ring
  have hS_sq : ∀ ω, ‖S ω‖ ^ 2 = (1 - γ) * ‖F (x k ω)‖ ^ 2 -
      γ * (1 - γ) * ‖F (seqPrev x k ω)‖ ^ 2 + γ * ‖F (x k ω) - F (seqPrev x k ω)‖ ^ 2 := by
    intro ω
    have h1 : ‖S ω‖ ^ 2 = ‖F (x k ω)‖ ^ 2 - 2 * γ * ⟪F (x k ω), F (seqPrev x k ω)⟫_ℝ +
        γ ^ 2 * ‖F (seqPrev x k ω)‖ ^ 2 := by
      simp only [S, frq_apply]
      rw [norm_sub_sq_real, inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]; ring
    rw [h1, norm_sub_sq_real (F (x k ω)) (F (seqPrev x k ω))]; ring
  have hi_Fx : Integrable (fun ω ↦ ⟪F (x k ω), x k ω - xStar⟫_ℝ) μ :=
    memLp_one_iff_integrable.mp ((innerSL ℝ).memLp_of_bilin 1 (hF_L2 k) hxk_sub_L2)
  have hi_ex : Integrable (fun ω ↦ ⟪e ω, x k ω - xStar⟫_ℝ) μ :=
    memLp_one_iff_integrable.mp ((innerSL ℝ).memLp_of_bilin 1 he_L2 hxk_sub_L2)
  have hi_eF : Integrable (fun ω ↦ ⟪e ω, F (x k ω)⟫_ℝ) μ :=
    memLp_one_iff_integrable.mp ((innerSL ℝ).memLp_of_bilin 1 he_L2 (hF_L2 k))
  have hi_F2 := (hF_L2 k).norm.integrable_sq
  have hi_Fp2 := hF_prev_L2.norm.integrable_sq
  have hi_Fd2 := hFdiff_L2.norm.integrable_sq
  have hi_xd2 := hdiff_L2.norm.integrable_sq
  have hi_Se2 : Integrable (fun ω ↦ ‖S ω + e ω‖ ^ 2) μ := (hS_L2.add he_L2).norm.integrable_sq
  have hz_ex : ∫ ω, ⟪e ω, x k ω - xStar⟫_ℝ ∂μ = 0 :=
    integral_inner_eq_zero_of_condExp_zero (ℱ.le k) hxk_sub_sm hxk_sub_L2 he_L2 he_zero
  have hz_eF : ∫ ω, ⟪e ω, F (x k ω)⟫_ℝ ∂μ = 0 :=
    integral_inner_eq_zero_of_condExp_zero (ℱ.le k) hF_sm (hF_L2 k) he_L2 he_zero
  have hpyth : ∫ ω, ‖S ω + e ω‖ ^ 2 ∂μ = (∫ ω, ‖S ω‖ ^ 2 ∂μ) + ∫ ω, ‖e ω‖ ^ 2 ∂μ :=
    integral_norm_add_sq_of_condExp_zero (ℱ.le k) hS_sm hS_L2 he_L2 he_zero
  have hadd : ∀ {f g : Ω → ℝ}, Integrable f μ → Integrable g μ →
      Integrable (fun ω ↦ f ω + g ω) μ := fun hf hg ↦ hf.add hg
  have hsub : ∀ {f g : Ω → ℝ}, Integrable f μ → Integrable g μ →
      Integrable (fun ω ↦ f ω - g ω) μ := fun hf hg ↦ hf.sub hg
  have hint_S2 : ∫ ω, ‖S ω‖ ^ 2 ∂μ = (1 - γ) * (∫ ω, ‖F (x k ω)‖ ^ 2 ∂μ) -
      γ * (1 - γ) * (∫ ω, ‖F (seqPrev x k ω)‖ ^ 2 ∂μ) +
      γ * (∫ ω, ‖F (x k ω) - F (seqPrev x k ω)‖ ^ 2 ∂μ) := by
    simp_rw [hS_sq]
    rw [integral_add (hsub (hi_F2.const_mul _) (hi_Fp2.const_mul _)) (hi_Fd2.const_mul _),
      integral_sub (hi_F2.const_mul _) (hi_Fp2.const_mul _),
      integral_const_mul, integral_const_mul, integral_const_mul]
  rw [← integral_sub hLk_int hLk1_int]; simp_rw [hpw]
  have h1 := hi_Fx.const_mul (2 * (1 - γ) * η); have h2 := hi_ex.const_mul (2 * η)
  have h3 := hi_eF.const_mul (2 * γ * η ^ 2); have h4 := hi_F2.const_mul (2 * γ * (1 - γ) * η ^ 2)
  have h5 := hi_Fd2.const_mul (γ ^ 2 * η ^ 2); have h6 := hi_xd2.const_mul μp
  have h7 := hi_Se2.const_mul (η ^ 2 * (1 + μp))
  rw [integral_sub (hadd (hadd (hadd (hadd (hadd h1 h2) h3) h4) h5) h6) h7,
    integral_add (hadd (hadd (hadd (hadd h1 h2) h3) h4) h5) h6,
    integral_add (hadd (hadd (hadd h1 h2) h3) h4) h5,
    integral_add (hadd (hadd h1 h2) h3) h4, integral_add (hadd h1 h2) h3, integral_add h1 h2]
  simp only [integral_const_mul, hz_ex, hz_eF, hpyth, hint_S2]; ring

end PrivateHelpers

/-! ### Section C.2: Lemma C.1 (`le:VROG4NE_key_estimate1`) -/

section KeyEstimate

variable {Ω H : Type*}

/-- Lemma C.1 (`le:VROG4NE_key_estimate1`, `supp_docs.tex:365-507`): one-step Lyapunov descent
estimate for `(VFR)` under $L$-averaged Lipschitz continuity (Assumption 1.3), weak-Minty
condition (Assumption 1.4), and an unbiased variance-reduced estimator (Definition 2.1). -/
theorem lemma_C1_vfr_key_estimate [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℕ mΩ} {n : ℕ} (hn : 0 < n) {G : Fin n → H → H} {L : ℝ}
    (hG : IsAveragedLipschitz G L) {xStar : H} {κ : ℝ}
    (hWM : IsWeakMintyAt κ (ofFun (finiteSumOp G)) xStar)
    {γ η μp : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (hη : 0 ≤ η) (hμ : 0 < μp)
    {x Stilde : ℕ → Ω → H} {ρ C Chat : ℝ} {Δ : ℕ → ℝ}
    (hVFR : IsVFRTrajectory (finiteSumOp G) γ η x Stilde)
    (hVR : IsUnbiasedVREstimator G γ ℱ μ x Stilde ρ C Chat Δ)
    (hx_sm : ∀ k, StronglyMeasurable[ℱ k] (x k))
    (hx_L2 : ∀ k, MemLp (x k) 2 μ) (k : ℕ) :
    let M_μ := γ * (1 + μp - γ) / μp + (1 + μp) * (C + Chat) / (μp * ρ)
    (∫ ω, vfrE (finiteSumOp G) xStar γ η L μp ρ Chat x Δ k ω ∂μ) -
      (∫ ω, vfrE (finiteSumOp G) xStar γ η L μp ρ Chat x Δ (k + 1) ω ∂μ) ≥
      μp * (1 - M_μ * L ^ 2 * η ^ 2) * (∫ ω, ‖x k ω - seqPrev x k ω‖ ^ 2 ∂μ) +
      η * (1 - γ) * (η * (2 * γ - 1 - μp) - 2 * κ) *
        (∫ ω, ‖finiteSumOp G (x k ω)‖ ^ 2 ∂μ) +
      η ^ 2 * γ * (1 - γ) * (1 + μp) *
        (∫ ω, ‖finiteSumOp G (seqPrev x k ω)‖ ^ 2 ∂μ) := by
  intro M_μ
  let F := finiteSumOp G
  have hF_cont : Continuous F := isAveragedLipschitz_finiteSumOp_continuous hn hG
  have hF_L2 : ∀ j, MemLp (fun ω ↦ F (x j ω)) 2 μ := fun j ↦
    memLp_of_lipschitz_comp (hG.norm_finiteSumOp_sub_le hn) hF_cont (hx_L2 j)
  have hF_prev_L2 : ∀ j, MemLp (fun ω ↦ F (seqPrev x j ω)) 2 μ := fun j ↦ by
    simpa [seqPrev_def] using hF_L2 (j - 1)
  have hGi_L2 : ∀ j (i : Fin n), MemLp (fun ω ↦ G i (x j ω)) 2 μ := fun j i ↦
    memLp_of_lipschitz_comp (isAveragedLipschitz_component_norm_le hG i)
      (isAveragedLipschitz_component_continuous hG i) (hx_L2 j)
  have hGi_prev_L2 : ∀ j (i : Fin n), MemLp (fun ω ↦ G i (seqPrev x j ω)) 2 μ := fun j i ↦ by
    simpa [seqPrev_def] using hGi_L2 (j - 1) i
  have hxd_int : ∀ j, Integrable (fun ω ↦ ‖x j ω - seqPrev x j ω‖ ^ 2) μ := fun j ↦
    ((hx_L2 j).sub (memLp_seqPrev hx_L2 j)).norm.integrable_sq
  have hLk_int : ∀ j, Integrable (fun ω ↦ vfrL F xStar γ η μp x j ω) μ := fun j ↦ by
    simp only [vfrL_apply]
    exact (((hx_L2 j).add ((hF_prev_L2 j).const_smul (γ * η))).sub
      (memLp_const xStar)).norm.integrable_sq.add ((hxd_int j).const_mul μp)
  have hL_id := integral_vfrL_sub_eq hn hG xStar μp hVFR hVR hx_sm hx_L2 k
  have hWM_int : -κ * (∫ ω, ‖F (x k ω)‖ ^ 2 ∂μ) ≤ ∫ ω, ⟪F (x k ω), x k ω - xStar⟫_ℝ ∂μ := by
    rw [← integral_const_mul]
    exact integral_mono ((hF_L2 k).norm.integrable_sq.const_mul (-κ))
      (memLp_one_iff_integrable.mp
        ((innerSL ℝ).memLp_of_bilin 1 (hF_L2 k) ((hx_L2 k).sub (memLp_const xStar))))
      fun ω ↦ (isWeakMintyAt_iff.mp hWM) (by rfl)
  have hLip_int : ∫ ω, ‖F (x k ω) - F (seqPrev x k ω)‖ ^ 2 ∂μ ≤
      L ^ 2 * ∫ ω, ‖x k ω - seqPrev x k ω‖ ^ 2 ∂μ := by
    rw [← integral_const_mul]
    exact integral_mono ((hF_L2 k).sub (hF_prev_L2 k)).norm.integrable_sq
      ((hxd_int k).const_mul _) fun ω ↦ hG.norm_finiteSumOp_sub_sq_le hn (x k ω) (seqPrev x k ω)
  have hUk : avgSqIncrement G x μ k ≤ L ^ 2 * ∫ ω, ‖x k ω - seqPrev x k ω‖ ^ 2 ∂μ :=
    hG.avgSqIncrement_le (fun i ↦ ((hGi_L2 k i).sub (hGi_prev_L2 k i)).norm.integrable_sq)
      (hxd_int k)
  have hUk_prev : realSeqPrev (avgSqIncrement G x μ) k ≤
      L ^ 2 * ∫ ω, ‖seqPrev x k ω - seqPrev (seqPrev x) k ω‖ ^ 2 ∂μ := by
    cases k with
    | zero => simp [realSeqPrev_zero, seqPrev_zero]
    | succ m =>
      simp only [realSeqPrev_succ, seqPrev_succ]
      exact hG.avgSqIncrement_le
        (fun i ↦ ((hGi_L2 m i).sub (hGi_prev_L2 m i)).norm.integrable_sq) (hxd_int m)
  have hΔ_rec : Δ k ≤ (1 - ρ) * realSeqPrev Δ k +
      C * (L ^ 2 * ∫ ω, ‖x k ω - seqPrev x k ω‖ ^ 2 ∂μ) +
      Chat * (L ^ 2 * ∫ ω, ‖seqPrev x k ω - seqPrev (seqPrev x) k ω‖ ^ 2 ∂μ) := by
    linarith [hVR.hrec k, mul_le_mul_of_nonneg_left hUk hVR.hC_nonneg,
      mul_le_mul_of_nonneg_left hUk_prev hVR.hChat_nonneg]
  have hρ_pos : 0 < ρ := hVR.hρ_pos
  have hΔ_bound : Δ k ≤ ((1 - ρ) / ρ) * (realSeqPrev Δ k - Δ k) +
      (Chat * L ^ 2 / ρ) * ((∫ ω, ‖seqPrev x k ω - seqPrev (seqPrev x) k ω‖ ^ 2 ∂μ) -
        (∫ ω, ‖x k ω - seqPrev x k ω‖ ^ 2 ∂μ)) +
      ((C + Chat) * L ^ 2 / ρ) * (∫ ω, ‖x k ω - seqPrev x k ω‖ ^ 2 ∂μ) := by
    have hdiv := div_le_div_of_nonneg_right (by linarith : ρ * Δ k ≤
      (1 - ρ) * (realSeqPrev Δ k - Δ k) +
        Chat * L ^ 2 * ((∫ ω, ‖seqPrev x k ω - seqPrev (seqPrev x) k ω‖ ^ 2 ∂μ) -
          (∫ ω, ‖x k ω - seqPrev x k ω‖ ^ 2 ∂μ)) +
        (C + Chat) * L ^ 2 * (∫ ω, ‖x k ω - seqPrev x k ω‖ ^ 2 ∂μ)) hρ_pos.le
    rw [mul_div_cancel_left₀ (Δ k) hρ_pos.ne'] at hdiv
    exact hdiv.trans_eq (by ring)
  have hEj : ∀ j, ∫ ω, vfrE F xStar γ η L μp ρ Chat x Δ j ω ∂μ =
      (∫ ω, vfrL F xStar γ η μp x j ω ∂μ) + (η ^ 2 * (1 + μp) * (1 - ρ) / ρ) * realSeqPrev Δ j +
      (L ^ 2 * η ^ 2 * Chat * (1 + μp) / ρ) *
        (∫ ω, ‖seqPrev x j ω - seqPrev (seqPrev x) j ω‖ ^ 2 ∂μ) := by
    intro j
    simp only [vfrE_apply]
    have hint_prev : Integrable (fun ω ↦ ‖seqPrev x j ω - seqPrev (seqPrev x) j ω‖ ^ 2) μ := by
      cases j with
      | zero => simp [seqPrev_zero]
      | succ m => simpa [seqPrev_succ] using hxd_int m
    have hc1 : Integrable (fun _ : Ω ↦ (η ^ 2 * (1 + μp) * (1 - ρ) / ρ) * realSeqPrev Δ j) μ :=
      integrable_const _
    have hc2 : Integrable (fun ω ↦ vfrL F xStar γ η μp x j ω +
        (η ^ 2 * (1 + μp) * (1 - ρ) / ρ) * realSeqPrev Δ j) μ := (hLk_int j).add hc1
    rw [integral_add hc2 (hint_prev.const_mul _),
      integral_add (hLk_int j) hc1, integral_const, integral_const_mul]; simp
  have hEk := hEj k
  have hEk1 := hEj (k + 1)
  simp only [realSeqPrev_succ, seqPrev_succ] at hEk1
  have h1' : -2 * (1 - γ) * η * κ * (∫ ω, ‖F (x k ω)‖ ^ 2 ∂μ) ≤
      2 * (1 - γ) * η * (∫ ω, ⟪F (x k ω), x k ω - xStar⟫_ℝ ∂μ) := by
    calc _ = 2 * (1 - γ) * η * (-κ * ∫ ω, ‖F (x k ω)‖ ^ 2 ∂μ) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hWM_int (by nlinarith)
  have h2' : γ * η ^ 2 * (1 + μp - γ) * (∫ ω, ‖F (x k ω) - F (seqPrev x k ω)‖ ^ 2 ∂μ) ≤
      γ * η ^ 2 * (1 + μp - γ) * L ^ 2 * (∫ ω, ‖x k ω - seqPrev x k ω‖ ^ 2 ∂μ) :=
    (mul_le_mul_of_nonneg_left hLip_int
      (mul_nonneg (mul_nonneg hγ0 (sq_nonneg η)) (by linarith))).trans_eq (by ring)
  have h3' : η ^ 2 * (1 + μp) * (∫ ω, ‖Stilde k ω - frq F γ x k ω‖ ^ 2 ∂μ) ≤
      (η ^ 2 * (1 + μp) * (1 - ρ) / ρ) * (realSeqPrev Δ k - Δ k) +
      (L ^ 2 * η ^ 2 * Chat * (1 + μp) / ρ) *
        ((∫ ω, ‖seqPrev x k ω - seqPrev (seqPrev x) k ω‖ ^ 2 ∂μ) -
          (∫ ω, ‖x k ω - seqPrev x k ω‖ ^ 2 ∂μ)) +
      (η ^ 2 * (1 + μp) * ((C + Chat) * L ^ 2 / ρ)) * (∫ ω, ‖x k ω - seqPrev x k ω‖ ^ 2 ∂μ) :=
    (mul_le_mul_of_nonneg_left ((hVR.hvar k).trans hΔ_bound)
      (mul_nonneg (sq_nonneg η) (by linarith))).trans_eq (by ring)
  have hMμ_mul : μp * (1 - M_μ * L ^ 2 * η ^ 2) =
      μp - γ * η ^ 2 * (1 + μp - γ) * L ^ 2 -
      η ^ 2 * (1 + μp) * ((C + Chat) * L ^ 2 / ρ) := by
    dsimp only [M_μ]; field_simp [hμ.ne', hρ_pos.ne']; ring
  have hκ_mul : η * (1 - γ) * (η * (2 * γ - 1 - μp) - 2 * κ) =
      η ^ 2 * (1 - γ) * (2 * γ - 1 - μp) - 2 * (1 - γ) * η * κ := by ring
  change (∫ ω, vfrE F xStar γ η L μp ρ Chat x Δ k ω ∂μ) -
    (∫ ω, vfrE F xStar γ η L μp ρ Chat x Δ (k + 1) ω ∂μ) ≥
    μp * (1 - M_μ * L ^ 2 * η ^ 2) * (∫ ω, ‖x k ω - seqPrev x k ω‖ ^ 2 ∂μ) +
    η * (1 - γ) * (η * (2 * γ - 1 - μp) - 2 * κ) * (∫ ω, ‖F (x k ω)‖ ^ 2 ∂μ) +
    η ^ 2 * γ * (1 - γ) * (1 + μp) * (∫ ω, ‖F (seqPrev x k ω)‖ ^ 2 ∂μ)
  rw [ge_iff_le, hEk, hEk1, hMμ_mul, hκ_mul]
  change (∫ ω, vfrL F xStar γ η μp x k ω ∂μ) -
    (∫ ω, vfrL F xStar γ η μp x (k + 1) ω ∂μ) = _ at hL_id
  linarith [hL_id, h1', h2', h3']

end KeyEstimate

/-! ### Section 3.1: Theorem 3.1 (`th:VROG4NE_convergence`) -/

section MainTheorem

variable {Ω H : Type*}

/-- Equivalence between the weak-Minty compatibility condition $L\kappa \le \delta$ and
nonemptiness of the stepsize interval $[8\kappa/(2\gamma - 1), (L\sqrt{M})^{-1}]$ in
Theorem 3.1 (`supp_docs.tex:518-521`). -/
theorem vfr_stepsize_lower_le_upper_iff {γ ρ C Chat L κ : ℝ} (hγ : 1 / 2 < γ)
    (hρ : 0 < ρ) (hC : 0 ≤ C) (hChat : 0 ≤ Chat) (hL : 0 < L) :
    L * κ ≤ vfrDelta γ ρ C Chat ↔
      8 * κ / (2 * γ - 1) ≤ 1 / (L * Real.sqrt (vfrM γ ρ C Chat)) := by
  have h2γ1 : 0 < 2 * γ - 1 := by linarith
  have hM : 0 < vfrM γ ρ C Chat := vfrM_pos hγ hρ hC hChat
  have hsqM : 0 < Real.sqrt (vfrM γ ρ C Chat) := Real.sqrt_pos.mpr hM
  rw [vfrDelta_def, le_div_iff₀ (by positivity : 0 < 8 * Real.sqrt (vfrM γ ρ C Chat)),
    div_le_div_iff₀ h2γ1 (mul_pos hL hsqM)]
  constructor <;> intro h <;> linarith

/-- Theorem 3.1 (`th:VROG4NE_convergence`, `main_paper.tex:490-504`, `supp_docs.tex:513-548`):
$\mathcal{O}(1/K)$ convergence of `(VFR)` in average squared residual and average squared step
difference. Note that the stepsize hypothesis $8\kappa/(2\gamma - 1) \le \eta \le (L\sqrt{M})^{-1}$
automatically enforces $L\kappa \le \delta$ (see `vfr_stepsize_lower_le_upper_iff`). Part (2) gives
the un-divided bound valid for all $\eta \le (L\sqrt{M})^{-1}$, and Part (3) gives the divided
bound with `vfrTheta2` whenever $\eta < (L\sqrt{M})^{-1}$. -/
theorem theorem_3_1_vfr_convergence [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℕ mΩ} {n : ℕ} (hn : 0 < n) {G : Fin n → H → H} {L : ℝ}
    (hL : 0 < L) (hG : IsAveragedLipschitz G L) {xStar : H}
    (hxStar : xStar ∈ zeroSet (ofFun (finiteSumOp G)))
    {κ : ℝ} (hWM : IsWeakMintyAt κ (ofFun (finiteSumOp G)) xStar)
    {γ η : ℝ} (hγ_lo : 1 / 2 < γ) (hγ_hi : γ < 1)
    {x Stilde : ℕ → Ω → H} {ρ C Chat : ℝ} {Δ : ℕ → ℝ}
    (hVFR : IsVFRTrajectory (finiteSumOp G) γ η x Stilde)
    (hVR : IsUnbiasedVREstimator G γ ℱ μ x Stilde ρ C Chat Δ)
    (hx_sm : ∀ k, StronglyMeasurable[ℱ k] (x k))
    (hx_L2 : ∀ k, MemLp (x k) 2 μ)
    (hη_pos : 0 < η)
    (hη_lo : 8 * κ / (2 * γ - 1) ≤ η)
    (hη_hi : η ≤ 1 / (L * Real.sqrt (vfrM γ ρ C Chat))) (K : ℕ) :
    let M := vfrM γ ρ C Chat
    let R0Sq := ∫ ω, ‖x 0 ω - xStar‖ ^ 2 ∂μ
    ((K + 1 : ℝ)⁻¹ * ∑ k ∈ Finset.range (K + 1), ∫ ω, ‖finiteSumOp G (x k ω)‖ ^ 2 ∂μ ≤
        vfrTheta1 γ L η * R0Sq / (K + 1 : ℝ)) ∧
    ((1 - M * L ^ 2 * η ^ 2) *
        ((K + 1 : ℝ)⁻¹ * ∑ k ∈ Finset.Icc 1 K, ∫ ω, ‖x k ω - seqPrev x k ω‖ ^ 2 ∂μ) ≤
        (8 * (1 + L ^ 2 * η ^ 2) / (3 * (2 * γ - 1))) * R0Sq / (K + 1 : ℝ)) ∧
    (η < 1 / (L * Real.sqrt M) →
      (K + 1 : ℝ)⁻¹ * ∑ k ∈ Finset.Icc 1 K, ∫ ω, ‖x k ω - seqPrev x k ω‖ ^ 2 ∂μ ≤
        vfrTheta2 γ M L η * R0Sq / (K + 1 : ℝ)) := by
  intro M R0Sq
  have h2γ1 : 0 < 2 * γ - 1 := by linarith
  have hγ0 : 0 < γ := by linarith
  have h1γ : 0 < 1 - γ := by linarith
  have hM_pos : 0 < M := vfrM_pos hγ_lo hVR.hρ_pos hVR.hC_nonneg hVR.hChat_nonneg
  let μp : ℝ := 3 * (2 * γ - 1) / 4
  have hμ_pos : 0 < μp := by dsimp only [μp]; positivity
  have h1μ : 1 ≤ 1 + μp := by dsimp only [μp]; linarith
  let M_μ : ℝ := γ * (1 + μp - γ) / μp + (1 + μp) * (C + Chat) / (μp * ρ)
  have hMμ_le : M_μ ≤ M := by
    dsimp only [M_μ, M, μp]; rw [vfrM_def]
    have h2 : (1 + 3 * (2 * γ - 1) / 4) * (C + Chat) / (3 * (2 * γ - 1) / 4 * ρ) =
        (1 + 6 * γ) / (3 * (2 * γ - 1)) * ((C + Chat) / ρ) := by
      field_simp [h2γ1.ne', hVR.hρ_pos.ne']; ring
    have h1 : γ * (1 + 3 * (2 * γ - 1) / 4 - γ) / (3 * (2 * γ - 1) / 4) ≤
        γ * (1 + 5 * γ) / (3 * (2 * γ - 1)) := by
      rw [show γ * (1 + 3 * (2 * γ - 1) / 4 - γ) / (3 * (2 * γ - 1) / 4) =
          γ * (1 + 3 * (2 * γ - 1) / 4 - γ) * 4 / (3 * (2 * γ - 1)) by field_simp [h2γ1.ne']]
      exact div_le_div_of_nonneg_right (by nlinarith) (by positivity)
    linarith
  have hinv_sq : (1 / (L * Real.sqrt M)) ^ 2 = 1 / (L ^ 2 * M) := by
    rw [one_div, inv_pow, mul_pow, Real.sq_sqrt hM_pos.le, one_div]
  have hMLη_le : M * L ^ 2 * η ^ 2 ≤ 1 := by
    have hsq : η ^ 2 ≤ 1 / (L ^ 2 * M) := hinv_sq ▸ (by nlinarith [hη_pos])
    have hden : 0 < L ^ 2 * M := by positivity
    have hmul := mul_le_mul_of_nonneg_left hsq hden.le
    rw [mul_one_div_cancel hden.ne'] at hmul; linarith
  let E : ℕ → ℝ := fun k ↦ ∫ ω, vfrE (finiteSumOp G) xStar γ η L μp ρ Chat x Δ k ω ∂μ
  have hE_nonneg : ∀ k, 0 ≤ E k := fun k ↦
    integral_nonneg fun ω ↦ vfrE_nonneg _ _ _ _ _ hμ_pos.le hVR.hρ_pos hVR.hρ_le
      hVR.hChat_nonneg _ hVR.hΔ_nonneg k ω
  have hstep : ∀ k, μp * (1 - M * L ^ 2 * η ^ 2) * (∫ ω, ‖x k ω - seqPrev x k ω‖ ^ 2 ∂μ) +
      η ^ 2 * γ * (1 - γ) * (∫ ω, ‖finiteSumOp G (seqPrev x k ω)‖ ^ 2 ∂μ) ≤ E k - E (k + 1) := by
    intro k
    have hC1 := lemma_C1_vfr_key_estimate hn hG hWM hγ0.le hγ_hi.le hη_pos.le hμ_pos
      hVFR hVR hx_sm hx_L2 k
    dsimp only at hC1
    have hκ_ge : 0 ≤ η * (2 * γ - 1 - μp) - 2 * κ := by
      have h1 : 2 * γ - 1 - μp = (2 * γ - 1) / 4 := by dsimp only [μp]; ring
      have h2 := mul_le_mul_of_nonneg_right hη_lo h2γ1.le
      rw [div_mul_cancel₀ _ h2γ1.ne'] at h2; rw [h1]; linarith
    have hterm_κ : 0 ≤ η * (1 - γ) * (η * (2 * γ - 1 - μp) - 2 * κ) *
        (∫ ω, ‖finiteSumOp G (x k ω)‖ ^ 2 ∂μ) :=
      mul_nonneg (by positivity) (integral_nonneg fun _ ↦ sq_nonneg _)
    have hterm_dx : μp * (1 - M * L ^ 2 * η ^ 2) * (∫ ω, ‖x k ω - seqPrev x k ω‖ ^ 2 ∂μ) ≤
        μp * (1 - M_μ * L ^ 2 * η ^ 2) * (∫ ω, ‖x k ω - seqPrev x k ω‖ ^ 2 ∂μ) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (by nlinarith [mul_nonneg (sq_nonneg L) (sq_nonneg η)])
          hμ_pos.le) (integral_nonneg fun _ ↦ sq_nonneg _)
    have hterm_Gp : η ^ 2 * γ * (1 - γ) * (∫ ω, ‖finiteSumOp G (seqPrev x k ω)‖ ^ 2 ∂μ) ≤
        η ^ 2 * γ * (1 - γ) * (1 + μp) * (∫ ω, ‖finiteSumOp G (seqPrev x k ω)‖ ^ 2 ∂μ) :=
      mul_le_mul_of_nonneg_right
        (by nlinarith [mul_pos (mul_pos (sq_pos_of_pos hη_pos) hγ0) h1γ])
        (integral_nonneg fun _ ↦ sq_nonneg _)
    change _ ≤ E k - E (k + 1); linarith [hC1]
  have htelescope : ∀ N : ℕ,
      μp * (1 - M * L ^ 2 * η ^ 2) *
          (∑ k ∈ Finset.range N, ∫ ω, ‖x k ω - seqPrev x k ω‖ ^ 2 ∂μ) +
        η ^ 2 * γ * (1 - γ) *
          (∑ k ∈ Finset.range N, ∫ ω, ‖finiteSumOp G (seqPrev x k ω)‖ ^ 2 ∂μ) ≤ E 0 := by
    intro N
    have htel : ∑ k ∈ Finset.range N, (E k - E (k + 1)) = E 0 - E N := by
      induction N with
      | zero => simp
      | succ m ih => rw [Finset.sum_range_succ, ih]; ring
    have hsum := Finset.sum_le_sum fun k (_ : k ∈ Finset.range N) ↦ hstep k
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, htel] at hsum
    linarith [hE_nonneg N]
  have hE0_le : E 0 ≤ 2 * (1 + L ^ 2 * η ^ 2) * R0Sq := by
    have hGxStar : finiteSumOp G xStar = 0 := (mem_ofFun_iff.mp (mem_zeroSet_iff.mp hxStar)).symm
    have hE0_pw : ∀ ω, vfrE (finiteSumOp G) xStar γ η L μp ρ Chat x Δ 0 ω ≤
        2 * (1 + L ^ 2 * η ^ 2) * ‖x 0 ω - xStar‖ ^ 2 := by
      intro ω
      simp only [vfrE_apply, vfrL_apply, seqPrev_zero, realSeqPrev_zero, sub_self, norm_zero,
        zero_pow (by norm_num : 2 ≠ 0), mul_zero, add_zero]
      rw [show x 0 ω + (γ * η) • finiteSumOp G (x 0 ω) - xStar =
          (x 0 ω - xStar) + (γ * η) • finiteSumOp G (x 0 ω) by abel]
      have h2m := norm_add_sq_le_two_mul (x 0 ω - xStar) ((γ * η) • finiteSumOp G (x 0 ω))
      have hsm : ‖(γ * η) • finiteSumOp G (x 0 ω)‖ ^ 2 =
          γ ^ 2 * η ^ 2 * ‖finiteSumOp G (x 0 ω) - finiteSumOp G xStar‖ ^ 2 := by
        rw [hGxStar, sub_zero, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]; ring
      have hlip := hG.norm_finiteSumOp_sub_sq_le hn (x 0 ω) xStar
      have hγ2 : γ ^ 2 ≤ 1 := by nlinarith
      nlinarith [mul_nonneg (sq_nonneg γ) (sq_nonneg η),
        mul_nonneg (mul_nonneg (sq_nonneg L) (sq_nonneg η)) (sq_nonneg ‖x 0 ω - xStar‖)]
    have hE0_int : Integrable (fun ω ↦ vfrE (finiteSumOp G) xStar γ η L μp ρ Chat x Δ 0 ω) μ := by
      simp only [vfrE_apply, vfrL_apply, seqPrev_zero, realSeqPrev_zero, sub_self, norm_zero,
        zero_pow (by norm_num : 2 ≠ 0), mul_zero, add_zero]
      have hF0 := memLp_of_lipschitz_comp (hG.norm_finiteSumOp_sub_le hn)
        (isAveragedLipschitz_finiteSumOp_continuous hn hG) (hx_L2 0)
      exact (((hx_L2 0).add (hF0.const_smul (γ * η))).sub (memLp_const xStar)).norm.integrable_sq
    calc E 0 ≤ ∫ ω, 2 * (1 + L ^ 2 * η ^ 2) * ‖x 0 ω - xStar‖ ^ 2 ∂μ :=
          integral_mono hE0_int
            (((hx_L2 0).sub (memLp_const xStar)).norm.integrable_sq.const_mul _) hE0_pw
      _ = 2 * (1 + L ^ 2 * η ^ 2) * R0Sq := integral_const_mul _ _
  have hK1_pos : (0 : ℝ) < (K + 1 : ℝ) := by positivity
  have hpart1 : (K + 1 : ℝ)⁻¹ * ∑ k ∈ Finset.range (K + 1),
      ∫ ω, ‖finiteSumOp G (x k ω)‖ ^ 2 ∂μ ≤ vfrTheta1 γ L η * R0Sq / (K + 1 : ℝ) := by
    have ht := htelescope (K + 2)
    have hdx_nn : 0 ≤ μp * (1 - M * L ^ 2 * η ^ 2) *
        ∑ k ∈ Finset.range (K + 2), ∫ ω, ‖x k ω - seqPrev x k ω‖ ^ 2 ∂μ :=
      mul_nonneg (mul_nonneg hμ_pos.le (by linarith))
        (Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)
    have hshift : ∑ k ∈ Finset.range (K + 2), ∫ ω, ‖finiteSumOp G (seqPrev x k ω)‖ ^ 2 ∂μ =
        (∫ ω, ‖finiteSumOp G (x 0 ω)‖ ^ 2 ∂μ) +
          ∑ k ∈ Finset.range (K + 1), ∫ ω, ‖finiteSumOp G (x k ω)‖ ^ 2 ∂μ := by
      rw [Finset.sum_range_succ']; simp only [seqPrev_zero, seqPrev_succ]; ring
    have hG0_nn : 0 ≤ ∫ ω, ‖finiteSumOp G (x 0 ω)‖ ^ 2 ∂μ := integral_nonneg fun _ ↦ sq_nonneg _
    have hbound : η ^ 2 * γ * (1 - γ) *
        (∑ k ∈ Finset.range (K + 1), ∫ ω, ‖finiteSumOp G (x k ω)‖ ^ 2 ∂μ) ≤
        2 * (1 + L ^ 2 * η ^ 2) * R0Sq := by
      have h1 : η ^ 2 * γ * (1 - γ) *
          (∑ k ∈ Finset.range (K + 2), ∫ ω, ‖finiteSumOp G (seqPrev x k ω)‖ ^ 2 ∂μ) ≤ E 0 := by
        linarith
      rw [hshift] at h1
      nlinarith [mul_pos (mul_pos (sq_pos_of_pos hη_pos) hγ0) h1γ]
    rw [vfrTheta1_def, inv_mul_eq_div, div_le_div_iff_of_pos_right hK1_pos,
      div_mul_eq_mul_div, le_div_iff₀ (by positivity : 0 < γ * (1 - γ) * η ^ 2)]
    linarith
  have hpart2 : (1 - M * L ^ 2 * η ^ 2) *
      ((K + 1 : ℝ)⁻¹ * ∑ k ∈ Finset.Icc 1 K, ∫ ω, ‖x k ω - seqPrev x k ω‖ ^ 2 ∂μ) ≤
      (8 * (1 + L ^ 2 * η ^ 2) / (3 * (2 * γ - 1))) * R0Sq / (K + 1 : ℝ) := by
    have ht := htelescope (K + 1)
    have hG_nn : 0 ≤ η ^ 2 * γ * (1 - γ) *
        ∑ k ∈ Finset.range (K + 1), ∫ ω, ‖finiteSumOp G (seqPrev x k ω)‖ ^ 2 ∂μ :=
      mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)
    have hsum_eq : ∑ k ∈ Finset.range (K + 1), ∫ ω, ‖x k ω - seqPrev x k ω‖ ^ 2 ∂μ =
        ∑ k ∈ Finset.Icc 1 K, ∫ ω, ‖x k ω - seqPrev x k ω‖ ^ 2 ∂μ := by
      have hsplit : Finset.range (K + 1) = insert 0 (Finset.Icc 1 K) := by
        ext j; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
      rw [hsplit, Finset.sum_insert (by simp)]
      simp only [seqPrev_zero, sub_self, norm_zero, sq, mul_zero, integral_zero, zero_add]
    have hbound : μp * (1 - M * L ^ 2 * η ^ 2) *
        (∑ k ∈ Finset.Icc 1 K, ∫ ω, ‖x k ω - seqPrev x k ω‖ ^ 2 ∂μ) ≤
        2 * (1 + L ^ 2 * η ^ 2) * R0Sq := by rw [← hsum_eq]; linarith
    have hdiv := div_le_div_of_nonneg_right hbound (mul_pos hμ_pos hK1_pos).le
    have hlhs : μp * (1 - M * L ^ 2 * η ^ 2) *
        (∑ k ∈ Finset.Icc 1 K, ∫ ω, ‖x k ω - seqPrev x k ω‖ ^ 2 ∂μ) / (μp * (K + 1 : ℝ)) =
        (1 - M * L ^ 2 * η ^ 2) *
          ((K + 1 : ℝ)⁻¹ * ∑ k ∈ Finset.Icc 1 K, ∫ ω, ‖x k ω - seqPrev x k ω‖ ^ 2 ∂μ) := by
      field_simp [hμ_pos.ne', hK1_pos.ne']
    have hrhs : 2 * (1 + L ^ 2 * η ^ 2) * R0Sq / (μp * (K + 1 : ℝ)) =
        (8 * (1 + L ^ 2 * η ^ 2) / (3 * (2 * γ - 1))) * R0Sq / (K + 1 : ℝ) := by
      dsimp only [μp]; field_simp [h2γ1.ne', hK1_pos.ne']; ring
    rwa [hlhs, hrhs] at hdiv
  have hpart3 : η < 1 / (L * Real.sqrt M) →
      (K + 1 : ℝ)⁻¹ * ∑ k ∈ Finset.Icc 1 K, ∫ ω, ‖x k ω - seqPrev x k ω‖ ^ 2 ∂μ ≤
        vfrTheta2 γ M L η * R0Sq / (K + 1 : ℝ) := by
    intro hη_lt
    have hMLη_lt : M * L ^ 2 * η ^ 2 < 1 := by
      have hsq : η ^ 2 < 1 / (L ^ 2 * M) := hinv_sq ▸ (by nlinarith [hη_pos])
      have hden : 0 < L ^ 2 * M := by positivity
      have hmul := mul_lt_mul_of_pos_left hsq hden
      rw [mul_one_div_cancel hden.ne'] at hmul; linarith
    have h1M : 0 < 1 - M * L ^ 2 * η ^ 2 := by linarith
    have hdiv := div_le_div_of_nonneg_right hpart2 h1M.le
    rw [mul_div_cancel_left₀ _ h1M.ne'] at hdiv
    rw [vfrTheta2_def]
    exact hdiv.trans_eq (by field_simp [h2γ1.ne', h1M.ne', hK1_pos.ne'])
  exact ⟨hpart1, hpart2, hpart3⟩

end MainTheorem

/-! ### Private Complexity Helpers Shared by SVRG and SAGA -/

section ComplexityHelpers

private theorem vfr_floor_iteration_bound {A B ε : ℝ} (hB : 0 < B) (hε : 0 < ε)
    {f : ℕ → ℝ} (hf : ∀ K : ℕ, f K ≤ A / (B * (K + 1 : ℝ))) :
    f (Nat.floor (A / (B * ε ^ 2))) ≤ ε ^ 2 := by
  set K := Nat.floor (A / (B * ε ^ 2))
  have hK1 : (0 : ℝ) < (K + 1 : ℝ) := by positivity
  have hlt : A / (B * ε ^ 2) < (K + 1 : ℝ) := by
    simpa [K] using Nat.lt_floor_add_one (A / (B * ε ^ 2))
  have hA_lt : A < B * (K + 1 : ℝ) * ε ^ 2 := by
    have hmul := (div_lt_iff₀ (by positivity : 0 < B * ε ^ 2)).mp hlt
    linarith
  exact (hf K).trans ((div_le_iff₀ (mul_pos hB hK1)).mpr (by linarith))

private theorem vfr_nat_mul_floor_le {c : ℕ} {X : ℝ} (hX : 0 ≤ X) :
    c * Nat.floor X ≤ Nat.floor ((c : ℝ) * X) := by
  refine Nat.le_floor ?_
  push_cast
  exact mul_le_mul_of_nonneg_left (Nat.floor_le hX) (Nat.cast_nonneg c)

private theorem vfr_eta_lower_of_M_le {M L σ s : ℝ} (hM : 0 < M) (hL : 0 < L)
    (hσ : 0 < σ) (hs : 0 < s) (h : M ≤ 1 / (σ ^ 2 * s ^ 2)) :
    σ * s / L ≤ 1 / (L * Real.sqrt M) := by
  have hsq : Real.sqrt M ≤ (σ * s)⁻¹ := by
    have h1 : M ≤ ((σ * s)⁻¹) ^ 2 := by
      simpa [one_div, mul_pow, mul_inv] using h
    calc Real.sqrt M ≤ Real.sqrt (((σ * s)⁻¹) ^ 2) := Real.sqrt_le_sqrt h1
      _ = (σ * s)⁻¹ := Real.sqrt_sq (by positivity)
  have hinv := one_div_le_one_div_of_le (mul_pos hL (Real.sqrt_pos.mpr hM))
    (mul_le_mul_of_nonneg_left hsq hL.le)
  have heq : σ * s / L = 1 / (L * (σ * s)⁻¹) := by field_simp [hL.ne', hσ.ne', hs.ne']
  exact heq.le.trans hinv

private theorem vfr_theta1_bound_of_M_le {γ L M σ s : ℝ} (hγ_lo : 1 / 2 < γ) (hγ_hi : γ < 1)
    (hL : 0 < L) (hM_pos : 0 < M) (hM_ge : γ * (1 + 5 * γ) / (3 * (2 * γ - 1)) ≤ M)
    (hσ : 0 < σ) (hs : 0 < s) (hM_le : M ≤ 1 / (σ ^ 2 * s)) :
    vfrTheta1 γ L (1 / (L * Real.sqrt M)) ≤
      (2 * (5 * γ ^ 2 + 7 * γ - 3) / (γ ^ 2 * (1 - γ) * (1 + 5 * γ) * σ ^ 2)) * L ^ 2 / s := by
  have h2γ1 : 0 < 2 * γ - 1 := by linarith
  have hγ0 : 0 < γ := by linarith
  have h1γ : 0 < 1 - γ := by linarith
  have h15γ : 0 < 1 + 5 * γ := by linarith
  have hnum_pos : 0 < 5 * γ ^ 2 + 7 * γ - 3 := by nlinarith
  have hrew : vfrTheta1 γ L (1 / (L * Real.sqrt M)) =
      2 * (1 + 1 / M) * M * L ^ 2 / (γ * (1 - γ)) := by
    rw [vfrTheta1_def, one_div, inv_pow, mul_pow, Real.sq_sqrt hM_pos.le]
    field_simp [hL.ne', hM_pos.ne', hγ0.ne', h1γ.ne']
  have h1M : 1 + 1 / M ≤ (5 * γ ^ 2 + 7 * γ - 3) / (γ * (1 + 5 * γ)) := by
    have hinv := one_div_le_one_div_of_le (by positivity) hM_ge
    have hcalc : 1 + 1 / (γ * (1 + 5 * γ) / (3 * (2 * γ - 1))) =
        (5 * γ ^ 2 + 7 * γ - 3) / (γ * (1 + 5 * γ)) := by
      field_simp [hγ0.ne', h15γ.ne', h2γ1.ne']; ring
    linarith
  have hprod : (1 + 1 / M) * M ≤
      ((5 * γ ^ 2 + 7 * γ - 3) / (γ * (1 + 5 * γ))) * (1 / (σ ^ 2 * s)) :=
    mul_le_mul h1M hM_le hM_pos.le (by positivity)
  rw [hrew]
  calc 2 * (1 + 1 / M) * M * L ^ 2 / (γ * (1 - γ))
      = (2 * L ^ 2 / (γ * (1 - γ))) * ((1 + 1 / M) * M) := by ring
    _ ≤ (2 * L ^ 2 / (γ * (1 - γ))) *
          (((5 * γ ^ 2 + 7 * γ - 3) / (γ * (1 + 5 * γ))) * (1 / (σ ^ 2 * s))) :=
        mul_le_mul_of_nonneg_left hprod (by positivity)
    _ = (2 * (5 * γ ^ 2 + 7 * γ - 3) / (γ ^ 2 * (1 - γ) * (1 + 5 * γ) * σ ^ 2)) * L ^ 2 / s := by
        field_simp [hγ0.ne', h1γ.ne', h15γ.ne', hσ.ne', hs.ne']

private theorem vfr_theta1_three_fourths_eq {L M : ℝ} (hL : 0 < L) (hM : 0 < M) :
    vfrTheta1 (3 / 4) L (1 / (L * Real.sqrt M)) = (32 / 3 : ℝ) * L ^ 2 * (M + 1) := by
  rw [vfrTheta1_def, one_div, inv_pow, mul_pow, Real.sq_sqrt hM.le]
  field_simp [hL.ne', hM.ne']
  ring

private theorem vfr_svrg_cubic_bound {Γ L R0Sq b p ε : ℝ} {n m : ℕ}
    (hΓ : 0 ≤ Γ) (hR0 : 0 ≤ R0Sq) (hε : 0 < ε) (hm : 0 < m)
    (hn_eq : n = m ^ 3) (hb_eq : b = (m : ℝ) ^ 2) (hp_eq : p = (m : ℝ)⁻¹) :
    (n : ℝ) + (Nat.floor (Γ * L ^ 2 * R0Sq / (b * p ^ 2 * ε ^ 2)) : ℝ) *
      ((n : ℝ) * p + 3 * b) ≤
      (n : ℝ) + (Nat.floor (4 * Γ * L ^ 2 * R0Sq * (m : ℝ) ^ 2 / ε ^ 2) : ℝ) := by
  have hmR : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hbp1 : b * p ^ 2 = 1 := by rw [hb_eq, hp_eq]; field_simp [hmR.ne']
  have hcost : (n : ℝ) * p + 3 * b = ((4 * m ^ 2 : ℕ) : ℝ) := by
    rw [hn_eq, hb_eq, hp_eq]; push_cast; field_simp [hmR.ne']; ring
  have hfloor : (4 * m ^ 2) * Nat.floor (Γ * L ^ 2 * R0Sq / ε ^ 2) ≤
      Nat.floor (4 * Γ * L ^ 2 * R0Sq * (m : ℝ) ^ 2 / ε ^ 2) := by
    have h1 := vfr_nat_mul_floor_le (c := 4 * m ^ 2) (X := Γ * L ^ 2 * R0Sq / ε ^ 2) (by positivity)
    have harg : ((4 * m ^ 2 : ℕ) : ℝ) * (Γ * L ^ 2 * R0Sq / ε ^ 2) =
        4 * Γ * L ^ 2 * R0Sq * (m : ℝ) ^ 2 / ε ^ 2 := by push_cast; ring
    rwa [harg] at h1
  rw [hbp1, one_mul, hcost]
  have hcast : ((Nat.floor (Γ * L ^ 2 * R0Sq / ε ^ 2) : ℝ) * ((4 * m ^ 2 : ℕ) : ℝ)) ≤
      (Nat.floor (4 * Γ * L ^ 2 * R0Sq * (m : ℝ) ^ 2 / ε ^ 2) : ℝ) := by
    rw [mul_comm]; exact_mod_cast hfloor
  linarith

private theorem vfr_saga_oracle_bound {Γ L R0Sq ε : ℝ} {n b : ℕ}
    (hΓ : 0 ≤ Γ) (hR0 : 0 ≤ R0Sq) (hε : 0 < ε) (hb : 1 ≤ b) :
    let K := Nat.floor (Γ * L ^ 2 * R0Sq * (n : ℝ) ^ 2 / ((b : ℝ) ^ 3 * ε ^ 2))
    (n + 3 * b * K ≤
      n + Nat.floor (3 * Γ * L ^ 2 * R0Sq * (n : ℝ) ^ 2 / ((b : ℝ) ^ 2 * ε ^ 2))) ∧
    (∀ m : ℕ, 0 < m → n = m ^ 3 → b = m ^ 2 →
      n + 3 * b * K ≤ n + Nat.floor (3 * Γ * L ^ 2 * R0Sq * (m : ℝ) ^ 2 / ε ^ 2)) := by
  intro K
  have hbR : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hb)
  have h1 : 3 * b * K ≤
      Nat.floor (3 * Γ * L ^ 2 * R0Sq * (n : ℝ) ^ 2 / ((b : ℝ) ^ 2 * ε ^ 2)) := by
    have h := vfr_nat_mul_floor_le (c := 3 * b)
      (X := Γ * L ^ 2 * R0Sq * (n : ℝ) ^ 2 / ((b : ℝ) ^ 3 * ε ^ 2)) (by positivity)
    have harg : ((3 * b : ℕ) : ℝ) *
        (Γ * L ^ 2 * R0Sq * (n : ℝ) ^ 2 / ((b : ℝ) ^ 3 * ε ^ 2)) =
        3 * Γ * L ^ 2 * R0Sq * (n : ℝ) ^ 2 / ((b : ℝ) ^ 2 * ε ^ 2) := by
      push_cast; field_simp [hbR.ne', hε.ne']
    rwa [harg] at h
  refine ⟨Nat.add_le_add_left h1 n, fun m hm hn_eq hb_eq ↦ ?_⟩
  have hmR : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hrew : 3 * Γ * L ^ 2 * R0Sq * (n : ℝ) ^ 2 / ((b : ℝ) ^ 2 * ε ^ 2) =
      3 * Γ * L ^ 2 * R0Sq * (m : ℝ) ^ 2 / ε ^ 2 := by
    rw [hn_eq, hb_eq]; push_cast; field_simp [hmR.ne', hε.ne']
  rw [← hrew]
  exact Nat.add_le_add_left h1 n

end ComplexityHelpers

/-! ### Section 3.2(a): VFR with SVRG (Corollaries C.2 and 3.2) -/

section VFRWithSVRG

variable {Ω H : Type*}

/-- Contraction rate $\rho := \mathbf{p}/2$ for the loopless SVRG estimator
(`supp_docs.tex:575`). -/
noncomputable def svrgRho (p : ℝ) : ℝ := p / 2

/-- Definitional expansion of `svrgRho`. -/
theorem svrgRho_def (p : ℝ) : svrgRho p = p / 2 := by rfl

/-- Current-step variance coefficient $C := (4 - 6\mathbf{p} + 3\mathbf{p}^2)/(b\mathbf{p})$ for
the loopless SVRG estimator (`supp_docs.tex:575`). -/
noncomputable def svrgC (b p : ℝ) : ℝ := (4 - 6 * p + 3 * p ^ 2) / (b * p)

/-- Definitional expansion of `svrgC`. -/
theorem svrgC_def (b p : ℝ) : svrgC b p = (4 - 6 * p + 3 * p ^ 2) / (b * p) := by rfl

/-- Previous-step variance coefficient
$\hat{C} := 2\gamma^2(2 - 3\mathbf{p} + \mathbf{p}^2)/(b\mathbf{p})$ for the loopless SVRG
estimator (`supp_docs.tex:575`). -/
noncomputable def svrgChat (γ b p : ℝ) : ℝ := 2 * γ ^ 2 * (2 - 3 * p + p ^ 2) / (b * p)

/-- Definitional expansion of `svrgChat`. -/
theorem svrgChat_def (γ b p : ℝ) :
    svrgChat γ b p = 2 * γ ^ 2 * (2 - 3 * p + p ^ 2) / (b * p) := by rfl

/-- Combined variance ratio $\Lambda := (4(1+\gamma^2)(2-3\mathbf{p}) +
2(3+2\gamma^2)\mathbf{p}^2)/(b\mathbf{p}^2)$ in Corollary C.2 (`eq:SFP_para_choice_v2_full`). -/
noncomputable def vfrSvrgLambda (γ b p : ℝ) : ℝ :=
  (4 * (1 + γ ^ 2) * (2 - 3 * p) + 2 * (3 + 2 * γ ^ 2) * p ^ 2) / (b * p ^ 2)

/-- Definitional expansion of `vfrSvrgLambda`. -/
theorem vfrSvrgLambda_def (γ b p : ℝ) :
    vfrSvrgLambda γ b p =
      (4 * (1 + γ ^ 2) * (2 - 3 * p) + 2 * (3 + 2 * γ ^ 2) * p ^ 2) / (b * p ^ 2) := by rfl

/-- Stepsize lower-bound constant $\sigma(\gamma) :=
\sqrt{3(2\gamma-1)}/\sqrt{8 + 49\gamma + 13\gamma^2 + 48\gamma^3}$ in Corollary C.2
(`supp_docs.tex:563`). -/
noncomputable def vfrSvrgSigma (γ : ℝ) : ℝ :=
  Real.sqrt (3 * (2 * γ - 1)) / Real.sqrt (8 + 49 * γ + 13 * γ ^ 2 + 48 * γ ^ 3)

/-- Definitional expansion of `vfrSvrgSigma`. -/
theorem vfrSvrgSigma_def (γ : ℝ) :
    vfrSvrgSigma γ =
      Real.sqrt (3 * (2 * γ - 1)) / Real.sqrt (8 + 49 * γ + 13 * γ ^ 2 + 48 * γ ^ 3) := by rfl

/-- Complexity constant $\Gamma(\gamma)$ in Corollary C.2 (`supp_docs.tex:569`). -/
noncomputable def vfrSvrgGamma (γ : ℝ) : ℝ :=
  2 * (5 * γ ^ 2 + 7 * γ - 3) * (8 + 49 * γ + 13 * γ ^ 2 + 48 * γ ^ 3) /
    (3 * γ ^ 2 * (2 * γ - 1) * (1 - γ) * (1 + 5 * γ))

/-- Definitional expansion of `vfrSvrgGamma`. -/
theorem vfrSvrgGamma_def (γ : ℝ) :
    vfrSvrgGamma γ =
      2 * (5 * γ ^ 2 + 7 * γ - 3) * (8 + 49 * γ + 13 * γ ^ 2 + 48 * γ ^ 3) /
        (3 * γ ^ 2 * (2 * γ - 1) * (1 - γ) * (1 + 5 * γ)) := by rfl

/-- Numerical lower bound $\sigma(3/4) \ge 0.1440$ (`supp_docs.tex:602`). -/
theorem vfrSvrgSigma_three_fourths_ge : (0.1440 : ℝ) ≤ vfrSvrgSigma (3 / 4) := by
  rw [vfrSvrgSigma_def, le_div_iff₀ (Real.sqrt_pos.mpr (by norm_num))]
  have hsq : (0.1440 * Real.sqrt (8 + 49 * (3 / 4 : ℝ) + 13 * (3 / 4) ^ 2 +
      48 * (3 / 4) ^ 3)) ^ 2 ≤ (Real.sqrt (3 * (2 * (3 / 4 : ℝ) - 1))) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)]; norm_num
  have hlhs : 0 ≤ 0.1440 * Real.sqrt (8 + 49 * (3 / 4 : ℝ) + 13 * (3 / 4) ^ 2 +
      48 * (3 / 4) ^ 3) := by positivity
  nlinarith [Real.sqrt_nonneg (3 * (2 * (3 / 4 : ℝ) - 1))]

/-- Numerical upper bound $\Gamma(3/4) \le 731$ (`supp_docs.tex:602`). -/
theorem vfrSvrgGamma_three_fourths_le : vfrSvrgGamma (3 / 4) ≤ 731 := by
  rw [vfrSvrgGamma_def]; norm_num

private theorem vfrSvrg_M_le {γ b p : ℝ} (hγ_lo : 1 / 2 < γ) (hb : 0 < b)
    (hp0 : 0 < p) (hp1 : p ≤ 1) (hbp : b * p ^ 2 ≤ 1) :
    ((svrgC b p + svrgChat γ b p) / svrgRho p = vfrSvrgLambda γ b p) ∧
    (vfrM γ (svrgRho p) (svrgC b p) (svrgChat γ b p) ≤
      1 / ((vfrSvrgSigma γ) ^ 2 * (b * p ^ 2))) := by
  have h2γ1 : 0 < 2 * γ - 1 := by linarith
  have hbp_pos : 0 < b * p ^ 2 := by positivity
  have hpoly : 0 < 8 + 49 * γ + 13 * γ ^ 2 + 48 * γ ^ 3 := by positivity
  have hlam : (svrgC b p + svrgChat γ b p) / svrgRho p = vfrSvrgLambda γ b p := by
    rw [svrgC_def, svrgChat_def, svrgRho_def, vfrSvrgLambda_def]
    field_simp [hb.ne', hp0.ne']; ring
  have hlam_le : vfrSvrgLambda γ b p ≤ 8 * (1 + γ ^ 2) / (b * p ^ 2) := by
    rw [vfrSvrgLambda_def]
    refine div_le_div_of_nonneg_right ?_ hbp_pos.le
    have hrem : 0 ≤ 2 * p * (6 + 6 * γ ^ 2 - (3 + 2 * γ ^ 2) * p) :=
      mul_nonneg (by positivity) (by nlinarith)
    linarith
  have hσ_sq : 1 / ((vfrSvrgSigma γ) ^ 2 * (b * p ^ 2)) =
      (8 + 49 * γ + 13 * γ ^ 2 + 48 * γ ^ 3) / (3 * (2 * γ - 1) * (b * p ^ 2)) := by
    rw [vfrSvrgSigma_def, div_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt hpoly.le]
    field_simp [h2γ1.ne', hpoly.ne', hbp_pos.ne']
  rw [hσ_sq]
  refine ⟨hlam, ?_⟩
  rw [vfrM_def, hlam]
  have h1 : γ * (1 + 5 * γ) / (3 * (2 * γ - 1)) ≤
      γ * (1 + 5 * γ) / (3 * (2 * γ - 1) * (b * p ^ 2)) :=
    div_le_div_of_nonneg_left (by nlinarith) (by positivity) (by nlinarith)
  have h2 : (1 + 6 * γ) / (3 * (2 * γ - 1)) * vfrSvrgLambda γ b p ≤
      8 * (1 + 6 * γ) * (1 + γ ^ 2) / (3 * (2 * γ - 1) * (b * p ^ 2)) :=
    (mul_le_mul_of_nonneg_left hlam_le (by positivity)).trans_eq
      (by field_simp [h2γ1.ne', hb.ne', hp0.ne'])
  have hsum : γ * (1 + 5 * γ) / (3 * (2 * γ - 1) * (b * p ^ 2)) +
      8 * (1 + 6 * γ) * (1 + γ ^ 2) / (3 * (2 * γ - 1) * (b * p ^ 2)) =
      (8 + 49 * γ + 13 * γ ^ 2 + 48 * γ ^ 3) / (3 * (2 * γ - 1) * (b * p ^ 2)) := by ring
  linarith

/-- Corollary C.2 (`co:SVRG_convergence1_v2_full`, `supp_docs.tex:555-597`): stepsize lower bound,
convergence rate, iteration bound, and oracle complexity of `(VFR)` with the loopless SVRG
estimator for any $\gamma \in (1/2, 1)$. -/
theorem corollary_C2_vfr_svrg_general [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℕ mΩ} {n : ℕ} (hn : 0 < n) {G : Fin n → H → H} {L : ℝ}
    (hL : 0 < L) (hG : IsAveragedLipschitz G L) {xStar : H}
    (hxStar : xStar ∈ zeroSet (ofFun (finiteSumOp G)))
    {κ : ℝ} (hWM : IsWeakMintyAt κ (ofFun (finiteSumOp G)) xStar)
    {γ b p : ℝ} (hγ_lo : 1 / 2 < γ) (hγ_hi : γ < 1)
    (hb : 0 < b) (hp0 : 0 < p) (hp1 : p ≤ 1) (hbp : b * p ^ 2 ≤ 1)
    {x Stilde : ℕ → Ω → H} {Δ : ℕ → ℝ}
    (hVFR : IsVFRTrajectory (finiteSumOp G) γ
      (1 / (L * Real.sqrt (vfrM γ (svrgRho p) (svrgC b p) (svrgChat γ b p)))) x Stilde)
    (hVR : IsUnbiasedVREstimator G γ ℱ μ x Stilde (svrgRho p) (svrgC b p) (svrgChat γ b p) Δ)
    (hx_sm : ∀ k, StronglyMeasurable[ℱ k] (x k))
    (hx_L2 : ∀ k, MemLp (x k) 2 μ)
    (hLκ : L * κ ≤ vfrDelta γ (svrgRho p) (svrgC b p) (svrgChat γ b p)) :
    let ρ := svrgRho p
    let C := svrgC b p
    let Chat := svrgChat γ b p
    let M := vfrM γ ρ C Chat
    let η := 1 / (L * Real.sqrt M)
    let R0Sq := ∫ ω, ‖x 0 ω - xStar‖ ^ 2 ∂μ
    ((C + Chat) / ρ = vfrSvrgLambda γ b p) ∧
    (vfrSvrgSigma γ * Real.sqrt b * p / L ≤ η) ∧
    (∀ K : ℕ, (K + 1 : ℝ)⁻¹ * ∑ k ∈ Finset.range (K + 1),
        ∫ ω, ‖finiteSumOp G (x k ω)‖ ^ 2 ∂μ ≤
        2 * (1 + L ^ 2 * η ^ 2) * R0Sq / (γ * (1 - γ) * η ^ 2 * (K + 1 : ℝ))) ∧
    (∀ ε : ℝ, 0 < ε →
      let K := Nat.floor (vfrSvrgGamma γ * L ^ 2 * R0Sq / (b * p ^ 2 * ε ^ 2))
      ((K + 1 : ℝ)⁻¹ * ∑ k ∈ Finset.range (K + 1),
          ∫ ω, ‖finiteSumOp G (x k ω)‖ ^ 2 ∂μ ≤ ε ^ 2) ∧
      ((n : ℝ) + (K : ℝ) * ((n : ℝ) * p + 3 * b) ≤
        (n : ℝ) + (vfrSvrgGamma γ * L ^ 2 * R0Sq / ε ^ 2) *
          ((n : ℝ) / (b * p) + 3 / p ^ 2)) ∧
      (∀ m : ℕ, 0 < m → n = m ^ 3 → b = (m : ℝ) ^ 2 → p = (m : ℝ)⁻¹ →
        (n : ℝ) + (K : ℝ) * ((n : ℝ) * p + 3 * b) ≤
          (n : ℝ) +
            (Nat.floor (4 * vfrSvrgGamma γ * L ^ 2 * R0Sq * (m : ℝ) ^ 2 / ε ^ 2) : ℝ))) := by
  intro ρ C Chat M η R0Sq
  have h2γ1 : 0 < 2 * γ - 1 := by linarith
  have hγ0 : 0 < γ := by linarith
  have h1γ : 0 < 1 - γ := by linarith
  have hM_pos : 0 < M := vfrM_pos hγ_lo hVR.hρ_pos hVR.hC_nonneg hVR.hChat_nonneg
  have hη_pos : 0 < η := by dsimp only [η]; positivity
  have hη_lo : 8 * κ / (2 * γ - 1) ≤ η :=
    (vfr_stepsize_lower_le_upper_iff hγ_lo hVR.hρ_pos hVR.hC_nonneg hVR.hChat_nonneg hL).mp hLκ
  have ⟨hlam, hM_le⟩ := vfrSvrg_M_le hγ_lo hb hp0 hp1 hbp
  have hpoly : 0 < 8 + 49 * γ + 13 * γ ^ 2 + 48 * γ ^ 3 := by positivity
  have hbp_pos : 0 < b * p ^ 2 := by positivity
  have hσ_pos : 0 < vfrSvrgSigma γ := by rw [vfrSvrgSigma_def]; positivity
  have hη_ge : vfrSvrgSigma γ * Real.sqrt b * p / L ≤ η := by
    have h1 := vfr_eta_lower_of_M_le hM_pos hL hσ_pos (mul_pos (Real.sqrt_pos.mpr hb) hp0)
      (by simpa [mul_pow, Real.sq_sqrt hb.le] using hM_le)
    rwa [mul_assoc]
  have hconv : ∀ K : ℕ, (K + 1 : ℝ)⁻¹ * ∑ k ∈ Finset.range (K + 1),
      ∫ ω, ‖finiteSumOp G (x k ω)‖ ^ 2 ∂μ ≤
      2 * (1 + L ^ 2 * η ^ 2) * R0Sq / (γ * (1 - γ) * η ^ 2 * (K + 1 : ℝ)) := by
    intro K
    have h31 := (theorem_3_1_vfr_convergence hn hL hG hxStar hWM hγ_lo hγ_hi
      hVFR hVR hx_sm hx_L2 hη_pos hη_lo le_rfl K).1
    rw [vfrTheta1_def] at h31
    exact h31.trans_eq (by rw [div_mul_eq_mul_div, div_div])
  have hM_ge : γ * (1 + 5 * γ) / (3 * (2 * γ - 1)) ≤ M := by
    dsimp only [M]; rw [vfrM_def]
    have hnn : 0 ≤ (1 + 6 * γ) / (3 * (2 * γ - 1)) * ((C + Chat) / ρ) :=
      mul_nonneg (by positivity)
        (div_nonneg (add_nonneg hVR.hC_nonneg hVR.hChat_nonneg) hVR.hρ_pos.le)
    linarith
  have hR0_nn : 0 ≤ R0Sq := integral_nonneg fun _ ↦ sq_nonneg _
  have hΓ_pos : 0 < vfrSvrgGamma γ := by
    rw [vfrSvrgGamma_def]
    have hnum : 0 < 5 * γ ^ 2 + 7 * γ - 3 := by nlinarith
    positivity
  have hθ_le : vfrTheta1 γ L η ≤ vfrSvrgGamma γ * L ^ 2 / (b * p ^ 2) := by
    have h1 := vfr_theta1_bound_of_M_le hγ_lo hγ_hi hL hM_pos hM_ge hσ_pos hbp_pos hM_le
    refine h1.trans_eq ?_
    rw [vfrSvrgGamma_def, vfrSvrgSigma_def, div_pow, Real.sq_sqrt (by positivity),
      Real.sq_sqrt hpoly.le]
    field_simp [hγ0.ne', h1γ.ne', h2γ1.ne', (by linarith : 1 + 5 * γ ≠ 0), hpoly.ne', hbp_pos.ne']
  have hconv_Γ : ∀ K : ℕ, (K + 1 : ℝ)⁻¹ * ∑ k ∈ Finset.range (K + 1),
      ∫ ω, ‖finiteSumOp G (x k ω)‖ ^ 2 ∂μ ≤
      (vfrSvrgGamma γ * L ^ 2 * R0Sq) / (b * p ^ 2 * (K + 1 : ℝ)) := by
    intro K
    have h31 := (theorem_3_1_vfr_convergence hn hL hG hxStar hWM hγ_lo hγ_hi
      hVFR hVR hx_sm hx_L2 hη_pos hη_lo le_rfl K).1
    exact h31.trans ((div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right hθ_le hR0_nn) (by positivity : (0 : ℝ) ≤ K + 1)).trans_eq
      (by rw [div_mul_eq_mul_div, div_div]))
  refine ⟨hlam, hη_ge, hconv, fun ε hε ↦ ?_⟩
  refine ⟨vfr_floor_iteration_bound hbp_pos hε hconv_Γ, ?_, fun m hm hn_eq hb_eq hp_eq ↦
    vfr_svrg_cubic_bound hΓ_pos.le hR0_nn hε hm hn_eq hb_eq hp_eq⟩
  have hK_le : (Nat.floor (vfrSvrgGamma γ * L ^ 2 * R0Sq / (b * p ^ 2 * ε ^ 2)) : ℝ) ≤
      vfrSvrgGamma γ * L ^ 2 * R0Sq / (b * p ^ 2 * ε ^ 2) := Nat.floor_le (by positivity)
  have hmul := mul_le_mul_of_nonneg_right hK_le (by positivity : 0 ≤ (n : ℝ) * p + 3 * b)
  have hrew : vfrSvrgGamma γ * L ^ 2 * R0Sq / (b * p ^ 2 * ε ^ 2) * ((n : ℝ) * p + 3 * b) =
      vfrSvrgGamma γ * L ^ 2 * R0Sq / ε ^ 2 * ((n : ℝ) / (b * p) + 3 / p ^ 2) := by
    field_simp [hb.ne', hp0.ne', hε.ne']
  linarith

/-- Corollary 3.2 (`co:SVRG_convergence1_v2`, `main_paper.tex:524-537`, `supp_docs.tex:601-605`):
explicit constants for `(VFR)` with the loopless SVRG estimator at $\gamma = 3/4$. -/
theorem corollary_3_2_vfr_svrg [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℕ mΩ} {n : ℕ} (hn : 0 < n) {G : Fin n → H → H} {L : ℝ}
    (hL : 0 < L) (hG : IsAveragedLipschitz G L) {xStar : H}
    (hxStar : xStar ∈ zeroSet (ofFun (finiteSumOp G)))
    {κ : ℝ} (hWM : IsWeakMintyAt κ (ofFun (finiteSumOp G)) xStar)
    {b p : ℝ} (hb : 0 < b) (hp0 : 0 < p) (hp1 : p ≤ 1) (hbp : b * p ^ 2 ≤ 1)
    {x Stilde : ℕ → Ω → H} {Δ : ℕ → ℝ}
    (hVFR : IsVFRTrajectory (finiteSumOp G) (3 / 4)
      (1 / (L * Real.sqrt (vfrM (3 / 4) (svrgRho p) (svrgC b p) (svrgChat (3 / 4) b p)))) x Stilde)
    (hVR : IsUnbiasedVREstimator G (3 / 4) ℱ μ x Stilde
      (svrgRho p) (svrgC b p) (svrgChat (3 / 4) b p) Δ)
    (hx_sm : ∀ k, StronglyMeasurable[ℱ k] (x k))
    (hx_L2 : ∀ k, MemLp (x k) 2 μ)
    (hLκ : L * κ ≤ vfrDelta (3 / 4) (svrgRho p) (svrgC b p) (svrgChat (3 / 4) b p)) :
    let M := vfrM (3 / 4) (svrgRho p) (svrgC b p) (svrgChat (3 / 4) b p)
    let η := 1 / (L * Real.sqrt M)
    let R0Sq := ∫ ω, ‖x 0 ω - xStar‖ ^ 2 ∂μ
    ((0.1440 : ℝ) ≤ vfrSvrgSigma (3 / 4) ∧ 0.1440 * Real.sqrt b * p / L ≤ η) ∧
    (vfrSvrgGamma (3 / 4) ≤ 731) ∧
    (∀ K : ℕ, (K + 1 : ℝ)⁻¹ * ∑ k ∈ Finset.range (K + 1),
        ∫ ω, ‖finiteSumOp G (x k ω)‖ ^ 2 ∂μ ≤
        526 * L ^ 2 * R0Sq / (b * p ^ 2 * (K + 1 : ℝ))) ∧
    (∀ ε : ℝ, 0 < ε →
      let K := Nat.floor (731 * L ^ 2 * R0Sq / (b * p ^ 2 * ε ^ 2))
      ((K + 1 : ℝ)⁻¹ * ∑ k ∈ Finset.range (K + 1),
          ∫ ω, ‖finiteSumOp G (x k ω)‖ ^ 2 ∂μ ≤ ε ^ 2) ∧
      (∀ m : ℕ, 0 < m → n = m ^ 3 → b = (m : ℝ) ^ 2 → p = (m : ℝ)⁻¹ →
        (n : ℝ) + (K : ℝ) * ((n : ℝ) * p + 3 * b) ≤
          (n : ℝ) + (Nat.floor (4 * 731 * L ^ 2 * R0Sq * (m : ℝ) ^ 2 / ε ^ 2) : ℝ))) := by
  intro M η R0Sq
  have hC2 := corollary_C2_vfr_svrg_general hn hL hG hxStar hWM (γ := 3 / 4)
    (by norm_num) (by norm_num) hb hp0 hp1 hbp hVFR hVR hx_sm hx_L2 hLκ
  dsimp only at hC2
  have hσ := vfrSvrgSigma_three_fourths_ge
  have hbp_pos : 0 < b * p ^ 2 := by positivity
  have hR0_nn : 0 ≤ R0Sq := integral_nonneg fun _ ↦ sq_nonneg _
  have hM_pos : 0 < M := vfrM_pos (by norm_num) hVR.hρ_pos hVR.hC_nonneg hVR.hChat_nonneg
  have hη_pos : 0 < η := by dsimp only [η]; positivity
  have hη_lo : 8 * κ / (2 * (3 / 4 : ℝ) - 1) ≤ η :=
    (vfr_stepsize_lower_le_upper_iff (by norm_num) hVR.hρ_pos hVR.hC_nonneg hVR.hChat_nonneg hL).mp
      hLκ
  have hη_ge : 0.1440 * Real.sqrt b * p / L ≤ η :=
    (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hσ (Real.sqrt_nonneg b)) hp0.le)
      hL.le).trans hC2.2.1
  have hM_le : M ≤ (1157 / 24 : ℝ) / (b * p ^ 2) := by
    have h := (vfrSvrg_M_le (γ := 3 / 4) (by norm_num) hb hp0 hp1 hbp).2
    refine h.trans_eq ?_
    rw [vfrSvrgSigma_def, div_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)]; ring
  have h526_coeff : vfrTheta1 (3 / 4) L η ≤ 526 * L ^ 2 / (b * p ^ 2) := by
    rw [vfr_theta1_three_fourths_eq hL hM_pos]
    have hM1 : M + 1 ≤ (1181 / 24 : ℝ) / (b * p ^ 2) :=
      (add_le_add hM_le ((one_le_div hbp_pos).mpr hbp)).trans_eq (by ring)
    calc (32 / 3 : ℝ) * L ^ 2 * (M + 1)
        ≤ (32 / 3 : ℝ) * L ^ 2 * ((1181 / 24 : ℝ) / (b * p ^ 2)) :=
          mul_le_mul_of_nonneg_left hM1 (by positivity)
      _ = (4724 / 9 : ℝ) * (L ^ 2 / (b * p ^ 2)) := by ring
      _ ≤ 526 * (L ^ 2 / (b * p ^ 2)) := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
      _ = 526 * L ^ 2 / (b * p ^ 2) := by ring
  have hbound526 : ∀ K : ℕ, (K + 1 : ℝ)⁻¹ * ∑ k ∈ Finset.range (K + 1),
      ∫ ω, ‖finiteSumOp G (x k ω)‖ ^ 2 ∂μ ≤ 526 * L ^ 2 * R0Sq / (b * p ^ 2 * (K + 1 : ℝ)) := by
    intro K
    have h31 := (theorem_3_1_vfr_convergence hn hL hG hxStar hWM (by norm_num) (by norm_num)
      hVFR hVR hx_sm hx_L2 hη_pos hη_lo le_rfl K).1
    exact h31.trans ((div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right h526_coeff hR0_nn) (by positivity : (0 : ℝ) ≤ K + 1)).trans_eq
      (by rw [div_mul_eq_mul_div, div_div]))
  refine ⟨⟨hσ, hη_ge⟩, vfrSvrgGamma_three_fourths_le, hbound526, fun ε hε ↦ ?_⟩
  have hbound731 : ∀ J : ℕ, (J + 1 : ℝ)⁻¹ * ∑ k ∈ Finset.range (J + 1),
      ∫ ω, ‖finiteSumOp G (x k ω)‖ ^ 2 ∂μ ≤ 731 * L ^ 2 * R0Sq / (b * p ^ 2 * (J + 1 : ℝ)) :=
    fun J ↦ (hbound526 J).trans (div_le_div_of_nonneg_right
      (by nlinarith [mul_nonneg (sq_nonneg L) hR0_nn]) (by positivity))
  exact ⟨vfr_floor_iteration_bound hbp_pos hε hbound731, fun m hm hn_eq hb_eq hp_eq ↦
    vfr_svrg_cubic_bound (by norm_num) hR0_nn hε hm hn_eq hb_eq hp_eq⟩

end VFRWithSVRG

/-! ### Section 3.2(b): VFR with SAGA (Corollaries C.3 and 3.3 Repaired) -/

section VFRWithSAGA

variable {Ω H : Type*}

/-- Contraction rate $\rho := b/(2n)$ for the mini-batch SAGA estimator (`supp_docs.tex:631`). -/
noncomputable def sagaRho (n b : ℝ) : ℝ := b / (2 * n)

/-- Definitional expansion of `sagaRho`. -/
theorem sagaRho_def (n b : ℝ) : sagaRho n b = b / (2 * n) := by rfl

/-- Current-step variance coefficient $C := (2(n-b)(2n+b) + b^2)/(nb^2)$ for SAGA
(`supp_docs.tex:631`). -/
noncomputable def sagaC (n b : ℝ) : ℝ := (2 * (n - b) * (2 * n + b) + b ^ 2) / (n * b ^ 2)

/-- Definitional expansion of `sagaC`. -/
theorem sagaC_def (n b : ℝ) :
    sagaC n b = (2 * (n - b) * (2 * n + b) + b ^ 2) / (n * b ^ 2) := by rfl

/-- Previous-step variance coefficient $\hat{C} := 2(n-b)(2n+b)\gamma^2/(nb^2)$ for SAGA
(`supp_docs.tex:631`). -/
noncomputable def sagaChat (γ n b : ℝ) : ℝ := 2 * (n - b) * (2 * n + b) * γ ^ 2 / (n * b ^ 2)

/-- Definitional expansion of `sagaChat`. -/
theorem sagaChat_def (γ n b : ℝ) :
    sagaChat γ n b = 2 * (n - b) * (2 * n + b) * γ ^ 2 / (n * b ^ 2) := by rfl

/-- Combined variance ratio $\Lambda := 2/b + 4(1+\gamma^2)(n-b)(2n+b)/b^3$ in Corollary C.3
(`eq:SFP_para_choice_v3_full`). -/
noncomputable def vfrSagaLambda (γ n b : ℝ) : ℝ :=
  2 / b + 4 * (1 + γ ^ 2) * (n - b) * (2 * n + b) / b ^ 3

/-- Definitional expansion of `vfrSagaLambda`. -/
theorem vfrSagaLambda_def (γ n b : ℝ) :
    vfrSagaLambda γ n b = 2 / b + 4 * (1 + γ ^ 2) * (n - b) * (2 * n + b) / b ^ 3 := by rfl

/-- Stepsize lower-bound constant
$\sigma(\gamma) := \sqrt{3(2\gamma-1)}/\sqrt{10 + 61\gamma + 13\gamma^2 + 48\gamma^3}$ in
Corollary C.3 (`supp_docs.tex:620`). -/
noncomputable def vfrSagaSigma (γ : ℝ) : ℝ :=
  Real.sqrt (3 * (2 * γ - 1)) / Real.sqrt (10 + 61 * γ + 13 * γ ^ 2 + 48 * γ ^ 3)

/-- Definitional expansion of `vfrSagaSigma`. -/
theorem vfrSagaSigma_def (γ : ℝ) :
    vfrSagaSigma γ =
      Real.sqrt (3 * (2 * γ - 1)) / Real.sqrt (10 + 61 * γ + 13 * γ ^ 2 + 48 * γ ^ 3) := by rfl

/-- Complexity constant $\Gamma(\gamma)$ in Corollary C.3 (`supp_docs.tex:626`). -/
noncomputable def vfrSagaGamma (γ : ℝ) : ℝ :=
  2 * (7 * γ + 5 * γ ^ 2 - 3) * (10 + 61 * γ + 13 * γ ^ 2 + 48 * γ ^ 3) /
    (3 * γ ^ 2 * (1 - γ) * (2 * γ - 1) * (1 + 5 * γ))

/-- Definitional expansion of `vfrSagaGamma`. -/
theorem vfrSagaGamma_def (γ : ℝ) :
    vfrSagaGamma γ =
      2 * (7 * γ + 5 * γ ^ 2 - 3) * (10 + 61 * γ + 13 * γ ^ 2 + 48 * γ ^ 3) /
        (3 * γ ^ 2 * (1 - γ) * (2 * γ - 1) * (1 + 5 * γ)) := by rfl

/-- Verified lower bound $\sigma_{\mathrm{SAGA}}(3/4) = \sqrt{24/1333} \ge 0.1341$. -/
theorem vfrSagaSigma_three_fourths_ge : (0.1341 : ℝ) ≤ vfrSagaSigma (3 / 4) := by
  rw [vfrSagaSigma_def, le_div_iff₀ (Real.sqrt_pos.mpr (by norm_num))]
  have hsq : (0.1341 * Real.sqrt (10 + 61 * (3 / 4 : ℝ) + 13 * (3 / 4) ^ 2 +
      48 * (3 / 4) ^ 3)) ^ 2 ≤ (Real.sqrt (3 * (2 * (3 / 4 : ℝ) - 1))) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)]; norm_num
  have hlhs : 0 ≤ 0.1341 * Real.sqrt (10 + 61 * (3 / 4 : ℝ) + 13 * (3 / 4) ^ 2 +
      48 * (3 / 4) ^ 3) := by positivity
  nlinarith [Real.sqrt_nonneg (3 * (2 * (3 / 4 : ℝ) - 1))]

/-- Erratum witness for `supp_docs.tex:662`: $\sigma_{\mathrm{SAGA}}(3/4) = \sqrt{24/1333}
\approx 0.13418 < 0.1494$, disproving the arithmetic claim $\sigma(3/4) = 0.14948 \ge 0.1494$. -/
theorem vfrSagaSigma_three_fourths_lt_claimed : vfrSagaSigma (3 / 4) < (0.1494 : ℝ) := by
  rw [vfrSagaSigma_def, div_lt_iff₀ (Real.sqrt_pos.mpr (by norm_num))]
  have hsq : (Real.sqrt (3 * (2 * (3 / 4 : ℝ) - 1))) ^ 2 <
      (0.1494 * Real.sqrt (10 + 61 * (3 / 4 : ℝ) + 13 * (3 / 4) ^ 2 +
        48 * (3 / 4) ^ 3)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)]; norm_num
  have hrhs : 0 ≤ 0.1494 * Real.sqrt (10 + 61 * (3 / 4 : ℝ) + 13 * (3 / 4) ^ 2 +
      48 * (3 / 4) ^ 3) := by positivity
  nlinarith [Real.sqrt_nonneg (3 * (2 * (3 / 4 : ℝ) - 1))]

/-- Verified upper bound $\Gamma_{\mathrm{SAGA}}(3/4) = 15996/19 \approx 841.89 \le 842$. -/
theorem vfrSagaGamma_three_fourths_le : vfrSagaGamma (3 / 4) ≤ 842 := by
  rw [vfrSagaGamma_def]; norm_num

private theorem vfrSaga_M_le_sharp {γ : ℝ} {n b : ℕ} (hγ_lo : 1 / 2 < γ)
    (hn : 0 < n) (hb : 1 ≤ b) (hbn : (b : ℝ) ^ 3 ≤ (n : ℝ) ^ 2) :
    ((sagaC n b + sagaChat γ n b) / sagaRho n b = vfrSagaLambda γ n b) ∧
    (vfrM γ (sagaRho n b) (sagaC n b) (sagaChat γ n b) ≤
      1 / ((vfrSvrgSigma γ) ^ 2 * ((b : ℝ) ^ 3 / (n : ℝ) ^ 2))) ∧
    (vfrM γ (sagaRho n b) (sagaC n b) (sagaChat γ n b) ≤
      1 / ((vfrSagaSigma γ) ^ 2 * ((b : ℝ) ^ 3 / (n : ℝ) ^ 2))) := by
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hbR : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hb)
  have h2γ1 : 0 < 2 * γ - 1 := by linarith
  have hγ0 : 0 < γ := by linarith
  have hlam : (sagaC n b + sagaChat γ n b) / sagaRho n b = vfrSagaLambda γ n b := by
    rw [sagaC_def, sagaChat_def, sagaRho_def, vfrSagaLambda_def]
    field_simp [hnR.ne', hbR.ne']; ring
  have hlam_sharp : vfrSagaLambda γ n b ≤ 8 * (1 + γ ^ 2) * (n : ℝ) ^ 2 / (b : ℝ) ^ 3 := by
    rw [vfrSagaLambda_def]
    rw [show 2 / (b : ℝ) + 4 * (1 + γ ^ 2) * ((n : ℝ) - b) * (2 * n + b) / (b : ℝ) ^ 3 =
        (2 * (b : ℝ) ^ 2 + 4 * (1 + γ ^ 2) * ((n : ℝ) - b) * (2 * n + b)) / (b : ℝ) ^ 3 by
      field_simp [hbR.ne']]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    have hrem : 0 ≤ 4 * (1 + γ ^ 2) * (n : ℝ) * b + (2 + 4 * γ ^ 2) * (b : ℝ) ^ 2 := by positivity
    linarith
  have hratio : (1 : ℝ) ≤ (n : ℝ) ^ 2 / (b : ℝ) ^ 3 := (one_le_div (by positivity)).mpr hbn
  have hM_sharp : vfrM γ (sagaRho n b) (sagaC n b) (sagaChat γ n b) ≤
      (8 + 49 * γ + 13 * γ ^ 2 + 48 * γ ^ 3) / (3 * (2 * γ - 1)) *
        ((n : ℝ) ^ 2 / (b : ℝ) ^ 3) := by
    rw [vfrM_def, hlam]
    have h1 : γ * (1 + 5 * γ) / (3 * (2 * γ - 1)) ≤
        γ * (1 + 5 * γ) / (3 * (2 * γ - 1)) * ((n : ℝ) ^ 2 / (b : ℝ) ^ 3) :=
      le_mul_of_one_le_right (by positivity) hratio
    have h2 : (1 + 6 * γ) / (3 * (2 * γ - 1)) * vfrSagaLambda γ n b ≤
        (1 + 6 * γ) / (3 * (2 * γ - 1)) * (8 * (1 + γ ^ 2) * (n : ℝ) ^ 2 / (b : ℝ) ^ 3) :=
      mul_le_mul_of_nonneg_left hlam_sharp (by positivity)
    have hsum : γ * (1 + 5 * γ) / (3 * (2 * γ - 1)) * ((n : ℝ) ^ 2 / (b : ℝ) ^ 3) +
        (1 + 6 * γ) / (3 * (2 * γ - 1)) * (8 * (1 + γ ^ 2) * (n : ℝ) ^ 2 / (b : ℝ) ^ 3) =
        (8 + 49 * γ + 13 * γ ^ 2 + 48 * γ ^ 3) / (3 * (2 * γ - 1)) *
          ((n : ℝ) ^ 2 / (b : ℝ) ^ 3) := by ring
    linarith
  have hM_saga : vfrM γ (sagaRho n b) (sagaC n b) (sagaChat γ n b) ≤
      (10 + 61 * γ + 13 * γ ^ 2 + 48 * γ ^ 3) / (3 * (2 * γ - 1)) *
        ((n : ℝ) ^ 2 / (b : ℝ) ^ 3) :=
    hM_sharp.trans (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (by linarith) (by positivity)) (by positivity))
  have hp1 : 0 < 8 + 49 * γ + 13 * γ ^ 2 + 48 * γ ^ 3 := by positivity
  have hp2 : 0 < 10 + 61 * γ + 13 * γ ^ 2 + 48 * γ ^ 3 := by positivity
  have heq1 : (8 + 49 * γ + 13 * γ ^ 2 + 48 * γ ^ 3) / (3 * (2 * γ - 1)) *
      ((n : ℝ) ^ 2 / (b : ℝ) ^ 3) =
      1 / ((vfrSvrgSigma γ) ^ 2 * ((b : ℝ) ^ 3 / (n : ℝ) ^ 2)) := by
    rw [vfrSvrgSigma_def, div_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt hp1.le]
    field_simp [h2γ1.ne', hp1.ne', hnR.ne', hbR.ne']
  have heq2 : (10 + 61 * γ + 13 * γ ^ 2 + 48 * γ ^ 3) / (3 * (2 * γ - 1)) *
      ((n : ℝ) ^ 2 / (b : ℝ) ^ 3) =
      1 / ((vfrSagaSigma γ) ^ 2 * ((b : ℝ) ^ 3 / (n : ℝ) ^ 2)) := by
    rw [vfrSagaSigma_def, div_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt hp2.le]
    field_simp [h2γ1.ne', hp2.ne', hnR.ne', hbR.ne']
  exact ⟨hlam, heq1 ▸ hM_sharp, heq2 ▸ hM_saga⟩

/-- Corollary C.3 (`co:SVRG_convergence1_v3_full`, `supp_docs.tex:612-657`): stepsize lower bound,
convergence rate, iteration bound, and oracle complexity of `(VFR)` with the mini-batch SAGA
estimator for any $\gamma \in (1/2, 1)$ and $1 \le b \le n^{2/3}$. -/
theorem corollary_C3_vfr_saga_general [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℕ mΩ} {n b : ℕ} (hn : 0 < n) (hb : 1 ≤ b)
    (hbn : (b : ℝ) ^ 3 ≤ (n : ℝ) ^ 2) {G : Fin n → H → H} {L : ℝ}
    (hL : 0 < L) (hG : IsAveragedLipschitz G L) {xStar : H}
    (hxStar : xStar ∈ zeroSet (ofFun (finiteSumOp G)))
    {κ : ℝ} (hWM : IsWeakMintyAt κ (ofFun (finiteSumOp G)) xStar)
    {γ : ℝ} (hγ_lo : 1 / 2 < γ) (hγ_hi : γ < 1)
    {x Stilde : ℕ → Ω → H} {Δ : ℕ → ℝ}
    (hVFR : IsVFRTrajectory (finiteSumOp G) γ
      (1 / (L * Real.sqrt (vfrM γ (sagaRho n b) (sagaC n b) (sagaChat γ n b)))) x Stilde)
    (hVR : IsUnbiasedVREstimator G γ ℱ μ x Stilde (sagaRho n b) (sagaC n b) (sagaChat γ n b) Δ)
    (hx_sm : ∀ k, StronglyMeasurable[ℱ k] (x k))
    (hx_L2 : ∀ k, MemLp (x k) 2 μ)
    (hLκ : L * κ ≤ vfrDelta γ (sagaRho n b) (sagaC n b) (sagaChat γ n b)) :
    let ρ := sagaRho n b
    let C := sagaC n b
    let Chat := sagaChat γ n b
    let M := vfrM γ ρ C Chat
    let η := 1 / (L * Real.sqrt M)
    let R0Sq := ∫ ω, ‖x 0 ω - xStar‖ ^ 2 ∂μ
    ((C + Chat) / ρ = vfrSagaLambda γ n b) ∧
    (vfrSagaSigma γ * ((b : ℝ) * Real.sqrt b) / ((n : ℝ) * L) ≤ η) ∧
    (∀ K : ℕ, (K + 1 : ℝ)⁻¹ * ∑ k ∈ Finset.range (K + 1),
        ∫ ω, ‖finiteSumOp G (x k ω)‖ ^ 2 ∂μ ≤
        2 * (1 + L ^ 2 * η ^ 2) * R0Sq / (γ * (1 - γ) * η ^ 2 * (K + 1 : ℝ))) ∧
    (∀ ε : ℝ, 0 < ε →
      let K := Nat.floor (vfrSagaGamma γ * L ^ 2 * R0Sq * (n : ℝ) ^ 2 / ((b : ℝ) ^ 3 * ε ^ 2))
      ((K + 1 : ℝ)⁻¹ * ∑ k ∈ Finset.range (K + 1),
          ∫ ω, ‖finiteSumOp G (x k ω)‖ ^ 2 ∂μ ≤ ε ^ 2) ∧
      (n + 3 * b * K ≤
        n + Nat.floor (3 * vfrSagaGamma γ * L ^ 2 * R0Sq * (n : ℝ) ^ 2 / ((b : ℝ) ^ 2 * ε ^ 2))) ∧
      (∀ m : ℕ, 0 < m → n = m ^ 3 → b = m ^ 2 →
        n + 3 * b * K ≤
          n + Nat.floor (3 * vfrSagaGamma γ * L ^ 2 * R0Sq * (m : ℝ) ^ 2 / ε ^ 2))) := by
  intro ρ C Chat M η R0Sq
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hbR : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hb)
  have h2γ1 : 0 < 2 * γ - 1 := by linarith
  have hγ0 : 0 < γ := by linarith
  have h1γ : 0 < 1 - γ := by linarith
  have hM_pos : 0 < M := vfrM_pos hγ_lo hVR.hρ_pos hVR.hC_nonneg hVR.hChat_nonneg
  have hη_pos : 0 < η := by dsimp only [η]; positivity
  have hη_lo : 8 * κ / (2 * γ - 1) ≤ η :=
    (vfr_stepsize_lower_le_upper_iff hγ_lo hVR.hρ_pos hVR.hC_nonneg hVR.hChat_nonneg hL).mp hLκ
  have ⟨hlam, _, hM_le⟩ := vfrSaga_M_le_sharp hγ_lo hn hb hbn
  have hp2 : 0 < 10 + 61 * γ + 13 * γ ^ 2 + 48 * γ ^ 3 := by positivity
  have hσ_pos : 0 < vfrSagaSigma γ := by rw [vfrSagaSigma_def]; positivity
  have hη_ge : vfrSagaSigma γ * ((b : ℝ) * Real.sqrt b) / ((n : ℝ) * L) ≤ η := by
    have hs_sq : ((b : ℝ) * Real.sqrt b / (n : ℝ)) ^ 2 = (b : ℝ) ^ 3 / (n : ℝ) ^ 2 := by
      rw [div_pow, mul_pow, Real.sq_sqrt hbR.le]; ring
    have h1 := vfr_eta_lower_of_M_le hM_pos hL hσ_pos
      (by positivity : 0 < (b : ℝ) * Real.sqrt b / n) (by rwa [hs_sq])
    rwa [show vfrSagaSigma γ * ((b : ℝ) * Real.sqrt b) / ((n : ℝ) * L) =
        vfrSagaSigma γ * ((b : ℝ) * Real.sqrt b / (n : ℝ)) / L by ring]
  have hconv : ∀ K : ℕ, (K + 1 : ℝ)⁻¹ * ∑ k ∈ Finset.range (K + 1),
      ∫ ω, ‖finiteSumOp G (x k ω)‖ ^ 2 ∂μ ≤
      2 * (1 + L ^ 2 * η ^ 2) * R0Sq / (γ * (1 - γ) * η ^ 2 * (K + 1 : ℝ)) := by
    intro K
    have h31 := (theorem_3_1_vfr_convergence hn hL hG hxStar hWM hγ_lo hγ_hi
      hVFR hVR hx_sm hx_L2 hη_pos hη_lo le_rfl K).1
    rw [vfrTheta1_def] at h31
    exact h31.trans_eq (by rw [div_mul_eq_mul_div, div_div])
  have hM_ge : γ * (1 + 5 * γ) / (3 * (2 * γ - 1)) ≤ M := by
    dsimp only [M]; rw [vfrM_def]
    have hnn : 0 ≤ (1 + 6 * γ) / (3 * (2 * γ - 1)) * ((C + Chat) / ρ) :=
      mul_nonneg (by positivity)
        (div_nonneg (add_nonneg hVR.hC_nonneg hVR.hChat_nonneg) hVR.hρ_pos.le)
    linarith
  have hR0_nn : 0 ≤ R0Sq := integral_nonneg fun _ ↦ sq_nonneg _
  have hΓ_pos : 0 < vfrSagaGamma γ := by
    rw [vfrSagaGamma_def]
    have hnum : 0 < 7 * γ + 5 * γ ^ 2 - 3 := by nlinarith
    positivity
  have hθ_le : vfrTheta1 γ L η ≤ vfrSagaGamma γ * L ^ 2 * (n : ℝ) ^ 2 / (b : ℝ) ^ 3 := by
    have h1 := vfr_theta1_bound_of_M_le hγ_lo hγ_hi hL hM_pos hM_ge hσ_pos
      (by positivity : 0 < (b : ℝ) ^ 3 / (n : ℝ) ^ 2) hM_le
    refine h1.trans_eq ?_
    rw [vfrSagaGamma_def, vfrSagaSigma_def, div_pow, Real.sq_sqrt (by positivity),
      Real.sq_sqrt hp2.le]
    field_simp [hγ0.ne', h1γ.ne', h2γ1.ne', (by linarith : 1 + 5 * γ ≠ 0), hp2.ne',
      hnR.ne', hbR.ne']
    ring
  have hconv_Γ : ∀ K : ℕ, (K + 1 : ℝ)⁻¹ * ∑ k ∈ Finset.range (K + 1),
      ∫ ω, ‖finiteSumOp G (x k ω)‖ ^ 2 ∂μ ≤
      (vfrSagaGamma γ * L ^ 2 * R0Sq * (n : ℝ) ^ 2) / ((b : ℝ) ^ 3 * (K + 1 : ℝ)) := by
    intro K
    have h31 := (theorem_3_1_vfr_convergence hn hL hG hxStar hWM hγ_lo hγ_hi
      hVFR hVR hx_sm hx_L2 hη_pos hη_lo le_rfl K).1
    exact h31.trans ((div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right hθ_le hR0_nn) (by positivity : (0 : ℝ) ≤ K + 1)).trans_eq
      (by field_simp [hbR.ne', (by positivity : (K + 1 : ℝ) ≠ 0)]))
  refine ⟨hlam, hη_ge, hconv, fun ε hε ↦ ?_⟩
  have horacle := vfr_saga_oracle_bound (L := L) (n := n) (b := b) hΓ_pos.le hR0_nn hε hb
  exact ⟨vfr_floor_iteration_bound (by positivity : 0 < (b : ℝ) ^ 3) hε hconv_Γ,
    horacle.1, horacle.2⟩

/-- Repaired Corollary 3.3 (`co:SVRG_convergence1_v3`, `main_paper.tex:552-564`,
`supp_docs.tex:661-665`): explicit constants for `(VFR)` with the mini-batch SAGA estimator at
$\gamma = 3/4$. Repairs two errata in the paper's Corollary 3.3:
(1) `vfrSagaSigma (3/4) = √(24/1333) ≈ 0.13418 < 0.1494` (`vfrSagaSigma_three_fourths_lt_claimed`),
while the sharper identity $2b^2 + 4(1+\gamma^2)(n-b)(2n+b) \le 8(1+\gamma^2)n^2$ yields
$\eta \ge 0.1440\,b^{3/2}/(nL)$;
(2) `eq:SFP_convergence_bound_v3` misprints $b\mathbf{p}^2$ and $489$; the repaired denominator
is $b^3 / n^2$ with constants $526$ (sharp) and $604$, and $\Gamma = 842$ (hence $\Gamma = 2816$).
-/
theorem corollary_3_3_vfr_saga_repaired [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℕ mΩ} {n b : ℕ} (hn : 0 < n) (hb : 1 ≤ b)
    (hbn : (b : ℝ) ^ 3 ≤ (n : ℝ) ^ 2) {G : Fin n → H → H} {L : ℝ}
    (hL : 0 < L) (hG : IsAveragedLipschitz G L) {xStar : H}
    (hxStar : xStar ∈ zeroSet (ofFun (finiteSumOp G)))
    {κ : ℝ} (hWM : IsWeakMintyAt κ (ofFun (finiteSumOp G)) xStar)
    {x Stilde : ℕ → Ω → H} {Δ : ℕ → ℝ}
    (hVFR : IsVFRTrajectory (finiteSumOp G) (3 / 4)
      (1 / (L * Real.sqrt (vfrM (3 / 4) (sagaRho n b) (sagaC n b) (sagaChat (3 / 4) n b))))
      x Stilde)
    (hVR : IsUnbiasedVREstimator G (3 / 4) ℱ μ x Stilde
      (sagaRho n b) (sagaC n b) (sagaChat (3 / 4) n b) Δ)
    (hx_sm : ∀ k, StronglyMeasurable[ℱ k] (x k))
    (hx_L2 : ∀ k, MemLp (x k) 2 μ)
    (hLκ : L * κ ≤ vfrDelta (3 / 4) (sagaRho n b) (sagaC n b) (sagaChat (3 / 4) n b)) :
    let M := vfrM (3 / 4) (sagaRho n b) (sagaC n b) (sagaChat (3 / 4) n b)
    let η := 1 / (L * Real.sqrt M)
    let R0Sq := ∫ ω, ‖x 0 ω - xStar‖ ^ 2 ∂μ
    ((0.1341 : ℝ) ≤ vfrSagaSigma (3 / 4) ∧
      0.1440 * ((b : ℝ) * Real.sqrt b) / ((n : ℝ) * L) ≤ η) ∧
    (vfrSagaGamma (3 / 4) ≤ 842 ∧ vfrSagaGamma (3 / 4) ≤ 2816) ∧
    (∀ K : ℕ,
      ((K + 1 : ℝ)⁻¹ * ∑ k ∈ Finset.range (K + 1),
          ∫ ω, ‖finiteSumOp G (x k ω)‖ ^ 2 ∂μ ≤
          526 * (n : ℝ) ^ 2 * L ^ 2 * R0Sq / ((b : ℝ) ^ 3 * (K + 1 : ℝ))) ∧
      ((K + 1 : ℝ)⁻¹ * ∑ k ∈ Finset.range (K + 1),
          ∫ ω, ‖finiteSumOp G (x k ω)‖ ^ 2 ∂μ ≤
          604 * (n : ℝ) ^ 2 * L ^ 2 * R0Sq / ((b : ℝ) ^ 3 * (K + 1 : ℝ)))) ∧
    (∀ ε : ℝ, 0 < ε →
      let K₁ := Nat.floor (842 * L ^ 2 * R0Sq * (n : ℝ) ^ 2 / ((b : ℝ) ^ 3 * ε ^ 2))
      let K₂ := Nat.floor (2816 * L ^ 2 * R0Sq * (n : ℝ) ^ 2 / ((b : ℝ) ^ 3 * ε ^ 2))
      (((K₁ + 1 : ℝ)⁻¹ * ∑ k ∈ Finset.range (K₁ + 1),
          ∫ ω, ‖finiteSumOp G (x k ω)‖ ^ 2 ∂μ ≤ ε ^ 2) ∧
       (∀ m : ℕ, 0 < m → n = m ^ 3 → b = m ^ 2 →
         n + 3 * b * K₁ ≤ n + Nat.floor (3 * 842 * L ^ 2 * R0Sq * (m : ℝ) ^ 2 / ε ^ 2))) ∧
      (((K₂ + 1 : ℝ)⁻¹ * ∑ k ∈ Finset.range (K₂ + 1),
          ∫ ω, ‖finiteSumOp G (x k ω)‖ ^ 2 ∂μ ≤ ε ^ 2) ∧
       (∀ m : ℕ, 0 < m → n = m ^ 3 → b = m ^ 2 →
         n + 3 * b * K₂ ≤
           n + Nat.floor (3 * 2816 * L ^ 2 * R0Sq * (m : ℝ) ^ 2 / ε ^ 2)))) := by
  intro M η R0Sq
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hbR : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hb)
  have hM_pos : 0 < M := vfrM_pos (by norm_num) hVR.hρ_pos hVR.hC_nonneg hVR.hChat_nonneg
  have hη_pos : 0 < η := by dsimp only [η]; positivity
  have hη_lo : 8 * κ / (2 * (3 / 4 : ℝ) - 1) ≤ η :=
    (vfr_stepsize_lower_le_upper_iff (by norm_num) hVR.hρ_pos hVR.hC_nonneg hVR.hChat_nonneg hL).mp
      hLκ
  have ⟨_, hM_sharp, _⟩ := vfrSaga_M_le_sharp (γ := 3 / 4) (by norm_num) hn hb hbn
  have hR0_nn : 0 ≤ R0Sq := integral_nonneg fun _ ↦ sq_nonneg _
  have hη_ge : 0.1440 * ((b : ℝ) * Real.sqrt b) / ((n : ℝ) * L) ≤ η := by
    have hσ_pos : 0 < vfrSvrgSigma (3 / 4) :=
      lt_of_lt_of_le (by norm_num) vfrSvrgSigma_three_fourths_ge
    have hs_sq : ((b : ℝ) * Real.sqrt b / (n : ℝ)) ^ 2 = (b : ℝ) ^ 3 / (n : ℝ) ^ 2 := by
      rw [div_pow, mul_pow, Real.sq_sqrt hbR.le]; ring
    have h1 := vfr_eta_lower_of_M_le hM_pos hL hσ_pos
      (by positivity : 0 < (b : ℝ) * Real.sqrt b / n) (by rwa [hs_sq])
    have h2 : 0.1440 * ((b : ℝ) * Real.sqrt b) / ((n : ℝ) * L) ≤
        vfrSvrgSigma (3 / 4) * ((b : ℝ) * Real.sqrt b / (n : ℝ)) / L := by
      rw [show 0.1440 * ((b : ℝ) * Real.sqrt b) / ((n : ℝ) * L) =
          0.1440 * ((b : ℝ) * Real.sqrt b / (n : ℝ)) / L by ring]
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right vfrSvrgSigma_three_fourths_ge (by positivity)) hL.le
    exact h2.trans h1
  have hM_le : M ≤ (1157 / 24 : ℝ) * ((n : ℝ) ^ 2 / (b : ℝ) ^ 3) := by
    refine hM_sharp.trans_eq ?_
    rw [vfrSvrgSigma_def, div_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)]
    field_simp [hnR.ne', hbR.ne']; ring
  have h526_coeff : vfrTheta1 (3 / 4) L η ≤ 526 * (n : ℝ) ^ 2 * L ^ 2 / (b : ℝ) ^ 3 := by
    rw [vfr_theta1_three_fourths_eq hL hM_pos]
    have hM1 : M + 1 ≤ (1181 / 24 : ℝ) * ((n : ℝ) ^ 2 / (b : ℝ) ^ 3) :=
      (add_le_add hM_le ((one_le_div (by positivity)).mpr hbn)).trans_eq (by ring)
    calc (32 / 3 : ℝ) * L ^ 2 * (M + 1)
        ≤ (32 / 3 : ℝ) * L ^ 2 * ((1181 / 24 : ℝ) * ((n : ℝ) ^ 2 / (b : ℝ) ^ 3)) :=
          mul_le_mul_of_nonneg_left hM1 (by positivity)
      _ = (4724 / 9 : ℝ) * ((n : ℝ) ^ 2 * L ^ 2 / (b : ℝ) ^ 3) := by ring
      _ ≤ 526 * ((n : ℝ) ^ 2 * L ^ 2 / (b : ℝ) ^ 3) :=
          mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
      _ = 526 * (n : ℝ) ^ 2 * L ^ 2 / (b : ℝ) ^ 3 := by ring
  have hbound_C : ∀ {c : ℝ}, 526 ≤ c → ∀ K : ℕ,
      (K + 1 : ℝ)⁻¹ * ∑ k ∈ Finset.range (K + 1), ∫ ω, ‖finiteSumOp G (x k ω)‖ ^ 2 ∂μ ≤
      c * L ^ 2 * R0Sq * (n : ℝ) ^ 2 / ((b : ℝ) ^ 3 * (K + 1 : ℝ)) := by
    intro c hc K
    have h31 := (theorem_3_1_vfr_convergence hn hL hG hxStar hWM (by norm_num) (by norm_num)
      hVFR hVR hx_sm hx_L2 hη_pos hη_lo le_rfl K).1
    have hc_coeff : vfrTheta1 (3 / 4) L η ≤ c * (n : ℝ) ^ 2 * L ^ 2 / (b : ℝ) ^ 3 := by
      refine h526_coeff.trans (div_le_div_of_nonneg_right ?_ (by positivity))
      nlinarith [mul_nonneg (sq_nonneg (n : ℝ)) (sq_nonneg L)]
    exact h31.trans ((div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right hc_coeff hR0_nn) (by positivity : (0 : ℝ) ≤ K + 1)).trans_eq
      (by field_simp [hbR.ne', (by positivity : (K + 1 : ℝ) ≠ 0)]))
  refine ⟨⟨vfrSagaSigma_three_fourths_ge, hη_ge⟩,
    ⟨vfrSagaGamma_three_fourths_le, vfrSagaGamma_three_fourths_le.trans (by norm_num)⟩,
    fun K ↦ ⟨(hbound_C le_rfl K).trans_eq (by ring),
      (hbound_C (by norm_num : (526 : ℝ) ≤ 604) K).trans_eq (by ring)⟩,
    fun ε hε ↦ ?_⟩
  exact ⟨⟨vfr_floor_iteration_bound (by positivity : 0 < (b : ℝ) ^ 3) hε (hbound_C (by norm_num)),
      (vfr_saga_oracle_bound (n := n) (b := b) (by norm_num) hR0_nn hε hb).2⟩,
    ⟨vfr_floor_iteration_bound (by positivity : 0 < (b : ℝ) ^ 3) hε (hbound_C (by norm_num)),
      (vfr_saga_oracle_bound (n := n) (b := b) (by norm_num) hR0_nn hε hb).2⟩⟩

end VFRWithSAGA

end Papers.arxiv_2406_00937
