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
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Convergence Analysis of VFRBS for Nonmonotone Generalized Equations

This module formalizes the Lyapunov functions, key descent bounds (Lemma D.1), non-ergodic
sublinear convergence theorem (Theorem 4.1), SVRG and SAGA oracle-complexity corollaries
(Corollaries 4.2 and 4.3), and concrete numerical step-size lower bounds (Remark D.2) for the
variance-reduced forward-reflected-backward splitting (`VFRBS`) method from Quoc Tran-Dinh
(`arXiv:2406.00937`, Section 4 and Supplementary Document D).

All proofs use standard Lean axioms only and live inside `namespace Papers.arxiv_2406_00937`.
-/

public section

namespace Papers.arxiv_2406_00937

open Finset MeasureTheory MonotoneOperator ProbabilityTheory Set
open scoped InnerProductSpace MeasureTheory ProbabilityTheory

/-! ### Section 1: Potential Functions -/

section PotentialFunctions

variable {Ω H : Type*}

/-- First Lyapunov term $\mathcal{L}_k$ (`eq:VROG4NI_Lfuncs`) for the `VFRBS` method. -/
noncomputable def vfrbsL [NormedAddCommGroup H] [Module ℝ H]
    (G : H → H) (xStar : H) (γ η μp : ℝ) (x v : ℕ → Ω → H) (k : ℕ) (ω : Ω) : ℝ :=
  ‖x k ω + (γ * η) • (G (seqPrev x k ω) + v k ω) - xStar‖ ^ 2 +
    μp * ‖x k ω - seqPrev x k ω + (γ * η) • (G (seqPrev x k ω) + v k ω)‖ ^ 2

/-- Definitional expansion of `vfrbsL`. -/
theorem vfrbsL_def [NormedAddCommGroup H] [Module ℝ H]
    (G : H → H) (xStar : H) (γ η μp : ℝ) (x v : ℕ → Ω → H) :
    vfrbsL G xStar γ η μp x v = fun k ω ↦
      ‖x k ω + (γ * η) • (G (seqPrev x k ω) + v k ω) - xStar‖ ^ 2 +
        μp * ‖x k ω - seqPrev x k ω + (γ * η) • (G (seqPrev x k ω) + v k ω)‖ ^ 2 := by
  rfl

/-- Pointwise evaluation of `vfrbsL`. -/
@[simp]
theorem vfrbsL_apply [NormedAddCommGroup H] [Module ℝ H]
    (G : H → H) (xStar : H) (γ η μp : ℝ) (x v : ℕ → Ω → H) (k : ℕ) (ω : Ω) :
    vfrbsL G xStar γ η μp x v k ω =
      ‖x k ω + (γ * η) • (G (seqPrev x k ω) + v k ω) - xStar‖ ^ 2 +
        μp * ‖x k ω - seqPrev x k ω + (γ * η) • (G (seqPrev x k ω) + v k ω)‖ ^ 2 := by
  rfl

/-- Pointwise nonnegativity of `vfrbsL` whenever $\mu \ge 0$. -/
theorem vfrbsL_nonneg [NormedAddCommGroup H] [Module ℝ H]
    (G : H → H) (xStar : H) (γ η : ℝ) {μp : ℝ} (hμp : 0 ≤ μp)
    (x v : ℕ → Ω → H) (k : ℕ) (ω : Ω) :
    0 ≤ vfrbsL G xStar γ η μp x v k ω := by
  rw [vfrbsL_apply]; positivity

/-- Full Lyapunov potential $\mathcal{E}_k$ (`eq:VROG4NI_Lfuncs` + `eq:VROG4NE_Lfuncs`) for
`VFRBS`, combining $\mathcal{L}_k$ with the variance-control and previous-increment terms. -/
noncomputable def vfrbsE [NormedAddCommGroup H] [Module ℝ H]
    (G : H → H) (xStar : H) (γ η L μp ρ Chat : ℝ) (x v : ℕ → Ω → H)
    (Δ : ℕ → ℝ) (k : ℕ) (ω : Ω) : ℝ :=
  vfrbsL G xStar γ η μp x v k ω +
    (η ^ 2 * (1 + μp) * (1 - ρ) / ρ) * realSeqPrev Δ k +
    (L ^ 2 * η ^ 2 * Chat * (1 + μp) / ρ) *
      ‖seqPrev x k ω - seqPrev (seqPrev x) k ω‖ ^ 2

/-- Definitional expansion of `vfrbsE`. -/
theorem vfrbsE_def [NormedAddCommGroup H] [Module ℝ H]
    (G : H → H) (xStar : H) (γ η L μp ρ Chat : ℝ) (x v : ℕ → Ω → H) (Δ : ℕ → ℝ) :
    vfrbsE G xStar γ η L μp ρ Chat x v Δ = fun k ω ↦
      vfrbsL G xStar γ η μp x v k ω +
        (η ^ 2 * (1 + μp) * (1 - ρ) / ρ) * realSeqPrev Δ k +
        (L ^ 2 * η ^ 2 * Chat * (1 + μp) / ρ) *
          ‖seqPrev x k ω - seqPrev (seqPrev x) k ω‖ ^ 2 := by
  rfl

/-- Pointwise evaluation of `vfrbsE`. -/
@[simp]
theorem vfrbsE_apply [NormedAddCommGroup H] [Module ℝ H]
    (G : H → H) (xStar : H) (γ η L μp ρ Chat : ℝ) (x v : ℕ → Ω → H)
    (Δ : ℕ → ℝ) (k : ℕ) (ω : Ω) :
    vfrbsE G xStar γ η L μp ρ Chat x v Δ k ω =
      vfrbsL G xStar γ η μp x v k ω +
        (η ^ 2 * (1 + μp) * (1 - ρ) / ρ) * realSeqPrev Δ k +
        (L ^ 2 * η ^ 2 * Chat * (1 + μp) / ρ) *
          ‖seqPrev x k ω - seqPrev (seqPrev x) k ω‖ ^ 2 := by
  rfl

/-- Pointwise nonnegativity of `vfrbsE` under standard parameter signs. -/
theorem vfrbsE_nonneg [NormedAddCommGroup H] [Module ℝ H]
    (G : H → H) (xStar : H) (γ η L : ℝ) {μp ρ Chat : ℝ}
    (hμp : 0 ≤ μp) (hρ_pos : 0 < ρ) (hρ_le : ρ ≤ 1) (hChat : 0 ≤ Chat)
    (x v : ℕ → Ω → H) {Δ : ℕ → ℝ} (hΔ : ∀ j, 0 ≤ Δ j) (k : ℕ) (ω : Ω) :
    0 ≤ vfrbsE G xStar γ η L μp ρ Chat x v Δ k ω := by
  rw [vfrbsE_apply]
  have hL := vfrbsL_nonneg G xStar γ η hμp x v k ω
  have h1 : 0 ≤ 1 - ρ := by linarith
  have h2 : 0 ≤ 1 + μp := by linarith
  have hΔk : 0 ≤ realSeqPrev Δ k := by
    cases k with
    | zero => rw [realSeqPrev_zero]
    | succ m => rw [realSeqPrev_succ]; exact hΔ m
  have h3 : 0 ≤ (η ^ 2 * (1 + μp) * (1 - ρ) / ρ) * realSeqPrev Δ k := by positivity
  have h4 : 0 ≤ (L ^ 2 * η ^ 2 * Chat * (1 + μp) / ρ) *
      ‖seqPrev x k ω - seqPrev (seqPrev x) k ω‖ ^ 2 := by positivity
  linarith

/-- Initial residual quantity $\hat{R}_0^2 = \mathbb{E}[\|x^0 - x^\star\|^2] +
\gamma^2\eta^2\mathbb{E}[\|Gx^0 + v^0\|^2]$ from Theorem 4.1. -/
noncomputable def vfrbsR0Sq {mΩ : MeasurableSpace Ω} [NormedAddCommGroup H]
    (G : H → H) (xStar : H) (γ η : ℝ) (x v : ℕ → Ω → H) (μ : Measure Ω) : ℝ :=
  (∫ ω, ‖x 0 ω - xStar‖ ^ 2 ∂μ) + γ ^ 2 * η ^ 2 * ∫ ω, ‖G (x 0 ω) + v 0 ω‖ ^ 2 ∂μ

/-- Definitional expansion of `vfrbsR0Sq`. -/
theorem vfrbsR0Sq_def {mΩ : MeasurableSpace Ω} [NormedAddCommGroup H]
    (G : H → H) (xStar : H) (γ η : ℝ) (x v : ℕ → Ω → H) :
    vfrbsR0Sq (mΩ := mΩ) G xStar γ η x v = fun μ : Measure Ω ↦
      (∫ ω, ‖x 0 ω - xStar‖ ^ 2 ∂μ) + γ ^ 2 * η ^ 2 * ∫ ω, ‖G (x 0 ω) + v 0 ω‖ ^ 2 ∂μ := by
  rfl

/-- Pointwise evaluation of `vfrbsR0Sq`. -/
@[simp]
theorem vfrbsR0Sq_apply {mΩ : MeasurableSpace Ω} [NormedAddCommGroup H]
    (G : H → H) (xStar : H) (γ η : ℝ) (x v : ℕ → Ω → H) (μ : Measure Ω) :
    vfrbsR0Sq G xStar γ η x v μ =
      (∫ ω, ‖x 0 ω - xStar‖ ^ 2 ∂μ) + γ ^ 2 * η ^ 2 * ∫ ω, ‖G (x 0 ω) + v 0 ω‖ ^ 2 ∂μ := by
  rfl

/-- Nonnegativity of `vfrbsR0Sq`. -/
theorem vfrbsR0Sq_nonneg {mΩ : MeasurableSpace Ω} [NormedAddCommGroup H]
    (G : H → H) (xStar : H) (γ η : ℝ) (x v : ℕ → Ω → H) (μ : Measure Ω) :
    0 ≤ vfrbsR0Sq G xStar γ η x v μ := by
  rw [vfrbsR0Sq_apply]
  have h1 : 0 ≤ ∫ ω, ‖x 0 ω - xStar‖ ^ 2 ∂μ := integral_nonneg fun _ ↦ sq_nonneg _
  have h2 : 0 ≤ ∫ ω, ‖G (x 0 ω) + v 0 ω‖ ^ 2 ∂μ := integral_nonneg fun _ ↦ sq_nonneg _
  positivity

end PotentialFunctions

/-! ### Section 2: Algebraic Identities, Regularity, and Lemma D.1 -/

section LemmaD1

variable {Ω H : Type*}

private theorem stronglyMeasurable_seqPrev {mΩ : MeasurableSpace Ω} [TopologicalSpace H]
    {ℱ : Filtration ℕ mΩ} {x : ℕ → Ω → H} (hx : ∀ j, StronglyMeasurable[ℱ j] (x j)) (k : ℕ) :
    StronglyMeasurable[ℱ k] (seqPrev x k) := by
  rw [seqPrev_def]; exact (hx (k - 1)).mono (ℱ.mono (Nat.sub_le k 1))

private theorem memLp_seqPrev {mΩ : MeasurableSpace Ω} [SeminormedAddCommGroup H]
    {μ : Measure Ω} {x : ℕ → Ω → H} (hx : ∀ j, MemLp (x j) 2 μ) (k : ℕ) :
    MemLp (seqPrev x k) 2 μ := by
  rw [seqPrev_def]; exact hx (k - 1)

private theorem vfrbs_step_rewrite [AddCommGroup H] [Module ℝ H]
    {G : H → H} {T : H → Set H} {γ η : ℝ} {x v Stilde : ℕ → Ω → H}
    (hVFRBS : IsVFRBSTrajectory G T γ η x v Stilde) (k : ℕ) (ω : Ω) :
    x (k + 1) ω + (γ * η) • (G (x k ω) + v (k + 1) ω) =
      x k ω - ((1 - γ) * η) • (G (x k ω) + v k ω) +
        (γ * η) • (G (seqPrev x k ω) + v k ω) - η • (Stilde k ω - frq G γ x k ω) := by
  rw [(isVFRBSTrajectory_iff.mp hVFRBS).2.2 k ω, frq_apply]; module

private theorem vfrbs_core_identity [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (γ η μp : ℝ) (dk wk whk ek : H) :
    ‖dk + (γ * η) • whk‖ ^ 2 -
      ‖dk - ((1 - γ) * η) • wk + (γ * η) • whk - η • ek‖ ^ 2 -
      μp * ‖-((1 - γ) * η) • wk + (γ * η) • whk - η • ek‖ ^ 2 =
    2 * (1 - γ) * η * ⟪wk, dk⟫_ℝ +
      (1 + μp) * (1 - γ) * (2 * γ - 1) * η ^ 2 * ‖wk‖ ^ 2 +
      γ * (1 - γ - μp * (2 * γ - 1)) * η ^ 2 * ‖whk‖ ^ 2 -
      (1 + μp) * γ * (1 - γ) * η ^ 2 * ‖wk - whk‖ ^ 2 +
      2 * η * ⟪ek, dk⟫_ℝ - 2 * (1 + μp) * (1 - γ) * η ^ 2 * ⟪ek, wk⟫_ℝ +
      2 * (1 + μp) * γ * η ^ 2 * ⟪ek, whk⟫_ℝ - (1 + μp) * η ^ 2 * ‖ek‖ ^ 2 := by
  set a : H := ((1 - γ) * η) • wk - (γ * η) • whk with ha_def
  set z : H := η • ek with hz_def
  have h1 : dk - ((1 - γ) * η) • wk + (γ * η) • whk - η • ek = (dk - a) - z := by
    rw [ha_def, hz_def]; module
  have h2 : -((1 - γ) * η) • wk + (γ * η) • whk - η • ek = -(a + z) := by
    rw [ha_def, hz_def]; module
  have h2in : ⟪wk, whk⟫_ℝ = (‖wk‖ ^ 2 + ‖whk‖ ^ 2 - ‖wk - whk‖ ^ 2) / 2 := by
    linarith [norm_sub_sq_real wk whk]
  have ha_sq : ‖a‖ ^ 2 =
      -(1 - γ) * (2 * γ - 1) * η ^ 2 * ‖wk‖ ^ 2 +
      γ * (2 * γ - 1) * η ^ 2 * ‖whk‖ ^ 2 + γ * (1 - γ) * η ^ 2 * ‖wk - whk‖ ^ 2 := by
    rw [ha_def, norm_sub_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      mul_pow, mul_pow, sq_abs, sq_abs, real_inner_smul_left, real_inner_smul_right, h2in]
    ring
  have hda : ⟪dk, a⟫_ℝ = (1 - γ) * η * ⟪wk, dk⟫_ℝ - γ * η * ⟪whk, dk⟫_ℝ := by
    rw [ha_def, inner_sub_right, real_inner_smul_right, real_inner_smul_right,
      real_inner_comm dk wk, real_inner_comm dk whk]
  have haz : ⟪a, z⟫_ℝ = (1 - γ) * η ^ 2 * ⟪ek, wk⟫_ℝ - γ * η ^ 2 * ⟪ek, whk⟫_ℝ := by
    rw [ha_def, hz_def, inner_sub_left, real_inner_smul_left, real_inner_smul_left,
      real_inner_smul_right, real_inner_smul_right, real_inner_comm wk ek, real_inner_comm whk ek]
    ring
  have hdz : ⟪dk, z⟫_ℝ = η * ⟪ek, dk⟫_ℝ := by
    rw [hz_def, real_inner_smul_right, real_inner_comm dk ek]
  have hz2 : ‖z‖ ^ 2 = η ^ 2 * ‖ek‖ ^ 2 := by
    rw [hz_def, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  have hT2 : ‖dk + (γ * η) • whk‖ ^ 2 =
      ‖dk‖ ^ 2 + 2 * γ * η * ⟪whk, dk⟫_ℝ + γ ^ 2 * η ^ 2 * ‖whk‖ ^ 2 := by
    rw [norm_add_sq_real, real_inner_smul_right, real_inner_comm dk whk, norm_smul,
      Real.norm_eq_abs, mul_pow, sq_abs]; ring
  have hT1 : ‖(dk - a) - z‖ ^ 2 =
      ‖dk‖ ^ 2 - 2 * ⟪dk, a⟫_ℝ + ‖a‖ ^ 2 - 2 * ⟪dk, z⟫_ℝ + 2 * ⟪a, z⟫_ℝ + ‖z‖ ^ 2 := by
    rw [norm_sub_sq_real, norm_sub_sq_real, inner_sub_left]; ring
  have hT4 : ‖-(a + z)‖ ^ 2 = ‖a‖ ^ 2 + 2 * ⟪a, z⟫_ℝ + ‖z‖ ^ 2 := by
    rw [norm_neg, norm_add_sq_real]
  rw [h1, h2, hT2, hT1, hT4, hda, haz, hdz, hz2, ha_sq]; ring

private theorem norm_component_sub_le_of_isAveragedLipschitz
    [NormedAddCommGroup H] {n : ℕ} {G : Fin n → H → H} {L : ℝ}
    (hG : IsAveragedLipschitz G L) (i : Fin n) (x y : H) :
    ‖G i x - G i y‖ ≤ Real.sqrt n * L * ‖x - y‖ := by
  have ⟨hL0, havg⟩ := isAveragedLipschitz_iff.mp hG
  have hsingle : ‖G i x - G i y‖ ^ 2 ≤ ∑ j : Fin n, ‖G j x - G j y‖ ^ 2 :=
    Finset.single_le_sum (fun j _ ↦ sq_nonneg ‖G j x - G j y‖) (Finset.mem_univ i)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Fin.pos i)
  have hsum_le : ∑ j : Fin n, ‖G j x - G j y‖ ^ 2 ≤ (n : ℝ) * L ^ 2 * ‖x - y‖ ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_left (havg x y) hn_pos.le
    rw [← mul_assoc, mul_inv_cancel₀ hn_pos.ne', one_mul] at hmul; linarith
  have hsq : ‖G i x - G i y‖ ^ 2 ≤ (Real.sqrt n * L * ‖x - y‖) ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt hn_pos.le]; exact hsingle.trans hsum_le
  have hrhs : 0 ≤ Real.sqrt n * L * ‖x - y‖ := by positivity
  nlinarith [norm_nonneg (G i x - G i y)]

private theorem continuous_component_of_isAveragedLipschitz
    [NormedAddCommGroup H] {n : ℕ} {G : Fin n → H → H} {L : ℝ}
    (hG : IsAveragedLipschitz G L) (i : Fin n) : Continuous (G i) := by
  have hL0 := (isAveragedLipschitz_iff.mp hG).1
  refine (LipschitzWith.of_dist_le_mul
    (K := Real.toNNReal (Real.sqrt n * L)) fun x y ↦ ?_).continuous
  rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ (mul_nonneg (Real.sqrt_nonneg _) hL0)]
  exact norm_component_sub_le_of_isAveragedLipschitz hG i x y

private theorem continuous_finiteSumOp_of_isAveragedLipschitz
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] {n : ℕ} (hn : 0 < n)
    {G : Fin n → H → H} {L : ℝ} (hG : IsAveragedLipschitz G L) : Continuous (finiteSumOp G) := by
  have hL0 := (isAveragedLipschitz_iff.mp hG).1
  refine (LipschitzWith.of_dist_le_mul (K := Real.toNNReal L) fun x y ↦ ?_).continuous
  rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ hL0]
  exact hG.norm_finiteSumOp_sub_le hn x y

private theorem memLp_comp_of_lipschitz {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup H] {μ : Measure Ω} [IsFiniteMeasure μ]
    {f : H → H} {C : ℝ} (hf_cont : Continuous f)
    (hf_lip : ∀ x y : H, ‖f x - f y‖ ≤ C * ‖x - y‖)
    {u : Ω → H} (hu_sm : StronglyMeasurable u) (hu_L2 : MemLp u 2 μ) :
    MemLp (fun ω ↦ f (u ω)) 2 μ := by
  have hg : MemLp (fun ω ↦ C * ‖u ω‖ + ‖f 0‖) 2 μ :=
    (hu_L2.norm.const_mul C).add (memLp_const ‖f 0‖)
  refine hg.mono' (hf_cont.comp_stronglyMeasurable hu_sm).aestronglyMeasurable
    (Filter.Eventually.of_forall fun ω ↦ ?_)
  have h1 := norm_le_insert' (f (u ω)) (f 0)
  have h2 : ‖f (u ω) - f 0‖ ≤ C * ‖u ω‖ := by simpa only [sub_zero] using hf_lip (u ω) 0
  linarith

private theorem memLp_component_of_isAveragedLipschitz {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup H] {μ : Measure Ω} [IsFiniteMeasure μ]
    {n : ℕ} {G : Fin n → H → H} {L : ℝ} (hG : IsAveragedLipschitz G L) (i : Fin n)
    {u : Ω → H} (hu_sm : StronglyMeasurable u) (hu_L2 : MemLp u 2 μ) :
    MemLp (fun ω ↦ G i (u ω)) 2 μ :=
  memLp_comp_of_lipschitz (continuous_component_of_isAveragedLipschitz hG i)
    (norm_component_sub_le_of_isAveragedLipschitz hG i) hu_sm hu_L2

private theorem memLp_finiteSumOp_of_isAveragedLipschitz {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] {μ : Measure Ω} [IsFiniteMeasure μ]
    {n : ℕ} (hn : 0 < n) {G : Fin n → H → H} {L : ℝ} (hG : IsAveragedLipschitz G L)
    {u : Ω → H} (hu_sm : StronglyMeasurable u) (hu_L2 : MemLp u 2 μ) :
    MemLp (fun ω ↦ finiteSumOp G (u ω)) 2 μ :=
  memLp_comp_of_lipschitz (continuous_finiteSumOp_of_isAveragedLipschitz hn hG)
    (hG.norm_finiteSumOp_sub_le hn) hu_sm hu_L2

private theorem integrable_vfrbsL {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {n : ℕ} (hn : 0 < n) {G : Fin n → H → H} {L : ℝ} (hG : IsAveragedLipschitz G L)
    {ℱ : Filtration ℕ mΩ} {μ : Measure Ω} [IsFiniteMeasure μ]
    (xStar : H) (γ η μp : ℝ) {x v : ℕ → Ω → H}
    (hx_sm : ∀ j, StronglyMeasurable[ℱ j] (x j))
    (hx_L2 : ∀ j, MemLp (x j) 2 μ) (hv_L2 : ∀ j, MemLp (v j) 2 μ) (k : ℕ) :
    Integrable (vfrbsL (finiteSumOp G) xStar γ η μp x v k) μ := by
  have hxp_sm : StronglyMeasurable (seqPrev x k) :=
    (stronglyMeasurable_seqPrev hx_sm k).mono (ℱ.le k)
  have hxp_L2 : MemLp (seqPrev x k) 2 μ := memLp_seqPrev hx_L2 k
  have hwh_L2 : MemLp (fun ω ↦ finiteSumOp G (seqPrev x k ω) + v k ω) 2 μ :=
    (memLp_finiteSumOp_of_isAveragedLipschitz hn hG hxp_sm hxp_L2).add (hv_L2 k)
  have h1 : MemLp (fun ω ↦ x k ω + (γ * η) • (finiteSumOp G (seqPrev x k ω) + v k ω) -
      xStar) 2 μ :=
    ((hx_L2 k).add (hwh_L2.const_smul (γ * η))).sub (memLp_const xStar)
  have h2 : MemLp (fun ω ↦ x k ω - seqPrev x k ω +
      (γ * η) • (finiteSumOp G (seqPrev x k ω) + v k ω)) 2 μ :=
    ((hx_L2 k).sub hxp_L2).add (hwh_L2.const_smul (γ * η))
  have heq : vfrbsL (finiteSumOp G) xStar γ η μp x v k =
      (fun ω ↦ ‖x k ω + (γ * η) • (finiteSumOp G (seqPrev x k ω) + v k ω) - xStar‖ ^ 2) +
      fun ω ↦ μp * ‖x k ω - seqPrev x k ω +
        (γ * η) • (finiteSumOp G (seqPrev x k ω) + v k ω)‖ ^ 2 := by
    ext ω; simp [vfrbsL_apply]
  rw [heq]
  exact h1.norm.integrable_sq.add (h2.norm.integrable_sq.const_mul μp)

/-- Lemma D.1, first estimate (`eq:VROG4NI_key_est1`, conditional-expectation form):
for every $k \ge 0$, $\mathcal{L}_k - \mathbb{E}_k[\mathcal{L}_{k+1}]$ is bounded below a.s.
by the exact quadratic expression of `supp_docs.tex:696-700`. -/
theorem lemma_D1_vfrbs_condExp_bound {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {n : ℕ} (hn : 0 < n) {G : Fin n → H → H} {L : ℝ} (hG : IsAveragedLipschitz G L)
    {T : H → Set H} {γ η μp : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (hμp : 0 ≤ μp)
    {ℱ : Filtration ℕ mΩ} {μ : Measure Ω} [IsFiniteMeasure μ]
    {x v Stilde : ℕ → Ω → H} {ρ C Chat : ℝ} {Δ : ℕ → ℝ}
    (hVFRBS : IsVFRBSTrajectory (finiteSumOp G) T γ η x v Stilde)
    (hVR : IsUnbiasedVREstimator G γ ℱ μ x Stilde ρ C Chat Δ)
    (hx_sm : ∀ j, StronglyMeasurable[ℱ j] (x j))
    (hv_sm : ∀ j, StronglyMeasurable[ℱ j] (v j))
    (hx_L2 : ∀ j, MemLp (x j) 2 μ) (hv_L2 : ∀ j, MemLp (v j) 2 μ)
    (xStar : H) (k : ℕ) :
    (fun ω ↦
      2 * (1 - γ) * η * ⟪finiteSumOp G (x k ω) + v k ω, x k ω - xStar⟫_ℝ +
      (1 + μp) * (1 - γ) * (2 * γ - 1) * η ^ 2 * ‖finiteSumOp G (x k ω) + v k ω‖ ^ 2 +
      γ * (1 - γ - μp * (3 * γ - 1)) * η ^ 2 *
        ‖finiteSumOp G (seqPrev x k ω) + v k ω‖ ^ 2 -
      (1 + μp) * η ^ 2 *
        μ[fun ω ↦ ‖Stilde k ω - frq (finiteSumOp G) γ x k ω‖ ^ 2 | ℱ k] ω +
      (1 / 2) * (μp - 2 * (1 + μp) * γ * (1 - γ) * L ^ 2 * η ^ 2) *
        ‖x k ω - seqPrev x k ω‖ ^ 2) ≤ᵐ[μ]
    fun ω ↦ vfrbsL (finiteSumOp G) xStar γ η μp x v k ω -
      μ[vfrbsL (finiteSumOp G) xStar γ η μp x v (k + 1) | ℱ k] ω := by
  let wk : Ω → H := fun ω ↦ finiteSumOp G (x k ω) + v k ω
  let whk : Ω → H := fun ω ↦ finiteSumOp G (seqPrev x k ω) + v k ω
  let dk : Ω → H := fun ω ↦ x k ω - xStar
  let ek : Ω → H := fun ω ↦ Stilde k ω - frq (finiteSumOp G) γ x k ω
  have hG_cont := continuous_finiteSumOp_of_isAveragedLipschitz hn hG
  have hxp_smF := stronglyMeasurable_seqPrev hx_sm k
  have hwk_smF : StronglyMeasurable[ℱ k] wk :=
    (hG_cont.comp_stronglyMeasurable (hx_sm k)).add (hv_sm k)
  have hwhk_smF : StronglyMeasurable[ℱ k] whk :=
    (hG_cont.comp_stronglyMeasurable hxp_smF).add (hv_sm k)
  have hdk_smF : StronglyMeasurable[ℱ k] dk := (hx_sm k).sub stronglyMeasurable_const
  have hxp_L2 := memLp_seqPrev hx_L2 k
  have hwk_L2 : MemLp wk 2 μ :=
    (memLp_finiteSumOp_of_isAveragedLipschitz hn hG
      ((hx_sm k).mono (ℱ.le k)) (hx_L2 k)).add (hv_L2 k)
  have hwhk_L2 : MemLp whk 2 μ :=
    (memLp_finiteSumOp_of_isAveragedLipschitz hn hG (hxp_smF.mono (ℱ.le k)) hxp_L2).add (hv_L2 k)
  have hdk_L2 : MemLp dk 2 μ := (hx_L2 k).sub (memLp_const xStar)
  have hek_L2 : MemLp ek 2 μ := hVR.hErr_L2 k
  have hdx_L2 : MemLp (fun ω ↦ x k ω - seqPrev x k ω) 2 μ := (hx_L2 k).sub hxp_L2
  let det : Ω → ℝ := fun ω ↦
    2 * (1 - γ) * η * ⟪wk ω, dk ω⟫_ℝ +
    (1 + μp) * (1 - γ) * (2 * γ - 1) * η ^ 2 * ‖wk ω‖ ^ 2 +
    γ * (1 - γ - μp * (3 * γ - 1)) * η ^ 2 * ‖whk ω‖ ^ 2 +
    (1 / 2) * (μp - 2 * (1 + μp) * γ * (1 - γ) * L ^ 2 * η ^ 2) * ‖x k ω - seqPrev x k ω‖ ^ 2
  let c1 : Ω → ℝ := fun ω ↦ ⟪ek ω, dk ω⟫_ℝ
  let c2 : Ω → ℝ := fun ω ↦ ⟪ek ω, wk ω⟫_ℝ
  let c3 : Ω → ℝ := fun ω ↦ ⟪ek ω, whk ω⟫_ℝ
  let cross : Ω → ℝ := fun ω ↦
    (2 * η) * c1 ω - (2 * (1 + μp) * (1 - γ) * η ^ 2) * c2 ω +
      (2 * (1 + μp) * γ * η ^ 2) * c3 ω
  let errTerm : Ω → ℝ := fun ω ↦ (1 + μp) * η ^ 2 * ‖ek ω‖ ^ 2
  have hpt : ∀ ω, det ω + cross ω - errTerm ω ≤
      vfrbsL (finiteSumOp G) xStar γ η μp x v k ω -
        vfrbsL (finiteSumOp G) xStar γ η μp x v (k + 1) ω := by
    intro ω
    have hstep := vfrbs_step_rewrite hVFRBS k ω
    have hL1 : x (k + 1) ω + (γ * η) • (finiteSumOp G (seqPrev x (k + 1) ω) + v (k + 1) ω) - xStar =
        dk ω - ((1 - γ) * η) • wk ω + (γ * η) • whk ω - η • ek ω := by
      simp only [seqPrev_succ]
      rw [show x (k + 1) ω + (γ * η) • (finiteSumOp G (x k ω) + v (k + 1) ω) - xStar =
        (x (k + 1) ω + (γ * η) • (finiteSumOp G (x k ω) + v (k + 1) ω)) - xStar from rfl, hstep]
      dsimp only [dk, wk, whk, ek]; module
    have hL2 : x (k + 1) ω - seqPrev x (k + 1) ω +
        (γ * η) • (finiteSumOp G (seqPrev x (k + 1) ω) + v (k + 1) ω) =
        -((1 - γ) * η) • wk ω + (γ * η) • whk ω - η • ek ω := by
      simp only [seqPrev_succ]
      have hsub : x (k + 1) ω - x k ω + (γ * η) • (finiteSumOp G (x k ω) + v (k + 1) ω) =
          (x (k + 1) ω + (γ * η) • (finiteSumOp G (x k ω) + v (k + 1) ω)) - x k ω := by module
      rw [hsub, hstep]; dsimp only [wk, whk, ek]; module
    have hL0 : x k ω + (γ * η) • (finiteSumOp G (seqPrev x k ω) + v k ω) - xStar =
        dk ω + (γ * η) • whk ω := by dsimp only [dk, whk]; module
    have hhalf := half_norm_sq_sub_le_norm_add_sq (x k ω - seqPrev x k ω) ((γ * η) • whk ω)
    rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs] at hhalf
    have hlip : ‖wk ω - whk ω‖ ^ 2 ≤ L ^ 2 * ‖x k ω - seqPrev x k ω‖ ^ 2 := by
      have hdiff : wk ω - whk ω = finiteSumOp G (x k ω) - finiteSumOp G (seqPrev x k ω) := by
        dsimp only [wk, whk]; module
      rw [hdiff]; exact hG.norm_finiteSumOp_sub_sq_le hn (x k ω) (seqPrev x k ω)
    have hcoeff : 0 ≤ (1 + μp) * γ * (1 - γ) * η ^ 2 := by
      have : 0 ≤ 1 - γ := by linarith
      positivity
    have hlip_mul := mul_le_mul_of_nonneg_left hlip hcoeff
    have hμp_mul := mul_le_mul_of_nonneg_left hhalf hμp
    have hcore := vfrbs_core_identity γ η μp (dk ω) (wk ω) (whk ω) (ek ω)
    rw [vfrbsL_apply, vfrbsL_apply, hL0, hL1, hL2]
    dsimp only [det, cross, c1, c2, c3, errTerm]; linarith
  have hdet_smF : StronglyMeasurable[ℱ k] det :=
    ((((hwk_smF.inner hdk_smF).const_mul _).add (hwk_smF.norm.pow 2 |>.const_mul _)).add
      (hwhk_smF.norm.pow 2 |>.const_mul _)).add (((hx_sm k).sub hxp_smF).norm.pow 2 |>.const_mul _)
  have hLk_smF : StronglyMeasurable[ℱ k] (vfrbsL (finiteSumOp G) xStar γ η μp x v k) := by
    have h1 : StronglyMeasurable[ℱ k] (fun ω ↦ ‖x k ω + (γ * η) • whk ω - xStar‖ ^ 2) :=
      (((hx_sm k).add (hwhk_smF.const_smul (γ * η))).sub stronglyMeasurable_const).norm.pow 2
    have h2 : StronglyMeasurable[ℱ k]
        (fun ω ↦ ‖x k ω - seqPrev x k ω + (γ * η) • whk ω‖ ^ 2) :=
      (((hx_sm k).sub hxp_smF).add (hwhk_smF.const_smul (γ * η))).norm.pow 2
    have heq : vfrbsL (finiteSumOp G) xStar γ η μp x v k =
        fun ω ↦ ‖x k ω + (γ * η) • whk ω - xStar‖ ^ 2 +
          μp * ‖x k ω - seqPrev x k ω + (γ * η) • whk ω‖ ^ 2 := by ext ω; rfl
    rw [heq]; exact h1.add (h2.const_mul μp)
  have hdet_int : Integrable det μ :=
    (((memLp_one_iff_integrable.mp ((innerSL ℝ).memLp_of_bilin 1 hwk_L2 hdk_L2)).const_mul _).add
      (hwk_L2.norm.integrable_sq.const_mul _)).add
      (hwhk_L2.norm.integrable_sq.const_mul _) |>.add (hdx_L2.norm.integrable_sq.const_mul _)
  have hc1_int : Integrable c1 μ :=
    memLp_one_iff_integrable.mp ((innerSL ℝ).memLp_of_bilin 1 hek_L2 hdk_L2)
  have hc2_int : Integrable c2 μ :=
    memLp_one_iff_integrable.mp ((innerSL ℝ).memLp_of_bilin 1 hek_L2 hwk_L2)
  have hc3_int : Integrable c3 μ :=
    memLp_one_iff_integrable.mp ((innerSL ℝ).memLp_of_bilin 1 hek_L2 hwhk_L2)
  have hcross_int : Integrable cross μ :=
    ((hc1_int.const_mul _).sub (hc2_int.const_mul _)).add (hc3_int.const_mul _)
  have herr_int : Integrable errTerm μ := hek_L2.norm.integrable_sq.const_mul _
  have hLk_int := integrable_vfrbsL hn hG xStar γ η μp hx_sm hx_L2 hv_L2 k
  have hLk1_int := integrable_vfrbsL hn hG xStar γ η μp hx_sm hx_L2 hv_L2 (k + 1)
  have hmono := condExp_mono (m := ℱ k) ((hdet_int.add hcross_int).sub herr_int)
    (hLk_int.sub hLk1_int) (Filter.Eventually.of_forall hpt)
  have hlhs1 := condExp_sub (hdet_int.add hcross_int) herr_int (ℱ k)
  have hlhs2 := condExp_add hdet_int hcross_int (ℱ k)
  have hdet_ce : μ[det | ℱ k] = det := condExp_of_stronglyMeasurable (ℱ.le k) hdet_smF hdet_int
  have herr_ce : μ[errTerm | ℱ k] =ᵐ[μ]
      fun ω ↦ (1 + μp) * η ^ 2 * μ[fun ω ↦ ‖ek ω‖ ^ 2 | ℱ k] ω :=
    condExp_smul ((1 + μp) * η ^ 2) (fun ω ↦ ‖ek ω‖ ^ 2) (ℱ k)
  have hz1 := condExp_inner_eq_zero_of_condExp_zero hdk_smF hdk_L2 hek_L2 (hVR.hunbiased k)
  have hz2 := condExp_inner_eq_zero_of_condExp_zero hwk_smF hwk_L2 hek_L2 (hVR.hunbiased k)
  have hz3 := condExp_inner_eq_zero_of_condExp_zero hwhk_smF hwhk_L2 hek_L2 (hVR.hunbiased k)
  have hcr1 := condExp_add ((hc1_int.smul (2 * η)).sub
    (hc2_int.smul (2 * (1 + μp) * (1 - γ) * η ^ 2)))
    (hc3_int.smul (2 * (1 + μp) * γ * η ^ 2)) (ℱ k)
  have hcr2 := condExp_sub (hc1_int.smul (2 * η))
    (hc2_int.smul (2 * (1 + μp) * (1 - γ) * η ^ 2)) (ℱ k)
  have hs1 := condExp_smul (μ := μ) (2 * η) c1 (ℱ k)
  have hs2 := condExp_smul (μ := μ) (2 * (1 + μp) * (1 - γ) * η ^ 2) c2 (ℱ k)
  have hs3 := condExp_smul (μ := μ) (2 * (1 + μp) * γ * η ^ 2) c3 (ℱ k)
  have hrhs1 := condExp_sub hLk_int hLk1_int (ℱ k)
  have hLk_ce : μ[vfrbsL (finiteSumOp G) xStar γ η μp x v k | ℱ k] =
      vfrbsL (finiteSumOp G) xStar γ η μp x v k :=
    condExp_of_stronglyMeasurable (ℱ.le k) hLk_smF hLk_int
  filter_upwards [hmono, hlhs1, hlhs2, herr_ce, hz1, hz2, hz3, hcr1, hcr2, hs1, hs2, hs3, hrhs1]
    with ω hmo h1 h2 he z1 z2 z3 cr1 cr2 s1 s2 s3 hr
  have hcr0 : μ[cross | ℱ k] ω = 0 := by
    have : cross = (2 * η) • c1 - (2 * (1 + μp) * (1 - γ) * η ^ 2) • c2 +
        (2 * (1 + μp) * γ * η ^ 2) • c3 := rfl
    rw [this, cr1, Pi.add_apply, cr2, Pi.sub_apply, s1, s2, s3]
    simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at z1 z2 z3 ⊢
    rw [z1, z2, z3]; ring
  rw [h1, Pi.sub_apply, h2, Pi.add_apply, hdet_ce, hcr0, he, hr, Pi.sub_apply, hLk_ce] at hmo
  dsimp only [det, wk, whk, dk, ek] at hmo ⊢; linarith

/-- Total-expectation form of Lemma D.1, first estimate (`eq:VROG4NI_key_est1`). -/
theorem lemma_D1_vfrbs_L_bound {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {n : ℕ} (hn : 0 < n) {G : Fin n → H → H} {L : ℝ} (hG : IsAveragedLipschitz G L)
    {T : H → Set H} {γ η μp : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (hμp : 0 ≤ μp)
    {ℱ : Filtration ℕ mΩ} {μ : Measure Ω} [IsFiniteMeasure μ]
    {x v Stilde : ℕ → Ω → H} {ρ C Chat : ℝ} {Δ : ℕ → ℝ}
    (hVFRBS : IsVFRBSTrajectory (finiteSumOp G) T γ η x v Stilde)
    (hVR : IsUnbiasedVREstimator G γ ℱ μ x Stilde ρ C Chat Δ)
    (hx_sm : ∀ j, StronglyMeasurable[ℱ j] (x j))
    (hv_sm : ∀ j, StronglyMeasurable[ℱ j] (v j))
    (hx_L2 : ∀ j, MemLp (x j) 2 μ) (hv_L2 : ∀ j, MemLp (v j) 2 μ)
    (xStar : H) (k : ℕ) :
    (∫ ω, vfrbsL (finiteSumOp G) xStar γ η μp x v k ω ∂μ) -
      (∫ ω, vfrbsL (finiteSumOp G) xStar γ η μp x v (k + 1) ω ∂μ) ≥
    2 * (1 - γ) * η * ∫ ω, ⟪finiteSumOp G (x k ω) + v k ω, x k ω - xStar⟫_ℝ ∂μ +
      (1 + μp) * (1 - γ) * (2 * γ - 1) * η ^ 2 *
        ∫ ω, ‖finiteSumOp G (x k ω) + v k ω‖ ^ 2 ∂μ +
      γ * (1 - γ - μp * (3 * γ - 1)) * η ^ 2 *
        ∫ ω, ‖finiteSumOp G (seqPrev x k ω) + v k ω‖ ^ 2 ∂μ -
      (1 + μp) * η ^ 2 * ∫ ω, ‖Stilde k ω - frq (finiteSumOp G) γ x k ω‖ ^ 2 ∂μ +
      (1 / 2) * (μp - 2 * (1 + μp) * γ * (1 - γ) * L ^ 2 * η ^ 2) *
        ∫ ω, ‖x k ω - seqPrev x k ω‖ ^ 2 ∂μ := by
  have hae := lemma_D1_vfrbs_condExp_bound hn hG hγ0 hγ1 hμp hVFRBS hVR hx_sm hv_sm hx_L2 hv_L2
    xStar k
  have hxp_sm := (stronglyMeasurable_seqPrev hx_sm k).mono (ℱ.le k)
  have hxp_L2 := memLp_seqPrev hx_L2 k
  have hwk_L2 : MemLp (fun ω ↦ finiteSumOp G (x k ω) + v k ω) 2 μ :=
    (memLp_finiteSumOp_of_isAveragedLipschitz hn hG
      ((hx_sm k).mono (ℱ.le k)) (hx_L2 k)).add (hv_L2 k)
  have hwhk_L2 : MemLp (fun ω ↦ finiteSumOp G (seqPrev x k ω) + v k ω) 2 μ :=
    (memLp_finiteSumOp_of_isAveragedLipschitz hn hG hxp_sm hxp_L2).add (hv_L2 k)
  have hdk_L2 : MemLp (fun ω ↦ x k ω - xStar) 2 μ := (hx_L2 k).sub (memLp_const xStar)
  have hin_int : Integrable (fun ω ↦ ⟪finiteSumOp G (x k ω) + v k ω, x k ω - xStar⟫_ℝ) μ :=
    memLp_one_iff_integrable.mp ((innerSL ℝ).memLp_of_bilin 1 hwk_L2 hdk_L2)
  have hdx2_int : Integrable (fun ω ↦ ‖x k ω - seqPrev x k ω‖ ^ 2) μ :=
    ((hx_L2 k).sub hxp_L2).norm.integrable_sq
  have hek_ce_int : Integrable
      (fun ω ↦ μ[fun ω ↦ ‖Stilde k ω - frq (finiteSumOp G) γ x k ω‖ ^ 2 | ℱ k] ω) μ :=
    integrable_condExp
  have hLk_int := integrable_vfrbsL hn hG xStar γ η μp hx_sm hx_L2 hv_L2 k
  have hLk1_ce_int : Integrable (μ[vfrbsL (finiteSumOp G) xStar γ η μp x v (k + 1) | ℱ k]) μ :=
    integrable_condExp
  let t1 : Ω → ℝ := fun ω ↦ 2 * (1 - γ) * η * ⟪finiteSumOp G (x k ω) + v k ω, x k ω - xStar⟫_ℝ
  let t2 : Ω → ℝ := fun ω ↦
    (1 + μp) * (1 - γ) * (2 * γ - 1) * η ^ 2 * ‖finiteSumOp G (x k ω) + v k ω‖ ^ 2
  let t3 : Ω → ℝ := fun ω ↦
    γ * (1 - γ - μp * (3 * γ - 1)) * η ^ 2 * ‖finiteSumOp G (seqPrev x k ω) + v k ω‖ ^ 2
  let t4 : Ω → ℝ := fun ω ↦
    (1 + μp) * η ^ 2 * μ[fun ω ↦ ‖Stilde k ω - frq (finiteSumOp G) γ x k ω‖ ^ 2 | ℱ k] ω
  let t5 : Ω → ℝ := fun ω ↦
    (1 / 2) * (μp - 2 * (1 + μp) * γ * (1 - γ) * L ^ 2 * η ^ 2) * ‖x k ω - seqPrev x k ω‖ ^ 2
  have ht1 : Integrable t1 μ := hin_int.const_mul _
  have ht2 : Integrable t2 μ := hwk_L2.norm.integrable_sq.const_mul _
  have ht3 : Integrable t3 μ := hwhk_L2.norm.integrable_sq.const_mul _
  have ht4 : Integrable t4 μ := hek_ce_int.const_mul _
  have ht5 : Integrable t5 μ := hdx2_int.const_mul _
  have ht12 : Integrable (fun ω ↦ t1 ω + t2 ω) μ := ht1.add ht2
  have ht123 : Integrable (fun ω ↦ t1 ω + t2 ω + t3 ω) μ := ht12.add ht3
  have ht1234 : Integrable (fun ω ↦ t1 ω + t2 ω + t3 ω - t4 ω) μ := ht123.sub ht4
  have hmono := integral_mono_ae (ht1234.add ht5) (hLk_int.sub hLk1_ce_int) hae
  simp only [Pi.add_apply, Pi.sub_apply] at hmono
  rw [integral_sub hLk_int hLk1_ce_int, integral_condExp (ℱ.le k),
    integral_add ht1234 ht5, integral_sub ht123 ht4, integral_add ht12 ht3,
    integral_add ht1 ht2] at hmono
  dsimp only [t1, t2, t3, t4, t5] at hmono
  rw [integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul,
    integral_const_mul, integral_condExp (ℱ.le k)] at hmono
  exact hmono

private theorem integral_vfrbsE_eq {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {n : ℕ} (hn : 0 < n) {G : Fin n → H → H} {L : ℝ} (hG : IsAveragedLipschitz G L)
    {ℱ : Filtration ℕ mΩ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (xStar : H) (γ η μp ρ Chat : ℝ) {x v : ℕ → Ω → H} (Δ : ℕ → ℝ)
    (hx_sm : ∀ j, StronglyMeasurable[ℱ j] (x j))
    (hx_L2 : ∀ j, MemLp (x j) 2 μ) (hv_L2 : ∀ j, MemLp (v j) 2 μ) (k : ℕ) :
    ∫ ω, vfrbsE (finiteSumOp G) xStar γ η L μp ρ Chat x v Δ k ω ∂μ =
      (∫ ω, vfrbsL (finiteSumOp G) xStar γ η μp x v k ω ∂μ) +
      (η ^ 2 * (1 + μp) * (1 - ρ) / ρ) * realSeqPrev Δ k +
      (L ^ 2 * η ^ 2 * Chat * (1 + μp) / ρ) *
        ∫ ω, ‖seqPrev x k ω - seqPrev (seqPrev x) k ω‖ ^ 2 ∂μ := by
  let f1 := vfrbsL (finiteSumOp G) xStar γ η μp x v k
  let f2 : Ω → ℝ := fun _ ↦ (η ^ 2 * (1 + μp) * (1 - ρ) / ρ) * realSeqPrev Δ k
  let f3 : Ω → ℝ := fun ω ↦
    (L ^ 2 * η ^ 2 * Chat * (1 + μp) / ρ) * ‖seqPrev x k ω - seqPrev (seqPrev x) k ω‖ ^ 2
  have hf1 : Integrable f1 μ := integrable_vfrbsL hn hG xStar γ η μp hx_sm hx_L2 hv_L2 k
  have hf2 : Integrable f2 μ := integrable_const _
  have hf3 : Integrable f3 μ :=
    ((memLp_seqPrev hx_L2 k).sub
      (memLp_seqPrev (fun j ↦ memLp_seqPrev hx_L2 j) k)).norm.integrable_sq.const_mul _
  have hf12 : Integrable (fun ω ↦ f1 ω + f2 ω) μ := hf1.add hf2
  have hsum : ∫ ω, vfrbsE (finiteSumOp G) xStar γ η L μp ρ Chat x v Δ k ω ∂μ =
      ∫ ω, (f1 ω + f2 ω + f3 ω) ∂μ := rfl
  rw [hsum, integral_add hf12 hf3, integral_add hf1 hf2]
  dsimp only [f1, f2, f3]
  rw [integral_const, integral_const_mul]
  simp only [probReal_univ, one_smul]

/-- Lemma D.1, second estimate (`le:VROG2_key_bounds`, `eq:VROG4NI_key_est2`):
under $L$-averaged Lipschitz continuity and the $\kappa$-weak Minty variational inequality at
$x^\star$, the expected Lyapunov potential $\mathbb{E}[\mathcal{E}_k]$ satisfies the exact
one-step descent bound of `supp_docs.tex:707-711`. -/
theorem lemma_D1_vfrbs_key_bounds {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {n : ℕ} (hn : 0 < n) {G : Fin n → H → H} {L : ℝ} (hG : IsAveragedLipschitz G L)
    {T : H → Set H} {κ : ℝ} {xStar : H}
    (hWM : IsWeakMintyAt κ (opAdd (ofFun (finiteSumOp G)) T) xStar)
    {γ η μp : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (hη : 0 ≤ η) (hμp : 0 ≤ μp)
    {ℱ : Filtration ℕ mΩ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {x v Stilde : ℕ → Ω → H} {ρ C Chat : ℝ} {Δ : ℕ → ℝ}
    (hVFRBS : IsVFRBSTrajectory (finiteSumOp G) T γ η x v Stilde)
    (hVR : IsUnbiasedVREstimator G γ ℱ μ x Stilde ρ C Chat Δ)
    (hx_sm : ∀ j, StronglyMeasurable[ℱ j] (x j))
    (hv_sm : ∀ j, StronglyMeasurable[ℱ j] (v j))
    (hx_L2 : ∀ j, MemLp (x j) 2 μ) (hv_L2 : ∀ j, MemLp (v j) 2 μ) (k : ℕ) :
    (∫ ω, vfrbsE (finiteSumOp G) xStar γ η L μp ρ Chat x v Δ k ω ∂μ) -
      (∫ ω, vfrbsE (finiteSumOp G) xStar γ η L μp ρ Chat x v Δ (k + 1) ω ∂μ) ≥
    (1 / 2) * (μp - 2 * (1 + μp) * γ * (1 - γ) * L ^ 2 * η ^ 2 -
        2 * L ^ 2 * η ^ 2 * (1 + μp) * (C + Chat) / ρ) *
        (∫ ω, ‖x k ω - seqPrev x k ω‖ ^ 2 ∂μ) +
      γ * (1 - γ - μp * (3 * γ - 1)) * η ^ 2 *
        (∫ ω, ‖finiteSumOp G (seqPrev x k ω) + v k ω‖ ^ 2 ∂μ) +
      (1 - γ) * η * ((1 + μp) * (2 * γ - 1) * η - 2 * κ) *
        (∫ ω, ‖finiteSumOp G (x k ω) + v k ω‖ ^ 2 ∂μ) := by
  have hLbound := lemma_D1_vfrbs_L_bound hn hG hγ0 hγ1 hμp hVFRBS hVR hx_sm hv_sm hx_L2 hv_L2
    xStar k
  have hwk_L2 : MemLp (fun ω ↦ finiteSumOp G (x k ω) + v k ω) 2 μ :=
    (memLp_finiteSumOp_of_isAveragedLipschitz hn hG
      ((hx_sm k).mono (ℱ.le k)) (hx_L2 k)).add (hv_L2 k)
  have hdk_L2 : MemLp (fun ω ↦ x k ω - xStar) 2 μ := (hx_L2 k).sub (memLp_const xStar)
  have hin_int : Integrable (fun ω ↦ ⟪finiteSumOp G (x k ω) + v k ω, x k ω - xStar⟫_ℝ) μ :=
    memLp_one_iff_integrable.mp ((innerSL ℝ).memLp_of_bilin 1 hwk_L2 hdk_L2)
  set Xk := ∫ ω, ‖x k ω - seqPrev x k ω‖ ^ 2 ∂μ
  set Xprev := ∫ ω, ‖seqPrev x k ω - seqPrev (seqPrev x) k ω‖ ^ 2 ∂μ
  set Wk := ∫ ω, ‖finiteSumOp G (x k ω) + v k ω‖ ^ 2 ∂μ
  have hwm_int : -κ * Wk ≤ ∫ ω, ⟪finiteSumOp G (x k ω) + v k ω, x k ω - xStar⟫_ℝ ∂μ := by
    rw [← integral_const_mul]
    refine integral_mono (hwk_L2.norm.integrable_sq.const_mul (-κ)) hin_int fun ω ↦ ?_
    exact (isWeakMintyAt_iff.mp hWM)
      (mem_opAdd_iff.mpr ⟨finiteSumOp G (x k ω), rfl, v k ω,
        (isVFRBSTrajectory_iff.mp hVFRBS).2.1 k ω, rfl⟩)
  have h1mγ : 0 ≤ 1 - γ := by linarith
  have hwm_mul := mul_le_mul_of_nonneg_left hwm_int (by positivity : 0 ≤ 2 * (1 - γ) * η)
  have hcoeff_err : 0 ≤ (1 + μp) * η ^ 2 := by positivity
  have hvar_mul := mul_le_mul_of_nonneg_left (hVR.hvar k) hcoeff_err
  have havg_step : ∀ j : ℕ,
      avgSqIncrement G x μ j ≤ L ^ 2 * ∫ ω, ‖x j ω - seqPrev x j ω‖ ^ 2 ∂μ := by
    intro j
    have hjp_sm := (stronglyMeasurable_seqPrev hx_sm j).mono (ℱ.le j)
    have hjp_L2 := memLp_seqPrev hx_L2 j
    refine hG.avgSqIncrement_le (fun i ↦ ?_) (((hx_L2 j).sub hjp_L2).norm.integrable_sq)
    have h1 := memLp_component_of_isAveragedLipschitz hG i ((hx_sm j).mono (ℱ.le j)) (hx_L2 j)
    have h2 := memLp_component_of_isAveragedLipschitz hG i hjp_sm hjp_L2
    exact (h1.sub h2).norm.integrable_sq
  have hUk_le : avgSqIncrement G x μ k ≤ L ^ 2 * Xk := havg_step k
  have hUprev_le : realSeqPrev (avgSqIncrement G x μ) k ≤ L ^ 2 * Xprev := by
    cases k with
    | zero => simp [Xprev, realSeqPrev_zero, seqPrev_zero]
    | succ m => simp only [Xprev, realSeqPrev_succ, seqPrev_succ]; exact havg_step m
  have hrec : Δ k ≤ (1 - ρ) * realSeqPrev Δ k + C * (L ^ 2 * Xk) + Chat * (L ^ 2 * Xprev) := by
    linarith [hVR.hrec k, mul_le_mul_of_nonneg_left hUk_le hVR.hC_nonneg,
      mul_le_mul_of_nonneg_left hUprev_le hVR.hChat_nonneg]
  have hρ_pos := hVR.hρ_pos
  have hΔ_rearr : Δ k ≤ ((1 - ρ) / ρ) * (realSeqPrev Δ k - Δ k) +
      (Chat * L ^ 2 / ρ) * (Xprev - Xk) + ((C + Chat) * L ^ 2 / ρ) * Xk := by
    have hmul : ρ * Δ k ≤ (1 - ρ) * (realSeqPrev Δ k - Δ k) +
        Chat * L ^ 2 * (Xprev - Xk) + (C + Chat) * L ^ 2 * Xk := by linarith
    have hdiv := div_le_div_of_nonneg_right hmul hρ_pos.le
    rw [mul_div_cancel_left₀ _ hρ_pos.ne'] at hdiv
    have hrhs_eq : ((1 - ρ) * (realSeqPrev Δ k - Δ k) +
          Chat * L ^ 2 * (Xprev - Xk) + (C + Chat) * L ^ 2 * Xk) / ρ =
        ((1 - ρ) / ρ) * (realSeqPrev Δ k - Δ k) +
        (Chat * L ^ 2 / ρ) * (Xprev - Xk) + ((C + Chat) * L ^ 2 / ρ) * Xk := by ring
    linarith
  have hΔ_scaled := mul_le_mul_of_nonneg_left hΔ_rearr hcoeff_err
  have hEk := integral_vfrbsE_eq hn hG xStar γ η μp ρ Chat Δ hx_sm hx_L2 hv_L2 k
  have hEk1 := integral_vfrbsE_eq hn hG xStar γ η μp ρ Chat Δ hx_sm hx_L2 hv_L2 (k + 1)
  simp only [realSeqPrev_succ, seqPrev_succ] at hEk1
  have hcombine :
      (∫ ω, vfrbsE (finiteSumOp G) xStar γ η L μp ρ Chat x v Δ k ω ∂μ) -
        (∫ ω, vfrbsE (finiteSumOp G) xStar γ η L μp ρ Chat x v Δ (k + 1) ω ∂μ) =
      ((∫ ω, vfrbsL (finiteSumOp G) xStar γ η μp x v k ω ∂μ) -
        (∫ ω, vfrbsL (finiteSumOp G) xStar γ η μp x v (k + 1) ω ∂μ)) +
      (η ^ 2 * (1 + μp) * (1 - ρ) / ρ) * (realSeqPrev Δ k - Δ k) +
      (L ^ 2 * η ^ 2 * Chat * (1 + μp) / ρ) * (Xprev - Xk) := by rw [hEk, hEk1]; ring
  have halg1 : (1 + μp) * η ^ 2 * (((1 - ρ) / ρ) * (realSeqPrev Δ k - Δ k) +
        (Chat * L ^ 2 / ρ) * (Xprev - Xk) + ((C + Chat) * L ^ 2 / ρ) * Xk) =
      (η ^ 2 * (1 + μp) * (1 - ρ) / ρ) * (realSeqPrev Δ k - Δ k) +
      (L ^ 2 * η ^ 2 * Chat * (1 + μp) / ρ) * (Xprev - Xk) +
      (L ^ 2 * η ^ 2 * (1 + μp) * (C + Chat) / ρ) * Xk := by ring
  have halg2 : 2 * (1 - γ) * η * (-κ * Wk) +
      (1 + μp) * (1 - γ) * (2 * γ - 1) * η ^ 2 * Wk =
      (1 - γ) * η * ((1 + μp) * (2 * γ - 1) * η - 2 * κ) * Wk := by ring
  have halg3 : (1 / 2) * (μp - 2 * (1 + μp) * γ * (1 - γ) * L ^ 2 * η ^ 2) * Xk -
      (L ^ 2 * η ^ 2 * (1 + μp) * (C + Chat) / ρ) * Xk =
      (1 / 2) * (μp - 2 * (1 + μp) * γ * (1 - γ) * L ^ 2 * η ^ 2 -
          2 * L ^ 2 * η ^ 2 * (1 + μp) * (C + Chat) / ρ) * Xk := by ring
  rw [hcombine]; linarith

/-- Sharpened $k = 0$ descent step for `VFRBS`: setting
$\mathcal{E}_0' := \mathbb{E}[\|x^0 + \gamma\eta(Gx^0 + v^0) - x^\star\|^2]$ avoids applying
`half_norm_sq_sub_le_norm_add_sq` to $x^0 - x^{-1} = 0$, so
$\mathcal{E}_0' - \mathbb{E}[\mathcal{E}_1]$ satisfies the exact $k = 0$ lower bound of
`eq:VROG4NI_key_est2` while $\mathcal{E}_0' \le 2\hat{R}_0^2$ holds exactly. -/
theorem lemma_D1_vfrbs_step_zero_sharp {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {n : ℕ} (hn : 0 < n) {G : Fin n → H → H} {L : ℝ} (hG : IsAveragedLipschitz G L)
    {T : H → Set H} {κ : ℝ} {xStar : H}
    (hWM : IsWeakMintyAt κ (opAdd (ofFun (finiteSumOp G)) T) xStar)
    {γ η μp : ℝ} (hγ1 : γ ≤ 1) (hη : 0 ≤ η) (hμp : 0 ≤ μp)
    {ℱ : Filtration ℕ mΩ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {x v Stilde : ℕ → Ω → H} {ρ C Chat : ℝ} {Δ : ℕ → ℝ}
    (hVFRBS : IsVFRBSTrajectory (finiteSumOp G) T γ η x v Stilde)
    (hVR : IsUnbiasedVREstimator G γ ℱ μ x Stilde ρ C Chat Δ)
    (hx_sm : ∀ j, StronglyMeasurable[ℱ j] (x j))
    (hx_L2 : ∀ j, MemLp (x j) 2 μ) (hv_L2 : ∀ j, MemLp (v j) 2 μ) :
    ((∫ ω, ‖x 0 ω + (γ * η) • (finiteSumOp G (x 0 ω) + v 0 ω) - xStar‖ ^ 2 ∂μ) -
      (∫ ω, vfrbsE (finiteSumOp G) xStar γ η L μp ρ Chat x v Δ 1 ω ∂μ) ≥
    (1 / 2) * (μp - 2 * (1 + μp) * γ * (1 - γ) * L ^ 2 * η ^ 2 -
        2 * L ^ 2 * η ^ 2 * (1 + μp) * (C + Chat) / ρ) *
        (∫ ω, ‖x 0 ω - seqPrev x 0 ω‖ ^ 2 ∂μ) +
      γ * (1 - γ - μp * (3 * γ - 1)) * η ^ 2 *
        (∫ ω, ‖finiteSumOp G (seqPrev x 0 ω) + v 0 ω‖ ^ 2 ∂μ) +
      (1 - γ) * η * ((1 + μp) * (2 * γ - 1) * η - 2 * κ) *
        (∫ ω, ‖finiteSumOp G (x 0 ω) + v 0 ω‖ ^ 2 ∂μ)) ∧
    (∫ ω, ‖x 0 ω + (γ * η) • (finiteSumOp G (x 0 ω) + v 0 ω) - xStar‖ ^ 2 ∂μ) ≤
      2 * vfrbsR0Sq (finiteSumOp G) xStar γ η x v μ := by
  have hw0_L2 : MemLp (fun ω ↦ finiteSumOp G (x 0 ω) + v 0 ω) 2 μ :=
    (memLp_finiteSumOp_of_isAveragedLipschitz hn hG
      ((hx_sm 0).mono (ℱ.le 0)) (hx_L2 0)).add (hv_L2 0)
  have hE0'_int : Integrable
      (fun ω ↦ ‖x 0 ω + (γ * η) • (finiteSumOp G (x 0 ω) + v 0 ω) - xStar‖ ^ 2) μ :=
    (((hx_L2 0).add (hw0_L2.const_smul (γ * η))).sub (memLp_const xStar)).norm.integrable_sq
  have hw02_int := hw0_L2.norm.integrable_sq
  have hd02_int : Integrable (fun ω ↦ ‖x 0 ω - xStar‖ ^ 2) μ :=
    ((hx_L2 0).sub (memLp_const xStar)).norm.integrable_sq
  constructor
  · have hE1 : ∫ ω, vfrbsE (finiteSumOp G) xStar γ η L μp ρ Chat x v Δ 1 ω ∂μ =
        ∫ ω, vfrbsL (finiteSumOp G) xStar γ η μp x v 1 ω ∂μ := by
      rw [integral_vfrbsE_eq hn hG xStar γ η μp ρ Chat Δ hx_sm hx_L2 hv_L2 1]
      simp [realSeqPrev_succ, hVR.delta_zero_eq, seqPrev_succ, seqPrev_zero]
    rw [hE1]
    simp only [seqPrev_zero, sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, integral_zero, mul_zero, zero_add]
    have hL1_int := integrable_vfrbsL hn hG xStar γ η μp hx_sm hx_L2 hv_L2 1
    have hpt : ∀ ω,
        (γ * (1 - γ - μp * (3 * γ - 1)) * η ^ 2 +
          (1 - γ) * η * ((1 + μp) * (2 * γ - 1) * η - 2 * κ)) *
            ‖finiteSumOp G (x 0 ω) + v 0 ω‖ ^ 2 ≤
        ‖x 0 ω + (γ * η) • (finiteSumOp G (x 0 ω) + v 0 ω) - xStar‖ ^ 2 -
          vfrbsL (finiteSumOp G) xStar γ η μp x v 1 ω := by
      intro ω
      have he0 : Stilde 0 ω - frq (finiteSumOp G) γ x 0 ω = 0 := by
        rw [(isVFRBSTrajectory_iff.mp hVFRBS).1 ω, frq_zero, sub_self]
      have hstep := vfrbs_step_rewrite hVFRBS 0 ω
      rw [he0, seqPrev_zero, smul_zero, sub_zero] at hstep
      have hL1a : x 1 ω + (γ * η) • (finiteSumOp G (seqPrev x 1 ω) + v 1 ω) - xStar =
          (x 0 ω - xStar) - ((1 - γ) * η) • (finiteSumOp G (x 0 ω) + v 0 ω) +
            (γ * η) • (finiteSumOp G (x 0 ω) + v 0 ω) - η • (0 : H) := by
        simp only [seqPrev_succ, smul_zero, sub_zero]
        rw [show x 1 ω + (γ * η) • (finiteSumOp G (x 0 ω) + v 1 ω) - xStar =
          (x 1 ω + (γ * η) • (finiteSumOp G (x 0 ω) + v 1 ω)) - xStar from rfl, hstep]; module
      have hL1b : x 1 ω - seqPrev x 1 ω + (γ * η) • (finiteSumOp G (seqPrev x 1 ω) + v 1 ω) =
          -((1 - γ) * η) • (finiteSumOp G (x 0 ω) + v 0 ω) +
            (γ * η) • (finiteSumOp G (x 0 ω) + v 0 ω) - η • (0 : H) := by
        simp only [seqPrev_succ, smul_zero, sub_zero]
        have hsub : x 1 ω - x 0 ω + (γ * η) • (finiteSumOp G (x 0 ω) + v 1 ω) =
            (x 1 ω + (γ * η) • (finiteSumOp G (x 0 ω) + v 1 ω)) - x 0 ω := by module
        rw [hsub, hstep]; module
      have hL0a : x 0 ω + (γ * η) • (finiteSumOp G (x 0 ω) + v 0 ω) - xStar =
          (x 0 ω - xStar) + (γ * η) • (finiteSumOp G (x 0 ω) + v 0 ω) := by module
      have hcore := vfrbs_core_identity γ η μp (x 0 ω - xStar)
        (finiteSumOp G (x 0 ω) + v 0 ω) (finiteSumOp G (x 0 ω) + v 0 ω) 0
      simp only [sub_self, norm_zero, inner_zero_left, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, zero_pow, mul_zero, add_zero, sub_zero] at hcore
      have hwm : -κ * ‖finiteSumOp G (x 0 ω) + v 0 ω‖ ^ 2 ≤
          ⟪finiteSumOp G (x 0 ω) + v 0 ω, x 0 ω - xStar⟫_ℝ :=
        (isWeakMintyAt_iff.mp hWM)
          (mem_opAdd_iff.mpr ⟨finiteSumOp G (x 0 ω), rfl, v 0 ω,
            (isVFRBSTrajectory_iff.mp hVFRBS).2.1 0 ω, rfl⟩)
      have h1mγ : 0 ≤ 1 - γ := by linarith
      have hwm_mul := mul_le_mul_of_nonneg_left hwm (by positivity : 0 ≤ 2 * (1 - γ) * η)
      have hbonus : 0 ≤ μp * γ ^ 2 * η ^ 2 * ‖finiteSumOp G (x 0 ω) + v 0 ω‖ ^ 2 := by positivity
      rw [vfrbsL_apply, hL0a, hL1a, hL1b]; linarith
    have hint := integral_mono (hw02_int.const_mul _) (hE0'_int.sub hL1_int) hpt
    simp only [Pi.sub_apply] at hint
    rw [integral_const_mul, integral_sub hE0'_int hL1_int] at hint; linarith
  · rw [vfrbsR0Sq_apply]
    have hpt : ∀ ω, ‖x 0 ω + (γ * η) • (finiteSumOp G (x 0 ω) + v 0 ω) - xStar‖ ^ 2 ≤
        2 * ‖x 0 ω - xStar‖ ^ 2 +
          (2 * γ ^ 2 * η ^ 2) * ‖finiteSumOp G (x 0 ω) + v 0 ω‖ ^ 2 := by
      intro ω
      have heq : x 0 ω + (γ * η) • (finiteSumOp G (x 0 ω) + v 0 ω) - xStar =
          (x 0 ω - xStar) + (γ * η) • (finiteSumOp G (x 0 ω) + v 0 ω) := by module
      rw [heq]
      have h2 := norm_add_sq_le_two_mul (x 0 ω - xStar) ((γ * η) • (finiteSumOp G (x 0 ω) + v 0 ω))
      rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs] at h2; linarith
    have hint := integral_mono hE0'_int
      ((hd02_int.const_mul 2).add (hw02_int.const_mul (2 * γ ^ 2 * η ^ 2))) hpt
    simp only [Pi.add_apply] at hint
    rw [integral_add (hd02_int.const_mul 2) (hw02_int.const_mul (2 * γ ^ 2 * η ^ 2)),
      integral_const_mul, integral_const_mul] at hint; linarith

end LemmaD1

/-! ### Section 3: Theorem 4.1 (Convergence of VFRBS) -/

section Theorem41

variable {Ω H : Type*}

/-- Nonemptiness equivalence for the `VFRBS` learning-rate interval (`supp_docs.tex:897-898`). -/
theorem vfrbs_step_interval_iff {γ ρ C Chat L κ : ℝ}
    (hγ1 : 1 / 2 < γ) (hγ2 : γ < 1) (hρ : 0 < ρ) (hC : 0 ≤ C) (hChat : 0 ≤ Chat)
    (hL : 0 < L) :
    L * κ < vfrbsDelta γ ρ C Chat ↔
      (3 * γ - 1) * κ / (γ * (2 * γ - 1)) < 1 / (L * Real.sqrt (vfrbsM γ ρ C Chat)) := by
  have hsqM : 0 < Real.sqrt (vfrbsM γ ρ C Chat) :=
    Real.sqrt_pos.mpr (vfrbsM_pos hγ1 hγ2 hρ hC hChat)
  have h1 : 0 < 3 * γ - 1 := by linarith
  have h2 : 0 < γ * (2 * γ - 1) := by
    have : 0 < γ := by linarith
    have : 0 < 2 * γ - 1 := by linarith
    positivity
  rw [vfrbsDelta_def, lt_div_iff₀ (mul_pos h1 hsqM), div_lt_div_iff₀ h2 (mul_pos hL hsqM)]
  constructor <;> intro h <;> nlinarith

/-- Theorem 4.1 (`th:VROG4NI_convergence`, `main_paper.tex:676-701`):
under Assumptions 1.1–1.4 with $\gamma \in (1/2, 1)$, $\kappa \ge 0$, and learning rate
$\frac{(3\gamma - 1)\kappa}{\gamma(2\gamma - 1)} < \eta \le \frac{1}{L\sqrt{M}}$, the `VFRBS`
iterates satisfy for every $K \in \mathbb{N}$:
1. the exact residual convergence bound (`eq:VROG4NI_convergence_bound1`, line 1),
2. the un-divided squared-step bound valid for all $\eta \le \frac{1}{L\sqrt{M}}$, and
3. the divided squared-step bound with the repaired constant `vfrbsTheta2` whenever
   $\eta < \frac{1}{L\sqrt{M}}$. -/
theorem theorem_4_1_vfrbs_convergence {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {n : ℕ} (hn : 0 < n) {G : Fin n → H → H} {L : ℝ} (hL : 0 < L)
    (hG : IsAveragedLipschitz G L)
    {T : H → Set H} {κ : ℝ} (hκ : 0 ≤ κ) {xStar : H}
    (hWM : IsWeakMintyAt κ (opAdd (ofFun (finiteSumOp G)) T) xStar)
    {γ η : ℝ} (hγ1 : 1 / 2 < γ) (hγ2 : γ < 1)
    {ℱ : Filtration ℕ mΩ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {x v Stilde : ℕ → Ω → H} {ρ C Chat : ℝ} {Δ : ℕ → ℝ}
    (hVFRBS : IsVFRBSTrajectory (finiteSumOp G) T γ η x v Stilde)
    (hVR : IsUnbiasedVREstimator G γ ℱ μ x Stilde ρ C Chat Δ)
    (hη_lo : (3 * γ - 1) * κ / (γ * (2 * γ - 1)) < η)
    (hη_hi : η ≤ 1 / (L * Real.sqrt (vfrbsM γ ρ C Chat)))
    (hx_sm : ∀ j, StronglyMeasurable[ℱ j] (x j))
    (hv_sm : ∀ j, StronglyMeasurable[ℱ j] (v j))
    (hx_L2 : ∀ j, MemLp (x j) 2 μ) (hv_L2 : ∀ j, MemLp (v j) 2 μ) (K : ℕ) :
    ((K + 1 : ℝ)⁻¹ * ∑ k ∈ Finset.range (K + 1),
        ∫ ω, ‖finiteSumOp G (x k ω) + v k ω‖ ^ 2 ∂μ ≤
      vfrbsTheta1 γ κ η * vfrbsR0Sq (finiteSumOp G) xStar γ η x v μ /
        (η ^ 2 * (K + 1 : ℝ))) ∧
    ((1 - vfrbsM γ ρ C Chat * L ^ 2 * η ^ 2) *
      ((K + 1 : ℝ)⁻¹ * ∑ k ∈ Finset.range (K + 1),
        ∫ ω, ‖x k ω - seqPrev x k ω‖ ^ 2 ∂μ) ≤
      (4 * (3 * γ - 1) / (1 - γ)) * vfrbsR0Sq (finiteSumOp G) xStar γ η x v μ /
        (K + 1 : ℝ)) ∧
    (η < 1 / (L * Real.sqrt (vfrbsM γ ρ C Chat)) →
      (K + 1 : ℝ)⁻¹ * ∑ k ∈ Finset.range (K + 1),
          ∫ ω, ‖x k ω - seqPrev x k ω‖ ^ 2 ∂μ ≤
        vfrbsTheta2 γ (vfrbsM γ ρ C Chat) L η *
          vfrbsR0Sq (finiteSumOp G) xStar γ η x v μ / (K + 1 : ℝ)) := by
  set M := vfrbsM γ ρ C Chat with hM_def
  set μp : ℝ := (1 - γ) / (3 * γ - 1) with hμp_def
  have h1mγ : 0 < 1 - γ := by linarith
  have h3γ : 0 < 3 * γ - 1 := by linarith
  have h2γ : 0 < 2 * γ - 1 := by linarith
  have hγ_pos : 0 < γ := by linarith
  have hμp_pos : 0 < μp := div_pos h1mγ h3γ
  have hM_pos : 0 < M := vfrbsM_pos hγ1 hγ2 hVR.hρ_pos hVR.hC_nonneg hVR.hChat_nonneg
  have hη_pos : 0 < η := by
    have : 0 ≤ (3 * γ - 1) * κ / (γ * (2 * γ - 1)) := by positivity
    linarith
  have hgap : 0 < γ * (2 * γ - 1) * η - (3 * γ - 1) * κ := by
    linarith [(div_lt_iff₀ (mul_pos hγ_pos h2γ)).mp hη_lo]
  have hMLη : M * L ^ 2 * η ^ 2 ≤ 1 := by
    have hsqM : 0 < Real.sqrt M := Real.sqrt_pos.mpr hM_pos
    have h1 : L * Real.sqrt M * η ≤ 1 := by linarith [(le_div_iff₀ (mul_pos hL hsqM)).mp hη_hi]
    have h2 : (L * Real.sqrt M * η) ^ 2 ≤ 1 ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
    rw [mul_pow, mul_pow, Real.sq_sqrt hM_pos.le, one_pow] at h2; linarith
  have hc1_eq : (1 / 2) * (μp - 2 * (1 + μp) * γ * (1 - γ) * L ^ 2 * η ^ 2 -
      2 * L ^ 2 * η ^ 2 * (1 + μp) * (C + Chat) / ρ) =
      (1 - γ) * (1 - M * L ^ 2 * η ^ 2) / (2 * (3 * γ - 1)) := by
    rw [hM_def, vfrbsM_def, hμp_def]
    have hρne : ρ ≠ 0 := hVR.hρ_pos.ne'
    have h1ne : 1 - γ ≠ 0 := h1mγ.ne'
    have h3ne : 3 * γ - 1 ≠ 0 := h3γ.ne'
    have h3ne' : γ * 3 - 1 ≠ 0 := by linarith
    field_simp
    ring
  have hc2_eq : γ * (1 - γ - μp * (3 * γ - 1)) * η ^ 2 = 0 := by
    rw [hμp_def]
    have h3ne : 3 * γ - 1 ≠ 0 := h3γ.ne'
    have h3ne' : γ * 3 - 1 ≠ 0 := by linarith
    field_simp
    ring
  have hc3_eq : (1 - γ) * η * ((1 + μp) * (2 * γ - 1) * η - 2 * κ) =
      2 * (1 - γ) * η * (γ * (2 * γ - 1) * η - (3 * γ - 1) * κ) / (3 * γ - 1) := by
    rw [hμp_def]
    have h3ne : 3 * γ - 1 ≠ 0 := h3γ.ne'
    have h3ne' : γ * 3 - 1 ≠ 0 := by linarith
    field_simp
    ring
  let Φ : ℕ → ℝ := fun k ↦ match k with
    | 0 => ∫ ω, ‖x 0 ω + (γ * η) • (finiteSumOp G (x 0 ω) + v 0 ω) - xStar‖ ^ 2 ∂μ
    | m + 1 => ∫ ω, vfrbsE (finiteSumOp G) xStar γ η L μp ρ Chat x v Δ (m + 1) ω ∂μ
  let c1 : ℝ := (1 - γ) * (1 - M * L ^ 2 * η ^ 2) / (2 * (3 * γ - 1))
  let c3 : ℝ := 2 * (1 - γ) * η * (γ * (2 * γ - 1) * η - (3 * γ - 1) * κ) / (3 * γ - 1)
  have hstep : ∀ k : ℕ,
      c1 * (∫ ω, ‖x k ω - seqPrev x k ω‖ ^ 2 ∂μ) +
        c3 * (∫ ω, ‖finiteSumOp G (x k ω) + v k ω‖ ^ 2 ∂μ) ≤ Φ k - Φ (k + 1) := by
    intro k
    cases k with
    | zero =>
      have h0 := (lemma_D1_vfrbs_step_zero_sharp hn hG hWM hγ2.le hη_pos.le hμp_pos.le
        hVFRBS hVR hx_sm hx_L2 hv_L2).1
      rw [hc1_eq, hc2_eq, hc3_eq, zero_mul, add_zero] at h0; exact h0
    | succ m =>
      have hm := lemma_D1_vfrbs_key_bounds hn hG hWM hγ_pos.le hγ2.le hη_pos.le hμp_pos.le
        hVFRBS hVR hx_sm hv_sm hx_L2 hv_L2 (m + 1)
      rw [hc1_eq, hc2_eq, hc3_eq, zero_mul, add_zero] at hm; exact hm
  have hsum_le :
      c1 * (∑ k ∈ Finset.range (K + 1), ∫ ω, ‖x k ω - seqPrev x k ω‖ ^ 2 ∂μ) +
        c3 * (∑ k ∈ Finset.range (K + 1), ∫ ω, ‖finiteSumOp G (x k ω) + v k ω‖ ^ 2 ∂μ) ≤
      Φ 0 - Φ (K + 1) := by
    have h1 := Finset.sum_le_sum (s := Finset.range (K + 1)) fun k _ ↦ hstep k
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      Finset.sum_range_sub' Φ (K + 1)] at h1; exact h1
  have hΦK_nonneg : 0 ≤ Φ (K + 1) :=
    integral_nonneg fun ω ↦ vfrbsE_nonneg (finiteSumOp G) xStar γ η L hμp_pos.le hVR.hρ_pos
      hVR.hρ_le hVR.hChat_nonneg x v hVR.hΔ_nonneg (K + 1) ω
  have hΦ0_le : Φ 0 ≤ 2 * vfrbsR0Sq (finiteSumOp G) xStar γ η x v μ :=
    (lemma_D1_vfrbs_step_zero_sharp hn hG hWM hγ2.le hη_pos.le hμp_pos.le
      hVFRBS hVR hx_sm hx_L2 hv_L2).2
  set Sdx := ∑ k ∈ Finset.range (K + 1), ∫ ω, ‖x k ω - seqPrev x k ω‖ ^ 2 ∂μ
  set Sw := ∑ k ∈ Finset.range (K + 1), ∫ ω, ‖finiteSumOp G (x k ω) + v k ω‖ ^ 2 ∂μ
  set R0 := vfrbsR0Sq (finiteSumOp G) xStar γ η x v μ
  have hmaster : c1 * Sdx + c3 * Sw ≤ 2 * R0 := by linarith
  have hSdx : 0 ≤ Sdx := Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _
  have hSw : 0 ≤ Sw := Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _
  have hc1_nonneg : 0 ≤ c1 := by
    have : 0 ≤ 1 - M * L ^ 2 * η ^ 2 := by linarith
    positivity
  have hc3_pos : 0 < c3 := by positivity
  have hK1_pos : (0 : ℝ) < (K + 1 : ℝ) := by positivity
  have hbound2 : (1 - M * L ^ 2 * η ^ 2) * ((K + 1 : ℝ)⁻¹ * Sdx) ≤
      (4 * (3 * γ - 1) / (1 - γ)) * R0 / (K + 1 : ℝ) := by
    have h1 : c1 * Sdx ≤ 2 * R0 := by linarith [mul_nonneg hc3_pos.le hSw]
    have h2 := mul_le_mul_of_nonneg_left h1
      (by positivity : 0 ≤ 2 * (3 * γ - 1) / ((1 - γ) * (K + 1 : ℝ)))
    have hlhs : 2 * (3 * γ - 1) / ((1 - γ) * (K + 1 : ℝ)) * (c1 * Sdx) =
        (1 - M * L ^ 2 * η ^ 2) * ((K + 1 : ℝ)⁻¹ * Sdx) := by
      dsimp only [c1]; field_simp [h1mγ.ne', h3γ.ne', hK1_pos.ne']
    have hrhs : 2 * (3 * γ - 1) / ((1 - γ) * (K + 1 : ℝ)) * (2 * R0) =
        (4 * (3 * γ - 1) / (1 - γ)) * R0 / (K + 1 : ℝ) := by
      field_simp [h1mγ.ne', hK1_pos.ne']; ring
    linarith
  refine ⟨?_, hbound2, ?_⟩
  · have h1 : c3 * Sw ≤ 2 * R0 := by linarith [mul_nonneg hc1_nonneg hSdx]
    have h2 := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr (mul_pos hK1_pos hc3_pos).le)
    have hlhs : ((K + 1 : ℝ) * c3)⁻¹ * (c3 * Sw) = (K + 1 : ℝ)⁻¹ * Sw := by
      field_simp [hK1_pos.ne', hc3_pos.ne']
    have hrhs : ((K + 1 : ℝ) * c3)⁻¹ * (2 * R0) =
        vfrbsTheta1 γ κ η * R0 / (η ^ 2 * (K + 1 : ℝ)) := by
      rw [vfrbsTheta1_def]; dsimp only [c3]
      field_simp [hK1_pos.ne', h1mγ.ne', h3γ.ne', hη_pos.ne', hgap.ne']
    linarith
  · intro hη_strict
    have hsqM : 0 < Real.sqrt M := Real.sqrt_pos.mpr hM_pos
    have h1 : L * Real.sqrt M * η < 1 := by
      linarith [(lt_div_iff₀ (mul_pos hL hsqM)).mp hη_strict]
    have h2 : (L * Real.sqrt M * η) ^ 2 < 1 ^ 2 := by
      nlinarith [mul_nonneg (mul_nonneg hL.le hsqM.le) hη_pos.le]
    rw [mul_pow, mul_pow, Real.sq_sqrt hM_pos.le, one_pow] at h2
    have hpos : 0 < 1 - M * L ^ 2 * η ^ 2 := by linarith
    have hdiv := div_le_div_of_nonneg_right hbound2 hpos.le
    rw [mul_div_cancel_left₀ _ hpos.ne'] at hdiv
    have hrhs : (4 * (3 * γ - 1) / (1 - γ)) * vfrbsR0Sq (finiteSumOp G) xStar γ η x v μ /
        (K + 1 : ℝ) / (1 - M * L ^ 2 * η ^ 2) =
        vfrbsTheta2 γ M L η * vfrbsR0Sq (finiteSumOp G) xStar γ η x v μ / (K + 1 : ℝ) := by
      rw [vfrbsTheta2_def]; field_simp [h1mγ.ne', hK1_pos.ne', hpos.ne']
    linarith

end Theorem41

/-! ### Section 4: Corollaries 4.2 & 4.3 (SVRG and SAGA Complexity) -/

section Corollaries42And43

variable {Ω H : Type*}

/-- Helper: from $M \le (b / (a c))^2$ with positive quantities, deduce
$(a / b) c / L \le 1 / (L \sqrt{M})$. -/
private theorem step_lower_of_M_le_sq {a b c L M : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hL : 0 < L) (hM : 0 < M)
    (hM_le : M ≤ (b / (a * c)) ^ 2) :
    (a / b) * c / L ≤ 1 / (L * Real.sqrt M) := by
  have hsqM_pos : 0 < Real.sqrt M := Real.sqrt_pos.mpr hM
  have hsqM_le : Real.sqrt M ≤ b / (a * c) := by
    rw [← Real.sqrt_sq (by positivity : 0 ≤ b / (a * c))]
    exact Real.sqrt_le_sqrt hM_le
  rw [div_le_div_iff₀ hL (mul_pos hL hsqM_pos)]
  have hmul := mul_le_mul_of_nonneg_left hsqM_le (by positivity : 0 ≤ L * ((a / b) * c))
  have hlhs : (a / b) * c * (L * Real.sqrt M) = L * ((a / b) * c) * Real.sqrt M := by ring
  have hrhs : L * ((a / b) * c) * (b / (a * c)) = 1 * L := by
    field_simp [ha.ne', hb.ne', hc.ne']
  linarith

/-- Sharp SVRG step-size lower bound (`supp_docs.tex:931-932`):
$\frac{\sqrt{1-\gamma}}{2\sqrt{\gamma(8 + \gamma + 7\gamma^2)}} \frac{\sqrt{b}\, p}{L}
\le \frac{1}{L\sqrt{M}}$ whenever $\gamma \in (1/2, 1)$ and $b p^2 \le 1$. -/
theorem vfrbs_svrg_eta_lower_sharp {γ L p : ℝ} {b : ℕ}
    (hγ1 : 1 / 2 < γ) (hγ2 : γ < 1) (hL : 0 < L)
    (hb : 0 < b) (hp_pos : 0 < p) (hp_le : p ≤ 1) (hbp : (b : ℝ) * p ^ 2 ≤ 1) :
    (Real.sqrt (1 - γ) / (2 * Real.sqrt (γ * (8 + γ + 7 * γ ^ 2)))) *
      Real.sqrt (b : ℝ) * p / L ≤
    1 / (L * Real.sqrt (vfrbsM γ (p / 2)
      ((4 - 6 * p + 3 * p ^ 2) / ((b : ℝ) * p))
      (2 * γ ^ 2 * (2 - 3 * p + p ^ 2) / ((b : ℝ) * p)))) := by
  set ρ := p / 2
  set C := (4 - 6 * p + 3 * p ^ 2) / ((b : ℝ) * p)
  set Chat := 2 * γ ^ 2 * (2 - 3 * p + p ^ 2) / ((b : ℝ) * p)
  have h1mγ : 0 < 1 - γ := by linarith
  have hγ_pos : 0 < γ := by linarith
  have hbR : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb
  have hbp_pos : 0 < (b : ℝ) * p ^ 2 := by positivity
  have hChat_num : 0 ≤ 2 - 3 * p + p ^ 2 := by nlinarith
  have hM_pos : 0 < vfrbsM γ ρ C Chat :=
    vfrbsM_pos hγ1 hγ2 (by positivity) (div_nonneg (by nlinarith) (by positivity))
      (div_nonneg (by positivity) (by positivity))
  have hΛ : (C + Chat) / ρ ≤ 8 * (1 + γ ^ 2) / ((b : ℝ) * p ^ 2) := by
    have hnum_le : 2 * (4 - 6 * p + 3 * p ^ 2) + 4 * γ ^ 2 * (2 - 3 * p + p ^ 2) ≤
        8 * (1 + γ ^ 2) := by
      have : 0 ≤ p * (6 + 8 * γ ^ 2 + (6 + 4 * γ ^ 2) * (1 - p)) := by
        have : 0 ≤ 1 - p := by linarith
        positivity
      linarith
    have heq : (C + Chat) / ρ =
        (2 * (4 - 6 * p + 3 * p ^ 2) + 4 * γ ^ 2 * (2 - 3 * p + p ^ 2)) / ((b : ℝ) * p ^ 2) := by
      dsimp only [C, Chat, ρ]; field_simp [hbR.ne', hp_pos.ne']; ring
    rw [heq]; exact div_le_div_of_nonneg_right hnum_le hbp_pos.le
  have hM_le : vfrbsM γ ρ C Chat ≤
      4 * γ * (8 + γ + 7 * γ ^ 2) / ((1 - γ) * ((b : ℝ) * p ^ 2)) := by
    rw [vfrbsM_def]
    have h1 := mul_le_mul_of_nonneg_left hΛ (by positivity : 0 ≤ 4 * γ / (1 - γ))
    have h2 : 4 * γ ^ 2 ≤ 4 * γ ^ 2 / ((b : ℝ) * p ^ 2) := by rw [le_div_iff₀ hbp_pos]; nlinarith
    have h3 : 4 * γ ^ 2 / ((b : ℝ) * p ^ 2) +
        (4 * γ / (1 - γ)) * (8 * (1 + γ ^ 2) / ((b : ℝ) * p ^ 2)) =
        4 * γ * (8 + γ + 7 * γ ^ 2) / ((1 - γ) * ((b : ℝ) * p ^ 2)) := by
      field_simp [h1mγ.ne', hbp_pos.ne']; ring
    linarith
  have hden_pos : 0 < 8 + γ + 7 * γ ^ 2 := by positivity
  have hsq : vfrbsM γ ρ C Chat ≤
      (2 * Real.sqrt (γ * (8 + γ + 7 * γ ^ 2)) /
        (Real.sqrt (1 - γ) * (Real.sqrt (b : ℝ) * p))) ^ 2 := by
    rw [div_pow, mul_pow, mul_pow, mul_pow, Real.sq_sqrt (mul_nonneg hγ_pos.le hden_pos.le),
      Real.sq_sqrt h1mγ.le, Real.sq_sqrt hbR.le]
    convert hM_le using 1; ring
  have hres := step_lower_of_M_le_sq (Real.sqrt_pos.mpr h1mγ)
    (mul_pos two_pos (Real.sqrt_pos.mpr (mul_pos hγ_pos hden_pos)))
    (mul_pos (Real.sqrt_pos.mpr hbR) hp_pos) hL hM_pos hsq
  simpa only [mul_assoc] using hres

/-- Paper's SVRG step-size lower bound (`main_paper.tex:717`) with
$\sigma = \frac{\sqrt{1-\gamma}}{2\sqrt{8 + \gamma + 7\gamma^2}}$. -/
theorem vfrbs_svrg_eta_lower {γ L p : ℝ} {b : ℕ}
    (hγ1 : 1 / 2 < γ) (hγ2 : γ < 1) (hL : 0 < L)
    (hb : 0 < b) (hp_pos : 0 < p) (hp_le : p ≤ 1) (hbp : (b : ℝ) * p ^ 2 ≤ 1) :
    (Real.sqrt (1 - γ) / (2 * Real.sqrt (8 + γ + 7 * γ ^ 2))) *
      Real.sqrt (b : ℝ) * p / L ≤
    1 / (L * Real.sqrt (vfrbsM γ (p / 2)
      ((4 - 6 * p + 3 * p ^ 2) / ((b : ℝ) * p))
      (2 * γ ^ 2 * (2 - 3 * p + p ^ 2) / ((b : ℝ) * p)))) := by
  have hγ_pos : 0 < γ := by linarith
  have hden_pos : 0 < 8 + γ + 7 * γ ^ 2 := by positivity
  have hσ_le : Real.sqrt (1 - γ) / (2 * Real.sqrt (8 + γ + 7 * γ ^ 2)) ≤
      Real.sqrt (1 - γ) / (2 * Real.sqrt (γ * (8 + γ + 7 * γ ^ 2))) :=
    div_le_div_of_nonneg_left (Real.sqrt_nonneg _)
      (mul_pos two_pos (Real.sqrt_pos.mpr (mul_pos hγ_pos hden_pos)))
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by nlinarith)) two_pos.le)
  exact (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hσ_le (Real.sqrt_nonneg _)) hp_pos.le)
    hL.le).trans (vfrbs_svrg_eta_lower_sharp hγ1 hγ2 hL hb hp_pos hp_le hbp)

/-- Corollary 4.2 (`co:VROG2_SVRG_convergence1_v2`, `main_paper.tex:715-729`,
`supp_docs.tex:925-951`): step-size lower bounds, sublinear convergence bound
`eq:svrg_bound_for_NI`, and iteration / oracle complexity bounds for `VFRBS` with the SVRG
estimator. -/
theorem corollary_4_2_vfrbs_svrg {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {n b : ℕ} (hn : 0 < n) (hb : 0 < b) {G : Fin n → H → H} {L : ℝ} (hL : 0 < L)
    (hG : IsAveragedLipschitz G L)
    {T : H → Set H} {κ : ℝ} (hκ : 0 ≤ κ) {xStar : H}
    (hWM : IsWeakMintyAt κ (opAdd (ofFun (finiteSumOp G)) T) xStar)
    {γ p : ℝ} (hγ1 : 1 / 2 < γ) (hγ2 : γ < 1)
    (hp_pos : 0 < p) (hp_le : p ≤ 1) (hbp : (b : ℝ) * p ^ 2 ≤ 1)
    {ℱ : Filtration ℕ mΩ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {x v Stilde : ℕ → Ω → H} {Δ : ℕ → ℝ}
    (let_ρ : ℝ) (hρ_eq : let_ρ = p / 2)
    (let_C : ℝ) (hC_eq : let_C = (4 - 6 * p + 3 * p ^ 2) / ((b : ℝ) * p))
    (let_Chat : ℝ) (hChat_eq : let_Chat = 2 * γ ^ 2 * (2 - 3 * p + p ^ 2) / ((b : ℝ) * p))
    (hLκ : L * κ < vfrbsDelta γ let_ρ let_C let_Chat)
    (η : ℝ) (hη_eq : η = 1 / (L * Real.sqrt (vfrbsM γ let_ρ let_C let_Chat)))
    (hVFRBS : IsVFRBSTrajectory (finiteSumOp G) T γ η x v Stilde)
    (hVR : IsUnbiasedVREstimator G γ ℱ μ x Stilde let_ρ let_C let_Chat Δ)
    (hx_sm : ∀ j, StronglyMeasurable[ℱ j] (x j))
    (hv_sm : ∀ j, StronglyMeasurable[ℱ j] (v j))
    (hx_L2 : ∀ j, MemLp (x j) 2 μ) (hv_L2 : ∀ j, MemLp (v j) 2 μ) :
    let σ := Real.sqrt (1 - γ) / (2 * Real.sqrt (8 + γ + 7 * γ ^ 2))
    let σ_sharp := Real.sqrt (1 - γ) / (2 * Real.sqrt (γ * (8 + γ + 7 * γ ^ 2)))
    let R0Sq := vfrbsR0Sq (finiteSumOp G) xStar γ η x v μ
    let Γ := vfrbsTheta1 γ κ η / σ ^ 2
    (σ * Real.sqrt (b : ℝ) * p / L ≤ η ∧ σ_sharp * Real.sqrt (b : ℝ) * p / L ≤ η) ∧
    (∀ K : ℕ, (K + 1 : ℝ)⁻¹ * ∑ k ∈ Finset.range (K + 1),
        ∫ ω, ‖finiteSumOp G (x k ω) + v k ω‖ ^ 2 ∂μ ≤
      vfrbsTheta1 γ κ η * L ^ 2 * R0Sq / (σ ^ 2 * (b : ℝ) * p ^ 2 * (K + 1 : ℝ))) ∧
    (∀ ε : ℝ, 0 < ε →
      let K := Nat.floor (Γ * L ^ 2 * R0Sq / ((b : ℝ) * p ^ 2 * ε ^ 2))
      ((K + 1 : ℝ)⁻¹ * ∑ k ∈ Finset.range (K + 1),
          ∫ ω, ‖finiteSumOp G (x k ω) + v k ω‖ ^ 2 ∂μ ≤ ε ^ 2) ∧
      ((n : ℝ) + (K : ℝ) * ((n : ℝ) * p + 3 * (b : ℝ)) ≤
        (n : ℝ) + (Γ * L ^ 2 * R0Sq / ε ^ 2) *
          ((n : ℝ) / ((b : ℝ) * p) + 3 / p ^ 2)) ∧
      (∀ m : ℕ, 0 < m → n = m ^ 3 → b = m ^ 2 → p = (m : ℝ)⁻¹ →
        K = Nat.floor (Γ * L ^ 2 * R0Sq / ε ^ 2) ∧
        n + K * (4 * m ^ 2) ≤
          n + Nat.floor (4 * Γ * L ^ 2 * R0Sq * ((m : ℝ) ^ 2) / ε ^ 2))) := by
  subst hρ_eq hC_eq hChat_eq hη_eq
  set σ := Real.sqrt (1 - γ) / (2 * Real.sqrt (8 + γ + 7 * γ ^ 2))
  set σ_sharp := Real.sqrt (1 - γ) / (2 * Real.sqrt (γ * (8 + γ + 7 * γ ^ 2)))
  set η := 1 / (L * Real.sqrt (vfrbsM γ (p / 2)
    ((4 - 6 * p + 3 * p ^ 2) / ((b : ℝ) * p))
    (2 * γ ^ 2 * (2 - 3 * p + p ^ 2) / ((b : ℝ) * p))))
  set R0Sq := vfrbsR0Sq (finiteSumOp G) xStar γ η x v μ
  set Γ := vfrbsTheta1 γ κ η / σ ^ 2
  have h1mγ : 0 < 1 - γ := by linarith
  have hγ_pos : 0 < γ := by linarith
  have h2γ : 0 < 2 * γ - 1 := by linarith
  have h3γ : 0 < 3 * γ - 1 := by linarith
  have hbR : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb
  have hσ_pos : 0 < σ := by
    have : 0 < 8 + γ + 7 * γ ^ 2 := by positivity
    positivity
  have hη_lower := vfrbs_svrg_eta_lower hγ1 hγ2 hL hb hp_pos hp_le hbp
  have hη_lower_sharp := vfrbs_svrg_eta_lower_sharp hγ1 hγ2 hL hb hp_pos hp_le hbp
  have hη_lo :=
    (vfrbs_step_interval_iff hγ1 hγ2 hVR.hρ_pos hVR.hC_nonneg hVR.hChat_nonneg hL).mp hLκ
  have hη_pos : 0 < η := by
    have : 0 ≤ (3 * γ - 1) * κ / (γ * (2 * γ - 1)) := by positivity
    linarith
  have hgap : 0 < γ * (2 * γ - 1) * η - (3 * γ - 1) * κ := by
    linarith [(div_lt_iff₀ (mul_pos hγ_pos h2γ)).mp hη_lo]
  have hΘ1_pos : 0 < vfrbsTheta1 γ κ η := by rw [vfrbsTheta1_def]; positivity
  have hR0_nonneg : 0 ≤ R0Sq := vfrbsR0Sq_nonneg _ _ _ _ _ _ _
  have hΓ_pos : 0 < Γ := by positivity
  have hconv : ∀ K : ℕ, (K + 1 : ℝ)⁻¹ * ∑ k ∈ Finset.range (K + 1),
      ∫ ω, ‖finiteSumOp G (x k ω) + v k ω‖ ^ 2 ∂μ ≤
      vfrbsTheta1 γ κ η * L ^ 2 * R0Sq / (σ ^ 2 * (b : ℝ) * p ^ 2 * (K + 1 : ℝ)) := by
    intro K
    have h41 := (theorem_4_1_vfrbs_convergence hn hL hG hκ hWM hγ1 hγ2 hVFRBS hVR
      hη_lo le_rfl hx_sm hv_sm hx_L2 hv_L2 K).1
    have hsq_le : σ ^ 2 * (b : ℝ) * p ^ 2 / L ^ 2 ≤ η ^ 2 := by
      have h := pow_le_pow_left₀ (by positivity : 0 ≤ σ * Real.sqrt (b : ℝ) * p / L) hη_lower 2
      rw [div_pow, mul_pow, mul_pow, Real.sq_sqrt hbR.le] at h; exact h
    have hK1_pos : (0 : ℝ) < (K + 1 : ℝ) := by positivity
    have hdiv := div_le_div_of_nonneg_left (mul_nonneg hΘ1_pos.le hR0_nonneg)
      (by positivity : 0 < (σ ^ 2 * (b : ℝ) * p ^ 2 / L ^ 2) * (K + 1 : ℝ))
      (mul_le_mul_of_nonneg_right hsq_le hK1_pos.le)
    have hrhs_eq : vfrbsTheta1 γ κ η * R0Sq / ((σ ^ 2 * (b : ℝ) * p ^ 2 / L ^ 2) * (K + 1 : ℝ)) =
        vfrbsTheta1 γ κ η * L ^ 2 * R0Sq / (σ ^ 2 * (b : ℝ) * p ^ 2 * (K + 1 : ℝ)) := by
      field_simp [hL.ne', hσ_pos.ne', hbR.ne', hp_pos.ne', hK1_pos.ne']
    exact h41.trans (hdiv.trans_eq hrhs_eq)
  refine ⟨⟨hη_lower, hη_lower_sharp⟩, hconv, ?_⟩
  intro ε hε
  set K := Nat.floor (Γ * L ^ 2 * R0Sq / ((b : ℝ) * p ^ 2 * ε ^ 2))
  have hK_lt : Γ * L ^ 2 * R0Sq / ((b : ℝ) * p ^ 2 * ε ^ 2) < (K : ℝ) + 1 :=
    Nat.lt_floor_add_one _
  have hK_le : (K : ℝ) ≤ Γ * L ^ 2 * R0Sq / ((b : ℝ) * p ^ 2 * ε ^ 2) :=
    Nat.floor_le (by positivity)
  refine ⟨?_, ?_, ?_⟩
  · have h1 := hconv K
    have hK1_pos : (0 : ℝ) < (K + 1 : ℝ) := by positivity
    have h2 : vfrbsTheta1 γ κ η * L ^ 2 * R0Sq / (σ ^ 2 * (b : ℝ) * p ^ 2 * (K + 1 : ℝ)) =
        Γ * L ^ 2 * R0Sq / ((b : ℝ) * p ^ 2 * (K + 1 : ℝ)) := by
      dsimp only [Γ]; field_simp [hσ_pos.ne', hbR.ne', hp_pos.ne', hK1_pos.ne']
    rw [h2] at h1
    refine h1.trans ((div_le_iff₀ (by positivity)).mpr ?_)
    linarith [(div_lt_iff₀ (by positivity : 0 < (b : ℝ) * p ^ 2 * ε ^ 2)).mp hK_lt]
  · have hmul := mul_le_mul_of_nonneg_right hK_le (by positivity : 0 ≤ (n : ℝ) * p + 3 * (b : ℝ))
    have heq : Γ * L ^ 2 * R0Sq / ((b : ℝ) * p ^ 2 * ε ^ 2) * ((n : ℝ) * p + 3 * (b : ℝ)) =
        (Γ * L ^ 2 * R0Sq / ε ^ 2) * ((n : ℝ) / ((b : ℝ) * p) + 3 / p ^ 2) := by
      field_simp [hbR.ne', hp_pos.ne', hε.ne']
    linarith
  · intro m hm _ hb_eq hp_eq
    have hmR : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
    have hbp1 : (b : ℝ) * p ^ 2 = 1 := by rw [hb_eq, hp_eq]; push_cast; field_simp [hmR.ne']
    refine ⟨by dsimp only [K]; rw [hbp1, one_mul], Nat.add_le_add_left (Nat.le_floor ?_) n⟩
    rw [hbp1, one_mul] at hK_le
    have hmul := mul_le_mul_of_nonneg_right hK_le (by positivity : 0 ≤ (4 * (m : ℝ) ^ 2))
    have hlhs : ((K * (4 * m ^ 2) : ℕ) : ℝ) = (K : ℝ) * (4 * (m : ℝ) ^ 2) := by push_cast; ring
    have hrhs : Γ * L ^ 2 * R0Sq / ε ^ 2 * (4 * (m : ℝ) ^ 2) =
        4 * Γ * L ^ 2 * R0Sq * (m : ℝ) ^ 2 / ε ^ 2 := by ring
    linarith

/-- Sharp SAGA step-size lower bound using $2b^2 + 4(1+\gamma^2)(n-b)(2n+b) \le 8(1+\gamma^2)n^2$:
$\frac{\sqrt{1-\gamma}}{2\sqrt{\gamma(8 + \gamma + 7\gamma^2)}} \frac{b\sqrt{b}}{n L}
\le \frac{1}{L\sqrt{M}}$ whenever $\gamma \in (1/2, 1)$, $1 \le b$, and $b^3 \le n^2$. -/
theorem vfrbs_saga_eta_lower_sharp {γ L : ℝ} {n b : ℕ}
    (hγ1 : 1 / 2 < γ) (hγ2 : γ < 1) (hL : 0 < L)
    (hn : 0 < n) (hb1 : 1 ≤ b) (hbn : (b : ℝ) ^ 3 ≤ (n : ℝ) ^ 2) :
    (Real.sqrt (1 - γ) / (2 * Real.sqrt (γ * (8 + γ + 7 * γ ^ 2)))) *
      ((b : ℝ) * Real.sqrt (b : ℝ)) / ((n : ℝ) * L) ≤
    1 / (L * Real.sqrt (vfrbsM γ ((b : ℝ) / (2 * (n : ℝ)))
      ((2 * ((n : ℝ) - (b : ℝ)) * (2 * (n : ℝ) + (b : ℝ)) + (b : ℝ) ^ 2) /
        ((n : ℝ) * (b : ℝ) ^ 2))
      (2 * ((n : ℝ) - (b : ℝ)) * (2 * (n : ℝ) + (b : ℝ)) * γ ^ 2 /
        ((n : ℝ) * (b : ℝ) ^ 2)))) := by
  set ρ := (b : ℝ) / (2 * (n : ℝ))
  set C := (2 * ((n : ℝ) - (b : ℝ)) * (2 * (n : ℝ) + (b : ℝ)) + (b : ℝ) ^ 2) /
    ((n : ℝ) * (b : ℝ) ^ 2)
  set Chat := 2 * ((n : ℝ) - (b : ℝ)) * (2 * (n : ℝ) + (b : ℝ)) * γ ^ 2 /
    ((n : ℝ) * (b : ℝ) ^ 2)
  have h1mγ : 0 < 1 - γ := by linarith
  have hγ_pos : 0 < γ := by linarith
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hbR : (1 : ℝ) ≤ (b : ℝ) := Nat.one_le_cast.mpr hb1
  have hb_pos : (0 : ℝ) < (b : ℝ) := by linarith
  have hble_n : (b : ℝ) ≤ (n : ℝ) := by
    have : (b : ℝ) ^ 2 ≤ (n : ℝ) ^ 2 := by nlinarith
    nlinarith
  have hnmb : 0 ≤ (n : ℝ) - (b : ℝ) := by linarith
  have hM_pos : 0 < vfrbsM γ ρ C Chat :=
    vfrbsM_pos hγ1 hγ2 (by positivity) (div_nonneg (by positivity) (by positivity))
      (div_nonneg (by positivity) (by positivity))
  have hΛ : (C + Chat) / ρ ≤ 8 * (1 + γ ^ 2) * (n : ℝ) ^ 2 / (b : ℝ) ^ 3 := by
    have heq : (C + Chat) / ρ =
        (2 * (b : ℝ) ^ 2 + 4 * (1 + γ ^ 2) * ((n : ℝ) - (b : ℝ)) * (2 * (n : ℝ) + (b : ℝ))) /
          (b : ℝ) ^ 3 := by dsimp only [C, Chat, ρ]; field_simp [hnR.ne', hb_pos.ne']; ring
    rw [heq]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    have : 0 ≤ 4 * (1 + γ ^ 2) * (n : ℝ) * (b : ℝ) + (2 + 4 * γ ^ 2) * (b : ℝ) ^ 2 := by positivity
    nlinarith
  have hM_le : vfrbsM γ ρ C Chat ≤
      4 * γ * (8 + γ + 7 * γ ^ 2) * (n : ℝ) ^ 2 / ((1 - γ) * (b : ℝ) ^ 3) := by
    rw [vfrbsM_def]
    have h1 := mul_le_mul_of_nonneg_left hΛ (by positivity : 0 ≤ 4 * γ / (1 - γ))
    have h2 : 4 * γ ^ 2 ≤ 4 * γ ^ 2 * ((n : ℝ) ^ 2 / (b : ℝ) ^ 3) := by
      have : 1 ≤ (n : ℝ) ^ 2 / (b : ℝ) ^ 3 := (one_le_div (by positivity)).mpr hbn
      nlinarith
    have h3 : 4 * γ ^ 2 * ((n : ℝ) ^ 2 / (b : ℝ) ^ 3) +
        (4 * γ / (1 - γ)) * (8 * (1 + γ ^ 2) * (n : ℝ) ^ 2 / (b : ℝ) ^ 3) =
        4 * γ * (8 + γ + 7 * γ ^ 2) * (n : ℝ) ^ 2 / ((1 - γ) * (b : ℝ) ^ 3) := by
      field_simp [h1mγ.ne', hb_pos.ne']; ring
    linarith
  have hden_pos : 0 < 8 + γ + 7 * γ ^ 2 := by positivity
  have hsq : vfrbsM γ ρ C Chat ≤
      (2 * Real.sqrt (γ * (8 + γ + 7 * γ ^ 2)) /
        (Real.sqrt (1 - γ) * ((b : ℝ) * Real.sqrt (b : ℝ) / (n : ℝ)))) ^ 2 := by
    rw [div_pow, mul_pow, mul_pow, div_pow, mul_pow,
      Real.sq_sqrt (mul_nonneg hγ_pos.le hden_pos.le), Real.sq_sqrt h1mγ.le, Real.sq_sqrt hb_pos.le]
    convert hM_le using 1; field_simp [hnR.ne', h1mγ.ne', hb_pos.ne']; ring
  have hres := step_lower_of_M_le_sq (Real.sqrt_pos.mpr h1mγ)
    (mul_pos two_pos (Real.sqrt_pos.mpr (mul_pos hγ_pos hden_pos)))
    (div_pos (mul_pos hb_pos (Real.sqrt_pos.mpr hb_pos)) hnR) hL hM_pos hsq
  have hlhs_eq : Real.sqrt (1 - γ) / (2 * Real.sqrt (γ * (8 + γ + 7 * γ ^ 2))) *
      ((b : ℝ) * Real.sqrt (b : ℝ) / (n : ℝ)) / L =
      Real.sqrt (1 - γ) / (2 * Real.sqrt (γ * (8 + γ + 7 * γ ^ 2))) *
        ((b : ℝ) * Real.sqrt (b : ℝ)) / ((n : ℝ) * L) := by ring
  rwa [hlhs_eq] at hres

/-- Paper's SAGA step-size lower bound (`main_paper.tex:736`) with
$\sigma = \frac{\sqrt{1-\gamma}}{2\sqrt{\gamma(10 + \gamma + 7\gamma^2)}}$. -/
theorem vfrbs_saga_eta_lower {γ L : ℝ} {n b : ℕ}
    (hγ1 : 1 / 2 < γ) (hγ2 : γ < 1) (hL : 0 < L)
    (hn : 0 < n) (hb1 : 1 ≤ b) (hbn : (b : ℝ) ^ 3 ≤ (n : ℝ) ^ 2) :
    (Real.sqrt (1 - γ) / (2 * Real.sqrt (γ * (10 + γ + 7 * γ ^ 2)))) *
      ((b : ℝ) * Real.sqrt (b : ℝ)) / ((n : ℝ) * L) ≤
    1 / (L * Real.sqrt (vfrbsM γ ((b : ℝ) / (2 * (n : ℝ)))
      ((2 * ((n : ℝ) - (b : ℝ)) * (2 * (n : ℝ) + (b : ℝ)) + (b : ℝ) ^ 2) /
        ((n : ℝ) * (b : ℝ) ^ 2))
      (2 * ((n : ℝ) - (b : ℝ)) * (2 * (n : ℝ) + (b : ℝ)) * γ ^ 2 /
        ((n : ℝ) * (b : ℝ) ^ 2)))) := by
  have hγ_pos : 0 < γ := by linarith
  have h8 : 0 < 8 + γ + 7 * γ ^ 2 := by positivity
  have hσ_le : Real.sqrt (1 - γ) / (2 * Real.sqrt (γ * (10 + γ + 7 * γ ^ 2))) ≤
      Real.sqrt (1 - γ) / (2 * Real.sqrt (γ * (8 + γ + 7 * γ ^ 2))) :=
    div_le_div_of_nonneg_left (Real.sqrt_nonneg _)
      (mul_pos two_pos (Real.sqrt_pos.mpr (mul_pos hγ_pos h8)))
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by nlinarith)) two_pos.le)
  exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hσ_le (by positivity))
    (by positivity)).trans (vfrbs_saga_eta_lower_sharp hγ1 hγ2 hL hn hb1 hbn)

/-- Corollary 4.3 (`co:VROG2_SAGA_convergence1_v3`, `main_paper.tex:734-748`,
`supp_docs.tex:955-983`): step-size lower bound, sublinear convergence bound
`eq:saga_bound_for_NI`, and iteration / oracle complexity bounds for `VFRBS` with the SAGA
estimator. -/
theorem corollary_4_3_vfrbs_saga {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {n b : ℕ} (hn : 0 < n) (hb1 : 1 ≤ b) (hbn : (b : ℝ) ^ 3 ≤ (n : ℝ) ^ 2)
    {G : Fin n → H → H} {L : ℝ} (hL : 0 < L)
    (hG : IsAveragedLipschitz G L)
    {T : H → Set H} {κ : ℝ} (hκ : 0 ≤ κ) {xStar : H}
    (hWM : IsWeakMintyAt κ (opAdd (ofFun (finiteSumOp G)) T) xStar)
    {γ : ℝ} (hγ1 : 1 / 2 < γ) (hγ2 : γ < 1)
    {ℱ : Filtration ℕ mΩ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {x v Stilde : ℕ → Ω → H} {Δ : ℕ → ℝ}
    (let_ρ : ℝ) (hρ_eq : let_ρ = (b : ℝ) / (2 * (n : ℝ)))
    (let_C : ℝ) (hC_eq : let_C =
      (2 * ((n : ℝ) - (b : ℝ)) * (2 * (n : ℝ) + (b : ℝ)) + (b : ℝ) ^ 2) /
        ((n : ℝ) * (b : ℝ) ^ 2))
    (let_Chat : ℝ) (hChat_eq : let_Chat =
      2 * ((n : ℝ) - (b : ℝ)) * (2 * (n : ℝ) + (b : ℝ)) * γ ^ 2 /
        ((n : ℝ) * (b : ℝ) ^ 2))
    (hLκ : L * κ < vfrbsDelta γ let_ρ let_C let_Chat)
    (η : ℝ) (hη_eq : η = 1 / (L * Real.sqrt (vfrbsM γ let_ρ let_C let_Chat)))
    (hVFRBS : IsVFRBSTrajectory (finiteSumOp G) T γ η x v Stilde)
    (hVR : IsUnbiasedVREstimator G γ ℱ μ x Stilde let_ρ let_C let_Chat Δ)
    (hx_sm : ∀ j, StronglyMeasurable[ℱ j] (x j))
    (hv_sm : ∀ j, StronglyMeasurable[ℱ j] (v j))
    (hx_L2 : ∀ j, MemLp (x j) 2 μ) (hv_L2 : ∀ j, MemLp (v j) 2 μ) :
    let σ := Real.sqrt (1 - γ) / (2 * Real.sqrt (γ * (10 + γ + 7 * γ ^ 2)))
    let R0Sq := vfrbsR0Sq (finiteSumOp G) xStar γ η x v μ
    let Γ := vfrbsTheta1 γ κ η / σ ^ 2
    (σ * ((b : ℝ) * Real.sqrt (b : ℝ)) / ((n : ℝ) * L) ≤ η) ∧
    (∀ K : ℕ, (K + 1 : ℝ)⁻¹ * ∑ k ∈ Finset.range (K + 1),
        ∫ ω, ‖finiteSumOp G (x k ω) + v k ω‖ ^ 2 ∂μ ≤
      (n : ℝ) ^ 2 * vfrbsTheta1 γ κ η * L ^ 2 * R0Sq /
        (σ ^ 2 * (b : ℝ) ^ 3 * (K + 1 : ℝ))) ∧
    (∀ ε : ℝ, 0 < ε →
      let K := Nat.floor (Γ * L ^ 2 * R0Sq * (n : ℝ) ^ 2 / ((b : ℝ) ^ 3 * ε ^ 2))
      ((K + 1 : ℝ)⁻¹ * ∑ k ∈ Finset.range (K + 1),
          ∫ ω, ‖finiteSumOp G (x k ω) + v k ω‖ ^ 2 ∂μ ≤ ε ^ 2) ∧
      (n + 3 * b * K ≤
        n + Nat.floor (3 * Γ * L ^ 2 * R0Sq * (n : ℝ) ^ 2 / ((b : ℝ) ^ 2 * ε ^ 2))) ∧
      (∀ m : ℕ, 0 < m → n = m ^ 3 → b = m ^ 2 →
        K = Nat.floor (Γ * L ^ 2 * R0Sq / ε ^ 2) ∧
        n + 3 * b * K ≤
          n + Nat.floor (3 * Γ * L ^ 2 * R0Sq * ((m : ℝ) ^ 2) / ε ^ 2))) := by
  subst hρ_eq hC_eq hChat_eq hη_eq
  set σ := Real.sqrt (1 - γ) / (2 * Real.sqrt (γ * (10 + γ + 7 * γ ^ 2)))
  set η := 1 / (L * Real.sqrt (vfrbsM γ ((b : ℝ) / (2 * (n : ℝ)))
    ((2 * ((n : ℝ) - (b : ℝ)) * (2 * (n : ℝ) + (b : ℝ)) + (b : ℝ) ^ 2) /
      ((n : ℝ) * (b : ℝ) ^ 2))
    (2 * ((n : ℝ) - (b : ℝ)) * (2 * (n : ℝ) + (b : ℝ)) * γ ^ 2 /
      ((n : ℝ) * (b : ℝ) ^ 2))))
  set R0Sq := vfrbsR0Sq (finiteSumOp G) xStar γ η x v μ
  set Γ := vfrbsTheta1 γ κ η / σ ^ 2
  have h1mγ : 0 < 1 - γ := by linarith
  have hγ_pos : 0 < γ := by linarith
  have h2γ : 0 < 2 * γ - 1 := by linarith
  have h3γ : 0 < 3 * γ - 1 := by linarith
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hbR : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr (by omega)
  have hσ_pos : 0 < σ := by
    have : 0 < 10 + γ + 7 * γ ^ 2 := by positivity
    positivity
  have hη_lower := vfrbs_saga_eta_lower hγ1 hγ2 hL hn hb1 hbn
  have hη_lo :=
    (vfrbs_step_interval_iff hγ1 hγ2 hVR.hρ_pos hVR.hC_nonneg hVR.hChat_nonneg hL).mp hLκ
  have hη_pos : 0 < η := by
    have : 0 ≤ (3 * γ - 1) * κ / (γ * (2 * γ - 1)) := by positivity
    linarith
  have hgap : 0 < γ * (2 * γ - 1) * η - (3 * γ - 1) * κ := by
    linarith [(div_lt_iff₀ (mul_pos hγ_pos h2γ)).mp hη_lo]
  have hΘ1_pos : 0 < vfrbsTheta1 γ κ η := by rw [vfrbsTheta1_def]; positivity
  have hR0_nonneg : 0 ≤ R0Sq := vfrbsR0Sq_nonneg _ _ _ _ _ _ _
  have hΓ_pos : 0 < Γ := by positivity
  have hconv : ∀ K : ℕ, (K + 1 : ℝ)⁻¹ * ∑ k ∈ Finset.range (K + 1),
      ∫ ω, ‖finiteSumOp G (x k ω) + v k ω‖ ^ 2 ∂μ ≤
      (n : ℝ) ^ 2 * vfrbsTheta1 γ κ η * L ^ 2 * R0Sq / (σ ^ 2 * (b : ℝ) ^ 3 * (K + 1 : ℝ)) := by
    intro K
    have h41 := (theorem_4_1_vfrbs_convergence hn hL hG hκ hWM hγ1 hγ2 hVFRBS hVR
      hη_lo le_rfl hx_sm hv_sm hx_L2 hv_L2 K).1
    have hsq_le : σ ^ 2 * (b : ℝ) ^ 3 / ((n : ℝ) ^ 2 * L ^ 2) ≤ η ^ 2 := by
      have h := pow_le_pow_left₀
        (by positivity : 0 ≤ σ * ((b : ℝ) * Real.sqrt (b : ℝ)) / ((n : ℝ) * L)) hη_lower 2
      have heq : (σ * ((b : ℝ) * Real.sqrt (b : ℝ)) / ((n : ℝ) * L)) ^ 2 =
          σ ^ 2 * (b : ℝ) ^ 3 / ((n : ℝ) ^ 2 * L ^ 2) := by
        rw [div_pow, mul_pow, mul_pow, mul_pow, Real.sq_sqrt hbR.le]; ring
      rwa [heq] at h
    have hK1_pos : (0 : ℝ) < (K + 1 : ℝ) := by positivity
    have hdiv := div_le_div_of_nonneg_left (mul_nonneg hΘ1_pos.le hR0_nonneg)
      (by positivity : 0 < (σ ^ 2 * (b : ℝ) ^ 3 / ((n : ℝ) ^ 2 * L ^ 2)) * (K + 1 : ℝ))
      (mul_le_mul_of_nonneg_right hsq_le hK1_pos.le)
    have hrhs_eq :
        vfrbsTheta1 γ κ η * R0Sq / ((σ ^ 2 * (b : ℝ) ^ 3 / ((n : ℝ) ^ 2 * L ^ 2)) * (K + 1 : ℝ)) =
        (n : ℝ) ^ 2 * vfrbsTheta1 γ κ η * L ^ 2 * R0Sq / (σ ^ 2 * (b : ℝ) ^ 3 * (K + 1 : ℝ)) := by
      field_simp [hnR.ne', hL.ne', hσ_pos.ne', hbR.ne', hK1_pos.ne']
    exact h41.trans (hdiv.trans_eq hrhs_eq)
  refine ⟨hη_lower, hconv, ?_⟩
  intro ε hε
  set K := Nat.floor (Γ * L ^ 2 * R0Sq * (n : ℝ) ^ 2 / ((b : ℝ) ^ 3 * ε ^ 2))
  have hK_lt : Γ * L ^ 2 * R0Sq * (n : ℝ) ^ 2 / ((b : ℝ) ^ 3 * ε ^ 2) < (K : ℝ) + 1 :=
    Nat.lt_floor_add_one _
  have hK_le : (K : ℝ) ≤ Γ * L ^ 2 * R0Sq * (n : ℝ) ^ 2 / ((b : ℝ) ^ 3 * ε ^ 2) :=
    Nat.floor_le (by positivity)
  refine ⟨?_, ?_, ?_⟩
  · have h1 := hconv K
    have hK1_pos : (0 : ℝ) < (K + 1 : ℝ) := by positivity
    have h2 : (n : ℝ) ^ 2 * vfrbsTheta1 γ κ η * L ^ 2 * R0Sq /
        (σ ^ 2 * (b : ℝ) ^ 3 * (K + 1 : ℝ)) =
        Γ * L ^ 2 * R0Sq * (n : ℝ) ^ 2 / ((b : ℝ) ^ 3 * (K + 1 : ℝ)) := by
      dsimp only [Γ]; field_simp [hσ_pos.ne', hbR.ne', hK1_pos.ne']
    rw [h2] at h1
    refine h1.trans ((div_le_iff₀ (by positivity)).mpr ?_)
    linarith [(div_lt_iff₀ (by positivity : 0 < (b : ℝ) ^ 3 * ε ^ 2)).mp hK_lt]
  · refine Nat.add_le_add_left (Nat.le_floor ?_) n
    have hmul := mul_le_mul_of_nonneg_left hK_le (by positivity : 0 ≤ 3 * (b : ℝ))
    have hlhs : ((3 * b * K : ℕ) : ℝ) = 3 * (b : ℝ) * (K : ℝ) := by push_cast; ring
    have hrhs : 3 * (b : ℝ) * (Γ * L ^ 2 * R0Sq * (n : ℝ) ^ 2 / ((b : ℝ) ^ 3 * ε ^ 2)) =
        3 * Γ * L ^ 2 * R0Sq * (n : ℝ) ^ 2 / ((b : ℝ) ^ 2 * ε ^ 2) := by
      field_simp [hbR.ne', hε.ne']
    linarith
  · intro m _ hn_eq hb_eq
    have hnb : (n : ℝ) ^ 2 = (b : ℝ) ^ 3 := by rw [hn_eq, hb_eq]; push_cast; ring
    have hfrac : Γ * L ^ 2 * R0Sq * (n : ℝ) ^ 2 / ((b : ℝ) ^ 3 * ε ^ 2) =
        Γ * L ^ 2 * R0Sq / ε ^ 2 := by rw [hnb]; field_simp [hbR.ne', hε.ne']
    refine ⟨by dsimp only [K]; rw [hfrac], Nat.add_le_add_left (Nat.le_floor ?_) n⟩
    rw [hfrac] at hK_le
    have hmul := mul_le_mul_of_nonneg_left hK_le (by positivity : 0 ≤ 3 * (b : ℝ))
    have hlhs : ((3 * b * K : ℕ) : ℝ) = 3 * (b : ℝ) * (K : ℝ) := by push_cast; ring
    have hrhs : 3 * (b : ℝ) * (Γ * L ^ 2 * R0Sq / ε ^ 2) =
        3 * Γ * L ^ 2 * R0Sq * ((m : ℝ) ^ 2) / ε ^ 2 := by rw [hb_eq]; push_cast; ring
    linarith

end Corollaries42And43

/-! ### Section 5: Remark D.2 (Concrete Numerical Step-Size Lower Bounds) -/

section RemarkD2

private theorem le_sqrt_div_two_sqrt {c a d : ℝ} (hd : 0 < d) (hsq : 4 * c ^ 2 * d ≤ a) :
    c ≤ Real.sqrt a / (2 * Real.sqrt d) := by
  have ha : 0 ≤ a := by nlinarith [sq_nonneg c]
  rw [le_div_iff₀ (mul_pos two_pos (Real.sqrt_pos.mpr hd))]
  have h1 : (c * (2 * Real.sqrt d)) ^ 2 ≤ (Real.sqrt a) ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt hd.le, Real.sq_sqrt ha]; linarith
  nlinarith [Real.sqrt_nonneg a]

/-- Remark D.2 (`re:lower_bounds_of_eta`, `supp_docs.tex:986-1003`):
all four concrete numerical lower bounds on the theoretical step size $\eta = \frac{1}{L\sqrt{M}}$
for `VFRBS` with SVRG and SAGA at $\gamma = 3/4$ and $\gamma = 55/100$:
1. SVRG at $\gamma = 3/4$: $0.0702 \sqrt{b}\, p / L \le \eta$,
2. SVRG at $\gamma = 55/100$: $0.1027 \sqrt{b}\, p / L \le \eta$,
3. SAGA at $\gamma = 3/4$: $0.0753 b\sqrt{b} / (n L) \le \eta$,
4. SAGA at $\gamma = 55/100$: $0.1271 b\sqrt{b} / (n L) \le \eta$. -/
theorem remark_D2_lower_bounds_of_eta {L : ℝ} (hL : 0 < L) :
    (∀ (b : ℕ) (p : ℝ), 0 < b → 0 < p → p ≤ 1 → (b : ℝ) * p ^ 2 ≤ 1 →
      (702 / 10000 : ℝ) * Real.sqrt (b : ℝ) * p / L ≤
        1 / (L * Real.sqrt (vfrbsM (3 / 4) (p / 2)
          ((4 - 6 * p + 3 * p ^ 2) / ((b : ℝ) * p))
          (2 * (3 / 4 : ℝ) ^ 2 * (2 - 3 * p + p ^ 2) / ((b : ℝ) * p))))) ∧
    (∀ (b : ℕ) (p : ℝ), 0 < b → 0 < p → p ≤ 1 → (b : ℝ) * p ^ 2 ≤ 1 →
      (1027 / 10000 : ℝ) * Real.sqrt (b : ℝ) * p / L ≤
        1 / (L * Real.sqrt (vfrbsM (55 / 100) (p / 2)
          ((4 - 6 * p + 3 * p ^ 2) / ((b : ℝ) * p))
          (2 * (55 / 100 : ℝ) ^ 2 * (2 - 3 * p + p ^ 2) / ((b : ℝ) * p))))) ∧
    (∀ (n b : ℕ), 0 < n → 1 ≤ b → (b : ℝ) ^ 3 ≤ (n : ℝ) ^ 2 →
      (753 / 10000 : ℝ) * ((b : ℝ) * Real.sqrt (b : ℝ)) / ((n : ℝ) * L) ≤
        1 / (L * Real.sqrt (vfrbsM (3 / 4) ((b : ℝ) / (2 * (n : ℝ)))
          ((2 * ((n : ℝ) - (b : ℝ)) * (2 * (n : ℝ) + (b : ℝ)) + (b : ℝ) ^ 2) /
            ((n : ℝ) * (b : ℝ) ^ 2))
          (2 * ((n : ℝ) - (b : ℝ)) * (2 * (n : ℝ) + (b : ℝ)) * (3 / 4 : ℝ) ^ 2 /
            ((n : ℝ) * (b : ℝ) ^ 2))))) ∧
    (∀ (n b : ℕ), 0 < n → 1 ≤ b → (b : ℝ) ^ 3 ≤ (n : ℝ) ^ 2 →
      (1271 / 10000 : ℝ) * ((b : ℝ) * Real.sqrt (b : ℝ)) / ((n : ℝ) * L) ≤
        1 / (L * Real.sqrt (vfrbsM (55 / 100) ((b : ℝ) / (2 * (n : ℝ)))
          ((2 * ((n : ℝ) - (b : ℝ)) * (2 * (n : ℝ) + (b : ℝ)) + (b : ℝ) ^ 2) /
            ((n : ℝ) * (b : ℝ) ^ 2))
          (2 * ((n : ℝ) - (b : ℝ)) * (2 * (n : ℝ) + (b : ℝ)) * (55 / 100 : ℝ) ^ 2 /
            ((n : ℝ) * (b : ℝ) ^ 2))))) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro b p hb hp_pos hp_le hbp
    have hnum : (702 / 10000 : ℝ) ≤
        Real.sqrt (1 - 3 / 4) / (2 * Real.sqrt ((3 / 4) * (8 + 3 / 4 + 7 * (3 / 4) ^ 2))) :=
      le_sqrt_div_two_sqrt (by norm_num) (by norm_num)
    exact (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hnum (Real.sqrt_nonneg _)) hp_pos.le)
      hL.le).trans (vfrbs_svrg_eta_lower_sharp (by norm_num) (by norm_num) hL hb hp_pos hp_le hbp)
  · intro b p hb hp_pos hp_le hbp
    have hnum : (1027 / 10000 : ℝ) ≤
        Real.sqrt (1 - 55 / 100) /
          (2 * Real.sqrt ((55 / 100) * (8 + 55 / 100 + 7 * (55 / 100) ^ 2))) :=
      le_sqrt_div_two_sqrt (by norm_num) (by norm_num)
    exact (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hnum (Real.sqrt_nonneg _)) hp_pos.le)
      hL.le).trans (vfrbs_svrg_eta_lower_sharp (by norm_num) (by norm_num) hL hb hp_pos hp_le hbp)
  · intro n b hn hb1 hbn
    have hnum : (753 / 10000 : ℝ) ≤
        Real.sqrt (1 - 3 / 4) / (2 * Real.sqrt ((3 / 4) * (10 + 3 / 4 + 7 * (3 / 4) ^ 2))) :=
      le_sqrt_div_two_sqrt (by norm_num) (by norm_num)
    exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hnum (by positivity))
      (by positivity)).trans (vfrbs_saga_eta_lower (by norm_num) (by norm_num) hL hn hb1 hbn)
  · intro n b hn hb1 hbn
    have hnum : (1271 / 10000 : ℝ) ≤
        Real.sqrt (1 - 55 / 100) /
          (2 * Real.sqrt ((55 / 100) * (8 + 55 / 100 + 7 * (55 / 100) ^ 2))) :=
      le_sqrt_div_two_sqrt (by norm_num) (by norm_num)
    exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hnum (by positivity))
      (by positivity)).trans (vfrbs_saga_eta_lower_sharp (by norm_num) (by norm_num) hL hn hb1 hbn)

end RemarkD2

end Papers.arxiv_2406_00937
