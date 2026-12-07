module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ya-xiang Yuan, Yi Zhang, "Symplectic
   Extra-gradient Type Method for Solving General Non-monotone Inclusion Problem",
   arXiv:2406.10793, https://arxiv.org/abs/2406.10793. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.StochasticApproximation.MartingaleDifference
public import Papers.arxiv_2406_10793.Defs

import Mathlib.MeasureTheory.Function.Holder

/-!
# Section 6 & Appendix B: SSEG+ Oracle Streams and Noise Bounds (`arxiv-2406.10793`)

Formalizes the stochastic oracle stream infrastructure, `L^2` measurability and integrability
helpers, noise cross-correlation bounds (`lem:sseglemma`, `Manuscript.tex:1401-1407`), and
fair-coin counterexamples on `Bool` for Section 6 of Ya-xiang Yuan and Yi Zhang,
*Symplectic Extra-gradient Type Method for Solving General Non-monotone Inclusion Problem*
(`arXiv:2406.10793`), under standard Lean axioms.

## Main declarations

- `ssegOracleSeq`, `ssegHalfStepSeq`: three-phase (fresh-noise) and two-phase (half-integer)
  stochastic oracle streams paired with `MeasureTheory.IsMartingaleDifference`.
- `sseg_inner_noise_half_le`, `sseg_inner_noise_zero_le`,
  `sseg_inner_noise_half_shared_le`, `sseg_inner_noise_zero_shared_zero_le`,
  `sseg_inner_noise_zero_shared_succ_le` (`lem:sseglemma`, `Manuscript.tex:1401-1407`):
  expected inner-product bounds under both fresh-noise and half-integer shared-noise filtrations.
- `sseglemma_shared_noise_counterexample`, `sseglemma_halfStep_reuse_counterexample`:
  fair-coin counterexamples over `Bool` refuting `L1405` under zero-mean static noise and under
  half-integer reuse `ζFull k = ζ (k + 1)`.

## Source correspondence

- `Manuscript.tex:1355-1362` (`eq:ssega`--`eq:ssegd`)
- `Manuscript.tex:1401-1407` (`lem:sseglemma`)

## Formalization Notes

See `README.md#formalization-notes` for details on all verified discrepancies and their
compiling counterexamples in this module.
-/

public section

namespace Papers.arxiv_2406_10793

open Filter Finset MeasureTheory Metric MonotoneOperator Optimization Topology
open scoped ENNReal InnerProductSpace NNReal ProbabilityTheory

/-! ## Oracle Streams and `L^2` Measurability / Integrability Infrastructure -/

section OracleStreams

/-- Three-phase stochastic oracle stream interleaving `ζ k`, `ζHalf k`, and `ζFull k` at indices
`3 * k`, `3 * k + 1`, and `3 * k + 2`. -/
def ssegOracleSeq {Ω H : Type*} (ζ ζHalf ζFull : ℕ → Ω → H) (n : ℕ) (ω : Ω) : H :=
  if n % 3 = 0 then ζ (n / 3) ω else if n % 3 = 1 then ζHalf (n / 3) ω else ζFull (n / 3) ω

theorem ssegOracleSeq_def {Ω H : Type*} (ζ ζHalf ζFull : ℕ → Ω → H) (n : ℕ) (ω : Ω) :
    ssegOracleSeq ζ ζHalf ζFull n ω =
      if n % 3 = 0 then ζ (n / 3) ω
      else if n % 3 = 1 then ζHalf (n / 3) ω else ζFull (n / 3) ω := (rfl)

@[simp] theorem ssegOracleSeq_zero {Ω H : Type*} (ζ ζHalf ζFull : ℕ → Ω → H) (ω : Ω) :
    ssegOracleSeq ζ ζHalf ζFull 0 ω = ζ 0 ω := (rfl)

@[simp] theorem ssegOracleSeq_mul_three {Ω H : Type*} (ζ ζHalf ζFull : ℕ → Ω → H) (k : ℕ)
    (ω : Ω) : ssegOracleSeq ζ ζHalf ζFull (3 * k) ω = ζ k ω := by
  simp [ssegOracleSeq_def, show (3 * k) % 3 = 0 by omega, show (3 * k) / 3 = k by omega]

@[simp] theorem ssegOracleSeq_mul_three_add_one {Ω H : Type*} (ζ ζHalf ζFull : ℕ → Ω → H)
    (k : ℕ) (ω : Ω) : ssegOracleSeq ζ ζHalf ζFull (3 * k + 1) ω = ζHalf k ω := by
  simp [ssegOracleSeq_def, show (3 * k + 1) % 3 = 1 by omega, show (3 * k + 1) / 3 = k by omega]

@[simp] theorem ssegOracleSeq_mul_three_add_two {Ω H : Type*} (ζ ζHalf ζFull : ℕ → Ω → H)
    (k : ℕ) (ω : Ω) : ssegOracleSeq ζ ζHalf ζFull (3 * k + 2) ω = ζFull k ω := by
  simp [ssegOracleSeq_def, show (3 * k + 2) % 3 = 2 by omega, show (3 * k + 2) / 3 = k by omega]

/-- Function-level evaluation of `ssegOracleSeq` at index `3 * k`. -/
theorem ssegOracleSeq_mul_three_fn {Ω H : Type*} (ζ ζHalf ζFull : ℕ → Ω → H) (k : ℕ) :
    ssegOracleSeq ζ ζHalf ζFull (3 * k) = ζ k := funext (ssegOracleSeq_mul_three ζ ζHalf ζFull k)

/-- Function-level evaluation of `ssegOracleSeq` at index `3 * k + 1`. -/
theorem ssegOracleSeq_mul_three_add_one_fn {Ω H : Type*} (ζ ζHalf ζFull : ℕ → Ω → H)
    (k : ℕ) : ssegOracleSeq ζ ζHalf ζFull (3 * k + 1) = ζHalf k :=
  funext (ssegOracleSeq_mul_three_add_one ζ ζHalf ζFull k)

/-- Function-level evaluation of `ssegOracleSeq` at index `3 * k + 2`. -/
theorem ssegOracleSeq_mul_three_add_two_fn {Ω H : Type*} (ζ ζHalf ζFull : ℕ → Ω → H)
    (k : ℕ) : ssegOracleSeq ζ ζHalf ζFull (3 * k + 2) = ζFull k :=
  funext (ssegOracleSeq_mul_three_add_two ζ ζHalf ζFull k)

/-- Two-phase half-integer stochastic oracle stream interleaving `ζ k` and `ζHalf k` at indices
`2 * k` and `2 * k + 1`. -/
def ssegHalfStepSeq {Ω H : Type*} (ζ ζHalf : ℕ → Ω → H) (n : ℕ) (ω : Ω) : H :=
  if n % 2 = 0 then ζ (n / 2) ω else ζHalf (n / 2) ω

theorem ssegHalfStepSeq_def {Ω H : Type*} (ζ ζHalf : ℕ → Ω → H) (n : ℕ) (ω : Ω) :
    ssegHalfStepSeq ζ ζHalf n ω = if n % 2 = 0 then ζ (n / 2) ω else ζHalf (n / 2) ω := (rfl)

@[simp] theorem ssegHalfStepSeq_zero {Ω H : Type*} (ζ ζHalf : ℕ → Ω → H) (ω : Ω) :
    ssegHalfStepSeq ζ ζHalf 0 ω = ζ 0 ω := (rfl)

@[simp] theorem ssegHalfStepSeq_mul_two {Ω H : Type*} (ζ ζHalf : ℕ → Ω → H) (k : ℕ) (ω : Ω) :
    ssegHalfStepSeq ζ ζHalf (2 * k) ω = ζ k ω := by
  simp [ssegHalfStepSeq_def, show (2 * k) % 2 = 0 by omega, show (2 * k) / 2 = k by omega]

@[simp] theorem ssegHalfStepSeq_mul_two_add_one {Ω H : Type*} (ζ ζHalf : ℕ → Ω → H) (k : ℕ)
    (ω : Ω) : ssegHalfStepSeq ζ ζHalf (2 * k + 1) ω = ζHalf k ω := by
  simp [ssegHalfStepSeq_def, show (2 * k + 1) % 2 = 1 by omega, show (2 * k + 1) / 2 = k by omega]

private lemma ssegHalfStepSeq_zero_fn {Ω H : Type*} (ζ ζHalf : ℕ → Ω → H) :
    ssegHalfStepSeq ζ ζHalf 0 = ζ 0 := funext (ssegHalfStepSeq_zero ζ ζHalf)

private lemma ssegHalfStepSeq_mul_two_fn {Ω H : Type*} (ζ ζHalf : ℕ → Ω → H) (k : ℕ) :
    ssegHalfStepSeq ζ ζHalf (2 * k) = ζ k := funext (ssegHalfStepSeq_mul_two ζ ζHalf k)

private lemma ssegHalfStepSeq_mul_two_add_one_fn {Ω H : Type*} (ζ ζHalf : ℕ → Ω → H) (k : ℕ) :
    ssegHalfStepSeq ζ ζHalf (2 * k + 1) = ζHalf k :=
  funext (ssegHalfStepSeq_mul_two_add_one ζ ζHalf k)

end OracleStreams

section MeasurabilityHelpers

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}

omit [InnerProductSpace ℝ H] in
/-- An `L`-Lipschitz operator on a normed group is continuous. -/
theorem continuous_of_norm_sub_le {F : H → H} {L : ℝ} (hL : 0 ≤ L)
    (hF_lip : ∀ x y : H, ‖F x - F y‖ ≤ L * ‖x - y‖) : Continuous F :=
  (lipschitzWith_of_norm_sub_le hL hF_lip).continuous

omit [InnerProductSpace ℝ H] in
/-- Composition of an `L^2` random vector with an `L`-Lipschitz operator remains in `L^2`. -/
theorem memLp_two_comp_lipschitz [IsProbabilityMeasure μ] {F : H → H} {L : ℝ} (hL : 0 ≤ L)
    (hF_lip : ∀ x y : H, ‖F x - F y‖ ≤ L * ‖x - y‖) {X : Ω → H} (hX : MemLp X 2 μ) :
    MemLp (fun ω ↦ F (X ω)) 2 μ := by
  refine MemLp.mono' ((hX.norm.const_mul L).add (memLp_const ‖F 0‖))
    ((continuous_of_norm_sub_le hL hF_lip).comp_aestronglyMeasurable hX.aestronglyMeasurable)
    (Filter.Eventually.of_forall fun ω ↦ ?_)
  calc ‖F (X ω)‖ = ‖(F (X ω) - F 0) + F 0‖ := by rw [sub_add_cancel]
    _ ≤ ‖F (X ω) - F 0‖ + ‖F 0‖ := norm_add_le _ _
    _ ≤ L * ‖X ω‖ + ‖F 0‖ := by simpa only [sub_zero] using add_le_add_left (hF_lip (X ω) 0) ‖F 0‖

omit [InnerProductSpace ℝ H] in
/-- The squared norm of an `L^2` random vector is integrable. -/
theorem integrable_norm_sq {X : Ω → H} (hX : MemLp X 2 μ) :
    Integrable (fun ω ↦ ‖X ω‖ ^ 2) μ := hX.integrable_norm_pow (by norm_num)

/-- The pointwise real inner product of two `L^2` random vectors is integrable. -/
theorem integrable_inner {X Y : Ω → H} (hX : MemLp X 2 μ) (hY : MemLp Y 2 μ) :
    Integrable (fun ω ↦ ⟪X ω, Y ω⟫_ℝ) μ :=
  memLp_one_iff_integrable.mp ((innerSL ℝ).memLp_of_bilin 1 hX hY)

omit [InnerProductSpace ℝ H] in
/-- Pointwise sum of two `L^2` random vectors is in `L^2`. -/
theorem memLp_add_fn {X Y : Ω → H} (hX : MemLp X 2 μ) (hY : MemLp Y 2 μ) :
    MemLp (fun ω ↦ X ω + Y ω) 2 μ := hX.add hY

omit [InnerProductSpace ℝ H] in
/-- Pointwise difference of two `L^2` random vectors is in `L^2`. -/
theorem memLp_sub_fn {X Y : Ω → H} (hX : MemLp X 2 μ) (hY : MemLp Y 2 μ) :
    MemLp (fun ω ↦ X ω - Y ω) 2 μ := hX.sub hY

/-- Constant scalar multiple of an `L^2` random vector is in `L^2`. -/
theorem memLp_smul_fn {X : Ω → H} (c : ℝ) (hX : MemLp X 2 μ) :
    MemLp (fun ω ↦ c • X ω) 2 μ := hX.const_smul c

omit [InnerProductSpace ℝ H] in
/-- Pointwise difference of strongly measurable functions is strongly measurable. -/
theorem sm_sub {m : MeasurableSpace Ω} {f g : Ω → H} (hf : StronglyMeasurable[m] f)
    (hg : StronglyMeasurable[m] g) : StronglyMeasurable[m] (fun ω ↦ f ω - g ω) := hf.sub hg

/-- Pointwise sum of integrable real functions is integrable. -/
theorem int_add {f g : Ω → ℝ} (hf : Integrable f μ) (hg : Integrable g μ) :
    Integrable (fun ω ↦ f ω + g ω) μ := hf.add hg

/-- Pointwise difference of integrable real functions is integrable. -/
theorem int_sub {f g : Ω → ℝ} (hf : Integrable f μ) (hg : Integrable g μ) :
    Integrable (fun ω ↦ f ω - g ω) μ := hf.sub hg

/-- Constant scalar multiple of an integrable real function is integrable. -/
theorem int_mul {f : Ω → ℝ} (c : ℝ) (hf : Integrable f μ) :
    Integrable (fun ω ↦ c * f ω) μ := hf.const_mul c

/-- Pointwise negation of an integrable real function is integrable. -/
theorem int_neg {f : Ω → ℝ} (hf : Integrable f μ) :
    Integrable (fun ω ↦ -f ω) μ := hf.neg

/-- Expansion of the integral of `‖X + Y‖^2` for `L^2` random vectors `X` and `Y`. -/
theorem integral_norm_add_sq {X Y : Ω → H} (hX : MemLp X 2 μ) (hY : MemLp Y 2 μ) :
    ∫ ω, ‖X ω + Y ω‖ ^ 2 ∂μ =
      (∫ ω, ‖X ω‖ ^ 2 ∂μ + 2 * ∫ ω, ⟪X ω, Y ω⟫_ℝ ∂μ) + ∫ ω, ‖Y ω‖ ^ 2 ∂μ := by
  rw [integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ norm_add_sq_real _ _),
    integral_add (int_add (integrable_norm_sq hX) (int_mul 2 (integrable_inner hX hY)))
      (integrable_norm_sq hY),
    integral_add (integrable_norm_sq hX) (int_mul 2 (integrable_inner hX hY)), integral_const_mul]

private lemma integral_norm_sub_sq {X Y : Ω → H} (hX : MemLp X 2 μ) (hY : MemLp Y 2 μ) :
    ∫ ω, ‖X ω - Y ω‖ ^ 2 ∂μ =
      (∫ ω, ‖X ω‖ ^ 2 ∂μ - 2 * ∫ ω, ⟪X ω, Y ω⟫_ℝ ∂μ) + ∫ ω, ‖Y ω‖ ^ 2 ∂μ := by
  rw [integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ norm_sub_sq_real _ _),
    integral_add (int_sub (integrable_norm_sq hX) (int_mul 2 (integrable_inner hX hY)))
      (integrable_norm_sq hY),
    integral_sub (integrable_norm_sq hX) (int_mul 2 (integrable_inner hX hY)), integral_const_mul]

/-- Expansion of the integral of `‖X - c • Y‖^2` for `L^2` random vectors `X` and `Y`. -/
theorem integral_norm_sub_smul_sq {X Y : Ω → H} (c : ℝ)
    (hX : MemLp X 2 μ) (hY : MemLp Y 2 μ) :
    ∫ ω, ‖X ω - c • Y ω‖ ^ 2 ∂μ =
      ∫ ω, ‖X ω‖ ^ 2 ∂μ - 2 * c * ∫ ω, ⟪X ω, Y ω⟫_ℝ ∂μ + c ^ 2 * ∫ ω, ‖Y ω‖ ^ 2 ∂μ := by
  rw [integral_norm_sub_sq hX (memLp_smul_fn c hY)]
  simp_rw [real_inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, integral_const_mul]
  ring

private lemma sm_sseg_step {F : H → H} (hF : Continuous F) (α β C : ℕ → ℝ)
    {ζ ζHalf ζFull : ℕ → Ω → H} {ℱ : Filtration ℕ mΩ}
    (hd : IsMartingaleDifference (ssegOracleSeq ζ ζHalf ζFull) ℱ μ) (z₀ : H) (m : ℕ)
    (hz : StronglyMeasurable[ℱ (3 * m)]
      (fun ω ↦ ssegZ F α β C (ζ · ω) (ζHalf · ω) (ζFull · ω) z₀ m))
    (hu : StronglyMeasurable[ℱ (3 * m)]
      (fun ω ↦ ssegU F α β C (ζ · ω) (ζHalf · ω) (ζFull · ω) z₀ m)) :
    StronglyMeasurable[ℱ (3 * m)]
        (fun ω ↦ ssegZTilde F α β C (ζ · ω) (ζHalf · ω) (ζFull · ω) z₀ m) ∧
      StronglyMeasurable[ℱ (3 * m + 1)]
        (fun ω ↦ ssegZHalf F α β C (ζ · ω) (ζHalf · ω) (ζFull · ω) z₀ m) ∧
      StronglyMeasurable[ℱ (3 * m + 2)]
        (fun ω ↦ ssegZ F α β C (ζ · ω) (ζHalf · ω) (ζFull · ω) z₀ (m + 1)) ∧
      StronglyMeasurable[ℱ (3 * (m + 1))]
        (fun ω ↦ ssegU F α β C (ζ · ω) (ζHalf · ω) (ζFull · ω) z₀ (m + 1)) := by
  have hzT : StronglyMeasurable[ℱ (3 * m)]
      (fun ω ↦ ssegZTilde F α β C (ζ · ω) (ζHalf · ω) (ζFull · ω) z₀ m) := by
    simp_rw [ssegZTilde_def]; exact (hz.const_smul _).add (hu.const_smul _)
  have hζ : StronglyMeasurable[ℱ (3 * m + 1)] (ζ m) := by
    have h1 := hd.stronglyMeasurable_succ (3 * m); rwa [ssegOracleSeq_mul_three_fn] at h1
  have hζH : StronglyMeasurable[ℱ (3 * m + 2)] (ζHalf m) := by
    have h1 := hd.stronglyMeasurable_succ (3 * m + 1)
    rwa [ssegOracleSeq_mul_three_add_one_fn] at h1
  have hζF : StronglyMeasurable[ℱ (3 * (m + 1))] (ζFull m) := by
    have h1 := hd.stronglyMeasurable_succ (3 * m + 2)
    rwa [show 3 * m + 2 + 1 = 3 * (m + 1) by omega, ssegOracleSeq_mul_three_add_two_fn] at h1
  have hzH : StronglyMeasurable[ℱ (3 * m + 1)]
      (fun ω ↦ ssegZHalf F α β C (ζ · ω) (ζHalf · ω) (ζFull · ω) z₀ m) := by
    simp_rw [ssegZHalf_def]
    exact (hzT.mono (ℱ.mono (by omega))).sub
      ((((hF.comp_stronglyMeasurable hz).mono (ℱ.mono (by omega))).add hζ).const_smul _)
  have hz1 : StronglyMeasurable[ℱ (3 * m + 2)]
      (fun ω ↦ ssegZ F α β C (ζ · ω) (ζHalf · ω) (ζFull · ω) z₀ (m + 1)) := by
    simp_rw [ssegZ_succ]
    exact (hzT.mono (ℱ.mono (by omega))).sub
      ((((hF.comp_stronglyMeasurable hzH).mono (ℱ.mono (by omega))).add hζH).const_smul _)
  refine ⟨hzT, hzH, hz1, ?_⟩
  simp_rw [ssegU_succ]
  exact (hu.mono (ℱ.mono (by omega))).sub
    ((((hF.comp_stronglyMeasurable hz1).mono (ℱ.mono (by omega))).add hζF).const_smul _)

/-- Adaptedness of the SSEG+ iterates `(z_k, u_k, \tilde{z}_k, z_{k+1/2}, z_{k+1})` to the
three-phase filtration `ℱ`. -/
theorem sm_sseg_fresh {F : H → H} {L : ℝ} (hL : 0 ≤ L)
    (hF_lip : ∀ x y : H, ‖F x - F y‖ ≤ L * ‖x - y‖) (α β C : ℕ → ℝ)
    {ζ ζHalf ζFull : ℕ → Ω → H} {ℱ : Filtration ℕ mΩ}
    (hd : IsMartingaleDifference (ssegOracleSeq ζ ζHalf ζFull) ℱ μ) (z₀ : H) (k : ℕ) :
    StronglyMeasurable[ℱ (3 * k)]
        (fun ω ↦ ssegZ F α β C (ζ · ω) (ζHalf · ω) (ζFull · ω) z₀ k) ∧
      StronglyMeasurable[ℱ (3 * k)]
        (fun ω ↦ ssegU F α β C (ζ · ω) (ζHalf · ω) (ζFull · ω) z₀ k) ∧
      StronglyMeasurable[ℱ (3 * k)]
        (fun ω ↦ ssegZTilde F α β C (ζ · ω) (ζHalf · ω) (ζFull · ω) z₀ k) ∧
      StronglyMeasurable[ℱ (3 * k + 1)]
        (fun ω ↦ ssegZHalf F α β C (ζ · ω) (ζHalf · ω) (ζFull · ω) z₀ k) ∧
      StronglyMeasurable[ℱ (3 * k + 2)]
        (fun ω ↦ ssegZ F α β C (ζ · ω) (ζHalf · ω) (ζFull · ω) z₀ (k + 1)) := by
  have hF := continuous_of_norm_sub_le hL hF_lip
  have hbase : ∀ m,
      StronglyMeasurable[ℱ (3 * m)]
          (fun ω ↦ ssegZ F α β C (ζ · ω) (ζHalf · ω) (ζFull · ω) z₀ m) ∧
        StronglyMeasurable[ℱ (3 * m)]
          (fun ω ↦ ssegU F α β C (ζ · ω) (ζHalf · ω) (ζFull · ω) z₀ m) := fun m ↦ by
    induction m with
    | zero => simpa only [Nat.mul_zero, ssegZ_zero, ssegU_zero] using
        ⟨stronglyMeasurable_const, stronglyMeasurable_const⟩
    | succ m ih =>
      obtain ⟨_, _, hz1, hu1⟩ := sm_sseg_step hF α β C hd z₀ m ih.1 ih.2
      exact ⟨hz1.mono (ℱ.mono (by omega)), hu1⟩
  obtain ⟨hz, hu⟩ := hbase k
  obtain ⟨hzT, hzH, hz1, _⟩ := sm_sseg_step hF α β C hd z₀ k hz hu
  exact ⟨hz, hu, hzT, hzH, hz1⟩

/-- `L^2` membership of all SSEG+ iterates `(z_k, u_k, \tilde{z}_k, z_{k+1/2})` under `L^2`
stochastic noise streams. -/
theorem memLp_sseg_all [IsProbabilityMeasure μ] {F : H → H} {L : ℝ} (hL : 0 ≤ L)
    (hF_lip : ∀ x y : H, ‖F x - F y‖ ≤ L * ‖x - y‖) (α β C : ℕ → ℝ)
    {ζ ζHalf ζFull : ℕ → Ω → H} (hζ_L2 : ∀ k, MemLp (ζ k) 2 μ)
    (hζHalf_L2 : ∀ k, MemLp (ζHalf k) 2 μ) (hζFull_L2 : ∀ k, MemLp (ζFull k) 2 μ)
    (z₀ : H) (k : ℕ) :
    MemLp (fun ω ↦ ssegZ F α β C (ζ · ω) (ζHalf · ω) (ζFull · ω) z₀ k) 2 μ ∧
      MemLp (fun ω ↦ ssegU F α β C (ζ · ω) (ζHalf · ω) (ζFull · ω) z₀ k) 2 μ ∧
      MemLp (fun ω ↦ ssegZTilde F α β C (ζ · ω) (ζHalf · ω) (ζFull · ω) z₀ k) 2 μ ∧
      MemLp (fun ω ↦ ssegZHalf F α β C (ζ · ω) (ζHalf · ω) (ζFull · ω) z₀ k) 2 μ := by
  have hstep : ∀ m,
      MemLp (fun ω ↦ ssegZ F α β C (ζ · ω) (ζHalf · ω) (ζFull · ω) z₀ m) 2 μ →
      MemLp (fun ω ↦ ssegU F α β C (ζ · ω) (ζHalf · ω) (ζFull · ω) z₀ m) 2 μ →
      MemLp (fun ω ↦ ssegZTilde F α β C (ζ · ω) (ζHalf · ω) (ζFull · ω) z₀ m) 2 μ ∧
        MemLp (fun ω ↦ ssegZHalf F α β C (ζ · ω) (ζHalf · ω) (ζFull · ω) z₀ m) 2 μ ∧
        MemLp (fun ω ↦ ssegZ F α β C (ζ · ω) (ζHalf · ω) (ζFull · ω) z₀ (m + 1)) 2 μ ∧
        MemLp (fun ω ↦ ssegU F α β C (ζ · ω) (ζHalf · ω) (ζFull · ω) z₀ (m + 1)) 2 μ := by
    intro m hz hu
    have hzT : MemLp (fun ω ↦ ssegZTilde F α β C (ζ · ω) (ζHalf · ω) (ζFull · ω) z₀ m) 2 μ := by
      simp_rw [ssegZTilde_def]; exact (hz.const_smul _).add (hu.const_smul _)
    have hzH : MemLp (fun ω ↦ ssegZHalf F α β C (ζ · ω) (ζHalf · ω) (ζFull · ω) z₀ m) 2 μ := by
      simp_rw [ssegZHalf_def]
      exact hzT.sub (((memLp_two_comp_lipschitz hL hF_lip hz).add (hζ_L2 m)).const_smul _)
    have hz1 : MemLp (fun ω ↦ ssegZ F α β C (ζ · ω) (ζHalf · ω) (ζFull · ω) z₀ (m + 1)) 2 μ := by
      simp_rw [ssegZ_succ]
      exact hzT.sub (((memLp_two_comp_lipschitz hL hF_lip hzH).add (hζHalf_L2 m)).const_smul _)
    refine ⟨hzT, hzH, hz1, ?_⟩
    simp_rw [ssegU_succ]
    exact hu.sub (((memLp_two_comp_lipschitz hL hF_lip hz1).add (hζFull_L2 m)).const_smul _)
  have hbase : ∀ m,
      MemLp (fun ω ↦ ssegZ F α β C (ζ · ω) (ζHalf · ω) (ζFull · ω) z₀ m) 2 μ ∧
        MemLp (fun ω ↦ ssegU F α β C (ζ · ω) (ζHalf · ω) (ζFull · ω) z₀ m) 2 μ := fun m ↦ by
    induction m with
    | zero => simpa only [ssegZ_zero, ssegU_zero] using ⟨memLp_const z₀, memLp_const z₀⟩
    | succ m ih => obtain ⟨_, _, hz1, hu1⟩ := hstep m ih.1 ih.2; exact ⟨hz1, hu1⟩
  obtain ⟨hz, hu⟩ := hbase k
  obtain ⟨hzT, hzH, _, _⟩ := hstep k hz hu
  exact ⟨hz, hu, hzT, hzH⟩

/-- Core martingale-difference Lipschitz perturbation bound: if `X = W - c • d n` where `W` is
strongly `ℱ n`-measurable and in `L^2`, `d` is a martingale-difference sequence with `d n ∈ L^2`,
and `F` is `L`-Lipschitz, then `|∫ ω, ⟪F (X ω), d n ω⟫_ℝ ∂μ| ≤ L * |c| * ∫ ω, ‖d n ω‖ ^ 2 ∂μ`. -/
private lemma abs_integral_inner_lipschitz_sub_le [CompleteSpace H] [IsProbabilityMeasure μ]
    {F : H → H} {L : ℝ} (hL : 0 ≤ L) (hF_lip : ∀ x y : H, ‖F x - F y‖ ≤ L * ‖x - y‖)
    {d : ℕ → Ω → H} {ℱ : Filtration ℕ mΩ} (hd : IsMartingaleDifference d ℱ μ)
    {W : Ω → H} {n : ℕ} (c : ℝ) (hW_meas : StronglyMeasurable[ℱ n] W)
    (hW_L2 : MemLp W 2 μ) (hd_L2 : MemLp (d n) 2 μ) :
    |∫ ω, ⟪F (W ω - c • d n ω), d n ω⟫_ℝ ∂μ| ≤ L * |c| * ∫ ω, ‖d n ω‖ ^ 2 ∂μ := by
  have hFW_m := (continuous_of_norm_sub_le hL hF_lip).comp_stronglyMeasurable hW_meas
  have hFW_L2 := memLp_two_comp_lipschitz hL hF_lip hW_L2
  have hFX_L2 := memLp_two_comp_lipschitz hL hF_lip (memLp_sub_fn hW_L2 (memLp_smul_fn c hd_L2))
  have hdiff : ∫ ω, ⟪F (W ω - c • d n ω), d n ω⟫_ℝ ∂μ =
      ∫ ω, ⟪F (W ω - c • d n ω) - F (W ω), d n ω⟫_ℝ ∂μ := by
    rw [integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ inner_sub_left _ _ _),
      integral_sub (integrable_inner hFX_L2 hd_L2) (integrable_inner hFW_L2 hd_L2),
      hd.integral_inner_left_eq_zero hFW_m hFW_L2 hd_L2, sub_zero]
  rw [hdiff, ← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans
    ((integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
      ((integrable_norm_sq hd_L2).const_mul (L * |c|))
      (Filter.Eventually.of_forall fun ω ↦ ?_)).trans_eq (integral_const_mul _ _))
  calc ‖⟪F (W ω - c • d n ω) - F (W ω), d n ω⟫_ℝ‖
      ≤ ‖F (W ω - c • d n ω) - F (W ω)‖ * ‖d n ω‖ := norm_inner_le_norm _ _
    _ ≤ (L * ‖(W ω - c • d n ω) - W ω‖) * ‖d n ω‖ := by gcongr; exact hF_lip _ _
    _ = L * |c| * ‖d n ω‖ ^ 2 := by
        rw [sub_sub_cancel_left, norm_neg, norm_smul, Real.norm_eq_abs]; ring

end MeasurabilityHelpers

/-! ## Noise Inner-Product Bounds (`lem:sseglemma`) and Fair-Coin Counterexamples -/

section SSEGNoiseLemma

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]

private lemma sseg_inner_half_aux {F : H → H} {L : ℝ} (hL : 0 ≤ L)
    (hF_lip : ∀ x y : H, ‖F x - F y‖ ≤ L * ‖x - y‖) (α β C : ℕ → ℝ)
    {ζ ζHalf ζFull : ℕ → Ω → H} {d : ℕ → Ω → H} {ℱ : Filtration ℕ mΩ}
    (hd : IsMartingaleDifference d ℱ μ) {n : ℕ} (z₀ : H) (k : ℕ)
    (hd_eq : d n = ζHalf k) (hζHalf_L2 : MemLp (ζHalf k) 2 μ)
    (hzT_m : StronglyMeasurable[ℱ n]
      (fun ω ↦ ssegZTilde F α β C (ζ · ω) (ζHalf · ω) (ζFull · ω) z₀ k))
    (hzH_m : StronglyMeasurable[ℱ n]
      (fun ω ↦ ssegZHalf F α β C (ζ · ω) (ζHalf · ω) (ζFull · ω) z₀ k))
    (hzT_L2 : MemLp (fun ω ↦ ssegZTilde F α β C (ζ · ω) (ζHalf · ω) (ζFull · ω) z₀ k) 2 μ)
    (hzH_L2 : MemLp (fun ω ↦ ssegZHalf F α β C (ζ · ω) (ζHalf · ω) (ζFull · ω) z₀ k) 2 μ) :
    |∫ ω, ⟪F (ssegZ F α β C (ζ · ω) (ζHalf · ω) (ζFull · ω) z₀ (k + 1)), ζHalf k ω⟫_ℝ ∂μ| ≤
      L * |β k| * ∫ ω, ‖ζHalf k ω‖ ^ 2 ∂μ := by
  let W : Ω → H := fun ω ↦ ssegZTilde F α β C (ζ · ω) (ζHalf · ω) (ζFull · ω) z₀ k -
    β k • F (ssegZHalf F α β C (ζ · ω) (ζHalf · ω) (ζFull · ω) z₀ k)
  have hmain := abs_integral_inner_lipschitz_sub_le hL hF_lip hd (β k) (W := W)
    (hzT_m.sub (((continuous_of_norm_sub_le hL hF_lip).comp_stronglyMeasurable hzH_m).const_smul _))
    (hzT_L2.sub ((memLp_two_comp_lipschitz hL hF_lip hzH_L2).const_smul _))
    (by rw [hd_eq]; exact hζHalf_L2)
  have hpt : ∀ ω, ssegZ F α β C (ζ · ω) (ζHalf · ω) (ζFull · ω) z₀ (k + 1) =
      W ω - β k • d n ω := fun ω ↦ by
    dsimp only [W]; rw [ssegZ_succ, hd_eq, smul_add, sub_add_eq_sub_sub]
  simpa only [hpt, hd_eq] using hmain

/-- First inequality of `lem:sseglemma` (`Manuscript.tex:1404`) under the three-phase
martingale-difference oracle stream `ssegOracleSeq ζ ζHalf ζFull`. -/
theorem sseg_inner_noise_half_le {F : H → H} {L : ℝ} (hL : 0 ≤ L)
    (hF_lip : ∀ x y : H, ‖F x - F y‖ ≤ L * ‖x - y‖) (α β C : ℕ → ℝ)
    {ζ ζHalf ζFull : ℕ → Ω → H} {ℱ : Filtration ℕ mΩ}
    (hd : IsMartingaleDifference (ssegOracleSeq ζ ζHalf ζFull) ℱ μ)
    (hζ_L2 : ∀ k, MemLp (ζ k) 2 μ) (hζHalf_L2 : ∀ k, MemLp (ζHalf k) 2 μ)
    (hζFull_L2 : ∀ k, MemLp (ζFull k) 2 μ) (z₀ : H) (k : ℕ) :
    |∫ ω, ⟪F (ssegZ F α β C (ζ · ω) (ζHalf · ω) (ζFull · ω) z₀ (k + 1)), ζHalf k ω⟫_ℝ ∂μ| ≤
      L * |β k| * ∫ ω, ‖ζHalf k ω‖ ^ 2 ∂μ := by
  obtain ⟨_, _, hzT_m, hzH_m, _⟩ := sm_sseg_fresh hL hF_lip α β C hd z₀ k
  obtain ⟨_, _, hzT_L2, hzH_L2⟩ := memLp_sseg_all hL hF_lip α β C hζ_L2 hζHalf_L2 hζFull_L2 z₀ k
  exact sseg_inner_half_aux hL hF_lip α β C hd z₀ k
    (ssegOracleSeq_mul_three_add_one_fn ζ ζHalf ζFull k) (hζHalf_L2 k)
    (hzT_m.mono (ℱ.mono (by omega))) hzH_m hzT_L2 hzH_L2

/-- Second inequality of `lem:sseglemma` (`Manuscript.tex:1405`) under the three-phase
martingale-difference oracle stream `ssegOracleSeq ζ ζHalf ζFull`. -/
theorem sseg_inner_noise_zero_le {F : H → H} {L : ℝ} (hL : 0 ≤ L)
    (hF_lip : ∀ x y : H, ‖F x - F y‖ ≤ L * ‖x - y‖) (α β C : ℕ → ℝ)
    {ζ ζHalf ζFull : ℕ → Ω → H} {ℱ : Filtration ℕ mΩ}
    (hd : IsMartingaleDifference (ssegOracleSeq ζ ζHalf ζFull) ℱ μ)
    (hζ_L2 : ∀ k, MemLp (ζ k) 2 μ) (hζHalf_L2 : ∀ k, MemLp (ζHalf k) 2 μ)
    (hζFull_L2 : ∀ k, MemLp (ζFull k) 2 μ) (z₀ : H) (k : ℕ) :
    |∫ ω, ⟪F (ssegZHalf F α β C (ζ · ω) (ζHalf · ω) (ζFull · ω) z₀ k), ζ k ω⟫_ℝ ∂μ| ≤
      L * |(1 - α k) * β k| * ∫ ω, ‖ζ k ω‖ ^ 2 ∂μ := by
  obtain ⟨hz_m, _, hzT_m, _⟩ := sm_sseg_fresh hL hF_lip α β C hd z₀ k
  obtain ⟨hz_L2, _, hzT_L2, _⟩ := memLp_sseg_all hL hF_lip α β C hζ_L2 hζHalf_L2 hζFull_L2 z₀ k
  let W : Ω → H := fun ω ↦ ssegZTilde F α β C (ζ · ω) (ζHalf · ω) (ζFull · ω) z₀ k -
    ((1 - α k) * β k) • F (ssegZ F α β C (ζ · ω) (ζHalf · ω) (ζFull · ω) z₀ k)
  have hmain := abs_integral_inner_lipschitz_sub_le hL hF_lip hd ((1 - α k) * β k) (W := W)
    (hzT_m.sub (((continuous_of_norm_sub_le hL hF_lip).comp_stronglyMeasurable hz_m).const_smul _))
    (hzT_L2.sub ((memLp_two_comp_lipschitz hL hF_lip hz_L2).const_smul _))
    (by rw [ssegOracleSeq_mul_three_fn]; exact hζ_L2 k)
  have hpt : ∀ ω, ssegZHalf F α β C (ζ · ω) (ζHalf · ω) (ζFull · ω) z₀ k =
      W ω - ((1 - α k) * β k) • ssegOracleSeq ζ ζHalf ζFull (3 * k) ω := fun ω ↦ by
    dsimp only [W]; rw [ssegZHalf_def, ssegOracleSeq_mul_three, smul_add, sub_add_eq_sub_sub]
  simpa only [hpt, ssegOracleSeq_mul_three] using hmain

omit [CompleteSpace H] [IsProbabilityMeasure μ] in
private lemma sm_sseg_halfStep {F : H → H} {L : ℝ} (hL : 0 ≤ L)
    (hF_lip : ∀ x y : H, ‖F x - F y‖ ≤ L * ‖x - y‖) (α β C : ℕ → ℝ)
    {ζ ζHalf : ℕ → Ω → H} {ℱ : Filtration ℕ mΩ}
    (hd : IsMartingaleDifference (ssegHalfStepSeq ζ ζHalf) ℱ μ) (z₀ : H) (k : ℕ) :
    StronglyMeasurable[ℱ (2 * k)]
        (fun ω ↦ ssegZ F α β C (ζ · ω) (ζHalf · ω) (fun i ↦ ζ (i + 1) ω) z₀ k) ∧
      StronglyMeasurable[ℱ (2 * k + 1)]
        (fun ω ↦ ssegU F α β C (ζ · ω) (ζHalf · ω) (fun i ↦ ζ (i + 1) ω) z₀ k) ∧
      StronglyMeasurable[ℱ (2 * k + 1)]
        (fun ω ↦ ssegZTilde F α β C (ζ · ω) (ζHalf · ω) (fun i ↦ ζ (i + 1) ω) z₀ k) ∧
      StronglyMeasurable[ℱ (2 * k + 1)]
        (fun ω ↦ ssegZHalf F α β C (ζ · ω) (ζHalf · ω) (fun i ↦ ζ (i + 1) ω) z₀ k) := by
  have hF := continuous_of_norm_sub_le hL hF_lip
  have hmid : ∀ m,
      StronglyMeasurable[ℱ (2 * m)]
        (fun ω ↦ ssegZ F α β C (ζ · ω) (ζHalf · ω) (fun i ↦ ζ (i + 1) ω) z₀ m) →
      StronglyMeasurable[ℱ (2 * m + 1)]
        (fun ω ↦ ssegU F α β C (ζ · ω) (ζHalf · ω) (fun i ↦ ζ (i + 1) ω) z₀ m) →
      StronglyMeasurable[ℱ (2 * m + 1)]
          (fun ω ↦ ssegZTilde F α β C (ζ · ω) (ζHalf · ω) (fun i ↦ ζ (i + 1) ω) z₀ m) ∧
        StronglyMeasurable[ℱ (2 * m + 1)]
          (fun ω ↦ ssegZHalf F α β C (ζ · ω) (ζHalf · ω) (fun i ↦ ζ (i + 1) ω) z₀ m) := by
    intro m hz hu
    have hζ : StronglyMeasurable[ℱ (2 * m + 1)] (ζ m) := by
      have h1 := hd.stronglyMeasurable_succ (2 * m); rwa [ssegHalfStepSeq_mul_two_fn] at h1
    have hzT : StronglyMeasurable[ℱ (2 * m + 1)]
        (fun ω ↦ ssegZTilde F α β C (ζ · ω) (ζHalf · ω) (fun i ↦ ζ (i + 1) ω) z₀ m) := by
      simp_rw [ssegZTilde_def]
      exact ((hz.mono (ℱ.mono (by omega))).const_smul _).add (hu.const_smul _)
    refine ⟨hzT, ?_⟩
    simp_rw [ssegZHalf_def]
    exact hzT.sub
      ((((hF.comp_stronglyMeasurable hz).mono (ℱ.mono (by omega))).add hζ).const_smul _)
  have hbase : ∀ m,
      StronglyMeasurable[ℱ (2 * m)]
          (fun ω ↦ ssegZ F α β C (ζ · ω) (ζHalf · ω) (fun i ↦ ζ (i + 1) ω) z₀ m) ∧
        StronglyMeasurable[ℱ (2 * m + 1)]
          (fun ω ↦ ssegU F α β C (ζ · ω) (ζHalf · ω) (fun i ↦ ζ (i + 1) ω) z₀ m) := fun m ↦ by
    induction m with
    | zero => simpa only [Nat.mul_zero, Nat.zero_add, ssegZ_zero, ssegU_zero] using
        ⟨stronglyMeasurable_const, stronglyMeasurable_const⟩
    | succ m ih =>
      obtain ⟨hzT, hzH⟩ := hmid m ih.1 ih.2
      have hζH : StronglyMeasurable[ℱ (2 * (m + 1))] (ζHalf m) := by
        have h1 := hd.stronglyMeasurable_succ (2 * m + 1)
        rwa [show 2 * m + 1 + 1 = 2 * (m + 1) by omega, ssegHalfStepSeq_mul_two_add_one_fn] at h1
      have hζN : StronglyMeasurable[ℱ (2 * (m + 1) + 1)] (ζ (m + 1)) := by
        have h1 := hd.stronglyMeasurable_succ (2 * (m + 1)); rwa [ssegHalfStepSeq_mul_two_fn] at h1
      have hz1 : StronglyMeasurable[ℱ (2 * (m + 1))]
          (fun ω ↦ ssegZ F α β C (ζ · ω) (ζHalf · ω) (fun i ↦ ζ (i + 1) ω) z₀ (m + 1)) := by
        simp_rw [ssegZ_succ]
        exact (hzT.mono (ℱ.mono (by omega))).sub
          ((((hF.comp_stronglyMeasurable hzH).mono (ℱ.mono (by omega))).add hζH).const_smul _)
      refine ⟨hz1, ?_⟩
      simp_rw [ssegU_succ]
      exact (ih.2.mono (ℱ.mono (by omega))).sub
        ((((hF.comp_stronglyMeasurable hz1).mono (ℱ.mono (by omega))).add hζN).const_smul _)
  obtain ⟨hz, hu⟩ := hbase k; obtain ⟨hzT, hzH⟩ := hmid k hz hu; exact ⟨hz, hu, hzT, hzH⟩

/-- First inequality of `lem:sseglemma` (`Manuscript.tex:1404`) under the half-integer shared-noise
stream (`ζFull k = ζ (k + 1)`). -/
theorem sseg_inner_noise_half_shared_le {F : H → H} {L : ℝ} (hL : 0 ≤ L)
    (hF_lip : ∀ x y : H, ‖F x - F y‖ ≤ L * ‖x - y‖) (α β C : ℕ → ℝ)
    {ζ ζHalf : ℕ → Ω → H} {ℱ : Filtration ℕ mΩ}
    (hd : IsMartingaleDifference (ssegHalfStepSeq ζ ζHalf) ℱ μ)
    (hζ_L2 : ∀ k, MemLp (ζ k) 2 μ) (hζHalf_L2 : ∀ k, MemLp (ζHalf k) 2 μ)
    (z₀ : H) (k : ℕ) :
    |∫ ω, ⟪F (ssegZ F α β C (ζ · ω) (ζHalf · ω) (fun i ↦ ζ (i + 1) ω) z₀ (k + 1)),
        ζHalf k ω⟫_ℝ ∂μ| ≤
      L * |β k| * ∫ ω, ‖ζHalf k ω‖ ^ 2 ∂μ := by
  obtain ⟨_, _, hzT_m, hzH_m⟩ := sm_sseg_halfStep hL hF_lip α β C hd z₀ k
  obtain ⟨_, _, hzT_L2, hzH_L2⟩ := memLp_sseg_all hL hF_lip α β C hζ_L2 hζHalf_L2
    (fun i ↦ hζ_L2 (i + 1)) z₀ k
  exact sseg_inner_half_aux hL hF_lip α β C hd z₀ k
    (ssegHalfStepSeq_mul_two_add_one_fn ζ ζHalf k) (hζHalf_L2 k) hzT_m hzH_m hzT_L2 hzH_L2

/-- Step-`0` midpoint inner-product bound under the half-integer shared-noise stream
(`ζFull i = ζ (i + 1)`). -/
theorem sseg_inner_noise_zero_shared_zero_le {F : H → H} {L : ℝ} (hL : 0 ≤ L)
    (hF_lip : ∀ x y : H, ‖F x - F y‖ ≤ L * ‖x - y‖) (α β C : ℕ → ℝ)
    {ζ ζHalf : ℕ → Ω → H} {ℱ : Filtration ℕ mΩ}
    (hd : IsMartingaleDifference (ssegHalfStepSeq ζ ζHalf) ℱ μ)
    (hζ0_L2 : MemLp (ζ 0) 2 μ) (z₀ : H) :
    |∫ ω, ⟪F (ssegZHalf F α β C (ζ · ω) (ζHalf · ω) (fun i ↦ ζ (i + 1) ω) z₀ 0),
        ζ 0 ω⟫_ℝ ∂μ| ≤
      L * |(1 - α 0) * β 0| * ∫ ω, ‖ζ 0 ω‖ ^ 2 ∂μ := by
  let W : Ω → H := fun _ ↦ ((1 - α 0) • z₀ + α 0 • z₀) - ((1 - α 0) * β 0) • F z₀
  have hmain := abs_integral_inner_lipschitz_sub_le hL hF_lip hd ((1 - α 0) * β 0)
    (n := 0) (W := W) stronglyMeasurable_const (memLp_const _)
    (by rw [ssegHalfStepSeq_zero_fn]; exact hζ0_L2)
  have hpt : ∀ ω, ssegZHalf F α β C (ζ · ω) (ζHalf · ω) (fun i ↦ ζ (i + 1) ω) z₀ 0 =
      W ω - ((1 - α 0) * β 0) • ssegHalfStepSeq ζ ζHalf 0 ω := fun ω ↦ by
    dsimp only [W]
    rw [ssegZHalf_def, ssegZTilde_def, ssegZ_zero, ssegU_zero,
      ssegHalfStepSeq_zero, smul_add, sub_add_eq_sub_sub]
  simpa only [hpt, ssegHalfStepSeq_zero] using hmain

/-- Positive-step (`k + 1`) midpoint inner-product bound under the half-integer shared-noise stream
(`ζFull i = ζ (i + 1)`), picking up the extra momentum-coupling term `|α (k + 1) * C k|` because
`u_{k+1}` already depends on `ζ (k + 1)`. -/
theorem sseg_inner_noise_zero_shared_succ_le {F : H → H} {L : ℝ} (hL : 0 ≤ L)
    (hF_lip : ∀ x y : H, ‖F x - F y‖ ≤ L * ‖x - y‖) (α β C : ℕ → ℝ)
    {ζ ζHalf : ℕ → Ω → H} {ℱ : Filtration ℕ mΩ}
    (hd : IsMartingaleDifference (ssegHalfStepSeq ζ ζHalf) ℱ μ)
    (hζ_L2 : ∀ i, MemLp (ζ i) 2 μ) (hζHalf_L2 : ∀ i, MemLp (ζHalf i) 2 μ)
    (z₀ : H) (k : ℕ) :
    |∫ ω, ⟪F (ssegZHalf F α β C (ζ · ω) (ζHalf · ω) (fun i ↦ ζ (i + 1) ω) z₀ (k + 1)),
        ζ (k + 1) ω⟫_ℝ ∂μ| ≤
      L * (|α (k + 1) * C k| + |(1 - α (k + 1)) * β (k + 1)|) *
        ∫ ω, ‖ζ (k + 1) ω‖ ^ 2 ∂μ := by
  have hF_cont := continuous_of_norm_sub_le hL hF_lip
  obtain ⟨_, hu_m, _⟩ := sm_sseg_halfStep hL hF_lip α β C hd z₀ k
  obtain ⟨hz1_m, _⟩ := sm_sseg_halfStep hL hF_lip α β C hd z₀ (k + 1)
  obtain ⟨_, hu_L2, _⟩ :=
    memLp_sseg_all hL hF_lip α β C hζ_L2 hζHalf_L2 (fun i ↦ hζ_L2 (i + 1)) z₀ k
  obtain ⟨hz1_L2, _⟩ := memLp_sseg_all hL hF_lip α β C hζ_L2 hζHalf_L2
    (fun i ↦ hζ_L2 (i + 1)) z₀ (k + 1)
  let W : Ω → H := fun ω ↦
    (1 - α (k + 1)) • ssegZ F α β C (ζ · ω) (ζHalf · ω) (fun i ↦ ζ (i + 1) ω) z₀ (k + 1) +
      α (k + 1) • (ssegU F α β C (ζ · ω) (ζHalf · ω) (fun i ↦ ζ (i + 1) ω) z₀ k -
        C k • F (ssegZ F α β C (ζ · ω) (ζHalf · ω) (fun i ↦ ζ (i + 1) ω) z₀ (k + 1))) -
      ((1 - α (k + 1)) * β (k + 1)) •
        F (ssegZ F α β C (ζ · ω) (ζHalf · ω) (fun i ↦ ζ (i + 1) ω) z₀ (k + 1))
  have hmain := abs_integral_inner_lipschitz_sub_le hL hF_lip hd
    (α (k + 1) * C k + (1 - α (k + 1)) * β (k + 1)) (W := W)
    (((hz1_m.const_smul (1 - α (k + 1))).add (((hu_m.mono (ℱ.mono (by omega))).sub
      ((hF_cont.comp_stronglyMeasurable hz1_m).const_smul (C k))).const_smul (α (k + 1)))).sub
      ((hF_cont.comp_stronglyMeasurable hz1_m).const_smul ((1 - α (k + 1)) * β (k + 1))))
    (((hz1_L2.const_smul (1 - α (k + 1))).add ((hu_L2.sub
      ((memLp_two_comp_lipschitz hL hF_lip hz1_L2).const_smul (C k))).const_smul
      (α (k + 1)))).sub
      ((memLp_two_comp_lipschitz hL hF_lip hz1_L2).const_smul ((1 - α (k + 1)) * β (k + 1))))
    (by rw [ssegHalfStepSeq_mul_two_fn]; exact hζ_L2 (k + 1))
  have hpt : ∀ ω, ssegZHalf F α β C (ζ · ω) (ζHalf · ω) (fun i ↦ ζ (i + 1) ω) z₀ (k + 1) =
      W ω - (α (k + 1) * C k + (1 - α (k + 1)) * β (k + 1)) •
        ssegHalfStepSeq ζ ζHalf (2 * (k + 1)) ω := fun ω ↦ by
    dsimp only [W]; rw [ssegZHalf_def, ssegZTilde_def, ssegU_succ, ssegHalfStepSeq_mul_two]; module
  have hmain' : |∫ ω, ⟪F (ssegZHalf F α β C (ζ · ω) (ζHalf · ω) (fun i ↦ ζ (i + 1) ω) z₀ (k + 1)),
        ζ (k + 1) ω⟫_ℝ ∂μ| ≤
      L * |α (k + 1) * C k + (1 - α (k + 1)) * β (k + 1)| * ∫ ω, ‖ζ (k + 1) ω‖ ^ 2 ∂μ := by
    simpa only [hpt, ssegHalfStepSeq_mul_two] using hmain
  exact hmain'.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (abs_add_le _ _) hL) (integral_nonneg fun _ ↦ sq_nonneg _))

end SSEGNoiseLemma

section SSEGNoiseCounterexamples

/-- Uniform (fair-coin) probability measure on `Bool`. -/
noncomputable def boolFairMeasure : Measure Bool :=
  (2⁻¹ : ℝ≥0∞) • Measure.dirac true + (2⁻¹ : ℝ≥0∞) • Measure.dirac false

/-- `boolFairMeasure` is a probability measure on `Bool`. -/
theorem isProbabilityMeasure_boolFairMeasure : IsProbabilityMeasure boolFairMeasure where
  measure_univ := by
    simp only [boolFairMeasure, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
      Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply, smul_eq_mul,
      mul_one]
    exact ENNReal.inv_two_add_inv_two

/-- Integration against `boolFairMeasure` averages the values at `true` and `false`. -/
theorem integral_boolFairMeasure (f : Bool → ℝ) :
    ∫ b, f b ∂boolFairMeasure = (1 / 2 : ℝ) * f true + (1 / 2 : ℝ) * f false := by
  rw [boolFairMeasure, integral_add_measure
      (Integrable.smul_measure Integrable.of_finite (by simp))
      (Integrable.smul_measure Integrable.of_finite (by simp)),
    integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac]
  norm_num [ENNReal.toReal_inv, smul_eq_mul]

/-- Rademacher random variable on `Bool` taking `false ↦ -1` and `true ↦ 1`. -/
def boolRademacher : Bool → ℝ | false => -1 | true => 1

theorem boolRademacher_def (b : Bool) : boolRademacher b = if b then 1 else -1 := by
  cases b <;> rfl

@[simp] theorem boolRademacher_false : boolRademacher false = -1 := by
  rw [boolRademacher_def]; rfl

@[simp] theorem boolRademacher_true : boolRademacher true = 1 := by
  rw [boolRademacher_def]; rfl

/-- Step filtration on `Bool` equal to `⊥` before step `N` and `⊤` from step `N` onward. -/
noncomputable def boolCutoffFiltration (N : ℕ) :
    Filtration ℕ (inferInstance : MeasurableSpace Bool) where
  seq n := if n < N then ⊥ else ⊤
  mono' i j hij := by dsimp only; split_ifs with hi hj <;> [rfl; exact bot_le; omega; rfl]
  le' _ _ _ := trivial

/-- A sequence supported on a single index `M` with value `boolRademacher` is a martingale
difference with respect to `boolCutoffFiltration (M + 1)` and `boolFairMeasure`. -/
theorem boolSingleRademacher_isMartingaleDifference {d : ℕ → Bool → ℝ} (M : ℕ)
    (hM : d M = boolRademacher) (hother : ∀ n, n ≠ M → d n = 0) :
    IsMartingaleDifference d (boolCutoffFiltration (M + 1)) boolFairMeasure := by
  let : IsProbabilityMeasure boolFairMeasure := isProbabilityMeasure_boolFairMeasure
  rw [isMartingaleDifference_iff]
  refine ⟨fun n ↦ ?_, fun _ ↦ Integrable.of_finite, fun n ↦ ?_⟩
  · by_cases hn : n < M
    · rw [hother n hn.ne]; exact stronglyMeasurable_zero
    · have htop : boolCutoffFiltration (M + 1) (n + 1) = ⊤ := by simp [boolCutoffFiltration]; omega
      rw [htop]; exact (@Measurable.of_discrete Bool ℝ ⊤ _ _ _).stronglyMeasurable
  · by_cases hn : n = M
    · subst hn
      change boolFairMeasure[d n | boolCutoffFiltration (n + 1) n] =ᵐ[_] 0
      have hbot : boolCutoffFiltration (n + 1) n = ⊥ := by simp [boolCutoffFiltration]
      rw [hM, hbot, condExp_bot]
      exact ae_of_all _ fun _ ↦ by rw [integral_boolFairMeasure]; norm_num [boolRademacher]
    · rw [hother n hn, condExp_zero]

/-- Counterexample to literal `lem:sseglemma` (`Manuscript.tex:1401-1407`) on the fair-coin
probability space over `Bool`: zero-mean unit-variance Rademacher noise shared across oracle calls
(`ζ k = ζHalf k = ζFull k = ξ`) with `F = id`, `L = 1`, `α k = 1 / 2`, `β k = 1 / 2`, `C k = 2`,
and `z₀ = 0` violates `L1405` at `k = 1`, showing that a filtration / martingale-difference
condition is indispensable. -/
theorem sseglemma_shared_noise_counterexample :
    ∃ (μ : Measure Bool) (_ : IsProbabilityMeasure μ) (ζ : ℕ → Bool → ℝ),
      (∀ k, ∫ b, ζ k b ∂μ = 0) ∧ (∀ k, ∫ b, ‖ζ k b‖ ^ 2 ∂μ = 1) ∧
      let F : ℝ → ℝ := fun x ↦ x
      let α : ℕ → ℝ := fun _ ↦ 1 / 2
      let β : ℕ → ℝ := fun _ ↦ 1 / 2
      let C : ℕ → ℝ := fun _ ↦ 2
      1 * (1 - α 1) * β 1 * (∫ b, ‖ζ 1 b‖ ^ 2 ∂μ) <
        |∫ b, ⟪F (ssegZHalf F α β C (ζ · b) (ζ · b) (ζ · b) (0 : ℝ) 1), ζ 1 b⟫_ℝ ∂μ| := by
  refine ⟨boolFairMeasure, isProbabilityMeasure_boolFairMeasure, fun _ ↦ boolRademacher,
    fun _ ↦ by rw [integral_boolFairMeasure]; norm_num [boolRademacher],
    fun _ ↦ by rw [integral_boolFairMeasure]; norm_num [boolRademacher], ?_⟩
  simp only [integral_boolFairMeasure]
  norm_num [boolRademacher, ssegZHalf_def, ssegZTilde_def, ssegZ_succ, ssegU_succ,
    ssegZ_zero, ssegU_zero]

/-- Counterexample showing that even when `ssegHalfStepSeq ζ ζHalf` is a genuine
martingale-difference sequence on `Bool`, reusing `ζFull k = ζ (k + 1)` in Eq. (50d) (`eq:ssegd`)
violates `L1405` at `k = 1` (`1 / 2 < 1` for `α = 1 / 2`, `β = 1`, `C = 1`), demonstrating why
`u_{k+1}` requires a fresh oracle draw (`ssegOracleSeq`) for `L1405` to hold without the extra
`α_k C_{k-1}` term. -/
theorem sseglemma_halfStep_reuse_counterexample :
    ∃ (μ : Measure Bool) (_ : IsProbabilityMeasure μ)
      (ℱ : Filtration ℕ (inferInstance : MeasurableSpace Bool))
      (ζ ζHalf : ℕ → Bool → ℝ),
      IsMartingaleDifference (ssegHalfStepSeq ζ ζHalf) ℱ μ ∧
      ∫ b, ‖ζ 1 b‖ ^ 2 ∂μ = 1 ∧
      let F : ℝ → ℝ := fun x ↦ x
      let α : ℕ → ℝ := fun _ ↦ 1 / 2
      let β : ℕ → ℝ := fun _ ↦ 1
      let C : ℕ → ℝ := fun _ ↦ 1
      1 * (1 - α 1) * β 1 * (∫ b, ‖ζ 1 b‖ ^ 2 ∂μ) <
        |∫ b, ⟪F (ssegZHalf F α β C (ζ · b) (ζHalf · b) (fun i ↦ ζ (i + 1) b) (0 : ℝ) 1),
          ζ 1 b⟫_ℝ ∂μ| := by
  let ζ : ℕ → Bool → ℝ := fun k b ↦ if k = 1 then boolRademacher b else 0
  let ζHalf : ℕ → Bool → ℝ := fun _ _ ↦ 0
  refine ⟨boolFairMeasure, isProbabilityMeasure_boolFairMeasure, boolCutoffFiltration 3,
    ζ, ζHalf, boolSingleRademacher_isMartingaleDifference 2
      (by ext b; simp [ssegHalfStepSeq_def, ζ]) (fun n hn ↦ ?_),
    by rw [integral_boolFairMeasure]; norm_num [ζ, boolRademacher], ?_⟩
  · ext b; by_cases hmod : n % 2 = 0
    · simp [ssegHalfStepSeq_def, ζ, hmod, show n / 2 ≠ 1 by omega]
    · simp [ssegHalfStepSeq_def, ζHalf, hmod]
  · simp only [integral_boolFairMeasure]
    norm_num [ζ, ζHalf, boolRademacher, ssegZHalf_def, ssegZTilde_def, ssegZ_succ, ssegU_succ,
      ssegZ_zero, ssegU_zero]

end SSEGNoiseCounterexamples

end Papers.arxiv_2406_10793

end
