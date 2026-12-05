module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joseph Cunningham, Jérémie Roland,
   "Eigenpath traversal by Poisson-distributed phase randomisation", arXiv:2406.03972,
   https://arxiv.org/abs/2406.03972, DOI: https://doi.org/10.4230/LIPIcs.TQC.2024.7. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_03972.ErrorBound
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Main Eigenpath Traversal Complexity Theorems (Section 2.1)

This module proves the main continuous-time theorems of Section 2.1 (`main.tex:214-296`) of
Cunningham and Roland (`arXiv:2406.03972`):

* **Theorem 4** (`\label{theorem:constantRate}`, `main.tex:217-236`): Constant Poisson rate `λ`.
* **Theorem 5** (`\label{theorem:adaptiveRate}`, `main.tex:242-251`): Gap-adaptive Poisson rate
  `λ(s) = ε⁻¹ C / (Δ(s)^q Δ_m^{1-q})`.
* **Corollary 5.1** (`\label{corollary:adaptiveRate}`, `main.tex:252-254`): `O(Δ_m⁻¹)` scaling
  whenever `∫₀¹ Δ⁻ᵖ ds = O(Δ_m^{1-p})` for all `p > 1` and `|Δ'|, ‖H'‖, ‖H''‖ = O(1)`.

## Main definitions

* `Papers.arxiv_2406_03972.constantRateBound`: The quantity `B` in Theorem 4 (`main.tex:230`).
* `Papers.arxiv_2406_03972.adaptiveRateConst`: The constant `C` in Theorem 5 (`main.tex:247`).
* `Papers.arxiv_2406_03972.adaptiveRate`: The schedule `λ(s) = ε⁻¹ C / (Δ(s)^q Δ_m^{1-q})`.

## Main results

* `Papers.arxiv_2406_03972.theorem_constantRate` (Theorem 4).
* `Papers.arxiv_2406_03972.theorem_adaptiveRate` (Theorem 5).
* `Papers.arxiv_2406_03972.corollary_adaptiveRate` (Corollary 5.1).
-/

open scoped Matrix Matrix.Norms.L2Operator ComplexOrder BigOperators
open MeasureTheory Filter Topology

namespace Papers.arxiv_2406_03972

section MainComplexityTheorems

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Local `NormedAlgebra ℝ` instance on `Matrix ι ι ℂ` with the `ℓ²` operator norm. -/
noncomputable local instance instL2OpNormedAlgebraRealMT : NormedAlgebra ℝ (Matrix ι ι ℂ) :=
  Matrix.l2OpNormedAlgebraReal

/-- The constant-rate threshold `B` from Theorem 4 (`main.tex:220, 230`):
`2 (‖H'(0)‖/Δ(0) + ‖H'(1)‖/Δ(1) + ∫₀¹ (4 ‖H'‖²/Δ² + ‖H''‖/Δ) ds)`. -/
@[expose] public noncomputable def constantRateBound
    (H : ℝ → Matrix ι ι ℂ) (Δ : ℝ → ℝ) : ℝ :=
  2 * (‖pathDeriv H 0‖ / Δ 0 + ‖pathDeriv H 1‖ / Δ 1 +
    ∫ s in (0 : ℝ)..1, (4 * ‖pathDeriv H s‖ ^ 2 / Δ s ^ 2 + ‖pathDeriv₂ H s‖ / Δ s))

/-- Explicit expansion of `constantRateBound`. -/
public lemma constantRateBound_eq (H : ℝ → Matrix ι ι ℂ) (Δ : ℝ → ℝ) :
    constantRateBound H Δ =
      2 * (‖pathDeriv H 0‖ / Δ 0 + ‖pathDeriv H 1‖ / Δ 1 +
        ∫ s in (0 : ℝ)..1, (4 * ‖pathDeriv H s‖ ^ 2 / Δ s ^ 2 + ‖pathDeriv₂ H s‖ / Δ s)) := rfl

/-- Nonnegativity of `constantRateBound` when `Δ > 0` on `[0, 1]`. -/
public lemma constantRateBound_nonneg {H : ℝ → Matrix ι ι ℂ} {Δ : ℝ → ℝ}
    (hΔ_pos : ∀ s ∈ Set.Icc (0 : ℝ) 1, 0 < Δ s) :
    0 ≤ constantRateBound H Δ := by
  unfold constantRateBound
  have h0 : 0 ≤ ‖pathDeriv H 0‖ / Δ 0 :=
    div_nonneg (norm_nonneg _) (le_of_lt (hΔ_pos 0 ⟨le_refl 0, zero_le_one⟩))
  have h1 : 0 ≤ ‖pathDeriv H 1‖ / Δ 1 :=
    div_nonneg (norm_nonneg _) (le_of_lt (hΔ_pos 1 ⟨zero_le_one, le_refl 1⟩))
  have hi : 0 ≤ ∫ s in (0 : ℝ)..1,
      (4 * ‖pathDeriv H s‖ ^ 2 / Δ s ^ 2 + ‖pathDeriv₂ H s‖ / Δ s) :=
    intervalIntegral.integral_nonneg (μ := volume) zero_le_one fun s hs =>
      add_nonneg (div_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (sq_nonneg _))
        (div_nonneg (norm_nonneg _) (le_of_lt (hΔ_pos s hs)))
  linarith

/-- The adaptive-rate constant `C` from Theorem 5 (`main.tex:247`):
`2 sup_{s ∈ [0,1]} (2 ‖H'(s)‖ + 4 ‖H'(s)‖² B₂ + ‖H''(s)‖ + q |Δ'(s)| ‖H'(s)‖ B₂)`. -/
@[expose] public noncomputable def adaptiveRateConst
    (H : ℝ → Matrix ι ι ℂ) (Δ : ℝ → ℝ) (q B₂ : ℝ) : ℝ :=
  2 * sSup ((fun s : ℝ =>
    2 * ‖pathDeriv H s‖ + 4 * ‖pathDeriv H s‖ ^ 2 * B₂ +
    ‖pathDeriv₂ H s‖ + q * |pathDeriv Δ s| * ‖pathDeriv H s‖ * B₂) '' Set.Icc (0 : ℝ) 1)

/-- Uniform upper bound on `adaptiveRateConst` from derivative bounds on `[0, 1]`. -/
public lemma adaptiveRateConst_le_of_bounds {H : ℝ → Matrix ι ι ℂ} {Δ : ℝ → ℝ}
    {q B₂ B₂_max MΔ M₁ M₂ : ℝ} (hq0 : 0 ≤ q) (hB₂_nn : 0 ≤ B₂) (hB₂_le : B₂ ≤ B₂_max)
    (hMΔ : 0 ≤ MΔ) (hM₁ : 0 ≤ M₁)
    (hΔ'_le : ∀ s ∈ Set.Icc (0 : ℝ) 1, |pathDeriv Δ s| ≤ MΔ)
    (hH'_le : ∀ s ∈ Set.Icc (0 : ℝ) 1, ‖pathDeriv H s‖ ≤ M₁)
    (hH''_le : ∀ s ∈ Set.Icc (0 : ℝ) 1, ‖pathDeriv₂ H s‖ ≤ M₂) :
    adaptiveRateConst H Δ q B₂ ≤
      2 * (2 * M₁ + 4 * M₁ ^ 2 * B₂_max + M₂ + q * MΔ * M₁ * B₂_max) := by
  unfold adaptiveRateConst
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  refine csSup_le (Set.Nonempty.image _ ⟨0, le_refl 0, zero_le_one⟩) ?_
  rintro _ ⟨s, hs, rfl⟩
  have h1 := hH'_le s hs; have h2 := hH''_le s hs; have h3 := hΔ'_le s hs
  have hsq : ‖pathDeriv H s‖ ^ 2 ≤ M₁ ^ 2 := by nlinarith [norm_nonneg (pathDeriv H s)]
  have hprod1 : 4 * ‖pathDeriv H s‖ ^ 2 * B₂ ≤ 4 * M₁ ^ 2 * B₂_max :=
    mul_le_mul (by linarith) hB₂_le hB₂_nn (by positivity)
  have hprod2 : q * |pathDeriv Δ s| * ‖pathDeriv H s‖ * B₂ ≤ q * MΔ * M₁ * B₂_max := by
    have ha1 : q * |pathDeriv Δ s| ≤ q * MΔ := mul_le_mul_of_nonneg_left h3 hq0
    have ha2 : q * |pathDeriv Δ s| * ‖pathDeriv H s‖ ≤ q * MΔ * M₁ :=
      mul_le_mul ha1 h1 (norm_nonneg _) (mul_nonneg hq0 hMΔ)
    exact mul_le_mul ha2 hB₂_le hB₂_nn (mul_nonneg (mul_nonneg hq0 hMΔ) hM₁)
  linarith

/-- The gap-adaptive Poisson rate `λ(s) = ε⁻¹ C / (Δ(s)^q Δ_m^{1-q})` from Theorem 5
(`main.tex:245`). -/
@[expose] public noncomputable def adaptiveRate
    (H : ℝ → Matrix ι ι ℂ) (Δ : ℝ → ℝ) (Δ_m q B₂ ε : ℝ) (s : ℝ) : ℝ :=
  ε⁻¹ * (adaptiveRateConst H Δ q B₂ / (Δ s ^ q * Δ_m ^ (1 - q)))

/-- Helper: `pathDeriv H` and `pathDeriv₂ H` are continuous on `[0, 1]` under
`SpectralAssumptions`. -/
private lemma contDiff_H_derivs_continuousOn
    {H : ℝ → Matrix ι ι ℂ} {ω₀ Δ : ℝ → ℝ} {Δ_m : ℝ}
    (hA : SpectralAssumptions H ω₀ Δ Δ_m) :
    ContinuousOn (pathDeriv H) (Set.Icc (0 : ℝ) 1) ∧
      ContinuousOn (pathDeriv₂ H) (Set.Icc (0 : ℝ) 1) := by
  have hu : UniqueDiffOn ℝ (Set.Icc (0 : ℝ) 1) := uniqueDiffOn_Icc (by norm_num)
  have h1 : ContDiffOn ℝ 1 (pathDeriv H) (Set.Icc (0 : ℝ) 1) :=
    hA.contDiff_H.derivWithin hu (by norm_num)
  exact ⟨h1.continuousOn, h1.continuousOn_derivWithin hu (by norm_num)⟩

/-- Corollary of the sharp variation-of-constants bound combined with
`projector_deriv_norm_le_sharp` (`‖P'‖ ≤ ‖H'‖ / Δ`):
`1 - Re Tr(P(1) ρ(1)) ≤ 4 ∫₀¹ ‖H'(s)‖² / (Δ(s)² λ(s)) ds`. -/
public theorem infidelity_le_four_mul_integral_Hderiv_sq_div_gap_sq_rate
    {H : ℝ → Matrix ι ι ℂ} {ω₀ Δ : ℝ → ℝ} {Δ_m : ℝ}
    (hA : SpectralAssumptions H ω₀ Δ Δ_m)
    (hΔ_cont : ContinuousOn Δ (Set.Icc (0 : ℝ) 1))
    {lam : ℝ → ℝ} (hlam_cont : ContinuousOn lam (Set.Icc (0 : ℝ) 1))
    (hlam_pos : ∀ s ∈ Set.Icc (0 : ℝ) 1, 0 < lam s)
    {ρ : ℝ → Matrix ι ι ℂ}
    (hODE : SatisfiesPhaseRandomisationODE H ω₀ Δ Δ_m hA lam ρ) :
    1 - (Matrix.trace (hA.projector 1 * ρ 1)).re ≤
      4 * ∫ s in (0 : ℝ)..1, ‖pathDeriv H s‖ ^ 2 / (Δ s ^ 2 * lam s) := by
  have h1 := infidelity_le_four_mul_integral_deriv_sq_div_rate hA hlam_cont hlam_pos hODE
  have hH'_cont : ContinuousOn (pathDeriv H) (Set.Icc 0 1) :=
    (contDiff_H_derivs_continuousOn hA).1
  have hI1 : IntervalIntegrable (fun s => ‖pathDeriv hA.projector s‖ ^ 2 / lam s) volume 0 1 :=
    (((hA.projector_regularity.2.2.2.norm.pow 2).div hlam_cont
      fun s hs => ne_of_gt (hlam_pos s hs)).mono
      (by rw [Set.uIcc_of_le zero_le_one])).intervalIntegrable
  have hI2 : IntervalIntegrable (fun s => ‖pathDeriv H s‖ ^ 2 / (Δ s ^ 2 * lam s)) volume 0 1 :=
    (((hH'_cont.norm.pow 2).div ((hΔ_cont.pow 2).mul hlam_cont)
      fun s hs => mul_ne_zero (pow_ne_zero 2 (ne_of_gt (hA.Δ_pos hs)))
        (ne_of_gt (hlam_pos s hs))).mono (by rw [Set.uIcc_of_le zero_le_one])).intervalIntegrable
  refine h1.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  refine intervalIntegral.integral_mono_on zero_le_one hI1 hI2 fun s hs => ?_
  have hsharp := hA.projector_deriv_norm_le_sharp hs
  have hsq : ‖pathDeriv hA.projector s‖ ^ 2 ≤ (‖pathDeriv H s‖ / Δ s) ^ 2 := by
    nlinarith [norm_nonneg (pathDeriv hA.projector s),
      div_nonneg (norm_nonneg (pathDeriv H s)) (le_of_lt (hA.Δ_pos hs))]
  calc
    ‖pathDeriv hA.projector s‖ ^ 2 / lam s
        ≤ (‖pathDeriv H s‖ / Δ s) ^ 2 / lam s :=
          div_le_div_of_nonneg_right hsq (le_of_lt (hlam_pos s hs))
    _ = ‖pathDeriv H s‖ ^ 2 / (Δ s ^ 2 * lam s) := by rw [div_pow, div_div]

/-- Helper: if a continuous nonnegative function on `[0, 1]` has zero integral on `[0, 1]`,
then it vanishes identically on `[0, 1]`. -/
private lemma eq_zero_on_Icc_of_integral_eq_zero {f : ℝ → ℝ}
    (hf_cont : ContinuousOn f (Set.Icc (0 : ℝ) 1))
    (hf_nn : ∀ s ∈ Set.Icc (0 : ℝ) 1, 0 ≤ f s)
    (hint : ∫ s in (0 : ℝ)..1, f s = 0) :
    ∀ s ∈ Set.Icc (0 : ℝ) 1, f s = 0 := by
  rw [intervalIntegral.integral_of_le zero_le_one,
    ← MeasureTheory.integral_Icc_eq_integral_Ioc] at hint
  have hInt : IntegrableOn f (Set.Icc 0 1) volume := hf_cont.integrableOn_Icc
  have hae : f =ᵐ[volume.restrict (Set.Icc (0 : ℝ) 1)] 0 :=
    (MeasureTheory.integral_eq_zero_iff_of_nonneg_ae
      (ae_restrict_of_forall_mem measurableSet_Icc hf_nn) hInt).mp hint
  intro s hs
  by_contra hne
  have hpos : 0 < f s := lt_of_le_of_ne (hf_nn s hs) (Ne.symm hne)
  have hopen : ∀ᶠ t in 𝓝[Set.Icc (0 : ℝ) 1] s, 0 < f t :=
    (hf_cont s hs).eventually (Ioi_mem_nhds hpos)
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hopen
  rcases hopen with ⟨δ, hδ, hball⟩
  let a : ℝ := max 0 (s - δ / 2)
  let b : ℝ := min 1 (s + δ / 2)
  have hab : a < b := by
    dsimp only [a, b]
    rw [max_lt_iff, lt_min_iff, lt_min_iff]
    exact ⟨⟨by linarith, by linarith [hs.1]⟩, ⟨by linarith [hs.2], by linarith⟩⟩
  have hsub : Set.Ioo a b ⊆ Set.Icc (0 : ℝ) 1 := fun t ht =>
    ⟨le_trans (le_max_left _ _) (le_of_lt ht.1), le_trans (le_of_lt ht.2) (min_le_left _ _)⟩
  have hmeas_pos : 0 < volume (Set.Ioo a b) := by
    rw [Real.volume_Ioo]; exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)
  have hzero_set : volume {t ∈ Set.Icc (0 : ℝ) 1 | f t ≠ 0} = 0 := by
    have h1 := ae_restrict_iff' measurableSet_Icc |>.mp hae
    have h2 : {t | t ∈ Set.Icc (0 : ℝ) 1 ∧ f t ≠ 0} ⊆
        {t | ¬(t ∈ Set.Icc (0 : ℝ) 1 → f t = 0)} := by
      intro t ⟨ht, hne'⟩ h; exact hne' (h ht)
    exact measure_mono_null h2 h1
  have hsub2 : Set.Ioo a b ⊆ {t ∈ Set.Icc (0 : ℝ) 1 | f t ≠ 0} := by
    intro t ht
    refine ⟨hsub ht, ?_⟩
    have hdist : dist t s < δ := by
      rw [Real.dist_eq, abs_lt]
      have h1 : s - δ / 2 < t := lt_of_le_of_lt (le_max_right _ _) ht.1
      have h2 : t < s + δ / 2 := lt_of_lt_of_le ht.2 (min_le_right _ _)
      constructor <;> linarith
    exact ne_of_gt (hball hdist (hsub ht))
  have h0 := measure_mono_null hsub2 hzero_set
  exact ne_of_gt hmeas_pos h0

/-- **Theorem 4** (`\label{theorem:constantRate}`, `main.tex:217-236`):
Under `SpectralAssumptions`, Algorithm 1 with constant rate `λ ≥ ε⁻¹ B` produces a state with
fidelity at least `1 - ε`, at expected normalized time `T = λ ∫₀¹ Δ(s)⁻¹ ds`. -/
public theorem theorem_constantRate
    {H : ℝ → Matrix ι ι ℂ} {ω₀ Δ : ℝ → ℝ} {Δ_m : ℝ}
    (hA : SpectralAssumptions H ω₀ Δ Δ_m)
    (hΔ_cont : ContinuousOn Δ (Set.Icc (0 : ℝ) 1))
    {ε lam : ℝ} (hε : 0 < ε)
    (hlam_ge : ε⁻¹ * constantRateBound H Δ ≤ lam)
    {ρ : ℝ → Matrix ι ι ℂ}
    (hODE : SatisfiesPhaseRandomisationODE H ω₀ Δ Δ_m hA (fun _ => lam) ρ) :
    1 - ε ≤ (Matrix.trace (hA.projector 1 * ρ 1)).re ∧
      expectedTime (fun _ => lam) Δ = lam * ∫ s in (0 : ℝ)..1, (Δ s)⁻¹ := by
  have hH_cont := contDiff_H_derivs_continuousOn hA
  have hint_cont : ContinuousOn (fun s => 4 * ‖pathDeriv H s‖ ^ 2 / Δ s ^ 2 +
      ‖pathDeriv₂ H s‖ / Δ s) (Set.Icc (0 : ℝ) 1) := by
    refine ContinuousOn.add ?_ ?_
    · exact (continuousOn_const.mul (hH_cont.1.norm.pow 2)).div (hΔ_cont.pow 2)
        fun s hs => pow_ne_zero 2 (ne_of_gt (hA.Δ_pos hs))
    · exact hH_cont.2.norm.div hΔ_cont fun s hs => ne_of_gt (hA.Δ_pos hs)
  have hint_nn : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      0 ≤ 4 * ‖pathDeriv H s‖ ^ 2 / Δ s ^ 2 + ‖pathDeriv₂ H s‖ / Δ s := fun s hs =>
    add_nonneg (div_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (sq_nonneg _))
      (div_nonneg (norm_nonneg _) (le_of_lt (hA.Δ_pos hs)))
  have hB_nn : 0 ≤ constantRateBound H Δ := by
    unfold constantRateBound
    have h0 := div_nonneg (norm_nonneg (pathDeriv H 0))
      (le_of_lt (hA.Δ_pos ⟨le_refl 0, zero_le_one⟩))
    have h1 := div_nonneg (norm_nonneg (pathDeriv H 1))
      (le_of_lt (hA.Δ_pos ⟨zero_le_one, le_refl 1⟩))
    have hi := intervalIntegral.integral_nonneg (μ := volume) zero_le_one hint_nn
    linarith
  have hlam_nn : 0 ≤ lam := le_trans (mul_nonneg (inv_nonneg.mpr (le_of_lt hε)) hB_nn) hlam_ge
  have htime : expectedTime (fun _ => lam) Δ = lam * ∫ s in (0 : ℝ)..1, (Δ s)⁻¹ :=
    expectedTime_const lam Δ
  refine ⟨?_, htime⟩
  by_cases hlam0 : lam = 0
  · -- Degenerate constant-Hamiltonian case: `B = 0`, hence `H'(s) = 0` on `[0, 1]`
    have hB0 : constantRateBound H Δ = 0 := by
      have hle : ε⁻¹ * constantRateBound H Δ ≤ 0 := by rwa [hlam0] at hlam_ge
      have hle' : constantRateBound H Δ ≤ 0 := nonpos_of_mul_nonpos_right hle (inv_pos.mpr hε)
      exact le_antisymm hle' hB_nn
    have hint0 : ∫ s in (0 : ℝ)..1,
        (4 * ‖pathDeriv H s‖ ^ 2 / Δ s ^ 2 + ‖pathDeriv₂ H s‖ / Δ s) = 0 := by
      unfold constantRateBound at hB0
      have h0 := div_nonneg (norm_nonneg (pathDeriv H 0))
        (le_of_lt (hA.Δ_pos ⟨le_refl 0, zero_le_one⟩))
      have h1 := div_nonneg (norm_nonneg (pathDeriv H 1))
        (le_of_lt (hA.Δ_pos ⟨zero_le_one, le_refl 1⟩))
      have hi := intervalIntegral.integral_nonneg (μ := volume) zero_le_one hint_nn
      linarith
    have hall0 := eq_zero_on_Icc_of_integral_eq_zero hint_cont hint_nn hint0
    have hH'0 : ∀ s ∈ Set.Icc (0 : ℝ) 1, pathDeriv H s = 0 := by
      intro s hs
      have hs0 := hall0 s hs
      have ht1 : 0 ≤ 4 * ‖pathDeriv H s‖ ^ 2 / Δ s ^ 2 := by positivity
      have ht2 : 0 ≤ ‖pathDeriv₂ H s‖ / Δ s :=
        div_nonneg (norm_nonneg _) (le_of_lt (hA.Δ_pos hs))
      have hq0 : 4 * ‖pathDeriv H s‖ ^ 2 / Δ s ^ 2 = 0 := by linarith
      have hsq0 : ‖pathDeriv H s‖ ^ 2 = 0 := by
        have hne : Δ s ^ 2 ≠ 0 := pow_ne_zero 2 (ne_of_gt (hA.Δ_pos hs))
        have hm := (div_eq_zero_iff.mp hq0).resolve_right hne
        linarith
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq0)
    have hinf0 := infidelity_eq_zero_of_pathDeriv_H_eq_zero hA hODE hH'0
    linarith
  · have hlam_pos : 0 < lam := lt_of_le_of_ne hlam_nn (Ne.symm hlam0)
    have hEB := lemma_errorBound hA (fun _ _ => hlam_pos) (differentiableOn_const lam)
      (by
        have hzero : ∀ s ∈ Set.Icc (0 : ℝ) 1, pathDeriv (fun _ : ℝ => lam) s = 0 := fun s hs =>
          (hasDerivWithinAt_const s (Set.Icc (0 : ℝ) 1) lam).derivWithin
            (uniqueDiffOn_Icc (by norm_num) s hs)
        exact (continuousOn_const (c := (0 : ℝ))).congr hzero) hODE
    have hinv_zero : ∀ s ∈ Set.Icc (0 : ℝ) 1, pathDeriv (fun _ : ℝ => lam⁻¹) s = 0 := fun s hs =>
      (hasDerivWithinAt_const s (Set.Icc (0 : ℝ) 1) lam⁻¹).derivWithin
        (uniqueDiffOn_Icc (by norm_num) s hs)
    have hP0 := (lemma_projectorDerivativeBounds hA ⟨le_refl 0, zero_le_one⟩).1
    have hP1 := (lemma_projectorDerivativeBounds hA ⟨zero_le_one, le_refl 1⟩).1
    have hInt_P'' : IntervalIntegrable (fun s => ‖lam⁻¹ • pathDeriv₂ hA.projector s‖ +
        |pathDeriv (fun _ : ℝ => lam⁻¹) s| * ‖pathDeriv hA.projector s‖) volume 0 1 := by
      have hc1 : ContinuousOn (fun s => ‖lam⁻¹ • pathDeriv₂ hA.projector s‖) (Set.Icc 0 1) :=
        (hA.projector_second_deriv_continuousOn.const_smul lam⁻¹).norm
      have hc2 : ContinuousOn (fun s => |pathDeriv (fun _ : ℝ => lam⁻¹) s| *
          ‖pathDeriv hA.projector s‖) (Set.Icc 0 1) :=
        ((continuousOn_const (c := (0 : ℝ))).congr hinv_zero).abs.mul
          hA.projector_regularity.2.2.2.norm
      exact ((hc1.add hc2).mono (by rw [Set.uIcc_of_le zero_le_one])).intervalIntegrable
    have hInt_rhs : IntervalIntegrable (fun s =>
        lam⁻¹ * (2 * (4 * ‖pathDeriv H s‖ ^ 2 / Δ s ^ 2 + ‖pathDeriv₂ H s‖ / Δ s))) volume 0 1 :=
      ((continuousOn_const.mul (continuousOn_const.mul hint_cont)).mono
        (by rw [Set.uIcc_of_le zero_le_one])).intervalIntegrable
    have hle_B : 1 - (Matrix.trace (hA.projector 1 * ρ 1)).re ≤ lam⁻¹ * constantRateBound H Δ := by
      calc
        1 - (Matrix.trace (hA.projector 1 * ρ 1)).re
            ≤ ‖lam⁻¹ • pathDeriv hA.projector 0‖ + ‖lam⁻¹ • pathDeriv hA.projector 1‖ +
              ∫ s in (0 : ℝ)..1, (‖lam⁻¹ • pathDeriv₂ hA.projector s‖ +
                |pathDeriv (fun _ : ℝ => lam⁻¹) s| * ‖pathDeriv hA.projector s‖) := hEB
        _ ≤ lam⁻¹ * (2 * (‖pathDeriv H 0‖ / Δ 0)) + lam⁻¹ * (2 * (‖pathDeriv H 1‖ / Δ 1)) +
              ∫ s in (0 : ℝ)..1,
                lam⁻¹ * (2 * (4 * ‖pathDeriv H s‖ ^ 2 / Δ s ^ 2 + ‖pathDeriv₂ H s‖ / Δ s)) := by
              gcongr
              · rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (le_of_lt hlam_pos))]
                exact mul_le_mul_of_nonneg_left (by rw [← mul_div_assoc]; exact hP0)
                  (inv_nonneg.mpr (le_of_lt hlam_pos))
              · rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (le_of_lt hlam_pos))]
                exact mul_le_mul_of_nonneg_left (by rw [← mul_div_assoc]; exact hP1)
                  (inv_nonneg.mpr (le_of_lt hlam_pos))
              · refine intervalIntegral.integral_mono_on zero_le_one hInt_P'' hInt_rhs
                  fun s hs => ?_
                rw [hinv_zero s hs, abs_zero, zero_mul, add_zero, norm_smul,
                  Real.norm_of_nonneg (inv_nonneg.mpr (le_of_lt hlam_pos))]
                have hP'' := (lemma_projectorDerivativeBounds hA hs).2
                have hrew : 2 * (4 * ‖pathDeriv H s‖ ^ 2 / Δ s ^ 2 + ‖pathDeriv₂ H s‖ / Δ s) =
                    8 * ‖pathDeriv H s‖ ^ 2 / Δ s ^ 2 + 2 * ‖pathDeriv₂ H s‖ / Δ s := by ring
                exact mul_le_mul_of_nonneg_left (by rw [hrew]; exact hP'')
                  (inv_nonneg.mpr (le_of_lt hlam_pos))
        _ = lam⁻¹ * constantRateBound H Δ := by
              rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
              unfold constantRateBound; ring
    have hlam_inv_le : lam⁻¹ * constantRateBound H Δ ≤ ε := by
      have h1 : constantRateBound H Δ ≤ ε * lam := by
        have hmul := mul_le_mul_of_nonneg_left hlam_ge (le_of_lt hε)
        rwa [← mul_assoc, mul_inv_cancel₀ (ne_of_gt hε), one_mul] at hmul
      rw [inv_mul_le_iff₀ hlam_pos]
      linarith
    linarith

/-- Helper: `B₂ > 0` whenever `∫₀¹ Δ(s)^{-(2-q)} ds ≤ B₂ Δ_m^{q-1}` under `SpectralAssumptions`. -/
public lemma B₂_pos_of_integral_bound
    {H : ℝ → Matrix ι ι ℂ} {ω₀ Δ : ℝ → ℝ} {Δ_m q B₂ : ℝ}
    (hA : SpectralAssumptions H ω₀ Δ Δ_m)
    (hΔ_cont : ContinuousOn Δ (Set.Icc (0 : ℝ) 1))
    (hq1 : q ≤ 1)
    (hB₂ : ∫ s in (0 : ℝ)..1, 1 / Δ s ^ (2 - q) ≤ B₂ * Δ_m ^ (q - 1)) :
    0 < B₂ := by
  have hge1 : ∀ s ∈ Set.Icc (0 : ℝ) 1, (1 : ℝ) ≤ 1 / Δ s ^ (2 - q) := fun s hs => by
    have hpos : 0 < Δ s := hA.Δ_pos hs
    have hle : Δ s ^ (2 - q) ≤ 1 :=
      Real.rpow_le_one (le_of_lt hpos) (hA.Δ_le_one s hs) (by linarith)
    exact (one_le_div (Real.rpow_pos_of_pos hpos _)).mpr hle
  have hcont : ContinuousOn (fun s => 1 / Δ s ^ (2 - q)) (Set.Icc 0 1) :=
    continuousOn_const.div (hΔ_cont.rpow_const fun s hs => Or.inl (ne_of_gt (hA.Δ_pos hs)))
      fun s hs => ne_of_gt (Real.rpow_pos_of_pos (hA.Δ_pos hs) _)
  have hint_ge : (1 : ℝ) ≤ ∫ s in (0 : ℝ)..1, 1 / Δ s ^ (2 - q) := by
    calc
      (1 : ℝ) = ∫ _ in (0 : ℝ)..1, (1 : ℝ) := by simp
      _ ≤ ∫ s in (0 : ℝ)..1, 1 / Δ s ^ (2 - q) :=
          intervalIntegral.integral_mono_on zero_le_one (continuous_const.intervalIntegrable _ _)
            ((hcont.mono (by rw [Set.uIcc_of_le zero_le_one])).intervalIntegrable) hge1
  have hpow_pos : 0 < Δ_m ^ (q - 1) := Real.rpow_pos_of_pos hA.Δ_m_pos _
  have hprod_pos : 0 < B₂ * Δ_m ^ (q - 1) := lt_of_lt_of_le zero_lt_one (le_trans hint_ge hB₂)
  exact pos_of_mul_pos_left hprod_pos (le_of_lt hpow_pos)

/-- Helper: `adaptiveRateConst H Δ q B₂` is bounded above by the image of `[0, 1]`, nonnegative,
and dominates `8 * B₂ * ‖H'(s)‖²` and `4 * ‖H'(s)‖` at every `s ∈ [0, 1]`. -/
public lemma adaptiveRateConst_bounds
    {H : ℝ → Matrix ι ι ℂ} {ω₀ Δ : ℝ → ℝ} {Δ_m q B₂ : ℝ}
    (hA : SpectralAssumptions H ω₀ Δ Δ_m)
    (hΔ'_bdd : BddAbove ((fun s : ℝ => |pathDeriv Δ s|) '' Set.Icc (0 : ℝ) 1))
    (hq0 : 0 ≤ q) (hB₂_nn : 0 ≤ B₂) :
    0 ≤ adaptiveRateConst H Δ q B₂ ∧
    ∀ s ∈ Set.Icc (0 : ℝ) 1,
      4 * ‖pathDeriv H s‖ + 8 * ‖pathDeriv H s‖ ^ 2 * B₂ + 2 * ‖pathDeriv₂ H s‖ +
        2 * q * |pathDeriv Δ s| * ‖pathDeriv H s‖ * B₂ ≤ adaptiveRateConst H Δ q B₂ := by
  have hH_cont := contDiff_H_derivs_continuousOn hA
  have hH'_bdd : ∃ M₁ : ℝ, 0 ≤ M₁ ∧ ∀ s ∈ Set.Icc (0 : ℝ) 1, ‖pathDeriv H s‖ ≤ M₁ := by
    obtain ⟨s₀, _, hs₀⟩ := isCompact_Icc.exists_isMaxOn ⟨0, le_refl 0, zero_le_one⟩ hH_cont.1.norm
    exact ⟨max ‖pathDeriv H s₀‖ 0, le_max_right _ _,
      fun s hs => le_trans (hs₀ hs) (le_max_left _ _)⟩
  have hH''_bdd : ∃ M₂ : ℝ, 0 ≤ M₂ ∧ ∀ s ∈ Set.Icc (0 : ℝ) 1, ‖pathDeriv₂ H s‖ ≤ M₂ := by
    obtain ⟨s₀, _, hs₀⟩ := isCompact_Icc.exists_isMaxOn ⟨0, le_refl 0, zero_le_one⟩ hH_cont.2.norm
    exact ⟨max ‖pathDeriv₂ H s₀‖ 0, le_max_right _ _,
      fun s hs => le_trans (hs₀ hs) (le_max_left _ _)⟩
  rcases hH'_bdd with ⟨M₁, hM₁_nn, hM₁⟩
  rcases hH''_bdd with ⟨M₂, hM₂_nn, hM₂⟩
  rcases hΔ'_bdd with ⟨MΔ, hMΔ⟩
  have hMΔ' : ∀ s ∈ Set.Icc (0 : ℝ) 1, |pathDeriv Δ s| ≤ max MΔ 0 := fun s hs =>
    le_trans (hMΔ ⟨s, hs, rfl⟩) (le_max_left _ _)
  have hbdd : BddAbove ((fun s : ℝ =>
      2 * ‖pathDeriv H s‖ + 4 * ‖pathDeriv H s‖ ^ 2 * B₂ +
      ‖pathDeriv₂ H s‖ + q * |pathDeriv Δ s| * ‖pathDeriv H s‖ * B₂) '' Set.Icc (0 : ℝ) 1) := by
    refine ⟨2 * M₁ + 4 * M₁ ^ 2 * B₂ + M₂ + q * max MΔ 0 * M₁ * B₂, ?_⟩
    rintro _ ⟨s, hs, rfl⟩
    have h1 := hM₁ s hs
    have h2 := hM₂ s hs
    have h3 := hMΔ' s hs
    have hsq : ‖pathDeriv H s‖ ^ 2 ≤ M₁ ^ 2 := by nlinarith [norm_nonneg (pathDeriv H s)]
    have hprod : q * |pathDeriv Δ s| * ‖pathDeriv H s‖ * B₂ ≤ q * max MΔ 0 * M₁ * B₂ := by
      have hqM : 0 ≤ q * |pathDeriv Δ s| := mul_nonneg hq0 (abs_nonneg _)
      have hqM' : q * |pathDeriv Δ s| ≤ q * max MΔ 0 := mul_le_mul_of_nonneg_left h3 hq0
      have hstep : q * |pathDeriv Δ s| * ‖pathDeriv H s‖ ≤ q * max MΔ 0 * M₁ :=
        mul_le_mul hqM' h1 (norm_nonneg _) (mul_nonneg hq0 (le_max_right _ _))
      exact mul_le_mul_of_nonneg_right hstep hB₂_nn
    nlinarith
  have hpt : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      4 * ‖pathDeriv H s‖ + 8 * ‖pathDeriv H s‖ ^ 2 * B₂ + 2 * ‖pathDeriv₂ H s‖ +
        2 * q * |pathDeriv Δ s| * ‖pathDeriv H s‖ * B₂ ≤ adaptiveRateConst H Δ q B₂ := by
    intro s hs
    have hle := le_csSup hbdd ⟨s, hs, rfl⟩
    unfold adaptiveRateConst
    linarith
  have h0_nn : 0 ≤ adaptiveRateConst H Δ q B₂ := by
    have h0 := hpt 0 ⟨le_refl 0, zero_le_one⟩
    have hterm_nn : 0 ≤ 4 * ‖pathDeriv H 0‖ + 8 * ‖pathDeriv H 0‖ ^ 2 * B₂ +
        2 * ‖pathDeriv₂ H 0‖ + 2 * q * |pathDeriv Δ 0| * ‖pathDeriv H 0‖ * B₂ := by
      have := abs_nonneg (pathDeriv Δ 0)
      have := norm_nonneg (pathDeriv H 0)
      have := norm_nonneg (pathDeriv₂ H 0)
      positivity
    linarith
  exact ⟨h0_nn, hpt⟩

/-- **Theorem 5** (`\label{theorem:adaptiveRate}`, `main.tex:242-251`):
Under `SpectralAssumptions`, if `0 ≤ q ≤ 1` and `B₁, B₂` satisfy
`∫₀¹ Δ(s)^{-(1+q)} ds ≤ B₁ Δ_m^{-q}` and `∫₀¹ Δ(s)^{-(2-q)} ds ≤ B₂ Δ_m^{q-1}`, then Algorithm 1
with the gap-adaptive schedule `λ(s) = ε⁻¹ C / (Δ(s)^q Δ_m^{1-q})` produces the target state with
fidelity at least `1 - ε` and expected normalized time `T ≤ ε⁻¹ B₁ C / Δ_m`. -/
public theorem theorem_adaptiveRate
    {H : ℝ → Matrix ι ι ℂ} {ω₀ Δ : ℝ → ℝ} {Δ_m : ℝ}
    (hA : SpectralAssumptions H ω₀ Δ Δ_m)
    (hΔ_cont : ContinuousOn Δ (Set.Icc (0 : ℝ) 1))
    (hΔ'_bdd : BddAbove ((fun s : ℝ => |pathDeriv Δ s|) '' Set.Icc (0 : ℝ) 1))
    {q B₁ B₂ ε : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hε : 0 < ε)
    (hB₁ : ∫ s in (0 : ℝ)..1, 1 / Δ s ^ (1 + q) ≤ B₁ * Δ_m ^ (-q))
    (hB₂ : ∫ s in (0 : ℝ)..1, 1 / Δ s ^ (2 - q) ≤ B₂ * Δ_m ^ (q - 1))
    {ρ : ℝ → Matrix ι ι ℂ}
    (hODE : SatisfiesPhaseRandomisationODE H ω₀ Δ Δ_m hA
      (adaptiveRate H Δ Δ_m q B₂ ε) ρ) :
    1 - ε ≤ (Matrix.trace (hA.projector 1 * ρ 1)).re ∧
      expectedTime (adaptiveRate H Δ Δ_m q B₂ ε) Δ ≤
        ε⁻¹ * (B₁ * adaptiveRateConst H Δ q B₂ / Δ_m) := by
  let C := adaptiveRateConst H Δ q B₂
  have hB₂_pos : 0 < B₂ := B₂_pos_of_integral_bound hA hΔ_cont hq1 hB₂
  have ⟨hC_nn, hC_pt⟩ := adaptiveRateConst_bounds hA hΔ'_bdd hq0 (le_of_lt hB₂_pos)
  -- Time complexity bound
  have htime : expectedTime (adaptiveRate H Δ Δ_m q B₂ ε) Δ ≤ ε⁻¹ * (B₁ * C / Δ_m) := by
    rw [expectedTime_eq_integral]
    unfold adaptiveRate
    have hcongr : ∀ s ∈ Set.uIcc (0 : ℝ) 1,
        ε⁻¹ * (C / (Δ s ^ q * Δ_m ^ (1 - q))) / Δ s =
          (ε⁻¹ * C * Δ_m ^ (q - 1)) * (1 / Δ s ^ (1 + q)) := by
      intro s hs
      rw [Set.uIcc_of_le zero_le_one] at hs
      have hΔs : 0 < Δ s := hA.Δ_pos hs
      have hpow_Δ : Δ s ^ q * Δ s = Δ s ^ (1 + q) := by
        rw [add_comm, Real.rpow_add hΔs, Real.rpow_one]
      have hpow_m : (Δ_m ^ (1 - q))⁻¹ = Δ_m ^ (q - 1) := by
        rw [← Real.rpow_neg (le_of_lt hA.Δ_m_pos)]; congr 1; ring
      have hne1 : Δ s ^ q ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos hΔs _)
      have hne2 : Δ_m ^ (1 - q) ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos hA.Δ_m_pos _)
      have hne3 : Δ s ≠ 0 := ne_of_gt hΔs
      calc
        ε⁻¹ * (C / (Δ s ^ q * Δ_m ^ (1 - q))) / Δ s
            = ε⁻¹ * C * (Δ_m ^ (1 - q))⁻¹ * (1 / (Δ s ^ q * Δ s)) := by
              field_simp [hne1, hne2, hne3]
        _ = (ε⁻¹ * C * Δ_m ^ (q - 1)) * (1 / Δ s ^ (1 + q)) := by rw [hpow_m, hpow_Δ]
    rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const_mul]
    have hfac_nn : 0 ≤ ε⁻¹ * C * Δ_m ^ (q - 1) :=
      mul_nonneg (mul_nonneg (inv_nonneg.mpr (le_of_lt hε)) hC_nn)
        (le_of_lt (Real.rpow_pos_of_pos hA.Δ_m_pos _))
    calc
      ε⁻¹ * C * Δ_m ^ (q - 1) * ∫ s in (0 : ℝ)..1, 1 / Δ s ^ (1 + q)
          ≤ ε⁻¹ * C * Δ_m ^ (q - 1) * (B₁ * Δ_m ^ (-q)) :=
            mul_le_mul_of_nonneg_left hB₁ hfac_nn
      _ = ε⁻¹ * (B₁ * C * (Δ_m ^ (q - 1) * Δ_m ^ (-q))) := by ring
      _ = ε⁻¹ * (B₁ * C / Δ_m) := by
            rw [← Real.rpow_add hA.Δ_m_pos, show q - 1 + -q = (-1 : ℝ) by ring,
              Real.rpow_neg_one, div_eq_mul_inv]
  refine ⟨?_, htime⟩
  -- Fidelity bound via sharp variation-of-constants bound (`ErrorBound.lean`)
  by_cases hC0 : C = 0
  · have hH'0 : ∀ s ∈ Set.Icc (0 : ℝ) 1, pathDeriv H s = 0 := by
      intro s hs
      have hle := hC_pt s hs
      rw [show adaptiveRateConst H Δ q B₂ = C from rfl, hC0] at hle
      have hnn1 : 0 ≤ 8 * ‖pathDeriv H s‖ ^ 2 * B₂ := by positivity
      have hnn2 : 0 ≤ 2 * ‖pathDeriv₂ H s‖ := by positivity
      have hnn3 : 0 ≤ 2 * q * |pathDeriv Δ s| * ‖pathDeriv H s‖ * B₂ := by
        have := abs_nonneg (pathDeriv Δ s); have := norm_nonneg (pathDeriv H s); positivity
      have hnorm0 : ‖pathDeriv H s‖ = 0 := le_antisymm (by linarith) (norm_nonneg _)
      exact norm_eq_zero.mp hnorm0
    have hinf0 := infidelity_eq_zero_of_pathDeriv_H_eq_zero hA hODE hH'0
    linarith
  · have hC_pos : 0 < C := lt_of_le_of_ne hC_nn (Ne.symm hC0)
    have hlam_cont : ContinuousOn (adaptiveRate H Δ Δ_m q B₂ ε) (Set.Icc 0 1) := by
      unfold adaptiveRate
      refine continuousOn_const.mul (continuousOn_const.div ?_ ?_)
      · exact (hΔ_cont.rpow_const
          fun s hs => Or.inl (ne_of_gt (hA.Δ_pos hs))).mul continuousOn_const
      · intro s hs
        exact mul_ne_zero (ne_of_gt (Real.rpow_pos_of_pos (hA.Δ_pos hs) _))
          (ne_of_gt (Real.rpow_pos_of_pos hA.Δ_m_pos _))
    have hlam_pos : ∀ s ∈ Set.Icc (0 : ℝ) 1, 0 < adaptiveRate H Δ Δ_m q B₂ ε s := fun s hs => by
      unfold adaptiveRate
      exact mul_pos (inv_pos.mpr hε) (div_pos hC_pos
        (mul_pos (Real.rpow_pos_of_pos (hA.Δ_pos hs) _) (Real.rpow_pos_of_pos hA.Δ_m_pos _)))
    have hsharp := infidelity_le_four_mul_integral_Hderiv_sq_div_gap_sq_rate
      hA hΔ_cont hlam_cont hlam_pos hODE
    have hH_cont := contDiff_H_derivs_continuousOn hA
    have hI1 : IntervalIntegrable (fun s => ‖pathDeriv H s‖ ^ 2 /
        (Δ s ^ 2 * adaptiveRate H Δ Δ_m q B₂ ε s)) volume 0 1 :=
      (((hH_cont.1.norm.pow 2).div ((hΔ_cont.pow 2).mul hlam_cont)
        fun s hs => mul_ne_zero (pow_ne_zero 2 (ne_of_gt (hA.Δ_pos hs)))
          (ne_of_gt (hlam_pos s hs))).mono
        (by rw [Set.uIcc_of_le zero_le_one])).intervalIntegrable
    have hI2 : IntervalIntegrable (fun s =>
        (ε * Δ_m ^ (1 - q) / (8 * B₂)) * (1 / Δ s ^ (2 - q))) volume 0 1 :=
      ((continuousOn_const.mul (continuousOn_const.div
        (hΔ_cont.rpow_const fun s hs => Or.inl (ne_of_gt (hA.Δ_pos hs)))
        fun s hs => ne_of_gt (Real.rpow_pos_of_pos (hA.Δ_pos hs) _))).mono
        (by rw [Set.uIcc_of_le zero_le_one])).intervalIntegrable
    have hinf_le : 1 - (Matrix.trace (hA.projector 1 * ρ 1)).re ≤ ε / 2 := by
      calc
        1 - (Matrix.trace (hA.projector 1 * ρ 1)).re
            ≤ 4 * ∫ s in (0 : ℝ)..1,
                ‖pathDeriv H s‖ ^ 2 / (Δ s ^ 2 * adaptiveRate H Δ Δ_m q B₂ ε s) := hsharp
        _ ≤ 4 * ∫ s in (0 : ℝ)..1, (ε * Δ_m ^ (1 - q) / (8 * B₂)) * (1 / Δ s ^ (2 - q)) := by
              refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
              refine intervalIntegral.integral_mono_on zero_le_one hI1 hI2 fun s hs => ?_
              have h8 : 8 * ‖pathDeriv H s‖ ^ 2 * B₂ ≤ C := by
                have hle := hC_pt s hs
                have h1 : 0 ≤ 4 * ‖pathDeriv H s‖ := by positivity
                have h2 : 0 ≤ 2 * ‖pathDeriv₂ H s‖ := by positivity
                have h3 : 0 ≤ 2 * q * |pathDeriv Δ s| * ‖pathDeriv H s‖ * B₂ := by
                  have := abs_nonneg (pathDeriv Δ s); have :=
                    norm_nonneg (pathDeriv H s); positivity
                linarith
              have hΔs : 0 < Δ s := hA.Δ_pos hs
              have hpow_split : Δ s ^ 2 / Δ s ^ q = Δ s ^ (2 - q) := by
                rw [Real.rpow_sub hΔs, Real.rpow_two]
              have hrew : ‖pathDeriv H s‖ ^ 2 / (Δ s ^ 2 * adaptiveRate H Δ Δ_m q B₂ ε s) =
                  (‖pathDeriv H s‖ ^ 2 / C) * (ε * Δ_m ^ (1 - q)) * (1 / Δ s ^ (2 - q)) := by
                unfold adaptiveRate
                rw [show adaptiveRateConst H Δ q B₂ = C from rfl]
                have hneC : C ≠ 0 := ne_of_gt hC_pos
                have hneε : ε ≠ 0 := ne_of_gt hε
                have hneΔ : Δ s ≠ 0 := ne_of_gt hΔs
                have hneΔq : Δ s ^ q ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos hΔs _)
                have hneΔm : Δ_m ^ (1 - q) ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos hA.Δ_m_pos _)
                rw [← hpow_split]
                field_simp [hneC, hneε, hneΔ, hneΔq, hneΔm]
              rw [hrew]
              have hdiv_le : ‖pathDeriv H s‖ ^ 2 / C ≤ 1 / (8 * B₂) := by
                rw [div_le_div_iff₀ hC_pos (by positivity : 0 < 8 * B₂)]; linarith
              have hfac_nn : 0 ≤ (ε * Δ_m ^ (1 - q)) * (1 / Δ s ^ (2 - q)) :=
                mul_nonneg (mul_nonneg (le_of_lt hε) (le_of_lt (Real.rpow_pos_of_pos hA.Δ_m_pos _)))
                  (div_nonneg zero_le_one (le_of_lt (Real.rpow_pos_of_pos hΔs _)))
              calc
                (‖pathDeriv H s‖ ^ 2 / C) * (ε * Δ_m ^ (1 - q)) * (1 / Δ s ^ (2 - q))
                    = (‖pathDeriv H s‖ ^ 2 / C) * ((ε * Δ_m ^ (1 - q)) * (1 / Δ s ^ (2 - q))) := by
                      ring
                _ ≤ (1 / (8 * B₂)) * ((ε * Δ_m ^ (1 - q)) * (1 / Δ s ^ (2 - q))) :=
                      mul_le_mul_of_nonneg_right hdiv_le hfac_nn
                _ = (ε * Δ_m ^ (1 - q) / (8 * B₂)) * (1 / Δ s ^ (2 - q)) := by ring
        _ = 4 * ((ε * Δ_m ^ (1 - q) / (8 * B₂)) * ∫ s in (0 : ℝ)..1, 1 / Δ s ^ (2 - q)) := by
              rw [intervalIntegral.integral_const_mul]
        _ ≤ 4 * ((ε * Δ_m ^ (1 - q) / (8 * B₂)) * (B₂ * Δ_m ^ (q - 1))) := by
              gcongr
              exact div_nonneg (mul_nonneg (le_of_lt hε)
                (le_of_lt (Real.rpow_pos_of_pos hA.Δ_m_pos _))) (by positivity)
        _ = ε / 2 := by
              have hpow1 : Δ_m ^ (1 - q) * Δ_m ^ (q - 1) = 1 := by
                rw [← Real.rpow_add hA.Δ_m_pos, show 1 - q + (q - 1) = 0 by ring, Real.rpow_zero]
              have hneB : B₂ ≠ 0 := ne_of_gt hB₂_pos
              calc
                4 * (ε * Δ_m ^ (1 - q) / (8 * B₂) * (B₂ * Δ_m ^ (q - 1)))
                    = (ε / 2) * (B₂ / B₂) * (Δ_m ^ (1 - q) * Δ_m ^ (q - 1)) := by ring
                _ = ε / 2 := by rw [div_self hneB, hpow1, mul_one, mul_one]
    linarith

/-- **Corollary 5.1** (`\label{corollary:adaptiveRate}`, `main.tex:252-254`):
For any family of Hamiltonian paths satisfying `SpectralAssumptions`, uniform derivative bounds
`|Δ'| ≤ M_Δ`, `‖H'‖ ≤ M₁`, `‖H''‖ ≤ M₂`, and `∫₀¹ Δ(s)^{-p} ds ≤ K(p) Δ_m^{1-p}` for all `p > 1`,
for every `q ∈ (0, 1)` there exists an instance-independent constant `K_q ≥ 0` such that the
adaptive schedule of Theorem 5 achieves fidelity `≥ 1 - ε` in expected time `T ≤ K_q ε⁻¹ Δ_m⁻¹`. -/
public theorem corollary_adaptiveRate
    {α : Type*} {ι : α → Type*} [∀ a, Fintype (ι a)] [∀ a, DecidableEq (ι a)]
    (H : (a : α) → ℝ → Matrix (ι a) (ι a) ℂ) (ω₀ Δ : α → ℝ → ℝ) (Δ_m : α → ℝ)
    (hA : ∀ a, SpectralAssumptions (H a) (ω₀ a) (Δ a) (Δ_m a))
    (hΔ_cont : ∀ a, ContinuousOn (Δ a) (Set.Icc (0 : ℝ) 1))
    {K : ℝ → ℝ} (hgap_int : ∀ p : ℝ, 1 < p → ∀ a,
      ∫ s in (0 : ℝ)..1, 1 / Δ a s ^ p ≤ K p * Δ_m a ^ (1 - p))
    {MΔ M₁ M₂ : ℝ} (hMΔ_nn : 0 ≤ MΔ) (hM₁_nn : 0 ≤ M₁) (hM₂_nn : 0 ≤ M₂)
    (hΔ'_le : ∀ a, ∀ s ∈ Set.Icc (0 : ℝ) 1, |pathDeriv (Δ a) s| ≤ MΔ)
    (hH'_le : ∀ a, ∀ s ∈ Set.Icc (0 : ℝ) 1, ‖pathDeriv (H a) s‖ ≤ M₁)
    (hH''_le : ∀ a, ∀ s ∈ Set.Icc (0 : ℝ) 1, ‖pathDeriv₂ (H a) s‖ ≤ M₂)
    {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    ∃ Kq : ℝ, 0 ≤ Kq ∧ ∀ (a : α) {ε : ℝ}, 0 < ε →
      ∀ {ρ : ℝ → Matrix (ι a) (ι a) ℂ},
      SatisfiesPhaseRandomisationODE (H a) (ω₀ a) (Δ a) (Δ_m a) (hA a)
        (adaptiveRate (H a) (Δ a) (Δ_m a) q (K (2 - q)) ε) ρ →
      1 - ε ≤ (Matrix.trace ((hA a).projector 1 * ρ 1)).re ∧
        expectedTime (adaptiveRate (H a) (Δ a) (Δ_m a) q (K (2 - q)) ε) (Δ a) ≤
          Kq * ε⁻¹ * (Δ_m a)⁻¹ := by
  let B₁ := max (K (1 + q)) 0
  let B₂ := max (K (2 - q)) 0
  let Cmax : ℝ := 2 * (2 * M₁ + 4 * M₁ ^ 2 * B₂ + M₂ + q * MΔ * M₁ * B₂)
  have hCmax_nn : 0 ≤ Cmax := by
    dsimp only [Cmax, B₂]
    have hB₂_nn : 0 ≤ max (K (2 - q)) 0 := le_max_right _ _
    positivity
  refine ⟨B₁ * Cmax, mul_nonneg (le_max_right _ _) hCmax_nn, ?_⟩
  intro a ε hε ρ hODE
  have hΔ'_bdd : BddAbove ((fun s : ℝ => |pathDeriv (Δ a) s|) '' Set.Icc (0 : ℝ) 1) :=
    ⟨MΔ, by rintro _ ⟨s, hs, rfl⟩; exact hΔ'_le a s hs⟩
  have hB₁_int : ∫ s in (0 : ℝ)..1, 1 / Δ a s ^ (1 + q) ≤ K (1 + q) * Δ_m a ^ (-q) := by
    have h := hgap_int (1 + q) (by linarith) a
    rwa [show (1 : ℝ) - (1 + q) = -q by ring] at h
  have hB₂_int : ∫ s in (0 : ℝ)..1, 1 / Δ a s ^ (2 - q) ≤ K (2 - q) * Δ_m a ^ (q - 1) := by
    have h := hgap_int (2 - q) (by linarith) a
    rwa [show (1 : ℝ) - (2 - q) = q - 1 by ring] at h
  have hthm := theorem_adaptiveRate (hA a) (hΔ_cont a) hΔ'_bdd (le_of_lt hq0) (le_of_lt hq1) hε
    hB₁_int hB₂_int hODE
  refine ⟨hthm.1, ?_⟩
  have hB₂_pos : 0 < K (2 - q) :=
    B₂_pos_of_integral_bound (hA a) (hΔ_cont a) (le_of_lt hq1) hB₂_int
  have hB₂_le : K (2 - q) ≤ B₂ := le_max_left _ _
  have hC_le : adaptiveRateConst (H a) (Δ a) q (K (2 - q)) ≤ Cmax := by
    unfold adaptiveRateConst
    dsimp only [Cmax]
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    refine csSup_le (Set.Nonempty.image _ ⟨0, le_refl 0, zero_le_one⟩) ?_
    rintro _ ⟨s, hs, rfl⟩
    have h1 := hH'_le a s hs
    have h2 := hH''_le a s hs
    have h3 := hΔ'_le a s hs
    have hsq : ‖pathDeriv (H a) s‖ ^ 2 ≤ M₁ ^ 2 := by nlinarith [norm_nonneg (pathDeriv (H a) s)]
    have hprod1 : 4 * ‖pathDeriv (H a) s‖ ^ 2 * K (2 - q) ≤ 4 * M₁ ^ 2 * B₂ :=
      mul_le_mul (by linarith) hB₂_le (le_of_lt hB₂_pos) (by positivity)
    have hprod2 : q * |pathDeriv (Δ a) s| * ‖pathDeriv (H a) s‖ * K (2 - q) ≤
        q * MΔ * M₁ * B₂ := by
      have ha1 : q * |pathDeriv (Δ a) s| ≤ q * MΔ :=
        mul_le_mul_of_nonneg_left h3 (le_of_lt hq0)
      have ha2 : q * |pathDeriv (Δ a) s| * ‖pathDeriv (H a) s‖ ≤ q * MΔ * M₁ :=
        mul_le_mul ha1 h1 (norm_nonneg _) (mul_nonneg (le_of_lt hq0) hMΔ_nn)
      exact mul_le_mul ha2 hB₂_le (le_of_lt hB₂_pos)
        (mul_nonneg (mul_nonneg (le_of_lt hq0) hMΔ_nn) hM₁_nn)
    linarith
  have hC_nn := (adaptiveRateConst_bounds (hA a) hΔ'_bdd (le_of_lt hq0) (le_of_lt hB₂_pos)).1
  have hB₁_le : K (1 + q) ≤ B₁ := le_max_left _ _
  have hK1C : K (1 + q) * adaptiveRateConst (H a) (Δ a) q (K (2 - q)) ≤ B₁ * Cmax :=
    mul_le_mul hB₁_le hC_le hC_nn (le_max_right _ _)
  calc
    expectedTime (adaptiveRate (H a) (Δ a) (Δ_m a) q (K (2 - q)) ε) (Δ a)
        ≤ ε⁻¹ * (K (1 + q) * adaptiveRateConst (H a) (Δ a) q (K (2 - q)) / Δ_m a) := hthm.2
    _ ≤ ε⁻¹ * (B₁ * Cmax / Δ_m a) := by
          gcongr
          exact le_of_lt (hA a).Δ_m_pos
    _ = B₁ * Cmax * ε⁻¹ * (Δ_m a)⁻¹ := by rw [div_eq_mul_inv]; ring

end MainComplexityTheorems

end Papers.arxiv_2406_03972
