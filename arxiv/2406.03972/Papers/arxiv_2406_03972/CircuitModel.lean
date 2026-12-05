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


public import Papers.arxiv_2406_03972.Defs
public import Papers.arxiv_2406_03972.ProjectorBounds
public import Papers.arxiv_2406_03972.PhaseRandomisation
public import Papers.arxiv_2406_03972.MainTheorems
public import Papers.arxiv_2406_03972.JacobiAnger
public import Papers.arxiv_2406_03972.NoisyErrorBound
import CslibFrontier.Foundations.LinearAlgebra.Matrix.PosSemidefTrace
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Circuit-Model Query Complexity with Imperfect Hamiltonian Simulation (Appendix B)

This module formalizes Theorems 14, 15, and Corollary 15.1 (`main.tex:505, 536-609`) of
Cunningham and Roland (`arXiv:2406.03972`), analysing Algorithm 2 (Poisson-distributed phase
randomisation with imperfect block-encoded Hamiltonian simulation from Proposition 11):

* **Theorem 14** (`\label{theorem:constantRateWithError}`, `main.tex:536-560`): Constant-rate
  fidelity `≥ 1 - ε` and repaired query complexity (with public counterexample
  `theorem_constantRateWithError_literal_query_counterexample` refuting the missing factor of `3`
  on `log(λ) + 1` in `main.tex:542, 558`).
* **Theorem 15** (`\label{theorem:adaptiveRateWithError}`, `main.tex:562-606`): Gap-adaptive
  fidelity `≥ 1 - ε` and query complexity bound.
* **Corollary 15.1** (`\label{corollary:adaptiveRateWithError}`, `main.tex:607-609`):
  Asymptotic `O(Δ_m⁻¹ ε⁻¹ log(ε⁻¹))` query scaling for `1/2 < q < 1`.

## Main definitions

* `Papers.arxiv_2406_03972.expectedQueries`: Expected block-encoding queries `Q`
  (`main.tex:505`).
* `Papers.arxiv_2406_03972.adaptiveRateWithError` and
  `Papers.arxiv_2406_03972.adaptiveSimError`: Theorem 15 parameters (`main.tex:565-566`).

## Main results

* `Papers.arxiv_2406_03972.theorem_constantRateWithError` (Theorem 14) and
  `Papers.arxiv_2406_03972.theorem_constantRateWithError_literal_query_counterexample`.
* `Papers.arxiv_2406_03972.theorem_adaptiveRateWithError` (Theorem 15).
* `Papers.arxiv_2406_03972.corollary_adaptiveRateWithError` (Corollary 15.1).
-/

open scoped Matrix Matrix.Norms.L2Operator ComplexOrder BigOperators
open MeasureTheory Filter Topology

namespace Papers.arxiv_2406_03972

section QueryComplexityAndTheorems14And15

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Local `NormedAlgebra ℝ` instance on `Matrix ι ι ℂ` with the `ℓ²` operator norm. -/
noncomputable local instance instL2OpNormedAlgebraRealThms : NormedAlgebra ℝ (Matrix ι ι ℂ) :=
  Matrix.l2OpNormedAlgebraReal

/-- Expected number of block-encoding queries `Q` (`main.tex:505`) for Algorithm 2 using
Proposition 11:
`Q = 3 ∫₀¹ (e α t₀ / (2 Δ(s)) + log(2 c / δ(s)) + 1) λ(s) ds`. -/
@[expose] public noncomputable def expectedQueries
    (α : ℝ) (Δ lam δ : ℝ → ℝ) : ℝ :=
  3 * ∫ s in (0 : ℝ)..1,
    (Real.exp 1 * α * phaseRandomisationConst / (2 * Δ s) +
      Real.log (2 * simConst / δ s) + 1) * lam s

omit [DecidableEq ι] in
/-- Nonnegativity of `Re Tr(P(1) ρ(1))` for any orthogonal projector `P(1)` and PSD `ρ(1)`. -/
private lemma re_trace_projector_mul_posSemidef_nonneg
    {P ρ : Matrix ι ι ℂ} (hP : IsOrthogonalProjector P) (hρ : ρ.PosSemidef) :
    0 ≤ (Matrix.trace (P * ρ)).re :=
  (Complex.nonneg_iff.mp (Matrix.PosSemidef.trace_mul_nonneg hP.posSemidef hρ)).1

/-- **Theorem 14** (`\label{theorem:constantRateWithError}`, `main.tex:536-560`, with the repaired
query complexity factor `3 (log λ + 1)`):
Under `SpectralAssumptions`, Algorithm 2 with constant rate
`λ ≥ ε⁻¹ · 4 (‖H'(0)‖/Δ(0) + ‖H'(1)‖/Δ(1) + ∫₀¹ (4 ‖H'‖²/Δ² + ‖H''‖/Δ) ds)` (`λ > 0`) and
contraction simulation error `δ = 4 ε / (27 λ)` produces the target state with fidelity at least
`1 - ε`, at expected query complexity
`Q = λ (3/2 e α t₀ ∫₀¹ Δ⁻¹ ds + 3 log(27 c / (2 ε)) + 3 log λ + 3)`. -/
public theorem theorem_constantRateWithError
    {H : ℝ → Matrix ι ι ℂ} {ω₀ Δ : ℝ → ℝ} {Δ_m : ℝ}
    (hA : SpectralAssumptions H ω₀ Δ Δ_m)
    (hΔ_cont : ContinuousOn Δ (Set.Icc (0 : ℝ) 1))
    {α ε lam : ℝ} (hε : 0 < ε) (hlam_pos : 0 < lam)
    (hlam_ge : ε⁻¹ * (2 * constantRateBound H Δ) ≤ lam)
    {A : ℝ → ℝ → Matrix ι ι ℂ}
    (hA_meas : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      AEStronglyMeasurable (A s) (phaseRandomisationMeasure (Δ s)))
    (hA_contr : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t : ℝ, ‖A s t‖ ≤ 1)
    (hA_approx : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t : ℝ,
      ‖NormedSpace.exp ((-Complex.I * (t : ℂ)) • H s) - A s t‖ ≤ 4 * ε / (27 * lam))
    {ρ : ℝ → Matrix ι ι ℂ}
    (hODE : SatisfiesNoisyPhaseRandomisationODE H ω₀ Δ Δ_m hA A (fun _ => lam) ρ) :
    1 - ε ≤ (Matrix.trace (hA.projector 1 * ρ 1)).re ∧
    expectedQueries α Δ (fun _ => lam) (fun _ => 4 * ε / (27 * lam)) =
      lam * (Real.exp 1 * α * phaseRandomisationConst * (3 / 2) *
        (∫ s in (0 : ℝ)..1, 1 / Δ s) + 3 * Real.log (27 * simConst / (2 * ε)) +
        3 * Real.log lam + 3) := by
  -- Part A: Exact query complexity identity
  have hQ : expectedQueries α Δ (fun _ => lam) (fun _ => 4 * ε / (27 * lam)) =
      lam * (Real.exp 1 * α * phaseRandomisationConst * (3 / 2) *
        (∫ s in (0 : ℝ)..1, 1 / Δ s) + 3 * Real.log (27 * simConst / (2 * ε)) +
        3 * Real.log lam + 3) := by
    unfold expectedQueries
    have hlog : Real.log (2 * simConst / (4 * ε / (27 * lam))) =
        Real.log (27 * simConst / (2 * ε)) + Real.log lam := by
      have harg : 2 * simConst / (4 * ε / (27 * lam)) = (27 * simConst / (2 * ε)) * lam := by
        field_simp [ne_of_gt hε, ne_of_gt hlam_pos]; ring
      rw [harg, Real.log_mul (ne_of_gt (div_pos (mul_pos (by norm_num)
        (zero_lt_one.trans simConst_gt_one)) (by positivity))) (ne_of_gt hlam_pos)]
    have hI1 : IntervalIntegrable (fun s =>
        Real.exp 1 * α * phaseRandomisationConst / (2 * Δ s) * lam) volume 0 1 :=
      (((continuousOn_const.div (continuousOn_const.mul hΔ_cont)
        fun s hs => mul_ne_zero two_ne_zero (ne_of_gt (hA.Δ_pos hs))).mul
        continuousOn_const).mono (by rw [Set.uIcc_of_le zero_le_one])).intervalIntegrable
    have hsplit : ∀ s : ℝ,
        (Real.exp 1 * α * phaseRandomisationConst / (2 * Δ s) +
          Real.log (2 * simConst / (4 * ε / (27 * lam))) + 1) * lam =
        Real.exp 1 * α * phaseRandomisationConst / (2 * Δ s) * lam +
          (Real.log (27 * simConst / (2 * ε)) + Real.log lam + 1) * lam := fun s => by
      rw [hlog]; ring
    simp_rw [hsplit]
    rw [intervalIntegral.integral_add hI1 (continuous_const.intervalIntegrable _ _)]
    have hpull : ∀ s : ℝ, Real.exp 1 * α * phaseRandomisationConst / (2 * Δ s) * lam =
        (Real.exp 1 * α * phaseRandomisationConst * lam / 2) * (1 / Δ s) := fun s => by ring
    simp_rw [hpull]
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const]
    simp only [sub_zero, smul_eq_mul, one_mul]
    ring
  refine ⟨?_, hQ⟩
  -- Part B: Unconditional fidelity bound `1 - ε ≤ Re Tr(P(1) ρ(1))`
  by_cases hε1 : 1 ≤ ε
  · linarith [re_trace_projector_mul_posSemidef_nonneg
      (hA.isOrthogonalProjector ⟨zero_le_one, le_refl 1⟩)
      (hODE.posSemidef 1 ⟨zero_le_one, le_refl 1⟩)]
  push Not at hε1
  have hH_cont := contDiff_H_derivs_continuousOn_cm hA
  have hH'_cont : ContinuousOn (pathDeriv H) (Set.Icc 0 1) := hH_cont.1
  have hH''_cont : ContinuousOn (pathDeriv₂ H) (Set.Icc 0 1) := hH_cont.2
  have hI_sq : IntervalIntegrable (fun s => ‖pathDeriv H s‖ ^ 2 / Δ s ^ 2) volume 0 1 :=
    (((hH'_cont.norm.pow 2).div (hΔ_cont.pow 2)
      fun s hs => pow_ne_zero 2 (ne_of_gt (hA.Δ_pos hs))).mono
      (by rw [Set.uIcc_of_le zero_le_one])).intervalIntegrable
  have hI_d2 : IntervalIntegrable (fun s => ‖pathDeriv₂ H s‖ / Δ s) volume 0 1 :=
    ((hH''_cont.norm.div hΔ_cont fun s hs => ne_of_gt (hA.Δ_pos hs)).mono
      (by rw [Set.uIcc_of_le zero_le_one])).intervalIntegrable
  -- Extract `16 ∫₀¹ ‖H'‖² / Δ² ≤ ε λ` from `hlam_ge`
  have hsq_le : 16 * ∫ s in (0 : ℝ)..1, ‖pathDeriv H s‖ ^ 2 / Δ s ^ 2 ≤ ε * lam := by
    have hmul : 2 * constantRateBound H Δ ≤ ε * lam := by
      have h := mul_le_mul_of_nonneg_left hlam_ge (le_of_lt hε)
      rwa [← mul_assoc, mul_inv_cancel₀ (ne_of_gt hε), one_mul] at h
    rw [constantRateBound_eq] at hmul
    have h0_nn : 0 ≤ ‖pathDeriv H 0‖ / Δ 0 :=
      div_nonneg (norm_nonneg _) (le_of_lt (hA.Δ_pos ⟨le_refl 0, zero_le_one⟩))
    have h1_nn : 0 ≤ ‖pathDeriv H 1‖ / Δ 1 :=
      div_nonneg (norm_nonneg _) (le_of_lt (hA.Δ_pos ⟨zero_le_one, le_refl 1⟩))
    have hd2_nn : 0 ≤ ∫ s in (0 : ℝ)..1, ‖pathDeriv₂ H s‖ / Δ s :=
      intervalIntegral.integral_nonneg zero_le_one fun s hs =>
        div_nonneg (norm_nonneg _) (le_of_lt (hA.Δ_pos hs))
    have hsplit_int : ∫ s in (0 : ℝ)..1,
        (4 * ‖pathDeriv H s‖ ^ 2 / Δ s ^ 2 + ‖pathDeriv₂ H s‖ / Δ s) =
        4 * (∫ s in (0 : ℝ)..1, ‖pathDeriv H s‖ ^ 2 / Δ s ^ 2) +
          ∫ s in (0 : ℝ)..1, ‖pathDeriv₂ H s‖ / Δ s := by
      have hrew : ∀ s : ℝ,
          4 * ‖pathDeriv H s‖ ^ 2 / Δ s ^ 2 = 4 * (‖pathDeriv H s‖ ^ 2 / Δ s ^ 2) :=
        fun s => by ring
      simp_rw [hrew]
      rw [intervalIntegral.integral_add (hI_sq.const_mul 4) hI_d2,
        intervalIntegral.integral_const_mul]
    rw [hsplit_int] at hmul
    linarith
  have hvoc := noisy_infidelity_variation_of_constants hA hΔ_cont continuousOn_const
    hA_meas hA_contr hA_approx continuousOn_const (fun _ _ => hlam_pos) hODE
  dsimp only at hvoc
  have hΛ_eq : ∀ t : ℝ, (∫ _ in (0 : ℝ)..t, lam) = lam * t := fun t => by
    rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_comm]
  have h3δ : lam * (3 * (4 * ε / (27 * lam))) = 4 * ε / 9 := by
    field_simp [ne_of_gt hlam_pos]; ring
  have ht1 : ∫ _ in (0 : ℝ)..1, lam * (3 * (4 * ε / (27 * lam))) = 4 * ε / 9 := by
    simp [h3δ]
  have ht2 : 4 * ∫ s in (0 : ℝ)..1, ‖pathDeriv H s‖ ^ 2 / (Δ s ^ 2 * lam) ≤ ε / 4 := by
    have hrew : ∀ s : ℝ, ‖pathDeriv H s‖ ^ 2 / (Δ s ^ 2 * lam) =
        lam⁻¹ * (‖pathDeriv H s‖ ^ 2 / Δ s ^ 2) := fun s => by
      rw [div_mul_eq_div_div, div_eq_mul_inv, mul_comm]
    simp_rw [hrew, intervalIntegral.integral_const_mul]
    have hmul : lam⁻¹ * (∫ s in (0 : ℝ)..1, ‖pathDeriv H s‖ ^ 2 / Δ s ^ 2) ≤ ε / 16 := by
      rw [inv_mul_le_iff₀ hlam_pos]; linarith
    linarith
  -- Bound the third term via AM-GM:
  -- `2 ‖P'(s)‖ e^{-λ(s-u)} ≤ (2/(ελ)) ‖P'(s)‖² + (ελ/2) e^{-2λ(s-u)}`
  have ht3 : ∫ u in (0 : ℝ)..1, (lam * (3 * (4 * ε / (27 * lam)))) *
      (∫ s in u..1, 2 * ‖pathDeriv hA.projector s‖ *
        Real.exp (-((∫ _ in (0 : ℝ)..s, lam) - ∫ _ in (0 : ℝ)..u, lam))) ≤ ε / 6 := by
    have hinner_le : ∀ u ∈ Set.Icc (0 : ℝ) 1,
        ∫ s in u..1, 2 * ‖pathDeriv hA.projector s‖ *
          Real.exp (-((∫ _ in (0 : ℝ)..s, lam) - ∫ _ in (0 : ℝ)..u, lam)) ≤ 3 / 8 := by
      intro u hu
      have hsub : Set.uIcc u 1 ⊆ Set.Icc 0 1 := by
        rw [Set.uIcc_of_le hu.2]; exact Set.Icc_subset_Icc_left hu.1
      simp_rw [hΛ_eq]
      have hI_lhs : IntervalIntegrable (fun s => 2 * ‖pathDeriv hA.projector s‖ *
          Real.exp (-(lam * s - lam * u))) volume u 1 :=
        ((continuousOn_const.mul (hA.projector_regularity.2.2.2.mono hsub).norm).mul
          (Real.continuous_exp.comp
            ((continuous_const.mul continuous_id).sub continuous_const).neg).continuousOn)
          |>.intervalIntegrable
      have hI_r1 : IntervalIntegrable (fun s =>
          (2 / (ε * lam)) * (‖pathDeriv H s‖ ^ 2 / Δ s ^ 2)) volume u 1 :=
        (continuousOn_const.mul ((hH'_cont.mono hsub).norm.pow 2 |>.div ((hΔ_cont.mono hsub).pow 2)
          fun s hs => pow_ne_zero 2 (ne_of_gt (hA.Δ_pos (hsub hs))))).intervalIntegrable
      have hI_r2 : IntervalIntegrable (fun s =>
          (ε * lam / 2) * Real.exp (-(2 * lam * (s - u)))) volume u 1 :=
        (continuous_const.mul (Real.continuous_exp.comp
          ((continuous_const.mul (continuous_id.sub continuous_const)).neg))).intervalIntegrable _ _
      have hexp_int : ∫ s in u..1, (ε * lam / 2) * Real.exp (-(2 * lam * (s - u))) =
          (ε / 4) * (1 - Real.exp (-(2 * lam * (1 - u)))) := by
        have hderiv : ∀ s ∈ Set.Icc (0 : ℝ) 1,
            HasDerivWithinAt (fun t => -(ε / 4) * Real.exp (-(2 * lam * (t - u))))
              ((ε * lam / 2) * Real.exp (-(2 * lam * (s - u)))) (Set.Icc 0 1) s := fun s _ => by
          have hd1 := (((hasDerivAt_id s).sub_const u).const_mul (2 * lam)).neg
          have hd2 := (hd1.exp.const_mul (-(ε / 4))).hasDerivWithinAt (s := Set.Icc 0 1)
          convert hd2 using 1
          · funext t; simp only [Pi.neg_apply, id_eq]
          · simp only [Pi.neg_apply, id_eq]; ring
        rw [integral_eq_sub_of_hasDerivWithinAt_Icc_cm hu.1 hu.2 (le_refl 1) hderiv hI_r2]
        simp; ring
      have hpart_le : ∫ s in u..1, ‖pathDeriv H s‖ ^ 2 / Δ s ^ 2 ≤
          ∫ s in (0 : ℝ)..1, ‖pathDeriv H s‖ ^ 2 / Δ s ^ 2 := by
        have hsplit := intervalIntegral.integral_add_adjacent_intervals
          (hI_sq.mono_set (by
            rw [Set.uIcc_of_le hu.1, Set.uIcc_of_le zero_le_one]
            exact Set.Icc_subset_Icc_right hu.2))
          (hI_sq.mono_set (by
            rw [Set.uIcc_of_le hu.2, Set.uIcc_of_le zero_le_one]
            exact Set.Icc_subset_Icc_left hu.1))
        have hnn : 0 ≤ ∫ s in (0 : ℝ)..u, ‖pathDeriv H s‖ ^ 2 / Δ s ^ 2 :=
          intervalIntegral.integral_nonneg hu.1 fun s _ => by positivity
        linarith
      calc
        ∫ s in u..1, 2 * ‖pathDeriv hA.projector s‖ * Real.exp (-(lam * s - lam * u))
            ≤ ∫ s in u..1, ((2 / (ε * lam)) * (‖pathDeriv H s‖ ^ 2 / Δ s ^ 2) +
                (ε * lam / 2) * Real.exp (-(2 * lam * (s - u)))) := by
              refine intervalIntegral.integral_mono_on hu.2 hI_lhs (hI_r1.add hI_r2) fun s hs => ?_
              have hs1 : s ∈ Set.Icc (0 : ℝ) 1 := ⟨le_trans hu.1 hs.1, hs.2⟩
              have hsharp := hA.projector_deriv_norm_le_sharp hs1
              have hsqP : ‖pathDeriv hA.projector s‖ ^ 2 ≤ ‖pathDeriv H s‖ ^ 2 / Δ s ^ 2 := by
                rw [← div_pow]
                nlinarith [norm_nonneg (pathDeriv hA.projector s),
                  div_nonneg (norm_nonneg (pathDeriv H s)) (le_of_lt (hA.Δ_pos hs1))]
              have h2e : Real.exp (-(lam * s - lam * u)) ^ 2 = Real.exp (-(2 * lam * (s - u))) := by
                rw [sq, ← Real.exp_add]; congr 1; ring
              have hamgm : 2 * ‖pathDeriv hA.projector s‖ * Real.exp (-(lam * s - lam * u)) ≤
                  (2 / (ε * lam)) * ‖pathDeriv hA.projector s‖ ^ 2 +
                  (ε * lam / 2) * Real.exp (-(lam * s - lam * u)) ^ 2 := by
                have hpos : 0 < ε * lam := mul_pos hε hlam_pos
                have hnonneg : 0 ≤ (2 * ‖pathDeriv hA.projector s‖ -
                    ε * lam * Real.exp (-(lam * s - lam * u))) ^ 2 := sq_nonneg _
                have hdiv := div_nonneg hnonneg
                  (le_of_lt (mul_pos (by norm_num : (0 : ℝ) < 2) hpos))
                have hid : (2 / (ε * lam)) * ‖pathDeriv hA.projector s‖ ^ 2 +
                    (ε * lam / 2) * Real.exp (-(lam * s - lam * u)) ^ 2 -
                    2 * ‖pathDeriv hA.projector s‖ * Real.exp (-(lam * s - lam * u)) =
                    (2 * ‖pathDeriv hA.projector s‖ -
                      ε * lam * Real.exp (-(lam * s - lam * u))) ^ 2 / (2 * (ε * lam)) := by
                  field_simp [ne_of_gt hpos]; ring
                linarith
              rw [h2e] at hamgm
              have hmono : (2 / (ε * lam)) * ‖pathDeriv hA.projector s‖ ^ 2 ≤
                  (2 / (ε * lam)) * (‖pathDeriv H s‖ ^ 2 / Δ s ^ 2) :=
                mul_le_mul_of_nonneg_left hsqP (by positivity)
              linarith
        _ = (2 / (ε * lam)) * (∫ s in u..1, ‖pathDeriv H s‖ ^ 2 / Δ s ^ 2) +
              (ε / 4) * (1 - Real.exp (-(2 * lam * (1 - u)))) := by
              rw [intervalIntegral.integral_add hI_r1 hI_r2, intervalIntegral.integral_const_mul,
                hexp_int]
        _ ≤ (2 / (ε * lam)) * (∫ s in (0 : ℝ)..1, ‖pathDeriv H s‖ ^ 2 / Δ s ^ 2) + ε / 4 := by
              have h1 := mul_le_mul_of_nonneg_left hpart_le (by positivity : 0 ≤ 2 / (ε * lam))
              have h2 : (ε / 4) * (1 - Real.exp (-(2 * lam * (1 - u)))) ≤ ε / 4 := by
                nlinarith [Real.exp_pos (-(2 * lam * (1 - u)))]
              linarith
        _ ≤ 1 / 8 + 1 / 4 := by
              have h1 : (2 / (ε * lam)) * (∫ s in (0 : ℝ)..1, ‖pathDeriv H s‖ ^ 2 / Δ s ^ 2) ≤
                  1 / 8 := by
                rw [div_mul_eq_mul_div, div_le_iff₀ (mul_pos hε hlam_pos)]; linarith
              linarith
        _ = 3 / 8 := by norm_num
    have hcont_outer : ContinuousOn (fun u =>
        (lam * (3 * (4 * ε / (27 * lam)))) *
          ∫ s in u..1, 2 * ‖pathDeriv hA.projector s‖ *
            Real.exp (-((∫ _ in (0 : ℝ)..s, lam) - ∫ _ in (0 : ℝ)..u, lam))) (Set.Icc 0 1) := by
      have hInt_p : IntervalIntegrable (fun s =>
          2 * ‖pathDeriv hA.projector s‖ * Real.exp (-(lam * s))) volume 0 1 :=
        (((continuousOn_const.mul hA.projector_regularity.2.2.2.norm).mul
          (Real.continuous_exp.comp
            (continuous_const.mul continuous_id |>.neg)).continuousOn).mono
          (by rw [Set.uIcc_of_le zero_le_one])).intervalIntegrable
      have hprim0 := intervalIntegral.continuousOn_primitive_interval' hInt_p
        (Set.left_mem_uIcc (a := (0 : ℝ)) (b := 1))
      rw [Set.uIcc_of_le zero_le_one] at hprim0
      have hprim : ContinuousOn (fun u => ∫ s in u..1,
          2 * ‖pathDeriv hA.projector s‖ * Real.exp (-(lam * s))) (Set.Icc 0 1) := by
        refine ((continuousOn_const (c := ∫ s in (0 : ℝ)..1,
            2 * ‖pathDeriv hA.projector s‖ * Real.exp (-(lam * s)))).sub hprim0).congr
          fun u hu => ?_
        dsimp only [Pi.sub_apply]
        have hadd := intervalIntegral.integral_add_adjacent_intervals
          (hInt_p.mono_set (by
            rw [Set.uIcc_of_le hu.1, Set.uIcc_of_le zero_le_one]
            exact Set.Icc_subset_Icc_right hu.2))
          (hInt_p.mono_set (by
            rw [Set.uIcc_of_le hu.2, Set.uIcc_of_le zero_le_one]
            exact Set.Icc_subset_Icc_left hu.1))
        linarith
      refine ((continuousOn_const (c := lam * (3 * (4 * ε / (27 * lam))))).mul
        ((Real.continuous_exp.comp
          ((continuous_const (y := lam)).mul continuous_id)).continuousOn.mul
          hprim)).congr fun u _ => ?_
      dsimp only [Pi.mul_apply, Function.comp_apply, id_eq]
      simp_rw [hΛ_eq]
      rw [← intervalIntegral.integral_const_mul (Real.exp (lam * u))]
      refine congrArg ((lam * (3 * (4 * ε / (27 * lam)))) * ·)
        (intervalIntegral.integral_congr fun s _ => ?_)
      rw [show -(lam * s - lam * u) = lam * u + -(lam * s) by ring, Real.exp_add]; ring
    calc
      ∫ u in (0 : ℝ)..1, (lam * (3 * (4 * ε / (27 * lam)))) *
          ∫ s in u..1, 2 * ‖pathDeriv hA.projector s‖ *
            Real.exp (-((∫ _ in (0 : ℝ)..s, lam) - ∫ _ in (0 : ℝ)..u, lam))
          ≤ ∫ _ in (0 : ℝ)..1, (4 * ε / 9) * (3 / 8) := by
            refine intervalIntegral.integral_mono_on zero_le_one
              ((hcont_outer.mono (by rw [Set.uIcc_of_le zero_le_one])).intervalIntegrable)
              (continuous_const.intervalIntegrable _ _) fun u hu => ?_
            rw [h3δ]; exact mul_le_mul_of_nonneg_left (hinner_le u hu) (by positivity)
      _ = ε / 6 := by simp; ring
  rw [ht1] at hvoc
  linarith

/-- **Public Case-1 Source Counterexample for Theorem 14's literal query formula** (`main.tex:542,
558`, `arXiv:2406.03972`): when `α = 1`, `Δ ≡ 1`, `ε = 1`, `λ = 1`, and `δ = 4 ε / (27 λ)`, the
exact query integral `expectedQueries` from `main.tex:505` strictly exceeds the literal expression
`λ (3/2 e α t₀ ∫ Δ⁻¹ + 3 log(27 c / (2 ε)) + log λ + 1)` printed in `main.tex:542, 558` (by `2`),
because the factor of `3` was omitted from `log(λ) + 1`. -/
public theorem theorem_constantRateWithError_literal_query_counterexample :
    let α : ℝ := 1
    let Δ : ℝ → ℝ := fun _ => 1
    let ε : ℝ := 1
    let lam : ℝ := 1
    let δ : ℝ → ℝ := fun _ => 4 * ε / (27 * lam)
    expectedQueries α Δ (fun _ => lam) δ >
      lam * (Real.exp 1 * α * phaseRandomisationConst * (3 / 2) *
        (∫ s in (0 : ℝ)..1, 1 / Δ s) + 3 * Real.log (27 * simConst / (2 * ε)) +
        Real.log lam + 1) := by
  unfold expectedQueries
  dsimp only
  have harg : 2 * simConst / (4 * 1 / (27 * 1)) = 27 * simConst / (2 * 1) := by ring
  rw [harg]
  simp only [div_one, mul_one, Real.log_one, add_zero, intervalIntegral.integral_const, sub_zero,
    smul_eq_mul, one_mul]
  linarith

/-- Gap-adaptive rate for Algorithm 2 in Theorem 15 (`main.tex:565`):
`λ(s) = ε⁻¹ · 2 C / (Δ(s)^q Δ_m^{1-q})`. -/
@[expose] public noncomputable def adaptiveRateWithError
    (H : ℝ → Matrix ι ι ℂ) (Δ : ℝ → ℝ) (Δ_m q B₂ ε : ℝ) (s : ℝ) : ℝ :=
  ε⁻¹ * (2 * adaptiveRateConst H Δ q B₂ / (Δ s ^ q * Δ_m ^ (1 - q)))

/-- Gap-adaptive simulation error for Algorithm 2 in Theorem 15 (`main.tex:566`):
`δ(s) = 2 ε / (15 λ(s))`. -/
@[expose] public noncomputable def adaptiveSimError
    (H : ℝ → Matrix ι ι ℂ) (Δ : ℝ → ℝ) (Δ_m q B₂ ε : ℝ) (s : ℝ) : ℝ :=
  2 * ε / (15 * adaptiveRateWithError H Δ Δ_m q B₂ ε s)

/-- Nonnegativity of `adaptiveSimError` whenever `ε ≥ 0` and `adaptiveRateWithError ≥ 0`. -/
public lemma adaptiveSimError_nonneg
    {H : ℝ → Matrix ι ι ℂ} {Δ : ℝ → ℝ} {Δ_m q B₂ ε s : ℝ}
    (hε : 0 ≤ ε) (hlam : 0 ≤ adaptiveRateWithError H Δ Δ_m q B₂ ε s) :
    0 ≤ adaptiveSimError H Δ Δ_m q B₂ ε s :=
  div_nonneg (mul_nonneg (by norm_num) hε) (mul_nonneg (by norm_num) hlam)

/-- **Theorem 15** (`\label{theorem:adaptiveRateWithError}`, `main.tex:562-606`):
Under `SpectralAssumptions` and gap integral bounds `B₁, B₂, B₃`, Algorithm 2 with
`λ(s) = ε⁻¹ · 2 C / (Δ(s)^q Δ_m^{1-q})` and contraction simulation error `δ(s) = 2 ε / (15 λ(s))`
(`0 < ε ≤ 1`, `α ≥ 0`) produces a state with fidelity at least `1 - ε` and expected queries
`Q ≤ (ε Δ_m)⁻¹ (12 C log(ε⁻¹) + 3 e α t₀ C B₁ + 6 log(15 c) C + 12 C² B₃)`. -/
public theorem theorem_adaptiveRateWithError
    {H : ℝ → Matrix ι ι ℂ} {ω₀ Δ : ℝ → ℝ} {Δ_m : ℝ}
    (hA : SpectralAssumptions H ω₀ Δ Δ_m)
    (hΔ_cont : ContinuousOn Δ (Set.Icc (0 : ℝ) 1))
    (hΔ'_bdd : BddAbove ((fun s : ℝ => |pathDeriv Δ s|) '' Set.Icc (0 : ℝ) 1))
    {q B₁ B₂ B₃ α ε : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hα : 0 ≤ α) (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hB₁ : ∫ s in (0 : ℝ)..1, 1 / Δ s ^ (1 + q) ≤ B₁ * Δ_m ^ (-q))
    (hB₂ : ∫ s in (0 : ℝ)..1, 1 / Δ s ^ (2 - q) ≤ B₂ * Δ_m ^ (q - 1))
    (hB₃ : ∫ s in (0 : ℝ)..1, 1 / Δ s ^ (2 * q) ≤ B₃ * Δ_m ^ (1 - 2 * q))
    {A : ℝ → ℝ → Matrix ι ι ℂ}
    (hA_meas : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      AEStronglyMeasurable (A s) (phaseRandomisationMeasure (Δ s)))
    (hA_contr : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t : ℝ, ‖A s t‖ ≤ 1)
    (hA_approx : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t : ℝ,
      ‖NormedSpace.exp ((-Complex.I * (t : ℂ)) • H s) - A s t‖ ≤
        adaptiveSimError H Δ Δ_m q B₂ ε s)
    {ρ : ℝ → Matrix ι ι ℂ}
    (hODE : SatisfiesNoisyPhaseRandomisationODE H ω₀ Δ Δ_m hA A
      (adaptiveRateWithError H Δ Δ_m q B₂ ε) ρ) :
    let C := adaptiveRateConst H Δ q B₂
    1 - ε ≤ (Matrix.trace (hA.projector 1 * ρ 1)).re ∧
    expectedQueries α Δ (adaptiveRateWithError H Δ Δ_m q B₂ ε)
      (adaptiveSimError H Δ Δ_m q B₂ ε) ≤
      1 / (ε * Δ_m) * (12 * C * Real.log ε⁻¹ +
        3 * Real.exp 1 * α * phaseRandomisationConst * C * B₁ +
        6 * Real.log (15 * simConst) * C + 12 * C ^ 2 * B₃) := by
  dsimp only
  let C := adaptiveRateConst H Δ q B₂
  let lam := adaptiveRateWithError H Δ Δ_m q B₂ ε
  let δ := adaptiveSimError H Δ Δ_m q B₂ ε
  have hB₂_pos : 0 < B₂ := B₂_pos_of_integral_bound hA hΔ_cont hq1 hB₂
  have ⟨hC_nn, hC_pt⟩ := adaptiveRateConst_bounds hA hΔ'_bdd hq0 (le_of_lt hB₂_pos)
  by_cases hC0 : C = 0
  · -- Degenerate constant-Hamiltonian case: `C = 0 ⇒ λ ≡ 0, H' ≡ 0`, fidelity `= 1`, queries `= 0`
    have hlam0 : ∀ s : ℝ, lam s = 0 := fun s => by
      dsimp only [lam, adaptiveRateWithError]
      rw [show adaptiveRateConst H Δ q B₂ = C from rfl, hC0]; simp
    have hH'0 : ∀ s ∈ Set.Icc (0 : ℝ) 1, pathDeriv H s = 0 := fun s hs => by
      have hle := hC_pt s hs
      rw [show adaptiveRateConst H Δ q B₂ = C from rfl, hC0] at hle
      have hnn1 : 0 ≤ 8 * ‖pathDeriv H s‖ ^ 2 * B₂ := by positivity
      have hnn2 : 0 ≤ 2 * ‖pathDeriv₂ H s‖ := by positivity
      have hnn3 : 0 ≤ 2 * q * |pathDeriv Δ s| * ‖pathDeriv H s‖ * B₂ := by
        have := abs_nonneg (pathDeriv Δ s); have := norm_nonneg (pathDeriv H s); positivity
      exact norm_eq_zero.mp (le_antisymm (by linarith) (norm_nonneg _))
    have hfid := noisy_fidelity_eq_one_of_zero_rate hA hODE (fun s _ => hlam0 s) hH'0
    refine ⟨by linarith, ?_⟩
    unfold expectedQueries
    change 3 * ∫ s in (0 : ℝ)..1, _ * lam s ≤ _
    simp_rw [hlam0, mul_zero, intervalIntegral.integral_zero, mul_zero]
    rw [show adaptiveRateConst H Δ q B₂ = C from rfl, hC0]
    simp
  have hC_pos : 0 < C := lt_of_le_of_ne hC_nn (Ne.symm hC0)
  have hlam_cont : ContinuousOn lam (Set.Icc 0 1) := by
    dsimp only [lam, adaptiveRateWithError]
    refine continuousOn_const.mul (continuousOn_const.div ?_ ?_)
    · exact (hΔ_cont.rpow_const fun s hs => Or.inl (ne_of_gt (hA.Δ_pos hs))).mul continuousOn_const
    · intro s hs
      exact mul_ne_zero (ne_of_gt (Real.rpow_pos_of_pos (hA.Δ_pos hs) _))
        (ne_of_gt (Real.rpow_pos_of_pos hA.Δ_m_pos _))
  have hlam_pos : ∀ s ∈ Set.Icc (0 : ℝ) 1, 0 < lam s := fun s hs => by
    dsimp only [lam, adaptiveRateWithError]
    exact mul_pos (inv_pos.mpr hε) (div_pos (mul_pos two_pos hC_pos)
      (mul_pos (Real.rpow_pos_of_pos (hA.Δ_pos hs) _) (Real.rpow_pos_of_pos hA.Δ_m_pos _)))
  have hδ_cont : ContinuousOn δ (Set.Icc 0 1) := by
    dsimp only [δ, adaptiveSimError]
    exact continuousOn_const.div (continuousOn_const.mul hlam_cont)
      fun s hs => mul_ne_zero (by norm_num) (ne_of_gt (hlam_pos s hs))
  have hδ_pos : ∀ s ∈ Set.Icc (0 : ℝ) 1, 0 < δ s := fun s hs =>
    div_pos (mul_pos two_pos hε) (mul_pos (by norm_num) (hlam_pos s hs))
  -- Part A: Unconditional fidelity bound via `noisy_infidelity_variation_of_constants`
  have hfid : 1 - ε ≤ (Matrix.trace (hA.projector 1 * ρ 1)).re := by
    have hvoc := noisy_infidelity_variation_of_constants hA hΔ_cont hδ_cont
      hA_meas hA_contr hA_approx hlam_cont hlam_pos hODE
    dsimp only at hvoc
    have h3δ : ∀ s ∈ Set.Icc (0 : ℝ) 1, lam s * (3 * δ s) = 2 * ε / 5 := fun s hs => by
      dsimp only [δ, adaptiveSimError]
      rw [show adaptiveRateWithError H Δ Δ_m q B₂ ε s = lam s from rfl]
      have hne : lam s ≠ 0 := ne_of_gt (hlam_pos s hs)
      field_simp [hne]; ring
    have ht1 : ∫ s in (0 : ℝ)..1, lam s * (3 * δ s) = 2 * ε / 5 := by
      rw [intervalIntegral.integral_congr fun s hs =>
        h3δ s (by rwa [Set.uIcc_of_le zero_le_one] at hs)]
      simp
    have hH'_cont : ContinuousOn (pathDeriv H) (Set.Icc 0 1) :=
      (contDiff_H_derivs_continuousOn_cm hA).1
    -- Second term `4 ∫ ‖H'‖² / (Δ² λ) ≤ ε / 4`
    have ht2 : 4 * ∫ s in (0 : ℝ)..1, ‖pathDeriv H s‖ ^ 2 / (Δ s ^ 2 * lam s) ≤ ε / 4 := by
      have hI1 : IntervalIntegrable (fun s => ‖pathDeriv H s‖ ^ 2 / (Δ s ^ 2 * lam s)) volume 0 1 :=
        (((hH'_cont.norm.pow 2).div ((hΔ_cont.pow 2).mul hlam_cont)
          fun s hs => mul_ne_zero (pow_ne_zero 2 (ne_of_gt (hA.Δ_pos hs)))
            (ne_of_gt (hlam_pos s hs))).mono
          (by rw [Set.uIcc_of_le zero_le_one])).intervalIntegrable
      have hI2 : IntervalIntegrable (fun s =>
          (ε * Δ_m ^ (1 - q) / (16 * B₂)) * (1 / Δ s ^ (2 - q))) volume 0 1 :=
        ((continuousOn_const.mul (continuousOn_const.div
          (hΔ_cont.rpow_const fun s hs => Or.inl (ne_of_gt (hA.Δ_pos hs)))
          fun s hs => ne_of_gt (Real.rpow_pos_of_pos (hA.Δ_pos hs) _))).mono
          (by rw [Set.uIcc_of_le zero_le_one])).intervalIntegrable
      calc
        4 * ∫ s in (0 : ℝ)..1, ‖pathDeriv H s‖ ^ 2 / (Δ s ^ 2 * lam s)
            ≤ 4 * ∫ s in (0 : ℝ)..1, (ε * Δ_m ^ (1 - q) / (16 * B₂)) * (1 / Δ s ^ (2 - q)) := by
              refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
              refine intervalIntegral.integral_mono_on zero_le_one hI1 hI2 fun s hs => ?_
              have h8 : 8 * ‖pathDeriv H s‖ ^ 2 * B₂ ≤ C := by
                have hle := hC_pt s hs
                have : 0 ≤ 4 * ‖pathDeriv H s‖ := by positivity
                have : 0 ≤ 2 * ‖pathDeriv₂ H s‖ := by positivity
                have : 0 ≤ 2 * q * |pathDeriv Δ s| * ‖pathDeriv H s‖ * B₂ := by
                  have := abs_nonneg (pathDeriv Δ s)
                  have := norm_nonneg (pathDeriv H s); positivity
                linarith
              have hΔs := hA.Δ_pos hs
              have hpow_split : Δ s ^ 2 / Δ s ^ q = Δ s ^ (2 - q) := by
                rw [Real.rpow_sub hΔs, Real.rpow_two]
              have hrew : ‖pathDeriv H s‖ ^ 2 / (Δ s ^ 2 * lam s) =
                  (‖pathDeriv H s‖ ^ 2 / (2 * C)) * (ε * Δ_m ^ (1 - q)) * (1 / Δ s ^ (2 - q)) := by
                dsimp only [lam, adaptiveRateWithError]
                rw [show adaptiveRateConst H Δ q B₂ = C from rfl, ← hpow_split]
                field_simp [ne_of_gt hC_pos, ne_of_gt hε, ne_of_gt hΔs,
                  ne_of_gt (Real.rpow_pos_of_pos hΔs q),
                  ne_of_gt (Real.rpow_pos_of_pos hA.Δ_m_pos _)]
              rw [hrew]
              have hdiv_le : ‖pathDeriv H s‖ ^ 2 / (2 * C) ≤ 1 / (16 * B₂) := by
                rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith
              have hfac_nn : 0 ≤ (ε * Δ_m ^ (1 - q)) * (1 / Δ s ^ (2 - q)) :=
                mul_nonneg (mul_nonneg (le_of_lt hε) (le_of_lt (Real.rpow_pos_of_pos hA.Δ_m_pos _)))
                  (div_nonneg zero_le_one (le_of_lt (Real.rpow_pos_of_pos hΔs _)))
              calc
                ‖pathDeriv H s‖ ^ 2 / (2 * C) * (ε * Δ_m ^ (1 - q)) * (1 / Δ s ^ (2 - q))
                    = (‖pathDeriv H s‖ ^ 2 / (2 * C)) *
                        ((ε * Δ_m ^ (1 - q)) * (1 / Δ s ^ (2 - q))) := by ring
                _ ≤ (1 / (16 * B₂)) * ((ε * Δ_m ^ (1 - q)) * (1 / Δ s ^ (2 - q))) :=
                      mul_le_mul_of_nonneg_right hdiv_le hfac_nn
                _ = (ε * Δ_m ^ (1 - q) / (16 * B₂)) * (1 / Δ s ^ (2 - q)) := by ring
        _ = 4 * ((ε * Δ_m ^ (1 - q) / (16 * B₂)) * ∫ s in (0 : ℝ)..1, 1 / Δ s ^ (2 - q)) := by
              rw [intervalIntegral.integral_const_mul]
        _ ≤ 4 * ((ε * Δ_m ^ (1 - q) / (16 * B₂)) * (B₂ * Δ_m ^ (q - 1))) := by
              gcongr
              exact div_nonneg (mul_nonneg (le_of_lt hε)
                (le_of_lt (Real.rpow_pos_of_pos hA.Δ_m_pos _))) (by positivity)
        _ = ε / 4 := by
              have hpow1 : Δ_m ^ (1 - q) * Δ_m ^ (q - 1) = 1 := by
                rw [← Real.rpow_add hA.Δ_m_pos, show 1 - q + (q - 1) = 0 by ring, Real.rpow_zero]
              calc
                4 * (ε * Δ_m ^ (1 - q) / (16 * B₂) * (B₂ * Δ_m ^ (q - 1)))
                    = (ε / 4) * (B₂ / B₂) * (Δ_m ^ (1 - q) * Δ_m ^ (q - 1)) := by ring
                _ = ε / 4 := by rw [div_self (ne_of_gt hB₂_pos), hpow1, mul_one, mul_one]
    -- Third term `≤ (2 ε / 5) * (ε / 4) ≤ ε / 10` using `2 ‖P'(s)‖ ≤ (ε / 4) λ(s)`
    let Λ : ℝ → ℝ := fun s => ∫ u in (0 : ℝ)..s, lam u
    have hΛ_cont : ContinuousOn Λ (Set.Icc 0 1) := by
      have h := intervalIntegral.continuousOn_primitive_interval'
        ((hlam_cont.mono (by rw [Set.uIcc_of_le zero_le_one])).intervalIntegrable (μ := volume))
        (Set.left_mem_uIcc (a := (0 : ℝ)) (b := 1))
      rwa [Set.uIcc_of_le zero_le_one] at h
    have hΛ_deriv : ∀ s ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt Λ (lam s) (Set.Icc 0 1) s :=
      fun s hs => integral_hasDerivWithinAt_right_Icc_cm hlam_cont hs
    have h2P'_le : ∀ s ∈ Set.Icc (0 : ℝ) 1, 2 * ‖pathDeriv hA.projector s‖ ≤ (ε / 4) * lam s := by
      intro s hs
      have h4 : 4 * ‖pathDeriv H s‖ ≤ C := by
        have hle := hC_pt s hs
        have : 0 ≤ 8 * ‖pathDeriv H s‖ ^ 2 * B₂ := by positivity
        have : 0 ≤ 2 * ‖pathDeriv₂ H s‖ := by positivity
        have : 0 ≤ 2 * q * |pathDeriv Δ s| * ‖pathDeriv H s‖ * B₂ := by
          have := abs_nonneg (pathDeriv Δ s); have := norm_nonneg (pathDeriv H s); positivity
        linarith
      have hΔs := hA.Δ_pos hs
      have hpow_ge : Δ_m ^ (1 - q) ≤ Δ s ^ (1 - q) :=
        Real.rpow_le_rpow (le_of_lt hA.Δ_m_pos) (hA.Δ_ge s hs) (by linarith)
      have hΔ_split : Δ s ^ q * Δ s ^ (1 - q) = Δ s := by
        rw [← Real.rpow_add hΔs, show q + (1 - q) = 1 by ring, Real.rpow_one]
      have hden_le : Δ s ^ q * Δ_m ^ (1 - q) ≤ Δ s := by
        calc
          Δ s ^ q * Δ_m ^ (1 - q) ≤ Δ s ^ q * Δ s ^ (1 - q) :=
            mul_le_mul_of_nonneg_left hpow_ge (le_of_lt (Real.rpow_pos_of_pos hΔs _))
          _ = Δ s := hΔ_split
      have hlam_ge' : 2 * C / (ε * Δ s) ≤ lam s := by
        dsimp only [lam, adaptiveRateWithError]
        rw [show adaptiveRateConst H Δ q B₂ = C from rfl, inv_mul_eq_div, div_div, mul_comm _ ε]
        exact div_le_div_of_nonneg_left (by positivity)
          (mul_pos hε (mul_pos (Real.rpow_pos_of_pos hΔs _) (Real.rpow_pos_of_pos hA.Δ_m_pos _)))
          (mul_le_mul_of_nonneg_left hden_le (le_of_lt hε))
      calc
        2 * ‖pathDeriv hA.projector s‖ ≤ 2 * (‖pathDeriv H s‖ / Δ s) :=
          mul_le_mul_of_nonneg_left (hA.projector_deriv_norm_le_sharp hs) (by norm_num)
        _ ≤ (C / 2) / Δ s := by
              rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right (by linarith) (le_of_lt hΔs)
        _ = (ε / 4) * (2 * C / (ε * Δ s)) := by field_simp [ne_of_gt hε, ne_of_gt hΔs]; ring
        _ ≤ (ε / 4) * lam s := mul_le_mul_of_nonneg_left hlam_ge' (by positivity)
    have hinner_le : ∀ u ∈ Set.Icc (0 : ℝ) 1,
        ∫ s in u..1, 2 * ‖pathDeriv hA.projector s‖ * Real.exp (-(Λ s - Λ u)) ≤ ε / 4 := by
      intro u hu
      have hsub : Set.uIcc u 1 ⊆ Set.Icc 0 1 := by
        rw [Set.uIcc_of_le hu.2]; exact Set.Icc_subset_Icc_left hu.1
      have hI_lhs : IntervalIntegrable
          (fun s => 2 * ‖pathDeriv hA.projector s‖ * Real.exp (-(Λ s - Λ u))) volume u 1 :=
        ((continuousOn_const.mul (hA.projector_regularity.2.2.2.mono hsub).norm).mul
          (Real.continuous_exp.comp_continuousOn
            (((hΛ_cont.mono hsub).sub continuousOn_const).neg))).intervalIntegrable
      have hI_rhs : IntervalIntegrable
          (fun s => (ε / 4) * lam s * Real.exp (-(Λ s - Λ u))) volume u 1 :=
        ((continuousOn_const.mul (hlam_cont.mono hsub)).mul
          (Real.continuous_exp.comp_continuousOn
            (((hΛ_cont.mono hsub).sub continuousOn_const).neg))).intervalIntegrable
      have hexp_s : ∫ s in u..1, lam s * Real.exp (-(Λ s - Λ u)) = 1 - Real.exp (-(Λ 1 - Λ u)) := by
        have hderiv : ∀ s ∈ Set.Icc (0 : ℝ) 1,
            HasDerivWithinAt (fun t => -Real.exp (-(Λ t - Λ u)))
              (lam s * Real.exp (-(Λ s - Λ u))) (Set.Icc 0 1) s := fun s hs => by
          have hd := ((((hΛ_deriv s hs).sub_const (Λ u)).neg).exp).neg
          convert hd using 1; dsimp only [Pi.neg_apply, Pi.sub_apply]; ring
        rw [integral_eq_sub_of_hasDerivWithinAt_Icc_cm hu.1 hu.2 (le_refl 1) hderiv
          ((hlam_cont.mono hsub).mul (Real.continuous_exp.comp_continuousOn
            (((hΛ_cont.mono hsub).sub continuousOn_const).neg))).intervalIntegrable]
        simp; ring
      calc
        ∫ s in u..1, 2 * ‖pathDeriv hA.projector s‖ * Real.exp (-(Λ s - Λ u))
            ≤ ∫ s in u..1, (ε / 4) * lam s * Real.exp (-(Λ s - Λ u)) :=
              intervalIntegral.integral_mono_on hu.2 hI_lhs hI_rhs fun s hs =>
                mul_le_mul_of_nonneg_right (h2P'_le s ⟨le_trans hu.1 hs.1, hs.2⟩)
                  (le_of_lt (Real.exp_pos _))
        _ = (ε / 4) * ∫ s in u..1, lam s * Real.exp (-(Λ s - Λ u)) := by
              rw [← intervalIntegral.integral_const_mul]
              refine intervalIntegral.integral_congr fun s _ => by ring
        _ = (ε / 4) * (1 - Real.exp (-(Λ 1 - Λ u))) := by rw [hexp_s]
        _ ≤ ε / 4 := by nlinarith [Real.exp_pos (-(Λ 1 - Λ u))]
    have hcont_outer : ContinuousOn (fun u => (lam u * (3 * δ u)) *
        ∫ s in u..1, 2 * ‖pathDeriv hA.projector s‖ * Real.exp (-(Λ s - Λ u))) (Set.Icc 0 1) := by
      have hInt_p : IntervalIntegrable (fun s =>
          2 * ‖pathDeriv hA.projector s‖ * Real.exp (-Λ s)) volume 0 1 :=
        (((continuousOn_const.mul hA.projector_regularity.2.2.2.norm).mul
          (Real.continuous_exp.comp_continuousOn hΛ_cont.neg)).mono
          (by rw [Set.uIcc_of_le zero_le_one])).intervalIntegrable
      have hprim0 := intervalIntegral.continuousOn_primitive_interval' hInt_p
        (Set.left_mem_uIcc (a := (0 : ℝ)) (b := 1))
      rw [Set.uIcc_of_le zero_le_one] at hprim0
      have hprim : ContinuousOn (fun u => ∫ s in u..1,
          2 * ‖pathDeriv hA.projector s‖ * Real.exp (-Λ s)) (Set.Icc 0 1) := by
        refine ((continuousOn_const (c := ∫ s in (0 : ℝ)..1,
            2 * ‖pathDeriv hA.projector s‖ * Real.exp (-Λ s))).sub hprim0).congr fun u hu => ?_
        dsimp only [Pi.sub_apply]
        have hadd := intervalIntegral.integral_add_adjacent_intervals
          (hInt_p.mono_set (by
            rw [Set.uIcc_of_le hu.1, Set.uIcc_of_le zero_le_one]
            exact Set.Icc_subset_Icc_right hu.2))
          (hInt_p.mono_set (by
            rw [Set.uIcc_of_le hu.2, Set.uIcc_of_le zero_le_one]
            exact Set.Icc_subset_Icc_left hu.1))
        linarith
      refine ((hlam_cont.mul ((continuousOn_const (c := (3 : ℝ))).mul hδ_cont)).mul
        ((Real.continuous_exp.comp_continuousOn hΛ_cont).mul hprim)).congr fun u _ => ?_
      dsimp only [Pi.mul_apply, Function.comp_apply]
      rw [← intervalIntegral.integral_const_mul (Real.exp (Λ u))]
      refine congrArg ((lam u * (3 * δ u)) * ·) (intervalIntegral.integral_congr fun s _ => ?_)
      rw [show -(Λ s - Λ u) = Λ u + -Λ s by ring, Real.exp_add]; ring
    have ht3 : ∫ u in (0 : ℝ)..1, (lam u * (3 * δ u)) *
        ∫ s in u..1, 2 * ‖pathDeriv hA.projector s‖ * Real.exp (-(Λ s - Λ u)) ≤ ε / 10 := by
      calc
        ∫ u in (0 : ℝ)..1, (lam u * (3 * δ u)) *
            ∫ s in u..1, 2 * ‖pathDeriv hA.projector s‖ * Real.exp (-(Λ s - Λ u))
            ≤ ∫ _ in (0 : ℝ)..1, (2 * ε / 5) * (ε / 4) := by
              refine intervalIntegral.integral_mono_on zero_le_one
                ((hcont_outer.mono (by rw [Set.uIcc_of_le zero_le_one])).intervalIntegrable)
                (continuous_const.intervalIntegrable _ _) fun u hu => ?_
              rw [h3δ u hu]; exact mul_le_mul_of_nonneg_left (hinner_le u hu) (by positivity)
        _ = ε ^ 2 / 10 := by simp; ring
        _ ≤ ε / 10 := by nlinarith
    rw [ht1] at hvoc
    linarith
  refine ⟨hfid, ?_⟩
  -- Part B: Exact `main.tex:571` query complexity bound
  unfold expectedQueries
  have hpoint : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      (Real.exp 1 * α * phaseRandomisationConst / (2 * Δ s) +
        Real.log (2 * simConst / δ s) + 1) * lam s ≤
      Real.exp 1 * α * phaseRandomisationConst / (2 * Δ s) * lam s +
        Real.log (15 * simConst / ε ^ 2) * lam s + ε * lam s ^ 2 := by
    intro s hs
    have hls := hlam_pos s hs
    have harg : 2 * simConst / δ s = (15 * simConst / ε ^ 2) * (ε * lam s) := by
      dsimp only [δ, adaptiveSimError]
      rw [show adaptiveRateWithError H Δ Δ_m q B₂ ε s = lam s from rfl]
      field_simp [ne_of_gt hε, ne_of_gt hls]
    have hlog_eq : Real.log (2 * simConst / δ s) =
        Real.log (15 * simConst / ε ^ 2) + Real.log (ε * lam s) := by
      have hsc_pos : 0 < simConst := zero_lt_one.trans simConst_gt_one
      rw [harg, Real.log_mul (ne_of_gt (div_pos (mul_pos (by norm_num) hsc_pos) (by positivity)))
        (ne_of_gt (mul_pos hε hls))]
    have hlog_le : Real.log (ε * lam s) + 1 ≤ ε * lam s := by
      linarith [Real.log_le_sub_one_of_pos (mul_pos hε hls)]
    rw [hlog_eq]
    nlinarith
  have hI_lhs : IntervalIntegrable (fun s =>
      (Real.exp 1 * α * phaseRandomisationConst / (2 * Δ s) +
        Real.log (2 * simConst / δ s) + 1) * lam s) volume 0 1 := by
    have hsc_pos : 0 < simConst := zero_lt_one.trans simConst_gt_one
    have hc_log : ContinuousOn (fun s => Real.log (2 * simConst / δ s)) (Set.Icc 0 1) :=
      (continuousOn_const.div hδ_cont fun s hs => ne_of_gt (hδ_pos s hs)).log
        fun s hs => ne_of_gt (div_pos (mul_pos two_pos hsc_pos) (hδ_pos s hs))
    have hc : ContinuousOn (fun s =>
        (Real.exp 1 * α * phaseRandomisationConst / (2 * Δ s) +
          Real.log (2 * simConst / δ s) + 1) * lam s) (Set.Icc 0 1) :=
      (((continuousOn_const.div (continuousOn_const.mul hΔ_cont)
        fun s hs => mul_ne_zero two_ne_zero (ne_of_gt (hA.Δ_pos hs))).add hc_log).add
        continuousOn_const).mul hlam_cont
    exact (hc.mono (by rw [Set.uIcc_of_le zero_le_one])).intervalIntegrable
  have hI_r1 : IntervalIntegrable (fun s =>
      Real.exp 1 * α * phaseRandomisationConst / (2 * Δ s) * lam s) volume 0 1 :=
    (((continuousOn_const.div (continuousOn_const.mul hΔ_cont)
      fun s hs => mul_ne_zero two_ne_zero (ne_of_gt (hA.Δ_pos hs))).mul hlam_cont).mono
      (by rw [Set.uIcc_of_le zero_le_one])).intervalIntegrable
  have hI_r2 : IntervalIntegrable (fun s => Real.log (15 * simConst / ε ^ 2) * lam s) volume 0 1 :=
    ((continuousOn_const.mul hlam_cont).mono
      (by rw [Set.uIcc_of_le zero_le_one])).intervalIntegrable
  have hI_r3 : IntervalIntegrable (fun s => ε * lam s ^ 2) volume 0 1 :=
    ((continuousOn_const.mul (hlam_cont.pow 2)).mono
      (by rw [Set.uIcc_of_le zero_le_one])).intervalIntegrable
  -- Term 1: `3 ∫ (e α t₀ / (2 Δ)) λ ≤ 3 e α t₀ C B₁ / (ε Δ_m)`
  have hQ1 : 3 * ∫ s in (0 : ℝ)..1,
      Real.exp 1 * α * phaseRandomisationConst / (2 * Δ s) * lam s ≤
      1 / (ε * Δ_m) * (3 * Real.exp 1 * α * phaseRandomisationConst * C * B₁) := by
    have hcongr : ∀ s ∈ Set.uIcc (0 : ℝ) 1,
        Real.exp 1 * α * phaseRandomisationConst / (2 * Δ s) * lam s =
        (Real.exp 1 * α * phaseRandomisationConst * C / (ε * Δ_m ^ (1 - q))) *
          (1 / Δ s ^ (1 + q)) := fun s hs => by
      rw [Set.uIcc_of_le zero_le_one] at hs
      have hΔs := hA.Δ_pos hs
      have hpow : Δ s * Δ s ^ q = Δ s ^ (1 + q) := by
        rw [Real.rpow_add hΔs, Real.rpow_one]
      dsimp only [lam, adaptiveRateWithError]
      rw [show adaptiveRateConst H Δ q B₂ = C from rfl, ← hpow]
      field_simp [ne_of_gt hε, ne_of_gt hΔs, ne_of_gt (Real.rpow_pos_of_pos hΔs q),
        ne_of_gt (Real.rpow_pos_of_pos hA.Δ_m_pos _)]
    rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const_mul]
    have hfac_nn : 0 ≤ 3 * (Real.exp 1 * α * phaseRandomisationConst * C / (ε * Δ_m ^ (1 - q))) :=
      mul_nonneg (by norm_num) (div_nonneg
        (mul_nonneg (mul_nonneg (mul_nonneg (le_of_lt (Real.exp_pos 1)) hα)
          (le_of_lt phaseRandomisationConst_pos)) hC_nn)
        (mul_nonneg (le_of_lt hε) (le_of_lt (Real.rpow_pos_of_pos hA.Δ_m_pos _))))
    calc
      3 * (Real.exp 1 * α * phaseRandomisationConst * C / (ε * Δ_m ^ (1 - q)) *
          ∫ s in (0 : ℝ)..1, 1 / Δ s ^ (1 + q))
          = (3 * (Real.exp 1 * α * phaseRandomisationConst * C / (ε * Δ_m ^ (1 - q)))) *
            ∫ s in (0 : ℝ)..1, 1 / Δ s ^ (1 + q) := by ring
      _ ≤ (3 * (Real.exp 1 * α * phaseRandomisationConst * C / (ε * Δ_m ^ (1 - q)))) *
            (B₁ * Δ_m ^ (-q)) := mul_le_mul_of_nonneg_left hB₁ hfac_nn
      _ = 1 / (ε * Δ_m) * (3 * Real.exp 1 * α * phaseRandomisationConst * C * B₁) := by
            have hpow : Δ_m ^ (-q) / Δ_m ^ (1 - q) = Δ_m⁻¹ := by
              rw [← Real.rpow_sub hA.Δ_m_pos, show -q - (1 - q) = -1 by ring, Real.rpow_neg_one]
            calc
              3 * (Real.exp 1 * α * phaseRandomisationConst * C / (ε * Δ_m ^ (1 - q))) *
                  (B₁ * Δ_m ^ (-q))
                  = (3 * Real.exp 1 * α * phaseRandomisationConst * C * B₁ / ε) *
                    (Δ_m ^ (-q) / Δ_m ^ (1 - q)) := by ring
              _ = (3 * Real.exp 1 * α * phaseRandomisationConst * C * B₁ / ε) * Δ_m⁻¹ := by
                    rw [hpow]
              _ = 1 / (ε * Δ_m) * (3 * Real.exp 1 * α * phaseRandomisationConst * C * B₁) := by
                    field_simp [ne_of_gt hε, ne_of_gt hA.Δ_m_pos]
  -- Term 2: `3 log(15 c / ε²) ∫ λ ≤ (12 C log(ε⁻¹) + 6 log(15 c) C) / (ε Δ_m)`
  have hQ2 : 3 * ∫ s in (0 : ℝ)..1, Real.log (15 * simConst / ε ^ 2) * lam s ≤
      1 / (ε * Δ_m) * (12 * C * Real.log ε⁻¹ + 6 * Real.log (15 * simConst) * C) := by
    rw [intervalIntegral.integral_const_mul]
    have hlog_split : Real.log (15 * simConst / ε ^ 2) =
        Real.log (15 * simConst) + 2 * Real.log ε⁻¹ := by
      have harg : 15 * simConst / ε ^ 2 = (15 * simConst) * (ε⁻¹) ^ 2 := by
        field_simp [ne_of_gt hε]
      have hsc_pos : 0 < simConst := zero_lt_one.trans simConst_gt_one
      rw [harg, Real.log_mul (ne_of_gt (mul_pos (by norm_num) hsc_pos))
        (ne_of_gt (pow_pos (inv_pos.mpr hε) 2)), Real.log_pow]
      push_cast; ring
    have hc_gt1 : 1 < 15 * simConst := by linarith [simConst_gt_one]
    have hlog_nn : 0 ≤ Real.log (15 * simConst / ε ^ 2) := by
      rw [hlog_split]
      have h1 : 0 ≤ Real.log (15 * simConst) := Real.log_nonneg (le_of_lt hc_gt1)
      have h2 : 0 ≤ Real.log ε⁻¹ := Real.log_nonneg ((one_le_inv₀ hε).mpr hε1)
      linarith
    have hlam_int_le : ∫ s in (0 : ℝ)..1, lam s ≤ 2 * C / (ε * Δ_m) := by
      calc
        ∫ s in (0 : ℝ)..1, lam s ≤ ∫ _ in (0 : ℝ)..1, 2 * C / (ε * Δ_m) := by
          refine intervalIntegral.integral_mono_on zero_le_one
            ((hlam_cont.mono (by rw [Set.uIcc_of_le zero_le_one])).intervalIntegrable)
            (continuous_const.intervalIntegrable _ _) fun s hs => ?_
          dsimp only [lam, adaptiveRateWithError]
          rw [show adaptiveRateConst H Δ q B₂ = C from rfl, inv_mul_eq_div, div_div, mul_comm _ ε]
          have hpow : Δ_m ^ q ≤ Δ s ^ q :=
            Real.rpow_le_rpow (le_of_lt hA.Δ_m_pos) (hA.Δ_ge s hs) hq0
          have hden : Δ_m ≤ Δ s ^ q * Δ_m ^ (1 - q) := by
            calc
              Δ_m = Δ_m ^ q * Δ_m ^ (1 - q) := by
                rw [← Real.rpow_add hA.Δ_m_pos, show q + (1 - q) = 1 by ring, Real.rpow_one]
              _ ≤ Δ s ^ q * Δ_m ^ (1 - q) :=
                mul_le_mul_of_nonneg_right hpow (le_of_lt (Real.rpow_pos_of_pos hA.Δ_m_pos _))
          exact div_le_div_of_nonneg_left (by positivity) (mul_pos hε hA.Δ_m_pos)
            (mul_le_mul_of_nonneg_left hden (le_of_lt hε))
        _ = 2 * C / (ε * Δ_m) := by simp
    calc
      3 * (Real.log (15 * simConst / ε ^ 2) * ∫ s in (0 : ℝ)..1, lam s)
          ≤ 3 * (Real.log (15 * simConst / ε ^ 2) * (2 * C / (ε * Δ_m))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlam_int_le hlog_nn) (by norm_num)
      _ = 1 / (ε * Δ_m) * (12 * C * Real.log ε⁻¹ + 6 * Real.log (15 * simConst) * C) := by
            rw [hlog_split]; ring
  -- Term 3: `3 ∫ ε λ² ≤ 12 C² B₃ / (ε Δ_m)`
  have hQ3 : 3 * ∫ s in (0 : ℝ)..1, ε * lam s ^ 2 ≤ 1 / (ε * Δ_m) * (12 * C ^ 2 * B₃) := by
    have hcongr : ∀ s ∈ Set.uIcc (0 : ℝ) 1,
        ε * lam s ^ 2 = (4 * C ^ 2 / (ε * Δ_m ^ (2 - 2 * q))) * (1 / Δ s ^ (2 * q)) := fun s hs =>
      by
        rw [Set.uIcc_of_le zero_le_one] at hs
        have hΔs := hA.Δ_pos hs
        have hp1 : (Δ s ^ q) ^ 2 = Δ s ^ (2 * q) := by
          rw [← Real.rpow_natCast (Δ s ^ q) 2, ← Real.rpow_mul (le_of_lt hΔs)]
          congr 1; push_cast; ring
        have hp2 : (Δ_m ^ (1 - q)) ^ 2 = Δ_m ^ (2 - 2 * q) := by
          rw [← Real.rpow_natCast (Δ_m ^ (1 - q)) 2, ← Real.rpow_mul (le_of_lt hA.Δ_m_pos)]
          congr 1; push_cast; ring
        dsimp only [lam, adaptiveRateWithError]
        rw [show adaptiveRateConst H Δ q B₂ = C from rfl, mul_pow, div_pow, mul_pow, mul_pow,
          hp1, hp2]
        field_simp [ne_of_gt hε, ne_of_gt (Real.rpow_pos_of_pos hΔs (2 * q)),
          ne_of_gt (Real.rpow_pos_of_pos hA.Δ_m_pos (2 - 2 * q))]
        ring
    rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const_mul]
    have hfac_nn : 0 ≤ 3 * (4 * C ^ 2 / (ε * Δ_m ^ (2 - 2 * q))) := by
      have := Real.rpow_pos_of_pos hA.Δ_m_pos (2 - 2 * q); positivity
    calc
      3 * (4 * C ^ 2 / (ε * Δ_m ^ (2 - 2 * q)) * ∫ s in (0 : ℝ)..1, 1 / Δ s ^ (2 * q))
          = (3 * (4 * C ^ 2 / (ε * Δ_m ^ (2 - 2 * q)))) * ∫ s in (0 : ℝ)..1, 1 / Δ s ^ (2 * q) := by
            ring
      _ ≤ (3 * (4 * C ^ 2 / (ε * Δ_m ^ (2 - 2 * q)))) * (B₃ * Δ_m ^ (1 - 2 * q)) :=
            mul_le_mul_of_nonneg_left hB₃ hfac_nn
      _ = 1 / (ε * Δ_m) * (12 * C ^ 2 * B₃) := by
            have hpow : Δ_m ^ (1 - 2 * q) / Δ_m ^ (2 - 2 * q) = Δ_m⁻¹ := by
              rw [← Real.rpow_sub hA.Δ_m_pos, show (1 - 2 * q) - (2 - 2 * q) = -1 by ring,
                Real.rpow_neg_one]
            calc
              3 * (4 * C ^ 2 / (ε * Δ_m ^ (2 - 2 * q))) * (B₃ * Δ_m ^ (1 - 2 * q))
                  = (12 * C ^ 2 * B₃ / ε) * (Δ_m ^ (1 - 2 * q) / Δ_m ^ (2 - 2 * q)) := by ring
              _ = (12 * C ^ 2 * B₃ / ε) * Δ_m⁻¹ := by rw [hpow]
              _ = 1 / (ε * Δ_m) * (12 * C ^ 2 * B₃) := by
                    field_simp [ne_of_gt hε, ne_of_gt hA.Δ_m_pos]
  -- Combine all three terms
  have htotal : 3 * ∫ s in (0 : ℝ)..1,
      (Real.exp 1 * α * phaseRandomisationConst / (2 * Δ s) +
        Real.log (2 * simConst / δ s) + 1) * lam s ≤
      3 * (∫ s in (0 : ℝ)..1, Real.exp 1 * α * phaseRandomisationConst / (2 * Δ s) * lam s) +
      3 * (∫ s in (0 : ℝ)..1, Real.log (15 * simConst / ε ^ 2) * lam s) +
      3 * ∫ s in (0 : ℝ)..1, ε * lam s ^ 2 := by
    have hmono := intervalIntegral.integral_mono_on zero_le_one hI_lhs ((hI_r1.add hI_r2).add hI_r3)
      hpoint
    rw [intervalIntegral.integral_add (hI_r1.add hI_r2) hI_r3,
      intervalIntegral.integral_add hI_r1 hI_r2] at hmono
    linarith
  linarith [htotal, hQ1, hQ2, hQ3]

/-- **Corollary 15.1** (`\label{corollary:adaptiveRateWithError}`, `main.tex:607-609`):
For any family of Hamiltonian paths satisfying `SpectralAssumptions`, uniform derivative bounds
`|Δ'| ≤ M_Δ`, `‖H'‖ ≤ M₁`, `‖H''‖ ≤ M₂`, uniform block-encoding scaling `0 ≤ α ≤ M_α`, and
`∫₀¹ Δ(s)^{-p} ds ≤ K(p) Δ_m^{1-p}` for all `p > 1`, for every `q ∈ (1/2, 1)` there exists an
instance-independent constant `Kq ≥ 0` such that for all `a` and all `0 < ε ≤ 1/2`, Algorithm 2
achieves fidelity `≥ 1 - ε` using at most `Kq Δ_m⁻¹ ε⁻¹ log(ε⁻¹)` expected queries. -/
public theorem corollary_adaptiveRateWithError
    {β : Type*} {ι : β → Type*} [∀ a, Fintype (ι a)] [∀ a, DecidableEq (ι a)]
    (H : (a : β) → ℝ → Matrix (ι a) (ι a) ℂ) (ω₀ Δ : β → ℝ → ℝ) (Δ_m α : β → ℝ)
    (hA : ∀ a, SpectralAssumptions (H a) (ω₀ a) (Δ a) (Δ_m a))
    (hΔ_cont : ∀ a, ContinuousOn (Δ a) (Set.Icc (0 : ℝ) 1))
    {K : ℝ → ℝ} (hgap_int : ∀ p : ℝ, 1 < p → ∀ a,
      ∫ s in (0 : ℝ)..1, 1 / Δ a s ^ p ≤ K p * Δ_m a ^ (1 - p))
    {MΔ M₁ M₂ Mα : ℝ} (hMΔ_nn : 0 ≤ MΔ) (hM₁_nn : 0 ≤ M₁) (hM₂_nn : 0 ≤ M₂) (hMα_nn : 0 ≤ Mα)
    (hΔ'_le : ∀ a, ∀ s ∈ Set.Icc (0 : ℝ) 1, |pathDeriv (Δ a) s| ≤ MΔ)
    (hH'_le : ∀ a, ∀ s ∈ Set.Icc (0 : ℝ) 1, ‖pathDeriv (H a) s‖ ≤ M₁)
    (hH''_le : ∀ a, ∀ s ∈ Set.Icc (0 : ℝ) 1, ‖pathDeriv₂ (H a) s‖ ≤ M₂)
    (hα_nn : ∀ a, 0 ≤ α a) (hα_le : ∀ a, α a ≤ Mα)
    {q : ℝ} (hq_half : 1 / 2 < q) (hq1 : q < 1) :
    ∃ Kq : ℝ, 0 ≤ Kq ∧ ∀ (a : β) {ε : ℝ}, 0 < ε → ε ≤ 1 / 2 →
      ∀ {A : ℝ → ℝ → Matrix (ι a) (ι a) ℂ},
      (∀ s ∈ Set.Icc (0 : ℝ) 1,
        AEStronglyMeasurable (A s) (phaseRandomisationMeasure (Δ a s))) →
      (∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t : ℝ, ‖A s t‖ ≤ 1) →
      (∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t : ℝ,
        ‖NormedSpace.exp ((-Complex.I * (t : ℂ)) • H a s) - A s t‖ ≤
          adaptiveSimError (H a) (Δ a) (Δ_m a) q (K (2 - q)) ε s) →
      ∀ {ρ : ℝ → Matrix (ι a) (ι a) ℂ},
      SatisfiesNoisyPhaseRandomisationODE (H a) (ω₀ a) (Δ a) (Δ_m a) (hA a) A
        (adaptiveRateWithError (H a) (Δ a) (Δ_m a) q (K (2 - q)) ε) ρ →
      1 - ε ≤ (Matrix.trace ((hA a).projector 1 * ρ 1)).re ∧
      expectedQueries (α a) (Δ a)
        (adaptiveRateWithError (H a) (Δ a) (Δ_m a) q (K (2 - q)) ε)
        (adaptiveSimError (H a) (Δ a) (Δ_m a) q (K (2 - q)) ε) ≤
        Kq * (Δ_m a)⁻¹ * ε⁻¹ * Real.log ε⁻¹ := by
  let B₁ := max (K (1 + q)) 0
  let B₂ := max (K (2 - q)) 0
  let B₃ := max (K (2 * q)) 0
  let Cmax : ℝ := 2 * (2 * M₁ + 4 * M₁ ^ 2 * B₂ + M₂ + q * MΔ * M₁ * B₂)
  have hCmax_nn : 0 ≤ Cmax := by
    dsimp only [Cmax, B₂]
    have : 0 ≤ max (K (2 - q)) 0 := le_max_right _ _
    have : 0 ≤ q := by linarith
    positivity
  have hlog15_nn : 0 ≤ Real.log (15 * simConst) :=
    Real.log_nonneg (by linarith [simConst_gt_one])
  let Kconst : ℝ := 3 * Real.exp 1 * Mα * phaseRandomisationConst * Cmax * B₁ +
    6 * Real.log (15 * simConst) * Cmax + 12 * Cmax ^ 2 * B₃
  have hKconst_nn : 0 ≤ Kconst := by
    dsimp only [Kconst, B₁, B₃]
    have : 0 ≤ max (K (1 + q)) 0 := le_max_right _ _
    have : 0 ≤ max (K (2 * q)) 0 := le_max_right _ _
    have : 0 ≤ phaseRandomisationConst := le_of_lt phaseRandomisationConst_pos
    positivity
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let Kq : ℝ := 12 * Cmax + Kconst / Real.log 2
  refine ⟨Kq, by positivity, ?_⟩
  intro a ε hε hε_half A hA_meas hA_contr hA_approx ρ hODE
  have hΔ'_bdd : BddAbove ((fun s : ℝ => |pathDeriv (Δ a) s|) '' Set.Icc (0 : ℝ) 1) :=
    ⟨MΔ, by rintro _ ⟨s, hs, rfl⟩; exact hΔ'_le a s hs⟩
  have hB₁_int : ∫ s in (0 : ℝ)..1, 1 / Δ a s ^ (1 + q) ≤ K (1 + q) * Δ_m a ^ (-q) := by
    have h := hgap_int (1 + q) (by linarith) a
    rwa [show (1 : ℝ) - (1 + q) = -q by ring] at h
  have hB₂_int : ∫ s in (0 : ℝ)..1, 1 / Δ a s ^ (2 - q) ≤ K (2 - q) * Δ_m a ^ (q - 1) := by
    have h := hgap_int (2 - q) (by linarith) a
    rwa [show (1 : ℝ) - (2 - q) = q - 1 by ring] at h
  have hB₃_int : ∫ s in (0 : ℝ)..1, 1 / Δ a s ^ (2 * q) ≤ K (2 * q) * Δ_m a ^ (1 - 2 * q) :=
    hgap_int (2 * q) (by linarith) a
  have hthm := theorem_adaptiveRateWithError (hA a) (hΔ_cont a) hΔ'_bdd (by linarith) (le_of_lt hq1)
    (hα_nn a) hε (by linarith) hB₁_int hB₂_int hB₃_int hA_meas hA_contr hA_approx hODE
  refine ⟨hthm.1, ?_⟩
  have hB₂_pos : 0 < K (2 - q) :=
    B₂_pos_of_integral_bound (hA a) (hΔ_cont a) (le_of_lt hq1) hB₂_int
  have hC_le : adaptiveRateConst (H a) (Δ a) q (K (2 - q)) ≤ Cmax :=
    adaptiveRateConst_le_of_bounds (by linarith) (le_of_lt hB₂_pos) (le_max_left _ _)
      hMΔ_nn hM₁_nn (hΔ'_le a) (hH'_le a) (hH''_le a)
  have hq0 : 0 ≤ q := by linarith
  have hC_nn := (adaptiveRateConst_bounds (hA a) hΔ'_bdd hq0 (le_of_lt hB₂_pos)).1
  have hlogε_ge : Real.log 2 ≤ Real.log ε⁻¹ :=
    Real.log_le_log (by norm_num)
      ((le_inv_comm₀ (by norm_num) hε).mpr (by simpa [one_div] using hε_half))
  have hlogε_pos : 0 < Real.log ε⁻¹ := lt_of_lt_of_le hlog2_pos hlogε_ge
  have h1_le_log : 1 ≤ Real.log ε⁻¹ / Real.log 2 := (one_le_div hlog2_pos).mpr hlogε_ge
  have hnum_le : 12 * adaptiveRateConst (H a) (Δ a) q (K (2 - q)) * Real.log ε⁻¹ +
      3 * Real.exp 1 * α a * phaseRandomisationConst * adaptiveRateConst (H a) (Δ a) q (K (2 - q)) *
        K (1 + q) +
      6 * Real.log (15 * simConst) * adaptiveRateConst (H a) (Δ a) q (K (2 - q)) +
      12 * adaptiveRateConst (H a) (Δ a) q (K (2 - q)) ^ 2 * K (2 * q) ≤
      Kq * Real.log ε⁻¹ := by
    have ht1 : 12 * adaptiveRateConst (H a) (Δ a) q (K (2 - q)) * Real.log ε⁻¹ ≤
        12 * Cmax * Real.log ε⁻¹ :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hC_le (by norm_num)) (le_of_lt hlogε_pos)
    have ht2 : 3 * Real.exp 1 * α a * phaseRandomisationConst *
        adaptiveRateConst (H a) (Δ a) q (K (2 - q)) * K (1 + q) ≤
        3 * Real.exp 1 * Mα * phaseRandomisationConst * Cmax * B₁ := by
      have hα_nn' := hα_nn a
      have ht0_nn : 0 ≤ phaseRandomisationConst := le_of_lt phaseRandomisationConst_pos
      have hpref : 3 * Real.exp 1 * α a * phaseRandomisationConst *
          adaptiveRateConst (H a) (Δ a) q (K (2 - q)) ≤
          3 * Real.exp 1 * Mα * phaseRandomisationConst * Cmax := by
        have ha : 3 * Real.exp 1 * α a * phaseRandomisationConst ≤
            3 * Real.exp 1 * Mα * phaseRandomisationConst := by
          gcongr; exact hα_le a
        exact mul_le_mul ha hC_le hC_nn (by positivity)
      by_cases hK1 : 0 ≤ K (1 + q)
      · exact mul_le_mul hpref (le_max_left _ _) hK1 (by positivity)
      · have hle0 : 3 * Real.exp 1 * α a * phaseRandomisationConst *
            adaptiveRateConst (H a) (Δ a) q (K (2 - q)) * K (1 + q) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (by positivity) (le_of_not_ge hK1)
        exact hle0.trans (mul_nonneg (by positivity) (le_max_right _ _))
    have ht3 : 6 * Real.log (15 * simConst) * adaptiveRateConst (H a) (Δ a) q (K (2 - q)) ≤
        6 * Real.log (15 * simConst) * Cmax :=
      mul_le_mul_of_nonneg_left hC_le (by positivity)
    have ht4 : 12 * adaptiveRateConst (H a) (Δ a) q (K (2 - q)) ^ 2 * K (2 * q) ≤
        12 * Cmax ^ 2 * B₃ := by
      have hsq : 12 * adaptiveRateConst (H a) (Δ a) q (K (2 - q)) ^ 2 ≤ 12 * Cmax ^ 2 := by
        nlinarith
      by_cases hK3 : 0 ≤ K (2 * q)
      · exact mul_le_mul hsq (le_max_left _ _) hK3 (by positivity)
      · have hle0 : 12 * adaptiveRateConst (H a) (Δ a) q (K (2 - q)) ^ 2 * K (2 * q) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (by positivity) (le_of_not_ge hK3)
        exact hle0.trans (mul_nonneg (by positivity) (le_max_right _ _))
    have hKle : Kconst ≤ (Kconst / Real.log 2) * Real.log ε⁻¹ := by
      calc
        Kconst = Kconst * 1 := (mul_one _).symm
        _ ≤ Kconst * (Real.log ε⁻¹ / Real.log 2) := mul_le_mul_of_nonneg_left h1_le_log hKconst_nn
        _ = (Kconst / Real.log 2) * Real.log ε⁻¹ := by ring
    dsimp only [Kq, Kconst] at *
    linarith
  calc
    expectedQueries (α a) (Δ a)
        (adaptiveRateWithError (H a) (Δ a) (Δ_m a) q (K (2 - q)) ε)
        (adaptiveSimError (H a) (Δ a) (Δ_m a) q (K (2 - q)) ε)
        ≤ 1 / (ε * Δ_m a) * (12 * adaptiveRateConst (H a) (Δ a) q (K (2 - q)) * Real.log ε⁻¹ +
            3 * Real.exp 1 * α a * phaseRandomisationConst *
              adaptiveRateConst (H a) (Δ a) q (K (2 - q)) * K (1 + q) +
            6 * Real.log (15 * simConst) * adaptiveRateConst (H a) (Δ a) q (K (2 - q)) +
            12 * adaptiveRateConst (H a) (Δ a) q (K (2 - q)) ^ 2 * K (2 * q)) := hthm.2
    _ ≤ 1 / (ε * Δ_m a) * (Kq * Real.log ε⁻¹) :=
          mul_le_mul_of_nonneg_left hnum_le (div_nonneg zero_le_one
            (mul_nonneg (le_of_lt hε) (le_of_lt (hA a).Δ_m_pos)))
    _ = Kq * (Δ_m a)⁻¹ * ε⁻¹ * Real.log ε⁻¹ := by
          field_simp [ne_of_gt hε, ne_of_gt (hA a).Δ_m_pos]

end QueryComplexityAndTheorems14And15

end Papers.arxiv_2406_03972
