module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ruhui Jin, Qin Li, Anjali Nair, Samuel
   Stechmann, "Unique reconstruction for discretized inverse problems: a random sketching
   approach via subsampling", arXiv:2403.05935 (v1), https://arxiv.org/abs/2403.05935, DOI:
   https://doi.org/10.1088/1361-6420/adc14e. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Probability.Concentration.SubgaussianMoments
public import Papers.arxiv_2403_05935.MomentBounds

/-!
# Sub-Gaussian Tail Bounds for the Subsampled Off-Diagonal Gram Matrix

Formalizes the sub-Gaussian concentration step in Equation `(22)` (`\label{eqn: technical prob
tail}`, Section 3.1) of Jin, Li, Nair, and Stechmann (`arXiv:2403.05935v1`):
- `distortionSharp` and `isAdmissibleSampleSizeSharp`: `\sqrt{2}`-refined distortion and
  admissibility predicates matching `12\sqrt{p/2} = 6\sqrt{2}\sqrt{p}` in Lemma 5.
- `distortionSharp_lt_diagLowerParam_and_ratio_le`: Equation `(17)` condition-number threshold
  bound for `distortionSharp`.
- `prob_subsampledOffDiagGram_opNorm_le_distortionSharp`: Equation `(22)` concentration bound
  with probability `\ge 1 - 1/r`.
- `prob_subsampledOffDiagGram_opNorm_le_distortion_sqrt`: concentration bound with the paper's
  literal `distortion` constant `12`, giving probability `\ge 1 - 1/\sqrt{r}`.
-/

public section

open scoped InnerProductSpace Matrix ComplexOrder Matrix.Norms.L2Operator ENNReal
open Filter MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2403_05935

section TailBounds

/-- `\sqrt{2}`-refined distortion `\tau_{\sharp}(m)` matching
`12\sqrt{p/2} = 6\sqrt{2}\sqrt{p}` in Lemma 5. -/
noncomputable def distortionSharp {N : ℕ} (H : Matrix (Fin N) (Fin N) ℝ)
    (r m : ℕ) : ℝ :=
  Real.exp (1 / 4 : ℝ) *
    (2 * (m : ℝ) * (‖H.toEuclideanLin.toContinuousLinearMap‖ / H.trace) +
      12 * Real.sqrt 2 * coherenceParam H * Real.sqrt ((m : ℝ) * Real.log (r : ℝ)) *
        (frobeniusNorm H / H.trace))

/-- `\sqrt{2}`-refined admissibility predicate matching `distortionSharp` with threshold constant
`297` (since `288 / 297 \le (72 / 73)^2`). -/
def isAdmissibleSampleSizeSharp {N : ℕ} [NeZero N] (H : Matrix (Fin N) (Fin N) ℝ)
    (r m : ℕ) : Prop :=
  1 ≤ m ∧ m ≤ r ∧ r ≤ N ∧ 2 ≤ r ∧ Even N ∧ (∀ i : Fin N, 0 < H i i) ∧
    (m : ℝ) ≤ diagLowerParam H / (146 * Real.exp (1 / 4 : ℝ)) *
      (H.trace / ‖H.toEuclideanLin.toContinuousLinearMap‖ - 1) ∧
    (m : ℝ) ≤ diagLowerParam H ^ 2 /
      (297 * Real.exp (1 / 2 : ℝ) * coherenceParam H ^ 2 * Real.log (r : ℝ)) *
      (H.trace ^ 2 / frobeniusNorm H ^ 2)

theorem isAdmissibleSampleSizeSharp_iff {N : ℕ} [NeZero N] (H : Matrix (Fin N) (Fin N) ℝ)
    (r m : ℕ) :
    isAdmissibleSampleSizeSharp H r m ↔
      1 ≤ m ∧ m ≤ r ∧ r ≤ N ∧ 2 ≤ r ∧ Even N ∧ (∀ i : Fin N, 0 < H i i) ∧
        (m : ℝ) ≤ diagLowerParam H / (146 * Real.exp (1 / 4 : ℝ)) *
          (H.trace / ‖H.toEuclideanLin.toContinuousLinearMap‖ - 1) ∧
        (m : ℝ) ≤ diagLowerParam H ^ 2 /
          (297 * Real.exp (1 / 2 : ℝ) * coherenceParam H ^ 2 * Real.log (r : ℝ)) *
          (H.trace ^ 2 / frobeniusNorm H ^ 2) :=
  Iff.rfl

theorem distortionSharp_nonneg {N : ℕ} [NeZero N] {H : Matrix (Fin N) (Fin N) ℝ} {r m : ℕ}
    (hadm : isAdmissibleSampleSizeSharp H r m) :
    0 ≤ distortionSharp H r m := by
  rcases (isAdmissibleSampleSizeSharp_iff H r m).mp hadm with ⟨_, _, hrN, hr2, _, hdiag, _, _⟩
  have hN2 : 2 ≤ N := hr2.trans hrN
  have htr_nn : 0 ≤ H.trace := (Finset.sum_pos (fun i _ ↦ hdiag i) Finset.univ_nonempty).le
  have hF_nn : 0 ≤ frobeniusNorm H := frobeniusNorm_nonneg H
  have hmu : 0 ≤ coherenceParam H := coherenceParam_nonneg hN2 H
  have hlog : 0 ≤ Real.log (r : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ r))
  unfold distortionSharp
  positivity

theorem distortionSharp_lt_diagLowerParam_and_ratio_le {N : ℕ} [NeZero N]
    {H : Matrix (Fin N) (Fin N) ℝ} (hH : H.PosSemidef) {r m : ℕ}
    (hrank : H.rank ≤ r) (hadm : isAdmissibleSampleSizeSharp H r m) :
    diagLowerParam H * (‖H.toEuclideanLin.toContinuousLinearMap‖ / (73 * H.trace)) ≤
      diagLowerParam H - distortionSharp H r m ∧
    0 < diagLowerParam H - distortionSharp H r m ∧
    (diagUpperParam H + distortionSharp H r m) / (diagLowerParam H - distortionSharp H r m) ≤
      73 * (r : ℝ) * (diagUpperParam H + diagLowerParam H) / diagLowerParam H := by
  rcases (isAdmissibleSampleSizeSharp_iff H r m).mp hadm with
    ⟨hm1, _, hrN, hr2, _, hdiag, hm_op, hm_frob⟩
  have hN2 : 2 ≤ N := hr2.trans hrN
  have htr : 0 < H.trace := Finset.sum_pos (fun i _ ↦ hdiag i) Finset.univ_nonempty
  have hop : 0 < ‖H.toEuclideanLin.toContinuousLinearMap‖ := opNorm_pos_of_diag_pos hdiag
  have hF : 0 < frobeniusNorm H := frobeniusNorm_pos_of_diag_pos hdiag
  have hℓ : 0 < diagLowerParam H := diagLowerParam_pos hdiag
  have hL : 0 < diagUpperParam H :=
    lt_of_lt_of_le zero_lt_one (one_le_diagUpperParam htr)
  have hmu : 0 ≤ coherenceParam H := coherenceParam_nonneg hN2 H
  have hr_gt1 : (1 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 1 < r)
  have hlog : 0 < Real.log (r : ℝ) := Real.log_pos hr_gt1
  have hexp4 : 0 < Real.exp (1 / 4 : ℝ) := Real.exp_pos _
  have hterm1 : Real.exp (1 / 4 : ℝ) * (2 * (m : ℝ) *
      (‖H.toEuclideanLin.toContinuousLinearMap‖ / H.trace)) ≤
      diagLowerParam H / 73 -
        diagLowerParam H * (‖H.toEuclideanLin.toContinuousLinearMap‖ / (73 * H.trace)) := by
    have h1 := mul_le_mul_of_nonneg_left hm_op
      (by positivity : 0 ≤ Real.exp (1 / 4 : ℝ) * 2 *
        (‖H.toEuclideanLin.toContinuousLinearMap‖ / H.trace))
    calc Real.exp (1 / 4 : ℝ) * (2 * (m : ℝ) *
          (‖H.toEuclideanLin.toContinuousLinearMap‖ / H.trace))
        = (Real.exp (1 / 4 : ℝ) * 2 *
            (‖H.toEuclideanLin.toContinuousLinearMap‖ / H.trace)) * (m : ℝ) := by ring
      _ ≤ (Real.exp (1 / 4 : ℝ) * 2 *
            (‖H.toEuclideanLin.toContinuousLinearMap‖ / H.trace)) *
            (diagLowerParam H / (146 * Real.exp (1 / 4 : ℝ)) *
              (H.trace / ‖H.toEuclideanLin.toContinuousLinearMap‖ - 1)) := h1
      _ = diagLowerParam H / 73 -
            diagLowerParam H * (‖H.toEuclideanLin.toContinuousLinearMap‖ / (73 * H.trace)) := by
            field_simp [hexp4.ne', htr.ne', hop.ne']
            ring
  have hterm2 : Real.exp (1 / 4 : ℝ) * (12 * Real.sqrt 2 * coherenceParam H *
      Real.sqrt ((m : ℝ) * Real.log (r : ℝ)) * (frobeniusNorm H / H.trace)) ≤
      (72 / 73 : ℝ) * diagLowerParam H := by
    by_cases hmu0 : coherenceParam H = 0
    · simp only [hmu0, mul_zero, zero_mul]
      positivity
    · have hmu_pos : 0 < coherenceParam H := lt_of_le_of_ne hmu (Ne.symm hmu0)
      have hexp2 : Real.exp (1 / 2 : ℝ) = Real.exp (1 / 4 : ℝ) ^ 2 := by
        rw [← Real.exp_nat_mul]
        norm_num
      have hsq_le : (Real.exp (1 / 4 : ℝ) * (12 * Real.sqrt 2 * coherenceParam H *
          Real.sqrt ((m : ℝ) * Real.log (r : ℝ)) * (frobeniusNorm H / H.trace))) ^ 2 ≤
          ((72 / 73 : ℝ) * diagLowerParam H) ^ 2 := by
        have hsqrt_sq : Real.sqrt ((m : ℝ) * Real.log (r : ℝ)) ^ 2 = (m : ℝ) * Real.log (r : ℝ) :=
          Real.sq_sqrt (by positivity)
        have hmul_sq : (Real.exp (1 / 4 : ℝ) * (12 * Real.sqrt 2 * coherenceParam H *
            Real.sqrt ((m : ℝ) * Real.log (r : ℝ)) * (frobeniusNorm H / H.trace))) ^ 2 =
            (Real.exp (1 / 2 : ℝ) * 288 * coherenceParam H ^ 2 * Real.log (r : ℝ) *
              (frobeniusNorm H ^ 2 / H.trace ^ 2)) * (m : ℝ) := by
          rw [hexp2]
          calc (Real.exp (1 / 4 : ℝ) * (12 * Real.sqrt 2 * coherenceParam H *
                Real.sqrt ((m : ℝ) * Real.log (r : ℝ)) * (frobeniusNorm H / H.trace))) ^ 2
              = Real.exp (1 / 4 : ℝ) ^ 2 * (144 * Real.sqrt 2 ^ 2) * coherenceParam H ^ 2 *
                  Real.sqrt ((m : ℝ) * Real.log (r : ℝ)) ^ 2 *
                  (frobeniusNorm H ^ 2 / H.trace ^ 2) := by ring
            _ = (Real.exp (1 / 4 : ℝ) ^ 2 * 288 * coherenceParam H ^ 2 * Real.log (r : ℝ) *
                  (frobeniusNorm H ^ 2 / H.trace ^ 2)) * (m : ℝ) := by
                  rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), hsqrt_sq]; ring
        rw [hmul_sq]
        have hcoeff_nn : 0 ≤ Real.exp (1 / 2 : ℝ) * 288 * coherenceParam H ^ 2 * Real.log (r : ℝ) *
            (frobeniusNorm H ^ 2 / H.trace ^ 2) := by positivity
        calc (Real.exp (1 / 2 : ℝ) * 288 * coherenceParam H ^ 2 * Real.log (r : ℝ) *
              (frobeniusNorm H ^ 2 / H.trace ^ 2)) * (m : ℝ)
            ≤ (Real.exp (1 / 2 : ℝ) * 288 * coherenceParam H ^ 2 * Real.log (r : ℝ) *
                (frobeniusNorm H ^ 2 / H.trace ^ 2)) *
                (diagLowerParam H ^ 2 /
                  (297 * Real.exp (1 / 2 : ℝ) * coherenceParam H ^ 2 * Real.log (r : ℝ)) *
                  (H.trace ^ 2 / frobeniusNorm H ^ 2)) :=
              mul_le_mul_of_nonneg_left hm_frob hcoeff_nn
          _ = (288 / 297 : ℝ) * diagLowerParam H ^ 2 := by
              have hexp12 : (0 : ℝ) < Real.exp (1 / 2 : ℝ) := Real.exp_pos _
              field_simp [hexp12.ne', hmu_pos.ne', hlog.ne', hF.ne', htr.ne']
          _ ≤ ((72 / 73 : ℝ) * diagLowerParam H) ^ 2 := by
              nlinarith [sq_pos_of_pos hℓ]
      exact le_of_sq_le_sq hsq_le (by positivity)
  have htau_le : distortionSharp H r m ≤
      diagLowerParam H -
        diagLowerParam H * (‖H.toEuclideanLin.toContinuousLinearMap‖ / (73 * H.trace)) := by
    unfold distortionSharp
    rw [mul_add]
    linarith
  have hdiff_ge :
      diagLowerParam H * (‖H.toEuclideanLin.toContinuousLinearMap‖ / (73 * H.trace)) ≤
        diagLowerParam H - distortionSharp H r m := by linarith
  have hdiff_pos : 0 < diagLowerParam H - distortionSharp H r m :=
    lt_of_lt_of_le (by positivity) hdiff_ge
  have htr_le_r : H.trace ≤ (r : ℝ) * ‖H.toEuclideanLin.toContinuousLinearMap‖ :=
    Matrix.trace_le_rank_mul_opNorm_of_posSemidef hH hrank
  have hratio :
      (diagUpperParam H + distortionSharp H r m) / (diagLowerParam H - distortionSharp H r m) ≤
      73 * (r : ℝ) * (diagUpperParam H + diagLowerParam H) / diagLowerParam H := by
    calc (diagUpperParam H + distortionSharp H r m) / (diagLowerParam H - distortionSharp H r m)
        ≤ (diagUpperParam H + diagLowerParam H) /
            (diagLowerParam H * (‖H.toEuclideanLin.toContinuousLinearMap‖ / (73 * H.trace))) :=
          div_le_div₀ (by positivity) (by linarith) (by positivity) hdiff_ge
      _ = (73 * (diagUpperParam H + diagLowerParam H) / diagLowerParam H) *
            (H.trace / ‖H.toEuclideanLin.toContinuousLinearMap‖) := by
          field_simp [hℓ.ne', hop.ne', htr.ne']
      _ ≤ (73 * (diagUpperParam H + diagLowerParam H) / diagLowerParam H) * (r : ℝ) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          rw [div_le_iff₀ hop]
          exact htr_le_r
      _ = 73 * (r : ℝ) * (diagUpperParam H + diagLowerParam H) / diagLowerParam H := by ring
  exact ⟨hdiff_ge, hdiff_pos, hratio⟩

private lemma two_mul_log_ge_one_of_two_le {m : ℕ} (hm2 : 2 ≤ m) :
    1 ≤ 2 * Real.log (m : ℝ) := by
  have hhalf_exp : Real.exp (1 / 2 : ℝ) ≤ 2 := by
    have h1 : (-1 / 2 : ℝ) + 1 ≤ Real.exp (-1 / 2 : ℝ) := Real.add_one_le_exp _
    rw [show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by ring, Real.exp_neg] at h1
    have h2 : (1 / 2 : ℝ) ≤ (Real.exp (1 / 2 : ℝ))⁻¹ := by linarith
    simpa using inv_anti₀ (by norm_num : (0 : ℝ) < 1 / 2) h2
  have hlog2 : 1 / 2 ≤ Real.log 2 := by
    have hlog_mono := Real.log_le_log (Real.exp_pos (1 / 2 : ℝ)) hhalf_exp
    rwa [Real.log_exp] at hlog_mono
  have hlogm : Real.log 2 ≤ Real.log (m : ℝ) :=
    Real.log_le_log (by norm_num) (by exact_mod_cast hm2)
  linarith

/-- **Equation `(22)`**: sub-Gaussian concentration bound
`\mathbb{P}_{\mathrm{inj}}\!\left(\|\mathbf{M}^N_s\|_2 \le \frac{\mathrm{Tr}(\mathbf{H}^N)}{N}
\tau_{\sharp}(m)\right) \ge 1 - \frac{1}{r}` via Tropp's Proposition 10. -/
theorem prob_subsampledOffDiagGram_opNorm_le_distortionSharp {N r m : ℕ} [NeZero N] [NeZero m]
    {H : Matrix (Fin N) (Fin N) ℝ} (hH : H.PosSemidef)
    (hadm : isAdmissibleSampleSizeSharp H r m) :
    1 - 1 / (r : ℝ) ≤
      (uniformInjSampleMeasure m N).real
        {ω : {ω : Fin m → Fin N // Function.Injective ω} |
          ‖(subsampledOffDiagGram H ω.1).toEuclideanLin.toContinuousLinearMap‖ ≤
            (H.trace / (N : ℝ)) * distortionSharp H r m} := by
  have hadm' := (isAdmissibleSampleSizeSharp_iff H r m).mp hadm
  rcases hadm' with ⟨hm1, hmr, hrN, hr2, hEven, hdiag, _, _⟩
  have hmN : m ≤ N := hmr.trans hrN
  have hprob := isProbabilityMeasure_uniformInjSampleMeasure hmN
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne N))
  have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr (by omega)
  have htr : 0 < H.trace := Finset.sum_pos (fun i _ ↦ hdiag i) Finset.univ_nonempty
  have hop : 0 < ‖H.toEuclideanLin.toContinuousLinearMap‖ := opNorm_pos_of_diag_pos hdiag
  have hF : 0 < frobeniusNorm H := frobeniusNorm_pos_of_diag_pos hdiag
  have hN2 : 2 ≤ N := hr2.trans hrN
  have hmu_nn : 0 ≤ coherenceParam H := coherenceParam_nonneg hN2 H
  by_cases hmu0 : coherenceParam H = 0
  · have huniv : {ω : {ω : Fin m → Fin N // Function.Injective ω} |
        ‖(subsampledOffDiagGram H ω.1).toEuclideanLin.toContinuousLinearMap‖ ≤
          (H.trace / (N : ℝ)) * distortionSharp H r m} = Set.univ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      have hmat0 : subsampledOffDiagGram H ω.1 = 0 := by
        ext i j
        rw [subsampledOffDiagGram_def, Matrix.sub_apply]
        by_cases hij : i = j
        · subst hij; simp
        · rw [Matrix.diagonal_apply_ne _ hij, sub_zero, subsampledHessian_apply]
          have hωij : ω.1 i ≠ ω.1 j := fun h ↦ hij (ω.2 h)
          have hle := abs_offDiag_le_coherenceParam hF hωij
          rw [hmu0, zero_mul] at hle
          exact abs_nonpos_iff.mp hle
      rw [hmat0, map_zero, map_zero, norm_zero]
      exact mul_nonneg (by positivity) (distortionSharp_nonneg hadm)
    rw [huniv, probReal_univ]
    have hinv_nn : 0 ≤ 1 / (r : ℝ) := by positivity
    linarith
  have hmu_pos : 0 < coherenceParam H := lt_of_le_of_ne hmu_nn (Ne.symm hmu0)
  by_cases hmEq1 : m = 1
  · subst hmEq1
    have huniv : {ω : {ω : Fin 1 → Fin N // Function.Injective ω} |
        ‖(subsampledOffDiagGram H ω.1).toEuclideanLin.toContinuousLinearMap‖ ≤
          (H.trace / (N : ℝ)) * distortionSharp H r 1} = Set.univ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      have hmat0 : subsampledOffDiagGram H ω.1 = 0 := by
        ext i j
        fin_cases i
        fin_cases j
        rw [subsampledOffDiagGram_def]
        simp
      rw [hmat0, map_zero, map_zero, norm_zero]
      exact mul_nonneg (by positivity) (distortionSharp_nonneg hadm)
    rw [huniv, probReal_univ]
    have hinv_nn : 0 ≤ 1 / (r : ℝ) := by positivity
    linarith
  have hm2 : 2 ≤ m := by omega
  let α : ℝ := 6 * Real.sqrt 2 * coherenceParam H * (Real.sqrt (m : ℝ) / (N : ℝ)) * frobeniusNorm H
  let β : ℝ := 2 * (m : ℝ) / (N : ℝ) * ‖H.toEuclideanLin.toContinuousLinearMap‖
  let D : ℝ := 2 * Real.log (m : ℝ)
  let u : ℝ := 2 * Real.sqrt (Real.log (r : ℝ))
  have hα_pos : 0 < α := by positivity
  have hβ_pos : 0 < β := by positivity
  have hD_ge1 : 1 ≤ D := two_mul_log_ge_one_of_two_le hm2
  have hD_pos : 0 < D := lt_of_lt_of_le zero_lt_one hD_ge1
  have hu_ge_sqrtD : Real.sqrt D ≤ u := by
    have hlog_mr : Real.log (m : ℝ) ≤ Real.log (r : ℝ) :=
      Real.log_le_log (by exact_mod_cast hm1) (by exact_mod_cast hmr)
    calc Real.sqrt D = Real.sqrt (2 * Real.log (m : ℝ)) := rfl
      _ ≤ Real.sqrt (4 * Real.log (r : ℝ)) := Real.sqrt_le_sqrt (by linarith)
      _ = 2 * Real.sqrt (Real.log (r : ℝ)) := by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_mul (sq_nonneg 2),
            Real.sqrt_sq (by norm_num)]
  have hmom : ∀ p : ℝ, D ≤ p →
      Integrable (fun ω : {ω : Fin m → Fin N // Function.Injective ω} ↦
        ‖(subsampledOffDiagGram H ω.1).toEuclideanLin.toContinuousLinearMap‖ ^ p)
        (uniformInjSampleMeasure m N) ∧
      (∫ ω, ‖(subsampledOffDiagGram H ω.1).toEuclideanLin.toContinuousLinearMap‖ ^ p
        ∂uniformInjSampleMeasure m N) ^ (1 / p) ≤ α * Real.sqrt p + β := by
    intro p hpD
    refine ⟨Integrable.of_finite, ?_⟩
    have hp1 : 1 ≤ p := hD_ge1.trans hpD
    have hlem5 := subsampledOffDiagGram_opNorm_moment_le_inj hmN hH hEven hdiag hp1
    have hmax : max (Real.log (m : ℝ)) (p / 2) = p / 2 :=
      max_eq_right (by dsimp [D] at hpD; linarith)
    rw [hmax] at hlem5
    have hsqrt_p2 : 12 * Real.sqrt (p / 2) = 6 * Real.sqrt 2 * Real.sqrt p := by
      have hp_nn : 0 ≤ p := le_trans zero_le_one hp1
      rw [Real.sqrt_div hp_nn, Real.sqrt_eq_rpow p]
      have h2 : (2 : ℝ) = Real.sqrt 2 ^ 2 := (Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)).symm
      calc 12 * (p ^ ((1 : ℝ) / 2) / Real.sqrt 2)
          = (6 * (Real.sqrt 2 ^ 2)) * (p ^ ((1 : ℝ) / 2) / Real.sqrt 2) := by
              rw [← h2]; norm_num
        _ = 6 * Real.sqrt 2 * p ^ ((1 : ℝ) / 2) := by
              have hs2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
              field_simp [hs2]
    rw [hsqrt_p2] at hlem5
    dsimp [α, β]
    linarith
  have htail := ProbabilityTheory.measureReal_ge_exp_quarter_mul_le_of_rpow_integral_le
    (ae_of_all _ fun _ ↦ norm_nonneg _)
    hα_pos hβ_pos hD_pos hmom hu_ge_sqrtD
  have hthresh : Real.exp (1 / 4 : ℝ) * (α * u + β) =
      (H.trace / (N : ℝ)) * distortionSharp H r m := by
    have hsqrt_mr : Real.sqrt (m : ℝ) * Real.sqrt (Real.log (r : ℝ)) =
        Real.sqrt ((m : ℝ) * Real.log (r : ℝ)) :=
      (Real.sqrt_mul (Nat.cast_nonneg m) _).symm
    dsimp [α, β, u, distortionSharp]
    calc Real.exp (1 / 4 : ℝ) *
          (6 * Real.sqrt 2 * coherenceParam H * (Real.sqrt (m : ℝ) / (N : ℝ)) * frobeniusNorm H *
              (2 * Real.sqrt (Real.log (r : ℝ))) +
            2 * (m : ℝ) / (N : ℝ) * ‖H.toEuclideanLin.toContinuousLinearMap‖)
        = Real.exp (1 / 4 : ℝ) *
            (2 * (m : ℝ) / (N : ℝ) * ‖H.toEuclideanLin.toContinuousLinearMap‖ +
              12 * Real.sqrt 2 * coherenceParam H *
                (Real.sqrt (m : ℝ) * Real.sqrt (Real.log (r : ℝ))) *
                (frobeniusNorm H / (N : ℝ))) := by ring
      _ = Real.exp (1 / 4 : ℝ) *
            (2 * (m : ℝ) / (N : ℝ) * ‖H.toEuclideanLin.toContinuousLinearMap‖ +
              12 * Real.sqrt 2 * coherenceParam H * Real.sqrt ((m : ℝ) * Real.log (r : ℝ)) *
                (frobeniusNorm H / (N : ℝ))) := by rw [hsqrt_mr]
      _ = (H.trace / (N : ℝ)) *
            (Real.exp (1 / 4 : ℝ) *
              (2 * (m : ℝ) * (‖H.toEuclideanLin.toContinuousLinearMap‖ / H.trace) +
                12 * Real.sqrt 2 * coherenceParam H * Real.sqrt ((m : ℝ) * Real.log (r : ℝ)) *
                  (frobeniusNorm H / H.trace))) := by
            field_simp [htr.ne', hN_pos.ne']
  rw [hthresh] at htail
  have hexp_eq : Real.exp (-(u ^ 2 / 4)) = 1 / (r : ℝ) := by
    have hu_sq : -(u ^ 2 / 4) = -Real.log (r : ℝ) := by
      dsimp [u]
      rw [mul_pow, Real.sq_sqrt (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ r)))]
      ring
    rw [hu_sq, Real.exp_neg, Real.exp_log hr_pos, one_div]
  rw [hexp_eq] at htail
  have hcomp :
      (uniformInjSampleMeasure m N).real
        {ω : {ω : Fin m → Fin N // Function.Injective ω} |
          ‖(subsampledOffDiagGram H ω.1).toEuclideanLin.toContinuousLinearMap‖ ≤
            (H.trace / (N : ℝ)) * distortionSharp H r m}ᶜ =
      1 - (uniformInjSampleMeasure m N).real
        {ω : {ω : Fin m → Fin N // Function.Injective ω} |
          ‖(subsampledOffDiagGram H ω.1).toEuclideanLin.toContinuousLinearMap‖ ≤
            (H.trace / (N : ℝ)) * distortionSharp H r m} := by
    rw [measureReal_compl MeasurableSet.of_discrete, probReal_univ]
  have hcompl_eq :
      {ω : {ω : Fin m → Fin N // Function.Injective ω} |
        ‖(subsampledOffDiagGram H ω.1).toEuclideanLin.toContinuousLinearMap‖ ≤
          (H.trace / (N : ℝ)) * distortionSharp H r m}ᶜ ⊆
      {ω : {ω : Fin m → Fin N // Function.Injective ω} |
        (H.trace / (N : ℝ)) * distortionSharp H r m ≤
          ‖(subsampledOffDiagGram H ω.1).toEuclideanLin.toContinuousLinearMap‖} := by
    intro ω hω
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le] at hω ⊢
    exact hω.le
  have hcompl_le :
      (uniformInjSampleMeasure m N).real
        {ω : {ω : Fin m → Fin N // Function.Injective ω} |
          ‖(subsampledOffDiagGram H ω.1).toEuclideanLin.toContinuousLinearMap‖ ≤
            (H.trace / (N : ℝ)) * distortionSharp H r m}ᶜ ≤ 1 / (r : ℝ) :=
    (measureReal_mono hcompl_eq).trans htail
  linarith

/-- Tail bound with the paper's literal `distortion` constant `12` (`isAdmissibleSampleSize`):
`\mathbb{P}_{\mathrm{inj}}\!\left(\|\mathbf{M}^N_s\|_2 \le \frac{\mathrm{Tr}(\mathbf{H}^N)}{N}
\tau(m)\right) \ge 1 - \frac{1}{\sqrt{r}}`. -/
theorem prob_subsampledOffDiagGram_opNorm_le_distortion_sqrt {N r m : ℕ} [NeZero N] [NeZero m]
    {H : Matrix (Fin N) (Fin N) ℝ} (hH : H.PosSemidef)
    (hadm : isAdmissibleSampleSize H r m) :
    1 - 1 / Real.sqrt (r : ℝ) ≤
      (uniformInjSampleMeasure m N).real
        {ω : {ω : Fin m → Fin N // Function.Injective ω} |
          ‖(subsampledOffDiagGram H ω.1).toEuclideanLin.toContinuousLinearMap‖ ≤
            (H.trace / (N : ℝ)) * distortion H r m} := by
  have hadm' := (isAdmissibleSampleSize_iff H r m).mp hadm
  rcases hadm' with ⟨hm1, hmr, hrN, hr2, hEven, hdiag, _, _⟩
  have hmN : m ≤ N := hmr.trans hrN
  have hprob := isProbabilityMeasure_uniformInjSampleMeasure hmN
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne N))
  have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr (by omega)
  have htr : 0 < H.trace := Finset.sum_pos (fun i _ ↦ hdiag i) Finset.univ_nonempty
  have hop : 0 < ‖H.toEuclideanLin.toContinuousLinearMap‖ := opNorm_pos_of_diag_pos hdiag
  have hF : 0 < frobeniusNorm H := frobeniusNorm_pos_of_diag_pos hdiag
  have hN2 : 2 ≤ N := hr2.trans hrN
  have hmu_nn : 0 ≤ coherenceParam H := coherenceParam_nonneg hN2 H
  by_cases hmu0 : coherenceParam H = 0
  · have huniv : {ω : {ω : Fin m → Fin N // Function.Injective ω} |
        ‖(subsampledOffDiagGram H ω.1).toEuclideanLin.toContinuousLinearMap‖ ≤
          (H.trace / (N : ℝ)) * distortion H r m} = Set.univ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      have hmat0 : subsampledOffDiagGram H ω.1 = 0 := by
        ext i j
        rw [subsampledOffDiagGram_def, Matrix.sub_apply]
        by_cases hij : i = j
        · subst hij; simp
        · rw [Matrix.diagonal_apply_ne _ hij, sub_zero, subsampledHessian_apply]
          have hωij : ω.1 i ≠ ω.1 j := fun h ↦ hij (ω.2 h)
          have hle := abs_offDiag_le_coherenceParam hF hωij
          rw [hmu0, zero_mul] at hle
          exact abs_nonpos_iff.mp hle
      rw [hmat0, map_zero, map_zero, norm_zero]
      exact mul_nonneg (by positivity) (distortion_nonneg hadm)
    rw [huniv, probReal_univ]
    have hinv_nn : 0 ≤ 1 / Real.sqrt (r : ℝ) := by positivity
    linarith
  have hmu_pos : 0 < coherenceParam H := lt_of_le_of_ne hmu_nn (Ne.symm hmu0)
  by_cases hmEq1 : m = 1
  · subst hmEq1
    have huniv : {ω : {ω : Fin 1 → Fin N // Function.Injective ω} |
        ‖(subsampledOffDiagGram H ω.1).toEuclideanLin.toContinuousLinearMap‖ ≤
          (H.trace / (N : ℝ)) * distortion H r 1} = Set.univ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      have hmat0 : subsampledOffDiagGram H ω.1 = 0 := by
        ext i j
        fin_cases i
        fin_cases j
        rw [subsampledOffDiagGram_def]
        simp
      rw [hmat0, map_zero, map_zero, norm_zero]
      exact mul_nonneg (by positivity) (distortion_nonneg hadm)
    rw [huniv, probReal_univ]
    have hinv_nn : 0 ≤ 1 / Real.sqrt (r : ℝ) := by positivity
    linarith
  have hm2 : 2 ≤ m := by omega
  let α : ℝ := 6 * Real.sqrt 2 * coherenceParam H * (Real.sqrt (m : ℝ) / (N : ℝ)) * frobeniusNorm H
  let β : ℝ := 2 * (m : ℝ) / (N : ℝ) * ‖H.toEuclideanLin.toContinuousLinearMap‖
  let D : ℝ := 2 * Real.log (m : ℝ)
  let u : ℝ := Real.sqrt 2 * Real.sqrt (Real.log (r : ℝ))
  have hα_pos : 0 < α := by positivity
  have hβ_pos : 0 < β := by positivity
  have hD_ge1 : 1 ≤ D := two_mul_log_ge_one_of_two_le hm2
  have hD_pos : 0 < D := lt_of_lt_of_le zero_lt_one hD_ge1
  have hu_ge_sqrtD : Real.sqrt D ≤ u := by
    have hlog_mr : Real.log (m : ℝ) ≤ Real.log (r : ℝ) :=
      Real.log_le_log (by exact_mod_cast hm1) (by exact_mod_cast hmr)
    calc Real.sqrt D = Real.sqrt (2 * Real.log (m : ℝ)) := rfl
      _ ≤ Real.sqrt (2 * Real.log (r : ℝ)) := Real.sqrt_le_sqrt (by linarith)
      _ = Real.sqrt 2 * Real.sqrt (Real.log (r : ℝ)) := Real.sqrt_mul (by norm_num) _
  have hmom : ∀ p : ℝ, D ≤ p →
      Integrable (fun ω : {ω : Fin m → Fin N // Function.Injective ω} ↦
        ‖(subsampledOffDiagGram H ω.1).toEuclideanLin.toContinuousLinearMap‖ ^ p)
        (uniformInjSampleMeasure m N) ∧
      (∫ ω, ‖(subsampledOffDiagGram H ω.1).toEuclideanLin.toContinuousLinearMap‖ ^ p
        ∂uniformInjSampleMeasure m N) ^ (1 / p) ≤ α * Real.sqrt p + β := by
    intro p hpD
    refine ⟨Integrable.of_finite, ?_⟩
    have hp1 : 1 ≤ p := hD_ge1.trans hpD
    have hlem5 := subsampledOffDiagGram_opNorm_moment_le_inj hmN hH hEven hdiag hp1
    have hmax : max (Real.log (m : ℝ)) (p / 2) = p / 2 :=
      max_eq_right (by dsimp [D] at hpD; linarith)
    rw [hmax] at hlem5
    have hsqrt_p2 : 12 * Real.sqrt (p / 2) = 6 * Real.sqrt 2 * Real.sqrt p := by
      have hp_nn : 0 ≤ p := le_trans zero_le_one hp1
      rw [Real.sqrt_div hp_nn, Real.sqrt_eq_rpow p]
      have h2 : (2 : ℝ) = Real.sqrt 2 ^ 2 := (Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)).symm
      calc 12 * (p ^ ((1 : ℝ) / 2) / Real.sqrt 2)
          = (6 * (Real.sqrt 2 ^ 2)) * (p ^ ((1 : ℝ) / 2) / Real.sqrt 2) := by
              rw [← h2]; norm_num
        _ = 6 * Real.sqrt 2 * p ^ ((1 : ℝ) / 2) := by
              have hs2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
              field_simp [hs2]
    rw [hsqrt_p2] at hlem5
    dsimp [α, β]
    linarith
  have htail := ProbabilityTheory.measureReal_ge_exp_quarter_mul_le_of_rpow_integral_le
    (ae_of_all _ fun _ ↦ norm_nonneg _)
    hα_pos hβ_pos hD_pos hmom hu_ge_sqrtD
  have hthresh : Real.exp (1 / 4 : ℝ) * (α * u + β) =
      (H.trace / (N : ℝ)) * distortion H r m := by
    have hsqrt_mr : Real.sqrt (m : ℝ) * Real.sqrt (Real.log (r : ℝ)) =
        Real.sqrt ((m : ℝ) * Real.log (r : ℝ)) :=
      (Real.sqrt_mul (Nat.cast_nonneg m) _).symm
    rw [distortion_def]
    dsimp [α, β, u]
    calc Real.exp (1 / 4 : ℝ) *
          (6 * Real.sqrt 2 * coherenceParam H * (Real.sqrt (m : ℝ) / (N : ℝ)) * frobeniusNorm H *
              (Real.sqrt 2 * Real.sqrt (Real.log (r : ℝ))) +
            2 * (m : ℝ) / (N : ℝ) * ‖H.toEuclideanLin.toContinuousLinearMap‖)
        = Real.exp (1 / 4 : ℝ) *
            (2 * (m : ℝ) / (N : ℝ) * ‖H.toEuclideanLin.toContinuousLinearMap‖ +
              6 * (Real.sqrt 2 ^ 2) * coherenceParam H *
                (Real.sqrt (m : ℝ) * Real.sqrt (Real.log (r : ℝ))) *
                (frobeniusNorm H / (N : ℝ))) := by ring
      _ = Real.exp (1 / 4 : ℝ) *
            (2 * (m : ℝ) / (N : ℝ) * ‖H.toEuclideanLin.toContinuousLinearMap‖ +
              12 * coherenceParam H * Real.sqrt ((m : ℝ) * Real.log (r : ℝ)) *
                (frobeniusNorm H / (N : ℝ))) := by
            rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), hsqrt_mr]
            ring
      _ = (H.trace / (N : ℝ)) *
            (Real.exp (1 / 4 : ℝ) *
              (2 * (m : ℝ) * (‖H.toEuclideanLin.toContinuousLinearMap‖ / H.trace) +
                12 * coherenceParam H * Real.sqrt ((m : ℝ) * Real.log (r : ℝ)) *
                  (frobeniusNorm H / H.trace))) := by
            field_simp [htr.ne', hN_pos.ne']
  rw [hthresh] at htail
  have hexp_eq : Real.exp (-(u ^ 2 / 4)) = 1 / Real.sqrt (r : ℝ) := by
    have hu_sq : -(u ^ 2 / 4) = -(Real.log (r : ℝ) * ((1 : ℝ) / 2)) := by
      dsimp [u]
      rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2),
        Real.sq_sqrt (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ r)))]
      ring
    rw [hu_sq, Real.exp_neg, ← Real.rpow_def_of_pos hr_pos, ← Real.sqrt_eq_rpow, one_div]
  rw [hexp_eq] at htail
  have hcomp :
      (uniformInjSampleMeasure m N).real
        {ω : {ω : Fin m → Fin N // Function.Injective ω} |
          ‖(subsampledOffDiagGram H ω.1).toEuclideanLin.toContinuousLinearMap‖ ≤
            (H.trace / (N : ℝ)) * distortion H r m}ᶜ =
      1 - (uniformInjSampleMeasure m N).real
        {ω : {ω : Fin m → Fin N // Function.Injective ω} |
          ‖(subsampledOffDiagGram H ω.1).toEuclideanLin.toContinuousLinearMap‖ ≤
            (H.trace / (N : ℝ)) * distortion H r m} := by
    rw [measureReal_compl MeasurableSet.of_discrete, probReal_univ]
  have hcompl_eq :
      {ω : {ω : Fin m → Fin N // Function.Injective ω} |
        ‖(subsampledOffDiagGram H ω.1).toEuclideanLin.toContinuousLinearMap‖ ≤
          (H.trace / (N : ℝ)) * distortion H r m}ᶜ ⊆
      {ω : {ω : Fin m → Fin N // Function.Injective ω} |
        (H.trace / (N : ℝ)) * distortion H r m ≤
          ‖(subsampledOffDiagGram H ω.1).toEuclideanLin.toContinuousLinearMap‖} := by
    intro ω hω
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le] at hω ⊢
    exact hω.le
  have hcompl_le :
      (uniformInjSampleMeasure m N).real
        {ω : {ω : Fin m → Fin N // Function.Injective ω} |
          ‖(subsampledOffDiagGram H ω.1).toEuclideanLin.toContinuousLinearMap‖ ≤
            (H.trace / (N : ℝ)) * distortion H r m}ᶜ ≤ 1 / Real.sqrt (r : ℝ) :=
    (measureReal_mono hcompl_eq).trans htail
  linarith

end TailBounds

end Papers.arxiv_2403_05935
