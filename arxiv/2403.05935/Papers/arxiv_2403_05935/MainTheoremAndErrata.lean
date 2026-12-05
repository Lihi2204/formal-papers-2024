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

public import Papers.arxiv_2403_05935.TailBounds

import Mathlib.Data.Fintype.CardEmbedding

/-!
# Main Well-Conditioning Theorem, Remark 1 Cut-Off, Intended-Domain Witness, and Errata

Formalizes the main theorem and remarks of Section 3.1 of Jin, Li, Nair, and Stechmann
(`arXiv:2403.05935v1`):
- `well_conditioned_subsampledHessian_prob_ge`: **Theorem 2 (`\label{thm: well-conditioned hess}`,
  Equations `(14)`–`(16)`)** under uniform sampling without replacement (`uniformInjSampleMeasure`)
  and the `\sqrt{2}`-refined admissibility predicate `isAdmissibleSampleSizeSharp`, proving
  `\mathbb{P}_{\mathrm{inj}}(\mathbf{H}^N_s \text{ invertible} \wedge
  \mathrm{cond}(\mathbf{H}^N_s) \le \frac{L + \tau_{\sharp}(m)}{\ell - \tau_{\sharp}(m)})
  \ge 1 - \frac{1}{r}`.
- `well_conditioned_subsampledHessian_poly_bound`: **Equation `(17)`** and **Equation `(6)`**
  polynomial condition-number
  threshold `\frac{73 r (L + \ell)}{\ell}` with probability `\ge 1 - \frac{1}{r}`.
- `well_conditioned_subsampledHessian_prob_ge_literal_sqrt`: **Theorem 2** under the paper's
  literal `distortion` constant `12` (`isAdmissibleSampleSize`), holding with probability
  `\ge 1 - \frac{1}{\sqrt{r}}`.
- `well_conditioned_subsampledHessian_prob_ge_diagCutoff`: **Remark 1 (`\label{remark: use of
  parameters}`, Equations `(24)`–`(25)`)** high-probability diagonal quantile cut-off with
  multiplicative scaling `\ell_0 \frac{\mathrm{Tr}(\mathbf{H}^N)}{N}` and
  `L_0 \frac{\mathrm{Tr}(\mathbf{H}^N)}{N}`, giving probability `\ge 1 - \frac{1}{r} - \eta`.
- `intended_domain_gaussNewtonHessian_witness`: joint non-vacuity witness on a genuine
  rank-deficient (`r = 20001 < N = 20002`), non-diagonal (`\mu > 0`) discrete Gauss-Newton
  Hessian `\mathbf{H}^N = \Phi^N \Phi^{N\top}`.
- Compiling counterexamples documenting three mathematical errata in `arXiv:2403.05935v1`
  (`erratum_withReplacement_offDiag_identity_ne`, `erratum_withReplacement_thm2_counterexample`,
  `erratum_sqrt2_factor_tail_exponent`, `erratum_remark1_division_counterexample`).
-/

public section

open scoped InnerProductSpace Matrix ComplexOrder Matrix.Norms.L2Operator ENNReal
open Filter MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2403_05935

section MainTheorem

/-- **Theorem 2 (`\label{thm: well-conditioned hess}`, Equations `(14)`–`(16)`)**: for a positive
semidefinite discrete Hessian `\mathbf{H}^N \in \mathbb{R}^{N \times N}` of rank at most `r` and
an admissible subsampling dimension `m` (`isAdmissibleSampleSizeSharp`), the subsampled Hessian
`\mathbf{H}^N_s(\omega) = \mathbf{S}^N(\omega) \mathbf{H}^N \mathbf{S}^N(\omega)^\top` under
uniform sampling without replacement (`uniformInjSampleMeasure`) is invertible and satisfies
`\mathrm{cond}(\mathbf{H}^N_s) \le \frac{L + \tau_{\sharp}(m)}{\ell - \tau_{\sharp}(m)}` with
probability at least `1 - \frac{1}{r}`. -/
theorem well_conditioned_subsampledHessian_prob_ge {N r m : ℕ} [NeZero N] [NeZero m]
    {H : Matrix (Fin N) (Fin N) ℝ} (hH : H.PosSemidef) (hrank : H.rank ≤ r)
    (hadm : isAdmissibleSampleSizeSharp H r m) :
    1 - 1 / (r : ℝ) ≤
      (uniformInjSampleMeasure m N).real
        {ω : {ω : Fin m → Fin N // Function.Injective ω} |
          IsUnit (subsampledHessian H ω.1) ∧
            TauCeti.conditionNumber (subsampledHessian H ω.1).toEuclideanLin.toContinuousLinearMap ≤
              (diagUpperParam H + distortionSharp H r m) /
                (diagLowerParam H - distortionSharp H r m)} := by
  have hadm' := (isAdmissibleSampleSizeSharp_iff H r m).mp hadm
  have hmN : m ≤ N := hadm'.2.1.trans hadm'.2.2.1
  have hprob := isProbabilityMeasure_uniformInjSampleMeasure hmN
  have hdiag := hadm'.2.2.2.2.2.1
  have htau_nn : 0 ≤ distortionSharp H r m := distortionSharp_nonneg hadm
  have htau_lt : distortionSharp H r m < diagLowerParam H :=
    sub_pos.mp (distortionSharp_lt_diagLowerParam_and_ratio_le hH hrank hadm).2.1
  have htail := prob_subsampledOffDiagGram_opNorm_le_distortionSharp hH hadm
  refine htail.trans (measureReal_mono fun ω hω ↦ ?_)
  exact subsampledHessian_isUnit_and_cond_le_of_offDiag_le hH hdiag htau_nn htau_lt ω.1 hω

/-- **Theorem 2 + Equation `(17)` & Equation `(6)`**: under `isAdmissibleSampleSizeSharp`,
`\mathbf{H}^N_s` is invertible
with condition number bounded linearly in `r` by `\frac{73 r (L + \ell)}{\ell}` with probability
at least `1 - \frac{1}{r}`. -/
theorem well_conditioned_subsampledHessian_poly_bound {N r m : ℕ} [NeZero N] [NeZero m]
    {H : Matrix (Fin N) (Fin N) ℝ} (hH : H.PosSemidef) (hrank : H.rank ≤ r)
    (hadm : isAdmissibleSampleSizeSharp H r m) :
    1 - 1 / (r : ℝ) ≤
      (uniformInjSampleMeasure m N).real
        {ω : {ω : Fin m → Fin N // Function.Injective ω} |
          IsUnit (subsampledHessian H ω.1) ∧
            TauCeti.conditionNumber (subsampledHessian H ω.1).toEuclideanLin.toContinuousLinearMap ≤
              73 * (r : ℝ) * (diagUpperParam H + diagLowerParam H) / diagLowerParam H} := by
  have hadm' := (isAdmissibleSampleSizeSharp_iff H r m).mp hadm
  have hmN : m ≤ N := hadm'.2.1.trans hadm'.2.2.1
  have hprob := isProbabilityMeasure_uniformInjSampleMeasure hmN
  have hratio := (distortionSharp_lt_diagLowerParam_and_ratio_le hH hrank hadm).2.2
  refine (well_conditioned_subsampledHessian_prob_ge hH hrank hadm).trans (measureReal_mono ?_)
  rintro ω ⟨hunit, hcond⟩
  exact ⟨hunit, hcond.trans hratio⟩

/-- **Theorem 2 under literal Equation `(16)` constant `12`**: under `isAdmissibleSampleSize`
(using the paper's literal `distortion` constant `12` in Equation `(16)`), `\mathbf{H}^N_s` is
invertible and satisfies `\mathrm{cond}(\mathbf{H}^N_s) \le \frac{L + \tau(m)}{\ell - \tau(m)}`
with probability at least `1 - \frac{1}{\sqrt{r}}`. -/
theorem well_conditioned_subsampledHessian_prob_ge_literal_sqrt {N r m : ℕ} [NeZero N] [NeZero m]
    {H : Matrix (Fin N) (Fin N) ℝ} (hH : H.PosSemidef) (hrank : H.rank ≤ r)
    (hadm : isAdmissibleSampleSize H r m) :
    1 - 1 / Real.sqrt (r : ℝ) ≤
      (uniformInjSampleMeasure m N).real
        {ω : {ω : Fin m → Fin N // Function.Injective ω} |
          IsUnit (subsampledHessian H ω.1) ∧
            TauCeti.conditionNumber (subsampledHessian H ω.1).toEuclideanLin.toContinuousLinearMap ≤
              (diagUpperParam H + distortion H r m) /
                (diagLowerParam H - distortion H r m)} :=
  (prob_subsampledOffDiagGram_opNorm_le_distortion_sqrt hH hadm).trans
    (prob_conditionNumber_le_ge_prob_offDiag_le hH hrank hadm)

end MainTheorem

section RemarkDiagonalCutoff

private lemma l2_opNorm_eq_toEuclideanCLM {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    ‖A‖ = ‖A.toEuclideanLin.toContinuousLinearMap‖ := by
  rw [← Matrix.l2_opNorm_toEuclideanCLM]
  rfl

private lemma exists_diag_eq_eigenvalue_diag {m : ℕ} (d : Fin m → ℝ) (i : Fin m) :
    ∃ k : Fin m, (Matrix.isHermitian_diagonal d).eigenvalues i = d k := by
  let hD := Matrix.isHermitian_diagonal d
  have hv := hD.mulVec_eigenvectorBasis i
  have hne : (hD.eigenvectorBasis i).ofLp ≠ 0 := by
    intro h0
    have hn := hD.eigenvectorBasis.norm_eq_one i
    rw [show hD.eigenvectorBasis i = 0 from WithLp.ofLp_injective 2 h0, norm_zero] at hn
    exact zero_ne_one hn
  obtain ⟨k, hk⟩ := Function.ne_iff.mp hne
  refine ⟨k, ?_⟩
  have hrow := congrFun hv k
  simp only [Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul] at hrow
  exact mul_right_cancel₀ hk hrow.symm

/-- Deterministic Weyl perturbation step for **Remark 1**:
when the sampled diagonal entries of `\mathbf{H}^N_s(\omega)` lie in
`[\ell_0 \frac{\mathrm{Tr}(\mathbf{H}^N)}{N}, L_0 \frac{\mathrm{Tr}(\mathbf{H}^N)}{N}]` and
`\|\mathbf{M}^N_s(\omega)\|_2 \le \frac{\mathrm{Tr}(\mathbf{H}^N)}{N} \tau` with `0 \le \tau <
\ell_0`, `\mathbf{H}^N_s(\omega)` is invertible with `\mathrm{cond}(\mathbf{H}^N_s(\omega)) \le
\frac{L_0 + \tau}{\ell_0 - \tau}`. -/
theorem subsampledHessian_isUnit_and_cond_le_of_diag_bounds {N m : ℕ} [NeZero N] [NeZero m]
    {H : Matrix (Fin N) (Fin N) ℝ} (hH : H.PosSemidef) (htr : 0 < H.trace)
    {ℓ₀ L₀ τ : ℝ} (hL₀ : 0 < L₀) (hτ_nn : 0 ≤ τ) (hτ_lt : τ < ℓ₀)
    (ω : Fin m → Fin N)
    (hlow : ℓ₀ * (H.trace / (N : ℝ)) ≤
      Finset.univ.inf' Finset.univ_nonempty (fun i : Fin m ↦ subsampledHessian H ω i i))
    (hhigh :
      Finset.univ.sup' Finset.univ_nonempty (fun i : Fin m ↦ subsampledHessian H ω i i) ≤
        L₀ * (H.trace / (N : ℝ)))
    (hM_le : ‖(subsampledOffDiagGram H ω).toEuclideanLin.toContinuousLinearMap‖ ≤
      (H.trace / (N : ℝ)) * τ) :
    IsUnit (subsampledHessian H ω) ∧
      TauCeti.conditionNumber (subsampledHessian H ω).toEuclideanLin.toContinuousLinearMap ≤
        (L₀ + τ) / (ℓ₀ - τ) := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne N))
  let Hs := subsampledHessian H ω
  let D := Matrix.diagonal (Matrix.diag Hs)
  let Ms := subsampledOffDiagGram H ω
  have hHs_herm : Hs.IsHermitian := subsampledHessian_isHermitian hH.1 ω
  have hD_herm : D.IsHermitian := Matrix.isHermitian_diagonal (Matrix.diag Hs)
  have hsub : Hs - D = Ms := (subsampledOffDiagGram_def H ω).symm
  have hweyl_min := hHs_herm.abs_minEigenvalue_sub_le_l2_opNorm hD_herm
  have hweyl_max := hHs_herm.abs_maxEigenvalue_sub_le_l2_opNorm hD_herm
  rw [hsub, l2_opNorm_eq_toEuclideanCLM] at hweyl_min hweyl_max
  have hD_min : ℓ₀ * (H.trace / (N : ℝ)) ≤ hD_herm.minEigenvalue := by
    rw [hD_herm.minEigenvalue_eq_sInf_range]
    refine le_csInf (Set.range_nonempty _) ?_
    rintro _ ⟨i, rfl⟩
    obtain ⟨k, hk⟩ := exists_diag_eq_eigenvalue_diag (Matrix.diag Hs) i
    rw [hk, Matrix.diag_apply]
    exact hlow.trans (Finset.inf'_le (fun j : Fin m ↦ Hs j j) (Finset.mem_univ k))
  have hD_max : hD_herm.maxEigenvalue ≤ L₀ * (H.trace / (N : ℝ)) := by
    rw [hD_herm.maxEigenvalue_eq_sSup_range]
    refine csSup_le (Set.range_nonempty _) ?_
    rintro _ ⟨i, rfl⟩
    obtain ⟨k, hk⟩ := exists_diag_eq_eigenvalue_diag (Matrix.diag Hs) i
    rw [hk, Matrix.diag_apply]
    exact (Finset.le_sup' (fun j : Fin m ↦ Hs j j) (Finset.mem_univ k)).trans hhigh
  have hmin_ge : (ℓ₀ - τ) * (H.trace / (N : ℝ)) ≤ hHs_herm.minEigenvalue := by
    have habs := (abs_le.mp hweyl_min).1
    nlinarith
  have hmax_le : hHs_herm.maxEigenvalue ≤ (L₀ + τ) * (H.trace / (N : ℝ)) := by
    have habs := (abs_le.mp hweyl_max).2
    nlinarith
  have hmin_pos : 0 < hHs_herm.minEigenvalue :=
    lt_of_lt_of_le (mul_pos (sub_pos.mpr hτ_lt) (div_pos htr hN_pos)) hmin_ge
  have hHs_pd : Hs.PosDef := hHs_herm.posDef_iff_minEigenvalue_pos.mpr hmin_pos
  have hunit : IsUnit Hs := hHs_pd.isUnit
  refine ⟨hunit, ?_⟩
  rw [subsampledHessian_conditionNumber_eq hH ω hunit]
  calc hHs_herm.maxEigenvalue / hHs_herm.minEigenvalue
      ≤ ((L₀ + τ) * (H.trace / (N : ℝ))) / ((ℓ₀ - τ) * (H.trace / (N : ℝ))) :=
        div_le_div₀ (by positivity) hmax_le (mul_pos (sub_pos.mpr hτ_lt) (div_pos htr hN_pos))
          hmin_ge
    _ = (L₀ + τ) / (ℓ₀ - τ) := by field_simp [htr.ne', hN_pos.ne']

/-- **Remark 1 (`\label{remark: use of parameters}`, Equations `(24)`–`(25)`, repaired
multiplicative diagonal quantile cut-off)**: if the sampled minimum and maximum diagonal entries
violate `\ell_0 \frac{\mathrm{Tr}(\mathbf{H}^N)}{N}` and `L_0 \frac{\mathrm{Tr}(\mathbf{H}^N)}{N}`
with probability at most `\eta / 2` each, and `\|\mathbf{M}^N_s\|_2 > \frac{\mathrm{Tr}(
\mathbf{H}^N)}{N} \tau` with probability at most `1 / r`, then `\mathbf{H}^N_s` is invertible
with `\mathrm{cond}(\mathbf{H}^N_s) \le \frac{L_0 + \tau}{\ell_0 - \tau}` with probability at
least `1 - \frac{1}{r} - \eta`. -/
theorem well_conditioned_subsampledHessian_prob_ge_diagCutoff {N r m : ℕ} [NeZero N] [NeZero m]
    (hmN : m ≤ N) {H : Matrix (Fin N) (Fin N) ℝ} (hH : H.PosSemidef) (htr : 0 < H.trace)
    {η ℓ₀ L₀ τ : ℝ} (hL₀ : 0 < L₀) (hτ_nn : 0 ≤ τ) (hτ_lt : τ < ℓ₀)
    (hlow_prob :
      (uniformInjSampleMeasure m N).real
        {ω : {ω : Fin m → Fin N // Function.Injective ω} |
          Finset.univ.inf' Finset.univ_nonempty (fun i : Fin m ↦ subsampledHessian H ω.1 i i) <
            ℓ₀ * (H.trace / (N : ℝ))} ≤ η / 2)
    (hhigh_prob :
      (uniformInjSampleMeasure m N).real
        {ω : {ω : Fin m → Fin N // Function.Injective ω} |
          L₀ * (H.trace / (N : ℝ)) <
            Finset.univ.sup' Finset.univ_nonempty (fun i : Fin m ↦ subsampledHessian H ω.1 i i)} ≤
        η / 2)
    (hoff_prob :
      (uniformInjSampleMeasure m N).real
        {ω : {ω : Fin m → Fin N // Function.Injective ω} |
          (H.trace / (N : ℝ)) * τ <
            ‖(subsampledOffDiagGram H ω.1).toEuclideanLin.toContinuousLinearMap‖} ≤ 1 / (r : ℝ)) :
    1 - 1 / (r : ℝ) - η ≤
      (uniformInjSampleMeasure m N).real
        {ω : {ω : Fin m → Fin N // Function.Injective ω} |
          IsUnit (subsampledHessian H ω.1) ∧
            TauCeti.conditionNumber (subsampledHessian H ω.1).toEuclideanLin.toContinuousLinearMap ≤
              (L₀ + τ) / (ℓ₀ - τ)} := by
  have hprob := isProbabilityMeasure_uniformInjSampleMeasure hmN
  let S := {ω : {ω : Fin m → Fin N // Function.Injective ω} |
    IsUnit (subsampledHessian H ω.1) ∧
      TauCeti.conditionNumber (subsampledHessian H ω.1).toEuclideanLin.toContinuousLinearMap ≤
        (L₀ + τ) / (ℓ₀ - τ)}
  let Elow := {ω : {ω : Fin m → Fin N // Function.Injective ω} |
    Finset.univ.inf' Finset.univ_nonempty (fun i : Fin m ↦ subsampledHessian H ω.1 i i) <
      ℓ₀ * (H.trace / (N : ℝ))}
  let Ehigh := {ω : {ω : Fin m → Fin N // Function.Injective ω} |
    L₀ * (H.trace / (N : ℝ)) <
      Finset.univ.sup' Finset.univ_nonempty (fun i : Fin m ↦ subsampledHessian H ω.1 i i)}
  let Eoff := {ω : {ω : Fin m → Fin N // Function.Injective ω} |
    (H.trace / (N : ℝ)) * τ <
      ‖(subsampledOffDiagGram H ω.1).toEuclideanLin.toContinuousLinearMap‖}
  have hsub : Sᶜ ⊆ (Elow ∪ Ehigh) ∪ Eoff := by
    intro ω hω
    by_contra hnot
    simp only [Set.mem_union, not_or] at hnot
    rcases hnot with ⟨⟨hnlow, hnhigh⟩, hnoff⟩
    simp only [Elow, Ehigh, Eoff, Set.mem_ofPred_eq, not_lt] at hnlow hnhigh hnoff
    have hgood := subsampledHessian_isUnit_and_cond_le_of_diag_bounds
      hH htr hL₀ hτ_nn hτ_lt ω.1 hnlow hnhigh hnoff
    exact hω hgood
  have h1 : (uniformInjSampleMeasure m N).real Sᶜ ≤
      (uniformInjSampleMeasure m N).real ((Elow ∪ Ehigh) ∪ Eoff) :=
    measureReal_mono hsub
  have h2 := measureReal_union_le (μ := uniformInjSampleMeasure m N) (Elow ∪ Ehigh) Eoff
  have h3 := measureReal_union_le (μ := uniformInjSampleMeasure m N) Elow Ehigh
  have hunion_le : (uniformInjSampleMeasure m N).real Sᶜ ≤ 1 / (r : ℝ) + η := by
    linarith
  have hcompl :
      (uniformInjSampleMeasure m N).real Sᶜ = 1 - (uniformInjSampleMeasure m N).real S := by
    rw [measureReal_compl MeasurableSet.of_discrete, probReal_univ]
  change 1 - 1 / (r : ℝ) - η ≤ (uniformInjSampleMeasure m N).real S
  linarith

end RemarkDiagonalCutoff

section IntendedDomainWitness

/-- Sensitivity Jacobian `\Phi \in \mathbb{R}^{(r + 1) \times r}` whose first `r` rows form
`I_r` and whose last row has constant entries `1 / \sqrt{r}`. -/
noncomputable def genWitnessSensitivityMatrix (r : ℕ) : Matrix (Fin (r + 1)) (Fin r) ℝ :=
  fun i j ↦ if i.1 < r then (if i.1 = j.1 then 1 else 0) else 1 / Real.sqrt (r : ℝ)

private lemma genWitnessHessian_apply {r : ℕ} (hr : 1 ≤ r) (i₁ i₂ : Fin (r + 1)) :
    discreteGaussNewtonHessian (genWitnessSensitivityMatrix r) i₁ i₂ =
      if i₁.1 < r then
        (if i₂.1 < r then (if i₁ = i₂ then 1 else 0) else 1 / Real.sqrt (r : ℝ))
      else
        (if i₂.1 < r then 1 / Real.sqrt (r : ℝ) else 1) := by
  have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr (by omega)
  rw [discreteGaussNewtonHessian_apply]
  by_cases hi₁ : i₁.1 < r <;> by_cases hi₂ : i₂.1 < r
  · simp only [hi₁, hi₂, ↓reduceIte]
    by_cases heq : i₁ = i₂
    · subst heq
      simp only [↓reduceIte]
      rw [Finset.sum_eq_single ⟨i₁.1, hi₁⟩]
      · simp [genWitnessSensitivityMatrix, hi₁]
      · intro j _ hj
        have hne : i₁.1 ≠ j.1 := fun h ↦ hj (Fin.ext h.symm)
        simp [genWitnessSensitivityMatrix, hi₁, hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    · simp only [heq, ↓reduceIte]
      rw [Finset.sum_eq_single ⟨i₁.1, hi₁⟩]
      · have hne12 : i₂.1 ≠ i₁.1 := fun h ↦ heq (Fin.ext h.symm)
        simp [genWitnessSensitivityMatrix, hi₁, hi₂, hne12]
      · intro j _ hj
        have hne : i₁.1 ≠ j.1 := fun h ↦ hj (Fin.ext h.symm)
        simp [genWitnessSensitivityMatrix, hi₁, hne]
      · intro h; exact absurd (Finset.mem_univ _) h
  · simp only [hi₁, hi₂, ↓reduceIte]
    rw [Finset.sum_eq_single ⟨i₁.1, hi₁⟩]
    · simp [genWitnessSensitivityMatrix, hi₁, hi₂]
    · intro j _ hj
      have hne : i₁.1 ≠ j.1 := fun h ↦ hj (Fin.ext h.symm)
      simp [genWitnessSensitivityMatrix, hi₁, hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  · simp only [hi₁, hi₂, ↓reduceIte]
    rw [Finset.sum_eq_single ⟨i₂.1, hi₂⟩]
    · simp [genWitnessSensitivityMatrix, hi₁, hi₂]
    · intro j _ hj
      have hne : i₂.1 ≠ j.1 := fun h ↦ hj (Fin.ext h.symm)
      simp [genWitnessSensitivityMatrix, hi₁, hi₂, hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  · simp only [hi₁, hi₂, ↓reduceIte]
    have hterm : ∀ j : Fin r,
        genWitnessSensitivityMatrix r i₁ j * genWitnessSensitivityMatrix r i₂ j =
          ((r : ℝ))⁻¹ := by
      intro j
      simp only [genWitnessSensitivityMatrix, hi₁, hi₂, ↓reduceIte, ← sq, div_pow, one_pow,
        Real.sq_sqrt hr_pos.le]
      rw [one_div]
    simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact mul_inv_cancel₀ hr_pos.ne'

private lemma genWitnessHessian_diag {r : ℕ} (hr : 1 ≤ r) (i : Fin (r + 1)) :
    discreteGaussNewtonHessian (genWitnessSensitivityMatrix r) i i = 1 := by
  rw [genWitnessHessian_apply hr]
  by_cases hi : i.1 < r <;> simp [hi]

private lemma genWitnessHessian_opNorm_le_two {r : ℕ} (hr : 1 ≤ r) :
    ‖(discreteGaussNewtonHessian
      (genWitnessSensitivityMatrix r)).toEuclideanLin.toContinuousLinearMap‖ ≤ 2 := by
  have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr (by omega)
  refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun x ↦ ?_
  rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), EuclideanSpace.norm_sq_eq, mul_pow,
    EuclideanSpace.norm_sq_eq]
  change ∑ i : Fin (r + 1),
      ‖((discreteGaussNewtonHessian (genWitnessSensitivityMatrix r)).toEuclideanLin x).ofLp i‖ ^ 2 ≤
    2 ^ 2 * ∑ i : Fin (r + 1), ‖x.ofLp i‖ ^ 2
  simp only [Real.norm_eq_abs, sq_abs, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
  let i₀ : Fin (r + 1) := ⟨r, Nat.lt_succ_self r⟩
  have hlt_of_ne : ∀ {i : Fin (r + 1)}, i ≠ i₀ → i.1 < r := by
    intro i hne
    have hval : i.1 ≠ r := fun h ↦ hne (Fin.ext h)
    exact Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp i.2) hval
  have hsplit_lhs :
      (∑ i : Fin (r + 1), (∑ j : Fin (r + 1),
        discreteGaussNewtonHessian (genWitnessSensitivityMatrix r) i j * x.ofLp j) ^ 2) =
      (∑ j : Fin (r + 1),
        discreteGaussNewtonHessian (genWitnessSensitivityMatrix r) i₀ j * x.ofLp j) ^ 2 +
        ∑ i ∈ Finset.univ.erase i₀,
          (∑ j : Fin (r + 1),
            discreteGaussNewtonHessian (genWitnessSensitivityMatrix r) i j * x.ofLp j) ^ 2 :=
    (Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀)).symm
  have hsplit_rhs :
      (∑ i : Fin (r + 1), x.ofLp i ^ 2) =
      x.ofLp i₀ ^ 2 + ∑ i ∈ Finset.univ.erase i₀, x.ofLp i ^ 2 :=
    (Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀)).symm
  have hrow_i₀ :
      (∑ j : Fin (r + 1),
        discreteGaussNewtonHessian (genWitnessSensitivityMatrix r) i₀ j * x.ofLp j) =
      x.ofLp i₀ + ∑ i ∈ Finset.univ.erase i₀, (1 / Real.sqrt (r : ℝ)) * x.ofLp i := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀)]
    congr 1
    · rw [genWitnessHessian_diag hr, one_mul]
    · refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hilt : i.1 < r := hlt_of_ne (Finset.mem_erase.mp hi).1
      rw [genWitnessHessian_apply hr]
      simp [i₀, hilt]
  have hrow_other : ∀ i ∈ Finset.univ.erase i₀,
      (∑ j : Fin (r + 1),
        discreteGaussNewtonHessian (genWitnessSensitivityMatrix r) i j * x.ofLp j) =
      x.ofLp i + (1 / Real.sqrt (r : ℝ)) * x.ofLp i₀ := by
    intro i hi
    have hilt : i.1 < r := hlt_of_ne (Finset.mem_erase.mp hi).1
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀), add_comm]
    congr 1
    · rw [Finset.sum_eq_single i]
      · rw [genWitnessHessian_diag hr, one_mul]
      · intro j hj hji
        have hjlt : j.1 < r := hlt_of_ne (Finset.mem_erase.mp hj).1
        rw [genWitnessHessian_apply hr]
        simp [hilt, hjlt, hji.symm]
      · intro hni; exact absurd hi hni
    · rw [genWitnessHessian_apply hr]
      simp [i₀, hilt]
  have hcs := Real.sum_mul_le_sqrt_mul_sqrt (Finset.univ.erase i₀)
    (fun _ : Fin (r + 1) ↦ (1 / Real.sqrt (r : ℝ))) (fun i ↦ |x.ofLp i|)
  have hcard_erase : ((Finset.univ.erase i₀ : Finset (Fin (r + 1))).card : ℝ) = (r : ℝ) := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_univ, Fintype.card_fin,
      Nat.add_sub_cancel]
  have hconst_sum :
      (∑ _i ∈ Finset.univ.erase i₀, (1 / Real.sqrt (r : ℝ)) ^ 2) = 1 := by
    rw [Finset.sum_const, nsmul_eq_mul, hcard_erase, div_pow, one_pow,
      Real.sq_sqrt hr_pos.le]
    exact mul_one_div_cancel hr_pos.ne'
  have hsq_i₀ :
      (∑ j : Fin (r + 1),
        discreteGaussNewtonHessian (genWitnessSensitivityMatrix r) i₀ j * x.ofLp j) ^ 2 ≤
      2 * x.ofLp i₀ ^ 2 + 2 * ∑ i ∈ Finset.univ.erase i₀, x.ofLp i ^ 2 := by
    rw [hrow_i₀]
    have habs_sum :
        |∑ i ∈ Finset.univ.erase i₀, (1 / Real.sqrt (r : ℝ)) * x.ofLp i| ≤
          Real.sqrt (∑ i ∈ Finset.univ.erase i₀, x.ofLp i ^ 2) := by
      calc |∑ i ∈ Finset.univ.erase i₀, (1 / Real.sqrt (r : ℝ)) * x.ofLp i|
          ≤ ∑ i ∈ Finset.univ.erase i₀, |(1 / Real.sqrt (r : ℝ)) * x.ofLp i| :=
            Finset.abs_sum_le_sum_abs _ _
        _ = ∑ i ∈ Finset.univ.erase i₀, (1 / Real.sqrt (r : ℝ)) * |x.ofLp i| := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [abs_mul, abs_of_nonneg (by positivity)]
        _ ≤ Real.sqrt (∑ _i ∈ Finset.univ.erase i₀, (1 / Real.sqrt (r : ℝ)) ^ 2) *
              Real.sqrt (∑ i ∈ Finset.univ.erase i₀, |x.ofLp i| ^ 2) := hcs
        _ = Real.sqrt (∑ i ∈ Finset.univ.erase i₀, x.ofLp i ^ 2) := by
            simp_rw [sq_abs]
            rw [hconst_sum, Real.sqrt_one, one_mul]
    have hsum_sq :
        (∑ i ∈ Finset.univ.erase i₀, (1 / Real.sqrt (r : ℝ)) * x.ofLp i) ^ 2 ≤
          ∑ i ∈ Finset.univ.erase i₀, x.ofLp i ^ 2 := by
      have h1 := pow_le_pow_left₀ (abs_nonneg _) habs_sum 2
      rw [sq_abs, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)] at h1
      exact h1
    nlinarith
      [sq_nonneg (x.ofLp i₀ - ∑ i ∈ Finset.univ.erase i₀, (1 / Real.sqrt (r : ℝ)) * x.ofLp i)]
  have hsq_other :
      (∑ i ∈ Finset.univ.erase i₀,
        (∑ j : Fin (r + 1),
          discreteGaussNewtonHessian (genWitnessSensitivityMatrix r) i j * x.ofLp j) ^ 2) ≤
      2 * ∑ i ∈ Finset.univ.erase i₀, x.ofLp i ^ 2 + 2 * x.ofLp i₀ ^ 2 := by
    calc (∑ i ∈ Finset.univ.erase i₀,
            (∑ j : Fin (r + 1),
              discreteGaussNewtonHessian (genWitnessSensitivityMatrix r) i j * x.ofLp j) ^ 2)
        = ∑ i ∈ Finset.univ.erase i₀, (x.ofLp i + (1 / Real.sqrt (r : ℝ)) * x.ofLp i₀) ^ 2 := by
            refine Finset.sum_congr rfl fun i hi ↦ ?_
            rw [hrow_other i hi]
      _ ≤ ∑ i ∈ Finset.univ.erase i₀,
            (2 * x.ofLp i ^ 2 + 2 * ((1 / Real.sqrt (r : ℝ)) * x.ofLp i₀) ^ 2) := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            nlinarith [sq_nonneg (x.ofLp i - (1 / Real.sqrt (r : ℝ)) * x.ofLp i₀)]
      _ = 2 * ∑ i ∈ Finset.univ.erase i₀, x.ofLp i ^ 2 +
            (∑ _i ∈ Finset.univ.erase i₀, (1 / Real.sqrt (r : ℝ)) ^ 2) * (2 * x.ofLp i₀ ^ 2) := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul,
              Finset.sum_const, nsmul_eq_mul]
            ring
      _ = 2 * ∑ i ∈ Finset.univ.erase i₀, x.ofLp i ^ 2 + 2 * x.ofLp i₀ ^ 2 := by
            rw [hconst_sum, one_mul]
  rw [hsplit_lhs, hsplit_rhs]
  linarith

/-- Sensitivity Jacobian `\Phi \in \mathbb{R}^{20002 \times 20001}` instantiating
`genWitnessSensitivityMatrix 20001`. -/
noncomputable def witnessSensitivityMatrix : Matrix (Fin 20002) (Fin 20001) ℝ :=
  genWitnessSensitivityMatrix 20001

/-- **Joint intended-domain witness for Theorem 2**:
for `N = 20002`, `r = 20001`, and `m = 3`, the discrete Gauss-Newton Hessian
`\mathbf{H}^N = \Phi^N \Phi^{N\top}` of `witnessSensitivityMatrix` is positive semidefinite,
rank-deficient (`\mathrm{rank}(\mathbf{H}^N) \le 20001 < 20002`, non-invertible), has strictly
positive off-diagonal coherence (`\mu > 0`), and jointly satisfies `isAdmissibleSampleSizeSharp`,
so Theorem 2 certifies well-conditioning of `\mathbf{H}^N_s` with probability at least
`1 - 1 / 20001`. -/
theorem intended_domain_gaussNewtonHessian_witness :
    let H := discreteGaussNewtonHessian witnessSensitivityMatrix;
    H.PosSemidef ∧
    H.rank ≤ 20001 ∧
    ¬ IsUnit H ∧
    0 < coherenceParam H ∧
    isAdmissibleSampleSizeSharp H 20001 3 ∧
    1 - 1 / (20001 : ℝ) ≤
      (uniformInjSampleMeasure 3 20002).real
        {ω : {ω : Fin 3 → Fin 20002 // Function.Injective ω} |
          IsUnit (subsampledHessian H ω.1) ∧
            TauCeti.conditionNumber (subsampledHessian H ω.1).toEuclideanLin.toContinuousLinearMap ≤
              (diagUpperParam H + distortionSharp H 20001 3) /
                (diagLowerParam H - distortionSharp H 20001 3)} := by
  intro H
  have hH_psd : H.PosSemidef := by
    dsimp only [H]
    exact discreteGaussNewtonHessian_posSemidef witnessSensitivityMatrix
  have hH_rank : H.rank ≤ 20001 := by
    dsimp only [H]
    exact discreteGaussNewtonHessian_rank_le witnessSensitivityMatrix
  have hH_not_unit : ¬ IsUnit H := by
    dsimp only [H]
    exact discreteGaussNewtonHessian_not_isUnit_of_lt witnessSensitivityMatrix (by omega)
  have hdiag_pos : ∀ i : Fin 20002, 0 < H i i := fun i ↦ by
    dsimp only [H, witnessSensitivityMatrix]
    rw [genWitnessHessian_diag (by omega)]
    exact zero_lt_one
  have hF_pos : 0 < frobeniusNorm H := frobeniusNorm_pos_of_diag_pos hdiag_pos
  have htr_eq : H.trace = 20002 := by
    have hdiag_one : ∀ i : Fin 20002, H i i = 1 := fun i ↦ by
      dsimp only [H, witnessSensitivityMatrix]
      exact genWitnessHessian_diag (r := 20001) (by omega) i
    simp only [Matrix.trace, Matrix.diag_apply, hdiag_one, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_one]
    norm_num
  have hℓ_eq : diagLowerParam H = 1 := by
    rw [diagLowerParam_def]
    have hinf : Finset.univ.inf' Finset.univ_nonempty (fun i : Fin 20002 ↦ H i i) = 1 := by
      refine le_antisymm ?_ ?_
      · exact (Finset.inf'_le (fun i : Fin 20002 ↦ H i i) (Finset.mem_univ 0)).trans
          (by dsimp only [H, witnessSensitivityMatrix]
              exact (genWitnessHessian_diag (r := 20001) (by omega) 0).le)
      · rw [Finset.le_inf'_iff]
        intro i _
        dsimp only [H, witnessSensitivityMatrix]
        exact (genWitnessHessian_diag (r := 20001) (by omega) i).ge
    rw [htr_eq, hinf]
    norm_num
  have hinv_sqrt_le : 1 / Real.sqrt ((20001 : ℕ) : ℝ) ≤ 1 := by
    rw [one_div]
    exact inv_le_one_of_one_le₀ (Real.one_le_sqrt.mpr (by norm_num))
  have hmu_pos : 0 < coherenceParam H := by
    rw [coherenceParam_def]
    have hne_0 : (⟨0, by decide⟩ : Fin 20002) ≠ ⟨20001, by decide⟩ :=
      Fin.ne_of_val_ne (by norm_num)
    have hval : |H ⟨0, by decide⟩ ⟨20001, by decide⟩| = 1 / Real.sqrt 20001 := by
      dsimp only [H, witnessSensitivityMatrix]
      rw [genWitnessHessian_apply (by omega)]
      simp
    have hbdd : BddAbove {r : ℝ | ∃ i₁ i₂ : Fin 20002, i₁ ≠ i₂ ∧ |H i₁ i₂| = r} := by
      refine ⟨1, ?_⟩
      rintro _ ⟨i₁, i₂, hij, rfl⟩
      dsimp only [H, witnessSensitivityMatrix]
      rw [genWitnessHessian_apply (by omega)]
      by_cases h1 : i₁.1 < 20001 <;> by_cases h2 : i₂.1 < 20001
      · simp [h1, h2, hij]
      · simp only [h1, h2, ↓reduceIte,
          abs_of_pos (by positivity : (0 : ℝ) < 1 / Real.sqrt ((20001 : ℕ) : ℝ))]
        exact hinv_sqrt_le
      · simp only [h1, h2, ↓reduceIte,
          abs_of_pos (by positivity : (0 : ℝ) < 1 / Real.sqrt ((20001 : ℕ) : ℝ))]
        exact hinv_sqrt_le
      · exfalso
        apply hij
        have h1' : i₁.1 = 20001 := Nat.eq_of_le_of_lt_succ (Nat.not_lt.mp h1) i₁.2
        have h2' : i₂.1 = 20001 := Nat.eq_of_le_of_lt_succ (Nat.not_lt.mp h2) i₂.2
        exact Fin.ext (h1'.trans h2'.symm)
    have hsup_pos : 0 < sSup {r : ℝ | ∃ i₁ i₂ : Fin 20002, i₁ ≠ i₂ ∧ |H i₁ i₂| = r} :=
      lt_of_lt_of_le (by positivity : (0 : ℝ) < 1 / Real.sqrt 20001)
        (le_csSup hbdd ⟨⟨0, by decide⟩, ⟨20001, by decide⟩, hne_0, hval⟩)
    positivity
  have hmuF_sq : coherenceParam H ^ 2 * frobeniusNorm H ^ 2 ≤ (20002 : ℝ) ^ 2 / 20001 := by
    have hsup_le : sSup {r : ℝ | ∃ i₁ i₂ : Fin 20002, i₁ ≠ i₂ ∧ |H i₁ i₂| = r} ≤
        1 / Real.sqrt ((20001 : ℕ) : ℝ) := by
      refine csSup_le ⟨|H ⟨0, by decide⟩ ⟨20001, by decide⟩|, ⟨0, by decide⟩, ⟨20001, by decide⟩,
        Fin.ne_of_val_ne (by norm_num), rfl⟩ ?_
      rintro _ ⟨i₁, i₂, hij, rfl⟩
      dsimp only [H, witnessSensitivityMatrix]
      rw [genWitnessHessian_apply (by omega)]
      by_cases h1 : i₁.1 < 20001 <;> by_cases h2 : i₂.1 < 20001
      · simp [h1, h2, hij]
      · simp only [h1, h2, ↓reduceIte,
          abs_of_pos (by positivity : (0 : ℝ) < 1 / Real.sqrt ((20001 : ℕ) : ℝ)), le_refl]
      · simp only [h1, h2, ↓reduceIte,
          abs_of_pos (by positivity : (0 : ℝ) < 1 / Real.sqrt ((20001 : ℕ) : ℝ)), le_refl]
      · exfalso
        apply hij
        have h1' : i₁.1 = 20001 := Nat.eq_of_le_of_lt_succ (Nat.not_lt.mp h1) i₁.2
        have h2' : i₂.1 = 20001 := Nat.eq_of_le_of_lt_succ (Nat.not_lt.mp h2) i₂.2
        exact Fin.ext (h1'.trans h2'.symm)
    have hmu_le : coherenceParam H ≤ (20002 : ℝ) / frobeniusNorm H * (1 / Real.sqrt 20001) := by
      rw [coherenceParam_def]
      exact mul_le_mul_of_nonneg_left (by simpa using hsup_le) (by positivity)
    have hsq := pow_le_pow_left₀ (coherenceParam_nonneg (by omega) H) hmu_le 2
    calc coherenceParam H ^ 2 * frobeniusNorm H ^ 2
        ≤ ((20002 : ℝ) / frobeniusNorm H * (1 / Real.sqrt 20001)) ^ 2 * frobeniusNorm H ^ 2 :=
          mul_le_mul_of_nonneg_right hsq (sq_nonneg _)
      _ = (20002 : ℝ) ^ 2 / 20001 := by
          rw [mul_pow, div_pow, div_pow, one_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 20001)]
          field_simp [hF_pos.ne']
  have hexp_half_le : Real.exp (1 / 2 : ℝ) ≤ 2 := by
    have h1 : (-1 / 2 : ℝ) + 1 ≤ Real.exp (-1 / 2 : ℝ) := Real.add_one_le_exp _
    rw [show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by ring, Real.exp_neg] at h1
    have h2 : (1 / 2 : ℝ) ≤ (Real.exp (1 / 2 : ℝ))⁻¹ := by linarith
    simpa using inv_anti₀ (by norm_num : (0 : ℝ) < 1 / 2) h2
  have hexp_quarter_le : Real.exp (1 / 4 : ℝ) ≤ 2 := by
    have h1 : (-1 / 4 : ℝ) + 1 ≤ Real.exp (-1 / 4 : ℝ) := Real.add_one_le_exp _
    rw [show (-1 / 4 : ℝ) = -(1 / 4 : ℝ) by ring, Real.exp_neg] at h1
    have h2 : (3 / 4 : ℝ) ≤ (Real.exp (1 / 4 : ℝ))⁻¹ := by linarith
    have h3 := inv_anti₀ (by norm_num : (0 : ℝ) < 3 / 4) h2
    simp only [inv_inv] at h3
    linarith
  have hop_pos : 0 < ‖H.toEuclideanLin.toContinuousLinearMap‖ := opNorm_pos_of_diag_pos hdiag_pos
  have hop_le : ‖H.toEuclideanLin.toContinuousLinearMap‖ ≤ 2 := by
    dsimp only [H, witnessSensitivityMatrix]
    exact genWitnessHessian_opNorm_le_two (by omega)
  have hadm : isAdmissibleSampleSizeSharp H 20001 3 := by
    rw [isAdmissibleSampleSizeSharp_iff]
    refine ⟨by omega, by omega, by omega, by omega, ⟨10001, by omega⟩, hdiag_pos, ?_, ?_⟩
    · rw [hℓ_eq, htr_eq]
      have hdiv_ge : (10000 : ℝ) ≤ 20002 / ‖H.toEuclideanLin.toContinuousLinearMap‖ - 1 := by
        have h1 : (20002 : ℝ) / 2 ≤ 20002 / ‖H.toEuclideanLin.toContinuousLinearMap‖ :=
          div_le_div_of_nonneg_left (by norm_num) hop_pos hop_le
        linarith
      have hden_pos : 0 < 146 * Real.exp (1 / 4 : ℝ) := by positivity
      rw [Nat.cast_ofNat, one_div, inv_mul_eq_div, le_div_iff₀ hden_pos]
      nlinarith
    · rw [hℓ_eq, htr_eq, one_pow]
      have hlog_pos : 0 < Real.log (20001 : ℝ) := Real.log_pos (by norm_num)
      have hexp1_ge : (5 / 2 : ℝ) ≤ Real.exp 1 := by
        have hsum := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 1) 3
        norm_num [Finset.sum_range_succ, Nat.factorial] at hsum
        linarith
      have hlog_le : Real.log (20001 : ℝ) ≤ 11 := by
        have hle : (20001 : ℝ) ≤ Real.exp (11 : ℝ) := by
          have hp : ((5 / 2 : ℝ)) ^ 11 ≤ (Real.exp 1) ^ 11 :=
            pow_le_pow_left₀ (by norm_num) hexp1_ge 11
          rw [← Real.exp_nat_mul] at hp
          norm_num at hp
          linarith
        exact (Real.log_le_log (by norm_num) hle).trans (by rw [Real.log_exp])
      have hden_pos :
          0 < 297 * Real.exp (1 / 2 : ℝ) * coherenceParam H ^ 2 * Real.log ((20001 : ℕ) : ℝ) := by
        norm_num
        positivity
      rw [Nat.cast_ofNat, one_div, inv_mul_eq_div, le_div_iff₀ hden_pos,
        le_div_iff₀ (sq_pos_of_pos hF_pos)]
      norm_num
      have hprod_le :
          297 * Real.exp (1 / 2 : ℝ) * (coherenceParam H ^ 2 * frobeniusNorm H ^ 2) *
            Real.log (20001 : ℝ) ≤ 297 * 2 * ((20002 : ℝ) ^ 2 / 20001) * 11 := by
        have h1 : 297 * Real.exp (1 / 2 : ℝ) ≤ 297 * 2 := by linarith
        have h2 : 0 ≤ 297 * Real.exp (1 / 2 : ℝ) := by positivity
        have h3 : 0 ≤ coherenceParam H ^ 2 * frobeniusNorm H ^ 2 := by positivity
        exact mul_le_mul (mul_le_mul h1 hmuF_sq h3 (by positivity)) hlog_le hlog_pos.le
          (by positivity)
      have hnum : 3 * (297 * 2 * ((20002 : ℝ) ^ 2 / 20001) * 11) ≤ 400080004 := by norm_num
      have hassoc :
          (3 : ℝ) * (297 * Real.exp (1 / 2 : ℝ) * coherenceParam H ^ 2 * Real.log (20001 : ℝ)) *
            frobeniusNorm H ^ 2 =
          3 * (297 * Real.exp (1 / 2 : ℝ) * (coherenceParam H ^ 2 * frobeniusNorm H ^ 2) *
            Real.log (20001 : ℝ)) := by ring
      linarith
  exact ⟨hH_psd, hH_rank, hH_not_unit, hmu_pos, hadm,
    well_conditioned_subsampledHessian_prob_ge hH_psd hH_rank hadm⟩

end IntendedDomainWitness

section ErrataCounterexamples

/-- **Erratum 1a (`3-results.tex`, Equations `(5)` & `(18)` `\label{eqn: M_s}`)**:
for `\mathbf{H}^N = I_4` (`N = 4`) and constant index draw `\omega = (0, 0, 0) : \mathrm{Fin}\,3
\to \mathrm{Fin}\,4` (sampling with replacement),
`\mathbf{M}^N_s(\omega) = \mathbf{H}^N_s(\omega) - \mathrm{diag}(\mathbf{H}^N_s(\omega))` has
`(0, 1)` entry `1`, whereas `\mathbf{S}^N(\omega) \mathbf{M}^N \mathbf{S}^N(\omega)^\top = 0`. -/
theorem erratum_withReplacement_offDiag_identity_ne :
    let H : Matrix (Fin 4) (Fin 4) ℝ := 1;
    let ω : Fin 3 → Fin 4 := fun _ ↦ 0;
    subsampledOffDiagGram H ω 0 1 ≠
      (Matrix.coordSelector ω * offDiagGramMatrix H * (Matrix.coordSelector ω)ᵀ) 0 1 := by
  intro H ω
  rw [subsampledOffDiagGram_def, Matrix.sub_apply, Matrix.diagonal_apply_ne _ (by decide),
    sub_zero, subsampledHessian_apply, Matrix.coordSelector_mul_mul_transpose_apply,
    offDiagGramMatrix_diag]
  simp [H, ω]

/-- Rank-1 indicator vector `v \in \mathbb{R}^{N \times 1}` supported on `{0, 1}` used to build
`erratumPerturbedIdentity`. -/
noncomputable def genErratumPerturbVec (N : ℕ) : Matrix (Fin N) (Fin 1) ℝ :=
  fun i _ ↦ if i.1 < 2 then 1 else 0

/-- Positive semidefinite perturbed identity matrix
`\mathbf{H}^N = \frac{9999}{10000} I_N + \frac{1}{10000} v v^\top` on `Fin N`. -/
noncomputable def genErratumPerturbedIdentity (N : ℕ) : Matrix (Fin N) (Fin N) ℝ :=
  ((9999 / 10000 : ℝ) • (1 : Matrix (Fin N) (Fin N) ℝ)) +
    ((1 / 10000 : ℝ) • (genErratumPerturbVec N * (genErratumPerturbVec N)ᵀ))

private lemma genErratumPerturbedIdentity_apply {N : ℕ} (i j : Fin N) :
    genErratumPerturbedIdentity N i j =
      (if i = j then (9999 / 10000 : ℝ) else 0) +
        (if i.1 < 2 ∧ j.1 < 2 then (1 / 10000 : ℝ) else 0) := by
  simp only [genErratumPerturbedIdentity, genErratumPerturbVec, Matrix.add_apply,
    Matrix.smul_apply, Matrix.one_apply, Matrix.mul_apply, Matrix.transpose_apply, smul_eq_mul,
    Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
  by_cases hij : i = j <;> by_cases hi : i.1 < 2 <;> by_cases hj : j.1 < 2 <;>
    simp [hij, hi, hj]

private lemma genErratumPerturbedIdentity_opNorm_le_two {N : ℕ} (hN : 2 ≤ N) :
    ‖(genErratumPerturbedIdentity N).toEuclideanLin.toContinuousLinearMap‖ ≤ 2 := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun x ↦ ?_
  rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), EuclideanSpace.norm_sq_eq, mul_pow,
    EuclideanSpace.norm_sq_eq]
  change ∑ i : Fin N,
      ‖((genErratumPerturbedIdentity N).toEuclideanLin x).ofLp i‖ ^ 2 ≤
    2 ^ 2 * ∑ i : Fin N, ‖x.ofLp i‖ ^ 2
  simp only [Real.norm_eq_abs, sq_abs, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
  let i₀ : Fin N := ⟨0, by omega⟩
  let i₁ : Fin N := ⟨1, by omega⟩
  have hi₀₁ : i₀ ≠ i₁ := Fin.ne_of_val_ne (by norm_num)
  have hrow : ∀ i : Fin N,
      (∑ j : Fin N, genErratumPerturbedIdentity N i j * x.ofLp j) ^ 2 ≤ 2 * x.ofLp i ^ 2 +
        (if i = i₀ then x.ofLp i₁ ^ 2 else if i = i₁ then x.ofLp i₀ ^ 2 else 0) := by
    intro i
    by_cases h0 : i = i₀
    · subst h0
      have hsum : (∑ j : Fin N, genErratumPerturbedIdentity N i₀ j * x.ofLp j) =
          x.ofLp i₀ + (1 / 10000 : ℝ) * x.ofLp i₁ := by
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀)]
        congr 1
        · rw [genErratumPerturbedIdentity_apply]; simp [i₀]; ring
        · rw [Finset.sum_eq_single i₁]
          · rw [genErratumPerturbedIdentity_apply]; simp [i₀, i₁]
          · intro j hj hj1
            have hj0 : j ≠ i₀ := (Finset.mem_erase.mp hj).1
            have hj_ge2 : ¬ j.1 < 2 := by
              have h1 : j.1 ≠ 0 := fun h ↦ hj0 (Fin.ext h)
              have h2 : j.1 ≠ 1 := fun h ↦ hj1 (Fin.ext h)
              omega
            rw [genErratumPerturbedIdentity_apply]
            simp [hj0.symm, hj_ge2]
          · intro h1; exact absurd (Finset.mem_erase.mpr ⟨hi₀₁.symm, Finset.mem_univ _⟩) h1
      rw [hsum]
      simp only [↓reduceIte]
      nlinarith [sq_nonneg (x.ofLp i₀ - (1 / 10000 : ℝ) * x.ofLp i₁), sq_nonneg (x.ofLp i₁)]
    · by_cases h1 : i = i₁
      · subst h1
        have hsum : (∑ j : Fin N, genErratumPerturbedIdentity N i₁ j * x.ofLp j) =
            x.ofLp i₁ + (1 / 10000 : ℝ) * x.ofLp i₀ := by
          rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₁)]
          congr 1
          · rw [genErratumPerturbedIdentity_apply]; simp [i₁]; ring
          · rw [Finset.sum_eq_single i₀]
            · rw [genErratumPerturbedIdentity_apply]; simp [i₀, i₁]
            · intro j hj hj0
              have hj1 : j ≠ i₁ := (Finset.mem_erase.mp hj).1
              have hj_ge2 : ¬ j.1 < 2 := by
                have ha : j.1 ≠ 0 := fun h ↦ hj0 (Fin.ext h)
                have hb : j.1 ≠ 1 := fun h ↦ hj1 (Fin.ext h)
                omega
              rw [genErratumPerturbedIdentity_apply]
              simp [hj1.symm, hj_ge2]
            · intro h0'; exact absurd (Finset.mem_erase.mpr ⟨hi₀₁, Finset.mem_univ _⟩) h0'
        rw [hsum]
        simp only [h0, ↓reduceIte]
        nlinarith [sq_nonneg (x.ofLp i₁ - (1 / 10000 : ℝ) * x.ofLp i₀), sq_nonneg (x.ofLp i₀)]
      · have hi_ge2 : ¬ i.1 < 2 := by
          have ha : i.1 ≠ 0 := fun h ↦ h0 (Fin.ext h)
          have hb : i.1 ≠ 1 := fun h ↦ h1 (Fin.ext h)
          omega
        have hsum : (∑ j : Fin N, genErratumPerturbedIdentity N i j * x.ofLp j) =
            (9999 / 10000 : ℝ) * x.ofLp i := by
          rw [Finset.sum_eq_single i]
          · rw [genErratumPerturbedIdentity_apply]; simp [hi_ge2]
          · intro j _ hji
            rw [genErratumPerturbedIdentity_apply]; simp [hji.symm, hi_ge2]
          · intro hi; exact absurd (Finset.mem_univ _) hi
        rw [hsum]
        simp only [h0, h1, ↓reduceIte, add_zero]
        nlinarith [sq_nonneg (x.ofLp i)]
  have hsum_extra :
      (∑ i : Fin N,
        (if i = i₀ then x.ofLp i₁ ^ 2 else if i = i₁ then x.ofLp i₀ ^ 2 else 0)) =
      x.ofLp i₁ ^ 2 + x.ofLp i₀ ^ 2 := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀)]
    simp only [↓reduceIte]
    congr 1
    rw [Finset.sum_eq_single i₁]
    · simp [hi₀₁.symm]
    · intro j hj hj1
      have hj0 : j ≠ i₀ := (Finset.mem_erase.mp hj).1
      simp [hj0, hj1]
    · intro h1; exact absurd (Finset.mem_erase.mpr ⟨hi₀₁.symm, Finset.mem_univ _⟩) h1
  have h01_le : x.ofLp i₀ ^ 2 + x.ofLp i₁ ^ 2 ≤ ∑ i : Fin N, x.ofLp i ^ 2 := by
    have h1 := Finset.add_le_sum (f := fun i : Fin N ↦ x.ofLp i ^ 2)
      (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i₀) (Finset.mem_univ i₁) hi₀₁
    linarith
  calc ∑ i : Fin N, (∑ j : Fin N, genErratumPerturbedIdentity N i j * x.ofLp j) ^ 2
      ≤ ∑ i : Fin N, (2 * x.ofLp i ^ 2 +
          (if i = i₀ then x.ofLp i₁ ^ 2 else if i = i₁ then x.ofLp i₀ ^ 2 else 0)) :=
        Finset.sum_le_sum fun i _ ↦ hrow i
    _ = 2 * (∑ i : Fin N, x.ofLp i ^ 2) + (x.ofLp i₁ ^ 2 + x.ofLp i₀ ^ 2) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, hsum_extra]
    _ ≤ 2 ^ 2 * ∑ i : Fin N, x.ofLp i ^ 2 := by
        have htot_nn : 0 ≤ ∑ i : Fin N, x.ofLp i ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
        linarith

/-- Symmetric perturbed identity matrix `\mathbf{H}^{2000}` used in
`erratum_withReplacement_thm2_counterexample`. -/
noncomputable def erratumPerturbedIdentity : Matrix (Fin 2000) (Fin 2000) ℝ :=
  genErratumPerturbedIdentity 2000

/-- **Erratum 1b (`3-results.tex`, Theorem 2 `\label{thm: well-conditioned hess}` under
with-replacement sampling `uniformCoordSampleMeasure`)**: for `\mathbf{H}^N =
\mathrm{erratumPerturbedIdentity}` (`N = 2000, r = 2000, m = 3`), all hypotheses of Theorem 2
hold (`\mathbf{H}^N \succeq 0`, `\mu > 0`, and `m = 3` satisfies Equation `(14)`), yet under
uniform sampling with replacement (`uniformCoordSampleMeasure 3 2000`) only injective draws yield
invertible `\mathbf{H}^N_s`, so
`\mathbb{P}_{\mathrm{rep}}(\mathbf{H}^N_s \text{ invertible}) \le
\frac{2000 \cdot 1999 \cdot 1998}{2000^3} < 1 - \frac{1}{2000} = 1 - \frac{1}{r}`. -/
theorem erratum_withReplacement_thm2_counterexample :
    let H := erratumPerturbedIdentity;
    H.PosSemidef ∧
    H.rank ≤ 2000 ∧
    0 < coherenceParam H ∧
    isAdmissibleSampleSize H 2000 3 ∧
    (uniformCoordSampleMeasure 3 2000).real
      {ω : Fin 3 → Fin 2000 | IsUnit (subsampledHessian H ω)} < 1 - 1 / (2000 : ℝ) := by
  intro H
  have hH_psd : H.PosSemidef := by
    dsimp only [H, erratumPerturbedIdentity, genErratumPerturbedIdentity]
    exact (Matrix.PosSemidef.one.smul (by norm_num : (0 : ℝ) ≤ 9999 / 10000)).add
      ((Matrix.posSemidef_self_mul_conjTranspose (genErratumPerturbVec 2000)).smul
        (by norm_num : (0 : ℝ) ≤ 1 / 10000))
  have hH_rank : H.rank ≤ 2000 := Matrix.rank_le_height H
  have hdiag_ge : ∀ i : Fin 2000, (9999 / 10000 : ℝ) ≤ H i i := fun i ↦ by
    dsimp only [H, erratumPerturbedIdentity]
    rw [genErratumPerturbedIdentity_apply]
    simp only [↓reduceIte]
    split_ifs <;> norm_num
  have hdiag_le_one : ∀ i : Fin 2000, H i i ≤ 1 := fun i ↦ by
    dsimp only [H, erratumPerturbedIdentity]
    rw [genErratumPerturbedIdentity_apply]
    simp only [↓reduceIte]
    split_ifs <;> norm_num
  have hdiag : ∀ i : Fin 2000, 0 < H i i := fun i ↦
    lt_of_lt_of_le (by norm_num) (hdiag_ge i)
  have htr_le : H.trace ≤ 2000 := by
    calc H.trace = ∑ i : Fin 2000, H i i := rfl
      _ ≤ ∑ _i : Fin 2000, (1 : ℝ) := Finset.sum_le_sum fun i _ ↦ hdiag_le_one i
      _ = 2000 := by simp [Finset.sum_const, nsmul_eq_mul]
  have htr_pos : 0 < H.trace := Finset.sum_pos (fun i _ ↦ hdiag i) Finset.univ_nonempty
  have hF_pos : 0 < frobeniusNorm H := frobeniusNorm_pos_of_diag_pos hdiag
  have hℓ_ge : (9999 / 10000 : ℝ) ≤ diagLowerParam H := by
    rw [diagLowerParam_def]
    have hinf : (9999 / 10000 : ℝ) ≤
        Finset.univ.inf' Finset.univ_nonempty (fun i : Fin 2000 ↦ H i i) := by
      rw [Finset.le_inf'_iff]; intro i _; exact hdiag_ge i
    calc (9999 / 10000 : ℝ) = 1 * (9999 / 10000) := by ring
      _ ≤ ((2000 : ℝ) / H.trace) *
            Finset.univ.inf' Finset.univ_nonempty (fun i : Fin 2000 ↦ H i i) := by
          gcongr
          rw [le_div_iff₀ htr_pos]
          linarith
  have h01 : (0 : Fin 2000) ≠ 1 := Fin.ne_of_val_ne (by norm_num)
  have hmu_pos : 0 < coherenceParam H := by
    rw [coherenceParam_def]
    have hbdd : BddAbove {r : ℝ | ∃ i₁ i₂ : Fin 2000, i₁ ≠ i₂ ∧ |H i₁ i₂| = r} := by
      refine ⟨1, ?_⟩
      rintro _ ⟨i₁, i₂, hij, rfl⟩
      dsimp only [H, erratumPerturbedIdentity]
      rw [genErratumPerturbedIdentity_apply]
      simp only [hij, ↓reduceIte, zero_add]
      split_ifs <;> norm_num
    have hval : |H 0 1| = 1 / 10000 := by
      dsimp only [H, erratumPerturbedIdentity]
      rw [genErratumPerturbedIdentity_apply]
      simp [h01]
    have hsup_pos : 0 < sSup {r : ℝ | ∃ i₁ i₂ : Fin 2000, i₁ ≠ i₂ ∧ |H i₁ i₂| = r} :=
      lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 10000)
        (le_csSup hbdd ⟨0, 1, h01, hval⟩)
    positivity
  have hmuF_sq : coherenceParam H ^ 2 * frobeniusNorm H ^ 2 ≤ (2000 : ℝ) ^ 2 / 10 ^ 8 := by
    have hsup_le : sSup {r : ℝ | ∃ i₁ i₂ : Fin 2000, i₁ ≠ i₂ ∧ |H i₁ i₂| = r} ≤ 1 / 10000 := by
      refine csSup_le ⟨|H 0 1|, 0, 1, h01, rfl⟩ ?_
      rintro _ ⟨i₁, i₂, hij, rfl⟩
      dsimp only [H, erratumPerturbedIdentity]
      rw [genErratumPerturbedIdentity_apply]
      simp only [hij, ↓reduceIte, zero_add]
      split_ifs <;> norm_num
    have hmu_le : coherenceParam H ≤ (2000 : ℝ) / frobeniusNorm H * (1 / 10000) := by
      rw [coherenceParam_def]
      exact mul_le_mul_of_nonneg_left hsup_le (by positivity)
    have hsq := pow_le_pow_left₀ (coherenceParam_nonneg (by omega) H) hmu_le 2
    calc coherenceParam H ^ 2 * frobeniusNorm H ^ 2
        ≤ ((2000 : ℝ) / frobeniusNorm H * (1 / 10000)) ^ 2 * frobeniusNorm H ^ 2 :=
          mul_le_mul_of_nonneg_right hsq (sq_nonneg _)
      _ = (2000 : ℝ) ^ 2 / 10 ^ 8 := by
          rw [mul_pow, div_pow, div_pow, one_pow]
          field_simp [hF_pos.ne']
          norm_num
  have hexp_half_le : Real.exp (1 / 2 : ℝ) ≤ 2 := by
    have h1 : (-1 / 2 : ℝ) + 1 ≤ Real.exp (-1 / 2 : ℝ) := Real.add_one_le_exp _
    rw [show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by ring, Real.exp_neg] at h1
    have h2 : (1 / 2 : ℝ) ≤ (Real.exp (1 / 2 : ℝ))⁻¹ := by linarith
    simpa using inv_anti₀ (by norm_num : (0 : ℝ) < 1 / 2) h2
  have hexp_quarter_le : Real.exp (1 / 4 : ℝ) ≤ 2 := by
    have h1 : (-1 / 4 : ℝ) + 1 ≤ Real.exp (-1 / 4 : ℝ) := Real.add_one_le_exp _
    rw [show (-1 / 4 : ℝ) = -(1 / 4 : ℝ) by ring, Real.exp_neg] at h1
    have h2 : (3 / 4 : ℝ) ≤ (Real.exp (1 / 4 : ℝ))⁻¹ := by linarith
    have h3 := inv_anti₀ (by norm_num : (0 : ℝ) < 3 / 4) h2
    simp only [inv_inv] at h3
    linarith
  have hop_pos : 0 < ‖H.toEuclideanLin.toContinuousLinearMap‖ := opNorm_pos_of_diag_pos hdiag
  have hop_le : ‖H.toEuclideanLin.toContinuousLinearMap‖ ≤ 2 := by
    dsimp only [H, erratumPerturbedIdentity]
    exact genErratumPerturbedIdentity_opNorm_le_two (by omega)
  have htr_ge : (1998 : ℝ) ≤ H.trace := by
    calc (1998 : ℝ) = ∑ _i : Fin 2000, (999 / 1000 : ℝ) := by
          simp [Finset.sum_const, nsmul_eq_mul]
          norm_num
      _ ≤ ∑ i : Fin 2000, H i i := Finset.sum_le_sum fun i _ ↦ by linarith [hdiag_ge i]
      _ = H.trace := rfl
  have hadm : isAdmissibleSampleSize H 2000 3 := by
    rw [isAdmissibleSampleSize_iff]
    refine ⟨by omega, by omega, by omega, by omega, ⟨1000, by omega⟩, hdiag, ?_, ?_⟩
    · have hdiv_ge : (998 : ℝ) ≤ H.trace / ‖H.toEuclideanLin.toContinuousLinearMap‖ - 1 := by
        have h1 : (1998 : ℝ) / 2 ≤ H.trace / ‖H.toEuclideanLin.toContinuousLinearMap‖ :=
          div_le_div₀ htr_pos.le htr_ge hop_pos hop_le
        linarith
      have hden : 0 < 146 * Real.exp (1 / 4 : ℝ) := by positivity
      rw [Nat.cast_ofNat, div_mul_eq_mul_div, le_div_iff₀ hden]
      nlinarith
    · have hlog_pos : 0 < Real.log (2000 : ℝ) := Real.log_pos (by norm_num)
      have hlog_le : Real.log (2000 : ℝ) ≤ 2000 :=
        (Real.log_le_sub_one_of_pos (by norm_num)).trans (by norm_num)
      have hden :
          0 < 149 * Real.exp (1 / 2 : ℝ) * coherenceParam H ^ 2 * Real.log ((2000 : ℕ) : ℝ) := by
        norm_num
        positivity
      rw [Nat.cast_ofNat, div_mul_eq_mul_div, le_div_iff₀ hden, ← mul_div_assoc,
        le_div_iff₀ (sq_pos_of_pos hF_pos)]
      norm_num
      have hprod_le :
          149 * Real.exp (1 / 2 : ℝ) * (coherenceParam H ^ 2 * frobeniusNorm H ^ 2) *
            Real.log (2000 : ℝ) ≤ 149 * 2 * ((2000 : ℝ) ^ 2 / 10 ^ 8) * 2000 := by
        have h1 : 149 * Real.exp (1 / 2 : ℝ) ≤ 149 * 2 := by linarith
        have h2 : 0 ≤ 149 * Real.exp (1 / 2 : ℝ) := by positivity
        have h3 : 0 ≤ coherenceParam H ^ 2 * frobeniusNorm H ^ 2 := by positivity
        exact mul_le_mul (mul_le_mul h1 hmuF_sq h3 (by positivity)) hlog_le hlog_pos.le
          (by positivity)
      have hℓ_sq : (9999 / 10000 : ℝ) ^ 2 ≤ diagLowerParam H ^ 2 :=
        pow_le_pow_left₀ (by norm_num) hℓ_ge 2
      have htr_sq : (1998 : ℝ) ^ 2 ≤ H.trace ^ 2 :=
        pow_le_pow_left₀ (by norm_num) htr_ge 2
      have hassoc :
          (3 : ℝ) * (149 * Real.exp (1 / 2 : ℝ) * coherenceParam H ^ 2 * Real.log (2000 : ℝ)) *
            frobeniusNorm H ^ 2 =
          3 * (149 * Real.exp (1 / 2 : ℝ) * (coherenceParam H ^ 2 * frobeniusNorm H ^ 2) *
            Real.log (2000 : ℝ)) := by ring
      nlinarith
  have hsub_inj :
      {ω : Fin 3 → Fin 2000 | IsUnit (subsampledHessian H ω)} ⊆
        {ω : Fin 3 → Fin 2000 | Function.Injective ω} := by
    intro ω hunit
    by_contra hnot_inj
    change ¬ Function.Injective ω at hnot_inj
    simp only [Function.Injective, not_forall] at hnot_inj
    obtain ⟨i, j, hij_eq, hij_ne⟩ := hnot_inj
    have hdet0 : (subsampledHessian H ω).det = 0 :=
      Matrix.det_zero_of_row_eq hij_ne (funext fun k ↦ by simp [subsampledHessian_apply, hij_eq])
    have hdet_unit : IsUnit (subsampledHessian H ω).det := (Matrix.isUnit_iff_isUnit_det _).mp hunit
    rw [hdet0] at hdet_unit
    exact not_isUnit_zero hdet_unit
  have hmeas_inj :
      (uniformCoordSampleMeasure 3 2000).real {ω : Fin 3 → Fin 2000 | Function.Injective ω} =
        ((Nat.descFactorial 2000 3 : ℕ) : ℝ) / (2000 : ℝ) ^ 3 := by
    have hind :
        (uniformCoordSampleMeasure 3 2000).real {ω : Fin 3 → Fin 2000 | Function.Injective ω} =
          ∫ ω, Set.indicator {ω : Fin 3 → Fin 2000 | Function.Injective ω} (fun _ ↦ (1 : ℝ)) ω
            ∂uniformCoordSampleMeasure 3 2000 := by
      rw [MeasureTheory.integral_indicator_const (1 : ℝ) MeasurableSet.of_discrete, smul_eq_mul,
        mul_one]
    rw [hind, integral_uniformCoordSampleMeasure]
    have hsum_card :
        (∑ ω : Fin 3 → Fin 2000,
          Set.indicator {ω : Fin 3 → Fin 2000 | Function.Injective ω} (fun _ ↦ (1 : ℝ)) ω) =
        (Fintype.card {ω : Fin 3 → Fin 2000 // Function.Injective ω} : ℝ) := by
      have hboole : ∀ ω : Fin 3 → Fin 2000,
          Set.indicator {ω : Fin 3 → Fin 2000 | Function.Injective ω} (fun _ ↦ (1 : ℝ)) ω =
            if Function.Injective ω then (1 : ℝ) else 0 := fun ω ↦ by
        simp [Set.indicator_apply]
      simp_rw [hboole]
      rw [Finset.sum_boole, Fintype.card_subtype]
    have hcard_inj : Fintype.card {ω : Fin 3 → Fin 2000 // Function.Injective ω} =
        Nat.descFactorial 2000 3 :=
      (Fintype.card_congr (Equiv.subtypeInjectiveEquivEmbedding (Fin 3) (Fin 2000))).trans
        (by simp [Fintype.card_embedding_eq])
    rw [hsum_card, hcard_inj, ← inv_pow]
    ring
  have hdesc_val : Nat.descFactorial 2000 3 = 2000 * 1999 * 1998 := by decide
  have hmeas_lt :
      (uniformCoordSampleMeasure 3 2000).real
        {ω : Fin 3 → Fin 2000 | IsUnit (subsampledHessian H ω)} < 1 - 1 / (2000 : ℝ) := by
    calc (uniformCoordSampleMeasure 3 2000).real
          {ω : Fin 3 → Fin 2000 | IsUnit (subsampledHessian H ω)}
        ≤ (uniformCoordSampleMeasure 3 2000).real {ω : Fin 3 → Fin 2000 | Function.Injective ω} :=
          measureReal_mono hsub_inj
      _ = ((Nat.descFactorial 2000 3 : ℕ) : ℝ) / (2000 : ℝ) ^ 3 := hmeas_inj
      _ < 1 - 1 / (2000 : ℝ) := by
          rw [hdesc_val]
          norm_num
  exact ⟨hH_psd, hH_rank, hmu_pos, hadm, hmeas_lt⟩

/-- **Erratum 2 (`3-results.tex`, Proof of Theorem 2, Equation `(22)` `\label{eqn: technical
prob tail}`)**: because `12 \sqrt{p/2} = 6\sqrt{2}\sqrt{p}` (not `6\sqrt{p}`), matching the
literal distortion constant `12` in Equation `(16)` requires `u = \sqrt{2 \log r}` rather than
`2 \sqrt{\log r}`, yielding tail bound `\exp(-u^2 / 4) = 1 / \sqrt{r} > 1 / r` for every
`r \ge 2`. -/
theorem erratum_sqrt2_factor_tail_exponent {r : ℕ} (hr : 2 ≤ r) :
    let u := Real.sqrt (2 * Real.log (r : ℝ));
    6 * Real.sqrt 2 * u = 12 * Real.sqrt (Real.log (r : ℝ)) ∧
    1 / (r : ℝ) < Real.exp (-(u ^ 2 / 4)) := by
  intro u
  have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr (by omega)
  have hr_gt1 : (1 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 1 < r)
  have hlog_nn : 0 ≤ Real.log (r : ℝ) := Real.log_nonneg hr_gt1.le
  refine ⟨?_, ?_⟩
  · dsimp [u]
    rw [Real.sqrt_mul (by norm_num)]
    calc 6 * Real.sqrt 2 * (Real.sqrt 2 * Real.sqrt (Real.log (r : ℝ)))
        = 6 * (Real.sqrt 2 ^ 2) * Real.sqrt (Real.log (r : ℝ)) := by ring
      _ = 12 * Real.sqrt (Real.log (r : ℝ)) := by
          rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
  · have hu_sq : -(u ^ 2 / 4) = -(Real.log (r : ℝ) * ((1 : ℝ) / 2)) := by
      dsimp [u]
      rw [Real.sq_sqrt (by positivity)]
      ring
    rw [hu_sq, Real.exp_neg, ← Real.rpow_def_of_pos hr_pos, ← Real.sqrt_eq_rpow, one_div]
    refine inv_strictAnti₀ (Real.sqrt_pos.mpr hr_pos) ?_
    calc Real.sqrt (r : ℝ) < Real.sqrt ((r : ℝ) ^ 2) :=
          Real.sqrt_lt_sqrt hr_pos.le (by nlinarith)
      _ = (r : ℝ) := Real.sqrt_sq hr_pos.le

/-- **Erratum 3 (`3-results.tex`, Remark 1 `\label{remark: use of parameters}`, Equation `(24)`)**:
Equation `(24)` divides by `\frac{\mathrm{Tr}(\mathbf{H}^N)}{N}` instead of multiplying. For
`\mathbf{H}^N = \frac{1}{4} I_2` (`\mathrm{Tr}(\mathbf{H}^N)/N = \frac{1}{4}`, `\ell = 1`) and
`\ell_0 = \frac{1}{16}`, the divided cut-off event
`\{\min_i (\mathbf{H}^N_s)_{i,i} < \ell_0 / (\mathrm{Tr}(\mathbf{H}^N)/N)\}` has probability `0`,
yet `\ell_0 = \frac{1}{16} < 1 = \ell`, contradicting `\ell_0 \ge \ell`. -/
theorem erratum_remark1_division_counterexample :
    let H : Matrix (Fin 2) (Fin 2) ℝ := (1 / 4 : ℝ) • 1;
    let ℓ₀ : ℝ := 1 / 16;
    diagLowerParam H = 1 ∧
    (uniformInjSampleMeasure 1 2).real
      {ω : {ω : Fin 1 → Fin 2 // Function.Injective ω} |
        Finset.univ.inf' Finset.univ_nonempty (fun i : Fin 1 ↦ subsampledHessian H ω.1 i i) <
          ℓ₀ / (H.trace / 2)} = 0 ∧
    ¬ (diagLowerParam H ≤ ℓ₀) := by
  intro H ℓ₀
  have htr : H.trace = 1 / 2 := by
    simp [H, Matrix.trace_smul]
    norm_num
  have hℓ : diagLowerParam H = 1 := by
    rw [diagLowerParam_def]
    have hinf : Finset.univ.inf' Finset.univ_nonempty (fun i : Fin 2 ↦ H i i) = 1 / 4 := by
      refine le_antisymm ?_ ?_
      · exact (Finset.inf'_le (fun i : Fin 2 ↦ H i i) (Finset.mem_univ 0)).trans (by simp [H])
      · rw [Finset.le_inf'_iff]; intro i _; simp [H]
    rw [htr, hinf]
    norm_num
  have hempty :
      {ω : {ω : Fin 1 → Fin 2 // Function.Injective ω} |
        Finset.univ.inf' Finset.univ_nonempty (fun i : Fin 1 ↦ subsampledHessian H ω.1 i i) <
          ℓ₀ / (H.trace / 2)} = ∅ := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt]
    rw [htr]
    have hdiag : subsampledHessian H ω.1 0 0 = 1 / 4 := by
      simp [subsampledHessian_apply, H]
    calc ℓ₀ / ((1 / 2 : ℝ) / 2) = 1 / 4 := by dsimp [ℓ₀]; norm_num
      _ = subsampledHessian H ω.1 0 0 := hdiag.symm
      _ ≤ Finset.univ.inf' Finset.univ_nonempty (fun i : Fin 1 ↦ subsampledHessian H ω.1 i i) := by
          rw [Finset.le_inf'_iff]
          intro i _
          fin_cases i
          exact le_rfl
  refine ⟨hℓ, ?_, ?_⟩
  · rw [hempty, measureReal_empty]
  · rw [hℓ]
    dsimp [ℓ₀]
    norm_num

end ErrataCounterexamples

end Papers.arxiv_2403_05935
