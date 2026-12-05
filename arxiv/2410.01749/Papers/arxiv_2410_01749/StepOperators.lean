module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Papers.arxiv_2410_01749.Spaces

import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut

/-!
# Martingale Difference Step Operators, Lipschitz Lifts, and Rademacher Witness (`arXiv:2410.01749`)

This module formalizes the conditional expectation, diffusive multiplication, and conditional
covariance step operators on adapted $L^2$ slices, the Lipschitz superposition (Nemytskii)
operator on `MeasureTheory.lpMeas`, and a concrete discrete Rademacher martingale difference
sequence witness for Section 2 of Zhipeng Niu, Qingxin Meng, Xun Li, and Maoning Tang,
*Fully Coupled Nonlinear FBS$\Delta$Es: Solvability and LQ Control Insights* (`arXiv:2410.01749`)
under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2410_01749.condExpStepL2`,
  `Papers.arxiv_2410_01749.mdsDiffusiveStepL2`,
  `Papers.arxiv_2410_01749.mdsCondCovStepL2`: conditional expectation, diffusive multiplication,
  and conditional covariance operators on adapted slices, with orthogonality, Pythagorean norm
  identity, and $L^2$ contraction bounds.
* `Papers.arxiv_2410_01749.liftLipschitzLpMeas`: Lipschitz superposition lift on
  `MeasureTheory.lpMeas`.
* `Papers.arxiv_2410_01749.rademacherSample`, `Papers.arxiv_2410_01749.rademacherMeasure`,
  `Papers.arxiv_2410_01749.rademacherFiltration`, `Papers.arxiv_2410_01749.rademacherNoise`,
  `Papers.arxiv_2410_01749.isMartingaleDiffSeq_rademacherNoise`: concrete Rademacher martingale
  difference sequence witness.

## Source correspondence

* Section 2: backward conditional expectation step
  $y'_{k+1} = \mathbb{E}[y_{k+1} \mid \mathcal{F}_{k-1}]$ (`condExpStepL2`), diffusive step
  $\sigma_k w_k$ (`mdsDiffusiveStepL2`), and conditional covariance step
  $z'_{k+1} = \mathbb{E}[y_{k+1} w_k \mid \mathcal{F}_{k-1}]$ (`mdsCondCovStepL2`), together
  with the $L^2$ contraction and orthogonality estimates used in Lemmas 2.2,
  2.3, and 3.2.

## Formalization Notes

None.
-/

public section

open MeasureTheory Filter ProbabilityTheory

open scoped ENNReal NNReal Topology InnerProductSpace BigOperators

namespace Papers.arxiv_2410_01749

/-! ### 1. Conditional Expectation, Diffusive Multiplication, and Conditional Covariance -/

section StepOperators

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {N : ℕ}

private lemma integrable_sq_norm_lp {P : Measure Ω} {H : Type*} [NormedAddCommGroup H]
    {f : MeasureTheory.Lp H 2 P} :
    Integrable (fun ω ↦ ‖(f : Ω → H) ω‖ ^ 2) P :=
  (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable f)).mp (Lp.memLp f)

section CondExpStep

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Conditional expectation step operator $y_{k+1} \mapsto y'_{k+1} =
\mathbb{E}[y_{k+1} \mid \mathcal{F}_{k-1}]$ from `SliceL2 ℱ P k.succ H` to
`SliceL2 ℱ P k.castSucc H`. -/
noncomputable def condExpStepL2 (ℱ : Filtration (Fin N) mΩ) (P : Measure Ω) (k : Fin N) :
    SliceL2 ℱ P k.succ H →L[ℝ] SliceL2 ℱ P k.castSucc H :=
  (MeasureTheory.condExpL2 H ℝ ((shiftedFiltration ℱ).le k.castSucc)).comp
    (lpMeas H ℝ (shiftedFiltration ℱ k.succ) 2 P).subtypeL

/-- Almost-everywhere conditional expectation characterization of `condExpStepL2`. -/
theorem coeFn_condExpStepL2 (ℱ : Filtration (Fin N) mΩ) (P : Measure Ω)
    [IsProbabilityMeasure P] (k : Fin N) (y : SliceL2 ℱ P k.succ H) :
    ((condExpStepL2 ℱ P k y : MeasureTheory.Lp H 2 P) : Ω → H) =ᵐ[P]
      P[((y : MeasureTheory.Lp H 2 P) : Ω → H) | shiftedFiltration ℱ k.castSucc] := by
  have hy := (Lp.memLp (y : MeasureTheory.Lp H 2 P)).condExpL2_ae_eq_condExp (𝕜 := ℝ)
    ((shiftedFiltration ℱ).le k.castSucc)
  simpa only [condExpStepL2, ContinuousLinearMap.comp_apply, Submodule.coe_subtypeL,
    Submodule.coe_subtype, Lp.toLp_coeFn] using hy

/-- Contraction property of `condExpStepL2`. -/
theorem norm_condExpStepL2_le (ℱ : Filtration (Fin N) mΩ) (P : Measure Ω)
    (k : Fin N) (y : SliceL2 ℱ P k.succ H) :
    ‖condExpStepL2 ℱ P k y‖ ≤ ‖y‖ :=
  norm_condExpL2_le ((shiftedFiltration ℱ).le k.castSucc) (y : MeasureTheory.Lp H 2 P)

/-- Adjoint relation between `castSliceL2` and `condExpStepL2`. -/
theorem inner_castSliceL2_left (ℱ : Filtration (Fin N) mΩ) (P : Measure Ω)
    (k : Fin N) (u : SliceL2 ℱ P k.castSucc H) (y : SliceL2 ℱ P k.succ H) :
    inner ℝ (castSliceL2 ℱ P k.castSucc_le_succ u) y = inner ℝ u (condExpStepL2 ℱ P k y) := by
  rw [Submodule.coe_inner, coe_castSliceL2, Submodule.coe_inner]
  dsimp only [condExpStepL2, ContinuousLinearMap.comp_apply, Submodule.coe_subtypeL,
    Submodule.coe_subtype]
  rw [← real_inner_comm (u : MeasureTheory.Lp H 2 P) (y : MeasureTheory.Lp H 2 P),
    ← real_inner_comm (u : MeasureTheory.Lp H 2 P) _,
    inner_condExpL2_eq_inner_fun ((shiftedFiltration ℱ).le k.castSucc)
      (y : MeasureTheory.Lp H 2 P) (u : MeasureTheory.Lp H 2 P)
      (lpMeas.aestronglyMeasurable u)]

end CondExpStep

section DiffusiveStep

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- A.e. strong measurability of `w k • u` with respect to `shiftedFiltration ℱ k.succ`. -/
theorem aestronglyMeasurable_mds_smul {ℱ : Filtration (Fin N) mΩ} {P : Measure Ω}
    {w : Fin N → Ω → ℝ} (hw : IsMartingaleDiffSeq ℱ P w) (k : Fin N)
    (u : SliceL2 ℱ P k.castSucc H) :
    AEStronglyMeasurable[shiftedFiltration ℱ k.succ]
      (fun ω ↦ w k ω • ((u : MeasureTheory.Lp H 2 P) : Ω → H) ω) P := by
  have hw_meas : StronglyMeasurable[shiftedFiltration ℱ k.succ] (w k) :=
    (shiftedFiltration_succ ℱ k).symm ▸ hw.stronglyMeasurable k
  have hu_meas : AEStronglyMeasurable[shiftedFiltration ℱ k.succ]
      ((u : MeasureTheory.Lp H 2 P) : Ω → H) P :=
    (lpMeas.aestronglyMeasurable u).mono ((shiftedFiltration ℱ).mono k.castSucc_le_succ)
  exact hw_meas.aestronglyMeasurable.smul hu_meas

private lemma mds_smul_lintegral_sq_eq {ℱ : Filtration (Fin N) mΩ} {P : Measure Ω}
    [IsProbabilityMeasure P] {w : Fin N → Ω → ℝ} (hw : IsMartingaleDiffSeq ℱ P w)
    (k : Fin N) (u : SliceL2 ℱ P k.castSucc H) :
    ∫⁻ ω, ENNReal.ofReal (‖w k ω • ((u : MeasureTheory.Lp H 2 P) : Ω → H) ω‖ ^ 2) ∂P =
      ∫⁻ ω, ENNReal.ofReal (‖((u : MeasureTheory.Lp H 2 P) : Ω → H) ω‖ ^ 2) ∂P := by
  classical
  have hu_ae := lpMeas.aestronglyMeasurable u
  let u' : Ω → H := hu_ae.mk ((u : MeasureTheory.Lp H 2 P) : Ω → H)
  have hu'_meas : StronglyMeasurable[shiftedFiltration ℱ k.castSucc] u' :=
    hu_ae.stronglyMeasurable_mk
  let t : ℕ → Set Ω := fun M ↦ {ω | ‖u' ω‖ ≤ (M : ℝ)}
  let uM : ℕ → Ω → H := fun M ↦ (t M).indicator u'
  have huM_meas : ∀ M : ℕ, StronglyMeasurable[shiftedFiltration ℱ k.castSucc] (uM M) :=
    fun M ↦ hu'_meas.indicator (measurableSet_le hu'_meas.norm.measurable measurable_const)
  have huM_norm_le : ∀ M ω, ‖uM M ω‖ ≤ (M : ℝ) := fun M ω ↦ by
    dsimp only [uM]
    by_cases h : ω ∈ t M
    · rw [Set.indicator_of_mem h]; exact h
    · rw [Set.indicator_of_notMem h, norm_zero]; exact Nat.cast_nonneg M
  have huM_sq_mono : ∀ ω, Monotone (fun M : ℕ ↦ ‖uM M ω‖ ^ 2) := fun ω M₁ M₂ hM ↦ by
    by_cases h : ω ∈ t M₁
    · have h2 : ω ∈ t M₂ := le_trans (show ‖u' ω‖ ≤ (M₁ : ℝ) from h) (Nat.cast_le.mpr hM)
      simp [uM, Set.indicator_of_mem h, Set.indicator_of_mem h2]
    · simp [uM, Set.indicator_of_notMem h]
  have hsmul_prod : ∀ M ω, ‖w k ω • uM M ω‖ ^ 2 = ‖uM M ω‖ ^ 2 * (w k ω) ^ 2 := fun M ω ↦ by
    rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, mul_comm]
  have hw_sq_int : Integrable (fun ω ↦ (w k ω) ^ 2) P := (hw.memLp_two k).integrable_sq
  have htrunc_eq : ∀ M : ℕ,
      ∫⁻ ω, ENNReal.ofReal (‖w k ω • uM M ω‖ ^ 2) ∂P =
        ∫⁻ ω, ENNReal.ofReal (‖uM M ω‖ ^ 2) ∂P := by
    intro M
    have hm_uM : StronglyMeasurable[shiftedFiltration ℱ k.castSucc] (fun ω ↦ ‖uM M ω‖ ^ 2) :=
      (huM_meas M).norm.pow 2
    have hm_uM_Ω : AEStronglyMeasurable (fun ω ↦ ‖uM M ω‖ ^ 2) P :=
      (hm_uM.mono ((shiftedFiltration ℱ).le k.castSucc)).aestronglyMeasurable
    have hprod_int : Integrable (fun ω ↦ ‖uM M ω‖ ^ 2 * (w k ω) ^ 2) P :=
      (hw_sq_int.const_mul ((M : ℝ) ^ 2)).mono'
        (hm_uM_Ω.mul (((hw.stronglyMeasurable k).mono (ℱ.le k)).aestronglyMeasurable.pow 2))
        (ae_of_all P fun ω ↦ by
          rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))]
          exact mul_le_mul_of_nonneg_right
            (pow_le_pow_left₀ (norm_nonneg _) (huM_norm_le M ω) 2) (sq_nonneg _))
    have hce : P[fun ω ↦ ‖uM M ω‖ ^ 2 * (w k ω) ^ 2 | shiftedFiltration ℱ k.castSucc] =ᵐ[P]
        fun ω ↦ ‖uM M ω‖ ^ 2 := by
      have hmul : (fun ω ↦ ‖uM M ω‖ ^ 2 * (w k ω) ^ 2) =
          (fun ω ↦ ‖uM M ω‖ ^ 2) * (fun ω ↦ (w k ω) ^ 2) := rfl
      rw [hmul]
      filter_upwards [condExp_mul_of_stronglyMeasurable_left hm_uM hprod_int hw_sq_int,
        hw.condExp_sq_eq_one k] with ω h1 h2
      simp only [Pi.mul_apply, Pi.one_apply] at h1 h2; rw [h1, h2, mul_one]
    have huM_sq_int : Integrable (fun ω ↦ ‖uM M ω‖ ^ 2) P :=
      (integrable_const ((M : ℝ) ^ 2)).mono' hm_uM_Ω (ae_of_all P fun ω ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ (norm_nonneg _) (huM_norm_le M ω) 2)
    have hint_eq : ∫ ω, ‖w k ω • uM M ω‖ ^ 2 ∂P = ∫ ω, ‖uM M ω‖ ^ 2 ∂P := by
      rw [integral_congr_ae (ae_of_all P (hsmul_prod M)),
        ← integral_condExp ((shiftedFiltration ℱ).le k.castSucc), integral_congr_ae hce]
    rw [← ofReal_integral_eq_lintegral_ofReal
        (hprod_int.congr (ae_of_all P fun ω ↦ (hsmul_prod M ω).symm))
        (ae_of_all P fun _ ↦ sq_nonneg _),
      ← ofReal_integral_eq_lintegral_ofReal huM_sq_int (ae_of_all P fun _ ↦ sq_nonneg _),
      hint_eq]
  have hsup_u : (fun ω ↦ ⨆ M : ℕ, ENNReal.ofReal (‖uM M ω‖ ^ 2)) =
      fun ω ↦ ENNReal.ofReal (‖u' ω‖ ^ 2) := by
    ext ω; obtain ⟨M₀, hM₀⟩ := exists_nat_ge ‖u' ω‖
    refine le_antisymm (iSup_le fun M ↦ ENNReal.ofReal_le_ofReal ?_)
      (le_iSup_of_le M₀ (ENNReal.ofReal_le_ofReal ?_))
    · by_cases h : ω ∈ t M <;> simp [uM, h]
    · dsimp only [uM]; rw [Set.indicator_of_mem (show ω ∈ t M₀ from hM₀)]
  have hsup_w : (fun ω ↦ ⨆ M : ℕ, ENNReal.ofReal (‖w k ω • uM M ω‖ ^ 2)) =
      fun ω ↦ ENNReal.ofReal (‖w k ω • u' ω‖ ^ 2) := by
    ext ω; obtain ⟨M₀, hM₀⟩ := exists_nat_ge ‖u' ω‖
    refine le_antisymm (iSup_le fun M ↦ ENNReal.ofReal_le_ofReal ?_)
      (le_iSup_of_le M₀ (ENNReal.ofReal_le_ofReal ?_))
    · rw [hsmul_prod, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, mul_comm ((w k ω) ^ 2)]
      exact mul_le_mul_of_nonneg_right (by by_cases h : ω ∈ t M <;> simp [uM, h]) (sq_nonneg _)
    · dsimp only [uM]; rw [Set.indicator_of_mem (show ω ∈ t M₀ from hM₀)]
  have hmeas_uM : ∀ M : ℕ, Measurable (fun ω ↦ ENNReal.ofReal (‖uM M ω‖ ^ 2)) := fun M ↦
    (((huM_meas M).norm.pow 2).mono ((shiftedFiltration ℱ).le k.castSucc)).measurable.ennreal_ofReal
  have hmeas_wM : ∀ M : ℕ, Measurable (fun ω ↦ ENNReal.ofReal (‖w k ω • uM M ω‖ ^ 2)) :=
    fun M ↦
      ((((hw.stronglyMeasurable k).mono (ℱ.le k)).smul
        ((huM_meas M).mono ((shiftedFiltration ℱ).le k.castSucc))).norm.pow
        2).measurable.ennreal_ofReal
  have hcongr_w :
      (fun ω ↦ ENNReal.ofReal (‖w k ω • ((u : MeasureTheory.Lp H 2 P) : Ω → H) ω‖ ^ 2)) =ᵐ[P]
        fun ω ↦ ENNReal.ofReal (‖w k ω • u' ω‖ ^ 2) :=
    hu_ae.ae_eq_mk.mono fun ω hω ↦ by dsimp only; rw [hω]
  have hcongr_u :
      (fun ω ↦ ENNReal.ofReal (‖((u : MeasureTheory.Lp H 2 P) : Ω → H) ω‖ ^ 2)) =ᵐ[P]
        fun ω ↦ ENNReal.ofReal (‖u' ω‖ ^ 2) :=
    hu_ae.ae_eq_mk.mono fun ω hω ↦ by dsimp only; rw [hω]
  rw [lintegral_congr_ae hcongr_w, lintegral_congr_ae hcongr_u, ← hsup_w, ← hsup_u,
    lintegral_iSup hmeas_wM (fun M₁ M₂ hM ω ↦ ENNReal.ofReal_le_ofReal (by
      rw [hsmul_prod, hsmul_prod]
      exact mul_le_mul_of_nonneg_right (huM_sq_mono ω hM) (sq_nonneg _))),
    lintegral_iSup hmeas_uM (fun M₁ M₂ hM ω ↦ ENNReal.ofReal_le_ofReal (huM_sq_mono ω hM))]
  congr 1; ext M; exact htrunc_eq M

/-- Square-integrability of `w k • u` for `u : SliceL2 ℱ P k.castSucc H`. -/
theorem memLp_two_mds_smul {ℱ : Filtration (Fin N) mΩ} {P : Measure Ω}
    [IsProbabilityMeasure P] {w : Fin N → Ω → ℝ} (hw : IsMartingaleDiffSeq ℱ P w)
    (k : Fin N) (u : SliceL2 ℱ P k.castSucc H) :
    MemLp (fun ω ↦ w k ω • ((u : MeasureTheory.Lp H 2 P) : Ω → H) ω) 2 P := by
  have haesm : AEStronglyMeasurable
      (fun ω ↦ w k ω • ((u : MeasureTheory.Lp H 2 P) : Ω → H) ω) P :=
    (aestronglyMeasurable_mds_smul hw k u).mono ((shiftedFiltration ℱ).le k.succ)
  rw [memLp_two_iff_integrable_sq_norm haesm]
  refine ⟨haesm.norm.pow 2, ?_⟩
  rw [HasFiniteIntegral]
  have hint := (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable _)).mp
    (Lp.memLp (u : MeasureTheory.Lp H 2 P))
  have heq : ∀ f : Ω → H,
      (∫⁻ ω, ‖‖f ω‖ ^ 2‖ₑ ∂P) = ∫⁻ ω, ENNReal.ofReal (‖f ω‖ ^ 2) ∂P := fun f ↦
    lintegral_congr_ae (ae_of_all P fun ω ↦ by
      dsimp only
      rw [← ofReal_norm, Real.norm_of_nonneg (sq_nonneg _)])
  rw [heq, mds_smul_lintegral_sq_eq hw k u, ← heq]
  exact hint.hasFiniteIntegral

/-- Diffusive multiplication linear isometry $\sigma_k \mapsto w_k \sigma_k$ from
`SliceL2 ℱ P k.castSucc H` into `SliceL2 ℱ P k.succ H`. -/
noncomputable def mdsDiffusiveStepL2 (ℱ : Filtration (Fin N) mΩ) (P : Measure Ω)
    [IsProbabilityMeasure P] {w : Fin N → Ω → ℝ} (hw : IsMartingaleDiffSeq ℱ P w)
    (k : Fin N) :
    SliceL2 ℱ P k.castSucc H →ₗᵢ[ℝ] SliceL2 ℱ P k.succ H where
  toFun u :=
    ⟨(memLp_two_mds_smul hw k u).toLp (fun ω ↦ w k ω • ((u : MeasureTheory.Lp H 2 P) : Ω → H) ω),
      mem_lpMeas_iff_aestronglyMeasurable.mpr
        ((aestronglyMeasurable_mds_smul hw k u).congr
          (memLp_two_mds_smul hw k u).coeFn_toLp.symm)⟩
  map_add' u v := by
    ext1; apply Lp.ext
    refine (memLp_two_mds_smul hw k (u + v)).coeFn_toLp.trans ?_
    refine EventuallyEq.trans ?_ (Lp.coeFn_add _ _).symm
    filter_upwards [Lp.coeFn_add (u : MeasureTheory.Lp H 2 P) (v : MeasureTheory.Lp H 2 P),
      (memLp_two_mds_smul hw k u).coeFn_toLp, (memLp_two_mds_smul hw k v).coeFn_toLp]
      with ω huv hu hv
    simp only [Submodule.coe_add, Pi.add_apply] at huv hu hv ⊢
    rw [huv, smul_add, hu, hv]
  map_smul' r u := by
    ext1; apply Lp.ext
    refine (memLp_two_mds_smul hw k (r • u)).coeFn_toLp.trans ?_
    refine EventuallyEq.trans ?_ (Lp.coeFn_smul r _).symm
    filter_upwards [Lp.coeFn_smul r (u : MeasureTheory.Lp H 2 P),
      (memLp_two_mds_smul hw k u).coeFn_toLp] with ω hru hu
    simp only [Submodule.coe_smul, Pi.smul_apply] at hru hu ⊢
    rw [hru, smul_comm, hu]
  norm_map' u := by
    let out : SliceL2 ℱ P k.succ H :=
      ⟨(memLp_two_mds_smul hw k u).toLp _, mem_lpMeas_iff_aestronglyMeasurable.mpr
        ((aestronglyMeasurable_mds_smul hw k u).congr
          (memLp_two_mds_smul hw k u).coeFn_toLp.symm)⟩
    change ‖out‖ = ‖u‖
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sliceL2_sq out]
    have hL' :
        ∫ ω, ‖((out : MeasureTheory.Lp H 2 P) : Ω → H) ω‖ ^ 2 ∂P =
        ∫ ω, ‖w k ω • ((u : MeasureTheory.Lp H 2 P) : Ω → H) ω‖ ^ 2 ∂P :=
      integral_congr_ae ((memLp_two_mds_smul hw k u).coeFn_toLp.mono fun _ hω ↦ by
        dsimp only; rw [hω])
    rw [hL', norm_sliceL2_sq u]
    have hint_w : Integrable (fun ω ↦ ‖w k ω • ((u : MeasureTheory.Lp H 2 P) : Ω → H) ω‖ ^ 2) P :=
      (memLp_two_iff_integrable_sq_norm (memLp_two_mds_smul hw k u).aestronglyMeasurable).mp
        (memLp_two_mds_smul hw k u)
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all P fun _ ↦ sq_nonneg _)
        hint_w.aestronglyMeasurable,
      integral_eq_lintegral_of_nonneg_ae (ae_of_all P fun _ ↦ sq_nonneg _)
        integrable_sq_norm_lp.aestronglyMeasurable]
    congr 1
    exact mds_smul_lintegral_sq_eq hw k u

/-- Almost-everywhere evaluation of `mdsDiffusiveStepL2`. -/
theorem coeFn_mdsDiffusiveStepL2 (ℱ : Filtration (Fin N) mΩ) (P : Measure Ω)
    [IsProbabilityMeasure P] {w : Fin N → Ω → ℝ} (hw : IsMartingaleDiffSeq ℱ P w)
    (k : Fin N) (u : SliceL2 ℱ P k.castSucc H) :
    ((mdsDiffusiveStepL2 ℱ P hw k u : MeasureTheory.Lp H 2 P) : Ω → H) =ᵐ[P]
      fun ω ↦ w k ω • ((u : MeasureTheory.Lp H 2 P) : Ω → H) ω :=
  (memLp_two_mds_smul hw k u).coeFn_toLp

/-- Isometry of `mdsDiffusiveStepL2`. -/
theorem norm_mdsDiffusiveStepL2 (ℱ : Filtration (Fin N) mΩ) (P : Measure Ω)
    [IsProbabilityMeasure P] {w : Fin N → Ω → ℝ} (hw : IsMartingaleDiffSeq ℱ P w)
    (k : Fin N) (u : SliceL2 ℱ P k.castSucc H) :
    ‖mdsDiffusiveStepL2 ℱ P hw k u‖ = ‖u‖ :=
  (mdsDiffusiveStepL2 ℱ P hw k).norm_map u

/-- Integrability of `w k ω • y ω` for a square-integrable slice `y`. -/
theorem integrable_mds_smul (ℱ : Filtration (Fin N) mΩ) (P : Measure Ω)
    {w : Fin N → Ω → ℝ} (hw : IsMartingaleDiffSeq ℱ P w) (k : Fin N)
    (y : SliceL2 ℱ P k.succ H) :
    Integrable (fun ω ↦ w k ω • ((y : MeasureTheory.Lp H 2 P) : Ω → H) ω) P := by
  have haesm : AEStronglyMeasurable
      (fun ω ↦ w k ω • ((y : MeasureTheory.Lp H 2 P) : Ω → H) ω) P :=
    ((hw.stronglyMeasurable k).mono (ℱ.le k)).aestronglyMeasurable.smul
      (Lp.aestronglyMeasurable _)
  refine ((hw.memLp_two k).integrable_sq.add
      (integrable_sq_norm_lp (f := (y : MeasureTheory.Lp H 2 P)))).mono'
    haesm (ae_of_all P fun ω ↦ ?_)
  dsimp only [Pi.add_apply]
  rw [norm_smul, Real.norm_eq_abs]
  nlinarith [sq_nonneg (|w k ω| - ‖((y : MeasureTheory.Lp H 2 P) : Ω → H) ω‖),
    sq_abs (w k ω)]

end DiffusiveStep

section Orthogonality

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Orthogonality between `shiftedFiltration ℱ k.castSucc`-adapted slices and diffusive
martingale-difference steps. -/
theorem inner_castSliceL2_mdsDiffusiveStepL2 (ℱ : Filtration (Fin N) mΩ) (P : Measure Ω)
    [IsProbabilityMeasure P] {w : Fin N → Ω → ℝ} (hw : IsMartingaleDiffSeq ℱ P w)
    (k : Fin N) (b u : SliceL2 ℱ P k.castSucc H) :
    inner ℝ (castSliceL2 ℱ P k.castSucc_le_succ b) (mdsDiffusiveStepL2 ℱ P hw k u) = 0 := by
  have hinner :
      inner ℝ (castSliceL2 ℱ P k.castSucc_le_succ b) (mdsDiffusiveStepL2 ℱ P hw k u) =
        ∫ ω, inner ℝ (((b : MeasureTheory.Lp H 2 P) : Ω → H) ω)
          (((u : MeasureTheory.Lp H 2 P) : Ω → H) ω) * w k ω ∂P := by
    rw [inner_sliceL2_eq_integral, coe_castSliceL2]
    refine integral_congr_ae ?_
    filter_upwards [coeFn_mdsDiffusiveStepL2 ℱ P hw k u] with ω hω
    rw [hω, real_inner_smul_right, mul_comm]
  rw [hinner]
  let f : Ω → ℝ := fun ω ↦ inner ℝ (((b : MeasureTheory.Lp H 2 P) : Ω → H) ω)
    (((u : MeasureTheory.Lp H 2 P) : Ω → H) ω)
  have hf_meas : AEStronglyMeasurable[shiftedFiltration ℱ k.castSucc] f P :=
    (lpMeas.aestronglyMeasurable b).inner (lpMeas.aestronglyMeasurable u)
  have hw_int : Integrable (w k) P :=
    memLp_one_iff_integrable.mp ((hw.memLp_two k).mono_exponent one_le_two)
  have hfg_int : Integrable (f * w k) P := by
    have hL2 := L2.integrable_inner (𝕜 := ℝ) (b : MeasureTheory.Lp H 2 P)
      ((mdsDiffusiveStepL2 ℱ P hw k u : SliceL2 ℱ P k.succ H) : MeasureTheory.Lp H 2 P)
    refine hL2.congr ?_
    filter_upwards [coeFn_mdsDiffusiveStepL2 ℱ P hw k u] with ω hω
    simp only [f, Pi.mul_apply, hω, real_inner_smul_right, mul_comm]
  have hce := condExp_mul_of_aestronglyMeasurable_left hf_meas hfg_int hw_int
  have hce_zero : P[f * w k | shiftedFiltration ℱ k.castSucc] =ᵐ[P] 0 := by
    filter_upwards [hce, hw.condExp_eq_zero k] with ω h1 h2
    simp only [Pi.mul_apply, Pi.zero_apply] at h1 h2 ⊢
    rw [h1, h2, mul_zero]
  change ∫ ω, (f * w k) ω ∂P = 0
  rw [← integral_condExp ((shiftedFiltration ℱ).le k.castSucc),
    integral_congr_ae hce_zero, Pi.zero_def, integral_zero]

/-- Pythagorean norm identity for `castSliceL2 ... b + mdsDiffusiveStepL2 ... u`. -/
theorem norm_castSliceL2_add_mdsDiffusiveStepL2_sq (ℱ : Filtration (Fin N) mΩ)
    (P : Measure Ω) [IsProbabilityMeasure P] {w : Fin N → Ω → ℝ}
    (hw : IsMartingaleDiffSeq ℱ P w) (k : Fin N) (b u : SliceL2 ℱ P k.castSucc H) :
    ‖castSliceL2 ℱ P k.castSucc_le_succ b + mdsDiffusiveStepL2 ℱ P hw k u‖ ^ 2 =
      ‖b‖ ^ 2 + ‖u‖ ^ 2 := by
  rw [norm_add_sq_real, inner_castSliceL2_mdsDiffusiveStepL2, mul_zero, add_zero,
    LinearIsometry.norm_map, norm_mdsDiffusiveStepL2]

end Orthogonality

section CondCov

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Conditional covariance operator $y_{k+1} \mapsto z'_{k+1} =
\mathbb{E}[y_{k+1} w_k \mid \mathcal{F}_{k-1}]$, defined as the Hilbert-space adjoint of
`mdsDiffusiveStepL2`. -/
noncomputable def mdsCondCovStepL2 (ℱ : Filtration (Fin N) mΩ) (P : Measure Ω)
    [IsProbabilityMeasure P] {w : Fin N → Ω → ℝ} (hw : IsMartingaleDiffSeq ℱ P w)
    (k : Fin N) :
    SliceL2 ℱ P k.succ H →L[ℝ] SliceL2 ℱ P k.castSucc H :=
  (mdsDiffusiveStepL2 ℱ P hw k).toContinuousLinearMap.adjoint

/-- Adjoint identity pairing `mdsDiffusiveStepL2` and `mdsCondCovStepL2`. -/
theorem inner_mdsDiffusiveStepL2_left (ℱ : Filtration (Fin N) mΩ) (P : Measure Ω)
    [IsProbabilityMeasure P] {w : Fin N → Ω → ℝ} (hw : IsMartingaleDiffSeq ℱ P w)
    (k : Fin N) (u : SliceL2 ℱ P k.castSucc H) (y : SliceL2 ℱ P k.succ H) :
    inner ℝ (mdsDiffusiveStepL2 ℱ P hw k u) y =
      inner ℝ u (mdsCondCovStepL2 ℱ P hw k y) :=
  (ContinuousLinearMap.adjoint_inner_right
    (mdsDiffusiveStepL2 ℱ P hw k).toContinuousLinearMap u y).symm

/-- Contraction bound `‖mdsCondCovStepL2 ℱ P hw k y‖ ≤ ‖y‖`. -/
theorem norm_mdsCondCovStepL2_le (ℱ : Filtration (Fin N) mΩ) (P : Measure Ω)
    [IsProbabilityMeasure P] {w : Fin N → Ω → ℝ} (hw : IsMartingaleDiffSeq ℱ P w)
    (k : Fin N) (y : SliceL2 ℱ P k.succ H) :
    ‖mdsCondCovStepL2 ℱ P hw k y‖ ≤ ‖y‖ := by
  have hle : ‖mdsCondCovStepL2 (H := H) ℱ P hw k‖ ≤ 1 := by
    change ‖(mdsDiffusiveStepL2 (H := H) ℱ P hw k).toContinuousLinearMap.adjoint‖ ≤ 1
    rw [LinearIsometryEquiv.norm_map]
    exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u ↦ by
      rw [one_mul]; exact (norm_mdsDiffusiveStepL2 ℱ P hw k u).le
  exact (ContinuousLinearMap.le_opNorm _ y).trans
    (mul_le_of_le_one_left (norm_nonneg y) hle)

/-- Almost-everywhere conditional covariance characterization of `mdsCondCovStepL2`:
`mdsCondCovStepL2 ℱ P hw k y =ᵐ[P] P[w k • y | shiftedFiltration ℱ k.castSucc]`. -/
theorem coeFn_mdsCondCovStepL2 (ℱ : Filtration (Fin N) mΩ) (P : Measure Ω)
    [IsProbabilityMeasure P] {w : Fin N → Ω → ℝ} (hw : IsMartingaleDiffSeq ℱ P w)
    (k : Fin N) (y : SliceL2 ℱ P k.succ H) :
    ((mdsCondCovStepL2 ℱ P hw k y : MeasureTheory.Lp H 2 P) : Ω → H) =ᵐ[P]
      P[fun ω ↦ w k ω • ((y : MeasureTheory.Lp H 2 P) : Ω → H) ω |
        shiftedFiltration ℱ k.castSucc] := by
  refine ae_eq_condExp_of_forall_setIntegral_eq ((shiftedFiltration ℱ).le k.castSucc)
    (integrable_mds_smul ℱ P hw k y)
    (fun s _ hPs ↦ integrableOn_Lp_of_measure_ne_top _ fact_one_le_two_ennreal.elim hPs.ne)
    ?_ (lpMeas.aestronglyMeasurable _)
  intro s hs hPs
  refine ext_inner_left ℝ fun c ↦ ?_
  have hg_int : IntegrableOn ((mdsCondCovStepL2 ℱ P hw k y : MeasureTheory.Lp H 2 P) : Ω → H)
      s P :=
    integrableOn_Lp_of_measure_ne_top _ fact_one_le_two_ennreal.elim hPs.ne
  have hwy_int : IntegrableOn
      (fun ω ↦ w k ω • ((y : MeasureTheory.Lp H 2 P) : Ω → H) ω) s P :=
    (integrable_mds_smul ℱ P hw k y).integrableOn
  rw [← integral_inner hg_int c, ← integral_inner hwy_int c]
  let indLp : MeasureTheory.Lp H 2 P :=
    indicatorConstLp 2 ((shiftedFiltration ℱ).le k.castSucc s hs) hPs.ne c
  let ind : SliceL2 ℱ P k.castSucc H :=
    ⟨indLp, mem_lpMeas_indicatorConstLp ((shiftedFiltration ℱ).le k.castSucc) hs hPs.ne⟩
  have hL : ∫ ω in s,
      inner ℝ c (((mdsCondCovStepL2 ℱ P hw k y : MeasureTheory.Lp H 2 P) : Ω → H) ω) ∂P =
      inner ℝ ind (mdsCondCovStepL2 ℱ P hw k y) :=
    (L2.inner_indicatorConstLp_eq_setIntegral_inner ℝ
      (mdsCondCovStepL2 ℱ P hw k y : MeasureTheory.Lp H 2 P)
      ((shiftedFiltration ℱ).le k.castSucc s hs) c hPs.ne).symm
  have hR : ∫ ω in s,
      inner ℝ c (w k ω • ((y : MeasureTheory.Lp H 2 P) : Ω → H) ω) ∂P =
      inner ℝ (mdsDiffusiveStepL2 ℱ P hw k ind) y := by
    rw [inner_sliceL2_eq_integral, ← integral_indicator ((shiftedFiltration ℱ).le k.castSucc s hs)]
    refine integral_congr_ae ?_
    filter_upwards [coeFn_mdsDiffusiveStepL2 ℱ P hw k ind,
      @indicatorConstLp_coeFn _ _ _ 2 P _ s ((shiftedFiltration ℱ).le k.castSucc s hs) hPs.ne c]
      with ω hdiff hind
    change s.indicator (fun ω ↦ inner ℝ c (w k ω • ((y : MeasureTheory.Lp H 2 P) : Ω → H) ω)) ω =
      inner ℝ (((mdsDiffusiveStepL2 ℱ P hw k ind : MeasureTheory.Lp H 2 P) : Ω → H) ω)
        (((y : MeasureTheory.Lp H 2 P) : Ω → H) ω)
    rw [hdiff]
    change s.indicator (fun ω ↦ inner ℝ c (w k ω • ((y : MeasureTheory.Lp H 2 P) : Ω → H) ω)) ω =
      inner ℝ (w k ω • (indLp : Ω → H) ω) (((y : MeasureTheory.Lp H 2 P) : Ω → H) ω)
    rw [hind]
    by_cases hω : ω ∈ s <;>
      simp [hω, real_inner_smul_left, real_inner_smul_right]
  rw [hL, hR, inner_mdsDiffusiveStepL2_left]

end CondCov

end StepOperators

/-! ### 2. Lipschitz Superposition (Nemytskii) Lift onto `lpMeas` -/

section
variable {Ω E₁ E₂ : Type*} {m : MeasurableSpace Ω}
  [NormedAddCommGroup E₁] [NormedAddCommGroup E₂] [CompleteSpace E₂]

private lemma stronglyMeasurable_simpleFunc_limUnder
    {Z' : Ω → E₁} (hZ' : StronglyMeasurable[m] Z')
    {g' : E₁ → Ω → E₂} (hg' : ∀ z, StronglyMeasurable[m] (g' z)) :
    StronglyMeasurable[m] (fun ω ↦ limUnder atTop fun n ↦ g' (hZ'.approx n ω) ω) := by
  refine StronglyMeasurable.limUnder fun n ↦ ?_
  have heq : (fun ω ↦ g' (hZ'.approx n ω) ω) =
      fun ω ↦ ∑ z ∈ (hZ'.approx n).range, (hZ'.approx n ⁻¹' {z}).indicator (g' z) ω := by
    ext ω
    rw [Finset.sum_eq_single (hZ'.approx n ω)]
    · simp
    · intro z _ hzne; simp [Set.indicator_of_notMem, hzne.symm]
    · intro hmem; exact absurd ((hZ'.approx n).mem_range_self ω) hmem
  rw [heq]
  exact Finset.stronglyMeasurable_fun_sum _ fun z _ ↦
    (hg' z).indicator ((hZ'.approx n).measurableSet_preimage {z})

end

section LipschitzLift

variable {Ω E₁ E₂ : Type*} {m mΩ : MeasurableSpace Ω} {P : Measure Ω}
  [NormedAddCommGroup E₁] [NormedAddCommGroup E₂] [CompleteSpace E₂]

/-- If `g : Ω → E₁ → E₂` is `m`-a.e. strongly measurable in `ω` for each `z` and `L`-Lipschitz
in `z` for `P`-a.e. `ω`, then `ω ↦ g ω (Z ω)` is `m`-a.e. strongly measurable whenever `Z` is. -/
theorem aestronglyMeasurable_comp_of_lipschitz
    {g : Ω → E₁ → E₂} (hg_meas : ∀ z : E₁, AEStronglyMeasurable[m] (fun ω ↦ g ω z) P)
    {L : ℝ} (hg_lip : ∀ᵐ ω ∂P, ∀ z₁ z₂ : E₁, ‖g ω z₁ - g ω z₂‖ ≤ L * ‖z₁ - z₂‖)
    {Z : Ω → E₁} (hZ_meas : AEStronglyMeasurable[m] Z P) :
    AEStronglyMeasurable[m] (fun ω ↦ g ω (Z ω)) P := by
  classical
  let Z' : Ω → E₁ := hZ_meas.mk Z
  have hZ'_meas : StronglyMeasurable[m] Z' := hZ_meas.stronglyMeasurable_mk
  let fs : ℕ → @SimpleFunc Ω m E₁ := hZ'_meas.approx
  let g' : E₁ → Ω → E₂ := fun z ↦ (hg_meas z).mk (fun ω ↦ g ω z)
  have hg'_meas : ∀ z, StronglyMeasurable[m] (g' z) :=
    fun z ↦ (hg_meas z).stronglyMeasurable_mk
  refine ⟨fun ω ↦ limUnder atTop fun n ↦ g' (fs n ω) ω,
    stronglyMeasurable_simpleFunc_limUnder hZ'_meas hg'_meas, ?_⟩
  have hae_eval : ∀ᵐ ω ∂P, ∀ n : ℕ, g' (fs n ω) ω = g ω (fs n ω) := by
    have hstep : ∀ n : ℕ, ∀ᵐ ω ∂P, ∀ z ∈ @SimpleFunc.range Ω E₁ m (fs n), g' z ω = g ω z :=
      fun n ↦ (ae_ball_iff (@SimpleFunc.range Ω E₁ m (fs n)).countable_toSet).mpr
        fun z _ ↦ (hg_meas z).ae_eq_mk.symm
    filter_upwards [ae_all_iff.mpr hstep] with ω hω n
    exact hω n (fs n ω) (@SimpleFunc.mem_range_self Ω E₁ m (fs n) ω)
  filter_upwards [hg_lip, hZ_meas.ae_eq_mk, hae_eval] with ω hlip hZω heval
  have hZ_lim : Tendsto (fun n ↦ fs n ω) atTop (𝓝 (Z ω)) := by
    rw [hZω]; exact hZ'_meas.tendsto_approx ω
  have hlim : Tendsto (fun n ↦ g' (fs n ω) ω) atTop (𝓝 (g ω (Z ω))) := by
    simp_rw [heval]
    rw [Metric.tendsto_atTop] at hZ_lim ⊢
    intro ε hε
    obtain ⟨N₀, hN₀⟩ := hZ_lim (ε / (max L 0 + 1)) (div_pos hε (by positivity))
    refine ⟨N₀, fun n hn ↦ ?_⟩
    have hbd := hN₀ n hn
    rw [dist_eq_norm] at hbd ⊢
    have hpos : 0 < max L 0 + 1 := by positivity
    calc
      ‖g ω (fs n ω) - g ω (Z ω)‖ ≤ L * ‖fs n ω - Z ω‖ := hlip (fs n ω) (Z ω)
      _ ≤ max L 0 * ‖fs n ω - Z ω‖ :=
        mul_le_mul_of_nonneg_right (le_max_left L 0) (norm_nonneg _)
      _ ≤ (max L 0 + 1) * ‖fs n ω - Z ω‖ :=
        mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (norm_nonneg _)
      _ < (max L 0 + 1) * (ε / (max L 0 + 1)) := mul_lt_mul_of_pos_left hbd hpos
      _ = ε := mul_div_cancel₀ ε hpos.ne'
  exact hlim.limUnder_eq.symm

/-- Square-integrability of `ω ↦ g ω (Z ω)` under Lipschitz growth and `MemLp (g · 0) 2 P`. -/
theorem memLp_two_comp_of_lipschitz (hm : m ≤ mΩ)
    {g : Ω → E₁ → E₂} (hg_meas : ∀ z : E₁, AEStronglyMeasurable[m] (fun ω ↦ g ω z) P)
    (hg_zero : MemLp (fun ω ↦ g ω 0) 2 P) {L : ℝ}
    (hg_lip : ∀ᵐ ω ∂P, ∀ z₁ z₂ : E₁, ‖g ω z₁ - g ω z₂‖ ≤ L * ‖z₁ - z₂‖)
    {Z : Ω → E₁} (hZ_meas : AEStronglyMeasurable[m] Z P) (hZ_Lp : MemLp Z 2 P) :
    MemLp (fun ω ↦ g ω (Z ω)) 2 P := by
  have haesm : AEStronglyMeasurable (fun ω ↦ g ω (Z ω)) P :=
    (aestronglyMeasurable_comp_of_lipschitz hg_meas hg_lip hZ_meas).mono hm
  refine ((hZ_Lp.norm.const_smul L).add hg_zero.norm).mono' haesm ?_
  filter_upwards [hg_lip] with ω hlip
  calc
    ‖g ω (Z ω)‖ = ‖(g ω (Z ω) - g ω 0) + g ω 0‖ := by abel_nf
    _ ≤ ‖g ω (Z ω) - g ω 0‖ + ‖g ω 0‖ := norm_add_le _ _
    _ ≤ L * ‖Z ω - 0‖ + ‖g ω 0‖ := add_le_add (hlip (Z ω) 0) le_rfl
    _ = L * ‖Z ω‖ + ‖g ω 0‖ := by rw [sub_zero]

variable [NormedSpace ℝ E₁] [NormedSpace ℝ E₂]

/-- Lipschitz superposition (Nemytskii) operator lifting `g` onto
`↥(MeasureTheory.lpMeas E₁ ℝ m 2 P) → ↥(MeasureTheory.lpMeas E₂ ℝ m 2 P)`. -/
noncomputable def liftLipschitzLpMeas (hm : m ≤ mΩ)
    (g : Ω → E₁ → E₂) (hg_meas : ∀ z : E₁, AEStronglyMeasurable[m] (fun ω ↦ g ω z) P)
    (hg_zero : MemLp (fun ω ↦ g ω 0) 2 P) {L : ℝ}
    (hg_lip : ∀ᵐ ω ∂P, ∀ z₁ z₂ : E₁, ‖g ω z₁ - g ω z₂‖ ≤ L * ‖z₁ - z₂‖)
    (Z : ↥(MeasureTheory.lpMeas E₁ ℝ m 2 P)) :
    ↥(MeasureTheory.lpMeas E₂ ℝ m 2 P) :=
  ⟨(memLp_two_comp_of_lipschitz hm hg_meas hg_zero hg_lip
      (lpMeas.aestronglyMeasurable Z) (Lp.memLp _)).toLp
      (fun ω ↦ g ω ((Z : MeasureTheory.Lp E₁ 2 P) ω)),
    mem_lpMeas_iff_aestronglyMeasurable.mpr
      ((aestronglyMeasurable_comp_of_lipschitz hg_meas hg_lip
        (lpMeas.aestronglyMeasurable Z)).congr
        (memLp_two_comp_of_lipschitz hm hg_meas hg_zero hg_lip
          (lpMeas.aestronglyMeasurable Z) (Lp.memLp _)).coeFn_toLp.symm)⟩

/-- Almost-everywhere evaluation of `liftLipschitzLpMeas`. -/
theorem coeFn_liftLipschitzLpMeas (hm : m ≤ mΩ)
    (g : Ω → E₁ → E₂) (hg_meas : ∀ z : E₁, AEStronglyMeasurable[m] (fun ω ↦ g ω z) P)
    (hg_zero : MemLp (fun ω ↦ g ω 0) 2 P) {L : ℝ}
    (hg_lip : ∀ᵐ ω ∂P, ∀ z₁ z₂ : E₁, ‖g ω z₁ - g ω z₂‖ ≤ L * ‖z₁ - z₂‖)
    (Z : ↥(MeasureTheory.lpMeas E₁ ℝ m 2 P)) :
    ((liftLipschitzLpMeas hm g hg_meas hg_zero hg_lip Z :
      MeasureTheory.Lp E₂ 2 P) : Ω → E₂) =ᵐ[P]
      fun ω ↦ g ω (((Z : MeasureTheory.Lp E₁ 2 P) : Ω → E₁) ω) :=
  (memLp_two_comp_of_lipschitz hm hg_meas hg_zero hg_lip
    (lpMeas.aestronglyMeasurable Z) (Lp.memLp _)).coeFn_toLp

/-- Lipschitz norm bound for `liftLipschitzLpMeas`. -/
theorem norm_liftLipschitzLpMeas_sub_le (hm : m ≤ mΩ)
    (g : Ω → E₁ → E₂) (hg_meas : ∀ z : E₁, AEStronglyMeasurable[m] (fun ω ↦ g ω z) P)
    (hg_zero : MemLp (fun ω ↦ g ω 0) 2 P) {L : ℝ} (hL : 0 ≤ L)
    (hg_lip : ∀ᵐ ω ∂P, ∀ z₁ z₂ : E₁, ‖g ω z₁ - g ω z₂‖ ≤ L * ‖z₁ - z₂‖)
    (Z₁ Z₂ : ↥(MeasureTheory.lpMeas E₁ ℝ m 2 P)) :
    ‖liftLipschitzLpMeas hm g hg_meas hg_zero hg_lip Z₁ -
      liftLipschitzLpMeas hm g hg_meas hg_zero hg_lip Z₂‖ ≤ L * ‖Z₁ - Z₂‖ := by
  let Y₁ : MeasureTheory.Lp E₂ 2 P := liftLipschitzLpMeas hm g hg_meas hg_zero hg_lip Z₁
  let Y₂ : MeasureTheory.Lp E₂ 2 P := liftLipschitzLpMeas hm g hg_meas hg_zero hg_lip Z₂
  let dY : MeasureTheory.Lp E₂ 2 P := Y₁ - Y₂
  let dZ : MeasureTheory.Lp E₁ 2 P :=
    (Z₁ : MeasureTheory.Lp E₁ 2 P) - (Z₂ : MeasureTheory.Lp E₁ 2 P)
  change ‖dY‖ ≤ L * ‖dZ‖
  rw [Lp.norm_def, Lp.norm_def]
  have hle_ae : ∀ᵐ ω ∂P, ‖(dY : Ω → E₂) ω‖ ≤ ‖L • (dZ : Ω → E₁) ω‖ := by
    filter_upwards [hg_lip, coeFn_liftLipschitzLpMeas hm g hg_meas hg_zero hg_lip Z₁,
      coeFn_liftLipschitzLpMeas hm g hg_meas hg_zero hg_lip Z₂,
      Lp.coeFn_sub Y₁ Y₂,
      Lp.coeFn_sub (Z₁ : MeasureTheory.Lp E₁ 2 P) (Z₂ : MeasureTheory.Lp E₁ 2 P)]
      with ω hlip h1 h2 hsubY hsubZ
    have hdY : (dY : Ω → E₂) ω = (Y₁ : Ω → E₂) ω - (Y₂ : Ω → E₂) ω := hsubY
    have hdZ : (dZ : Ω → E₁) ω =
        ((Z₁ : MeasureTheory.Lp E₁ 2 P) : Ω → E₁) ω -
        ((Z₂ : MeasureTheory.Lp E₁ 2 P) : Ω → E₁) ω := hsubZ
    rw [hdY, hdZ, h1, h2, norm_smul, Real.norm_of_nonneg hL]
    exact hlip _ _
  have heLp := eLpNorm_mono_ae (p := 2) (Lp.aestronglyMeasurable dY) hle_ae
  have hsmul :
      eLpNorm (fun ω ↦ L • (dZ : Ω → E₁) ω) 2 P = ENNReal.ofReal L * eLpNorm dZ 2 P := by
    change eLpNorm (L • (dZ : Ω → E₁)) 2 P = ENNReal.ofReal L * eLpNorm dZ 2 P
    rw [eLpNorm_const_smul, Real.eNorm_eq_ofReal_abs, abs_of_nonneg hL]
  rw [hsmul] at heLp
  have htoReal := ENNReal.toReal_mono
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Lp.eLpNorm_ne_top dZ)) heLp
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hL] at htoReal

/-- Growth bound for `liftLipschitzLpMeas` in terms of `‖Z‖` and `‖g · 0‖_{L^2}`. -/
theorem norm_liftLipschitzLpMeas_le (hm : m ≤ mΩ)
    (g : Ω → E₁ → E₂) (hg_meas : ∀ z : E₁, AEStronglyMeasurable[m] (fun ω ↦ g ω z) P)
    (hg_zero : MemLp (fun ω ↦ g ω 0) 2 P) {L : ℝ} (hL : 0 ≤ L)
    (hg_lip : ∀ᵐ ω ∂P, ∀ z₁ z₂ : E₁, ‖g ω z₁ - g ω z₂‖ ≤ L * ‖z₁ - z₂‖)
    (Z : ↥(MeasureTheory.lpMeas E₁ ℝ m 2 P)) :
    ‖liftLipschitzLpMeas hm g hg_meas hg_zero hg_lip Z‖ ≤
      L * ‖Z‖ + (MeasureTheory.eLpNorm (fun ω ↦ g ω 0) 2 P).toReal := by
  have hsub := norm_liftLipschitzLpMeas_sub_le hm g hg_meas hg_zero hL hg_lip Z 0
  rw [sub_zero] at hsub
  have hzero :
      ‖liftLipschitzLpMeas hm g hg_meas hg_zero hg_lip 0‖ =
        (MeasureTheory.eLpNorm (fun ω ↦ g ω 0) 2 P).toReal := by
    change ‖(liftLipschitzLpMeas hm g hg_meas hg_zero hg_lip 0 : MeasureTheory.Lp E₂ 2 P)‖ = _
    rw [Lp.norm_def]
    congr 1
    refine eLpNorm_congr_ae ?_
    filter_upwards [coeFn_liftLipschitzLpMeas hm g hg_meas hg_zero hg_lip 0,
      Lp.coeFn_zero E₁ 2 P] with ω h1 h0
    rw [h1]
    have h0' : (((0 : ↥(MeasureTheory.lpMeas E₁ ℝ m 2 P)) : MeasureTheory.Lp E₁ 2 P) : Ω → E₁) ω =
        0 := h0
    rw [h0']
  exact (norm_le_norm_sub_add _ (liftLipschitzLpMeas hm g hg_meas hg_zero hg_lip 0)).trans
    (add_le_add hsub hzero.le)

end LipschitzLift

/-! ### 3. Concrete Rademacher MDS Probability Space Witness -/

section RademacherWitness

/-- Sample space `Fin N → Bool` for the discrete Rademacher martingale difference witness. -/
abbrev rademacherSample (N : ℕ) : Type := Fin N → Bool

/-- Uniform probability measure on `rademacherSample N`. -/
noncomputable def rademacherMeasure (N : ℕ) : Measure (rademacherSample N) :=
  ((2 : ℝ≥0∞) ^ N)⁻¹ • Measure.count

/-- Natural filtration on `rademacherSample N` generated by coordinates `j ≤ k`. -/
def rademacherFiltration (N : ℕ) :
    Filtration (Fin N) (inferInstance : MeasurableSpace (rademacherSample N)) where
  seq k :=
    MeasurableSpace.comap (fun (ω : rademacherSample N) (j : {j : Fin N // j ≤ k}) ↦ ω j.1) ⊤
  mono' i j hij := by
    intro s hs
    rcases hs with ⟨t, -, rfl⟩
    refine ⟨(fun (y : {a : Fin N // a ≤ j} → Bool) (a : {a : Fin N // a ≤ i}) ↦
      y ⟨a.1, a.2.trans hij⟩) ⁻¹' t, trivial, rfl⟩
  le' _ _ _ := MeasurableSet.of_discrete

/-- Rademacher ±1 noise process `rademacherNoise N k ω = if ω k then 1 else -1`. -/
def rademacherNoise (N : ℕ) (k : Fin N) (ω : rademacherSample N) : ℝ :=
  if ω k then 1 else -1

/-- `rademacherMeasure N` is a probability measure. -/
theorem isProbabilityMeasure_rademacherMeasure (N : ℕ) :
    IsProbabilityMeasure (rademacherMeasure N) := by
  constructor
  rw [rademacherMeasure, smul_apply, smul_eq_mul, Measure.count_univ,
    ENat.card_eq_coe_natCard, Nat.card_fun, Nat.card_eq_fintype_card, Fintype.card_bool,
    Nat.card_eq_fintype_card, Fintype.card_fin]
  push_cast
  exact ENNReal.inv_mul_cancel (by positivity) (by finiteness)

private def rademacherFlipAt {N : ℕ} (k : Fin N) (ω : rademacherSample N) :
    rademacherSample N :=
  Function.update ω k (!ω k)

private lemma rademacherFlipAt_involutive {N : ℕ} (k : Fin N) :
    Function.Involutive (rademacherFlipAt (N := N) k) := by
  intro ω
  ext j
  by_cases hj : j = k
  · subst hj; simp [rademacherFlipAt]
  · simp [rademacherFlipAt, hj]

private lemma rademacherMeasure_preserving_flipAt {N : ℕ} (k : Fin N) :
    MeasurePreserving (rademacherFlipAt (N := N) k)
      (rademacherMeasure N) (rademacherMeasure N) := by
  refine ⟨Measurable.of_discrete, ?_⟩
  have hbij := (rademacherFlipAt_involutive (N := N) k).bijective
  have hcount : Measure.count.map (rademacherFlipAt (N := N) k) = Measure.count := by
    ext s _
    rw [Measure.map_apply Measurable.of_discrete .of_discrete, Measure.count_apply .of_discrete,
      Measure.count_apply .of_discrete, Set.encard_preimage_of_bijective hbij s]
  rw [rademacherMeasure, Measure.map_smul, hcount]
  exact Measurable.of_discrete.aemeasurable

private lemma rademacherFlipAt_preimage_eq {N : ℕ} {k : Fin N} {s : Set (rademacherSample N)}
    (hs : MeasurableSet[shiftedFiltration (rademacherFiltration N) k.castSucc] s) :
    rademacherFlipAt (N := N) k ⁻¹' s = s := by
  rcases Nat.eq_zero_or_pos k.val with hk0 | hkpos
  · have hkc : k.castSucc = 0 := Fin.ext hk0
    rw [hkc, shiftedFiltration_zero, MeasurableSpace.measurableSet_bot_iff] at hs
    rcases hs with rfl | rfl <;> simp
  · let k' : Fin N := ⟨k.val - 1, by omega⟩
    have hkc : k.castSucc = k'.succ := by
      ext
      simp [k', Nat.sub_add_cancel hkpos]
    rw [hkc, shiftedFiltration_succ] at hs
    rcases hs with ⟨t, -, rfl⟩
    ext ω
    simp only [Set.mem_preimage]
    have hproj :
        (fun j : {j : Fin N // j ≤ k'} ↦ rademacherFlipAt (N := N) k ω j.1) =
          fun j : {j : Fin N // j ≤ k'} ↦ ω j.1 := by
      ext j
      have hne : j.1 ≠ k := by
        intro heq
        have hk' : j.1.val ≤ k'.val := j.2
        dsimp only [k'] at hk'
        omega
      simp [rademacherFlipAt, hne]
    simp [hproj]

/-- `rademacherNoise N` is a unit-variance martingale difference sequence with respect to
`rademacherFiltration N` and `rademacherMeasure N`. -/
theorem isMartingaleDiffSeq_rademacherNoise (N : ℕ) :
    IsMartingaleDiffSeq (rademacherFiltration N) (rademacherMeasure N) (rademacherNoise N) := by
  have : IsProbabilityMeasure (rademacherMeasure N) := isProbabilityMeasure_rademacherMeasure N
  rw [isMartingaleDiffSeq_iff]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro k
    refine Measurable.stronglyMeasurable fun s _ ↦ ?_
    refine ⟨{y : {j : Fin N // j ≤ k} → Bool | (if y ⟨k, le_rfl⟩ then (1 : ℝ) else -1) ∈ s},
      trivial, ?_⟩
    ext ω
    simp [rademacherNoise]
  · intro k
    refine MemLp.of_bound (Measurable.of_discrete.stronglyMeasurable.aestronglyMeasurable) 1
      (ae_of_all _ fun ω ↦ ?_)
    dsimp only [rademacherNoise]
    split_ifs <;> norm_num
  · intro k
    refine (ae_eq_condExp_of_forall_setIntegral_eq
      ((shiftedFiltration (rademacherFiltration N)).le k.castSucc)
      (Integrable.of_finite)
      (fun _ _ _ ↦ Integrable.of_finite.integrableOn)
      (fun s hs _ ↦ ?_)
      stronglyMeasurable_zero.aestronglyMeasurable).symm
    rw [Pi.zero_def, integral_zero]
    have hflip := (rademacherMeasure_preserving_flipAt (N := N) k).setIntegral_preimage_emb
      ⟨(rademacherFlipAt_involutive (N := N) k).injective,
        Measurable.of_discrete, fun _ _ ↦ .of_discrete⟩
      (rademacherNoise N k) s
    rw [rademacherFlipAt_preimage_eq hs] at hflip
    have hneg :
        ∫ ω in s, rademacherNoise N k (rademacherFlipAt (N := N) k ω) ∂rademacherMeasure N =
          -∫ ω in s, rademacherNoise N k ω ∂rademacherMeasure N := by
      rw [← integral_neg]
      refine setIntegral_congr_ae .of_discrete (ae_of_all _ fun ω _ ↦ ?_)
      simp only [rademacherNoise, rademacherFlipAt, Function.update_self]
      cases ω k <;> simp
    linarith
  · intro k
    have hsq : (fun ω ↦ (rademacherNoise N k ω) ^ 2) = 1 := by
      ext ω
      dsimp only [rademacherNoise, Pi.one_apply]
      cases ω k <;> norm_num
    rw [hsq]
    exact EventuallyEq.of_eq
      (condExp_const ((shiftedFiltration (rademacherFiltration N)).le k.castSucc) 1)

end RademacherWitness

end Papers.arxiv_2410_01749
