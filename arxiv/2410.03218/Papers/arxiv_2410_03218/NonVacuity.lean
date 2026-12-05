module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jihun Kim, Javad Lavaei, "Prevailing
   against Adversarial Noncentral Disturbances: Exact Recovery of Linear Systems with the
   $l_1$-norm Estimator", arXiv:2410.03218 (v1), https://arxiv.org/abs/2410.03218, DOI:
   https://doi.org/10.23919/ACC63710.2025.11107807. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2410_03218.ArbitraryDisturbances

/-!
# Intended-Domain Non-Vacuity Witnesses (`Theorem 2` and `Theorem 3`)

This module constructs concrete two-dimensional (`d = 2`) non-degenerate linear systems with
non-scalar stable system matrix `A^* = diag(1/2, 1/3)` on the infinite product Hilbert cube
`UniformSeqSpace`, proving that the joint hypotheses of `Theorem 2` (`signRestricted`) and
`Theorem 3` (`arbitrary`) are jointly inhabited and achieve finite-time exact recovery.

## Main declarations

* `Papers.arxiv_2410_03218.witnessMatrix2d`: non-zero, non-scalar stable `2 × 2` system matrix.
* `Papers.arxiv_2410_03218.signRestricted_nonvacuity_witness_2d`: joint non-vacuity witness for
  `Theorem 2` (`achievesFiniteTimeExactRecovery_signRestricted`).
* `Papers.arxiv_2410_03218.arbitrary_nonvacuity_witness_2d`: joint non-vacuity witness for
  `Theorem 3` (`achievesFiniteTimeExactRecovery_arbitrary`), strictly violating sign symmetry.

## Source correspondence

* Intended-domain consistency check for Assumptions 1–5 and Theorems 2–3 in Sections II–V of
  `ACC.tex` (arXiv:2410.03218v1).

## Formalization Notes

None.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter
open scoped ENNReal NNReal Matrix.Norms.L2Operator

namespace Papers.arxiv_2410_03218

section NonVacuityWitnesses

/-- A concrete non-zero, non-scalar `2 × 2` stable system matrix `A^* = diag(1/2, 1/3)`. -/
noncomputable def witnessMatrix2d : Matrix (Fin 2) (Fin 2) ℝ :=
  !![(1 / 2 : ℝ), 0; 0, (1 / 3 : ℝ)]

lemma witnessMatrix2d_ne_zero : witnessMatrix2d ≠ 0 := by
  intro h
  have h00 := congr_fun (congr_fun h 0) 0
  simp [witnessMatrix2d] at h00

lemma witnessMatrix2d_isStableMatrix : IsStableMatrix witnessMatrix2d := by
  have hop : ‖(Matrix.toEuclideanLin witnessMatrix2d).toContinuousLinearMap‖ ≤ 1 / 2 := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun x ↦ ?_
    have hsq : ‖(Matrix.toEuclideanLin witnessMatrix2d).toContinuousLinearMap x‖ ^ 2 ≤
        ((1 / 2 : ℝ) * ‖x‖) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, mul_pow, EuclideanSpace.norm_sq_eq]
      simp [Fin.sum_univ_two, Matrix.toLpLin_apply, dotProduct, witnessMatrix2d]
      nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
    have hnn1 : 0 ≤ ‖(Matrix.toEuclideanLin witnessMatrix2d).toContinuousLinearMap x‖ :=
      norm_nonneg _
    have hnn2 : 0 ≤ (1 / 2 : ℝ) * ‖x‖ := by positivity
    nlinarith
  change ‖(Matrix.toEuclideanLin witnessMatrix2d).toContinuousLinearMap‖ < 1
  linarith

/-- When `x0` is constant and `w k u = g k (u k)`, the canonical filtration at time `t` is
contained in the cylinder `σ`-algebra `σ{u_k : k < t}`. -/
private lemma canonicalFiltration_const_le_past {d : ℕ}
    {x0 : UniformSeqSpace → EuclideanSpace ℝ (Fin d)} (hx0 : Measurable x0)
    (hx0_const : ∃ c0, x0 = fun _ ↦ c0)
    {g : ℕ → StepUniformSpace → EuclideanSpace ℝ (Fin d)} (hg : ∀ k, Measurable (g k))
    (t : ℕ) :
    canonicalFiltration hx0 (fun k ↦ (hg k).comp (measurable_pi_apply k)) t ≤
      ⨆ k ∈ {k : ℕ | k < t},
        MeasurableSpace.comap (fun u : UniformSeqSpace ↦ u k) inferInstance := by
  refine sup_le ?_ ?_
  · obtain ⟨c0, rfl⟩ := hx0_const
    intro A hA
    rcases hA with ⟨B, _, rfl⟩
    by_cases hc : c0 ∈ B
    · have heq : (fun _ : UniformSeqSpace ↦ c0) ⁻¹' B = Set.univ := by ext; simp [hc]
      rw [heq]; exact MeasurableSet.univ
    · have heq : (fun _ : UniformSeqSpace ↦ c0) ⁻¹' B = ∅ := by ext; simp [hc]
      rw [heq]
      exact @MeasurableSet.empty UniformSeqSpace
        (⨆ k ∈ {k : ℕ | k < t}, MeasurableSpace.comap (fun u : UniformSeqSpace ↦ u k) inferInstance)
  · refine iSup₂_le fun k hk ↦ ?_
    have hcomap : MeasurableSpace.comap (fun u : UniformSeqSpace ↦ g k (u k)) inferInstance ≤
        MeasurableSpace.comap (fun u : UniformSeqSpace ↦ u k) inferInstance := by
      intro A hA
      rcases hA with ⟨B, hB, rfl⟩
      exact ⟨g k ⁻¹' B, hg k hB, rfl⟩
    exact hcomap.trans (le_iSup₂_of_le k hk le_rfl)

/-- Helper for `UniformSeqSpace`: for any filtration `ℱ` contained in `σ{u_k : k < t}`, the
conditional expectation under `condExpKernel uniformSeqMeasure (ℱ t) u₀` of any integrable
measurable step function `u ↦ φ (u t)` equals `∫ v, φ v ∂stepUniformMeasure` almost surely. -/
private lemma uniformSeqMeasure_condExpKernel_step_integral
    (ℱ : Filtration ℕ MeasurableSpace.pi) (t : ℕ)
    (hF_le : ℱ t ≤
      ⨆ k ∈ {k : ℕ | k < t},
        MeasurableSpace.comap (fun u : UniformSeqSpace ↦ u k) inferInstance)
    {φ : StepUniformSpace → ℝ} (hφ_m : Measurable φ) (hφ_nonneg : ∀ v, 0 ≤ φ v)
    (hφ_int : Integrable φ stepUniformMeasure) :
    ∀ᵐ u₀ ∂(uniformSeqMeasure.trim (ℱ.le t)),
      ∫ u, φ (u t) ∂(condExpKernel uniformSeqMeasure (ℱ t) u₀) =
      ∫ v, φ v ∂stepUniformMeasure := by
  have hfi : iIndepFun (fun k (u : UniformSeqSpace) ↦ u k) uniformSeqMeasure := by
    rw [uniformSeqMeasure_def]
    exact iIndepFun_infinitePi fun _ ↦ measurable_id
  have hdisj : Disjoint ({t} : Set ℕ) {k : ℕ | k < t} := by
    rw [Set.disjoint_left]
    intro k hk1 hk2
    simp only [Set.mem_singleton_iff, Set.mem_ofPred_eq] at hk1 hk2
    omega
  have hind_disj :=
    indep_iSup_of_disjoint (fun k ↦ (measurable_pi_apply k).comap_le) hfi hdisj
  rw [iSup_singleton] at hind_disj
  have hind_set : ∀ {A B : Set UniformSeqSpace},
      @MeasurableSet UniformSeqSpace
        (MeasurableSpace.comap (fun u : UniformSeqSpace ↦ u t) inferInstance) A →
      @MeasurableSet UniformSeqSpace (ℱ t) B →
      uniformSeqMeasure (A ∩ B) = uniformSeqMeasure A * uniformSeqMeasure B := by
    intro A B hA hB
    simpa using hind_disj A B (Set.mem_ofPred_eq.mpr hA) (Set.mem_ofPred_eq.mpr (hF_le B hB))
  have hmap_t : uniformSeqMeasure.map (fun u : UniformSeqSpace ↦ u t) = stepUniformMeasure :=
    (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ stepUniformMeasure) t).map_eq
  have hint_prod : Integrable (fun u : UniformSeqSpace ↦ φ (u t)) uniformSeqMeasure :=
    (hmap_t ▸ hφ_int).comp_measurable (measurable_pi_apply t)
  have hset_int : ∀ s, @MeasurableSet UniformSeqSpace (ℱ t) s →
      ∫ u in s, φ (u t) ∂uniformSeqMeasure =
      ∫ u in s, (∫ v, φ v ∂stepUniformMeasure) ∂uniformSeqMeasure := by
    intro s hs
    have hsimple : ∀ (g : SimpleFunc StepUniformSpace ℝ≥0∞),
        ∫⁻ u in s, g (u t) ∂uniformSeqMeasure =
        (∫⁻ v, g v ∂stepUniformMeasure) * uniformSeqMeasure s := by
      intro g
      refine SimpleFunc.induction (motive := fun g ↦
          ∫⁻ u in s, g (u t) ∂uniformSeqMeasure =
          (∫⁻ v, g v ∂stepUniformMeasure) * uniformSeqMeasure s) ?_ ?_ g
      · intro c A hA
        have hcomp_ind : (fun u : UniformSeqSpace ↦ (SimpleFunc.piecewise A hA
            (SimpleFunc.const StepUniformSpace c) (SimpleFunc.const StepUniformSpace 0)) (u t)) =
            {u : UniformSeqSpace | u t ∈ A}.indicator (fun _ ↦ c) := by
          ext u; by_cases hu : u t ∈ A <;> simp [hu]
        have hself_ind : (⇑(SimpleFunc.piecewise A hA
            (SimpleFunc.const StepUniformSpace c) (SimpleFunc.const StepUniformSpace 0))) =
            A.indicator (fun _ ↦ c) := by
          ext v; by_cases hv : v ∈ A <;> simp [hv]
        have hpre_m : @MeasurableSet UniformSeqSpace
            (MeasurableSpace.comap (fun u : UniformSeqSpace ↦ u t) inferInstance)
            {u : UniformSeqSpace | u t ∈ A} := ⟨A, hA, rfl⟩
        have hpre_meas : MeasurableSet {u : UniformSeqSpace | u t ∈ A} :=
          hA.preimage (measurable_pi_apply t)
        rw [hcomp_ind, hself_ind,
          lintegral_indicator_const hpre_meas c,
          lintegral_indicator_const hA c, Measure.restrict_apply hpre_meas,
          hind_set hpre_m hs, mul_assoc]
        congr 1
        rw [← hmap_t, Measure.map_apply (measurable_pi_apply t) hA]
        rfl
      · intro f g _ ihf ihg
        simp only [FunLike.coe_add, Pi.add_apply]
        rw [lintegral_add_left (f := fun u : UniformSeqSpace ↦ f (u t))
              (f.measurable.comp (measurable_pi_apply t)),
          lintegral_add_left (f := fun v : StepUniformSpace ↦ f v) f.measurable,
          ihf, ihg, add_mul]
    have hlin_indep : ∀ (f : StepUniformSpace → ℝ≥0∞), Measurable f →
        ∫⁻ u in s, f (u t) ∂uniformSeqMeasure =
        (∫⁻ v, f v ∂stepUniformMeasure) * uniformSeqMeasure s := by
      intro f hf
      have hsup_l : (fun u : UniformSeqSpace ↦ f (u t)) =
          fun u : UniformSeqSpace ↦ ⨆ n, (SimpleFunc.eapprox f n) (u t) := by
        ext u; exact (SimpleFunc.iSup_eapprox_apply hf (u t)).symm
      have hsup_r : f = fun v : StepUniformSpace ↦ ⨆ n, (SimpleFunc.eapprox f n) v := by
        ext v; exact (SimpleFunc.iSup_eapprox_apply hf v).symm
      rw [hsup_l]
      nth_rw 2 [hsup_r]
      rw [lintegral_iSup (f := fun n (u : UniformSeqSpace) ↦ (SimpleFunc.eapprox f n) (u t))
          (fun n ↦ (SimpleFunc.eapprox f n).measurable.comp (measurable_pi_apply t))
          (fun m n hmn u ↦ SimpleFunc.monotone_eapprox f hmn (u t)),
        lintegral_iSup (f := fun n (v : StepUniformSpace) ↦ (SimpleFunc.eapprox f n) v)
          (fun n ↦ (SimpleFunc.eapprox f n).measurable)
          (fun m n hmn v ↦ SimpleFunc.monotone_eapprox f hmn v),
        ENNReal.iSup_mul]
      exact iSup_congr fun n ↦ hsimple (SimpleFunc.eapprox f n)
    have h1 := integral_eq_lintegral_of_nonneg_ae (μ := uniformSeqMeasure.restrict s)
      (ae_of_all _ fun u : UniformSeqSpace ↦ hφ_nonneg (u t))
      (hφ_m.comp (measurable_pi_apply t)).aestronglyMeasurable
    have h2 := integral_eq_lintegral_of_nonneg_ae (μ := stepUniformMeasure)
      (ae_of_all _ hφ_nonneg) hφ_m.aestronglyMeasurable
    rw [h1, h2, hlin_indep (fun v ↦ ENNReal.ofReal (φ v)) (ENNReal.measurable_ofReal.comp hφ_m),
      ENNReal.toReal_mul, setIntegral_const, Measure.real, smul_eq_mul, mul_comm]
  have hm_int : Measurable[ℱ t]
      (fun u₀ ↦ ∫ u, φ (u t) ∂(condExpKernel uniformSeqMeasure (ℱ t) u₀)) :=
    ((hφ_m.comp (measurable_pi_apply t)).stronglyMeasurable.integral_condExpKernel
      (μ := uniformSeqMeasure) (m := ℱ t)).measurable
  have hae_u :
      (fun u₀ ↦ ∫ u, φ (u t) ∂(condExpKernel uniformSeqMeasure (ℱ t) u₀)) =ᵐ[uniformSeqMeasure]
      fun _ ↦ ∫ v, φ v ∂stepUniformMeasure := by
    refine ae_eq_of_forall_setIntegral_eq_of_sigmaFinite' (ℱ.le t)
      (fun s hs _ ↦ hint_prod.integral_condExpKernel.integrableOn)
      (fun s hs _ ↦ (integrable_const _).integrableOn)
      (fun s hs _ ↦ ?_)
      hm_int.aestronglyMeasurable stronglyMeasurable_const.aestronglyMeasurable
    rw [← setIntegral_congr_ae (ℱ.le t s hs)
        ((condExp_ae_eq_integral_condExpKernel (ℱ.le t) hint_prod).mono fun _ h _ ↦ h),
      setIntegral_condExp (ℱ.le t) hint_prod hs, hset_int s hs]
  let Bad : Set UniformSeqSpace :=
    {u₀ | ∫ u, φ (u t) ∂(condExpKernel uniformSeqMeasure (ℱ t) u₀) ≠
      ∫ v, φ v ∂stepUniformMeasure}
  have hBad_m : @MeasurableSet UniformSeqSpace (ℱ t) Bad := by
    have hpre : Bad = (fun u₀ ↦ ∫ u, φ (u t) ∂(condExpKernel uniformSeqMeasure (ℱ t) u₀)) ⁻¹'
        {∫ v, φ v ∂stepUniformMeasure}ᶜ := by
      ext u₀; simp [Bad]
    rw [hpre]
    exact hm_int (measurableSet_singleton _).compl
  rw [ae_iff, trim_measurableSet_eq (ℱ.le t) hBad_m, ← ae_iff]
  exact hae_u

/-- Concrete `d = 2` sign-symmetric adversarial attack step map on `StepUniformSpace`: takes
values `(1, 1)`, `(-1, -1)`, `(1, -1)`, `(-1, 1)` each with probability `1/8` and `(0, 0)` with
probability `1/2` (`p = 1/2`). -/
noncomputable def witnessSymmStep2d (v : StepUniformSpace) : EuclideanSpace ℝ (Fin 2) :=
  if v 0 ≤ 1 / 8 then WithLp.toLp 2 ![1, 1]
  else if v 0 ≤ 2 / 8 then WithLp.toLp 2 ![-1, -1]
  else if v 0 ≤ 3 / 8 then WithLp.toLp 2 ![1, -1]
  else if v 0 ≤ 4 / 8 then WithLp.toLp 2 ![-1, 1]
  else 0

lemma witnessSymmStep2d_measurable : Measurable witnessSymmStep2d := by
  have hcoord : Measurable (fun v : StepUniformSpace ↦ v 0) := measurable_pi_apply (0 : ℕ)
  refine Measurable.ite (measurableSet_Iic.preimage hcoord) measurable_const ?_
  refine Measurable.ite (measurableSet_Iic.preimage hcoord) measurable_const ?_
  refine Measurable.ite (measurableSet_Iic.preimage hcoord) measurable_const ?_
  exact Measurable.ite (measurableSet_Iic.preimage hcoord) measurable_const measurable_const

lemma witnessSymmStep2d_norm_le (v : StepUniformSpace) : ‖witnessSymmStep2d v‖ ≤ 2 := by
  have hnorm_pm : ∀ (a b : ℝ), |a| = 1 → |b| = 1 →
      ‖(WithLp.toLp 2 ![a, b] : EuclideanSpace ℝ (Fin 2))‖ ≤ 2 := by
    intro a b ha hb
    have hsq : ‖(WithLp.toLp 2 ![a, b] : EuclideanSpace ℝ (Fin 2))‖ ^ 2 = 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; change |a| ^ 2 + |b| ^ 2 = 2
      rw [ha, hb]; norm_num
    nlinarith [norm_nonneg (WithLp.toLp 2 ![a, b] : EuclideanSpace ℝ (Fin 2))]
  dsimp [witnessSymmStep2d]; split_ifs
  · exact hnorm_pm 1 1 (by norm_num) (by norm_num)
  · exact hnorm_pm (-1) (-1) (by norm_num) (by norm_num)
  · exact hnorm_pm 1 (-1) (by norm_num) (by norm_num)
  · exact hnorm_pm (-1) 1 (by norm_num) (by norm_num)
  · simp

/-- Non-vacuity witness for `Theorem 2`: on `UniformSeqSpace` with `d = 2` and the non-scalar
stable matrix `A^* = diag(1/2, 1/3)`, the sign-symmetric attack process
`w t u = witnessSymmStep2d (u t)` jointly satisfies Assumptions 1–5 (`p = 1/2`, `σ_w = 3`,
`lam = 1`) and achieves finite-time exact recovery. -/
theorem signRestricted_nonvacuity_witness_2d :
    let x0 : UniformSeqSpace → EuclideanSpace ℝ (Fin 2) := fun _ ↦ WithLp.toLp 2 ![1, -1]
    let w : ℕ → UniformSeqSpace → EuclideanSpace ℝ (Fin 2) := fun t u ↦ witnessSymmStep2d (u t)
    ∃ (hx0 : Measurable x0) (hw : ∀ t, Measurable (w t)),
      witnessMatrix2d ≠ 0 ∧
      IsStableMatrix witnessMatrix2d ∧
      HasBoundedCondPsi2 (canonicalFiltration hx0 hw) x0 w 3 uniformSeqMeasure ∧
      HasProbabilisticAttack (canonicalFiltration hx0 hw) w (1 / 2) uniformSeqMeasure ∧
      IsNonDegenerateAttack (canonicalFiltration hx0 hw) w (1 / 2) 1 uniformSeqMeasure ∧
      IsSignRestrictedAttack (canonicalFiltration hx0 hw) w w
        (fun _ _ ↦ WithLp.toLp 2 fun _ ↦ 1) uniformSeqMeasure ∧
      AchievesFiniteTimeExactRecovery witnessMatrix2d
        (stateSeq witnessMatrix2d x0 w) uniformSeqMeasure := by
  intro x0 w
  have hx0 : Measurable x0 := measurable_const
  have hw : ∀ t, Measurable (w t) := fun t ↦
    witnessSymmStep2d_measurable.comp (measurable_pi_apply t)
  have h_exp_four_ninths : Real.exp (4 / 9 : ℝ) ≤ 2 := by
    have h1 := Real.add_one_le_exp (-4 / 9 : ℝ)
    have h2 : Real.exp (-4 / 9 : ℝ) = (Real.exp (4 / 9 : ℝ))⁻¹ := by
      rw [← Real.exp_neg]; ring_nf
    rw [h2] at h1
    rw [le_inv_comm₀ (by norm_num) (Real.exp_pos _)] at h1
    linarith
  have hpsi2_const : ∀ (f : UniformSeqSpace → EuclideanSpace ℝ (Fin 2))
      (ν : Measure UniformSeqSpace) [IsProbabilityMeasure ν], Measurable f → (∀ u, ‖f u‖ ≤ 2) →
      IsSubgaussianVec f ν ∧ vecPsi2Norm f ν ≤ 3 := by
    intro f ν _ hfm hfb
    have hmem3 : ∀ y : EuclideanSpace ℝ (Fin 2), ‖y‖ ≤ 1 →
        (3 : ℝ) ∈ SubgaussianSet (fun u ↦ inner ℝ (f u) y) ν := by
      intro y hy
      refine ⟨by norm_num,
        ((continuous_id.inner (continuous_const (y := y))).measurable.comp
          hfm).aestronglyMeasurable,
        ?_, ?_⟩
      · refine (integrable_const (2 : ℝ)).mono'
          (Real.continuous_exp.measurable.comp
            ((((continuous_id.inner (continuous_const (y := y))).measurable.comp
              hfm).div_const 3).pow_const 2)).aestronglyMeasurable
          (ae_of_all _ fun u ↦ ?_)
        rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
        have habs : |inner ℝ (f u) y| ≤ 2 :=
          (abs_real_inner_le_norm (f u) y).trans
            ((mul_le_mul (hfb u) hy (norm_nonneg y) (by norm_num)).trans (by norm_num))
        have hsq2 : (inner ℝ (f u) y) ^ 2 ≤ 4 := by
          nlinarith [neg_abs_le (inner ℝ (f u) y), le_abs_self (inner ℝ (f u) y)]
        have hsq : (inner ℝ (f u) y / 3) ^ 2 ≤ 4 / 9 := by
          rw [div_pow]; norm_num; exact div_le_div_of_nonneg_right hsq2 (by norm_num)
        exact (Real.exp_le_exp.mpr hsq).trans h_exp_four_ninths
      · calc
          ∫ u, Real.exp ((inner ℝ (f u) y / 3) ^ 2) ∂ν
            ≤ ∫ _, (2 : ℝ) ∂ν := by
                refine integral_mono_of_nonneg (ae_of_all _ fun _ ↦ Real.exp_nonneg _)
                  (integrable_const 2) (ae_of_all _ fun u ↦ ?_)
                have habs : |inner ℝ (f u) y| ≤ 2 :=
                  (abs_real_inner_le_norm (f u) y).trans
                    ((mul_le_mul (hfb u) hy (norm_nonneg y) (by norm_num)).trans (by norm_num))
                have hsq2 : (inner ℝ (f u) y) ^ 2 ≤ 4 := by
                  nlinarith [neg_abs_le (inner ℝ (f u) y), le_abs_self (inner ℝ (f u) y)]
                have hsq : (inner ℝ (f u) y / 3) ^ 2 ≤ 4 / 9 := by
                  rw [div_pow]; norm_num; exact div_le_div_of_nonneg_right hsq2 (by norm_num)
                exact (Real.exp_le_exp.mpr hsq).trans h_exp_four_ninths
          _ = 2 := by rw [integral_const, probReal_univ, one_smul]
    refine ⟨fun x ↦ ?_, ?_⟩
    · by_cases hx : x = 0
      · subst hx; simp only [inner_zero_right]; exact isSubgaussian_zero
      · have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
        set u := ‖x‖⁻¹ • x
        have hu_norm : ‖u‖ ≤ 1 := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hx_pos),
            inv_mul_cancel₀ hx_pos.ne']
        have hlin : (fun ω ↦ inner ℝ (f ω) x) = fun ω ↦ ‖x‖ * inner ℝ (f ω) u := by
          ext ω; simp only [u, inner_smul_right]; rw [mul_inv_cancel_left₀ hx_pos.ne']
        rw [hlin]
        exact isSubgaussian_const_mul ‖x‖ ⟨3, hmem3 u hu_norm⟩
    · refine Real.sSup_le ?_ (by norm_num)
      rintro r ⟨y, hy, rfl⟩
      exact psi2Norm_le_of_mem (hmem3 y hy)
  have hx0_norm_le : ∀ u, ‖x0 u‖ ≤ 2 := fun _ ↦ by
    have hsq : ‖(WithLp.toLp 2 ![1, -1] : EuclideanSpace ℝ (Fin 2))‖ ^ 2 = 2 := by
      rw [EuclideanSpace.norm_sq_eq]; simp [Fin.sum_univ_two]; norm_num
    have hnn : 0 ≤ ‖(WithLp.toLp 2 ![1, -1] : EuclideanSpace ℝ (Fin 2))‖ := norm_nonneg _
    nlinarith
  have hpsi2 : HasBoundedCondPsi2 (canonicalFiltration hx0 hw) x0 w 3 uniformSeqMeasure :=
    ⟨by norm_num, (hpsi2_const x0 uniformSeqMeasure hx0 hx0_norm_le).1,
     (hpsi2_const x0 uniformSeqMeasure hx0 hx0_norm_le).2,
     fun t ↦ ae_of_all _ fun u₀ ↦
       hpsi2_const (w t) (condExpKernel uniformSeqMeasure ((canonicalFiltration hx0 hw) t) u₀)
         (hw t) (fun u ↦ witnessSymmStep2d_norm_le (u t))⟩
  have hstep_real : ∀ {S : Set StepUniformSpace} (hS : MeasurableSet S) (t : ℕ),
      ∀ᵐ u₀ ∂(uniformSeqMeasure.trim ((canonicalFiltration hx0 hw).le t)),
        (condExpKernel uniformSeqMeasure ((canonicalFiltration hx0 hw) t) u₀).real
          {u | u t ∈ S} = stepUniformMeasure.real S := by
    intro S hS t
    have hm_pre : MeasurableSet {u : UniformSeqSpace | u t ∈ S} :=
      hS.preimage (measurable_pi_apply t)
    have hstep_eq := uniformSeqMeasure_condExpKernel_step_integral (canonicalFiltration hx0 hw) t
      (canonicalFiltration_const_le_past hx0 ⟨_, rfl⟩ (fun _ ↦ witnessSymmStep2d_measurable) t)
      (measurable_const.indicator hS) (fun v ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) v)
      ((integrable_const (1 : ℝ)).indicator hS)
    filter_upwards [hstep_eq] with u₀ hu₀
    have hind_eq : (fun u : UniformSeqSpace ↦ S.indicator (fun _ ↦ (1 : ℝ)) (u t)) =
        {u : UniformSeqSpace | u t ∈ S}.indicator (fun _ ↦ (1 : ℝ)) := by
      ext u; by_cases h : u t ∈ S <;> simp [h]
    rw [hind_eq, integral_indicator hm_pre, setIntegral_const, Measure.real, smul_eq_mul, mul_one,
      integral_indicator hS, setIntegral_const, Measure.real, smul_eq_mul, mul_one] at hu₀
    exact hu₀
  have hIic_prob : ∀ {a : ℝ}, 0 ≤ a → a ≤ 1 →
      stepUniformMeasure.real {v : StepUniformSpace | v 0 ≤ a} = a := by
    intro a ha0 ha1
    have hm : MeasurableSet {v : StepUniformSpace | v 0 ≤ a} :=
      measurableSet_Iic.preimage (measurable_pi_apply 0)
    have hcompl := measureReal_add_measureReal_compl (μ := stepUniformMeasure) hm
    have hcompl_eq : {v : StepUniformSpace | v 0 ≤ a}ᶜ = {v : StepUniformSpace | a < v 0} := by
      ext v; simp
    rw [probReal_univ, hcompl_eq, stepUniformMeasure_coord_real_Ioi 0 ha0 ha1] at hcompl
    linarith
  have hp : HasProbabilisticAttack (canonicalFiltration hx0 hw) w (1 / 2) uniformSeqMeasure := by
    refine ⟨by norm_num, by norm_num, fun t ↦ ?_⟩
    have hset_eq : {u : UniformSeqSpace | w t u = 0} =
        {u : UniformSeqSpace | u t ∈ {v : StepUniformSpace | 4 / 8 < v 0}} := by
      ext u
      dsimp only [w, witnessSymmStep2d]
      simp only [Set.mem_ofPred_eq]
      split_ifs with h1 h2 h3 h4
      · exact ⟨fun hz ↦ absurd (congr_arg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) hz) (by simp),
          fun hgt ↦ by linarith⟩
      · exact ⟨fun hz ↦ absurd (congr_arg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) hz) (by simp),
          fun hgt ↦ by linarith⟩
      · exact ⟨fun hz ↦ absurd (congr_arg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) hz) (by simp),
          fun hgt ↦ by linarith⟩
      · exact ⟨fun hz ↦ absurd (congr_arg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) hz) (by simp),
          fun hgt ↦ by linarith⟩
      · exact ⟨fun _ ↦ lt_of_not_ge h4, fun _ ↦ rfl⟩
    have hmS : MeasurableSet {v : StepUniformSpace | (4 / 8 : ℝ) < v 0} :=
      measurableSet_Ioi.preimage (measurable_pi_apply 0)
    filter_upwards [hstep_real hmS t] with u₀ hu₀
    rw [hset_eq]
    change (condExpKernel uniformSeqMeasure ((canonicalFiltration hx0 hw) t) u₀).real
      {u | 4 / 8 < u t 0} = 1 - 1 / 2
    rw [hu₀]
    rw [stepUniformMeasure_coord_real_Ioi 0 (by norm_num) (by norm_num)]
    norm_num
  have hnd : IsNonDegenerateAttack (canonicalFiltration hx0 hw) w (1 / 2) 1 uniformSeqMeasure := by
    refine ⟨zero_lt_one, fun t x y ↦ ?_⟩
    let φ : StepUniformSpace → ℝ := fun v ↦
      if witnessSymmStep2d v ≠ 0 then (inner ℝ y (x + witnessSymmStep2d v)) ^ 2 else 0
    have hφ_m : Measurable φ :=
      Measurable.ite
        ((measurableSet_singleton (0 : EuclideanSpace ℝ (Fin 2))).compl.preimage
          witnessSymmStep2d_measurable)
        (((continuous_const.inner (continuous_const.add continuous_id)).measurable.comp
          witnessSymmStep2d_measurable).pow_const 2)
        measurable_const
    have hφ_int : Integrable φ stepUniformMeasure := by
      have hdom : Integrable (fun _ : StepUniformSpace ↦ (‖y‖ * (‖x‖ + 2)) ^ 2)
          stepUniformMeasure := integrable_const _
      refine hdom.mono' hφ_m.aestronglyMeasurable (ae_of_all _ fun v ↦ ?_)
      dsimp [φ]
      split_ifs with hne
      · rw [abs_zero]; positivity
      · rw [abs_of_nonneg (sq_nonneg _)]
        have habs : |inner ℝ y (x + witnessSymmStep2d v)| ≤ ‖y‖ * (‖x‖ + 2) :=
          (abs_real_inner_le_norm y _).trans
            (mul_le_mul_of_nonneg_left
              ((norm_add_le _ _).trans (add_le_add le_rfl (witnessSymmStep2d_norm_le v)))
              (norm_nonneg y))
        have hsq : (inner ℝ y (x + witnessSymmStep2d v)) ^ 2 ≤ (‖y‖ * (‖x‖ + 2)) ^ 2 := by
          nlinarith [neg_abs_le (inner ℝ y (x + witnessSymmStep2d v)),
            le_abs_self (inner ℝ y (x + witnessSymmStep2d v)),
            mul_nonneg (norm_nonneg y) (show 0 ≤ ‖x‖ + 2 by positivity)]
        exact hsq
    have hstep := uniformSeqMeasure_condExpKernel_step_integral (canonicalFiltration hx0 hw) t
      (canonicalFiltration_const_le_past hx0 ⟨_, rfl⟩ (fun _ ↦ witnessSymmStep2d_measurable) t)
      hφ_m (fun v ↦ by dsimp [φ]; split_ifs <;> positivity) hφ_int
    filter_upwards [hstep] with u₀ hu₀
    have hint_eq : ∫ u in {u | w t u ≠ 0}, (inner ℝ y (x + w t u)) ^ 2
        ∂(condExpKernel uniformSeqMeasure ((canonicalFiltration hx0 hw) t) u₀) =
        ∫ u, φ (u t) ∂(condExpKernel uniformSeqMeasure ((canonicalFiltration hx0 hw) t) u₀) := by
      have hm_ne : MeasurableSet {u : UniformSeqSpace | w t u ≠ 0} :=
        (measurableSet_singleton (0 : EuclideanSpace ℝ (Fin 2))).compl.preimage (hw t)
      rw [← integral_indicator hm_ne]
      congr 1
      ext u
      by_cases h : w t u ≠ 0 <;> simp [φ, w, h]
    rw [hint_eq, hu₀]
    let A1 : Set StepUniformSpace := {v | v 0 ≤ 1 / 8}
    let A2 : Set StepUniformSpace := {v | 1 / 8 < v 0 ∧ v 0 ≤ 2 / 8}
    let A3 : Set StepUniformSpace := {v | 2 / 8 < v 0 ∧ v 0 ≤ 3 / 8}
    let A4 : Set StepUniformSpace := {v | 3 / 8 < v 0 ∧ v 0 ≤ 4 / 8}
    let e1 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
    let e2 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-1, -1]
    let e3 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, -1]
    let e4 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-1, 1]
    have hA1_m : MeasurableSet A1 := measurableSet_Iic.preimage (measurable_pi_apply 0)
    have hA2_m : MeasurableSet A2 :=
      (measurableSet_Ioi.preimage (measurable_pi_apply 0)).inter
        (measurableSet_Iic.preimage (measurable_pi_apply 0))
    have hA3_m : MeasurableSet A3 :=
      (measurableSet_Ioi.preimage (measurable_pi_apply 0)).inter
        (measurableSet_Iic.preimage (measurable_pi_apply 0))
    have hA4_m : MeasurableSet A4 :=
      (measurableSet_Ioi.preimage (measurable_pi_apply 0)).inter
        (measurableSet_Iic.preimage (measurable_pi_apply 0))
    have hφ_ge :
        A1.indicator (fun _ ↦ (inner ℝ y (x + e1)) ^ 2) +
        (A2.indicator (fun _ ↦ (inner ℝ y (x + e2)) ^ 2) +
         (A3.indicator (fun _ ↦ (inner ℝ y (x + e3)) ^ 2) +
          A4.indicator (fun _ ↦ (inner ℝ y (x + e4)) ^ 2))) ≤ φ := by
      intro v
      by_cases h1 : v 0 ≤ 1 / 8
      · have hwv : witnessSymmStep2d v = e1 := by
          simp only [witnessSymmStep2d, e1, h1, ↓reduceIte]
        have hne : e1 ≠ 0 := fun hz ↦
          absurd (congr_arg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) hz) (by simp [e1])
        have hphi : φ v = (inner ℝ y (x + e1)) ^ 2 := by
          dsimp [φ]; rw [hwv, ite_eq_left]; exact fun h0 ↦ False.elim (hne h0)
        simp only [Pi.add_apply, hphi, Set.indicator_of_mem (s := A1) h1,
          Set.indicator_of_notMem (s := A2) (fun h : v ∈ A2 ↦ by linarith [h.1]),
          Set.indicator_of_notMem (s := A3) (fun h : v ∈ A3 ↦ by linarith [h.1]),
          Set.indicator_of_notMem (s := A4) (fun h : v ∈ A4 ↦ by linarith [h.1]), add_zero]
        exact le_rfl
      · by_cases h2 : v 0 ≤ 2 / 8
        · have hwv : witnessSymmStep2d v = e2 := by
            simp only [witnessSymmStep2d, e2, h1, h2, ↓reduceIte]
          have hne : e2 ≠ 0 := fun hz ↦
            absurd (congr_arg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) hz) (by simp [e2])
          have hphi : φ v = (inner ℝ y (x + e2)) ^ 2 := by
            dsimp [φ]; rw [hwv, ite_eq_left]; exact fun h0 ↦ False.elim (hne h0)
          simp only [Pi.add_apply, hphi, Set.indicator_of_notMem (s := A1) h1,
            Set.indicator_of_mem (s := A2) ⟨lt_of_not_ge h1, h2⟩,
            Set.indicator_of_notMem (s := A3) (fun h : v ∈ A3 ↦ by linarith [h.1]),
            Set.indicator_of_notMem (s := A4) (fun h : v ∈ A4 ↦ by linarith [h.1]),
            zero_add, add_zero]
          exact le_rfl
        · by_cases h3 : v 0 ≤ 3 / 8
          · have hwv : witnessSymmStep2d v = e3 := by
              simp only [witnessSymmStep2d, e3, h1, h2, h3, ↓reduceIte]
            have hne : e3 ≠ 0 := fun hz ↦
              absurd (congr_arg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) hz) (by simp [e3])
            have hphi : φ v = (inner ℝ y (x + e3)) ^ 2 := by
              dsimp [φ]; rw [hwv, ite_eq_left]; exact fun h0 ↦ False.elim (hne h0)
            simp only [Pi.add_apply, hphi, Set.indicator_of_notMem (s := A1) h1,
              Set.indicator_of_notMem (s := A2) (fun h : v ∈ A2 ↦ by linarith [h.2]),
              Set.indicator_of_mem (s := A3) ⟨lt_of_not_ge h2, h3⟩,
              Set.indicator_of_notMem (s := A4) (fun h : v ∈ A4 ↦ by linarith [h.1]),
              zero_add, add_zero]
            exact le_rfl
          · by_cases h4 : v 0 ≤ 4 / 8
            · have hwv : witnessSymmStep2d v = e4 := by
                simp only [witnessSymmStep2d, e4, h1, h2, h3, h4, ↓reduceIte]
              have hne : e4 ≠ 0 := fun hz ↦
                absurd (congr_arg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) hz) (by simp [e4])
              have hphi : φ v = (inner ℝ y (x + e4)) ^ 2 := by
                dsimp [φ]; rw [hwv, ite_eq_left]; exact fun h0 ↦ False.elim (hne h0)
              simp only [Pi.add_apply, hphi, Set.indicator_of_notMem (s := A1) h1,
                Set.indicator_of_notMem (s := A2) (fun h : v ∈ A2 ↦ by linarith [h.2]),
                Set.indicator_of_notMem (s := A3) (fun h : v ∈ A3 ↦ by linarith [h.2]),
                Set.indicator_of_mem (s := A4) ⟨lt_of_not_ge h3, h4⟩, zero_add]
              exact le_rfl
            · have hwv : witnessSymmStep2d v = 0 := by
                simp only [witnessSymmStep2d, h1, h2, h3, h4, ↓reduceIte]
              have hphi : φ v = 0 := by
                dsimp [φ]; rw [hwv, ite_eq_right]; exact fun h0 ↦ False.elim (h0 rfl)
              simp only [Pi.add_apply, hphi, Set.indicator_of_notMem (s := A1) h1,
                Set.indicator_of_notMem (s := A2) (fun h : v ∈ A2 ↦ by linarith [h.2]),
                Set.indicator_of_notMem (s := A3) (fun h : v ∈ A3 ↦ by linarith [h.2]),
                Set.indicator_of_notMem (s := A4) (fun h : v ∈ A4 ↦ by linarith [h.2]), add_zero]
              exact le_rfl
    have hI1 : Integrable (A1.indicator fun _ ↦ (inner ℝ y (x + e1)) ^ 2) stepUniformMeasure :=
      (integrable_const _).indicator hA1_m
    have hI2 : Integrable (A2.indicator fun _ ↦ (inner ℝ y (x + e2)) ^ 2) stepUniformMeasure :=
      (integrable_const _).indicator hA2_m
    have hI3 : Integrable (A3.indicator fun _ ↦ (inner ℝ y (x + e3)) ^ 2) stepUniformMeasure :=
      (integrable_const _).indicator hA3_m
    have hI4 : Integrable (A4.indicator fun _ ↦ (inner ℝ y (x + e4)) ^ 2) stepUniformMeasure :=
      (integrable_const _).indicator hA4_m
    have hmono :
        (∫ v, A1.indicator (fun _ ↦ (inner ℝ y (x + e1)) ^ 2) v ∂stepUniformMeasure) +
        ((∫ v, A2.indicator (fun _ ↦ (inner ℝ y (x + e2)) ^ 2) v ∂stepUniformMeasure) +
         ((∫ v, A3.indicator (fun _ ↦ (inner ℝ y (x + e3)) ^ 2) v ∂stepUniformMeasure) +
          (∫ v, A4.indicator (fun _ ↦ (inner ℝ y (x + e4)) ^ 2) v ∂stepUniformMeasure))) ≤
        ∫ v, φ v ∂stepUniformMeasure := by
      have hm0 := integral_mono (hI1.add (hI2.add (hI3.add hI4))) hφ_int hφ_ge
      have h1 : ∫ v, (A1.indicator (fun _ ↦ (inner ℝ y (x + e1)) ^ 2) +
          (A2.indicator (fun _ ↦ (inner ℝ y (x + e2)) ^ 2) +
           (A3.indicator (fun _ ↦ (inner ℝ y (x + e3)) ^ 2) +
            A4.indicator (fun _ ↦ (inner ℝ y (x + e4)) ^ 2)))) v ∂stepUniformMeasure =
          (∫ v, A1.indicator (fun _ ↦ (inner ℝ y (x + e1)) ^ 2) v ∂stepUniformMeasure) +
          ∫ v, (A2.indicator (fun _ ↦ (inner ℝ y (x + e2)) ^ 2) +
           (A3.indicator (fun _ ↦ (inner ℝ y (x + e3)) ^ 2) +
            A4.indicator (fun _ ↦ (inner ℝ y (x + e4)) ^ 2))) v ∂stepUniformMeasure :=
        integral_add hI1 (hI2.add (hI3.add hI4))
      have h2 : ∫ v, (A2.indicator (fun _ ↦ (inner ℝ y (x + e2)) ^ 2) +
          (A3.indicator (fun _ ↦ (inner ℝ y (x + e3)) ^ 2) +
           A4.indicator (fun _ ↦ (inner ℝ y (x + e4)) ^ 2))) v ∂stepUniformMeasure =
          (∫ v, A2.indicator (fun _ ↦ (inner ℝ y (x + e2)) ^ 2) v ∂stepUniformMeasure) +
          ∫ v, (A3.indicator (fun _ ↦ (inner ℝ y (x + e3)) ^ 2) +
           A4.indicator (fun _ ↦ (inner ℝ y (x + e4)) ^ 2)) v ∂stepUniformMeasure :=
        integral_add hI2 (hI3.add hI4)
      have h3 : ∫ v, (A3.indicator (fun _ ↦ (inner ℝ y (x + e3)) ^ 2) +
          A4.indicator (fun _ ↦ (inner ℝ y (x + e4)) ^ 2)) v ∂stepUniformMeasure =
          (∫ v, A3.indicator (fun _ ↦ (inner ℝ y (x + e3)) ^ 2) v ∂stepUniformMeasure) +
          (∫ v, A4.indicator (fun _ ↦ (inner ℝ y (x + e4)) ^ 2) v ∂stepUniformMeasure) :=
        integral_add hI3 hI4
      rw [h1, h2, h3] at hm0
      exact hm0
    rw [integral_indicator hA1_m, setIntegral_const, Measure.real, smul_eq_mul,
      integral_indicator hA2_m, setIntegral_const, Measure.real, smul_eq_mul,
      integral_indicator hA3_m, setIntegral_const, Measure.real, smul_eq_mul,
      integral_indicator hA4_m, setIntegral_const, Measure.real, smul_eq_mul] at hmono
    have hmeas_interval : ∀ {a b : ℝ}, 0 ≤ a → a ≤ b → b ≤ 1 →
        (stepUniformMeasure {v : StepUniformSpace | a < v 0 ∧ v 0 ≤ b}).toReal = b - a := by
      intro a b ha0 hab hb1
      have hsub : {v : StepUniformSpace | v 0 ≤ a} ⊆ {v : StepUniformSpace | v 0 ≤ b} :=
        fun _ hv ↦ hv.trans hab
      have hdiff : {v : StepUniformSpace | v 0 ≤ b} \ {v : StepUniformSpace | v 0 ≤ a} =
          {v : StepUniformSpace | a < v 0 ∧ v 0 ≤ b} := by
        ext v; simp [not_le, and_comm]
      have hmr := measureReal_sdiff (μ := stepUniformMeasure) hsub
        (measurableSet_Iic.preimage (measurable_pi_apply (0 : ℕ)))
      rw [hdiff, hIic_prob ha0 (hab.trans hb1), hIic_prob (ha0.trans hab) hb1] at hmr
      exact hmr
    have hm1 : (stepUniformMeasure A1).toReal = 1 / 8 :=
      hIic_prob (by norm_num) (by norm_num)
    have hm2 : (stepUniformMeasure A2).toReal = 1 / 8 := by
      have h := hmeas_interval (a := 1 / 8) (b := 2 / 8) (by norm_num) (by norm_num) (by norm_num)
      change (stepUniformMeasure {v : StepUniformSpace | 1 / 8 < v 0 ∧ v 0 ≤ 2 / 8}).toReal = 1 / 8
      linarith
    have hm3 : (stepUniformMeasure A3).toReal = 1 / 8 := by
      have h := hmeas_interval (a := 2 / 8) (b := 3 / 8) (by norm_num) (by norm_num) (by norm_num)
      change (stepUniformMeasure {v : StepUniformSpace | 2 / 8 < v 0 ∧ v 0 ≤ 3 / 8}).toReal = 1 / 8
      linarith
    have hm4 : (stepUniformMeasure A4).toReal = 1 / 8 := by
      have h := hmeas_interval (a := 3 / 8) (b := 4 / 8) (by norm_num) (by norm_num) (by norm_num)
      change (stepUniformMeasure {v : StepUniformSpace | 3 / 8 < v 0 ∧ v 0 ≤ 4 / 8}).toReal = 1 / 8
      linarith
    rw [hm1, hm2, hm3, hm4] at hmono
    have hquad : (1 / 2 : ℝ) * 1 ^ 2 * ‖y‖ ^ 2 ≤
        1 / 8 * (inner ℝ y (x + e1)) ^ 2 +
        (1 / 8 * (inner ℝ y (x + e2)) ^ 2 +
         (1 / 8 * (inner ℝ y (x + e3)) ^ 2 + 1 / 8 * (inner ℝ y (x + e4)) ^ 2)) := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp only [Real.norm_eq_abs, sq_abs]
      have hi1 : inner ℝ y (x + e1) = inner ℝ y x + (y 0 + y 1) := by
        rw [inner_add_right]; congr 1
        rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]; simp [e1]
      have hi2 : inner ℝ y (x + e2) = inner ℝ y x - (y 0 + y 1) := by
        rw [inner_add_right, sub_eq_add_neg]; congr 1
        rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]; simp [e2]; ring
      have hi3 : inner ℝ y (x + e3) = inner ℝ y x + (y 0 - y 1) := by
        rw [inner_add_right]; congr 1
        rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]; simp [e3]; ring
      have hi4 : inner ℝ y (x + e4) = inner ℝ y x - (y 0 - y 1) := by
        rw [inner_add_right, sub_eq_add_neg]; congr 1
        rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]; simp [e4]; ring
      rw [hi1, hi2, hi3, hi4]
      nlinarith [sq_nonneg (inner ℝ y x)]
    exact hquad.trans hmono
  have hsign : IsSignRestrictedAttack (canonicalFiltration hx0 hw) w w
      (fun _ _ ↦ WithLp.toLp 2 fun _ ↦ 1) uniformSeqMeasure := by
    refine ⟨fun t u ↦ by ext i; simp [hadamardProd_apply], fun _ _ _ ↦ zero_lt_one, fun t ↦ ?_⟩
    have hae_signs : ∀ᵐ u₀ ∂(uniformSeqMeasure.trim ((canonicalFiltration hx0 hw).le t)),
        ∀ i : Fin 2,
          (condExpKernel uniformSeqMeasure ((canonicalFiltration hx0 hw) t) u₀).real
            {u | 0 < w t u i} =
          (condExpKernel uniformSeqMeasure ((canonicalFiltration hx0 hw) t) u₀).real
            {u | w t u i < 0} := by
      refine ae_all_iff.mpr fun i ↦ ?_
      fin_cases i
      · change ∀ᵐ u₀ ∂(uniformSeqMeasure.trim ((canonicalFiltration hx0 hw).le t)),
          (condExpKernel uniformSeqMeasure ((canonicalFiltration hx0 hw) t) u₀).real
            {u | 0 < w t u 0} =
          (condExpKernel uniformSeqMeasure ((canonicalFiltration hx0 hw) t) u₀).real
            {u | w t u 0 < 0}
        have hpos_set : {u : UniformSeqSpace | 0 < w t u 0} =
            {u : UniformSeqSpace | u t ∈
              ({v : StepUniformSpace | v 0 ≤ 1 / 8} ∪
               {v : StepUniformSpace | 2 / 8 < v 0 ∧ v 0 ≤ 3 / 8})} := by
          ext u
          dsimp only [w, witnessSymmStep2d]
          simp only [Set.mem_ofPred_eq, Set.mem_union]
          split_ifs with h1 h2 h3 h4 <;>
            simp only [Fin.isValue, Matrix.cons_val_zero, zero_lt_one, Left.neg_pos_iff,
              PiLp.zero_apply, lt_self_iff_false, one_div, true_iff, false_iff,
              not_or, not_le, not_and] <;>
            norm_num at *
          · left; exact h1
          · exact ⟨h1, fun _ ↦ by linarith⟩
          · right; exact ⟨h2, h3⟩
          · exact ⟨h1, fun _ ↦ by linarith⟩
          · exact ⟨h1, fun _ ↦ by linarith⟩
        have hneg_set : {u : UniformSeqSpace | w t u 0 < 0} =
            {u : UniformSeqSpace | u t ∈
              ({v : StepUniformSpace | 1 / 8 < v 0 ∧ v 0 ≤ 2 / 8} ∪
               {v : StepUniformSpace | 3 / 8 < v 0 ∧ v 0 ≤ 4 / 8})} := by
          ext u
          dsimp only [w, witnessSymmStep2d]
          simp only [Set.mem_ofPred_eq, Set.mem_union]
          split_ifs with h1 h2 h3 h4 <;>
            simp only [Fin.isValue, Matrix.cons_val_zero, Left.neg_neg_iff, zero_lt_one,
              PiLp.zero_apply, lt_self_iff_false, one_div, true_iff, false_iff,
              not_or, not_and, not_le] <;>
            norm_num at *
          · exact ⟨fun _ ↦ by linarith, fun _ ↦ by linarith⟩
          · left; exact ⟨h1, h2⟩
          · exact ⟨fun _ ↦ by linarith, fun _ ↦ by linarith⟩
          · right; exact ⟨h3, h4⟩
          · exact ⟨fun _ ↦ by linarith, fun _ ↦ by linarith⟩
        have hmP : MeasurableSet
            ({v : StepUniformSpace | v 0 ≤ (1 / 8 : ℝ)} ∪
             {v : StepUniformSpace | (2 / 8 : ℝ) < v 0 ∧ v 0 ≤ (3 / 8 : ℝ)}) :=
          (measurableSet_Iic.preimage (measurable_pi_apply 0)).union
            ((measurableSet_Ioi.preimage (measurable_pi_apply 0)).inter
              (measurableSet_Iic.preimage (measurable_pi_apply 0)))
        have hmN : MeasurableSet
            ({v : StepUniformSpace | (1 / 8 : ℝ) < v 0 ∧ v 0 ≤ (2 / 8 : ℝ)} ∪
             {v : StepUniformSpace | (3 / 8 : ℝ) < v 0 ∧ v 0 ≤ (4 / 8 : ℝ)}) :=
          ((measurableSet_Ioi.preimage (measurable_pi_apply 0)).inter
            (measurableSet_Iic.preimage (measurable_pi_apply 0))).union
            ((measurableSet_Ioi.preimage (measurable_pi_apply 0)).inter
              (measurableSet_Iic.preimage (measurable_pi_apply 0)))
        filter_upwards [hstep_real hmP t, hstep_real hmN t] with u₀ hp_u hn_u
        rw [hpos_set, hneg_set, hp_u, hn_u]
        have hdisjP : Disjoint {v : StepUniformSpace | v 0 ≤ (1 / 8 : ℝ)}
            {v : StepUniformSpace | (2 / 8 : ℝ) < v 0 ∧ v 0 ≤ (3 / 8 : ℝ)} := by
          rw [Set.disjoint_left]; intro v h1 h2; simp only [Set.mem_ofPred_eq] at h1 h2; linarith
        have hdisjN : Disjoint {v : StepUniformSpace | (1 / 8 : ℝ) < v 0 ∧ v 0 ≤ (2 / 8 : ℝ)}
            {v : StepUniformSpace | (3 / 8 : ℝ) < v 0 ∧ v 0 ≤ (4 / 8 : ℝ)} := by
          rw [Set.disjoint_left]; intro v h1 h2; simp only [Set.mem_ofPred_eq] at h1 h2; linarith
        rw [measureReal_union hdisjP
            ((measurableSet_Ioi.preimage (measurable_pi_apply 0)).inter
              (measurableSet_Iic.preimage (measurable_pi_apply 0))),
          measureReal_union hdisjN
            ((measurableSet_Ioi.preimage (measurable_pi_apply 0)).inter
              (measurableSet_Iic.preimage (measurable_pi_apply 0)))]
        have hmeas_interval : ∀ {a b : ℝ}, 0 ≤ a → a ≤ b → b ≤ 1 →
            stepUniformMeasure.real {v : StepUniformSpace | a < v 0 ∧ v 0 ≤ b} = b - a := by
          intro a b ha0 hab hb1
          have hsub : {v : StepUniformSpace | v 0 ≤ a} ⊆ {v : StepUniformSpace | v 0 ≤ b} :=
            fun _ hv ↦ hv.trans hab
          have hdiff : {v : StepUniformSpace | v 0 ≤ b} \ {v : StepUniformSpace | v 0 ≤ a} =
              {v : StepUniformSpace | a < v 0 ∧ v 0 ≤ b} := by
            ext v; simp [not_le, and_comm]
          have hmr := measureReal_sdiff (μ := stepUniformMeasure) hsub
            (measurableSet_Iic.preimage (measurable_pi_apply (0 : ℕ)))
          rw [hdiff, hIic_prob ha0 (hab.trans hb1), hIic_prob (ha0.trans hab) hb1] at hmr
          exact hmr
        rw [hIic_prob (by norm_num) (by norm_num),
          hmeas_interval (by norm_num) (by norm_num) (by norm_num),
          hmeas_interval (by norm_num) (by norm_num) (by norm_num),
          hmeas_interval (by norm_num) (by norm_num) (by norm_num)]
        norm_num
      · change ∀ᵐ u₀ ∂(uniformSeqMeasure.trim ((canonicalFiltration hx0 hw).le t)),
          (condExpKernel uniformSeqMeasure ((canonicalFiltration hx0 hw) t) u₀).real
            {u | 0 < w t u 1} =
          (condExpKernel uniformSeqMeasure ((canonicalFiltration hx0 hw) t) u₀).real
            {u | w t u 1 < 0}
        have hpos_set : {u : UniformSeqSpace | 0 < w t u 1} =
            {u : UniformSeqSpace | u t ∈
              ({v : StepUniformSpace | v 0 ≤ 1 / 8} ∪
               {v : StepUniformSpace | 3 / 8 < v 0 ∧ v 0 ≤ 4 / 8})} := by
          ext u
          dsimp only [w, witnessSymmStep2d]
          simp only [Set.mem_ofPred_eq, Set.mem_union]
          split_ifs with h1 h2 h3 h4 <;>
            simp only [Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_fin_one,
              zero_lt_one, Left.neg_pos_iff, PiLp.zero_apply, lt_self_iff_false,
              one_div, true_iff, false_iff, not_or, not_le, not_and] <;>
            norm_num at *
          · left; exact h1
          · exact ⟨h1, fun _ ↦ by linarith⟩
          · exact ⟨h1, fun _ ↦ by linarith⟩
          · right; exact ⟨h3, h4⟩
          · exact ⟨h1, fun _ ↦ by linarith⟩
        have hneg_set : {u : UniformSeqSpace | w t u 1 < 0} =
            {u : UniformSeqSpace | u t ∈
              ({v : StepUniformSpace | 1 / 8 < v 0 ∧ v 0 ≤ 2 / 8} ∪
               {v : StepUniformSpace | 2 / 8 < v 0 ∧ v 0 ≤ 3 / 8})} := by
          ext u
          dsimp only [w, witnessSymmStep2d]
          simp only [Set.mem_ofPred_eq, Set.mem_union]
          split_ifs with h1 h2 h3 h4 <;>
            simp only [Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_fin_one,
              Left.neg_neg_iff, zero_lt_one, PiLp.zero_apply, lt_self_iff_false,
              one_div, true_iff, false_iff, not_or, not_and, not_le] <;>
            norm_num at *
          · exact ⟨fun _ ↦ by linarith, fun _ ↦ by linarith⟩
          · left; exact ⟨h1, h2⟩
          · right; exact ⟨h2, h3⟩
          · exact ⟨fun _ ↦ by linarith, fun _ ↦ by linarith⟩
          · exact ⟨fun _ ↦ by linarith, fun _ ↦ by linarith⟩
        have hmP : MeasurableSet
            ({v : StepUniformSpace | v 0 ≤ (1 / 8 : ℝ)} ∪
             {v : StepUniformSpace | (3 / 8 : ℝ) < v 0 ∧ v 0 ≤ (4 / 8 : ℝ)}) :=
          (measurableSet_Iic.preimage (measurable_pi_apply 0)).union
            ((measurableSet_Ioi.preimage (measurable_pi_apply 0)).inter
              (measurableSet_Iic.preimage (measurable_pi_apply 0)))
        have hmN : MeasurableSet
            ({v : StepUniformSpace | (1 / 8 : ℝ) < v 0 ∧ v 0 ≤ (2 / 8 : ℝ)} ∪
             {v : StepUniformSpace | (2 / 8 : ℝ) < v 0 ∧ v 0 ≤ (3 / 8 : ℝ)}) :=
          ((measurableSet_Ioi.preimage (measurable_pi_apply 0)).inter
            (measurableSet_Iic.preimage (measurable_pi_apply 0))).union
            ((measurableSet_Ioi.preimage (measurable_pi_apply 0)).inter
              (measurableSet_Iic.preimage (measurable_pi_apply 0)))
        filter_upwards [hstep_real hmP t, hstep_real hmN t] with u₀ hp_u hn_u
        rw [hpos_set, hneg_set, hp_u, hn_u]
        have hdisjP : Disjoint {v : StepUniformSpace | v 0 ≤ (1 / 8 : ℝ)}
            {v : StepUniformSpace | (3 / 8 : ℝ) < v 0 ∧ v 0 ≤ (4 / 8 : ℝ)} := by
          rw [Set.disjoint_left]; intro v h1 h2; simp only [Set.mem_ofPred_eq] at h1 h2; linarith
        have hdisjN : Disjoint {v : StepUniformSpace | (1 / 8 : ℝ) < v 0 ∧ v 0 ≤ (2 / 8 : ℝ)}
            {v : StepUniformSpace | (2 / 8 : ℝ) < v 0 ∧ v 0 ≤ (3 / 8 : ℝ)} := by
          rw [Set.disjoint_left]; intro v h1 h2; simp only [Set.mem_ofPred_eq] at h1 h2; linarith
        rw [measureReal_union hdisjP
            ((measurableSet_Ioi.preimage (measurable_pi_apply 0)).inter
              (measurableSet_Iic.preimage (measurable_pi_apply 0))),
          measureReal_union hdisjN
            ((measurableSet_Ioi.preimage (measurable_pi_apply 0)).inter
              (measurableSet_Iic.preimage (measurable_pi_apply 0)))]
        have hmeas_interval : ∀ {a b : ℝ}, 0 ≤ a → a ≤ b → b ≤ 1 →
            stepUniformMeasure.real {v : StepUniformSpace | a < v 0 ∧ v 0 ≤ b} = b - a := by
          intro a b ha0 hab hb1
          have hsub : {v : StepUniformSpace | v 0 ≤ a} ⊆ {v : StepUniformSpace | v 0 ≤ b} :=
            fun _ hv ↦ hv.trans hab
          have hdiff : {v : StepUniformSpace | v 0 ≤ b} \ {v : StepUniformSpace | v 0 ≤ a} =
              {v : StepUniformSpace | a < v 0 ∧ v 0 ≤ b} := by
            ext v; simp [not_le, and_comm]
          have hmr := measureReal_sdiff (μ := stepUniformMeasure) hsub
            (measurableSet_Iic.preimage (measurable_pi_apply (0 : ℕ)))
          rw [hdiff, hIic_prob ha0 (hab.trans hb1), hIic_prob (ha0.trans hab) hb1] at hmr
          exact hmr
        rw [hIic_prob (by norm_num) (by norm_num),
          hmeas_interval (by norm_num) (by norm_num) (by norm_num),
          hmeas_interval (by norm_num) (by norm_num) (by norm_num),
          hmeas_interval (by norm_num) (by norm_num) (by norm_num)]
        norm_num
    filter_upwards [hpsi2.2.2.2 t, hae_signs] with u₀ ⟨hsub, _⟩ hsigns
    exact ⟨hsub, hsigns⟩
  have hw_adapt : ∀ t, Measurable[(canonicalFiltration hx0 hw) (t + 1)] (w t) := fun t ↦
    (comap_measurable (w t)).mono
      (le_sup_of_le_right (le_iSup₂_of_le t (Nat.lt_succ_self t) le_rfl)) le_rfl
  exact ⟨hx0, hw, witnessMatrix2d_ne_zero, witnessMatrix2d_isStableMatrix,
    hpsi2, hp, hnd, hsign,
    achievesFiniteTimeExactRecovery_signRestricted witnessMatrix2d hx0 hw hw_adapt
      witnessMatrix2d_isStableMatrix hpsi2 hp hnd hsign⟩

/-- Concrete `d = 2` unidirectional positive adversarial attack step map on `StepUniformSpace`:
takes values `(1, 0)`, `(0, 1)`, `(1, 1)` each with probability `1/8` and `(0, 0)` with
probability `5/8` (`p = 3/8 < 1/2`), strictly violating sign symmetry (`Assumption 5`) while
satisfying all hypotheses of `Theorem 3`. -/
noncomputable def witnessUnidirStep2d (v : StepUniformSpace) : EuclideanSpace ℝ (Fin 2) :=
  if v 0 ≤ 1 / 8 then WithLp.toLp 2 ![1, 0]
  else if v 0 ≤ 2 / 8 then WithLp.toLp 2 ![0, 1]
  else if v 0 ≤ 3 / 8 then WithLp.toLp 2 ![1, 1]
  else 0

lemma witnessUnidirStep2d_measurable : Measurable witnessUnidirStep2d := by
  have hcoord : Measurable (fun v : StepUniformSpace ↦ v 0) := measurable_pi_apply (0 : ℕ)
  refine Measurable.ite (measurableSet_Iic.preimage hcoord) measurable_const ?_
  refine Measurable.ite (measurableSet_Iic.preimage hcoord) measurable_const ?_
  exact Measurable.ite (measurableSet_Iic.preimage hcoord) measurable_const measurable_const

lemma witnessUnidirStep2d_norm_le (v : StepUniformSpace) : ‖witnessUnidirStep2d v‖ ≤ 2 := by
  have hnorm_v : ∀ (a b : ℝ), |a| ≤ 1 → |b| ≤ 1 →
      ‖(WithLp.toLp 2 ![a, b] : EuclideanSpace ℝ (Fin 2))‖ ≤ 2 := by
    intro a b ha hb
    have hsq : ‖(WithLp.toLp 2 ![a, b] : EuclideanSpace ℝ (Fin 2))‖ ^ 2 ≤ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      change |a| ^ 2 + |b| ^ 2 ≤ 2
      nlinarith [sq_abs a, sq_abs b, abs_nonneg a, abs_nonneg b]
    have hnn : 0 ≤ ‖(WithLp.toLp 2 ![a, b] : EuclideanSpace ℝ (Fin 2))‖ := norm_nonneg _
    nlinarith
  dsimp [witnessUnidirStep2d]
  split_ifs
  · exact hnorm_v 1 0 (by norm_num) (by norm_num)
  · exact hnorm_v 0 1 (by norm_num) (by norm_num)
  · exact hnorm_v 1 1 (by norm_num) (by norm_num)
  · simp

/-- Non-vacuity witness for `Theorem 3`: on `UniformSeqSpace` with `d = 2` and the non-scalar
stable matrix `A^* = diag(1/2, 1/3)`, the unidirectional positive attack
`w t u = witnessUnidirStep2d (u t)` jointly satisfies Assumptions 1, 2, 3 (`p = 3/8 < 1/2`),
and 4 (`lam = 1 / (2√3)`), and achieves finite-time exact recovery. -/
theorem arbitrary_nonvacuity_witness_2d :
    let x0 : UniformSeqSpace → EuclideanSpace ℝ (Fin 2) := fun _ ↦ WithLp.toLp 2 ![1, -1]
    let w : ℕ → UniformSeqSpace → EuclideanSpace ℝ (Fin 2) := fun t u ↦ witnessUnidirStep2d (u t)
    ∃ (hx0 : Measurable x0) (hw : ∀ t, Measurable (w t)),
      witnessMatrix2d ≠ 0 ∧
      IsStableMatrix witnessMatrix2d ∧
      HasBoundedCondPsi2 (canonicalFiltration hx0 hw) x0 w 3 uniformSeqMeasure ∧
      HasProbabilisticAttack (canonicalFiltration hx0 hw) w (3 / 8) uniformSeqMeasure ∧
      IsNonDegenerateAttack (canonicalFiltration hx0 hw) w (3 / 8)
        (1 / (2 * Real.sqrt 3)) uniformSeqMeasure ∧
      AchievesFiniteTimeExactRecovery witnessMatrix2d
        (stateSeq witnessMatrix2d x0 w) uniformSeqMeasure := by
  intro x0 w
  have hx0 : Measurable x0 := measurable_const
  have hw : ∀ t, Measurable (w t) := fun t ↦
    witnessUnidirStep2d_measurable.comp (measurable_pi_apply t)
  have h_exp_four_ninths : Real.exp (4 / 9 : ℝ) ≤ 2 := by
    have h1 := Real.add_one_le_exp (-4 / 9 : ℝ)
    have h2 : Real.exp (-4 / 9 : ℝ) = (Real.exp (4 / 9 : ℝ))⁻¹ := by
      rw [← Real.exp_neg]; ring_nf
    rw [h2] at h1
    rw [le_inv_comm₀ (by norm_num) (Real.exp_pos _)] at h1
    linarith
  have hpsi2_const : ∀ (f : UniformSeqSpace → EuclideanSpace ℝ (Fin 2))
      (ν : Measure UniformSeqSpace) [IsProbabilityMeasure ν], Measurable f → (∀ u, ‖f u‖ ≤ 2) →
      IsSubgaussianVec f ν ∧ vecPsi2Norm f ν ≤ 3 := by
    intro f ν _ hfm hfb
    have hmem3 : ∀ y : EuclideanSpace ℝ (Fin 2), ‖y‖ ≤ 1 →
        (3 : ℝ) ∈ SubgaussianSet (fun u ↦ inner ℝ (f u) y) ν := by
      intro y hy
      refine ⟨by norm_num,
        ((continuous_id.inner (continuous_const (y := y))).measurable.comp
          hfm).aestronglyMeasurable,
        ?_, ?_⟩
      · refine (integrable_const (2 : ℝ)).mono'
          (Real.continuous_exp.measurable.comp
            ((((continuous_id.inner (continuous_const (y := y))).measurable.comp
              hfm).div_const 3).pow_const 2)).aestronglyMeasurable
          (ae_of_all _ fun u ↦ ?_)
        rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
        have habs : |inner ℝ (f u) y| ≤ 2 :=
          (abs_real_inner_le_norm (f u) y).trans
            ((mul_le_mul (hfb u) hy (norm_nonneg y) (by norm_num)).trans (by norm_num))
        have hsq2 : (inner ℝ (f u) y) ^ 2 ≤ 4 := by
          nlinarith [neg_abs_le (inner ℝ (f u) y), le_abs_self (inner ℝ (f u) y)]
        have hsq : (inner ℝ (f u) y / 3) ^ 2 ≤ 4 / 9 := by
          rw [div_pow]; norm_num; exact div_le_div_of_nonneg_right hsq2 (by norm_num)
        exact (Real.exp_le_exp.mpr hsq).trans h_exp_four_ninths
      · calc
          ∫ u, Real.exp ((inner ℝ (f u) y / 3) ^ 2) ∂ν
            ≤ ∫ _, (2 : ℝ) ∂ν := by
                refine integral_mono_of_nonneg (ae_of_all _ fun _ ↦ Real.exp_nonneg _)
                  (integrable_const 2) (ae_of_all _ fun u ↦ ?_)
                have habs : |inner ℝ (f u) y| ≤ 2 :=
                  (abs_real_inner_le_norm (f u) y).trans
                    ((mul_le_mul (hfb u) hy (norm_nonneg y) (by norm_num)).trans (by norm_num))
                have hsq2 : (inner ℝ (f u) y) ^ 2 ≤ 4 := by
                  nlinarith [neg_abs_le (inner ℝ (f u) y), le_abs_self (inner ℝ (f u) y)]
                have hsq : (inner ℝ (f u) y / 3) ^ 2 ≤ 4 / 9 := by
                  rw [div_pow]; norm_num; exact div_le_div_of_nonneg_right hsq2 (by norm_num)
                exact (Real.exp_le_exp.mpr hsq).trans h_exp_four_ninths
          _ = 2 := by rw [integral_const, probReal_univ, one_smul]
    refine ⟨fun x ↦ ?_, ?_⟩
    · by_cases hx : x = 0
      · subst hx; simp only [inner_zero_right]; exact isSubgaussian_zero
      · have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
        set u := ‖x‖⁻¹ • x
        have hu_norm : ‖u‖ ≤ 1 := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hx_pos),
            inv_mul_cancel₀ hx_pos.ne']
        have hlin : (fun ω ↦ inner ℝ (f ω) x) = fun ω ↦ ‖x‖ * inner ℝ (f ω) u := by
          ext ω; simp only [u, inner_smul_right]; rw [mul_inv_cancel_left₀ hx_pos.ne']
        rw [hlin]
        exact isSubgaussian_const_mul ‖x‖ ⟨3, hmem3 u hu_norm⟩
    · refine Real.sSup_le ?_ (by norm_num)
      rintro r ⟨y, hy, rfl⟩
      exact psi2Norm_le_of_mem (hmem3 y hy)
  have hx0_norm_le : ∀ u, ‖x0 u‖ ≤ 2 := fun _ ↦ by
    have hsq : ‖(WithLp.toLp 2 ![1, -1] : EuclideanSpace ℝ (Fin 2))‖ ^ 2 = 2 := by
      rw [EuclideanSpace.norm_sq_eq]; simp [Fin.sum_univ_two]; norm_num
    have hnn : 0 ≤ ‖(WithLp.toLp 2 ![1, -1] : EuclideanSpace ℝ (Fin 2))‖ := norm_nonneg _
    nlinarith
  have hpsi2 : HasBoundedCondPsi2 (canonicalFiltration hx0 hw) x0 w 3 uniformSeqMeasure :=
    ⟨by norm_num, (hpsi2_const x0 uniformSeqMeasure hx0 hx0_norm_le).1,
     (hpsi2_const x0 uniformSeqMeasure hx0 hx0_norm_le).2,
     fun t ↦ ae_of_all _ fun u₀ ↦
       hpsi2_const (w t) (condExpKernel uniformSeqMeasure ((canonicalFiltration hx0 hw) t) u₀)
         (hw t) (fun u ↦ witnessUnidirStep2d_norm_le (u t))⟩
  have hstep_real : ∀ {S : Set StepUniformSpace} (hS : MeasurableSet S) (t : ℕ),
      ∀ᵐ u₀ ∂(uniformSeqMeasure.trim ((canonicalFiltration hx0 hw).le t)),
        (condExpKernel uniformSeqMeasure ((canonicalFiltration hx0 hw) t) u₀).real
          {u | u t ∈ S} = stepUniformMeasure.real S := by
    intro S hS t
    have hm_pre : MeasurableSet {u : UniformSeqSpace | u t ∈ S} :=
      hS.preimage (measurable_pi_apply t)
    have hstep_eq := uniformSeqMeasure_condExpKernel_step_integral (canonicalFiltration hx0 hw) t
      (canonicalFiltration_const_le_past hx0 ⟨_, rfl⟩ (fun _ ↦ witnessUnidirStep2d_measurable) t)
      (measurable_const.indicator hS) (fun v ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) v)
      ((integrable_const (1 : ℝ)).indicator hS)
    filter_upwards [hstep_eq] with u₀ hu₀
    have hind_eq : (fun u : UniformSeqSpace ↦ S.indicator (fun _ ↦ (1 : ℝ)) (u t)) =
        {u : UniformSeqSpace | u t ∈ S}.indicator (fun _ ↦ (1 : ℝ)) := by
      ext u; by_cases h : u t ∈ S <;> simp [h]
    rw [hind_eq, integral_indicator hm_pre, setIntegral_const, Measure.real, smul_eq_mul, mul_one,
      integral_indicator hS, setIntegral_const, Measure.real, smul_eq_mul, mul_one] at hu₀
    exact hu₀
  have hIic_prob : ∀ {a : ℝ}, 0 ≤ a → a ≤ 1 →
      stepUniformMeasure.real {v : StepUniformSpace | v 0 ≤ a} = a := by
    intro a ha0 ha1
    have hm : MeasurableSet {v : StepUniformSpace | v 0 ≤ a} :=
      measurableSet_Iic.preimage (measurable_pi_apply 0)
    have hcompl := measureReal_add_measureReal_compl (μ := stepUniformMeasure) hm
    have hcompl_eq : {v : StepUniformSpace | v 0 ≤ a}ᶜ = {v : StepUniformSpace | a < v 0} := by
      ext v; simp
    rw [probReal_univ, hcompl_eq, stepUniformMeasure_coord_real_Ioi 0 ha0 ha1] at hcompl
    linarith
  have hp : HasProbabilisticAttack (canonicalFiltration hx0 hw) w (3 / 8) uniformSeqMeasure := by
    refine ⟨by norm_num, by norm_num, fun t ↦ ?_⟩
    have hset_eq : {u : UniformSeqSpace | w t u = 0} =
        {u : UniformSeqSpace | u t ∈ {v : StepUniformSpace | 3 / 8 < v 0}} := by
      ext u
      dsimp only [w, witnessUnidirStep2d]
      simp only [Set.mem_ofPred_eq]
      split_ifs with h1 h2 h3
      · exact ⟨fun hz ↦ absurd (congr_arg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) hz) (by simp),
          fun hgt ↦ by linarith⟩
      · exact ⟨fun hz ↦ absurd (congr_arg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1) hz) (by simp),
          fun hgt ↦ by linarith⟩
      · exact ⟨fun hz ↦ absurd (congr_arg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) hz) (by simp),
          fun hgt ↦ by linarith⟩
      · exact ⟨fun _ ↦ lt_of_not_ge h3, fun _ ↦ rfl⟩
    have hmS : MeasurableSet {v : StepUniformSpace | (3 / 8 : ℝ) < v 0} :=
      measurableSet_Ioi.preimage (measurable_pi_apply 0)
    filter_upwards [hstep_real hmS t] with u₀ hu₀
    rw [hset_eq]
    change (condExpKernel uniformSeqMeasure ((canonicalFiltration hx0 hw) t) u₀).real
      {u | 3 / 8 < u t 0} = 1 - 3 / 8
    rw [hu₀]
    rw [stepUniformMeasure_coord_real_Ioi 0 (by norm_num) (by norm_num)]
  have hnd : IsNonDegenerateAttack (canonicalFiltration hx0 hw) w (3 / 8)
      (1 / (2 * Real.sqrt 3)) uniformSeqMeasure := by
    refine ⟨by positivity, fun t x y ↦ ?_⟩
    let φ : StepUniformSpace → ℝ := fun v ↦
      if witnessUnidirStep2d v ≠ 0 then (inner ℝ y (x + witnessUnidirStep2d v)) ^ 2 else 0
    have hφ_m : Measurable φ :=
      Measurable.ite
        ((measurableSet_singleton (0 : EuclideanSpace ℝ (Fin 2))).compl.preimage
          witnessUnidirStep2d_measurable)
        (((continuous_const.inner (continuous_const.add continuous_id)).measurable.comp
          witnessUnidirStep2d_measurable).pow_const 2)
        measurable_const
    have hφ_int : Integrable φ stepUniformMeasure := by
      have hdom : Integrable (fun _ : StepUniformSpace ↦ (‖y‖ * (‖x‖ + 2)) ^ 2)
          stepUniformMeasure := integrable_const _
      refine hdom.mono' hφ_m.aestronglyMeasurable (ae_of_all _ fun v ↦ ?_)
      dsimp [φ]
      split_ifs with hne
      · rw [abs_zero]; positivity
      · rw [abs_of_nonneg (sq_nonneg _)]
        have habs : |inner ℝ y (x + witnessUnidirStep2d v)| ≤ ‖y‖ * (‖x‖ + 2) :=
          (abs_real_inner_le_norm y _).trans
            (mul_le_mul_of_nonneg_left
              ((norm_add_le _ _).trans (add_le_add le_rfl (witnessUnidirStep2d_norm_le v)))
              (norm_nonneg y))
        have hsq : (inner ℝ y (x + witnessUnidirStep2d v)) ^ 2 ≤ (‖y‖ * (‖x‖ + 2)) ^ 2 := by
          nlinarith [neg_abs_le (inner ℝ y (x + witnessUnidirStep2d v)),
            le_abs_self (inner ℝ y (x + witnessUnidirStep2d v)),
            mul_nonneg (norm_nonneg y) (show 0 ≤ ‖x‖ + 2 by positivity)]
        exact hsq
    have hstep := uniformSeqMeasure_condExpKernel_step_integral (canonicalFiltration hx0 hw) t
      (canonicalFiltration_const_le_past hx0 ⟨_, rfl⟩ (fun _ ↦ witnessUnidirStep2d_measurable) t)
      hφ_m (fun v ↦ by dsimp [φ]; split_ifs <;> positivity) hφ_int
    filter_upwards [hstep] with u₀ hu₀
    have hint_eq : ∫ u in {u | w t u ≠ 0}, (inner ℝ y (x + w t u)) ^ 2
        ∂(condExpKernel uniformSeqMeasure ((canonicalFiltration hx0 hw) t) u₀) =
        ∫ u, φ (u t) ∂(condExpKernel uniformSeqMeasure ((canonicalFiltration hx0 hw) t) u₀) := by
      have hm_ne : MeasurableSet {u : UniformSeqSpace | w t u ≠ 0} :=
        (measurableSet_singleton (0 : EuclideanSpace ℝ (Fin 2))).compl.preimage (hw t)
      rw [← integral_indicator hm_ne]
      congr 1
      ext u
      by_cases h : w t u ≠ 0 <;> simp [φ, w, h]
    rw [hint_eq, hu₀]
    let A1 : Set StepUniformSpace := {v | v 0 ≤ 1 / 8}
    let A2 : Set StepUniformSpace := {v | 1 / 8 < v 0 ∧ v 0 ≤ 2 / 8}
    let A3 : Set StepUniformSpace := {v | 2 / 8 < v 0 ∧ v 0 ≤ 3 / 8}
    let e1 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    let e2 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
    let e3 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
    have hA1_m : MeasurableSet A1 := measurableSet_Iic.preimage (measurable_pi_apply 0)
    have hA2_m : MeasurableSet A2 :=
      (measurableSet_Ioi.preimage (measurable_pi_apply 0)).inter
        (measurableSet_Iic.preimage (measurable_pi_apply 0))
    have hA3_m : MeasurableSet A3 :=
      (measurableSet_Ioi.preimage (measurable_pi_apply 0)).inter
        (measurableSet_Iic.preimage (measurable_pi_apply 0))
    have hφ_ge :
        A1.indicator (fun _ ↦ (inner ℝ y (x + e1)) ^ 2) +
        (A2.indicator (fun _ ↦ (inner ℝ y (x + e2)) ^ 2) +
         A3.indicator (fun _ ↦ (inner ℝ y (x + e3)) ^ 2)) ≤ φ := by
      intro v
      by_cases h1 : v 0 ≤ 1 / 8
      · have hwv : witnessUnidirStep2d v = e1 := by
          simp only [witnessUnidirStep2d, e1, h1, ↓reduceIte]
        have hne : e1 ≠ 0 := fun hz ↦
          absurd (congr_arg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) hz) (by simp [e1])
        have hphi : φ v = (inner ℝ y (x + e1)) ^ 2 := by
          dsimp [φ]; rw [hwv, ite_eq_left]; exact fun h0 ↦ False.elim (hne h0)
        simp only [Pi.add_apply, hphi, Set.indicator_of_mem (s := A1) h1,
          Set.indicator_of_notMem (s := A2) (fun h : v ∈ A2 ↦ by linarith [h.1]),
          Set.indicator_of_notMem (s := A3) (fun h : v ∈ A3 ↦ by linarith [h.1]), add_zero]
        exact le_rfl
      · by_cases h2 : v 0 ≤ 2 / 8
        · have hwv : witnessUnidirStep2d v = e2 := by
            simp only [witnessUnidirStep2d, e2, h1, h2, ↓reduceIte]
          have hne : e2 ≠ 0 := fun hz ↦
            absurd (congr_arg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1) hz) (by simp [e2])
          have hphi : φ v = (inner ℝ y (x + e2)) ^ 2 := by
            dsimp [φ]; rw [hwv, ite_eq_left]; exact fun h0 ↦ False.elim (hne h0)
          simp only [Pi.add_apply, hphi, Set.indicator_of_notMem (s := A1) h1,
            Set.indicator_of_mem (s := A2) ⟨lt_of_not_ge h1, h2⟩,
            Set.indicator_of_notMem (s := A3) (fun h : v ∈ A3 ↦ by linarith [h.1]),
            zero_add, add_zero]
          exact le_rfl
        · by_cases h3 : v 0 ≤ 3 / 8
          · have hwv : witnessUnidirStep2d v = e3 := by
              simp only [witnessUnidirStep2d, e3, h1, h2, h3, ↓reduceIte]
            have hne : e3 ≠ 0 := fun hz ↦
              absurd (congr_arg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) hz) (by simp [e3])
            have hphi : φ v = (inner ℝ y (x + e3)) ^ 2 := by
              dsimp [φ]; rw [hwv, ite_eq_left]; exact fun h0 ↦ False.elim (hne h0)
            simp only [Pi.add_apply, hphi, Set.indicator_of_notMem (s := A1) h1,
              Set.indicator_of_notMem (s := A2) (fun h : v ∈ A2 ↦ by linarith [h.2]),
              Set.indicator_of_mem (s := A3) ⟨lt_of_not_ge h2, h3⟩, zero_add]
            exact le_rfl
          · have hwv : witnessUnidirStep2d v = 0 := by
              simp only [witnessUnidirStep2d, h1, h2, h3, ↓reduceIte]
            have hphi : φ v = 0 := by
              dsimp [φ]; rw [hwv, ite_eq_right]; exact fun h0 ↦ False.elim (h0 rfl)
            simp only [Pi.add_apply, hphi, Set.indicator_of_notMem (s := A1) h1,
              Set.indicator_of_notMem (s := A2) (fun h : v ∈ A2 ↦ by linarith [h.2]),
              Set.indicator_of_notMem (s := A3) (fun h : v ∈ A3 ↦ by linarith [h.2]), add_zero]
            exact le_rfl
    have hI1 : Integrable (A1.indicator fun _ ↦ (inner ℝ y (x + e1)) ^ 2) stepUniformMeasure :=
      (integrable_const _).indicator hA1_m
    have hI2 : Integrable (A2.indicator fun _ ↦ (inner ℝ y (x + e2)) ^ 2) stepUniformMeasure :=
      (integrable_const _).indicator hA2_m
    have hI3 : Integrable (A3.indicator fun _ ↦ (inner ℝ y (x + e3)) ^ 2) stepUniformMeasure :=
      (integrable_const _).indicator hA3_m
    have hmono :
        (∫ v, A1.indicator (fun _ ↦ (inner ℝ y (x + e1)) ^ 2) v ∂stepUniformMeasure) +
        ((∫ v, A2.indicator (fun _ ↦ (inner ℝ y (x + e2)) ^ 2) v ∂stepUniformMeasure) +
         (∫ v, A3.indicator (fun _ ↦ (inner ℝ y (x + e3)) ^ 2) v ∂stepUniformMeasure)) ≤
        ∫ v, φ v ∂stepUniformMeasure := by
      have hm0 := integral_mono (hI1.add (hI2.add hI3)) hφ_int hφ_ge
      have hadd1 : ∫ v, (A1.indicator (fun _ ↦ (inner ℝ y (x + e1)) ^ 2) +
          (A2.indicator (fun _ ↦ (inner ℝ y (x + e2)) ^ 2) +
           A3.indicator (fun _ ↦ (inner ℝ y (x + e3)) ^ 2))) v ∂stepUniformMeasure =
          (∫ v, A1.indicator (fun _ ↦ (inner ℝ y (x + e1)) ^ 2) v ∂stepUniformMeasure) +
          ∫ v, (A2.indicator (fun _ ↦ (inner ℝ y (x + e2)) ^ 2) +
           A3.indicator (fun _ ↦ (inner ℝ y (x + e3)) ^ 2)) v ∂stepUniformMeasure :=
        integral_add hI1 (hI2.add hI3)
      have hadd2 : ∫ v, (A2.indicator (fun _ ↦ (inner ℝ y (x + e2)) ^ 2) +
          A3.indicator (fun _ ↦ (inner ℝ y (x + e3)) ^ 2)) v ∂stepUniformMeasure =
          (∫ v, A2.indicator (fun _ ↦ (inner ℝ y (x + e2)) ^ 2) v ∂stepUniformMeasure) +
          (∫ v, A3.indicator (fun _ ↦ (inner ℝ y (x + e3)) ^ 2) v ∂stepUniformMeasure) :=
        integral_add hI2 hI3
      linarith
    rw [integral_indicator hA1_m, setIntegral_const, Measure.real, smul_eq_mul,
      integral_indicator hA2_m, setIntegral_const, Measure.real, smul_eq_mul,
      integral_indicator hA3_m, setIntegral_const, Measure.real, smul_eq_mul] at hmono
    have hmeas_interval : ∀ {a b : ℝ}, 0 ≤ a → a ≤ b → b ≤ 1 →
        (stepUniformMeasure {v : StepUniformSpace | a < v 0 ∧ v 0 ≤ b}).toReal = b - a := by
      intro a b ha0 hab hb1
      have hsub : {v : StepUniformSpace | v 0 ≤ a} ⊆ {v : StepUniformSpace | v 0 ≤ b} :=
        fun _ hv ↦ hv.trans hab
      have hdiff : {v : StepUniformSpace | v 0 ≤ b} \ {v : StepUniformSpace | v 0 ≤ a} =
          {v : StepUniformSpace | a < v 0 ∧ v 0 ≤ b} := by
        ext v; simp [not_le, and_comm]
      have hmr := measureReal_sdiff (μ := stepUniformMeasure) hsub
        (measurableSet_Iic.preimage (measurable_pi_apply (0 : ℕ)))
        (measure_ne_top _ _)
      rw [hdiff, hIic_prob ha0 (hab.trans hb1), hIic_prob (ha0.trans hab) hb1] at hmr
      exact hmr
    have hm1 : (stepUniformMeasure A1).toReal = 1 / 8 :=
      hIic_prob (by norm_num) (by norm_num)
    have hm2 : (stepUniformMeasure A2).toReal = 1 / 8 := by
      have h := hmeas_interval (a := 1 / 8) (b := 2 / 8) (by norm_num) (by norm_num) (by norm_num)
      change (stepUniformMeasure {v : StepUniformSpace | 1 / 8 < v 0 ∧ v 0 ≤ 2 / 8}).toReal = 1 / 8
      linarith
    have hm3 : (stepUniformMeasure A3).toReal = 1 / 8 := by
      have h := hmeas_interval (a := 2 / 8) (b := 3 / 8) (by norm_num) (by norm_num) (by norm_num)
      change (stepUniformMeasure {v : StepUniformSpace | 2 / 8 < v 0 ∧ v 0 ≤ 3 / 8}).toReal = 1 / 8
      linarith
    rw [hm1, hm2, hm3] at hmono
    have hquad : (3 / 8 : ℝ) * (1 / (2 * Real.sqrt 3)) ^ 2 * ‖y‖ ^ 2 ≤
        1 / 8 * (inner ℝ y (x + e1)) ^ 2 +
        (1 / 8 * (inner ℝ y (x + e2)) ^ 2 + 1 / 8 * (inner ℝ y (x + e3)) ^ 2) := by
      have hconst : (3 / 8 : ℝ) * (1 / (2 * Real.sqrt 3)) ^ 2 = 1 / 32 := by
        rw [div_pow, one_pow, mul_pow, Real.sq_sqrt (by norm_num)]
        ring
      rw [hconst, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp only [Real.norm_eq_abs, sq_abs]
      have hi1 : inner ℝ y (x + e1) = inner ℝ y x + y 0 := by
        rw [inner_add_right]; congr 1
        rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]; simp [e1]
      have hi2 : inner ℝ y (x + e2) = inner ℝ y x + y 1 := by
        rw [inner_add_right]; congr 1
        rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]; simp [e2]
      have hi3 : inner ℝ y (x + e3) = inner ℝ y x + (y 0 + y 1) := by
        rw [inner_add_right]; congr 1
        rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]; simp [e3]
      rw [hi1, hi2, hi3]
      nlinarith [sq_nonneg (3 * inner ℝ y x + 2 * y 0 + 2 * y 1),
        sq_nonneg (y 0 - y 1), sq_nonneg (y 0), sq_nonneg (y 1)]
    exact hquad.trans hmono
  exact ⟨hx0, hw, witnessMatrix2d_ne_zero, witnessMatrix2d_isStableMatrix,
    hpsi2, hp, hnd,
    achievesFiniteTimeExactRecovery_arbitrary witnessMatrix2d hx0 hw
      witnessMatrix2d_isStableMatrix hpsi2 hp hnd (by norm_num)⟩

end NonVacuityWitnesses

end Papers.arxiv_2410_03218
