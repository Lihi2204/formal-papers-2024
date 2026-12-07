module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Sucker, Peter Ochs, "A
   Generalization Result for Convergence in Learning-to-Optimize", arXiv:2410.07704 (v2),
   https://arxiv.org/abs/2410.07704v2. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_07704.MarkovGeneralization
public import Papers.arxiv_2410_07704.Measurability
public import Papers.arxiv_2410_07704.VariationalConvergence

import PaperLib.InformationTheory.KullbackLeibler.JointConvexity
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Instances.EReal.Lemmas

/-!
# Main Generalization Theorem for Convergence in Learning-to-Optimize

Completes the main theoretical pipeline of Section 7.2 of Michael Sucker and Peter Ochs,
*"A Generalization Result for Convergence in Learning-to-Optimize"* (`arXiv:2410.07704v2`),
under standard Lean axioms:

1. **Set inclusion (`Cor:inclusion_of_sets`, `theory.tex:66-80`)**:
   `setGood_subset_setConv`, `cor_inclusion_of_sets`, and `measure_setGood_le_setConv` prove that
   `setGood ℓ v = setDesc ℓ ∩ setErr ℓ v ∩ setBound` and `setConv ℓ` are measurable and satisfy
   `setGood ℓ v ⊆ setConv ℓ` (hence `μ.real (setGood ℓ v) ≤ μ.real (setConv ℓ)`).
2. **Main PAC-Bayesian convergence theorem (`Thm:convergence_C1_functions`, `theory.tex:83-106`)**:
   `thm_convergence_C1_functions` (plus `_setGood`, `_exists`, `_top`, `_outer`, and `_polish`
   variants) combines `cor_inclusion_of_sets` and `thm_gen_property_trajectory` on the
   complementary event `(setGood ℓ v)ᶜ` to establish a high-probability lower bound on the
   posterior expected probability of trajectory convergence to a critical point.
3. **Intended-domain non-vacuity witness**:
   `exists_nontrivial_l2o_convergence_witness` instantiates all hypotheses jointly on a
   parametric quadratic objective in `EuclideanSpace ℝ (Fin 1)` with randomized gradient descent
   vs. a divergent update (`H = Bool`, `R = Bool`), distinct non-point-mass `P_H ≠ ρ`
   (`0 < klDiv ρ P_H < ∞`), a nonempty high-probability event `E`, and a strictly positive
   convergence lower bound.

## Main declarations

* `Papers.arxiv_2410_07704.setGood_subset_setConv`,
  `Papers.arxiv_2410_07704.cor_inclusion_of_sets`,
  `Papers.arxiv_2410_07704.measure_setGood_le_setConv`.
* `Papers.arxiv_2410_07704.thm_convergence_C1_functions_setGood`,
  `Papers.arxiv_2410_07704.thm_convergence_C1_functions`,
  `Papers.arxiv_2410_07704.thm_convergence_C1_functions_exists`,
  `Papers.arxiv_2410_07704.thm_convergence_C1_functions_top`,
  `Papers.arxiv_2410_07704.thm_convergence_C1_functions_outer`,
  `Papers.arxiv_2410_07704.thm_convergence_C1_functions_polish`.
* `Papers.arxiv_2410_07704.exists_nontrivial_l2o_convergence_witness`.

## Source correspondence

* `sections/theory.tex`:
  - Corollary 7.5 (`\label{Cor:inclusion_of_sets}`, `L66-74`): `cor_inclusion_of_sets`,
    `setGood_subset_setConv`.
  - Measure monotonicity inequality (`L79`): `measure_setGood_le_setConv`,
    `measure_setGood_le_setConv_ennreal`.
  - Theorem 7.6 (`\label{Thm:convergence_C1_functions}`, `L83-106`): `thm_convergence_C1_functions`,
    `thm_convergence_C1_functions_exists`, `thm_convergence_C1_functions_top`,
    `thm_convergence_C1_functions_absCont`, `thm_convergence_C1_functions_outer`,
    `thm_convergence_C1_functions_polish`.
  - Remark 7.7(i), (iii) (`L108-120`): `thm_convergence_C1_functions_setGood`,
    `jointParamTraj_setConv_eq_setGood_add_diff`, `strictSubset_setGood_setConv_witnessLoss`,
    `tendsto_catoni_conv_lower_bound_atTop_N`, `catoni_linear_approx_sign_lt`.
-/

public section
noncomputable section

open Filter InformationTheory MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal ProbabilityTheory RealInnerProductSpace

namespace Papers.arxiv_2410_07704

/-! ### 1. Inclusion of Trajectory Events (`Cor:inclusion_of_sets`) -/

section SetInclusion

private theorem coe_ennreal_eq_coe_toReal {r : ℝ≥0∞} (hr : r ≠ ⊤) :
    (r : EReal) = ((r.toReal : ℝ) : EReal) := by
  lift r to ℝ≥0 using hr
  rfl

/-- Every parameter-trajectory pair `(p, ξ) ∈ setGood ℓ v = setDesc ℓ ∩ setErr ℓ v ∩ setBound`
converges to a critical point of `ℓ(·, p)` under `IsNonsmoothLoss ℓ`, selection membership, and
the Kurdyka–Łojasiewicz property (`Cor:inclusion_of_sets`, `theory.tex:66-74`). -/
theorem setGood_subset_setConv {d q : ℕ}
    {ℓ : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin q) → ℝ≥0∞}
    (hℓ : IsNonsmoothLoss ℓ)
    {v : SetValuedMap.dom (partialSubdiff ℓ) → EuclideanSpace ℝ (Fin d)}
    (hv_mem : ∀ zp : SetValuedMap.dom (partialSubdiff ℓ), v zp ∈ partialSubdiff ℓ zp.1)
    (hkl : ∀ p : EuclideanSpace ℝ (Fin q), IsPaperKLFunction (fun z ↦ (ℓ (z, p) : EReal))) :
    setGood ℓ v ⊆ setConv ℓ := by
  rintro ⟨p, ξ⟩ hpξ
  rw [mem_setGood_iff, mem_setDesc_iff, mem_setErr_iff, mem_setBound_iff,
    mem_setBoundTilde_iff] at hpξ
  rcases hpξ with ⟨⟨hfin, a, ha_pos, ha_desc⟩, ⟨hdom, b, hb_pos, hb_err⟩, ⟨c, _, hc_bd⟩⟩
  let f : EuclideanSpace ℝ (Fin d) → EReal := fun z ↦ (ℓ (z, p) : EReal)
  have hkl_p := hkl p
  have hkl_parts := isPaperKLFunction_iff.mp hkl_p
  have hproper : IsProperFun f := hkl_parts.1
  have hlsc : LowerSemicontinuous f := hkl_parts.2.1
  have hbddBelow : ∃ m : ℝ, ∀ x, (m : EReal) ≤ f x :=
    ⟨0, fun x ↦ EReal.coe_ennreal_nonneg _⟩
  have hbounded : Bornology.IsBounded (Set.range ξ) := by
    refine (Metric.isBounded_iff_subset_ball 0).mpr ⟨c + 1, ?_⟩
    rintro y ⟨t, rfl⟩
    rw [Metric.mem_ball, dist_zero_right]
    linarith [hc_bd t]
  have hdesc_step : ∀ t : ℕ,
      f (ξ (t + 1)) + ((a * ‖ξ (t + 1) - ξ t‖ ^ 2 : ℝ) : EReal) ≤ f (ξ t) := fun t ↦ by
    dsimp only [f]
    rw [coe_ennreal_eq_coe_toReal (hfin (t + 1)), coe_ennreal_eq_coe_toReal (hfin t),
      ← EReal.coe_add, EReal.coe_le_coe_iff]
    exact ha_desc t
  have hdesc : ∃ a' : ℝ, 0 < a' ∧ ∀ t : ℕ,
      f (ξ (t + 1)) + ((a' * ‖ξ (t + 1) - ξ t‖ ^ 2 : ℝ) : EReal) ≤ f (ξ t) :=
    ⟨a, ha_pos, hdesc_step⟩
  have herr : ∃ b' : ℝ, 0 < b' ∧ ∀ t : ℕ,
      ∃ u ∈ limitingSubdiff f (ξ (t + 1)), ‖u‖ ≤ b' * ‖ξ (t + 1) - ξ t‖ := by
    refine ⟨b, hb_pos, fun t ↦ ?_⟩
    have hdom_next : (ξ (t + 1), p) ∈ SetValuedMap.dom (partialSubdiff ℓ) := hdom (t + 1)
    refine ⟨v ⟨(ξ (t + 1), p), hdom_next⟩, ?_, ?_⟩
    · have hmem := hv_mem ⟨(ξ (t + 1), p), hdom_next⟩
      simpa [f, mem_partialSubdiff_iff] using hmem
    · simpa [extendSubdiffSel_of_mem v 0 hdom_next] using hb_err t
  have hanti : ∀ t : ℕ, f (ξ (t + 1)) ≤ f (ξ t) := fun t ↦ by
    have hnonneg : (0 : EReal) ≤ ((a * ‖ξ (t + 1) - ξ t‖ ^ 2 : ℝ) : EReal) :=
      EReal.coe_nonneg.mpr (mul_nonneg ha_pos.le (sq_nonneg _))
    exact (le_add_of_nonneg_right hnonneg).trans (hdesc_step t)
  have hle_zero : ∀ t : ℕ, f (ξ t) ≤ f (ξ 0) := fun t ↦ by
    induction t with
    | zero => exact le_rfl
    | succ k ih => exact (hanti k).trans ih
  have hcont : ∀ (zHat : EuclideanSpace ℝ (Fin d)) (σ : ℕ → ℕ),
      StrictMono σ → Filter.Tendsto (ξ ∘ σ) Filter.atTop (𝓝 zHat) →
        Filter.Tendsto (fun j ↦ f (ξ (σ j))) Filter.atTop (𝓝 (f zHat)) := by
    intro zHat σ _ hlim
    have hclosed : IsClosed (f ⁻¹' Set.Iic (f (ξ 0))) := hlsc.isClosed_preimage (f (ξ 0))
    have hzHat_le : f zHat ≤ f (ξ 0) :=
      hclosed.mem_of_tendsto hlim (Filter.Eventually.of_forall fun j ↦ hle_zero (σ j))
    have hfz : ∀ z : EuclideanSpace ℝ (Fin d), toERealFun ℓ (z, p) = f z := fun z ↦
      toERealFun_apply ℓ (z, p)
    have h0_lt : f (ξ 0) < ⊤ := by
      rw [← hfz (ξ 0)]
      exact (toERealFun_lt_top_iff ℓ (ξ 0, p)).mpr (hfin 0)
    have hzHat_lt : f zHat < ⊤ := lt_of_le_of_lt hzHat_le h0_lt
    have hzHat_lt' : toERealFun ℓ (zHat, p) < ⊤ := by rwa [hfz zHat]
    have hzHat_top : ℓ (zHat, p) ≠ ⊤ :=
      (toERealFun_lt_top_iff ℓ (zHat, p)).mp hzHat_lt'
    have hzHat_dom : (zHat, p) ∈ effDom (toERealFun ℓ) :=
      mem_effDom_iff.mpr hzHat_lt'
    have hdom_mem : ∀ j : ℕ, (ξ (σ j), p) ∈ effDom (toERealFun ℓ) := fun j ↦
      mem_effDom_iff.mpr ((toERealFun_lt_top_iff ℓ (ξ (σ j), p)).mpr (hfin (σ j)))
    have hpair_lim : Filter.Tendsto (fun j ↦ (ξ (σ j), p)) Filter.atTop (𝓝 (zHat, p)) :=
      hlim.prodMk_nhds tendsto_const_nhds
    have hwithin : Filter.Tendsto (fun j ↦ (ξ (σ j), p)) Filter.atTop
        (𝓝[effDom (toERealFun ℓ)] (zHat, p)) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hpair_lim
        (Filter.Eventually.of_forall hdom_mem)
    have hcont_dom : ContinuousOn (fun zp ↦ (ℓ zp).toReal) (effDom (toERealFun ℓ)) :=
      (isNonsmoothLoss_iff.mp hℓ).2.2.1
    have hreal_lim : Filter.Tendsto (fun j ↦ (ℓ (ξ (σ j), p)).toReal) Filter.atTop
        (𝓝 (ℓ (zHat, p)).toReal) :=
      ((hcont_dom.continuousWithinAt hzHat_dom).tendsto).comp hwithin
    have hereal_lim : Filter.Tendsto (fun j ↦ (((ℓ (ξ (σ j), p)).toReal : ℝ) : EReal))
        Filter.atTop (𝓝 (((ℓ (zHat, p)).toReal : ℝ) : EReal)) :=
      EReal.tendsto_coe.mpr hreal_lim
    rw [← coe_ennreal_eq_coe_toReal hzHat_top] at hereal_lim
    exact hereal_lim.congr fun j ↦ (coe_ennreal_eq_coe_toReal (hfin (σ j))).symm
  obtain ⟨zStar, hzStar_lim, hzStar_crit⟩ :=
    thm_convergence_to_stationary_point hproper hlsc hbddBelow hkl_p hbounded hdesc herr hcont
  rw [mem_setConv_iff]
  refine ⟨zStar, ?_, hzStar_lim⟩
  rw [mem_critSection_iff, mem_setCrit_iff, mem_partialSubdiff_iff]
  exact isCriticalPoint_iff.mp hzStar_crit

/-- **Inclusion and measurability of trajectory events** (`Cor:inclusion_of_sets`,
`theory.tex:66-74`): under `IsNonsmoothLoss ℓ`, measurability and pointwise inclusion of `v`, and
the Kurdyka–Łojasiewicz property for each `ℓ(·, p)`, both `setGood ℓ v` and `setConv ℓ` are
measurable and `setGood ℓ v ⊆ setConv ℓ`. -/
theorem cor_inclusion_of_sets {d q : ℕ}
    {ℓ : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin q) → ℝ≥0∞}
    (hℓ : IsNonsmoothLoss ℓ)
    {v : SetValuedMap.dom (partialSubdiff ℓ) → EuclideanSpace ℝ (Fin d)}
    (hv_meas : Measurable v)
    (hv_mem : ∀ zp : SetValuedMap.dom (partialSubdiff ℓ), v zp ∈ partialSubdiff ℓ zp.1)
    (hkl : ∀ p : EuclideanSpace ℝ (Fin q), IsPaperKLFunction (fun z ↦ (ℓ (z, p) : EReal))) :
    MeasurableSet (setGood ℓ v) ∧ MeasurableSet (setConv ℓ) ∧ setGood ℓ v ⊆ setConv ℓ :=
  ⟨measurableSet_setGood hℓ hv_meas, lem_convergent_sequences_are_measurable hℓ,
    setGood_subset_setConv hℓ hv_mem hkl⟩

/-- Monotonicity of arbitrary measures (`sections/theory.tex:L77-80`):
`μ (setGood ℓ v) ≤ μ (setConv ℓ)`. -/
theorem measure_setGood_le_setConv_ennreal {d q : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin q) × (ℕ → EuclideanSpace ℝ (Fin d))))
    {ℓ : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin q) → ℝ≥0∞}
    (hℓ : IsNonsmoothLoss ℓ)
    {v : SetValuedMap.dom (partialSubdiff ℓ) → EuclideanSpace ℝ (Fin d)}
    (hv_mem : ∀ zp : SetValuedMap.dom (partialSubdiff ℓ), v zp ∈ partialSubdiff ℓ zp.1)
    (hkl : ∀ p : EuclideanSpace ℝ (Fin q), IsPaperKLFunction (fun z ↦ (ℓ (z, p) : EReal))) :
    μ (setGood ℓ v) ≤ μ (setConv ℓ) :=
  measure_mono (setGood_subset_setConv hℓ hv_mem hkl)

/-- Monotonicity of finite measures (`sections/theory.tex:L79`):
`μ.real (setGood ℓ v) ≤ μ.real (setConv ℓ)`. -/
theorem measure_setGood_le_setConv {d q : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin q) × (ℕ → EuclideanSpace ℝ (Fin d))))
    [IsFiniteMeasure μ]
    {ℓ : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin q) → ℝ≥0∞}
    (hℓ : IsNonsmoothLoss ℓ)
    {v : SetValuedMap.dom (partialSubdiff ℓ) → EuclideanSpace ℝ (Fin d)}
    (hv_mem : ∀ zp : SetValuedMap.dom (partialSubdiff ℓ), v zp ∈ partialSubdiff ℓ zp.1)
    (hkl : ∀ p : EuclideanSpace ℝ (Fin q), IsPaperKLFunction (fun z ↦ (ℓ (z, p) : EReal))) :
    μ.real (setGood ℓ v) ≤ μ.real (setConv ℓ) :=
  measureReal_mono (setGood_subset_setConv hℓ hv_mem hkl)

end SetInclusion

/-! ### 2. Main Generalization Theorem for Convergence (`Thm:convergence_C1_functions`) -/

section MainTheorem

private theorem integrable_jointParamTraj_real {H P Z R : Type*}
    [MeasurableSpace H] [MeasurableSpace P] [MeasurableSpace Z] [MeasurableSpace R]
    {algo : H → P → Z → R → Z} (P_I : Measure Z) (P_P : Measure P) (P_R : Measure R)
    [IsProbabilityMeasure P_I] [IsProbabilityMeasure P_P] [IsProbabilityMeasure P_R]
    (halgo : Measurable (fun x : H × P × Z × R ↦ algo x.1 x.2.1 x.2.2.1 x.2.2.2))
    {A : Set (P × (ℕ → Z))} (hA : MeasurableSet A)
    (ρ : Measure H) [IsFiniteMeasure ρ] :
    Integrable (fun h : H ↦ (jointParamTrajGivenHMeasure algo P_I P_P P_R h).real A) ρ := by
  have hm : Measurable (Function.uncurry (trajEventProb algo P_I P_R A)) :=
    measurable_trajEventProb P_I P_R halgo hA
  have hstr : StronglyMeasurable
      (fun h : H ↦ ∫ p, trajEventProb algo P_I P_R A h p ∂P_P) :=
    hm.stronglyMeasurable.integral_prod_right
  have halgo_h : ∀ h : H, Measurable (fun pzr : P × Z × R ↦ algo h pzr.1 pzr.2.1 pzr.2.2) :=
    fun h ↦ halgo.comp (measurable_const.prodMk measurable_id)
  have heq : (fun h : H ↦ (jointParamTrajGivenHMeasure algo P_I P_P P_R h).real A) =
      fun h : H ↦ ∫ p, trajEventProb algo P_I P_R A h p ∂P_P := by
    ext h
    exact jointParamTrajGivenHMeasure_real_eq_integral P_I P_P P_R h (halgo_h h) hA
  rw [heq]
  refine Integrable.of_bound hstr.aestronglyMeasurable 1 (ae_of_all ρ fun h ↦ ?_)
  have hbound : ∫ p, trajEventProb algo P_I P_R A h p ∂P_P =
      (jointParamTrajGivenHMeasure algo P_I P_P P_R h).real A :=
    (jointParamTrajGivenHMeasure_real_eq_integral P_I P_P P_R h (halgo_h h) hA).symm
  rw [hbound]
  have _ : IsProbabilityMeasure (jointParamTrajGivenHMeasure algo P_I P_P P_R h) :=
    isProbabilityMeasure_jointParamTrajGivenHMeasure algo P_I P_P P_R h
  rw [Real.norm_of_nonneg measureReal_nonneg]
  exact measureReal_le_one

private theorem integral_setGood_compl_eq_one_sub {H P Z R : Type*}
    [MeasurableSpace H] [MeasurableSpace P] [MeasurableSpace Z] [MeasurableSpace R]
    {algo : H → P → Z → R → Z} (P_I : Measure Z) (P_P : Measure P) (P_R : Measure R)
    [IsProbabilityMeasure P_I] [IsProbabilityMeasure P_P] [IsProbabilityMeasure P_R]
    (halgo : Measurable (fun x : H × P × Z × R ↦ algo x.1 x.2.1 x.2.2.1 x.2.2.2))
    {A : Set (P × (ℕ → Z))} (hA : MeasurableSet A)
    (ρ : Measure H) [IsProbabilityMeasure ρ] :
    ∫ h, (jointParamTrajGivenHMeasure algo P_I P_P P_R h).real Aᶜ ∂ρ =
      1 - ∫ h, (jointParamTrajGivenHMeasure algo P_I P_P P_R h).real A ∂ρ := by
  have hpt : ∀ h : H, (jointParamTrajGivenHMeasure algo P_I P_P P_R h).real Aᶜ =
      1 - (jointParamTrajGivenHMeasure algo P_I P_P P_R h).real A := fun h ↦ by
    have _ : IsProbabilityMeasure (jointParamTrajGivenHMeasure algo P_I P_P P_R h) :=
      isProbabilityMeasure_jointParamTrajGivenHMeasure algo P_I P_P P_R h
    rw [measureReal_compl hA, probReal_univ]
  simp_rw [hpt]
  rw [integral_sub (integrable_const (1 : ℝ))
    (integrable_jointParamTraj_real P_I P_P P_R halgo hA ρ)]
  simp

private theorem integral_jointParamTraj_mono {H P Z R : Type*}
    [MeasurableSpace H] [MeasurableSpace P] [MeasurableSpace Z] [MeasurableSpace R]
    {algo : H → P → Z → R → Z} (P_I : Measure Z) (P_P : Measure P) (P_R : Measure R)
    [IsProbabilityMeasure P_I] [IsProbabilityMeasure P_P] [IsProbabilityMeasure P_R]
    (halgo : Measurable (fun x : H × P × Z × R ↦ algo x.1 x.2.1 x.2.2.1 x.2.2.2))
    {A B : Set (P × (ℕ → Z))} (hA : MeasurableSet A) (hB : MeasurableSet B) (hAB : A ⊆ B)
    (ρ : Measure H) [IsFiniteMeasure ρ] :
    ∫ h, (jointParamTrajGivenHMeasure algo P_I P_P P_R h).real A ∂ρ ≤
      ∫ h, (jointParamTrajGivenHMeasure algo P_I P_P P_R h).real B ∂ρ := by
  refine integral_mono
    (integrable_jointParamTraj_real P_I P_P P_R halgo hA ρ)
    (integrable_jointParamTraj_real P_I P_P P_R halgo hB ρ)
    fun h ↦ ?_
  have _ : IsProbabilityMeasure (jointParamTrajGivenHMeasure algo P_I P_P P_R h) :=
    isProbabilityMeasure_jointParamTrajGivenHMeasure algo P_I P_P P_R h
  exact measureReal_mono hAB

/-- Complement identity for conditional trajectory event probabilities. -/
theorem trajEventProb_compl {H P Z R : Type*}
    [MeasurableSpace P] [MeasurableSpace Z] [MeasurableSpace R]
    (algo : H → P → Z → R → Z) (P_I : Measure Z) (P_R : Measure R)
    [IsProbabilityMeasure P_I] [IsProbabilityMeasure P_R]
    {A : Set (P × (ℕ → Z))} (hA : MeasurableSet A) (h : H) (p : P) :
    trajEventProb algo P_I P_R Aᶜ h p = 1 - trajEventProb algo P_I P_R A h p := by
  have _ : IsProbabilityMeasure (trajGivenHPMeasure algo P_I P_R h p) :=
    isProbabilityMeasure_trajGivenHPMeasure algo P_I P_R h p
  have hslice : MeasurableSet {ξ : ℕ → Z | (p, ξ) ∈ A} :=
    hA.preimage measurable_prodMk_left
  have hcompl : {ξ : ℕ → Z | (p, ξ) ∈ Aᶜ} = ({ξ : ℕ → Z | (p, ξ) ∈ A})ᶜ := rfl
  rw [trajEventProb_apply, trajEventProb_apply, hcompl, measureReal_compl hslice, probReal_univ]

/-- Two-step chain (`Remark (i)`, `theory.tex:108-110`): with `dataMeasure P_P N`-probability at
least `1 - ε`, simultaneously for all posteriors `ρ ≪ P_H` with finite KL divergence, the Catoni
PAC-Bayes lower bound bounds the posterior expected probability of `setGood ℓ v`, which in turn
lower-bounds the posterior expected convergence probability on `setConv ℓ`. -/
theorem thm_convergence_C1_functions_setGood {H R : Type*} {d q : ℕ}
    [MeasurableSpace H] [MeasurableSpace R]
    (P_H : Measure H) (P_I : Measure (EuclideanSpace ℝ (Fin d)))
    (P_P : Measure (EuclideanSpace ℝ (Fin q))) (P_R : Measure R)
    [IsProbabilityMeasure P_H] [IsProbabilityMeasure P_I]
    [IsProbabilityMeasure P_P] [IsProbabilityMeasure P_R]
    {N : ℕ} (hN : 0 < N)
    {ℓ : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin q) → ℝ≥0∞}
    {algo : H → EuclideanSpace ℝ (Fin q) → EuclideanSpace ℝ (Fin d) → R →
      EuclideanSpace ℝ (Fin d)}
    (hAlg : IsAlgorithmMeasurable ℓ algo)
    (hℓ : IsNonsmoothLoss ℓ)
    (hkl : ∀ p : EuclideanSpace ℝ (Fin q), IsPaperKLFunction (fun z ↦ (ℓ (z, p) : EReal)))
    {v : SetValuedMap.dom (partialSubdiff ℓ) → EuclideanSpace ℝ (Fin d)}
    (hv_meas : Measurable v)
    (hv_mem : ∀ zp : SetValuedMap.dom (partialSubdiff ℓ), v zp ∈ partialSubdiff ℓ zp.1)
    {lam : ℝ} (hlam : 0 < lam) {ε : ℝ} (hε : 0 < ε) :
    ∃ E : Set (Fin N → EuclideanSpace ℝ (Fin q)), MeasurableSet E ∧
      1 - ε ≤ (dataMeasure P_P N).real E ∧
      ∀ S ∈ E, ∀ (ρ : Measure H) [IsProbabilityMeasure ρ],
        InformationTheory.klDiv ρ P_H ≠ ∞ →
          1 - ProbabilityTheory.catoniPhiInv (lam / (N : ℝ))
              ((N : ℝ)⁻¹ * ∑ n : Fin N,
                  ∫ h, trajEventProb algo P_I P_R (setGood ℓ v)ᶜ h (S n) ∂ρ +
                ((InformationTheory.klDiv ρ P_H).toReal + Real.log (1 / ε)) / lam) ≤
            ∫ h, (jointParamTrajGivenHMeasure algo P_I P_P P_R h).real (setGood ℓ v) ∂ρ ∧
          ∫ h, (jointParamTrajGivenHMeasure algo P_I P_P P_R h).real (setGood ℓ v) ∂ρ ≤
            ∫ h, (jointParamTrajGivenHMeasure algo P_I P_P P_R h).real (setConv ℓ) ∂ρ := by
  obtain ⟨hgood_meas, hconv_meas, hsub⟩ := cor_inclusion_of_sets hℓ hv_meas hv_mem hkl
  obtain ⟨E, hE_meas, hE_prob, hE_bd⟩ := thm_gen_property_trajectory P_H P_I P_P P_R hN
    hAlg.measurable_algo hgood_meas.compl hlam hε
  refine ⟨E, hE_meas, hE_prob, fun S hS ρ _ hkl_fin ↦ ?_⟩
  have hcat := hE_bd S hS ρ hkl_fin
  rw [integral_setGood_compl_eq_one_sub P_I P_P P_R hAlg.measurable_algo hgood_meas ρ] at hcat
  refine ⟨by linarith,
    integral_jointParamTraj_mono P_I P_P P_R hAlg.measurable_algo hgood_meas hconv_meas hsub ρ⟩

/-- **Main PAC-Bayesian convergence generalization theorem** (`Thm:convergence_C1_functions`,
`theory.tex:83-106`): for a given measurable subgradient selection `v`, with `dataMeasure P_P N`
probability at least `1 - ε`, simultaneously for all posteriors `ρ` with `klDiv ρ P_H ≠ ∞`, the
posterior expected probability of convergence to a critical point (`setConv ℓ`) is at least
`1 - catoniPhiInv (lam / N) (...)`. -/
theorem thm_convergence_C1_functions {H R : Type*} {d q : ℕ}
    [MeasurableSpace H] [MeasurableSpace R]
    (P_H : Measure H) (P_I : Measure (EuclideanSpace ℝ (Fin d)))
    (P_P : Measure (EuclideanSpace ℝ (Fin q))) (P_R : Measure R)
    [IsProbabilityMeasure P_H] [IsProbabilityMeasure P_I]
    [IsProbabilityMeasure P_P] [IsProbabilityMeasure P_R]
    {N : ℕ} (hN : 0 < N)
    {ℓ : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin q) → ℝ≥0∞}
    {algo : H → EuclideanSpace ℝ (Fin q) → EuclideanSpace ℝ (Fin d) → R →
      EuclideanSpace ℝ (Fin d)}
    (hAlg : IsAlgorithmMeasurable ℓ algo)
    (hℓ : IsNonsmoothLoss ℓ)
    (hkl : ∀ p : EuclideanSpace ℝ (Fin q), IsPaperKLFunction (fun z ↦ (ℓ (z, p) : EReal)))
    {v : SetValuedMap.dom (partialSubdiff ℓ) → EuclideanSpace ℝ (Fin d)}
    (hv_meas : Measurable v)
    (hv_mem : ∀ zp : SetValuedMap.dom (partialSubdiff ℓ), v zp ∈ partialSubdiff ℓ zp.1)
    {lam : ℝ} (hlam : 0 < lam) {ε : ℝ} (hε : 0 < ε) :
    ∃ E : Set (Fin N → EuclideanSpace ℝ (Fin q)), MeasurableSet E ∧
      1 - ε ≤ (dataMeasure P_P N).real E ∧
      ∀ S ∈ E, ∀ (ρ : Measure H) [IsProbabilityMeasure ρ],
        InformationTheory.klDiv ρ P_H ≠ ∞ →
          1 - ProbabilityTheory.catoniPhiInv (lam / (N : ℝ))
              ((N : ℝ)⁻¹ * ∑ n : Fin N,
                  ∫ h, trajEventProb algo P_I P_R (setGood ℓ v)ᶜ h (S n) ∂ρ +
                ((InformationTheory.klDiv ρ P_H).toReal + Real.log (1 / ε)) / lam) ≤
            ∫ h, (jointParamTrajGivenHMeasure algo P_I P_P P_R h).real (setConv ℓ) ∂ρ := by
  obtain ⟨E, hE_meas, hE_prob, hE_bd⟩ :=
    thm_convergence_C1_functions_setGood P_H P_I P_P P_R hN hAlg hℓ hkl hv_meas hv_mem hlam hε
  exact ⟨E, hE_meas, hE_prob, fun S hS ρ _ hkl_fin ↦
    (hE_bd S hS ρ hkl_fin).1.trans (hE_bd S hS ρ hkl_fin).2⟩

/-- Existential-selection version of `thm_convergence_C1_functions` deriving the measurable
selection `v : dom (partialSubdiff ℓ) → ℝ^d` directly from `IsNonsmoothLoss ℓ` via
`cor_existence_measurable_selection`. -/
theorem thm_convergence_C1_functions_exists {H R : Type*} {d q : ℕ}
    [MeasurableSpace H] [MeasurableSpace R]
    (P_H : Measure H) (P_I : Measure (EuclideanSpace ℝ (Fin d)))
    (P_P : Measure (EuclideanSpace ℝ (Fin q))) (P_R : Measure R)
    [IsProbabilityMeasure P_H] [IsProbabilityMeasure P_I]
    [IsProbabilityMeasure P_P] [IsProbabilityMeasure P_R]
    {N : ℕ} (hN : 0 < N)
    {ℓ : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin q) → ℝ≥0∞}
    {algo : H → EuclideanSpace ℝ (Fin q) → EuclideanSpace ℝ (Fin d) → R →
      EuclideanSpace ℝ (Fin d)}
    (hAlg : IsAlgorithmMeasurable ℓ algo)
    (hℓ : IsNonsmoothLoss ℓ)
    (hkl : ∀ p : EuclideanSpace ℝ (Fin q), IsPaperKLFunction (fun z ↦ (ℓ (z, p) : EReal)))
    {lam : ℝ} (hlam : 0 < lam) {ε : ℝ} (hε : 0 < ε) :
    ∃ (v : SetValuedMap.dom (partialSubdiff ℓ) → EuclideanSpace ℝ (Fin d)),
      Measurable v ∧
      (∀ zp : SetValuedMap.dom (partialSubdiff ℓ), v zp ∈ partialSubdiff ℓ zp.1) ∧
      ∃ E : Set (Fin N → EuclideanSpace ℝ (Fin q)), MeasurableSet E ∧
        1 - ε ≤ (dataMeasure P_P N).real E ∧
        ∀ S ∈ E, ∀ (ρ : Measure H) [IsProbabilityMeasure ρ],
          InformationTheory.klDiv ρ P_H ≠ ∞ →
            1 - ProbabilityTheory.catoniPhiInv (lam / (N : ℝ))
                ((N : ℝ)⁻¹ * ∑ n : Fin N,
                    ∫ h, trajEventProb algo P_I P_R (setGood ℓ v)ᶜ h (S n) ∂ρ +
                  ((InformationTheory.klDiv ρ P_H).toReal + Real.log (1 / ε)) / lam) ≤
              ∫ h, (jointParamTrajGivenHMeasure algo P_I P_P P_R h).real (setConv ℓ) ∂ρ := by
  obtain ⟨v, hv_meas, hv_mem⟩ := cor_existence_measurable_selection hℓ
  exact ⟨v, hv_meas, hv_mem,
    thm_convergence_C1_functions P_H P_I P_P P_R hN hAlg hℓ hkl hv_meas hv_mem hlam hε⟩

/-- Extended `WithTop ℝ` form of `thm_convergence_C1_functions` via `catoniPhiInvTop`, covering all
posteriors `ρ` including `klDiv ρ P_H = ∞`. -/
theorem thm_convergence_C1_functions_top {H R : Type*} {d q : ℕ}
    [MeasurableSpace H] [MeasurableSpace R]
    (P_H : Measure H) (P_I : Measure (EuclideanSpace ℝ (Fin d)))
    (P_P : Measure (EuclideanSpace ℝ (Fin q))) (P_R : Measure R)
    [IsProbabilityMeasure P_H] [IsProbabilityMeasure P_I]
    [IsProbabilityMeasure P_P] [IsProbabilityMeasure P_R]
    {N : ℕ} (hN : 0 < N)
    {ℓ : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin q) → ℝ≥0∞}
    {algo : H → EuclideanSpace ℝ (Fin q) → EuclideanSpace ℝ (Fin d) → R →
      EuclideanSpace ℝ (Fin d)}
    (hAlg : IsAlgorithmMeasurable ℓ algo)
    (hℓ : IsNonsmoothLoss ℓ)
    (hkl : ∀ p : EuclideanSpace ℝ (Fin q), IsPaperKLFunction (fun z ↦ (ℓ (z, p) : EReal)))
    {v : SetValuedMap.dom (partialSubdiff ℓ) → EuclideanSpace ℝ (Fin d)}
    (hv_meas : Measurable v)
    (hv_mem : ∀ zp : SetValuedMap.dom (partialSubdiff ℓ), v zp ∈ partialSubdiff ℓ zp.1)
    {lam : ℝ} (hlam : 0 < lam) {ε : ℝ} (hε : 0 < ε) :
    ∃ E : Set (Fin N → EuclideanSpace ℝ (Fin q)), MeasurableSet E ∧
      1 - ε ≤ (dataMeasure P_P N).real E ∧
      ∀ S ∈ E, ∀ (ρ : Measure H) [IsProbabilityMeasure ρ],
        1 - ProbabilityTheory.catoniPhiInvTop (lam / (N : ℝ))
            ((InformationTheory.klDiv ρ P_H).recTopCoe (⊤ : WithTop ℝ)
              (fun k : ℝ≥0 ↦
                (((N : ℝ)⁻¹ * ∑ n : Fin N,
                    ∫ h, trajEventProb algo P_I P_R (setGood ℓ v)ᶜ h (S n) ∂ρ +
                  ((k : ℝ) + Real.log (1 / ε)) / lam : ℝ) : WithTop ℝ))) ≤
          ∫ h, (jointParamTrajGivenHMeasure algo P_I P_P P_R h).real (setConv ℓ) ∂ρ := by
  obtain ⟨hgood_meas, hconv_meas, hsub⟩ := cor_inclusion_of_sets hℓ hv_meas hv_mem hkl
  obtain ⟨E, hE_meas, hE_prob, hE_bd⟩ := thm_gen_property_trajectory_top P_H P_I P_P P_R hN
    hAlg.measurable_algo hgood_meas.compl hlam hε
  refine ⟨E, hE_meas, hE_prob, fun S hS ρ _ ↦ ?_⟩
  have hcat := hE_bd S hS ρ
  rw [integral_setGood_compl_eq_one_sub P_I P_P P_R hAlg.measurable_algo hgood_meas ρ] at hcat
  have hmono :=
    integral_jointParamTraj_mono P_I P_P P_R hAlg.measurable_algo hgood_meas hconv_meas hsub ρ
  linarith

/-- Outer-measure form of `thm_convergence_C1_functions` on `dataMeasure P_P N`. -/
theorem thm_convergence_C1_functions_outer {H R : Type*} {d q : ℕ}
    [MeasurableSpace H] [MeasurableSpace R]
    (P_H : Measure H) (P_I : Measure (EuclideanSpace ℝ (Fin d)))
    (P_P : Measure (EuclideanSpace ℝ (Fin q))) (P_R : Measure R)
    [IsProbabilityMeasure P_H] [IsProbabilityMeasure P_I]
    [IsProbabilityMeasure P_P] [IsProbabilityMeasure P_R]
    {N : ℕ} (hN : 0 < N)
    {ℓ : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin q) → ℝ≥0∞}
    {algo : H → EuclideanSpace ℝ (Fin q) → EuclideanSpace ℝ (Fin d) → R →
      EuclideanSpace ℝ (Fin d)}
    (hAlg : IsAlgorithmMeasurable ℓ algo)
    (hℓ : IsNonsmoothLoss ℓ)
    (hkl : ∀ p : EuclideanSpace ℝ (Fin q), IsPaperKLFunction (fun z ↦ (ℓ (z, p) : EReal)))
    {v : SetValuedMap.dom (partialSubdiff ℓ) → EuclideanSpace ℝ (Fin d)}
    (hv_meas : Measurable v)
    (hv_mem : ∀ zp : SetValuedMap.dom (partialSubdiff ℓ), v zp ∈ partialSubdiff ℓ zp.1)
    {lam : ℝ} (hlam : 0 < lam) {ε : ℝ} (hε : 0 < ε) :
    ENNReal.ofReal (1 - ε) ≤
      (dataMeasure P_P N)
        {S : Fin N → EuclideanSpace ℝ (Fin q) |
          ∀ (ρ : Measure H) [IsProbabilityMeasure ρ],
            1 - ProbabilityTheory.catoniPhiInvTop (lam / (N : ℝ))
                ((InformationTheory.klDiv ρ P_H).recTopCoe (⊤ : WithTop ℝ)
                  (fun k : ℝ≥0 ↦
                    (((N : ℝ)⁻¹ * ∑ n : Fin N,
                        ∫ h, trajEventProb algo P_I P_R (setGood ℓ v)ᶜ h (S n) ∂ρ +
                      ((k : ℝ) + Real.log (1 / ε)) / lam : ℝ) : WithTop ℝ))) ≤
              ∫ h, (jointParamTrajGivenHMeasure algo P_I P_P P_R h).real (setConv ℓ) ∂ρ} := by
  obtain ⟨E, _, hE_prob, hE_bd⟩ :=
    thm_convergence_C1_functions_top P_H P_I P_P P_R hN hAlg hℓ hkl hv_meas hv_mem hlam hε
  exact (ENNReal.ofReal_le_of_le_toReal hE_prob).trans (measure_mono hE_bd)

/-- Exact `M_1(P_H)` formulation of `Theorem 7.6` (`\label{Thm:convergence_C1_functions}`,
`sections/theory.tex:L83-92`) quantifying over all absolutely continuous posteriors
`ρ ∈ absContProbMeasures P_H`. -/
theorem thm_convergence_C1_functions_absCont {H R : Type*} {d q : ℕ}
    [MeasurableSpace H] [MeasurableSpace R]
    (P_H : Measure H) (P_I : Measure (EuclideanSpace ℝ (Fin d)))
    (P_P : Measure (EuclideanSpace ℝ (Fin q))) (P_R : Measure R)
    [IsProbabilityMeasure P_H] [IsProbabilityMeasure P_I]
    [IsProbabilityMeasure P_P] [IsProbabilityMeasure P_R]
    {N : ℕ} (hN : 0 < N)
    {ℓ : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin q) → ℝ≥0∞}
    {algo : H → EuclideanSpace ℝ (Fin q) → EuclideanSpace ℝ (Fin d) → R →
      EuclideanSpace ℝ (Fin d)}
    (hAlg : IsAlgorithmMeasurable ℓ algo)
    (hℓ : IsNonsmoothLoss ℓ)
    (hkl : ∀ p : EuclideanSpace ℝ (Fin q), IsPaperKLFunction (fun z ↦ (ℓ (z, p) : EReal)))
    {v : SetValuedMap.dom (partialSubdiff ℓ) → EuclideanSpace ℝ (Fin d)}
    (hv_meas : Measurable v)
    (hv_mem : ∀ zp : SetValuedMap.dom (partialSubdiff ℓ), v zp ∈ partialSubdiff ℓ zp.1)
    {lam : ℝ} (hlam : 0 < lam) {ε : ℝ} (hε : 0 < ε) :
    ∃ E : Set (Fin N → EuclideanSpace ℝ (Fin q)), MeasurableSet E ∧
      1 - ε ≤ (dataMeasure P_P N).real E ∧
      ∀ S ∈ E, ∀ ρ ∈ absContProbMeasures P_H,
        1 - ProbabilityTheory.catoniPhiInvTop (lam / (N : ℝ))
            ((InformationTheory.klDiv ρ P_H).recTopCoe (⊤ : WithTop ℝ)
              (fun k : ℝ≥0 ↦
                (((N : ℝ)⁻¹ * ∑ n : Fin N,
                    ∫ h, trajEventProb algo P_I P_R (setGood ℓ v)ᶜ h (S n) ∂ρ +
                  ((k : ℝ) + Real.log (1 / ε)) / lam : ℝ) : WithTop ℝ))) ≤
          ∫ h, (jointParamTrajGivenHMeasure algo P_I P_P P_R h).real (setConv ℓ) ∂ρ := by
  obtain ⟨E, hE_meas, hE_prob, hE_bd⟩ :=
    thm_convergence_C1_functions_top P_H P_I P_P P_R hN hAlg hℓ hkl hv_meas hv_mem hlam hε
  refine ⟨E, hE_meas, hE_prob, fun S hS ρ hρ ↦ ?_⟩
  have _ : IsProbabilityMeasure ρ := (mem_absContProbMeasures_iff.mp hρ).2
  exact hE_bd S hS ρ

/-- Polish probability space specialization of `Theorem 7.6`
(`\label{Thm:convergence_C1_functions}`, `sections/theory.tex:L83-92`) matching Assumptions 6.1
(`Ass:polish_spaces`), 6.2 (`Ass:algorithm_measurable`), and 6.7 (`Ass:nonsmooth_loss`)
verbatim. -/
theorem thm_convergence_C1_functions_polish {H R : Type*} {d q : ℕ}
    [TopologicalSpace H] [MeasurableSpace H]
    [TopologicalSpace R] [MeasurableSpace R]
    {P_H : Measure H} {P_I : Measure (EuclideanSpace ℝ (Fin d))}
    {P_P : Measure (EuclideanSpace ℝ (Fin q))} {P_R : Measure R}
    (hPH : IsPolishProbSpace P_H) (hPI : IsPolishProbSpace P_I)
    (hPP : IsPolishProbSpace P_P) (hPR : IsPolishProbSpace P_R)
    {N : ℕ} (hN : 0 < N)
    {ℓ : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin q) → ℝ≥0∞}
    {algo : H → EuclideanSpace ℝ (Fin q) → EuclideanSpace ℝ (Fin d) → R →
      EuclideanSpace ℝ (Fin d)}
    (hAlg : IsAlgorithmMeasurable ℓ algo)
    (hℓ : IsNonsmoothLoss ℓ)
    (hkl : ∀ p : EuclideanSpace ℝ (Fin q), IsPaperKLFunction (fun z ↦ (ℓ (z, p) : EReal)))
    {v : SetValuedMap.dom (partialSubdiff ℓ) → EuclideanSpace ℝ (Fin d)}
    (hv_meas : Measurable v)
    (hv_mem : ∀ zp : SetValuedMap.dom (partialSubdiff ℓ), v zp ∈ partialSubdiff ℓ zp.1)
    {lam : ℝ} (hlam : 0 < lam) {ε : ℝ} (hε : 0 < ε) :
    ∃ E : Set (Fin N → EuclideanSpace ℝ (Fin q)), MeasurableSet E ∧
      1 - ε ≤ (dataMeasure P_P N).real E ∧
      ∀ S ∈ E, ∀ (ρ : Measure H) [IsProbabilityMeasure ρ],
        InformationTheory.klDiv ρ P_H ≠ ∞ →
          1 - ProbabilityTheory.catoniPhiInv (lam / (N : ℝ))
              ((N : ℝ)⁻¹ * ∑ n : Fin N,
                  ∫ h, trajEventProb algo P_I P_R (setGood ℓ v)ᶜ h (S n) ∂ρ +
                ((InformationTheory.klDiv ρ P_H).toReal + Real.log (1 / ε)) / lam) ≤
            ∫ h, (jointParamTrajGivenHMeasure algo P_I P_P P_R h).real (setConv ℓ) ∂ρ := by
  have _ : IsProbabilityMeasure P_H := hPH.isProbabilityMeasure
  have _ : IsProbabilityMeasure P_I := hPI.isProbabilityMeasure
  have _ : IsProbabilityMeasure P_P := hPP.isProbabilityMeasure
  have _ : IsProbabilityMeasure P_R := hPR.isProbabilityMeasure
  exact thm_convergence_C1_functions P_H P_I P_P P_R hN hAlg hℓ hkl hv_meas hv_mem hlam hε

/-- Remark 7.7(i) (`sections/theory.tex:L109-110`): exact probability gap decomposition
`P(A_conv) = P(A) + P(A_conv \ A)`. -/
theorem jointParamTraj_setConv_eq_setGood_add_diff {H R : Type*} {d q : ℕ}
    [MeasurableSpace R]
    (algo : H → EuclideanSpace ℝ (Fin q) → EuclideanSpace ℝ (Fin d) → R →
      EuclideanSpace ℝ (Fin d))
    (P_I : Measure (EuclideanSpace ℝ (Fin d)))
    (P_P : Measure (EuclideanSpace ℝ (Fin q))) (P_R : Measure R)
    [IsProbabilityMeasure P_I] [IsProbabilityMeasure P_P] [IsProbabilityMeasure P_R]
    (h : H)
    {ℓ : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin q) → ℝ≥0∞}
    (hℓ : IsNonsmoothLoss ℓ)
    {v : SetValuedMap.dom (partialSubdiff ℓ) → EuclideanSpace ℝ (Fin d)}
    (hv_meas : Measurable v)
    (hv_mem : ∀ zp : SetValuedMap.dom (partialSubdiff ℓ), v zp ∈ partialSubdiff ℓ zp.1)
    (hkl : ∀ p : EuclideanSpace ℝ (Fin q), IsPaperKLFunction (fun z ↦ (ℓ (z, p) : EReal))) :
    (jointParamTrajGivenHMeasure algo P_I P_P P_R h).real (setConv ℓ) =
      (jointParamTrajGivenHMeasure algo P_I P_P P_R h).real (setGood ℓ v) +
        (jointParamTrajGivenHMeasure algo P_I P_P P_R h).real (setConv ℓ \ setGood ℓ v) := by
  obtain ⟨hgood_meas, hconv_meas, hsub⟩ := cor_inclusion_of_sets hℓ hv_meas hv_mem hkl
  let μ := jointParamTrajGivenHMeasure algo P_I P_P P_R h
  have _ : IsProbabilityMeasure μ :=
    isProbabilityMeasure_jointParamTrajGivenHMeasure algo P_I P_P P_R h
  have hunion : setGood ℓ v ∪ (setConv ℓ \ setGood ℓ v) = setConv ℓ :=
    Set.union_sdiff_cancel hsub
  have hdisj : Disjoint (setGood ℓ v) (setConv ℓ \ setGood ℓ v) := disjoint_sdiff_self_right
  calc μ.real (setConv ℓ)
      = μ.real (setGood ℓ v ∪ (setConv ℓ \ setGood ℓ v)) := by rw [hunion]
    _ = μ.real (setGood ℓ v) + μ.real (setConv ℓ \ setGood ℓ v) :=
        measureReal_union hdisj (hconv_meas.diff hgood_meas)

/-- Remark 7.7(iii) (`sections/theory.tex:L112-119`): as sample size `M + 1 → ∞` with fixed
empirical good-trajectory rate `pGood` (`1 - pGood` complementary rate) and fixed `lam > 0`,
Catoni's lower bound `1 - Φ_{lam / (M + 1)}⁻¹((1 - pGood) + c / lam)` converges to
`pGood - c / lam` (with a minus sign on the complexity penalty `c / lam`). -/
theorem tendsto_catoni_conv_lower_bound_atTop_N
    {pGood c lam : ℝ} (hlam : 0 < lam) :
    Filter.Tendsto
      (fun M : ℕ ↦
        1 - ProbabilityTheory.catoniPhiInv (lam / ((M : ℝ) + 1))
          ((1 - pGood) + c / lam))
      Filter.atTop (𝓝 (pGood - c / lam)) := by
  have htemp : Filter.Tendsto (fun M : ℕ ↦ lam / ((M : ℝ) + 1))
      Filter.atTop (𝓝[>] (0 : ℝ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, Filter.Eventually.of_forall fun M ↦ ?_⟩
    · have hmul : Filter.Tendsto (fun M : ℕ ↦ lam * (1 / ((M : ℝ) + 1)))
          Filter.atTop (𝓝 (lam * 0)) :=
        tendsto_one_div_add_atTop_nhds_zero_nat.const_mul lam
      rw [mul_zero] at hmul
      exact hmul.congr fun M ↦ mul_one_div lam ((M : ℝ) + 1)
    · exact div_pos hlam (by positivity)
  have hphi :=
    (ProbabilityTheory.tendsto_catoniPhiInv_right (q := (1 - pGood) + c / lam)).comp htemp
  have hsub := tendsto_const_nhds (x := (1 : ℝ)).sub hphi
  have hlim_eq : 1 - ((1 - pGood) + c / lam) = pGood - c / lam := by ring
  rwa [hlim_eq] at hsub

/-- Sign discrepancy in heuristic Remark 7.7(iii) (`sections/theory.tex:L116`): whenever the
complexity numerator `c = D_KL(ρ ‖ P_H) + log(1 / ε)` and `lam` are strictly positive, the true
linearized bound `pGood - c / lam` is strictly smaller than `pGood + c / lam`. -/
theorem catoni_linear_approx_sign_lt {pGood c lam : ℝ} (hc : 0 < c) (hlam : 0 < lam) :
    pGood - c / lam < pGood + c / lam := by
  have hpos : 0 < c / lam := div_pos hc hlam
  linarith

end MainTheorem

/-! ### 3. Intended-Domain Non-Vacuity Witness -/

section Witness

/-- Concrete parametric quadratic loss `ℓ(z, p) = (z₀ - p₀)² / 2` on `ℝ¹ × ℝ¹` for non-vacuity and
strict-inclusion witnesses. -/
def witnessLoss :
    EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) → ℝ≥0∞ :=
  fun zp ↦ ENNReal.ofReal ((zp.1 0 - zp.2 0) ^ 2 / 2)

theorem witnessLoss_def :
    witnessLoss = fun zp : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) ↦
      ENNReal.ofReal ((zp.1 0 - zp.2 0) ^ 2 / 2) := by rfl

@[simp] theorem witnessLoss_apply (z p : EuclideanSpace ℝ (Fin 1)) :
    witnessLoss (z, p) = ENNReal.ofReal ((z 0 - p 0) ^ 2 / 2) := by rfl

private lemma witnessLoss_ne_top (zp : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) :
    witnessLoss zp ≠ ⊤ :=
  ENNReal.ofReal_ne_top

private lemma witnessLoss_toEReal (z p : EuclideanSpace ℝ (Fin 1)) :
    (witnessLoss (z, p) : EReal) = (((z 0 - p 0) ^ 2 / 2 : ℝ) : EReal) := by
  have hnn : 0 ≤ (z 0 - p 0) ^ 2 / 2 := by positivity
  rw [witnessLoss_apply, ENNReal.ofReal_eq_coe_nnreal hnn]
  rfl

private lemma witnessLoss_toReal (zp : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) :
    (witnessLoss zp).toReal = (zp.1 0 - zp.2 0) ^ 2 / 2 :=
  ENNReal.toReal_ofReal (by positivity)

private lemma witnessLoss_fderiv (p z : EuclideanSpace ℝ (Fin 1)) :
    fderiv ℝ (fun w : EuclideanSpace ℝ (Fin 1) ↦ (w 0 - p 0) ^ 2 / 2) z =
      InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 1)) (z - p) := by
  let e0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)
  have he0 : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 1) ↦ w 0 - p 0) e0 z :=
    e0.hasFDerivAt.sub_const (p 0)
  have hsq : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 1) ↦ (w 0 - p 0) ^ 2)
      (((2 : ℝ) * (z 0 - p 0)) • e0) z := by
    simpa [nsmul_eq_mul] using he0.pow 2
  have hdiv : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 1) ↦ (w 0 - p 0) ^ 2 / 2)
      ((z 0 - p 0) • e0) z := by
    have h1 := hsq.const_mul (1 / 2 : ℝ)
    have hsm : (1 / 2 : ℝ) • (((2 : ℝ) * (z 0 - p 0)) • e0) = (z 0 - p 0) • e0 := by
      ext w; simp; ring
    rw [hsm] at h1
    simpa [div_eq_inv_mul] using h1
  rw [hdiv.fderiv]
  ext w
  rw [smul_apply, smul_eq_mul, show e0 w = w 0 from rfl, InnerProductSpace.toDual_apply_apply,
    PiLp.inner_apply, Fin.sum_univ_one]
  simp only [PiLp.sub_apply, RCLike.inner_apply, conj_trivial]
  ring

private lemma partialSubdiff_witnessLoss (z p : EuclideanSpace ℝ (Fin 1)) :
    partialSubdiff witnessLoss (z, p) = {z - p} := by
  let g : EuclideanSpace ℝ (Fin 1) → ℝ := fun w ↦ (w 0 - p 0) ^ 2 / 2
  let e0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)
  have hg_cd : ContDiff ℝ 1 g := (((e0.contDiff.sub contDiff_const).pow 2).div_const 2)
  have hfun : (fun w : EuclideanSpace ℝ (Fin 1) ↦ (witnessLoss (w, p) : EReal)) =
      fun w ↦ (g w : EReal) := by
    ext w
    exact witnessLoss_toEReal w p
  ext v
  rw [mem_partialSubdiff_iff, mem_limitingSubdiff_iff, hfun,
    VariationalAnalysis.limitingSubdiff_coe_eq_singleton_of_contDiffAt hg_cd.contDiffAt,
    witnessLoss_fderiv p z, Set.mem_singleton_iff, Set.mem_singleton_iff,
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 1))).injective.eq_iff]

/-- `witnessLoss` satisfies Assumption 6.7 (`IsNonsmoothLoss`). -/
theorem isNonsmoothLoss_witnessLoss : IsNonsmoothLoss witnessLoss := by
  rw [isNonsmoothLoss_iff]
  have hcont_real : Continuous (fun zp : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) ↦
      (zp.1 0 - zp.2 0) ^ 2 / 2) :=
    (((PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0).comp continuous_fst |>.sub
      ((PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0).comp continuous_snd)).pow 2).div_const 2
  refine ⟨?_, (ENNReal.continuous_ofReal.comp hcont_real).lowerSemicontinuous, ?_, ?_⟩
  · rw [isProperFun_iff]
    refine ⟨⟨(0, 0), ?_⟩, fun zp ↦ bot_lt_iff_ne_bot.mpr (toERealFun_ne_bot _ _)⟩
    rw [toERealFun_lt_top_iff]
    exact witnessLoss_ne_top _
  · have hfn : (fun zp ↦ (witnessLoss zp).toReal) =
        fun zp : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) ↦
          (zp.1 0 - zp.2 0) ^ 2 / 2 := by
      ext zp
      exact witnessLoss_toReal zp
    rw [hfn]
    exact hcont_real.continuousOn
  · rw [Dynamics.isOuterSemicontinuousOn_univ_iff_isClosed_graph]
    have hgr : SetValuedMap.graph (partialSubdiff witnessLoss) =
        (fun x : (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) ×
            EuclideanSpace ℝ (Fin 1) ↦
          x.2 - (x.1.1 - x.1.2)) ⁻¹' {0} := by
      ext ⟨⟨z, p⟩, v⟩
      simp only [SetValuedMap.mem_graph_iff, partialSubdiff_witnessLoss, Set.mem_singleton_iff,
        Set.mem_preimage, sub_eq_zero]
    rw [hgr]
    exact isClosed_singleton.preimage
      (continuous_snd.sub ((continuous_fst.comp continuous_fst).sub
        (continuous_snd.comp continuous_fst)))

private lemma isPaperKLFunction_witnessLoss (p : EuclideanSpace ℝ (Fin 1)) :
    IsPaperKLFunction (fun z ↦ (witnessLoss (z, p) : EReal)) := by
  rw [isPaperKLFunction_iff]
  let f : EuclideanSpace ℝ (Fin 1) → EReal := fun z ↦ (witnessLoss (z, p) : EReal)
  have hcont_f : Continuous f := by
    have hfn : f = fun z ↦ (((z 0 - p 0) ^ 2 / 2 : ℝ) : EReal) := by
      ext z; exact witnessLoss_toEReal z p
    rw [hfn, EReal.continuous_coe_iff]
    exact (((PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0).sub continuous_const).pow 2).div_const 2
  have hf_proper : IsProperFun f := by
    rw [isProperFun_iff]
    refine ⟨⟨0, ?_⟩, fun z ↦ bot_lt_iff_ne_bot.mpr (EReal.coe_ennreal_ne_bot _)⟩
    rw [← EReal.coe_ennreal_top, EReal.coe_ennreal_lt_coe_ennreal_iff, lt_top_iff_ne_top]
    exact witnessLoss_ne_top _
  refine ⟨hf_proper, hcont_f.lowerSemicontinuous, fun x₀ hx₀ ↦ ?_⟩
  rw [hasPaperKLAt_def]
  let φ : ℝ → ℝ := fun s ↦ 2 * Real.sqrt s
  have hset0 : {s : ℝ | 0 ≤ s ∧ (s : WithTop ℝ) < ⊤} = Set.Ici 0 := by
    ext s; simp [WithTop.coe_lt_top]
  have hset1 : {s : ℝ | 0 < s ∧ (s : WithTop ℝ) < ⊤} = Set.Ioi 0 := by
    ext s; simp [WithTop.coe_lt_top]
  have hconc : ConcaveOn ℝ (Set.Ici 0) φ := by
    have h1 : ConcaveOn ℝ (Set.Ici 0) (fun s : ℝ ↦ (2 : ℝ) • s ^ (1 / 2 : ℝ)) :=
      (Real.concaveOn_rpow (by norm_num) (by norm_num)).smul (by norm_num)
    exact h1.congr fun s _ ↦ by dsimp [φ]; rw [Real.sqrt_eq_rpow]
  have hderiv_at : ∀ s : ℝ, 0 < s → HasDerivAt φ (1 / Real.sqrt s) s := fun s hs ↦ by
    have h1 := (Real.hasDerivAt_sqrt hs.ne').const_mul 2
    have hmul : 2 * (1 / (2 * Real.sqrt s)) = 1 / Real.sqrt s := by
      have hsq : Real.sqrt s ≠ 0 := (Real.sqrt_pos.mpr hs).ne'
      field_simp
    rwa [hmul] at h1
  refine ⟨hx₀, ⊤, Set.univ, φ, WithTop.coe_lt_top 0, Filter.univ_mem,
    fun s _ _ ↦ by dsimp [φ]; positivity, by simp [φ], ?_, ?_, ?_, ?_, ?_⟩
  · rw [hset0]; exact (continuous_const.mul Real.continuous_sqrt).continuousOn
  · rw [hset0]; exact hconc
  · rw [hset1]; exact contDiffOn_const.mul (contDiffOn_id.sqrt fun s hs ↦ hs.ne')
  · intro s hs _
    rw [(hderiv_at s hs).deriv]
    exact div_pos one_pos (Real.sqrt_pos.mpr hs)
  · intro x _ _ hx_gt _ hne
    have hval : ∀ z : EuclideanSpace ℝ (Fin 1), (f z).toReal = ‖z - p‖ ^ 2 / 2 := fun z ↦ by
      rw [show f z = (witnessLoss (z, p) : EReal) from rfl, witnessLoss_toEReal,
        EReal.toReal_coe, EuclideanSpace.norm_sq_eq, Fin.sum_univ_one]
      simp [Real.norm_eq_abs, sq_abs]
    have hgap_pos : 0 < (f x).toReal - (f x₀).toReal := sub_pos.mpr hx_gt
    have hgap_le : (f x).toReal - (f x₀).toReal ≤ ‖x - p‖ ^ 2 / 2 := by
      rw [hval x, hval x₀]
      linarith [sq_nonneg ‖x₀ - p‖]
    have hxp_pos : 0 < ‖x - p‖ := by
      have hpos : 0 < ‖x - p‖ ^ 2 / 2 := lt_of_lt_of_le hgap_pos hgap_le
      by_contra hle
      have h0 : ‖x - p‖ = 0 := le_antisymm (not_lt.mp hle) (norm_nonneg _)
      rw [h0] at hpos
      norm_num at hpos
    have hsqrt_le : Real.sqrt ((f x).toReal - (f x₀).toReal) ≤ ‖x - p‖ / Real.sqrt 2 := by
      calc Real.sqrt ((f x).toReal - (f x₀).toReal) ≤
            Real.sqrt (‖x - p‖ ^ 2 / 2) := Real.sqrt_le_sqrt hgap_le
        _ = ‖x - p‖ / Real.sqrt 2 := by rw [Real.sqrt_div (sq_nonneg _), Real.sqrt_sq hxp_pos.le]
    have hderiv_ge : Real.sqrt 2 / ‖x - p‖ ≤ deriv φ ((f x).toReal - (f x₀).toReal) := by
      rw [(hderiv_at _ hgap_pos).deriv]
      have hdiv : Real.sqrt 2 / ‖x - p‖ = 1 / (‖x - p‖ / Real.sqrt 2) := by field_simp
      rw [hdiv]
      exact one_div_le_one_div_of_le (Real.sqrt_pos.mpr hgap_pos) hsqrt_le
    have hsub_eq : limitingSubdiff f x = {x - p} := by
      have hp := partialSubdiff_witnessLoss x p
      rw [partialSubdiff_def] at hp
      exact hp
    have hdist : ‖x - p‖ ≤ Metric.infDist 0 (limitingSubdiff f x) :=
      (Metric.le_infDist hne).mpr fun v hv ↦ by
        rw [hsub_eq, Set.mem_singleton_iff] at hv
        rw [hv, dist_zero_left]
    have hge1 : 1 ≤ Real.sqrt 2 := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
    calc (1 : ℝ) ≤ Real.sqrt 2 := hge1
      _ = (Real.sqrt 2 / ‖x - p‖) * ‖x - p‖ := by field_simp [hxp_pos.ne']
      _ ≤ deriv φ ((f x).toReal - (f x₀).toReal) *
          Metric.infDist 0 (limitingSubdiff f x) :=
          mul_le_mul hderiv_ge hdist (norm_nonneg _)
            ((by positivity : 0 ≤ Real.sqrt 2 / ‖x - p‖).trans hderiv_ge)

/-- Concrete randomized algorithmic update on `Bool × ℝ¹ × ℝ¹ × Bool → ℝ¹` switching between
randomized gradient descent (`h = true`) and a constant drift (`h = false`). -/
def witnessAlgo :
    Bool → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → Bool → EuclideanSpace ℝ (Fin 1)
  | true, p, z, r => z - (if r then (1 / 2 : ℝ) else (1 / 4 : ℝ)) • (z - p)
  | false, _, z, _ => z + EuclideanSpace.single (0 : Fin 1) (1 : ℝ)

theorem witnessAlgo_def :
    witnessAlgo = fun (h : Bool) (p z : EuclideanSpace ℝ (Fin 1)) (r : Bool) ↦
      match h with
      | true => z - (if r then (1 / 2 : ℝ) else (1 / 4 : ℝ)) • (z - p)
      | false => z + EuclideanSpace.single (0 : Fin 1) (1 : ℝ) := by
  ext h p z r i
  cases h <;> rfl

private lemma witnessAlgo_true_sub (p z : EuclideanSpace ℝ (Fin 1)) (r : Bool) :
    witnessAlgo true p z r - p =
      (if r then (1 / 2 : ℝ) else (3 / 4 : ℝ)) • (z - p) := by
  ext i
  cases r <;> simp [witnessAlgo] <;> ring

private lemma witnessAlgo_true_step (p z : EuclideanSpace ℝ (Fin 1)) (r : Bool) :
    witnessAlgo true p z r - z =
      (-(if r then (1 / 2 : ℝ) else (1 / 4 : ℝ))) • (z - p) := by
  ext i
  cases r <;> simp [witnessAlgo]

private lemma witnessAlgo_true_mem_setGood (p z₀ : EuclideanSpace ℝ (Fin 1)) (r : ℕ → Bool)
    (v : SetValuedMap.dom (partialSubdiff witnessLoss) → EuclideanSpace ℝ (Fin 1))
    (hv_eq : ∀ zp : SetValuedMap.dom (partialSubdiff witnessLoss), v zp = zp.1.1 - zp.1.2) :
    (p, iterState witnessAlgo true p z₀ r) ∈ setGood witnessLoss v := by
  let ξ := iterState witnessAlgo true p z₀ r
  have hξ_succ : ∀ t : ℕ, ξ (t + 1) = witnessAlgo true p (ξ t) (r (t + 1)) := fun t ↦
    iterState_succ witnessAlgo true p z₀ r t
  have hdom : ∀ t : ℕ, (ξ t, p) ∈ SetValuedMap.dom (partialSubdiff witnessLoss) := fun t ↦ by
    rw [SetValuedMap.mem_dom_iff, partialSubdiff_witnessLoss]
    exact ⟨ξ t - p, rfl⟩
  have hnorm_step : ∀ t : ℕ, ‖ξ (t + 1) - ξ t‖ =
      (if r (t + 1) then (1 / 2 : ℝ) else (1 / 4 : ℝ)) * ‖ξ t - p‖ := fun t ↦ by
    rw [hξ_succ t, witnessAlgo_true_step, norm_smul, Real.norm_eq_abs, abs_neg]
    cases r (t + 1) <;> norm_num
  have hnorm_next : ∀ t : ℕ, ‖ξ (t + 1) - p‖ =
      (if r (t + 1) then (1 / 2 : ℝ) else (3 / 4 : ℝ)) * ‖ξ t - p‖ := fun t ↦ by
    rw [hξ_succ t, witnessAlgo_true_sub, norm_smul, Real.norm_eq_abs]
    cases r (t + 1) <;> norm_num
  have hloss_val : ∀ z : EuclideanSpace ℝ (Fin 1),
      (witnessLoss (z, p)).toReal = ‖z - p‖ ^ 2 / 2 := fun z ↦ by
    rw [witnessLoss_toReal, EuclideanSpace.norm_sq_eq, Fin.sum_univ_one]
    simp [Real.norm_eq_abs, sq_abs]
  have hdesc : (p, ξ) ∈ setDesc witnessLoss := by
    rw [mem_setDesc_iff]
    refine ⟨fun t ↦ witnessLoss_ne_top _, 1 / 2, by norm_num, fun t ↦ ?_⟩
    rw [hloss_val (ξ (t + 1)), hloss_val (ξ t), hnorm_next t, hnorm_step t]
    cases r (t + 1) <;> simp only [↓reduceIte, Bool.false_eq_true] <;>
      nlinarith [sq_nonneg ‖ξ t - p‖]
  have herr : (p, ξ) ∈ setErr witnessLoss v := by
    rw [mem_setErr_iff]
    refine ⟨hdom, 3, by norm_num, fun t ↦ ?_⟩
    rw [extendSubdiffSel_of_mem v 0 (hdom (t + 1)), hv_eq, hnorm_next t, hnorm_step t]
    cases r (t + 1) <;> simp only [↓reduceIte, Bool.false_eq_true] <;>
      nlinarith [norm_nonneg (ξ t - p)]
  have hle_diff : ∀ t : ℕ, ‖ξ t - p‖ ≤ ‖z₀ - p‖ := fun t ↦ by
    induction t with
    | zero => simp [ξ]
    | succ k ih =>
      rw [hnorm_next k]
      have hfac : (if r (k + 1) then (1 / 2 : ℝ) else (3 / 4 : ℝ)) ≤ 1 := by
        cases r (k + 1) <;> norm_num
      exact (mul_le_of_le_one_left (norm_nonneg _) hfac).trans ih
  have hbound : (p, ξ) ∈ setBound := by
    rw [mem_setBound_iff, mem_setBoundTilde_iff]
    refine ⟨‖p‖ + ‖z₀ - p‖, add_nonneg (norm_nonneg _) (norm_nonneg _), fun t ↦ ?_⟩
    calc ‖ξ t‖ = ‖(ξ t - p) + p‖ := by rw [sub_add_cancel]
      _ ≤ ‖ξ t - p‖ + ‖p‖ := norm_add_le _ _
      _ ≤ ‖z₀ - p‖ + ‖p‖ := add_le_add (hle_diff t) le_rfl
      _ = ‖p‖ + ‖z₀ - p‖ := add_comm _ _
  exact mem_setGood_iff.mpr ⟨hdesc, herr, hbound⟩

private lemma isProbabilityMeasure_twoPoint_bool {a b : ℝ≥0} (hab : a + b = 1) :
    IsProbabilityMeasure (a • Measure.dirac true + b • Measure.dirac false) := by
  refine ⟨?_⟩
  simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, measure_univ,
    ENNReal.smul_def, smul_eq_mul, mul_one]
  rw [← ENNReal.coe_add, hab, ENNReal.coe_one]

private lemma isProbabilityMeasure_twoPoint_eucl (x y : EuclideanSpace ℝ (Fin 1)) :
    IsProbabilityMeasure ((1 / 2 : ℝ≥0) • Measure.dirac x + (1 / 2 : ℝ≥0) • Measure.dirac y) := by
  refine ⟨?_⟩
  simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, measure_univ,
    ENNReal.smul_def, smul_eq_mul, mul_one]
  rw [← ENNReal.coe_add]
  norm_num

/-- **Intended-domain non-vacuity witness**: constructs a nontrivial Polish/Borel L2O system on
`EuclideanSpace ℝ (Fin 1)` with randomized gradient descent (`H = Bool`, `R = Bool`),
non-point-mass `P_I`, `P_P`, `P_R`, `P_H ≠ ρ` (`0 < klDiv ρ P_H < ∞`), and a nonempty
high-probability dataset event `E ⊆ Fin 4 → ℝ¹` on which `thm_convergence_C1_functions` certifies
a strictly positive convergence lower bound. -/
theorem exists_nontrivial_l2o_convergence_witness :
    ∃ (P_H : Measure Bool) (P_I P_P : Measure (EuclideanSpace ℝ (Fin 1))) (P_R : Measure Bool)
      (ρ : Measure Bool)
      (ℓ : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) → ℝ≥0∞)
      (algo : Bool → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → Bool →
        EuclideanSpace ℝ (Fin 1))
      (v : SetValuedMap.dom (partialSubdiff ℓ) → EuclideanSpace ℝ (Fin 1)),
      IsProbabilityMeasure P_H ∧ IsProbabilityMeasure P_I ∧
      IsProbabilityMeasure P_P ∧ IsProbabilityMeasure P_R ∧
      IsProbabilityMeasure ρ ∧ ρ ≠ P_H ∧
      InformationTheory.klDiv ρ P_H ≠ ∞ ∧ 0 < (InformationTheory.klDiv ρ P_H).toReal ∧
      IsAlgorithmMeasurable ℓ algo ∧ IsNonsmoothLoss ℓ ∧
      (∀ p, IsPaperKLFunction (fun z ↦ (ℓ (z, p) : EReal))) ∧
      Measurable v ∧ (∀ zp, v zp ∈ partialSubdiff ℓ zp.1) ∧
      ∃ E : Set (Fin 4 → EuclideanSpace ℝ (Fin 1)), MeasurableSet E ∧
        1 / 2 ≤ (dataMeasure P_P 4).real E ∧ E.Nonempty ∧
        ∀ S ∈ E,
          0 < 1 - ProbabilityTheory.catoniPhiInv ((4 : ℝ) / ((4 : ℕ) : ℝ))
              (((4 : ℕ) : ℝ)⁻¹ * ∑ n : Fin 4,
                  ∫ h, trajEventProb algo P_I P_R (setGood ℓ v)ᶜ h (S n) ∂ρ +
                ((InformationTheory.klDiv ρ P_H).toReal + Real.log (1 / (1 / 2 : ℝ))) / 4) ∧
          1 - ProbabilityTheory.catoniPhiInv ((4 : ℝ) / ((4 : ℕ) : ℝ))
              (((4 : ℕ) : ℝ)⁻¹ * ∑ n : Fin 4,
                  ∫ h, trajEventProb algo P_I P_R (setGood ℓ v)ᶜ h (S n) ∂ρ +
                ((InformationTheory.klDiv ρ P_H).toReal + Real.log (1 / (1 / 2 : ℝ))) / 4) ≤
            ∫ h, (jointParamTrajGivenHMeasure algo P_I P_P P_R h).real (setConv ℓ) ∂ρ := by
  let e1 : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single (0 : Fin 1) (1 : ℝ)
  let P_H : Measure Bool := (2⁻¹ : ℝ≥0) • Measure.dirac true + (2⁻¹ : ℝ≥0) • Measure.dirac false
  let P_I : Measure (EuclideanSpace ℝ (Fin 1)) :=
    (1 / 2 : ℝ≥0) • Measure.dirac 0 + (1 / 2 : ℝ≥0) • Measure.dirac e1
  let P_P : Measure (EuclideanSpace ℝ (Fin 1)) :=
    (1 / 2 : ℝ≥0) • Measure.dirac 0 + (1 / 2 : ℝ≥0) • Measure.dirac e1
  let P_R : Measure Bool := (2⁻¹ : ℝ≥0) • Measure.dirac true + (2⁻¹ : ℝ≥0) • Measure.dirac false
  let ρ : Measure Bool := Measure.dirac true
  let v : SetValuedMap.dom (partialSubdiff witnessLoss) → EuclideanSpace ℝ (Fin 1) :=
    fun zp ↦ zp.1.1 - zp.1.2
  have hPH : IsProbabilityMeasure P_H := isProbabilityMeasure_twoPoint_bool (by norm_num)
  have hPI : IsProbabilityMeasure P_I := isProbabilityMeasure_twoPoint_eucl 0 e1
  have hPP : IsProbabilityMeasure P_P := isProbabilityMeasure_twoPoint_eucl 0 e1
  have hPR : IsProbabilityMeasure P_R := isProbabilityMeasure_twoPoint_bool (by norm_num)
  have hρ : IsProbabilityMeasure ρ := inferInstance
  have hρ_ne : ρ ≠ P_H := by
    intro heq
    have h1 := congr_arg (fun m : Measure Bool ↦ m.real {false}) heq
    simp [ρ, P_H, Measure.real] at h1
  have hkl_eq : InformationTheory.klDiv ρ P_H = ENNReal.ofReal (Real.log 2) :=
    InformationTheory.klDiv_dirac_midpoint_of_ne (by decide : true ≠ false)
  have hkl_fin : InformationTheory.klDiv ρ P_H ≠ ∞ := by
    rw [hkl_eq]
    exact ENNReal.ofReal_ne_top
  have hkl_pos : 0 < (InformationTheory.klDiv ρ P_H).toReal := by
    rw [hkl_eq, ENNReal.toReal_ofReal (Real.log_nonneg (by norm_num))]
    exact Real.log_pos (by norm_num)
  have halgo_meas :
      Measurable (fun x : Bool × EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) × Bool ↦
        witnessAlgo x.1 x.2.1 x.2.2.1 x.2.2.2) := by
    let p : Bool × EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) × Bool →
        EuclideanSpace ℝ (Fin 1) := fun x ↦ x.2.1
    let z : Bool × EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) × Bool →
        EuclideanSpace ℝ (Fin 1) := fun x ↦ x.2.2.1
    have hp : Measurable p := measurable_fst.comp measurable_snd
    have hz : Measurable z := measurable_fst.comp (measurable_snd.comp measurable_snd)
    have hr : Measurable (fun x : Bool × EuclideanSpace ℝ (Fin 1) ×
        EuclideanSpace ℝ (Fin 1) × Bool ↦ x.2.2.2) :=
      measurable_snd.comp (measurable_snd.comp measurable_snd)
    have hr_step : Measurable (fun x : Bool × EuclideanSpace ℝ (Fin 1) ×
        EuclideanSpace ℝ (Fin 1) × Bool ↦
        if x.2.2.2 then (1 / 2 : ℝ) else (1 / 4 : ℝ)) :=
      (Measurable.of_discrete
        (f := fun b : Bool ↦ if b then (1 / 2 : ℝ) else (1 / 4 : ℝ))).comp hr
    have hbranch_t : Measurable (fun x : Bool × EuclideanSpace ℝ (Fin 1) ×
        EuclideanSpace ℝ (Fin 1) × Bool ↦
        z x - (if x.2.2.2 then (1 / 2 : ℝ) else (1 / 4 : ℝ)) • (z x - p x)) :=
      hz.sub (hr_step.smul (hz.sub hp))
    have hbranch_f : Measurable (fun x : Bool × EuclideanSpace ℝ (Fin 1) ×
        EuclideanSpace ℝ (Fin 1) × Bool ↦ z x + e1) :=
      hz.add measurable_const
    have heq : (fun x : Bool × EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) × Bool ↦
        witnessAlgo x.1 x.2.1 x.2.2.1 x.2.2.2) =
        fun x ↦ if x.1 = true then
          z x - (if x.2.2.2 then (1 / 2 : ℝ) else (1 / 4 : ℝ)) • (z x - p x)
        else z x + e1 := by
      ext x i
      cases x with
      | mk h rest => cases h <;> rfl
    rw [heq]
    exact Measurable.ite ((measurableSet_singleton true).preimage measurable_fst)
      hbranch_t hbranch_f
  have hAlg : IsAlgorithmMeasurable witnessLoss witnessAlgo := by
    rw [isAlgorithmMeasurable_iff]
    exact ⟨isNonsmoothLoss_witnessLoss.measurable_loss, halgo_meas⟩
  have hv_meas : Measurable v :=
    ((continuous_fst.sub continuous_snd).comp continuous_subtype_val).measurable
  have hv_mem : ∀ zp : SetValuedMap.dom (partialSubdiff witnessLoss),
      v zp ∈ partialSubdiff witnessLoss zp.1 := fun zp ↦ by
    rw [partialSubdiff_witnessLoss, Set.mem_singleton_iff]
  obtain ⟨E, hE_meas, hE_prob, hE_bd⟩ :=
    thm_convergence_C1_functions P_H P_I P_P P_R (N := 4) (by norm_num) hAlg
      isNonsmoothLoss_witnessLoss isPaperKLFunction_witnessLoss hv_meas hv_mem
      (lam := 4) (by norm_num) (ε := 1 / 2) (by norm_num)
  have hE_prob' : (1 / 2 : ℝ) ≤ (dataMeasure P_P 4).real E := by linarith
  have hE_ne : E.Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    rw [hemp, measureReal_empty] at hE_prob'
    norm_num at hE_prob'
  refine ⟨P_H, P_I, P_P, P_R, ρ, witnessLoss, witnessAlgo, v,
    hPH, hPI, hPP, hPR, hρ, hρ_ne, hkl_fin, hkl_pos, hAlg, isNonsmoothLoss_witnessLoss,
    isPaperKLFunction_witnessLoss, hv_meas, hv_mem, E, hE_meas, hE_prob', hE_ne, fun S hS ↦ ?_⟩
  have hmain := hE_bd S hS ρ hkl_fin
  have hprob_zero : ∀ p' : EuclideanSpace ℝ (Fin 1),
      trajEventProb witnessAlgo P_I P_R (setGood witnessLoss v)ᶜ true p' = 0 := fun p' ↦ by
    rw [trajEventProb_apply, trajGivenHPMeasure_def]
    have hpre_empty :
        (fun zr : EuclideanSpace ℝ (Fin 1) × (ℕ → Bool) ↦
          iterState witnessAlgo true p' zr.1 zr.2) ⁻¹'
            {ξ : ℕ → EuclideanSpace ℝ (Fin 1) | (p', ξ) ∈ (setGood witnessLoss v)ᶜ} = ∅ := by
      ext zr
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_compl_iff, Set.mem_empty_iff_false,
        iff_false, not_not]
      exact witnessAlgo_true_mem_setGood p' zr.1 zr.2 v (fun _ ↦ rfl)
    have hslice_meas : MeasurableSet
        {ξ : ℕ → EuclideanSpace ℝ (Fin 1) | (p', ξ) ∈ (setGood witnessLoss v)ᶜ} :=
      (measurableSet_setGood isNonsmoothLoss_witnessLoss hv_meas).compl.preimage
        measurable_prodMk_left
    have halgo_t : Measurable (fun zr : EuclideanSpace ℝ (Fin 1) × Bool ↦
        witnessAlgo true p' zr.1 zr.2) :=
      halgo_meas.comp
        ((measurable_const (a := true)).prodMk
          ((measurable_const (a := p')).prodMk (measurable_fst.prodMk measurable_snd)))
    rw [measureReal_def, Measure.map_apply (measurable_iterState_apply halgo_t) hslice_meas,
      hpre_empty, measure_empty, ENNReal.toReal_zero]
  have hemp_zero : ((4 : ℕ) : ℝ)⁻¹ * ∑ n : Fin 4,
      ∫ h, trajEventProb witnessAlgo P_I P_R (setGood witnessLoss v)ᶜ h (S n) ∂ρ = 0 := by
    have hterm : ∀ n : Fin 4,
        ∫ h, trajEventProb witnessAlgo P_I P_R (setGood witnessLoss v)ᶜ h (S n) ∂ρ = 0 :=
      fun n ↦ by
        rw [show ρ = Measure.dirac true from rfl, integral_dirac _ true, hprob_zero (S n)]
    simp_rw [hterm]
    norm_num
  have hkl_val : (InformationTheory.klDiv ρ P_H).toReal = Real.log 2 := by
    rw [hkl_eq, ENNReal.toReal_ofReal (Real.log_nonneg (by norm_num))]
  have harg_lt : ((4 : ℕ) : ℝ)⁻¹ * ∑ n : Fin 4,
        ∫ h, trajEventProb witnessAlgo P_I P_R (setGood witnessLoss v)ᶜ h (S n) ∂ρ +
      ((InformationTheory.klDiv ρ P_H).toReal + Real.log (1 / (1 / 2 : ℝ))) / 4 < 1 := by
    rw [hemp_zero, hkl_val, one_div_one_div, zero_add]
    have hlog2 : Real.log 2 < 1 := lt_trans Real.log_two_lt_d9 (by norm_num)
    linarith
  have hcat_lt : ProbabilityTheory.catoniPhiInv ((4 : ℝ) / ((4 : ℕ) : ℝ))
      (((4 : ℕ) : ℝ)⁻¹ * ∑ n : Fin 4,
          ∫ h, trajEventProb witnessAlgo P_I P_R (setGood witnessLoss v)ᶜ h (S n) ∂ρ +
        ((InformationTheory.klDiv ρ P_H).toReal + Real.log (1 / (1 / 2 : ℝ))) / 4) < 1 := by
    rw [show (4 : ℝ) / ((4 : ℕ) : ℝ) = 1 by norm_num]
    exact (ProbabilityTheory.strictMono_catoniPhiInv zero_lt_one harg_lt).trans_eq
      (ProbabilityTheory.catoniPhiInv_one one_ne_zero)
  exact ⟨sub_pos.mpr hcat_lt, hmain⟩

/-- Remark 7.7(i) (`sections/theory.tex:L109-110`): strict inclusion
`setGood witnessLoss v ⊂ setConv witnessLoss`, witnessing that trajectories can converge to a
critical point (`∈ setConv`) without satisfying sufficient decrease at every step (`∉ setGood`). -/
theorem strictSubset_setGood_setConv_witnessLoss
    {v : SetValuedMap.dom (partialSubdiff witnessLoss) → EuclideanSpace ℝ (Fin 1)}
    (hv_mem : ∀ zp : SetValuedMap.dom (partialSubdiff witnessLoss),
      v zp ∈ partialSubdiff witnessLoss zp.1) :
    setGood witnessLoss v ⊂ setConv witnessLoss := by
  refine Set.ssubset_iff_subset_ne.mpr
    ⟨setGood_subset_setConv isNonsmoothLoss_witnessLoss hv_mem isPaperKLFunction_witnessLoss, ?_⟩
  intro heq
  let e1 : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single (0 : Fin 1) (1 : ℝ)
  let ξ : ℕ → EuclideanSpace ℝ (Fin 1) := fun t ↦ if t = 1 then e1 else 0
  have hξ_lim : Filter.Tendsto ξ Filter.atTop (𝓝 (0 : EuclideanSpace ℝ (Fin 1))) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 2] with t ht
    have hne : t ≠ 1 := by omega
    simp [ξ, hne]
  have hcrit : (0 : EuclideanSpace ℝ (Fin 1)) ∈ critSection witnessLoss 0 := by
    rw [mem_critSection_iff, mem_setCrit_iff, partialSubdiff_witnessLoss, sub_zero]
    exact Set.mem_singleton _
  have hconv : ((0 : EuclideanSpace ℝ (Fin 1)), ξ) ∈ setConv witnessLoss :=
    mem_setConv_iff.mpr ⟨0, hcrit, hξ_lim⟩
  rw [← heq, mem_setGood_iff] at hconv
  rcases (mem_setDesc_iff.mp hconv.1).2 with ⟨a, ha_pos, hstep⟩
  have h0 := hstep 0
  have hval0 : (witnessLoss (ξ 0, 0)).toReal = 0 := by
    simp [ξ]
  have hval1 : (witnessLoss (ξ 1, 0)).toReal = 1 / 2 := by
    simp [ξ, e1]
  rw [hval0, hval1] at h0
  have hnonneg : 0 ≤ a * ‖ξ 1 - ξ 0‖ ^ 2 := mul_nonneg ha_pos.le (sq_nonneg _)
  linarith

/-- Non-vacuity witness for `IsAlgorithmMeasurable` (`Assumption 6.2`) on `(witnessLoss,
witnessAlgo)`. -/
theorem nonvacuity_isAlgorithmMeasurable :
    IsAlgorithmMeasurable witnessLoss witnessAlgo := by
  let pProj : Bool × EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) × Bool →
      EuclideanSpace ℝ (Fin 1) := fun x ↦ x.2.1
  let zProj : Bool × EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) × Bool →
      EuclideanSpace ℝ (Fin 1) := fun x ↦ x.2.2.1
  have hp : Measurable pProj := measurable_fst.comp measurable_snd
  have hz : Measurable zProj := measurable_fst.comp (measurable_snd.comp measurable_snd)
  have hr : Measurable (fun x : Bool × EuclideanSpace ℝ (Fin 1) ×
      EuclideanSpace ℝ (Fin 1) × Bool ↦ x.2.2.2) :=
    measurable_snd.comp (measurable_snd.comp measurable_snd)
  have hr_step : Measurable (fun x : Bool × EuclideanSpace ℝ (Fin 1) ×
      EuclideanSpace ℝ (Fin 1) × Bool ↦
      if x.2.2.2 then (1 / 2 : ℝ) else (1 / 4 : ℝ)) :=
    (Measurable.of_discrete
      (f := fun b : Bool ↦ if b then (1 / 2 : ℝ) else (1 / 4 : ℝ))).comp hr
  have hbt : Measurable (fun x : Bool × EuclideanSpace ℝ (Fin 1) ×
      EuclideanSpace ℝ (Fin 1) × Bool ↦
      zProj x - (if x.2.2.2 then (1 / 2 : ℝ) else (1 / 4 : ℝ)) • (zProj x - pProj x)) :=
    hz.sub (hr_step.smul (hz.sub hp))
  have hbf : Measurable (fun x : Bool × EuclideanSpace ℝ (Fin 1) ×
      EuclideanSpace ℝ (Fin 1) × Bool ↦
      zProj x + EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) :=
    hz.add measurable_const
  have heq : (fun x : Bool × EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) × Bool ↦
      witnessAlgo x.1 x.2.1 x.2.2.1 x.2.2.2) =
      fun x ↦ if x.1 = true then
        zProj x - (if x.2.2.2 then (1 / 2 : ℝ) else (1 / 4 : ℝ)) • (zProj x - pProj x)
      else zProj x + EuclideanSpace.single (0 : Fin 1) (1 : ℝ) := by
    ext x i
    cases x with
    | mk h _ => cases h <;> rfl
  refine IsAlgorithmMeasurable.mk isNonsmoothLoss_witnessLoss.measurable_loss ?_
  rw [heq]
  exact Measurable.ite ((measurableSet_singleton true).preimage measurable_fst) hbt hbf

/-- Non-vacuity witness for `thm_convergence_C1_functions_polish` instantiating all four Polish
probability spaces (`Ass:polish_spaces`), `Ass:algorithm_measurable`, `Ass:nonsmooth_loss`, and
strictly positive Catoni PAC-Bayes convergence bound simultaneously. -/
theorem nonvacuity_thm_convergence_C1_functions_polish :
    ∃ (P_H : Measure Bool) (P_I P_P : Measure (EuclideanSpace ℝ (Fin 1))) (P_R : Measure Bool)
      (ρ : Measure Bool)
      (v : SetValuedMap.dom (partialSubdiff witnessLoss) → EuclideanSpace ℝ (Fin 1)),
      IsPolishProbSpace P_H ∧ IsPolishProbSpace P_I ∧
      IsPolishProbSpace P_P ∧ IsPolishProbSpace P_R ∧
      ρ ∈ absContProbMeasures P_H ∧ ρ ≠ P_H ∧
      InformationTheory.klDiv ρ P_H ≠ ∞ ∧ 0 < (InformationTheory.klDiv ρ P_H).toReal ∧
      IsAlgorithmMeasurable witnessLoss witnessAlgo ∧ IsNonsmoothLoss witnessLoss ∧
      (∀ p, IsPaperKLFunction (fun z ↦ (witnessLoss (z, p) : EReal))) ∧
      Measurable v ∧ (∀ zp, v zp ∈ partialSubdiff witnessLoss zp.1) ∧
      ∃ E : Set (Fin 4 → EuclideanSpace ℝ (Fin 1)), MeasurableSet E ∧
        1 / 2 ≤ (dataMeasure P_P 4).real E ∧ E.Nonempty ∧
        ∀ S ∈ E,
          0 < 1 - ProbabilityTheory.catoniPhiInv ((4 : ℝ) / ((4 : ℕ) : ℝ))
              (((4 : ℕ) : ℝ)⁻¹ * ∑ n : Fin 4,
                  ∫ h, trajEventProb witnessAlgo P_I P_R (setGood witnessLoss v)ᶜ h (S n) ∂ρ +
                ((InformationTheory.klDiv ρ P_H).toReal + Real.log (1 / (1 / 2 : ℝ))) / 4) ∧
          1 - ProbabilityTheory.catoniPhiInv ((4 : ℝ) / ((4 : ℕ) : ℝ))
              (((4 : ℕ) : ℝ)⁻¹ * ∑ n : Fin 4,
                  ∫ h, trajEventProb witnessAlgo P_I P_R (setGood witnessLoss v)ᶜ h (S n) ∂ρ +
                ((InformationTheory.klDiv ρ P_H).toReal + Real.log (1 / (1 / 2 : ℝ))) / 4) ≤
            ∫ h, (jointParamTrajGivenHMeasure witnessAlgo P_I P_P P_R h).real
              (setConv witnessLoss) ∂ρ := by
  let e1 : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single (0 : Fin 1) (1 : ℝ)
  let P_H : Measure Bool := (2⁻¹ : ℝ≥0) • Measure.dirac true + (2⁻¹ : ℝ≥0) • Measure.dirac false
  let P_I : Measure (EuclideanSpace ℝ (Fin 1)) :=
    (1 / 2 : ℝ≥0) • Measure.dirac 0 + (1 / 2 : ℝ≥0) • Measure.dirac e1
  let P_P : Measure (EuclideanSpace ℝ (Fin 1)) :=
    (1 / 2 : ℝ≥0) • Measure.dirac 0 + (1 / 2 : ℝ≥0) • Measure.dirac e1
  let P_R : Measure Bool := (2⁻¹ : ℝ≥0) • Measure.dirac true + (2⁻¹ : ℝ≥0) • Measure.dirac false
  let ρ : Measure Bool := Measure.dirac true
  let v : SetValuedMap.dom (partialSubdiff witnessLoss) → EuclideanSpace ℝ (Fin 1) :=
    fun zp ↦ zp.1.1 - zp.1.2
  have _ : IsProbabilityMeasure P_H := isProbabilityMeasure_twoPoint_bool (by norm_num)
  have _ : IsProbabilityMeasure P_I := isProbabilityMeasure_twoPoint_eucl 0 e1
  have _ : IsProbabilityMeasure P_P := isProbabilityMeasure_twoPoint_eucl 0 e1
  have _ : IsProbabilityMeasure P_R := isProbabilityMeasure_twoPoint_bool (by norm_num)
  have hPH : IsPolishProbSpace P_H := IsPolishProbSpace.of_instances P_H
  have hPI : IsPolishProbSpace P_I := IsPolishProbSpace.of_instances P_I
  have hPP : IsPolishProbSpace P_P := IsPolishProbSpace.of_instances P_P
  have hPR : IsPolishProbSpace P_R := IsPolishProbSpace.of_instances P_R
  have hρ_ac : ρ ≪ P_H := by
    refine Measure.AbsolutelyContinuous.mk fun s _ hs ↦ ?_
    simp only [P_H, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
      ENNReal.smul_def, smul_eq_mul, add_eq_zero, mul_eq_zero] at hs
    rcases hs.1 with h2 | htrue
    · norm_num at h2
    · exact htrue
  have hρ_mem : ρ ∈ absContProbMeasures P_H :=
    mem_absContProbMeasures_iff.mpr ⟨hρ_ac, inferInstance⟩
  have hρ_ne : ρ ≠ P_H := by
    intro heq
    have h1 := congr_arg (fun m : Measure Bool ↦ m.real {false}) heq
    simp [ρ, P_H, Measure.real] at h1
  have hkl_eq : InformationTheory.klDiv ρ P_H = ENNReal.ofReal (Real.log 2) :=
    InformationTheory.klDiv_dirac_midpoint_of_ne (by decide : true ≠ false)
  have hkl_fin : InformationTheory.klDiv ρ P_H ≠ ∞ := by
    rw [hkl_eq]
    exact ENNReal.ofReal_ne_top
  have hkl_pos : 0 < (InformationTheory.klDiv ρ P_H).toReal := by
    rw [hkl_eq, ENNReal.toReal_ofReal (Real.log_nonneg (by norm_num))]
    exact Real.log_pos (by norm_num)
  have hAlg : IsAlgorithmMeasurable witnessLoss witnessAlgo := nonvacuity_isAlgorithmMeasurable
  have hv_meas : Measurable v :=
    ((continuous_fst.sub continuous_snd).comp continuous_subtype_val).measurable
  have hv_mem : ∀ zp : SetValuedMap.dom (partialSubdiff witnessLoss),
      v zp ∈ partialSubdiff witnessLoss zp.1 := fun zp ↦ by
    rw [partialSubdiff_witnessLoss, Set.mem_singleton_iff]
  obtain ⟨E, hE_meas, hE_prob, hE_bd⟩ :=
    thm_convergence_C1_functions_polish hPH hPI hPP hPR (N := 4) (by norm_num) hAlg
      isNonsmoothLoss_witnessLoss isPaperKLFunction_witnessLoss hv_meas hv_mem
      (lam := 4) (by norm_num) (ε := 1 / 2) (by norm_num)
  have hE_prob' : (1 / 2 : ℝ) ≤ (dataMeasure P_P 4).real E := by linarith
  have hE_ne : E.Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    rw [hemp, measureReal_empty] at hE_prob'
    norm_num at hE_prob'
  refine ⟨P_H, P_I, P_P, P_R, ρ, v, hPH, hPI, hPP, hPR, hρ_mem, hρ_ne, hkl_fin, hkl_pos,
    hAlg, isNonsmoothLoss_witnessLoss, isPaperKLFunction_witnessLoss, hv_meas, hv_mem,
    E, hE_meas, hE_prob', hE_ne, fun S hS ↦ ?_⟩
  have hmain := hE_bd S hS ρ hkl_fin
  have hprob_zero : ∀ p' : EuclideanSpace ℝ (Fin 1),
      trajEventProb witnessAlgo P_I P_R (setGood witnessLoss v)ᶜ true p' = 0 := fun p' ↦ by
    rw [trajEventProb_apply, trajGivenHPMeasure_def]
    have hpre_empty :
        (fun zr : EuclideanSpace ℝ (Fin 1) × (ℕ → Bool) ↦
          iterState witnessAlgo true p' zr.1 zr.2) ⁻¹'
            {ξ : ℕ → EuclideanSpace ℝ (Fin 1) | (p', ξ) ∈ (setGood witnessLoss v)ᶜ} = ∅ := by
      ext zr
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_compl_iff, Set.mem_empty_iff_false,
        iff_false, not_not]
      exact witnessAlgo_true_mem_setGood p' zr.1 zr.2 v (fun _ ↦ rfl)
    have hslice_meas : MeasurableSet
        {ξ : ℕ → EuclideanSpace ℝ (Fin 1) | (p', ξ) ∈ (setGood witnessLoss v)ᶜ} :=
      (measurableSet_setGood isNonsmoothLoss_witnessLoss hv_meas).compl.preimage
        measurable_prodMk_left
    have halgo_t : Measurable (fun zr : EuclideanSpace ℝ (Fin 1) × Bool ↦
        witnessAlgo true p' zr.1 zr.2) :=
      hAlg.measurable_algo.comp
        ((measurable_const (a := true)).prodMk
          ((measurable_const (a := p')).prodMk (measurable_fst.prodMk measurable_snd)))
    rw [measureReal_def, Measure.map_apply (measurable_iterState_apply halgo_t) hslice_meas,
      hpre_empty, measure_empty, ENNReal.toReal_zero]
  have hemp_zero : ((4 : ℕ) : ℝ)⁻¹ * ∑ n : Fin 4,
      ∫ h, trajEventProb witnessAlgo P_I P_R (setGood witnessLoss v)ᶜ h (S n) ∂ρ = 0 := by
    have hterm : ∀ n : Fin 4,
        ∫ h, trajEventProb witnessAlgo P_I P_R (setGood witnessLoss v)ᶜ h (S n) ∂ρ = 0 :=
      fun n ↦ by
        rw [show ρ = Measure.dirac true from rfl, integral_dirac _ true, hprob_zero (S n)]
    simp_rw [hterm]
    norm_num
  have hkl_val : (InformationTheory.klDiv ρ P_H).toReal = Real.log 2 := by
    rw [hkl_eq, ENNReal.toReal_ofReal (Real.log_nonneg (by norm_num))]
  have harg_lt : ((4 : ℕ) : ℝ)⁻¹ * ∑ n : Fin 4,
        ∫ h, trajEventProb witnessAlgo P_I P_R (setGood witnessLoss v)ᶜ h (S n) ∂ρ +
      ((InformationTheory.klDiv ρ P_H).toReal + Real.log (1 / (1 / 2 : ℝ))) / 4 < 1 := by
    rw [hemp_zero, hkl_val, one_div_one_div, zero_add]
    have hlog2 : Real.log 2 < 1 := lt_trans Real.log_two_lt_d9 (by norm_num)
    linarith
  have hcat_lt : ProbabilityTheory.catoniPhiInv ((4 : ℝ) / ((4 : ℕ) : ℝ))
      (((4 : ℕ) : ℝ)⁻¹ * ∑ n : Fin 4,
          ∫ h, trajEventProb witnessAlgo P_I P_R (setGood witnessLoss v)ᶜ h (S n) ∂ρ +
        ((InformationTheory.klDiv ρ P_H).toReal + Real.log (1 / (1 / 2 : ℝ))) / 4) < 1 := by
    rw [show (4 : ℝ) / ((4 : ℕ) : ℝ) = 1 by norm_num]
    exact (ProbabilityTheory.strictMono_catoniPhiInv zero_lt_one harg_lt).trans_eq
      (ProbabilityTheory.catoniPhiInv_one one_ne_zero)
  exact ⟨sub_pos.mpr hcat_lt, hmain⟩

end Witness

end Papers.arxiv_2410_07704
