module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Balázs Bárány, Michał Rams, "Smoothness of
   random self-similar measures on the line and the existence of interior points",
   arXiv:2412.06008, https://arxiv.org/abs/2412.06008. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2412_06008.DensityProcess
public import Papers.arxiv_2412_06008.TreeMoments

import PaperLib.Analysis.Bochner.PlancherelDensity

/-!
# Fatou–Fubini Increment Bound and Hölder Modification (`arXiv:2412.06008`, §3)

Unconditional full-measure properties of the time-space Carleson convergence set $T$ and good
spatial set $\mathcal{T}$, the even-moment Fatou–Fubini $L^{2m}$ spatial increment bound for the
random density process $\vartheta_{\underline{\Theta}}$, and Kolmogorov Hölder-continuous
modifications of $\vartheta_{\underline{\Theta}}$ on $\mathcal{T}$ and across the enclosing
compact interval $I$ for Balázs Bárány and Michał Rams, *Smoothness of random self-similar measures
on the line and the existence of interior points*
(`internalpoints_revision_M.tex`, §3, ll. 427–585).

## Main declarations

- **Unconditional Carleson set & good spatial set**:
  `Papers.arxiv_2412_06008.measure_compl_carlesonDensitySet_eq_zero_of_fourierPowerDecay`,
  `volume_randomSupportInterval_diff_carlesonGoodPoints_eq_zero_of_fourierPowerDecay`,
  `closure_carlesonGoodPoints_eq_randomSupportInterval_of_fourierPowerDecay`,
  `Papers.arxiv_2412_06008.nonempty_carlesonGoodPoints_of_fourierPowerDecay`.
- **Fatou–Fubini increment bound & Hölder modifications**:
  `Papers.arxiv_2412_06008.exists_integral_sub_randomDensity_rpow_even_le`,
  `Papers.arxiv_2412_06008.exists_holderModification_carlesonGoodPoints`,
  `Papers.arxiv_2412_06008.exists_holderModification_carlesonGoodPoints_of_le`,
  `Papers.arxiv_2412_06008.exists_holderModification_randomSupportInterval`.

## Source correspondence

`internalpoints_revision_M.tex`, Section 3 (ll. 427–585):
- Unconditional Lemma 3.2 (`\label{lem:timespace}`, ll. 427–451):
  `Papers.arxiv_2412_06008.measure_compl_carlesonDensitySet_eq_zero_of_fourierPowerDecay`,
  `volume_randomSupportInterval_diff_carlesonGoodPoints_eq_zero_of_fourierPowerDecay`,
  `closure_carlesonGoodPoints_eq_randomSupportInterval_of_fourierPowerDecay`,
  `Papers.arxiv_2412_06008.nonempty_carlesonGoodPoints_of_fourierPowerDecay`.
- Proposition 3.3 and Fatou–Fubini increment estimate (`\label{prop:main}`, `\eqref{eq:forcarl}`,
  `\eqref{eq:Z1}`, `\eqref{eqn:rozne}`, ll. 458–585):
  `Papers.arxiv_2412_06008.exists_integral_sub_randomDensity_rpow_even_le`,
  `Papers.arxiv_2412_06008.exists_holderModification_carlesonGoodPoints`,
  `Papers.arxiv_2412_06008.exists_holderModification_carlesonGoodPoints_of_le`,
  `Papers.arxiv_2412_06008.exists_holderModification_randomSupportInterval`.

## Formalization notes

Proposition 3.3 (`\label{prop:main}`) holds under its exact published hypotheses; see `TreeMoments`
for the $-1 - 2\gamma$ exponent note in l. 539 and `DensityProcess` for the product-completion
measurability clarification on Lemma 2.4.
-/

public section

open Complex Dynamics Filter Function MeasureTheory Metric ProbabilityTheory Set TopologicalSpace
open scoped ENNReal NNReal Real Topology

namespace Papers.arxiv_2412_06008

/-! ### Section 1: Unconditional Time-Space Carleson Set (`\label{lem:timespace}`) -/

section UnconditionalCarlesonSet

/-- If $\mu$ satisfies `Dynamics.HasSymbolicLocalDimGt r K s' μ` and `θLaw` is a probability
measure supported in $[-B, B]$ satisfying `Dynamics.HasFourierPowerDecay C M θLaw` with $1 < M$,
then the complement of `Dynamics.carlesonDensitySet r t μ B` has zero product measure under
`(volume.restrict (randomSupportInterval r t B)).prod (boundedTreeMeasure ι θLaw)`. -/
theorem measure_compl_carlesonDensitySet_eq_zero_of_fourierPowerDecay
    {ι : Type*} [Fintype ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    {r t : ι → ℝ} (hr0 : ∀ i, 0 < r i) (hr1 : ∀ i, r i < 1)
    {K s' : ℝ} {μ : Measure (ℕ → ι)} (hμ : HasSymbolicLocalDimGt r K s' μ)
    {B C M : ℝ} {θLaw : Measure ℝ} [IsProbabilityMeasure θLaw]
    (hsupp : θLaw (Set.Icc (-B) B)ᶜ = 0) (hθ : HasFourierPowerDecay C M θLaw) (hM : 1 < M) :
    ((volume.restrict (randomSupportInterval r t B)).prod
      (boundedTreeMeasure (B := B) ι θLaw)) (carlesonDensitySet r t μ B)ᶜ = 0 := by
  have hμ_fin : IsFiniteMeasure μ := hμ.isFiniteMeasure
  exact measure_compl_carlesonDensitySet_eq_zero μ hr0 hr1
    (ae_boundedTreeMeasure_absolutelyContinuous_and_memLp_rnDeriv_two hr0 hr1 hμ hsupp hθ hM)

/-- Under `Dynamics.HasSymbolicLocalDimGt r K s' μ` and `Dynamics.HasFourierPowerDecay C M θLaw`
with $1 < M$ on $[-B, B]$, `Dynamics.carlesonGoodPoints r t μ B θLaw` has full Lebesgue measure
inside `Dynamics.randomSupportInterval r t B`. -/
theorem volume_randomSupportInterval_diff_carlesonGoodPoints_eq_zero_of_fourierPowerDecay
    {ι : Type*} [Fintype ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    {r t : ι → ℝ} (hr0 : ∀ i, 0 < r i) (hr1 : ∀ i, r i < 1)
    {K s' : ℝ} {μ : Measure (ℕ → ι)} (hμ : HasSymbolicLocalDimGt r K s' μ)
    {B C M : ℝ} {θLaw : Measure ℝ} [IsProbabilityMeasure θLaw]
    (hsupp : θLaw (Set.Icc (-B) B)ᶜ = 0) (hθ : HasFourierPowerDecay C M θLaw) (hM : 1 < M) :
    volume (randomSupportInterval r t B \ carlesonGoodPoints r t μ B θLaw) = 0 := by
  have hμ_fin : IsFiniteMeasure μ := hμ.isFiniteMeasure
  exact volume_randomSupportInterval_diff_carlesonGoodPoints_eq_zero μ hsupp hr0 hr1
    (ae_boundedTreeMeasure_absolutelyContinuous_and_memLp_rnDeriv_two hr0 hr1 hμ hsupp hθ hM)

/-- Under `Dynamics.HasSymbolicLocalDimGt r K s' μ` and `Dynamics.HasFourierPowerDecay C M θLaw`
with $1 < M$ on $[-B, B]$, the closure of `Dynamics.carlesonGoodPoints r t μ B θLaw` equals
`Dynamics.randomSupportInterval r t B`. -/
theorem closure_carlesonGoodPoints_eq_randomSupportInterval_of_fourierPowerDecay
    {ι : Type*} [Fintype ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    {r t : ι → ℝ} (hr0 : ∀ i, 0 < r i) (hr1 : ∀ i, r i < 1)
    {K s' : ℝ} {μ : Measure (ℕ → ι)} (hμ : HasSymbolicLocalDimGt r K s' μ)
    {B C M : ℝ} {θLaw : Measure ℝ} [IsProbabilityMeasure θLaw]
    (hsupp : θLaw (Set.Icc (-B) B)ᶜ = 0) (hθ : HasFourierPowerDecay C M θLaw) (hM : 1 < M) :
    closure (carlesonGoodPoints r t μ B θLaw) = randomSupportInterval r t B := by
  have hμ_fin : IsFiniteMeasure μ := hμ.isFiniteMeasure
  exact closure_carlesonGoodPoints_eq_randomSupportInterval μ hsupp hr0 hr1
    (ae_boundedTreeMeasure_absolutelyContinuous_and_memLp_rnDeriv_two hr0 hr1 hμ hsupp hθ hM)

/-- Under `Dynamics.HasSymbolicLocalDimGt r K s' μ` and `Dynamics.HasFourierPowerDecay C M θLaw`
with $1 < M$ on $[-B, B]$, `Dynamics.carlesonGoodPoints r t μ B θLaw` is nonempty. -/
theorem nonempty_carlesonGoodPoints_of_fourierPowerDecay
    {ι : Type*} [Fintype ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    {r t : ι → ℝ} (hr0 : ∀ i, 0 < r i) (hr1 : ∀ i, r i < 1)
    {K s' : ℝ} {μ : Measure (ℕ → ι)} (hμ : HasSymbolicLocalDimGt r K s' μ)
    {B C M : ℝ} {θLaw : Measure ℝ} [IsProbabilityMeasure θLaw]
    (hsupp : θLaw (Set.Icc (-B) B)ᶜ = 0) (hθ : HasFourierPowerDecay C M θLaw) (hM : 1 < M) :
    (carlesonGoodPoints r t μ B θLaw).Nonempty := by
  have hμ_fin : IsFiniteMeasure μ := hμ.isFiniteMeasure
  exact nonempty_carlesonGoodPoints μ hsupp hr0 hr1
    (ae_boundedTreeMeasure_absolutelyContinuous_and_memLp_rnDeriv_two hr0 hr1 hμ hsupp hθ hM)

end UnconditionalCarlesonSet

/-! ### Section 2: Fatou–Fubini Increment Bound and Hölder Modification (`\label{prop:main}`) -/

section IncrementBoundAndPropMain

private lemma norm_exp_ofReal_mul_I_sub_one_le_rpow (u : ℝ) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) :
    ‖Complex.exp (↑u * Complex.I) - 1‖ ≤ 2 * |u| ^ γ := by
  have hle2 : ‖Complex.exp (↑u * Complex.I) - 1‖ ≤ 2 :=
    (norm_sub_le _ _).trans_eq (by rw [Complex.norm_exp_ofReal_mul_I, norm_one]; norm_num)
  by_cases hu0 : u = 0
  · subst hu0
    have h0 : ‖Complex.exp ((0 : ℝ) * Complex.I) - 1‖ = 0 := by simp
    rw [h0]
    positivity
  · by_cases hu1 : |u| ≤ 1
    · have hsin : ‖Complex.exp (↑u * Complex.I) - 1‖ ≤ |u| := by
        have hsq : ‖Complex.exp (↑u * Complex.I) - 1‖ ^ 2 = (2 * Real.sin (u / 2)) ^ 2 := by
          rw [Complex.norm_def, Real.sq_sqrt (Complex.normSq_nonneg _), Complex.normSq_apply,
            Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im, sub_zero,
            Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
          have hsc := Real.sin_sq_add_cos_sq u
          have hcos : Real.cos u = 1 - 2 * Real.sin (u / 2) ^ 2 := by
            have h2 := Real.cos_two_mul' (u / 2)
            rw [show 2 * (u / 2) = u by ring] at h2
            linarith [Real.sin_sq_add_cos_sq (u / 2)]
          nlinarith
        have h_eq : ‖Complex.exp (↑u * Complex.I) - 1‖ = |2 * Real.sin (u / 2)| := by
          rw [← Real.sqrt_sq (norm_nonneg _), hsq, Real.sqrt_sq_eq_abs]
        rw [h_eq, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        have hle_half : |Real.sin (u / 2)| ≤ |u| / 2 :=
          Real.abs_sin_le_abs.trans_eq (by rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)])
        linarith
      have hpos : 0 < |u| := abs_pos.mpr hu0
      have hrpow : |u| ≤ |u| ^ γ := by
        simpa using Real.rpow_le_rpow_of_exponent_ge hpos hu1 hγ1
      linarith [Real.rpow_nonneg (abs_nonneg u) γ]
    · push Not at hu1
      have h1 : 1 ≤ |u| ^ γ := Real.one_le_rpow hu1.le hγ0
      linarith

private lemma norm_exp_neg_mul_I_sub_le (a b ξ : ℝ) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) :
    ‖Complex.exp (-(↑a * ↑ξ * Complex.I)) - Complex.exp (-(↑b * ↑ξ * Complex.I))‖ ≤
      2 * |a - b| ^ γ * |ξ| ^ γ := by
  have hfac : Complex.exp (-(↑a * ↑ξ * Complex.I)) - Complex.exp (-(↑b * ↑ξ * Complex.I)) =
      Complex.exp (↑(-(b * ξ)) * Complex.I) *
        (Complex.exp (↑(-((a - b) * ξ)) * Complex.I) - 1) := by
    rw [mul_sub, mul_one, ← Complex.exp_add]
    congr 1
    · congr 1; push_cast; ring
    · congr 1; push_cast; ring
  rw [hfac, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  refine (norm_exp_ofReal_mul_I_sub_one_le_rpow (-((a - b) * ξ)) hγ0 hγ1).trans_eq ?_
  rw [abs_neg, abs_mul, Real.mul_rpow (abs_nonneg _) (abs_nonneg _), mul_assoc]

private lemma ofReal_truncatedProjFourierInv_sub_pow_eq
    {ι : Type*} [Finite ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    {r t : ι → ℝ} (hr0 : ∀ i, 0 < r i) (hr1 : ∀ i, r i < 1)
    {μ : Measure (ℕ → ι)} [IsFiniteMeasure μ]
    {B : ℝ} (a b : ℝ) (n p : ℕ) (Θ : BoundedPerturbSpace ι B) :
    (((truncatedProjFourierInv r t μ (n : ℝ) a Θ -
        truncatedProjFourierInv r t μ (n : ℝ) b Θ) ^ p : ℝ) : ℂ) =
      (((2 * Real.pi)⁻¹ : ℝ) : ℂ) ^ p *
        ∫ ξ : Fin p → ℝ,
          (∏ k : Fin p,
            (Complex.exp (-(↑a * ↑(ξ k) * Complex.I)) -
              Complex.exp (-(↑b * ↑(ξ k) * Complex.I)))) *
          (∏ k : Fin p,
            charFun (randomProjMeasure r t μ (coeBoundedPerturb Θ)) (ξ k))
          ∂(Measure.pi fun _ : Fin p ↦
            (volume : Measure ℝ).restrict (Set.Ioc (-(n : ℝ)) (n : ℝ))) := by
  let νΘ : Measure ℝ := randomProjMeasure r t μ (coeBoundedPerturb Θ)
  let μ_n : Measure ℝ := (volume : Measure ℝ).restrict (Set.Ioc (-(n : ℝ)) (n : ℝ))
  let E_ab : ℝ → ℂ := fun ξ ↦
    Complex.exp (-(↑a * ↑ξ * Complex.I)) - Complex.exp (-(↑b * ↑ξ * Complex.I))
  have hcf_le (ξ : ℝ) : ‖charFun νΘ ξ‖ ≤ μ.real Set.univ := by
    refine (norm_charFun_le ξ).trans_eq ?_
    dsimp only [νΘ]
    rw [randomProjMeasure_def, map_measureReal_apply
      (measurable_randomCodingMap_of_bdd hr0 hr1 (abs_coeBoundedPerturb_le Θ))
      MeasurableSet.univ, Set.preimage_univ]
  have hcf_θ_cont : Continuous (fun ξ : ℝ ↦ charFun νΘ ξ) :=
    (continuous_charFun_randomProjMeasure t μ hr0 hr1).comp
      (continuous_id.prodMk continuous_const)
  have hint_x (x : ℝ) : Integrable (fun ξ : ℝ ↦
      Complex.exp (-(↑x * ↑ξ * Complex.I)) * charFun νΘ ξ) μ_n := by
    have hμ_n_fin : IsFiniteMeasure μ_n :=
      ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩
    refine (integrable_const (μ.real Set.univ)).mono'
      (((by fun_prop : Continuous fun ξ : ℝ ↦
        Complex.exp (-(↑x * ↑ξ * Complex.I))).mul hcf_θ_cont).aestronglyMeasurable)
      (.of_forall fun ξ ↦ ?_)
    have hexp : -(↑x * ↑ξ * Complex.I) = ↑(-(x * ξ)) * Complex.I := by push_cast; ring
    rw [norm_mul, hexp, Complex.norm_exp_ofReal_mul_I, one_mul]
    exact hcf_le ξ
  rw [Complex.ofReal_pow, Complex.ofReal_sub, ofReal_truncatedProjFourierInv_eq,
    ofReal_truncatedProjFourierInv_eq, angularTruncatedFourierInv_def,
    angularTruncatedFourierInv_def, ← mul_sub, mul_pow]
  congr 1
  have hle_n : -(n : ℝ) ≤ (n : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) n]
  rw [intervalIntegral.integral_of_le hle_n, intervalIntegral.integral_of_le hle_n,
    ← integral_sub (hint_x a) (hint_x b)]
  have hsub_eq : (∫ ξ : ℝ, (Complex.exp (-(↑a * ↑ξ * Complex.I)) * charFun νΘ ξ -
      Complex.exp (-(↑b * ↑ξ * Complex.I)) * charFun νΘ ξ) ∂μ_n) =
      ∫ ξ : ℝ, E_ab ξ * charFun νΘ ξ ∂μ_n :=
    integral_congr_ae (.of_forall fun _ ↦ (sub_mul _ _ _).symm)
  rw [hsub_eq, show (∫ ξ : ℝ, E_ab ξ * charFun νΘ ξ ∂μ_n) ^ p =
      ∏ _k : Fin p, ∫ ξ : ℝ, E_ab ξ * charFun νΘ ξ ∂μ_n by simp,
    ← MeasureTheory.integral_fintype_prod_eq_prod]
  exact integral_congr_ae (.of_forall fun _ ↦ Finset.prod_mul_distrib)

private lemma norm_truncatedProjFourierInv_sub_pow_le
    {ι : Type*} [Finite ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    {r t : ι → ℝ} (hr0 : ∀ i, 0 < r i) (hr1 : ∀ i, r i < 1)
    {μ : Measure (ℕ → ι)} [IsFiniteMeasure μ]
    {B : ℝ} (a b : ℝ) (n p : ℕ) (Θ : BoundedPerturbSpace ι B) :
    ‖(truncatedProjFourierInv r t μ (n : ℝ) a Θ -
        truncatedProjFourierInv r t μ (n : ℝ) b Θ) ^ p‖ ≤
      ((2 * Real.pi)⁻¹ * (2 * μ.real Set.univ * (2 * (n : ℝ)))) ^ p := by
  let νΘ : Measure ℝ := randomProjMeasure r t μ (coeBoundedPerturb Θ)
  let μ_n : Measure ℝ := (volume : Measure ℝ).restrict (Set.Ioc (-(n : ℝ)) (n : ℝ))
  have hμ_n_fin : IsFiniteMeasure μ_n :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩
  let Μ_n : Measure (Fin p → ℝ) := Measure.pi fun _ : Fin p ↦ μ_n
  let E_ab : ℝ → ℂ := fun ξ ↦
    Complex.exp (-(↑a * ↑ξ * Complex.I)) - Complex.exp (-(↑b * ↑ξ * Complex.I))
  have hE_le2 (ξ : ℝ) : ‖E_ab ξ‖ ≤ 2 := by
    dsimp only [E_ab]
    have h1 : -(↑a * ↑ξ * Complex.I) = ↑(-(a * ξ)) * Complex.I := by push_cast; ring
    have h2 : -(↑b * ↑ξ * Complex.I) = ↑(-(b * ξ)) * Complex.I := by push_cast; ring
    rw [h1, h2]
    exact (norm_sub_le _ _).trans_eq
      (by rw [Complex.norm_exp_ofReal_mul_I, Complex.norm_exp_ofReal_mul_I]; norm_num)
  have hcf_le (ξ : ℝ) : ‖charFun νΘ ξ‖ ≤ μ.real Set.univ := by
    refine (norm_charFun_le ξ).trans_eq ?_
    dsimp only [νΘ]
    rw [randomProjMeasure_def, map_measureReal_apply
      (measurable_randomCodingMap_of_bdd hr0 hr1 (abs_coeBoundedPerturb_le Θ))
      MeasurableSet.univ, Set.preimage_univ]
  rw [← Complex.norm_real, ofReal_truncatedProjFourierInv_sub_pow_eq hr0 hr1 a b n p Θ,
    norm_mul, norm_pow, Complex.norm_real,
    Real.norm_of_nonneg (by positivity : 0 ≤ (2 * Real.pi)⁻¹), mul_pow]
  refine mul_le_mul_of_nonneg_left ((norm_integral_le_integral_norm _).trans ?_) (by positivity)
  have hpt (ξ : Fin p → ℝ) :
      ‖(∏ k : Fin p, E_ab (ξ k)) * (∏ k : Fin p, charFun νΘ (ξ k))‖ ≤
        (2 * μ.real Set.univ) ^ p := by
    rw [← Finset.prod_mul_distrib, norm_prod]
    refine (Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun k _ ↦ ?_).trans_eq
      (by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin])
    rw [norm_mul]
    exact mul_le_mul (hE_le2 (ξ k)) (hcf_le (ξ k)) (norm_nonneg _) (by positivity)
  refine (integral_mono_of_nonneg (.of_forall fun _ ↦ norm_nonneg _)
    (integrable_const ((2 * μ.real Set.univ) ^ p)) (.of_forall hpt)).trans ?_
  have huniv_pi : (Set.univ : Set (Fin p → ℝ)) = Set.univ.pi fun _ : Fin p ↦ Set.univ := by
    ext; simp
  rw [integral_const, smul_eq_mul, Measure.real,
    show Μ_n Set.univ = ∏ _k : Fin p, μ_n Set.univ by rw [huniv_pi, Measure.pi_pi],
    Finset.prod_const, Finset.card_univ, Fintype.card_fin, ENNReal.toReal_pow,
    Measure.restrict_apply_univ, Real.volume_Ioc, sub_neg_eq_add, ← two_mul,
    ENNReal.toReal_ofReal (by positivity : 0 ≤ 2 * (n : ℝ)), ← mul_pow, mul_comm]

private lemma lintegral_truncatedProjFourierInv_sub_pow_le
    {ι : Type*} [Finite ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    {r t : ι → ℝ} (hr0 : ∀ i, 0 < r i) (hr1 : ∀ i, r i < 1)
    {μ : Measure (ℕ → ι)} [IsFiniteMeasure μ]
    {B : ℝ} {P : Measure (BoundedPerturbSpace ι B)} [IsProbabilityMeasure P]
    {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) {p : ℕ} (hp_even : Even p)
    (hΨ_int : Integrable (fun ξ : Fin p → ℝ ↦
      (∏ k : Fin p, |ξ k| ^ γ) *
        ‖∫ Θ : BoundedPerturbSpace ι B,
          (∏ k : Fin p,
            charFun (randomProjMeasure r t μ (coeBoundedPerturb Θ)) (ξ k)) ∂P‖) volume)
    (a b : ℝ) (n : ℕ) :
    ∫⁻ Θ, ENNReal.ofReal
        ((truncatedProjFourierInv r t μ (n : ℝ) a Θ -
          truncatedProjFourierInv r t μ (n : ℝ) b Θ) ^ p) ∂P ≤
      ENNReal.ofReal
        ((((2 * Real.pi)⁻¹ * 2) ^ p *
          ∫ ξ : Fin p → ℝ,
            (∏ k : Fin p, |ξ k| ^ γ) *
              ‖∫ Θ : BoundedPerturbSpace ι B,
                (∏ k : Fin p,
                  charFun (randomProjMeasure r t μ (coeBoundedPerturb Θ)) (ξ k)) ∂P‖ ∂volume) *
          |a - b| ^ ((p : ℝ) * γ)) := by
  let ν : BoundedPerturbSpace ι B → Measure ℝ := fun Θ ↦
    randomProjMeasure r t μ (coeBoundedPerturb Θ)
  let Ψ : (Fin p → ℝ) → ℝ := fun ξ ↦
    (∏ k : Fin p, |ξ k| ^ γ) *
      ‖∫ Θ : BoundedPerturbSpace ι B, (∏ k : Fin p, charFun (ν Θ) (ξ k)) ∂P‖
  have hΨ_nn (ξ : Fin p → ℝ) : 0 ≤ Ψ ξ :=
    mul_nonneg (Finset.prod_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _) (norm_nonneg _)
  let I_n : Set ℝ := Set.Ioc (-(n : ℝ)) (n : ℝ)
  let μ_n : Measure ℝ := (volume : Measure ℝ).restrict I_n
  have hμ_n_fin : IsFiniteMeasure μ_n :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩
  let Μ_n : Measure (Fin p → ℝ) := Measure.pi fun _ : Fin p ↦ μ_n
  let E_ab : ℝ → ℂ := fun ξ ↦
    Complex.exp (-(↑a * ↑ξ * Complex.I)) - Complex.exp (-(↑b * ↑ξ * Complex.I))
  have hE_cont : Continuous E_ab := by dsimp only [E_ab]; fun_prop
  have hE_le2 (ξ : ℝ) : ‖E_ab ξ‖ ≤ 2 := by
    dsimp only [E_ab]
    have h1 : -(↑a * ↑ξ * Complex.I) = ↑(-(a * ξ)) * Complex.I := by push_cast; ring
    have h2 : -(↑b * ↑ξ * Complex.I) = ↑(-(b * ξ)) * Complex.I := by push_cast; ring
    rw [h1, h2]
    exact (norm_sub_le _ _).trans_eq
      (by rw [Complex.norm_exp_ofReal_mul_I, Complex.norm_exp_ofReal_mul_I]; norm_num)
  have hcf_le (Θ : BoundedPerturbSpace ι B) (ξ : ℝ) : ‖charFun (ν Θ) ξ‖ ≤ μ.real Set.univ := by
    refine (norm_charFun_le ξ).trans_eq ?_
    dsimp only [ν]
    rw [randomProjMeasure_def, map_measureReal_apply
      (measurable_randomCodingMap_of_bdd hr0 hr1 (abs_coeBoundedPerturb_le Θ))
      MeasurableSet.univ, Set.preimage_univ]
  let D_n : BoundedPerturbSpace ι B → ℝ := fun Θ ↦
    (truncatedProjFourierInv r t μ (n : ℝ) a Θ -
      truncatedProjFourierInv r t μ (n : ℝ) b Θ) ^ p
  have hD_nn (Θ : BoundedPerturbSpace ι B) : 0 ≤ D_n Θ := hp_even.pow_nonneg _
  have hD_cont : Continuous D_n :=
    (((continuous_truncatedProjFourierInv_right t μ hr0 hr1 (n : ℝ)).comp
      (continuous_const.prodMk continuous_id)).sub
      ((continuous_truncatedProjFourierInv_right t μ hr0 hr1 (n : ℝ)).comp
        (continuous_const.prodMk continuous_id))).pow p
  have hD_int : Integrable D_n P :=
    (integrable_const _).mono' hD_cont.aestronglyMeasurable
      (.of_forall fun Θ ↦ norm_truncatedProjFourierInv_sub_pow_le hr0 hr1 a b n p Θ)
  let Φ_n : BoundedPerturbSpace ι B × (Fin p → ℝ) → ℂ := fun q ↦
    (∏ k : Fin p, E_ab (q.2 k)) * (∏ k : Fin p, charFun (ν q.1) (q.2 k))
  have hΦ_cont : Continuous Φ_n :=
    (continuous_finsetProd _ fun k _ ↦ hE_cont.comp ((continuous_apply k).comp continuous_snd)).mul
      (continuous_finsetProd _ fun k _ ↦
        (continuous_charFun_randomProjMeasure (B := B) t μ hr0 hr1).comp
          (show Continuous fun q : BoundedPerturbSpace ι B × (Fin p → ℝ) ↦ (q.2 k, q.1) from
            ((continuous_apply k).comp continuous_snd).prodMk continuous_fst))
  have hΦ_int : Integrable Φ_n (P.prod Μ_n) := by
    refine (integrable_const ((2 * μ.real Set.univ) ^ p)).mono' hΦ_cont.aestronglyMeasurable
      (.of_forall fun q ↦ ?_)
    dsimp only [Φ_n]; rw [← Finset.prod_mul_distrib, norm_prod]
    refine (Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun k _ ↦ ?_).trans_eq
      (by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin])
    rw [norm_mul]
    exact mul_le_mul (hE_le2 (q.2 k)) (hcf_le q.1 (q.2 k)) (norm_nonneg _) (by positivity)
  rw [← ofReal_integral_eq_lintegral_ofReal hD_int (.of_forall hD_nn)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hint_real : ∫ Θ, D_n Θ ∂P = ‖∫ Θ, (D_n Θ : ℂ) ∂P‖ := by
    rw [integral_complex_ofReal, Complex.norm_real, Real.norm_of_nonneg (integral_nonneg hD_nn)]
  rw [hint_real]; dsimp only [D_n]
  simp_rw [ofReal_truncatedProjFourierInv_sub_pow_eq hr0 hr1 a b n p, integral_const_mul]
  rw [norm_mul, norm_pow, Complex.norm_real,
    Real.norm_of_nonneg (by positivity : 0 ≤ (2 * Real.pi)⁻¹),
    MeasureTheory.integral_integral_swap hΦ_int]
  simp_rw [integral_const_mul]
  refine (mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) (by positivity)).trans ?_
  have hΜ_eq : Μ_n = (volume : Measure (Fin p → ℝ)).restrict (Set.univ.pi fun _ : Fin p ↦ I_n) :=
    (Measure.restrict_pi_pi (μ := fun _ : Fin p ↦ (volume : Measure ℝ))
      (fun _ : Fin p ↦ I_n)).symm
  have hpt_ξ (ξ : Fin p → ℝ) :
      ‖(∏ k : Fin p, E_ab (ξ k)) * ∫ Θ, (∏ k : Fin p, charFun (ν Θ) (ξ k)) ∂P‖ ≤
        (2 ^ p * |a - b| ^ ((p : ℝ) * γ)) * Ψ ξ := by
    rw [norm_mul, norm_prod]
    have hprod_E : (∏ k : Fin p, ‖E_ab (ξ k)‖) ≤
        (2 ^ p * |a - b| ^ ((p : ℝ) * γ)) * ∏ k : Fin p, |ξ k| ^ γ := by
      refine (Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun k _ ↦
        norm_exp_neg_mul_I_sub_le a b (ξ k) hγ0 hγ1).trans_eq ?_
      rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_const,
        Finset.card_univ, Fintype.card_fin, ← Real.rpow_natCast (|a - b| ^ γ),
        ← Real.rpow_mul (abs_nonneg _), mul_comm γ (p : ℝ)]
    exact (mul_le_mul_of_nonneg_right hprod_E (norm_nonneg _)).trans_eq (mul_assoc _ _ _)
  have hΨ_Μ_int : Integrable Ψ Μ_n := by rw [hΜ_eq]; exact hΨ_int.integrableOn
  calc (2 * Real.pi)⁻¹ ^ p *
        ∫ ξ : Fin p → ℝ, ‖(∏ k : Fin p, E_ab (ξ k)) *
          ∫ Θ, (∏ k : Fin p, charFun (ν Θ) (ξ k)) ∂P‖ ∂Μ_n
      ≤ (2 * Real.pi)⁻¹ ^ p *
          ∫ ξ : Fin p → ℝ, (2 ^ p * |a - b| ^ ((p : ℝ) * γ)) * Ψ ξ ∂Μ_n :=
        mul_le_mul_of_nonneg_left
          (integral_mono_of_nonneg (.of_forall fun _ ↦ norm_nonneg _)
            (hΨ_Μ_int.const_mul _) (.of_forall hpt_ξ))
          (by positivity)
    _ = (((2 * Real.pi)⁻¹ * 2) ^ p * ∫ ξ : Fin p → ℝ, Ψ ξ ∂Μ_n) *
          |a - b| ^ ((p : ℝ) * γ) := by
        rw [integral_const_mul, mul_pow]; ring
    _ ≤ (((2 * Real.pi)⁻¹ * 2) ^ p *
          ∫ ξ : Fin p → ℝ,
            (∏ k : Fin p, |ξ k| ^ γ) *
              ‖∫ Θ : BoundedPerturbSpace ι B,
                (∏ k : Fin p, charFun (ν Θ) (ξ k)) ∂P‖ ∂volume) *
          |a - b| ^ ((p : ℝ) * γ) := by
        refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (by positivity))
          (Real.rpow_nonneg (abs_nonneg _) _)
        rw [hΜ_eq]
        exact setIntegral_le_integral hΨ_int (.of_forall hΨ_nn)

/-- **Even-moment Fatou–Fubini spatial increment bound**: for $0 < \gamma \le 1$ with
$1 + 2\gamma < s'$, $1 + 2\gamma < M$, and $1 \le m$, there exists $C_{\mathrm{inc}} \ge 0$
independent of $a, b$ such that $|\vartheta_{\underline{\Theta}}(a) -
\vartheta_{\underline{\Theta}}(b)|^{2m}$ is `boundedTreeMeasure`-integrable with integral at most
$C_{\mathrm{inc}} |a - b|^{2m\gamma}$ for all $a, b \in \mathcal{T}$. -/
theorem exists_integral_sub_randomDensity_rpow_even_le
    {ι : Type*} [Fintype ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    {r t : ι → ℝ} (hr0 : ∀ i, 0 < r i) (hr1 : ∀ i, r i < 1)
    {K s' : ℝ} {μ : Measure (ℕ → ι)} (hμ : HasSymbolicLocalDimGt r K s' μ)
    {B C M : ℝ} {θLaw : Measure ℝ} [IsProbabilityMeasure θLaw]
    (hsupp : θLaw (Set.Icc (-B) B)ᶜ = 0) (hθ : HasFourierPowerDecay C M θLaw)
    {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) (hsγ : 1 + 2 * γ < s') (hMγ : 1 + 2 * γ < M)
    {m : ℕ} (hm : 1 ≤ m) :
    ∃ C_inc : ℝ, 0 ≤ C_inc ∧
      ∀ a b : carlesonGoodPoints r t μ B θLaw,
        Integrable (fun Θ ↦ |randomDensity r t μ Θ a - randomDensity r t μ Θ b| ^ (2 * m : ℝ))
          (boundedTreeMeasure (B := B) ι θLaw) ∧
        ∫ Θ, |randomDensity r t μ Θ a - randomDensity r t μ Θ b| ^ (2 * m : ℝ)
          ∂boundedTreeMeasure (B := B) ι θLaw ≤
            C_inc * |(a : ℝ) - (b : ℝ)| ^ ((2 * m : ℝ) * γ) := by
  have hμ_fin : IsFiniteMeasure μ := hμ.isFiniteMeasure
  let P := boundedTreeMeasure (B := B) ι θLaw
  have hP_prob : IsProbabilityMeasure P := isProbabilityMeasure_boundedTreeMeasure ι hsupp
  let p : ℕ := 2 * m
  have hp1 : 1 ≤ p := by omega
  have hp_even : Even p := ⟨m, two_mul m⟩
  have hp_cast : (p : ℝ) = (2 * m : ℝ) := by dsimp [p]; push_cast; rfl
  let ν : BoundedPerturbSpace ι B → Measure ℝ := fun Θ ↦
    randomProjMeasure r t μ (coeBoundedPerturb Θ)
  let Ψ : (Fin p → ℝ) → ℝ := fun ξ ↦
    (∏ k : Fin p, |ξ k| ^ γ) *
      ‖∫ Θ : BoundedPerturbSpace ι B, (∏ k : Fin p, charFun (ν Θ) (ξ k)) ∂P‖
  have hΨ_int : Integrable Ψ volume :=
    integrable_prod_rpow_mul_norm_integral_prod_charFun_randomProjMeasure hr0 hr1 hμ hsupp hθ
      hγ0.le hγ1 hsγ hMγ hp1
  have hΨ_nn (ξ : Fin p → ℝ) : 0 ≤ Ψ ξ :=
    mul_nonneg (Finset.prod_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _) (norm_nonneg _)
  let C_inc : ℝ := ((2 * Real.pi)⁻¹ * 2) ^ p * ∫ ξ : Fin p → ℝ, Ψ ξ ∂volume
  have hC_nn : 0 ≤ C_inc :=
    mul_nonneg (pow_nonneg (by positivity) p) (integral_nonneg hΨ_nn)
  refine ⟨C_inc, hC_nn, fun a b ↦ ?_⟩
  have htrunc_le (n : ℕ) :
      ∫⁻ Θ, ENNReal.ofReal
          ((truncatedProjFourierInv r t μ (n : ℝ) a.1 Θ -
            truncatedProjFourierInv r t μ (n : ℝ) b.1 Θ) ^ p) ∂P ≤
        ENNReal.ofReal (C_inc * |(a : ℝ) - (b : ℝ)| ^ ((p : ℝ) * γ)) :=
    lintegral_truncatedProjFourierInv_sub_pow_le hr0 hr1 hγ0.le hγ1 hp_even hΨ_int a.1 b.1 n
  have hae_lim : ∀ᵐ Θ ∂P,
      ENNReal.ofReal (|randomDensity r t μ Θ a - randomDensity r t μ Θ b| ^ (p : ℝ)) =
        liminf (fun n : ℕ ↦ ENNReal.ofReal
          ((truncatedProjFourierInv r t μ (n : ℝ) a.1 Θ -
            truncatedProjFourierInv r t μ (n : ℝ) b.1 Θ) ^ p)) atTop := by
    filter_upwards [
      ae_tendsto_truncatedProjFourierInv_nat_of_mem_carlesonGoodPoints hsupp hr0 hr1 a.2,
      ae_tendsto_truncatedProjFourierInv_nat_of_mem_carlesonGoodPoints hsupp hr0 hr1 b.2]
      with Θ hΘa hΘb
    have htend : Tendsto (fun n : ℕ ↦ ENNReal.ofReal
        ((truncatedProjFourierInv r t μ (n : ℝ) a.1 Θ -
          truncatedProjFourierInv r t μ (n : ℝ) b.1 Θ) ^ p)) atTop
        (𝓝 (ENNReal.ofReal ((randomDensity r t μ Θ a.1 - randomDensity r t μ Θ b.1) ^ p))) :=
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp ((hΘa.sub hΘb).pow p)
    have hpow_eq : |randomDensity r t μ Θ a.1 - randomDensity r t μ Θ b.1| ^ (p : ℝ) =
        (randomDensity r t μ Θ a.1 - randomDensity r t μ Θ b.1) ^ p := by
      rw [Real.rpow_natCast, hp_even.pow_abs]
    rw [hpow_eq, htend.liminf_eq]
  have hmeas_fn (n : ℕ) : AEMeasurable (fun Θ : BoundedPerturbSpace ι B ↦
      ENNReal.ofReal ((truncatedProjFourierInv r t μ (n : ℝ) a.1 Θ -
        truncatedProjFourierInv r t μ (n : ℝ) b.1 Θ) ^ p)) P :=
    ((((((continuous_truncatedProjFourierInv_right t μ hr0 hr1 (n : ℝ)).comp
      (continuous_const.prodMk continuous_id)).sub
      ((continuous_truncatedProjFourierInv_right t μ hr0 hr1 (n : ℝ)).comp
        (continuous_const.prodMk continuous_id))).pow p).measurable).ennreal_ofReal).aemeasurable
  have hlint_le : ∫⁻ Θ,
      ENNReal.ofReal (|randomDensity r t μ Θ a - randomDensity r t μ Θ b| ^ (p : ℝ)) ∂P ≤
        ENNReal.ofReal (C_inc * |(a : ℝ) - (b : ℝ)| ^ ((p : ℝ) * γ)) := by
    calc ∫⁻ Θ, ENNReal.ofReal (|randomDensity r t μ Θ a - randomDensity r t μ Θ b| ^ (p : ℝ)) ∂P
        = ∫⁻ Θ, liminf (fun n : ℕ ↦ ENNReal.ofReal
            ((truncatedProjFourierInv r t μ (n : ℝ) a.1 Θ -
              truncatedProjFourierInv r t μ (n : ℝ) b.1 Θ) ^ p)) atTop ∂P :=
          lintegral_congr_ae hae_lim
      _ ≤ liminf (fun n : ℕ ↦ ∫⁻ Θ, ENNReal.ofReal
            ((truncatedProjFourierInv r t μ (n : ℝ) a.1 Θ -
              truncatedProjFourierInv r t μ (n : ℝ) b.1 Θ) ^ p) ∂P) atTop :=
          lintegral_liminf_le' hmeas_fn
      _ ≤ ENNReal.ofReal (C_inc * |(a : ℝ) - (b : ℝ)| ^ ((p : ℝ) * γ)) :=
          liminf_le_of_frequently_le' (Eventually.frequently (.of_forall htrunc_le))
  have hmeas_lim : Measurable (fun Θ : BoundedPerturbSpace ι B ↦
      |randomDensity r t μ Θ a - randomDensity r t μ Θ b| ^ (p : ℝ)) :=
    (continuous_abs.measurable.comp
      ((measurable_randomDensity_left (t := t) μ hr0 hr1 a.1).sub
        (measurable_randomDensity_left (t := t) μ hr0 hr1 b.1))).pow_const (p : ℝ)
  have hint_lim : Integrable (fun Θ : BoundedPerturbSpace ι B ↦
      |randomDensity r t μ Θ a - randomDensity r t μ Θ b| ^ (p : ℝ)) P :=
    ⟨hmeas_lim.aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal (.of_forall fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)).mpr
        (hlint_le.trans_lt ENNReal.ofReal_lt_top)⟩
  have hbound_lim : ∫ Θ, |randomDensity r t μ Θ a - randomDensity r t μ Θ b| ^ (p : ℝ) ∂P ≤
      C_inc * |(a : ℝ) - (b : ℝ)| ^ ((p : ℝ) * γ) := by
    rw [← ENNReal.ofReal_le_ofReal_iff
      (mul_nonneg hC_nn (Real.rpow_nonneg (abs_nonneg _) _)),
      ofReal_integral_eq_lintegral_ofReal hint_lim
        (.of_forall fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)]
    exact hlint_le
  rw [← hp_cast]
  exact ⟨hint_lim, hbound_lim⟩

private lemma exists_even_moment_params_of_lt {s' M : ℝ} {β : ℝ≥0} (hβ0 : 0 < (β : ℝ))
    (hβ : (β : ℝ) < min ((min (s' - 1) (M - 1)) / 2) 1) :
    ∃ (γ : ℝ) (m : ℕ), 0 < γ ∧ γ ≤ 1 ∧ 1 + 2 * γ < s' ∧ 1 + 2 * γ < M ∧ 1 ≤ m ∧
      1 < (2 * m : ℝ) * γ ∧ (β : ℝ) < ((2 * m : ℝ) * γ - 1) / (2 * m : ℝ) := by
  set B_max : ℝ := min ((min (s' - 1) (M - 1)) / 2) 1
  have hB1 : B_max ≤ 1 := min_le_right _ _
  have hBs : 2 * B_max ≤ s' - 1 := by
    have hle : B_max ≤ (min (s' - 1) (M - 1)) / 2 := min_le_left _ _
    have hle' : min (s' - 1) (M - 1) ≤ s' - 1 := min_le_left _ _
    linarith
  have hBM : 2 * B_max ≤ M - 1 := by
    have hle : B_max ≤ (min (s' - 1) (M - 1)) / 2 := min_le_left _ _
    have hle' : min (s' - 1) (M - 1) ≤ M - 1 := min_le_right _ _
    linarith
  set γ : ℝ := ((β : ℝ) + B_max) / 2
  have hβγ : (β : ℝ) < γ := by dsimp [γ]; linarith
  have hγB : γ < B_max := by dsimp [γ]; linarith
  let m : ℕ := ⌊(γ - (β : ℝ))⁻¹⌋₊ + 1
  have hm1 : 1 ≤ m := Nat.le_add_left 1 _
  have hinv_lt : (γ - (β : ℝ))⁻¹ < (2 * m : ℝ) := by
    have hfl : (γ - (β : ℝ))⁻¹ < (m : ℝ) := by
      dsimp [m]; push_cast; exact Nat.lt_floor_add_one _
    have hm_pos : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
    linarith
  have hp_pos : (0 : ℝ) < (2 * m : ℝ) := by
    have hm_pos : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
    linarith
  have hmul : 1 < (γ - (β : ℝ)) * (2 * m : ℝ) :=
    (inv_lt_iff_one_lt_mul₀' (sub_pos.mpr hβγ)).mp hinv_lt
  have hpβ_pos : 0 < (2 * m : ℝ) * (β : ℝ) := mul_pos hp_pos hβ0
  refine ⟨γ, m, hβ0.trans hβγ, hγB.le.trans hB1, by linarith, by linarith, hm1, by nlinarith, ?_⟩
  rw [lt_div_iff₀ hp_pos]
  nlinarith

/-- **Hölder-continuous modification of `Dynamics.randomDensity` on
`Dynamics.carlesonGoodPoints`**: under `Dynamics.HasSymbolicLocalDimGt r K s' μ` and
`Dynamics.HasFourierPowerDecay C M θLaw` with $1 < M$ on $[-B, B]$, there exists a modification
$g : \mathcal{T} \to \mathbb{T} \to \mathbb{R}$ with Borel-measurable coordinates, measurable
full-measure Hölder-continuity event (in fact uniform positive exponent across all
$\underline{\Theta} \in \mathbb{T}$), and `boundedTreeMeasure`-a.e. agreement with
`Dynamics.randomDensity` at every $x \in \mathcal{T}$. -/
theorem exists_holderModification_carlesonGoodPoints
    {ι : Type*} [Fintype ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    {r t : ι → ℝ} (hr0 : ∀ i, 0 < r i) (hr1 : ∀ i, r i < 1)
    {K s' : ℝ} {μ : Measure (ℕ → ι)} (hμ : HasSymbolicLocalDimGt r K s' μ)
    {B C M : ℝ} {θLaw : Measure ℝ} [IsProbabilityMeasure θLaw]
    (hsupp : θLaw (Set.Icc (-B) B)ᶜ = 0) (hθ : HasFourierPowerDecay C M θLaw) (hM : 1 < M) :
    ∃ g : carlesonGoodPoints r t μ B θLaw → BoundedPerturbSpace ι B → ℝ,
      (∀ x : carlesonGoodPoints r t μ B θLaw, Measurable (g x)) ∧
      MeasurableSet {Θ : BoundedPerturbSpace ι B |
        ∃ γ : ℝ≥0, 0 < (γ : ℝ) ∧
          ∃ L : ℝ≥0, HolderWith L γ (fun x : carlesonGoodPoints r t μ B θLaw ↦ g x Θ)} ∧
      boundedTreeMeasure (B := B) ι θLaw {Θ : BoundedPerturbSpace ι B |
        ∃ γ : ℝ≥0, 0 < (γ : ℝ) ∧
          ∃ L : ℝ≥0, HolderWith L γ (fun x : carlesonGoodPoints r t μ B θLaw ↦ g x Θ)} = 1 ∧
      (∃ β₀ : ℝ≥0, 0 < (β₀ : ℝ) ∧ ∀ Θ : BoundedPerturbSpace ι B,
        ∃ L : ℝ≥0, HolderWith L β₀ (fun x : carlesonGoodPoints r t μ B θLaw ↦ g x Θ)) ∧
      ∀ x : carlesonGoodPoints r t μ B θLaw,
        ∀ᵐ Θ ∂boundedTreeMeasure (B := B) ι θLaw, randomDensity r t μ Θ x.1 = g x Θ := by
  have hμ_fin : IsFiniteMeasure μ := hμ.isFiniteMeasure
  have hP_prob : IsProbabilityMeasure (boundedTreeMeasure (B := B) ι θLaw) :=
    isProbabilityMeasure_boundedTreeMeasure ι hsupp
  set B_max : ℝ := min ((min (s' - 1) (M - 1)) / 2) 1
  have hB_pos : 0 < B_max := lt_min (div_pos (lt_min (sub_pos.mpr hμ.one_lt) (sub_pos.mpr hM))
    (by norm_num)) zero_lt_one
  let β₀ : ℝ≥0 := ⟨B_max / 2, by positivity⟩
  have hβ₀_pos : 0 < (β₀ : ℝ) := by change 0 < B_max / 2; positivity
  have hβ₀_lt : (β₀ : ℝ) < B_max := by change B_max / 2 < B_max; linarith
  obtain ⟨γ, m, hγ0, hγ1, hsγ, hMγ, hm1, hα1, hβ₀_bound⟩ :=
    exists_even_moment_params_of_lt hβ₀_pos hβ₀_lt
  obtain ⟨C_inc, hC_nn, hinc⟩ :=
    exists_integral_sub_randomDensity_rpow_even_le (t := t) hr0 hr1 hμ hsupp hθ hγ0 hγ1 hsγ hMγ hm1
  have hp_pos : (0 : ℝ) < (2 * m : ℝ) := by
    have hm_pos : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
    linarith
  obtain ⟨g, hg_meas, hg_eq, -, -, hg_all⟩ := exists_holderModification_randomDensity μ hsupp
    hr0 hr1 hp_pos hC_nn hα1 (fun a b ↦ (hinc a b).1) (fun a b ↦ (hinc a b).2)
  have huniv : {Θ : BoundedPerturbSpace ι B |
      ∃ γ' : ℝ≥0, 0 < (γ' : ℝ) ∧
        ∃ L : ℝ≥0, HolderWith L γ' (fun x : carlesonGoodPoints r t μ B θLaw ↦ g x Θ)} =
      Set.univ :=
    Set.eq_univ_of_forall fun Θ ↦ ⟨β₀, hβ₀_pos, hg_all Θ β₀ hβ₀_bound⟩
  refine ⟨g, hg_meas, huniv ▸ MeasurableSet.univ, by rw [huniv, measure_univ],
    ⟨β₀, hβ₀_pos, fun Θ ↦ hg_all Θ β₀ hβ₀_bound⟩, fun x ↦ ?_⟩
  have hmeas_eq : MeasurableSet {Θ : BoundedPerturbSpace ι B |
      randomDensity r t μ Θ x.1 = g x Θ} :=
    measurableSet_eq_fun (measurable_randomDensity_left (t := t) μ hr0 hr1 x.1) (hg_meas x)
  exact ae_iff.mpr ((prob_compl_eq_zero_iff hmeas_eq).mpr (hg_eq x))

/-- Specialization of `Dynamics.exists_holderModification_carlesonGoodPoints` under $s' \le M$
(using $1 < s' \le M$ to discharge $1 < M$). -/
theorem exists_holderModification_carlesonGoodPoints_of_le
    {ι : Type*} [Fintype ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    {r t : ι → ℝ} (hr0 : ∀ i, 0 < r i) (hr1 : ∀ i, r i < 1)
    {K s' : ℝ} {μ : Measure (ℕ → ι)} (hμ : HasSymbolicLocalDimGt r K s' μ)
    {B C M : ℝ} {θLaw : Measure ℝ} [IsProbabilityMeasure θLaw]
    (hsupp : θLaw (Set.Icc (-B) B)ᶜ = 0) (hθ : HasFourierPowerDecay C M θLaw) (hMs' : s' ≤ M) :
    ∃ g : carlesonGoodPoints r t μ B θLaw → BoundedPerturbSpace ι B → ℝ,
      (∀ x : carlesonGoodPoints r t μ B θLaw, Measurable (g x)) ∧
      MeasurableSet {Θ : BoundedPerturbSpace ι B |
        ∃ γ : ℝ≥0, 0 < (γ : ℝ) ∧
          ∃ L : ℝ≥0, HolderWith L γ (fun x : carlesonGoodPoints r t μ B θLaw ↦ g x Θ)} ∧
      boundedTreeMeasure (B := B) ι θLaw {Θ : BoundedPerturbSpace ι B |
        ∃ γ : ℝ≥0, 0 < (γ : ℝ) ∧
          ∃ L : ℝ≥0, HolderWith L γ (fun x : carlesonGoodPoints r t μ B θLaw ↦ g x Θ)} = 1 ∧
      (∃ β₀ : ℝ≥0, 0 < (β₀ : ℝ) ∧ ∀ Θ : BoundedPerturbSpace ι B,
        ∃ L : ℝ≥0, HolderWith L β₀ (fun x : carlesonGoodPoints r t μ B θLaw ↦ g x Θ)) ∧
      ∀ x : carlesonGoodPoints r t μ B θLaw,
        ∀ᵐ Θ ∂boundedTreeMeasure (B := B) ι θLaw, randomDensity r t μ Θ x.1 = g x Θ :=
  exists_holderModification_carlesonGoodPoints hr0 hr1 hμ hsupp hθ (hμ.one_lt.trans_le hMs')

/-- **Hölder-continuous modification of `Dynamics.randomDensity` extended across
`Dynamics.randomSupportInterval`** for any prescribed exponent
$0 < \beta < \min(\min(s' - 1, M - 1) / 2, 1)$. -/
theorem exists_holderModification_randomSupportInterval
    {ι : Type*} [Fintype ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    {r t : ι → ℝ} (hr0 : ∀ i, 0 < r i) (hr1 : ∀ i, r i < 1)
    {K s' : ℝ} {μ : Measure (ℕ → ι)} (hμ : HasSymbolicLocalDimGt r K s' μ)
    {B C M : ℝ} {θLaw : Measure ℝ} [IsProbabilityMeasure θLaw]
    (hsupp : θLaw (Set.Icc (-B) B)ᶜ = 0) (hθ : HasFourierPowerDecay C M θLaw)
    {β : ℝ≥0} (hβ0 : 0 < (β : ℝ))
    (hβ : (β : ℝ) < min ((min (s' - 1) (M - 1)) / 2) 1) :
    ∃ g : randomSupportInterval r t B → BoundedPerturbSpace ι B → ℝ,
      (∀ x : randomSupportInterval r t B, Measurable (g x)) ∧
      (∀ x : carlesonGoodPoints r t μ B θLaw,
        boundedTreeMeasure (B := B) ι θLaw
          {Θ | randomDensity r t μ Θ x =
            g ⟨x.1, carlesonGoodPoints_subset_randomSupportInterval r t μ B θLaw x.2⟩ Θ} = 1) ∧
      (∀ Θ : BoundedPerturbSpace ι B,
        Continuous (fun x : randomSupportInterval r t B ↦ g x Θ)) ∧
      ∀ (Θ : BoundedPerturbSpace ι B) (δ : ℝ≥0), (δ : ℝ) ≤ (β : ℝ) →
        ∃ L : ℝ≥0, HolderWith L δ (fun x : randomSupportInterval r t B ↦ g x Θ) := by
  have hμ_fin : IsFiniteMeasure μ := hμ.isFiniteMeasure
  obtain ⟨γ, m, hγ0, hγ1, hsγ, hMγ, hm1, hα1, hβ_bound⟩ :=
    exists_even_moment_params_of_lt hβ0 hβ
  have hM : 1 < M := by linarith
  have hL2 := ae_boundedTreeMeasure_absolutelyContinuous_and_memLp_rnDeriv_two
    (t := t) hr0 hr1 hμ hsupp hθ hM
  obtain ⟨C_inc, hC_nn, hinc⟩ :=
    exists_integral_sub_randomDensity_rpow_even_le (t := t) hr0 hr1 hμ hsupp hθ hγ0 hγ1 hsγ hMγ hm1
  have hp_pos : (0 : ℝ) < (2 * m : ℝ) := by
    have hm_pos : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
    linarith
  obtain ⟨g, hg_meas, hg_mod, hg_cont, hg_hold⟩ :=
    exists_holderModification_randomDensity_closure μ hsupp hr0 hr1 hL2 hp_pos hC_nn hα1
      (fun a b ↦ (hinc a b).1) (fun a b ↦ (hinc a b).2)
  exact ⟨g, hg_meas, hg_mod, hg_cont, fun Θ δ hδβ ↦ hg_hold Θ δ (hδβ.trans_lt hβ_bound)⟩

end IncrementBoundAndPropMain

end Papers.arxiv_2412_06008
