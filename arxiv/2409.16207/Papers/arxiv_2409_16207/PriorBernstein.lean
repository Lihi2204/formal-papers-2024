module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Claudia Kirch, Alexander Meier, Renate
   Meyer, Yifu Tang, "Asymptotic considerations in a Bayesian linear model with
   nonparametrically modelled time series innovations", arXiv:2409.16207 (v1),
   https://arxiv.org/abs/2409.16207. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Topology.MetricSpace.CoveringNumbers
public import Papers.arxiv_2409_16207.BernsteinApprox

import Mathlib.MeasureTheory.Measure.Prod

/-!
# Truncated Bernstein–Gamma Prior, Sieve Covering Numbers, and Complement Tail Bounds

This module establishes the probability-measure properties and truncation-set positivity of the
Bernstein–Gamma process spectral prior `P_{τ₀,τ₁}`, defines the parametric and nonparametric sieves
`𝒜_n^{(1)}`, `𝒜_n^{(2)}`, and `𝒜_n`, and proves the `L^∞` covering-number bound and exponential
prior-tail bound in Claudia Kirch, Alexander Meier, Renate Meyer, and Yifu Tang, *"Asymptotic
considerations in a Bayesian linear model with nonparametrically modelled time series
innovations"* (`arXiv:2409.16207v1`), proved under standard Lean axioms.

## Main declarations

- **Bernstein–Gamma prior positivity and truncation conditioning**:
  `isProbabilityMeasure_bernsteinGammaPrior`, `bernsteinGridPart_measurable`,
  `bernsteinGridPart_pairwise_disjoint`, `bernsteinGridPart_subset_Icc`,
  `specBaseMeasure_real_bernsteinGridPart`, `pos_bernsteinGammaPrior_specTruncSet`,
  `isProbabilityMeasure_truncBernsteinGammaPrior`, `isProbabilityMeasure_jointTruncPrior`,
  `truncBernsteinGammaPrior_compl_specTruncSet`, `bernsteinGammaPrior_real_le_trunc`.
- **Sieve definitions, `L^∞` covering numbers, and complement tail bounds**:
  `bvmParamSieve`, `bvmSpecSieve`, `bvmJointSieve`, `exists_finset_cover_bvmSpecSieve`,
  `coveringNumber_bvmSpecSieve_le`, `measurableSet_bvmSpecSieve`,
  `truncBernsteinGammaPrior_compl_bvmSpecSieve_le`.

## Source correspondence

- `BvM.tex` (`arXiv:2409.16207v1`):
  - `\label{section_prior}` & `\label{eq:truncationForBvMSet}` (L270–320): Bernstein–Gamma prior
    measurability, `P(𝒞_{τ₀,τ₁}) > 0`, and conditional probability properties of `P_{τ₀,τ₁}`.
  - `\label{eq:sieveDefThetaF}` (L888–961): parameter and spectral sieves, `L^∞` covering number,
    and exponential tail bound on `P_{τ₀,τ₁}((𝒜_n^{(2)})^c)`.
-/

public section

noncomputable section

namespace Papers.arxiv_2409_16207

open Filter MeasureTheory Metric ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal unitInterval

/-! ### 1. Bernstein–Gamma Prior Positivity and Truncation Conditioning -/

section PriorPositivity

/-- Under `IsDegreePriorAssump p`, the untruncated Bernstein–Gamma prior `bernsteinGammaPrior α β p`
is a probability measure on `SpecFun` (for any `α, β : ℝ → ℝ`). -/
theorem isProbabilityMeasure_bernsteinGammaPrior (α β : ℝ → ℝ) {p : ℕ → ℝ}
    (hp : IsDegreePriorAssump p) :
    IsProbabilityMeasure (bernsteinGammaPrior α β p) := by
  let : IsProbabilityMeasure (degreePriorMeasure p) := hp.isProbabilityMeasure
  rw [bernsteinGammaPrior_def]
  exact (Measure.isProbabilityMeasure_map_iff
    measurable_bernsteinGammaFunc_uncurry.aemeasurable).mpr inferInstance

/-- Each Bernstein grid cell `bernsteinGridPart k j` is Borel measurable. -/
theorem bernsteinGridPart_measurable (k : ℕ) (j : Fin k) :
    MeasurableSet (bernsteinGridPart k j) := by
  rw [bernsteinGridPart_def]; exact measurableSet_Ioc

/-- The Bernstein grid cells `bernsteinGridPart k j` are pairwise disjoint for `j : Fin k`. -/
theorem bernsteinGridPart_pairwise_disjoint (k : ℕ) :
    Pairwise (Function.onFun Disjoint (bernsteinGridPart k)) := fun i j hij ↦ by
  rw [Function.onFun, Set.disjoint_left]
  intro x hxi hxj; rw [mem_bernsteinGridPart_iff] at hxi hxj
  have hk : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_of_lt i.2)
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
  · have : ((i.1 : ℝ) + 1) * Real.pi / (k : ℝ) ≤ (j.1 : ℝ) * Real.pi / (k : ℝ) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
        (by exact_mod_cast Nat.succ_le_of_lt hlt) Real.pi_pos.le) hk.le
    linarith [hxi.2, hxj.1]
  · have : ((j.1 : ℝ) + 1) * Real.pi / (k : ℝ) ≤ (i.1 : ℝ) * Real.pi / (k : ℝ) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
        (by exact_mod_cast Nat.succ_le_of_lt hgt) Real.pi_pos.le) hk.le
    linarith [hxj.2, hxi.1]

/-- Every Bernstein grid cell `bernsteinGridPart k j` is contained in `[0, π]`. -/
theorem bernsteinGridPart_subset_Icc (k : ℕ) (j : Fin k) :
    bernsteinGridPart k j ⊆ Set.Icc (0 : ℝ) Real.pi := fun x hx ↦ by
  rw [mem_bernsteinGridPart_iff] at hx
  have hk : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_of_lt j.2)
  have hj : (j.1 : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast Nat.succ_le_of_lt j.2
  exact ⟨(div_nonneg (mul_nonneg (Nat.cast_nonneg _) Real.pi_pos.le) hk.le).trans hx.1.le,
    hx.2.trans ((div_le_iff₀ hk).mpr (by nlinarith [Real.pi_pos]))⟩

/-- Base measure of each Bernstein grid cell:
`specBaseMeasure.real (bernsteinGridPart k j) = π / k`. -/
theorem specBaseMeasure_real_bernsteinGridPart (k : ℕ) (j : Fin k) :
    specBaseMeasure.real (bernsteinGridPart k j) = Real.pi / (k : ℝ) := by
  have hk : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_of_lt j.2)
  rw [specBaseMeasure_def, measureReal_restrict_apply (bernsteinGridPart_measurable k j),
    Set.inter_eq_left.mpr (bernsteinGridPart_subset_Icc k j), bernsteinGridPart_def,
    Real.volume_real_Ioc_of_le (div_le_div_of_nonneg_right (by linarith [Real.pi_pos]) hk.le)]
  field_simp; ring

/-- Strict positivity of the untruncated Bernstein–Gamma prior mass on `specTruncSet τ₀ τ₁`
whenever `0 < τ₀ < τ₁`. -/
theorem pos_bernsteinGammaPrior_specTruncSet {α β : ℝ → ℝ} {p : ℕ → ℝ} {τ₀ τ₁ : ℝ}
    (hGP : IsGammaProcessAssump α β) (hp : IsDegreePriorAssump p)
    (hτ₀ : 0 < τ₀) (hτ : τ₀ < τ₁) :
    0 < bernsteinGammaPrior α β p (specTruncSet τ₀ τ₁) := by
  obtain ⟨hα, hβ, _, g₀, g₁, hg₀, hg₀₁, hbnd⟩ := isGammaProcessAssump_def α β ▸ hGP
  obtain ⟨_, hp_nn, _, _, A₁, _, _, _, hA₁, _, _, _, hbd⟩ := isDegreePriorAssump_def p ▸ hp
  let : IsProbabilityMeasure (degreePriorMeasure p) := hp.isProbabilityMeasure
  let : IsProbabilityMeasure (bernsteinGammaPrior α β p) :=
    isProbabilityMeasure_bernsteinGammaPrior α β hp
  set m : ℝ := (τ₀ + τ₁) / 2; set δ : ℝ := (τ₁ - τ₀) / 4
  set E₁ : Set (Measure ℝ) :=
    {Φ : Measure ℝ | ∀ j : Fin 1, |(Φ (bernsteinGridPart 1 j)).toReal - m| ≤ δ}
  have hsub : E₁ ×ˢ ({1} : Set ℕ) ⊆
      (fun q : Measure ℝ × ℕ ↦ bernsteinGammaFunc q.1 q.2) ⁻¹' specTruncSet τ₀ τ₁ := by
    rintro ⟨Φ, k⟩ ⟨hΦ, hk⟩; rw [mem_singleton_iff] at hk; subst hk
    rw [mem_preimage, mem_specTruncSet_iff]
    set c : ℝ := (Φ (bernsteinGridPart 1 0)).toReal; have hc := abs_sub_le_iff.mp (hΦ 0)
    have hc_lo : τ₀ ≤ c := by dsimp [m, δ] at hc; linarith [hc.2]
    have hc_hi : c ≤ τ₁ := by dsimp [m, δ] at hc; linarith [hc.1]
    have hconst : bernsteinGammaFunc Φ 1 = ContinuousMap.const SpecDom c := by
      ext ω; rw [bernsteinGammaFunc_apply, Fin.sum_univ_one]; simp [c, bernsteinBetaPDFReal_apply]
    have hd : ∀ ω : SpecDom, HasDerivWithinAt
        (Set.IccExtend Real.pi_pos.le (ContinuousMap.const SpecDom c))
        ((0 : SpecFun) ω) (Set.Icc (0 : ℝ) Real.pi) (ω : ℝ) := fun ω ↦
      (hasDerivAt_const (ω : ℝ) c).hasDerivWithinAt.congr
        (fun x hx ↦ by rw [Set.IccExtend_of_mem _ _ hx]; rfl) (by rw [Set.IccExtend_val]; rfl)
    rw [hconst]; refine ⟨isSpecC1_iff.mpr ⟨0, hd⟩, fun _ ↦ hc_lo, ?_⟩
    rw [specLipNorm_apply, IsSpecC1.specLipSlope_eq_norm_deriv hd, norm_zero, add_zero]
    exact (ContinuousMap.norm_le _ (hτ₀.le.trans hτ.le)).mpr fun ω ↦ by
      rw [ContinuousMap.const_apply, Real.norm_of_nonneg (hτ₀.le.trans hc_lo)]; exact hc_hi
  have hsb_pos : 0 < (gammaProcessLaw α β specBaseMeasure).real E₁ :=
    (isGammaProcess_gammaProcessLaw α β specBaseMeasure).smallBall_pos hα hβ hg₀ hg₀₁
      (hbnd.mono fun _ h ↦ h.1) (hbnd.mono fun _ h ↦ h.2) (bernsteinGridPart_measurable 1)
      (bernsteinGridPart_pairwise_disjoint 1) (fun j ↦ pos_iff_ne_zero.mpr fun h0 ↦ by
        have hr := specBaseMeasure_real_bernsteinGridPart 1 j
        rw [measureReal_def, h0, ENNReal.toReal_zero, Nat.cast_one, div_one] at hr
        exact Real.pi_pos.ne' hr.symm)
      (fun _ ↦ m) (by dsimp [δ]; linarith) (fun _ ↦ by dsimp [m, δ]; linarith)
  have hp1_pos : 0 < (degreePriorMeasure p).real {1} := by
    rw [degreePriorMeasure_real_singleton hp_nn]
    have h1 := (hbd 1 le_rfl).1
    rw [Nat.cast_one, Real.log_one, mul_zero, Real.exp_zero, mul_one] at h1
    exact hA₁.trans_le h1
  have hle : (gammaProcessLaw α β specBaseMeasure).real E₁ * (degreePriorMeasure p).real {1} ≤
      (bernsteinGammaPrior α β p).real (specTruncSet τ₀ τ₁) := by
    rw [show (gammaProcessLaw α β specBaseMeasure).real E₁ * (degreePriorMeasure p).real {1} =
        ((gammaProcessLaw α β specBaseMeasure).prod (degreePriorMeasure p)).real
          (E₁ ×ˢ ({1} : Set ℕ)) by simp [measureReal_def, Measure.prod_prod, ENNReal.toReal_mul],
      show (bernsteinGammaPrior α β p).real (specTruncSet τ₀ τ₁) =
        ((gammaProcessLaw α β specBaseMeasure).prod (degreePriorMeasure p)).real
          ((fun q : Measure ℝ × ℕ ↦ bernsteinGammaFunc q.1 q.2) ⁻¹' specTruncSet τ₀ τ₁) by
        simp [bernsteinGammaPrior_def, measureReal_def,
          Measure.map_apply measurable_bernsteinGammaFunc_uncurry
            (measurableSet_specTruncSet τ₀ τ₁)]]
    exact measureReal_mono hsub
  have hreal_pos := (mul_pos hsb_pos hp1_pos).trans_le hle
  exact pos_iff_ne_zero.mpr fun h0 ↦ by
    rw [measureReal_def, h0, ENNReal.toReal_zero] at hreal_pos; exact lt_irrefl 0 hreal_pos

/-- Under `IsGammaProcessAssump α β`, `IsDegreePriorAssump p`, and `0 < τ₀ < τ₁`, the truncated
Bernstein–Gamma prior `truncBernsteinGammaPrior α β p τ₀ τ₁` is a probability measure. -/
theorem isProbabilityMeasure_truncBernsteinGammaPrior {α β : ℝ → ℝ} {p : ℕ → ℝ} {τ₀ τ₁ : ℝ}
    (hGP : IsGammaProcessAssump α β) (hp : IsDegreePriorAssump p)
    (hτ₀ : 0 < τ₀) (hτ : τ₀ < τ₁) :
    IsProbabilityMeasure (truncBernsteinGammaPrior α β p τ₀ τ₁) := by
  let : IsProbabilityMeasure (bernsteinGammaPrior α β p) :=
    isProbabilityMeasure_bernsteinGammaPrior α β hp
  rw [truncBernsteinGammaPrior_def]
  exact cond_isProbabilityMeasure (pos_bernsteinGammaPrior_specTruncSet hGP hp hτ₀ hτ).ne'

/-- Under `[IsProbabilityMeasure πθ]`, `IsGammaProcessAssump α β`, `IsDegreePriorAssump p`, and
`0 < τ₀ < τ₁`, `jointTruncPrior πθ α β p τ₀ τ₁` is a probability measure. -/
theorem isProbabilityMeasure_jointTruncPrior {r : ℕ}
    (πθ : Measure (EuclideanSpace ℝ (Fin r))) [IsProbabilityMeasure πθ]
    {α β : ℝ → ℝ} {p : ℕ → ℝ} {τ₀ τ₁ : ℝ}
    (hGP : IsGammaProcessAssump α β) (hp : IsDegreePriorAssump p)
    (hτ₀ : 0 < τ₀) (hτ : τ₀ < τ₁) :
    IsProbabilityMeasure (jointTruncPrior πθ α β p τ₀ τ₁) := by
  let : IsProbabilityMeasure (truncBernsteinGammaPrior α β p τ₀ τ₁) :=
    isProbabilityMeasure_truncBernsteinGammaPrior hGP hp hτ₀ hτ
  rw [jointTruncPrior_def]; infer_instance

/-- The truncated Bernstein–Gamma prior puts zero mass outside `specTruncSet τ₀ τ₁`. -/
theorem truncBernsteinGammaPrior_compl_specTruncSet (α β : ℝ → ℝ) (p : ℕ → ℝ) (τ₀ τ₁ : ℝ) :
    truncBernsteinGammaPrior α β p τ₀ τ₁ (specTruncSet τ₀ τ₁)ᶜ = 0 := by
  rw [truncBernsteinGammaPrior_def, cond_apply (measurableSet_specTruncSet τ₀ τ₁),
    Set.inter_compl_self, measure_empty, mul_zero]

/-- Conditioning on `specTruncSet τ₀ τ₁` can only increase the real probability of any subset
`E ⊆ specTruncSet τ₀ τ₁`. -/
theorem bernsteinGammaPrior_real_le_trunc {α β : ℝ → ℝ} {p : ℕ → ℝ} {τ₀ τ₁ : ℝ}
    (hp : IsDegreePriorAssump p) {E : Set SpecFun} (hsub : E ⊆ specTruncSet τ₀ τ₁) :
    (bernsteinGammaPrior α β p).real E ≤
      (truncBernsteinGammaPrior α β p τ₀ τ₁).real E := by
  let : IsProbabilityMeasure (bernsteinGammaPrior α β p) :=
    isProbabilityMeasure_bernsteinGammaPrior α β hp
  by_cases h0 : bernsteinGammaPrior α β p (specTruncSet τ₀ τ₁) = 0
  · simp [measureReal_def, measure_mono_null hsub h0]
  · rw [truncBernsteinGammaPrior_def, measureReal_def, measureReal_def,
      cond_apply (measurableSet_specTruncSet τ₀ τ₁), Set.inter_eq_right.mpr hsub,
      ENNReal.toReal_mul, ENNReal.toReal_inv, ← measureReal_def, ← measureReal_def]
    have hpos : 0 < (bernsteinGammaPrior α β p).real (specTruncSet τ₀ τ₁) :=
      ENNReal.toReal_pos h0 (measure_ne_top _ _)
    have hle1 : (bernsteinGammaPrior α β p).real (specTruncSet τ₀ τ₁) ≤ 1 := by
      simpa only [measureReal_def, measure_univ, ENNReal.toReal_one] using
        measureReal_mono (Set.subset_univ (specTruncSet τ₀ τ₁)) (μ := bernsteinGammaPrior α β p)
    simpa only [one_mul] using
      mul_le_mul_of_nonneg_right ((one_le_inv₀ hpos).mpr hle1) measureReal_nonneg

end PriorPositivity

/-! ### 2. Sieve Definitions, `L^∞` Covering Numbers, and Complement Tail Bounds -/

section SieveEntropyAndTail

/-- Parametric Euclidean ball sieve `𝒜_n^{(1)} = {θ ∈ ℝ^r : ‖θ‖ < R}` (`BvM.tex` L889). -/
def bvmParamSieve (r : ℕ) (R : ℝ) : Set (EuclideanSpace ℝ (Fin r)) :=
  {θ : EuclideanSpace ℝ (Fin r) | ‖θ‖ < R}

/-- Unfolding equation for `bvmParamSieve`. -/
theorem bvmParamSieve_def (r : ℕ) (R : ℝ) :
    bvmParamSieve r R = {θ : EuclideanSpace ℝ (Fin r) | ‖θ‖ < R} := by rfl

@[simp, grind =]
theorem mem_bvmParamSieve_iff {r : ℕ} {R : ℝ} {θ : EuclideanSpace ℝ (Fin r)} :
    θ ∈ bvmParamSieve r R ↔ ‖θ‖ < R := by rfl

/-- Nonparametric Bernstein spectral sieve
`𝒜_n^{(2)} = (⋃_{k=1}^K {𝔅(k, w) : w ∈ ℝ_{≥ 0}^k}) ∩ 𝒞_{τ₀,τ₁}` (`BvM.tex` L890). -/
def bvmSpecSieve (τ₀ τ₁ : ℝ) (K : ℕ) : Set SpecFun :=
  (⋃ k ∈ Finset.Icc 1 K,
    {f : SpecFun | ∃ w : Fin k → ℝ, (∀ j : Fin k, 0 ≤ w j) ∧ f = bernsteinSpecCurve k w}) ∩
    specTruncSet τ₀ τ₁

/-- Unfolding equation for `bvmSpecSieve`. -/
theorem bvmSpecSieve_def (τ₀ τ₁ : ℝ) (K : ℕ) :
    bvmSpecSieve τ₀ τ₁ K =
      (⋃ k ∈ Finset.Icc 1 K,
        {f : SpecFun | ∃ w : Fin k → ℝ, (∀ j : Fin k, 0 ≤ w j) ∧ f = bernsteinSpecCurve k w}) ∩
        specTruncSet τ₀ τ₁ := by rfl

@[simp, grind =]
theorem mem_bvmSpecSieve_iff {τ₀ τ₁ : ℝ} {K : ℕ} {f : SpecFun} :
    f ∈ bvmSpecSieve τ₀ τ₁ K ↔
      (∃ k ∈ Finset.Icc 1 K, ∃ w : Fin k → ℝ,
        (∀ j : Fin k, 0 ≤ w j) ∧ f = bernsteinSpecCurve k w) ∧
        f ∈ specTruncSet τ₀ τ₁ := by simp [bvmSpecSieve_def]

/-- Joint parameter-and-spectral sieve `𝒜_n = 𝒜_n^{(1)} × 𝒜_n^{(2)}` (`BvM.tex` L888). -/
def bvmJointSieve (r : ℕ) (τ₀ τ₁ R : ℝ) (K : ℕ) :
    Set (EuclideanSpace ℝ (Fin r) × SpecFun) :=
  bvmParamSieve r R ×ˢ bvmSpecSieve τ₀ τ₁ K

/-- Unfolding equation for `bvmJointSieve`. -/
theorem bvmJointSieve_def (r : ℕ) (τ₀ τ₁ R : ℝ) (K : ℕ) :
    bvmJointSieve r τ₀ τ₁ R K = bvmParamSieve r R ×ˢ bvmSpecSieve τ₀ τ₁ K := by rfl

@[simp, grind =]
theorem mem_bvmJointSieve_iff {r : ℕ} {τ₀ τ₁ R : ℝ} {K : ℕ}
    {q : EuclideanSpace ℝ (Fin r) × SpecFun} :
    q ∈ bvmJointSieve r τ₀ τ₁ R K ↔
      q.1 ∈ bvmParamSieve r R ∧ q.2 ∈ bvmSpecSieve τ₀ τ₁ K := by rfl

private lemma weight_le_tau_one_of_mem_specTruncSet {τ₀ τ₁ : ℝ} (_hτ₀ : 0 ≤ τ₀) {k : ℕ}
    {w : Fin k → ℝ} (hw : ∀ j : Fin k, 0 ≤ w j)
    (hf : bernsteinSpecCurve k w ∈ specTruncSet τ₀ τ₁) (j : Fin k) : w j ≤ τ₁ := by
  rw [mem_specTruncSet_iff] at hf
  have hint := intervalIntegral.integral_mono_on (a := (0 : ℝ)) (b := Real.pi) Real.pi_pos.le
    (((bernsteinSpecCurve k w).continuous.Icc_extend').intervalIntegrable 0 Real.pi)
    (intervalIntegrable_const (μ := volume) (c := τ₁)) fun u hu ↦ by
      change Set.IccExtend Real.pi_pos.le (bernsteinSpecCurve k w) u ≤ τ₁
      rw [Set.IccExtend_of_mem _ _ hu]
      exact (le_abs_self _).trans
        ((Real.norm_eq_abs _ ▸ (bernsteinSpecCurve k w).norm_coe_le_norm ⟨u, hu⟩).trans
          ((norm_le_specLipNorm _).trans hf.2.2))
  rw [integral_zero_pi_bernsteinSpecCurve, intervalIntegral.integral_const, smul_eq_mul,
    sub_zero] at hint
  exact (Finset.single_le_sum (fun i _ ↦ hw i) (Finset.mem_univ j)).trans
    (by nlinarith [Real.pi_pos])

/-- Explicit finite internal `L^∞` `δ`-net for `bvmSpecSieve τ₀ τ₁ K` (`BvM.tex` L930, Choudhuri
et al. Lemma B.4): for `0 < τ₀ ≤ τ₁`, `1 ≤ K`, and `0 < δ`, there exists
`F ⊆ bvmSpecSieve τ₀ τ₁ K` with `F.card ≤ K * (⌈2 * K * τ₁ / δ⌉₊ + 1)^K` covering
`bvmSpecSieve τ₀ τ₁ K` within sup-norm `δ`. -/
theorem exists_finset_cover_bvmSpecSieve {τ₀ τ₁ δ : ℝ} {K : ℕ}
    (hτ₀ : 0 < τ₀) (_hτ : τ₀ ≤ τ₁) (hK : 1 ≤ K) (hδ : 0 < δ) :
    ∃ F : Finset SpecFun, (↑F : Set SpecFun) ⊆ bvmSpecSieve τ₀ τ₁ K ∧
      F.card ≤ K * (⌈2 * (K : ℝ) * τ₁ / δ⌉₊ + 1) ^ K ∧
      ∀ f ∈ bvmSpecSieve τ₀ τ₁ K, ∃ g ∈ F, ‖f - g‖ ≤ δ := by
  classical
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (by omega)
  set M : ℕ := ⌈2 * (K : ℝ) * τ₁ / δ⌉₊; set η : ℝ := δ / (2 * (K : ℝ))
  have hη_pos : 0 < η := by dsimp [η]; positivity
  have hMη : τ₁ ≤ (M : ℝ) * η := by
    have h1 := mul_le_mul_of_nonneg_right (Nat.le_ceil (2 * (K : ℝ) * τ₁ / δ)) hη_pos.le
    rwa [show (2 * (K : ℝ) * τ₁ / δ) * η = τ₁ by dsimp [η]; field_simp [hK_pos.ne', hδ.ne']] at h1
  let cellValid (k : ℕ) (m : Fin k → Fin (M + 1)) : Prop :=
    ∃ w : Fin k → ℝ, (∀ j : Fin k, 0 ≤ w j ∧ |w j - ((m j).1 : ℝ) * η| ≤ η) ∧
      bernsteinSpecCurve k w ∈ bvmSpecSieve τ₀ τ₁ K
  let Fk (k : ℕ) : Finset SpecFun :=
    (Finset.univ.filter (cellValid k)).image fun m : Fin k → Fin (M + 1) ↦
      if h : cellValid k m then bernsteinSpecCurve k h.choose else 0
  set F : Finset SpecFun := (Finset.Icc 1 K).biUnion Fk
  refine ⟨F, fun g hg ↦ ?_, ?_, fun f hf ↦ ?_⟩
  · rcases Finset.mem_biUnion.mp (Finset.mem_coe.mp hg) with ⟨k, _, hgk⟩
    rcases Finset.mem_image.mp hgk with ⟨m, hm, rfl⟩
    have hval : cellValid k m := (Finset.mem_filter.mp hm).2
    rw [dite_eq_left hval]; exact hval.choose_spec.2
  · calc F.card ≤ ∑ k ∈ Finset.Icc 1 K, (Fk k).card := Finset.card_biUnion_le
      _ ≤ ∑ _k ∈ Finset.Icc 1 K, (M + 1) ^ K := Finset.sum_le_sum fun k hk ↦
          Finset.card_image_le.trans ((Finset.card_le_card (Finset.filter_subset _ _)).trans <| by
            simpa using Nat.pow_le_pow_right (Nat.succ_pos M) (Finset.mem_Icc.mp hk).2)
      _ = K * (M + 1) ^ K := by
          rw [Finset.sum_const, Nat.card_Icc, show K + 1 - 1 = K by omega, smul_eq_mul]
  · have hf_orig := hf
    rcases (mem_bvmSpecSieve_iff.mp hf).1 with ⟨k, hk_mem, w, hw_nn, rfl⟩
    have hw_hi := weight_le_tau_one_of_mem_specTruncSet hτ₀.le hw_nn (mem_bvmSpecSieve_iff.mp hf).2
    let m : Fin k → Fin (M + 1) := fun j ↦
      ⟨⌊w j / η⌋₊, Nat.lt_succ_of_le <| Nat.floor_le_of_le <|
        (div_le_iff₀ hη_pos).mpr ((hw_hi j).trans hMη)⟩
    have hm_close : ∀ j : Fin k, |w j - ((m j).1 : ℝ) * η| ≤ η := fun j ↦ by
      have hlo := mul_le_mul_of_nonneg_right
        (Nat.floor_le (div_nonneg (hw_nn j) hη_pos.le)) hη_pos.le
      have hhi := mul_le_mul_of_nonneg_right (Nat.lt_floor_add_one (w j / η)).le hη_pos.le
      rw [div_mul_cancel₀ _ hη_pos.ne'] at hlo hhi; exact abs_le.mpr ⟨by linarith, by linarith⟩
    have hval : cellValid k m := ⟨w, fun j ↦ ⟨hw_nn j, hm_close j⟩, hf_orig⟩
    refine ⟨bernsteinSpecCurve k hval.choose, Finset.mem_biUnion.mpr ⟨k, hk_mem,
      Finset.mem_image.mpr ⟨m, Finset.mem_filter.mpr ⟨Finset.mem_univ m, hval⟩,
        by simp [hval]⟩⟩, ?_⟩
    have hw_diff : ∀ j : Fin k, |w j - hval.choose j| ≤ 2 * η := fun j ↦ by
      have htri := abs_add_le (w j - ((m j).1 : ℝ) * η) (((m j).1 : ℝ) * η - hval.choose j)
      rw [sub_add_sub_cancel, abs_sub_comm (((m j).1 : ℝ) * η)] at htri
      linarith [hm_close j, (hval.choose_spec.1 j).2]
    have hk_le_K : (k : ℝ) ≤ (K : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hk_mem).2
    exact (norm_bernsteinSpecCurve_sub_le_max k w hval.choose (by positivity) hw_diff).trans <|
      (mul_le_mul_of_nonneg_right hk_le_K (by positivity)).trans_eq <| by
        dsimp [η]; field_simp [hK_pos.ne']

/-- Internal `Metric.coveringNumber` bound for `bvmSpecSieve τ₀ τ₁ K` in `(SpecFun, ‖·‖_∞)`. -/
theorem coveringNumber_bvmSpecSieve_le {τ₀ τ₁ : ℝ} {K : ℕ} (δ : ℝ≥0)
    (hτ₀ : 0 < τ₀) (hτ : τ₀ ≤ τ₁) (hK : 1 ≤ K) (hδ : 0 < (δ : ℝ)) :
    Metric.coveringNumber δ (bvmSpecSieve τ₀ τ₁ K) ≤
      ((K * (⌈2 * (K : ℝ) * τ₁ / (δ : ℝ)⌉₊ + 1) ^ K : ℕ) : ℕ∞) := by
  obtain ⟨F, hF_sub, hF_card, hF_cov⟩ := exists_finset_cover_bvmSpecSieve hτ₀ hτ hK hδ
  have hisCov : Metric.IsCover δ (bvmSpecSieve τ₀ τ₁ K) (↑F : Set SpecFun) := fun f hf ↦ by
    obtain ⟨g, hgF, hfg⟩ := hF_cov f hf; refine ⟨g, hgF, ?_⟩
    change edist f g ≤ (δ : ℝ≥0∞); rw [edist_dist, dist_eq_norm]
    exact ENNReal.ofReal_le_coe.mpr hfg
  calc Metric.coveringNumber δ (bvmSpecSieve τ₀ τ₁ K)
      ≤ (↑F : Set SpecFun).encard := hisCov.coveringNumber_le_encard hF_sub
    _ = (F.card : ℕ∞) := Set.encard_coe_eq_coe_finsetCard F
    _ ≤ ((K * (⌈2 * (K : ℝ) * τ₁ / (δ : ℝ)⌉₊ + 1) ^ K : ℕ) : ℕ∞) := Nat.cast_le.mpr hF_card

/-- Borel measurability of `bvmSpecSieve τ₀ τ₁ K` for `0 ≤ τ₀`. -/
theorem measurableSet_bvmSpecSieve {τ₀ τ₁ : ℝ} (hτ₀ : 0 ≤ τ₀) (K : ℕ) :
    MeasurableSet (bvmSpecSieve τ₀ τ₁ K) := by
  set B_meas : Set SpecFun :=
    (⋃ k ∈ Finset.Icc 1 K, bernsteinSpecCurve k '' Set.Icc 0 (fun _ : Fin k ↦ τ₁)) ∩
      specTruncSet τ₀ τ₁
  have hB_meas : MeasurableSet B_meas :=
    (MeasurableSet.biUnion (Finset.Icc 1 K).countable_toSet fun k _ ↦
      (isCompact_Icc.image (continuous_bernsteinSpecCurve k)).isClosed.measurableSet).inter
      (measurableSet_specTruncSet τ₀ τ₁)
  have hB_eq : B_meas = bvmSpecSieve τ₀ τ₁ K := by
    ext f; simp only [B_meas, mem_inter_iff, mem_iUnion, mem_image, mem_bvmSpecSieve_iff]
    exact ⟨fun ⟨⟨k, hk, w, hw, hfw⟩, hf_tr⟩ ↦ ⟨⟨k, hk, w, hw.1, hfw.symm⟩, hf_tr⟩,
      fun ⟨⟨k, hk, w, hw, hfw⟩, hf_tr⟩ ↦ ⟨⟨k, hk, w, ⟨hw, fun j ↦
        weight_le_tau_one_of_mem_specTruncSet hτ₀ hw (hfw ▸ hf_tr) j⟩, hfw.symm⟩, hf_tr⟩⟩
  exact hB_eq ▸ hB_meas

/-- Exponential prior-tail bound for the complement of `bvmSpecSieve τ₀ τ₁ K` under the truncated
Bernstein–Gamma prior (`BvM.tex` L955–957):
`P_{τ₀,τ₁}((𝒜_n^{(2)})^c) ≤ C₁ * exp(-c₁ * K)`. -/
theorem truncBernsteinGammaPrior_compl_bvmSpecSieve_le {α β : ℝ → ℝ} {p : ℕ → ℝ} {τ₀ τ₁ : ℝ}
    (hGP : IsGammaProcessAssump α β) (hp : IsDegreePriorAssump p)
    (hτ₀ : 0 < τ₀) (hτ : τ₀ < τ₁) :
    ∃ C₁ c₁ : ℝ, 0 < C₁ ∧ 0 < c₁ ∧
      ∀ K : ℕ, (truncBernsteinGammaPrior α β p τ₀ τ₁).real (bvmSpecSieve τ₀ τ₁ K)ᶜ ≤
        C₁ * Real.exp (-c₁ * (K : ℝ)) := by
  let : IsProbabilityMeasure (degreePriorMeasure p) := hp.isProbabilityMeasure
  let : IsProbabilityMeasure (gammaProcessLaw α β specBaseMeasure) :=
    isProbabilityMeasure_gammaProcessLaw α β specBaseMeasure
  let : IsProbabilityMeasure (bernsteinGammaPrior α β p) :=
    isProbabilityMeasure_bernsteinGammaPrior α β hp
  obtain ⟨hp0, _, _, _, _⟩ := isDegreePriorAssump_def p ▸ hp
  obtain ⟨C_tail, c_tail, hC_tail, hc_tail, htail⟩ := degreePriorMeasure_real_gt_le hp
  have hpos_r : 0 < (bernsteinGammaPrior α β p).real (specTruncSet τ₀ τ₁) :=
    ENNReal.toReal_pos (pos_bernsteinGammaPrior_specTruncSet hGP hp hτ₀ hτ).ne'
      (measure_ne_top _ _)
  set C₁ : ℝ := C_tail / (bernsteinGammaPrior α β p).real (specTruncSet τ₀ τ₁)
  refine ⟨C₁, c_tail, div_pos hC_tail hpos_r, hc_tail, fun K ↦ ?_⟩
  set μProd := (gammaProcessLaw α β specBaseMeasure).prod (degreePriorMeasure p)
  set S_bad : Set SpecFun := specTruncSet τ₀ τ₁ ∩ (bvmSpecSieve τ₀ τ₁ K)ᶜ
  have hpre_sub : (fun q : Measure ℝ × ℕ ↦ bernsteinGammaFunc q.1 q.2) ⁻¹' S_bad ⊆
      Set.univ ×ˢ ({0} ∪ {k : ℕ | K < k}) := by
    rintro ⟨Φ, k⟩ ⟨h1, h2⟩; refine ⟨trivial, ?_⟩
    rcases Nat.eq_zero_or_pos k with rfl | hk_pos
    · exact Or.inl rfl
    · by_cases hk_le : k ≤ K
      · exact False.elim (h2 (mem_bvmSpecSieve_iff.mpr ⟨⟨k, Finset.mem_Icc.mpr ⟨hk_pos, hk_le⟩,
          fun j ↦ (Φ (bernsteinGridPart k j)).toReal, fun _ ↦ ENNReal.toReal_nonneg,
          bernsteinGammaFunc_def Φ k⟩, h1⟩))
      · exact Or.inr (lt_of_not_ge hk_le)
  have hzero_null : degreePriorMeasure p {0} = 0 := by
    rw [degreePriorMeasure_def, withDensity_apply _ .of_discrete,
      ← lintegral_indicator .of_discrete, lintegral_count,
      tsum_eq_single 0 (fun j hj ↦ by simp [hj]),
      Set.indicator_of_mem (Set.mem_singleton 0), hp0, ENNReal.ofReal_zero]
  have hm_le : bernsteinGammaPrior α β p S_bad ≤ degreePriorMeasure p {k : ℕ | K < k} := by
    rw [bernsteinGammaPrior_def, Measure.map_apply measurable_bernsteinGammaFunc_uncurry
      ((measurableSet_specTruncSet τ₀ τ₁).inter (measurableSet_bvmSpecSieve hτ₀.le K).compl)]
    calc μProd ((fun q : Measure ℝ × ℕ ↦ bernsteinGammaFunc q.1 q.2) ⁻¹' S_bad)
        ≤ μProd (Set.univ ×ˢ ({0} ∪ {k : ℕ | K < k})) := measure_mono hpre_sub
      _ = degreePriorMeasure p ({0} ∪ {k : ℕ | K < k}) := by
          rw [Measure.prod_prod, measure_univ, one_mul]
      _ ≤ degreePriorMeasure p {0} + degreePriorMeasure p {k : ℕ | K < k} := measure_union_le _ _
      _ = degreePriorMeasure p {k : ℕ | K < k} := by rw [hzero_null, zero_add]
  have huntr_le := (ENNReal.toReal_mono (measure_ne_top _ _) hm_le).trans (htail K).2
  rw [truncBernsteinGammaPrior_def, measureReal_def,
    cond_apply (measurableSet_specTruncSet τ₀ τ₁), ENNReal.toReal_mul, ENNReal.toReal_inv,
    ← measureReal_def, ← measureReal_def]
  exact (mul_le_mul_of_nonneg_left huntr_le (inv_nonneg.mpr hpos_r.le)).trans_eq
    (by dsimp [C₁]; ring)

end SieveEntropyAndTail

end Papers.arxiv_2409_16207
