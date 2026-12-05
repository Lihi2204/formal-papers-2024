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

public import Papers.arxiv_2410_03218.SymmCoupling

/-!
# Verification of Assumptions 2–5 for the Symmetrizing $\epsilon$-Coupling

This module verifies that the symmetrized disturbance process $w_t^{(\epsilon)}$ constructed in
`Papers.arxiv_2410_03218.SymmCoupling` satisfies Assumptions 2, 3, 4, and 5 of Kim and Lavaei
(2025) with parameters $(2p, 2\sigma_w, \lambda / \sqrt{2})$ whenever $0 < p < 1/2$ and
$0 < \epsilon \le \sigma_w / \sqrt{d}$.

## Main declarations

* `Papers.arxiv_2410_03218.symmAttackVec_hasProbabilisticAttack`: Assumption 3 with attack
  probability $2p$.
* `Papers.arxiv_2410_03218.symmAttackVec_isNonDegenerateAttack`: Assumption 4 with excitation
  parameter $\lambda / \sqrt{2}$.
* `Papers.arxiv_2410_03218.symmAttackVec_hasBoundedCondPsi2`: Assumption 2 with sub-Gaussian
  norm bound $2\sigma_w$.
* `Papers.arxiv_2410_03218.symmAttackVec_isSignRestrictedAttack`: Assumption 5 (sign-balanced
  conditional distribution).
* `Papers.arxiv_2410_03218.symmAttackVec_assumptions`: bundled verification of Assumptions 2–5.

## Source correspondence

* Section V-C (`eqs. vtvt`, `ntfinal`, and surrounding analysis) in
  `ACC.tex` (arXiv:2410.03218v1).

## Formalization Notes

None.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter
open scoped ENNReal NNReal Matrix.Norms.L2Operator

namespace Papers.arxiv_2410_03218

section AssumptionTransfer

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] [StandardBorelSpace Ω] {d : ℕ}

/-- A nonnegative measurable function whose conditional integrals under `condExpKernel μ (ℱ t)`
are almost surely finite and bounded by `C` is `μ`-integrable. -/
private lemma integrable_of_condExpKernel_le
    {μ : Measure Ω} [IsProbabilityMeasure μ] {f : Ω → ℝ}
    (hf_m : Measurable f) (hf_nonneg : ∀ ω, 0 ≤ f ω) {C : ℝ}
    (ℱ : Filtration ℕ mΩ) (t : ℕ)
    (hbound : ∀ᵐ ω₀ ∂(μ.trim (ℱ.le t)),
      Integrable f (condExpKernel μ (ℱ t) ω₀) ∧ ∫ ω, f ω ∂(condExpKernel μ (ℱ t) ω₀) ≤ C) :
    Integrable f μ := by
  have hfin : HasFiniteIntegral f μ := by
    rw [HasFiniteIntegral]
    have h_enorm : (fun ω ↦ ‖f ω‖ₑ) = fun ω ↦ ENNReal.ofReal (f ω) := by
      ext ω
      rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (hf_nonneg ω)]
    rw [h_enorm]
    conv_lhs => rw [← condExpKernel_comp_trim (μ := μ) (ℱ.le t)]
    have hof : Measurable (fun ω ↦ ENNReal.ofReal (f ω)) := ENNReal.measurable_ofReal.comp hf_m
    rw [Measure.lintegral_bind (Kernel.aemeasurable _) hof.aemeasurable]
    have hpt : ∀ᵐ ω₀ ∂(μ.trim (ℱ.le t)),
        (∫⁻ ω, ENNReal.ofReal (f ω) ∂(condExpKernel μ (ℱ t) ω₀)) ≤ ENNReal.ofReal C := by
      filter_upwards [hbound] with ω₀ ⟨hint_ω₀, hle_ω₀⟩
      rw [← ofReal_integral_eq_lintegral_ofReal hint_ω₀ (ae_of_all _ hf_nonneg)]
      exact ENNReal.ofReal_le_ofReal hle_ω₀
    calc
      ∫⁻ ω₀, ∫⁻ ω, ENNReal.ofReal (f ω) ∂(condExpKernel μ (ℱ t) ω₀) ∂(μ.trim (ℱ.le t))
        ≤ ∫⁻ _, ENNReal.ofReal C ∂(μ.trim (ℱ.le t)) := lintegral_mono_ae hpt
      _ = ENNReal.ofReal C * (μ.trim (ℱ.le t)) Set.univ := lintegral_const _
      _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)
  exact ⟨hf_m.aestronglyMeasurable, hfin⟩

/-- **Assumption 3** (`null`) for the symmetrized coupling: `w_t^{(ε)}` has conditional attack
probability `2p` (`ℙ(w_t^{(ε)} = 0 | ℱ'_t) = 1 - 2p`). -/
theorem symmAttackVec_hasProbabilisticAttack [NeZero d]
    {x0 : Ω → EuclideanSpace ℝ (Fin d)} (hx0 : Measurable x0)
    {w : ℕ → Ω → EuclideanSpace ℝ (Fin d)} (hw : ∀ t, Measurable (w t))
    {p : ℝ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hp : HasProbabilisticAttack (canonicalFiltration hx0 hw) w p μ)
    (hp_half : p < 1 / 2) {ε : ℝ} (hε : 0 < ε) :
    HasProbabilisticAttack
      (canonicalFiltration (hx0.comp measurable_fst) (symmAttackVec_measurable hx0 hw p μ ε))
      (symmAttackVec hx0 hw p μ ε) (2 * p) (μ.prod uniformSeqMeasure) := by
  obtain ⟨hp0, hp1, hp_ae⟩ := hp
  refine ⟨by linarith, by linarith, fun t ↦ ?_⟩
  let μ' := μ.prod uniformSeqMeasure
  let ℱ := canonicalFiltration hx0 hw
  let ℱ' := canonicalFiltration (hx0.comp measurable_fst)
    (symmAttackVec_measurable hx0 hw p μ ε)
  let w' := symmAttackVec hx0 hw p μ ε
  let E' : Set (Ω × UniformSeqSpace) := {ωu | w' t ωu = 0}
  have hE'_m : MeasurableSet E' :=
    (measurableSet_singleton (0 : EuclideanSpace ℝ (Fin d))).preimage
      (symmAttackVec_measurable hx0 hw p μ ε t)
  let f₁ : Ω × UniformSeqSpace → ℝ := E'.indicator fun _ ↦ (1 : ℝ)
  let f₂ : Ω × UniformSeqSpace → ℝ := fun _ ↦ 1 - 2 * p
  have hf₁_m : Measurable f₁ := measurable_const.indicator hE'_m
  have hf₂_m : Measurable f₂ := measurable_const
  have hf₁_int : Integrable f₁ μ' := (integrable_const (1 : ℝ)).indicator hE'_m
  have hf₂_int : Integrable f₂ μ' := integrable_const (1 - 2 * p)
  have hq0 : 0 ≤ p / (1 - p) := div_nonneg hp0.le (by linarith)
  have hq1 : p / (1 - p) ≤ 1 := by
    rw [div_le_one (by linarith)]
    linarith
  have hd0 : 0 < d := Nat.pos_of_ne_zero (NeZero.ne d)
  let i₀ : Fin d := ⟨0, hd0⟩
  let E₀ : Set Ω := {ω | w t ω = 0}
  have hE₀_m : MeasurableSet E₀ :=
    (measurableSet_singleton (0 : EuclideanSpace ℝ (Fin d))).preimage (hw t)
  let c : ℝ := (1 - 2 * p) / (1 - p)
  let g₀ : Ω → ℝ := fun ω ↦ c * (E₀.indicator (fun _ ↦ (1 : ℝ)) ω)
  have hg₀_int : Integrable g₀ μ := ((integrable_const (1 : ℝ)).indicator hE₀_m).const_mul c
  have hinner : ∀ ω : Ω,
      (∫ v : StepUniformSpace,
        (if w' t (ω, fun _ ↦ v) = 0 then (1 : ℝ) else 0) ∂stepUniformMeasure) = g₀ ω := by
    intro ω
    by_cases hw0 : w t ω = 0
    · have heq_set : {v : StepUniformSpace | w' t (ω, fun _ ↦ v) = 0} =
          {v : StepUniformSpace | p / (1 - p) < v 0} := by
        ext v
        simp only [Set.mem_ofPred_eq]
        dsimp only [w']
        rw [symmAttackVec_of_eq_zero hx0 hw p μ ε t (ωu := (ω, fun _ ↦ v)) hw0]
        split_ifs with hv0
        · constructor
          · intro hvec
            have hi := congr_arg (fun z : EuclideanSpace ℝ (Fin d) ↦ z i₀) hvec
            simp only [PiLp.zero_apply] at hi
            split_ifs at hi <;> linarith
          · intro hgt
            linarith
        · constructor
          · intro _; exact lt_of_not_ge hv0
          · intro _; rfl
      have hm_set : MeasurableSet {v : StepUniformSpace | p / (1 - p) < v 0} :=
        measurableSet_Ioi.preimage (measurable_pi_apply 0)
      have hconv : (fun v : StepUniformSpace ↦
          if w' t (ω, fun _ ↦ v) = 0 then (1 : ℝ) else 0) =
          {v : StepUniformSpace | p / (1 - p) < v 0}.indicator fun _ ↦ (1 : ℝ) := by
        ext v
        by_cases hv : v ∈ {v : StepUniformSpace | p / (1 - p) < v 0}
        · have hv' : w' t (ω, fun _ ↦ v) = 0 := by
            rw [← heq_set] at hv; exact hv
          simp [hv, hv']
        · have hv' : w' t (ω, fun _ ↦ v) ≠ 0 := by
            rw [← heq_set] at hv; exact hv
          simp [hv, hv']
      rw [hconv, integral_indicator hm_set, setIntegral_const, Measure.real, smul_eq_mul, mul_one,
        ← Measure.real, stepUniformMeasure_coord_real_Ioi 0 hq0 hq1]
      have hprob : 1 - p / (1 - p) = c := by
        dsimp [c]
        field_simp [show 1 - p ≠ 0 by linarith]
        ring
      have hmemE : ω ∈ E₀ := hw0
      simp [g₀, hmemE, hprob]
    · have hzero_fn : (fun v : StepUniformSpace ↦
          if w' t (ω, fun _ ↦ v) = 0 then (1 : ℝ) else 0) = 0 := by
        ext v
        have hw'_eq : w' t (ω, fun _ ↦ v) = w t ω :=
          symmAttackVec_of_ne_zero hx0 hw p μ ε t (ωu := (ω, fun _ ↦ v)) hw0
        simp [hw'_eq, hw0]
      have hnotE : ω ∉ E₀ := hw0
      simp [hzero_fn, g₀, hnotE]
  have hce_g₀ : μ[g₀ | ℱ t] =ᵐ[μ] μ[fun _ ↦ 1 - 2 * p | ℱ t] := by
    have h1 : μ[g₀ | ℱ t] =ᵐ[μ] c • μ[E₀.indicator (fun _ ↦ (1 : ℝ)) | ℱ t] :=
      condExp_smul c (E₀.indicator (fun _ ↦ (1 : ℝ))) (ℱ t)
    have h2 := condExp_indicator_ae_eq_real hx0 hw μ t hE₀_m
    have h3 : μ[fun _ : Ω ↦ 1 - 2 * p | ℱ t] = fun _ ↦ 1 - 2 * p :=
      condExp_const (ℱ.le t) (1 - 2 * p)
    rw [h3]
    filter_upwards [h1, h2, ae_of_ae_trim (ℱ.le t) (hp_ae t)] with ω₀ ha hb hc
    rw [ha, Pi.smul_apply, smul_eq_mul, hb, hc]
    dsimp [c]
    field_simp [show 1 - p ≠ 0 by linarith]
  have hset_eq : ∀ A, MeasurableSet[(augFiltration hx0 hw) t] A →
      ∫ ωu in A, f₁ ωu ∂μ' = ∫ ωu in A, f₂ ωu ∂μ' := by
    intro A hA
    have hΨ_eq : (fun ωu : Ω × UniformSeqSpace ↦
        if w' t (ωu.1, fun _ ↦ ωu.2 t) = 0 then (1 : ℝ) else 0) = f₁ := by
      ext ⟨ω, u⟩
      have hw'_slice : w' t (ω, fun _ ↦ u t) = w' t (ω, u) := rfl
      rw [hw'_slice]
      by_cases hz : (ω, u) ∈ E'
      · have hv : w' t (ω, u) = 0 := hz
        simp [f₁, hz, hv]
      · have hv : w' t (ω, u) ≠ 0 := hz
        simp [f₁, hz, hv]
    have hint_inner := setIntegral_augFiltration_eq_inner hx0 hw μ t
      (Ψ := fun ω v ↦ if w' t (ω, fun _ ↦ v) = 0 then (1 : ℝ) else 0)
      (by rwa [hΨ_eq]) hA
    rw [hΨ_eq] at hint_inner
    rw [hint_inner]
    simp_rw [hinner]
    exact setIntegral_augFiltration_fst_eq hx0 hw μ t hg₀_int (integrable_const _) hce_g₀ hA
  have hle₁ := condExpKernel_integral_le_of_augFiltration hx0 hw p μ ε t hf₁_m hf₂_m hf₁_int hf₂_int
    (fun A hA ↦ (hset_eq A hA).le)
  have hle₂ := condExpKernel_integral_le_of_augFiltration hx0 hw p μ ε t hf₂_m hf₁_m hf₂_int hf₁_int
    (fun A hA ↦ (hset_eq A hA).symm.le)
  filter_upwards [hle₁, hle₂] with ω₀ h1 h2
  have h_eq := le_antisymm h1 h2
  rw [integral_indicator hE'_m, setIntegral_const, Measure.real, smul_eq_mul, mul_one,
    integral_const, probReal_univ, one_smul] at h_eq
  exact h_eq

/-- Helper: under `HasBoundedCondPsi2`, `ω ↦ ⟪y, w_t(ω)⟫^2` is `μ`-integrable. -/
private lemma integrable_inner_sq_of_hasBoundedCondPsi2
    {x0 : Ω → EuclideanSpace ℝ (Fin d)} (hx0 : Measurable x0)
    {w : ℕ → Ω → EuclideanSpace ℝ (Fin d)} (hw : ∀ t, Measurable (w t))
    {σ_w : ℝ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hpsi2 : HasBoundedCondPsi2 (canonicalFiltration hx0 hw) x0 w σ_w μ)
    (t : ℕ) (y : EuclideanSpace ℝ (Fin d)) :
    Integrable (fun ω ↦ (inner ℝ y (w t ω)) ^ 2) μ := by
  let ℱ := canonicalFiltration hx0 hw
  have hsq_meas : Measurable (fun ω ↦ (inner ℝ y (w t ω)) ^ 2) :=
    ((continuous_const.inner continuous_id).measurable.comp (hw t)).pow_const 2
  have hbound_k : ∀ᵐ ω₀ ∂(μ.trim (ℱ.le t)),
      Integrable (fun ω ↦ (inner ℝ y (w t ω)) ^ 2) (condExpKernel μ (ℱ t) ω₀) ∧
      ∫ ω, (inner ℝ y (w t ω)) ^ 2 ∂(condExpKernel μ (ℱ t) ω₀) ≤
        18 * (σ_w * ‖y‖) ^ 2 := by
    filter_upwards [hpsi2.2.2.2 t] with ω₀ ⟨hsub_w, hnorm_w⟩
    have hsub_y : IsSubgaussian (fun ω ↦ inner ℝ (w t ω) y) (condExpKernel μ (ℱ t) ω₀) :=
      hsub_w y
    have hnorm_y : psi2Norm (fun ω ↦ inner ℝ (w t ω) y) (condExpKernel μ (ℱ t) ω₀) ≤
        ‖y‖ * σ_w :=
      (psi2Norm_inner_le_norm_mul_vecPsi2Norm hsub_w y).trans
        (mul_le_mul_of_nonneg_left hnorm_w (norm_nonneg y))
    have hmom := integral_abs_pow_le hsub_y (p := 2) (by decide)
    have hsq_eq : (fun ω ↦ (inner ℝ y (w t ω)) ^ 2) =
        fun ω ↦ |inner ℝ (w t ω) y| ^ 2 := by
      ext ω
      rw [sq_abs, real_inner_comm]
    rw [hsq_eq]
    refine ⟨hmom.1, ?_⟩
    calc
      ∫ ω, |inner ℝ (w t ω) y| ^ 2 ∂(condExpKernel μ (ℱ t) ω₀)
        ≤ (3 * Real.sqrt 2 * psi2Norm (fun ω ↦ inner ℝ (w t ω) y)
            (condExpKernel μ (ℱ t) ω₀)) ^ 2 := hmom.2
      _ ≤ (3 * Real.sqrt 2 * (‖y‖ * σ_w)) ^ 2 := by
          gcongr
          exact mul_nonneg (by positivity) (psi2Norm_nonneg _ _)
      _ = 18 * (σ_w * ‖y‖) ^ 2 := by
          have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
          calc
            (3 * Real.sqrt 2 * (‖y‖ * σ_w)) ^ 2
              = 9 * (Real.sqrt 2 ^ 2) * (σ_w * ‖y‖) ^ 2 := by ring
            _ = 18 * (σ_w * ‖y‖) ^ 2 := by rw [h2]; ring
  exact integrable_of_condExpKernel_le hsq_meas (fun _ ↦ sq_nonneg _) ℱ t hbound_k

/-- **Assumption 4** (`nondg`) for the symmetrized coupling: `w_t^{(ε)}` satisfies the
non-degeneracy bound with parameter `λ / √2` under attack probability `2p`. -/
theorem symmAttackVec_isNonDegenerateAttack
    {x0 : Ω → EuclideanSpace ℝ (Fin d)} (hx0 : Measurable x0)
    {w : ℕ → Ω → EuclideanSpace ℝ (Fin d)} (hw : ∀ t, Measurable (w t))
    {p σ_w lam : ℝ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hpsi2 : HasBoundedCondPsi2 (canonicalFiltration hx0 hw) x0 w σ_w μ)
    (hnd : IsNonDegenerateAttack (canonicalFiltration hx0 hw) w p lam μ)
    {ε : ℝ} (hε : 0 < ε) :
    IsNonDegenerateAttack
      (canonicalFiltration (hx0.comp measurable_fst) (symmAttackVec_measurable hx0 hw p μ ε))
      (symmAttackVec hx0 hw p μ ε) (2 * p) (lam / Real.sqrt 2) (μ.prod uniformSeqMeasure) := by
  obtain ⟨hlam0, hnd_ae⟩ := hnd
  refine ⟨div_pos hlam0 (Real.sqrt_pos.mpr zero_lt_two), fun t x y ↦ ?_⟩
  let μ' := μ.prod uniformSeqMeasure
  let ℱ := canonicalFiltration hx0 hw
  let w' := symmAttackVec hx0 hw p μ ε
  let E₀ : Set Ω := {ω | w t ω ≠ 0}
  let E' : Set (Ω × UniformSeqSpace) := {ωu | w' t ωu ≠ 0}
  have hE₀_m : MeasurableSet E₀ :=
    (measurableSet_singleton (0 : EuclideanSpace ℝ (Fin d))).compl.preimage (hw t)
  have hE'_m : MeasurableSet E' :=
    (measurableSet_singleton (0 : EuclideanSpace ℝ (Fin d))).compl.preimage
      (symmAttackVec_measurable hx0 hw p μ ε t)
  let g₀ : Ω → ℝ := E₀.indicator fun ω ↦ (inner ℝ y (x + w t ω)) ^ 2
  let f₁ : Ω × UniformSeqSpace → ℝ := fun _ ↦ p * lam ^ 2 * ‖y‖ ^ 2
  let f₂ : Ω × UniformSeqSpace → ℝ := E'.indicator fun ωu ↦ (inner ℝ y (x + w' t ωu)) ^ 2
  have hg₀_m : Measurable g₀ :=
    (((continuous_const.inner (continuous_const.add continuous_id)).measurable.comp
      (hw t)).pow_const 2).indicator hE₀_m
  have hf₁_m : Measurable f₁ := measurable_const
  have hf₂_m : Measurable f₂ :=
    (((continuous_const.inner (continuous_const.add continuous_id)).measurable.comp
      (symmAttackVec_measurable hx0 hw p μ ε t)).pow_const 2).indicator hE'_m
  have hwt_sq_int : Integrable (fun ω ↦ (inner ℝ y (w t ω)) ^ 2) μ :=
    integrable_inner_sq_of_hasBoundedCondPsi2 hx0 hw hpsi2 t y
  have hg₀_int : Integrable g₀ μ := by
    have hdom : Integrable (fun ω ↦ 2 * (inner ℝ y x) ^ 2 + 2 * (inner ℝ y (w t ω)) ^ 2) μ :=
      (integrable_const _).add (hwt_sq_int.const_mul 2)
    refine hdom.mono' hg₀_m.aestronglyMeasurable (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (Set.indicator_nonneg (fun _ _ ↦ sq_nonneg _) ω)]
    have hg₀_le : g₀ ω ≤ (inner ℝ y (x + w t ω)) ^ 2 := by
      by_cases h : ω ∈ E₀ <;> simp [g₀, h, sq_nonneg]
    refine hg₀_le.trans ?_
    rw [inner_add_right]
    nlinarith [sq_nonneg (inner ℝ y x - inner ℝ y (w t ω))]
  have hf₁_int : Integrable f₁ μ' := integrable_const _
  have hf₂_int : Integrable f₂ μ' := by
    have hmap_fst : μ'.map (Prod.fst : Ω × UniformSeqSpace → Ω) = μ := by
      simp [μ', Measure.map_fst_prod]
    have hwt_sq_prod :
        Integrable (fun ωu : Ω × UniformSeqSpace ↦ (inner ℝ y (w t ωu.1)) ^ 2) μ' :=
      (hmap_fst ▸ hwt_sq_int).comp_measurable
        (measurable_fst : Measurable (Prod.fst : Ω × UniformSeqSpace → Ω))
    have hdom : Integrable (fun ωu : Ω × UniformSeqSpace ↦
        2 * (inner ℝ y x) ^ 2 + 4 * (inner ℝ y (w t ωu.1)) ^ 2 +
          4 * (‖y‖ * (Real.sqrt (d : ℝ) * ε)) ^ 2) μ' :=
      ((integrable_const _).add (hwt_sq_prod.const_mul 4)).add (integrable_const _)
    refine hdom.mono' hf₂_m.aestronglyMeasurable (ae_of_all _ fun ωu ↦ ?_)
    rw [Real.norm_of_nonneg (Set.indicator_nonneg (fun _ _ ↦ sq_nonneg _) ωu)]
    have hf₂_le : f₂ ωu ≤ (inner ℝ y (x + w' t ωu)) ^ 2 := by
      by_cases h : ωu ∈ E' <;> simp [f₂, h, sq_nonneg]
    refine hf₂_le.trans ?_
    have hsplit : inner ℝ y (x + w' t ωu) =
        inner ℝ y x + inner ℝ y (w t ωu.1) + inner ℝ y (w' t ωu - w t ωu.1) := by
      rw [inner_add_right, inner_sub_right]
      ring
    have hdiff_bound : |inner ℝ y (w' t ωu - w t ωu.1)| ≤ ‖y‖ * (Real.sqrt (d : ℝ) * ε) :=
      (abs_real_inner_le_norm y (w' t ωu - w t ωu.1)).trans
        (mul_le_mul_of_nonneg_left (norm_symmAttackVec_sub_le hx0 hw p μ hε t ωu) (norm_nonneg y))
    have hsq_diff : (inner ℝ y (w' t ωu - w t ωu.1)) ^ 2 ≤
        (‖y‖ * (Real.sqrt (d : ℝ) * ε)) ^ 2 := by
      rw [← sq_abs]
      exact sq_le_sq.mpr (by
        rw [abs_abs, abs_of_nonneg (mul_nonneg (norm_nonneg y) (by positivity))]
        exact hdiff_bound)
    rw [hsplit]
    nlinarith [sq_nonneg (inner ℝ y x - (inner ℝ y (w t ωu.1) + inner ℝ y (w' t ωu - w t ωu.1))),
      sq_nonneg (inner ℝ y (w t ωu.1) - inner ℝ y (w' t ωu - w t ωu.1))]
  have hce_g₀ : μ[fun _ ↦ p * lam ^ 2 * ‖y‖ ^ 2 | ℱ t] ≤ᵐ[μ] μ[g₀ | ℱ t] := by
    rw [condExp_const (ℱ.le t)]
    have hk := condExp_ae_eq_integral_condExpKernel (ℱ.le t) hg₀_int
    have hae_nd := ae_of_ae_trim (ℱ.le t) (hnd_ae t x y)
    filter_upwards [hk, hae_nd] with ω₀ h1 h2
    rw [h1, integral_indicator hE₀_m]
    exact h2
  have hle_set : ∀ A, MeasurableSet[(augFiltration hx0 hw) t] A →
      ∫ ωu in A, f₁ ωu ∂μ' ≤ ∫ ωu in A, f₂ ωu ∂μ' := by
    intro A hA
    by_cases hp0 : p ≤ 0
    · have hf₁_nonpos : ∫ ωu in A, f₁ ωu ∂μ' ≤ 0 :=
        integral_nonpos_of_ae (ae_of_all _ fun _ ↦
          mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg hp0 (sq_nonneg _))
            (sq_nonneg _))
      have hf₂_nonneg : 0 ≤ ∫ ωu in A, f₂ ωu ∂μ' :=
        integral_nonneg_of_ae (ae_of_all _ fun ωu ↦ Set.indicator_nonneg (fun _ _ ↦ sq_nonneg _) ωu)
      exact hf₁_nonpos.trans hf₂_nonneg
    · calc
        ∫ ωu in A, f₁ ωu ∂μ' ≤ ∫ ωu in A, g₀ ωu.1 ∂μ' :=
          setIntegral_augFiltration_fst_le hx0 hw μ t (integrable_const _) hg₀_int hce_g₀ hA
        _ ≤ ∫ ωu in A, f₂ ωu ∂μ' := by
          refine integral_mono_of_nonneg
            (ae_of_all _ fun ωu ↦ Set.indicator_nonneg (fun _ _ ↦ sq_nonneg _) ωu.1)
            hf₂_int.integrableOn (ae_of_all _ fun ωu ↦ ?_)
          by_cases hw0 : w t ωu.1 = 0
          · have hnot : ωu.1 ∉ E₀ := by simp [E₀, hw0]
            simp only [g₀, Set.indicator_of_notMem hnot]
            exact Set.indicator_nonneg (fun _ _ ↦ sq_nonneg _) ωu
          · have hmem0 : ωu.1 ∈ E₀ := hw0
            have hw'_eq : w' t ωu = w t ωu.1 := symmAttackVec_of_ne_zero hx0 hw p μ ε t hw0
            have hmem' : ωu ∈ E' := by
              simp only [E', Set.mem_ofPred_eq, hw'_eq]
              exact hw0
            simp [g₀, f₂, hmem0, hmem', hw'_eq]
  have hkern :=
    condExpKernel_integral_le_of_augFiltration hx0 hw p μ ε t hf₁_m hf₂_m hf₁_int hf₂_int hle_set
  have hparam : (2 * p) * (lam / Real.sqrt 2) ^ 2 * ‖y‖ ^ 2 = p * lam ^ 2 * ‖y‖ ^ 2 := by
    rw [div_pow, Real.sq_sqrt zero_le_two]
    ring
  filter_upwards [hkern] with ω₀ hω₀
  rw [integral_const, probReal_univ, one_smul, integral_indicator hE'_m] at hω₀
  rw [hparam]
  exact hω₀

/-- Helper for **Assumption 2**: the base-space dominating function
`g₀(ω) = if w_t(ω) ≠ 0 then 16/25 + (9/25) exp((⟪w_t(ω), y⟫ / (6σ_w/5))^2) else 4/3`
is `μ`-integrable and satisfies `μ[g₀ | ℱ_t] ≤ 2` almost surely. -/
private lemma symmAttackVec_dom_integrable_and_condExp_le
    {x0 : Ω → EuclideanSpace ℝ (Fin d)} (hx0 : Measurable x0)
    {w : ℕ → Ω → EuclideanSpace ℝ (Fin d)} (hw : ∀ t, Measurable (w t))
    {p σ_w : ℝ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hpsi2 : HasBoundedCondPsi2 (canonicalFiltration hx0 hw) x0 w σ_w μ)
    (hp : HasProbabilisticAttack (canonicalFiltration hx0 hw) w p μ)
    (t : ℕ) (y : EuclideanSpace ℝ (Fin d)) (hy : ‖y‖ ≤ 1) :
    let g₀ : Ω → ℝ := fun ω ↦
      if w t ω ≠ 0 then
        16 / 25 + 9 / 25 * Real.exp ((inner ℝ (w t ω) y / (6 / 5 * σ_w)) ^ 2)
      else 4 / 3
    Integrable g₀ μ ∧
      μ[g₀ | (canonicalFiltration hx0 hw) t] ≤ᵐ[μ]
        μ[fun _ : Ω ↦ (2 : ℝ) | (canonicalFiltration hx0 hw) t] := by
  intro g₀
  have hσ0 : 0 < σ_w := hpsi2.1
  let ℱ := canonicalFiltration hx0 hw
  let E₀ : Set Ω := {ω | w t ω ≠ 0}
  have hE₀_m : MeasurableSet E₀ :=
    (measurableSet_singleton (0 : EuclideanSpace ℝ (Fin d))).compl.preimage (hw t)
  let c₁ : ℝ := 6 / 5 * σ_w
  have hc₁_pos : 0 < c₁ := by positivity
  have hg₀_m : Measurable g₀ := by
    refine Measurable.ite hE₀_m ?_ measurable_const
    exact measurable_const.add (measurable_const.mul (Real.continuous_exp.measurable.comp
      ((((continuous_id.inner (continuous_const (y := y))).measurable.comp
        (hw t)).div_const c₁).pow_const 2)))
  have hb_k : ∀ᵐ ω₀ ∂(μ.trim (ℱ.le t)),
      Integrable g₀ (condExpKernel μ (ℱ t) ω₀) ∧
      ∫ ω, g₀ ω ∂(condExpKernel μ (ℱ t) ω₀) ≤ 2 := by
    filter_upwards [hpsi2.2.2.2 t, hp.2.2 t] with ω₀ ⟨hsub_w, hnorm_w⟩ hp0_k
    have hc₁_mem : c₁ ∈ SubgaussianSet (fun ω ↦ inner ℝ (w t ω) y)
        (condExpKernel μ (ℱ t) ω₀) := by
      refine mem_subgaussianSet_of_gt (hsub_w y) ?_
      have hle := (psi2Norm_inner_le_vecPsi2Norm hsub_w hy).trans hnorm_w
      dsimp [c₁]
      linarith
    obtain ⟨_, _, hexp_int, hexp_le⟩ := hc₁_mem
    let f_a : Ω → ℝ := E₀.indicator fun _ ↦ (16 / 25 : ℝ)
    let f_b : Ω → ℝ := E₀.indicator fun ω ↦ 9 / 25 * Real.exp ((inner ℝ (w t ω) y / c₁) ^ 2)
    let f_c : Ω → ℝ := E₀ᶜ.indicator fun _ ↦ (4 / 3 : ℝ)
    have hsplit : g₀ = fun ω ↦ f_a ω + (f_b ω + f_c ω) := by
      ext ω
      by_cases h : w t ω ≠ 0
      · have hm : ω ∈ E₀ := h
        have hnm : ω ∉ E₀ᶜ := by simp [hm]
        simp [g₀, f_a, f_b, f_c, c₁, h, hm, hnm]
      · have hnm : ω ∉ E₀ := h
        have hm : ω ∈ E₀ᶜ := h
        simp [g₀, f_a, f_b, f_c, c₁, h, hm, hnm]
    have h1_int : Integrable f_a (condExpKernel μ (ℱ t) ω₀) :=
      (integrable_const _).indicator hE₀_m
    have h2_int : Integrable f_b (condExpKernel μ (ℱ t) ω₀) :=
      (hexp_int.const_mul _).indicator hE₀_m
    have h3_int : Integrable f_c (condExpKernel μ (ℱ t) ω₀) :=
      (integrable_const _).indicator hE₀_m.compl
    have h23_int : Integrable (fun ω ↦ f_b ω + f_c ω) (condExpKernel μ (ℱ t) ω₀) :=
      h2_int.add h3_int
    refine ⟨hsplit ▸ h1_int.add h23_int, ?_⟩
    have hint_eq : ∫ ω, g₀ ω ∂(condExpKernel μ (ℱ t) ω₀) =
        (∫ ω, f_a ω ∂(condExpKernel μ (ℱ t) ω₀)) +
        ((∫ ω, f_b ω ∂(condExpKernel μ (ℱ t) ω₀)) +
         (∫ ω, f_c ω ∂(condExpKernel μ (ℱ t) ω₀))) := by
      rw [hsplit, integral_add h1_int h23_int, integral_add h2_int h3_int]
    rw [hint_eq]
    dsimp only [f_a, f_b, f_c]
    rw [integral_indicator hE₀_m, setIntegral_const, Measure.real, smul_eq_mul,
      integral_indicator hE₀_m,
      integral_indicator hE₀_m.compl, setIntegral_const, Measure.real, smul_eq_mul]
    have hE₀c_eq : E₀ᶜ = {ω | w t ω = 0} := by ext ω; simp [E₀]
    have hp_comp : ((condExpKernel μ (ℱ t) ω₀) E₀).toReal = p := by
      have hunion := measureReal_add_measureReal_compl
        (μ := condExpKernel μ (ℱ t) ω₀) hE₀_m
      rw [probReal_univ, hE₀c_eq, hp0_k] at hunion
      dsimp [Measure.real] at hunion
      linarith
    have hpc_eq : ((condExpKernel μ (ℱ t) ω₀) E₀ᶜ).toReal = 1 - p := by
      rw [hE₀c_eq]; exact hp0_k
    have hmid_le : ∫ ω in E₀, 9 / 25 * Real.exp ((inner ℝ (w t ω) y / c₁) ^ 2)
        ∂(condExpKernel μ (ℱ t) ω₀) ≤ 9 / 25 * (1 + p) := by
      rw [integral_const_mul]
      refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
      have hadd_set := integral_add_compl hE₀_m hexp_int
      have hcompl_int : ∫ ω in E₀ᶜ, Real.exp ((inner ℝ (w t ω) y / c₁) ^ 2)
          ∂(condExpKernel μ (ℱ t) ω₀) = 1 - p := by
        have hcongr : Set.EqOn
            (fun ω ↦ Real.exp ((inner ℝ (w t ω) y / c₁) ^ 2)) (fun _ ↦ 1) E₀ᶜ := by
          intro ω hω
          have hwz : w t ω = 0 := by simpa [E₀] using hω
          simp [hwz]
        rw [setIntegral_congr_fun hE₀_m.compl hcongr, setIntegral_const, Measure.real,
          smul_eq_mul, mul_one, hpc_eq]
      linarith
    rw [hp_comp, hpc_eq]
    have hp_pos : 0 < p := hp.1
    linarith
  have hg₀_nonneg : ∀ ω, 0 ≤ g₀ ω := by
    intro ω
    by_cases h : w t ω ≠ 0
    · simp only [g₀, h, ne_eq, not_false_eq_true, ↓reduceIte]; positivity
    · simp only [g₀, h, ne_eq, ↓reduceIte]; positivity
  have hg₀_int : Integrable g₀ μ :=
    integrable_of_condExpKernel_le hg₀_m hg₀_nonneg ℱ t hb_k
  refine ⟨hg₀_int, ?_⟩
  rw [condExp_const (ℱ.le t)]
  have hk := condExp_ae_eq_integral_condExpKernel (ℱ.le t) hg₀_int
  filter_upwards [hk, ae_of_ae_trim (ℱ.le t) hb_k] with ω₀ h1 ⟨_, h2⟩
  rw [h1]; exact h2

/-- Helper for **Assumption 2**: for any fixed direction `y` with `‖y‖ ≤ 1`, the conditional Orlicz
moment `𝔼[exp((⟪w_t^{(ε)}, y⟫ / (2σ_w))^2) | ℱ'_t]` is at most `2` almost surely, and the
integrand is `condExpKernel`-integrable almost surely. -/
private lemma symmAttackVec_fixed_dir_exp_le_two
    {x0 : Ω → EuclideanSpace ℝ (Fin d)} (hx0 : Measurable x0)
    {w : ℕ → Ω → EuclideanSpace ℝ (Fin d)} (hw : ∀ t, Measurable (w t))
    {p σ_w : ℝ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hpsi2 : HasBoundedCondPsi2 (canonicalFiltration hx0 hw) x0 w σ_w μ)
    (hp : HasProbabilisticAttack (canonicalFiltration hx0 hw) w p μ)
    {ε : ℝ} (hε0 : 0 < ε) (hε_ub : Real.sqrt (d : ℝ) * ε ≤ σ_w)
    (t : ℕ) (y : EuclideanSpace ℝ (Fin d)) (hy : ‖y‖ ≤ 1) :
    ∀ᵐ ω₀ ∂((μ.prod uniformSeqMeasure).trim
        ((canonicalFiltration (hx0.comp measurable_fst)
          (symmAttackVec_measurable hx0 hw p μ ε)).le t)),
      Integrable (fun ωu ↦ Real.exp ((inner ℝ (symmAttackVec hx0 hw p μ ε t ωu) y / (2 * σ_w)) ^ 2))
        (condExpKernel (μ.prod uniformSeqMeasure)
          ((canonicalFiltration (hx0.comp measurable_fst)
            (symmAttackVec_measurable hx0 hw p μ ε)) t) ω₀) ∧
      ∫ ωu, Real.exp ((inner ℝ (symmAttackVec hx0 hw p μ ε t ωu) y / (2 * σ_w)) ^ 2)
        ∂(condExpKernel (μ.prod uniformSeqMeasure)
          ((canonicalFiltration (hx0.comp measurable_fst)
            (symmAttackVec_measurable hx0 hw p μ ε)) t) ω₀) ≤ 2 := by
  have hσ0 : 0 < σ_w := hpsi2.1
  let μ' := μ.prod uniformSeqMeasure
  let ℱ' := canonicalFiltration (hx0.comp measurable_fst)
    (symmAttackVec_measurable hx0 hw p μ ε)
  let w' := symmAttackVec hx0 hw p μ ε
  let f₁ : Ω × UniformSeqSpace → ℝ := fun ωu ↦
    Real.exp ((inner ℝ (w' t ωu) y / (2 * σ_w)) ^ 2)
  let f₂ : Ω × UniformSeqSpace → ℝ := fun _ ↦ 2
  have hf₁_m : Measurable f₁ :=
    Real.continuous_exp.measurable.comp
      ((((continuous_id.inner (continuous_const (y := y))).measurable.comp
        (symmAttackVec_measurable hx0 hw p μ ε t)).div_const (2 * σ_w)).pow_const 2)
  have hf₂_m : Measurable f₂ := measurable_const
  let c₁ : ℝ := 6 / 5 * σ_w
  have hc₁_pos : 0 < c₁ := by positivity
  have h_exp_quarter : Real.exp (1 / 4 : ℝ) ≤ 4 / 3 := by
    have h1 := Real.add_one_le_exp (-1 / 4 : ℝ)
    have h2 : Real.exp (-1 / 4 : ℝ) = (Real.exp (1 / 4 : ℝ))⁻¹ := by
      rw [← Real.exp_neg]; ring_nf
    rw [h2] at h1
    have hpos := Real.exp_pos (1 / 4 : ℝ)
    rw [le_inv_comm₀ (by norm_num) hpos] at h1
    linarith
  let g₀ : Ω → ℝ := fun ω ↦
    if w t ω ≠ 0 then
      16 / 25 + 9 / 25 * Real.exp ((inner ℝ (w t ω) y / c₁) ^ 2)
    else 4 / 3
  have hdom_pt : ∀ ωu : Ω × UniformSeqSpace, 0 ≤ f₁ ωu ∧ f₁ ωu ≤ g₀ ωu.1 := by
    intro ωu
    refine ⟨Real.exp_nonneg _, ?_⟩
    by_cases hw0 : w t ωu.1 = 0
    · simp only [g₀, hw0, ne_eq, not_true_eq_false, ↓reduceIte]
      have hnorm_w' : ‖w' t ωu‖ ≤ σ_w := by
        have hsub := norm_symmAttackVec_sub_le hx0 hw p μ hε0 t ωu
        rw [hw0, sub_zero] at hsub
        exact hsub.trans hε_ub
      have hinner_abs : |inner ℝ (w' t ωu) y| ≤ σ_w :=
        (abs_real_inner_le_norm (w' t ωu) y).trans
          ((mul_le_mul hnorm_w' hy (norm_nonneg y) hσ0.le).trans (by simp))
      have hsq : (inner ℝ (w' t ωu) y / (2 * σ_w)) ^ 2 ≤ 1 / 4 := by
        rw [div_pow, div_le_div_iff₀ (by positivity) (by norm_num)]
        have habs_sq : (inner ℝ (w' t ωu) y) ^ 2 ≤ σ_w ^ 2 := by
          rw [← sq_abs]
          exact sq_le_sq.mpr (by rw [abs_abs, abs_of_pos hσ0]; exact hinner_abs)
        nlinarith
      exact (Real.exp_le_exp.mpr hsq).trans h_exp_quarter
    · dsimp only [f₁, g₀, w']
      rw [symmAttackVec_of_ne_zero hx0 hw p μ ε t hw0]
      simp only [hw0, ne_eq, not_false_eq_true, ↓reduceIte]
      set u : ℝ := (inner ℝ (w t ωu.1) y / c₁) ^ 2
      have hexp_eq : Real.exp ((inner ℝ (w t ωu.1) y / (2 * σ_w)) ^ 2) =
          Real.exp (u * (9 / 25 : ℝ)) := by
        congr 1
        dsimp [u, c₁]
        field_simp [hσ0.ne']
        ring
      rw [hexp_eq, Real.exp_mul]
      have hyoung := Real.geom_mean_le_arith_mean2_weighted (by norm_num : (0 : ℝ) ≤ 16 / 25)
        (by norm_num : (0 : ℝ) ≤ 9 / 25) zero_le_one (Real.exp_nonneg u)
        (by norm_num : (16 / 25 : ℝ) + 9 / 25 = 1)
      rw [Real.one_rpow, one_mul, mul_one] at hyoung
      linarith
  obtain ⟨hg₀_int, hce_g₀⟩ := symmAttackVec_dom_integrable_and_condExp_le hx0 hw hpsi2 hp t y hy
  have hf₁_int : Integrable f₁ μ' := by
    have hmap_fst : μ'.map (Prod.fst : Ω × UniformSeqSpace → Ω) = μ := by
      simp [μ', Measure.map_fst_prod]
    have hg₀_prod : Integrable (fun ωu : Ω × UniformSeqSpace ↦ g₀ ωu.1) μ' :=
      (hmap_fst ▸ hg₀_int).comp_measurable
        (measurable_fst : Measurable (Prod.fst : Ω × UniformSeqSpace → Ω))
    refine hg₀_prod.mono' hf₁_m.aestronglyMeasurable (ae_of_all _ fun ωu ↦ ?_)
    rw [Real.norm_of_nonneg (hdom_pt ωu).1]
    exact (hdom_pt ωu).2
  have hf₂_int : Integrable f₂ μ' := integrable_const 2
  have hle_set : ∀ A, MeasurableSet[(augFiltration hx0 hw) t] A →
      ∫ ωu in A, f₁ ωu ∂μ' ≤ ∫ ωu in A, f₂ ωu ∂μ' := by
    intro A hA
    have hmap_fst : μ'.map (Prod.fst : Ω × UniformSeqSpace → Ω) = μ := by
      simp [μ', Measure.map_fst_prod]
    have hg₀_prod : Integrable (fun ωu : Ω × UniformSeqSpace ↦ g₀ ωu.1) μ' :=
      (hmap_fst ▸ hg₀_int).comp_measurable
        (measurable_fst : Measurable (Prod.fst : Ω × UniformSeqSpace → Ω))
    calc
      ∫ ωu in A, f₁ ωu ∂μ' ≤ ∫ ωu in A, g₀ ωu.1 ∂μ' :=
        integral_mono_of_nonneg (ae_of_all _ fun ωu ↦ (hdom_pt ωu).1) hg₀_prod.integrableOn
          (ae_of_all _ fun ωu ↦ (hdom_pt ωu).2)
      _ ≤ ∫ ωu in A, f₂ ωu ∂μ' :=
        setIntegral_augFiltration_fst_le hx0 hw μ t hg₀_int (integrable_const 2) hce_g₀ hA
  have hkern :=
    condExpKernel_integral_le_of_augFiltration hx0 hw p μ ε t hf₁_m hf₂_m hf₁_int hf₂_int hle_set
  have hk_int : ∀ᵐ ω₀ ∂(μ'.trim (ℱ'.le t)), Integrable f₁ (condExpKernel μ' (ℱ' t) ω₀) := by
    let Bad : Set (Ω × UniformSeqSpace) :=
      {ω₀ | ¬ ∫⁻ ωu, ‖f₁ ωu‖ₑ ∂(condExpKernel μ' (ℱ' t) ω₀) < ⊤}
    have hBad_m : @MeasurableSet (Ω × UniformSeqSpace) (ℱ' t) Bad := by
      have hpre : Bad = (fun ω₀ ↦ ∫⁻ ωu, ‖f₁ ωu‖ₑ ∂(condExpKernel μ' (ℱ' t) ω₀)) ⁻¹'
          (Set.Iio ⊤)ᶜ := by ext ω₀; simp [Bad]
      rw [hpre]
      exact ((Measure.measurable_lintegral hf₁_m.eNorm).comp
        (condExpKernel μ' (ℱ' t)).measurable) measurableSet_Iio.compl
    have hae_bad : ∀ᵐ ω₀ ∂(μ'.trim (ℱ'.le t)), ω₀ ∉ Bad := by
      have hcompl : {a | ¬ a ∉ Bad} = Bad := by ext; simp
      rw [ae_iff, hcompl, trim_measurableSet_eq (ℱ'.le t) hBad_m, ← hcompl, ← ae_iff]
      filter_upwards [hf₁_int.condExpKernel_ae (m := ℱ' t)] with ω₀ hint
      simpa [Bad] using hint.2.ne
    filter_upwards [hae_bad] with ω₀ hnot
    have hlt : ∫⁻ ωu, ‖f₁ ωu‖ₑ ∂(condExpKernel μ' (ℱ' t) ω₀) < ⊤ :=
      lt_top_iff_ne_top.mpr (by simpa [Bad] using hnot)
    exact ⟨hf₁_m.aestronglyMeasurable, hlt⟩
  filter_upwards [hkern, hk_int] with ω₀ hω₀ hint_ω₀
  rw [integral_const, probReal_univ, one_smul] at hω₀
  exact ⟨hint_ω₀, hω₀⟩

/-- **Assumption 2** (`maxnorm`) for the symmetrized coupling: `‖x_0‖_{ψ₂} ≤ 2σ_w` and
`‖w_t^{(ε)}‖_{ψ₂} ≤ 2σ_w` conditioned on `ℱ'_t`. -/
theorem symmAttackVec_hasBoundedCondPsi2
    {x0 : Ω → EuclideanSpace ℝ (Fin d)} (hx0 : Measurable x0)
    {w : ℕ → Ω → EuclideanSpace ℝ (Fin d)} (hw : ∀ t, Measurable (w t))
    {p σ_w : ℝ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hpsi2 : HasBoundedCondPsi2 (canonicalFiltration hx0 hw) x0 w σ_w μ)
    (hp : HasProbabilisticAttack (canonicalFiltration hx0 hw) w p μ)
    {ε : ℝ} (hε0 : 0 < ε) (hε_ub : Real.sqrt (d : ℝ) * ε ≤ σ_w) :
    HasBoundedCondPsi2
      (canonicalFiltration (hx0.comp measurable_fst) (symmAttackVec_measurable hx0 hw p μ ε))
      (fun ωu : Ω × UniformSeqSpace ↦ x0 ωu.1) (symmAttackVec hx0 hw p μ ε) (2 * σ_w)
      (μ.prod uniformSeqMeasure) := by
  have hσ0 : 0 < σ_w := hpsi2.1
  have hx0_sub : IsSubgaussianVec x0 μ := hpsi2.2.1
  have hx0_norm : vecPsi2Norm x0 μ ≤ σ_w := hpsi2.2.2.1
  let μ' := μ.prod uniformSeqMeasure
  let ℱ' := canonicalFiltration (hx0.comp measurable_fst)
    (symmAttackVec_measurable hx0 hw p μ ε)
  let w' := symmAttackVec hx0 hw p μ ε
  have hmap_fst : μ'.map (Prod.fst : Ω × UniformSeqSpace → Ω) = μ := by
    simp [μ', Measure.map_fst_prod]
  have hx0'_sub : IsSubgaussianVec (fun ωu : Ω × UniformSeqSpace ↦ x0 ωu.1) μ' := by
    intro y
    obtain ⟨c, hc0, hcm, hcint, hcle⟩ := hx0_sub y
    have hexp_m : Measurable (fun ω ↦ Real.exp ((inner ℝ (x0 ω) y / c) ^ 2)) :=
      Real.continuous_exp.measurable.comp
        ((((continuous_id.inner (continuous_const (y := y))).measurable.comp
          hx0).div_const c).pow_const 2)
    refine ⟨c, hc0, (hmap_fst ▸ hcm).comp_measurable measurable_fst,
      (hmap_fst ▸ hcint).comp_measurable
        (measurable_fst : Measurable (Prod.fst : Ω × UniformSeqSpace → Ω)), ?_⟩
    have hint_eq : ∫ ωu, Real.exp ((inner ℝ (x0 ωu.1) y / c) ^ 2) ∂μ' =
        ∫ ω, Real.exp ((inner ℝ (x0 ω) y / c) ^ 2) ∂μ := by
      have hmap_int := integral_map (μ := μ')
        (measurable_fst : Measurable (Prod.fst : Ω × UniformSeqSpace → Ω)).aemeasurable
        hexp_m.aestronglyMeasurable
      rw [hmap_fst] at hmap_int
      exact hmap_int.symm
    rw [hint_eq]
    exact hcle
  have hx0'_norm : vecPsi2Norm (fun ωu : Ω × UniformSeqSpace ↦ x0 ωu.1) μ' ≤ 2 * σ_w := by
    refine Real.sSup_le ?_ (by positivity)
    rintro r ⟨y, hy, rfl⟩
    have hle_y : psi2Norm (fun ωu ↦ inner ℝ (x0 ωu.1) y) μ' ≤
        psi2Norm (fun ω ↦ inner ℝ (x0 ω) y) μ := by
      refine csInf_le_csInf ⟨0, fun _ h ↦ h.1.le⟩ (hx0_sub y) fun c ⟨hc0, hcm, hcint, hcle⟩ ↦ ?_
      have hexp_m : Measurable (fun ω ↦ Real.exp ((inner ℝ (x0 ω) y / c) ^ 2)) :=
        Real.continuous_exp.measurable.comp
          ((((continuous_id.inner (continuous_const (y := y))).measurable.comp
            hx0).div_const c).pow_const 2)
      refine ⟨hc0, (hmap_fst ▸ hcm).comp_measurable measurable_fst,
        (hmap_fst ▸ hcint).comp_measurable
          (measurable_fst : Measurable (Prod.fst : Ω × UniformSeqSpace → Ω)), ?_⟩
      have hint_eq : ∫ ωu, Real.exp ((inner ℝ (x0 ωu.1) y / c) ^ 2) ∂μ' =
          ∫ ω, Real.exp ((inner ℝ (x0 ω) y / c) ^ 2) ∂μ := by
        have hmap_int := integral_map (μ := μ')
          (measurable_fst : Measurable (Prod.fst : Ω × UniformSeqSpace → Ω)).aemeasurable
          hexp_m.aestronglyMeasurable
        rw [hmap_fst] at hmap_int
        exact hmap_int.symm
      rw [hint_eq]
      exact hcle
    exact hle_y.trans ((psi2Norm_inner_le_vecPsi2Norm hx0_sub hy).trans (by linarith))
  refine ⟨by positivity, hx0'_sub, hx0'_norm, fun t ↦ ?_⟩
  let B := Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1
  obtain ⟨D, hD_count, hD_dense⟩ := TopologicalSpace.exists_countable_dense B
  have hae_D : ∀ᵐ ω₀ ∂(μ'.trim (ℱ'.le t)),
      ∀ y ∈ D,
        Integrable (fun ωu ↦ Real.exp ((inner ℝ (w' t ωu) y.1 / (2 * σ_w)) ^ 2))
          (condExpKernel μ' (ℱ' t) ω₀) ∧
        ∫ ωu, Real.exp ((inner ℝ (w' t ωu) y.1 / (2 * σ_w)) ^ 2)
          ∂(condExpKernel μ' (ℱ' t) ω₀) ≤ 2 := by
    refine (ae_ball_iff hD_count).mpr fun y _ ↦ ?_
    have hy_norm : ‖y.1‖ ≤ 1 := by
      have hy_prop := y.property
      rw [Metric.mem_closedBall, dist_zero_right] at hy_prop
      exact hy_prop
    exact symmAttackVec_fixed_dir_exp_le_two hx0 hw hpsi2 hp hε0 hε_ub t y.1 hy_norm
  filter_upwards [hae_D] with ω₀ hω₀_D
  let ν' := condExpKernel μ' (ℱ' t) ω₀
  have hunit_mem : ∀ y : EuclideanSpace ℝ (Fin d), ‖y‖ ≤ 1 →
      (2 * σ_w) ∈ SubgaussianSet (fun ωu ↦ inner ℝ (w' t ωu) y) ν' := by
    intro y hy
    have hyB : y ∈ B := by simpa [B] using hy
    obtain ⟨u, huD, hu_tendsto⟩ := mem_closure_iff_seq_limit.mp (hD_dense ⟨y, hyB⟩)
    have hu1_tendsto : Tendsto (fun n ↦ (u n).1) atTop (nhds y) :=
      (continuous_subtype_val.tendsto ⟨y, hyB⟩).comp hu_tendsto
    let F : ℕ → Ω × UniformSeqSpace → ℝ≥0∞ := fun n ωu ↦
      ENNReal.ofReal (Real.exp ((inner ℝ (w' t ωu) (u n).1 / (2 * σ_w)) ^ 2))
    let G : Ω × UniformSeqSpace → ℝ≥0∞ := fun ωu ↦
      ENNReal.ofReal (Real.exp ((inner ℝ (w' t ωu) y / (2 * σ_w)) ^ 2))
    have hFm : ∀ n, Measurable (F n) := fun n ↦
      ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp
        ((((continuous_id.inner (continuous_const (y := (u n).1))).measurable.comp
          (symmAttackVec_measurable hx0 hw p μ ε t)).div_const (2 * σ_w)).pow_const 2))
    have hGm : Measurable (fun ωu ↦ Real.exp ((inner ℝ (w' t ωu) y / (2 * σ_w)) ^ 2)) :=
      Real.continuous_exp.measurable.comp
        ((((continuous_id.inner (continuous_const (y := y))).measurable.comp
          (symmAttackVec_measurable hx0 hw p μ ε t)).div_const (2 * σ_w)).pow_const 2)
    have hpt_tendsto : ∀ ωu, Tendsto (fun n ↦ F n ωu) atTop (nhds (G ωu)) := by
      intro ωu
      have h1 : Tendsto (fun n ↦ inner ℝ (w' t ωu) (u n).1) atTop
          (nhds (inner ℝ (w' t ωu) y)) :=
        ((continuous_const (y := w' t ωu)).inner continuous_id).continuousAt.tendsto.comp
          hu1_tendsto
      have h2 : Tendsto (fun n ↦ Real.exp ((inner ℝ (w' t ωu) (u n).1 / (2 * σ_w)) ^ 2)) atTop
          (nhds (Real.exp ((inner ℝ (w' t ωu) y / (2 * σ_w)) ^ 2))) :=
        (Real.continuous_exp.comp
          ((continuous_id.div_const (2 * σ_w)).pow 2)).continuousAt.tendsto.comp h1
      exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp h2
    have hfatou : ∫⁻ ωu, G ωu ∂ν' ≤ liminf (fun n ↦ ∫⁻ ωu, F n ωu ∂ν') atTop := by
      have hlim_eq : (fun ωu ↦ liminf (fun n ↦ F n ωu) atTop) = G := by
        ext ωu; exact (hpt_tendsto ωu).liminf_eq
      rw [← hlim_eq]
      exact lintegral_liminf_le hFm
    have hFn_le : ∀ n, ∫⁻ ωu, F n ωu ∂ν' ≤ ENNReal.ofReal 2 := by
      intro n
      obtain ⟨hint_n, hle_n⟩ := hω₀_D (u n) (huD n)
      rw [← ofReal_integral_eq_lintegral_ofReal hint_n
        (ae_of_all _ fun _ ↦ Real.exp_nonneg _)]
      exact ENNReal.ofReal_le_ofReal hle_n
    have hG_le : ∫⁻ ωu, G ωu ∂ν' ≤ ENNReal.ofReal 2 :=
      hfatou.trans (liminf_le_of_frequently_le (Eventually.of_forall hFn_le).frequently)
    have hfin : HasFiniteIntegral
        (fun ωu ↦ Real.exp ((inner ℝ (w' t ωu) y / (2 * σ_w)) ^ 2)) ν' := by
      rw [HasFiniteIntegral]
      have h_enorm : (fun ωu ↦ ‖Real.exp ((inner ℝ (w' t ωu) y / (2 * σ_w)) ^ 2)‖ₑ) = G := by
        ext ωu
        rw [Real.eNorm_eq_ofReal_abs, abs_of_pos (Real.exp_pos _)]
      rw [h_enorm]
      exact lt_of_le_of_lt hG_le ENNReal.ofReal_lt_top
    have hint_y : Integrable (fun ωu ↦ Real.exp ((inner ℝ (w' t ωu) y / (2 * σ_w)) ^ 2)) ν' :=
      ⟨hGm.aestronglyMeasurable, hfin⟩
    refine ⟨by positivity,
      ((continuous_id.inner (continuous_const (y := y))).measurable.comp
        (symmAttackVec_measurable hx0 hw p μ ε t)).aestronglyMeasurable, hint_y, ?_⟩
    calc
      ∫ ωu, Real.exp ((inner ℝ (w' t ωu) y / (2 * σ_w)) ^ 2) ∂ν'
        = (∫⁻ ωu, G ωu ∂ν').toReal :=
            integral_eq_lintegral_of_nonneg_ae
              (ae_of_all _ fun _ ↦ Real.exp_nonneg _) hint_y.aestronglyMeasurable
      _ ≤ (ENNReal.ofReal 2).toReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hG_le
      _ = 2 := ENNReal.toReal_ofReal (by norm_num)
  have hsub_vec : IsSubgaussianVec (w' t) ν' := by
    intro x
    by_cases hx : x = 0
    · subst hx
      have h0 : (fun ωu ↦ inner ℝ (w' t ωu) (0 : EuclideanSpace ℝ (Fin d))) =
          (0 : (Ω × UniformSeqSpace) → ℝ) := by
        ext; simp
      rw [h0]
      exact isSubgaussian_zero
    · have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
      set u := ‖x‖⁻¹ • x
      have hu_norm : ‖u‖ ≤ 1 := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hx_pos),
          inv_mul_cancel₀ hx_pos.ne']
      have hlin : (fun ωu ↦ inner ℝ (w' t ωu) x) = fun ωu ↦ ‖x‖ * inner ℝ (w' t ωu) u := by
        ext ωu
        simp only [u, inner_smul_right]
        rw [mul_inv_cancel_left₀ hx_pos.ne']
      rw [hlin]
      exact isSubgaussian_const_mul ‖x‖ ⟨2 * σ_w, hunit_mem u hu_norm⟩
  refine ⟨hsub_vec, ?_⟩
  refine Real.sSup_le ?_ (by positivity)
  rintro r ⟨y, hy, rfl⟩
  exact psi2Norm_le_of_mem (hunit_mem y hy)

/-- **Assumption 5** (`advnon`) for the symmetrized coupling: `w_t^{(ε)} = w_t^{(ε)} ∘ 1` has
equal conditional positive and negative coordinate attack probabilities given `ℱ'_t`. -/
theorem symmAttackVec_isSignRestrictedAttack
    {x0 : Ω → EuclideanSpace ℝ (Fin d)} (hx0 : Measurable x0)
    {w : ℕ → Ω → EuclideanSpace ℝ (Fin d)} (hw : ∀ t, Measurable (w t))
    {p σ_w : ℝ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hpsi2 : HasBoundedCondPsi2 (canonicalFiltration hx0 hw) x0 w σ_w μ)
    (hp : HasProbabilisticAttack (canonicalFiltration hx0 hw) w p μ)
    (hp_half : p < 1 / 2)
    {ε : ℝ} (hε0 : 0 < ε) (hε_ub : Real.sqrt (d : ℝ) * ε ≤ σ_w) :
    IsSignRestrictedAttack
      (canonicalFiltration (hx0.comp measurable_fst) (symmAttackVec_measurable hx0 hw p μ ε))
      (symmAttackVec hx0 hw p μ ε)
      (symmAttackVec hx0 hw p μ ε)
      (fun _ _ ↦ WithLp.toLp 2 fun _ ↦ 1)
      (μ.prod uniformSeqMeasure) := by
  refine ⟨fun t ωu ↦ ?_, fun _ _ _ ↦ zero_lt_one, fun t ↦ ?_⟩
  · ext i
    simp [hadamardProd_apply]
  have hpsi2' := symmAttackVec_hasBoundedCondPsi2 hx0 hw hpsi2 hp hε0 hε_ub
  let μ' := μ.prod uniformSeqMeasure
  let ℱ := canonicalFiltration hx0 hw
  let ℱ' := canonicalFiltration (hx0.comp measurable_fst)
    (symmAttackVec_measurable hx0 hw p μ ε)
  let w' := symmAttackVec hx0 hw p μ ε
  obtain ⟨hp0, hp1, hp_ae⟩ := hp
  have hq0 : 0 ≤ p / (1 - p) := div_nonneg hp0.le (by linarith)
  have hq1 : p / (1 - p) ≤ 1 := by
    rw [div_le_one (by linarith)]
    linarith
  have hae_signs : ∀ᵐ ω₀ ∂(μ'.trim (ℱ'.le t)), ∀ i : Fin d,
      (condExpKernel μ' (ℱ' t) ω₀).real {ωu | 0 < w' t ωu i} =
        (condExpKernel μ' (ℱ' t) ω₀).real {ωu | w' t ωu i < 0} := by
    refine ae_all_iff.mpr fun i ↦ ?_
    let qPos := condSignProbPos hx0 hw μ t i
    let qNeg := condSignProbNeg hx0 hw μ t i
    have hqPos_m : Measurable[ℱ t] qPos :=
      (Kernel.measurable_coe (condExpKernel μ (ℱ t))
        (measurableSet_Ioi.preimage
          (((EuclideanSpace.proj i).continuous.measurable).comp (hw t)))).ennreal_toReal
    have hqNeg_m : Measurable[ℱ t] qNeg :=
      (Kernel.measurable_coe (condExpKernel μ (ℱ t))
        (measurableSet_Iio.preimage
          (((EuclideanSpace.proj i).continuous.measurable).comp (hw t)))).ennreal_toReal
    let Good : Set Ω := {ω | 0 ≤ qPos ω ∧ 0 ≤ qNeg ω ∧ qPos ω + qNeg ω ≤ p}
    have hGood_mF : MeasurableSet[ℱ t] Good := by
      have hGood_eq : Good =
          ({ω | 0 ≤ qPos ω} ∩ {ω | 0 ≤ qNeg ω}) ∩ {ω | qPos ω + qNeg ω ≤ p} := by
        ext ω
        simp [Good, and_assoc]
      rw [hGood_eq]
      have h1 : MeasurableSet[ℱ t] {ω | 0 ≤ qPos ω} := hqPos_m measurableSet_Ici
      have h2 : MeasurableSet[ℱ t] {ω | 0 ≤ qNeg ω} := hqNeg_m measurableSet_Ici
      have h3 : MeasurableSet[ℱ t] {ω | qPos ω + qNeg ω ≤ p} :=
        (hqPos_m.add hqNeg_m) measurableSet_Iic
      exact (h1.inter h2).inter h3
    have hGood_m : MeasurableSet Good := ℱ.le t Good hGood_mF
    have hGood_ae : ∀ᵐ ω ∂μ, ω ∈ Good := by
      filter_upwards [ae_of_ae_trim (ℱ.le t) (hp_ae t)] with ω hω0
      refine ⟨measureReal_nonneg, measureReal_nonneg, ?_⟩
      have hdisj : Disjoint {ω' | 0 < w t ω' i} {ω' | w t ω' i < 0} := by
        rw [Set.disjoint_left]
        intro ω' h1 h2
        simp only [Set.mem_ofPred_eq] at h1 h2
        linarith
      have hsub : {ω' | 0 < w t ω' i} ∪ {ω' | w t ω' i < 0} ⊆ {ω' | w t ω' ≠ 0} := by
        rintro ω' (h1 | h2)
        · intro hz; simp [hz] at h1
        · intro hz; simp [hz] at h2
      have hm_pos : MeasurableSet {ω' | 0 < w t ω' i} :=
        measurableSet_Ioi.preimage (((EuclideanSpace.proj i).continuous.measurable).comp (hw t))
      have hm_neg : MeasurableSet {ω' | w t ω' i < 0} :=
        measurableSet_Iio.preimage (((EuclideanSpace.proj i).continuous.measurable).comp (hw t))
      have hm_ne : MeasurableSet {ω' | w t ω' ≠ 0} :=
        (measurableSet_singleton (0 : EuclideanSpace ℝ (Fin d))).compl.preimage (hw t)
      have hunion := measureReal_union (μ := condExpKernel μ (ℱ t) ω) hdisj hm_neg
      have hmono := measureReal_mono (μ := condExpKernel μ (ℱ t) ω) hsub
      have hcompl := measureReal_add_measureReal_compl
        (μ := condExpKernel μ (ℱ t) ω) hm_ne
      have hcompl_eq : {ω' | w t ω' ≠ 0}ᶜ = {ω' | w t ω' = 0} := by ext ω'; simp
      rw [probReal_univ, hcompl_eq, hω0] at hcompl
      change (condExpKernel μ (ℱ t) ω).real {ω' | 0 < w t ω' i} +
          (condExpKernel μ (ℱ t) ω).real {ω' | w t ω' i < 0} ≤ p
      linarith
    let Epos' : Set (Ω × UniformSeqSpace) := {ωu | 0 < w' t ωu i}
    let Eneg' : Set (Ω × UniformSeqSpace) := {ωu | w' t ωu i < 0}
    have hEpos'_m : MeasurableSet Epos' :=
      measurableSet_Ioi.preimage (((EuclideanSpace.proj i).continuous.measurable).comp
        (symmAttackVec_measurable hx0 hw p μ ε t))
    have hEneg'_m : MeasurableSet Eneg' :=
      measurableSet_Iio.preimage (((EuclideanSpace.proj i).continuous.measurable).comp
        (symmAttackVec_measurable hx0 hw p μ ε t))
    let fPos : Ω × UniformSeqSpace → ℝ := Epos'.indicator fun _ ↦ (1 : ℝ)
    let fNeg : Ω × UniformSeqSpace → ℝ := Eneg'.indicator fun _ ↦ (1 : ℝ)
    let Epos₀ : Set Ω := {ω | 0 < w t ω i}
    let Eneg₀ : Set Ω := {ω | w t ω i < 0}
    let Ezero₀ : Set Ω := {ω | w t ω = 0}
    have hEpos₀_m : MeasurableSet Epos₀ :=
      measurableSet_Ioi.preimage (((EuclideanSpace.proj i).continuous.measurable).comp (hw t))
    have hEneg₀_m : MeasurableSet Eneg₀ :=
      measurableSet_Iio.preimage (((EuclideanSpace.proj i).continuous.measurable).comp (hw t))
    have hEzero₀_m : MeasurableSet Ezero₀ :=
      (measurableSet_singleton (0 : EuclideanSpace ℝ (Fin d))).preimage (hw t)
    let gPos : Ω → ℝ := Good.indicator fun ω ↦
      Epos₀.indicator (fun _ ↦ (1 : ℝ)) ω +
        Ezero₀.indicator (fun _ ↦ (p + qNeg ω - qPos ω) / (2 * (1 - p))) ω
    let gNeg : Ω → ℝ := Good.indicator fun ω ↦
      Eneg₀.indicator (fun _ ↦ (1 : ℝ)) ω +
        Ezero₀.indicator (fun _ ↦ (p + qPos ω - qNeg ω) / (2 * (1 - p))) ω
    have hne_coord : (0 : ℕ) ≠ i.1 + 1 := by omega
    have hinner_pos : ∀ ω ∈ Good,
        (∫ v : StepUniformSpace,
          (if 0 < w' t (ω, fun _ ↦ v) i then (1 : ℝ) else 0) ∂stepUniformMeasure) = gPos ω := by
      intro ω hω
      have hθ_eq : balancingThreshold hx0 hw p μ t i ω =
          (p + qNeg ω - qPos ω) / (2 * p) :=
        balancingThreshold_eq_of_bounds hp0 hω.1 hω.2.1 hω.2.2
      have hθ_mem := balancingThreshold_mem_Icc p t i hx0 hw μ ω
      by_cases hw0 : w t ω = 0
      · have heq_set : {v : StepUniformSpace | 0 < w' t (ω, fun _ ↦ v) i} =
            {v : StepUniformSpace |
              v 0 ≤ p / (1 - p) ∧ v (i.1 + 1) ≤ balancingThreshold hx0 hw p μ t i ω} := by
          ext v
          simp only [Set.mem_ofPred_eq]
          dsimp only [w']
          rw [symmAttackVec_of_eq_zero hx0 hw p μ ε t (ωu := (ω, fun _ ↦ v)) hw0]
          split_ifs with hv0
          · dsimp only
            split_ifs with hv1
            · simp [hv0, hv1, hε0]
            · simp only [hv0, hv1, true_and, iff_false, not_lt]
              linarith
          · simp [hv0]
        have hm_set : MeasurableSet {v : StepUniformSpace |
            v 0 ≤ p / (1 - p) ∧ v (i.1 + 1) ≤ balancingThreshold hx0 hw p μ t i ω} :=
          (measurableSet_Iic.preimage (measurable_pi_apply 0)).inter
            (measurableSet_Iic.preimage (measurable_pi_apply (i.1 + 1)))
        have hconv : (fun v : StepUniformSpace ↦
            if 0 < w' t (ω, fun _ ↦ v) i then (1 : ℝ) else 0) =
            {v : StepUniformSpace |
              v 0 ≤ p / (1 - p) ∧ v (i.1 + 1) ≤ balancingThreshold hx0 hw p μ t i ω}.indicator
              fun _ ↦ (1 : ℝ) := by
          ext v
          by_cases hv : v ∈ {v : StepUniformSpace |
              v 0 ≤ p / (1 - p) ∧ v (i.1 + 1) ≤ balancingThreshold hx0 hw p μ t i ω}
          · have hv' : 0 < w' t (ω, fun _ ↦ v) i := by rw [← heq_set] at hv; exact hv
            simp [hv, hv']
          · have hv' : ¬ 0 < w' t (ω, fun _ ↦ v) i := by rw [← heq_set] at hv; exact hv
            simp [hv, hv']
        rw [hconv, integral_indicator hm_set, setIntegral_const, Measure.real, smul_eq_mul, mul_one,
          ← Measure.real,
          stepUniformMeasure_two_coords_real_Iic hne_coord hq0 hq1 hθ_mem.1 hθ_mem.2, hθ_eq]
        have hnot_pos : ω ∉ Epos₀ := by simp [Epos₀, hw0]
        have hmem_z : ω ∈ Ezero₀ := hw0
        simp only [gPos, Set.indicator_of_mem hω, Set.indicator_of_notMem hnot_pos,
          Set.indicator_of_mem hmem_z, zero_add]
        field_simp [hp0.ne', show 1 - p ≠ 0 by linarith]
      · have hnot_z : ω ∉ Ezero₀ := hw0
        have hfn : (fun v : StepUniformSpace ↦
            if 0 < w' t (ω, fun _ ↦ v) i then (1 : ℝ) else 0) =
            fun _ ↦ Epos₀.indicator (fun _ ↦ (1 : ℝ)) ω := by
          ext v
          have hw'_eq : w' t (ω, fun _ ↦ v) = w t ω :=
            symmAttackVec_of_ne_zero hx0 hw p μ ε t (ωu := (ω, fun _ ↦ v)) hw0
          by_cases hp_i : 0 < w t ω i
          · have hm : ω ∈ Epos₀ := hp_i
            simp [hw'_eq, hp_i, hm]
          · have hnm : ω ∉ Epos₀ := hp_i
            simp [hw'_eq, hp_i, hnm]
        rw [hfn, integral_const, probReal_univ, one_smul]
        simp [gPos, Set.indicator_of_mem hω, Set.indicator_of_notMem hnot_z]
    have hinner_neg : ∀ ω ∈ Good,
        (∫ v : StepUniformSpace,
          (if w' t (ω, fun _ ↦ v) i < 0 then (1 : ℝ) else 0) ∂stepUniformMeasure) = gNeg ω := by
      intro ω hω
      have hθ_eq : balancingThreshold hx0 hw p μ t i ω =
          (p + qNeg ω - qPos ω) / (2 * p) :=
        balancingThreshold_eq_of_bounds hp0 hω.1 hω.2.1 hω.2.2
      have hθ_mem := balancingThreshold_mem_Icc p t i hx0 hw μ ω
      by_cases hw0 : w t ω = 0
      · have heq_set : {v : StepUniformSpace | w' t (ω, fun _ ↦ v) i < 0} =
            {v : StepUniformSpace |
              v 0 ≤ p / (1 - p) ∧ balancingThreshold hx0 hw p μ t i ω < v (i.1 + 1)} := by
          ext v
          simp only [Set.mem_ofPred_eq]
          dsimp only [w']
          rw [symmAttackVec_of_eq_zero hx0 hw p μ ε t (ωu := (ω, fun _ ↦ v)) hw0]
          split_ifs with hv0
          · dsimp only
            split_ifs with hv1
            · simp only [hv0, true_and, not_lt.mpr hv1, iff_false, not_lt]
              linarith
            · simp [hv0, lt_of_not_ge hv1, hε0]
          · simp [hv0]
        have hm_set : MeasurableSet {v : StepUniformSpace |
            v 0 ≤ p / (1 - p) ∧ balancingThreshold hx0 hw p μ t i ω < v (i.1 + 1)} :=
          (measurableSet_Iic.preimage (measurable_pi_apply 0)).inter
            (measurableSet_Ioi.preimage (measurable_pi_apply (i.1 + 1)))
        have hconv : (fun v : StepUniformSpace ↦
            if w' t (ω, fun _ ↦ v) i < 0 then (1 : ℝ) else 0) =
            {v : StepUniformSpace |
              v 0 ≤ p / (1 - p) ∧ balancingThreshold hx0 hw p μ t i ω < v (i.1 + 1)}.indicator
              fun _ ↦ (1 : ℝ) := by
          ext v
          by_cases hv : v ∈ {v : StepUniformSpace |
              v 0 ≤ p / (1 - p) ∧ balancingThreshold hx0 hw p μ t i ω < v (i.1 + 1)}
          · have hv' : w' t (ω, fun _ ↦ v) i < 0 := by rw [← heq_set] at hv; exact hv
            simp [hv, hv']
          · have hv' : ¬ w' t (ω, fun _ ↦ v) i < 0 := by rw [← heq_set] at hv; exact hv
            simp [hv, hv']
        rw [hconv, integral_indicator hm_set, setIntegral_const, Measure.real, smul_eq_mul, mul_one,
          ← Measure.real,
          stepUniformMeasure_two_coords_real_Iic_Ioi hne_coord hq0 hq1 hθ_mem.1 hθ_mem.2, hθ_eq]
        have hnot_neg : ω ∉ Eneg₀ := by simp [Eneg₀, hw0]
        have hmem_z : ω ∈ Ezero₀ := hw0
        simp only [gNeg, Set.indicator_of_mem hω, Set.indicator_of_notMem hnot_neg,
          Set.indicator_of_mem hmem_z, zero_add]
        field_simp [hp0.ne', show 1 - p ≠ 0 by linarith]
        ring
      · have hnot_z : ω ∉ Ezero₀ := hw0
        have hfn : (fun v : StepUniformSpace ↦
            if w' t (ω, fun _ ↦ v) i < 0 then (1 : ℝ) else 0) =
            fun _ ↦ Eneg₀.indicator (fun _ ↦ (1 : ℝ)) ω := by
          ext v
          have hw'_eq : w' t (ω, fun _ ↦ v) = w t ω :=
            symmAttackVec_of_ne_zero hx0 hw p μ ε t (ωu := (ω, fun _ ↦ v)) hw0
          by_cases hn_i : w t ω i < 0
          · have hm : ω ∈ Eneg₀ := hn_i
            simp [hw'_eq, hn_i, hm]
          · have hnm : ω ∉ Eneg₀ := hn_i
            simp [hw'_eq, hn_i, hnm]
        rw [hfn, integral_const, probReal_univ, one_smul]
        simp [gNeg, Set.indicator_of_mem hω, Set.indicator_of_notMem hnot_z]
    have hgPos_int : Integrable gPos μ := by
      have hdom : Integrable (fun _ : Ω ↦ (1 : ℝ) + p / (1 - p)) μ := integrable_const _
      have hgPos_m : Measurable gPos := by
        refine (Measurable.add (measurable_const.indicator hEpos₀_m) ?_).indicator hGood_m
        exact (((measurable_const.add hqNeg_m).sub hqPos_m).div_const (2 * (1 - p))).mono
          (ℱ.le t) le_rfl |>.indicator hEzero₀_m
      refine hdom.mono' hgPos_m.aestronglyMeasurable (ae_of_all _ fun ω ↦ ?_)
      by_cases hω : ω ∈ Good
      · have ⟨h1, h2, h3⟩ := hω
        have hterm1 : |Epos₀.indicator (fun _ : Ω ↦ (1 : ℝ)) ω| ≤ 1 := by
          by_cases hp_e : ω ∈ Epos₀ <;> simp [hp_e]
        have hterm2 : |Ezero₀.indicator (fun _ ↦ (p + qNeg ω - qPos ω) / (2 * (1 - p))) ω| ≤
            p / (1 - p) := by
          by_cases hz : ω ∈ Ezero₀
          · simp only [Set.indicator_of_mem hz]
            have hnum0 : 0 ≤ p + qNeg ω - qPos ω := by linarith
            have hnum_le : p + qNeg ω - qPos ω ≤ 2 * p := by linarith
            have hden0 : (0 : ℝ) ≤ 2 * (1 - p) := by linarith
            rw [abs_of_nonneg (div_nonneg hnum0 hden0)]
            exact (div_le_div_of_nonneg_right hnum_le hden0).trans_eq
              (mul_div_mul_left p (1 - p) two_ne_zero)
          · simp only [Set.indicator_of_notMem hz, abs_zero]
            exact hq0
        simp only [gPos, Set.indicator_of_mem hω, Real.norm_eq_abs]
        exact (abs_add_le _ _).trans (add_le_add hterm1 hterm2)
      · simp only [gPos, Set.indicator_of_notMem hω, norm_zero]
        positivity
    have hgNeg_int : Integrable gNeg μ := by
      have hdom : Integrable (fun _ : Ω ↦ (1 : ℝ) + p / (1 - p)) μ := integrable_const _
      have hgNeg_m : Measurable gNeg := by
        refine (Measurable.add (measurable_const.indicator hEneg₀_m) ?_).indicator hGood_m
        exact (((measurable_const.add hqPos_m).sub hqNeg_m).div_const (2 * (1 - p))).mono
          (ℱ.le t) le_rfl |>.indicator hEzero₀_m
      refine hdom.mono' hgNeg_m.aestronglyMeasurable (ae_of_all _ fun ω ↦ ?_)
      by_cases hω : ω ∈ Good
      · have ⟨h1, h2, h3⟩ := hω
        have hterm1 : |Eneg₀.indicator (fun _ : Ω ↦ (1 : ℝ)) ω| ≤ 1 := by
          by_cases hn_e : ω ∈ Eneg₀ <;> simp [hn_e]
        have hterm2 : |Ezero₀.indicator (fun _ ↦ (p + qPos ω - qNeg ω) / (2 * (1 - p))) ω| ≤
            p / (1 - p) := by
          by_cases hz : ω ∈ Ezero₀
          · simp only [Set.indicator_of_mem hz]
            have hnum0 : 0 ≤ p + qPos ω - qNeg ω := by linarith
            have hnum_le : p + qPos ω - qNeg ω ≤ 2 * p := by linarith
            have hden0 : (0 : ℝ) ≤ 2 * (1 - p) := by linarith
            rw [abs_of_nonneg (div_nonneg hnum0 hden0)]
            exact (div_le_div_of_nonneg_right hnum_le hden0).trans_eq
              (mul_div_mul_left p (1 - p) two_ne_zero)
          · simp only [Set.indicator_of_notMem hz, abs_zero]
            exact hq0
        simp only [gNeg, Set.indicator_of_mem hω, Real.norm_eq_abs]
        exact (abs_add_le _ _).trans (add_le_add hterm1 hterm2)
      · simp only [gNeg, Set.indicator_of_notMem hω, norm_zero]
        positivity
    let cPos : Ω → ℝ := fun ω ↦ (p + qNeg ω - qPos ω) / (2 * (1 - p))
    let cNeg : Ω → ℝ := fun ω ↦ (p + qPos ω - qNeg ω) / (2 * (1 - p))
    have hcPos_sm : StronglyMeasurable[ℱ t] cPos :=
      (((measurable_const.add hqNeg_m).sub hqPos_m).div_const (2 * (1 - p))).stronglyMeasurable
    have hcNeg_sm : StronglyMeasurable[ℱ t] cNeg :=
      (((measurable_const.add hqPos_m).sub hqNeg_m).div_const (2 * (1 - p))).stronglyMeasurable
    have hgPos_unind : gPos =ᵐ[μ]
        (Epos₀.indicator (fun _ ↦ (1 : ℝ))) +
          (fun ω ↦ cPos ω * Ezero₀.indicator (fun _ ↦ (1 : ℝ)) ω) := by
      filter_upwards [hGood_ae] with ω hω
      simp only [gPos, cPos, Pi.add_apply, Set.indicator_of_mem hω]
      by_cases hz : ω ∈ Ezero₀ <;> simp [hz]
    have hgNeg_unind : gNeg =ᵐ[μ]
        (Eneg₀.indicator (fun _ ↦ (1 : ℝ))) +
          (fun ω ↦ cNeg ω * Ezero₀.indicator (fun _ ↦ (1 : ℝ)) ω) := by
      filter_upwards [hGood_ae] with ω hω
      simp only [gNeg, cNeg, Pi.add_apply, Set.indicator_of_mem hω]
      by_cases hz : ω ∈ Ezero₀ <;> simp [hz]
    have hprodPos_int : Integrable (fun ω ↦ cPos ω * Ezero₀.indicator (fun _ ↦ (1 : ℝ)) ω) μ := by
      have hsub : (fun ω ↦ cPos ω * Ezero₀.indicator (fun _ ↦ (1 : ℝ)) ω) =ᵐ[μ]
          gPos - Epos₀.indicator (fun _ ↦ (1 : ℝ)) := by
        filter_upwards [hgPos_unind] with ω hω
        simp only [Pi.sub_apply, Pi.add_apply] at hω ⊢
        linarith
      exact (hgPos_int.sub ((integrable_const _).indicator hEpos₀_m)).congr hsub.symm
    have hprodNeg_int : Integrable (fun ω ↦ cNeg ω * Ezero₀.indicator (fun _ ↦ (1 : ℝ)) ω) μ := by
      have hsub : (fun ω ↦ cNeg ω * Ezero₀.indicator (fun _ ↦ (1 : ℝ)) ω) =ᵐ[μ]
          gNeg - Eneg₀.indicator (fun _ ↦ (1 : ℝ)) := by
        filter_upwards [hgNeg_unind] with ω hω
        simp only [Pi.sub_apply, Pi.add_apply] at hω ⊢
        linarith
      exact (hgNeg_int.sub ((integrable_const _).indicator hEneg₀_m)).congr hsub.symm
    have hce_eq : μ[gPos | ℱ t] =ᵐ[μ] μ[gNeg | ℱ t] := by
      have h1 : μ[gPos | ℱ t] =ᵐ[μ]
          μ[(Epos₀.indicator fun _ ↦ (1 : ℝ)) +
            (fun ω ↦ cPos ω * Ezero₀.indicator (fun _ ↦ (1 : ℝ)) ω) | ℱ t] :=
        condExp_congr_ae hgPos_unind
      have h2 : μ[gNeg | ℱ t] =ᵐ[μ]
          μ[(Eneg₀.indicator fun _ ↦ (1 : ℝ)) +
            (fun ω ↦ cNeg ω * Ezero₀.indicator (fun _ ↦ (1 : ℝ)) ω) | ℱ t] :=
        condExp_congr_ae hgNeg_unind
      have hadd1 := condExp_add ((integrable_const (1 : ℝ)).indicator hEpos₀_m) hprodPos_int (ℱ t)
      have hadd2 := condExp_add ((integrable_const (1 : ℝ)).indicator hEneg₀_m) hprodNeg_int (ℱ t)
      have hpull1 := condExp_mul_of_stronglyMeasurable_left hcPos_sm hprodPos_int
        ((integrable_const (1 : ℝ)).indicator hEzero₀_m)
      have hpull2 := condExp_mul_of_stronglyMeasurable_left hcNeg_sm hprodNeg_int
        ((integrable_const (1 : ℝ)).indicator hEzero₀_m)
      have hind_pos := condExp_indicator_ae_eq_real hx0 hw μ t hEpos₀_m
      have hind_neg := condExp_indicator_ae_eq_real hx0 hw μ t hEneg₀_m
      have hind_zero := condExp_indicator_ae_eq_real hx0 hw μ t hEzero₀_m
      filter_upwards [h1, h2, hadd1, hadd2, hpull1, hpull2, hind_pos, hind_neg, hind_zero,
        ae_of_ae_trim (ℱ.le t) (hp_ae t)] with ω₀ a1 a2 b1 b2 c1' c2' d1 d2 d3 d4
      have c1'' : μ[fun ω ↦ cPos ω * Ezero₀.indicator (fun _ ↦ (1 : ℝ)) ω | ℱ t] ω₀ =
          cPos ω₀ * μ[Ezero₀.indicator (fun _ ↦ (1 : ℝ)) | ℱ t] ω₀ := c1'
      have c2'' : μ[fun ω ↦ cNeg ω * Ezero₀.indicator (fun _ ↦ (1 : ℝ)) ω | ℱ t] ω₀ =
          cNeg ω₀ * μ[Ezero₀.indicator (fun _ ↦ (1 : ℝ)) | ℱ t] ω₀ := c2'
      rw [a1, b1, Pi.add_apply, c1'', d1, d3, d4,
        a2, b2, Pi.add_apply, c2'', d2, d3, d4]
      dsimp only [cPos, cNeg, qPos, qNeg]
      rw [condSignProbPos_def, condSignProbNeg_def]
      field_simp [show 1 - p ≠ 0 by linarith]
      ring
    have hmap_fst : μ'.map (Prod.fst : Ω × UniformSeqSpace → Ω) = μ := by
      simp [μ', Measure.map_fst_prod]
    have hGood_ae_prod : ∀ᵐ ωu : Ω × UniformSeqSpace ∂μ', ωu.1 ∈ Good := by
      have hae_map : ∀ᵐ ωu ∂μ', (Prod.fst : Ω × UniformSeqSpace → Ω) ωu ∈ Good :=
        ae_of_ae_map measurable_fst.aemeasurable (by rwa [hmap_fst])
      exact hae_map
    have hset_eq : ∀ A, MeasurableSet[(augFiltration hx0 hw) t] A →
        ∫ ωu in A, fPos ωu ∂μ' = ∫ ωu in A, fNeg ωu ∂μ' := by
      intro A hA
      have hw'_slice : ∀ (ω : Ω) (u : UniformSeqSpace),
          w' t (ω, fun _ ↦ u t) = w' t (ω, u) := fun _ _ ↦ rfl
      have hΨpos_eq : (fun ωu : Ω × UniformSeqSpace ↦
          if 0 < w' t (ωu.1, fun _ ↦ ωu.2 t) i then (1 : ℝ) else 0) = fPos := by
        ext ⟨ω, u⟩
        rw [hw'_slice]
        by_cases hp_m : (ω, u) ∈ Epos'
        · have hp_v : 0 < w' t (ω, u) i := hp_m
          simp [fPos, hp_m, hp_v]
        · have hp_v : ¬ 0 < w' t (ω, u) i := hp_m
          simp [fPos, hp_m, hp_v]
      have hΨneg_eq : (fun ωu : Ω × UniformSeqSpace ↦
          if w' t (ωu.1, fun _ ↦ ωu.2 t) i < 0 then (1 : ℝ) else 0) = fNeg := by
        ext ⟨ω, u⟩
        rw [hw'_slice]
        by_cases hn_m : (ω, u) ∈ Eneg'
        · have hn_v : w' t (ω, u) i < 0 := hn_m
          simp [fNeg, hn_m, hn_v]
        · have hn_v : ¬ w' t (ω, u) i < 0 := hn_m
          simp [fNeg, hn_m, hn_v]
      have hint1 := setIntegral_augFiltration_eq_inner hx0 hw μ t
        (Ψ := fun ω v ↦ if 0 < w' t (ω, fun _ ↦ v) i then (1 : ℝ) else 0)
        (by rw [hΨpos_eq]; exact (integrable_const (1 : ℝ)).indicator hEpos'_m) hA
      have hint2 := setIntegral_augFiltration_eq_inner hx0 hw μ t
        (Ψ := fun ω v ↦ if w' t (ω, fun _ ↦ v) i < 0 then (1 : ℝ) else 0)
        (by rw [hΨneg_eq]; exact (integrable_const (1 : ℝ)).indicator hEneg'_m) hA
      rw [hΨpos_eq] at hint1
      rw [hΨneg_eq] at hint2
      have hcongr1 : ∫ ωu in A,
          (∫ v : StepUniformSpace,
            (if 0 < w' t (ωu.1, fun _ ↦ v) i then (1 : ℝ) else 0) ∂stepUniformMeasure) ∂μ' =
          ∫ ωu in A, gPos ωu.1 ∂μ' := by
        refine setIntegral_congr_ae ((augFiltration hx0 hw).le t A hA) ?_
        filter_upwards [hGood_ae_prod] with ωu hω _
        exact hinner_pos ωu.1 hω
      have hcongr2 : ∫ ωu in A,
          (∫ v : StepUniformSpace,
            (if w' t (ωu.1, fun _ ↦ v) i < 0 then (1 : ℝ) else 0) ∂stepUniformMeasure) ∂μ' =
          ∫ ωu in A, gNeg ωu.1 ∂μ' := by
        refine setIntegral_congr_ae ((augFiltration hx0 hw).le t A hA) ?_
        filter_upwards [hGood_ae_prod] with ωu hω _
        exact hinner_neg ωu.1 hω
      rw [hint1, hint2, hcongr1, hcongr2]
      exact setIntegral_augFiltration_fst_eq hx0 hw μ t hgPos_int hgNeg_int hce_eq hA
    have hfPos_m : Measurable fPos := measurable_const.indicator hEpos'_m
    have hfNeg_m : Measurable fNeg := measurable_const.indicator hEneg'_m
    have hfPos_int : Integrable fPos μ' := (integrable_const (1 : ℝ)).indicator hEpos'_m
    have hfNeg_int : Integrable fNeg μ' := (integrable_const (1 : ℝ)).indicator hEneg'_m
    have hle₁ := condExpKernel_integral_le_of_augFiltration hx0 hw p μ ε t
      hfPos_m hfNeg_m hfPos_int hfNeg_int (fun A hA ↦ (hset_eq A hA).le)
    have hle₂ := condExpKernel_integral_le_of_augFiltration hx0 hw p μ ε t
      hfNeg_m hfPos_m hfNeg_int hfPos_int (fun A hA ↦ (hset_eq A hA).symm.le)
    filter_upwards [hle₁, hle₂] with ω₀ h1 h2
    have h_eq := le_antisymm h1 h2
    rw [integral_indicator hEpos'_m, setIntegral_const, Measure.real, smul_eq_mul, mul_one,
      integral_indicator hEneg'_m, setIntegral_const, Measure.real, smul_eq_mul, mul_one] at h_eq
    exact h_eq
  filter_upwards [hpsi2'.2.2.2 t, hae_signs] with ω₀ ⟨hsub, _⟩ hsigns
  exact ⟨hsub, hsigns⟩

/-- Bundled verification of Assumptions 2, 3, 4, and 5 for the symmetrizing `ε`-coupling
`w_t^{(ε)}` with parameters `(2p, 2σ_w, λ / √2)` whenever `0 < p < 1/2` and
`0 < ε ≤ σ_w / √d`. -/
theorem symmAttackVec_assumptions [NeZero d]
    {x0 : Ω → EuclideanSpace ℝ (Fin d)} (hx0 : Measurable x0)
    {w : ℕ → Ω → EuclideanSpace ℝ (Fin d)} (hw : ∀ t, Measurable (w t))
    {p σ_w lam : ℝ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hpsi2 : HasBoundedCondPsi2 (canonicalFiltration hx0 hw) x0 w σ_w μ)
    (hp : HasProbabilisticAttack (canonicalFiltration hx0 hw) w p μ)
    (hnd : IsNonDegenerateAttack (canonicalFiltration hx0 hw) w p lam μ)
    (hp_half : p < 1 / 2)
    {ε : ℝ} (hε0 : 0 < ε) (hε_ub : Real.sqrt (d : ℝ) * ε ≤ σ_w) :
    HasBoundedCondPsi2
        (canonicalFiltration (hx0.comp measurable_fst) (symmAttackVec_measurable hx0 hw p μ ε))
        (fun ωu : Ω × UniformSeqSpace ↦ x0 ωu.1) (symmAttackVec hx0 hw p μ ε) (2 * σ_w)
        (μ.prod uniformSeqMeasure) ∧
      HasProbabilisticAttack
        (canonicalFiltration (hx0.comp measurable_fst) (symmAttackVec_measurable hx0 hw p μ ε))
        (symmAttackVec hx0 hw p μ ε) (2 * p) (μ.prod uniformSeqMeasure) ∧
      IsNonDegenerateAttack
        (canonicalFiltration (hx0.comp measurable_fst) (symmAttackVec_measurable hx0 hw p μ ε))
        (symmAttackVec hx0 hw p μ ε) (2 * p) (lam / Real.sqrt 2) (μ.prod uniformSeqMeasure) ∧
      IsSignRestrictedAttack
        (canonicalFiltration (hx0.comp measurable_fst) (symmAttackVec_measurable hx0 hw p μ ε))
        (symmAttackVec hx0 hw p μ ε)
        (symmAttackVec hx0 hw p μ ε)
        (fun _ _ ↦ WithLp.toLp 2 fun _ ↦ 1)
        (μ.prod uniformSeqMeasure) :=
  ⟨symmAttackVec_hasBoundedCondPsi2 hx0 hw hpsi2 hp hε0 hε_ub,
   symmAttackVec_hasProbabilisticAttack hx0 hw hp hp_half hε0,
   symmAttackVec_isNonDegenerateAttack hx0 hw hpsi2 hnd hε0,
   symmAttackVec_isSignRestrictedAttack hx0 hw hpsi2 hp hp_half hε0 hε_ub⟩

end AssumptionTransfer

end Papers.arxiv_2410_03218
