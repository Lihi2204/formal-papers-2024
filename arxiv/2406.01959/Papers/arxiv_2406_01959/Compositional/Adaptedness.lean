module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wei Jiang, Sifan Yang, Yibo Wang, Lijun
   Zhang, "Adaptive Variance Reduction for Stochastic Optimization under Weaker Assumptions",
   arXiv:2406.01959 (arXiv:2406.01959v1), https://arxiv.org/abs/2406.01959. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2406_01959.Compositional.Filtration

import PaperLib.Probability.StochasticApproximation.Storm

/-!
# Compositional Ada-STORM: `L²` Adaptedness Tower and Integrability

`L²` pushforward helpers, adaptedness and `L²` tower (`compositionalStorm_measurable_L2`),
step-size integrability, and `L²` error regularity (`compositionalStorm_errors_L2`) for
Compositional STORM (`arXiv:2406.01959v1`, Section 4 and Appendix C).

## Main declarations

* `Papers.arxiv_2406_01959.compositionalStorm_measurable_L2`: adaptedness and `L²` tower for
  `x_t, u_t, v_t, η_t` across `compositionalFiltration` and `compositionalInnerFiltration`.
* `Papers.arxiv_2406_01959.compositionalStorm_eta_integrable`,
  `Papers.arxiv_2406_01959.compositionalStorm_eta_pow_mul_norm_sq_integrable`,
  `Papers.arxiv_2406_01959.compositionalStorm_errors_L2`: step-size weighted integrability and
  `L²` regularity of `u_k - g(x_k)`, `v_k - G_k`, and `v_k - ∇F(x_k)`.
-/

@[expose] public section

noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory TopologicalSpace
open scoped ENNReal NNReal MeasureTheory ProbabilityTheory RealInnerProductSpace

namespace Papers.arxiv_2406_01959

section L2Tower

variable {H₁ H₂ Ξ Ζ : Type*} [mΞ : MeasurableSpace Ξ] [mΖ : MeasurableSpace Ζ]
  {μ : Measure Ξ} {ν : Measure Ζ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
  [MeasurableSpace H₁] [BorelSpace H₁] [SecondCountableTopology H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]
  [MeasurableSpace H₂] [BorelSpace H₂] [SecondCountableTopology H₂]

private lemma memLp_gEst_comp {Ω : Type*} {m mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] (prob : CompositionalStormMomentProblem H₁ H₂ Ξ Ζ μ ν) (hm : m ≤ mΩ)
    {X : Ω → H₁} {Z : Ω → Ζ} (hX_meas : Measurable[m] X) (hX_L2 : MemLp X 2 P)
    (hZ_meas : Measurable Z) (hZ_map : P.map Z = ν)
    (hind : Indep (mΖ.comap Z) m P) :
    MemLp (fun ω ↦ prob.gEst (X ω) (Z ω)) 2 P := by
  let M_bd : H₁ → ℝ := fun a ↦ 2 * prob.σ ^ 2 + 4 * ‖prob.g 0‖ ^ 2 + 4 * prob.C ^ 2 * ‖a‖ ^ 2
  have hφ := stronglyMeasurable_uncurry_of_continuous_of_stronglyMeasurable
    prob.hGEst_cont prob.hGEst_meas
  have hφ_int : ∀ a : H₁, Integrable (fun z ↦ ‖prob.gEst a z‖ ^ 2) (P.map Z) := fun a ↦ by
    rw [hZ_map]; exact (prob.hGEst_L2 a).integrable_norm_pow (by norm_num)
  have hφ_bd : ∀ a : H₁, ∫ z, ‖prob.gEst a z‖ ^ 2 ∂(P.map Z) ≤ M_bd a := fun a ↦ by
    rw [hZ_map]
    have hpt : ∀ z, ‖prob.gEst a z‖ ^ 2 ≤
        2 * ‖prob.gEst a z - prob.g a‖ ^ 2 + 2 * ‖prob.g a‖ ^ 2 := fun z ↦ by
      have htri : ‖prob.gEst a z‖ ≤ ‖prob.gEst a z - prob.g a‖ + ‖prob.g a‖ := by
        simpa only [sub_add_cancel] using norm_add_le (prob.gEst a z - prob.g a) (prob.g a)
      have hsq := pow_le_pow_left₀ (norm_nonneg _) htri 2
      nlinarith [sq_nonneg (‖prob.gEst a z - prob.g a‖ - ‖prob.g a‖)]
    have hv_int : Integrable (fun z ↦ ‖prob.gEst a z - prob.g a‖ ^ 2) ν :=
      ((prob.hGEst_L2 a).sub (memLp_const (prob.g a))).integrable_norm_pow (by norm_num)
    have hrhs : Integrable (fun z ↦ 2 * ‖prob.gEst a z - prob.g a‖ ^ 2 + 2 * ‖prob.g a‖ ^ 2) ν :=
      (hv_int.const_mul 2).add (integrable_const _)
    have hint_le := integral_mono ((prob.hGEst_L2 a).integrable_norm_pow (by norm_num)) hrhs hpt
    rw [integral_add (hv_int.const_mul 2) (integrable_const _), integral_const_mul,
      integral_const, probReal_univ, one_smul] at hint_le
    have h1 := prob.norm_g_sub_le a 0; rw [sub_zero] at h1
    have h2 : ‖prob.g a‖ ≤ ‖prob.g 0‖ + prob.C * ‖a‖ :=
      (norm_le_insert' (prob.g a) (prob.g 0)).trans (by linarith)
    have hsq := pow_le_pow_left₀ (norm_nonneg _) h2 2
    nlinarith [sq_nonneg (‖prob.g 0‖ - prob.C * ‖a‖), prob.hGEst_var a]
  exact ProbabilityTheory.memLp_two_comp_prodMk_of_indep hm hX_meas hZ_meas hind hφ hφ_int hφ_bd
    (fun a ↦ by dsimp only [M_bd]; positivity)
    ((integrable_const (2 * prob.σ ^ 2 + 4 * ‖prob.g 0‖ ^ 2)).add
      ((hX_L2.integrable_norm_pow (by norm_num)).const_mul (4 * prob.C ^ 2)))

private lemma memLp_hEst_comp {Ω : Type*} {m mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] (prob : CompositionalStormMomentProblem H₁ H₂ Ξ Ζ μ ν) (hm : m ≤ mΩ)
    {X : Ω → H₁ × H₂} {Z : Ω → Ξ × Ζ} (hX_meas : Measurable[m] X)
    (hZ_meas : Measurable Z) (hZ_map : P.map Z = μ.prod ν)
    (hind : Indep ((mΞ.prod mΖ).comap Z) m P) :
    MemLp (fun ω ↦ (prob.dgEst (X ω).1 (Z ω).2).adjoint (prob.gradfEst (X ω).2 (Z ω).1)) 2 P :=
  ProbabilityTheory.memLp_two_comp_prodMk_of_indep hm hX_meas hZ_meas hind
    (φ := fun q : H₁ × H₂ ↦ fun p : Ξ × Ζ ↦
      (prob.dgEst q.1 p.2).adjoint (prob.gradfEst q.2 p.1))
    (stronglyMeasurable_uncurry_of_continuous_of_stronglyMeasurable
      (compositional_hEst_caratheodory prob).1 (compositional_hEst_caratheodory prob).2)
    (fun q ↦ by rw [hZ_map]; exact (compositional_hEst_sq_le prob q.1 q.2).1)
    (M := fun _ ↦ prob.C ^ 4)
    (fun q ↦ by rw [hZ_map]; exact (compositional_hEst_sq_le prob q.1 q.2).2)
    (fun _ ↦ pow_nonneg prob.hC_nonneg 4) (integrable_const _)

/-- Adaptedness and `L²` integrability tower for Compositional STORM iterates and estimators. -/
theorem compositionalStorm_measurable_L2 {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] (prob : CompositionalStormMomentProblem H₁ H₂ Ξ Ζ μ ν) {T : ℕ}
    (hT : 1 ≤ T) {α : ℝ} (hα : 0 ≤ α)
    {ζ_u0 ζ_v0 : Fin (adaStormB₀ T) → Ω → Ζ} {ξ₀ : Fin (adaStormB₀ T) → Ω → Ξ}
    {ζ_u ζ_v : ℕ → Ω → Ζ} {ξ : ℕ → Ω → Ξ}
    (hζu0_meas : ∀ i, Measurable (ζ_u0 i)) (hζv0_meas : ∀ i, Measurable (ζ_v0 i))
    (hξ0_meas : ∀ i, Measurable (ξ₀ i)) (hζu_meas : ∀ t, Measurable (ζ_u t))
    (hζv_meas : ∀ t, Measurable (ζ_v t)) (hξ_meas : ∀ t, Measurable (ξ t))
    (hζu0_map : ∀ i, P.map (ζ_u0 i) = ν) (hζv0_map : ∀ i, P.map (ζ_v0 i) = ν)
    (hξ0_map : ∀ i, P.map (ξ₀ i) = μ) (hζu_map : ∀ t, P.map (ζ_u t) = ν)
    (hζv_map : ∀ t, P.map (ζ_v t) = ν) (hξ_map : ∀ t, P.map (ξ t) = μ)
    (hIndep : iIndepFun (compositionalOracleStream ζ_u0 ζ_v0 ξ₀ ζ_u ζ_v ξ) P) :
    ∀ t : ℕ, ∀ k ≤ t,
      Measurable[compositionalFiltration ζ_u0 ζ_v0 ξ₀ ζ_u ζ_v ξ
        hζu0_meas hζv0_meas hξ0_meas hζu_meas hζv_meas hξ_meas k]
        (compositionalStormV prob.x₀ prob.gEst prob.dgEst prob.gradfEst
          T α ζ_u0 ζ_u ξ₀ ζ_v0 ξ ζ_v k) ∧
      Measurable[compositionalFiltration ζ_u0 ζ_v0 ξ₀ ζ_u ζ_v ξ
        hζu0_meas hζv0_meas hξ0_meas hζu_meas hζv_meas hξ_meas k]
        (compositionalStormX prob.x₀ prob.gEst prob.dgEst prob.gradfEst
          T α ζ_u0 ζ_u ξ₀ ζ_v0 ξ ζ_v k) ∧
      Measurable[compositionalFiltration ζ_u0 ζ_v0 ξ₀ ζ_u ζ_v ξ
        hζu0_meas hζv0_meas hξ0_meas hζu_meas hζv_meas hξ_meas k]
        (compositionalStormU prob.x₀ prob.gEst prob.dgEst prob.gradfEst
          T α ζ_u0 ζ_u ξ₀ ζ_v0 ξ ζ_v k) ∧
      Measurable[compositionalFiltration ζ_u0 ζ_v0 ξ₀ ζ_u ζ_v ξ
        hζu0_meas hζv0_meas hξ0_meas hζu_meas hζv_meas hξ_meas k]
        (compositionalStormX prob.x₀ prob.gEst prob.dgEst prob.gradfEst
          T α ζ_u0 ζ_u ξ₀ ζ_v0 ξ ζ_v (k + 1)) ∧
      Measurable[compositionalInnerFiltration ζ_u0 ζ_v0 ξ₀ ζ_u ζ_v ξ
        hζu0_meas hζv0_meas hξ0_meas hζu_meas hζv_meas hξ_meas k]
        (compositionalStormU prob.x₀ prob.gEst prob.dgEst prob.gradfEst
          T α ζ_u0 ζ_u ξ₀ ζ_v0 ξ ζ_v (k + 1)) ∧
      Measurable[compositionalFiltration ζ_u0 ζ_v0 ξ₀ ζ_u ζ_v ξ
        hζu0_meas hζv0_meas hξ0_meas hζu_meas hζv_meas hξ_meas k]
        (compositionalStormEta prob.x₀ prob.gEst prob.dgEst prob.gradfEst
          T α ζ_u0 ζ_u ξ₀ ζ_v0 ξ ζ_v k) ∧
      MemLp (compositionalStormV prob.x₀ prob.gEst prob.dgEst prob.gradfEst
        T α ζ_u0 ζ_u ξ₀ ζ_v0 ξ ζ_v k) 2 P ∧
      MemLp (compositionalStormX prob.x₀ prob.gEst prob.dgEst prob.gradfEst
        T α ζ_u0 ζ_u ξ₀ ζ_v0 ξ ζ_v k) 2 P ∧
      MemLp (compositionalStormU prob.x₀ prob.gEst prob.dgEst prob.gradfEst
        T α ζ_u0 ζ_u ξ₀ ζ_v0 ξ ζ_v k) 2 P ∧
      MemLp (compositionalStormX prob.x₀ prob.gEst prob.dgEst prob.gradfEst
        T α ζ_u0 ζ_u ξ₀ ζ_v0 ξ ζ_v (k + 1)) 2 P ∧
      MemLp (compositionalStormU prob.x₀ prob.gEst prob.dgEst prob.gradfEst
        T α ζ_u0 ζ_u ξ₀ ζ_v0 ξ ζ_v (k + 1)) 2 P := by
  let ℱ := compositionalFiltration ζ_u0 ζ_v0 ξ₀ ζ_u ζ_v ξ
    hζu0_meas hζv0_meas hξ0_meas hζu_meas hζv_meas hξ_meas
  let 𝒢 := compositionalInnerFiltration ζ_u0 ζ_v0 ξ₀ ζ_u ζ_v ξ
    hζu0_meas hζv0_meas hξ0_meas hζu_meas hζv_meas hξ_meas
  let x := compositionalStormX prob.x₀ prob.gEst prob.dgEst prob.gradfEst
    T α ζ_u0 ζ_u ξ₀ ζ_v0 ξ ζ_v
  let u := compositionalStormU prob.x₀ prob.gEst prob.dgEst prob.gradfEst
    T α ζ_u0 ζ_u ξ₀ ζ_v0 ξ ζ_v
  let v := compositionalStormV prob.x₀ prob.gEst prob.dgEst prob.gradfEst
    T α ζ_u0 ζ_u ξ₀ ζ_v0 ξ ζ_v
  let η := compositionalStormEta prob.x₀ prob.gEst prob.dgEst prob.gradfEst
    T α ζ_u0 ζ_u ξ₀ ζ_v0 ξ ζ_v
  let mFam := compositionalSigmaFam (Ξ := Ξ) (Ζ := Ζ) ζ_u0 ζ_v0 ξ₀ ζ_u ζ_v ξ
  have hmFam_le := compositionalSigmaFam_le hζu0_meas hζv0_meas hξ0_meas hζu_meas hζv_meas hξ_meas
  have hiIndep := compositional_iIndep (Ξ := Ξ) (Ζ := Ζ) hIndep
  have hη_meas_of : ∀ k, (∀ j ≤ k, Measurable[ℱ j] (v j)) → Measurable[ℱ k] (η k) := by
    intro k hvj; let : MeasurableSpace Ω := ℱ k
    let S : Ω → ℝ := fun ω ↦ ∑ i ∈ Finset.range (k + 1), ‖v i ω‖ ^ 2
    have hS : Measurable[ℱ k] S := Finset.measurable_sum _ fun i hi ↦
      ((hvj i (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi))).mono
        (ℱ.mono (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi))) le_rfl).norm.pow_const 2
    rw [show η k = fun ω ↦ if S ω ≤ adaStormM T then (adaStormM T)⁻¹
        else adaStormM T ^ (-(1 - α)) * (S ω) ^ (-α) from funext fun ω ↦ by
      dsimp only [η]; rw [compositionalStormEta_def, Optimization.adaptiveClippedStep_def]]
    exact Measurable.ite (measurableSet_le hS measurable_const) measurable_const
      (measurable_const.mul (hS.pow_const (-α)))
  have hη_L2_smul : ∀ k, Measurable[ℱ k] (η k) → MemLp (v k) 2 P →
      MemLp (fun ω ↦ η k ω • v k ω) 2 P := fun k hηk hvk ↦ by
    refine (hvk.norm.const_mul (adaStormM T)⁻¹).mono'
      ((hηk.mono (ℱ.le k) le_rfl).stronglyMeasurable.aestronglyMeasurable.smul
        hvk.aestronglyMeasurable) (Eventually.of_forall fun ω ↦ ?_)
    rw [norm_smul, Real.norm_of_nonneg (compositionalStormEta_nonneg hT _ _ _ _ _ _ _ _ _ _ _ _ _)]
    exact mul_le_mul_of_nonneg_right
      (compositionalStormEta_le_inv hT hα _ _ _ _ _ _ _ _ _ _ _ _) (norm_nonneg _)
  have hgEst_joint : Measurable (Function.uncurry prob.gEst) :=
    (stronglyMeasurable_uncurry_of_continuous_of_stronglyMeasurable
      prob.hGEst_cont prob.hGEst_meas).measurable
  have hhEst_joint : Measurable (Function.uncurry
      (fun q : H₁ × H₂ ↦ fun p : Ξ × Ζ ↦
        (prob.dgEst q.1 p.2).adjoint (prob.gradfEst q.2 p.1))) :=
    (stronglyMeasurable_uncurry_of_continuous_of_stronglyMeasurable
      (compositional_hEst_caratheodory prob).1
      (compositional_hEst_caratheodory prob).2).measurable
  have hu_step_meas_L2 : ∀ k, Measurable[ℱ k] (x k) → Measurable[ℱ k] (u k) →
      Measurable[ℱ k] (x (k + 1)) → MemLp (x k) 2 P → MemLp (u k) 2 P → MemLp (x (k + 1)) 2 P →
      Measurable[𝒢 k] (u (k + 1)) ∧ MemLp (u (k + 1)) 2 P := by
    intro k hxk huk hxk1 hxk_L2 huk_L2 hxk1_L2
    have hueq : u (k + 1) = fun ω ↦ (1 - adaStormBeta T) • u k ω +
        prob.gEst (x (k + 1) ω) (ζ_u k ω) -
        (1 - adaStormBeta T) • prob.gEst (x k ω) (ζ_u k ω) :=
      funext fun ω ↦ compositionalStormU_succ _ _ _ _ _ _ _ _ _ _ _ _ k ω
    have hxk_G : Measurable[𝒢 k] (x k) := hxk.mono le_sup_left le_rfl
    have huk_G : Measurable[𝒢 k] (u k) := huk.mono le_sup_left le_rfl
    have hxk1_G : Measurable[𝒢 k] (x (k + 1)) := hxk1.mono le_sup_left le_rfl
    have hζuk_G : Measurable[𝒢 k] (ζ_u k) := Measurable.of_comap_le le_sup_right
    have hum1_meas : Measurable[𝒢 k] (u (k + 1)) := by
      let : MeasurableSpace Ω := 𝒢 k; rw [hueq]
      exact ((huk_G.const_smul _).add (hgEst_joint.comp (hxk1_G.prodMk hζuk_G))).sub
        ((hgEst_joint.comp (hxk_G.prodMk hζuk_G)).const_smul _)
    have hind_u := compositional_indep_zu hζu0_meas hζv0_meas hξ0_meas
      hζu_meas hζv_meas hξ_meas hIndep k
    have hg1_L2 := memLp_gEst_comp prob (ℱ.le k) hxk1 hxk1_L2 (hζu_meas k) (hζu_map k) hind_u
    have hg0_L2 := memLp_gEst_comp prob (ℱ.le k) hxk hxk_L2 (hζu_meas k) (hζu_map k) hind_u
    have hum1_L2 : MemLp (u (k + 1)) 2 P := by
      rw [hueq]
      exact ((huk_L2.const_smul (1 - adaStormBeta T)).add hg1_L2).sub
        (hg0_L2.const_smul (1 - adaStormBeta T))
    exact ⟨hum1_meas, hum1_L2⟩
  intro t; induction t with
  | zero =>
    intro k hk; obtain rfl := Nat.eq_zero_of_le_zero hk
    have hx0_eq : x 0 = fun _ ↦ prob.x₀ :=
      funext fun ω ↦ compositionalStormX_zero _ _ _ _ _ _ _ _ _ _ _ _ _
    have hu0_eq : u 0 = fun ω ↦ (adaStormB₀ T : ℝ)⁻¹ •
        ∑ i : Fin (adaStormB₀ T), prob.gEst prob.x₀ (ζ_u0 i ω) :=
      funext fun ω ↦ compositionalStormU_zero _ _ _ _ _ _ _ _ _ _ _ _ _
    have hv0_eq : v 0 = fun ω ↦ (adaStormB₀ T : ℝ)⁻¹ •
        ∑ i : Fin (adaStormB₀ T), (prob.dgEst prob.x₀ (ζ_v0 i ω)).adjoint
          (prob.gradfEst (u 0 ω) (ξ₀ i ω)) :=
      funext fun ω ↦ compositionalStormV_zero _ _ _ _ _ _ _ _ _ _ _ _ _
    have hx0_meas : Measurable[ℱ 0] (x 0) := by rw [hx0_eq]; exact measurable_const
    have hx0_L2 : MemLp (x 0) 2 P := by rw [hx0_eq]; exact memLp_const _
    have hu0_u0meas : Measurable[compositionalU0Sigma ζ_u0] (u 0) := by
      let : MeasurableSpace Ω := compositionalU0Sigma ζ_u0; rw [hu0_eq]
      exact measurable_const.smul (Finset.measurable_sum Finset.univ fun i _ ↦
        (prob.hGEst_meas prob.x₀).measurable.comp
          (Measurable.of_comap_le (le_iSup (fun j ↦ mΖ.comap (ζ_u0 j)) i)))
    have hu0_le_F0 : compositionalU0Sigma ζ_u0 ≤ ℱ 0 :=
      le_sup_of_le_left (le_sup_of_le_left (le_sup_of_le_left (le_sup_of_le_left
        (le_sup_of_le_left le_rfl))))
    have hu0_meas : Measurable[ℱ 0] (u 0) := hu0_u0meas.mono hu0_le_F0 le_rfl
    have hu0_L2 : MemLp (u 0) 2 P := by
      rw [hu0_eq]; refine MemLp.const_smul (memLp_finsetSum _ fun i _ ↦ ?_) _
      have hL2 : MemLp (prob.gEst prob.x₀) 2 (P.map (ζ_u0 i)) := by
        rw [hζu0_map i]; exact prob.hGEst_L2 prob.x₀
      exact (memLp_map_measure_iff hL2.aestronglyMeasurable (hζu0_meas i).aemeasurable).1 hL2
    have hv0_meas : Measurable[ℱ 0] (v 0) := by
      let : MeasurableSpace Ω := ℱ 0; rw [hv0_eq]
      refine measurable_const.smul (Finset.measurable_sum Finset.univ fun i _ ↦ ?_)
      have hξ0i : Measurable[ℱ 0] (ξ₀ i) := Measurable.of_comap_le
        (le_sup_of_le_left (le_sup_of_le_left (le_sup_of_le_left
          (le_sup_of_le_right (le_iSup (fun j ↦ mΞ.comap (ξ₀ j)) i)))))
      have hζv0i : Measurable[ℱ 0] (ζ_v0 i) := Measurable.of_comap_le
        (le_sup_of_le_left (le_sup_of_le_left (le_sup_of_le_left (le_sup_of_le_left
          (le_sup_of_le_right (le_iSup (fun j ↦ mΖ.comap (ζ_v0 j)) i))))))
      exact hhEst_joint.comp ((measurable_const.prodMk hu0_meas).prodMk (hξ0i.prodMk hζv0i))
    have hv0_L2 : MemLp (v 0) 2 P := by
      rw [hv0_eq]; refine MemLp.const_smul (memLp_finsetSum _ fun i _ ↦ ?_) _
      have hu0_le_mΩ : compositionalU0Sigma ζ_u0 ≤ mΩ :=
        iSup_le fun j ↦ (hζu0_meas j).comap_le
      have hind_i : Indep ((mΞ.prod mΖ).comap (fun ω ↦ (ξ₀ i ω, ζ_v0 i ω)))
          (compositionalU0Sigma ζ_u0) P := by
        let S : Set (CompositionalOracleIdx (adaStormB₀ T)) := {.xi0 i, .zv0 i}
        let U : Set (CompositionalOracleIdx (adaStormB₀ T)) := {k | ∃ j, k = .zu0 j}
        have hdisj : Disjoint S U := by
          rw [Set.disjoint_left]; rintro k (rfl | rfl) ⟨j, hj⟩ <;> cases hj
        have hind := ProbabilityTheory.indep_iSup_of_disjoint hmFam_le hiIndep hdisj
        have hS : (⨆ k ∈ S, mFam k) = (mΞ.prod mΖ).comap (fun ω ↦ (ξ₀ i ω, ζ_v0 i ω)) := by
          rw [MeasurableSpace.comap_prodMk]
          refine le_antisymm (iSup₂_le fun k hk ↦ ?_) (sup_le ?_ ?_)
          · rcases hk with rfl | rfl
            · exact le_sup_left
            · exact le_sup_right
          · exact le_iSup₂ (f := fun k (_ : k ∈ S) ↦ mFam k) (.xi0 i) (Or.inl rfl)
          · exact le_iSup₂ (f := fun k (_ : k ∈ S) ↦ mFam k) (.zv0 i) (Or.inr rfl)
        have hU : (⨆ k ∈ U, mFam k) = compositionalU0Sigma ζ_u0 := by
          refine le_antisymm (iSup₂_le fun k hk ↦ by
              obtain ⟨j, rfl⟩ := hk; exact le_iSup (fun r ↦ ‹MeasurableSpace Ζ›.comap (ζ_u0 r)) j)
            (iSup_le fun j ↦ le_iSup₂ (f := fun k (_ : k ∈ U) ↦ mFam k) (.zu0 j) ⟨j, rfl⟩)
        rwa [hS, hU] at hind
      have hmap_i : P.map (fun ω ↦ (ξ₀ i ω, ζ_v0 i ω)) = μ.prod ν := by
        have hindFun : IndepFun (ξ₀ i) (ζ_v0 i) P :=
          indepFun_iff_measure_inter_preimage_eq_mul.2 fun s t hs ht ↦
            (Indep_iff _ _ P).1 (hiIndep.indep (i := .xi0 i) (j := .zv0 i) (by simp))
              _ _ ⟨s, hs, rfl⟩ ⟨t, ht, rfl⟩
        rw [hindFun.map_prod_eq_prod_map_map (hξ0_meas i).aemeasurable
          (hζv0_meas i).aemeasurable, hξ0_map i, hζv0_map i]
      exact memLp_hEst_comp prob hu0_le_mΩ (measurable_const.prodMk hu0_u0meas)
        ((hξ0_meas i).prodMk (hζv0_meas i)) hmap_i hind_i
    have hη0_meas : Measurable[ℱ 0] (η 0) :=
      hη_meas_of 0 fun j hj ↦ (Nat.eq_zero_of_le_zero hj) ▸ hv0_meas
    have hx1_eq : x 1 = fun ω ↦ x 0 ω - η 0 ω • v 0 ω :=
      funext fun ω ↦ compositionalStormX_succ _ _ _ _ _ _ _ _ _ _ _ _ 0 ω
    have hx1_meas : Measurable[ℱ 0] (x 1) := by
      let : MeasurableSpace Ω := ℱ 0; rw [hx1_eq]; exact hx0_meas.sub (hη0_meas.smul hv0_meas)
    have hx1_L2 : MemLp (x 1) 2 P := hx1_eq ▸ hx0_L2.sub (hη_L2_smul 0 hη0_meas hv0_L2)
    obtain ⟨hu1_meas, hu1_L2⟩ := hu_step_meas_L2 0 hx0_meas hu0_meas hx1_meas hx0_L2 hu0_L2 hx1_L2
    exact ⟨hv0_meas, hx0_meas, hu0_meas, hx1_meas, hu1_meas, hη0_meas,
      hv0_L2, hx0_L2, hu0_L2, hx1_L2, hu1_L2⟩
  | succ m ih =>
    intro k hk; rcases eq_or_lt_of_le hk with rfl | hlt
    · obtain ⟨hvm_meas, hxm_meas, hum_meas, hxm1_meas_m, hum1_meas_G, _,
          hvm_L2, hxm_L2, hum_L2, hxm1_L2, hum1_L2⟩ := ih m le_rfl
      have hG_le_F : 𝒢 m ≤ ℱ (m + 1) := sup_le (ℱ.mono (Nat.le_succ m))
        (le_sup_of_le_left (le_sup_of_le_left (le_sup_of_le_right
          (le_iSup₂ (f := fun s (_ : s ∈ Set.Iio (m + 1)) ↦ ‹MeasurableSpace Ζ›.comap (ζ_u s)) m
            (Nat.lt_succ_self m)))))
      have hxm1_meas : Measurable[ℱ (m + 1)] (x (m + 1)) :=
        hxm1_meas_m.mono (ℱ.mono (Nat.le_succ m)) le_rfl
      have hum1_meas : Measurable[ℱ (m + 1)] (u (m + 1)) := hum1_meas_G.mono hG_le_F le_rfl
      have hvm_meas' : Measurable[ℱ (m + 1)] (v m) :=
        hvm_meas.mono (ℱ.mono (Nat.le_succ m)) le_rfl
      have hxm_G : Measurable[𝒢 m] (x m) := hxm_meas.mono le_sup_left le_rfl
      have hum_G : Measurable[𝒢 m] (u m) := hum_meas.mono le_sup_left le_rfl
      have hxm1_G : Measurable[𝒢 m] (x (m + 1)) := hxm1_meas_m.mono le_sup_left le_rfl
      have hξm_F : Measurable[ℱ (m + 1)] (ξ m) := Measurable.of_comap_le
        (le_sup_of_le_right
          (le_iSup₂ (f := fun s (_ : s ∈ Set.Iio (m + 1)) ↦ ‹MeasurableSpace Ξ›.comap (ξ s)) m
            (Nat.lt_succ_self m)))
      have hζvm_F : Measurable[ℱ (m + 1)] (ζ_v m) := Measurable.of_comap_le
        (le_sup_of_le_left (le_sup_of_le_right
          (le_iSup₂ (f := fun s (_ : s ∈ Set.Iio (m + 1)) ↦ ‹MeasurableSpace Ζ›.comap (ζ_v s)) m
            (Nat.lt_succ_self m))))
      have hxm_F : Measurable[ℱ (m + 1)] (x m) := hxm_meas.mono (ℱ.mono (Nat.le_succ m)) le_rfl
      have hum_F : Measurable[ℱ (m + 1)] (u m) := hum_meas.mono (ℱ.mono (Nat.le_succ m)) le_rfl
      have hveq : v (m + 1) = fun ω ↦ (1 - adaStormBeta T) • v m ω +
          (prob.dgEst (x (m + 1) ω) (ζ_v m ω)).adjoint (prob.gradfEst (u (m + 1) ω) (ξ m ω)) -
          (1 - adaStormBeta T) •
            (prob.dgEst (x m ω) (ζ_v m ω)).adjoint (prob.gradfEst (u m ω) (ξ m ω)) :=
        funext fun ω ↦ compositionalStormV_succ _ _ _ _ _ _ _ _ _ _ _ _ m ω
      have hvm1_meas : Measurable[ℱ (m + 1)] (v (m + 1)) := by
        let : MeasurableSpace Ω := ℱ (m + 1); rw [hveq]
        exact ((hvm_meas'.const_smul _).add
          (hhEst_joint.comp ((hxm1_meas.prodMk hum1_meas).prodMk (hξm_F.prodMk hζvm_F)))).sub
          ((hhEst_joint.comp ((hxm_F.prodMk hum_F).prodMk (hξm_F.prodMk hζvm_F))).const_smul _)
      have hind_v := compositional_indep_xi_zv hζu0_meas hζv0_meas hξ0_meas
        hζu_meas hζv_meas hξ_meas hIndep m
      have hmap_v := compositional_map_xi_zv hξ_meas hζv_meas hξ_map hζv_map hIndep m
      have hh1_L2 := memLp_hEst_comp prob (𝒢.le m) (hxm1_G.prodMk hum1_meas_G)
        ((hξ_meas m).prodMk (hζv_meas m)) hmap_v hind_v
      have hh0_L2 := memLp_hEst_comp prob (𝒢.le m) (hxm_G.prodMk hum_G)
        ((hξ_meas m).prodMk (hζv_meas m)) hmap_v hind_v
      have hvm1_L2 : MemLp (v (m + 1)) 2 P := by
        rw [hveq]; exact ((hvm_L2.const_smul _).add hh1_L2).sub (hh0_L2.const_smul _)
      have hηm1_meas : Measurable[ℱ (m + 1)] (η (m + 1)) := hη_meas_of (m + 1) fun j hj ↦ by
        rcases eq_or_lt_of_le hj with rfl | hjlt
        · exact hvm1_meas
        · exact (ih j (Nat.lt_succ_iff.1 hjlt)).1
      have hxeq : x (m + 2) = fun ω ↦ x (m + 1) ω - η (m + 1) ω • v (m + 1) ω :=
        funext fun ω ↦ compositionalStormX_succ _ _ _ _ _ _ _ _ _ _ _ _ (m + 1) ω
      have hxm2_meas : Measurable[ℱ (m + 1)] (x (m + 2)) := by
        let : MeasurableSpace Ω := ℱ (m + 1)
        rw [hxeq]; exact hxm1_meas.sub (hηm1_meas.smul hvm1_meas)
      have hxm2_L2 : MemLp (x (m + 2)) 2 P :=
        hxeq ▸ hxm1_L2.sub (hη_L2_smul (m + 1) hηm1_meas hvm1_L2)
      obtain ⟨hum2_meas, hum2_L2⟩ := hu_step_meas_L2 (m + 1)
        hxm1_meas hum1_meas hxm2_meas hxm1_L2 hum1_L2 hxm2_L2
      exact ⟨hvm1_meas, hxm1_meas, hum1_meas, hxm2_meas, hum2_meas, hηm1_meas,
        hvm1_L2, hxm1_L2, hum1_L2, hxm2_L2, hum2_L2⟩
    · exact ih k (Nat.lt_succ_iff.1 hlt)

section EtaHelpers

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  (prob : CompositionalStormMomentProblem H₁ H₂ Ξ Ζ μ ν) {T : ℕ} (hT : 1 ≤ T) {α : ℝ} (hα : 0 ≤ α)
  {ζ_u0 ζ_v0 : Fin (adaStormB₀ T) → Ω → Ζ} {ξ₀ : Fin (adaStormB₀ T) → Ω → Ξ}
  {ζ_u ζ_v : ℕ → Ω → Ζ} {ξ : ℕ → Ω → Ξ}
  (hζu0_meas : ∀ i, Measurable (ζ_u0 i)) (hζv0_meas : ∀ i, Measurable (ζ_v0 i))
  (hξ0_meas : ∀ i, Measurable (ξ₀ i)) (hζu_meas : ∀ t, Measurable (ζ_u t))
  (hζv_meas : ∀ t, Measurable (ζ_v t)) (hξ_meas : ∀ t, Measurable (ξ t))
  (hζu0_map : ∀ i, P.map (ζ_u0 i) = ν) (hζv0_map : ∀ i, P.map (ζ_v0 i) = ν)
  (hξ0_map : ∀ i, P.map (ξ₀ i) = μ) (hζu_map : ∀ t, P.map (ζ_u t) = ν)
  (hζv_map : ∀ t, P.map (ζ_v t) = ν) (hξ_map : ∀ t, P.map (ξ t) = μ)
  (hIndep : iIndepFun (compositionalOracleStream ζ_u0 ζ_v0 ξ₀ ζ_u ζ_v ξ) P)

include hT hα hζu0_meas hζv0_meas hξ0_meas hζu_meas hζv_meas hξ_meas
  hζu0_map hζv0_map hξ0_map hζu_map hζv_map hξ_map hIndep in
/-- Integrability of `η_k` in Compositional STORM. -/
theorem compositionalStorm_eta_integrable (k : ℕ) :
    Integrable (compositionalStormEta prob.x₀ prob.gEst prob.dgEst prob.gradfEst
      T α ζ_u0 ζ_u ξ₀ ζ_v0 ξ ζ_v k) P := by
  have hml := compositionalStorm_measurable_L2 prob hT hα hζu0_meas hζv0_meas hξ0_meas
    hζu_meas hζv_meas hξ_meas hζu0_map hζv0_map hξ0_map hζu_map hζv_map hξ_map hIndep k k le_rfl
  let ℱ := compositionalFiltration ζ_u0 ζ_v0 ξ₀ ζ_u ζ_v ξ
    hζu0_meas hζv0_meas hξ0_meas hζu_meas hζv_meas hξ_meas
  refine (integrable_const (adaStormM T)⁻¹).mono'
    ((hml.2.2.2.2.2.1.mono (ℱ.le k) le_rfl).stronglyMeasurable.aestronglyMeasurable)
    (Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (compositionalStormEta_nonneg hT _ _ _ _ _ _ _ _ _ _ _ _ _)]
  exact compositionalStormEta_le_inv hT hα _ _ _ _ _ _ _ _ _ _ _ _

include hT hα hζu0_meas hζv0_meas hξ0_meas hζu_meas hζv_meas hξ_meas
  hζu0_map hζv0_map hξ0_map hζu_map hζv_map hξ_map hIndep in
/-- Integrability of `η_j ^ p * ‖w‖ ^ 2` whenever `w ∈ L²(P)`. -/
theorem compositionalStorm_eta_pow_mul_norm_sq_integrable {E : Type*} [NormedAddCommGroup E]
    (j p : ℕ) {w : Ω → E} (hw : MemLp w 2 P) :
    Integrable (fun ω ↦ (compositionalStormEta prob.x₀ prob.gEst prob.dgEst prob.gradfEst
      T α ζ_u0 ζ_u ξ₀ ζ_v0 ξ ζ_v j ω) ^ p * ‖w ω‖ ^ 2) P := by
  have hml := compositionalStorm_measurable_L2 prob hT hα hζu0_meas hζv0_meas hξ0_meas
    hζu_meas hζv_meas hξ_meas hζu0_map hζv0_map hξ0_map hζu_map hζv_map hξ_map hIndep j j le_rfl
  let ℱ := compositionalFiltration ζ_u0 ζ_v0 ξ₀ ζ_u ζ_v ξ
    hζu0_meas hζv0_meas hξ0_meas hζu_meas hζv_meas hξ_meas
  refine ((hw.integrable_norm_pow (by norm_num)).const_mul ((adaStormM T)⁻¹ ^ p)).mono'
    ((((hml.2.2.2.2.2.1.mono (ℱ.le j) le_rfl).pow_const p).stronglyMeasurable.aestronglyMeasurable)
      |>.mul (hw.aestronglyMeasurable.norm.pow 2)) (Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg
    (compositionalStormEta_nonneg hT _ _ _ _ _ _ _ _ _ _ _ _ _) p) (sq_nonneg _))]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀
    (compositionalStormEta_nonneg hT _ _ _ _ _ _ _ _ _ _ _ _ _)
    (compositionalStormEta_le_inv hT hα _ _ _ _ _ _ _ _ _ _ _ _) p) (sq_nonneg _)

include hT hα hζu0_meas hζv0_meas hξ0_meas hζu_meas hζv_meas hξ_meas
  hζu0_map hζv0_map hξ0_map hζu_map hζv_map hξ_map hIndep in
/-- Square-integrability of `u_k - g(x_k)`, `v_k - (dg x_k)† (gradf u_k)`, and
`v_k - compositionalGrad dg gradf g (x_k)`. -/
theorem compositionalStorm_errors_L2 (k : ℕ) :
    MemLp (fun ω ↦ compositionalStormU prob.x₀ prob.gEst prob.dgEst prob.gradfEst
      T α ζ_u0 ζ_u ξ₀ ζ_v0 ξ ζ_v k ω -
      prob.g (compositionalStormX prob.x₀ prob.gEst prob.dgEst prob.gradfEst
        T α ζ_u0 ζ_u ξ₀ ζ_v0 ξ ζ_v k ω)) 2 P ∧
    MemLp (fun ω ↦ compositionalStormV prob.x₀ prob.gEst prob.dgEst prob.gradfEst
      T α ζ_u0 ζ_u ξ₀ ζ_v0 ξ ζ_v k ω -
      (prob.dg (compositionalStormX prob.x₀ prob.gEst prob.dgEst prob.gradfEst
        T α ζ_u0 ζ_u ξ₀ ζ_v0 ξ ζ_v k ω)).adjoint
        (prob.gradf (compositionalStormU prob.x₀ prob.gEst prob.dgEst prob.gradfEst
          T α ζ_u0 ζ_u ξ₀ ζ_v0 ξ ζ_v k ω))) 2 P ∧
    MemLp (fun ω ↦ compositionalStormV prob.x₀ prob.gEst prob.dgEst prob.gradfEst
      T α ζ_u0 ζ_u ξ₀ ζ_v0 ξ ζ_v k ω -
      compositionalGrad prob.dg prob.gradf prob.g
        (compositionalStormX prob.x₀ prob.gEst prob.dgEst prob.gradfEst
          T α ζ_u0 ζ_u ξ₀ ζ_v0 ξ ζ_v k ω)) 2 P := by
  let x := compositionalStormX prob.x₀ prob.gEst prob.dgEst prob.gradfEst
    T α ζ_u0 ζ_u ξ₀ ζ_v0 ξ ζ_v
  let u := compositionalStormU prob.x₀ prob.gEst prob.dgEst prob.gradfEst
    T α ζ_u0 ζ_u ξ₀ ζ_v0 ξ ζ_v
  let v := compositionalStormV prob.x₀ prob.gEst prob.dgEst prob.gradfEst
    T α ζ_u0 ζ_u ξ₀ ζ_v0 ξ ζ_v
  have hml := compositionalStorm_measurable_L2 prob hT hα hζu0_meas hζv0_meas hξ0_meas
    hζu_meas hζv_meas hξ_meas hζu0_map hζv0_map hξ0_map hζu_map hζv_map hξ_map hIndep k k le_rfl
  have hv_L2 := hml.2.2.2.2.2.2.1
  have hx_L2 := hml.2.2.2.2.2.2.2.1
  have hu_L2 := hml.2.2.2.2.2.2.2.2.1
  have hg_L2 : MemLp (fun ω ↦ prob.g (x k ω)) 2 P := by
    refine ((memLp_const ‖prob.g 0‖).add (hx_L2.norm.const_mul prob.C)).mono'
      (prob.continuous_g.comp_aestronglyMeasurable hx_L2.aestronglyMeasurable)
      (Eventually.of_forall fun ω ↦ ?_)
    have h1 := prob.norm_g_sub_le (x k ω) 0; rw [sub_zero] at h1
    change ‖prob.g (x k ω)‖ ≤ ‖prob.g 0‖ + prob.C * ‖x k ω‖
    linarith [norm_le_insert' (prob.g (x k ω)) (prob.g 0)]
  have hG_L2 : MemLp (fun ω ↦ (prob.dg (x k ω)).adjoint (prob.gradf (u k ω))) 2 P := by
    have hcont : Continuous (fun q : H₁ × H₂ ↦ (prob.dg q.1).adjoint (prob.gradf q.2)) :=
      ((ContinuousLinearMap.adjoint (𝕜 := ℝ) (E := H₁) (F := H₂)).continuous.comp
        (prob.continuous_dg.comp continuous_fst)).clm_apply
        (prob.continuous_gradf.comp continuous_snd)
    refine MemLp.of_bound
      (hcont.comp_aestronglyMeasurable
        (hx_L2.aestronglyMeasurable.prodMk hu_L2.aestronglyMeasurable))
      (prob.C ^ 2) (Eventually.of_forall fun ω ↦ ?_)
    refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
    rw [LinearIsometryEquiv.norm_map, sq]
    exact mul_le_mul (prob.norm_dg_le _) (prob.norm_gradf_le _) (norm_nonneg _) prob.hC_nonneg
  have hgradF_L2 : MemLp (fun ω ↦ compositionalGrad prob.dg prob.gradf prob.g (x k ω)) 2 P :=
    MemLp.of_bound
      (prob.continuous_compositionalGrad.comp_aestronglyMeasurable hx_L2.aestronglyMeasurable)
      (prob.C ^ 2) (Eventually.of_forall fun ω ↦ by
        rw [compositionalGrad_def]
        refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
        rw [LinearIsometryEquiv.norm_map, sq]
        exact mul_le_mul (prob.norm_dg_le _) (prob.norm_gradf_le _) (norm_nonneg _) prob.hC_nonneg)
  exact ⟨hu_L2.sub hg_L2, hv_L2.sub hG_L2, hv_L2.sub hgradF_L2⟩

end EtaHelpers

end L2Tower

end Papers.arxiv_2406_01959

end
