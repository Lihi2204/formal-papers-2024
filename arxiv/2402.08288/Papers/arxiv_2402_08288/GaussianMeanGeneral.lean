module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pedro Abdalla, Shahar Mendelson,
   "Covariance estimation with direction dependence accuracy", arXiv:2402.08288,
   https://arxiv.org/abs/2402.08288, DOI: https://doi.org/10.1007/s00440-025-01376-7. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2402.08288/README.md.
-/

public import Papers.arxiv_2402_08288.Defs
public import Papers.arxiv_2402_08288.GaussianMeanAux
public import Papers.arxiv_2402_08288.LowerBoundMinimax

import PaperLib.InformationTheory.KullbackLeibler.BinaryJeffreys
import PaperLib.InformationTheory.KullbackLeibler.MultivariateGaussian
import PaperLib.Probability.GaussianCorrelation.Anderson
import PaperLib.Statistics.Nonparametric.MinimaxLowerBound
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Matrix.Order
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Probability.Independence.Integration
import Papers.arxiv_2402_08288.LowerBoundAux
import Papers.arxiv_2402_08288.Spectral
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.Sqrt
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.Multivariate

/-!
# Gaussian Mean Lower Bounds

Formalizes Section 2.1 (`main.tex:450-484`) and Appendix (`main.tex:1482-1512`) of Abdalla &
Mendelson (`arXiv:2402.08288`):

* `lower_bound_gaussian_mean_general_norm_pointwise`, `lower_bound_gaussian_mean_general_norm`:
  Theorem `lemma:lower_bound_gaussianwidth_general_norm` on general symmetric bounded norms
  `‖·‖_T`.
* `lower_bound_gaussian_mean_ball_of_prior_risk`, `lower_bound_gaussian_mean_ball`:
  Corollary `cor:lower_bound_gaussianwidth_general_norm` for means restricted to the
  Euclidean ball `3 √(Tr(Σ)/N) B_2^d`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory InformationTheory Matrix Set
open scoped RealInnerProductSpace BigOperators ENNReal NNReal MatrixOrder Pointwise

namespace Papers.arxiv_2402_08288

private lemma probReal_le_one_aux {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] (s : Set α) : μ.real s ≤ 1 :=
  (measureReal_mono (Set.subset_univ s)).trans_eq probReal_univ

private lemma stdGaussian_eq_multivariateGaussian_one (ι : Type*) [Fintype ι] [DecidableEq ι] :
    stdGaussian (EuclideanSpace ℝ ι) =
      multivariateGaussian 0 (1 : Matrix ι ι ℝ) := by
  simp [TauCeti.Probability.multivariateGaussian_zero_eq_map_stdGaussian_sqrt]

private lemma cfc_sqrt_mul_transpose_self {d : ℕ} {S : Matrix (Fin d) (Fin d) ℝ}
    (hS : S.PosSemidef) :
    CFC.sqrt S * (CFC.sqrt S)ᵀ = S :=
  hS.sqrt_mul_transpose_sqrt

/-! ### 1. Gaussian Mean Estimation Lower Bound
(`lemma:lower_bound_gaussianwidth_general_norm`) -/

private lemma prior_anderson_supportNorm_le {d N : ℕ} (hN : 1 ≤ N)
    {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosSemidef)
    {T : Set (EuclideanSpace ℝ (Fin d))}
    (hT_bdd : Bornology.IsBounded T) (hT_sym : ∀ t ∈ T, -t ∈ T)
    (φ : (Fin N → EuclideanSpace ℝ (Fin d)) → ℝ → EuclideanSpace ℝ (Fin d))
    {δ rstar : ℝ} (hδ : δ < 1 / 4) (hφ : Measurable fun x ↦ φ x δ)
    (hint_le : ∫ μ, (Measure.pi fun _ : Fin N ↦ multivariateGaussian μ S).real
        {x | rstar ≤ supportNorm T (φ x δ - μ)}
      ∂(multivariateGaussian 0 ((1 / (N : ℝ)) • S)) ≤ δ) :
    (3 / 4 : ℝ) < (multivariateGaussian 0 ((1 / (2 * (N : ℝ))) • S)).real
      {w | supportNorm T w ≤ rstar} := by
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast hN
  have hsqrtN_pos : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr hN_pos
  let γ : Measure (EuclideanSpace ℝ (Fin d)) := stdGaussian (EuclideanSpace ℝ (Fin d))
  let Γ : Measure (Fin (N + 1) → EuclideanSpace ℝ (Fin d)) := Measure.pi fun _ ↦ γ
  set A : Matrix (Fin d) (Fin d) ℝ := CFC.sqrt S
  let u₀ : (Fin (N + 1) → EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin d) :=
    fun g ↦ (1 / Real.sqrt (N : ℝ)) • g 0
  let g_bar : (Fin (N + 1) → EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin d) :=
    fun g ↦ (1 / (N : ℝ)) • ∑ i : Fin N, g i.succ
  let ξ : (Fin (N + 1) → EuclideanSpace ℝ (Fin d)) → (Fin N → EuclideanSpace ℝ (Fin d)) :=
    fun g i ↦ u₀ g + g i.succ
  let η : (Fin (N + 1) → EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin d) :=
    fun g ↦ (1 / 2 : ℝ) • u₀ g - (1 / 2 : ℝ) • g_bar g
  let μ_rv : (Fin (N + 1) → EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin d) :=
    fun g ↦ A.toEuclideanLin (u₀ g)
  let G_rv : (Fin (N + 1) → EuclideanSpace ℝ (Fin d)) → (Fin N → EuclideanSpace ℝ (Fin d)) :=
    fun g i ↦ A.toEuclideanLin (ξ g i)
  let W_rv : (Fin (N + 1) → EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin d) :=
    fun g ↦ A.toEuclideanLin (η g)
  let Y : (Fin N → EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin d) :=
    fun z ↦ φ (fun i ↦ A.toEuclideanLin (z i)) δ -
      (1 / 2 : ℝ) • ((1 / (N : ℝ)) • ∑ i : Fin N, A.toEuclideanLin (z i))
  have hdecomp : ∀ g, φ (G_rv g) δ - μ_rv g = Y (ξ g) - W_rv g := by
    intro g
    have hsum_A : (1 / (N : ℝ)) • ∑ i : Fin N, A.toEuclideanLin (ξ g i) =
        A.toEuclideanLin (u₀ g) + A.toEuclideanLin (g_bar g) := by
      have h1 : (∑ i : Fin N, A.toEuclideanLin (u₀ g + g i.succ)) =
          (∑ _i : Fin N, A.toEuclideanLin (u₀ g)) + ∑ i : Fin N, A.toEuclideanLin (g i.succ) := by
        simp_rw [map_add, Finset.sum_add_distrib]
      rw [show (fun i ↦ A.toEuclideanLin (ξ g i)) = fun i ↦ A.toEuclideanLin (u₀ g + g i.succ)
        from rfl, h1, smul_add, Finset.sum_const, Finset.card_fin,
        ← Nat.cast_smul_eq_nsmul ℝ N, smul_smul,
        one_div_mul_cancel hN_pos.ne', one_smul, ← map_sum, ← map_smul]
    have hW_eq : W_rv g = (1 / 2 : ℝ) • A.toEuclideanLin (u₀ g) -
        (1 / 2 : ℝ) • A.toEuclideanLin (g_bar g) := by
      simp only [W_rv, η, map_sub, map_smul]
    simp only [Y, G_rv, μ_rv, hsum_A, hW_eq, smul_add]
    module
  obtain ⟨R, hR⟩ := hT_bdd.subset_closedBall 0
  have hsub : T ⊆ Metric.closedBall 0 (max 0 R) :=
    hR.trans (Metric.closedBall_subset_closedBall (le_max_right 0 R))
  have hmeas_sup : Measurable (supportNorm T) :=
    (lipschitzWith_supportNorm_of_subset_closedBall (le_max_left 0 R) hsub).continuous.measurable
  have hA_meas : Measurable (A.toEuclideanLin) :=
    (A.toEuclideanLin.continuous_of_finiteDimensional).measurable
  -- Step 1: Average risk under joint law Γ is ≤ δ
  have hjoint_le : Γ.real {g | rstar ≤ supportNorm T (φ (G_rv g) δ - μ_rv g)} ≤ δ := by
    let mp := MeasureTheory.measurePreserving_piFinSuccAbove
      (fun _ : Fin (N + 1) ↦ γ) (0 : Fin (N + 1))
    let πN := Measure.pi (fun _ : Fin N ↦ γ)
    let E : Set (EuclideanSpace ℝ (Fin d) × (Fin N → EuclideanSpace ℝ (Fin d))) :=
      {p | rstar ≤ supportNorm T (φ (fun i ↦ A.toEuclideanLin ((1 / Real.sqrt (N : ℝ)) • p.1
        + p.2 i)) δ -
        A.toEuclideanLin ((1 / Real.sqrt (N : ℝ)) • p.1))}
    have hE_meas : MeasurableSet E := by
      have h1 : Measurable fun p : EuclideanSpace ℝ (Fin d) × (Fin N → EuclideanSpace ℝ (Fin d)) ↦
          φ (fun i ↦ A.toEuclideanLin ((1 / Real.sqrt (N : ℝ)) • p.1 + p.2 i)) δ -
            A.toEuclideanLin ((1 / Real.sqrt (N : ℝ)) • p.1) := by
        refine (hφ.comp (Measurable.of_eval fun i ↦ ?_)).sub
          (hA_meas.comp (measurable_fst.const_smul (1 / Real.sqrt (N : ℝ))))
        exact hA_meas.comp ((measurable_fst.const_smul (1 / Real.sqrt (N : ℝ))).add
          ((measurable_pi_apply i).comp measurable_snd))
      exact measurableSet_le measurable_const (hmeas_sup.comp h1)
    have hpre_E : (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (N + 1) ↦ EuclideanSpace ℝ
      (Fin d)) 0) ⁻¹' E =
        {g | rstar ≤ supportNorm T (φ (G_rv g) δ - μ_rv g)} := by
      ext g
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, E, G_rv, μ_rv, ξ, u₀,
        MeasurableEquiv.piFinSuccAbove_apply]
      rfl
    rw [← hpre_E, measureReal_def, mp.measure_preimage hE_meas.nullMeasurableSet,
      Measure.prod_apply hE_meas]
    let f_prior : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
      fun g₀ ↦ A.toEuclideanLin ((1 / Real.sqrt (N : ℝ)) • g₀)
    have hf_prior_meas : Measurable f_prior :=
      hA_meas.comp (measurable_id.const_smul (1 / Real.sqrt (N : ℝ)))
    have hprior_law : γ.map f_prior = multivariateGaussian 0 ((1 / (N : ℝ)) • S) := by
      have hstd : γ = multivariateGaussian 0 (1 : Matrix (Fin d) (Fin d) ℝ) :=
        stdGaussian_eq_multivariateGaussian_one (Fin d)
      have hlin : f_prior = ((1 / Real.sqrt (N : ℝ)) • A).toEuclideanLin := by
        ext g₀ i
        simp [f_prior, Matrix.toEuclideanLin, Matrix.toLpLin_apply]
      have haff := TauCeti.Probability.map_affine_multivariateGaussian
        (0 : EuclideanSpace ℝ (Fin d)) Matrix.PosDef.one.posSemidef ((1 / Real.sqrt (N : ℝ)) • A) 0
      have hcov_eq : ((1 / Real.sqrt (N : ℝ)) • A) * 1 * ((1 / Real.sqrt (N : ℝ)) • A)ᵀ =
          (1 / (N : ℝ)) • S := by
        rw [Matrix.mul_one, Matrix.smul_mul, Matrix.transpose_smul, Matrix.mul_smul, smul_smul]
        dsimp only [A]
        rw [cfc_sqrt_mul_transpose_self hS]
        congr 1
        have hsq : Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ) = (N : ℝ) :=
          Real.mul_self_sqrt hN_pos.le
        calc (1 / Real.sqrt (N : ℝ)) * (1 / Real.sqrt (N : ℝ))
            = 1 / (Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ)) := by ring
          _ = 1 / (N : ℝ) := by rw [hsq]
      simp only [add_zero, map_zero, hcov_eq] at haff
      rw [hlin, hstd, haff]
    have hlint : (∫⁻ g₀, πN {g_rest | (g₀, g_rest) ∈ E} ∂γ).toReal =
        ∫ g₀, (πN {g_rest | (g₀, g_rest) ∈ E}).toReal ∂γ := by
      rw [integral_toReal]
      · exact (measurable_measure_prodMk_left hE_meas).aemeasurable
      · exact .of_forall fun _ ↦ measure_lt_top _ _
    let E' : Set (EuclideanSpace ℝ (Fin d) × (Fin N → EuclideanSpace ℝ (Fin d))) :=
      {p | rstar ≤ supportNorm T (φ (fun i ↦ A.toEuclideanLin (p.2 i) + p.1) δ - p.1)}
    have hE'_meas : MeasurableSet E' := by
      have h1 : Measurable fun p : EuclideanSpace ℝ (Fin d) × (Fin N → EuclideanSpace ℝ (Fin d)) ↦
          φ (fun i ↦ A.toEuclideanLin (p.2 i) + p.1) δ - p.1 := by
        refine (hφ.comp (Measurable.of_eval fun i ↦ ?_)).sub measurable_fst
        exact (hA_meas.comp ((measurable_pi_apply i).comp measurable_snd)).add measurable_fst
      exact measurableSet_le measurable_const (hmeas_sup.comp h1)
    let F_inner : EuclideanSpace ℝ (Fin d) → ℝ := fun μ ↦ (πN {g_rest | (μ, g_rest) ∈ E'}).toReal
    have hF_meas : Measurable F_inner :=
      (measurable_measure_prodMk_left hE'_meas).ennreal_toReal
    have hinner_eq' : ∀ g₀ : EuclideanSpace ℝ (Fin d),
        (πN {g_rest | (g₀, g_rest) ∈ E}).toReal = F_inner (f_prior g₀) := by
      intro g₀
      dsimp only [F_inner, f_prior]
      congr 2
      ext g_rest
      simp only [E, E', Set.mem_ofPred_eq, map_add, add_comm]
    change (∫⁻ g₀, πN {g_rest | (g₀, g_rest) ∈ E} ∂γ).toReal ≤ δ
    rw [hlint]
    simp_rw [hinner_eq']
    have hmap_int : ∫ μ, F_inner μ ∂(γ.map f_prior) = ∫ g₀, F_inner (f_prior g₀) ∂γ :=
      integral_map hf_prior_meas.aemeasurable hF_meas.aestronglyMeasurable
    rw [← hmap_int, hprior_law]
    have hrew_hint : F_inner =
        fun μ ↦ (Measure.pi fun _ : Fin N ↦ multivariateGaussian μ S).real
          {x | rstar ≤ supportNorm T (φ x δ - μ)} := by
      ext μ
      dsimp only [F_inner, πN]
      have hmap_pi : (Measure.pi fun _ : Fin N ↦ γ).map
          (fun g_rest : Fin N → EuclideanSpace ℝ (Fin d) ↦
            fun i ↦ A.toEuclideanLin (g_rest i) + μ) =
          Measure.pi fun _ : Fin N ↦ multivariateGaussian μ S := by
        rw [Measure.pi_map_pi (f := fun _ : Fin N ↦ fun x ↦ A.toEuclideanLin x + μ)
          fun _ ↦ (hA_meas.add measurable_const).aemeasurable]
        congr 1; funext i
        have hstd : γ = multivariateGaussian 0 (1 : Matrix (Fin d) (Fin d) ℝ) :=
          stdGaussian_eq_multivariateGaussian_one (Fin d)
        have haff := TauCeti.Probability.map_affine_multivariateGaussian
          (0 : EuclideanSpace ℝ (Fin d)) Matrix.PosDef.one.posSemidef A μ
        simp only [map_zero, zero_add, Matrix.mul_one] at haff
        rw [show A * Aᵀ = S from cfc_sqrt_mul_transpose_self hS] at haff
        rw [hstd, haff]
      have hmeas_x : MeasurableSet {x | rstar ≤ supportNorm T (φ x δ - μ)} :=
        measurableSet_le measurable_const
          (hmeas_sup.comp ((hφ.sub measurable_const)))
      have hmeas_g : Measurable fun g_rest : Fin N → EuclideanSpace ℝ (Fin d) ↦
          fun i ↦ A.toEuclideanLin (g_rest i) + μ :=
        Measurable.of_eval fun i ↦ (hA_meas.comp (measurable_pi_apply i)).add measurable_const
      rw [measureReal_def, ← hmap_pi, Measure.map_apply hmeas_g hmeas_x]
      rfl
    rw [hrew_hint]
    exact hint_le
  -- Step 2: Complement event has probability > 3/4
  have hξ_meas : Measurable ξ := Measurable.of_eval fun i ↦
    ((measurable_pi_apply 0).const_smul (1 / Real.sqrt (N : ℝ))).add (measurable_pi_apply i.succ)
  have hmeas_err : MeasurableSet {g | rstar ≤ supportNorm T (φ (G_rv g) δ - μ_rv g)} := by
    have hG_meas : Measurable G_rv :=
      Measurable.of_eval fun i ↦ hA_meas.comp ((measurable_pi_apply i).comp hξ_meas)
    have hμ_meas : Measurable μ_rv :=
      hA_meas.comp ((measurable_pi_apply 0).const_smul (1 / Real.sqrt (N : ℝ)))
    exact measurableSet_le measurable_const (hmeas_sup.comp ((hφ.comp hG_meas).sub hμ_meas))
  have hgood_gt : (3 / 4 : ℝ) < Γ.real {g | supportNorm T (Y (ξ g) - W_rv g) ≤ rstar} := by
    have hcompl_eq : {g | rstar ≤ supportNorm T (φ (G_rv g) δ - μ_rv g)}ᶜ =
        {g | supportNorm T (φ (G_rv g) δ - μ_rv g) < rstar} := by
      ext g; simp [not_le]
    have hsub : {g | supportNorm T (φ (G_rv g) δ - μ_rv g) < rstar} ⊆
        {g | supportNorm T (Y (ξ g) - W_rv g) ≤ rstar} := by
      intro g hg
      simp only [Set.mem_ofPred_eq] at hg ⊢
      rw [← hdecomp g]
      exact hg.le
    have hc := measureReal_compl (μ := Γ) hmeas_err
    rw [probReal_univ, hcompl_eq] at hc
    have hgt1 : (3 / 4 : ℝ) < Γ.real {g | supportNorm T (φ (G_rv g) δ
      - μ_rv g) < rstar} := by linarith
    exact hgt1.trans_le (measureReal_mono hsub)
  -- Step 3: Independence of η and ξ and Gaussian law of W_rv = A η
  let ι := (_ : Fin (N + 1)) × Fin d
  let κ := Fin d ⊕ (Fin N × Fin d)
  let π_all := Measure.pi (fun _ : ι ↦ gaussianReal 0 1)
  let Ψ : (ι → ℝ) → (Fin (N + 1) → EuclideanSpace ℝ (Fin d)) :=
    fun z k ↦ WithLp.toLp 2 (fun a : Fin d ↦ z ⟨k, a⟩)
  have hΨ_meas : Measurable Ψ :=
    Measurable.of_eval fun k ↦
      (PiLp.continuous_toLp 2 (fun _ : Fin d ↦ ℝ)).measurable.comp
        (Measurable.of_eval fun a ↦ measurable_pi_apply (⟨k, a⟩ : ι))
  have hΨ_law : π_all.map Ψ = Γ := by
    have hmp := TauCeti.measurePreserving_piCurry
      (fun (k : Fin (N + 1)) (_ : Fin d) ↦ gaussianReal 0 1)
    have hpi_d : ∀ k : Fin (N + 1),
        (Measure.pi fun _ : Fin d ↦ gaussianReal 0 1).map
          (fun w : Fin d → ℝ ↦ WithLp.toLp 2 w) = γ := by
      intro k
      have hstd := ProbabilityTheory.stdGaussian_eq_map_pi_orthonormalBasis
        (EuclideanSpace.basisFun (Fin d) ℝ)
      have heq : (fun w : Fin d → ℝ ↦ ∑ i, w i • EuclideanSpace.basisFun (Fin d) ℝ i) =
          fun w : Fin d → ℝ ↦ WithLp.toLp 2 w := by
        ext w a
        simp [EuclideanSpace.basisFun_apply, Pi.single_apply]
      rw [show γ = stdGaussian (EuclideanSpace ℝ (Fin d)) from rfl, hstd, heq]
    have hmap_prod : (Measure.pi fun k : Fin (N + 1) ↦
        Measure.pi fun _ : Fin d ↦ gaussianReal 0 1).map
        (fun f : Fin (N + 1) → Fin d → ℝ ↦ fun k ↦ WithLp.toLp 2 (f k)) = Γ := by
      refine (Measure.pi_map_pi (f := fun (_ : Fin (N + 1)) (w : Fin d → ℝ) ↦ WithLp.toLp 2 w)
        fun _ ↦ (PiLp.continuous_toLp 2 (fun _ : Fin d ↦ ℝ)).measurable.aemeasurable).trans ?_
      congr 1; funext k; exact hpi_d k
    have hcomp_eq : Ψ = (fun f : Fin (N + 1) → Fin d → ℝ ↦ fun k ↦ WithLp.toLp 2 (f k)) ∘
        (MeasurableEquiv.piCurry (fun (_ : Fin (N + 1)) (_ : Fin d) ↦ ℝ)) := by
      ext z k a
      rfl
    have hf_meas : Measurable (fun f : Fin (N + 1) → Fin d → ℝ ↦ fun k ↦ WithLp.toLp 2 (f k)) :=
      Measurable.of_eval fun k ↦
        (PiLp.continuous_toLp 2 (fun _ : Fin d ↦ ℝ)).measurable.comp (measurable_pi_apply k)
    rw [hcomp_eq, ← Measure.map_map hf_meas (MeasurableEquiv.piCurry _).measurable,
      hmp.map_eq, hmap_prod]
  let L : Matrix κ ι ℝ := Matrix.of fun r c ↦ match r with
    | Sum.inl a => if a = c.2 then
        (if c.1 = 0 then (1 / 2) * (1 / Real.sqrt (N : ℝ)) else -(1 / 2) * (1 / (N : ℝ))) else 0
    | Sum.inr (i, a) => if a = c.2 then
        (if c.1 = 0 then 1 / Real.sqrt (N : ℝ) else if c.1 = i.succ then 1 else 0) else 0
  have hL_apply : ∀ (r : κ) (c : ι), L r c = match r with
    | Sum.inl a => if a = c.2 then
        (if c.1 = 0 then (1 / 2) * (1 / Real.sqrt (N : ℝ)) else -(1 / 2) * (1 / (N : ℝ))) else 0
    | Sum.inr (i, a) => if a = c.2 then
        (if c.1 = 0 then 1 / Real.sqrt (N : ℝ) else if c.1 = i.succ then 1 else 0) else 0 :=
    fun _ _ ↦ rfl
  have hL_off : (L * Lᵀ).submatrix Sum.inl Sum.inr = 0 := by
    ext a ⟨i, b⟩
    simp only [Matrix.submatrix_apply, Matrix.mul_apply, Matrix.transpose_apply,
      Matrix.zero_apply, hL_apply]
    dsimp only [ι]
    simp only [Fintype.sum_sigma, Fin.sum_univ_succ]
    by_cases hab : a = b
    · subst hab
      have hsum_d : ∀ (c₁ c₂ : ℝ),
          (∑ x : Fin d, (if a = x then c₁ else 0) * (if a = x then c₂ else 0)) = c₁ * c₂ := by
        intro c₁ c₂
        rw [Finset.sum_eq_single a]
        · simp
        · intro x _ hxa; simp [Ne.symm hxa]
        · intro hmem; exact absurd (Finset.mem_univ _) hmem
      simp only [↓reduceIte, Fin.succ_ne_zero]
      rw [hsum_d, Finset.sum_congr rfl fun j _ ↦ hsum_d (-(1 / 2) * (1 / (N : ℝ)))
        (if j.succ = i.succ then (1 : ℝ) else 0)]
      have hsum_j' : ∑ j : Fin N,
          (-(1 / 2) * (1 / (N : ℝ)) * (if j.succ = i.succ then (1 : ℝ) else 0)) =
          -(1 / 2) * (1 / (N : ℝ)) := by
        rw [Finset.sum_eq_single i]
        · simp
        · intro j _ hj
          have hne : j.succ ≠ i.succ := Fin.succ_injective N |>.ne hj
          simp [hne]
        · intro hmem; exact absurd (Finset.mem_univ _) hmem
      rw [hsum_j']
      have hsqN : Real.sqrt (N : ℝ) ^ 2 = (N : ℝ) := Real.sq_sqrt hN_pos.le
      field_simp [hN_pos.ne', hsqrtN_pos.ne']
      nlinarith [hsqN]
    · simp [hab]
  have hL_top : (L * Lᵀ).submatrix Sum.inl Sum.inl =
      (1 / (2 * (N : ℝ))) • (1 : Matrix (Fin d) (Fin d) ℝ) := by
    ext a b
    simp only [Matrix.submatrix_apply, Matrix.mul_apply, Matrix.transpose_apply,
      Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, hL_apply]
    dsimp only [ι]
    simp only [Fintype.sum_sigma, Fin.sum_univ_succ]
    by_cases hab : a = b
    · subst hab
      have hsum_d : ∀ c : ℝ, (∑ b : Fin d, (if a = b then c else 0) ^ 2) = c ^ 2 := by
        intro c
        rw [Finset.sum_eq_single a]
        · simp
        · intro b _ hba; simp [Ne.symm hba]
        · intro hmem; exact absurd (Finset.mem_univ _) hmem
      simp only [↓reduceIte, Fin.succ_ne_zero, ← sq, hsum_d, Finset.sum_const,
        Finset.card_fin, nsmul_eq_mul]
      have hsqN : Real.sqrt (N : ℝ) ^ 2 = (N : ℝ) := Real.sq_sqrt hN_pos.le
      field_simp [hN_pos.ne', hsqrtN_pos.ne']
      nlinarith [hsqN]
    · simp [hab]
  let b_all := EuclideanSpace.basisFun ι ℝ
  let Z_all : (ι → ℝ) → EuclideanSpace ℝ ι := fun z ↦ ∑ i, z i • b_all i
  have hZ_ofLp : ∀ (z : ι → ℝ) (c : ι), (Z_all z).ofLp c = z c := by
    intro z c
    simp only [Z_all, b_all, WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul, EuclideanSpace.basisFun_apply]
    rw [Finset.sum_eq_single c]
    · simp
    · intro b _ hbc; simp [Ne.symm hbc]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  have hlin_meas : Measurable (L.toEuclideanLin) :=
    (L.toEuclideanLin.continuous_of_finiteDimensional).measurable
  have hZ_meas : Measurable Z_all := by fun_prop
  have hZ_all_law : π_all.map Z_all = multivariateGaussian 0 (1 : Matrix ι ι ℝ) := by
    rw [← stdGaussian_eq_multivariateGaussian_one ι,
      ProbabilityTheory.stdGaussian_eq_map_pi_orthonormalBasis b_all]
  have hLZ_law : π_all.map (fun z ↦ L.toEuclideanLin (Z_all z)) =
      multivariateGaussian 0 (L * Lᵀ) := by
    rw [show (fun z ↦ L.toEuclideanLin (Z_all z)) = L.toEuclideanLin ∘ Z_all from rfl,
      ← Measure.map_map hlin_meas hZ_meas, hZ_all_law]
    have haff := TauCeti.Probability.map_affine_multivariateGaussian
      (0 : EuclideanSpace ℝ ι) Matrix.PosDef.one.posSemidef L 0
    simpa using haff
  have hLLT_psd : (L * Lᵀ).PosSemidef := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.posSemidef_self_mul_conjTranspose L
  have hind_prod := (TauCeti.Probability.indepFun_sumEquivProd_multivariateGaussian_iff
    (0 : EuclideanSpace ℝ κ) hLLT_psd).mpr hL_off
  have hind_z : IndepFun
      (fun z : ι → ℝ ↦ (EuclideanSpace.sumEquivProd (L.toEuclideanLin (Z_all z))).1)
      (fun z : ι → ℝ ↦ (EuclideanSpace.sumEquivProd (L.toEuclideanLin (Z_all z))).2) π_all := by
    rw [indepFun_iff_measure_inter_preimage_eq_mul]
    intro s t hs ht
    have hpre : ∀ u : Set (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin N × Fin d)),
        MeasurableSet u →
        π_all ((fun z ↦ EuclideanSpace.sumEquivProd (L.toEuclideanLin (Z_all z))) ⁻¹' u) =
          (multivariateGaussian 0 (L * Lᵀ)) (EuclideanSpace.sumEquivProd ⁻¹' u) := by
      intro u hu
      rw [← hLZ_law, show (fun z ↦ L.toEuclideanLin (Z_all z)) = L.toEuclideanLin ∘ Z_all
        from rfl, Measure.map_apply (hlin_meas.comp hZ_meas)
        (EuclideanSpace.sumEquivProd.continuous.measurable hu)]
      rfl
    have heq_inter :
        (fun z ↦ (EuclideanSpace.sumEquivProd (L.toEuclideanLin (Z_all z))).1) ⁻¹' s ∩
        (fun z ↦ (EuclideanSpace.sumEquivProd (L.toEuclideanLin (Z_all z))).2) ⁻¹' t =
        (fun z ↦ EuclideanSpace.sumEquivProd (L.toEuclideanLin (Z_all z))) ⁻¹' (s ×ˢ t) := rfl
    have hpre1 :
        π_all ((fun z ↦ (EuclideanSpace.sumEquivProd (L.toEuclideanLin (Z_all z))).1) ⁻¹' s) =
          (multivariateGaussian 0 (L * Lᵀ)) (EuclideanSpace.sumEquivProd ⁻¹' (s ×ˢ Set.univ)) := by
      rw [← hpre (s ×ˢ Set.univ) (hs.prod MeasurableSet.univ)]
      congr 1; ext z; simp
    have hpre2 :
        π_all ((fun z ↦ (EuclideanSpace.sumEquivProd (L.toEuclideanLin (Z_all z))).2) ⁻¹' t) =
          (multivariateGaussian 0 (L * Lᵀ)) (EuclideanSpace.sumEquivProd ⁻¹' (Set.univ ×ˢ t)) := by
      rw [← hpre (Set.univ ×ˢ t) (MeasurableSet.univ.prod ht)]
      congr 1; ext z; simp
    have hind_m := (indepFun_iff_measure_inter_preimage_eq_mul.mp hind_prod) s t hs ht
    have hm1 : (multivariateGaussian 0 (L * Lᵀ))
        ((fun x ↦ (EuclideanSpace.sumEquivProd x).1) ⁻¹' s) =
        (multivariateGaussian 0 (L * Lᵀ)) (EuclideanSpace.sumEquivProd ⁻¹' (s ×ˢ Set.univ)) := by
      congr 1; ext x; simp
    have hm2 : (multivariateGaussian 0 (L * Lᵀ))
        ((fun x ↦ (EuclideanSpace.sumEquivProd x).2) ⁻¹' t) =
        (multivariateGaussian 0 (L * Lᵀ)) (EuclideanSpace.sumEquivProd ⁻¹' (Set.univ ×ˢ t)) := by
      congr 1; ext x; simp
    rw [heq_inter, hpre (s ×ˢ t) (hs.prod ht), hpre1, hpre2, ← hm1, ← hm2]
    exact hind_m
  have hη_coord : ∀ z : ι → ℝ,
      η (Ψ z) = (EuclideanSpace.sumEquivProd (L.toEuclideanLin (Z_all z))).1 := by
    intro z
    ext a
    change ((1 / 2 : ℝ) • ((1 / Real.sqrt (N : ℝ)) • (Ψ z 0)) -
        (1 / 2 : ℝ) • ((1 / (N : ℝ)) • ∑ i : Fin N, (Ψ z i.succ))).ofLp a =
      ∑ c : ι, L (Sum.inl a) c * (Z_all z).ofLp c
    simp only [Ψ, WithLp.ofLp_sub, WithLp.ofLp_smul, Pi.sub_apply, Pi.smul_apply,
      smul_eq_mul, Finset.sum_apply, WithLp.ofLp_sum, hZ_ofLp, hL_apply]
    dsimp only [ι]
    simp only [Fintype.sum_sigma, Fin.sum_univ_succ, ↓reduceIte, Fin.succ_ne_zero]
    have hsum_b : ∀ (k : Fin (N + 1)) (c : ℝ),
        (∑ b : Fin d, (if a = b then c else 0) * z ⟨k, b⟩) = c * z ⟨k, a⟩ := by
      intro k c
      rw [Finset.sum_eq_single a]
      · simp
      · intro b _ hba; simp [Ne.symm hba]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    simp_rw [hsum_b, ← Finset.mul_sum]
    ring
  have hξ_coord : ∀ z : ι → ℝ,
      ξ (Ψ z) = fun i : Fin N ↦ WithLp.toLp 2 (fun a : Fin d ↦
        ((EuclideanSpace.sumEquivProd (L.toEuclideanLin (Z_all z))).2).ofLp (i, a)) := by
    intro z
    ext i a
    change (((1 / Real.sqrt (N : ℝ)) • (Ψ z 0)) + (Ψ z i.succ)).ofLp a =
      ∑ c : ι, L (Sum.inr (i, a)) c * (Z_all z).ofLp c
    simp only [Ψ, WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, hZ_ofLp, hL_apply]
    dsimp only [ι]
    simp only [Fintype.sum_sigma, Fin.sum_univ_succ, ↓reduceIte, Fin.succ_ne_zero]
    have hsum_b : ∀ (k : Fin (N + 1)) (c : ℝ),
        (∑ b : Fin d, (if a = b then c else 0) * z ⟨k, b⟩) = c * z ⟨k, a⟩ := by
      intro k c
      rw [Finset.sum_eq_single a]
      · simp
      · intro b _ hba; simp [Ne.symm hba]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    have hsum_j : ∑ j : Fin N,
        (∑ b : Fin d, (if a = b then (if j.succ = i.succ then (1 : ℝ) else 0) else 0) * z
          ⟨j.succ, b⟩) =
        z ⟨i.succ, a⟩ := by
      rw [Finset.sum_eq_single i]
      · simp only [↓reduceIte, hsum_b, one_mul]
      · intro j _ hj
        have hne : j.succ ≠ i.succ := Fin.succ_injective N |>.ne hj
        simp [hne]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    rw [hsum_b, hsum_j]
  let unpack : EuclideanSpace ℝ (Fin N × Fin d) → (Fin N → EuclideanSpace ℝ (Fin d)) :=
    fun v i ↦ WithLp.toLp 2 (fun a : Fin d ↦ v.ofLp (i, a))
  have hunpack_meas : Measurable unpack :=
    Measurable.of_eval fun i ↦
      (PiLp.continuous_toLp 2 (fun _ : Fin d ↦ ℝ)).measurable.comp
        (Measurable.of_eval fun a ↦ (continuous_apply (i, a)).measurable.comp
          (PiLp.continuous_ofLp 2 (fun _ : Fin N × Fin d ↦ ℝ)).measurable)
  have hη_meas : Measurable η := by
    dsimp only [η, u₀, g_bar]
    refine Measurable.sub ?_ ?_
    · exact ((measurable_pi_apply (0 : Fin (N + 1))).const_smul
        (1 / Real.sqrt (N : ℝ))).const_smul (1 / 2 : ℝ)
    · exact ((Finset.measurable_sum (s := Finset.univ)
        (f := fun (i : Fin N) (g : Fin (N + 1) → EuclideanSpace ℝ (Fin d)) ↦ g i.succ)
        fun i _ ↦ measurable_pi_apply i.succ).const_smul (1 / (N : ℝ))).const_smul (1 / 2 : ℝ)
  have hind_Γ : IndepFun η ξ Γ := by
    have hind_z' : IndepFun (fun z ↦ η (Ψ z)) (fun z ↦ ξ (Ψ z)) π_all := by
      have heq1 : (fun z ↦ η (Ψ z)) =
          fun z ↦ (EuclideanSpace.sumEquivProd (L.toEuclideanLin (Z_all z))).1 := funext hη_coord
      have heq2 : (fun z ↦ ξ (Ψ z)) =
          unpack ∘ (fun z ↦ (EuclideanSpace.sumEquivProd (L.toEuclideanLin (Z_all z))).2) :=
        funext hξ_coord
      rw [heq1, heq2]
      exact hind_z.comp measurable_id hunpack_meas
    rw [← hΨ_law, indepFun_iff_measure_inter_preimage_eq_mul]
    intro s t hs ht
    rw [Measure.map_apply hΨ_meas (hη_meas hs), Measure.map_apply hΨ_meas (hξ_meas ht),
      Measure.map_apply hΨ_meas ((hη_meas hs).inter (hξ_meas ht))]
    exact (indepFun_iff_measure_inter_preimage_eq_mul.mp hind_z') s t hs ht
  have hW_law : Γ.map W_rv = multivariateGaussian 0 ((1 / (2 * (N : ℝ))) • S) := by
    have hη_law : Γ.map η = multivariateGaussian 0 ((1 / (2 * (N : ℝ))) • (1 : Matrix (Fin d)
      (Fin d) ℝ)) := by
      have h1 : Γ.map η = π_all.map (fun z ↦ (EuclideanSpace.sumEquivProd (L.toEuclideanLin
        (Z_all z))).1) := by
        rw [← hΨ_law, Measure.map_map hη_meas hΨ_meas]
        congr 1; exact funext hη_coord
      rw [h1, show (fun z ↦ (EuclideanSpace.sumEquivProd (L.toEuclideanLin (Z_all z))).1) =
        (fun x ↦ (EuclideanSpace.sumEquivProd x).1) ∘ (L.toEuclideanLin ∘ Z_all) from rfl,
        ← Measure.map_map (EuclideanSpace.sumEquivProd (𝕜 := ℝ) (ι := Fin d)
        (κ := Fin N × Fin d)).continuous.fst.measurable (hlin_meas.comp hZ_meas)]
      dsimp only [Function.comp_def]
      let M_inl : Matrix (Fin d) κ ℝ := Matrix.of fun a r ↦ match r with
        | Sum.inl b => if a = b then 1 else 0
        | Sum.inr _ => 0
      have hM_inl_eq : (fun x : EuclideanSpace ℝ κ ↦ (EuclideanSpace.sumEquivProd x).1) =
          M_inl.toEuclideanLin := by
        ext x a
        change x.ofLp (Sum.inl a) = ∑ r : κ, M_inl a r * x.ofLp r
        rw [Fintype.sum_sum_type]
        simp only [M_inl, Matrix.of_apply, zero_mul, Finset.sum_const_zero, add_zero]
        rw [Finset.sum_eq_single a]
        · simp
        · intro b _ hba; simp [Ne.symm hba]
        · intro hmem; exact absurd (Finset.mem_univ _) hmem
      have hM_cov : M_inl * (L * Lᵀ) * M_inlᵀ =
          (1 / (2 * (N : ℝ))) • (1 : Matrix (Fin d) (Fin d) ℝ) := by
        rw [← hL_top]
        ext a b
        simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.submatrix_apply,
          M_inl, Matrix.of_apply]
        rw [Fintype.sum_sum_type]
        simp only [mul_zero, Finset.sum_const_zero, add_zero]
        rw [Finset.sum_eq_single b]
        · simp only [↓reduceIte, mul_one]
          rw [Fintype.sum_sum_type]
          simp only [zero_mul, Finset.sum_const_zero, add_zero]
          rw [Finset.sum_eq_single a]
          · simp
          · intro c _ hca; simp [Ne.symm hca]
          · intro hmem; exact absurd (Finset.mem_univ _) hmem
        · intro c _ hcb; simp [Ne.symm hcb]
        · intro hmem; exact absurd (Finset.mem_univ _) hmem
      rw [hLZ_law, hM_inl_eq]
      have haff1 := TauCeti.Probability.map_affine_multivariateGaussian
        (0 : EuclideanSpace ℝ κ) hLLT_psd M_inl 0
      simpa [hM_cov] using haff1
    rw [show W_rv = A.toEuclideanLin ∘ η from rfl, ← Measure.map_map hA_meas hη_meas, hη_law]
    have hI_psd : ((1 / (2 * (N : ℝ))) • (1 : Matrix (Fin d) (Fin d) ℝ)).PosSemidef := by
      have h1 : (1 : Matrix (Fin d) (Fin d) ℝ).PosDef := Matrix.PosDef.one
      exact h1.posSemidef.smul (by positivity)
    have haff := TauCeti.Probability.map_affine_multivariateGaussian
      (0 : EuclideanSpace ℝ (Fin d)) hI_psd A 0
    simp only [map_zero, add_zero, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one] at haff
    rw [show A * Aᵀ = S from cfc_sqrt_mul_transpose_self hS] at haff
    exact haff
  -- Step 4: Condition on Y(ξ) and apply Anderson's correlation inequality
  have hY_m : Measurable Y := by
    dsimp only [Y]
    refine (hφ.comp (Measurable.of_eval fun i ↦ hA_meas.comp (measurable_pi_apply i))).sub ?_
    exact ((Finset.measurable_sum (s := Finset.univ)
      (f := fun (i : Fin N) (z : Fin N → EuclideanSpace ℝ (Fin d)) ↦ A.toEuclideanLin (z i))
      fun i _ ↦ hA_meas.comp (measurable_pi_apply i)).const_smul (1 / (N : ℝ))).const_smul
      (1 / 2 : ℝ)
  have hY_meas : Measurable (fun g ↦ Y (ξ g)) := hY_m.comp hξ_meas
  have hind_WY : IndepFun W_rv (fun g ↦ Y (ξ g)) Γ := hind_Γ.comp hA_meas hY_m
  let K : Set (EuclideanSpace ℝ (Fin d)) := {w | supportNorm T w ≤ rstar}
  have hK_meas : MeasurableSet K := measurableSet_setOf_supportNorm_le hT_bdd rstar
  have hK_conv : Convex ℝ K := convex_setOf_supportNorm_le hT_bdd rstar
  have hK_sym : ∀ w ∈ K, -w ∈ K := by
    intro w hw
    simp only [K, Set.mem_ofPred_eq] at hw ⊢
    rwa [supportNorm_neg_of_symm hT_sym]
  let S_pair : Set (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :=
    {p | supportNorm T (p.2 - p.1) ≤ rstar}
  have hSpair_meas : MeasurableSet S_pair :=
    measurableSet_le (hmeas_sup.comp (measurable_snd.sub measurable_fst)) measurable_const
  have hW_meas : Measurable W_rv := hA_meas.comp hη_meas
  have hprod_law :=
    (indepFun_iff_map_prod_eq_prod_map_map hW_meas.aemeasurable hY_meas.aemeasurable).mp hind_WY
  have hpre_pair : (fun g ↦ (W_rv g, Y (ξ g))) ⁻¹' S_pair =
      {g | supportNorm T (Y (ξ g) - W_rv g) ≤ rstar} := rfl
  rw [← hpre_pair, measureReal_def, ← Measure.map_apply (hW_meas.prodMk hY_meas) hSpair_meas,
    hprod_law, Measure.prod_apply_symm hSpair_meas] at hgood_gt
  have handerson : ∀ y : EuclideanSpace ℝ (Fin d),
      (Γ.map W_rv) {w | (w, y) ∈ S_pair} ≤ (Γ.map W_rv) K := by
    intro y
    have hvadd : {w | (w, y) ∈ S_pair} = y +ᵥ K := by
      ext w
      simp only [S_pair, K, Set.mem_ofPred_eq, Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add]
      have hneg : supportNorm T (-y + w) = supportNorm T (y - w) := by
        rw [← supportNorm_neg_of_symm hT_sym (-y + w)]
        congr 1; abel
      rw [hneg]
    rw [hvadd, hW_law]
    exact multivariateGaussian_vadd_le_of_convex_symmetric ((1 / (2 * (N : ℝ))) • S)
      hK_meas hK_conv hK_sym y
  have hlint_le : ∫⁻ y, (Γ.map W_rv) {w | (w, y) ∈ S_pair} ∂(Γ.map (fun g ↦ Y (ξ g))) ≤
      (Γ.map W_rv) K := by
    calc ∫⁻ y, (Γ.map W_rv) {w | (w, y) ∈ S_pair} ∂(Γ.map (fun g ↦ Y (ξ g)))
        ≤ ∫⁻ _y, (Γ.map W_rv) K ∂(Γ.map (fun g ↦ Y (ξ g))) :=
          lintegral_mono handerson
      _ = (Γ.map W_rv) K * (Γ.map (fun g ↦ Y (ξ g))) Set.univ := lintegral_const _
      _ = (Γ.map W_rv) K := by simp
  have hfin_K : (Γ.map W_rv) K ≠ ⊤ := measure_ne_top _ _
  have hreal_le : (∫⁻ y, (Γ.map W_rv) {w | (w, y) ∈ S_pair} ∂(Γ.map (fun g ↦ Y (ξ g)))).toReal ≤
      (Γ.map W_rv).real K := by
    rw [measureReal_def]
    exact ENNReal.toReal_mono hfin_K hlint_le
  rw [← hW_law]
  exact hgood_gt.trans_le hreal_le

private lemma rstar_nonneg_of_risk_lt_one {d N : ℕ}
    {S : Matrix (Fin d) (Fin d) ℝ}
    {T : Set (EuclideanSpace ℝ (Fin d))}
    (hT_ne : T.Nonempty) (hT_bdd : Bornology.IsBounded T) (hT_sym : ∀ t ∈ T, -t ∈ T)
    (φ : (Fin N → EuclideanSpace ℝ (Fin d)) → ℝ → EuclideanSpace ℝ (Fin d))
    {δ rstar : ℝ} (hδ1 : δ < 1)
    (h_est : (Measure.pi fun _ : Fin N ↦ multivariateGaussian 0 S).real
      {x | rstar ≤ supportNorm T (φ x δ - 0)} ≤ δ) :
    0 ≤ rstar := by
  by_contra hneg
  push Not at hneg
  have huniv : {x : Fin N → EuclideanSpace ℝ (Fin d) |
      rstar ≤ supportNorm T (φ x δ - 0)} = Set.univ := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    have hnn := supportNorm_nonneg_of_origin_symm hT_ne hT_bdd hT_sym (φ x δ - 0)
    linarith
  rw [huniv, probReal_univ] at h_est
  linarith

private lemma lower_bound_gaussian_mean_dir_term {d N : ℕ} (hN : 1 ≤ N)
    {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosSemidef)
    {T : Set (EuclideanSpace ℝ (Fin d))}
    (hT_ne : T.Nonempty) (hT_bdd : Bornology.IsBounded T) (hT_sym : ∀ t ∈ T, -t ∈ T)
    (φ : (Fin N → EuclideanSpace ℝ (Fin d)) → ℝ → EuclideanSpace ℝ (Fin d))
    {δ rstar : ℝ} (hδ0 : 0 < δ) (hδ4 : δ < 1 / 4)
    (hφ : ∀ δ', 0 < δ' → δ' < 1 / 4 → Measurable fun x ↦ φ x δ')
    (h_est : ∀ (μ : EuclideanSpace ℝ (Fin d)) (δ' : ℝ), 0 < δ' → δ' < 1 / 4 →
      (Measure.pi fun _ : Fin N ↦ multivariateGaussian μ S).real
        {x | rstar ≤ supportNorm T (φ x δ' - μ)} ≤ δ')
    {t : EuclideanSpace ℝ (Fin d)} (ht : t ∈ T) :
    (1 / 2) * Real.sqrt (quadForm S t) * Real.sqrt (Real.log (1 / δ) / (N : ℝ)) ≤ rstar := by
  have hr_nn : 0 ≤ rstar :=
    rstar_nonneg_of_risk_lt_one hT_ne hT_bdd hT_sym φ (by linarith) (h_est 0 δ hδ0 hδ4)
  by_cases hq0 : quadForm S t ≤ 0
  · have hsq : Real.sqrt (quadForm S t) = 0 := Real.sqrt_eq_zero'.mpr hq0
    rw [hsq, mul_zero, zero_mul]
    exact hr_nn
  · push Not at hq0
    have hN_pos : (0 : ℝ) < N := by exact_mod_cast hN
    set A : Matrix (Fin d) (Fin d) ℝ := CFC.sqrt S
    have hA_herm : A.IsHermitian :=
      (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg S)).isHermitian
    have hAA : A * A = S := by
      calc A * A = A * Aᴴ := by rw [hA_herm.eq]
        _ = A * Aᵀ := by rw [Matrix.conjTranspose_eq_transpose_of_trivial]
        _ = S := hS.sqrt_mul_transpose_sqrt
    have hAt_sq : ‖A.toEuclideanLin t‖ ^ 2 = quadForm S t := by
      rw [quadForm_def, ← real_inner_self_eq_norm_sq]
      have hsym := Matrix.isSymmetric_toEuclideanLin_iff.mpr hA_herm
      calc ⟪A.toEuclideanLin t, A.toEuclideanLin t⟫
          = ⟪t, A.toEuclideanLin (A.toEuclideanLin t)⟫ := hsym t (A.toEuclideanLin t)
        _ = ⟪t, (A * A).toEuclideanLin t⟫ := by rw [toEuclideanLin_mul_apply]
        _ = ⟪t, S.toEuclideanLin t⟫ := by rw [hAA]
    have hAt_pos : 0 < ‖A.toEuclideanLin t‖ := by
      by_contra h0
      have h0' : ‖A.toEuclideanLin t‖ = 0 := le_antisymm (not_lt.mp h0) (norm_nonneg _)
      rw [h0', sq, mul_zero] at hAt_sq
      linarith
    set v : EuclideanSpace ℝ (Fin d) := (1 / ‖A.toEuclideanLin t‖) • (A.toEuclideanLin t)
    have hv_norm : ‖v‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (by positivity), one_div,
        inv_mul_cancel₀ hAt_pos.ne']
    set δ' : ℝ := min δ (1 / 32)
    have hδ'_pos : 0 < δ' := lt_min hδ0 (by norm_num)
    have hδ'_le_δ : δ' ≤ δ := min_le_left _ _
    have hδ'_lt4 : δ' < 1 / 4 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
    have hδ'_le32 : δ' ≤ 1 / 32 := min_le_right _ _
    have hlog'_pos : 0 < Real.log (1 / δ') := by
      refine Real.log_pos ?_
      rw [lt_div_iff₀ hδ'_pos]
      linarith
    set α : ℝ := Real.sqrt (Real.log (1 / δ') / ((N : ℝ) * quadForm S t))
    have hα_pos : 0 < α := Real.sqrt_pos.mpr (div_pos hlog'_pos (mul_pos hN_pos hq0))
    set μ₁ : EuclideanSpace ℝ (Fin d) := (α * ‖A.toEuclideanLin t‖) • (A.toEuclideanLin v)
    have hμ₁_eq : μ₁ = α • (S.toEuclideanLin t) := by
      have hAv : A.toEuclideanLin v = (1 / ‖A.toEuclideanLin t‖) • (S.toEuclideanLin t) := by
        simp only [v, map_smul]
        congr 1
        rw [← toEuclideanLin_mul_apply, hAA]
      rw [show μ₁ = (α * ‖A.toEuclideanLin t‖) • (A.toEuclideanLin v) from rfl, hAv, smul_smul]
      congr 1
      field_simp [hAt_pos.ne']
    have hsep_ge : α * quadForm S t ≤ supportNorm T (μ₁ - 0) := by
      rw [sub_zero, hμ₁_eq, supportNorm_def]
      have hbdd := bddAbove_inner_image_of_isBounded hT_bdd (α • S.toEuclideanLin t)
      have h1 : ⟪t, α • S.toEuclideanLin t⟫ ≤
          sSup ((fun s ↦ ⟪s, α • S.toEuclideanLin t⟫) '' T) :=
        le_csSup hbdd ⟨t, ht, rfl⟩
      rw [inner_smul_right, ← quadForm_def] at h1
      exact h1
    have hrate_eq : α * quadForm S t =
        Real.sqrt (quadForm S t) * Real.sqrt (Real.log (1 / δ') / (N : ℝ)) := by
      simp only [α]
      rw [show Real.log (1 / δ') / ((N : ℝ) * quadForm S t) =
        (Real.log (1 / δ') / (N : ℝ)) / quadForm S t by ring,
        Real.sqrt_div (by positivity)]
      have hsq : Real.sqrt (quadForm S t) * Real.sqrt (quadForm S t) = quadForm S t :=
        Real.mul_self_sqrt hq0.le
      have hpos : Real.sqrt (quadForm S t) ≠ 0 := (Real.sqrt_pos.mpr hq0).ne'
      calc Real.sqrt (Real.log (1 / δ') / (N : ℝ)) / Real.sqrt (quadForm S t) * quadForm S t
          = Real.sqrt (Real.log (1 / δ') / (N : ℝ)) / Real.sqrt (quadForm S t) *
              (Real.sqrt (quadForm S t) * Real.sqrt (quadForm S t)) := by rw [hsq]
        _ = Real.sqrt (Real.log (1 / δ') / (N : ℝ)) * Real.sqrt (quadForm S t) := by
            rw [← mul_assoc, div_mul_cancel₀ _ hpos]
        _ = Real.sqrt (quadForm S t) * Real.sqrt (Real.log (1 / δ') / (N : ℝ)) := mul_comm _ _
    have hlog_mono : Real.log (1 / δ) ≤ Real.log (1 / δ') := by
      refine Real.log_le_log (one_div_pos.mpr hδ0) ?_
      exact one_div_le_one_div_of_le hδ'_pos hδ'_le_δ
    have hbound_le : Real.sqrt (quadForm S t) * Real.sqrt (Real.log (1 / δ) / (N : ℝ)) ≤
        supportNorm T (μ₁ - 0) := by
      calc Real.sqrt (quadForm S t) * Real.sqrt (Real.log (1 / δ) / (N : ℝ))
          ≤ Real.sqrt (quadForm S t) * Real.sqrt (Real.log (1 / δ') / (N : ℝ)) := by
            gcongr
        _ = α * quadForm S t := hrate_eq.symm
        _ ≤ supportNorm T (μ₁ - 0) := hsep_ge
    by_contra hlt_r
    push Not at hlt_r
    have h2r_lt_sep : 2 * rstar < supportNorm T (μ₁ - 0) := by linarith
    set shift : EuclideanSpace ℝ (Fin d) := (α * ‖A.toEuclideanLin t‖) • v
    let Q₀ : Measure (Fin N → EuclideanSpace ℝ (Fin d)) :=
      Measure.pi fun _ : Fin N ↦ multivariateGaussian 0 (1 : Matrix (Fin d) (Fin d) ℝ)
    let Q₁ : Measure (Fin N → EuclideanSpace ℝ (Fin d)) :=
      Measure.pi fun _ : Fin N ↦ multivariateGaussian shift (1 : Matrix (Fin d) (Fin d) ℝ)
    let P₀ : Measure (Fin N → EuclideanSpace ℝ (Fin d)) :=
      Measure.pi fun _ : Fin N ↦ multivariateGaussian 0 S
    let P₁ : Measure (Fin N → EuclideanSpace ℝ (Fin d)) :=
      Measure.pi fun _ : Fin N ↦ multivariateGaussian μ₁ S
    have hA_meas : Measurable (A.toEuclideanLin) :=
      (A.toEuclideanLin.continuous_of_finiteDimensional).measurable
    let Φ : (Fin N → EuclideanSpace ℝ (Fin d)) → (Fin N → EuclideanSpace ℝ (Fin d)) :=
      fun z i ↦ A.toEuclideanLin (z i)
    have hΦ_meas : Measurable Φ :=
      Measurable.of_eval fun i ↦ hA_meas.comp (measurable_pi_apply i)
    have hQ₀_map : Q₀.map Φ = P₀ := by
      refine (Measure.pi_map_pi fun _ : Fin N ↦ hA_meas.aemeasurable).trans ?_
      congr 1; funext i
      have haff := TauCeti.Probability.map_affine_multivariateGaussian
        (0 : EuclideanSpace ℝ (Fin d)) Matrix.PosDef.one.posSemidef A 0
      simp only [map_zero, add_zero, Matrix.mul_one] at haff
      rwa [show A * Aᵀ = S from hS.sqrt_mul_transpose_sqrt] at haff
    have hQ₁_map : Q₁.map Φ = P₁ := by
      refine (Measure.pi_map_pi fun _ : Fin N ↦ hA_meas.aemeasurable).trans ?_
      congr 1; funext i
      have haff := TauCeti.Probability.map_affine_multivariateGaussian
        shift Matrix.PosDef.one.posSemidef A 0
      simp only [add_zero, Matrix.mul_one, shift, map_smul] at haff
      rwa [show A * Aᵀ = S from hS.sqrt_mul_transpose_sqrt] at haff
    obtain ⟨R, hR⟩ := hT_bdd.subset_closedBall 0
    have hsub : T ⊆ Metric.closedBall 0 (max 0 R) :=
      hR.trans (Metric.closedBall_subset_closedBall (le_max_right 0 R))
    have hmeas_sup : Measurable (supportNorm T) :=
      (lipschitzWith_supportNorm_of_subset_closedBall (le_max_left 0 R) hsub).continuous.measurable
    let E₀ : Set (Fin N → EuclideanSpace ℝ (Fin d)) :=
      {x | supportNorm T (φ x δ' - 0) < rstar}
    have hE₀_meas : MeasurableSet E₀ :=
      measurableSet_lt (hmeas_sup.comp ((hφ δ' hδ'_pos hδ'_lt4).sub measurable_const))
        measurable_const
    have hE₀_compl : E₀ᶜ = {x | rstar ≤ supportNorm T (φ x δ' - 0)} := by
      ext x; simp [E₀, not_lt]
    have hE₀_sub : E₀ ⊆ {x | rstar ≤ supportNorm T (φ x δ' - μ₁)} := by
      intro x hx
      simp only [E₀, Set.mem_ofPred_eq] at hx ⊢
      have htri : supportNorm T (μ₁ - 0) ≤
          supportNorm T (μ₁ - φ x δ') + supportNorm T (φ x δ' - 0) := by
        have heq : μ₁ - 0 = (μ₁ - φ x δ') + (φ x δ' - 0) := by abel
        rw [heq]
        exact supportNorm_add_le hT_ne hT_bdd _ _
      have hsym : supportNorm T (μ₁ - φ x δ') = supportNorm T (φ x δ' - μ₁) := by
        rw [← supportNorm_neg_of_symm hT_sym (φ x δ' - μ₁)]
        congr 1; abel
      rw [hsym] at htri
      linarith
    have hkl_same : klDiv (multivariateGaussian shift (1 : Matrix (Fin d) (Fin d) ℝ))
        (multivariateGaussian 0 (1 : Matrix (Fin d) (Fin d) ℝ)) ≠ ∞ :=
      klDiv_multivariateGaussian_ne_top Matrix.PosDef.one Matrix.PosDef.one
    have hkl_pi_fin : klDiv Q₁ Q₀ ≠ ∞ := by
      rw [klDiv_pi_const]
      exact ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) hkl_same
    have hkl_val : (klDiv Q₁ Q₀).toReal = (1 / 2) * Real.log (1 / δ') := by
      rw [klDiv_pi_const, ENNReal.toReal_mul, ENNReal.toReal_natCast, Fintype.card_fin,
        toReal_klDiv_multivariateGaussian_same_cov shift 0 Matrix.PosDef.one]
      have hone_inv : (1 : Matrix (Fin d) (Fin d) ℝ)⁻¹ = 1 := by simp
      rw [hone_inv, toEuclideanLin_one_apply, zero_sub, inner_neg_left, inner_neg_right,
        neg_neg, real_inner_self_eq_norm_sq]
      have hshift_sq : ‖shift‖ ^ 2 = α ^ 2 * quadForm S t := by
        simp only [shift, norm_smul, Real.norm_of_nonneg (mul_nonneg hα_pos.le (norm_nonneg _)),
          hv_norm, mul_one, mul_pow, hAt_sq]
      rw [hshift_sq]
      have hα_sq : α ^ 2 = Real.log (1 / δ') / ((N : ℝ) * quadForm S t) :=
        Real.sq_sqrt (by positivity)
      rw [hα_sq]
      field_simp [hN_pos.ne', hq0.ne']
    have hbh := one_sub_sqrt_one_sub_exp_le_measureReal_compl_add
      (μ := Q₁) (ν := Q₀) hkl_pi_fin (hΦ_meas hE₀_meas.compl)
    have hQ₀_compl : Q₀.real (Φ ⁻¹' E₀)ᶜ = P₀.real {x | rstar ≤ supportNorm T (φ x δ' - 0)} := by
      have hpre_c : (Φ ⁻¹' E₀)ᶜ = Φ ⁻¹' E₀ᶜ := rfl
      rw [hpre_c, measureReal_def, ← Measure.map_apply hΦ_meas (hE₀_meas.compl), hQ₀_map,
        hE₀_compl, ← measureReal_def]
    have hQ₁_ev : Q₁.real (Φ ⁻¹' E₀) ≤ P₁.real {x | rstar ≤ supportNorm T (φ x δ' - μ₁)} := by
      calc Q₁.real (Φ ⁻¹' E₀) = P₁.real E₀ := by
            rw [measureReal_def, ← Measure.map_apply hΦ_meas hE₀_meas, hQ₁_map, ← measureReal_def]
        _ ≤ P₁.real {x | rstar ≤ supportNorm T (φ x δ' - μ₁)} := measureReal_mono hE₀_sub
    have hsum_le : Q₁.real (Φ ⁻¹' E₀) + Q₀.real (Φ ⁻¹' E₀)ᶜ ≤ 2 * δ' := by
      have h0 := h_est 0 δ' hδ'_pos hδ'_lt4
      have h1 := hQ₁_ev.trans (h_est μ₁ δ' hδ'_pos hδ'_lt4)
      linarith
    have hlog4_lt : Real.log 4 < (1 / 2) * Real.log (1 / δ') := by
      have h16 : (16 : ℝ) < 1 / δ' := by
        rw [lt_div_iff₀ hδ'_pos]
        linarith
      have hlog16 : Real.log 16 < Real.log (1 / δ') := Real.log_lt_log (by norm_num) h16
      have h16_eq : Real.log 16 = 2 * Real.log 4 := by
        rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.log_pow]
        push_cast; ring
      linarith
    have hexp_gt : 4 * δ' < Real.exp (-(klDiv Q₁ Q₀).toReal) := by
      rw [hkl_val]
      have hle_log : (1 / 2) * Real.log (1 / δ') < Real.log (1 / (4 * δ')) := by
        have h4δ : (4 * δ' : ℝ) ≠ 0 := by positivity
        have h1 : Real.log (1 / (4 * δ')) = Real.log (1 / δ') - Real.log 4 := by
          rw [Real.log_div one_ne_zero h4δ, Real.log_one, zero_sub,
            Real.log_mul (by norm_num) hδ'_pos.ne', Real.log_div one_ne_zero hδ'_pos.ne',
            Real.log_one, zero_sub]
          ring
        linarith
      calc 4 * δ' = Real.exp (Real.log (4 * δ')) := (Real.exp_log (by positivity)).symm
        _ = Real.exp (-Real.log (1 / (4 * δ'))) := by
            have h4δ : (4 * δ' : ℝ) ≠ 0 := by positivity
            rw [Real.log_div one_ne_zero h4δ, Real.log_one, zero_sub, neg_neg]
        _ < Real.exp (-((1 / 2) * Real.log (1 / δ'))) :=
            Real.exp_lt_exp.mpr (by linarith)
    have hbh_gt : 2 * δ' < 1 - Real.sqrt (1 - Real.exp (-(klDiv Q₁ Q₀).toReal)) := by
      set y := Real.exp (-(klDiv Q₁ Q₀).toReal)
      have hy_nn : 0 ≤ y := Real.exp_nonneg _
      have hy_le1 : y ≤ 1 := by
        rw [Real.exp_le_one_iff]
        linarith [ENNReal.toReal_nonneg (a := klDiv Q₁ Q₀)]
      have hsqrt_le : Real.sqrt (1 - y) ≤ 1 - y / 2 := by
        have hsq : 1 - y ≤ (1 - y / 2) ^ 2 := by nlinarith
        nlinarith [Real.sqrt_nonneg (1 - y), Real.sq_sqrt (by linarith : 0 ≤ 1 - y)]
      linarith
    have hpre_eq1 : Q₁.real (Φ ⁻¹' E₀ᶜ)ᶜ = Q₁.real (Φ ⁻¹' E₀) := by
      rw [Set.preimage_compl, compl_compl]
    have hpre_eq2 : Q₀.real (Φ ⁻¹' E₀ᶜ) = Q₀.real (Φ ⁻¹' E₀)ᶜ := rfl
    rw [hpre_eq1, hpre_eq2] at hbh
    linarith

/-- Pointwise form of Theorem `lemma:lower_bound_gaussianwidth_general_norm`
(`main.tex:458-469`): for every `t ∈ T` and `0 < δ < 1 / 4`,
`gaussianMeanLowerConst * (√(tᵀ Σ t) √(log(1/δ)/N) + (1/√N) ℓ*(Σ^{1/2} T)) ≤ r*`. -/
theorem lower_bound_gaussian_mean_general_norm_pointwise {d N : ℕ} (hN : 1 ≤ N)
    {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosSemidef)
    {T : Set (EuclideanSpace ℝ (Fin d))}
    (hT_ne : T.Nonempty) (hT_bdd : Bornology.IsBounded T) (hT_sym : ∀ t ∈ T, -t ∈ T)
    (φ : (Fin N → EuclideanSpace ℝ (Fin d)) → ℝ → EuclideanSpace ℝ (Fin d))
    {rstar : ℝ}
    (hφ : ∀ δ, 0 < δ → δ < 1 / 4 → Measurable fun x ↦ φ x δ)
    (h_est : ∀ (μ : EuclideanSpace ℝ (Fin d)) (δ : ℝ), 0 < δ → δ < 1 / 4 →
      (Measure.pi fun _ : Fin N ↦ multivariateGaussian μ S).real
        {x | rstar ≤ supportNorm T (φ x δ - μ)} ≤ δ)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ4 : δ < 1 / 4)
    {t : EuclideanSpace ℝ (Fin d)} (ht : t ∈ T) :
    gaussianMeanLowerConst *
      (Real.sqrt (quadForm S t) * Real.sqrt (Real.log (1 / δ) / (N : ℝ)) +
        (1 / Real.sqrt (N : ℝ)) * gaussianMeanWidth ((CFC.sqrt S).toEuclideanLin '' T)) ≤
      rstar := by
  have hr_nn : 0 ≤ rstar :=
    rstar_nonneg_of_risk_lt_one hT_ne hT_bdd hT_sym φ (by linarith) (h_est 0 δ hδ0 hδ4)
  have h1 := lower_bound_gaussian_mean_dir_term hN hS hT_ne hT_bdd hT_sym φ hδ0 hδ4 hφ h_est ht
  set W := gaussianMeanWidth ((CFC.sqrt S).toEuclideanLin '' T)
  have h2 : (1 / (10 * Real.sqrt 2)) * ((1 / Real.sqrt (N : ℝ)) * W) ≤ rstar := by
    by_cases hW0 : W ≤ 0
    · have hnn : 0 ≤ (1 / (10 * Real.sqrt 2)) * (1 / Real.sqrt (N : ℝ)) := by positivity
      have hnp : (1 / (10 * Real.sqrt 2)) * ((1 / Real.sqrt (N : ℝ)) * W) ≤ 0 := by
        nlinarith
      linarith
    · push Not at hW0
      have hint_le : ∫ μ, (Measure.pi fun _ : Fin N ↦ multivariateGaussian μ S).real
          {x | rstar ≤ supportNorm T (φ x δ - μ)}
          ∂(multivariateGaussian 0 ((1 / (N : ℝ)) • S)) ≤ δ := by
        calc ∫ μ, (Measure.pi fun _ : Fin N ↦ multivariateGaussian μ S).real
              {x | rstar ≤ supportNorm T (φ x δ - μ)}
              ∂(multivariateGaussian 0 ((1 / (N : ℝ)) • S))
            ≤ ∫ _μ, δ ∂(multivariateGaussian 0 ((1 / (N : ℝ)) • S)) := by
              refine integral_mono_of_nonneg (.of_forall fun _ ↦ measureReal_nonneg)
                (integrable_const δ) (.of_forall fun μ ↦ h_est μ δ hδ0 hδ4)
          _ = δ := by simp
      have hand := prior_anderson_supportNorm_le hN hS hT_bdd hT_sym φ hδ4 (hφ δ hδ0 hδ4) hint_le
      have hN_pos : (0 : ℝ) < N := by exact_mod_cast hN
      have htail := tail_supportNorm_multivariateGaussian_gt hS hT_ne hT_bdd hT_sym
        (hW0 : 0 < gaussianMeanWidth ((CFC.sqrt S).toEuclideanLin '' T))
        (c := 1 / (2 * (N : ℝ))) (by positivity)
      let P := multivariateGaussian 0 ((1 / (2 * (N : ℝ))) • S)
      let E_le := {w : EuclideanSpace ℝ (Fin d) | supportNorm T w ≤ rstar}
      let E_ge := {w : EuclideanSpace ℝ (Fin d) |
        (1 / 10) * Real.sqrt (1 / (2 * (N : ℝ))) * W ≤ supportNorm T w}
      obtain ⟨R, hR⟩ := hT_bdd.subset_closedBall 0
      have hsub : T ⊆ Metric.closedBall 0 (max 0 R) :=
        hR.trans (Metric.closedBall_subset_closedBall (le_max_right 0 R))
      have hcont :=
        (lipschitzWith_supportNorm_of_subset_closedBall (le_max_left 0 R) hsub).continuous
      have hEle_meas : MeasurableSet E_le := (isClosed_le hcont continuous_const).measurableSet
      have hEge_meas : MeasurableSet E_ge := (isClosed_le continuous_const hcont).measurableSet
      have hinter_ne : (E_le ∩ E_ge).Nonempty := by
        by_contra hemp
        rw [Set.not_nonempty_iff_eq_empty] at hemp
        have hunion := measureReal_union (μ := P)
          (Set.disjoint_iff_inter_eq_empty.mpr hemp) hEge_meas
        have hle1 : P.real (E_le ∪ E_ge) ≤ 1 := probReal_le_one_aux P (E_le ∪ E_ge)
        linarith
      obtain ⟨w, hw_le, hw_ge⟩ := hinter_ne
      simp only [E_le, E_ge, Set.mem_ofPred_eq] at hw_le hw_ge
      have hsq_eq : (1 / 10) * Real.sqrt (1 / (2 * (N : ℝ))) * W =
          (1 / (10 * Real.sqrt 2)) * ((1 / Real.sqrt (N : ℝ)) * W) := by
        rw [Real.sqrt_div zero_le_one, Real.sqrt_one, Real.sqrt_mul (by norm_num)]
        ring
      linarith
  rw [gaussianMeanLowerConst_def]
  have h1' : (1 / (20 * Real.sqrt 2)) *
      (Real.sqrt (quadForm S t) * Real.sqrt (Real.log (1 / δ) / (N : ℝ))) ≤
      (1 / 2) * rstar := by
    have hnn : 0 ≤ Real.sqrt (quadForm S t) * Real.sqrt (Real.log (1 / δ) / (N : ℝ)) := by
      positivity
    have hsqrt2_ge1 : 1 ≤ Real.sqrt 2 := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_le_sqrt (by norm_num)
    have hconst : (1 / (20 * Real.sqrt 2) : ℝ) ≤ 1 / 4 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    have hstep : (1 / (20 * Real.sqrt 2)) *
        (Real.sqrt (quadForm S t) * Real.sqrt (Real.log (1 / δ) / (N : ℝ))) ≤
        (1 / 4) * (Real.sqrt (quadForm S t) * Real.sqrt (Real.log (1 / δ) / (N : ℝ))) :=
      mul_le_mul_of_nonneg_right hconst hnn
    linarith
  have h2' : (1 / (20 * Real.sqrt 2)) * ((1 / Real.sqrt (N : ℝ)) * W) ≤ (1 / 2) * rstar := by
    have heq : (1 / (20 * Real.sqrt 2)) * ((1 / Real.sqrt (N : ℝ)) * W) =
        (1 / 2) * ((1 / (10 * Real.sqrt 2)) * ((1 / Real.sqrt (N : ℝ)) * W)) := by ring
    rw [heq]
    linarith
  rw [mul_add]
  linarith

/-- Theorem `lemma:lower_bound_gaussianwidth_general_norm` (`main.tex:458-469`):
Gaussian mean estimation minimax lower bound in the general support norm `‖·‖_T`. -/
theorem lower_bound_gaussian_mean_general_norm {d N : ℕ} (hN : 1 ≤ N)
    {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosSemidef)
    {T : Set (EuclideanSpace ℝ (Fin d))}
    (hT_ne : T.Nonempty) (hT_bdd : Bornology.IsBounded T) (hT_sym : ∀ t ∈ T, -t ∈ T)
    (φ : (Fin N → EuclideanSpace ℝ (Fin d)) → ℝ → EuclideanSpace ℝ (Fin d))
    {rstar : ℝ}
    (hφ : ∀ δ, 0 < δ → δ < 1 / 4 → Measurable fun x ↦ φ x δ)
    (h_est : ∀ (μ : EuclideanSpace ℝ (Fin d)) (δ : ℝ), 0 < δ → δ < 1 / 4 →
      (Measure.pi fun _ : Fin N ↦ multivariateGaussian μ S).real
        {x | rstar ≤ supportNorm T (φ x δ - μ)} ≤ δ)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ4 : δ < 1 / 4) :
    gaussianMeanLowerConst *
      (sSup ((fun t ↦ Real.sqrt (quadForm S t)) '' T) * Real.sqrt (Real.log (1 / δ) / (N : ℝ)) +
        (1 / Real.sqrt (N : ℝ)) * gaussianMeanWidth ((CFC.sqrt S).toEuclideanLin '' T)) ≤
      rstar := by
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast hN
  have hlog_pos : 0 < Real.log (1 / δ) := by
    refine Real.log_pos ?_
    rw [lt_div_iff₀ hδ0]
    linarith
  have hsqrt_pos : 0 < Real.sqrt (Real.log (1 / δ) / (N : ℝ)) :=
    Real.sqrt_pos.mpr (div_pos hlog_pos hN_pos)
  set W := gaussianMeanWidth ((CFC.sqrt S).toEuclideanLin '' T)
  have hsup_le : sSup ((fun t ↦ Real.sqrt (quadForm S t)) '' T) ≤
      (rstar / gaussianMeanLowerConst - (1 / Real.sqrt (N : ℝ)) * W) /
        Real.sqrt (Real.log (1 / δ) / (N : ℝ)) := by
    refine csSup_le (hT_ne.image _) ?_
    rintro _ ⟨t, ht, rfl⟩
    rw [le_div_iff₀ hsqrt_pos, le_sub_iff_add_le, le_div_iff₀' gaussianMeanLowerConst_pos]
    exact lower_bound_gaussian_mean_general_norm_pointwise hN hS hT_ne hT_bdd hT_sym
      φ hφ h_est hδ0 hδ4 ht
  rw [le_div_iff₀ hsqrt_pos, le_sub_iff_add_le,
    le_div_iff₀' gaussianMeanLowerConst_pos] at hsup_le
  exact hsup_le

/-! ### 2. Ball-Restricted Gaussian Mean Lower Bound
(`cor:lower_bound_gaussianwidth_general_norm`) -/

/-- Ball-restricted Gaussian mean lower bound from average Bayes risk under `N(0, N⁻¹ Σ)`. -/
lemma lower_bound_gaussian_mean_ball_of_prior_risk {d N : ℕ} (hN : 1 ≤ N)
    {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosSemidef)
    (φ₀ : (Fin N → EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin d))
    {rstar δ₁ : ℝ} (hδ₁_lt4 : δ₁ < 1 / 4) (hr_nn : 0 ≤ rstar)
    (hφ₀ : Measurable φ₀)
    (hint_le : ∫ μ, (Measure.pi fun _ : Fin N ↦ multivariateGaussian μ S).real
      {x | rstar ≤ ‖φ₀ x - μ‖} ∂(multivariateGaussian 0 ((1 / (N : ℝ)) • S)) ≤ δ₁) :
    gaussianMeanBallConst * Real.sqrt (S.trace / (N : ℝ)) ≤ rstar := by
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast hN
  have hT_ne : (unitBall d).Nonempty :=
    ⟨0, by rw [mem_unitBall_iff, norm_zero]; exact zero_le_one⟩
  have hT_bdd : Bornology.IsBounded (unitBall d) :=
    Metric.isBounded_closedBall
  have hT_sym : ∀ t ∈ unitBall d, -t ∈ unitBall d := by
    intro t ht
    rw [mem_unitBall_iff] at ht ⊢
    rwa [norm_neg]
  by_cases htr0 : S.trace ≤ 0
  · have htr_eq : S.trace = 0 := le_antisymm htr0 hS.trace_nonneg
    rw [htr_eq, zero_div, Real.sqrt_zero, mul_zero]
    exact hr_nn
  · push Not at htr0
    have hint_sup : ∫ μ, (Measure.pi fun _ : Fin N ↦ multivariateGaussian μ S).real
        {x | rstar ≤ supportNorm (unitBall d) (φ₀ x - μ)}
        ∂(multivariateGaussian 0 ((1 / (N : ℝ)) • S)) ≤ δ₁ := by
      simpa only [supportNorm_unitBall_eq_norm] using hint_le
    have hand := prior_anderson_supportNorm_le hN hS hT_bdd hT_sym
      (fun x _ ↦ φ₀ x) hδ₁_lt4 hφ₀ hint_sup
    set W := gaussianMeanWidth ((CFC.sqrt S).toEuclideanLin '' unitBall d)
    have hW_ge := gaussianMeanWidth_sqrt_unitBall_ge hS
    have hW_pos : 0 < W := lt_of_lt_of_le (by positivity) hW_ge
    have htail := tail_supportNorm_multivariateGaussian_gt hS hT_ne hT_bdd hT_sym
      (hW_pos : 0 < gaussianMeanWidth ((CFC.sqrt S).toEuclideanLin '' unitBall d))
      (c := 1 / (2 * (N : ℝ))) (by positivity)
    let P := multivariateGaussian 0 ((1 / (2 * (N : ℝ))) • S)
    let E_le := {w : EuclideanSpace ℝ (Fin d) | supportNorm (unitBall d) w ≤ rstar}
    let E_ge := {w : EuclideanSpace ℝ (Fin d) |
      (1 / 10) * Real.sqrt (1 / (2 * (N : ℝ))) * W ≤ supportNorm (unitBall d) w}
    have hcont := (lipschitzWith_supportNorm_of_subset_closedBall zero_le_one
      (subset_refl (unitBall d))).continuous
    have hEle_meas : MeasurableSet E_le := (isClosed_le hcont continuous_const).measurableSet
    have hEge_meas : MeasurableSet E_ge := (isClosed_le continuous_const hcont).measurableSet
    have hinter_ne : (E_le ∩ E_ge).Nonempty := by
      by_contra hemp
      rw [Set.not_nonempty_iff_eq_empty] at hemp
      have hunion := measureReal_union (μ := P)
        (Set.disjoint_iff_inter_eq_empty.mpr hemp) hEge_meas
      have hle1 : P.real (E_le ∪ E_ge) ≤ 1 := probReal_le_one_aux P (E_le ∪ E_ge)
      linarith
    obtain ⟨w, hw_le, hw_ge⟩ := hinter_ne
    simp only [E_le, E_ge, Set.mem_ofPred_eq] at hw_le hw_ge
    have hcalc : gaussianMeanBallConst * Real.sqrt (S.trace / (N : ℝ)) ≤
        (1 / 10) * Real.sqrt (1 / (2 * (N : ℝ))) * W := by
      rw [gaussianMeanBallConst_def, Real.sqrt_div zero_le_one, Real.sqrt_one,
        Real.sqrt_mul (by norm_num), Real.sqrt_div htr0.le]
      have hsq2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
      have hsqrt2_ge1 : 1 ≤ Real.sqrt 2 := by
        rw [← Real.sqrt_one]
        exact Real.sqrt_le_sqrt (by norm_num)
      calc (1 / (480 * Real.sqrt 2)) * (Real.sqrt S.trace / Real.sqrt (N : ℝ))
          ≤ (1 / (240)) * (Real.sqrt S.trace / Real.sqrt (N : ℝ)) := by
            have h1 : (1 / (480 * Real.sqrt 2) : ℝ) ≤ 1 / 240 := by
              rw [div_le_div_iff₀ (by positivity) (by norm_num)]
              linarith
            exact mul_le_mul_of_nonneg_right h1 (by positivity)
        _ = (1 / 10) * (1 / (Real.sqrt 2 * Real.sqrt (N : ℝ))) *
              ((1 / (12 * Real.sqrt 2)) * Real.sqrt S.trace) := by
            field_simp [Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 2),
              Real.sqrt_ne_zero'.mpr hN_pos]
            nlinarith [hsq2]
        _ ≤ (1 / 10) * (1 / (Real.sqrt 2 * Real.sqrt (N : ℝ))) * W := by gcongr
    linarith

/-- Corollary `cor:lower_bound_gaussianwidth_general_norm` (`main.tex:472-484` and Appendix
`main.tex:1482-1512`): if an estimator estimates the mean of `N(μ, Σ)` within Euclidean distance
`r*` with confidence `≥ 1 - δ` for every `μ` in the Euclidean ball of radius `3 √(Tr(Σ)/N)`, then
`r* ≥ gaussianMeanBallConst * √(Tr(Σ)/N)`. -/
theorem lower_bound_gaussian_mean_ball {d N : ℕ} (hN : 1 ≤ N)
    {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosSemidef)
    (φ : (Fin N → EuclideanSpace ℝ (Fin d)) → ℝ → EuclideanSpace ℝ (Fin d))
    {rstar : ℝ}
    (hφ : ∀ δ, 0 < δ → δ < 1 / 4 → Measurable fun x ↦ φ x δ)
    (h_est : ∀ (δ : ℝ) (μ : EuclideanSpace ℝ (Fin d)),
      0 < δ → δ < 1 / 4 → ‖μ‖ ≤ 3 * Real.sqrt (S.trace / (N : ℝ)) →
      (Measure.pi fun _ : Fin N ↦ multivariateGaussian μ S).real
        {x | rstar ≤ ‖φ x δ - μ‖} ≤ δ) :
    gaussianMeanBallConst * Real.sqrt (S.trace / (N : ℝ)) ≤ rstar := by
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast hN
  set δ₀ : ℝ := Real.exp (-2) / 2
  have hexp2_gt : 6 < Real.exp 2 := by
    have hsum := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 2) 4
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero,
      Nat.factorial_zero, Nat.cast_one, div_one, pow_one, Nat.factorial_one,
      Nat.factorial_two, Nat.cast_ofNat] at hsum
    norm_num [Nat.factorial] at hsum
    linarith
  have hexp_neg2_lt : Real.exp (-2) < 1 / 6 := by
    rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos 2) (by norm_num)]
    norm_num at hexp2_gt ⊢
    linarith
  have hδ₀_pos : 0 < δ₀ := by positivity
  have hδ₀_lt4 : δ₀ < 1 / 4 := by
    simp only [δ₀]
    linarith
  set δ₁ : ℝ := (3 / 2) * Real.exp (-2)
  have hδ₁_lt4 : δ₁ < 1 / 4 := by
    simp only [δ₁]
    linarith
  have hT_ne : (unitBall d).Nonempty :=
    ⟨0, by rw [mem_unitBall_iff, norm_zero]; exact zero_le_one⟩
  have hT_bdd : Bornology.IsBounded (unitBall d) :=
    Metric.isBounded_closedBall
  have hT_sym : ∀ t ∈ unitBall d, -t ∈ unitBall d := by
    intro t ht
    rw [mem_unitBall_iff] at ht ⊢
    rwa [norm_neg]
  have hr_nn : 0 ≤ rstar := by
    have h0 := h_est δ₀ 0 hδ₀_pos hδ₀_lt4 (by rw [norm_zero]; positivity)
    simp_rw [← supportNorm_unitBall_eq_norm] at h0
    exact rstar_nonneg_of_risk_lt_one hT_ne hT_bdd hT_sym φ (by linarith) h0
  let γ_μ : Measure (EuclideanSpace ℝ (Fin d)) :=
    multivariateGaussian 0 ((1 / (N : ℝ)) • S)
  let risk : EuclideanSpace ℝ (Fin d) → ℝ := fun μ ↦
    (Measure.pi fun _ : Fin N ↦ multivariateGaussian μ S).real
      {x | rstar ≤ ‖φ x δ₀ - μ‖}
  set R : ℝ := 3 * Real.sqrt (S.trace / (N : ℝ))
  let B_R : Set (EuclideanSpace ℝ (Fin d)) := {μ | ‖μ‖ ≤ R}
  have hBR_meas : MeasurableSet B_R := (isClosed_le continuous_norm continuous_const).measurableSet
  have hrisk_le1 : ∀ μ, risk μ ≤ 1 := fun μ ↦ probReal_le_one_aux _ _
  have hrisk_meas : Measurable risk := by
    let πN := Measure.pi (fun _ : Fin N ↦ stdGaussian (EuclideanSpace ℝ (Fin d)))
    set A : Matrix (Fin d) (Fin d) ℝ := CFC.sqrt S
    have hA_meas : Measurable (A.toEuclideanLin) :=
      (A.toEuclideanLin.continuous_of_finiteDimensional).measurable
    let E' : Set (EuclideanSpace ℝ (Fin d) × (Fin N → EuclideanSpace ℝ (Fin d))) :=
      {p | rstar ≤ ‖φ (fun i ↦ A.toEuclideanLin (p.2 i) + p.1) δ₀ - p.1‖}
    have hE'_meas : MeasurableSet E' := by
      have h1 : Measurable fun p : EuclideanSpace ℝ (Fin d) × (Fin N → EuclideanSpace ℝ (Fin d)) ↦
          φ (fun i ↦ A.toEuclideanLin (p.2 i) + p.1) δ₀ - p.1 := by
        refine ((hφ δ₀ hδ₀_pos hδ₀_lt4).comp (Measurable.of_eval fun i ↦ ?_)).sub measurable_fst
        exact (hA_meas.comp ((measurable_pi_apply i).comp measurable_snd)).add measurable_fst
      exact measurableSet_le measurable_const (continuous_norm.measurable.comp h1)
    have heq_f : risk = fun μ ↦ (πN {g_rest | (μ, g_rest) ∈ E'}).toReal := by
      ext μ
      simp only [risk, E', Set.mem_ofPred_eq]
      have hmap_pi : πN.map (fun g_rest : Fin N → EuclideanSpace ℝ (Fin d) ↦
          fun i ↦ A.toEuclideanLin (g_rest i) + μ) =
          Measure.pi fun _ : Fin N ↦ multivariateGaussian μ S := by
        refine (Measure.pi_map_pi (f := fun _ : Fin N ↦ fun x ↦ A.toEuclideanLin x + μ)
          fun _ ↦ (hA_meas.add measurable_const).aemeasurable).trans ?_
        congr 1; funext i
        have hstd : stdGaussian (EuclideanSpace ℝ (Fin d)) =
            multivariateGaussian 0 (1 : Matrix (Fin d) (Fin d) ℝ) := by
          simp [TauCeti.Probability.multivariateGaussian_zero_eq_map_stdGaussian_sqrt]
        have haff := TauCeti.Probability.map_affine_multivariateGaussian
          (0 : EuclideanSpace ℝ (Fin d)) Matrix.PosDef.one.posSemidef A μ
        simp only [map_zero, zero_add, Matrix.mul_one] at haff
        rw [show A * Aᵀ = S from hS.sqrt_mul_transpose_sqrt] at haff
        rw [hstd, haff]
      have hmeas_x : MeasurableSet {x | rstar ≤ ‖φ x δ₀ - μ‖} :=
        measurableSet_le measurable_const
          (continuous_norm.measurable.comp ((hφ δ₀ hδ₀_pos hδ₀_lt4).sub measurable_const))
      have hmeas_g : Measurable fun g_rest : Fin N → EuclideanSpace ℝ (Fin d) ↦
          fun i ↦ A.toEuclideanLin (g_rest i) + μ :=
        Measurable.of_eval fun i ↦ (hA_meas.comp (measurable_pi_apply i)).add measurable_const
      rw [measureReal_def, ← hmap_pi, Measure.map_apply hmeas_g hmeas_x]
      rfl
    rw [heq_f]
    exact (measurable_measure_prodMk_left hE'_meas).ennreal_toReal
  have hrisk_int : Integrable risk γ_μ :=
    Integrable.of_bound hrisk_meas.aestronglyMeasurable 1
      (.of_forall fun μ ↦ by rw [Real.norm_of_nonneg measureReal_nonneg]; exact hrisk_le1 μ)
  have hsplit : ∫ μ, risk μ ∂γ_μ =
      (∫ μ in B_R, risk μ ∂γ_μ) + (∫ μ in B_Rᶜ, risk μ ∂γ_μ) :=
    (integral_add_compl hBR_meas hrisk_int).symm
  have hin_ball : ∫ μ in B_R, risk μ ∂γ_μ ≤ δ₀ := by
    calc ∫ μ in B_R, risk μ ∂γ_μ ≤ ∫ _μ in B_R, δ₀ ∂γ_μ := by
          refine setIntegral_mono_on hrisk_int.integrableOn
            (integrableOn_const (hs := measure_ne_top γ_μ B_R)) hBR_meas fun μ hμ ↦ ?_
          exact h_est δ₀ μ hδ₀_pos hδ₀_lt4 hμ
      _ = δ₀ * γ_μ.real B_R := by rw [setIntegral_const, smul_eq_mul, mul_comm]
      _ ≤ δ₀ * 1 := mul_le_mul_of_nonneg_left (probReal_le_one_aux γ_μ B_R) hδ₀_pos.le
      _ = δ₀ := mul_one _
  have hout_ball : ∫ μ in B_Rᶜ, risk μ ∂γ_μ ≤ Real.exp (-2) := by
    have hcompl_eq : B_Rᶜ = {μ | 3 * Real.sqrt (((1 / (N : ℝ)) • S).trace) < ‖μ‖} := by
      ext μ
      simp only [B_R, R, Set.mem_compl_iff, Set.mem_ofPred_eq, not_le, Matrix.trace_smul,
        smul_eq_mul, one_div, inv_mul_eq_div]
    calc ∫ μ in B_Rᶜ, risk μ ∂γ_μ ≤ ∫ _μ in B_Rᶜ, (1 : ℝ) ∂γ_μ :=
          setIntegral_mono_on hrisk_int.integrableOn
            (integrableOn_const (hs := measure_ne_top γ_μ B_Rᶜ)) hBR_meas.compl
            fun μ _ ↦ hrisk_le1 μ
      _ = γ_μ.real B_Rᶜ := by rw [setIntegral_const, smul_eq_mul, mul_one]
      _ ≤ Real.exp (-2) := by
          rw [hcompl_eq]
          exact measureReal_multivariateGaussian_norm_gt_le (hS.smul (by positivity))
  have hint_le : ∫ μ, risk μ ∂γ_μ ≤ δ₁ := by
    have hsum_eq : δ₀ + Real.exp (-2) = δ₁ := by simp only [δ₀, δ₁]; ring
    linarith
  exact lower_bound_gaussian_mean_ball_of_prior_risk hN hS (fun x ↦ φ x δ₀) hδ₁_lt4 hr_nn
    (hφ δ₀ hδ₀_pos hδ₀_lt4) hint_le

end Papers.arxiv_2402_08288
