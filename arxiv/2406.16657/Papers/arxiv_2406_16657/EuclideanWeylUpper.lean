module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Timon Ruben Weinmann, "The Coherent State
   Transform and an Application to the Hyperbolic Laplacian", arXiv:2406.16657 (v2),
   https://arxiv.org/abs/2406.16657v2. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_16657.EuclideanWeyl

import TauCeti.Analysis.Fourier.LpSpace
import TauCeti.Analysis.Sobolev.W1p.Density

/-!
# Li–Yau Upper Bound and Euclidean Dirichlet Weyl Law (Section 2.4)

Formalization of Section 2.4 (`Proposition 2.10`, `main.tex:238–240`; `Corollary 2.11`,
`main.tex:260–262`) of Timon Ruben Weinmann, *The Coherent State Transform and an Application to
the Hyperbolic Laplacian* (`arXiv:2406.16657v2`), proved under standard Lean axioms:

- `rieszSum_laplacian_le_liYau` (`Proposition 2.10`, `main.tex:238–240`): Li–Yau Riesz-mean upper
  bound `rieszSum d.kappa lam ≤ volume.real Ω * ∫ ξ, max (lam - ‖ξ‖²) 0 ∂freqMeasure (n + 1)`.
- `tendsto_rieszSum_laplacian` (`Corollary 2.11`, `main.tex:260–262`): Euclidean Dirichlet Weyl
  asymptotic formula
  `lam ^ (-1 - (n + 1) / 2) * rieszSum d.kappa lam → volume.real Ω * weylConstantEuclidean n`.
-/

public section

noncomputable section

open Bornology Filter MeasureTheory Set TopologicalSpace Topology
open scoped Distributions ENNReal FourierTransform InnerProductSpace NNReal lp

namespace Papers.arxiv_2406_16657

/-! ### Proposition 2.10 and Corollary 2.11: Li–Yau Upper Bound and Euclidean Weyl Law -/

section EuclideanWeylUpper

private lemma l2_norm_sq_real {α : Type*} [MeasurableSpace α] {μ : Measure α} (u : Lp ℝ 2 μ) :
    ‖u‖ ^ 2 = ∫ x, (u x) ^ 2 ∂μ := by
  have heq : (fun x ↦ (u x) ^ 2) = fun x ↦ ‖u x‖ ^ 2 :=
    funext fun x ↦ by rw [Real.norm_eq_abs, sq_abs]
  rw [heq, Lp.norm_def,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
      (Lp.aestronglyMeasurable u),
    integral_eq_lintegral_of_nonneg_ae (.of_forall fun _ ↦ sq_nonneg _)
      ((Lp.memLp u).integrable_norm_pow two_ne_zero).aestronglyMeasurable]
  simp only [ENNReal.toReal_ofNat, one_div]
  rw [← ENNReal.toReal_pow, ← ENNReal.rpow_natCast _ 2, ← ENNReal.rpow_mul,
    show (2 : ℝ)⁻¹ * ((2 : ℕ) : ℝ) = 1 by norm_num, ENNReal.rpow_one]
  congr 2; ext x; rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm, ENNReal.rpow_two]

private lemma l2_norm_sq_complex {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (u : Lp ℂ 2 μ) :
    ‖u‖ ^ 2 = ∫ x, ‖u x‖ ^ 2 ∂μ := by
  rw [Lp.norm_def,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
      (Lp.aestronglyMeasurable u),
    integral_eq_lintegral_of_nonneg_ae (.of_forall fun _ ↦ sq_nonneg _)
      ((Lp.memLp u).integrable_norm_pow two_ne_zero).aestronglyMeasurable]
  simp only [ENNReal.toReal_ofNat, one_div]
  rw [← ENNReal.toReal_pow, ← ENNReal.rpow_natCast _ 2, ← ENNReal.rpow_mul,
    show (2 : ℝ)⁻¹ * ((2 : ℕ) : ℝ) = 1 by norm_num, ENNReal.rpow_one]
  congr 2; ext x; rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm, ENNReal.rpow_two]

private lemma plancherel_testFunction_gradient_sq {n : ℕ}
    (φ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin (n + 1)))), ℝ)) :
    let φℂ : EuclideanSpace ℝ (Fin (n + 1)) → ℂ := fun x ↦ (φ x : ℂ)
    Integrable (fun ξ : EuclideanSpace ℝ (Fin (n + 1)) ↦
      ‖ξ‖ ^ 2 * ‖(𝓕 φℂ) ((2 * Real.pi)⁻¹ • ξ)‖ ^ 2) (freqMeasure (n + 1)) ∧
    ‖TauCeti.W1p.gradient (TauCeti.W1p.ofTestFunctionₗ volume ⊤ 2 φ)‖ ^ 2 =
      ∫ ξ : EuclideanSpace ℝ (Fin (n + 1)),
        ‖ξ‖ ^ 2 * ‖(𝓕 φℂ) ((2 * Real.pi)⁻¹ • ξ)‖ ^ 2 ∂(freqMeasure (n + 1)) := by
  intro φℂ
  have hφ1 : ContDiff ℝ 1 (φ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) :=
    φ.contDiff.of_le (WithTop.coe_le_coe.mpr le_top)
  have hφ2 : ContDiff ℝ 2 (φ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) :=
    φ.contDiff.of_le (WithTop.coe_le_coe.mpr le_top)
  have hφℂ2 : ContDiff ℝ 2 φℂ := Complex.ofRealCLM.contDiff.comp hφ2
  have hφℂ_supp : HasCompactSupport φℂ :=
    φ.hasCompactSupport.comp_left Complex.ofRealCLM.map_zero
  have hφℂ_int : Integrable φℂ volume :=
    hφℂ2.continuous.integrable_of_hasCompactSupport hφℂ_supp
  have hφℂ_diff : Differentiable ℝ φℂ := hφℂ2.differentiable two_ne_zero
  have hfderiv_int : Integrable (fderiv ℝ φℂ) volume :=
    (hφℂ2.continuous_fderiv two_ne_zero).integrable_of_hasCompactSupport (hφℂ_supp.fderiv ℝ)
  have hcoord_eq (j : Fin (n + 1)) (x : EuclideanSpace ℝ (Fin (n + 1))) :
    partialCoordComplex φℂ j x =
      ↑(partialCoord (φ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) j x) := by
    have h1 : HasFDerivAt φℂ
        (Complex.ofRealCLM.comp (fderiv ℝ (φ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) x)) x :=
      Complex.ofRealCLM.hasFDerivAt.comp x
        ((hφ1.differentiable one_ne_zero).differentiableAt.hasFDerivAt)
    rw [partialCoordComplex_def, partialCoord_def, h1.fderiv]
    rfl
  have hcoord_planch (j : Fin (n + 1)) :
      ∫ ξ : EuclideanSpace ℝ (Fin (n + 1)),
        (ξ j) ^ 2 * ‖(𝓕 φℂ) ((2 * Real.pi)⁻¹ • ξ)‖ ^ 2 ∂(freqMeasure (n + 1)) =
      ∫ x, (partialCoord (φ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) j x) ^ 2 := by
    let dφ : EuclideanSpace ℝ (Fin (n + 1)) → ℂ := partialCoordComplex φℂ j
    have hdφ_smooth : ContDiff ℝ 1 dφ :=
      (hφℂ2.fderiv_right (m := 1) le_rfl).clm_apply contDiff_const
    have hdφ_supp : HasCompactSupport dφ := by
      refine (hφℂ_supp.fderiv ℝ).of_isClosed_subset (isClosed_tsupport _)
        ((isClosed_tsupport _).closure_subset_iff.mpr fun x hx ↦ ?_)
      by_contra hnot
      have h0 : fderiv ℝ φℂ =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.mp hnot
      simp [dφ, partialCoordComplex_def, h0.eq_of_nhds] at hx
    have hdφ_int : Integrable dφ volume :=
      hdφ_smooth.continuous.integrable_of_hasCompactSupport hdφ_supp
    have hdφ_memLp : MemLp dφ 2 volume :=
      hdφ_smooth.continuous.memLp_of_hasCompactSupport (p := 2) (μ := volume) hdφ_supp
    have hfourier_dφ (η : EuclideanSpace ℝ (Fin (n + 1))) :
        (𝓕 dφ) η = (2 * Real.pi * Complex.I * ↑(η j)) * (𝓕 φℂ) η := by
      have h1 := congrArg (fun L ↦ L (EuclideanSpace.single j 1))
        (congrFun (Real.fourier_fderiv hφℂ_int hφℂ_diff hfderiv_int) η)
      have h2 : (𝓕 (fderiv ℝ φℂ) η) (EuclideanSpace.single j 1) = (𝓕 dφ) η :=
        Real.fourier_continuousLinearMap_apply hfderiv_int
      have hinner : ((innerSL ℝ) η) (EuclideanSpace.single j 1) = η j := by
        simp [innerSL_apply_apply, EuclideanSpace.inner_single_right]
      rw [h2] at h1
      simpa [VectorFourier.fourierSMulRight_apply, hinner, Complex.real_smul, mul_assoc] using h1
    have h2pi_pos : 0 < 2 * Real.pi := by positivity
    have hscale : ∫ η : EuclideanSpace ℝ (Fin (n + 1)),
        (((2 * Real.pi) • η) j) ^ 2 * ‖(𝓕 φℂ) ((2 * Real.pi)⁻¹ • ((2 * Real.pi) • η))‖ ^ 2 =
        ((2 * Real.pi) ^ (n + 1))⁻¹ *
          ∫ ξ : EuclideanSpace ℝ (Fin (n + 1)),
            (ξ j) ^ 2 * ‖(𝓕 φℂ) ((2 * Real.pi)⁻¹ • ξ)‖ ^ 2 := by
      have h := Measure.integral_comp_smul_of_nonneg (hR := h2pi_pos.le) volume
        (fun ξ : EuclideanSpace ℝ (Fin (n + 1)) ↦
          (ξ j) ^ 2 * ‖(𝓕 φℂ) ((2 * Real.pi)⁻¹ • ξ)‖ ^ 2) (2 * Real.pi)
      simpa [finrank_euclideanSpace, Fintype.card_fin, smul_eq_mul] using h
    rw [freqMeasure_def, integral_smul_measure, ENNReal.toReal_ofReal (by positivity), smul_eq_mul,
      ← hscale]
    have hplanch : ∫ η, ‖(𝓕 dφ) η‖ ^ 2 = ∫ x, ‖dφ x‖ ^ 2 := by
      have heq : ‖(hdφ_int.memLp_fourier_two hdφ_memLp).toLp (𝓕 dφ)‖ ^ 2 =
          ‖hdφ_memLp.toLp dφ‖ ^ 2 := by
        rw [Lp.norm_toLp _ (hdφ_int.memLp_fourier_two hdφ_memLp), Lp.norm_toLp _ hdφ_memLp,
          hdφ_int.eLpNorm_fourier_two_eq hdφ_memLp]
      rw [l2_norm_sq_complex, l2_norm_sq_complex] at heq
      calc ∫ η, ‖(𝓕 dφ) η‖ ^ 2
          = ∫ η, ‖((hdφ_int.memLp_fourier_two hdφ_memLp).toLp (𝓕 dφ) :
              EuclideanSpace ℝ (Fin (n + 1)) → ℂ) η‖ ^ 2 :=
            integral_congr_ae ((hdφ_int.memLp_fourier_two hdφ_memLp).coeFn_toLp.mono fun η hη ↦ by
              dsimp only; rw [hη])
        _ = ∫ x, ‖(hdφ_memLp.toLp dφ : EuclideanSpace ℝ (Fin (n + 1)) → ℂ) x‖ ^ 2 := heq
        _ = ∫ x, ‖dφ x‖ ^ 2 :=
            integral_congr_ae (hdφ_memLp.coeFn_toLp.mono fun x hx ↦ by dsimp only; rw [hx])
    have hpt_eq : (fun η : EuclideanSpace ℝ (Fin (n + 1)) ↦
        (((2 * Real.pi) • η) j) ^ 2 * ‖(𝓕 φℂ) ((2 * Real.pi)⁻¹ • ((2 * Real.pi) • η))‖ ^ 2) =
        fun η ↦ ‖(𝓕 dφ) η‖ ^ 2 := by
      ext η
      rw [inv_smul_smul₀ h2pi_pos.ne', hfourier_dφ, PiLp.smul_apply, smul_eq_mul, norm_mul,
        norm_mul, norm_mul, Complex.norm_mul, Complex.norm_two, Complex.norm_real,
        Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one, Complex.norm_real,
        Real.norm_eq_abs]
      ring_nf; rw [sq_abs]; ring
    rw [hpt_eq, hplanch]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    dsimp only [dφ]
    rw [hcoord_eq, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hint_j : ∀ j : Fin (n + 1),
      Integrable (fun ξ : EuclideanSpace ℝ (Fin (n + 1)) ↦
        (ξ j) ^ 2 * ‖(𝓕 φℂ) ((2 * Real.pi)⁻¹ • ξ)‖ ^ 2) (freqMeasure (n + 1)) := by
    intro j
    let dφ : EuclideanSpace ℝ (Fin (n + 1)) → ℂ := partialCoordComplex φℂ j
    have hdφ_smooth : ContDiff ℝ 1 dφ :=
      (hφℂ2.fderiv_right (m := 1) le_rfl).clm_apply contDiff_const
    have hdφ_supp : HasCompactSupport dφ := by
      refine (hφℂ_supp.fderiv ℝ).of_isClosed_subset (isClosed_tsupport _)
        ((isClosed_tsupport _).closure_subset_iff.mpr fun x hx ↦ ?_)
      by_contra hnot
      simp [dφ, partialCoordComplex_def,
        (notMem_tsupport_iff_eventuallyEq.mp hnot).eq_of_nhds] at hx
    have hdφ_int : Integrable dφ volume :=
      hdφ_smooth.continuous.integrable_of_hasCompactSupport hdφ_supp
    have hdφ_memLp : MemLp dφ 2 volume :=
      hdφ_smooth.continuous.memLp_of_hasCompactSupport (p := 2) (μ := volume) hdφ_supp
    have h2pi_pos : 0 < 2 * Real.pi := by positivity
    rw [freqMeasure_def]
    refine Integrable.smul_measure ?_ ENNReal.ofReal_ne_top
    rw [← MeasureTheory.integrable_comp_smul_iff volume _ h2pi_pos.ne']
    have hpt_eq : (fun η : EuclideanSpace ℝ (Fin (n + 1)) ↦
        (((2 * Real.pi) • η) j) ^ 2 * ‖(𝓕 φℂ) ((2 * Real.pi)⁻¹ • ((2 * Real.pi) • η))‖ ^ 2) =
        fun η ↦ ‖(𝓕 dφ) η‖ ^ 2 := by
      ext η
      have h1 := congrArg (fun L ↦ L (EuclideanSpace.single j 1))
        (congrFun (Real.fourier_fderiv hφℂ_int hφℂ_diff hfderiv_int) η)
      have h2 : (𝓕 (fderiv ℝ φℂ) η) (EuclideanSpace.single j 1) = (𝓕 dφ) η :=
        Real.fourier_continuousLinearMap_apply hfderiv_int
      have hinner : ((innerSL ℝ) η) (EuclideanSpace.single j 1) = η j := by
        simp [innerSL_apply_apply, EuclideanSpace.inner_single_right]
      have hneg_inner : ((-innerSL ℝ) η) (EuclideanSpace.single j 1) = -(η j) := by
        change -((innerSL ℝ) η (EuclideanSpace.single j 1)) = -(η j)
        rw [hinner]
      rw [h2] at h1
      rw [inv_smul_smul₀ h2pi_pos.ne', h1, VectorFourier.fourierSMulRight_apply,
        PiLp.smul_apply, smul_eq_mul, hneg_inner, Complex.real_smul, norm_smul, norm_mul,
        norm_neg, Complex.norm_mul, Complex.norm_mul, Complex.norm_two, Complex.norm_real,
        Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one, Complex.norm_real,
        Real.norm_eq_abs]
      simp only [mul_pow, sq_abs]
      ring
    rw [hpt_eq]
    exact (hdφ_int.memLp_fourier_two hdφ_memLp).integrable_norm_pow two_ne_zero
  have hlhs_grad :
      ‖TauCeti.W1p.gradient (TauCeti.W1p.ofTestFunctionₗ volume ⊤ 2 φ)‖ ^ 2 =
      ∑ j : Fin (n + 1), ∫ x, (partialCoord (φ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) j x) ^ 2 := by
    rw [← TauCeti.W1p.integral_norm_gradient_sq_eq_norm_gradient_sq]
    have hae : (fun x ↦ ‖TauCeti.W1p.gradient (TauCeti.W1p.ofTestFunctionₗ volume ⊤ 2 φ) x‖ ^ 2)
        =ᵐ[volume.restrict (⊤ : Opens (EuclideanSpace ℝ (Fin (n + 1))))] fun x ↦
          ∑ j : Fin (n + 1), (partialCoord (φ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) j x) ^ 2 := by
      have hae0 :
          (fun x ↦ ‖TauCeti.W1p.gradient (TauCeti.W1p.ofTestFunctionₗ volume ⊤ 2 φ) x‖ ^ 2)
            =ᵐ[volume] fun x ↦ ∑ j : Fin (n + 1),
              (partialCoord (φ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) j x) ^ 2 := by
        filter_upwards [TauCeti.W1p.gradient_ofTestFunctionₗ_top_ae (mu := volume) (p := 2) φ]
          with x hx
        rw [hx, EuclideanSpace.real_norm_sq_eq]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hgrad : _root_.gradient (φ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) x j =
            partialCoord (φ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) j x := by
          have h1 : ⟪EuclideanSpace.single j (1 : ℝ),
              _root_.gradient (φ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) x⟫_ℝ =
              partialCoord (φ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) j x := by
            rw [_root_.gradient, real_inner_comm,
              InnerProductSpace.toDual_symm_apply, partialCoord_def]
          have hinner : ⟪EuclideanSpace.single j (1 : ℝ),
              _root_.gradient (φ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) x⟫_ℝ =
              (_root_.gradient (φ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) x) j := by
            rw [EuclideanSpace.inner_single_left]; simp
          rw [← hinner, h1]
        rw [hgrad]
      simpa only [Opens.coe_top, Measure.restrict_univ] using hae0
    rw [integral_congr_ae hae, Opens.coe_top, Measure.restrict_univ, integral_finsetSum]
    intro j _
    have hc : Continuous (partialCoord (φ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) j) :=
      ((hφ2.fderiv_right (m := 1) le_rfl).clm_apply contDiff_const).continuous
    have hs : HasCompactSupport (partialCoord (φ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) j) := by
      refine (φ.hasCompactSupport.fderiv ℝ).of_isClosed_subset (isClosed_tsupport _)
        ((isClosed_tsupport _).closure_subset_iff.mpr fun x hx ↦ ?_)
      by_contra hnot
      simp [partialCoord_def, (notMem_tsupport_iff_eventuallyEq.mp hnot).eq_of_nhds] at hx
    exact (hc.pow 2).integrable_of_hasCompactSupport
      (by simpa only [sq] using hs.mul_left)
  refine ⟨(integrable_finsetSum Finset.univ fun j _ ↦ hint_j j).congr (.of_forall fun ξ ↦ ?_), ?_⟩
  · simp only [EuclideanSpace.real_norm_sq_eq, Finset.sum_mul]
  · rw [hlhs_grad]
    simp_rw [← hcoord_planch]
    rw [← integral_finsetSum _ fun j _ ↦ hint_j j]
    refine integral_congr_ae (.of_forall fun ξ ↦ ?_)
    dsimp only
    rw [EuclideanSpace.real_norm_sq_eq, Finset.sum_mul]

private lemma fourier_indicator_eq_inner_fourierExpRestrictLp {n : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin (n + 1)))}
    (hΩ_fin : volume (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))) ≠ ⊤)
    (ψ : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin (n + 1))))))
    (ξ : EuclideanSpace ℝ (Fin (n + 1))) :
    (𝓕 (fun x : EuclideanSpace ℝ (Fin (n + 1)) ↦
      Complex.ofReal ((Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))).indicator
        (ψ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) x))) ((2 * Real.pi)⁻¹ • ξ) =
      ⟪InnerProductSpace.fourierExpRestrictLp (Ω : Set (EuclideanSpace ℝ (Fin (n + 1))))
          Ω.isOpen.measurableSet hΩ_fin ξ,
        lpOfReal (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin (n + 1))))) ψ⟫_ℂ := by
  let Ωset : Set (EuclideanSpace ℝ (Fin (n + 1))) := Ω
  have hind : (fun x : EuclideanSpace ℝ (Fin (n + 1)) ↦
      𝐞 (-⟪x, (2 * Real.pi)⁻¹ • ξ⟫_ℝ) •
        Complex.ofReal (Ωset.indicator (ψ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) x)) =
      Ωset.indicator fun x ↦ 𝐞 (-⟪x, (2 * Real.pi)⁻¹ • ξ⟫_ℝ) •
        Complex.ofReal ((ψ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) x) := by
    ext x; by_cases hx : x ∈ Ωset <;> simp [hx]
  rw [Real.fourier_eq, hind, integral_indicator Ω.isOpen.measurableSet, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [InnerProductSpace.coeFn_fourierExpRestrictLp Ωset
      Ω.isOpen.measurableSet hΩ_fin ξ,
    coeFn_lpOfReal (volume.restrict Ωset) ψ] with x hfe hψ
  dsimp only [Ωset] at hfe hψ
  have h2pi_pos : 0 < 2 * Real.pi := by positivity
  rw [RCLike.inner_apply, hfe, hψ, Circle.smul_def, Real.fourierChar_apply,
    ← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal, smul_eq_mul,
    mul_comm (Complex.exp (↑(2 * Real.pi * -⟪x, (2 * Real.pi)⁻¹ • ξ⟫_ℝ) * Complex.I))]
  have harg : (↑(2 * Real.pi * -⟪x, (2 * Real.pi)⁻¹ • ξ⟫_ℝ) : ℂ) * Complex.I =
      -Complex.I * ↑⟪ξ, x⟫_ℝ := by
    rw [real_inner_smul_right, real_inner_comm]
    have hmul : 2 * Real.pi * -((2 * Real.pi)⁻¹ * ⟪ξ, x⟫_ℝ) = -⟪ξ, x⟫_ℝ := by
      field_simp [h2pi_pos.ne']
    rw [hmul]; push_cast; ring
  rw [harg]

private lemma exists_testFunction_tendsto_w1p_top {n : ℕ}
    (u : TauCeti.W1p volume (⊤ : Opens (EuclideanSpace ℝ (Fin (n + 1)))) 2) :
    ∃ φseq : ℕ → 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin (n + 1)))), ℝ),
      Tendsto (fun m ↦ TauCeti.W1p.ofTestFunctionₗ volume ⊤ 2 (φseq m)) atTop (nhds u) := by
  obtain ⟨U, hU, hlim⟩ := mem_closure_iff_seq_limit.mp
    (TauCeti.W1p.denseRange_ofTestFunctionₗ_top (mu := volume) (p := 2) ENNReal.ofNat_ne_top u)
  choose φseq hφseq using hU
  refine ⟨φseq, hlim.congr fun m ↦ (hφseq m).symm⟩

private lemma testFunComplexMemLp {n : ℕ}
    (φ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin (n + 1)))), ℝ)) :
    MemLp (fun x ↦ (φ x : ℂ)) 2 (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))) :=
  (Complex.ofRealCLM.continuous.comp φ.continuous).memLp_of_hasCompactSupport
    (p := 2) (μ := volume) (φ.hasCompactSupport.comp_left Complex.ofRealCLM.map_zero)

private lemma testFunComplexIntegrable {n : ℕ}
    (φ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin (n + 1)))), ℝ)) :
    Integrable (fun x ↦ (φ x : ℂ)) (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))) :=
  (Complex.ofRealCLM.continuous.comp φ.continuous).integrable_of_hasCompactSupport
    (φ.hasCompactSupport.comp_left Complex.ofRealCLM.map_zero)

private lemma integrable_lintegral_fourier_testFunction {n : ℕ}
    (φ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin (n + 1)))), ℝ)) :
    (∫⁻ ξ : EuclideanSpace ℝ (Fin (n + 1)),
      ENNReal.ofReal (‖ξ‖ ^ 2 *
        ‖(𝓕 fun x ↦ (φ x : ℂ)) ((2 * Real.pi)⁻¹ • ξ)‖ ^ 2) ∂freqMeasure (n + 1)) =
      ENNReal.ofReal (‖TauCeti.W1p.gradient
        (TauCeti.W1p.ofTestFunctionₗ volume ⊤ 2 φ)‖ ^ 2) := by
  obtain ⟨hint, heq⟩ := plancherel_testFunction_gradient_sq φ
  have hfin : (∫⁻ ξ : EuclideanSpace ℝ (Fin (n + 1)),
      ENNReal.ofReal (‖ξ‖ ^ 2 *
        ‖(𝓕 fun x ↦ (φ x : ℂ)) ((2 * Real.pi)⁻¹ • ξ)‖ ^ 2) ∂freqMeasure (n + 1)) ≠ ⊤ := by
    simpa only [← ofReal_norm,
      Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))] using hint.hasFiniteIntegral.ne
  rw [heq, integral_eq_lintegral_of_nonneg_ae
    (.of_forall fun _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _)) hint.aestronglyMeasurable,
    ENNReal.ofReal_toReal hfin]

private lemma norm_fourier_toLp_sub {n : ℕ}
    {f g : EuclideanSpace ℝ (Fin (n + 1)) → ℂ}
    (hf_int : Integrable f volume) (hf_mem : MemLp f 2 volume)
    (hg_int : Integrable g volume) (hg_mem : MemLp g 2 volume) :
    ‖(hf_int.memLp_fourier_two hf_mem).toLp (𝓕 f) -
        (hg_int.memLp_fourier_two hg_mem).toLp (𝓕 g)‖ =
      ‖hf_mem.toLp f - hg_mem.toLp g‖ := by
  have hsub_int : Integrable (f - g) volume := hf_int.sub hg_int
  have hsub_mem : MemLp (f - g) 2 volume := hf_mem.sub hg_mem
  have hdiff_lp :
      (hf_int.memLp_fourier_two hf_mem).toLp (𝓕 f) -
        (hg_int.memLp_fourier_two hg_mem).toLp (𝓕 g) =
      (hsub_int.memLp_fourier_two hsub_mem).toLp (𝓕 (f - g)) := by
    refine Lp.ext ?_
    filter_upwards [Lp.coeFn_sub ((hf_int.memLp_fourier_two hf_mem).toLp (𝓕 f))
        ((hg_int.memLp_fourier_two hg_mem).toLp (𝓕 g)),
      (hf_int.memLp_fourier_two hf_mem).coeFn_toLp,
      (hg_int.memLp_fourier_two hg_mem).coeFn_toLp,
      (hsub_int.memLp_fourier_two hsub_mem).coeFn_toLp] with η h1 h2 h3 h4
    rw [h1, Pi.sub_apply, h2, h3, h4, ← Pi.sub_apply (𝓕 f) (𝓕 g), ← hf_int.fourier_sub hg_int]
  have hdom_eq : hf_mem.toLp f - hg_mem.toLp g = hsub_mem.toLp (f - g) := by
    refine Lp.ext ?_
    filter_upwards [Lp.coeFn_sub (hf_mem.toLp f) (hg_mem.toLp g),
      hf_mem.coeFn_toLp, hg_mem.coeFn_toLp, hsub_mem.coeFn_toLp] with x h1 h2 h3 h4
    rw [h1, Pi.sub_apply, h2, h3, h4]; rfl
  rw [hdiff_lp, hdom_eq, Lp.norm_toLp _ (hsub_int.memLp_fourier_two hsub_mem),
    Lp.norm_toLp _ hsub_mem, hsub_int.eLpNorm_fourier_two_eq hsub_mem]

private lemma norm_sub_complex_eq_norm_sub_real {n : ℕ}
    {fℂ gℂ : EuclideanSpace ℝ (Fin (n + 1)) → ℂ}
    (hf : MemLp fℂ 2 volume) (hg : MemLp gℂ 2 volume)
    {u v : Lp ℝ 2 (volume.restrict (⊤ : Opens (EuclideanSpace ℝ (Fin (n + 1)))))}
    (hu : (fun x ↦ ((u : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) x : ℂ)) =ᵐ[volume] fℂ)
    (hv : (fun x ↦ ((v : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) x : ℂ)) =ᵐ[volume] gℂ) :
    ‖hf.toLp fℂ - hg.toLp gℂ‖ = ‖u - v‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
  rw [l2_norm_sq_complex, l2_norm_sq_real]
  conv_rhs => arg 1; rw [Opens.coe_top, Measure.restrict_univ]
  have hsub : ((u - v : Lp ℝ 2 (volume.restrict (⊤ : Opens (EuclideanSpace ℝ (Fin (n + 1)))))) :
      EuclideanSpace ℝ (Fin (n + 1)) → ℝ) =ᵐ[volume] ↑u - ↑v := by
    simpa only [Opens.coe_top, Measure.restrict_univ] using Lp.coeFn_sub u v
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_sub (hf.toLp fℂ) (hg.toLp gℂ), hf.coeFn_toLp, hg.coeFn_toLp,
    hsub, hu, hv] with x hc1 hc2 hc3 hr1 hr2 hr3
  rw [hc1, Pi.sub_apply, hc2, hc3, hr1, Pi.sub_apply, ← hr2, ← hr3, ← Complex.ofReal_sub,
    Complex.norm_real, Real.norm_eq_abs, sq_abs]

private lemma integrable_and_integral_norm_sq_fourier_le_kappa {n : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin (n + 1)))}
    (hΩ_fin : volume (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))) ≠ ⊤)
    (d : DirichletEigenData Ω (fun _ ↦ 1)) (k : ℕ) :
    Integrable (fun ξ : EuclideanSpace ℝ (Fin (n + 1)) ↦
      ‖ξ‖ ^ 2 * ‖⟪InnerProductSpace.fourierExpRestrictLp
        (Ω : Set (EuclideanSpace ℝ (Fin (n + 1))))
        Ω.isOpen.measurableSet hΩ_fin ξ,
        lpOfReal (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))))
          (d.basis k)⟫_ℂ‖ ^ 2) (freqMeasure (n + 1)) ∧
    ∫ ξ : EuclideanSpace ℝ (Fin (n + 1)),
      ‖ξ‖ ^ 2 * ‖⟪InnerProductSpace.fourierExpRestrictLp
        (Ω : Set (EuclideanSpace ℝ (Fin (n + 1))))
        Ω.isOpen.measurableSet hΩ_fin ξ,
        lpOfReal (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))))
          (d.basis k)⟫_ℂ‖ ^ 2 ∂(freqMeasure (n + 1)) ≤
      d.kappa k := by
  let Ωset : Set (EuclideanSpace ℝ (Fin (n + 1))) := Ω
  obtain ⟨U, hU_def⟩ : ∃ U : TauCeti.W1p0 volume ⊤ 2,
      U = TauCeti.W1p0.extendByZeroL (le_top : Ω ≤ ⊤) (d.u k) := ⟨_, rfl⟩
  let fℂ : EuclideanSpace ℝ (Fin (n + 1)) → ℂ := fun x ↦
    Complex.ofReal (Ωset.indicator (d.basis k : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) x)
  have hf_memLp : MemLp fℂ 2 volume := by
    have hreal : MemLp (Ωset.indicator (d.basis k : EuclideanSpace ℝ (Fin (n + 1)) → ℝ)) 2 volume :=
      (memLp_indicator_iff_restrict Ω.isOpen.measurableSet.nullMeasurableSet).2
        (Lp.memLp (d.basis k))
    exact hreal.mono (Complex.ofRealCLM.continuous.comp_aestronglyMeasurable
      hreal.aestronglyMeasurable) (.of_forall fun x ↦ by
        dsimp only [fℂ]; rw [Complex.norm_real])
  have hU_val : (TauCeti.W1p.value U.1 : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) =ᵐ[volume]
      Ωset.indicator (d.basis k : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) := by
    have hcoe := TauCeti.coeFn_extendByZeroLpₗᵢ (𝕜 := ℝ) (μ := volume)
      Ω.isOpen.measurableSet.nullMeasurableSet
      (SetLike.coe_subset_coe.mpr (le_top : Ω ≤ ⊤)) (d.basis k)
    have hu : TauCeti.W1p.value U.1 = TauCeti.extendByZeroLpₗᵢ ℝ volume
        Ω.isOpen.measurableSet.nullMeasurableSet
        (SetLike.coe_subset_coe.mpr (le_top : Ω ≤ ⊤)) (d.basis k) := by
      rw [hU_def, TauCeti.W1p0.value_extendByZeroL (le_top : Ω ≤ ⊤) (d.u k), d.value_u k]
    rw [hu]
    simpa only [Opens.coe_top, Measure.restrict_univ] using hcoe
  have hU_grad_norm : ‖TauCeti.W1p.gradient U.1‖ ^ 2 = d.kappa k := by
    have henergy := d.energyFormH1_u_u k
    rw [TauCeti.PDE.energyFormH1_zero_zero_eq_setIntegral] at henergy
    have h1 : ‖TauCeti.W1p.gradient (d.u k).1‖ ^ 2 = d.kappa k := by
      rw [← TauCeti.W1p.integral_norm_gradient_sq_eq_norm_gradient_sq, ← henergy]
      refine integral_congr_ae (.of_forall fun x ↦ ?_)
      dsimp only
      rw [EuclideanSpace.real_norm_sq_eq]
      simp [TauCeti.PDE.matrixBilinearForm_apply, dotProduct, sq]
    have hg := TauCeti.W1p0.gradient_extendByZeroL (le_top : Ω ≤ ⊤) (d.u k)
    rw [hU_def, hg, LinearIsometry.norm_map, h1]
  obtain ⟨φseq, hφ_lim⟩ := exists_testFunction_tendsto_w1p_top U.1
  let φℂseq (m : ℕ) : EuclideanSpace ℝ (Fin (n + 1)) → ℂ := fun x ↦ (φseq m x : ℂ)
  have hL2_lim : Tendsto (fun m ↦ ‖(testFunComplexMemLp (φseq m)).toLp (φℂseq m) -
      hf_memLp.toLp fℂ‖) atTop (nhds 0) := by
    have hval_lim : Tendsto (fun m ↦
        TauCeti.W1p.value (TauCeti.W1p.ofTestFunctionₗ volume ⊤ 2 (φseq m)))
        atTop (nhds (TauCeti.W1p.value U.1)) := by
      simp_rw [← TauCeti.W1p.valueL_apply]
      exact (TauCeti.W1p.valueL.continuous.tendsto U.1).comp hφ_lim
    rw [tendsto_iff_norm_sub_tendsto_zero] at hval_lim
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun m ↦ ?_) hval_lim
    refine le_of_eq
      (norm_sub_complex_eq_norm_sub_real (testFunComplexMemLp (φseq m)) hf_memLp ?_ ?_)
    · filter_upwards [TauCeti.W1p.value_ofTestFunctionₗ_top_ae (mu := volume) (p := 2) (φseq m)]
        with x hx
      rw [hx]
    · filter_upwards [hU_val] with x hx
      dsimp only [fℂ]; rw [hx]
  let Fhat_m (m : ℕ) : Lp ℂ 2 volume :=
    ((testFunComplexIntegrable (φseq m)).memLp_fourier_two
      (testFunComplexMemLp (φseq m))).toLp (𝓕 (φℂseq m))
  have hfℂ_int : Integrable fℂ volume := by
    have : Fact (volume Ωset < ⊤) := ⟨hΩ_fin.lt_top⟩
    have : IsFiniteMeasure (volume.restrict Ωset) := inferInstance
    have h1 : Integrable (d.basis k : EuclideanSpace ℝ (Fin (n + 1)) → ℝ)
        (volume.restrict Ωset) := (Lp.memLp (d.basis k)).integrable one_le_two
    exact Complex.ofRealCLM.integrable_comp
      (IntegrableOn.integrable_indicator h1 Ω.isOpen.measurableSet)
  let Fhat : Lp ℂ 2 volume := (hfℂ_int.memLp_fourier_two hf_memLp).toLp (𝓕 fℂ)
  have hplanch_lim : Tendsto (fun m ↦ Fhat_m m) atTop (nhds Fhat) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun m ↦ ?_) hL2_lim
    rw [norm_fourier_toLp_sub (testFunComplexIntegrable (φseq m))
      (testFunComplexMemLp (φseq m)) hfℂ_int hf_memLp]
  obtain ⟨ns, hns_mono, hae_lim⟩ :=
    (MeasureTheory.tendstoInMeasure_of_tendsto_Lp hplanch_lim).exists_seq_tendsto_ae
  have h2pi_pos : 0 < 2 * Real.pi := by positivity
  have hae_ξ : ∀ᵐ ξ ∂(freqMeasure (n + 1)),
      Tendsto (fun r ↦ (𝓕 (φℂseq (ns r))) ((2 * Real.pi)⁻¹ • ξ))
        atTop (nhds ((𝓕 fℂ) ((2 * Real.pi)⁻¹ • ξ))) := by
    have hae_vol : ∀ᵐ η ∂volume,
        Tendsto (fun r ↦ (𝓕 (φℂseq (ns r))) η) atTop (nhds ((𝓕 fℂ) η)) := by
      have hae_all : ∀ᵐ η ∂volume, ∀ r : ℕ,
          (Fhat_m (ns r) : EuclideanSpace ℝ (Fin (n + 1)) → ℂ) η =
            (𝓕 (φℂseq (ns r))) η := by
        rw [ae_all_iff]
        intro r
        exact ((testFunComplexIntegrable (φseq (ns r))).memLp_fourier_two
          (testFunComplexMemLp (φseq (ns r)))).coeFn_toLp
      filter_upwards [hae_lim, hae_all,
        (hfℂ_int.memLp_fourier_two hf_memLp).coeFn_toLp] with η hη hfm hf0
      have heq_seq : (fun r ↦ (𝓕 (φℂseq (ns r))) η) =
          fun r ↦ (Fhat_m (ns r) : EuclideanSpace ℝ (Fin (n + 1)) → ℂ) η :=
        funext fun r ↦ (hfm r).symm
      rw [heq_seq, ← hf0]
      exact hη
    have hae_smul : ∀ᵐ ξ ∂volume,
        Tendsto (fun r ↦ (𝓕 (φℂseq (ns r))) ((2 * Real.pi)⁻¹ • ξ))
          atTop (nhds ((𝓕 fℂ) ((2 * Real.pi)⁻¹ • ξ))) :=
      (Measure.quasiMeasurePreserving_smul volume (inv_ne_zero h2pi_pos.ne')).ae hae_vol
    rw [freqMeasure_def]
    exact Measure.ae_smul_measure hae_smul _
  let μf := freqMeasure (n + 1)
  let G : ℕ → EuclideanSpace ℝ (Fin (n + 1)) → ℝ≥0∞ := fun r ξ ↦
    ENNReal.ofReal (‖ξ‖ ^ 2 * ‖(𝓕 (φℂseq (ns r))) ((2 * Real.pi)⁻¹ • ξ)‖ ^ 2)
  let Glim : EuclideanSpace ℝ (Fin (n + 1)) → ℝ≥0∞ := fun ξ ↦
    ENNReal.ofReal (‖ξ‖ ^ 2 * ‖(𝓕 fℂ) ((2 * Real.pi)⁻¹ • ξ)‖ ^ 2)
  have hG_aemeas : ∀ r, AEMeasurable (G r) μf := by
    intro r
    have hfour_aem : AEMeasurable (fun ξ : EuclideanSpace ℝ (Fin (n + 1)) ↦
        (𝓕 (φℂseq (ns r))) ((2 * Real.pi)⁻¹ • ξ)) μf := by
      have h1 := ((testFunComplexIntegrable (φseq (ns r))).memLp_fourier_two
        (testFunComplexMemLp (φseq (ns r)))).aestronglyMeasurable.aemeasurable
      have h1s := h1.comp_quasiMeasurePreserving
        (Measure.quasiMeasurePreserving_smul volume (inv_ne_zero h2pi_pos.ne'))
      dsimp only [μf]; rw [freqMeasure_def]
      exact h1s.smul_measure _
    exact ENNReal.measurable_ofReal.comp_aemeasurable
      ((continuous_norm.pow 2).aemeasurable.mul (hfour_aem.norm.pow_const 2))
  have hG_lim_ae : ∀ᵐ ξ ∂μf, Filter.liminf (fun r ↦ G r ξ) atTop = Glim ξ := by
    filter_upwards [hae_ξ] with ξ hξ
    have hcont : Continuous fun z : ℂ ↦ ENNReal.ofReal (‖ξ‖ ^ 2 * ‖z‖ ^ 2) :=
      ENNReal.continuous_ofReal.comp (continuous_const.mul (continuous_norm.pow 2))
    exact (hcont.continuousAt.tendsto.comp hξ).liminf_eq
  have hG_int_eq : ∀ r, (∫⁻ ξ, G r ξ ∂μf) =
      ENNReal.ofReal (‖TauCeti.W1p.gradient
        (TauCeti.W1p.ofTestFunctionₗ volume ⊤ 2 (φseq (ns r)))‖ ^ 2) :=
    fun r ↦ integrable_lintegral_fourier_testFunction (φseq (ns r))
  have hgrad_lim : Tendsto (fun r ↦ ENNReal.ofReal (‖TauCeti.W1p.gradient
      (TauCeti.W1p.ofTestFunctionₗ volume ⊤ 2 (φseq (ns r)))‖ ^ 2))
      atTop (nhds (ENNReal.ofReal (d.kappa k))) := by
    rw [← hU_grad_norm]
    have h1 : Tendsto (fun r ↦ TauCeti.W1p.gradient
        (TauCeti.W1p.ofTestFunctionₗ volume ⊤ 2 (φseq (ns r))))
        atTop (nhds (TauCeti.W1p.gradient U.1)) := by
      simp_rw [← TauCeti.W1p.gradientL_apply]
      exact (TauCeti.W1p.gradientL.continuous.tendsto U.1).comp (hφ_lim.comp hns_mono.tendsto_atTop)
    exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp
      ((continuous_norm.pow 2).continuousAt.tendsto.comp h1)
  have hfatou : ∫⁻ ξ, Glim ξ ∂μf ≤ ENNReal.ofReal (d.kappa k) := by
    rw [← lintegral_congr_ae hG_lim_ae]
    refine (MeasureTheory.lintegral_liminf_le' hG_aemeas).trans ?_
    simp_rw [hG_int_eq]
    exact le_of_eq hgrad_lim.liminf_eq
  have hlim_aem : AEMeasurable (fun ξ : EuclideanSpace ℝ (Fin (n + 1)) ↦
      ‖ξ‖ ^ 2 * ‖(𝓕 fℂ) ((2 * Real.pi)⁻¹ • ξ)‖ ^ 2) μf := by
    have h1 := (hfℂ_int.memLp_fourier_two hf_memLp).aestronglyMeasurable.aemeasurable
    have h1s := h1.comp_quasiMeasurePreserving
      (Measure.quasiMeasurePreserving_smul volume (inv_ne_zero h2pi_pos.ne'))
    dsimp only [μf]; rw [freqMeasure_def]
    exact ((continuous_norm.pow 2).aemeasurable.mul ((h1s.smul_measure _).norm.pow_const 2))
  have hlim_int : Integrable (fun ξ : EuclideanSpace ℝ (Fin (n + 1)) ↦
      ‖ξ‖ ^ 2 * ‖(𝓕 fℂ) ((2 * Real.pi)⁻¹ • ξ)‖ ^ 2) μf := by
    refine ⟨hlim_aem.aestronglyMeasurable, ?_⟩
    dsimp only [HasFiniteIntegral]
    simp_rw [← ofReal_norm, Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))]
    exact hfatou.trans_lt ENNReal.ofReal_lt_top
  have hbound : ∫ ξ : EuclideanSpace ℝ (Fin (n + 1)),
      ‖ξ‖ ^ 2 * ‖(𝓕 fℂ) ((2 * Real.pi)⁻¹ • ξ)‖ ^ 2 ∂μf ≤ d.kappa k := by
    rw [integral_eq_lintegral_of_nonneg_ae
        (.of_forall fun _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _))
        hlim_int.aestronglyMeasurable,
      ← ENNReal.toReal_ofReal (d.kappa_pos k).le]
    exact ENNReal.toReal_mono ENNReal.ofReal_ne_top hfatou
  have hpt_inner :
      (fun ξ : EuclideanSpace ℝ (Fin (n + 1)) ↦
        ‖ξ‖ ^ 2 * ‖⟪InnerProductSpace.fourierExpRestrictLp Ωset Ω.isOpen.measurableSet hΩ_fin ξ,
          lpOfReal (volume.restrict Ωset) (d.basis k)⟫_ℂ‖ ^ 2) =
      fun ξ ↦ ‖ξ‖ ^ 2 * ‖(𝓕 fℂ) ((2 * Real.pi)⁻¹ • ξ)‖ ^ 2 := by
    ext ξ
    dsimp only [fℂ, Ωset]
    congr 3
    exact (fourier_indicator_eq_inner_fourierExpRestrictLp hΩ_fin (d.basis k) ξ).symm
  rw [hpt_inner]
  exact ⟨hlim_int, hbound⟩

/-- Li–Yau Riesz-mean upper bound for the Dirichlet Laplacian:
for every open set `Ω ⊆ ℝⁿ⁺¹` of finite Lebesgue measure and `lam : ℝ`,
`rieszSum d.kappa lam ≤ volume.real Ω * ∫ ξ, max (lam - ‖ξ‖²) 0 ∂freqMeasure (n + 1)`. -/
theorem rieszSum_laplacian_le_liYau {n : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin (n + 1)))}
    (hΩ_fin : volume (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))) ≠ ⊤)
    (d : DirichletEigenData Ω (fun _ ↦ 1)) (lam : ℝ) :
    rieszSum d.kappa lam ≤
      volume.real (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))) *
        ∫ ξ : EuclideanSpace ℝ (Fin (n + 1)),
          max (lam - ‖ξ‖ ^ 2) 0 ∂freqMeasure (n + 1) := by
  let Ωset : Set (EuclideanSpace ℝ (Fin (n + 1))) := Ω
  let μf := freqMeasure (n + 1)
  let fe (ξ : EuclideanSpace ℝ (Fin (n + 1))) : Lp ℂ 2 (volume.restrict Ωset) :=
    InnerProductSpace.fourierExpRestrictLp Ωset Ω.isOpen.measurableSet hΩ_fin ξ
  let w (k : ℕ) (ξ : EuclideanSpace ℝ (Fin (n + 1))) : ℝ :=
    ‖⟪fe ξ, lpOfReal (volume.restrict Ωset) (d.basis k)⟫_ℂ‖ ^ 2
  have hover : InnerProductSpace.IsOverfilling ℂ μf fe := by
    dsimp only [μf]; rw [freqMeasure_def]
    exact InnerProductSpace.isOverfilling_fourierExpRestrictLp Ωset Ω.isOpen.measurableSet hΩ_fin
  have hw_int : ∀ k, Integrable (w k) μf := fun k ↦
    hover.integrable_norm_inner_sq (lpOfReal (volume.restrict Ωset) (d.basis k))
  have hw_one : ∀ k, ∫ ξ, w k ξ ∂μf = 1 := by
    intro k
    have h1 := (hover.norm_sq_eq_integral (lpOfReal (volume.restrict Ωset) (d.basis k))).symm
    have hnorm : ‖lpOfReal (volume.restrict Ωset) (d.basis k)‖ = 1 := by
      rw [norm_lpOfReal, d.basis.orthonormal.1 k]
    rwa [hnorm, one_pow] at h1
  have hfe_int := fun k ↦ integrable_and_integral_norm_sq_fourier_le_kappa hΩ_fin d k
  have hw_xi_int : ∀ k, Integrable (fun ξ ↦ ‖ξ‖ ^ 2 * w k ξ) μf := fun k ↦ (hfe_int k).1
  have hw_xi_sq : ∀ k, ∫ ξ, ‖ξ‖ ^ 2 * w k ξ ∂μf ≤ d.kappa k := fun k ↦ (hfe_int k).2
  have hfe_norm_sq : ∀ ξ : EuclideanSpace ℝ (Fin (n + 1)), ‖fe ξ‖ ^ 2 = volume.real Ωset := by
    intro ξ
    rw [l2_norm_sq_complex]
    have hae : (fun x ↦ ‖(fe ξ : EuclideanSpace ℝ (Fin (n + 1)) → ℂ) x‖ ^ 2) =ᵐ[
        volume.restrict Ωset] fun _ ↦ (1 : ℝ) := by
      filter_upwards [InnerProductSpace.coeFn_fourierExpRestrictLp Ωset Ω.isOpen.measurableSet
        hΩ_fin ξ] with x hx
      rw [hx, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, one_pow]
    rw [integral_congr_ae hae, integral_const, smul_eq_mul, mul_one, Measure.real,
      Measure.restrict_apply_univ]
    rfl
  have hsum_w_le : ∀ (s : Finset ℕ) (ξ : EuclideanSpace ℝ (Fin (n + 1))),
      ∑ k ∈ s, w k ξ ≤ volume.real Ωset := by
    intro s ξ
    have hlp :
        HasSum (fun k : ℕ ↦ ‖(d.basisℂ.repr (fe ξ) : ℕ → ℂ) k‖ ^ 2)
          (‖d.basisℂ.repr (fe ξ)‖ ^ 2) := by
      simpa using lp.hasSum_norm (p := 2) (by norm_num) (d.basisℂ.repr (fe ξ))
    rw [d.basisℂ.repr.norm_map (fe ξ), hfe_norm_sq ξ] at hlp
    have hhas : HasSum (fun k : ℕ ↦ w k ξ) (volume.real Ωset) :=
      hlp.congr_fun fun k ↦ by
        rw [d.basisℂ.repr_apply_apply, d.basisℂ_apply, norm_inner_symm]
    calc ∑ k ∈ s, w k ξ
        ≤ ∑' k : ℕ, w k ξ := hhas.summable.sum_le_tsum s (fun _ _ ↦ sq_nonneg _)
      _ = volume.real Ωset := hhas.tsum_eq
  have hw_le_vol : ∀ (k : ℕ) (ξ : EuclideanSpace ℝ (Fin (n + 1))), w k ξ ≤ volume.real Ωset := by
    intro k ξ
    simpa only [Finset.sum_singleton] using hsum_w_le {k} ξ
  have hint_pos : ∀ k : ℕ, Integrable (fun ξ ↦ max (lam - ‖ξ‖ ^ 2) 0 * w k ξ) μf := by
    intro k
    refine ((integrable_max_lam_sub_norm_sq (n + 1) lam).const_mul (volume.real Ωset)).mono'
      (((continuous_id.max continuous_const).comp
        (continuous_const.sub (continuous_norm.pow 2))).aestronglyMeasurable.mul
        (hw_int k).aestronglyMeasurable) (.of_forall fun ξ ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (le_max_right _ _) (sq_nonneg _)),
      mul_comm (volume.real Ωset)]
    exact mul_le_mul_of_nonneg_left (hw_le_vol k ξ) (le_max_right _ _)
  have hsingle_k : ∀ k : ℕ, lam - d.kappa k ≤ ∫ ξ, max (lam - ‖ξ‖ ^ 2) 0 * w k ξ ∂μf := by
    intro k
    have hsplit : (fun ξ ↦ (lam - ‖ξ‖ ^ 2) * w k ξ) =
        fun ξ ↦ lam * w k ξ - ‖ξ‖ ^ 2 * w k ξ := by
      ext ξ; ring
    have hint_diff : Integrable (fun ξ ↦ (lam - ‖ξ‖ ^ 2) * w k ξ) μf := by
      rw [hsplit]
      exact ((hw_int k).const_mul lam).sub (hw_xi_int k)
    calc lam - d.kappa k
        ≤ lam * 1 - ∫ ξ, ‖ξ‖ ^ 2 * w k ξ ∂μf := by linarith [hw_xi_sq k]
      _ = ∫ ξ, lam * w k ξ ∂μf - ∫ ξ, ‖ξ‖ ^ 2 * w k ξ ∂μf := by
          rw [integral_const_mul, hw_one k]
      _ = ∫ ξ, (lam - ‖ξ‖ ^ 2) * w k ξ ∂μf := by
          rw [← integral_sub ((hw_int k).const_mul lam) (hw_xi_int k), ← hsplit]
      _ ≤ ∫ ξ, max (lam - ‖ξ‖ ^ 2) 0 * w k ξ ∂μf :=
          integral_mono hint_diff (hint_pos k) fun ξ ↦
            mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)
  let s := (finite_setOf_lt_of_tendsto d.kappa_tendsto lam).toFinset
  rw [rieszSum_eq_sum_finset_of_tendsto d.kappa_tendsto lam]
  calc ∑ k ∈ s, (lam - d.kappa k)
      ≤ ∑ k ∈ s, ∫ ξ, max (lam - ‖ξ‖ ^ 2) 0 * w k ξ ∂μf := Finset.sum_le_sum fun k _ ↦ hsingle_k k
    _ = ∫ ξ, ∑ k ∈ s, max (lam - ‖ξ‖ ^ 2) 0 * w k ξ ∂μf :=
        (integral_finsetSum s fun k _ ↦ hint_pos k).symm
    _ ≤ ∫ ξ, max (lam - ‖ξ‖ ^ 2) 0 * volume.real Ωset ∂μf := by
        refine integral_mono (integrable_finsetSum s fun k _ ↦ hint_pos k)
          ((integrable_max_lam_sub_norm_sq (n + 1) lam).mul_const _) fun ξ ↦ ?_
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left (hsum_w_le s ξ) (le_max_right _ _)
    _ = volume.real Ωset * ∫ ξ, max (lam - ‖ξ‖ ^ 2) 0 ∂μf := by
        rw [integral_mul_const, mul_comm]

/-- Weyl's law for the Euclidean Dirichlet Laplacian:
for every open set `Ω ⊆ ℝⁿ⁺¹` of finite Lebesgue measure and Dirichlet eigen-data `d`,
`λ ^ (-1 - (n+1)/2) * rieszSum d.kappa λ → volume.real Ω * weylConstantEuclidean n` as `λ → ∞`. -/
theorem tendsto_rieszSum_laplacian {n : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin (n + 1)))}
    (hΩ_fin : volume (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))) ≠ ⊤)
    (d : DirichletEigenData Ω (fun _ ↦ 1)) :
    Tendsto
      (fun lam : ℝ ↦ lam ^ (-1 - ((n + 1 : ℕ) : ℝ) / 2) * rieszSum d.kappa lam)
      atTop
      (nhds (volume.real (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))) *
        weylConstantEuclidean n)) := by
  let L : ℝ := volume.real (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))) * weylConstantEuclidean n
  have hinf : (L : EReal) ≤
      Filter.liminf
        (fun lam : ℝ ↦
          ((lam ^ (-1 - ((n + 1 : ℕ) : ℝ) / 2) * rieszSum d.kappa lam : ℝ) : EReal))
        atTop :=
    liminf_rieszSum_laplacian_ge hΩ_fin d
  have hsup : Filter.limsup
      (fun lam : ℝ ↦
        ((lam ^ (-1 - ((n + 1 : ℕ) : ℝ) / 2) * rieszSum d.kappa lam : ℝ) : EReal))
      atTop ≤ (L : EReal) := by
    have hev : ∀ᶠ lam : ℝ in atTop,
        ((lam ^ (-1 - ((n + 1 : ℕ) : ℝ) / 2) * rieszSum d.kappa lam : ℝ) : EReal) ≤
          (L : EReal) := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with lam hlam
      rw [EReal.coe_le_coe_iff]
      have hup := rieszSum_laplacian_le_liYau hΩ_fin d lam
      rw [integral_max_lam_sub_norm_sq_eq n hlam] at hup
      have hpow_neg : lam ^ (-1 - ((n + 1 : ℕ) : ℝ) / 2) =
          (lam ^ (1 + ((n + 1 : ℕ) : ℝ) / 2))⁻¹ := by
        rw [← Real.rpow_neg hlam.le]
        congr 1; ring
      have hpow_pos : 0 < lam ^ (1 + ((n + 1 : ℕ) : ℝ) / 2) := Real.rpow_pos_of_pos hlam _
      calc lam ^ (-1 - ((n + 1 : ℕ) : ℝ) / 2) * rieszSum d.kappa lam
          ≤ lam ^ (-1 - ((n + 1 : ℕ) : ℝ) / 2) *
              (volume.real (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))) *
                (lam ^ (1 + ((n + 1 : ℕ) : ℝ) / 2) * weylConstantEuclidean n)) :=
            mul_le_mul_of_nonneg_left hup (Real.rpow_nonneg hlam.le _)
        _ = (lam ^ (1 + ((n + 1 : ℕ) : ℝ) / 2))⁻¹ * lam ^ (1 + ((n + 1 : ℕ) : ℝ) / 2) * L := by
            rw [hpow_neg]; dsimp only [L]; ring
        _ = L := by rw [inv_mul_cancel₀ hpow_pos.ne', one_mul]
    exact (limsup_le_limsup hev).trans_eq (limsup_const (L : EReal))
  exact EReal.tendsto_coe.mp (tendsto_of_le_liminf_of_limsup_le hinf hsup)

end EuclideanWeylUpper

end Papers.arxiv_2406_16657
