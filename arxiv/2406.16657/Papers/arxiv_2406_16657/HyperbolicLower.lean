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

public import Papers.arxiv_2406_16657.HyperbolicSymbol

/-!
# Hyperbolic Dirichlet Riesz Lower Bound (Theorem 3.2)

Formalization of Section 3.2 (`main.tex` lines `313–355`), specifically `Theorem 3.2`
(`main.tex` lines `313–315`, proof at lines `317–355`, including `\label{low}` at line `333` and
`\label{lowerH}` at line `343`), of Timon Ruben Weinmann, *The Coherent State Transform and an
Application to the Hyperbolic Laplacian* (`arXiv:2406.16657v2`), proving the eroded-domain Riesz
lower bound (`rieszSum_hyperbolic_lower_bound_eroded`) and `liminf` Weyl bound
(`liminf_rieszSum_hyperbolic_ge`) for `H = -∂_{x₁}² - e^{2x₁} Δ_{\tilde{x}}` under standard
Lean axioms.
-/

public section

noncomputable section

open Bornology Filter MeasureTheory Set Topology TopologicalSpace
open scoped Distributions ENNReal FourierTransform InnerProductSpace Matrix NNReal

namespace Papers.arxiv_2406_16657

/-! ### Theorem 3.2: Eroded-Domain Riesz Lower Bound and `liminf` Weyl Bound -/

section HyperbolicLowerBound

private lemma memLp_energyIntegrand_hyperbolic {n : ℕ}
    (U : Opens (EuclideanSpace ℝ (Fin (n + 1))))
    (hU_bdd : IsBounded (U : Set (EuclideanSpace ℝ (Fin (n + 1))))) :
    MemLp (fun x ↦ TauCeti.PDE.energyIntegrand (hyperbolicCoeff n x) 0 0) ⊤
      (volume.restrict U) := by
  obtain ⟨_, _, hellip⟩ := uniformlyEllipticOn_hyperbolicCoeff (n := n) hU_bdd
  exact TauCeti.PDE.memLp_energyIntegrand_of_bounds (beta := 0) (gamma := 0)
    hellip.upper_nonneg (aestronglyMeasurable_hyperbolicCoeff n _) aestronglyMeasurable_const
    aestronglyMeasurable_const (fun _x hx eta xi ↦ hellip.upper_bound hx eta xi)
    (fun _ _ ↦ by simp) (fun _ _ ↦ by simp)

private lemma energyFormH1_hyperbolic_symm {n : ℕ}
    (U : Opens (EuclideanSpace ℝ (Fin (n + 1)))) (u v : TauCeti.W1p0 volume U 2) :
    TauCeti.PDE.energyFormH1 (hyperbolicCoeff n) 0 0 u.1 v.1 =
    TauCeti.PDE.energyFormH1 (hyperbolicCoeff n) 0 0 v.1 u.1 :=
  TauCeti.PDE.energyFormH1_comm_of_isSymm_ae (.of_forall fun _ ↦ Matrix.isSymm_diagonal _) u.1 v.1

private lemma continuous_matrixBilinearForm_hyperbolic {n : ℕ} :
    Continuous fun q : EuclideanSpace ℝ (Fin (n + 1)) ×
      (EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1))) ↦
      TauCeti.PDE.matrixBilinearForm (hyperbolicCoeff n q.1) q.2.1 q.2.2 := by
  simp only [TauCeti.PDE.matrixBilinearForm_apply, hyperbolicCoeff_def, dotProduct,
    Matrix.mulVec_diagonal]
  have hterm : ∀ j : Fin (n + 1), Continuous fun q : EuclideanSpace ℝ (Fin (n + 1)) ×
      (EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1))) ↦
      q.2.1 j * ((if j = 0 then (1 : ℝ) else Real.exp (2 * q.1 0)) * q.2.2 j) := by
    intro j
    have hc1 : Continuous fun q : EuclideanSpace ℝ (Fin (n + 1)) ×
        (EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1))) ↦ q.2.1 j :=
      (EuclideanSpace.proj (𝕜 := ℝ) j).continuous.comp (continuous_fst.comp continuous_snd)
    have hc2 : Continuous fun q : EuclideanSpace ℝ (Fin (n + 1)) ×
        (EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1))) ↦ q.2.2 j :=
      (EuclideanSpace.proj (𝕜 := ℝ) j).continuous.comp (continuous_snd.comp continuous_snd)
    by_cases hj : j = 0
    · subst hj; simp only [↓reduceIte, one_mul]; exact hc1.mul hc2
    · simp only [hj, ↓reduceIte]
      have hexp : Continuous fun q : EuclideanSpace ℝ (Fin (n + 1)) ×
          (EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1))) ↦
          Real.exp (2 * q.1 0) :=
        Real.continuous_exp.comp (continuous_const.mul
          ((EuclideanSpace.proj (𝕜 := ℝ) 0).continuous.comp continuous_fst))
      exact hc1.mul (hexp.mul hc2)
  have hsum : ∀ s : Finset (Fin (n + 1)), Continuous fun q : EuclideanSpace ℝ (Fin (n + 1)) ×
      (EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1))) ↦
      ∑ j ∈ s, q.2.1 j * ((if j = 0 then (1 : ℝ) else Real.exp (2 * q.1 0)) * q.2.2 j) := by
    intro s; induction s using Finset.induction_on with
    | empty => simpa using continuous_const
    | insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      exact (hterm a).add ih
  exact hsum Finset.univ

private lemma aestronglyMeasurable_matrixBilinearForm_hyperbolic {n : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin (n + 1)))}
    (u v : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1)))
    (hu : AEStronglyMeasurable u μ) (hv : AEStronglyMeasurable v μ) :
    AEStronglyMeasurable
      (fun x ↦ TauCeti.PDE.matrixBilinearForm (hyperbolicCoeff n x) (u x) (v x)) μ :=
  (continuous_matrixBilinearForm_hyperbolic.measurable.comp_aemeasurable
    (measurable_id.aemeasurable.prodMk
      (hu.aemeasurable.prodMk hv.aemeasurable))).aestronglyMeasurable

private lemma energyFormH1_hyperbolic_coercive {n : ℕ}
    (U : Opens (EuclideanSpace ℝ (Fin (n + 1))))
    (hU_bdd : IsBounded (U : Set (EuclideanSpace ℝ (Fin (n + 1))))) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ v : TauCeti.W1p0 volume U 2,
      c₀ * ‖TauCeti.W1p.gradient (v : TauCeti.W1p volume U 2)‖ ^ 2 ≤
        TauCeti.PDE.energyFormH1 (hyperbolicCoeff n) 0 0
          (v : TauCeti.W1p volume U 2) (v : TauCeti.W1p volume U 2) := by
  obtain ⟨c₀, _, hellip⟩ := uniformlyEllipticOn_hyperbolicCoeff (n := n) hU_bdd
  obtain ⟨_, C₀, hellip'⟩ := uniformlyEllipticOn_hyperbolicCoeff (n := n) hU_bdd
  refine ⟨c₀, hellip.pos, fun v ↦ ?_⟩
  let gv := TauCeti.W1p.gradient (v : TauCeti.W1p volume U 2)
  have hgrad_sq : ‖gv‖ ^ 2 = ∫ x, ‖gv x‖ ^ 2 ∂(volume.restrict U) :=
    (TauCeti.W1p.integral_norm_gradient_sq_eq_norm_gradient_sq
      (v : TauCeti.W1p volume U 2)).symm
  have hg_int : Integrable (fun x ↦ c₀ * ‖gv x‖ ^ 2) (volume.restrict U) :=
    ((Lp.memLp gv).integrable_norm_pow two_ne_zero).const_mul c₀
  have hmb_int : Integrable
      (fun x ↦ TauCeti.PDE.matrixBilinearForm (hyperbolicCoeff n x) (gv x) (gv x))
      (volume.restrict U) := by
    refine Integrable.mono'
      (((Lp.memLp gv).integrable_norm_pow two_ne_zero).const_mul C₀)
      (aestronglyMeasurable_matrixBilinearForm_hyperbolic gv gv
        (Lp.aestronglyMeasurable gv) (Lp.aestronglyMeasurable gv)) ?_
    filter_upwards [ae_restrict_mem U.isOpen.measurableSet] with x hx
    rw [TauCeti.PDE.matrixBilinearForm_apply, Real.norm_eq_abs, sq, ← mul_assoc]
    exact hellip'.upper_bound hx (gv x) (gv x)
  calc c₀ * ‖gv‖ ^ 2
      = c₀ * ∫ x, ‖gv x‖ ^ 2 ∂(volume.restrict U) := by rw [hgrad_sq]
    _ = ∫ x, c₀ * ‖gv x‖ ^ 2 ∂(volume.restrict U) := (integral_const_mul _ _).symm
    _ ≤ ∫ x, TauCeti.PDE.matrixBilinearForm (hyperbolicCoeff n x) (gv x) (gv x)
          ∂(volume.restrict U) := by
        refine integral_mono_ae hg_int hmb_int ?_
        filter_upwards [ae_restrict_mem U.isOpen.measurableSet] with x hx
        rw [TauCeti.PDE.matrixBilinearForm_apply, ← Matrix.toQuadraticForm'_apply]
        exact hellip.lower_bound hx (gv x)
    _ = TauCeti.PDE.energyFormH1 (hyperbolicCoeff n) 0 0
          (v : TauCeti.W1p volume U 2) (v : TauCeti.W1p volume U 2) :=
        (TauCeti.PDE.energyFormH1_zero_zero_eq_setIntegral _ _ _).symm

private lemma energyFormH1_hyperbolic_testFunction {n : ℕ}
    (U : Opens (EuclideanSpace ℝ (Fin (n + 1)))) (φ : 𝓓(U, ℝ)) :
    TauCeti.PDE.energyFormH1 (hyperbolicCoeff n) 0 0
      (TauCeti.W1p.ofTestFunctionₗ volume U 2 φ)
      (TauCeti.W1p.ofTestFunctionₗ volume U 2 φ) =
      ∫ x, ((partialCoord φ 0 x) ^ 2 +
        Real.exp (2 * x 0) * ∑ j : Fin n, (partialCoord φ j.succ x) ^ 2) := by
  let w : TauCeti.W1p volume U 2 := TauCeti.W1p.ofTestFunctionₗ volume U 2 φ
  change TauCeti.PDE.energyFormH1 (hyperbolicCoeff n) 0 0 w w = _
  rw [TauCeti.PDE.energyFormH1_zero_zero_eq_setIntegral]
  have hae : (fun x ↦ TauCeti.PDE.matrixBilinearForm (hyperbolicCoeff n x)
        (TauCeti.W1p.gradient w x) (TauCeti.W1p.gradient w x)) =ᵐ[volume.restrict U]
      fun x ↦ (partialCoord φ 0 x) ^ 2 +
        Real.exp (2 * x 0) * ∑ j : Fin n, (partialCoord φ j.succ x) ^ 2 := by
    filter_upwards [TauCeti.gradientTestFunctionLp_apply_ae (mu := volume) (Omega := U) 2 φ]
      with x hx
    have hw_grad : TauCeti.W1p.gradient w =
        TauCeti.gradientTestFunctionLp (mu := volume) (Omega := U) 2 φ :=
      TauCeti.W1p.gradient_ofTestFunctionₗ φ
    rw [hw_grad, hx]
    have hcoord : ∀ i : Fin (n + 1),
        (_root_.gradient (φ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) x) i = partialCoord φ i x := by
      intro i
      have hi : ⟪EuclideanSpace.single i (1 : ℝ),
          _root_.gradient (φ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) x⟫_ℝ =
          fderiv ℝ (φ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) x (EuclideanSpace.single i 1) := by
        rw [_root_.gradient, real_inner_comm, InnerProductSpace.toDual_symm_apply]
      have hinner : ⟪EuclideanSpace.single i (1 : ℝ),
          _root_.gradient (φ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) x⟫_ℝ =
          (_root_.gradient (φ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) x) i := by
        rw [EuclideanSpace.inner_single_left]; simp
      rw [← hinner, hi, partialCoord_def]
    simp only [TauCeti.PDE.matrixBilinearForm_apply, hyperbolicCoeff_def, dotProduct,
      Matrix.mulVec_diagonal, hcoord]
    rw [Fin.sum_univ_succ]; simp only [Fin.succ_ne_zero, ↓reduceIte, Finset.mul_sum, sq]
    congr 1
    · ring
    · exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [integral_congr_ae hae, ← integral_indicator U.isOpen.measurableSet]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  by_cases hxU : x ∈ (U : Set (EuclideanSpace ℝ (Fin (n + 1))))
  · simp [hxU]
  · simp only [hxU, not_false_eq_true, indicator_of_notMem]
    have h0 : (φ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) =ᶠ[𝓝 x] 0 :=
      notMem_tsupport_iff_eventuallyEq.mp fun h ↦ hxU (φ.tsupport_subset h)
    have hp0 : ∀ i : Fin (n + 1), partialCoord φ i x = 0 := fun i ↦ by
      simp [partialCoord_def, h0.fderiv_eq]
    simp [hp0]

private lemma l2_norm_sq_eq_integral_normed {α E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] (f : Lp E 2 μ) :
    ‖f‖ ^ 2 = ∫ x, ‖f x‖ ^ 2 ∂μ := by
  rw [Lp.norm_def,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
      (Lp.aestronglyMeasurable f),
    integral_eq_lintegral_of_nonneg_ae (.of_forall fun _ ↦ sq_nonneg _)
      ((Lp.memLp f).integrable_norm_pow two_ne_zero).aestronglyMeasurable]
  simp only [ENNReal.toReal_ofNat, one_div]
  rw [← ENNReal.toReal_pow, ← ENNReal.rpow_natCast _ 2, ← ENNReal.rpow_mul,
    show (2 : ℝ)⁻¹ * ((2 : ℕ) : ℝ) = 1 by norm_num, ENNReal.rpow_one]
  congr 2; ext x; rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm, ENNReal.rpow_two]

private lemma integral_norm_mul_norm_le {α E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] (f g : Lp E 2 μ) :
    ∫ x, ‖f x‖ * ‖g x‖ ∂μ ≤ ‖f‖ * ‖g‖ := by
  have hf_int : Integrable (fun x ↦ ‖f x‖ ^ 2) μ :=
    ((Lp.memLp f).integrable_norm_rpow two_ne_zero ENNReal.ofNat_ne_top).congr
      (.of_forall fun _ ↦ by norm_num)
  have hg_int : Integrable (fun x ↦ ‖g x‖ ^ 2) μ :=
    ((Lp.memLp g).integrable_norm_rpow two_ne_zero ENNReal.ofNat_ne_top).congr
      (.of_forall fun _ ↦ by norm_num)
  have hfg_int : Integrable (fun x ↦ ‖f x‖ * ‖g x‖) μ :=
    (Lp.memLp f).norm.integrable_mul (Lp.memLp g).norm
  by_cases hf0 : ‖f‖ = 0
  · have hae : (f : α → E) =ᵐ[μ] 0 := by rw [norm_eq_zero.mp hf0]; exact Lp.coeFn_zero E 2 μ
    have h0 : ∫ x, ‖f x‖ * ‖g x‖ ∂μ = 0 :=
      integral_eq_zero_of_ae (hae.mono fun x hx ↦ by simp [hx])
    simp [h0, hf0]
  · by_cases hg0 : ‖g‖ = 0
    · have hae : (g : α → E) =ᵐ[μ] 0 := by rw [norm_eq_zero.mp hg0]; exact Lp.coeFn_zero E 2 μ
      have h0 : ∫ x, ‖f x‖ * ‖g x‖ ∂μ = 0 :=
        integral_eq_zero_of_ae (hae.mono fun x hx ↦ by simp [hx])
      simp [h0, hg0]
    · have hfp : 0 < ‖f‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hf0)
      have hgp : 0 < ‖g‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hg0)
      have hpt : ∀ x, ‖f x‖ * ‖g x‖ ≤
          (‖g‖ / (2 * ‖f‖)) * ‖f x‖ ^ 2 + (‖f‖ / (2 * ‖g‖)) * ‖g x‖ ^ 2 := by
        intro x
        have hsq : 0 ≤ (‖g‖ * ‖f x‖ - ‖f‖ * ‖g x‖) ^ 2 := sq_nonneg _
        have hmul : 0 < 2 * ‖f‖ * ‖g‖ := by positivity
        rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_add_div _ _ (by positivity) (by positivity),
          le_div_iff₀ (by positivity)]
        nlinarith [sq_nonneg ‖f‖, sq_nonneg ‖g‖]
      have hbound : ∫ x, ‖f x‖ * ‖g x‖ ∂μ ≤
          ∫ x, ((‖g‖ / (2 * ‖f‖)) * ‖f x‖ ^ 2 + (‖f‖ / (2 * ‖g‖)) * ‖g x‖ ^ 2) ∂μ :=
        integral_mono hfg_int ((hf_int.const_mul _).add (hg_int.const_mul _)) hpt
      rw [integral_add (hf_int.const_mul _) (hg_int.const_mul _),
        integral_const_mul, integral_const_mul, ← l2_norm_sq_eq_integral_normed f,
        ← l2_norm_sq_eq_integral_normed g] at hbound
      refine hbound.trans_eq ?_
      field_simp; ring

private lemma energyFormH1_hyperbolic_upper_bound {n : ℕ}
    (U : Opens (EuclideanSpace ℝ (Fin (n + 1))))
    (hU_bdd : IsBounded (U : Set (EuclideanSpace ℝ (Fin (n + 1))))) :
    ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ u v : TauCeti.W1p0 volume U 2,
      |TauCeti.PDE.energyFormH1 (hyperbolicCoeff n) 0 0
        (u : TauCeti.W1p volume U 2) (v : TauCeti.W1p volume U 2)| ≤
        C₀ * ‖TauCeti.W1p.gradient (u : TauCeti.W1p volume U 2)‖ *
          ‖TauCeti.W1p.gradient (v : TauCeti.W1p volume U 2)‖ := by
  obtain ⟨_, C₀, hellip⟩ := uniformlyEllipticOn_hyperbolicCoeff (n := n) hU_bdd
  refine ⟨C₀, hellip.upper_nonneg, fun u v ↦ ?_⟩
  rw [TauCeti.PDE.energyFormH1_zero_zero_eq_setIntegral]
  let gv := TauCeti.W1p.gradient (v : TauCeti.W1p volume U 2)
  let gu := TauCeti.W1p.gradient (u : TauCeti.W1p volume U 2)
  have hmb_int : Integrable
      (fun x ↦ TauCeti.PDE.matrixBilinearForm (hyperbolicCoeff n x) (gv x) (gu x))
      (volume.restrict U) := by
    refine Integrable.mono'
      (((Lp.memLp gv).norm.integrable_mul (Lp.memLp gu).norm).const_mul C₀)
      (aestronglyMeasurable_matrixBilinearForm_hyperbolic gv gu
        (Lp.aestronglyMeasurable gv) (Lp.aestronglyMeasurable gu)) ?_
    filter_upwards [ae_restrict_mem U.isOpen.measurableSet] with x hx
    rw [TauCeti.PDE.matrixBilinearForm_apply, Real.norm_eq_abs]
    exact (hellip.upper_bound hx (gv x) (gu x)).trans_eq (mul_assoc _ _ _)
  have h1 : |∫ x in U, TauCeti.PDE.matrixBilinearForm (hyperbolicCoeff n x) (gv x) (gu x)| ≤
      ∫ x in U, C₀ * (‖gv x‖ * ‖gu x‖) := by
    refine abs_integral_le_integral_abs.trans (integral_mono_ae hmb_int.abs
      (((Lp.memLp gv).norm.integrable_mul (Lp.memLp gu).norm).const_mul C₀) ?_)
    filter_upwards [ae_restrict_mem U.isOpen.measurableSet] with x hx
    rw [TauCeti.PDE.matrixBilinearForm_apply]
    exact (hellip.upper_bound hx (gv x) (gu x)).trans_eq (mul_assoc _ _ _)
  calc |∫ x in U, TauCeti.PDE.matrixBilinearForm (hyperbolicCoeff n x) (gv x) (gu x)|
      ≤ ∫ x in U, C₀ * (‖gv x‖ * ‖gu x‖) := h1
    _ = C₀ * ∫ x in U, ‖gv x‖ * ‖gu x‖ := integral_const_mul _ _
    _ ≤ C₀ * (‖gv‖ * ‖gu‖) :=
        mul_le_mul_of_nonneg_left (integral_norm_mul_norm_le gv gu) hellip.upper_nonneg
    _ = C₀ * ‖gu‖ * ‖gv‖ := by ring

private lemma integrable_tsum_riesz_inner {n : ℕ}
    {U : Opens (EuclideanSpace ℝ (Fin (n + 1)))}
    (dU : DirichletEigenData U (hyperbolicCoeff n)) (lam : ℝ)
    {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {e : α → Lp ℂ 2 (volume.restrict (U : Set (EuclideanSpace ℝ (Fin (n + 1)))))}
    (he : InnerProductSpace.IsOverfilling ℂ μ e) :
    Integrable (fun p : α ↦
      ∑' k : ℕ, max (lam - dU.kappa k) 0 * ‖⟪dU.basisℂ k, e p⟫_ℂ‖ ^ 2) μ := by
  let Hℂ := Lp ℂ 2 (volume.restrict (U : Set (EuclideanSpace ℝ (Fin (n + 1)))))
  have huniv : closure (Submodule.span ℂ (Set.range (dU.basisℂ : ℕ → Hℂ)) : Set Hℂ) = Set.univ := by
    simpa only [Submodule.topologicalClosure_coe, Submodule.top_coe] using
      congrArg (SetLike.coe : Submodule ℂ Hℂ → Set Hℂ) dU.basisℂ.dense_span
  have hsep : TopologicalSpace.SeparableSpace Hℂ := TopologicalSpace.isSeparable_univ_iff.1
    (huniv ▸ (Set.countable_range (dU.basisℂ : ℕ → Hℂ)).isSeparable.span.closure)
  have h1 := he.integrable_inner_apply_of_mem_traceClass (spectralRieszOp_mem_traceClass dU lam)
  set s := (finite_setOf_lt_of_tendsto dU.kappa_tendsto lam).toFinset
  have hpt (p : α) :
      ⟪e p, spectralRieszOp dU lam (e p)⟫_ℂ =
      Complex.ofRealCLM (∑' k : ℕ, max (lam - dU.kappa k) 0 * ‖⟪dU.basisℂ k, e p⟫_ℂ‖ ^ 2) := by
    rw [spectralRieszOp_apply, inner_sum, tsum_eq_sum (s := s), map_sum]
    · refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [inner_smul_right, inner_smul_right, ← inner_conj_symm (dU.basisℂ k) _,
        mul_comm (starRingEnd ℂ _), Complex.mul_conj, Complex.normSq_eq_norm_sq,
        Complex.ofRealCLM_apply, ← Complex.ofReal_mul, ← Complex.star_def, norm_star]
    · intro k hk
      have hge : lam ≤ dU.kappa k := not_lt.1 fun hlt ↦ hk ((Finite.mem_toFinset _).2 hlt)
      simp [max_eq_right (sub_nonpos.2 hge)]
  simp_rw [hpt] at h1
  simpa only [Complex.reCLM_apply, Complex.ofRealCLM_apply, Complex.ofReal_re] using
    Complex.reCLM.integrable_comp h1

private noncomputable def coherentStateRestrict {n : ℕ}
    (U : Opens (EuclideanSpace ℝ (Fin (n + 1))))
    (g : CoherentWindow (n + 1)) {ε : ℝ} (hε : 0 < ε)
    (ξ y : EuclideanSpace ℝ (Fin (n + 1))) :
    Lp ℂ 2 (volume.restrict (U : Set (EuclideanSpace ℝ (Fin (n + 1))))) :=
  ((memLp_coherentStateFun (g.dilate hε) ξ y).restrict
    (U : Set (EuclideanSpace ℝ (Fin (n + 1))))).toLp (coherentStateFun (g.dilate hε) ξ y)

private lemma coeFn_coherentStateRestrict {n : ℕ}
    (U : Opens (EuclideanSpace ℝ (Fin (n + 1))))
    (g : CoherentWindow (n + 1)) {ε : ℝ} (hε : 0 < ε)
    (ξ y : EuclideanSpace ℝ (Fin (n + 1))) :
    (coherentStateRestrict U g hε ξ y : EuclideanSpace ℝ (Fin (n + 1)) → ℂ) =ᵐ[volume.restrict U]
      coherentStateFun (g.dilate hε) ξ y :=
  ((memLp_coherentStateFun (g.dilate hε) ξ y).restrict
    (U : Set (EuclideanSpace ℝ (Fin (n + 1))))).coeFn_toLp

private lemma norm_coherentStateRestrict_eq_one {n : ℕ}
    (U : Opens (EuclideanSpace ℝ (Fin (n + 1))))
    (g : CoherentWindow (n + 1)) {ε : ℝ} (hε : 0 < ε)
    (ξ y : EuclideanSpace ℝ (Fin (n + 1)))
    (htsupp : tsupport (coherentStateFun (g.dilate hε) ξ y) ⊆
      (U : Set (EuclideanSpace ℝ (Fin (n + 1))))) :
    ‖coherentStateRestrict U g hε ξ y‖ = 1 := by
  let gε := g.dilate hε
  have hae_csU := coeFn_coherentStateRestrict U g hε ξ y
  have hsq : ‖coherentStateRestrict U g hε ξ y‖ ^ 2 = 1 := by
    rw [l2_norm_sq_eq_integral_general,
      integral_congr_ae (hae_csU.mono fun x hx ↦ by rw [hx]),
      ← integral_indicator U.isOpen.measurableSet]
    have hind : (U : Set (EuclideanSpace ℝ (Fin (n + 1)))).indicator
        (fun x ↦ ‖coherentStateFun gε ξ y x‖ ^ 2) =
        fun x ↦ ‖coherentStateFun gε ξ y x‖ ^ 2 := by
      ext x; by_cases hx : x ∈ (U : Set (EuclideanSpace ℝ (Fin (n + 1))))
      · simp [hx]
      · have h0 : coherentStateFun gε ξ y x = 0 :=
          (notMem_tsupport_iff_eventuallyEq.mp fun h ↦ hx (htsupp h)).eq_of_nhds
        simp [hx, h0]
    rw [hind]
    have hae_norm : (fun x ↦ ‖coherentStateFun gε ξ y x‖ ^ 2) =ᵐ[volume]
        fun x ↦ ‖(coherentState gε ξ y : EuclideanSpace ℝ (Fin (n + 1)) → ℂ) x‖ ^ 2 :=
      (coeFn_coherentState gε ξ y).symm.mono fun x hx ↦ by dsimp only; rw [hx]
    rw [integral_congr_ae hae_norm,
      ← l2_norm_sq_eq_integral_general (coherentState gε ξ y), norm_coherentState, one_pow]
  exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by simpa using hsq)

private noncomputable def coherentStateTestFun {n : ℕ}
    (U : Opens (EuclideanSpace ℝ (Fin (n + 1))))
    (g : CoherentWindow (n + 1)) {ε : ℝ} (hε : 0 < ε)
    (ξ y : EuclideanSpace ℝ (Fin (n + 1)))
    (htsupp : tsupport (coherentStateFun (g.dilate hε) ξ y) ⊆
      (U : Set (EuclideanSpace ℝ (Fin (n + 1)))))
    (L : ℂ →L[ℝ] ℝ) : 𝓓(U, ℝ) :=
  ⟨fun x ↦ L (coherentStateFun (g.dilate hε) ξ y x),
    L.contDiff.comp (((contDiff_const.mul (Complex.ofRealCLM.contDiff.comp
      (innerSL ℝ ξ).contDiff)).cexp).mul (Complex.ofRealCLM.contDiff.comp
      ((g.dilate hε).smooth.comp (contDiff_id.sub contDiff_const)))),
    (hasCompactSupport_coherentStateFun (g.dilate hε) ξ y).comp_left L.map_zero,
    (tsupport_comp_subset L.map_zero _).trans htsupp⟩

private lemma energyFormH1_coherentState_re_add_im {n : ℕ}
    (U : Opens (EuclideanSpace ℝ (Fin (n + 1))))
    (g : CoherentWindow (n + 1)) {ε : ℝ} (hε : 0 < ε)
    (ξ y : EuclideanSpace ℝ (Fin (n + 1)))
    (φ_re φ_im : 𝓓(U, ℝ))
    (hφ_re : ∀ x, φ_re x = (coherentStateFun (g.dilate hε) ξ y x).re)
    (hφ_im : ∀ x, φ_im x = (coherentStateFun (g.dilate hε) ξ y x).im) :
    TauCeti.PDE.energyFormH1 (hyperbolicCoeff n) 0 0
        (TauCeti.W1p.ofTestFunctionₗ volume U 2 φ_re)
        (TauCeti.W1p.ofTestFunctionₗ volume U 2 φ_re) +
      TauCeti.PDE.energyFormH1 (hyperbolicCoeff n) 0 0
        (TauCeti.W1p.ofTestFunctionₗ volume U 2 φ_im)
        (TauCeti.W1p.ofTestFunctionₗ volume U 2 φ_im) =
      (ξ 0) ^ 2 + Real.exp (2 * y 0) * (∑ j : Fin n, (ξ j.succ) ^ 2) *
        windowMomentC3 (g.dilate hε) +
        Real.exp (2 * y 0) * windowMomentC2 (g.dilate hε) + windowMomentC1 (g.dilate hε) := by
  rw [energyFormH1_hyperbolic_testFunction U φ_re,
    energyFormH1_hyperbolic_testFunction U φ_im]
  have hcs_diff : ∀ x, DifferentiableAt ℝ (coherentStateFun (g.dilate hε) ξ y) x := fun x ↦ by
    have h1 : DifferentiableAt ℝ (fun w : EuclideanSpace ℝ (Fin (n + 1)) ↦
        Complex.exp (Complex.I * Complex.ofRealCLM (innerSL ℝ ξ w))) x :=
      (Complex.differentiable_exp.differentiableAt).comp x
        ((Complex.ofRealCLM.differentiableAt.comp x (innerSL ℝ ξ).differentiableAt).const_mul
          Complex.I)
    have h2 : DifferentiableAt ℝ (fun w : EuclideanSpace ℝ (Fin (n + 1)) ↦
        Complex.ofRealCLM ((g.dilate hε) (w - y))) x :=
      Complex.ofRealCLM.differentiableAt.comp x
        ((((g.dilate hε).smooth.of_le (WithTop.coe_le_coe.mpr le_top)).differentiable
          one_ne_zero).differentiableAt.comp x (differentiableAt_id.sub (differentiableAt_const y)))
    exact h1.mul h2
  have hpart_re : ∀ (i : Fin (n + 1)) (x : EuclideanSpace ℝ (Fin (n + 1))),
      partialCoord φ_re i x =
        (partialCoordComplex (coherentStateFun (g.dilate hε) ξ y) i x).re := fun i x ↦ by
    have heq : (φ_re : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) =
        ⇑Complex.reCLM ∘ coherentStateFun (g.dilate hε) ξ y := funext hφ_re
    change fderiv ℝ (φ_re : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) x (EuclideanSpace.single i 1) = _
    rw [heq, (Complex.reCLM.hasFDerivAt.comp x (hcs_diff x).hasFDerivAt).fderiv]; rfl
  have hpart_im : ∀ (i : Fin (n + 1)) (x : EuclideanSpace ℝ (Fin (n + 1))),
      partialCoord φ_im i x =
        (partialCoordComplex (coherentStateFun (g.dilate hε) ξ y) i x).im := fun i x ↦ by
    have heq : (φ_im : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) =
        ⇑Complex.imCLM ∘ coherentStateFun (g.dilate hε) ξ y := funext hφ_im
    change fderiv ℝ (φ_im : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) x (EuclideanSpace.single i 1) = _
    rw [heq, (Complex.imCLM.hasFDerivAt.comp x (hcs_diff x).hasFDerivAt).fderiv]; rfl
  have hint_part : ∀ (ψr : 𝓓(U, ℝ)),
      Integrable (fun x ↦ (partialCoord ψr 0 x) ^ 2 +
        Real.exp (2 * x 0) * ∑ j : Fin n, (partialCoord ψr j.succ x) ^ 2) volume := fun ψr ↦ by
    have hψ1 : ContDiff ℝ 1 (ψr : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) :=
      ψr.contDiff.of_le (WithTop.coe_le_coe.mpr le_top)
    have hc_part : ∀ (k : Fin (n + 1)), Continuous (partialCoord ψr k) := fun k ↦
      (hψ1.continuous_fderiv one_ne_zero).clm_apply continuous_const
    have hsum_cont : Continuous fun x : EuclideanSpace ℝ (Fin (n + 1)) ↦
        ∑ j : Fin n, (partialCoord ψr j.succ x) ^ 2 := by
      induction (Finset.univ : Finset (Fin n)) using Finset.induction_on with
      | empty => simp [continuous_const]
      | insert j s hj ih =>
        have hstep : Continuous fun x : EuclideanSpace ℝ (Fin (n + 1)) ↦
            (partialCoord ψr j.succ x) ^ 2 + ∑ k ∈ s, (partialCoord ψr k.succ x) ^ 2 :=
          Continuous.add (f := fun x ↦ (partialCoord ψr j.succ x) ^ 2)
            (g := fun x ↦ ∑ k ∈ s, (partialCoord ψr k.succ x) ^ 2)
            ((continuous_pow 2).comp (hc_part j.succ)) ih
        simpa only [Finset.sum_insert hj] using hstep
    have hexp_cont : Continuous fun x : EuclideanSpace ℝ (Fin (n + 1)) ↦ Real.exp (2 * x 0) :=
      Real.continuous_exp.comp
        (continuous_const.mul ((EuclideanSpace.proj (0 : Fin (n + 1))).continuous))
    have hsum_supp : HasCompactSupport fun x : EuclideanSpace ℝ (Fin (n + 1)) ↦
        ∑ j : Fin n, (partialCoord ψr j.succ x) ^ 2 := by
      induction (Finset.univ : Finset (Fin n)) using Finset.induction_on with
      | empty => exact (HasCompactSupport.zero :
          HasCompactSupport fun _ : EuclideanSpace ℝ (Fin (n + 1)) ↦ (0 : ℝ))
      | insert j s hj ih =>
        have hstep : HasCompactSupport fun x : EuclideanSpace ℝ (Fin (n + 1)) ↦
            (partialCoord ψr j.succ x) ^ 2 + ∑ k ∈ s, (partialCoord ψr k.succ x) ^ 2 :=
          ((hasCompactSupport_partialCoord ψr.hasCompactSupport j.succ).comp_left
            (g := fun t : ℝ ↦ t ^ 2) (by norm_num)).add ih
        simpa only [Finset.sum_insert hj] using hstep
    exact (((continuous_pow 2).comp (hc_part 0)).add
      (hexp_cont.mul hsum_cont)).integrable_of_hasCompactSupport
      (((hasCompactSupport_partialCoord ψr.hasCompactSupport 0).comp_left
          (g := fun t : ℝ ↦ t ^ 2) (by norm_num)).add hsum_supp.mul_left)
  calc (∫ x, (partialCoord φ_re 0 x) ^ 2 +
          Real.exp (2 * x 0) * ∑ j : Fin n, (partialCoord φ_re j.succ x) ^ 2) +
        ∫ x, (partialCoord φ_im 0 x) ^ 2 +
          Real.exp (2 * x 0) * ∑ j : Fin n, (partialCoord φ_im j.succ x) ^ 2
      = ∫ x, (‖partialCoordComplex (coherentStateFun (g.dilate hε) ξ y) 0 x‖ ^ 2 +
          Real.exp (2 * x 0) * ∑ j : Fin n,
            ‖partialCoordComplex (coherentStateFun (g.dilate hε) ξ y) j.succ x‖ ^ 2) := by
        rw [← integral_add (hint_part φ_re) (hint_part φ_im)]
        congr 1; ext x
        simp_rw [hpart_re, hpart_im]
        simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, ← sq]
        rw [add_add_add_comm, ← mul_add, ← Finset.sum_add_distrib]
    _ = _ := hyperbolicEnergy_coherentStateFun (g.dilate hε) ξ y

private lemma exists_coherentState_w1p0_decomp {n : ℕ}
    (U : Opens (EuclideanSpace ℝ (Fin (n + 1))))
    (g : CoherentWindow (n + 1)) {ε : ℝ} (hε : 0 < ε)
    (ξ y : EuclideanSpace ℝ (Fin (n + 1)))
    (htsupp : tsupport (coherentStateFun (g.dilate hε) ξ y) ⊆
      (U : Set (EuclideanSpace ℝ (Fin (n + 1))))) :
    ∃ w_re w_im : TauCeti.W1p0 volume U 2,
      lpRe (volume.restrict (U : Set (EuclideanSpace ℝ (Fin (n + 1)))))
        (coherentStateRestrict U g hε ξ y) =
        TauCeti.W1p.value (mu := volume) (Omega := U) (p := 2) w_re.1 ∧
      lpIm (volume.restrict (U : Set (EuclideanSpace ℝ (Fin (n + 1)))))
        (coherentStateRestrict U g hε ξ y) =
        TauCeti.W1p.value (mu := volume) (Omega := U) (p := 2) w_im.1 ∧
      ‖coherentStateRestrict U g hε ξ y‖ = 1 ∧
      TauCeti.PDE.energyFormH1 (hyperbolicCoeff n) 0 0 w_re.1 w_re.1 +
        TauCeti.PDE.energyFormH1 (hyperbolicCoeff n) 0 0 w_im.1 w_im.1 =
        (ξ 0) ^ 2 + Real.exp (2 * y 0) * (∑ j : Fin n, (ξ j.succ) ^ 2) *
          windowMomentC3 (g.dilate hε) +
          Real.exp (2 * y 0) * windowMomentC2 (g.dilate hε) + windowMomentC1 (g.dilate hε) := by
  let φ_re : 𝓓(U, ℝ) := coherentStateTestFun U g hε ξ y htsupp Complex.reCLM
  let φ_im : 𝓓(U, ℝ) := coherentStateTestFun U g hε ξ y htsupp Complex.imCLM
  have hφ_re_app : ∀ x, φ_re x = (coherentStateFun (g.dilate hε) ξ y x).re := fun _ ↦ rfl
  have hφ_im_app : ∀ x, φ_im x = (coherentStateFun (g.dilate hε) ξ y x).im := fun _ ↦ rfl
  refine ⟨⟨TauCeti.W1p.ofTestFunctionₗ volume U 2 φ_re,
      TauCeti.W1p.ofTestFunctionₗ_mem_w1p0Submodule φ_re⟩,
    ⟨TauCeti.W1p.ofTestFunctionₗ volume U 2 φ_im,
      TauCeti.W1p.ofTestFunctionₗ_mem_w1p0Submodule φ_im⟩, ?_, ?_,
    norm_coherentStateRestrict_eq_one U g hε ξ y htsupp,
    energyFormH1_coherentState_re_add_im U g hε ξ y φ_re φ_im hφ_re_app hφ_im_app⟩
  · refine Lp.ext ?_
    filter_upwards [Complex.reCLM.coeFn_compLpL (coherentStateRestrict U g hε ξ y),
      coeFn_coherentStateRestrict U g hε ξ y,
      TauCeti.W1p.value_ofTestFunctionₗ_ae (mu := volume) (Omega := U) (p := 2) φ_re]
      with x hre hcs hval
    change (Complex.reCLM.compLpL 2 (volume.restrict (U : Set (EuclideanSpace ℝ (Fin (n + 1)))))
      (coherentStateRestrict U g hε ξ y) : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) x = _
    rw [hre, Complex.reCLM_apply, hcs, hval, hφ_re_app]
  · refine Lp.ext ?_
    filter_upwards [Complex.imCLM.coeFn_compLpL (coherentStateRestrict U g hε ξ y),
      coeFn_coherentStateRestrict U g hε ξ y,
      TauCeti.W1p.value_ofTestFunctionₗ_ae (mu := volume) (Omega := U) (p := 2) φ_im]
      with x him hcs hval
    change (Complex.imCLM.compLpL 2 (volume.restrict (U : Set (EuclideanSpace ℝ (Fin (n + 1)))))
      (coherentStateRestrict U g hε ξ y) : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) x = _
    rw [him, Complex.imCLM_apply, hcs, hval, hφ_im_app]

private lemma rieszSum_hyperbolic_pointwise_lower {n : ℕ}
    {U : Opens (EuclideanSpace ℝ (Fin (n + 1)))}
    {g : CoherentWindow (n + 1)} {ε : ℝ} (hε : 0 < ε)
    (dU : DirichletEigenData U (hyperbolicCoeff n))
    (hcoeffU : MemLp (fun x ↦ TauCeti.PDE.energyIntegrand (hyperbolicCoeff n x) 0 0) ⊤
      (volume.restrict U))
    {c₀ C₀ : ℝ} (hc₀_pos : 0 < c₀)
    (hc₀ : ∀ v : TauCeti.W1p0 volume U 2,
      c₀ * ‖TauCeti.W1p.gradient (v : TauCeti.W1p volume U 2)‖ ^ 2 ≤
        TauCeti.PDE.energyFormH1 (hyperbolicCoeff n) 0 0
          (v : TauCeti.W1p volume U 2) (v : TauCeti.W1p volume U 2))
    (hC₀ : ∀ u v : TauCeti.W1p0 volume U 2,
      |TauCeti.PDE.energyFormH1 (hyperbolicCoeff n) 0 0
        (u : TauCeti.W1p volume U 2) (v : TauCeti.W1p volume U 2)| ≤
        C₀ * ‖TauCeti.W1p.gradient (u : TauCeti.W1p volume U 2)‖ *
          ‖TauCeti.W1p.gradient (v : TauCeti.W1p volume U 2)‖)
    (lam : ℝ) (ξ y : EuclideanSpace ℝ (Fin (n + 1)))
    (htsupp : tsupport (coherentStateFun (g.dilate hε) ξ y) ⊆
      (U : Set (EuclideanSpace ℝ (Fin (n + 1))))) :
    max (lam - ((ξ 0) ^ 2 + Real.exp (2 * y 0) * (∑ j : Fin n, (ξ j.succ) ^ 2) *
      windowMomentC3 (g.dilate hε) +
      Real.exp (2 * y 0) * windowMomentC2 (g.dilate hε) + windowMomentC1 (g.dilate hε))) 0 ≤
    ∑' k : ℕ, max (lam - dU.kappa k) 0 *
      ‖⟪dU.basisℂ k, coherentStateRestrict U g hε ξ y⟫_ℂ‖ ^ 2 := by
  obtain ⟨w_re, w_im, hf_re, hf_im, hf_norm, hE_eq⟩ :=
    exists_coherentState_w1p0_decomp U g hε ξ y htsupp
  have hjen := le_tsum_riesz_inner_sq_of_mem_w1p0 dU hcoeffU
    (energyFormH1_hyperbolic_symm U) hc₀_pos hc₀ hC₀ hf_re hf_im hf_norm lam
  rwa [hE_eq] at hjen

/-- Eroded-domain Riesz lower bound for the hyperbolic operator
`H = -∂_{x₁}² - e^{2x₁} Δ_{\tilde{x}}` on a bounded open set `Ω ⊆ ℝⁿ⁺¹`. -/
theorem rieszSum_hyperbolic_lower_bound_eroded {n : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin (n + 1)))}
    (hΩ_bdd : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))))
    {g : CoherentWindow (n + 1)} (hg : g.IsUnitBallSupported)
    {ε lam : ℝ} (hε : 0 < ε) (hlam : 0 < lam)
    (d : DirichletEigenData Ω (hyperbolicCoeff n)) :
    lam ^ (1 + ((n + 1 : ℕ) : ℝ) / 2) *
      ∫ p : EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1)),
        max (1 - (p.1 0) ^ 2 -
          Real.exp (2 * p.2 0) * (∑ j : Fin n, (p.1 j.succ) ^ 2) * windowMomentC3 (g.dilate hε) -
          lam⁻¹ * Real.exp (2 * p.2 0) * windowMomentC2 (g.dilate hε) -
          lam⁻¹ * windowMomentC1 (g.dilate hε)) 0
        ∂((freqMeasure (n + 1)).prod (volume.restrict (erodedDomain Ω (2 * ε)))) ≤
      rieszSum d.kappa lam := by
  have : SFinite (freqMeasure (n + 1)) := by rw [freqMeasure_def]; infer_instance
  rcases (erodedDomain (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))) ε).eq_empty_or_nonempty with
    hemp | hΩε_ne
  · have h2emp : erodedDomain (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))) (2 * ε) = ∅ := by
      refine eq_empty_of_subset_empty fun x hx ↦ ?_
      have hx_in : x ∈ erodedDomain (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))) ε :=
        ⟨hx.1, (Metric.closedBall_subset_closedBall (by linarith)).trans hx.2⟩
      rw [hemp] at hx_in; exact hx_in
    simp [h2emp, rieszSum_nonneg]
  generalize hΩε : (⟨erodedDomain (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))) ε,
    isOpen_erodedDomain Ω.isOpen ε⟩ : Opens (EuclideanSpace ℝ (Fin (n + 1)))) = Ωε
  have hΩε_coe : (Ωε : Set (EuclideanSpace ℝ (Fin (n + 1)))) =
      erodedDomain (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))) ε := by
    rw [← hΩε]; rfl
  have hsub_Ω : Ωε ≤ Ω := fun _ hx ↦ by
    change _ ∈ (Ωε : Set (EuclideanSpace ℝ (Fin (n + 1)))) at hx
    rw [hΩε_coe] at hx; exact hx.1
  have hΩε_bdd : IsBounded (Ωε : Set (EuclideanSpace ℝ (Fin (n + 1)))) := hΩ_bdd.subset hsub_Ω
  obtain ⟨dε⟩ := exists_dirichletEigenData_hyperbolic hΩε_bdd (hΩε_coe ▸ hΩε_ne)
  have hcoeffε := memLp_energyIntegrand_hyperbolic Ωε hΩε_bdd
  have hcoeffΩ := memLp_energyIntegrand_hyperbolic Ω hΩ_bdd
  obtain ⟨c₀, hc₀_pos, hc₀⟩ := energyFormH1_hyperbolic_coercive Ωε hΩε_bdd
  obtain ⟨C₀, _, hC₀⟩ := energyFormH1_hyperbolic_upper_bound Ωε hΩε_bdd
  have hmono : rieszSum dε.kappa lam ≤ rieszSum d.kappa lam :=
    rieszSum_mono_domain hsub_Ω dε d hcoeffε hcoeffΩ (energyFormH1_hyperbolic_symm Ω)
      (fun w ↦ energyFormH1_self_nonneg_of_posSemidef_ae
        (.of_forall fun x ξ ↦ by
          simp only [Matrix.toQuadraticForm'_apply, hyperbolicCoeff_def, dotProduct,
            Matrix.mulVec_diagonal]
          refine Finset.sum_nonneg fun j _ ↦ ?_
          split_ifs
          · nlinarith [sq_nonneg (ξ j)]
          · nlinarith [Real.exp_nonneg (2 * x 0), sq_nonneg (ξ j)]) w) lam
  let gε := g.dilate hε
  let c₁ := windowMomentC1 gε
  let c₂ := windowMomentC2 gε
  let c₃ := windowMomentC3 gε
  let csE (ξ y : EuclideanSpace ℝ (Fin (n + 1))) := coherentStateRestrict Ωε g hε ξ y
  have hover_raw := isOverfilling_coherentState_eroded Ω.isOpen hg hε
  have hover : InnerProductSpace.IsOverfilling ℂ
      ((freqMeasure (n + 1)).prod (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin (n + 1))))))
      (fun p ↦ csE p.1 p.2) := by
    subst hΩε; exact hover_raw
  rw [rieszSum_eq_integral_of_isOverfilling hover dε lam] at hmono
  have hpt_le : ∀ ξ y, y ∈ erodedDomain (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))) (2 * ε) →
      max (lam - ((ξ 0) ^ 2 + Real.exp (2 * y 0) * (∑ j : Fin n, (ξ j.succ) ^ 2) * c₃ +
        Real.exp (2 * y 0) * c₂ + c₁)) 0 ≤
      ∑' k : ℕ, max (lam - dε.kappa k) 0 * ‖⟪dε.basisℂ k, csE ξ y⟫_ℂ‖ ^ 2 :=
    fun ξ y hy ↦ rieszSum_hyperbolic_pointwise_lower hε dε hcoeffε hc₀_pos hc₀ hC₀ lam ξ y
      (hΩε_coe ▸ tsupport_coherentStateFun_dilate_subset_erodedDomain hg hε ξ hy)
  let S2 := erodedDomain (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))) (2 * ε)
  have hS2_sub : S2 ⊆ Ω := fun _ hx ↦ hx.1
  have hS2_meas : MeasurableSet S2 := (isOpen_erodedDomain Ω.isOpen (2 * ε)).measurableSet
  have hS2_bdd : IsBounded S2 := hΩ_bdd.subset hS2_sub
  let μ_prod :=
    (freqMeasure (n + 1)).prod (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))))
  have hint_rhs : Integrable (fun p : EuclideanSpace ℝ (Fin (n + 1)) ×
      EuclideanSpace ℝ (Fin (n + 1)) ↦ ∑' k : ℕ, max (lam - dε.kappa k) 0 *
        ‖⟪dε.basisℂ k, csE p.1 p.2⟫_ℂ‖ ^ 2) μ_prod :=
    integrable_tsum_riesz_inner dε lam hover
  have hmono' : ∫ p : EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1)),
      ∑' k : ℕ, max (lam - dε.kappa k) 0 * ‖⟪dε.basisℂ k, csE p.1 p.2⟫_ℂ‖ ^ 2 ∂μ_prod ≤
      rieszSum d.kappa lam := hmono
  have hres : μ_prod.restrict (Set.univ ×ˢ S2) =
      (freqMeasure (n + 1)).prod (volume.restrict S2) := by
    have hu : freqMeasure (n + 1) = (freqMeasure (n + 1)).restrict Set.univ :=
      Measure.restrict_univ.symm
    rw [show μ_prod = (freqMeasure (n + 1)).prod (volume.restrict Ω) from rfl,
      hu, Measure.prod_restrict, Measure.restrict_restrict (MeasurableSet.univ.prod hS2_meas),
      Set.prod_inter_prod, Set.univ_inter, Set.inter_eq_left.mpr hS2_sub,
      ← Measure.prod_restrict, ← hu]
  have hint_lhs : Integrable (fun p : EuclideanSpace ℝ (Fin (n + 1)) ×
      EuclideanSpace ℝ (Fin (n + 1)) ↦
      max (lam - ((p.1 0) ^ 2 + Real.exp (2 * p.2 0) * (∑ j : Fin n, (p.1 j.succ) ^ 2) * c₃ +
        Real.exp (2 * p.2 0) * c₂ + c₁)) 0)
      ((freqMeasure (n + 1)).prod (volume.restrict S2)) := by
    refine (integrable_max_hyperbolicPhaseSymbol (n := n) hS2_bdd
      (C₀ := lam - 1) (windowMomentC3_pos gε)).mono' (by fun_prop) (.of_forall fun p ↦ ?_)
    rw [Real.norm_of_nonneg (le_max_right _ _)]
    have hnonneg : 0 ≤ Real.exp (2 * p.2 0) * c₂ + c₁ :=
      add_nonneg (mul_nonneg (Real.exp_nonneg _) (windowMomentC2_nonneg gε))
        (windowMomentC1_nonneg gε)
    exact max_le_max_right 0 (by linarith)
  have hset_le : ∫ p in Set.univ ×ˢ S2,
      max (lam - ((p.1 0) ^ 2 + Real.exp (2 * p.2 0) * (∑ j : Fin n, (p.1 j.succ) ^ 2) * c₃ +
        Real.exp (2 * p.2 0) * c₂ + c₁)) 0 ∂μ_prod ≤ rieszSum d.kappa lam := by
    refine (setIntegral_mono_ae_restrict (by rwa [IntegrableOn, hres])
      hint_rhs.integrableOn ?_).trans
      ((setIntegral_le_integral hint_rhs (.of_forall fun _ ↦
        tsum_nonneg fun _ ↦ mul_nonneg (le_max_right _ _) (sq_nonneg _))).trans hmono')
    filter_upwards [ae_restrict_mem (MeasurableSet.univ.prod hS2_meas)] with p hp
    exact hpt_le p.1 p.2 hp.2
  have hrescale : ∫ p in Set.univ ×ˢ S2,
      max (lam - ((p.1 0) ^ 2 + Real.exp (2 * p.2 0) * (∑ j : Fin n, (p.1 j.succ) ^ 2) * c₃ +
        Real.exp (2 * p.2 0) * c₂ + c₁)) 0 ∂μ_prod =
      lam ^ (1 + ((n + 1 : ℕ) : ℝ) / 2) *
        ∫ p : EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1)),
          max (1 - (p.1 0) ^ 2 -
            Real.exp (2 * p.2 0) * (∑ j : Fin n, (p.1 j.succ) ^ 2) * c₃ -
            lam⁻¹ * Real.exp (2 * p.2 0) * c₂ - lam⁻¹ * c₁) 0
          ∂((freqMeasure (n + 1)).prod (volume.restrict S2)) := by
    rw [hres, integral_prod_symm _ hint_lhs]
    have hslice (y : EuclideanSpace ℝ (Fin (n + 1))) :
        (∫ ξ, max (lam - ((ξ 0) ^ 2 + Real.exp (2 * y 0) * (∑ j : Fin n, (ξ j.succ) ^ 2) * c₃ +
          Real.exp (2 * y 0) * c₂ + c₁)) 0 ∂(freqMeasure (n + 1))) =
        lam ^ (1 + ((n + 1 : ℕ) : ℝ) / 2) *
          ∫ η, max (1 - (η 0) ^ 2 -
            Real.exp (2 * y 0) * (∑ j : Fin n, (η j.succ) ^ 2) * c₃ -
            lam⁻¹ * Real.exp (2 * y 0) * c₂ - lam⁻¹ * c₁) 0 ∂(freqMeasure (n + 1)) := by
      rw [integral_freqMeasure_rescale hlam]
      have harg : (fun η : EuclideanSpace ℝ (Fin (n + 1)) ↦
          max (lam - (((Real.sqrt lam • η) 0) ^ 2 +
            Real.exp (2 * y 0) * (∑ j : Fin n, ((Real.sqrt lam • η) j.succ) ^ 2) * c₃ +
            Real.exp (2 * y 0) * c₂ + c₁)) 0) =
          fun η ↦ lam * max (1 - (η 0) ^ 2 -
            Real.exp (2 * y 0) * (∑ j : Fin n, (η j.succ) ^ 2) * c₃ -
            lam⁻¹ * Real.exp (2 * y 0) * c₂ - lam⁻¹ * c₁) 0 := by
        ext η
        have h0 : ((Real.sqrt lam • η) 0) ^ 2 = lam * (η 0) ^ 2 := by
          simp only [PiLp.smul_apply, smul_eq_mul, mul_pow, Real.sq_sqrt hlam.le]
        have hs : ∑ j : Fin n, ((Real.sqrt lam • η) j.succ) ^ 2 =
            lam * ∑ j : Fin n, (η j.succ) ^ 2 := by
          simp only [PiLp.smul_apply, smul_eq_mul, mul_pow, Real.sq_sqrt hlam.le, ← Finset.mul_sum]
        rw [h0, hs, mul_max_of_nonneg _ _ hlam.le, mul_zero]
        congr 1; field_simp [hlam.ne']; ring
      rw [harg, integral_const_mul, ← mul_assoc]
      conv_lhs => arg 1; arg 2; rw [← Real.rpow_one lam]
      rw [← Real.rpow_add hlam]
      congr 2; ring
    simp_rw [hslice, integral_const_mul]
    rw [integral_prod_symm]
    refine (integrable_max_hyperbolicPhaseSymbol (n := n) hS2_bdd
      (C₀ := 0) (windowMomentC3_pos gε)).mono' (by fun_prop) (.of_forall fun p ↦ ?_)
    rw [Real.norm_of_nonneg (le_max_right _ _)]
    have hnn : 0 ≤ lam⁻¹ * Real.exp (2 * p.2 0) * c₂ + lam⁻¹ * c₁ :=
      add_nonneg (mul_nonneg (mul_nonneg (inv_nonneg.mpr hlam.le) (Real.exp_nonneg _))
        (windowMomentC2_nonneg gε)) (mul_nonneg (inv_nonneg.mpr hlam.le) (windowMomentC1_nonneg gε))
    exact max_le_max_right 0 (by linarith)
  exact hrescale ▸ hset_le

/-- Asymptotic `liminf` Weyl lower bound for the hyperbolic operator `H` on bounded open domains
`Ω ⊆ ℝⁿ⁺¹`. -/
theorem liminf_rieszSum_hyperbolic_ge {n : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin (n + 1)))}
    (hΩ_bdd : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))))
    (d : DirichletEigenData Ω (hyperbolicCoeff n)) :
    (weylIntegralHyperbolic n Ω : EReal) ≤
      Filter.liminf
        (fun lam : ℝ ↦
          ((lam ^ (-1 - ((n + 1 : ℕ) : ℝ) / 2) * rieszSum d.kappa lam : ℝ) : EReal))
        Filter.atTop := by
  have : SFinite (freqMeasure (n + 1)) := by rw [freqMeasure_def]; infer_instance
  obtain ⟨g, hg_supp⟩ := exists_unitBallCoherentWindow (n + 1)
  have hstep_eps : ∀ {ε : ℝ} (hε : 0 < ε),
      ((∫ p : EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1)),
        max (1 - (p.1 0) ^ 2 -
          Real.exp (2 * p.2 0) * (∑ j : Fin n, (p.1 j.succ) ^ 2) * windowMomentC3 (g.dilate hε)) 0
        ∂((freqMeasure (n + 1)).prod (volume.restrict (erodedDomain Ω (2 * ε)))) : ℝ) : EReal) ≤
      Filter.liminf
        (fun lam : ℝ ↦
          ((lam ^ (-1 - ((n + 1 : ℕ) : ℝ) / 2) * rieszSum d.kappa lam : ℝ) : EReal))
        Filter.atTop := by
    intro ε hε
    let gε := g.dilate hε
    let c₁ := windowMomentC1 gε
    let c₂ := windowMomentC2 gε
    let c₃ := windowMomentC3 gε
    let S2 := erodedDomain (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))) (2 * ε)
    have hS2_bdd : IsBounded S2 := hΩ_bdd.subset fun _ hx ↦ hx.1
    let μ := (freqMeasure (n + 1)).prod (volume.restrict S2)
    have hint0 : Integrable (fun p : EuclideanSpace ℝ (Fin (n + 1)) ×
        EuclideanSpace ℝ (Fin (n + 1)) ↦
        max (1 - (p.1 0) ^ 2 -
          c₃ * Real.exp (2 * p.2 0) * ∑ j : Fin n, (p.1 j.succ) ^ 2 + 0) 0) μ :=
      integrable_max_hyperbolicPhaseSymbol (n := n) hS2_bdd (C₀ := 0) (windowMomentC3_pos gε)
    have hlim_lam : Tendsto (fun lam : ℝ ↦ ∫ p,
        max (1 - (p.1 0) ^ 2 - Real.exp (2 * p.2 0) * (∑ j : Fin n, (p.1 j.succ) ^ 2) * c₃ -
          lam⁻¹ * Real.exp (2 * p.2 0) * c₂ - lam⁻¹ * c₁) 0 ∂μ)
        atTop (nhds (∫ p, max (1 - (p.1 0) ^ 2 -
          Real.exp (2 * p.2 0) * (∑ j : Fin n, (p.1 j.succ) ^ 2) * c₃) 0 ∂μ)) := by
      refine tendsto_integral_filter_of_dominated_convergence
        (fun p ↦ max (1 - (p.1 0) ^ 2 -
          c₃ * Real.exp (2 * p.2 0) * ∑ j : Fin n, (p.1 j.succ) ^ 2 + 0) 0)
        (.of_forall fun _ ↦ by fun_prop) ?_ hint0 ?_
      · filter_upwards [eventually_gt_atTop (0 : ℝ)] with lam hlam
        refine .of_forall fun p ↦ ?_
        rw [Real.norm_of_nonneg (le_max_right _ _)]
        have hnn : 0 ≤ lam⁻¹ * Real.exp (2 * p.2 0) * c₂ + lam⁻¹ * c₁ :=
          add_nonneg
            (mul_nonneg (mul_nonneg (inv_nonneg.mpr hlam.le) (Real.exp_nonneg _))
              (windowMomentC2_nonneg gε))
            (mul_nonneg (inv_nonneg.mpr hlam.le) (windowMomentC1_nonneg gε))
        exact max_le_max_right 0 (by linarith)
      · refine .of_forall fun p ↦ ?_
        let L0 : ℝ := 1 - (p.1 0) ^ 2 -
          Real.exp (2 * p.2 0) * (∑ j : Fin n, (p.1 j.succ) ^ 2) * c₃
        have h0 : Tendsto (fun lam : ℝ ↦
            L0 - lam⁻¹ * Real.exp (2 * p.2 0) * c₂ - lam⁻¹ * c₁) atTop (nhds L0) := by
          have h1 := ((tendsto_const_nhds (x := L0)).sub (tendsto_inv_atTop_zero.mul_const
            (Real.exp (2 * p.2 0) * c₂))).sub (tendsto_inv_atTop_zero.mul_const c₁)
          simpa [mul_assoc, sub_zero] using h1
        simpa [L0, Function.comp_def] using
          (continuous_id.max continuous_const).continuousAt.tendsto.comp h0
    rw [← (EReal.tendsto_coe.mpr hlim_lam).liminf_eq]
    refine liminf_le_liminf ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with lam hlam
    rw [EReal.coe_le_coe_iff]
    have hlow := rieszSum_hyperbolic_lower_bound_eroded hΩ_bdd hg_supp hε hlam d
    calc ∫ p, max (1 - (p.1 0) ^ 2 -
          Real.exp (2 * p.2 0) * (∑ j : Fin n, (p.1 j.succ) ^ 2) * c₃ -
          lam⁻¹ * Real.exp (2 * p.2 0) * c₂ - lam⁻¹ * c₁) 0 ∂μ
        = lam ^ (-1 - ((n + 1 : ℕ) : ℝ) / 2) * (lam ^ (1 + ((n + 1 : ℕ) : ℝ) / 2) *
            ∫ p, max (1 - (p.1 0) ^ 2 -
              Real.exp (2 * p.2 0) * (∑ j : Fin n, (p.1 j.succ) ^ 2) * c₃ -
              lam⁻¹ * Real.exp (2 * p.2 0) * c₂ - lam⁻¹ * c₁) 0 ∂μ) := by
          rw [← mul_assoc, ← Real.rpow_add hlam,
            show -1 - ((n + 1 : ℕ) : ℝ) / 2 + (1 + ((n + 1 : ℕ) : ℝ) / 2) = 0 by ring,
            Real.rpow_zero, one_mul]
      _ ≤ lam ^ (-1 - ((n + 1 : ℕ) : ℝ) / 2) * rieszSum d.kappa lam :=
          mul_le_mul_of_nonneg_left hlow (Real.rpow_nonneg hlam.le _)
  let ε : ℕ → ℝ := fun m ↦ 1 / ((m : ℝ) + 1)
  have hε_pos : ∀ m : ℕ, 0 < ε m := fun _ ↦ by dsimp [ε]; positivity
  have hε_lim : Tendsto ε atTop (nhdsWithin 0 (Ioi 0)) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_one_div_add_atTop_nhds_zero_nat, .of_forall hε_pos⟩
  have hc₃_lim : Tendsto (fun m : ℕ ↦ windowMomentC3 (g.dilate (hε_pos m))) atTop (nhds 1) :=
    ((tendsto_windowMomentC3_dilate g).comp hε_lim).congr fun m ↦ by simp [hε_pos m]
  let μΩ := ((freqMeasure (n + 1)).prod volume).restrict
    (Set.univ ×ˢ (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))))
  have hμΩ_eq : μΩ = (freqMeasure (n + 1)).prod
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin (n + 1))))) := by
    have hu : freqMeasure (n + 1) = (freqMeasure (n + 1)).restrict Set.univ :=
      Measure.restrict_univ.symm
    conv_rhs => rw [hu]
    rw [Measure.prod_restrict]
  have hlim_eps : Tendsto (fun m : ℕ ↦
      ∫ p : EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1)),
        max (1 - (p.1 0) ^ 2 - Real.exp (2 * p.2 0) * (∑ j : Fin n, (p.1 j.succ) ^ 2) *
          windowMomentC3 (g.dilate (hε_pos m))) 0
        ∂((freqMeasure (n + 1)).prod (volume.restrict (erodedDomain Ω (2 * ε m)))))
      atTop (nhds (weylIntegralHyperbolic n Ω)) := by
    have heq_ind : ∀ m : ℕ,
        (∫ p : EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1)),
          max (1 - (p.1 0) ^ 2 - Real.exp (2 * p.2 0) * (∑ j : Fin n, (p.1 j.succ) ^ 2) *
            windowMomentC3 (g.dilate (hε_pos m))) 0
          ∂((freqMeasure (n + 1)).prod (volume.restrict (erodedDomain Ω (2 * ε m))))) =
        ∫ p : EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1)),
          (Set.univ ×ˢ erodedDomain (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))) (2 * ε m)).indicator
            (fun p : EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1)) ↦
              max (1 - (p.1 0) ^ 2 - Real.exp (2 * p.2 0) * (∑ j : Fin n, (p.1 j.succ) ^ 2) *
                windowMomentC3 (g.dilate (hε_pos m))) 0) p ∂μΩ := by
      intro m
      have hsub_prod :
          (Set.univ : Set (EuclideanSpace ℝ (Fin (n + 1)))) ×ˢ
              erodedDomain (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))) (2 * ε m) ⊆
            (Set.univ : Set (EuclideanSpace ℝ (Fin (n + 1)))) ×ˢ
              (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))) :=
        Set.prod_mono Subset.rfl fun _ hx ↦ hx.1
      have hres : μΩ.restrict (Set.univ ×ˢ erodedDomain Ω (2 * ε m)) =
          (freqMeasure (n + 1)).prod (volume.restrict (erodedDomain Ω (2 * ε m))) := by
        rw [Measure.restrict_restrict_of_subset hsub_prod]
        have hu : freqMeasure (n + 1) = (freqMeasure (n + 1)).restrict Set.univ :=
          Measure.restrict_univ.symm
        conv_rhs => rw [hu]
        rw [Measure.prod_restrict]
      rw [← hres, integral_indicator
        (MeasurableSet.univ.prod (isOpen_erodedDomain Ω.isOpen (2 * ε m)).measurableSet)]
    simp_rw [heq_ind]
    have hweyl_eq : weylIntegralHyperbolic n Ω =
        ∫ p : EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1)),
          max (1 - hyperbolicPhaseSymbol n p.1 p.2) 0 ∂μΩ := by
      rw [weylIntegralHyperbolic_def, hμΩ_eq]
    rw [hweyl_eq]
    refine tendsto_integral_filter_of_dominated_convergence
      (fun p ↦ max (1 - (p.1 0) ^ 2 -
        (1 / 2 : ℝ) * Real.exp (2 * p.2 0) * ∑ j : Fin n, (p.1 j.succ) ^ 2 + 0) 0)
      (.of_forall fun m ↦ (by fun_prop : Continuous fun p : EuclideanSpace ℝ (Fin (n + 1)) ×
          EuclideanSpace ℝ (Fin (n + 1)) ↦ max (1 - (p.1 0) ^ 2 - Real.exp (2 * p.2 0) *
            (∑ j : Fin n, (p.1 j.succ) ^ 2) *
            windowMomentC3 (g.dilate (hε_pos m))) 0).aestronglyMeasurable.indicator
        (MeasurableSet.univ.prod (isOpen_erodedDomain Ω.isOpen (2 * ε m)).measurableSet)) ?_
      (hμΩ_eq ▸ integrable_max_hyperbolicPhaseSymbol (n := n) hΩ_bdd (C₀ := 0) (by norm_num)) ?_
    · filter_upwards [hc₃_lim.eventually (Ici_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))] with m hm
      refine .of_forall fun p ↦ ?_
      by_cases hp :
          p ∈ Set.univ ×ˢ erodedDomain (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))) (2 * ε m)
      · rw [indicator_of_mem hp, Real.norm_of_nonneg (le_max_right _ _)]
        refine max_le_max_right 0 ?_
        have hnn : 0 ≤ Real.exp (2 * p.2 0) * ∑ j : Fin n, (p.1 j.succ) ^ 2 :=
          mul_nonneg (Real.exp_nonneg _) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
        nlinarith [hm]
      · simp [hp]
    · filter_upwards [ae_restrict_mem (MeasurableSet.univ.prod Ω.isOpen.measurableSet)] with p hp
      obtain ⟨δ, hδ_pos, hδ_ball⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
        (Ω.isOpen.mem_nhds hp.2)
      have hev_mem : ∀ᶠ m in atTop,
          p ∈ Set.univ ×ˢ erodedDomain (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))) (2 * ε m) := by
        have h2lim : Tendsto (fun m : ℕ ↦ 2 * ε m) atTop (nhds (2 * (0 : ℝ))) :=
          tendsto_const_nhds.mul tendsto_one_div_add_atTop_nhds_zero_nat
        rw [mul_zero] at h2lim
        filter_upwards [h2lim.eventually (Iio_mem_nhds hδ_pos)] with m hm
        exact ⟨Set.mem_univ _, hp.2, (Metric.closedBall_subset_closedBall hm.le).trans hδ_ball⟩
      have hval_lim : Tendsto (fun m : ℕ ↦
          max (1 - (p.1 0) ^ 2 - Real.exp (2 * p.2 0) * (∑ j : Fin n, (p.1 j.succ) ^ 2) *
            windowMomentC3 (g.dilate (hε_pos m))) 0)
          atTop (nhds (max (1 - hyperbolicPhaseSymbol n p.1 p.2) 0)) := by
        have h1 : Tendsto (fun m : ℕ ↦
            1 - (p.1 0) ^ 2 - Real.exp (2 * p.2 0) * (∑ j : Fin n, (p.1 j.succ) ^ 2) *
              windowMomentC3 (g.dilate (hε_pos m)))
            atTop (nhds (1 - hyperbolicPhaseSymbol n p.1 p.2)) := by
          convert ((tendsto_const_nhds.sub (tendsto_const_nhds.mul hc₃_lim))) using 2
          rw [hyperbolicPhaseSymbol_def]; ring
        exact (continuous_id.max continuous_const).continuousAt.tendsto.comp h1
      refine hval_lim.congr' ?_
      filter_upwards [hev_mem] with m hm; simp [hm]
  exact le_of_tendsto_of_tendsto (EReal.tendsto_coe.mpr hlim_eps) tendsto_const_nhds
    (.of_forall fun m ↦ hstep_eps (hε_pos m))

end HyperbolicLowerBound


end Papers.arxiv_2406_16657
