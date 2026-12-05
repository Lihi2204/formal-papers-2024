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

public import Papers.arxiv_2406_16657.CoherentSymbols
public import Papers.arxiv_2406_16657.SpectralRiesz

/-!
# Weyl Lower Bound for the Euclidean Dirichlet Laplacian (Section 2.4)

Formalization of Section 2.4 (`Proposition 2.9`, `main.tex:213–216`, `\label{lowerE}` at
`main.tex:227–230`) of Timon Ruben Weinmann, *The Coherent State Transform and an Application to
the Hyperbolic Laplacian* (`arXiv:2406.16657v2`), proved under standard Lean axioms:

- **Weyl phase-space constant and dilation gradient scaling**: positivity and frequency-rescaling
  identity for `weylConstantEuclidean n = ∫ ξ, (1 - ‖ξ‖²)₊ (2π)⁻ᵈ dξ`, together with the
  scaling `gradEnergy (g^ε) = ε⁻¹ ^ 2 * gradEnergy g`.
- **Coherent-state lower bound (`Proposition 2.9`, `main.tex:213–216`; `\label{lowerE}`,
  `main.tex:227–230`)**: eroded-domain lower bound on `rieszSum d.kappa lam` and the asymptotic
  `liminf` bound
  `volume.real Ω * weylConstantEuclidean n ≤ liminf_{λ → ∞} λ^(-1 - d/2) ∑_k (λ - κ_k)₊`.
-/

public section

noncomputable section

open Asymptotics Bornology Filter MeasureTheory Metric Set TopologicalSpace Topology
open scoped Distributions ENNReal FourierTransform Gradient InnerProductSpace LineDeriv NNReal
  SchwartzMap

namespace Papers.arxiv_2406_16657

local instance instSFiniteFreqMeasureWeyl (m : ℕ) : SFinite (freqMeasure m) := by
  rw [freqMeasure_def]
  infer_instance

private lemma freqMeasure_isAddHaarMeasure (m : ℕ) : (freqMeasure m).IsAddHaarMeasure := by
  have hpos : (0 : ℝ) < ((2 * Real.pi) ^ m)⁻¹ := by positivity
  rw [freqMeasure_def]
  have hne0 : ENNReal.ofReal (((2 * Real.pi) ^ m)⁻¹) ≠ 0 :=
    (ENNReal.ofReal_pos.2 hpos).ne'
  exact Measure.IsAddHaarMeasure.smul volume hne0 ENNReal.ofReal_ne_top

/-! ### Weyl Phase-Space Constant and Dilation Gradient Energy Scaling -/

section WeylConstantAndScaling

/-- Euclidean Weyl phase-space constant `∫_{ℝ^{n+1}} (1 - ‖ξ‖²)₊ (2π)^{-(n+1)} dξ`. -/
def weylConstantEuclidean (n : ℕ) : ℝ :=
  ∫ ξ : EuclideanSpace ℝ (Fin (n + 1)), max (1 - ‖ξ‖ ^ 2) 0 ∂freqMeasure (n + 1)

/-- Definitional unfolding of `weylConstantEuclidean`. -/
lemma weylConstantEuclidean_def (n : ℕ) :
    weylConstantEuclidean n =
      ∫ ξ : EuclideanSpace ℝ (Fin (n + 1)), max (1 - ‖ξ‖ ^ 2) 0 ∂freqMeasure (n + 1) := by
  rfl

/-- Compact support of `ξ ↦ max (lam - ‖ξ‖²) 0` inside `ball 0 (sqrt (max lam 0))`. -/
private lemma hasCompactSupport_max_sub_norm_sq (d : ℕ) (lam : ℝ) :
    HasCompactSupport (fun ξ : EuclideanSpace ℝ (Fin d) ↦ max (lam - ‖ξ‖ ^ 2) 0) := by
  let R : ℝ := Real.sqrt (max lam 0)
  refine (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) R).of_isClosed_subset
    (isClosed_tsupport _) (Metric.isClosed_closedBall.closure_subset_iff.mpr fun ξ hξ ↦ ?_)
  by_contra hnot
  rw [Metric.mem_closedBall, dist_zero_right, not_le] at hnot
  have hsq : max lam 0 < ‖ξ‖ ^ 2 := by
    have h1 : Real.sqrt (max lam 0) ^ 2 < ‖ξ‖ ^ 2 :=
      pow_lt_pow_left₀ hnot (Real.sqrt_nonneg _) two_ne_zero
    rwa [Real.sq_sqrt (le_max_right lam 0)] at h1
  have hle : lam - ‖ξ‖ ^ 2 ≤ 0 := by linarith [le_max_left lam 0]
  exact hξ (max_eq_right hle)

/-- Integrability of `ξ ↦ max (lam - ‖ξ‖²) 0` against `freqMeasure d`. -/
lemma integrable_max_lam_sub_norm_sq (d : ℕ) (lam : ℝ) :
    Integrable (fun ξ : EuclideanSpace ℝ (Fin d) ↦ max (lam - ‖ξ‖ ^ 2) 0) (freqMeasure d) := by
  have hcont : Continuous fun ξ : EuclideanSpace ℝ (Fin d) ↦ max (lam - ‖ξ‖ ^ 2) 0 := by fun_prop
  rw [freqMeasure_def]
  exact (hcont.integrable_of_hasCompactSupport
    (hasCompactSupport_max_sub_norm_sq d lam)).smul_measure ENNReal.ofReal_ne_top

/-- Integrability of `ξ ↦ max (1 - ‖ξ‖²) 0` against `freqMeasure (n + 1)`. -/
theorem integrable_max_one_sub_norm_sq (n : ℕ) :
    Integrable (fun ξ : EuclideanSpace ℝ (Fin (n + 1)) ↦ max (1 - ‖ξ‖ ^ 2) 0)
      (freqMeasure (n + 1)) :=
  integrable_max_lam_sub_norm_sq (n + 1) 1

/-- Strict positivity of the Euclidean Weyl phase-space constant `weylConstantEuclidean n`. -/
theorem weylConstantEuclidean_pos (n : ℕ) : 0 < weylConstantEuclidean n := by
  rw [weylConstantEuclidean, freqMeasure_def, integral_smul_measure,
    ENNReal.toReal_ofReal (by positivity)]
  refine mul_pos (by positivity) ?_
  have hcont : Continuous fun ξ : EuclideanSpace ℝ (Fin (n + 1)) ↦ max (1 - ‖ξ‖ ^ 2) 0 := by
    fun_prop
  have hint : Integrable (fun ξ : EuclideanSpace ℝ (Fin (n + 1)) ↦ max (1 - ‖ξ‖ ^ 2) 0) volume :=
    hcont.integrable_of_hasCompactSupport (hasCompactSupport_max_sub_norm_sq (n + 1) 1)
  rw [integral_pos_iff_support_of_nonneg
    (f := fun ξ : EuclideanSpace ℝ (Fin (n + 1)) ↦ max (1 - ‖ξ‖ ^ 2) 0)
    (fun _ ↦ le_max_right _ _) hint]
  have hsub : Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 ⊆
      Function.support fun ξ : EuclideanSpace ℝ (Fin (n + 1)) ↦ max (1 - ‖ξ‖ ^ 2) 0 := by
    intro ξ hξ
    rw [Metric.mem_ball, dist_zero_right] at hξ
    have hsq : ‖ξ‖ ^ 2 < 1 := by nlinarith [norm_nonneg ξ]
    rw [Function.mem_support]
    exact ne_of_gt (lt_max_of_lt_left (sub_pos.2 hsq))
  exact lt_of_lt_of_le (Metric.measure_ball_pos volume 0 zero_lt_one) (measure_mono hsub)

/-- Frequency rescaling identity `∫ (λ - ‖ξ‖²)₊ (2π)⁻ᵈ dξ = λ^(1 + d/2) * weylConstantEuclidean n`
for `λ > 0`. -/
theorem integral_max_lam_sub_norm_sq_eq (n : ℕ) {lam : ℝ} (hlam : 0 < lam) :
    ∫ ξ : EuclideanSpace ℝ (Fin (n + 1)), max (lam - ‖ξ‖ ^ 2) 0 ∂freqMeasure (n + 1) =
      lam ^ (1 + ((n + 1 : ℕ) : ℝ) / 2) * weylConstantEuclidean n := by
  have _ : (freqMeasure (n + 1)).IsAddHaarMeasure := freqMeasure_isAddHaarMeasure (n + 1)
  let c : ℝ := Real.sqrt lam
  have hc_pos : 0 < c := Real.sqrt_pos.2 hlam
  have hc_sq : c ^ 2 = lam := Real.sq_sqrt hlam.le
  have hscale : (fun ξ : EuclideanSpace ℝ (Fin (n + 1)) ↦ max (lam - ‖ξ‖ ^ 2) 0) =
      fun ξ ↦ lam * max (1 - ‖c⁻¹ • ξ‖ ^ 2) 0 := by
    ext ξ
    have hnorm : ‖c⁻¹ • ξ‖ ^ 2 = lam⁻¹ * ‖ξ‖ ^ 2 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hc_pos.le), mul_pow, inv_pow, hc_sq]
    rw [hnorm, mul_comm lam, max_mul_of_nonneg _ _ hlam.le, zero_mul, sub_mul, one_mul,
      show lam⁻¹ * ‖ξ‖ ^ 2 * lam = ‖ξ‖ ^ 2 by field_simp [hlam.ne']]
  rw [hscale, integral_const_mul,
    Measure.integral_comp_inv_smul_of_nonneg (freqMeasure (n + 1))
      (fun η : EuclideanSpace ℝ (Fin (n + 1)) ↦ max (1 - ‖η‖ ^ 2) 0) hc_pos.le,
    finrank_euclideanSpace_fin, smul_eq_mul, ← weylConstantEuclidean]
  have hcpow : c ^ (n + 1) = lam ^ (((n + 1 : ℕ) : ℝ) / 2) := by
    dsimp only [c]
    rw [← Real.rpow_natCast (Real.sqrt lam) (n + 1), Real.sqrt_eq_rpow, ← Real.rpow_mul hlam.le]
    ring_nf
  rw [hcpow, ← mul_assoc]
  congr 1
  calc lam * lam ^ (((n + 1 : ℕ) : ℝ) / 2)
      = lam ^ (1 : ℝ) * lam ^ (((n + 1 : ℕ) : ℝ) / 2) := by rw [Real.rpow_one]
    _ = lam ^ (1 + ((n + 1 : ℕ) : ℝ) / 2) := (Real.rpow_add hlam _ _).symm

/-- Total gradient energy `∑_j ∫ (∂_{z_j} g(z))² dz` of a coherent window `g`. -/
def gradEnergy {d : ℕ} (g : CoherentWindow d) : ℝ :=
  ∑ j : Fin d, ∫ z, (partialCoord g j z) ^ 2

/-- Definitional unfolding of `gradEnergy`. -/
lemma gradEnergy_def {d : ℕ} (g : CoherentWindow d) :
    gradEnergy g = ∑ j : Fin d, ∫ z, (partialCoord g j z) ^ 2 := by
  rfl

/-- Nonnegativity `0 ≤ gradEnergy g` of the coherent-window gradient energy. -/
lemma gradEnergy_nonneg {d : ℕ} (g : CoherentWindow d) : 0 ≤ gradEnergy g :=
  Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _

/-- Pointwise coordinate partial derivative of a dilated window `g^ε`. -/
private lemma partialCoord_dilate {d : ℕ} (g : CoherentWindow d) {ε : ℝ} (hε : 0 < ε)
    (j : Fin d) (z : EuclideanSpace ℝ (Fin d)) :
    partialCoord (g.dilate hε) j z = ε ^ (-(d : ℝ) / 2) * ε⁻¹ * partialCoord g j (ε⁻¹ • z) := by
  have hg1 : ContDiff ℝ 1 g := g.smooth.of_le (WithTop.coe_le_coe.mpr le_top)
  have hg_at : HasFDerivAt g (fderiv ℝ g (ε⁻¹ • z)) (ε⁻¹ • z) :=
    (hg1.differentiable one_ne_zero).differentiableAt.hasFDerivAt
  have hsmul_at : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin d) ↦ ε⁻¹ • w)
      (ε⁻¹ • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))) z :=
    (hasFDerivAt_id z).const_smul ε⁻¹
  have hcomp : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin d) ↦ ε ^ (-(d : ℝ) / 2) * g (ε⁻¹ • w))
      (ε ^ (-(d : ℝ) / 2) • ((fderiv ℝ g (ε⁻¹ • z)).comp
        (ε⁻¹ • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))))) z :=
    (hg_at.comp z hsmul_at).const_mul (ε ^ (-(d : ℝ) / 2))
  change fderiv ℝ (fun w ↦ ε ^ (-(d : ℝ) / 2) * g (ε⁻¹ • w)) z (EuclideanSpace.single j 1) = _
  rw [hcomp.fderiv, partialCoord_def]
  simp only [smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.id_apply, smul_eq_mul, ContinuousLinearMap.map_smul]
  ring

/-- Coordinate-wise gradient energy scaling `∫ (∂_{z_j} g^ε)² = ε⁻¹ ^ 2 * ∫ (∂_{z_j} g)²`. -/
theorem integral_norm_partialCoord_dilate_sq {d : ℕ} (g : CoherentWindow d) {ε : ℝ} (hε : 0 < ε)
    (j : Fin d) :
    ∫ z, (partialCoord (g.dilate hε) j z) ^ 2 = ε⁻¹ ^ 2 * ∫ z, (partialCoord g j z) ^ 2 := by
  have hsq : (fun z : EuclideanSpace ℝ (Fin d) ↦ (partialCoord (g.dilate hε) j z) ^ 2) =
      fun z ↦ (ε ^ (-(d : ℝ)) * ε⁻¹ ^ 2) * (partialCoord g j (ε⁻¹ • z)) ^ 2 := by
    ext z
    rw [partialCoord_dilate g hε j z, mul_pow, mul_pow,
      ← Real.rpow_natCast (ε ^ (-(d : ℝ) / 2)) 2, ← Real.rpow_mul hε.le]
    ring_nf
  rw [hsq, integral_const_mul,
    Measure.integral_comp_inv_smul_of_nonneg volume
      (fun w : EuclideanSpace ℝ (Fin d) ↦ (partialCoord g j w) ^ 2) hε.le,
    finrank_euclideanSpace_fin, smul_eq_mul, ← Real.rpow_natCast ε d]
  calc (ε ^ (-(d : ℝ)) * ε⁻¹ ^ 2) * (ε ^ (d : ℝ) * ∫ w, (partialCoord g j w) ^ 2)
      = (ε ^ (-(d : ℝ)) * ε ^ (d : ℝ)) * ε⁻¹ ^ 2 * ∫ w, (partialCoord g j w) ^ 2 := by ring
    _ = ε⁻¹ ^ 2 * ∫ w, (partialCoord g j w) ^ 2 := by
        rw [← Real.rpow_add hε, neg_add_cancel, Real.rpow_zero, one_mul]

/-- Total gradient energy scaling `gradEnergy (g^ε) = ε⁻¹ ^ 2 * gradEnergy g`. -/
theorem gradEnergy_dilate {d : ℕ} (g : CoherentWindow d) {ε : ℝ} (hε : 0 < ε) :
    gradEnergy (g.dilate hε) = ε⁻¹ ^ 2 * gradEnergy g := by
  simp_rw [gradEnergy_def, integral_norm_partialCoord_dilate_sq g hε, ← Finset.mul_sum]

end WeylConstantAndScaling

/-! ### Proposition 2.9: Coherent-State Lower Bound for the Dirichlet Laplacian -/

section LaplacianLowerBound

private lemma memLp_energyIntegrand_one {n : ℕ}
    (Ω : Opens (EuclideanSpace ℝ (Fin (n + 1)))) :
    MemLp (fun _x : EuclideanSpace ℝ (Fin (n + 1)) ↦
      TauCeti.PDE.energyIntegrand (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) 0 0) ⊤
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin (n + 1))))) := by
  have hellip := TauCeti.PDE.uniformlyEllipticOn_const_one_one (n := Fin (n + 1))
    (Ω : Set (EuclideanSpace ℝ (Fin (n + 1))))
  exact TauCeti.PDE.memLp_energyIntegrand_of_bounds (beta := 0) (gamma := 0)
    hellip.upper_nonneg aestronglyMeasurable_const aestronglyMeasurable_const
    aestronglyMeasurable_const (fun _ hx eta xi ↦ hellip.upper_bound hx eta xi)
    (fun _ _ ↦ by simp) (fun _ _ ↦ by simp)

private lemma energyFormH1_one_self_eq_norm_gradient_sq {n : ℕ}
    (Ω : Opens (EuclideanSpace ℝ (Fin (n + 1)))) (w : TauCeti.W1p volume Ω 2) :
    TauCeti.PDE.energyFormH1 (fun _ ↦ 1) 0 0 w w =
      ‖TauCeti.W1p.gradient w‖ ^ 2 := by
  rw [TauCeti.PDE.energyFormH1_zero_zero_eq_setIntegral,
    ← TauCeti.W1p.integral_norm_gradient_sq_eq_norm_gradient_sq]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  simp only [TauCeti.PDE.matrixBilinearForm_apply, dotProduct, EuclideanSpace.real_norm_sq_eq]
  exact Finset.sum_congr rfl fun j _ ↦ by simp [Matrix.mulVec, Matrix.one_apply, dotProduct, sq]

private lemma norm_gradient_sq_eq_sum_partialCoord_sq {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (_hf : ContDiff ℝ 1 f) (x : EuclideanSpace ℝ (Fin d)) :
    ‖∇ f x‖ ^ 2 = ∑ j : Fin d, (partialCoord f j x) ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hgrad : ∇ f x j = partialCoord f j x := by
    have h1 : ⟪∇ f x, EuclideanSpace.single j (1 : ℝ)⟫_ℝ = partialCoord f j x := by
      rw [_root_.gradient, InnerProductSpace.toDual_symm_apply, partialCoord_def]
    rw [EuclideanSpace.inner_single_right] at h1
    simpa using h1
  rw [hgrad]

private noncomputable def coherentStateOnOpens {n : ℕ}
    (U : Opens (EuclideanSpace ℝ (Fin (n + 1))))
    (g : CoherentWindow (n + 1)) {ε : ℝ} (hε : 0 < ε)
    (ξ y : EuclideanSpace ℝ (Fin (n + 1))) :
    Lp ℂ 2 (volume.restrict (U : Set (EuclideanSpace ℝ (Fin (n + 1))))) :=
  ((memLp_coherentStateFun (g.dilate hε) ξ y).restrict (U : Set _)).toLp
    (coherentStateFun (g.dilate hε) ξ y)

private lemma energyFormH1_one_testFunction_sq {n : ℕ}
    (U : Opens (EuclideanSpace ℝ (Fin (n + 1)))) (φ : 𝓓(U, ℝ)) :
    TauCeti.PDE.energyFormH1 (fun _ ↦ 1) 0 0
      (TauCeti.W1p.ofTestFunctionₗ volume U 2 φ)
      (TauCeti.W1p.ofTestFunctionₗ volume U 2 φ) =
      ∫ x, ∑ j : Fin (n + 1), (partialCoord φ j x) ^ 2 := by
  let w : TauCeti.W1p volume U 2 := TauCeti.W1p.ofTestFunctionₗ volume U 2 φ
  change TauCeti.PDE.energyFormH1 (fun _ ↦ 1) 0 0 w w = _
  rw [energyFormH1_one_self_eq_norm_gradient_sq,
    ← TauCeti.W1p.integral_norm_gradient_sq_eq_norm_gradient_sq]
  have hae : (fun x ↦ ‖TauCeti.W1p.gradient w x‖ ^ 2) =ᵐ[volume.restrict U]
      fun x ↦ ∑ j : Fin (n + 1), (partialCoord φ j x) ^ 2 := by
    have hgw : TauCeti.W1p.gradient w =
        TauCeti.gradientTestFunctionLp (mu := volume) (Omega := U) 2 φ :=
      TauCeti.W1p.gradient_ofTestFunctionₗ φ
    filter_upwards [TauCeti.gradientTestFunctionLp_apply_ae (mu := volume) (Omega := U) 2 φ]
      with x hx
    rw [congrArg (fun G : Lp (EuclideanSpace ℝ (Fin (n + 1))) 2 (volume.restrict U) ↦ G x) hgw,
      hx]
    exact norm_gradient_sq_eq_sum_partialCoord_sq
      (φ.contDiff.of_le (WithTop.coe_le_coe.mpr le_top)) x
  rw [integral_congr_ae hae, ← integral_indicator U.isOpen.measurableSet]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  by_cases hxU : x ∈ (U : Set (EuclideanSpace ℝ (Fin (n + 1))))
  · simp [hxU]
  · simp only [hxU, not_false_eq_true, indicator_of_notMem]
    have h0 : (φ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) =ᶠ[𝓝 x] 0 :=
      notMem_tsupport_iff_eventuallyEq.mp fun h ↦ hxU (φ.tsupport_subset h)
    have hp0 : ∀ j : Fin (n + 1), partialCoord φ j x = 0 := fun j ↦ by
      simp [partialCoord_def, h0.fderiv_eq]
    simp [hp0]

private lemma isBounded_erodedDomain_of_measure_ne_top {d : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ_fin : volume Ω ≠ ⊤) {ε : ℝ} (hε : 0 < ε) :
    Bornology.IsBounded (erodedDomain Ω ε) := by
  by_contra hnot
  have hfin_seq : ∀ k : ℕ, ∃ f : Fin k → EuclideanSpace ℝ (Fin d),
      (∀ i, f i ∈ erodedDomain Ω ε) ∧ Pairwise fun i j ↦ 2 * ε < dist (f i) (f j) := by
    intro k
    induction k with
    | zero => exact ⟨Fin.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0⟩
    | succ k ih =>
      obtain ⟨f, hf_mem, hf_pair⟩ := ih
      let U : Set (EuclideanSpace ℝ (Fin d)) := ⋃ i : Fin k, Metric.closedBall (f i) (2 * ε)
      have hU_bnd : Bornology.IsBounded U :=
        isBounded_iUnion.mpr fun _ ↦ isBounded_closedBall
      have hnot_sub : ¬ erodedDomain Ω ε ⊆ U := fun hsub ↦ hnot (hU_bnd.subset hsub)
      obtain ⟨z, hz_mem, hz_not⟩ := Set.not_subset.mp hnot_sub
      let f' : Fin (k + 1) → EuclideanSpace ℝ (Fin d) := fun i ↦
        if h : i.1 < k then f ⟨i.1, h⟩ else z
      refine ⟨f', fun i ↦ ?_, fun i j hij ↦ ?_⟩
      · by_cases hi : i.1 < k <;> simp [f', hi, hz_mem, hf_mem]
      · by_cases hi : i.1 < k <;> by_cases hj : j.1 < k
        · simp only [f', hi, hj, ↓reduceDIte]
          exact hf_pair (fun h ↦ hij (Fin.ext (by simpa [Fin.ext_iff] using h)))
        · have hz_nb : z ∉ Metric.closedBall (f ⟨i.1, hi⟩) (2 * ε) :=
            fun h ↦ hz_not (mem_iUnion.mpr ⟨⟨i.1, hi⟩, h⟩)
          rw [Metric.mem_closedBall, not_le, dist_comm] at hz_nb
          simpa [f', hi, hj] using hz_nb
        · have hz_nb : z ∉ Metric.closedBall (f ⟨j.1, hj⟩) (2 * ε) :=
            fun h ↦ hz_not (mem_iUnion.mpr ⟨⟨j.1, hj⟩, h⟩)
          rw [Metric.mem_closedBall, not_le] at hz_nb
          simpa [f', hi, hj] using hz_nb
        · exact False.elim (hij (Fin.ext (by omega)))
  have hball_pos : 0 < volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) ε) :=
    Metric.measure_ball_pos volume 0 hε
  have hball_ne_top : volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) ε) ≠ ⊤ :=
    measure_ball_lt_top.ne
  obtain ⟨k, hk⟩ := exists_nat_gt
    (volume.real Ω / volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) ε))
  obtain ⟨f, hf_mem, hf_pair⟩ := hfin_seq k
  have hdisj : Pairwise fun i j : Fin k ↦
      Disjoint (Metric.ball (f i) ε) (Metric.ball (f j) ε) := by
    intro i j hij
    rw [Set.disjoint_left]
    intro x hxi hxj
    have h1 : dist (f i) x < ε := by simpa [Metric.mem_ball, dist_comm] using hxi
    have h2 : dist x (f j) < ε := by simpa [Metric.mem_ball] using hxj
    have h3 : 2 * ε < dist (f i) (f j) := hf_pair hij
    linarith [dist_triangle (f i) x (f j)]
  have hsub_u : (⋃ i ∈ (Finset.univ : Finset (Fin k)), Metric.ball (f i) ε) ⊆ Ω :=
    iUnion₂_subset fun i _ _ hx ↦ (hf_mem i).2 (Metric.ball_subset_closedBall hx)
  have hsum_le : (∑ i : Fin k, volume (Metric.ball (f i) ε)) ≤ volume Ω := by
    rw [← measure_biUnion_finset (fun i _ j _ hij ↦ hdisj hij) fun _ _ ↦ measurableSet_ball]
    exact measure_mono hsub_u
  have hball_eq : ∀ i : Fin k, volume (Metric.ball (f i) ε) =
      volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) ε) := fun i ↦ by
    have hpre : (fun x : EuclideanSpace ℝ (Fin d) ↦ x + (-f i)) ⁻¹'
        Metric.ball (0 : EuclideanSpace ℝ (Fin d)) ε = Metric.ball (f i) ε := by
      ext x; simp [Metric.mem_ball, dist_eq_norm, ← sub_eq_add_neg]
    rw [← hpre]
    exact (MeasureTheory.measurePreserving_add_right volume (-f i)).measure_preimage
      measurableSet_ball.nullMeasurableSet
  simp_rw [hball_eq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum_le
  have hreal_le : (k : ℝ) * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) ε) ≤
      volume.real Ω := by
    have hm_le := ENNReal.toReal_mono hΩ_fin hsum_le
    rwa [ENNReal.toReal_mul, ENNReal.toReal_natCast] at hm_le
  have hpos_real : 0 < volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) ε) :=
    ENNReal.toReal_pos hball_pos.ne' hball_ne_top
  have hlt : volume.real Ω < (k : ℝ) * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) ε) :=
    (div_lt_iff₀ hpos_real).mp hk
  linarith

/-- Eroded-domain energy and normalization identity for `coherentStateOnOpens` when
`y ∈ erodedDomain Ω (2 * ε)` and `tsupport g ⊆ ball 0 1`. -/
private lemma coherentStateEroded_w1p0_energy {n : ℕ}
    (Ω Ωε : Opens (EuclideanSpace ℝ (Fin (n + 1))))
    {g : CoherentWindow (n + 1)}
    (hg : g.IsUnitBallSupported) {ε : ℝ} (hε : 0 < ε)
    (hΩε_coe : (Ωε : Set (EuclideanSpace ℝ (Fin (n + 1)))) =
      erodedDomain (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))) ε)
    (ξ : EuclideanSpace ℝ (Fin (n + 1))) {y : EuclideanSpace ℝ (Fin (n + 1))}
    (hy : y ∈ erodedDomain (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))) (2 * ε)) :
    ‖coherentStateOnOpens Ωε g hε ξ y‖ = 1 ∧
      ∃ w_re w_im : TauCeti.W1p0 volume Ωε 2,
        lpRe (volume.restrict (Ωε : Set (EuclideanSpace ℝ (Fin (n + 1)))))
          (coherentStateOnOpens Ωε g hε ξ y) =
          TauCeti.W1p.value (mu := volume) (Omega := Ωε) (p := 2) w_re.1 ∧
        lpIm (volume.restrict (Ωε : Set (EuclideanSpace ℝ (Fin (n + 1)))))
          (coherentStateOnOpens Ωε g hε ξ y) =
          TauCeti.W1p.value (mu := volume) (Omega := Ωε) (p := 2) w_im.1 ∧
        TauCeti.PDE.energyFormH1 (fun _ ↦ 1) 0 0 w_re.1 w_re.1 +
          TauCeti.PDE.energyFormH1 (fun _ ↦ 1) 0 0 w_im.1 w_im.1 =
          ‖ξ‖ ^ 2 + gradEnergy (g.dilate hε) := by
  let f : EuclideanSpace ℝ (Fin (n + 1)) → ℂ := coherentStateFun (g.dilate hε) ξ y
  have hf_supp : tsupport f ⊆ (Ωε : Set (EuclideanSpace ℝ (Fin (n + 1)))) := by
    rw [hΩε_coe]; exact tsupport_coherentStateFun_dilate_subset_erodedDomain hg hε ξ hy
  have hf_smooth : ContDiff ℝ (⊤ : ℕ∞) f := by
    have h1 : ContDiff ℝ (⊤ : ℕ∞) fun w : EuclideanSpace ℝ (Fin (n + 1)) ↦
        Complex.exp (Complex.I * Complex.ofRealCLM (innerSL ℝ ξ w)) :=
      (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp (innerSL ℝ ξ).contDiff)).cexp
    have h2 : ContDiff ℝ (⊤ : ℕ∞) fun w : EuclideanSpace ℝ (Fin (n + 1)) ↦
        Complex.ofRealCLM ((g.dilate hε) (w - y)) :=
      Complex.ofRealCLM.contDiff.comp ((g.dilate hε).smooth.comp (contDiff_id.sub contDiff_const))
    exact h1.mul h2
  have hf_csupp : HasCompactSupport f := by
    obtain ⟨R, hR⟩ := (g.dilate hε).compactSupport.isBounded.subset_closedBall
      (0 : EuclideanSpace ℝ (Fin (n + 1)))
    refine (isCompact_closedBall y R).of_isClosed_subset (isClosed_tsupport f)
      (Metric.isClosed_closedBall.closure_subset_iff.mpr fun x hx ↦ ?_)
    by_contra hnot
    have hcs : f =ᶠ[𝓝 x] 0 := by
      filter_upwards [(continuous_sub_right y).continuousAt.preimage_mem_nhds
        (notMem_tsupport_iff_eventuallyEq.mp fun h ↦ hnot (by
          simpa [Metric.mem_closedBall, dist_eq_norm] using hR h))] with w hw
      simp [f, coherentStateFun_apply, show (g.dilate hε) (w - y) = 0 from hw]
    exact hx (by simp [hcs.eq_of_nhds])
  let u_re : EuclideanSpace ℝ (Fin (n + 1)) → ℝ := fun x ↦ (f x).re
  let u_im : EuclideanSpace ℝ (Fin (n + 1)) → ℝ := fun x ↦ (f x).im
  have hre_supp : tsupport u_re ⊆ (Ωε : Set (EuclideanSpace ℝ (Fin (n + 1)))) :=
    (tsupport_comp_subset Complex.reCLM.map_zero f).trans hf_supp
  have him_supp : tsupport u_im ⊆ (Ωε : Set (EuclideanSpace ℝ (Fin (n + 1)))) :=
    (tsupport_comp_subset Complex.imCLM.map_zero f).trans hf_supp
  let φ_re : 𝓓(Ωε, ℝ) := ⟨u_re, Complex.reCLM.contDiff.comp hf_smooth,
    hf_csupp.comp_left Complex.reCLM.map_zero, hre_supp⟩
  let φ_im : 𝓓(Ωε, ℝ) := ⟨u_im, Complex.imCLM.contDiff.comp hf_smooth,
    hf_csupp.comp_left Complex.imCLM.map_zero, him_supp⟩
  have hφ_re_app : ∀ x, φ_re x = u_re x := fun _ ↦ rfl
  have hφ_im_app : ∀ x, φ_im x = u_im x := fun _ ↦ rfl
  have hnorm_eq : ‖coherentStateOnOpens Ωε g hε ξ y‖ = 1 := by
    have hfull := norm_coherentState (g.dilate hε) ξ y
    rw [← hfull, coherentStateOnOpens, coherentState_def, Lp.norm_toLp, Lp.norm_toLp]
    congr 1
    exact eLpNorm_restrict_eq_of_support_subset hf_smooth.continuous.aestronglyMeasurable
      ((subset_tsupport f).trans hf_supp)
  have h1_re : lpRe (volume.restrict (Ωε : Set (EuclideanSpace ℝ (Fin (n + 1)))))
      (coherentStateOnOpens Ωε g hε ξ y) =
      TauCeti.W1p.value (mu := volume) (Omega := Ωε) (p := 2)
        (TauCeti.W1p.ofTestFunctionₗ volume Ωε 2 φ_re) := by
    refine Lp.ext ?_
    filter_upwards [coeFn_lpRe _ (coherentStateOnOpens Ωε g hε ξ y),
      ((memLp_coherentStateFun (g.dilate hε) ξ y).restrict (Ωε : Set _)).coeFn_toLp,
      TauCeti.W1p.value_ofTestFunctionₗ_ae (mu := volume) (Omega := Ωε) (p := 2) φ_re]
      with x h1 h2 h3
    rw [h1]
    dsimp only [coherentStateOnOpens]
    rw [h2, h3, hφ_re_app]
  have h2_im : lpIm (volume.restrict (Ωε : Set (EuclideanSpace ℝ (Fin (n + 1)))))
      (coherentStateOnOpens Ωε g hε ξ y) =
      TauCeti.W1p.value (mu := volume) (Omega := Ωε) (p := 2)
        (TauCeti.W1p.ofTestFunctionₗ volume Ωε 2 φ_im) := by
    refine Lp.ext ?_
    filter_upwards [coeFn_lpIm _ (coherentStateOnOpens Ωε g hε ξ y),
      ((memLp_coherentStateFun (g.dilate hε) ξ y).restrict (Ωε : Set _)).coeFn_toLp,
      TauCeti.W1p.value_ofTestFunctionₗ_ae (mu := volume) (Omega := Ωε) (p := 2) φ_im]
      with x h1 h2 h3
    rw [h1]
    dsimp only [coherentStateOnOpens]
    rw [h2, h3, hφ_im_app]
  have h3_en : TauCeti.PDE.energyFormH1 (fun _ ↦ 1) 0 0
      (TauCeti.W1p.ofTestFunctionₗ volume Ωε 2 φ_re)
      (TauCeti.W1p.ofTestFunctionₗ volume Ωε 2 φ_re) +
      TauCeti.PDE.energyFormH1 (fun _ ↦ 1) 0 0
      (TauCeti.W1p.ofTestFunctionₗ volume Ωε 2 φ_im)
      (TauCeti.W1p.ofTestFunctionₗ volume Ωε 2 φ_im) =
      ‖ξ‖ ^ 2 + gradEnergy (g.dilate hε) := by
    rw [energyFormH1_one_testFunction_sq Ωε φ_re,
      energyFormH1_one_testFunction_sq Ωε φ_im]
    have hre_eq : (fun x ↦ ∑ j : Fin (n + 1), (partialCoord φ_re j x) ^ 2) =
        fun x ↦ ∑ j : Fin (n + 1), (partialCoord u_re j x) ^ 2 := by
      ext x; refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hp : partialCoord φ_re j x = partialCoord u_re j x := by
        simp [partialCoord_def, funext hφ_re_app]
      rw [hp]
    have him_eq : (fun x ↦ ∑ j : Fin (n + 1), (partialCoord φ_im j x) ^ 2) =
        fun x ↦ ∑ j : Fin (n + 1), (partialCoord u_im j x) ^ 2 := by
      ext x; refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hp : partialCoord φ_im j x = partialCoord u_im j x := by
        simp [partialCoord_def, funext hφ_im_app]
      rw [hp]
    rw [hre_eq, him_eq]
    have hpt_sum : ∀ x,
        (∑ j : Fin (n + 1), (partialCoord u_re j x) ^ 2) +
          (∑ j : Fin (n + 1), (partialCoord u_im j x) ^ 2) =
        ∑ j : Fin (n + 1), ‖partialCoordComplex f j x‖ ^ 2 := by
      intro x
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hf1 : DifferentiableAt ℝ f x :=
        ((hf_smooth.of_le (WithTop.coe_le_coe.mpr le_top)).differentiable
          one_ne_zero).differentiableAt
      have hre_d : partialCoord u_re j x = (partialCoordComplex f j x).re := by
        have hfd := congrArg (fun L ↦ L (EuclideanSpace.single j 1))
          (Complex.reCLM.hasFDerivAt.comp x hf1.hasFDerivAt).fderiv
        change fderiv ℝ (⇑Complex.reCLM ∘ f) x (EuclideanSpace.single j 1) = _
        rw [hfd, ContinuousLinearMap.comp_apply, Complex.reCLM_apply, partialCoordComplex_def]
      have him_d : partialCoord u_im j x = (partialCoordComplex f j x).im := by
        have hfd := congrArg (fun L ↦ L (EuclideanSpace.single j 1))
          (Complex.imCLM.hasFDerivAt.comp x hf1.hasFDerivAt).fderiv
        change fderiv ℝ (⇑Complex.imCLM ∘ f) x (EuclideanSpace.single j 1) = _
        rw [hfd, ContinuousLinearMap.comp_apply, Complex.imCLM_apply, partialCoordComplex_def]
      rw [hre_d, him_d, sq, sq, ← Complex.normSq_apply, Complex.normSq_eq_norm_sq, sq]
    have hint_re : Integrable (fun x ↦ ∑ j : Fin (n + 1), (partialCoord u_re j x) ^ 2) volume := by
      refine integrable_finsetSum _ fun j _ ↦ ?_
      have hre1 : ContDiff ℝ 1 u_re :=
        (Complex.reCLM.contDiff.comp hf_smooth).of_le (WithTop.coe_le_coe.mpr le_top)
      have hc : Continuous fun x ↦ (partialCoord u_re j x) ^ 2 :=
        (continuous_pow 2).comp ((hre1.continuous_fderiv one_ne_zero).clm_apply continuous_const)
      have hsupp : HasCompactSupport fun x ↦ (partialCoord u_re j x) ^ 2 := by
        refine hf_csupp.of_isClosed_subset (isClosed_tsupport _)
          ((isClosed_tsupport f).closure_subset_iff.mpr fun x hx ↦ ?_)
        by_contra hnot
        have hu0 : u_re =ᶠ[𝓝 x] 0 :=
          (notMem_tsupport_iff_eventuallyEq.mp hnot).mono fun w hw ↦ by simp [u_re, hw]
        simp [partialCoord_def, hu0.fderiv_eq] at hx
      exact hc.integrable_of_hasCompactSupport hsupp
    have hint_im : Integrable (fun x ↦ ∑ j : Fin (n + 1), (partialCoord u_im j x) ^ 2) volume := by
      refine integrable_finsetSum _ fun j _ ↦ ?_
      have him1 : ContDiff ℝ 1 u_im :=
        (Complex.imCLM.contDiff.comp hf_smooth).of_le (WithTop.coe_le_coe.mpr le_top)
      have hc : Continuous fun x ↦ (partialCoord u_im j x) ^ 2 :=
        (continuous_pow 2).comp ((him1.continuous_fderiv one_ne_zero).clm_apply continuous_const)
      have hsupp : HasCompactSupport fun x ↦ (partialCoord u_im j x) ^ 2 := by
        refine hf_csupp.of_isClosed_subset (isClosed_tsupport _)
          ((isClosed_tsupport f).closure_subset_iff.mpr fun x hx ↦ ?_)
        by_contra hnot
        have hu0 : u_im =ᶠ[𝓝 x] 0 :=
          (notMem_tsupport_iff_eventuallyEq.mp hnot).mono fun w hw ↦ by simp [u_im, hw]
        simp [partialCoord_def, hu0.fderiv_eq] at hx
      exact hc.integrable_of_hasCompactSupport hsupp
    rw [← integral_add hint_re hint_im]
    simp_rw [hpt_sum]
    rw [integral_finsetSum _ fun j _ ↦ ?_]
    · dsimp only [f]
      simp_rw [integral_norm_partialCoordComplex_coherentStateFun_sq]
      rw [Finset.sum_add_distrib, ← EuclideanSpace.real_norm_sq_eq, gradEnergy_def]
    · have hf1 : ContDiff ℝ 1 f := hf_smooth.of_le (WithTop.coe_le_coe.mpr le_top)
      have hc : Continuous fun x ↦ ‖partialCoordComplex f j x‖ ^ 2 :=
        (continuous_pow 2).comp
          (((hf1.continuous_fderiv one_ne_zero).clm_apply continuous_const).norm)
      have hsupp_j : HasCompactSupport fun x ↦ ‖partialCoordComplex f j x‖ ^ 2 := by
        refine hf_csupp.of_isClosed_subset (isClosed_tsupport _)
          ((isClosed_tsupport f).closure_subset_iff.mpr fun x hx ↦ ?_)
        by_contra hnot
        have hf0 : f =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.mp hnot
        have hfd : fderiv ℝ f x = 0 := hf0.fderiv_eq.trans (fderiv_const_apply (0 : ℂ))
        exact hx (by simp [partialCoordComplex_def, hfd])
      exact hc.integrable_of_hasCompactSupport hsupp_j
  exact ⟨hnorm_eq,
    ⟨TauCeti.W1p.ofTestFunctionₗ volume Ωε 2 φ_re,
      TauCeti.W1p.ofTestFunctionₗ_mem_w1p0Submodule φ_re⟩,
    ⟨TauCeti.W1p.ofTestFunctionₗ volume Ωε 2 φ_im,
      TauCeti.W1p.ofTestFunctionₗ_mem_w1p0Submodule φ_im⟩,
    h1_re, h2_im, h3_en⟩

private lemma integrable_riesz_inner_sq_laplacian {n : ℕ} {α : Type*} [MeasurableSpace α]
    {μ : Measure α} (U : Opens (EuclideanSpace ℝ (Fin (n + 1))))
    (dU : DirichletEigenData U (fun _ ↦ 1)) (lam : ℝ)
    {e : α → Lp ℂ 2 (volume.restrict (U : Set (EuclideanSpace ℝ (Fin (n + 1)))))}
    (he : InnerProductSpace.IsOverfilling ℂ μ e) :
    Integrable
      (fun p ↦ ∑' k : ℕ, max (lam - dU.kappa k) 0 * ‖⟪dU.basisℂ k, e p⟫_ℂ‖ ^ 2) μ := by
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

private lemma energyFormH1_one_abs_le {n : ℕ}
    (U : Opens (EuclideanSpace ℝ (Fin (n + 1)))) (u v : TauCeti.W1p0 volume U 2) :
    |TauCeti.PDE.energyFormH1 (fun _ : EuclideanSpace ℝ (Fin (n + 1)) ↦ 1) 0 0 u.1 v.1| ≤
      1 * ‖TauCeti.W1p.gradient u.1‖ * ‖TauCeti.W1p.gradient v.1‖ := by
  have h_eq : TauCeti.PDE.energyFormH1 (fun _ : EuclideanSpace ℝ (Fin (n + 1)) ↦ 1) 0 0 u.1 v.1 =
      ⟪TauCeti.W1p.gradient v.1, TauCeti.W1p.gradient u.1⟫_ℝ := by
    rw [TauCeti.PDE.energyFormH1_zero_zero_eq_setIntegral,
      L2.inner_def (TauCeti.W1p.gradient v.1) (TauCeti.W1p.gradient u.1)]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    simp [TauCeti.PDE.matrixBilinearForm_apply, PiLp.inner_apply, dotProduct, mul_comm]
  rw [h_eq]
  linarith [abs_real_inner_le_norm (TauCeti.W1p.gradient v.1) (TauCeti.W1p.gradient u.1)]

private lemma rieszSum_laplacian_lower_bound_eroded_aux {n : ℕ}
    {Ω Ωε : Opens (EuclideanSpace ℝ (Fin (n + 1)))}
    (hΩ_fin : volume (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))) ≠ ⊤)
    (d : DirichletEigenData Ω (fun _ ↦ 1)) {g : CoherentWindow (n + 1)}
    (hg : g.IsUnitBallSupported) {ε lam : ℝ} (hε : 0 < ε) (hlam : 0 < lam)
    (hΩε_coe : (Ωε : Set (EuclideanSpace ℝ (Fin (n + 1)))) =
      erodedDomain (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))) ε)
    (h2ε_ne : (erodedDomain (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))) (2 * ε)).Nonempty) :
    lam ^ (1 + ((n + 1 : ℕ) : ℝ) / 2) *
        volume.real (erodedDomain (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))) (2 * ε)) *
        ∫ ξ : EuclideanSpace ℝ (Fin (n + 1)),
          max (1 - ‖ξ‖ ^ 2 - lam⁻¹ * gradEnergy (g.dilate hε)) 0 ∂freqMeasure (n + 1) ≤
      rieszSum d.kappa lam := by
  let Ωset : Set (EuclideanSpace ℝ (Fin (n + 1))) := Ω
  have h2ε_sub_ε : erodedDomain Ωset (2 * ε) ⊆ erodedDomain Ωset ε :=
    fun x ⟨hxΩ, hxB⟩ ↦ ⟨hxΩ, (Metric.closedBall_subset_closedBall (by linarith)).trans hxB⟩
  have hsub : Ωε ≤ Ω := fun x hx ↦ by
    change x ∈ (Ωε : Set (EuclideanSpace ℝ (Fin (n + 1)))) at hx
    rw [hΩε_coe] at hx; exact hx.1
  have hΩε_bnd : Bornology.IsBounded (Ωε : Set (EuclideanSpace ℝ (Fin (n + 1)))) := by
    rw [hΩε_coe]
    exact isBounded_erodedDomain_of_measure_ne_top hΩ_fin hε
  obtain ⟨dε⟩ := exists_dirichletEigenData_laplacian hΩε_bnd
    (h2ε_ne.mono (hΩε_coe ▸ h2ε_sub_ε))
  have hsymm : ∀ (U : Opens (EuclideanSpace ℝ (Fin (n + 1))))
      (u v : TauCeti.W1p0 volume U 2),
      TauCeti.PDE.energyFormH1 (fun _ ↦ 1) 0 0 u.1 v.1 =
      TauCeti.PDE.energyFormH1 (fun _ ↦ 1) 0 0 v.1 u.1 :=
    fun _ u v ↦ TauCeti.PDE.energyFormH1_comm_of_isSymm_ae
      (.of_forall fun _ ↦ Matrix.isSymm_one) u.1 v.1
  have hnonneg : ∀ (U : Opens (EuclideanSpace ℝ (Fin (n + 1))))
      (w : TauCeti.W1p0 volume U 2),
      0 ≤ TauCeti.PDE.energyFormH1 (fun _ ↦ 1) 0 0 w.1 w.1 :=
    fun U w ↦ by rw [energyFormH1_one_self_eq_norm_gradient_sq U w.1]; exact sq_nonneg _
  have hmono : rieszSum dε.kappa lam ≤ rieszSum d.kappa lam :=
    rieszSum_mono_domain hsub dε d (memLp_energyIntegrand_one Ωε) (memLp_energyIntegrand_one Ω)
      (hsymm Ω) (hnonneg Ω) lam
  have hover_raw := isOverfilling_coherentState_eroded Ω.isOpen hg hε
  let csE (ξ y : EuclideanSpace ℝ (Fin (n + 1))) :
      Lp ℂ 2 (volume.restrict (Ωε : Set (EuclideanSpace ℝ (Fin (n + 1))))) :=
    coherentStateOnOpens Ωε g hε ξ y
  have hover : InnerProductSpace.IsOverfilling ℂ
      ((freqMeasure (n + 1)).prod (volume.restrict Ωset))
      (fun p ↦ csE p.1 p.2) := by
    have h1 : ∀ (S : Set (EuclideanSpace ℝ (Fin (n + 1))))
        (hS : S = erodedDomain Ωset ε),
        InnerProductSpace.IsOverfilling ℂ
          ((freqMeasure (n + 1)).prod (volume.restrict Ωset))
          (fun p : EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1)) ↦
            ((memLp_coherentStateFun (g.dilate hε) p.1 p.2).restrict S).toLp
              (coherentStateFun (g.dilate hε) p.1 p.2)) := by
      rintro S rfl; exact hover_raw
    exact h1 (Ωε : Set (EuclideanSpace ℝ (Fin (n + 1)))) hΩε_coe
  have hberezin := rieszSum_eq_integral_of_isOverfilling hover dε lam
  let μprod := (freqMeasure (n + 1)).prod (volume.restrict Ωset)
  let F : EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1)) → ℝ := fun p ↦
    ∑' k : ℕ, max (lam - dε.kappa k) 0 * ‖⟪dε.basisℂ k, csE p.1 p.2⟫_ℂ‖ ^ 2
  have hF_nonneg : ∀ p, 0 ≤ F p :=
    fun p ↦ tsum_nonneg fun _ ↦ mul_nonneg (le_max_right _ _) (sq_nonneg _)
  have hF_int : Integrable F μprod :=
    integrable_riesz_inner_sq_laplacian Ωε dε lam hover
  let S : Set (EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1))) :=
    Set.univ ×ˢ erodedDomain Ωset (2 * ε)
  have h2ε_meas : MeasurableSet (erodedDomain Ωset (2 * ε)) :=
    (isOpen_erodedDomain Ω.isOpen (2 * ε)).measurableSet
  have hμ_rest : μprod.restrict S =
      (freqMeasure (n + 1)).prod (volume.restrict (erodedDomain Ωset (2 * ε))) := by
    have hsub2 : erodedDomain Ωset (2 * ε) ⊆ Ωset := fun x hx ↦ hx.1
    have hu : freqMeasure (n + 1) = (freqMeasure (n + 1)).restrict Set.univ :=
      Measure.restrict_univ.symm
    dsimp only [μprod, S]
    rw [hu, Measure.prod_restrict,
      Measure.restrict_restrict (MeasurableSet.univ.prod h2ε_meas),
      Set.prod_inter_prod, Set.univ_inter, Set.inter_eq_left.mpr hsub2,
      ← Measure.prod_restrict, ← hu]
  have hset_le : ∫ p in S, F p ∂μprod ≤ rieszSum dε.kappa lam :=
    (setIntegral_le_integral hF_int (.of_forall hF_nonneg)).trans_eq hberezin.symm
  have hpt_lower : ∀ (ξ y : EuclideanSpace ℝ (Fin (n + 1))),
      y ∈ erodedDomain Ωset (2 * ε) →
      max (lam - gradEnergy (g.dilate hε) - ‖ξ‖ ^ 2) 0 ≤ F (ξ, y) := by
    intro ξ y hy
    obtain ⟨hnorm1, w_re, w_im, hre_eq, him_eq, henergy_eq⟩ :=
      coherentStateEroded_w1p0_energy Ω Ωε hg hε hΩε_coe ξ hy
    have hlow := le_tsum_riesz_inner_sq_of_mem_w1p0 dε (memLp_energyIntegrand_one Ωε) (hsymm Ωε)
      (c₀ := 1) (C₀ := 1) zero_lt_one
      (fun v ↦ by rw [one_mul, energyFormH1_one_self_eq_norm_gradient_sq])
      (energyFormH1_one_abs_le Ωε)
      hre_eq him_eq hnorm1 lam
    rw [henergy_eq] at hlow
    have hrew : lam - gradEnergy (g.dilate hε) - ‖ξ‖ ^ 2 =
        lam - (‖ξ‖ ^ 2 + gradEnergy (g.dilate hε)) := by ring
    rwa [hrew]
  let G : EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1)) → ℝ := fun p ↦
    max (lam - gradEnergy (g.dilate hε) - ‖p.1‖ ^ 2) 0
  have h2ε_fin : volume (erodedDomain Ωset (2 * ε)) < ⊤ :=
    (measure_mono fun x (hx : x ∈ erodedDomain Ωset (2 * ε)) ↦ hx.1).trans_lt hΩ_fin.lt_top
  have hG_int : Integrable G
      ((freqMeasure (n + 1)).prod (volume.restrict (erodedDomain Ωset (2 * ε)))) := by
    have _ : IsFiniteMeasure (volume.restrict (erodedDomain Ωset (2 * ε))) :=
      ⟨by simpa using h2ε_fin⟩
    dsimp only [G]
    exact Integrable.comp_fst (μ := freqMeasure (n + 1))
      (ν := volume.restrict (erodedDomain Ωset (2 * ε)))
      (integrable_max_lam_sub_norm_sq (n + 1) (lam - gradEnergy (g.dilate hε)))
  have hF_int_rest : Integrable F
      ((freqMeasure (n + 1)).prod (volume.restrict (erodedDomain Ωset (2 * ε)))) := by
    rw [← hμ_rest]
    exact hF_int.restrict
  have hprod_le :
      (∫ p, G p ∂((freqMeasure (n + 1)).prod (volume.restrict (erodedDomain Ωset (2 * ε))))) ≤
        rieszSum d.kappa lam := by
    refine (integral_mono_ae hG_int hF_int_rest ?_).trans (by
      rw [← hμ_rest] at hF_int_rest ⊢; exact hset_le.trans hmono)
    rw [← hμ_rest]
    filter_upwards [ae_restrict_mem (MeasurableSet.univ.prod h2ε_meas)] with p hp
    exact hpt_lower p.1 p.2 hp.2
  have hG_eval :
      (∫ p, G p ∂((freqMeasure (n + 1)).prod (volume.restrict (erodedDomain Ωset (2 * ε))))) =
        volume.real (erodedDomain Ωset (2 * ε)) *
          ∫ ξ : EuclideanSpace ℝ (Fin (n + 1)),
            max (lam - gradEnergy (g.dilate hε) - ‖ξ‖ ^ 2) 0 ∂freqMeasure (n + 1) := by
    have _ : IsFiniteMeasure (volume.restrict (erodedDomain Ωset (2 * ε))) :=
      ⟨by simpa using h2ε_fin⟩
    rw [integral_prod G hG_int]
    simp_rw [G, setIntegral_const, smul_eq_mul]
    rw [integral_const_mul]
  have _ : (freqMeasure (n + 1)).IsAddHaarMeasure := freqMeasure_isAddHaarMeasure (n + 1)
  let c : ℝ := Real.sqrt lam
  have hc_pos : 0 < c := Real.sqrt_pos.2 hlam
  have hc_sq : c ^ 2 = lam := Real.sq_sqrt hlam.le
  have hscale :
      (fun ξ : EuclideanSpace ℝ (Fin (n + 1)) ↦
        max (lam - gradEnergy (g.dilate hε) - ‖ξ‖ ^ 2) 0) =
      fun ξ ↦ lam * max (1 - ‖c⁻¹ • ξ‖ ^ 2 - lam⁻¹ * gradEnergy (g.dilate hε)) 0 := by
    ext ξ
    have hnorm : ‖c⁻¹ • ξ‖ ^ 2 = lam⁻¹ * ‖ξ‖ ^ 2 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hc_pos.le), mul_pow, inv_pow, hc_sq]
    rw [hnorm, mul_comm lam, max_mul_of_nonneg _ _ hlam.le, zero_mul, sub_mul, sub_mul, one_mul]
    field_simp [hlam.ne']
    congr 1; ring
  have hrescaled :
      (∫ ξ : EuclideanSpace ℝ (Fin (n + 1)),
        max (lam - gradEnergy (g.dilate hε) - ‖ξ‖ ^ 2) 0 ∂freqMeasure (n + 1)) =
      lam ^ (1 + ((n + 1 : ℕ) : ℝ) / 2) *
        ∫ η : EuclideanSpace ℝ (Fin (n + 1)),
          max (1 - ‖η‖ ^ 2 - lam⁻¹ * gradEnergy (g.dilate hε)) 0 ∂freqMeasure (n + 1) := by
    rw [hscale, integral_const_mul,
      Measure.integral_comp_inv_smul_of_nonneg (freqMeasure (n + 1))
        (fun η : EuclideanSpace ℝ (Fin (n + 1)) ↦
          max (1 - ‖η‖ ^ 2 - lam⁻¹ * gradEnergy (g.dilate hε)) 0) hc_pos.le,
      finrank_euclideanSpace_fin, smul_eq_mul]
    have hcpow : c ^ (n + 1) = lam ^ (((n + 1 : ℕ) : ℝ) / 2) := by
      dsimp only [c]
      rw [← Real.rpow_natCast (Real.sqrt lam) (n + 1), Real.sqrt_eq_rpow, ← Real.rpow_mul hlam.le]
      congr 1; ring
    rw [hcpow, ← mul_assoc]
    congr 1
    calc lam * lam ^ (((n + 1 : ℕ) : ℝ) / 2)
        = lam ^ (1 : ℝ) * lam ^ (((n + 1 : ℕ) : ℝ) / 2) := by rw [Real.rpow_one]
      _ = lam ^ (1 + ((n + 1 : ℕ) : ℝ) / 2) := (Real.rpow_add hlam _ _).symm
  rw [hG_eval, hrescaled] at hprod_le
  linarith

/-- Eroded-domain coherent-state lower bound: for an open set `Ω` of finite Lebesgue measure,
`0 < ε`, `0 < lam`, and a unit-ball-supported window `g`,
`λ^(1 + (n+1)/2) |Ω_{2ε}| ∫ (1 - ‖ξ‖² - λ⁻¹ ‖∇g^ε‖₂²)₊ (2π)^{-(n+1)} dξ ≤ rieszSum d.kappa lam`. -/
theorem rieszSum_laplacian_lower_bound_eroded {n : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin (n + 1)))}
    (hΩ_fin : volume (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))) ≠ ⊤)
    (d : DirichletEigenData Ω (fun _ ↦ 1)) {g : CoherentWindow (n + 1)}
    (hg : g.IsUnitBallSupported) {ε lam : ℝ} (hε : 0 < ε) (hlam : 0 < lam) :
    lam ^ (1 + ((n + 1 : ℕ) : ℝ) / 2) *
        volume.real (erodedDomain (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))) (2 * ε)) *
        ∫ ξ : EuclideanSpace ℝ (Fin (n + 1)),
          max (1 - ‖ξ‖ ^ 2 - lam⁻¹ * gradEnergy (g.dilate hε)) 0 ∂freqMeasure (n + 1) ≤
      rieszSum d.kappa lam := by
  rcases (erodedDomain (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))) (2 * ε)).eq_empty_or_nonempty
    with hemp | h2ε_ne
  · rw [hemp, measureReal_empty, mul_zero, zero_mul]
    exact rieszSum_nonneg _ _
  exact rieszSum_laplacian_lower_bound_eroded_aux
    (Ωε := ⟨erodedDomain (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))) ε,
      isOpen_erodedDomain Ω.isOpen ε⟩)
    hΩ_fin d hg hε hlam rfl h2ε_ne

/-- Asymptotic `liminf` Weyl lower bound for the Euclidean Dirichlet Laplacian on open domains
of finite Lebesgue measure. -/
theorem liminf_rieszSum_laplacian_ge {n : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin (n + 1)))}
    (hΩ_fin : volume (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))) ≠ ⊤)
    (d : DirichletEigenData Ω (fun _ ↦ 1)) :
    ((volume.real (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))) * weylConstantEuclidean n : ℝ) :
        EReal) ≤
      Filter.liminf
        (fun lam : ℝ ↦
          ((lam ^ (-1 - ((n + 1 : ℕ) : ℝ) / 2) * rieszSum d.kappa lam : ℝ) : EReal))
        Filter.atTop := by
  obtain ⟨g, hg⟩ := exists_unitBallCoherentWindow (n + 1)
  have heroded_step : ∀ {ε : ℝ} (hε : 0 < ε),
      ((volume.real (erodedDomain (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))) (2 * ε)) *
          weylConstantEuclidean n : ℝ) : EReal) ≤
        Filter.liminf
          (fun lam : ℝ ↦
            ((lam ^ (-1 - ((n + 1 : ℕ) : ℝ) / 2) * rieszSum d.kappa lam : ℝ) : EReal))
          Filter.atTop := by
    intro ε hε
    let I_ε : ℝ → ℝ := fun lam ↦
      volume.real (erodedDomain (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))) (2 * ε)) *
        ∫ ξ : EuclideanSpace ℝ (Fin (n + 1)),
          max (1 - ‖ξ‖ ^ 2 - lam⁻¹ * gradEnergy (g.dilate hε)) 0 ∂freqMeasure (n + 1)
    have hdom : Tendsto I_ε atTop
        (nhds (volume.real (erodedDomain (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))) (2 * ε)) *
          weylConstantEuclidean n)) := by
      refine tendsto_const_nhds.mul ?_
      rw [weylConstantEuclidean]
      refine tendsto_integral_filter_of_dominated_convergence
        (fun ξ : EuclideanSpace ℝ (Fin (n + 1)) ↦ max (1 - ‖ξ‖ ^ 2) 0)
        (.of_forall fun lam ↦ (by fun_prop : Continuous fun ξ : EuclideanSpace ℝ (Fin (n + 1)) ↦
          max (1 - ‖ξ‖ ^ 2 - lam⁻¹ * gradEnergy (g.dilate hε)) 0).aestronglyMeasurable)
        ?_ (integrable_max_one_sub_norm_sq n) (.of_forall fun ξ ↦ ?_)
      · filter_upwards [eventually_gt_atTop (0 : ℝ)] with lam hlam
        refine .of_forall fun ξ ↦ ?_
        have hge0 : 0 ≤ max (1 - ‖ξ‖ ^ 2 - lam⁻¹ * gradEnergy (g.dilate hε)) 0 := le_max_right _ _
        rw [Real.norm_of_nonneg hge0]
        have hsub : 1 - ‖ξ‖ ^ 2 - lam⁻¹ * gradEnergy (g.dilate hε) ≤ 1 - ‖ξ‖ ^ 2 := by
          have : 0 ≤ lam⁻¹ * gradEnergy (g.dilate hε) :=
            mul_nonneg (inv_nonneg.2 hlam.le) (gradEnergy_nonneg _)
          linarith
        exact max_le_max_right 0 hsub
      · have h0 : Tendsto (fun lam : ℝ ↦ 1 - ‖ξ‖ ^ 2 - lam⁻¹ * gradEnergy (g.dilate hε))
            atTop (nhds (1 - ‖ξ‖ ^ 2 - 0 * gradEnergy (g.dilate hε))) :=
          tendsto_const_nhds.sub (tendsto_inv_atTop_zero.mul_const _)
        have hcomp :=
          (continuous_id.max (continuous_const (y := (0 : ℝ)))).continuousAt.tendsto.comp h0
        simpa only [Function.comp_def, id_eq, zero_mul, sub_zero] using hcomp
    have hev_le : ∀ᶠ lam : ℝ in atTop,
        (I_ε lam : EReal) ≤
          ((lam ^ (-1 - ((n + 1 : ℕ) : ℝ) / 2) * rieszSum d.kappa lam : ℝ) : EReal) := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with lam hlam
      rw [EReal.coe_le_coe_iff]
      have hlow := rieszSum_laplacian_lower_bound_eroded hΩ_fin d hg hε hlam
      have hpow_pos : 0 < lam ^ (1 + ((n + 1 : ℕ) : ℝ) / 2) := Real.rpow_pos_of_pos hlam _
      have hneg : lam ^ (-1 - ((n + 1 : ℕ) : ℝ) / 2) =
          (lam ^ (1 + ((n + 1 : ℕ) : ℝ) / 2))⁻¹ := by
        rw [← Real.rpow_neg hlam.le]
        ring_nf
      rw [hneg, inv_mul_eq_div, le_div_iff₀' hpow_pos]
      dsimp only [I_ε]
      rw [← mul_assoc]
      exact hlow
    exact (EReal.tendsto_coe.mpr hdom).liminf_eq ▸ liminf_le_liminf hev_le
  let seq : ℕ → Set (EuclideanSpace ℝ (Fin (n + 1))) :=
    fun m ↦ erodedDomain (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))) (2 * (1 / ((m : ℝ) + 1)))
  have hmono_seq : Monotone seq := by
    intro m k hmk x ⟨hxΩ, hxB⟩
    refine ⟨hxΩ, (Metric.closedBall_subset_closedBall ?_).trans hxB⟩
    have hm_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have hle : (m : ℝ) + 1 ≤ (k : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hmk 1
    gcongr
  have hunion : (⋃ m : ℕ, seq m) = (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))) := by
    ext x
    simp only [mem_iUnion, seq, erodedDomain_def, mem_ofPred_eq]
    refine ⟨fun ⟨_, hxΩ, _⟩ ↦ hxΩ, fun hxΩ ↦ ?_⟩
    obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.1 Ω.isOpen x hxΩ
    obtain ⟨m, hm⟩ := exists_nat_gt (4 / r)
    have hm_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    refine ⟨m, hxΩ, fun y hy ↦ hr_sub ?_⟩
    rw [Metric.mem_closedBall] at hy
    rw [Metric.mem_ball]
    have h2m : 2 * (1 / ((m : ℝ) + 1)) < r / 2 := by
      rw [mul_one_div, div_lt_div_iff₀ hm_pos two_pos]
      have h4 : 4 < (m : ℝ) * r := (div_lt_iff₀ hr_pos).1 hm
      nlinarith
    linarith
  have hmeas_tendsto : Tendsto (fun m : ℕ ↦ volume.real (seq m)) atTop
      (nhds (volume.real (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))))) := by
    have h1 := tendsto_measure_iUnion_atTop (μ := volume) hmono_seq
    rw [hunion] at h1
    exact (ENNReal.tendsto_toReal hΩ_fin).comp h1
  have hprod_tendsto : Tendsto
      (fun m : ℕ ↦ ((volume.real (seq m) * weylConstantEuclidean n : ℝ) : EReal))
      atTop
      (nhds ((volume.real (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))) *
        weylConstantEuclidean n : ℝ) : EReal)) :=
    EReal.tendsto_coe.mpr (hmeas_tendsto.mul_const (weylConstantEuclidean n))
  refine le_of_tendsto_of_tendsto hprod_tendsto
    tendsto_const_nhds (Eventually.of_forall fun m ↦ ?_)
  exact heroded_step (by positivity : (0 : ℝ) < 1 / ((m : ℝ) + 1))

end LaplacianLowerBound

end Papers.arxiv_2406_16657
