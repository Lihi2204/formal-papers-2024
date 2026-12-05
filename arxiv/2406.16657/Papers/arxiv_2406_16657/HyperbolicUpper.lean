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

public import Papers.arxiv_2406_16657.HyperbolicLower

import Papers.arxiv_2406_16657.HyperbolicTransformUpper

/-!
# Hyperbolic Dirichlet Riesz Upper Bound and Weyl Law (Theorem 3.5 and Corollary 3.6)

Formalization of `Theorem 3.5` (thickening Riesz-mean upper bound and `limsup` Weyl bound) and
`Corollary 3.6` (Dirichlet Weyl asymptotic law) for `H = -∂_{x₁}² - e^{2x₁} Δ_{\tilde{x}}` of
Timon Ruben Weinmann, *The Coherent State Transform and an Application to the Hyperbolic Laplacian*
(`arXiv:2406.16657v2`), proved under standard Lean axioms for all bounded open sets `Ω ⊆ ℝⁿ⁺¹`.

## Source correspondence

- **Section 3.3 (`main.tex` lines `448–500`)** (`arXiv:2406.16657v2`):
  - `rieszSum_hyperbolic_le_thickening`: `Theorem 3.5` (`main.tex` lines `448–496`, specifically
    the `Ω^ε` thickening Riesz-mean upper bound at line `488`).
  - `limsup_rieszSum_hyperbolic_le`: `Theorem 3.5` (`main.tex` lines `448–496`, `limsup` bound at
    lines `493–495`).
  - `tendsto_rieszSum_hyperbolic`: `Corollary 3.6` (`main.tex` lines `497–500`).
  - `unitBall_hyperbolicUpper_witness`: unconditional joint-hypothesis non-vacuity witness on
    `Metric.ball 0 1 ⊆ ℝⁿ⁺¹` (`n ≥ 1`).
-/

public section

noncomputable section

open Bornology Filter MeasureTheory Set TopologicalSpace Topology
open scoped ENNReal FourierTransform InnerProductSpace Matrix NNReal lp

namespace Papers.arxiv_2406_16657

/-! ### Section 3.3: Hyperbolic Riesz Upper Bound and Weyl Asymptotics -/

section HyperbolicUpperBound

private abbrev ℝE (n : ℕ) := EuclideanSpace ℝ (Fin (n + 1))

private abbrev normSqTilde {n : ℕ} (ξ : ℝE n) : ℝ := ∑ j : Fin n, (ξ j.succ) ^ 2

private abbrev cohSq {n : ℕ} (g : CoherentWindow (n + 1)) (p : ℝE n × ℝE n)
    (ψ : Lp ℂ 2 (volume : Measure (ℝE n))) : ℝ := ‖⟪coherentState g p.1 p.2, ψ⟫_ℂ‖ ^ 2

private abbrev hypM {n : ℕ} (a c b : ℝ) (ξ y : ℝE n) : ℝ :=
  max (a - (ξ 0) ^ 2 - c * Real.exp (2 * y 0) * normSqTilde ξ + b) 0

private lemma l2_norm_sq_real {α : Type*} [MeasurableSpace α] {μ : Measure α} (u : Lp ℝ 2 μ) :
    ‖u‖ ^ 2 = ∫ x, (u x) ^ 2 ∂μ := by
  rw [← norm_lpOfReal μ u, l2_norm_sq_eq_integral_general]
  exact integral_congr_ae ((coeFn_lpOfReal μ u).mono fun x hx ↦ by
    dsimp only; rw [hx, Complex.norm_real, Real.norm_eq_abs, sq_abs])

private lemma integrable_indicator_max_hyperbolicSymbol {n : ℕ} {S : Set (ℝE n)}
    (hS_bdd : IsBounded S) (hS_meas : MeasurableSet S) {a c b : ℝ} (hc : 0 < c) :
    Integrable ((Set.univ ×ˢ S).indicator fun p : ℝE n × ℝE n ↦ hypM a c b p.1 p.2)
      (liouvilleMeasure (n + 1)) := by
  have : SFinite (freqMeasure (n + 1)) := by rw [freqMeasure_def]; infer_instance
  rw [integrable_indicator_iff (MeasurableSet.univ.prod hS_meas), IntegrableOn,
    liouvilleMeasure_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ]
  exact (integrable_max_hyperbolicPhaseSymbol (n := n) hS_bdd (C₀ := a - 1 + b) hc).congr
    (.of_forall fun p ↦ congrArg (max · 0) (by dsimp only [normSqTilde]; ring))

private lemma memLp_eigenZeroExtend {n : ℕ} {Ω : Opens (ℝE n)}
    (d : DirichletEigenData Ω (hyperbolicCoeff n)) (k : ℕ) :
    MemLp (fun x ↦ (((Ω : Set (ℝE n)).indicator (d.basis k : ℝE n → ℝ) x : ℝ) : ℂ)) 2 volume := by
  have hr := (memLp_indicator_iff_restrict Ω.isOpen.measurableSet.nullMeasurableSet).2
    (Lp.memLp (d.basis k))
  exact hr.mono (Complex.ofRealCLM.continuous.comp_aestronglyMeasurable hr.aestronglyMeasurable)
    (.of_forall fun _ ↦ by rw [Complex.norm_real])

private noncomputable def eigenZeroExtend {n : ℕ} {Ω : Opens (ℝE n)}
    (d : DirichletEigenData Ω (hyperbolicCoeff n)) (k : ℕ) : Lp ℂ 2 (volume : Measure (ℝE n)) :=
  (memLp_eigenZeroExtend d k).toLp _

private lemma coeFn_eigenZeroExtend {n : ℕ} {Ω : Opens (ℝE n)}
    (d : DirichletEigenData Ω (hyperbolicCoeff n)) (k : ℕ) :
    (eigenZeroExtend d k : ℝE n → ℂ) =ᵐ[volume]
      fun x ↦ (((Ω : Set (ℝE n)).indicator (d.basis k : ℝE n → ℝ) x : ℝ) : ℂ) :=
  (memLp_eigenZeroExtend d k).coeFn_toLp

private lemma norm_eigenZeroExtend {n : ℕ} {Ω : Opens (ℝE n)}
    (d : DirichletEigenData Ω (hyperbolicCoeff n)) (k : ℕ) : ‖eigenZeroExtend d k‖ = 1 := by
  refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
  have hae : (fun x ↦ ‖(eigenZeroExtend d k : ℝE n → ℂ) x‖ ^ 2) =ᵐ[volume]
      (Ω : Set (ℝE n)).indicator (fun x ↦ (d.basis k x) ^ 2) :=
    (coeFn_eigenZeroExtend d k).mono fun x hx ↦ by
      dsimp only; rw [hx, Complex.norm_real, Real.norm_eq_abs, sq_abs]
      by_cases hxΩ : x ∈ (Ω : Set (ℝE n)) <;> simp [hxΩ]
  rw [l2_norm_sq_eq_integral_general, one_pow, integral_congr_ae hae,
    integral_indicator Ω.isOpen.measurableSet, ← l2_norm_sq_real, d.basis.orthonormal.1 k, one_pow]

private lemma matrixBilinearForm_hyperbolicCoeff_self {n : ℕ} (x v : ℝE n) :
    TauCeti.PDE.matrixBilinearForm (hyperbolicCoeff n x) v v =
      (v 0) ^ 2 + ∑ j : Fin n, Real.exp (2 * x 0) * (v j.succ) ^ 2 := by
  rw [TauCeti.PDE.matrixBilinearForm_apply, hyperbolicCoeff_def, dotProduct]
  simp_rw [Matrix.mulVec_diagonal]
  rw [Fin.sum_univ_succ]
  simp only [Fin.succ_ne_zero, ↓reduceIte, one_mul, sq]
  congr 1
  exact Finset.sum_congr rfl fun j _ ↦ by ring

private lemma value_extendByZeroL_eigen_ae {n : ℕ} {Ω : Opens (ℝE n)}
    (d : DirichletEigenData Ω (hyperbolicCoeff n)) (k : ℕ) :
    (TauCeti.W1p.value ((TauCeti.W1p0.extendByZeroL (le_top : Ω ≤ ⊤) (d.u k) :
      TauCeti.W1p0 volume (⊤ : Opens (ℝE n)) 2) :
      TauCeti.W1p volume (⊤ : Opens (ℝE n)) 2) : ℝE n → ℝ) =ᵐ[volume]
      (Ω : Set (ℝE n)).indicator (d.basis k : ℝE n → ℝ) := by
  have hv := TauCeti.W1p0.value_extendByZeroL (le_top : Ω ≤ ⊤) (d.u k)
  have hc := TauCeti.coeFn_extendByZeroLpₗᵢ ℝ (μ := volume)
    Ω.isOpen.measurableSet.nullMeasurableSet (le_top : Ω ≤ ⊤)
    (TauCeti.W1p.value (d.u k : TauCeti.W1p volume Ω 2))
  simp only [Opens.coe_top, Measure.restrict_univ] at hc
  filter_upwards [hc] with x hx
  rw [hv, hx, d.value_u k]

private lemma gradient_extendByZeroL_eigen_ae {n : ℕ} {Ω : Opens (ℝE n)}
    (d : DirichletEigenData Ω (hyperbolicCoeff n)) (k : ℕ) :
    (TauCeti.W1p.gradient ((TauCeti.W1p0.extendByZeroL (le_top : Ω ≤ ⊤) (d.u k) :
      TauCeti.W1p0 volume (⊤ : Opens (ℝE n)) 2) :
      TauCeti.W1p volume (⊤ : Opens (ℝE n)) 2) : ℝE n → ℝE n) =ᵐ[volume]
      (Ω : Set (ℝE n)).indicator (TauCeti.W1p.gradient (d.u k : TauCeti.W1p volume Ω 2) :
        ℝE n → ℝE n) := by
  have hg := TauCeti.W1p0.gradient_extendByZeroL (le_top : Ω ≤ ⊤) (d.u k)
  have hc := TauCeti.coeFn_extendByZeroLpₗᵢ ℝ (μ := volume)
    Ω.isOpen.measurableSet.nullMeasurableSet (le_top : Ω ≤ ⊤)
    (TauCeti.W1p.gradient (d.u k : TauCeti.W1p volume Ω 2))
  simp only [Opens.coe_top, Measure.restrict_univ] at hc
  filter_upwards [hc] with x hx
  rw [hg, hx]

private lemma energy_extendByZeroL_eigen {n : ℕ} {Ω : Opens (ℝE n)} {R : ℝ}
    (hR : ∀ x ∈ (Ω : Set (ℝE n)), x 0 ≤ R) (d : DirichletEigenData Ω (hyperbolicCoeff n))
    (k : ℕ) :
    (∫ x, ((TauCeti.W1p.gradient ((TauCeti.W1p0.extendByZeroL (le_top : Ω ≤ ⊤) (d.u k) :
        TauCeti.W1p0 volume (⊤ : Opens (ℝE n)) 2) :
        TauCeti.W1p volume (⊤ : Opens (ℝE n)) 2) x 0) ^ 2 +
      (TauCeti.W1p.gradient (0 : TauCeti.W1p volume (⊤ : Opens (ℝE n)) 2) x 0) ^ 2)) +
    ∑ j : Fin n, ∫ x, Real.exp (2 * x 0) *
      ((TauCeti.W1p.gradient ((TauCeti.W1p0.extendByZeroL (le_top : Ω ≤ ⊤) (d.u k) :
          TauCeti.W1p0 volume (⊤ : Opens (ℝE n)) 2) :
          TauCeti.W1p volume (⊤ : Opens (ℝE n)) 2) x j.succ) ^ 2 +
        (TauCeti.W1p.gradient (0 : TauCeti.W1p volume (⊤ : Opens (ℝE n)) 2) x j.succ) ^ 2) =
      d.kappa k := by
  let u_ext : TauCeti.W1p volume (⊤ : Opens (ℝE n)) 2 :=
    (TauCeti.W1p0.extendByZeroL (le_top : Ω ≤ ⊤) (d.u k) :
      TauCeti.W1p0 volume (⊤ : Opens (ℝE n)) 2)
  change (∫ x, ((TauCeti.W1p.gradient u_ext x 0) ^ 2 +
      (TauCeti.W1p.gradient (0 : TauCeti.W1p volume (⊤ : Opens (ℝE n)) 2) x 0) ^ 2)) +
    ∑ j : Fin n, ∫ x, Real.exp (2 * x 0) *
      ((TauCeti.W1p.gradient u_ext x j.succ) ^ 2 +
        (TauCeti.W1p.gradient (0 : TauCeti.W1p volume (⊤ : Opens (ℝE n)) 2) x j.succ) ^ 2) =
    d.kappa k
  have hgrad_ext := gradient_extendByZeroL_eigen_ae d k
  have hgrad_zero : (TauCeti.W1p.gradient (0 : TauCeti.W1p volume (⊤ : Opens (ℝE n)) 2) :
      ℝE n → ℝE n) =ᵐ[volume] 0 := by
    rw [TauCeti.W1p.gradient_zero]
    simpa only [Opens.coe_top, Measure.restrict_univ] using
      Lp.coeFn_zero (ℝE n) 2 (volume.restrict ((⊤ : Opens (ℝE n)) : Set (ℝE n)))
  have hgrad_memLp : MemLp (TauCeti.W1p.gradient u_ext : ℝE n → ℝE n) 2 volume := by
    simpa only [Opens.coe_top, Measure.restrict_univ] using
      Lp.memLp (TauCeti.W1p.gradient u_ext)
  have hint_g0 : Integrable (fun x ↦ (TauCeti.W1p.gradient u_ext x 0) ^ 2) volume :=
    (hgrad_memLp.of_le ((EuclideanSpace.proj 0).continuous.comp_aestronglyMeasurable
      hgrad_memLp.aestronglyMeasurable)
      (.of_forall fun x ↦ PiLp.norm_apply_le (TauCeti.W1p.gradient u_ext x) 0)).integrable_sq
  have hint_gj (j : Fin n) :
      Integrable (fun x ↦ Real.exp (2 * x 0) * (TauCeti.W1p.gradient u_ext x j.succ) ^ 2)
        volume := by
    have hgj : Integrable (fun x ↦ (TauCeti.W1p.gradient u_ext x j.succ) ^ 2) volume :=
      (hgrad_memLp.of_le ((EuclideanSpace.proj j.succ).continuous.comp_aestronglyMeasurable
        hgrad_memLp.aestronglyMeasurable)
        (.of_forall fun x ↦ PiLp.norm_apply_le (TauCeti.W1p.gradient u_ext x) j.succ)).integrable_sq
    refine (hgj.const_mul (Real.exp (2 * R))).mono'
      (((by fun_prop : Continuous fun x : ℝE n ↦ Real.exp (2 * x 0)).aestronglyMeasurable).mul
        (((EuclideanSpace.proj j.succ).continuous.comp_aestronglyMeasurable
          hgrad_memLp.aestronglyMeasurable).pow 2)) ?_
    filter_upwards [hgrad_ext] with x hx
    rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_nonneg _) (sq_nonneg _))]
    by_cases hxΩ : x ∈ (Ω : Set (ℝE n))
    · exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith [hR x hxΩ]))
        (sq_nonneg _)
    · change Real.exp (2 * x 0) * (TauCeti.W1p.gradient u_ext x j.succ) ^ 2 ≤ _
      rw [hx, Set.indicator_of_notMem hxΩ, PiLp.zero_apply]
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero]
      positivity
  have hI_0 : (∫ x, ((TauCeti.W1p.gradient u_ext x 0) ^ 2 +
      (TauCeti.W1p.gradient (0 : TauCeti.W1p volume (⊤ : Opens (ℝE n)) 2) x 0) ^ 2)) =
      ∫ x, (TauCeti.W1p.gradient u_ext x 0) ^ 2 :=
    integral_congr_ae (hgrad_zero.mono fun x hx ↦ by
      dsimp only; rw [hx, Pi.zero_apply, PiLp.zero_apply]; ring)
  have hI_j (j : Fin n) : (∫ x, Real.exp (2 * x 0) *
      ((TauCeti.W1p.gradient u_ext x j.succ) ^ 2 +
        (TauCeti.W1p.gradient (0 : TauCeti.W1p volume (⊤ : Opens (ℝE n)) 2) x j.succ) ^ 2)) =
      ∫ x, Real.exp (2 * x 0) * (TauCeti.W1p.gradient u_ext x j.succ) ^ 2 :=
    integral_congr_ae (hgrad_zero.mono fun x hx ↦ by
      dsimp only; rw [hx, Pi.zero_apply, PiLp.zero_apply]; ring)
  rw [hI_0]
  simp_rw [hI_j]
  rw [← integral_finsetSum _ fun j _ ↦ hint_gj j,
    ← integral_add hint_g0 (integrable_finsetSum _ fun j _ ↦ hint_gj j)]
  have hae_ind : (fun x ↦ (TauCeti.W1p.gradient u_ext x 0) ^ 2 +
      ∑ j : Fin n, Real.exp (2 * x 0) * (TauCeti.W1p.gradient u_ext x j.succ) ^ 2) =ᵐ[volume]
      (Ω : Set (ℝE n)).indicator fun x ↦
        TauCeti.PDE.matrixBilinearForm (hyperbolicCoeff n x)
          (TauCeti.W1p.gradient (d.u k : TauCeti.W1p volume Ω 2) x)
          (TauCeti.W1p.gradient (d.u k : TauCeti.W1p volume Ω 2) x) := by
    filter_upwards [hgrad_ext] with x hx
    change (TauCeti.W1p.gradient u_ext x 0) ^ 2 +
        ∑ j : Fin n, Real.exp (2 * x 0) * (TauCeti.W1p.gradient u_ext x j.succ) ^ 2 = _
    by_cases hxΩ : x ∈ (Ω : Set (ℝE n))
    · have hgx : (TauCeti.W1p.gradient u_ext : ℝE n → ℝE n) x =
          (TauCeti.W1p.gradient (d.u k : TauCeti.W1p volume Ω 2) : ℝE n → ℝE n) x := by
        rw [hx, Set.indicator_of_mem hxΩ]
      rw [Set.indicator_of_mem hxΩ]
      rw [matrixBilinearForm_hyperbolicCoeff_self x
        (TauCeti.W1p.gradient (d.u k : TauCeti.W1p volume Ω 2) x)]
      simp only [hgx]
    · have hgx : (TauCeti.W1p.gradient u_ext : ℝE n → ℝE n) x = 0 := by
        rw [hx, Set.indicator_of_notMem hxΩ]
      rw [Set.indicator_of_notMem hxΩ]
      simp [hgx]
  rw [integral_congr_ae hae_ind, integral_indicator Ω.isOpen.measurableSet,
    ← TauCeti.PDE.energyFormH1_zero_zero_eq_setIntegral, d.energyFormH1_u_u k]

private lemma integral_exp_eigenZeroExtend_le {n : ℕ} {Ω : Opens (ℝE n)} {R : ℝ}
    (hR : ∀ x ∈ (Ω : Set (ℝE n)), x 0 ≤ R) (d : DirichletEigenData Ω (hyperbolicCoeff n))
    (k : ℕ) :
    ∫ x, Real.exp (2 * x 0) * ‖(eigenZeroExtend d k : ℝE n → ℂ) x‖ ^ 2 ≤ Real.exp (2 * R) := by
  let ψ := eigenZeroExtend d k
  have hint_exp_psi :
      Integrable (fun x ↦ Real.exp (2 * x 0) * ‖(ψ : ℝE n → ℂ) x‖ ^ 2) volume := by
    refine (((Lp.memLp ψ).integrable_norm_pow two_ne_zero).const_mul (Real.exp (2 * R))).mono'
      (((by fun_prop : Continuous fun x : ℝE n ↦ Real.exp (2 * x 0)).aestronglyMeasurable).mul
        (((Lp.aestronglyMeasurable ψ).norm).pow 2)) ?_
    filter_upwards [coeFn_eigenZeroExtend d k] with x hψ
    rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_nonneg _) (sq_nonneg _))]
    by_cases hxΩ : x ∈ (Ω : Set (ℝE n))
    · exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith [hR x hxΩ]))
        (sq_nonneg _)
    · rw [hψ, Set.indicator_of_notMem hxΩ, Complex.ofReal_zero, norm_zero, sq, mul_zero, mul_zero,
        mul_zero]
  have hnorm_eq : ∫ x, ‖(ψ : ℝE n → ℂ) x‖ ^ 2 = 1 := by
    rw [← l2_norm_sq_eq_integral_general, norm_eigenZeroExtend d k, one_pow]
  calc ∫ x, Real.exp (2 * x 0) * ‖(ψ : ℝE n → ℂ) x‖ ^ 2
      ≤ ∫ x, Real.exp (2 * R) * ‖(ψ : ℝE n → ℂ) x‖ ^ 2 := by
        refine integral_mono_ae hint_exp_psi
          (((Lp.memLp ψ).integrable_norm_pow two_ne_zero).const_mul _) ?_
        filter_upwards [coeFn_eigenZeroExtend d k] with x hψ
        by_cases hxΩ : x ∈ (Ω : Set (ℝE n))
        · exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith [hR x hxΩ]))
            (sq_nonneg _)
        · rw [hψ, Set.indicator_of_notMem hxΩ, Complex.ofReal_zero, norm_zero, sq, mul_zero,
            mul_zero, mul_zero]
    _ = Real.exp (2 * R) * ∫ x, ‖(ψ : ℝE n → ℂ) x‖ ^ 2 := integral_const_mul _ _
    _ = Real.exp (2 * R) := by rw [hnorm_eq, mul_one]

private lemma integrable_and_integral_weighted_energy_eigen {n : ℕ} {Ω : Opens (ℝE n)}
    (hΩ_bdd : IsBounded (Ω : Set (ℝE n))) (gε : CoherentWindow (n + 1)) {R : ℝ}
    (hR : ∀ x ∈ (Ω : Set (ℝE n)), x 0 ≤ R) (d : DirichletEigenData Ω (hyperbolicCoeff n))
    (k : ℕ) :
    Integrable (fun p : ℝE n × ℝE n ↦
      ((p.1 0) ^ 2 + (windowMomentC3 gε)⁻¹ * Real.exp (2 * p.2 0) * normSqTilde p.1) *
        cohSq gε p (eigenZeroExtend d k)) (liouvilleMeasure (n + 1)) ∧
    ∫ p : ℝE n × ℝE n, ((p.1 0) ^ 2 + (windowMomentC3 gε)⁻¹ * Real.exp (2 * p.2 0) *
        normSqTilde p.1) * cohSq gε p (eigenZeroExtend d k) ∂liouvilleMeasure (n + 1) ≤
      d.kappa k + windowMomentC1 gε +
        (windowMomentC3 gε)⁻¹ * windowMomentC2 gε * Real.exp (2 * R) := by
  have hc₃_pos : 0 < windowMomentC3 gε := windowMomentC3_pos gε
  let ψ : Lp ℂ 2 (volume : Measure (ℝE n)) := eigenZeroExtend d k
  let u_ext : TauCeti.W1p volume (⊤ : Opens (ℝE n)) 2 :=
    (TauCeti.W1p0.extendByZeroL (le_top : Ω ≤ ⊤) (d.u k) :
      TauCeti.W1p0 volume (⊤ : Opens (ℝE n)) 2)
  have hψ_re : (lpRe (volume : Measure (ℝE n)) ψ : ℝE n → ℝ) =ᵐ[volume]
      TauCeti.W1p.value u_ext := by
    filter_upwards [coeFn_lpRe volume ψ, coeFn_eigenZeroExtend d k,
      value_extendByZeroL_eigen_ae d k] with x hre hψ hv
    rw [hre, hψ, Complex.ofReal_re, hv]
  have hψ_im : (lpIm (volume : Measure (ℝE n)) ψ : ℝE n → ℝ) =ᵐ[volume]
      TauCeti.W1p.value (0 : TauCeti.W1p volume (⊤ : Opens (ℝE n)) 2) := by
    have hz : (TauCeti.W1p.value (0 : TauCeti.W1p volume (⊤ : Opens (ℝE n)) 2) :
        ℝE n → ℝ) =ᵐ[volume] 0 := by
      rw [TauCeti.W1p.value_zero]
      simpa only [Opens.coe_top, Measure.restrict_univ] using
        Lp.coeFn_zero ℝ 2 (volume.restrict ((⊤ : Opens (ℝE n)) : Set (ℝE n)))
    filter_upwards [coeFn_lpIm volume ψ, coeFn_eigenZeroExtend d k, hz] with x him hψ h0
    rw [him, hψ, Complex.ofReal_im, h0, Pi.zero_apply]
  let K : Set (ℝE n) := closure (Ω : Set (ℝE n))
  have hK : IsCompact K := hΩ_bdd.isCompact_closure
  have hψ_supp : ∀ᵐ x ∂volume, x ∉ K → (ψ : ℝE n → ℂ) x = 0 := by
    filter_upwards [coeFn_eigenZeroExtend d k] with x hψ hxK
    rw [hψ, Set.indicator_of_notMem (fun hxΩ ↦ hxK (subset_closure hxΩ)), Complex.ofReal_zero]
  have hf₁ := integrable_xi0_sq_norm_coherentTransform gε hψ_re hψ_im
  have hI₁ := integral_xi0_sq_norm_coherentTransform gε hψ_re hψ_im
  have hf₂ := integrable_exp_xiTilde_sq_norm_coherentTransform gε hψ_re hψ_im hK hψ_supp
  have hI₂ := integral_exp_xiTilde_sq_norm_coherentTransform gε hψ_re hψ_im hK hψ_supp
  have hf_eq : (fun p : ℝE n × ℝE n ↦
      ((p.1 0) ^ 2 + (windowMomentC3 gε)⁻¹ * Real.exp (2 * p.2 0) * normSqTilde p.1) *
        cohSq gε p ψ) = fun p ↦ (p.1 0) ^ 2 * ‖⟪coherentState gε p.1 p.2, ψ⟫_ℂ‖ ^ 2 +
      (windowMomentC3 gε)⁻¹ * (Real.exp (2 * p.2 0) * (∑ j : Fin n, (p.1 j.succ) ^ 2) *
        ‖⟪coherentState gε p.1 p.2, ψ⟫_ℂ‖ ^ 2) := funext fun _ ↦ by
    dsimp only [cohSq, normSqTilde]; ring
  refine ⟨hf_eq ▸ (hf₁.add (hf₂.const_mul _)), ?_⟩
  rw [integral_congr_ae (.of_forall (congrFun hf_eq)), integral_add hf₁ (hf₂.const_mul _),
    integral_const_mul, hI₁, hI₂, norm_eigenZeroExtend d k, one_pow, mul_one, mul_add,
    ← mul_assoc (windowMomentC3 gε)⁻¹ (windowMomentC3 gε), inv_mul_cancel₀ hc₃_pos.ne', one_mul]
  have henergy := energy_extendByZeroL_eigen hR d k
  have hexp := integral_exp_eigenZeroExtend_le hR d k
  have hc₂₃ : 0 ≤ (windowMomentC3 gε)⁻¹ * windowMomentC2 gε :=
    mul_nonneg (inv_nonneg.mpr hc₃_pos.le) (windowMomentC2_nonneg gε)
  have hmul := mul_le_mul_of_nonneg_left hexp hc₂₃
  change ((∫ x, ((TauCeti.W1p.gradient u_ext x 0) ^ 2 +
      (TauCeti.W1p.gradient (0 : TauCeti.W1p volume (⊤ : Opens (ℝE n)) 2) x 0) ^ 2)) +
      windowMomentC1 gε) + ((windowMomentC3 gε)⁻¹ * (windowMomentC2 gε *
      ∫ x, Real.exp (2 * x 0) * ‖(ψ : ℝE n → ℂ) x‖ ^ 2) +
      ∑ j : Fin n, ∫ x, Real.exp (2 * x 0) * ((TauCeti.W1p.gradient u_ext x j.succ) ^ 2 +
      (TauCeti.W1p.gradient (0 : TauCeti.W1p volume (⊤ : Opens (ℝE n)) 2) x j.succ) ^ 2)) ≤ _
  linarith [henergy, hmul]

private noncomputable def windowOverlapWeight {n : ℕ} (Ω : Set (ℝE n))
    (g : CoherentWindow (n + 1)) {ε : ℝ} (hε : 0 < ε) (y : ℝE n) : ℝ :=
  ∫ x in Ω, ((g.dilate hε) (x - y)) ^ 2

private lemma windowOverlapWeight_nonneg {n : ℕ} (Ω : Set (ℝE n)) (g : CoherentWindow (n + 1))
    {ε : ℝ} (hε : 0 < ε) (y : ℝE n) : 0 ≤ windowOverlapWeight Ω g hε y :=
  integral_nonneg fun _ ↦ sq_nonneg _

private lemma windowOverlapWeight_le_one {n : ℕ} (Ω : Set (ℝE n)) (hΩ_meas : MeasurableSet Ω)
    (g : CoherentWindow (n + 1)) {ε : ℝ} (hε : 0 < ε) (y : ℝE n) :
    windowOverlapWeight Ω g hε y ≤ 1 := by
  let gε := g.dilate hε; have hint := gε.integrable_sq.comp_sub_right y
  calc windowOverlapWeight Ω g hε y
      = ∫ x, Ω.indicator (fun x ↦ gε (x - y) ^ 2) x := (integral_indicator hΩ_meas).symm
    _ ≤ ∫ x, gε (x - y) ^ 2 := integral_mono (hint.indicator hΩ_meas) hint fun x ↦ by
        by_cases hx : x ∈ Ω <;> simp [hx, sq_nonneg]
    _ = 1 := by rw [integral_sub_right_eq_self (fun z ↦ gε z ^ 2) y, gε.l2_norm_sq]

private lemma windowOverlapWeight_eq_zero_of_notMem_thickening {n : ℕ} {Ω : Set (ℝE n)}
    {g : CoherentWindow (n + 1)} (hg : g.IsUnitBallSupported) {ε : ℝ} (hε : 0 < ε) {y : ℝE n}
    (hy : y ∉ Metric.thickening ε Ω) : windowOverlapWeight Ω g hε y = 0 := by
  refine setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ ?_
  have hnot : x - y ∉ Metric.ball (0 : ℝE n) ε := fun hmem ↦ hy (Metric.mem_thickening_iff.mpr
    ⟨x, hx, by rwa [Metric.mem_ball, dist_zero_right, ← dist_eq_norm, dist_comm] at hmem⟩)
  simp [image_eq_zero_of_notMem_tsupport fun h ↦ hnot (g.tsupport_dilate_subset_ball hg hε h)]

private lemma continuous_windowOverlapWeight {n : ℕ} {Ω : Set (ℝE n)} (hΩ_bdd : IsBounded Ω)
    (g : CoherentWindow (n + 1)) {ε : ℝ} (hε : 0 < ε) :
    Continuous (windowOverlapWeight Ω g hε) := by
  let gε := g.dilate hε
  obtain ⟨M, hM⟩ := gε.compactSupport.exists_bound_of_continuous gε.continuous
  have _ : IsFiniteMeasure (volume.restrict Ω) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hΩ_bdd.measure_lt_top⟩
  refine continuous_of_dominated (bound := fun _ ↦ M ^ 2)
    (fun y ↦ (by fun_prop : Continuous fun x ↦ gε (x - y) ^ 2).aestronglyMeasurable)
    (fun y ↦ .of_forall fun x ↦ by
      rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (by simpa [Real.norm_eq_abs] using hM (x - y)) 2)
    (integrable_const (M ^ 2))
    (.of_forall fun x ↦ (gε.continuous.comp (continuous_const.sub continuous_id)).pow 2)

private lemma sum_norm_inner_coherentState_eigenZeroExtend_le {n : ℕ} {Ω : Opens (ℝE n)}
    (g : CoherentWindow (n + 1)) {ε : ℝ} (hε : 0 < ε)
    (d : DirichletEigenData Ω (hyperbolicCoeff n)) (s : Finset ℕ) (ξ y : ℝE n) :
    ∑ k ∈ s, ‖⟪coherentState (g.dilate hε) ξ y, eigenZeroExtend d k⟫_ℂ‖ ^ 2 ≤
      windowOverlapWeight (Ω : Set (ℝE n)) g hε y := by
  let gε := g.dilate hε; let Ωset : Set (ℝE n) := Ω
  let csΩ : Lp ℂ 2 (volume.restrict Ωset) :=
    ((memLp_coherentStateFun gε ξ y).restrict Ωset).toLp (coherentStateFun gε ξ y)
  have hcsΩ_norm : ‖csΩ‖ ^ 2 = windowOverlapWeight Ωset g hε y := by
    rw [l2_norm_sq_eq_integral_general]
    exact integral_congr_ae (((memLp_coherentStateFun gε ξ y).restrict Ωset).coeFn_toLp.mono
      fun x hx ↦ by dsimp only; rw [hx, norm_coherentStateFun, sq_abs])
  have hinner_eq (k : ℕ) : ⟪coherentState gε ξ y, eigenZeroExtend d k⟫_ℂ = ⟪csΩ, d.basisℂ k⟫_ℂ := by
    rw [L2.inner_def, L2.inner_def]
    have hae_vol : (fun x ↦ ⟪(coherentState gε ξ y : ℝE n → ℂ) x,
        (eigenZeroExtend d k : ℝE n → ℂ) x⟫_ℂ) =ᵐ[volume]
        Ωset.indicator fun x ↦ ⟪coherentStateFun gε ξ y x, ((d.basis k : ℝE n → ℝ) x : ℂ)⟫_ℂ := by
      filter_upwards [coeFn_coherentState gε ξ y, coeFn_eigenZeroExtend d k] with x hx1 hx2
      rw [hx1, hx2]; by_cases hx : x ∈ Ωset <;> simp [Ωset, hx]
    have hae_res : (fun x ↦ ⟪(csΩ : ℝE n → ℂ) x, (d.basisℂ k : ℝE n → ℂ) x⟫_ℂ) =ᵐ[
        volume.restrict Ωset] fun x ↦
        ⟪coherentStateFun gε ξ y x, ((d.basis k : ℝE n → ℝ) x : ℂ)⟫_ℂ := by
      filter_upwards [((memLp_coherentStateFun gε ξ y).restrict Ωset).coeFn_toLp,
        d.basisℂ_apply k ▸ coeFn_lpOfReal (volume.restrict Ωset) (d.basis k)] with x hx1 hx2
      rw [hx1, hx2]
    rw [integral_congr_ae hae_vol, integral_indicator Ω.isOpen.measurableSet,
      integral_congr_ae hae_res]
  have hlp : HasSum (fun k : ℕ ↦ ‖(d.basisℂ.repr csΩ : ℕ → ℂ) k‖ ^ 2)
      (‖d.basisℂ.repr csΩ‖ ^ 2) := by
    simpa using lp.hasSum_norm (p := 2) (by norm_num) (d.basisℂ.repr csΩ)
  rw [d.basisℂ.repr.norm_map csΩ, hcsΩ_norm] at hlp
  have hhas := hlp.congr_fun fun k ↦ by
    rw [d.basisℂ.repr_apply_apply, norm_inner_symm, ← hinner_eq k]
  exact (hhas.summable.sum_le_tsum s (fun _ _ ↦ sq_nonneg _)).trans_eq hhas.tsum_eq

private lemma integrable_sym_mul_windowOverlapWeight {n : ℕ} {Ω : Opens (ℝE n)}
    (hΩ_bdd : IsBounded (Ω : Set (ℝE n))) {g : CoherentWindow (n + 1)} (hg : g.IsUnitBallSupported)
    {ε a c b : ℝ} (hε : 0 < ε) (hc : 0 < c) :
    Integrable (fun p : ℝE n × ℝE n ↦
      max (a - (p.1 0) ^ 2 - c * Real.exp (2 * p.2 0) * normSqTilde p.1 + b) 0 *
        windowOverlapWeight (Ω : Set (ℝE n)) g hε p.2) (liouvilleMeasure (n + 1)) := by
  let S := Metric.thickening ε (Ω : Set (ℝE n))
  refine (integrable_indicator_max_hyperbolicSymbol (S := S) hΩ_bdd.thickening
    Metric.isOpen_thickening.measurableSet (a := a) (b := b) hc).mono'
    ((by dsimp only [normSqTilde]; fun_prop : Continuous fun p : ℝE n × ℝE n ↦
      max (a - (p.1 0) ^ 2 - c * Real.exp (2 * p.2 0) * normSqTilde p.1 + b) 0).mul
    ((continuous_windowOverlapWeight hΩ_bdd g hε).comp continuous_snd)).aestronglyMeasurable
    (.of_forall fun p ↦ ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (le_max_right _ _) (windowOverlapWeight_nonneg _ _ _ _))]
  by_cases hp : p ∈ Set.univ ×ˢ S
  · rw [indicator_of_mem hp]
    exact mul_le_of_le_one_right (le_max_right _ _)
      (windowOverlapWeight_le_one Ω Ω.isOpen.measurableSet g hε p.2)
  · rw [indicator_of_notMem hp,
      windowOverlapWeight_eq_zero_of_notMem_thickening hg hε fun hy ↦ hp ⟨Set.mem_univ _, hy⟩,
      mul_zero]

private lemma rieszSum_hyperbolic_le_weighted {n : ℕ} {Ω : Opens (ℝE n)}
    (hΩ_bdd : IsBounded (Ω : Set (ℝE n))) {g : CoherentWindow (n + 1)} (hg : g.IsUnitBallSupported)
    {ε lam R : ℝ} (hε : 0 < ε) (hR : ∀ x ∈ (Ω : Set (ℝE n)), x 0 ≤ R)
    (d : DirichletEigenData Ω (hyperbolicCoeff n)) :
    rieszSum d.kappa lam ≤
      ∫ p : ℝE n × ℝE n,
        max (lam - (p.1 0) ^ 2 -
          (windowMomentC3 (g.dilate hε))⁻¹ * Real.exp (2 * p.2 0) * normSqTilde p.1 +
          (windowMomentC1 (g.dilate hε) +
          (windowMomentC3 (g.dilate hε))⁻¹ * windowMomentC2 (g.dilate hε) * Real.exp (2 * R))) 0 *
        windowOverlapWeight (Ω : Set (ℝE n)) g hε p.2 ∂liouvilleMeasure (n + 1) := by
  let gε := g.dilate hε; have hc₃_pos : 0 < windowMomentC3 gε := windowMomentC3_pos gε
  let μL := liouvilleMeasure (n + 1)
  let M_R : ℝ := windowMomentC1 gε + (windowMomentC3 gε)⁻¹ * windowMomentC2 gε * Real.exp (2 * R)
  let E : ℝE n × ℝE n → ℝ := fun p ↦
    (p.1 0) ^ 2 + (windowMomentC3 gε)⁻¹ * Real.exp (2 * p.2 0) * normSqTilde p.1
  let symPos : ℝE n × ℝE n → ℝ := fun p ↦ max (lam - E p + M_R) 0
  let S := Metric.thickening ε (Ω : Set (ℝE n)); let wε := windowOverlapWeight (Ω : Set (ℝE n)) g hε
  have hdom_ind : Integrable ((Set.univ ×ˢ S).indicator symPos) μL :=
    (integrable_indicator_max_hyperbolicSymbol (S := S) hΩ_bdd.thickening
      Metric.isOpen_thickening.measurableSet (a := lam) (b := M_R) (inv_pos.mpr hc₃_pos)).congr
      (.of_forall fun p ↦ by
        by_cases hp : p ∈ Set.univ ×ˢ S
        · rw [indicator_of_mem hp, indicator_of_mem hp]
          dsimp only [hypM, symPos, E, M_R, normSqTilde]
          exact congrArg (max · 0) (by ring)
        · rw [indicator_of_notMem hp, indicator_of_notMem hp])
  let w (k : ℕ) (p : ℝE n × ℝE n) : ℝ := cohSq gε p (eigenZeroExtend d k)
  have hover := isOverfilling_coherentState gε
  have hw_int (k) := hover.integrable_norm_inner_sq (eigenZeroExtend d k)
  have hw_one (k) : ∫ p, w k p ∂μL = 1 := by
    have h1 := (hover.norm_sq_eq_integral (eigenZeroExtend d k)).symm
    rwa [norm_eigenZeroExtend d k, one_pow] at h1
  have hE_eig := fun k ↦ integrable_and_integral_weighted_energy_eigen hΩ_bdd gε hR d k
  have hsum_w_le (s : Finset ℕ) p : ∑ k ∈ s, w k p ≤ wε p.2 :=
    sum_norm_inner_coherentState_eigenZeroExtend_le g hε d s p.1 p.2
  have hint_pos_k (k) : Integrable (fun p ↦ symPos p * w k p) μL := by
    refine hdom_ind.mono' ((by dsimp only [symPos, E, normSqTilde]; fun_prop :
      Continuous symPos).mul ((continuous_norm.comp
      ((continuous_coherentState gε).inner continuous_const)).pow 2)).aestronglyMeasurable
      (.of_forall fun p ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (le_max_right _ _) (sq_nonneg _))]
    by_cases hp : p ∈ Set.univ ×ˢ S
    · rw [indicator_of_mem hp]
      exact mul_le_of_le_one_right (le_max_right _ _) ((by simpa using hsum_w_le {k} p :
        w k p ≤ wε p.2).trans (windowOverlapWeight_le_one Ω Ω.isOpen.measurableSet g hε p.2))
    · have hwk0 : w k p = 0 := le_antisymm
        ((by simpa using hsum_w_le {k} p : w k p ≤ wε p.2).trans_eq
          (windowOverlapWeight_eq_zero_of_notMem_thickening hg hε fun hy ↦ hp ⟨Set.mem_univ _, hy⟩))
        (sq_nonneg _)
      dsimp only [w, cohSq] at hwk0; rw [indicator_of_notMem hp, hwk0, mul_zero]
  have hint_wε : Integrable (fun p ↦ symPos p * wε p.2) μL :=
    (integrable_sym_mul_windowOverlapWeight hΩ_bdd hg hε (inv_pos.mpr hc₃_pos)
      (a := lam) (b := M_R)).congr (.of_forall fun p ↦ congrArg (· * wε p.2)
        (congrArg (max · 0) (by dsimp only [symPos, E]; ring)))
  have hsingle_k (k : ℕ) : lam - d.kappa k ≤ ∫ p, symPos p * w k p ∂μL := by
    have hsplit : (fun p ↦ (lam - E p + M_R) * w k p) =
        fun p ↦ (lam + M_R) * w k p - E p * w k p := funext fun _ ↦ by ring
    have hint_diff : Integrable (fun p ↦ (lam - E p + M_R) * w k p) μL :=
      hsplit ▸ ((hw_int k).const_mul (lam + M_R)).sub (hE_eig k).1
    calc lam - d.kappa k ≤ (lam + M_R) * 1 - ∫ p, E p * w k p ∂μL := by linarith [(hE_eig k).2]
      _ = ∫ p, (lam - E p + M_R) * w k p ∂μL := by
          rw [← hw_one k, ← integral_const_mul,
            ← integral_sub ((hw_int k).const_mul _) (hE_eig k).1, ← hsplit]
      _ ≤ ∫ p, symPos p * w k p ∂μL := integral_mono hint_diff (hint_pos_k k)
          fun _ ↦ mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)
  let s := (finite_setOf_lt_of_tendsto d.kappa_tendsto lam).toFinset
  rw [rieszSum_eq_sum_finset_of_tendsto d.kappa_tendsto lam]
  calc ∑ k ∈ s, (lam - d.kappa k)
      ≤ ∑ k ∈ s, ∫ p, symPos p * w k p ∂μL := Finset.sum_le_sum fun k _ ↦ hsingle_k k
    _ = ∫ p, ∑ k ∈ s, symPos p * w k p ∂μL := (integral_finsetSum s fun k _ ↦ hint_pos_k k).symm
    _ ≤ ∫ p, symPos p * wε p.2 ∂μL :=
        integral_mono (integrable_finsetSum s fun k _ ↦ hint_pos_k k) hint_wε fun p ↦ by
          dsimp only
          rw [← Finset.mul_sum]
          exact mul_le_mul_of_nonneg_left (hsum_w_le s p) (le_max_right _ _)
    _ = _ := integral_congr_ae (.of_forall fun p ↦ by dsimp only [symPos, E, M_R]; congr 2; ring)

/-- Thickening Riesz-mean upper bound for the hyperbolic operator
`H = -∂_{x₁}² - e^{2x₁} Δ_{\tilde{x}}` on a bounded open set `Ω ⊆ ℝⁿ⁺¹`. -/
theorem rieszSum_hyperbolic_le_thickening {n : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin (n + 1)))}
    (hΩ_bdd : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))))
    {g : CoherentWindow (n + 1)} (hg : g.IsUnitBallSupported)
    {ε lam R : ℝ} (hε : 0 < ε)
    (hR : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))), x 0 ≤ R)
    (d : DirichletEigenData Ω (hyperbolicCoeff n)) :
    rieszSum d.kappa lam ≤
      ∫ p : EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1))
        in Set.univ ×ˢ Metric.thickening ε (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))),
        max (lam - (p.1 0) ^ 2 -
          (windowMomentC3 (g.dilate hε))⁻¹ * Real.exp (2 * p.2 0) *
            (∑ j : Fin n, (p.1 j.succ) ^ 2) +
          windowMomentC1 (g.dilate hε) +
          (windowMomentC3 (g.dilate hε))⁻¹ * windowMomentC2 (g.dilate hε) * Real.exp (2 * R)) 0
        ∂liouvilleMeasure (n + 1) := by
  let gε := g.dilate hε; have hc₃_pos : 0 < windowMomentC3 gε := windowMomentC3_pos gε
  let S := Metric.thickening ε (Ω : Set (ℝE n))
  let b := windowMomentC1 gε + (windowMomentC3 gε)⁻¹ * windowMomentC2 gε * Real.exp (2 * R)
  refine (rieszSum_hyperbolic_le_weighted hΩ_bdd hg hε hR d).trans ?_
  rw [← integral_indicator (MeasurableSet.univ.prod Metric.isOpen_thickening.measurableSet)]
  refine integral_mono (integrable_sym_mul_windowOverlapWeight hΩ_bdd hg hε (inv_pos.mpr hc₃_pos)
      (a := lam) (b := b)) ((integrable_indicator_max_hyperbolicSymbol (S := S) hΩ_bdd.thickening
        Metric.isOpen_thickening.measurableSet (a := lam) (b := b) (inv_pos.mpr hc₃_pos)).congr
      (.of_forall fun p ↦ by
        by_cases hp : p ∈ Set.univ ×ˢ S
        · rw [indicator_of_mem hp, indicator_of_mem hp]
          dsimp only [hypM, b, gε, normSqTilde]
          exact congrArg (max · 0) (by ring)
        · rw [indicator_of_notMem hp, indicator_of_notMem hp])) fun p ↦ ?_
  by_cases hp : p ∈ Set.univ ×ˢ S
  · rw [indicator_of_mem hp]
    refine (mul_le_of_le_one_right (le_max_right _ _)
      (windowOverlapWeight_le_one Ω Ω.isOpen.measurableSet g hε p.2)).trans_eq ?_
    congr 1; dsimp [b, normSqTilde]; ring
  · rw [indicator_of_notMem hp, windowOverlapWeight_eq_zero_of_notMem_thickening hg hε
      fun hy ↦ hp ⟨Set.mem_univ _, hy⟩, mul_zero]

private lemma integral_rescaled_max_mul_wε {n : ℕ} {Ω : Opens (ℝE n)}
    (hΩ_bdd : IsBounded (Ω : Set (ℝE n))) {g : CoherentWindow (n + 1)} (hg : g.IsUnitBallSupported)
    {ε c₃ lam M_R : ℝ} (hε : 0 < ε) (hc₃ : 0 < c₃) (hlam : 0 < lam) :
    (∫ p : ℝE n × ℝE n,
      max (lam - (p.1 0) ^ 2 - c₃⁻¹ * Real.exp (2 * p.2 0) * normSqTilde p.1 + M_R) 0 *
        windowOverlapWeight (Ω : Set (ℝE n)) g hε p.2 ∂liouvilleMeasure (n + 1)) =
      lam ^ (1 + ((n + 1 : ℕ) : ℝ) / 2) * ∫ p : ℝE n × ℝE n,
        max (1 - (p.1 0) ^ 2 - c₃⁻¹ * Real.exp (2 * p.2 0) * normSqTilde p.1 + lam⁻¹ * M_R) 0 *
          windowOverlapWeight (Ω : Set (ℝE n)) g hε p.2 ∂liouvilleMeasure (n + 1) := by
  have : SFinite (freqMeasure (n + 1)) := by rw [freqMeasure_def]; infer_instance
  let wε := windowOverlapWeight (Ω : Set (ℝE n)) g hε
  have hint_lam := liouvilleMeasure_eq_prod (n + 1) ▸
    integrable_sym_mul_windowOverlapWeight hΩ_bdd hg hε (inv_pos.mpr hc₃) (a := lam) (b := M_R)
  have hint_res := liouvilleMeasure_eq_prod (n + 1) ▸ integrable_sym_mul_windowOverlapWeight
    hΩ_bdd hg hε (inv_pos.mpr hc₃) (a := 1) (b := lam⁻¹ * M_R)
  rw [liouvilleMeasure_eq_prod, integral_prod_symm _ hint_lam, integral_prod_symm _ hint_res]
  have hslice (y : ℝE n) : (∫ ξ, max (lam - (ξ 0) ^ 2 - c₃⁻¹ * Real.exp (2 * y 0) *
      normSqTilde ξ + M_R) 0 * wε y ∂freqMeasure (n + 1)) = lam ^ (1 + ((n + 1 : ℕ) : ℝ) / 2) *
      ∫ η, max (1 - (η 0) ^ 2 - c₃⁻¹ * Real.exp (2 * y 0) * normSqTilde η + lam⁻¹ * M_R) 0 *
        wε y ∂freqMeasure (n + 1) := by
    rw [integral_mul_const, integral_mul_const, integral_freqMeasure_rescale hlam]
    have harg : (fun η : ℝE n ↦ max (lam - ((Real.sqrt lam • η) 0) ^ 2 -
        c₃⁻¹ * Real.exp (2 * y 0) * normSqTilde (Real.sqrt lam • η) + M_R) 0) = fun η ↦ lam *
        max (1 - (η 0) ^ 2 - c₃⁻¹ * Real.exp (2 * y 0) * normSqTilde η + lam⁻¹ * M_R) 0 := by
      ext η; dsimp only [normSqTilde]
      simp only [PiLp.smul_apply, smul_eq_mul, mul_pow, Real.sq_sqrt hlam.le, ← Finset.mul_sum]
      rw [mul_max_of_nonneg _ _ hlam.le, mul_zero]; congr 1; field_simp [hlam.ne']
    have hpow : lam ^ (((n + 1 : ℕ) : ℝ) / 2) * lam = lam ^ (1 + ((n + 1 : ℕ) : ℝ) / 2) := by
      conv_lhs => arg 2; rw [← Real.rpow_one lam]
      rw [← Real.rpow_add hlam]; congr 1; ring
    rw [harg, integral_const_mul, ← hpow]; ring
  rw [integral_congr_ae (.of_forall hslice), integral_const_mul]

private lemma limsup_rieszSum_hyperbolic_le_weighted_eps {n : ℕ} {Ω : Opens (ℝE n)}
    (hΩ_bdd : IsBounded (Ω : Set (ℝE n))) {g : CoherentWindow (n + 1)} (hg : g.IsUnitBallSupported)
    {ε R : ℝ} (hε : 0 < ε) (hR : ∀ x ∈ (Ω : Set (ℝE n)), x 0 ≤ R)
    (d : DirichletEigenData Ω (hyperbolicCoeff n)) :
    Filter.limsup (fun lam : ℝ ↦
        ((lam ^ (-1 - ((n + 1 : ℕ) : ℝ) / 2) * rieszSum d.kappa lam : ℝ) : EReal)) Filter.atTop ≤
      ((∫ p : ℝE n × ℝE n, max (1 - (p.1 0) ^ 2 -
          (windowMomentC3 (g.dilate hε))⁻¹ * Real.exp (2 * p.2 0) * normSqTilde p.1) 0 *
        windowOverlapWeight (Ω : Set (ℝE n)) g hε p.2 ∂liouvilleMeasure (n + 1) : ℝ) : EReal) := by
  let gε := g.dilate hε; let c₃ := windowMomentC3 gε
  have hc₃_pos : 0 < c₃ := windowMomentC3_pos gε
  let M_R : ℝ := windowMomentC1 gε + c₃⁻¹ * windowMomentC2 gε * Real.exp (2 * R)
  have hMR_nn : 0 ≤ M_R := by
    have := windowMomentC1_nonneg gε; have := windowMomentC2_nonneg gε; positivity
  let S := Metric.thickening ε (Ω : Set (ℝE n)); let wε := windowOverlapWeight (Ω : Set (ℝE n)) g hε
  let dom : ℝE n × ℝE n → ℝ := (Set.univ ×ˢ S).indicator fun p ↦
    max (1 - (p.1 0) ^ 2 - c₃⁻¹ * Real.exp (2 * p.2 0) * normSqTilde p.1 + M_R) 0
  have hI_lim : Tendsto (fun lam : ℝ ↦ ∫ p,
      max (1 - (p.1 0) ^ 2 - c₃⁻¹ * Real.exp (2 * p.2 0) * normSqTilde p.1 + lam⁻¹ * M_R) 0 *
        wε p.2 ∂liouvilleMeasure (n + 1)) atTop (nhds (∫ p, max (1 - (p.1 0) ^ 2 -
      c₃⁻¹ * Real.exp (2 * p.2 0) * normSqTilde p.1) 0 * wε p.2 ∂liouvilleMeasure (n + 1))) := by
    refine tendsto_integral_filter_of_dominated_convergence dom (.of_forall fun lam ↦
      ((by dsimp only [normSqTilde]; fun_prop : Continuous fun p : ℝE n × ℝE n ↦
        max (1 - (p.1 0) ^ 2 - c₃⁻¹ * Real.exp (2 * p.2 0) * normSqTilde p.1 + lam⁻¹ * M_R) 0
        ).mul ((continuous_windowOverlapWeight hΩ_bdd g hε).comp continuous_snd)
        ).aestronglyMeasurable) ?_
      (integrable_indicator_max_hyperbolicSymbol (S := S) hΩ_bdd.thickening
        Metric.isOpen_thickening.measurableSet (a := 1) (b := M_R) (inv_pos.mpr hc₃_pos))
      (.of_forall fun p ↦ ?_)
    · filter_upwards [eventually_ge_atTop (1 : ℝ)] with lam hlam
      refine .of_forall fun p ↦ ?_
      rw [Real.norm_of_nonneg (mul_nonneg (le_max_right _ _) (windowOverlapWeight_nonneg _ _ _ _))]
      by_cases hp : p ∈ Set.univ ×ˢ S
      · dsimp only [dom]; rw [indicator_of_mem hp]
        have hinv := mul_le_of_le_one_left hMR_nn (inv_le_one_of_one_le₀ hlam)
        exact le_trans (mul_le_of_le_one_right (le_max_right _ _)
          (windowOverlapWeight_le_one Ω Ω.isOpen.measurableSet g hε p.2))
          (max_le_max_right 0 (by linarith))
      · dsimp only [dom]
        rw [indicator_of_notMem hp,
          windowOverlapWeight_eq_zero_of_notMem_thickening hg hε fun hy ↦ hp ⟨Set.mem_univ _, hy⟩,
          mul_zero]
    · let L0 : ℝ := 1 - (p.1 0) ^ 2 - c₃⁻¹ * Real.exp (2 * p.2 0) * normSqTilde p.1
      have h0 : Tendsto (fun lam : ℝ ↦ L0 + lam⁻¹ * M_R) atTop (nhds L0) := by
        simpa [zero_mul, add_zero] using
          (tendsto_const_nhds (x := L0)).add (tendsto_inv_atTop_zero.mul_const M_R)
      exact ((continuous_id.max continuous_const).continuousAt.tendsto.comp h0).mul_const _
  have hev : ∀ᶠ lam : ℝ in atTop,
      ((lam ^ (-1 - ((n + 1 : ℕ) : ℝ) / 2) * rieszSum d.kappa lam : ℝ) : EReal) ≤
        ((∫ p, max (1 - (p.1 0) ^ 2 - c₃⁻¹ * Real.exp (2 * p.2 0) * normSqTilde p.1 +
          lam⁻¹ * M_R) 0 * wε p.2 ∂liouvilleMeasure (n + 1) : ℝ) : EReal) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with lam hlam
    rw [EReal.coe_le_coe_iff]
    have hup := (rieszSum_hyperbolic_le_weighted hΩ_bdd hg hε hR d (lam := lam)).trans_eq
      (integral_rescaled_max_mul_wε hΩ_bdd hg hε hc₃_pos hlam)
    exact (mul_le_mul_of_nonneg_left hup (Real.rpow_nonneg hlam.le _)).trans_eq (by
      rw [← mul_assoc, ← Real.rpow_add hlam, show -1 - ((n + 1 : ℕ) : ℝ) / 2 +
        (1 + ((n + 1 : ℕ) : ℝ) / 2) = 0 by ring, Real.rpow_zero, one_mul])
  exact (Filter.limsup_le_limsup hev).trans_eq (EReal.tendsto_coe.mpr hI_lim).limsup_eq

private lemma integrable_max_freqMeasure {n : ℕ} {c_lo : ℝ} (hc_lo : 0 < c_lo) :
    Integrable (fun ξ : ℝE n ↦ max (1 - (ξ 0) ^ 2 - c_lo * normSqTilde ξ) 0)
      (freqMeasure (n + 1)) := by
  let m : ℝ := min 1 c_lo; have hm_pos : 0 < m := lt_min zero_lt_one hc_lo
  let Rξ : ℝ := Real.sqrt (1 / m) + 1
  have hcont : Continuous fun ξ : ℝE n ↦ max (1 - (ξ 0) ^ 2 - c_lo * normSqTilde ξ) 0 := by
    dsimp only [normSqTilde]; fun_prop
  have hsupp : HasCompactSupport fun ξ : ℝE n ↦ max (1 - (ξ 0) ^ 2 - c_lo * normSqTilde ξ) 0 := by
    refine (isCompact_closedBall (0 : ℝE n) Rξ).of_isClosed_subset
      (isClosed_tsupport _) (Metric.isClosed_closedBall.closure_subset_iff.mpr fun ξ hξ ↦ ?_)
    by_contra hnot; rw [Metric.mem_closedBall, dist_zero_right, not_le] at hnot
    have hsq_gt : 1 / m < ‖ξ‖ ^ 2 := by
      rw [← Real.sq_sqrt (div_nonneg zero_le_one hm_pos.le)]
      exact pow_lt_pow_left₀ (by dsimp [Rξ] at hnot; linarith) (Real.sqrt_nonneg _) two_ne_zero
    have hm_gt : 1 < m * ‖ξ‖ ^ 2 := by rw [mul_comm]; exact (div_lt_iff₀ hm_pos).mp hsq_gt
    have hquad_lo : m * ‖ξ‖ ^ 2 ≤ (ξ 0) ^ 2 + c_lo * normSqTilde ξ := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_succ, mul_add]
      have h1 : m * (ξ 0) ^ 2 ≤ (ξ 0) ^ 2 := by
        simpa using mul_le_mul_of_nonneg_right (min_le_left 1 c_lo) (sq_nonneg (ξ 0))
      have h2 : m * ∑ j : Fin n, (ξ j.succ) ^ 2 ≤ c_lo * normSqTilde ξ :=
        mul_le_mul_of_nonneg_right (min_le_right 1 c_lo)
          (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      exact add_le_add h1 h2
    exact hξ (max_eq_right (by linarith))
  rw [freqMeasure_def]
  exact (hcont.integrable_of_hasCompactSupport hsupp).smul_measure ENNReal.ofReal_ne_top

private lemma max_freq_le_of_norm_le {n : ℕ} {c₃ c₀ B : ℝ} (hc₀ : 0 ≤ c₀) (hc_le : c₀ ≤ c₃)
    {y : ℝE n} (hy : ‖y‖ ≤ B) (ξ : ℝE n) :
    max (1 - (ξ 0) ^ 2 - c₃ * Real.exp (2 * y 0) * normSqTilde ξ) 0 ≤
      max (1 - (ξ 0) ^ 2 - (c₀ * Real.exp (-2 * B)) * normSqTilde ξ) 0 := by
  have hy0 : -B ≤ y 0 := (abs_le.mp ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le y 0).trans hy)).1
  have hcoeff := mul_le_mul hc_le (Real.exp_le_exp.mpr (by linarith : -2 * B ≤ 2 * y 0))
    (Real.exp_nonneg _) (hc₀.trans hc_le)
  have hsum_nn : 0 ≤ normSqTilde ξ := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  exact max_le_max_right 0 (by nlinarith)

private noncomputable def freqMaxIntegral (n : ℕ) (c : ℝ) (y : ℝE n) : ℝ :=
  ∫ ξ : ℝE n, max (1 - (ξ 0) ^ 2 - c * Real.exp (2 * y 0) * normSqTilde ξ) 0
    ∂freqMeasure (n + 1)

private lemma freqMaxIntegral_nonneg (n : ℕ) (c : ℝ) (y : ℝE n) :
    0 ≤ freqMaxIntegral n c y := integral_nonneg fun _ ↦ le_max_right _ _

private lemma freqMaxIntegral_le_of_norm_le {n : ℕ} {c₃ c₀ B : ℝ} (hc₃ : 0 < c₃) (hc₀ : 0 < c₀)
    (hc_le : c₀ ≤ c₃) {y : ℝE n} (hy : ‖y‖ ≤ B) :
    freqMaxIntegral n c₃ y ≤
      ∫ ξ : ℝE n, max (1 - (ξ 0) ^ 2 - (c₀ * Real.exp (-2 * B)) * normSqTilde ξ) 0
        ∂freqMeasure (n + 1) :=
  integral_mono (integrable_max_freqMeasure (mul_pos hc₃ (Real.exp_pos _)))
    (integrable_max_freqMeasure (mul_pos hc₀ (Real.exp_pos _)))
    (max_freq_le_of_norm_le hc₀.le hc_le hy)

private lemma continuous_freqMaxIntegral {n : ℕ} {c : ℝ} (hc : 0 < c) :
    Continuous (freqMaxIntegral n c) := by
  rw [continuous_iff_continuousAt]; intro y₀
  refine continuousAt_of_dominated (bound := fun ξ : ℝE n ↦
      max (1 - (ξ 0) ^ 2 - (c * Real.exp (-2 * (‖y₀‖ + 1))) * normSqTilde ξ) 0)
    (.of_forall fun y ↦ (by dsimp only [normSqTilde]; fun_prop : Continuous fun ξ : ℝE n ↦
      max (1 - (ξ 0) ^ 2 - c * Real.exp (2 * y 0) * normSqTilde ξ) 0).aestronglyMeasurable)
    ?_ (integrable_max_freqMeasure (mul_pos hc (Real.exp_pos _))) (.of_forall fun ξ ↦ ?_)
  · filter_upwards [Metric.ball_mem_nhds y₀ zero_lt_one] with y hy
    refine .of_forall fun ξ ↦ ?_; rw [Real.norm_of_nonneg (le_max_right _ _)]
    have hy_norm : ‖y‖ ≤ ‖y₀‖ + 1 := by
      rw [← sub_add_cancel y y₀]
      exact (norm_add_le _ _).trans (by
        linarith [show ‖y - y₀‖ < 1 by simpa [Metric.mem_ball, dist_eq_norm] using hy])
    exact max_freq_le_of_norm_le hc.le le_rfl hy_norm ξ
  · have hexp : Continuous fun y : ℝE n ↦ Real.exp (2 * y 0) :=
      Real.continuous_exp.comp
        (continuous_const.mul (EuclideanSpace.proj (0 : Fin (n + 1))).continuous)
    exact ((continuous_const.sub ((continuous_const.mul hexp).mul continuous_const)).max
      continuous_const).continuousAt

private lemma weighted_integral_eq_double_shift {n : ℕ} {Ω : Opens (ℝE n)}
    (hΩ_bdd : IsBounded (Ω : Set (ℝE n))) {g : CoherentWindow (n + 1)} (hg : g.IsUnitBallSupported)
    {ε : ℝ} (hε : 0 < ε) :
    AEStronglyMeasurable (fun x : ℝE n ↦
      ∫ z : ℝE n, freqMaxIntegral n (windowMomentC3 (g.dilate hε))⁻¹ (x - ε • z) * g z ^ 2)
      (volume.restrict (Ω : Set (ℝE n))) ∧
    (∫ p : ℝE n × ℝE n,
      max (1 - (p.1 0) ^ 2 - (windowMomentC3 (g.dilate hε))⁻¹ * Real.exp (2 * p.2 0) *
        normSqTilde p.1) 0 * windowOverlapWeight (Ω : Set (ℝE n)) g hε p.2
      ∂liouvilleMeasure (n + 1)) =
      ∫ x in (Ω : Set (ℝE n)),
        ∫ z : ℝE n, freqMaxIntegral n (windowMomentC3 (g.dilate hε))⁻¹ (x - ε • z) * g z ^ 2 := by
  have : SFinite (freqMeasure (n + 1)) := by rw [freqMeasure_def]; infer_instance
  let Ωset : Set (ℝE n) := Ω; let gε := g.dilate hε; let c₃ := windowMomentC3 gε
  have hc₃_pos : 0 < c₃ := windowMomentC3_pos gε
  let Jε := freqMaxIntegral n c₃⁻¹
  have hint_prod : Integrable (fun p : ℝE n × ℝE n ↦
      max (1 - (p.1 0) ^ 2 - c₃⁻¹ * Real.exp (2 * p.2 0) * normSqTilde p.1) 0 *
        windowOverlapWeight Ωset g hε p.2) ((freqMeasure (n + 1)).prod volume) := by
    rw [← liouvilleMeasure_eq_prod]
    exact (integrable_sym_mul_windowOverlapWeight hΩ_bdd hg hε (inv_pos.mpr hc₃_pos)
      (a := 1) (b := 0)).congr (.of_forall fun _ ↦ by dsimp only [Ωset]; simp only [add_zero])
  have hprod_yx_cont : Continuous fun q : ℝE n × ℝE n ↦ Jε q.1 * gε (q.2 - q.1) ^ 2 :=
    ((continuous_freqMaxIntegral (inv_pos.mpr hc₃_pos)).comp continuous_fst).mul
      ((gε.continuous.comp (continuous_snd.sub continuous_fst)).pow 2)
  have hprod_yx_int : Integrable (fun q : ℝE n × ℝE n ↦ Jε q.1 * gε (q.2 - q.1) ^ 2)
      (volume.prod (volume.restrict Ωset)) := by
    refine (integrable_prod_iff hprod_yx_cont.aestronglyMeasurable).mpr ⟨.of_forall fun y ↦
      (gε.integrable_sq.comp_sub_right y).restrict.const_mul (Jε y),
      hint_prod.integral_prod_right.congr (.of_forall fun y ↦ ?_)⟩
    dsimp only; rw [integral_mul_const]
    change Jε y * ∫ x in Ωset, gε (x - y) ^ 2 = ∫ x in Ωset, ‖Jε y * gε (x - y) ^ 2‖
    exact (integral_const_mul _ _).symm.trans (integral_congr_ae (.of_forall fun x ↦
      (Real.norm_of_nonneg (mul_nonneg (freqMaxIntegral_nonneg _ _ _) (sq_nonneg _))).symm))
  have hx_eq (x : ℝE n) : (∫ y, Jε y * gε (x - y) ^ 2) = ∫ z, Jε (x - ε • z) * g z ^ 2 := by
    have hsub_left : (∫ y, Jε y * gε (x - y) ^ 2) = ∫ u, Jε (x - u) * gε u ^ 2 := by
      rw [← integral_sub_left_eq_self (fun u ↦ Jε (x - u) * gε u ^ 2) volume x]
      exact integral_congr_ae (.of_forall fun y ↦ by simp [sub_sub_cancel])
    have hsmul := Measure.integral_comp_smul_of_nonneg (μ := volume)
      (fun u : ℝE n ↦ Jε (x - u) * gε u ^ 2) ε (hR := hε.le)
    rw [finrank_euclideanSpace, Fintype.card_fin, smul_eq_mul] at hsmul
    rw [hsub_left, show ∫ u, Jε (x - u) * gε u ^ 2 = ε ^ (n + 1) *
        ∫ z, Jε (x - ε • z) * gε (ε • z) ^ 2 from by
      rw [hsmul, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hε.ne'), one_mul],
      ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun z ↦ ?_)
    dsimp only [gε]
    rw [CoherentWindow.dilate_apply, inv_smul_smul₀ hε.ne', mul_pow,
      ← Real.rpow_natCast (ε ^ (-((n + 1 : ℕ) : ℝ) / 2)) 2, ← Real.rpow_mul hε.le,
      show (-((n + 1 : ℕ) : ℝ) / 2) * (2 : ℕ) = -((n + 1 : ℕ) : ℝ) by push_cast; ring,
      ← Real.rpow_natCast ε (n + 1), ← mul_assoc, mul_comm _ (Jε (x - ε • z)), mul_assoc,
      ← mul_assoc (ε ^ ((n + 1 : ℕ) : ℝ)), ← Real.rpow_add hε, add_neg_cancel, Real.rpow_zero,
      one_mul]
  refine ⟨hprod_yx_int.integral_prod_right.aestronglyMeasurable.congr (.of_forall hx_eq), ?_⟩
  rw [liouvilleMeasure_eq_prod, integral_prod_symm _ hint_prod]; simp_rw [integral_mul_const]
  change (∫ y, Jε y * ∫ x in Ωset, gε (x - y) ^ 2) = _; simp_rw [← integral_const_mul]
  rw [← integral_prod _ hprod_yx_int, integral_prod_symm _ hprod_yx_int]
  exact integral_congr_ae (.of_forall hx_eq)

private def invNatSucc (m : ℕ) : ℝ := 1 / ((m : ℝ) + 1)
private lemma invNatSucc_pos (m : ℕ) : 0 < invNatSucc m := by dsimp [invNatSucc]; positivity

private lemma tendsto_weighted_integral_eps_zero {n : ℕ} {Ω : Opens (ℝE n)}
    (hΩ_bdd : IsBounded (Ω : Set (ℝE n))) {g : CoherentWindow (n + 1)}
    (hg : g.IsUnitBallSupported) :
    Tendsto (fun m : ℕ ↦
      ∫ p : ℝE n × ℝE n, max (1 - (p.1 0) ^ 2 - (windowMomentC3 (g.dilate (invNatSucc_pos m)))⁻¹ *
          Real.exp (2 * p.2 0) * normSqTilde p.1) 0 *
        windowOverlapWeight (Ω : Set (ℝE n)) g (invNatSucc_pos m) p.2 ∂liouvilleMeasure (n + 1))
      atTop (nhds (weylIntegralHyperbolic n Ω)) := by
  have : SFinite (freqMeasure (n + 1)) := by rw [freqMeasure_def]; infer_instance
  let Ωset : Set (ℝE n) := Ω
  let gε (m : ℕ) := g.dilate (invNatSucc_pos m); let c₃inv (m : ℕ) := (windowMomentC3 (gε m))⁻¹
  have hε_lim : Tendsto invNatSucc atTop (nhdsWithin 0 (Ioi 0)) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_one_div_add_atTop_nhds_zero_nat, .of_forall invNatSucc_pos⟩
  have hc₃_lim : Tendsto (fun m ↦ windowMomentC3 (gε m)) atTop (nhds 1) :=
    ((tendsto_windowMomentC3_dilate g).comp hε_lim).congr fun m ↦ by simp [gε, invNatSucc_pos m]
  have hc₃_inv_lim : Tendsto c₃inv atTop (nhds 1) := by
    simpa only [inv_one] using hc₃_lim.inv₀ one_ne_zero
  obtain ⟨M₀, hM₀⟩ := eventually_atTop.mp
    (hc₃_inv_lim.eventually (Ici_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1)))
  have heq_m (m : ℕ) := weighted_integral_eq_double_shift hΩ_bdd hg (invNatSucc_pos m)
  simp_rw [fun m ↦ (heq_m m).2]
  rw [weylIntegralHyperbolic_def, integral_prod_symm _ ((integrable_max_hyperbolicPhaseSymbol
    (n := n) hΩ_bdd (C₀ := 0) zero_lt_one).congr (.of_forall fun p ↦ by
      dsimp only; rw [hyperbolicPhaseSymbol_def]; congr 1; ring))]
  obtain ⟨R, hR⟩ := hΩ_bdd.subset_closedBall (0 : ℝE n)
  let C_dom : ℝ := ∫ ξ : ℝE n, max (1 - (ξ 0) ^ 2 -
    ((1 / 2 : ℝ) * Real.exp (-2 * (max R 0 + 1))) * normSqTilde ξ) 0 ∂freqMeasure (n + 1)
  have hsub_norm (m : ℕ) (x z : ℝE n) : ‖x - invNatSucc m • z‖ ≤ ‖x‖ + ‖z‖ := by
    have hle1 : invNatSucc m ≤ 1 := div_le_one_of_le₀
      (by linarith [Nat.cast_nonneg (α := ℝ) m]) (by positivity)
    exact (norm_sub_le _ _).trans (by
      rw [norm_smul, Real.norm_of_nonneg (invNatSucc_pos m).le]; nlinarith [norm_nonneg z])
  have hpt_dom : ∀ {m : ℕ} (_ : M₀ ≤ m) {x : ℝE n} (_ : ‖x‖ ≤ max R 0) (z : ℝE n),
      freqMaxIntegral n (c₃inv m) (x - invNatSucc m • z) * g z ^ 2 ≤ C_dom * g z ^ 2 := by
    intro m hm x hx z
    by_cases hz : z ∈ tsupport g
    · have hz_lt : ‖z‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hg hz
      exact mul_le_mul_of_nonneg_right (freqMaxIntegral_le_of_norm_le
        (inv_pos.mpr (windowMomentC3_pos _)) (by norm_num) (hM₀ m hm)
        ((hsub_norm m x z).trans (by linarith))) (sq_nonneg _)
    · simp [image_eq_zero_of_notMem_tsupport hz]
  have hx_norm_of : ∀ x ∈ Ωset, ‖x‖ ≤ max R 0 := fun x hxΩ ↦
    (by simpa [Metric.mem_closedBall, dist_zero_right] using hR hxΩ : ‖x‖ ≤ R).trans
      (le_max_left R 0)
  have hmeas_z (m) (x : ℝE n) : AEStronglyMeasurable (fun z ↦
      freqMaxIntegral n (c₃inv m) (x - invNatSucc m • z) * g z ^ 2) volume :=
    (((continuous_freqMaxIntegral (inv_pos.mpr (windowMomentC3_pos (gε m)))).comp
      (by fun_prop : Continuous fun z : ℝE n ↦ x - invNatSucc m • z)).mul
      (g.continuous.pow 2)).aestronglyMeasurable
  have h_pt_x : ∀ x ∈ Ωset, Tendsto (fun m : ℕ ↦
      ∫ z : ℝE n, freqMaxIntegral n (c₃inv m) (x - invNatSucc m • z) * g z ^ 2) atTop
      (nhds (∫ ξ : ℝE n, max (1 - hyperbolicPhaseSymbol n ξ x) 0 ∂freqMeasure (n + 1))) := by
    intro x hxΩ
    rw [show (∫ ξ : ℝE n, max (1 - hyperbolicPhaseSymbol n ξ x) 0 ∂freqMeasure (n + 1)) =
        ∫ z : ℝE n, (∫ ξ : ℝE n, max (1 - hyperbolicPhaseSymbol n ξ x) 0 ∂freqMeasure (n + 1)) *
          g z ^ 2 from by rw [integral_const_mul, g.l2_norm_sq, mul_one]]
    refine tendsto_integral_filter_of_dominated_convergence (fun z ↦ C_dom * g z ^ 2)
      (.of_forall (hmeas_z · x)) ?_ (g.integrable_sq.const_mul C_dom) (.of_forall fun z ↦ ?_)
    · filter_upwards [eventually_ge_atTop M₀] with m hm
      exact .of_forall fun z ↦ by
        rw [Real.norm_of_nonneg (mul_nonneg (freqMaxIntegral_nonneg _ _ _) (sq_nonneg _))]
        exact hpt_dom hm (hx_norm_of x hxΩ) z
    · refine Tendsto.mul_const (g z ^ 2) (tendsto_integral_filter_of_dominated_convergence
        (fun ξ : ℝE n ↦ max (1 - (ξ 0) ^ 2 -
          ((1 / 2 : ℝ) * Real.exp (-2 * (max R 0 + ‖z‖))) * normSqTilde ξ) 0)
        (.of_forall fun m ↦ (by dsimp only [normSqTilde]; fun_prop : Continuous fun ξ : ℝE n ↦
          max (1 - (ξ 0) ^ 2 - c₃inv m * Real.exp (2 * (x - invNatSucc m • z) 0) *
            normSqTilde ξ) 0).aestronglyMeasurable)
        ?_ (integrable_max_freqMeasure (by positivity)) (.of_forall fun ξ ↦ ?_))
      · filter_upwards [eventually_ge_atTop M₀] with m hm
        exact .of_forall fun ξ ↦ by
          rw [Real.norm_of_nonneg (le_max_right _ _)]
          exact max_freq_le_of_norm_le (by norm_num) (hM₀ m hm)
            ((hsub_norm m x z).trans (by linarith [hx_norm_of x hxΩ])) ξ
      · have hpt_z : Tendsto (fun m : ℕ ↦ x - invNatSucc m • z) atTop (nhds x) := by
          simpa [invNatSucc] using (tendsto_const_nhds (x := x)).sub
            ((tendsto_one_div_add_atTop_nhds_zero_nat : Tendsto (fun m : ℕ ↦ 1 / ((m : ℝ) + 1))
              atTop (nhds 0)).smul (tendsto_const_nhds (x := z)))
        have hexp_lim : Tendsto (fun m ↦ Real.exp (2 * (x - invNatSucc m • z) 0)) atTop
            (nhds (Real.exp (2 * x 0))) := (Real.continuous_exp.comp (continuous_const.mul
            (EuclideanSpace.proj (0 : Fin (n + 1))).continuous)).tendsto x |>.comp hpt_z
        have hpt_lim : Tendsto (fun m ↦ 1 - (ξ 0) ^ 2 - c₃inv m * Real.exp
            (2 * (x - invNatSucc m • z) 0) * normSqTilde ξ) atTop
            (nhds (1 - hyperbolicPhaseSymbol n ξ x)) := by
          convert (tendsto_const_nhds (x := 1 - (ξ 0) ^ 2)).sub
            ((hc₃_inv_lim.mul hexp_lim).mul (tendsto_const_nhds (x := normSqTilde ξ))) using 2
          rw [hyperbolicPhaseSymbol_def]; dsimp only [normSqTilde]; ring
        exact (continuous_id.max continuous_const).continuousAt.tendsto.comp hpt_lim
  have _ : IsFiniteMeasure (volume.restrict Ωset) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hΩ_bdd.measure_lt_top⟩
  refine tendsto_integral_filter_of_dominated_convergence (fun _ ↦ C_dom)
    (.of_forall fun m ↦ (heq_m m).1) ?_ (integrable_const C_dom) ?_
  · filter_upwards [eventually_ge_atTop M₀] with m hm
    filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with x hxΩ
    have hint_z : Integrable (fun z ↦
        freqMaxIntegral n (c₃inv m) (x - invNatSucc m • z) * g z ^ 2) volume :=
      (g.integrable_sq.const_mul C_dom).mono' (hmeas_z m x) (.of_forall fun z ↦ by
        rw [Real.norm_of_nonneg (mul_nonneg (freqMaxIntegral_nonneg _ _ _) (sq_nonneg _))]
        exact hpt_dom hm (hx_norm_of x hxΩ) z)
    rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦
      mul_nonneg (freqMaxIntegral_nonneg _ _ _) (sq_nonneg _))]
    exact (integral_mono hint_z (g.integrable_sq.const_mul C_dom)
      (hpt_dom hm (hx_norm_of x hxΩ))).trans_eq (by rw [integral_const_mul, g.l2_norm_sq, mul_one])
  · filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with x hxΩ; exact h_pt_x x hxΩ

/-- Asymptotic `limsup` Weyl upper bound for the hyperbolic operator `H`:
for every bounded open set `Ω ⊆ ℝⁿ⁺¹` (without assuming `|∂Ω| = 0`),
`limsup_{λ → ∞} λ^(-1 - (n+1)/2) rieszSum d.kappa λ ≤ weylIntegralHyperbolic n Ω`. -/
theorem limsup_rieszSum_hyperbolic_le {n : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin (n + 1)))}
    (hΩ_bdd : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))))
    (d : DirichletEigenData Ω (hyperbolicCoeff n)) :
    Filter.limsup
      (fun lam : ℝ ↦
        ((lam ^ (-1 - ((n + 1 : ℕ) : ℝ) / 2) * rieszSum d.kappa lam : ℝ) : EReal))
      Filter.atTop ≤ (weylIntegralHyperbolic n Ω : EReal) := by
  obtain ⟨g, hg⟩ := exists_unitBallCoherentWindow (n + 1)
  obtain ⟨R, hR_ball⟩ := hΩ_bdd.subset_closedBall (0 : ℝE n)
  have hR : ∀ x ∈ (Ω : Set (ℝE n)), x 0 ≤ R := fun x hx ↦
    (le_abs_self _).trans ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le x 0).trans
      (by simpa [Metric.mem_closedBall, dist_zero_right] using hR_ball hx))
  exact le_of_tendsto_of_tendsto tendsto_const_nhds
    (EReal.tendsto_coe.mpr (tendsto_weighted_integral_eps_zero hΩ_bdd hg))
    (.of_forall fun m ↦
      limsup_rieszSum_hyperbolic_le_weighted_eps hΩ_bdd hg (invNatSucc_pos m) hR d)

/-- Weyl's law for the hyperbolic Laplacian `H` on bounded open domains:
for every bounded open set `Ω ⊆ ℝⁿ⁺¹` and Dirichlet eigen-data `d`,
`λ^(-1 - (n+1)/2) rieszSum d.kappa λ → weylIntegralHyperbolic n Ω` as `λ → ∞`. -/
theorem tendsto_rieszSum_hyperbolic {n : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin (n + 1)))}
    (hΩ_bdd : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))))
    (d : DirichletEigenData Ω (hyperbolicCoeff n)) :
    Tendsto
      (fun lam : ℝ ↦ lam ^ (-1 - ((n + 1 : ℕ) : ℝ) / 2) * rieszSum d.kappa lam)
      atTop (nhds (weylIntegralHyperbolic n Ω)) :=
  EReal.tendsto_coe.mp (tendsto_of_le_liminf_of_limsup_le
    (liminf_rieszSum_hyperbolic_ge hΩ_bdd d)
    (limsup_rieszSum_hyperbolic_le hΩ_bdd d))

private lemma weylIntegralHyperbolic_ball_pos (n : ℕ) :
    0 < weylIntegralHyperbolic n (Metric.ball (0 : ℝE n) 1) := by
  have : SFinite (freqMeasure (n + 1)) := by rw [freqMeasure_def]; infer_instance
  let Ωset : Set (ℝE n) := Metric.ball 0 1
  let μ := (freqMeasure (n + 1)).prod (volume.restrict Ωset)
  have hint : Integrable (fun p : ℝE n × ℝE n ↦
      max (1 - hyperbolicPhaseSymbol n p.1 p.2) 0) μ :=
    (integrable_max_hyperbolicPhaseSymbol (n := n) (S := Ωset)
      Metric.isBounded_ball (C₀ := 0) zero_lt_one).congr (.of_forall fun p ↦
        congrArg (max · 0) (by rw [hyperbolicPhaseSymbol_def]; ring))
  rw [weylIntegralHyperbolic_def]
  refine (integral_pos_iff_support_of_nonneg (fun _ ↦ le_max_right _ _) hint).mpr ?_
  let δ : ℝ := (2 * Real.exp 1)⁻¹
  have hδ : 0 < δ := by positivity
  let U := Metric.ball (0 : ℝE n) δ ×ˢ Ωset
  have hU_sub : U ⊆ Function.support fun p : ℝE n × ℝE n ↦
      max (1 - hyperbolicPhaseSymbol n p.1 p.2) 0 := by
    intro ⟨ξ, y⟩ ⟨hξ, hy⟩
    have hξ_norm : ‖ξ‖ < δ := by simpa [Metric.mem_ball, dist_zero_right] using hξ
    have hy_norm : ‖y‖ < 1 := by simpa [Ωset, Metric.mem_ball, dist_zero_right] using hy
    have hy0 : y 0 ≤ 1 := (le_abs_self _).trans ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le y 0).trans
      hy_norm.le)
    have hsum_le : (ξ 0) ^ 2 + normSqTilde ξ = ‖ξ‖ ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_succ]
    have h1_le_exp : (1 : ℝ) ≤ Real.exp 2 := Real.one_le_exp (by norm_num)
    have hsym_lt : hyperbolicPhaseSymbol n ξ y < 1 := by
      rw [hyperbolicPhaseSymbol_def]
      have hexp_le : Real.exp (2 * y 0) ≤ Real.exp 2 := Real.exp_le_exp.mpr (by linarith)
      calc (ξ 0) ^ 2 + Real.exp (2 * y 0) * normSqTilde ξ
          ≤ (ξ 0) ^ 2 + Real.exp 2 * normSqTilde ξ := add_le_add (le_refl _)
            (mul_le_mul_of_nonneg_right hexp_le (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
        _ ≤ Real.exp 2 * ((ξ 0) ^ 2 + normSqTilde ξ) := by
            nlinarith [sq_nonneg (ξ 0), h1_le_exp]
        _ = Real.exp 2 * ‖ξ‖ ^ 2 := by rw [hsum_le]
        _ < Real.exp 2 * δ ^ 2 := mul_lt_mul_of_pos_left
            (pow_lt_pow_left₀ hξ_norm (norm_nonneg _) two_ne_zero) (Real.exp_pos 2)
        _ = 1 / 4 := by
            dsimp only [δ]
            rw [inv_pow, mul_pow, ← Real.exp_nat_mul]
            have hexp2 : Real.exp ((2 : ℕ) * 1) = Real.exp 2 := by norm_num
            rw [hexp2]; field_simp [(Real.exp_pos 2).ne']; norm_num
        _ < 1 := by norm_num
    exact ne_of_gt (lt_max_of_lt_left (sub_pos.mpr hsym_lt))
  have hfreq_pos : 0 < (freqMeasure (n + 1)) (Metric.ball (0 : ℝE n) δ) := by
    rw [freqMeasure_def, smul_apply, smul_eq_mul]
    exact ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (by positivity)).ne'
      (Metric.measure_ball_pos volume 0 hδ).ne'
  have hΩ_pos : 0 < volume.restrict Ωset Ωset := by
    rw [Measure.restrict_apply_self]
    exact Metric.measure_ball_pos volume 0 zero_lt_one
  refine lt_of_lt_of_le ?_ (measure_mono hU_sub)
  change 0 < μ U
  rw [show μ U = freqMeasure (n + 1) (Metric.ball 0 δ) * volume.restrict Ωset Ωset from
    Measure.prod_prod _ _]
  exact ENNReal.mul_pos hfreq_pos.ne' hΩ_pos.ne'

/-- Unconditional non-degenerate joint-hypothesis witness for `Theorem 3.5` and `Corollary 3.6`
on the unit ball `Ω = Metric.ball 0 1 ⊆ ℝⁿ⁺¹` (`n ≥ 1`): exhibits a unit-ball-supported coherent
window `g`, hyperbolic Dirichlet eigen-data `d`, `ε = 1`, `R = 1`, and `λ = 2` satisfying all
joint hypotheses (`IsBounded`, `g.IsUnitBallSupported`, `0 < ε`, `∀ x ∈ Ω, x 0 ≤ R`, and
`0 < weylIntegralHyperbolic n Ω`) together with `rieszSum_hyperbolic_le_thickening` and
`tendsto_rieszSum_hyperbolic`. -/
theorem unitBall_hyperbolicUpper_witness (n : ℕ) [NeZero n] :
    let Ω : Opens (EuclideanSpace ℝ (Fin (n + 1))) := ⟨Metric.ball 0 1, Metric.isOpen_ball⟩
    let ε : ℝ := 1
    let R : ℝ := 1
    let lam : ℝ := 2
    IsBounded (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))) ∧
    0 < ε ∧
    (∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))), x 0 ≤ R) ∧
    0 < weylIntegralHyperbolic n (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))) ∧
    ∃ (g : CoherentWindow (n + 1)) (d : DirichletEigenData Ω (hyperbolicCoeff n)),
      g.IsUnitBallSupported ∧
      (rieszSum d.kappa lam ≤
        ∫ p : EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1))
          in Set.univ ×ˢ Metric.thickening ε (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))),
          max (lam - (p.1 0) ^ 2 -
            (windowMomentC3 (g.dilate (zero_lt_one : 0 < ε)))⁻¹ * Real.exp (2 * p.2 0) *
              (∑ j : Fin n, (p.1 j.succ) ^ 2) +
            windowMomentC1 (g.dilate (zero_lt_one : 0 < ε)) +
            (windowMomentC3 (g.dilate (zero_lt_one : 0 < ε)))⁻¹ *
              windowMomentC2 (g.dilate (zero_lt_one : 0 < ε)) * Real.exp (2 * R)) 0
          ∂liouvilleMeasure (n + 1)) ∧
      Tendsto
        (fun l : ℝ ↦ l ^ (-1 - ((n + 1 : ℕ) : ℝ) / 2) * rieszSum d.kappa l)
        atTop (nhds (weylIntegralHyperbolic n (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))))) := by
  have _ := NeZero.pos n
  intro Ω ε R lam
  have hΩ_bdd : IsBounded (Ω : Set (ℝE n)) := Metric.isBounded_ball
  have hΩ_ne : (Ω : Set (ℝE n)).Nonempty := ⟨0, Metric.mem_ball_self zero_lt_one⟩
  have hε : 0 < ε := zero_lt_one
  have hR : ∀ x ∈ (Ω : Set (ℝE n)), x 0 ≤ R := fun x hx ↦
    (le_abs_self _).trans ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le x 0).trans
      (by
        have hx' : ‖x‖ < 1 := by simpa [Ω, Metric.mem_ball, dist_zero_right] using hx
        exact hx'.le))
  obtain ⟨g, hg⟩ := exists_unitBallCoherentWindow (n + 1)
  obtain ⟨d⟩ := exists_dirichletEigenData_hyperbolic hΩ_bdd hΩ_ne
  exact ⟨hΩ_bdd, hε, hR, weylIntegralHyperbolic_ball_pos n, g, d, hg,
    rieszSum_hyperbolic_le_thickening hΩ_bdd hg hε hR d,
    tendsto_rieszSum_hyperbolic hΩ_bdd d⟩

end HyperbolicUpperBound

end Papers.arxiv_2406_16657
