module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dhrubajyoti Ghosh, Tucker McElroy,
   Soumendra Lahiri, "Polyspectral Mean Estimation of General Nonlinear Processes",
   arXiv:2410.15187 (v1, arXiv:2410.15187v1), https://arxiv.org/abs/2410.15187. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/
public import Papers.arxiv_2410_15187.AsympCovSymmetry
public import Papers.arxiv_2410_15187.VarianceConvergence
public import PaperLib.Probability.CentralLimitTheorem.JointCumulant
public import PaperLib.Probability.CentralLimitTheorem.MultivariateDelta
public import PaperLib.Probability.CentralLimitTheorem.PolyaSlutsky

import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# Theorem 1 and Corollary 2: Asymptotic Normality (`arXiv:2410.15187v1`)

Formalizes Theorem 1 (`\label{theo1}`) and Corollary 2 (`\label{covCorr}`) of `arXiv:2410.15187v1`
under standard Lean axioms:
* `theo1_re_clt`: `√T * (Re M̂_g(f_k) - Re M_g(f_k))` converges in distribution to
  `gaussianReal 0 ⟨asympVar X P g, ...⟩`;
* `theo1_complex_clt`: `√T * (M̂_g(f_k) - M_g(f_k))` converges in distribution on `ℂ` to `(Z : ℂ)`;
* `asympCovMatrix` and `posSemidef_asympCovMatrix`: symmetry and positive semidefiniteness of the
  finite-dimensional real covariance matrix `(V_{g_i, g_j})_{i,j}`;
* `covCorr_re_clt` and `covCorr_complex_clt`: joint multivariate Gaussian convergence via the
  Cramér–Wold device (`TendstoInDistribution` to `multivariateGaussian 0 (asympCovMatrix X P g)`).
-/

@[expose] public section
namespace Papers.arxiv_2410_15187
open Complex ComplexConjugate Filter Finset MeasureTheory ProbabilityTheory Set WithLp
open scoped ENNReal NNReal RealInnerProductSpace Topology

section AsymptoticNormality

private lemma integrable_pow_of_memLp_nat {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Y : Ω → ℝ} {p : ℕ} (hY : MemLp Y (max 1 p : ℕ) P) :
    Integrable (fun ω ↦ Y ω ^ p) P := by
  rcases eq_or_ne p 0 with rfl | hp
  · simp
  · have hm : MemLp Y (p : ℝ≥0∞) P := hY.mono_exponent (by exact_mod_cast le_max_right 1 p)
    exact (hm.integrable_norm_pow hp).mono' (hm.aestronglyMeasurable.pow p)
      (ae_of_all _ fun ω ↦ by simp [Real.norm_eq_abs])

private lemma polyspectralMean_sum {ι : Type*} {k : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (s : Finset ι) (X : ℤ → Ω → ℝ) (P : Measure Ω)
    (hsum : Summable fun h' : Fin k → ℤ ↦ |autocumulant X P h'|)
    {g : ι → (Fin k → ℝ) → ℂ}
    (hb : ∀ i ∈ s, IsBoundedOnTorus (g i)) (hc : ∀ i ∈ s, IsAEContinuousOnTorus (g i)) :
    polyspectralMean X P (fun θ ↦ ∑ i ∈ s, g i θ) = ∑ i ∈ s, polyspectralMean X P (g i) := by
  classical
  induction s using Finset.induction with
  | empty => simp [polyspectralMean_def]
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [polyspectralMean_add X P hsum (hb a (mem_insert_self a s)) (hc a (mem_insert_self a s))
        (IsBoundedOnTorus.sum s fun i hi ↦ hb i (mem_insert_of_mem hi))
        (IsAEContinuousOnTorus.sum s fun i hi ↦ hc i (mem_insert_of_mem hi)),
      ih (fun i hi ↦ hb i (mem_insert_of_mem hi)) (fun i hi ↦ hc i (mem_insert_of_mem hi))]

/-- **Theorem 1 (`\label{theo1}`, real part)**: for `k ≥ 1`, zero-mean process `X` that is
moment-stationary of all orders and satisfies `Assumption A[r]` for all `r ≥ 2`, and Hermitian
bounded a.e.-continuous weight `g` satisfying `\eqref{eq:g-cond}`,
`√T * (Re M̂_g(f_k) - Re M_g(f_k))` converges in distribution to `Z ~ N(0, asympVar X P g)`. -/
theorem theo1_re_clt {k : ℕ} (hk : 1 ≤ k) {Ω Ω' : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ω'] {P : Measure Ω} {P' : Measure Ω'}
    [IsProbabilityMeasure P] [IsProbabilityMeasure P']
    {X : ℤ → Ω → ℝ} {Z : Ω' → ℝ}
    (hmean : IsZeroMean X P)
    (hX : ∀ r : ℕ, 1 ≤ r → IsMomentStationaryUpTo r X P)
    (hh : ∀ r : ℕ, 2 ≤ r → HasAssumptionA r X P)
    {g : (Fin k → ℝ) → ℂ} (hg : IsHermitianWeight g) (hb : IsBoundedOnTorus g)
    (hc : IsAEContinuousOnTorus g) (hrate : HasDiscretizationRate g)
    (hZ : HasLaw Z
      (gaussianReal 0 ⟨asympVar X P g, asympVar_nonneg hk hmean (hX (2 * (k + 1)) (by omega))
        (fun r hr₁ _ ↦ hh r hr₁) hb hc⟩) P') :
    TendstoInDistribution (fun (T : ℕ) ω ↦
        √(T : ℝ) * ((polyspectralMeanEst T X g ω).re - (polyspectralMean X P g).re))
      atTop Z (fun _ ↦ P) P' := by
  let v : ℝ≥0 := ⟨asympVar X P g, asympVar_nonneg hk hmean (hX (2 * (k + 1)) (by omega))
    (fun r hr₁ _ ↦ hh r hr₁) hb hc⟩
  let Y (T : ℕ) (ω : Ω) : ℝ :=
    √(T : ℝ) * ((polyspectralMeanEst T X g ω).re - (polyspectralMean X P g).re)
  have hY_mem (r : ℕ) (T : ℕ) : MemLp (Y T) (r : ℝ≥0∞) P := by
    have hr1 : 1 ≤ max 1 r := le_max_left 1 r
    have hM := memLp_re_polyspectralMeanEst hr1
      (fun t ↦ (hX ((max 1 r) * (k + 1)) (Nat.mul_pos hr1 k.succ_pos)).memLp t) T g
    exact ((hM.sub (memLp_const (polyspectralMean X P g).re)).const_smul √(T : ℝ)).mono_exponent
      (by exact_mod_cast le_max_right 1 r)
  have hY_aem (T : ℕ) : AEMeasurable (Y T) P := (hY_mem 1 T).aestronglyMeasurable.aemeasurable
  have hY_int (p : ℕ) : ∀ᶠ T in atTop, Integrable (fun ω ↦ Y T ω ^ p) P :=
    Eventually.of_forall fun T ↦ integrable_pow_of_memLp_nat (hY_mem (max 1 p) T)
  have hmean_lim : Tendsto (fun T ↦ ∫ ω, Y T ω ∂P) atTop (𝓝 0) := by
    obtain ⟨C, hC_nn, hC⟩ := prop1_expectation_bias_real_O_inv_T hk (hX (k + 1) (by omega))
      (fun m hm₁ _ ↦ hh m hm₁) hb hc hrate
    refine tendsto_zero_iff_norm_tendsto_zero.mpr <| squeeze_zero'
      (Eventually.of_forall fun _ ↦ norm_nonneg _) ((eventually_ge_atTop 1).mono fun T hT ↦ ?_)
      (show Tendsto (fun T : ℕ ↦ C * (√(T : ℝ))⁻¹) atTop (𝓝 0) by
        simpa using (tendsto_inv_atTop_zero.comp
          (Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ)))).const_mul C)
    have hT_pos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast hT
    have hsqT : (0 : ℝ) < √(T : ℝ) := Real.sqrt_pos.mpr hT_pos
    have hm1 : Integrable (fun ω ↦ (polyspectralMeanEst T X g ω).re) P := by
      have hm := memLp_re_polyspectralMeanEst (r := 1) le_rfl
        (fun t ↦ (hX (1 * (k + 1)) (by omega)).memLp t) T g
      rw [Nat.cast_one] at hm
      exact hm.integrable le_rfl
    have hint_sub : ∫ ω, Y T ω ∂P =
        √(T : ℝ) * ((∫ ω, (polyspectralMeanEst T X g ω).re ∂P) -
          (polyspectralMean X P g).re) := by
      simp only [Y, integral_const_mul, integral_sub hm1 (integrable_const _), integral_const,
        smul_eq_mul, probReal_univ, one_mul]
    rw [Real.norm_eq_abs, hint_sub, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
    refine (mul_le_mul_of_nonneg_left (hC T hT) (Real.sqrt_nonneg _)).trans_eq ?_
    calc √(T : ℝ) * (C / (T : ℝ))
        = √(T : ℝ) * (C / (√(T : ℝ) * √(T : ℝ))) := by rw [Real.mul_self_sqrt hT_pos.le]
      _ = C * (√(T : ℝ))⁻¹ := by field_simp [hsqT.ne']
  have hvar_lim : Tendsto (fun T ↦ ∫ ω, Y T ω ^ 2 ∂P) atTop (𝓝 (v : ℝ)) := by
    have hmse := (prop2_mse_tendsto hk hmean (hX (2 * (k + 1)) (by omega))
      (fun r hr₁ _ ↦ hh r hr₁) hg hb hc hrate).1
    refine hmse.congr fun T ↦ ?_
    have hsq (ω : Ω) : Y T ω ^ 2 = (T : ℝ) *
        ((polyspectralMeanEst T X g ω).re - (polyspectralMean X P g).re) ^ 2 := by
      dsimp only [Y]; rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg T)]
    simp_rw [hsq, integral_const_mul]
  have hcum_lim : ∀ r ≥ 3, Tendsto (fun T ↦ diagCumulant r (Y T) P) atTop (𝓝 0) :=
    fun r hr ↦ tendsto_diagCumulant_sqrt_mul_re_polyspectralMeanEst_zero hr hmean
      (hX (r * (k + 1)) (Nat.mul_pos (by omega) k.succ_pos)) (fun m hm₁ _ ↦ hh m hm₁) g hb
  exact tendstoInDistribution_gaussianReal_of_cumulants v hY_aem hZ hY_int hmean_lim hvar_lim
    hcum_lim

/-- **Theorem 1 (`\label{theo1}`, complex-valued convergence)**:
`√T * (M̂_g(f_k) - M_g(f_k))` converges in distribution on `ℂ` to `(Z : ℂ)` where
`Z ~ N(0, asympVar X P g)`. -/
theorem theo1_complex_clt {k : ℕ} (hk : 1 ≤ k) {Ω Ω' : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ω'] {P : Measure Ω} {P' : Measure Ω'}
    [IsProbabilityMeasure P] [IsProbabilityMeasure P']
    {X : ℤ → Ω → ℝ} {Z : Ω' → ℝ}
    (hmean : IsZeroMean X P)
    (hX : ∀ r : ℕ, 1 ≤ r → IsMomentStationaryUpTo r X P)
    (hh : ∀ r : ℕ, 2 ≤ r → HasAssumptionA r X P)
    {g : (Fin k → ℝ) → ℂ} (hg : IsHermitianWeight g) (hb : IsBoundedOnTorus g)
    (hc : IsAEContinuousOnTorus g) (hrate : HasDiscretizationRate g)
    (hZ : HasLaw Z
      (gaussianReal 0 ⟨asympVar X P g, asympVar_nonneg hk hmean (hX (2 * (k + 1)) (by omega))
        (fun r hr₁ _ ↦ hh r hr₁) hb hc⟩) P') :
    TendstoInDistribution (fun (T : ℕ) ω ↦
        (√(T : ℝ) : ℂ) * (polyspectralMeanEst T X g ω - polyspectralMean X P g))
      atTop (fun ω' ↦ (Z ω' : ℂ)) (fun _ ↦ P) P' := by
  have hre := theo1_re_clt hk hmean hX hh hg hb hc hrate hZ
  have hW_aem (T : ℕ) : AEMeasurable (fun ω ↦ √(T : ℝ) * (polyspectralMeanEst T X g ω).im) P :=
    (Complex.imCLM.comp_memLp' (memLp_polyspectralMeanEst (r := 1) le_rfl
      (fun t ↦ (hX (1 * (k + 1)) (by omega)).memLp t) T g)).const_smul
      √(T : ℝ) |>.aestronglyMeasurable.aemeasurable
  have him : ∀ ε > 0, Tendsto (fun T : ℕ ↦
      P.real {ω | ε ≤ dist (√(T : ℝ) * (polyspectralMeanEst T X g ω).im) 0}) atTop (𝓝 0) :=
    fun ε hε ↦ by
      simpa [Real.dist_eq, sub_zero] using
        tendsto_measureReal_abs_im_sqrt_polyspectralMeanEst hmean (hX (2 * (k + 1)) (by omega))
          (fun m hm₁ _ ↦ hh m hm₁) hg hb hε
  have hjoint := hre.continuous_comp_prodMk_of_tendsto_measure_dist_ge
    (g := fun p : ℝ × ℝ ↦ (p.1 : ℂ) + (p.2 : ℂ) * I)
    ((Complex.continuous_ofReal.comp continuous_fst).add
      ((Complex.continuous_ofReal.comp continuous_snd).mul continuous_const))
    hW_aem him
  have heq_lhs : (fun (T : ℕ) (ω : Ω) ↦
      ((√(T : ℝ) * ((polyspectralMeanEst T X g ω).re - (polyspectralMean X P g).re) : ℝ) : ℂ) +
        ((√(T : ℝ) * (polyspectralMeanEst T X g ω).im : ℝ) : ℂ) * I) =
      fun (T : ℕ) ω ↦ (√(T : ℝ) : ℂ) * (polyspectralMeanEst T X g ω - polyspectralMean X P g) := by
    ext T ω
    apply Complex.ext
    · simp
    · simp [polyspectralMean_im_eq_zero X P hg]
  have heq_rhs : (fun ω' : Ω' ↦ ((Z ω' : ℝ) : ℂ) + ((0 : ℝ) : ℂ) * I) =
      fun ω' ↦ (Z ω' : ℂ) := by
    ext ω'; simp
  rwa [heq_lhs, heq_rhs] at hjoint

/-- Real asymptotic covariance matrix `(Re V_{g_i, g_j})_{i,j ∈ ι}` for a finite family of weights
`g : ι → (Fin k → ℝ) → ℂ`. -/
noncomputable def asympCovMatrix {ι : Type*} {k : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (X : ℤ → Ω → ℝ) (P : Measure Ω) (g : ι → (Fin k → ℝ) → ℂ) : Matrix ι ι ℝ :=
  Matrix.of fun i j ↦ (asympCov X P (g i) (g j)).re

theorem asympCovMatrix_def {ι : Type*} {k : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (X : ℤ → Ω → ℝ) (P : Measure Ω) (g : ι → (Fin k → ℝ) → ℂ) :
    asympCovMatrix X P g = Matrix.of fun i j ↦ (asympCov X P (g i) (g j)).re := rfl

theorem asympCovMatrix_apply {ι : Type*} {k : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (X : ℤ → Ω → ℝ) (P : Measure Ω) (g : ι → (Fin k → ℝ) → ℂ) (i j : ι) :
    asympCovMatrix X P g i j = (asympCov X P (g i) (g j)).re := rfl

private lemma asympCov_lincomb_re {ι : Type*} [Fintype ι] {k : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : ℤ → Ω → ℝ}
    (hh1 : ∀ r : ℕ, 1 ≤ r → r ≤ 2 * k + 1 → HasCumulantFirstMoment r X P)
    {g : ι → (Fin k → ℝ) → ℂ} (hb : ∀ i, IsBoundedOnTorus (g i))
    (hc : ∀ i, IsAEContinuousOnTorus (g i)) (u : ι → ℝ) :
    (asympCov X P (fun θ ↦ ∑ i, (u i : ℂ) * g i θ)
        (fun θ ↦ ∑ i, (u i : ℂ) * g i θ)).re =
      u ⬝ᵥ (asympCovMatrix X P g).mulVec u := by
  have hh' : ∀ r : ℕ, 1 ≤ r → r ≤ k + k + 1 → HasCumulantFirstMoment r X P := fun r hr₁ hr₂ ↦
    hh1 r hr₁ (by omega)
  have hsm_b (i : ι) : IsBoundedOnTorus (fun θ ↦ (u i : ℂ) * g i θ) := (hb i).smul _
  have hsm_c (i : ι) : IsAEContinuousOnTorus (fun θ ↦ (u i : ℂ) * g i θ) := (hc i).smul _
  rw [asympCov_sum_left hh' Finset.univ (fun i _ ↦ hsm_b i) (fun i _ ↦ hsm_c i)
    (IsBoundedOnTorus.sum Finset.univ fun i _ ↦ hsm_b i)
    (IsAEContinuousOnTorus.sum Finset.univ fun i _ ↦ hsm_c i)]
  simp_rw [asympCov_sum_right hh' Finset.univ (hsm_b _) (hsm_c _)
      (fun j _ ↦ hsm_b j) (fun j _ ↦ hsm_c j),
    asympCov_smul_left, asympCov_smul_right, Complex.conj_ofReal, Complex.re_sum]
  simp only [dotProduct, Matrix.mulVec, asympCovMatrix_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [show (u i : ℂ) * ((u j : ℂ) * asympCov X P (g i) (g j)) =
      ((u i * u j : ℝ) : ℂ) * asympCov X P (g i) (g j) by push_cast; ring,
    Complex.re_ofReal_mul]
  ring

/-- Positive semidefiniteness of `asympCovMatrix X P g` under Proposition 2 regularity. -/
theorem posSemidef_asympCovMatrix {ι : Type*} [Finite ι] {k : ℕ} (hk : 1 ≤ k)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℤ → Ω → ℝ} (hmean : IsZeroMean X P)
    (hX : IsMomentStationaryUpTo (2 * (k + 1)) X P)
    (hh : ∀ r : ℕ, 2 ≤ r → r ≤ 2 * (k + 1) → HasAssumptionA r X P)
    {g : ι → (Fin k → ℝ) → ℂ} (hg : ∀ i, IsHermitianWeight (g i))
    (hb : ∀ i, IsBoundedOnTorus (g i)) (hc : ∀ i, IsAEContinuousOnTorus (g i)) :
    (asympCovMatrix X P g).PosSemidef := by
  have := Fintype.ofFinite ι
  have hh1 : ∀ r : ℕ, 1 ≤ r → r ≤ 2 * k + 1 → HasCumulantFirstMoment r X P := fun r hr₁ hr₂ ↦
    (hasAssumptionA_succ_iff r X P).mp (hh (r + 1) (by omega) (by omega))
  have hX' : IsMomentStationaryUpTo (k + k + 2) X P := by
    rw [show k + k + 2 = 2 * (k + 1) by ring]; exact hX
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun u ↦ ?_
  · ext i j
    rw [Matrix.conjTranspose_apply, star_trivial, asympCovMatrix_apply, asympCovMatrix_apply]
    exact congrArg Complex.re
      (asympCov_symm X P hX' (fun r hr₁ hr₂ ↦ hh1 r hr₁ (by omega)) (hg j) (hg i)
        (hb j) (hc j) (hb i) (hc i))
  · let gu : (Fin k → ℝ) → ℂ := fun θ ↦ ∑ i : ι, (u i : ℂ) * g i θ
    have hgu_b : IsBoundedOnTorus gu :=
      IsBoundedOnTorus.sum Finset.univ fun i _ ↦ (hb i).smul _
    have hgu_c : IsAEContinuousOnTorus gu :=
      IsAEContinuousOnTorus.sum Finset.univ fun i _ ↦ (hc i).smul _
    rw [star_trivial, ← asympCov_lincomb_re hh1 hb hc u]
    exact asympVar_nonneg hk hmean hX hh hgu_b hgu_c

/-- **Corollary 2 (`\label{covCorr}`, real vector CLT)**: for a finite family of Hermitian bounded
a.e.-continuous weights `g : ι → (Fin k → ℝ) → ℂ` satisfying `\eqref{eq:g-cond}`, the scaled
real vector `√T · (Re M̂_{g_i}(f_k) - Re M_{g_i}(f_k))` converges in distribution to
`multivariateGaussian 0 (asympCovMatrix X P g)`. -/
theorem covCorr_re_clt {ι : Type*} [Fintype ι] [DecidableEq ι] {k : ℕ} (hk : 1 ≤ k)
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} {P' : Measure Ω'} [IsProbabilityMeasure P] [IsProbabilityMeasure P']
    {X : ℤ → Ω → ℝ} {Z : Ω' → EuclideanSpace ℝ ι}
    (hmean : IsZeroMean X P)
    (hX : ∀ r : ℕ, 1 ≤ r → IsMomentStationaryUpTo r X P)
    (hh : ∀ r : ℕ, 2 ≤ r → HasAssumptionA r X P)
    {g : ι → (Fin k → ℝ) → ℂ} (hg : ∀ i, IsHermitianWeight (g i))
    (hb : ∀ i, IsBoundedOnTorus (g i)) (hc : ∀ i, IsAEContinuousOnTorus (g i))
    (hrate : ∀ i, HasDiscretizationRate (g i))
    (hZ : HasLaw Z (multivariateGaussian 0 (asympCovMatrix X P g)) P') :
    TendstoInDistribution (fun (T : ℕ) ω ↦ WithLp.toLp 2 fun i : ι ↦
        √(T : ℝ) * ((polyspectralMeanEst T X (g i) ω).re - (polyspectralMean X P (g i)).re))
      atTop Z (fun _ ↦ P) P' := by
  have hS : (asympCovMatrix X P g).PosSemidef := posSemidef_asympCovMatrix hk hmean
    (hX (2 * (k + 1)) (by omega)) (fun r hr₁ _ ↦ hh r hr₁) hg hb hc
  have hY_aem (T : ℕ) : AEMeasurable (fun ω ↦ WithLp.toLp 2 fun i : ι ↦
      √(T : ℝ) * ((polyspectralMeanEst T X (g i) ω).re - (polyspectralMean X P (g i)).re)) P :=
    (PiLp.continuous_toLp 2 fun _ : ι ↦ ℝ).measurable.comp_aemeasurable <|
      aemeasurable_pi_iff.mpr fun i ↦
        ((Complex.reCLM.comp_memLp' (memLp_polyspectralMeanEst (r := 1) le_rfl
          (fun t ↦ (hX (1 * (k + 1)) (by omega)).memLp t) T (g i))).sub
          (memLp_const _)).const_smul √(T : ℝ) |>.aestronglyMeasurable.aemeasurable
  rw [tendstoInDistribution_multivariateGaussian_iff hS hY_aem hZ]
  intro u
  let gu : (Fin k → ℝ) → ℂ := fun θ ↦ ∑ i : ι, (u.ofLp i : ℂ) * g i θ
  have hgu_herm : IsHermitianWeight gu :=
    IsHermitianWeight.sum Finset.univ fun i _ ↦ (hg i).smul_real _
  have hgu_b : IsBoundedOnTorus gu :=
    IsBoundedOnTorus.sum Finset.univ fun i _ ↦ (hb i).smul _
  have hgu_c : IsAEContinuousOnTorus gu :=
    IsAEContinuousOnTorus.sum Finset.univ fun i _ ↦ (hc i).smul _
  have hgu_rate : HasDiscretizationRate gu :=
    HasDiscretizationRate.sum Finset.univ (fun i _ ↦ (hb i).smul _) (fun i _ ↦ (hc i).smul _)
      (fun i _ ↦ (hrate i).smul _)
  have hh1 : ∀ r : ℕ, 1 ≤ r → r ≤ 2 * k + 1 → HasCumulantFirstMoment r X P := fun r hr₁ _ ↦
    (hasAssumptionA_succ_iff r X P).mp (hh (r + 1) (by omega))
  have hsum_k : Summable fun h' : Fin k → ℤ ↦ |autocumulant X P h'| :=
    summable_abs_autocumulant_of_hasCumulantFirstMoment
      (hh1 k hk (by omega))
  have hvar_eq : asympVar X P gu = u.ofLp ⬝ᵥ (asympCovMatrix X P g).mulVec u.ofLp := by
    rw [asympVar_def]; exact asympCov_lincomb_re hh1 hb hc u.ofLp
  let vu : ℝ≥0 := NNReal.mk (u.ofLp ⬝ᵥ (asympCovMatrix X P g).mulVec u.ofLp)
    (hS.dotProduct_mulVec_nonneg u.ofLp)
  have hZ_proj : HasLaw (id : ℝ → ℝ)
      (gaussianReal 0 ⟨asympVar X P gu, asympVar_nonneg hk hmean (hX (2 * (k + 1)) (by omega))
        (fun r hr₁ _ ↦ hh r hr₁) hgu_b hgu_c⟩)
      (gaussianReal 0 vu) := by
    have hv_eq : (⟨asympVar X P gu, asympVar_nonneg hk hmean (hX (2 * (k + 1)) (by omega))
        (fun r hr₁ _ ↦ hh r hr₁) hgu_b hgu_c⟩ : ℝ≥0) = vu :=
      Subtype.ext hvar_eq
    exact hv_eq ▸ HasLaw.id
  have h1d := theo1_re_clt hk hmean hX hh hgu_herm hgu_b hgu_c hgu_rate hZ_proj
  have hinner_eq (T : ℕ) (ω : Ω) :
      ⟪WithLp.toLp 2 fun i : ι ↦
          √(T : ℝ) * ((polyspectralMeanEst T X (g i) ω).re - (polyspectralMean X P (g i)).re),
        u⟫ =
      √(T : ℝ) * ((polyspectralMeanEst T X gu ω).re - (polyspectralMean X P gu).re) := by
    have hMhat : polyspectralMeanEst T X gu ω =
        ∑ i : ι, (u.ofLp i : ℂ) * polyspectralMeanEst T X (g i) ω := by
      dsimp only [gu]
      rw [polyspectralMeanEst_sum]
      exact Finset.sum_congr rfl fun i _ ↦ polyspectralMeanEst_smul X (u.ofLp i : ℂ) (g i) ω
    have hM : polyspectralMean X P gu = ∑ i : ι, (u.ofLp i : ℂ) * polyspectralMean X P (g i) := by
      dsimp only [gu]
      rw [polyspectralMean_sum Finset.univ X P hsum_k (fun i _ ↦ (hb i).smul _)
          (fun i _ ↦ (hc i).smul _)]
      exact Finset.sum_congr rfl fun i _ ↦ polyspectralMean_smul X P (u.ofLp i : ℂ) (g i)
    rw [PiLp.inner_apply, hMhat, hM, Complex.re_sum, Complex.re_sum,
      ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [RCLike.inner_apply, conj_trivial, Complex.re_ofReal_mul]
    ring
  simpa only [inner_zero_left, hinner_eq] using h1d

/-- **Corollary 2 (`\label{covCorr}`, complex-valued vector CLT)**:
`√T * (M̂_{g_i}(f_k) - M_{g_i}(f_k))` converges in distribution on `ι → ℂ` to `(Z : ι → ℂ)`
where `Z ~ N(0, asympCovMatrix X P g)`. -/
theorem covCorr_complex_clt {ι : Type*} [Fintype ι] [DecidableEq ι] {k : ℕ} (hk : 1 ≤ k)
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} {P' : Measure Ω'} [IsProbabilityMeasure P] [IsProbabilityMeasure P']
    {X : ℤ → Ω → ℝ} {Z : Ω' → EuclideanSpace ℝ ι}
    (hmean : IsZeroMean X P)
    (hX : ∀ r : ℕ, 1 ≤ r → IsMomentStationaryUpTo r X P)
    (hh : ∀ r : ℕ, 2 ≤ r → HasAssumptionA r X P)
    {g : ι → (Fin k → ℝ) → ℂ} (hg : ∀ i, IsHermitianWeight (g i))
    (hb : ∀ i, IsBoundedOnTorus (g i)) (hc : ∀ i, IsAEContinuousOnTorus (g i))
    (hrate : ∀ i, HasDiscretizationRate (g i))
    (hZ : HasLaw Z (multivariateGaussian 0 (asympCovMatrix X P g)) P') :
    TendstoInDistribution (fun (T : ℕ) ω i ↦
        (√(T : ℝ) : ℂ) * (polyspectralMeanEst T X (g i) ω - polyspectralMean X P (g i)))
      atTop (fun ω' i ↦ (Z ω' i : ℂ)) (fun _ ↦ P) P' := by
  have hre := covCorr_re_clt hk hmean hX hh hg hb hc hrate hZ
  let W (T : ℕ) (ω : Ω) : EuclideanSpace ℝ ι :=
    WithLp.toLp 2 fun i : ι ↦ √(T : ℝ) * (polyspectralMeanEst T X (g i) ω).im
  have hW_aem (T : ℕ) : AEMeasurable (W T) P :=
    (PiLp.continuous_toLp 2 fun _ : ι ↦ ℝ).measurable.comp_aemeasurable <|
      aemeasurable_pi_iff.mpr fun i ↦
        (Complex.imCLM.comp_memLp' (memLp_polyspectralMeanEst (r := 1) le_rfl
          (fun t ↦ (hX (1 * (k + 1)) (by omega)).memLp t) T (g i))).const_smul
          √(T : ℝ) |>.aestronglyMeasurable.aemeasurable
  have him : ∀ ε > 0, Tendsto (fun T : ℕ ↦ P.real {ω | ε ≤ dist (W T ω) 0}) atTop (𝓝 0) := by
    intro ε hε
    let nι : ℕ := Fintype.card ι + 1
    let δ : ℝ := ε / (nι : ℝ)
    have hδ : 0 < δ := div_pos hε (Nat.cast_pos.mpr (Nat.succ_pos _))
    have hsum_lim :
        Tendsto (fun T : ℕ ↦ ∑ i : ι, P.real {ω | δ ≤ |(W T ω).ofLp i|}) atTop (𝓝 0) := by
      have h0 : Tendsto (fun T : ℕ ↦
          ∑ i : ι, P.real {ω | δ ≤ |√(T : ℝ) * (polyspectralMeanEst T X (g i) ω).im|})
          atTop (𝓝 0) := by
        simpa using tendsto_finsetSum Finset.univ fun i _ ↦
          tendsto_measureReal_abs_im_sqrt_polyspectralMeanEst hmean (hX (2 * (k + 1)) (by omega))
            (fun m hm₁ _ ↦ hh m hm₁) (hg i) (hb i) hδ
      exact h0.congr fun T ↦ Finset.sum_congr rfl fun i _ ↦ rfl
    refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun T ↦ ?_) hsum_lim
    have hsub : {ω : Ω | ε ≤ dist (W T ω) 0} ⊆ ⋃ i : ι, {ω : Ω | δ ≤ |(W T ω).ofLp i|} :=
      fun ω hω ↦ by
        change ε ≤ dist (W T ω) 0 at hω
        rw [dist_zero_right] at hω
        by_contra hnot
        simp only [Set.mem_iUnion, Set.mem_ofPred_eq, not_exists, not_le] at hnot
        have hnorm : ‖W T ω‖ < ε := by
          rw [EuclideanSpace.norm_eq]
          have hsum_lt : ∑ i : ι, ‖(W T ω).ofLp i‖ ^ 2 < ε ^ 2 := by
            have h1 : ∑ i : ι, ‖(W T ω).ofLp i‖ ^ 2 ≤ (Fintype.card ι : ℝ) * δ ^ 2 := by
              calc ∑ i : ι, ‖(W T ω).ofLp i‖ ^ 2
                  ≤ ∑ _ : ι, δ ^ 2 := Finset.sum_le_sum fun i _ ↦ by
                    rw [Real.norm_eq_abs]
                    exact sq_le_sq' (by linarith [abs_nonneg ((W T ω).ofLp i), hnot i])
                      (hnot i).le
                _ = (Fintype.card ι : ℝ) * δ ^ 2 := by simp
            refine h1.trans_lt ?_
            have hn_pos : (0 : ℝ) < (nι : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos _)
            have hc_lt : (Fintype.card ι : ℝ) < (nι : ℝ) ^ 2 := by
              dsimp only [nι]; push_cast
              nlinarith [Nat.cast_nonneg (α := ℝ) (Fintype.card ι)]
            have hdiv_lt : (Fintype.card ι : ℝ) / (nι : ℝ) ^ 2 < 1 :=
              (div_lt_one (sq_pos_of_pos hn_pos)).mpr hc_lt
            calc (Fintype.card ι : ℝ) * δ ^ 2
                = ((Fintype.card ι : ℝ) / (nι : ℝ) ^ 2) * ε ^ 2 := by dsimp [δ]; ring
              _ < 1 * ε ^ 2 := mul_lt_mul_of_pos_right hdiv_lt (sq_pos_of_pos hε)
              _ = ε ^ 2 := one_mul _
          exact Real.sqrt_lt' hε |>.mpr hsum_lt
        exact not_le_of_gt hnorm hω
    exact (measureReal_mono hsub).trans (measureReal_iUnion_fintype_le _)
  let F : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι → (ι → ℂ) :=
    fun p i ↦ (p.1 i : ℂ) + (p.2 i : ℂ) * I
  have hF_cont : Continuous F := continuous_pi fun i ↦
    (Complex.continuous_ofReal.comp ((EuclideanSpace.proj i).continuous.comp continuous_fst)).add
      ((Complex.continuous_ofReal.comp
        ((EuclideanSpace.proj i).continuous.comp continuous_snd)).mul continuous_const)
  have hjoint := hre.continuous_comp_prodMk_of_tendsto_measure_dist_ge hF_cont hW_aem him
  have heq_lhs : (fun (T : ℕ) (ω : Ω) i ↦
      ((√(T : ℝ) * ((polyspectralMeanEst T X (g i) ω).re -
        (polyspectralMean X P (g i)).re) : ℝ) : ℂ) +
        ((√(T : ℝ) * (polyspectralMeanEst T X (g i) ω).im : ℝ) : ℂ) * I) =
      fun (T : ℕ) ω i ↦ (√(T : ℝ) : ℂ) *
        (polyspectralMeanEst T X (g i) ω - polyspectralMean X P (g i)) := by
    ext T ω i
    apply Complex.ext
    · simp
    · simp [polyspectralMean_im_eq_zero X P (hg i)]
  have heq_rhs : (fun (ω' : Ω') (i : ι) ↦
      ((Z ω' i : ℝ) : ℂ) + (((0 : EuclideanSpace ℝ ι) i : ℝ) : ℂ) * I) =
      fun ω' i ↦ (Z ω' i : ℂ) := by
    ext ω' i; simp [PiLp.zero_apply]
  simpa only [F, W, heq_lhs, heq_rhs] using hjoint

end AsymptoticNormality

end Papers.arxiv_2410_15187
