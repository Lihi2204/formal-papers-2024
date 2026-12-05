module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas A. Courtade, Max Fathi, "Stability
   of the Poincaré–Korn Inequality", arXiv:2405.01441, https://arxiv.org/abs/2405.01441, DOI:
   https://doi.org/10.1007/s00205-025-02127-7. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2405_01441.PoincareKorn

import Mathlib.Analysis.Calculus.ParametricIntegral
import TauCeti.Probability.Distributions.Gaussian.IntegrationByParts
import TauCeti.Probability.Distributions.Gaussian.Moments
import TauCeti.Probability.Distributions.Gaussian.Poincare
import TauCeti.Probability.Moments.Variance

/-!
# Mehler Semigroup, Gaussian Integration by Parts, and Time Differentiation

Multivariate Gaussian polynomial integrability, coordinatewise integration by parts, the first-order
Gaussian Poincaré inequality, and $C^1$/time-differentiation properties of the trigonometric Mehler
averaging operator $(P_\theta h)(x) = \int_E h(\cos\theta\,x + \sin\theta\,y)\,d\gamma(y)$,
supporting the sharp Gaussian Poincaré--Korn inequality in Thomas A. Courtade and Max Fathi,
*Stability of the Poincaré--Korn inequality* (`arXiv:2405.01441v1`,
`main.tex`), proved under standard Lean axioms.

## Main declarations

- Gaussian moment and coordinate IBP helpers:
  `Papers.arxiv_2405_01441.integrable_norm_pow_gaussian`,
  `Papers.arxiv_2405_01441.integrable_of_poly_bound_stdGaussian`,
  `Papers.arxiv_2405_01441.memLp_two_of_poly_bound_stdGaussian`,
  `Papers.arxiv_2405_01441.integral_inner_mul_eq_integral_fderiv_stdGaussian`,
  `Papers.arxiv_2405_01441.variance_le_sum_fderiv_sq_stdGaussian`.
- Mehler averaging operator and regularity:
  `Papers.arxiv_2405_01441.mehlerAvg`,
  `Papers.arxiv_2405_01441.measurePreserving_mehlerFst`,
  `Papers.arxiv_2405_01441.integral_mehlerAvg`,
  `Papers.arxiv_2405_01441.hasFDerivAt_mehlerAvg`,
  `Papers.arxiv_2405_01441.contDiff_one_mehlerAvg`,
  `Papers.arxiv_2405_01441.mehlerDeriv`,
  `Papers.arxiv_2405_01441.mehlerSq_outer_deriv`.

## Source correspondence

- Section 1 (`main.tex` lines 105--110, Proposition 1 Part A): standard Gaussian spectral-gap
  prerequisites for $C_{PK}(\gamma) = 1$.

## Formalization Notes

See `Papers/arxiv_2405_01441/PoincareKorn.lean` and `README.md#formalization-notes`.
-/

public section

noncomputable section

namespace Papers.arxiv_2405_01441

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ContDiff ENNReal InnerProductSpace NNReal RealInnerProductSpace

/-! ### 1. Gaussian Polynomial Integrability and Coordinatewise Integration by Parts -/

section GaussianMomentsAndIBP

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Polynomial norm powers $x \mapsto \|x\|^k$ are integrable under `stdGaussian E`. -/
theorem integrable_norm_pow_gaussian (k : ℕ) :
    Integrable (fun x : E ↦ ‖x‖ ^ k) (stdGaussian E) := by
  rcases eq_or_ne k 0 with rfl | hk
  · simp
  · have hmem : MemLp (id : E → E) (k : ℝ≥0∞) (stdGaussian E) :=
      IsGaussian.memLp_id (stdGaussian E) k (ENNReal.natCast_ne_top k)
    have hk0 : (k : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr hk
    have hint := (integrable_norm_rpow_iff aestronglyMeasurable_id hk0
      (ENNReal.natCast_ne_top k)).mpr hmem
    simpa [ENNReal.toReal_natCast] using hint

/-- Any `stdGaussian E`-a.e. strongly measurable scalar function with polynomial growth
$|f(x)| \le C(1 + \|x\|^k)$ is integrable under `stdGaussian E`. -/
theorem integrable_of_poly_bound_stdGaussian {f : E → ℝ}
    (hf : AEStronglyMeasurable f (stdGaussian E)) {C : ℝ} {k : ℕ}
    (hbd : ∀ x : E, |f x| ≤ C * (1 + ‖x‖ ^ k)) :
    Integrable f (stdGaussian E) := by
  refine (((integrable_const (1 : ℝ)).add (integrable_norm_pow_gaussian (E := E) k)).const_mul
    (max C 0)).mono' hf (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_eq_abs]
  have h1 : 0 ≤ 1 + ‖x‖ ^ k := by positivity
  exact (hbd x).trans (mul_le_mul_of_nonneg_right (le_max_left C 0) h1)

/-- Any `stdGaussian E`-a.e. strongly measurable vector-valued function with polynomial growth
$\|f(x)\| \le C(1 + \|x\|^k)$ belongs to $L^2(\mathrm{stdGaussian}\ E)$. -/
theorem memLp_two_of_poly_bound_stdGaussian {F : Type*} [NormedAddCommGroup F] {f : E → F}
    (hf : AEStronglyMeasurable f (stdGaussian E)) {C : ℝ} {k : ℕ}
    (hbd : ∀ x : E, ‖f x‖ ≤ C * (1 + ‖x‖ ^ k)) :
    MemLp f 2 (stdGaussian E) := by
  refine (memLp_two_iff_integrable_sq_norm hf).mpr ?_
  have hC0 : 0 ≤ max C 0 := le_max_right C 0
  refine integrable_of_poly_bound_stdGaussian (C := 2 * (max C 0) ^ 2) (k := 2 * k)
    (hf.norm.pow 2) fun x ↦ ?_
  rw [abs_of_nonneg (sq_nonneg _)]
  have hx : 0 ≤ ‖x‖ ^ k := pow_nonneg (norm_nonneg x) k
  have hbd' : ‖f x‖ ≤ max C 0 * (1 + ‖x‖ ^ k) :=
    (hbd x).trans (mul_le_mul_of_nonneg_right (le_max_left C 0) (by positivity))
  have hsq1 : ‖f x‖ ^ 2 ≤ (max C 0 * (1 + ‖x‖ ^ k)) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hbd' 2
  have hsq2 : (1 + ‖x‖ ^ k) ^ 2 ≤ 2 * (1 + ‖x‖ ^ (2 * k)) := by
    have hmul : ‖x‖ ^ (2 * k) = (‖x‖ ^ k) ^ 2 := by rw [pow_mul']
    rw [hmul]
    nlinarith [sq_nonneg (‖x‖ ^ k - 1)]
  calc ‖f x‖ ^ 2 ≤ (max C 0) ^ 2 * (1 + ‖x‖ ^ k) ^ 2 := by
        simpa [mul_pow] using hsq1
    _ ≤ (max C 0) ^ 2 * (2 * (1 + ‖x‖ ^ (2 * k))) :=
        mul_le_mul_of_nonneg_left hsq2 (sq_nonneg _)
    _ = 2 * (max C 0) ^ 2 * (1 + ‖x‖ ^ (2 * k)) := by ring

/-- Multivariate Gaussian integration by parts along the $i$-th standard orthonormal basis vector:
$\int \langle x, e_i\rangle h(x)\,d\gamma = \int D h(x)(e_i)\,d\gamma$. -/
theorem integral_inner_mul_eq_integral_fderiv_stdGaussian
    {h : E → ℝ} (hh : ContDiff ℝ 1 h) (i : Fin (Module.finrank ℝ E))
    (hxh : Integrable (fun x ↦ ⟪x, stdOrthonormalBasis ℝ E i⟫_ℝ * h x) (stdGaussian E))
    (hdh : Integrable (fun x ↦ fderiv ℝ h x (stdOrthonormalBasis ℝ E i)) (stdGaussian E)) :
    ∫ x, ⟪x, stdOrthonormalBasis ℝ E i⟫_ℝ * h x ∂stdGaussian E =
      ∫ x, fderiv ℝ h x (stdOrthonormalBasis ℝ E i) ∂stdGaussian E := by
  rcases eq_or_ne (Module.finrank ℝ E) 0 with hd | hd
  · exact Fin.elim0 (hd ▸ i)
  · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hd
    let b : OrthonormalBasis (Fin (m + 1)) ℝ E :=
      (stdOrthonormalBasis ℝ E).reindex (finCongr hm)
    let i' : Fin (m + 1) := finCongr hm i
    have hbi : b i' = stdOrthonormalBasis ℝ E i := by simp [b, i']
    rw [← hbi] at hxh hdh ⊢
    let φ : (Fin (m + 1) → ℝ) → E := fun y ↦ ∑ j, y j • b j
    have hφ_emb : MeasurableEmbedding φ := by
      let hφ_homeo : (Fin (m + 1) → ℝ) ≃ₜ E :=
        (WithLp.linearEquiv 2 ℝ (Fin (m + 1) → ℝ)).symm.toContinuousLinearEquiv.toHomeomorph.trans
          b.repr.symm.toHomeomorph
      have hφ_eq : φ = hφ_homeo := by
        ext y; apply b.repr.injective; ext j
        simp [φ, hφ_homeo, Pi.single_apply]
      rw [hφ_eq]
      exact hφ_homeo.measurableEmbedding
    let μg : Measure (Fin (m + 1) → ℝ) := Measure.pi fun _ ↦ gaussianReal 0 1
    have hγ_eq : stdGaussian E = μg.map φ := stdGaussian_eq_map_pi_orthonormalBasis b
    have hinner_φ (y : Fin (m + 1) → ℝ) : ⟪φ y, b i'⟫_ℝ = y i' := by
      simp only [φ, sum_inner, inner_smul_left, RCLike.conj_to_real]
      rw [Finset.sum_eq_single i']
      · simp [b.orthonormal.1 i']
      · intro j _ hj; simp [b.orthonormal.2 hj]
      · intro hi; exact (hi (Finset.mem_univ i')).elim
    have hint_l : Integrable (fun y ↦ y i' * h (φ y)) μg := by
      have h1 : Integrable (fun y ↦ ⟪φ y, b i'⟫_ℝ * h (φ y)) μg :=
        (hφ_emb.integrable_map_iff (g := fun x ↦ ⟪x, b i'⟫_ℝ * h x)).mp (hγ_eq ▸ hxh)
      simpa [hinner_φ] using h1
    have hint_r : Integrable (fun y ↦ fderiv ℝ h (φ y) (b i')) μg :=
      (hφ_emb.integrable_map_iff (g := fun x ↦ fderiv ℝ h x (b i'))).mp (hγ_eq ▸ hdh)
    have hlhs_eq :
        ∫ x, ⟪x, b i'⟫_ℝ * h x ∂stdGaussian E = ∫ y, y i' * h (φ y) ∂μg := by
      rw [hγ_eq, hφ_emb.integral_map]
      simp_rw [hinner_φ]
    have hrhs_eq :
        ∫ x, fderiv ℝ h x (b i') ∂stdGaussian E = ∫ y, fderiv ℝ h (φ y) (b i') ∂μg := by
      rw [hγ_eq, hφ_emb.integral_map]
    rw [hlhs_eq, hrhs_eq]
    let μr : Measure (Fin m → ℝ) := Measure.pi fun _ ↦ gaussianReal 0 1
    let inv := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) i').symm
    have hmp : MeasurePreserving inv ((gaussianReal 0 1).prod μr) μg :=
      (measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ gaussianReal 0 1) i').symm
    have hint_l' : Integrable (fun p : ℝ × (Fin m → ℝ) ↦ inv p i' * h (φ (inv p)))
        ((gaussianReal 0 1).prod μr) :=
      (hmp.integrable_comp_emb inv.measurableEmbedding).mpr hint_l
    have hint_r' : Integrable (fun p : ℝ × (Fin m → ℝ) ↦ fderiv ℝ h (φ (inv p)) (b i'))
        ((gaussianReal 0 1).prod μr) :=
      (hmp.integrable_comp_emb inv.measurableEmbedding).mpr hint_r
    rw [← hmp.integral_comp' (g := fun y ↦ y i' * h (φ y)),
      ← hmp.integral_comp' (g := fun y ↦ fderiv ℝ h (φ y) (b i')),
      integral_prod_symm _ hint_l', integral_prod_symm _ hint_r']
    refine integral_congr_ae ?_
    filter_upwards [hint_l'.prod_left_ae, hint_r'.prod_left_ae] with z hzl hzr
    let h1d : ℝ → ℝ := fun t ↦ h (φ (i'.insertNth t z))
    have hlin (t s : ℝ) : φ (i'.insertNth s z) = φ (i'.insertNth t z) + (s - t) • b i' := by
      refine eq_add_of_sub_eq' ?_
      simp only [φ, ← Finset.sum_sub_distrib, ← sub_smul]
      rw [Finset.sum_eq_single i']
      · simp
      · intro j _ hji
        obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hji
        simp [Fin.insertNth_apply_succAbove]
      · intro hi; exact absurd (Finset.mem_univ i') hi
    have hderiv (t : ℝ) : HasDerivAt h1d (fderiv ℝ h (φ (i'.insertNth t z)) (b i')) t := by
      have hupd : HasDerivAt (fun s : ℝ ↦ φ (i'.insertNth s z)) (b i') t := by
        rw [funext (hlin t)]
        simpa using ((hasDerivAt_id t).sub_const t |>.smul_const (b i')).const_add
          (φ (i'.insertNth t z))
      exact ((hh.differentiable one_ne_zero _).hasFDerivAt).comp_hasDerivAt t hupd
    have hh_diff : Differentiable ℝ h1d := fun t ↦ (hderiv t).differentiableAt
    have hzl' : Integrable (fun t : ℝ ↦ t * h1d t) (gaussianReal 0 1) := by
      simpa [inv, h1d, Fin.insertNth_apply_same] using hzl
    have hzr' : Integrable (deriv h1d) (gaussianReal 0 1) := by
      refine hzr.congr (ae_of_all _ fun t ↦ ?_)
      simp [inv, (hderiv t).deriv]
    simpa [inv, h1d, fun t ↦ (hderiv t).deriv, Fin.insertNth_apply_same] using
      TauCeti.Probability.integral_mul_eq_integral_deriv_gaussianReal h1d hh_diff hzl' hzr'

/-- Coordinate-form Gaussian Poincaré inequality for bounded $C^1$ scalar functions with bounded
derivative on `E`: $\mathrm{Var}_\gamma(g) \le \sum_j \int (D g(x) e_j)^2\,d\gamma$. -/
theorem variance_le_sum_fderiv_sq_stdGaussian
    {g : E → ℝ} (hg : ContDiff ℝ 1 g) {A B : ℝ}
    (hA : ∀ x : E, |g x| ≤ A) (hB : ∀ x : E, ‖fderiv ℝ g x‖ ≤ B) :
    variance g (stdGaussian E) ≤
      ∑ j : Fin (Module.finrank ℝ E),
        ∫ x, (fderiv ℝ g x (stdOrthonormalBasis ℝ E j)) ^ 2 ∂stdGaussian E := by
  let b := stdOrthonormalBasis ℝ E
  let φ : (Fin (Module.finrank ℝ E) → ℝ) → E := fun y ↦ ∑ j, y j • b j
  have hφ_cd : ContDiff ℝ 1 φ := by fun_prop
  have hφ_fderiv (y v : Fin (Module.finrank ℝ E) → ℝ) : fderiv ℝ φ y v = φ v := by
    let φL : (Fin (Module.finrank ℝ E) → ℝ) →L[ℝ] E :=
      ∑ j, (ContinuousLinearMap.proj j).smulRight (b j)
    have heq : φ = φL := by ext z; simp [φ, φL]
    rw [heq, φL.fderiv]
  let gπ : (Fin (Module.finrank ℝ E) → ℝ) → ℝ := fun y ↦ g (φ y)
  have hgπ : ContDiff ℝ 1 gπ := hg.comp hφ_cd
  have hderiv_single (y : Fin (Module.finrank ℝ E) → ℝ) (j : Fin (Module.finrank ℝ E)) :
      fderiv ℝ gπ y (Pi.single j 1) = fderiv ℝ g (φ y) (b j) := by
    change fderiv ℝ (g ∘ φ) y (Pi.single j 1) = _
    rw [fderiv_comp y (hg.differentiable one_ne_zero _) (hφ_cd.differentiable one_ne_zero _),
      ContinuousLinearMap.comp_apply, hφ_fderiv]
    have hsingle : φ (Pi.single j 1) = b j := by simp [φ]
    rw [hsingle]
  have hdb : ∃ B', ∀ y j, |fderiv ℝ gπ y (Pi.single j 1)| ≤ B' := by
    refine ⟨max B 0, fun y j ↦ ?_⟩
    rw [hderiv_single]
    calc |fderiv ℝ g (φ y) (b j)|
        ≤ ‖fderiv ℝ g (φ y)‖ * ‖b j‖ := (fderiv ℝ g (φ y)).le_opNorm (b j)
      _ = ‖fderiv ℝ g (φ y)‖ := by rw [b.orthonormal.1 j, mul_one]
      _ ≤ max B 0 := (hB (φ y)).trans (le_max_left B 0)
  have hpi := TauCeti.Probability.variance_le_sum_integral_fderiv_sq_pi hgπ
    ⟨A, fun y ↦ hA (φ y)⟩ hdb
  have hγ_eq : stdGaussian E = (Measure.pi fun _ ↦ gaussianReal 0 1).map φ :=
    stdGaussian_eq_map_pi_orthonormalBasis b
  have hvar_eq : variance g (stdGaussian E) =
      variance gπ (Measure.pi fun _ ↦ gaussianReal 0 1) := by
    rw [hγ_eq, variance_map hg.continuous.aemeasurable hφ_cd.continuous.aemeasurable]
    rfl
  rw [hvar_eq]
  refine hpi.trans (le_of_eq (Finset.sum_congr rfl fun j _ ↦ ?_))
  have hcont_j : Continuous fun x : E ↦ (fderiv ℝ g x (b j)) ^ 2 :=
    (((hg.continuous_fderiv one_ne_zero).clm_apply continuous_const).pow 2)
  rw [hγ_eq, integral_map hφ_cd.continuous.measurable.aemeasurable hcont_j.aestronglyMeasurable]
  exact integral_congr_ae (ae_of_all _ fun y ↦ by dsimp only; rw [hderiv_single])

end GaussianMomentsAndIBP

/-! ### 2. Shared Derivative and Trigonometric Combination Bounds -/

section TrigAndDerivativeBounds

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Triangle bound `‖a • x + b • y‖ ≤ ‖x‖ + ‖y‖` whenever `|a| ≤ 1` and `|b| ≤ 1`. -/
theorem norm_smul_add_smul_le {a b : ℝ} (ha : |a| ≤ 1) (hb : |b| ≤ 1) (x y : E) :
    ‖a • x + b • y‖ ≤ ‖x‖ + ‖y‖ := by
  calc ‖a • x + b • y‖ ≤ ‖a • x‖ + ‖b • y‖ := norm_add_le _ _
    _ = |a| * ‖x‖ + |b| * ‖y‖ := by simp [norm_smul]
    _ ≤ 1 * ‖x‖ + 1 * ‖y‖ := by gcongr
    _ = ‖x‖ + ‖y‖ := by ring

/-- Pointwise bound on `|T e|` when `‖T‖ ≤ B` and `‖e‖ = 1`. -/
theorem abs_clm_unit_le {T : E →L[ℝ] ℝ} {B : ℝ} (hT : ‖T‖ ≤ B) {e : E} (he : ‖e‖ = 1) :
    |T e| ≤ B := by
  calc |T e| ≤ ‖T‖ * ‖e‖ := T.le_opNorm e
    _ = ‖T‖ := by rw [he, mul_one]
    _ ≤ B := hT

/-- Pointwise bound on `|T v e|` for a bilinear operator `T : E →L[ℝ] E →L[ℝ] ℝ` when `‖T‖ ≤ B`
and `‖e‖ = 1`. -/
theorem abs_clm2_apply_unit_le {T : E →L[ℝ] E →L[ℝ] ℝ} {B : ℝ} (hT : ‖T‖ ≤ B) (v : E)
    {e : E} (he : ‖e‖ = 1) :
    |T v e| ≤ B * ‖v‖ := by
  have hB0 : 0 ≤ B := (norm_nonneg T).trans hT
  calc |T v e| ≤ ‖T v‖ * ‖e‖ := (T v).le_opNorm e
    _ ≤ (‖T‖ * ‖v‖) * ‖e‖ := mul_le_mul_of_nonneg_right (T.le_opNorm v) (norm_nonneg e)
    _ = ‖T‖ * ‖v‖ := by rw [he, mul_one]
    _ ≤ B * ‖v‖ := mul_le_mul_of_nonneg_right hT (norm_nonneg v)

end TrigAndDerivativeBounds

/-! ### 3. Trigonometric Mehler Averaging Operator and Time Derivative -/

section MehlerDefs

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E]

/-- Trigonometric Mehler averaging operator
$(P_\theta h)(x) = \int_E h(\cos\theta\,x + \sin\theta\,y)\,d\gamma(y)$. -/
def mehlerAvg (h : E → ℝ) (θ : ℝ) (x : E) : ℝ :=
  ∫ y, h (Real.cos θ • x + Real.sin θ • y) ∂stdGaussian E

/-- Definitional unfolding of `mehlerAvg`. -/
theorem mehlerAvg_def (h : E → ℝ) (θ : ℝ) (x : E) :
    mehlerAvg h θ x = ∫ y, h (Real.cos θ • x + Real.sin θ • y) ∂stdGaussian E := by
  rfl

/-- At $\theta = 0$, `mehlerAvg` reduces to the identity: `mehlerAvg h 0 x = h x`. -/
theorem mehlerAvg_zero (h : E → ℝ) (x : E) : mehlerAvg h 0 x = h x := by
  simp [mehlerAvg]

/-- At $\theta = \pi / 2$, `mehlerAvg` evaluates to the Gaussian mean $\int h\,d\gamma$. -/
theorem mehlerAvg_pi_div_two (h : E → ℝ) (x : E) :
    mehlerAvg h (Real.pi / 2) x = ∫ y, h y ∂stdGaussian E := by
  simp [mehlerAvg]

/-- Time-derivative integrand of `mehlerAvg h t x`:
$\int_E D h(\cos t\,x + \sin t\,y)(-\sin t\,x + \cos t\,y)\,d\gamma(y)$. -/
def mehlerDeriv (h : E → ℝ) (t : ℝ) (x : E) : ℝ :=
  ∫ y, fderiv ℝ h (Real.cos t • x + Real.sin t • y)
    (-Real.sin t • x + Real.cos t • y) ∂stdGaussian E

/-- Definitional unfolding of `mehlerDeriv`. -/
theorem mehlerDeriv_def (h : E → ℝ) (t : ℝ) (x : E) :
    mehlerDeriv h t x =
      ∫ y, fderiv ℝ h (Real.cos t • x + Real.sin t • y)
        (-Real.sin t • x + Real.cos t • y) ∂stdGaussian E := by
  rfl

end MehlerDefs

section MehlerSemigroup

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Rotational invariance of `stdGaussian E × stdGaussian E` under
$(x, y) \mapsto \cos\theta\,x + \sin\theta\,y$. -/
theorem measurePreserving_mehlerFst (θ : ℝ) :
    MeasurePreserving (fun p : E × E ↦ Real.cos θ • p.1 + Real.sin θ • p.2)
      ((stdGaussian E).prod (stdGaussian E)) (stdGaussian E) := by
  have hrot_map :
      ((stdGaussian E).prod (stdGaussian E)).map (ContinuousLinearMap.rotation θ) =
        (stdGaussian E).prod (stdGaussian E) :=
    IsGaussian.map_rotation_eq_self integral_id_stdGaussian θ
  have hrot : MeasurePreserving (ContinuousLinearMap.rotation θ)
      ((stdGaussian E).prod (stdGaussian E)) ((stdGaussian E).prod (stdGaussian E)) :=
    ⟨(ContinuousLinearMap.rotation θ).continuous.measurable, hrot_map⟩
  have hcomp : (fun p : E × E ↦ Real.cos θ • p.1 + Real.sin θ • p.2) =
      Prod.fst ∘ ContinuousLinearMap.rotation θ := by
    ext p
    simp [ContinuousLinearMap.rotation_apply]
  rw [hcomp]
  exact (measurePreserving_fst (μ := stdGaussian E) (ν := stdGaussian E)).comp hrot

/-- `stdGaussian E`-stationarity of `mehlerAvg`:
$\int (P_\theta h)(x)\,d\gamma(x) = \int h(x)\,d\gamma(x)$. -/
theorem integral_mehlerAvg {h : E → ℝ} (hh : Integrable h (stdGaussian E)) (θ : ℝ) :
    ∫ x, mehlerAvg h θ x ∂stdGaussian E = ∫ x, h x ∂stdGaussian E := by
  have hmp := measurePreserving_mehlerFst (E := E) θ
  have hprod : Integrable (fun p : E × E ↦ h (Real.cos θ • p.1 + Real.sin θ • p.2))
      ((stdGaussian E).prod (stdGaussian E)) :=
    hmp.integrable_comp_of_integrable hh
  rw [← hmp.hasLaw.integral_comp hh.aestronglyMeasurable, Function.comp_def,
    integral_prod _ hprod]
  rfl

private lemma integrable_mehler_kernel {h : E → ℝ} (hh : Continuous h)
    {A₀ A₁ : ℝ} (hA : ∀ z : E, |h z| ≤ A₀ + A₁ * ‖z‖) (t : ℝ) (x : E) :
    Integrable (fun y ↦ h (Real.cos t • x + Real.sin t • y)) (stdGaussian E) := by
  let A₀' : ℝ := max A₀ 0
  let A₁' : ℝ := max A₁ 0
  have hA₀'_nn : 0 ≤ A₀' := le_max_right A₀ 0
  have hA₁'_nn : 0 ≤ A₁' := le_max_right A₁ 0
  refine integrable_of_poly_bound_stdGaussian (C := A₀' + A₁' * ‖x‖ + A₁') (k := 1)
    (by fun_prop) fun y ↦ ?_
  have hcs := norm_smul_add_smul_le (Real.abs_cos_le_one t) (Real.abs_sin_le_one t) x y
  have h1 : A₀ + A₁ * ‖Real.cos t • x + Real.sin t • y‖ ≤
      A₀' + A₁' * ‖Real.cos t • x + Real.sin t • y‖ :=
    add_le_add (le_max_left A₀ 0)
      (mul_le_mul_of_nonneg_right (le_max_left A₁ 0) (norm_nonneg _))
  have h2 : A₁' * ‖Real.cos t • x + Real.sin t • y‖ ≤ A₁' * (‖x‖ + ‖y‖) :=
    mul_le_mul_of_nonneg_left hcs hA₁'_nn
  have h3 : A₀' + A₁' * (‖x‖ + ‖y‖) ≤ (A₀' + A₁' * ‖x‖ + A₁') * (1 + ‖y‖) := by
    linarith [mul_nonneg hA₀'_nn (norm_nonneg y),
      mul_nonneg (mul_nonneg hA₁'_nn (norm_nonneg x)) (norm_nonneg y), hA₁'_nn]
  rw [pow_one]
  exact ((hA _).trans h1).trans (by linarith)

/-- Spatial Fréchet differentiability of `mehlerAvg h θ` for $C^1$ functions with linear growth
and bounded derivative. -/
theorem hasFDerivAt_mehlerAvg {h : E → ℝ} (hh : ContDiff ℝ 1 h)
    {A₀ A₁ B₀ : ℝ} (hA : ∀ x : E, |h x| ≤ A₀ + A₁ * ‖x‖)
    (hB : ∀ x : E, ‖fderiv ℝ h x‖ ≤ B₀) (θ : ℝ) (x₀ : E) :
    HasFDerivAt (mehlerAvg h θ)
      (Real.cos θ • ∫ y, fderiv ℝ h (Real.cos θ • x₀ + Real.sin θ • y) ∂stdGaussian E) x₀ := by
  have hB0 : 0 ≤ B₀ := (norm_nonneg (fderiv ℝ h 0)).trans (hB 0)
  let F : E → E → ℝ := fun x y ↦ h (Real.cos θ • x + Real.sin θ • y)
  let F' : E → E → (E →L[ℝ] ℝ) :=
    fun x y ↦ Real.cos θ • fderiv ℝ h (Real.cos θ • x + Real.sin θ • y)
  have hdf_cont : Continuous (fderiv ℝ h) := hh.continuous_fderiv one_ne_zero
  have hderiv := hasFDerivAt_integral_of_dominated_of_fderiv_le
    (F := F) (F' := F') (x₀ := x₀) (s := Set.univ) (bound := fun _ ↦ B₀)
    Filter.univ_mem
    (Eventually.of_forall fun x ↦ (by fun_prop : Continuous (F x)).aestronglyMeasurable)
    (integrable_mehler_kernel hh.continuous hA θ x₀)
    (by fun_prop : Continuous (F' x₀)).aestronglyMeasurable
    (ae_of_all _ fun y x _ ↦ by
      dsimp [F']
      rw [norm_smul, Real.norm_eq_abs]
      calc |Real.cos θ| * ‖fderiv ℝ h (Real.cos θ • x + Real.sin θ • y)‖
          ≤ 1 * B₀ := mul_le_mul (Real.abs_cos_le_one θ) (hB _) (norm_nonneg _) zero_le_one
        _ = B₀ := one_mul B₀)
    (integrable_const B₀)
    (ae_of_all _ fun y x _ ↦ by
      have hlin : HasFDerivAt (fun z : E ↦ Real.cos θ • z + Real.sin θ • y)
          (Real.cos θ • ContinuousLinearMap.id ℝ E) x := by
        simpa using ((ContinuousLinearMap.id ℝ E).hasFDerivAt.const_smul (Real.cos θ)).add_const
          (Real.sin θ • y)
      refine ((hh.differentiable one_ne_zero _).hasFDerivAt.comp x hlin).congr_fderiv ?_
      ext v
      simp [F'])
  have hF_eq : (fun x ↦ ∫ y, F x y ∂stdGaussian E) = mehlerAvg h θ := rfl
  have hF'_eq : (∫ y, F' x₀ y ∂stdGaussian E) =
      Real.cos θ • ∫ y, fderiv ℝ h (Real.cos θ • x₀ + Real.sin θ • y) ∂stdGaussian E := by
    dsimp only [F']
    exact integral_smul (Real.cos θ) _
  rwa [hF_eq, hF'_eq] at hderiv

/-- Continuous differentiability of `mehlerAvg h θ` under linear growth and bounded derivative. -/
theorem contDiff_one_mehlerAvg {h : E → ℝ} (hh : ContDiff ℝ 1 h)
    {A₀ A₁ B₀ : ℝ} (hA : ∀ x : E, |h x| ≤ A₀ + A₁ * ‖x‖)
    (hB : ∀ x : E, ‖fderiv ℝ h x‖ ≤ B₀) (θ : ℝ) :
    ContDiff ℝ 1 (mehlerAvg h θ) := by
  rw [contDiff_one_iff_fderiv]
  refine ⟨fun x ↦ (hasFDerivAt_mehlerAvg hh hA hB θ x).differentiableAt, ?_⟩
  have hfd_eq : fderiv ℝ (mehlerAvg h θ) =
      fun x ↦ Real.cos θ • ∫ y, fderiv ℝ h (Real.cos θ • x + Real.sin θ • y) ∂stdGaussian E :=
    funext fun x ↦ (hasFDerivAt_mehlerAvg hh hA hB θ x).fderiv
  rw [hfd_eq]
  have hdf_cont : Continuous (fderiv ℝ h) := hh.continuous_fderiv one_ne_zero
  refine Continuous.const_smul ?_ (Real.cos θ)
  refine continuous_of_dominated (bound := fun _ ↦ B₀)
    (fun x ↦ (by fun_prop : Continuous _).aestronglyMeasurable)
    (fun x ↦ ae_of_all _ fun y ↦ hB _)
    (integrable_const B₀)
    (ae_of_all _ fun y ↦ by fun_prop)

/-- Continuity of `mehlerAvg h θ` for bounded continuous functions. -/
theorem continuous_mehlerAvg_of_bounded {h : E → ℝ} (hh : Continuous h)
    {B : ℝ} (hB : ∀ x : E, |h x| ≤ B) (θ : ℝ) :
    Continuous (mehlerAvg h θ) := by
  refine continuous_of_dominated (bound := fun _ ↦ B)
    (fun x ↦ (by fun_prop : Continuous _).aestronglyMeasurable)
    (fun x ↦ ae_of_all _ fun y ↦ by rw [Real.norm_eq_abs]; exact hB _)
    (integrable_const B)
    (ae_of_all _ fun y ↦ by fun_prop)

/-- Uniform bound on `mehlerAvg h θ` for bounded continuous functions. -/
theorem abs_mehlerAvg_le_of_bounded {h : E → ℝ} (hh : Continuous h)
    {B : ℝ} (hB : ∀ x : E, |h x| ≤ B) (θ : ℝ) (x : E) :
    |mehlerAvg h θ x| ≤ B := by
  calc |mehlerAvg h θ x|
      ≤ ∫ y, |h (Real.cos θ • x + Real.sin θ • y)| ∂stdGaussian E := by
          simpa only [mehlerAvg, Real.norm_eq_abs] using
            norm_integral_le_integral_norm fun y ↦ h (Real.cos θ • x + Real.sin θ • y)
    _ ≤ ∫ _, B ∂stdGaussian E :=
          integral_mono (Integrable.of_bound (by fun_prop : Continuous _).aestronglyMeasurable B
            (ae_of_all _ fun y ↦ by rw [Real.norm_eq_abs, abs_abs]; exact hB _))
            (integrable_const B) fun y ↦ hB _
    _ = B := by simp

/-- Linear growth bound on `mehlerAvg h t x` when `|h z| ≤ A₀ + A₁ * ‖z‖`. -/
theorem abs_mehlerAvg_le_of_linear_bound {h : E → ℝ} (hh : Continuous h)
    {A₀ A₁ : ℝ} (hA : ∀ z : E, |h z| ≤ A₀ + A₁ * ‖z‖) (t : ℝ) (x : E) :
    |mehlerAvg h t x| ≤
      max A₀ 0 + max A₁ 0 * ‖x‖ + max A₁ 0 * ∫ y : E, ‖y‖ ∂stdGaussian E := by
  let γ := stdGaussian E
  let A₀' : ℝ := max A₀ 0
  let A₁' : ℝ := max A₁ 0
  have hA₁'_nn : 0 ≤ A₁' := le_max_right A₁ 0
  have hnorm_int : Integrable (fun y : E ↦ ‖y‖) γ := by
    simpa using integrable_norm_pow_gaussian (E := E) 1
  have hpt (y : E) : |h (Real.cos t • x + Real.sin t • y)| ≤ A₀' + A₁' * ‖x‖ + A₁' * ‖y‖ := by
    have hcs := norm_smul_add_smul_le (Real.abs_cos_le_one t) (Real.abs_sin_le_one t) x y
    have h1 : A₀ + A₁ * ‖Real.cos t • x + Real.sin t • y‖ ≤
        A₀' + A₁' * ‖Real.cos t • x + Real.sin t • y‖ :=
      add_le_add (le_max_left A₀ 0)
        (mul_le_mul_of_nonneg_right (le_max_left A₁ 0) (norm_nonneg _))
    have h2 : A₁' * ‖Real.cos t • x + Real.sin t • y‖ ≤ A₁' * (‖x‖ + ‖y‖) :=
      mul_le_mul_of_nonneg_left hcs hA₁'_nn
    exact ((hA _).trans h1).trans (by linarith)
  have hint : Integrable (fun y ↦ h (Real.cos t • x + Real.sin t • y)) γ :=
    integrable_mehler_kernel hh hA t x
  calc |mehlerAvg h t x|
      ≤ ∫ y, |h (Real.cos t • x + Real.sin t • y)| ∂γ := by
          simpa [mehlerAvg, Real.norm_eq_abs] using
            norm_integral_le_integral_norm fun y ↦ h (Real.cos t • x + Real.sin t • y)
    _ ≤ ∫ y, (A₀' + A₁' * ‖x‖ + A₁' * ‖y‖) ∂γ :=
          integral_mono hint.abs
            ((integrable_const (A₀' + A₁' * ‖x‖)).add (hnorm_int.const_mul A₁')) hpt
    _ = A₀' + A₁' * ‖x‖ + A₁' * ∫ y : E, ‖y‖ ∂γ := by
          rw [integral_add (integrable_const _) (hnorm_int.const_mul A₁'),
            integral_const, integral_const_mul]
          simp [γ]

/-- Differentiation under the Gaussian integral of $\theta \mapsto \int (P_\theta h)^2\,d\gamma$. -/
theorem mehlerSq_outer_deriv {h : E → ℝ} (hh : ContDiff ℝ 2 h)
    {A₀ A₁ B₀ : ℝ} (hA : ∀ x : E, |h x| ≤ A₀ + A₁ * ‖x‖)
    (hB₀ : ∀ x : E, ‖fderiv ℝ h x‖ ≤ B₀) (θ : ℝ) :
    HasDerivAt (fun t ↦ ∫ x, (mehlerAvg h t x) ^ 2 ∂stdGaussian E)
      (∫ x, 2 * mehlerAvg h θ x * mehlerDeriv h θ x ∂stdGaussian E) θ := by
  let γ := stdGaussian E
  have hB0 : 0 ≤ B₀ := (norm_nonneg (fderiv ℝ h 0)).trans (hB₀ 0)
  have hh1 : ContDiff ℝ 1 h := hh.of_le (by norm_num)
  let A₀' : ℝ := max A₀ 0
  let A₁' : ℝ := max A₁ 0
  have hA₀'_nn : 0 ≤ A₀' := le_max_right A₀ 0
  have hA₁'_nn : 0 ≤ A₁' := le_max_right A₁ 0
  let M₁ : ℝ := ∫ y : E, ‖y‖ ∂γ
  have hM₁_nn : 0 ≤ M₁ := integral_nonneg fun _ ↦ norm_nonneg _
  have hnorm_int : Integrable (fun y : E ↦ ‖y‖) γ := by
    simpa using integrable_norm_pow_gaussian (E := E) 1
  have hP_bd (t : ℝ) (x : E) : |mehlerAvg h t x| ≤ A₀' + A₁' * ‖x‖ + A₁' * M₁ :=
    abs_mehlerAvg_le_of_linear_bound hh1.continuous hA t x
  let P' : ℝ → E → ℝ := mehlerDeriv h
  have hdf_cont : Continuous (fderiv ℝ h) := hh1.continuous_fderiv one_ne_zero
  have hker_bd (s : ℝ) (x y : E) :
      |fderiv ℝ h (Real.cos s • x + Real.sin s • y) (-Real.sin s • x + Real.cos s • y)| ≤
        B₀ * (‖x‖ + ‖y‖) := by
    have hsin : |-Real.sin s| ≤ 1 := by rw [abs_neg]; exact Real.abs_sin_le_one s
    have hw := norm_smul_add_smul_le hsin (Real.abs_cos_le_one s) x y
    calc |fderiv ℝ h (Real.cos s • x + Real.sin s • y) (-Real.sin s • x + Real.cos s • y)|
        ≤ ‖fderiv ℝ h (Real.cos s • x + Real.sin s • y)‖ *
            ‖-Real.sin s • x + Real.cos s • y‖ := (fderiv ℝ h _).le_opNorm _
      _ ≤ B₀ * (‖x‖ + ‖y‖) := mul_le_mul (hB₀ _) hw (norm_nonneg _) hB0
  have hint_ker (t : ℝ) (x : E) :
      Integrable (fun y ↦
        fderiv ℝ h (Real.cos t • x + Real.sin t • y) (-Real.sin t • x + Real.cos t • y)) γ := by
    refine (((integrable_const ‖x‖).add hnorm_int).const_mul B₀).mono'
      (by fun_prop : Continuous _).aestronglyMeasurable (ae_of_all _ fun y ↦ ?_)
    rw [Real.norm_eq_abs]
    exact hker_bd t x y
  have hP_deriv (t : ℝ) (x : E) : HasDerivAt (fun s ↦ mehlerAvg h s x) (P' t x) t := by
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := fun s y ↦ h (Real.cos s • x + Real.sin s • y))
      (F' := fun s y ↦
        fderiv ℝ h (Real.cos s • x + Real.sin s • y) (-Real.sin s • x + Real.cos s • y))
      (x₀ := t) (s := Set.univ) (bound := fun y ↦ B₀ * (‖x‖ + ‖y‖)) Filter.univ_mem
      (Eventually.of_forall fun s ↦ (by fun_prop : Continuous _).aestronglyMeasurable)
      (integrable_mehler_kernel hh1.continuous hA t x)
      (by fun_prop : Continuous _).aestronglyMeasurable
      (ae_of_all _ fun y s _ ↦ by rw [Real.norm_eq_abs]; exact hker_bd s x y)
      (((integrable_const ‖x‖).add hnorm_int).const_mul B₀)
      (ae_of_all _ fun y s _ ↦ by
        have h1 : HasDerivAt (fun s : ℝ ↦ Real.cos s • x + Real.sin s • y)
            (-Real.sin s • x + Real.cos s • y) s :=
          ((Real.hasDerivAt_cos s).smul_const x).add ((Real.hasDerivAt_sin s).smul_const y)
        exact (hh1.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt s h1)).2
  have hP'_bd (t : ℝ) (x : E) : |P' t x| ≤ B₀ * (‖x‖ + M₁) := by
    calc |P' t x|
        ≤ ∫ y, |fderiv ℝ h (Real.cos t • x + Real.sin t • y)
            (-Real.sin t • x + Real.cos t • y)| ∂γ := by
            simpa [P', mehlerDeriv, Real.norm_eq_abs] using
              norm_integral_le_integral_norm fun y ↦
                fderiv ℝ h (Real.cos t • x + Real.sin t • y) (-Real.sin t • x + Real.cos t • y)
      _ ≤ ∫ y, B₀ * (‖x‖ + ‖y‖) ∂γ :=
            integral_mono (hint_ker t x).abs
              (((integrable_const ‖x‖).add hnorm_int).const_mul B₀) (hker_bd t x)
      _ = B₀ * (‖x‖ + M₁) := by
            rw [integral_const_mul, integral_add (integrable_const _) hnorm_int, integral_const]
            simp [γ, M₁]
  have hP'_meas (t : ℝ) : AEStronglyMeasurable (P' t) γ := by
    have hcont2 : Continuous fun p : E × E ↦
        fderiv ℝ h (Real.cos t • p.1 + Real.sin t • p.2)
          (-Real.sin t • p.1 + Real.cos t • p.2) := by fun_prop
    exact hcont2.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable
  have hP_cont (t : ℝ) : Continuous (mehlerAvg h t) :=
    (contDiff_one_mehlerAvg hh1 hA hB₀ t).continuous
  let C₂ : ℝ := 4 * (A₀' + A₁' * M₁ + A₁') * (B₀ * M₁ + B₀) + 2
  have hsq_bd (t : ℝ) (x : E) : |2 * mehlerAvg h t x * P' t x| ≤ C₂ * (1 + ‖x‖ ^ 2) := by
    have h1 := hP_bd t x
    have h2 := hP'_bd t x
    have hx := norm_nonneg x
    have hAM_nn : 0 ≤ A₁' * M₁ := mul_nonneg hA₁'_nn hM₁_nn
    have hb1 : A₀' + A₁' * ‖x‖ + A₁' * M₁ ≤ (A₀' + A₁' * M₁ + A₁') * (1 + ‖x‖) := by
      nlinarith [hA₀'_nn, hA₁'_nn, hAM_nn]
    have hb2 : B₀ * (‖x‖ + M₁) ≤ (B₀ * M₁ + B₀) * (1 + ‖x‖) := by
      nlinarith [hB0, hM₁_nn, mul_nonneg (mul_nonneg hB0 hM₁_nn) hx]
    have hb3 : (1 + ‖x‖) * (1 + ‖x‖) ≤ 2 * (1 + ‖x‖ ^ 2) := by
      nlinarith [sq_nonneg (‖x‖ - 1)]
    rw [abs_mul, abs_mul, abs_of_pos zero_lt_two]
    calc 2 * |mehlerAvg h t x| * |P' t x|
        ≤ 2 * ((A₀' + A₁' * ‖x‖ + A₁' * M₁) * (B₀ * (‖x‖ + M₁))) := by
          calc _ = 2 * (|mehlerAvg h t x| * |P' t x|) := by ring
            _ ≤ _ := mul_le_mul_of_nonneg_left
                (mul_le_mul h1 h2 (abs_nonneg _) (by positivity)) zero_le_two
      _ ≤ 2 * (((A₀' + A₁' * M₁ + A₁') * (1 + ‖x‖)) * ((B₀ * M₁ + B₀) * (1 + ‖x‖))) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul hb1 hb2 (by positivity) (by positivity)) zero_le_two
      _ = 2 * ((A₀' + A₁' * M₁ + A₁') * (B₀ * M₁ + B₀)) * ((1 + ‖x‖) * (1 + ‖x‖)) := by ring
      _ ≤ 2 * ((A₀' + A₁' * M₁ + A₁') * (B₀ * M₁ + B₀)) * (2 * (1 + ‖x‖ ^ 2)) :=
          mul_le_mul_of_nonneg_left hb3 (by positivity)
      _ ≤ C₂ * (1 + ‖x‖ ^ 2) := by dsimp only [C₂]; nlinarith [sq_nonneg ‖x‖]
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun t x ↦ (mehlerAvg h t x) ^ 2)
    (F' := fun t x ↦ 2 * mehlerAvg h t x * mehlerDeriv h t x)
    (x₀ := θ) (s := Set.univ) (bound := fun x ↦ C₂ * (1 + ‖x‖ ^ 2)) Filter.univ_mem
    (Eventually.of_forall fun t ↦ ((hP_cont t).pow 2).aestronglyMeasurable)
    (integrable_of_poly_bound_stdGaussian (C := 2 * (A₀' + A₁' * M₁ + A₁') ^ 2 + 1) (k := 2)
      ((hP_cont θ).pow 2).aestronglyMeasurable fun x ↦ by
        rw [abs_of_nonneg (sq_nonneg _)]
        have h1 := hP_bd θ x
        have hx := norm_nonneg x
        have hAM_nn : 0 ≤ A₁' * M₁ := mul_nonneg hA₁'_nn hM₁_nn
        have hb1 : A₀' + A₁' * ‖x‖ + A₁' * M₁ ≤ (A₀' + A₁' * M₁ + A₁') * (1 + ‖x‖) := by
          nlinarith [hA₀'_nn, hA₁'_nn, hAM_nn]
        have hb2 : (1 + ‖x‖) ^ 2 ≤ 2 * (1 + ‖x‖ ^ 2) := by
          nlinarith [sq_nonneg (‖x‖ - 1)]
        have hsq1 : (mehlerAvg h θ x) ^ 2 ≤ ((A₀' + A₁' * M₁ + A₁') * (1 + ‖x‖)) ^ 2 := by
          calc (mehlerAvg h θ x) ^ 2 = |mehlerAvg h θ x| ^ 2 := (sq_abs _).symm
            _ ≤ ((A₀' + A₁' * M₁ + A₁') * (1 + ‖x‖)) ^ 2 :=
                pow_le_pow_left₀ (abs_nonneg _) (h1.trans hb1) 2
        have hK_nn : 0 ≤ (A₀' + A₁' * M₁ + A₁') ^ 2 := sq_nonneg _
        nlinarith [sq_nonneg ‖x‖])
    ((aestronglyMeasurable_const.mul (hP_cont θ).aestronglyMeasurable).mul (hP'_meas θ))
    (ae_of_all _ fun x t _ ↦ by rw [Real.norm_eq_abs]; exact hsq_bd t x)
    (((integrable_const (1 : ℝ)).add (integrable_norm_pow_gaussian (E := E) 2)).const_mul C₂)
    (ae_of_all _ fun x t _ ↦ by
      simpa [two_nsmul, mul_assoc] using ((hP_deriv t x).fun_pow 2).congr_deriv (by ring))).2

end MehlerSemigroup

end Papers.arxiv_2405_01441
