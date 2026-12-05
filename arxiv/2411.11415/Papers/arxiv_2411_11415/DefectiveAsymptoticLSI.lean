module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sinho Chewi, Austin J. Stromme, "The
   ballistic limit of the log-Sobolev constant equals the Polyak-{\L}ojasiewicz constant",
   arXiv:2411.11415, https://arxiv.org/abs/2411.11415. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2411_11415.NonAsymptoticLSI
public import Papers.arxiv_2411_11415.Normalizing
public import Papers.arxiv_2411_11415.Poincare
public import Papers.arxiv_2411_11415.Tightening

import PaperLib.Probability.LogSobolev.BakryEmery
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Asymptotic Defective Log-Sobolev Inequality Components (Steps 1–4)

This module formalizes Steps 1–4 of `Theorem~\ref{thm:upper_bound}` (`main.tex:989–1178`) of
Chewi and Stromme (2024, `arXiv:2411.11415`) under standard Lean axioms:

* `exists_symm_hessian_inverse` and `entropy_sq_le_anisotropic_gaussian`: spectral inverse
  $H^{-1}$ of a symmetric positive-definite linear operator $H$ and the anisotropic Gaussian
  logarithmic Sobolev inequality $\mathrm{Ent}_{\gamma_t}(w^2) \le 2 t \int \langle \nabla w,
  H^{-1} \nabla w \rangle\,d\gamma_t$.
* `step1_gaussian_comparison_at_zero` (Step 1): Gaussian comparison inequality for $\mu_t$
  centered at $x_\star = 0$ with $f(0) = 0$.
* `radialCutoffConst`, `radialCutoffConst_nonneg`, `exists_radial_cutoff`, and
  `small_scale_f_le_inner_H_inv_grad` (Step 2): smooth radial cutoff $\zeta$ on $B(0, 2r_0)$
  and second-order small-scale bound on $B(0, 3r_0)$.
* `ibp_cutoff_H_inv_gradient` and `ibp_one_sub_cutoff_gradient` (Step 3): interior $H^{-1}$ and
  exterior $(1 - \zeta)$ Gibbs integration-by-parts identities.
* `integral_norm_gradient_sq_mul_sq_le` (Step 4): bound on $\int \|\nabla f\|^2 u^2\,d\mu_t$ for
  $0 < t < (4 L_1)^{-1}$ under $\Delta f \le L_0 + L_1 \|\nabla f\|^2$.
-/

public section

noncomputable section

open Filter InformationTheory MeasureTheory Metric ProbabilityTheory Real Set TauCeti Topology
open scoped ContDiff ENNReal Gradient InnerProductSpace Laplacian NNReal

namespace Papers.arxiv_2411_11415

section DivergenceAndSpectralInverse

private lemma integrable_fun_add {α : Type*} [MeasurableSpace α] {μ : Measure α} {f g : α → ℝ}
    (hf : Integrable f μ) (hg : Integrable g μ) :
    Integrable (fun x ↦ f x + g x) μ := hf.add hg

private lemma integrable_fun_sub {α : Type*} [MeasurableSpace α] {μ : Measure α} {f g : α → ℝ}
    (hf : Integrable f μ) (hg : Integrable g μ) :
    Integrable (fun x ↦ f x - g x) μ := hf.sub hg

/-- Directional derivative of any $C^1$ compactly supported scalar function integrates to zero
against Lebesgue volume on a finite-dimensional real inner product space. -/
private lemma integral_fderiv_eq_zero_of_hasCompactSupport
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {ψ : E → ℝ} (hψ : ContDiff ℝ 1 ψ) (hψcs : HasCompactSupport ψ) (w : E) :
    ∫ x, fderiv ℝ ψ x w ∂(volume : Measure E) = 0 := by
  have hψ_cont : Continuous ψ := hψ.continuous
  have hψ'_cont : Continuous (fun x ↦ fderiv ℝ ψ x w) :=
    (ContinuousLinearMap.apply ℝ ℝ w).continuous.comp (hψ.continuous_fderiv (by norm_num))
  have hψ'_cs : HasCompactSupport (fun x ↦ fderiv ℝ ψ x w) := hψcs.fderiv_apply ℝ w
  have hibp := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (f := fun _ : E ↦ (1 : ℝ)) (g := ψ) (v := w)
    (by simp :
      Integrable (fun x ↦ fderiv ℝ (fun _ : E ↦ (1 : ℝ)) x w * ψ x) (volume : Measure E))
    (by simpa using hψ'_cont.integrable_of_hasCompactSupport hψ'_cs)
    (by simpa using hψ_cont.integrable_of_hasCompactSupport hψcs)
    (fun _ _ ↦ differentiableAt_const (1 : ℝ))
    (fun x _ ↦ hψ.differentiable (by norm_num) x)
  simpa using hibp

/-- Divergence theorem on `E`: for any $C^1$ compactly supported vector field `V : E → E` and
orthonormal basis `b`, $\int_E \sum_i \langle b_i, D V(x)(b_i)\rangle\,dx = 0$. -/
private lemma integral_div_vectorField_eq_zero
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {n : ℕ} (b : OrthonormalBasis (Fin n) ℝ E)
    {V : E → E} (hV : ContDiff ℝ 1 V) (hVcs : HasCompactSupport V) :
    ∫ x, ∑ i : Fin n, ⟪b i, fderiv ℝ V x (b i)⟫_ℝ ∂(volume : Measure E) = 0 := by
  have hcoord : ∀ i : Fin n,
      ∫ x, ⟪b i, fderiv ℝ V x (b i)⟫_ℝ ∂(volume : Measure E) = 0 := by
    intro i
    let ψ : E → ℝ := fun x ↦ ⟪b i, V x⟫_ℝ
    have hψ : ContDiff ℝ 1 ψ := (innerSL ℝ (b i)).contDiff.comp hV
    have hψcs : HasCompactSupport ψ := hVcs.mono fun x hx hV0 ↦ hx (by simp [ψ, hV0])
    have hfd : ∀ x, fderiv ℝ ψ x (b i) = ⟪b i, fderiv ℝ V x (b i)⟫_ℝ := fun x ↦ by
      have hd := ((innerSL ℝ (b i)).hasFDerivAt (x := V x)).comp x
        (hV.differentiable (by norm_num) x).hasFDerivAt
      change HasFDerivAt ψ _ x at hd
      rw [hd.fderiv]
      simp [innerSL_apply_apply]
    simpa [hfd] using integral_fderiv_eq_zero_of_hasCompactSupport hψ hψcs (b i)
  rw [integral_finsetSum Finset.univ]
  · simp [hcoord]
  · intro i _
    exact ((innerSL ℝ (b i)).continuous.comp
      ((ContinuousLinearMap.apply ℝ E (b i)).continuous.comp
        (hV.continuous_fderiv (by norm_num)))).integrable_of_hasCompactSupport
      ((hVcs.fderiv_apply ℝ (b i)).mono fun x hx h0 ↦ hx (by simp [h0]))

/-- Spectral inverse `H_inv : E →L[ℝ] E` of a symmetric strictly positive-definite operator
`H : E →L[ℝ] E` satisfying `c * ‖v‖ ^ 2 ≤ ⟪v, H v⟫_ℝ` (`0 < c`). -/
theorem exists_symm_hessian_inverse
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {H : E →L[ℝ] E} (hH_symm : H.toLinearMap.IsSymmetric)
    {c : ℝ} (hc : 0 < c) (hH_pos : ∀ v : E, c * ‖v‖ ^ 2 ≤ ⟪v, H v⟫_ℝ) :
    ∃ H_inv : E →L[ℝ] E,
      H_inv.toLinearMap.IsSymmetric ∧
      (∀ v : E, H (H_inv v) = v) ∧
      (∀ v : E, H_inv (H v) = v) ∧
      (∀ v : E, 0 ≤ ⟪v, H_inv v⟫_ℝ) ∧
      (∀ v : E, ⟪v, H_inv v⟫_ℝ ≤ c⁻¹ * ‖v‖ ^ 2) ∧
      ‖H_inv‖ ≤ c⁻¹ ∧
      (∀ (b : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E),
        ∑ i, ⟪b i, H_inv (H (b i))⟫_ℝ = (Module.finrank ℝ E : ℝ)) ∧
      (∀ (b : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E) (M : E →L[ℝ] E),
        ∑ i, ⟪b i, H_inv (M (b i))⟫_ℝ ≤
          (Module.finrank ℝ E : ℝ) + (Module.finrank ℝ E : ℝ) * c⁻¹ * ‖M - H‖) := by
  let n := Module.finrank ℝ E
  have hn : Module.finrank ℝ E = n := rfl
  let b := hH_symm.eigenvectorBasis hn
  let lam := hH_symm.eigenvalues hn
  have hb_eig (i : Fin n) : H (b i) = lam i • b i := by
    dsimp only [b, lam]
    exact hH_symm.apply_eigenvectorBasis hn i
  have hlam_ge : ∀ i : Fin n, c ≤ lam i := fun i ↦ by
    have h1 := hH_pos (b i)
    rw [hb_eig i, inner_smul_right, real_inner_self_eq_norm_sq, b.orthonormal.1 i] at h1
    linarith [show c * 1 ^ 2 = c by ring, show lam i * 1 ^ 2 = lam i by ring]
  have hlam_pos : ∀ i : Fin n, 0 < lam i := fun i ↦ lt_of_lt_of_le hc (hlam_ge i)
  have hinv_le : ∀ i : Fin n, (lam i)⁻¹ ≤ c⁻¹ := fun i ↦ inv_anti₀ hc (hlam_ge i)
  let H_inv : E →L[ℝ] E :=
    ∑ i : Fin n, (lam i)⁻¹ • ((innerSL ℝ (b i)).smulRight (b i))
  have hH_inv_apply (v : E) : H_inv v = ∑ i : Fin n, ((lam i)⁻¹ * ⟪b i, v⟫_ℝ) • b i := by
    simp only [H_inv, sum_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
      innerSL_apply_apply, smul_smul]
  have hH_inv_symm : H_inv.toLinearMap.IsSymmetric := fun u v ↦ by
    simp only [ContinuousLinearMap.coe_coe, hH_inv_apply, inner_sum, sum_inner,
      inner_smul_left, inner_smul_right, conj_trivial]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [real_inner_comm u (b i)]; ring
  have hHH_inv (v : E) : H (H_inv v) = v := by
    rw [hH_inv_apply, map_sum]
    have hterm : ∀ i : Fin n, H (((lam i)⁻¹ * ⟪b i, v⟫_ℝ) • b i) = ⟪b i, v⟫_ℝ • b i := fun i ↦ by
      rw [map_smul, hb_eig i, smul_smul,
        show (lam i)⁻¹ * ⟪b i, v⟫_ℝ * lam i = ((lam i)⁻¹ * lam i) * ⟪b i, v⟫_ℝ by ring,
        inv_mul_cancel₀ (hlam_pos i).ne', one_mul]
    simp_rw [hterm]
    simpa [b.repr_apply_apply] using b.sum_repr v
  have hH_invH (v : E) : H_inv (H v) = v := by
    rw [hH_inv_apply]
    have hterm : ∀ i : Fin n,
        ((lam i)⁻¹ * ⟪b i, H v⟫_ℝ) • b i = ⟪b i, v⟫_ℝ • b i := fun i ↦ by
      have hsym : ⟪b i, H v⟫_ℝ = ⟪H (b i), v⟫_ℝ := (hH_symm (b i) v).symm
      rw [hsym, hb_eig i, inner_smul_left, conj_trivial,
        show (lam i)⁻¹ * (lam i * ⟪b i, v⟫_ℝ) = ((lam i)⁻¹ * lam i) * ⟪b i, v⟫_ℝ by ring,
        inv_mul_cancel₀ (hlam_pos i).ne', one_mul]
    simp_rw [hterm]
    simpa [b.repr_apply_apply] using b.sum_repr v
  have hinner_quad (v : E) : ⟪v, H_inv v⟫_ℝ = ∑ i : Fin n, (lam i)⁻¹ * ⟪b i, v⟫_ℝ ^ 2 := by
    rw [hH_inv_apply, inner_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [inner_smul_right, real_inner_comm v (b i)]; ring
  have hsum_sq (v : E) : ∑ i : Fin n, ⟪b i, v⟫_ℝ ^ 2 = ‖v‖ ^ 2 := by
    have h1 := b.sum_inner_mul_inner v v
    rw [real_inner_self_eq_norm_sq] at h1
    simpa [sq, real_inner_comm] using h1
  have hH_inv_norm : ‖H_inv‖ ≤ c⁻¹ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.mpr hc.le) fun v ↦ ?_
    have hcoord_eq (i : Fin n) :
        ⟪b i, ∑ j : Fin n, ((lam j)⁻¹ * ⟪b j, v⟫_ℝ) • b j⟫_ℝ = (lam i)⁻¹ * ⟪b i, v⟫_ℝ := by
      rw [inner_sum]
      have hsingle : ∀ j ∈ (Finset.univ : Finset (Fin n)),
          ⟪b i, ((lam j)⁻¹ * ⟪b j, v⟫_ℝ) • b j⟫_ℝ =
            if j = i then (lam i)⁻¹ * ⟪b i, v⟫_ℝ else 0 := fun j _ ↦ by
        rw [inner_smul_right]; split_ifs with hji
        · rw [hji, real_inner_self_eq_norm_sq, b.orthonormal.1 i]; ring
        · rw [b.orthonormal.2 (Ne.symm hji)]; ring
      rw [Finset.sum_congr rfl hsingle, Finset.sum_ite_eq' Finset.univ i]; simp
    have hcoord_eq' (i : Fin n) :
        ⟪∑ j : Fin n, ((lam j)⁻¹ * ⟪b j, v⟫_ℝ) • b j, b i⟫_ℝ = (lam i)⁻¹ * ⟪b i, v⟫_ℝ := by
      rw [real_inner_comm, hcoord_eq]
    have hnorm_sq : ‖H_inv v‖ ^ 2 ≤ (c⁻¹ * ‖v‖) ^ 2 := by
      rw [hH_inv_apply]
      have h2 := b.sum_inner_mul_inner (∑ i : Fin n, ((lam i)⁻¹ * ⟪b i, v⟫_ℝ) • b i)
        (∑ i : Fin n, ((lam i)⁻¹ * ⟪b i, v⟫_ℝ) • b i)
      rw [real_inner_self_eq_norm_sq] at h2
      rw [← h2]
      simp_rw [hcoord_eq, hcoord_eq']
      calc ∑ i : Fin n, ((lam i)⁻¹ * ⟪b i, v⟫_ℝ) * ((lam i)⁻¹ * ⟪b i, v⟫_ℝ)
          ≤ ∑ i : Fin n, (c⁻¹) ^ 2 * ⟪b i, v⟫_ℝ ^ 2 := Finset.sum_le_sum fun i _ ↦ by
            have := pow_le_pow_left₀ (inv_nonneg.mpr (hlam_pos i).le) (hinv_le i) 2
            nlinarith [sq_nonneg ⟪b i, v⟫_ℝ]
        _ = (c⁻¹ * ‖v‖) ^ 2 := by rw [← Finset.mul_sum, hsum_sq v]; ring
    exact (abs_le_of_sq_le_sq' hnorm_sq (mul_nonneg (inv_nonneg.mpr hc.le) (norm_nonneg v))).2
  refine ⟨H_inv, hH_inv_symm, hHH_inv, hH_invH,
    fun v ↦ by
      rw [hinner_quad]
      exact Finset.sum_nonneg fun i _ ↦
        mul_nonneg (inv_nonneg.mpr (hlam_pos i).le) (sq_nonneg _),
    fun v ↦ by
      rw [hinner_quad, ← hsum_sq v, Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (hinv_le i) (sq_nonneg _),
    hH_inv_norm,
    fun b' ↦ by simp_rw [hH_invH, real_inner_self_eq_norm_sq, b'.norm_eq_one]; simp,
    fun b' M ↦ ?_⟩
  have htrH : ∑ i : Fin n, ⟪b' i, H_inv (H (b' i))⟫_ℝ = (n : ℝ) := by
    simp_rw [hH_invH, real_inner_self_eq_norm_sq, b'.norm_eq_one]; simp [n]
  have hdiff : ∑ i : Fin n, ⟪b' i, H_inv (M (b' i))⟫_ℝ =
      (∑ i : Fin n, ⟪b' i, H_inv (H (b' i))⟫_ℝ) +
        ∑ i : Fin n, ⟪b' i, H_inv ((M - H) (b' i))⟫_ℝ := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [sub_apply, map_sub, inner_sub_right]; ring
  rw [hdiff, htrH]
  refine add_le_add le_rfl ?_
  calc ∑ i : Fin n, ⟪b' i, H_inv ((M - H) (b' i))⟫_ℝ
      ≤ ∑ _i : Fin n, c⁻¹ * ‖M - H‖ := Finset.sum_le_sum fun i _ ↦ by
        calc ⟪b' i, H_inv ((M - H) (b' i))⟫_ℝ
            ≤ ‖b' i‖ * ‖H_inv ((M - H) (b' i))‖ :=
              (le_abs_self _).trans (abs_real_inner_le_norm _ _)
          _ ≤ 1 * (‖H_inv‖ * ‖(M - H) (b' i)‖) := by
              rw [b'.norm_eq_one]
              exact mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) zero_le_one
          _ ≤ 1 * (c⁻¹ * (‖M - H‖ * ‖b' i‖)) := by
              gcongr; exact ContinuousLinearMap.le_opNorm _ _
          _ = c⁻¹ * ‖M - H‖ := by rw [b'.norm_eq_one]; ring
    _ = (n : ℝ) * c⁻¹ * ‖M - H‖ := by simp [mul_assoc]

end DivergenceAndSpectralInverse

section AnisotropicGaussianComparison

private lemma strongConvexOn_half_norm_sq (n : ℕ) :
    StrongConvexOn (univ : Set (EuclideanSpace ℝ (Fin n))) 1
      (fun y : EuclideanSpace ℝ (Fin n) ↦ (1 / 2 : ℝ) * ‖y‖ ^ 2) := by
  simpa [ContinuousLinearMap.id_apply, real_inner_self_eq_norm_sq] using
    strongConvexOn_half_inner_clm (E := EuclideanSpace ℝ (Fin n))
      (H := ContinuousLinearMap.id ℝ _) (c := 1) fun v ↦ by simp

/-- Anisotropic Gaussian logarithmic Sobolev inequality on `E` for $\gamma_t \propto
\exp(-\frac{1}{2t}\langle x, H x\rangle)$ and $C^2$ compactly supported test functions `w`:
$\mathrm{Ent}_{\gamma_t}(w^2) \le 2 t \int \langle \nabla w, H^{-1} \nabla w \rangle\,d\gamma_t$.
-/
theorem entropy_sq_le_anisotropic_gaussian
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {H H_inv : E →L[ℝ] E} (hH_symm : H.toLinearMap.IsSymmetric)
    {c : ℝ} (hc : 0 < c) (hH_pos : ∀ v : E, c * ‖v‖ ^ 2 ≤ ⟪v, H v⟫_ℝ)
    (hHH_inv : ∀ v : E, H (H_inv v) = v) (_hH_invH : ∀ v : E, H_inv (H v) = v)
    {t : ℝ} (ht : 0 < t)
    {w : E → ℝ} (hw : ContDiff ℝ 2 w) (hwcs : HasCompactSupport w) :
    ((volume : Measure E).tilted (fun x ↦ -(1 / (2 * t)) * ⟪x, H x⟫_ℝ)).entropy
        (fun x ↦ w x ^ 2) ≤
      2 * t * ∫ x, ⟪gradient w x, H_inv (gradient w x)⟫_ℝ
        ∂((volume : Measure E).tilted (fun x ↦ -(1 / (2 * t)) * ⟪x, H x⟫_ℝ)) := by
  let n := Module.finrank ℝ E
  have hn : Module.finrank ℝ E = n := rfl
  let b := hH_symm.eigenvectorBasis hn
  let lam := hH_symm.eigenvalues hn
  have hb_eig (i : Fin n) : H (b i) = lam i • b i := by
    dsimp only [b, lam]
    exact hH_symm.apply_eigenvectorBasis hn i
  have hlam_pos : ∀ i : Fin n, 0 < lam i := fun i ↦ by
    have h1 := hH_pos (b i)
    rw [hb_eig i, inner_smul_right, real_inner_self_eq_norm_sq, b.orthonormal.1 i] at h1
    linarith [show c * 1 ^ 2 = c by ring, show lam i * 1 ^ 2 = lam i by ring]
  let d : Fin n → ℝ := fun i ↦ Real.sqrt (t / lam i)
  have hd_pos : ∀ i : Fin n, 0 < d i := fun i ↦ Real.sqrt_pos.mpr (div_pos ht (hlam_pos i))
  let T : EuclideanSpace ℝ (Fin n) →L[ℝ] E :=
    ∑ i : Fin n, d i • ((EuclideanSpace.proj i).smulRight (b i))
  let T_inv : E →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    ∑ i : Fin n, (d i)⁻¹ • ((innerSL ℝ (b i)).smulRight (EuclideanSpace.single i 1))
  have hT_apply (y : EuclideanSpace ℝ (Fin n)) : T y = ∑ i : Fin n, (d i * y i) • b i := by
    simp only [T, sum_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
      PiLp.proj_apply, smul_smul]
  have hT_inv_coord (x : E) (i : Fin n) : T_inv x i = (d i)⁻¹ * ⟪b i, x⟫_ℝ := by
    have h1 :
        T_inv x = ∑ j : Fin n, ((d j)⁻¹ * ⟪b j, x⟫_ℝ) • EuclideanSpace.single j (1 : ℝ) := by
      simp only [T_inv, sum_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
        innerSL_apply_apply, smul_smul]
    rw [h1, ← PiLp.proj_apply (p := 2) (𝕜 := ℝ) (β := fun _ : Fin n ↦ ℝ) i]
    simp [map_sum, map_smul, PiLp.proj_apply, PiLp.single_apply]
  have hTT_inv (x : E) : T (T_inv x) = x := by
    rw [hT_apply]
    have hterm (i : Fin n) : (d i * T_inv x i) • b i = ⟪b i, x⟫_ℝ • b i := by
      rw [hT_inv_coord, ← mul_assoc, mul_inv_cancel₀ (hd_pos i).ne', one_mul]
    simp_rw [hterm]
    simpa [b.repr_apply_apply] using b.sum_repr x
  have hT_invT (y : EuclideanSpace ℝ (Fin n)) : T_inv (T y) = y := by
    ext i
    rw [hT_inv_coord, hT_apply, inner_sum]
    have hsingle : ∀ j ∈ (Finset.univ : Finset (Fin n)),
        ⟪b i, (d j * y j) • b j⟫_ℝ = if j = i then d i * y i else 0 := fun j _ ↦ by
      rw [inner_smul_right]; split_ifs with hji
      · rw [hji, real_inner_self_eq_norm_sq, b.orthonormal.1 i]; ring
      · rw [b.orthonormal.2 (Ne.symm hji)]; ring
    rw [Finset.sum_congr rfl hsingle, Finset.sum_ite_eq' Finset.univ i]
    simp [(hd_pos i).ne']
  let eT : EuclideanSpace ℝ (Fin n) ≃L[ℝ] E :=
    { toLinearEquiv :=
        { toFun := T, invFun := T_inv, left_inv := hT_invT, right_inv := hTT_inv,
          map_add' := T.map_add, map_smul' := T.map_smul }
      continuous_toFun := T.continuous
      continuous_invFun := T_inv.continuous }
  have hemb : MeasurableEmbedding T := eT.toHomeomorph.measurableEmbedding
  have hquad_T (y : EuclideanSpace ℝ (Fin n)) :
      (1 / (2 * t)) * ⟪T y, H (T y)⟫_ℝ = (1 / 2) * ‖y‖ ^ 2 := by
    rw [hT_apply, map_sum, sum_inner]
    have hterm : ∀ i : Fin n,
        ⟪(d i * y i) • b i, ∑ j : Fin n, H ((d j * y j) • b j)⟫_ℝ = t * y i ^ 2 := fun i ↦ by
      rw [inner_sum]
      have hsingle : ∀ j ∈ (Finset.univ : Finset (Fin n)),
          ⟪(d i * y i) • b i, H ((d j * y j) • b j)⟫_ℝ =
            if j = i then t * y i ^ 2 else 0 := fun j _ ↦ by
        rw [map_smul, hb_eig j, inner_smul_left, inner_smul_right, inner_smul_right, conj_trivial]
        split_ifs with hji
        · rw [hji, real_inner_self_eq_norm_sq, b.orthonormal.1 i]
          have hd_sq : d i ^ 2 = t / lam i := Real.sq_sqrt (div_pos ht (hlam_pos i)).le
          calc (d i * y i) * (d i * y i * (lam i * 1 ^ 2))
              = (d i ^ 2 * lam i) * y i ^ 2 := by ring
            _ = t * y i ^ 2 := by rw [hd_sq, div_mul_cancel₀ _ (hlam_pos i).ne']
        · rw [b.orthonormal.2 (Ne.symm hji)]; ring
      rw [Finset.sum_congr rfl hsingle, Finset.sum_ite_eq' Finset.univ i]; simp
    simp_rw [hterm, ← Finset.mul_sum]
    have hnorm_y : ∑ i : Fin n, y i ^ 2 = ‖y‖ ^ 2 := by
      simpa [Real.norm_eq_abs, sq_abs] using (EuclideanSpace.norm_sq_eq y).symm
    rw [hnorm_y]; field_simp [ht.ne']
  let cT : ℝ := ∏ i : Fin n, (d i)⁻¹
  have hcT_pos : 0 < cT := Finset.prod_pos fun i _ ↦ inv_pos.mpr (hd_pos i)
  have hmap_vol : Measure.map T (volume : Measure (EuclideanSpace ℝ (Fin n))) =
      ENNReal.ofReal cT • (volume : Measure E) := by
    let eLp : EuclideanSpace ℝ (Fin n) ≃ᵐ (Fin n → ℝ) :=
      (MeasurableEquiv.toLp 2 (Fin n → ℝ)).symm
    have hmp1 : MeasurePreserving eLp (volume : Measure (EuclideanSpace ℝ (Fin n)))
        (volume : Measure (Fin n → ℝ)) := PiLp.volume_preserving_ofLp (Fin n)
    have hmp2 : MeasurePreserving b.repr.symm (volume : Measure (EuclideanSpace ℝ (Fin n)))
        (volume : Measure E) := b.measurePreserving_repr_symm
    let S_pi : (Fin n → ℝ) → (Fin n → ℝ) := fun z i ↦ d i * z i
    have hT_fac : T = b.repr.symm ∘ eLp.symm ∘ S_pi ∘ eLp := by
      ext y; apply b.repr.injective
      simp only [Function.comp_apply, hT_apply, LinearIsometryEquiv.apply_symm_apply]
      ext i
      simp only [b.repr_apply_apply, S_pi, eLp, MeasurableEquiv.symm_symm,
        MeasurableEquiv.toLp_apply, MeasurableEquiv.toLp_symm_apply, PiLp.toLp_apply,
        inner_sum, inner_smul_right]
      have hsingle : ∀ j ∈ (Finset.univ : Finset (Fin n)),
          (d j * y j) * ⟪b i, b j⟫_ℝ = if j = i then d i * y i else 0 := fun j _ ↦ by
        split_ifs with hji
        · rw [hji, real_inner_self_eq_norm_sq, b.orthonormal.1 i]; ring
        · rw [b.orthonormal.2 (Ne.symm hji)]; ring
      rw [Finset.sum_congr rfl hsingle, Finset.sum_ite_eq' Finset.univ i]; simp
    have hmap_pi : Measure.map S_pi (volume : Measure (Fin n → ℝ)) =
        ENNReal.ofReal cT • (volume : Measure (Fin n → ℝ)) := by
      let ci (i : Fin n) : ℝ≥0 := ⟨(d i)⁻¹, (inv_pos.mpr (hd_pos i)).le⟩
      have hcoord_map :
          (fun i : Fin n ↦ Measure.map (fun r : ℝ ↦ d i * r) (volume : Measure ℝ)) =
            fun i : Fin n ↦ ci i • (volume : Measure ℝ) := by
        ext i s
        rw [Real.map_volume_mul_left (hd_pos i).ne', abs_of_pos (inv_pos.mpr (hd_pos i)),
          smul_apply, smul_eq_mul, Measure.coe_nnreal_smul_apply,
          show (d i)⁻¹ = (ci i : ℝ) from rfl, ENNReal.ofReal_coe_nnreal]
      have hsigma :
          ∀ i : Fin n, SigmaFinite ((volume : Measure ℝ).map (fun r : ℝ ↦ d i * r)) :=
        fun i ↦ by rw [congrFun hcoord_map i]; infer_instance
      rw [volume_pi, Measure.pi_map_pi (fun i ↦ (measurable_const_mul (d i)).aemeasurable),
        hcoord_map]
      refine Measure.pi_eq fun s _ ↦ ?_
      rw [smul_apply, Measure.pi_pi, smul_eq_mul]
      dsimp only [cT]
      rw [ENNReal.ofReal_prod_of_nonneg fun i _ ↦ (inv_pos.mpr (hd_pos i)).le]
      simp_rw [Measure.coe_nnreal_smul_apply, Finset.prod_mul_distrib]
      congr 1; refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [show (d i)⁻¹ = (ci i : ℝ) from rfl, ENNReal.ofReal_coe_nnreal]
    have hS_pi_meas : Measurable S_pi :=
      measurable_pi_iff.mpr fun i ↦ (measurable_const_mul (d i)).comp (measurable_pi_apply i)
    have hS_meas : Measurable (S_pi ∘ eLp) := hS_pi_meas.comp eLp.measurable
    rw [hT_fac,
      ← Measure.map_map b.repr.symm.continuous.measurable (eLp.symm.measurable.comp hS_meas),
      ← Measure.map_map eLp.symm.measurable hS_meas,
      ← Measure.map_map hS_pi_meas eLp.measurable,
      hmp1.map_eq, hmap_pi, Measure.map_smul _ eLp.symm.measurable.aemeasurable,
      hmp1.symm.map_eq, Measure.map_smul _ b.repr.symm.continuous.measurable.aemeasurable,
      hmp2.map_eq]
  let γ₀ : Measure (EuclideanSpace ℝ (Fin n)) :=
    (volume : Measure _).tilted (fun y ↦ -(1 / 2 : ℝ) * ‖y‖ ^ 2)
  let γ_t : Measure E :=
    (volume : Measure E).tilted (fun x ↦ -(1 / (2 * t)) * ⟪x, H x⟫_ℝ)
  have hint₀ :
      Integrable (fun y : EuclideanSpace ℝ (Fin n) ↦ Real.exp (-(1 / 2 : ℝ) * ‖y‖ ^ 2))
        (volume : Measure _) :=
    (Measure.integrable_exp_neg_of_strongConvexOn
      (strongConvexOn_half_norm_sq n) zero_lt_one).congr (.of_forall fun y ↦ by ring_nf)
  have hint_t : Integrable (fun x : E ↦ Real.exp (-(1 / (2 * t)) * ⟪x, H x⟫_ℝ))
      (volume : Measure E) :=
    integrable_exp_neg_div_two_mul_inner hc hH_pos ht
  have hZ_rel : (∫ y : EuclideanSpace ℝ (Fin n), Real.exp (-(1 / 2 : ℝ) * ‖y‖ ^ 2) ∂volume) =
      cT * ∫ x : E, Real.exp (-(1 / (2 * t)) * ⟪x, H x⟫_ℝ) ∂volume := by
    have hcomp := hemb.integral_map (μ := (volume : Measure (EuclideanSpace ℝ (Fin n))))
      (fun x : E ↦ Real.exp (-(1 / (2 * t)) * ⟪x, H x⟫_ℝ))
    rw [hmap_vol, integral_smul_measure, ENNReal.toReal_ofReal hcT_pos.le, smul_eq_mul] at hcomp
    have hfun : (fun y : EuclideanSpace ℝ (Fin n) ↦
        Real.exp (-(1 / (2 * t)) * ⟪T y, H (T y)⟫_ℝ)) =
        fun y ↦ Real.exp (-(1 / 2 : ℝ) * ‖y‖ ^ 2) := by
      ext y; congr 1; have hq := hquad_T y; linarith
    rw [hfun] at hcomp; exact hcomp.symm
  have hmap_γ : γ₀.map T = γ_t := by
    ext s hs
    rw [hemb.map_apply, tilted_apply' _ _ (hs.preimage hemb.measurable), tilted_apply' _ _ hs]
    have hset :
        (∫⁻ y in T ⁻¹' s,
          ENNReal.ofReal (Real.exp (-(1 / (2 * t)) * ⟪T y, H (T y)⟫_ℝ) /
            ∫ z : E, Real.exp (-(1 / (2 * t)) * ⟪z, H z⟫_ℝ) ∂volume)
          ∂(volume : Measure (EuclideanSpace ℝ (Fin n)))) =
        ENNReal.ofReal cT *
          ∫⁻ x in s,
            ENNReal.ofReal (Real.exp (-(1 / (2 * t)) * ⟪x, H x⟫_ℝ) /
              ∫ z : E, Real.exp (-(1 / (2 * t)) * ⟪z, H z⟫_ℝ) ∂volume)
            ∂(volume : Measure E) := by
      have h1 :
          (∫⁻ y in T ⁻¹' s,
            ENNReal.ofReal (Real.exp (-(1 / (2 * t)) * ⟪T y, H (T y)⟫_ℝ) /
              ∫ z : E, Real.exp (-(1 / (2 * t)) * ⟪z, H z⟫_ℝ) ∂volume)
            ∂(volume : Measure (EuclideanSpace ℝ (Fin n)))) =
          ∫⁻ x in s,
            ENNReal.ofReal (Real.exp (-(1 / (2 * t)) * ⟪x, H x⟫_ℝ) /
              ∫ z : E, Real.exp (-(1 / (2 * t)) * ⟪z, H z⟫_ℝ) ∂volume)
            ∂(Measure.map T (volume : Measure (EuclideanSpace ℝ (Fin n)))) := by
        rw [Measure.restrict_map hemb.measurable hs, hemb.lintegral_map]
      rw [h1, hmap_vol, Measure.restrict_smul, lintegral_smul_measure, smul_eq_mul]
    have hZt_pos : 0 < ∫ z : E, Real.exp (-(1 / (2 * t)) * ⟪z, H z⟫_ℝ) ∂volume :=
      integral_exp_pos hint_t
    have hfun_lint :
        (∫⁻ y in T ⁻¹' s,
          ENNReal.ofReal (Real.exp (-(1 / 2 : ℝ) * ‖y‖ ^ 2) /
            ∫ z : EuclideanSpace ℝ (Fin n), Real.exp (-(1 / 2 : ℝ) * ‖z‖ ^ 2) ∂volume)
          ∂(volume : Measure (EuclideanSpace ℝ (Fin n)))) =
        ENNReal.ofReal cT⁻¹ *
          ∫⁻ y in T ⁻¹' s,
            ENNReal.ofReal (Real.exp (-(1 / (2 * t)) * ⟪T y, H (T y)⟫_ℝ) /
              ∫ z : E, Real.exp (-(1 / (2 * t)) * ⟪z, H z⟫_ℝ) ∂volume)
            ∂(volume : Measure (EuclideanSpace ℝ (Fin n))) := by
      rw [← lintegral_const_mul _ (by measurability)]
      refine setLIntegral_congr_fun (hs.preimage hemb.measurable) fun y _ ↦ ?_
      rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hcT_pos.le)]; congr 1
      have hq := hquad_T y
      have harg : -(1 / 2 : ℝ) * ‖y‖ ^ 2 = -(1 / (2 * t)) * ⟪T y, H (T y)⟫_ℝ := by linarith
      rw [harg, hZ_rel]; field_simp [hcT_pos.ne', hZt_pos.ne']
    rw [hfun_lint, hset, ← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.mpr hcT_pos.le),
      inv_mul_cancel₀ hcT_pos.ne', ENNReal.ofReal_one, one_mul]
  let g : EuclideanSpace ℝ (Fin n) → ℝ := w ∘ T
  have hlsi₀ := entropy_sq_le_of_contDiff_two_hasCompactSupport_of_strongConvexOn
    (strongConvexOn_half_norm_sq n) zero_lt_one (hw.comp T.contDiff)
    (hwcs.comp_homeomorph eT.toHomeomorph)
  have hneg_half :
      (fun y : EuclideanSpace ℝ (Fin n) ↦ -((1 / 2 : ℝ) * ‖y‖ ^ 2)) =
        fun y ↦ -(1 / 2 : ℝ) * ‖y‖ ^ 2 :=
    funext fun y ↦ by ring
  rw [hneg_half, div_one, mul_one] at hlsi₀
  change γ₀.entropy (fun y ↦ g y ^ 2) ≤ 2 * ∫ y, ‖fderiv ℝ g y‖ ^ 2 ∂γ₀ at hlsi₀
  have hent_eq : γ_t.entropy (fun x ↦ w x ^ 2) = γ₀.entropy (fun y ↦ g y ^ 2) := by
    rw [← hmap_γ]
    exact Measure.entropy_map_of_aestronglyMeasurable hemb.measurable.aemeasurable
      ((hw.continuous.pow 2).aestronglyMeasurable)
      ((continuous_mul_log.comp (hw.continuous.pow 2)).aestronglyMeasurable)
  have hgrad_quad (y : EuclideanSpace ℝ (Fin n)) :
      ‖fderiv ℝ g y‖ ^ 2 = t * ⟪gradient w (T y), H_inv (gradient w (T y))⟫_ℝ := by
    have hfd_g : fderiv ℝ g y = (fderiv ℝ w (T y)).comp T :=
      ((hw.differentiable (by norm_num) (T y)).hasFDerivAt.comp y T.hasFDerivAt).fderiv
    have hnorm_dual : ‖fderiv ℝ g y‖ ^ 2 =
        ∑ i : Fin n, (fderiv ℝ g y (EuclideanSpace.single i 1)) ^ 2 := by
      rw [← norm_gradient_eq_norm_fderiv, PiLp.norm_sq_eq_of_L2 (fun _ : Fin n ↦ ℝ)]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Real.norm_eq_abs, sq_abs,
        show (gradient g y) i = ⟪gradient g y, EuclideanSpace.single i 1⟫_ℝ by
          rw [real_inner_comm, EuclideanSpace.inner_single_left, map_one, one_mul],
        inner_gradient_left]
    have hT_single (i : Fin n) : T (EuclideanSpace.single i 1) = d i • b i := by
      rw [hT_apply]
      have hsingle : ∀ j ∈ (Finset.univ : Finset (Fin n)),
          (d j * (EuclideanSpace.single i (1 : ℝ)) j) • b j =
            if j = i then d i • b i else 0 := fun j _ ↦ by
        simp only [PiLp.single_apply]; split_ifs with hji
        · rw [hji, mul_one]
        · simp
      rw [Finset.sum_congr rfl hsingle, Finset.sum_ite_eq' Finset.univ i]; simp
    have hterm (i : Fin n) :
        (fderiv ℝ g y (EuclideanSpace.single i 1)) ^ 2 =
          t * ((lam i)⁻¹ * ⟪b i, gradient w (T y)⟫_ℝ ^ 2) := by
      rw [hfd_g, ContinuousLinearMap.comp_apply, hT_single i, map_smul, smul_eq_mul,
        ← inner_gradient_left, real_inner_comm (b i) (gradient w (T y))]
      have hd_sq : d i ^ 2 = t / lam i := Real.sq_sqrt (div_pos ht (hlam_pos i)).le
      calc (d i * ⟪b i, gradient w (T y)⟫_ℝ) ^ 2
          = d i ^ 2 * ⟪b i, gradient w (T y)⟫_ℝ ^ 2 := by ring
        _ = (t / lam i) * ⟪b i, gradient w (T y)⟫_ℝ ^ 2 := by rw [hd_sq]
        _ = t * ((lam i)⁻¹ * ⟪b i, gradient w (T y)⟫_ℝ ^ 2) := by ring
    have hH_inv_expand : ⟪gradient w (T y), H_inv (gradient w (T y))⟫_ℝ =
        ∑ i : Fin n, (lam i)⁻¹ * ⟪b i, gradient w (T y)⟫_ℝ ^ 2 := by
      rw [← b.sum_inner_mul_inner (gradient w (T y)) (H_inv (gradient w (T y)))]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hsym : ⟪b i, H_inv (gradient w (T y))⟫_ℝ =
          ⟪H (b i), H_inv (gradient w (T y))⟫_ℝ * (lam i)⁻¹ := by
        rw [hb_eig i, inner_smul_left, conj_trivial]
        field_simp [(hlam_pos i).ne']
      have hsym2 : ⟪H (b i), H_inv (gradient w (T y))⟫_ℝ = ⟪b i, gradient w (T y)⟫_ℝ := by
        have hs : ⟪H (b i), H_inv (gradient w (T y))⟫_ℝ =
            ⟪b i, H (H_inv (gradient w (T y)))⟫_ℝ := by
          simpa using hH_symm (b i) (H_inv (gradient w (T y)))
        rw [hs, hHH_inv]
      rw [hsym, hsym2, real_inner_comm (gradient w (T y)) (b i)]; ring
    rw [hnorm_dual]; simp_rw [hterm, ← Finset.mul_sum, hH_inv_expand]
  have hint_eq : ∫ y, ‖fderiv ℝ g y‖ ^ 2 ∂γ₀ =
      t * ∫ x, ⟪gradient w x, H_inv (gradient w x)⟫_ℝ ∂γ_t := by
    rw [← hmap_γ, hemb.integral_map (fun x ↦ ⟪gradient w x, H_inv (gradient w x)⟫_ℝ),
      ← integral_const_mul]
    exact integral_congr_ae (.of_forall hgrad_quad)
  rw [← hent_eq, hint_eq] at hlsi₀
  linarith [show 2 * (t * ∫ x, ⟪gradient w x, H_inv (gradient w x)⟫_ℝ ∂γ_t) =
    2 * t * ∫ x, ⟪gradient w x, H_inv (gradient w x)⟫_ℝ ∂γ_t by ring]

/-- **Step 1** (`main.tex:995–1016`): Gaussian log-Sobolev comparison at `xStar = 0`, `f 0 = 0`
for normalized smooth compactly supported `u`. -/
theorem step1_gaussian_comparison_at_zero
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [Nontrivial E]
    {f : E → ℝ} (hf : ContDiff ℝ 2 f) (hbdd : BddBelow (Set.range f))
    (hpl : plConstant f < ⊤)
    (huniq : ∀ y : E, f y = sInf (Set.range f) ↔ y = 0)
    (_hf0 : f 0 = 0) {H_inv : E →L[ℝ] E}
    (hH_inv_symm : H_inv.toLinearMap.IsSymmetric)
    (hHH_inv : ∀ v : E, TauCeti.hessianOperator f 0 (H_inv v) = v)
    (hH_invH : ∀ v : E, H_inv (TauCeti.hessianOperator f 0 v) = v)
    {t : ℝ} (ht : 0 < t)
    {u : E → ℝ} (hu : ContDiff ℝ ∞ u) (hucs : HasCompactSupport u)
    (hu_norm : ∫ x, u x ^ 2 ∂(gibbsMeasure f t) = 1) :
    let H := TauCeti.hessianOperator f 0
    (gibbsMeasure f t).entropy (fun x ↦ u x ^ 2) ≤
      2 * t * ∫ x, ⟪gradient u x - (u x / (2 * t)) • gradient f x,
          H_inv (gradient u x - (u x / (2 * t)) • gradient f x)⟫_ℝ ∂(gibbsMeasure f t) +
        t⁻¹ * ∫ x, f x * u x ^ 2 ∂(gibbsMeasure f t) -
        (Module.finrank ℝ E : ℝ) * ∫ x, u x ^ 2 ∂(gibbsMeasure f t) +
        Real.log (gibbsPartition f t / gaussianHessianPartition H t) *
          ∫ x, u x ^ 2 ∂(gibbsMeasure f t) := by
  intro H
  let C := (plConstant f).toReal
  have hC : 0 < C := plConstant_toReal_pos_of_unique_minimizer hbdd hpl huniq
  have hH_symm : H.toLinearMap.IsSymmetric :=
    (hf.contDiffAt (x := 0)).isSelfAdjoint_hessianOperator.isSymmetric
  have hH_lb : ∀ v : E, C⁻¹ * ‖v‖ ^ 2 ≤ ⟪v, H v⟫_ℝ :=
    hessian_lower_bound_of_plConstant_lt_top hf hbdd hpl huniq
  have hint_f : Integrable (fun x ↦ Real.exp (-f x / t)) (volume : Measure E) :=
    integrable_exp_neg_div_of_plConstant_lt_top hf hbdd hpl huniq ht
  have hint_H :
      Integrable (fun x ↦ Real.exp (-(1 / (2 * t)) * ⟪x, H x⟫_ℝ)) (volume : Measure E) :=
    integrable_exp_neg_div_two_mul_inner (inv_pos.mpr hC) hH_lb ht
  let μ_t : Measure E := gibbsMeasure f t
  let γ_t : Measure E := (volume : Measure E).tilted (fun x ↦ -(1 / (2 * t)) * ⟪x, H x⟫_ℝ)
  have _ : IsProbabilityMeasure μ_t := isProbabilityMeasure_gibbsMeasure hint_f
  have _ : IsProbabilityMeasure γ_t := isProbabilityMeasure_tilted hint_H
  let Z_t : ℝ := gibbsPartition f t
  let Z_H : ℝ := gaussianHessianPartition H t
  have hZ_t_pos : 0 < Z_t := gibbsPartition_pos hint_f
  have hZ_H_pos : 0 < Z_H := gaussianHessianPartition_pos (inv_pos.mpr hC) hH_lb ht
  let α : ℝ := Real.sqrt (Z_H / Z_t)
  have hα_pos : 0 < α := Real.sqrt_pos.mpr (div_pos hZ_H_pos hZ_t_pos)
  have hα_sq : α ^ 2 = Z_H / Z_t := Real.sq_sqrt (div_pos hZ_H_pos hZ_t_pos).le
  let ψ : E → ℝ := fun x ↦ α * Real.exp (-(1 / (2 * t)) * (f x - (1 / 2) * ⟪x, H x⟫_ℝ))
  let w : E → ℝ := fun x ↦ u x * ψ x
  have hquad_c2 : ContDiff ℝ 2 (fun x : E ↦ ⟪x, H x⟫_ℝ) := by
    simpa [Function.comp_def] using
      ((isBoundedBilinearMap_inner (𝕜 := ℝ) (E := E)).contDiff (n := 2)).comp
        (contDiff_id.prodMk H.contDiff)
  have hψ_c2 : ContDiff ℝ 2 ψ :=
    contDiff_const.mul (Real.contDiff_exp.comp
      (contDiff_const.mul (hf.sub (contDiff_const.mul hquad_c2))))
  have hw_c2 : ContDiff ℝ 2 w := (hu.of_le (by norm_num)).mul hψ_c2
  have hw_cs : HasCompactSupport w := hucs.mono fun x hx h0 ↦ hx (by simp [w, h0])
  have hu_cs2 : HasCompactSupport (fun x ↦ u x ^ 2) :=
    hucs.mono fun x hx h0 ↦ hx (by simp [h0])
  have hint_vol {g : E → ℝ} (hc : Continuous g) (hcs : HasCompactSupport g) :
      Integrable g (volume : Measure E) := hc.integrable_of_hasCompactSupport hcs
  have hdens_eq (x : E) :
      w x ^ 2 * (Real.exp (-(1 / (2 * t)) * ⟪x, H x⟫_ℝ) / Z_H) =
        u x ^ 2 * (Real.exp (-f x / t) / Z_t) := by
    dsimp [w, ψ]
    have hexp_sq :
        (Real.exp (-(1 / (2 * t)) * (f x - (1 / 2) * ⟪x, H x⟫_ℝ))) ^ 2 *
          Real.exp (-(1 / (2 * t)) * ⟪x, H x⟫_ℝ) = Real.exp (-f x / t) := by
      rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; field_simp [ht.ne']; ring
    calc (u x * (α * Real.exp (-(1 / (2 * t)) * (f x - (1 / 2) * ⟪x, H x⟫_ℝ)))) ^ 2 *
          (Real.exp (-(1 / (2 * t)) * ⟪x, H x⟫_ℝ) / Z_H)
        = u x ^ 2 * (α ^ 2 / Z_H) *
            ((Real.exp (-(1 / (2 * t)) * (f x - (1 / 2) * ⟪x, H x⟫_ℝ))) ^ 2 *
              Real.exp (-(1 / (2 * t)) * ⟪x, H x⟫_ℝ)) := by ring
      _ = u x ^ 2 * ((Z_H / Z_t) / Z_H) * Real.exp (-f x / t) := by rw [hα_sq, hexp_sq]
      _ = u x ^ 2 * (Real.exp (-f x / t) / Z_t) := by field_simp [hZ_H_pos.ne', hZ_t_pos.ne']
  have hw_norm : ∫ x, w x ^ 2 ∂γ_t = 1 := by
    rw [← hu_norm]
    dsimp only [μ_t, γ_t]
    rw [integral_tilted, gibbsMeasure_def, integral_tilted]
    simp_rw [← gaussianHessianPartition_def, ← gibbsPartition_def]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    change (Real.exp (-(1 / (2 * t)) * ⟪x, H x⟫_ℝ) / Z_H) • w x ^ 2 =
      (Real.exp (-f x / t) / Z_t) • u x ^ 2
    simp only [smul_eq_mul]
    rw [mul_comm _ (w x ^ 2), mul_comm _ (u x ^ 2)]
    exact hdens_eq x
  have hent_rel :
      μ_t.entropy (fun x ↦ u x ^ 2) =
        γ_t.entropy (fun x ↦ w x ^ 2) +
          t⁻¹ * ∫ x, f x * u x ^ 2 ∂μ_t -
          (1 / (2 * t)) * ∫ x, ⟪x, H x⟫_ℝ * u x ^ 2 ∂μ_t +
          Real.log (Z_t / Z_H) := by
    dsimp only [μ_t, γ_t]
    rw [Measure.entropy_def, Measure.entropy_def, hu_norm, hw_norm, Real.log_one, mul_zero,
      sub_zero, sub_zero, gibbsMeasure_def, integral_tilted, integral_tilted,
      integral_tilted, integral_tilted]
    simp_rw [← gaussianHessianPartition_def, ← gibbsPartition_def]
    have hpt (x : E) :
        (Real.exp (-f x / t) / Z_t) • (u x ^ 2 * Real.log (u x ^ 2)) =
          (Real.exp (-(1 / (2 * t)) * ⟪x, H x⟫_ℝ) / Z_H) • (w x ^ 2 * Real.log (w x ^ 2)) +
            t⁻¹ * ((Real.exp (-f x / t) / Z_t) • (f x * u x ^ 2)) -
            (1 / (2 * t)) * ((Real.exp (-f x / t) / Z_t) • (⟪x, H x⟫_ℝ * u x ^ 2)) +
            Real.log (Z_t / Z_H) * ((Real.exp (-f x / t) / Z_t) • (u x ^ 2)) := by
      simp only [smul_eq_mul]
      by_cases hux : u x = 0
      · simp [w, hux]
      · have hux2 : 0 < u x ^ 2 := sq_pos_of_ne_zero hux
        have hw2_eq :
            w x ^ 2 =
              (α ^ 2 * Real.exp (-(1 / t) * (f x - (1 / 2) * ⟪x, H x⟫_ℝ))) * u x ^ 2 := by
          have hexp :
              ((2 : ℕ) : ℝ) * (-(1 / (2 * t)) * (f x - (1 / 2) * ⟪x, H x⟫_ℝ)) =
                -(1 / t) * (f x - (1 / 2) * ⟪x, H x⟫_ℝ) := by
            push_cast; ring
          dsimp [w, ψ]; rw [mul_pow, mul_pow, ← Real.exp_nat_mul, hexp]; ring
        have hlog_w : Real.log (w x ^ 2) = Real.log (u x ^ 2) - t⁻¹ * f x +
            (1 / (2 * t)) * ⟪x, H x⟫_ℝ - Real.log (Z_t / Z_H) := by
          rw [hw2_eq, Real.log_mul (by positivity) hux2.ne',
            Real.log_mul (sq_pos_of_ne_zero hα_pos.ne').ne' (Real.exp_pos _).ne',
            hα_sq, ← inv_div Z_t Z_H, Real.log_inv (Z_t / Z_H), Real.log_exp]; ring
        have hmul_eq :
            (Real.exp (-(1 / (2 * t)) * ⟪x, H x⟫_ℝ) / Z_H) * (w x ^ 2 * Real.log (w x ^ 2)) =
              (Real.exp (-f x / t) / Z_t) * (u x ^ 2 * Real.log (w x ^ 2)) := by
          calc (Real.exp (-(1 / (2 * t)) * ⟪x, H x⟫_ℝ) / Z_H) * (w x ^ 2 * Real.log (w x ^ 2))
              = (w x ^ 2 * (Real.exp (-(1 / (2 * t)) * ⟪x, H x⟫_ℝ) / Z_H)) *
                  Real.log (w x ^ 2) := by ring
            _ = (u x ^ 2 * (Real.exp (-f x / t) / Z_t)) * Real.log (w x ^ 2) := by rw [hdens_eq x]
            _ = (Real.exp (-f x / t) / Z_t) * (u x ^ 2 * Real.log (w x ^ 2)) := by ring
        rw [hmul_eq, hlog_w]; ring
    have hexp_f_cont : Continuous (fun x ↦ Real.exp (-f x / t) / Z_t) :=
      (Real.continuous_exp.comp (hf.continuous.neg.div_const t)).div_const Z_t
    have hi1 : Integrable (fun x ↦ (Real.exp (-(1 / (2 * t)) * ⟪x, H x⟫_ℝ) / Z_H) •
        (w x ^ 2 * Real.log (w x ^ 2))) (volume : Measure E) :=
      hint_vol
        (((Real.continuous_exp.comp (continuous_const.mul
          (continuous_id.inner H.continuous))).div_const Z_H).mul
          (continuous_mul_log.comp (hw_c2.continuous.pow 2)))
        (hw_cs.mono fun x hx h0 ↦ hx (by simp [h0]))
    have hi2 : Integrable (fun x ↦ t⁻¹ * ((Real.exp (-f x / t) / Z_t) • (f x * u x ^ 2)))
        (volume : Measure E) :=
      hint_vol (continuous_const.mul (hexp_f_cont.mul (hf.continuous.mul (hu.continuous.pow 2))))
        (hu_cs2.mono fun x hx h0 ↦ hx (by simp [h0]))
    have hi3 : Integrable (fun x ↦ (1 / (2 * t)) * ((Real.exp (-f x / t) / Z_t) •
        (⟪x, H x⟫_ℝ * u x ^ 2))) (volume : Measure E) :=
      hint_vol (continuous_const.mul (hexp_f_cont.mul
          ((continuous_id.inner H.continuous).mul (hu.continuous.pow 2))))
        (hu_cs2.mono fun x hx h0 ↦ hx (by simp [h0]))
    have hi4 :
        Integrable (fun x ↦ Real.log (Z_t / Z_H) * ((Real.exp (-f x / t) / Z_t) • (u x ^ 2)))
          (volume : Measure E) :=
      hint_vol (continuous_const.mul (hexp_f_cont.mul (hu.continuous.pow 2)))
        (hu_cs2.mono fun x hx h0 ↦ hx (by simp [h0]))
    have hunit_vol :
        (∫ x, (Real.exp (-f x / t) / Z_t) • (u x ^ 2) ∂(volume : Measure E)) = 1 := by
      simpa [μ_t, gibbsMeasure_def, integral_tilted, Z_t, gibbsPartition_def] using hu_norm
    change ∫ x, (Real.exp (-f x / t) / Z_t) • (u x ^ 2 * Real.log (u x ^ 2))
        ∂(volume : Measure E) =
      ∫ x, (Real.exp (-(1 / (2 * t)) * ⟪x, H x⟫_ℝ) / Z_H) •
          (w x ^ 2 * Real.log (w x ^ 2)) ∂(volume : Measure E) +
        t⁻¹ * ∫ x, (Real.exp (-f x / t) / Z_t) • (f x * u x ^ 2) ∂(volume : Measure E) -
        1 / (2 * t) *
          ∫ x, (Real.exp (-f x / t) / Z_t) • (⟪x, H x⟫_ℝ * u x ^ 2) ∂(volume : Measure E) +
        Real.log (Z_t / Z_H)
    rw [integral_congr_ae (.of_forall hpt),
      integral_add (integrable_fun_sub (integrable_fun_add hi1 hi2) hi3) hi4,
      integral_sub (integrable_fun_add hi1 hi2) hi3, integral_add hi1 hi2,
      integral_const_mul, integral_const_mul, integral_const_mul, hunit_vol, mul_one]
  have hgauss := entropy_sq_le_anisotropic_gaussian hH_symm (inv_pos.mpr hC) hH_lb
    hHH_inv hH_invH ht hw_c2 hw_cs
  change γ_t.entropy (fun x ↦ w x ^ 2) ≤
    2 * t * ∫ x, ⟪gradient w x, H_inv (gradient w x)⟫_ℝ ∂γ_t at hgauss
  let v : E → E := fun x ↦ gradient u x - (u x / (2 * t)) • gradient f x
  have hgrad_w (x : E) : gradient w x = ψ x • (v x + (u x / (2 * t)) • H x) := by
    apply ext_inner_right ℝ; intro z
    have hq_at : HasFDerivAt (fun y : E ↦ ⟪y, H y⟫_ℝ) ((2 : ℝ) • innerSL ℝ (H x)) x := by
      refine ((hasFDerivAt_id x).inner ℝ H.hasFDerivAt).congr_fderiv ?_
      ext y
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
        ContinuousLinearMap.id_apply, id_eq, fderivInnerCLM_apply, smul_apply,
        innerSL_apply_apply, smul_eq_mul]
      have hsym : ⟪x, H y⟫_ℝ = ⟪H x, y⟫_ℝ := (hH_symm x y).symm
      rw [hsym, real_inner_comm y (H x)]; ring
    have hψ_at : HasFDerivAt ψ
        ((-(1 / (2 * t)) * ψ x) • (fderiv ℝ f x - innerSL ℝ (H x))) x := by
      have h1 := (((hf.differentiable (by norm_num) x).hasFDerivAt.fun_sub
        (hq_at.const_mul (1 / 2 : ℝ))).const_mul (-(1 / (2 * t)))).exp.const_mul α
      refine h1.congr_fderiv ?_; ext y
      simp only [smul_apply, sub_apply, innerSL_apply_apply, smul_eq_mul, ψ]; ring
    rw [inner_gradient_left, inner_smul_left, conj_trivial]
    change fderiv ℝ (fun y ↦ u y * ψ y) x z = _
    rw [((hu.differentiable (by norm_num) x).hasFDerivAt.fun_mul hψ_at).fderiv]
    simp only [add_apply, smul_apply, sub_apply, innerSL_apply_apply, smul_eq_mul,
      inner_add_left, inner_sub_left, inner_smul_left, conj_trivial, inner_gradient_left, v]; ring
  have hv_cont : Continuous v :=
    (hu.gradient_right (m := 1) (by norm_num)).continuous.sub
      ((hu.continuous.div_const (2 * t)).smul
        (hf.gradient_right (m := 1) (by norm_num)).continuous)
  have hv_cs : HasCompactSupport v := by
    refine HasCompactSupport.of_support_subset_isCompact hucs.isCompact ?_
    intro x hx
    by_contra hnot
    have hev : u =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) := notMem_tsupport_iff_eventuallyEq.mp hnot
    have hu0 : u x = 0 := hev.eq_of_nhds
    have hgu0 : gradient u x = 0 := by rw [gradient, hev.fderiv_eq]; simp
    exact hx (by simp [v, hu0, hgu0])
  have hdir_eq :
      2 * t * ∫ x, ⟪gradient w x, H_inv (gradient w x)⟫_ℝ ∂γ_t =
        2 * t * ∫ x, ⟪v x, H_inv (v x)⟫_ℝ ∂μ_t +
          2 * ∫ x, u x * ⟪v x, x⟫_ℝ ∂μ_t +
          (1 / (2 * t)) * ∫ x, ⟪x, H x⟫_ℝ * u x ^ 2 ∂μ_t := by
    dsimp only [γ_t, μ_t]
    rw [integral_tilted, gibbsMeasure_def, integral_tilted, integral_tilted, integral_tilted]
    simp_rw [← gaussianHessianPartition_def, ← gibbsPartition_def]
    change 2 * t * ∫ x, (Real.exp (-(1 / (2 * t)) * ⟪x, H x⟫_ℝ) / Z_H) •
          ⟪gradient w x, H_inv (gradient w x)⟫_ℝ ∂(volume : Measure E) =
        2 * t * ∫ x, (Real.exp (-f x / t) / Z_t) • ⟪v x, H_inv (v x)⟫_ℝ ∂(volume : Measure E) +
          2 * ∫ x, (Real.exp (-f x / t) / Z_t) • (u x * ⟪v x, x⟫_ℝ) ∂(volume : Measure E) +
          1 / (2 * t) *
            ∫ x, (Real.exp (-f x / t) / Z_t) • (⟪x, H x⟫_ℝ * u x ^ 2) ∂(volume : Measure E)
    have hpt (x : E) :
        (Real.exp (-(1 / (2 * t)) * ⟪x, H x⟫_ℝ) / Z_H) •
            ⟪gradient w x, H_inv (gradient w x)⟫_ℝ =
          (Real.exp (-f x / t) / Z_t) • ⟪v x, H_inv (v x)⟫_ℝ +
            t⁻¹ * ((Real.exp (-f x / t) / Z_t) • (u x * ⟪v x, x⟫_ℝ)) +
            (1 / (4 * t ^ 2)) * ((Real.exp (-f x / t) / Z_t) • (⟪x, H x⟫_ℝ * u x ^ 2)) := by
      rw [hgrad_w x, map_smul, inner_smul_left, inner_smul_right, conj_trivial]
      have hψ_dens : (Real.exp (-(1 / (2 * t)) * ⟪x, H x⟫_ℝ) / Z_H) * (ψ x * ψ x) =
          Real.exp (-f x / t) / Z_t := by
        have hsq : (ψ x * ψ x) * (Real.exp (-(1 / (2 * t)) * ⟪x, H x⟫_ℝ) / Z_H) =
            Real.exp (-f x / t) / Z_t := by
          dsimp [ψ]
          have hexp : -(1 / (2 * t)) * (f x - (1 / 2) * ⟪x, H x⟫_ℝ) +
              -(1 / (2 * t)) * (f x - (1 / 2) * ⟪x, H x⟫_ℝ) +
              -(1 / (2 * t)) * ⟪x, H x⟫_ℝ = -f x / t := by field_simp [ht.ne']; ring
          calc (α * Real.exp (-(1 / (2 * t)) * (f x - (1 / 2) * ⟪x, H x⟫_ℝ)) *
                (α * Real.exp (-(1 / (2 * t)) * (f x - (1 / 2) * ⟪x, H x⟫_ℝ)))) *
                (Real.exp (-(1 / (2 * t)) * ⟪x, H x⟫_ℝ) / Z_H)
              = (α ^ 2 / Z_H) * (Real.exp (-(1 / (2 * t)) * (f x - (1 / 2) * ⟪x, H x⟫_ℝ) +
                    -(1 / (2 * t)) * (f x - (1 / 2) * ⟪x, H x⟫_ℝ) +
                    -(1 / (2 * t)) * ⟪x, H x⟫_ℝ)) := by rw [Real.exp_add, Real.exp_add]; ring
            _ = Real.exp (-f x / t) / Z_t := by
                rw [hα_sq, hexp]; field_simp [hZ_H_pos.ne', hZ_t_pos.ne']
        linarith
      have hbil :
          ⟪v x + (u x / (2 * t)) • H x, H_inv (v x + (u x / (2 * t)) • H x)⟫_ℝ =
            ⟪v x, H_inv (v x)⟫_ℝ + (u x / t) * ⟪v x, x⟫_ℝ +
              (1 / (4 * t ^ 2)) * (⟪x, H x⟫_ℝ * u x ^ 2) := by
        rw [map_add, map_smul, hH_invH x, inner_add_left, inner_add_right, inner_add_right,
          inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right,
          conj_trivial]
        have hsym1 : ⟪H x, H_inv (v x)⟫_ℝ = ⟪v x, x⟫_ℝ := by
          have hs : ⟪H x, H_inv (v x)⟫_ℝ = ⟪H_inv (H x), v x⟫_ℝ := by
            simpa using (hH_inv_symm (H x) (v x)).symm
          rw [hs, hH_invH x, real_inner_comm]
        rw [hsym1, real_inner_comm (H x) x]; field_simp [ht.ne']; ring
      simp only [smul_eq_mul]
      calc (Real.exp (-(1 / (2 * t)) * ⟪x, H x⟫_ℝ) / Z_H) *
            (ψ x * (ψ x * ⟪v x + (u x / (2 * t)) • H x,
              H_inv (v x + (u x / (2 * t)) • H x)⟫_ℝ))
          = ((Real.exp (-(1 / (2 * t)) * ⟪x, H x⟫_ℝ) / Z_H) * (ψ x * ψ x)) *
              ⟪v x + (u x / (2 * t)) • H x, H_inv (v x + (u x / (2 * t)) • H x)⟫_ℝ := by ring
        _ = (Real.exp (-f x / t) / Z_t) * ⟪v x, H_inv (v x)⟫_ℝ +
              t⁻¹ * ((Real.exp (-f x / t) / Z_t) * (u x * ⟪v x, x⟫_ℝ)) +
              (1 / (4 * t ^ 2)) * ((Real.exp (-f x / t) / Z_t) * (⟪x, H x⟫_ℝ * u x ^ 2)) := by
            rw [hψ_dens, hbil]; field_simp [ht.ne']
    have hexp_f_cont : Continuous (fun x ↦ Real.exp (-f x / t) / Z_t) :=
      (Real.continuous_exp.comp (hf.continuous.neg.div_const t)).div_const Z_t
    have hj1 : Integrable (fun x ↦
        (Real.exp (-f x / t) / Z_t) • ⟪v x, H_inv (v x)⟫_ℝ) (volume : Measure E) :=
      hint_vol (hexp_f_cont.mul (hv_cont.inner (H_inv.continuous.comp hv_cont)))
        (hv_cs.mono fun x hx h0 ↦ hx (by simp [h0]))
    have hj2 : Integrable (fun x ↦
        t⁻¹ * ((Real.exp (-f x / t) / Z_t) • (u x * ⟪v x, x⟫_ℝ))) (volume : Measure E) :=
      hint_vol ((hexp_f_cont.mul (hu.continuous.mul
        (hv_cont.inner continuous_id))).const_mul t⁻¹)
        (hucs.mono fun x hx h0 ↦ hx (by simp [h0]))
    have hj3 : Integrable (fun x ↦ (1 / (4 * t ^ 2)) *
        ((Real.exp (-f x / t) / Z_t) • (⟪x, H x⟫_ℝ * u x ^ 2))) (volume : Measure E) :=
      hint_vol ((hexp_f_cont.mul ((continuous_id.inner H.continuous).mul
        (hu.continuous.pow 2))).const_mul (1 / (4 * t ^ 2)))
        (hu_cs2.mono fun x hx h0 ↦ hx (by simp [h0]))
    rw [integral_congr_ae (.of_forall hpt), integral_add (integrable_fun_add hj1 hj2) hj3,
      integral_add hj1 hj2, integral_const_mul, integral_const_mul]
    field_simp [ht.ne']; ring
  have hibp_x : 2 * ∫ x, u x * ⟪v x, x⟫_ℝ ∂μ_t =
      -(Module.finrank ℝ E : ℝ) * ∫ x, u x ^ 2 ∂μ_t := by
    let b := stdOrthonormalBasis ℝ E
    let φ : E → ℝ := fun x ↦ u x ^ 2 * Real.exp (-f x / t)
    have hφ_c1 : ContDiff ℝ 1 φ :=
      ((hu.of_le (by norm_num)).pow 2).mul
        (Real.contDiff_exp.comp ((hf.of_le (by norm_num)).neg.div_const t))
    have hdiv_V := integral_div_vectorField_eq_zero b (V := fun x ↦ φ x • x)
      (hφ_c1.smul contDiff_id) (hu_cs2.mono fun x hx h0 ↦ hx (by simp [φ, h0]))
    have hdiv_pt (x : E) :
        ∑ i : Fin (Module.finrank ℝ E),
            ⟪b i, fderiv ℝ (fun y : E ↦ φ y • y) x (b i)⟫_ℝ =
          (Real.exp (-f x / t)) *
            (2 * (u x * ⟪v x, x⟫_ℝ) + (Module.finrank ℝ E : ℝ) * u x ^ 2) := by
      have hfd_φ (w' : E) :
          fderiv ℝ φ x w' = Real.exp (-f x / t) *
            (2 * u x * ⟪gradient u x, w'⟫_ℝ - t⁻¹ * u x ^ 2 * ⟪gradient f x, w'⟫_ℝ) := by
        have hexp_at : HasFDerivAt (fun y : E ↦ Real.exp (-f y / t))
            ((-(1 / t) * Real.exp (-f x / t)) • fderiv ℝ f x) x := by
          have h1 := ((hf.differentiable (by norm_num) x).hasFDerivAt.const_mul (-t⁻¹)).exp
          refine (h1.congr_of_eventuallyEq (.of_forall fun y ↦ by
            simp [div_eq_mul_inv, mul_comm])).congr_fderiv ?_
          ext y; simp only [smul_apply, smul_eq_mul]
          rw [show (-t⁻¹) * f x = -f x / t by simp [div_eq_mul_inv, mul_comm]]; ring
        have hφ_at : HasFDerivAt φ _ x :=
          ((hu.differentiable (by simp) x).hasFDerivAt.pow 2).fun_mul hexp_at
        rw [hφ_at.fderiv]
        simp only [add_apply, smul_apply, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat,
          ← inner_gradient_left]
        ring
      have hterm (i : Fin (Module.finrank ℝ E)) :
          ⟪b i, fderiv ℝ (fun y : E ↦ φ y • y) x (b i)⟫_ℝ =
            fderiv ℝ φ x (b i) * ⟪b i, x⟫_ℝ + φ x := by
        have hd : HasFDerivAt (fun y : E ↦ φ y • y) _ x :=
          ((hφ_c1.differentiable (by norm_num) x).hasFDerivAt).fun_smul (hasFDerivAt_id x)
        rw [hd.fderiv]
        simp only [add_apply, smul_apply, ContinuousLinearMap.id_apply,
          ContinuousLinearMap.smulRight_apply, inner_add_right, inner_smul_right,
          real_inner_self_eq_norm_sq, b.norm_eq_one i]
        ring
      simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, hfd_φ]
      have hrew : ∀ i : Fin (Module.finrank ℝ E),
          Real.exp (-f x / t) *
            (2 * u x * ⟪gradient u x, b i⟫_ℝ - t⁻¹ * u x ^ 2 * ⟪gradient f x, b i⟫_ℝ) *
            ⟪b i, x⟫_ℝ =
          (Real.exp (-f x / t) * (2 * u x)) * (⟪gradient u x, b i⟫_ℝ * ⟪b i, x⟫_ℝ) -
            (Real.exp (-f x / t) * (t⁻¹ * u x ^ 2)) * (⟪gradient f x, b i⟫_ℝ * ⟪b i, x⟫_ℝ) :=
        fun i ↦ by ring
      simp_rw [hrew, Finset.sum_sub_distrib, ← Finset.mul_sum,
        b.sum_inner_mul_inner (gradient u x) x, b.sum_inner_mul_inner (gradient f x) x]
      dsimp [φ, v]; rw [inner_sub_left, inner_smul_left, conj_trivial]; field_simp [ht.ne']
    rw [integral_congr_ae (.of_forall hdiv_pt)] at hdiv_V
    have hi_a : Integrable (fun x ↦ Real.exp (-f x / t) * (2 * (u x * ⟪v x, x⟫_ℝ)))
        (volume : Measure E) :=
      hint_vol ((Real.continuous_exp.comp (hf.continuous.neg.div_const t)).mul
        ((hu.continuous.mul (hv_cont.inner continuous_id)).const_mul 2))
        (hucs.mono fun x hx h0 ↦ hx (by simp [h0]))
    have hi_b :
        Integrable (fun x ↦ Real.exp (-f x / t) * ((Module.finrank ℝ E : ℝ) * u x ^ 2))
        (volume : Measure E) :=
      hint_vol ((Real.continuous_exp.comp (hf.continuous.neg.div_const t)).mul
        ((hu.continuous.pow 2).const_mul (Module.finrank ℝ E : ℝ)))
        (hu_cs2.mono fun x hx h0 ↦ hx (by simp [h0]))
    have hpt2 : (fun x ↦ Real.exp (-f x / t) *
          (2 * (u x * ⟪v x, x⟫_ℝ) + (Module.finrank ℝ E : ℝ) * u x ^ 2)) =
        fun x ↦ Real.exp (-f x / t) * (2 * (u x * ⟪v x, x⟫_ℝ)) +
          Real.exp (-f x / t) * ((Module.finrank ℝ E : ℝ) * u x ^ 2) := funext fun x ↦ by ring
    rw [hpt2, integral_add hi_a hi_b] at hdiv_V
    have ha2 : (∫ x, Real.exp (-f x / t) * (2 * (u x * ⟪v x, x⟫_ℝ)) ∂(volume : Measure E)) =
        2 * ∫ x, Real.exp (-f x / t) * (u x * ⟪v x, x⟫_ℝ) ∂volume := by
      rw [← integral_const_mul]; exact integral_congr_ae (.of_forall fun x ↦ by ring)
    have hb2 :
        (∫ x, Real.exp (-f x / t) * ((Module.finrank ℝ E : ℝ) * u x ^ 2)
            ∂(volume : Measure E)) =
          (Module.finrank ℝ E : ℝ) * ∫ x, Real.exp (-f x / t) * u x ^ 2 ∂volume := by
      rw [← integral_const_mul]; exact integral_congr_ae (.of_forall fun x ↦ by ring)
    rw [ha2, hb2] at hdiv_V
    dsimp only [μ_t]
    rw [gibbsMeasure_def, integral_tilted, integral_tilted]
    simp_rw [← gibbsPartition_def]
    change 2 * ∫ x, (Real.exp (-f x / t) / Z_t) • (u x * ⟪v x, x⟫_ℝ) ∂(volume : Measure E) =
      -(Module.finrank ℝ E : ℝ) *
        ∫ x, (Real.exp (-f x / t) / Z_t) • u x ^ 2 ∂(volume : Measure E)
    have h1 : (∫ x, (Real.exp (-f x / t) / Z_t) • (u x * ⟪v x, x⟫_ℝ) ∂(volume : Measure E)) =
        Z_t⁻¹ * ∫ x, Real.exp (-f x / t) * (u x * ⟪v x, x⟫_ℝ) ∂volume := by
      rw [← integral_const_mul]; exact integral_congr_ae (.of_forall fun x ↦ by
        simp only [smul_eq_mul, div_eq_mul_inv]; ring)
    have h2 : (∫ x, (Real.exp (-f x / t) / Z_t) • (u x ^ 2) ∂(volume : Measure E)) =
        Z_t⁻¹ * ∫ x, Real.exp (-f x / t) * u x ^ 2 ∂volume := by
      rw [← integral_const_mul]; exact integral_congr_ae (.of_forall fun x ↦ by
        simp only [smul_eq_mul, div_eq_mul_inv]; ring)
    rw [h1, h2]
    have hmul := congrArg (Z_t⁻¹ * ·) hdiv_V
    simp only [mul_zero] at hmul
    have hmul' :
        2 * (Z_t⁻¹ * ∫ x, Real.exp (-f x / t) * (u x * ⟪v x, x⟫_ℝ) ∂volume) +
          (Module.finrank ℝ E : ℝ) *
            (Z_t⁻¹ * ∫ x, Real.exp (-f x / t) * u x ^ 2 ∂volume) = 0 := by
      rw [← hmul]; ring
    linarith [hmul']
  have hlog_norm : Real.log (Z_t / Z_H) * ∫ x, u x ^ 2 ∂μ_t = Real.log (Z_t / Z_H) := by
    rw [show μ_t = gibbsMeasure f t from rfl, hu_norm, mul_one]
  dsimp only [μ_t, Z_t, Z_H] at hent_rel hdir_eq hibp_x hlog_norm
  rw [hent_rel]
  linarith [hgauss, hdir_eq, hibp_x, hlog_norm]

end AnisotropicGaussianComparison

section SmoothCutoffAndIntegrationByParts

/-- Universal radial cutoff gradient constant `K_ζ ≥ 0` independent of `r₀`. -/
def radialCutoffConst : ℝ :=
  (4 / 3) * max
    (Classical.choose ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
      ((Real.smoothTransition.contDiff (n := 1)).continuous_deriv (by norm_num)).continuousOn)) 0

/-- The universal radial cutoff gradient constant `radialCutoffConst` is nonnegative. -/
theorem radialCutoffConst_nonneg : 0 ≤ radialCutoffConst := by
  dsimp [radialCutoffConst]; positivity

/-- Smooth radial cutoff `ζ : E → ℝ` equal to `1` on `B(0, r₀)`, `0` outside `B(0, 2r₀)`, with
uniform gradient bound `‖gradient ζ x‖ ≤ radialCutoffConst / r₀`. -/
theorem exists_radial_cutoff
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {r₀ : ℝ} (hr₀ : 0 < r₀) :
    ∃ ζ : E → ℝ,
      ContDiff ℝ ∞ ζ ∧ HasCompactSupport ζ ∧
      (∀ x : E, 0 ≤ ζ x ∧ ζ x ≤ 1) ∧
      (∀ x : E, ‖x‖ ≤ r₀ → ζ x = 1) ∧
      (∀ x : E, 2 * r₀ ≤ ‖x‖ → ζ x = 0) ∧
      (∀ x : E, ‖x‖ < r₀ → gradient ζ x = 0) ∧
      (∀ x : E, 2 * r₀ < ‖x‖ → gradient ζ x = 0) ∧
      (∀ x : E, ‖gradient ζ x‖ ≤ radialCutoffConst / r₀) := by
  let hM₀ := Classical.choose_spec
    ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
      ((Real.smoothTransition.contDiff (n := 1)).continuous_deriv (by norm_num)).continuousOn)
  let M : ℝ := max (Classical.choose
    ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
      ((Real.smoothTransition.contDiff (n := 1)).continuous_deriv (by norm_num)).continuousOn)) 0
  have hM_nn : 0 ≤ M := le_max_right _ 0
  have hderiv_st (s : ℝ) : |deriv Real.smoothTransition s| ≤ M := by
    rcases lt_or_ge s 0 with hs0 | hs0
    · have hev : (Real.smoothTransition : ℝ → ℝ) =ᶠ[𝓝 s] fun _ ↦ (0 : ℝ) :=
        Filter.eventually_of_mem (Iio_mem_nhds hs0) fun y hy ↦
          Real.smoothTransition.zero_of_nonpos (le_of_lt hy)
      rw [hev.deriv_eq, deriv_const, abs_zero]; exact hM_nn
    · rcases le_or_gt s 1 with hs1 | hs1
      · exact le_trans (by simpa [Real.norm_eq_abs] using hM₀ s ⟨hs0, hs1⟩) (le_max_left _ _)
      · have hev : (Real.smoothTransition : ℝ → ℝ) =ᶠ[𝓝 s] fun _ ↦ (1 : ℝ) :=
          Filter.eventually_of_mem (Ioi_mem_nhds hs1) fun y hy ↦
            Real.smoothTransition.one_of_one_le (le_of_lt hy)
        rw [hev.deriv_eq, deriv_const, abs_zero]; exact hM_nn
  let q : E → ℝ := fun x ↦ (4 * r₀ ^ 2 - ⟪x, x⟫_ℝ) / (3 * r₀ ^ 2)
  let ζ : E → ℝ := fun x ↦ Real.smoothTransition (q x)
  have hq_cinf : ContDiff ℝ ∞ q :=
    (contDiff_const.sub (contDiff_id.inner ℝ contDiff_id)).div_const (3 * r₀ ^ 2)
  have hζ_one : ∀ x : E, ‖x‖ ≤ r₀ → ζ x = 1 := fun x hx ↦ by
    apply Real.smoothTransition.one_of_one_le; dsimp [q]
    rw [real_inner_self_eq_norm_sq, le_div_iff₀ (by positivity)]
    have hsq : ‖x‖ ^ 2 ≤ r₀ ^ 2 := pow_le_pow_left₀ (norm_nonneg x) hx 2
    nlinarith
  have hζ_zero : ∀ x : E, 2 * r₀ ≤ ‖x‖ → ζ x = 0 := fun x hx ↦ by
    apply Real.smoothTransition.zero_of_nonpos; dsimp [q]
    rw [real_inner_self_eq_norm_sq]
    have hsq : (2 * r₀) ^ 2 ≤ ‖x‖ ^ 2 := pow_le_pow_left₀ (by positivity) hx 2
    exact div_nonpos_of_nonpos_of_nonneg (by nlinarith) (by positivity)
  have hζ_cs : HasCompactSupport ζ := by
    refine HasCompactSupport.of_support_subset_isCompact
      (isCompact_closedBall (0 : E) (2 * r₀)) ?_
    intro x hx; rw [Function.mem_support, ne_eq] at hx
    rw [Metric.mem_closedBall, dist_zero_right]
    by_contra hgt; push Not at hgt; exact hx (hζ_zero x hgt.le)
  have hgrad_in (x : E) (hx : ‖x‖ < r₀) : gradient ζ x = 0 := by
    have hev : ζ =ᶠ[𝓝 x] fun _ ↦ (1 : ℝ) :=
      Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds
        (show x ∈ Metric.ball (0 : E) r₀ by simpa [Metric.mem_ball, dist_zero_right] using hx))
        fun y hy ↦ hζ_one y (le_of_lt (by simpa [Metric.mem_ball, dist_zero_right] using hy))
    rw [gradient, hev.fderiv_eq]; simp
  have hgrad_out (x : E) (hx : 2 * r₀ < ‖x‖) : gradient ζ x = 0 := by
    have hev : ζ =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) :=
      Filter.eventually_of_mem (Metric.isClosed_closedBall.isOpen_compl.mem_nhds
        (show x ∈ (Metric.closedBall (0 : E) (2 * r₀))ᶜ by
          simpa [Metric.mem_closedBall, dist_zero_right] using hx))
        fun y hy ↦ hζ_zero y (le_of_lt (by
          simpa [Metric.mem_closedBall, dist_zero_right] using hy))
    rw [gradient, hev.fderiv_eq]; simp
  have hgrad_formula (x : E) :
      gradient ζ x = (deriv Real.smoothTransition (q x) * (-2 / (3 * r₀ ^ 2))) • x := by
    apply ext_inner_right ℝ; intro v
    have hinner_fd : HasFDerivAt (fun y : E ↦ ⟪y, y⟫_ℝ) ((2 : ℝ) • innerSL ℝ x) x := by
      refine ((hasFDerivAt_id x).inner ℝ (hasFDerivAt_id x)).congr_fderiv ?_; ext y
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
        ContinuousLinearMap.id_apply, fderivInnerCLM_apply, smul_apply,
        innerSL_apply_apply, smul_eq_mul, real_inner_comm y x, id_eq]
      ring
    have hq_fd : HasFDerivAt q ((-2 / (3 * r₀ ^ 2)) • innerSL ℝ x) x := by
      have h1 := ((hinner_fd.const_sub (4 * r₀ ^ 2)).mul_const (3 * r₀ ^ 2)⁻¹)
      refine (h1.congr_of_eventuallyEq (.of_forall fun y ↦ by
        simp [q, div_eq_mul_inv])).congr_fderiv ?_
      ext y
      simp only [smul_apply, neg_apply, innerSL_apply_apply, smul_eq_mul]
      field_simp [hr₀.ne']
    have hζ_fd : HasFDerivAt ζ
        (deriv Real.smoothTransition (q x) • ((-2 / (3 * r₀ ^ 2)) • innerSL ℝ x)) x :=
      ((Real.smoothTransition.contDiff (n := 1)).differentiable
        (by norm_num) (q x)).hasDerivAt.comp_hasFDerivAt x hq_fd
    rw [inner_gradient_left, hζ_fd.fderiv, inner_smul_left, conj_trivial]
    simp only [smul_apply, innerSL_apply_apply, smul_eq_mul]; ring
  refine ⟨ζ, Real.smoothTransition.contDiff.comp hq_cinf, hζ_cs,
    fun x ↦ ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩,
    hζ_one, hζ_zero, hgrad_in, hgrad_out, fun x ↦ ?_⟩
  rcases le_or_gt ‖x‖ (2 * r₀) with hx | hx
  · rw [hgrad_formula x, norm_smul, Real.norm_eq_abs, abs_mul, abs_div,
      abs_neg, abs_two, abs_of_pos (by positivity : 0 < 3 * r₀ ^ 2)]
    calc |deriv Real.smoothTransition (q x)| * (2 / (3 * r₀ ^ 2)) * ‖x‖
        ≤ M * (2 / (3 * r₀ ^ 2)) * (2 * r₀) := by gcongr; exact hderiv_st (q x)
      _ = radialCutoffConst / r₀ := by
        dsimp [radialCutoffConst, M]; field_simp [hr₀.ne']; ring
  · rw [hgrad_out x hx, norm_zero]; exact div_nonneg radialCutoffConst_nonneg hr₀.le

/-- **Step 2 small-scale bound** (`main.tex:1030–1044`): on `Metric.ball 0 (3 * r₀)`,
$f(x) \le \frac{1}{2}\langle \nabla f(x), H^{-1}\nabla f(x)\rangle +
\frac{27}{2}\rho(3r_0) r_0^2$. -/
theorem small_scale_f_le_inner_H_inv_grad
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {f : E → ℝ} (hf : ContDiff ℝ 2 f) (hf0 : f 0 = 0) (hgrad0 : gradient f 0 = 0)
    {H_inv : E →L[ℝ] E} (hH_inv_symm : H_inv.toLinearMap.IsSymmetric)
    (hH_invH : ∀ v : E, H_inv (TauCeti.hessianOperator f 0 v) = v)
    (hH_inv_nn : ∀ v : E, 0 ≤ ⟪v, H_inv v⟫_ℝ)
    {r₀ : ℝ} (hr₀ : 0 < r₀) {x : E} (hx : x ∈ Metric.ball (0 : E) (3 * r₀)) :
    f x ≤ (1 / 2) * ⟪gradient f x, H_inv (gradient f x)⟫_ℝ +
      (27 / 2) * hessianModulus f 0 (3 * r₀) * r₀ ^ 2 := by
  let H := TauCeti.hessianOperator f 0
  let ρ := hessianModulus f 0 (3 * r₀)
  have hρ_nn : 0 ≤ ρ := hessianModulus_nonneg hf 0 (by positivity)
  have hx_norm : ‖x‖ ≤ 3 * r₀ := by
    rw [Metric.mem_ball, dist_zero_right] at hx; exact hx.le
  have htay_f := abs_sub_half_inner_hessianOperator_le hf hgrad0 hx
  rw [sub_zero, hf0, sub_zero, abs_le] at htay_f
  have htay_g := norm_gradient_sub_hessianOperator_le hf hgrad0 hx
  rw [sub_zero] at htay_g
  let e : E := gradient f x - H x
  have hg_eq : gradient f x = H x + e := by simp [e]
  have hquad_expand :
      ⟪gradient f x, H_inv (gradient f x)⟫_ℝ =
        ⟪x, H x⟫_ℝ + 2 * ⟪x, e⟫_ℝ + ⟪e, H_inv e⟫_ℝ := by
    rw [hg_eq, map_add, inner_add_left, inner_add_right, inner_add_right, hH_invH x]
    have hsym1 : ⟪H x, H_inv e⟫_ℝ = ⟪x, e⟫_ℝ := by
      have hs : ⟪H x, H_inv e⟫_ℝ = ⟪H_inv (H x), e⟫_ℝ := by
        simpa using (hH_inv_symm (H x) e).symm
      rw [hs, hH_invH x]
    rw [hsym1, real_inner_comm (H x) x, real_inner_comm e x]; ring
  have hcross_le : -2 * ρ * ‖x‖ ^ 2 ≤ 2 * ⟪x, e⟫_ℝ := by
    have habs : |⟪x, e⟫_ℝ| ≤ ρ * ‖x‖ ^ 2 := by
      calc |⟪x, e⟫_ℝ| ≤ ‖x‖ * ‖e‖ := abs_real_inner_le_norm x e
        _ ≤ ‖x‖ * (ρ * ‖x‖) := mul_le_mul_of_nonneg_left htay_g (norm_nonneg x)
        _ = ρ * ‖x‖ ^ 2 := by ring
    linarith [(abs_le.mp habs).1]
  have hx_sq : ‖x‖ ^ 2 ≤ 9 * r₀ ^ 2 := by
    calc ‖x‖ ^ 2 ≤ (3 * r₀) ^ 2 := pow_le_pow_left₀ (norm_nonneg x) hx_norm 2
      _ = 9 * r₀ ^ 2 := by ring
  have hinner_le :
      ⟪x, H x⟫_ℝ ≤ ⟪gradient f x, H_inv (gradient f x)⟫_ℝ + 2 * ρ * ‖x‖ ^ 2 := by
    linarith [hquad_expand, hcross_le, hH_inv_nn e]
  have hf_le1 :
      f x ≤ (1 / 2) * ⟪gradient f x, H_inv (gradient f x)⟫_ℝ + (3 / 2) * ρ * ‖x‖ ^ 2 := by
    linarith [htay_f.2, hinner_le]
  have hrem_le : (3 / 2) * ρ * ‖x‖ ^ 2 ≤ (27 / 2) * ρ * r₀ ^ 2 := by
    nlinarith [mul_nonneg (show (0 : ℝ) ≤ 3 / 2 by norm_num) hρ_nn, hx_sq]
  linarith

/-- **Step 3a interior IBP** (`main.tex:1082–1087`): for any smooth compactly supported cutoff `ζ`
and test function `u`,
$2 \int \zeta u \langle \nabla f, H^{-1} \nabla u\rangle\,d\mu_t =
\frac{1}{t}\int \zeta \langle \nabla f, H^{-1}\nabla f\rangle u^2\,d\mu_t -
\int \zeta\,\mathrm{tr}(H^{-1}\nabla^2 f) u^2\,d\mu_t -
\int \langle \nabla \zeta, H^{-1}\nabla f\rangle u^2\,d\mu_t$. -/
theorem ibp_cutoff_H_inv_gradient
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {f : E → ℝ} (hf : ContDiff ℝ 2 f) {H_inv : E →L[ℝ] E}
    (hH_inv_symm : H_inv.toLinearMap.IsSymmetric)
    {t : ℝ} (_ht : 0 < t)
    (hint : Integrable (fun x ↦ Real.exp (-f x / t)) (volume : Measure E))
    {ζ u : E → ℝ} (hζ : ContDiff ℝ ∞ ζ) (hζcs : HasCompactSupport ζ)
    (hu : ContDiff ℝ ∞ u) (hucs : HasCompactSupport u) :
    let b := stdOrthonormalBasis ℝ E
    2 * ∫ x, ζ x * u x * ⟪gradient f x, H_inv (gradient u x)⟫_ℝ ∂(gibbsMeasure f t) =
      t⁻¹ * ∫ x, ζ x * ⟪gradient f x, H_inv (gradient f x)⟫_ℝ * u x ^ 2 ∂(gibbsMeasure f t) -
        ∫ x, ζ x * (∑ i : Fin (Module.finrank ℝ E),
          ⟪b i, H_inv (TauCeti.hessianOperator f x (b i))⟫_ℝ) * u x ^ 2 ∂(gibbsMeasure f t) -
        ∫ x, ⟪gradient ζ x, H_inv (gradient f x)⟫_ℝ * u x ^ 2 ∂(gibbsMeasure f t) := by
  intro b
  let Z_t : ℝ := gibbsPartition f t
  have hZ_pos : 0 < Z_t := gibbsPartition_pos hint
  let φ : E → ℝ := fun x ↦ ζ x * u x ^ 2 * Real.exp (-f x / t)
  have hf1 : ContDiff ℝ 1 f := hf.of_le (by norm_num)
  have hζ1 : ContDiff ℝ 1 ζ := hζ.of_le (by norm_num)
  have hu1 : ContDiff ℝ 1 u := hu.of_le (by norm_num)
  have hφ_c1 : ContDiff ℝ 1 φ :=
    (hζ1.mul (hu1.pow 2)).mul (Real.contDiff_exp.comp (hf1.neg.div_const t))
  have hφ_cs : HasCompactSupport φ := hζcs.mono fun x hx h0 ↦ hx (by simp [φ, h0])
  have hgradf_c1 : ContDiff ℝ 1 (gradient f) := hf.gradient_right (m := 1) (by norm_num)
  let V : E → E := fun y ↦ φ y • H_inv (gradient f y)
  have hV_c1 : ContDiff ℝ 1 V := hφ_c1.smul (H_inv.contDiff.comp hgradf_c1)
  have hV_cs : HasCompactSupport V := hφ_cs.mono fun x hx h0 ↦ hx (by simp [V, h0])
  have hdiv0 := integral_div_vectorField_eq_zero b hV_c1 hV_cs
  have hdiv_pt (x : E) :
      ∑ i : Fin (Module.finrank ℝ E), ⟪b i, fderiv ℝ V x (b i)⟫_ℝ =
        Real.exp (-f x / t) *
          (2 * (ζ x * u x * ⟪gradient f x, H_inv (gradient u x)⟫_ℝ) -
            t⁻¹ * (ζ x * ⟪gradient f x, H_inv (gradient f x)⟫_ℝ * u x ^ 2) +
            ζ x * (∑ i : Fin (Module.finrank ℝ E),
              ⟪b i, H_inv (TauCeti.hessianOperator f x (b i))⟫_ℝ) * u x ^ 2 +
            ⟪gradient ζ x, H_inv (gradient f x)⟫_ℝ * u x ^ 2) := by
    have hfd_φ (w : E) :
        fderiv ℝ φ x w = Real.exp (-f x / t) *
          (⟪gradient ζ x, w⟫_ℝ * u x ^ 2 +
            2 * ζ x * u x * ⟪gradient u x, w⟫_ℝ -
            t⁻¹ * ζ x * u x ^ 2 * ⟪gradient f x, w⟫_ℝ) := by
      have hexp_at : HasFDerivAt (fun y : E ↦ Real.exp (-f y / t))
          ((-(1 / t) * Real.exp (-f x / t)) • fderiv ℝ f x) x := by
        have h1 := ((hf1.differentiable (by norm_num) x).hasFDerivAt.const_mul (-t⁻¹)).exp
        refine (h1.congr_of_eventuallyEq (.of_forall fun y ↦ by
          simp [div_eq_mul_inv, mul_comm])).congr_fderiv ?_
        ext y; simp only [smul_apply, smul_eq_mul]
        rw [show (-t⁻¹) * f x = -f x / t by simp [div_eq_mul_inv, mul_comm]]; ring
      have hφ_at : HasFDerivAt φ _ x :=
        ((hζ1.differentiable (by norm_num) x).hasFDerivAt.fun_mul
          ((hu1.differentiable (by norm_num) x).hasFDerivAt.pow 2)).fun_mul hexp_at
      rw [hφ_at.fderiv]
      simp only [add_apply, smul_apply, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat,
        ← inner_gradient_left]
      ring
    have hterm (i : Fin (Module.finrank ℝ E)) :
        ⟪b i, fderiv ℝ V x (b i)⟫_ℝ =
          fderiv ℝ φ x (b i) * ⟪b i, H_inv (gradient f x)⟫_ℝ +
            φ x * ⟪b i, H_inv (TauCeti.hessianOperator f x (b i))⟫_ℝ := by
      have hd1 := (hφ_c1.differentiable (by norm_num) x).hasFDerivAt
      have hd2 := H_inv.hasFDerivAt.comp x (hgradf_c1.differentiable (by norm_num) x).hasFDerivAt
      have hV_at : HasFDerivAt V _ x := hd1.fun_smul hd2
      rw [hV_at.fderiv]
      simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.smulRight_apply, TauCeti.fderiv_gradient, inner_add_right,
        inner_smul_right]
      ring
    simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum, hfd_φ]
    have hrew : ∀ i : Fin (Module.finrank ℝ E),
        Real.exp (-f x / t) *
          (⟪gradient ζ x, b i⟫_ℝ * u x ^ 2 +
            2 * ζ x * u x * ⟪gradient u x, b i⟫_ℝ -
            t⁻¹ * ζ x * u x ^ 2 * ⟪gradient f x, b i⟫_ℝ) *
          ⟪b i, H_inv (gradient f x)⟫_ℝ =
        (Real.exp (-f x / t) * u x ^ 2) *
            (⟪gradient ζ x, b i⟫_ℝ * ⟪b i, H_inv (gradient f x)⟫_ℝ) +
          (Real.exp (-f x / t) * (2 * ζ x * u x)) *
            (⟪gradient u x, b i⟫_ℝ * ⟪b i, H_inv (gradient f x)⟫_ℝ) -
          (Real.exp (-f x / t) * (t⁻¹ * ζ x * u x ^ 2)) *
            (⟪gradient f x, b i⟫_ℝ * ⟪b i, H_inv (gradient f x)⟫_ℝ) := fun i ↦ by ring
    simp_rw [hrew, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
      b.sum_inner_mul_inner _ (H_inv (gradient f x))]
    have hsym_fu :
        ⟪gradient u x, H_inv (gradient f x)⟫_ℝ = ⟪gradient f x, H_inv (gradient u x)⟫_ℝ :=
      (hH_inv_symm (gradient u x) (gradient f x)).symm.trans (real_inner_comm _ _)
    rw [hsym_fu]; dsimp [φ]; ring
  rw [integral_congr_ae (.of_forall hdiv_pt)] at hdiv0
  have hint_vol {g : E → ℝ} (hc : Continuous g) (hcs : HasCompactSupport g) :
      Integrable g (volume : Measure E) := hc.integrable_of_hasCompactSupport hcs
  have hexp_cont : Continuous (fun x ↦ Real.exp (-f x / t)) :=
    Real.continuous_exp.comp (hf1.continuous.neg.div_const t)
  have htr_cont : Continuous (fun x : E ↦
      ∑ i : Fin (Module.finrank ℝ E), ⟪b i, H_inv (TauCeti.hessianOperator f x (b i))⟫_ℝ) :=
    continuous_finsetSum _ fun i _ ↦ (innerSL ℝ (b i)).continuous.comp
      (H_inv.continuous.comp
        (((hf.contDiff_hessianOperator (m := 0) (by norm_num)).continuous).clm_apply
          continuous_const))
  have h1_int : Integrable (fun x ↦
      Real.exp (-f x / t) * (2 * (ζ x * u x * ⟪gradient f x, H_inv (gradient u x)⟫_ℝ)))
      (volume : Measure E) :=
    hint_vol (hexp_cont.mul (((hζ1.continuous.mul hu1.continuous).mul
      (hgradf_c1.continuous.inner (H_inv.continuous.comp
        (hu.gradient_right (m := 1) (by norm_num)).continuous))).const_mul 2))
      (hucs.mono fun x hx h0 ↦ hx (by simp [h0]))
  have h2_int : Integrable (fun x ↦
      Real.exp (-f x / t) * (t⁻¹ * (ζ x * ⟪gradient f x, H_inv (gradient f x)⟫_ℝ * u x ^ 2)))
      (volume : Measure E) :=
    hint_vol (hexp_cont.mul (((hζ1.continuous.mul (hgradf_c1.continuous.inner
      (H_inv.continuous.comp hgradf_c1.continuous))).mul (hu1.continuous.pow 2)).const_mul t⁻¹))
      (hζcs.mono fun x hx h0 ↦ hx (by simp [h0]))
  have h3_int : Integrable (fun x ↦
      Real.exp (-f x / t) * (ζ x * (∑ i : Fin (Module.finrank ℝ E),
        ⟪b i, H_inv (TauCeti.hessianOperator f x (b i))⟫_ℝ) * u x ^ 2))
      (volume : Measure E) :=
    hint_vol (hexp_cont.mul ((hζ1.continuous.mul htr_cont).mul (hu1.continuous.pow 2)))
      (hζcs.mono fun x hx h0 ↦ hx (by simp [h0]))
  have h4_int : Integrable (fun x ↦
      Real.exp (-f x / t) * (⟪gradient ζ x, H_inv (gradient f x)⟫_ℝ * u x ^ 2))
      (volume : Measure E) :=
    hint_vol (hexp_cont.mul (((hζ.gradient_right (m := 1) (by norm_num)).continuous.inner
      (H_inv.continuous.comp hgradf_c1.continuous)).mul (hu1.continuous.pow 2)))
      (hζcs.gradient.mono fun x hx h0 ↦ hx (by dsimp only at h0 ⊢; simp [h0]))
  have hpt2 : (fun x ↦ Real.exp (-f x / t) *
        (2 * (ζ x * u x * ⟪gradient f x, H_inv (gradient u x)⟫_ℝ) -
          t⁻¹ * (ζ x * ⟪gradient f x, H_inv (gradient f x)⟫_ℝ * u x ^ 2) +
          ζ x * (∑ i : Fin (Module.finrank ℝ E),
            ⟪b i, H_inv (TauCeti.hessianOperator f x (b i))⟫_ℝ) * u x ^ 2 +
          ⟪gradient ζ x, H_inv (gradient f x)⟫_ℝ * u x ^ 2)) =
      fun x ↦
        Real.exp (-f x / t) * (2 * (ζ x * u x * ⟪gradient f x, H_inv (gradient u x)⟫_ℝ)) -
          Real.exp (-f x / t) *
            (t⁻¹ * (ζ x * ⟪gradient f x, H_inv (gradient f x)⟫_ℝ * u x ^ 2)) +
          Real.exp (-f x / t) * (ζ x * (∑ i : Fin (Module.finrank ℝ E),
            ⟪b i, H_inv (TauCeti.hessianOperator f x (b i))⟫_ℝ) * u x ^ 2) +
          Real.exp (-f x / t) * (⟪gradient ζ x, H_inv (gradient f x)⟫_ℝ * u x ^ 2) :=
    funext fun x ↦ by ring
  rw [hpt2, integral_add (integrable_fun_add (integrable_fun_sub h1_int h2_int) h3_int) h4_int,
    integral_add (integrable_fun_sub h1_int h2_int) h3_int, integral_sub h1_int h2_int] at hdiv0
  have ha :
      (∫ x, Real.exp (-f x / t) * (2 * (ζ x * u x * ⟪gradient f x, H_inv (gradient u x)⟫_ℝ))
          ∂(volume : Measure E)) =
        2 * ∫ x, Real.exp (-f x / t) *
          (ζ x * u x * ⟪gradient f x, H_inv (gradient u x)⟫_ℝ) ∂volume := by
    rw [← integral_const_mul]; exact integral_congr_ae (.of_forall fun x ↦ by ring)
  have hb :
      (∫ x, Real.exp (-f x / t) *
            (t⁻¹ * (ζ x * ⟪gradient f x, H_inv (gradient f x)⟫_ℝ * u x ^ 2))
          ∂(volume : Measure E)) =
        t⁻¹ * ∫ x, Real.exp (-f x / t) *
          (ζ x * ⟪gradient f x, H_inv (gradient f x)⟫_ℝ * u x ^ 2) ∂volume := by
    rw [← integral_const_mul]; exact integral_congr_ae (.of_forall fun x ↦ by ring)
  rw [ha, hb] at hdiv0
  rw [gibbsMeasure_def, integral_tilted, integral_tilted, integral_tilted, integral_tilted]
  simp_rw [← gibbsPartition_def]
  change 2 * ∫ x, (Real.exp (-f x / t) / Z_t) •
        (ζ x * u x * ⟪gradient f x, H_inv (gradient u x)⟫_ℝ) ∂(volume : Measure E) =
      t⁻¹ * ∫ x, (Real.exp (-f x / t) / Z_t) •
        (ζ x * ⟪gradient f x, H_inv (gradient f x)⟫_ℝ * u x ^ 2) ∂(volume : Measure E) -
      ∫ x, (Real.exp (-f x / t) / Z_t) • (ζ x * (∑ i : Fin (Module.finrank ℝ E),
        ⟪b i, H_inv (TauCeti.hessianOperator f x (b i))⟫_ℝ) * u x ^ 2) ∂(volume : Measure E) -
      ∫ x, (Real.exp (-f x / t) / Z_t) •
        (⟪gradient ζ x, H_inv (gradient f x)⟫_ℝ * u x ^ 2) ∂(volume : Measure E)
  have hnorm_int (g : E → ℝ) :
      (∫ x, (Real.exp (-f x / t) / Z_t) • g x ∂(volume : Measure E)) =
        Z_t⁻¹ * ∫ x, Real.exp (-f x / t) * g x ∂volume := by
    rw [← integral_const_mul]; refine integral_congr_ae (.of_forall fun x ↦ ?_)
    simp only [smul_eq_mul, div_eq_mul_inv]; ring
  rw [hnorm_int, hnorm_int, hnorm_int, hnorm_int]
  have hmul := congrArg (Z_t⁻¹ * ·) hdiv0
  simp only [mul_zero] at hmul
  linarith [show 2 * (Z_t⁻¹ * ∫ x, Real.exp (-f x / t) *
        (ζ x * u x * ⟪gradient f x, H_inv (gradient u x)⟫_ℝ) ∂volume) -
      t⁻¹ * (Z_t⁻¹ * ∫ x, Real.exp (-f x / t) *
        (ζ x * ⟪gradient f x, H_inv (gradient f x)⟫_ℝ * u x ^ 2) ∂volume) +
      (Z_t⁻¹ * ∫ x, Real.exp (-f x / t) * (ζ x * (∑ i : Fin (Module.finrank ℝ E),
        ⟪b i, H_inv (TauCeti.hessianOperator f x (b i))⟫_ℝ) * u x ^ 2) ∂volume) +
      (Z_t⁻¹ * ∫ x, Real.exp (-f x / t) *
        (⟪gradient ζ x, H_inv (gradient f x)⟫_ℝ * u x ^ 2) ∂volume) = 0 from by
    rw [← hmul]; ring]

/-- **Step 3b exterior IBP** (`main.tex:1112–1116`): for any smooth compactly supported cutoff `ζ`
and test function `u`,
$2 \int (1 - \zeta) u \langle \nabla f, \nabla u\rangle\,d\mu_t =
\frac{1}{t}\int (1 - \zeta) \|\nabla f\|^2 u^2\,d\mu_t -
\int (1 - \zeta)(\Delta f) u^2\,d\mu_t +
\int \langle \nabla \zeta, \nabla f\rangle u^2\,d\mu_t$. -/
theorem ibp_one_sub_cutoff_gradient
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {f : E → ℝ} (hf : ContDiff ℝ 2 f) {t : ℝ} (ht : 0 < t)
    (hint : Integrable (fun x ↦ Real.exp (-f x / t)) (volume : Measure E))
    {ζ u : E → ℝ} (hζ : ContDiff ℝ ∞ ζ) (hζcs : HasCompactSupport ζ)
    (hu : ContDiff ℝ ∞ u) (hucs : HasCompactSupport u) :
    2 * ∫ x, (1 - ζ x) * u x * ⟪gradient f x, gradient u x⟫_ℝ ∂(gibbsMeasure f t) =
      t⁻¹ * ∫ x, (1 - ζ x) * ‖gradient f x‖ ^ 2 * u x ^ 2 ∂(gibbsMeasure f t) -
        ∫ x, (1 - ζ x) * Δ f x * u x ^ 2 ∂(gibbsMeasure f t) +
        ∫ x, ⟪gradient ζ x, gradient f x⟫_ℝ * u x ^ 2 ∂(gibbsMeasure f t) := by
  have h1 := integral_inner_gradient_mul_sq_gibbsMeasure hf ht hint hu hucs
  have hid_symm : (ContinuousLinearMap.id ℝ E).toLinearMap.IsSymmetric := fun _ _ ↦ rfl
  have h2 := ibp_cutoff_H_inv_gradient hf hid_symm ht hint hζ hζcs hu hucs
  dsimp only [ContinuousLinearMap.id_apply] at h2
  have hu_diff : Differentiable ℝ u := hu.differentiable (by norm_num)
  have hsq_lhs : ∫ x, ⟪gradient f x, gradient (fun y ↦ u y ^ 2) x⟫_ℝ ∂(gibbsMeasure f t) =
      2 * ∫ x, u x * ⟪gradient f x, gradient u x⟫_ℝ ∂(gibbsMeasure f t) := by
    rw [← integral_const_mul]; refine integral_congr_ae (.of_forall fun x ↦ ?_); dsimp only
    have hgrad_sq : gradient (fun y ↦ u y ^ 2) x = (2 * u x) • gradient u x := by
      apply ext_inner_right ℝ; intro v
      rw [inner_gradient_left, inner_smul_left, inner_gradient_left, conj_trivial,
        show (fun y ↦ u y ^ 2) = fun y ↦ u y * u y from funext fun y ↦ sq (u y),
        fderiv_fun_mul (hu_diff x) (hu_diff x)]
      simp only [add_apply, smul_apply, smul_eq_mul]
      ring
    rw [hgrad_sq, inner_smul_right]; ring
  have hlap_eq : ∀ x : E,
      (∑ i : Fin (Module.finrank ℝ E),
        ⟪stdOrthonormalBasis ℝ E i,
          TauCeti.hessianOperator f x (stdOrthonormalBasis ℝ E i)⟫_ℝ) = Δ f x := fun x ↦ by
    rw [TauCeti.laplacian_eq_traceL f x, TauCeti.traceL_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [real_inner_comm, TauCeti.inner_hessianOperator_left]
  simp_rw [hlap_eq] at h2
  have hu_cs2 : HasCompactSupport (fun x ↦ u x ^ 2) :=
    hucs.mono fun x hx h0 ↦ hx (by simp [h0])
  have hint_gibbs {g : E → ℝ} (hg_cont : Continuous g) (hg_cs : HasCompactSupport g) :
      Integrable g (gibbsMeasure f t) := by
    rw [gibbsMeasure_def, integrable_tilted_iff hint]
    exact ((Real.continuous_exp.comp
      (hf.continuous.neg.div_const t)).mul hg_cont).integrable_of_hasCompactSupport
      (hg_cs.mono fun x hx h0 ↦ hx (by simp [h0]))
  have hgf_cont := (hf.gradient_right (m := 1) (by norm_num)).continuous
  have hgu_cont := (hu.gradient_right (m := 1) (by norm_num)).continuous
  have hlap_cont : Continuous (Δ f) := by
    rw [show Δ f = fun x ↦ TauCeti.traceL (fderiv ℝ (fderiv ℝ f) x) from
      funext fun x ↦ TauCeti.laplacian_eq_traceL f x]
    exact TauCeti.traceL.continuous.comp
      ((hf.fderiv_right (m := 1) (by norm_num)).continuous_fderiv (by norm_num))
  have hsplit1 :
      ∫ x, u x * ⟪gradient f x, gradient u x⟫_ℝ ∂(gibbsMeasure f t) =
        ∫ x, ζ x * u x * ⟪gradient f x, gradient u x⟫_ℝ ∂(gibbsMeasure f t) +
          ∫ x, (1 - ζ x) * u x * ⟪gradient f x, gradient u x⟫_ℝ ∂(gibbsMeasure f t) := by
    have ha : Integrable (fun x ↦ ζ x * u x * ⟪gradient f x, gradient u x⟫_ℝ)
        (gibbsMeasure f t) :=
      hint_gibbs ((hζ.continuous.mul hu.continuous).mul (hgf_cont.inner hgu_cont))
        (hζcs.mono fun x hx h0 ↦ hx (by simp [h0]))
    have hb : Integrable (fun x ↦ (1 - ζ x) * u x * ⟪gradient f x, gradient u x⟫_ℝ)
        (gibbsMeasure f t) :=
      hint_gibbs (((continuous_const.sub hζ.continuous).mul hu.continuous).mul
        (hgf_cont.inner hgu_cont)) (hucs.mono fun x hx h0 ↦ hx (by simp [h0]))
    rw [← integral_add ha hb]
    exact integral_congr_ae (.of_forall fun x ↦ by ring)
  have hsplit2 :
      ∫ x, ‖gradient f x‖ ^ 2 * u x ^ 2 ∂(gibbsMeasure f t) =
        ∫ x, ζ x * ⟪gradient f x, gradient f x⟫_ℝ * u x ^ 2 ∂(gibbsMeasure f t) +
          ∫ x, (1 - ζ x) * ‖gradient f x‖ ^ 2 * u x ^ 2 ∂(gibbsMeasure f t) := by
    have ha : Integrable (fun x ↦ ζ x * ⟪gradient f x, gradient f x⟫_ℝ * u x ^ 2)
        (gibbsMeasure f t) :=
      hint_gibbs ((hζ.continuous.mul (hgf_cont.inner hgf_cont)).mul (hu.continuous.pow 2))
        (hζcs.mono fun x hx h0 ↦ hx (by simp [h0]))
    have hb : Integrable (fun x ↦ (1 - ζ x) * ‖gradient f x‖ ^ 2 * u x ^ 2)
        (gibbsMeasure f t) :=
      hint_gibbs (((continuous_const.sub hζ.continuous).mul
        (hgf_cont.norm.pow 2)).mul (hu.continuous.pow 2))
        (hu_cs2.mono fun x hx h0 ↦ hx (by simp [h0]))
    rw [← integral_add ha hb]
    exact integral_congr_ae (.of_forall fun x ↦ by
      dsimp only; rw [real_inner_self_eq_norm_sq]; ring)
  have hsplit3 :
      ∫ x, Δ f x * u x ^ 2 ∂(gibbsMeasure f t) =
        ∫ x, ζ x * Δ f x * u x ^ 2 ∂(gibbsMeasure f t) +
          ∫ x, (1 - ζ x) * Δ f x * u x ^ 2 ∂(gibbsMeasure f t) := by
    have ha : Integrable (fun x ↦ ζ x * Δ f x * u x ^ 2) (gibbsMeasure f t) :=
      hint_gibbs ((hζ.continuous.mul hlap_cont).mul (hu.continuous.pow 2))
        (hζcs.mono fun x hx h0 ↦ hx (by simp [h0]))
    have hb : Integrable (fun x ↦ (1 - ζ x) * Δ f x * u x ^ 2) (gibbsMeasure f t) :=
      hint_gibbs (((continuous_const.sub hζ.continuous).mul hlap_cont).mul
        (hu.continuous.pow 2)) (hu_cs2.mono fun x hx h0 ↦ hx (by simp [h0]))
    rw [← integral_add ha hb]
    exact integral_congr_ae (.of_forall fun x ↦ by ring)
  rw [hsq_lhs, hsplit1, hsplit2, hsplit3, one_div] at h1
  linarith

/-- **Step 4 gradient-squared bound** (`main.tex:1160–1178`): for `0 < t < (4 * L₁)⁻¹`,
$\int \|\nabla f\|^2 u^2\,d\mu_t \le \frac{4 t^2}{1 - 2 L_1 t} \int \|\nabla u\|^2\,d\mu_t +
\frac{2 L_0 t}{1 - 2 L_1 t} \int u^2\,d\mu_t$. -/
theorem integral_norm_gradient_sq_mul_sq_le
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {f : E → ℝ} (hf : ContDiff ℝ 2 f) {L₀ L₁ : ℝ} (hL₁ : 0 < L₁)
    (hlap : ∀ x : E, Δ f x ≤ L₀ + L₁ * ‖gradient f x‖ ^ 2)
    {t : ℝ} (ht : 0 < t) (ht_small : t < (4 * L₁)⁻¹)
    (hint : Integrable (fun x ↦ Real.exp (-f x / t)) (volume : Measure E))
    {u : E → ℝ} (hu : ContDiff ℝ ∞ u) (hucs : HasCompactSupport u) :
    ∫ x, ‖gradient f x‖ ^ 2 * u x ^ 2 ∂(gibbsMeasure f t) ≤
      (4 * t ^ 2 / (1 - 2 * L₁ * t)) * ∫ x, ‖fderiv ℝ u x‖ ^ 2 ∂(gibbsMeasure f t) +
        (2 * L₀ * t / (1 - 2 * L₁ * t)) * ∫ x, u x ^ 2 ∂(gibbsMeasure f t) := by
  have hibp := integral_inner_gradient_mul_gibbsMeasure hf ht hint hu hucs
  have hu_cs2 : HasCompactSupport (fun x ↦ u x ^ 2) :=
    hucs.mono fun x hx h0 ↦ hx (by simp [h0])
  have hint_gibbs {g : E → ℝ} (hg_cont : Continuous g) (hg_cs : HasCompactSupport g) :
      Integrable g (gibbsMeasure f t) := by
    rw [gibbsMeasure_def, integrable_tilted_iff hint]
    exact ((Real.continuous_exp.comp
      (hf.continuous.neg.div_const t)).mul hg_cont).integrable_of_hasCompactSupport
      (hg_cs.mono fun x hx h0 ↦ hx (by simp [h0]))
  have hgf_cont := (hf.gradient_right (m := 1) (by norm_num)).continuous
  have hgu_cont := (hu.gradient_right (m := 1) (by norm_num)).continuous
  have hlap_cont : Continuous (Δ f) := by
    rw [show Δ f = fun x ↦ TauCeti.traceL (fderiv ℝ (fderiv ℝ f) x) from
      funext fun x ↦ TauCeti.laplacian_eq_traceL f x]
    exact TauCeti.traceL.continuous.comp
      ((hf.fderiv_right (m := 1) (by norm_num)).continuous_fderiv (by norm_num))
  have hint_cross := hint_gibbs ((hgf_cont.inner hgu_cont).mul hu.continuous)
    (hucs.mono fun x hx h0 ↦ hx (by simp [h0]))
  have hint_gf2 := hint_gibbs ((hgf_cont.norm.pow 2).mul (hu.continuous.pow 2))
    (hu_cs2.mono fun x hx h0 ↦ hx (by simp [h0]))
  have hint_u2 := hint_gibbs (hu.continuous.pow 2) hu_cs2
  have hint_lap := hint_gibbs (hlap_cont.mul (hu.continuous.pow 2))
    (hu_cs2.mono fun x hx h0 ↦ hx (by simp [h0]))
  have hint_gu2 := hint_gibbs (((hu.continuous_fderiv (by norm_num)).norm).pow 2)
    ((hucs.fderiv (𝕜 := ℝ)).mono fun x hx h0 ↦ hx (by simp [h0]))
  have hcross_le :
      ∫ x, ⟪gradient f x, gradient u x⟫_ℝ * u x ∂(gibbsMeasure f t) ≤
        (1 / (4 * t)) * ∫ x, ‖gradient f x‖ ^ 2 * u x ^ 2 ∂(gibbsMeasure f t) +
          t * ∫ x, ‖fderiv ℝ u x‖ ^ 2 ∂(gibbsMeasure f t) := by
    have hm := integral_mono hint_cross
      ((hint_gf2.const_mul (1 / (4 * t))).add (hint_gu2.const_mul t)) fun x ↦ by
        have hgu_norm : ‖gradient u x‖ = ‖fderiv ℝ u x‖ := norm_gradient_eq_norm_fderiv u x
        have hcs : |⟪gradient f x, gradient u x⟫_ℝ * u x| ≤
            (‖gradient f x‖ * |u x|) * ‖fderiv ℝ u x‖ := by
          rw [abs_mul, ← hgu_norm]
          calc |⟪gradient f x, gradient u x⟫_ℝ| * |u x|
              ≤ (‖gradient f x‖ * ‖gradient u x‖) * |u x| :=
                mul_le_mul_of_nonneg_right (abs_real_inner_le_norm _ _) (abs_nonneg _)
            _ = (‖gradient f x‖ * |u x|) * ‖gradient u x‖ := by ring
        have hamgm : (‖gradient f x‖ * |u x|) * ‖fderiv ℝ u x‖ ≤
            (1 / (4 * t)) * (‖gradient f x‖ ^ 2 * u x ^ 2) + t * ‖fderiv ℝ u x‖ ^ 2 := by
          have hsq : 0 ≤ (‖gradient f x‖ * |u x| - 2 * t * ‖fderiv ℝ u x‖) ^ 2 := sq_nonneg _
          rw [show (1 / (4 * t)) * (‖gradient f x‖ ^ 2 * u x ^ 2) + t * ‖fderiv ℝ u x‖ ^ 2 =
              (‖gradient f x‖ ^ 2 * u x ^ 2 + 4 * t ^ 2 * ‖fderiv ℝ u x‖ ^ 2) / (4 * t) by
            field_simp [ht.ne'], le_div_iff₀ (by positivity)]
          nlinarith [sq_abs (u x)]
        exact (le_abs_self _).trans (hcs.trans hamgm)
    dsimp only [Pi.add_apply] at hm
    rwa [integral_add (hint_gf2.const_mul _) (hint_gu2.const_mul _),
      integral_const_mul, integral_const_mul] at hm
  have hlap_le :
      ∫ x, Δ f x * u x ^ 2 ∂(gibbsMeasure f t) ≤
        L₀ * ∫ x, u x ^ 2 ∂(gibbsMeasure f t) +
          L₁ * ∫ x, ‖gradient f x‖ ^ 2 * u x ^ 2 ∂(gibbsMeasure f t) := by
    have hm := integral_mono hint_lap
      ((hint_u2.const_mul L₀).add (hint_gf2.const_mul L₁)) fun x ↦ by
        dsimp only [Pi.add_apply, Pi.mul_apply, Pi.pow_apply]
        have h1 := mul_le_mul_of_nonneg_right (hlap x) (sq_nonneg (u x))
        linarith [show (L₀ + L₁ * ‖gradient f x‖ ^ 2) * u x ^ 2 =
          L₀ * u x ^ 2 + L₁ * (‖gradient f x‖ ^ 2 * u x ^ 2) by ring]
    dsimp only [Pi.add_apply] at hm
    rwa [integral_add (hint_u2.const_mul _) (hint_gf2.const_mul _),
      integral_const_mul, integral_const_mul] at hm
  have hden_pos : 0 < 1 - 2 * L₁ * t := by
    have hlt : t * (4 * L₁) < 1 :=
      (lt_div_iff₀ (by positivity : 0 < 4 * L₁)).mp (by simpa [one_div] using ht_small)
    linarith
  have hcomb : (1 - 2 * L₁ * t) * ∫ x, ‖gradient f x‖ ^ 2 * u x ^ 2 ∂(gibbsMeasure f t) ≤
      4 * t ^ 2 * ∫ x, ‖fderiv ℝ u x‖ ^ 2 ∂(gibbsMeasure f t) +
        2 * L₀ * t * ∫ x, u x ^ 2 ∂(gibbsMeasure f t) := by
    have h4t := mul_le_mul_of_nonneg_left
      (show (1 / (2 * t)) * ∫ x, ‖gradient f x‖ ^ 2 * u x ^ 2 ∂(gibbsMeasure f t) ≤
          ((1 / (4 * t)) * ∫ x, ‖gradient f x‖ ^ 2 * u x ^ 2 ∂(gibbsMeasure f t) +
            t * ∫ x, ‖fderiv ℝ u x‖ ^ 2 ∂(gibbsMeasure f t)) +
          (1 / 2) * (L₀ * ∫ x, u x ^ 2 ∂(gibbsMeasure f t) +
            L₁ * ∫ x, ‖gradient f x‖ ^ 2 * u x ^ 2 ∂(gibbsMeasure f t)) by linarith)
      (by positivity : 0 ≤ 4 * t)
    have hlhs_eq :
        4 * t * ((1 / (2 * t)) * ∫ x, ‖gradient f x‖ ^ 2 * u x ^ 2 ∂(gibbsMeasure f t)) =
          2 * ∫ x, ‖gradient f x‖ ^ 2 * u x ^ 2 ∂(gibbsMeasure f t) := by
      field_simp [ht.ne']; ring
    have hrhs_eq :
        4 * t * (((1 / (4 * t)) * ∫ x, ‖gradient f x‖ ^ 2 * u x ^ 2 ∂(gibbsMeasure f t) +
            t * ∫ x, ‖fderiv ℝ u x‖ ^ 2 ∂(gibbsMeasure f t)) +
          (1 / 2) * (L₀ * ∫ x, u x ^ 2 ∂(gibbsMeasure f t) +
            L₁ * ∫ x, ‖gradient f x‖ ^ 2 * u x ^ 2 ∂(gibbsMeasure f t))) =
          (1 + 2 * L₁ * t) * ∫ x, ‖gradient f x‖ ^ 2 * u x ^ 2 ∂(gibbsMeasure f t) +
            4 * t ^ 2 * ∫ x, ‖fderiv ℝ u x‖ ^ 2 ∂(gibbsMeasure f t) +
            2 * L₀ * t * ∫ x, u x ^ 2 ∂(gibbsMeasure f t) := by
      field_simp [ht.ne']; ring
    rw [hlhs_eq, hrhs_eq] at h4t; linarith
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, le_div_iff₀ hden_pos]
  linarith [show (∫ x, ‖gradient f x‖ ^ 2 * u x ^ 2 ∂(gibbsMeasure f t)) * (1 - 2 * L₁ * t) =
    (1 - 2 * L₁ * t) * ∫ x, ‖gradient f x‖ ^ 2 * u x ^ 2 ∂(gibbsMeasure f t) by ring]

end SmoothCutoffAndIntegrationByParts

end Papers.arxiv_2411_11415
