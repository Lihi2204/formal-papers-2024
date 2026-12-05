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

public import Papers.arxiv_2405_01441.GaussianBochnerIdentity

import Mathlib.Analysis.InnerProductSpace.Calculus
import Papers.arxiv_2405_01441.MehlerSemigroup

/-!
# Gaussian Poincaré--Korn Inequality on $C^3_c$ Vector Fields

Hilbert--Schmidt adjoint polarity, linear Gaussian integration by parts, compact-support $C^3$
derivative bounds, the Hilbert--Schmidt evaluation functional, and the Gaussian Poincaré--Korn
inequality for compactly supported $C^3$ vector fields, supporting Thomas A. Courtade and Max Fathi,
*Stability of the Poincaré--Korn inequality* (`arXiv:2405.01441v1`,
`main.tex`), proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2405_01441.eucHsInner_adjoint_left`: adjoint identity
  $\langle A^\dagger, B\rangle_{\mathrm{HS}} = \langle A, B^\dagger\rangle_{\mathrm{HS}}$.
- `Papers.arxiv_2405_01441.selfAdjoint_of_eucHsInner_antisym_eq_zero`: an operator orthogonal
  to `antisymCLMSubmodule E` in `eucHsInner` is self-adjoint.
- `Papers.arxiv_2405_01441.gaussian_ibp_clm`: $\int \langle v(x), B x\rangle\,d\gamma =
  \int \langle Dv(x), B\rangle_{\mathrm{HS}}\,d\gamma$.
- `Papers.arxiv_2405_01441.exists_norm_le_of_compact_support`,
  `Papers.arxiv_2405_01441.contDiff_hasCompactSupport_bounds`: global uniform bounds on compactly
  supported $C^3$ vector fields and their derivatives up to order $3$.
- `Papers.arxiv_2405_01441.eucHsInnerCLM`: continuous linear functional $T \mapsto
  \langle M, T\rangle_{\mathrm{HS}}$ on `E →L[ℝ] E`.
- `Papers.arxiv_2405_01441.poincareKorn_contDiff_hasCompactSupport`: Gaussian Poincaré--Korn
  inequality $\int \|w - a_w\|^2\,d\gamma \le 2\int \|\nabla_s w_0\|_{\mathrm{HS}}^2\,d\gamma$
  for $w_0 \in C^3_c(E, E)$.

## Source correspondence

- Section 1 (`main.tex` lines 105--110, Proposition 1 Part A): $C_{PK}(\gamma) \le 1$ on $C^3_c$
  fields.

## Formalization Notes

See `Papers/arxiv_2405_01441/PoincareKorn.lean` and `README.md#formalization-notes`.
-/

public section

noncomputable section

namespace Papers.arxiv_2405_01441

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ContDiff ENNReal InnerProductSpace NNReal RealInnerProductSpace

/-! ### 1. Hilbert--Schmidt Adjoint Polarity and Linear Gaussian Integration by Parts -/

section HsAdjoint

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Hilbert--Schmidt adjoint symmetry:
$\langle A^\dagger, B\rangle_{\mathrm{HS}} = \langle A, B^\dagger\rangle_{\mathrm{HS}}$. -/
theorem eucHsInner_adjoint_left (A B : E →L[ℝ] E) :
    eucHsInner (ContinuousLinearMap.adjoint A) B =
      eucHsInner A (ContinuousLinearMap.adjoint B) := by
  let b := stdOrthonormalBasis ℝ E
  have hl : eucHsInner (ContinuousLinearMap.adjoint A) B =
      ∑ j : Fin (Module.finrank ℝ E), ∑ k : Fin (Module.finrank ℝ E),
        ⟪b j, A (b k)⟫_ℝ * ⟪b k, B (b j)⟫_ℝ := by
    rw [eucHsInner_def]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [ContinuousLinearMap.adjoint_inner_left]
    conv_lhs => rw [← b.sum_repr' (B (b j))]
    simp only [map_sum, map_smul, inner_sum, inner_smul_right]
    refine Finset.sum_congr rfl fun k _ ↦ by ring
  have hr : eucHsInner A (ContinuousLinearMap.adjoint B) =
      ∑ k : Fin (Module.finrank ℝ E), ∑ j : Fin (Module.finrank ℝ E),
        ⟪b j, A (b k)⟫_ℝ * ⟪b k, B (b j)⟫_ℝ := by
    rw [eucHsInner_def]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    change ⟪A (b k), ContinuousLinearMap.adjoint B (b k)⟫_ℝ = _
    rw [ContinuousLinearMap.adjoint_inner_right]
    conv_lhs => rw [← b.sum_repr' (A (b k))]
    simp only [map_sum, map_smul, sum_inner, inner_smul_left, RCLike.conj_to_real]
    refine Finset.sum_congr rfl fun j _ ↦ by rw [real_inner_comm (B (b j))]
  rw [hl, hr, Finset.sum_comm]

/-- If `M : E →L[ℝ] E` is Hilbert--Schmidt orthogonal to every antisymmetric operator
$B \in \mathcal{A}$, then $M$ is self-adjoint ($M^\dagger = M$). -/
theorem selfAdjoint_of_eucHsInner_antisym_eq_zero {M : E →L[ℝ] E}
    (hM : ∀ B ∈ antisymCLMSubmodule E, eucHsInner M B = 0) :
    ContinuousLinearMap.adjoint M = M := by
  let B : E →L[ℝ] E := M - ContinuousLinearMap.adjoint M
  have hB_mem : B ∈ antisymCLMSubmodule E := by
    rw [mem_antisymCLMSubmodule_iff]; simp [B]
  have hMB : eucHsInner M B = 0 := hM B hB_mem
  have hadjMB : eucHsInner (ContinuousLinearMap.adjoint M) B = 0 := by
    rw [eucHsInner_adjoint_left, mem_antisymCLMSubmodule_iff.mp hB_mem, eucHsInner_def]
    simp only [neg_apply, inner_neg_right, Finset.sum_neg_distrib, neg_eq_zero]
    rw [← eucHsInner_def]; exact hMB
  have hBB : TauCeti.PDE.eucHsSq B = 0 := by
    rw [← eucHsInner_self_eq_eucHsSq]
    have hsub : eucHsInner B B = eucHsInner M B - eucHsInner (ContinuousLinearMap.adjoint M) B :=
      eucHsInner_sub_left M (ContinuousLinearMap.adjoint M) B
    linarith
  have hop : ‖B‖ ^ 2 ≤ 0 := hBB ▸ TauCeti.PDE.opNorm_sq_le_eucHsSq B
  have hB0 : B = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hop (sq_nonneg _)))
  exact (sub_eq_zero.mp hB0).symm

end HsAdjoint

section LinearGaussianIBP

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Gaussian integration by parts against a linear vector field $x \mapsto B x$:
$\int \langle v(x), B x\rangle\,d\gamma = \int \langle Dv(x), B\rangle_{\mathrm{HS}}\,d\gamma$. -/
theorem gaussian_ibp_clm {v : E → E} (hv : ContDiff ℝ 1 v)
    {A₀ A₁ B₀ : ℝ} (hA : ∀ x : E, ‖v x‖ ≤ A₀ + A₁ * ‖x‖)
    (hB₀ : ∀ x : E, ‖fderiv ℝ v x‖ ≤ B₀) (B : E →L[ℝ] E) :
    ∫ x, ⟪v x, B x⟫_ℝ ∂stdGaussian E =
      ∫ x, eucHsInner (fderiv ℝ v x) B ∂stdGaussian E := by
  let γ := stdGaussian E; let b := stdOrthonormalBasis ℝ E
  have hB0 : 0 ≤ B₀ := (norm_nonneg (fderiv ℝ v 0)).trans (hB₀ 0)
  let A₀' : ℝ := max A₀ 0; let A₁' : ℝ := max A₁ 0
  have hA₀'_nn : 0 ≤ A₀' := le_max_right A₀ 0; have hA₁'_nn : 0 ≤ A₁' := le_max_right A₁ 0
  have hA' (x : E) : ‖v x‖ ≤ A₀' + A₁' * ‖x‖ :=
    (hA x).trans (add_le_add (le_max_left A₀ 0)
      (mul_le_mul_of_nonneg_right (le_max_left A₁ 0) (norm_nonneg x)))
  have hpt (x : E) :
      ⟪v x, B x⟫_ℝ = ∑ j : Fin (Module.finrank ℝ E), ⟪x, b j⟫_ℝ * ⟪v x, B (b j)⟫_ℝ := by
    calc ⟪v x, B x⟫_ℝ = ⟪v x, B (∑ j, ⟪b j, x⟫_ℝ • b j)⟫_ℝ := by rw [b.sum_repr' x]
      _ = ∑ j : Fin (Module.finrank ℝ E), ⟪x, b j⟫_ℝ * ⟪v x, B (b j)⟫_ℝ := by
        simp only [map_sum, map_smul, inner_sum, inner_smul_right, real_inner_comm]
  have hint_term (j : Fin (Module.finrank ℝ E)) :
      Integrable (fun x ↦ ⟪x, b j⟫_ℝ * ⟪v x, B (b j)⟫_ℝ) γ := by
    refine integrable_of_poly_bound_stdGaussian (C := (A₀' + A₁') * ‖B (b j)‖ + 1) (k := 2)
      ((continuous_id.inner continuous_const).mul
        (hv.continuous.inner continuous_const)).aestronglyMeasurable fun x ↦ ?_
    have hxj : |⟪x, b j⟫_ℝ| ≤ ‖x‖ :=
      (abs_real_inner_le_norm x (b j)).trans_eq (by rw [b.orthonormal.1 j, mul_one])
    have hin : |⟪v x, B (b j)⟫_ℝ| ≤ (A₀' + A₁' * ‖x‖) * ‖B (b j)‖ :=
      (abs_real_inner_le_norm (v x) (B (b j))).trans
        (mul_le_mul_of_nonneg_right (hA' x) (norm_nonneg _))
    have hpoly : ‖x‖ * (A₀' + A₁' * ‖x‖) ≤ (A₀' + A₁') * (1 + ‖x‖ ^ 2) := by
      nlinarith [hA₀'_nn, hA₁'_nn, sq_nonneg (‖x‖ - 1)]
    rw [abs_mul]
    calc |⟪x, b j⟫_ℝ| * |⟪v x, B (b j)⟫_ℝ|
        ≤ (‖x‖ * (A₀' + A₁' * ‖x‖)) * ‖B (b j)‖ := by
          calc _ ≤ ‖x‖ * ((A₀' + A₁' * ‖x‖) * ‖B (b j)‖) := by gcongr
            _ = _ := by ring
      _ ≤ ((A₀' + A₁') * (1 + ‖x‖ ^ 2)) * ‖B (b j)‖ :=
          mul_le_mul_of_nonneg_right hpoly (norm_nonneg _)
      _ ≤ ((A₀' + A₁') * ‖B (b j)‖ + 1) * (1 + ‖x‖ ^ 2) := by nlinarith [sq_nonneg ‖x‖]
  have hint_hs (j : Fin (Module.finrank ℝ E)) :
      Integrable (fun x ↦ ⟪fderiv ℝ v x (b j), B (b j)⟫_ℝ) γ :=
    Integrable.of_bound
      ((((hv.continuous_fderiv one_ne_zero).clm_apply continuous_const).inner
        continuous_const).aestronglyMeasurable)
      (B₀ * ‖B (b j)‖) (ae_of_all _ fun x ↦ by
        rw [Real.norm_eq_abs]
        calc |⟪fderiv ℝ v x (b j), B (b j)⟫_ℝ|
            ≤ ‖fderiv ℝ v x (b j)‖ * ‖B (b j)‖ := abs_real_inner_le_norm _ _
          _ ≤ (‖fderiv ℝ v x‖ * ‖b j‖) * ‖B (b j)‖ :=
              mul_le_mul_of_nonneg_right ((fderiv ℝ v x).le_opNorm _) (norm_nonneg _)
          _ = ‖fderiv ℝ v x‖ * ‖B (b j)‖ := by rw [b.orthonormal.1 j]; ring
          _ ≤ B₀ * ‖B (b j)‖ := mul_le_mul_of_nonneg_right (hB₀ x) (norm_nonneg _))
  have hibp_term (j : Fin (Module.finrank ℝ E)) :
      ∫ x, ⟪x, b j⟫_ℝ * ⟪v x, B (b j)⟫_ℝ ∂γ =
        ∫ x, ⟪fderiv ℝ v x (b j), B (b j)⟫_ℝ ∂γ := by
    let hj : E → ℝ := fun x ↦ ⟪v x, B (b j)⟫_ℝ
    have hhj_cd : ContDiff ℝ 1 hj := hv.inner (𝕜 := ℝ) contDiff_const
    have hhj_fd (x : E) : fderiv ℝ hj x (b j) = ⟪fderiv ℝ v x (b j), B (b j)⟫_ℝ := by
      have h1 := ((hv.differentiable one_ne_zero x).hasFDerivAt.inner (𝕜 := ℝ)
        (hasFDerivAt_const (B (b j)) x)).fderiv
      dsimp only [hj]; rw [h1]; simp
    have hdh : Integrable (fun x ↦ fderiv ℝ hj x (b j)) γ :=
      (hint_hs j).congr (ae_of_all _ fun x ↦ (hhj_fd x).symm)
    have hibp := integral_inner_mul_eq_integral_fderiv_stdGaussian hhj_cd j (hint_term j) hdh
    simpa only [b, hj, hhj_fd] using hibp
  calc ∫ x, ⟪v x, B x⟫_ℝ ∂γ
      = ∫ x, ∑ j : Fin (Module.finrank ℝ E), ⟪x, b j⟫_ℝ * ⟪v x, B (b j)⟫_ℝ ∂γ := by
          simp_rw [hpt]
    _ = ∑ j : Fin (Module.finrank ℝ E), ∫ x, ⟪x, b j⟫_ℝ * ⟪v x, B (b j)⟫_ℝ ∂γ :=
          integral_finsetSum _ fun j _ ↦ hint_term j
    _ = ∑ j : Fin (Module.finrank ℝ E), ∫ x, ⟪fderiv ℝ v x (b j), B (b j)⟫_ℝ ∂γ :=
          Finset.sum_congr rfl fun j _ ↦ hibp_term j
    _ = ∫ x, ∑ j : Fin (Module.finrank ℝ E), ⟪fderiv ℝ v x (b j), B (b j)⟫_ℝ ∂γ :=
          (integral_finsetSum _ fun j _ ↦ hint_hs j).symm
    _ = ∫ x, eucHsInner (fderiv ℝ v x) B ∂γ := by simp only [eucHsInner_def]; rfl

end LinearGaussianIBP

/-! ### 2. Compact-Support Derivative Bounds and Hilbert--Schmidt Functional -/

section CompactBounds

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

omit [NormedSpace ℝ E] in
/-- Any continuous function supported inside a compact set `K` is globally bounded in norm. -/
theorem exists_norm_le_of_compact_support {F : Type*} [NormedAddCommGroup F]
    {g : E → F} (hg_cont : Continuous g) {K : Set E} (hK : IsCompact K)
    (hzero : ∀ x ∉ K, g x = 0) :
    ∃ C : ℝ, ∀ x : E, ‖g x‖ ≤ C := by
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hg_cont.continuousOn
  refine ⟨max C 0, fun x ↦ ?_⟩
  by_cases hx : x ∈ K
  · exact (hC x hx).trans (le_max_left C 0)
  · simp [hzero x hx]

/-- Any compactly supported $C^3$ vector field $w_0 \colon E \to E$ has globally bounded norm and
first three Fréchet derivatives. -/
theorem contDiff_hasCompactSupport_bounds {w₀ : E → E}
    (hw₀_cd : ContDiff ℝ 3 w₀) (hw₀_supp : HasCompactSupport w₀) :
    ∃ C₀ C₁ C₂ C₃ : ℝ,
      (∀ x : E, ‖w₀ x‖ ≤ C₀) ∧
      (∀ x : E, ‖fderiv ℝ w₀ x‖ ≤ C₁) ∧
      (∀ x : E, ‖fderiv ℝ (fderiv ℝ w₀) x‖ ≤ C₂) ∧
      (∀ x : E, ‖fderiv ℝ (fderiv ℝ (fderiv ℝ w₀)) x‖ ≤ C₃) := by
  let K : Set E := tsupport w₀
  have hK : IsCompact K := hw₀_supp
  have hopen : IsOpen Kᶜ := (isClosed_tsupport w₀).isOpen_compl
  have hz0 : ∀ x ∉ K, w₀ x = 0 := fun x hx ↦ image_eq_zero_of_notMem_tsupport hx
  have hz1 : ∀ x ∉ K, fderiv ℝ w₀ x = 0 := fun x hx ↦ by
    have hev : w₀ =ᶠ[𝓝 x] 0 := Filter.eventuallyEq_of_mem (hopen.mem_nhds hx) hz0
    simp [hev.fderiv_eq]
  have hz2 : ∀ x ∉ K, fderiv ℝ (fderiv ℝ w₀) x = 0 := fun x hx ↦ by
    have hev : fderiv ℝ w₀ =ᶠ[𝓝 x] 0 := Filter.eventuallyEq_of_mem (hopen.mem_nhds hx) hz1
    simp [hev.fderiv_eq]
  have hz3 : ∀ x ∉ K, fderiv ℝ (fderiv ℝ (fderiv ℝ w₀)) x = 0 := fun x hx ↦ by
    have hev : fderiv ℝ (fderiv ℝ w₀) =ᶠ[𝓝 x] 0 :=
      Filter.eventuallyEq_of_mem (hopen.mem_nhds hx) hz2
    simp [hev.fderiv_eq]
  have hcd2 : ContDiff ℝ 2 (fderiv ℝ w₀) := (contDiff_succ_iff_fderiv.mp hw₀_cd).2.2
  have hcd1 : ContDiff ℝ 1 (fderiv ℝ (fderiv ℝ w₀)) := (contDiff_succ_iff_fderiv.mp hcd2).2.2
  obtain ⟨C₀, hC₀⟩ := exists_norm_le_of_compact_support hw₀_cd.continuous hK hz0
  obtain ⟨C₁, hC₁⟩ := exists_norm_le_of_compact_support
    (hw₀_cd.continuous_fderiv (by norm_num)) hK hz1
  obtain ⟨C₂, hC₂⟩ := exists_norm_le_of_compact_support
    (hcd2.continuous_fderiv (by norm_num)) hK hz2
  obtain ⟨C₃, hC₃⟩ := exists_norm_le_of_compact_support
    (hcd1.continuous_fderiv one_ne_zero) hK hz3
  exact ⟨C₀, C₁, C₂, C₃, hC₀, hC₁, hC₂, hC₃⟩

end CompactBounds

section HsFunctional

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Continuous linear functional $T \mapsto \langle M, T\rangle_{\mathrm{HS}}$ on `E →L[ℝ] E`. -/
def eucHsInnerCLM (M : E →L[ℝ] E) : (E →L[ℝ] E) →L[ℝ] ℝ :=
  ∑ j : Fin (Module.finrank ℝ E),
    (innerSL ℝ (M (stdOrthonormalBasis ℝ E j))).comp
      (ContinuousLinearMap.apply ℝ E (stdOrthonormalBasis ℝ E j))

/-- Definitional unfolding of `eucHsInnerCLM`. -/
theorem eucHsInnerCLM_def (M : E →L[ℝ] E) :
    eucHsInnerCLM M =
      ∑ j : Fin (Module.finrank ℝ E),
        (innerSL ℝ (M (stdOrthonormalBasis ℝ E j))).comp
          (ContinuousLinearMap.apply ℝ E (stdOrthonormalBasis ℝ E j)) := by
  rfl

/-- Evaluation of `eucHsInnerCLM M` equals the Hilbert--Schmidt inner product `eucHsInner M`. -/
@[simp, grind =]
theorem eucHsInnerCLM_apply (M T : E →L[ℝ] E) :
    eucHsInnerCLM M T = eucHsInner M T := by
  simp only [eucHsInnerCLM_def, eucHsInner_def, sum_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply, innerSL_apply_apply]

/-- Evaluation of `eucHsInnerCLM M` with swapped arguments `eucHsInner T M`. -/
theorem eucHsInnerCLM_apply_comm (M T : E →L[ℝ] E) :
    eucHsInnerCLM M T = eucHsInner T M := by
  rw [eucHsInnerCLM_apply, eucHsInner_comm]

private lemma symGrad_clm_eq_self_of_selfAdjoint {M : E →L[ℝ] E}
    (hM : ContinuousLinearMap.adjoint M = M) (x : E) :
    symGrad (fun y ↦ M y) x = M := by
  rw [symGrad_def, M.fderiv, TauCeti.PDE.symPartL_apply, hM]
  ext u; simp only [smul_apply, add_apply]; rw [← two_smul ℝ, smul_smul]; norm_num

end HsFunctional

/-! ### 3. Gaussian Poincaré--Korn Inequality on $C^3_c$ Vector Fields -/

section CompactKorn

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **Gaussian Poincaré--Korn inequality on $C^3_c$ fields**: for every compactly supported $C^3$
vector field $w_0 \colon E \to E$, letting $w = w_0 - \int w_0\,d\gamma$ and
$v = w - a_w$, one has
$\int \|v\|^2\,d\gamma \le 2\int \|\nabla_s w_0\|_{\mathrm{HS}}^2\,d\gamma$. -/
theorem poincareKorn_contDiff_hasCompactSupport {w₀ : E → E}
    (hw₀_cd : ContDiff ℝ 3 w₀) (hw₀_supp : HasCompactSupport w₀) :
    let γ := stdGaussian E
    let w : E → E := fun x ↦ w₀ x - ∫ y, w₀ y ∂γ
    let v : E → E := fun x ↦ w x - antisymProj γ w x
    ∫ x, ‖v x‖ ^ 2 ∂γ ≤ 2 * ∫ x, TauCeti.PDE.eucHsSq (symGrad w₀ x) ∂γ := by
  intro γ w v
  obtain ⟨C₀, C₁, C₂, C₃, hC₀, hC₁, hC₂, hC₃⟩ := contDiff_hasCompactSupport_bounds hw₀_cd hw₀_supp
  have hC0 : 0 ≤ C₀ := (norm_nonneg (w₀ 0)).trans (hC₀ 0)
  let c : E := ∫ y, w₀ y ∂γ
  let A : E →L[ℝ] E := antisymProj γ w
  have hw_cd : ContDiff ℝ 3 w := hw₀_cd.sub contDiff_const
  have hv_cd : ContDiff ℝ 3 v := hw_cd.sub A.contDiff
  have hv_fd (x : E) : fderiv ℝ v x = fderiv ℝ w₀ x - A := by
    have h1 : fderiv ℝ w x = fderiv ℝ w₀ x := fderiv_sub_const c
    have h2 : fderiv ℝ v x = fderiv ℝ w x - fderiv ℝ (fun y ↦ A y) x :=
      fderiv_sub (hw_cd.differentiable (by norm_num) x) A.differentiableAt
    rw [h2, h1, A.fderiv]
  have hv_bd (x : E) : ‖v x‖ ≤ (C₀ + ‖c‖) + ‖A‖ * ‖x‖ := by
    have h1 : ‖w x‖ ≤ C₀ + ‖c‖ := by
      calc ‖w₀ x - c‖ ≤ ‖w₀ x‖ + ‖c‖ := norm_sub_le _ _
        _ ≤ C₀ + ‖c‖ := by linarith [hC₀ x]
    calc ‖w x - A x‖ ≤ ‖w x‖ + ‖A x‖ := norm_sub_le _ _
      _ ≤ (C₀ + ‖c‖) + ‖A‖ * ‖x‖ := by linarith [A.le_opNorm x]
  have hdv_bd (x : E) : ‖fderiv ℝ v x‖ ≤ C₁ + ‖A‖ := by
    rw [hv_fd]
    exact (norm_sub_le _ _).trans (add_le_add (hC₁ x) le_rfl)
  have hdv_int : Integrable (fderiv ℝ v) γ :=
    Integrable.of_bound (hv_cd.continuous_fderiv (by norm_num)).aestronglyMeasurable
      (C₁ + ‖A‖) (ae_of_all _ hdv_bd)
  let M : E →L[ℝ] E := ∫ x, fderiv ℝ v x ∂γ
  have hw_memLp : MemLp w 2 γ :=
    MemLp.of_bound hw_cd.continuous.aestronglyMeasurable (C₀ + ‖c‖)
      (ae_of_all _ fun x ↦ (norm_sub_le _ _).trans (add_le_add (hC₀ x) le_rfl))
  have hM_sa : ContinuousLinearMap.adjoint M = M := by
    refine selfAdjoint_of_eucHsInner_antisym_eq_zero fun B hB ↦ ?_
    have hibp := gaussian_ibp_clm (hv_cd.of_le (by norm_num)) hv_bd hdv_bd B
    have horth : ∫ x, ⟪v x, B x⟫_ℝ ∂γ = 0 :=
      antisymProj_orthogonal (isProbIsotropicMeasure_stdGaussian E).memLp_two_id hw_memLp B hB
    have hcomm := (eucHsInnerCLM B).integral_comp_comm hdv_int
    simp only [eucHsInnerCLM_apply_comm] at hcomm
    rw [← hcomm, ← hibp, horth]
  let z : E → E := fun x ↦ v x - M x
  have hz_cd : ContDiff ℝ 3 z := hv_cd.sub M.contDiff
  have hz_fd (x : E) : fderiv ℝ z x = fderiv ℝ v x - M := by
    have h1 : fderiv ℝ z x = fderiv ℝ v x - fderiv ℝ (fun y ↦ M y) x :=
      fderiv_sub (hv_cd.differentiable (by norm_num) x) M.differentiableAt
    rw [h1, M.fderiv]
  have hz_fd2 (x : E) : fderiv ℝ (fderiv ℝ z) x = fderiv ℝ (fderiv ℝ w₀) x := by
    have heq : fderiv ℝ z = fun y ↦ fderiv ℝ w₀ y - (A + M) := by
      ext y; rw [hz_fd, hv_fd]; abel
    rw [heq, fderiv_sub_const]
  have hz_fd3 (x : E) :
      fderiv ℝ (fderiv ℝ (fderiv ℝ z)) x = fderiv ℝ (fderiv ℝ (fderiv ℝ w₀)) x := by
    have heq : fderiv ℝ (fderiv ℝ z) = fderiv ℝ (fderiv ℝ w₀) := funext hz_fd2
    rw [heq]
  have hz_bd (x : E) : ‖z x‖ ≤ (C₀ + ‖c‖) + (‖A‖ + ‖M‖) * ‖x‖ := by
    calc ‖v x - M x‖ ≤ ‖v x‖ + ‖M x‖ := norm_sub_le _ _
      _ ≤ (C₀ + ‖c‖) + ‖A‖ * ‖x‖ + ‖M‖ * ‖x‖ := add_le_add (hv_bd x) (M.le_opNorm x)
      _ = (C₀ + ‖c‖) + (‖A‖ + ‖M‖) * ‖x‖ := by ring
  have hdz_bd (x : E) : ‖fderiv ℝ z x‖ ≤ C₁ + ‖A‖ + ‖M‖ := by
    rw [hz_fd]
    calc ‖fderiv ℝ v x - M‖ ≤ ‖fderiv ℝ v x‖ + ‖M‖ := norm_sub_le _ _
      _ ≤ C₁ + ‖A‖ + ‖M‖ := add_le_add (hdv_bd x) le_rfl
  have hz_mean : ∫ x, z x ∂γ = 0 := by
    have hw₀_int : Integrable w₀ γ :=
      Integrable.of_bound hw₀_cd.continuous.aestronglyMeasurable C₀ (ae_of_all _ hC₀)
    have hw_mean : ∫ x, w x ∂γ = 0 := by
      rw [integral_sub hw₀_int (integrable_const c)]
      simp [γ, c]
    have hclm_mean (T : E →L[ℝ] E) : ∫ x, T x ∂γ = 0 := by
      have hid : Integrable id γ :=
        (isProbIsotropicMeasure_stdGaussian E).memLp_two_id.integrable one_le_two
      have hcomm : ∫ x, T x ∂γ = T (∫ x, x ∂γ) := T.integral_comp_comm hid
      rw [hcomm, (isCenteredMeasure_stdGaussian E).integral_id, map_zero]
    have hA_int : Integrable (fun x ↦ A x) γ :=
      ((isProbIsotropicMeasure_stdGaussian E).memLp_two_id.continuousLinearMap_comp A).integrable
        one_le_two
    have hM_int : Integrable (fun x ↦ M x) γ :=
      ((isProbIsotropicMeasure_stdGaussian E).memLp_two_id.continuousLinearMap_comp M).integrable
        one_le_two
    have hw_int : Integrable w γ := hw₀_int.sub (integrable_const c)
    have hv_int : Integrable v γ := hw_int.sub hA_int
    have hv_mean : ∫ x, v x ∂γ = 0 := by
      change ∫ x, (w x - A x) ∂γ = 0
      rw [integral_sub hw_int hA_int, hw_mean, hclm_mean A, sub_zero]
    change ∫ x, (v x - M x) ∂γ = 0
    rw [integral_sub hv_int hM_int, hv_mean, hclm_mean M, sub_zero]
  have hdz_mean : ∫ x, fderiv ℝ z x ∂γ = 0 := by
    simp_rw [hz_fd]
    rw [integral_sub hdv_int (integrable_const M), integral_const]
    simp [γ, M]
  have hz_orth_M : ∫ x, ⟪z x, M x⟫_ℝ ∂γ = 0 := by
    rw [gaussian_ibp_clm (hz_cd.of_le (by norm_num)) hz_bd hdz_bd M]
    have hdz_int : Integrable (fderiv ℝ z) γ :=
      Integrable.of_bound (hz_cd.continuous_fderiv (by norm_num)).aestronglyMeasurable
        (C₁ + ‖A‖ + ‖M‖) (ae_of_all _ hdz_bd)
    change ∫ x, eucHsInner (fderiv ℝ z x) M ∂γ = 0
    simp_rw [← eucHsInnerCLM_apply_comm M]
    rw [(eucHsInnerCLM M).integral_comp_comm hdz_int, hdz_mean, map_zero]
  have hv_sq : ∫ x, ‖v x‖ ^ 2 ∂γ = TauCeti.PDE.eucHsSq M + ∫ x, ‖z x‖ ^ 2 ∂γ := by
    have hv_split (x : E) : ‖v x‖ ^ 2 = ‖M x‖ ^ 2 + 2 * ⟪M x, z x⟫_ℝ + ‖z x‖ ^ 2 := by
      have : v x = M x + z x := by simp [z]
      rw [this, norm_add_sq_real]
    have hM_lp : MemLp (fun x ↦ M x) 2 γ :=
      (isProbIsotropicMeasure_stdGaussian E).memLp_two_id.continuousLinearMap_comp M
    have hint_M : Integrable (fun x ↦ ‖M x‖ ^ 2) γ := hM_lp.norm.integrable_sq
    have hint_z : Integrable (fun x ↦ ‖z x‖ ^ 2) γ := by
      refine integrable_of_poly_bound_stdGaussian (C := 2 * (C₀ + ‖c‖ + (‖A‖ + ‖M‖)) ^ 2 + 1)
        (k := 2) (hz_cd.continuous.norm.pow 2).aestronglyMeasurable fun x ↦ ?_
      rw [abs_of_nonneg (sq_nonneg _)]
      have hx := norm_nonneg x
      have hp1 : (C₀ + ‖c‖) + (‖A‖ + ‖M‖) * ‖x‖ ≤
          (C₀ + ‖c‖ + (‖A‖ + ‖M‖)) * (1 + ‖x‖) := by
        nlinarith [hC0, norm_nonneg c, norm_nonneg A, norm_nonneg M]
      have hp2 : (1 + ‖x‖) ^ 2 ≤ 2 * (1 + ‖x‖ ^ 2) := by nlinarith [sq_nonneg (‖x‖ - 1)]
      have hsq1 : ‖z x‖ ^ 2 ≤ ((C₀ + ‖c‖ + (‖A‖ + ‖M‖)) * (1 + ‖x‖)) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) ((hz_bd x).trans hp1) 2
      have hK_nn : 0 ≤ (C₀ + ‖c‖ + (‖A‖ + ‖M‖)) ^ 2 := sq_nonneg _
      nlinarith [sq_nonneg ‖x‖]
    have hint_cross : Integrable (fun x ↦ 2 * ⟪M x, z x⟫_ℝ) γ := by
      have hz_lp : MemLp z 2 γ :=
        (memLp_two_iff_integrable_sq_norm hz_cd.continuous.aestronglyMeasurable).mpr hint_z
      exact ((L2.integrable_inner (𝕜 := ℝ) (hM_lp.toLp _) (hz_lp.toLp z)).congr
        (by filter_upwards [hM_lp.coeFn_toLp, hz_lp.coeFn_toLp] with x hx1 hx2
            rw [hx1, hx2])).const_mul 2
    have h12_v : Integrable (fun x ↦ ‖M x‖ ^ 2 + 2 * ⟪M x, z x⟫_ℝ) γ := hint_M.add hint_cross
    simp_rw [hv_split]
    rw [integral_add h12_v hint_z, integral_add hint_M hint_cross,
      integral_const_mul,
      integral_norm_sq_clm_eq_eucHsSq (isProbIsotropicMeasure_stdGaussian E) M]
    have hcomm_in : ∫ x, ⟪M x, z x⟫_ℝ ∂γ = 0 := by
      rw [integral_congr_ae (ae_of_all γ fun x ↦ real_inner_comm (z x) (M x))]
      exact hz_orth_M
    rw [hcomm_in]
    ring
  have hsym_split :
      ∫ x, TauCeti.PDE.eucHsSq (symGrad w₀ x) ∂γ =
        TauCeti.PDE.eucHsSq M + ∫ x, TauCeti.PDE.eucHsSq (symGrad z x) ∂γ := by
    have hsym_eq (x : E) : symGrad w₀ x = M + symGrad z x := by
      have hw_sym : symGrad w x = symGrad w₀ x := by
        change symGrad (w₀ - fun _ ↦ c) x = symGrad w₀ x
        rw [symGrad_sub (hw₀_cd.differentiable (by norm_num) x) (differentiableAt_const c)]
        simp [symGrad_def]
      have hv_sym : symGrad v x = symGrad w₀ x := by
        rw [← hw_sym]
        exact symGrad_sub_antisymProj γ (hw_cd.differentiable (by norm_num) x)
      have hM_sym : symGrad (fun y ↦ M y) x = M := symGrad_clm_eq_self_of_selfAdjoint hM_sa x
      have hz_sym : symGrad z x = symGrad v x - M := by
        change symGrad (v - fun y ↦ M y) x = symGrad v x - M
        rw [symGrad_sub (hv_cd.differentiable (by norm_num) x) M.differentiableAt, hM_sym]
      rw [hz_sym, hv_sym]
      abel
    have hpt (x : E) :
        TauCeti.PDE.eucHsSq (symGrad w₀ x) =
          TauCeti.PDE.eucHsSq M + 2 * eucHsInner M (symGrad z x) +
            TauCeti.PDE.eucHsSq (symGrad z x) := by
      rw [hsym_eq, ← eucHsInner_self_eq_eucHsSq, ← eucHsInner_self_eq_eucHsSq M,
        ← eucHsInner_self_eq_eucHsSq (symGrad z x)]
      simp only [eucHsInner_def, add_apply, inner_add_left, inner_add_right,
        Finset.sum_add_distrib]
      have hcomm : ∑ j : Fin (Module.finrank ℝ E),
          ⟪symGrad z x (stdOrthonormalBasis ℝ E j), M (stdOrthonormalBasis ℝ E j)⟫_ℝ =
        ∑ j : Fin (Module.finrank ℝ E),
          ⟪M (stdOrthonormalBasis ℝ E j), symGrad z x (stdOrthonormalBasis ℝ E j)⟫_ℝ :=
        Finset.sum_congr rfl fun j _ ↦ real_inner_comm _ _
      linarith
    have hdz_int : Integrable (fderiv ℝ z) γ :=
      Integrable.of_bound (hz_cd.continuous_fderiv (by norm_num)).aestronglyMeasurable
        (C₁ + ‖A‖ + ‖M‖) (ae_of_all _ hdz_bd)
    have hsymz_int : Integrable (symGrad z) γ := by
      have heq : symGrad z = fun x ↦ TauCeti.PDE.symPartL (fderiv ℝ z x) :=
        funext (symGrad_def (E := E) z)
      rw [heq]
      exact TauCeti.PDE.symPartL.integrable_comp hdz_int
    have hint_hs_z : Integrable (fun x ↦ TauCeti.PDE.eucHsSq (symGrad z x)) γ := by
      have hmeas : AEStronglyMeasurable (fun x ↦ TauCeti.PDE.eucHsSq (symGrad z x)) γ := by
        simp_rw [symGrad_def]
        exact (TauCeti.PDE.continuous_eucHsSq.comp
          (TauCeti.PDE.symPartL.continuous.comp
            (hz_cd.continuous_fderiv (by norm_num)))).aestronglyMeasurable
      refine Integrable.of_bound hmeas
        ((Module.finrank ℝ E : ℝ) * (C₁ + ‖A‖ + ‖M‖) ^ 2)
        (ae_of_all _ fun x ↦ by
          rw [Real.norm_of_nonneg (TauCeti.PDE.eucHsSq_nonneg _)]
          calc TauCeti.PDE.eucHsSq (symGrad z x)
              ≤ TauCeti.PDE.eucHsSq (fderiv ℝ z x) := eucHsSq_symGrad_le z x
            _ ≤ (Module.finrank ℝ E : ℝ) * ‖fderiv ℝ z x‖ ^ 2 :=
                TauCeti.PDE.hsNormSq_le_finrank_mul_opNorm_sq _
            _ ≤ (Module.finrank ℝ E : ℝ) * (C₁ + ‖A‖ + ‖M‖) ^ 2 :=
                mul_le_mul_of_nonneg_left
                  (pow_le_pow_left₀ (norm_nonneg _) (hdz_bd x) 2) (Nat.cast_nonneg _))
    have hint_cross : Integrable (fun x ↦ 2 * eucHsInner M (symGrad z x)) γ :=
      (((eucHsInnerCLM M).integrable_comp hsymz_int).congr
        (ae_of_all _ fun x ↦ eucHsInnerCLM_apply M (symGrad z x))).const_mul 2
    have hsymz_mean : ∫ x, symGrad z x ∂γ = 0 := by
      simp_rw [symGrad_def]
      rw [TauCeti.PDE.symPartL.integral_comp_comm hdz_int, hdz_mean, map_zero]
    have hcross_zero : ∫ x, eucHsInner M (symGrad z x) ∂γ = 0 := by
      simp_rw [← eucHsInnerCLM_apply M]
      rw [(eucHsInnerCLM M).integral_comp_comm hsymz_int, hsymz_mean, map_zero]
    have h12 : Integrable
        (fun x ↦ TauCeti.PDE.eucHsSq M + 2 * eucHsInner M (symGrad z x)) γ :=
      (integrable_const _).add hint_cross
    simp_rw [hpt]
    rw [integral_add h12 hint_hs_z, integral_add (integrable_const _) hint_cross,
      integral_const, integral_const_mul, hcross_zero]
    simp [γ]
  have hboch := gaussian_bochner_identity_centered hz_cd hz_bd hdz_bd
    (fun x ↦ by rw [hz_fd2]; exact hC₂ x)
    (fun x ↦ by rw [hz_fd3]; exact hC₃ x)
    hz_mean hdz_mean
  have hM_nn : 0 ≤ TauCeti.PDE.eucHsSq M := TauCeti.PDE.eucHsSq_nonneg M
  linarith

end CompactKorn

end Papers.arxiv_2405_01441
